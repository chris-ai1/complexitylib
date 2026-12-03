/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Basic
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.MachineBudget
import CslibFrontier.Algorithms.WordRAM.NatClog
import CslibFrontier.Computability.Complexity.Problems.SharpNFA.RateMinimum
import CslibFrontier.Computability.Complexity.Problems.SharpNFA.TaggedThin
import CslibFrontier.Computability.Complexity.Problems.SharpNFA.WitnessScan
import CslibFrontier.Computability.WordRAM.Admission
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Clog
import Mathlib.Data.List.GetD

/-!
# Native word-RAM program for the cached binary #NFA sampler

The program prepares live-state rows once, then performs independent capped runs. Each run
stores reachability rows for the current banks, computes both witness rows per occurrence,
and compacts surviving references into the next bank. The outer median operates on exact
packed estimates. This module verifies the input layout, preprocessing, witness caching,
the staging pass, the per-state rate update, and copying retained bank references. The empty
accepted slice returns zero within the cubic sample-budget bound.
-/

public section

namespace Cslib.Complexity.SharpNFA
open WordRAM

-- Low registers are reserved for the verified subroutines, each renamed into that bank.
private abbrev reg (i : Fin 84) : Fin 84 := i
private abbrev m := reg 20
private abbrev n := reg 21
private abbrev startState := reg 22
private abbrev acceptState := reg 23
private abbrev beta := reg 24
private abbrev gamma := reg 25
private abbrev cap := reg 26
private abbrev countBits := reg 27
private abbrev falseColumns := reg 28
private abbrev trueColumns := reg 29
private abbrev liveTable := reg 30
private abbrev arena := reg 31
private abbrev zero := reg 32
private abbrev one := reg 33
private abbrev two := reg 34
private abbrev replicas := reg 35
private abbrev oldCache := reg 36
private abbrev newCache := reg 37
private abbrev oldMeta := reg 38
private abbrev newMeta := reg 39
private abbrev oldRates := reg 40
private abbrev newRates := reg 41
private abbrev witnesses := reg 42
private abbrev stageSamples := reg 43
private abbrev stageMeta := reg 44
private abbrev finishSamples := reg 45
private abbrev totals := reg 46
private abbrev totalsScratch := reg 47
private abbrev falseLive := reg 48
private abbrev trueLive := reg 49
private abbrev oldCount := reg 50
private abbrev newCount := reg 51
private abbrev total := reg 52
private abbrev depth := reg 53
private abbrev dest := reg 54
private abbrev replica := reg 55
private abbrev source := reg 56
private abbrev sample := reg 57
private abbrev sampleEnd := reg 58
private abbrev state := reg 59
private abbrev stageCount := reg 60
private abbrev priorNum := reg 61
private abbrev priorDen := reg 62
private abbrev nextNum := reg 63
private abbrev nextDen := reg 64
private abbrev group := reg 65
private abbrev inGroup := reg 66
private abbrev accum := reg 67
private abbrev addr := reg 68
private abbrev tmp := reg 69
private abbrev flag := reg 70
private abbrev currentRow := reg 71
private abbrev outputRow := reg 72
private abbrev metaAddr := reg 73
private abbrev bankStart := reg 74
private abbrev bankLength := reg 75
private abbrev liveRow := reg 76
private abbrev finishEnd := reg 77

private abbrev arg0 := reg 0
private abbrev arg1 := reg 1
private abbrev arg2 := reg 2
private abbrev arg3 := reg 3
private abbrev arg7 := reg 7
private abbrev arg8 := reg 8
private abbrev arg9 := reg 9
private abbrev arg10 := reg 10
private abbrev arg11 := reg 11
private abbrev arg12 := reg 12
private abbrev arg13 := reg 13
private abbrev arg14 := reg 14

private def callWitnessRow : Code .standard 84 := witnessRow.rename (Fin.castLE (by decide))
private def callMinimum : Code .standard 84 := minimumRateCode.rename (Fin.castLE (by decide))
private def callThinTagged : Code .standard 84 := thinTagged.rename (Fin.castLE (by decide))
private def callThinSlice : Code .standard 84 := thinSlice.rename (Fin.castLE (by decide))
private def callUpdate : Code .standard 84 := Rate.updateCode.rename (Fin.castLE (by decide))
private def callMedian : Code .standard 84 :=
  Cslib.Algorithms.WordRAM.RadixSort.medianCode.rename (Fin.castLE (by decide))

-- All arenas are disjoint. A state can temporarily cause one over-budget bank, so the two
-- finished-cache arenas reserve three times the cap. A staged state uses at most two times it.
private def allocateCore : Code .standard 84 := ram[
  zero ← #0; one ← #1; two ← #2; replicas ← beta * gamma;
  oldCache ← arena; tmp ← cap + cap; tmp ← tmp + cap; tmp ← tmp * m;
  newCache ← oldCache + tmp; oldMeta ← newCache + tmp;
  tmp ← m * replicas; tmp ← tmp + tmp;
  newMeta ← oldMeta + tmp; oldRates ← newMeta + tmp;
  tmp ← m + m; newRates ← oldRates + tmp; witnesses ← newRates + tmp;
  tmp ← cap + cap; tmp ← tmp * m; stageSamples ← witnesses + tmp;
  tmp ← cap + cap; finishSamples ← stageSamples + tmp; stageMeta ← finishSamples + tmp;
  tmp ← replicas + replicas; totals ← stageMeta + tmp; totalsScratch ← totals + gamma;
  falseLive ← totalsScratch + gamma; trueLive ← falseLive + m ]

private def fillInitialRow : Code .standard 84 := ram[
  state ← zero;
  while state < m do [
    addr ← liveTable + state;
    if state = startState then [ *addr ← one ] else [ *addr ← zero ];
    state ← state + one ] ]

-- Write a pair of rows in false-then-true order and advance the output pointer past them.
private def makeWitnessPair : Code .standard 84 := ram[
  arg0 ← currentRow; arg1 ← falseColumns; arg9 ← m; arg10 ← outputRow; arg11 ← m;
  ⟪callWitnessRow⟫; outputRow ← outputRow + m;
  arg0 ← currentRow; arg1 ← trueColumns; arg9 ← m; arg10 ← outputRow; arg11 ← m;
  ⟪callWitnessRow⟫; outputRow ← outputRow + m ]

-- Copy nonzero witness markers into a membership row. Using one source twice copies a
-- single membership row, and using two sources takes their union.
private def writeMembershipRow : Code .standard 84 := ram[
  state ← zero;
  while state < m do [
    addr ← currentRow + state; flag ← *addr;
    addr ← sampleEnd + state; tmp ← *addr; flag ← flag ||| tmp;
    addr ← outputRow + state;
    if flag = zero then [ *addr ← zero ] else [ *addr ← one ];
    state ← state + one ] ]

private def makeLiveRow : Code .standard 84 := ram[
  currentRow ← liveRow; outputRow ← falseLive; ⟪makeWitnessPair⟫;
  currentRow ← falseLive; sampleEnd ← trueLive; outputRow ← liveRow + m;
  ⟪writeMembershipRow⟫;
  liveRow ← outputRow; depth ← depth + one ]

private def prepareLiveTable : Code .standard 84 := ram[
  ⟪fillInitialRow⟫; depth ← zero; liveRow ← liveTable;
  while depth < n do [ ⟪makeLiveRow⟫ ] ]

private def initialiseRate : Code .standard 84 := ram[
  addr ← dest + dest; addr ← oldRates + addr;
  *addr ← one; addr ← addr + one; *addr ← one; dest ← dest + one ]

private def initialiseRates : Code .standard 84 := ram[
  dest ← zero;
  while dest < m do [ ⟪initialiseRate⟫ ] ]

private def selectInitialBank : Code .standard 84 := ram[
  if sample < arg13 then [ bankStart ← zero; bankLength ← zero ]
  else [ if sample < arg14 then [ bankStart ← sample - arg13; bankLength ← one ]
    else [ bankStart ← zero; bankLength ← zero ] ] ]

private def writeInitialBank : Code .standard 84 := ram[
  metaAddr ← sample + sample; metaAddr ← oldMeta + metaAddr;
  *metaAddr ← bankStart; metaAddr ← metaAddr + one; *metaAddr ← bankLength;
  sample ← sample + one ]

private def initialiseBank : Code .standard 84 := .seq selectInitialBank writeInitialBank

private def prepareInitialMetadata : Code .standard 84 := ram[
  sample ← zero; sampleEnd ← m * replicas;
  arg13 ← startState * replicas; arg14 ← arg13 + replicas ]

private def initialiseMetadata : Code .standard 84 :=
  .seq prepareInitialMetadata (.loop (.lt sample sampleEnd) initialiseBank)

private def copyInitialCacheRow : Code .standard 84 := ram[
  currentRow ← liveTable; sampleEnd ← liveTable;
  outputRow ← replica * m; outputRow ← oldCache + outputRow;
  ⟪writeMembershipRow⟫;
  replica ← replica + one ]

private def initialiseCache : Code .standard 84 := ram[
  replica ← zero;
  while replica < replicas do [ ⟪copyInitialCacheRow⟫ ] ]

private def setInitialCount : Code .standard 84 := ram[
  oldCount ← replicas; total ← replicas ]

private def initialiseBanks : Code .standard 84 := ram[
  ⟪initialiseRates⟫; ⟪initialiseMetadata⟫; ⟪initialiseCache⟫; ⟪setInitialCount⟫ ]

private def prepareExtensions : Code .standard 84 := ram[
  sample ← zero; outputRow ← witnesses;
  while sample < oldCount do [
    currentRow ← sample * m; currentRow ← oldCache + currentRow;
    ⟪makeWitnessPair⟫;
    sample ← sample + one ] ]

private def computePrior : Code .standard 84 := ram[
  arg7 ← m; arg8 ← liveRow;
  tmp ← dest * m; arg9 ← falseColumns + tmp; arg10 ← trueColumns + tmp; arg11 ← oldRates;
  ⟪callMinimum⟫;
  priorNum ← arg0; priorDen ← arg1 ]

private def loadSourceBank : Code .standard 84 := ram[
  addr ← source + source; addr ← oldRates + addr; arg2 ← *addr; addr ← addr + one; arg3 ← *addr;
  metaAddr ← source * replicas; metaAddr ← metaAddr + replica; metaAddr ← metaAddr + metaAddr;
  metaAddr ← oldMeta + metaAddr;
  sample ← *metaAddr; metaAddr ← metaAddr + one; sampleEnd ← *metaAddr;
  sampleEnd ← sample + sampleEnd; arg8 ← sample + sample; arg11 ← sampleEnd + sampleEnd;
  arg0 ← priorNum; arg1 ← priorDen; arg9 ← stageCount; arg10 ← one;
  arg12 ← witnesses + dest; arg13 ← m; arg14 ← source + one ]

private def advanceSource : Code .standard 84 := ram[
  stageCount ← arg9; source ← source + one ]

private def stageSource : Code .standard 84 :=
  .seq loadSourceBank (.seq callThinTagged advanceSource)

private def stageBank : Code .standard 84 := .loop (.lt source m) stageSource

private def prepareStageBank : Code .standard 84 := ram[
  bankStart ← stageCount; source ← zero ]

private def saveStageBank : Code .standard 84 := ram[
  metaAddr ← replica + replica; metaAddr ← stageMeta + metaAddr;
  *metaAddr ← bankStart; metaAddr ← metaAddr + one; bankLength ← stageCount - bankStart;
  *metaAddr ← bankLength;
  replica ← replica + one ]

private def stageReplicaPass : Code .standard 84 :=
  .seq prepareStageBank (.seq stageBank saveStageBank)

private def startStageDestination : Code .standard 84 := ram[
  replica ← zero; stageCount ← stageSamples ]

private def stageDestination : Code .standard 84 :=
  .seq startStageDestination (.loop (.lt replica replicas) stageReplicaPass)

private def sumReplicaLength : Code .standard 84 := ram[
  addr ← replica + replica; addr ← stageMeta + addr; addr ← addr + one;
  tmp ← *addr; accum ← accum + tmp; replica ← replica + one; inGroup ← inGroup + one ]

private def sumGroup : Code .standard 84 := ram[
  accum ← zero; inGroup ← zero;
  while inGroup < beta do [ ⟪sumReplicaLength⟫ ] ]

private def saveGroupTotal : Code .standard 84 := ram[
  ⟪sumGroup⟫;
  addr ← totals + group; *addr ← accum; group ← group + one ]

private def groupTotals : Code .standard 84 := ram[
  group ← zero; replica ← zero;
  while group < gamma do [ ⟪saveGroupTotal⟫ ] ]

private def updateDestinationRate : Code .standard 84 := ram[
  ⟪groupTotals⟫;
  arg0 ← gamma; arg1 ← totals; arg2 ← totalsScratch; arg12 ← countBits;
  ⟪callMedian⟫; arg3 ← arg10;
  arg0 ← priorNum; arg1 ← priorDen; arg2 ← beta;
  ⟪callUpdate⟫;
  nextNum ← arg0; nextDen ← arg1;
  addr ← dest + dest; addr ← newRates + addr; *addr ← nextNum;
  addr ← addr + one; *addr ← nextDen ]

private def copyRetainedSample : Code .standard 84 := ram[
  tmp ← *sample; currentRow ← tmp * m; currentRow ← witnesses + currentRow;
  outputRow ← newCount * m; outputRow ← newCache + outputRow;
  sampleEnd ← currentRow; ⟪writeMembershipRow⟫;
  newCount ← newCount + one; total ← total + one; sample ← sample + one ]

private def copyFinishedBank : Code .standard 84 := .loop (.lt sample finishEnd) copyRetainedSample

private def loadStagedBank : Code .standard 84 := ram[
  metaAddr ← replica + replica; metaAddr ← stageMeta + metaAddr; arg11 ← *metaAddr;
  metaAddr ← metaAddr + one; arg12 ← *metaAddr; arg12 ← arg11 + arg12;
  arg0 ← nextNum; arg1 ← nextDen; arg2 ← priorNum; arg3 ← priorDen;
  arg9 ← finishSamples; arg10 ← one ]

private def thinStagedBank : Code .standard 84 := .seq loadStagedBank callThinSlice

private def copyFinishPass : Code .standard 84 := ram[
  sample ← finishSamples; finishEnd ← arg9; bankStart ← newCount;
  ⟪copyFinishedBank⟫ ]

private def saveFinishedBank : Code .standard 84 := ram[
  metaAddr ← dest * replicas; metaAddr ← metaAddr + replica; metaAddr ← metaAddr + metaAddr;
  metaAddr ← newMeta + metaAddr;
  *metaAddr ← bankStart; metaAddr ← metaAddr + one; bankLength ← newCount - bankStart;
  *metaAddr ← bankLength; replica ← replica + one ]

private def finishReplicaPass : Code .standard 84 :=
  .seq thinStagedBank (.seq copyFinishPass saveFinishedBank)

private def finishDestination : Code .standard 84 := ram[
  replica ← zero;
  while replica < replicas do [ ⟪finishReplicaPass⟫ ] ]

private def sampleDestinations : Code .standard 84 := ram[
  dest ← zero; newCount ← zero;
  while dest < m do [
    ⟪computePrior⟫; ⟪stageDestination⟫; ⟪updateDestinationRate⟫; ⟪finishDestination⟫;
    if total < cap then [ dest ← dest + one ] else [ dest ← m ] ] ]

private def swapBanks : Code .standard 84 := ram[
  tmp ← oldCache; oldCache ← newCache; newCache ← tmp;
  tmp ← oldMeta; oldMeta ← newMeta; newMeta ← tmp;
  tmp ← oldRates; oldRates ← newRates; newRates ← tmp;
  oldCount ← newCount; depth ← depth + one; liveRow ← liveRow + m ]

private def executeCore : Code .standard 84 := ram[
  ⟪initialiseBanks⟫; depth ← zero; liveRow ← liveTable;
  while depth < n do [
    ⟪prepareExtensions⟫; ⟪sampleDestinations⟫;
    if total < cap then [ ⟪swapBanks⟫ ] else [ depth ← n ] ];
  if total < cap then [
    addr ← acceptState + acceptState; addr ← oldRates + addr;
    arg0 ← *addr; addr ← addr + one; arg1 ← *addr ]
  else [ arg0 ← zero; arg1 ← zero ] ]

private abbrev keyWidth := reg 78
private abbrev runs := reg 80
private abbrev run := reg 81
private abbrev keys := reg 82
private abbrev keyBase := reg 83
private abbrev arg4 := reg 4
private abbrev arg10' := reg 10

private def callClog : Code .standard 84 :=
  Cslib.Algorithms.WordRAM.NatClog.program.rename (Fin.castLE (by decide))
private def callPack : Code .standard 84 := packEstimateCode.rename (Fin.castLE (by decide))

-- Read only genuine instance data. All sampling parameters, bit widths, and workspace
-- endpoints are computed by the program before the first random draw.
private def loadInput : Code .standard 84 := ram[
  zero ← #0; one ← #1; two ← #2; addr ← one;
  m ← *addr; addr ← addr + one; n ← *addr; addr ← addr + one;
  startState ← *addr; addr ← addr + one; acceptState ← *addr; addr ← addr + one;
  currentRow ← *addr; addr ← addr + one; runs ← *addr; addr ← addr + one;
  falseColumns ← addr; tmp ← m * m; trueColumns ← falseColumns + tmp;
  liveTable ← trueColumns + tmp ]

private def setParameters : Code .standard 84 := ram[
  tmp ← #8; runs ← runs * tmp; runs ← runs + one;
  tmp ← n + one; beta ← #128; beta ← beta * tmp;
  currentRow ← currentRow + one; currentRow ← currentRow * currentRow; beta ← beta * currentRow;
  bankLength ← n * m; bankLength ← bankLength + one;
  tmp ← #16; arg0 ← tmp * bankLength; ⟪callClog⟫;
  tmp ← #8; gamma ← arg1 * tmp; gamma ← gamma + one;
  tmp ← #32; cap ← tmp * beta; cap ← cap * gamma; cap ← cap * bankLength;
  arg0 ← cap + cap; arg0 ← arg0 + one; ⟪callClog⟫; countBits ← arg1;
  tmp ← cap + cap; tmp ← tmp * m; arg0 ← tmp * beta; arg0 ← arg0 + one; ⟪callClog⟫;
  keyWidth ← n * arg1; keyWidth ← keyWidth + one;
  keyBase ← one <<< keyWidth;
  tmp ← n + one; tmp ← tmp * m; keys ← liveTable + tmp;
  tmp ← runs + runs; arena ← keys + tmp ]

private def saveRawKey : Code .standard 84 := ram[
  arg2 ← arg1; arg1 ← arg0; arg0 ← keyBase; ⟪callPack⟫;
  addr ← keys + run; *addr ← arg4; run ← run + one ]

private def executeAndSave : Code .standard 84 := .seq executeCore saveRawKey

private def repeatCores : Code .standard 84 := ram[
  run ← zero;
  while run < runs do [ ⟪executeAndSave⟫ ];
  tmp ← #5; arg12 ← tmp * keyWidth;
  arg0 ← runs; arg1 ← keys; arg2 ← keys + runs; ⟪callMedian⟫ ]

private def prepareMachine : Code .standard 84 := ram[
  ⟪loadInput⟫; ⟪setParameters⟫; ⟪allocateCore⟫; ⟪prepareLiveTable⟫ ]

/-- Execute the cached binary #NFA sampler from its native word list and return a packed
estimate. Registers and working memory are reused between repetitions. -/
def countNFACode : Code .standard 84 := ram[
  ⟪prepareMachine⟫;
  tmp ← n * m; addr ← liveTable + tmp; addr ← addr + acceptState; flag ← *addr;
  if flag = zero then [ arg10' ← zero ] else [ ⟪repeatCores⟫ ] ]

/-- The fixed standard-basis instruction program, returning the packed estimate in register 10. -/
def countNFAProgram : Program .standard 84 := countNFACode.program 10

private def columnWords (x : Instance) (letter : Bool) : List ℕ :=
  (List.finRange x.states).flatMap fun target =>
    List.ofFn fun source : Fin x.states => if x.transition source letter target then 1 else 0

/-- Instance parameters followed by the two transition matrices, false first. Each matrix is
stored by destination column, with sources within a column. The six header words give the
state count, word length, initial and accepting states, inverse accuracy and confidence. -/
def countNFAInput (x : Instance) (p t : ℕ) : List ℕ :=
  [x.states, x.length, x.start.val, x.accept.val, p, t] ++
    columnWords x false ++ columnWords x true

private theorem length_columnWords (x : Instance) (letter : Bool) :
    (columnWords x letter).length = x.states * x.states := by
  simp [columnWords, List.flatMap_ofFn_prod]

private theorem input_columns (x : Instance) (p t : ℕ) (letter : Bool)
    (source target : Fin x.states) :
    let base := if letter then 7 + x.states * x.states else 7
    (Data.init (countNFAInput x p t) : Data 84).mem (base + x.states * target.val + source.val) =
      if x.transition source letter target then 1 else 0 := by
  dsimp only
  let k := target.val * x.states + source.val
  have hk : k < x.states * x.states := List.mul_add_lt_sq target.isLt source.isLt
  have hword (c : Bool) : (columnWords x c).getD k 0 =
      if x.transition source c target then 1 else 0 :=
    List.getD_flatMap_ofFn (fun j i => if x.transition i c j then 1 else 0) 0 target source
  cases letter
  · have hadd : 7 + x.states * target.val + source.val = (6 + k) + 1 := by
      dsimp only [k]
      rw [Nat.mul_comm x.states target.val]
      omega
    rw [show (if false then 7 + x.states * x.states else 7) = 7 from rfl, hadd,
      Data.init_mem_succ, countNFAInput, List.append_assoc,
      List.getD_append_right _ _ _ _ (by simp)]
    rw [show 6 + k - [x.states, x.length, x.start.val, x.accept.val, p, t].length = k by simp]
    rw [List.getD_append _ _ _ _ (by simpa only [length_columnWords] using hk), hword]
  · have hadd : 7 + x.states * x.states + x.states * target.val + source.val =
        (6 + x.states * x.states + k) + 1 := by
      dsimp only [k]
      rw [Nat.mul_comm x.states target.val]
      omega
    rw [show (if true then 7 + x.states * x.states else 7) = 7 + x.states * x.states from rfl,
      hadd, Data.init_mem_succ, countNFAInput, List.getD_append_right _ _ _ _ (by
        simp only [List.length_append, List.length_cons, List.length_nil, length_columnWords]
        omega)]
    rw [show 6 + x.states * x.states + k -
      ([x.states, x.length, x.start.val, x.accept.val, p, t] ++ columnWords x false).length = k by
      simp only [List.length_append, List.length_cons, List.length_nil, length_columnWords]
      omega, hword]

private structure Header (x : Instance) (p t : ℕ) (s : Data 84) : Prop where
  states_eq : s.regs m = x.states
  length_eq : s.regs n = x.length
  start_eq : s.regs startState = x.start.val
  accept_eq : s.regs acceptState = x.accept.val
  accuracy_eq : s.regs currentRow = p
  confidence_eq : s.regs runs = t
  false_eq : s.regs falseColumns = 7
  true_eq : s.regs trueColumns = 7 + x.states * x.states
  live_eq : s.regs liveTable = 7 + 2 * x.states * x.states

private theorem loadInput_spec (x : Instance) (p t w : ℕ)
    (hfit : Fits w (7 + 2 * x.states * x.states)) :
    let input := Data.init (countNFAInput x p t) (r := 84)
    ∃ y, ExecWithin w loadInput input y 20 ∧ y.mem = input.mem ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ Header x p t y := by
  dsimp only
  let input := Data.init (countNFAInput x p t) (r := 84)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have h4 : Fits w 4 := hfit.of_le (by omega)
  have h5 : Fits w 5 := hfit.of_le (by omega)
  have h6 : Fits w 6 := hfit.of_le (by omega)
  have h7 : Fits w 7 := hfit.of_le (by omega)
  have hsq : Fits w (x.states * x.states) := hfit.of_le (by nlinarith)
  have hh : Fits w (7 + x.states * x.states) := hfit.of_le (by nlinarith)
  have hh' : Fits w (7 + x.states * x.states + x.states * x.states) := by
    convert hfit using 1
    ring
  have hwords : input.mem 1 = x.states ∧ input.mem 2 = x.length ∧
      input.mem 3 = x.start.val ∧ input.mem 4 = x.accept.val ∧
      input.mem 5 = p ∧ input.mem 6 = t := by simp [input, countNFAInput]
  obtain ⟨hm, hn, hs, ha, hp, ht⟩ := hwords
  apply WP.exists_execWithin
  unfold loadInput
  change WP w _ input _
  wram_exec [hm, hn, hs, ha, hp, ht]
  · have haddr : 7 + x.states * x.states + x.states * x.states =
        7 + 2 * x.states * x.states := by ring
    refine ⟨rfl, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      norm_num [Data.set_regs, m, n, startState, acceptState, currentRow, runs, falseColumns,
        trueColumns, liveTable, zero, one, two, addr, tmp, reg, haddr]

private theorem expandedRateMultiplierBound (x : Instance) (params : SamplerParameters)
    (hcap : 0 < params.sampleCap) :
    rateMultiplierBound x params = 2 * params.sampleCap * x.states * params.batchSize + 1 := by
  have hm : 1 ≤ x.states := x.start.isLt.pos
  have hmul : 1 ≤ x.states * (2 * params.sampleCap) :=
    Nat.mul_pos hm (by omega)
  rw [rateMultiplierBound, max_eq_right (Nat.le_mul_of_pos_right _ hmul)]
  ring

private def smallValueBound (x : Instance) (p t : ℕ) : ℕ :=
  let params := cubicParameters x p
  let scale := p + t + x.length + x.states + params.sampleCap +
    rateMultiplierBound x params + estimateKeyWidth x params + 1
  128 * scale ^ 3

/-- Word width for the cubic sampler, including exact rate arithmetic, the packed median keys,
and all workspace addresses. The confidence parameter counts dyadic bits of failure probability. -/
def countNFAWordWidth (x : Instance) (p t : ℕ) : ℕ :=
  max (5 * estimateKeyWidth x (cubicParameters x p) + 2)
    (Nat.clog 2 (smallValueBound x p t) + 1)

private theorem smallValue_fits (x : Instance) (p t v w : ℕ)
    (hw : countNFAWordWidth x p t ≤ w) (hv : v ≤ smallValueBound x p t) : Fits w v :=
  (fits_of_clog_lt
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_right _ _).trans hw))).of_le hv

private def parameterSteps (x : Instance) (p : ℕ) : ℕ :=
  let params := cubicParameters x p
  50 + 5 * (Nat.clog 2 (16 * (1 + x.length * x.states)) +
    Nat.clog 2 (2 * params.sampleCap + 1) + Nat.clog 2 (rateMultiplierBound x params))

private def keyAddress (x : Instance) : ℕ :=
  7 + 2 * x.states * x.states + (x.length + 1) * x.states

private structure ParametersLoaded (x : Instance) (p t : ℕ) (s : Data 84) : Prop where
  zero_eq : s.regs zero = 0
  one_eq : s.regs one = 1
  two_eq : s.regs two = 2
  states_eq : s.regs m = x.states
  length_eq : s.regs n = x.length
  start_eq : s.regs startState = x.start.val
  accept_eq : s.regs acceptState = x.accept.val
  false_eq : s.regs falseColumns = 7
  true_eq : s.regs trueColumns = 7 + x.states * x.states
  live_eq : s.regs liveTable = 7 + 2 * x.states * x.states
  beta_eq : s.regs beta = (cubicParameters x p).batchSize
  gamma_eq : s.regs gamma = (cubicParameters x p).batches
  cap_eq : s.regs cap = (cubicParameters x p).sampleCap
  countBits_eq : s.regs countBits = Nat.clog 2 (2 * (cubicParameters x p).sampleCap + 1)
  keyWidth_eq : s.regs keyWidth = estimateKeyWidth x (cubicParameters x p)
  keyBase_eq : s.regs keyBase = 2 ^ estimateKeyWidth x (cubicParameters x p)
  runs_eq : s.regs runs = 8 * t + 1
  keys_eq : s.regs keys = keyAddress x
  arena_eq : s.regs arena = keyAddress x + 2 * (8 * t + 1)
private theorem setParameters_spec (x : Instance) (p t w : ℕ) (s : Data 84)
    (hw : countNFAWordWidth x p t ≤ w) (h : Header x p t s)
    (hzero : s.regs zero = 0) (hone : s.regs one = 1) (htwo : s.regs two = 2) :
    ∃ y, ExecWithin w setParameters s y (parameterSteps x p) ∧ y.mem = s.mem ∧
      ParametersLoaded x p t y := by
  let a := 1 + x.length * x.states
  let b := (cubicParameters x p).batchSize
  let g := (cubicParameters x p).batches
  let c := (cubicParameters x p).sampleCap
  let f := rateMultiplierBound x (cubicParameters x p)
  let kw := estimateKeyWidth x (cubicParameters x p)
  let u := p + t + x.length + x.states + c + f + kw + 1
  have ha : a = x.length * x.states + 1 := by dsimp [a]; omega
  have hb : b = 128 * (x.length + 1) * (p + 1)^2 := rfl
  have hg : g = 8 * Nat.clog 2 (16 * a) + 1 := rfl
  have hc : c = 32 * b * g * a := rfl
  have hkw : kw = x.length * Nat.clog 2 f + 1 := rfl
  have ha_pos : 1 ≤ a := by omega
  have hb_pos : 1 ≤ b := by
    rw [hb]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  have hg_pos : 1 ≤ g := by omega
  have hc_pos : 1 ≤ c := by
    rw [hc]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb_pos) hg_pos) ha_pos
  have hf : f = (2 * c) * x.states * b + 1 := expandedRateMultiplierBound x _ hc_pos
  have hpart : 32 * b * g ≤ c := hc.symm ▸ Nat.le_mul_of_pos_right _ ha_pos
  have hb_le : b ≤ c := by
    exact (Nat.le_mul_of_pos_left b (by decide : 0 < 32)).trans
      ((Nat.le_mul_of_pos_right (32 * b) hg_pos).trans hpart)
  have hg_le : g ≤ c := by
    have hpos : 0 < 32 * b := Nat.mul_pos (by decide) hb_pos
    exact (Nat.le_mul_of_pos_left g hpos).trans hpart
  have ha_le : 16 * a ≤ c := by
    rw [hc]
    apply Nat.mul_le_mul_right
    calc
      16 ≤ 32 := by decide
      _ ≤ 32 * b := Nat.le_mul_of_pos_right _ hb_pos
      _ ≤ 32 * b * g := Nat.le_mul_of_pos_right _ hg_pos
  have hwf (v : ℕ) (hv : v ≤ 128 * u ^ 3) : Fits w v :=
    smallValue_fits x p t v w hw hv
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hu_sq : u ≤ u ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right u hu
  have hu_cu : u ^ 2 ≤ u ^ 3 := Nat.pow_le_pow_right hu (by decide)
  have huf (v : ℕ) (hv : v ≤ 128 * u ^ 2) : Fits w v :=
    hwf v (hv.trans (Nat.mul_le_mul_left _ hu_cu))
  have hsuf (v : ℕ) (hv : v ≤ 128 * u) : Fits w v :=
    huf v (hv.trans (Nat.mul_le_mul_left _ hu_sq))
  have hnut : x.length + 1 ≤ u := by dsimp [u]; omega
  have hmut : x.states ≤ u := by dsimp [u]; omega
  have hput : p + 1 ≤ u := by dsimp [u]; omega
  have htut : t + 1 ≤ u := by dsimp [u]; omega
  have hcut : c + 1 ≤ u := by dsimp [u]; omega
  have hfut : f + 1 ≤ u := by dsimp [u]; omega
  have hkwut : kw + 1 ≤ u := by dsimp [u]; omega
  have hsmall (v : ℕ) (hv : v ≤ u) : Fits w v :=
    hsuf v (hv.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hpow : Fits w (2 ^ kw) := by
    apply Nat.pow_lt_pow_right Nat.one_lt_two
    apply lt_of_lt_of_le _ ((le_max_left _ _).trans hw)
    change kw < 5 * kw + 2
    omega
  obtain ⟨hm, hn, hstart, haccept, hp, ht, hfalse, htrue, hlive⟩ := h
  apply WP.exists_execWithin
  unfold setParameters callClog
  have h8 : Fits w 8 := hsuf _ (by omega)
  have h128 : Fits w 128 := hsuf _ (by omega)
  have h16 : Fits w 16 := hsuf _ (by omega)
  have h32 : Fits w 32 := hsuf _ (by omega)
  have hbeta : Fits w (128 * (x.length + 1) * ((p + 1) * (p + 1))) := by
    rw [← pow_two, ← hb]
    exact hsmall _ (hb_le.trans (by omega))
  have hgarg : Fits w (16 * (x.length * x.states + 1) + 1) := by
    rw [← ha]
    exact hsmall _ (by omega)
  have hgout : Fits w (Nat.clog 2 (16 * (x.length * x.states + 1)) + 1) := by
    apply hgarg.of_le
    exact Nat.add_le_add_right (Nat.clog_le_self _ _) _
  have hpwfit : Fits w ((p + 1) * (p + 1)) := by
    apply huf
    rw [pow_two]
    exact (Nat.mul_le_mul hput hput).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hag : Fits w (16 * (x.length * x.states + 1)) := hgarg.of_le (by omega)
  wram_exec (disch := first | exact hsmall _ (by omega) | exact hsuf _ (by omega) |
      exact hag.of_le (by omega))
    [hone, hn, hm, ht, hp, h8, h16, h128, hbeta, hpwfit, hag]
  · wram_call (Algorithms.WordRAM.NatClog.exec (w := w)) renamed
      (Fin.castLE_injective _)
      [hsmall 2 (by omega), hgarg, hgout] with y₁ ⟨⟨hlog₁, hm₁, _, _⟩, hframe₁⟩
    change y₁.regs arg1 = _ at hlog₁
    wram_simp at hlog₁
    have hl₁ : y₁.regs arg1 = Nat.clog 2 (16 * a) := by simpa only [ha] using hlog₁
    have hy₁one : y₁.regs one = 1 := by regs_frame
    have hy₁beta : y₁.regs beta = b := by rw [hb, pow_two]; regs_frame
    have hy₁count : y₁.regs bankLength = a := by rw [ha]; regs_frame
    have hpart₁ : 32 * b ≤ c := (Nat.le_mul_of_pos_right _ hg_pos).trans hpart
    have hcarg : Fits w (2 * c + 2) := hsuf _ (by omega)
    have hcout : Fits w (Nat.clog 2 (2 * c + 1) + 1) :=
      hcarg.of_le (Nat.add_le_add_right (Nat.clog_le_self _ _) _)
    have hstep : ∀ v, v ≤ c → Fits w v := fun v hvc => hsmall v (by omega)
    have hgamma_fit : Fits w (Nat.clog 2 (16 * a) * 8 + 1) := hstep _
      (by rw [Nat.mul_comm, ← hg]; exact hg_le)
    have heq : Nat.clog 2 (16 * a) * 8 + 1 = g := by rw [hg, Nat.mul_comm]
    have harg₂ : c + c + 1 = 2 * c + 1 := by omega
    wram_exec (disch := first | exact hstep _ (by omega) |
        exact hcarg.of_le (by omega) | exact hgamma_fit.of_le (by omega))
      [hl₁, hy₁one, hy₁beta, hy₁count, heq, ← hc, h32]
    · wram_call (Algorithms.WordRAM.NatClog.exec (w := w)) renamed (Fin.castLE_injective _)
        [hsmall 2 (by omega), harg₂, hcarg, hcout] with y₂ ⟨⟨hlog₂, hm₂, _, _⟩, hframe₂⟩
      change y₂.regs arg1 = _ at hlog₂
      wram_simp [harg₂] at hlog₂
      have hy₂one : y₂.regs one = 1 := by regs_frame
      have hy₂cap : y₂.regs cap = c := by regs_frame
      have hy₂m : y₂.regs m = x.states := by regs_frame
      have hy₂beta : y₂.regs beta = b := by regs_frame
      have hfm : 2 * c * x.states ≤ f := by
        rw [hf]
        exact (Nat.le_mul_of_pos_right _ hb_pos).trans (Nat.le_succ _)
      have hmm : 1 ≤ x.states := x.start.isLt.pos
      have htwoCap : 2 * c ≤ f := (Nat.le_mul_of_pos_right _ hmm).trans hfm
      have hfarg : Fits w (f + 1) := hsmall _ hfut
      have hfout : Fits w (Nat.clog 2 f + 1) :=
        hfarg.of_le (Nat.add_le_add_right (Nat.clog_le_self _ _) _)
      have hprodEq : (c + c) * x.states * b + 1 = f := by
        rw [hf, show c + c = 2 * c by omega]
      have hprodFits : Fits w ((c + c) * x.states * b) := hfarg.of_le (by omega)
      have hmm' : (c + c) * x.states ≤ f := by simpa only [two_mul] using hfm
      have hmFits : Fits w ((c + c) * x.states) := hfarg.of_le (by omega)
      wram_exec (disch := exact hfarg.of_le (by omega))
        [hlog₂, hy₂one, hy₂cap, hy₂m, hy₂beta, hmFits, hprodFits, hprodEq]
      · wram_call (Algorithms.WordRAM.NatClog.exec (w := w)) renamed (Fin.castLE_injective _)
          [hsmall 2 (by omega), hfarg, hfout] with y₃ ⟨⟨hlog₃, hm₃, _, _⟩, hframe₃⟩
        change y₃.regs arg1 = _ at hlog₃
        wram_simp at hlog₃
        have hy₃₁ : y₃.regs one = 1 := by regs_frame
        have hy₃n : y₃.regs n = x.length := by regs_frame
        have hy₃m : y₃.regs m = x.states := by regs_frame
        have hy₃live : y₃.regs liveTable = 7 + 2 * x.states * x.states := by regs_frame
        have hy₃runs : y₃.regs runs = t * 8 + 1 := by regs_frame
        have hkwo : Fits w (x.length * Nat.clog 2 f) := hsmall _ (by omega)
        have hkwf : Fits w kw := hsmall _ (by omega)
        have hmasq := Nat.mul_le_mul hmut hmut
        have hnmasq := Nat.mul_le_mul hnut hmut
        have hend : Fits w (keyAddress x + 2 * (8 * t + 1)) := by
          apply huf
          unfold keyAddress
          rw [pow_two, Nat.mul_assoc 2]
          rw [pow_two] at hu_sq
          omega
        have hkey : 7 + 2 * x.states * x.states + (x.length + 1) * x.states = keyAddress x := rfl
        have haddr : keyAddress x + ((t * 8 + 1) + (t * 8 + 1)) =
            keyAddress x + 2 * (8 * t + 1) := by omega
        have hshift : Fits w (1 <<< kw) := by simpa [Nat.shiftLeft_eq] using hpow
        wram_exec (disch := first | exact hsmall _ (by omega) |
            exact hend.of_le (by unfold keyAddress at *; omega))
          [hlog₃, hy₃₁, hy₃n, hy₃m, hy₃live, hy₃runs, hkwo, hkwf, ← hkw, hkey, hshift, haddr]
        refine ⟨?_, hm₃.trans (hm₂.trans hm₁), ?_⟩
        · wram_simp [Algorithms.WordRAM.NatClog.arg, harg₂, ← ha]
          change _ ≤ 50 + 5 * (Nat.clog 2 (16 * a) + Nat.clog 2 (2 * c + 1) + Nat.clog 2 f)
          omega
        · constructor <;> first | regs_frame |
            (wram_simp [Nat.shiftLeft_eq]; exact Nat.one_mul _) |
            (wram_simp [hy₃runs]; omega)


private def witnessValue (x : Instance) (row : Fin x.states → Bool) (b : Bool)
    (target : Fin x.states) : ℕ :=
  (x.predecessor row b target |>.map fun i => i.val + 1).getD 0

private structure TransitionColumns (x : Instance) (s : Data 84) : Prop where
  false_read : ∀ q i : Fin x.states, s.mem (s.regs falseColumns + x.states * q.val + i.val) =
    (x.transition i false q).toNat
  true_read : ∀ q i : Fin x.states, s.mem (s.regs trueColumns + x.states * q.val + i.val) =
    (x.transition i true q).toNat

private theorem makeWitnessPair_spec (x : Instance) (row : Fin x.states → Bool) (s : Data 84)
    (w input output : ℕ) (hm : s.regs m = x.states)
    (hin : s.regs currentRow = input) (hout : s.regs outputRow = output)
    (hrow : ∀ i : Fin x.states, s.mem (input + i.val) = (row i).toNat)
    (hcols : TransitionColumns x s) (hrowBefore : input + x.states ≤ output)
    (hfalseBefore : s.regs falseColumns + x.states * x.states ≤ output)
    (htrueBefore : s.regs trueColumns + x.states * x.states ≤ output)
    (hfit : Fits w (output + x.states + x.states)) :
    ∃ y, ExecWithin w makeWitnessPair s y (2 * (x.states * (12 * x.states + 12) + 10)) ∧
      y.regs outputRow = output + x.states + x.states ∧
      (∀ i : Fin x.states, y.mem (output + i.val) = witnessValue x row false i) ∧
      (∀ i : Fin x.states, y.mem (output + x.states + i.val) = witnessValue x row true i) ∧
      ∀ a, a < output ∨ output + x.states + x.states ≤ a → y.mem a = s.mem a := by
  have hbit : Fits w 1 := hfit.of_le (by have := x.start.isLt; omega)
  have hfit' : Fits w (output + x.states) := hfit.of_le (by omega)
  apply WP.exists_execWithin
  unfold makeWitnessPair callWitnessRow
  wram_exec [hm, hin, hout, hbit, hfit']
  wram_call (witnessRow_predecessors (w := w) x row false) renamed (Fin.castLE_injective _)
    [hbit, hm, hin, hout, hfit', hrowBefore, hfalseBefore, hrow, hcols.false_read]
    with y₁ ⟨⟨hf, hm₁⟩, hframe₁⟩
  wram_simp at hf hm₁
  have y₁m : y₁.regs m = x.states := by regs_frame
  have y₁in : y₁.regs currentRow = input := by regs_frame
  have y₁out : y₁.regs outputRow = output := by regs_frame
  have y₁true : y₁.regs trueColumns = s.regs trueColumns := by regs_frame
  have hrow₁ (i : Fin x.states) : y₁.mem (input + i.val) = (row i).toNat :=
    (hm₁ _ (Or.inl (by have := i.isLt; omega))).trans (hrow i)
  have hcol₁ (q i : Fin x.states) :
      y₁.mem (s.regs trueColumns + x.states * q.val + i.val) = (x.transition i true q).toNat := by
    have hlt : x.states * q.val + i.val < x.states * x.states := by
      rw [Nat.mul_comm x.states q.val]
      exact List.mul_add_lt_sq q.isLt i.isLt
    exact (hm₁ _ (Or.inl (by omega))).trans (hcols.true_read q i)
  wram_exec [y₁m, y₁in, y₁out, y₁true, hfit']
  wram_call (witnessRow_predecessors (w := w) x row true) renamed (Fin.castLE_injective _)
    [hbit, hm, hin, hout, hfit, hrowBefore, htrueBefore, hrow₁, hcol₁]
    with y₂ ⟨⟨ht, hm₂⟩, hframe₂⟩
  wram_simp at ht hm₂
  have y₂m : y₂.regs m = x.states := by regs_frame
  have y₂out : y₂.regs outputRow = output + x.states := by regs_frame
  wram_exec [y₂m, y₂out, hfit]
  refine ⟨by wram_simp, ?_, ?_, ?_⟩
  · intro i
    exact (hm₂ _ (Or.inl (by have := i.isLt; omega))).trans (hf i)
  · exact ht
  · intro a ha
    exact (hm₂ _ (by omega)).trans (hm₁ _ (by omega))

private theorem fillInitialRow_spec (x : Instance) (s : Data 84) (base w : ℕ)
    (hm : s.regs m = x.states) (hstart : s.regs startState = x.start.val)
    (hbase : s.regs liveTable = base) (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hfit : Fits w (base + x.states)) :
    ∃ y, ExecWithin w fillInitialRow s y (7 * x.states + 3) ∧
      (∀ i : Fin x.states, y.mem (base + i.val) = (x.reachableAtLength 0 i).toNat) ∧
      ∀ a, a < base ∨ base + x.states ≤ a → y.mem a = s.mem a := by
  let P (k : ℕ) (u : Data 84) :=
    u.regs m = x.states ∧ u.regs startState = x.start.val ∧ u.regs liveTable = base ∧
    u.regs zero = 0 ∧ u.regs one = 1 ∧
    (∀ i : Fin x.states, i.val < k → u.mem (base + i.val) = (x.reachableAtLength 0 i).toNat) ∧
    ∀ a, a < base ∨ base + k ≤ a → u.mem a = s.mem a
  unfold fillInitialRow
  apply WP.exists_execWithin
  wram_exec [hzero, fits_zero w]
  refine WP.of_spec (ExecWithin.loop_count (N := x.states) (T := 5) P
      (fun _ hu => hu.1) ?_ (by simp [Data.set_regs]) ?_) ?_
  · intro u hu hi
    obtain ⟨hum, hus, hub, huz, huo, hvalues, hframe⟩ := hu
    apply WP.exists_execWithin
    have haddr : Fits w (base + u.regs state) := hfit.of_le (by omega)
    have hnext : Fits w (u.regs state + 1) := hfit.of_le (by omega)
    have h1 : Fits w 1 := hfit.of_le (by have := x.start.isLt; omega)
    have hwrite (bit : ℕ) (hbit : bit = (decide (x.start.val = u.regs state)).toNat) :
        P (u.regs state + 1)
          (((u.set addr (base + u.regs state)).write (base + u.regs state) bit).set
            state (u.regs state + 1)) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · wram_simp [hum]
      · wram_simp [hus]
      · wram_simp [hub]
      · wram_simp [huz]
      · wram_simp [huo]
      · intro i hi'
        change Function.update u.mem (base + u.regs state) bit (base + i.val) = _
        by_cases he : i.val = u.regs state
        · rw [he, Function.update_self, hbit]
          simp only [Instance.reachableAtLength, Fin.ext_iff, he]
        · rw [Function.update_of_ne (by omega)]
          exact hvalues i (by omega)
      · intro a ha'
        change Function.update u.mem (base + u.regs state) bit a = s.mem a
        rw [Function.update_of_ne (by omega)]
        exact hframe a (by omega)
    wram_exec [hub, hus, huz, huo, haddr, hnext, h1, fits_zero w]
    · exact ⟨hwrite _ (by simp [hc.symm]), rfl⟩
    · exact ⟨hwrite _ (by simp [Ne.symm hc]), rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hm]
    · wram_simp [hstart]
    · wram_simp [hbase]
    · wram_simp [hzero]
    · wram_simp [hone]
    · intro i hi
      wram_simp at hi
    · intros
      rfl
  · intro y ⟨hy, _⟩
    exact ⟨by omega, fun i => hy.2.2.2.2.2.1 i i.isLt, hy.2.2.2.2.2.2⟩

private structure ScratchLayout where
  cache₀ : ℕ
  cache₁ : ℕ
  meta₀ : ℕ
  meta₁ : ℕ
  rate₀ : ℕ
  rate₁ : ℕ
  witness : ℕ
  staged : ℕ
  retained : ℕ
  stagedMeta : ℕ
  sums : ℕ
  sumsScratch : ℕ
  live₀ : ℕ
  live₁ : ℕ
  endAddress : ℕ

private def scratchLayout (states : ℕ) (params : SamplerParameters) (base : ℕ) : ScratchLayout :=
  let c := params.sampleCap
  let r := params.batchSize * params.batches
  let nextCache := base + (c + c + c) * states
  let firstMeta := nextCache + (c + c + c) * states
  let nextMeta := firstMeta + (states * r + states * r)
  let firstRate := nextMeta + (states * r + states * r)
  let nextRate := firstRate + (states + states)
  let witness := nextRate + (states + states)
  let staged := witness + (c + c) * states
  let retained := staged + (c + c)
  let stagedMeta := retained + (c + c)
  let sums := stagedMeta + (r + r)
  let sumsScratch := sums + params.batches
  let firstLive := sumsScratch + params.batches
  let secondLive := firstLive + states
  ⟨base, nextCache, firstMeta, nextMeta, firstRate, nextRate, witness, staged, retained,
    stagedMeta, sums, sumsScratch, firstLive, secondLive, secondLive + states⟩

private structure ScratchAllocated (s : Data 84) (layout : ScratchLayout) : Prop where
  cache₀_eq : s.regs oldCache = layout.cache₀
  cache₁_eq : s.regs newCache = layout.cache₁
  meta₀_eq : s.regs oldMeta = layout.meta₀
  meta₁_eq : s.regs newMeta = layout.meta₁
  rate₀_eq : s.regs oldRates = layout.rate₀
  rate₁_eq : s.regs newRates = layout.rate₁
  witness_eq : s.regs witnesses = layout.witness
  staged_eq : s.regs stageSamples = layout.staged
  retained_eq : s.regs finishSamples = layout.retained
  stagedMeta_eq : s.regs stageMeta = layout.stagedMeta
  totals_eq : s.regs totals = layout.sums
  totalsScratch_eq : s.regs totalsScratch = layout.sumsScratch
  live₀_eq : s.regs falseLive = layout.live₀
  live₁_eq : s.regs trueLive = layout.live₁

private theorem allocateCore_spec (x : Instance) (p t w : ℕ) (s : Data 84)
    (h : ParametersLoaded x p t s)
    (hfit : Fits w (scratchLayout x.states (cubicParameters x p)
      (keyAddress x + 2 * (8 * t + 1))).endAddress) :
    ∃ y, ExecWithin w allocateCore s y 34 ∧ y.mem = s.mem ∧
      y.regs replicas = (cubicParameters x p).batchSize * (cubicParameters x p).batches ∧
      ScratchAllocated y (scratchLayout x.states (cubicParameters x p)
        (keyAddress x + 2 * (8 * t + 1))) ∧ ParametersLoaded x p t y := by
  let params := cubicParameters x p
  let c := params.sampleCap
  let k := params.batchSize * params.batches
  let a := keyAddress x + 2 * (8 * t + 1)
  change Fits w (scratchLayout x.states params a).endAddress at hfit
  change ∃ y, ExecWithin w allocateCore s y 34 ∧ y.mem = s.mem ∧
    y.regs replicas = k ∧ ScratchAllocated y (scratchLayout x.states params a) ∧
    ParametersLoaded x p t y
  have hc : s.regs cap = params.sampleCap := h.cap_eq
  have ha : s.regs arena = a := h.arena_eq
  have hm := h.states_eq
  have hb : s.regs beta = params.batchSize := h.beta_eq
  have hg : s.regs gamma = params.batches := h.gamma_eq
  have hrep : Fits w k := hfit.of_le (by dsimp only [scratchLayout, k]; omega)
  have hmpos : 1 ≤ x.states := x.start.isLt.pos
  have hcache : c + c + c ≤ (c + c + c) * x.states := Nat.le_mul_of_pos_right _ hmpos
  dsimp only [c] at hcache
  have h1 : Fits w 1 := hfit.of_le (by dsimp only [scratchLayout, k]; omega)
  have h2 : Fits w 2 := hfit.of_le (by dsimp only [scratchLayout, k]; omega)
  apply WP.exists_execWithin
  unfold allocateCore
  wram_exec (disch := exact hfit.of_le (by dsimp only [scratchLayout, k]; omega))
    [hc, ha, hm, hb, hg, hrep, h1, h2, fits_zero w]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · constructor <;> wram_simp [scratchLayout]
  · constructor <;> wram_simp [h.states_eq, h.length_eq, h.start_eq, h.accept_eq,
      h.false_eq, h.true_eq, h.live_eq, h.beta_eq, h.gamma_eq, h.cap_eq, h.countBits_eq,
      h.keyWidth_eq, h.keyBase_eq, h.runs_eq, h.keys_eq, h.arena_eq]


private theorem scratch_fits (x : Instance) (p t w : ℕ)
    (hw : countNFAWordWidth x p t ≤ w) :
    Fits w (scratchLayout x.states (cubicParameters x p)
      (keyAddress x + 2 * (8 * t + 1))).endAddress := by
  let params := cubicParameters x p
  let c := params.sampleCap
  let g := params.batches
  let r := params.batchSize * g
  let u := p + t + x.length + x.states + c + rateMultiplierBound x params +
    estimateKeyWidth x params + 1
  have hc : c = 32 * params.batchSize * g * (1 + x.length * x.states) := rfl
  have hpos : 1 ≤ params.batchSize := by
    change 0 < 128 * (x.length + 1) * (p + 1)^2
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  have hr : r ≤ c := by
    rw [hc, Nat.mul_assoc 32]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have hg : g ≤ c := (Nat.le_mul_of_pos_left _ hpos).trans hr
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hm : x.states ≤ u := by dsimp [u]; omega
  have hn : x.length + 1 ≤ u := by dsimp [u]; omega
  have hc' : c ≤ u := by dsimp [u]; omega
  have ht : t ≤ u := by dsimp [u]; omega
  have h1u : u ≤ u * u := Nat.le_mul_of_pos_right _ hu
  have hmc := Nat.mul_le_mul hc' hm
  have hmr := Nat.mul_le_mul hm (hr.trans hc')
  have hmm := Nat.mul_le_mul hm hm
  have hnm := Nat.mul_le_mul hn hm
  have heq : (scratchLayout x.states params (keyAddress x + 2 * (8 * t + 1))).endAddress =
      9 + 2 * (x.states * x.states) + (x.length + 1) * x.states + 16 * t +
      8 * (c * x.states) + 4 * (x.states * r) + 6 * x.states + 4 * c + 2 * r + 2 * g := by
    dsimp only [scratchLayout, keyAddress, c, r, g]
    ring
  apply smallValue_fits _ _ _ _ _ hw
  change (scratchLayout x.states params (keyAddress x + 2 * (8 * t + 1))).endAddress ≤ 128 * u ^ 3
  rw [heq]
  calc
    _ ≤ 128 * (u * u) := by omega
    _ ≤ _ := Nat.mul_le_mul_left _
      (pow_two u ▸ Nat.pow_le_pow_right hu (by decide : 2 ≤ 3))

private theorem parameterSteps_le (x : Instance) (p : ℕ) (hn : 0 < x.length) :
    parameterSteps x p ≤ 135 * (cubicParameters x p).sampleCap := by
  let params := cubicParameters x p
  let c := params.sampleCap
  let first := Nat.clog 2 (16 * (1 + x.length * x.states))
  let third := Nat.clog 2 (rateMultiplierBound x params)
  have hc : c = 32 * params.batchSize * (8 * first + 1) * (1 + x.length * x.states) := rfl
  have hb : 1 ≤ params.batchSize := by
    change 0 < 128 * (x.length + 1) * (p + 1)^2
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  have hcg : 8 * first + 1 ≤ c := by
    rw [hc]
    have hw : 1 ≤ 32 * params.batchSize := Nat.mul_pos (by decide) hb
    exact (Nat.le_mul_of_pos_left _ hw).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hcl := Nat.clog_le_self 2 (2 * c + 1)
  have hk : x.length * third + 1 ≤ 13 * c := cubicEstimateKeyWidth_le x p hn
  have hn' : third ≤ x.length * third := Nat.le_mul_of_pos_left _ hn
  change 50 + 5 * (first + Nat.clog 2 (2 * c + 1) + third) ≤ 135 * c
  omega

private def membershipBit (u v : ℕ) : ℕ :=
  (decide (u ≠ 0 ∨ v ≠ 0)).toNat

private theorem writeMembershipRow_spec (s : Data 84) (w count left right output : ℕ)
    (hm : s.regs m = count) (hleft : s.regs currentRow = left)
    (hright : s.regs sampleEnd = right) (hout : s.regs outputRow = output)
    (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hfit : Fits w (max (max left right) output + count))
    (hleftSep : left + count ≤ output ∨ output + count ≤ left)
    (hrightSep : right + count ≤ output ∨ output + count ≤ right)
    (hword₀ : ∀ i < count, Fits w (s.mem (left + i)))
    (hword₁ : ∀ i < count, Fits w (s.mem (right + i))) :
    ∃ y, ExecWithin w writeMembershipRow s y (12 * count + 3) ∧
      (∀ i < count, y.mem (output + i) =
        membershipBit (s.mem (left + i)) (s.mem (right + i))) ∧
      ∀ a, a < output ∨ output + count ≤ a → y.mem a = s.mem a := by
  let P (k : ℕ) (u : Data 84) :=
    u.regs m = count ∧ u.regs currentRow = left ∧ u.regs sampleEnd = right ∧
    u.regs outputRow = output ∧ u.regs zero = 0 ∧ u.regs one = 1 ∧
    (∀ i < k, u.mem (output + i) =
      membershipBit (s.mem (left + i)) (s.mem (right + i))) ∧
    ∀ a, a < output ∨ output + k ≤ a → u.mem a = s.mem a
  unfold writeMembershipRow
  apply WP.exists_execWithin
  have hleftMax := (le_max_left left right).trans (le_max_left (max left right) output)
  have hrightMax := (le_max_right left right).trans (le_max_left (max left right) output)
  have houtMax := le_max_right (max left right) output
  wram_exec [hzero, fits_zero w]
  refine WP.of_spec (ExecWithin.loop_count (N := count) (T := 10) P
      (fun _ hu => hu.1) ?_ (by simp [Data.set_regs]) ?_) ?_
  · intro u hu hi
    obtain ⟨hum, hul, hur, huo, huz, hu1, hvalues, hframe⟩ := hu
    apply WP.exists_execWithin
    have hl : u.mem (left + u.regs state) = s.mem (left + u.regs state) := by
      apply hframe
      cases hleftSep <;> omega
    have hr : u.mem (right + u.regs state) = s.mem (right + u.regs state) := by
      apply hframe
      cases hrightSep <;> omega
    have hv : Fits w (s.mem (left + u.regs state) ||| s.mem (right + u.regs state)) :=
      Nat.or_lt_two_pow (hword₀ _ hi) (hword₁ _ hi)
    have hwrite (bit : ℕ)
        (hb : bit = membershipBit (s.mem (left + u.regs state)) (s.mem (right + u.regs state))) :
        P (u.regs state + 1)
          ((((((((u.set addr (left + u.regs state)).set flag (s.mem (left + u.regs state))).set
            addr (right + u.regs state)).set tmp (s.mem (right + u.regs state))).set flag
            (s.mem (left + u.regs state) ||| s.mem (right + u.regs state))).set
            addr (output + u.regs state)).write (output + u.regs state) bit).set
            state (u.regs state + 1)) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · wram_simp [hum]
      · wram_simp [hul]
      · wram_simp [hur]
      · wram_simp [huo]
      · wram_simp [huz]
      · wram_simp [hu1]
      · intro i hi'
        change Function.update u.mem (output + u.regs state) bit (output + i) = _
        by_cases he : i = u.regs state
        · rw [he, Function.update_self, hb]
        · rw [Function.update_of_ne (by omega)]
          exact hvalues i (by omega)
      · intro a ha'
        change Function.update u.mem (output + u.regs state) bit a = s.mem a
        rw [Function.update_of_ne (by omega)]
        exact hframe a (by omega)
    wram_exec (disch := first | exact hv | exact hfit.of_le (by omega))
      [hum, hul, hur, huo, huz, hu1, hl, hr, hv, fits_zero w]
    · have hboth := Nat.or_eq_zero_iff.mp hc
      exact ⟨hwrite _ (by simp [membershipBit, hboth.1, hboth.2]), rfl⟩
    · have hsome : s.mem (left + u.regs state) ≠ 0 ∨ s.mem (right + u.regs state) ≠ 0 := by
        simpa only [Nat.or_eq_zero_iff, not_and_or] using hc
      exact ⟨hwrite _ (by simp [membershipBit, hsome]), rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hm]
    · wram_simp [hleft]
    · wram_simp [hright]
    · wram_simp [hout]
    · wram_simp [hzero]
    · wram_simp [hone]
    · intro i hi
      wram_simp at hi
    · intros
      rfl
  · intro y ⟨hy, _⟩
    exact ⟨by omega, hy.2.2.2.2.2.2.1, hy.2.2.2.2.2.2.2⟩

private theorem witnessValue_le (x : Instance) (row : Fin x.states → Bool) (b : Bool)
    (i : Fin x.states) : witnessValue x row b i ≤ x.states := by
  unfold witnessValue
  cases h : x.predecessor row b i with
  | none => exact Nat.zero_le _
  | some j => exact Nat.succ_le_iff.mpr j.isLt

private theorem membershipBit_witnesses (x : Instance) (d : ℕ) (i : Fin x.states) :
    membershipBit (witnessValue x (x.reachableAtLength d) false i)
      (witnessValue x (x.reachableAtLength d) true i) =
      (x.reachableAtLength (d + 1) i).toNat := by
  cases h₀ : x.predecessor (x.reachableAtLength d) false i <;>
    cases h₁ : x.predecessor (x.reachableAtLength d) true i <;>
      simp [membershipBit, witnessValue, Instance.reachableAtLength, h₀, h₁]

private def liveRowSteps (x : Instance) : ℕ :=
  2 * (x.states * (12 * x.states + 12) + 10) + 12 * x.states + 10

private theorem makeLiveRow_spec (x : Instance) (d : ℕ) (s : Data 84)
    (w current scratch : ℕ)
    (hm : s.regs m = x.states) (hd : s.regs depth = d) (hcur : s.regs liveRow = current)
    (hfalse : s.regs falseLive = scratch) (htrue : s.regs trueLive = scratch + x.states)
    (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hrow : ∀ i : Fin x.states, s.mem (current + i.val) = (x.reachableAtLength d i).toNat)
    (hinput : TransitionColumns x s)
    (hfalseBefore : s.regs falseColumns + x.states * x.states ≤ scratch)
    (htrueBefore : s.regs trueColumns + x.states * x.states ≤ scratch)
    (hspace : current + x.states + x.states ≤ scratch)
    (hfit : Fits w (scratch + x.states + x.states)) (hdfit : Fits w (d + 1)) :
    ∃ y, ExecWithin w makeLiveRow s y (liveRowSteps x) ∧
      y.regs liveRow = current + x.states ∧ y.regs depth = d + 1 ∧
      (∀ i : Fin x.states,
        y.mem (current + x.states + i.val) = (x.reachableAtLength (d + 1) i).toNat) ∧
      ∀ a, (a < current + x.states ∨ current + x.states + x.states ≤ a) →
        (a < scratch ∨ scratch + x.states + x.states ≤ a) → y.mem a = s.mem a := by
  have hc : Fits w (current + x.states) := hfit.of_le (by omega)
  have hcolsStart : TransitionColumns x ((s.set currentRow current).set outputRow scratch) :=
    ⟨hinput.false_read, hinput.true_read⟩
  apply WP.exists_execWithin
  unfold makeLiveRow
  wram_exec [hcur, hfalse]
  wram_call (makeWitnessPair_spec x (x.reachableAtLength d))
    [hm, hcur, hfalse, hfit, hrow, hcolsStart, hfalseBefore, htrueBefore, hspace]
    with y₁ ⟨_, hy₁false, hy₁true, hframe₁⟩
  have hy₁live : y₁.regs liveRow = current := by regs_frame
  have hy₁m : y₁.regs m = x.states := by regs_frame
  have hy₁f : y₁.regs falseLive = scratch := by regs_frame
  have hy₁t : y₁.regs trueLive = scratch + x.states := by regs_frame
  have hy₁zero : y₁.regs zero = 0 := by regs_frame
  have hy₁one : y₁.regs one = 1 := by regs_frame
  have hy₁depth : y₁.regs depth = d := by regs_frame
  have hmax : max (max scratch (scratch + x.states)) (current + x.states) =
      scratch + x.states := by
    rw [max_eq_right (show scratch ≤ scratch + x.states by omega), max_eq_left (by omega)]
  have hw (i : ℕ) (hi : i < x.states) :
      Fits w (y₁.mem (scratch + i)) ∧ Fits w (y₁.mem (scratch + x.states + i)) := by
    rw [hy₁false ⟨i, hi⟩, hy₁true ⟨i, hi⟩]
    exact ⟨hfit.of_le ((witnessValue_le ..).trans (by omega)),
      hfit.of_le ((witnessValue_le ..).trans (by omega))⟩
  wram_exec [hy₁f, hy₁t, hy₁live, hy₁m, hc]
  wram_call (writeMembershipRow_spec (count := x.states) (left := scratch)
      (right := scratch + x.states) (output := current + x.states))
    [hy₁m, hy₁zero, hy₁one, hmax, hfit, hw, hspace] with y₂ ⟨hvalues, hframe₂⟩
  · have hy₂out : y₂.regs outputRow = current + x.states := by regs_frame
    have hy₂depth : y₂.regs depth = d := by regs_frame
    have hy₂one : y₂.regs one = 1 := by regs_frame
    wram_exec [hy₂out, hy₂depth, hy₂one, hdfit]
    refine ⟨by unfold liveRowSteps; omega, by wram_simp, by wram_simp, ?_, ?_⟩
    · intro i
      apply (hvalues i.val i.isLt).trans
      change membershipBit (y₁.mem (scratch + i.val))
        (y₁.mem (scratch + x.states + i.val)) = _
      rw [hy₁false i, hy₁true i, membershipBit_witnesses]
    · intro a ha hs
      exact (hframe₂ a ha).trans (hframe₁ a hs)

private theorem TransitionColumns.frame {x : Instance} {s y : Data 84}
    {table : ℕ} (h : TransitionColumns x s)
    (hfalse : y.regs falseColumns = s.regs falseColumns)
    (htrue : y.regs trueColumns = s.regs trueColumns)
    (hf : s.regs falseColumns + x.states * x.states ≤ table)
    (ht : s.regs trueColumns + x.states * x.states ≤ table)
    (hmem : ∀ a < table, y.mem a = s.mem a) :
    TransitionColumns x y := by
  have ha (q i : Fin x.states) : x.states * q.val + i.val < x.states * x.states := by
    rw [Nat.mul_comm x.states q.val]
    exact List.mul_add_lt_sq q.isLt i.isLt
  constructor
  · intro q i
    rw [hfalse, hmem _ (by have := ha q i; omega)]
    exact h.false_read q i
  · intro q i
    rw [htrue, hmem _ (by have := ha q i; omega)]
    exact h.true_read q i

private def liveTableSteps (x : Instance) : ℕ :=
  (7 * x.states + 3) + 2 + x.length * (liveRowSteps x + 2) + 2

private theorem prepareLiveTable_preserves {i : Fin 84} (hlo : 20 ≤ i.val)
    (hhi : i.val < 50 ∨ 78 ≤ i.val) :
    prepareLiveTable.Preserves i := by
  have hwitness : callWitnessRow.Preserves i := by
    unfold callWitnessRow
    apply Code.preserves_rename_of_forall_ne
    intro j h
    have hj := j.isLt
    have he := congrArg Fin.val h
    change j.val = i.val at he
    omega
  simp only [prepareLiveTable, fillInitialRow, makeLiveRow, makeWitnessPair, writeMembershipRow,
    Code.Preserves, Op.dest, Op.bin, hwitness, true_and]
  repeat' apply And.intro
  all_goals
    intro he
    first
    | contradiction
    | have hai := congrArg Fin.val (Option.some.inj he)
      norm_num [reg, state, addr, depth, liveRow, currentRow, outputRow, arg0, arg1, arg9,
        arg10, arg11, sampleEnd, flag, tmp] at hai
      omega

private theorem prepareLiveTable_spec (x : Instance) (s : Data 84) (w table scratch : ℕ)
    (hm : s.regs m = x.states) (hn : s.regs n = x.length)
    (hstart : s.regs startState = x.start.val) (hbase : s.regs liveTable = table)
    (hf : s.regs falseLive = scratch) (ht : s.regs trueLive = scratch + x.states)
    (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hinput : TransitionColumns x s)
    (hfalseBefore : s.regs falseColumns + x.states * x.states ≤ table)
    (htrueBefore : s.regs trueColumns + x.states * x.states ≤ table)
    (hspace : table + (x.length + 1) * x.states ≤ scratch)
    (hfit : Fits w (scratch + x.states + x.states)) (hnfit : Fits w x.length) :
    ∃ y, ExecWithin w prepareLiveTable s y (liveTableSteps x) ∧ TransitionColumns x y ∧
      ∀ d ≤ x.length, ∀ i : Fin x.states,
        y.mem (table + d * x.states + i.val) = (x.reachableAtLength d i).toNat := by
  have htable : Fits w (table + x.states) := hfit.of_le (by
    rw [Nat.add_mul, one_mul] at hspace
    omega)
  have keep (i : Fin 84) (lo : 20 ≤ i.val) (hi : i.val < 50) :
      prepareLiveTable.Preserves i := prepareLiveTable_preserves lo (Or.inl hi)
  let P (d : ℕ) (u : Data 84) :=
    (∀ i, prepareLiveTable.Preserves i → u.regs i = s.regs i) ∧
    u.regs liveRow = table + d * x.states ∧ TransitionColumns x u ∧
    ∀ k ≤ d, ∀ i : Fin x.states,
      u.mem (table + k * x.states + i.val) = (x.reachableAtLength k i).toNat
  apply WP.exists_execWithin
  unfold prepareLiveTable
  wram_call (fillInitialRow_spec x s table w hm hstart hbase hzero hone htable)
    with y₀ ⟨hrow₀, hframe₀⟩
  have hframe (i : Fin 84) (hi : prepareLiveTable.Preserves i) :
      y₀.regs i = s.regs i := by
    -- Every register preserved by the complete setup is preserved by the initial row loop.
    exact (by assumption : ExecWithin w fillInitialRow s y₀ (7 * x.states + 3)).regs_eq hi.1
  have hy₀base : y₀.regs liveTable = table := by regs_frame
  have hy₀zero : y₀.regs zero = 0 := by regs_frame
  have hy₀n : y₀.regs n = x.length := by regs_frame
  wram_exec [hy₀base, hy₀zero, fits_zero w]
  refine WP.of_spec (ExecWithin.loop_count (N := x.length) (T := liveRowSteps x) P
      (fun _ hu => (hu.1 n (keep n (by decide) (by decide))).trans hn)
      ?_ (by wram_simp [Nat.zero_le]) ?_) ?_
  · intro u hu hi
    obtain ⟨hregs, hcur, huCols, huRows⟩ := hu
    let d := u.regs depth
    let current := table + d * x.states
    have huSpace : current + x.states + x.states ≤ scratch := by
      have hh := Nat.mul_le_mul_right x.states (show d + 2 ≤ x.length + 1 by omega)
      simp only [Nat.add_mul, Nat.two_mul, one_mul, d] at hh
      simp only [Nat.add_mul, one_mul] at hspace
      dsimp only [current, d]
      omega
    have huF : u.regs falseColumns + x.states * x.states ≤ scratch := by
      rw [hregs falseColumns (keep falseColumns (by decide) (by decide))]
      omega
    have huT : u.regs trueColumns + x.states * x.states ≤ scratch := by
      rw [hregs trueColumns (keep trueColumns (by decide) (by decide))]
      omega
    have hm' := (hregs m (keep m (by decide) (by decide))).trans hm
    have hf' := (hregs falseLive (keep falseLive (by decide) (by decide))).trans hf
    have ht' := (hregs trueLive (keep trueLive (by decide) (by decide))).trans ht
    have hz' := (hregs zero (keep zero (by decide) (by decide))).trans hzero
    have ho' := (hregs one (keep one (by decide) (by decide))).trans hone
    obtain ⟨y, hy, hyCur, hyDepth, hyRow, hyMem⟩ :=
      makeLiveRow_spec x d u w current scratch hm' rfl hcur hf' ht' hz' ho'
        (huRows d le_rfl) huCols huF huT huSpace hfit (hnfit.of_le (by omega))
    have hnewCur : current + x.states = table + (d + 1) * x.states := by
      rw [Nat.add_mul, one_mul, ← Nat.add_assoc]
    have frame (i : Fin 84) (hi : prepareLiveTable.Preserves i) :
        y.regs i = u.regs i := by
      exact hy.regs_eq hi.2.2.2
    refine ⟨y, hy, ⟨fun i hi => (frame i hi).trans (hregs i hi), hyCur.trans hnewCur,
      ?_, ?_⟩, hyDepth⟩
    · have hFalse := keep falseColumns (by decide) (by decide)
      have hTrue := keep trueColumns (by decide) (by decide)
      refine huCols.frame (table := table) (frame falseColumns hFalse) (frame trueColumns hTrue)
        (by rwa [hregs falseColumns hFalse]) (by rwa [hregs trueColumns hTrue]) ?_
      intro a ha
      exact hyMem _ (Or.inl (by dsimp only [current]; omega)) (Or.inl (by omega))
    · intro k hk i
      by_cases he : k = d + 1
      · rw [he, ← hnewCur]
        exact hyRow i
      · have hk' : k ≤ d := by omega
        have hle := Nat.mul_le_mul_right x.states hk'
        have hi' := i.isLt
        have hprev : table + k * x.states + i.val < current + x.states := by
          dsimp only [current]
          omega
        exact (hyMem _ (Or.inl hprev) (Or.inl (by omega))).trans (huRows k hk' i)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      have hd : i ≠ depth := fun h => hi.2.1 (congrArg some h.symm)
      have hl : i ≠ liveRow := fun h => hi.2.2.1 (congrArg some h.symm)
      simpa only [Data.set_regs, Function.update_of_ne hd, Function.update_of_ne hl]
        using hframe i hi
    · wram_simp [Nat.zero_mul, Nat.add_zero]
    · exact hinput.frame (table := table)
        (hframe falseColumns (keep falseColumns (by decide) (by decide)))
        (hframe trueColumns (keep trueColumns (by decide) (by decide)))
        hfalseBefore htrueBefore (fun a ha => hframe₀ a (Or.inl ha))
    · intro d hd i
      have he : d = 0 := by wram_simp at hd; omega
      subst d
      simpa only [Nat.zero_mul, Nat.add_zero, Data.set_mem] using hrow₀ i
  · rintro y ⟨⟨_, _, hc, hvalues⟩, _⟩
    refine ⟨?_, hc, hvalues⟩
    unfold liveTableSteps
    wram_simp
    omega

private def machineLayout (x : Instance) (p t : ℕ) : ScratchLayout :=
  scratchLayout x.states (cubicParameters x p) (keyAddress x + 2 * (8 * t + 1))

private theorem scratch_after_live (x : Instance) (p t : ℕ) :
    keyAddress x ≤ (machineLayout x p t).live₀ := by
  dsimp only [machineLayout, scratchLayout]
  omega

private theorem input_stateCount_fits {x : Instance} {p t w : ℕ}
    (hw : countNFAWordWidth x p t ≤ w) :
    Fits w (7 + 2 * x.states * x.states) :=
  (scratch_fits x p t w hw).of_le (by
    have hh := scratch_after_live x p t
    change 7 + 2 * x.states * x.states ≤ (machineLayout x p t).endAddress
    dsimp only [machineLayout, scratchLayout, keyAddress] at hh ⊢
    omega)

private theorem input_lengthParameter_fits {x : Instance} {p t w : ℕ}
    (hw : countNFAWordWidth x p t ≤ w) : Fits w x.length := by
  apply smallValue_fits _ _ _ _ _ hw
  let scale := p + t + x.length + x.states + (cubicParameters x p).sampleCap +
    rateMultiplierBound x (cubicParameters x p) + estimateKeyWidth x (cubicParameters x p) + 1
  change x.length ≤ 128 * scale ^ 3
  have hs : 1 ≤ scale := by dsimp [scale]; omega
  calc
    _ ≤ scale := by dsimp [scale]; omega
    _ ≤ scale ^ 3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hs (by decide : 1 ≤ 3)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

private def preprocessingSteps (x : Instance) (p : ℕ) : ℕ :=
  20 + (parameterSteps x p + (34 + liveTableSteps x))

private theorem prepareMachine_spec (x : Instance) (p t w : ℕ)
    (hw : countNFAWordWidth x p t ≤ w) :
    ∃ y, ExecWithin w prepareMachine (Data.init (countNFAInput x p t)) y
        (preprocessingSteps x p) ∧
      ParametersLoaded x p t y ∧
      ScratchAllocated y (machineLayout x p t) ∧
      y.regs replicas = (cubicParameters x p).batchSize * (cubicParameters x p).batches ∧
      TransitionColumns x y ∧
      ∀ d ≤ x.length, ∀ i : Fin x.states,
        y.mem (y.regs liveTable + d * x.states + i.val) = (x.reachableAtLength d i).toNat := by
  let input := Data.init (countNFAInput x p t) (r := 84)
  let table := 7 + 2 * x.states * x.states
  let layout := machineLayout x p t
  obtain ⟨s₁, h₁, hm₁, hz₁, ho₁, ht₁, hheader⟩ :=
    loadInput_spec x p t w (input_stateCount_fits hw)
  obtain ⟨s₂, h₂, hm₂, hloaded⟩ := setParameters_spec x p t w s₁ hw hheader hz₁ ho₁ ht₁
  have hfit : Fits w layout.endAddress := scratch_fits x p t w hw
  obtain ⟨s₃, h₃, hm₃, hrep, halloc, hloaded'⟩ := allocateCore_spec x p t w s₂ hloaded hfit
  have hin : s₃.mem = input.mem := hm₃.trans (hm₂.trans hm₁)
  have hcolumns : TransitionColumns x s₃ := by
    constructor
    · intro q i
      rw [hloaded'.false_eq, hin]
      have h := input_columns x p t false i q
      cases hb : x.transition i false q <;> simpa [input, hb] using h
    · intro q i
      rw [hloaded'.true_eq, hin]
      have h := input_columns x p t true i q
      cases hb : x.transition i true q <;> simpa [input, hb] using h
  have hfalse : s₃.regs falseColumns + x.states * x.states ≤ table := by
    rw [hloaded'.false_eq]
    dsimp only [table]
    nlinarith
  have htrue : s₃.regs trueColumns + x.states * x.states ≤ table := by
    rw [hloaded'.true_eq]
    dsimp only [table]
    nlinarith
  have hspace : table + (x.length + 1) * x.states ≤ layout.live₀ := scratch_after_live x p t
  have hscratch : s₃.regs trueLive = layout.live₀ + x.states := halloc.live₁_eq
  have hscratchFit : Fits w (layout.live₀ + x.states + x.states) := hfit
  obtain ⟨y, h₄, hcols', hlive⟩ := prepareLiveTable_spec x s₃ w table layout.live₀
    hloaded'.states_eq hloaded'.length_eq hloaded'.start_eq hloaded'.live_eq
    halloc.live₀_eq hscratch hloaded'.zero_eq hloaded'.one_eq hcolumns
    hfalse htrue hspace hscratchFit (input_lengthParameter_fits hw)
  have frame (i : Fin 84) (lo : 20 ≤ i.val) (hi : i.val < 50 ∨ 78 ≤ i.val) :
      y.regs i = s₃.regs i :=
    h₄.regs_eq (prepareLiveTable_preserves lo hi)
  have hp : ParametersLoaded x p t y := by
    cases hloaded'
    constructor <;> rwa [frame _ (by decide) (by decide)]
  have ha : ScratchAllocated y layout := by
    cases halloc
    constructor <;> rwa [frame _ (by decide) (by decide)]
  refine ⟨y, h₁.seq (h₂.seq (h₃.seq h₄)), hp, ha, ?_, hcols', ?_⟩
  · rw [frame _ (by decide) (by decide)]
    exact hrep
  · rw [hp.live_eq]
    exact hlive

private theorem preprocessingSteps_le (x : Instance) (p : ℕ) (hn : 0 < x.length) :
    preprocessingSteps x p + 7 ≤ 320 * (cubicParameters x p).sampleCap * x.states ^ 2 := by
  let params := cubicParameters x p
  let c := params.sampleCap
  have hnB : x.length ≤ params.batchSize := by
    change x.length ≤ 128 * (x.length + 1) * (p + 1)^2
    exact (by omega : x.length ≤ 128 * (x.length + 1)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos p)))
  have hg : 1 ≤ params.batches := by change 1 ≤ 8 * _ + 1; omega
  have hnc : x.length ≤ c := by
    change x.length ≤ 32 * params.batchSize * params.batches * (1 + x.length * x.states)
    calc
      _ ≤ params.batchSize := hnB
      _ ≤ 32 * params.batchSize := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ 32 * params.batchSize * params.batches := Nat.le_mul_of_pos_right _ hg
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have hc : 1 ≤ c := hn.trans_le hnc
  have hm : 1 ≤ x.states := x.start.isLt.pos
  have hm2 : x.states ≤ x.states ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hm
  have hm2pos : 1 ≤ x.states ^ 2 := hm.trans hm2
  have hstep : liveRowSteps x + 2 ≤ 92 * x.states ^ 2 := by
    unfold liveRowSteps
    have he : 2 * (x.states * (12 * x.states + 12) + 10) + 12 * x.states + 10 + 2 =
        24 * x.states ^ 2 + 36 * x.states + 32 := by ring
    rw [he]
    omega
  have hl := Nat.mul_le_mul_right (x.states ^ 2) hnc
  have hmc : x.states ^ 2 ≤ c * x.states ^ 2 := Nat.le_mul_of_pos_left _ hc
  have hcm : c ≤ c * x.states ^ 2 := Nat.le_mul_of_pos_right _ hm2pos
  have hz : x.states ≤ c * x.states ^ 2 := hm2.trans hmc
  have h1 : 1 ≤ c * x.states ^ 2 := hm2pos.trans hmc
  have hparams := parameterSteps_le x p hn
  change 20 + (parameterSteps x p + (34 + liveTableSteps x)) + 7 ≤ 320 * c * x.states ^ 2
  rw [Nat.mul_assoc]
  unfold liveTableSteps
  calc
    _ ≤ 20 + (135 * c + (34 + (7 * x.states + 3 + 2 +
        x.length * (92 * x.states ^ 2) + 2))) + 7 := by
      exact Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.add_le_add hparams (Nat.add_le_add_left
          (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hstep) _) _) _)) _) _
    _ ≤ _ := by
      rw [show x.length * (92 * x.states ^ 2) = 92 * (x.length * x.states ^ 2) by ring]
      omega

private theorem countNFACode_empty_spec (x : Instance) (p t w : ℕ)
    (hw : countNFAWordWidth x p t ≤ w) (hzero : acceptedWordCount x = 0) :
    ∃ y, ExecWithin w countNFACode (Data.init (countNFAInput x p t)) y
        (preprocessingSteps x p + 6) ∧ y.regs 10 = 0 := by
  apply WP.exists_execWithin
  unfold countNFACode
  wram_call (prepareMachine_spec x p t w hw) with y ⟨hy, _, _, _, hrows⟩
  have hreach : x.reachableAtLength x.length x.accept = false :=
    Bool.eq_false_of_not_eq_true fun he => by
      have hh := (acceptedWordCount_pos_iff x).mpr he
      omega
  have hz := hrows x.length le_rfl x.accept
  rw [hreach] at hz
  have haddr : y.regs liveTable + x.length * x.states + x.accept.val < keyAddress x := by
    rw [hy.live_eq]
    unfold keyAddress
    rw [Nat.add_mul, one_mul]
    have := x.accept.isLt
    omega
  have hkeys : Fits w (keyAddress x) :=
    (scratch_fits x p t w hw).of_le ((scratch_after_live x p t).trans
      (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)))
  wram_exec (disch := exact hkeys.of_le (by omega))
    [hy.states_eq, hy.length_eq, hy.accept_eq, hy.zero_eq, hz]
  wram_simp [Nat.add_comm]

/-- On an empty accepted slice the native sampler halts with packed zero, with the cubic
sample-budget instruction bound. This is the deterministic precheck case of the sampler. -/
theorem countNFAProgram_halts_empty (x : Instance) (p t w : ℕ) (hn : 0 < x.length)
    (hw : countNFAWordWidth x p t ≤ w) (hzero : acceptedWordCount x = 0) :
    let T := 320 * (cubicParameters x p).sampleCap * x.states ^ 2
    let s : State 84 := ⟨0, Data.init (countNFAInput x p t)⟩
    RandHaltsWithin w countNFAProgram s T ∧
      (evalRand w countNFAProgram T s).map
        (fun cfg => match cfg with | .halted v _ => v | _ => 0) = PMF.pure 0 := by
  obtain ⟨y, hy, hv⟩ := countNFACode_empty_spec x p t w hw hzero
  have h := ExecRandLaw.of_execWithin (P := (· = y)) (f := fun z => z.regs 10) hy rfl
  have hb : preprocessingSteps x p + 6 + 1 ≤
      320 * (cubicParameters x p).sampleCap * x.states ^ 2 := by
    exact (by omega : preprocessingSteps x p + 6 + 1 ≤ preprocessingSteps x p + 7).trans
      (preprocessingSteps_le x p hn)
  obtain ⟨hhalt, _, _, hlaw⟩ := h.program 10 hb
    (fun cfg => match cfg with | .halted v _ => v | _ => 0) (fun _ _ => rfl)
  exact ⟨hhalt, hlaw.trans (congrArg PMF.pure hv)⟩

private def sourceRateAddress (s : Data 84) : ℕ :=
  s.regs oldRates + (s.regs source + s.regs source)

private def sourceMetaAddress (s : Data 84) : ℕ :=
  let slot := s.regs source * s.regs replicas + s.regs replica
  s.regs oldMeta + (slot + slot)

private structure SourceBankInputs (s y : Data 84) (start count : ℕ) : Prop where
  priorNum_eq : y.regs arg0 = s.regs priorNum
  priorDen_eq : y.regs arg1 = s.regs priorDen
  rateNum_eq : y.regs arg2 = s.mem (sourceRateAddress s)
  rateDen_eq : y.regs arg3 = s.mem (sourceRateAddress s + 1)
  inputStart_eq : y.regs arg8 = 2 * start
  inputEnd_eq : y.regs arg11 = 2 * (start + count)
  outputCursor_eq : y.regs arg9 = s.regs stageCount
  one_eq : y.regs arg10 = 1
  tagBase_eq : y.regs arg12 = s.regs witnesses + s.regs dest
  stride_eq : y.regs arg13 = s.regs m
  wanted_eq : y.regs arg14 = s.regs source + 1

private theorem loadSourceBank_spec (s : Data 84) (w start count : ℕ)
    (hone : s.regs one = 1) (hstart : s.mem (sourceMetaAddress s) = start)
    (hcount : s.mem (sourceMetaAddress s + 1) = count)
    (hRate : Fits w (sourceRateAddress s + 1)) (hMeta : Fits w (sourceMetaAddress s + 1))
    (hEnd : Fits w (2 * (start + count))) (hBase : Fits w (s.regs witnesses + s.regs dest))
    (hWanted : Fits w (s.regs source + 1)) :
    ∃ y, ExecWithin w loadSourceBank s y 22 ∧ y.mem = s.mem ∧
      SourceBankInputs s y start count := by
  have hFitAr := hRate.of_le (Nat.le_succ (sourceRateAddress s))
  have hFitAm := hMeta.of_le (Nat.le_succ (sourceMetaAddress s))
  unfold sourceRateAddress at hRate hFitAr
  unfold sourceMetaAddress at hMeta hFitAm hstart hcount
  have hFit : Fits w (max (sourceRateAddress s + 1)
      (max (sourceMetaAddress s + 1) (2 * (start + count)))) :=
    max_lt_iff.mpr ⟨hRate, max_lt_iff.mpr ⟨hMeta, hEnd⟩⟩
  dsimp only [sourceRateAddress, sourceMetaAddress] at hFit
  apply WP.exists_execWithin
  unfold loadSourceBank
  wram_exec (disch := exact hFit.of_le (by omega))
    [hone, hFitAr, hFitAm, hstart, hcount, hBase, hWanted]
  refine ⟨rfl, ?_⟩
  constructor <;> wram_simp [sourceRateAddress, sourceMetaAddress, two_mul]

private theorem stageSource_law (s : Data 84) (p q : Rate) (w start count output : ℕ)
    (flags : List Bool) (retained : List ℕ)
    (hone : s.regs one = 1) (hstart : s.mem (sourceMetaAddress s) = start)
    (hcount : s.mem (sourceMetaAddress s + 1) = count)
    (hpnum : s.regs priorNum = p.num) (hpden : s.regs priorDen = p.den)
    (hqnum : s.mem (sourceRateAddress s) = q.num) (hqden : s.mem (sourceRateAddress s + 1) = q.den)
    (hRate : Fits w (sourceRateAddress s + 1)) (hMeta : Fits w (sourceMetaAddress s + 1))
    (hWanted : Fits w (s.regs source + 1)) (hlen : flags.length = 2 * count)
    (hFirst : Fits w (2 * start + flags.length))
    (hCursor : s.regs stageCount = output + retained.length)
    (htags : ∀ i (hi : i < flags.length),
      decide (s.mem (s.regs witnesses + s.regs dest + (2 * start + i) * s.regs m) =
        s.regs source + 1) = flags[i])
    (hpre : Block.HoldsList output retained s.mem)
    (hbefore : s.regs witnesses + s.regs dest + (2 * start + flags.length) * s.regs m < output)
    (houtput : Fits w (output + retained.length + flags.length))
    (hn : Fits w (p.num * q.den)) (hd : Fits w (q.num * p.den)) :
    ExecRandLaw w stageSource s (fun y =>
      y.regs source = s.regs source + 1 ∧ output + retained.length ≤ y.regs stageCount ∧
      y.regs stageCount ≤ output + retained.length + flags.length ∧
      Modifies (Block.mk (output + retained.length) flags.length).footprint s.mem y.mem)
      (26 + 18 * flags.length) flags.length (openedOutput stageCount output)
      (thinDistribution p q (witnessReferences (2 * start) flags) retained) := by
  have hEnd : Fits w (2 * (start + count)) := by rwa [Nat.mul_add, ← hlen]
  have hBase : Fits w (s.regs witnesses + s.regs dest) := houtput.of_le (by omega)
  obtain ⟨mid, hmid, hmem, hin⟩ :=
    loadSourceBank_spec s w start count hone hstart hcount hRate hMeta hEnd hBase hWanted
  let ρ : Fin 17 → Fin 84 := Fin.castLE (by decide)
  have hρ : Function.Injective ρ := Fin.castLE_injective _
  let sub := mid.comap ρ
  have hmi : sub.mem = s.mem := hmem
  have htin : ∀ i (hi : i < flags.length),
      decide (sub.mem (s.regs witnesses + s.regs dest + (2 * start + i) * s.regs m) =
        s.regs source + 1) = flags[i] := by
    simpa only [hmi] using htags
  have hprefix : Block.HoldsList output retained sub.mem := hmi.symm ▸ hpre
  have hstop : sub.regs 11 = 2 * start + flags.length := by
    change mid.regs arg11 = _
    rw [hin.inputEnd_eq, hlen, Nat.mul_add]
  have hcore := thinTagged_law_from p q flags retained sub
    (hin.priorNum_eq.trans hpnum) (hin.priorDen_eq.trans hpden)
    (hin.rateNum_eq.trans hqnum) (hin.rateDen_eq.trans hqden)
    hin.one_eq hin.inputStart_eq hstop hin.tagBase_eq hin.stride_eq hin.wanted_eq
    (hin.outputCursor_eq.trans hCursor) htin hprefix hFirst hbefore houtput hn hd
  have hcall := hcore.rename hρ
  have hmidSource : mid.regs source = s.regs source :=
    hmid.regs_eq (by decide)
  have hmidOne : mid.regs one = 1 := (hmid.regs_eq (by decide)).trans hone
  have h :
      ExecRandLaw w stageSource s (fun y =>
        y.regs source = s.regs source + 1 ∧ output + retained.length ≤ y.regs stageCount ∧
        y.regs stageCount ≤ output + retained.length + flags.length ∧
        Modifies (Block.mk (output + retained.length) flags.length).footprint s.mem y.mem ∧
        y.regs stageCount = y.regs arg9) (22 + ((18 * flags.length + 2) + 2)) flags.length
        (openedOutput arg9 output)
        (thinDistribution p q (witnessReferences (2 * start) flags) retained) := by
    unfold stageSource callThinTagged
    apply ExecRandLaw.seq_det hmid
    apply ExecRandLaw.seq_det_right (T₁ := 18 * flags.length + 2) (T₂ := 2) hcall
    rintro z ⟨small, ⟨_, hlo, hhi, hmodify⟩, rfl⟩
    let extended := small.extend ρ mid
    have hsmall : extended.regs arg9 = small.regs 9 :=
      Data.extend_regs_of_eq hρ _ _ _ _ rfl
    have hsrc : extended.regs source = s.regs source := by
      exact (Data.extend_castLE_regs_of_le small mid source (by decide)).trans hmidSource
    have hone' : extended.regs one = 1 := by
      exact (Data.extend_castLE_regs_of_le small mid one (by decide)).trans hmidOne
    let y := (extended.set stageCount (extended.regs arg9)).set source (s.regs source + 1)
    have hfit : Fits w (BinOp.add.eval (extended.regs source) (extended.regs one)) := by
      simpa only [BinOp.eval, hsrc, hone'] using hWanted
    refine ⟨y, ?_, ?_, ?_⟩
    · have hcpy : ExecWithin w (.op (.copy stageCount arg9) : Code .standard 84)
          extended (extended.set stageCount (extended.regs arg9)) 1 := ExecWithin.copy
      have hadd : ExecWithin w (.op (.bin .add source source one) : Code .standard 84)
          (extended.set stageCount (extended.regs arg9)) y 1 := by
        have hfit' : Fits w (BinOp.add.eval
            ((extended.set stageCount (extended.regs arg9)).regs source)
            ((extended.set stageCount (extended.regs arg9)).regs one)) := hfit
        simpa only [BinOp.eval, Data.set_regs,
          Function.update_of_ne (by decide : source ≠ stageCount),
          Function.update_of_ne (by decide : one ≠ stageCount), hsrc, hone', y] using
          (ExecWithin.bin (d := source) (i := source) (j := one) hfit')
      exact hcpy.seq hadd
    · refine ⟨rfl, ?_, ?_, ?_⟩
      · simpa only [y, Data.set_regs, Function.update_of_ne (by decide : stageCount ≠ source),
          Function.update_self, hsmall] using hlo
      · simpa only [y, Data.set_regs, Function.update_of_ne (by decide : stageCount ≠ source),
          Function.update_self, hsmall] using hhi
      · refine ⟨?_, rfl⟩
        simpa only [y, Data.set_mem, extended, Data.extend_mem, hmi] using hmodify
    · rfl
  have h' := h.congr_observation (openedOutput stageCount output) (by
    intro y hy
    simp [openedOutput, hy.2.2.2.2])
  exact h'.mono (fun _ ⟨a, b, c, d, _⟩ => ⟨a, b, c, d⟩) (by omega) le_rfl

private theorem computePrior_spec (s : Data 84) (w states bound : ℕ)
    (live viaFalse viaTrue : ℕ → Bool) (rates : ℕ → Rate)
    (hm : s.regs m = states) (h1 : Fits w 1) (hn : Fits w states)
    (hliveFit : Fits w (s.regs liveRow + states))
    (hfFit : Fits w (s.regs falseColumns + s.regs dest * states + states))
    (htFit : Fits w (s.regs trueColumns + s.regs dest * states + states))
    (hrFit : Fits w (s.regs oldRates + 2 * states))
    (hlive : ∀ i < states, s.mem (s.regs liveRow + i) = if live i then 1 else 0)
    (hf : ∀ i < states, s.mem (s.regs falseColumns + s.regs dest * states + i) =
      if viaFalse i then 1 else 0)
    (ht : ∀ i < states, s.mem (s.regs trueColumns + s.regs dest * states + i) =
      if viaTrue i then 1 else 0)
    (hnumbers : ∀ i < states, s.mem (s.regs oldRates + 2 * i) = (rates i).num)
    (hdenoms : ∀ i < states, s.mem (s.regs oldRates + 2 * i + 1) = (rates i).den)
    (hbound : 1 ≤ bound) (hproducts : Fits w (bound * bound))
    (hrates : ∀ i < states, (rates i).num ≤ bound ∧ (rates i).den ≤ bound) :
    ∃ y, ExecWithin w computePrior s y (22 * states + 14) ∧ y.mem = s.mem ∧
      y.regs priorNum = (minimumLiveRate states live viaFalse viaTrue rates).num ∧
      y.regs priorDen = (minimumLiveRate states live viaFalse viaTrue rates).den := by
  let minimum := minimumLiveRate states live viaFalse viaTrue rates
  have hoff := hfFit.of_le (by omega : s.regs dest * states ≤ _)
  have hfa := hfFit.of_le (by omega : s.regs falseColumns + s.regs dest * states ≤ _)
  have hta := htFit.of_le (by omega : s.regs trueColumns + s.regs dest * states ≤ _)
  apply WP.exists_execWithin
  unfold computePrior callMinimum
  wram_exec [hm, hoff, hfa, hta]
  have hcall (x : Data 17)
      (hx7 : x.regs 7 = states) (hx8 : x.regs 8 = s.regs liveRow)
      (hx9 : x.regs 9 = s.regs falseColumns + s.regs dest * states)
      (hx10 : x.regs 10 = s.regs trueColumns + s.regs dest * states)
      (hx11 : x.regs 11 = s.regs oldRates) (hxmem : x.mem = s.mem) :
      ∃ y, ExecWithin w minimumRateCode x y (22 * states + 6) ∧
        y.mem = s.mem ∧ y.regs 0 = minimum.num ∧ y.regs 1 = minimum.den := by
    obtain ⟨y, hy, hmem, hnum, hden⟩ :=
      minimumRateCode_spec x hx7 h1 hn (hx8 ▸ hliveFit) (hx9 ▸ hfFit) (hx10 ▸ htFit)
        (hx11 ▸ hrFit) live viaFalse viaTrue rates
        (by simpa only [hx8, hxmem] using hlive) (by simpa only [hx9, hxmem] using hf)
        (by simpa only [hx10, hxmem] using ht) (by simpa only [hx11, hxmem] using hnumbers)
        (by simpa only [hx11, hxmem] using hdenoms) hbound hproducts hrates
    exact ⟨y, hy, hmem.trans hxmem, hnum, hden⟩
  wram_call hcall renamed (Fin.castLE_injective _) with y ⟨⟨hmem, hnum, hden⟩, _⟩
  wram_exec [hnum, hden]
  exact ⟨hmem, hnum, hden⟩

private theorem makeWitnessPair_preserves {i : Fin 84} (hi : 14 ≤ i.val)
    (hout : i ≠ outputRow) : makeWitnessPair.Preserves i := by
  have hw : callWitnessRow.Preserves i := by
    unfold callWitnessRow
    apply Code.preserves_rename_of_forall_ne
    intro j h
    have hj := j.isLt
    have he := congrArg Fin.val h
    change j.val = i.val at he
    omega
  simp only [makeWitnessPair, Code.Preserves, Op.dest, Op.bin, hw, true_and]
  repeat' apply And.intro
  all_goals
    intro he
    first
    | exact hout (Option.some.inj he).symm
    | have hv := congrArg Fin.val (Option.some.inj he)
      norm_num [reg, arg0, arg1, arg9, arg10, arg11] at hv
      omega

private theorem prepareExtensions_preserves {i : Fin 84} (hi : 14 ≤ i.val)
    (hs : i ≠ sample) (hc : i ≠ currentRow) (ho : i ≠ outputRow) :
    prepareExtensions.Preserves i := by
  have hw := makeWitnessPair_preserves hi ho
  simp only [prepareExtensions, Code.Preserves, Op.dest, Op.bin, hw, true_and]
  repeat' apply And.intro
  all_goals
    intro he
    first
    | exact hs (Option.some.inj he).symm
    | exact hc (Option.some.inj he).symm
    | exact ho (Option.some.inj he).symm

private def extensionAddress (base states i : ℕ) (b : Bool) : ℕ :=
  base + (2 * i + b.toNat) * states

private def witnessPairSteps (states : ℕ) : ℕ := 2 * (states * (12 * states + 12) + 10)

private theorem prepareExtensions_spec (x : Instance) (s : Data 84)
    (w count cache witness : ℕ) (rows : ℕ → Fin x.states → Bool)
    (hm : s.regs m = x.states) (hcount : s.regs oldCount = count) (hcache : s.regs oldCache = cache)
    (hwitness : s.regs witnesses = witness) (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hrows : ∀ i < count, ∀ j : Fin x.states,
      s.mem (cache + i * x.states + j.val) = (rows i j).toNat)
    (hcols : TransitionColumns x s)
    (hfalseBefore : s.regs falseColumns + x.states * x.states ≤ witness)
    (htrueBefore : s.regs trueColumns + x.states * x.states ≤ witness)
    (hbefore : cache + count * x.states ≤ witness)
    (hfit : Fits w (witness + (2 * count) * x.states)) (hcountFit : Fits w count) :
    ∃ y, ExecWithin w prepareExtensions s y (count * (witnessPairSteps x.states + 5) + 4) ∧
      (∀ i < count, ∀ b : Bool, ∀ j : Fin x.states,
        y.mem (extensionAddress witness x.states i b + j.val) =
          witnessValue x (rows i) b j) ∧
      ∀ a, a < witness ∨ witness + (2 * count) * x.states ≤ a → y.mem a = s.mem a := by
  have keep (i : Fin 84) (hi : 14 ≤ i.val)
      (hs : i ≠ sample) (hc : i ≠ currentRow) (ho : i ≠ outputRow) :
      prepareExtensions.Preserves i := prepareExtensions_preserves hi hs hc ho
  let P (k : ℕ) (u : Data 84) :=
    (∀ i, prepareExtensions.Preserves i → u.regs i = s.regs i) ∧
    u.regs outputRow = witness + (2 * k) * x.states ∧
    (∀ i < k, ∀ b : Bool, ∀ j : Fin x.states,
      u.mem (extensionAddress witness x.states i b + j.val) = witnessValue x (rows i) b j) ∧
    ∀ a, a < witness ∨ witness + (2 * k) * x.states ≤ a → u.mem a = s.mem a
  apply WP.exists_execWithin
  unfold prepareExtensions
  wram_exec [hzero, hwitness, fits_zero w]
  refine WP.of_spec (ExecWithin.loop_count (N := count) (T := witnessPairSteps x.states + 3) P
      (fun _ hu => (hu.1 oldCount (keep oldCount (by decide) (by decide) (by decide)
        (by decide))).trans hcount) ?_ (by wram_simp [Nat.zero_le]) ?_) ?_
  · intro u hu hi
    obtain ⟨hregs, hout, hlabels, hframe⟩ := hu
    let i := u.regs sample
    let out := witness + (2 * i) * x.states
    let input := cache + i * x.states
    change ∀ a, a < witness ∨ out ≤ a → u.mem a = s.mem a at hframe
    have hcarry : out + x.states + x.states = witness + (2 * (i + 1)) * x.states := by
      dsimp only [out]
      ring
    have hnext : Fits w (out + x.states + x.states) := hfit.of_le (by
      rw [hcarry]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi))) _)
    have hinput : input + x.states ≤ witness := by
      have hi' : i + 1 ≤ count := Nat.succ_le_of_lt hi
      have hh := Nat.mul_le_mul_right x.states hi'
      rw [Nat.add_mul, one_mul] at hh
      dsimp only [input, i] at *
      omega
    have hr : ∀ q : Fin x.states, u.mem (input + q.val) = (rows i q).toNat := by
      intro q
      exact (hframe _ (Or.inl (by have := q.isLt; omega))).trans (hrows i hi q)
    have keepF := keep falseColumns (by decide) (by decide) (by decide) (by decide)
    have keepT := keep trueColumns (by decide) (by decide) (by decide) (by decide)
    have hF := hregs falseColumns keepF
    have hT := hregs trueColumns keepT
    have hcu := hcols.frame hF hT hfalseBefore htrueBefore
      (fun a ha => hframe a (Or.inl ha))
    have hum := (hregs m (keep m (by decide) (by decide) (by decide) (by decide))).trans hm
    have huCache :=
      (hregs oldCache (keep oldCache (by decide) (by decide) (by decide) (by decide))).trans hcache
    have huOne :=
      (hregs one (keep one (by decide) (by decide) (by decide) (by decide))).trans hone
    have hdFit : Fits w (i + 1) := hcountFit.of_le (Nat.succ_le_of_lt hi)
    have haddress : Fits w input := hnext.of_le (by dsimp only [out]; omega)
    have hinMul : Fits w (i * x.states) := haddress.of_le (Nat.le_add_left _ _)
    have hBefore : input + x.states ≤ out := by dsimp only [out]; omega
    have hbf : u.regs falseColumns + x.states * x.states ≤ out := by rw [hF]; dsimp [out]; omega
    have hbt : u.regs trueColumns + x.states * x.states ≤ out := by rw [hT]; dsimp [out]; omega
    let v := (u.set currentRow (i * x.states)).set currentRow input
    have hvC : TransitionColumns x v := ⟨hcu.false_read, hcu.true_read⟩
    apply WP.exists_execWithin
    wram_exec [hum, huCache, ← show i = u.regs sample from rfl,
      ← show input = cache + i * x.states from rfl, hinMul, haddress]
    wram_call (makeWitnessPair_spec x (rows i) v w input out hum rfl hout
        hr hvC hBefore hbf hbt hnext)
      with y ⟨hyOut, hyF, hyT, hyFrame⟩
    have hSample : y.regs sample = i := by regs_frame
    have hOne : y.regs one = 1 := by regs_frame
    wram_exec [hSample, hOne, hdFit]
    refine ⟨by unfold witnessPairSteps; omega, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · intro r hr
      have hn : r ≠ sample := fun h => hr.1 (congrArg some h.symm)
      have hc : r ≠ currentRow := fun h => hr.2.2.1 (congrArg some h.symm)
      have hex : ExecWithin w makeWitnessPair v y (witnessPairSteps x.states) := by assumption
      have hv : v.regs r = u.regs r := by
        simp only [v, Data.set_regs, Function.update_of_ne hc]
      simpa only [Data.set_regs, Function.update_of_ne hn] using
        (hex.regs_eq hr.2.2.2.2.1).trans (hv.trans (hregs r hr))
    · exact hyOut.trans hcarry
    · intro j hj b q
      by_cases he : j = i
      · subst j
        cases b
        · simpa only [extensionAddress, Bool.toNat_false, Nat.add_zero, out, Data.set_mem]
            using hyF q
        · have he : extensionAddress witness x.states i true = out + x.states := by
            simp only [extensionAddress, Bool.toNat_true, out, Nat.add_mul, one_mul, Nat.add_assoc]
          rw [he]
          exact hyT q
      · have hjlt : j < i := by omega
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have htake : (2 * j + b.toNat + 1) * x.states ≤ (2 * i) * x.states :=
          Nat.mul_le_mul_right _ (by omega)
        have hloc : extensionAddress witness x.states j b + q.val < out := by
          rw [Nat.add_mul, one_mul] at htake
          have hq := q.isLt
          dsimp only [extensionAddress, out]
          omega
        exact (hyFrame _ (Or.inl hloc)).trans (hlabels j hjlt b q)
    · intro a ha
      change a < witness ∨ witness + (2 * (i + 1)) * x.states ≤ a at ha
      rw [← hcarry] at ha
      have he : witness ≤ out := Nat.le_add_right _ _
      exact (hyFrame a (by omega)).trans (hframe a (by omega))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      have hs : i ≠ sample := fun h => hi.1 (congrArg some h.symm)
      have ho : i ≠ outputRow := fun h => hi.2.1 (congrArg some h.symm)
      simp only [Data.set_regs, Function.update_of_ne hs, Function.update_of_ne ho]
    · wram_simp [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    · intro i hi
      wram_simp at hi
    · intros
      rfl
  · intro y ⟨⟨_, _, hlabels, hframe⟩, _⟩
    refine ⟨?_, hlabels, hframe⟩
    have he : witnessPairSteps x.states + 3 + 2 = witnessPairSteps x.states + 5 := by omega
    wram_simp [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.sub_zero, he]
    omega

private theorem replicaLengthSum_succ (size : ℕ → ℕ) (first count : ℕ) :
    replicaLengthSum size first (count + 1) =
      replicaLengthSum size first count + size (first + count) := by
  simp only [replicaLengthSum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem sumGroup_spec (s : Data 84) (w count first metaBase : ℕ) (size : ℕ → ℕ)
    (hb : s.regs beta = count) (hfirst : s.regs replica = first)
    (hmeta : s.regs stageMeta = metaBase) (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hsize : ∀ i < count, s.mem (metaBase + 2 * (first + i) + 1) = size (first + i))
    (hfit : Fits w (metaBase + 2 * (first + count) + 1))
    (hacc : ∀ i ≤ count, Fits w (replicaLengthSum size first i)) :
    ∃ y, ExecWithin w sumGroup s y (9 * count + 4) ∧ y.mem = s.mem ∧
      y.regs replica = first + count ∧ y.regs accum = replicaLengthSum size first count := by
  let P (k : ℕ) (u : Data 84) :=
    u.regs beta = count ∧ u.regs replica = first + k ∧ u.regs stageMeta = metaBase ∧
    u.regs one = 1 ∧ u.regs accum = replicaLengthSum size first k ∧ u.mem = s.mem
  apply WP.exists_execWithin
  unfold sumGroup
  wram_exec [hzero, fits_zero w]
  refine WP.of_spec (ExecWithin.loop_count (N := count) (T := 7) P
      (fun _ hu => hu.1) ?_ (by wram_simp [Nat.zero_le]) ?_) ?_
  · intro u hu hi
    obtain ⟨hub, hur, hum, huo, hua, humem⟩ := hu
    have hr : first + u.regs inGroup + (first + u.regs inGroup) =
        2 * (first + u.regs inGroup) := by omega
    have haddr : Fits w (metaBase + 2 * (first + u.regs inGroup) + 1) := hfit.of_le (by omega)
    have hread :
        u.mem (metaBase + 2 * (first + u.regs inGroup) + 1) = size (first + u.regs inGroup) := by
      rw [humem, hsize _ hi]
    have hacc' : Fits w
        (replicaLengthSum size first (u.regs inGroup) + size (first + u.regs inGroup)) :=
      replicaLengthSum_succ size first (u.regs inGroup) ▸ hacc _ (by omega)
    have he : first + u.regs inGroup + 1 = first + (u.regs inGroup + 1) := by omega
    apply WP.exists_execWithin
    unfold sumReplicaLength
    wram_exec (disch := exact haddr.of_le (by omega))
      [hub, hur, hum, huo, hua, hread, hacc', hr]
    exact ⟨⟨by wram_simp [hub], by wram_simp [he], by wram_simp [hum], by wram_simp [huo],
      (replicaLengthSum_succ ..).symm, humem⟩, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
    · wram_simp [hb]
    · wram_simp [hfirst, Nat.add_zero]
    · wram_simp [hmeta]
    · wram_simp [hone]
    · rfl
  · rintro y ⟨⟨_, hy, _, _, hsum, hmem⟩, _⟩
    exact ⟨by wram_simp [Nat.sub_zero]; omega, hmem, hy, hsum⟩

private theorem groupTotals_spec (s : Data 84)
    (w batch batches metaBase totalBase : ℕ) (size : ℕ → ℕ)
    (hb : s.regs beta = batch) (hg : s.regs gamma = batches)
    (hm : s.regs stageMeta = metaBase) (htotal : s.regs totals = totalBase)
    (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hinput : ∀ i < batch * batches, s.mem (metaBase + 2 * i + 1) = size i)
    (hmetaFit : Fits w (metaBase + 2 * (batch * batches) + 1))
    (htotalFit : Fits w (totalBase + batches))
    (hBefore : metaBase + 2 * (batch * batches) ≤ totalBase)
    (hacc : ∀ i < batches, ∀ k ≤ batch, Fits w (replicaLengthSum size (i * batch) k)) :
    ∃ y, ExecWithin w groupTotals s y (batches * (9 * batch + 9) + 4) ∧
      (∀ i < batches, y.mem (totalBase + i) = replicaLengthSum size (i * batch) batch) ∧
      ∀ a, a < totalBase ∨ totalBase + batches ≤ a → y.mem a = s.mem a := by
  let P (k : ℕ) (u : Data 84) :=
    (∀ i, groupTotals.Preserves i → u.regs i = s.regs i) ∧
    u.regs replica = k * batch ∧
    (∀ i < k, u.mem (totalBase + i) = replicaLengthSum size (i * batch) batch) ∧
    ∀ a, a < totalBase ∨ totalBase + k ≤ a → u.mem a = s.mem a
  apply WP.exists_execWithin
  unfold groupTotals
  wram_exec [hzero, fits_zero w]
  refine WP.of_spec (ExecWithin.loop_count (N := batches) (T := 9 * batch + 7) P
      (fun _ hu => (hu.1 gamma (by decide)).trans hg)
      ?_ (by wram_simp [Nat.zero_le]) ?_) ?_
  · intro u hu hi
    obtain ⟨hregs, hreplica, hrecorded, hframe⟩ := hu
    let i := u.regs group
    have huB : u.regs beta = batch := (hregs beta (by decide)).trans hb
    have huM : u.regs stageMeta = metaBase := (hregs stageMeta (by decide)).trans hm
    have huZ : u.regs zero = 0 := (hregs zero (by decide)).trans hzero
    have huO : u.regs one = 1 := (hregs one (by decide)).trans hone
    have huT : u.regs totals = totalBase := (hregs totals (by decide)).trans htotal
    have hreplicaEnd : i * batch + batch ≤ batch * batches := by
      have hh := Nat.mul_le_mul_right batch (show i + 1 ≤ batches by omega)
      rwa [Nat.add_mul, one_mul, Nat.mul_comm batches batch] at hh
    have hfit : Fits w (metaBase + 2 * (i * batch + batch) + 1) :=
      hmetaFit.of_le (by omega)
    have hread (j : ℕ) (hj : j < batch) :
        u.mem (metaBase + 2 * (i * batch + j) + 1) = size (i * batch + j) := by
      have hj' : i * batch + j < batch * batches := by omega
      exact (hframe _ (Or.inl (by omega))).trans (hinput _ hj')
    have hsFit : Fits w (i + 1) := htotalFit.of_le (by omega)
    have haddr : Fits w (totalBase + i) := htotalFit.of_le (by omega)
    apply WP.exists_execWithin
    unfold saveGroupTotal
    wram_call (sumGroup_spec u w batch (i * batch) metaBase size huB hreplica huM huZ huO
      hread hfit (hacc i hi)) with v ⟨hmem, hvReplica, hvAccum⟩
    have hvT : v.regs totals = totalBase := by regs_frame
    have hvO : v.regs one = 1 := by regs_frame
    have hvG : v.regs group = i := by regs_frame
    wram_exec [hvT, hvO, hvG, hvAccum, hsFit, haddr]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · intro r hr
      have hgrp : r ≠ group := fun he => hr.1 (congrArg some he.symm)
      have hAddr : r ≠ addr := fun he => hr.2.2.2.1 (congrArg some he.symm)
      have hv : ExecWithin w sumGroup u v (9 * batch + 4) := by assumption
      simpa only [Data.set_regs, Function.update_of_ne hgrp, Function.update_of_ne hAddr,
        Data.write_regs] using (hv.regs_eq hr.2.2.1).trans (hregs r hr)
    · rw [Nat.add_mul, one_mul]
      exact hvReplica
    · intro j hj
      change Function.update v.mem (totalBase + i) (replicaLengthSum size (i * batch) batch)
        (totalBase + j) = _
      by_cases he : j = i
      · rw [he, Function.update_self]
      · rw [Function.update_of_ne (by omega), hmem]
        exact hrecorded j (by omega)
    · intro a ha
      change Function.update v.mem (totalBase + i) (replicaLengthSum size (i * batch) batch) a =
        s.mem a
      rw [Function.update_of_ne (by omega), hmem]
      exact hframe a (by omega)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      have hg' : r ≠ group := fun he => hr.1 (congrArg some he.symm)
      have hr' : r ≠ replica := fun he => hr.2.1 (congrArg some he.symm)
      simp only [Data.set_regs, Function.update_of_ne hg', Function.update_of_ne hr']
    · wram_simp [Nat.zero_mul]
    · intro i hi
      wram_simp at hi
    · intros
      rfl
  · intro y ⟨⟨_, _, hvalues, hframe⟩, _⟩
    have he : 9 * batch + 7 + 2 = 9 * batch + 9 := by omega
    exact ⟨by wram_simp [Nat.sub_zero, he]; omega, hvalues, hframe⟩

private def upperCount (values : List ℕ) : ℕ :=
  (values.mergeSort (fun a b => decide (a ≤ b)))[values.length / 2]?.getD 0

private def destinationRateAddress (s : Data 84) : ℕ :=
  s.regs newRates + (s.regs dest + s.regs dest)

private theorem updateDestinationRate_spec (s : Data 84) (params : SamplerParameters) (p : Rate)
    (w metaBase totalBase bits : ℕ) (size : ℕ → ℕ)
    (hb : s.regs beta = params.batchSize) (hg : s.regs gamma = params.batches)
    (hbatch : 0 < params.batchSize) (hbatches : 0 < params.batches)
    (hm : s.regs stageMeta = metaBase) (htotal : s.regs totals = totalBase)
    (hscratch : s.regs totalsScratch = totalBase + params.batches)
    (hbReg : s.regs countBits = bits) (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hpnum : s.regs priorNum = p.num) (hpden : s.regs priorDen = p.den)
    (hinput : ∀ i < params.batchSize * params.batches,
      s.mem (metaBase + 2 * i + 1) = size i)
    (hmetaFit : Fits w (metaBase + 2 * (params.batchSize * params.batches) + 1))
    (htotalFit : Fits w (totalBase + 2 * params.batches))
    (hBefore : metaBase + 2 * (params.batchSize * params.batches) ≤ totalBase)
    (hacc : ∀ i < params.batches, ∀ k ≤ params.batchSize,
      Fits w (replicaLengthSum size (i * params.batchSize) k))
    (hkeys : ∀ v ∈ replicaBatchTotals params size, v < 2 ^ bits)
    (hbitsFit : Fits w bits) (h2 : Fits w 2)
    (hnFit : Fits w (p.num * params.batchSize))
    (hdFit : Fits w (p.den * upperCount (replicaBatchTotals params size)))
    (hrateFit : Fits w (destinationRateAddress s + 1)) :
    let next := p.update params.batchSize (upperCount (replicaBatchTotals params size)) hbatch
    ∃ y, ExecWithin w updateDestinationRate s y
        (params.batches * (9 * params.batchSize + 9) +
          Cslib.Algorithms.WordRAM.RadixSort.timeBound params.batches bits + 26) ∧
      y.regs nextNum = next.num ∧ y.regs nextDen = next.den ∧
      y.mem (destinationRateAddress s) = next.num ∧
      y.mem (destinationRateAddress s + 1) = next.den ∧
      ∀ a, a ≠ destinationRateAddress s → a ≠ destinationRateAddress s + 1 →
        (a < totalBase ∨ totalBase + 2 * params.batches ≤ a) → y.mem a = s.mem a := by
  let values := replicaBatchTotals params size
  let middle := upperCount values
  let next := p.update params.batchSize middle hbatch
  have hlen : values.length = params.batches := by simp [values, replicaBatchTotals]
  have hpositive : 0 < values.length := by simpa only [hlen] using hbatches
  have hWords (v : ℕ) (hv : v ∈ values) : Fits w v := by
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hv
    exact hi ▸ hacc i.val i.isLt _ le_rfl
  change ∃ _, _ ∧ _
  apply WP.exists_execWithin
  unfold updateDestinationRate callMedian callUpdate
  wram_call (groupTotals_spec s w _ _ _ _ size hb hg hm htotal hzero hone hinput hmetaFit
      (htotalFit.of_le (by omega)) hBefore hacc)
    with u ⟨hgroups, huFrame⟩
  have huG : u.regs gamma = params.batches := by regs_frame
  have huB : u.regs countBits = bits := by regs_frame
  have huT : u.regs totals = totalBase := by regs_frame
  have huS : u.regs totalsScratch = totalBase + params.batches := by regs_frame
  have hlist : Block.HoldsList totalBase values u.mem := by
    intro i
    have hi : i.val < params.batches := by simpa only [hlen] using i.isLt
    change u.mem (totalBase + i.val) = values[i.val]
    simpa only [values, replicaBatchTotals, List.getElem_ofFn] using hgroups i.val hi
  have medianSpec (u' : Data 16) (ul : u'.regs 0 = values.length) (us : u'.regs 1 = totalBase)
      (ud : u'.regs 2 = totalBase + values.length) (ub : u'.regs 12 = bits) (um : u'.mem = u.mem) :
      ∃ v, ExecWithin w Cslib.Algorithms.WordRAM.RadixSort.medianCode u' v
          (Cslib.Algorithms.WordRAM.RadixSort.timeBound params.batches bits + 4) ∧
        v.regs 10 = middle ∧
        ∀ a, a < totalBase ∨ totalBase + 2 * params.batches ≤ a → v.mem a = u.mem a := by
    obtain ⟨v, hv, hmed, hframe⟩ := Cslib.Algorithms.WordRAM.RadixSort.medianCode_spec
      values u' hpositive ul us ud ub (um.symm ▸ hlist) hkeys hWords
      (by simpa only [hlen] using htotalFit) hbitsFit h2
    refine ⟨v, by simpa only [hlen] using hv, hmed, fun a ha => ?_⟩
    rw [← um]
    apply hframe
    simp only [Block.mem_footprint, Block.Owns, hlen]
    omega
  wram_exec [huG, huB, huT, huS]
  wram_call medianSpec renamed (Fin.castLE_injective _) [hlen]
    with v ⟨⟨hvM, hvFrame⟩, _⟩
  have hvBeta : v.regs beta = params.batchSize := by regs_frame
  have hvNum : v.regs priorNum = p.num := by regs_frame
  have hvDen : v.regs priorDen = p.den := by regs_frame
  change v.regs arg10 = middle at hvM
  wram_exec [hvM, hvBeta, hvNum, hvDen]
  wram_call (Rate.updateCode_spec p) renamed (Fin.castLE_injective _)
    [hbatch, hnFit, hdFit] with z ⟨⟨hzMem, hzNum, hzDen⟩, _⟩
  have hzOne : z.regs one = 1 := by regs_frame
  have hzDest : z.regs dest = s.regs dest := by regs_frame
  have hzBase : z.regs newRates = s.regs newRates := by regs_frame
  wram_simp at hzNum hzDen
  have hNum : z.regs arg0 = next.num := hzNum
  have hDen : z.regs arg1 = next.den := hzDen
  have hdbl : Fits w (s.regs dest + s.regs dest) := hrateFit.of_le (by
    unfold destinationRateAddress
    omega)
  have hrate : Fits w (destinationRateAddress s) := hrateFit.of_le (Nat.le_succ _)
  have hrateEq : s.regs newRates + (s.regs dest + s.regs dest) = destinationRateAddress s := rfl
  wram_exec [hzOne, hzDest, hzBase, hNum, hDen, hdbl, hrateEq, hrate, hrateFit]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · wram_simp
    rfl
  · wram_simp
    rfl
  · intro a h₀ h₁ ht
    wram_simp [Function.update_of_ne h₀, Function.update_of_ne h₁]
    exact (congrFun hzMem a).trans ((hvFrame a ht).trans (huFrame a (by omega)))

private theorem copyRetainedSample_spec (s : Data 84) (w states witness cache nStored ref : ℕ)
    (hm : s.regs m = states) (hwitness : s.regs witnesses = witness)
    (hcache : s.regs newCache = cache) (hnStored : s.regs newCount = nStored)
    (href : s.mem (s.regs sample) = ref) (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hf : Fits w (max (witness + ref * states) (cache + nStored * states) + states))
    (hfields : ∀ i < states, Fits w (s.mem (witness + ref * states + i)))
    (hsep : witness + ref * states + states ≤ cache + nStored * states ∨
      cache + nStored * states + states ≤ witness + ref * states)
    (hnFit : Fits w (nStored + 1)) (hTotalFit : Fits w (s.regs total + 1))
    (hSampleFit : Fits w (s.regs sample + 1)) :
    ∃ y, ExecWithin w copyRetainedSample s y (12 * states + 12) ∧
      y.regs newCount = nStored + 1 ∧ y.regs total = s.regs total + 1 ∧
      y.regs sample = s.regs sample + 1 ∧
      (∀ i < states, y.mem (cache + nStored * states + i) =
        (decide (s.mem (witness + ref * states + i) ≠ 0)).toNat) ∧
      ∀ a, a < cache + nStored * states ∨ cache + nStored * states + states ≤ a →
        y.mem a = s.mem a := by
  let src := witness + ref * states
  let dst := cache + nStored * states
  have he : witness + ref * states = src := rfl
  have he' : cache + nStored * states = dst := rfl
  have hs : Fits w src := hf.of_le (by dsimp only [src]; omega)
  have ht : Fits w dst := hf.of_le (by dsimp only [dst]; omega)
  have hsMul : Fits w (ref * states) := hs.of_le (Nat.le_add_left _ _)
  have htMul : Fits w (nStored * states) := ht.of_le (Nat.le_add_left _ _)
  have hf' : Fits w (max (max src src) dst + states) := by
    simpa only [max_self] using hf
  apply WP.exists_execWithin
  unfold copyRetainedSample
  wram_exec [hm, hwitness, hcache, hnStored, href, he, he', hs, ht, hsMul, htMul]
  wram_call (writeMembershipRow_spec (count := states) (left := src) (right := src) (output := dst))
    [hm, hzero, hone, hf', hsep, hfields] with v ⟨hvals, hframe⟩
  have hvNew : v.regs newCount = nStored := by regs_frame
  have hvTotal : v.regs total = s.regs total := by regs_frame
  have hvS : v.regs sample = s.regs sample := by regs_frame
  have hvOne : v.regs one = 1 := by regs_frame
  wram_exec [hvNew, hvTotal, hvS, hvOne, hnFit, hTotalFit, hSampleFit]
  refine ⟨rfl, rfl, rfl, ?_, hframe⟩
  · intro i hi
    simpa only [membershipBit, or_self, Data.set_mem, src, dst] using hvals i hi

private structure SourcePlan where
  start : ℕ
  count : ℕ
  rate : Rate
  flags : List Bool
  count_eq : flags.length = 2 * count

private abbrev StageInputRegister (i : Fin 84) : Prop :=
  20 ≤ i.val ∧ (i.val < 50 ∨ i = dest ∨ i = replica ∨ i = priorNum ∨ i = priorDen ∨
      i = bankStart)

private theorem stageSource_preserves {i : Fin 84} (hi : StageInputRegister i) :
    stageSource.Preserves i := by
  obtain ⟨hl, hh⟩ := hi
  have ht : callThinTagged.Preserves i := by
    unfold callThinTagged
    apply Code.preserves_rename_of_forall_ne
    intro j he
    have hij := congrArg Fin.val he
    change j.val = i.val at hij
    have := j.isLt
    omega
  have hu : i.val < 50 ∨ i.val = 54 ∨ i.val = 55 ∨ i.val = 61 ∨ i.val = 62 ∨ i.val = 74 := by
    rcases hh with hh | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hh
    all_goals decide
  simp only [stageSource, loadSourceBank, advanceSource, Code.Preserves, Op.dest, Op.bin, ht,
    true_and]
  repeat' apply And.intro
  all_goals
    intro he
    have hv := congrArg Fin.val (Option.some.inj he)
    norm_num [reg, addr, arg0, arg1, arg2, arg3, arg8, arg9, arg10, arg11, arg12, arg13, arg14,
      metaAddr, sample, sampleEnd, stageCount, source] at hv
    omega

private structure StageSourceAt (s : Data 84) (i output : ℕ) (b : SourcePlan) : Prop where
  old_start : s.mem (sourceMetaAddress (s.set source i)) = b.start
  old_count : s.mem (sourceMetaAddress (s.set source i) + 1) = b.count
  old_num : s.mem (sourceRateAddress (s.set source i)) = b.rate.num
  old_den : s.mem (sourceRateAddress (s.set source i) + 1) = b.rate.den
  meta_before : sourceMetaAddress (s.set source i) + 1 < output
  rate_before : sourceRateAddress (s.set source i) + 1 < output
  tags_before : s.regs witnesses + s.regs dest + (2 * b.start + b.flags.length) * s.regs m < output
  tags_eq : ∀ j (hj : j < b.flags.length),
    decide (s.mem (s.regs witnesses + s.regs dest + (2 * b.start + j) * s.regs m) = i + 1) =
      b.flags[j]

private noncomputable def stageFromSources (p : Rate) (bs : ℕ → SourcePlan) (i : ℕ)
    (retained : List ℕ) : PMF (List ℕ) :=
  thinDistribution p (bs i).rate (witnessReferences (2 * (bs i).start) (bs i).flags) retained

private theorem holds_openedOutput {r : ℕ} (cursor : Fin r) (output : ℕ) (s : Data r) :
    Block.HoldsList output (openedOutput cursor output s) s.mem := by
  intro i
  change s.mem (output + i.val) = (openedOutput cursor output s)[i.val]
  simp [openedOutput]

private theorem stageBank_law (s : Data 84) (w states output : ℕ) (p : Rate)
    (bs : ℕ → SourcePlan) (retained : List ℕ)
    (hm : s.regs m = states) (hs : s.regs source = 0) (hone : s.regs one = 1)
    (hpn : s.regs priorNum = p.num) (hpd : s.regs priorDen = p.den)
    (hcursor : s.regs stageCount = output + retained.length)
    (hprefix : Block.HoldsList output retained s.mem)
    (htable : ∀ i < states, StageSourceAt s i output (bs i))
    (hword : ∀ i < states, Fits w (2 * (bs i).start + (bs i).flags.length))
    (hn : ∀ i < states, Fits w (p.num * (bs i).rate.den))
    (hd : ∀ i < states, Fits w ((bs i).rate.num * p.den))
    (hstatesFit : Fits w states)
    (hfit : Fits w
      (output + retained.length + replicaLengthSum (fun i => (bs i).flags.length) 0 states)) :
    let budget := replicaLengthSum (fun i => (bs i).flags.length) 0 states
    ExecRandLaw w stageBank s (fun y =>
      y.regs source = states ∧ output + retained.length ≤ y.regs stageCount ∧
      y.regs stageCount ≤ output + retained.length + budget ∧
      Modifies (Block.mk (output + retained.length) budget).footprint s.mem y.mem)
      (28 * states + 18 * budget + 2) budget (openedOutput stageCount output)
      ((List.range states).foldlM (fun bank i => stageFromSources p bs i bank) retained) := by
  let used (i : ℕ) := replicaLengthSum (fun k => (bs k).flags.length) 0 i
  have hused (i : ℕ) : used (i + 1) = used i + (bs i).flags.length := by
    simp only [used, replicaLengthSum_succ, Nat.zero_add]
  have hmono : Monotone used := monotone_nat_of_le_succ (by
    intro i
    rw [hused]
    omega)
  let begin := output + retained.length
  let P (i : ℕ) (y : Data 84) :=
    (∀ r, StageInputRegister r → y.regs r = s.regs r) ∧
    begin ≤ y.regs stageCount ∧ y.regs stageCount ≤ begin + used i ∧
    Modifies (Block.mk begin (used i)).footprint s.mem y.mem
  let observe := openedOutput stageCount output
  have hstep (i : ℕ) (hi : i < states) (u : Data 84) (hui : u.regs source = i) (hu : P i u) :
      ExecRandLaw w stageSource u (fun y => P (i + 1) y ∧ y.regs source = i + 1)
        (26 + 18 * (bs i).flags.length) (bs i).flags.length observe
        (stageFromSources p bs i (observe u)) := by
    obtain ⟨hregs, hlo, hhi, hframe⟩ := hu
    have hm' := hregs m (by decide)
    have hW := hregs witnesses (by decide)
    have hD := hregs dest (by decide)
    have huMeta : sourceMetaAddress u = sourceMetaAddress (s.set source i) := by
      simp only [sourceMetaAddress, hui, hregs oldMeta (by decide), hregs replicas (by decide),
        hregs replica (by decide), Data.set_regs, Function.update_self,
        Function.update_of_ne (by decide : oldMeta ≠ source),
        Function.update_of_ne (by decide : replicas ≠ source),
        Function.update_of_ne (by decide : replica ≠ source)]
    have huRate : sourceRateAddress u = sourceRateAddress (s.set source i) := by
      simp only [sourceRateAddress, hui, hregs oldRates (by decide), Data.set_regs,
        Function.update_self, Function.update_of_ne (by decide : oldRates ≠ source)]
    let plan := bs i
    have hPlanLen : plan.flags.length = (bs i).flags.length := rfl
    have h := htable i hi
    have hbelow (a : ℕ) (ha : a < output) : u.mem a = s.mem a :=
      hframe a (by
        simp only [Block.mem_footprint, Block.Owns, begin]
        omega)
    have hmeta' : u.mem (sourceMetaAddress u) = plan.start := by
      rw [huMeta, hbelow _ (by have := h.meta_before; omega)]
      exact h.old_start
    have hcount' : u.mem (sourceMetaAddress u + 1) = plan.count := by
      rw [huMeta, hbelow _ h.meta_before]
      exact h.old_count
    have hnum' : u.mem (sourceRateAddress u) = plan.rate.num := by
      rw [huRate, hbelow _ (by have := h.rate_before; omega)]
      exact h.old_num
    have hden' : u.mem (sourceRateAddress u + 1) = plan.rate.den := by
      rw [huRate, hbelow _ h.rate_before]
      exact h.old_den
    have hbf := h.tags_before
    have ht (j : ℕ) (hj : j < plan.flags.length) :
        decide (u.mem (u.regs witnesses + u.regs dest + (2 * plan.start + j) * u.regs m) =
          u.regs source + 1) = plan.flags[j] := by
      rw [hW, hD, hm', hui, hbelow _]
      · exact h.tags_eq j hj
      · exact (Nat.add_le_add_left (Nat.mul_le_mul_right _
          (Nat.add_le_add_left hj.le _)) _).trans_lt hbf
    let savedBank := observe u
    have hpLen : output + savedBank.length = u.regs stageCount := by
      change output + (openedOutput stageCount output u).length = _
      simp only [openedOutput, List.length_ofFn]
      dsimp only [begin] at hlo
      omega
    have hshort : u.regs stageCount + plan.flags.length ≤ begin + used states := by
      have hh := hmono (Nat.succ_le_of_lt hi)
      rw [hused] at hh
      omega
    have hfit' : Fits w (output + savedBank.length + plan.flags.length) := hfit.of_le (by
      rw [hpLen]
      exact hshort)
    have hfa : Fits w (sourceRateAddress u + 1) := hfit.of_le (by
      rw [huRate]
      have := h.rate_before
      omega)
    have hfm : Fits w (sourceMetaAddress u + 1) := hfit.of_le (by
      rw [huMeta]
      have := h.meta_before
      omega)
    have hsrcFit : Fits w (u.regs source + 1) := hstatesFit.of_le (by omega)
    have hlaw := stageSource_law u p plan.rate w plan.start plan.count output plan.flags savedBank
      ((hregs one (by decide)).trans hone) hmeta' hcount' ((hregs priorNum (by decide)).trans hpn)
      ((hregs priorDen (by decide)).trans hpd) hnum' hden' hfa hfm hsrcFit plan.count_eq
      (hword i hi) hpLen.symm ht (holds_openedOutput stageCount output u)
      (by rw [hW, hD, hm']; exact hbf) hfit' (hn i hi) (hd i hi)
    refine hlaw.withRegisterFrame.mono ?_ le_rfl le_rfl
    intro y ⟨⟨hy, hlow, hhigh, hf⟩, hpres⟩
    rw [hpLen] at hlow hhigh hf
    refine ⟨⟨fun r hr => (hpres r (stageSource_preserves hr)).trans (hregs r hr),
      hlo.trans hlow, ?_, ?_⟩, hy.trans (congrArg (· + 1) hui)⟩
    · rw [hused]
      omega
    · intro a ha
      have ha' : a ∉ (Block.mk begin (used i)).footprint := by
        simp only [Block.mem_footprint, Block.Owns, hused] at ha ⊢
        omega
      have ha'' : a ∉ (Block.mk (u.regs stageCount) plan.flags.length).footprint := by
        simp only [Block.mem_footprint, Block.Owns, hused] at ha ⊢
        omega
      exact (hf a ha'').trans (hframe a ha')
  have hp : P 0 s := by
    refine ⟨fun _ _ => rfl, hcursor.ge, ?_, Modifies.refl _ _⟩
    have husedZero : used 0 = 0 := rfl
    rw [husedZero, Nat.add_zero]
    exact hcursor.le
  have h := ExecRandLaw.loop_range P observe (fun bank i => stageFromSources p bs i bank)
    (fun i => 26 + 18 * (bs i).flags.length) (fun i => (bs i).flags.length)
    (fun _ _ hy => (hy.1 m (by decide)).trans hm) hstep
    (first := 0) (count := states) (Nat.zero_add _) hs hp
  have hr : observe s = retained := openedOutput_eq hcursor hprefix
  have hsum : ((List.range states).map (fun i => (bs i).flags.length)).sum = used states := by
    simp only [used, replicaLengthSum, Nat.zero_add, List.sum_eq_foldl_nat, List.foldl_map]
  have hsumTime (xs : List ℕ) :
      (xs.map (fun n => 26 + 18 * n + 2)).sum = 28 * xs.length + 18 * xs.sum := by
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      omega
  have ht : ((List.range states).map (fun i => 26 + 18 * (bs i).flags.length + 2)).sum =
      28 * states + 18 * used states := by
    calc
      _ = (((List.range states).map (fun i => (bs i).flags.length)).map
          (fun n => 26 + 18 * n + 2)).sum := by simp only [List.map_map]; rfl
      _ = _ := by rw [hsumTime, List.length_map, List.length_range, hsum]
  simp only [← List.range_eq_range', hr, ht, hsum] at h
  exact h.mono (fun _ ⟨⟨_, a, b, c⟩, d⟩ => ⟨d, a, b, c⟩) le_rfl le_rfl

private def sourceEntries (b : SourcePlan) : List (ℕ × ℚ) :=
  (witnessReferences (2 * b.start) b.flags).map fun i => (i, b.rate.value)

private theorem stageFromSources_fold (p : Rate) (bs : ℕ → SourcePlan) (sources : List ℕ)
    (initial : List ℕ) :
    sources.foldlM (fun acc i => stageFromSources p bs i acc) initial =
      (ProbComp.eval (normalize p.value (sources.flatMap (sourceEntries ∘ bs)))).map
        (initial ++ ·) := by
  induction sources generalizing initial with
  | nil =>
    have h : normalize p.value ([] : List (ℕ × ℚ)) = pure [] :=
      normalize_commonPrior p.value 1 []
    simp [h]
  | cons i tail ih =>
    have hhead : stageFromSources p bs i initial =
        (ProbComp.eval (normalize p.value (sourceEntries (bs i)))).map (initial ++ ·) := by
      simp only [stageFromSources, thinDistribution, sourceEntries, ← normalize_commonPrior,
        ProbComp.eval_map]
    rw [List.foldlM_cons]
    change (stageFromSources p bs i initial).bind _ = _
    rw [hhead, PMF.bind_map]
    simp only [List.flatMap_cons, Function.comp_apply, normalize_append, bind_pure_comp,
      ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind]
    congr 1 with kept
    simp only [Function.comp_apply, ih, PMF.map_comp, List.append_assoc, Function.comp_def]

private def stageRecordAddress (s : Data 84) (r : ℕ) : ℕ := s.regs stageMeta + (r + r)

private def stagedBankAt (table r : ℕ) (s : Data 84) : List ℕ :=
  let pointer := s.mem (table + (r + r))
  let size := s.mem (table + (r + r) + 1)
  List.ofFn fun i : Fin size => s.mem (pointer + i.val)

private theorem stagedBankAt_eq {table r pointer : ℕ} {s : Data 84} {values : List ℕ}
    (hp : s.mem (table + (r + r)) = pointer)
    (hl : s.mem (table + (r + r) + 1) = values.length)
    (hm : Block.HoldsList pointer values s.mem) : stagedBankAt table r s = values := by
  apply List.ext_getElem
  · simp [stagedBankAt, hl]
  · intro j h₁ h₂
    simpa only [stagedBankAt, hp, hl, List.getElem_ofFn, Fin.val_cast] using hm.get j h₂

private structure StageReplicaPost (s y : Data 84) (bound : ℕ) : Prop where
  replica_eq : y.regs replica = s.regs replica + 1
  cursor_low : s.regs stageCount ≤ y.regs stageCount
  cursor_high : y.regs stageCount ≤ s.regs stageCount + bound
  pointer_eq : y.mem (stageRecordAddress s (s.regs replica)) = s.regs stageCount
  size_eq : y.mem (stageRecordAddress s (s.regs replica) + 1) =
    y.regs stageCount - s.regs stageCount
  written : Modifies (Block.mk (s.regs stageCount) bound).footprint
    s.mem (fun a =>
      if a = stageRecordAddress s (s.regs replica) ∨ a = stageRecordAddress s (s.regs replica) + 1
      then s.mem a else y.mem a)

private theorem saveStageBank_spec (s : Data 84) (w r table start stop : ℕ)
    (hr : s.regs replica = r) (hm : s.regs stageMeta = table)
    (hstart : s.regs bankStart = start) (hstop : s.regs stageCount = stop)
    (hone : s.regs one = 1)
    (hmeta : Fits w (table + (r + r) + 1)) (hstopFit : Fits w stop)
    (hrFit : Fits w (r + 1)) :
    ∃ y, ExecWithin w saveStageBank s y 7 ∧ y.regs replica = r + 1 ∧
      y.regs stageCount = stop ∧
      y.mem = Function.update (Function.update s.mem (table + (r + r)) start)
        (table + (r + r) + 1) (stop - start) := by
  have ha : Fits w (r + r) := hmeta.of_le (by omega)
  have hb : Fits w (table + (r + r)) := hmeta.of_le (by omega)
  have hc : Fits w (stop - start) := hstopFit.of_le (Nat.sub_le ..)
  unfold saveStageBank
  wram_exec [ha, hb, hc, hr, hm, hstart, hstop, hone, hmeta, hrFit]
  refine ⟨rfl, ?_, rfl⟩
  simpa only [Data.set_regs, Data.write_regs,
    Function.update_of_ne (by decide : stageCount ≠ metaAddr),
    Function.update_of_ne (by decide : stageCount ≠ bankLength),
    Function.update_of_ne (by decide : stageCount ≠ replica)] using hstop

private theorem stageReplicaPass_law (s : Data 84) (w states : ℕ) (p : Rate)
    (bs : ℕ → SourcePlan)
    (hm : s.regs m = states) (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hpn : s.regs priorNum = p.num) (hpd : s.regs priorDen = p.den)
    (htable : ∀ i < states, StageSourceAt s i (s.regs stageCount) (bs i))
    (hword : ∀ i < states, Fits w (2 * (bs i).start + (bs i).flags.length))
    (hn : ∀ i < states, Fits w (p.num * (bs i).rate.den))
    (hd : ∀ i < states, Fits w ((bs i).rate.num * p.den))
    (hstatesFit : Fits w states)
    (hfit : Fits w (s.regs stageCount + replicaLengthSum (fun i => (bs i).flags.length) 0 states))
    (hsep : s.regs stageCount + replicaLengthSum (fun i => (bs i).flags.length) 0 states ≤
      stageRecordAddress s (s.regs replica))
    (hrec : Fits w (stageRecordAddress s (s.regs replica) + 1))
    (hr : Fits w (s.regs replica + 1)) :
    let budget := replicaLengthSum (fun i => (bs i).flags.length) 0 states
    ExecRandLaw w stageReplicaPass s (StageReplicaPost s · budget)
      (28 * states + 18 * budget + 11) budget
      (stagedBankAt (s.regs stageMeta) (s.regs replica))
      (ProbComp.eval (normalize p.value ((List.range states).flatMap (sourceEntries ∘ bs)))) := by
  let base := s.regs stageCount
  let budget := replicaLengthSum (fun i => (bs i).flags.length) 0 states
  let record := stageRecordAddress s (s.regs replica)
  let u := (s.set bankStart base).set source 0
  have hprep : ExecWithin w prepareStageBank s u 2 := by
    unfold prepareStageBank
    wram_exec [hzero]
  have hregs (i : Fin 84) (hi₁ : i ≠ source) (hi₂ : i ≠ bankStart) :
      u.regs i = s.regs i := by
    simp [u, Data.set_regs, Function.update_of_ne hi₁, Function.update_of_ne hi₂]
  have hbu : u.regs bankStart = base := by
    simp [u, Data.set_regs, Function.update_of_ne (by decide : bankStart ≠ source)]
  have hsrc : u.regs source = 0 := by simp [u, Data.set_regs]
  have hmem : u.mem = s.mem := rfl
  have htable' (i : ℕ) (hi : i < states) : StageSourceAt u i base (bs i) := by
    obtain ⟨a, b, c, d, e, f, g, h⟩ := htable i hi
    have hmetaEq : sourceMetaAddress (u.set source i) =
        sourceMetaAddress (s.set source i) := by
      simp only [sourceMetaAddress, Data.set_regs, Function.update_self,
        Function.update_of_ne (by decide : oldMeta ≠ source),
        Function.update_of_ne (by decide : replicas ≠ source),
        Function.update_of_ne (by decide : replica ≠ source),
        hregs oldMeta (by decide) (by decide), hregs replicas (by decide) (by decide),
        hregs replica (by decide) (by decide)]
    have hrateEq : sourceRateAddress (u.set source i) =
        sourceRateAddress (s.set source i) := by
      simp only [sourceRateAddress, Data.set_regs, Function.update_self,
        Function.update_of_ne (by decide : oldRates ≠ source),
        hregs oldRates (by decide) (by decide)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | simpa only [hmetaEq, hrateEq, Data.set_mem, hmem] using a
      | simpa only [hmetaEq, hrateEq, Data.set_mem, hmem] using b
      | simpa only [hmetaEq, hrateEq, Data.set_mem, hmem] using c
      | simpa only [hmetaEq, hrateEq, Data.set_mem, hmem] using d
      | simpa only [hmetaEq] using e
      | simpa only [hrateEq] using f
      | simpa only [hregs witnesses (by decide) (by decide),
          hregs dest (by decide) (by decide), hregs m (by decide) (by decide)] using g
      | simpa only [hmem, hregs witnesses (by decide) (by decide),
          hregs dest (by decide) (by decide), hregs m (by decide) (by decide)] using h
  have hbank := stageBank_law u w states base p bs []
    ((hregs m (by decide) (by decide)).trans hm) hsrc
    ((hregs one (by decide) (by decide)).trans hone)
    ((hregs priorNum (by decide) (by decide)).trans hpn)
    ((hregs priorDen (by decide) (by decide)).trans hpd)
    (by simpa only [List.length_nil, Nat.add_zero] using hregs stageCount (by decide) (by decide))
    (fun i => Fin.elim0 i) htable' hword hn hd hstatesFit (by simpa only [List.length_nil,
      Nat.add_zero] using hfit)
  have hmap (μ : PMF (List ℕ)) : μ.map (fun xs => xs) = μ := PMF.map_id μ
  simp only [List.length_nil, Nat.add_zero, stageFromSources_fold, List.nil_append, hmap] at hbank
  have hin : ∀ i, StageInputRegister i → stageBank.Preserves i := by
    intro i hi
    exact stageSource_preserves hi
  have hsuf := ExecRandLaw.seq_det_right (Q := fun y => StageReplicaPost s y budget) (T₂ := 7)
    hbank.withRegisterFrame (c₂ := saveStageBank) (by
      intro y ⟨⟨_, hlo, hhi, hf⟩, hframe⟩
      have hyR := (hframe replica (hin replica (by decide))).trans
        (hregs replica (by decide) (by decide))
      have hyM := (hframe stageMeta (hin stageMeta (by decide))).trans
        (hregs stageMeta (by decide) (by decide))
      have hy1 := (hframe one (hin one (by decide))).trans
        ((hregs one (by decide) (by decide)).trans hone)
      have hyS := (hframe bankStart (hin bankStart (by decide))).trans hbu
      obtain ⟨z, he, hzR, hzC, hzMem⟩ := saveStageBank_spec y w _ _ _ _ hyR hyM hyS rfl
        hy1 hrec (hfit.of_le hhi) hr
      have hzMem' : z.mem =
          Function.update (Function.update y.mem record base)
            (record + 1) (y.regs stageCount - base) := hzMem
      have hptr : z.mem record = base := by
        rw [hzMem', Function.update_of_ne (by omega : record ≠ record + 1), Function.update_self]
      have hlen : z.mem (record + 1) = y.regs stageCount - base := by
        rw [hzMem', Function.update_self]
      refine ⟨z, he, ⟨hzR, by simpa only [hzC] using hlo, by simpa only [hzC] using hhi, hptr,
        by simpa only [hzC] using hlen, ?_⟩, ?_⟩
      · intro a ha
        change (if a = record ∨ a = record + 1 then s.mem a else z.mem a) = s.mem a
        by_cases h : a = record ∨ a = record + 1
        · exact ite_eq_left h
        · rw [ite_eq_right h, hzMem', Function.update_of_ne (fun he => h (Or.inr he)),
            Function.update_of_ne (fun he => h (Or.inl he))]
          exact hf a ha
      · apply openedOutput_eq (by
          rw [hzC]
          simp only [openedOutput, List.length_ofFn]
          omega)
        intro i
        have ha : base + i.val < record := by
          have hi := i.isLt
          simp only [openedOutput, List.length_ofFn] at hi
          omega
        have hne : base + i.val ≠ record := by omega
        have hne' : base + i.val ≠ record + 1 := by omega
        change z.mem (base + i.val) = (openedOutput stageCount base y)[i.val]
        rw [hzMem', Function.update_of_ne hne', Function.update_of_ne hne]
        exact holds_openedOutput stageCount base y i)
  have hout := (ExecRandLaw.seq_det hprep hsuf).congr_observation
    (stagedBankAt (s.regs stageMeta) (s.regs replica)) (by
      intro y hy
      exact stagedBankAt_eq hy.pointer_eq (hy.size_eq.trans (List.length_ofFn).symm)
        (holds_openedOutput stageCount base y))
  exact hout.mono (fun _ h => h) (by omega) le_rfl

private theorem saveRawKey_spec (s : Data 84) (w base begin idx : ℕ) (rate : Option Rate)
    (hbase : s.regs keyBase = base) (hkeys : s.regs keys = begin) (hrun : s.regs run = idx)
    (hone : s.regs one = 1)
    (hnum : s.regs arg0 = (rate.map Rate.num).getD 0)
    (hden : s.regs arg1 = (rate.map Rate.den).getD 0)
    (hbasePos : 0 < base) (hrate : ∀ q ∈ rate, q.num < base ∧ q.den < base)
    (hpack : Fits w (base ^ 5)) (haddr : Fits w (begin + idx)) (hidx : Fits w (idx + 1)) :
    ∃ y, ExecWithin w saveRawKey s y 16 ∧ y.regs run = idx + 1 ∧
      y.mem = Function.update s.mem (begin + idx) (estimateKey base rate) := by
  let num := (rate.map Rate.num).getD 0
  let den := (rate.map Rate.den).getD 0
  have hn : num < base := by
    cases rate with
    | none => exact hbasePos
    | some q => exact (hrate q (by simp)).1
  have hd : den < base := by
    cases rate with
    | none => exact hbasePos
    | some q => exact (hrate q (by simp)).2
  have he : (if num = 0 then 0 else packedEstimate base num den) = estimateKey base rate := by
    cases rate with
    | none => rfl
    | some q =>
      simp only [num, den, Option.map_some, Option.getD_some, estimateKey,
        Nat.ne_of_gt q.num_pos, ite_false]
  apply WP.exists_execWithin
  unfold saveRawKey callPack
  wram_exec [hnum, hden, hbase]
  wram_call packEstimateCode_spec renamed (Fin.castLE_injective _) [hn, hd, hpack]
    with v ⟨⟨hm, hk⟩, _⟩
  have hvK : v.regs keys = begin := by regs_frame
  have hvR : v.regs run = idx := by regs_frame
  have hv₁ : v.regs one = 1 := by regs_frame
  change v.regs arg4 = _ at hk
  have hvVal : v.regs arg4 = estimateKey base rate := hk.trans he
  wram_exec [hvK, hvR, hv₁, hvVal, haddr, hidx]
  have hvMem : v.mem = s.mem := hm
  refine ⟨rfl, ?_⟩
  change Function.update v.mem (begin + idx) (estimateKey base rate) = _
  rw [hvMem]

private def parseRate (num den : ℕ) : Option Rate :=
  if h : 0 < num ∧ num ≤ den then some ⟨num, den, h.1, h.2⟩ else none

private def rawCoreRate (s : Data 84) : Option Rate :=
  parseRate (s.regs arg0) (s.regs arg1)

private structure CoreRunPost (s y : Data 84) : Prop where
  run_eq : y.regs run = s.regs run
  keys_eq : y.regs keys = s.regs keys
  one_eq : y.regs one = s.regs one
  base_eq : y.regs keyBase = s.regs keyBase
  read_num : y.regs arg0 = ((rawCoreRate y).map Rate.num).getD 0
  read_den : y.regs arg1 = ((rawCoreRate y).map Rate.den).getD 0
  preserves_keys : ∀ a < s.regs arena, y.mem a = s.mem a

private theorem executeAndSave_law_of_core (x : Instance) (params : SamplerParameters)
    (s : Data 84) (w T R : ℕ)
    (hcore : ExecRandLaw w executeCore s (CoreRunPost s) T R rawCoreRate
      (ProbComp.eval (runCachedCoreRate x params)))
    (hbase : s.regs keyBase = 2 ^ estimateKeyWidth x params) (hone : s.regs one = 1)
    (hpack : Fits w ((2 ^ estimateKeyWidth x params) ^ 5))
    (haddr : Fits w (s.regs keys + s.regs run)) (hidx : Fits w (s.regs run + 1)) :
    let slot := s.regs keys + s.regs run
    ExecRandLaw w executeAndSave s (fun y =>
      y.regs run = s.regs run + 1 ∧
      ∀ a < s.regs arena, a ≠ slot → y.mem a = s.mem a)
      (T + 16) R (fun y => y.mem slot)
      ((ProbComp.eval (runCachedCoreRate x params)).map
        (estimateKey (2 ^ estimateKeyWidth x params))) := by
  let base := 2 ^ estimateKeyWidth x params
  let slot := s.regs keys + s.regs run
  have hc := ExecRandLaw.seq (T₂ := 16) (R₂ := 0)
    (Q := fun y => y.regs run = s.regs run + 1 ∧
      ∀ a < s.regs arena, a ≠ slot → y.mem a = s.mem a)
    (κ := fun rate => PMF.pure (estimateKey base rate))
    (f := fun y => y.mem slot)
    hcore.withSupport (by
      intro y ⟨hy, hrate⟩
      have hbounds (q : Rate) (hq : q ∈ rawCoreRate y) : q.num < base ∧ q.den < base := by
        have hsome : rawCoreRate y = some q := hq
        rw [hsome, eval_runCachedCoreRate] at hrate
        exact runCoreRate_fits_key x params hrate
      have hq : y.regs keys + y.regs run = slot := by rw [hy.keys_eq, hy.run_eq]
      obtain ⟨out, he, hrun, hmem⟩ := saveRawKey_spec y w base (s.regs keys) (s.regs run)
        (rawCoreRate y) (hy.base_eq.trans hbase) hy.keys_eq hy.run_eq (hy.one_eq.trans hone)
        hy.read_num hy.read_den (Nat.two_pow_pos _) hbounds hpack haddr hidx
      have hh : out.mem slot = estimateKey base (rawCoreRate y) := by
        rw [hmem, Function.update_self]
      have hframe (a : ℕ) (ha : a < s.regs arena) (ha' : a ≠ slot) : out.mem a = s.mem a := by
        rw [hmem, Function.update_of_ne ha', hy.preserves_keys a ha]
      exact (ExecRandLaw.of_execWithin he ⟨hrun, hframe⟩).congr_law (congrArg PMF.pure hh))
  simpa only [executeAndSave, Nat.add_zero, bind_pure_comp, PMF.map, Function.comp_def, base, slot]
    using hc

private abbrev StageSettings (i : Fin 84) : Prop :=
  20 ≤ i.val ∧ (i.val < 50 ∨ i = dest ∨ i = priorNum ∨ i = priorDen)

private theorem stageReplicaPass_preserves {i : Fin 84} (hi : StageSettings i) :
    stageReplicaPass.Preserves i := by
  obtain ⟨hl, hh⟩ := hi
  have hb : stageBank.Preserves i := by
    exact stageSource_preserves ⟨hl, by
      rcases hh with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  have hv : i.val < 50 ∨ i.val = 54 ∨ i.val = 61 ∨ i.val = 62 := by
    rcases hh with h | rfl | rfl | rfl
    · exact Or.inl h
    all_goals decide
  simp only [stageReplicaPass, prepareStageBank, saveStageBank, Code.Preserves, Op.dest, Op.bin, hb,
    true_and, ne_eq, reduceCtorEq, not_false_eq_true]
  repeat' apply And.intro
  all_goals
    intro he
    have hv' := congrArg Fin.val (Option.some.inj he)
    norm_num [reg, bankStart, source, metaAddr, bankLength, replica] at hv'
    omega

private theorem StageSourceAt.transfer {s y : Data 84} {i first finish : ℕ} {plan : SourcePlan}
    (h : StageSourceAt s i first plan) (hle : first ≤ finish)
    (hmem : ∀ a < first, y.mem a = s.mem a)
    (hmeta : y.regs oldMeta = s.regs oldMeta) (hrates : y.regs oldRates = s.regs oldRates)
    (hR : y.regs replicas = s.regs replicas) (hr : y.regs replica = s.regs replica)
    (hd : y.regs dest = s.regs dest) (hw : y.regs witnesses = s.regs witnesses)
    (hm : y.regs m = s.regs m) : StageSourceAt y i finish plan := by
  have ha : sourceMetaAddress (y.set source i) = sourceMetaAddress (s.set source i) := by
    simp only [sourceMetaAddress, Data.set_regs, Function.update_self, hmeta, hR, hr,
      Function.update_of_ne (by decide : oldMeta ≠ source),
      Function.update_of_ne (by decide : replicas ≠ source),
      Function.update_of_ne (by decide : replica ≠ source)]
  have hb : sourceRateAddress (y.set source i) = sourceRateAddress (s.set source i) := by
    simp only [sourceRateAddress, Data.set_regs, Function.update_self, hrates,
      Function.update_of_ne (by decide : oldRates ≠ source)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ha, hmem _ (Nat.lt_of_succ_lt h.meta_before)]
    exact h.old_start
  · simp only [ha, hmem _ h.meta_before]
    exact h.old_count
  · simp only [hb, hmem _ (Nat.lt_of_succ_lt h.rate_before)]
    exact h.old_num
  · simp only [hb, hmem _ h.rate_before]
    exact h.old_den
  · rw [ha]; exact h.meta_before.trans_le hle
  · rw [hb]; exact h.rate_before.trans_le hle
  · rw [hw, hd, hm]
    exact h.tags_before.trans_le hle
  · intro j hj
    rw [hw, hd, hm, hmem]
    · exact h.tags_eq j hj
    · exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left hj.le _)) _
        ).trans_lt h.tags_before

private theorem replicaLengthSum_eq_sum (f : ℕ → ℕ) (n : ℕ) :
    replicaLengthSum f 0 n = ((List.range n).map f).sum := by
  simp only [replicaLengthSum, Nat.zero_add, List.sum_eq_foldl_nat, List.foldl_map]

private theorem replicaLengthSum_mono (f : ℕ → ℕ) :
    Monotone (replicaLengthSum f 0) := monotone_nat_of_le_succ (by
  intro i
  simp only [replicaLengthSum_succ, Nat.zero_add]
  exact Nat.le_add_right ..)

private def stagedPrefix (table count : ℕ) (s : Data 84) : List (List ℕ) :=
  (List.range count).map fun i => stagedBankAt table i s

private structure StagePrefix (s : Data 84) (start table width limit : ℕ) (y : Data 84) : Prop
    where
  registers : ∀ i, StageSettings i → y.regs i = s.regs i
  cursor_low : start ≤ y.regs stageCount
  cursor_high : y.regs stageCount ≤ start + width
  frame : ∀ a, (a < start ∨ start + width ≤ a) → (a < table ∨ table + 2 * limit ≤ a) →
    y.mem a = s.mem a
  bank_bounds : ∀ i < limit, start ≤ y.mem (table + (i + i)) ∧
    y.mem (table + (i + i)) + y.mem (table + (i + i) + 1) ≤ y.regs stageCount
  count_eq : replicaLengthSum (fun i => (stagedBankAt table i y).length) 0 limit =
    y.regs stageCount - start

private theorem StageReplicaPost.frame {s y : Data 84} {width a : ℕ}
    (h : StageReplicaPost s y width)
    (hw : a < s.regs stageCount ∨ s.regs stageCount + width ≤ a)
    (h₁ : a ≠ stageRecordAddress s (s.regs replica))
    (h₂ : a ≠ stageRecordAddress s (s.regs replica) + 1) :
    y.mem a = s.mem a := by
  have hm := h.written a (by
    simp only [Block.mem_footprint, Block.Owns]
    omega)
  simpa only [ite_eq_right (not_or.mpr ⟨h₁, h₂⟩)] using hm

private theorem stageDestination_law (s : Data 84) (w states copies : ℕ) (p : Rate)
    (plans : ℕ → ℕ → SourcePlan)
    (hm : s.regs m = states) (hr : s.regs replicas = copies)
    (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hpn : s.regs priorNum = p.num) (hpd : s.regs priorDen = p.den)
    (hSource : ∀ r < copies, ∀ i < states,
      StageSourceAt (s.set replica r) i (s.regs stageSamples) (plans r i))
    (hword : ∀ r < copies, ∀ i < states,
      Fits w (2 * (plans r i).start + (plans r i).flags.length))
    (hn : ∀ r < copies, ∀ i < states, Fits w (p.num * (plans r i).rate.den))
    (hd : ∀ r < copies, ∀ i < states, Fits w ((plans r i).rate.num * p.den))
    (hstatesFit : Fits w states) (hcopiesFit : Fits w copies)
    (hroom : s.regs stageSamples +
      replicaLengthSum (fun r => replicaLengthSum (fun i => (plans r i).flags.length) 0 states)
        0 copies ≤ s.regs stageMeta)
    (hfit : Fits w (s.regs stageMeta + 2 * copies)) :
    let scan := fun r =>
      replicaLengthSum (fun i => (plans r i).flags.length) 0 states
    let totalScan := replicaLengthSum scan 0 copies
    ExecRandLaw w stageDestination s
      (StagePrefix s (s.regs stageSamples) (s.regs stageMeta) totalScan copies)
      ((28 * states + 13) * copies + 18 * totalScan + 4) totalScan
      (stagedPrefix (s.regs stageMeta) copies)
      ((List.range copies).mapM fun r =>
        ProbComp.eval (normalize p.value
          ((List.range states).flatMap (sourceEntries ∘ plans r)))) := by
  let base := s.regs stageSamples
  let table := s.regs stageMeta
  let scan (r : ℕ) := replicaLengthSum (fun i => (plans r i).flags.length) 0 states
  let used := replicaLengthSum scan 0
  change base + used copies ≤ table at hroom
  let I (r : ℕ) := StagePrefix s base table (used r) r
  let obs (y : Data 84) := stagedPrefix table (y.regs replica) y
  let draw (r : ℕ) := ProbComp.eval
    (normalize p.value ((List.range states).flatMap (sourceEntries ∘ plans r)))
  let transition (previous : List (List ℕ)) (r : ℕ) := (draw r).map (fun bank => previous ++ [bank])
  let u := (s.set replica 0).set stageCount base
  have hinit : ExecWithin w startStageDestination s u 2 := by
    unfold startStageDestination
    wram_exec [hzero]
  have hu0 : u.regs replica = 0 := by
    simp [u, Data.set_regs, Function.update_of_ne (by decide : replica ≠ stageCount)]
  have huC : u.regs stageCount = base := by simp [u, Data.set_regs]
  have hinitI : I 0 u := by
    refine ⟨?_, huC.ge, ?_, fun _ _ _ => rfl, by omega, ?_⟩
    · intro i hi
      have h₁ : i ≠ replica := by rintro rfl; exact (by decide : ¬StageSettings replica) hi
      have h₂ : i ≠ stageCount := by rintro rfl; exact (by decide : ¬StageSettings stageCount) hi
      simp [u, Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂]
    · simpa only [show used 0 = 0 from rfl, Nat.add_zero] using huC.le
    · simp [replicaLengthSum, huC]
  have hstep (r : ℕ) (hr' : r < copies) (y : Data 84) (hyR : y.regs replica = r) (hy : I r y) :
      ExecRandLaw w stageReplicaPass y (fun z => I (r + 1) z ∧ z.regs replica = r + 1)
        (28 * states + 18 * scan r + 11) (scan r) obs (transition (obs y) r) := by
    obtain ⟨hregs, hlo, hhi, hmem, hbanks, hcount⟩ := hy
    have hyM : y.regs stageMeta = table := hregs stageMeta (by decide)
    have hused : used (r + 1) = used r + scan r := by
      simp only [used, replicaLengthSum_succ, Nat.zero_add]
    have hmUsed : used (r + 1) ≤ used copies := replicaLengthSum_mono scan (by omega)
    have hsep : y.regs stageCount + scan r ≤ table := by omega
    have hrecord : stageRecordAddress y r = table + (r + r) := by
      rw [stageRecordAddress, hyM]
    have hbefore (a : ℕ) (ha : a < base) : y.mem a = (s.set replica r).mem a :=
      hmem a (Or.inl ha) (Or.inl (by omega))
    have hsource (i : ℕ) (hi : i < states) : StageSourceAt y i (y.regs stageCount) (plans r i) := by
      refine (hSource r hr' i hi).transfer hlo hbefore ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hregs oldMeta (by decide)
      · exact hregs oldRates (by decide)
      · exact hregs replicas (by decide)
      · simpa only [Data.set_regs, Function.update_self] using hyR
      · exact hregs dest (by decide)
      · exact hregs witnesses (by decide)
      · exact hregs m (by decide)
    have hrec : Fits w (stageRecordAddress y (y.regs replica) + 1) := hfit.of_le (by
      rw [hyR, hrecord]
      omega)
    have hfit' : Fits w (y.regs stageCount + scan r) :=
      hfit.of_le (hsep.trans (Nat.le_add_right ..))
    have hsep' : y.regs stageCount + scan r ≤ stageRecordAddress y (y.regs replica) := by
      rw [hyR, hrecord]
      omega
    have hRfit : Fits w (y.regs replica + 1) := hcopiesFit.of_le (by omega)
    have hl := stageReplicaPass_law y w states p (plans r) ((hregs m (by decide)).trans hm)
      ((hregs zero (by decide)).trans hzero) ((hregs one (by decide)).trans hone)
      ((hregs priorNum (by decide)).trans hpn) ((hregs priorDen (by decide)).trans hpd)
      hsource (hword r hr') (hn r hr') (hd r hr') hstatesFit hfit' hsep' hrec hRfit
    have hdestframe (z : Data 84) (hz : StageReplicaPost y z (scan r)) (a : ℕ)
        (ha : a < y.regs stageCount ∨ y.regs stageCount + scan r ≤ a)
        (ha' : a < table + (r + r) ∨ table + (r + r) + 2 ≤ a) : z.mem a = y.mem a :=
      hz.frame ha (by rw [hyR, hrecord]; omega) (by rw [hyR, hrecord]; omega)
    have hprev (z : Data 84) (hz : StageReplicaPost y z (scan r)) {i : ℕ} (hi : i < r) :
        stagedBankAt table i z = stagedBankAt table i y := by
      have hp := hbanks i hi
      have hptr := hdestframe z hz (table + (i + i)) (Or.inr (by omega)) (Or.inl (by omega))
      have hlen := hdestframe z hz (table + (i + i) + 1) (Or.inr (by omega)) (Or.inl (by omega))
      apply List.ext_getElem
      · simp only [stagedBankAt, List.length_ofFn, hlen]
      · intro j hj _
        simp only [stagedBankAt, List.getElem_ofFn, hptr]
        have hj' : j < (y.mem (table + (i + i) + 1)) := by
          simpa only [stagedBankAt, List.length_ofFn, hlen] using hj
        exact hdestframe z hz _ (Or.inl (by omega)) (Or.inl (by omega))
    refine ((hl.withRegisterFrame.map (fun v => obs y ++ [v])).congr_observation obs ?_
      ).mono ?_ le_rfl le_rfl
    · intro z ⟨hz, _⟩
      have hzR : z.regs replica = r + 1 := hz.replica_eq.trans (congrArg (· + 1) hyR)
      have hlist : stagedPrefix table r z = stagedPrefix table r y := by
        apply List.map_congr_left
        intro i hi
        exact hprev z hz (List.mem_range.mp hi)
      simp only [obs, hzR, stagedPrefix, hyR, List.range_succ, List.map_append,
        List.map_cons, List.map_nil]
      rw [show (List.range r).map (fun i => stagedBankAt table i z) =
        (List.range r).map (fun i => stagedBankAt table i y) from hlist]
      rw [hyM]
    · intro z ⟨hz, hpres⟩
      have hzLo := hz.cursor_low
      have hzHi : z.regs stageCount ≤ y.regs stageCount + scan r := hz.cursor_high
      refine ⟨⟨fun i hi => (hpres i (stageReplicaPass_preserves hi)).trans (hregs i hi),
        hlo.trans hzLo, by omega, ?_, ?_, ?_⟩, hz.replica_eq.trans (congrArg (· + 1) hyR)⟩
      · intro a ha ha'
        rw [hdestframe z hz a (by omega) (by omega)]
        exact hmem a (by omega) (by omega)
      · intro i hi
        by_cases hir : i = r
        · subst i
          have hp := hz.pointer_eq
          have hlen := hz.size_eq
          rw [hyR, hrecord] at hp hlen
          rw [hp, hlen]
          omega
        · have hil : i < r := by omega
          have hp := hbanks i hil
          rw [hdestframe z hz _ (Or.inr (by omega)) (Or.inl (by omega)),
            hdestframe z hz _ (Or.inr (by omega)) (Or.inl (by omega))]
          exact ⟨hp.1, hp.2.trans hzLo⟩
      · have hb : ∀ i ∈ List.range r, (stagedBankAt table i z).length =
            (stagedBankAt table i y).length := fun i hi =>
          congrArg List.length (hprev z hz (List.mem_range.mp hi))
        have hsz := hz.size_eq
        rw [hyR, hrecord] at hsz
        rw [replicaLengthSum_succ, Nat.zero_add, replicaLengthSum_eq_sum,
          List.map_congr_left hb, ← replicaLengthSum_eq_sum, hcount]
        rw [show (stagedBankAt table r z).length = z.mem (table + (r + r) + 1) by
          simp only [stagedBankAt, List.length_ofFn], hsz]
        omega
  have hloop := ExecRandLaw.loop_range I obs transition
    (fun r => 28 * states + 18 * scan r + 11) scan
    (fun _ _ h => (h.registers replicas (by decide)).trans hr) hstep
    (first := 0) (count := copies) (Nat.zero_add _) hu0 hinitI
  have htime (rs : List ℕ) :
      (rs.map (fun r => 28 * states + 18 * scan r + 11 + 2)).sum =
        (28 * states + 13) * rs.length + 18 * (rs.map scan).sum := by
    induction rs with
    | nil => simp
    | cons i rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_add, Nat.mul_one]
      omega
  have hdraw (rs : List ℕ) (initial : List (List ℕ)) :
      rs.foldlM transition initial = (rs.mapM draw).map (initial ++ ·) := by
    induction rs generalizing initial with
    | nil => simp
    | cons a rs ih =>
      simp only [List.foldlM_cons, List.mapM_cons]
      change (transition initial a).bind _ =
        ((draw a).bind fun bank => (rs.mapM draw).bind fun rest => PMF.pure (bank :: rest)).map _
      simp only [transition, PMF.bind_map, PMF.map_bind, PMF.pure_map, ih,
        Function.comp_def, List.append_assoc, List.singleton_append]
      rfl
  simp only [← List.range_eq_range', htime, List.length_range, ← replicaLengthSum_eq_sum, hdraw,
    obs, hu0, stagedPrefix, List.range_zero, List.map_nil, List.nil_append] at hloop
  have hmap (μ : PMF (List (List ℕ))) : μ.map (fun xs => xs) = μ := PMF.map_id μ
  rw [hmap] at hloop
  have hl := (ExecRandLaw.seq_det hinit hloop).congr_observation (stagedPrefix table copies) (by
    intro y hy
    simp only [hy.2, stagedPrefix])
  have ht : 2 + ((28 * states + 13) * copies + 18 * used copies + 2) ≤
      (28 * states + 13) * copies + 18 * used copies + 4 := by omega
  exact hl.mono (fun _ h => h.1) ht le_rfl

private def readCacheRow (states base index : ℕ) (s : Data 84) : Fin states → Bool :=
  fun i => decide (s.mem (base + index * states + i.val) ≠ 0)

private structure CopiedBank (s y : Data 84) (count : ℕ) : Prop where
  sample_eq : y.regs sample = s.regs sample + count
  stored_eq : y.regs newCount = s.regs newCount + count
  total_eq : y.regs total = s.regs total + count
  rows : ∀ i < count, ∀ j : Fin (s.regs m),
    y.mem (s.regs newCache + (s.regs newCount + i) * s.regs m + j.val) =
      (readCacheRow (s.regs m) (s.regs witnesses) (s.mem (s.regs sample + i)) s j).toNat
  frame : ∀ a, a < s.regs newCache + s.regs newCount * s.regs m ∨
    s.regs newCache + (s.regs newCount + count) * s.regs m ≤ a → y.mem a = s.mem a

private theorem copyFinishedBank_spec (s : Data 84) (w count : ℕ)
    (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hend : s.regs finishEnd = s.regs sample + count)
    (hwitness : ∀ i < count, Fits w
      (s.regs witnesses + (s.mem (s.regs sample + i) + 1) * s.regs m))
    (hfields : ∀ i < count, ∀ j < s.regs m, Fits w
      (s.mem (s.regs witnesses + s.mem (s.regs sample + i) * s.regs m + j)))
    (hout : Fits w (s.regs newCache + (s.regs newCount + count) * s.regs m))
    (hnew : Fits w (s.regs newCount + count)) (htotal : Fits w (s.regs total + count))
    (hendFit : Fits w (s.regs sample + count))
    (hsep : s.regs newCache + (s.regs newCount + count) * s.regs m ≤ s.regs witnesses)
    (hsample : s.regs newCache + (s.regs newCount + count) * s.regs m ≤ s.regs sample) :
    ∃ y, ExecWithin w copyFinishedBank s y (count * (12 * s.regs m + 14) + 2) ∧
      CopiedBank s y count := by
  let base := s.regs sample
  let states := s.regs m
  let witness := s.regs witnesses
  let begin := s.regs newCount
  let cache := s.regs newCache
  let start := cache + begin * states
  let stop := cache + (begin + count) * states
  change Fits w stop at hout
  change stop ≤ witness at hsep
  change stop ≤ base at hsample
  let ref (i : ℕ) := s.mem (base + i)
  let P (k : ℕ) (y : Data 84) :=
    (∀ i, copyRetainedSample.Preserves i → y.regs i = s.regs i) ∧ CopiedBank s y (k - base)
  have step (y : Data 84) (hy : P (y.regs sample) y) (hi : y.regs sample < base + count) :
      ∃ z, ExecWithin w copyRetainedSample y z (12 * states + 12) ∧
        P (y.regs sample + 1) z ∧ z.regs sample = y.regs sample + 1 := by
    obtain ⟨yr, h⟩ := hy
    let j := y.regs sample - base
    have hj : j < count := by
      have hh := h.sample_eq
      change y.regs sample = base + j at hh
      omega
    have hyS : y.regs sample = base + j := h.sample_eq
    have hyC : y.regs newCount = begin + j := h.stored_eq
    have hyM : y.regs m = states := yr m (by decide)
    have hyW : y.regs witnesses = witness := yr witnesses (by decide)
    have hyCache : y.regs newCache = cache := yr newCache (by decide)
    have part_le_total : cache + (begin + j + 1) * states ≤ stop := by
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_right
      omega
    have hcur : cache + (begin + j) * states ≤ stop := by
      apply le_trans _ part_le_total
      exact Nat.add_le_add_left (Nat.mul_le_mul_right states (Nat.le_succ _)) _
    have hframe (a : ℕ) (ha : stop ≤ a) : y.mem a = s.mem a :=
      h.frame a (Or.inr (hcur.trans ha))
    have hr : y.mem (y.regs sample) = ref j := by
      rw [hyS, hframe _ (hsample.trans (Nat.le_add_right ..))]
    have hW : Fits w (witness + ref j * states + states) := by
      simpa only [ref, states, witness, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        using hwitness j hj
    have hO : Fits w (cache + (begin + j) * states + states) := hout.of_le (by
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using part_le_total)
    have hmax : Fits w
        (max (witness + ref j * states) (cache + (begin + j) * states) + states) := by
      rcases le_total (witness + ref j * states) (cache + (begin + j) * states) with h | h
      · simpa only [max_eq_right h] using hO
      · simpa only [max_eq_left h] using hW
    have hsep' : cache + (begin + j) * states + states ≤ witness + ref j * states := by
      calc
        _ ≤ stop := by simpa only [Nat.add_mul, one_mul, Nat.add_assoc] using part_le_total
        _ ≤ witness + ref j * states := hsep.trans (Nat.le_add_right ..)
    have hn' : Fits w (begin + j + 1) := hnew.of_le (by omega)
    have ht' : Fits w (y.regs total + 1) := htotal.of_le (by
      have hh := h.total_eq
      change y.regs total = s.regs total + j at hh
      omega)
    have hs' : Fits w (y.regs sample + 1) := hendFit.of_le (by omega)
    obtain ⟨z, he, zC, zT, zS, zr, zf⟩ := copyRetainedSample_spec y w states witness cache
      (begin + j) (ref j) hyM hyW hyCache hyC hr
      ((yr zero (by decide)).trans hzero) ((yr one (by decide)).trans hone) hmax
      (fun a ha => by
        rw [hframe _ (by have := hsep; omega)]
        exact hfields j hj a ha)
      (Or.inr hsep') hn' ht' hs'
    have hnext : y.regs sample + 1 - base = j + 1 := by omega
    refine ⟨z, he, ⟨fun i hpres => (he.regs_eq hpres).trans (yr i hpres), ?_⟩, zS⟩
    rw [hnext]
    have hnextRow : cache + (begin + j) * states + states =
        cache + (begin + (j + 1)) * states := by ring
    have hstraight (i : ℕ) (hi : i < j) : cache + (begin + i + 1) * states ≤
        cache + (begin + j) * states := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · have hT := h.total_eq
      change y.regs total = s.regs total + j at hT
      omega
    · intro k hk a
      change z.mem (cache + (begin + k) * states + a.val) =
        (readCacheRow states witness (ref k) s a).toNat
      by_cases hkj : k = j
      · subst k
        rw [zr a.val a.isLt, readCacheRow, hframe _ (by have := hsep; omega)]
      · have hk' : k < j := by omega
        have hle := hstraight k hk'
        have hlt : cache + (begin + k) * states + a.val < cache + (begin + j) * states := by
          have ha := a.isLt
          rw [Nat.add_mul, one_mul] at hle
          change a.val < states at ha
          omega
        rw [zf _ (Or.inl hlt)]
        exact h.rows k hk' a
    · intro a ha
      change a < start ∨ cache + (begin + (j + 1)) * states ≤ a at ha
      have hLower : start ≤ cache + (begin + j) * states :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
      rw [zf a (by omega)]
      apply h.frame a
      change a < start ∨ cache + (begin + j) * states ≤ a
      have hh : (begin + j) * states ≤ (begin + (j + 1)) * states :=
        Nat.mul_le_mul_right states (by omega)
      omega
  obtain ⟨y, he, h, _⟩ := ExecWithin.loop_count (N := base + count) P
    (fun z hz => (hz.1 finishEnd (by decide)).trans hend) step
    (x := s) (by exact Nat.le_add_right ..) (by
      change (∀ i, copyRetainedSample.Preserves i → s.regs i = s.regs i) ∧
        CopiedBank s s (base - base)
      rw [Nat.sub_self]
      exact ⟨fun _ _ => rfl, by simp, by simp, by simp, by omega, fun _ _ => rfl⟩)
  have he' : ExecWithin w copyFinishedBank s y (count * (12 * states + 14) + 2) := by
    change ExecWithin w _ _ _ (count * (12 * states + 12 + 2) + 2)
    simpa only [copyFinishedBank, show s.regs sample = base from rfl, Nat.add_sub_cancel_left]
      using he
  have hh : CopiedBank s y (base + count - base) := h.2
  exact ⟨y, he', by simpa only [Nat.add_sub_cancel_left] using hh⟩

private theorem loadStagedBank_spec (s : Data 84) (w input : ℕ) (refs : List ℕ)
    (prior next : Rate)
    (hone : s.regs one = 1) (hpriorNum : s.regs priorNum = prior.num)
    (hpriorDen : s.regs priorDen = prior.den) (hnextNum : s.regs nextNum = next.num)
    (hnextDen : s.regs nextDen = next.den)
    (hptr : s.mem (stageRecordAddress s (s.regs replica)) = input)
    (hlen : s.mem (stageRecordAddress s (s.regs replica) + 1) = refs.length)
    (hframe : Fits w (stageRecordAddress s (s.regs replica) + 1))
    (hstop : Fits w (input + refs.length)) :
    ∃ u, ExecWithin w loadStagedBank s u 13 ∧ u.mem = s.mem ∧
      u.regs arg0 = next.num ∧ u.regs arg1 = next.den ∧
      u.regs arg2 = prior.num ∧ u.regs arg3 = prior.den ∧ u.regs arg10 = 1 ∧
      u.regs arg11 = input ∧ u.regs arg12 = input + refs.length ∧
      u.regs arg9 = s.regs finishSamples := by
  let r := s.regs replica
  let addr := stageRecordAddress s r
  have h₀ : Fits w (r + r) := hframe.of_le (by unfold stageRecordAddress at *; omega)
  have h₁ : Fits w addr := hframe.of_le (Nat.le_succ _)
  simp only [stageRecordAddress] at hptr hlen hframe
  unfold loadStagedBank
  wram_exec [h₀, h₁, hone, hptr, hlen, hframe, hstop, hpriorNum, hpriorDen, hnextNum, hnextDen]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem thinStagedBank_law (s : Data 84) (w input : ℕ) (prior next : Rate)
    (refs : List ℕ)
    (hone : s.regs one = 1) (hpriorNum : s.regs priorNum = prior.num)
    (hpriorDen : s.regs priorDen = prior.den) (hnextNum : s.regs nextNum = next.num)
    (hnextDen : s.regs nextDen = next.den)
    (hptr : s.mem (stageRecordAddress s (s.regs replica)) = input)
    (hlen : s.mem (stageRecordAddress s (s.regs replica) + 1) = refs.length)
    (hrefs : Block.HoldsList input refs s.mem)
    (hframe : Fits w (stageRecordAddress s (s.regs replica) + 1))
    (hstop : Fits w (input + refs.length))
    (hroom : Fits w (s.regs finishSamples + refs.length))
    (hsep : input + refs.length ≤ s.regs finishSamples)
    (hn : Fits w (next.num * prior.den)) (hd : Fits w (prior.num * next.den)) :
    ExecRandLaw w thinStagedBank s (fun y =>
      s.regs finishSamples ≤ y.regs arg9 ∧
      y.regs arg9 ≤ s.regs finishSamples + refs.length ∧
      Modifies (Block.mk (s.regs finishSamples) refs.length).footprint s.mem y.mem)
      (15 * refs.length + 15) refs.length
      (openedOutput arg9 (s.regs finishSamples)) (thinDistribution next prior refs []) := by
  obtain ⟨u, hload, humem, hu0, hu1, hu2, hu3, hu10, hu11, hu12, hu9⟩ :=
    loadStagedBank_spec s w input refs prior next hone hpriorNum hpriorDen hnextNum hnextDen
      hptr hlen hframe hstop
  let small : Data 13 := u.comap (Fin.castLE (by decide))
  have hs : ExecRandLaw w thinSlice small (fun y =>
      y.regs 11 = input + refs.length ∧ s.regs finishSamples ≤ y.regs 9 ∧
      y.regs 9 ≤ s.regs finishSamples + refs.length ∧
      Modifies (Block.mk (s.regs finishSamples) refs.length).footprint small.mem y.mem)
      (15 * refs.length + 2) refs.length (openedOutput 9 (s.regs finishSamples))
      (thinDistribution next prior refs []) := by
    simpa only [List.length_nil, Nat.add_zero] using
      thinSlice_law_from next prior refs [] small hu0 hu1 hu2 hu3 hu10 hu11 hu12
        (by
          simp only [List.length_nil, Nat.add_zero]
          exact hu9)
        (by exact humem.symm ▸ hrefs)
        (fun i => Fin.elim0 i) hstop (by simpa only [List.length_nil, Nat.add_zero] using hroom)
        (Or.inl (by simpa only [List.length_nil, Nat.add_zero] using hsep)) hn hd
  have hr := hs.rename (x' := u) (Fin.castLE_injective (by decide : 13 ≤ 84))
  have hp := hr.mono (Q := fun y =>
      s.regs finishSamples ≤ y.regs arg9 ∧ y.regs arg9 ≤ s.regs finishSamples + refs.length ∧
      Modifies (Block.mk (s.regs finishSamples) refs.length).footprint s.mem y.mem)
    (fun y ⟨v, ⟨_, hlo, hhi, hf⟩, hy⟩ => by
      subst y
      have hv : (v.extend (Fin.castLE (by decide : 13 ≤ 84)) u).regs arg9 = v.regs 9 :=
        Data.extend_regs_of_eq (Fin.castLE_injective _) v u 9 arg9 rfl
      exact ⟨by rwa [hv], by rwa [hv], by simpa only [Data.extend_mem, small, Data.comap_mem, humem]
        using hf⟩) le_rfl le_rfl
  have hobs := hp.congr_observation (openedOutput arg9 (s.regs finishSamples)) (by
    intro y _
    rfl)
  exact (ExecRandLaw.seq_det hload hobs).mono (fun _ h => h) (by omega) le_rfl

private theorem thinDistribution_sublist (p q : Rate) (refs : List ℕ) {kept : List ℕ}
    (h : kept ∈ (thinDistribution p q refs []).support) : kept.Sublist refs := by
  have hmap (μ : PMF (List ℕ)) : μ.map (fun xs => xs) = μ := PMF.map_id μ
  have hn :
      kept ∈ (ProbComp.eval (normalize p.value (refs.map fun i => (i, q.value)))).support := by
    simpa only [thinDistribution, normalize_commonPrior, ProbComp.eval_map, List.nil_append, hmap]
      using h
  have hm : (refs.map fun i => Prod.fst (i, q.value)) = refs := List.map_id refs
  simpa only [List.map_map, Function.comp_def, hm] using normalize_sublist _ _ hn

private def copyFinishStart (s : Data 84) : Data 84 :=
  ((s.set sample (s.regs finishSamples)).set finishEnd (s.regs arg9)).set
    bankStart (s.regs newCount)

private theorem copyFinishPass_spec (s : Data 84) (w count : ℕ)
    (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hcursor : s.regs arg9 = s.regs finishSamples + count)
    (hwitness : ∀ i < count, Fits w
      (s.regs witnesses + (s.mem (s.regs finishSamples + i) + 1) * s.regs m))
    (hfields : ∀ i < count, ∀ j < s.regs m, Fits w
      (s.mem (s.regs witnesses + s.mem (s.regs finishSamples + i) * s.regs m + j)))
    (hout : Fits w (s.regs newCache + (s.regs newCount + count) * s.regs m))
    (hnew : Fits w (s.regs newCount + count)) (htotal : Fits w (s.regs total + count))
    (hendFit : Fits w (s.regs finishSamples + count))
    (hsep : s.regs newCache + (s.regs newCount + count) * s.regs m ≤ s.regs witnesses)
    (hsample : s.regs newCache + (s.regs newCount + count) * s.regs m ≤ s.regs finishSamples) :
    ∃ y, ExecWithin w copyFinishPass s y (count * (12 * s.regs m + 14) + 5) ∧
      CopiedBank (copyFinishStart s) y count ∧ y.regs bankStart = s.regs newCount := by
  let u := copyFinishStart s
  obtain ⟨y, he, hp⟩ := copyFinishedBank_spec u w count hzero hone hcursor hwitness hfields
    hout hnew htotal hendFit hsep hsample
  have he' : ExecWithin w copyFinishedBank u y (count * (12 * s.regs m + 14) + 2) := he
  have hstart : y.regs bankStart = s.regs newCount :=
    (he'.regs_eq (by decide : copyFinishedBank.Preserves bankStart)).trans rfl
  unfold copyFinishPass
  apply WP.exists_execWithin
  wram_exec []
  wram_call (show ∃ v, ExecWithin w copyFinishedBank u v _ ∧ CopiedBank u v count ∧
      v.regs bankStart = s.regs newCount from ⟨y, he', hp, hstart⟩) with out hout'
  exact ⟨by omega, hout'⟩

private def finishedRecordAddress (s : Data 84) : ℕ :=
  s.regs newMeta + 2 * (s.regs dest * s.regs replicas + s.regs replica)

private theorem saveFinishedBank_spec (s : Data 84) (w begin count : ℕ)
    (hstart : s.regs bankStart = begin) (hcount : s.regs newCount = begin + count)
    (hone : s.regs one = 1) (hcntFit : Fits w (begin + count))
    (hm : Fits w (finishedRecordAddress s + 1))
    (hr : Fits w (s.regs replica + 1)) :
    ∃ y, ExecWithin w saveFinishedBank s y 9 ∧ y.regs replica = s.regs replica + 1 ∧
      y.regs total = s.regs total ∧ y.regs newCount = s.regs newCount ∧
      y.mem = Function.update (Function.update s.mem (finishedRecordAddress s) begin)
        (finishedRecordAddress s + 1) count := by
  let slot := s.regs dest * s.regs replicas + s.regs replica
  let addr := finishedRecordAddress s
  have eqd : slot + slot = 2 * slot := by omega
  have he : s.regs newMeta + 2 * slot = addr := rfl
  have ha : Fits w (s.regs dest * s.regs replicas) := hm.of_le (by
    change _ ≤ s.regs newMeta + 2 * slot + 1
    dsimp only [slot]
    omega)
  have hb : Fits w slot := hm.of_le (by change _ ≤ s.regs newMeta + 2 * slot + 1; omega)
  have hc : Fits w (2 * slot) := hm.of_le (by change _ ≤ s.regs newMeta + 2 * slot + 1; omega)
  have ht : Fits w addr := hm.of_le (Nat.le_succ _)
  have hsub : begin + count - begin = count := Nat.add_sub_cancel_left ..
  have hcountFit : Fits w count := hcntFit.of_le (Nat.le_add_left _ _)
  unfold saveFinishedBank
  wram_exec [ha, ← show slot = s.regs dest * s.regs replicas + s.regs replica from rfl, hb,
    eqd, hc, he, ht, hm, hone, hstart, hcount, hsub, hcountFit, hr]
  refine ⟨rfl, ?_, ?_, rfl⟩
  all_goals wram_simp

private def finishedBankAt (states cache address : ℕ) (s : Data 84) : List (Fin states → Bool) :=
  List.ofFn fun i : Fin (s.mem (address + 1)) =>
    readCacheRow states cache (s.mem address + i.val) s

private theorem finishedBankAt_eq {states cache addr ptr : ℕ} {s : Data 84}
    {values : List (Fin states → Bool)}
    (hp : s.mem addr = ptr) (hlen : s.mem (addr + 1) = values.length)
    (hvals : ∀ i (hi : i < values.length), readCacheRow states cache (ptr + i) s = values[i]) :
    finishedBankAt states cache addr s = values := by
  apply List.ext_getElem
  · simp only [finishedBankAt, List.length_ofFn, hlen]
  · intro j h₁ h₂
    simpa only [finishedBankAt, List.getElem_ofFn, hp, hlen, Fin.val_cast] using hvals j h₂

private structure FinishReplicaPost (s y : Data 84) (budget : ℕ) : Prop where
  replica_eq : y.regs replica = s.regs replica + 1
  stored_lo : s.regs newCount ≤ y.regs newCount
  stored_hi : y.regs newCount ≤ s.regs newCount + budget
  total_eq : y.regs total = s.regs total + (y.regs newCount - s.regs newCount)
  pointer_eq : y.mem (finishedRecordAddress s) = s.regs newCount
  size_eq : y.mem (finishedRecordAddress s + 1) = y.regs newCount - s.regs newCount
  bits : ∀ i < y.regs newCount - s.regs newCount, ∀ j < s.regs m,
    y.mem (s.regs newCache + (s.regs newCount + i) * s.regs m + j) ≤ 1
  frame : ∀ a,
    (a < s.regs newCache + s.regs newCount * s.regs m ∨
      s.regs newCache + y.regs newCount * s.regs m ≤ a) →
    (a < s.regs finishSamples ∨ s.regs finishSamples + budget ≤ a) →
    a ≠ finishedRecordAddress s → a ≠ finishedRecordAddress s + 1 → y.mem a = s.mem a

private theorem thinStagedBank_preserves {i : Fin 84} (hi : 20 ≤ i.val)
    (hmeta : i ≠ metaAddr) : thinStagedBank.Preserves i := by
  have ht : callThinSlice.Preserves i := by
    unfold callThinSlice
    apply Code.preserves_rename_of_forall_ne
    intro j he
    have hv := congrArg Fin.val he
    change j.val = i.val at hv
    have := j.isLt
    omega
  simp only [thinStagedBank, loadStagedBank, Code.Preserves, Op.dest, Op.bin, ht, and_true]
  repeat' apply And.intro
  all_goals
    intro he
    first
    | exact hmeta (Option.some.inj he).symm
    | have hv := congrArg Fin.val (Option.some.inj he)
      norm_num [reg, arg0, arg1, arg2, arg3, arg9, arg10, arg11, arg12] at hv
      omega

private def outputCacheEnd (s : Data 84) (extra : ℕ) : ℕ :=
  s.regs newCache + (s.regs newCount + extra) * s.regs m

private theorem finishReplicaPass_law (s : Data 84) (w input refEnd states : ℕ)
    (hm : s.regs m = states)
    (prior next : Rate) (refs : List ℕ)
    (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hpriorNum : s.regs priorNum = prior.num) (hpriorDen : s.regs priorDen = prior.den)
    (hnextNum : s.regs nextNum = next.num) (hnextDen : s.regs nextDen = next.den)
    (hptr : s.mem (stageRecordAddress s (s.regs replica)) = input)
    (hlen : s.mem (stageRecordAddress s (s.regs replica) + 1) = refs.length)
    (hrefs : Block.HoldsList input refs s.mem)
    (hframe : Fits w (stageRecordAddress s (s.regs replica) + 1))
    (hstop : Fits w (input + refs.length))
    (hroom : Fits w (s.regs finishSamples + refs.length))
    (hsep : input + refs.length ≤ s.regs finishSamples)
    (hn : Fits w (next.num * prior.den)) (hd : Fits w (prior.num * next.den))
    (hRef : ∀ ref ∈ refs, ref < refEnd)
    (hRefBound : Fits w (s.regs witnesses + refEnd * s.regs m))
    (hRefBefore : s.regs witnesses + refEnd * s.regs m ≤ s.regs finishSamples)
    (hBounded : s.Bounded w)
    (hOutFit : Fits w (outputCacheEnd s refs.length))
    (hBelowWitness : outputCacheEnd s refs.length ≤ s.regs witnesses)
    (hBelowMeta : outputCacheEnd s refs.length ≤ finishedRecordAddress s)
    (hNewFit : Fits w (s.regs newCount + refs.length))
    (hTotalFit : Fits w (s.regs total + refs.length))
    (hRecord : Fits w (finishedRecordAddress s + 1))
    (hReplica : Fits w (s.regs replica + 1)) :
    ExecRandLaw w finishReplicaPass s (fun y => FinishReplicaPost s y refs.length)
      ((12 * states + 29) * refs.length + 31) refs.length
      (finishedBankAt (states) (s.regs newCache) (finishedRecordAddress s))
      ((thinDistribution next prior refs []).map fun kept =>
        kept.map fun ref => readCacheRow (states) (s.regs witnesses) ref s) := by
  subst states
  let base := s.regs finishSamples
  let states := s.regs m
  let witness := s.regs witnesses
  let begin := s.regs newCount
  let cache := s.regs newCache
  let address := finishedRecordAddress s
  let record (ref : ℕ) := readCacheRow states witness ref s
  let decode := finishedBankAt states cache address
  have hthin := thinStagedBank_law s w input prior next refs hone hpriorNum hpriorDen
    hnextNum hnextDen
    hptr hlen hrefs hframe hstop hroom hsep hn hd
  have hsuffix (y : Data 84)
      (hyLo : base ≤ y.regs arg9)
      (hyMem : Modifies (Block.mk base refs.length).footprint s.mem y.mem)
      (hyRegs : ∀ i, thinStagedBank.Preserves i → y.regs i = s.regs i)
      (hySupp : openedOutput arg9 base y ∈ (thinDistribution next prior refs []).support) :
      ExecRandLaw w (.seq copyFinishPass saveFinishedBank) y (fun z =>
        FinishReplicaPost s z refs.length)
        ((12 * states + 14) * refs.length + 14) 0 decode
        (PMF.pure ((openedOutput arg9 base y).map record)) := by
    let kept := openedOutput arg9 base y
    let len := kept.length
    have hs := thinDistribution_sublist next prior refs hySupp
    have hlen' : len ≤ refs.length := hs.length_le
    have hk : base + len = y.regs arg9 := by
      change base + (openedOutput arg9 base y).length = _
      simp only [openedOutput, List.length_ofFn]
      omega
    have hyFrame (i : Fin 84) (hi : 20 ≤ i.val) (hne : i ≠ metaAddr) :
        y.regs i = s.regs i := hyRegs i (thinStagedBank_preserves hi hne)
    have y₀ := hyFrame zero (by decide) (by decide)
    have y₁ := hyFrame one (by decide) (by decide)
    have yM := hyFrame m (by decide) (by decide)
    have yCache := hyFrame newCache (by decide) (by decide)
    have yW := hyFrame witnesses (by decide) (by decide)
    have yFinish := hyFrame finishSamples (by decide) (by decide)
    have yCount := hyFrame newCount (by decide) (by decide)
    have yTotal := hyFrame total (by decide) (by decide)
    have hmem (a : ℕ) (ha : a < base) : y.mem a = s.mem a := by
      apply hyMem
      simp only [Block.mem_footprint, Block.Owns]
      omega
    have hkeep (i : ℕ) (hi : i < len) : y.mem (base + i) ∈ refs := by
      apply hs.subset
      exact List.mem_ofFn.mpr ⟨⟨i, by
        simpa only [len, kept, openedOutput, List.length_ofFn] using hi⟩,
        rfl⟩
    have hRef' (i : ℕ) (hi : i < len) : y.mem (base + i) < refEnd := hRef _ (hkeep i hi)
    have hnext (i : ℕ) (hi : i < len) :
        witness + (y.mem (base + i) + 1) * states ≤ witness + refEnd * states :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (hRef' i hi)) _
    have hcache : cache + (begin + len) * states ≤ outputCacheEnd s refs.length := by
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_right states (Nat.add_le_add_left hlen' begin)) cache
    have hfields (i : ℕ) (hi : i < len) (j : ℕ) (hj : j < states) :
        Fits w (y.mem (witness + y.mem (base + i) * states + j)) := by
      have hh := hnext i hi
      rw [Nat.add_mul, one_mul] at hh
      rw [hmem _ (by change witness + refEnd * states ≤ base at hRefBefore; omega)]
      exact hBounded.2 _
    obtain ⟨v, hcopy, hv, hstart⟩ := copyFinishPass_spec y w len (y₀.trans hzero) (y₁.trans hone)
      (by rw [yFinish]; exact hk.symm)
      (by simpa only [yW, yFinish, yM] using fun i hi => hRefBound.of_le (hnext i hi))
      (by simpa only [yW, yFinish, yM] using hfields)
      (by simpa only [yCache, yCount, yM] using hOutFit.of_le hcache)
      (by rw [yCount]; exact hNewFit.of_le (Nat.add_le_add_left hlen' _))
      (by rw [yTotal]; exact hTotalFit.of_le (Nat.add_le_add_left hlen' _))
      (by rw [yFinish]; exact hroom.of_le (Nat.add_le_add_left hlen' _))
      (by simpa only [yCache, yCount, yM, yW] using hcache.trans hBelowWitness)
      (by rw [yCache, yCount, yM, yFinish]; exact
        (hcache.trans hBelowWitness).trans ((Nat.le_add_right ..).trans hRefBefore))
    have hvS : v.regs newCount = begin + len := hv.stored_eq.trans (congrArg (· + len) yCount)
    have hvT : v.regs total = s.regs total + len := hv.total_eq.trans (congrArg (· + len) yTotal)
    have hvR : v.regs replica = s.regs replica :=
      (hcopy.regs_eq (by decide)).trans (hyFrame replica (by decide) (by decide))
    have hvRecord : finishedRecordAddress v = address := by
      simp only [finishedRecordAddress, hvR,
        (hcopy.regs_eq (by decide : copyFinishPass.Preserves newMeta)).trans
          (hyFrame newMeta (by decide) (by decide)),
        (hcopy.regs_eq (by decide : copyFinishPass.Preserves dest)).trans
          (hyFrame dest (by decide) (by decide)),
        (hcopy.regs_eq (by decide : copyFinishPass.Preserves replicas)).trans
          (hyFrame replicas (by decide) (by decide))]
      rfl
    obtain ⟨out, hsave, hoR, hoT, hoS, hoMem⟩ := saveFinishedBank_spec v w begin len
      (hstart.trans yCount) hvS ((hcopy.regs_eq (by decide)).trans (y₁.trans hone))
      (hNewFit.of_le (Nat.add_le_add_left hlen' _)) (hvRecord.symm ▸ hRecord)
      (hvR.symm ▸ hReplica)
    rw [hvRecord] at hoMem
    have hp : out.mem address = begin := by
      rw [hoMem, Function.update_of_ne (by omega : address ≠ address + 1), Function.update_self]
    have hl : out.mem (address + 1) = len := by rw [hoMem, Function.update_self]
    have hc : out.regs newCount = begin + len := hoS.trans hvS
    have hlenEq : out.regs newCount - begin = len := by rw [hc, Nat.add_sub_cancel_left]
    have hPost : FinishReplicaPost s out refs.length := by
      refine ⟨hoR.trans (congrArg (· + 1) hvR), by omega, by omega, ?_, hp,
        hl.trans hlenEq.symm, ?_, ?_⟩
      · exact (hoT.trans hvT).trans (congrArg (s.regs total + ·) hlenEq.symm)
      · intro i hi j hj
        have hil : i < len := by
          change i < out.regs newCount - begin at hi
          exact hlenEq ▸ hi
        have hLt : cache + (begin + i) * states + j < address := by
          have hh := Nat.mul_le_mul_right states (show begin + i + 1 ≤ begin + len by omega)
          rw [Nat.add_mul, one_mul] at hh
          have hlimit : cache + (begin + len) * states ≤ address := hcache.trans hBelowMeta
          change j < states at hj
          omega
        have hrow := hv.rows i hil
        change ∀ j : Fin (y.regs m),
          v.mem (y.regs newCache + (y.regs newCount + i) * y.regs m + j.val) =
            (readCacheRow (y.regs m) (y.regs witnesses)
              (y.mem (y.regs finishSamples + i)) y j).toNat
          at hrow
        rw [yM] at hrow
        have hrow' := hrow ⟨j, hj⟩
        change v.mem (y.regs newCache + (y.regs newCount + i) * states + j) = _ at hrow'
        rw [yCache, yCount] at hrow'
        change out.mem (cache + (begin + i) * states + j) ≤ 1
        rw [hoMem, Function.update_of_ne (by omega : _ ≠ address + 1),
          Function.update_of_ne (by omega : _ ≠ address), hrow']
        exact Bool.toNat_le _
      · intro a ha hf hm₁ hm₂
        rw [hoMem, Function.update_of_ne hm₂, Function.update_of_ne hm₁]
        have hvFrame := hv.frame a
        change (a < y.regs newCache + y.regs newCount * y.regs m ∨
          y.regs newCache + (y.regs newCount + len) * y.regs m ≤ a) → v.mem a = y.mem a at hvFrame
        rw [yCache, yCount, yM] at hvFrame
        rw [hvFrame (by simpa only [hc] using ha)]
        exact hyMem a (by simp only [Block.mem_footprint, Block.Owns]; omega)
    have hlimit : cache + (begin + len) * states ≤ address := hcache.trans hBelowMeta
    have hdecode : decode out = kept.map record := by
      apply finishedBankAt_eq hp (by simpa only [List.length_map] using hl)
      intro i hi
      have hil : i < len := by simpa only [List.length_map] using hi
      have hrow (j : Fin states) : out.mem (cache + (begin + i) * states + j.val) =
          (record kept[i] j).toNat := by
        have h₀ : cache + (begin + i) * states + j.val < address := by
          have hpre := Nat.add_le_add_left (Nat.mul_le_mul_right states (by omega :
            begin + i + 1 ≤ begin + len)) cache
          rw [Nat.add_mul, one_mul] at hpre
          have hj := j.isLt
          omega
        have hrow' := hv.rows i hil
        change ∀ j : Fin (y.regs m),
          v.mem (y.regs newCache + (y.regs newCount + i) * y.regs m + j.val) =
            (readCacheRow (y.regs m) (y.regs witnesses)
              (y.mem (y.regs finishSamples + i)) y j).toNat
          at hrow'
        rw [yCache, yCount, yM, yW, yFinish] at hrow'
        have hptr' : y.mem (base + i) = kept[i] := by simp [kept, openedOutput]
        have hj' : witness + y.mem (base + i) * states + j.val < base := by
          have hnext' := hnext i hil
          rw [Nat.add_mul, one_mul] at hnext'
          change witness + refEnd * states ≤ base at hRefBefore
          have hj := j.isLt
          omega
        rw [hoMem, Function.update_of_ne (by omega : _ ≠ address + 1),
          Function.update_of_ne (by omega : _ ≠ address), hrow' j]
        simp only [readCacheRow, record, ← hptr']
        change (decide (y.mem (witness + y.mem (base + i) * states + j.val) ≠ 0)).toNat =
          (decide (s.mem (witness + y.mem (base + i) * states + j.val) ≠ 0)).toNat
        rw [hmem _ hj']
      simp only [List.getElem_map]
      funext j
      change decide (out.mem (cache + (begin + i) * states + j.val) ≠ 0) = record kept[i] j
      rw [hrow]
      cases record kept[i] j <;> decide
    have hcost : len * (12 * states + 14) + 5 + 9 ≤ (12 * states + 14) * refs.length + 14 := by
      rw [Nat.mul_comm (12 * states + 14)]
      exact (by have hh := Nat.mul_le_mul_right (12 * states + 14) hlen'; omega)
    have hcopy' : ExecWithin w copyFinishPass y v (len * (12 * states + 14) + 5) := by
      simpa only [yM] using hcopy
    exact ((ExecRandLaw.of_execWithin (hcopy'.seq hsave) hPost).congr_law
      (congrArg PMF.pure hdecode)).mono (fun _ h => h) hcost le_rfl
  have h := ExecRandLaw.seq (R₂ := 0) (κ := fun kept => PMF.pure (kept.map record))
    hthin.withRegisterFrame.withSupport (fun y ⟨⟨⟨hlo, _, hmem⟩, hregs⟩, hsup⟩ =>
      hsuffix y hlo hmem hregs hsup)
  have he : (15 * refs.length + 15) + ((12 * states + 14) * refs.length + 14) ≤
      (12 * states + 29) * refs.length + 31 := by
    rw [Nat.add_mul, Nat.add_mul]
    omega
  simpa only [finishReplicaPass, Nat.add_zero, PMF.map, Function.comp_def] using
    (h.mono (fun _ h => h) he le_rfl)

private theorem finishReplicaPass_preserves {i : Fin 84} (hi : 20 ≤ i.val)
    (hh : i.val ≤ 50 ∨ i = dest ∨ i = priorNum ∨ i = priorDen ∨ i = nextNum ∨ i = nextDen) :
    finishReplicaPass.Preserves i := by
  have hv : i.val ≤ 50 ∨ i.val = 54 ∨ i.val = 61 ∨ i.val = 62 ∨ i.val = 63 ∨ i.val = 64 := by
    rcases hh with h | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h
    all_goals decide
  have ht : thinStagedBank.Preserves i := thinStagedBank_preserves hi (by
    rintro rfl
    norm_num [metaAddr, reg] at hv)
  simp only [finishReplicaPass, copyFinishPass, copyFinishedBank, copyRetainedSample,
    writeMembershipRow, saveFinishedBank, Code.Preserves, Op.dest, Op.bin, ht,
    true_and, and_true, ne_eq, reduceCtorEq, not_false_eq_true]
  repeat' apply And.intro
  all_goals
    intro he
    have he' := congrArg Fin.val (Option.some.inj he)
    norm_num [reg, sample, finishEnd, bankStart, tmp, currentRow, outputRow, sampleEnd,
      state, addr, flag, newCount, total, metaAddr, bankLength, replica] at he'
    omega

private abbrev FinishSettings (i : Fin 84) : Prop :=
  20 ≤ i.val ∧ (i.val ≤ 50 ∨ i = dest ∨ i = priorNum ∨ i = priorDen ∨ i = nextNum ∨ i = nextDen)

private def finishedPrefix (states cache table count : ℕ) (s : Data 84) :
    List (List (Fin states → Bool)) :=
  (List.range count).map fun i => finishedBankAt states cache (table + (i + i)) s

private structure FinishPrefix {w : ℕ} (s y : Data 84)
    (table scanned scratch replicas : ℕ) : Prop where
  registers : ∀ i, FinishSettings i → y.regs i = s.regs i
  stored_lo : s.regs newCount ≤ y.regs newCount
  stored_hi : y.regs newCount ≤ s.regs newCount + scanned
  total_eq : y.regs total = s.regs total + (y.regs newCount - s.regs newCount)
  count_eq : ((finishedPrefix (s.regs m) (s.regs newCache) table replicas y).map List.length).sum =
    y.regs newCount - s.regs newCount
  bits : ∀ i, s.regs newCount ≤ i → i < y.regs newCount → ∀ j < s.regs m,
    y.mem (s.regs newCache + i * s.regs m + j) ≤ 1
  frame : ∀ a,
    (a < s.regs newCache + s.regs newCount * s.regs m ∨
      s.regs newCache + y.regs newCount * s.regs m ≤ a) →
    (a < s.regs finishSamples ∨ s.regs finishSamples + scratch ≤ a) →
    (a < table ∨ table + 2 * replicas ≤ a) → y.mem a = s.mem a
  bank_bounds : ∀ i < replicas, s.regs newCount ≤ y.mem (table + (i + i)) ∧
    y.mem (table + (i + i)) + y.mem (table + (i + i) + 1) ≤ y.regs newCount
  bounded : y.Bounded w

private theorem finishDestination_law (s : Data 84) (w copies refEnd scratch : ℕ)
    (prior next : Rate) (refs : ℕ → List ℕ)
    (hcopies : s.regs replicas = copies)
    (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hpriorNum : s.regs priorNum = prior.num) (hpriorDen : s.regs priorDen = prior.den)
    (hnextNum : s.regs nextNum = next.num) (hnextDen : s.regs nextDen = next.den)
    (hState : ∀ r < copies,
      let addr := stageRecordAddress s r
      let input := s.mem addr
      s.mem (addr + 1) = (refs r).length ∧ Block.HoldsList input (refs r) s.mem ∧
      s.regs stageSamples ≤ input ∧ input + (refs r).length ≤ s.regs finishSamples)
    (hRef : ∀ r < copies, ∀ ref ∈ refs r, ref < refEnd)
    (hRefBefore : s.regs witnesses + refEnd * s.regs m ≤ s.regs stageSamples)
    (hMax : ∀ r < copies, (refs r).length ≤ scratch)
    (hStageFit : Fits w (s.regs stageMeta + 2 * copies))
    (hScratch : s.regs finishSamples + scratch ≤ s.regs stageMeta)
    (hn : Fits w (next.num * prior.den)) (hd : Fits w (prior.num * next.den))
    (hBounded : s.Bounded w)
    (hMetaBefore : s.regs newMeta + 2 * (s.regs dest * copies + copies) ≤ s.regs witnesses)
    (hNewFit : Fits w (s.regs newCount + replicaLengthSum (fun r => (refs r).length) 0 copies))
    (hTotalFit : Fits w (s.regs total + replicaLengthSum (fun r => (refs r).length) 0 copies))
    (hOut :
      outputCacheEnd s (replicaLengthSum (fun r => (refs r).length) 0 copies) ≤ s.regs newMeta) :
    let scan := replicaLengthSum (fun r => (refs r).length) 0 copies
    let table := s.regs newMeta + 2 * (s.regs dest * copies)
    ExecRandLaw w finishDestination s (fun y => FinishPrefix (w := w) s y table scan scratch copies)
      ((12 * s.regs m + 29) * scan + 33 * copies + 3) scan
      (finishedPrefix (s.regs m) (s.regs newCache) table copies)
      ((List.range copies).mapM fun r => (thinDistribution next prior (refs r) []).map fun kept =>
        kept.map fun ref => readCacheRow (s.regs m) (s.regs witnesses) ref s) := by
  let base := s.regs finishSamples
  let states := s.regs m
  let witness := s.regs witnesses
  let table := s.regs newMeta + 2 * (s.regs dest * copies)
  let begin := s.regs newCount
  let cache := s.regs newCache
  let used := replicaLengthSum (fun r => (refs r).length) 0
  let I (r : ℕ) (y : Data 84) := FinishPrefix (w := w) s y table (used r) scratch r
  let read (y : Data 84) := finishedPrefix states cache table (y.regs replica) y
  let draw (r : ℕ) := (thinDistribution next prior (refs r) []).map fun kept =>
    kept.map fun ref => readCacheRow states witness ref s
  let transition (previous : List (List (Fin states → Bool))) (r : ℕ) :=
    (draw r).map (fun bank => previous ++ [bank])
  let u := s.set replica 0
  have hinit : ExecWithin w (.op (.copy replica zero) : Code .standard 84) s u 1 := by
    simpa only [u, hzero] using
      (ExecWithin.copy (B := .standard) (w := w) (x := s) (d := replica) (s := zero))
  have hi : I 0 u := by
    have hreg (i : Fin 84) (hi : FinishSettings i) : i ≠ replica := by
      rintro rfl
      exact (by decide : ¬FinishSettings replica) hi
    refine ⟨fun i hi => by simp only [u, Data.set_regs, Function.update_of_ne (hreg i hi)],
      le_rfl, Nat.le_add_right .., by
        simp [u, Data.set_regs, Function.update_of_ne (by decide : newCount ≠ replica),
          Function.update_of_ne (by decide : total ≠ replica)],
      ?_, by change ∀ i, begin ≤ i → i < begin → _; omega, fun _ _ _ _ => rfl, by omega, ?_⟩
    · simp [finishedPrefix, u, Data.set_regs,
        Function.update_of_ne (by decide : newCount ≠ replica)]
    · exact hinit.bounded hBounded
  have hstep (r : ℕ) (hr : r < copies) (y : Data 84) (hyr : y.regs replica = r) (hy : I r y) :
      ExecRandLaw w finishReplicaPass y (fun z => I (r + 1) z ∧ z.regs replica = r + 1)
        ((12 * states + 29) * (refs r).length + 31) (refs r).length read
        (transition (read y) r) := by
    have hyM := hy.registers m (by decide)
    have hyCache := hy.registers newCache (by decide)
    have hyB := hy.registers finishSamples (by decide)
    have hyW := hy.registers witnesses (by decide)
    have hsR := hy.registers replicas (by decide)
    have haddr : finishedRecordAddress y = table + (r + r) := by
      unfold finishedRecordAddress
      rw [hy.registers newMeta (by decide), hy.registers dest (by decide), hsR, hcopies, hyr]
      dsimp only [table]
      omega
    have hsAddr : stageRecordAddress y (y.regs replica) = stageRecordAddress s r := by
      simp only [stageRecordAddress, hy.registers stageMeta (by decide), hyr]
    let input := s.mem (stageRecordAddress s r)
    obtain ⟨hsLen, hsRefs, hsLo, hsHi⟩ := hState r hr
    change s.regs stageSamples ≤ input at hsLo
    change input + (refs r).length ≤ base at hsHi
    have hwitEnd : witness + refEnd * states ≤ s.regs stageSamples := hRefBefore
    have hwitBefore : witness ≤ base := by
      have hh := hRefBefore
      change witness + refEnd * states ≤ s.regs stageSamples at hh
      omega
    have hwitFit := hStageFit.of_le (by omega : witness ≤ s.regs stageMeta + 2 * copies)
    have htable : table + 2 * copies ≤ witness := by
      change s.regs newMeta + 2 * (s.regs dest * copies + copies) ≤ witness at hMetaBefore
      dsimp only [table]
      omega
    have hused : used (r + 1) = used r + (refs r).length := by
      simp only [used, replicaLengthSum_succ, Nat.zero_add]
    have hused_le : used (r + 1) ≤ used copies := replicaLengthSum_mono _ (by omega)
    have hcountMax : y.regs newCount + (refs r).length ≤ begin + used copies := by
      have hh := hy.stored_hi
      change y.regs newCount ≤ begin + used r at hh
      omega
    have hyOut : outputCacheEnd y (refs r).length ≤ s.regs newMeta := by
      rw [outputCacheEnd, hyCache, hyM]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcountMax) _).trans hOut
    have hOutFits : Fits w (outputCacheEnd y (refs r).length) := hwitFit.of_le (by
      have ht : s.regs newMeta ≤ table := Nat.le_add_right ..
      omega)
    have hcacheEnd : cache + y.regs newCount * states ≤ s.regs newMeta := by
      have hh := Nat.mul_le_mul_right states (Nat.le_add_right (y.regs newCount) (refs r).length)
      have hout : cache + (y.regs newCount + (refs r).length) * states ≤ s.regs newMeta := by
        simpa only [outputCacheEnd, hyCache, hyM] using hyOut
      exact (Nat.add_le_add_left hh cache).trans hout
    have hkeep (a : ℕ) (ha : witness ≤ a) (ha' : a < base ∨ base + scratch ≤ a) :
        y.mem a = s.mem a := hy.frame a (Or.inr (by
          change cache + y.regs newCount * states ≤ a
          have ht : s.regs newMeta ≤ table := Nat.le_add_right ..
          omega)) ha' (Or.inr (by omega))
    have hstage₀ : base + scratch ≤ stageRecordAddress s r := by
      unfold stageRecordAddress
      dsimp only [base]
      omega
    have hstage₁ : Fits w (stageRecordAddress y (y.regs replica) + 1) := hStageFit.of_le (by
      rw [hsAddr, stageRecordAddress]; omega)
    have yLen : y.mem (stageRecordAddress y (y.regs replica) + 1) = (refs r).length := by
      rw [hsAddr, hkeep _ (by omega) (Or.inr (by omega))]
      exact hsLen
    have yPtr : y.mem (stageRecordAddress y (y.regs replica)) = input := by
      rw [hsAddr, hkeep _ (by omega) (Or.inr (by omega))]
    have yRefs : Block.HoldsList input (refs r) y.mem := by
      intro i
      have hi : i.val < (refs r).length := i.isLt
      change y.mem (input + i.val) = (refs r)[i.val]
      rw [hkeep _ (by omega) (Or.inl (by omega))]
      exact hsRefs.get i.val hi
    have hbaseFit : Fits w (base + (refs r).length) := hStageFit.of_le (by
      have := hMax r hr
      omega)
    have hrecordFit : Fits w (finishedRecordAddress y + 1) := hwitFit.of_le (by rw [haddr]; omega)
    have hrFit : Fits w (y.regs replica + 1) := (hBounded.1 replicas).of_le (by omega)
    have hnFit : Fits w (y.regs newCount + (refs r).length) := hNewFit.of_le hcountMax
    have htFit : Fits w (y.regs total + (refs r).length) := hTotalFit.of_le (by
      change _ ≤ s.regs total + used copies
      have hh : y.regs total = s.regs total + (y.regs newCount - begin) := hy.total_eq
      omega)
    have hsep : input + (refs r).length ≤ y.regs finishSamples := hyB.symm ▸ hsHi
    have hl := finishReplicaPass_law y w input refEnd states hyM prior next (refs r)
      ((hy.registers zero (by decide)).trans hzero) ((hy.registers one (by decide)).trans hone)
      ((hy.registers priorNum (by decide)).trans hpriorNum)
      ((hy.registers priorDen (by decide)).trans hpriorDen)
      ((hy.registers nextNum (by decide)).trans hnextNum)
      ((hy.registers nextDen (by decide)).trans hnextDen)
      yPtr yLen yRefs hstage₁ (hbaseFit.of_le (by omega)) (hyB.symm ▸ hbaseFit)
      hsep hn hd (hRef r hr)
      (by rw [hyW, hyM]; exact hStageFit.of_le (by omega))
      (by rw [hyW, hyM, hyB]; omega) hy.bounded hOutFits
      (by
        rw [hyW]
        exact hyOut.trans (by have ht : s.regs newMeta ≤ table := Nat.le_add_right ..; omega))
      (by rw [haddr]
          exact hyOut.trans (by dsimp only [table]; omega))
      hnFit htFit hrecordFit hrFit
    have hread (ref : ℕ) (href : ref ∈ refs r) : readCacheRow states witness ref y =
        readCacheRow states witness ref s := by
      funext i
      have hnext := Nat.mul_le_mul_right states (hRef r hr ref href)
      change (ref + 1) * states ≤ refEnd * states at hnext
      rw [Nat.add_mul, one_mul] at hnext
      have hi := i.isLt
      have he := hkeep (witness + ref * states + i.val) (by omega) (Or.inl (by omega))
      simp only [readCacheRow, he]
    have hdraw : ((thinDistribution next prior (refs r) []).map fun kept =>
          kept.map fun ref => readCacheRow states (y.regs witnesses) ref y) = draw r := by
      rw [hyW]
      apply Probability.PMF.map_congr_on_support
      intro kept hkept
      apply List.map_congr_left
      intro ref href
      exact hread ref ((thinDistribution_sublist next prior _ hkept).subset href)
    have hlo := (hl.congr_law hdraw).withRegisterFrame.withBounded hy.bounded
    have hspan (z : Data 84) (hz : FinishReplicaPost y z (refs r).length) (a : ℕ)
        (ha : a < cache + y.regs newCount * states ∨ cache + z.regs newCount * states ≤ a)
        (hs : a < base ∨ base + scratch ≤ a)
        (hm : a < table + (r + r) ∨ table + (r + r) + 2 ≤ a) : z.mem a = y.mem a := by
      refine hz.frame a ?_ ?_ ?_ ?_
      · simpa only [hyCache, hyM] using ha
      · rw [hyB]
        have := hMax r hr
        omega
      · rw [haddr]; omega
      · rw [haddr]; omega
    have hEnd (z : Data 84) (hz : FinishReplicaPost y z (refs r).length) :
        cache + z.regs newCount * states ≤ s.regs newMeta :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right states hz.stored_hi) cache).trans (by
        simpa only [outputCacheEnd, hyCache, hyM] using hyOut)
    have hPrev (z : Data 84) (hz : FinishReplicaPost y z (refs r).length) :
        finishedPrefix states cache table r z = finishedPrefix states cache table r y := by
      apply List.map_congr_left
      intro i hi
      have hil := List.mem_range.mp hi
      let a := table + (i + i)
      change finishedBankAt states cache a z = finishedBankAt states cache a y
      have hend := hEnd z hz
      have hb : begin ≤ y.mem a ∧ y.mem a + y.mem (a + 1) ≤ y.regs newCount :=
        hy.bank_bounds i hil
      have ht₀ : s.regs newMeta ≤ table := Nat.le_add_right ..
      have hp := hspan z hz a (Or.inr (by dsimp only [a]; omega))
        (Or.inl (by dsimp only [a]; omega)) (Or.inl (by dsimp only [a]; omega))
      have hlen := hspan z hz (a + 1) (Or.inr (by dsimp only [a]; omega))
        (Or.inl (by dsimp only [a]; omega)) (Or.inl (by dsimp only [a]; omega))
      apply List.ext_getElem
      · simp only [finishedBankAt, List.length_ofFn, hlen]
      · intro j hj _
        simp only [finishedBankAt, List.getElem_ofFn, hp]
        funext q
        have hj' : j < y.mem (a + 1) := by
          simpa only [finishedBankAt, List.length_ofFn, hlen] using hj
        have hq := q.isLt
        have hh := Nat.mul_le_mul_right states (show y.mem a + j + 1 ≤ y.regs newCount by omega)
        rw [Nat.add_mul, one_mul] at hh
        have had : cache + (y.mem a + j) * states + q.val < cache + y.regs newCount * states := by
          omega
        have ha' := hspan z hz (cache + (y.mem a + j) * states + q.val)
          (Or.inl had) (Or.inl (by omega)) (Or.inl (by omega))
        simp only [readCacheRow, ha']
    have hpost (z : Data 84) (hz : FinishReplicaPost y z (refs r).length) :
        finishedPrefix states cache table (r + 1) z =
          finishedPrefix states cache table r y ++
            [finishedBankAt states cache (table + (r + r)) z] := by
      simp only [finishedPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      rw [show (List.range r).map (fun i => finishedBankAt states cache (table + (i + i)) z) =
        (List.range r).map (fun i => finishedBankAt states cache (table + (i + i)) y) from
          hPrev z hz]
    refine ((hlo.map (fun xs => read y ++ [xs])).congr_observation read ?_).mono ?_ ?_ le_rfl
    · intro z ⟨⟨hz, _⟩, _⟩
      change finishedPrefix states cache table (z.regs replica) z = _
      rw [hz.replica_eq, hyr, hpost z hz, hyCache, haddr]
      simp only [read, hyr, cache]
    · intro z ⟨⟨hz, hreg⟩, hb⟩
      have hLo := hz.stored_lo
      have hHi := hz.stored_hi
      have hT := hz.total_eq
      have hyLo := hy.stored_lo
      have hyHi := hy.stored_hi
      have hyT := hy.total_eq
      change y.regs newCount ≤ begin + used r at hyHi
      change begin ≤ y.regs newCount at hyLo
      refine ⟨⟨fun i hi =>
        (hreg i (finishReplicaPass_preserves hi.1 hi.2)).trans (hy.registers i hi),
        hyLo.trans hLo, by omega, by omega, ?_, ?_, ?_, ?_, hb⟩,
        hz.replica_eq.trans (congrArg (· + 1) hyr)⟩
      · rw [hpost z hz, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, hy.count_eq, finishedBankAt, List.length_ofFn,
          ← haddr, hz.size_eq]
        omega
      · intro i hi hj j hj'
        have ht₀ : s.regs newMeta ≤ table := Nat.le_add_right ..
        by_cases hit : i < y.regs newCount
        · have hh := Nat.mul_le_mul_right states (Nat.succ_le_of_lt hit)
          rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
          have ha : cache + i * states + j < cache + y.regs newCount * states := by omega
          change z.mem (cache + i * states + j) ≤ 1
          rw [hspan z hz _ (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega))]
          exact hy.bits i hi hit j hj'
        · have hh := hz.bits (i - y.regs newCount) (by omega) j (by rwa [hyM])
          rw [hyM, hyCache, Nat.add_sub_of_le (by omega : y.regs newCount ≤ i)] at hh
          exact hh
      · intro a ha hscratch hm
        have hbalance := Nat.mul_le_mul_right states hLo
        have hstart := Nat.mul_le_mul_right states hyLo
        have ht : s.regs newMeta ≤ table := Nat.le_add_right ..
        change a < cache + begin * states ∨ cache + z.regs newCount * states ≤ a at ha
        change a < table ∨ table + 2 * (r + 1) ≤ a at hm
        rw [hspan z hz a (by omega) hscratch (by omega)]
        exact hy.frame a (by
          change a < cache + begin * states ∨ cache + y.regs newCount * states ≤ a
          omega) hscratch (by omega)
      · intro i hi
        by_cases h : i = r
        · subst i
          rw [← haddr, hz.pointer_eq, hz.size_eq]
          omega
        · have ilt : i < r := by omega
          have hp := hy.bank_bounds i ilt
          have ht : cache + z.regs newCount * states ≤ s.regs newMeta := by
            exact (Nat.add_le_add_left (Nat.mul_le_mul_right states hHi) cache).trans (by
              simpa only [outputCacheEnd, hyCache, hyM] using hyOut)
          rw [hspan z hz _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
            hspan z hz _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
          exact ⟨hp.1, hp.2.trans hLo⟩
    · exact le_rfl
  have hloop := ExecRandLaw.loop_range I read transition
    (fun r => (12 * states + 29) * (refs r).length + 31) (fun r => (refs r).length)
    (fun _ _ hp => (hp.registers replicas (by decide)).trans hcopies) hstep
    (first := 0) (count := copies) (Nat.zero_add _) (show u.regs replica = 0 from rfl) hi
  have htime (rs : List ℕ) :
      (rs.map (fun r => (12 * states + 29) * (refs r).length + 31 + 2)).sum =
        (12 * states + 29) * (rs.map fun r => (refs r).length).sum + 33 * rs.length := by
    induction rs with
    | nil => simp
    | cons i rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_add, Nat.mul_one]
      omega
  have hdraw (rs : List ℕ) (initial : List (List (Fin states → Bool))) :
      rs.foldlM transition initial = (rs.mapM draw).map (initial ++ ·) := by
    induction rs generalizing initial with
    | nil => simp
    | cons a rs ih =>
      simp only [List.foldlM_cons, List.mapM_cons]
      change (transition initial a).bind _ =
        ((draw a).bind fun bank => (rs.mapM draw).bind fun rest => PMF.pure (bank :: rest)).map _
      simp only [transition, PMF.bind_map, PMF.map_bind, PMF.pure_map, ih,
        Function.comp_def, List.append_assoc, List.singleton_append]
      rfl
  simp only [← List.range_eq_range', htime, List.length_range, ← replicaLengthSum_eq_sum, hdraw,
    read, show u.regs replica = 0 from rfl, finishedPrefix, List.range_zero, List.map_nil,
    List.nil_append] at hloop
  have hmap (μ : PMF (List (List (Fin states → Bool)))) : μ.map (fun xs => xs) = μ := PMF.map_id μ
  rw [hmap] at hloop
  have hfull := (ExecRandLaw.seq_det hinit hloop).congr_observation
    (finishedPrefix states cache table copies) (by intro y hy; simp only [hy.2, finishedPrefix])
  have ht : 1 + ((12 * states + 29) * used copies + 33 * copies + 2) ≤
      (12 * states + 29) * used copies + 33 * copies + 3 := by omega
  exact hfull.mono (fun _ h => h.1) ht le_rfl

private theorem initialiseRate_spec (s : Data 84) (w i table : ℕ)
    (hi : s.regs dest = i) (htable : s.regs oldRates = table)
    (hone : s.regs one = 1) (hfit : Fits w (table + (i + i) + 1))
    (hnext : Fits w (i + 1)) :
    ∃ y, ExecWithin w initialiseRate s y 6 ∧ y.regs dest = i + 1 ∧
      y.mem = Function.update (Function.update s.mem (table + (i + i)) 1)
        (table + (i + i) + 1) 1 := by
  have ha : Fits w (i + i) := hfit.of_le (by omega)
  have hb : Fits w (table + (i + i)) := hfit.of_le (Nat.le_succ _)
  unfold initialiseRate
  wram_exec [ha, hb, hi, htable, hfit, hone, hnext]
  exact ⟨rfl, rfl⟩

private theorem updateBankCells {mem : ℕ → ℕ} (a num den : ℕ) :
    let out := Function.update (Function.update mem a num) (a + 1) den
    out a = num ∧ out (a + 1) = den ∧ ∀ j, j ≠ a → j ≠ a + 1 → out j = mem j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega : a ≠ a + 1), Function.update_self]
  · rw [Function.update_self]
  · intro j h₁ h₂
    rw [Function.update_of_ne h₂, Function.update_of_ne h₁]

private theorem initialiseRates_spec (s : Data 84) (w states table : ℕ)
    (hm : s.regs m = states) (htable : s.regs oldRates = table)
    (hzero : s.regs zero = 0) (hone : s.regs one = 1)
    (hfit : Fits w (table + 2 * states)) (hstatesFit : Fits w states) :
    ∃ y, ExecWithin w initialiseRates s y (8 * states + 3) ∧
      (∀ a, table ≤ a → a < table + 2 * states → y.mem a = 1) ∧
      ∀ a, a < table ∨ table + 2 * states ≤ a → y.mem a = s.mem a := by
  let u := s.set dest 0
  have huv : ExecWithin w (.op (.copy dest zero) : Code .standard 84) s u 1 := by
    simpa only [u, hzero] using
      (ExecWithin.copy (B := .standard) (w := w) (x := s) (d := dest) (s := zero))
  let P (k : ℕ) (y : Data 84) :=
    (∀ i, initialiseRate.Preserves i → y.regs i = s.regs i) ∧
    (∀ a, table ≤ a → a < table + 2 * k → y.mem a = 1) ∧
    ∀ a, a < table ∨ table + 2 * k ≤ a → y.mem a = s.mem a
  obtain ⟨y, hy, hp, _⟩ := ExecWithin.loop_count (index := dest) (limit := m)
    (body := initialiseRate) (N := states) (T := 6) P
    (fun z hz => (hz.1 m (by decide)).trans hm) (by
      intro z ⟨hregs, hmem, hframe⟩ hlt
      let i := z.regs dest
      let a := table + (i + i)
      have ha : Fits w (table + (i + i) + 1) := hfit.of_le (by omega)
      obtain ⟨out, ho, oi, om⟩ := initialiseRate_spec z w i table rfl
        ((hregs oldRates (by decide)).trans htable) ((hregs one (by decide)).trans hone) ha
        (hstatesFit.of_le (by omega))
      obtain ⟨hw₁, hw₂, hw₃⟩ := updateBankCells (mem := z.mem) a 1 1
      refine ⟨out, ho, ⟨fun j hj => (ho.regs_eq hj).trans (hregs j hj), ?_, ?_⟩, oi⟩
      · intro j h₁ h₂
        rw [om]
        by_cases h : j = a
        · exact h ▸ hw₁
        by_cases h' : j = a + 1
        · exact h' ▸ hw₂
        exact (hw₃ j h h').trans (hmem j h₁ (by dsimp only [a, i] at *; omega))
      · intro j hj
        rw [om]
        exact (hw₃ j (by dsimp only [a, i] at *; omega)
          (by dsimp only [a, i] at *; omega)).trans (hframe j (by omega)))
    (x := u) (by change 0 ≤ states; omega) (by
      change P 0 u
      refine ⟨?_, by omega, fun _ _ => rfl⟩
      intro i hi
      have hn : i ≠ dest := by
        rintro rfl
        exact (by decide : ¬initialiseRate.Preserves dest) hi
      simp only [u, Data.set_regs, Function.update_of_ne hn])
  have hy' : ExecWithin w (.loop (.lt dest m) initialiseRate) u y (states * 8 + 2) := by
    simpa only [show u.regs dest = 0 from rfl, Nat.sub_zero] using hy
  exact ⟨y, by simpa only [initialiseRates, Nat.mul_comm states 8,
    Nat.add_comm 1, Nat.add_assoc] using huv.seq hy', hp.2⟩

private def initialPointer (first count i : ℕ) : ℕ :=
  if first ≤ i ∧ i < first + count then i - first else 0

private def initialLength (first count i : ℕ) : ℕ :=
  if first ≤ i ∧ i < first + count then 1 else 0

private theorem selectInitialBank_spec (s : Data 84) (w first count i : ℕ)
    (h0 : s.regs zero = 0) (h1 : s.regs one = 1) (hi : s.regs sample = i)
    (ha : s.regs arg13 = first) (hb : s.regs arg14 = first + count)
    (hfit : Fits w i) :
    ∃ y, ExecWithin w selectInitialBank s y 6 ∧ y.mem = s.mem ∧
      y.regs bankStart = initialPointer first count i ∧
      y.regs bankLength = initialLength first count i := by
  unfold selectInitialBank
  by_cases h₁ : i < first
  · have hc : (Cond.lt sample arg13).Holds s := by simpa only [Cond.holds_lt, hi, ha] using h₁
    have hex : ExecWithin w (ram[bankStart ← zero; bankLength ← zero] : Code .standard 84)
        s ((s.set bankStart 0).set bankLength 0) 2 := by wram_exec [h0]
    refine ⟨_, (ExecWithin.branch_pos hc hex).mono (by decide), rfl, ?_, ?_⟩
    · simp [initialPointer, Nat.not_le_of_lt h₁, Data.set_regs,
        Function.update_of_ne (by decide : bankStart ≠ bankLength)]
    · simp [initialLength, Nat.not_le_of_lt h₁, Data.set_regs]
  · have hc : ¬(Cond.lt sample arg13).Holds s := by simpa only [Cond.holds_lt, hi, ha] using h₁
    by_cases h₂ : i < first + count
    · have h₂' : (Cond.lt sample arg14).Holds s := by simpa only [Cond.holds_lt, hi, hb] using h₂
      have hf : Fits w (i - first) := hfit.of_le (Nat.sub_le ..)
      have hex : ExecWithin w
          (ram[bankStart ← sample - arg13; bankLength ← one] : Code .standard 84)
          s ((s.set bankStart (i - first)).set bankLength 1) 2 := by wram_exec [ha, hi, hf, h1]
      have hbranch : ExecWithin w selectInitialBank s
          ((s.set bankStart (i - first)).set bankLength 1) 5 :=
        ExecWithin.branch_neg hc (ExecWithin.branch_pos h₂' hex)
      refine ⟨_, hbranch.mono (by decide), rfl, ?_, ?_⟩
      · simp [initialPointer, Nat.le_of_not_gt h₁, h₂, Data.set_regs,
        Function.update_of_ne (by decide : bankStart ≠ bankLength)]
      · simp [initialLength, Nat.le_of_not_gt h₁, h₂, Data.set_regs]
    · have h₂' : ¬(Cond.lt sample arg14).Holds s := by simpa only [Cond.holds_lt, hi, hb] using h₂
      have hex : ExecWithin w (ram[bankStart ← zero; bankLength ← zero] : Code .standard 84)
          s ((s.set bankStart 0).set bankLength 0) 2 := by wram_exec [h0]
      refine ⟨_, ExecWithin.branch_neg hc (ExecWithin.branch_neg h₂' hex), rfl, ?_, ?_⟩
      · simp [initialPointer, h₂, Data.set_regs,
        Function.update_of_ne (by decide : bankStart ≠ bankLength)]
      · simp [initialLength, h₂, Data.set_regs]

private theorem writeInitialBank_spec (s : Data 84) (w i table ptr len : ℕ)
    (hi : s.regs sample = i) (htable : s.regs oldMeta = table)
    (hone : s.regs one = 1) (hptr : s.regs bankStart = ptr) (hlen : s.regs bankLength = len)
    (hfit : Fits w (table + (i + i) + 1)) (hnext : Fits w (i + 1)) :
    ∃ y, ExecWithin w writeInitialBank s y 6 ∧ y.regs sample = i + 1 ∧
      y.mem = Function.update (Function.update s.mem (table + (i + i)) ptr)
        (table + (i + i) + 1) len := by
  have ha : Fits w (i + i) := hfit.of_le (by omega)
  have hb : Fits w (table + (i + i)) := hfit.of_le (Nat.le_succ _)
  unfold writeInitialBank
  wram_exec [ha, hb, hi, htable, hfit, hone, hptr, hlen, hnext]
  exact ⟨rfl, rfl⟩

private theorem initialiseMetadata_spec (s : Data 84) (w states copies start table : ℕ)
    (hm : s.regs m = states) (hr : s.regs replicas = copies)
    (hs : s.regs startState = start) (hmBase : s.regs oldMeta = table)
    (hz : s.regs zero = 0) (ho : s.regs one = 1) (hstart : start < states)
    (hfit : Fits w (table + 2 * (states * copies))) :
    ∃ y, ExecWithin w initialiseMetadata s y (14 * (states * copies) + 6) ∧
      (∀ i < states * copies,
        y.mem (table + (i + i)) = initialPointer (start * copies) copies i ∧
        y.mem (table + (i + i) + 1) = initialLength (start * copies) copies i) ∧
      ∀ a, a < table ∨ table + 2 * (states * copies) ≤ a → y.mem a = s.mem a := by
  let first := start * copies
  let limit := states * copies
  have hcount : Fits w limit := hfit.of_le (by omega)
  have hfirstLe : first + copies ≤ limit := by
    have hh := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt hstart)
    change (start + 1) * copies ≤ limit at hh
    simpa only [first, Nat.add_mul, one_mul] using hh
  have hfirstEnd : Fits w (first + copies) := hcount.of_le hfirstLe
  have hfirst : Fits w first := hfirstEnd.of_le (Nat.le_add_right ..)
  let P (k : ℕ) (u : Data 84) :=
    (∀ i, (i = zero ∨ i = one ∨ i = oldMeta) → u.regs i = s.regs i) ∧
    u.regs sampleEnd = limit ∧ u.regs arg13 = first ∧ u.regs arg14 = first + copies ∧
    (∀ i < k, u.mem (table + (i + i)) = initialPointer first copies i ∧
      u.mem (table + (i + i) + 1) = initialLength first copies i) ∧
    ∀ a, a < table ∨ table + 2 * k ≤ a → u.mem a = s.mem a
  let u := (((s.set sample 0).set sampleEnd limit).set arg13 first).set arg14 (first + copies)
  have hu : ExecWithin w prepareInitialMetadata s u 4 := by
    unfold prepareInitialMetadata
    wram_exec [hz, hm, hr, hs, show start * copies = first from rfl, hcount, hfirst, hfirstEnd]
  have hP : P 0 u := by
    refine ⟨?_, rfl, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim, fun _ _ => rfl⟩
    rintro i (rfl | rfl | rfl) <;> rfl
  have hbody (v : Data 84) (hv : P (v.regs sample) v) (hi : v.regs sample < limit) :
      ∃ y, ExecWithin w initialiseBank v y 12 ∧ P (v.regs sample + 1) y ∧
        y.regs sample = v.regs sample + 1 := by
    obtain ⟨hregs, hlim, hfirst', hlast', hbank, hframe⟩ := hv
    let i := v.regs sample
    let addr := table + (i + i)
    have h₀ : v.regs zero = 0 := (hregs zero (Or.inl rfl)).trans hz
    have h₁ : v.regs one = 1 := (hregs one (Or.inr (Or.inl rfl))).trans ho
    have hbase : v.regs oldMeta = table := (hregs oldMeta (Or.inr (Or.inr rfl))).trans hmBase
    obtain ⟨mid, hs, hmem, hp, hl⟩ := selectInitialBank_spec v w first copies i
      h₀ h₁ rfl hfirst' hlast' (hcount.of_le hi.le)
    have hAddr : Fits w (addr + 1) := hfit.of_le (by change _ ≤ table + 2 * limit; omega)
    have hidx : Fits w (i + 1) := hcount.of_le (Nat.succ_le_of_lt hi)
    obtain ⟨out, hwrite, hindex, hw⟩ := writeInitialBank_spec mid w i table
      (initialPointer first copies i) (initialLength first copies i)
      (hs.regs_eq (by decide)) ((hs.regs_eq (by decide)).trans hbase)
      ((hs.regs_eq (by decide)).trans h₁) hp hl hAddr hidx
    have hcode : ExecWithin w initialiseBank v out 12 := hs.seq hwrite
    rw [hmem] at hw
    obtain ⟨hpat, hlen, hout⟩ := updateBankCells (mem := v.mem) addr
      (initialPointer first copies i) (initialLength first copies i)
    refine ⟨out, hcode, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hindex⟩
    · rintro k (rfl | rfl | rfl)
      · exact (hcode.regs_eq (by decide)).trans (hregs zero (Or.inl rfl))
      · exact (hcode.regs_eq (by decide)).trans (hregs one (Or.inr (Or.inl rfl)))
      · exact (hcode.regs_eq (by decide)).trans (hregs oldMeta (Or.inr (Or.inr rfl)))
    · exact (hcode.regs_eq (by decide)).trans hlim
    · exact (hcode.regs_eq (by decide)).trans hfirst'
    · exact (hcode.regs_eq (by decide)).trans hlast'
    · intro k hk
      rw [hw]
      by_cases he : k = i
      · subst k
        exact ⟨hpat, hlen⟩
      · have hk' : k < i := by omega
        have h₀ := hbank k hk'
        exact ⟨(hout _ (by omega) (by omega)).trans h₀.1,
          (hout _ (by omega) (by omega)).trans h₀.2⟩
    · intro a ha
      rw [hw]
      exact (hout a (by omega) (by omega)).trans (hframe a (by omega))
  obtain ⟨y, hy, hpost, _⟩ := ExecWithin.loop_count (index := sample) (limit := sampleEnd)
    (body := initialiseBank) (N := limit) (T := 12) P
    (fun _ hv => hv.2.1) hbody (x := u) (by change 0 ≤ limit; omega) hP
  have hloop : ExecWithin w (.loop (.lt sample sampleEnd) initialiseBank) u y (limit * 14 + 2) := by
    simpa only [show u.regs sample = 0 from rfl, Nat.sub_zero] using hy
  exact ⟨y, by simpa only [initialiseMetadata, Nat.mul_comm limit 14, Nat.add_comm 4,
    Nat.add_assoc] using hu.seq hloop, hpost.2.2.2.2⟩

private theorem copyInitialCacheRow_spec (s : Data 84) (w states index base cache : ℕ)
    (row : ℕ → Bool)
    (hm : s.regs m = states) (hr : s.regs replica = index)
    (hbase : s.regs liveTable = base) (hcache : s.regs oldCache = cache)
    (hz : s.regs zero = 0) (ho : s.regs one = 1) (h1 : Fits w 1)
    (hrow : ∀ i < states, s.mem (base + i) = (row i).toNat)
    (hsep : base + states ≤ cache) (hfit : Fits w (cache + index * states + states))
    (hnext : Fits w (index + 1)) :
    ∃ y, ExecWithin w copyInitialCacheRow s y (12 * states + 8) ∧ y.regs replica = index + 1 ∧
      (∀ j < states, y.mem (cache + index * states + j) = (row j).toNat) ∧
      ∀ a, a < cache + index * states ∨ cache + index * states + states ≤ a →
        y.mem a = s.mem a := by
  let dst := cache + index * states
  have hoff : Fits w (index * states) := hfit.of_le (by omega)
  have hdst : Fits w dst := hfit.of_le (by dsimp only [dst]; omega)
  have hbefore : base + states ≤ dst := hsep.trans (Nat.le_add_right ..)
  have hmax : max (max base base) dst = dst := by rw [max_self, max_eq_right (by omega)]
  have hs : Fits w (max (max base base) dst + states) := by
    rwa [hmax]
  have hb (i : ℕ) (hi : i < states) : Fits w (s.mem (base + i)) := by
    rw [hrow i hi]
    exact h1.of_le (by cases row i <;> decide)
  unfold copyInitialCacheRow
  apply WP.exists_execWithin
  wram_exec [hm, hr, hbase, hcache, hoff, hdst]
  wram_call
    (writeMembershipRow_spec (count := states) (left := base) (right := base) (output := dst))
    [hm, hz, ho, hs, Or.inl hbefore, hb] with u ⟨hu, hf⟩
  have hrep : u.regs replica = index := by regs_frame
  have hOne : u.regs one = 1 := by regs_frame
  wram_exec [hrep, hOne, hnext]
  refine ⟨rfl, ?_, hf⟩
  intro i hi
  rw [show (u.set replica (index + 1)).mem (dst + i) = u.mem (dst + i) from rfl, hu i hi]
  simp only [membershipBit, or_self, Data.set_mem, hrow i hi]
  cases row i <;> decide

private theorem initialiseCache_spec (s : Data 84) (w states copies base cache : ℕ)
    (row : ℕ → Bool)
    (hm : s.regs m = states) (hR : s.regs replicas = copies)
    (hb : s.regs liveTable = base) (hc : s.regs oldCache = cache)
    (hz : s.regs zero = 0) (ho : s.regs one = 1) (h1 : Fits w 1)
    (hrow : ∀ i < states, s.mem (base + i) = (row i).toNat)
    (hsep : base + states ≤ cache) (hfit : Fits w (cache + copies * states))
    (hcopies : Fits w copies) :
    ∃ y, ExecWithin w initialiseCache s y (copies * (12 * states + 10) + 3) ∧
      (∀ r < copies, ∀ i < states, y.mem (cache + r * states + i) = (row i).toNat) ∧
      ∀ a, a < cache ∨ cache + copies * states ≤ a → y.mem a = s.mem a := by
  let u := s.set replica 0
  have hu : ExecWithin w (.op (.copy replica zero) : Code .standard 84) s u 1 := by
    simpa only [u, hz] using
      (ExecWithin.copy (B := .standard) (w := w) (x := s) (d := replica) (s := zero))
  let P (k : ℕ) (v : Data 84) :=
    (∀ i, copyInitialCacheRow.Preserves i → v.regs i = s.regs i) ∧
    (∀ r < k, ∀ i < states, v.mem (cache + r * states + i) = (row i).toNat) ∧
    ∀ a, a < cache ∨ cache + k * states ≤ a → v.mem a = s.mem a
  obtain ⟨y, hy, hp, _⟩ := ExecWithin.loop_count (index := replica) (limit := replicas)
    (body := copyInitialCacheRow) (N := copies) (T := 12 * states + 8) P
    (fun v hv => (hv.1 replicas (by decide)).trans hR) (by
      intro v ⟨hregs, hmem, hframe⟩ hv
      let r := v.regs replica
      have hnext : cache + r * states + states = cache + (r + 1) * states := by ring
      have hfit' : Fits w (cache + r * states + states) := hfit.of_le (by
        rw [hnext]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hv)) _)
      obtain ⟨z, he, zR, zrow, zframe⟩ := copyInitialCacheRow_spec v w states r base cache row
        ((hregs m (by decide)).trans hm) rfl ((hregs liveTable (by decide)).trans hb)
        ((hregs oldCache (by decide)).trans hc) ((hregs zero (by decide)).trans hz)
        ((hregs one (by decide)).trans ho) h1
        (fun i hi => (hframe _ (Or.inl (by omega))).trans (hrow i hi)) hsep hfit'
        (hcopies.of_le (Nat.succ_le_of_lt hv))
      refine ⟨z, he, ⟨fun i hi => (he.regs_eq hi).trans (hregs i hi), ?_, ?_⟩, zR⟩
      · intro j hj i hi
        by_cases h : j = r
        · subst j
          exact zrow i hi
        · have hj' : j < r := by omega
          have hlt : cache + j * states + i < cache + r * states := by
            have hh := Nat.mul_le_mul_right states (Nat.succ_le_of_lt hj')
            rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
            omega
          exact (zframe _ (Or.inl hlt)).trans (hmem j hj' i hi)
      · intro a ha
        change a < cache ∨ cache + (r + 1) * states ≤ a at ha
        have hwidth : r * states ≤ (r + 1) * states := Nat.mul_le_mul_right _ (Nat.le_succ _)
        exact (zframe a (by omega)).trans (hframe a (by
          change a < cache ∨ cache + r * states ≤ a
          omega)))
    (x := u) (by change 0 ≤ copies; omega) (by
      change P 0 u
      refine ⟨?_, by omega, fun _ _ => rfl⟩
      intro i hi
      have hn : i ≠ replica := by
        rintro rfl
        exact (by decide : ¬copyInitialCacheRow.Preserves replica) hi
      simp only [u, Data.set_regs, Function.update_of_ne hn])
  have hy' : ExecWithin w (.loop (.lt replica replicas) copyInitialCacheRow) u y
      (copies * (12 * states + 8 + 2) + 2) := by
    simpa only [show u.regs replica = 0 from rfl, Nat.sub_zero] using hy
  exact ⟨y, by simpa only [initialiseCache, Nat.add_comm 1, Nat.add_assoc] using hu.seq hy', hp.2⟩

private structure InitialBanksPost (s y : Data 84) (states copies start : ℕ) (row : ℕ → Bool) : Prop
    where
  stored : y.regs oldCount = copies
  total : y.regs total = copies
  rates : ∀ a, s.regs oldRates ≤ a → a < s.regs oldRates + 2 * states → y.mem a = 1
  metadata : ∀ i < states * copies,
    y.mem (s.regs oldMeta + (i + i)) = initialPointer (start * copies) copies i ∧
    y.mem (s.regs oldMeta + (i + i) + 1) = initialLength (start * copies) copies i
  cache : ∀ r < copies, ∀ i < states,
    y.mem (s.regs oldCache + r * states + i) = (row i).toNat
  frame : ∀ a, (a < s.regs oldCache ∨ s.regs oldCache + copies * states ≤ a) →
    (a < s.regs oldMeta ∨ s.regs oldMeta + 2 * (states * copies) ≤ a) →
    (a < s.regs oldRates ∨ s.regs oldRates + 2 * states ≤ a) → y.mem a = s.mem a

private theorem initialiseBanks_spec (s : Data 84) (w states copies start : ℕ) (row : ℕ → Bool)
    (hm : s.regs m = states) (hr : s.regs replicas = copies) (hs : s.regs startState = start)
    (hstart : start < states) (hz : s.regs zero = 0) (ho : s.regs one = 1) (h1 : Fits w 1)
    (hrow : ∀ i < states, s.mem (s.regs liveTable + i) = (row i).toNat)
    (hLiveBefore : s.regs liveTable + states ≤ s.regs oldCache)
    (hCacheBefore : s.regs oldCache + copies * states ≤ s.regs oldMeta)
    (hTableBefore : s.regs oldMeta + 2 * (states * copies) ≤ s.regs oldRates)
    (hFit : Fits w (s.regs oldRates + 2 * states)) (hCopiesFit : Fits w copies) :
    ∃ y, ExecWithin w initialiseBanks s y
        (8 * states + 14 * (states * copies) + copies * (12 * states + 10) + 14) ∧
      InitialBanksPost s y states copies start row := by
  let cache := s.regs oldCache
  let table := s.regs oldMeta
  let rateTable := s.regs oldRates
  have hmFit : Fits w states := hFit.of_le (by omega)
  have hcFit : Fits w (cache + copies * states) := hFit.of_le (by omega)
  have htFit : Fits w (table + 2 * (states * copies)) := hFit.of_le (by omega)
  obtain ⟨u, hU, urates, uframe⟩ :=
    initialiseRates_spec s w states rateTable hm rfl hz ho hFit hmFit
  have uM : u.regs m = states := (hU.regs_eq (by decide)).trans hm
  have uR : u.regs replicas = copies := (hU.regs_eq (by decide)).trans hr
  have uS : u.regs startState = start := (hU.regs_eq (by decide)).trans hs
  have uT : u.regs oldMeta = table := hU.regs_eq (by decide)
  have uZ : u.regs zero = 0 := (hU.regs_eq (by decide)).trans hz
  have uO : u.regs one = 1 := (hU.regs_eq (by decide)).trans ho
  obtain ⟨v, hV, vmeta, vframe⟩ :=
    initialiseMetadata_spec u w states copies start table uM uR uS uT uZ uO hstart htFit
  have vM : v.regs m = states := (hV.regs_eq (by decide)).trans uM
  have vR : v.regs replicas = copies := (hV.regs_eq (by decide)).trans uR
  have vZ : v.regs zero = 0 := (hV.regs_eq (by decide)).trans uZ
  have vO : v.regs one = 1 := (hV.regs_eq (by decide)).trans uO
  have vL : v.regs liveTable = s.regs liveTable :=
    (hV.regs_eq (by decide)).trans (hU.regs_eq (by decide))
  have vC : v.regs oldCache = cache := (hV.regs_eq (by decide)).trans (hU.regs_eq (by decide))
  have vrow (i : ℕ) (hi : i < states) : v.mem (s.regs liveTable + i) = (row i).toNat := by
    rw [vframe _ (Or.inl (by omega)), uframe _ (Or.inl (by omega))]
    exact hrow i hi
  obtain ⟨y, hY, ycache, yframe⟩ := initialiseCache_spec v w states copies (s.regs liveTable) cache
    row vM vR vL vC vZ vO h1 vrow hLiveBefore hcFit hCopiesFit
  have yR : y.regs replicas = copies := (hY.regs_eq (by decide)).trans vR
  let out := (y.set oldCount copies).set total copies
  have hout : ExecWithin w setInitialCount y out 2 := by
    unfold setInitialCount
    wram_exec [yR]
  have hcount : out.regs oldCount = copies := rfl
  have htotal : out.regs total = copies := rfl
  have hmem : out.mem = y.mem := rfl
  refine ⟨out, (hU.seq (hV.seq (hY.seq hout))).mono (by omega), hcount, htotal, ?_, ?_, ?_, ?_⟩
  · intro a ha hb
    rw [hmem, yframe _ (Or.inr (by omega)), vframe _ (Or.inr (by omega))]
    exact urates a ha hb
  · intro i hi
    have hu : table + (i + i) < table + 2 * (states * copies) := by omega
    rw [hmem, yframe _ (Or.inr (by omega)), yframe _ (Or.inr (by omega))]
    exact vmeta i hi
  · exact ycache
  · intro a hac ham har
    rw [hmem, yframe _ hac, vframe _ ham, uframe _ har]

private structure BankLayout where
  cache : ℕ
  metadata : ℕ
  rates : ℕ

private def activeLayout (s : Data 84) : BankLayout :=
  ⟨s.regs oldCache, s.regs oldMeta, s.regs oldRates⟩

private def destinationLayout (s : Data 84) : BankLayout :=
  ⟨s.regs newCache, s.regs newMeta, s.regs newRates⟩

private def bankAddress (layout : BankLayout) (copies state replica : ℕ) : ℕ :=
  layout.metadata + 2 * (state * copies + replica)

private def bankLengthAt (layout : BankLayout) (copies state replica : ℕ) (s : Data 84) : ℕ :=
  s.mem (bankAddress layout copies state replica + 1)

private def rateRead (layout : BankLayout) (s : Data 84) (state : ℕ) : Rate :=
  (parseRate (s.mem (layout.rates + 2 * state))
    (s.mem (layout.rates + 2 * state + 1))).getD Rate.one

private theorem rateRead_eq {layout : BankLayout} {s : Data 84} {state : ℕ} (p : Rate)
    (hn : s.mem (layout.rates + 2 * state) = p.num)
    (hd : s.mem (layout.rates + 2 * state + 1) = p.den) :
    rateRead layout s state = p := by
  have hp : 0 < p.num ∧ p.num ≤ p.den := ⟨p.num_pos, p.num_le_den⟩
  simp only [rateRead, hn, hd, parseRate, dite_eq_left hp, Option.getD_some]

private def readBank (states copies : ℕ) (layout : BankLayout) (s : Data 84)
    (state replica : ℕ) : List (Vector Bool states) :=
  (finishedBankAt states layout.cache (bankAddress layout copies state replica) s).map Vector.ofFn

private def readState (states copies : ℕ) (layout : BankLayout) (s : Data 84) (state : ℕ) :
    StateSamples (Vector Bool states) :=
  ⟨rateRead layout s state,
    ((List.range copies).map (readBank states copies layout s state)).toArray⟩

private def readLayer (states copies count : ℕ) (layout : BankLayout) (s : Data 84) :
    SampleBanks (Vector Bool states) :=
  ⟨((List.range count).map (readState states copies layout s)).toArray, s.regs total⟩

private theorem readBank_length (states copies : ℕ) (layout : BankLayout) (s : Data 84)
    (state replica : ℕ) :
    (readBank states copies layout s state replica).length =
      bankLengthAt layout copies state replica s := by
  simp only [readBank, finishedBankAt, List.length_map, List.length_ofFn, bankLengthAt]

private theorem readBank_getElem {states copies : ℕ} {layout : BankLayout} {s : Data 84}
    {state replica i : ℕ} (hi : i < (readBank states copies layout s state replica).length) :
    (readBank states copies layout s state replica)[i] =
      Vector.ofFn (readCacheRow states layout.cache
        (s.mem (bankAddress layout copies state replica) + i) s) := by
  simp only [readBank, finishedBankAt, List.getElem_map, List.getElem_ofFn]

private theorem readLayer_rows (states copies count : ℕ) (layout : BankLayout) (s : Data 84)
    (i : ℕ) (hi : i < count) :
    (readLayer states copies count layout s).rows[i]? =
      some (readState states copies layout s i) := by
  simp only [readLayer, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hi,
    Option.map_some]

private theorem readState_replicas (states copies : ℕ) (layout : BankLayout) (s : Data 84)
    (state r : ℕ) (hr : r < copies) :
    (readState states copies layout s state).replicas[r]? =
      some (readBank states copies layout s state r) := by
  simp only [readState, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hr,
    Option.map_some]

private structure ValidCache (s : Data 84) (layout : BankLayout)
    (states copies processed stored bound : ℕ) : Prop where
  words : ∀ i < stored, ∀ j < states, s.mem (layout.cache + i * states + j) ≤ 1
  bank_ends : ∀ i < processed, ∀ r < copies,
    s.mem (bankAddress layout copies i r) + bankLengthAt layout copies i r s ≤ stored
  stored_eq : ∑ i ∈ Finset.range processed, ∑ r ∈ Finset.range copies,
    bankLengthAt layout copies i r s = stored
  rate_matches : ∀ i < processed,
    let p := rateRead layout s i
    s.mem (layout.rates + 2 * i) = p.num ∧ s.mem (layout.rates + 2 * i + 1) = p.den
  rate_bound : ∀ i < processed, let p := rateRead layout s i; p.num ≤ bound ∧ p.den ≤ bound

private theorem ValidCache.readCell {s : Data 84} {layout : BankLayout}
    {states copies processed stored bound : ℕ}
    (h : ValidCache s layout states copies processed stored bound)
    (i : ℕ) (hi : i < stored) (j : Fin states) :
    s.mem (layout.cache + i * states + j.val) =
      (readCacheRow states layout.cache i s j).toNat := by
  have hc := h.words i hi j.val j.isLt
  simp only [readCacheRow]
  cases hval : s.mem (layout.cache + i * states + j.val) with
  | zero => rfl
  | succ v =>
    have hv : v = 0 := by omega
    subst v
    rfl

private theorem initialBankAddress (start copies i r : ℕ) (hr : r < copies) :
    initialPointer (start * copies) copies (i * copies + r) = (if i = start then r else 0) ∧
    initialLength (start * copies) copies (i * copies + r) = (if i = start then 1 else 0) := by
  rcases lt_trichotomy i start with h | rfl | h
  · have hh := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
    simp [initialPointer, initialLength, h.ne, show ¬start * copies ≤ i * copies + r by omega]
  · simp [initialPointer, initialLength, hr]
  · have hh := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
    simp [initialPointer, initialLength, h.ne',
      show ¬i * copies + r < start * copies + copies by omega]

private theorem initialBanksPost_valid (s y : Data 84) (x : Instance) (copies : ℕ)
    (h : InitialBanksPost s y x.states copies x.start.val (fun j => decide (x.start.val = j))) :
    ValidCache y (activeLayout s) x.states copies x.states copies 1 := by
  let layout := activeLayout s
  have hmeta (i : ℕ) (hi : i < x.states) (r : ℕ) (hr : r < copies) :
      y.mem (bankAddress layout copies i r) = (if i = x.start.val then r else 0) ∧
        bankLengthAt layout copies i r y = (if i = x.start.val then 1 else 0) := by
    have hh := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt hi)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
    obtain ⟨a, b⟩ := h.metadata (i * copies + r) (by omega)
    rw [initialBankAddress x.start.val copies i r hr |>.1] at a
    rw [initialBankAddress x.start.val copies i r hr |>.2] at b
    simpa only [bankLengthAt, bankAddress, activeLayout, layout, two_mul] using And.intro a b
  have hrate (i : ℕ) (hi : i < x.states) :
      y.mem (layout.rates + 2 * i) = 1 ∧ y.mem (layout.rates + 2 * i + 1) = 1 := by
    change y.mem (s.regs oldRates + 2 * i) = 1 ∧ y.mem (s.regs oldRates + 2 * i + 1) = 1
    exact ⟨h.rates _ (by omega) (by omega), h.rates _ (by omega) (by omega)⟩
  have hEq (i : ℕ) (hi : i < x.states) : rateRead layout y i = Rate.one :=
    rateRead_eq Rate.one (hrate i hi).1 (hrate i hi).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    change y.mem (s.regs oldCache + i * x.states + j) ≤ 1
    rw [h.cache i hi j hj]
    cases decide (x.start.val = j) <;> decide
  · intro i hi r hr
    rw [(hmeta i hi r hr).1, (hmeta i hi r hr).2]
    split <;> omega
  · have he (i : ℕ) (hi : i ∈ Finset.range x.states) :
        (∑ r ∈ Finset.range copies, bankLengthAt layout copies i r y) =
          if i = x.start.val then copies else 0 := by
      rw [Finset.sum_congr rfl (fun r hr =>
        (hmeta i (Finset.mem_range.mp hi) r (Finset.mem_range.mp hr)).2)]
      split <;> simp
    rw [Finset.sum_congr rfl he]
    simp [x.start.isLt]
  · intro i hi
    rw [hEq i hi]
    exact hrate i hi
  · intro i hi
    rw [hEq i hi]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem witnessReferences_bounds (first : ℕ) (flags : List Bool) :
    (witnessReferences first flags).length ≤ flags.length ∧
      ∀ ref ∈ witnessReferences first flags, first ≤ ref ∧ ref < first + flags.length := by
  induction flags generalizing first with
  | nil => simp [witnessReferences]
  | cons flag tail ih =>
    obtain ⟨hl, hm⟩ := ih (first + 1)
    cases flag
    · simp only [witnessReferences, Bool.false_eq_true, ite_false, List.length_cons]
      refine ⟨hl.trans (Nat.le_succ _), ?_⟩
      intro i hi
      obtain ⟨a, b⟩ := hm i hi
      exact ⟨by omega, by omega⟩
    · simp only [witnessReferences, ite_true, List.length_cons, List.mem_cons]
      refine ⟨Nat.succ_le_succ hl, ?_⟩
      intro i hi
      rcases hi with rfl | hi
      · omega
      · obtain ⟨a, b⟩ := hm i hi
        exact ⟨by omega, by omega⟩

private def flagsForBank {α : Type} (eligible : α → Bool → Bool) (parents : List α) : List Bool :=
  parents.flatMap fun parent => [eligible parent false, eligible parent true]

private theorem flagsForBank_length {α : Type} (eligible : α → Bool → Bool) (parents : List α) :
    (flagsForBank eligible parents).length = 2 * parents.length := by
  induction parents with
  | nil => rfl
  | cons a as ih =>
    simp only [flagsForBank, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at *
    omega

private theorem projectWitnessReferences {α β : Type} (eligible : α → Bool → Bool)
    (extend : α → Bool → β) (decode : ℕ → β) (parents : List α) (start : ℕ)
    (h : ∀ i (hi : i < parents.length) (b : Bool),
      decode (2 * (start + i) + b.toNat) = extend parents[i] b) :
    (witnessReferences (2 * start) (flagsForBank eligible parents)).map decode =
      parents.flatMap (fun x => [false, true].filterMap fun b =>
        if eligible x b then some (extend x b) else none) := by
  induction parents generalizing start with
  | nil => rfl
  | cons a as ih =>
    have h₀ : decode (2 * start) = extend a false := by
      simpa only [Nat.add_zero, Bool.toNat_false, List.getElem_cons_zero]
        using h 0 (Nat.zero_lt_succ _) false
    have h₁ : decode (2 * start + 1) = extend a true := by
      simpa only [Nat.add_zero, Bool.toNat_true, List.getElem_cons_zero]
        using h 0 (Nat.zero_lt_succ _) true
    have htail (i : ℕ) (hi : i < as.length) (b : Bool) :
        decode (2 * (start + 1 + i) + b.toNat) = extend as[i] b := by
      have hh := h (i + 1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hi) b
      rw [List.getElem_cons_succ] at hh
      rw [show start + 1 + i = start + (i + 1) by omega]
      exact hh
    have he : 2 * start + 1 + 1 = 2 * (start + 1) := by omega
    have ih0 := ih (start + 1) htail
    simp only [flagsForBank] at ih0
    cases hf : eligible a false <;> cases ht : eligible a true <;>
      simp only [flagsForBank, List.flatMap_cons, List.cons_append, List.nil_append,
        witnessReferences, hf, ht, Bool.false_eq_true, ite_false, ite_true, List.map_cons,
        List.filterMap_cons, List.filterMap_nil, he, h₀, h₁, ih0]

private theorem flagsForBank_index {α : Type} (eligible : α → Bool → Bool) (parents : List α)
    (i : ℕ) (hi : i < parents.length) (b : Bool) :
    (flagsForBank eligible parents)[2 * i + b.toNat]'(by
      rw [flagsForBank_length]
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega) =
      eligible parents[i] b := by
  induction parents generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => cases b <;> rfl
    | succ i =>
      have he : 2 * (i + 1) + b.toNat = 2 + (2 * i + b.toNat) := by omega
      simp only [flagsForBank, List.flatMap_cons, List.cons_append, List.nil_append,
        ← Nat.succ_eq_add_one] at *
      simpa only [he, Nat.add_comm 2, ← Nat.add_assoc, List.getElem_cons_succ] using
        ih i (Nat.lt_of_succ_lt_succ hi)

private def cachedEligible (x : Instance) (target : Fin x.states) (source : ℕ)
    (parent : Vector Bool x.states) (letter : Bool) : Bool :=
  decide (((x.predecessor (fun i => parent[i.val]) letter target).map Fin.val) = some source)

private def planSource (x : Instance) (target : Fin x.states) (copies : ℕ) (s : Data 84)
    (r i : ℕ) : SourcePlan :=
  let layout := activeLayout s
  let parents := readBank x.states copies layout s i r
  let flags := flagsForBank (cachedEligible x target i) parents
  ⟨s.mem (bankAddress layout copies i r), parents.length, rateRead layout s i, flags,
    flagsForBank_length _ _⟩

private theorem replicaLengthSum_finset (f : ℕ → ℕ) (n : ℕ) :
    replicaLengthSum f 0 n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [replicaLengthSum]
  | succ n ih =>
    rw [replicaLengthSum_succ, Finset.sum_range_succ, ih, Nat.zero_add]

private theorem planSource_scan_count (x : Instance) (target : Fin x.states)
    (copies stored bound : ℕ) (s : Data 84)
    (h : ValidCache s (activeLayout s) x.states copies x.states stored bound) :
    replicaLengthSum (fun r =>
      replicaLengthSum (fun i => (planSource x target copies s r i).flags.length) 0 x.states)
      0 copies = 2 * stored := by
  simp_rw [replicaLengthSum_finset, planSource, flagsForBank_length, readBank_length,
    ← Finset.mul_sum]
  rw [Finset.sum_comm, h.stored_eq]

private def WitnessRows (x : Instance) (s : Data 84) (stored : ℕ) : Prop :=
  ∀ i < stored, ∀ b : Bool, ∀ j : Fin x.states,
    s.mem (extensionAddress (s.regs witnesses) x.states i b + j.val) =
      witnessValue x (readCacheRow x.states (s.regs oldCache) i s) b j

private theorem witnessValue_eq_tag (x : Instance) (row : Fin x.states → Bool) (b : Bool)
    (j : Fin x.states) (i : ℕ) :
    (witnessValue x row b j = i + 1) ↔
      (x.predecessor row b j).map Fin.val = some i := by
  unfold witnessValue
  cases h : x.predecessor row b j <;> simp

private theorem planSource_input (x : Instance) (target : Fin x.states) (copies stored bound : ℕ)
    (s : Data 84) (h : ValidCache s (activeLayout s) x.states copies x.states stored bound)
    (hRows : WitnessRows x s stored)
    (hm : s.regs m = x.states) (hr : s.regs replicas = copies)
    (hd : s.regs dest = target.val)
    (hmeta : s.regs oldMeta + 2 * (x.states * copies) ≤ s.regs stageSamples)
    (hrate : s.regs oldRates + 2 * x.states ≤ s.regs stageSamples)
    (hspace : s.regs witnesses + (2 * stored + 1) * x.states ≤ s.regs stageSamples)
    (r : ℕ) (hr' : r < copies) (i : ℕ) (hi : i < x.states) :
    StageSourceAt (s.set replica r) i (s.regs stageSamples) (planSource x target copies s r i) := by
  let plan := planSource x target copies s r i
  let layout := activeLayout s
  let parents := readBank x.states copies layout s i r
  have hcount : plan.count = parents.length := rfl
  have hstart : plan.start = s.mem (bankAddress layout copies i r) := rfl
  have hflags := plan.count_eq
  have hlen : parents.length = bankLengthAt layout copies i r s := readBank_length ..
  have hend : plan.start + plan.count ≤ stored := by
    rw [hstart, hcount, hlen]
    exact h.bank_ends i hi r hr'
  have hmetaEq : sourceMetaAddress ((s.set replica r).set source i) =
      bankAddress layout copies i r := by
    simp only [sourceMetaAddress, bankAddress, activeLayout, layout, two_mul, Data.set_regs,
      Function.update_self, Function.update_of_ne (by decide : oldMeta ≠ source),
      Function.update_of_ne (by decide : oldMeta ≠ replica),
      Function.update_of_ne (by decide : replicas ≠ source),
      Function.update_of_ne (by decide : replicas ≠ replica),
      Function.update_of_ne (by decide : replica ≠ source), hr]
  have hrateEq : sourceRateAddress ((s.set replica r).set source i) = layout.rates + 2 * i := by
    simp only [sourceRateAddress, activeLayout, layout, two_mul, Data.set_regs,
      Function.update_self, Function.update_of_ne (by decide : oldRates ≠ source),
      Function.update_of_ne (by decide : oldRates ≠ replica)]
  have hwanted : s.regs witnesses + target.val + (2 * plan.start + plan.flags.length) * x.states <
      s.regs stageSamples := by
    have hh := Nat.mul_le_mul_right x.states (show 2 * plan.start + plan.flags.length ≤
      2 * stored by omega)
    rw [Nat.add_mul, one_mul] at hspace
    have hj := target.isLt
    omega
  have hrates := h.rate_matches i hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmetaEq]; exact hstart.symm
  · rw [hmetaEq]; exact hlen.symm
  · rw [hrateEq]; exact hrates.1
  · rw [hrateEq]; exact hrates.2
  · rw [hmetaEq]
    change s.regs oldMeta + 2 * (i * copies + r) + 1 < s.regs stageSamples
    have hh := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt hi)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
    omega
  · rw [hrateEq]
    change s.regs oldRates + 2 * i + 1 < s.regs stageSamples
    omega
  · simpa only [Data.set_regs, Function.update_of_ne (by decide : witnesses ≠ replica),
      Function.update_of_ne (by decide : dest ≠ replica),
      Function.update_of_ne (by decide : m ≠ replica), hm, hd] using hwanted
  · intro j hj
    let k := j / 2
    let b : Bool := decide (j % 2 = 1)
    have hbit : b.toNat = j % 2 := by
      have hh := Nat.mod_lt j (by decide : 0 < 2)
      by_cases he : j % 2 = 1
      · simp [b, he]
      · simp [b, show j % 2 = 0 by omega]
    have hsplit : 2 * k + b.toNat = j := by
      rw [hbit]
      exact Nat.div_add_mod j 2
    have hk : k < parents.length := by
      change j < plan.flags.length at hj
      omega
    have haddr : s.regs witnesses + target.val + (2 * plan.start + j) * x.states =
        extensionAddress (s.regs witnesses) x.states (plan.start + k) b + target.val := by
      unfold extensionAddress
      rw [show 2 * (plan.start + k) + b.toNat = 2 * plan.start + j by omega]
      omega
    have hor := hRows (plan.start + k) (by omega) b target
    have hparent :
        parents[k] = Vector.ofFn (readCacheRow x.states (s.regs oldCache) (plan.start + k) s) :=
      readBank_getElem hk
    have hp : (plan.flags[j]) = cachedEligible x target i parents[k] b := by
      have hh := flagsForBank_index (cachedEligible x target i) parents k hk b
      exact (getElem_congr (rfl : plan.flags = flagsForBank (cachedEligible x target i) parents)
        hsplit.symm hj).trans hh
    change decide (s.mem (s.regs witnesses + s.regs dest +
      (2 * plan.start + j) * s.regs m) = i + 1) = plan.flags[j]
    rw [hm, hd, haddr, hor, hp, hparent]
    simp only [cachedEligible, Vector.getElem_ofFn, witnessValue_eq_tag]

private def decodeWitness (x : Instance) (s : Data 84) (ref : ℕ) : Vector Bool x.states :=
  Vector.ofFn (readCacheRow x.states (s.regs witnesses) ref s)

private theorem decodeWitness_eq (x : Instance) (s : Data 84) (stored : ℕ)
    (h : WitnessRows x s stored) (i : ℕ) (hi : i < stored) (b : Bool) :
    decodeWitness x s (2 * i + b.toNat) =
      Vector.ofFn (fun j =>
        (x.predecessor (readCacheRow x.states (s.regs oldCache) i s) b j).isSome) := by
  apply congrArg Vector.ofFn
  funext j
  change decide (s.mem (extensionAddress (s.regs witnesses) x.states i b + j.val) ≠ 0) = _
  rw [h i hi b j]
  unfold witnessValue
  cases x.predecessor (readCacheRow x.states (s.regs oldCache) i s) b j <;> simp

private def referenceEntries (x : Instance) (target : Fin x.states) (copies : ℕ) (s : Data 84)
    (r : ℕ) : List (ℕ × ℚ) :=
  (List.range x.states).flatMap (sourceEntries ∘ planSource x target copies s r)

private theorem referenceEntries_project (x : Instance) (target : Fin x.states)
    (s : Data 84) (copies stored bound r : ℕ)
    (h : ValidCache s (activeLayout s) x.states copies x.states stored bound)
    (hw : WitnessRows x s stored) (hr : r < copies) :
    (referenceEntries x target copies s r).map (fun entry => (decodeWitness x s entry.1, entry.2)) =
      cachedStateCandidates x (readLayer x.states copies x.states (activeLayout s) s).rows
        target r := by
  let layout := activeLayout s
  rw [referenceEntries, List.map_flatMap, cachedStateCandidates_eq,
    ← List.map_coe_finRange_eq_range, List.flatMap_map]
  apply congrArg (List.flatMap · (List.finRange x.states))
  funext i
  simp only [Function.comp_apply, readLayer_rows _ _ _ _ _ _ i.isLt, Option.bind_some,
    Option.getD_some, Option.map_some]
  rw [readState_replicas _ _ _ _ _ _ hr, Option.getD_some]
  let parents := readBank x.states copies layout s i.val r
  let start := s.mem (bankAddress layout copies i.val r)
  let q := rateRead layout s i.val
  let next (parent : Vector Bool x.states) (b : Bool) :=
    Vector.ofFn (fun j => (x.predecessor (fun a => parent[a.val]) b j).isSome)
  have hEnd : start + parents.length ≤ stored := by
    rw [readBank_length]
    exact h.bank_ends i.val i.isLt r hr
  have hdecode (k : ℕ) (hk : k < parents.length) (b : Bool) :
      decodeWitness x s (2 * (start + k) + b.toNat) = next parents[k] b := by
    rw [decodeWitness_eq x s stored hw (start + k) (by omega) b]
    have he := readBank_getElem hk
    change parents[k] = Vector.ofFn (readCacheRow x.states (s.regs oldCache) (start + k) s) at he
    rw [he]
    simp only [next, Vector.getElem_ofFn]
  have hnorm := projectWitnessReferences (cachedEligible x target i.val)
    (fun parent b => (next parent b, q.value)) (fun ref => (decodeWitness x s ref, q.value))
    parents start (fun k hk b => congrArg (fun row => (row, q.value)) (hdecode k hk b))
  simp only [sourceEntries, List.map_map, Function.comp_def, planSource, readState]
  refine hnorm.trans ?_
  apply congrArg (List.flatMap · parents)
  funext parent
  have he (b : Bool) :
      ((cachedEligible x target i.val parent b) = true) ↔
      x.predecessor (fun a => parent[a.val]) b target = some i := by
    simp only [cachedEligible, decide_eq_true_eq]
    exact ⟨fun h => (Option.map_injective Fin.val_injective) h,
      congrArg (Option.map Fin.val)⟩
  simp only [he, next, q, layout]

private theorem referenceEntries_limits (x : Instance) (target : Fin x.states)
    (s : Data 84) (copies stored bound r : ℕ)
    (h : ValidCache s (activeLayout s) x.states copies x.states stored bound)
    (hr : r < copies) :
    (referenceEntries x target copies s r).length ≤
        replicaLengthSum (fun i => (planSource x target copies s r i).flags.length) 0 x.states ∧
      ∀ p ∈ referenceEntries x target copies s r, p.1 < 2 * stored := by
  have hlen (i : ℕ) : (sourceEntries (planSource x target copies s r i)).length ≤
      (planSource x target copies s r i).flags.length := by
    rw [sourceEntries, List.length_map]
    exact (witnessReferences_bounds ..).1
  constructor
  · rw [referenceEntries, List.length_flatMap, replicaLengthSum_eq_sum]
    exact List.sum_le_sum (fun i _ => hlen i)
  · intro p hp
    obtain ⟨i, hi, hentry⟩ := List.mem_flatMap.mp hp
    have hil := List.mem_range.mp hi
    let plan := planSource x target copies s r i
    obtain ⟨ref, href, rfl⟩ := List.mem_map.mp hentry
    have hlimit := (witnessReferences_bounds (2 * plan.start) plan.flags).2 ref href
    have hend : plan.start + plan.count ≤ stored := by
      change s.mem (bankAddress (activeLayout s) copies i r) +
        (readBank x.states copies (activeLayout s) s i r).length ≤ stored
      rw [readBank_length]
      exact h.bank_ends i hil r hr
    have hh := plan.count_eq
    omega

private def ScratchLayout.swapped (l : ScratchLayout) : ScratchLayout :=
  { l with
    cache₀ := l.cache₁
    cache₁ := l.cache₀
    meta₀ := l.meta₁
    meta₁ := l.meta₀
    rate₀ := l.rate₁
    rate₁ := l.rate₀ }

private theorem ScratchLayout.swapped_swapped (l : ScratchLayout) : l.swapped.swapped = l := by
  cases l
  rfl

private structure WorkspaceBounds (s : Data 84) (x : Instance) (params : SamplerParameters) :
    Prop where
  cache_side :
    s.regs oldCache + 3 * params.sampleCap * x.states ≤ s.regs newCache ∨
    s.regs newCache + 3 * params.sampleCap * x.states ≤ s.regs oldCache
  meta_side :
    s.regs oldMeta + 2 * (x.states * (params.batchSize * params.batches)) ≤ s.regs newMeta ∨
    s.regs newMeta + 2 * (x.states * (params.batchSize * params.batches)) ≤ s.regs oldMeta
  rate_side :
    s.regs oldRates + 2 * x.states ≤ s.regs newRates ∨
    s.regs newRates + 2 * x.states ≤ s.regs oldRates
  cache_before : max (s.regs oldCache) (s.regs newCache) + 3 * params.sampleCap * x.states ≤
    min (s.regs oldMeta) (s.regs newMeta)
  meta_before : max (s.regs oldMeta) (s.regs newMeta) +
    2 * (x.states * (params.batchSize * params.batches)) ≤ min (s.regs oldRates) (s.regs newRates)
  rate_before : max (s.regs oldRates) (s.regs newRates) + 2 * x.states ≤ s.regs witnesses
  witness_before : s.regs witnesses + 2 * params.sampleCap * x.states ≤ s.regs stageSamples
  stage_before : s.regs stageSamples + 2 * params.sampleCap ≤ s.regs finishSamples
  finish_before : s.regs finishSamples + 2 * params.sampleCap ≤ s.regs stageMeta
  stage_meta_before : s.regs stageMeta + 2 * (params.batchSize * params.batches) ≤ s.regs totals
  totals_scratch : s.regs totalsScratch = s.regs totals + params.batches
  totals_before : s.regs totals + 2 * params.batches ≤ s.regs falseLive

private theorem workspaceBounds (s : Data 84) (x : Instance) (p t : ℕ)
    (h : ScratchAllocated s (machineLayout x p t) ∨
      ScratchAllocated s (machineLayout x p t).swapped) :
    WorkspaceBounds s x (cubicParameters x p) := by
  let lay := machineLayout x p t
  have limits : lay.cache₀ + 3 * (cubicParameters x p).sampleCap * x.states = lay.cache₁ ∧
      lay.cache₁ + 3 * (cubicParameters x p).sampleCap * x.states = lay.meta₀ ∧
      lay.meta₀ + 2 * (x.states * ((cubicParameters x p).batchSize *
        (cubicParameters x p).batches)) = lay.meta₁ ∧
      lay.meta₁ + 2 * (x.states * ((cubicParameters x p).batchSize *
        (cubicParameters x p).batches)) = lay.rate₀ ∧
      lay.rate₀ + 2 * x.states = lay.rate₁ ∧ lay.rate₁ + 2 * x.states = lay.witness := by
    dsimp only [lay, machineLayout, scratchLayout]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  obtain ⟨a, b, c, d, e, f⟩ := limits
  have hcache : lay.cache₀ ≤ lay.cache₁ := by omega
  have hmeta : lay.meta₀ ≤ lay.meta₁ := by omega
  have hrate : lay.rate₀ ≤ lay.rate₁ := by omega
  have hs : lay.witness + 2 * (cubicParameters x p).sampleCap * x.states = lay.staged := by
    dsimp only [lay, machineLayout, scratchLayout]
    ring
  have hb : lay.staged + 2 * (cubicParameters x p).sampleCap = lay.retained := by
    dsimp only [lay, machineLayout, scratchLayout]
    ring
  have hc : lay.retained + 2 * (cubicParameters x p).sampleCap = lay.stagedMeta := by
    dsimp only [lay, machineLayout, scratchLayout]
    ring
  have hd : lay.stagedMeta + 2 * ((cubicParameters x p).batchSize *
        (cubicParameters x p).batches) = lay.sums := by
    dsimp only [lay, machineLayout, scratchLayout]
    ring
  have he : lay.sums + (cubicParameters x p).batches = lay.sumsScratch := rfl
  have hf : lay.sums + 2 * (cubicParameters x p).batches = lay.live₀ := by
    dsimp only [lay, machineLayout, scratchLayout]
    ring
  change ScratchAllocated s lay ∨ ScratchAllocated s lay.swapped at h
  rcases h with h | h <;> constructor <;>
    simp only [h.cache₀_eq, h.cache₁_eq, h.meta₀_eq, h.meta₁_eq, h.rate₀_eq, h.rate₁_eq,
      h.witness_eq, h.staged_eq, h.retained_eq, h.stagedMeta_eq, h.totals_eq, h.totalsScratch_eq,
      h.live₀_eq, ScratchLayout.swapped] <;> omega

private theorem ratePower_mul_fits (x : Instance) (p t w : ℕ)
    (hwidth : countNFAWordWidth x p t ≤ w) :
    Fits w ((rateMultiplierBound x (cubicParameters x p) ^ x.length) ^ 2) := by
  let kw := estimateKeyWidth x (cubicParameters x p)
  let bound := rateMultiplierBound x (cubicParameters x p)
  have h₀ : bound ^ x.length ≤ (2 ^ kw) := by
    have h : bound ≤ 2 ^ Nat.clog 2 bound := Nat.le_pow_clog Nat.one_lt_two _
    calc
      _ ≤ (2 ^ Nat.clog 2 bound) ^ x.length := Nat.pow_le_pow_left h _
      _ ≤ 2 ^ kw := by
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        change Nat.clog 2 bound * x.length ≤ x.length * Nat.clog 2 bound + 1
        rw [Nat.mul_comm (Nat.clog 2 bound)]
        exact Nat.le_succ _
  have h₁ : 2 * kw < w := by
    have hh := (le_max_left (5 * kw + 2) _).trans hwidth
    omega
  apply Fits.of_le (v := 2 ^ (2 * kw))
  · exact Nat.pow_lt_pow_right Nat.one_lt_two h₁
  · rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h₀ _

private theorem replicaLengthSum_prefix (size : ℕ → ℕ) (start count : ℕ) :
    replicaLengthSum size 0 (start + count) =
      replicaLengthSum size 0 start + replicaLengthSum size start count := by
  induction count with
  | zero => simp [replicaLengthSum]
  | succ i ih =>
    rw [← Nat.add_assoc, replicaLengthSum_succ, ih, replicaLengthSum_succ, Nat.zero_add]
    omega

private theorem replicaLengthSum_window_le (size : ℕ → ℕ) {start count total : ℕ}
    (h : start + count ≤ total) :
    replicaLengthSum size start count ≤ replicaLengthSum size 0 total := by
  have hm := replicaLengthSum_mono size h
  rw [replicaLengthSum_prefix] at hm
  omega

private theorem upperCount_le (xs : List ℕ) (bound : ℕ) (h : ∀ a ∈ xs, a ≤ bound) :
    upperCount xs ≤ bound := by
  unfold upperCount
  cases he : (xs.mergeSort (fun a b => decide (a ≤ b)))[xs.length / 2]? with
  | none => exact Nat.zero_le _
  | some a =>
    exact h a ((List.mergeSort_perm _ _).mem_iff.mp (List.mem_of_getElem? he))

end Cslib.Complexity.SharpNFA
