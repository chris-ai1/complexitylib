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
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Clog
import Mathlib.Data.List.GetD

/-!
# Native word-RAM program for the cached binary #NFA sampler

The program prepares live-state rows once, then performs independent capped runs. Each run
stores reachability rows for the current banks, computes both witness rows per occurrence,
and compacts surviving references into the next bank. The outer median operates on exact
packed estimates. The verified program has the exact decoded law of the capped sampler,
including the zero count for an empty accepted slice.

The running-time theorem specializes Theorem 1.1 of the revised Meel–de Colnet manuscript,
“Towards Practical FPRAS for #NFA: Exploiting the Power of Dependence” (author-supplied PDF
dated October 22, 2026),
to a binary alphabet and elementary Boolean products with witnesses. The native input encodes
the prescribed length in a word rather than unary. The program uses standard-basis arithmetic
on explicitly bounded words and one instruction per bounded uniform draw.

## Main results

* `countNFAProgram_law`: pathwise halting, a draw bound, and the exact law of the decoded output.
* `countNFAProgram_cubic`: the cubic worst-case instruction bound and the multiplicative
  approximation guarantee.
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

private def stageAndFinish : Code .standard 84 :=
  .seq stageDestination (.seq updateDestinationRate finishDestination)

private def sampleOneDestination : Code .standard 84 := .seq computePrior stageAndFinish

private def advanceDestination : Code .standard 84 :=
  .op (.bin .add dest dest one)

private def destinationLoopStep : Code .standard 84 :=
  .seq (.branch (.lt total cap) sampleOneDestination (.op (.copy tmp tmp))) advanceDestination

private def startDestinations : Code .standard 84 := ram[ dest ← zero; newCount ← zero ]

private def sampleDestinations : Code .standard 84 :=
  .seq startDestinations (.loop (.lt dest m) destinationLoopStep)

private def advanceDepth : Code .standard 84 := ram[depth ← depth + one; liveRow ← liveRow + m]

private def swapBanks : Code .standard 84 := ram[
  tmp ← oldCache; oldCache ← newCache; newCache ← tmp;
  tmp ← oldMeta; oldMeta ← newMeta; newMeta ← tmp;
  tmp ← oldRates; oldRates ← newRates; newRates ← tmp;
  oldCount ← newCount; ⟪advanceDepth⟫ ]

private def activeLayer : Code .standard 84 :=
  .seq prepareExtensions (.seq sampleDestinations swapBanks)

private def stepCore : Code .standard 84 :=
  .branch (.lt total cap) activeLayer advanceDepth

private def startCore : Code .standard 84 := ram[depth ← zero; liveRow ← liveTable]

private def readCoreResult : Code .standard 84 := ram[
  if total < cap then [
    addr ← acceptState + acceptState; addr ← oldRates + addr;
    arg0 ← *addr; addr ← addr + one; arg1 ← *addr ]
  else [ arg0 ← zero; arg1 ← zero ] ]

private def executeCore : Code .standard 84 :=
  .seq (.seq initialiseBanks startCore) (.seq (.loop (.lt depth n) stepCore) readCoreResult)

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

private def selectEstimate : Code .standard 84 := ram[
  tmp ← #5; arg12 ← tmp * keyWidth;
  arg0 ← runs; arg1 ← keys; arg2 ← keys + runs; ⟪callMedian⟫ ]

private def repeatCores : Code .standard 84 :=
  .seq (.op (.copy run zero)) (.seq (.loop (.lt run runs) executeAndSave) selectEstimate)

private def prepareMachine : Code .standard 84 := ram[
  ⟪loadInput⟫; ⟪setParameters⟫; ⟪allocateCore⟫; ⟪prepareLiveTable⟫ ]

private def readLiveFlag : Code .standard 84 := ram[
  tmp ← n * m; addr ← liveTable + tmp; addr ← addr + acceptState; flag ← *addr ]

/-- Execute the cached binary #NFA sampler from its native word list and return a packed
estimate. Registers and working memory are reused between repetitions. -/
def countNFACode : Code .standard 84 :=
  .seq prepareMachine (.seq readLiveFlag
    (.branch (.eq flag zero) (.op (.copy arg10' zero)) repeatCores))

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
  unfold countNFACode readLiveFlag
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

private theorem finishDestination_law (s : Data 84) (w copies refEnd scratch states : ℕ)
    (hm : s.regs m = states)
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
      ((12 * states + 29) * scan + 33 * copies + 3) scan
      (finishedPrefix (states) (s.regs newCache) table copies)
      ((List.range copies).mapM fun r => (thinDistribution next prior (refs r) []).map fun kept =>
        kept.map fun ref => readCacheRow (states) (s.regs witnesses) ref s) := by
  subst states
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

private theorem InitialBanksPost.bank_record {s y : Data 84} {x : Instance} {copies : ℕ}
    (h : InitialBanksPost s y x.states copies x.start.val (fun j => decide (x.start.val = j)))
    (i : ℕ) (hi : i < x.states) (r : ℕ) (hr : r < copies) :
    y.mem (bankAddress (activeLayout s) copies i r) = (if i = x.start.val then r else 0) ∧
      bankLengthAt (activeLayout s) copies i r y = (if i = x.start.val then 1 else 0) := by
  have hh := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt hi)
  rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
  obtain ⟨a, b⟩ := h.metadata (i * copies + r) (by omega)
  rw [initialBankAddress x.start.val copies i r hr |>.1] at a
  rw [initialBankAddress x.start.val copies i r hr |>.2] at b
  simpa only [bankLengthAt, bankAddress, activeLayout, two_mul] using And.intro a b

private theorem InitialBanksPost.rate_cells {s y : Data 84} {x : Instance} {copies : ℕ}
    (h : InitialBanksPost s y x.states copies x.start.val (fun j => decide (x.start.val = j)))
    (i : ℕ) (hi : i < x.states) :
    y.mem ((activeLayout s).rates + 2 * i) = 1 ∧
      y.mem ((activeLayout s).rates + 2 * i + 1) = 1 := by
  change y.mem (s.regs oldRates + 2 * i) = 1 ∧ y.mem (s.regs oldRates + 2 * i + 1) = 1
  exact ⟨h.rates _ (by omega) (by omega), h.rates _ (by omega) (by omega)⟩

private theorem initialBanksPost_valid (s y : Data 84) (x : Instance) (copies : ℕ)
    (h : InitialBanksPost s y x.states copies x.start.val (fun j => decide (x.start.val = j))) :
    ValidCache y (activeLayout s) x.states copies x.states copies 1 := by
  let layout := activeLayout s
  have hEq (i : ℕ) (hi : i < x.states) : rateRead layout y i = Rate.one :=
    rateRead_eq Rate.one (h.rate_cells i hi).1 (h.rate_cells i hi).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    change y.mem (s.regs oldCache + i * x.states + j) ≤ 1
    rw [h.cache i hi j hj]
    cases decide (x.start.val = j) <;> decide
  · intro i hi r hr
    rw [(h.bank_record i hi r hr).1, (h.bank_record i hi r hr).2]
    split <;> omega
  · have he (i : ℕ) (hi : i ∈ Finset.range x.states) :
        (∑ r ∈ Finset.range copies, bankLengthAt layout copies i r y) =
          if i = x.start.val then copies else 0 := by
      rw [Finset.sum_congr rfl (fun r hr =>
        (h.bank_record i (Finset.mem_range.mp hi) r (Finset.mem_range.mp hr)).2)]
      split <;> simp
    rw [Finset.sum_congr rfl he]
    simp [x.start.isLt]
  · intro i hi
    rw [hEq i hi]
    exact h.rate_cells i hi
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

private theorem eval_mapM_eq {α β : Type} (xs : List α) (f : α → ProbComp β) :
    ProbComp.eval (xs.mapM f) = xs.mapM (ProbComp.eval ∘ f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure, ih, Function.comp_apply]
    rfl

private def stageReferences (prior : Rate) (copies : ℕ) (entries : ℕ → List (ℕ × ℚ)) :
    ProbComp (List (List ℕ)) :=
  (List.range copies).mapM (normalize prior.value ∘ entries)

private def finishReferences (prior next : Rate) (staged : List (List ℕ)) :
    ProbComp (List (List ℕ)) :=
  staged.mapM fun refs => normalize next.value (refs.map fun i => (i, prior.value))

private def stagedRate (params : SamplerParameters) (prior : Rate) (hbatch : 0 < params.batchSize)
    {α : Type} (staged : List (List α)) : Rate :=
  prior.update params.batchSize
    (upperCount (replicaBatchTotals params fun r => (staged[r]?.getD []).length)) hbatch

private theorem stagedRate_map {α β : Type} (params : SamplerParameters) (prior : Rate)
    (hbatch : 0 < params.batchSize) (staged : List (List α)) (f : α → β) :
    stagedRate params prior hbatch (staged.map (List.map f)) = stagedRate params prior hbatch
      staged := by
  have he (r : ℕ) : ((staged.map (List.map f))[r]?.getD []).length =
      (staged[r]?.getD []).length := by
    simp only [List.getElem?_map]
    cases staged[r]? <;> simp
  simp only [stagedRate, he]

private def referenceState (x : Instance) (params : SamplerParameters) (s : Data 84)
    (target : Fin x.states) (prior : Rate) (hbatch : 0 < params.batchSize) :
    ProbComp (StateSamples (Vector Bool x.states)) := do
  let copies := params.batchSize * params.batches
  let staged ← stageReferences prior copies (referenceEntries x target copies s)
  let next := stagedRate params prior hbatch staged
  let kept ← finishReferences prior next staged
  pure ⟨next, (kept.map (List.map (decodeWitness x s))).toArray⟩

private theorem cubic_batch_pos (x : Instance) (p : ℕ) :
    0 < (cubicParameters x p).batchSize :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))

private theorem cubic_batches_pos (x : Instance) (p : ℕ) :
    0 < (cubicParameters x p).batches := Nat.succ_pos _

private theorem cubic_cap_pos (x : Instance) (p : ℕ) :
    0 < (cubicParameters x p).sampleCap :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (cubic_batch_pos x p))
    (cubic_batches_pos x p)) (by omega)

private structure StateRatePost (s y : Data 84) (next : Rate) (batches : ℕ) : Prop where
  num_reg : y.regs nextNum = next.num
  den_reg : y.regs nextDen = next.den
  num_cell : y.mem (destinationRateAddress s) = next.num
  den_cell : y.mem (destinationRateAddress s + 1) = next.den
  frame : ∀ a, a ≠ destinationRateAddress s → a ≠ destinationRateAddress s + 1 →
    (a < s.regs totals ∨ s.regs totals + 2 * batches ≤ a) → y.mem a = s.mem a

private theorem updateStageNative_spec (x : Instance) (p t w depth : ℕ) (s : Data 84)
    (target : Fin x.states) (prior : Rate) (size : ℕ → ℕ)
    (hp : ParametersLoaded x p t s)
    (hwidth : countNFAWordWidth x p t ≤ w) (hBounded : s.Bounded w)
    (hg : WorkspaceBounds s x (cubicParameters x p))
    (hTarget : s.regs dest = target.val) (hDepth : depth < x.length)
    (hPrior : prior.num ≤ rateMultiplierBound x (cubicParameters x p) ^ depth ∧
      prior.den ≤ rateMultiplierBound x (cubicParameters x p) ^ depth)
    (hNum : s.regs priorNum = prior.num) (hDen : s.regs priorDen = prior.den)
    (hIn : ∀ r < (cubicParameters x p).batchSize * (cubicParameters x p).batches,
      s.mem (s.regs stageMeta + 2 * r + 1) = size r)
    (hTotal : replicaLengthSum size 0 ((cubicParameters x p).batchSize *
        (cubicParameters x p).batches) ≤ 2 * (cubicParameters x p).sampleCap) :
    let params := cubicParameters x p
    let next := prior.update params.batchSize (upperCount (replicaBatchTotals params size))
      (cubic_batch_pos x p)
    ∃ y, ExecWithin w updateDestinationRate s y (1530 * (params.batchSize * params.batches) *
      x.states) ∧
      StateRatePost s y next params.batches ∧
      next.num ≤ rateMultiplierBound x params ^ (depth + 1) ∧
      next.den ≤ rateMultiplierBound x params ^ (depth + 1) := by
  let params := cubicParameters x p
  let copies := params.batchSize * params.batches
  let rateFactor := rateMultiplierBound x params
  let cap := params.sampleCap
  let bits := Nat.clog 2 (2 * cap + 1)
  have hc : 0 < cap := cubic_cap_pos x p
  have hb : 0 < params.batchSize := cubic_batch_pos x p
  have hg' : 0 < params.batches := cubic_batches_pos x p
  have hC : Nat.le (2 * cap) rateFactor := by
    change 2 * cap ≤ rateMultiplierBound x params
    rw [expandedRateMultiplierBound x params hc]
    exact ((Nat.le_mul_of_pos_right _ x.start.isLt.pos).trans
      (Nat.le_mul_of_pos_right _ hb)).trans (Nat.le_succ _)
  have hB : params.batchSize ≤ rateFactor := by
    change params.batchSize ≤ rateMultiplierBound x params
    rw [expandedRateMultiplierBound x params hc]
    have hpos : 0 < 2 * cap * x.states := Nat.mul_pos (by omega) x.start.isLt.pos
    exact (Nat.le_mul_of_pos_left _ hpos).trans (Nat.le_succ _)
  have hPos : 1 ≤ rateFactor := hb.trans_le hB
  have hsum (i : ℕ) (hi : i < params.batches) (k : ℕ) (hk : k ≤ params.batchSize) :
      replicaLengthSum size (i * params.batchSize) k ≤ 2 * cap := by
    have hh := Nat.mul_le_mul_right params.batchSize (Nat.succ_le_of_lt hi)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul, Nat.mul_comm params.batches] at hh
    exact (replicaLengthSum_window_le size (show i * params.batchSize + k ≤ copies by
      change i * params.batchSize + k ≤ params.batchSize * params.batches
      omega)).trans hTotal
  let totalsList := replicaBatchTotals params size
  have hKeys (v : ℕ) (hv : v ∈ totalsList) : v ≤ 2 * cap := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact hsum i.val i.isLt params.batchSize le_rfl
  have hMiddle : upperCount totalsList ≤ 2 * cap := upperCount_le totalsList (2 * cap) hKeys
  let next := prior.update params.batchSize (upperCount totalsList) hb
  have hNext : next.num ≤ rateFactor ^ (depth + 1) ∧ next.den ≤ rateFactor ^ (depth + 1) :=
    Rate.update_components_le prior hb hB (hMiddle.trans hC) hPrior.1 hPrior.2
  have hPow : rateFactor ^ (depth + 1) ≤ rateFactor ^ x.length :=
    Nat.pow_le_pow_right hPos (Nat.succ_le_of_lt hDepth)
  have hSquare : Fits w ((rateFactor ^ x.length) ^ 2) := ratePower_mul_fits x p t w hwidth
  have hPowerFit : Fits w (rateFactor ^ (depth + 1)) :=
    hSquare.of_le (hPow.trans (by
      conv_lhs => rw [← pow_one (rateFactor ^ x.length)]
      exact Nat.pow_le_pow_right (Nat.pow_pos hPos) (by decide)))
  have hProdNum : Fits w (prior.num * params.batchSize) := hPowerFit.of_le (by
    rw [pow_succ]
    exact Nat.mul_le_mul hPrior.1 hB)
  have hProdDen : Fits w (prior.den * upperCount totalsList) := hPowerFit.of_le (by
    rw [pow_succ]
    exact Nat.mul_le_mul hPrior.2 (hMiddle.trans hC))
  have hCopy : s.regs stageMeta + 2 * copies + 1 ≤ s.regs falseLive := by
    have h₀ : s.regs stageMeta + 2 * copies ≤ s.regs totals := hg.stage_meta_before
    have h₁ : s.regs totals + 2 * params.batches ≤ s.regs falseLive := hg.totals_before
    omega
  have hBefore : s.regs witnesses ≤ s.regs falseLive := by
    have h₀ := hg.witness_before
    have h₁ := hg.stage_before
    have h₂ := hg.finish_before
    omega
  have hDAddr : destinationRateAddress s + 1 ≤ s.regs falseLive := by
    have hh := hg.rate_before
    have ha := le_max_right (s.regs oldRates) (s.regs newRates)
    simp only [destinationRateAddress, hTarget]
    have hi := target.isLt
    omega
  have hCount : Fits w (2 * cap) := (hBounded.1 finishSamples).of_le (by
    have h := hg.stage_before
    change s.regs stageSamples + 2 * cap ≤ s.regs finishSamples at h
    omega)
  obtain ⟨out, he, hnum, hden, hnumMem, hdenMem, hframe⟩ := updateDestinationRate_spec s params
    prior
    w (s.regs stageMeta) (s.regs totals) bits size hp.beta_eq hp.gamma_eq hb hg'
    rfl rfl hg.totals_scratch hp.countBits_eq hp.zero_eq hp.one_eq hNum hDen hIn
    ((hBounded.1 falseLive).of_le hCopy)
    ((hBounded.1 falseLive).of_le hg.totals_before) hg.stage_meta_before
    (fun i hi k hk => hCount.of_le (hsum i hi k hk))
    (fun v hv => (Nat.lt_succ_of_le (hKeys v hv)).trans_le (Nat.le_pow_clog Nat.one_lt_two _))
    (by simpa only [hp.countBits_eq] using hBounded.1 countBits)
    (by simpa only [hp.two_eq] using hBounded.1 two)
    hProdNum hProdDen ((hBounded.1 falseLive).of_le hDAddr)
  exact ⟨out, he.mono (cubicRateUpdateSteps_le x p), ⟨hnum, hden, hnumMem, hdenMem, hframe⟩, hNext⟩
private theorem stagedBankAt_holds (table r : ℕ) (s : Data 84) :
    Block.HoldsList (s.mem (table + (r + r))) (stagedBankAt table r s) s.mem := by
  intro i
  change s.mem (s.mem (table + (r + r)) + i.val) = (stagedBankAt table r s)[i.val]
  simp only [stagedBankAt, List.getElem_ofFn]

private theorem stagedBankAt_length (table r : ℕ) (s : Data 84) :
    (stagedBankAt table r s).length = s.mem (table + (r + r) + 1) := by
  simp only [stagedBankAt, List.length_ofFn]

private theorem thinDistribution_empty_eq (next prior : Rate) (refs : List ℕ) :
    thinDistribution next prior refs [] =
      ProbComp.eval (normalize next.value (refs.map fun i => (i, prior.value))) := by
  simp only [thinDistribution, normalize_commonPrior, ProbComp.eval_map, List.nil_append]
  exact PMF.map_id _

private theorem finishedNative_law (x : Instance) (p t w depth : ℕ) (s : Data 84)
    (target : Fin x.states) (prior next : Rate)
    (hp : ParametersLoaded x p t s)
    (hwidth : countNFAWordWidth x p t ≤ w) (hBounded : s.Bounded w)
    (hg : WorkspaceBounds s x (cubicParameters x p))
    (hCopies : s.regs replicas = (cubicParameters x p).batchSize * (cubicParameters x p).batches)
    (hTarget : s.regs dest = target.val) (hDepth : depth < x.length)
    (hPrior : prior.num ≤ rateMultiplierBound x (cubicParameters x p) ^ depth ∧
      prior.den ≤ rateMultiplierBound x (cubicParameters x p) ^ depth)
    (hNext : next.num ≤ rateMultiplierBound x (cubicParameters x p) ^ (depth + 1) ∧
      next.den ≤ rateMultiplierBound x (cubicParameters x p) ^ (depth + 1))
    (hpn : s.regs priorNum = prior.num) (hpd : s.regs priorDen = prior.den)
    (hnn : s.regs nextNum = next.num) (hnd : s.regs nextDen = next.den)
    (hMemNum : s.mem (destinationRateAddress s) = next.num)
    (hMemDen : s.mem (destinationRateAddress s + 1) = next.den)
    (hOld : s.regs oldCount < (cubicParameters x p).sampleCap)
    (hNew : s.regs newCount ≤ s.regs total) (hTotal : s.regs total < (cubicParameters x
      p).sampleCap)
    (hState : ∀ r < s.regs replicas,
      s.regs stageSamples ≤ s.mem (stageRecordAddress s r) ∧
      s.mem (stageRecordAddress s r) + s.mem (stageRecordAddress s r + 1) ≤ s.regs finishSamples)
    (hRef : ∀ r < s.regs replicas, ∀ ref ∈ stagedBankAt (s.regs stageMeta) r s,
      ref < 2 * s.regs oldCount)
    (hScan : replicaLengthSum (fun r => (stagedBankAt (s.regs stageMeta) r s).length) 0
      (s.regs replicas) ≤ 2 * s.regs oldCount) :
    let copies := s.regs replicas
    let scan := 2 * s.regs oldCount
    let table := s.regs newMeta + 2 * (target.val * copies)
    ExecRandLaw w finishDestination s (fun y => FinishPrefix (w := w) s y table scan scan copies)
      ((12 * x.states + 29) * scan + 33 * copies + 3) scan
      (fun y => readState x.states copies (destinationLayout s) y target.val)
      (ProbComp.eval ((fun kept : List (List ℕ) =>
        (⟨next, (kept.map (List.map (decodeWitness x s))).toArray⟩ :
          StateSamples (Vector Bool x.states))) <$>
        finishReferences prior next (stagedPrefix (s.regs stageMeta) copies s))) := by
  let params := cubicParameters x p
  let copies := s.regs replicas
  let cap := params.sampleCap
  change s.regs oldCount < cap at hOld
  change s.regs total < cap at hTotal
  let scan := 2 * s.regs oldCount
  let refs := fun r => stagedBankAt (s.regs stageMeta) r s
  let width := replicaLengthSum (fun r => (refs r).length) 0 copies
  let cache := s.regs newCache
  let table := s.regs newMeta + 2 * (target.val * copies)
  have hc : 0 < cap := cubic_cap_pos x p
  have hm := x.start.isLt.pos
  have hw : width ≤ scan := hScan
  have hNew' : s.regs newCount + width ≤ 3 * cap := by
    dsimp only [scan] at hw
    omega
  have hTotal' : s.regs total + width ≤ 3 * cap := by
    dsimp only [scan] at hw
    omega
  have hf : Fits w (3 * cap) := (hBounded.1 newMeta).of_le (by
    have hh := hg.cache_before
    change max (s.regs oldCache) cache + 3 * cap * x.states ≤
      min (s.regs oldMeta) (s.regs newMeta) at hh
    have hmin := min_le_right (s.regs oldMeta) (s.regs newMeta)
    have hmul := Nat.le_mul_of_pos_right (3 * cap) hm
    omega)
  have hBoundMeta : table + 2 * copies ≤ s.regs newRates := by
    have hh := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt target.isLt)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
    have h₀ : max (s.regs oldMeta) (s.regs newMeta) + 2 * (x.states * copies) ≤
        min (s.regs oldRates) (s.regs newRates) := by
      change max (s.regs oldMeta) (s.regs newMeta) + 2 * (x.states * s.regs replicas) ≤ _
      rw [hCopies]
      exact hg.meta_before
    have h₁ := le_max_right (s.regs oldMeta) (s.regs newMeta)
    have h₂ := min_le_right (s.regs oldRates) (s.regs newRates)
    dsimp only [table]
    omega
  have hRateBefore : s.regs newRates + 2 * x.states ≤ s.regs witnesses :=
    (Nat.add_le_add_right (le_max_right _ _) _).trans hg.rate_before
  have hStageFit : Fits w (s.regs stageMeta + 2 * copies) := (hBounded.1 totals).of_le (by
    change s.regs stageMeta + 2 * s.regs replicas ≤ _
    rw [hCopies]
    exact hg.stage_meta_before)
  have hRefBound : s.regs witnesses + scan * s.regs m ≤ s.regs stageSamples := by
    rw [hp.states_eq]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by dsimp only [scan]; omega :
      scan ≤ 2 * cap)) _).trans hg.witness_before
  have hScratch : s.regs finishSamples + scan ≤ s.regs stageMeta := by
    have h := hg.finish_before
    change s.regs finishSamples + 2 * cap ≤ s.regs stageMeta at h
    dsimp only [scan]
    omega
  have hOut : outputCacheEnd s width ≤ s.regs newMeta := by
    rw [outputCacheEnd, hp.states_eq]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hNew') _).trans
      ((Nat.add_le_add_right (le_max_right (s.regs oldCache) (s.regs newCache)) _).trans
        (hg.cache_before.trans (min_le_right ..)))
  have hWidthEach (r : ℕ) (hr : r < copies) : (refs r).length ≤ scan := by
    apply le_trans _ hw
    change (refs r).length ≤ replicaLengthSum (fun i => (refs i).length) 0 copies
    rw [replicaLengthSum_finset]
    exact Finset.single_le_sum (f := fun i => (refs i).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hr)
  have hSrc (r : ℕ) (hr : r < copies) :
      let input := s.mem (stageRecordAddress s r)
      s.mem (stageRecordAddress s r + 1) = (refs r).length ∧
        Block.HoldsList input (refs r) s.mem ∧
        s.regs stageSamples ≤ input ∧ input + (refs r).length ≤ s.regs finishSamples := by
    have hh := hState r hr
    refine ⟨(stagedBankAt_length ..).symm, stagedBankAt_holds (s.regs stageMeta) r s, hh.1, ?_⟩
    simpa only [refs, stagedBankAt_length, stageRecordAddress] using hh.2
  let f := rateMultiplierBound x params
  have hpos : 1 ≤ f := by unfold f rateMultiplierBound; omega
  have hpw := Nat.pow_le_pow_right hpos hDepth.le
  have hnw := Nat.pow_le_pow_right hpos (Nat.succ_le_of_lt hDepth)
  have hPower := ratePower_mul_fits x p t w hwidth
  have hProdNum : Fits w (next.num * prior.den) :=
    hPower.of_le (by rw [pow_two]; exact Nat.mul_le_mul (hNext.1.trans hnw) (hPrior.2.trans hpw))
  have hProdDen : Fits w (prior.num * next.den) :=
    hPower.of_le (by rw [pow_two]; exact Nat.mul_le_mul (hPrior.1.trans hpw) (hNext.2.trans hnw))
  have hMeta : s.regs newMeta + 2 * (s.regs dest * copies + copies) ≤ s.regs witnesses := by
    rw [hTarget]
    have h : s.regs newMeta + 2 * (target.val * copies + copies) = table + 2 * copies := by
      dsimp only [table]
      omega
    rw [h]
    exact hBoundMeta.trans (by omega)
  have hl := finishDestination_law s w copies scan scan x.states hp.states_eq prior next refs rfl
    hp.zero_eq hp.one_eq
    hpn hpd hnn hnd hSrc hRef hRefBound hWidthEach hStageFit hScratch hProdNum hProdDen
    hBounded hMeta (hf.of_le hNew') (hf.of_le hTotal') hOut
  have htable : s.regs newMeta + 2 * (s.regs dest * copies) = table := by rw [hTarget]
  simp only [htable] at hl
  let project : List (List (Fin x.states → Bool)) → StateSamples (Vector Bool x.states) :=
    fun banks => ⟨next, (banks.map (List.map Vector.ofFn)).toArray⟩
  have hl' := (hl.map project).congr_observation
    (fun y => readState x.states copies (destinationLayout s) y target.val) (by
      intro y hy
      have hRateFits : ∀ a,
          s.regs newRates ≤ a → a < s.regs newRates + 2 * x.states → y.mem a = s.mem a := by
        intro a ha hb
        have hcache : cache + y.regs newCount * s.regs m ≤ s.regs newMeta := by
          exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hy.stored_hi) _).trans hOut
        have htable' : s.regs newMeta ≤ table := Nat.le_add_right ..
        apply hy.frame a (Or.inr (by omega)) (Or.inl (by
          have h₀ := hg.witness_before
          have h₁ := hg.stage_before
          omega)) (Or.inr (by omega))
      have haddr : destinationRateAddress s = (destinationLayout s).rates + 2 * target.val := by
        simp only [destinationRateAddress, hTarget, destinationLayout, two_mul]
      have hRate : rateRead (destinationLayout s) y target.val = next := by
        apply rateRead_eq
        · rw [← haddr, hRateFits]
          · exact hMemNum
          all_goals
            unfold destinationRateAddress
            rw [hTarget]
            have := target.isLt
            omega
        · rw [← haddr, hRateFits]
          · exact hMemDen
          all_goals
            unfold destinationRateAddress
            rw [hTarget]
            have := target.isLt
            omega
      simp only [readState, hRate, project, finishedPrefix, List.map_map, Function.comp_def]
      congr 2
      apply List.map_congr_left
      intro r _
      have haddr' : bankAddress (destinationLayout s) copies target.val r = table + (r + r) := by
        simp only [bankAddress, destinationLayout, table, two_mul]
        omega
      rw [readBank, haddr']
      rfl)
  have he : ((List.range copies).mapM (fun r =>
      (thinDistribution next prior (refs r) []).map
        (fun kept => kept.map fun ref => readCacheRow x.states (s.regs witnesses) ref s))).map
      project =
      ProbComp.eval ((fun kept : List (List ℕ) =>
        (⟨next, (kept.map (List.map (decodeWitness x s))).toArray⟩ :
          StateSamples (Vector Bool x.states))) <$>
        finishReferences prior next (stagedPrefix (s.regs stageMeta) copies s)) := by
    rw [finishReferences, ProbComp.eval_map, eval_mapM_eq]
    simp only [stagedPrefix, List.mapM_map, Function.comp_def, thinDistribution_empty_eq]
    let sample (r : ℕ) :=
      ProbComp.eval (normalize next.value ((refs r).map fun i => (i, prior.value)))
    let toRows := List.map (fun ref => readCacheRow x.states (s.regs witnesses) ref s)
    have hmap := List.map_mapM (m := PMF) sample toRows (List.range copies)
    change PMF.map project ((List.range copies).mapM (fun r => (sample r).map toRows)) = _
    rw [← show ((List.range copies).mapM sample).map (List.map toRows) =
      (List.range copies).mapM (fun r => (sample r).map toRows) from hmap]
    rw [PMF.map_comp]
    congr 1
    funext banks
    simp only [project, Function.comp_def, List.map_map]
    congr 2
    exact List.map_congr_left fun bk _ => by
      simp only [toRows, List.map_map, Function.comp_def]
      rfl
  exact (hl'.congr_law he).mono (fun y hy => ⟨hy.registers, hy.stored_lo,
    hy.stored_hi.trans (Nat.add_le_add_left hw _), hy.total_eq, hy.count_eq, hy.bits, hy.frame,
    hy.bank_bounds, hy.bounded⟩) (by gcongr) hw

private theorem stageReferences_usesIDs (prior : Rate) (copies : ℕ) (entries : ℕ → List (ℕ × ℚ))
    (bound : ℕ) (staged : List (List ℕ))
    (hEntries : ∀ r < copies, ∀ entry ∈ entries r, entry.1 < bound)
    (h : staged ∈ (ProbComp.eval (stageReferences prior copies entries)).support) :
    ∀ bank ∈ staged, ∀ ref ∈ bank, ref < bound := by
  unfold stageReferences at h
  have hh := (ProbComp.mem_support_mapM_iff _ _ _).mp h
  intro bank hbank ref href
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbank
  have hir : i < copies := by
    have hh := hh.length_eq
    rw [List.length_range] at hh
    omega
  have hh' := hh.get (by simpa only [List.length_range] using hir) hi
  simp only [List.get_eq_getElem, List.getElem_range, Function.comp_apply] at hh'
  obtain ⟨entry, hEntry, hRef⟩ := List.mem_map.mp ((normalize_sublist _ _ hh').subset href)
  exact hRef ▸ hEntries i hir entry hEntry

private theorem finishReferences_usesIDs (prior next : Rate) (staged kept : List (List ℕ))
    (bound : ℕ) (hStaged : ∀ bank ∈ staged, ∀ ref ∈ bank, ref < bound)
    (h : kept ∈ (ProbComp.eval (finishReferences prior next staged)).support) :
    ∀ bank ∈ kept, ∀ ref ∈ bank, ref < bound := by
  unfold finishReferences at h
  have hh := (ProbComp.mem_support_mapM_iff _ _ _).mp h
  intro bank hbank ref href
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbank
  have his : i < staged.length := by have := hh.length_eq; omega
  have hh' := hh.get his hi
  simp only [List.get_eq_getElem] at hh'
  obtain ⟨entry, hEntry, hRef⟩ := List.mem_map.mp ((normalize_sublist _ _ hh').subset href)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hEntry
  exact hRef ▸ hStaged staged[i] (List.getElem_mem his) a ha

private theorem stagedBankAt_congr (table r : ℕ) (s y : Data 84)
    (hPtr : y.mem (table + (r + r)) = s.mem (table + (r + r)))
    (hLen : y.mem (table + (r + r) + 1) = s.mem (table + (r + r) + 1))
    (hRows : ∀ i < (stagedBankAt table r s).length,
      y.mem (s.mem (table + (r + r)) + i) = s.mem (s.mem (table + (r + r)) + i)) :
    stagedBankAt table r y = stagedBankAt table r s := by
  apply stagedBankAt_eq hPtr (hLen.trans (stagedBankAt_length ..).symm)
  intro i
  exact (hRows i.val i.isLt).trans ((stagedBankAt_holds table r s).get i.val i.isLt)

private theorem decodeWitness_congr (x : Instance) (s y : Data 84) (ref : ℕ)
    (hBase : y.regs witnesses = s.regs witnesses)
    (hRows : ∀ j : Fin x.states, y.mem (s.regs witnesses + ref * x.states + j.val) =
      s.mem (s.regs witnesses + ref * x.states + j.val)) :
    decodeWitness x y ref = decodeWitness x s ref := by
  apply congrArg Vector.ofFn
  funext j
  simp only [readCacheRow, hBase, hRows j]

private abbrev LayerFixed (i : Fin 84) : Prop :=
  20 ≤ i.val ∧ (i.val ≤ 50 ∨ i = depth ∨ i = dest ∨ i = liveRow ∨ 78 ≤ i.val)

private abbrev StageFixed (i : Fin 84) : Prop :=
  LayerFixed i ∨ i = newCount ∨ i = total ∨ i = priorNum ∨ i = priorDen

private theorem stageDestination_fixed :
    ∀ i : Fin 84, StageFixed i → stageDestination.Preserves i := by
  intro i hi
  have hh : 20 ≤ i.val ∧ ∃ q ∈ ([50, 51, 52, 53, 54, 61, 62, 76] : List ℕ),
      i.val = q ∨ i.val < 50 ∨ 78 ≤ i.val := by
    rcases hi with h | rfl | rfl | rfl | rfl
    · obtain ⟨hl, hh⟩ := h
      rcases hh with hh | rfl | rfl | rfl | hh
      · exact ⟨hl, 50, by decide, by omega⟩
      · exact ⟨by decide, 53, by decide, Or.inl rfl⟩
      · exact ⟨by decide, 54, by decide, Or.inl rfl⟩
      · exact ⟨by decide, 76, by decide, Or.inl rfl⟩
      · exact ⟨hl, 50, by decide, Or.inr (Or.inr hh)⟩
    all_goals
      first
      | exact ⟨by decide, 51, by decide, Or.inl rfl⟩
      | exact ⟨by decide, 52, by decide, Or.inl rfl⟩
      | exact ⟨by decide, 61, by decide, Or.inl rfl⟩
      | exact ⟨by decide, 62, by decide, Or.inl rfl⟩
  have ht : callThinTagged.Preserves i := by
    unfold callThinTagged
    apply Code.preserves_rename_of_forall_ne
    intro j he
    have hv := congrArg Fin.val he
    change j.val = i.val at hv
    have := j.isLt
    omega
  simp only [stageDestination, startStageDestination, stageReplicaPass, prepareStageBank,
    stageBank, stageSource, loadSourceBank, advanceSource, saveStageBank, Code.Preserves, Op.dest,
    Op.bin, ht, true_and, ne_eq, reduceCtorEq, not_false_eq_true]
  obtain ⟨hlo, q, hq, hv⟩ := hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  repeat' apply And.intro
  all_goals
    intro he
    have hn := congrArg Fin.val (Option.some.inj he)
    norm_num [reg, replica, stageCount, bankStart, source, addr, arg2, arg3, metaAddr, sample,
      sampleEnd, arg8, arg11, arg0, arg1, arg9, arg10, arg12, arg13, arg14, bankLength] at hn
    omega

private theorem updateDestinationRate_fixed :
    ∀ i : Fin 84, StageFixed i ∨ i = stageCount → updateDestinationRate.Preserves i := by
  decide +kernel

private theorem finishDestination_fixed :
    ∀ i : Fin 84, LayerFixed i ∨ i = stageCount → finishDestination.Preserves i := by
  decide +kernel

private theorem computePrior_fixed :
    ∀ i : Fin 84, LayerFixed i ∨ i = newCount ∨ i = total → computePrior.Preserves i := by
  intro i hi
  have hlo : 20 ≤ i.val := by
    rcases hi with h | rfl | rfl
    · exact h.1
    all_goals decide
  have ht : callMinimum.Preserves i := by
    unfold callMinimum
    apply Code.preserves_rename_of_forall_ne
    intro j he
    have hv := congrArg Fin.val he
    change j.val = i.val at hv
    have := j.isLt
    omega
  have hv : i.val ≠ 61 ∧ i.val ≠ 62 ∧ i.val ≠ 69 := by
    rcases hi with ⟨_, h | rfl | rfl | rfl | h⟩ | rfl | rfl <;> first | decide | omega
  simp only [computePrior, Code.Preserves, Op.dest, Op.bin, ht]
  repeat' apply And.intro
  all_goals
    first | trivial |
    intro he
    have hn := congrArg Fin.val (Option.some.inj he)
    norm_num [reg, arg7, arg8, arg9, arg10, arg11, tmp, priorNum, priorDen] at hn
    omega

private theorem ParametersLoaded.transfer {x : Instance} {p t : ℕ} {s y : Data 84}
    (h : ParametersLoaded x p t s)
    (hregs : ∀ i, LayerFixed i → y.regs i = s.regs i) :
    ParametersLoaded x p t y := by
  cases h
  constructor <;> rwa [hregs _ (by decide)]

private theorem WorkspaceBounds.transfer {x : Instance} {params : SamplerParameters} {s y : Data
  84}
    (h : WorkspaceBounds s x params)
    (hregs : ∀ i, LayerFixed i → y.regs i = s.regs i) : WorkspaceBounds y x params := by
  cases h
  have hc := hregs oldCache (by decide)
  have hc' := hregs newCache (by decide)
  have hm := hregs oldMeta (by decide)
  have hm' := hregs newMeta (by decide)
  have hr := hregs oldRates (by decide)
  have hr' := hregs newRates (by decide)
  have hw := hregs witnesses (by decide)
  have hs := hregs stageSamples (by decide)
  have hf := hregs finishSamples (by decide)
  have ht := hregs stageMeta (by decide)
  have hu := hregs totals (by decide)
  have hv := hregs totalsScratch (by decide)
  have hl := hregs falseLive (by decide)
  constructor <;> simp only [hc, hc', hm, hm', hr, hr', hw, hs, hf, ht, hu, hv, hl] <;> assumption

private theorem activeLayout_fixed {s y : Data 84}
    (h : ∀ i, LayerFixed i → y.regs i = s.regs i) : activeLayout y = activeLayout s := by
  simp only [activeLayout, h oldCache (by decide), h oldMeta (by decide), h oldRates (by decide)]

private theorem destinationLayout_fixed {s y : Data 84}
    (h : ∀ i, LayerFixed i → y.regs i = s.regs i) :
    destinationLayout y = destinationLayout s := by
  simp only [destinationLayout, h newCache (by decide), h newMeta (by decide), h newRates (by
    decide)]

private theorem destinationRateAddress_fixed {s y : Data 84}
    (h : ∀ i, LayerFixed i → y.regs i = s.regs i) :
    destinationRateAddress y = destinationRateAddress s := by
  simp only [destinationRateAddress, h newRates (by decide), h dest (by decide)]
private structure SampledDestination (s y : Data 84) (x : Instance) (target : Fin x.states)
    (copies bound : ℕ) : Prop where
  stored_lo : s.regs newCount ≤ y.regs newCount
  stored_hi : y.regs newCount ≤ s.regs newCount + 2 * s.regs oldCount
  total_eq : y.regs total = s.regs total + (y.regs newCount - s.regs newCount)
  count : ∑ r ∈ Finset.range copies, bankLengthAt (destinationLayout s) copies target.val r y =
    y.regs newCount - s.regs newCount
  words : ∀ i, s.regs newCount ≤ i → i < y.regs newCount → ∀ j < x.states,
    y.mem (s.regs newCache + i * x.states + j) ≤ 1
  bank_ends : ∀ r < copies,
    y.mem (bankAddress (destinationLayout s) copies target.val r) +
      bankLengthAt (destinationLayout s) copies target.val r y ≤ y.regs newCount
  rate_matches :
    let q := rateRead (destinationLayout s) y target.val
    y.mem (s.regs newRates + 2 * target.val) = q.num ∧
      y.mem (s.regs newRates + 2 * target.val + 1) = q.den
  rate_bound : let q := rateRead (destinationLayout s) y target.val; q.num ≤ bound ∧ q.den ≤ bound
  frame : ∀ a < s.regs stageSamples,
    (a < s.regs newCache + s.regs newCount * x.states ∨
      s.regs newCache + y.regs newCount * x.states ≤ a) →
    (a < s.regs newMeta + 2 * (target.val * copies) ∨
      s.regs newMeta + 2 * (target.val * copies) + 2 * copies ≤ a) →
    a ≠ s.regs newRates + 2 * target.val → a ≠ s.regs newRates + 2 * target.val + 1 →
    y.mem a = s.mem a

private def remainingDestinationSteps (states copies occupied : ℕ) : ℕ :=
  1530 * copies * states + ((12 * states + 29) * (2 * occupied) + 33 * copies + 3)

private theorem updateAndFinish_law (x : Instance) (p t w depth : ℕ) (s u : Data 84)
    (target : Fin x.states) (prior : Rate)
    (hp : ParametersLoaded x p t s)
    (hwidth : countNFAWordWidth x p t ≤ w) (hBounded : u.Bounded w)
    (hg : WorkspaceBounds s x (cubicParameters x p))
    (hCopies : s.regs replicas = (cubicParameters x p).batchSize * (cubicParameters x p).batches)
    (hTarget : s.regs dest = target.val) (hDepth : depth < x.length)
    (hOld : s.regs oldCount < (cubicParameters x p).sampleCap)
    (hNew : s.regs newCount ≤ s.regs total) (hTotal : s.regs total < (cubicParameters x
      p).sampleCap)
    (hPrior : prior.num ≤ rateMultiplierBound x (cubicParameters x p) ^ depth ∧
      prior.den ≤ rateMultiplierBound x (cubicParameters x p) ^ depth)
    (hNum : s.regs priorNum = prior.num) (hDen : s.regs priorDen = prior.den)
    (hReg : ∀ i, StageFixed i → u.regs i = s.regs i)
    (hStage : StagePrefix s (s.regs stageSamples) (s.regs stageMeta)
      (2 * s.regs oldCount) (s.regs replicas) u)
    (hRefs : ∀ bank ∈ stagedPrefix (s.regs stageMeta) (s.regs replicas) u,
      ∀ ref ∈ bank, ref < 2 * s.regs oldCount) :
    let copies := s.regs replicas
    let staged := stagedPrefix (s.regs stageMeta) copies u
    let next := stagedRate (cubicParameters x p) prior (cubic_batch_pos x p) staged
    ExecRandLaw w (.seq updateDestinationRate finishDestination) u
      (fun y => SampledDestination s y x target copies
        (rateMultiplierBound x (cubicParameters x p) ^ (depth + 1)))
      (remainingDestinationSteps x.states copies (s.regs oldCount)) (2 * s.regs oldCount)
      (fun y => readState x.states copies (destinationLayout s) y target.val)
      (ProbComp.eval ((fun kept : List (List ℕ) =>
        (⟨next, (kept.map (List.map (decodeWitness x s))).toArray⟩ :
          StateSamples (Vector Bool x.states))) <$> finishReferences prior next staged)) := by
  let params := cubicParameters x p
  let copies := s.regs replicas
  let stored := s.regs oldCount
  let scan := 2 * stored
  let table := s.regs stageMeta
  let slots := s.regs newMeta + 2 * (target.val * copies)
  let staged := stagedPrefix table copies u
  let size (r : ℕ) := (staged[r]?.getD []).length
  let next := stagedRate params prior (cubic_batch_pos x p) staged
  have hL (i : Fin 84) (hi : LayerFixed i) := hReg i (Or.inl hi)
  have hStageSep : s.regs stageSamples + scan ≤ table := by
    have hs := hg.stage_before
    have hf := hg.finish_before
    change s.regs stageSamples + 2 * params.sampleCap ≤ s.regs finishSamples at hs
    change s.regs finishSamples + 2 * params.sampleCap ≤ table at hf
    change stored < params.sampleCap at hOld
    dsimp only [scan]
    omega
  have hScanLe : scan ≤ 2 * params.sampleCap := by
    change stored < params.sampleCap at hOld
    dsimp only [scan]
    omega
  have hBefore : s.regs witnesses + scan * x.states ≤ s.regs stageSamples :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hScanLe) _).trans hg.witness_before
  have hLow (a : ℕ) (ha : a < s.regs stageSamples) : u.mem a = s.mem a :=
    hStage.frame a (Or.inl ha) (Or.inl (by omega))
  have hSizes (r : ℕ) (hr : r < copies) : (staged[r]?.getD []) = stagedBankAt table r u := by
    simp only [staged, stagedPrefix, List.getElem?_map, List.getElem?_range hr,
      Option.map_some, Option.getD_some]
  have hsize (r : ℕ) (hr : r < copies) : size r = u.mem (table + 2 * r + 1) := by
    simp only [size, hSizes r hr, stagedBankAt_length, two_mul]
  have hsum : replicaLengthSum size 0 copies ≤ scan := by
    have hh := hStage.count_eq
    rw [replicaLengthSum_finset] at hh ⊢
    rw [Finset.sum_congr rfl (fun r hr => congrArg List.length (hSizes r (Finset.mem_range.mp
      hr))),
      hh]
    have hhi := hStage.cursor_high
    omega
  have huCopies : u.regs replicas = copies := hL replicas (by decide)
  have huMeta : u.regs stageMeta = table := hL stageMeta (by decide)
  have huN : u.regs priorNum = prior.num := (hReg priorNum (by decide)).trans hNum
  have huD : u.regs priorDen = prior.den := (hReg priorDen (by decide)).trans hDen
  have hCopies' : copies = params.batchSize * params.batches := hCopies
  obtain ⟨v, hstep, hRate, hRateNum, hRateDen⟩ :=
    updateStageNative_spec x p t w depth u target prior size (hp.transfer hL) hwidth hBounded
      (hg.transfer hL) ((hL dest (by decide)).trans hTarget) hDepth hPrior huN huD
      (fun r hr => by rw [huMeta]; exact (hsize r (hCopies'.symm ▸ hr)).symm)
      (hCopies' ▸ hsum.trans hScanLe)
  change StateRatePost u v next params.batches at hRate
  change next.num ≤ _ at hRateNum
  change next.den ≤ _ at hRateDen
  have hvReg (i : Fin 84) (hi : StageFixed i) : v.regs i = s.regs i :=
    (hstep.regs_eq (updateDestinationRate_fixed i (Or.inl hi))).trans (hReg i hi)
  have hvL (i : Fin 84) (hi : LayerFixed i) := hvReg i (Or.inl hi)
  have hRateAddress : destinationRateAddress u = s.regs newRates + 2 * target.val := by
    rw [destinationRateAddress_fixed hL, destinationRateAddress, hTarget, two_mul]
  have hRateLt : s.regs newRates + 2 * target.val + 1 < s.regs witnesses := by
    have h := hg.rate_before
    have hm := le_max_right (s.regs oldRates) (s.regs newRates)
    have ht := target.isLt
    omega
  have hread (a : ℕ) (ha : s.regs witnesses ≤ a) (ha' : a < s.regs totals) : v.mem a = u.mem a :=
    by
    apply hRate.frame a
    · rw [hRateAddress]; omega
    · rw [hRateAddress]; omega
    · exact Or.inl (by rwa [hL totals (by decide)])
  have hMetaBound : table + 2 * copies ≤ s.regs totals := by
    change s.regs stageMeta + 2 * s.regs replicas ≤ _
    rw [hCopies]
    exact hg.stage_meta_before
  have hfinishBefore : s.regs finishSamples ≤ table := by have := hg.finish_before; omega
  have hstageBefore : s.regs stageSamples ≤ s.regs finishSamples := by
    have := hg.stage_before
    omega
  have hwitnessBefore : s.regs witnesses ≤ s.regs stageSamples := by omega
  have hSlots (r : ℕ) (hr : r < copies) :
      v.mem (table + (r + r)) = u.mem (table + (r + r)) ∧
        v.mem (table + (r + r) + 1) = u.mem (table + (r + r) + 1) := by
    exact ⟨hread _ (by omega) (by omega), hread _ (by omega) (by omega)⟩
  have hStageRefs (r : ℕ) (hr : r < copies) : stagedBankAt table r v = stagedBankAt table r u := by
    obtain ⟨ha, hb⟩ := hSlots r hr
    apply stagedBankAt_congr table r u v ha hb
    intro i hi
    have hh : s.regs stageSamples ≤ u.mem (table + (r + r)) ∧
        u.mem (table + (r + r)) + u.mem (table + (r + r) + 1) ≤ u.regs stageCount :=
      hStage.bank_bounds r hr
    have hc : u.regs stageCount ≤ s.regs stageSamples + scan := hStage.cursor_high
    rw [stagedBankAt_length] at hi
    apply hread
    · omega
    · omega
  have hvStaged : stagedPrefix (v.regs stageMeta) (v.regs replicas) v = staged := by
    rw [hvL replicas (by decide), hvL stageMeta (by decide)]
    exact List.map_congr_left (fun r hr => hStageRefs r (List.mem_range.mp hr))
  have hvSum : replicaLengthSum (fun r => (stagedBankAt (v.regs stageMeta) r v).length) 0
      (v.regs replicas) ≤ 2 * v.regs oldCount := by
    rw [hvL replicas (by decide), hvL stageMeta (by decide), hvL oldCount (by decide)]
    rw [replicaLengthSum_finset]
    have hs := hsum
    rw [replicaLengthSum_finset] at hs
    rw [Finset.sum_congr rfl (fun r hr => congrArg List.length (hStageRefs r (Finset.mem_range.mp
      hr))),
      Finset.sum_congr rfl (fun r hr =>
        (congrArg List.length (hSizes r (Finset.mem_range.mp hr))).symm)]
    exact hs
  have hvMeta (r : ℕ) (hr : r < v.regs replicas) :
      v.regs stageSamples ≤ v.mem (stageRecordAddress v r) ∧
        v.mem (stageRecordAddress v r) + v.mem (stageRecordAddress v r + 1) ≤ v.regs
          finishSamples := by
    have hr' : r < copies := by rwa [hvL replicas (by decide)] at hr
    have a := hSlots r hr'
    have hh := hStage.bank_bounds r hr'
    have hh' := hStage.cursor_high
    simp only [stageRecordAddress, hvL stageMeta (by decide), hvL stageSamples (by decide),
      hvL finishSamples (by decide), a.1, a.2, table]
    change s.regs stageSamples ≤ _ ∧ _ ≤ s.regs finishSamples
    have hcap : scan ≤ 2 * params.sampleCap := by dsimp only [scan, stored]; omega
    have hstage := hg.stage_before
    exact ⟨hh.1, hh.2.trans (hh'.trans (by omega))⟩
  have hvRef (r : ℕ) (hr : r < v.regs replicas) (ref : ℕ)
      (href : ref ∈ stagedBankAt (v.regs stageMeta) r v) : ref < 2 * v.regs oldCount := by
    rw [hvL stageMeta (by decide), hStageRefs r (by rwa [hvL replicas (by decide)] at hr)] at href
    rw [hvL oldCount (by decide)]
    exact hRefs _ (List.mem_map.mpr ⟨r, List.mem_range.mpr (by rwa [hvL replicas (by decide)] at
      hr),
      rfl⟩) ref href
  have hRateNum' : v.mem (destinationRateAddress v) = next.num := by
    rw [destinationRateAddress_fixed hvL, ← destinationRateAddress_fixed hL]
    exact hRate.num_cell
  have hRateDen' : v.mem (destinationRateAddress v + 1) = next.den := by
    rw [destinationRateAddress_fixed hvL, ← destinationRateAddress_fixed hL]
    exact hRate.den_cell
  have hl := finishedNative_law x p t w depth v target prior next (hp.transfer hvL) hwidth
    (hstep.bounded hBounded) (hg.transfer hvL) ((hvL replicas (by decide)).trans hCopies)
    ((hvL dest (by decide)).trans hTarget) hDepth hPrior ⟨hRateNum, hRateDen⟩
    ((hvReg priorNum (by decide)).trans hNum) ((hvReg priorDen (by decide)).trans hDen)
    hRate.num_reg hRate.den_reg hRateNum' hRateDen'
    (by rwa [hvL oldCount (by decide)]) (by rwa [hvReg newCount (by decide), hvReg total (by
      decide)])
    (by rwa [hvReg total (by decide)]) hvMeta hvRef hvSum
  have hdec (ref : ℕ) (href : ref < scan) : decodeWitness x v ref = decodeWitness x s ref := by
    apply decodeWitness_congr x s v ref (hvL witnesses (by decide))
    intro j
    have hh := Nat.mul_le_mul_right x.states (show ref + 1 ≤ scan by omega)
    rw [Nat.add_mul, one_mul] at hh
    have hj := j.isLt
    have ha : s.regs witnesses + ref * x.states + j.val < s.regs stageSamples := by omega
    exact (hread _ (by omega) (by omega)).trans (hLow _ ha)
  have hl' : ExecRandLaw w finishDestination v
      (fun y => FinishPrefix (w := w) v y slots scan scan copies)
      ((12 * x.states + 29) * scan + 33 * copies + 3) scan
      (fun y => readState x.states copies (destinationLayout s) y target.val)
      (ProbComp.eval ((fun kept : List (List ℕ) =>
        (⟨next, (kept.map (List.map (decodeWitness x v))).toArray⟩ :
          StateSamples (Vector Bool x.states))) <$> finishReferences prior next staged)) := by
    dsimp only at hl
    rw [hvStaged] at hl
    simpa only [hvL replicas (by decide), hvL oldCount (by decide), hvL newMeta (by decide),
      destinationLayout_fixed hvL] using hl
  have lawEq : (ProbComp.eval ((fun kept : List (List ℕ) =>
        (⟨next, (kept.map (List.map (decodeWitness x v))).toArray⟩ :
          StateSamples (Vector Bool x.states))) <$> finishReferences prior next staged)) =
      (ProbComp.eval ((fun kept : List (List ℕ) =>
        (⟨next, (kept.map (List.map (decodeWitness x s))).toArray⟩ :
          StateSamples (Vector Bool x.states))) <$> finishReferences prior next staged)) := by
    simp only [ProbComp.eval_map]
    apply Probability.PMF.map_congr_on_support
    intro kept hs
    have hi := finishReferences_usesIDs prior next staged kept scan hRefs hs
    congr 2
    exact List.map_congr_left (fun bk hb => List.map_congr_left (fun ref hr => hdec ref (hi bk hb
      ref hr)))
  have hstep' : ExecWithin w updateDestinationRate u v (1530 * copies * x.states) := by
    simpa only [hCopies'] using hstep
  dsimp only [remainingDestinationSteps]
  apply ExecRandLaw.seq_det hstep'
  refine (hl'.congr_law lawEq).mono ?_ le_rfl le_rfl
  intro y hy
  have vb := hvReg newCount (by decide)
  have vt := hvReg total (by decide)
  have vm := (hvL m (by decide)).trans hp.states_eq
  have vc := hvL newCache (by decide)
  have vf := hvL finishSamples (by decide)
  have hfinal (a : ℕ) (ha : a < s.regs stageSamples)
      (hc : a < s.regs newCache + s.regs newCount * x.states ∨
        s.regs newCache + y.regs newCount * x.states ≤ a)
      (hm : a < slots ∨ slots + 2 * copies ≤ a) : y.mem a = v.mem a :=
    hy.frame a (by simpa only [vc, vb, vm] using hc) (Or.inl (by rw [vf]; omega)) hm
  have hEnd : s.regs newCache + y.regs newCount * x.states ≤ s.regs newMeta := by
    have hh := hy.stored_hi
    rw [vb] at hh
    have hc : s.regs newCount + scan ≤ 3 * params.sampleCap := by
      change s.regs total < params.sampleCap at hTotal
      change stored < params.sampleCap at hOld
      dsimp only [scan, stored]
      omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hh.trans hc)) _).trans
      ((Nat.add_le_add_right (le_max_right _ _) _).trans (hg.cache_before.trans (min_le_right ..)))
  have hSlotsBefore : slots + 2 * copies ≤ s.regs newRates := by
    have hh := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt target.isLt)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
    have h := hg.meta_before
    have hm := le_max_right (s.regs oldMeta) (s.regs newMeta)
    have hr := min_le_right (s.regs oldRates) (s.regs newRates)
    have hh' : copies = params.batchSize * params.batches := hCopies
    unfold slots
    rw [← hh'] at h
    omega
  have hav (a : ℕ) (h₁ : s.regs newRates ≤ a) (h₂ : a < s.regs newRates + 2 * x.states) :
      y.mem a = v.mem a := by
    have hr := hg.rate_before
    have hr' := le_max_right (s.regs oldRates) (s.regs newRates)
    have hm : s.regs newMeta ≤ slots := Nat.le_add_right ..
    exact hfinal a (by omega) (Or.inr (by omega)) (Or.inr (by omega))
  have hcellNum : y.mem ((destinationLayout s).rates + 2 * target.val) = next.num := by
    change y.mem (s.regs newRates + 2 * target.val) = next.num
    rw [hav _ (by omega) (by have := target.isLt; omega), ← hRateAddress]
    exact hRate.num_cell
  have hcellDen : y.mem ((destinationLayout s).rates + 2 * target.val + 1) = next.den := by
    change y.mem (s.regs newRates + 2 * target.val + 1) = next.den
    rw [hav _ (by omega) (by have := target.isLt; omega), ← hRateAddress]
    exact hRate.den_cell
  have hrate := rateRead_eq next hcellNum hcellDen
  refine ⟨vb ▸ hy.stored_lo, by simpa only [vb] using hy.stored_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [vt, vb] using hy.total_eq
  · have hh := hy.count_eq
    rw [vc, vm, vb, finishedPrefix, List.map_map, ← replicaLengthSum_eq_sum,
      replicaLengthSum_finset] at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro r _
    simp only [Function.comp_def, finishedBankAt, List.length_ofFn, bankLengthAt,
      bankAddress, destinationLayout]
    have ha : slots + (r + r) = s.regs newMeta + 2 * (target.val * copies + r) := by
      dsimp only [slots]
      omega
    rw [ha]
  · simpa only [vc, vm, vb] using hy.bits
  · intro r hr
    have hh := (hy.bank_bounds r hr).2
    have ha : slots + (r + r) = bankAddress (destinationLayout s) copies target.val r := by
      simp only [slots, bankAddress, destinationLayout]
      omega
    simpa only [ha, bankLengthAt] using hh
  · rw [hrate]
    exact ⟨hcellNum, hcellDen⟩
  · rw [hrate]
    exact ⟨hRateNum, hRateDen⟩
  · intro a ha hc hm hr₀ hr₁
    rw [hfinal a ha hc hm]
    rw [hRate.frame a (by rwa [hRateAddress]) (by rwa [hRateAddress])]
    · exact hLow a ha
    · exact Or.inl (by rw [hL totals (by decide)]; omega)

private theorem mapM_agrees {α β : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (xs : List α) (f g : α → M β) (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (List.mem_cons_self ..), ih]
    exact fun b hb => h b (List.mem_cons_of_mem _ hb)

private theorem referenceState_eq (x : Instance) (params : SamplerParameters) (s : Data 84)
    (target : Fin x.states) (d stored bound : ℕ) (hbatch : 0 < params.batchSize)
    (hCache : ValidCache s (activeLayout s) x.states (params.batchSize * params.batches)
      x.states stored bound)
    (hRows : WitnessRows x s stored) :
    let rows := (readLayer x.states (params.batchSize * params.batches) x.states (activeLayout s)
      s).rows
    referenceState x params s target (cachedPredecessorRate x rows d target) hbatch =
      sampleCachedState x params rows d target := by
  let copies := params.batchSize * params.batches
  let rows := (readLayer x.states copies x.states (activeLayout s) s).rows
  let prior := cachedPredecessorRate x rows d target
  let decode := decodeWitness x s
  have hstage :
      (List.map (List.map decode) <$> stageReferences prior copies (referenceEntries x target
        copies s)) =
      (List.range copies).mapM (fun r => normalize prior.value (cachedStateCandidates x rows
        target r)) := by
    rw [stageReferences, List.map_mapM]
    apply mapM_agrees
    intro r hr
    rw [Function.comp_apply, normalize_map]
    exact congrArg (normalize prior.value)
      (referenceEntries_project x target s copies stored bound r hCache hRows (List.mem_range.mp
        hr))
  change referenceState x params s target prior hbatch = _
  rw [sampleCachedState_eq _ _ _ _ _ hbatch]
  change referenceState x params s target prior hbatch = (do
    let staged ← (List.range copies).mapM (fun r =>
      normalize prior.value (cachedStateCandidates x rows target r))
    let next := stagedRate params prior hbatch staged
    let vals ← staged.mapM fun refs => normalize next.value (refs.map fun i => (i, prior.value))
    pure ⟨next, vals.toArray⟩)
  rw [← hstage]
  unfold referenceState finishReferences
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  apply congrArg (fun k : List (List ℕ) → ProbComp (StateSamples (Vector Bool x.states)) =>
    (stageReferences prior copies (referenceEntries x target copies s)).bind k)
  funext staged
  rw [stagedRate_map]
  let next := stagedRate params prior hbatch staged
  have hthin (refs : List ℕ) :
      normalize next.value ((refs.map decode).map fun i => (i, prior.value)) =
        List.map decode <$> normalize next.value (refs.map fun i => (i, prior.value)) := by
    rw [normalize_map, List.map_map, List.map_map]
    rfl
  rw [List.mapM_map]
  change _ = (do
    let vals ← staged.mapM fun (refs : List ℕ) =>
      normalize next.value ((refs.map decode).map fun i => (i, prior.value))
    pure (⟨next, vals.toArray⟩ : StateSamples (Vector Bool x.states)))
  simp only [hthin]
  rw [← List.map_mapM (fun refs : List ℕ =>
    normalize next.value (refs.map fun i => (i, prior.value))) (List.map decode)]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  rfl

private theorem stageNative_law (x : Instance) (p t w depth : ℕ) (s : Data 84)
    (target : Fin x.states) (prior : Rate)
    (hp : ParametersLoaded x p t s)
    (hwidth : countNFAWordWidth x p t ≤ w)
    (hbound : s.Bounded w)
    (hg : WorkspaceBounds s x (cubicParameters x p))
    (hreplicas : s.regs replicas = (cubicParameters x p).batchSize * (cubicParameters x p).batches)
    (hTarget : s.regs dest = target.val)
    (hOld : s.regs oldCount < (cubicParameters x p).sampleCap)
    (hCache : ValidCache s (activeLayout s) x.states
      ((cubicParameters x p).batchSize * (cubicParameters x p).batches)
      x.states (s.regs oldCount) (rateMultiplierBound x (cubicParameters x p) ^ depth))
    (hRows : WitnessRows x s (s.regs oldCount))
    (hDepth : depth ≤ x.length)
    (hPrior : prior.num ≤ rateMultiplierBound x (cubicParameters x p) ^ depth ∧
      prior.den ≤ rateMultiplierBound x (cubicParameters x p) ^ depth)
    (hNum : s.regs priorNum = prior.num) (hDen : s.regs priorDen = prior.den) :
    let params := cubicParameters x p
    let copies := params.batchSize * params.batches
    let scan := 2 * s.regs oldCount
    ExecRandLaw w stageDestination s
      (StagePrefix s (s.regs stageSamples) (s.regs stageMeta) scan copies)
      ((28 * x.states + 13) * copies + 18 * scan + 4) scan
      (stagedPrefix (s.regs stageMeta) copies)
      (ProbComp.eval (stageReferences prior copies (referenceEntries x target copies s))) := by
  let params := cubicParameters x p
  let copies := params.batchSize * params.batches
  let stored := s.regs oldCount
  let scan := 2 * stored
  let plan := planSource x target copies s
  let rateBound := rateMultiplierBound x params
  have hw : Fits w ((rateBound ^ x.length) ^ 2) := ratePower_mul_fits x p t w hwidth
  have hpos : 1 ≤ rateBound := by unfold rateBound rateMultiplierBound; omega
  have hpw : rateBound ^ depth ≤ rateBound ^ x.length := Nat.pow_le_pow_right hpos hDepth
  have htotal : replicaLengthSum (fun r =>
      replicaLengthSum (fun i => (plan r i).flags.length) 0 x.states) 0 copies = scan :=
    planSource_scan_count x target copies stored _ s hCache
  have hOld' : stored < params.sampleCap := hOld
  have hb : s.regs stageSamples + scan ≤ s.regs stageMeta := by
    have hs := hg.stage_before
    have hf := hg.finish_before
    change s.regs stageSamples + 2 * params.sampleCap ≤ s.regs finishSamples at hs
    change s.regs finishSamples + 2 * params.sampleCap ≤ s.regs stageMeta at hf
    dsimp only [scan]
    omega
  have hMetaBefore : s.regs oldMeta + 2 * (x.states * copies) ≤ s.regs stageSamples := by
    have hm := hg.meta_before
    have hr := hg.rate_before
    have hw := hg.witness_before
    change max (s.regs oldMeta) (s.regs newMeta) + 2 * (x.states * copies) ≤
      min (s.regs oldRates) (s.regs newRates) at hm
    have hm₀ := le_max_left (s.regs oldMeta) (s.regs newMeta)
    have hm₁ := min_le_left (s.regs oldRates) (s.regs newRates)
    have hm₂ := le_max_left (s.regs oldRates) (s.regs newRates)
    omega
  have hRateBefore : s.regs oldRates + 2 * x.states ≤ s.regs stageSamples := by
    have hw := hg.witness_before
    have hh := hg.rate_before
    have ha := le_max_left (s.regs oldRates) (s.regs newRates)
    omega
  have hTagBefore : s.regs witnesses + (2 * stored + 1) * x.states ≤ s.regs stageSamples :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 2 * stored + 1 ≤ 2 *
      params.sampleCap)) _
      ).trans hg.witness_before
  have hfit : Fits w (s.regs stageMeta + 2 * copies) := (hbound.1 totals).of_le
    hg.stage_meta_before
  have hs := stageDestination_law s w x.states copies prior plan hp.states_eq hreplicas hp.zero_eq
    hp.one_eq hNum hDen (fun r hr i hi =>
      planSource_input x target copies stored (rateBound ^ depth) s hCache hRows hp.states_eq
        hreplicas hTarget hMetaBefore hRateBefore hTagBefore r hr i hi)
    (fun r hr i hi => by
      have hh : s.mem (bankAddress (activeLayout s) copies i r) +
          bankLengthAt (activeLayout s) copies i r s ≤ stored :=
        hCache.bank_ends i hi r hr
      have hn : (plan r i).count = (readBank x.states copies (activeLayout s) s i r).length := rfl
      rw [readBank_length] at hn
      have he := (plan r i).count_eq
      have he' : (plan r i).start = s.mem (bankAddress (activeLayout s) copies i r) := rfl
      apply hfit.of_le
      dsimp only [scan] at hb
      omega)
    (fun r _ i hi => by
      have h := (hCache.rate_bound i hi).2
      exact hw.of_le (by
        rw [pow_two]
        exact Nat.mul_le_mul (hPrior.1.trans hpw) (h.trans hpw)))
    (fun r _ i hi => by
      have h := (hCache.rate_bound i hi).1
      exact hw.of_le (by
        rw [pow_two]
        exact Nat.mul_le_mul (h.trans hpw) (hPrior.2.trans hpw)))
    (hp.states_eq ▸ hbound.1 m) (by
      change Fits w ((cubicParameters x p).batchSize * (cubicParameters x p).batches)
      exact hreplicas ▸ hbound.1 replicas)
    (htotal.symm ▸ hb) hfit
  have hd : (ProbComp.eval (stageReferences prior copies (referenceEntries x target copies s))) =
      (List.range copies).mapM (fun r => ProbComp.eval
        (normalize prior.value ((List.range x.states).flatMap (sourceEntries ∘ plan r)))) := by
    rw [stageReferences, eval_mapM_eq]
    rfl
  change ExecRandLaw w stageDestination s
    (StagePrefix s (s.regs stageSamples) (s.regs stageMeta) scan copies)
    ((28 * x.states + 13) * copies + 18 * scan + 4) scan
    (stagedPrefix (s.regs stageMeta) copies) _
  dsimp only at hs
  rw [htotal] at hs
  exact hs.congr_law hd.symm

private theorem priorNative_spec (x : Instance) (p t w depth : ℕ) (s : Data 84)
    (target : Fin x.states) (hp : ParametersLoaded x p t s)
    (hwidth : countNFAWordWidth x p t ≤ w) (hs : s.Bounded w)
    (hg : WorkspaceBounds s x (cubicParameters x p))
    (hTarget : s.regs dest = target.val) (hDepth : depth ≤ x.length)
    (hcols : TransitionColumns x s)
    (hLiveFits : Fits w (s.regs liveRow + x.states))
    (hLive : ∀ i : Fin x.states, s.mem (s.regs liveRow + i.val) =
      (x.reachableAtLength depth i).toNat)
    (hBank : ValidCache s (activeLayout s) x.states (s.regs replicas) x.states (s.regs oldCount)
      (rateMultiplierBound x (cubicParameters x p) ^ depth)) :
    let rows := (readLayer x.states (s.regs replicas) x.states (activeLayout s) s).rows
    let prior := cachedPredecessorRate x rows depth target
    ∃ y, ExecWithin w computePrior s y (22 * x.states + 14) ∧ y.mem = s.mem ∧
      y.regs priorNum = prior.num ∧ y.regs priorDen = prior.den ∧
      prior.num ≤ rateMultiplierBound x (cubicParameters x p) ^ depth ∧
      prior.den ≤ rateMultiplierBound x (cubicParameters x p) ^ depth := by
  let params := cubicParameters x p
  let bound := rateMultiplierBound x params
  let layout := activeLayout s
  let rates := rateRead layout s
  let rows := (readLayer x.states (s.regs replicas) x.states layout s).rows
  let prior := cachedPredecessorRate x rows depth target
  let live (i : ℕ) := if h : i < x.states then x.reachableAtLength depth ⟨i, h⟩ else false
  let viaFalse (i : ℕ) := if h : i < x.states then x.transition ⟨i, h⟩ false target else false
  let viaTrue (i : ℕ) := if h : i < x.states then x.transition ⟨i, h⟩ true target else false
  have he : minimumLiveRate x.states live viaFalse viaTrue rates = prior := by
    rw [minimumLiveRate_finRange, show prior = cachedPredecessorRate x rows depth target from rfl,
      cachedPredecessorRate_eq]
    apply congrArg (fun step => (List.finRange x.states).foldl step Rate.one)
    funext acc i
    simp only [live, viaFalse, viaTrue, dite_eq_left i.isLt, rows, readLayer_rows _ _ _ _ _ _
      i.isLt,
      Option.map_some, Option.getD_some, readState, rates]
  have hpos : 1 ≤ bound := by unfold bound rateMultiplierBound; omega
  have hpow : bound ^ depth ≤ bound ^ x.length := Nat.pow_le_pow_right hpos hDepth
  have hProd : Fits w (bound ^ depth * bound ^ depth) := by
    apply (ratePower_mul_fits x p t w hwidth).of_le
    rw [pow_two]
    exact Nat.mul_le_mul hpow hpow
  have hFalseFit : Fits w (s.regs falseColumns + s.regs dest * x.states + x.states) := by
    apply (input_stateCount_fits hwidth).of_le
    have hh := Nat.mul_le_mul_right x.states (Nat.succ_le_of_lt target.isLt)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
    rw [hp.false_eq, hTarget]
    rw [show 7 + 2 * x.states * x.states = 7 + 2 * (x.states * x.states) by ring]
    omega
  have hTrueFit : Fits w (s.regs trueColumns + s.regs dest * x.states + x.states) := by
    apply (input_stateCount_fits hwidth).of_le
    have hh := Nat.mul_le_mul_right x.states (Nat.succ_le_of_lt target.isLt)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
    rw [hp.true_eq, hTarget, Nat.mul_assoc]
    omega
  have hRateFit : Fits w (s.regs oldRates + 2 * x.states) := (hs.1 witnesses).of_le
    ((Nat.add_le_add_right (le_max_left _ _) _).trans hg.rate_before)
  have hl (i : ℕ) (hi : i < x.states) :
      s.mem (s.regs liveRow + i) = if live i then 1 else 0 := by
    rw [hLive ⟨i, hi⟩]
    simp only [live, dite_eq_left hi]
    cases x.reachableAtLength depth ⟨i, hi⟩ <;> decide
  have hf (i : ℕ) (hi : i < x.states) :
      s.mem (s.regs falseColumns + s.regs dest * x.states + i) =
        if viaFalse i then 1 else 0 := by
    rw [hTarget, Nat.mul_comm target.val, hcols.false_read target ⟨i, hi⟩]
    simp only [viaFalse, dite_eq_left hi]
    cases x.transition ⟨i, hi⟩ false target <;> decide
  have ht (i : ℕ) (hi : i < x.states) :
      s.mem (s.regs trueColumns + s.regs dest * x.states + i) =
        if viaTrue i then 1 else 0 := by
    rw [hTarget, Nat.mul_comm target.val, hcols.true_read target ⟨i, hi⟩]
    simp only [viaTrue, dite_eq_left hi]
    cases x.transition ⟨i, hi⟩ true target <;> decide
  have hOne := (hp.one_eq ▸ hs.1 one : Fits w 1)
  have hm := (hp.states_eq ▸ hs.1 m : Fits w x.states)
  have hfR : 1 ≤ bound ^ depth := Nat.pow_pos hpos
  obtain ⟨y, hy, hm, hn, hd⟩ := computePrior_spec s w x.states (bound ^ depth)
    live viaFalse viaTrue rates hp.states_eq hOne hm hLiveFits hFalseFit hTrueFit hRateFit hl hf ht
    (fun i hi => (hBank.rate_matches i hi).1) (fun i hi => (hBank.rate_matches i hi).2) hfR hProd
    hBank.rate_bound
  have hh := minimumLiveRate_components_le x.states live viaFalse viaTrue rates hfR
    hBank.rate_bound
  rw [he] at hn hd hh
  exact ⟨y, hy, hm, hn, hd, hh⟩

private theorem bankAddress_lt (layout : BankLayout) {state replica states copies : ℕ}
    (hi : state < states) (hr : replica < copies) :
    bankAddress layout copies state replica + 1 < layout.metadata + 2 * (states * copies) := by
  have hh := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt hi)
  rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
  unfold bankAddress
  omega

private theorem rateRead_congr (layout : BankLayout) (state : ℕ) (s y : Data 84)
    (hn : y.mem (layout.rates + 2 * state) = s.mem (layout.rates + 2 * state))
    (hd : y.mem (layout.rates + 2 * state + 1) = s.mem (layout.rates + 2 * state + 1)) :
    rateRead layout y state = rateRead layout s state := by
  simp only [rateRead, hn, hd]

private structure BankFrame (layout : BankLayout) (states copies processed stored : ℕ)
    (s y : Data 84) : Prop where
  cache : ∀ a, layout.cache ≤ a → a < layout.cache + stored * states → y.mem a = s.mem a
  metadata : ∀ a, layout.metadata ≤ a → a < layout.metadata + 2 * (processed * copies) →
    y.mem a = s.mem a
  rates : ∀ a, layout.rates ≤ a → a < layout.rates + 2 * processed → y.mem a = s.mem a

private theorem ValidCache.transport {s y : Data 84} {layout : BankLayout}
    {states copies processed stored bound : ℕ} (h : ValidCache s layout states copies processed
      stored bound)
    (hf : BankFrame layout states copies processed stored s y) :
    ValidCache y layout states copies processed stored bound := by
  have hmeta (i : ℕ) (hi : i < processed) (r : ℕ) (hr : r < copies) :
      y.mem (bankAddress layout copies i r) = s.mem (bankAddress layout copies i r) ∧
        bankLengthAt layout copies i r y = bankLengthAt layout copies i r s := by
    have hh := bankAddress_lt layout hi hr
    refine ⟨hf.metadata _ (Nat.le_add_right ..) (by omega), ?_⟩
    exact hf.metadata _ (by unfold bankAddress; omega) hh
  have hrates (i : ℕ) (hi : i < processed) :
      y.mem (layout.rates + 2 * i) = s.mem (layout.rates + 2 * i) ∧
        y.mem (layout.rates + 2 * i + 1) = s.mem (layout.rates + 2 * i + 1) := by
    exact ⟨hf.rates _ (by omega) (by omega), hf.rates _ (by omega) (by omega)⟩
  have hRate (i : ℕ) (hi : i < processed) : rateRead layout y i = rateRead layout s i :=
    rateRead_congr layout i s y (hrates i hi).1 (hrates i hi).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    have hh := Nat.mul_le_mul_right states (Nat.succ_le_of_lt hi)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
    rw [hf.cache _ (by omega) (by omega)]
    exact h.words i hi j hj
  · intro i hi r hr
    rw [(hmeta i hi r hr).1, (hmeta i hi r hr).2]
    exact h.bank_ends i hi r hr
  · rw [← h.stored_eq]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro r hr
    exact (hmeta i (Finset.mem_range.mp hi) r (Finset.mem_range.mp hr)).2
  · intro i hi
    rw [hRate i hi, (hrates i hi).1, (hrates i hi).2]
    exact h.rate_matches i hi
  · intro i hi
    rw [hRate i hi]
    exact h.rate_bound i hi

private theorem readState_transport {s y : Data 84} {layout : BankLayout}
    {states copies processed stored bound : ℕ}
    (h : ValidCache s layout states copies processed stored bound)
    (hf : BankFrame layout states copies processed stored s y) (i : ℕ) (hi : i < processed) :
    readState states copies layout y i = readState states copies layout s i := by
  have hRate : rateRead layout y i = rateRead layout s i :=
    rateRead_congr layout i s y (hf.rates _ (by omega) (by omega)) (hf.rates _ (by omega) (by
      omega))
  simp only [readState, hRate]
  congr 2
  apply List.map_congr_left
  intro r hr
  have hr' := List.mem_range.mp hr
  let addr := bankAddress layout copies i r
  have haddr : addr + 1 < layout.metadata + 2 * (processed * copies) := bankAddress_lt layout hi
    hr'
  have ha : layout.metadata ≤ addr := Nat.le_add_right ..
  have hp := hf.metadata addr ha (by omega)
  have hlen := hf.metadata (addr + 1) (by omega) haddr
  have hEnd : s.mem addr + s.mem (addr + 1) ≤ stored := h.bank_ends i hi r hr'
  unfold readBank
  apply congrArg (List.map Vector.ofFn)
  change finishedBankAt states layout.cache addr y = finishedBankAt states layout.cache addr s
  apply List.ext_getElem
  · simp only [finishedBankAt, List.length_ofFn, hlen]
  · intro j hj _
    have hj' : j < s.mem (addr + 1) := by
      simpa only [finishedBankAt, List.length_ofFn, hlen] using hj
    simp only [finishedBankAt, List.getElem_ofFn, hp]
    funext a
    have hh := Nat.mul_le_mul_right states (show s.mem addr + j + 1 ≤ stored by omega)
    rw [Nat.add_mul, one_mul] at hh
    have hi := a.isLt
    have hmem := hf.cache (layout.cache + (s.mem addr + j) * states + a.val) (by omega) (by omega)
    simp only [readCacheRow, hmem]

private theorem readLayer_rows_transport {s y : Data 84} {layout : BankLayout}
    {states copies processed stored bound : ℕ}
    (h : ValidCache s layout states copies processed stored bound)
    (hf : BankFrame layout states copies processed stored s y) :
    (readLayer states copies processed layout y).rows =
      (readLayer states copies processed layout s).rows := by
  simp only [readLayer]
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i hi
  exact readState_transport h hf i (List.mem_range.mp hi)

private theorem readLayer_push (states copies processed : ℕ) (layout : BankLayout) (y : Data 84) :
    (readLayer states copies (processed + 1) layout y).rows =
      (readLayer states copies processed layout y).rows.push
        (readState states copies layout y processed) := by
  change (((List.range (processed + 1)).map (readState states copies layout y)).toArray) =
    (((List.range processed).map (readState states copies layout y)).toArray).push
      (readState states copies layout y processed)
  simp [List.range_succ]

private theorem SampledDestination.previousFrame {s y : Data 84} {x : Instance} {target : Fin
  x.states}
    {copies bound : ℕ} (h : SampledDestination s y x target copies bound)
    (hCache : s.regs newCache + s.regs newCount * x.states ≤ s.regs newMeta)
    (hMeta : s.regs newMeta + 2 * (x.states * copies) ≤ s.regs newRates)
    (hRate : s.regs newRates + 2 * x.states ≤ s.regs stageSamples)
    (hUpper : s.regs newCache + y.regs newCount * x.states ≤ s.regs newMeta) :
    BankFrame (destinationLayout s) x.states copies target.val (s.regs newCount) s y := by
  let start := s.regs newCache + s.regs newCount * x.states
  let table := s.regs newMeta + 2 * (target.val * copies)
  let rate := s.regs newRates + 2 * target.val
  have h₀ : start ≤ table := hCache.trans (Nat.le_add_right ..)
  have h₁ : table ≤ s.regs newRates := by
    change s.regs newMeta + 2 * (target.val * copies) ≤ s.regs newRates
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ target.isLt.le)) _).trans hMeta
  have h₂ : s.regs newRates ≤ rate := Nat.le_add_right ..
  have h₃ : rate ≤ s.regs stageSamples := by
    change s.regs newRates + 2 * target.val ≤ s.regs stageSamples
    omega
  have hAfterMeta : table + 2 * copies ≤ s.regs newRates := by
    have hh := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt target.isLt)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
    dsimp only [table]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro a _ ha
    change a < start at ha
    exact h.frame a (by omega) (Or.inl ha) (Or.inl (by omega)) (by omega) (by omega)
  · intro a hLow ha
    change a < table at ha
    change s.regs newMeta ≤ a at hLow
    exact h.frame a (by omega) (Or.inr (by omega)) (Or.inl ha) (by omega) (by omega)
  · intro a hLow ha
    change a < rate at ha
    change s.regs newRates ≤ a at hLow
    exact h.frame a (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega)

private theorem SampledDestination.push_valid {s y : Data 84} {x : Instance} {target : Fin
  x.states}
    {copies bound : ℕ} (h : SampledDestination s y x target copies bound)
    (hBefore : ValidCache s (destinationLayout s) x.states copies target.val (s.regs newCount)
      bound)
    (hframe : BankFrame (destinationLayout s) x.states copies target.val (s.regs newCount) s y) :
    ValidCache y (destinationLayout s) x.states copies (target.val + 1) (y.regs newCount) bound
      := by
  have hp := hBefore.transport hframe
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    by_cases hlt : i < s.regs newCount
    · exact hp.words i hlt j hj
    · exact h.words i (Nat.le_of_not_gt hlt) hi j hj
  · intro i hi r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | rfl
    · exact (hp.bank_ends i hl r hr).trans h.stored_lo
    · exact h.bank_ends r hr
  · rw [Finset.sum_range_succ, hp.stored_eq, h.count]
    exact Nat.add_sub_of_le h.stored_lo
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | rfl
    · exact hp.rate_matches i hl
    · exact h.rate_matches
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | rfl
    · exact hp.rate_bound i hl
    · exact h.rate_bound

private def stagingSteps (states copies occupied : ℕ) : ℕ :=
  (28 * states + 13) * copies + 18 * (2 * occupied) + 4

private theorem stageAndFinish_law (x : Instance) (p t w depth : ℕ) (s : Data 84)
    (target : Fin x.states) (prior : Rate)
    (hp : ParametersLoaded x p t s)
    (hwidth : countNFAWordWidth x p t ≤ w) (hBounded : s.Bounded w)
    (hg : WorkspaceBounds s x (cubicParameters x p))
    (hCopies : s.regs replicas = (cubicParameters x p).batchSize * (cubicParameters x p).batches)
    (hTarget : s.regs dest = target.val) (hDepth : depth < x.length)
    (hOld : s.regs oldCount < (cubicParameters x p).sampleCap)
    (hNew : s.regs newCount ≤ s.regs total) (hTotal : s.regs total < (cubicParameters x
      p).sampleCap)
    (hCache : ValidCache s (activeLayout s) x.states
      ((cubicParameters x p).batchSize * (cubicParameters x p).batches)
      x.states (s.regs oldCount) (rateMultiplierBound x (cubicParameters x p) ^ depth))
    (hRows : WitnessRows x s (s.regs oldCount))
    (hPrior : prior.num ≤ rateMultiplierBound x (cubicParameters x p) ^ depth ∧
      prior.den ≤ rateMultiplierBound x (cubicParameters x p) ^ depth)
    (hNum : s.regs priorNum = prior.num) (hDen : s.regs priorDen = prior.den) :
    let params := cubicParameters x p
    let copies := s.regs replicas
    let used := s.regs oldCount
    ExecRandLaw w stageAndFinish s
      (fun y => SampledDestination s y x target copies (rateMultiplierBound x params ^ (depth +
        1)))
      (stagingSteps x.states copies used + remainingDestinationSteps x.states copies used)
      (4 * used)
      (fun y => readState x.states copies (destinationLayout s) y target.val)
      (ProbComp.eval (referenceState x params s target prior (cubic_batch_pos x p))) := by
  let params := cubicParameters x p
  let copies := s.regs replicas
  let used := s.regs oldCount
  let draw := stageReferences prior copies (referenceEntries x target copies s)
  let κ (staged : List (List ℕ)) :=
    let next := stagedRate params prior (cubic_batch_pos x p) staged
    ProbComp.eval ((fun kept : List (List ℕ) =>
      (⟨next, (kept.map (List.map (decodeWitness x s))).toArray⟩ :
        StateSamples (Vector Bool x.states))) <$> finishReferences prior next staged)
  have he := stageNative_law x p t w depth s target prior hp hwidth hBounded hg hCopies hTarget
    hOld hCache hRows hDepth.le hPrior hNum hDen
  have he' : ExecRandLaw w stageDestination s
      (StagePrefix s (s.regs stageSamples) (s.regs stageMeta) (2 * used) copies)
      (stagingSteps x.states copies used) (2 * used) (stagedPrefix (s.regs stageMeta) copies)
      (ProbComp.eval draw) := by
    simpa only [draw, stagingSteps, copies, used, hCopies] using he
  have hs := ExecRandLaw.seq (κ := κ) (R₂ := 2 * used)
    (he'.withRegisterFrame.withBounded hBounded).withSupport (fun u ⟨⟨⟨hu, hr⟩, hb⟩, hsup⟩ => by
      have hEntries (r : ℕ) (hr : r < copies) :
          ∀ entry ∈ referenceEntries x target copies s r, entry.1 < 2 * used :=
        (referenceEntries_limits x target s copies used
          (rateMultiplierBound x params ^ depth) r
          (by simpa only [copies, used, hCopies] using hCache) hr).2
      have hh := stageReferences_usesIDs prior copies (referenceEntries x target copies s)
        (2 * used) (stagedPrefix (s.regs stageMeta) copies u) hEntries hsup
      exact updateAndFinish_law x p t w depth s u target prior hp hwidth hb hg hCopies hTarget
        hDepth hOld hNew hTotal hPrior hNum hDen
        (fun i hi => hr i (stageDestination_fixed i hi)) hu hh)
  have hlaw : (ProbComp.eval draw).bind κ =
      ProbComp.eval (referenceState x params s target prior (cubic_batch_pos x p)) := by
    simp only [referenceState, ProbComp.eval_bind, κ, draw, copies, hCopies, bind_pure_comp]
    rfl
  exact (hs.congr_law hlaw).mono (fun _ h => h) le_rfl (by omega)

private theorem SampledDestination.transport_input {x : Instance} {target : Fin x.states}
    {s u y : Data 84} {copies bound : ℕ}
    (h : SampledDestination u y x target copies bound) (hmem : u.mem = s.mem)
    (hr : ∀ i, LayerFixed i ∨ i = newCount ∨ i = total → u.regs i = s.regs i) :
    SampledDestination s y x target copies bound := by
  have hL (i : Fin 84) (hi : LayerFixed i) := hr i (Or.inl hi)
  have hnc := hr newCount (by decide)
  have ho := hL oldCount (by decide)
  have ht := hr total (by decide)
  have hc := hL newCache (by decide)
  have hm := hL newMeta (by decide)
  have hd := hL newRates (by decide)
  have hl := hL stageSamples (by decide)
  have hLayout := destinationLayout_fixed hL
  exact ⟨by simpa only [hnc] using h.stored_lo,
    by simpa only [hnc, ho] using h.stored_hi,
    by simpa only [hnc, ht] using h.total_eq,
    by simpa only [hnc, hLayout] using h.count,
    by simpa only [hnc, hc] using h.words,
    by simpa only [hLayout] using h.bank_ends,
    by simpa only [hLayout, hd] using h.rate_matches,
    by simpa only [hLayout] using h.rate_bound,
    by simpa only [hmem, hl, hc, hnc, hm, hd] using h.frame⟩

private def destinationSteps (states copies occupied : ℕ) : ℕ :=
  (22 * states + 14) + (stagingSteps states copies occupied +
    remainingDestinationSteps states copies occupied)

private theorem sampleOneDestination_law (x : Instance) (p t w depth : ℕ) (s : Data 84)
    (target : Fin x.states) (hp : ParametersLoaded x p t s)
    (hwidth : countNFAWordWidth x p t ≤ w) (hs : s.Bounded w)
    (hg : WorkspaceBounds s x (cubicParameters x p))
    (hCopies : s.regs replicas = (cubicParameters x p).batchSize * (cubicParameters x p).batches)
    (hTarget : s.regs dest = target.val) (hDepth : depth < x.length)
    (hcols : TransitionColumns x s)
    (hLiveFits : Fits w (s.regs liveRow + x.states))
    (hLive : ∀ i : Fin x.states, s.mem (s.regs liveRow + i.val) =
      (x.reachableAtLength depth i).toNat)
    (hOld : s.regs oldCount < (cubicParameters x p).sampleCap)
    (hNew : s.regs newCount ≤ s.regs total) (hTotal : s.regs total < (cubicParameters x
      p).sampleCap)
    (hBank : ValidCache s (activeLayout s) x.states (s.regs replicas) x.states (s.regs oldCount)
      (rateMultiplierBound x (cubicParameters x p) ^ depth))
    (hRows : WitnessRows x s (s.regs oldCount)) :
    let params := cubicParameters x p
    let copies := s.regs replicas
    let used := s.regs oldCount
    ExecRandLaw w sampleOneDestination s
      (fun y => SampledDestination s y x target copies (rateMultiplierBound x params ^ (depth +
        1)))
      (destinationSteps x.states copies used) (4 * used)
      (fun y => readState x.states copies (destinationLayout s) y target.val)
      (ProbComp.eval (sampleCachedState x params
        (readLayer x.states copies x.states (activeLayout s) s).rows depth target)) := by
  let params := cubicParameters x p
  let copies := s.regs replicas
  let used := s.regs oldCount
  let rows := (readLayer x.states copies x.states (activeLayout s) s).rows
  let prior := cachedPredecessorRate x rows depth target
  obtain ⟨u, hcode, hmem, hNum, hDen, hbound⟩ := priorNative_spec x p t w depth s target hp
    hwidth hs
    hg hTarget hDepth.le hcols hLiveFits hLive hBank
  have hRegs (i : Fin 84) (hi : LayerFixed i ∨ i = newCount ∨ i = total) :
      u.regs i = s.regs i := hcode.regs_eq (computePrior_fixed i hi)
  have hL (i : Fin 84) (hi : LayerFixed i) := hRegs i (Or.inl hi)
  have hrel : BankFrame (activeLayout s) x.states copies x.states used s u :=
    ⟨fun a _ _ => congrFun hmem a, fun a _ _ => congrFun hmem a, fun a _ _ => congrFun hmem a⟩
  have hBank' := hBank.transport hrel
  have hRows' : WitnessRows x u (u.regs oldCount) := by
    intro i hi b j
    have he : readCacheRow x.states (u.regs oldCache) i u =
        readCacheRow x.states (s.regs oldCache) i s := by
      funext a
      simp only [readCacheRow, hL oldCache (by decide), hmem]
    rw [hL witnesses (by decide), hmem, he]
    exact hRows i (by rwa [hL oldCount (by decide)] at hi) b j
  have hCore := stageAndFinish_law x p t w depth u target prior (hp.transfer hL) hwidth
    (hcode.bounded hs) (hg.transfer hL) ((hL replicas (by decide)).trans hCopies)
    ((hL dest (by decide)).trans hTarget) hDepth (by rwa [hL oldCount (by decide)])
    (by rwa [hRegs newCount (by decide), hRegs total (by decide)])
    (by rwa [hRegs total (by decide)]) (by
      simpa only [activeLayout_fixed hL, hL oldCount (by decide), copies, used, hCopies] using
        hBank')
    hRows' hbound hNum hDen
  have hLaw : referenceState x params u target prior (cubic_batch_pos x p) =
      sampleCachedState x params rows depth target := by
    have hh := referenceState_eq x params u target depth (u.regs oldCount)
      (rateMultiplierBound x params ^ depth) (cubic_batch_pos x p)
      (by simpa only [activeLayout_fixed hL, hL oldCount (by decide), copies, used, hCopies]
        using hBank') hRows'
    dsimp only at hh
    rwa [← hCopies, activeLayout_fixed hL, readLayer_rows_transport hBank hrel] at hh
  have hLaw' := hCore.congr_law (congrArg ProbComp.eval hLaw)
  have hpost := hLaw'.mono (fun _ h => h.transport_input hmem hRegs) le_rfl le_rfl
  change ExecRandLaw w (.seq computePrior stageAndFinish) s _ _ _ _ _
  simpa only [hL oldCount (by decide), hL replicas (by decide), destinationLayout_fixed hL,
    destinationSteps] using ExecRandLaw.seq_det hcode hpost

private theorem WorkspaceBounds.oldCache_before_meta {s : Data 84} {x : Instance}
    {params : SamplerParameters} (h : WorkspaceBounds s x params) :
    s.regs oldCache + 3 * params.sampleCap * x.states ≤ s.regs oldMeta :=
  (Nat.add_le_add_right (le_max_left ..) _).trans (h.cache_before.trans (min_le_left ..))

private theorem WorkspaceBounds.newCache_before_meta {s : Data 84} {x : Instance}
    {params : SamplerParameters} (h : WorkspaceBounds s x params) :
    s.regs newCache + 3 * params.sampleCap * x.states ≤ s.regs newMeta :=
  (Nat.add_le_add_right (le_max_right ..) _).trans (h.cache_before.trans (min_le_right ..))

private theorem WorkspaceBounds.oldMeta_before_rate {s : Data 84} {x : Instance}
    {params : SamplerParameters} (h : WorkspaceBounds s x params) :
    s.regs oldMeta + 2 * (x.states * (params.batchSize * params.batches)) ≤ s.regs oldRates :=
  (Nat.add_le_add_right (le_max_left ..) _).trans (h.meta_before.trans (min_le_left ..))

private theorem WorkspaceBounds.newMeta_before_rate {s : Data 84} {x : Instance}
    {params : SamplerParameters} (h : WorkspaceBounds s x params) :
    s.regs newMeta + 2 * (x.states * (params.batchSize * params.batches)) ≤ s.regs newRates :=
  (Nat.add_le_add_right (le_max_right ..) _).trans (h.meta_before.trans (min_le_right ..))

private theorem SampledDestination.protectActive {s y : Data 84} {x : Instance}
    {target : Fin x.states} {params : SamplerParameters} {copies bound : ℕ}
    (h : SampledDestination s y x target copies bound) (hSpace : WorkspaceBounds s x params)
    (hOld : s.regs oldCount ≤ params.sampleCap) (hNew : y.regs newCount ≤ 3 * params.sampleCap)
    (hCopies : copies = params.batchSize * params.batches) :
    BankFrame (activeLayout s) x.states copies x.states (s.regs oldCount) s y := by
  let cap := params.sampleCap
  let buf := 3 * cap * x.states
  let region := 2 * (x.states * copies)
  let newTable := s.regs newMeta + 2 * (target.val * copies)
  let newRate := s.regs newRates + 2 * target.val
  have hC : max (s.regs oldCache) (s.regs newCache) + buf ≤
      min (s.regs oldMeta) (s.regs newMeta) :=
    hSpace.cache_before
  have hM : max (s.regs oldMeta) (s.regs newMeta) + region ≤
      min (s.regs oldRates) (s.regs newRates) := by
    simpa only [region, hCopies] using hSpace.meta_before
  have hR : max (s.regs oldRates) (s.regs newRates) + 2 * x.states ≤ s.regs witnesses :=
    hSpace.rate_before
  have hW : s.regs witnesses ≤ s.regs stageSamples := by
    have := hSpace.witness_before
    omega
  have hC₀ := le_max_left (s.regs oldCache) (s.regs newCache)
  have hC₁ := le_max_right (s.regs oldCache) (s.regs newCache)
  have hM₀ := le_max_left (s.regs oldMeta) (s.regs newMeta)
  have hM₁ := le_max_right (s.regs oldMeta) (s.regs newMeta)
  have hR₀ := le_max_left (s.regs oldRates) (s.regs newRates)
  have hR₁ := le_max_right (s.regs oldRates) (s.regs newRates)
  have c₀ := min_le_left (s.regs oldMeta) (s.regs newMeta)
  have c₁ := min_le_right (s.regs oldMeta) (s.regs newMeta)
  have m₀ := min_le_left (s.regs oldRates) (s.regs newRates)
  have m₁ := min_le_right (s.regs oldRates) (s.regs newRates)
  have ht := target.isLt
  have hTbl : newTable + 2 * copies ≤ s.regs newMeta + region := by
    have hh := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt ht)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
    dsimp only [newTable, region]
    omega
  have hBuf₀ : s.regs oldCount * x.states ≤ buf :=
    Nat.mul_le_mul_right _ (hOld.trans (by dsimp only [cap]; omega))
  have hBuf₁ : y.regs newCount * x.states ≤ buf := Nat.mul_le_mul_right _ hNew
  have hCacheSide : s.regs oldCache + buf ≤ s.regs newCache ∨
      s.regs newCache + buf ≤ s.regs oldCache := hSpace.cache_side
  have hMetaSide : s.regs oldMeta + region ≤ s.regs newMeta ∨
      s.regs newMeta + region ≤ s.regs oldMeta := by
    simpa only [region, hCopies] using hSpace.meta_side
  have hRateSide := hSpace.rate_side
  refine ⟨?_, ?_, ?_⟩
  · intro a ha hb
    change s.regs oldCache ≤ a at ha
    change a < s.regs oldCache + s.regs oldCount * x.states at hb
    have hstart : s.regs newMeta ≤ newTable := Nat.le_add_right ..
    have hlast : s.regs newRates ≤ newRate := Nat.le_add_right ..
    exact h.frame a (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega)
  · intro a ha hb
    change s.regs oldMeta ≤ a at ha
    change a < s.regs oldMeta + region at hb
    have hstart : s.regs newMeta ≤ newTable := Nat.le_add_right ..
    have hlast : s.regs newRates ≤ newRate := Nat.le_add_right ..
    exact h.frame a (by omega) (Or.inr (by omega)) (by omega) (by omega) (by omega)
  · intro a ha hb
    change s.regs oldRates ≤ a at ha
    change a < s.regs oldRates + 2 * x.states at hb
    have hr : newRate + 1 < s.regs newRates + 2 * x.states := by
      dsimp only [newRate]
      omega
    exact h.frame a (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega)

private theorem SampledDestination.newCounts_le {s y : Data 84} {x : Instance}
    {target : Fin x.states} {params : SamplerParameters} {copies bound : ℕ}
    (h : SampledDestination s y x target copies bound)
    (hOld : s.regs oldCount < params.sampleCap) (hTot : s.regs total < params.sampleCap)
    (hNew : s.regs newCount ≤ s.regs total) :
    y.regs newCount ≤ y.regs total ∧ y.regs total ≤ 3 * params.sampleCap := by
  have h₀ := h.stored_lo
  have h₁ := h.stored_hi
  have h₂ := h.total_eq
  omega

private structure LayerSource (x : Instance) (p t w depth : ℕ) (s : Data 84) : Prop where
  params : ParametersLoaded x p t s
  space : WorkspaceBounds s x (cubicParameters x p)
  copies : s.regs replicas = (cubicParameters x p).batchSize * (cubicParameters x p).batches
  bounded : s.Bounded w
  columns : TransitionColumns x s
  live : ∀ i : Fin x.states, s.mem (s.regs liveRow + i.val) = (x.reachableAtLength depth i).toNat
  live_before : s.regs liveRow + x.states ≤ s.regs arena
  false_before : s.regs falseColumns + x.states * x.states ≤ s.regs arena
  true_before : s.regs trueColumns + x.states * x.states ≤ s.regs arena
  cache_before : s.regs arena ≤ min (s.regs oldCache) (s.regs newCache)
  active : ValidCache s (activeLayout s) x.states (s.regs replicas) x.states (s.regs oldCount)
    (rateMultiplierBound x (cubicParameters x p) ^ depth)
  witnesses : WitnessRows x s (s.regs oldCount)
  active_lt : s.regs oldCount < (cubicParameters x p).sampleCap

private theorem LayerSource.liveFits {x : Instance} {p t w depth : ℕ} {s : Data 84}
    (h : LayerSource x p t w depth s) : Fits w (s.regs liveRow + x.states) :=
  (h.bounded.1 arena).of_le h.live_before

private theorem SampledDestination.protectEarly {x : Instance} {p t w depth : ℕ}
    {s y : Data 84} {target : Fin x.states} {bound : ℕ}
    (h : SampledDestination s y x target (s.regs replicas) bound)
    (hSource : LayerSource x p t w depth s) {a : ℕ} (ha : a < s.regs arena) :
    y.mem a = s.mem a := by
  have hc := hSource.cache_before.trans (min_le_right ..)
  have hc' := hSource.space.newCache_before_meta
  have hm := hSource.space.newMeta_before_rate
  have hr := hSource.space.rate_before
  have hr' := le_max_right (s.regs oldRates) (s.regs newRates)
  have hw := hSource.space.witness_before
  exact h.frame a (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by omega)

private theorem SampledDestination.protectWitnesses {x : Instance} {p t w depth : ℕ}
    {s y : Data 84} {target : Fin x.states} {bound : ℕ}
    (h : SampledDestination s y x target (s.regs replicas) bound)
    (hSource : LayerSource x p t w depth s)
    (hNew : y.regs newCount ≤ 3 * (cubicParameters x p).sampleCap)
    {a : ℕ} (ha : s.regs witnesses ≤ a) (hb : a < s.regs stageSamples) :
    y.mem a = s.mem a := by
  have hc := hSource.space.newCache_before_meta
  have hm := hSource.space.newMeta_before_rate
  have hr := hSource.space.rate_before
  have hr' := le_max_right (s.regs oldRates) (s.regs newRates)
  have hh := Nat.mul_le_mul_right x.states hNew
  have ht := target.isLt
  have hp := Nat.mul_le_mul_right (s.regs replicas) (Nat.succ_le_of_lt ht)
  rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hp
  rw [← hSource.copies] at hm
  exact h.frame a hb (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega)

private theorem SampledDestination.keepsLayerSource {x : Instance} {p t w depth : ℕ}
    {s y : Data 84} {target : Fin x.states} {bound : ℕ}
    (h : SampledDestination s y x target (s.regs replicas) bound)
    (hSource : LayerSource x p t w depth s)
    (hReg : ∀ i, LayerFixed i → y.regs i = s.regs i) (hBounded : y.Bounded w)
    (hNew : y.regs newCount ≤ 3 * (cubicParameters x p).sampleCap) :
    LayerSource x p t w depth y ∧
      (readLayer x.states (y.regs replicas) x.states (activeLayout y) y).rows =
        (readLayer x.states (s.regs replicas) x.states (activeLayout s) s).rows := by
  have hFrame := h.protectActive hSource.space hSource.active_lt.le hNew hSource.copies
  have hBank := hSource.active.transport hFrame
  have hLayout := activeLayout_fixed hReg
  have hcopies := hReg replicas (by decide)
  have hOld := hReg oldCount (by decide)
  have hArena := hReg arena (by decide)
  have hL := hReg liveRow (by decide)
  refine ⟨⟨hSource.params.transfer hReg, hSource.space.transfer hReg, hcopies.trans hSource.copies,
    hBounded, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hOld.symm ▸ hSource.active_lt⟩, ?_⟩
  · exact hSource.columns.frame (hReg falseColumns (by decide)) (hReg trueColumns (by decide))
      hSource.false_before hSource.true_before (fun _ ha => h.protectEarly hSource ha)
  · intro j
    rw [hL, h.protectEarly hSource (by have := hSource.live_before; have := j.isLt; omega)]
    exact hSource.live j
  · simpa only [hL, hArena] using hSource.live_before
  · simpa only [hReg falseColumns (by decide), hArena] using hSource.false_before
  · simpa only [hReg trueColumns (by decide), hArena] using hSource.true_before
  · simpa only [hReg oldCache (by decide), hReg newCache (by decide), hArena]
      using hSource.cache_before
  · rwa [hLayout, hcopies, hOld]
  · intro i hi b j
    have hi' : i < s.regs oldCount := by rwa [hOld] at hi
    have hh := Nat.mul_le_mul_right x.states (Nat.succ_le_of_lt hi')
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
    have hj := j.isLt
    have hw := hSource.space.witness_before
    have hn : (2 * s.regs oldCount) * x.states ≤
        (2 * (cubicParameters x p).sampleCap) * x.states :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSource.active_lt.le)
    have haddr : (2 * i + b.toNat) * x.states + j.val < (2 * s.regs oldCount) * x.states := by
      have h' := Nat.mul_le_mul_right x.states (show 2 * i + b.toNat + 1 ≤ 2 * s.regs oldCount by
        have := Bool.toNat_le b
        omega)
      rw [Nat.add_mul, one_mul] at h'
      omega
    have hrow : readCacheRow x.states (y.regs oldCache) i y =
        readCacheRow x.states (s.regs oldCache) i s := by
      funext a
      have ha := a.isLt
      have he := hFrame.cache (s.regs oldCache + i * x.states + a.val)
        (by change s.regs oldCache ≤ _; omega)
        (by change _ < s.regs oldCache + s.regs oldCount * x.states; omega)
      simp only [readCacheRow, hReg oldCache (by decide), he]
    rw [hReg witnesses (by decide), hrow]
    exact (h.protectWitnesses hSource hNew (by unfold extensionAddress; omega)
      (by unfold extensionAddress; omega)).trans (hSource.witnesses i hi' b j)
  · rw [hLayout, hcopies]
    exact readLayer_rows_transport hSource.active hFrame

private theorem LayerSource.cursorFrame {x : Instance} {p t w depth : ℕ} {s y : Data 84}
    (h : LayerSource x p t w depth s) (hBounded : y.Bounded w) (hMem : y.mem = s.mem)
    (hReg : ∀ i, LayerFixed i → i ≠ dest → y.regs i = s.regs i) :
    LayerSource x p t w depth y := by
  have hc := hReg oldCache (by decide) (by decide)
  have hc' := hReg newCache (by decide) (by decide)
  have hm := hReg oldMeta (by decide) (by decide)
  have hm' := hReg newMeta (by decide) (by decide)
  have hr := hReg oldRates (by decide) (by decide)
  have hr' := hReg newRates (by decide) (by decide)
  have hw := hReg SharpNFA.witnesses (by decide) (by decide)
  have hcnt := hReg oldCount (by decide) (by decide)
  have hcopies := hReg replicas (by decide) (by decide)
  have hf := hReg falseColumns (by decide) (by decide)
  have ht := hReg trueColumns (by decide) (by decide)
  have hl := hReg liveRow (by decide) (by decide)
  have ha := hReg arena (by decide) (by decide)
  refine ⟨?_, ?_, hcopies.trans h.copies, hBounded, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hp := h.params
    cases hp
    constructor <;> rwa [hReg _ (by decide) (by decide)]
  · have hs := h.space
    cases hs
    constructor <;> simp only [hc, hc', hm, hm', hr, hr', hw,
      hReg stageSamples (by decide) (by decide), hReg finishSamples (by decide) (by decide),
      hReg stageMeta (by decide) (by decide), hReg totals (by decide) (by decide),
      hReg totalsScratch (by decide) (by decide), hReg falseLive (by decide) (by decide)] <;>
      assumption
  · exact h.columns.frame hf ht h.false_before h.true_before (fun _ _ => congrFun hMem _)
  · simpa only [hl, hMem] using h.live
  · simpa only [hl, ha] using h.live_before
  · simpa only [hf, ha] using h.false_before
  · simpa only [ht, ha] using h.true_before
  · simpa only [hc, hc', ha] using h.cache_before
  · have hL : activeLayout y = activeLayout s := by simp only [activeLayout, hc, hm, hr]
    rw [hL, hcopies, hcnt]
    exact h.active.transport ⟨fun _ _ _ => congrFun hMem _, fun _ _ _ => congrFun hMem _,
      fun _ _ _ => congrFun hMem _⟩
  · have hrow (i : ℕ) :
        readCacheRow x.states (y.regs oldCache) i y =
          readCacheRow x.states (s.regs oldCache) i s := by
      funext j
      simp only [readCacheRow, hc, hMem]
    simpa only [WitnessRows, hw, hMem, hcnt, hrow] using h.witnesses
  · simpa only [hcnt] using h.active_lt

private theorem LayerSource.setDest {x : Instance} {p t w depth : ℕ} {s : Data 84}
    (h : LayerSource x p t w depth s) (i : ℕ) (hi : Fits w i) :
    LayerSource x p t w depth (s.set dest i) :=
  h.cursorFrame (h.bounded.set hi) rfl fun _ _ hne => Function.update_of_ne hne ..

private def cappedLayerView (x : Instance) (params : SamplerParameters) (copies processed : ℕ)
    (layout : BankLayout) (s : Data 84) : Option (SampleBanks (Vector Bool x.states)) :=
  if s.regs total < params.sampleCap then some (readLayer x.states copies processed layout s)
  else none

private def appendDestination {α : Type} (cap : ℕ) (samples : SampleBanks α)
    (bank : StateSamples α) : Option (SampleBanks α) :=
  let total := bank.replicas.foldl (fun n ws => n + ws.length) samples.total
  if total < cap then some ⟨samples.rows.push bank, total⟩ else none

private def destinationTransition (x : Instance) (params : SamplerParameters)
    (source : Array (StateSamples (Vector Bool x.states))) (depth : ℕ)
    (previous : Option (SampleBanks (Vector Bool x.states))) (dest : ℕ) :
    ProbComp (Option (SampleBanks (Vector Bool x.states))) :=
  if hi : dest < x.states then
    match previous with
    | none => pure none
    | some samples => appendDestination params.sampleCap samples <$>
        sampleCachedState x params source depth ⟨dest, hi⟩
  else pure none

private theorem sumLengths_fold {α : Type} (banks : List (List α)) (initial : ℕ) :
    banks.foldl (fun n ws => n + ws.length) initial = initial + (banks.map List.length).sum := by
  induction banks generalizing initial with
  | nil => simp
  | cons head tail ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.add_assoc]

private theorem readState_foldl (states copies : ℕ) (layout : BankLayout)
    (s : Data 84) (idx initial : ℕ) :
    ((readState states copies layout s idx).replicas.foldl (fun n b => n + b.length) initial) =
      initial + ∑ r ∈ Finset.range copies, bankLengthAt layout copies idx r s := by
  rw [← Array.foldl_toList]
  simp only [readState, List.toList_toArray, sumLengths_fold, List.map_map, Function.comp_def,
    readBank_length, ← replicaLengthSum_eq_sum, replicaLengthSum_finset]

private theorem SampledDestination.appendView {s y : Data 84} {x : Instance}
    {target : Fin x.states} {params : SamplerParameters} {copies bound : ℕ}
    (h : SampledDestination s y x target copies bound)
    (hBefore :
      ValidCache s (destinationLayout s) x.states copies target.val (s.regs newCount) bound)
    (hframe : BankFrame (destinationLayout s) x.states copies target.val (s.regs newCount) s y) :
    cappedLayerView x params copies (target.val + 1) (destinationLayout s) y =
      appendDestination params.sampleCap
        (readLayer x.states copies target.val (destinationLayout s) s)
        (readState x.states copies (destinationLayout s) y target.val) := by
  have hh : (readLayer x.states copies target.val (destinationLayout s) s).total =
      s.regs total := rfl
  unfold appendDestination
  rw [readState_foldl, hh, h.count, ← h.total_eq]
  unfold cappedLayerView
  have he : (readLayer x.states copies (target.val + 1) (destinationLayout s) y).total =
      y.regs total := rfl
  have hr := readLayer_push x.states copies target.val (destinationLayout s) y
  rw [readLayer_rows_transport hBefore hframe] at hr
  rw [← hr]
  split_ifs with hcap
  · cases hbank : readLayer x.states copies (target.val + 1) (destinationLayout s) y
    simp only [hbank] at he
    simp only [he, ite_eq_left hcap]
  · simp only [ite_eq_right hcap]

private structure DestinationLoopInv (x : Instance) (p t w depth : ℕ) (s y : Data 84)
    (processed : ℕ) : Prop where
  source : LayerSource x p t w depth y
  fixed : ∀ i, LayerFixed i → i ≠ dest → y.regs i = s.regs i
  source_rows : (readLayer x.states (y.regs replicas) x.states (activeLayout y) y).rows =
    (readLayer x.states (s.regs replicas) x.states (activeLayout s) s).rows
  active_cache : y.regs total < (cubicParameters x p).sampleCap →
    ValidCache y (destinationLayout s) x.states (s.regs replicas) processed (y.regs newCount)
      (rateMultiplierBound x (cubicParameters x p) ^ (depth + 1))
  total_eq : y.regs total = s.regs total + y.regs newCount
  total_bound : y.regs total ≤ 3 * (cubicParameters x p).sampleCap
  early_mem : ∀ a < s.regs arena, y.mem a = s.mem a

private theorem sampleOneDestination_fixed :
    ∀ i : Fin 84, LayerFixed i → sampleOneDestination.Preserves i := by
  intro i hi
  exact ⟨computePrior_fixed i (Or.inl hi), stageDestination_fixed i (Or.inl hi),
    updateDestinationRate_fixed i (Or.inl (Or.inl hi)),
    finishDestination_fixed i (Or.inl hi)⟩

private theorem advanceDestination_spec (u : Data 84) (w idx : ℕ)
    (hi : u.regs dest = idx) (hone : u.regs one = 1) (hf : Fits w (idx + 1)) :
    ExecWithin w advanceDestination u (u.set dest (idx + 1)) 1 := by
  unfold advanceDestination
  wram_exec [hi, hone, hf]

private theorem destinationLoop_law (x : Instance) (p t w depth : ℕ) (s : Data 84)
    (hwidth : countNFAWordWidth x p t ≤ w) (hDepth : depth < x.length)
    (hSource : LayerSource x p t w depth s)
    (hTotal : s.regs total < (cubicParameters x p).sampleCap) :
    let params := cubicParameters x p
    let copies := s.regs replicas
    let occupied := s.regs oldCount
    let read := fun y => cappedLayerView x params copies (y.regs dest) (destinationLayout s) y
    ExecRandLaw w sampleDestinations s
      (fun y => DestinationLoopInv x p t w depth s y x.states ∧ y.regs dest = x.states)
      (x.states * (destinationSteps x.states copies occupied + 5) + 4)
      (x.states * (4 * occupied)) read
      (ProbComp.eval (sampleCachedLayer x params
        (some (readLayer x.states copies x.states (activeLayout s) s)) depth)) := by
  let params := cubicParameters x p
  let copies := s.regs replicas
  let occupied := s.regs oldCount
  let I (i : ℕ) (y : Data 84) := DestinationLoopInv x p t w depth s y i
  let read (y : Data 84) := cappedLayerView x params copies (y.regs dest) (destinationLayout s) y
  let source := (readLayer x.states copies x.states (activeLayout s) s).rows
  let kernel (acc : Option (SampleBanks (Vector Bool x.states))) (i : ℕ) :=
    ProbComp.eval (destinationTransition x params source depth acc i)
  let step := destinationSteps x.states copies occupied
  let u := (s.set dest 0).set newCount 0
  have hinit : ExecWithin w startDestinations s u 2 := by
    unfold startDestinations
    wram_exec [hSource.params.zero_eq]
  have hu : I 0 u := by
    have hFixed (i : Fin 84) (hi : LayerFixed i) (hn : i ≠ dest) :
        u.regs i = s.regs i := by
      have hnc : i ≠ newCount := by rintro rfl; exact (by decide : ¬LayerFixed newCount) hi
      simp only [u, Data.set_regs, Function.update_of_ne hnc, Function.update_of_ne hn]
    refine ⟨hSource.cursorFrame (hinit.bounded hSource.bounded) rfl hFixed,
      hFixed, rfl, ?_, ?_, ?_, fun _ _ => rfl⟩
    · intro _
      have hCount : u.regs newCount = 0 := rfl
      rw [hCount]
      exact ⟨fun _ h _ _ => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
        by simp, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · change s.regs total = s.regs total + 0
      omega
    · change s.regs total ≤ 3 * (cubicParameters x p).sampleCap
      omega
  have hbody (i : ℕ) (hi : i < x.states) (y : Data 84) (hyD : y.regs dest = i) (hy : I i y) :
      ExecRandLaw w destinationLoopStep y (fun z => I (i + 1) z ∧ z.regs dest = i + 1)
        (step + 3) (4 * occupied) read (kernel (read y) i) := by
    let target : Fin x.states := ⟨i, hi⟩
    have hCopies := hy.fixed replicas (by decide) (by decide)
    have hOld := hy.fixed oldCount (by decide) (by decide)
    have hArea := hy.fixed arena (by decide) (by decide)
    have hLayout : destinationLayout y = destinationLayout s :=
      by
        unfold destinationLayout
        rw [hy.fixed newCache (by decide) (by decide),
          hy.fixed newMeta (by decide) (by decide), hy.fixed newRates (by decide) (by decide)]
    have hCap : y.regs cap = params.sampleCap := hy.source.params.cap_eq
    have hFits : Fits w (i + 1) := (hy.source.params.states_eq ▸ hy.source.bounded.1 m).of_le
      (Nat.succ_le_of_lt hi)
    by_cases hlt : y.regs total < params.sampleCap
    · have hcond : (Cond.lt total cap).Holds y := by simpa only [Cond.holds_lt, hCap] using hlt
      have hyNew : y.regs newCount ≤ y.regs total := by have := hy.total_eq; omega
      have hl := sampleOneDestination_law x p t w depth y target hy.source.params hwidth
        hy.source.bounded hy.source.space hy.source.copies hyD hDepth hy.source.columns
        hy.source.liveFits hy.source.live hy.source.active_lt hyNew hlt hy.source.active
        hy.source.witnesses
      let acc := readLayer x.states copies i (destinationLayout s) y
      have hKernel : kernel (read y) i =
          ((ProbComp.eval (sampleCachedState x params source depth target)).map
            (appendDestination params.sampleCap acc)) := by
        simp only [kernel, read, cappedLayerView, ite_eq_left hlt, destinationTransition,
          dite_eq_left hi, acc, ProbComp.eval_map, target, hyD]
      have hObs : ExecRandLaw w sampleOneDestination y
          (fun z => SampledDestination y z x target (y.regs replicas)
              (rateMultiplierBound x params ^ (depth + 1)) ∧
            (∀ r, sampleOneDestination.Preserves r → z.regs r = y.regs r) ∧ z.Bounded w)
          step (4 * occupied)
          (fun z => readState x.states copies (destinationLayout s) z i)
          (ProbComp.eval (sampleCachedState x params source depth target)) := by
        have h := hl.withRegisterFrame.withBounded hy.source.bounded
        have hAssoc := h.mono (fun _ hh => and_assoc.mp hh) le_rfl le_rfl
        have hSrc : (readLayer x.states (y.regs replicas) x.states (activeLayout y) y).rows =
            source := hy.source_rows
        rw [hSrc] at hAssoc
        simpa only [hOld, hLayout, hCopies, step, target, copies, occupied, params] using hAssoc
      have hb := ExecRandLaw.branch_pos (neg := .op (.copy tmp tmp)) hcond hObs
      have hNext := (hb.map (appendDestination params.sampleCap acc)).congr_law hKernel.symm
      have hPrevious (z : Data 84)
          (hz : SampledDestination y z x target (y.regs replicas)
            (rateMultiplierBound x params ^ (depth + 1))) :
          BankFrame (destinationLayout y) x.states (y.regs replicas) i
            (y.regs newCount) y z := by
        have hOldBuf := Nat.mul_le_mul_right x.states
          (show y.regs newCount ≤ 3 * (cubicParameters x p).sampleCap by
            change y.regs total < (cubicParameters x p).sampleCap at hlt
            omega)
        have hNew := hz.newCounts_le hy.source.active_lt hlt hyNew
        have hNewBuf := Nat.mul_le_mul_right x.states
          (hNew.1.trans hNew.2)
        have hc := hy.source.space.newCache_before_meta
        have hm := hy.source.space.newMeta_before_rate
        have hr := hy.source.space.rate_before
        have hw := hy.source.space.witness_before
        have hm' := hm
        rw [← hy.source.copies] at hm'
        exact hz.previousFrame (by omega) hm'
          (by have := le_max_right (y.regs oldRates) (y.regs newRates); omega) (by omega)
      have hBefore : ValidCache y (destinationLayout y) x.states (y.regs replicas) i
          (y.regs newCount) (rateMultiplierBound x params ^ (depth + 1)) := by
        rw [hLayout, hCopies]
        exact hy.active_cache hlt
      have hTail : ExecRandLaw w destinationLoopStep y
          (fun z => I (i + 1) z ∧ z.regs dest = i + 1)
          (step + 1 + 1) (4 * occupied)
          (fun z => cappedLayerView x params copies (i + 1) (destinationLayout s) z)
          (kernel (read y) i) := by
        have hmapped := hNext.congr_observation
          (cappedLayerView x params copies (i + 1) (destinationLayout s)) (by
            intro z ⟨hz, _, _⟩
            have hv := hz.appendView (params := params) hBefore (hPrevious z hz)
            rwa [hLayout, hCopies] at hv)
        apply ExecRandLaw.seq_det_right hmapped
        intro z ⟨hz, hr, hb⟩
        have hzR (r : Fin 84) (hr' : LayerFixed r) :=
          hr r (sampleOneDestination_fixed r hr')
        have hN := hz.newCounts_le hy.source.active_lt hlt hyNew
        have hsourceZ := hz.keepsLayerSource hy.source hzR hb (hN.1.trans hN.2)
        let z' := z.set dest (i + 1)
        have hex := advanceDestination_spec z w i ((hzR dest (by decide)).trans hyD)
          ((hzR one (by decide)).trans hy.source.params.one_eq) hFits
        refine ⟨z', hex, ⟨?_, rfl⟩, rfl⟩
        refine ⟨hsourceZ.1.setDest _ hFits, ?_, ?_, ?_, ?_, hN.2, ?_⟩
        · intro r hr' hne
          simp only [z', Data.set_regs, Function.update_of_ne hne]
          exact (hzR r hr').trans (hy.fixed r hr' hne)
        · exact hsourceZ.2.trans hy.source_rows
        · intro _
          have hv := hz.push_valid hBefore (hPrevious z hz)
          rw [hLayout, hCopies] at hv
          have hmem : BankFrame (destinationLayout s) x.states (s.regs replicas) (i + 1)
              (z.regs newCount) z z' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
          exact hv.transport hmem
        · change z.regs total = s.regs total + z.regs newCount
          have ht := hz.total_eq
          have hLo := hz.stored_lo
          have hY := hy.total_eq
          omega
        · intro a ha
          exact (hz.protectEarly hy.source (hArea.symm ▸ ha)).trans (hy.early_mem a ha)
      have hFinal := hTail.congr_observation read (by intro z hz; simp only [read, hz.2])
      exact hFinal.mono (fun _ h => h) (by omega) le_rfl
    · have hcond : ¬(Cond.lt total cap).Holds y := by simpa only [Cond.holds_lt, hCap] using hlt
      have hskip : ExecWithin w
          (.branch (.lt total cap) sampleOneDestination (.op (.copy tmp tmp))) y y 3 :=
        ExecWithin.branch_neg hcond ExecWithin.copy_self
      let z := y.set dest (i + 1)
      have hz := advanceDestination_spec y w i hyD hy.source.params.one_eq hFits
      have hZ : I (i + 1) z ∧ z.regs dest = i + 1 := by
        refine ⟨⟨hy.source.setDest _ hFits, ?_, hy.source_rows, ?_,
          hy.total_eq, hy.total_bound, hy.early_mem⟩, rfl⟩
        · intro r hr hn
          simpa only [z, Data.set_regs, Function.update_of_ne hn] using hy.fixed r hr hn
        · intro hlt'
          exact (hlt hlt').elim
      have hread : read z = none := by
        change (if y.regs total < params.sampleCap then _ else none) = none
        rw [ite_eq_right hlt]
      have hreadY : read y = none := by simp only [read, cappedLayerView, ite_eq_right hlt]
      have hK : kernel (read y) i = PMF.pure none := by
        rw [hreadY]
        simp only [kernel, destinationTransition, dite_eq_left hi, ProbComp.eval_pure]
      rw [hK, ← hread]
      exact (ExecRandLaw.of_execWithin (hskip.seq hz) hZ).mono
        (fun _ h => h) (by
          change 4 ≤ destinationSteps x.states copies occupied + 3
          unfold destinationSteps
          omega) (Nat.zero_le _)
  have hloop := ExecRandLaw.loop_range I read kernel (fun _ => step + 3) (fun _ => 4 * occupied)
    (fun _ _ h => h.source.params.states_eq) hbody
    (first := 0) (count := x.states) (Nat.zero_add _) (show u.regs dest = 0 from rfl) hu
  have hStart : read u = some ⟨#[], s.regs total⟩ := by
    change (if s.regs total < params.sampleCap then _ else none) = _
    rw [ite_eq_left hTotal]
    rfl
  have hstep : ∀ (previous : Option (SampleBanks (Vector Bool x.states))) (j : Fin x.states),
      kernel previous j.val = ProbComp.eval (match previous with
        | none => pure none
        | some samples => do
          let bank ← sampleCachedState x params source depth j
          pure (appendDestination params.sampleCap samples bank)) := by
    intro previous j
    cases previous <;> simp only [kernel, destinationTransition, dite_eq_left j.isLt]
    rw [← bind_pure_comp]
  have hFold (js : List (Fin x.states)) (acc : Option (SampleBanks (Vector Bool x.states))) :
      (js.map Fin.val).foldlM kernel acc = ProbComp.eval
        (js.foldlM (fun previous j => match previous with
          | none => pure none
          | some samples => do
            let bank ← sampleCachedState x params source depth j
            pure (appendDestination params.sampleCap samples bank)) acc) := by
    induction js generalizing acc with
    | nil => rfl
    | cons j js ih =>
      simp only [List.map_cons, List.foldlM_cons, hstep, ProbComp.eval_bind]
      congr 1
      funext a
      exact ih a
  have hLaw : (List.range' 0 x.states).foldlM kernel (read u) = ProbComp.eval
      (sampleCachedLayer x params (some (readLayer x.states copies x.states (activeLayout s) s))
        depth) := by
    rw [hStart, ← List.range_eq_range', ← List.map_coe_finRange_eq_range, hFold,
      sampleCachedLayer_some]
    rfl
  have hSeq := ExecRandLaw.seq_det hinit (hloop.congr_law hLaw)
  refine hSeq.mono (fun _ h => h) ?_ ?_
  · simp [Nat.add_comm 2, Nat.add_assoc, Nat.left_distrib, step, copies, occupied]
  · simp [occupied]

private abbrev SettingsRegister (i : Fin 84) : Prop :=
  20 ≤ i.val ∧ (i.val < 36 ∨ 78 ≤ i.val)

private structure CoreEnvironment (x : Instance) (p t w : ℕ) (s : Data 84) : Prop where
  params : ParametersLoaded x p t s
  allocated : ScratchAllocated s (machineLayout x p t) ∨
    ScratchAllocated s (machineLayout x p t).swapped
  copies : s.regs replicas = (cubicParameters x p).batchSize * (cubicParameters x p).batches
  bounded : s.Bounded w
  columns : TransitionColumns x s
  live : ∀ d ≤ x.length, ∀ i : Fin x.states,
    s.mem (s.regs liveTable + d * x.states + i.val) = (x.reachableAtLength d i).toNat

private theorem SettingsRegister.layerFixed {i : Fin 84} (hi : SettingsRegister i) : LayerFixed i :=
  ⟨hi.1, hi.2.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (Or.inr (Or.inr (Or.inr h))))⟩

private theorem ScratchAllocated.transferCursor {s y : Data 84} {layout : ScratchLayout}
    (h : ScratchAllocated s layout)
    (hregs : ∀ i, LayerFixed i → i ≠ dest → y.regs i = s.regs i) :
    ScratchAllocated y layout := by
  cases h
  constructor <;> rwa [hregs _ (by decide) (by decide)]

private theorem CoreEnvironment.cache_after {x : Instance} {p t w : ℕ} {s : Data 84}
    (h : CoreEnvironment x p t w s) : s.regs arena ≤ min (s.regs oldCache) (s.regs newCache) := by
  obtain ha | ha := h.allocated
  · rw [h.params.arena_eq, ha.cache₀_eq, ha.cache₁_eq]
    dsimp only [machineLayout, scratchLayout]
    omega
  · rw [h.params.arena_eq, ha.cache₀_eq, ha.cache₁_eq]
    dsimp only [machineLayout, ScratchLayout.swapped, scratchLayout]
    omega

private theorem CoreEnvironment.live_before_keys {x : Instance} {p t w : ℕ} {s : Data 84}
    (h : CoreEnvironment x p t w s) (d : ℕ) (hd : d ≤ x.length) :
    s.regs liveTable + d * x.states + x.states ≤ keyAddress x := by
  have hh := Nat.mul_le_mul_right x.states (Nat.succ_le_succ hd)
  rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul, Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
  rw [h.params.live_eq]
  unfold keyAddress
  rw [Nat.add_mul, one_mul]
  omega

private theorem CoreEnvironment.live_before {x : Instance} {p t w : ℕ} {s : Data 84}
    (h : CoreEnvironment x p t w s) (d : ℕ) (hd : d ≤ x.length) :
    s.regs liveTable + d * x.states + x.states ≤ s.regs arena :=
  (h.live_before_keys d hd).trans (h.params.arena_eq ▸ Nat.le_add_right ..)

private theorem CoreEnvironment.false_before {x : Instance} {p t w : ℕ} {s : Data 84}
    (h : CoreEnvironment x p t w s) :
    s.regs falseColumns + x.states * x.states ≤ s.regs arena := by
  have hl := h.live_before 0 (Nat.zero_le _)
  rw [h.params.live_eq] at hl
  rw [h.params.false_eq]
  nlinarith

private theorem CoreEnvironment.true_before {x : Instance} {p t w : ℕ} {s : Data 84}
    (h : CoreEnvironment x p t w s) :
    s.regs trueColumns + x.states * x.states ≤ s.regs arena := by
  have hl := h.live_before 0 (Nat.zero_le _)
  rw [h.params.live_eq] at hl
  rw [h.params.true_eq]
  nlinarith

private theorem CoreEnvironment.transfer {x : Instance} {p t w : ℕ} {s y : Data 84}
    (h : CoreEnvironment x p t w s)
    (hb : y.Bounded w)
    (ha : ScratchAllocated y (machineLayout x p t) ∨
      ScratchAllocated y (machineLayout x p t).swapped)
    (hregs : ∀ i, SettingsRegister i → i ≠ run → y.regs i = s.regs i)
    (hmem : ∀ a < keyAddress x, y.mem a = s.mem a) :
    CoreEnvironment x p t w y := by
  refine ⟨?_, ha, (hregs _ (by decide) (by decide)).trans h.copies, hb, ?_, ?_⟩
  · have hp := h.params
    cases hp
    constructor <;> rwa [hregs _ (by decide) (by decide)]
  · exact h.columns.frame (hregs _ (by decide) (by decide)) (hregs _ (by decide) (by decide))
      (by rw [h.params.false_eq]; unfold keyAddress; nlinarith)
      (by rw [h.params.true_eq]; unfold keyAddress; nlinarith) hmem
  · intro d hd i
    have hh := h.live_before_keys d hd
    rw [hregs liveTable (by decide) (by decide), hmem _ (by have := i.isLt; omega)]
    exact h.live d hd i

private structure CoreInv (x : Instance) (p t w done : ℕ) (s : Data 84) : Prop where
  env : CoreEnvironment x p t w s
  live_eq : s.regs liveRow = s.regs liveTable + done * x.states
  old_le : s.regs oldCount ≤ s.regs total
  valid : s.regs total < (cubicParameters x p).sampleCap →
    ValidCache s (activeLayout s) x.states (s.regs replicas) x.states (s.regs oldCount)
      (rateMultiplierBound x (cubicParameters x p) ^ done)

private theorem prepareExtensions_fixed
  : ∀ i : Fin 84, LayerFixed i → prepareExtensions.Preserves i := by
  intro i hi
  apply prepareExtensions_preserves (by have := hi.1; omega)
  all_goals
    rintro rfl
    exact (by decide : ¬LayerFixed _) hi

private theorem prepareLayer_spec (x : Instance) (p t w done : ℕ) (s : Data 84)
    (h : CoreInv x p t w done s) (hDone : done ≤ x.length)
    (hCap : s.regs total < (cubicParameters x p).sampleCap) :
    ∃ y, ExecWithin w prepareExtensions s y
      (s.regs oldCount * (witnessPairSteps x.states + 5) + 4) ∧
      LayerSource x p t w done y ∧
      (∀ i, LayerFixed i ∨ i = total → y.regs i = s.regs i) ∧
      (∀ a < s.regs arena, y.mem a = s.mem a) ∧
      readLayer x.states (y.regs replicas) x.states (activeLayout y) y =
        readLayer x.states (s.regs replicas) x.states (activeLayout s) s := by
  let params := cubicParameters x p
  let hc := h.env.cache_after
  let hs := workspaceBounds s x p t h.env.allocated
  have hv := h.valid hCap
  have hOld := h.old_le.trans_lt hCap
  have hMaxRate := le_max_left (s.regs oldRates) (s.regs newRates)
  have hc' := hs.oldCache_before_meta
  have hm := hs.oldMeta_before_rate
  have hr := hs.rate_before
  have hW := hs.witness_before
  have hB := Nat.mul_le_mul_right x.states
    (show s.regs oldCount ≤ 3 * (cubicParameters x p).sampleCap by omega)
  have hcBefore : s.regs oldCache + s.regs oldCount * x.states ≤ s.regs witnesses := by omega
  have hf : s.regs falseColumns + x.states * x.states ≤ s.regs witnesses :=
    h.env.false_before.trans ((hc.trans (min_le_left ..)).trans (by omega))
  have ht : s.regs trueColumns + x.states * x.states ≤ s.regs witnesses :=
    h.env.true_before.trans ((hc.trans (min_le_left ..)).trans (by omega))
  have hFits : Fits w (s.regs witnesses + (2 * s.regs oldCount) * x.states) :=
    (h.env.bounded.1 stageSamples).of_le (hW |> Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hOld.le)) _))
  obtain ⟨y, he, hwit, hframe⟩ := prepareExtensions_spec x s w (s.regs oldCount) (s.regs oldCache)
    (s.regs witnesses) (fun i => readCacheRow x.states (s.regs oldCache) i s) h.env.params.states_eq
    rfl rfl rfl h.env.params.zero_eq h.env.params.one_eq hv.readCell h.env.columns hf ht hcBefore
    hFits (h.env.bounded.1 oldCount)
  have hregs (i) (hi : LayerFixed i ∨ i = total) : y.regs i = s.regs i := by
    rcases hi with hf | rfl
    · exact he.regs_eq (prepareExtensions_fixed _ hf)
    · exact he.regs_eq (prepareExtensions_preserves (by decide) (by decide) (by decide) (by decide))
  have hL (i) (hi : LayerFixed i) := hregs i (Or.inl hi)
  have hMem (a) (ha : a < s.regs arena) : y.mem a = s.mem a :=
    hframe a (Or.inl (by have := hc.trans (min_le_left ..); omega))
  have hBank : BankFrame (activeLayout s) x.states (s.regs replicas) x.states
    (s.regs oldCount) s y := by
    refine ⟨?_, ?_, ?_⟩
    · intro a _ ha
      change a < s.regs oldCache + s.regs oldCount * x.states at ha
      exact hframe a (Or.inl (ha.trans_le hcBefore))
    · intro a _ ha
      change a < s.regs oldMeta + 2 * (x.states * s.regs replicas) at ha
      rw [h.env.copies] at ha
      exact hframe a (Or.inl (by omega))
    · intro a _ ha
      change a < s.regs oldRates + 2 * x.states at ha
      exact hframe a (Or.inl (by omega))
  have hLive : s.regs liveRow + x.states ≤ s.regs arena := h.live_eq ▸ h.env.live_before done hDone
  have hRows (i : ℕ) (hi : i < s.regs oldCount) :
      readCacheRow x.states (y.regs oldCache) i y
        = readCacheRow x.states (s.regs oldCache) i s := by
    funext j
    have hh := Nat.mul_le_mul_right x.states (Nat.succ_le_of_lt hi)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
    simp only [readCacheRow, hL oldCache (by decide)]
    rw [hframe _ (Or.inl (by have := j.isLt; omega))]
  have hSource : LayerSource x p t w done y := by
    refine ⟨h.env.params.transfer hL, hs.transfer hL, (hL _ (by decide)).trans h.env.copies,
      he.bounded h.env.bounded, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact h.env.columns.frame (hL _ (by decide)) (hL _ (by decide))
        h.env.false_before h.env.true_before hMem
    · intro j
      rw [hL liveRow (by decide), hMem _ (by have := j.isLt; omega), h.live_eq]
      exact h.env.live done hDone j
    · simpa only [hL liveRow (by decide), hL arena (by decide)] using hLive
    · simpa only [hL falseColumns (by decide), hL arena (by decide)] using h.env.false_before
    · simpa only [hL trueColumns (by decide), hL arena (by decide)] using h.env.true_before
    · simpa only [hL arena (by decide), hL oldCache (by decide), hL newCache (by decide)] using hc
    · rw [activeLayout_fixed hL, hL replicas (by decide), hL oldCount (by decide)]
      exact hv.transport hBank
    · intro i hi b j
      rw [hL oldCount (by decide)] at hi
      rw [hL witnesses (by decide), hRows i hi]
      exact hwit i hi b j
    · simpa only [hL oldCount (by decide)] using hOld
  refine ⟨y, he, hSource, hregs, hMem, ?_⟩
  rw [hL replicas (by decide), activeLayout_fixed hL]
  have hRows := readLayer_rows_transport hv hBank
  have hTotal := hregs total (Or.inr rfl)
  unfold readLayer at *
  rw [hTotal]
  exact congrArg (fun rows => SampleBanks.mk rows (s.regs total)) hRows

private def layerBudget (states copies occupied : ℕ) : ℕ :=
  2048 * states ^ 2 * copies + 256 * states ^ 2 * occupied

private theorem layerInstructionBudget_le (m copies occupied : ℕ) (hm : 0 < m)
    (hcopies : 0 < copies) :
    (occupied * (witnessPairSteps m + 5) + 4) +
      (m * (destinationSteps m copies occupied + 5) + 4) + 18 + 2 ≤
        layerBudget m copies occupied := by
  have hmSq : m ≤ m ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hm
  have hPosSq : 1 ≤ m ^ 2 := hm.trans_le hmSq
  have hR : 1 ≤ m ^ 2 * copies := Nat.mul_pos hPosSq hcopies
  have hR₁ : m * copies ≤ m ^ 2 * copies := Nat.mul_le_mul_right _ hmSq
  have hR₂ : m ^ 2 ≤ m ^ 2 * copies := Nat.le_mul_of_pos_right _ hcopies
  have hR₃ : m ≤ m ^ 2 * copies := hmSq.trans hR₂
  have hA₁ : m * occupied ≤ m ^ 2 * occupied := Nat.mul_le_mul_right _ hmSq
  have hA₂ : occupied ≤ m ^ 2 * occupied := Nat.le_mul_of_pos_left _ hPosSq
  unfold witnessPairSteps destinationSteps stagingSteps remainingDestinationSteps layerBudget
  have h : (occupied * (2 * (m * (12 * m + 12) + 10) + 5) + 4) +
      (m * ((22 * m + 14 + ((28 * m + 13) * copies + 18 * (2 * occupied) + 4 +
        (1530 * copies * m + ((12 * m + 29) * (2 * occupied) + 33 * copies + 3)))) + 5) + 4) +
          18 + 2 =
        1558 * (m ^ 2 * copies) + 46 * (m * copies) +
          48 * (m ^ 2 * occupied) + 118 * (m * occupied) + 25 * occupied +
          22 * m ^ 2 + 26 * m + 28 := by ring
  rw [h, Nat.mul_assoc 2048, Nat.mul_assoc 256]
  omega

private def cacheReserve (cap total stored : ℕ) : ℕ :=
  if total < cap then cap - total + stored else 0

private theorem cacheReserve_spends (cap total stored next : ℕ) (h : total < cap) :
    stored + cacheReserve cap (total + next) next ≤ cacheReserve cap total stored := by
  unfold cacheReserve
  rw [ite_eq_left h]
  split <;> omega

private def corePotential (states copies layers cap depth total stored : ℕ) : ℕ :=
  2048 * states ^ 2 * copies * (layers - depth) +
    256 * states ^ 2 * cacheReserve cap total stored

private theorem corePotential_step (states copies layers cap depth total stored next : ℕ)
    (hd : depth < layers) (ht : total < cap) :
    layerBudget states copies stored +
        corePotential states copies layers cap (depth + 1) (total + next) next ≤
      corePotential states copies layers cap depth total stored := by
  have h := Nat.mul_le_mul_left (256 * states ^ 2) (cacheReserve_spends cap total stored next ht)
  have he : layers - depth = (layers - (depth + 1)) + 1 := by omega
  unfold corePotential layerBudget
  rw [Nat.mul_add] at h
  rw [he, Nat.mul_add, Nat.mul_one]
  omega

private theorem corePotential_after_abort (states copies layers cap depth total stored : ℕ)
    (hd : depth < layers) :
    2048 * states ^ 2 * copies +
        corePotential states copies layers cap (depth + 1) total stored ≤
      corePotential states copies layers cap depth total stored := by
  have he : layers - depth = (layers - (depth + 1)) + 1 := by omega
  rw [corePotential, corePotential, he, Nat.mul_add, Nat.mul_one]
  omega

private theorem cubicCorePotential_le (x : Instance) (p : ℕ) :
    let params := cubicParameters x p
    let copies := params.batchSize * params.batches
    corePotential x.states copies x.length params.sampleCap 0 copies copies ≤
      320 * params.sampleCap * x.states ^ 2 := by
  let params := cubicParameters x p
  let copies := params.batchSize * params.batches
  let cap := params.sampleCap
  have hM : 0 < x.states := x.start.isLt.pos
  have hL : x.length ≤ 1 + x.length * x.states :=
    (Nat.le_mul_of_pos_right _ hM).trans (Nat.le_add_left _ _)
  have hC : cap = 32 * copies * (1 + x.length * x.states) := by
    change 32 * params.batchSize * params.batches * (1 + x.length * x.states) = _
    ring
  have h1 : cacheReserve cap copies copies ≤ cap := by
    unfold cacheReserve
    split <;> omega
  have h2 : 32 * copies * x.length ≤ cap := by
    rw [hC]
    exact Nat.mul_le_mul_left _ hL
  have h3 := Nat.mul_le_mul_left (64 * x.states ^ 2) h2
  have h4 := Nat.mul_le_mul_left (256 * x.states ^ 2) h1
  change corePotential x.states copies x.length cap 0 copies copies ≤ 320 * cap * x.states ^ 2
  unfold corePotential
  rw [Nat.sub_zero]
  have e₁ : 64 * x.states ^ 2 * (32 * copies * x.length) =
      2048 * x.states ^ 2 * copies * x.length := by ring
  have e₂ : 64 * x.states ^ 2 * cap = 64 * (cap * x.states ^ 2) := by ring
  have e₃ : 256 * x.states ^ 2 * cap = 256 * (cap * x.states ^ 2) := by ring
  rw [e₁, e₂] at h3
  rw [e₃] at h4
  rw [Nat.mul_assoc 320]
  omega

private theorem selectEstimate_spec (rates : List (Option Rate)) (s : Data 84)
    (w base width : ℕ) (hne : 0 < rates.length)
    (hlen : s.regs runs = rates.length) (hbase : s.regs keys = base)
    (hwidth : s.regs keyWidth = width)
    (hmem : Block.HoldsList base (rates.map (estimateKey (2 ^ width))) s.mem)
    (hrates : ∀ p ∈ rates, ∀ q ∈ p, q.num < 2 ^ width ∧ q.den < 2 ^ width)
    (hkeysFit : Fits w (2 ^ (5 * width))) (haddr : Fits w (base + 2 * rates.length))
    (hbitFit : Fits w (5 * width)) (h2 : Fits w 2) (h5 : Fits w 5) :
    ∃ y, ExecWithin w selectEstimate s y
        (Cslib.Algorithms.WordRAM.RadixSort.timeBound rates.length (5 * width) + 9) ∧
      decodeEstimate (2 ^ width) (y.regs arg10) =
        ((rates.map estimateValue).mergeSort
          (fun a b => decide (a ≤ b)))[rates.length / 2]?.getD 0 ∧
      Modifies (Block.mk base (2 * rates.length)).footprint s.mem y.mem := by
  have hoff : Fits w (base + rates.length) := haddr.of_le (by omega)
  let c := Cslib.Algorithms.WordRAM.RadixSort.medianCode
  have hcall (x : Data 16) (hn : x.regs 0 = rates.length) (hs : x.regs 1 = base)
      (hd : x.regs 2 = base + rates.length) (hb : x.regs 12 = 5 * width) (hm : x.mem = s.mem) :
      ∃ y, ExecWithin w c x y
          (Cslib.Algorithms.WordRAM.RadixSort.timeBound rates.length (5 * width) + 4) ∧
        decodeEstimate (2 ^ width) (y.regs 10) =
          ((rates.map estimateValue).mergeSort
            (fun a b => decide (a ≤ b)))[rates.length / 2]?.getD 0 ∧
        Modifies (Block.mk base (2 * rates.length)).footprint s.mem y.mem := by
    obtain ⟨y, hy, hv, hf⟩ := radixMedian_decode_spec rates x hne hn hs hd hb
      (hm.symm ▸ hmem) hrates hkeysFit haddr hbitFit h2
    exact ⟨y, hy, hv, by rwa [hm] at hf⟩
  apply WP.exists_execWithin
  unfold selectEstimate callMedian
  wram_exec [hlen, hbase, hwidth, hoff, hbitFit, h5]
  wram_call hcall renamed (Fin.castLE_injective _) with y ⟨⟨hy, hframe⟩, _⟩
  exact ⟨by omega, hy, hframe⟩

private structure SwapPost (s y : Data 84) : Prop where
  old : activeLayout y = destinationLayout s
  new : destinationLayout y = activeLayout s
  occupied : y.regs oldCount = s.regs newCount
  total : y.regs total = s.regs total
  row : y.regs liveRow = s.regs liveRow + s.regs m
  depth : y.regs depth = s.regs depth + 1
  mem : y.mem = s.mem

private theorem swapBanks_spec (s : Data 84) (w : ℕ)
    (hone : s.regs one = 1) (hidx : Fits w (s.regs depth + 1))
    (hrow : Fits w (s.regs liveRow + s.regs m)) :
    ∃ y, ExecWithin w swapBanks s y 12 ∧ SwapPost s y := by
  apply WP.exists_execWithin
  unfold swapBanks advanceDepth
  wram_exec [hone, hidx, hrow]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ScratchAllocated.afterSwap {s y : Data 84} {layout : ScratchLayout}
    (h : ScratchAllocated s layout) (hs : SwapPost s y)
    (hf : ∀ i, swapBanks.Preserves i → y.regs i = s.regs i) :
    ScratchAllocated y layout.swapped := by
  have hc := congrArg BankLayout.cache hs.old
  have hm := congrArg BankLayout.metadata hs.old
  have hr := congrArg BankLayout.rates hs.old
  have hc' := congrArg BankLayout.cache hs.new
  have hm' := congrArg BankLayout.metadata hs.new
  have hr' := congrArg BankLayout.rates hs.new
  exact ⟨hc.trans h.cache₁_eq, hc'.trans h.cache₀_eq, hm.trans h.meta₁_eq, hm'.trans h.meta₀_eq,
    hr.trans h.rate₁_eq, hr'.trans h.rate₀_eq, (hf _ (by decide)).trans h.witness_eq,
    (hf _ (by decide)).trans h.staged_eq, (hf _ (by decide)).trans h.retained_eq,
    (hf _ (by decide)).trans h.stagedMeta_eq, (hf _ (by decide)).trans h.totals_eq,
    (hf _ (by decide)).trans h.totalsScratch_eq, (hf _ (by decide)).trans h.live₀_eq,
    (hf _ (by decide)).trans h.live₁_eq⟩

private theorem swapBanks_preservesSettings {i : Fin 84} (hi : SettingsRegister i) :
    swapBanks.Preserves i := by
  have hPreserves : ∀ i : Fin 84, SettingsRegister i → swapBanks.Preserves i := by decide +kernel
  exact hPreserves i hi

private theorem advanceDepth_preserves {i : Fin 84} (hi : i ≠ depth) (hj : i ≠ liveRow) :
    advanceDepth.Preserves i := by
  simp only [advanceDepth, Code.Preserves, Op.dest, Op.bin, ne_eq, Option.some.injEq]
  exact ⟨Ne.symm hi, Ne.symm hj⟩

private def coreView (x : Instance) (p : ℕ) (s : Data 84) :
    Option (SampleBanks (Vector Bool x.states)) :=
  cappedLayerView x (cubicParameters x p) (s.regs replicas) x.states (activeLayout s) s

private theorem cubic_copies_pos (x : Instance) (p : ℕ) :
    0 < (cubicParameters x p).batchSize * (cubicParameters x p).batches :=
  Nat.mul_pos (cubic_batch_pos x p) (by change 0 < 8 * _ + 1; omega)

private theorem activeLayer_law (x : Instance) (p t w done : ℕ) (s : Data 84)
    (hw : countNFAWordWidth x p t ≤ w) (hd : done < x.length) (hdepth : s.regs depth = done)
    (h : CoreInv x p t w done s) (hCap : s.regs total < (cubicParameters x p).sampleCap) :
    let prep := s.regs oldCount * (witnessPairSteps x.states + 5) + 4
    let sample := x.states * (destinationSteps x.states (s.regs replicas) (s.regs oldCount) + 5) + 4
    ExecRandLaw w activeLayer s
      (fun y => CoreInv x p t w (done + 1) y ∧ y.regs depth = done + 1 ∧
        y.regs total = s.regs total + y.regs oldCount ∧
        (∀ a < s.regs arena, y.mem a = s.mem a) ∧
        ∀ i, SettingsRegister i → y.regs i = s.regs i)
      (prep + (sample + 12)) (x.states * (4 * s.regs oldCount))
      (coreView x p)
        (ProbComp.eval (sampleCachedLayer x (cubicParameters x p) (coreView x p s) done)) := by
  let params := cubicParameters x p
  let prep := s.regs oldCount * (witnessPairSteps x.states + 5) + 4
  let budget := x.states * (destinationSteps x.states (s.regs replicas) (s.regs oldCount) + 5) + 4
  obtain ⟨u, hPrep, hSource, hReg, huMem, hRead⟩ := prepareLayer_spec x p t w done s h hd.le hCap
  have hU (i) (hi : LayerFixed i) := hReg i (Or.inl hi)
  have hUT := hReg total (Or.inr rfl)
  let view := fun y =>
    cappedLayerView x params (s.regs replicas) (y.regs dest) (destinationLayout u) y
  have huCap := hUT.symm ▸ hCap
  have hdests := destinationLoop_law x p t w done u hw hd hSource huCap
  have hlaw : ProbComp.eval (sampleCachedLayer x params
      (some (readLayer x.states (u.regs replicas) x.states (activeLayout u) u)) done) =
        ProbComp.eval (sampleCachedLayer x params (coreView x p s) done) := by
    rw [hRead]
    simp only [coreView, cappedLayerView, ite_eq_left hCap]
  have hD : ExecRandLaw w sampleDestinations u
      (fun y => DestinationLoopInv x p t w done u y x.states ∧ y.regs dest = x.states)
      budget (x.states * (4 * s.regs oldCount)) view
      (ProbComp.eval (sampleCachedLayer x params (coreView x p s) done)) := by
    simpa only [hU replicas (by decide), hU oldCount (by decide), budget, view] using
      (hdests.congr_law hlaw)
  let observed := fun y =>
    cappedLayerView x params (s.regs replicas) x.states (destinationLayout u) y
  have hFin := hD.congr_observation observed (by intro y hy; simp only [observed, view, hy.2])
  have hsuf (y : Data 84)
    (hy : DestinationLoopInv x p t w done u y x.states ∧ y.regs dest = x.states) :
      ∃ z, ExecWithin w swapBanks y z 12 ∧
        (CoreInv x p t w (done + 1) z ∧ z.regs depth = done + 1 ∧
          z.regs total = s.regs total + z.regs oldCount ∧
          (∀ a < s.regs arena, z.mem a = s.mem a) ∧
          ∀ i, SettingsRegister i → z.regs i = s.regs i) ∧
        coreView x p z = observed y := by
    have hyReg (i) (hi : LayerFixed i) (hne : i ≠ dest) := hy.1.fixed i hi hne
    have hr (i) (hi : LayerFixed i) (hne : i ≠ dest) := (hyReg i hi hne).trans (hU i hi)
    have hDepthY := (hr depth (by decide) (by decide)).trans hdepth
    have hm := hy.1.source.params.states_eq
    have hRow := (hr liveRow (by decide) (by decide)).trans h.live_eq
    have hRowNext : y.regs liveRow + y.regs m = s.regs liveTable + (done + 1) * x.states := by
      rw [hRow, hm, Nat.add_mul, one_mul, Nat.add_assoc]
    have hFits := (h.env.bounded.1 arena).of_le
      ((Nat.le_add_right _ _).trans (h.env.live_before (done + 1) (by omega)))
    obtain ⟨z, he, hz⟩ := swapBanks_spec y w hy.1.source.params.one_eq
      (hDepthY.symm ▸ (input_lengthParameter_fits hw).of_le (Nat.succ_le_of_lt hd))
        (hRowNext.symm ▸ hFits)
    have hAllocY := h.env.allocated.imp (fun a => a.transferCursor hr)
      (fun a => a.transferCursor hr)
    have hAllocZ : ScratchAllocated z (machineLayout x p t) ∨
        ScratchAllocated z (machineLayout x p t).swapped := by
      obtain ha | ha := hAllocY
      · exact Or.inr (ha.afterSwap hz (fun _ hi => he.regs_eq hi))
      · exact Or.inl ((machineLayout x p t).swapped_swapped
        ▸ ha.afterSwap hz (fun _ hi => he.regs_eq hi))
    have hZ (i) (hi : SettingsRegister i) : z.regs i = s.regs i :=
      (he.regs_eq (swapBanks_preservesSettings hi)).trans (hr i hi.layerFixed
        (fun he => (by decide : ¬SettingsRegister dest) (he ▸ hi)))
    have hmem (a) (ha : a < s.regs arena) : z.mem a = s.mem a := by
      rw [hz.mem]
      exact (hy.1.early_mem a ((hU arena (by decide)).symm ▸ ha)).trans (huMem a ha)
    have hEnvZ := h.env.transfer (he.bounded hy.1.source.bounded) hAllocZ (fun i hi _ => hZ i hi)
      (fun a ha => hmem a (ha.trans_le (h.env.params.arena_eq ▸ Nat.le_add_right ..)))
    have hR : z.regs replicas = u.regs replicas := (hZ _ (by decide)).trans (hU _ (by decide)).symm
    have hLay : activeLayout z = destinationLayout u := by
      rw [hz.old]
      unfold destinationLayout
      rw [hyReg newCache (by decide) (by decide), hyReg newMeta (by decide) (by decide),
        hyReg newRates (by decide) (by decide)]
    refine ⟨z, he, ⟨⟨hEnvZ, ?_, ?_, ?_⟩, ?_, ?_, hmem, hZ⟩, ?_⟩
    · rw [hz.row, hRowNext, hZ liveTable (by decide)]
    · rw [hz.occupied, hz.total, hy.1.total_eq]
      exact Nat.le_add_left _ _
    · intro hAlive
      rw [hz.total] at hAlive
      rw [hR, hLay, hz.occupied]
      exact (hy.1.active_cache hAlive).transport
        ⟨fun _ _ _ => congrFun hz.mem _, fun _ _ _ => congrFun hz.mem _,
          fun _ _ _ => congrFun hz.mem _⟩
    · rw [hz.depth, hDepthY]
    · rw [hz.total, hz.occupied, hy.1.total_eq, hUT]
    · unfold coreView observed cappedLayerView
      rw [hR, hLay, hz.total]
      have hRU := hU replicas (by decide)
      rw [hRU]
      change (if y.regs total < params.sampleCap then _ else none) = _
      split_ifs with hAlive
      · apply congrArg some
        have hRows := readLayer_rows_transport (hy.1.active_cache hAlive) (y := z)
          ⟨fun _ _ _ => congrFun hz.mem _, fun _ _ _ => congrFun hz.mem _,
            fun _ _ _ => congrFun hz.mem _⟩
        rw [hRU] at hRows
        unfold readLayer at *
        rw [hz.total]
        exact congrArg (fun rows => SampleBanks.mk rows (y.regs total)) hRows
      · rfl
  -- Relate the two observations through the deterministic pointer swap.
  have hfinish := ExecRandLaw.seq (T₂ := 12) (R₂ := 0)
    (κ := PMF.pure) (f := coreView x p) hFin (by
      intro y hy
      obtain ⟨z, he, hz, hobs⟩ := hsuf y hy
      exact (ExecRandLaw.of_execWithin he hz).congr_law (congrArg PMF.pure hobs))
  simpa only [activeLayer, Nat.add_zero, PMF.bind_pure] using
    ExecRandLaw.seq_det hPrep hfinish

private theorem initialBanksPost_read (x : Instance) (s y : Data 84) (copies : ℕ)
    (h : InitialBanksPost s y x.states copies x.start.val (fun j => decide (x.start.val = j))) :
    readLayer x.states copies x.states (activeLayout s) y = initialCachedSamples x copies := by
  let layout := activeLayout s
  rw [initialCachedSamples_layout]
  unfold readLayer
  rw [h.total]
  apply congrArg (fun rows : List (StateSamples (Vector Bool x.states))
    => SampleBanks.mk rows.toArray copies)
  apply List.map_congr_left
  intro i hi
  have hil := List.mem_range.mp hi
  have hRate : rateRead layout y i = Rate.one :=
    rateRead_eq Rate.one (h.rate_cells i hil).1 (h.rate_cells i hil).2
  change StateSamples.mk (rateRead layout y i)
    ((List.range copies).map (readBank x.states copies layout y i)).toArray = _
  rw [hRate]
  apply congrArg (StateSamples.mk Rate.one)
  apply Array.ext
  · simp
  · intro r hr _
    have hr' : r < copies := by simpa using hr
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, Array.getElem_replicate]
    let addr := bankAddress layout copies i r
    obtain ⟨hP, hL⟩ := h.bank_record i hil r hr'
    change y.mem addr = _ at hP
    change y.mem (addr + 1) = _ at hL
    change (finishedBankAt x.states layout.cache addr y).map Vector.ofFn = _
    by_cases hStart : i = x.start.val
    · rw [ite_eq_left hStart] at hP hL ⊢
      let row : Fin x.states → Bool := fun j => decide (x.start.val = j.val)
      have hBank : finishedBankAt x.states layout.cache addr y = [row] := by
        apply finishedBankAt_eq (values := [row]) hP hL
        intro j hj
        have hj0 : j = 0 := by simp only [List.length_singleton] at hj; omega
        subst j
        simp only [Nat.add_zero, List.getElem_cons_zero]
        funext q
        change (decide (y.mem (s.regs oldCache + r * x.states + q.val) ≠ 0)) = row q
        rw [h.cache r hr' q.val q.isLt]
        change decide ((row q).toNat ≠ 0) = row q
        cases row q <;> rfl
      rw [hBank]
      rfl
    · rw [ite_eq_right hStart] at hP hL ⊢
      rw [finishedBankAt_eq (values := []) hP hL (fun _ hj => by simp at hj)]
      rfl

private theorem cubic_copies_lt_cap (x : Instance) (p : ℕ) :
    (cubicParameters x p).batchSize * (cubicParameters x p).batches <
      (cubicParameters x p).sampleCap := by
  let copies := (cubicParameters x p).batchSize * (cubicParameters x p).batches
  have hp := cubic_copies_pos x p
  have hcap : (cubicParameters x p).sampleCap = 32 * copies * (1 + x.length * x.states) := by
    change 32 * (cubicParameters x p).batchSize * (cubicParameters x p).batches * _ = _
    unfold copies
    ring
  change 0 < copies at hp
  rw [hcap]
  change copies < _
  exact (show copies < 32 * copies by omega).trans_le (Nat.le_mul_of_pos_right _ (by omega))

private def coreInitSteps (states copies : ℕ) : ℕ :=
  8 * states + 14 * (states * copies) + copies * (12 * states + 10) + 16

private theorem startCore_spec (x : Instance) (p t w : ℕ) (s : Data 84)
  (h : CoreEnvironment x p t w s) :
    ∃ y, ExecWithin w (.seq initialiseBanks startCore) s y
      (coreInitSteps x.states (s.regs replicas)) ∧
      CoreInv x p t w 0 y ∧ y.regs depth = 0 ∧
      y.regs total = s.regs replicas ∧ y.regs oldCount = s.regs replicas ∧
      coreView x p y = some (initialCachedSamples x (s.regs replicas)) ∧
      (∀ a < s.regs arena, y.mem a = s.mem a) ∧
      ∀ i, SettingsRegister i → y.regs i = s.regs i := by
  let copies := s.regs replicas
  let row : ℕ → Bool := fun j => decide (x.start.val = j)
  have hc : copies < (cubicParameters x p).sampleCap := by
    simpa only [copies, h.copies] using cubic_copies_lt_cap x p
  have hSpace := workspaceBounds s x p t h.allocated
  have hl := h.live_before 0 (Nat.zero_le _)
  have hC := h.cache_after.trans (min_le_left ..)
  have hCache := hSpace.oldCache_before_meta
  have hMeta := hSpace.oldMeta_before_rate
  rw [← h.copies] at hMeta
  have hh := Nat.mul_le_mul_right x.states
    (show copies ≤ 3 * (cubicParameters x p).sampleCap by omega)
  have hf := hSpace.rate_before
  have hv := le_max_left (s.regs oldRates) (s.regs newRates)
  have hr (j : ℕ) (hj : j < x.states) : s.mem (s.regs liveTable + j) = (row j).toNat := by
    simpa only [Nat.zero_mul, Nat.add_zero, Instance.reachableAtLength, ← Fin.val_inj, row] using
      h.live 0 (Nat.zero_le _) ⟨j, hj⟩
  obtain ⟨u, hInit, hu⟩ := initialiseBanks_spec s w x.states copies
    x.start.val row h.params.states_eq
    rfl h.params.start_eq x.start.isLt h.params.zero_eq h.params.one_eq
    (h.params.one_eq ▸ h.bounded.1 one) hr (by rw [Nat.zero_mul, Nat.add_zero] at hl; omega)
    (by change copies * x.states ≤ _ at hh; omega) hMeta
    ((h.bounded.1 witnesses).of_le (by omega)) (h.bounded.1 replicas)
  let y := (u.set depth 0).set liveRow (u.regs liveTable)
  have hU (i : Fin 84) (hi : LayerFixed i) (hne : i ≠ oldCount) (hd : i ≠ dest) :
      u.regs i = s.regs i := by
    have hPreserve : ∀ i : Fin 84, LayerFixed i → i ≠ oldCount → i ≠ dest →
        initialiseBanks.Preserves i := by decide +kernel
    exact hInit.regs_eq (hPreserve i hi hne hd)
  have hStart : ExecWithin w startCore u y 2 := by
    unfold startCore
    wram_exec [(hU zero (by decide) (by decide) (by decide)).trans h.params.zero_eq]
  have hY (i : Fin 84) (hi : LayerFixed i) (hc : i ≠ oldCount) (hd : i ≠ depth)
      (hl : i ≠ liveRow) (hDest : i ≠ dest) : y.regs i = s.regs i := by
    simpa only [y, Data.set_regs, Function.update_of_ne hd, Function.update_of_ne hl]
      using hU i hi hc hDest
  have hAlloc : ScratchAllocated y (machineLayout x p t) ∨
      ScratchAllocated y (machineLayout x p t).swapped := by
    have changeLayout (layout : ScratchLayout) (hLayout : ScratchAllocated s layout) :
        ScratchAllocated y layout := by
      cases hLayout
      constructor <;> rwa [hY _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.allocated.imp (changeLayout _) (changeLayout _)
  have hyReg (i : Fin 84) (hi : SettingsRegister i) : y.regs i = s.regs i := by
    apply hY i hi.layerFixed
    all_goals rintro rfl; exact (by decide : ¬SettingsRegister _) hi
  have hFrame (a : ℕ) (ha : a < s.regs arena) : y.mem a = s.mem a :=
    hu.frame a (Or.inl (ha.trans_le hC)) (Or.inl (by omega)) (Or.inl (by omega))
  have hYEnv := h.transfer ((hInit.seq hStart).bounded h.bounded) hAlloc (fun i hi _ => hyReg i hi)
    (fun a ha => hFrame a (ha.trans_le (h.params.arena_eq ▸ Nat.le_add_right ..)))
  have hLayout : activeLayout y = activeLayout s := by
    unfold activeLayout
    rw [hY oldCache (by decide) (by decide) (by decide) (by decide) (by decide),
      hY oldMeta (by decide) (by decide) (by decide) (by decide) (by decide),
      hY oldRates (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hTotal : y.regs total = copies := hu.total
  have hCount : y.regs oldCount = copies := hu.stored
  have hLive : y.regs liveRow = y.regs liveTable + 0 * x.states := by
    rw [Nat.zero_mul, Nat.add_zero]
    rfl
  have hV : ValidCache y (activeLayout y) x.states (y.regs replicas) x.states (y.regs oldCount)
      (rateMultiplierBound x (cubicParameters x p) ^ 0) := by
    rw [hCount, hLayout, hyReg replicas (by decide), pow_zero]
    exact (initialBanksPost_valid s u x copies hu).transport
      ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨y, (hInit.seq hStart).mono (by rfl),
    ⟨hYEnv, hLive, hCount.trans_le hTotal.ge, fun _ => hV⟩, rfl, hTotal, hCount, ?_, hFrame, hyReg⟩
  unfold coreView cappedLayerView
  rw [hLayout, hTotal, ite_eq_left hc, hyReg replicas (by decide)]
  have hRead := initialBanksPost_read x s u copies hu
  exact congrArg some hRead

private theorem skipLayer_spec (x : Instance) (p t w done : ℕ) (s : Data 84)
    (hw : countNFAWordWidth x p t ≤ w) (hd : done < x.length) (hdepth : s.regs depth = done)
    (h : CoreInv x p t w done s) (hcap : ¬s.regs total < (cubicParameters x p).sampleCap) :
    ∃ z, ExecWithin w advanceDepth s z 2 ∧ CoreInv x p t w (done + 1) z ∧
      z.regs depth = done + 1 ∧ z.regs total = s.regs total ∧ z.regs oldCount = s.regs oldCount ∧
      coreView x p z = none ∧ (∀ i, SettingsRegister i → z.regs i = s.regs i) ∧ z.mem = s.mem := by
  let row := s.regs liveTable + (done + 1) * x.states
  let z := (s.set depth (done + 1)).set liveRow row
  have hD : Fits w (done + 1) := (input_lengthParameter_fits hw).of_le (Nat.succ_le_of_lt hd)
  have hR : Fits w row := (h.env.bounded.1 arena).of_le
    ((Nat.le_add_right _ _).trans (h.env.live_before (done + 1) (by omega)))
  have he : s.regs liveRow + x.states = row := by
    rw [h.live_eq]
    dsimp only [row]
    rw [Nat.add_mul, one_mul, Nat.add_assoc]
  have hExec : ExecWithin w advanceDepth s z 2 := by
    unfold advanceDepth
    wram_exec [hdepth, h.env.params.one_eq, h.env.params.states_eq, he, hD, hR]
  have hReg (i) (hi : i ≠ depth) (hj : i ≠ liveRow) : z.regs i = s.regs i :=
    hExec.regs_eq (advanceDepth_preserves hi hj)
  have hZ (i) (hi : SettingsRegister i) : z.regs i = s.regs i := by
    apply hReg i
    all_goals rintro rfl; exact (by decide : ¬SettingsRegister _) hi
  have hAlloc : ScratchAllocated z (machineLayout x p t) ∨
      ScratchAllocated z (machineLayout x p t).swapped := by
    have hh (l : ScratchLayout) (hL : ScratchAllocated s l) : ScratchAllocated z l := by
      cases hL
      constructor <;> rwa [hReg _ (by decide) (by decide)]
    exact h.env.allocated.imp (hh _) (hh _)
  have hT : z.regs total = s.regs total := rfl
  have hO : z.regs oldCount = s.regs oldCount := rfl
  have hView : coreView x p z = none := by
    simp only [coreView, cappedLayerView, hT, ite_eq_right hcap]
  refine ⟨z, hExec, ⟨h.env.transfer (hExec.bounded h.env.bounded) hAlloc (fun i hi _ => hZ i hi)
    (fun _ _ => rfl),
    ?_, hO ▸ hT ▸ h.old_le, fun ha => (hcap (hT ▸ ha)).elim⟩,
    rfl, hT, hO, hView, hZ, rfl⟩
  rw [hZ liveTable (by decide)]
  rfl

private theorem cachedCore_loop (x : Instance) (p t w : ℕ) (s : Data 84)
    (hw : countNFAWordWidth x p t ≤ w) (h : CoreInv x p t w 0 s) (hdepth : s.regs depth = 0)
    (htotal : s.regs total = s.regs replicas) (hcount : s.regs oldCount = s.regs replicas) :
    let params := cubicParameters x p
    let T := 320 * params.sampleCap * x.states ^ 2
    ExecRandLaw w (.loop (.lt depth n) stepCore) s
      (fun z => CoreInv x p t w x.length z ∧
        (∀ a < s.regs arena, z.mem a = s.mem a) ∧
        ∀ i, SettingsRegister i → z.regs i = s.regs i)
      (T + 2) T (coreView x p)
      (ProbComp.eval ((List.range x.length).foldlM (sampleCachedLayer x params)
        (coreView x p s))) := by
  let params := cubicParameters x p
  let copies := params.batchSize * params.batches
  let pot (d : ℕ) (u : Data 84) :=
    corePotential x.states copies x.length params.sampleCap d (u.regs total) (u.regs oldCount)
  let I (d : ℕ) (u : Data 84) := CoreInv x p t w d u ∧
    (∀ a < s.regs arena, u.mem a = s.mem a) ∧ ∀ i, SettingsRegister i → u.regs i = s.regs i
  let kernel (acc : Option (SampleBanks (Vector Bool x.states))) (d : ℕ) :=
    ProbComp.eval (sampleCachedLayer x params acc d)
  have hBody (d : ℕ) (hd : d < x.length) (u : Data 84) (hi : u.regs depth = d) (hu : I d u) :
      ∃ steps calls, ExecRandLaw w stepCore u
        (fun z => I (d + 1) z ∧ z.regs depth = d + 1 ∧
          steps + 2 + pot (d + 1) z ≤ pot d u ∧ calls + pot (d + 1) z ≤ pot d u)
        steps calls (coreView x p) (kernel (coreView x p u) d) := by
    have hm := x.start.isLt.pos
    have hc := cubic_copies_pos x p
    have hArena := hu.2.2 arena (by decide)
    by_cases hlt : u.regs total < params.sampleCap
    · have hcond : (Cond.lt total cap).Holds u := by
        simpa only [Cond.holds_lt, hu.1.env.params.cap_eq] using hlt
      have hx := ExecRandLaw.branch_pos (neg := advanceDepth) hcond
        (activeLayer_law x p t w d u hw hd hi hu.1 hlt)
      let budget := layerBudget x.states copies (u.regs oldCount)
      let calls := x.states * (4 * u.regs oldCount)
      have hB := layerInstructionBudget_le x.states copies (u.regs oldCount) hm hc
      have hCopies : u.regs replicas = copies := hu.1.env.copies
      have hCalls : calls ≤ budget := by
        have hle₀ : x.states ≤ x.states ^ 2 := by
          rw [pow_two]
          exact Nat.le_mul_of_pos_right _ hm
        have hle := Nat.mul_le_mul_right (4 * u.regs oldCount) hle₀
        calc
          _ ≤ x.states ^ 2 * (4 * u.regs oldCount) := hle
          _ = 4 * (x.states ^ 2 * u.regs oldCount) := by ring
          _ ≤ 256 * (x.states ^ 2 * u.regs oldCount) := Nat.mul_le_mul_right _ (by decide)
          _ ≤ budget := by unfold budget layerBudget; rw [Nat.mul_assoc 256]; omega
      refine ⟨budget - 2, calls, ?_⟩
      refine hx.mono (fun z ⟨hz, hzD, hzT, hzM, hzR⟩ => ?_) ?_ le_rfl
      · have hb := corePotential_step x.states copies x.length params.sampleCap d
          (u.regs total) (u.regs oldCount) (z.regs oldCount) hd hlt
        change budget + corePotential x.states copies x.length params.sampleCap (d + 1)
          (u.regs total + z.regs oldCount) (z.regs oldCount) ≤ pot d u at hb
        rw [← hzT] at hb
        refine ⟨⟨hz, ?_, ?_⟩, hzD, ?_, ?_⟩
        · intro a ha
          rw [hzM a (hArena.symm ▸ ha)]
          exact hu.2.1 a ha
        · intro i hreg
          exact (hzR i hreg).trans (hu.2.2 i hreg)
        · change budget + pot (d + 1) z ≤ pot d u at hb
          omega
        · change budget + pot (d + 1) z ≤ pot d u at hb
          omega
      · rw [hCopies]
        change _ ≤ layerBudget x.states copies (u.regs oldCount) - 2
        omega
    · have hcond : ¬(Cond.lt total cap).Holds u := by
        simpa only [Cond.holds_lt, hu.1.env.params.cap_eq] using hlt
      obtain ⟨z, he, hz, hzI, hzT, hzC, hzV, hzR, hzM⟩ :=
        skipLayer_spec x p t w d u hw hd hi hu.1 hlt
      have hobs : coreView x p u = none := by
        unfold coreView cappedLayerView
        exact ite_eq_right hlt
      have hK : kernel (coreView x p u) d = PMF.pure (coreView x p z) := by
        simp only [kernel, hobs, hzV, sampleCachedLayer_none, ProbComp.eval_pure]
      have hStep := corePotential_after_abort x.states copies x.length params.sampleCap d
        (u.regs total) (u.regs oldCount) hd
      have hl : 6 ≤ 2048 * x.states ^ 2 * copies := by
        have hh : 1 ≤ x.states ^ 2 * copies := Nat.mul_pos (Nat.pow_pos hm) hc
        rw [Nat.mul_assoc]
        omega
      refine ⟨4, 0, (ExecRandLaw.branch_neg (pos := activeLayer) hcond
        (ExecRandLaw.of_execWithin he ?_)).congr_law hK.symm⟩
      refine ⟨⟨hz, ?_, fun i hh => (hzR i hh).trans (hu.2.2 i hh)⟩, hzI, ?_, ?_⟩
      · simpa only [hzM] using hu.2.1
      · simp only [pot, hzT, hzC]
        omega
      · simp only [pot, hzT, hzC]
        omega
  have hLoop := ExecRandLaw.loop_range_potential I (coreView x p) kernel pot pot
    (fun _ _ h => h.1.env.params.length_eq) hBody (first := 0) (count := x.length)
    (Nat.zero_add _) hdepth (show I 0 s from ⟨h, fun _ _ => rfl, fun _ _ => rfl⟩)
  have hPot : pot 0 s ≤ 320 * params.sampleCap * x.states ^ 2 := by
    simpa only [pot, htotal, hcount, h.env.copies] using cubicCorePotential_le x p
  have hEval (indices : List ℕ) (initial : Option (SampleBanks (Vector Bool x.states))) :
      indices.foldlM kernel initial =
        ProbComp.eval (indices.foldlM (sampleCachedLayer x params) initial) := by
    induction indices generalizing initial with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.foldlM_cons, kernel, ProbComp.eval_bind]
      congr 1
      funext value
      exact ih value
  have hL : (List.range' 0 x.length).foldlM kernel (coreView x p s) =
      (ProbComp.eval ((List.range x.length).foldlM (sampleCachedLayer x params)
        (coreView x p s))) := by
    rw [← List.range_eq_range', hEval]
  exact (hLoop.congr_law hL).mono (fun _ h => h.1) (Nat.add_le_add_right hPot _) hPot

private def finalRateView (x : Instance) (last : Option (SampleBanks (Vector Bool x.states))) :
    Option Rate :=
  last.map fun samples => (samples.rows[x.accept.val]?.map StateSamples.rate).getD Rate.one

private theorem readCoreResult_spec (x : Instance) (p t w : ℕ) (s : Data 84)
    (h : CoreInv x p t w x.length s) :
    ∃ y, ExecWithin w readCoreResult s y 6 ∧ rawCoreRate y = finalRateView x (coreView x p s) ∧
      y.regs arg0 = ((rawCoreRate y).map Rate.num).getD 0 ∧
      y.regs arg1 = ((rawCoreRate y).map Rate.den).getD 0 ∧
      y.mem = s.mem := by
  let params := cubicParameters x p
  let addr := s.regs oldRates + 2 * x.accept.val
  let rate := rateRead (activeLayout s) s x.accept.val
  have hCap := h.env.params.cap_eq
  by_cases ht : s.regs total < params.sampleCap
  · have hValid := h.valid ht
    obtain ⟨hN, hD⟩ := hValid.rate_matches x.accept.val x.accept.isLt
    have ha := x.accept.isLt
    have hW := (workspaceBounds s x p t h.env.allocated).rate_before
    have hw := le_max_left (s.regs oldRates) (s.regs newRates)
    have hFit : Fits w (addr + 1) := (h.env.bounded.1 witnesses).of_le (by unfold addr; omega)
    have hFit₀ : Fits w addr := hFit.of_le (Nat.le_succ _)
    have hFit₂ : Fits w (2 * x.accept.val) := hFit₀.of_le (Nat.le_add_left _ _)
    have hView : finalRateView x (coreView x p s) = some rate := by
      unfold coreView cappedLayerView finalRateView
      rw [ite_eq_left ht]
      simp only [Option.map_some, readLayer_rows _ _ _ _ _ _ x.accept.isLt, Option.getD_some,
        readState, rate]
    have hParse : parseRate rate.num rate.den = some rate := by
      have hValid : 0 < rate.num ∧ rate.num ≤ rate.den := ⟨rate.num_pos, rate.num_le_den⟩
      simp only [parseRate, dite_eq_left hValid]
    change s.mem addr = rate.num at hN
    change s.mem (addr + 1) = rate.den at hD
    have he : x.accept.val + x.accept.val = 2 * x.accept.val := by omega
    apply WP.exists_execWithin
    unfold readCoreResult
    wram_exec [ht, hCap, h.env.params.accept_eq, h.env.params.one_eq, he, addr, hN, hD,
      hFit, hFit₀, hFit₂, h.env.bounded.2]
    wram_simp [rawCoreRate, hParse, hView, Option.map_some, Option.getD_some]
  · have hView : finalRateView x (coreView x p s) = none := by
      have hView : coreView x p s = none := by
        unfold coreView cappedLayerView
        exact ite_eq_right ht
      simp only [finalRateView, hView, Option.map_none]
    apply WP.exists_execWithin
    unfold readCoreResult
    wram_exec [ht, hCap, h.env.params.zero_eq]
    wram_simp [rawCoreRate, parseRate, hView, dite_false, Option.map_none, Option.getD_none]

private def coreSteps (x : Instance) (p : ℕ) : ℕ :=
  400 * (cubicParameters x p).sampleCap * x.states ^ 2

private theorem coreInitSteps_le (x : Instance) (p : ℕ) :
    coreInitSteps x.states ((cubicParameters x p).batchSize * (cubicParameters x p).batches) + 8 ≤
      80 * (cubicParameters x p).sampleCap * x.states ^ 2 := by
  let params := cubicParameters x p
  let r := params.batchSize * params.batches
  let c := params.sampleCap
  let m := x.states
  have hm : 0 < m := x.start.isLt.pos
  have hr : 0 < r := cubic_copies_pos x p
  have hc : r ≤ c := (cubic_copies_lt_cap x p).le
  have hms : m ≤ m ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hm
  have h₀ : 1 ≤ c * m ^ 2 := Nat.mul_pos (hr.trans_le hc) (Nat.pow_pos hm)
  have h₁ : r ≤ c * m ^ 2 := hc.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hm))
  have h₂ : m ≤ c * m ^ 2 := hms.trans (Nat.le_mul_of_pos_left _ (hr.trans_le hc))
  have h₃ : m * r ≤ c * m ^ 2 := by
    rw [Nat.mul_comm m r]
    exact Nat.mul_le_mul hc hms
  unfold coreInitSteps
  change 8 * m + 14 * (m * r) + r * (12 * m + 10) + 16 + 8 ≤ 80 * c * m ^ 2
  rw [show r * (12 * m + 10) = 12 * (m * r) + 10 * r by ring, Nat.mul_assoc 80]
  omega

private theorem executeCore_law (x : Instance) (p t w : ℕ) (s : Data 84)
    (hw : countNFAWordWidth x p t ≤ w) (hlive : x.reachableAtLength x.length x.accept = true)
    (h : CoreEnvironment x p t w s) :
    ExecRandLaw w executeCore s (fun y => CoreRunPost s y ∧
      CoreEnvironment x p t w y) (coreSteps x p) (coreSteps x p)
      rawCoreRate (ProbComp.eval (runCachedCoreRate x (cubicParameters x p))) := by
  let params := cubicParameters x p
  let μ := ProbComp.eval (runCachedCoreRate x params)
  let T := 320 * params.sampleCap * x.states ^ 2
  obtain ⟨u, hInit, hu, huD, huT, huC, huView, huMem, huReg⟩ := startCore_spec x p t w s h
  have hL := cachedCore_loop x p t w u hw hu huD
    ((huReg replicas (by decide)).symm ▸ huT) ((huReg replicas (by decide)).symm ▸ huC)
  have hFin := ExecRandLaw.seq (T₂ := 6) (R₂ := 0)
    (κ := fun last => PMF.pure (finalRateView x last)) (f := rawCoreRate)
    (Q := fun y => CoreRunPost s y ∧ CoreEnvironment x p t w y) hL (by
      intro y ⟨hy, hyM, hyR⟩
      obtain ⟨z, he, hzRate, hzNum, hzDen, hzMem⟩ := readCoreResult_spec x p t w y hy
      have hzReg (i : Fin 84) (hi : SettingsRegister i) : z.regs i = y.regs i := by
        apply he.regs_eq
        have hpres : ∀ i : Fin 84, SettingsRegister i → readCoreResult.Preserves i := by
          decide +kernel
        exact hpres i hi
      have hArena := huReg arena (by decide)
      have hEarly (a) (ha : a < s.regs arena) : z.mem a = s.mem a := by
        rw [hzMem, hyM a (hArena.symm ▸ ha), huMem a ha]
      have hzEnv : CoreEnvironment x p t w z := by
        have hAlloc : ScratchAllocated z (machineLayout x p t) ∨
            ScratchAllocated z (machineLayout x p t).swapped := by
          have transf (layout : ScratchLayout) (hL : ScratchAllocated y layout) :
              ScratchAllocated z layout := by
            cases hL
            constructor
            all_goals rwa [he.regs_eq (show readCoreResult.Preserves _ by decide)]
          exact hy.env.allocated.imp (transf _) (transf _)
        exact hy.env.transfer (he.bounded hy.env.bounded) hAlloc (fun i hi _ => hzReg i hi)
          (fun a _ => congrFun hzMem a)
      have hs' (i) (hi : SettingsRegister i) :=
        (hzReg i hi).trans ((hyR i hi).trans (huReg i hi))
      have hz : CoreRunPost s z :=
        ⟨hs' run (by decide), hs' keys (by decide), hs' one (by decide), hs' keyBase (by decide),
          hzNum, hzDen, hEarly⟩
      exact (ExecRandLaw.of_execWithin he ⟨hz, hzEnv⟩).congr_law (congrArg PMF.pure hzRate))
  have hLaw :
      (ProbComp.eval ((List.range x.length).foldlM (sampleCachedLayer x params)
        (coreView x p u))).bind
        (fun last => PMF.pure (finalRateView x last)) = μ := by
    unfold μ
    rw [runCachedCoreRate_of_live x params hlive, ProbComp.eval_map]
    change PMF.map (finalRateView x)
      (ProbComp.eval ((List.range x.length).foldlM (sampleCachedLayer x params)
        (coreView x p u))) = _
    rw [huView, h.copies]
    have hh : (initialCachedSamples x (params.batchSize * params.batches)).total =
        params.batchSize * params.batches := by rw [initialCachedSamples_layout]
    have hc : params.batchSize * params.batches < params.sampleCap := cubic_copies_lt_cap x p
    dsimp only
    rw [hh, ite_eq_left hc]
    rfl
  have hSeq := ExecRandLaw.seq_det hInit (hFin.congr_law hLaw)
  have hInitBound := coreInitSteps_le x p
  refine hSeq.mono (fun _ hz => hz) ?_ ?_
  · change coreInitSteps x.states (s.regs replicas) + (T + 2 + 6) ≤ coreSteps x p
    rw [h.copies]
    unfold coreSteps
    dsimp only [T, params]
    rw [Nat.mul_assoc 400, Nat.mul_assoc 320, Nat.mul_assoc 80] at *
    omega
  · change T + 0 ≤ coreSteps x p
    rw [Nat.add_zero]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 320 ≤ 400))

private theorem keyWidth_fits (x : Instance) (p t w : ℕ)
    (hw : countNFAWordWidth x p t ≤ w) :
    let k := estimateKeyWidth x (cubicParameters x p)
    Fits w (2 ^ (5 * k)) ∧ Fits w (5 * k) ∧ Fits w 5 := by
  let k := estimateKeyWidth x (cubicParameters x p)
  have hk : 1 ≤ k := by unfold k estimateKeyWidth; omega
  have h := (le_max_left (5 * k + 2) _).trans hw
  have hpow : Fits w (2 ^ (5 * k)) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  exact ⟨hpow, hpow.of_le Nat.lt_two_pow_self.le, hpow.of_le (by
    exact (by omega : 5 ≤ 5 * k).trans Nat.lt_two_pow_self.le)⟩

private def keyPrefix (base count : ℕ) (s : Data 84) : List ℕ :=
  (List.range count).map fun i => s.mem (base + i)

private theorem keyPrefix_eq {base count : ℕ} {s : Data 84} {xs : List ℕ}
    (h : Block.HoldsList base xs s.mem) (hLen : xs.length = count)
      : keyPrefix base count s = xs := by
  apply List.ext_getElem
  · simpa only [keyPrefix, List.length_map, List.length_range] using hLen.symm
  · intro j hj hj'
    simp only [keyPrefix, List.getElem_map, List.getElem_range]
    exact h.get j hj'

private abbrev RateFits (base : ℕ) (rate : Option Rate) : Prop :=
  ∀ q ∈ rate, q.num < base ∧ q.den < base

private structure RepeatInv (x : Instance) (p t w idx : ℕ) (s : Data 84) : Prop where
  env : CoreEnvironment x p t w s
  keys : ∃ rates : List (Option Rate), rates.length = idx ∧
    (∀ q ∈ rates, RateFits (2 ^ estimateKeyWidth x (cubicParameters x p)) q) ∧
    Block.HoldsList (keyAddress x)
      (rates.map (estimateKey (2 ^ estimateKeyWidth x (cubicParameters x p)))) s.mem

private theorem executeAndSave_law (x : Instance) (p t w idx : ℕ) (s : Data 84)
    (hw : countNFAWordWidth x p t ≤ w)
    (hlive : x.reachableAtLength x.length x.accept = true)
    (hi : idx < 8 * t + 1) (hidx : s.regs run = idx) (h : RepeatInv x p t w idx s) :
    let base := 2 ^ estimateKeyWidth x (cubicParameters x p)
    let obs := fun y : Data 84 => keyPrefix (keyAddress x) (y.regs run) y
    ExecRandLaw w executeAndSave s (fun y => RepeatInv x p t w (idx + 1) y ∧ y.regs run = idx + 1)
      (coreSteps x p + 16) (coreSteps x p) obs
      ((ProbComp.eval (runCachedCoreRate x (cubicParameters x p))).map
        (fun rate => obs s ++ [estimateKey base rate])) := by
  let params := cubicParameters x p
  let base := 2 ^ estimateKeyWidth x params
  let addr := keyAddress x
  let slot := addr + idx
  let obs := fun y : Data 84 => keyPrefix addr (y.regs run) y
  let transform (rate : Option Rate) := obs s ++ [estimateKey base rate]
  have hFit : Fits w (addr + 2 * (8 * t + 1)) := h.env.params.arena_eq ▸ h.env.bounded.1 arena
  have hAddr : Fits w slot := hFit.of_le (by unfold slot; omega)
  have hIdx : Fits w (idx + 1) := hFit.of_le (by omega)
  have hp := (keyWidth_fits x p t w hw).1
  have hPack : Fits w (base ^ 5) := by simpa only [base, ← pow_mul, Nat.mul_comm 5] using hp
  let P (y : Data 84) := RepeatInv x p t w (idx + 1) y ∧ y.regs run = idx + 1
  have hExec := ExecRandLaw.seq (T₂ := 16) (R₂ := 0) (Q := P)
    (κ := fun rate => PMF.pure (transform rate)) (f := obs)
    (executeCore_law x p t w s hw hlive h.env).withSupport (by
      intro y ⟨⟨hy, hyEnv⟩, hSupp⟩
      have hR : RateFits base (rawCoreRate y) := by
        intro q hq
        have hsome : rawCoreRate y = some q := hq
        rw [hsome, eval_runCachedCoreRate] at hSupp
        exact runCoreRate_fits_key x params hSupp
      obtain ⟨z, he, hzRun, hzMem⟩ := saveRawKey_spec y w base addr idx (rawCoreRate y)
        (hy.base_eq.trans h.env.params.keyBase_eq) (hy.keys_eq.trans h.env.params.keys_eq)
        (hy.run_eq.trans hidx) (hy.one_eq.trans h.env.params.one_eq)
        hy.read_num hy.read_den (Nat.two_pow_pos _) hR hPack hAddr hIdx
      obtain ⟨rs, hLen, hRates, hCells⟩ := h.keys
      have hYSame : Block.HoldsList addr (rs.map (estimateKey base)) y.mem :=
        hCells.frame fun a _ ha => hy.preserves_keys a (by
          simp only [List.length_map, hLen] at ha
          rw [h.env.params.arena_eq]
          change a < addr + 2 * (8 * t + 1)
          omega)
      have hStore : Block.HoldsList addr ((rs ++ [rawCoreRate y]).map (estimateKey base))
        z.mem := by
        rw [List.map_append, List.map_singleton, hzMem]
        have hh := hYSame.append_one (estimateKey base (rawCoreRate y))
        rwa [List.length_map, hLen] at hh
      have hFixed (i : Fin 84) (hi : SettingsRegister i) : i ≠ run → z.regs i = y.regs i := by
        have hKeep : ∀ i : Fin 84, SettingsRegister i → i ≠ run → saveRawKey.Preserves i := by
          decide +kernel
        exact fun hn => he.regs_eq (hKeep i hi hn)
      have hAlloc : ScratchAllocated z (machineLayout x p t) ∨
          ScratchAllocated z (machineLayout x p t).swapped := by
        have hTrans (lay : ScratchLayout) (hLay : ScratchAllocated y lay)
          : ScratchAllocated z lay := by
          cases hLay
          constructor
          all_goals rwa [he.regs_eq (show saveRawKey.Preserves _ by decide)]
        exact hyEnv.allocated.imp (hTrans _) (hTrans _)
      have hEnv := hyEnv.transfer (he.bounded hyEnv.bounded) hAlloc hFixed (fun a ha => by
        rw [hzMem, Function.update_of_ne (show a ≠ addr + idx by
          change a < addr at ha
          omega)])
      have hzI : P z := ⟨⟨hEnv, rs ++ [rawCoreRate y], by simp [hLen],
        fun q hq => by
          rcases List.mem_append.mp hq with hq | hq
          · exact hRates q hq
          · rw [List.mem_singleton.mp hq]
            exact hR, hStore⟩, hzRun⟩
      have hObs : obs z = transform (rawCoreRate y) := by
        unfold transform
        have hSrc : obs s = rs.map (estimateKey base) :=
          keyPrefix_eq hCells (by simp [hLen, hidx])
        rw [hSrc]
        unfold obs
        rw [keyPrefix_eq hStore (by simp [hzRun, hLen]), List.map_append, List.map_singleton]
      exact (ExecRandLaw.of_execWithin he hzI).congr_law (congrArg PMF.pure hObs))
  change ExecRandLaw w (.seq executeCore saveRawKey) s P _ _ obs _
  simpa only [Nat.add_zero, PMF.map, Function.comp_def] using hExec

private theorem foldKeys_eq_mapM {α β : Type} (ids : List α) (μ : PMF β) (key : β → ℕ)
    (acc : List ℕ) :
    ids.foldlM (fun acc _ => μ.map fun x => acc ++ [key x]) acc =
      (ids.mapM fun _ => μ).map (fun vals => acc ++ vals.map key) := by
  induction ids generalizing acc with
  | nil =>
    change PMF.pure acc = (PMF.pure []).map _
    rw [PMF.pure_map, List.map_nil, List.append_nil]
  | cons i ids ih =>
    simp only [List.foldlM_cons, List.mapM_cons, ih]
    let tail := ids.mapM fun _ => μ
    change (μ.map (fun x => acc ++ [key x])).bind
      (fun start => tail.map (fun vals => start ++ vals.map key)) =
        (μ.bind (fun x => tail.bind (fun vals => PMF.pure (x :: vals)))).map _
    have hBind (x : β) : tail.bind (fun vals => PMF.pure (x :: vals)) = tail.map (x :: ·) := rfl
    simp only [PMF.bind_map, PMF.map_bind, hBind, PMF.map_comp, Function.comp_def,
      List.append_assoc, List.singleton_append, List.map_cons]

private def decodedMedian (base : ℕ) (keys : List ℕ) : ℚ :=
  ((keys.map (decodeEstimate base)).mergeSort
    (fun a b => decide (a ≤ b)))[keys.length / 2]?.getD 0

private theorem decodedMedian_keys {base : ℕ} (rs : List (Option Rate))
    (h : ∀ r ∈ rs, RateFits base r) :
    decodedMedian base (rs.map (estimateKey base)) =
      ((rs.map estimateValue).mergeSort (fun a b => decide (a ≤ b)))[rs.length / 2]?.getD 0 := by
  have he : (rs.map (estimateKey base)).map (decodeEstimate base) = rs.map estimateValue := by
    rw [List.map_map]
    exact List.map_congr_left fun r hr => decode_estimateKey r (h r hr)
  simp only [decodedMedian, he, List.length_map]

private def repeatSteps (x : Instance) (p t : ℕ) : ℕ :=
  (8 * t + 1) * (coreSteps x p + 18) + 3 +
    (Cslib.Algorithms.WordRAM.RadixSort.timeBound (8 * t + 1)
      (5 * estimateKeyWidth x (cubicParameters x p)) + 9)

private theorem repeatCores_law (x : Instance) (p t w : ℕ) (s : Data 84)
    (hw : countNFAWordWidth x p t ≤ w) (hlive : x.reachableAtLength x.length x.accept = true)
    (h : CoreEnvironment x p t w s) :
    let base := 2 ^ estimateKeyWidth x (cubicParameters x p)
    ExecRandLaw w repeatCores s (fun _ => True) (repeatSteps x p t) ((8 * t + 1) * coreSteps x p)
      (fun y => decodeEstimate base (y.regs arg10))
      (ProbComp.eval (estimateCapped x p t)) := by
  let params := cubicParameters x p
  let base := 2 ^ estimateKeyWidth x params
  let repetitions := 8 * t + 1
  let obs := fun y : Data 84 => keyPrefix (keyAddress x) (y.regs run) y
  let μ := ProbComp.eval (runCachedCoreRate x params)
  let κ := fun (acc : List ℕ) (_ : ℕ) => μ.map fun a => acc ++ [estimateKey base a]
  let u := s.set run 0
  have hu : ExecWithin (B := .standard) w (.op (.copy run zero)) s u 1 := by
    simpa only [h.params.zero_eq] using (ExecWithin.copy (B := .standard) (x := s)
      (w := w) (d := run) (s := zero))
  have hFrame (i) (hi : i ≠ run) : u.regs i = s.regs i := Function.update_of_ne hi ..
  have hAlloc : ScratchAllocated u (machineLayout x p t) ∨
      ScratchAllocated u (machineLayout x p t).swapped := by
    have ha (l : ScratchLayout) (hL : ScratchAllocated s l) : ScratchAllocated u l := by
      cases hL
      constructor <;> rwa [hFrame _ (by decide)]
    exact h.allocated.imp (ha _) (ha _)
  have hSeed : RepeatInv x p t w 0 u :=
    ⟨h.transfer (hu.bounded h.bounded) hAlloc (fun i _ => hFrame i) (fun _ _ => rfl),
      [], rfl, nofun, Block.holdsList_nil _ _⟩
  have hc : u.regs run = 0 := rfl
  have hLoop := ExecRandLaw.loop_range (RepeatInv x p t w) obs κ
    (fun _ => coreSteps x p + 16) (fun _ => coreSteps x p)
    (fun _ _ h => h.env.params.runs_eq)
    (fun i hi y hyI hy => executeAndSave_law x p t w i y hw hlive hi hyI hy)
    (first := 0) (count := repetitions) (Nat.zero_add _) hc hSeed
  let draws := ProbComp.eval ((List.range repetitions).mapM fun _ => runCachedCoreRate x params)
  have hLaw : (List.range' 0 repetitions).foldlM κ (obs u) =
      draws.map (List.map (estimateKey base)) := by
    have hObs : obs u = [] := rfl
    rw [hObs, ← List.range_eq_range']
    unfold κ draws
    rw [foldKeys_eq_mapM, eval_mapM_eq]
    rfl
  let selection := Cslib.Algorithms.WordRAM.RadixSort.timeBound repetitions
    (5 * estimateKeyWidth x params) + 9
  let f := fun y : Data 84 => decodeEstimate base (y.regs arg10)
  have hEnd := ExecRandLaw.seq (T₂ := selection) (R₂ := 0)
    (Q := fun _ => True) (f := f) (κ := fun keys => PMF.pure (decodedMedian base keys))
    (hLoop.congr_law hLaw) (by
      intro y ⟨hy, hyRun⟩
      obtain ⟨rs, hLen, hRates, hCells⟩ := hy.keys
      obtain ⟨hPow, hWidth, hFive⟩ := keyWidth_fits x p t w hw
      have hFit : Fits w (keyAddress x + 2 * rs.length) := by
        rw [hLen, ← hy.env.params.arena_eq]
        exact hy.env.bounded.1 arena
      have hne : 0 < rs.length := hLen.symm ▸ Nat.succ_pos _
      obtain ⟨z, he, hv, _⟩ := selectEstimate_spec rs y w (keyAddress x)
        (estimateKeyWidth x params) hne (hy.env.params.runs_eq.trans hLen.symm)
        hy.env.params.keys_eq hy.env.params.keyWidth_eq hCells hRates hPow hFit hWidth
        (hFive.of_le (by decide)) hFive
      have hCost : ExecWithin w selectEstimate y z selection := by
        simpa only [selection, hLen] using he
      have hOut : f z = decodedMedian base (obs y) := by
        unfold f obs
        rw [keyPrefix_eq hCells (by simp [hLen, hyRun]), decodedMedian_keys _ hRates]
        exact hv
      exact (ExecRandLaw.of_execWithin hCost True.intro).congr_law (congrArg PMF.pure hOut))
  have hEst : (draws.map (List.map (estimateKey base))).bind
    (fun a => PMF.pure (decodedMedian base a)) =
      ProbComp.eval (estimateCapped x p t) := by
    rw [estimateCapped, estimate_from_rates, ProbComp.eval_map, PMF.bind_map]
    have hDraw : draws =
      ProbComp.eval ((List.range repetitions).mapM fun _ => runCoreRate x params) := by
      simp only [draws, eval_mapM_eq, Function.comp_def, eval_runCachedCoreRate]
    rw [← hDraw]
    change draws.map (fun ls => decodedMedian base (ls.map (estimateKey base))) = _
    apply Probability.PMF.map_congr_on_support
    intro rates hrs
    rw [decodedMedian_keys]
    · dsimp only
      rw [List.length_map]
      rfl
    · have hRel := (ProbComp.mem_support_mapM_iff _ _ _).mp hrs
      intro rate hr q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      have hi' : i < (List.range repetitions).length := by
        have := hRel.length_eq
        omega
      have hSupport := hRel.get hi' hi
      simp only [List.get_eq_getElem, eval_runCachedCoreRate] at hSupport
      have hq' : rates[i] = some q := hq
      rw [hq'] at hSupport
      exact runCoreRate_fits_key x params hSupport
  have hAll := ExecRandLaw.seq_det hu (hEnd.congr_law hEst)
  refine hAll.mono (fun _ h => h) ?_ ?_
  · simp [repeatSteps, selection, repetitions, params, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm, show (2 + (16 + coreSteps x p)) = 18 + coreSteps x p by omega]
    omega
  · simp [repetitions]

private theorem inputFits (x : Instance) (p t w : ℕ) (hw : countNFAWordWidth x p t ≤ w) :
    InputFits w (countNFAInput x p t) := by
  have hk : Fits w (keyAddress x) := (scratch_fits x p t w hw).of_le
    ((scratch_after_live x p t).trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)))
  let scale := p + t + x.length + x.states + (cubicParameters x p).sampleCap +
    rateMultiplierBound x (cubicParameters x p) + estimateKeyWidth x (cubicParameters x p) + 1
  have hparam (v : ℕ) (hv : v ≤ scale) : Fits w v :=
    smallValue_fits x p t v w hw (hv.trans
      ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (by decide))))
  have hm : Fits w x.states := hparam _ (by unfold scale; omega)
  refine ⟨hk.of_le ?_, ?_⟩
  · simp only [countNFAInput, List.length_append, length_columnWords,
    List.length_cons, List.length_nil]
    unfold keyAddress
    rw [show 2 * x.states * x.states = 2 * (x.states * x.states) by ring]
    omega
  · intro v hv
    simp only [countNFAInput, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((rfl | rfl | rfl | rfl | rfl | rfl) | hv) | hv
    · exact hm
    · exact input_lengthParameter_fits hw
    · exact hm.of_le x.start.isLt.le
    · exact hm.of_le x.accept.isLt.le
    · exact hparam _ (by unfold scale; omega)
    · exact hparam _ (by unfold scale; omega)
    all_goals
      obtain ⟨_, _, hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hv
      rw [← hi]
      split
      · exact hm.of_le x.start.isLt.pos
      · exact fits_zero _

private theorem readLiveFlag_spec (x : Instance) (p t w : ℕ) (s : Data 84)
    (h : CoreEnvironment x p t w s) (hLive : x.reachableAtLength x.length x.accept = true) :
    ∃ y, ExecWithin w readLiveFlag s y 4 ∧ CoreEnvironment x p t w y ∧
      ¬(Cond.eq flag zero).Holds y := by
  let a := s.regs liveTable + x.length * x.states + x.accept.val
  have ha := x.accept.isLt
  have hFit : Fits w a := (h.bounded.1 arena).of_le (by
    have hh := h.live_before x.length le_rfl
    change s.regs liveTable + x.length * x.states + x.accept.val ≤ s.regs arena
    omega)
  have hMem : s.mem a = 1 := by
    simpa only [a, hLive, Bool.toNat_true] using h.live _ le_rfl x.accept
  let y := (((s.set tmp (x.length * x.states)).set addr
    (s.regs liveTable + x.length * x.states)).set addr a).set flag 1
  have hIns : ExecWithin w readLiveFlag s y 4 := by
    unfold readLiveFlag
    wram_exec (disch := exact hFit.of_le (by unfold a; omega))
      [h.params.length_eq, h.params.states_eq, h.params.accept_eq, a, hMem, h.bounded.2]
  have hRegs (i : Fin 84) (hi : SettingsRegister i) : y.regs i = s.regs i := by
    have hPres : ∀ i : Fin 84, SettingsRegister i → readLiveFlag.Preserves i := by decide +kernel
    exact hIns.regs_eq (hPres i hi)
  have hAlloc : ScratchAllocated y (machineLayout x p t) ∨
      ScratchAllocated y (machineLayout x p t).swapped := by
    have hFrame (layout : ScratchLayout) (hA : ScratchAllocated s layout) :
        ScratchAllocated y layout := by
      cases hA
      constructor <;> rwa [hIns.regs_eq (show readLiveFlag.Preserves _ by decide)]
    exact h.allocated.imp (hFrame _) (hFrame _)
  have hEnv := h.transfer (hIns.bounded h.bounded) hAlloc (fun i hi _ => hRegs i hi)
    (fun _ _ => rfl)
  have he : ¬(Cond.eq flag zero).Holds y := by
    change ¬y.regs flag = y.regs zero
    rw [hRegs zero (by decide), h.params.zero_eq]
    exact Nat.one_ne_zero
  exact ⟨y, hIns, hEnv, he⟩

private def certifiedBudget (x : Instance) (p t : ℕ) : ℕ :=
  4096 * ((cubicParameters x p).sampleCap * x.states ^ 2 * (8 * t + 1))

private theorem totalNativeSteps_le (x : Instance) (p t : ℕ) (hn : 0 < x.length) :
    preprocessingSteps x p + 7 + repeatSteps x p t ≤ certifiedBudget x p t := by
  let c := (cubicParameters x p).sampleCap
  let m := x.states
  let r := 8 * t + 1
  let volume := c * m ^ 2 * r
  have hc : 0 < c := (cubic_copies_pos x p).trans (cubic_copies_lt_cap x p)
  have hm : 0 < m := x.start.isLt.pos
  have hr : 0 < r := Nat.succ_pos _
  have h₀ : 1 ≤ volume := Nat.mul_pos (Nat.mul_pos hc (Nat.pow_pos hm)) hr
  have h₁ : r ≤ volume := Nat.le_mul_of_pos_left _ (Nat.mul_pos hc (Nat.pow_pos hm))
  have h₂ : c * m ^ 2 ≤ volume := Nat.le_mul_of_pos_right _ hr
  have h₃ : c * r ≤ volume := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos hm))
  have hPrep := preprocessingSteps_le x p hn
  have hMed := cubicMedianInstructionBound x p t hn
  let sort := Cslib.Algorithms.WordRAM.RadixSort.timeBound r
    (5 * estimateKeyWidth x (cubicParameters x p))
  change preprocessingSteps x p + 7 ≤ 320 * c * m ^ 2 at hPrep
  change sort + 4 ≤ 2414 * c * r at hMed
  change preprocessingSteps x p + 7 + (r * (400 * c * m ^ 2 + 18) + 3 + (sort + 9)) ≤
    4096 * volume
  rw [show r * (400 * c * m ^ 2 + 18) = 400 * volume + 18 * r by unfold volume; ring]
  rw [Nat.mul_assoc 320] at hPrep
  rw [Nat.mul_assoc 2414] at hMed
  omega

/-- Decode register 10 of a halted sampler configuration as an exact rational. -/
def decodeCountNFA (x : Instance) (p : ℕ) : RandCfg 84 → ℚ
  | .halted word _ => decodeEstimate (2 ^ estimateKeyWidth x (cubicParameters x p)) word
  | _ => 0

private theorem native_law (x : Instance) (p t w fuel : ℕ)
    (hn : 0 < x.length) (hw : countNFAWordWidth x p t ≤ w)
    (hf : certifiedBudget x p t ≤ fuel) :
    let s : State 84 := ⟨0, Data.init (countNFAInput x p t)⟩
    RandHaltsWithin w countNFAProgram s fuel ∧
      RandCallsBounded w countNFAProgram s fuel (certifiedBudget x p t) ∧
      (evalRand w countNFAProgram fuel s).map (decodeCountNFA x p) =
        ProbComp.eval (estimateCapped x p t) := by
  let base := 2 ^ estimateKeyWidth x (cubicParameters x p)
  let observe := fun y : Data 84 => decodeEstimate base (y.regs arg10)
  have hBudget := totalNativeSteps_le x p t hn
  by_cases hzero : acceptedWordCount x = 0
  · obtain ⟨y, he, hy⟩ := countNFACode_empty_spec x p t w hw hzero
    have hh : observe y = 0 := by simp [observe, hy, arg10, decodeEstimate]
    have hLaw := (ExecRandLaw.of_execWithin (P := fun _ => True) (f := observe) he
      True.intro).congr_law (congrArg PMF.pure hh)
    have hFuel : preprocessingSteps x p + 6 + 1 ≤ fuel := by omega
    obtain ⟨ha, hb, _, hc⟩ := (hLaw.mono (fun _ h => h) le_rfl
      (Nat.zero_le (certifiedBudget x p t))).program 10 hFuel (decodeCountNFA x p) (fun _ _ => rfl)
    rw [estimateCapped_of_count_zero x p t hzero, ProbComp.eval_pure]
    exact ⟨ha, hb, hc⟩
  · have hlive := (acceptedWordCount_pos_iff x).mp (Nat.pos_of_ne_zero hzero)
    obtain ⟨u, hPrep, hParams, hAlloc, hRep, hCols, hLive⟩ := prepareMachine_spec x p t w hw
    have hEnv : CoreEnvironment x p t w u :=
      ⟨hParams, Or.inl hAlloc, hRep, hPrep.bounded (Data.Bounded.init (inputFits x p t w hw)),
        hCols, hLive⟩
    obtain ⟨y, he, hy, hcond⟩ := readLiveFlag_spec x p t w u hEnv hlive
    have hBranch := ExecRandLaw.branch_neg (pos := .op (.copy arg10' zero)) hcond
      (repeatCores_law x p t w y hw hlive hy)
    have hAll := ExecRandLaw.seq_det hPrep (ExecRandLaw.seq_det he hBranch)
    have hFuel : preprocessingSteps x p + (4 + (repeatSteps x p t + 2)) + 1 ≤ fuel := by omega
    have hRand : (8 * t + 1) * coreSteps x p ≤ certifiedBudget x p t := by
      unfold coreSteps certifiedBudget
      rw [show (8 * t + 1) * (400 * (cubicParameters x p).sampleCap * x.states ^ 2) =
        400 * ((cubicParameters x p).sampleCap * x.states ^ 2 * (8 * t + 1)) by ring]
      exact Nat.mul_le_mul_right _ (by decide)
    obtain ⟨ha, hb, _, hc⟩ := (hAll.mono (fun _ h => h) le_rfl hRand).program 10 hFuel
      (decodeCountNFA x p) (fun _ _ => rfl)
    exact ⟨ha, hb, hc⟩

/-- Worst-case instruction bound for binary #NFA, with inverse relative error p and target
failure probability 2⁻ᵗ. The fixed constant includes preprocessing and confidence amplification. -/
def cubicCountNFATime (x : Instance) (p t : ℕ) : ℕ :=
  137438953472 * x.length ^ 2 * x.states ^ 3 * p ^ 2 *
    Nat.clog 2 (2 * x.length * x.states) * (t + 1)

/-- The compiled standard-basis binary #NFA program halts within the cubic bound on every
path and realizes the exact law of the capped sampler, including the empty accepted slice. -/
theorem countNFAProgram_law (x : Instance) (p t w : ℕ) (hn : 0 < x.length) (hp : 0 < p)
    (hw : countNFAWordWidth x p t ≤ w) :
    let time := cubicCountNFATime x p t
    let input : State 84 := ⟨0, Data.init (countNFAInput x p t)⟩
    RandHaltsWithin w countNFAProgram input time
      ∧ RandCallsBounded w countNFAProgram input time time ∧
      (evalRand w countNFAProgram time input).map (decodeCountNFA x p) =
        ProbComp.eval (estimateCapped x p t) := by
  have hBudget : certifiedBudget x p t ≤ cubicCountNFATime x p t := by
    unfold certifiedBudget cubicCountNFATime
    refine (Nat.mul_le_mul_left 4096 (cubicParameters_scaledCap_le x p t hn hp)).trans ?_
    exact le_of_eq (by ring)
  obtain ⟨hHalt, hCalls, hDist⟩ := native_law x p t w _ hn hw hBudget
  exact ⟨hHalt, hCalls.mono hBudget, hDist⟩

open scoped ENNReal in
/-- Binary specialization of Theorem 1.1 of the October 22, 2026 manuscript of Meel–de Colnet,
using elementary witness products. At word width at least `countNFAWordWidth x p t`,
the program halts on every path within `cubicCountNFATime x p t` instructions. The decoded output
falls outside the relative-error interval `1 ± 1 / p` with probability at most `2⁻ᵗ`. -/
theorem countNFAProgram_cubic (x : Instance) (p t w : ℕ) (hn : 0 < x.length) (hp : 0 < p)
    (hw : countNFAWordWidth x p t ≤ w) :
    let time := cubicCountNFATime x p t
    let input : State 84 := ⟨0, Data.init (countNFAInput x p t)⟩
    let output := (evalRand w countNFAProgram time input).map (decodeCountNFA x p)
    RandHaltsWithin w countNFAProgram input time ∧
    output.toOuterMeasure (Set.Icc ((1 - 1 / (p : ℚ)) * acceptedWordCount x)
      ((1 + 1 / (p : ℚ)) * acceptedWordCount x))ᶜ ≤ (1 / 2 : ℝ≥0∞) ^ t := by
  obtain ⟨hHalt, _, hLaw⟩ := countNFAProgram_law x p t w hn hp hw
  refine ⟨hHalt, ?_⟩
  rw [hLaw]
  exact estimateCapped_error_le x p t hn hp

end Cslib.Complexity.SharpNFA
