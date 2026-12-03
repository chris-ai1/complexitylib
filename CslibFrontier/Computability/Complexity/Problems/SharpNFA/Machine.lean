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
the source scans, and the per-state rate update. The empty accepted slice returns zero
within the cubic sample-budget bound.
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

private def initialiseBanks : Code .standard 84 := ram[
  oldCount ← replicas; total ← replicas; dest ← zero;
  while dest < m do [
    addr ← dest + dest; addr ← oldRates + addr; *addr ← one; addr ← addr + one; *addr ← one;
    replica ← zero;
    while replica < replicas do [
      metaAddr ← dest * replicas; metaAddr ← metaAddr + replica; metaAddr ← metaAddr + metaAddr;
      metaAddr ← oldMeta + metaAddr;
      if dest = startState then [ *metaAddr ← replica; metaAddr ← metaAddr + one; *metaAddr ← one ]
      else [ *metaAddr ← zero; metaAddr ← metaAddr + one; *metaAddr ← zero ];
      replica ← replica + one ];
    dest ← dest + one ];
  replica ← zero;
  while replica < replicas do [
    outputRow ← replica * m; outputRow ← oldCache + outputRow;
    state ← zero;
    while state < m do [
      addr ← liveTable + state; flag ← *addr; addr ← outputRow + state; *addr ← flag;
      state ← state + one ];
    replica ← replica + one ] ]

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

private def stageDestination : Code .standard 84 := ram[
  replica ← zero; stageCount ← stageSamples;
  while replica < replicas do [
    bankStart ← stageCount; source ← zero;
    while source < m do [ ⟪stageSource⟫ ];
    metaAddr ← replica + replica; metaAddr ← stageMeta + metaAddr;
    *metaAddr ← bankStart; metaAddr ← metaAddr + one; bankLength ← stageCount - bankStart;
    *metaAddr ← bankLength;
    replica ← replica + one ] ]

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

private def finishDestination : Code .standard 84 := ram[
  replica ← zero;
  while replica < replicas do [
    metaAddr ← replica + replica; metaAddr ← stageMeta + metaAddr; arg11 ← *metaAddr;
    metaAddr ← metaAddr + one; arg12 ← *metaAddr; arg12 ← arg11 + arg12;
    arg0 ← nextNum; arg1 ← nextDen; arg2 ← priorNum; arg3 ← priorDen;
    arg9 ← finishSamples; arg10 ← one;
    ⟪callThinSlice⟫;
    sample ← finishSamples; finishEnd ← arg9; bankStart ← newCount;
    while sample < finishEnd do [ ⟪copyRetainedSample⟫ ];
    metaAddr ← dest * replicas; metaAddr ← metaAddr + replica; metaAddr ← metaAddr + metaAddr;
    metaAddr ← newMeta + metaAddr;
    *metaAddr ← bankStart; metaAddr ← metaAddr + one; bankLength ← newCount - bankStart;
    *metaAddr ← bankLength; replica ← replica + one ] ]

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

private def repeatCores : Code .standard 84 := ram[
  run ← zero;
  while run < runs do [
    ⟪executeCore⟫;
    arg2 ← arg1; arg1 ← arg0; arg0 ← keyBase; ⟪callPack⟫;
    addr ← keys + run; *addr ← arg4; run ← run + one ];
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

end Cslib.Complexity.SharpNFA
