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
import CslibFrontier.Computability.Complexity.Problems.SharpNFA.ThinScan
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
packed estimates. This module defines the composed program and its input layout.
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
private abbrev wanted := reg 79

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

private def callWitnessRow : Code .standard 84 := witnessRow.rename (Fin.castLE (by decide))
private def callMinimum : Code .standard 84 := minimumRateCode.rename (Fin.castLE (by decide))
private def callThinAppend : Code .standard 84 := thinAppend.rename (Fin.castLE (by decide))
private def callThinSlice : Code .standard 84 := thinSlice.rename (Fin.castLE (by decide))
private def callUpdate : Code .standard 84 := Rate.updateCode.rename (Fin.castLE (by decide))
private def callRadix : Code .standard 84 :=
  Cslib.Algorithms.WordRAM.RadixSort.code.rename (Fin.castLE (by decide))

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

private def makeLiveRow : Code .standard 84 := ram[
  currentRow ← liveRow; outputRow ← falseLive; ⟪makeWitnessPair⟫;
  outputRow ← liveRow + m;
  state ← zero;
  while state < m do [
    addr ← falseLive + state; flag ← *addr;
    addr ← trueLive + state; tmp ← *addr; flag ← flag ||| tmp;
    addr ← outputRow + state;
    if flag = zero then [ *addr ← zero ] else [ *addr ← one ];
    state ← state + one ];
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

private def appendCandidate : Code .standard 84 := ram[
  arg0 ← priorNum; arg1 ← priorDen; arg8 ← sample; arg9 ← stageCount; arg10 ← one;
  ⟪callThinAppend⟫; stageCount ← arg9 ]

private def stageSource : Code .standard 84 := ram[
  addr ← source + source; addr ← oldRates + addr; arg2 ← *addr; addr ← addr + one; arg3 ← *addr;
  metaAddr ← source * replicas; metaAddr ← metaAddr + replica; metaAddr ← metaAddr + metaAddr;
  metaAddr ← oldMeta + metaAddr;
  sample ← *metaAddr; metaAddr ← metaAddr + one; sampleEnd ← *metaAddr;
  sampleEnd ← sample + sampleEnd; sample ← sample + sample; sampleEnd ← sampleEnd + sampleEnd;
  wanted ← source + one;
  while sample < sampleEnd do [
    addr ← sample * m; addr ← witnesses + addr; addr ← addr + dest; flag ← *addr;
    if flag = wanted then [ ⟪appendCandidate⟫ ] else [ flag ← flag ];
    sample ← sample + one ];
  source ← source + one ]

private def stageDestination : Code .standard 84 := ram[
  replica ← zero; stageCount ← stageSamples;
  while replica < replicas do [
    bankStart ← stageCount; source ← zero;
    while source < m do [ ⟪stageSource⟫ ];
    metaAddr ← replica + replica; metaAddr ← stageMeta + metaAddr;
    *metaAddr ← bankStart; metaAddr ← metaAddr + one; bankLength ← stageCount - bankStart;
    *metaAddr ← bankLength;
    replica ← replica + one ] ]

private def updateDestinationRate : Code .standard 84 := ram[
  group ← zero; replica ← zero;
  while group < gamma do [
    accum ← zero; inGroup ← zero;
    while inGroup < beta do [
      addr ← replica + replica; addr ← stageMeta + addr; addr ← addr + one;
      tmp ← *addr; accum ← accum + tmp; replica ← replica + one; inGroup ← inGroup + one ];
    addr ← totals + group; *addr ← accum; group ← group + one ];
  arg0 ← gamma; arg1 ← totals; arg2 ← totalsScratch; arg12 ← countBits;
  ⟪callRadix⟫;
  tmp ← gamma / two; addr ← arg1 + tmp; arg3 ← *addr;
  arg0 ← priorNum; arg1 ← priorDen; arg2 ← beta;
  ⟪callUpdate⟫;
  nextNum ← arg0; nextDen ← arg1;
  addr ← dest + dest; addr ← newRates + addr; *addr ← nextNum;
  addr ← addr + one; *addr ← nextDen ]

private def copyRetainedSample : Code .standard 84 := ram[
  tmp ← *sample; currentRow ← tmp * m; currentRow ← witnesses + currentRow;
  outputRow ← newCount * m; outputRow ← newCache + outputRow;
  state ← zero;
  while state < m do [
    addr ← currentRow + state; flag ← *addr; addr ← outputRow + state;
    if flag = zero then [ *addr ← zero ] else [ *addr ← one ];
    state ← state + one ];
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
private def callMedian : Code .standard 84 := estimateMedianCode.rename (Fin.castLE (by decide))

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

/-- Execute the cached binary #NFA sampler from its native word list and return a packed
estimate. Registers and working memory are reused between repetitions. -/
def countNFACode : Code .standard 84 := ram[
  ⟪loadInput⟫; ⟪setParameters⟫; ⟪allocateCore⟫; ⟪prepareLiveTable⟫;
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
        (keyAddress x + 2 * (8 * t + 1))) := by
  let params := cubicParameters x p
  let c := params.sampleCap
  let k := params.batchSize * params.batches
  let a := keyAddress x + 2 * (8 * t + 1)
  change Fits w (scratchLayout x.states params a).endAddress at hfit
  change ∃ y, ExecWithin w allocateCore s y 34 ∧ y.mem = s.mem ∧
    y.regs replicas = k ∧ ScratchAllocated y (scratchLayout x.states params a)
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
  refine ⟨rfl, ?_, ?_⟩
  · rfl
  · constructor <;> wram_simp [scratchLayout]

end Cslib.Complexity.SharpNFA
