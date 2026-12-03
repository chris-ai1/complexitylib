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
import CslibFrontier.Algorithms.WordRAM.NatClog
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Complexity.Problems.SharpNFA.EstimateKey
import CslibFrontier.Computability.Complexity.Problems.SharpNFA.RateMinimum
import CslibFrontier.Computability.Complexity.Problems.SharpNFA.ThinScan
import CslibFrontier.Computability.Complexity.Problems.SharpNFA.WitnessScan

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

private def makeLiveRow : Code .standard 84 := ram[
  arg0 ← liveRow; arg1 ← falseColumns; arg9 ← m; arg10 ← falseLive; arg11 ← m;
  ⟪callWitnessRow⟫;
  arg0 ← liveRow; arg1 ← trueColumns; arg9 ← m; arg10 ← trueLive; arg11 ← m;
  ⟪callWitnessRow⟫;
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
    arg0 ← currentRow; arg1 ← falseColumns; arg9 ← m; arg10 ← outputRow; arg11 ← m;
    ⟪callWitnessRow⟫; outputRow ← outputRow + m;
    arg0 ← currentRow; arg1 ← trueColumns; arg9 ← m; arg10 ← outputRow; arg11 ← m;
    ⟪callWitnessRow⟫; outputRow ← outputRow + m;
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

private theorem loadInput_spec (x : Instance) (p t w : ℕ)
    (hfit : Fits w (7 + 2 * x.states * x.states)) :
    let input := Data.init (countNFAInput x p t) (r := 84)
    ∃ y, ExecWithin w loadInput input y 20 ∧ y.mem = input.mem ∧
      y.regs m = x.states ∧ y.regs n = x.length ∧ y.regs startState = x.start.val ∧
      y.regs acceptState = x.accept.val ∧ y.regs currentRow = p ∧ y.regs runs = t ∧
      y.regs falseColumns = 7 ∧ y.regs trueColumns = 7 + x.states * x.states ∧
      y.regs liveTable = 7 + 2 * x.states * x.states := by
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
    norm_num [Data.set_regs, m, n, startState, acceptState, currentRow, runs, falseColumns,
      trueColumns, liveTable, zero, one, two, addr, tmp, reg, haddr, input]

end Cslib.Complexity.SharpNFA
