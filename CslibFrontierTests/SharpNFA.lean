/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import all CslibFrontier.Computability.Complexity.Problems.SharpNFA.Sampler
public meta import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Sampler
public meta import CslibFrontier.Languages.Probabilistic.Rational
import CslibFrontier.Computability.WordRAM.Randomized.Threshold
import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Machine
import CslibFrontier.Computability.Complexity.Problems.SharpNFA.WitnessScan

/-! The ambiguous word, two-label thinning, and adaptive sampling. -/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace Cslib.Complexity.SharpNFA

-- The word 00 reaches the accepting state via either 1 or 2.
private def ambiguous : Instance where
  states := 4
  length := 2
  start := 0
  accept := 3
  transition i b j :=
    !b && ((i == 0 && (j == 1 || j == 2)) || ((i == 1 || i == 2) && j == 3))

example : acceptedWordCount ambiguous = 1 := by decide +kernel

-- This uses the same normalization as the layer sampler. In the paper's shared-draw version
-- both extensions would be retained with probability 1/2.
example :
    ProbComp.evalRat (normalize (1 / 2) [([false, false], 1), ([false, true], 1)])
      [[false, false], [false, true]] = 1 / 4 := by
  rw [normalize_two]
  decide +kernel

#guard ProbComp.evalRat (runCore ambiguous ⟨1, 1, 8⟩) 1 == 1

example : ProbComp.evalRat (runCore ambiguous ⟨1, 1, 1⟩) 0 = 1 := by decide +kernel

#guard ProbComp.evalRat (runClippedCore ambiguous ⟨1, 1, 8⟩) 1 == 1

-- Each replica exceeds its budget before reaching the final layer.
#guard ProbComp.evalRat (runClippedCore ambiguous ⟨1, 1, 2⟩) 1 == 1

private def twoWords : Instance where
  states := 3
  length := 2
  start := 0
  accept := 2
  transition i b j := (i == 0 && j == 1) || (i == 1 && j == 2 && !b)

-- With one replica, observing the rate 1/4 at the last state tells us that both words arrived
-- at that state before the final thinning. A separately generated sample of rate 1/4 does not
-- encode this observation.
private def adaptiveTrial : ProbComp (Bool × Bool) := do
  let first ← sampleState twoWords ⟨1, 1, 8⟩ (prepareLayer (initialSamples twoWords 1).rows)
    0 ⟨1, by decide +kernel⟩
  let last ← sampleState twoWords ⟨1, 1, 8⟩ (prepareLayer #[emptySamples, first])
    1 ⟨2, by decide +kernel⟩
  pure (last.rate.value == 1 / 4, (last.replicas[0]?.getD []).length == 2)

#guard ProbComp.evalRat (Prod.fst <$> adaptiveTrial) true == 1 / 4
#guard ProbComp.evalRat adaptiveTrial (true, true) == 1 / 16

-- The first witnessing predecessor is the same when looked up in the prepared cache.
private def ambiguousHead : PrefixSample ambiguous := ((PrefixSample.initial ambiguous).extend
  false).sample

example :
    (ambiguousHead.extend false).witnesses[3] = some ⟨1, by decide +kernel⟩ := by
  let final : Fin ambiguous.states := ⟨3, by decide +kernel⟩
  exact (PrefixSample.extend_witness ambiguousHead false final).trans (by decide +kernel)

open WordRAM

private def ratioInput : Data 8 := ⟨![1, 3, 2, 3, 0, 0, 0, 0], fun _ => 0⟩

example : ∃ y, ExecWithin 3 Rate.smallerCode
    (⟨![2, 3, 1, 2, 0, 0], fun _ => 0⟩ : Data 6) y 5 ∧ y.regs 0 = 1 ∧ y.regs 1 = 2 := by
  let first : Rate := ⟨2, 3, by decide, by decide⟩
  let second : Rate := ⟨1, 2, by decide, by decide⟩
  obtain ⟨y, hy, _, hn, hd⟩ := Rate.smallerCode_spec (w := 3) first second
    ⟨![2, 3, 1, 2, 0, 0], fun _ => 0⟩ rfl rfl rfl rfl (by decide +kernel) (by decide +kernel)
  exact ⟨y, hy, hn.trans (by decide +kernel), hd.trans (by decide +kernel)⟩

example :
    (evalRand 3 (Rate.ratioCoin.program 7) 9 ⟨0, ratioInput⟩).map RandCfg.accepts =
      ProbComp.eval (ProbComp.bernoulliRat (1 / 2)) := by
  let p : Rate := ⟨1, 3, by decide, by decide⟩
  let q : Rate := ⟨2, 3, by decide, by decide⟩
  have law := Rate.ratioCoin_law (w := 3) p q ratioInput rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel)
  have he := (law.program 7 (T' := 9) (by decide) RandCfg.accepts (fun _ _ => rfl)).2.2.2
  rw [he, show p.value / q.value = 1 / 2 by decide +kernel]

-- The RAM must return state 1 rather than state 2 when both are eligible predecessors.
private def ambiguousCache : Data 9 :=
  ⟨![0, 4, 4, 0, 0, 0, 0, 0, 0], fun address => if address ∈ [1, 2, 5, 6] then 1 else 0⟩

example : ∃ y, ExecWithin 4 witnessScan ambiguousCache y 53 ∧ y.regs 4 = 2 := by
  let row := ambiguous.reachable [false]
  obtain ⟨y, hy, _, _, _, hout⟩ := witnessScan_predecessor (w := 4) ambiguous row false
    ⟨3, by decide +kernel⟩ ambiguousCache rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨y, hy, hout.trans (by decide +kernel)⟩

private def ambiguousRowCache : Data 14 :=
  ⟨![0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 20, 4, 0, 0],
    fun address => if address ∈ [1, 2, 8, 12, 17, 18] then 1 else 0⟩

example : ∃ y, ExecWithin 5 witnessRow ambiguousRowCache y 244 ∧
    y.mem 20 = 0 ∧ y.mem 21 = 0 ∧ y.mem 22 = 0 ∧ y.mem 23 = 2 := by
  let row := ambiguous.reachable [false]
  obtain ⟨y, hy, hv, _⟩ := witnessRow_predecessors (w := 5) ambiguous row false
    ambiguousRowCache rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨y, hy, (hv ⟨0, by decide +kernel⟩).trans (by decide +kernel),
    (hv ⟨1, by decide +kernel⟩).trans (by decide +kernel),
    (hv ⟨2, by decide +kernel⟩).trans (by decide +kernel),
    (hv ⟨3, by decide +kernel⟩).trans (by decide +kernel)⟩

-- The initial state is accepting, but with no transitions the length-one slice is empty.
private def emptySlice : Instance where
  states := 1
  length := 1
  start := 0
  accept := 0
  transition _ _ _ := false

example : RandHaltsWithin (countNFAWordWidth emptySlice 1 1) countNFAProgram
    ⟨0, Data.init (countNFAInput emptySlice 1 1)⟩
    (320 * (cubicParameters emptySlice 1).sampleCap * emptySlice.states ^ 2) :=
  (countNFAProgram_halts_empty emptySlice 1 1 _ (by decide)
    le_rfl (by decide +kernel)).1

open scoped ENNReal in
-- Exercise the full statement on the ambiguous word with a proper relative-error interval.
example :
    let fuel := cubicCountNFATime ambiguous 2 1
    let start : State 84 := ⟨0, Data.init (countNFAInput ambiguous 2 1)⟩
    RandHaltsWithin (countNFAWordWidth ambiguous 2 1) countNFAProgram start fuel ∧
      ((evalRand (countNFAWordWidth ambiguous 2 1) countNFAProgram fuel start).map
        (decodeCountNFA ambiguous 2)).toOuterMeasure (Set.Icc (1 / 2 : ℚ) (3 / 2))ᶜ ≤ 1 / 2 := by
  have hc : acceptedWordCount ambiguous = 1 := by decide +kernel
  simpa only [hc, Nat.cast_one, Nat.cast_ofNat, mul_one, pow_one,
    show (1 - 1 / 2 : ℚ) = 1 / 2 by norm_num,
    show (1 + 1 / 2 : ℚ) = 3 / 2 by norm_num] using
    countNFAProgram_cubic ambiguous 2 1 _ (by decide) (by decide) le_rfl

example :
    (evalRand (countNFAWordWidth emptySlice 2 1) countNFAProgram (cubicCountNFATime emptySlice 2 1)
      ⟨0, Data.init (countNFAInput emptySlice 2 1)⟩).map (decodeCountNFA emptySlice 2) =
        PMF.pure 0 := by
  rw [(countNFAProgram_law emptySlice 2 1 _ (by decide) (by decide) le_rfl).2.2,
    estimateCapped_of_count_zero emptySlice 2 1 (by decide +kernel), ProbComp.eval_pure]

end Cslib.Complexity.SharpNFA

namespace Cslib.WordRAM

open scoped ENNReal

private def oneThirdInput : Data 4 := ⟨![2, 1, 0, 0], fun _ => 0⟩

example :
    ((evalRand 2 ((thresholdSample (B := .standard) 0 1 2 3).program 3)
      5 ⟨0, oneThirdInput⟩).map RandCfg.accepts) true = (1 : ℝ≥0∞) / 3 := by
  have h := (thresholdSample_program (B := .standard) (w := 2) (x := oneThirdInput)
    (bound := 0) (threshold := 1) (scratch := 2) (out := 3)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)).2.2
  rw [h, show oneThirdInput.regs 1 = 1 from rfl,
    show oneThirdInput.regs 0 + 1 = 3 from rfl]
  norm_num

end Cslib.WordRAM
