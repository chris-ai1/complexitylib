/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import all CslibFrontier.Computability.Complexity.Problems.SharpNFA.Sampler
public meta import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Sampler
public meta import CslibFrontier.Languages.Probabilistic.Rational
import CslibFrontier.Computability.WordRAM.Randomized.Threshold
import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Program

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
#guard ProbComp.evalRat (normalize (1 / 2) [([false, false], 1), ([false, true], 1)])
  [[false, false], [false, true]] == 1 / 4

#guard ProbComp.evalRat (runCore ambiguous ⟨1, 1, 8⟩) 1 == 1

example : ProbComp.evalRat (runCore ambiguous ⟨1, 1, 1⟩) 0 = 1 := by decide +kernel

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

-- The input encoding: the header, then the false and true matrices by destination column.
example : countNFAInput ambiguous 2 1 =
    [4, 2, 0, 3, 2, 1] ++
      [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] ++
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

-- The initial state is accepting, but with no transitions the length-one slice is empty.
private def emptySlice : Instance where
  states := 1
  length := 1
  start := 0
  accept := 0
  transition _ _ _ := false

open scoped ENNReal in
-- Exercise the headline on the ambiguous word with a proper relative-error interval.
example : ∃ (r C : ℕ) (prog : Program .standard r), ∀ w, Client.countNFAWidth ambiguous 2 1 ≤ w →
    RandHaltsWithin w prog (State.init (countNFAInput ambiguous 2 1))
        (C * Client.cubicBound ambiguous 2 1) ∧
      ((evalRand w prog (C * Client.cubicBound ambiguous 2 1)
        (State.init (countNFAInput ambiguous 2 1))).map (decodeCountNFA ambiguous 2)).toOuterMeasure
        (Set.Icc (1 / 2 : ℚ) (3 / 2))ᶜ ≤ 1 / 2 := by
  obtain ⟨r, C, prog, -, h⟩ := countNFA_program_error
  refine ⟨r, C, prog, fun w hw => ?_⟩
  have hc : acceptedWordCount ambiguous = 1 := by decide +kernel
  simpa only [hc, Nat.cast_one, Nat.cast_ofNat, mul_one, pow_one,
    show (1 - 1 / 2 : ℚ) = 1 / 2 by norm_num,
    show (1 + 1 / 2 : ℚ) = 3 / 2 by norm_num] using h ambiguous 2 1 w (by decide) (by decide) hw

-- On an empty accepted slice the program outputs exactly zero.
example : ∃ (r C : ℕ) (prog : Program .standard r), ∀ w, Client.countNFAWidth emptySlice 2 1 ≤ w →
    (evalRand w prog (C * Client.cubicBound emptySlice 2 1)
      (State.init (countNFAInput emptySlice 2 1))).map (decodeCountNFA emptySlice 2) =
        PMF.pure 0 := by
  obtain ⟨r, C, prog, -, h⟩ := countNFA_program
  refine ⟨r, C, prog, fun w hw => ?_⟩
  rw [(h emptySlice 2 1 w (by decide) (by decide) hw).2.2,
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
