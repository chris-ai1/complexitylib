/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Canonical
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.ExpectReal
public import CslibFrontier.Languages.Probabilistic.Rational
public import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Moments of one thinning phase

Once the incoming sample flags and rates are fixed, membership after a phase is sampled by
fresh Bernoulli draws. Dividing each retained flag by the new rate cancels its thinning
probability. Products behave differently for distinct words and for repeated copies of one
word. These are local identities for the normalized contributions in the revised December
2026 manuscript of Meel and de Colnet, §5.1.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA

open scoped BigOperators ENNReal

/-- A word's contribution to its sample-count estimate. -/
noncomputable def atom (rate : ℚ) (present : Bool) : ℝ :=
  if present then (rate : ℝ)⁻¹ else 0

/-- At fixed incoming history the normalized contribution has the incoming contribution as
its conditional mean. -/
theorem atom_thin_mean {prior next : ℚ} (hp : 0 < prior) (hn : 0 < next)
    (hle : next ≤ prior) (present : Bool) :
    (∑ keep : Bool, (ProbComp.eval (ProbComp.bernoulliRat (next / prior)) keep).toReal *
      atom next (present && keep)) = atom prior present := by
  cases present
  · simp [atom]
  · have hcoin := ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc
      (div_nonneg hn.le hp.le) ((div_le_one hp).mpr hle)
    simp only [Fintype.sum_bool, Bool.true_and, atom, Bool.false_eq_true, ↓reduceIte,
      mul_zero, add_zero, hcoin, Rat.cast_div]
    have hn' : (next : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

/-- At the last shared prefix the two atoms are the same, so the shared rate cancels one of
the factors. This also handles the diagonal term of a squared block error. -/
theorem rate_mul_atom_sq (rate : ℚ) (h : 0 < rate) (present : Bool) :
    (rate : ℝ) * atom rate present ^ 2 = atom rate present := by
  have hr : (rate : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  cases present <;> simp [atom, pow_two, hr]

/-- Sum each word's deviation from unit mean within one replica. -/
noncomputable def centeredReplica {R W : Type} (words : Finset W)
    (contribution : R → W → ℝ) (r : R) : ℝ :=
  ∑ w ∈ words, (contribution r w - 1)

/-- The domination expression for a block, with correction factors on the shared-replica
pairs and centered cross-replica terms. See equations (18)–(19) in revised Meel–de Colnet. -/
noncomputable def correctedBlock {R W : Type} [DecidableEq R]
    (replicas : Finset R) (words : Finset W) (a : R → W → ℝ) (factor : W → W → ℝ) : ℝ :=
  ∑ r ∈ replicas, (
    ((∑ w ∈ words, ∑ v ∈ words, (factor w v * a r w - 1) * a r v) -
        words.card * centeredReplica words a r) +
      ∑ s ∈ replicas.erase r, centeredReplica words a r * centeredReplica words a s)

/-- Raising the coefficient of each shared-replica atom product to at least one bounds the
square of the total block deviation. -/
theorem sq_centeredReplicas_le_correctedBlock {R W : Type} [DecidableEq R]
    (replicas : Finset R) (words : Finset W) (a : R → W → ℝ) (factor : W → W → ℝ)
    (ha : ∀ r ∈ replicas, ∀ w ∈ words, 0 ≤ a r w)
    (hf : ∀ w ∈ words, ∀ v ∈ words, 1 ≤ factor w v) :
    (∑ r ∈ replicas, centeredReplica words a r) ^ 2 ≤ correctedBlock replicas words a factor := by
  let z := centeredReplica words a
  have htotal (r : R) : (∑ w ∈ words, a r w) = z r + words.card := by
    simp [z, centeredReplica, Finset.sum_sub_distrib]
  have hdiag (r : R) (hr : r ∈ replicas) :
      z r * z r ≤ (∑ w ∈ words, ∑ v ∈ words, (factor w v * a r w - 1) * a r v) -
        words.card * z r := by
    have hle : z r * (z r + words.card) ≤
        ∑ w ∈ words, ∑ v ∈ words, (factor w v * a r w - 1) * a r v := by
      rw [← htotal, show z r = ∑ w ∈ words, (a r w - 1) from rfl, Finset.sum_mul_sum]
      gcongr with w hw v hv
      · exact ha r hr v hv
      · exact le_mul_of_one_le_left (ha r hr w hw) (hf w hw v hv)
    linarith
  change (∑ r ∈ replicas, z r) ^ 2 ≤ _
  rw [pow_two, Finset.sum_mul]
  unfold correctedBlock
  refine Finset.sum_le_sum fun r hr => ?_
  rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ hr, add_comm]
  exact add_le_add_left (hdiag r hr) _

/-- At the root all contributions are one, so only the corrected shared-replica pairs remain.
A uniform bound on the sum of coefficients per word then bounds the block score. -/
theorem correctedBlock_at_root_le {R W : Type} [DecidableEq R]
    (replicas : Finset R) (words : Finset W) (factor : W → W → ℝ) (bound : ℝ)
    (hf : ∀ w ∈ words, (∑ v ∈ words, factor w v) ≤ bound) :
    correctedBlock replicas words (fun _ _ => 1) factor ≤ replicas.card * words.card * bound := by
  simp only [correctedBlock, centeredReplica, sub_self, Finset.sum_const_zero, mul_zero,
    sub_zero, add_zero, mul_one]
  calc
    _ ≤ ∑ _ ∈ replicas, ∑ w ∈ words, ∑ v ∈ words, factor w v :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        sub_le_self _ zero_le_one
    _ ≤ ∑ _ ∈ replicas, ∑ _ ∈ words, bound :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum hf
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- The corrected initial block score has at most one copy of the destination language per
word and depth, with the reciprocal floor scale from the rate correction. This is the initial
bound used in the proof of revised Meel–de Colnet Lemma 5.6. -/
theorem correctedBlock_at_nfa_root_le {R : Type} [DecidableEq R] (replicas : Finset R)
    (x : Instance) (n : ℕ) (target : Fin x.states) {floorScale : ℝ} (hfloor : 0 < floorScale) :
    let language := x.wordsAt n target
    let coefficient (u v : Fin n → Bool) :=
      (((((⟨List.ofFn u, target⟩ : PrefixSite x).lastShared ⟨List.ofFn v, target⟩).map
        (fun site => (x.wordsAt site.word.length site.state).card)).getD 0 : ℕ) : ℝ) / floorScale
    correctedBlock replicas language (fun _ _ => 1) coefficient ≤
      replicas.card * (n + 1) * (language.card : ℝ) ^ 2 / floorScale := by
  intro language coefficient
  refine (correctedBlock_at_root_le replicas language coefficient
    (((n : ℝ) + 1) * language.card / floorScale) fun u _ => ?_).trans_eq (by ring)
  simp only [coefficient, ← Finset.sum_div]
  gcongr
  exact_mod_cast x.sum_lastShared_wordCounts_le u target

/-- The centered pair contribution with a multiplier on the product of its two atoms. -/
noncomputable def correctedPair (factor left right : ℝ) : ℝ :=
  factor * left * right - left - right + 1

/-- A normalized atom keeps its mean under one thinning phase. -/
theorem expectReal_atom_thin {prior next : ℚ} (hp : 0 < prior) (hn : 0 < next)
    (hle : next ≤ prior) (present : Bool) :
    (ProbComp.bernoulliRat (next / prior)).expectReal
      (fun keep => atom next (present && keep)) = atom prior present := by
  rw [ProbComp.expectReal_eq_tsum, tsum_fintype]
  exact atom_thin_mean hp hn hle present

/-- A shared-word correction is affine in its single normalized contribution. -/
theorem correctedPair_same (p : ℚ) (hp : 0 < p) (factor : ℝ) (flag : Bool) :
    correctedPair (factor * p) (atom p flag) (atom p flag) =
      (factor - 2) * atom p flag + 1 := by
  unfold correctedPair
  calc
    _ = factor * ((p : ℝ) * atom p flag ^ 2) - atom p flag - atom p flag + 1 := by ring
    _ = _ := by rw [rate_mul_atom_sq p hp flag]; ring

/-- The corrected block score is a sum of corrected pairs, with unit multipliers across replicas. -/
theorem correctedBlock_eq_sum_pairs {R W : Type} [DecidableEq R]
    (replicas : Finset R) (words : Finset W) (a : R → W → ℝ) (factor : W → W → ℝ) :
    correctedBlock replicas words a factor =
      ∑ r ∈ replicas, ∑ s ∈ replicas, ∑ w ∈ words, ∑ v ∈ words,
        correctedPair (if r = s then factor w v else 1) (a r w) (a s v) := by
  unfold correctedBlock
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.sum_erase_add _ _ hr, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hne : r ≠ s := Ne.symm (Finset.mem_erase.mp hs).1
    have hpair (w v : W) : correctedPair 1 (a r w) (a s v) = (a r w - 1) * (a s v - 1) := by
      unfold correctedPair
      ring
    simp only [ite_eq_right hne, hpair, ← Finset.mul_sum, ← Finset.sum_mul, centeredReplica]
  · have hpair (w v : W) : correctedPair (factor w v) (a r w) (a r v) =
        (factor w v * a r w - 1) * a r v - (a r w - 1) := by
      unfold correctedPair
      ring
    simp only [ite_true, hpair, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, centeredReplica, mul_sub]

/-- Termwise transfer of corrected pairs transfers the signed block score. -/
theorem expectReal_correctedBlock_eq_of_pairs {Ω R W : Type} [DecidableEq R]
    (program : ProbComp Ω) (replicas : Finset R) (words : Finset W)
    (contribution : Ω → R → W → ℝ) (factor : Ω → W → W → ℝ)
    (previous : R → W → ℝ) (previousFactor : W → W → ℝ)
    (hpairs : ∀ r ∈ replicas, ∀ s ∈ replicas, ∀ w ∈ words, ∀ v ∈ words,
      program.expectReal (fun outcome => correctedPair (if r = s then factor outcome w v else 1)
        (contribution outcome r w) (contribution outcome s v)) =
      correctedPair (if r = s then previousFactor w v else 1) (previous r w) (previous s v)) :
    program.expectReal (fun outcome =>
      correctedBlock replicas words (contribution outcome) (factor outcome)) =
      correctedBlock replicas words previous previousFactor := by
  simp only [correctedBlock_eq_sum_pairs, ProbComp.expectReal_sum]
  exact Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs =>
    Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun v hv => hpairs r hr s hs w hw v hv

end Cslib.Complexity.SharpNFA
