/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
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

/-- Two distinct extensions use separate draws. Once the incoming flags and rates are fixed,
their product transfers to the product of the incoming contributions. -/
theorem atom_thin_pair_mean {prior next prior' next' : ℚ}
    (hp : 0 < prior) (hn : 0 < next) (hle : next ≤ prior)
    (hp' : 0 < prior') (hn' : 0 < next') (hle' : next' ≤ prior')
    (present present' : Bool) :
    (∑ keep : Bool, (ProbComp.eval (ProbComp.bernoulliRat (next / prior)) keep).toReal *
      ∑ keep' : Bool, (ProbComp.eval (ProbComp.bernoulliRat (next' / prior')) keep').toReal *
        (atom next (present && keep) * atom next' (present' && keep'))) =
      atom prior present * atom prior' present' := by
  rw [← atom_thin_mean hp hn hle present, Finset.sum_mul]
  refine Finset.sum_congr rfl fun keep _ => ?_
  rw [mul_assoc]
  congr 1
  rw [← atom_thin_mean hp' hn' hle' present', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- At the last shared prefix the two atoms are the same, so the shared rate cancels one of
the factors. This also handles the diagonal term of a squared block error. -/
theorem rate_mul_atom_sq (rate : ℚ) (h : 0 < rate) (present : Bool) :
    (rate : ℝ) * atom rate present ^ 2 = atom rate present := by
  cases present
  · simp [atom]
  · have hr : (rate : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [atom, ↓reduceIte]
    field_simp

/-- The corrected pair contribution steps back across the layer where the two words diverge.
After divergence there are two fresh coins. Before divergence the shared flag contributes a
single atom multiplied by the constant correction. -/
theorem atom_thin_divergence_mean {prior next next' : ℚ} (hp : 0 < prior)
    (hn : 0 < next) (hle : next ≤ prior) (hn' : 0 < next') (hle' : next' ≤ prior)
    (factor : ℝ) (present : Bool) :
    (∑ keep : Bool, (ProbComp.eval (ProbComp.bernoulliRat (next / prior)) keep).toReal *
      ∑ keep' : Bool, (ProbComp.eval (ProbComp.bernoulliRat (next' / prior)) keep').toReal *
        ((factor * prior * atom next (present && keep) - 1) *
          atom next' (present && keep'))) =
      (factor - 1) * atom prior present := by
  let a := fun keep : Bool => atom next (present && keep)
  let a' := fun keep : Bool => atom next' (present && keep)
  let weight := fun keep : Bool =>
    (ProbComp.eval (ProbComp.bernoulliRat (next / prior)) keep).toReal
  let weight' := fun keep : Bool =>
    (ProbComp.eval (ProbComp.bernoulliRat (next' / prior)) keep).toReal
  change (∑ k, weight k * ∑ k', weight' k' * ((factor * prior * a k - 1) * a' k')) = _
  have hinner (k : Bool) :
      (∑ k', weight' k' * ((factor * prior * a k - 1) * a' k')) =
        (factor * prior * a k - 1) * atom prior present := by
    rw [← atom_thin_mean hp hn' hle' present]
    change _ = (factor * prior * a k - 1) * ∑ k', weight' k' * a' k'
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [hinner]
  simp only [← mul_assoc, ← Finset.sum_mul]
  have hsum : (∑ k, weight k * (factor * ↑prior * a k - 1)) =
      (factor * prior) * (∑ k, weight k * a k) - ∑ k, weight k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [hsum]
  rw [show (∑ k, weight k * a k) = atom prior present from atom_thin_mean hp hn hle present,
    show (∑ k, weight k) = 1 from Probability.PMF.sum_toReal _]
  calc
    _ = factor * ((prior : ℝ) * atom prior present ^ 2) - atom prior present := by ring
    _ = _ := by rw [rate_mul_atom_sq prior hp present, sub_mul, one_mul]

private theorem productMean {k : ℕ} (p : Fin k → PMF Bool) (score : Fin k → Bool → ℝ) :
    (∑ flags : Fin k → Bool, (Probability.PMF.piFin p flags).toReal *
      ∏ i, score i (flags i)) =
    ∏ i, ∑ b : Bool, (p i b).toReal * score i b := by
  classical
  simp only [Probability.PMF.piFin_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  simpa only [Fintype.piFinset_univ] using
    Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
      (fun i (b : Bool) => (p i b).toReal * score i b)

/-- At fixed incoming history the mean of a product of affine atom scores from distinct coins
is the same product on the incoming contributions. A future step may use a shared rate because
the identity only fixes the rates within the current thinning phase. -/
theorem atom_thin_mixed_mean {k : ℕ} (prior next : Fin k → ℚ)
    (hp : ∀ i, 0 < prior i) (hn : ∀ i, 0 < next i) (hle : ∀ i, next i ≤ prior i)
    (present : Fin k → Bool) (scale shift : Fin k → ℝ) :
    (∑ keep : Fin k → Bool, (Probability.PMF.piFin
      (fun i => ProbComp.eval (ProbComp.bernoulliRat (next i / prior i))) keep).toReal *
      ∏ i, (scale i * atom (next i) (present i && keep i) + shift i)) =
      ∏ i, (scale i * atom (prior i) (present i) + shift i) := by
  rw [productMean (fun i => ProbComp.eval (ProbComp.bernoulliRat (next i / prior i)))
    (fun i b => scale i * atom (next i) (present i && b) + shift i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  let p := ProbComp.eval (ProbComp.bernoulliRat (next i / prior i))
  change (∑ b : Bool, (p b).toReal *
      (scale i * atom (next i) (present i && b) + shift i)) = _
  simp only [add_comm (_ * _) (shift i), Probability.PMF.sum_affine, p]
  rw [atom_thin_mean (hp i) (hn i) (hle i)]

end Cslib.Complexity.SharpNFA
