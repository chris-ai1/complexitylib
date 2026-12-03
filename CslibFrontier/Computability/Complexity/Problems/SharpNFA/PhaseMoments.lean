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
    have hraw : (∑ w ∈ words, ∑ v ∈ words, (a r w - 1) * a r v) =
        z r * (z r + words.card) := by
      simp_rw [← Finset.mul_sum, htotal, ← Finset.sum_mul]
      rfl
    have hle : (∑ w ∈ words, ∑ v ∈ words, (a r w - 1) * a r v) ≤
        ∑ w ∈ words, ∑ v ∈ words, (factor w v * a r w - 1) * a r v := by
      refine Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun v hv => ?_
      apply mul_le_mul_of_nonneg_right _ (ha r hr v hv)
      apply sub_le_sub_right
      exact le_mul_of_one_le_left (ha r hr w hw) (hf w hw v hv)
    rw [hraw] at hle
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
  dsimp only
  let language := x.wordsAt n target
  let commonCount (u v : Fin n → Bool) :=
    (((⟨List.ofFn u, target⟩ : PrefixSite x).lastShared ⟨List.ofFn v, target⟩).map
        (fun site => (x.wordsAt site.word.length site.state).card)).getD 0
  let coeff (u v : Fin n → Bool) := (commonCount u v : ℝ) / floorScale
  change correctedBlock replicas language (fun _ _ => 1) coeff ≤ _
  have hsum (u : Fin n → Bool) : (∑ v ∈ language, coeff u v) ≤
      ((n : ℝ) + 1) * language.card / floorScale := by
    simp only [coeff, ← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hfloor.le
    exact_mod_cast x.sum_lastShared_wordCounts_le u target
  refine (correctedBlock_at_root_le replicas language coeff _ (fun u _ => hsum u)).trans_eq ?_
  ring

/-- The centered pair contribution with a multiplier on the product of its two atoms. -/
noncomputable def correctedPair (factor left right : ℝ) : ℝ :=
  factor * left * right - left - right + 1

/-- Independent draws preserve the formula for a corrected pair after taking means. -/
theorem expectReal_correctedPair_independent {α β : Type}
    (m : ProbComp α) (n : ProbComp β) (f : α → ℝ) (g : β → ℝ) (factor : ℝ) :
    m.expectReal (fun a => n.expectReal (fun b => correctedPair factor (f a) (g b))) =
      correctedPair factor (m.expectReal f) (n.expectReal g) := by
  have he (a : α) : n.expectReal (fun b => correctedPair factor (f a) (g b)) =
      correctedPair factor (f a) (n.expectReal g) := by
    simp only [correctedPair, ProbComp.expectReal_add, ProbComp.expectReal_sub,
      ProbComp.expectReal_mul_left, ProbComp.expectReal_const]
  simp only [he]
  have hform : (fun a => correctedPair factor (f a) (n.expectReal g)) =
      fun a => (factor * (n.expectReal g)) * f a - f a - n.expectReal g + 1 := by
    funext a
    unfold correctedPair
    ring
  rw [hform, ProbComp.expectReal_add, ProbComp.expectReal_sub, ProbComp.expectReal_sub,
    ProbComp.expectReal_mul_left, ProbComp.expectReal_const, ProbComp.expectReal_const]
  unfold correctedPair
  ring

/-- A normalized atom keeps its mean under one thinning phase. -/
theorem expectReal_atom_thin {prior next : ℚ} (hp : 0 < prior) (hn : 0 < next)
    (hle : next ≤ prior) (present : Bool) :
    (ProbComp.bernoulliRat (next / prior)).expectReal
      (fun keep => atom next (present && keep)) = atom prior present := by
  rw [ProbComp.expectReal_eq_tsum, tsum_fintype]
  exact atom_thin_mean hp hn hle present

/-- A pair with separate coins transfers back with its fixed multiplier. -/
theorem expectReal_correctedPair_thin_distinct {prior next prior' next' : ℚ}
    (hp : 0 < prior) (hn : 0 < next) (hle : next ≤ prior)
    (hp' : 0 < prior') (hn' : 0 < next') (hle' : next' ≤ prior')
    (present present' : Bool) (coefficient : ℝ) :
    (ProbComp.bernoulliRat (next / prior)).expectReal (fun keep =>
      (ProbComp.bernoulliRat (next' / prior')).expectReal (fun keep' =>
        correctedPair coefficient (atom next (present && keep))
          (atom next' (present' && keep')))) =
      correctedPair coefficient (atom prior present) (atom prior' present') := by
  rw [expectReal_correctedPair_independent, expectReal_atom_thin hp hn hle present,
    expectReal_atom_thin hp' hn' hle' present']

/-- A shared-word correction is affine in its single normalized contribution. -/
theorem correctedPair_same (p : ℚ) (hp : 0 < p) (factor : ℝ) (flag : Bool) :
    correctedPair (factor * p) (atom p flag) (atom p flag) =
      (factor - 2) * atom p flag + 1 := by
  unfold correctedPair
  calc
    _ = factor * ((p : ℝ) * atom p flag ^ 2) - atom p flag - atom p flag + 1 := by ring
    _ = _ := by rw [rate_mul_atom_sq p hp flag]; ring

/-- A shared atom pair transfers back when the multiplier uses the current phase rate. -/
theorem expectReal_correctedPair_thin_shared {prior next : ℚ} (hp : 0 < prior) (hn : 0 < next)
    (hle : next ≤ prior) (present : Bool) (factor : ℝ) :
    (ProbComp.bernoulliRat (next / prior)).expectReal (fun keep =>
      correctedPair (factor * next) (atom next (present && keep)) (atom next (present && keep))) =
      correctedPair (factor * prior) (atom prior present) (atom prior present) := by
  simp only [correctedPair_same next hn factor, correctedPair_same prior hp factor,
    ProbComp.expectReal_add, ProbComp.expectReal_mul_left, ProbComp.expectReal_const,
    expectReal_atom_thin hp hn hle present]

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
