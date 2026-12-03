/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.IID.Event
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Concentration from mixed moments

The shared rate estimates make the blocks of the word-counting sampler dependent. To bound
a median failure, the analysis only needs an upper bound on the probability that a fixed
collection of blocks all fail. This is obtained by Markov's inequality applied to their
joint product of squared deviations. See Proposition 1 and Lemma 5.6 of the revised
Meel–de Colnet manuscript.
-/

public section

namespace Cslib.Complexity.SharpNFA

open scoped ENNReal BigOperators

open Classical in
/-- If every intersection of exactly `k` bad events has probability at most `bound`, the
probability of at least `k` bad events is at most `2 ^ card ι * bound`. -/
theorem manyBad_le_of_intersections {Ω ι : Type} [Fintype ι] (law : PMF Ω)
    (bad : ι → Set Ω) (k : ℕ) {bound : ℝ≥0∞}
    (h : ∀ blocks : Finset ι, blocks.card = k →
      law.toOuterMeasure {ω | ∀ b ∈ blocks, ω ∈ bad b} ≤ bound) :
    law.toOuterMeasure {ω | k ≤ (Finset.univ.filter fun b => ω ∈ bad b).card} ≤
      (2 : ℝ≥0∞) ^ Fintype.card ι * bound := by
  classical
  let families := (Finset.univ : Finset ι).powersetCard k
  let intersection (blocks : Finset ι) := {ω | ∀ b ∈ blocks, ω ∈ bad b}
  have hcover : {ω | k ≤ (Finset.univ.filter fun b => ω ∈ bad b).card} ⊆
      ⋃ blocks ∈ families, intersection blocks := by
    intro ω hω
    obtain ⟨selected, hselected, hcard⟩ := Finset.exists_subset_card_eq hω
    refine Set.mem_iUnion.2 ⟨selected, Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
    · exact fun b hb => (Finset.mem_filter.mp (hselected hb)).2
  calc
    _ ≤ law.toOuterMeasure (⋃ blocks ∈ families, intersection blocks) :=
      MeasureTheory.measure_mono hcover
    _ ≤ ∑ blocks ∈ families, law.toOuterMeasure (intersection blocks) :=
      MeasureTheory.measure_biUnion_finset_le families intersection
    _ ≤ ∑ _ ∈ families, bound :=
      Finset.sum_le_sum fun blocks hblocks => h blocks (Finset.mem_powersetCard.mp hblocks).2
    _ ≤ (2 : ℝ≥0∞) ^ Fintype.card ι * bound := by
      rw [Finset.sum_const, nsmul_eq_mul, show families.card = (Fintype.card ι).choose k by
        simp [families, Finset.card_powersetCard]]
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact_mod_cast Nat.choose_le_two_pow (Fintype.card ι) k

open Classical in
/-- For independent repetitions with single-run bad-event probability at most `bound`, the
probability of at least `k` bad runs is at most `2 ^ n * bound ^ k`. -/
theorem manyBad_iid_le {Ω : Type} (law : PMF Ω) (bad : Set Ω)
    (n k : ℕ) {bound : ℝ≥0∞} (h : law.toOuterMeasure bad ≤ bound) :
    (Probability.PMF.iid law n).toOuterMeasure
        {ω | k ≤ (Finset.univ.filter fun i => ω i ∈ bad).card} ≤
      (2 : ℝ≥0∞) ^ n * bound ^ k := by
  have htail := manyBad_le_of_intersections (Probability.PMF.iid law n)
    (fun i : Fin n => (fun ω : Fin n → Ω => ω i) ⁻¹' bad) k (bound := bound ^ k) ?_
  · simpa only [Fintype.card_fin, Set.mem_preimage] using htail
  · intro blocks hcard
    rw [← Probability.PMF.piFin_const]
    have hevent : {ω : Fin n → Ω | ∀ i ∈ blocks, ω i ∈ bad} =
        {ω | ∀ i, ω i ∈ if i ∈ blocks then bad else Set.univ} := by
      ext ω
      constructor
      · intro hh i
        by_cases hi : i ∈ blocks
        · rw [ite_eq_left hi]
          exact hh i hi
        · simp [hi]
      · intro hh i hi
        simpa only [ite_eq_left hi] using hh i
    change (Probability.PMF.piFin fun _ : Fin n => law).toOuterMeasure
      {ω | ∀ i ∈ blocks, ω i ∈ bad} ≤ bound ^ k
    rw [hevent, Probability.PMF.toOuterMeasure_piFin_forall]
    have huniv : law.toOuterMeasure Set.univ = 1 := by
      simp [PMF.toOuterMeasure_apply, PMF.tsum_coe]
    simp only [apply_ite law.toOuterMeasure, huniv,
      Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const,
      one_pow, mul_one, hcard]
    exact pow_le_pow_left' h _

/-- An outcome with every normalized deviation at least one contributes at least one to the
joint moment. No independence of the block deviations is required for this implication. -/
theorem intersection_le_mixedMoment {Ω ι : Type} (law : PMF Ω)
    (deviation : ι → Ω → ℝ) (blocks : Finset ι) :
    law.toOuterMeasure {ω | ∀ b ∈ blocks, 1 ≤ |deviation b ω|} ≤
      ∑' ω, law ω * ∏ b ∈ blocks, ENNReal.ofReal (deviation b ω ^ 2) := by
  refine (MeasureTheory.measure_mono (μ := law.toOuterMeasure) (t :=
    {ω | 1 ≤ ∏ b ∈ blocks, ENNReal.ofReal (deviation b ω ^ 2)}) ?_).trans ?_
  · intro ω hω
    change 1 ≤ ∏ b ∈ blocks, ENNReal.ofReal (deviation b ω ^ 2)
    refine Finset.one_le_prod fun b hb => ?_
    have hsq : (1 : ℝ) ≤ deviation b ω ^ 2 := by
      rcases le_abs.mp (hω b hb) with h | h <;> nlinarith
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hsq
  · simpa only [one_mul] using Probability.PMF.mul_toOuterMeasure_le_tsum law
      (fun ω => ∏ b ∈ blocks, ENNReal.ofReal (deviation b ω ^ 2)) 1

open Classical in
/-- Reduce a dependent median tail to mixed moments of normalized block errors. This only uses
moments of products of exactly `k` squared errors, which are the terms needed for the union
bound. -/
theorem manyLargeDeviations_le_of_mixedMoment {Ω ι : Type} [Fintype ι] (law : PMF Ω)
    (deviation : ι → Ω → ℝ) (k : ℕ) {factor : ℝ≥0∞}
    (h : ∀ blocks : Finset ι, blocks.card = k →
      (∑' ω, law ω * ∏ b ∈ blocks, ENNReal.ofReal (deviation b ω ^ 2)) ≤ factor ^ k) :
    law.toOuterMeasure {ω | k ≤ (Finset.univ.filter fun b => 1 ≤ |deviation b ω|).card} ≤
      (2 : ℝ≥0∞) ^ Fintype.card ι * factor ^ k :=
  manyBad_le_of_intersections law (fun b => {ω | 1 ≤ |deviation b ω|}) k fun blocks hcard =>
    (intersection_le_mixedMoment law deviation blocks).trans (h blocks hcard)

end Cslib.Complexity.SharpNFA
