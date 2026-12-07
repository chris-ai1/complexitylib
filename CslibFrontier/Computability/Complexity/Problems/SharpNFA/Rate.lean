/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Threshold
public import CslibFrontier.Languages.Probabilistic.Rational
import Mathlib.Tactic.Positivity

/-!
# Exact sampling rates for binary automata

Unreduced rates require no gcd computation. Each nontrivial update multiplies their two
components by the block size and the median count. A comparison uses cross products, and
the same products are the numerator and denominator of the coin for thinning.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA

/-- The median count determines the next rate once the predecessor rates have been fixed.
A zero median leaves the rate at the minimum predecessor rate. -/
def rateOfCount (rho : ℚ) (batchSize middle : ℕ) : ℚ :=
  if middle = 0 then rho else min rho (rho * batchSize / middle)

/-- The count estimate is the maximum of the predecessor estimate and the normalized
median. In particular, a zero median leaves the predecessor estimate in force. -/
theorem rateOfCount_inv {rho : ℚ} (hρ : 0 < rho) {batchSize : ℕ} (hbatch : 0 < batchSize)
    (middle : ℕ) :
    (rateOfCount rho batchSize middle)⁻¹ = max rho⁻¹ (middle / ((batchSize : ℚ) * rho)) := by
  by_cases hm : middle = 0
  · simp [rateOfCount, hm, hρ.le]
  · have ht : 0 < rho * batchSize / middle := by positivity
    rw [rateOfCount, ite_eq_right hm, inv_antitoneOn_Ioi.map_min hρ ht, inv_div, mul_comm rho]

/-- Two positive integers representing a sampling rate at most one. -/
structure Rate where
  /-- Numerator. -/
  num : ℕ
  /-- Denominator. -/
  den : ℕ
  /-- The numerator is positive. -/
  num_pos : 0 < num
  /-- The fraction is at most one. -/
  num_le_den : num ≤ den

namespace Rate

theorem den_pos (p : Rate) : 0 < p.den := p.num_pos.trans_le p.num_le_den

/-- The probability represented by the two integer components. -/
def value (p : Rate) : ℚ := (p.num : ℚ) / p.den

theorem value_pos (p : Rate) : 0 < p.value :=
  div_pos (by exact_mod_cast p.num_pos) (by exact_mod_cast p.den_pos)

/-- The initial rate, which retains every word. -/
def one : Rate := ⟨1, 1, by decide, le_rfl⟩

/-- Cross multiplication compares two unreduced rates. -/
theorem value_le_value_iff (p q : Rate) :
    p.value ≤ q.value ↔ p.num * q.den ≤ q.num * p.den := by
  rw [value, value, div_le_div_iff₀ (by exact_mod_cast p.den_pos) (by exact_mod_cast q.den_pos)]
  exact_mod_cast Iff.rfl

/-- The smaller rate, selected by comparing the integer cross products. -/
def smaller (p q : Rate) : Rate :=
  if p.num * q.den ≤ q.num * p.den then p else q

theorem smaller_value (p q : Rate) : (p.smaller q).value = min p.value q.value := by
  simp only [smaller, apply_ite value, min_def, value_le_value_iff]

/-- Multiply the rate by the block size divided by the median count if that reduces it.
A zero median leaves the rate unchanged. -/
def update (p : Rate) (batchSize middle : ℕ) (hbatch : 0 < batchSize) : Rate :=
  if h : batchSize < middle then
    ⟨p.num * batchSize, p.den * middle, Nat.mul_pos p.num_pos hbatch,
      Nat.mul_le_mul p.num_le_den h.le⟩
  else p

theorem update_value (p : Rate) (batchSize middle : ℕ) (hbatch : 0 < batchSize) :
    (p.update batchSize middle hbatch).value = rateOfCount p.value batchSize middle := by
  rcases Nat.eq_zero_or_pos middle with rfl | hm
  · simp [update, rateOfCount]
  have hmr : (0 : ℚ) < middle := by exact_mod_cast hm
  have hv := p.value_pos.le
  rw [rateOfCount, ite_eq_right hm.ne']
  by_cases h : batchSize < middle
  · rw [min_eq_right ((div_le_iff₀ hmr).mpr (by gcongr))]
    simp only [update, dite_eq_left h, value, Nat.cast_mul]
    ring
  · rw [min_eq_left ((le_div_iff₀ hmr).mpr (by gcongr; exact_mod_cast Nat.le_of_not_gt h)),
      update, dite_eq_right h]

/-- A rate chosen from the previous layer needs just one factor of the count bound per layer. -/
theorem update_components_le (p : Rate) {bound layer batchSize middle : ℕ}
    (hbatch : 0 < batchSize) (hb : batchSize ≤ bound) (hm : middle ≤ bound)
    (hpnum : p.num ≤ bound ^ layer) (hpden : p.den ≤ bound ^ layer) :
    (p.update batchSize middle hbatch).num ≤ bound ^ (layer + 1) ∧
      (p.update batchSize middle hbatch).den ≤ bound ^ (layer + 1) := by
  simp only [update, pow_succ]
  split
  · exact ⟨Nat.mul_le_mul hpnum hb, Nat.mul_le_mul hpden hm⟩
  · have hstep := Nat.le_mul_of_pos_right (bound ^ layer) (hbatch.trans_le hb)
    exact ⟨hpnum.trans hstep, hpden.trans hstep⟩

/-- A ratio of rates is represented by their opposite cross products. -/
theorem div_value (p q : Rate) :
    p.value / q.value = ((p.num * q.den : ℕ) : ℚ) / (q.num * p.den : ℕ) := by
  simp only [value, Nat.cast_mul]
  have hp : (p.den : ℚ) ≠ 0 := by exact_mod_cast p.den_pos.ne'
  have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hn : (q.num : ℚ) ≠ 0 := by exact_mod_cast q.num_pos.ne'
  field_simp

end Rate

end Cslib.Complexity.SharpNFA
