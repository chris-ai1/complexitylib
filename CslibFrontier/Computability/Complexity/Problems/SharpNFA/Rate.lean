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
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.UniformNat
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

open WordRAM Probability
open scoped ENNReal

/-- Replace the rate in registers `0,1` with the smaller of it and the rate in `2,3`.
Registers `4,5` hold the products used for the comparison. -/
def smallerCode : Code .standard 6 :=
  .seq (.op (.bin .mul 4 0 3)) <|
    .seq (.op (.bin .mul 5 2 1)) <|
      .branch (.lt 5 4) (.seq (.op (.copy 0 2)) (.op (.copy 1 3))) (.op (.copy 0 0))

/-- Select the exact smaller rate while preserving memory. A tie keeps the first rate. -/
theorem smallerCode_spec {w : ℕ} (p q : Rate) (x : Data 6)
    (hpnum : x.regs 0 = p.num) (hpden : x.regs 1 = p.den)
    (hqnum : x.regs 2 = q.num) (hqden : x.regs 3 = q.den)
    (hleft : Fits w (p.num * q.den)) (hright : Fits w (q.num * p.den)) :
    ∃ y, ExecWithin w smallerCode x y 5 ∧ y.mem = x.mem ∧
      y.regs 0 = (p.smaller q).num ∧ y.regs 1 = (p.smaller q).den := by
  apply WP.exists_execWithin
  unfold smallerCode
  wram_exec [hpnum, hpden, hqnum, hqden]
  · simp [Data.set_regs, smaller, hc.not_ge]
  · simp [Data.set_regs, hpden, smaller, Nat.le_of_not_gt hc]

/-- Update the rate in registers `0,1` from the block size and count in registers `2,3`. -/
def updateCode : Code .standard 4 :=
  .branch (.lt 2 3) (.seq (.op (.bin .mul 0 0 2)) (.op (.bin .mul 1 1 3))) (.op (.copy 0 0))

/-- The RAM computes both components of the rate update in place. -/
theorem updateCode_spec {w : ℕ} (p : Rate) (x : Data 4) (hbatch : 0 < x.regs 2)
    (hnum : x.regs 0 = p.num) (hden : x.regs 1 = p.den)
    (hn : Fits w (p.num * x.regs 2)) (hd : Fits w (p.den * x.regs 3)) :
    let q := p.update (x.regs 2) (x.regs 3) hbatch
    ∃ y, ExecWithin w updateCode x y 3 ∧ y.mem = x.mem ∧ y.regs 0 = q.num ∧ y.regs 1 = q.den := by
  apply WP.exists_execWithin
  unfold updateCode
  wram_exec [hnum, hden]
  all_goals simp [Data.set_regs, update, hc, hden]

/-- Sample the ratio of two rates whose components are in registers `0,1` and `2,3`.
Registers `4,5,6` are scratch space and register `7` receives the output bit. -/
def ratioCoin : Code .standard 8 :=
  .seq (.op (.bin .mul 4 0 3)) <|
    .seq (.op (.bin .mul 5 2 1)) <|
      .seq (.op (.const 6 1)) <|
        .seq (.op (.bin .sub 5 5 6)) (thresholdSample 5 4 6 7)

/-- The coin computes its own cross products and uses one draw in at most eight instructions.
The law is the uniform threshold event for the ratio of the two unreduced rates. -/
theorem ratioCoin_law {w : ℕ} (p q : Rate) (x : Data 8)
    (hpnum : x.regs 0 = p.num) (hpden : x.regs 1 = p.den)
    (hqnum : x.regs 2 = q.num) (hqden : x.regs 3 = q.den)
    (hn : Fits w (p.num * q.den)) (hd : Fits w (q.num * p.den)) :
    ExecRandLaw w ratioCoin x (fun _ => True) 8 1 (fun y => decide (y.regs 7 = 1))
      (ProbComp.eval (ProbComp.bernoulliRat (p.value / q.value))) := by
  have hpos : 0 < q.num * p.den := Nat.mul_pos q.num_pos p.den_pos
  let y := (((x.set 4 (p.num * q.den)).set 5 (q.num * p.den)).set 6 1).set 5 (q.num * p.den - 1)
  have hprefix : ExecWithin w (.seq (.op (.bin .mul 4 0 3)) <| .seq (.op (.bin .mul 5 2 1)) <|
      .seq (.op (.const 6 1)) (.op (.bin .sub 5 5 6))) x y 4 := by
    wram_exec [hpnum, hpden, hqnum, hqden]
  refine (ExecRandLaw.foldr_seq_det [_, _, _] hprefix (thresholdSample_law (bound := 5)
    (threshold := 4) (scratch := 6) (out := 7) (hd.of_le (Nat.sub_le _ _)) (hd.of_le hpos)
    (by decide))).congr_law ?_
  apply Probability.PMF.ext_bool
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have hy : y.regs 5 + 1 = q.num * p.den ∧ y.regs 4 = p.num * q.den := by
    simp [y, Data.set_regs, Nat.sub_add_cancel hpos]
  rw [uniformFin_decide_lt, hy.1, hy.2,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ProbComp.toReal_eval_bernoulliRat_true, max_eq_left]
  · have hdReal : (0 : ℝ) < (q.num * p.den : ℕ) := by exact_mod_cast hpos
    rw [div_value, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_min,
      ← min_div_div_right hdReal.le, div_self hdReal.ne', min_comm]
  · exact_mod_cast (div_pos p.value_pos q.value_pos).le

end Rate

end Cslib.Complexity.SharpNFA
