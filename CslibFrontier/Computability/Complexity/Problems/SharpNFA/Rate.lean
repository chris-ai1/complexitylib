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
  · subst middle
    simp [rateOfCount, max_eq_left (inv_nonneg.mpr hρ.le)]
  · have hb : (0 : ℚ) < batchSize := by exact_mod_cast hbatch
    have hc : (0 : ℚ) < middle := by exact_mod_cast Nat.pos_of_ne_zero hm
    have ht : 0 < rho * batchSize / middle := div_pos (mul_pos hρ hb) hc
    have hinv : (rho * batchSize / middle)⁻¹ = middle / ((batchSize : ℚ) * rho) := by
      rw [inv_div, mul_comm rho]
    rw [rateOfCount, ite_eq_right hm, ← hinv]
    by_cases h : rho ≤ rho * batchSize / middle
    · rw [min_eq_left h, max_eq_left ((inv_le_inv₀ ht hρ).mpr h)]
    · rw [min_eq_right (le_of_not_ge h), max_eq_right ((inv_le_inv₀ hρ ht).mpr (le_of_not_ge h))]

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
  by_cases h : p.num * q.den ≤ q.num * p.den
  · rw [smaller, ite_eq_left h, min_eq_left ((value_le_value_iff p q).mpr h)]
  · rw [smaller, ite_eq_right h, min_eq_right (le_of_not_ge (h ∘ (value_le_value_iff p q).mp))]

/-- Multiply the rate by the block size divided by the median count if that reduces it.
A zero median leaves the rate unchanged. -/
def update (p : Rate) (batchSize middle : ℕ) (hbatch : 0 < batchSize) : Rate :=
  if h : batchSize < middle then
    ⟨p.num * batchSize, p.den * middle, Nat.mul_pos p.num_pos hbatch,
      Nat.mul_le_mul p.num_le_den h.le⟩
  else p

theorem update_value (p : Rate) (batchSize middle : ℕ) (hbatch : 0 < batchSize) :
    (p.update batchSize middle hbatch).value = rateOfCount p.value batchSize middle := by
  by_cases h : batchSize < middle
  · have hm : middle ≠ 0 := by omega
    have hbr : (batchSize : ℚ) ≤ middle := by exact_mod_cast h.le
    have hmr : (0 : ℚ) < middle := by exact_mod_cast hbatch.trans h
    have hl : p.value * batchSize / middle ≤ p.value :=
      (div_le_iff₀ hmr).mpr (mul_le_mul_of_nonneg_left hbr p.value_pos.le)
    simp only [update, dite_eq_left h, rateOfCount, ite_eq_right hm, min_eq_right hl]
    simp only [value, Nat.cast_mul]
    ring
  · by_cases hm : middle = 0
    · subst middle
      simp [update, rateOfCount]
    · have hbr : (middle : ℚ) ≤ batchSize := by exact_mod_cast Nat.le_of_not_gt h
      have hmr : (0 : ℚ) < middle := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hl : p.value ≤ p.value * batchSize / middle :=
        (le_div_iff₀ hmr).mpr (mul_le_mul_of_nonneg_left hbr p.value_pos.le)
      simp [update, h, rateOfCount, hm, min_eq_left hl]

/-- A rate chosen from the previous layer needs just one factor of the count bound per layer. -/
theorem update_components_le (p : Rate) {bound layer batchSize middle : ℕ}
    (hbatch : 0 < batchSize) (hb : batchSize ≤ bound) (hm : middle ≤ bound)
    (hpnum : p.num ≤ bound ^ layer) (hpden : p.den ≤ bound ^ layer) :
    (p.update batchSize middle hbatch).num ≤ bound ^ (layer + 1) ∧
      (p.update batchSize middle hbatch).den ≤ bound ^ (layer + 1) := by
  simp only [update, pow_succ]
  split
  · exact ⟨Nat.mul_le_mul hpnum hb, Nat.mul_le_mul hpden hm⟩
  · rw [← Nat.mul_one (bound ^ layer)] at hpnum hpden
    have hstep := Nat.mul_le_mul_left (bound ^ layer) (show 1 ≤ bound from hbatch.trans_le hb)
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
  refine WP.seq (WP.bin hpnum hqden rfl hleft ?_)
  refine WP.seq (WP.bin (by simp [Data.set_regs, hqnum]) (by simp [Data.set_regs, hpden])
    rfl hright ?_)
  apply WP.branch_lt (a := q.num * p.den) (b := p.num * q.den)
    (by simp [Data.set_regs]) (by simp [Data.set_regs])
  · intro h
    refine WP.seq (WP.copy (v := q.num) (by simp [Data.set_regs, hqnum]) ?_)
    refine WP.copy (v := q.den) (by simp [Data.set_regs, hqden]) ?_
    simp [Data.set_regs, smaller, h.not_ge]
  · intro h
    refine WP.copy (v := p.num) (by simp [Data.set_regs, hpnum]) ?_
    simp [Data.set_regs, hpden, smaller, Nat.le_of_not_gt h]

/-- Update the rate in registers `0,1` from the block size and count in registers `2,3`. -/
def updateCode : Code .standard 4 :=
  .branch (.lt 2 3) (.seq (.op (.bin .mul 0 0 2)) (.op (.bin .mul 1 1 3))) (.op (.copy 0 0))

/-- The RAM computes both components of the rate update in place. -/
theorem updateCode_spec {w : ℕ} (p : Rate) (x : Data 4) (hbatch : 0 < x.regs 2)
    (hnum : x.regs 0 = p.num) (hden : x.regs 1 = p.den)
    (hn : Fits w (p.num * x.regs 2)) (hd : Fits w (p.den * x.regs 3)) :
    let q := p.update (x.regs 2) (x.regs 3) hbatch
    ∃ y, ExecWithin w updateCode x y 3 ∧ y.mem = x.mem ∧ y.regs 0 = q.num ∧ y.regs 1 = q.den := by
  dsimp only
  by_cases h : x.regs 2 < x.regs 3
  · let mid := x.set 0 (p.num * x.regs 2)
    let out := mid.set 1 (p.den * x.regs 3)
    have hmul₀ : ExecWithin w (.op (.bin .mul 0 0 2)) x mid 1 := by
      simpa only [mid, BinOp.eval, hnum] using
        (ExecWithin.bin (d := (0 : Fin 4)) (f := .mul)
          (show Fits w (BinOp.mul.eval (x.regs 0) (x.regs 2)) by rwa [BinOp.eval, hnum]))
    have hmul₁ : ExecWithin w (.op (.bin .mul 1 1 3)) mid out 1 := by
      have hmid₁ : mid.regs 1 = p.den := by simpa [mid, Data.set_regs] using hden
      have hmid₃ : mid.regs 3 = x.regs 3 := by simp [mid, Data.set_regs]
      simpa only [out, BinOp.eval, hmid₁, hmid₃] using
        (ExecWithin.bin (d := (1 : Fin 4)) (f := .mul)
          (show Fits w (BinOp.mul.eval (mid.regs 1) (mid.regs 3)) by
            rwa [BinOp.eval, hmid₁, hmid₃]))
    refine ⟨out, ExecWithin.branch_pos (show (Cond.lt 2 3).Holds x from h)
      (hmul₀.seq hmul₁), rfl, ?_, ?_⟩
    · simp [out, mid, Data.set_regs, update, h]
    · simp [out, Data.set_regs, update, h]
  · refine ⟨x, ExecWithin.branch_neg (show ¬(Cond.lt 2 3).Holds x from h)
      ExecWithin.copy_self, rfl, ?_, ?_⟩
    · simp [hnum, update, h]
    · simp [hden, update, h]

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
  let numerator := p.num * q.den
  let denominator := q.num * p.den
  let x₁ := x.set 4 numerator
  let x₂ := x₁.set 5 denominator
  let x₃ := x₂.set 6 1
  let x₄ := x₃.set 5 (denominator - 1)
  have hpos : 0 < denominator := Nat.mul_pos q.num_pos p.den_pos
  have hbit : Fits w 1 := (show 1 ≤ denominator from hpos).trans_lt hd
  have hm₁ : ExecWithin w (.op (.bin .mul 4 0 3)) x x₁ 1 := by
    simpa [x₁, numerator, BinOp.eval, hpnum, hqden] using
      (ExecWithin.bin (d := (4 : Fin 8)) (f := .mul)
        (show Fits w (BinOp.mul.eval (x.regs 0) (x.regs 3)) by simpa [BinOp.eval, hpnum, hqden]))
  have hm₂ : ExecWithin w (.op (.bin .mul 5 2 1)) x₁ x₂ 1 := by
    have hr₂ : x₁.regs 2 = q.num := by simpa [x₁, Data.set_regs] using hqnum
    have hr₁ : x₁.regs 1 = p.den := by simpa [x₁, Data.set_regs] using hpden
    simpa [x₂, denominator, BinOp.eval, hr₂, hr₁] using
      (ExecWithin.bin (d := (5 : Fin 8)) (f := .mul)
        (show Fits w (BinOp.mul.eval (x₁.regs 2) (x₁.regs 1)) by simpa [BinOp.eval, hr₂, hr₁]))
  have hc : ExecWithin (B := .standard) w (.op (.const 6 1)) x₂ x₃ 1 := ExecWithin.const hbit
  have hs : ExecWithin w (.op (.bin .sub 5 5 6)) x₃ x₄ 1 := by
    have hr₅ : x₃.regs 5 = denominator := by simp [x₃, x₂, Data.set_regs]
    have hr₆ : x₃.regs 6 = 1 := by simp [x₃, Data.set_regs]
    have hf : Fits w (denominator - 1) := (Nat.sub_le _ _).trans_lt hd
    simpa [x₄, BinOp.eval, hr₅, hr₆] using
      (ExecWithin.bin (d := (5 : Fin 8)) (f := .sub)
        (show Fits w (BinOp.sub.eval (x₃.regs 5) (x₃.regs 6)) by simpa [BinOp.eval, hr₅, hr₆]))
  have hbound : x₄.regs 5 = denominator - 1 := by simp [x₄, Data.set_regs]
  have hthreshold : x₄.regs 4 = numerator := by simp [x₄, x₃, x₂, x₁, Data.set_regs]
  have hsize : x₄.regs 5 + 1 = denominator - 1 + 1 := congrArg (· + 1) hbound
  have hcoin := thresholdSample_law (B := .standard) (x := x₄) (bound := 5) (threshold := 4)
    (scratch := 6) (out := 7) (hbound ▸ (Nat.sub_le denominator 1).trans_lt hd) hbit (by decide)
  refine ExecRandLaw.seq_det hm₁ (ExecRandLaw.seq_det hm₂
    (ExecRandLaw.seq_det hc (ExecRandLaw.seq_det hs (hcoin.congr_law ?_))))
  apply Probability.PMF.ext_bool
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [uniformFin_decide_lt, hsize, Nat.sub_add_cancel hpos, hthreshold,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ProbComp.toReal_eval_bernoulliRat_true, max_eq_left]
  · have hdReal : (0 : ℝ) < denominator := by exact_mod_cast hpos
    rw [div_value]
    simp only [Rat.cast_div, Rat.cast_natCast, Nat.cast_min]
    change min (denominator : ℝ) (numerator : ℝ) / (denominator : ℝ) =
      min ((numerator : ℝ) / (denominator : ℝ)) 1
    rw [← min_div_div_right hdReal.le, div_self hdReal.ne', min_comm]
  · exact_mod_cast (div_pos p.value_pos q.value_pos).le

end Rate

end Cslib.Complexity.SharpNFA
