/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Basic
public import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.Find
import Mathlib.Tactic.IntervalCases

/-!
# Canonical witness scan

To produce one entry of the predecessor cache, scan a sampled prefix's Boolean reachability
row and a destination's Boolean incoming-transition column. Visiting indices in descending
order and overwriting the result on a hit yields the least matching index. Boolean cells
occupy one word each.
-/

public section

namespace Cslib.Complexity.SharpNFA

open WordRAM

private def scanStep : Code .standard 9 :=
  .seq (.op (.bin .sub 5 2 3)) <|
    .seq (.op (.bin .add 6 0 5)) <|
    .seq (.op (.bin .add 7 1 5)) <|
    .seq (.op (.load 6 6)) <|
    .seq (.op (.load 7 7)) <|
    .seq (.op (.bin .and 6 6 7)) <|
    .seq (.branch (.lt 8 6) (.op (.copy 4 2)) (.op (.copy 4 4)))
      (.op (.copy 2 5))

/-- Read the two bases in registers `0,1` and the length in register `2`. Register `4`
receives the least common nonzero index plus one, or zero when there is no witness. -/
def witnessScan : Code .standard 9 :=
  .seq (.op (.const 3 1)) <|
    .seq (.op (.const 4 0)) <|
    .seq (.op (.const 8 0)) <|
      .loop (.lt 8 2) scanStep

/-- Both Boolean cells at offset `i` of the row and the column are set. -/
private def present (mem : ℕ → ℕ) (row col i : ℕ) : Bool :=
  mem (row + i) != 0 && mem (col + i) != 0

/-- The least offset with both cells set, plus one, or zero when there is none. -/
private def columnWitness (mem : ℕ → ℕ) (row col length : ℕ) : ℕ :=
  (((List.range length).find? (present mem row col)).map Nat.succ).getD 0

private theorem scanStep_spec {w : ℕ} (x : Data 9) (remaining : ℕ)
    (hlen : x.regs 2 = remaining + 1) (hone : x.regs 3 = 1) (hzero : x.regs 8 = 0)
    (hfit₀ : Fits w (x.regs 0 + (remaining + 1)))
    (hfit₁ : Fits w (x.regs 1 + (remaining + 1)))
    (hbool₀ : x.mem (x.regs 0 + remaining) ≤ 1) (hbool₁ : x.mem (x.regs 1 + remaining) ≤ 1) :
    ∃ y, ExecWithin w scanStep x y 10 ∧ y.mem = x.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = remaining ∧
      y.regs 3 = 1 ∧ y.regs 8 = 0 ∧
      y.regs 4 = if present x.mem (x.regs 0) (x.regs 1) remaining then remaining + 1
        else x.regs 4 := by
  have hand : x.mem (x.regs 0 + remaining) &&& x.mem (x.regs 1 + remaining) =
      if present x.mem (x.regs 0) (x.regs 1) remaining then 1 else 0 := by
    unfold present
    generalize x.mem (x.regs 0 + remaining) = left at hbool₀ ⊢
    generalize x.mem (x.regs 1 + remaining) = right at hbool₁ ⊢
    interval_cases left <;> interval_cases right <;> decide
  apply WP.exists_execWithin
  unfold scanStep
  cases hb : present x.mem (x.regs 0) (x.regs 1) remaining <;>
    simp only [hb, Bool.false_eq_true, ite_false, ite_true] at hand ⊢ <;>
    wram_exec [hlen, hone, hzero, hand] <;> simp [hone, hzero]

private theorem scanLoop_spec {w : ℕ} (x : Data 9) (length : ℕ)
    (hlen : x.regs 2 = length) (hone : x.regs 3 = 1) (hzero : x.regs 8 = 0)
    (hfit₀ : Fits w (x.regs 0 + length)) (hfit₁ : Fits w (x.regs 1 + length))
    (hbool : ∀ i < length, x.mem (x.regs 0 + i) ≤ 1 ∧ x.mem (x.regs 1 + i) ≤ 1) :
    ∃ y, ExecWithin w (.loop (.lt 8 2) scanStep) x y (12 * length + 2) ∧ y.mem = x.mem ∧
      y.regs 4 = (((List.range length).find? (present x.mem (x.regs 0) (x.regs 1))).map
        Nat.succ).getD (x.regs 4) := by
  induction length generalizing x with
  | zero =>
    have h : ¬(Cond.lt (8 : Fin 9) 2).Holds x := by simp [Cond.Holds, hzero, hlen]
    exact ⟨x, ExecWithin.loop_exit h, rfl, rfl⟩
  | succ k ih =>
    have hcond : (Cond.lt (8 : Fin 9) 2).Holds x := by simp [Cond.Holds, hzero, hlen]
    obtain ⟨mid, hs, hmem, hbase₀, hbase₁, hrem, hbit, hz, hout⟩ := scanStep_spec x k hlen hone
      hzero hfit₀ hfit₁ (hbool k k.lt_succ_self).1 (hbool k k.lt_succ_self).2
    obtain ⟨y, hy, hymem, hyv⟩ := ih mid hrem hbit hz
      (hbase₀ ▸ hfit₀.of_le (by omega)) (hbase₁ ▸ hfit₁.of_le (by omega))
      (fun i hi => by rw [hmem, hbase₀, hbase₁]; exact hbool i (by omega))
    refine ⟨y, (ExecWithin.loop_iter hcond hs hy).mono (by omega), hymem.trans hmem, ?_⟩
    rw [hyv, hmem, hbase₀, hbase₁, hout, List.range_succ, List.find?_append]
    cases (List.range k).find? (present x.mem (x.regs 0) (x.regs 1)) with
    | none => cases h : present x.mem (x.regs 0) (x.regs 1) k <;> simp [h]
    | some i => rfl

/-- The scan certifies one Boolean-product witness entry with a linear instruction budget.
All memory is preserved. -/
private theorem witnessScan_spec {w : ℕ} (x : Data 9) (length : ℕ) (hlen : x.regs 2 = length)
    (hbit : Fits w 1) (hfit₀ : Fits w (x.regs 0 + length))
    (hfit₁ : Fits w (x.regs 1 + length))
    (hbool : ∀ i < length, x.mem (x.regs 0 + i) ≤ 1 ∧ x.mem (x.regs 1 + i) ≤ 1) :
    ∃ y, ExecWithin w witnessScan x y (12 * length + 5) ∧ y.mem = x.mem ∧
      y.regs 4 = columnWitness x.mem (x.regs 0) (x.regs 1) length := by
  apply WP.exists_execWithin
  unfold witnessScan
  wram_exec
  wram_call (scanLoop_spec (w := w) _ length) [hlen, hfit₀, hfit₁, hbool] with y ⟨hmem, hout⟩
  wram_simp at hmem hout
  exact ⟨by omega, hmem, hout⟩

private theorem columnWitness_predecessor (a : Instance) (row : Fin a.states → Bool)
    (b : Bool) (q : Fin a.states) (mem : ℕ → ℕ) (rowBase colBase : ℕ)
    (hrow : ∀ i : Fin a.states, mem (rowBase + i.val) = (row i).toNat)
    (hcol : ∀ i : Fin a.states, mem (colBase + i.val) = (a.transition i b q).toNat) :
    columnWitness mem rowBase colBase a.states =
      ((a.predecessor row b q).map fun i => i.val + 1).getD 0 := by
  rw [columnWitness, ← List.map_coe_finRange_eq_range, List.find?_map, Option.map_map,
    Instance.predecessor]
  congr 2
  refine List.find?_congr rfl fun i _ => ?_
  simp only [present, Function.comp_apply, hrow, hcol]
  cases row i <;> cases a.transition i b q <;> rfl

private def scanColumnStep : Code .standard 14 :=
  .seq (.op (.copy 2 9)) <|
    .seq (witnessScan.rename (Fin.castLE (by decide))) <|
    .seq (.op (.store 10 4)) <|
    .seq (.op (.bin .add 10 10 13)) <|
    .seq (.op (.bin .add 1 1 9)) (.op (.bin .sub 11 11 13))

private theorem scanColumnStep_spec {w : ℕ} (x : Data 14) (length k : ℕ)
    (hlen : x.regs 9 = length) (hrem : x.regs 11 = k + 1)
    (hz : x.regs 12 = 0) (hone : x.regs 13 = 1)
    (hrow : Fits w (x.regs 0 + length)) (hcol : Fits w (x.regs 1 + length))
    (hout : Fits w (x.regs 10 + (k + 1)))
    (hbool : ∀ i < length, x.mem (x.regs 0 + i) ≤ 1 ∧ x.mem (x.regs 1 + i) ≤ 1) :
    ∃ y, ExecWithin w scanColumnStep x y (12 * length + 10) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 + length ∧ y.regs 9 = length ∧
      y.regs 10 = x.regs 10 + 1 ∧ y.regs 11 = k ∧ y.regs 12 = 0 ∧ y.regs 13 = 1 ∧
      y.mem = (x.write (x.regs 10) (columnWitness x.mem (x.regs 0) (x.regs 1) length)).mem := by
  have hbit : Fits w 1 := hout.of_le (by omega)
  apply WP.exists_execWithin
  unfold scanColumnStep
  wram_exec [hlen]
  wram_call (witnessScan_spec (w := w) _ length) renamed (Fin.castLE_injective _)
    [hlen, hbit, hrow, hcol, hbool] with y ⟨⟨hmem, h4⟩, -⟩
  wram_simp [Fin.reduceCastLE] at hmem h4
  have h0 : y.regs 0 = x.regs 0 := by regs_frame
  have h1 : y.regs 1 = x.regs 1 := by regs_frame
  have h9 : y.regs 9 = length := by regs_frame
  have h10 : y.regs 10 = x.regs 10 := by regs_frame
  have h11 : y.regs 11 = k + 1 := by regs_frame
  have h12 : y.regs 12 = 0 := by regs_frame
  have h13 : y.regs 13 = 1 := by regs_frame
  wram_exec [h1, h4, h9, h10, h11, h13]
  simp [h0, h9, h12, h13, hmem]

private def scanColumnLoop : Code .standard 14 :=
  .loop (.lt 12 11) scanColumnStep

private theorem columnWitness_congr {f g : ℕ → ℕ} (row col length : ℕ)
    (hrow : ∀ i < length, f (row + i) = g (row + i))
    (hcol : ∀ i < length, f (col + i) = g (col + i)) :
    columnWitness f row col length = columnWitness g row col length := by
  have he (i : ℕ) (hi : i ∈ List.range length) : present f row col i = present g row col i := by
    rw [present, present, hrow i (List.mem_range.mp hi), hcol i (List.mem_range.mp hi)]
  rw [columnWitness, columnWitness, List.find?_congr rfl he]

private theorem scanColumnLoop_spec {w : ℕ} (x : Data 14) (length columns : ℕ)
    (hlen : x.regs 9 = length) (hrem : x.regs 11 = columns)
    (hz : x.regs 12 = 0) (hone : x.regs 13 = 1)
    (hrow : x.regs 0 + length ≤ x.regs 10)
    (hcol : x.regs 1 + length * columns ≤ x.regs 10)
    (hout : Fits w (x.regs 10 + columns))
    (hbool₀ : ∀ i < length, x.mem (x.regs 0 + i) ≤ 1)
    (hbool₁ : ∀ j < columns, ∀ i < length, x.mem (x.regs 1 + length * j + i) ≤ 1) :
    ∃ y, ExecWithin w scanColumnLoop x y (columns * (12 * length + 12) + 2) ∧
      (∀ j < columns, y.mem (x.regs 10 + j) =
        columnWitness x.mem (x.regs 0) (x.regs 1 + length * j) length) ∧
      ∀ a, a < x.regs 10 ∨ x.regs 10 + columns ≤ a → y.mem a = x.mem a := by
  induction columns generalizing x with
  | zero =>
    have h : ¬(Cond.lt (12 : Fin 14) 11).Holds x := by simp [Cond.Holds, hz, hrem]
    exact ⟨x, (ExecWithin.loop_exit h).mono (by omega), by simp, fun _ _ => rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ] at hcol
    have ht : (Cond.lt (12 : Fin 14) 11).Holds x := by simp [Cond.Holds, hz, hrem]
    obtain ⟨mid, hs, h0, h1, h9, h10, h11, h12, h13, hmem⟩ :=
      scanColumnStep_spec x length k hlen hrem hz hone (hout.of_le (by omega))
        (hout.of_le (by omega)) hout
        (fun i hi => ⟨hbool₀ i hi, by simpa using hbool₁ 0 k.succ_pos i hi⟩)
    have hframe (a : ℕ) (ha : a ≠ x.regs 10) : mid.mem a = x.mem a := by
      rw [hmem, Data.write_mem_of_ne ha]
    have hframeCol (j : ℕ) (hj : j ≤ k) (i : ℕ) (hi : i < length) :
        mid.mem (x.regs 1 + length * j + i) = x.mem (x.regs 1 + length * j + i) :=
      hframe _ (by have := Nat.mul_le_mul_left length hj; omega)
    have hcoladdr (j : ℕ) : mid.regs 1 + length * j = x.regs 1 + length * (j + 1) := by
      rw [h1, Nat.mul_succ]
      omega
    obtain ⟨y, hy, hv, hf⟩ := ih mid h9 h11 h12 h13 (by omega) (by omega)
      (hout.of_le (by omega))
      (fun i hi => by rw [h0, hframe _ (by omega)]; exact hbool₀ i hi)
      (fun j hj i hi => by
        rw [hcoladdr, hframeCol (j + 1) hj i hi]
        exact hbool₁ (j + 1) (by omega) i hi)
    refine ⟨y, (ExecWithin.loop_iter ht hs hy).mono (by rw [Nat.succ_mul k]; omega),
      fun j hj => ?_, fun a ha => by rw [hf a (by omega), hframe a (by omega)]⟩
    cases j with
    | zero =>
      rw [hf _ (Or.inl (by omega)), hmem]
      exact Data.write_mem_self ..
    | succ j =>
      rw [show x.regs 10 + (j + 1) = mid.regs 10 + j by omega, hv j (by omega), h0, hcoladdr]
      exact columnWitness_congr _ _ _ (fun i hi => hframe _ (by omega))
        (hframeCol (j + 1) (by omega))

/-- Fill one row of cached witnesses. Registers `0,1` hold the input row and incoming-column
bases, `9` is the column length, `10` is the output base, and `11` is the number of columns.
The columns are contiguous in memory. -/
def witnessRow : Code .standard 14 :=
  .seq (.op (.const 12 0)) (.seq (.op (.const 13 1)) scanColumnLoop)

/-- For one prefix row and one letter, fill every canonical predecessor in state order.
The output uses zero for an absent predecessor. Input cells and other memory are preserved. -/
theorem witnessRow_predecessors {w : ℕ} (a : Instance) (row : Fin a.states → Bool) (b : Bool)
    (x : Data 14) (hlen : x.regs 9 = a.states) (hcols : x.regs 11 = a.states)
    (hbit : Fits w 1) (hout : Fits w (x.regs 10 + a.states))
    (hrowBefore : x.regs 0 + a.states ≤ x.regs 10)
    (hcolBefore : x.regs 1 + a.states * a.states ≤ x.regs 10)
    (hrow : ∀ i : Fin a.states, x.mem (x.regs 0 + i.val) = (row i).toNat)
    (hcol : ∀ q i : Fin a.states,
      x.mem (x.regs 1 + a.states * q.val + i.val) = (a.transition i b q).toNat) :
    ∃ y, ExecWithin w witnessRow x y (a.states * (12 * a.states + 12) + 4) ∧
      (∀ q : Fin a.states, y.mem (x.regs 10 + q.val) =
        ((a.predecessor row b q).map fun i => i.val + 1).getD 0) ∧
      ∀ addr, addr < x.regs 10 ∨ x.regs 10 + a.states ≤ addr → y.mem addr = x.mem addr := by
  have hr (i : ℕ) (hi : i < a.states) : x.mem (x.regs 0 + i) ≤ 1 :=
    (hrow ⟨i, hi⟩).trans_le (Bool.toNat_le _)
  have hc (j : ℕ) (hj : j < a.states) (i : ℕ) (hi : i < a.states) :
      x.mem (x.regs 1 + a.states * j + i) ≤ 1 :=
    (hcol ⟨j, hj⟩ ⟨i, hi⟩).trans_le (Bool.toNat_le _)
  apply WP.exists_execWithin
  unfold witnessRow
  wram_exec
  wram_call (scanColumnLoop_spec (w := w) _ a.states a.states)
    [hlen, hcols, hout, hrowBefore, hcolBefore, hr, hc] with y ⟨hv, hf⟩
  wram_simp at hv hf
  refine ⟨by omega, fun q => ?_, hf⟩
  rw [hv q.val q.isLt]
  exact columnWitness_predecessor a row b q x.mem (x.regs 0) (x.regs 1 + a.states * q.val)
    hrow (hcol q)

end Cslib.Complexity.SharpNFA
