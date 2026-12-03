/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Basic
public import CslibFrontier.Computability.WordRAM.SymbolicExec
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

private def both (x : Data 9) (i : ℕ) : Bool :=
  x.mem (x.regs 0 + i) != 0 && x.mem (x.regs 1 + i) != 0

private theorem scanStep_spec {w : ℕ} (x : Data 9) (remaining : ℕ)
    (hlen : x.regs 2 = remaining + 1) (hone : x.regs 3 = 1) (hzero : x.regs 8 = 0)
    (hfit₀ : Fits w (x.regs 0 + (remaining + 1)))
    (hfit₁ : Fits w (x.regs 1 + (remaining + 1)))
    (hbool₀ : x.mem (x.regs 0 + remaining) ≤ 1) (hbool₁ : x.mem (x.regs 1 + remaining) ≤ 1) :
    ∃ y, ExecWithin w scanStep x y 10 ∧ y.mem = x.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = remaining ∧
      y.regs 3 = 1 ∧ y.regs 8 = 0 ∧
      y.regs 4 = if both x remaining then remaining + 1 else x.regs 4 := by
  let base₀ := x.regs 0
  let base₁ := x.regs 1
  let left := x.mem (base₀ + remaining)
  let right := x.mem (base₁ + remaining)
  have hc : Fits w remaining :=
    (show remaining ≤ x.regs 0 + (remaining + 1) by omega).trans_lt hfit₀
  have ha₀ : Fits w (base₀ + remaining) := (Nat.add_le_add_left (by omega) _).trans_lt hfit₀
  have ha₁ : Fits w (base₁ + remaining) := (Nat.add_le_add_left (by omega) _).trans_lt hfit₁
  have hand : left &&& right = if both x remaining then 1 else 0 := by
    change left ≤ 1 at hbool₀
    change right ≤ 1 at hbool₁
    unfold both
    change left &&& right = if left != 0 && right != 0 then 1 else 0
    interval_cases left <;> interval_cases right <;> decide
  have hbit : Fits w 1 := (show 1 ≤ x.regs 0 + (remaining + 1) by omega).trans_lt hfit₀
  have hv : Fits w (left &&& right) := by
    rw [hand]
    by_cases h : both x remaining = true
    · rwa [ite_eq_left h]
    · rw [ite_eq_right h]
      exact fits_zero w
  apply WP.exists_execWithin
  unfold scanStep
  refine WP.seq (WP.bin hlen hone (by simp [BinOp.eval]) hc ?_)
  refine WP.seq (WP.bin (v := base₀ + remaining) (i := 0) (j := 5)
    (by simp [Data.set_regs, base₀]) (by simp [Data.set_regs]) rfl ha₀ ?_)
  refine WP.seq (WP.bin (v := base₁ + remaining) (i := 1) (j := 5)
    (by simp [Data.set_regs, base₁]) (by simp [Data.set_regs]) rfl ha₁ ?_)
  refine WP.seq (WP.load (u := base₀ + remaining) (v := left) (by simp [Data.set_regs]) rfl ?_)
  refine WP.seq (WP.load (u := base₁ + remaining) (v := right) (by simp [Data.set_regs]) rfl ?_)
  refine WP.seq (WP.bin (i := 6) (j := 7) (by simp [Data.set_regs]) (by simp [Data.set_regs])
    rfl hv ?_)
  apply WP.seq
  apply WP.branch_lt (a := 0) (b := left &&& right)
    (by simp [Data.set_regs, hzero]) (by simp [Data.set_regs])
  · intro h
    have hb : both x remaining = true := by
      by_contra hb
      simp [hand, hb] at h
    refine WP.copy (v := remaining + 1) (by simp [Data.set_regs, hlen]) ?_
    refine WP.copy (v := remaining) (by simp [Data.set_regs]) ?_
    simp [Data.set_regs, hb, hone, hzero]
  · intro h
    have hb : both x remaining = false := by
      by_contra hb
      simp [hand, Bool.eq_true_of_not_eq_false hb] at h
    refine WP.copy (v := x.regs 4) (by simp [Data.set_regs]) ?_
    refine WP.copy (v := remaining) (by simp [Data.set_regs]) ?_
    simp [Data.set_regs, hb, hone, hzero]

private theorem scanLoop_spec {w : ℕ} (x : Data 9) (length : ℕ)
    (hlen : x.regs 2 = length) (hone : x.regs 3 = 1) (hzero : x.regs 8 = 0)
    (hfit₀ : Fits w (x.regs 0 + length)) (hfit₁ : Fits w (x.regs 1 + length))
    (hbool : ∀ i < length, x.mem (x.regs 0 + i) ≤ 1 ∧ x.mem (x.regs 1 + i) ≤ 1) :
    ∃ y, ExecWithin w (.loop (.lt 8 2) scanStep) x y (12 * length + 2) ∧ y.mem = x.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = 0 ∧
      y.regs 4 = (((List.range length).find? (both x)).map Nat.succ).getD (x.regs 4) := by
  induction length generalizing x with
  | zero =>
    have h : ¬(Cond.lt (8 : Fin 9) 2).Holds x := by simp [Cond.Holds, hzero, hlen]
    exact ⟨x, ExecWithin.loop_exit h, rfl, rfl, rfl, hlen, rfl⟩
  | succ k ih =>
    have hk : k < k + 1 := Nat.lt_succ_self k
    obtain ⟨mid, hs, hmem, hbase₀, hbase₁, hrem, hbit, hz, hout⟩ :=
      scanStep_spec x k hlen hone hzero hfit₀ hfit₁ (hbool k hk).1 (hbool k hk).2
    have hfits₀ : Fits w (mid.regs 0 + k) := hbase₀ ▸ (Nat.add_le_add_left hk.le _).trans_lt hfit₀
    have hfits₁ : Fits w (mid.regs 1 + k) := hbase₁ ▸ (Nat.add_le_add_left hk.le _).trans_lt hfit₁
    have hb i (hi : i < k) := hbool i (hi.trans hk)
    obtain ⟨y, hy, hymem, hybase₀, hybase₁, hyrem, hyv⟩ :=
      ih mid hrem hbit hz hfits₀ hfits₁ (fun i hi => by simpa [hmem, hbase₀, hbase₁] using hb i hi)
    have hcond : (Cond.lt (8 : Fin 9) 2).Holds x := by simp [Cond.Holds, hzero, hlen]
    refine ⟨y, (ExecWithin.loop_iter hcond hs hy).mono (by omega), hymem.trans hmem,
      hybase₀.trans hbase₀, hybase₁.trans hbase₁, hyrem, ?_⟩
    have hsame : both mid = both x := by funext i; simp [both, hmem, hbase₀, hbase₁]
    rw [hyv, hsame, hout, List.range_succ, List.find?_append]
    cases (List.range k).find? (both x) with
    | none => cases h : both x k <;> simp [h]
    | some i => rfl

/-- The scan certifies one Boolean-product witness entry with a linear instruction budget.
The two inputs and all memory are preserved. -/
private theorem witnessScan_spec {w : ℕ} (x : Data 9) (length : ℕ) (hlen : x.regs 2 = length)
    (hbit : Fits w 1) (hfit₀ : Fits w (x.regs 0 + length))
    (hfit₁ : Fits w (x.regs 1 + length))
    (hbool : ∀ i < length, x.mem (x.regs 0 + i) ≤ 1 ∧ x.mem (x.regs 1 + i) ≤ 1) :
    ∃ y, ExecWithin w witnessScan x y (12 * length + 5) ∧ y.mem = x.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧
      y.regs 4 = (((List.range length).find? fun i =>
        x.mem (x.regs 0 + i) != 0 && x.mem (x.regs 1 + i) != 0).map Nat.succ).getD 0 := by
  apply WP.exists_execWithin
  unfold witnessScan
  refine WP.seq (WP.const hbit ?_)
  refine WP.seq (WP.const (fits_zero w) ?_)
  refine WP.seq (WP.const (fits_zero w) ?_)
  let start := ((x.set 3 1).set 4 0).set 8 0
  obtain ⟨y, hy, hmem, hbase₀, hbase₁, _, hout⟩ :=
    scanLoop_spec start length (by simp [start, Data.set_regs, hlen])
      (by simp [start, Data.set_regs]) (by simp [start, Data.set_regs])
      (by simpa [start, Data.set_regs] using hfit₀)
      (by simpa [start, Data.set_regs] using hfit₁)
      (fun i hi => by simpa [start, Data.set_regs] using hbool i hi)
  have hsame : both start = both x := by funext i; simp [start, both, Data.set_regs]
  rw [hsame] at hout
  refine WP.of_execWithin hy ?_
  refine ⟨by omega, hmem, by simpa [start, Data.set_regs] using hbase₀,
    by simpa [start, Data.set_regs] using hbase₁, ?_⟩
  change y.regs 4 = (((List.range length).find? (both x)).map Nat.succ).getD 0
  simpa [start, Data.set_regs] using hout

/-- Realize one predecessor lookup from a Boolean row and a labelled incoming column.
The cached witness uses zero as the unoccupied marker. -/
theorem witnessScan_predecessor {w : ℕ} (a : Instance) (row : Fin a.states → Bool)
    (b : Bool) (q : Fin a.states) (x : Data 9) (hlen : x.regs 2 = a.states)
    (hbit : Fits w 1) (hfit₀ : Fits w (x.regs 0 + a.states))
    (hfit₁ : Fits w (x.regs 1 + a.states))
    (hrow : ∀ i : Fin a.states, x.mem (x.regs 0 + i.val) = (row i).toNat)
    (hcol : ∀ i : Fin a.states, x.mem (x.regs 1 + i.val) = (a.transition i b q).toNat) :
    ∃ y, ExecWithin w witnessScan x y (12 * a.states + 5) ∧ y.mem = x.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧
      y.regs 4 = ((a.predecessor row b q).map fun i => i.val + 1).getD 0 := by
  have hbool (i : ℕ) (hi : i < a.states) :
      x.mem (x.regs 0 + i) ≤ 1 ∧ x.mem (x.regs 1 + i) ≤ 1 := by
    let j : Fin a.states := ⟨i, hi⟩
    rw [hrow j, hcol j]
    cases row j <;> cases a.transition j b q <;> decide
  obtain ⟨y, hy, hm, ha, hb, hv⟩ :=
    witnessScan_spec x a.states hlen hbit hfit₀ hfit₁ hbool
  refine ⟨y, hy, hm, ha, hb, hv.trans ?_⟩
  have hlist : (List.finRange a.states).map Fin.val = List.range a.states := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  rw [← hlist, List.find?_map, Instance.predecessor]
  have hfind : (List.finRange a.states).find? (both x ∘ Fin.val) =
      (List.finRange a.states).find? (fun i => row i && a.transition i b q) := by
    apply List.find?_congr rfl
    intro i _
    change (x.mem (x.regs 0 + i.val) != 0 && x.mem (x.regs 1 + i.val) != 0) = _
    rw [hrow, hcol]
    cases row i <;> cases a.transition i b q <;> rfl
  change (((List.finRange a.states).find? (both x ∘ Fin.val)).map Fin.val
    |>.map Nat.succ).getD 0 = _
  rw [hfind, Option.map_map]
  rfl

end Cslib.Complexity.SharpNFA
