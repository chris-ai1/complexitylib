/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Basic
public import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Call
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

private def columnWitness (mem : ℕ → ℕ) (row col length : ℕ) : ℕ :=
  (((List.range length).find? fun i =>
    mem (row + i) != 0 && mem (col + i) != 0).map Nat.succ).getD 0

private theorem columnWitness_predecessor (a : Instance) (row : Fin a.states → Bool)
    (b : Bool) (q : Fin a.states) (mem : ℕ → ℕ) (rowBase colBase : ℕ)
    (hrow : ∀ i : Fin a.states, mem (rowBase + i.val) = (row i).toNat)
    (hcol : ∀ i : Fin a.states, mem (colBase + i.val) = (a.transition i b q).toNat) :
    columnWitness mem rowBase colBase a.states =
      ((a.predecessor row b q).map fun i => i.val + 1).getD 0 := by
  have hlist : (List.finRange a.states).map Fin.val = List.range a.states := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  let present (i : ℕ) := mem (rowBase + i) != 0 && mem (colBase + i) != 0
  change (((List.range a.states).find? present).map Nat.succ).getD 0 = _
  rw [← hlist, List.find?_map, Instance.predecessor]
  have hfind : (List.finRange a.states).find? (present ∘ Fin.val) =
      (List.finRange a.states).find? (fun i => row i && a.transition i b q) := by
    apply List.find?_congr rfl
    intro i _
    change (mem (rowBase + i.val) != 0 && mem (colBase + i.val) != 0) = _
    rw [hrow, hcol]
    cases row i <;> cases a.transition i b q <;> rfl
  change (((List.finRange a.states).find? (present ∘ Fin.val)).map Fin.val
    |>.map Nat.succ).getD 0 = _
  rw [hfind, Option.map_map]
  rfl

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
  exact columnWitness_predecessor a row b q x.mem (x.regs 0) (x.regs 1) hrow hcol

private def scanBank : Fin 9 → Fin 14 := Fin.castLE (by decide)

private def scanColumnCont : Code .standard 14 :=
  .seq (.op (.store 10 4)) <|
    .seq (.op (.bin .add 10 10 13)) <|
      .seq (.op (.bin .add 1 1 9)) (.op (.bin .sub 11 11 13))

private def scanColumnStep : Code .standard 14 :=
  .seq (.op (.copy 2 9)) (.seq (witnessScan.rename scanBank) scanColumnCont)

private theorem scanColumnStep_spec {w : ℕ} (x : Data 14) (length k : ℕ)
    (hlen : x.regs 9 = length) (hrem : x.regs 11 = k + 1)
    (hz : x.regs 12 = 0) (hone : x.regs 13 = 1) (hfit : Fits w 1)
    (hrow : Fits w (x.regs 0 + length)) (hcol : Fits w (x.regs 1 + length))
    (hout : Fits w (x.regs 10 + 1)) (hfitK : Fits w (x.regs 10 + (k + 1)))
    (hbool : ∀ i < length, x.mem (x.regs 0 + i) ≤ 1 ∧ x.mem (x.regs 1 + i) ≤ 1) :
    ∃ y, ExecWithin w scanColumnStep x y (12 * length + 10) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 + length ∧ y.regs 9 = length ∧
      y.regs 10 = x.regs 10 + 1 ∧ y.regs 11 = k ∧ y.regs 12 = 0 ∧ y.regs 13 = 1 ∧
      y.mem = (x.write (x.regs 10) (columnWitness x.mem (x.regs 0) (x.regs 1) length)).mem := by
  let start := x.set 2 length
  let chosen := columnWitness x.mem (x.regs 0) (x.regs 1) length
  let bank := start.comap scanBank
  have hcopy : ExecWithin w (.op (.copy 2 9) : Code .standard 14) x start 1 := by
    simpa [start, hlen] using (ExecWithin.copy (B := .standard) (x := x)
      (d := (2 : Fin 14)) (s := (9 : Fin 14)) (w := w))
  have hs : ∃ y, ExecWithin w witnessScan bank y (12 * length + 5) ∧
      y.mem = x.mem ∧ y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 4 = chosen := by
    simpa [columnWitness, chosen, bank, start, Data.comap, scanBank, Data.set_regs] using
      witnessScan_spec (w := w) bank length
        (by simp [bank, start, Data.comap, scanBank, Data.set_regs]) hfit
        (by simpa [bank, start, Data.comap, scanBank, Data.set_regs] using hrow)
        (by simpa [bank, start, Data.comap, scanBank, Data.set_regs] using hcol)
        (fun i hi => by simpa [bank, start, Data.comap, scanBank, Data.set_regs] using hbool i hi)
  have hregister (i : Fin 9) (j : Fin 14) (hj : 9 ≤ j.val) : scanBank i ≠ j := by
    intro he
    have hh := congrArg Fin.val he
    change i.val = j.val at hh
    omega
  have hk : Fits w k := (show k ≤ x.regs 10 + (k + 1) by omega).trans_lt hfitK
  unfold scanColumnStep
  rw [show 12 * length + 10 = 1 + (12 * length + 5) + 4 by omega]
  refine ExecWithin.call (f := scanBank) (Fin.castLE_injective _) hcopy hs ?_
  intro y hy hf
  obtain ⟨hmem, h0, h1, h4⟩ := hy
  have hzero : y.regs 0 = x.regs 0 := h0
  have hfirst : y.regs 1 = x.regs 1 := h1
  have hchosen : y.regs 4 = chosen := h4
  have h9 := (hf 9 (fun i => hregister i 9 (by decide))).trans
    (by simpa [start, Data.set_regs] using hlen)
  have h10 := (hf 10 (fun i => hregister i 10 (by decide))).trans
    (show start.regs 10 = x.regs 10 by simp [start, Data.set_regs])
  have h11 := (hf 11 (fun i => hregister i 11 (by decide))).trans
    (by simpa [start, Data.set_regs] using hrem)
  have h12 := (hf 12 (fun i => hregister i 12 (by decide))).trans
    (by simpa [start, Data.set_regs] using hz)
  have h13 := (hf 13 (fun i => hregister i 13 (by decide))).trans
    (by simpa [start, Data.set_regs] using hone)
  have hmemory : y.mem = x.mem := hmem
  apply WP.exists_execWithin
  unfold scanColumnCont
  refine WP.seq (WP.store h10 hchosen ?_)
  refine WP.seq (WP.bin (by simp [Data.write_regs_apply, h10])
    (by simp [Data.write_regs_apply, h13]) rfl hout ?_)
  refine WP.seq (WP.bin (by simp [Data.set_regs, hfirst])
    (by simp [Data.set_regs, h9]) rfl hcol ?_)
  refine WP.bin (u := k + 1) (b' := 1) (by simp [Data.set_regs, h11])
    (by simp [Data.set_regs, h13]) ?_ hk ?_
  · simp [BinOp.eval]
  · simp [Data.set_regs, hzero, h9, h12, h13, hmemory, chosen]

private def scanColumnLoop : Code .standard 14 :=
  .loop (.lt 12 11) scanColumnStep

private theorem columnWitness_congr {f g : ℕ → ℕ} (row col length : ℕ)
    (hrow : ∀ i < length, f (row + i) = g (row + i))
    (hcol : ∀ i < length, f (col + i) = g (col + i)) :
    columnWitness f row col length = columnWitness g row col length := by
  unfold columnWitness
  have he : ((List.range length).find? fun i =>
      f (row + i) != 0 && f (col + i) != 0) = ((List.range length).find? fun i =>
      g (row + i) != 0 && g (col + i) != 0) := by
    refine List.find?_congr rfl fun i hi => ?_
    rw [hrow i (List.mem_range.mp hi), hcol i (List.mem_range.mp hi)]
  rw [he]

private theorem scanColumnLoop_spec {w : ℕ} (x : Data 14) (length columns : ℕ)
    (hlen : x.regs 9 = length) (hrem : x.regs 11 = columns)
    (hz : x.regs 12 = 0) (hone : x.regs 13 = 1) (hfit : Fits w 1)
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
    refine ⟨x, ?_, fun j hj => (Nat.not_lt_zero j hj).elim, fun _ _ => rfl⟩
    simpa only [scanColumnLoop, Nat.zero_mul, Nat.zero_add] using
      (ExecWithin.loop_exit (w := w) (body := scanColumnStep) h)
  | succ k ih =>
    rw [Nat.mul_succ] at hcol
    change x.regs 10 + (k + 1) < 2 ^ w at hout
    have hrfit : Fits w (x.regs 0 + length) := hrow.trans_lt (by omega)
    have hcfit : Fits w (x.regs 1 + length) := (show _ ≤ x.regs 10 by omega).trans_lt (by omega)
    have hofit : Fits w (x.regs 10 + 1) := (show _ ≤ x.regs 10 + (k + 1) by omega).trans_lt hout
    obtain ⟨mid, hs, h0, h1, h9, h10, h11, h12, h13, hmem⟩ :=
      scanColumnStep_spec x length k hlen hrem hz hone hfit hrfit hcfit hofit hout
        (fun i hi => ⟨hbool₀ i hi, by simpa using hbool₁ 0 (Nat.zero_lt_succ k) i hi⟩)
    have hr : mid.regs 0 + length ≤ mid.regs 10 := by omega
    have hc : mid.regs 1 + length * k ≤ mid.regs 10 := by omega
    have ho : Fits w (mid.regs 10 + k) := by rwa [h10, Nat.add_right_comm]
    have hframe (a : ℕ) (ha : a ≠ x.regs 10) : mid.mem a = x.mem a := by
      rw [hmem, Data.write_mem_of_ne ha]
    have hframeRow (i : ℕ) (hi : i < length) : mid.mem (x.regs 0 + i) = x.mem (x.regs 0 + i) :=
      hframe _ (by omega)
    have hframeCol (j : ℕ) (hj : j < k + 1) (i : ℕ) (hi : i < length) :
        mid.mem (x.regs 1 + length * j + i) = x.mem (x.regs 1 + length * j + i) := by
      have hh := Nat.mul_le_mul_left length (Nat.le_of_lt_succ hj)
      exact hframe _ (by omega)
    have hcoladdr (j i : ℕ) :
        mid.regs 1 + length * j + i = x.regs 1 + length * (j + 1) + i := by
      rw [h1, Nat.mul_succ]
      omega
    obtain ⟨y, hy, hv, hf⟩ := ih mid h9 h11 h12 h13 hr hc ho
      (fun i hi => by rw [h0, hframeRow i hi]; exact hbool₀ i hi)
      (fun j hj i hi => by
        rw [hcoladdr, hframeCol (j + 1) (by omega) i hi]
        exact hbool₁ (j + 1) (by omega) i hi)
    have ht : (Cond.lt (12 : Fin 14) 11).Holds x := by simp [Cond.Holds, hz, hrem]
    refine ⟨y, (ExecWithin.loop_iter ht hs hy).mono ?_, ?_, ?_⟩
    · rw [Nat.succ_mul k (12 * length + 12)]
      omega
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, hf _ (Or.inl (by omega)), hmem, Data.write_mem_self,
          Nat.mul_zero, Nat.add_zero]
      | succ j =>
        rw [show x.regs 10 + (j + 1) = mid.regs 10 + j by omega, hv j (by omega), h0]
        have hbase : mid.regs 1 + length * j = x.regs 1 + length * (j + 1) := by
          simpa using hcoladdr j 0
        rw [hbase]
        exact columnWitness_congr _ _ _ hframeRow (fun i hi => hframeCol (j + 1) hj i hi)
    · intro a ha
      rw [hf a (by omega), hframe a (by omega)]

/-- Fill one row of cached witnesses. Registers `0,1` hold the input row and incoming-column
bases, `9` is the column length, `10` is the output base, and `11` is the number of columns.
The columns are contiguous in memory. -/
def witnessRow : Code .standard 14 :=
  .seq (.op (.const 12 0)) (.seq (.op (.const 13 1)) scanColumnLoop)

private theorem witnessRow_spec {w : ℕ} (x : Data 14) (length columns : ℕ)
    (hlen : x.regs 9 = length) (hrem : x.regs 11 = columns) (hfit : Fits w 1)
    (hrow : x.regs 0 + length ≤ x.regs 10)
    (hcol : x.regs 1 + length * columns ≤ x.regs 10)
    (hout : Fits w (x.regs 10 + columns))
    (hbool₀ : ∀ i < length, x.mem (x.regs 0 + i) ≤ 1)
    (hbool₁ : ∀ j < columns, ∀ i < length, x.mem (x.regs 1 + length * j + i) ≤ 1) :
    ∃ y, ExecWithin w witnessRow x y (columns * (12 * length + 12) + 4) ∧
      (∀ j < columns, y.mem (x.regs 10 + j) =
        columnWitness x.mem (x.regs 0) (x.regs 1 + length * j) length) ∧
      ∀ a, a < x.regs 10 ∨ x.regs 10 + columns ≤ a → y.mem a = x.mem a := by
  apply WP.exists_execWithin
  unfold witnessRow
  refine WP.seq (WP.const (fits_zero w) ?_)
  refine WP.seq (WP.const hfit ?_)
  let start := (x.set 12 0).set 13 1
  obtain ⟨y, hy, hmem, hframe⟩ := scanColumnLoop_spec start length columns
    (by simpa [start, Data.set_regs] using hlen)
    (by simpa [start, Data.set_regs] using hrem)
    (by simp [start, Data.set_regs]) (by simp [start, Data.set_regs]) hfit
    (by simpa [start, Data.set_regs] using hrow)
    (by simpa [start, Data.set_regs] using hcol)
    (by simpa [start, Data.set_regs] using hout)
    (by simpa [start, Data.set_regs] using hbool₀)
    (by simpa [start, Data.set_regs] using hbool₁)
  refine WP.of_execWithin hy ⟨by omega, ?_, ?_⟩
  · simpa [start, Data.set_regs] using hmem
  · simpa [start, Data.set_regs] using hframe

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
  have hr (i : ℕ) (hi : i < a.states) : x.mem (x.regs 0 + i) ≤ 1 := by
    let j : Fin a.states := ⟨i, hi⟩
    rw [hrow j]
    cases row j <;> decide
  have hc (j : ℕ) (hj : j < a.states) (i : ℕ) (hi : i < a.states) :
      x.mem (x.regs 1 + a.states * j + i) ≤ 1 := by
    let p : Fin a.states := ⟨i, hi⟩
    let q : Fin a.states := ⟨j, hj⟩
    rw [hcol q p]
    cases a.transition p b q <;> decide
  obtain ⟨y, hy, hv, hf⟩ := witnessRow_spec x a.states a.states hlen hcols hbit
    hrowBefore hcolBefore hout hr hc
  refine ⟨y, hy, fun q => ?_, hf⟩
  rw [hv q.val q.isLt]
  exact columnWitness_predecessor a row b q x.mem (x.regs 0) (x.regs 1 + a.states * q.val)
    hrow (hcol q)

end Cslib.Complexity.SharpNFA
