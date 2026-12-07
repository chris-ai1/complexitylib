/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Basic
import CslibFrontier.Tactic.Realize

/-!
# Witness rows as memory clients
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- One step of the witness scan over `(row, col)`: test source `i` and keep the first hit. -/
def witnessStep : (ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((row, col), (i, found)) => do
    let a ← Memory.read (row + i)
    let b ← Memory.read (col + i)
    if found = 0 ∧ a ≠ 0 ∧ b ≠ 0 then pure (i + 1, i + 1) else pure (i + 1, found)

/-- The first source set in both the row at `row` and the column at `col`, of length `m`. -/
def witnessEntry : ℕ × ℕ × ℕ → Memory.Prog ℕ
  | (row, col, m) => do
    let r ← iterate witnessStep (row, col) m (0, 0)
    pure r.2

theorem realizes_witnessStep :
    Realizes .exact witnessStep WordEncoding.encode WordEncoding.encode
      (fun w d s => d.1.1 + d.2.1 < s.frontier ∧ d.1.2 + d.2.1 < s.frontier ∧
        Fits w (d.2.1 + 1))
      (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨h1, h2, h3⟩ := h
    have hfront := hmem.frontier_fits
    first
    | exact h3
    | exact hfront.of_le h1.le
    | exact hfront.of_le h2.le

def witnessStepSafe (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  d.1.1 + d.2.1 < s.frontier ∧ d.1.2 + d.2.1 < s.frontier ∧ Fits w (d.2.1 + 1)

/-- The scan reads `2 * m` cells, changes nothing and returns the first common index. -/
theorem witnessEntry_loop {w row col m : ℕ} {s : Memory.State}
    (hrow : row + m ≤ s.frontier) (hcol : col + m ≤ s.frontier) (hm : Fits w m) :
    iterationSafe witnessStep witnessStepSafe w (row, col) m (0, 0) s ∧
    Memory.FramedTriple w s (iterate witnessStep (row, col) m (0, 0)) (2 * m) ∅ fun r t =>
      r = (m, firstIndex (fun i => s.mem (row + i) ≠ 0 && s.mem (col + i) ≠ 0) m) ∧ t = s := by
  refine Memory.FramedTriple.iterate (a₀ := (0, 0)) (fun k (a : ℕ × ℕ) t => k ≤ m ∧ a = (k,
      firstIndex (fun i => s.mem (row + i) ≠ 0 && s.mem (col + i) ≠ 0) k) ∧ t = s)
    ⟨Nat.zero_le _, rfl, rfl⟩ (fun k hk a t ⟨_, ha, ht⟩ _ => ?_) fun a t ⟨_, ha, ht⟩ _ => ⟨ha, ht⟩
  subst ha ht
  refine ⟨by dsimp only [witnessStepSafe]; exact ⟨by omega, by omega, hm.of_le (by omega)⟩, ?_⟩
  dsimp only [witnessStep]
  framed_triple
  all_goals
    refine ⟨hk, ?_, rfl⟩
    simp only [firstIndex, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs
    simp_all

theorem realizes_witnessEntry :
    Realizes .exact witnessEntry WordEncoding.encode WordEncoding.encode
      (fun w d s => d.1 + d.2.2 ≤ s.frontier ∧ d.2.1 + d.2.2 ≤ s.frontier ∧ Fits w d.2.2)
      (fun _ _ => 0) := by
  realize [realizes_witnessStep]
  obtain ⟨h1, h2, h3⟩ := h
  exact iterationSafe_imp (witnessEntry_loop h1 h2 h3).1 (fun _ => rfl) fun _ _ h => h

/-- The witness scan returns the first common index and leaves memory unchanged. -/
theorem witnessEntry_spec {w row col m : ℕ} {s : Memory.State}
    (hrow : row + m ≤ s.frontier) (hcol : col + m ≤ s.frontier) (hm : Fits w m) :
    Memory.FramedTriple w s (witnessEntry (row, col, m)) (2 * m) ∅ fun r t =>
      r = firstIndex (fun i => s.mem (row + i) ≠ 0 && s.mem (col + i) ≠ 0) m ∧ t = s := by
  dsimp only [witnessEntry]
  exact Memory.FramedTriple.call_eq (witnessEntry_loop hrow hcol hm).2 subset_rfl
    (c₂ := 0) (Memory.FramedTriple.pure ⟨rfl, rfl⟩)

/-- Write the witness entry of each destination column `j < m` of the matrix at `col` to
`out + j`. -/
def witnessRowStep : (ℕ × ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((row, col, m, out), j) => do
    let v ← witnessEntry (row, col + m * j, m)
    Memory.write (out + j) v
    pure (j + 1)

/-- The witness row of the row at `row` for the column matrix at `col`, written to `out`. -/
def witnessRow : ℕ × ℕ × ℕ × ℕ → Memory.Prog ℕ
  | (row, col, m, out) => iterate witnessRowStep (row, col, m, out) m 0

def witnessRowStepSafe (w : ℕ) (d : (ℕ × ℕ × ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  d.1.1 + d.1.2.2.1 ≤ s.frontier ∧ d.1.2.1 + d.1.2.2.1 * d.2 + d.1.2.2.1 ≤ s.frontier ∧
    Fits w d.1.2.2.1 ∧ d.1.2.2.2 + d.2 < s.frontier ∧ Fits w (d.2 + 1)

theorem realizes_witnessRowStep :
    Realizes .exact witnessRowStep WordEncoding.encode WordEncoding.encode witnessRowStepSafe
      (fun _ _ => 0) := by
  realize [realizes_witnessEntry]
  all_goals
    obtain ⟨⟨row, col, m, out⟩, j⟩ := d
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    dsimp only at *
    have hfront := hmem.frontier_fits
    first
    | exact h3
    | exact h5
    | exact h1
    | exact h2
    | exact hfront.of_le (by omega)

/-- Each destination costs its scan and one write; only the output row changes. -/
theorem witnessRow_loop {w row col m out : ℕ} {s : Memory.State}
    (hrow : row + m ≤ s.frontier) (hcol : col + m * m ≤ s.frontier)
    (hout : out + m ≤ s.frontier) (hdr : out + m ≤ row ∨ row + m ≤ out)
    (hdc : out + m ≤ col ∨ col + m * m ≤ out) (hm : Fits w m) :
    iterationSafe witnessRowStep witnessRowStepSafe w (row, col, m, out) m 0 s ∧
    Memory.FramedTriple w s (witnessRow (row, col, m, out)) ((2 * m + 1) * m)
      (Set.Ico out (out + m)) fun r t => r = m ∧ t.frontier = s.frontier ∧
        ∀ j < m, t.mem (out + j) =
          firstIndex (fun i => s.mem (row + i) ≠ 0 && s.mem (col + m * j + i) ≠ 0) m := by
  have hfit := hm
  refine Memory.FramedTriple.iterate (a₀ := 0) (fun k (a : ℕ) t => k ≤ m ∧ a = k ∧
      t.frontier = s.frontier ∧ ∀ j < k, t.mem (out + j) =
        firstIndex (fun i => s.mem (row + i) ≠ 0 && s.mem (col + m * j + i) ≠ 0) m)
    ⟨Nat.zero_le _, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk a t ⟨_, ha, htf, hset⟩ hmod => ?_)
    fun a t ⟨_, ha, htf, hset⟩ _ => ⟨ha, htf, hset⟩
  subst ha
  have hkm : m * a + m ≤ m * m := by nlinarith
  have hsame : ∀ a, a < s.frontier → (a < out ∨ out + m ≤ a) → t.mem a = s.mem a :=
    fun a ha hne => hmod.mem_eq_of_not_mem ha (by simp only [Set.mem_Ico]; omega)
  have hentry := witnessEntry_spec (w := w) (s := t) (row := row) (col := col + m * a)
    (m := m) (by omega) (by omega) hm
  refine ⟨by
    dsimp only [witnessRowStepSafe]
    exact ⟨by omega, by omega, hm, by omega, hm.of_le (by omega)⟩, ?_⟩
  dsimp only [witnessRowStep]
  framed_triple
  · exact hm.of_le (firstIndex_le _ _)
  · refine ⟨hk, rfl, htf, fun j hj => ?_⟩
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hset j hj
    · rw [Function.update_self]
      exact firstIndex_congr fun i hi => by
        rw [hsame _ (by omega) (by omega), hsame _ (by nlinarith) (by omega)]

end Cslib.Complexity.SharpNFA.Client
