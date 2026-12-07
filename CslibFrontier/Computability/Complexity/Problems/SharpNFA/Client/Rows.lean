/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Tactic.Realize

/-!
# Witness rows and the live table as memory clients

`witnessEntry` scans a Boolean row and one destination column for the first common source;
`witnessRow` does so for every destination of one letter's matrix, and `membershipRow` writes the
union of the nonzero patterns of two rows. `liveTable` builds the reachability rows of lengths
`0, …, n` from the start indicator by one pair of witness rows and one union per layer.

## Main definitions

* `witnessEntry`, `witnessRow`, `membershipRow`, `liveTable`: the clients.
* `LiveHolds`: the live table is in memory.

## Main results

* `realizes_witnessEntry`, `realizes_witnessRow`, `realizes_membershipRow`, `realizes_liveTable`:
  `Realizes .exact` certificates built by `realize`.
* `witnessRow_spec`: a witness row is `optionWord ∘ Instance.predecessor`.
* `liveTable_spec`: the table holds `Instance.reachableAtLength`, at cost
  `m + n * (4 m² + 5 m)`.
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

/-- The geometric precondition of `witnessRow (row, col, m, out)`: the row, the matrix and the
output are allocated, and the output is disjoint from the two others. -/
def WitnessRowFits (w : ℕ) : ℕ × ℕ × ℕ × ℕ → Memory.State → Prop
  | (row, col, m, out), s =>
    row + m ≤ s.frontier ∧ col + m * m ≤ s.frontier ∧ out + m ≤ s.frontier ∧
      (out + m ≤ row ∨ row + m ≤ out) ∧ (out + m ≤ col ∨ col + m * m ≤ out) ∧ Fits w m

/-- Each step writes one cell, which pays for the loop control. -/
theorem one_le_memoryCost_witnessRowStep (d : (ℕ × ℕ × ℕ × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (witnessRowStep d) s := by
  obtain ⟨⟨row, col, m, out⟩, j⟩ := d
  dsimp only [witnessRowStep]
  rw [memoryCost_bind', memoryCost_bind', memoryCost_write]
  omega

theorem realizes_witnessRow :
    Realizes .exact witnessRow WordEncoding.encode WordEncoding.encode WitnessRowFits
      (fun _ _ => 0) := by
  realize [realizes_witnessRowStep, one_le_memoryCost_witnessRowStep]
  obtain ⟨row, col, m, out⟩ := d
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact iterationSafe_imp (witnessRow_loop h1 h2 h3 h4 h5 h6).1 (fun _ => rfl) fun _ _ h => h

/-- The witness row of a row for the matrix of one letter: entry `j` is the first witnessing
predecessor of `j`. -/
theorem witnessRow_spec (x : Instance) {cols : Bool → ℕ} (b : Bool) {w row out : ℕ}
    {s : Memory.State} (hcols : ColumnsHold x cols s.mem)
    (h : WitnessRowFits w (row, cols b, x.states, out) s) :
    Memory.FramedTriple w s (witnessRow (row, cols b, x.states, out))
      ((2 * x.states + 1) * x.states) (Set.Ico out (out + x.states)) fun r t =>
        r = x.states ∧ t.frontier = s.frontier ∧ ∀ j : Fin x.states,
          t.mem (out + j.val) = optionWord (x.predecessor (rowAt s.mem row x.states) b j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine (witnessRow_loop h1 h2 h3 h4 h5 h6).2.mono le_rfl fun r t hq => ?_
  obtain ⟨hr, hf, hj⟩ := hq
  refine ⟨hr, hf, fun j => (hj j j.isLt).trans ?_⟩
  exact firstIndex_predecessor x hcols _ (fun i => s.mem (row + i))
    (fun _ _ => decide_eq_true_iff.symm) b j

/-- Write `1` to `out + j` when one of the cells `a + j` and `b + j` is nonzero, else `0`. -/
def membershipStep : (ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((a, b, out), j) => do
    let u ← Memory.read (a + j)
    let v ← Memory.read (b + j)
    if u = 0 ∧ v = 0 then Memory.write (out + j) 0 else Memory.write (out + j) 1
    pure (j + 1)

/-- The union of the nonzero patterns of the rows at `a` and `b`, of length `m`, written as a
Boolean row to `out`. With `a = b` this is the membership row of one witness row. -/
def membershipRow : ℕ × ℕ × ℕ × ℕ → Memory.Prog ℕ
  | (a, b, out, m) => iterate membershipStep (a, b, out) m 0

theorem realizes_membershipStep :
    Realizes .exact membershipStep WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2.1 + d.2) ∧ Fits w (d.1.2.2 + d.2) ∧
        Fits w (d.2 + 1))
      (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := h
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h4.of_le (by omega)

/-- The precondition of `membershipRow (a, b, out, m)`. -/
def MembershipRowFits (w : ℕ) : ℕ × ℕ × ℕ × ℕ → Memory.State → Prop
  | (a, b, out, m), s =>
    a + m ≤ s.frontier ∧ b + m ≤ s.frontier ∧ out + m ≤ s.frontier ∧
      (out + m ≤ a ∨ a + m ≤ out) ∧ (out + m ≤ b ∨ b + m ≤ out) ∧ Fits w m

/-- The membership row costs three operations per cell and changes only the output row. -/
theorem membershipRow_loop {w a b out m : ℕ} {s : Memory.State}
    (h : MembershipRowFits w (a, b, out, m) s) (hfront : Fits w s.frontier) :
    iterationSafe membershipStep (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2.1 + d.2) ∧
        Fits w (d.1.2.2 + d.2) ∧ Fits w (d.2 + 1)) w (a, b, out) m 0 s ∧
    Memory.FramedTriple w s (membershipRow (a, b, out, m)) (3 * m) (Set.Ico out (out + m))
      fun r t => r = m ∧ t.frontier = s.frontier ∧ ∀ j < m,
        t.mem (out + j) = if s.mem (a + j) = 0 ∧ s.mem (b + j) = 0 then 0 else 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine Memory.FramedTriple.iterate (a₀ := 0) (fun k (i : ℕ) t => k ≤ m ∧ i = k ∧
      t.frontier = s.frontier ∧ ∀ j < k,
        t.mem (out + j) = if s.mem (a + j) = 0 ∧ s.mem (b + j) = 0 then 0 else 1)
    ⟨Nat.zero_le _, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk i t ⟨_, hi, htf, hset⟩ hmod => ?_)
    fun i t ⟨_, hi, htf, hset⟩ _ => ⟨hi, htf, hset⟩
  subst hi
  have hsame : ∀ c, c < s.frontier → (c < out ∨ out + m ≤ c) → t.mem c = s.mem c :=
    fun c hc hne => hmod.mem_eq_of_not_mem hc (by simp only [Set.mem_Ico]; omega)
  refine ⟨by
    dsimp only
    exact ⟨hfront.of_le (by omega), hfront.of_le (by omega), hfront.of_le (by omega),
      h6.of_le (by omega)⟩, ?_⟩
  dsimp only [membershipStep]
  framed_triple
  all_goals
    rename_i hc
    rw [hsame (a + i) (by omega) (by omega), hsame (b + i) (by omega) (by omega)] at hc
    refine ⟨hk, rfl, htf, fun j hj => ?_⟩
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hset j hj
    · rw [Function.update_self]
      first | exact (ite_eq_left hc).symm | exact (ite_eq_right hc).symm

theorem one_le_memoryCost_membershipStep (d : (ℕ × ℕ × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (membershipStep d) s := by
  obtain ⟨⟨a, b, out⟩, j⟩ := d
  dsimp only [membershipStep]
  rw [memoryCost_bind', memoryCost_read]
  omega

theorem realizes_membershipRow :
    Realizes .exact membershipRow WordEncoding.encode WordEncoding.encode MembershipRowFits
      (fun _ _ => 0) := by
  realize [realizes_membershipStep, one_le_memoryCost_membershipStep]
  obtain ⟨a, b, out, m⟩ := d
  exact iterationSafe_imp (membershipRow_loop h hmem.frontier_fits).1 (fun _ => rfl) fun _ _ h => h

/-! ## The live table -/

/-- Write the indicator of `start` at `out + j`. -/
def initialRowStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((start, out), j) => do
    if j = start then Memory.write (out + j) 1 else Memory.write (out + j) 0
    pure (j + 1)

/-- Row `d + 1` of the live table from row `d`, through the two witness rows in `scratch`. -/
def liveStep : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((m, colF, colT, live, scratch), d) => do
    let _ ← witnessRow (live + m * d, colF, m, scratch)
    let _ ← witnessRow (live + m * d, colT, m, scratch + m)
    let _ ← membershipRow (scratch, scratch + m, live + m * (d + 1), m)
    pure (d + 1)

/-- The arguments of `liveTable`. -/
structure LiveArgs where
  /-- The number of states. -/
  states : ℕ
  /-- The word length. -/
  length : ℕ
  /-- The initial state. -/
  start : ℕ
  /-- The false-letter matrix. -/
  colF : ℕ
  /-- The true-letter matrix. -/
  colT : ℕ
  /-- The table, `(length + 1) * states` cells. -/
  live : ℕ
  /-- Scratch space for two witness rows. -/
  scratch : ℕ

/-- Word encoding of `LiveArgs`. -/
word_enc_structure liveArgsWords : LiveArgs where
  states : wordWords,
  length : wordWords,
  start : wordWords,
  colF : wordWords,
  colT : wordWords,
  live : wordWords,
  scratch : wordWords

/-- Fill the live table: row `d` at `live + states * d` is the reachability row at length `d`. -/
def liveTable (a : LiveArgs) : Memory.Prog ℕ := do
  let _ ← iterate initialRowStep (a.start, a.live) a.states 0
  iterate liveStep (a.states, a.colF, a.colT, a.live, a.scratch) a.length 0

/-- The rows `0, …, depth` of the live table at `live` are the reachability rows. -/
def LiveHolds (x : Instance) (live depth : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ d ≤ depth, rowAt mem (live + x.states * d) x.states = x.reachableAtLength d

/-- The step precondition of the live table: the matrices lie below the table, the table below the
scratch rows, and the scratch rows below the frontier. -/
def LiveStepFits (w : ℕ) : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((m, colF, colT, live, scratch), d), s =>
    colF + m * m ≤ live ∧ colT + m * m ≤ live ∧ live + m * (d + 2) ≤ scratch ∧
      scratch + 2 * m ≤ s.frontier ∧ Fits w m ∧ Fits w (d + 2)

theorem witnessRow_frontier {w : ℕ} {d : ℕ × ℕ × ℕ × ℕ} {s : Memory.State}
    (h : WitnessRowFits w d s) :
    ((Memory.spec 0).clientState s (witnessRow d)).frontier = s.frontier := by
  obtain ⟨row, col, m, out⟩ := d
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact (framedTriple_iff_realization.mp (witnessRow_loop h1 h2 h3 h4 h5 h6).2).2.2.2.2.1

theorem membershipRow_frontier {w : ℕ} {d : ℕ × ℕ × ℕ × ℕ} {s : Memory.State}
    (h : MembershipRowFits w d s) (hfront : Fits w s.frontier) :
    ((Memory.spec 0).clientState s (membershipRow d)).frontier = s.frontier := by
  obtain ⟨a, b, out, m⟩ := d
  exact (framedTriple_iff_realization.mp (membershipRow_loop h hfront).2).2.2.2.2.1

private theorem mul_add_lt_mul {m i j : ℕ} (hi : i < m) (hj : j < m) : m * j + i < m * m :=
  calc m * j + i < m * j + m := by omega
    _ = m * (j + 1) := by ring
    _ ≤ m * m := Nat.mul_le_mul_left m hj

theorem realizes_liveStep :
    Realizes .exact liveStep WordEncoding.encode WordEncoding.encode LiveStepFits
      (fun _ _ => 0) := by
  realize [realizes_witnessRow, realizes_membershipRow]
  all_goals
    obtain ⟨⟨m, colF, colT, live, scratch⟩, d⟩ := d
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    dsimp only at *
    have hfront := hmem.frontier_fits
    have hmd : m * (d + 2) = m * d + m + m := by ring
    have hmd1 : m * (d + 1) = m * d + m := by ring
  · exact hfront.of_le (by omega)
  · exact ⟨by omega, by nlinarith, by omega, by omega, by omega, h5⟩
  · exact hfront.of_le (by omega)
  · have hw : WitnessRowFits w (live + m * d, colF, m, scratch) s :=
      ⟨by omega, by nlinarith, by omega, by omega, by omega, h5⟩
    dsimp only [WitnessRowFits]
    rw [witnessRow_frontier hw]
    exact ⟨by omega, by nlinarith, by omega, by omega, by omega, h5⟩
  · exact hfront.of_le (by nlinarith)
  · exact h6.of_le (by omega)
  · have hw : WitnessRowFits w (live + m * d, colF, m, scratch) s :=
      ⟨by omega, by nlinarith, by omega, by omega, by omega, h5⟩
    have hw' : WitnessRowFits w (live + m * d, colT, m, scratch + m)
        ((Memory.spec 0).clientState s (witnessRow (live + m * d, colF, m, scratch))) := by
      dsimp only [WitnessRowFits]
      rw [witnessRow_frontier hw]
      exact ⟨by omega, by nlinarith, by omega, by omega, by omega, h5⟩
    dsimp only [MembershipRowFits]
    rw [witnessRow_frontier hw', witnessRow_frontier hw]
    exact ⟨by omega, by omega, by omega, by omega, by omega, h5⟩

/-- One layer of the live table: from row `d`, both witness rows and their union as row `d + 1`.
Only row `d + 1` and the scratch rows change. -/
theorem liveStep_spec (x : Instance) {cols : Bool → ℕ} {w live scratch d : ℕ}
    {s : Memory.State} (h : LiveStepFits w ((x.states, cols false, cols true, live, scratch), d) s)
    (hfront : Fits w s.frontier) (hcols : ColumnsHold x cols s.mem)
    (hlive : LiveHolds x live d s.mem) :
    Memory.FramedTriple w s (liveStep ((x.states, cols false, cols true, live, scratch), d))
      (2 * ((2 * x.states + 1) * x.states) + 3 * x.states)
      (Set.Ico (live + x.states * (d + 1)) (scratch + 2 * x.states)) fun r t =>
        r = d + 1 ∧ t.frontier = s.frontier ∧ LiveHolds x live (d + 1) t.mem := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hmd : x.states * (d + 2) = x.states * d + x.states + x.states := by ring
  have hmd1 : x.states * (d + 1) = x.states * d + x.states := by ring
  let S : Set ℕ := Set.Ico (live + x.states * (d + 1)) (scratch + 2 * x.states)
  have hcolsLt : ∀ (b : Bool) (i j : Fin x.states), cols b + x.states * j.val + i.val < live := by
    intro b i j
    have := mul_add_lt_mul i.isLt j.isLt
    cases b <;> omega
  -- Every call keeps the cells below row `d + 1`.
  have hkeep : ∀ {t t' : Memory.State} {T : Set ℕ}, T ⊆ S → t.frontier = s.frontier →
      Memory.Modifies T t t' → ∀ c < live + x.states * (d + 1), t'.mem c = t.mem c :=
    fun hT htf hmod c hc => hmod.mem_eq_of_not_mem (by omega) fun hcT => by
      have := (hT hcT).1
      omega
  have hcolsT : ∀ {t : Memory.State}, (∀ c < live + x.states * (d + 1), t.mem c = s.mem c) →
      ColumnsHold x cols t.mem := fun ht b i j =>
    (ht _ (by have := hcolsLt b i j; omega)).trans (hcols b i j)
  refine (?_ : Memory.FramedTriple w s _ ((2 * x.states + 1) * x.states +
    ((2 * x.states + 1) * x.states + (3 * x.states + 0))) S _).mono (by omega) fun _ _ h => h
  dsimp only [liveStep]
  refine Memory.FramedTriple.call (witnessRow_spec x false hcols
    ⟨by omega, by nlinarith, by omega, by omega, by omega, h5⟩)
    (fun c hc => by simp only [S, Set.mem_Ico] at hc ⊢; omega) fun _ t1 ⟨_, hf1, hw1⟩ hm1 => ?_
  have hk1 := hkeep (fun c hc => by simp only [S, Set.mem_Ico] at hc ⊢; omega) rfl hm1
  refine Memory.FramedTriple.call (witnessRow_spec x true (hcolsT hk1)
    ⟨by omega, by nlinarith, by omega, by omega, by omega, h5⟩)
    (fun c hc => by simp only [S, Set.mem_Ico] at hc ⊢; omega) fun _ t2 ⟨_, hf2, hw2⟩ hm2 => ?_
  have hk2 := hkeep (fun c hc => by simp only [S, Set.mem_Ico] at hc ⊢; omega) hf1 hm2
  refine Memory.FramedTriple.call (membershipRow_loop (w := w) (s := t2)
    (a := scratch) (b := scratch + x.states) (out := live + x.states * (d + 1)) (m := x.states)
    ⟨by omega, by omega, by omega, by omega, by omega, h5⟩ (by rw [hf2, hf1]; exact hfront)).2
    (fun c hc => by simp only [S, Set.mem_Ico] at hc ⊢; omega) fun _ t3 ⟨_, hf3, hw3⟩ hm3 => ?_
  have hk3 := hkeep (fun c hc => by simp only [S, Set.mem_Ico] at hc ⊢; omega) (hf2.trans hf1) hm3
  refine Memory.FramedTriple.pure ⟨rfl, hf3.trans (hf2.trans hf1), fun d' hd' => ?_⟩
  funext j
  rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hd') with hd' | rfl
  · rw [← hlive d' (by omega)]
    have hd'' : x.states * d' + x.states ≤ x.states * (d + 1) := by nlinarith
    simp only [rowAt]
    rw [hk3 _ (by omega), hk2 _ (by omega), hk1 _ (by omega)]
  · -- The new row is the union of the two witness rows.
    have hrow1 : rowAt t1.mem (live + x.states * d) x.states =
        rowAt s.mem (live + x.states * d) x.states := by
      funext i
      simp only [rowAt]
      rw [hk1 _ (by omega)]
    have hF : t2.mem (scratch + j.val) = optionWord (x.predecessor
        (x.reachableAtLength d) false j) := by
      rw [hm2.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega), hw1 j,
        hlive d le_rfl]
    have hT : t2.mem (scratch + x.states + j.val) = optionWord (x.predecessor
        (x.reachableAtLength d) true j) := by
      rw [hw2 j, hrow1, hlive d le_rfl]
    simp only [rowAt]
    rw [hw3 j j.isLt, hF, hT]
    change _ = ((x.predecessor (x.reachableAtLength d) false j).isSome ||
      (x.predecessor (x.reachableAtLength d) true j).isSome)
    cases x.predecessor (x.reachableAtLength d) false j <;>
      cases x.predecessor (x.reachableAtLength d) true j <;> simp [optionWord]

theorem realizes_initialRowStep :
    Realizes .exact initialRowStep WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (d.1.2 + d.2) ∧ Fits w (d.2 + 1)) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨h1, h2⟩ := h
    first | exact h1 | exact h2 | exact h2.of_le (by omega)

/-- Row `0` of the live table is the indicator of the initial state. -/
theorem initialRow_loop {w start out m : ℕ} {s : Memory.State}
    (hout : out + m ≤ s.frontier) (hfront : Fits w s.frontier) :
    iterationSafe initialRowStep (fun w d _ => Fits w (d.1.2 + d.2) ∧ Fits w (d.2 + 1)) w
      (start, out) m 0 s ∧
    Memory.FramedTriple w s (iterate initialRowStep (start, out) m 0) (1 * m)
      (Set.Ico out (out + m)) fun r t => r = m ∧ t.frontier = s.frontier ∧
        ∀ j < m, t.mem (out + j) = if j = start then 1 else 0 := by
  refine Memory.FramedTriple.iterate (a₀ := 0) (fun k (i : ℕ) t => k ≤ m ∧ i = k ∧
      t.frontier = s.frontier ∧ ∀ j < k, t.mem (out + j) = if j = start then 1 else 0)
    ⟨Nat.zero_le _, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk i t ⟨_, hi, htf, hset⟩ hmod => ?_)
    fun i t ⟨_, hi, htf, hset⟩ _ => ⟨hi, htf, hset⟩
  subst hi
  refine ⟨by dsimp only; exact ⟨hfront.of_le (by omega), hfront.of_le (by omega)⟩, ?_⟩
  dsimp only [initialRowStep]
  framed_triple
  all_goals
    rename_i hc
    refine ⟨hk, rfl, htf, fun j hj => ?_⟩
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hset j hj
    · rw [Function.update_self]
      first | exact (ite_eq_left hc).symm | exact (ite_eq_right hc).symm

/-- The geometric precondition of `liveTable`: the matrices lie below the table, the table
below the two scratch rows, and these below the frontier. -/
def LiveFits (a : LiveArgs) (s : Memory.State) : Prop :=
  a.colF + a.states * a.states ≤ a.live ∧ a.colT + a.states * a.states ≤ a.live ∧
    a.live + a.states * (a.length + 1) ≤ a.scratch ∧ a.scratch + 2 * a.states ≤ s.frontier ∧
    0 < a.states

/-- The live-table loop from a table whose rows up to `0` hold. -/
theorem liveLoop_spec (x : Instance) {cols : Bool → ℕ} {w n live scratch : ℕ}
    {s : Memory.State}
    (h : LiveFits ⟨x.states, n, x.start, cols false, cols true, live, scratch⟩ s)
    (hfront : Fits w s.frontier) (hcols : ColumnsHold x cols s.mem)
    (hlive : LiveHolds x live 0 s.mem) :
    iterationSafe liveStep LiveStepFits w (x.states, cols false, cols true, live, scratch) n 0 s ∧
    Memory.FramedTriple w s (iterate liveStep (x.states, cols false, cols true, live, scratch) n 0)
      ((2 * ((2 * x.states + 1) * x.states) + 3 * x.states) * n)
      (Set.Ico live (scratch + 2 * x.states)) fun r t =>
        r = n ∧ t.frontier = s.frontier ∧ LiveHolds x live n t.mem := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  have hcolsLt : ∀ (b : Bool) (i j : Fin x.states), cols b + x.states * j.val + i.val < live := by
    intro b i j
    have := mul_add_lt_mul i.isLt j.isLt
    cases b <;> omega
  refine Memory.FramedTriple.iterate (a₀ := 0) (fun k (i : ℕ) t => k ≤ n ∧ i = k ∧
      t.frontier = s.frontier ∧ LiveHolds x live k t.mem)
    ⟨Nat.zero_le _, rfl, rfl, hlive⟩ (fun k hk i t ⟨_, hi, htf, hset⟩ hmod => ?_)
    fun i t ⟨_, hi, htf, hset⟩ _ => ⟨hi, htf, hset⟩
  subst hi
  have hcolsT : ColumnsHold x cols t.mem := fun b i j =>
    (hmod.mem_eq_of_not_mem (by have := hcolsLt b i j; omega) (by
      have := hcolsLt b i j; simp only [Set.mem_Ico]; omega)).trans (hcols b i j)
  have hk2 : x.states * (i + 2) ≤ x.states * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  have hfit : LiveStepFits w ((x.states, cols false, cols true, live, scratch), i) t :=
    ⟨h1, h2, by omega, by omega, hfront.of_le (by omega),
      hfront.of_le (by nlinarith)⟩
  refine ⟨hfit, ((liveStep_spec x hfit (htf ▸ hfront) hcolsT hset).frame_mono ?_).mono le_rfl
    fun r t' ⟨hr, hf, hl⟩ => ⟨by omega, hr, hf.trans htf, hl⟩⟩
  intro c hc
  simp only [Set.mem_Ico] at hc ⊢
  constructor <;> nlinarith [hc.1]

theorem liveStep_frontier {w : ℕ} {e : ℕ × ℕ × ℕ × ℕ × ℕ} {d : ℕ} {s : Memory.State}
    (h : LiveStepFits w (e, d) s) (hfront : Fits w s.frontier) :
    (Memory.spec 0).clientResult s (liveStep (e, d)) = d + 1 ∧
      ((Memory.spec 0).clientState s (liveStep (e, d))).frontier = s.frontier := by
  obtain ⟨m, colF, colT, live, scratch⟩ := e
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hmd : m * (d + 2) = m * d + m + m := by ring
  have hmd1 : m * (d + 1) = m * d + m := by ring
  have hw : WitnessRowFits w (live + m * d, colF, m, scratch) s :=
    ⟨by omega, by nlinarith, by omega, by omega, by omega, h5⟩
  set t1 := (Memory.spec 0).clientState s (witnessRow (live + m * d, colF, m, scratch))
  have hf1 : t1.frontier = s.frontier := witnessRow_frontier hw
  have hw' : WitnessRowFits w (live + m * d, colT, m, scratch + m) t1 := by
    dsimp only [WitnessRowFits]
    rw [hf1]
    exact ⟨by omega, by nlinarith, by omega, by omega, by omega, h5⟩
  set t2 := (Memory.spec 0).clientState t1 (witnessRow (live + m * d, colT, m, scratch + m))
  have hf2 : t2.frontier = s.frontier := (witnessRow_frontier hw').trans hf1
  have hm : MembershipRowFits w (scratch, scratch + m, live + m * (d + 1), m) t2 := by
    dsimp only [MembershipRowFits]
    rw [hf2]
    exact ⟨by omega, by omega, by omega, by omega, by omega, h5⟩
  dsimp only [liveStep]
  rw [StateTransitionSpec.clientState_bind (D := Memory.spec 0),
    StateTransitionSpec.clientState_bind (D := Memory.spec 0),
    StateTransitionSpec.clientState_bind (D := Memory.spec 0)]
  simp only [StateTransitionSpec.clientResult_bind]
  exact ⟨rfl, (membershipRow_frontier hm (hf2 ▸ hfront)).trans hf2⟩

theorem one_le_memoryCost_initialRowStep (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (initialRowStep d) s := by
  obtain ⟨⟨start, out⟩, j⟩ := d
  dsimp only [initialRowStep]
  split_ifs <;> rw [memoryCost_bind', memoryCost_write] <;> omega

theorem realizes_liveTable :
    Realizes .exact liveTable liveArgsWords WordEncoding.encode
      (fun w a s => LiveFits a s ∧ Fits w (a.length + 1)) (fun a _ => a.length) := by
  unfold liveTable
  realize [realizes_initialRowStep, realizes_liveStep, one_le_memoryCost_initialRowStep]
  all_goals
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hn⟩ := h
    have hfront := hmem.frontier_fits
    have hsl : d.states ≤ d.states * (d.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hinit := initialRow_loop (w := w) (start := d.start) (out := d.live) (m := d.states)
      (s := s) (by omega) hfront
  · exact iterationSafe_imp hinit.1 (fun _ => rfl) fun _ _ h => h
  · have hf1 := (framedTriple_iff_realization.mp hinit.2).2.2.2.2.1
    refine iterationSafe_of_invariant (fun k a t => a = k ∧ t.frontier = s.frontier)
      ⟨rfl, hf1⟩ fun k hk a t ⟨ha, htf⟩ => ?_
    subst ha
    have hk2 : d.states * (a + 2) ≤ d.states * (d.length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hfit : LiveStepFits w ((d.states, d.colF, d.colT, d.live, d.scratch), a) t :=
      ⟨h1, h2, by omega, by omega, hfront.of_le (by omega), hn.of_le (by omega)⟩
    obtain ⟨hr, hf⟩ := liveStep_frontier hfit (htf ▸ hfront)
    exact ⟨hfit, hr, hf.trans htf⟩
  · rw [iterationWork_zero]

/-- **The live table.** From the input matrices, `liveTable` writes the reachability rows of
lengths `0, …, n` and changes only the table and the scratch rows. -/
theorem liveTable_spec (x : Instance) {cols : Bool → ℕ} {w n live scratch : ℕ}
    {s : Memory.State}
    (h : LiveFits ⟨x.states, n, x.start, cols false, cols true, live, scratch⟩ s)
    (hfront : Fits w s.frontier) (hcols : ColumnsHold x cols s.mem) :
    Memory.FramedTriple w s (liveTable ⟨x.states, n, x.start, cols false, cols true, live, scratch⟩)
      (x.states + (2 * ((2 * x.states + 1) * x.states) + 3 * x.states) * n)
      (Set.Ico live (scratch + 2 * x.states)) fun r t =>
        r = n ∧ t.frontier = s.frontier ∧ LiveHolds x live n t.mem := by
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h'
  dsimp only at h1 h2 h3 h4 h5
  have hsl : x.states ≤ x.states * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hcolsLt : ∀ (b : Bool) (i j : Fin x.states), cols b + x.states * j.val + i.val < live := by
    intro b i j
    have := mul_add_lt_mul i.isLt j.isLt
    cases b <;> omega
  refine (?_ : Memory.FramedTriple w s _
    (1 * x.states + (2 * ((2 * x.states + 1) * x.states) + 3 * x.states) * n)
    (Set.Ico live (scratch + 2 * x.states)) _).mono (by omega) fun _ _ h => h
  dsimp only [liveTable]
  refine Memory.FramedTriple.call
    (initialRow_loop (w := w) (start := x.start.val) (out := live) (m := x.states) (s := s)
      (by omega) hfront).2
    (fun c hc => by simp only [Set.mem_Ico] at hc ⊢; omega) fun _ t1 ⟨_, hf1, hw1⟩ hm1 => ?_
  have hcols1 : ColumnsHold x cols t1.mem := fun b i j =>
    (hm1.mem_eq_of_not_mem (by have := hcolsLt b i j; omega) (by
      have := hcolsLt b i j; simp only [Set.mem_Ico]; omega)).trans (hcols b i j)
  have hlive1 : LiveHolds x live 0 t1.mem := by
    intro d hd
    obtain rfl : d = 0 := Nat.le_zero.mp hd
    funext j
    simp only [rowAt, Nat.mul_zero, Nat.add_zero, hw1 j j.isLt, Instance.reachableAtLength]
    by_cases hj : j.val = x.start.val
    · simp [Fin.ext hj]
    · have hne : x.start ≠ j := fun h => hj (congrArg Fin.val h).symm
      simp [hj, hne]
  exact (liveLoop_spec x (s := t1) (n := n) (by
      dsimp only [LiveFits]; rw [hf1]; exact ⟨h1, h2, h3, h4, h5⟩)
    (hf1 ▸ hfront) hcols1 hlive1).2.mono le_rfl fun r t ⟨hr, hf, hl⟩ =>
      ⟨hr, hf.trans hf1, hl⟩

end Cslib.Complexity.SharpNFA.Client
