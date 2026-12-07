/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Rows
import CslibFrontier.Tactic.Realize

/-!
# Rates of a destination as memory clients

The deterministic rate computations of one destination: the minimum of the live predecessor
rates (`cachedPredecessorRate`), the batch totals of the staged slice lengths
(`replicaBatchTotals`), their upper median by rank counting (`median`), and the rate update
(`Rate.update`).

## Main definitions

* `minimumRate`, `groupTotals`, `rankMedian`, `rateUpdate`: the clients.

## Main results

* `realizes_minimumRate`, `realizes_groupTotals`, `realizes_rankMedian`, `realizes_rateUpdate`:
  `Realizes .exact` certificates built by `realize`.
* `minimumRate_spec`, `minimumFold_eq_cachedPredecessorRate`: the scan is the cached predecessor
  rate of the decoded banks, at cost `5 m`.
* `groupTotals_spec`, `valuesAt_groupTotals`: the totals are `replicaBatchTotals`.
* `rankMedian_spec`: the upper median, at cost `(γ + 1) γ` for `γ` totals.
* `rateUpdate_eq`: the update on the two words of a rate.
* `sorted_getElem_iff_lt_countP`, `mergeSort_getElem_eq_iff` (general section): rank
  characterization of the entries of a sorted list.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## The predecessor minimum -/

/-- One source in the predecessor-rate scan: if the source is live and has an edge to the
destination, replace the bound by the source's rate when that is strictly smaller. -/
def minimumStep : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | ((liveRow, colF, colT, rates), (i, num, den)) => do
    let l ← Memory.read (liveRow + i)
    let f ← Memory.read (colF + i)
    let t ← Memory.read (colT + i)
    if l ≠ 0 ∧ (f ≠ 0 ∨ t ≠ 0) then do
      let qn ← Memory.read (rates + 2 * i)
      let qd ← Memory.read (rates + 2 * i + 1)
      if num * qd ≤ qn * den then pure (i + 1, num, den) else pure (i + 1, qn, qd)
    else pure (i + 1, num, den)

/-- The domain of `minimumStep`. -/
def MinimumStepFits (w : ℕ) : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.State → Prop
  | ((liveRow, colF, colT, rates), (i, num, den)), s =>
    Fits w (liveRow + i) ∧ Fits w (colF + i) ∧ Fits w (colT + i) ∧
      Fits w (rates + 2 * i + 1) ∧ Fits w (num * s.mem (rates + 2 * i + 1)) ∧
      Fits w (s.mem (rates + 2 * i) * den) ∧ Fits w (i + 1)

theorem realizes_minimumStep :
    Realizes .exact minimumStep WordEncoding.encode WordEncoding.encode
      MinimumStepFits (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨⟨liveRow, colF, colT, rates⟩, ⟨i, num, den⟩⟩ := d
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    dsimp only at *
    first
    | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
    | exact h4.of_le (by omega)

/-- The predecessor scan over the first `k` sources, from the unit rate. -/
def minimumFold (elig : ℕ → Bool) (r : ℕ → Rate) (k : ℕ) : Rate :=
  (List.range k).foldl (fun b i => if elig i then b.smaller (r i) else b) Rate.one

theorem minimumFold_succ (elig : ℕ → Bool) (r : ℕ → Rate) (k : ℕ) :
    minimumFold elig r (k + 1) =
      if elig k then (minimumFold elig r k).smaller (r k) else minimumFold elig r k := by
  simp only [minimumFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The scan result is the unit rate or one of the scanned rates. -/
theorem minimumFold_le {elig : ℕ → Bool} {r : ℕ → Rate} {B : ℕ} (hB : 1 ≤ B) {k : ℕ}
    (hr : ∀ i < k, (r i).num ≤ B ∧ (r i).den ≤ B) :
    (minimumFold elig r k).num ≤ B ∧ (minimumFold elig r k).den ≤ B := by
  induction k with
  | zero => exact ⟨hB, hB⟩
  | succ k ih =>
    rw [minimumFold_succ]
    have ih := ih fun i hi => hr i (by omega)
    split_ifs
    · unfold Rate.smaller
      split_ifs
      · exact ih
      · exact hr k (by omega)
    · exact ih

/-- The words of the rates of states `0, …, m - 1` at `rates` are the components of `r`. -/
def RatesHold (r : ℕ → Rate) (rates m : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i < m, mem (rates + 2 * i) = (r i).num ∧ mem (rates + 2 * i + 1) = (r i).den

/-- The scan reads at most five cells per source and returns the scan of `minimumFold`. -/
theorem minimumLoop_spec {w liveRow colF colT rates m B : ℕ} {s : Memory.State}
    {r : ℕ → Rate} (hl : liveRow + m ≤ s.frontier) (hf : colF + m ≤ s.frontier)
    (ht : colT + m ≤ s.frontier) (hr : rates + 2 * m ≤ s.frontier)
    (hrates : RatesHold r rates m s.mem) (hB : 1 ≤ B)
    (hbound : ∀ i < m, (r i).num ≤ B ∧ (r i).den ≤ B) (hBB : Fits w (B * B))
    (hfront : Fits w s.frontier) :
    let elig : ℕ → Bool := fun i =>
      s.mem (liveRow + i) ≠ 0 && (s.mem (colF + i) ≠ 0 || s.mem (colT + i) ≠ 0)
    iterationSafe minimumStep MinimumStepFits w (liveRow, colF, colT, rates) m (0, 1, 1) s ∧
    Memory.FramedTriple w s (iterate minimumStep (liveRow, colF, colT, rates) m (0, 1, 1))
      (5 * m) ∅ fun res t =>
        res = (m, (minimumFold elig r m).num, (minimumFold elig r m).den) ∧ t = s := by
  intro elig
  refine Memory.FramedTriple.iterate (a₀ := (0, 1, 1))
    (fun k (a : ℕ × ℕ × ℕ) t => k ≤ m ∧
      a = (k, (minimumFold elig r k).num, (minimumFold elig r k).den) ∧ t = s)
    ⟨Nat.zero_le _, rfl, rfl⟩ (fun k hk a t ⟨_, ha, htf⟩ _ => ?_)
    fun a t ⟨_, ha, htf⟩ _ => ⟨ha, htf⟩
  subst ha htf
  obtain ⟨hn, hd⟩ := minimumFold_le (elig := elig) (k := k) hB fun i hi => hbound i (by omega)
  obtain ⟨hrn, hrd⟩ := hrates k hk
  obtain ⟨hbn, hbd⟩ := hbound k hk
  refine ⟨⟨hfront.of_le (by omega), hfront.of_le (by omega), hfront.of_le (by omega),
    hfront.of_le (by omega), hBB.of_le ?_, hBB.of_le ?_, hfront.of_le (by omega)⟩, ?_⟩
  · rw [hrd]; exact Nat.mul_le_mul hn hbd
  · rw [hrn]; exact Nat.mul_le_mul hbn hd
  dsimp only [minimumStep]
  framed_triple
  all_goals
    refine ⟨hk, ?_, rfl⟩
    rw [hrn, hrd] at *
    rw [minimumFold_succ]
    unfold Rate.smaller
    split_ifs <;> simp_all [elig]

/-- The minimum rate of the live predecessors: the live row at `liveRow`, the destination's
columns at `colF` and `colT`, and the source rates at `rates`, over `m` sources. -/
def minimumRate : ℕ × ℕ × ℕ × ℕ × ℕ → Memory.Prog (ℕ × ℕ)
  | (m, liveRow, colF, colT, rates) => do
    let r ← iterate minimumStep (liveRow, colF, colT, rates) m (0, 1, 1)
    pure (r.2.1, r.2.2)

/-- The precondition of `minimumRate (m, liveRow, colF, colT, rates)`: the rows and the rates
are allocated, and the rates are bounded by `B` with `B * B` fitting a word. -/
def MinimumRateFits (w : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ → Memory.State → Prop
  | (m, liveRow, colF, colT, rates), s =>
    liveRow + m ≤ s.frontier ∧ colF + m ≤ s.frontier ∧ colT + m ≤ s.frontier ∧
      rates + 2 * m ≤ s.frontier ∧ ∃ B, 1 ≤ B ∧ Fits w (B * B) ∧
        ∀ i < m, 0 < s.mem (rates + 2 * i) ∧ s.mem (rates + 2 * i) ≤ s.mem (rates + 2 * i + 1) ∧
          s.mem (rates + 2 * i + 1) ≤ B

theorem ratesHold_storedRate {mem : ℕ → ℕ} {rates m : ℕ}
    (h : ∀ i < m, 0 < mem (rates + 2 * i) ∧ mem (rates + 2 * i) ≤ mem (rates + 2 * i + 1)) :
    RatesHold (storedRate mem rates) rates m mem := fun i hi => by
  simp only [storedRate, decodeRate, dite_eq_left (h i hi), and_self]

/-- The scan returns the components of the minimum of the stored eligible rates. -/
theorem minimumRate_spec {w m liveRow colF colT rates : ℕ} {s : Memory.State}
    (h : MinimumRateFits w (m, liveRow, colF, colT, rates) s) (hfront : Fits w s.frontier) :
    let elig : ℕ → Bool := fun i =>
      s.mem (liveRow + i) ≠ 0 && (s.mem (colF + i) ≠ 0 || s.mem (colT + i) ≠ 0)
    Memory.FramedTriple w s (minimumRate (m, liveRow, colF, colT, rates)) (5 * m) ∅ fun res t =>
      res = ((minimumFold elig (storedRate s.mem rates) m).num,
        (minimumFold elig (storedRate s.mem rates) m).den) ∧ t = s := by
  obtain ⟨h1, h2, h3, h4, B, hB, hBB, hr⟩ := h
  have hrates := ratesHold_storedRate (m := m) fun i hi => ⟨(hr i hi).1, (hr i hi).2.1⟩
  dsimp only [minimumRate]
  exact Memory.FramedTriple.call_eq (minimumLoop_spec h1 h2 h3 h4 hrates hB
    (fun i hi => by rw [← (hrates i hi).1, ← (hrates i hi).2]; exact ⟨(hr i hi).2.1.trans
      (hr i hi).2.2, (hr i hi).2.2⟩) hBB hfront).2 subset_rfl (c₂ := 0)
    (Memory.FramedTriple.pure ⟨rfl, rfl⟩)

theorem realizes_minimumRate :
    Realizes .exact minimumRate WordEncoding.encode WordEncoding.encode MinimumRateFits
      (fun _ _ => 0) := by
  realize [realizes_minimumStep]
  all_goals
    obtain ⟨m, liveRow, colF, colT, rates⟩ := d
    obtain ⟨h1, h2, h3, h4, B, hB, hBB, hr⟩ := h
  · exact hBB.of_le (Nat.mul_le_mul hB hB)
  have hrates := ratesHold_storedRate (m := m) fun i hi => ⟨(hr i hi).1, (hr i hi).2.1⟩
  exact iterationSafe_imp (minimumLoop_spec h1 h2 h3 h4 hrates hB
    (fun i hi => by rw [← (hrates i hi).1, ← (hrates i hi).2]; exact ⟨(hr i hi).2.1.trans
      (hr i hi).2.2, (hr i hi).2.2⟩) hBB hmem.frontier_fits).1 (fun _ => rfl) fun _ _ h => h

theorem decodeBanks_getElem? (x : Instance) (R : ℕ) (mem : ℕ → ℕ) (cache bankMeta rates : ℕ)
    {i : ℕ} (hi : i < x.states) :
    (decodeBanks x R mem cache bankMeta rates)[i]? = some
      ⟨storedRate mem rates i, (List.range R).toArray.map fun r =>
        decodeBank mem cache x.states (mem (bankMeta + 2 * (R * i + r)))
          (mem (bankMeta + 2 * (R * i + r) + 1))⟩ := by
  simp [decodeBanks, hi, storedRate]

/-- **The first-stage rate.** With the live table and the input matrices in memory, the scan of
the live row at `depth` and the columns of `j` over the stored rates is the cached predecessor
rate of the decoded banks. -/
theorem minimumFold_eq_cachedPredecessorRate (x : Instance) {R n depth live : ℕ}
    {cols : Bool → ℕ} {mem : ℕ → ℕ} (cache bankMeta rates : ℕ) (hlive : LiveHolds x live n mem)
    (hd : depth ≤ n) (hcols : ColumnsHold x cols mem) (j : Fin x.states) :
    minimumFold (fun i => mem (live + x.states * depth + i) ≠ 0 &&
        (mem (cols false + x.states * j.val + i) ≠ 0 ||
          mem (cols true + x.states * j.val + i) ≠ 0))
      (storedRate mem rates) x.states =
    cachedPredecessorRate x (decodeBanks x R mem cache bankMeta rates) depth j := by
  rw [cachedPredecessorRate_eq, minimumFold, ← List.map_coe_finRange_eq_range, List.foldl_map]
  refine List.foldl_ext _ _ _ fun b i _ => ?_
  have hl := congrFun (hlive depth hd) i
  simp only [rowAt] at hl
  have hF := hcols false i j
  have hT := hcols true i j
  rw [hl, hF, hT, decodeBanks_getElem? x R mem cache bankMeta rates i.isLt]
  cases x.transition i false j <;> cases x.transition i true j <;> rfl

/-! ## Upper median by rank counting

The median of the `batches` group totals is selected by counting, for each total `c`, the totals
below and up to `c`: `c` is the entry of rank `k` of the sorted list exactly when
`#{< c} ≤ k < #{≤ c}`. This takes quadratically many reads in the number of totals, which is
logarithmic in the instance size. -/

/-! ### General helpers (candidates for `Mathlib.Data.List.Sort`) -/

/-- In a sorted list, a down-closed predicate holds exactly on a prefix, whose length is the
number of entries satisfying it. -/
theorem sorted_getElem_iff_lt_countP {L : List ℕ} (hL : L.Pairwise (· ≤ ·)) {P : ℕ → Bool}
    (hP : ∀ a b, a ≤ b → P b = true → P a = true) {i : ℕ} (hi : i < L.length) :
    P L[i] = true ↔ i < L.countP P := by
  induction L generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.pairwise_cons.mp hL
    by_cases hPa : P a = true
    · rw [List.countP_cons_of_pos hPa]
      cases i with
      | zero => simp [hPa]
      | succ i => simpa using ih hL (by simpa using hi)
    · have hnone : ∀ b ∈ L, P b = false := fun b hb => by
        cases h : P b
        · rfl
        · exact absurd (hP a b (ha b hb) h) hPa
      rw [List.countP_cons_of_neg hPa, List.countP_eq_zero.mpr (fun b hb => by
        simp [hnone b hb])]
      cases i with
      | zero => simpa using hPa
      | succ i => simp [hnone _ (List.getElem_mem (by simpa using hi))]

/-- The entry of rank `k` of the sorted list is the value `c` exactly when fewer than `k + 1`
entries are below `c` and more than `k` are at most `c`. -/
theorem mergeSort_getElem_eq_iff {l : List ℕ} {k : ℕ} (hk : k < l.length) (c : ℕ) :
    (l.mergeSort (fun a b => decide (a ≤ b)))[k]'(by simpa using hk) = c ↔
      l.countP (fun v => decide (v < c)) ≤ k ∧ k < l.countP (fun v => decide (v ≤ c)) := by
  set L := l.mergeSort (fun a b => decide (a ≤ b))
  have hperm : L.Perm l := List.mergeSort_perm l _
  have hsorted : L.Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort' (fun a b : ℕ => a ≤ b) l
  have hkL : k < L.length := by simpa [L] using hk
  have hlt := sorted_getElem_iff_lt_countP hsorted (P := fun v => decide (v < c))
    (fun a b hab h => by simp only [decide_eq_true_eq] at h ⊢; omega) hkL
  have hle := sorted_getElem_iff_lt_countP hsorted (P := fun v => decide (v ≤ c))
    (fun a b hab h => by simp only [decide_eq_true_eq] at h ⊢; omega) hkL
  rw [hperm.countP_eq] at hlt hle
  simp only [decide_eq_true_eq] at hlt hle
  constructor
  · intro h
    rw [h] at hlt hle
    exact ⟨Nat.le_of_not_lt fun h' => (lt_irrefl c) (hlt.mpr h'), hle.mp le_rfl⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm (hle.mpr h2) (Nat.le_of_not_lt fun h' => absurd (hlt.mp h') (by omega))

/-! ### The selection client -/

/-- Compare the total at `totals + k` with `c`, counting the totals below and up to `c`. -/
def countStep : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | ((totals, c), (k, lt, le)) => do
    let v ← Memory.read (totals + k)
    if v < c then pure (k + 1, lt + 1, le + 1)
    else if v = c then pure (k + 1, lt, le + 1) else pure (k + 1, lt, le)

/-- Keep the total `c` at `totals + i` if it has rank `rank`. -/
def selectStep : (ℕ × ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((totals, n, rank), (i, found)) => do
    let c ← Memory.read (totals + i)
    let r ← iterate countStep (totals, c) n (0, 0, 0)
    if r.2.1 ≤ rank ∧ rank < r.2.2 then pure (i + 1, c) else pure (i + 1, found)

/-- The upper median of the `n` totals at `totals`, or `0` if `n = 0`. -/
def rankMedian : ℕ × ℕ → Memory.Prog ℕ
  | (totals, n) => do
    let r ← iterate selectStep (totals, n, n / 2) n (0, 0)
    pure r.2

theorem realizes_countStep :
    Realizes .exact countStep WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (d.1.1 + d.2.1) ∧ Fits w (d.2.1 + 1) ∧ Fits w (d.2.2.1 + 1) ∧
        Fits w (d.2.2.2 + 1))
      (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨⟨totals, c⟩, ⟨k, lt, le⟩⟩ := d
    obtain ⟨h1, h2, h3, h4⟩ := h
    dsimp only at *
    first | exact h1 | exact h2 | exact h3 | exact h4

/-- The `n` words at `base`, in order. -/
def valuesAt (mem : ℕ → ℕ) (base n : ℕ) : List ℕ := (List.range n).map fun i => mem (base + i)

theorem valuesAt_succ (mem : ℕ → ℕ) (base n : ℕ) :
    valuesAt mem base (n + 1) = valuesAt mem base n ++ [mem (base + n)] := by
  simp only [valuesAt, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem length_valuesAt (mem : ℕ → ℕ) (base n : ℕ) : (valuesAt mem base n).length = n := by
  simp [valuesAt]

/-- The counting scan reads each total once and returns both counts. -/
theorem countLoop_spec {w totals n c : ℕ} {s : Memory.State} (h : totals + n ≤ s.frontier)
    (hfront : Fits w s.frontier) :
    iterationSafe countStep (fun w d _ => Fits w (d.1.1 + d.2.1) ∧ Fits w (d.2.1 + 1) ∧
        Fits w (d.2.2.1 + 1) ∧ Fits w (d.2.2.2 + 1)) w (totals, c) n (0, 0, 0) s ∧
    Memory.FramedTriple w s (iterate countStep (totals, c) n (0, 0, 0)) (1 * n) ∅ fun r t =>
      r = (n, (valuesAt s.mem totals n).countP (fun v => decide (v < c)),
        (valuesAt s.mem totals n).countP (fun v => decide (v ≤ c))) ∧ t = s := by
  refine Memory.FramedTriple.iterate (a₀ := (0, 0, 0)) (fun k (a : ℕ × ℕ × ℕ) t => k ≤ n ∧
      a = (k, (valuesAt s.mem totals k).countP (fun v => decide (v < c)),
        (valuesAt s.mem totals k).countP (fun v => decide (v ≤ c))) ∧ t = s)
    ⟨Nat.zero_le _, rfl, rfl⟩ (fun k hk a t ⟨_, ha, ht⟩ _ => ?_) fun a t ⟨_, ha, ht⟩ _ => ⟨ha, ht⟩
  subst ha ht
  have hlt := List.countP_le_length (p := fun v => decide (v < c)) (l := valuesAt t.mem totals k)
  have hle := List.countP_le_length (p := fun v => decide (v ≤ c)) (l := valuesAt t.mem totals k)
  rw [length_valuesAt] at hlt hle
  refine ⟨by
    dsimp only
    exact ⟨hfront.of_le (by omega), hfront.of_le (by omega), hfront.of_le (by omega),
      hfront.of_le (by omega)⟩, ?_⟩
  dsimp only [countStep]
  framed_triple
  all_goals
    refine ⟨hk, ?_, rfl⟩
    simp only [valuesAt_succ, List.countP_append, List.countP_singleton]
  · rename_i h₁
    rw [decide_eq_true h₁, decide_eq_true h₁.le]
    rfl
  · rename_i h₁ h₂
    rw [decide_eq_false h₁, decide_eq_true h₂.le]
    rfl
  · rename_i h₁ h₂
    rw [decide_eq_false h₁, decide_eq_false (by omega)]
    rfl

/-- The domain of `selectStep`. -/
def SelectStepFits (w : ℕ) : (ℕ × ℕ × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((totals, n, _), (i, _)), s => totals + n ≤ s.frontier ∧ i < n ∧ Fits w s.frontier

theorem realizes_selectStep :
    Realizes .exact selectStep WordEncoding.encode WordEncoding.encode SelectStepFits
      (fun _ _ => 0) := by
  realize [realizes_countStep]
  all_goals
    obtain ⟨⟨totals, n, rank⟩, ⟨i, found⟩⟩ := d
    obtain ⟨h1, h2, h3⟩ := h
    dsimp only at *
    first
    | exact h3.of_le (by omega)
    | exact iterationSafe_imp (countLoop_spec h1 h3).1 (fun _ => rfl) fun _ _ h => h

/-- The value kept by the selection scan over the first `k` totals. -/
def selectFold (l : List ℕ) (v : ℕ → ℕ) (rank k : ℕ) : ℕ :=
  (List.range k).foldl (fun f i =>
    if l.countP (fun u => decide (u < v i)) ≤ rank ∧ rank < l.countP (fun u => decide (u ≤ v i))
    then v i else f) 0

theorem selectFold_succ (l : List ℕ) (v : ℕ → ℕ) (rank k : ℕ) :
    selectFold l v rank (k + 1) =
      if l.countP (fun u => decide (u < v k)) ≤ rank ∧
          rank < l.countP (fun u => decide (u ≤ v k)) then v k
      else selectFold l v rank k := by
  simp only [selectFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The selection scan reads `n + 1` words per total and keeps the total of rank `rank`. -/
theorem selectLoop_spec {w totals n rank : ℕ} {s : Memory.State} (h : totals + n ≤ s.frontier)
    (hfront : Fits w s.frontier) :
    iterationSafe selectStep SelectStepFits w (totals, n, rank) n (0, 0) s ∧
    Memory.FramedTriple w s (iterate selectStep (totals, n, rank) n (0, 0)) ((n + 1) * n) ∅
      fun r t => r = (n, selectFold (valuesAt s.mem totals n) (fun i => s.mem (totals + i))
        rank n) ∧ t = s := by
  refine Memory.FramedTriple.iterate (a₀ := (0, 0)) (fun k (a : ℕ × ℕ) t => k ≤ n ∧
      a = (k, selectFold (valuesAt s.mem totals n) (fun i => s.mem (totals + i)) rank k) ∧
        t = s)
    ⟨Nat.zero_le _, rfl, rfl⟩ (fun k hk a t ⟨_, ha, ht⟩ _ => ?_) fun a t ⟨_, ha, ht⟩ _ => ⟨ha, ht⟩
  subst ha ht
  refine ⟨⟨h, hk, hfront⟩, ?_⟩
  have hc := (countLoop_spec (c := t.mem (totals + k)) h hfront).2
  dsimp only [selectStep]
  framed_triple
  all_goals
    refine ⟨hk, ?_, rfl⟩
    rw [selectFold_succ]
    simp_all

/-- The kept value is the entry of rank `rank` of the sorted totals. -/
theorem selectFold_eq (l : List ℕ) (v : ℕ → ℕ) (hv : ∀ i (hi : i < l.length), v i = l[i])
    {rank : ℕ} (hrank : rank < l.length) :
    selectFold l v rank l.length =
      (l.mergeSort (fun a b => decide (a ≤ b)))[rank]'(by simpa using hrank) := by
  set c := (l.mergeSort (fun a b => decide (a ≤ b)))[rank]'(by simpa using hrank)
  have hmatch : ∀ i, l.countP (fun u => decide (u < v i)) ≤ rank ∧
      rank < l.countP (fun u => decide (u ≤ v i)) → v i = c :=
    fun i hi => ((mergeSort_getElem_eq_iff hrank _).mpr hi).symm
  have hfold : ∀ k, selectFold l v rank k =
      if ∃ i < k, l.countP (fun u => decide (u < v i)) ≤ rank ∧
        rank < l.countP (fun u => decide (u ≤ v i)) then c else 0 := by
    intro k
    induction k with
    | zero => simp [selectFold]
    | succ k ih =>
      rw [selectFold_succ, ih]
      by_cases hk : l.countP (fun u => decide (u < v k)) ≤ rank ∧
          rank < l.countP (fun u => decide (u ≤ v k))
      · rw [ite_eq_left hk, hmatch k hk, ite_eq_left ⟨k, by omega, hk⟩]
      · rw [ite_eq_right hk]
        refine if_congr ⟨fun ⟨i, hi, h⟩ => ⟨i, by omega, h⟩, fun ⟨i, hi, h⟩ => ⟨i, ?_, h⟩⟩
          rfl rfl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hi
        · exact absurd h hk
  rw [hfold, ite_eq_left]
  have hmem : c ∈ l := (List.mergeSort_perm l _).subset (List.getElem_mem _)
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hmem
  refine ⟨i, hi, ?_⟩
  rw [hv i hi, hci]
  exact (mergeSort_getElem_eq_iff hrank c).mp rfl

theorem realizes_rankMedian :
    Realizes .exact rankMedian WordEncoding.encode WordEncoding.encode
      (fun w d s => d.1 + d.2 ≤ s.frontier ∧ Fits w 2) (fun _ _ => 0) := by
  realize [realizes_selectStep]
  obtain ⟨totals, n⟩ := d
  obtain ⟨h1, h2⟩ := h
  exact iterationSafe_imp (selectLoop_spec (rank := n / 2) h1 hmem.frontier_fits).1
    (fun _ => rfl) fun _ _ h => ⟨⟨by decide, h2⟩, h⟩

/-- **The upper median.** `rankMedian (totals, n)` returns the upper median of the `n` totals
at `totals`, in the form used by `sampleCachedState_eq`, and changes nothing. -/
theorem rankMedian_spec {w totals n : ℕ} {s : Memory.State} (h : totals + n ≤ s.frontier)
    (hfront : Fits w s.frontier) :
    Memory.FramedTriple w s (rankMedian (totals, n)) ((n + 1) * n) ∅ fun r t =>
      r = (((valuesAt s.mem totals n).mergeSort (fun a b => decide (a ≤ b)))[
        (valuesAt s.mem totals n).length / 2]?.getD 0) ∧ t = s := by
  dsimp only [rankMedian]
  refine Memory.FramedTriple.call_eq (selectLoop_spec (rank := n / 2) h hfront).2 subset_rfl
    (c₂ := 0) (Memory.FramedTriple.pure ⟨?_, rfl⟩)
  dsimp only
  rw [length_valuesAt]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [valuesAt, selectFold]
  have hlen := length_valuesAt s.mem totals n
  have hv : ∀ i (hi : i < (valuesAt s.mem totals n).length),
      s.mem (totals + i) = (valuesAt s.mem totals n)[i] := fun i hi => by simp [valuesAt]
  have := selectFold_eq (valuesAt s.mem totals n) (fun i => s.mem (totals + i)) hv
    (rank := n / 2) (by omega)
  calc selectFold (valuesAt s.mem totals n) (fun i => s.mem (totals + i)) (n / 2) n
      = selectFold (valuesAt s.mem totals n) (fun i => s.mem (totals + i)) (n / 2)
          (valuesAt s.mem totals n).length := by rw [hlen]
    _ = _ := this
    _ = _ := by rw [List.getElem?_eq_getElem, Option.getD_some]

/-! ## Group totals -/

/-- Add the length of replica `first + q`, stored at `lens + 2 * (first + q)`. -/
def sumStep : (ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((lens, first), (q, acc)) => do
    let v ← Memory.read (lens + 2 * (first + q))
    pure (q + 1, acc + v)

/-- Write the total of group `g` of `beta` replicas to `totals + g`. -/
def groupStep : (ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((lens, beta, totals), g) => do
    let r ← iterate sumStep (lens, g * beta) beta (0, 0)
    Memory.write (totals + g) r.2
    pure (g + 1)

/-- The `gamma` group totals of the replica lengths at `lens`, `lens + 2`, …, written to
`totals`. -/
def groupTotals : ℕ × ℕ × ℕ × ℕ → Memory.Prog ℕ
  | (lens, beta, gamma, totals) => iterate groupStep (lens, beta, totals) gamma 0

/-- The domain of `sumStep`. -/
def SumStepFits (w : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((lens, first), (q, acc)), s =>
    Fits w (lens + 2 * (first + q)) ∧ Fits w (acc + s.mem (lens + 2 * (first + q))) ∧
      Fits w (q + 1)

theorem realizes_sumStep :
    Realizes .exact sumStep WordEncoding.encode WordEncoding.encode SumStepFits
      (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨⟨lens, first⟩, ⟨q, acc⟩⟩ := d
    obtain ⟨h1, h2, h3⟩ := h
    dsimp only at *
    first | exact h1 | exact h2 | exact h3 | exact h1.of_le (by omega)

/-- The lengths of the replicas, read at `lens + 2 * r`. -/
def lengthAt (mem : ℕ → ℕ) (lens r : ℕ) : ℕ := mem (lens + 2 * r)

/-- The partial sums of one group stay below the bound `T` of its total. -/
theorem sumLoop_spec {w lens first beta T : ℕ} {s : Memory.State}
    (h : lens + 2 * (first + beta) ≤ s.frontier + 1) (hfront : Fits w s.frontier)
    (hT : replicaLengthSum (lengthAt s.mem lens) first beta ≤ T) (hTw : Fits w T)
    (hb : Fits w beta) :
    iterationSafe sumStep SumStepFits w (lens, first) beta (0, 0) s ∧
    Memory.FramedTriple w s (iterate sumStep (lens, first) beta (0, 0)) (1 * beta) ∅ fun r t =>
      r = (beta, replicaLengthSum (lengthAt s.mem lens) first beta) ∧ t = s := by
  refine Memory.FramedTriple.iterate (a₀ := (0, 0)) (fun k (a : ℕ × ℕ) t => k ≤ beta ∧
      a = (k, replicaLengthSum (lengthAt s.mem lens) first k) ∧ t = s)
    ⟨Nat.zero_le _, rfl, rfl⟩ (fun k hk a t ⟨_, ha, ht⟩ _ => ?_) fun a t ⟨_, ha, ht⟩ _ => ⟨ha, ht⟩
  subst ha ht
  have hle := replicaLengthSum_window_le (lengthAt t.mem lens) (start := first) (count := k + 1)
    (total := first + beta) (by omega)
  have hle' : replicaLengthSum (lengthAt t.mem lens) first (k + 1) ≤
      replicaLengthSum (lengthAt t.mem lens) first beta := by
    have := replicaLengthSum_prefix (lengthAt t.mem lens) (k + 1) (beta - (k + 1))
    simp only [replicaLengthSum] at this ⊢
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [replicaLengthSum_succ] at hle'
  refine ⟨⟨hfront.of_le (by omega), hTw.of_le ?_, hb.of_le (by omega)⟩, ?_⟩
  · simp only [lengthAt] at hle' ⊢
    omega
  dsimp only [sumStep]
  framed_triple
  exact ⟨hk, by rw [replicaLengthSum_succ]; rfl, rfl⟩

/-- The domain of `groupStep`. -/
def GroupStepFits (w : ℕ) : (ℕ × ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((lens, beta, totals), g), s =>
    lens + 2 * (g * beta + beta) ≤ s.frontier + 1 ∧ Fits w s.frontier ∧
      Fits w (replicaLengthSum (lengthAt s.mem lens) (g * beta) beta) ∧ Fits w beta ∧
      Fits w (g * beta) ∧ Fits w (totals + g) ∧ Fits w (g + 1)

theorem realizes_groupStep :
    Realizes .exact groupStep WordEncoding.encode WordEncoding.encode GroupStepFits
      (fun _ _ => 0) := by
  realize [realizes_sumStep]
  all_goals
    obtain ⟨⟨lens, beta, totals⟩, g⟩ := d
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    dsimp only at *
    first
    | exact h6 | exact h7
    | exact iterationSafe_imp (sumLoop_spec h1 h2 le_rfl h3 h4).1 (fun _ => rfl)
        fun _ _ h => ⟨h5, h⟩

theorem one_le_memoryCost_groupStep (d : (ℕ × ℕ × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (groupStep d) s := by
  obtain ⟨⟨lens, beta, totals⟩, g⟩ := d
  dsimp only [groupStep]
  rw [memoryCost_bind', memoryCost_bind', memoryCost_write]
  omega

/-- The precondition of `groupTotals (lens, beta, gamma, totals)`. -/
def GroupTotalsFits (w : ℕ) : ℕ × ℕ × ℕ × ℕ → Memory.State → Prop
  | (lens, beta, gamma, totals), s =>
    lens + 2 * (gamma * beta) ≤ s.frontier + 1 ∧ totals + gamma ≤ s.frontier ∧
      (totals + gamma ≤ lens ∨ lens + 2 * (gamma * beta) ≤ totals) ∧
      Fits w (replicaLengthSum (lengthAt s.mem lens) 0 (gamma * beta)) ∧ Fits w beta

/-- The group totals take `beta + 1` operations per group and change only the totals. -/
theorem groupTotals_spec {w lens beta gamma totals : ℕ} {s : Memory.State}
    (h : GroupTotalsFits w (lens, beta, gamma, totals) s) (hfront : Fits w s.frontier) :
    iterationSafe groupStep GroupStepFits w (lens, beta, totals) gamma 0 s ∧
    Memory.FramedTriple w s (groupTotals (lens, beta, gamma, totals)) ((beta + 1) * gamma)
      (Set.Ico totals (totals + gamma)) fun r t => r = gamma ∧ t.frontier = s.frontier ∧
        ∀ g < gamma, t.mem (totals + g) =
          replicaLengthSum (lengthAt s.mem lens) (g * beta) beta := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine Memory.FramedTriple.iterate (a₀ := 0) (fun k (a : ℕ) t => k ≤ gamma ∧ a = k ∧
      t.frontier = s.frontier ∧ ∀ g < k, t.mem (totals + g) =
        replicaLengthSum (lengthAt s.mem lens) (g * beta) beta)
    ⟨Nat.zero_le _, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk a t ⟨_, ha, htf, hset⟩ hmod => ?_)
    fun a t ⟨_, ha, htf, hset⟩ _ => ⟨ha, htf, hset⟩
  subst ha
  have hkb : a * beta + beta ≤ gamma * beta := by
    have := Nat.mul_le_mul_right beta (show a + 1 ≤ gamma by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  have hsame : ∀ r < gamma * beta, lengthAt t.mem lens r = lengthAt s.mem lens r :=
    fun r hr => hmod.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)
  have hsum : replicaLengthSum (lengthAt t.mem lens) (a * beta) beta =
      replicaLengthSum (lengthAt s.mem lens) (a * beta) beta :=
    Finset.sum_congr rfl fun q hq => hsame _ (by simp only [Finset.mem_range] at hq; omega)
  have hwin := replicaLengthSum_window_le (lengthAt s.mem lens) (start := a * beta)
    (count := beta) (total := gamma * beta) hkb
  have hsafe : GroupStepFits w ((lens, beta, totals), a) t :=
    ⟨by omega, htf ▸ hfront, hsum ▸ h4.of_le hwin, h5, hfront.of_le (by
      have := Nat.mul_le_mul_right beta (show a ≤ gamma by omega); omega),
      hfront.of_le (by omega), hfront.of_le (by omega)⟩
  refine ⟨hsafe, ?_⟩
  have hloop := (sumLoop_spec (lens := lens) (first := a * beta) (beta := beta) (s := t)
    (by omega) (htf ▸ hfront) le_rfl hsafe.2.2.1 h5).2
  dsimp only [groupStep]
  framed_triple
  refine ⟨hk, rfl, htf, fun g hg => ?_⟩
  dsimp only
  rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg | rfl
  · rw [Function.update_of_ne (by omega)]
    exact hset g hg
  · rw [Function.update_self]
    exact hsum

theorem realizes_groupTotals :
    Realizes .exact groupTotals WordEncoding.encode WordEncoding.encode GroupTotalsFits
      (fun _ _ => 0) := by
  realize [realizes_groupStep, one_le_memoryCost_groupStep]
  obtain ⟨lens, beta, gamma, totals⟩ := d
  exact iterationSafe_imp (groupTotals_spec h hmem.frontier_fits).1 (fun _ => rfl)
    fun _ _ h => h

/-- The totals written by `groupTotals` are the batch totals of the replica lengths. -/
theorem valuesAt_groupTotals (params : SamplerParameters) {mem mem' : ℕ → ℕ} {lens totals : ℕ}
    (h : ∀ g < params.batches, mem' (totals + g) =
      replicaLengthSum (lengthAt mem lens) (g * params.batchSize) params.batchSize) :
    valuesAt mem' totals params.batches = replicaBatchTotals params (lengthAt mem lens) := by
  rw [replicaBatchTotals, valuesAt, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
    List.map_map]
  exact List.map_congr_left fun g _ => h g g.isLt

/-! ## The rate update -/

/-- `Rate.update` on the two words of a rate: multiply by the block size over the median
when the median exceeds the block size. -/
def rateUpdate : ℕ × ℕ × ℕ × ℕ → Memory.Prog (ℕ × ℕ)
  | (num, den, beta, middle) =>
    if beta < middle then pure (num * beta, den * middle) else pure (num, den)

theorem realizes_rateUpdate :
    Realizes .exact rateUpdate WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (d.1 * d.2.2.1) ∧ Fits w (d.2.1 * d.2.2.2)) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨num, den, beta, middle⟩ := d
    obtain ⟨h1, h2⟩ := h
    first | exact h1 | exact h2

theorem rateUpdate_eq (p : Rate) {beta : ℕ} (hbeta : 0 < beta) (middle : ℕ) :
    rateUpdate (p.num, p.den, beta, middle) =
      pure ((p.update beta middle hbeta).num, (p.update beta middle hbeta).den) := by
  dsimp only [rateUpdate]
  unfold Rate.update
  split_ifs <;> rfl

end Cslib.Complexity.SharpNFA.Client
