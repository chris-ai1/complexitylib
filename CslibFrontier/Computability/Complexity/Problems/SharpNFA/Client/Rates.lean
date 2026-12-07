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

/-- The rates stored at `rates`, decoded. -/
def storedRate (mem : ℕ → ℕ) (rates i : ℕ) : Rate :=
  decodeRate (mem (rates + 2 * i)) (mem (rates + 2 * i + 1))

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

end Cslib.Complexity.SharpNFA.Client
