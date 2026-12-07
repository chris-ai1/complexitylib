/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.DestLaw

/-!
# Layers of the core run

`destLoopStep` runs the destination step for one destination unless an earlier one breached the
cap, and checks the cap afterwards (`sampleCachedLayer_some`). `layerStep` prepares the
extensions of the current layer, runs every destination, and swaps the two copies of the cache,
the bank metadata and the rates.

## Cost

A layer that starts with `c` samples and stores `c'` new ones costs at most `A · (c + c') + F`,
where `A` is of order `m²` (the extensions and copied rows of each sample) and `F` does not depend
on the samples (rate scans, per-replica bookkeeping, batch medians). Since the cap bounds the
total number of stored samples, the potential `A · (3 · c + 4 · (cap - total))` pays for the
sample-dependent part of every layer (`layer_potential`), so `n` layers cost at most
`A · (3 · count₀ + 4 · cap) + n · F` (`layers_cost_le`), not `n` times the largest layer. This is
the shape an amortized randomized loop rule consumes; the native bound `n² m³ p² log` is kept.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- One destination of a layer, unless the cap was already breached (`ok = 0`), followed by the
cap check on the cumulative total. -/
def destLoopStep : (DestEnv × ℕ) × (ℕ × ℕ × ℕ × ℕ) → Rand (ℕ × ℕ × ℕ × ℕ)
  | ((e, cap), (j, cnt, tot, ok)) =>
    if ok = 0 then Pure.pure (j + 1, cnt, tot, 0) else do
      let r ← destination (e, j, cnt, tot)
      if r.2 < cap then Pure.pure (j + 1, r.1, r.2, 1) else Pure.pure (j + 1, r.1, r.2, 0)

/-- The potential before layer `d` of `n`: while the run is not aborted, `A` per stored
sample of the layer three times and per sample still allowed by the cap four times; and the fixed
cost `F` of every remaining layer. -/
def layerPotential (A F cap n d : ℕ) (ok : Bool) (count total : ℕ) : ℕ :=
  (if ok then A * (3 * count + 4 * (cap - total)) else 0) + (n - d) * F

/-- **The layer potential.** A layer that starts with `c` samples at total `total < cap` and
stores `c'` samples costs at most `A · (c + c') + F`. If the cap holds afterwards the new total is
`total + c'`; if it is breached, the last destination retained at most `2 · c` samples beyond
the cap. Either way the potential pays for the layer. An aborted layer costs at most `F`. -/
theorem layer_potential (A F cap n d c c' total cost : ℕ) (ok ok' : Bool) (hd : d < n)
    (hcost : cost ≤ (if ok then A * (c + c') else 0) + F)
    (hok : ok = true → total < cap)
    (hok' : ok' = true → ok = true ∧ total + c' < cap)
    (hover : ok = true → ok' = false → c' ≤ cap - total + 2 * c) :
    cost + layerPotential A F cap n (d + 1) ok' c' (total + c') ≤
      layerPotential A F cap n d ok c total := by
  unfold layerPotential
  have hn : n - d = (n - (d + 1)) + 1 := by omega
  rw [hn, Nat.add_mul, Nat.one_mul]
  cases ok <;> cases ok' <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hcost ⊢
  · omega
  · exact absurd (hok' rfl).1 (by simp)
  · have := hover rfl rfl
    have h1 : A * (c + c') ≤ A * (3 * c + 4 * (cap - total)) := Nat.mul_le_mul_left _ (by omega)
    omega
  · obtain ⟨-, hlt⟩ := hok' rfl
    have h1 : A * (c + c') + A * (3 * c' + 4 * (cap - (total + c'))) ≤
        A * (3 * c + 4 * (cap - total)) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega

/-- **Cost of the layers.** Summing `layer_potential` over the layers: `n` layers cost at most
the initial potential, `A · (3 · count₀ + 4 · cap) + n · F`. -/
theorem layers_cost_le (A F cap n : ℕ) (cost count total : ℕ → ℕ) (ok : ℕ → Bool)
    (hstep : ∀ d < n, cost d + layerPotential A F cap n (d + 1) (ok (d + 1)) (count (d + 1))
      (total (d + 1)) ≤ layerPotential A F cap n d (ok d) (count d) (total d)) :
    ∑ d ∈ Finset.range n, cost d ≤ layerPotential A F cap n 0 (ok 0) (count 0) (total 0) := by
  have h : ∀ k ≤ n, ∑ d ∈ Finset.range k, cost d +
      layerPotential A F cap n k (ok k) (count k) (total k) ≤
      layerPotential A F cap n 0 (ok 0) (count 0) (total 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have := hstep k (by omega)
      have := ih (by omega)
      omega
  have := h n le_rfl
  omega

end Cslib.Complexity.SharpNFA.Client
