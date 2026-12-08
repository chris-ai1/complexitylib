/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Median
import CslibFrontier.Tactic.Realize

/-!
# Certificate of the median key

`realizes_radixStep` and `realizes_medianKey` certify one radix pass and the whole median with
`realize`; their domains are the hypotheses of `radixStep_spec` and `medianKey_spec`.

## Main results

* `realizes_radixStep`, `realizes_medianKey`: the certificates.
-/

@[expose] public section

-- These certificates charge loop environment setup before entering the loop.
set_option realize.stageLoopEnv true

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.Algorithms.WordRAM Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

theorem digitStep_result (base i : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (digitStep (base, i)) = i + 1 ∧
      ((Memory.spec 0).clientState s (digitStep (base, i))).frontier = s.frontier := by
  exact ⟨by simp [digitStep, client_simps], rfl⟩

theorem buildStep_result (keys recs i : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (buildStep ((keys, recs), i)) = i + 1 ∧
      ((Memory.spec 0).clientState s (buildStep ((keys, recs), i))).frontier = s.frontier := by
  exact ⟨by simp [buildStep, client_simps], rfl⟩

/-- The domain of a radix pass: the hypotheses of `radixStep_spec`. -/
def RadixFits (w : ℕ) (y : ℕ × ℕ) (s : Memory.State) : Prop :=
  ∃ l : List (Fin 3 → ℕ), l.length = y.1 ∧ HoldsRecords 3 y.2 l s.mem ∧
    y.2 + 3 * y.1 ≤ s.frontier ∧ Fits w (s.frontier + 3 + 3 * y.1)

theorem realizes_radixStep :
    Realizes .exact radixStep WordEncoding.encode WordEncoding.encode RadixFits
      (fun y _ => y.1) := by
  realize [realizes_countingSortProg]
  all_goals
    obtain ⟨l, hl, hrec, hin, hfit⟩ := h
    have hdl := digitLoop_spec hmem hrec (hl ▸ hin)
    rw [hl] at hdl
    obtain ⟨-, -, -, htf, -, hrt⟩ := framedTriple_iff_realization.mp hdl
    have hfr := hmem.frontier_fits
  · refine iterationSafe_of_invariant (fun k a t => a = k ∧ t.frontier = s.frontier)
      ⟨rfl, rfl⟩ fun k hk a t ⟨ha, htf'⟩ => ?_
    subst ha
    obtain ⟨hr, hf⟩ := digitStep_result d.2 a t
    refine ⟨?_, hr, hf.trans htf'⟩
    have hb : d.2 + 3 * a + 2 < s.frontier := by omega
    dsimp only
    exact ⟨hfit.of_le (by omega), ⟨hfit.of_le (by omega), by omega, hfit.of_le (by omega)⟩,
      ⟨hfit.of_le (by omega), by omega, hfit.of_le (by omega)⟩, hfit.of_le (by omega)⟩
  all_goals
    first
      | exact hfit.of_le (by omega)
      | omega
      | (intro i hi
         have := hrt i (by rw [List.length_map]; omega) 0
         simp only [Fin.val_zero, Nat.add_zero, List.getElem_map, digitRec] at this
         rw [this]
         exact Nat.mod_lt _ (by omega))

/-- The domain of the median: keys `ks` at `keys`, records after them, and room for the passes. -/
def MedianFits (w : ℕ) (y : ℕ × ℕ × ℕ × ℕ) (s : Memory.State) : Prop :=
  ∃ ks : List ℕ, ks.length = y.2.2.1 ∧ (∀ i (h : i < ks.length), s.mem (y.1 + i) = ks[i]) ∧
    y.1 + y.2.2.1 ≤ y.2.1 ∧ y.2.1 + 3 * y.2.2.1 ≤ s.frontier ∧ 0 < y.2.2.1 ∧
    Fits w (s.frontier + 3 + y.2.2.2 * (3 + 3 * y.2.2.1))

/-- A loop whose body work is the constant `c` in its environment works `n * (c + 1)`. -/
theorem iterationWork_const {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    {work : δ × σ → Memory.State → ℕ} {c : ℕ} {d : δ} (hc : ∀ a s, work (d, a) s = c) :
    ∀ (n : ℕ) (a : σ) (s : Memory.State), iterationWork body work d n a s = n * (c + 1)
  | 0, _, _ => by rw [iterationWork, Nat.zero_mul]
  | n + 1, a, s => by
    rw [iterationWork, hc, iterationWork_const body hc n, Nat.succ_mul]
    omega

theorem realizes_medianKey :
    Realizes .exact medianKey WordEncoding.encode WordEncoding.encode MedianFits
      (fun y _ => y.2.2.2 * (y.2.2.1 + 1)) := by
  realize [realizes_radixStep]
  all_goals
    obtain ⟨keys, recs, count, passes⟩ := d
    obtain ⟨ks, hl, hk, hlay, hin, hpos, hfit⟩ := h
    dsimp only at *
    have hfr := hmem.frontier_fits
    have hb := buildLoop_spec hmem hk (hl ▸ hlay) (hl ▸ hin)
    rw [hl] at hb
    obtain ⟨-, -, -, htf1, hwf1, hrec1⟩ := framedTriple_iff_realization.mp hb
    have hlen : (ks.map keyRec).length = count := by rw [List.length_map, hl]
  · refine iterationSafe_of_invariant (fun k a t => a = k ∧ t.frontier = s.frontier)
      ⟨rfl, rfl⟩ fun k hk a t ⟨ha, htf'⟩ => ?_
    subst ha
    obtain ⟨hr, hf⟩ := buildStep_result keys recs a t
    refine ⟨?_, hr, hf.trans htf'⟩
    dsimp only
    have h1 : recs + 3 * a + 2 < s.frontier := by omega
    exact ⟨hfr.of_le (show keys + a ≤ s.frontier by omega), hfr.of_le (by omega),
      hfr.of_le (by omega), hfr.of_le (by omega), hfr.of_le (by omega)⟩
  · refine iterationSafe_of_invariant (fun k b t => Memory.WellFormed w t ∧
      HoldsRecords 3 b (radixPass^[k] (ks.map keyRec)) t.mem ∧ b + 3 * count ≤ t.frontier ∧
      t.frontier ≤ s.frontier + k * (2 + 3 * count)) ⟨hwf1, hrec1, by omega, by omega⟩
      fun k hk b t ⟨hwt, hrt, hbt, hft⟩ => ?_
    have hm1 := Nat.mul_le_mul_right (3 + 3 * count) (show k + 1 ≤ passes by omega)
    have hm2 : k * (2 + 3 * count) ≤ k * (3 + 3 * count) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.succ_mul] at hm1
    have hfit' : Fits w (t.frontier + 3 + 3 * count) := hfit.of_le (by omega)
    have hlk := radixPass_iterate_length (ks.map keyRec) k
    rw [hlen] at hlk
    refine ⟨⟨_, hlk, hrt, hbt, hfit'⟩, ?_⟩
    have hs := radixStep_spec (l := radixPass^[k] (ks.map keyRec)) hwt hrt (by rw [hlk]; exact hbt)
      (hfit'.of_le (by rw [hlk]; omega))
    rw [hlk] at hs
    obtain ⟨-, -, -, hb', htf', hwt', hrt'⟩ := framedTriple_iff_realization.mp hs
    refine ⟨hwt', ?_, by rw [hb', htf'], ?_⟩
    · rw [Function.iterate_succ_apply']
      exact hrt'
    · rw [htf', Nat.succ_mul k]
      omega
  · omega
  · have hr := radixLoop_spec passes hwf1 hrec1 (by rw [hlen, htf1]; exact hin)
      (by rw [hlen, htf1]; exact hfit.of_le (by
        have : passes * (2 + 3 * count) ≤ passes * (3 + 3 * count) :=
          Nat.mul_le_mul_left _ (by omega)
        omega))
    rw [hlen] at hr
    obtain ⟨-, -, -, hwt, -, hbt⟩ := framedTriple_iff_realization.mp hr
    exact hwt.frontier_fits.of_le (by omega)
  · exact hfit.of_le (by omega)
  · rw [iterationWork_const _ fun _ _ => rfl]

end Cslib.Complexity.SharpNFA.Client
