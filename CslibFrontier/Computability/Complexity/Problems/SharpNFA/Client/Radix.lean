/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CountingSort
public import Mathlib.Data.List.Sort

/-!
# Binary radix sort from counting-sort passes

A record has three words: the current digit, the remaining digits and the key. A pass replaces
the digit by the lowest remaining bit (`digitRec`) and sorts stably by it with the two-key
`countingSortPure` (`radixPass`). After `P` passes from the records `keyRec k` of keys below
`2 ^ P`, the keys are sorted (`radixPass_iterate_keys`): each pass keeps the records ordered by
the key modulo the next power of two.

## Main definitions

* `keyRec`, `digitRec`, `radixPass`: records and one pass.

## Main results

* `radixPass_inv`: the invariant of a pass.
* `radixPass_iterate_keys`: the keys after `P` passes are the sorted keys.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.Algorithms.WordRAM

/-- The record of a key: no digit yet, all digits remaining. -/
def keyRec (k : ℕ) : Fin 3 → ℕ := ![0, k, k]

/-- Move the lowest remaining bit into the digit word. -/
def digitRec (r : Fin 3 → ℕ) : Fin 3 → ℕ := ![r 1 % 2, r 1 / 2, r 2]

/-- One pass: the digits, then a stable sort by the digit. -/
def radixPass (l : List (Fin 3 → ℕ)) : List (Fin 3 → ℕ) :=
  countingSortPure 2 (fun r => r 0) (l.map digitRec)

/-- After `p` passes: the keys are a permutation of `keys`, the remaining digits are the key
shifted by `p`, and the records are ordered by the key modulo `2 ^ p`. -/
def RadixInv (keys : List ℕ) (p : ℕ) (l : List (Fin 3 → ℕ)) : Prop :=
  (l.map fun r => r 2).Perm keys ∧ (∀ r ∈ l, r 1 = r 2 / 2 ^ p) ∧
    l.Pairwise fun a b => a 2 % 2 ^ p ≤ b 2 % 2 ^ p

theorem radixInv_zero (keys : List ℕ) : RadixInv keys 0 (keys.map keyRec) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [List.map_map, Function.comp_def, keyRec]
  · intro r hr
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr
    simp [keyRec]
  · simp only [pow_zero, Nat.mod_one, le_refl]
    exact List.pairwise_of_forall fun _ _ => trivial

/-- **One pass.** -/
theorem radixPass_inv {keys : List ℕ} {p : ℕ} {l : List (Fin 3 → ℕ)} (h : RadixInv keys p l) :
    RadixInv keys (p + 1) (radixPass l) := by
  obtain ⟨hperm, hrest, hpair⟩ := h
  have hbound : ∀ r ∈ l.map digitRec, r 0 < 2 := fun r hr => by
    obtain ⟨r₀, -, rfl⟩ := List.mem_map.mp hr
    simp only [digitRec, Matrix.cons_val_zero]
    omega
  have hsort := countingSortPure_perm 2 (fun r => r 0) (l.map digitRec) hbound
  have hkey : ∀ r : Fin 3 → ℕ, digitRec r 2 = r 2 := fun r => rfl
  have hmem : ∀ r ∈ radixPass l, ∃ r₀ ∈ l, r = digitRec r₀ := fun r hr => by
    obtain ⟨r₀, h₀, rfl⟩ := List.mem_map.mp (hsort.mem_iff.mp hr)
    exact ⟨r₀, h₀, rfl⟩
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · refine ((hsort.map _).trans ?_).trans hperm
    rw [List.map_map]
    rfl
  · obtain ⟨r₀, h₀, rfl⟩ := hmem r hr
    change r₀ 1 / 2 = r₀ 2 / 2 ^ (p + 1)
    rw [hrest r₀ h₀, Nat.div_div_eq_div_mul, pow_succ]
  · have hst := countingSortPure_stable 2 (fun r => r 0)
      (R := fun a b => a 2 % 2 ^ p ≤ b 2 % 2 ^ p) (xs := l.map digitRec)
      (List.pairwise_map.mpr (hpair.imp fun h => h))
    refine hst.imp_of_mem fun {a b} ha hb hab => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := hmem a ha
    obtain ⟨b₀, hb₀, rfl⟩ := hmem b hb
    have hda : digitRec a₀ 0 = a₀ 2 / 2 ^ p % 2 := by
      change a₀ 1 % 2 = _; rw [hrest a₀ ha₀]
    have hdb : digitRec b₀ 0 = b₀ 2 / 2 ^ p % 2 := by
      change b₀ 1 % 2 = _; rw [hrest b₀ hb₀]
    rw [hkey, hkey] at hab ⊢
    rw [hda, hdb] at hab
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
    have ha' : a₀ 2 % 2 ^ p < 2 ^ p := Nat.mod_lt _ (by positivity)
    rcases hab with hlt | ⟨heq, hle⟩
    · have h0 : a₀ 2 / 2 ^ p % 2 = 0 := by omega
      have h1 : b₀ 2 / 2 ^ p % 2 = 1 := by omega
      rw [h0, h1]
      omega
    · rw [heq]
      omega

theorem radixPass_iterate_inv (keys : List ℕ) :
    ∀ P, RadixInv keys P (radixPass^[P] (keys.map keyRec))
  | 0 => radixInv_zero keys
  | P + 1 => by
    rw [Function.iterate_succ_apply']
    exact radixPass_inv (radixPass_iterate_inv keys P)

/-- **Radix sort.** After `P` passes over keys below `2 ^ P`, the keys of the records are the
sorted keys. -/
theorem radixPass_iterate_keys (keys : List ℕ) (P : ℕ) (hk : ∀ k ∈ keys, k < 2 ^ P) :
    (radixPass^[P] (keys.map keyRec)).map (fun r => r 2) =
      keys.mergeSort fun a b => decide (a ≤ b) := by
  obtain ⟨hperm, -, hpair⟩ := radixPass_iterate_inv keys P
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ (List.pairwise_mergeSort' (· ≤ ·) keys)
    (hperm.trans (List.mergeSort_perm _ _).symm)
  rw [List.pairwise_map]
  refine hpair.imp_of_mem fun {a b} ha hb hab => ?_
  have hka : a 2 < 2 ^ P := hk _ (hperm.mem_iff.mp (List.mem_map_of_mem ha))
  have hkb : b 2 < 2 ^ P := hk _ (hperm.mem_iff.mp (List.mem_map_of_mem hb))
  rwa [Nat.mod_eq_of_lt hka, Nat.mod_eq_of_lt hkb] at hab

end Cslib.Complexity.SharpNFA.Client
