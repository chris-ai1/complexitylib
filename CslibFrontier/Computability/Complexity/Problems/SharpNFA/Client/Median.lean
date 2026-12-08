/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Radix
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Basic

/-!
# The median key by radix sort

`medianKey` copies the `count` keys at `keys` into three-word records at `recs` (`buildStep`),
runs `passes` binary radix passes (`radixStep`: the digits of every record, `digitStep`, then
`countingSortProg` by the digit into a fresh block), and reads the key of the middle record.
With keys below `2 ^ passes` it returns the upper median of the keys (`medianKey_spec`). Each pass
costs linear time in `count`, so the sort is linear in the number of repetitions.

## Main definitions

* `digitStep`, `radixStep`, `buildStep`, `medianKey`: the clients.

## Main results

* `digitLoop_spec`, `radixStep_spec`, `radixLoop_spec`, `buildLoop_spec`, `medianKey_spec`.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.Algorithms.WordRAM Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The digit of record `i`: the lowest remaining bit, and the remaining bits shifted. -/
def digitStep : ℕ × ℕ → Memory.Prog ℕ
  | (base, i) => do
    let v ← Memory.read (base + 3 * i + 1)
    Memory.write (base + 3 * i) (v % 2)
    Memory.write (base + 3 * i + 1) (v / 2)
    Pure.pure (i + 1)

/-- One radix pass over the `count` records at `base`; returns the sorted block. -/
def radixStep : ℕ × ℕ → Memory.Prog ℕ
  | (count, base) => do
    let _ ← iterate digitStep base count 0
    let out ← countingSortProg ⟨2, count, 3, 0, base⟩
    Pure.pure out.base

/-- The record of key `i`. -/
def buildStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((keys, recs), i) => do
    let k ← Memory.read (keys + i)
    Memory.write (recs + 3 * i) 0
    Memory.write (recs + 3 * i + 1) k
    Memory.write (recs + 3 * i + 2) k
    Pure.pure (i + 1)

/-- The upper median of the `count` keys at `keys`, by `passes` radix passes. -/
def medianKey : ℕ × ℕ × ℕ × ℕ → Memory.Prog ℕ
  | (keys, recs, count, passes) => do
    let _ ← iterate buildStep (keys, recs) count 0
    let b ← iterate radixStep count passes recs
    Memory.read (b + 3 * (count / 2) + 2)

theorem wellFormed_update {w : ℕ} {s : Memory.State} (h : Memory.WellFormed w s) {a v : ℕ}
    (hv : Fits w v) : Memory.WellFormed w ⟨Function.update s.mem a v, s.frontier⟩ :=
  ⟨h.frontier_fits, fun b => by
    by_cases hb : b = a
    · subst hb; simpa using hv
    · simpa [Function.update_of_ne hb] using h.mem_fits b⟩

theorem fin3_cases (f : Fin 3) : f = 0 ∨ f = 1 ∨ f = 2 := by
  fin_cases f <;> simp

/-- **Digits.** The digit loop replaces every record by `digitRec` of it. -/
theorem digitLoop_spec {w base : ℕ} {s : Memory.State} {l : List (Fin 3 → ℕ)}
    (hwf : Memory.WellFormed w s) (hrec : HoldsRecords 3 base l s.mem)
    (hin : base + 3 * l.length ≤ s.frontier) :
    Memory.FramedTriple w s (iterate digitStep base l.length 0) (3 * l.length) Set.univ
      fun _ t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        HoldsRecords 3 base (l.map digitRec) t.mem := by
  refine (Memory.FramedTriple.iterate (safe := fun _ _ _ => True) (a₀ := 0)
    (fun k (a : ℕ) t => a = k ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      ∀ j (hj : j < l.length) (f : Fin 3),
        t.mem (base + 3 * j + f.val) = (if j < k then digitRec l[j] else l[j]) f)
    ⟨rfl, rfl, hwf, fun j hj f => by rw [ite_eq_right (Nat.not_lt_zero _)]; exact hrec j hj f⟩
    (fun k hk a t ⟨ha, htf, hwt, hrt⟩ _ => ⟨trivial, ?_⟩)
    fun a t ⟨_, htf, hwt, hrt⟩ _ => ⟨htf, hwt, fun j hj f => by
      have hj' : j < l.length := by simpa using hj
      have := hrt j hj' f
      rw [ite_eq_left hj'] at this
      rw [List.getElem_map]
      exact this⟩).2.mono (by rw [Nat.mul_comm]) fun _ _ h => h
  subst ha
  have hv := hrt a hk 1
  rw [ite_eq_right (Nat.lt_irrefl _)] at hv
  simp only [Fin.val_one] at hv
  have hk3 : 3 * a + 2 < 3 * l.length := by omega
  suffices hstep : Memory.FramedTriple w t (digitStep (base, a)) (0 + 1 + 1 + 1)
      (insert (base + 3 * a) (insert (base + 3 * a + 1) Set.univ)) fun r t' => r = a + 1 ∧
        t'.frontier = s.frontier ∧ Memory.WellFormed w t' ∧ ∀ j (hj : j < l.length) (f : Fin 3),
          t'.mem (base + 3 * j + f.val) = (if j < a + 1 then digitRec l[j] else l[j]) f from
    (hstep.frame_mono (Set.subset_univ _)).mono (by omega) fun _ _ h => h
  dsimp only [digitStep]
  refine Memory.FramedTriple.read_bind (show base + 3 * a + 1 < t.frontier by omega) ?_
  refine Memory.FramedTriple.write_bind (show base + 3 * a < t.frontier by omega)
    ((hwt.mem_fits _).of_le (Nat.mod_le _ _)) ?_
  refine Memory.FramedTriple.write_bind (by dsimp only; omega)
    ((hwt.mem_fits _).of_le (Nat.div_le_self _ _)) ?_
  refine Memory.FramedTriple.pure ?_
  refine ⟨rfl, htf, wellFormed_update (wellFormed_update hwt
    ((hwt.mem_fits _).of_le (Nat.mod_le _ _))) ((hwt.mem_fits _).of_le
      (Nat.div_le_self _ _)), fun j hj f => ?_⟩
  dsimp only
  by_cases hja : j = a
  · subst hja
    rw [ite_eq_left (Nat.lt_succ_self _)]
    rcases fin3_cases f with rfl | rfl | rfl
    · simp only [Fin.val_zero, Nat.add_zero]
      rw [Function.update_of_ne (by omega), Function.update_self, hv]
      rfl
    · simp only [Fin.val_one]
      rw [Function.update_self, hv]
      rfl
    · simp only [show ((2 : Fin 3) : ℕ) = 2 from rfl]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have := hrt j hj 2
      rw [ite_eq_right (Nat.lt_irrefl _)] at this
      exact this
  · have hf := f.isLt
    have hne : 3 * j + f.val ≠ 3 * a ∧ 3 * j + f.val ≠ 3 * a + 1 := by omega
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hrt j hj f]
    by_cases hjl : j < a
    · rw [ite_eq_left hjl, ite_eq_left (show j < a + 1 by omega)]
    · rw [ite_eq_right hjl, ite_eq_right (show ¬j < a + 1 by omega)]

theorem radixPass_length (l : List (Fin 3 → ℕ)) : (radixPass l).length = l.length := by
  rw [radixPass, (countingSortPure_perm 2 _ _ fun r hr => by
    obtain ⟨r₀, -, rfl⟩ := List.mem_map.mp hr
    simp only [digitRec, Matrix.cons_val_zero]
    omega).length_eq, List.length_map]

theorem radixPass_iterate_length (l : List (Fin 3 → ℕ)) :
    ∀ k, (radixPass^[k] l).length = l.length
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', radixPass_length, radixPass_iterate_length l k]

/-- **A radix pass.** -/
theorem radixStep_spec {w base : ℕ} {s : Memory.State} {l : List (Fin 3 → ℕ)}
    (hwf : Memory.WellFormed w s) (hrec : HoldsRecords 3 base l s.mem)
    (hin : base + 3 * l.length ≤ s.frontier) (hfit : Fits w (s.frontier + 2 + 3 * l.length)) :
    Memory.FramedTriple w s (radixStep (l.length, base)) (15 * l.length + 8) Set.univ
      fun b t => b = s.frontier + 2 ∧ t.frontier = s.frontier + 2 + 3 * l.length ∧
        Memory.WellFormed w t ∧ HoldsRecords 3 b (radixPass l) t.mem := by
  dsimp only [radixStep]
  refine (Memory.FramedTriple.call (c₂ := 2 * (3 * l.length) + 6 * l.length + 3 * 2 + 2 + 0)
    (digitLoop_spec hwf hrec hin) subset_rfl
    fun _ t ⟨htf, hwt, hrt⟩ _ => ?_).mono (by omega) fun _ _ h => h
  have hbound : ∀ r ∈ l.map digitRec, r ⟨0, by omega⟩ < 2 := fun r hr => by
    obtain ⟨r₀, -, rfl⟩ := List.mem_map.mp hr
    change r₀ 1 % 2 < 2
    omega
  have hcs := countingSortProg_spec (numKeys := 2) (keyOff := 0) hwt hrt
    (by rw [List.length_map, htf]; exact hin) (by omega) hbound
    (by rw [List.length_map, htf]; exact hfit)
  rw [List.length_map] at hcs
  refine Memory.FramedTriple.call (c₂ := 0) hcs (Set.empty_subset _) fun out t' hq _ => ?_
  obtain ⟨hout, -, htf', hwt', hrt'⟩ := hq
  subst hout
  exact Memory.FramedTriple.pure ⟨by rw [htf], by rw [htf', htf], hwt', hrt'⟩

/-- **The radix passes.** -/
theorem radixLoop_spec {w base : ℕ} {s : Memory.State} {l : List (Fin 3 → ℕ)} (P : ℕ)
    (hwf : Memory.WellFormed w s) (hrec : HoldsRecords 3 base l s.mem)
    (hin : base + 3 * l.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + P * (2 + 3 * l.length))) :
    Memory.FramedTriple w s (iterate radixStep l.length P base) ((15 * l.length + 8) * P)
      Set.univ fun b t => Memory.WellFormed w t ∧ HoldsRecords 3 b (radixPass^[P] l) t.mem ∧
        b + 3 * l.length ≤ t.frontier := by
  refine (Memory.FramedTriple.iterate (safe := fun _ _ _ => True) (a₀ := base)
    (fun k b t => Memory.WellFormed w t ∧ HoldsRecords 3 b (radixPass^[k] l) t.mem ∧
      b + 3 * l.length ≤ t.frontier ∧ t.frontier ≤ s.frontier + k * (2 + 3 * l.length))
    ⟨hwf, hrec, hin, by omega⟩ (fun k hk b t ⟨hwt, hrt, hbt, hft⟩ _ => ⟨trivial, ?_⟩)
    fun b t ⟨hwt, hrt, hbt, _⟩ _ => ⟨hwt, hrt, hbt⟩).2
  have hlen := radixPass_iterate_length l k
  have hk1 : (k + 1) * (2 + 3 * l.length) ≤ P * (2 + 3 * l.length) :=
    Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at hk1
  have hs := radixStep_spec (l := radixPass^[k] l) hwt hrt (by rw [hlen]; exact hbt)
    (hfit.of_le (by rw [hlen]; omega))
  rw [hlen] at hs
  refine hs.mono le_rfl fun b' t' ⟨hb', htf', hwt', hrt'⟩ => ⟨hwt', ?_, ?_, ?_⟩
  · rw [Function.iterate_succ_apply']
    exact hrt'
  · omega
  · rw [Nat.succ_mul]
    omega

/-- **The records.** -/
theorem buildLoop_spec {w keys recs : ℕ} {s : Memory.State} {ks : List ℕ}
    (hwf : Memory.WellFormed w s) (hk : ∀ i (h : i < ks.length), s.mem (keys + i) = ks[i])
    (hlay : keys + ks.length ≤ recs) (hin : recs + 3 * ks.length ≤ s.frontier) :
    Memory.FramedTriple w s (iterate buildStep (keys, recs) ks.length 0) (4 * ks.length)
      Set.univ fun _ t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        HoldsRecords 3 recs (ks.map keyRec) t.mem := by
  refine (Memory.FramedTriple.iterate (safe := fun _ _ _ => True) (a₀ := 0)
    (fun k (a : ℕ) t => a = k ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      (∀ i (h : i < ks.length), t.mem (keys + i) = ks[i]) ∧
      ∀ j (hj : j < ks.length), j < k → ∀ f : Fin 3, t.mem (recs + 3 * j + f.val) = keyRec ks[j] f)
    ⟨rfl, rfl, hwf, hk, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk a t ⟨ha, htf, hwt, hkt, hrt⟩ _ => ⟨trivial, ?_⟩)
    fun a t ⟨_, htf, hwt, _, hrt⟩ _ => ⟨htf, hwt, fun j hj f => by
      have hj' : j < ks.length := by simpa using hj
      rw [List.getElem_map]
      exact hrt j hj' hj' f⟩).2.mono (by rw [Nat.mul_comm]) fun _ _ h => h
  subst ha
  have hfk := hwt.mem_fits (keys + a)
  suffices hstep : Memory.FramedTriple w t (buildStep ((keys, recs), a)) (0 + 1 + 1 + 1 + 1)
      (insert (recs + 3 * a) (insert (recs + 3 * a + 1) (insert (recs + 3 * a + 2) Set.univ)))
      fun r t' => r = a + 1 ∧ t'.frontier = s.frontier ∧ Memory.WellFormed w t' ∧
        (∀ i (h : i < ks.length), t'.mem (keys + i) = ks[i]) ∧
        ∀ j (hj : j < ks.length), j < a + 1 → ∀ f : Fin 3,
          t'.mem (recs + 3 * j + f.val) = keyRec ks[j] f from
    (hstep.frame_mono (Set.subset_univ _)).mono (by omega) fun _ _ h => h
  dsimp only [buildStep]
  refine Memory.FramedTriple.read_bind (show keys + a < t.frontier by omega) ?_
  refine Memory.FramedTriple.write_bind (show recs + 3 * a < t.frontier by omega)
    (hwf.mem_fits 0 |>.of_le (Nat.zero_le _)) ?_
  refine Memory.FramedTriple.write_bind (by dsimp only; omega) hfk ?_
  refine Memory.FramedTriple.write_bind (by dsimp only; omega) hfk ?_
  refine Memory.FramedTriple.pure ⟨rfl, htf,
    wellFormed_update (wellFormed_update (wellFormed_update hwt
      (hwf.mem_fits 0 |>.of_le (Nat.zero_le _))) hfk) hfk, fun i hi => ?_, fun j hj hja f => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hkt i hi
  · dsimp only
    have hka := hkt a hk
    by_cases hj' : j = a
    · subst hj'
      rcases fin3_cases f with rfl | rfl | rfl
      · simp only [Fin.val_zero, Nat.add_zero]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
        rfl
      · simp only [Fin.val_one]
        rw [Function.update_of_ne (by omega), Function.update_self, hka]
        rfl
      · simp only [show ((2 : Fin 3) : ℕ) = 2 from rfl]
        rw [Function.update_self, hka]
        rfl
    · have hf := f.isLt
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hrt j hj (by omega) f

/-- **The median key.** With the keys `ks` at `keys` below `2 ^ passes`, `medianKey` returns the
upper median of the keys. -/
theorem medianKey_spec {w keys recs passes : ℕ} {s : Memory.State} {ks : List ℕ}
    (hwf : Memory.WellFormed w s) (hk : ∀ i (h : i < ks.length), s.mem (keys + i) = ks[i])
    (hlay : keys + ks.length ≤ recs) (hin : recs + 3 * ks.length ≤ s.frontier)
    (hbits : ∀ k ∈ ks, k < 2 ^ passes) (hpos : 0 < ks.length)
    (hfit : Fits w (s.frontier + passes * (2 + 3 * ks.length))) :
    Memory.FramedTriple w s (medianKey (keys, recs, ks.length, passes))
      (4 * ks.length + ((15 * ks.length + 8) * passes + 1)) Set.univ fun r _ =>
        r = ((ks.mergeSort fun a b => decide (a ≤ b))[ks.length / 2]?).getD 0 := by
  dsimp only [medianKey]
  refine Memory.FramedTriple.call (buildLoop_spec hwf hk hlay hin) subset_rfl
    fun _ t ⟨htf, hwt, hrt⟩ _ => ?_
  have hl : (ks.map keyRec).length = ks.length := List.length_map _
  have hr := radixLoop_spec passes hwt hrt (by rw [hl, htf]; exact hin)
    (by rw [hl, htf]; exact hfit)
  rw [hl] at hr
  refine Memory.FramedTriple.call hr subset_rfl fun b t' ⟨_, hrt', hbt'⟩ _ => ?_
  have hmid : ks.length / 2 < (radixPass^[passes] (ks.map keyRec)).length := by
    rw [radixPass_iterate_length, hl]; omega
  refine Memory.FramedTriple.read (show b + 3 * (ks.length / 2) + 2 < t'.frontier by omega) ?_
  have := hrt' (ks.length / 2) hmid 2
  simp only [show ((2 : Fin 3) : ℕ) = 2 from rfl] at this
  rw [this]
  have hsorted := radixPass_iterate_keys ks passes hbits
  have hm2 : ks.length / 2 < (ks.mergeSort fun a b => decide (a ≤ b)).length := by
    rw [List.length_mergeSort]; omega
  rw [List.getElem?_eq_getElem hm2, Option.getD_some]
  have := congrArg (fun l => l[ks.length / 2]?) hsorted
  simp only [List.getElem?_map, List.getElem?_eq_getElem hmid, List.getElem?_eq_getElem hm2,
    Option.map_some, Option.some.injEq] at this
  exact this

end Cslib.Complexity.SharpNFA.Client
