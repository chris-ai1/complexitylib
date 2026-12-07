/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Basic
import Mathlib.Data.List.OfFn

/-!
# Canonical paths of the counting sampler

The last letter and destination choose a unique predecessor from the reachable-state row.
Following these choices backward identifies the shared prefix sites of two canonical paths.
The number of suffixes sharing a site is bounded by the concatenation argument of
Meel and de Colnet, revised manuscript §3, Lemma 3.5.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA

open Automata

/-- A prefix together with the state at which its sample flag is stored. -/
structure PrefixSite (x : Instance) where
  /-- The word read so far. -/
  word : List Bool
  /-- The last state of the run. -/
  state : Fin x.states
  deriving DecidableEq

/-- Peel one letter and look up its fixed predecessor, as in the cached sampler. -/
def PrefixSite.parent {x : Instance} (site : PrefixSite x) : Option (PrefixSite x) := do
  let b ← site.word.getLast?
  let w := site.word.dropLast
  let q ← x.predecessor (x.reachable w) b site.state
  pure ⟨w, q⟩

theorem PrefixSite.parent_append {x : Instance} (w : List Bool) (b : Bool) (q : Fin x.states) :
    (⟨w ++ [b], q⟩ : PrefixSite x).parent =
      (x.predecessor (x.reachable w) b q).map (fun p => ⟨w, p⟩) := by
  simp [parent, Option.map_eq_bind]

/-- The selected predecessor is in the row and has the required transition. -/
private theorem predecessor_sound {x : Instance} {row : Fin x.states → Bool} {b : Bool}
    {q p : Fin x.states} (h : x.predecessor row b q = some p) :
    row p = true ∧ x.transition p b q = true := by
  simpa using List.find?_some h

/-- Every selected parent is connected to its child by one transition of that word. -/
theorem PrefixSite.parent_sound {x : Instance} {child previous : PrefixSite x}
    (h : child.parent = some previous) :
    ∃ b, previous.word ++ [b] = child.word ∧
      x.reachable previous.word previous.state = true ∧
      x.automaton.MTr previous.state [b] child.state := by
  obtain ⟨word, q⟩ := child
  obtain rfl | ⟨w, b, rfl⟩ := word.eq_nil_or_concat'
  · simp [parent] at h
  · rw [parent_append, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    exact ⟨b, rfl, (predecessor_sound hp).1, .single _ (predecessor_sound hp).2⟩

/-- Walk backward by exactly the given number of steps. -/
def PrefixSite.ancestor {x : Instance} (site : PrefixSite x) : ℕ → Option (PrefixSite x)
  | 0 => some site
  | k + 1 => site.parent.bind (fun p => p.ancestor k)

theorem PrefixSite.ancestor_add {x : Instance} (site : PrefixSite x) (a b : ℕ) :
    site.ancestor (a + b) = (site.ancestor a).bind (fun p => p.ancestor b) := by
  induction a generalizing site with
  | zero => simp [ancestor]
  | succ a ih =>
      rw [Nat.succ_add, ancestor, ancestor]
      cases he : site.parent with
      | none => rfl
      | some p => exact ih p

/-- Every pair of sites with a common ancestor shares the rest of the path backward from it. -/
theorem PrefixSite.ancestor_add_eq_of_eq {x : Instance} {u v : PrefixSite x} {a : ℕ}
    (h : u.ancestor a = v.ancestor a) (b : ℕ) :
    u.ancestor (a + b) = v.ancestor (a + b) := by
  rw [ancestor_add, ancestor_add, h]

/-- The suffix after an ancestor labels an actual path to the original destination. -/
theorem PrefixSite.ancestor_sound {x : Instance} {site previous : PrefixSite x} {k : ℕ}
    (h : site.ancestor k = some previous) :
    ∃ suffix, suffix.length = k ∧ previous.word ++ suffix = site.word ∧
      x.automaton.MTr previous.state suffix site.state := by
  induction k generalizing site with
  | zero =>
    obtain rfl := Option.some.inj h
    exact ⟨[], rfl, List.append_nil _, .refl⟩
  | succ k ih =>
    rw [ancestor, Option.bind_eq_some_iff] at h
    obtain ⟨middle, hparent, hancestor⟩ := h
    obtain ⟨b, hb, _, hstep⟩ := parent_sound hparent
    obtain ⟨suffix, hlen, hsuffix, hpath⟩ := ih hancestor
    exact ⟨suffix ++ [b], by simp [hlen], by rw [← List.append_assoc, hsuffix, hb],
      hpath.comp _ hstep⟩

/-- The distinct suffixes whose paths pass through the specified prefix and state. -/
def Instance.canonicalSuffixes (x : Instance) {depth : ℕ} (word : Fin depth → Bool)
    (via target : Fin x.states) (remaining : ℕ) : Finset (Fin remaining → Bool) :=
  Finset.univ.filter fun z =>
    (⟨List.ofFn (Fin.append word z), target⟩ : PrefixSite x).ancestor remaining =
      some ⟨List.ofFn word, via⟩

/-- Fixing the shared prefix site bounds its possible partner words. The same bound applies
to the subset whose paths first diverge immediately after that site. -/
theorem Instance.card_wordsAt_mul_card_canonicalSuffixes_le (x : Instance) {depth remaining : ℕ}
    (word : Fin depth → Bool) (via target : Fin x.states) :
    (x.wordsAt depth via).card * (x.canonicalSuffixes word via target remaining).card ≤
      (x.wordsAt (depth + remaining) target).card := by
  apply x.card_wordsAt_mul_card_le
  intro z hz
  obtain ⟨suffix, _, hsuffix, hpath⟩ := PrefixSite.ancestor_sound (Finset.mem_filter.mp hz).2
  rw [List.ofFn_fin_append] at hsuffix
  have he : suffix = List.ofFn z := List.append_cancel_left hsuffix
  exact he ▸ hpath

open scoped BigOperators

private theorem card_wordsAt_mul_card_ancestorPartners_le (x : Instance) (site : PrefixSite x)
    (target : Fin x.states) {n k : ℕ} (hlen : site.word.length + k = n) :
    (x.wordsAt site.word.length site.state).card *
        ((x.wordsAt n target).filter (fun word =>
          (⟨List.ofFn word, target⟩ : PrefixSite x).ancestor k = some site)).card ≤
      (x.wordsAt n target).card := by
  subst n
  let suffix (w : Fin (site.word.length + k) → Bool) : Fin k → Bool :=
    fun i => w (Fin.natAdd site.word.length i)
  have split {w : Fin (site.word.length + k) → Bool}
      (h : (⟨List.ofFn w, target⟩ : PrefixSite x).ancestor k = some site) :
      site.word ++ List.ofFn (suffix w) = List.ofFn w ∧
        x.automaton.MTr site.state (List.ofFn (suffix w)) target := by
    obtain ⟨tail, _, he, hpath⟩ := PrefixSite.ancestor_sound h
    rw [← Fin.append_castAdd_natAdd (f := w), List.ofFn_fin_append] at he
    obtain ⟨-, rfl⟩ := List.append_inj he (by simp)
    exact ⟨he.trans (by rw [← List.ofFn_fin_append, Fin.append_castAdd_natAdd]), hpath⟩
  rw [← Finset.card_image_of_injOn (f := suffix) fun u hu v hv he => List.ofFn_injective <| by
    rw [← (split (Finset.mem_filter.mp hu).2).1, ← (split (Finset.mem_filter.mp hv).2).1, he]]
  refine x.card_wordsAt_mul_card_le _ _ _ fun z hz => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  exact (split (Finset.mem_filter.mp hw).2).2

/-- An ancestor has word length smaller by the number of steps walked. -/
theorem PrefixSite.ancestor_length {x : Instance} {site ancestor : PrefixSite x} {steps : ℕ}
    (h : site.ancestor steps = some ancestor) :
    ancestor.word.length + steps = site.word.length := by
  obtain ⟨suffix, hlen, he, _⟩ := PrefixSite.ancestor_sound h
  simpa only [List.length_append, hlen] using congrArg List.length he

/-- A reachable site has a reachable ancestor at every depth along its canonical path. -/
theorem PrefixSite.exists_ancestor_of_le {x : Instance} {site : PrefixSite x}
    (hreach : x.reachable site.word site.state = true) {steps : ℕ}
    (hle : steps ≤ site.word.length) :
    ∃ ancestor, site.ancestor steps = some ancestor ∧
      x.reachable ancestor.word ancestor.state = true := by
  induction steps generalizing site with
  | zero => exact ⟨site, rfl, hreach⟩
  | succ k ih =>
    obtain ⟨w, q⟩ := site
    obtain rfl | ⟨w, b, rfl⟩ := w.eq_nil_or_concat'
    · simp at hle
    · rw [Instance.reachable_append, Option.isSome_iff_exists] at hreach
      obtain ⟨p, hp⟩ := hreach
      simpa only [ancestor, parent_append, hp, Option.map_some, Option.bind_some] using
        ih (site := ⟨w, p⟩) (predecessor_sound hp).1 (by simpa using hle)

/-- A reachable word's canonical path ends at the initial state when traversed backward. -/
theorem PrefixSite.ancestor_root {x : Instance} {site : PrefixSite x}
    (h : x.reachable site.word site.state = true) :
    site.ancestor site.word.length = some ⟨[], x.start⟩ := by
  obtain ⟨⟨w, q⟩, ha, hr⟩ := exists_ancestor_of_le h le_rfl
  obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by simpa using ancestor_length ha)
  obtain rfl : x.start = q := of_decide_eq_true hr
  exact ha

/-- The shared canonical prefix site at the greatest depth, if the paths meet. -/
def PrefixSite.lastShared {x : Instance} (left right : PrefixSite x) : Option (PrefixSite x) :=
  ((List.range (left.word.length + 1)).find? fun k =>
    (left.ancestor k).isSome && decide (left.ancestor k = right.ancestor k)).bind left.ancestor

/-- Both backward paths reach the returned site, and no earlier backward step shares a site. -/
theorem PrefixSite.lastShared_spec {x : Instance} {left right site : PrefixSite x}
    (h : left.lastShared right = some site) :
    ∃ k < left.word.length + 1, left.ancestor k = some site ∧ right.ancestor k = some site ∧
      ∀ j < k, ¬∃ common, left.ancestor j = some common ∧ right.ancestor j = some common := by
  rw [PrefixSite.lastShared, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, ha⟩ := h
  obtain ⟨hgood, hklen, hfirst⟩ := List.find?_range_eq_some.mp hk
  rw [Bool.and_eq_true, decide_eq_true_eq] at hgood
  refine ⟨k, List.mem_range.mp hklen, ha, hgood.2.symm.trans ha, fun j hj ⟨_, hl, hr⟩ => ?_⟩
  simpa [hl, hr] using hfirst j hj

/-- Reachable equal-length words share at least the initial site. -/
theorem PrefixSite.lastShared_isSome {x : Instance} (left right : PrefixSite x)
    (hlen : left.word.length = right.word.length)
    (hl : x.reachable left.word left.state = true)
    (hr : x.reachable right.word right.state = true) :
    (left.lastShared right).isSome = true := by
  have hroot : right.ancestor left.word.length = some ⟨[], x.start⟩ := hlen ▸ ancestor_root hr
  rw [lastShared]
  cases hs : (List.range (left.word.length + 1)).find? fun k =>
      (left.ancestor k).isSome && decide (left.ancestor k = right.ancestor k) with
  | none => simpa [ancestor_root hl, hroot] using List.find?_range_eq_none.mp hs left.word.length
  | some k => exact (Bool.and_eq_true_iff.mp (List.find?_range_eq_some.mp hs).1).1

/-- Sum the state-language cardinalities at the last shared sites against a fixed word.
The bound counts at most one copy of the destination language per possible ancestor depth,
as in the start-of-run estimate in the proof of Meel–de Colnet's revised Lemma 5.6. -/
theorem Instance.sum_lastShared_wordCounts_le (x : Instance) {n : ℕ} (word : Fin n → Bool)
    (target : Fin x.states) :
    (∑ other ∈ x.wordsAt n target,
      (((⟨List.ofFn word, target⟩ : PrefixSite x).lastShared ⟨List.ofFn other, target⟩).map
        (fun site => (x.wordsAt site.word.length site.state).card)).getD 0) ≤
      (n + 1) * (x.wordsAt n target).card := by
  let root : PrefixSite x := ⟨List.ofFn word, target⟩
  let leaf (v : Fin n → Bool) : PrefixSite x := ⟨List.ofFn v, target⟩
  let weight (site : PrefixSite x) := (x.wordsAt site.word.length site.state).card
  let cost (k : ℕ) (v : Fin n → Bool) :=
    match root.ancestor k with
    | none => 0
    | some site => if (leaf v).ancestor k = some site then weight site else 0
  have hcover (v : Fin n → Bool) :
      ((root.lastShared (leaf v)).map weight).getD 0 ≤ ∑ k ∈ Finset.range (n + 1), cost k v := by
    cases h : root.lastShared (leaf v) with
    | none => exact Nat.zero_le _
    | some site =>
      obtain ⟨k, hk, ha, hother, _⟩ := PrefixSite.lastShared_spec h
      calc
        weight site = cost k v := by simp [cost, ha, hother]
        _ ≤ _ := Finset.single_le_sum (f := (cost · v)) (fun _ _ => Nat.zero_le _)
          (by simpa [root] using hk)
  have hsum (k : ℕ) : (∑ other ∈ x.wordsAt n target, cost k other) ≤
      (x.wordsAt n target).card := by
    cases h : root.ancestor k with
    | none => simp [cost, h]
    | some site =>
      simp only [cost, h]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
      exact card_wordsAt_mul_card_ancestorPartners_le x site target
        (by simpa [root] using PrefixSite.ancestor_length h)
  change (∑ other ∈ x.wordsAt n target, ((root.lastShared (leaf other)).map weight).getD 0) ≤ _
  calc
    _ ≤ ∑ other ∈ x.wordsAt n target, ∑ k ∈ Finset.range (n + 1), cost k other :=
      Finset.sum_le_sum fun other _ => hcover other
    _ = ∑ k ∈ Finset.range (n + 1), ∑ other ∈ x.wordsAt n target, cost k other :=
      Finset.sum_comm
    _ ≤ ∑ _ ∈ Finset.range (n + 1), (x.wordsAt n target).card :=
      Finset.sum_le_sum fun k _ => hsum k
    _ = _ := by simp

/-- Relative to equal-length endpoints, their ancestors meet exactly from the first shared
step onward. -/
theorem PrefixSite.ancestors_eq_iff_le {x : Instance} {u v common site site' : PrefixSite x}
    {k j : ℕ} (h : u.lastShared v = some common)
    (hu : u.ancestor j = some site) (hv : v.ancestor j = some site')
    (hk : k + common.word.length = u.word.length) :
    site = site' ↔ k ≤ j := by
  obtain ⟨steps, _, hs, hs', hmin⟩ := PrefixSite.lastShared_spec h
  have he := PrefixSite.ancestor_length hs
  obtain rfl : steps = k := by omega
  refine ⟨fun hm => not_lt.mp fun ht => hmin j ht ⟨site, hu, hm ▸ hv⟩, fun hle => ?_⟩
  have hh := PrefixSite.ancestor_add_eq_of_eq (hs.trans hs'.symm) (j - steps)
  rwa [Nat.add_sub_of_le hle, hu, hv, Option.some.injEq] at hh

end Cslib.Complexity.SharpNFA
