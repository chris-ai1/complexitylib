/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn

/-!
# Counting distinct words accepted by a binary automaton

The input has a table of labelled transitions, one initial state, one accepting state, and a
specified word length. The Boolean state vectors used by the sampler implement the upstream
automaton's multistep transition relation.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA

open Automata

/-- A binary automaton with indexed states and a specified word length. -/
structure Instance where
  /-- Number of states. -/
  states : ℕ
  /-- The length of words to count. -/
  length : ℕ
  /-- The initial state. -/
  start : Fin states
  /-- The accepting state. -/
  accept : Fin states
  /-- Transition table, indexed by source state, letter, and destination state. -/
  transition : Fin states → Bool → Fin states → Bool

/-- Interpret the input table in the upstream automaton semantics. -/
def Instance.automaton (x : Instance) : NA.FinAcc (Fin x.states) Bool where
  Tr i b j := x.transition i b j = true
  start := {x.start}
  accept := {x.accept}

/-- The first witnessing predecessor for a destination and letter, in state order. -/
def Instance.predecessor (x : Instance) (row : Fin x.states → Bool) (b : Bool)
    (j : Fin x.states) : Option (Fin x.states) :=
  (List.finRange x.states).find? fun i => row i && x.transition i b j

/-- The state membership vector after reading a prefix. -/
def Instance.reachable (x : Instance) (w : List Bool) : Fin x.states → Bool :=
  w.foldl (fun row b j => (x.predecessor row b j).isSome) (fun j => decide (x.start = j))

theorem Instance.reachable_append (x : Instance) (w : List Bool) (b : Bool)
    (j : Fin x.states) :
    x.reachable (w ++ [b]) j = (x.predecessor (x.reachable w) b j).isSome := by
  simp [reachable, List.foldl_append]

/-- Cached membership agrees with the multistep transition relation. -/
theorem Instance.reachable_iff (x : Instance) (w : List Bool) (j : Fin x.states) :
    x.reachable w j = true ↔ x.automaton.MTr x.start w j := by
  induction w using List.reverseRecOn generalizing j with
  | nil => simp [reachable, LTS.MTr.nil_iff]
  | append_singleton w b ih =>
    rw [reachable_append, LTS.MTr.append_iff]
    simp [predecessor, List.isSome_find?, ih, LTS.MTr.singleton_iff, automaton]

/-- States reachable by at least one word of a specified length. -/
def Instance.reachableAtLength (x : Instance) : ℕ → Fin x.states → Bool
  | 0 => fun j => decide (x.start = j)
  | n + 1 => fun j =>
    (x.predecessor (x.reachableAtLength n) false j).isSome ||
      (x.predecessor (x.reachableAtLength n) true j).isSome

/-- The length-only reachability test detects a word accepted at the requested state. -/
theorem Instance.reachableAtLength_iff (x : Instance) (n : ℕ) (j : Fin x.states) :
    x.reachableAtLength n j = true ↔
      ∃ w : List Bool, w.length = n ∧ x.automaton.MTr x.start w j := by
  induction n generalizing j with
  | zero => simp [reachableAtLength, LTS.MTr.nil_iff]
  | succ n ih =>
    have extend (b : Bool) :
        (x.predecessor (x.reachableAtLength n) b j).isSome = true ↔
          ∃ w : List Bool, w.length = n ∧ x.automaton.MTr x.start (w ++ [b]) j := by
      simp only [predecessor, List.isSome_find?, List.any_eq_true, List.mem_finRange,
        Bool.and_eq_true, true_and, ih, LTS.MTr.append_iff, LTS.MTr.singleton_iff]
      constructor
      · rintro ⟨i, ⟨w, hn, hw⟩, htr⟩
        exact ⟨w, hn, i, hw, htr⟩
      · rintro ⟨w, hn, i, hw, htr⟩
        exact ⟨i, ⟨w, hn, hw⟩, htr⟩
    rw [reachableAtLength, Bool.or_eq_true, extend false, extend true]
    constructor
    · rintro (⟨w, hn, hw⟩ | ⟨w, hn, hw⟩)
      · exact ⟨w ++ [false], by simp [hn], hw⟩
      · exact ⟨w ++ [true], by simp [hn], hw⟩
    · rintro ⟨w, hn, hw⟩
      induction w using List.reverseRecOn with
      | nil => simp at hn
      | append_singleton w b _ =>
        have hlen : w.length = n := by simpa using hn
        cases b
        · exact Or.inl ⟨w, hlen, hw⟩
        · exact Or.inr ⟨w, hlen, hw⟩

/-- The distinct words of length `depth` that reach a state from the initial state. -/
def Instance.wordsAt (x : Instance) (depth : ℕ) (j : Fin x.states) :
    Finset (Fin depth → Bool) :=
  Finset.univ.filter fun w => x.reachable (List.ofFn w) j

theorem Instance.mem_wordsAt_iff (x : Instance) {depth : ℕ} {j : Fin x.states}
    {w : Fin depth → Bool} :
    w ∈ x.wordsAt depth j ↔ x.automaton.MTr x.start (List.ofFn w) j := by
  simp only [wordsAt, Finset.mem_filter, Finset.mem_univ, true_and, x.reachable_iff]

/-- Every prefix reaching `via` can be followed by every suffix from `via` to `target`.
The concatenations are distinct because the split length is fixed. This is the counting
argument used to bound the number of partners that diverge at one layer. -/
theorem Instance.card_wordsAt_mul_card_le (x : Instance) {depth remaining : ℕ}
    (via target : Fin x.states) (suffixes : Finset (Fin remaining → Bool))
    (hpath : ∀ z ∈ suffixes, x.automaton.MTr via (List.ofFn z) target) :
    (x.wordsAt depth via).card * suffixes.card ≤ (x.wordsAt (depth + remaining) target).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => Fin.append p.1 p.2) ?_ ?_
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    change Fin.append p.1 p.2 ∈ x.wordsAt (depth + remaining) target
    rw [x.mem_wordsAt_iff, List.ofFn_fin_append, LTS.MTr.append_iff]
    exact ⟨via, x.mem_wordsAt_iff.mp hp₁, hpath _ hp₂⟩
  · intro p _ q _ h
    apply Prod.ext
    · funext i
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd remaining i)
    · funext i
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd depth i)

/-- Appending a fixed enabled letter injects the source's words into the destination's
words. -/
theorem Instance.card_wordsAt_le_of_transition (x : Instance) (depth : ℕ)
    (source dest : Fin x.states) (b : Bool) (h : x.transition source b dest = true) :
    (x.wordsAt depth source).card ≤ (x.wordsAt (depth + 1) dest).card := by
  let z : Fin 1 → Bool := fun _ => b
  have hz : List.ofFn z = [b] := by simp [z, List.ofFn_succ]
  simpa only [Finset.card_singleton, Nat.mul_one] using
    x.card_wordsAt_mul_card_le source dest {z} (fun w hw => by
      obtain rfl := Finset.mem_singleton.mp hw
      rw [hz, LTS.MTr.singleton_iff]
      exact h)

/-- Count accepted words of the given length, counting each word once. -/
def acceptedWordCount (x : Instance) : ℕ :=
  (x.wordsAt x.length x.accept).card

/-- Length-only reachability detects exactly the nonempty state languages. -/
theorem Instance.card_wordsAt_pos_iff (x : Instance) (depth : ℕ) (q : Fin x.states) :
    0 < (x.wordsAt depth q).card ↔ x.reachableAtLength depth q = true := by
  rw [Finset.card_pos, x.reachableAtLength_iff]
  constructor
  · rintro ⟨word, hword⟩
    exact ⟨List.ofFn word, List.length_ofFn, x.mem_wordsAt_iff.mp hword⟩
  · rintro ⟨word, hlen, hword⟩
    let letters := fun i : Fin depth => word.get (Fin.cast hlen.symm i)
    have hletters : List.ofFn letters = word := by
      let reindex (n : ℕ) (h : word.length = n) : Fin n → Bool :=
        fun i => word.get (Fin.cast h.symm i)
      have hh (n : ℕ) (h : word.length = n) : List.ofFn (reindex n h) = word := by
        subst n
        exact List.ofFn_get word
      exact hh depth hlen
    exact ⟨letters, x.mem_wordsAt_iff.mpr (hletters.symm ▸ hword)⟩

/-- The sampler's length-only reachability test detects exactly the nonzero accepted counts. -/
theorem acceptedWordCount_pos_iff (x : Instance) :
    0 < acceptedWordCount x ↔ x.reachableAtLength x.length x.accept = true :=
  x.card_wordsAt_pos_iff x.length x.accept

end Cslib.Complexity.SharpNFA
