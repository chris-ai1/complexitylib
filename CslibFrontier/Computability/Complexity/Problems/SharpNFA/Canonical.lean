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
  simp only [parent, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    List.dropLast_append_of_ne_nil (List.cons_ne_nil b []), List.dropLast_singleton,
    List.append_nil]
  change (x.predecessor (x.reachable w) b q).bind (fun p => some (⟨w, p⟩ : PrefixSite x)) = _
  cases x.predecessor (x.reachable w) b q <;> rfl

/-- Every selected parent is connected to its child by one transition of that word. -/
theorem PrefixSite.parent_sound {x : Instance} {child previous : PrefixSite x}
    (h : child.parent = some previous) :
    ∃ b, previous.word ++ [b] = child.word ∧
      x.reachable previous.word previous.state = true ∧
      x.automaton.MTr previous.state [b] child.state := by
  rcases child with ⟨word, q⟩
  induction word using List.reverseRecOn with
  | nil => simp [parent] at h
  | append_singleton w b _ =>
      rw [parent_append, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, rfl⟩ := h
      have hw := List.find?_some hp
      rw [Bool.and_eq_true] at hw
      refine ⟨b, rfl, hw.1, ?_⟩
      rw [LTS.MTr.singleton_iff]
      exact hw.2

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
      simp only [ancestor, Option.some.injEq] at h
      subst site
      exact ⟨[], rfl, List.append_nil _, by simp [LTS.MTr.nil_iff]⟩
  | succ k ih =>
      rw [ancestor, Option.bind_eq_some_iff] at h
      obtain ⟨middle, hparent, hancestor⟩ := h
      obtain ⟨b, hb, _, hstep⟩ := parent_sound hparent
      obtain ⟨suffix, hlen, hsuffix, hpath⟩ := ih hancestor
      refine ⟨suffix ++ [b], by simp [hlen], ?_, ?_⟩
      · rw [← List.append_assoc, hsuffix, hb]
      · rw [LTS.MTr.append_iff]
        exact ⟨middle.state, hpath, hstep⟩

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

end Cslib.Complexity.SharpNFA
