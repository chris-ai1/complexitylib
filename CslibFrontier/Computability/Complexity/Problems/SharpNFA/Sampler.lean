/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Basic
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Rate
public import CslibFrontier.Languages.Probabilistic.Rational
public import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Expect
import CslibFrontier.Languages.Probabilistic.ExpectReal
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Concentration
import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.ReduceOption
import Mathlib.Data.Nat.Log

/-!
# A capped word-counting sampler for binary automata

A layer retains sample lists, cached membership rows and thinning rates for each state.
The witness rows for the two extensions of each sampled prefix are computed once when preparing
the next layer. A word extension is assigned to
its first eligible predecessor before the normalization draw, so its two distinct extensions do
not share that draw. This changes Algorithms 2 and 4 of [MeelDeColnet2025, pp. 9–10].
The program supplies an executable probability model for the sampler.
Approximation and machine-time bounds are tracked in cslib-frontier #9669.
-/

public section

namespace Cslib.Complexity.SharpNFA

/-- Per-run sample and median parameters. -/
structure SamplerParameters where
  /-- Number of replicas per batch. -/
  batchSize : ℕ
  /-- Number of batches. -/
  batches : ℕ
  /-- Cumulative sample limit. The clipped core applies this separately to each replica. -/
  sampleCap : ℕ

-- The word connects the cached row to the automaton semantics.
private structure PrefixSample (x : Instance) where
  word : List Bool
  row : Vector Bool x.states
  valid : ∀ j, row[j.val] = x.reachable word j

private def PrefixSample.initial (x : Instance) : PrefixSample x :=
  ⟨[], Vector.ofFn (fun j => decide (x.start = j)), fun _ => Vector.getElem_ofFn _⟩

private structure Extension (x : Instance) where
  sample : PrefixSample x
  witnesses : Vector (Option (Fin x.states)) x.states

-- Materialize both the witness row and the next membership row before traversing destinations.
private def PrefixSample.extend {x : Instance} (parent : PrefixSample x) (b : Bool) :
    Extension x :=
  let witnesses := Vector.ofFn (fun j => x.predecessor (fun i => parent.row[i.val]) b j)
  let row := witnesses.map Option.isSome
  ⟨⟨parent.word ++ [b], row, fun j => by
      rw [Vector.getElem_map, Vector.getElem_ofFn, Instance.reachable_append]
      congr 2
      exact funext parent.valid⟩, witnesses⟩

private theorem PrefixSample.extend_witness {x : Instance} (parent : PrefixSample x)
    (b : Bool) (j : Fin x.states) :
    (parent.extend b).witnesses[j.val] = x.predecessor (x.reachable parent.word) b j := by
  simp only [PrefixSample.extend, Vector.getElem_ofFn]
  exact congrArg (fun row => x.predecessor row b j) (funext parent.valid)

private structure StateSamples (α : Type) where
  rate : Rate
  replicas : Array (List α)

private def emptySamples {α : Type} : StateSamples α := ⟨Rate.one, #[]⟩

private def median {α : Type} [LinearOrder α] (fallback : α) (values : List α) : α :=
  (values.mergeSort (fun a b => decide (a ≤ b)))[values.length / 2]?.getD fallback

private theorem manyBad_of_median_outside {α β : Type} [LinearOrder α] [LinearOrder β]
    (fallback : α) (lo hi : β) (score : α → β) (hscore : Monotone score)
    (n : ℕ) (values : List α) (hlen : values.length = 2 * n + 1)
    (hout : score (median fallback values) ∉ Set.Icc lo hi) :
    n + 1 ≤ values.countP (fun a => decide (score a < lo ∨ hi < score a)) := by
  let sorted := values.mergeSort (fun a b => decide (a ≤ b))
  let bad (a : α) : Bool := decide (score a < lo ∨ hi < score a)
  have hslen : sorted.length = 2 * n + 1 := (List.length_mergeSort values).trans hlen
  have hrank : n < sorted.length := by omega
  have hmedian : median fallback values = sorted[n] := by
    unfold median
    change sorted[values.length / 2]?.getD fallback = _
    rw [show values.length / 2 = n by omega, List.getElem?_eq_getElem hrank]
    rfl
  have hsorted : sorted.Pairwise (· ≤ ·) := by
    simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
      (le := fun (a b : α) => decide (a ≤ b))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab)
        (of_decide_eq_true hbc)))
      (fun a b => by simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total a b) values
  have hcount {subset : List α} (hsub : subset.Sublist sorted) (hsize : subset.length = n + 1)
      (hbad : ∀ a ∈ subset, bad a) : n + 1 ≤ values.countP bad := by
    rw [← (List.mergeSort_perm values _).countP_eq bad, ← hsize,
      ← List.countP_eq_length.mpr hbad]
    exact hsub.countP_le
  rw [hmedian, Set.mem_Icc, not_and_or, not_le, not_le] at hout
  rcases hout with hlo | hhi
  · have hsize : (sorted.take (n + 1)).length = n + 1 := by
      rw [List.length_take, min_eq_left (by omega)]
    refine hcount (List.take_prefix _ _).sublist hsize ?_
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hind : i ≤ n := by omega
    rw [List.getElem_take]
    have hle : sorted[i] ≤ sorted[n] :=
      if h : i = n then by subst i; exact le_rfl
      else hsorted.rel_getElem_of_lt (by omega) hrank (lt_of_le_of_ne hind h)
    exact decide_eq_true (Or.inl ((hscore hle).trans_lt hlo))
  · have hsize : (sorted.drop n).length = n + 1 := by rw [List.length_drop]; omega
    refine hcount (List.drop_sublist _ _) hsize ?_
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.getElem_drop]
    have hle : sorted[n] ≤ sorted[n + i] :=
      if h : i = 0 then by subst i; simp
      else hsorted.rel_getElem_of_lt hrank (by omega) (by omega)
    exact decide_eq_true (Or.inr (hhi.trans_le (hscore hle)))

private def prepareLayer {x : Instance} (prev : Array (StateSamples (PrefixSample x))) :
    Array (StateSamples (Extension x)) :=
  prev.map fun source =>
    ⟨source.rate, source.replicas.map (·.flatMap fun parent =>
      [parent.extend false, parent.extend true])⟩

private def candidates (x : Instance) (j : Fin x.states)
    (prev : Array (StateSamples (Extension x))) (r : ℕ) :
    List (PrefixSample x × ℚ) :=
  (List.finRange x.states).flatMap fun i =>
    let source := prev[i.val]?.getD emptySamples
    (source.replicas[r]?.getD []).filterMap fun extension =>
      if extension.witnesses[j.val] == some i then
        some (extension.sample, source.rate.value)
      else none

-- Unpack one cache lookup into the underlying parent sample and its last letter.
private theorem mem_candidates {x : Instance} (j : Fin x.states)
    (prev : Array (StateSamples (PrefixSample x))) (r : ℕ) {entry : PrefixSample x × ℚ} :
    entry ∈ candidates x j (prepareLayer prev) r ↔
      ∃ (i : Fin x.states) (parent : PrefixSample x)
        (_ : parent ∈ (((prev[i.val]?.getD emptySamples).replicas)[r]?.getD [])) (b : Bool),
        x.predecessor (x.reachable parent.word) b j = some i ∧
        entry = ((parent.extend b).sample, (prev[i.val]?.getD emptySamples).rate.value) := by
  have hprepared (i : Fin x.states) :
      ((prepareLayer prev)[i.val]?.getD emptySamples).rate =
        (prev[i.val]?.getD emptySamples).rate ∧
      (((prepareLayer prev)[i.val]?.getD emptySamples).replicas)[r]?.getD [] =
        (((prev[i.val]?.getD emptySamples).replicas)[r]?.getD []).flatMap fun parent =>
          [parent.extend false, parent.extend true] := by
    simp only [prepareLayer, Array.getElem?_map]
    cases hp : prev[i.val]? with
    | none => exact ⟨rfl, rfl⟩
    | some row =>
      simp only [Option.map_some, Option.getD_some, Array.getElem?_map]
      cases row.replicas[r]? <;> exact ⟨True.intro, rfl⟩
  have hentry (i : Fin x.states) (parent : PrefixSample x) (b : Bool) :
      (if (parent.extend b).witnesses[j.val] == some i then
        some ((parent.extend b).sample, ((prepareLayer prev)[i.val]?.getD emptySamples).rate.value)
      else none) = some entry ↔
        x.predecessor (x.reachable parent.word) b j = some i ∧
        entry = ((parent.extend b).sample, (prev[i.val]?.getD emptySamples).rate.value) := by
    rw [PrefixSample.extend_witness, (hprepared i).1]
    by_cases h : x.predecessor (x.reachable parent.word) b j = some i
    · simp [h, eq_comm]
    · simp [h]
  simp only [candidates, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨i, extension, hext, hvalue⟩
    rw [(hprepared i).2, List.mem_flatMap] at hext
    obtain ⟨parent, hparent, hletter⟩ := hext
    rcases List.mem_cons.mp hletter with h | h
    · subst extension
      exact ⟨i, parent, hparent, false, (hentry i parent false).mp hvalue⟩
    · have he := List.mem_singleton.mp h
      subst extension
      exact ⟨i, parent, hparent, true, (hentry i parent true).mp hvalue⟩
  · rintro ⟨i, parent, hparent, b, h⟩
    refine ⟨i, parent.extend b, ?_, (hentry i parent b).mpr h⟩
    rw [(hprepared i).2, List.mem_flatMap]
    refine ⟨parent, hparent, ?_⟩
    cases b <;> simp

private theorem filterMapM_eq_reduceOption {α β : Type} (f : α → ProbComp (Option β))
    (xs : List α) : xs.filterMapM f = List.reduceOption <$> xs.mapM f := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filterMapM_cons, List.mapM_cons, ih, ← bind_pure_comp, bind_assoc, pure_bind]
    congr 1 with outcome
    cases outcome <;> simp [List.reduceOption_cons_of_some, List.reduceOption_cons_of_none]

private def retainCandidate {α : Type} (rho : ℚ) (entry : α × ℚ) : ProbComp (Option α) := do
  let keep ← ProbComp.bernoulliRat (rho / entry.2)
  pure (if keep then some entry.1 else none)

/-- Retain each eligible extension with a fresh rational coin of rate `rho / prior`
clamped to the unit interval. -/
def normalize {α : Type} (rho : ℚ) (extensions : List (α × ℚ)) :
    ProbComp (List α) :=
  extensions.filterMapM (retainCandidate rho)

/-- The normalized extensions have the law of independent retention decisions indexed by the
positions in the candidate list. Discarding an entry leaves the order of the others intact. -/
theorem eval_normalize_product {α : Type} (rho : ℚ) (entries : List (α × ℚ)) :
    ProbComp.eval (normalize rho entries) =
      (Probability.PMF.piFin
        fun i : Fin entries.length => ProbComp.eval
          (ProbComp.bernoulliRat (rho / entries[i.val].2))).map
        (fun flags => (List.ofFn fun i : Fin entries.length =>
          if flags i then some entries[i.val].1 else none).reduceOption) := by
  rw [normalize, filterMapM_eq_reduceOption, ProbComp.eval_map,
    ProbComp.eval_mapM_entries entries (retainCandidate rho) (pure none), PMF.map_comp]
  simp only [retainCandidate, bind_pure_comp, ProbComp.eval_map, Probability.PMF.piFin_map,
    PMF.map_comp, Function.comp_def]

/-- Observing membership of a candidate with a unique position observes exactly its retention
coin. The uniqueness premise prevents multiple copies from being conflated into one event. -/
theorem eval_normalize_membership {α : Type} [DecidableEq α] (rho : ℚ)
    (entries : List (α × ℚ)) (i : Fin entries.length)
    (hunique : ∀ j : Fin entries.length, entries[j.val].1 = entries[i.val].1 → j = i) :
    (ProbComp.eval (normalize rho entries)).map
      (fun xs => decide (entries[i.val].1 ∈ xs)) =
      ProbComp.eval (ProbComp.bernoulliRat (rho / entries[i.val].2)) := by
  rw [eval_normalize_product, PMF.map_comp]
  have hflags (flags : Fin entries.length → Bool) :
      decide (entries[i.val].1 ∈ (List.ofFn fun j : Fin entries.length =>
        if flags j then some entries[j.val].1 else none).reduceOption) = flags i := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, List.reduceOption_mem_iff, List.mem_ofFn]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hg : flags j = true
      · simp only [hg, ite_true, Option.some.injEq] at hj
        rwa [hunique j hj] at hg
      · simp [hg] at hj
    · intro hg
      exact ⟨i, by simp [hg]⟩
  have he : (fun xs : List α => decide (entries[i.val].1 ∈ xs)) ∘
      (fun flags : Fin entries.length → Bool => (List.ofFn fun j : Fin entries.length =>
        if flags j then some entries[j.val].1 else none).reduceOption) =
      fun flags => flags i := funext hflags
  rw [he, Probability.PMF.piFin_map_eval]

-- Distinct keys in a candidate list observe distinct retention draws, with missing keys fixed.
private theorem expectReal_normalize_pair {α κ : Type} [DecidableEq κ] (rho : ℚ)
    (entries : List (α × ℚ)) (key : α → κ)
    (hunique : (entries.map (key ∘ Prod.fst)).Nodup) {w v : κ} (hwv : w ≠ v)
    (f g : Bool → ℝ) :
    (normalize rho entries).expectReal
        (fun xs => f (decide (w ∈ xs.map key)) * g (decide (v ∈ xs.map key))) =
      (normalize rho entries).expectReal (fun xs => f (decide (w ∈ xs.map key))) *
        (normalize rho entries).expectReal (fun xs => g (decide (v ∈ xs.map key))) := by
  classical
  let coins (i : Fin entries.length) := ProbComp.bernoulliRat (rho / entries[i.val].2)
  let retain (flags : Fin entries.length → Bool) :=
    (List.ofFn fun i : Fin entries.length =>
      if flags i then some entries[i.val].1 else none).reduceOption
  let index (word : κ) : Option (Fin entries.length) :=
    if h : ∃ i : Fin entries.length, key entries[i.val].1 = word then
      some (Classical.choose h) else none
  let seen (word : κ) (flags : Fin entries.length → Bool) :=
    (index word).elim false flags
  have hidx (word : κ) (i : Fin entries.length) :
      index word = some i ↔ key entries[i.val].1 = word := by
    unfold index
    split
    · rename_i h
      rw [Option.some.injEq]
      constructor
      · intro he
        subst i
        exact Classical.choose_spec h
      · intro hi
        have hget (j : Fin entries.length) :
            (entries.map (key ∘ Prod.fst))[j.val]'(by simp) =
              key entries[j.val].1 := by simp
        have hval := List.Nodup.getElem_inj_iff hunique |>.mp
          ((hget (Classical.choose h)).trans
            ((Classical.choose_spec h).trans (hi.symm.trans (hget i).symm)))
        exact Fin.ext hval
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      exact fun hi => h ⟨i, hi⟩
  have hseen (word : κ) (flags : Fin entries.length → Bool) :
      decide (word ∈ (retain flags).map key) = seen word flags := by
    have hmem : word ∈ (retain flags).map key ↔
        ∃ i : Fin entries.length, key entries[i.val].1 = word ∧ flags i = true := by
      simp only [List.mem_map, retain, List.reduceOption_mem_iff, List.mem_ofFn]
      constructor
      · rintro ⟨a, ⟨i, hi⟩, rfl⟩
        by_cases hf : flags i = true
        · simp only [hf, ite_true, Option.some.injEq] at hi
          exact ⟨i, congrArg key hi, hf⟩
        · simp [hf] at hi
      · rintro ⟨i, hi, hf⟩
        exact ⟨entries[i.val].1, ⟨i, by simp [hf]⟩, hi⟩
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, hmem]
    cases hi : index word with
    | none => simp [seen, hi, ← hidx]
    | some i => simp [seen, hi, ← hidx]
  have hlaw :
      (normalize rho entries).eval = ProbComp.eval (retain <$> OracleComp.pi coins) := by
    rw [eval_normalize_product, ProbComp.eval_map, ProbComp.eval_pi_eq_piFin]
  let run : ProbComp (Fin entries.length → Bool) := OracleComp.pi coins
  have hcoord (i : Fin entries.length) (g' : Bool → ℝ) :
      run.expectReal (fun flags => g' (flags i)) = (coins i).expectReal g' := by
    rw [← ProbComp.expectReal_map]
    apply ProbComp.expectReal_eval_congr
    rw [ProbComp.eval_map, ProbComp.eval_pi_eq_piFin, Probability.PMF.piFin_map_eval]
  simp only [ProbComp.expectReal_eval_congr hlaw, ProbComp.expectReal_map, hseen]
  change run.expectReal (fun flags => f (seen w flags) * g (seen v flags)) =
    run.expectReal (fun flags => f (seen w flags)) *
    run.expectReal (fun flags => g (seen v flags))
  cases hi : index w with
  | none => simp [seen, hi, ProbComp.expectReal_mul_left, ProbComp.expectReal_const]
  | some i =>
    cases hj : index v with
    | none =>
      have hswap : (fun flags => f (seen w flags) * g (seen v flags)) =
          fun flags => g false * f (seen w flags) := by
        funext flags
        simp [seen, hj, mul_comm]
      rw [hswap, ProbComp.expectReal_mul_left, mul_comm]
      simp [seen, hj, ProbComp.expectReal_const]
    | some j =>
      have hij : i ≠ j := by
        intro he
        subst j
        exact hwv ((hidx w i |>.mp hi).symm.trans (hidx v i |>.mp hj))
      simpa only [seen, hi, hj, Option.elim, hcoord] using
        ProbComp.expectReal_pi_pair_mul coins i j hij f g

/-- Thinning preserves relative order and never introduces a new candidate. -/
theorem normalize_sublist {α : Type} (rho : ℚ) (entries : List (α × ℚ))
    {samples : List α} (hs : samples ∈ (ProbComp.eval (normalize rho entries)).support) :
    samples.Sublist (entries.map Prod.fst) := by
  induction entries generalizing samples with
  | nil =>
    simp only [normalize, List.filterMapM_nil, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hs
    subst samples
    exact .slnil
  | cons entry entries ih =>
    simp only [normalize, List.filterMapM_cons, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hs
    obtain ⟨selected, hselected, hbranch⟩ := hs
    cases selected with
    | none =>
      exact (ih hbranch).cons _
    | some sample =>
      have he : sample = entry.1 := by
        simp only [retainCandidate, bind_pure_comp, ProbComp.eval_map,
          PMF.mem_support_map_iff] at hselected
        obtain ⟨flag, _, hflag⟩ := hselected
        cases flag <;> simp_all
      subst sample
      simp only [bind_pure_comp, ProbComp.eval_map, PMF.mem_support_map_iff] at hbranch
      obtain ⟨tail, htail, rfl⟩ := hbranch
      exact (ih htail).cons_cons _

open scoped ENNReal in
-- A survivor contributes its score with the probability of its retention coin.
private theorem expect_normalize_sum {α : Type} (rho : ℚ) (entries : List (α × ℚ))
    (score : α → ℝ≥0∞) :
    ProbComp.expect (normalize rho entries) (fun samples => (samples.map score).sum) =
      (entries.map fun entry =>
        ProbComp.eval (ProbComp.bernoulliRat (rho / entry.2)) true * score entry.1).sum := by
  induction entries with
  | nil => simp [normalize]
  | cons entry entries ih =>
    let coin := ProbComp.bernoulliRat (rho / entry.2)
    have hsplit : normalize rho (entry :: entries) = (do
        let retain ← coin
        let tail ← normalize rho entries
        pure (if retain then entry.1 :: tail else tail)) := by
      simp only [normalize, List.filterMapM_cons, retainCandidate, bind_assoc, pure_bind, coin]
      refine congrArg _ (funext fun keep => ?_)
      cases keep <;> simp
    rw [hsplit, ProbComp.expect_bind]
    have hsum (keep : Bool) :
        (ProbComp.expect (normalize rho entries) fun samples =>
          ((if keep then entry.1 :: samples else samples).map score).sum) =
        ProbComp.expect (normalize rho entries) (fun samples => (samples.map score).sum) +
          if keep then score entry.1 else 0 := by
      cases keep
      · simp
      · simp only [ite_true, List.map_cons, List.sum_cons, ProbComp.expect_add,
          ProbComp.expect_const, add_comm]
    simp only [ProbComp.expect_bind, ProbComp.expect_pure, hsum, ProbComp.expect_add,
      ProbComp.expect_const, ih, List.map_cons, List.sum_cons]
    rw [add_comm]
    congr 1
    simp [ProbComp.expect, tsum_fintype, coin]

open scoped ENNReal in
-- Dividing the score by the new rate cancels the Bernoulli thinning ratio.
private theorem expect_normalize_weighted_sum {α : Type} (rho : ℚ) (entries : List (α × ℚ))
    (score : α → ℝ≥0∞) (hρ : 0 < rho) (hprior : ∀ entry ∈ entries, rho ≤ entry.2) :
    ProbComp.expect (normalize rho entries)
        (fun samples => (samples.map score).sum / ENNReal.ofReal (rho : ℝ)) =
      (entries.map fun entry => score entry.1 / ENNReal.ofReal (entry.2 : ℝ)).sum := by
  simp only [div_eq_mul_inv]
  simp only [expect_normalize_sum, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro entry he
  have hp := hρ.trans_le (hprior entry he)
  have hlo : 0 ≤ rho / entry.2 := div_nonneg hρ.le hp.le
  have hhi : rho / entry.2 ≤ 1 := (div_le_one hp).mpr (hprior entry he)
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc hlo hhi,
    Rat.cast_div, ENNReal.ofReal_div_of_pos (by exact_mod_cast hp), div_eq_mul_inv]
  calc
    _ = (ENNReal.ofReal (rho : ℝ) * (ENNReal.ofReal (rho : ℝ))⁻¹) *
        (score entry.1 * (ENNReal.ofReal (entry.2 : ℝ))⁻¹) := by ac_rfl
    _ = _ := by
      rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by exact_mod_cast hρ))
        ENNReal.ofReal_ne_top, one_mul]

/-- On two candidates, the probability of retaining both is the product of their individual
coin probabilities. In particular, two extensions of one prefix use separate draws. -/
theorem normalize_two (rho p p' : ℚ) (w w' : List Bool) :
    ProbComp.evalRat (normalize rho [(w, p), (w', p')]) [w, w'] =
      ProbComp.evalRat (ProbComp.bernoulliRat (rho / p)) true *
        ProbComp.evalRat (ProbComp.bernoulliRat (rho / p')) true := by
  have h : normalize rho [(w, p), (w', p')] = (do
      let a ← ProbComp.bernoulliRat (rho / p)
      let b ← ProbComp.bernoulliRat (rho / p')
      pure ((if a then [w] else []) ++ (if b then [w'] else []))) := by
    simp only [normalize, retainCandidate, List.filterMapM, List.filterMapM.loop, bind_assoc,
      pure_bind]
    congr 1
    funext a
    cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      List.nil_append, List.cons_append]
    all_goals
      congr 1
      funext b
      cases b <;> rfl
  rw [h, ProbComp.evalRat_bind, Fintype.sum_bool]
  simp [ProbComp.evalRat_map]

private def blockTotal (params : SamplerParameters) (size : ℕ → ℕ) (b : ℕ) : ℕ :=
  (List.range params.batchSize).foldl (fun acc r => acc + size (b * params.batchSize + r)) 0

private def batchTotals (params : SamplerParameters) (size : ℕ → ℕ) : List ℕ :=
  List.ofFn (fun b : Fin params.batches => blockTotal params size b.val)

/-- Estimate the next rate using the median of the integer totals of the replica batches. -/
def rateOfSamples (params : SamplerParameters) (rho : ℚ) (size : ℕ → ℕ) : ℚ :=
  rateOfCount rho params.batchSize (median 0 (batchTotals params size))

/-- Bounded-size replicas give at most `batchSize * bound + 1` possible next rates for a
fixed predecessor rate, since the only new input to the update is a bounded integer. -/
theorem rateOfSamples_has_bounded_count (params : SamplerParameters) (rho : ℚ)
    {size : ℕ → ℕ} {bound : ℕ} (hsize : ∀ i, size i ≤ bound) :
    ∃ middle : Fin (params.batchSize * bound + 1),
      rateOfSamples params rho size = rateOfCount rho params.batchSize middle := by
  have foldBound (b : ℕ) (xs : List ℕ) (acc : ℕ) :
      xs.foldl (fun a r => a + size (b * params.batchSize + r)) acc ≤
        acc + xs.length * bound := by
    induction xs generalizing acc with
    | nil => simp
    | cons r rs ih =>
      simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
      have hr := hsize (b * params.batchSize + r)
      have hi := ih (acc + size (b * params.batchSize + r))
      omega
  let totals := batchTotals params size
  have htotal : ∀ i ∈ totals, i ≤ params.batchSize * bound := by
    intro i hi
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hi
    simpa only [blockTotal, Nat.zero_add, List.length_range] using
      foldBound b (List.range params.batchSize) 0
  have hmedian : median 0 totals ≤ params.batchSize * bound := by
    unfold median
    cases h : (totals.mergeSort fun a b => decide (a ≤ b))[totals.length / 2]? with
    | none => exact Nat.zero_le _
    | some i =>
      have hm := List.mem_of_getElem? h
      exact htotal _ ((List.mergeSort_perm _ _).mem_iff.mp hm)
  exact ⟨⟨median 0 totals, Nat.lt_succ_of_le hmedian⟩, rfl⟩

-- The block means and proposed rate are fixed before the second round of draws.
private structure StateProposal (x : Instance) where
  prior : Rate
  proposed : Rate
  staged : Array (List (PrefixSample x))

-- Only states in the reachable part of the unrolling participate in the minimum.
private def predecessorRate (x : Instance) (depth : ℕ) (j : Fin x.states)
    (rate : Fin x.states → Rate) : Rate :=
  (List.finRange x.states).foldl (fun bound i =>
    if x.reachableAtLength depth i && (x.transition i false j || x.transition i true j) then
      bound.smaller (rate i) else bound) Rate.one

private theorem predecessorRate_le_of_live_edge (x : Instance) (depth : ℕ)
    (source dest : Fin x.states) (rate : Fin x.states → Rate)
    (hr : x.reachableAtLength depth source = true)
    (htr : (x.transition source false dest || x.transition source true dest) = true) :
    (predecessorRate x depth dest rate).value ≤ (rate source).value := by
  let eligible (i : Fin x.states) :=
    x.reachableAtLength depth i && (x.transition i false dest || x.transition i true dest)
  let step (acc : Rate) (i : Fin x.states) :=
    if eligible i then acc.smaller (rate i) else acc
  have monotoneDown (rows : List (Fin x.states)) (acc : Rate) :
      (rows.foldl step acc).value ≤ acc.value := by
    induction rows generalizing acc with
    | nil => exact le_rfl
    | cons i rows ih =>
      refine (ih (step acc i)).trans ?_
      by_cases h : eligible i = true
      · simpa only [step, ite_eq_left h, Rate.smaller_value] using
          min_le_left acc.value (rate i).value
      · simp only [step, ite_eq_right h, le_refl]
  obtain ⟨before, after, hsplit⟩ :=
    List.append_of_mem (List.mem_finRange source)
  change ((List.finRange x.states).foldl step Rate.one).value ≤ _
  rw [hsplit, List.foldl_append, List.foldl_cons]
  refine (monotoneDown after _).trans ?_
  have h : eligible source = true := Bool.and_eq_true_iff.mpr ⟨hr, htr⟩
  simpa only [step, ite_eq_left h, Rate.smaller_value] using
    min_le_right (before.foldl step Rate.one).value (rate source).value

private theorem prepareLayer_rate {x : Instance} (prev : Array (StateSamples (PrefixSample x)))
    (i : Fin x.states) :
    ((prepareLayer prev)[i.val]?.getD emptySamples).rate =
      (prev[i.val]?.getD emptySamples).rate := by
  simp only [prepareLayer, Array.getElem?_map]
  cases prev[i.val]? <;> rfl

-- The first-stage normalization uses a probability at most one for every actual candidate.
private theorem prior_le_candidate {x : Instance} (depth : ℕ) (j : Fin x.states)
    (prev : Array (StateSamples (PrefixSample x))) (r : ℕ)
    (hdepth : ∀ (i : Fin x.states) (sample : PrefixSample x),
      sample ∈ (((prev[i.val]?.getD emptySamples).replicas)[r]?.getD []) →
        sample.word.length = depth)
    {entry : PrefixSample x × ℚ} (hentry : entry ∈ candidates x j (prepareLayer prev) r) :
    (predecessorRate x depth j (fun i =>
      ((prepareLayer prev)[i.val]?.getD emptySamples).rate)).value ≤ entry.2 := by
  obtain ⟨i, parent, hparent, b, hchoice, rfl⟩ := mem_candidates j prev r |>.mp hentry
  have hmatch := List.find?_some hchoice
  change (x.reachable parent.word i && x.transition i b j) = true at hmatch
  obtain ⟨hreach, htr⟩ := Bool.and_eq_true_iff.mp hmatch
  have hreach' := (x.reachableAtLength_iff depth i).mpr
    ⟨parent.word, hdepth i parent hparent, (x.reachable_iff parent.word i).mp hreach⟩
  have htr' : (x.transition i false j || x.transition i true j) = true := by
    cases b
    · exact by simp [htr]
    · exact by simp [htr]
  exact (predecessorRate_le_of_live_edge x depth i j _ hreach' htr').trans_eq
    (congrArg Rate.value (prepareLayer_rate prev i))

private def proposeRate {x : Instance} (params : SamplerParameters) (rho : Rate)
    (staged : Array (List (PrefixSample x))) : StateProposal x :=
  let middle := median 0 (batchTotals params fun r => (staged[r]?.getD []).length)
  let rate := if h : 0 < params.batchSize then rho.update params.batchSize middle h else rho
  ⟨rho, rate, staged⟩

private def stageReplica {x : Instance} (prev : Array (StateSamples (Extension x)))
    (j : Fin x.states) (rho : Rate) (active : ℕ → Bool) (r : ℕ) :
    ProbComp (List (PrefixSample x)) :=
  if active r then normalize rho.value (candidates x j prev r) else pure []

private def proposeState (x : Instance) (params : SamplerParameters)
    (prev : Array (StateSamples (Extension x))) (depth : ℕ) (j : Fin x.states)
    (active : ℕ → Bool) : ProbComp (StateProposal x) :=
  let rho := predecessorRate x depth j (fun i => (prev[i.val]?.getD emptySamples).rate)
  proposeRate params rho <$>
    (List.range (params.batchSize * params.batches)).toArray.mapM (stageReplica prev j rho active)

-- Conditional on the previous layer, all staged replicas use separate normalization draws.
private theorem eval_proposeState (x : Instance) (params : SamplerParameters)
    (prev : Array (StateSamples (Extension x))) (depth : ℕ) (j : Fin x.states)
    (active : ℕ → Bool) :
    let rho := predecessorRate x depth j (fun i => (prev[i.val]?.getD emptySamples).rate)
    ProbComp.eval (proposeState x params prev depth j active) =
      (Probability.PMF.piFin fun r : Fin (params.batchSize * params.batches) =>
        ProbComp.eval (stageReplica prev j rho active r.val)).map
        (fun replicas => proposeRate params rho (List.ofFn replicas).toArray) := by
  simp only [proposeState, List.mapM_toArray, ProbComp.eval_map, ProbComp.eval_mapM_range,
    PMF.map_comp, Function.comp_def]

private def StateProposal.finish {x : Instance} (proposal : StateProposal x) (rate : Rate) :
    ProbComp (StateSamples (PrefixSample x)) := do
  let samples ← proposal.staged.mapM fun batch =>
    normalize rate.value (batch.map fun sample => (sample, proposal.prior.value))
  pure ⟨rate, samples⟩

-- Only final-thinning draws remain once the proposal and its retained lists are fixed.
private theorem StateProposal.eval_finish {x : Instance} (proposal : StateProposal x)
    (rate : Rate) :
    ProbComp.eval (proposal.finish rate) =
      (Probability.PMF.piFin fun r : Fin proposal.staged.size =>
        ProbComp.eval (normalize rate.value
          (proposal.staged[r.val].map fun sample => (sample, proposal.prior.value)))).map
        (fun replicas => ⟨rate, (List.ofFn replicas).toArray⟩) := by
  let thin (batch : List (PrefixSample x)) :=
    normalize rate.value (batch.map fun sample => (sample, proposal.prior.value))
  simp only [StateProposal.finish, bind_pure_comp, Array.mapM_eq_mapM_toList, ProbComp.eval_map,
    ProbComp.eval_mapM_entries proposal.staged.toList thin (pure []), PMF.map_comp,
    Function.comp_def, Array.length_toList, Array.getElem_toList, thin]

private theorem getD_toArray_ofFn {α : Type} {k : ℕ} (replicas : Fin k → α) (r : Fin k)
    (fallback : α) : (List.ofFn replicas).toArray[r.val]?.getD fallback = replicas r := by
  rw [← Array.getElem?_toList, List.toList_toArray, List.getElem?_ofFn, dite_eq_left r.isLt]
  rfl

private theorem StateProposal.eval_finish_replica {x : Instance} (proposal : StateProposal x)
    (rate : Rate) (r : Fin proposal.staged.size) :
    (ProbComp.eval (proposal.finish rate)).map (fun row => row.replicas[r.val]?.getD []) =
      ProbComp.eval (normalize rate.value
        (proposal.staged[r.val].map fun sample => (sample, proposal.prior.value))) := by
  rw [StateProposal.eval_finish, PMF.map_comp]
  simpa only [Function.comp_def, getD_toArray_ofFn] using
    Probability.PMF.piFin_map_eval (fun i => ProbComp.eval (normalize rate.value
      (proposal.staged[i.val].map fun sample => (sample, proposal.prior.value)))) r

private theorem eval_proposeState_replica (x : Instance) (params : SamplerParameters)
    (prev : Array (StateSamples (Extension x))) (depth : ℕ) (j : Fin x.states)
    (active : ℕ → Bool) (r : Fin (params.batchSize * params.batches)) :
    let rho := predecessorRate x depth j (fun i => (prev[i.val]?.getD emptySamples).rate)
    (ProbComp.eval (proposeState x params prev depth j active)).map
      (fun proposal => proposal.staged[r.val]?.getD []) =
      ProbComp.eval (stageReplica prev j rho active r.val) := by
  dsimp only
  rw [eval_proposeState, PMF.map_comp]
  let rho := predecessorRate x depth j (fun q => (prev[q.val]?.getD emptySamples).rate)
  simpa only [Function.comp_def, proposeRate, getD_toArray_ofFn] using
    Probability.PMF.piFin_map_eval (fun i => ProbComp.eval (stageReplica prev j rho active i.val)) r

open scoped ENNReal in
-- With the estimated rate fixed, final thinning preserves the rescaled expected size.
private theorem StateProposal.expect_finish_score {x : Instance} (proposal : StateProposal x)
    (rate : Rate) (r : Fin proposal.staged.size) (score : PrefixSample x → ℝ≥0∞)
    (hle : rate.value ≤ proposal.prior.value) :
    ProbComp.expect (proposal.finish rate)
        (fun row => ((row.replicas[r.val]?.getD []).map score).sum /
          ENNReal.ofReal (rate.value : ℝ)) =
      (proposal.staged[r.val].map score).sum / ENNReal.ofReal (proposal.prior.value : ℝ) := by
  let weight (samples : List (PrefixSample x)) :=
    (samples.map score).sum / ENNReal.ofReal (rate.value : ℝ)
  let entries := proposal.staged[r.val].map fun sample => (sample, proposal.prior.value)
  have he : ProbComp.expect (proposal.finish rate)
      (fun row => weight (row.replicas[r.val]?.getD [])) =
      ProbComp.expect (normalize rate.value entries) weight := by
    rw [← ProbComp.expect_map]
    unfold ProbComp.expect
    rw [ProbComp.eval_map, proposal.eval_finish_replica rate r]
  change ProbComp.expect (proposal.finish rate)
    (fun row => weight (row.replicas[r.val]?.getD [])) = _
  rw [he, expect_normalize_weighted_sum rate.value entries score rate.value_pos]
  · simp only [entries, List.map_map, Function.comp_def, div_eq_mul_inv, List.sum_map_mul_right]
  · intro entry hentry
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hentry
    exact hle

private def sampleState (x : Instance) (params : SamplerParameters)
    (prev : Array (StateSamples (Extension x))) (depth : ℕ) (j : Fin x.states)
    (active : ℕ → Bool := fun _ => true) : ProbComp (StateSamples (PrefixSample x)) := do
  let proposal ← proposeState x params prev depth j active
  proposal.finish proposal.proposed

-- The same projection law is used for the state loop and the layer loop.
private theorem eval_foldlM_project {ι α β : Type} (items : List ι)
    (step : α → ι → ProbComp α) (step' : β → ι → ProbComp β) (project : α → β)
    (hstep : ∀ x i, ProbComp.eval (step' (project x) i) =
      (ProbComp.eval (step x i)).map project) (x : α) :
    ProbComp.eval (items.foldlM step' (project x)) =
      (ProbComp.eval (items.foldlM step x)).map project := by
  induction items generalizing x with
  | nil => simp
  | cons i items ih =>
    simp only [List.foldlM_cons, ProbComp.eval_bind, hstep, PMF.bind_map, PMF.map_bind,
      Function.comp_def, ih]

-- The counter includes every occurrence stored so far, even after its layer has been retired.
private structure CoreSamples (x : Instance) where
  rows : Array (StateSamples (PrefixSample x))
  total : ℕ

private def CoreSamples.trim {x : Instance} (cap : ℕ) (samples : CoreSamples x) :
    Option (CoreSamples x) :=
  if samples.total < cap then some samples else none

private def CoreSamples.append {x : Instance} (samples : CoreSamples x)
    (last : StateSamples (PrefixSample x)) : CoreSamples x :=
  let total := last.replicas.foldl (fun s ws => s + ws.length) samples.total
  ⟨samples.rows.push last, total⟩

private def layerStep (x : Instance) (params : SamplerParameters)
    (prepared : Array (StateSamples (Extension x))) (depth : ℕ) (current : CoreSamples x)
    (j : Fin x.states) : ProbComp (CoreSamples x) :=
  current.append <$> sampleState x params prepared depth j

private theorem layerStep_total_le {x : Instance} {params : SamplerParameters}
    {prepared : Array (StateSamples (Extension x))} {current next : CoreSamples x}
    {depth : ℕ} {j : Fin x.states}
    (h : next ∈ (ProbComp.eval (layerStep x params prepared depth current j)).support) :
    current.total ≤ next.total := by
  rw [layerStep, ProbComp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨result, _, rfl⟩ := h
  change _ ≤ result.replicas.foldl (fun s ws => s + ws.length) current.total
  rw [← Array.foldl_toList]
  generalize result.replicas.toList = replicas
  have monotoneFold (xs : List (List (PrefixSample x))) (acc : ℕ) :
      acc ≤ xs.foldl (fun s ws => s + ws.length) acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons hd tl ih =>
      simpa only [List.foldl_cons] using (Nat.le_add_right acc hd.length).trans (ih _)
  exact monotoneFold replicas current.total

private def cappedStep (x : Instance) (params : SamplerParameters)
    (prepared : Array (StateSamples (Extension x))) (depth : ℕ)
    (current : Option (CoreSamples x)) (j : Fin x.states) : ProbComp (Option (CoreSamples x)) :=
  match current with
  | none => pure none
  | some samples =>
    CoreSamples.trim params.sampleCap <$> layerStep x params prepared depth samples j

private theorem foldlM_cappedStep_none (x : Instance) (params : SamplerParameters)
    (prepared : Array (StateSamples (Extension x))) (depth : ℕ) (states : List (Fin x.states)) :
    states.foldlM (cappedStep x params prepared depth) none = pure none := by
  induction states with
  | nil => rfl
  | cons j states ih => simpa only [List.foldlM_cons, cappedStep, pure_bind] using ih

private theorem eval_cappedStep (x : Instance) (params : SamplerParameters)
    (prepared : Array (StateSamples (Extension x))) (depth : ℕ) (current : CoreSamples x)
    (j : Fin x.states) :
    ProbComp.eval (cappedStep x params prepared depth (current.trim params.sampleCap) j) =
      (ProbComp.eval (layerStep x params prepared depth current j)).map
        (CoreSamples.trim params.sampleCap) := by
  by_cases h : current.total < params.sampleCap
  · simp [cappedStep, CoreSamples.trim, h, ProbComp.eval_map]
  · simp only [cappedStep, CoreSamples.trim, ite_eq_right h, ProbComp.eval_pure]
    rw [← PMF.map_const (ProbComp.eval (layerStep x params prepared depth current j)) none]
    refine Probability.PMF.map_congr_on_support _ _ _ (fun next hn => ?_)
    exact (ite_eq_right (not_lt_of_ge ((Nat.le_of_not_gt h).trans (layerStep_total_le hn)))).symm

private def sampleLayer (x : Instance) (params : SamplerParameters)
    (current : Option (CoreSamples x)) (depth : ℕ) : ProbComp (Option (CoreSamples x)) :=
  match current with
  | none => pure none
  | some samples =>
    (List.finRange x.states).foldlM (cappedStep x params (prepareLayer samples.rows) depth)
      (some ⟨#[], samples.total⟩)

private def uncappedLayer (x : Instance) (params : SamplerParameters)
    (samples : CoreSamples x) (depth : ℕ) : ProbComp (CoreSamples x) :=
  (List.finRange x.states).foldlM (layerStep x params (prepareLayer samples.rows) depth)
    ⟨#[], samples.total⟩

private theorem eval_sampleLayer (x : Instance) (params : SamplerParameters)
    (current : CoreSamples x) (depth : ℕ) :
    ProbComp.eval (sampleLayer x params (current.trim params.sampleCap) depth) =
      (ProbComp.eval (uncappedLayer x params current depth)).map
        (CoreSamples.trim params.sampleCap) := by
  have h := eval_foldlM_project (List.finRange x.states)
    (layerStep x params (prepareLayer current.rows) depth)
    (cappedStep x params (prepareLayer current.rows) depth)
    (CoreSamples.trim params.sampleCap) (eval_cappedStep x params _ depth) ⟨#[], current.total⟩
  by_cases ht : current.total < params.sampleCap
  · simpa only [sampleLayer, uncappedLayer, CoreSamples.trim, ite_eq_left ht] using h
  · simpa only [sampleLayer, uncappedLayer, CoreSamples.trim, ite_eq_right ht,
      foldlM_cappedStep_none] using h

private def initialSamples (x : Instance) (count : ℕ) : CoreSamples x :=
  ⟨(List.finRange x.states).toArray.map fun i =>
    ⟨Rate.one, Array.replicate count (if i = x.start then [PrefixSample.initial x] else [])⟩, count⟩

private def finalEstimate (x : Instance) (samples : CoreSamples x) : ℚ :=
  (samples.rows[x.accept.val]?.getD emptySamples).rate.value⁻¹

/-- The estimate and cumulative number of stored occurrences from an uninterrupted core run. -/
structure UncappedResult where
  /-- The reciprocal rate of the accepting state. -/
  estimate : ℚ
  /-- The cumulative number of stored sample occurrences, including the initial replicas. -/
  total : ℕ

/-- Run the sampler through its last layer without interruption. This is the comparison
experiment on nonempty accepted slices used to analyze the global cap. -/
def runUncapped (x : Instance) (params : SamplerParameters) : ProbComp UncappedResult :=
  (fun s => ⟨finalEstimate x s, s.total⟩) <$>
    (List.range x.length).foldlM (uncappedLayer x params)
      (initialSamples x (params.batchSize * params.batches))

/-- One capped execution of the estimator with independent draws for distinct extensions.
A cap breach or an empty accepted slice returns zero. -/
def runCore (x : Instance) (params : SamplerParameters) : ProbComp ℚ := do
  if !x.reachableAtLength x.length x.accept then return 0
  let initial := initialSamples x (params.batchSize * params.batches)
  let last ← (List.range x.length).foldlM (sampleLayer x params) (initial.trim params.sampleCap)
  return (last.map (finalEstimate x)).getD 0

/-- The reachability precheck returns the exact count on an empty accepted slice. -/
theorem runCore_of_count_zero (x : Instance) (params : SamplerParameters)
    (h : acceptedWordCount x = 0) : runCore x params = pure 0 := by
  have he : x.reachableAtLength x.length x.accept = false := Bool.eq_false_of_not_eq_true
    (fun hreach => (Nat.ne_of_gt ((acceptedWordCount_pos_iff x).mpr hreach)) h)
  simp [runCore, he]

/-- The implementation can stop at the first state that reaches the cap. Its output law equals
that of an uninterrupted run with every cap breach replaced by zero. -/
theorem eval_runCore (x : Instance) (params : SamplerParameters)
    (h : x.reachableAtLength x.length x.accept = true) :
    ProbComp.eval (runCore x params) = (ProbComp.eval (runUncapped x params)).map
      (fun result => if result.total < params.sampleCap then result.estimate else 0) := by
  let initial := initialSamples x (params.batchSize * params.batches)
  have he := eval_foldlM_project (List.range x.length) (uncappedLayer x params)
    (sampleLayer x params) (CoreSamples.trim params.sampleCap) (eval_sampleLayer x params) initial
  simp only [runCore, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, runUncapped, ProbComp.eval_map]
  change ((ProbComp.eval ((List.range x.length).foldlM (sampleLayer x params)
      (initial.trim params.sampleCap))).map (fun last => (last.map (finalEstimate x)).getD 0)) = _
  rw [he, PMF.map_comp, PMF.map_comp]
  refine congrArg (fun f => (ProbComp.eval
    ((List.range x.length).foldlM (uncappedLayer x params) initial)).map f) (funext fun s => ?_)
  by_cases hs : s.total < params.sampleCap <;> simp [CoreSamples.trim, hs]

/-! ## Observing rate errors before the second thinning phase -/

-- The threshold at a reachable state is (1 - 1/(p+1)) divided by its word count.
private def floorRate (p count : ℕ) (hp : 0 < p) (hc : 0 < count) : Rate :=
  ⟨p, (p + 1) * count, hp, by
    exact (Nat.le_succ p).trans (Nat.le_mul_of_pos_right _ hc)⟩

private theorem floorRate_value_le_of_count_le {p small large : ℕ} (hp : 0 < p)
    (hsmall : 0 < small) (hle : small ≤ large) :
    (floorRate p large hp (hsmall.trans_le hle)).value ≤ (floorRate p small hp hsmall).value := by
  apply (Rate.value_le_value_iff _ _).mpr
  exact Nat.mul_le_mul_left p (Nat.mul_le_mul_left (p + 1) hle)

private def inRateRange (p count : ℕ) (proposed : Rate) : Bool :=
  if count = 0 then true else
    decide (p * proposed.den ≤ proposed.num * ((p + 1) * count) ∧
      proposed.num * ((p + 1) * count) ≤ (p + 2) * proposed.den)

private theorem update_inRateRange_of_middleBounds {p count beta middle : ℕ} (rho : Rate)
    (hp : 0 < p) (hc : 0 < count) (hb : 0 < beta)
    (hf : (floorRate p count hp hc).value ≤ rho.value)
    (hmid : ((middle : ℚ) / ((beta : ℚ) * rho.value)) ∈
      Set.Icc ((1 - (1 / (2 * (p + 1)) : ℚ)) * count)
        ((1 + (1 / (2 * (p + 1)) : ℚ)) * count)) :
    inRateRange p count (rho.update beta middle hb) = true := by
  let L : ℚ := (p : ℚ) / ((p + 1) * count)
  let U : ℚ := ((p : ℚ) + 2) / ((p + 1) * count)
  let sigma : ℚ := 1 / ((p : ℚ) + 1)
  let Y : ℚ := middle / ((beta : ℚ) * rho.value)
  let rate := rho.update beta middle hb
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hcQ : (0 : ℚ) < count := by exact_mod_cast hc
  have hσ : 0 < sigma := by dsimp [sigma]; positivity
  have hσle : sigma ≤ 1 := by
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hσlt : sigma < 1 := by
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hmid' : (1 - sigma / 2) * count ≤ Y ∧ Y ≤ (1 + sigma / 2) * count := by
    have hh : sigma / 2 = 1 / (2 * ((p : ℚ) + 1)) := by
      dsimp [sigma]
      field_simp
    simpa only [hh, Y, Set.mem_Icc] using hmid
  have hinv : rate.value⁻¹ = max rho.value⁻¹ Y := by
    change (rho.update beta middle hb).value⁻¹ = max rho.value⁻¹ Y
    rw [Rate.update_value, rateOfCount_inv rho.value_pos hb]
  have hLU : L = (1 - sigma) / count ∧ U = (1 + sigma) / count := by
    constructor <;> dsimp only [L, U, sigma] <;> field_simp <;> ring
  have hLf : (floorRate p count hp hc).value = L := by
    simp [Rate.value, floorRate, L]
  have hrho : rho.value⁻¹ ≤ L⁻¹ := (inv_le_inv₀ rho.value_pos hL).mpr (hLf ▸ hf)
  have hlow : L ≤ rate.value := by
    apply (inv_le_inv₀ rate.value_pos hL).mp
    rw [hinv, max_le_iff]
    refine ⟨hrho, hmid'.2.trans ?_⟩
    rw [hLU.1, inv_div, le_div_iff₀ (sub_pos.mpr hσlt)]
    have hh : (1 + sigma / 2) * (1 - sigma) ≤ 1 := by nlinarith
    calc
      _ = ((1 + sigma / 2) * (1 - sigma)) * count := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hh hcQ.le
  have hhigh : rate.value ≤ U := by
    apply (inv_le_inv₀ hU rate.value_pos).mp
    rw [hinv, hLU.2, inv_div]
    refine (show (count : ℚ) / (1 + sigma) ≤ (1 - sigma / 2) * count from ?_).trans
      (hmid'.1.trans (le_max_right _ _))
    apply (div_le_iff₀ (by linarith)).2
    have hh : 1 ≤ (1 - sigma / 2) * (1 + sigma) := by
      nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hσle)]
    calc
      _ ≤ ((1 - sigma / 2) * (1 + sigma)) * count := by
        simpa using mul_le_mul_of_nonneg_right hh hcQ.le
      _ = _ := by ring
  simp only [inRateRange, ite_eq_right hc.ne', decide_eq_true_eq]
  have hden : 0 < ((p : ℚ) + 1) * count := by positivity
  have hrate : (0 : ℚ) < rate.den := by exact_mod_cast rate.den_pos
  refine ⟨?_, ?_⟩
  · have hh := (div_le_div_iff₀ hden hrate).mp hlow
    exact_mod_cast hh
  · have hh := (div_le_div_iff₀ hrate hden).mp hhigh
    exact_mod_cast hh

-- If the retained block totals put their scaled median in range, the rate update cannot
-- be the first failing proposal. Thus a failure requires a strict majority of bad blocks.
private theorem proposeRate_failed_manyBad {x : Instance} (params : SamplerParameters) (rho : Rate)
    (staged : Array (List (PrefixSample x))) {p count k : ℕ}
    (hp : 0 < p) (hc : 0 < count) (hb : 0 < params.batchSize) (hk : params.batches = 2 * k + 1)
    (hf : (floorRate p count hp hc).value ≤ rho.value)
    (hbad : inRateRange p count (proposeRate params rho staged).proposed = false) :
    let totals := batchTotals params fun r => (staged[r]?.getD []).length
    let score := fun count : ℕ => (count : ℚ) / ((params.batchSize : ℚ) * rho.value)
    let tol := (1 / (2 * (p + 1)) : ℚ)
    k + 1 ≤ totals.countP (fun c =>
      decide (score c < (1 - tol) * count ∨ (1 + tol) * count < score c)) := by
  dsimp only
  let totals := batchTotals params fun r => (staged[r]?.getD []).length
  let score := fun count : ℕ => (count : ℚ) / ((params.batchSize : ℚ) * rho.value)
  have hscore : Monotone score := fun _ _ hle =>
    div_le_div_of_nonneg_right (by exact_mod_cast hle)
      (mul_nonneg (Nat.cast_nonneg _) rho.value_pos.le)
  refine manyBad_of_median_outside 0 _ _ score hscore k totals ?_ ?_
  · simpa only [totals, batchTotals, List.length_ofFn] using hk
  · intro hm
    have hh := update_inRateRange_of_middleBounds rho hp hc hb hf hm
    simp only [proposeRate, dite_eq_left hb] at hbad
    exact Bool.false_ne_true (hbad.symm.trans hh)

private def repairRate (p count : ℕ) (proposed : Rate) : Rate :=
  if hp : 0 < p then
    if hc : 0 < count then
      if proposed.num * ((p + 1) * count) < p * proposed.den then floorRate p count hp hc
      else proposed
    else proposed
  else proposed

private theorem repairRate_bounds {p count : ℕ} (hp : 0 < p) (hc : 0 < count)
    {proposed prior : Rate} (hproposal : proposed.value ≤ prior.value)
    (hfloor : (floorRate p count hp hc).value ≤ prior.value) :
    (floorRate p count hp hc).value ≤ (repairRate p count proposed).value ∧
      (repairRate p count proposed).value ≤ prior.value := by
  by_cases h : proposed.num * ((p + 1) * count) < p * proposed.den
  · simp only [repairRate, dite_eq_left hp, dite_eq_left hc, ite_eq_left h]
    exact ⟨le_rfl, hfloor⟩
  · simp only [repairRate, dite_eq_left hp, dite_eq_left hc, ite_eq_right h]
    exact ⟨(Rate.value_le_value_iff _ _).mpr (le_of_not_gt h), hproposal⟩

private theorem predecessorRate_ge_floor (x : Instance) (depth p : ℕ)
    (j : Fin x.states) (rate : Fin x.states → Rate) (hp : 0 < p)
    (hj : 0 < (x.wordsAt (depth + 1) j).card)
    (hprev : ∀ i (hi : 0 < (x.wordsAt depth i).card),
      (floorRate p (x.wordsAt depth i).card hp hi).value ≤ (rate i).value) :
    (floorRate p (x.wordsAt (depth + 1) j).card hp hj).value ≤
      (predecessorRate x depth j rate).value := by
  let floor := floorRate p (x.wordsAt (depth + 1) j).card hp hj
  let eligible (i : Fin x.states) :=
    x.reachableAtLength depth i && (x.transition i false j || x.transition i true j)
  let step (acc : Rate) (i : Fin x.states) :=
    if eligible i then acc.smaller (rate i) else acc
  have hstep (i : Fin x.states) (acc : Rate) (hacc : floor.value ≤ acc.value) :
      floor.value ≤ (step acc i).value := by
    by_cases h : eligible i = true
    · have h' := h
      change (x.reachableAtLength depth i &&
        (x.transition i false j || x.transition i true j)) = true at h'
      rw [Bool.and_eq_true, Bool.or_eq_true] at h'
      obtain ⟨hr, hfalse | htrue⟩ := h'
      all_goals
        have hle := x.card_wordsAt_le_of_transition depth i j _ (by assumption)
        have hi := (x.card_wordsAt_pos_iff depth i).mpr hr
        simp only [step, ite_eq_left h, Rate.smaller_value, le_min_iff]
        exact ⟨hacc, (floorRate_value_le_of_count_le hp hi hle).trans (hprev i hi)⟩
    · simpa only [step, ite_eq_right h] using hacc
  have hfold (rows : List (Fin x.states)) (acc : Rate) (hacc : floor.value ≤ acc.value) :
      floor.value ≤ (rows.foldl step acc).value := by
    induction rows generalizing acc with
    | nil => exact hacc
    | cons i rows ih => exact ih _ (hstep i acc hacc)
  exact hfold _ _ ((Rate.value_le_value_iff _ _).mpr (by simpa [Rate.one] using floor.num_le_den))

private theorem support_proposeState_rate (x : Instance) (params : SamplerParameters)
    (prev : Array (StateSamples (Extension x))) (depth : ℕ) (j : Fin x.states)
    (active : ℕ → Bool) {proposal : StateProposal x}
    (hs : proposal ∈ (ProbComp.eval (proposeState x params prev depth j active)).support) :
    proposal.prior = predecessorRate x depth j (fun i => (prev[i.val]?.getD emptySamples).rate) ∧
      proposal.proposed.value ≤ proposal.prior.value := by
  simp only [proposeState, ProbComp.eval_map, PMF.mem_support_map_iff] at hs
  obtain ⟨staged, _, rfl⟩ := hs
  refine ⟨rfl, ?_⟩
  unfold proposeRate
  split
  · rw [Rate.update_value, rateOfCount]
    split
    · exact le_rfl
    · exact min_le_left _ _
  · exact le_rfl

open scoped ENNReal in
private noncomputable def replicaScore {x : Instance} (r : ℕ)
    (score : PrefixSample x → ℝ≥0∞) (row : StateSamples (PrefixSample x)) : ℝ≥0∞ :=
  ((row.replicas[r]?.getD []).map score).sum / ENNReal.ofReal (row.rate.value : ℝ)

open scoped ENNReal in
-- A rate chosen using the staged samples may be used for final thinning. The rescaled score's
-- conditional mean still equals the sum of inverse-rate-weighted scores of the incoming candidates.
private theorem expect_propose_finish_score (x : Instance) (params : SamplerParameters)
    (prev : Array (StateSamples (PrefixSample x))) (depth : ℕ) (j : Fin x.states)
    (r : Fin (params.batchSize * params.batches)) (score : PrefixSample x → ℝ≥0∞)
    (selectRate : StateProposal x → Rate)
    (hdepth : ∀ (i : Fin x.states) (sample : PrefixSample x),
      sample ∈ (((prev[i.val]?.getD emptySamples).replicas)[r.val]?.getD []) →
        sample.word.length = depth)
    (hselect : ∀ proposal ∈ (ProbComp.eval
      (proposeState x params (prepareLayer prev) depth j (fun _ => true))).support,
      (selectRate proposal).value ≤ proposal.prior.value) :
    ProbComp.expect (do
      let proposal ← proposeState x params (prepareLayer prev) depth j (fun _ => true)
      proposal.finish (selectRate proposal)) (replicaScore r.val score) =
      ((candidates x j (prepareLayer prev) r.val).map
        fun entry => score entry.1 / ENNReal.ofReal (entry.2 : ℝ)).sum := by
  let prepared := prepareLayer prev
  let stage := proposeState x params prepared depth j (fun _ => true)
  let rho := predecessorRate x depth j (fun i => (prepared[i.val]?.getD emptySamples).rate)
  let mass (samples : List (PrefixSample x)) :=
    (samples.map score).sum / ENNReal.ofReal (rho.value : ℝ)
  rw [ProbComp.expect_bind]
  have hfirst : ProbComp.expect stage
      (fun proposal =>
        ProbComp.expect (proposal.finish (selectRate proposal)) (replicaScore r.val score)) =
      ProbComp.expect stage (fun proposal => mass (proposal.staged[r.val]?.getD [])) := by
    refine ProbComp.expect_congr_on_support fun proposal hproposal => ?_
    have hs : proposal ∈ (ProbComp.eval stage).support := ProbComp.support_eval _ ▸ hproposal
    have hprior : proposal.prior = rho :=
      (support_proposeState_rate x params prepared depth j _ hs).1
    have hsize : proposal.staged.size = params.batchSize * params.batches := by
      rw [eval_proposeState, PMF.mem_support_map_iff] at hs
      obtain ⟨_, _, rfl⟩ := hs
      simp [proposeRate]
    let i : Fin proposal.staged.size := ⟨r.val, hsize.symm ▸ r.isLt⟩
    let rate := selectRate proposal
    have hrate : ProbComp.expect (proposal.finish rate) (replicaScore r.val score) =
        ProbComp.expect (proposal.finish rate) (fun row =>
          ((row.replicas[i.val]?.getD []).map score).sum / ENNReal.ofReal (rate.value : ℝ)) := by
      refine ProbComp.expect_congr_on_support fun row hrow => ?_
      have hr : row ∈ (ProbComp.eval (proposal.finish rate)).support :=
        ProbComp.support_eval _ ▸ hrow
      rw [StateProposal.eval_finish, PMF.mem_support_map_iff] at hr
      obtain ⟨_, _, rfl⟩ := hr
      rfl
    rw [hrate, proposal.expect_finish_score rate i score (hselect proposal hs), hprior]
    change _ = ((proposal.staged[r.val]?.getD []).map score).sum /
        ENNReal.ofReal (rho.value : ℝ)
    rw [Array.getElem?_eq_getElem i.isLt, Option.getD_some]
  change ProbComp.expect stage _ = _
  rw [hfirst, ← ProbComp.expect_map]
  have he : ProbComp.expect ((fun proposal => proposal.staged[r.val]?.getD []) <$> stage) mass =
      ProbComp.expect (normalize rho.value (candidates x j prepared r.val)) mass := by
    unfold ProbComp.expect
    rw [ProbComp.eval_map, eval_proposeState_replica x params prepared depth j (fun _ => true) r]
    rfl
  rw [he]
  exact expect_normalize_weighted_sum rho.value _ score rho.value_pos fun entry hentry =>
    prior_le_candidate depth j prev r.val hdepth hentry

-- The floor respects both the stable lower bound and the upper bound required by thinning.
private theorem support_proposeState_repaired (x : Instance) (params : SamplerParameters)
    (prev : Array (StateSamples (Extension x))) (depth p : ℕ) (j : Fin x.states)
    (active : ℕ → Bool) {proposal : StateProposal x}
    (hs : proposal ∈ (ProbComp.eval (proposeState x params prev depth j active)).support)
    (hp : 0 < p) (hj : 0 < (x.wordsAt (depth + 1) j).card)
    (hprev : ∀ i (hi : 0 < (x.wordsAt depth i).card),
      (floorRate p (x.wordsAt depth i).card hp hi).value ≤
      (prev[i.val]?.getD emptySamples).rate.value) :
    (floorRate p (x.wordsAt (depth + 1) j).card hp hj).value ≤
        (repairRate p (x.wordsAt (depth + 1) j).card proposal.proposed).value ∧
      (repairRate p (x.wordsAt (depth + 1) j).card proposal.proposed).value ≤
        proposal.prior.value := by
  obtain ⟨hprior, hproposed⟩ := support_proposeState_rate x params prev depth j active hs
  exact repairRate_bounds hp hj hproposed
    (hprior ▸ predecessorRate_ge_floor x depth p j _ hp hj hprev)

private theorem repairRate_eq_of_inRateRange {p count : ℕ} {proposed : Rate}
    (h : inRateRange p count proposed = true) : repairRate p count proposed = proposed := by
  by_cases hc : count = 0
  · simp [repairRate, hc]
  · have hlo := (of_decide_eq_true (by simpa only [inRateRange, ite_eq_right hc] using h) :
          p * proposed.den ≤ proposed.num * ((p + 1) * count) ∧
            proposed.num * ((p + 1) * count) ≤ (p + 2) * proposed.den).1
    simp [repairRate, not_lt_of_ge hlo]

private structure ObservedSamples (x : Instance) where
  core : CoreSamples x
  failed : Bool

private def ObservedSamples.beforeFailure {x : Instance} (current : ObservedSamples x) :
    Option (CoreSamples x) :=
  if current.failed then none else some current.core

private def observeStep (x : Instance) (params : SamplerParameters)
    (prepared : Array (StateSamples (Extension x))) (p depth : ℕ) (correct : Bool)
    (current : ObservedSamples x) (q : Fin x.states) : ProbComp (ObservedSamples x) := do
  let proposal ← proposeState x params prepared depth q (fun _ => true)
  let count := (x.wordsAt (depth + 1) q).card
  let failed := current.failed || !inRateRange p count proposal.proposed
  let rate := if correct then repairRate p count proposal.proposed else proposal.proposed
  let samples ← proposal.finish rate
  return ⟨current.core.append samples, failed⟩

-- Every successful trace stores an in-range rate at each index of its last layer.
private theorem observeRows_good (x : Instance) (params : SamplerParameters)
    (prepared : Array (StateSamples (Extension x))) (p depth : ℕ)
    (states : List (Fin x.states)) {start final : ObservedSamples x}
    (hs : final ∈ (ProbComp.eval
      (states.foldlM (observeStep x params prepared p depth false) start)).support)
    (hgood : final.failed = false) :
    start.failed = false ∧
      ∃ newRows, final.core.rows.toList = start.core.rows.toList ++ newRows ∧
      List.Forall₂ (fun q row => inRateRange p (x.wordsAt (depth + 1) q).card row.rate = true)
        states newRows := by
  induction states generalizing start with
  | nil =>
    simp only [List.foldlM_nil, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hs
    subst final
    exact ⟨hgood, [], (List.append_nil _).symm, .nil⟩
  | cons q states ih =>
    simp only [List.foldlM_cons, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
    obtain ⟨next, hnext, htail⟩ := hs
    simp only [observeStep, ProbComp.eval_bind, PMF.mem_support_bind_iff,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hnext
    obtain ⟨proposal, _, row, hrow, rfl⟩ := hnext
    have hr : row.rate = proposal.proposed := by
      simp only [StateProposal.finish, ProbComp.eval_bind, PMF.mem_support_bind_iff,
        ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hrow
      obtain ⟨_, _, rfl⟩ := hrow
      rfl
    obtain ⟨hprev, tail, hrows, hvalid⟩ := ih htail
    change (start.failed || !inRateRange p (x.wordsAt (depth + 1) q).card proposal.proposed) =
      false at hprev
    rw [Bool.or_eq_false_iff, Bool.not_eq_false'] at hprev
    refine ⟨hprev.1, row :: tail, ?_, .cons (hr ▸ hprev.2) hvalid⟩
    simpa only [CoreSamples.append, Array.toList_push, List.append_assoc, List.singleton_append]
      using hrows

private def stopOnRateError (x : Instance) (params : SamplerParameters)
    (prepared : Array (StateSamples (Extension x))) (p depth : ℕ)
    (current : Option (CoreSamples x)) (q : Fin x.states) : ProbComp (Option (CoreSamples x)) :=
  match current with
  | none => pure none
  | some samples => do
    let proposal ← proposeState x params prepared depth q (fun _ => true)
    let count := (x.wordsAt (depth + 1) q).card
    if inRateRange p count proposal.proposed then
      (some ∘ samples.append) <$> proposal.finish proposal.proposed
    else pure none

private theorem eval_observeStep (x : Instance) (params : SamplerParameters)
    (prepared : Array (StateSamples (Extension x))) (p depth : ℕ) (correct : Bool)
    (current : ObservedSamples x) (q : Fin x.states) :
    ProbComp.eval (stopOnRateError x params prepared p depth current.beforeFailure q) =
      (ProbComp.eval (observeStep x params prepared p depth correct current q)).map
        ObservedSamples.beforeFailure := by
  simp only [observeStep, ProbComp.eval_bind, PMF.map_bind]
  cases hprev : current.failed
  · simp only [stopOnRateError, ObservedSamples.beforeFailure, hprev, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind]
    refine congrArg _ (funext fun proposal => ?_)
    by_cases h : inRateRange p (x.wordsAt (depth + 1) q).card proposal.proposed = true
    · simp [h, repairRate_eq_of_inRateRange h, ProbComp.eval_map, PMF.map,
        ObservedSamples.beforeFailure, Function.comp_def]
    · simp [h, ObservedSamples.beforeFailure, ProbComp.eval_pure, PMF.bind_const]
  · simp [stopOnRateError, ObservedSamples.beforeFailure, hprev, ProbComp.eval_pure,
      PMF.bind_const]

private def observeLayer (x : Instance) (params : SamplerParameters) (p : ℕ) (correct : Bool)
    (current : ObservedSamples x) (depth : ℕ) : ProbComp (ObservedSamples x) :=
  (List.finRange x.states).foldlM
    (observeStep x params (prepareLayer current.core.rows) p depth correct)
    ⟨⟨#[], current.core.total⟩, current.failed⟩

private theorem foldlM_independent {ι α β : Type} (items : List ι)
    (sample : ι → ProbComp α) (update : β → α → β) (initial : β) :
    items.foldlM (fun state i => update state <$> sample i) initial =
      (List.foldl update initial) <$> items.mapM sample := by
  induction items generalizing initial with
  | nil => simp
  | cons i items ih =>
    simp only [List.foldlM_cons, List.mapM_cons, ← bind_pure_comp, bind_assoc, pure_bind]
    refine congrArg _ (funext fun value => ?_)
    simpa only [List.foldl_cons, ← bind_pure_comp] using ih (update initial value)

-- View the whole layer as one batch of proposals followed by a batch of final thinnings.
-- Interleaving the two phases by destination gives the same law, since destinations only
-- consult rows from the preceding layer.
private theorem eval_observeLayer_twoPhase (x : Instance) (params : SamplerParameters)
    (p depth : ℕ) (correct : Bool) (start : ObservedSamples x) :
    let first := fun q =>
      proposeState x params (prepareLayer start.core.rows) depth q (fun _ => true)
    let second (q : Fin x.states) (proposal : StateProposal x) := do
      let count := (x.wordsAt (depth + 1) q).card
      let rate := if correct then repairRate p count proposal.proposed else proposal.proposed
      let row ← proposal.finish rate
      pure (row, !inRateRange p count proposal.proposed)
    let next (current : ObservedSamples x) (row : StateSamples (PrefixSample x) × Bool) :=
      ⟨current.core.append row.1, current.failed || row.2⟩
    ProbComp.eval (observeLayer x params p correct start depth) =
      (Probability.PMF.piFin (fun q => ProbComp.eval (first q))).bind fun proposals =>
        (Probability.PMF.piFin (fun q => ProbComp.eval (second q (proposals q)))).map
          (fun rows => (List.ofFn rows).foldl next ⟨⟨#[], start.core.total⟩, start.failed⟩) := by
  dsimp only
  let first := fun q => proposeState x params (prepareLayer start.core.rows) depth q (fun _ => true)
  let second (q : Fin x.states) (proposal : StateProposal x) :
      ProbComp (StateSamples (PrefixSample x) × Bool) := do
    let count := (x.wordsAt (depth + 1) q).card
    let rate := if correct then repairRate p count proposal.proposed else proposal.proposed
    let row ← proposal.finish rate
    pure (row, !inRateRange p count proposal.proposed)
  let next (current : ObservedSamples x) (row : StateSamples (PrefixSample x) × Bool) :
      ObservedSamples x :=
    ⟨current.core.append row.1, current.failed || row.2⟩
  let initial : ObservedSamples x := ⟨⟨#[], start.core.total⟩, start.failed⟩
  change _ = (Probability.PMF.piFin (fun q => ProbComp.eval (first q))).bind fun proposals =>
    (Probability.PMF.piFin (fun q => ProbComp.eval (second q (proposals q)))).map
      (fun rows => (List.ofFn rows).foldl next initial)
  have he (current : ObservedSamples x) (q : Fin x.states) :
      observeStep x params (prepareLayer start.core.rows) p depth correct current q =
        next current <$> (first q >>= second q) := by
    simp only [observeStep, first, second, next, ← bind_pure_comp, bind_assoc, pure_bind]
  unfold observeLayer
  rw [show observeStep x params (prepareLayer start.core.rows) p depth correct =
    (fun current q => next current <$> (first q >>= second q)) from
      funext fun current => funext (he current), foldlM_independent, ProbComp.eval_map,
    ← ProbComp.eval_pi_map_ofFn, ProbComp.eval_pi_eq_piFin, PMF.map_comp]
  simp only [ProbComp.eval_bind]
  rw [← Probability.PMF.piFin_bind (fun q => ProbComp.eval (first q))
    (fun q proposal => ProbComp.eval (second q proposal)), PMF.map_bind]
  rfl

private theorem observeLayer_good (x : Instance) (params : SamplerParameters) (p depth : ℕ)
    {start final : ObservedSamples x}
    (hs : final ∈ (ProbComp.eval (observeLayer x params p false start depth)).support)
    (hgood : final.failed = false) (q : Fin x.states) :
    inRateRange p (x.wordsAt (depth + 1) q).card
      (final.core.rows[q.val]?.getD emptySamples).rate = true := by
  obtain ⟨_, rows, hrows, hvalid⟩ :=
    observeRows_good x params (prepareLayer start.core.rows) p depth (List.finRange x.states)
      (by simpa only [observeLayer] using hs) hgood
  simp only [List.nil_append] at hrows
  have hidx : q.val < (List.finRange x.states).length := by simp
  have hidx' : q.val < rows.length := hvalid.length_eq ▸ hidx
  rw [← Array.getElem?_toList, hrows, List.getElem?_eq_getElem hidx']
  simpa only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta,
    Option.getD_some] using hvalid.get hidx hidx'

-- Every row after correction is above its floor, including after an earlier rate error.
private theorem observeRows_floor (x : Instance) (params : SamplerParameters)
    (prepared : Array (StateSamples (Extension x))) (p depth : ℕ) (hp : 0 < p)
    (hprev : ∀ i (hi : 0 < (x.wordsAt depth i).card),
      (floorRate p (x.wordsAt depth i).card hp hi).value ≤
      (prepared[i.val]?.getD emptySamples).rate.value)
    (states : List (Fin x.states)) {start final : ObservedSamples x}
    (hs : final ∈ (ProbComp.eval
      (states.foldlM (observeStep x params prepared p depth true) start)).support) :
    ∃ newRows, final.core.rows.toList = start.core.rows.toList ++ newRows ∧
      List.Forall₂ (fun q row => ∀ hq : 0 < (x.wordsAt (depth + 1) q).card,
        (floorRate p (x.wordsAt (depth + 1) q).card hp hq).value ≤ row.rate.value)
        states newRows := by
  induction states generalizing start with
  | nil =>
    simp only [List.foldlM_nil, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hs
    subst final
    exact ⟨[], (List.append_nil _).symm, .nil⟩
  | cons q states ih =>
    simp only [List.foldlM_cons, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
    obtain ⟨next, hnext, htail⟩ := hs
    simp only [observeStep, ProbComp.eval_bind, PMF.mem_support_bind_iff, ↓reduceIte,
      ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hnext
    obtain ⟨proposal, hproposal, row, hrow, rfl⟩ := hnext
    rw [StateProposal.eval_finish, PMF.mem_support_map_iff] at hrow
    obtain ⟨replicas, _, rfl⟩ := hrow
    obtain ⟨tail, hrows, hvalid⟩ := ih htail
    let row : StateSamples (PrefixSample x) :=
      ⟨repairRate p (x.wordsAt (depth + 1) q).card proposal.proposed, (List.ofFn replicas).toArray⟩
    refine ⟨row :: tail, ?_, .cons (fun hq => ?_) hvalid⟩
    · simpa only [CoreSamples.append, Array.toList_push, List.append_assoc,
        List.singleton_append, row] using hrows
    · exact (support_proposeState_repaired x params prepared depth p q _ hproposal hp hq hprev).1

private theorem observeLayer_floor (x : Instance) (params : SamplerParameters) (p depth : ℕ)
    (hp : 0 < p) {start final : ObservedSamples x}
    (hs : final ∈ (ProbComp.eval (observeLayer x params p true start depth)).support)
    (hprev : ∀ i (hi : 0 < (x.wordsAt depth i).card),
      (floorRate p (x.wordsAt depth i).card hp hi).value ≤
      (start.core.rows[i.val]?.getD emptySamples).rate.value)
    (q : Fin x.states) (hq : 0 < (x.wordsAt (depth + 1) q).card) :
    (floorRate p (x.wordsAt (depth + 1) q).card hp hq).value ≤
      (final.core.rows[q.val]?.getD emptySamples).rate.value := by
  obtain ⟨rows, hrows, hvalid⟩ :=
    observeRows_floor x params (prepareLayer start.core.rows) p depth hp
      (fun i hi => prepareLayer_rate start.core.rows i ▸ hprev i hi) (List.finRange x.states)
      (by simpa only [observeLayer] using hs)
  simp only [List.nil_append] at hrows
  have hidx : q.val < (List.finRange x.states).length := by simp
  have hidx' : q.val < rows.length := hvalid.length_eq ▸ hidx
  rw [← Array.getElem?_toList, hrows, List.getElem?_eq_getElem hidx']
  have hh := hvalid.get hidx hidx'
  simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at hh
  exact hh hq

private def stopLayer (x : Instance) (params : SamplerParameters) (p : ℕ)
    (current : Option (CoreSamples x)) (depth : ℕ) : ProbComp (Option (CoreSamples x)) :=
  match current with
  | none => pure none
  | some core => (List.finRange x.states).foldlM
      (stopOnRateError x params (prepareLayer core.rows) p depth) (some ⟨#[], core.total⟩)

private theorem eval_observeLayer (x : Instance) (params : SamplerParameters) (p : ℕ)
    (correct : Bool) (current : ObservedSamples x) (depth : ℕ) :
    ProbComp.eval (stopLayer x params p current.beforeFailure depth) =
      (ProbComp.eval (observeLayer x params p correct current depth)).map
        ObservedSamples.beforeFailure := by
  let prepared := prepareLayer current.core.rows
  have he := eval_foldlM_project (List.finRange x.states)
    (observeStep x params prepared p depth correct) (stopOnRateError x params prepared p depth)
    ObservedSamples.beforeFailure (eval_observeStep x params prepared p depth correct)
    ⟨⟨#[], current.core.total⟩, current.failed⟩
  have hnone (states : List (Fin x.states)) :
      states.foldlM (stopOnRateError x params prepared p depth) none = pure none := by
    induction states with
    | nil => rfl
    | cons j states ih => simpa only [List.foldlM_cons, stopOnRateError, pure_bind] using ih
  cases h : current.failed <;>
    simpa [observeLayer, stopLayer, ObservedSamples.beforeFailure, prepared, h, hnone] using he

private theorem eval_observeStep_core (x : Instance) (params : SamplerParameters)
    (prepared : Array (StateSamples (Extension x))) (p depth : ℕ)
    (current : ObservedSamples x) (q : Fin x.states) :
    ProbComp.eval (layerStep x params prepared depth current.core q) =
      (ProbComp.eval (observeStep x params prepared p depth false current q)).map
        ObservedSamples.core := by
  simp [layerStep, sampleState, observeStep, ProbComp.eval_map, PMF.map, PMF.bind_bind,
    Function.comp_def]

private theorem eval_observeLayer_core (x : Instance) (params : SamplerParameters) (p : ℕ)
    (current : ObservedSamples x) (depth : ℕ) :
    ProbComp.eval (uncappedLayer x params current.core depth) =
      (ProbComp.eval (observeLayer x params p false current depth)).map ObservedSamples.core := by
  let prepared := prepareLayer current.core.rows
  exact eval_foldlM_project (List.finRange x.states)
    (observeStep x params prepared p depth false) (layerStep x params prepared depth)
    ObservedSamples.core (eval_observeStep_core x params prepared p depth)
    ⟨⟨#[], current.core.total⟩, current.failed⟩

private def observedPrefix (x : Instance) (params : SamplerParameters) (p depth : ℕ)
    (correct : Bool) : ProbComp (ObservedSamples x) :=
  (List.range depth).foldlM (observeLayer x params p correct)
    ⟨initialSamples x (params.batchSize * params.batches), false⟩

private theorem observedPrefix_succ (x : Instance) (params : SamplerParameters) (p depth : ℕ)
    (correct : Bool) :
    observedPrefix x params p (depth + 1) correct =
      observedPrefix x params p depth correct >>= (observeLayer x params p correct · depth) := by
  simp only [observedPrefix, List.range_succ, List.foldlM_append, List.foldlM_cons,
    List.foldlM_nil, bind_pure]

private def rateTrace (x : Instance) (params : SamplerParameters) (p : ℕ) (correct : Bool) :
    ProbComp (ObservedSamples x) :=
  observedPrefix x params p x.length correct

-- Before any normalization, the auxiliary run has the required floors on all live rates.
private theorem trace_floor (x : Instance) (params : SamplerParameters) (p depth : ℕ)
    (hp : 0 < p) {trace : ObservedSamples x}
    (hs : trace ∈ (ProbComp.eval ((List.range depth).foldlM
      (observeLayer x params p true)
      ⟨initialSamples x (params.batchSize * params.batches), false⟩)).support)
    (q : Fin x.states) (hq : 0 < (x.wordsAt depth q).card) :
    (floorRate p (x.wordsAt depth q).card hp hq).value ≤
      (trace.core.rows[q.val]?.getD emptySamples).rate.value := by
  induction depth generalizing trace q with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hs
    subst trace
    have hrate : ((initialSamples x (params.batchSize * params.batches)).rows[q.val]?.getD
        emptySamples).rate = Rate.one := by
      simp only [initialSamples, Array.getElem?_map]
      cases ((List.finRange x.states).toArray)[q.val]? <;> rfl
    change (floorRate p (x.wordsAt 0 q).card hp hq).value ≤
      ((initialSamples x (params.batchSize * params.batches)).rows[q.val]?.getD
        emptySamples).rate.value
    rw [hrate]
    exact (Rate.value_le_value_iff _ _).mpr
      (by simpa [Rate.one] using (floorRate p (x.wordsAt 0 q).card hp hq).num_le_den)
  | succ depth ih =>
    rw [List.range_succ] at hs
    simp only [List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure,
      ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
    obtain ⟨prev, hprev, hstep⟩ := hs
    exact observeLayer_floor x params p depth hp hstep (fun i hi => ih hprev i hi) q hq

private theorem rateTrace_final_good (x : Instance) (params : SamplerParameters) (p : ℕ)
    (hn : 0 < x.length) {trace : ObservedSamples x}
    (hs : trace ∈ (ProbComp.eval (rateTrace x params p false)).support)
    (hgood : trace.failed = false) :
    inRateRange p (acceptedWordCount x)
      (trace.core.rows[x.accept.val]?.getD emptySamples).rate = true := by
  have hlen : x.length = (x.length - 1) + 1 := by omega
  have hx : List.range x.length = List.range (x.length - 1) ++ [x.length - 1] := by
    conv_lhs => rw [hlen]
    rw [List.range_succ]
  simp only [rateTrace, observedPrefix, hx, List.foldlM_append, List.foldlM_cons, List.foldlM_nil,
    bind_pure, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
  obtain ⟨start, _, hstart⟩ := hs
  have hh := observeLayer_good x params p (x.length - 1) hstart hgood x.accept
  rw [← hlen] at hh
  exact hh

/-- An uncapped estimate together with the rate check used in the confidence analysis. -/
structure ObservedResult where
  /-- The estimate and cumulative sample total. -/
  result : UncappedResult
  /-- Whether any proposal missed its permitted interval before final thinning. -/
  failed : Bool

/-- Observe an uncapped run at tolerance `1 / (p + 1)`. The auxiliary run raises proposed
rates below their floors. Both runs record errors before the second thinning phase. -/
def runObserved (x : Instance) (params : SamplerParameters) (p : ℕ)
    (correct : Bool) : ProbComp ObservedResult :=
  (fun s => ⟨⟨finalEstimate x s.core, s.core.total⟩, s.failed⟩) <$> rateTrace x params p correct

/-- Adding rate checks without correcting the rates leaves the uncapped sampler's law intact. -/
theorem eval_runObserved_result (x : Instance) (params : SamplerParameters) (p : ℕ) :
    (ProbComp.eval (runObserved x params p false)).map ObservedResult.result =
      ProbComp.eval (runUncapped x params) := by
  have he := eval_foldlM_project (List.range x.length)
    (observeLayer x params p false) (uncappedLayer x params) ObservedSamples.core
    (eval_observeLayer_core x params p)
    ⟨initialSamples x (params.batchSize * params.batches), false⟩
  simp only [runObserved, runUncapped, ProbComp.eval_map, he, PMF.map_comp]
  rfl

/-- The comparison process and the original process agree through the first out-of-range
proposal. Consequently their failure indicators have exactly the same law. -/
theorem eval_runObserved_failed_eq (x : Instance) (params : SamplerParameters) (p : ℕ) :
    (ProbComp.eval (runObserved x params p false)).map ObservedResult.failed =
      (ProbComp.eval (runObserved x params p true)).map ObservedResult.failed := by
  let initial : ObservedSamples x := ⟨initialSamples x (params.batchSize * params.batches), false⟩
  have h (correct : Bool) := eval_foldlM_project (List.range x.length)
    (observeLayer x params p correct) (stopLayer x params p) ObservedSamples.beforeFailure
    (eval_observeLayer x params p correct) initial
  have he : ObservedSamples.failed (x := x) = Option.isNone ∘ ObservedSamples.beforeFailure := by
    funext current
    cases hc : current.failed <;> simp [ObservedSamples.beforeFailure, hc]
  simp only [runObserved, ProbComp.eval_map, PMF.map_comp]
  change ((ProbComp.eval (rateTrace x params p false)).map ObservedSamples.failed) =
    ((ProbComp.eval (rateTrace x params p true)).map ObservedSamples.failed)
  rw [he, ← PMF.map_comp, ← PMF.map_comp]
  exact congrArg (fun law => law.map Option.isNone) ((h false).symm.trans (h true))

private theorem goodRate_inv_bounds {p count : ℕ} (hp : 0 < p) (hc : 0 < count)
    {rate : Rate} (h : inRateRange p count rate = true) :
    (1 - 1 / (p : ℚ)) * count ≤ rate.value⁻¹ ∧
      rate.value⁻¹ ≤ (1 + 1 / (p : ℚ)) * count := by
  have bounds : p * rate.den ≤ rate.num * ((p + 1) * count) ∧
      rate.num * ((p + 1) * count) ≤ (p + 2) * rate.den :=
    of_decide_eq_true (by simpa only [inRateRange, ite_eq_right hc.ne'] using h)
  have hlo : (p : ℚ) * rate.den ≤ (rate.num : ℚ) * ((p + 1) * count) := by
    exact_mod_cast bounds.1
  have hhi : (rate.num : ℚ) * ((p + 1) * count) ≤ (p + 2) * rate.den := by
    exact_mod_cast bounds.2
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hnq : (0 : ℚ) < rate.num := by exact_mod_cast rate.num_pos
  have hrecip : rate.value⁻¹ = (rate.den : ℚ) / rate.num := by rw [Rate.value, inv_div]
  rw [hrecip]
  constructor
  · have hpad : (1 - 1 / (p : ℚ)) ≤ (p + 1) / (p + 2) := by
      apply (le_div_iff₀ (by positivity : 0 < (p : ℚ) + 2)).mpr
      field_simp
      linarith
    have ha : ((p + 1 : ℚ) / (p + 2)) * (count : ℚ) ≤ (rate.den : ℚ) / rate.num := by
      apply (le_div_iff₀ hnq).mpr
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (p : ℚ) + 2)]
      nlinarith only [hhi]
    exact (mul_le_mul_of_nonneg_right hpad (by positivity)).trans ha
  · apply (div_le_iff₀ hnq).mpr
    have ha : (rate.den : ℚ) ≤ ((p + 1) * count * rate.num) / p := by
      apply (le_div_iff₀ hpq).mpr
      nlinarith only [hlo]
    convert ha using 1
    field_simp

/-- A successful observed run of the original sampler has relative error at most `1 / p`
on a positive-length slice with nonzero count. -/
theorem runObserved_accurate_of_not_failed (x : Instance) (params : SamplerParameters) (p : ℕ)
    (hn : 0 < x.length) (hp : 0 < p) (hc : 0 < acceptedWordCount x) {result : ObservedResult}
    (hr : result ∈ (ProbComp.eval (runObserved x params p false)).support)
    (hgood : result.failed = false) :
    result.result.estimate ∈ Set.Icc ((1 - 1 / (p : ℚ)) * acceptedWordCount x)
      ((1 + 1 / (p : ℚ)) * acceptedWordCount x) := by
  rw [runObserved, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
  obtain ⟨trace, htrace, rfl⟩ := hr
  exact goodRate_inv_bounds hp hc (rateTrace_final_good x params p hn htrace hgood)

open scoped ENNReal in
/-- The probability of an inaccurate capped estimate is bounded by the sample-budget event
on runs with accurate proposals plus the first rate error in the rate-floor process. The
budget term is restricted to successful rates so the same failure is only charged once. -/
theorem runCore_error_le (x : Instance) (params : SamplerParameters) (p : ℕ)
    (hn : 0 < x.length) (hp : 0 < p) (hc : 0 < acceptedWordCount x) :
    (ProbComp.eval (runCore x params)).toOuterMeasure
      (Set.Icc ((1 - 1 / (p : ℚ)) * acceptedWordCount x)
        ((1 + 1 / (p : ℚ)) * acceptedWordCount x))ᶜ ≤
      (ProbComp.eval (runObserved x params p false)).toOuterMeasure
        {outcome | params.sampleCap ≤ outcome.result.total ∧ outcome.failed = false} +
      ((ProbComp.eval (runObserved x params p true)).map ObservedResult.failed) true := by
  let law := ProbComp.eval (runObserved x params p false)
  let badCap := {outcome : ObservedResult |
    params.sampleCap ≤ outcome.result.total ∧ outcome.failed = false}
  let badRate := {outcome : ObservedResult | outcome.failed = true}
  rw [eval_runCore x params ((acceptedWordCount_pos_iff x).mp hc),
    ← eval_runObserved_result x params p, PMF.map_comp, PMF.toOuterMeasure_map_apply,
    ← eval_runObserved_failed_eq x params p,
    ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_mono (p := law) (t := badCap ∪ badRate) ?_).trans
    (MeasureTheory.measure_union_le _ _)
  intro outcome hout
  by_cases hb : outcome.failed = true
  · exact Or.inr hb
  · have hf := Bool.eq_false_of_not_eq_true hb
    refine Or.inl ⟨le_of_not_gt fun hcap => ?_, hf⟩
    have ha := runObserved_accurate_of_not_failed x params p hn hp hc hout.2 hf
    have hbad : outcome.result.estimate ∉ Set.Icc ((1 - 1 / (p : ℚ)) * acceptedWordCount x)
        ((1 + 1 / (p : ℚ)) * acceptedWordCount x) := by
      simpa only [Set.mem_preimage, Function.comp_apply, ite_eq_left hcap,
        Set.mem_compl_iff] using hout.1
    exact hbad ha

/-- Repeat the capped estimator and return the upper median of its estimates. -/
def estimate (x : Instance) (params : SamplerParameters) (repetitions : ℕ) : ProbComp ℚ :=
  median 0 <$> (List.range repetitions).mapM (fun _ => runCore x params)

/-- The global-cap sampler schedule for error `1 / p`, using internal rate tolerance
`1 / (p + 1)`. The block size uses the revised mixed-moment constant from Algorithm 4
of the December 2026 manuscript of Meel and de Colnet. The block count uses a binary
logarithm and is odd. -/
def cubicParameters (x : Instance) (p : ℕ) : SamplerParameters :=
  let states := 1 + x.length * x.states
  let batchSize := 128 * (x.length + 1) * (p + 1)^2
  let batches := 8 * Nat.clog 2 (16 * states) + 1
  ⟨batchSize, batches, 32 * batchSize * batches * states⟩

/-- The global sample budget times the quadratic cache cost per sample and the number of
outer repetitions has the cubic dependence on the state count. -/
theorem cubicParameters_scaledCap_le (x : Instance) (p t : ℕ)
    (hn : 0 < x.length) (hp : 0 < p) :
    (cubicParameters x p).sampleCap * x.states ^ 2 * (8 * t + 1) ≤
      33554432 * x.length ^ 2 * x.states ^ 3 * p ^ 2 *
        Nat.clog 2 (2 * x.length * x.states) * (t + 1) := by
  let n := x.length
  let m := x.states
  let s := 1 + n * m
  let l := Nat.clog 2 (2 * n * m)
  have hm : 0 < m := (Nat.zero_le _).trans_lt x.start.isLt
  have hn : 0 < n := hn
  have hnm : 0 < n * m := Nat.mul_pos hn hm
  have htwo : 1 < 2 * n * m := by rw [Nat.mul_assoc]; omega
  have hl : 0 < l := Nat.clog_pos Nat.one_lt_two htwo
  have hs : s ≤ 2 * n * m := by dsimp [s]; rw [Nat.mul_assoc]; omega
  have hlog : Nat.clog 2 (16 * s) ≤ l + 4 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    change 16 * s ≤ 2 ^ l * 16
    rw [Nat.mul_comm (2 ^ l)]
    exact Nat.mul_le_mul_left _ (hs.trans (Nat.le_pow_clog Nat.one_lt_two _))
  have hg : 8 * Nat.clog 2 (16 * s) + 1 ≤ 64 * l :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlog) _).trans (by omega)
  have hb : 128 * (n + 1) * (p + 1) ^ 2 ≤ 1024 * n * p ^ 2 := by
    calc
      _ ≤ 128 * (2 * n) * (2 * p) ^ 2 := by
        gcongr <;> omega
      _ = _ := by ring
  change 32 * (128 * (n + 1) * (p + 1) ^ 2) * (8 * Nat.clog 2 (16 * s) + 1) *
      s * m ^ 2 * (8 * t + 1) ≤ _
  calc
    _ ≤ 32 * (1024 * n * p ^ 2) * (64 * l) * (2 * n * m) * m ^ 2 * (8 * (t + 1)) := by
      gcongr
      omega
    _ = _ := by
      change _ = 33554432 * n ^ 2 * m ^ 3 * p ^ 2 * l * (t + 1)
      ring

-- The chosen batch size gives the required per-block factor for a normalized moment.
private theorem cubicBlockMomentFactor_le (x : Instance) (p : ℕ) (hp : 0 < p) :
    let sigma : ℚ := 1 / ((p : ℚ) + 1)
    4 * (x.length + 1) /
      ((1 - sigma) * sigma ^ 2 * ((cubicParameters x p).batchSize : ℚ)) ≤ 1 / 16 := by
  dsimp only
  unfold cubicParameters
  push_cast
  let u := (p : ℚ) + 1
  let n := (x.length : ℚ) + 1
  have hpQ : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hu : 0 < u := by dsimp [u]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  change 4 * n / ((1 - 1 / u) * (1 / u) ^ 2 * (128 * n * u ^ 2)) ≤ 1 / 16
  have hσ : 1 / u ≤ 1 / 2 := by
    exact (div_le_div_iff₀ hu (by norm_num : (0 : ℚ) < 2)).mpr (by dsimp [u]; linarith)
  have he : (1 - 1 / u) * (1 / u) ^ 2 * (128 * n * u ^ 2) = 128 * n * (1 - 1 / u) := by
    field_simp
  rw [he]
  have hpos : 0 < 1 - 1 / u := sub_pos.mpr (hσ.trans_lt (by norm_num))
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hσ hn.le]

open scoped ENNReal in
-- Summing over majorities still leaves enough confidence to union-bound over the unrolling.
private theorem cubicBlockTail_le (x : Instance) (p : ℕ) :
    let gamma := (cubicParameters x p).batches
    (2 : ℝ≥0∞) ^ gamma * (1 / 16) ^ (gamma / 2 + 1) ≤
      1 / (16 * ((1 : ℝ≥0∞) + (x.length : ℝ≥0∞) * x.states)) := by
  let s := 1 + x.length * x.states
  let h := Nat.clog 2 (16 * s)
  let gamma := 8 * h + 1
  change (2 : ℝ≥0∞) ^ gamma * (1 / 16) ^ (gamma / 2 + 1) ≤ 1 / _
  have ht : gamma / 2 + 1 = 4 * h + 1 := by dsimp [gamma]; omega
  rw [ht, show (1 / 16 : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ 4)⁻¹ by norm_num,
    ← ENNReal.inv_pow, ← pow_mul, ← div_eq_mul_inv]
  let d := (16 : ℝ≥0∞) * (1 + (x.length : ℝ≥0∞) * x.states)
  change (2 : ℝ≥0∞) ^ gamma / 2 ^ (4 * (4 * h + 1)) ≤ 1 / d
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (by finiteness))]
  have hcap : d ≤ (2 : ℝ≥0∞) ^ h := by
    have hnat : 16 * s ≤ 2 ^ h := Nat.le_pow_clog Nat.one_lt_two (16 * s)
    simpa only [d, s, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow] using
      (show (↑(16 * s) : ℝ≥0∞) ≤ ↑(2 ^ h) by exact_mod_cast hnat)
  have hpow : gamma ≤ 4 * (4 * h + 1) - h := by dsimp [gamma]; omega
  refine (pow_le_pow_right' (by norm_num) hpow).trans ?_
  have hsplit : 4 * (4 * h + 1) = h + (4 * (4 * h + 1) - h) := by omega
  generalize 4 * (4 * h + 1) - h = k at hsplit ⊢
  rw [hsplit, pow_add, one_div, ← mul_assoc]
  have hone : (1 : ℝ≥0∞) ≤ d⁻¹ * 2 ^ h := calc
    _ = d⁻¹ * d := (ENNReal.inv_mul_cancel (a := d) (by positivity) (by finiteness)).symm
    _ ≤ _ := by gcongr
  exact le_mul_of_one_le_left (by positivity) hone

open scoped ENNReal BigOperators in
private noncomputable def blockDeviation {x : Instance} (params : SamplerParameters) (p count : ℕ)
    (b : Fin params.batches) (proposal : StateProposal x) : ℝ :=
  let samples := blockTotal params (fun r => (proposal.staged[r]?.getD []).length) b.val
  let estimate := (samples : ℝ) / ((params.batchSize : ℝ) * (proposal.prior.value : ℝ))
  (estimate - count) / ((count : ℝ) / (2 * (p + 1)))

private theorem one_le_abs_blockDeviation_of_bad {x : Instance} (params : SamplerParameters)
    (p count : ℕ) (hc : 0 < count) (b : Fin params.batches) (proposal : StateProposal x) :
    let samples := blockTotal params (fun r => (proposal.staged[r]?.getD []).length) b.val
    let score := (samples : ℚ) / ((params.batchSize : ℚ) * proposal.prior.value)
    let tol := (1 / (2 * (p + 1)) : ℚ)
    (score < (1 - tol) * count ∨ (1 + tol) * count < score) →
      1 ≤ |blockDeviation params p count b proposal| := by
  dsimp only [blockDeviation]
  let score := (blockTotal params (fun r => (proposal.staged[r]?.getD []).length) b.val : ℚ) /
    ((params.batchSize : ℚ) * proposal.prior.value)
  let c := (count : ℝ) / (2 * ((p : ℝ) + 1))
  have hcp : (0 : ℝ) < count := by exact_mod_cast hc
  have hc' : 0 < c := by dsimp [c]; positivity
  intro hout
  have hscore : (score : ℝ) =
      (blockTotal params (fun r => (proposal.staged[r]?.getD []).length) b.val : ℝ) /
        ((params.batchSize : ℝ) * (proposal.prior.value : ℝ)) := by
    simp [score]
  rw [← hscore]
  change 1 ≤ |((score : ℝ) - count) / c|
  rw [abs_div, abs_of_pos hc', le_div_iff₀ hc', one_mul]
  have hshift : (1 / (2 * ((p : ℝ) + 1))) * count = c := by
    dsimp [c]
    rw [one_div_mul_eq_div]
  apply le_abs.mpr
  rcases hout with hlo | hhi
  · change score < (1 - 1 / (2 * ((p : ℚ) + 1))) * count at hlo
    have hm : (score : ℝ) < (↑((1 - 1 / (2 * ((p : ℚ) + 1))) * count : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hlo
    push_cast at hm
    right
    nlinarith only [hm, hshift]
  · change (1 + 1 / (2 * ((p : ℚ) + 1))) * count < score at hhi
    have hm : (↑((1 + 1 / (2 * ((p : ℚ) + 1))) * count : ℚ) : ℝ) < (score : ℝ) :=
      Rat.cast_lt.mpr hhi
    push_cast at hm
    left
    nlinarith only [hm, hshift]

private def correctedTracePrefix (x : Instance) (p depth : ℕ) : ProbComp (ObservedSamples x) :=
  observedPrefix x (cubicParameters x p) p depth true

private def correctedProposal (x : Instance) (p depth : ℕ) (q : Fin x.states) :
    ProbComp (StateProposal x) := do
  let history ← correctedTracePrefix x p depth
  proposeState x (cubicParameters x p) (prepareLayer history.core.rows) depth q (fun _ => true)

open Classical in
open scoped ENNReal BigOperators in
-- Discharge the rate test from the mixed moment of the actual staged block estimates.
private theorem correctedProposal_error_le_of_mixedMoment (x : Instance) (p depth : ℕ)
    (q : Fin x.states) (hp : 0 < p) (hc : 0 < (x.wordsAt (depth + 1) q).card)
    (hMom :
      let params := cubicParameters x p
      let count := (x.wordsAt (depth + 1) q).card
      let law := ProbComp.eval (correctedProposal x p depth q)
      ∀ blocks : Finset (Fin params.batches), blocks.card = params.batches / 2 + 1 →
        (∑' ω, law ω * ∏ b ∈ blocks, ENNReal.ofReal (blockDeviation params p count b ω ^ 2)) ≤
          (1 / 16 : ℝ≥0∞) ^ (params.batches / 2 + 1)) :
    (ProbComp.eval (correctedProposal x p depth q)).toOuterMeasure
      {proposal | inRateRange p (x.wordsAt (depth + 1) q).card proposal.proposed = false} ≤
      1 / (16 * ((1 : ℝ≥0∞) + (x.length : ℝ≥0∞) * x.states)) := by
  let params := cubicParameters x p
  let count := (x.wordsAt (depth + 1) q).card
  let law := ProbComp.eval (correctedProposal x p depth q)
  let k := params.batches / 2
  let dev := blockDeviation (x := x) params p count
  have hb : 0 < params.batchSize := by
    change 0 < 128 * (x.length + 1) * (p + 1)^2
    positivity
  have hk : params.batches = 2 * k + 1 := by
    change 8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1 =
      2 * ((8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1) / 2) + 1
    omega
  have htail := manyLargeDeviations_le_of_mixedMoment law dev (k + 1) hMom
  rw [Fintype.card_fin] at htail
  refine (PMF.toOuterMeasure_mono (p := law)
    (t := {proposal | k + 1 ≤ (Finset.univ.filter fun b => 1 ≤ |dev b proposal|).card}) ?_).trans
    (htail.trans (cubicBlockTail_le x p))
  intro proposal h
  have hs : proposal ∈ law.support := h.2
  have hbad : inRateRange p count proposal.proposed = false := h.1
  simp only [law, correctedProposal, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
  obtain ⟨history, hhistory, hlocal⟩ := hs
  let prepared := prepareLayer history.core.rows
  have hprior : proposal.prior =
      predecessorRate x depth q (fun i => (prepared[i.val]?.getD emptySamples).rate) :=
    (support_proposeState_rate x params prepared depth q _ hlocal).1
  have hf : (floorRate p count hp hc).value ≤ proposal.prior.value := by
    rw [hprior]
    apply predecessorRate_ge_floor x depth p q _ hp hc
    intro i hi
    rw [prepareLayer_rate]
    exact trace_floor x params p depth hp hhistory i hi
  have hrecipe : proposal = proposeRate params proposal.prior proposal.staged := by
    simp only [proposeState, ProbComp.eval_map, PMF.mem_support_map_iff] at hlocal
    obtain ⟨array, _, rfl⟩ := hlocal
    rfl
  have hrate : proposal.proposed = (proposeRate params proposal.prior proposal.staged).proposed :=
    congrArg StateProposal.proposed hrecipe
  rw [hrate] at hbad
  have hmany := proposeRate_failed_manyBad params proposal.prior proposal.staged hp hc hb hk hf hbad
  dsimp only at hmany
  rw [batchTotals, List.countP_ofFn] at hmany
  refine hmany.trans (Finset.card_le_card ?_)
  intro b hb'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hb' ⊢
  exact one_le_abs_blockDeviation_of_bad params p count hc b proposal hb'

section
open scoped ENNReal BigOperators

private theorem expect_finset_sum {α ι : Type} (program : ProbComp α) (s : Finset ι)
    (value : ι → α → ℝ≥0∞) :
    ProbComp.expect program (fun a => ∑ i ∈ s, value i a) =
      ∑ i ∈ s, ProbComp.expect program (value i) := by
  simp only [ProbComp.expect, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]

private def failureIndicator {x : Instance} (current : ObservedSamples x) : ℝ≥0∞ :=
  if current.failed then 1 else 0

private noncomputable def localProposalError (x : Instance) (params : SamplerParameters)
    (p depth : ℕ) (prepared : Array (StateSamples (Extension x))) (q : Fin x.states) : ℝ≥0∞ :=
  (ProbComp.eval (proposeState x params prepared depth q (fun _ => true))).toOuterMeasure
    {proposal | inRateRange p (x.wordsAt (depth + 1) q).card proposal.proposed = false}

private theorem observeStep_failure_le (x : Instance) (params : SamplerParameters)
    (prepared : Array (StateSamples (Extension x))) (p depth : ℕ) (correct : Bool)
    (current : ObservedSamples x) (q : Fin x.states) :
    ProbComp.expect (observeStep x params prepared p depth correct current q) failureIndicator ≤
      failureIndicator current + localProposalError x params p depth prepared q := by
  let staged := proposeState x params prepared depth q (fun _ => true)
  let bad (proposal : StateProposal x) :=
    inRateRange p (x.wordsAt (depth + 1) q).card proposal.proposed = false
  let flag (proposal : StateProposal x) : ℝ≥0∞ := if bad proposal then 1 else 0
  have he : ProbComp.expect staged flag = localProposalError x params p depth prepared q := by
    simp only [ProbComp.expect, localProposalError, PMF.toOuterMeasure_apply, staged, flag, bad,
      Set.indicator, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
    refine tsum_congr fun proposal => ?_
    by_cases h : bad proposal <;> simp [bad] at h <;> simp [h]
  simp only [observeStep, ProbComp.expect_bind, ProbComp.expect_pure, failureIndicator,
]
  conv_rhs => rw [← he, ← ProbComp.expect_const staged (if current.failed then 1 else 0),
    ← ProbComp.expect_add]
  apply ProbComp.expect_mono
  intro proposal
  dsimp only [flag, bad]
  cases current.failed <;>
    cases inRateRange p (x.wordsAt (depth + 1) q).card proposal.proposed <;> simp

private theorem observeRows_failure_le (x : Instance) (params : SamplerParameters)
    (prepared : Array (StateSamples (Extension x))) (p depth : ℕ)
    (states : List (Fin x.states)) (current : ObservedSamples x) :
    ProbComp.expect (states.foldlM (observeStep x params prepared p depth true) current)
        failureIndicator ≤
      failureIndicator current +
        (states.map (localProposalError x params p depth prepared)).sum := by
  induction states generalizing current with
  | nil => simp
  | cons q states ih =>
    rw [List.foldlM_cons, ProbComp.expect_bind]
    refine (ProbComp.expect_mono fun next => ih next).trans ?_
    rw [ProbComp.expect_add, ProbComp.expect_const, List.map_cons, List.sum_cons, ← add_assoc]
    exact add_le_add_left (observeStep_failure_le x params prepared p depth true current q) _

private theorem correctedTrace_successor (x : Instance) (p depth : ℕ) :
    correctedTracePrefix x p (depth + 1) = correctedTracePrefix x p depth >>=
      (observeLayer x (cubicParameters x p) p true · depth) :=
  observedPrefix_succ x (cubicParameters x p) p depth true

private theorem correctedTrace_failure_le (x : Instance) (p depth : ℕ) (bound : ℝ≥0∞)
    (h : ∀ i < depth, ∀ q : Fin x.states,
      (ProbComp.eval (correctedProposal x p i q)).toOuterMeasure
        {proposal | inRateRange p (x.wordsAt (i + 1) q).card proposal.proposed = false} ≤ bound) :
    ProbComp.expect (correctedTracePrefix x p depth) failureIndicator ≤
      (depth : ℝ≥0∞) * x.states * bound := by
  induction depth with
  | zero => simp [correctedTracePrefix, observedPrefix, failureIndicator]
  | succ depth ih =>
    let params := cubicParameters x p
    let history := correctedTracePrefix x p depth
    let vote (current : ObservedSamples x) (q : Fin x.states) :=
      localProposalError x params p depth (prepareLayer current.core.rows) q
    have hmean (q : Fin x.states) : ProbComp.expect history (fun current => vote current q) ≤
        bound := by
      have hh := h depth (Nat.lt_succ_self _) q
      simpa only [correctedProposal, ProbComp.eval_bind, PMF.toOuterMeasure_bind_apply,
        ProbComp.expect, vote, correctedTracePrefix, localProposalError, params, history] using hh
    rw [correctedTrace_successor, ProbComp.expect_bind]
    have hlocal (current : ObservedSamples x) :
        ProbComp.expect (observeLayer x params p true current depth) failureIndicator ≤
          failureIndicator current + ∑ q, vote current q := by
      simpa only [observeLayer, vote, ← List.ofFn_id, List.map_ofFn, List.sum_ofFn,
        id_eq, Function.comp_def, failureIndicator] using
        observeRows_failure_le x params (prepareLayer current.core.rows) p depth
          (List.finRange x.states) ⟨⟨#[], current.core.total⟩, current.failed⟩
    refine (ProbComp.expect_mono hlocal).trans ?_
    rw [ProbComp.expect_add]
    rw [expect_finset_sum]
    calc
      _ ≤ (depth : ℝ≥0∞) * x.states * bound + ∑ _q : Fin x.states, bound :=
        add_le_add (ih fun i hi => h i (hi.trans (Nat.lt_succ_self _)))
          (Finset.sum_le_sum fun q _ => hmean q)
      _ = _ := by simp [Nat.cast_succ, add_mul, nsmul_eq_mul]

-- The corrected run's failure event is the union of its proposal errors across the unrolling.
private theorem runObserved_failed_le_of_mixedMoment (x : Instance) (p : ℕ) (hp : 0 < p)
    (hMom :
      let params := cubicParameters x p
      ∀ depth < x.length, ∀ q : Fin x.states, 0 < (x.wordsAt (depth + 1) q).card →
        let count := (x.wordsAt (depth + 1) q).card
        let law := ProbComp.eval (correctedProposal x p depth q)
        ∀ blocks : Finset (Fin params.batches), blocks.card = params.batches / 2 + 1 →
          (∑' ω, law ω * ∏ b ∈ blocks, ENNReal.ofReal (blockDeviation params p count b ω ^ 2)) ≤
            (1 / 16 : ℝ≥0∞) ^ (params.batches / 2 + 1)) :
    ((ProbComp.eval (runObserved x (cubicParameters x p) p true)).map ObservedResult.failed)
      true ≤ 1 / 16 := by
  let bound := 1 / (16 * ((1 : ℝ≥0∞) + (x.length : ℝ≥0∞) * x.states))
  have hprob :
      ((ProbComp.eval (runObserved x (cubicParameters x p) p true)).map ObservedResult.failed)
        true = ProbComp.expect (correctedTracePrefix x p x.length) failureIndicator := by
    simp only [runObserved, rateTrace, correctedTracePrefix, ProbComp.eval_map, PMF.map_comp,
      PMF.map_apply, Function.comp_def, ProbComp.expect]
    refine tsum_congr fun current => ?_
    cases h : current.failed <;> simp [h, failureIndicator]
  rw [hprob]
  refine (correctedTrace_failure_le x p x.length bound ?_).trans ?_
  · intro depth hd q
    by_cases hc : 0 < (x.wordsAt (depth + 1) q).card
    · exact correctedProposal_error_le_of_mixedMoment x p depth q hp hc (hMom depth hd q hc)
    · have hzero : (x.wordsAt (depth + 1) q).card = 0 := Nat.eq_zero_of_not_pos hc
      simp [inRateRange, hzero, bound]
  let z := (x.length : ℝ≥0∞) * x.states
  change z * (1 / (16 * (1 + z))) ≤ 1 / 16
  rw [one_div, ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl (by positivity))
    (Or.inl (by finiteness)), one_div, ← mul_assoc, mul_comm (16 : ℝ≥0∞)⁻¹,
    ENNReal.mul_inv_cancel (a := 16) (by positivity) (by finiteness), one_mul]
  exact le_add_self

end

/-- Run the global-cap sampler at inverse error `p` and confidence parameter `t`,
with target failure probability `2⁻ᵗ`. The output is the upper median of independent cores. -/
def estimateCapped (x : Instance) (p t : ℕ) : ProbComp ℚ :=
  estimate x (cubicParameters x p) (8 * t + 1)

open Classical in
open scoped ENNReal in
/-- The confidence amplification step for the capped sampler. A single-run error at most
`1 / 8` gives error at most `2⁻ᵗ` after taking the median of `8 * t + 1` independent runs. -/
theorem estimate_error_le_of_core_error (x : Instance) (params : SamplerParameters)
    (lo hi : ℚ) (t : ℕ)
    (hcore : (ProbComp.eval (runCore x params)).toOuterMeasure (Set.Icc lo hi)ᶜ ≤ 1 / 8) :
    (ProbComp.eval (estimate x params (8 * t + 1))).toOuterMeasure (Set.Icc lo hi)ᶜ ≤
      (1 / 2 : ℝ≥0∞) ^ t := by
  let law := ProbComp.eval (runCore x params)
  let bad := (Set.Icc lo hi)ᶜ
  let many : Set (Fin (8 * t + 1) → ℚ) :=
    {values | 4 * t + 1 ≤ (@Finset.filter _ (fun i => values i ∈ bad)
      (Classical.decPred _) Finset.univ).card}
  rw [estimate, ProbComp.eval_map, ProbComp.eval_mapM_range, PMF.map_comp,
    Probability.PMF.piFin_const, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono (μ := (Probability.PMF.iid law (8 * t + 1)).toOuterMeasure)
    (t := many) ?_).trans ?_
  · intro values hout
    have hbad := manyBad_of_median_outside (0 : ℚ) lo hi id monotone_id (4 * t) (List.ofFn values)
      (by rw [List.length_ofFn]; omega) hout
    simp only [id_eq, List.countP_ofFn] at hbad
    have hfilter : @Finset.filter _ (fun i => values i ∈ bad)
        (Classical.decPred _) Finset.univ =
        Finset.univ.filter (fun i => decide (values i < lo ∨ hi < values i) = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, Set.mem_compl_iff,
        Set.mem_Icc, decide_eq_true_eq, not_and_or, not_le]
    simpa only [many, Set.mem_ofPred_eq, hfilter] using hbad
  refine (manyBad_iid_le law bad (8 * t + 1) (4 * t + 1) hcore).trans ?_
  rw [show (1 / 8 : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ 3)⁻¹ by norm_num,
    ← ENNReal.inv_pow, ← pow_mul, ← div_eq_mul_inv]
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (by finiteness))]
  rw [show (1 / 2 : ℝ≥0∞) = 2⁻¹ by simp, ← ENNReal.inv_pow,
    show 3 * (4 * t + 1) = t + (11 * t + 3) by omega,
    pow_add (2 : ℝ≥0∞) t (11 * t + 3), ← mul_assoc,
    mul_comm ((2 : ℝ≥0∞) ^ t)⁻¹ ((2 : ℝ≥0∞) ^ t),
    ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞) ^ t) (by positivity) (by finiteness), one_mul]
  exact pow_le_pow_right' (by norm_num) (by omega)

private def clip {α : Type} (cap used : ℕ) (samples : List α) : List α × ℕ :=
  if used + samples.length < cap then (samples, used + samples.length) else ([], cap)

private def clippedLayer (x : Instance) (params : SamplerParameters)
    (prev : Array (StateSamples (PrefixSample x))) (used : Array ℕ) (depth : ℕ) :
    ProbComp (Array (StateSamples (PrefixSample x)) × Array ℕ) :=
  let prepared := prepareLayer prev
  (List.finRange x.states).foldlM (fun (rows, totals) j => do
    let active := fun r => decide (totals[r]?.getD params.sampleCap < params.sampleCap)
    let next ← sampleState x params prepared depth j active
    let kept := next.replicas.mapIdx fun r ws =>
      clip params.sampleCap (totals[r]?.getD params.sampleCap) ws
    pure (rows.push ⟨next.rate, kept.map Prod.fst⟩, kept.map Prod.snd)) (#[], used)

/-- Replace the global abort by permanently discarding each replica at its own cumulative cap.
Discarded replicas contribute empty lists to later batch totals. -/
def runClippedCore (x : Instance) (params : SamplerParameters) : ProbComp ℚ := do
  if params.sampleCap ≤ 1 || !x.reachableAtLength x.length x.accept then return 0
  let count := params.batchSize * params.batches
  let initial := ((initialSamples x count).rows, Array.replicate count 1)
  let (rows, _) ← (List.range x.length).foldlM
    (fun (rows, totals) depth => clippedLayer x params rows totals depth) initial
  return (rows[x.accept.val]?.getD emptySamples).rate.value⁻¹

/-- Parameters for the finite-history analysis with inverse relative error `p`.
The batch count allows a union bound over all possible prior rates.
The accuracy analysis for these parameters is tracked in cslib-frontier #9669. -/
def clippedParameters (x : Instance) (p : ℕ) : SamplerParameters :=
  let stateCount := 1 + x.length * x.states
  let batchSize := 64 * (x.length + 1) * (p + 1)^2
  let cap := 16 * batchSize * stateCount
  let branches := 2 * batchSize * cap + 1
  ⟨batchSize, 8 * (Nat.clog 2 (16 * stateCount) + stateCount * Nat.clog 2 branches) + 1, cap⟩

/-- Run the clipped core on independent repetitions and take their upper median. -/
def estimateClipped (x : Instance) (p t : ℕ) : ProbComp ℚ :=
  median 0 <$> (List.range (8 * t + 1)).mapM (fun _ => runClippedCore x (clippedParameters x p))

/-! ## Word contributions along the unrolling -/

private theorem StateProposal.finish_sublist_staged {x : Instance} (proposal : StateProposal x)
    (rate : Rate) {row : StateSamples (PrefixSample x)}
    (hs : row ∈ (ProbComp.eval (proposal.finish rate)).support) (r : ℕ) :
    (row.replicas[r]?.getD []).Sublist (proposal.staged[r]?.getD []) := by
  rw [StateProposal.eval_finish, PMF.mem_support_map_iff] at hs
  obtain ⟨replicas, hs, rfl⟩ := hs
  by_cases hr : r < proposal.staged.size
  · let i : Fin proposal.staged.size := ⟨r, hr⟩
    change ((List.ofFn replicas).toArray[i.val]?.getD []).Sublist _
    rw [getD_toArray_ofFn replicas i []]
    have hnorm := (Probability.PMF.mem_support_piFin_iff _ _).mp hs i
    have hsub := normalize_sublist _ _ hnorm
    rw [List.map_map] at hsub
    change (replicas i).Sublist (proposal.staged[i.val].map id) at hsub
    simpa only [List.map_id, Array.getElem?_eq_getElem hr, Option.getD_some] using hsub
  · have hnone : (List.ofFn replicas).toArray[r]? = none := by
      rw [← Array.getElem?_toList, List.toList_toArray, List.getElem?_ofFn, dite_eq_right hr]
    change ((List.ofFn replicas).toArray[r]?.getD []).Sublist _
    simp only [hnone, Option.getD_none, List.nil_sublist]

private theorem proposeState_sublist_candidates {x : Instance} (params : SamplerParameters)
    (prev : Array (StateSamples (Extension x))) (depth : ℕ) (j : Fin x.states)
    (active : ℕ → Bool) {proposal : StateProposal x}
    (hs : proposal ∈ (ProbComp.eval (proposeState x params prev depth j active)).support)
    (r : ℕ) :
    (proposal.staged[r]?.getD []).Sublist ((candidates x j prev r).map Prod.fst) := by
  rw [eval_proposeState, PMF.mem_support_map_iff] at hs
  obtain ⟨replicas, hs, rfl⟩ := hs
  by_cases hr : r < params.batchSize * params.batches
  · let i : Fin (params.batchSize * params.batches) := ⟨r, hr⟩
    change ((List.ofFn replicas).toArray[i.val]?.getD []).Sublist _
    rw [getD_toArray_ofFn replicas i []]
    have hnorm := (Probability.PMF.mem_support_piFin_iff _ _).mp hs i
    by_cases ha : active r = true
    · simp only [stageReplica, show i.val = r from rfl, ite_eq_left ha] at hnorm
      exact normalize_sublist _ _ hnorm
    · simp only [stageReplica, show i.val = r from rfl, ite_eq_right ha, ProbComp.eval_pure,
        PMF.support_pure, Set.mem_singleton_iff] at hnorm
      simp [hnorm]
  · change ((List.ofFn replicas).toArray[r]?.getD []).Sublist _
    have hnone : (List.ofFn replicas).toArray[r]? = none := by
      rw [← Array.getElem?_toList, List.toList_toArray, List.getElem?_ofFn, dite_eq_right hr]
    change ((List.ofFn replicas).toArray[r]?.getD []).Sublist _
    simp only [hnone, Option.getD_none, List.nil_sublist]

private theorem StateProposal.finish_mem_staged {x : Instance} (proposal : StateProposal x)
    (rate : Rate) {row : StateSamples (PrefixSample x)}
    (hs : row ∈ (ProbComp.eval (proposal.finish rate)).support)
    (r : ℕ) {sample : PrefixSample x}
    (hm : sample ∈ row.replicas[r]?.getD []) :
    sample ∈ proposal.staged[r]?.getD [] :=
  (proposal.finish_sublist_staged rate hs r).subset hm

private theorem proposeState_mem_candidate {x : Instance} (params : SamplerParameters)
    (prev : Array (StateSamples (Extension x))) (depth : ℕ) (j : Fin x.states)
    (active : ℕ → Bool) {proposal : StateProposal x}
    (hs : proposal ∈ (ProbComp.eval (proposeState x params prev depth j active)).support)
    (r : ℕ) {sample : PrefixSample x} (hm : sample ∈ proposal.staged[r]?.getD []) :
    ∃ prior, (sample, prior) ∈ candidates x j prev r := by
  obtain ⟨entry, hentry, rfl⟩ :=
    List.mem_map.mp ((proposeState_sublist_candidates params prev depth j active hs r).subset hm)
  exact ⟨entry.2, hentry⟩

private theorem finish_sample_valid {x : Instance} (params : SamplerParameters)
    (prev : Array (StateSamples (PrefixSample x))) (depth : ℕ) (j : Fin x.states)
    (active : ℕ → Bool) {proposal : StateProposal x} {rate : Rate}
    (hp : proposal ∈ (ProbComp.eval
      (proposeState x params (prepareLayer prev) depth j active)).support)
    {row : StateSamples (PrefixSample x)}
    (hs : row ∈ (ProbComp.eval (proposal.finish rate)).support)
    (hdepth : ∀ (i : Fin x.states) (r : ℕ) (word : PrefixSample x),
      word ∈ ((prev[i.val]?.getD emptySamples).replicas[r]?.getD []) → word.word.length = depth)
    (r : ℕ) {sample : PrefixSample x} (hm : sample ∈ row.replicas[r]?.getD []) :
    sample.word.length = depth + 1 ∧ x.reachable sample.word j = true := by
  obtain ⟨prior, hentry⟩ := proposeState_mem_candidate params _ depth j active hp r
    (proposal.finish_mem_staged rate hs r hm)
  obtain ⟨i, parent, hparent, b, hchoice, he⟩ := (mem_candidates j prev r).mp hentry
  have he' : sample = (parent.extend b).sample := congrArg Prod.fst he
  subst sample
  change (parent.word ++ [b]).length = depth + 1 ∧ x.reachable (parent.word ++ [b]) j = true
  simp [hdepth i r parent hparent, Instance.reachable_append, hchoice]

private def ValidBanks (x : Instance) (depth : ℕ)
    (rows : Array (StateSamples (PrefixSample x))) : Prop :=
  ∀ (q : Fin x.states) (r : ℕ) (sample : PrefixSample x),
    sample ∈ ((rows[q.val]?.getD emptySamples).replicas[r]?.getD []) →
      sample.word.length = depth ∧ x.reachable sample.word q = true

private theorem observeRows_samples (x : Instance) (params : SamplerParameters)
    (rows : Array (StateSamples (PrefixSample x))) (p depth : ℕ) (correct : Bool)
    (hprev : ValidBanks x depth rows) (states : List (Fin x.states))
    {start final : ObservedSamples x}
    (hs : final ∈ (ProbComp.eval
      (states.foldlM (observeStep x params (prepareLayer rows) p depth correct) start)).support) :
    ∃ newRows, final.core.rows.toList = start.core.rows.toList ++ newRows ∧
      List.Forall₂ (fun q row => ∀ (r : ℕ) (sample : PrefixSample x),
        sample ∈ (row.replicas[r]?.getD []) →
          sample.word.length = depth + 1 ∧ x.reachable sample.word q = true)
        states newRows := by
  induction states generalizing start with
  | nil =>
    simp only [List.foldlM_nil, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hs
    subst final
    exact ⟨[], (List.append_nil _).symm, .nil⟩
  | cons q states ih =>
    simp only [List.foldlM_cons, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
    obtain ⟨next, hnext, htail⟩ := hs
    simp only [observeStep, ProbComp.eval_bind, PMF.mem_support_bind_iff,
      ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hnext
    obtain ⟨proposal, hproposal, row, hrow, rfl⟩ := hnext
    obtain ⟨tail, hrows, hvalid⟩ := ih htail
    refine ⟨row :: tail, ?_, .cons (fun r sample hm => ?_) hvalid⟩
    · simpa only [CoreSamples.append, Array.toList_push, List.append_assoc,
        List.singleton_append] using hrows
    · exact finish_sample_valid params rows depth q _ hproposal hrow
        (fun i r w hh => (hprev i r w hh).1) r hm

private theorem observeLayer_samples (x : Instance) (params : SamplerParameters) (p depth : ℕ)
    (correct : Bool) {start final : ObservedSamples x}
    (hs : final ∈ (ProbComp.eval (observeLayer x params p correct start depth)).support)
    (hprev : ValidBanks x depth start.core.rows) :
    ValidBanks x (depth + 1) final.core.rows := by
  obtain ⟨rows, hrows, hvalid⟩ :=
    observeRows_samples x params start.core.rows p depth correct hprev (List.finRange x.states)
      (by simpa only [observeLayer] using hs)
  simp only [List.nil_append] at hrows
  intro q r sample hm
  have hidx : q.val < (List.finRange x.states).length := by simp
  have hidx' : q.val < rows.length := hvalid.length_eq ▸ hidx
  have hget : final.core.rows[q.val]? = some rows[q.val] := by
    rw [← Array.getElem?_toList, hrows, List.getElem?_eq_getElem hidx']
  rw [hget, Option.getD_some] at hm
  have hh := hvalid.get hidx hidx'
  simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at hh
  exact hh r sample hm

private theorem initialSamples_valid (x : Instance) (count : ℕ) :
    ValidBanks x 0 (initialSamples x count).rows := by
  intro q r sample hm
  have hq : q.val < (List.finRange x.states).toArray.size := by simp
  have hget : (List.finRange x.states).toArray[q.val]? = some q := by
    rw [Array.getElem?_eq_getElem hq]
    simp
  simp only [initialSamples, Array.getElem?_map, hget, Option.map_some, Option.getD_some,
    Array.getElem?_replicate] at hm
  by_cases hr : r < count
  · rw [ite_eq_left hr, Option.getD_some] at hm
    by_cases hq : q = x.start
    · rw [ite_eq_left hq, List.mem_singleton] at hm
      subst sample
      simp [PrefixSample.initial, Instance.reachable, hq]
    · simp [hq] at hm
  · simp [hr] at hm

private theorem observePrefix_samples (x : Instance) (params : SamplerParameters) (p depth : ℕ)
    (correct : Bool) {trace : ObservedSamples x}
    (hs : trace ∈ (ProbComp.eval ((List.range depth).foldlM
      (observeLayer x params p correct)
      ⟨initialSamples x (params.batchSize * params.batches), false⟩)).support) :
    ValidBanks x depth trace.core.rows := by
  induction depth generalizing trace with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hs
    subst trace
    exact initialSamples_valid x _
  | succ depth ih =>
    rw [List.range_succ] at hs
    simp only [List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure,
      ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
    obtain ⟨prev, hprev, hstep⟩ := hs
    exact observeLayer_samples x params p depth correct hstep (ih hprev)

-- Every occurrence of a particular child word comes from its canonical parent bank.
private theorem matching_candidates {x : Instance} (j i : Fin x.states) (word : List Bool)
    (b : Bool) (hc : x.predecessor (x.reachable word) b j = some i)
    (prev : Array (StateSamples (PrefixSample x))) (r : ℕ) :
    ((candidates x j (prepareLayer prev) r).filter (fun entry => entry.1.word == word ++ [b])) =
      (((prev[i.val]?.getD emptySamples).replicas[r]?.getD []).filter
        (fun parent => parent.word == word)).map (fun parent =>
          ((parent.extend b).sample, (prev[i.val]?.getD emptySamples).rate.value)) := by
  let bank (q : Fin x.states) := (prev[q.val]?.getD emptySamples).replicas[r]?.getD []
  let sourceRate (q : Fin x.states) := (prev[q.val]?.getD emptySamples).rate.value
  let pack (q : Fin x.states) (parent : PrefixSample x) (c : Bool) :=
    ((parent.extend c).sample, sourceRate q)
  let want (entry : PrefixSample x × ℚ) := entry.1.word == word ++ [b]
  let selected (q : Fin x.states) (e : Extension x) :=
    if e.witnesses[j.val] == some q then some (e.sample, sourceRate q) else none
  let entry (q : Fin x.states) (parent : PrefixSample x) (c : Bool) :=
    (selected q (parent.extend c)).filter want
  have he (q : Fin x.states) (parent : PrefixSample x) (c : Bool) :
      entry q parent c =
        if parent.word = word ∧ c = b ∧ q = i then some (pack q parent c) else none := by
    have happ : parent.word ++ [c] = word ++ [b] ↔ parent.word = word ∧ c = b := by
      constructor
      · intro hh
        obtain ⟨hl, hr⟩ := List.append_inj' hh (by simp)
        exact ⟨hl, List.cons.inj hr |>.1⟩
      · rintro ⟨hl, rfl⟩
        rw [hl]
    by_cases hw : parent.word = word ∧ c = b
    · obtain ⟨hw, rfl⟩ := hw
      have hhit : (parent.extend c).witnesses[j.val] = some i :=
        (PrefixSample.extend_witness parent c j).trans (hw.symm ▸ hc)
      by_cases hq : q = i
      · subst q
        dsimp only [entry, selected]
        rw [hhit]
        simp [want, hw, pack, PrefixSample.extend]
      · simp [entry, selected, hhit, hw, hq, Ne.symm hq]
    · have hnot : parent.word ++ [c] ≠ word ++ [b] := fun h => hw (happ.mp h)
      have hh : ¬(parent.word = word ∧ c = b ∧ q = i) := fun h => hw ⟨h.1, h.2.1⟩
      simp only [entry, ite_eq_right hh, selected]
      split
      · simp [want, PrefixSample.extend, hnot]
      · rfl
  have hbank (q : Fin x.states) :
      (((prepareLayer prev)[q.val]?.getD emptySamples).replicas[r]?.getD []) =
        (bank q).flatMap fun parent => [parent.extend false, parent.extend true] := by
    simp only [prepareLayer, Array.getElem?_map, bank]
    cases hs : prev[q.val]? with
    | none => rfl
    | some row =>
      simp only [Option.map_some, Option.getD_some, Array.getElem?_map]
      cases row.replicas[r]? <;> rfl
  have hpair (q : Fin x.states) (parent : PrefixSample x) :
      [parent.extend false, parent.extend true].filterMap (fun x => (selected q x).filter want) =
        if q = i ∧ parent.word = word then [pack q parent b] else [] := by
    change ([entry q parent false, entry q parent true]).reduceOption = _
    rw [he, he]
    by_cases hq : q = i <;> by_cases hw : parent.word = word <;> cases b <;> simp [hq, hw]
  let keep := ((bank i).filter (fun parent => parent.word == word)).map
    (fun parent => pack i parent b)
  have hpiece (q : Fin x.states) :
      ((((prepareLayer prev)[q.val]?.getD emptySamples).replicas[r]?.getD []).filterMap
        (selected q)).filter want = if q = i then keep else [] := by
    rw [hbank, List.filter_filterMap, List.filterMap_flatMap]
    simp_rw [hpair]
    by_cases hq : q = i
    · subst q
      simp only [ite_true, true_and, keep]
      induction bank i with
      | nil => rfl
      | cons parent parents ih =>
        rw [List.flatMap_cons, List.filter_cons]
        by_cases hp : parent.word = word <;> simp [hp, ih]
    · simp [hq]
  change ((candidates x j (prepareLayer prev) r).filter want) = keep
  have hall (items : List (Fin x.states)) (hn : items.Nodup) :
      (items.flatMap fun q => if q = i then keep else []) = if i ∈ items then keep else [] := by
    induction items with
    | nil => simp
    | cons hd tl ih =>
      rw [List.nodup_cons] at hn
      rw [List.flatMap_cons, ih hn.2]
      by_cases h : hd = i
      · subst hd
        simp [hn.1]
      · simp [h, Ne.symm h]
  simp only [candidates, List.filter_flatMap, prepareLayer_rate]
  change ((List.finRange x.states).flatMap fun q =>
    ((((prepareLayer prev)[q.val]?.getD emptySamples).replicas[r]?.getD []).filterMap
      (selected q)).filter want) = _
  simp [hpiece, hall _ (List.nodup_finRange _)]

open scoped ENNReal in
private def wordScore {x : Instance} (word : List Bool) (sample : PrefixSample x) : ℝ≥0∞ :=
  if sample.word == word then 1 else 0

open scoped ENNReal in
private theorem sum_map_filter {α : Type} (keep : α → Bool) (weight : α → ℝ≥0∞)
    (xs : List α) :
    (xs.map (fun x => if keep x then weight x else 0)).sum =
      ((xs.filter keep).map weight).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : keep x <;> simp [h, ih]

open scoped ENNReal in
private theorem expect_sampleState_word {x : Instance} (params : SamplerParameters)
    (prev : Array (StateSamples (PrefixSample x))) (depth : ℕ) (j i : Fin x.states)
    (r : Fin (params.batchSize * params.batches)) (word : List Bool) (b : Bool)
    (hc : x.predecessor (x.reachable word) b j = some i)
    (hdepth : ∀ (q : Fin x.states) (sample : PrefixSample x),
      sample ∈ (((prev[q.val]?.getD emptySamples).replicas)[r.val]?.getD []) →
        sample.word.length = depth) :
    ProbComp.expect (sampleState x params (prepareLayer prev) depth j)
        (replicaScore r.val (wordScore (word ++ [b]))) =
      replicaScore r.val (wordScore word) (prev[i.val]?.getD emptySamples) := by
  change ProbComp.expect (do
      let proposal ← proposeState x params (prepareLayer prev) depth j (fun _ => true)
      proposal.finish proposal.proposed) _ = _
  rw [expect_propose_finish_score x params prev depth j r _ StateProposal.proposed hdepth
    (fun proposal hs => (support_proposeState_rate x params (prepareLayer prev) depth j _ hs).2)]
  simp only [replicaScore, wordScore, div_eq_mul_inv,
    ← List.sum_map_mul_right, ite_mul, one_mul, zero_mul]
  rw [sum_map_filter, sum_map_filter, matching_candidates j i word b hc, List.map_map]
  rfl

private theorem observe_fold_rows {x : Instance}
    (rows : List (StateSamples (PrefixSample x) × Bool))
    (start : ObservedSamples x) :
    (rows.foldl (fun (current : ObservedSamples x) row =>
      ⟨current.core.append row.1, current.failed || row.2⟩) start).core.rows =
      start.core.rows ++ (rows.map Prod.fst).toArray := by
  induction rows generalizing start with
  | nil => simp
  | cons row rows ih =>
    rw [List.foldl_cons, ih]
    change start.core.rows.push row.1 ++ (rows.map Prod.fst).toArray =
      start.core.rows ++ (row.1 :: rows.map Prod.fst).toArray
    rw [Array.push_eq_append, Array.append_assoc]
    conv_rhs => rw [List.toArray_cons]

private theorem eval_observeLayer_state (x : Instance) (params : SamplerParameters) (p depth : ℕ)
    (start : ObservedSamples x) (q : Fin x.states) :
    (ProbComp.eval (observeLayer x params p false start depth)).map
      (fun final => final.core.rows[q.val]?.getD emptySamples) =
      ProbComp.eval (sampleState x params (prepareLayer start.core.rows) depth q) := by
  rw [eval_observeLayer_twoPhase, PMF.map_bind]
  dsimp only
  let first := fun q => proposeState x params (prepareLayer start.core.rows) depth q (fun _ => true)
  let second (q : Fin x.states) (proposal : StateProposal x) :=
    (fun row => (row, !inRateRange p (x.wordsAt (depth + 1) q).card proposal.proposed)) <$>
      proposal.finish proposal.proposed
  have hread (rows : Fin x.states → StateSamples (PrefixSample x) × Bool) :
      (((List.ofFn rows).foldl (fun (current : ObservedSamples x) row =>
        ⟨current.core.append row.1, current.failed || row.2⟩)
          ⟨⟨#[], start.core.total⟩, start.failed⟩).core.rows[q.val]?.getD emptySamples) =
        (rows q).1 := by
    rw [observe_fold_rows, Array.empty_append, List.map_ofFn]
    exact getD_toArray_ofFn (Prod.fst ∘ rows) q emptySamples
  simp only [PMF.map_comp, Function.comp_def, hread, Bool.false_eq_true, ite_false, bind_pure_comp]
  change ((Probability.PMF.piFin (fun j => ProbComp.eval (first j))).bind fun proposals =>
    (Probability.PMF.piFin (fun j => ProbComp.eval (second j (proposals j)))).map
      (fun rows => (rows q).1)) = _
  have hsecond (proposals : Fin x.states → StateProposal x) :
      (Probability.PMF.piFin (fun j => ProbComp.eval (second j (proposals j)))).map
        (fun rows => (rows q).1) =
        ProbComp.eval ((proposals q).finish (proposals q).proposed) := by
    change (Probability.PMF.piFin (fun j => ProbComp.eval (second j (proposals j)))).map
      (Prod.fst ∘ fun rows => rows q) = _
    rw [← PMF.map_comp, Probability.PMF.piFin_map_eval]
    dsimp only [second]
    rw [ProbComp.eval_map, PMF.map_comp]
    exact PMF.map_id _
  simp only [hsecond]
  change (Probability.PMF.piFin (fun j => ProbComp.eval (first j))).bind
    ((fun proposal => ProbComp.eval (proposal.finish proposal.proposed)) ∘ fun vs => vs q) = _
  rw [← PMF.bind_map, Probability.PMF.piFin_map_eval, sampleState, ProbComp.eval_bind]

section
open scoped ENNReal BigOperators

-- A word present in the state language has mean one after both normalized thinning phases.
private theorem observedPrefix_word_mean (x : Instance) (params : SamplerParameters) (p : ℕ)
    (word : List Bool) (q : Fin x.states) (r : Fin (params.batchSize * params.batches))
    (hword : x.reachable word q = true) :
    ProbComp.expect (observedPrefix x params p word.length false)
      (fun state => replicaScore r.val (wordScore word) (state.core.rows[q.val]?.getD emptySamples))
      = 1 := by
  induction word using List.reverseRecOn generalizing q with
  | nil =>
    have hstart : x.start = q := of_decide_eq_true hword
    have hq : q.val < (List.finRange x.states).toArray.size := by simp
    have hget : (List.finRange x.states).toArray[q.val]? = some q := by
      rw [Array.getElem?_eq_getElem hq]
      simp
    norm_num [observedPrefix, replicaScore, initialSamples, hget, r.isLt, hstart.symm,
      wordScore, PrefixSample.initial, Rate.one, Rate.value]
  | append_singleton word b ih =>
    rw [Instance.reachable_append] at hword
    cases hc : x.predecessor (x.reachable word) b q with
    | none => simp [hc] at hword
    | some i =>
      have hi := List.find?_some hc
      rw [Bool.and_eq_true] at hi
      simp only [List.length_append, List.length_singleton]
      rw [observedPrefix_succ, ProbComp.expect_bind]
      refine Eq.trans ?_ (ih i hi.1)
      refine ProbComp.expect_congr_on_support fun current hcur => ?_
      let f (row : StateSamples (PrefixSample x)) :=
        replicaScore r.val (wordScore (word ++ [b])) row
      have he :
          ProbComp.expect (observeLayer x params p false current word.length)
              (fun state => f (state.core.rows[q.val]?.getD emptySamples)) =
          ProbComp.expect (sampleState x params (prepareLayer current.core.rows) word.length q) f :=
        by
          rw [← ProbComp.expect_map]
          simp only [ProbComp.expect, ProbComp.eval_map, eval_observeLayer_state]
      rw [he]
      have hvalid : ValidBanks x word.length current.core.rows :=
        observePrefix_samples x params p word.length false
          (ProbComp.support_eval _ ▸ hcur)
      exact expect_sampleState_word params current.core.rows word.length q i r word b hc
        (fun j sample hsample => (hvalid j r.val sample hsample).1)

private theorem list_sum_finset_sum {α ι : Type} (items : List α) (s : Finset ι)
    (value : α → ι → ℝ≥0∞) :
    (items.map fun item => ∑ i ∈ s, value item i).sum =
      ∑ i ∈ s, (items.map fun item => value item i).sum := by
  induction items with
  | nil => simp
  | cons a items ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem weightedSize_eq_sum_words {x : Instance} {depth : ℕ}
    {rows : Array (StateSamples (PrefixSample x))} (hvalid : ValidBanks x depth rows)
    (q : Fin x.states) (r : ℕ) :
    replicaScore r (fun _ => 1) (rows[q.val]?.getD emptySamples) =
      ∑ w ∈ x.wordsAt depth q,
        replicaScore r (wordScore (List.ofFn w)) (rows[q.val]?.getD emptySamples) := by
  classical
  let bank := (rows[q.val]?.getD emptySamples).replicas[r]?.getD []
  simp only [replicaScore, div_eq_mul_inv, ← Finset.sum_mul, ← list_sum_finset_sum]
  refine congrArg (fun z : ℝ≥0∞ => z * _) ?_
  change (bank.map fun _ => (1 : ℝ≥0∞)).sum =
    (bank.map fun sample => ∑ w ∈ x.wordsAt depth q, wordScore (List.ofFn w) sample).sum
  congr 1
  apply List.map_congr_left
  intro sample hsample
  have hh := hvalid q r sample hsample
  obtain ⟨selected, hselected⟩ : ∃ w : Fin depth → Bool, List.ofFn w = sample.word := by
    have hlen := hh.1
    subst depth
    exact ⟨sample.word.get, List.ofFn_get _⟩
  have hmem : selected ∈ x.wordsAt depth q := by
    apply x.mem_wordsAt_iff.mpr
    rw [hselected]
    exact (x.reachable_iff _ _).mp hh.2
  rw [Finset.sum_eq_single_of_mem selected hmem]
  · simp [wordScore, hselected]
  · intro w hw hne
    have hbad : sample.word ≠ List.ofFn w := fun he =>
      hne (List.ofFn_injective (he.symm.trans hselected.symm))
    simp [wordScore, hbad]

private theorem observedPrefix_weightedSize_mean (x : Instance) (params : SamplerParameters)
    (p depth : ℕ) (q : Fin x.states) (r : Fin (params.batchSize * params.batches)) :
    ProbComp.expect (observedPrefix x params p depth false)
      (fun state => replicaScore r.val (fun _ => 1) (state.core.rows[q.val]?.getD emptySamples)) =
      (x.wordsAt depth q).card := by
  let program := observedPrefix x params p depth false
  let weight (w : Fin depth → Bool) (state : ObservedSamples x) :=
    replicaScore r.val (wordScore (List.ofFn w)) (state.core.rows[q.val]?.getD emptySamples)
  have he := ProbComp.expect_congr_on_support (m := program)
    (f := fun state => replicaScore r.val (fun _ => 1) (state.core.rows[q.val]?.getD emptySamples))
    (g := fun state => ∑ w ∈ x.wordsAt depth q, weight w state)
    (fun state hs => weightedSize_eq_sum_words
      (observePrefix_samples x params p depth false (ProbComp.support_eval _ ▸ hs)) q r.val)
  rw [he, expect_finset_sum]
  calc
    _ = ∑ _w ∈ x.wordsAt depth q, (1 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hr : x.reachable (List.ofFn w) q = true :=
        (x.reachable_iff _ _).mpr (x.mem_wordsAt_iff.mp hw)
      simpa only [weight, List.length_ofFn, program] using
        observedPrefix_word_mean x params p (List.ofFn w) q r hr
    _ = _ := by simp

/-! ## Expected sample budget -/

private def storedSize {x : Instance} (row : StateSamples (PrefixSample x)) : ℕ :=
  (row.replicas.toList.map List.length).sum

private theorem append_total {x : Instance} (current : CoreSamples x)
    (last : StateSamples (PrefixSample x)) :
    (current.append last).total = current.total + storedSize last := by
  change last.replicas.foldl _ _ = _
  rw [← Array.foldl_toList]
  unfold storedSize
  generalize last.replicas.toList = items
  generalize current.total = initial
  induction items generalizing initial with
  | nil => simp
  | cons batch batches ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.add_assoc]

private theorem observe_fold_total {x : Instance}
    (rows : List (StateSamples (PrefixSample x) × Bool)) (start : ObservedSamples x) :
    (rows.foldl (fun (current : ObservedSamples x) row =>
      ⟨current.core.append row.1, current.failed || row.2⟩) start).core.total =
      start.core.total + (rows.map (storedSize ∘ Prod.fst)).sum := by
  induction rows generalizing start with
  | nil => simp
  | cons row rows ih =>
    simp only [List.foldl_cons, ih, append_total, List.map_cons, List.sum_cons,
      Function.comp_apply, Nat.add_assoc]

private theorem storedSize_eq_sum {x : Instance} (params : SamplerParameters)
    (row : StateSamples (PrefixSample x))
    (hsize : row.replicas.size = params.batchSize * params.batches) :
    storedSize row =
      ∑ r : Fin (params.batchSize * params.batches), (row.replicas[r.val]?.getD []).length := by
  unfold storedSize
  rw [← List.ofFn_getElem (xs := row.replicas.toList), List.map_ofFn, List.sum_ofFn]
  have hlen : row.replicas.toList.length = params.batchSize * params.batches := by
    simpa only [Array.length_toList] using hsize
  refine Fintype.sum_equiv (finCongr hlen) _ _ ?_
  intro r
  simp only [Function.comp_def, finCongr_apply, Fin.val_cast]
  have hr : r.val < row.replicas.size := by simp
  simp only [Array.getElem?_eq_getElem hr, Option.getD_some, Array.getElem_toList]

private theorem observeLayer_total {x : Instance} (params : SamplerParameters) (p depth : ℕ)
    (correct : Bool) {start final : ObservedSamples x}
    (hs : final ∈ (ProbComp.eval (observeLayer x params p correct start depth)).support) :
    final.core.total = start.core.total +
      ∑ q : Fin x.states, ∑ r : Fin (params.batchSize * params.batches),
        (((final.core.rows[q.val]?.getD emptySamples).replicas[r.val]?.getD []).length) := by
  rw [eval_observeLayer_twoPhase, PMF.mem_support_bind_iff] at hs
  obtain ⟨proposals, hfirst, hrs⟩ := hs
  rw [PMF.mem_support_map_iff] at hrs
  obtain ⟨rows, hsecond, rfl⟩ := hrs
  rw [observe_fold_total, List.map_ofFn, List.sum_ofFn]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  have hprop := (Probability.PMF.mem_support_piFin_iff _ _).mp hfirst q
  rw [eval_proposeState, PMF.mem_support_map_iff] at hprop
  obtain ⟨staged, hstaged, hproposal⟩ := hprop
  have hsize₁ : (proposals q).staged.size = params.batchSize * params.batches := by
    rw [← hproposal]
    simp [proposeRate]
  have hrow := (Probability.PMF.mem_support_piFin_iff _ _).mp hsecond q
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
    PMF.support_pure, Set.mem_singleton_iff] at hrow
  obtain ⟨val, hv, hrows⟩ := hrow
  rw [StateProposal.eval_finish, PMF.mem_support_map_iff] at hv
  obtain ⟨result, _, rfl⟩ := hv
  have hsize₂ : (rows q).1.replicas.size = params.batchSize * params.batches := by
    simp [hrows, hsize₁]
  simp only [Function.comp_apply, observe_fold_rows, Array.empty_append, List.map_ofFn,
    getD_toArray_ofFn]
  exact storedSize_eq_sum params (rows q).1 hsize₂

private theorem goodRate_le_two_div {rate : Rate} {p count : ℕ} (hc : 0 < count)
    (h : inRateRange p count rate = true) :
    ENNReal.ofReal (rate.value : ℝ) ≤ (2 : ℝ≥0∞) / count := by
  have hhi : rate.num * ((p + 1) * count) ≤ (p + 2) * rate.den :=
    (of_decide_eq_true (by simpa only [inRateRange, ite_eq_right hc.ne'] using h) :
      p * rate.den ≤ rate.num * ((p + 1) * count) ∧
        rate.num * ((p + 1) * count) ≤ (p + 2) * rate.den).2
  have hden : 0 < (rate.den : ℚ) := by exact_mod_cast rate.den_pos
  have hc' : 0 < (count : ℚ) := by exact_mod_cast hc
  have hrat : rate.value ≤ (2 : ℚ) / count := by
    have hh : rate.num * ((p + 1) * count) ≤ (2 * (p + 1)) * rate.den :=
      hhi.trans (Nat.mul_le_mul_right rate.den (by omega))
    have hh' : (rate.num : ℚ) * (((p : ℚ) + 1) * count) ≤
        (2 * ((p : ℚ) + 1)) * rate.den := by exact_mod_cast hh
    apply (div_le_div_iff₀ hden hc').mpr
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (p : ℚ) + 1)
    convert hh' using 1 <;> ring
  have hr : (rate.value : ℝ) ≤ (2 : ℝ) / count := by
    have hh : (rate.value : ℝ) ≤ (↑((2 : ℚ) / count) : ℝ) := Rat.cast_le.mpr hrat
    simpa using hh
  have hcR : (0 : ℝ) < count := by exact_mod_cast hc
  simpa only [ENNReal.ofReal_div_of_pos hcR, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal hr

private theorem good_replica_length_le {x : Instance} {depth : ℕ}
    (rows : Array (StateSamples (PrefixSample x))) (hvalid : ValidBanks x depth rows)
    (p : ℕ) (q : Fin x.states) (r : ℕ)
    (hgood : inRateRange p (x.wordsAt depth q).card (rows[q.val]?.getD emptySamples).rate = true) :
    ((((rows[q.val]?.getD emptySamples).replicas[r]?.getD []).length : ℕ) : ℝ≥0∞) ≤
      (2 / ((x.wordsAt depth q).card : ℝ≥0∞)) *
        replicaScore r (fun _ => 1) (rows[q.val]?.getD emptySamples) := by
  let row := rows[q.val]?.getD emptySamples
  let samples := row.replicas[r]?.getD []
  let count := (x.wordsAt depth q).card
  by_cases hc : 0 < count
  · have hrate := goodRate_le_two_div hc hgood
    let val := ENNReal.ofReal (row.rate.value : ℝ)
    have hpos : val ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by exact_mod_cast row.rate.value_pos)
    have htop : val ≠ ⊤ := ENNReal.ofReal_ne_top
    have hs : replicaScore r (fun _ => 1) row = (samples.length : ℝ≥0∞) / val := by
      simp [replicaScore, samples, List.map_const', List.sum_replicate, nsmul_eq_mul, val]
    change (samples.length : ℝ≥0∞) ≤ (2 / (count : ℝ≥0∞)) * replicaScore r (fun _ => 1) row
    rw [hs]
    calc
      _ = val * ((samples.length : ℝ≥0∞) / val) := by
        rw [div_eq_mul_inv, mul_left_comm val, ENNReal.mul_inv_cancel hpos htop, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hrate zero_le
  · have hempty : samples = [] := by
      by_contra hn
      obtain ⟨sample, hm⟩ := List.exists_mem_of_ne_nil samples hn
      have ⟨hlen, hreach⟩ := hvalid q r sample hm
      apply hc
      exact (x.card_wordsAt_pos_iff depth q).mpr ((x.reachableAtLength_iff depth q).mpr
        ⟨sample.word, hlen, (x.reachable_iff _ _).mp hreach⟩)
    change (samples.length : ℝ≥0∞) ≤ _
    simp [hempty]

private def goodTotal {x : Instance} (current : ObservedSamples x) : ℝ≥0∞ :=
  if current.failed then 0 else current.core.total

private noncomputable def layerStorageBound (x : Instance) (params : SamplerParameters)
    (depth : ℕ) (current : ObservedSamples x) : ℝ≥0∞ :=
  ∑ q : Fin x.states, ∑ r : Fin (params.batchSize * params.batches),
    (2 / ((x.wordsAt depth q).card : ℝ≥0∞)) *
      replicaScore r.val (fun _ => 1) (current.core.rows[q.val]?.getD emptySamples)

private theorem goodTotal_layer_le {x : Instance} (params : SamplerParameters)
    (p depth : ℕ) {start final : ObservedSamples x}
    (hs : final ∈ (ProbComp.eval (observeLayer x params p false start depth)).support)
    (hvalid : ValidBanks x depth start.core.rows) :
    goodTotal final ≤ goodTotal start + layerStorageBound x params (depth + 1) final := by
  by_cases h : final.failed = false
  · have hs' : start.failed = false :=
      (observeRows_good x params (prepareLayer start.core.rows) p depth (List.finRange x.states)
        (start := ⟨⟨#[], start.core.total⟩, start.failed⟩)
        (by simpa only [observeLayer] using hs) h).1
    have hv := observeLayer_samples x params p depth false hs hvalid
    simp only [goodTotal, h, hs', Bool.false_eq_true, ite_false,
      observeLayer_total params p depth false hs, Nat.cast_add]
    refine add_le_add_right ?_ _
    unfold layerStorageBound
    push_cast
    refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => ?_
    exact good_replica_length_le final.core.rows hv p q r.val
      (observeLayer_good x params p depth hs h q)
  · have hh : final.failed = true := Bool.eq_true_of_not_eq_false h
    simp [goodTotal, hh]

private theorem layerStorageBound_mean_le (x : Instance) (params : SamplerParameters)
    (p depth : ℕ) :
    ProbComp.expect (observedPrefix x params p depth false)
      (layerStorageBound x params depth) ≤
      (2 : ℝ≥0∞) * x.states * (params.batchSize * params.batches) := by
  unfold layerStorageBound
  rw [expect_finset_sum]
  calc
    _ ≤ ∑ _q : Fin x.states, ∑ _r : Fin (params.batchSize * params.batches), (2 : ℝ≥0∞) := by
      refine Finset.sum_le_sum fun q _ => ?_
      rw [expect_finset_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [ProbComp.expect_mul_left, observedPrefix_weightedSize_mean]
      rw [mul_comm]
      exact ENNReal.mul_div_le
    _ = _ := by simp [nsmul_eq_mul]; ac_rfl

private theorem goodTotal_mean_le (x : Instance) (params : SamplerParameters) (p depth : ℕ) :
    ProbComp.expect (observedPrefix x params p depth false) goodTotal ≤
      (params.batchSize * params.batches : ℝ≥0∞) * (1 + 2 * depth * x.states) := by
  induction depth with
  | zero => simp [observedPrefix, goodTotal, initialSamples]
  | succ depth ih =>
    let previous := observedPrefix x params p depth false
    let next := (observeLayer x params p false · depth)
    let additional := layerStorageBound x params (depth + 1)
    rw [observedPrefix_succ, ProbComp.expect_bind]
    have hlocal (start : ObservedSamples x) (hstart : start ∈ previous.support) :
        ProbComp.expect (next start) goodTotal ≤
          goodTotal start + ProbComp.expect (next start) additional := by
      have hvalid := observePrefix_samples x params p depth false (ProbComp.support_eval _ ▸ hstart)
      refine (ProbComp.expect_mono_on_support (m := next start)
        (g := fun last => goodTotal start + additional last) (fun final hs => ?_)).trans_eq ?_
      · exact goodTotal_layer_le params p depth (ProbComp.support_eval _ ▸ hs) hvalid
      · rw [ProbComp.expect_add, ProbComp.expect_const]
    refine (ProbComp.expect_mono_on_support hlocal).trans ?_
    rw [ProbComp.expect_add, ← ProbComp.expect_bind, ← observedPrefix_succ]
    refine (add_le_add ih (layerStorageBound_mean_le x params p (depth + 1))).trans_eq ?_
    simp only [Nat.cast_succ]
    ring

-- Markov is applied to the cumulative count on traces whose proposals all stayed in range.
private theorem good_budget_error_le (x : Instance) (p : ℕ) :
    (ProbComp.eval (runObserved x (cubicParameters x p) p false)).toOuterMeasure
      {outcome | (cubicParameters x p).sampleCap ≤ outcome.result.total ∧ outcome.failed = false}
      ≤ 1 / 16 := by
  let params := cubicParameters x p
  let program := observedPrefix x params p x.length false
  let cap : ℝ≥0∞ := params.sampleCap
  have hc : cap ≠ 0 := by
    have hh : 0 < params.sampleCap := by
      change 0 < 32 * (128 * (x.length + 1) * (p + 1)^2) *
        (8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1) * (1 + x.length * x.states)
      positivity
    change (params.sampleCap : ℝ≥0∞) ≠ 0
    exact_mod_cast hh.ne'
  have hctop : cap ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmark := Probability.PMF.mul_toOuterMeasure_le_tsum (ProbComp.eval program) goodTotal cap
  rw [runObserved, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
  have hsubset :
      (fun s : ObservedSamples x => (⟨⟨finalEstimate x s.core, s.core.total⟩, s.failed⟩ :
        ObservedResult)) ⁻¹' {outcome | params.sampleCap ≤ outcome.result.total ∧
          outcome.failed = false} ⊆ {s | cap ≤ goodTotal s} := by
    intro s hs
    have hh : params.sampleCap ≤ s.core.total ∧ s.failed = false := hs
    have hn : (params.sampleCap : ℝ≥0∞) ≤ s.core.total := by exact_mod_cast hh.1
    simpa [goodTotal, hh.2, cap] using hn
  change (ProbComp.eval program).toOuterMeasure _ ≤ _
  refine (MeasureTheory.measure_mono hsubset).trans ?_
  calc
    _ ≤ ProbComp.expect program goodTotal / cap :=
      (ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl hctop)).mpr
        (by simpa only [ProbComp.expect, mul_comm] using hmark)
    _ ≤ (params.batchSize * params.batches : ℝ≥0∞) *
        (1 + 2 * (x.length : ℝ≥0∞) * x.states) / cap :=
      ENNReal.div_le_div_right (goodTotal_mean_le x params p x.length) _
    _ ≤ _ := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl hc) (Or.inl hctop)]
      let replicas : ℝ≥0∞ := (params.batchSize : ℝ≥0∞) * params.batches
      let z : ℝ≥0∞ := (x.length : ℝ≥0∞) * x.states
      have hcap : cap = 32 * replicas * (1 + z) := by
        simp [cap, replicas, z, params, cubicParameters, Nat.cast_mul, mul_assoc]
      rw [hcap]
      change replicas * (1 + 2 * (x.length : ℝ≥0∞) * x.states) ≤ _
      rw [mul_assoc (2 : ℝ≥0∞)]
      change replicas * (1 + 2 * z) ≤ _
      calc
        _ ≤ replicas * (2 * (1 + z)) := by
          gcongr
          rw [mul_add, mul_one]
          gcongr
          norm_num
        _ = _ := by
          have htwo : (1 / 16 : ℝ≥0∞) * 32 = 2 := by
            rw [one_div, show (32 : ℝ≥0∞) = 2 * 16 by norm_num, mul_left_comm,
              ENNReal.inv_mul_cancel (a := 16) (by positivity) (by finiteness), mul_one]
          rw [← htwo]
          ac_rfl

-- Composition of the cap bound, rate-error bound, and independent outer median.
private theorem estimateCapped_error_le_of_mixedMoment (x : Instance) (p t : ℕ)
    (hn : 0 < x.length) (hp : 0 < p)
    (hMom :
      let params := cubicParameters x p
      ∀ depth < x.length, ∀ q : Fin x.states, 0 < (x.wordsAt (depth + 1) q).card →
        let count := (x.wordsAt (depth + 1) q).card
        let law := ProbComp.eval (correctedProposal x p depth q)
        ∀ blocks : Finset (Fin params.batches), blocks.card = params.batches / 2 + 1 →
          (∑' ω, law ω * ∏ b ∈ blocks, ENNReal.ofReal (blockDeviation params p count b ω ^ 2)) ≤
            (1 / 16 : ℝ≥0∞) ^ (params.batches / 2 + 1)) :
    (ProbComp.eval (estimateCapped x p t)).toOuterMeasure
      (Set.Icc ((1 - 1 / (p : ℚ)) * acceptedWordCount x)
        ((1 + 1 / (p : ℚ)) * acceptedWordCount x))ᶜ ≤ (1 / 2 : ℝ≥0∞) ^ t := by
  apply estimate_error_le_of_core_error
  by_cases hc : 0 < acceptedWordCount x
  · refine (runCore_error_le x (cubicParameters x p) p hn hp hc).trans ?_
    have hbudget := good_budget_error_le x p
    have hrates := runObserved_failed_le_of_mixedMoment x p hp hMom
    refine (add_le_add hbudget hrates).trans (le_of_eq ?_)
    rw [ENNReal.div_add_div_same, ENNReal.div_eq_div_iff (by positivity) (by finiteness)
      (by positivity) (by finiteness)]
    norm_num
  · have hzero : acceptedWordCount x = 0 := Nat.eq_zero_of_not_pos hc
    rw [runCore_of_count_zero x _ hzero, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply]
    simp [hzero]

private def DistinctBanks (x : Instance)
    (rows : Array (StateSamples (PrefixSample x))) : Prop :=
  ∀ (q : Fin x.states) (r : ℕ),
    (((rows[q.val]?.getD emptySamples).replicas[r]?.getD []).map PrefixSample.word).Nodup

private theorem candidate_words_nodup {x : Instance} (j : Fin x.states)
    (prev : Array (StateSamples (PrefixSample x))) (r : ℕ) (hprev : DistinctBanks x prev) :
    ((candidates x j (prepareLayer prev) r).map fun entry => entry.1.word).Nodup := by
  rw [List.nodup_iff_count_of_mem]
  intro word hword
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hword
  obtain ⟨i, parent, hparent, b, hchoice, rfl⟩ := (mem_candidates j prev r).mp hentry
  have hp := (List.nodup_iff_count_of_mem.mp (hprev i r)) parent.word
    (List.mem_map_of_mem (f := PrefixSample.word) hparent)
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter] at hp ⊢
  change ((candidates x j (prepareLayer prev) r).filter
    (fun entry => entry.1.word == parent.word ++ [b])).length = 1
  rw [matching_candidates j i parent.word b hchoice, List.length_map]
  exact hp

private theorem observeLayer_distinct {x : Instance} (params : SamplerParameters) (p depth : ℕ)
    (correct : Bool) {start final : ObservedSamples x}
    (hs : final ∈ (ProbComp.eval (observeLayer x params p correct start depth)).support)
    (hprev : DistinctBanks x start.core.rows) :
    DistinctBanks x final.core.rows := by
  rw [eval_observeLayer_twoPhase, PMF.mem_support_bind_iff] at hs
  obtain ⟨proposals, hfirst, hrs⟩ := hs
  rw [PMF.mem_support_map_iff] at hrs
  obtain ⟨rows, hsecond, rfl⟩ := hrs
  intro q r
  simp only [observe_fold_rows, Array.empty_append, List.map_ofFn, getD_toArray_ofFn,
    Function.comp_def]
  have hprop := (Probability.PMF.mem_support_piFin_iff _ _).mp hfirst q
  have hrow := (Probability.PMF.mem_support_piFin_iff _ _).mp hsecond q
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
    PMF.support_pure, Set.mem_singleton_iff] at hrow
  obtain ⟨val, hv, hrows⟩ := hrow
  rw [hrows]
  have hp := proposeState_sublist_candidates params (prepareLayer start.core.rows)
    depth q (fun _ => true) hprop r
  have hf := (proposals q).finish_sublist_staged _ hv r
  have hsub := ((hf.trans hp).map PrefixSample.word)
  rw [List.map_map] at hsub
  exact hsub.nodup (candidate_words_nodup q start.core.rows r hprev)

private theorem initialSamples_distinct (x : Instance) (count : ℕ) :
    DistinctBanks x (initialSamples x count).rows := by
  intro q r
  have hq : q.val < (List.finRange x.states).toArray.size := by simp
  have hget : (List.finRange x.states).toArray[q.val]? = some q := by
    rw [Array.getElem?_eq_getElem hq]
    simp
  simp only [initialSamples, Array.getElem?_map, hget, Option.map_some, Option.getD_some,
    Array.getElem?_replicate]
  by_cases hr : r < count <;> by_cases hq : q = x.start <;> simp [hr, hq]

private theorem observedPrefix_distinct (x : Instance) (params : SamplerParameters) (p depth : ℕ)
    (correct : Bool) {trace : ObservedSamples x}
    (hs : trace ∈ (ProbComp.eval (observedPrefix x params p depth correct)).support) :
    DistinctBanks x trace.core.rows := by
  induction depth generalizing trace with
  | zero =>
    simp only [observedPrefix, List.range_zero, List.foldlM_nil, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff] at hs
    subst trace
    exact initialSamples_distinct x _
  | succ depth ih =>
    rw [observedPrefix_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
    obtain ⟨prev, hprev, hstep⟩ := hs
    exact observeLayer_distinct params p depth correct hstep (ih hprev)

end

-- Replicas are stored contiguously by block, as in the median estimate.
private def blockIndex (params : SamplerParameters) :
    Fin params.batches × Fin params.batchSize ≃ Fin (params.batchSize * params.batches) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm params.batches params.batchSize))

private theorem blockIndex_val (params : SamplerParameters)
    (b : Fin params.batches) (r : Fin params.batchSize) :
    (blockIndex params (b, r)).val = b.val * params.batchSize + r.val := by
  simp [blockIndex, Nat.mul_comm, Nat.add_comm]

-- Independent destination and replica draws can be ordered by blocks.
private theorem eval_pi_byBlock {α : Type} {m : ℕ} (params : SamplerParameters)
    (draw : Fin m → Fin (params.batchSize * params.batches) → ProbComp α) :
    ProbComp.eval (OracleComp.pi fun q => OracleComp.pi (draw q)) =
      (ProbComp.eval (OracleComp.pi fun b => OracleComp.pi fun r =>
        OracleComp.pi fun q => draw q (blockIndex params (b, r)))).map
        (fun blocks q i =>
          blocks ((blockIndex params).symm i).1 ((blockIndex params).symm i).2 q) := by
  rw [ProbComp.eval_pi_comm, ← ProbComp.eval_pi_group (blockIndex params)
    (fun i => OracleComp.pi fun q => draw q i), PMF.map_comp]
  congr 1
  funext values q i
  simp only [Function.comp_def, Equiv.apply_symm_apply, Prod.mk.eta]

private abbrev LayerBanks (x : Instance) (params : SamplerParameters) :=
  Fin params.batches → Fin params.batchSize → Fin x.states → List (PrefixSample x)

private def ungroupBank {x : Instance} {params : SamplerParameters}
    (banks : LayerBanks x params) (q : Fin x.states) :
    Fin (params.batchSize * params.batches) → List (PrefixSample x) :=
  fun i => banks ((blockIndex params).symm i).1 ((blockIndex params).symm i).2 q

private def layerPrior (x : Instance) (start : ObservedSamples x)
    (depth : ℕ) (q : Fin x.states) : Rate :=
  predecessorRate x depth q (fun i => (start.core.rows[i.val]?.getD emptySamples).rate)

private def stageByBlock (x : Instance) (params : SamplerParameters) (start : ObservedSamples x)
    (depth : ℕ) : ProbComp (LayerBanks x params) :=
  OracleComp.pi fun b => OracleComp.pi fun r => OracleComp.pi fun q =>
    stageReplica (prepareLayer start.core.rows) q (layerPrior x start depth q) (fun _ => true)
      (blockIndex params (b, r)).val

private def proposalsOfBanks {x : Instance} (params : SamplerParameters)
    (start : ObservedSamples x) (depth : ℕ) (banks : LayerBanks x params) (q : Fin x.states) :
    StateProposal x :=
  proposeRate params (layerPrior x start depth q) (List.ofFn (ungroupBank banks q)).toArray

private theorem eval_layerProposals (x : Instance) (params : SamplerParameters)
    (start : ObservedSamples x) (depth : ℕ) :
    (Probability.PMF.piFin fun q => ProbComp.eval
      (proposeState x params (prepareLayer start.core.rows) depth q (fun _ => true))) =
      (ProbComp.eval (stageByBlock x params start depth)).map
        (proposalsOfBanks params start depth) := by
  let draw (q : Fin x.states) (r : Fin (params.batchSize * params.batches)) :=
    stageReplica (prepareLayer start.core.rows) q (layerPrior x start depth q)
      (fun _ => true) r.val
  let make (q : Fin x.states)
      (v : Fin (params.batchSize * params.batches) → List (PrefixSample x)) :=
    proposeRate params (layerPrior x start depth q) (List.ofFn v).toArray
  rw [← ProbComp.eval_pi_eq_piFin]
  rw [ProbComp.eval_pi_congr (q := fun q => make q <$> OracleComp.pi (draw q))]
  · rw [ProbComp.eval_pi_map, eval_pi_byBlock, PMF.map_comp]
    rfl
  · intro q
    simp only [eval_proposeState, ProbComp.eval_map, ProbComp.eval_pi_eq_piFin, make, draw,
      layerPrior, prepareLayer_rate]

private def finalRate {x : Instance} (p depth : ℕ) (correct : Bool) (q : Fin x.states)
    (proposal : StateProposal x) : Rate :=
  if correct then repairRate p (x.wordsAt (depth + 1) q).card proposal.proposed
  else proposal.proposed

private def finishByBlock {x : Instance} {params : SamplerParameters}
    (staged : LayerBanks x params) (prior rate : Fin x.states → Rate) :
    ProbComp (LayerBanks x params) :=
  OracleComp.pi fun b => OracleComp.pi fun r => OracleComp.pi fun q =>
    normalize (rate q).value ((staged b r q).map fun sample => (sample, (prior q).value))

private def finishedRow {x : Instance} {params : SamplerParameters} (p depth : ℕ)
    (proposals : Fin x.states → StateProposal x) (rate : Fin x.states → Rate)
    (banks : LayerBanks x params) (q : Fin x.states) : StateSamples (PrefixSample x) × Bool :=
  (⟨rate q, (List.ofFn (ungroupBank banks q)).toArray⟩,
    !inRateRange p (x.wordsAt (depth + 1) q).card (proposals q).proposed)

private theorem eval_layerFinishes (x : Instance) (params : SamplerParameters)
    (start : ObservedSamples x) (p depth : ℕ) (correct : Bool) (staged : LayerBanks x params) :
    let proposals := proposalsOfBanks params start depth staged
    let rate (q : Fin x.states) := finalRate p depth correct q (proposals q)
    (Probability.PMF.piFin fun q => ProbComp.eval (do
      let row ← (proposals q).finish (rate q)
      pure (row, !inRateRange p (x.wordsAt (depth + 1) q).card (proposals q).proposed))) =
      (ProbComp.eval (finishByBlock staged (layerPrior x start depth) rate)).map
        (finishedRow p depth proposals rate) := by
  dsimp only
  let proposals := proposalsOfBanks params start depth staged
  let rate (q : Fin x.states) := finalRate p depth correct q (proposals q)
  let draw (q : Fin x.states) (r : Fin (params.batchSize * params.batches)) :=
    normalize (rate q).value
      ((ungroupBank staged q r).map fun sample => (sample, (layerPrior x start depth q).value))
  let make (q : Fin x.states)
      (v : Fin (params.batchSize * params.batches) → List (PrefixSample x)) :
      StateSamples (PrefixSample x) × Bool :=
    (⟨rate q, (List.ofFn v).toArray⟩,
      !inRateRange p (x.wordsAt (depth + 1) q).card (proposals q).proposed)
  rw [← ProbComp.eval_pi_eq_piFin]
  rw [ProbComp.eval_pi_congr (q := fun q => make q <$> OracleComp.pi (draw q))]
  · rw [ProbComp.eval_pi_map, eval_pi_byBlock, PMF.map_comp]
    have hdraw (b : Fin params.batches) (r : Fin params.batchSize) (q : Fin x.states) :
        draw q (blockIndex params (b, r)) =
          normalize (rate q).value
            ((staged b r q).map fun sample => (sample, (layerPrior x start depth q).value)) := by
      simp only [draw, ungroupBank, Equiv.symm_apply_apply]
    simp only [hdraw]
    rfl
  · intro q
    simp only [StateProposal.finish, bind_assoc, pure_bind]
    let keep (batch : List (PrefixSample x)) :=
      normalize (rate q).value
        (batch.map fun sample => (sample, (layerPrior x start depth q).value))
    change ProbComp.eval (do
      let samples ← (List.ofFn (ungroupBank staged q)).toArray.mapM keep
      pure (⟨rate q, samples⟩, !inRateRange p (x.wordsAt (depth + 1) q).card (proposals q).proposed)
      ) = ProbComp.eval (make q <$> OracleComp.pi (draw q))
    have hm : (List.ofFn (ungroupBank staged q)).mapM keep =
        List.ofFn <$> OracleComp.pi (draw q) := by
      rw [OracleComp.map_ofFn_pi, List.ofFn_eq_map, List.mapM_map]
      rfl
    simp only [Array.mapM_eq_mapM_toList, hm, bind_pure_comp, Functor.map_map, make]

private def assembleLayer {x : Instance} (start : ObservedSamples x)
    (rows : Fin x.states → StateSamples (PrefixSample x) × Bool) : ObservedSamples x :=
  (List.ofFn rows).foldl (fun current row =>
    ⟨current.core.append row.1, current.failed || row.2⟩) ⟨⟨#[], start.core.total⟩, start.failed⟩

private theorem eval_observeLayer_byBlock (x : Instance) (params : SamplerParameters) (p depth : ℕ)
    (correct : Bool) (start : ObservedSamples x) :
    ProbComp.eval (observeLayer x params p correct start depth) =
      (ProbComp.eval (stageByBlock x params start depth)).bind fun staged =>
        let proposals := proposalsOfBanks params start depth staged
        let rates (q : Fin x.states) := finalRate p depth correct q (proposals q)
        (ProbComp.eval (finishByBlock staged (layerPrior x start depth) rates)).map
          (assembleLayer start ∘ finishedRow p depth proposals rates) := by
  rw [eval_observeLayer_twoPhase]
  dsimp only
  rw [eval_layerProposals, PMF.bind_map]
  refine congrArg (ProbComp.eval (stageByBlock x params start depth)).bind (funext fun staged => ?_)
  rw [Function.comp_apply]
  have h := eval_layerFinishes x params start p depth correct staged
  dsimp only [finalRate] at h
  rw [h, PMF.map_comp]
  rfl

end Cslib.Complexity.SharpNFA
