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
import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Concentration
import CslibFrontier.Probability.PMF.Map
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

private theorem manyBad_of_median_outside {α : Type} [LinearOrder α]
    (fallback lo hi : α) (n : ℕ) (values : List α) (hlen : values.length = 2 * n + 1)
    (hout : median fallback values ∉ Set.Icc lo hi) :
    n + 1 ≤ values.countP (fun a => decide (a < lo ∨ hi < a)) := by
  let sorted := values.mergeSort (fun a b => decide (a ≤ b))
  let bad (a : α) : Bool := decide (a < lo ∨ hi < a)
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
    exact decide_eq_true (Or.inl (hle.trans_lt hlo))
  · have hsize : (sorted.drop n).length = n + 1 := by rw [List.length_drop]; omega
    refine hcount (List.drop_sublist _ _) hsize ?_
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.getElem_drop]
    have hle : sorted[n] ≤ sorted[n + i] :=
      if h : i = 0 then by subst i; simp
      else hsorted.rel_getElem_of_lt hrank (by omega) (by omega)
    exact decide_eq_true (Or.inr (hhi.trans_le hle))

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

private def batchTotals (params : SamplerParameters) (size : ℕ → ℕ) : List ℕ :=
  (List.range params.batches).map fun b =>
    (List.range params.batchSize).foldl (fun acc r => acc + size (b * params.batchSize + r)) 0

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
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
    simpa only [Nat.zero_add, List.length_range] using foldBound b (List.range params.batchSize) 0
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

private def proposeState (x : Instance) (params : SamplerParameters)
    (prev : Array (StateSamples (Extension x))) (j : Fin x.states)
    (active : ℕ → Bool) : ProbComp (StateProposal x) := do
  let rho := (List.finRange x.states).foldl (fun rate i =>
    if x.transition i false j || x.transition i true j then
      rate.smaller (prev[i.val]?.getD emptySamples).rate else rate) Rate.one
  let staged ← (List.range (params.batchSize * params.batches)).toArray.mapM fun r =>
    if active r then normalize rho.value (candidates x j prev r) else pure []
  let middle := median 0 (batchTotals params fun r => (staged[r]?.getD []).length)
  let rate := if h : 0 < params.batchSize then rho.update params.batchSize middle h else rho
  pure ⟨rho, rate, staged⟩

private def StateProposal.finish {x : Instance} (proposal : StateProposal x) (rate : Rate) :
    ProbComp (StateSamples (PrefixSample x)) := do
  let samples ← proposal.staged.mapM fun batch =>
    batch.filterM fun _ => ProbComp.bernoulliRat (rate.value / proposal.prior.value)
  pure ⟨rate, samples⟩

private def sampleState (x : Instance) (params : SamplerParameters)
    (prev : Array (StateSamples (Extension x))) (j : Fin x.states)
    (active : ℕ → Bool := fun _ => true) : ProbComp (StateSamples (PrefixSample x)) := do
  let proposal ← proposeState x params prev j active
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
    (prepared : Array (StateSamples (Extension x))) (current : CoreSamples x)
    (j : Fin x.states) : ProbComp (CoreSamples x) :=
  current.append <$> sampleState x params prepared j

private theorem layerStep_total_le {x : Instance} {params : SamplerParameters}
    {prepared : Array (StateSamples (Extension x))} {current next : CoreSamples x}
    {j : Fin x.states}
    (h : next ∈ (ProbComp.eval (layerStep x params prepared current j)).support) :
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
    (prepared : Array (StateSamples (Extension x))) (current : Option (CoreSamples x))
    (j : Fin x.states) : ProbComp (Option (CoreSamples x)) :=
  match current with
  | none => pure none
  | some samples => CoreSamples.trim params.sampleCap <$> layerStep x params prepared samples j

private theorem foldlM_cappedStep_none (x : Instance) (params : SamplerParameters)
    (prepared : Array (StateSamples (Extension x))) (states : List (Fin x.states)) :
    states.foldlM (cappedStep x params prepared) none = pure none := by
  induction states with
  | nil => rfl
  | cons j states ih => simpa only [List.foldlM_cons, cappedStep, pure_bind] using ih

private theorem eval_cappedStep (x : Instance) (params : SamplerParameters)
    (prepared : Array (StateSamples (Extension x))) (current : CoreSamples x)
    (j : Fin x.states) :
    ProbComp.eval (cappedStep x params prepared (current.trim params.sampleCap) j) =
      (ProbComp.eval (layerStep x params prepared current j)).map
        (CoreSamples.trim params.sampleCap) := by
  by_cases h : current.total < params.sampleCap
  · simp [cappedStep, CoreSamples.trim, h, ProbComp.eval_map]
  · simp only [cappedStep, CoreSamples.trim, ite_eq_right h, ProbComp.eval_pure]
    rw [← PMF.map_const (ProbComp.eval (layerStep x params prepared current j)) none]
    refine Probability.PMF.map_congr_on_support _ _ _ (fun next hn => ?_)
    exact (ite_eq_right (not_lt_of_ge ((Nat.le_of_not_gt h).trans (layerStep_total_le hn)))).symm

private def sampleLayer (x : Instance) (params : SamplerParameters)
    (current : Option (CoreSamples x)) (_ : ℕ) : ProbComp (Option (CoreSamples x)) :=
  match current with
  | none => pure none
  | some samples =>
    (List.finRange x.states).foldlM (cappedStep x params (prepareLayer samples.rows))
      (some ⟨#[], samples.total⟩)

private def uncappedLayer (x : Instance) (params : SamplerParameters)
    (samples : CoreSamples x) (_ : ℕ) : ProbComp (CoreSamples x) :=
  (List.finRange x.states).foldlM (layerStep x params (prepareLayer samples.rows))
    ⟨#[], samples.total⟩

private theorem eval_sampleLayer (x : Instance) (params : SamplerParameters)
    (current : CoreSamples x) (depth : ℕ) :
    ProbComp.eval (sampleLayer x params (current.trim params.sampleCap) depth) =
      (ProbComp.eval (uncappedLayer x params current depth)).map
        (CoreSamples.trim params.sampleCap) := by
  have h := eval_foldlM_project (List.finRange x.states)
    (layerStep x params (prepareLayer current.rows))
    (cappedStep x params (prepareLayer current.rows))
    (CoreSamples.trim params.sampleCap) (eval_cappedStep x params _) ⟨#[], current.total⟩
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

private def inRateRange (p count : ℕ) (proposed : Rate) : Bool :=
  if count = 0 then true else
    decide (p * proposed.den ≤ proposed.num * ((p + 1) * count) ∧
      proposed.num * ((p + 1) * count) ≤ (p + 2) * proposed.den)

private def repairRate (p count : ℕ) (proposed : Rate) : Rate :=
  if hp : 0 < p then
    if hc : 0 < count then
      if proposed.num * ((p + 1) * count) < p * proposed.den then floorRate p count hp hc
      else proposed
    else proposed
  else proposed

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
  let proposal ← proposeState x params prepared q (fun _ => true)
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
    let proposal ← proposeState x params prepared q (fun _ => true)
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
    ProbComp.eval (layerStep x params prepared current.core q) =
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
    (observeStep x params prepared p depth false) (layerStep x params prepared)
    ObservedSamples.core (eval_observeStep_core x params prepared p depth)
    ⟨⟨#[], current.core.total⟩, current.failed⟩

private def rateTrace (x : Instance) (params : SamplerParameters) (p : ℕ) (correct : Bool) :
    ProbComp (ObservedSamples x) :=
  (List.range x.length).foldlM (observeLayer x params p correct)
    ⟨initialSamples x (params.batchSize * params.batches), false⟩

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
  simp only [rateTrace, hx, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure,
    ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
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
    have hbad := manyBad_of_median_outside (0 : ℚ) lo hi (4 * t) (List.ofFn values)
      (by rw [List.length_ofFn]; omega) hout
    rw [List.countP_ofFn] at hbad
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
    (prev : Array (StateSamples (PrefixSample x))) (used : Array ℕ) :
    ProbComp (Array (StateSamples (PrefixSample x)) × Array ℕ) :=
  let prepared := prepareLayer prev
  (List.finRange x.states).foldlM (fun (rows, totals) j => do
    let active := fun r => decide (totals[r]?.getD params.sampleCap < params.sampleCap)
    let next ← sampleState x params prepared j active
    let kept := next.replicas.mapIdx fun r ws =>
      clip params.sampleCap (totals[r]?.getD params.sampleCap) ws
    pure (rows.push ⟨next.rate, kept.map Prod.fst⟩, kept.map Prod.snd)) (#[], used)

/-- Replace the global abort by permanently discarding each replica at its own cumulative cap.
Discarded replicas contribute empty lists to later batch totals. -/
def runClippedCore (x : Instance) (params : SamplerParameters) : ProbComp ℚ := do
  if params.sampleCap ≤ 1 || !x.reachableAtLength x.length x.accept then return 0
  let count := params.batchSize * params.batches
  let (rows, _) ← (List.range x.length).foldlM (fun (rows, totals) _ =>
    clippedLayer x params rows totals) ((initialSamples x count).rows, Array.replicate count 1)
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

end Cslib.Complexity.SharpNFA
