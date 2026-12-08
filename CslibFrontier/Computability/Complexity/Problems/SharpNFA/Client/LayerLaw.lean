/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Core

/-!
# The destination loop of a layer is coupled with the cached layer sampler

`destLoop_refines` couples the loop of `destLoopStep` over the destinations of a layer with
`sampleCachedLayer`: the specification is the fold over the destinations of
`sampleCachedLayer_some`, in the form of `loopSpec` (`sampleCachedLayer_eq_loopSpec`). Each
destination is coupled with `sampleCachedState` (`destination_refines_state`): the coupling of
`destination_refines` with its tag-level specification, relabelled by the decoding of the
retained tags, has the specification's law by `eval_destTagSpec` (`Refines.of_eval_eq`). The
banks written so far decode (`decodePrefix`) to the rows of the partial layer; the cap check of
the client follows the one of the specification.

The layer's facts about the current banks are taken at every memory that agrees with the
initial one outside the areas the layer writes (`LayerWrites`); the caller proves them once from
its layout.

## Main definitions

* `layerFoldStep`, `finStep`: the destination step of `sampleCachedLayer_some` and its
  iteration-indexed form.
* `decodeBankRow`, `decodePrefix`: the decoded banks of the first states.
* `DestStateRel`, `LayerWrites`, `LayerRel`: the relations of a destination and of the loop.

## Main results

* `Refines.of_eval_eq`: a specification may be replaced by one with the same law.
* `foldlM_finRange_eq_loopSpec`, `sampleCachedLayer_eq_loopSpec`: the fold as a loop.
* `destination_refines_state`, `destLoop_refines`: the couplings.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

variable {α β : Type}

/-- **Same law.** A coupling with a specification is a coupling with any specification of the
same law. -/
theorem Refines.of_eval_eq {w : ℕ} {p : Rand α} {s : Memory.State} {P Q : ProbComp β}
    {R : β → α × Memory.State → Prop} (h : Refines w p s P R)
    (hPQ : ProbComp.eval P = ProbComp.eval Q) : Refines w p s Q R :=
  ⟨h.1, h.2.imp fun _ ⟨h₁, h₂, h₃⟩ => ⟨h₁.trans hPQ, h₂, h₃⟩⟩

/-! ## The fold as a loop specification -/

theorem foldlM_range'_eq_loopSpec (g : ℕ → β → ProbComp β) :
    ∀ n k v, (List.range' k n).foldlM (fun v i => g i v) v = loopSpec g k n v
  | 0, _, _ => rfl
  | n + 1, k, v => by
    rw [List.range'_succ, List.foldlM_cons, loopSpec]
    exact congrArg _ (funext fun v' => foldlM_range'_eq_loopSpec g n (k + 1) v')

/-- A step indexed by `Fin m`, as a step indexed by `ℕ` (the identity beyond `m`). -/
def finStep {m : ℕ} (f : β → Fin m → ProbComp β) (k : ℕ) (v : β) : ProbComp β :=
  if h : k < m then f v ⟨k, h⟩ else Pure.pure v

/-- **The fold is the loop specification.** -/
theorem foldlM_finRange_eq_loopSpec {m : ℕ} (f : β → Fin m → ProbComp β) (v : β) :
    (List.finRange m).foldlM f v = loopSpec (finStep f) 0 m v := by
  rw [← foldlM_range'_eq_loopSpec, ← List.range_eq_range', ← List.map_coe_finRange_eq_range,
    List.foldlM_map]
  congr 1
  funext v i
  simp only [finStep, dite_eq_left i.isLt, Fin.eta]

/-- One destination of the cached layer sampler with the cap check, as in
`sampleCachedLayer_some`. -/
def layerFoldStep (x : Instance) (params : SamplerParameters)
    (current : SampleBanks (Vector Bool x.states)) (depth : ℕ) :
    Option (SampleBanks (Vector Bool x.states)) → Fin x.states →
      ProbComp (Option (SampleBanks (Vector Bool x.states)))
  | none, _ => Pure.pure none
  | some previous, j => do
    let state ← sampleCachedState x params current.rows depth j
    let total := state.replicas.foldl (fun n bank => n + bank.length) previous.total
    Pure.pure (if total < params.sampleCap then some ⟨previous.rows.push state, total⟩ else none)

theorem sampleCachedLayer_eq_loopSpec (x : Instance) (params : SamplerParameters)
    (current : SampleBanks (Vector Bool x.states)) (depth : ℕ) :
    sampleCachedLayer x params (some current) depth =
      loopSpec (finStep (layerFoldStep x params current depth)) 0 x.states
        (some ⟨#[], current.total⟩) := by
  rw [sampleCachedLayer_some, ← foldlM_finRange_eq_loopSpec]
  congr 1
  funext acc j
  cases acc <;> rfl

theorem foldl_length_toArray {τ : Type} (u : List (List τ)) (n : ℕ) :
    u.toArray.foldl (fun n bank => n + bank.length) n = n + (u.map List.length).sum := by
  rw [List.foldl_toArray]
  induction u generalizing n with
  | nil => simp
  | cons a u ih => rw [List.foldl_cons, ih]; simp only [List.map_cons, List.sum_cons]; omega

/-! ## The decoded banks of the first states -/

/-- The decoded bank of state `i`: its rate and the bank of each replica. -/
def decodeBankRow (x : Instance) (R : ℕ) (mem : ℕ → ℕ) (cache bankMeta rates i : ℕ) :
    StateSamples (Vector Bool x.states) :=
  ⟨decodeRate (mem (rates + 2 * i)) (mem (rates + 2 * i + 1)),
    (List.range R).toArray.map fun r =>
      decodeBank mem cache x.states (mem (bankMeta + 2 * (R * i + r)))
        (mem (bankMeta + 2 * (R * i + r) + 1))⟩

/-- The decoded banks of the first `k` states. -/
def decodePrefix (x : Instance) (R k : ℕ) (mem : ℕ → ℕ) (cache bankMeta rates : ℕ) :
    Array (StateSamples (Vector Bool x.states)) :=
  (List.range k).toArray.map (decodeBankRow x R mem cache bankMeta rates)

theorem decodeBanks_eq_decodePrefix (x : Instance) (R : ℕ) (mem : ℕ → ℕ)
    (cache bankMeta rates : ℕ) :
    decodeBanks x R mem cache bankMeta rates =
      decodePrefix x R x.states mem cache bankMeta rates := rfl

theorem decodePrefix_zero (x : Instance) (R : ℕ) (mem : ℕ → ℕ) (cache bankMeta rates : ℕ) :
    decodePrefix x R 0 mem cache bankMeta rates = #[] := by
  simp [decodePrefix]

theorem decodePrefix_succ (x : Instance) (R k : ℕ) (mem : ℕ → ℕ) (cache bankMeta rates : ℕ) :
    decodePrefix x R (k + 1) mem cache bankMeta rates =
      (decodePrefix x R k mem cache bankMeta rates).push
        (decodeBankRow x R mem cache bankMeta rates k) := by
  simp only [decodePrefix, List.range_succ, List.map_toArray, List.map_append, List.map_cons,
    List.map_nil, List.push_toArray]

theorem decodeRow_congr {mem mem' : ℕ → ℕ} {base base' m : ℕ}
    (h : ∀ jj < m, (mem' (base' + jj) = 0 ↔ mem (base + jj) = 0)) :
    decodeRow mem' base' m = decodeRow mem base m := by
  unfold decodeRow
  congr 1
  funext jj
  simp only [rowAt, ne_eq, h jj jj.isLt]

/-- A bank row reads only its rate, its metadata and the cache rows it names. -/
theorem decodeBankRow_congr {x : Instance} {R : ℕ} {mem mem' : ℕ → ℕ}
    {cache bankMeta rates i : ℕ}
    (hrate : mem' (rates + 2 * i) = mem (rates + 2 * i) ∧
      mem' (rates + 2 * i + 1) = mem (rates + 2 * i + 1))
    (hmeta : ∀ r < R, mem' (bankMeta + 2 * (R * i + r)) = mem (bankMeta + 2 * (R * i + r)) ∧
      mem' (bankMeta + 2 * (R * i + r) + 1) = mem (bankMeta + 2 * (R * i + r) + 1))
    (hcache : ∀ r < R, ∀ k < mem (bankMeta + 2 * (R * i + r) + 1), ∀ jj < x.states,
      mem' (cache + x.states * (mem (bankMeta + 2 * (R * i + r)) + k) + jj) =
        mem (cache + x.states * (mem (bankMeta + 2 * (R * i + r)) + k) + jj)) :
    decodeBankRow x R mem' cache bankMeta rates i =
      decodeBankRow x R mem cache bankMeta rates i := by
  simp only [decodeBankRow, hrate.1, hrate.2, List.map_toArray]
  congr 2
  refine List.map_congr_left fun r hr => ?_
  have hr := List.mem_range.mp hr
  rw [(hmeta r hr).1, (hmeta r hr).2, decodeBank, decodeBank]
  refine List.map_congr_left fun k hk => ?_
  exact decodeRow_congr fun jj hjj => by rw [hcache r hr k (List.mem_range.mp hk) jj hjj]

/-! ## One destination -/

/-- The outcome of a destination step whose decoded bank is `st`. -/
def DestStateRel (x : Instance) (s : Memory.State) (e : DestEnv) (j cnt tot scratchEnd : ℕ)
    (next : List (List ℕ) → Rate) (st : StateSamples (Vector Bool x.states))
    (o : (ℕ × ℕ) × Memory.State) : Prop :=
  ∃ v u, st = ⟨next v, (u.map (List.map (tagRow x s.mem e.wit))).toArray⟩ ∧
    DestRel s e j cnt tot scratchEnd next (v, u) o

/-- The first-stage rate the destination step computes from memory. -/
def destPrior (mem : ℕ → ℕ) (e : DestEnv) (j : ℕ) : Rate :=
  minimumFold (fun i => mem (e.liveRow + i) ≠ 0 &&
    (mem (e.colF + e.states * j + i) ≠ 0 || mem (e.colT + e.states * j + i) ≠ 0))
    (storedRate mem e.oldRates) e.states

/-- **A destination step, decoded.** If the first-stage rate and the candidate tags in memory
are those of the banks `rows`, the destination step is coupled with `sampleCachedState`. -/
theorem destination_refines_state (x : Instance) (params : SamplerParameters) (w : ℕ)
    (s : Memory.State) (e : DestEnv) (j cnt tot count B depth : ℕ)
    (rows : Array (StateSamples (Vector Bool x.states))) (hj : j < x.states)
    (h : DestPre w e j cnt count B s) (hβ : params.batchSize = e.beta)
    (hγ : params.batches = e.gamma)
    (hprior : destPrior s.mem e j = cachedPredecessorRate x rows depth ⟨j, hj⟩)
    (hcands : ∀ r < e.replicas, ∀ pn pd,
      (tagCandidates s.mem ⟨e.states, j, e.wit, e.stage, pn, pd⟩ e.replicas r e.oldRates
        e.oldMeta).map (fun c => (tagRow x s.mem e.wit c.1, c.2)) =
        cachedStateCandidates x rows ⟨j, hj⟩ r) :
    Refines w (destination (e, j, cnt, tot)) s (sampleCachedState x params rows depth ⟨j, hj⟩)
      (DestStateRel x s e j cnt tot (e.finish + 2 * count)
        (destNext e.beta e.gamma h.beta_pos (destPrior s.mem e j))) := by
  obtain ⟨β', γ', cap⟩ := params
  simp only at hβ hγ
  subst hβ hγ
  have h1 := destination_refines w s e j cnt tot count B h
  dsimp only at h1
  have h2 := h1.map_spec (R' := DestStateRel x s e j cnt tot (e.finish + 2 * count)
      (destNext e.beta e.gamma h.beta_pos (destPrior s.mem e j)))
    (fun vu => (⟨destNext e.beta e.gamma h.beta_pos (destPrior s.mem e j) vu.1,
      (vu.2.map (List.map (tagRow x s.mem e.wit))).toArray⟩ :
        StateSamples (Vector Bool x.states)))
    fun b o hb => ⟨b.1, b.2, rfl, hb⟩
  refine h2.of_eval_eq ?_
  rw [ProbComp.eval_map]
  exact eval_destTagSpec x ⟨e.beta, e.gamma, cap⟩ h.beta_pos rows depth ⟨j, hj⟩ s.mem _
    e.replicas e.oldRates e.oldMeta e.wit _ h.replicas_eq hprior fun r hr => hcands r hr _ _

/-! ## The destination loop -/

/-- The memory the destinations of a layer may change: the next layer's cache, bank metadata
and rates, and the scratch areas. -/
def LayerWrites (e : DestEnv) (count a : ℕ) : Prop :=
  (e.newCache ≤ a ∧ a < e.newRates + 2 * e.states) ∨ (e.stage ≤ a ∧ a < e.finish + 2 * count)

/-- The relation of the destination loop after `k` destinations: an aborted layer has `ok = 0`;
otherwise the next banks of the first `k` destinations decode to the partial layer, the counters
match, the new rates are bounded by `Bn`, and memory outside `LayerWrites` is unchanged. -/
def LayerRel (x : Instance) (s : Memory.State) (e : DestEnv) (count cap tot₀ Bn k : ℕ) :
    Option (SampleBanks (Vector Bool x.states)) → (ℕ × ℕ × ℕ × ℕ) × Memory.State → Prop
  | none, ((j, _, _, ok), t) => j = k ∧ ok = 0 ∧ t.frontier = s.frontier ∧
    ∀ a < e.newCache, t.mem a = s.mem a
  | some prev, ((j, cnt, tot, ok), t) => j = k ∧ ok = 1 ∧ tot = prev.total ∧ tot = tot₀ + cnt ∧
    cnt ≤ cap ∧ t.frontier = s.frontier ∧
    prev.rows = decodePrefix x e.replicas k t.mem e.newCache e.newMeta e.newRates ∧
    (∀ i < k, ∀ r < e.replicas, t.mem (e.newMeta + 2 * (e.replicas * i + r)) +
      t.mem (e.newMeta + 2 * (e.replicas * i + r) + 1) ≤ cnt) ∧
    (∀ i < k, 0 < t.mem (e.newRates + 2 * i) ∧
      t.mem (e.newRates + 2 * i) ≤ t.mem (e.newRates + 2 * i + 1) ∧
      t.mem (e.newRates + 2 * i + 1) ≤ Bn) ∧
    ∑ i ∈ Finset.range k, ∑ r ∈ Finset.range e.replicas,
      t.mem (e.newMeta + 2 * (e.replicas * i + r) + 1) = cnt ∧
    ∀ a < s.frontier, ¬LayerWrites e count a → t.mem a = s.mem a

theorem mul_add_lt_mul {m a b jj : ℕ} (hj : jj < m) (hab : a < b) : m * a + jj < m * b := by
  have := Nat.mul_le_mul_left m (show a + 1 ≤ b from hab)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-- The facts a layer needs about the current banks at a memory `t` of the layer. -/
structure LayerPre (x : Instance) (w : ℕ) (e : DestEnv) (rows : Array (StateSamples
    (Vector Bool x.states))) (depth j cnt count B : ℕ) (hj : j < x.states) (t : Memory.State) :
    Prop where
  pre : DestPre w e j cnt count B t
  prior : destPrior t.mem e j = cachedPredecessorRate x rows depth ⟨j, hj⟩
  cands : ∀ r < e.replicas, ∀ pn pd,
    (tagCandidates t.mem ⟨e.states, j, e.wit, e.stage, pn, pd⟩ e.replicas r e.oldRates
      e.oldMeta).map (fun c => (tagRow x t.mem e.wit c.1, c.2)) =
      cachedStateCandidates x rows ⟨j, hj⟩ r

/-- The bank written by a destination step decodes to its decoded state. -/
theorem decodeBankRow_dest (x : Instance) {s t : Memory.State} {e : DestEnv} {j cnt tot cnt' tot'
    scratchEnd : ℕ} {next : List (List ℕ) → Rate} {v u : List (List ℕ)} (hm : e.states = x.states)
    (h : DestRel s e j cnt tot scratchEnd next (v, u) ((cnt', tot'), t)) :
    decodeBankRow x e.replicas t.mem e.newCache e.newMeta e.newRates j =
      ⟨next v, (u.map (List.map (tagRow x s.mem e.wit))).toArray⟩ := by
  obtain ⟨-, -, -, -, -, -, hlen, hnum, hden, hbanks, -⟩ := h
  simp only [decodeBankRow, hnum, hden, decodeRate_eq, List.map_toArray]
  congr 2
  refine List.ext_getElem (by simp [hlen]) fun r h₁ h₂ => ?_
  simp only [List.length_map, List.length_range] at h₁
  have hr : r < u.length := by omega
  obtain ⟨hfirst, hcount, hrows⟩ := hbanks r hr
  simp only [List.getElem_map, List.getElem_range, hfirst, hcount, decodeBank]
  refine List.ext_getElem (by simp) fun kk k₁ k₂ => ?_
  simp only [List.length_map, List.length_range] at k₁
  simp only [List.getElem_map, List.getElem_range, tagRow]
  refine decodeRow_congr fun jj hjj => ?_
  have := hrows kk k₁ jj (by omega)
  rw [hm, getElem!_pos u[r] kk k₁] at this
  rw [this]
  split_ifs with h0 <;> simp [h0]

/-- **The first destinations of a layer.** The loop of `destLoopStep` over the first `n`
destinations is coupled with the first `n` steps of the fold of `sampleCachedLayer`, given the
facts about the current banks at every memory of the layer. -/
theorem destLoop_refines_upto (x : Instance) (params : SamplerParameters) (w : ℕ)
    (s : Memory.State) (e : DestEnv) (count B depth : ℕ)
    (current : SampleBanks (Vector Bool x.states))
    (hm : e.states = x.states) (hβ : params.batchSize = e.beta) (hγ : params.batches = e.gamma)
    (hcache : e.newCache + e.states * params.sampleCap ≤ e.newMeta)
    (hpre : ∀ j (hj : j < x.states), ∀ cnt ≤ params.sampleCap, ∀ t : Memory.State,
      t.frontier = s.frontier → (∀ a < s.frontier, ¬LayerWrites e count a → t.mem a = s.mem a) →
      LayerPre x w e current.rows depth j cnt count B hj t) (n : ℕ) (hn : n ≤ x.states) :
    Refines w (randIterate destLoopStep (e, params.sampleCap) n (0, 0, current.total, 1))
      s (loopSpec (finStep (layerFoldStep x params current depth)) 0 n
        (some ⟨#[], current.total⟩))
      (LayerRel x s e count params.sampleCap current.total (B * (e.beta + 2 * count)) n) := by
  have := Refines.iterate (w := w) (body := destLoopStep) (d := (e, params.sampleCap))
    (finStep (layerFoldStep x params current depth))
    (LayerRel x s e count params.sampleCap current.total (B * (e.beta + 2 * count)))
    x.states ?_ n 0
    (some ⟨#[], current.total⟩) (0, 0, current.total, 1) s (by omega)
    ⟨rfl, rfl, rfl, rfl, Nat.zero_le _, rfl, (decodePrefix_zero ..).symm,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      Finset.sum_range_zero _, fun _ _ _ => rfl⟩
  · rwa [Nat.zero_add] at this
  intro k hk v a t hrel
  obtain ⟨j, cnt, tot, ok⟩ := a
  simp only [finStep, dite_eq_left hk]
  cases v with
  | none =>
    obtain ⟨rfl, rfl, htf, hlow⟩ := hrel
    simp only [destLoopStep]
    exact Refines.pure ⟨rfl, rfl, htf, hlow⟩
  | some prev =>
    obtain ⟨rfl, rfl, htot, htot₀, hcnt, htf, hrows, hmeta, hrates, hsumk, hframe⟩ := hrel
    have hP := hpre j hk cnt hcnt t htf hframe
    have hd := hP.pre
    simp only [destLoopStep, one_ne_zero, ite_false, layerFoldStep]
    refine Refines.bind (destination_refines_state x params w t e j cnt tot count B depth
      current.rows hk hd hβ hγ hP.prior hP.cands) fun st _ o t' hst => ?_
    obtain ⟨cnt', tot'⟩ := o
    obtain ⟨v, u, rfl, hrel⟩ := hst
    have hrel' := hrel
    obtain ⟨hc', ht', hsum, hsv, htf', hvlen, hlen, hnum, hden, hbanks, hfr⟩ := hrel
    have hfold := foldl_length_toArray (u.map (List.map (tagRow x t.mem e.wit))) prev.total
    simp only [List.map_map, Function.comp_def, List.length_map] at hfold
    dsimp only
    rw [hfold, ← htot, ← ht']
    by_cases hc : tot' < params.sampleCap
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hfrt : e.finish + 2 * count < s.frontier := htf ▸ hd.finish_lt
      have l1 := hd.newCache_le
      have l2 := hd.newMeta_le
      have l3 := hd.newRates_le
      have l4 := hd.wit_le
      have l5 := hd.stage_le
      have l6 := hd.stageMeta_le
      have l7 := hd.totals_le
      have hmc : e.states * cnt' ≤ e.states * params.sampleCap :=
        Nat.mul_le_mul_left _ (by omega)
      have hmc' : e.states * cnt ≤ e.states * cnt' := Nat.mul_le_mul_left _ (by omega)
      have hkeep : ∀ a < s.frontier, ¬DestWrites e j cnt cnt' (e.finish + 2 * count) a →
          t'.mem a = t.mem a := fun a ha hw => hfr a (htf ▸ ha) hw
      have hmetaKeep : ∀ i < j, ∀ r < e.replicas,
          t'.mem (e.newMeta + 2 * (e.replicas * i + r)) =
            t.mem (e.newMeta + 2 * (e.replicas * i + r)) ∧
          t'.mem (e.newMeta + 2 * (e.replicas * i + r) + 1) =
            t.mem (e.newMeta + 2 * (e.replicas * i + r) + 1) := by
        intro i hi r hr
        have hRi : e.replicas * (i + 1) ≤ e.replicas * j := Nat.mul_le_mul_left _ hi
        rw [Nat.mul_add, Nat.mul_one] at hRi
        exact ⟨hkeep _ (by omega) fun hw => by unfold DestWrites at hw; omega,
          hkeep _ (by omega) fun hw => by unfold DestWrites at hw; omega⟩
      have hratesKeep : ∀ i < j, t'.mem (e.newRates + 2 * i) = t.mem (e.newRates + 2 * i) ∧
          t'.mem (e.newRates + 2 * i + 1) = t.mem (e.newRates + 2 * i + 1) := fun i hi =>
        ⟨hkeep _ (by omega) fun hw => by unfold DestWrites at hw; omega,
          hkeep _ (by omega) fun hw => by unfold DestWrites at hw; omega⟩
      refine Refines.pure ⟨rfl, rfl, rfl, by omega, by omega, htf'.trans htf, ?_, ?_, ?_, ?_, ?_⟩
      · rw [decodePrefix_succ, hrows, decodeBankRow_dest x hm hrel']
        refine congrArg (fun a : Array (StateSamples (Vector Bool x.states)) => a.push _) ?_
        simp only [decodePrefix, List.map_toArray]
        refine congrArg List.toArray (List.map_congr_left fun i hi => ?_)
        have hi := List.mem_range.mp hi
        refine (decodeBankRow_congr (hratesKeep i hi) (hmetaKeep i hi)
          fun r hr kk hkk jj hjj => ?_).symm
        · rw [← hm] at hjj ⊢
          have hb := hmeta i hi r hr
          have hlt : e.states * (t.mem (e.newMeta + 2 * (e.replicas * i + r)) + kk) + jj <
              e.states * cnt := mul_add_lt_mul (by omega) (by omega)
          exact hkeep _ (by omega) fun hw => by unfold DestWrites at hw; omega
      · intro i hi r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [(hmetaKeep i hi r hr).1, (hmetaKeep i hi r hr).2]
          have := hmeta i hi r hr
          omega
        · obtain ⟨hf, hl, -⟩ := hbanks r (by omega)
          rw [hf, hl]
          have := sum_take_add_length_le u (r := r) (by omega)
          omega
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [(hratesKeep i hi).1, (hratesKeep i hi).2]
          exact hrates i hi
        · rw [hnum, hden]
          have hpb : (destPrior t.mem e i).num ≤ B ∧ (destPrior t.mem e i).den ≤ B :=
            minimumFold_le hd.bound_pos fun i' hi' => by
              obtain ⟨g1, g2, g3⟩ := hd.rates i' hi'
              rw [(storedRate_num_den ⟨g1, g2⟩).1, (storedRate_num_den ⟨g1, g2⟩).2]
              exact ⟨g2.trans g3, g3⟩
          have hn := destNext_le (gamma := e.gamma) hd.beta_pos v hpb
          rw [← hd.replicas_eq, ← hvlen, replicaLengthSum_getD] at hn
          have hBn : B * (e.beta + (v.map List.length).sum) ≤ B * (e.beta + 2 * count) :=
            Nat.mul_le_mul_left _ (by omega)
          exact ⟨Rate.num_pos _, Rate.num_le_den _, hn.2.trans hBn⟩
      · rw [Finset.sum_range_succ, hc', ← hsumk]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun r hr => ?_
          exact (hmetaKeep i (Finset.mem_range.mp hi) r (Finset.mem_range.mp hr)).2
        · rw [← replicaLengthSum_getD, replicaLengthSum_finset, hlen]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr : r < u.length := by have := Finset.mem_range.mp hr; omega
          rw [(hbanks r hr).2.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr,
            Option.getD_some]
      · intro a ha hw
        rw [hkeep a ha fun hd' => hw (by unfold DestWrites at hd'; unfold LayerWrites; omega)]
        exact hframe a ha hw
    · rw [ite_eq_right hc, ite_eq_right hc]
      have l1 := hd.newCache_le; have l2 := hd.newMeta_le; have l3 := hd.newRates_le
      have l4 := hd.wit_le; have l5 := hd.stage_le; have l6 := hd.stageMeta_le
      have l7 := hd.totals_le; have l8 := hd.finish_lt
      refine Refines.pure ⟨rfl, rfl, htf'.trans htf, fun a ha => ?_⟩
      rw [hfr a (by omega) fun hw => by unfold DestWrites at hw; omega]
      exact hframe a (by rw [← htf]; omega) fun hw => by unfold LayerWrites at hw; omega


/-- **The destination loop.** The loop of `destLoopStep` over the destinations of a layer is
coupled with `sampleCachedLayer`, given the facts about the current banks at every memory of the
layer. -/
theorem destLoop_refines (x : Instance) (params : SamplerParameters) (w : ℕ) (s : Memory.State)
    (e : DestEnv) (count B depth : ℕ) (current : SampleBanks (Vector Bool x.states))
    (hm : e.states = x.states) (hβ : params.batchSize = e.beta) (hγ : params.batches = e.gamma)
    (hcache : e.newCache + e.states * params.sampleCap ≤ e.newMeta)
    (hpre : ∀ j (hj : j < x.states), ∀ cnt ≤ params.sampleCap, ∀ t : Memory.State,
      t.frontier = s.frontier → (∀ a < s.frontier, ¬LayerWrites e count a → t.mem a = s.mem a) →
      LayerPre x w e current.rows depth j cnt count B hj t) :
    Refines w (randIterate destLoopStep (e, params.sampleCap) x.states (0, 0, current.total, 1))
      s (sampleCachedLayer x params (some current) depth)
      (LayerRel x s e count params.sampleCap current.total (B * (e.beta + 2 * count))
        x.states) := by
  rw [sampleCachedLayer_eq_loopSpec]
  exact destLoop_refines_upto x params w s e count B depth current hm hβ hγ hcache hpre x.states
    le_rfl

end Cslib.Complexity.SharpNFA.Client
