/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Dest
import CslibFrontier.Probability.PMF.Bind

/-!
# The law of a destination step

`destination_refines` couples one destination step with its tag-level specification
`destTagSpec`: the staging passes of the replicas at the first-stage rate, the rate update from the
upper median of the batch totals, and the second passes at the updated rate.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The batch totals of the staged slice lengths, their upper median, and the updated rate. -/
def destNext (beta gamma : ℕ) (hbeta : 0 < beta) (prior : Rate) (v : List (List ℕ)) : Rate :=
  let values := replicaBatchTotals ⟨beta, gamma, 0⟩ fun r => (v.getD r []).length
  prior.update beta ((values.mergeSort (fun a b => decide (a ≤ b)))[values.length / 2]?.getD 0)
    hbeta

/-- The tag-level specification of a destination step: the staged tags of every replica, then
the retained tags of every replica. -/
def destTagSpec (mem : ℕ → ℕ) (se : StageEnv) (R beta gamma : ℕ) (hbeta : 0 < beta)
    (rates bankMeta : ℕ) (prior : Rate) : ProbComp (List (List ℕ) × List (List ℕ)) := do
  let v ← (List.range R).mapM fun r =>
    normalize prior.value (tagCandidates mem se R r rates bankMeta)
  let u ← (List.range R).mapM fun r =>
    normalize (destNext beta gamma hbeta prior v).value
      ((v.getD r []).map fun t => (t, prior.value))
  Pure.pure (v, u)

/-- The memory regions a destination step may change: the next banks of the destination, its
rate, and the scratch areas from `stage` on (below `scratchEnd`). -/
def DestWrites (e : DestEnv) (j cnt cnt' scratchEnd a : ℕ) : Prop :=
  (e.newCache + e.states * cnt ≤ a ∧ a < e.newCache + e.states * cnt') ∨
    (e.newMeta + 2 * (e.replicas * j) ≤ a ∧ a < e.newMeta + 2 * (e.replicas * j + e.replicas)) ∨
    (e.newRates + 2 * j ≤ a ∧ a < e.newRates + 2 * j + 2) ∨ (e.stage ≤ a ∧ a < scratchEnd)

/-- The outcome of a destination step with staged tags `v` and retained tags `u`. -/
def DestRel (s : Memory.State) (e : DestEnv) (j cnt tot scratchEnd : ℕ)
    (next : List (List ℕ) → Rate) :
    List (List ℕ) × List (List ℕ) → (ℕ × ℕ) × Memory.State → Prop
  | (v, u), ((cnt', tot'), t) => cnt' = cnt + (u.map List.length).sum ∧
    tot' = tot + (u.map List.length).sum ∧ (u.map List.length).sum ≤ (v.map List.length).sum ∧
    e.finish + (v.map List.length).sum ≤ scratchEnd ∧ t.frontier = s.frontier ∧
    v.length = e.replicas ∧ u.length = e.replicas ∧
    t.mem (e.newRates + 2 * j) = (next v).num ∧ t.mem (e.newRates + 2 * j + 1) = (next v).den ∧
    NewBanksHold e j cnt u s.mem t.mem ∧
    ∀ a < s.frontier, ¬DestWrites e j cnt cnt' scratchEnd a → t.mem a = s.mem a

theorem replicaLengthSum_getD {τ : Type} (v : List (List τ)) :
    replicaLengthSum (fun r => (v.getD r []).length) 0 v.length = (v.map List.length).sum := by
  rw [replicaLengthSum_eq_sum]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_map, List.length_range] at h₁
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁]

theorem replicaBatchTotals_congr (params : SamplerParameters) {f g : ℕ → ℕ}
    (h : ∀ r < params.batches * params.batchSize, f r = g r) :
    replicaBatchTotals params f = replicaBatchTotals params g := by
  unfold replicaBatchTotals
  congr 1
  funext b
  refine Finset.sum_congr rfl fun q hq => h _ ?_
  have hb := b.isLt
  have hq := Finset.mem_range.mp hq
  calc b.val * params.batchSize + q < b.val * params.batchSize + params.batchSize := by omega
    _ = (b.val + 1) * params.batchSize := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hb

theorem mem_support_mapM_range {τ : Type} (f : ℕ → ProbComp τ) :
    ∀ (n : ℕ) {v : List τ}, v ∈ (ProbComp.eval ((List.range n).mapM f)).support →
      v.length = n ∧ ∀ r (hr : r < v.length), v[r] ∈ (ProbComp.eval (f r)).support
  | 0, v, hv => by
    simp only [List.range_zero, List.mapM_nil, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hv
    subst hv
    exact ⟨rfl, fun r hr => absurd hr (by simp)⟩
  | n + 1, v, hv => by
    rw [List.range_succ, List.mapM_append, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hv
    obtain ⟨l, hl, hv⟩ := hv
    simp only [List.mapM_cons, List.mapM_nil, bind_pure_comp, ProbComp.eval_map,
      ProbComp.eval_bind, PMF.support_map, Set.mem_image, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨l', ⟨x, hx, y, rfl, rfl⟩, rfl⟩ := hv
    obtain ⟨hlen, hl⟩ := mem_support_mapM_range f n hl
    refine ⟨by simp [hlen], fun r hr => ?_⟩
    simp only [List.length_append, List.length_singleton] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : r < l.length + 1) with hr' | rfl
    · rw [List.getElem_append_left hr']
      exact hl r hr'
    · simpa [hlen] using hx

/-- The upper median of the batch totals is at most the sum of all replica lengths. -/
theorem median_batchTotals_le (beta gamma : ℕ) (f : ℕ → ℕ) :
    let values := replicaBatchTotals ⟨beta, gamma, 0⟩ f
    (values.mergeSort (fun a b => decide (a ≤ b)))[values.length / 2]?.getD 0 ≤
      replicaLengthSum f 0 (gamma * beta) := by
  intro values
  cases hx : (values.mergeSort (fun a b => decide (a ≤ b)))[values.length / 2]? with
  | none => exact Nat.zero_le _
  | some a =>
    have ha : a ∈ values := List.mem_mergeSort.mp (List.mem_of_getElem? hx)
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp ha
    refine replicaLengthSum_window_le f ?_
    calc b.val * beta + beta = (b.val + 1) * beta := by ring
      _ ≤ gamma * beta := Nat.mul_le_mul_right _ b.isLt

theorem destNext_le {beta gamma B : ℕ} (hbeta : 0 < beta) {prior : Rate} (v : List (List ℕ))
    (hp : prior.num ≤ B ∧ prior.den ≤ B) :
    (destNext beta gamma hbeta prior v).num ≤
        B * (beta + replicaLengthSum (fun r => (v.getD r []).length) 0 (gamma * beta)) ∧
      (destNext beta gamma hbeta prior v).den ≤
        B * (beta + replicaLengthSum (fun r => (v.getD r []).length) 0 (gamma * beta)) := by
  have hm := median_batchTotals_le beta gamma (fun r => (v.getD r []).length)
  unfold destNext Rate.update
  dsimp only at hm ⊢
  split_ifs
  · exact ⟨Nat.mul_le_mul hp.1 (by omega), Nat.mul_le_mul hp.2 (by omega)⟩
  · exact ⟨hp.1.trans (Nat.le_mul_of_pos_right _ (by omega)),
      hp.2.trans (Nat.le_mul_of_pos_right _ (by omega))⟩

theorem NewBanksHold.congr_src {e : DestEnv} {j cnt : ℕ} {u : List (List ℕ)}
    {src src' mem : ℕ → ℕ} (h : NewBanksHold e j cnt u src mem)
    (hs : ∀ r (hr : r < u.length), ∀ kk < u[r].length, ∀ jj < e.states,
      src (e.wit + e.states * u[r][kk]! + jj) = src' (e.wit + e.states * u[r][kk]! + jj)) :
    NewBanksHold e j cnt u src' mem := fun r hr => by
  obtain ⟨h1, h2, h3⟩ := h r hr
  exact ⟨h1, h2, fun kk hkk jj hjj => (h3 kk hkk jj hjj).trans (by rw [hs r hr kk hkk jj hjj])⟩

/-- The precondition of a destination step: the current banks, the layout of the scratch areas
and of the next banks, and word bounds. -/
structure DestPre (w : ℕ) (e : DestEnv) (j cnt count B : ℕ) (s : Memory.State) : Prop where
  states_pos : 0 < e.states
  beta_pos : 0 < e.beta
  replicas_eq : e.replicas = e.gamma * e.beta
  front : Fits w s.frontier
  states_fit : Fits w (e.states + 1)
  minFits : MinimumRateFits w
    (e.states, e.liveRow, e.colF + e.states * j, e.colT + e.states * j, e.oldRates) s
  rates : ∀ i < e.states, 0 < s.mem (e.oldRates + 2 * i) ∧
    s.mem (e.oldRates + 2 * i) ≤ s.mem (e.oldRates + 2 * i + 1) ∧
    s.mem (e.oldRates + 2 * i + 1) ≤ B
  bound_pos : 1 ≤ B
  prod_fit : Fits w (B * B * (e.beta + 2 * count))
  reads : ∀ r < e.replicas,
    StageReads s.mem ⟨e.states, j, e.wit, e.stage, 0, 0⟩ e.replicas r e.oldRates e.oldMeta
  banks : ∀ r < e.replicas, ∀ i < e.states, s.mem (e.oldMeta + 2 * (e.replicas * i + r)) +
    s.mem (e.oldMeta + 2 * (e.replicas * i + r) + 1) ≤ count
  total : replicaTotal s.mem e.states e.replicas e.replicas e.oldMeta ≤ count
  wit_le : e.wit + e.states * (2 * count) ≤ e.stage
  stage_le : e.stage + 2 * count + 1 ≤ e.stageMeta
  stageMeta_le : e.stageMeta + 2 * e.replicas + 1 ≤ e.totals
  totals_le : e.totals + e.gamma ≤ e.finish
  finish_lt : e.finish + 2 * count < s.frontier
  newCache_le : e.newCache + e.states * (cnt + 2 * count) ≤ e.newMeta
  newMeta_le : e.newMeta + 2 * (e.replicas * j + e.replicas) ≤ e.newRates
  newRates_le : e.newRates + 2 * j + 2 ≤ e.wit
  cnt_fit : Fits w (cnt + 2 * count)

/-- **A destination step.** It is coupled with its tag-level specification at the first-stage
rate computed from the current banks. -/
theorem destination_refines (w : ℕ) (s : Memory.State) (e : DestEnv) (j cnt tot count B : ℕ)
    (h : DestPre w e j cnt count B s) :
    let elig : ℕ → Bool := fun i => s.mem (e.liveRow + i) ≠ 0 &&
      (s.mem (e.colF + e.states * j + i) ≠ 0 || s.mem (e.colT + e.states * j + i) ≠ 0)
    let prior := minimumFold elig (storedRate s.mem e.oldRates) e.states
    let se : StageEnv := ⟨e.states, j, e.wit, e.stage, prior.num, prior.den⟩
    Refines w (destination (e, j, cnt, tot)) s
      (destTagSpec s.mem se e.replicas e.beta e.gamma h.beta_pos e.oldRates e.oldMeta prior)
      (DestRel s e j cnt tot (e.finish + 2 * count)
        (destNext e.beta e.gamma h.beta_pos prior)) := by
  intro elig prior se
  have hmin := minimumRate_spec h.minFits h.front
  obtain ⟨hvh, -, -, hres, hst⟩ := framedTriple_iff_realization.mp hmin
  have hpb : prior.num ≤ B ∧ prior.den ≤ B :=
    minimumFold_le h.bound_pos fun i hi => by
      obtain ⟨h1, h2, h3⟩ := h.rates i hi
      rw [(storedRate_num_den ⟨h1, h2⟩).1, (storedRate_num_den ⟨h1, h2⟩).2]
      exact ⟨h2.trans h3, h3⟩
  have hBB : B * B ≤ B * B * (e.beta + 2 * count) :=
    Nat.le_mul_of_pos_right _ (by have := h.beta_pos; omega)
  have hstage := stageLoop_refines w s se prior ⟨rfl, rfl⟩ e.replicas e.oldRates e.oldMeta
    e.stageMeta (fun r hr => h.reads r hr) h.states_pos h.states_fit h.front
    (fun i hi => by
      obtain ⟨h1, h2, h3⟩ := h.rates i hi
      have hp1 := prior.num_pos
      have hp2 := prior.den_pos
      refine ⟨Nat.succ_le_of_lt (Nat.mul_pos h1 hp2),
        h.prod_fit.of_le (le_trans ?_ hBB), h.prod_fit.of_le (le_trans ?_ hBB)⟩
      · exact Nat.mul_le_mul (h2.trans h3) hpb.2
      · exact Nat.mul_le_mul hpb.1 h3)
    (by have := h.total; have := h.stage_le; dsimp only [se]; omega)
    (by have := h.stageMeta_le; have := h.totals_le; have := h.finish_lt; omega)
  dsimp only [destination]
  refine Refines.lift_bind hvh ?_
  rw [hres, hst]
  refine Refines.bind hstage fun v hv a t1 hrel => ?_
  dsimp only [destTail]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨rfl, hvlen, hc, hcle, htf, hbelow, habove, hstaged⟩ := hrel
  have hRγβ := h.replicas_eq
  have hsumv : (v.map List.length).sum ≤ 2 * count := by
    have := h.total; dsimp only [se] at hcle; omega
  -- The recorded slice lengths.
  have hlens : ∀ r < e.replicas, lengthAt t1.mem (e.stageMeta + 1) r = (v.getD r []).length :=
    fun r hr => by
      rw [lengthAt, show e.stageMeta + 1 + 2 * r = e.stageMeta + 2 * r + 1 by ring,
        (hstaged r (by omega)).2.1, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hlsum : replicaLengthSum (lengthAt t1.mem (e.stageMeta + 1)) 0
      (e.gamma * e.beta) = (v.map List.length).sum := by
    rw [← hRγβ, ← hvlen, ← replicaLengthSum_getD]
    exact Finset.sum_congr rfl fun r hr => by
      simp only [Nat.zero_add]
      exact hlens r (by simpa [hvlen] using hr)
  have hfr1 : Fits w t1.frontier := htf ▸ h.front
  have hfitsum : Fits w (replicaLengthSum (lengthAt t1.mem (e.stageMeta + 1)) 0
      (e.gamma * e.beta)) := by
    rw [hlsum]; exact h.cnt_fit.of_le (by omega)
  have hbetafit : Fits w e.beta := h.prod_fit.of_le ((Nat.le_add_right _ _).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos h.bound_pos h.bound_pos)))
  have hgt := groupTotals_spec (w := w) (s := t1) (lens := e.stageMeta + 1) (beta := e.beta)
    (gamma := e.gamma) (totals := e.totals)
    ⟨by have := h.stageMeta_le; have := h.totals_le; have := h.finish_lt; omega,
      by have := h.totals_le; have := h.finish_lt; omega, Or.inr (by have := h.stageMeta_le; omega),
      hfitsum, hbetafit⟩ hfr1
  obtain ⟨hvg, -, hmodg, -, hfg, htot⟩ := framedTriple_iff_realization.mp hgt.2
  refine Refines.lift_bind hvg ?_
  set t2 := (Memory.spec 0).clientState t1
    (groupTotals (e.stageMeta + 1, e.beta, e.gamma, e.totals)) with ht2
  have hfr2 : t2.frontier = s.frontier := hfg.trans htf
  have hmed := rankMedian_spec (w := w) (s := t2) (totals := e.totals) (n := e.gamma)
    (by rw [hfr2]; have := h.totals_le; have := h.finish_lt; omega) (hfr2 ▸ h.front)
  obtain ⟨hvm, -, -, hmres, hmst⟩ := framedTriple_iff_realization.mp hmed
  refine Refines.lift_bind hvm ?_
  have hvals : valuesAt t2.mem e.totals e.gamma =
      replicaBatchTotals ⟨e.beta, e.gamma, 0⟩ fun r => (v.getD r []).length := by
    rw [valuesAt_groupTotals ⟨e.beta, e.gamma, 0⟩ htot]
    exact replicaBatchTotals_congr _ fun r hr => hlens r (by simpa [hRγβ] using hr)
  rw [hmres, hmst, hvals]
  rw [rateUpdate_eq prior h.beta_pos]
  refine Refines.lift_bind (q := Pure.pure _) trivial ?_
  have hnext := destNext_le (gamma := e.gamma) h.beta_pos v hpb
  have hS : replicaLengthSum (fun r => (v.getD r []).length) 0 (e.gamma * e.beta) =
      (v.map List.length).sum := by rw [← hRγβ, ← hvlen, replicaLengthSum_getD]
  rw [hS] at hnext
  have hBn : B * (e.beta + (v.map List.length).sum) ≤ B * B * (e.beta + 2 * count) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h.bound_pos).trans'
      (by rw [Nat.one_mul]; omega))
  set next := destNext e.beta e.gamma h.beta_pos prior v with hnextdef
  have hwr1 : e.newRates + 2 * j < t2.frontier := by
    have := h.newRates_le; have := h.wit_le; have := h.stage_le; have := h.stageMeta_le
    have := h.totals_le; have := h.finish_lt; omega
  refine Refines.lift_bind ⟨⟨hwr1, h.prod_fit.of_le (hnext.1.trans hBn)⟩, trivial⟩ ?_
  refine Refines.lift_bind ⟨⟨show e.newRates + 2 * j + 1 < t2.frontier by
    have := h.newRates_le; have := h.wit_le; have := h.stage_le; have := h.stageMeta_le
    have := h.totals_le; have := h.finish_lt; omega,
    h.prod_fit.of_le (hnext.2.trans hBn)⟩, trivial⟩ ?_
  rw [clientState_write, clientState_write]
  set t3 : Memory.State := ⟨Function.update (Function.update t2.mem (e.newRates + 2 * j)
    next.num) (e.newRates + 2 * j + 1) next.den, t2.frontier⟩ with ht3
  have hfr3 : t3.frontier = s.frontier := hfr2
  obtain ⟨-, hvsupp⟩ := mem_support_mapM_range _ e.replicas hv
  have htags : ∀ r (hr : r < v.length), ∀ tag ∈ v[r], tag < 2 * count := fun r hr tag ht => by
    have hsub := normalize_sublist _ _ (hvsupp r hr)
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (hsub.subset ht)
    exact tagCandidates_lt (h.banks r (by omega)) hc'
  -- Below the totals and away from the new rates, the memory is the staged memory `t1`.
  have h31 : ∀ a < e.totals, (a < e.newRates + 2 * j ∨ e.newRates + 2 * j + 2 ≤ a) →
      t3.mem a = t1.mem a := fun a ha hr => by
    rw [ht3]
    dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hmodg.mem_eq_of_not_mem (by rw [htf]; have := h.totals_le; have := h.finish_lt; omega)
      (by simp only [Set.mem_Ico]; omega)
  have hstaged3 : StagedHold e.stage e.stageMeta v t3.mem := fun r hr => by
    obtain ⟨g1, g2, g3⟩ := hstaged r hr
    have hpre := sum_take_add_length_le v hr
    have hl := h.newRates_le; have hw := h.wit_le; have hst := h.stage_le
    have hsm := h.stageMeta_le
    refine ⟨?_, ?_, fun kk hkk => ?_⟩
    · rw [h31 _ (by omega) (by omega), g1]
    · rw [h31 _ (by omega) (by omega), g2]
    · rw [h31 _ (by omega) (by omega), g3 kk hkk]
  have hfin := finishLoop_refines w t3 e j next prior v cnt tot count (by omega) hstaged3 htags
    hsumv (hfr3 ▸ h.front) h.wit_le (by have := h.stage_le; omega)
    (by have := h.stageMeta_le; have := h.totals_le; omega) (by rw [hfr3]; exact h.finish_lt)
    h.newCache_le (by have := h.newMeta_le; have := h.newRates_le; omega) h.cnt_fit
  refine Refines.bind hfin fun u hu a t4 hrel2 => Refines.pure ?_
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨rfl, hulen, hcnt, husum, htot', htf4, hsame4, hbanks4⟩ := hrel2
  have hvtake : (v.take e.replicas) = v := List.take_of_length_le (by omega)
  rw [hvtake] at husum
  have hl := h.newRates_le; have hw := h.wit_le; have hst := h.stage_le
  have hsm := h.stageMeta_le; have htl := h.totals_le; have hfl := h.finish_lt
  have hnm := h.newMeta_le; have hnc := h.newCache_le
  have hmc : e.states * a2 ≤ e.states * (cnt + 2 * count) := Nat.mul_le_mul_left _ (by omega)
  -- The rates and the region above the new rows are untouched by the finishing loop.
  have h43 : ∀ a < s.frontier, ¬(e.finish ≤ a ∧ a < e.finish + 2 * count) →
      (a < e.newCache + e.states * cnt ∨ e.newCache + e.states * a2 ≤ a) →
      (a < e.newMeta + 2 * (e.replicas * j) ∨
        e.newMeta + 2 * (e.replicas * j + e.replicas) ≤ a) → t4.mem a = t3.mem a :=
    fun a ha hf hc hm => hsame4 a (by rw [hfr3]; exact ha) (by omega) hc hm
  refine ⟨hcnt, htot', husum, by omega, htf4.trans hfr3, hvlen, hulen,
    ?_, ?_, ?_, fun a ha hnot => ?_⟩
  · rw [h43 _ (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)), ht3]
    dsimp only
    rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [h43 _ (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)), ht3]
    dsimp only
    rw [Function.update_self]
  · refine hbanks4.congr_src fun r hr kk hkk jj hjj => ?_
    have hsub : u[r].Sublist (v[r]'(by omega)) := by
      have := normalize_sublist _ _ ((mem_support_mapM_range _ e.replicas hu).2 r hr)
      rwa [List.map_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some, show (Prod.fst ∘ fun t : ℕ => (t, prior.value)) = id from rfl,
        List.map_id] at this
    have htag : u[r][kk]! < 2 * count := by
      rw [getElem!_pos u[r] kk hkk]
      exact htags r (by omega) _ (hsub.subset (List.getElem_mem hkk))
    have hwa : e.wit + e.states * u[r][kk]! + jj < e.stage := by
      have : e.states * (u[r][kk]! + 1) ≤ e.states * (2 * count) :=
        Nat.mul_le_mul_left _ htag
      rw [Nat.mul_succ] at this
      omega
    rw [h31 _ (by omega) (by omega), hbelow _ hwa]
  · simp only [DestWrites, not_or, not_and, not_lt] at hnot
    obtain ⟨n1, n2, n3, n4⟩ := hnot
    have c1 : a < e.newCache + e.states * cnt ∨ e.newCache + e.states * a2 ≤ a := by
      by_cases h' : e.newCache + e.states * cnt ≤ a
      · exact Or.inr (n1 h')
      · exact Or.inl (by omega)
    have c2 : a < e.newMeta + 2 * (e.replicas * j) ∨
        e.newMeta + 2 * (e.replicas * j + e.replicas) ≤ a := by
      by_cases h' : e.newMeta + 2 * (e.replicas * j) ≤ a
      · exact Or.inr (n2 h')
      · exact Or.inl (by omega)
    have c3 : a < e.newRates + 2 * j ∨ e.newRates + 2 * j + 2 ≤ a := by
      by_cases h' : e.newRates + 2 * j ≤ a
      · exact Or.inr (n3 h')
      · exact Or.inl (by omega)
    rw [h43 a ha (fun h' => by have := n4 (by omega); omega) c1 c2]
    by_cases hlow : a < e.stage
    · rw [h31 a (by omega) c3]
      exact hbelow a hlow
    · have hhi := n4 (by omega)
      rw [ht3]
      dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hmodg.mem_eq_of_not_mem (by rw [htf]; exact ha) (by simp only [Set.mem_Ico]; omega),
        habove a (by dsimp only [se]; omega) (Or.inr (by omega))]

/-! ## The decoded law -/

theorem mapM_map_comm {α β γ : Type} (l : List α) (g : α → ProbComp β) (f : β → γ) :
    l.mapM (fun a => f <$> g a) = List.map f <$> l.mapM g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mapM_cons, ih, map_bind, bind_map_left, List.map_cons, Functor.map_map,
      bind_pure_comp]

theorem mapM_eq_mapM_range {α β : Type} (l : List (List α)) (g : List α → ProbComp β) :
    l.mapM g = (List.range l.length).mapM fun r => g (l.getD r []) := by
  conv_lhs => rw [show l = (List.range l.length).map (fun r => l.getD r []) from
    List.ext_getElem (by simp) fun i h₁ h₂ => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁]]
  rw [List.mapM_map]
  rfl

theorem mapM_congr_mem {α β : Type} {l : List α} {f g : α → ProbComp β}
    (h : ∀ a ∈ l, f a = g a) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- **The law of a destination step.** Decoded through the witness rows, the tag-level
specification is `sampleCachedState`. -/
theorem eval_destTagSpec (x : Instance) (params : SamplerParameters) (hbatch : 0 < params.batchSize)
    (rows : Array (StateSamples (Vector Bool x.states))) (depth : ℕ) (j : Fin x.states)
    (mem : ℕ → ℕ) (se : StageEnv) (R rates bankMeta wit : ℕ) (prior : Rate)
    (hR : R = params.batches * params.batchSize)
    (hprior : prior = cachedPredecessorRate x rows depth j)
    (hcands : ∀ r < R, (tagCandidates mem se R r rates bankMeta).map
      (fun e => (tagRow x mem wit e.1, e.2)) = cachedStateCandidates x rows j r) :
    (ProbComp.eval (destTagSpec mem se R params.batchSize params.batches hbatch rates bankMeta
        prior)).map (fun vu => (⟨destNext params.batchSize params.batches hbatch prior vu.1,
          (vu.2.map (List.map (tagRow x mem wit))).toArray⟩ :
            StateSamples (Vector Bool x.states))) =
      ProbComp.eval (sampleCachedState x params rows depth j) := by
  set φ := tagRow x mem wit
  have hstaged : (List.range (params.batchSize * params.batches)).mapM
      (fun r => normalize prior.value (cachedStateCandidates x rows j r)) =
      List.map (List.map φ) <$> (List.range R).mapM
        (fun r => normalize prior.value (tagCandidates mem se R r rates bankMeta)) := by
    rw [← mapM_map_comm, Nat.mul_comm, ← hR]
    refine mapM_congr_mem fun r hr => ?_
    rw [← hcands r (List.mem_range.mp hr), ← normalize_map]
  rw [sampleCachedState_eq x params rows depth j hbatch, ← hprior]
  dsimp only
  rw [hstaged, bind_map_left, destTagSpec, ← ProbComp.eval_map]
  simp only [map_bind, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_
  obtain ⟨hvlen, -⟩ := mem_support_mapM_range _ R hv
  have hlen : ∀ r, ((v.map (List.map φ))[r]?.getD []).length = (v.getD r []).length := by
    intro r
    rw [List.getElem?_map, List.getD_eq_getElem?_getD]
    cases v[r]? <;> simp
  have hnext : prior.update params.batchSize
      (((replicaBatchTotals params fun r => ((v.map (List.map φ))[r]?.getD []).length).mergeSort
        fun a b => decide (a ≤ b))[(replicaBatchTotals params fun r =>
          ((v.map (List.map φ))[r]?.getD []).length).length / 2]?.getD 0) hbatch =
      destNext params.batchSize params.batches hbatch prior v := by
    simp only [hlen]
    rfl
  rw [hnext, mapM_eq_mapM_range, List.length_map, hvlen]
  have hgetD : ∀ r, (v.map (List.map φ)).getD r [] = (v.getD r []).map φ := by
    intro r
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases v[r]? <;> rfl
  have hfin : (List.range R).mapM (fun r => normalize
      (destNext params.batchSize params.batches hbatch prior v).value
        (((v.map (List.map φ)).getD r []).map fun s => (s, prior.value))) =
      List.map (List.map φ) <$> (List.range R).mapM (fun r => normalize
        (destNext params.batchSize params.batches hbatch prior v).value
          ((v.getD r []).map fun t => (t, prior.value))) := by
    rw [← mapM_map_comm]
    refine mapM_congr_mem fun r _ => ?_
    rw [normalize_map, hgetD, List.map_map, List.map_map]
    rfl
  rw [hfin, ProbComp.eval_map, PMF.bind_map]
  rfl

end Cslib.Complexity.SharpNFA.Client
