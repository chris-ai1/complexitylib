/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.DestFull
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.CoreRun
import CslibFrontier.Tactic.RealizeRand

/-!
# Certificates of the layers and the core run

## Main results

* `realizes_destLoopStep`: one destination of a layer with the cap check.
-/

@[expose] public section
namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## The destination loop of a layer -/

/-- The domain of `destLoopStep`: the destination step's, unless the layer was aborted. -/
def DestLoopFits (w : ℕ) : (DestEnv × ℕ) × (ℕ × ℕ × ℕ × ℕ) → Memory.State → Prop
  | ((e, _), (j, cnt, tot, ok)), s => Fits w (j + 1) ∧ (ok ≠ 0 → DestFits w (e, j, cnt, tot) s)

theorem realizes_destLoopStep :
    RealizesRand .exact destLoopStep WordEncoding.encode WordEncoding.encode DestLoopFits
      (fun d s => if d.2.2.2.2 = 0 then 0 else destTime d.1.1 s.mem)
      (fun d s => if d.2.2.2.2 = 0 then 0 else destTime d.1.1 s.mem) := by
  realize [realizes_destination]
  all_goals
    obtain ⟨⟨e, cap⟩, ⟨j, cnt, tot, ok⟩⟩ := d
    obtain ⟨hj, hd⟩ := h
    dsimp only at *
  · exact hj
  · exact hd hc
  · intro a s' _
    split_ifs
    · exact ⟨hj, hj.of_le (by omega)⟩
    · exact hj


/-! ## One layer -/

/-- The facts one layer needs: the layout, the parameters, the bank facts of the current banks
`cur` with `count` samples and rates bounded by `B`, and room for the words. -/
structure LayerHyp (w : ℕ) (x : Instance) (params : SamplerParameters) (e : DestEnv)
    (cols : Bool → ℕ) (oldCache live n d count tot B : ℕ)
    (cur : SampleBanks (Vector Bool x.states)) (s : Memory.State) : Prop where
  layout : LayerLayout x e cols oldCache live n d params.sampleCap s.frontier
  beta_eq : params.batchSize = e.beta
  gamma_eq : params.batches = e.gamma
  replicas_eq : e.replicas = e.gamma * e.beta
  beta_pos : 0 < e.beta
  count_le : count ≤ params.sampleCap
  bound_pos : 1 ≤ B
  states_fit : Fits w (x.states + 1)
  prod_fit : Fits w (B * B * (e.beta + 2 * params.sampleCap))
  cap_fit : Fits w (3 * params.sampleCap + 1)
  tot_eq : tot = cur.total
  tot_fit : Fits w (tot + params.sampleCap + 2 * count)
  bank : BankFacts x e.replicas count B cols live n oldCache e.oldMeta e.oldRates cur.rows s.mem

/-- The domain of `layerRun`: an aborted run, or the facts of a running layer. -/
def LayerFits (w : ℕ) : (DestEnv × ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.State → Prop
  | ((e, oldCache, cap), (count, tot, ok)), s => ok = 0 ∨ (ok = 1 ∧
    ∃ (x : Instance) (params : SamplerParameters) (cols : Bool → ℕ) (live n d B : ℕ)
      (cur : SampleBanks (Vector Bool x.states)), params.sampleCap = cap ∧
      LayerHyp w x params e cols oldCache live n d count tot B cur s)

/-- The time budget of a running layer with `count` samples. -/
def layerCost (e : DestEnv) (count : ℕ) : ℕ :=
  64 * (e.states + 1) ^ 2 * (count + e.replicas + e.gamma * e.gamma + 1)

/-- The states the destination loop of a running layer reaches after the extensions: an aborted
layer, or the next destination in its domain over current banks of at most `count` samples. -/
theorem layer_reached {w : ℕ} {x : Instance} {params : SamplerParameters} {e : DestEnv}
    {cols : Bool → ℕ} {oldCache live n d count tot B : ℕ}
    {cur : SampleBanks (Vector Bool x.states)} {s : Memory.State}
    (hH : LayerHyp w x params e cols oldCache live n d count tot B cur s)
    (hfront : Fits w s.frontier) {j : ℕ} (hj : j < x.states) {b : ℕ × ℕ × ℕ × ℕ}
    {t : Memory.State}
    (hb : (b, t) ∈ (runAt w (randIterate destLoopStep (e, params.sampleCap) j (0, 0, tot, 1))
      ((Memory.spec 0).clientState s
        (prepareExtensions ⟨e.states, e.colF, e.colT, oldCache, e.wit, count⟩))).support) :
    b.1 = j ∧ (b.2.2.2 = 0 ∨ (b.2.2.2 = 1 ∧ DestFits w (e, b.1, b.2.1, b.2.2.1) t ∧
      layerSamples t.mem e ≤ count)) := by
  have hm := hH.layout.states
  have hF := hH.layout.colF; have hT := hH.layout.colT
  obtain ⟨-, -, hf1, -, hpre⟩ := layerRun_extensions x params w s e cols oldCache live n d
    count B cur hH.layout hH.gamma_eq hH.replicas_eq hH.beta_pos hH.count_le hH.bound_pos hfront
    hH.states_fit hH.prod_fit hH.cap_fit hH.bank
  rw [hm, ← hF, ← hT] at hb
  have hcache : e.newCache + e.states * params.sampleCap ≤ e.newMeta := by
    have := hH.layout.newCache_le
    have : e.states * params.sampleCap ≤ e.states * (3 * params.sampleCap) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← hm] at *
    omega
  have href := destLoop_refines_upto x params w _ e count B d cur hm hH.beta_eq hH.gamma_eq
    hcache (fun j hj cnt hcnt t htf ht => hpre j hj cnt hcnt t (htf.trans hf1)
      fun a ha hw => ht a (hf1 ▸ ha) hw) j hj.le
  rw [← hH.tot_eq] at href
  obtain ⟨v, -, hrel⟩ := href.exists_of_mem_support hb
  obtain ⟨j', cnt, tot', ok⟩ := b
  cases v with
  | none =>
    obtain ⟨rfl, rfl, -⟩ := hrel
    exact ⟨rfl, Or.inl rfl⟩
  | some prev =>
    obtain ⟨rfl, rfl, -, htot₀, hcnt, htf, -, -, -, -, hframe⟩ := hrel
    refine ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
    have hP := (hpre j' hj cnt hcnt t (htf.trans hf1) fun a ha hw => hframe a (hf1 ▸ ha) hw).pre
    exact ⟨⟨count, B, hP, hH.tot_fit.of_le (by dsimp only; omega)⟩, hP.total⟩

theorem layer_iterationMax {w : ℕ} {x : Instance} {params : SamplerParameters} {e : DestEnv}
    {cols : Bool → ℕ} {oldCache live n d count tot B : ℕ}
    {cur : SampleBanks (Vector Bool x.states)} {s : Memory.State}
    (hH : LayerHyp w x params e cols oldCache live n d count tot B cur s)
    (hfront : Fits w s.frontier) :
    iterationMax (randIterate destLoopStep (e, params.sampleCap))
      (fun b t => if b.2.2.2 = 0 then 0 else destTime e t.mem) e.states (0, 0, tot, 1)
      ((Memory.spec 0).clientState s
        (prepareExtensions ⟨e.states, e.colF, e.colT, oldCache, e.wit, count⟩)) ≤
      32 * (e.states + 1) * (count + e.replicas + e.gamma * e.gamma + 1) := by
  have hm := hH.layout.states
  exact Finset.sup_le fun j hj => (pathMax_le_iff (w := w)).mpr fun b t hb => by
      obtain ⟨-, h0 | ⟨-, -, hls⟩⟩ :=
        layer_reached hH hfront (hm ▸ Finset.mem_range.mp hj) hb
      · simp only [h0, ite_true]; exact Nat.zero_le _
      · split_ifs
        · exact Nat.zero_le _
        · unfold destTime
          exact Nat.mul_le_mul_left _ (by omega)

theorem layer_time {w : ℕ} {x : Instance} {params : SamplerParameters} {e : DestEnv}
    {cols : Bool → ℕ} {oldCache live n d count tot B : ℕ}
    {cur : SampleBanks (Vector Bool x.states)} {s : Memory.State}
    (hH : LayerHyp w x params e cols oldCache live n d count tot B cur s)
    (hfront : Fits w s.frontier) :
    memoryCost (prepareExtensions ⟨e.states, e.colF, e.colT, oldCache, e.wit, count⟩) s +
        count + e.states *
        (iterationMax (randIterate destLoopStep (e, params.sampleCap))
          (fun b t => if b.2.2.2 = 0 then 0 else destTime e t.mem) e.states (0, 0, tot, 1)
          ((Memory.spec 0).clientState s
            (prepareExtensions ⟨e.states, e.colF, e.colT, oldCache, e.wit, count⟩)) + 1) ≤
      layerCost e count := by
  have hm := hH.layout.states
  have hF := hH.layout.colF; have hT := hH.layout.colT
  obtain ⟨hcost, -⟩ := layerRun_extensions x params w s e cols oldCache live n d
    count B cur hH.layout hH.gamma_eq hH.replicas_eq hH.beta_pos hH.count_le hH.bound_pos hfront
    hH.states_fit hH.prod_fit hH.cap_fit hH.bank
  rw [← hm, hF, hT] at hcost
  have hIM := layer_iterationMax hH hfront
  unfold layerCost
  have h1 := Nat.mul_le_mul_left e.states hIM
  nlinarith

theorem realizes_layerRun :
    RealizesRand .exact layerRun WordEncoding.encode WordEncoding.encode LayerFits
      (fun d _ => if d.2.2.2 = 0 then 0 else layerCost d.1.1 d.2.1)
      (fun d _ => if d.2.2.2 = 0 then 0 else layerCost d.1.1 d.2.1) := by
  realize [realizes_prepareExtensions, realizes_destLoopStep]
  all_goals
    obtain ⟨⟨e, oldCache, cap⟩, ⟨count, tot, ok⟩⟩ := d
    dsimp only at *
  all_goals
    rcases h with h0 | ⟨-, x, params, cols, live, n, dd, B, cur, rfl, hH⟩
  · exact absurd h0 hc
  · have hm := hH.layout.states
    have hF := hH.layout.colF; have hT := hH.layout.colT
    have := hH.layout.colF_le; have := hH.layout.colT_le; have := hH.layout.live_old
    have := hH.layout.oldCache_le; have := hH.layout.wit_le; have := hH.layout.stage_le
    have := hH.layout.stageMeta_le; have := hH.layout.totals_le
    have := hH.layout.finish_lt; have := hH.count_le
    have hmc : x.states * count ≤ x.states * (3 * params.sampleCap) :=
      Nat.mul_le_mul_left _ (by omega)
    have hmc2 : x.states * (2 * count) ≤ x.states * (2 * params.sampleCap) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [ExtensionFits]
    rw [hm, ← hF, ← hT]
    omega
  · exact absurd h0 hc
  · exact hH.cap_fit.of_le (by have := hH.count_le; omega)
  · exact absurd h0 hc
  · exact hH.states_fit.of_le (by omega)
  · exact absurd h0 hc
  · intro j hj b t hb
    obtain ⟨hb1, h0 | ⟨hok, hdf, -⟩⟩ :=
      layer_reached hH hmem.frontier_fits (hH.layout.states ▸ hj) hb
    · exact ⟨hH.states_fit.of_le (by have := hH.layout.states; omega), fun h => absurd h0 h⟩
    · exact ⟨hH.states_fit.of_le (by have := hH.layout.states; omega), fun _ => hdf⟩
  · exact fun _ _ _ => trivial
  · exact fun _ _ _ => trivial
  · simp [h0]
  · split_ifs with hok
    · exact le_rfl
    · exact layer_time hH hmem.frontier_fits
  · simp [h0]
  · split_ifs with hok
    · exact le_rfl
    · refine (Nat.mul_le_mul_left _ (layer_iterationMax hH hmem.frontier_fits)).trans ?_
      unfold layerCost
      nlinarith

end Cslib.Complexity.SharpNFA.Client

namespace Cslib.Complexity.SharpNFA.Client
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## One step of the core loop -/

/-- The destinations' environment of a layer reading the banks `(oldMeta, oldRates)` and writing
the copy `(newCache, newMeta, newRates)`, with the live row of depth `d`. -/
abbrev CoreEnv.destAt (c : CoreEnv) (d oldMeta oldRates newCache newMeta newRates : ℕ) : DestEnv :=
  ⟨c.states, c.replicas, c.beta, c.gamma, c.live + c.states * d, c.colF, c.colT, oldMeta,
    oldRates, c.wit, c.stage, c.stageMeta, c.totals, c.finish, newCache, newMeta, newRates⟩

/-- `coreStep` with the choice of the copies as branches, the form `realize` certifies. -/
def coreStepBranch : CoreEnv × (ℕ × ℕ × ℕ × ℕ) → Rand (ℕ × ℕ × ℕ × ℕ)
  | (c, (d, count, tot, ok)) => do
    let r ← if d = 0 then
        layerRun ((c.destAt d c.initMeta c.initRates c.cacheA c.metaA c.ratesA, c.initCache,
          c.cap), (count, tot, ok))
      else if d % 2 = 0 then
        layerRun ((c.destAt d c.metaB c.ratesB c.cacheA c.metaA c.ratesA, c.cacheB, c.cap),
          (count, tot, ok))
      else
        layerRun ((c.destAt d c.metaA c.ratesA c.cacheB c.metaB c.ratesB, c.cacheA, c.cap),
          (count, tot, ok))
    Pure.pure (d + 1, r.1, r.2.1, r.2.2)

theorem coreStepBranch_eq (x : CoreEnv × (ℕ × ℕ × ℕ × ℕ)) : coreStepBranch x = coreStep x := by
  obtain ⟨c, d, count, tot, ok⟩ := x
  simp only [coreStepBranch, coreStep, CoreEnv.dest, CoreEnv.destAt, CoreEnv.oldCopy,
    CoreEnv.newCopy]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rcases Nat.mod_two_eq_zero_or_one d with h | h
    · have h' : (d - 1) % 2 = 1 := by omega
      simp [hd.ne', h, h']
    · have h' : (d - 1) % 2 = 0 := by omega
      simp [hd.ne', h, h']

/-- The domain of a step of the core loop: the layer's, and room for the depth. -/
def CoreStepFits (w : ℕ) (x : CoreEnv × (ℕ × ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  Fits w (x.2.1 + 1) ∧ Fits w (x.1.live + x.1.states * x.2.1) ∧
    LayerFits w ((x.1.dest x.2.1, (x.1.oldCopy x.2.1).1, x.1.cap), x.2.2) s

theorem coreEnv_dest_cases (c : CoreEnv) (d : ℕ) :
    (d = 0 ∧ c.dest d = c.destAt d c.initMeta c.initRates c.cacheA c.metaA c.ratesA ∧
        (c.oldCopy d).1 = c.initCache) ∨
      (d ≠ 0 ∧ d % 2 = 0 ∧ c.dest d = c.destAt d c.metaB c.ratesB c.cacheA c.metaA c.ratesA ∧
        (c.oldCopy d).1 = c.cacheB) ∨
      (d ≠ 0 ∧ d % 2 ≠ 0 ∧ c.dest d = c.destAt d c.metaA c.ratesA c.cacheB c.metaB c.ratesB ∧
        (c.oldCopy d).1 = c.cacheA) := by
  simp only [CoreEnv.dest, CoreEnv.destAt, CoreEnv.oldCopy, CoreEnv.newCopy]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rcases Nat.mod_two_eq_zero_or_one d with h | h
    · have h' : (d - 1) % 2 = 1 := by omega
      simp [hd.ne', h, h']
    · have h' : (d - 1) % 2 = 0 := by omega
      simp [hd.ne', h, h']

theorem layerFits_of_dest {w : ℕ} {c : CoreEnv} {d O : ℕ} {D : DestEnv} {y : ℕ × ℕ × ℕ}
    {s : Memory.State} (h : LayerFits w ((c.dest d, (c.oldCopy d).1, c.cap), y) s)
    (hD : c.dest d = D) (hO : (c.oldCopy d).1 = O) : LayerFits w ((D, O, c.cap), y) s :=
  hD ▸ hO ▸ h

theorem realizes_coreStepBranch :
    RealizesRand .exact coreStepBranch WordEncoding.encode WordEncoding.encode CoreStepFits
      (fun x _ => if x.2.2.2.2 = 0 then 0 else layerCost (x.1.dest x.2.1) x.2.2.1)
      (fun x _ => if x.2.2.2.2 = 0 then 0 else layerCost (x.1.dest x.2.1) x.2.2.1) := by
  realize [realizes_layerRun]
  all_goals
    obtain ⟨hd, hlive, hL⟩ := h
  all_goals try first | exact hlive | exact fun _ _ _ => hd | omega
  all_goals try exact Fits.of_le hd (Nat.succ_le_succ (Nat.pos_of_ne_zero hc))
  all_goals
    rcases coreEnv_dest_cases d.1 d.2.1 with
      ⟨h1, h2, h3⟩ | ⟨h1, h1', h2, h3⟩ | ⟨h1, h1', h2, h3⟩ <;>
    first
      | (exfalso; contradiction)
      | (rw [h2]; dsimp only [CoreEnv.destAt]; split_ifs <;> exact le_rfl)
      | exact layerFits_of_dest (y := d.2.2) hL h2 h3

theorem realizes_coreStep :
    RealizesRand .exact coreStep WordEncoding.encode WordEncoding.encode CoreStepFits
      (fun x _ => if x.2.2.2.2 = 0 then 0 else layerCost (x.1.dest x.2.1) x.2.2.1)
      (fun x _ => if x.2.2.2.2 = 0 then 0 else layerCost (x.1.dest x.2.1) x.2.2.1) :=
  realizes_coreStepBranch.congr coreStepBranch_eq

end Cslib.Complexity.SharpNFA.Client
