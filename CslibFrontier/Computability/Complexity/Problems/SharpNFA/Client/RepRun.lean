/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.CoreRun
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Key

/-!
# The repetitions of the core run

`repStep` runs the core once and writes the packed key (`estimateKey`) of its rate to the key
array. `repLoop_refines` couples `reps` repetitions with `reps` independent core runs, the form
of `estimate_from_rates`: after the loop the key array holds the keys of the specification's
rates. The keys lie between the input and the live table, so the core runs keep them.

## Main definitions

* `CoreLayout`: the hypotheses of `coreRun_refines` at a frontier.
* `repStep`: one repetition.
* `RepRel`: the relation of the repetition loop.

## Main results

* `repLoop_refines`: the coupling of the repetition loop.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The layout and word bounds under which a core run is coupled with `runCachedCoreRate`, at
the frontier `F`. -/
structure CoreLayout (x : Instance) (params : SamplerParameters) (w : ℕ) (c : CoreEnv)
    (cols : Bool → ℕ) (scratch F : ℕ) : Prop where
  states : c.states = x.states
  colF : cols false = c.colF
  colT : cols true = c.colT
  colF_le : c.colF + x.states * x.states ≤ c.live
  colT_le : c.colT + x.states * x.states ≤ c.live
  scratch_le : c.live + x.states * (x.length + 1) ≤ scratch
  init₀ : scratch + 2 * x.states ≤ c.initRates
  init₁ : c.initRates + 2 * x.states ≤ c.initMeta
  init₂ : c.initMeta + 2 * (x.states * c.replicas) ≤ c.initCache
  init₃ : c.initCache + x.states * c.replicas ≤ F
  last : (c.oldCopy x.length).2.2 + 2 * x.states ≤ F
  layers : ∀ d < x.length,
    LayerLayout x (c.dest d) cols (c.oldCopy d).1 c.live x.length d c.cap F
  beta : params.batchSize = c.beta
  gamma : params.batches = c.gamma
  cap : params.sampleCap = c.cap
  replicas : c.replicas = c.gamma * c.beta
  beta_pos : 0 < c.beta
  front : Fits w F
  states_fit : Fits w (x.states + 1)
  prod : Fits w ((c.beta + 2 * c.cap) ^ (2 * x.length))
  cap_fit : Fits w (3 * c.cap + 1)
  wide_fit : Fits w (4 * c.cap + x.length)

/-- One repetition: a core run, and the packed key of its rate written to `keys + k`. -/
def repStep : (CoreEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ → Rand ℕ
  | ((c, n, start, accept, scratch, keys, base), k) => do
    let r ← coreRun (c, n, start, accept, scratch)
    OracleComp.liftRight (Memory.write (keys + k)
      (if r.1 = 0 then 0 else packedEstimate base r.2.1 r.2.2))
    Pure.pure (k + 1)

/-- The relation of the repetition loop after `k` repetitions with rates `v`: the keys of the
rates are at `keys`, the rates are below `base`, and memory below the keys is unchanged. -/
def RepRel (s : Memory.State) (keys base k : ℕ) (v : List (Option Rate)) :
    ℕ × Memory.State → Prop
  | (a, t) => a = k ∧ v.length = k ∧ t.frontier = s.frontier ∧
    (∀ a < keys, t.mem a = s.mem a) ∧
    (∀ i < k, t.mem (keys + i) = estimateKey base (v.getD i none)) ∧
    ∀ o ∈ v, ∀ r ∈ o, r.num < base ∧ r.den < base

theorem decodeRate_num_den {num den : ℕ} (h : 0 < num ∧ num ≤ den) :
    (decodeRate num den).num = num ∧ (decodeRate num den).den = den := by
  simp only [decodeRate, dite_eq_left h, and_self]

/-- **Repetitions.** `reps` repetitions are coupled with `reps` independent cached core runs;
the key array then holds their keys. -/
theorem repLoop_refines (x : Instance) (params : SamplerParameters) (w : ℕ) (s : Memory.State)
    (c : CoreEnv) (cols : Bool → ℕ) (scratch keys base reps : ℕ)
    (hlay : CoreLayout x params w c cols scratch s.frontier) (hcols : ColumnsHold x cols s.mem)
    (hkF : c.colF + x.states * x.states ≤ keys) (hkT : c.colT + x.states * x.states ≤ keys)
    (hkeys : keys + reps ≤ c.live) (hbase : (c.beta + 2 * c.cap) ^ x.length < base)
    (hbfit : Fits w (base ^ 5)) :
    Refines w (randIterate repStep (c, x.length, x.start.val, x.accept.val, scratch, keys, base)
        reps 0) s
      ((List.range reps).mapM fun _ => runCachedCoreRate x params)
      (fun v o => RepRel s keys base reps v o) := by
  refine Refines.iterate_mapM (fun _ => runCachedCoreRate x params)
    (fun k v o => RepRel s keys base k v o) reps ?_
    ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => by
      simp at h⟩
  intro k hk v a t ⟨ha, hlen, htf, hlow, hkv, hbnd⟩
  subst a
  have hcolsT : ColumnsHold x cols t.mem := fun b i j => by
    have := mul_add_lt_mul i.isLt j.isLt
    have g1 := hlay.colF; have g2 := hlay.colT
    rw [hlow _ (by cases b <;> omega)]
    exact hcols b i j
  have hlayT : CoreLayout x params w c cols scratch t.frontier := htf ▸ hlay
  have hcore := coreRun_refines x params w t c cols scratch hlayT.states hlayT.colF hlayT.colT
    hcolsT hlayT.colF_le hlayT.colT_le hlayT.scratch_le hlayT.init₀ hlayT.init₁ hlayT.init₂
    hlayT.init₃ hlayT.last hlayT.layers hlayT.beta hlayT.gamma hlayT.cap hlayT.replicas
    hlayT.beta_pos hlayT.front hlayT.states_fit hlayT.prod hlayT.cap_fit
  dsimp only [repStep]
  rw [← bind_pure (runCachedCoreRate x params)]
  refine Refines.bind hcore fun o _ r t' ⟨hdec, hvalid, htf', hlow'⟩ => ?_
  obtain ⟨ok, num, den⟩ := r
  dsimp only at hvalid hdec ⊢
  have hKb : (c.beta + 2 * c.cap) ^ x.length < base := hbase
  -- The key of the rate.
  have hkey : (if ok = 0 then 0 else packedEstimate base num den) = estimateKey base o ∧
      ∀ r ∈ o, r.num < base ∧ r.den < base := by
    rw [← hdec]
    by_cases h0 : ok = 0
    · simp [h0, decodeCoreRate, estimateKey]
    · obtain ⟨g1, g2, g3⟩ := hvalid h0
      obtain ⟨e1, e2⟩ := decodeRate_num_den ⟨g1, g2⟩
      simp only [h0, ite_false, decodeCoreRate, estimateKey, Option.map_some, Option.getD_some,
        e1, e2, Option.mem_def, Option.some.injEq, forall_eq', true_and]
      omega
  have hbpos : 0 < base := by omega
  have hkeylt : estimateKey base o < base ^ 5 := estimateKey_lt o hbpos hkey.2
  have hlive : keys + k < c.live := by
    omega
  have hfr : c.live ≤ t'.frontier := by
    have g1 := hlay.scratch_le; have g2 := hlay.init₀; have g3 := hlay.init₁
    have g4 := hlay.init₂; have g5 := hlay.init₃
    rw [htf', htf]; omega
  rw [hkey.1]
  refine Refines.lift_bind ⟨⟨by omega, hbfit.of_le hkeylt.le⟩, trivial⟩ ?_
  rw [clientState_write]
  refine Refines.pure ⟨rfl, by simp [hlen], htf'.trans htf, fun a ha => ?_, fun i hi => ?_,
    fun o' ho' => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (by omega), hlow' a (by omega), hlow a ha]
  · dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [Function.update_of_ne (by omega), hlow' _ (by omega), hkv i hi,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    · rw [Function.update_self, List.getD_eq_getElem?_getD, List.getElem?_append_right
        (by omega), hlen, Nat.sub_self]
      rfl
  · rcases List.mem_append.mp ho' with ho' | ho'
    · exact hbnd o' ho'
    · rw [List.mem_singleton.mp ho']
      exact hkey.2

end Cslib.Complexity.SharpNFA.Client
