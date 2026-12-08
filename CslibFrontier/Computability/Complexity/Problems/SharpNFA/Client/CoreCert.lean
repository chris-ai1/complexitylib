/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.LayerCert
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.RepRun
import CslibFrontier.Tactic.RealizeRand

/-!
# Certificate of the loop over the layers

The loop of `coreStep` over the `n` layers is charged along the potential
`A * (count + (cap - tot))` of a running state, with `A = 64 * (m + 1) ^ 2`. A layer with `count`
current samples costs `A * count` plus the fixed part `F = A * (R + γ ^ 2 + 1)` (`layerCost`), and
the samples of the next layer are charged against the cap. The loop therefore costs
`n * (F + 1) + A * cap`, not `n * A * cap`.

## Main definitions

* `CapOK`: the banks hold fewer samples than the cap.
* `coreLoopPot`, `coreLoopStep`: the potential of a loop state and the fixed part of a layer.
* `CoreLoopFits`: the domain of the loop: a layout of the core run and the relation of the loop
  before the first layer.

## Main results

* `sampleCachedLayer_capOK`: the layers keep the sample total below the cap.
* `realizes_coreLoop`: the amortized certificate of the loop over the layers.
-/

@[expose] public section

-- These certificates charge loop environment setup before entering the loop.
set_option realize.stageLoopEnv true

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The banks, if any, hold fewer samples than the cap. -/
def CapOK {m : ℕ} (cap : ℕ) (v : Option (SampleBanks (Vector Bool m))) : Prop :=
  ∀ cur ∈ v, cur.total < cap

/-- A property kept by every step holds at every outcome of a monadic fold. -/
theorem foldlM_support_inv {τ β : Type} (f : β → τ → ProbComp β) (P : β → Prop)
    (hf : ∀ b t, P b → ∀ b' ∈ (ProbComp.eval (f b t)).support, P b') :
    ∀ (l : List τ) (b : β), P b → ∀ b' ∈ (ProbComp.eval (l.foldlM f b)).support, P b'
  | [], b, hb, b', h => by
    rw [List.foldlM_nil, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h
    exact h ▸ hb
  | t :: l, b, hb, b', h => by
    rw [List.foldlM_cons, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨c, hc, h⟩ := h
    exact foldlM_support_inv f P hf l c (hf b t hb c hc) b' h

/-- A layer keeps the sample total below the cap. -/
theorem sampleCachedLayer_capOK (x : Instance) (params : SamplerParameters) {cap : ℕ}
    (hcap : params.sampleCap = cap) (d : ℕ) {v₀ v : Option (SampleBanks (Vector Bool x.states))}
    (h₀ : CapOK cap v₀) (hv : v ∈ (ProbComp.eval (sampleCachedLayer x params v₀ d)).support) :
    CapOK cap v := by
  subst hcap
  cases v₀ with
  | none =>
    rw [sampleCachedLayer_none, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hv
    subst hv
    intro cur hc
    cases hc
  | some cur =>
    rw [sampleCachedLayer_some] at hv
    refine foldlM_support_inv _ (CapOK params.sampleCap) ?_ _ _ ?_ v hv
    · intro acc j hacc b' hb'
      cases acc with
      | none =>
        dsimp only at hb'
        rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hb'
        subst hb'
        intro c hc
        cases hc
      | some prev =>
        dsimp only at hb'
        rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb'
        obtain ⟨st, -, hb'⟩ := hb'
        rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hb'
        subst hb'
        intro c hc
        split_ifs at hc with hlt
        · cases hc
          exact hlt
        · cases hc
    · intro c hc
      cases hc
      exact h₀ cur rfl

/-- The fixed part of the cost of a layer. -/
def coreLoopStep (c : CoreEnv) : ℕ :=
  64 * (c.states + 1) ^ 2 * (c.replicas + c.gamma * c.gamma + 1)

/-- The potential of a state of the loop over the layers: the cost of its current samples and
of the samples the cap still admits. -/
def coreLoopPot (y : CoreEnv × (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  if y.2.2.2.2 = 0 then 0 else 64 * (y.1.states + 1) ^ 2 * (y.2.2.1 + (y.1.cap - y.2.2.2.1))

theorem layerCost_dest (c : CoreEnv) (d count : ℕ) :
    layerCost (c.dest d) count = 64 * (c.states + 1) ^ 2 * count + coreLoopStep c := by
  simp only [layerCost, coreLoopStep, CoreEnv.dest]
  ring

/-- The domain of the loop over the layers: `fuel` is the word length, the arena has a core
layout, and the state is related to banks below the cap. -/
def CoreLoopFits (w : ℕ) : (CoreEnv × (ℕ × ℕ × ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((c, a), fuel), s => ∃ (x : Instance) (params : SamplerParameters) (cols : Bool → ℕ)
      (scratch : ℕ) (v : Option (SampleBanks (Vector Bool x.states))), fuel = x.length ∧
      CoreLayout x params w c cols scratch s.frontier ∧ CoreRel x s c cols fuel 0 v (a, s) ∧
      CapOK c.cap v

theorem CoreLayout.step_refines {x : Instance} {params : SamplerParameters} {w : ℕ}
    {c : CoreEnv} {cols : Bool → ℕ} {scratch : ℕ} {s : Memory.State}
    (hlay : CoreLayout x params w c cols scratch s.frontier) (k : ℕ) (hk : k < x.length)
    (v : Option (SampleBanks (Vector Bool x.states))) (a : ℕ × ℕ × ℕ × ℕ) (t : Memory.State)
    (hrel : CoreRel x s c cols x.length k v (a, t)) :
    Refines w (coreStep (c, a)) t (sampleCachedLayer x params v k) fun v o =>
      CoreRel x s c cols x.length (k + 1) v o ∧ (o.1.2.2.2 = 1 → o.1.2.2.1 = a.2.2.1 + o.1.2.1) :=
  coreStep_refines x params w s c cols x.length hlay.layers hlay.beta hlay.gamma hlay.cap
    hlay.replicas hlay.beta_pos hlay.front hlay.states_fit hlay.prod hlay.cap_fit k hk v a t hrel

/-- The domain of a layer at a reached state of the loop. -/
theorem coreStepFits_of_rel {x : Instance} {params : SamplerParameters} {w : ℕ}
    {c : CoreEnv} {cols : Bool → ℕ} {scratch : ℕ} {s t : Memory.State}
    (hlay : CoreLayout x params w c cols scratch s.frontier) {k : ℕ} (hk : k < x.length)
    {v : Option (SampleBanks (Vector Bool x.states))} {b : ℕ × ℕ × ℕ × ℕ}
    (hrel : CoreRel x s c cols x.length k v (b, t)) (hv : CapOK c.cap v) :
    CoreStepFits w (c, b) t := by
  obtain ⟨β, γ, cap⟩ := params
  have hβ := hlay.beta; have hγ := hlay.gamma; have hcap := hlay.cap
  simp only at hβ hγ hcap
  subst hβ hγ hcap
  obtain ⟨d, count, tot, ok⟩ := b
  have hLk := hlay.layers k hk
  have hm := hLk.states
  have g1 := hLk.live_new; have g2 := hLk.newCache_le; have g3 := hLk.newMeta_le
  have g4 := hLk.newRates_le; have g5 := hLk.wit_le; have g6 := hLk.stage_le
  have g7 := hLk.stageMeta_le; have g8 := hLk.totals_le; have g9 := hLk.finish_lt
  dsimp only [CoreEnv.dest] at hm g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hwide := hlay.wide_fit
  have hlive : Fits w (c.live + c.states * k) := hlay.front.of_le (by
    rw [hm]
    have : x.states * k ≤ x.states * (x.length + 1) := Nat.mul_le_mul_left _ (by omega)
    omega)
  cases v with
  | none =>
    obtain ⟨rfl, rfl, -, -⟩ := hrel
    exact ⟨hwide.of_le (by dsimp only; omega), hlive, Or.inl rfl⟩
  | some cur =>
    obtain ⟨rfl, rfl, rfl, hcnt, htf, -, hbank⟩ := hrel
    have htot := hv cur rfl
    have hK : 1 ≤ c.beta + 2 * c.cap := by have := hlay.beta_pos; omega
    refine ⟨hwide.of_le (by dsimp only; omega), hlive, Or.inr ⟨rfl, x, ⟨c.beta, c.gamma, c.cap⟩,
      cols, c.live, x.length, d, (c.beta + 2 * c.cap) ^ d, cur, rfl, ?_⟩⟩
    exact {
      layout := htf ▸ hLk
      beta_eq := rfl
      gamma_eq := rfl
      replicas_eq := hlay.replicas
      beta_pos := hlay.beta_pos
      count_le := hcnt
      bound_pos := Nat.one_le_pow _ _ hK
      states_fit := hlay.states_fit
      prod_fit := hlay.prod.of_le (by
        dsimp only [CoreEnv.dest]
        rw [← pow_add, ← pow_succ]
        exact Nat.pow_le_pow_right hK (by omega))
      cap_fit := hlay.cap_fit
      tot_eq := rfl
      tot_fit := hwide.of_le (by dsimp only; omega)
      bank := hbank }

/-- The cost of a layer at a reached state is paid by the fixed part and the drop of the
potential. -/
theorem coreStep_potential {x : Instance} {params : SamplerParameters} {w : ℕ}
    {c : CoreEnv} {cols : Bool → ℕ} {scratch : ℕ} {s t t' : Memory.State}
    (hlay : CoreLayout x params w c cols scratch s.frontier) {k : ℕ} (hk : k < x.length)
    {v : Option (SampleBanks (Vector Bool x.states))} {b b' : ℕ × ℕ × ℕ × ℕ}
    (hrel : CoreRel x s c cols x.length k v (b, t)) (hv : CapOK c.cap v)
    (hm : (b', t') ∈ (runAt w (coreStep (c, b)) t).support) :
    (if b.2.2.2 = 0 then 0 else layerCost (c.dest b.1) b.2.1) + coreLoopPot (c, b') ≤
      coreLoopStep c + coreLoopPot (c, b) := by
  obtain ⟨v', hv', hrel', hsum⟩ := (hlay.step_refines k hk v b t hrel).exists_of_mem_support hm
  have hcap' := sampleCachedLayer_capOK x params hlay.cap k hv hv'
  obtain ⟨d, count, tot, ok⟩ := b
  obtain ⟨d', count', tot', ok'⟩ := b'
  simp only [coreLoopPot, layerCost_dest]
  generalize 64 * (c.states + 1) ^ 2 = A
  cases v with
  | none =>
    obtain ⟨-, rfl, -, -⟩ := hrel
    rw [sampleCachedLayer_none, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hv'
    subst hv'
    obtain ⟨-, rfl, -, -⟩ := hrel'
    simp only [ite_true]
    omega
  | some cur =>
    obtain ⟨-, rfl, rfl, -, -, -, -⟩ := hrel
    have htot := hv cur rfl
    cases v' with
    | none =>
      obtain ⟨-, rfl, -, -⟩ := hrel'
      simp only [one_ne_zero, ite_false, ite_true, Nat.mul_add]
      omega
    | some nxt =>
      obtain ⟨-, rfl, rfl, -, -, -, -⟩ := hrel'
      have htot' := hcap' nxt rfl
      have hs : nxt.total = cur.total + count' := hsum rfl
      have e : count' + (c.cap - nxt.total) = c.cap - cur.total := by omega
      rw [e]
      simp only [one_ne_zero, ite_false, Nat.mul_add]
      omega

/-- **The loop over the layers.** The `fuel = n` layers from a state related to banks below the
cap cost `n * (F + 1)` for the fixed parts `F = coreLoopStep c` and the potential of the start
state, at most `A * cap`, for the samples. -/
theorem realizes_coreLoop :
    RealizesRand .exact
      (fun x : (CoreEnv × (ℕ × ℕ × ℕ × ℕ)) × ℕ => randIterate coreStep x.1.1 x.2 x.1.2)
      WordEncoding.encode WordEncoding.encode CoreLoopFits
      (fun x _ => x.2 * (coreLoopStep x.1.1 + 1) + coreLoopPot x.1)
      (fun x _ => x.2 * coreLoopStep x.1.1 + coreLoopPot x.1) := by
  refine (RealizesRand.iteratePotentialAt (D := id) WordEncoding.encode WordEncoding.encode
    (fun _ _ => rfl) (fun y _ => coreLoopPot y) (fun y _ => coreLoopPot y)
    (fun x _ => coreLoopStep x.1.1) (fun x _ => coreLoopStep x.1.1)
    realizes_coreStep).consequence ?_
  rintro w ⟨⟨c, a⟩, fuel⟩ s - - ⟨x, params, cols, scratch, v, rfl, hlay, h₀, hcap₀⟩
  refine ⟨?_, le_rfl, le_rfl⟩
  have hinv := forall_reached_of_inv (w := w) (body := coreStep) (d := c) (n := x.length)
    (a := a) (s := s)
    (fun j b t => j ≤ x.length → ∃ v, CoreRel x s c cols x.length j v (b, t) ∧ CapOK c.cap v)
    (fun b t => ∃ j < x.length, ∃ v, CoreRel x s c cols x.length j v (b, t) ∧ CapOK c.cap v)
    (fun _ => ⟨v, h₀, hcap₀⟩)
    (fun j b t hI b' t' hm hj => by
      obtain ⟨u, hrel, hu⟩ := hI (by omega)
      obtain ⟨u', hu', hrel', -⟩ :=
        (hlay.step_refines j (by omega) u b t hrel).exists_of_mem_support hm
      exact ⟨u', hrel', sampleCachedLayer_capOK x params hlay.cap j hu hu'⟩)
    (fun j hj b t hI => ⟨j, hj, hI hj.le⟩)
  intro j hj b t hm
  obtain ⟨k, hk, u, hrel, hu⟩ := hinv j hj b t hm
  have key := fun b' t' (hm' : (b', t') ∈ (runAt w (coreStep (c, b)) t).support) =>
    coreStep_potential hlay hk hrel hu hm'
  exact ⟨coreStepFits_of_rel hlay hk hrel hu, fun b' t' hm' => ⟨key b' t' hm', key b' t' hm'⟩⟩

end Cslib.Complexity.SharpNFA.Client
