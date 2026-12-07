/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Outer

/-!
# The arena

`ArenaParams.env` places every region of the run after the input (the header at `1, …, 6` and the
two matrices from `7`, `inputCols`): the key array, the live table and its scratch rows, the
initial banks, the two copies of the banks, the witness rows and the scratch areas of a
destination. The radix records follow at `ArenaParams.recs`, and the arena ends at
`ArenaParams.size`. Each address is its own definition, so that the layout facts are short linear
steps (`CoreOrder`, `layerLayout_of_order`). `arena_coreLayout` checks the layout hypotheses of the
core run for every layer.

## Main definitions

* `inputCols`, `ArenaParams`, `ArenaParams.env`: the input matrices and the arena.
* `CoreOrder`: the order of the regions of a core environment.

## Main results

* `CoreEnv.copy_cases`: the copies read and written by a layer.
* `layerLayout_of_order`, `arena_coreLayout`: the layout of the core run.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The input matrices: the false-letter matrix at `7`, the true-letter matrix after it. -/
def inputCols (m : ℕ) : Bool → ℕ := fun b => bif b then 7 + m * m else 7

/-- The sizes of the arena: `m` states, length `n`, `R` replicas in `γ` batches of `β`, the
cap and the number of repetitions. -/
structure ArenaParams where
  /-- The number of states. -/
  m : ℕ
  /-- The input length. -/
  n : ℕ
  /-- The number of replicas. -/
  R : ℕ
  /-- The batch size. -/
  β : ℕ
  /-- The number of batches. -/
  γ : ℕ
  /-- The cumulative cap. -/
  cap : ℕ
  /-- The number of repetitions. -/
  reps : ℕ

namespace ArenaParams

variable (a : ArenaParams)

/-- The key array, after the input. -/
def keys : ℕ := 7 + 2 * (a.m * a.m)
/-- The live table. -/
def live : ℕ := a.keys + a.reps
/-- The scratch rows of the live table. -/
def scratch : ℕ := a.live + a.m * (a.n + 1)
/-- The initial rates. -/
def initRates : ℕ := a.scratch + 2 * a.m
/-- The initial bank metadata. -/
def initMeta : ℕ := a.initRates + 2 * a.m
/-- The initial cache. -/
def initCache : ℕ := a.initMeta + 2 * (a.R * a.m)
/-- Copy `A`. -/
def cacheA : ℕ := a.initCache + a.m * (3 * a.cap + a.R)
/-- Copy `A`. -/
def metaA : ℕ := a.cacheA + a.m * (3 * a.cap)
/-- Copy `A`. -/
def ratesA : ℕ := a.metaA + 2 * (a.R * a.m)
/-- Copy `B`. -/
def cacheB : ℕ := a.ratesA + 2 * a.m
/-- Copy `B`. -/
def metaB : ℕ := a.cacheB + a.m * (3 * a.cap)
/-- Copy `B`. -/
def ratesB : ℕ := a.metaB + 2 * (a.R * a.m)
/-- The witness rows. -/
def wit : ℕ := a.ratesB + 2 * a.m
/-- The staged tags. -/
def stage : ℕ := a.wit + a.m * (2 * a.cap)
/-- The staged slices. -/
def stageMeta : ℕ := a.stage + 2 * a.cap + 1
/-- The batch totals. -/
def totals : ℕ := a.stageMeta + 2 * a.R + 1
/-- The retained tags. -/
def finish : ℕ := a.totals + a.γ
/-- The radix records. -/
def recs : ℕ := a.finish + 2 * a.cap + 1
/-- The end of the arena. -/
def size : ℕ := a.recs + 3 * a.reps

/-- The words of the core run. -/
def env : CoreEnv :=
  ⟨a.m, a.R, a.β, a.γ, a.cap, 7, 7 + a.m * a.m, a.live, a.initCache, a.initMeta, a.initRates,
    a.cacheA, a.metaA, a.ratesA, a.cacheB, a.metaB, a.ratesB, a.wit, a.stage, a.stageMeta,
    a.totals, a.finish⟩

end ArenaParams

theorem CoreEnv.copy_cases (c : CoreEnv) (d : ℕ) :
    (c.oldCopy d = (c.initCache, c.initMeta, c.initRates) ∧
      c.newCopy d = (c.cacheA, c.metaA, c.ratesA)) ∨
    (c.oldCopy d = (c.cacheA, c.metaA, c.ratesA) ∧
      c.newCopy d = (c.cacheB, c.metaB, c.ratesB)) ∨
    (c.oldCopy d = (c.cacheB, c.metaB, c.ratesB) ∧
      c.newCopy d = (c.cacheA, c.metaA, c.ratesA)) := by
  rcases d with _ | d
  · exact Or.inl ⟨rfl, rfl⟩
  · rw [CoreEnv.oldCopy_succ]
    unfold CoreEnv.newCopy
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · exact Or.inr (Or.inl ⟨by rw [ite_eq_left h], by rw [ite_eq_right (by omega)]⟩)
    · exact Or.inr (Or.inr ⟨by rw [ite_eq_right (by omega)],
      by rw [ite_eq_left (by omega)]⟩)

/-- The order of the regions of a core environment that every layer needs. -/
structure CoreOrder (x : Instance) (c : CoreEnv) (F : ℕ) : Prop where
  live_init : c.live + x.states * (x.length + 1) ≤ c.initRates
  initRates : c.initRates + 2 * x.states ≤ c.initMeta
  initMeta : c.initMeta + 2 * (c.replicas * x.states) ≤ c.initCache
  initCache : c.initCache + x.states * (3 * c.cap) ≤ c.cacheA
  cacheA : c.cacheA + x.states * (3 * c.cap) ≤ c.metaA
  metaA : c.metaA + 2 * (c.replicas * x.states) ≤ c.ratesA
  ratesA : c.ratesA + 2 * x.states ≤ c.cacheB
  cacheB : c.cacheB + x.states * (3 * c.cap) ≤ c.metaB
  metaB : c.metaB + 2 * (c.replicas * x.states) ≤ c.ratesB
  ratesB : c.ratesB + 2 * x.states ≤ c.wit
  wit : c.wit + x.states * (2 * c.cap) ≤ c.stage
  stage : c.stage + 2 * c.cap + 1 ≤ c.stageMeta
  stageMeta : c.stageMeta + 2 * c.replicas + 1 ≤ c.totals
  totals : c.totals + c.gamma ≤ c.finish
  finish : c.finish + 2 * c.cap < F

theorem layerLayout_of_order (x : Instance) (c : CoreEnv) (F d : ℕ) (hd : d < x.length)
    (hs : c.states = x.states) (hF : c.colF = 7) (hT : c.colT = 7 + x.states * x.states)
    (hcl : 7 + 2 * (x.states * x.states) ≤ c.live) (h : CoreOrder x c F) :
    LayerLayout x (c.dest d) (inputCols x.states) (c.oldCopy d).1 c.live x.length d c.cap F := by
  have hmd : x.states * d + x.states ≤ x.states * (x.length + 1) := by
    have := Nat.mul_le_mul_left x.states (show d + 1 ≤ x.length + 1 by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ := h
  rcases CoreEnv.copy_cases c d with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals
    simp only [CoreEnv.dest, h1, h2, hs]
    refine ⟨rfl, hF.symm, hT.symm, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega

/-- **The layout.** The arena satisfies the layout hypotheses of the core run at every frontier
from its end on. -/
theorem arena_coreLayout (x : Instance) (params : SamplerParameters) (w reps F : ℕ)
    (hβ : 0 < params.batchSize)
    (hF : (ArenaParams.mk x.states x.length (params.batches * params.batchSize) params.batchSize
      params.batches params.sampleCap reps).size ≤ F)
    (hfront : Fits w F) (hsf : Fits w (x.states + 1))
    (hprod : Fits w ((params.batchSize + 2 * params.sampleCap) ^ (2 * x.length)))
    (hcap : Fits w (3 * params.sampleCap + 1)) (hwide : Fits w (4 * params.sampleCap + x.length)) :
    CoreLayout x params w (ArenaParams.mk x.states x.length (params.batches * params.batchSize)
      params.batchSize params.batches params.sampleCap reps).env (inputCols x.states)
      (ArenaParams.mk x.states x.length (params.batches * params.batchSize) params.batchSize
        params.batches params.sampleCap reps).scratch F := by
  set a : ArenaParams := ⟨x.states, x.length, params.batches * params.batchSize, params.batchSize,
    params.batches, params.sampleCap, reps⟩ with ha
  have e1 : a.m * (3 * a.cap + a.R) = a.m * (3 * a.cap) + a.m * a.R := Nat.mul_add _ _ _
  have e2 : a.R * a.m = a.m * a.R := Nat.mul_comm _ _
  have o1 : a.keys = 7 + 2 * (a.m * a.m) := rfl
  have o2 : a.live = a.keys + a.reps := rfl
  have o3 : a.scratch = a.live + a.m * (a.n + 1) := rfl
  have o4 : a.initRates = a.scratch + 2 * a.m := rfl
  have o5 : a.initMeta = a.initRates + 2 * a.m := rfl
  have o6 : a.initCache = a.initMeta + 2 * (a.R * a.m) := rfl
  have o7 : a.cacheA = a.initCache + a.m * (3 * a.cap + a.R) := rfl
  have o8 : a.metaA = a.cacheA + a.m * (3 * a.cap) := rfl
  have o9 : a.ratesA = a.metaA + 2 * (a.R * a.m) := rfl
  have o10 : a.cacheB = a.ratesA + 2 * a.m := rfl
  have o11 : a.metaB = a.cacheB + a.m * (3 * a.cap) := rfl
  have o12 : a.ratesB = a.metaB + 2 * (a.R * a.m) := rfl
  have o13 : a.wit = a.ratesB + 2 * a.m := rfl
  have o14 : a.stage = a.wit + a.m * (2 * a.cap) := rfl
  have o15 : a.stageMeta = a.stage + 2 * a.cap + 1 := rfl
  have o16 : a.totals = a.stageMeta + 2 * a.R + 1 := rfl
  have o17 : a.finish = a.totals + a.γ := rfl
  have o18 : a.recs = a.finish + 2 * a.cap + 1 := rfl
  have o19 : a.size = a.recs + 3 * a.reps := rfl
  have hm : a.m = x.states := rfl
  have hn : a.n = x.length := rfl
  have hc : a.cap = params.sampleCap := rfl
  have hR : a.R = params.batches * params.batchSize := rfl
  have hord : CoreOrder x a.env F := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [ArenaParams.env, ← hm, ← hn] <;> omega
  have hlast : (a.env.oldCopy x.length).2.2 + 2 * x.states ≤ F := by
    rcases CoreEnv.copy_cases a.env x.length with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rw [h1] <;> simp only [ArenaParams.env, ← hm] <;> omega
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlast, fun d hd =>
    layerLayout_of_order x a.env F d hd rfl rfl rfl (by simp only [ArenaParams.env, ← hm]; omega)
      hord, rfl, rfl, rfl, rfl, hβ, hfront, hsf, hprod, hcap, hwide⟩
  all_goals (simp only [ArenaParams.env, ← hm, ← hn]; omega)

end Cslib.Complexity.SharpNFA.Client
