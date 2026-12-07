/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.LayerRun

/-!
# The layers of the core run

`coreStep` runs layer `d` with the copies of the banks chosen by `d`: layer `d` writes copy `A`
for even `d` and copy `B` for odd `d`, and reads the copy written by layer `d - 1`, or the initial
copy for `d = 0` (`CoreEnv.oldCopy`). The initial copy is separate because `initBanks` lays out a
copy in the order rates, metadata, cache, while a destination writes the order cache, metadata,
rates.

`coreLoop_refines` couples the loop over the layers with the fold of `sampleCachedLayer` over the
depths, the form of `runCachedCoreRate_of_live`. The rates of layer `k` are bounded by
`(beta + 2 * cap) ^ k`.

## Main definitions

* `CoreEnv`, `CoreEnv.dest`, `CoreEnv.oldCopy`, `CoreEnv.newCopy`: the words of the core run and
  the environment of each layer.
* `coreStep`: one layer of the core run.
* `CoreRel`: the relation of the loop over the layers.

## Main results

* `coreLoop_refines`: the coupling of the loop over the layers.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The fixed words of the core run. -/
structure CoreEnv where
  /-- The number of states. -/
  states : ℕ
  /-- The number of replicas. -/
  replicas : ℕ
  /-- The number of replicas per batch. -/
  beta : ℕ
  /-- The number of batches. -/
  gamma : ℕ
  /-- The cumulative sample cap. -/
  cap : ℕ
  /-- The false-letter matrix. -/
  colF : ℕ
  /-- The true-letter matrix. -/
  colT : ℕ
  /-- The live table. -/
  live : ℕ
  /-- The initial cache rows. -/
  initCache : ℕ
  /-- The initial bank metadata. -/
  initMeta : ℕ
  /-- The initial rates. -/
  initRates : ℕ
  /-- The cache rows of copy `A`. -/
  cacheA : ℕ
  /-- The bank metadata of copy `A`. -/
  metaA : ℕ
  /-- The rates of copy `A`. -/
  ratesA : ℕ
  /-- The cache rows of copy `B`. -/
  cacheB : ℕ
  /-- The bank metadata of copy `B`. -/
  metaB : ℕ
  /-- The rates of copy `B`. -/
  ratesB : ℕ
  /-- The witness rows. -/
  wit : ℕ
  /-- The staged tags. -/
  stage : ℕ
  /-- The staged slices. -/
  stageMeta : ℕ
  /-- The batch totals. -/
  totals : ℕ
  /-- The retained tags of one slice. -/
  finish : ℕ

/-- The copy (cache, metadata, rates) written by layer `d`. -/
def CoreEnv.newCopy (c : CoreEnv) (d : ℕ) : ℕ × ℕ × ℕ :=
  if d % 2 = 0 then (c.cacheA, c.metaA, c.ratesA) else (c.cacheB, c.metaB, c.ratesB)

/-- The copy read by layer `d`. -/
def CoreEnv.oldCopy (c : CoreEnv) (d : ℕ) : ℕ × ℕ × ℕ :=
  if d = 0 then (c.initCache, c.initMeta, c.initRates) else c.newCopy (d - 1)

theorem CoreEnv.oldCopy_succ (c : CoreEnv) (d : ℕ) : c.oldCopy (d + 1) = c.newCopy d := by
  simp only [CoreEnv.oldCopy, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]

/-- The environment of the destinations of layer `d`. -/
def CoreEnv.dest (c : CoreEnv) (d : ℕ) : DestEnv :=
  ⟨c.states, c.replicas, c.beta, c.gamma, c.live + c.states * d, c.colF, c.colT,
    (c.oldCopy d).2.1, (c.oldCopy d).2.2, c.wit, c.stage, c.stageMeta, c.totals, c.finish,
    (c.newCopy d).1, (c.newCopy d).2.1, (c.newCopy d).2.2⟩

/-- Layer `d` of the core run. -/
def coreStep : CoreEnv × (ℕ × ℕ × ℕ × ℕ) → Rand (ℕ × ℕ × ℕ × ℕ)
  | (c, (d, count, tot, ok)) => do
    let r ← layerRun ((c.dest d, (c.oldCopy d).1, c.cap), (count, tot, ok))
    Pure.pure (d + 1, r.1, r.2.1, r.2.2)

/-- The relation of the loop over the layers after `k` layers: an aborted run has `ok = 0`;
otherwise the banks of layer `k` are in the copy read by layer `k`, with `count ≤ cap` samples
and rates bounded by `(beta + 2 * cap) ^ k`. -/
def CoreRel (x : Instance) (s : Memory.State) (c : CoreEnv) (cols : Bool → ℕ) (n k : ℕ) :
    Option (SampleBanks (Vector Bool x.states)) → (ℕ × ℕ × ℕ × ℕ) × Memory.State → Prop
  | none, ((d, _, _, ok), t) => d = k ∧ ok = 0 ∧ t.frontier = s.frontier
  | some cur, ((d, count, tot, ok), t) => d = k ∧ ok = 1 ∧ tot = cur.total ∧ count ≤ c.cap ∧
    t.frontier = s.frontier ∧
    BankFacts x c.replicas count ((c.beta + 2 * c.cap) ^ k) cols c.live n (c.oldCopy k).1
      (c.oldCopy k).2.1 (c.oldCopy k).2.2 cur.rows t.mem

/-- **The layers.** The loop of `coreStep` over `n` layers is coupled with the fold of
`sampleCachedLayer` over the depths `0, …, n - 1`. -/
theorem coreLoop_refines (x : Instance) (params : SamplerParameters) (w : ℕ) (s : Memory.State)
    (c : CoreEnv) (cols : Bool → ℕ) (n : ℕ)
    (hL : ∀ d < n, LayerLayout x (c.dest d) cols (c.oldCopy d).1 c.live n d c.cap s.frontier)
    (hβ : params.batchSize = c.beta) (hγ : params.batches = c.gamma)
    (hcap : params.sampleCap = c.cap) (hR : c.replicas = c.gamma * c.beta) (hβpos : 0 < c.beta)
    (hfront : Fits w s.frontier) (hsf : Fits w (x.states + 1))
    (hprod : Fits w ((c.beta + 2 * c.cap) ^ (2 * n))) (hcapf : Fits w (3 * c.cap + 1))
    (v : Option (SampleBanks (Vector Bool x.states))) (a : ℕ × ℕ × ℕ × ℕ)
    (h₀ : CoreRel x s c cols n 0 v (a, s)) :
    Refines w (randIterate coreStep c n a) s
      (loopSpec (fun d acc => sampleCachedLayer x params acc d) 0 n v)
      (CoreRel x s c cols n n) := by
  obtain ⟨β, γ, cap⟩ := params
  simp only at hβ hγ hcap
  subst hβ hγ hcap
  have := Refines.iterate (w := w) (body := coreStep) (d := c)
    (fun d acc => sampleCachedLayer x ⟨c.beta, c.gamma, c.cap⟩ acc d) (CoreRel x s c cols n) n
    ?_ n 0 v a s (by omega) h₀
  · rwa [Nat.zero_add] at this
  intro k hk v a t hrel
  obtain ⟨d, count, tot, ok⟩ := a
  cases v with
  | none =>
    obtain ⟨rfl, rfl, htf⟩ := hrel
    simp only [sampleCachedLayer_none, coreStep, layerRun, ite_true, pure_bind]
    exact Refines.pure ⟨rfl, rfl, htf⟩
  | some cur =>
    obtain ⟨rfl, rfl, rfl, hcnt, htf, hbank⟩ := hrel
    have hK : 1 ≤ c.beta + 2 * c.cap := by omega
    have hBk : 1 ≤ (c.beta + 2 * c.cap) ^ d := Nat.one_le_pow _ _ hK
    have hprodk : Fits w ((c.beta + 2 * c.cap) ^ d * (c.beta + 2 * c.cap) ^ d *
        ((c.dest d).beta + 2 * c.cap)) := by
      refine hprod.of_le ?_
      dsimp only [CoreEnv.dest]
      rw [← pow_add, ← pow_succ]
      exact Nat.pow_le_pow_right hK (by omega)
    have hLd := hL d hk
    dsimp only [coreStep]
    rw [← bind_pure (sampleCachedLayer _ _ _ _)]
    refine Refines.bind (layerRun_refines x ⟨c.beta, c.gamma, c.cap⟩ w t (c.dest d) cols
      (c.oldCopy d).1 c.live n d count _ cur (htf ▸ hLd) rfl rfl hR hβpos hcnt hBk
      (htf ▸ hfront) hsf hprodk hcapf hbank) fun acc _ r t' hout => Refines.pure ?_
    obtain ⟨cnt', tot', ok'⟩ := r
    cases acc with
    | none =>
      obtain ⟨hok, htf'⟩ := hout
      exact ⟨rfl, hok, htf'.trans htf⟩
    | some nxt =>
      obtain ⟨hok, htot', -, hcnt', htf', hrows, hmeta, hrates, htotal, hframe⟩ := hout
      refine ⟨rfl, hok, htot', hcnt', htf'.trans htf, ?_⟩
      have g1 := hLd.colF_le; have g2 := hLd.colT_le; have g3 := hLd.live_new
      have g4 := hLd.newCache_le; have g5 := hLd.wit_le; have g6 := hLd.stage_le
      have g7 := hLd.finish_lt; have gF := hLd.colF; have gT := hLd.colT
      have g8 := hLd.newMeta_le; have g9 := hLd.newRates_le
      have g10 := hLd.stageMeta_le; have g11 := hLd.totals_le
      have hkeep : ∀ a, a < c.live + x.states * (n + 1) → t'.mem a = t.mem a := fun a ha =>
        hframe a (by
          rw [htf]; dsimp only [CoreEnv.dest] at g3 g4 g8 g9 g5 g6 g7 g10 g11; omega)
          (by unfold LayerWrites; dsimp only [CoreEnv.dest] at g3 g4 g8 g9 g5 g6 ⊢; omega)
          (Or.inl (by dsimp only [CoreEnv.dest] at g3 g4 g8 g9 ⊢; omega))
      rw [CoreEnv.oldCopy_succ]
      refine ⟨fun b i j => ?_, fun dd hdd => ?_, hrows.symm, fun i hi => ?_,
        fun r hr i hi => hmeta r hr i hi, htotal.le⟩
      · rw [← hbank.columns b i j]
        have : x.states * j.val + i.val < x.states * x.states := mul_add_lt_mul i.isLt j.isLt
        refine hkeep _ ?_
        dsimp only [CoreEnv.dest] at g1 g2 gF gT
        cases b <;> omega
      · rw [← hbank.liveRows dd hdd]
        funext i
        have : x.states * dd + i.val < x.states * (n + 1) := mul_add_lt_mul i.isLt (by omega)
        simp only [rowAt]
        rw [hkeep _ (by omega)]
      · obtain ⟨r1, r2, r3⟩ := hrates i hi
        refine ⟨r1, r2, r3.trans ?_⟩
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ (by dsimp only [CoreEnv.dest]; omega)

end Cslib.Complexity.SharpNFA.Client
