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

* `coreStep_refines`, `coreLoop_refines`: the coupling of one layer and of the loop over the
  layers.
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

-- Workaround (realize-friction R8): a vector literal instead of a `word_enc_structure`
-- encoding, so that `realize` can wire calls passing a whole `CoreEnv`.
/-- Word encoding of `CoreEnv`, its fields in order. -/
def coreEnvWords : CoreEnv ↪ (Fin 22 → ℕ) where
  toFun c := ![c.states, c.replicas, c.beta, c.gamma, c.cap, c.colF, c.colT, c.live, c.initCache,
    c.initMeta, c.initRates, c.cacheA, c.metaA, c.ratesA, c.cacheB, c.metaB, c.ratesB, c.wit,
    c.stage, c.stageMeta, c.totals, c.finish]
  inj' a b h := by
    have h' := congrFun h
    cases a; cases b
    simp only [CoreEnv.mk.injEq]
    exact ⟨h' 0, h' 1, h' 2, h' 3, h' 4, h' 5, h' 6, h' 7, h' 8, h' 9, h' 10, h' 11, h' 12,
      h' 13, h' 14, h' 15, h' 16, h' 17, h' 18, h' 19, h' 20, h' 21⟩

instance : WordEncoding CoreEnv := ⟨22, coreEnvWords⟩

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
  | none, ((d, _, _, ok), t) => d = k ∧ ok = 0 ∧ t.frontier = s.frontier ∧
    ∀ a < c.live, t.mem a = s.mem a
  | some cur, ((d, count, tot, ok), t) => d = k ∧ ok = 1 ∧ tot = cur.total ∧ count ≤ c.cap ∧
    t.frontier = s.frontier ∧ (∀ a < c.live, t.mem a = s.mem a) ∧
    BankFacts x c.replicas count ((c.beta + 2 * c.cap) ^ k) cols c.live n (c.oldCopy k).1
      (c.oldCopy k).2.1 (c.oldCopy k).2.2 cur.rows t.mem

/-- **One layer of the loop.** Layer `k < n` is coupled with `sampleCachedLayer` at depth `k`. -/
theorem coreStep_refines (x : Instance) (params : SamplerParameters) (w : ℕ) (s : Memory.State)
    (c : CoreEnv) (cols : Bool → ℕ) (n : ℕ)
    (hL : ∀ d < n, LayerLayout x (c.dest d) cols (c.oldCopy d).1 c.live n d c.cap s.frontier)
    (hβ : params.batchSize = c.beta) (hγ : params.batches = c.gamma)
    (hcap : params.sampleCap = c.cap) (hR : c.replicas = c.gamma * c.beta) (hβpos : 0 < c.beta)
    (hfront : Fits w s.frontier) (hsf : Fits w (x.states + 1))
    (hprod : Fits w ((c.beta + 2 * c.cap) ^ (2 * n))) (hcapf : Fits w (3 * c.cap + 1))
    (k : ℕ) (hk : k < n) (v : Option (SampleBanks (Vector Bool x.states)))
    (a : ℕ × ℕ × ℕ × ℕ) (t : Memory.State) (hrel : CoreRel x s c cols n k v (a, t)) :
    Refines w (coreStep (c, a)) t (sampleCachedLayer x params v k) fun v o =>
      CoreRel x s c cols n (k + 1) v o ∧ (o.1.2.2.2 = 1 → o.1.2.2.1 = a.2.2.1 + o.1.2.1) := by
  obtain ⟨β, γ, cap⟩ := params
  simp only at hβ hγ hcap
  subst hβ hγ hcap
  obtain ⟨d, count, tot, ok⟩ := a
  cases v with
  | none =>
    obtain ⟨rfl, rfl, htf, hlow⟩ := hrel
    simp only [sampleCachedLayer_none, coreStep, layerRun, ite_true, pure_bind]
    exact Refines.pure ⟨⟨rfl, rfl, htf, hlow⟩, fun h => absurd h zero_ne_one⟩
  | some cur =>
    obtain ⟨rfl, rfl, rfl, hcnt, htf, hlow, hbank⟩ := hrel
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
      obtain ⟨hok, htf', hlow'⟩ := hout
      have g3 := hLd.live_new
      exact ⟨⟨rfl, hok, htf'.trans htf, fun a ha => (hlow' a (by
        dsimp only [CoreEnv.dest] at g3 ⊢; omega)).trans (hlow a ha)⟩,
        fun h => by dsimp only at h; omega⟩
    | some nxt =>
      obtain ⟨hok, htot', hsum, hcnt', htf', hrows, hmeta, hrates, htotal, hframe⟩ := hout
      refine ⟨?_, fun _ => hsum⟩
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
      refine ⟨rfl, hok, htot', hcnt', htf'.trans htf,
        fun a ha => (hkeep a (by omega)).trans (hlow a ha), ?_⟩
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
  have := Refines.iterate (w := w) (body := coreStep) (d := c)
    (fun d acc => sampleCachedLayer x params acc d) (CoreRel x s c cols n) n
    (fun k hk v a t hrel => coreStep_refines x params w s c cols n hL hβ hγ hcap hR hβpos hfront
      hsf hprod hcapf k hk v a t hrel |>.mono fun _ _ h => h.1) n 0 v a s (by omega) h₀
  rwa [Nat.zero_add] at this

/-! ## The core run -/

theorem start_range_iff {R i r st : ℕ} (hr : r < R) :
    (st * R ≤ R * i + r ∧ R * i + r < st * R + R) ↔ i = st := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_trichotomy i st with h | h | h
    · have : R * (i + 1) ≤ R * st := Nat.mul_le_mul_left _ h
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm R st] at this
      omega
    · exact h
    · have : R * (st + 1) ≤ R * i := Nat.mul_le_mul_left _ h
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm R st] at this
      omega
  · rintro rfl
    rw [Nat.mul_comm R]
    omega

/-- The initial banks satisfy the bank facts with `R` samples and unit rates. -/
theorem bankFacts_init (x : Instance) {R : ℕ} {cols : Bool → ℕ} {live n cache bankMeta rates : ℕ}
    {mem : ℕ → ℕ} (hcols : ColumnsHold x cols mem) (hlive : LiveHolds x live n mem)
    (hrate : ∀ i < x.states, mem (rates + 2 * i) = 1 ∧ mem (rates + 2 * i + 1) = 1)
    (hmeta : ∀ idx < x.states * R,
      mem (bankMeta + 2 * idx) = (if x.start.val * R ≤ idx ∧ idx < x.start.val * R + R then
        idx - x.start.val * R else 0) ∧
      mem (bankMeta + 2 * idx + 1) =
        if x.start.val * R ≤ idx ∧ idx < x.start.val * R + R then 1 else 0)
    (hdec : decodeBanks x R mem cache bankMeta rates = (initialCachedSamples x R).rows) :
    BankFacts x R R 1 cols live n cache bankMeta rates (initialCachedSamples x R).rows mem := by
  have hidx : ∀ r < R, ∀ i < x.states, R * i + r < x.states * R := fun r hr i hi => by
    have := mul_add_lt_mul hr hi
    rwa [Nat.mul_comm R x.states] at this
  refine ⟨hcols, hlive, hdec, fun i hi => ?_, fun r hr i hi => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hrate i hi
    omega
  · obtain ⟨h1, h2⟩ := hmeta _ (hidx r hr i hi)
    rw [h1, h2]
    split_ifs <;> omega
  · refine le_of_eq ?_
    unfold replicaTotal bankTotal
    calc ∑ r ∈ Finset.range R, ∑ i ∈ Finset.range x.states,
          mem (bankMeta + 2 * (R * i + r) + 1) = ∑ _r ∈ Finset.range R, 1 :=
        Finset.sum_congr rfl fun r hr => by
          have hr := Finset.mem_range.mp hr
          rw [Finset.sum_eq_single x.start.val]
          · rw [(hmeta _ (hidx r hr _ x.start.isLt)).2, ite_eq_left ((start_range_iff hr).mpr rfl)]
          · intro i hi hne
            rw [(hmeta _ (hidx r hr i (Finset.mem_range.mp hi))).2,
              ite_eq_right fun h => hne ((start_range_iff hr).mp h)]
          · exact fun h => absurd (Finset.mem_range.mpr x.start.isLt) h
      _ = R := by simp

/-- The core run: the live table; if the accepting state is live at the last depth, the initial
banks, the layers, and the accepting state's rate as `(1, num, den)`; otherwise `(0, 0, 0)`. -/
def coreRun : CoreEnv × ℕ × ℕ × ℕ × ℕ → Rand (ℕ × ℕ × ℕ)
  | (c, n, start, accept, scratch) => do
    let _ ← OracleComp.liftRight
      (liveTable ⟨c.states, n, start, c.colF, c.colT, c.live, scratch⟩)
    let a ← OracleComp.liftRight (Memory.read (c.live + c.states * n + accept))
    if a = 0 then Pure.pure (0, 0, 0) else do
      let _ ← OracleComp.liftRight
        (initBanks ⟨c.states, c.replicas, start, c.live, c.initRates, c.initMeta, c.initCache⟩)
      let r ← randIterate coreStep c n
        (0, c.replicas, c.replicas, if c.replicas < c.cap then 1 else 0)
      if r.2.2.2 = 0 then Pure.pure (0, 0, 0) else do
        let num ← OracleComp.liftRight (Memory.read ((c.oldCopy n).2.2 + 2 * accept))
        let den ← OracleComp.liftRight (Memory.read ((c.oldCopy n).2.2 + 2 * accept + 1))
        Pure.pure (1, num, den)

/-- The rate a core run returns. -/
def decodeCoreRate : ℕ × ℕ × ℕ → Option Rate
  | (ok, num, den) => if ok = 0 then none else some (decodeRate num den)

/-- **The core run.** From the input matrices in memory and a layout of the arena, the core run
is coupled with `runCachedCoreRate`, its returned words decoding to the rate. -/
theorem coreRun_refines (x : Instance) (params : SamplerParameters) (w : ℕ) (s : Memory.State)
    (c : CoreEnv) (cols : Bool → ℕ) (scratch : ℕ) (hm : c.states = x.states)
    (hF : cols false = c.colF) (hT : cols true = c.colT) (hcols : ColumnsHold x cols s.mem)
    (hcolF : c.colF + x.states * x.states ≤ c.live) (hcolT : c.colT + x.states * x.states ≤ c.live)
    (hscr : c.live + x.states * (x.length + 1) ≤ scratch)
    (hinit₀ : scratch + 2 * x.states ≤ c.initRates)
    (hinit₁ : c.initRates + 2 * x.states ≤ c.initMeta)
    (hinit₂ : c.initMeta + 2 * (x.states * c.replicas) ≤ c.initCache)
    (hinit₃ : c.initCache + x.states * c.replicas ≤ s.frontier)
    (hlast : (c.oldCopy x.length).2.2 + 2 * x.states ≤ s.frontier)
    (hL : ∀ d < x.length,
      LayerLayout x (c.dest d) cols (c.oldCopy d).1 c.live x.length d c.cap s.frontier)
    (hβ : params.batchSize = c.beta) (hγ : params.batches = c.gamma)
    (hcap : params.sampleCap = c.cap) (hR : c.replicas = c.gamma * c.beta) (hβpos : 0 < c.beta)
    (hfront : Fits w s.frontier) (hsf : Fits w (x.states + 1))
    (hprod : Fits w ((c.beta + 2 * c.cap) ^ (2 * x.length))) (hcapf : Fits w (3 * c.cap + 1)) :
    Refines w (coreRun (c, x.length, x.start.val, x.accept.val, scratch)) s
      (runCachedCoreRate x params) fun o out => decodeCoreRate out.1 = o ∧
        (out.1.1 ≠ 0 → 0 < out.1.2.1 ∧ out.1.2.1 ≤ out.1.2.2 ∧
          out.1.2.2 ≤ (c.beta + 2 * c.cap) ^ x.length) ∧
        out.2.frontier = s.frontier ∧ ∀ a < c.live, out.2.mem a = s.mem a := by
  have hpos : 0 < x.states := x.start.pos
  have hRm : x.states ≤ x.states * (x.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hlt := liveTable_spec x (cols := cols) (n := x.length) (live := c.live)
    (scratch := scratch) (w := w) (s := s)
    (by dsimp only [LiveFits]; rw [hF, hT]; exact ⟨hcolF, hcolT, hscr, by omega, hpos⟩)
    hfront hcols
  obtain ⟨hv1, -, hmod1, -, hf1, hlive1⟩ := framedTriple_iff_realization.mp hlt
  set t1 := (Memory.spec 0).clientState s
    (liveTable ⟨x.states, x.length, x.start.val, cols false, cols true, c.live, scratch⟩)
    with ht1
  have hcolsLt : ∀ (b : Bool) (i j : Fin x.states), cols b + x.states * j.val + i.val < c.live :=
    fun b i j => by
      have := mul_add_lt_mul i.isLt j.isLt
      cases b <;> omega
  have hcols1 : ColumnsHold x cols t1.mem := fun b i j =>
    (hmod1.mem_eq_of_not_mem (by have := hcolsLt b i j; omega) (by
      have := hcolsLt b i j; simp only [Set.mem_Ico]; omega)).trans (hcols b i j)
  have h1s : ∀ a < c.live, t1.mem a = s.mem a := fun a ha =>
    hmod1.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)
  dsimp only [coreRun]
  rw [hm, ← hF, ← hT]
  refine Refines.lift_bind hv1 ?_
  have hmn : x.states * x.length + x.accept.val < x.states * (x.length + 1) :=
    mul_add_lt_mul x.accept.isLt (by omega)
  refine Refines.lift_bind (q := Memory.read (c.live + x.states * x.length + x.accept.val))
    ⟨(by rw [hf1]; omega : c.live + x.states * x.length + x.accept.val < t1.frontier), trivial⟩ ?_
  rw [clientResult_read, clientState_read]
  have hacc := congrFun (hlive1 x.length le_rfl) x.accept
  simp only [rowAt] at hacc
  by_cases hreach : x.reachableAtLength x.length x.accept = true
  · have h0 : t1.mem (c.live + x.states * x.length + x.accept.val) ≠ 0 := by
      intro h; rw [h] at hacc; simp_all
    rw [ite_eq_right h0, runCachedCoreRate_of_live x params hreach]
    obtain ⟨β, γ, cap⟩ := params
    simp only at hβ hγ hcap
    subst hβ hγ hcap
    have hRR : c.beta * c.gamma = c.replicas := by rw [hR, Nat.mul_comm]
    dsimp only
    rw [hRR]
    have hlive0 : ∀ j : Fin x.states, t1.mem (c.live + j.val) ≠ 0 ↔ x.start = j := fun j => by
      have := congrFun (hlive1 0 (Nat.zero_le _)) j
      simp only [rowAt, Nat.mul_zero, Nat.add_zero, Instance.reachableAtLength] at this
      exact decide_eq_decide.mp this
    have hsR : x.start.val * c.replicas + c.replicas ≤ x.states * c.replicas := by
      have := Nat.mul_le_mul_right c.replicas (show x.start.val + 1 ≤ x.states from x.start.isLt)
      rwa [Nat.add_mul, Nat.one_mul] at this
    have hib := initBanks_spec x (w := w) (R := c.replicas) (live := c.live)
      (rates := c.initRates) (bankMeta := c.initMeta) (cache := c.initCache) (s := t1)
      (by dsimp only [InitFits]; rw [hf1]
          exact ⟨by omega, hinit₁, hinit₂, hinit₃, hfront.of_le (by omega),
            hfront.of_le (by omega)⟩) (hf1 ▸ hfront) hlive0
    obtain ⟨hv2, -, hmod2, -, hf2, hrates2, hmeta2, hdec2⟩ := framedTriple_iff_realization.mp hib
    refine Refines.lift_bind hv2 ?_
    set t2 := (Memory.spec 0).clientState t1
      (initBanks ⟨x.states, c.replicas, x.start.val, c.live, c.initRates, c.initMeta, c.initCache⟩)
      with ht2
    have hf2' : t2.frontier = s.frontier := hf2.trans hf1
    have h21 : ∀ a < c.live, t2.mem a = s.mem a := fun a ha =>
      (hmod2.mem_eq_of_not_mem (by rw [hf1]; omega) (by simp only [Set.mem_Ico]; omega)).trans
        (h1s a ha)
    have hcols2 : ColumnsHold x cols t2.mem := fun b i j =>
      (hmod2.mem_eq_of_not_mem (by have := hcolsLt b i j; rw [hf1]; omega) (by
        have := hcolsLt b i j; simp only [Set.mem_Ico]; omega)).trans (hcols1 b i j)
    have hlive2 : LiveHolds x c.live x.length t2.mem := fun d hd => by
      rw [← hlive1 d hd]
      funext i
      have : x.states * d + i.val < x.states * (x.length + 1) := mul_add_lt_mul i.isLt (by omega)
      simp only [rowAt]
      rw [hmod2.mem_eq_of_not_mem (by rw [hf1]; omega) (by simp only [Set.mem_Ico]; omega)]
    have hfold : ∀ v, (List.range x.length).foldlM (sampleCachedLayer x ⟨c.beta, c.gamma, c.cap⟩)
        v = loopSpec (fun d acc => sampleCachedLayer x ⟨c.beta, c.gamma, c.cap⟩ acc d) 0
          x.length v := fun v => by
      rw [List.range_eq_range']
      exact foldlM_range'_eq_loopSpec _ _ _ _
    rw [hfold, map_eq_bind_pure_comp]
    have hL2 : ∀ d < x.length, LayerLayout x (c.dest d) cols (c.oldCopy d).1 c.live x.length d
        c.cap t2.frontier := by
      rw [hf2']
      exact hL
    have h₀ : CoreRel x t2 c cols x.length 0
        (if (initialCachedSamples x c.replicas).total < c.cap then
          some (initialCachedSamples x c.replicas) else none)
        ((0, c.replicas, c.replicas, if c.replicas < c.cap then 1 else 0), t2) := by
      have hbank := bankFacts_init x hcols2 hlive2 hrates2 hmeta2 hdec2
      have htot : (initialCachedSamples x c.replicas).total = c.replicas := by
        rw [initialCachedSamples_layout]
      by_cases hRc : c.replicas < c.cap
      · rw [ite_eq_left hRc, ite_eq_left (show (initialCachedSamples x c.replicas).total < c.cap
          by rw [htot]; exact hRc)]
        refine ⟨rfl, rfl, htot.symm, hRc.le, rfl, fun _ _ => rfl, ?_⟩
        simpa only [CoreEnv.oldCopy, ite_true, pow_zero] using hbank
      · rw [ite_eq_right hRc, ite_eq_right (show ¬(initialCachedSamples x c.replicas).total < c.cap
          by rw [htot]; exact hRc)]
        exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    refine Refines.bind (coreLoop_refines x ⟨c.beta, c.gamma, c.cap⟩ w t2 c cols x.length hL2
      rfl rfl rfl hR hβpos (hf2' ▸ hfront) hsf hprod hcapf _ _ h₀) fun acc _ r t3 hrel => ?_
    obtain ⟨d, count, tot, ok⟩ := r
    cases acc with
    | none =>
      obtain ⟨-, rfl, htf3, hlow⟩ := hrel
      simp only [ite_true, Function.comp_apply]
      exact Refines.pure ⟨rfl, fun h => absurd rfl h, htf3.trans hf2',
        fun a ha => (hlow a ha).trans (h21 a ha)⟩
    | some cur =>
      obtain ⟨-, rfl, -, -, htf3, hlow, hbank⟩ := hrel
      simp only [one_ne_zero, ite_false, Function.comp_apply]
      have ha := x.accept.isLt
      refine Refines.lift_bind
        ⟨(by rw [htf3, hf2']; omega : (c.oldCopy x.length).2.2 + 2 * x.accept.val < t3.frontier),
          trivial⟩ ?_
      rw [clientResult_read, clientState_read]
      refine Refines.lift_bind
        ⟨(by rw [htf3, hf2']; omega :
          (c.oldCopy x.length).2.2 + 2 * x.accept.val + 1 < t3.frontier), trivial⟩ ?_
      rw [clientResult_read, clientState_read]
      refine Refines.pure ⟨?_, fun _ => hbank.rates _ ha, htf3.trans hf2',
        fun a ha => (hlow a ha).trans (h21 a ha)⟩
      simp only [decodeCoreRate, one_ne_zero, ite_false, Option.map_some]
      rw [← hbank.decode, decodeBanks_rate x _ _ _ _ x.accept.isLt, storedRate]
  · have h0 : t1.mem (c.live + x.states * x.length + x.accept.val) = 0 := by
      by_contra h
      exact hreach (by rw [← hacc]; simpa using h)
    rw [ite_eq_left h0, runCachedCoreRate_of_not_live x params (by simpa using hreach)]
    exact Refines.pure ⟨rfl, fun h => absurd rfl h, hf1, h1s⟩

end Cslib.Complexity.SharpNFA.Client
