/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.LayerLaw

/-!
# One layer of the core run

`layerRun` runs one layer: unless the run was aborted, it writes the witness rows of every
sample of the current layer (`prepareExtensions`) and runs the destination loop. The current
banks are described by `BankFacts`, which only reads the region `BankRegion` (input matrices,
live table, current cache, metadata and rates) and is therefore kept by every memory that agrees
on it (`BankFacts.congr`). With the geometry `LayerLayout`, these facts and the witness rows give
the precondition of every destination at every memory of the layer (`layerPre_of_facts`), and the
layer is coupled with `sampleCachedLayer` (`layerRun_refines`).

## Main definitions

* `layerRun`: one layer.
* `BankFacts`, `BankRegion`, `LayerLayout`: the current banks, the memory they read, the layout.
* `LayerOut`: the outcome of a layer.

## Main results

* `BankFacts.congr`, `WitnessesHold.congr`: frame congruences.
* `layerPre_of_facts`: the destinations' precondition.
* `layerRun_refines`: the coupling of a layer.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- One layer: unless the run was aborted (`ok = 0`), the extensions of the `count` samples of the
current cache at `oldCache`, then the destination loop. Returns the next sample count, the
cumulative total and the cap flag. -/
def layerRun : (DestEnv × ℕ × ℕ) × (ℕ × ℕ × ℕ) → Rand (ℕ × ℕ × ℕ)
  | ((e, oldCache, cap), (count, tot, ok)) =>
    if ok = 0 then Pure.pure (count, tot, 0) else do
      let _ ← OracleComp.liftRight
        (prepareExtensions ⟨e.states, e.colF, e.colT, oldCache, e.wit, count⟩)
      let r ← randIterate destLoopStep (e, cap) e.states (0, 0, tot, 1)
      Pure.pure (r.2.1, r.2.2.1, r.2.2.2)

/-- The facts about the current banks at memory `mem`: the input matrices, the live table, the
decoded banks `rows`, valid rates bounded by `B`, and `count` samples. -/
structure BankFacts (x : Instance) (R count B : ℕ) (cols : Bool → ℕ) (live n cache bankMeta
    rates : ℕ) (rows : Array (StateSamples (Vector Bool x.states))) (mem : ℕ → ℕ) : Prop where
  columns : ColumnsHold x cols mem
  liveRows : LiveHolds x live n mem
  decode : decodeBanks x R mem cache bankMeta rates = rows
  rates : ∀ i < x.states, 0 < mem (rates + 2 * i) ∧ mem (rates + 2 * i) ≤ mem (rates + 2 * i + 1) ∧
    mem (rates + 2 * i + 1) ≤ B
  banks : ∀ r < R, ∀ i < x.states,
    mem (bankMeta + 2 * (R * i + r)) + mem (bankMeta + 2 * (R * i + r) + 1) ≤ count
  total : replicaTotal mem x.states R R bankMeta ≤ count

/-- The memory `BankFacts` reads. -/
def BankRegion (x : Instance) (R count : ℕ) (cols : Bool → ℕ) (live n cache bankMeta rates a : ℕ) :
    Prop :=
  (cols false ≤ a ∧ a < cols false + x.states * x.states) ∨
    (cols true ≤ a ∧ a < cols true + x.states * x.states) ∨
    (live ≤ a ∧ a < live + x.states * (n + 1)) ∨ (cache ≤ a ∧ a < cache + x.states * count) ∨
    (bankMeta ≤ a ∧ a < bankMeta + 2 * (R * x.states)) ∨ (rates ≤ a ∧ a < rates + 2 * x.states)

theorem BankFacts.congr {x : Instance} {R count B : ℕ} {cols : Bool → ℕ}
    {live n cache bankMeta rates : ℕ} {rows : Array (StateSamples (Vector Bool x.states))}
    {mem mem' : ℕ → ℕ} (h : BankFacts x R count B cols live n cache bankMeta rates rows mem)
    (hmem : ∀ a, BankRegion x R count cols live n cache bankMeta rates a → mem' a = mem a) :
    BankFacts x R count B cols live n cache bankMeta rates rows mem' := by
  have hrate : ∀ i < x.states, mem' (rates + 2 * i) = mem (rates + 2 * i) ∧
      mem' (rates + 2 * i + 1) = mem (rates + 2 * i + 1) := fun i hi =>
    ⟨hmem _ (by unfold BankRegion; omega), hmem _ (by unfold BankRegion; omega)⟩
  have hmeta : ∀ i < x.states, ∀ r < R,
      mem' (bankMeta + 2 * (R * i + r)) = mem (bankMeta + 2 * (R * i + r)) ∧
      mem' (bankMeta + 2 * (R * i + r) + 1) = mem (bankMeta + 2 * (R * i + r) + 1) :=
    fun i hi r hr => by
      have : R * i + r < R * x.states := mul_add_lt_mul hr hi
      exact ⟨hmem _ (by unfold BankRegion; omega), hmem _ (by unfold BankRegion; omega)⟩
  refine ⟨fun b i j => ?_, fun d hd => ?_, ?_, fun i hi => ?_, fun r hr i hi => ?_, ?_⟩
  · rw [← h.columns b i j]
    have : x.states * j.val + i.val < x.states * x.states := mul_add_lt_mul i.isLt j.isLt
    exact hmem _ (by unfold BankRegion; cases b <;> omega)
  · rw [← h.liveRows d hd]
    funext i
    have : x.states * d + i.val < x.states * (n + 1) := mul_add_lt_mul i.isLt (by omega)
    simp only [rowAt]
    rw [hmem _ (by unfold BankRegion; omega)]
  · rw [← h.decode, decodeBanks_eq_decodePrefix, decodeBanks_eq_decodePrefix]
    simp only [decodePrefix, List.map_toArray]
    refine congrArg List.toArray (List.map_congr_left fun i hi => ?_)
    have hi := List.mem_range.mp hi
    refine decodeBankRow_congr (hrate i hi) (fun r hr => hmeta i hi r hr)
      fun r hr k hk jj hjj => ?_
    have hb := h.banks r hr i hi
    have : x.states * (mem (bankMeta + 2 * (R * i + r)) + k) + jj < x.states * count :=
      mul_add_lt_mul hjj (by omega)
    exact hmem _ (by unfold BankRegion; omega)
  · rw [(hrate i hi).1, (hrate i hi).2]
    exact h.rates i hi
  · rw [(hmeta i hi r hr).1, (hmeta i hi r hr).2]
    exact h.banks r hr i hi
  · refine Eq.trans_le ?_ h.total
    unfold replicaTotal bankTotal
    exact Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun i hi =>
      (hmeta i (Finset.mem_range.mp hi) r (Finset.mem_range.mp hr)).2

theorem WitnessesHold.congr {x : Instance} {cache wit count : ℕ} {cm mem cm' mem' : ℕ → ℕ}
    (h : WitnessesHold x cache wit count cm mem)
    (hc : ∀ a, cache ≤ a → a < cache + x.states * count → cm' a = cm a)
    (hw : ∀ a, wit ≤ a → a < wit + x.states * (2 * count) → mem' a = mem a) :
    WitnessesHold x cache wit count cm' mem' := fun k hk b j => by
  have h1 : x.states * (2 * k + b.toNat) + j.val < x.states * (2 * count) :=
    mul_add_lt_mul j.isLt (by cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega)
  have hrow : rowAt cm' (cache + x.states * k) x.states =
      rowAt cm (cache + x.states * k) x.states :=
    funext fun i => by
      have : x.states * k + i.val < x.states * count := mul_add_lt_mul i.isLt hk
      simp only [rowAt]
      rw [hc _ (by omega) (by omega)]
  rw [hw _ (by omega) (by omega), h k hk b j, hrow]

/-- The geometry of a layer at depth `d ≤ n` with the cap `cap`: the input matrices and the live
table, the next banks (cache, metadata, rates), the witness rows and the scratch areas, in this
order below the frontier. The current banks lie above the live table and below the witness rows,
each region disjoint from the next banks. -/
structure LayerLayout (x : Instance) (e : DestEnv) (cols : Bool → ℕ)
    (oldCache live n d cap frontier : ℕ) : Prop where
  states : e.states = x.states
  colF : cols false = e.colF
  colT : cols true = e.colT
  colF_le : e.colF + x.states * x.states ≤ live
  colT_le : e.colT + x.states * x.states ≤ live
  liveRow : e.liveRow = live + x.states * d
  depth : d ≤ n
  live_old : live + x.states * (n + 1) ≤ oldCache
  live_new : live + x.states * (n + 1) ≤ e.newCache
  oldCache_le : oldCache + x.states * (3 * cap) ≤ e.wit
  oldMeta_le : e.oldMeta + 2 * (e.replicas * x.states) ≤ e.wit
  oldRates_le : e.oldRates + 2 * x.states ≤ e.wit
  oldCache_disj : oldCache + x.states * (3 * cap) ≤ e.newCache ∨
    e.newRates + 2 * x.states ≤ oldCache
  oldMeta_disj : e.oldMeta + 2 * (e.replicas * x.states) ≤ e.newCache ∨
    e.newRates + 2 * x.states ≤ e.oldMeta
  oldRates_disj : e.oldRates + 2 * x.states ≤ e.newCache ∨
    e.newRates + 2 * x.states ≤ e.oldRates
  newCache_le : e.newCache + x.states * (3 * cap) ≤ e.newMeta
  newMeta_le : e.newMeta + 2 * (e.replicas * x.states) ≤ e.newRates
  newRates_le : e.newRates + 2 * x.states ≤ e.wit
  wit_le : e.wit + x.states * (2 * cap) ≤ e.stage
  stage_le : e.stage + 2 * cap + 1 ≤ e.stageMeta
  stageMeta_le : e.stageMeta + 2 * e.replicas + 1 ≤ e.totals
  totals_le : e.totals + e.gamma ≤ e.finish
  finish_lt : e.finish + 2 * cap < frontier

/-- **The destinations' precondition.** The bank facts and the witness rows at a memory `t` of
the layer give the precondition of destination `j` with `cnt ≤ cap` rows written. -/
theorem layerPre_of_facts (x : Instance) (w : ℕ) (e : DestEnv) (cols : Bool → ℕ)
    (oldCache live n d cap count B j cnt : ℕ) (hj : j < x.states)
    (rows : Array (StateSamples (Vector Bool x.states))) (t : Memory.State)
    (hL : LayerLayout x e cols oldCache live n d cap t.frontier)
    (hR : e.replicas = e.gamma * e.beta)
    (hβ : 0 < e.beta) (hcount : count ≤ cap) (hcnt : cnt ≤ cap) (hB : 1 ≤ B)
    (hfront : Fits w t.frontier) (hsf : Fits w (x.states + 1))
    (hprod : Fits w (B * B * (e.beta + 2 * cap))) (hcap : Fits w (3 * cap))
    (hbank : BankFacts x e.replicas count B cols live n oldCache e.oldMeta e.oldRates rows t.mem)
    (hwit : WitnessesHold x oldCache e.wit count t.mem t.mem) :
    LayerPre x w e rows d j cnt count B hj t := by
  have hm := hL.states
  have hpos : 0 < x.states := x.start.pos
  have hmc : x.states * count ≤ x.states * cap := Nat.mul_le_mul_left _ hcount
  have hmc2 : x.states * (2 * count) ≤ x.states * (2 * cap) := Nat.mul_le_mul_left _ (by omega)
  have hmc3 : x.states * (cnt + 2 * count) ≤ x.states * (3 * cap) :=
    Nat.mul_le_mul_left _ (by omega)
  have hRj : e.replicas * j + e.replicas ≤ e.replicas * x.states := by
    have := Nat.mul_le_mul_left e.replicas (show j + 1 ≤ x.states by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  have hmj : x.states * j + x.states ≤ x.states * x.states := by
    have := Nat.mul_le_mul_left x.states (show j + 1 ≤ x.states by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  have hmd : x.states * d + x.states ≤ x.states * (n + 1) := by
    have := Nat.mul_le_mul_left x.states (show d + 1 ≤ n + 1 by have := hL.depth; omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  have hBB : B * B ≤ B * B * (e.beta + 2 * cap) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hl := hL.liveRow; have h1 := hL.colF_le; have h2 := hL.colT_le
  have h3 := hL.live_old; have h4 := hL.oldCache_le; have h5 := hL.oldMeta_le
  have h6 := hL.oldRates_le; have h7 := hL.wit_le; have h8 := hL.stage_le
  have h9 := hL.stageMeta_le; have h10 := hL.totals_le; have h11 := hL.finish_lt
  have h12 := hL.newCache_le; have h13 := hL.newMeta_le; have h14 := hL.newRates_le
  refine ⟨⟨hm ▸ hpos, hβ, hR, hfront, hm ▸ hsf, ?_, fun i hi => hbank.rates i (hm ▸ hi), hB,
    hprod.of_le (Nat.mul_le_mul_left _ (by omega)), fun r hr => ?_,
    fun r hr i hi => hbank.banks r hr i (hm ▸ hi), ?_, by rw [hm]; omega, by omega, by omega,
    by omega, by omega, by rw [hm]; omega, by omega, by omega, hcap.of_le (by omega)⟩, ?_, ?_⟩
  · dsimp only [MinimumRateFits]
    rw [hm]
    exact ⟨by omega, by omega, by omega, by omega, B, hB, hprod.of_le hBB, hbank.rates⟩
  · intro i hi
    dsimp only at hi ⊢
    rw [hm] at hi ⊢
    obtain ⟨g1, g2, -⟩ := hbank.rates i hi
    have hb := hbank.banks r hr i hi
    have : e.replicas * i + r < e.replicas * x.states := mul_add_lt_mul hr hi
    refine ⟨g1, g2, by omega, by omega, fun k hk b hb2 => ?_⟩
    have : x.states * (2 * (t.mem (e.oldMeta + 2 * (e.replicas * i + r)) + k) + b) + j <
        x.states * (2 * count) := mul_add_lt_mul hj (by omega)
    omega
  · refine Eq.trans_le ?_ hbank.total
    rw [hm]
  · rw [destPrior, hl, hm, ← hL.colF, ← hL.colT,
      minimumFold_eq_cachedPredecessorRate x (R := e.replicas) oldCache e.oldMeta e.oldRates
        hbank.liveRows hL.depth hbank.columns ⟨j, hj⟩, hbank.decode]
  · intro r hr pn pd
    rw [hm, tagCandidates_decode x ⟨j, hj⟩ hr hwit fun i hi => hbank.banks r hr i hi,
      hbank.decode]

/-- The outcome of a layer: an aborted layer has `ok = 0`; otherwise the next banks decode to
the next layer, the rates are bounded by `Bn`, the cache holds `cnt` rows, and memory outside the
layer's writes and the witness rows is unchanged. -/
def LayerOut (x : Instance) (s : Memory.State) (e : DestEnv) (count cap tot₀ Bn : ℕ) :
    Option (SampleBanks (Vector Bool x.states)) → (ℕ × ℕ × ℕ) × Memory.State → Prop
  | none, ((_, _, ok), t) => ok = 0 ∧ t.frontier = s.frontier ∧
    ∀ a < e.newCache, t.mem a = s.mem a
  | some nxt, ((cnt, tot, ok), t) => ok = 1 ∧ tot = nxt.total ∧ tot = tot₀ + cnt ∧ cnt ≤ cap ∧
    t.frontier = s.frontier ∧
    nxt.rows = decodeBanks x e.replicas t.mem e.newCache e.newMeta e.newRates ∧
    (∀ r < e.replicas, ∀ i < x.states, t.mem (e.newMeta + 2 * (e.replicas * i + r)) +
      t.mem (e.newMeta + 2 * (e.replicas * i + r) + 1) ≤ cnt) ∧
    (∀ i < x.states, 0 < t.mem (e.newRates + 2 * i) ∧
      t.mem (e.newRates + 2 * i) ≤ t.mem (e.newRates + 2 * i + 1) ∧
      t.mem (e.newRates + 2 * i + 1) ≤ Bn) ∧
    replicaTotal t.mem x.states e.replicas e.replicas e.newMeta = cnt ∧
    ∀ a < s.frontier, ¬LayerWrites e count a →
      (a < e.wit ∨ e.wit + x.states * (2 * count) ≤ a) → t.mem a = s.mem a

/-- **The extensions of a layer.** After the extensions, the bank facts give the destinations'
precondition at every memory of the destination loop; the extensions change only the witness
rows and cost at most `2 * ((2 * m + 1) * m)` per sample. -/
theorem layerRun_extensions (x : Instance) (params : SamplerParameters) (w : ℕ) (s : Memory.State)
    (e : DestEnv) (cols : Bool → ℕ) (oldCache live n d count B : ℕ)
    (cur : SampleBanks (Vector Bool x.states))
    (hL : LayerLayout x e cols oldCache live n d params.sampleCap s.frontier)
    (hγ : params.batches = e.gamma)
    (hR : e.replicas = e.gamma * e.beta) (hβpos : 0 < e.beta)
    (hcount : count ≤ params.sampleCap) (hB : 1 ≤ B) (hfront : Fits w s.frontier)
    (hsf : Fits w (x.states + 1)) (hprod : Fits w (B * B * (e.beta + 2 * params.sampleCap)))
    (hcap : Fits w (3 * params.sampleCap + 1))
    (hbank : BankFacts x e.replicas count B cols live n oldCache e.oldMeta e.oldRates cur.rows
      s.mem) :
    memoryCost (prepareExtensions ⟨x.states, cols false, cols true, oldCache, e.wit, count⟩) s ≤
      2 * ((2 * x.states + 1) * x.states) * count ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (prepareExtensions ⟨x.states, cols false, cols true, oldCache, e.wit, count⟩)) ∧
    ((Memory.spec 0).clientState s
      (prepareExtensions ⟨x.states, cols false, cols true, oldCache, e.wit, count⟩)).frontier =
      s.frontier ∧
    (∀ a < s.frontier, (a < e.wit ∨ e.wit + x.states * (2 * count) ≤ a) →
      ((Memory.spec 0).clientState s
        (prepareExtensions ⟨x.states, cols false, cols true, oldCache, e.wit, count⟩)).mem a =
        s.mem a) ∧
    ∀ j (hj : j < x.states), ∀ cnt ≤ params.sampleCap, ∀ t : Memory.State,
      t.frontier = s.frontier → (∀ a < s.frontier, ¬LayerWrites e count a →
        t.mem a = ((Memory.spec 0).clientState s
          (prepareExtensions ⟨x.states, cols false, cols true, oldCache, e.wit, count⟩)).mem a) →
      LayerPre x w e cur.rows d j cnt count B hj t := by
  have hm := hL.states
  have hF := hL.colF; have hT := hL.colT
  have h1 := hL.colF_le; have h2 := hL.colT_le; have h3 := hL.live_old
  have h4 := hL.oldCache_le; have h5 := hL.oldMeta_le; have h6 := hL.oldRates_le
  have h7 := hL.wit_le; have h8 := hL.stage_le; have h9 := hL.stageMeta_le
  have h10 := hL.totals_le; have h11 := hL.finish_lt; have h12 := hL.newCache_le
  have h13 := hL.newMeta_le; have h14 := hL.newRates_le; have h15 := hL.live_new
  have h16 := hL.oldCache_disj; have h17 := hL.oldMeta_disj; have h18 := hL.oldRates_disj
  have hmc : x.states * count ≤ x.states * (3 * params.sampleCap) :=
    Nat.mul_le_mul_left _ (by omega)
  have hmc2 : x.states * (2 * count) ≤ x.states * (2 * params.sampleCap) :=
    Nat.mul_le_mul_left _ (by omega)
  have hmcap : x.states * params.sampleCap ≤ x.states * (3 * params.sampleCap) :=
    Nat.mul_le_mul_left _ (by omega)
  have hext := prepareExtensions_spec x (cols := cols) (w := w) (cache := oldCache)
    (wit := e.wit) (count := count) (s := s)
    (by dsimp only [ExtensionFits]; exact ⟨by omega, by omega, by omega, by omega⟩) hfront
    (hcap.of_le (by omega)) hbank.columns
  obtain ⟨hvh, hcost, hmod, -, hf1, hw1⟩ := framedTriple_iff_realization.mp hext.2
  set s₁ := (Memory.spec 0).clientState s
    (prepareExtensions ⟨x.states, cols false, cols true, oldCache, e.wit, count⟩) with hs₁
  have hkeep1 : ∀ a < s.frontier, (a < e.wit ∨ e.wit + x.states * (2 * count) ≤ a) →
      s₁.mem a = s.mem a := fun a ha hw =>
    hmod.mem_eq_of_not_mem ha (by simp only [Set.mem_Ico]; omega)
  have hregion : ∀ a, BankRegion x e.replicas count cols live n oldCache e.oldMeta e.oldRates a →
      a < s.frontier ∧ ¬LayerWrites e count a ∧ a < e.wit := fun a ha => by
    unfold BankRegion at ha
    unfold LayerWrites
    omega
  have hpre : ∀ j (hj : j < x.states), ∀ cnt ≤ params.sampleCap, ∀ t : Memory.State,
      t.frontier = s₁.frontier → (∀ a < s₁.frontier, ¬LayerWrites e count a →
        t.mem a = s₁.mem a) → LayerPre x w e cur.rows d j cnt count B hj t := by
    intro j hj cnt hcnt t htf ht
    have htf' : t.frontier = s.frontier := htf.trans hf1
    have hts : ∀ a, BankRegion x e.replicas count cols live n oldCache e.oldMeta e.oldRates a →
        t.mem a = s.mem a := fun a ha => by
      obtain ⟨g1, g2, g3⟩ := hregion a ha
      rw [ht a (hf1 ▸ g1) g2, hkeep1 a g1 (Or.inl g3)]
    have hbank' := hbank.congr hts
    refine layerPre_of_facts x w e cols oldCache live n d params.sampleCap count B j cnt hj
      cur.rows t (htf' ▸ hL) hR hβpos hcount hcnt hB (htf' ▸ hfront) hsf hprod
      (hcap.of_le (by omega)) hbank' (hw1.congr (fun a g1 g2 => hts a (by
        unfold BankRegion; omega)) fun a g1 g2 => ht a (by rw [hf1]; omega) (by
          unfold LayerWrites; omega))
  refine ⟨hcost, hvh, hf1, hkeep1, fun j hj cnt hcnt t htf ht => hpre j hj cnt hcnt t
    (htf.trans hf1.symm) (fun a ha hw => ht a (hf1 ▸ ha) hw)⟩

/-- **A layer.** From the current banks `cur` (with `count` samples), one layer is coupled with
`sampleCachedLayer`. -/
theorem layerRun_refines (x : Instance) (params : SamplerParameters) (w : ℕ) (s : Memory.State)
    (e : DestEnv) (cols : Bool → ℕ) (oldCache live n d count B : ℕ)
    (cur : SampleBanks (Vector Bool x.states))
    (hL : LayerLayout x e cols oldCache live n d params.sampleCap s.frontier)
    (hβ : params.batchSize = e.beta) (hγ : params.batches = e.gamma)
    (hR : e.replicas = e.gamma * e.beta) (hβpos : 0 < e.beta)
    (hcount : count ≤ params.sampleCap) (hB : 1 ≤ B) (hfront : Fits w s.frontier)
    (hsf : Fits w (x.states + 1)) (hprod : Fits w (B * B * (e.beta + 2 * params.sampleCap)))
    (hcap : Fits w (3 * params.sampleCap + 1))
    (hbank : BankFacts x e.replicas count B cols live n oldCache e.oldMeta e.oldRates cur.rows
      s.mem) :
    Refines w (layerRun ((e, oldCache, params.sampleCap), (count, cur.total, 1))) s
      (sampleCachedLayer x params (some cur) d)
      (LayerOut x s e count params.sampleCap cur.total (B * (e.beta + 2 * count))) := by
  have hm := hL.states
  have hF := hL.colF; have hT := hL.colT
  obtain ⟨-, hvh, hf1, hkeep1, hpre⟩ := layerRun_extensions x params w s e cols oldCache live n d
    count B cur hL hγ hR hβpos hcount hB hfront hsf hprod hcap hbank
  set s₁ := (Memory.spec 0).clientState s
    (prepareExtensions ⟨x.states, cols false, cols true, oldCache, e.wit, count⟩) with hs₁
  have h1 := hL.colF_le; have h2 := hL.colT_le; have h3 := hL.live_old
  have h4 := hL.oldCache_le; have h5 := hL.oldMeta_le; have h6 := hL.oldRates_le
  have h7 := hL.wit_le; have h8 := hL.stage_le; have h9 := hL.stageMeta_le
  have h10 := hL.totals_le; have h11 := hL.finish_lt; have h12 := hL.newCache_le
  have h13 := hL.newMeta_le; have h14 := hL.newRates_le; have h15 := hL.live_new
  have h16 := hL.oldCache_disj; have h17 := hL.oldMeta_disj; have h18 := hL.oldRates_disj
  have hmc2 : x.states * (2 * count) ≤ x.states * (2 * params.sampleCap) :=
    Nat.mul_le_mul_left _ (by omega)
  have hmcap : x.states * params.sampleCap ≤ x.states * (3 * params.sampleCap) :=
    Nat.mul_le_mul_left _ (by omega)
  dsimp only [layerRun]
  simp only [one_ne_zero, ite_false]
  rw [hm, ← hF, ← hT]
  refine Refines.lift_bind hvh ?_
  rw [← bind_pure (sampleCachedLayer x params (some cur) d)]
  refine Refines.bind (destLoop_refines x params w s₁ e count B d cur hm hβ hγ
    (by rw [hm]; omega) fun j hj cnt hcnt t htf ht => hpre j hj cnt hcnt t (htf.trans hf1)
      fun a ha hw => ht a (hf1 ▸ ha) hw) fun acc _ r t hrel => Refines.pure ?_
  obtain ⟨j, cnt, tot, ok⟩ := r
  cases acc with
  | none =>
    obtain ⟨-, hok, htf, hlow⟩ := hrel
    exact ⟨hok, htf.trans hf1, fun a ha =>
      (hlow a ha).trans (hkeep1 a (by omega) (Or.inl (by omega)))⟩
  | some nxt =>
    obtain ⟨-, hok, htot, htot₀, hcnt, htf, hrows, hmeta, hrates, hsum, hframe⟩ := hrel
    refine ⟨hok, htot, htot₀, hcnt, htf.trans hf1, hrows, fun r hr i hi => hmeta i hi r hr,
      hrates, ?_, fun a ha hw hw' => ?_⟩
    · rw [← hsum, replicaTotal]
      unfold bankTotal
      exact Finset.sum_comm
    · rw [hframe a (by rw [hf1]; exact ha) hw, hkeep1 a ha hw']

end Cslib.Complexity.SharpNFA.Client
