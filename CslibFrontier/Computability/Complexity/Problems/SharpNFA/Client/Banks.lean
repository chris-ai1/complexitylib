/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Rows
import CslibFrontier.Tactic.Realize

/-!
# Sample banks as memory clients

`prepareExtensions` writes both witness rows of every sample of a layer (the extensions of
`prepareLayerWith extendCache`), `initBanks` writes the initial rates, bank metadata and
cache rows (`initialCachedSamples`), and `copyRetained` copies the membership rows of retained
tags to the next cache.

## Main definitions

* `prepareExtensions`, `initBanks`, `copyRetained`: the clients.
* `WitnessesHold`: the witness rows of the samples of a cache are in memory.

## Main results

* `realizes_prepareExtensions`, `realizes_initBanks`, `realizes_copyRetained`: `Realizes .exact`
  certificates built by `realize`.
* `prepareExtensions_spec`: the witness rows of every sample, at cost `count (4 m² + 2 m)`.
* `initBanks_spec`, `decodeBanks_init`: the initial memory decodes to `initialCachedSamples`.
* `copyRetained_spec`: the next cache rows are the membership rows of the retained tags.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## Extensions -/

/-- Both witness rows of sample `k`: the cache row at `cache + m * k`, the witness rows at
`wit + m * (2 * k)` (false) and `wit + m * (2 * k + 1)` (true). -/
def extensionStep : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((m, colF, colT, cache, wit), k) => do
    let _ ← witnessRow (cache + m * k, colF, m, wit + m * (2 * k))
    let _ ← witnessRow (cache + m * k, colT, m, wit + m * (2 * k + 1))
    pure (k + 1)

/-- The arguments of `prepareExtensions`. -/
structure ExtensionArgs where
  /-- The number of states. -/
  states : ℕ
  /-- The false-letter matrix. -/
  colF : ℕ
  /-- The true-letter matrix. -/
  colT : ℕ
  /-- The cache rows. -/
  cache : ℕ
  /-- The witness rows. -/
  wit : ℕ
  /-- The number of samples. -/
  count : ℕ

/-- Word encoding of `ExtensionArgs`. -/
word_enc_structure extensionArgsWords : ExtensionArgs where
  states : wordWords,
  colF : wordWords,
  colT : wordWords,
  cache : wordWords,
  wit : wordWords,
  count : wordWords

/-- Both witness rows of each of the `count` samples of the cache. -/
def prepareExtensions (a : ExtensionArgs) : Memory.Prog ℕ :=
  iterate extensionStep (a.states, a.colF, a.colT, a.cache, a.wit) a.count 0

/-- The geometric precondition of `prepareExtensions`: matrices, cache and witness rows are
consecutive regions in this order below the frontier. -/
def ExtensionFits (a : ExtensionArgs) (s : Memory.State) : Prop :=
  a.colF + a.states * a.states ≤ a.cache ∧ a.colT + a.states * a.states ≤ a.cache ∧
    a.cache + a.states * a.count ≤ a.wit ∧ a.wit + a.states * (2 * a.count) ≤ s.frontier

/-- The domain of `extensionStep`. -/
def ExtensionStepFits (w : ℕ) : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((m, colF, colT, cache, wit), k), s =>
    colF + m * m ≤ cache ∧ colT + m * m ≤ cache ∧ cache + m * (k + 1) ≤ wit ∧
      wit + m * (2 * k + 2) ≤ s.frontier ∧ Fits w s.frontier ∧ Fits w (2 * k + 1)

theorem realizes_extensionStep :
    Realizes .exact extensionStep WordEncoding.encode WordEncoding.encode ExtensionStepFits
      (fun _ _ => 0) := by
  realize [realizes_witnessRow]
  all_goals
    obtain ⟨⟨m, colF, colT, cache, wit⟩, k⟩ := d
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    dsimp only at *
    have hk1 : m * (k + 1) = m * k + m := by ring
    have hk2 : m * (2 * k + 2) = m * (2 * k) + m + m := by ring
    have hk3 : m * (2 * k + 1) = m * (2 * k) + m := by ring
    have hmm : m ≤ m * m ∨ m = 0 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exact Or.inr h
      · exact Or.inl (Nat.le_mul_of_pos_right _ h)
    have hw : WitnessRowFits w (cache + m * k, colF, m, wit + m * (2 * k)) s :=
      ⟨by omega, by omega, by omega, by omega, by omega, h5.of_le (by omega)⟩
  · exact h5.of_le (by omega)
  · exact h5.of_le (by omega)
  · exact h6.of_le (by omega)
  · exact hw
  · exact h5.of_le (by omega)
  · exact h6
  · dsimp only [WitnessRowFits]
    rw [witnessRow_frontier hw]
    exact ⟨by omega, by omega, by omega, by omega, by omega, h5.of_le (by omega)⟩
  · exact h6.of_le (by omega)

/-- The witness rows of samples `0, …, count - 1` of the cache at `cache` are at `wit`. -/
def WitnessesHold (x : Instance) (cache wit count : ℕ) (cacheMem mem : ℕ → ℕ) : Prop :=
  ∀ k < count, ∀ (b : Bool) (j : Fin x.states),
    mem (wit + x.states * (2 * k + b.toNat) + j.val) =
      optionWord (x.predecessor (rowAt cacheMem (cache + x.states * k) x.states) b j)

/-- One sample's extensions change only its two witness rows. -/
theorem extensionStep_spec (x : Instance) {cols : Bool → ℕ} {w cache wit k : ℕ}
    {s : Memory.State}
    (h : ExtensionStepFits w ((x.states, cols false, cols true, cache, wit), k) s)
    (hcols : ColumnsHold x cols s.mem) :
    Memory.FramedTriple w s (extensionStep ((x.states, cols false, cols true, cache, wit), k))
      (2 * ((2 * x.states + 1) * x.states))
      (Set.Ico (wit + x.states * (2 * k)) (wit + x.states * (2 * k + 2))) fun r t =>
        r = k + 1 ∧ t.frontier = s.frontier ∧ ∀ (b : Bool) (j : Fin x.states),
          t.mem (wit + x.states * (2 * k + b.toNat) + j.val) =
            optionWord (x.predecessor (rowAt s.mem (cache + x.states * k) x.states) b j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hk1 : x.states * (k + 1) = x.states * k + x.states := by ring
  have hk2 : x.states * (2 * k + 2) = x.states * (2 * k) + x.states + x.states := by ring
  have hk3 : x.states * (2 * k + 1) = x.states * (2 * k) + x.states := by ring
  have hmm : x.states ≤ x.states * x.states := Nat.le_mul_of_pos_right _ x.start.pos
  have hcolsLt : ∀ (b : Bool) (i j : Fin x.states),
      cols b + x.states * j.val + i.val < cache := by
    intro b i j
    have : x.states * j.val + i.val < x.states * x.states :=
      calc x.states * j.val + i.val < x.states * j.val + x.states := by omega
        _ = x.states * (j.val + 1) := by ring
        _ ≤ x.states * x.states := Nat.mul_le_mul_left _ j.isLt
    cases b <;> omega
  refine (?_ : Memory.FramedTriple w s _ ((2 * x.states + 1) * x.states +
    ((2 * x.states + 1) * x.states + 0)) _ _).mono (by omega) fun _ _ h => h
  dsimp only [extensionStep]
  refine Memory.FramedTriple.call (witnessRow_spec x false hcols
    ⟨by omega, by omega, by omega, by omega, by omega, h5.of_le (by omega)⟩)
    (fun c hc => by simp only [Set.mem_Ico] at hc ⊢; omega) fun _ t1 ⟨_, hf1, hw1⟩ hm1 => ?_
  have hk1' : ∀ c < wit + x.states * (2 * k), t1.mem c = s.mem c := fun c hc =>
    hm1.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)
  have hcols1 : ColumnsHold x cols t1.mem := fun b i j =>
    (hk1' _ (by have := hcolsLt b i j; omega)).trans (hcols b i j)
  refine Memory.FramedTriple.call (witnessRow_spec x true hcols1
    ⟨by omega, by omega, by omega, by omega, by omega, h5.of_le (by omega)⟩)
    (fun c hc => by simp only [Set.mem_Ico] at hc ⊢; omega) fun _ t2 ⟨_, hf2, hw2⟩ hm2 => ?_
  have hrow : rowAt t1.mem (cache + x.states * k) x.states =
      rowAt s.mem (cache + x.states * k) x.states := by
    funext i
    simp only [rowAt]
    rw [hk1' _ (by omega)]
  refine Memory.FramedTriple.pure ⟨rfl, hf2.trans hf1, fun b j => ?_⟩
  cases b
  · simp only [Bool.toNat_false, Nat.add_zero]
    rw [hm2.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)]
    exact hw1 j
  · simp only [Bool.toNat_true]
    rw [hw2 j, hrow]

/-- **Extensions.** `prepareExtensions` writes both witness rows of every sample and changes
only the witness rows. -/
theorem prepareExtensions_spec (x : Instance) {cols : Bool → ℕ} {w cache wit count : ℕ}
    {s : Memory.State}
    (h : ExtensionFits ⟨x.states, cols false, cols true, cache, wit, count⟩ s)
    (hfront : Fits w s.frontier) (hcount : Fits w (2 * count + 1))
    (hcols : ColumnsHold x cols s.mem) :
    iterationSafe extensionStep ExtensionStepFits w (x.states, cols false, cols true, cache, wit)
      count 0 s ∧
    Memory.FramedTriple w s (prepareExtensions ⟨x.states, cols false, cols true, cache, wit, count⟩)
      ((2 * ((2 * x.states + 1) * x.states)) * count)
      (Set.Ico wit (wit + x.states * (2 * count))) fun r t =>
        r = count ∧ t.frontier = s.frontier ∧ WitnessesHold x cache wit count s.mem t.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  have hmm : x.states ≤ x.states * x.states := Nat.le_mul_of_pos_right _ x.start.pos
  have hcolsLt : ∀ (b : Bool) (i j : Fin x.states),
      cols b + x.states * j.val + i.val < cache := by
    intro b i j
    have : x.states * j.val + i.val < x.states * x.states :=
      calc x.states * j.val + i.val < x.states * j.val + x.states := by omega
        _ = x.states * (j.val + 1) := by ring
        _ ≤ x.states * x.states := Nat.mul_le_mul_left _ j.isLt
    cases b <;> omega
  refine Memory.FramedTriple.iterate (a₀ := 0) (fun k (a : ℕ) t => k ≤ count ∧ a = k ∧
      t.frontier = s.frontier ∧ WitnessesHold x cache wit k s.mem t.mem)
    ⟨Nat.zero_le _, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk a t ⟨_, ha, htf, hset⟩ hmod => ?_)
    fun a t ⟨_, ha, htf, hset⟩ _ => ⟨ha, htf, hset⟩
  subst ha
  have hkc : x.states * (a + 1) ≤ x.states * count := Nat.mul_le_mul_left _ hk
  have hkc2 : x.states * (2 * a + 2) ≤ x.states * (2 * count) := Nat.mul_le_mul_left _ (by omega)
  have hsame : ∀ c < wit, t.mem c = s.mem c := fun c hc =>
    hmod.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)
  have hcolsT : ColumnsHold x cols t.mem := fun b i j =>
    (hsame _ (by have := hcolsLt b i j; omega)).trans (hcols b i j)
  have hfit : ExtensionStepFits w ((x.states, cols false, cols true, cache, wit), a) t :=
    ⟨h1, h2, by omega, by omega, htf ▸ hfront, hcount.of_le (by omega)⟩
  have ha1 : x.states * (a + 1) = x.states * a + x.states := by ring
  have ha2 : x.states * (2 * a + 2) = x.states * (2 * a) + x.states + x.states := by ring
  have hrow : rowAt t.mem (cache + x.states * a) x.states =
      rowAt s.mem (cache + x.states * a) x.states := by
    funext i
    simp only [rowAt]
    rw [hsame _ (by have := i.isLt; omega)]
  refine ⟨hfit, (extensionStep_spec x hfit hcolsT).weaken ?_
    fun r t' ⟨hr, hf, hw⟩ hm => ⟨by omega, hr, hf.trans htf, fun k' hk' b j => ?_⟩⟩
  · intro c hc
    simp only [Set.mem_Ico] at hc ⊢
    omega
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
    · have hlt : x.states * (2 * k' + 2) ≤ x.states * (2 * a) := Nat.mul_le_mul_left _ (by omega)
      have hk2 : x.states * (2 * k' + 2) = x.states * (2 * k') + x.states + x.states := by ring
      have hb : x.states * (2 * k' + b.toNat) + j.val < x.states * (2 * k' + 2) := by
        have := j.isLt
        cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] <;>
          [omega; (have : x.states * (2 * k' + 1) = x.states * (2 * k') + x.states := by ring
                   omega)]
      rw [hm.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)]
      exact hset k' hk' b j
    · rw [hw b j, hrow]

theorem extensionStep_frontier {w : ℕ} {e : ℕ × ℕ × ℕ × ℕ × ℕ} {k : ℕ} {s : Memory.State}
    (h : ExtensionStepFits w (e, k) s) :
    (Memory.spec 0).clientResult s (extensionStep (e, k)) = k + 1 ∧
      ((Memory.spec 0).clientState s (extensionStep (e, k))).frontier = s.frontier := by
  obtain ⟨m, colF, colT, cache, wit⟩ := e
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hk1 : m * (k + 1) = m * k + m := by ring
  have hk2 : m * (2 * k + 2) = m * (2 * k) + m + m := by ring
  have hk3 : m * (2 * k + 1) = m * (2 * k) + m := by ring
  have hmm : m ≤ m * m ∨ m = 0 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.le_mul_of_pos_right _ h)
  have hw : WitnessRowFits w (cache + m * k, colF, m, wit + m * (2 * k)) s :=
    ⟨by omega, by omega, by omega, by omega, by omega, h5.of_le (by omega)⟩
  set t1 := (Memory.spec 0).clientState s (witnessRow (cache + m * k, colF, m, wit + m * (2 * k)))
  have hf1 : t1.frontier = s.frontier := witnessRow_frontier hw
  have hw' : WitnessRowFits w (cache + m * k, colT, m, wit + m * (2 * k + 1)) t1 := by
    dsimp only [WitnessRowFits]
    rw [hf1]
    exact ⟨by omega, by omega, by omega, by omega, by omega, h5.of_le (by omega)⟩
  dsimp only [extensionStep]
  rw [StateTransitionSpec.clientState_bind (D := Memory.spec 0),
    StateTransitionSpec.clientState_bind (D := Memory.spec 0)]
  simp only [StateTransitionSpec.clientResult_bind]
  exact ⟨rfl, (witnessRow_frontier hw').trans hf1⟩

theorem realizes_prepareExtensions :
    Realizes .exact prepareExtensions extensionArgsWords WordEncoding.encode
      (fun w a s => ExtensionFits a s ∧ Fits w (2 * a.count + 1)) (fun a _ => a.count) := by
  unfold prepareExtensions
  realize [realizes_extensionStep]
  · obtain ⟨⟨h1, h2, h3, h4⟩, hc⟩ := h
    refine iterationSafe_of_invariant (fun k a t => a = k ∧ t.frontier = s.frontier)
      ⟨rfl, rfl⟩ fun k hk a t ⟨ha, htf⟩ => ?_
    subst ha
    have hkc : d.states * (2 * a + 2) ≤ d.states * (2 * d.count) :=
      Nat.mul_le_mul_left _ (by omega)
    have hkc1 : d.states * (a + 1) ≤ d.states * d.count := Nat.mul_le_mul_left _ (by omega)
    have hfit : ExtensionStepFits w ((d.states, d.colF, d.colT, d.cache, d.wit), a) t :=
      ⟨h1, h2, by omega, by omega, htf ▸ hmem.frontier_fits, hc.of_le (by omega)⟩
    obtain ⟨hr, hf⟩ := extensionStep_frontier hfit
    exact ⟨hfit, hr, hf.trans htf⟩
  · rw [iterationWork_zero]

/-! ## Initial banks -/

/-- The unit rate for state `i`. -/
def initRateStep : ℕ × ℕ → Memory.Prog ℕ
  | (rates, i) => do
    Memory.write (rates + 2 * i) 1
    Memory.write (rates + 2 * i + 1) 1
    pure (i + 1)

/-- The bank metadata entry `idx = R * i + r`: the replicas of the start state, whose index
range is `[lo, hi)`, hold sample `idx - lo`; every other bank is empty. -/
def initMetaStep : (ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((bankMeta, lo, hi), idx) => do
    if lo ≤ idx ∧ idx < hi then do
      Memory.write (bankMeta + 2 * idx) (idx - lo)
      Memory.write (bankMeta + 2 * idx + 1) 1
    else do
      Memory.write (bankMeta + 2 * idx) 0
      Memory.write (bankMeta + 2 * idx + 1) 0
    pure (idx + 1)

/-- The cache row of replica `r`: a copy of the start indicator row at `live`. -/
def initCacheStep : (ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((m, live, cache), r) => do
    let _ ← membershipRow (live, live, cache + m * r, m)
    pure (r + 1)

theorem realizes_initRateStep :
    Realizes .exact initRateStep WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (d.1 + 2 * d.2 + 1) ∧ Fits w (d.2 + 1)) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨rates, i⟩ := d
    obtain ⟨h1, h2⟩ := h
    first | exact h1 | exact h2 | exact h1.of_le (by omega)

theorem realizes_initMetaStep :
    Realizes .exact initMetaStep WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (d.1.1 + 2 * d.2 + 1) ∧ Fits w (d.2 + 1)) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨⟨bankMeta, lo, hi⟩, idx⟩ := d
    obtain ⟨h1, h2⟩ := h
    dsimp only at *
    first | exact h1 | exact h2 | exact h1.of_le (by omega) | omega

/-- The domain of `initCacheStep`. -/
def InitCacheStepFits (w : ℕ) : (ℕ × ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((m, live, cache), r), s =>
    live + m ≤ cache ∧ cache + m * (r + 1) ≤ s.frontier ∧ Fits w s.frontier ∧ Fits w (r + 1)

theorem realizes_initCacheStep :
    Realizes .exact initCacheStep WordEncoding.encode WordEncoding.encode InitCacheStepFits
      (fun _ _ => 0) := by
  realize [realizes_membershipRow]
  all_goals
    obtain ⟨⟨m, live, cache⟩, r⟩ := d
    obtain ⟨h1, h2, h3, h4⟩ := h
    dsimp only at *
    have hr1 : m * (r + 1) = m * r + m := by ring
  · exact h3.of_le (by omega)
  · exact ⟨by omega, by omega, by omega, by omega, by omega, h3.of_le (by omega)⟩
  · exact h4

/-- The rates loop writes the unit rate of every state. -/
theorem initRates_loop {w rates m : ℕ} {s : Memory.State} (h : rates + 2 * m ≤ s.frontier)
    (hfront : Fits w s.frontier) :
    iterationSafe initRateStep (fun w d _ => Fits w (d.1 + 2 * d.2 + 1) ∧ Fits w (d.2 + 1)) w
      rates m 0 s ∧
    Memory.FramedTriple w s (iterate initRateStep rates m 0) (2 * m)
      (Set.Ico rates (rates + 2 * m)) fun r t => r = m ∧ t.frontier = s.frontier ∧
        ∀ i < m, t.mem (rates + 2 * i) = 1 ∧ t.mem (rates + 2 * i + 1) = 1 := by
  refine Memory.FramedTriple.iterate (a₀ := 0) (fun k (a : ℕ) t => k ≤ m ∧ a = k ∧
      t.frontier = s.frontier ∧ ∀ i < k, t.mem (rates + 2 * i) = 1 ∧ t.mem (rates + 2 * i + 1) = 1)
    ⟨Nat.zero_le _, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk a t ⟨_, ha, htf, hset⟩ _ => ?_) fun a t ⟨_, ha, htf, hset⟩ _ => ⟨ha, htf, hset⟩
  subst ha
  refine ⟨by dsimp only; exact ⟨hfront.of_le (by omega), hfront.of_le (by omega)⟩, ?_⟩
  dsimp only [initRateStep]
  framed_triple
  refine ⟨hk, rfl, htf, fun i hi => ?_⟩
  dsimp only
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hset i hi
  · rw [Function.update_self, Function.update_of_ne (by omega), Function.update_self]
    exact ⟨rfl, rfl⟩

/-- The metadata loop writes one sample per replica of the start state and empty banks
elsewhere. -/
theorem initMeta_loop {w bankMeta lo hi n : ℕ} {s : Memory.State}
    (h : bankMeta + 2 * n ≤ s.frontier) (hfront : Fits w s.frontier) :
    iterationSafe initMetaStep (fun w d _ => Fits w (d.1.1 + 2 * d.2 + 1) ∧ Fits w (d.2 + 1)) w
      (bankMeta, lo, hi) n 0 s ∧
    Memory.FramedTriple w s (iterate initMetaStep (bankMeta, lo, hi) n 0) (2 * n)
      (Set.Ico bankMeta (bankMeta + 2 * n)) fun r t => r = n ∧ t.frontier = s.frontier ∧
        ∀ idx < n, t.mem (bankMeta + 2 * idx) = (if lo ≤ idx ∧ idx < hi then idx - lo else 0) ∧
          t.mem (bankMeta + 2 * idx + 1) = if lo ≤ idx ∧ idx < hi then 1 else 0 := by
  refine Memory.FramedTriple.iterate (a₀ := 0) (fun k (a : ℕ) t => k ≤ n ∧ a = k ∧
      t.frontier = s.frontier ∧ ∀ idx < k,
        t.mem (bankMeta + 2 * idx) = (if lo ≤ idx ∧ idx < hi then idx - lo else 0) ∧
          t.mem (bankMeta + 2 * idx + 1) = if lo ≤ idx ∧ idx < hi then 1 else 0)
    ⟨Nat.zero_le _, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk a t ⟨_, ha, htf, hset⟩ _ => ?_) fun a t ⟨_, ha, htf, hset⟩ _ => ⟨ha, htf, hset⟩
  subst ha
  refine ⟨by dsimp only; exact ⟨hfront.of_le (by omega), hfront.of_le (by omega)⟩, ?_⟩
  dsimp only [initMetaStep]
  framed_triple
  all_goals
    rename_i hc
    refine ⟨hk, rfl, htf, fun i hi => ?_⟩
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hset i hi
    · rw [Function.update_self, Function.update_of_ne (by omega), Function.update_self]
      first
      | exact ⟨(ite_eq_left hc).symm, (ite_eq_left hc).symm⟩
      | exact ⟨(ite_eq_right hc).symm, (ite_eq_right hc).symm⟩

/-- The cache loop copies the row at `live` to the cache row of every replica. -/
theorem initCache_loop {w m live cache R : ℕ} {s : Memory.State}
    (h1 : live + m ≤ cache) (h2 : cache + m * R ≤ s.frontier) (hfront : Fits w s.frontier)
    (hR : Fits w R) :
    iterationSafe initCacheStep InitCacheStepFits w (m, live, cache) R 0 s ∧
    Memory.FramedTriple w s (iterate initCacheStep (m, live, cache) R 0) ((3 * m) * R)
      (Set.Ico cache (cache + m * R)) fun r t => r = R ∧ t.frontier = s.frontier ∧
        ∀ q < R, ∀ j < m, t.mem (cache + m * q + j) = if s.mem (live + j) = 0 then 0 else 1 := by
  refine Memory.FramedTriple.iterate (a₀ := 0) (fun k (a : ℕ) t => k ≤ R ∧ a = k ∧
      t.frontier = s.frontier ∧
        ∀ q < k, ∀ j < m, t.mem (cache + m * q + j) = if s.mem (live + j) = 0 then 0 else 1)
    ⟨Nat.zero_le _, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk a t ⟨_, ha, htf, hset⟩ hmod => ?_) fun a t ⟨_, ha, htf, hset⟩ _ => ⟨ha, htf, hset⟩
  subst ha
  have ha1 : m * (a + 1) = m * a + m := by ring
  have haR : m * (a + 1) ≤ m * R := Nat.mul_le_mul_left _ hk
  have hlive : ∀ j < m, t.mem (live + j) = s.mem (live + j) := fun j hj =>
    hmod.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)
  refine ⟨⟨h1, by omega, htf ▸ hfront, hR.of_le (by omega)⟩, ?_⟩
  refine (?_ : Memory.FramedTriple w t _ (3 * m + 0) _ _).mono (by omega) fun _ _ h => h
  dsimp only [initCacheStep]
  refine Memory.FramedTriple.call (membershipRow_loop (w := w) (s := t) (a := live) (b := live)
    (out := cache + m * a) (m := m) ⟨by omega, by omega, by omega, by omega, by omega,
      hfront.of_le (by omega)⟩ (htf ▸ hfront)).2
    (fun c hc => by simp only [Set.mem_Ico] at hc ⊢; omega) fun _ t' ⟨_, hf, hw⟩ hm => ?_
  refine Memory.FramedTriple.pure ⟨hk, rfl, hf.trans htf, fun q hq j hj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
  · have hqa : m * (q + 1) ≤ m * a := Nat.mul_le_mul_left _ hq
    have hq1 : m * (q + 1) = m * q + m := by ring
    rw [hm.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)]
    exact hset q hq j hj
  · rw [hw j hj, hlive j hj]
    exact if_congr and_self_iff rfl rfl

/-- The arguments of `initBanks`. -/
structure InitArgs where
  /-- The number of states. -/
  states : ℕ
  /-- The number of replicas. -/
  replicas : ℕ
  /-- The initial state. -/
  start : ℕ
  /-- Row `0` of the live table. -/
  live : ℕ
  /-- The rates. -/
  rates : ℕ
  /-- The bank metadata. -/
  bankMeta : ℕ
  /-- The cache rows. -/
  cache : ℕ

/-- Word encoding of `InitArgs`. -/
word_enc_structure initArgsWords : InitArgs where
  states : wordWords,
  replicas : wordWords,
  start : wordWords,
  live : wordWords,
  rates : wordWords,
  bankMeta : wordWords,
  cache : wordWords

/-- The initial banks: unit rates, one empty-prefix sample per replica at the start state, and
its membership row (row `0` of the live table) in the cache. Returns the number of samples. -/
def initBanks (a : InitArgs) : Memory.Prog ℕ := do
  let _ ← iterate initRateStep a.rates a.states 0
  let _ ← iterate initMetaStep
    (a.bankMeta, a.start * a.replicas, a.start * a.replicas + a.replicas)
    (a.states * a.replicas) 0
  let _ ← iterate initCacheStep (a.states, a.live, a.cache) a.replicas 0
  pure a.replicas

/-- The geometric precondition of `initBanks`: live row, rates, metadata and cache are
consecutive regions in this order below the frontier. -/
def InitFits (w : ℕ) (a : InitArgs) (s : Memory.State) : Prop :=
  a.live + a.states ≤ a.rates ∧ a.rates + 2 * a.states ≤ a.bankMeta ∧
    a.bankMeta + 2 * (a.states * a.replicas) ≤ a.cache ∧
    a.cache + a.states * a.replicas ≤ s.frontier ∧ Fits w (a.start * a.replicas + a.replicas) ∧
    Fits w a.replicas

theorem one_le_memoryCost_initMetaStep (d : (ℕ × ℕ × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (initMetaStep d) s := by
  obtain ⟨⟨bankMeta, lo, hi⟩, idx⟩ := d
  dsimp only [initMetaStep]
  split_ifs <;> rw [memoryCost_bind', memoryCost_write] <;> omega

theorem realizes_initBanks :
    Realizes .exact initBanks initArgsWords WordEncoding.encode InitFits
      (fun a _ => a.replicas) := by
  unfold initBanks
  realize [realizes_initRateStep, realizes_initMetaStep, realizes_initCacheStep,
    one_le_memoryCost_initMetaStep]
  all_goals
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hfront := hmem.frontier_fits
    have hr := initRates_loop (w := w) (rates := d.rates) (m := d.states) (s := s) (by omega)
      hfront
    have hf1 := (framedTriple_iff_realization.mp hr.2).2.2.2.2.1
    have hm := initMeta_loop (w := w) (bankMeta := d.bankMeta) (lo := d.start * d.replicas)
      (hi := d.start * d.replicas + d.replicas) (n := d.states * d.replicas)
      (s := (Memory.spec 0).clientState s (iterate initRateStep d.rates d.states 0))
      (by omega) (hf1 ▸ hfront)
    have hf2 := (framedTriple_iff_realization.mp hm.2).2.2.2.2.1
  · exact iterationSafe_imp hr.1 (fun _ => rfl) fun _ _ h => h
  · exact hfront.of_le (by omega)
  · exact iterationSafe_imp hm.1 (fun _ => rfl) fun _ _ h =>
      ⟨h5.of_le (Nat.le_add_right (d.start * d.replicas) d.replicas), h5, h⟩
  · exact iterationSafe_imp (initCache_loop (w := w) (m := d.states) (live := d.live)
      (cache := d.cache) (R := d.replicas) (by omega) (by rw [hf2, hf1]; omega)
      (by rw [hf2, hf1]; exact hfront) h6).1 (fun _ => rfl) fun _ _ h => h
  · rw [iterationWork_zero]

/-- The memory written by `initBanks` decodes to the initial cached samples. -/
theorem decodeBanks_init (x : Instance) {R cache bankMeta rates : ℕ} {mem : ℕ → ℕ}
    (hrate : ∀ i < x.states, mem (rates + 2 * i) = 1 ∧ mem (rates + 2 * i + 1) = 1)
    (hmeta : ∀ idx < x.states * R,
      mem (bankMeta + 2 * idx) = (if x.start.val * R ≤ idx ∧ idx < x.start.val * R + R then
        idx - x.start.val * R else 0) ∧
      mem (bankMeta + 2 * idx + 1) =
        if x.start.val * R ≤ idx ∧ idx < x.start.val * R + R then 1 else 0)
    (hcache : ∀ q < R, ∀ j : Fin x.states,
      mem (cache + x.states * q + j.val) ≠ 0 ↔ x.start = j) :
    decodeBanks x R mem cache bankMeta rates = (initialCachedSamples x R).rows := by
  rw [initialCachedSamples_layout, decodeBanks, List.map_toArray]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi : i < x.states := List.mem_range.mp hi
  obtain ⟨h1, h2⟩ := hrate i hi
  rw [h1, h2]
  congr 1
  rw [List.map_toArray]
  apply Array.toList_inj.mp
  rw [Array.toList_replicate]
  refine List.eq_replicate_iff.mpr ⟨by simp, fun bank hb => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  have hr : r < R := List.mem_range.mp hr
  have hidx : R * i + r < x.states * R := by
    calc R * i + r < R * i + R := by omega
      _ = R * (i + 1) := by ring
      _ ≤ R * x.states := Nat.mul_le_mul_left _ hi
      _ = x.states * R := Nat.mul_comm _ _
  obtain ⟨hm1, hm2⟩ := hmeta _ hidx
  rw [hm1, hm2]
  by_cases hs : i = x.start.val
  · subst hs
    have hc : x.start.val * R ≤ R * x.start.val + r ∧ R * x.start.val + r < x.start.val * R + R :=
      ⟨by rw [Nat.mul_comm]; omega, by rw [Nat.mul_comm]; omega⟩
    rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left rfl]
    simp only [decodeBank, List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
    rw [show R * x.start.val + r - x.start.val * R = r by rw [Nat.mul_comm]; omega]
    congr 1
    ext j hj
    simp only [decodeRow, rowAt, Vector.getElem_ofFn]
    have := hcache r hr ⟨j, hj⟩
    by_cases hj' : x.start.val = j
    · simp only [hj', decide_true]
      simp only [Fin.ext_iff] at this
      simpa [hj'] using this
    · simp only [hj', decide_false]
      simp only [Fin.ext_iff] at this
      simpa [hj'] using this
  · have hc : ¬(x.start.val * R ≤ R * i + r ∧ R * i + r < x.start.val * R + R) := by
      rintro ⟨h1, h2⟩
      rcases Nat.lt_or_gt_of_ne hs with h | h
      · have : R * (i + 1) ≤ R * x.start.val := Nat.mul_le_mul_left _ h
        rw [Nat.mul_comm x.start.val] at h1
        nlinarith
      · have : R * (x.start.val + 1) ≤ R * i := Nat.mul_le_mul_left _ h
        rw [Nat.mul_comm x.start.val] at h2
        nlinarith
    rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hs]
    rfl

/-- **Initial banks.** From the start indicator row at `live`, `initBanks` writes the initial
cached samples and changes only the rates, metadata and cache regions. -/
theorem initBanks_spec (x : Instance) {w R live rates bankMeta cache : ℕ} {s : Memory.State}
    (h : InitFits w ⟨x.states, R, x.start.val, live, rates, bankMeta, cache⟩ s)
    (hfront : Fits w s.frontier)
    (hlive : ∀ j : Fin x.states, s.mem (live + j.val) ≠ 0 ↔ x.start = j) :
    Memory.FramedTriple w s (initBanks ⟨x.states, R, x.start.val, live, rates, bankMeta, cache⟩)
      (2 * x.states + 2 * (x.states * R) + 3 * x.states * R) (Set.Ico rates (cache + x.states * R))
      fun r t => r = R ∧ t.frontier = s.frontier ∧
        (∀ i < x.states, t.mem (rates + 2 * i) = 1 ∧ t.mem (rates + 2 * i + 1) = 1) ∧
        (∀ idx < x.states * R,
          t.mem (bankMeta + 2 * idx) = (if x.start.val * R ≤ idx ∧ idx < x.start.val * R + R then
            idx - x.start.val * R else 0) ∧
          t.mem (bankMeta + 2 * idx + 1) =
            if x.start.val * R ≤ idx ∧ idx < x.start.val * R + R then 1 else 0) ∧
        decodeBanks x R t.mem cache bankMeta rates = (initialCachedSamples x R).rows := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6
  refine (?_ : Memory.FramedTriple w s _ (2 * x.states + (2 * (x.states * R) +
    (3 * x.states * R + 0))) _ _).mono (by omega) fun _ _ h => h
  dsimp only [initBanks]
  refine Memory.FramedTriple.call (initRates_loop (w := w) (rates := rates) (m := x.states)
    (s := s) (by omega) hfront).2 (fun c hc => by simp only [Set.mem_Ico] at hc ⊢; omega)
    fun _ t1 ⟨_, hf1, hr1⟩ hm1 => ?_
  refine Memory.FramedTriple.call (initMeta_loop (w := w) (bankMeta := bankMeta)
    (lo := x.start.val * R) (hi := x.start.val * R + R) (n := x.states * R) (s := t1)
    (by omega) (hf1 ▸ hfront)).2 (fun c hc => by simp only [Set.mem_Ico] at hc ⊢; omega)
    fun _ t2 ⟨_, hf2, hr2⟩ hm2 => ?_
  have hlive2 : ∀ j < x.states, t2.mem (live + j) = s.mem (live + j) := fun j hj =>
    (hm2.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)).trans
      (hm1.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega))
  refine Memory.FramedTriple.call (c₁ := 3 * x.states * R) ((initCache_loop (w := w)
    (m := x.states) (live := live) (cache := cache) (R := R) (s := t2) (by omega) (by omega)
    (hf2 ▸ hf1 ▸ hfront) h6).2.mono (by rw [Nat.mul_assoc]) fun _ _ h => h)
    (fun c hc => by simp only [Set.mem_Ico] at hc ⊢; omega) fun _ t3 ⟨_, hf3, hr3⟩ hm3 => ?_
  have hrates3 : ∀ i < x.states, t3.mem (rates + 2 * i) = 1 ∧ t3.mem (rates + 2 * i + 1) = 1 :=
    fun i hi => by
      rw [hm3.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega),
        hm3.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega),
        hm2.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega),
        hm2.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)]
      exact hr1 i hi
  have hmeta3 : ∀ idx < x.states * R,
      t3.mem (bankMeta + 2 * idx) = (if x.start.val * R ≤ idx ∧ idx < x.start.val * R + R then
        idx - x.start.val * R else 0) ∧
      t3.mem (bankMeta + 2 * idx + 1) =
        if x.start.val * R ≤ idx ∧ idx < x.start.val * R + R then 1 else 0 := fun idx hidx => by
    rw [hm3.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega),
      hm3.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)]
    exact hr2 idx hidx
  refine Memory.FramedTriple.pure ⟨rfl, hf3.trans (hf2.trans hf1), hrates3, hmeta3,
    decodeBanks_init x hrates3 hmeta3 fun q hq j => ?_⟩
  · rw [hr3 q hq j j.isLt, hlive2 j j.isLt]
    have := hlive j
    split_ifs <;> simp_all

/-! ## Copying retained samples to the next cache -/

/-- Copy the membership row of the witness row of the retained tag at `src + k` to the next
cache row `cache + m * (first + k)`. -/
def copyStep : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((m, wit, src, cache, first), k) => do
    let tag ← Memory.read (src + k)
    let _ ← membershipRow (wit + m * tag, wit + m * tag, cache + m * (first + k), m)
    pure (k + 1)

/-- The membership rows of the `len` retained tags at `src`, as cache rows `first, …`. -/
def copyRetained : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((m, wit, src, cache, first), len) => iterate copyStep (m, wit, src, cache, first) len 0

/-- The domain of `copyStep`: witness rows, tags and the cache rows are consecutive regions in
this order, and the tag names a witness row. -/
def CopyStepFits (w : ℕ) : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((m, wit, src, cache, first), k), s =>
    cache + m * (first + k + 1) ≤ wit ∧ wit + m * s.mem (src + k) + m ≤ src ∧
      src + k < s.frontier ∧ Fits w s.frontier ∧ Fits w (first + k + 1)

theorem realizes_copyStep :
    Realizes .exact copyStep WordEncoding.encode WordEncoding.encode CopyStepFits
      (fun _ _ => 0) := by
  realize [realizes_membershipRow]
  all_goals
    obtain ⟨⟨m, wit, src, cache, first⟩, k⟩ := d
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    dsimp only at *
    have hk1 : m * (first + k + 1) = m * (first + k) + m := by ring
  · exact h4.of_le (by omega)
  · exact h4.of_le (by omega)
  · exact h4.of_le (by omega)
  · exact h5.of_le (by omega)
  · exact ⟨by omega, by omega, by omega, by omega, by omega, h4.of_le (by omega)⟩
  · exact h5.of_le (by omega)

/-- The precondition of `copyRetained`. -/
def CopyFits (w : ℕ) : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((m, wit, src, cache, first), len), s =>
    cache + m * (first + len) ≤ wit ∧ (∀ k < len, wit + m * s.mem (src + k) + m ≤ src) ∧
      src + len ≤ s.frontier ∧ Fits w (first + len)

/-- Copying costs `3 * m + 1` operations per retained tag and changes only the new rows. -/
theorem copyRetained_spec {w m wit src cache first len : ℕ} {s : Memory.State}
    (h : CopyFits w ((m, wit, src, cache, first), len) s) (hfront : Fits w s.frontier) :
    iterationSafe copyStep CopyStepFits w (m, wit, src, cache, first) len 0 s ∧
    Memory.FramedTriple w s (copyRetained ((m, wit, src, cache, first), len)) ((3 * m + 1) * len)
      (Set.Ico (cache + m * first) (cache + m * (first + len))) fun r t =>
        r = len ∧ t.frontier = s.frontier ∧ ∀ k < len, ∀ j < m,
          t.mem (cache + m * (first + k) + j) =
            if s.mem (wit + m * s.mem (src + k) + j) = 0 then 0 else 1 := by
  obtain ⟨h2, h1, h3, h4⟩ := h
  refine Memory.FramedTriple.iterate (a₀ := 0) (fun k (a : ℕ) t => k ≤ len ∧ a = k ∧
      t.frontier = s.frontier ∧ ∀ k' < k, ∀ j < m, t.mem (cache + m * (first + k') + j) =
        if s.mem (wit + m * s.mem (src + k') + j) = 0 then 0 else 1)
    ⟨Nat.zero_le _, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk a t ⟨_, ha, htf, hset⟩ hmod => ?_) fun a t ⟨_, ha, htf, hset⟩ _ => ⟨ha, htf, hset⟩
  subst ha
  have hfa : m * (first + a + 1) ≤ m * (first + len) := Nat.mul_le_mul_left _ (by omega)
  have hfa1 : m * (first + a + 1) = m * (first + a) + m := by ring
  have hfirst : m * first ≤ m * (first + a) := Nat.mul_le_mul_left _ (by omega)
  have hsame : ∀ c, cache + m * (first + len) ≤ c → c < s.frontier → t.mem c = s.mem c :=
    fun c hc hc' => hmod.mem_eq_of_not_mem hc' (by simp only [Set.mem_Ico]; omega)
  have hw := h1 a hk
  have htag : t.mem (src + a) = s.mem (src + a) := hsame _ (by omega) (by omega)
  have hmf : cache + m * (first + len) ≤ s.frontier := by omega
  refine ⟨⟨by omega, by rw [htag]; exact hw, by omega, htf ▸ hfront, h4.of_le (by omega)⟩, ?_⟩
  refine (?_ : Memory.FramedTriple w t _ (3 * m + 0 + 1)
    (Set.Ico (cache + m * first) (cache + m * (first + len))) _).mono (by omega) fun _ _ h => h
  dsimp only [copyStep]
  refine Memory.FramedTriple.read_bind ?_ ?_
  · rw [htf]; omega
  rw [htag]
  refine Memory.FramedTriple.call (c₂ := 0)
    (membershipRow_loop (w := w) (s := t)
    (a := wit + m * s.mem (src + a)) (b := wit + m * s.mem (src + a))
    (out := cache + m * (first + a)) (m := m)
    ⟨by omega, by omega, by omega, by omega, by omega, hfront.of_le (by omega)⟩
    (htf ▸ hfront)).2 (fun c hc => by simp only [Set.mem_Ico] at hc ⊢; omega)
    fun _ t' ⟨_, hf, hw'⟩ hm => ?_
  refine Memory.FramedTriple.pure ⟨hk, rfl, hf.trans htf, fun k' hk' j hj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
  · have hka : m * (first + k' + 1) ≤ m * (first + a) := Nat.mul_le_mul_left _ (by omega)
    have hk1 : m * (first + k' + 1) = m * (first + k') + m := by ring
    rw [hm.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)]
    exact hset k' hk' j hj
  · rw [hw' j hj, hsame _ (by omega) (by have := h1 k' hk; omega)]
    exact if_congr and_self_iff rfl rfl

theorem realizes_copyRetained :
    Realizes .exact copyRetained WordEncoding.encode WordEncoding.encode CopyFits
      (fun d _ => d.2) := by
  realize [realizes_copyStep]
  obtain ⟨⟨m, wit, src, cache, first⟩, len⟩ := d
  exact iterationSafe_imp (copyRetained_spec h hmem.frontier_fits).1 (fun _ => rfl)
    fun _ _ h => h

end Cslib.Complexity.SharpNFA.Client
