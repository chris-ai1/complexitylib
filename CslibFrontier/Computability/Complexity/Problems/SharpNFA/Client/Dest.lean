/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Layer
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.ThinCert
import CslibFrontier.Tactic.RealizeRand

/-!
# One destination of a layer

`destination` samples the bank of one destination state of the next layer, following
`sampleCachedState_eq`: the first-stage rate (`minimumRate`), the staging pass of every replica
(`stageReplica`), the batch totals, their upper median and the rate update, and the second pass
of every staged slice (`finishSlice`) with the retained rows copied to the next cache
(`copyRetained`) and recorded in the next bank metadata. It returns the next sample count and the
cumulative total.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The fixed words of a destination step. -/
structure DestEnv where
  /-- The number of states. -/
  states : ℕ
  /-- The number of replicas. -/
  replicas : ℕ
  /-- The number of replicas per batch. -/
  beta : ℕ
  /-- The number of batches. -/
  gamma : ℕ
  /-- The live row of the current depth. -/
  liveRow : ℕ
  /-- The false-letter matrix. -/
  colF : ℕ
  /-- The true-letter matrix. -/
  colT : ℕ
  /-- The bank metadata of the current layer. -/
  oldMeta : ℕ
  /-- The rates of the current layer. -/
  oldRates : ℕ
  /-- The witness rows of the current layer. -/
  wit : ℕ
  /-- The staged tags. -/
  stage : ℕ
  /-- The staged slices. -/
  stageMeta : ℕ
  /-- The batch totals. -/
  totals : ℕ
  /-- The retained tags of one slice. -/
  finish : ℕ
  /-- The cache rows of the next layer. -/
  newCache : ℕ
  /-- The bank metadata of the next layer. -/
  newMeta : ℕ
  /-- The rates of the next layer. -/
  newRates : ℕ

-- Workaround (realize-friction R8): the structure encoding of `word_enc_structure` nests
-- seventeen `appendWords`, and `realize` times out when it wires a call whose argument
-- contains a whole `DestEnv`. A vector literal evaluates coordinate by coordinate.
/-- Word encoding of `DestEnv`, its fields in order. -/
def destEnvWords : DestEnv ↪ (Fin 17 → ℕ) where
  toFun e := ![e.states, e.replicas, e.beta, e.gamma, e.liveRow, e.colF, e.colT, e.oldMeta,
    e.oldRates, e.wit, e.stage, e.stageMeta, e.totals, e.finish, e.newCache, e.newMeta,
    e.newRates]
  inj' a b h := by
    have h' := congrFun h
    cases a; cases b
    simp only [DestEnv.mk.injEq]
    exact ⟨h' 0, h' 1, h' 2, h' 3, h' 4, h' 5, h' 6, h' 7, h' 8, h' 9, h' 10, h' 11, h' 12,
      h' 13, h' 14, h' 15, h' 16⟩

instance : WordEncoding DestEnv := ⟨17, destEnvWords⟩

/-- The words of the finishing loop. -/
structure FinEnv where
  /-- The number of states. -/
  states : ℕ
  /-- The number of replicas. -/
  replicas : ℕ
  /-- The witness rows. -/
  wit : ℕ
  /-- The staged tags. -/
  stage : ℕ
  /-- The staged slices. -/
  stageMeta : ℕ
  /-- The retained tags of one slice. -/
  finish : ℕ
  /-- The cache rows of the next layer. -/
  newCache : ℕ
  /-- The bank metadata of the next layer. -/
  newMeta : ℕ

/-- Word encoding of `FinEnv`. -/
word_enc_structure finEnvWords : FinEnv where
  states : wordWords,
  replicas : wordWords,
  wit : wordWords,
  stage : wordWords,
  stageMeta : wordWords,
  finish : wordWords,
  newCache : wordWords,
  newMeta : wordWords

instance : WordEncoding FinEnv := ⟨8, finEnvWords⟩

/-- The words of the finishing loop of a destination step. -/
def DestEnv.fin (e : DestEnv) : FinEnv :=
  ⟨e.states, e.replicas, e.wit, e.stage, e.stageMeta, e.finish, e.newCache, e.newMeta⟩

/-- Stage replica `r` after cursor `c` and record its slice. -/
def destStageStep : (StageEnv × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) → Rand (ℕ × ℕ)
  | ((e, R, rates, bankMeta, stageMeta), (r, c)) => do
    let c' ← stageReplica (e, R, r, rates, bankMeta, c)
    OracleComp.liftRight (Memory.write (stageMeta + 2 * r) c)
    OracleComp.liftRight (Memory.write (stageMeta + 2 * r + 1) (c' - c))
    Pure.pure (r + 1, c')

/-- Thin the staged slice of replica `r` at the updated rate, copy the retained rows after the
`cnt` rows of the next cache, and record the new bank. -/
def destFinishStep : (FinEnv × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → Rand (ℕ × ℕ × ℕ)
  | ((e, j, nn, nd, pn, pd), (r, cnt, tot)) => do
    let first ← OracleComp.liftRight (Memory.read (e.stageMeta + 2 * r))
    let len ← OracleComp.liftRight (Memory.read (e.stageMeta + 2 * r + 1))
    let c ← finishSlice (e.stage + first, len, e.finish, nn, nd, pn, pd, 0)
    let _ ← OracleComp.liftRight (copyRetained ((e.states, e.wit, e.finish, e.newCache, cnt), c))
    OracleComp.liftRight (Memory.write (e.newMeta + 2 * (e.replicas * j + r)) cnt)
    OracleComp.liftRight (Memory.write (e.newMeta + 2 * (e.replicas * j + r) + 1) c)
    Pure.pure (r + 1, cnt + c, tot + c)

/-- The second half of a destination step after staging at the first-stage rate `pn / pd`: the
group totals, their median, the updated rate, and the finishing loop. Returns the next row count
and total. -/
def destTail : DestEnv × ℕ × ℕ × ℕ × ℕ × ℕ → Rand (ℕ × ℕ)
  | (e, j, cnt, tot, pn, pd) => do
    let _ ← OracleComp.liftRight (groupTotals (e.stageMeta + 1, e.beta, e.gamma, e.totals))
    let middle ← OracleComp.liftRight (rankMedian (e.totals, e.gamma))
    let next ← OracleComp.liftRight (rateUpdate (pn, pd, e.beta, middle))
    OracleComp.liftRight (Memory.write (e.newRates + 2 * j) next.1)
    OracleComp.liftRight (Memory.write (e.newRates + 2 * j + 1) next.2)
    let fin ← randIterate destFinishStep (e.fin, j, next.1, next.2, pn, pd) e.replicas
      (0, cnt, tot)
    Pure.pure (fin.2.1, fin.2.2)

/-- Sample the bank of destination `j` after `cnt` rows of the next cache, with cumulative
total `tot`. Returns the next row count and total. -/
def destination : DestEnv × ℕ × ℕ × ℕ → Rand (ℕ × ℕ)
  | (e, j, cnt, tot) => do
    let prior ← OracleComp.liftRight
      (minimumRate (e.states, e.liveRow, e.colF + e.states * j, e.colT + e.states * j, e.oldRates))
    let _ ← randIterate destStageStep (⟨e.states, j, e.wit, e.stage, prior.1, prior.2⟩,
      e.replicas, e.oldRates, e.oldMeta, e.stageMeta) e.replicas (0, 0)
    destTail (e, j, cnt, tot, prior.1, prior.2)

/-! ## The staging loop -/

theorem tagCandidates_congr {mem mem' : ℕ → ℕ} {e : StageEnv} {R r rates bankMeta : ℕ}
    (hreads : StageReads mem e R r rates bankMeta) (h : ∀ a < e.stage, mem' a = mem a) :
    tagCandidates mem' e R r rates bankMeta = tagCandidates mem e R r rates bankMeta := by
  unfold tagCandidates
  refine List.flatMap_congr fun i hi => ?_
  obtain ⟨-, -, hr1, hr2, hw⟩ := hreads i (List.mem_range.mp hi)
  rw [h _ hr2, h _ (by omega)]
  refine List.flatMap_congr fun k hk => ?_
  have hw0 := hw k (List.mem_range.mp hk) 0 (by omega)
  have hw1 := hw k (List.mem_range.mp hk) 1 (by omega)
  simp only [Nat.add_zero] at hw0
  unfold sampleCandidates storedRate
  simp only [List.filter_cons, List.filter_nil]
  rw [h _ hw0, h _ hw1, h _ hr1, h _ (by omega)]

theorem length_tagCandidates_le (mem : ℕ → ℕ) (e : StageEnv) (R r rates bankMeta : ℕ) :
    (tagCandidates mem e R r rates bankMeta).length ≤
      2 * bankTotal mem e.states R r bankMeta := by
  unfold tagCandidates bankTotal
  rw [List.length_flatMap, Finset.mul_sum, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [List.length_flatMap]
  calc _ ≤ ((List.range (mem (bankMeta + 2 * (R * i + r) + 1))).map fun _ => 2).sum :=
        List.sum_le_sum fun k _ => by
          unfold sampleCandidates
          simp only [List.length_map]
          exact (List.length_filter_le _ _).trans (by simp)
    _ = _ := by simp [Nat.mul_comm]

/-- Replica slices recorded after the staging of `v`: replica `r`'s slice starts after the
earlier ones, its length is recorded, and its tags are in place. -/
def StagedHold (stage stageMeta : ℕ) (v : List (List ℕ)) (mem : ℕ → ℕ) : Prop :=
  ∀ r (hr : r < v.length), mem (stageMeta + 2 * r) = ((v.take r).map List.length).sum ∧
    mem (stageMeta + 2 * r + 1) = v[r].length ∧
    ∀ k (hk : k < v[r].length), mem (stage + ((v.take r).map List.length).sum + k) = v[r][k]

theorem writeTags_of_ge {mem : ℕ → ℕ} {base cursor a : ℕ} (tags : List ℕ)
    (ha : base + cursor + tags.length ≤ a) : writeTags mem base cursor tags a = mem a := by
  induction tags generalizing mem cursor with
  | nil => rfl
  | cons t ts ih =>
    rw [writeTags, ih (by simp at ha ⊢; omega), Function.update_of_ne (by simp at ha; omega)]

theorem stageReads_congr {mem mem' : ℕ → ℕ} {e : StageEnv} {R r rates bankMeta : ℕ}
    (hreads : StageReads mem e R r rates bankMeta) (h : ∀ a < e.stage, mem' a = mem a) :
    StageReads mem' e R r rates bankMeta := fun i hi => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hreads i hi
  rw [h _ h4, h _ (by omega), h _ h3, h _ (by omega)]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The total number of samples in the banks of the first `R'` replicas. -/
def replicaTotal (mem : ℕ → ℕ) (m R R' bankMeta : ℕ) : ℕ :=
  ∑ r ∈ Finset.range R', bankTotal mem m R r bankMeta

theorem sum_take_add_length_le {τ : Type} :
    ∀ (l : List (List τ)) {r : ℕ} (hr : r < l.length),
      ((l.take r).map List.length).sum + l[r].length ≤ (l.map List.length).sum
  | [], _, hr => absurd hr (by simp)
  | a :: l, 0, _ => by simp
  | a :: l, r + 1, hr => by
    have := sum_take_add_length_le l (r := r) (by simpa using hr)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    omega

theorem sum_take_succ {τ : Type} (l : List (List τ)) {r : ℕ} (hr : r < l.length) :
    ((l.take (r + 1)).map List.length).sum = ((l.take r).map List.length).sum + l[r].length := by
  rw [List.take_add_one, List.getElem?_eq_getElem hr, List.map_append, List.sum_append]
  simp

theorem clientState_write (s : Memory.State) (a v : ℕ) :
    (Memory.spec 0).clientState s (Memory.write a v) = ⟨Function.update s.mem a v, s.frontier⟩ :=
  rfl

/-- The relation of the staging loop after `k` replicas with staged tags `v`, from memory `s`. -/
def StageLoopRel (s : Memory.State) (e : StageEnv) (R bankMeta stageMeta : ℕ) (k : ℕ)
    (v : List (List ℕ)) :
    (ℕ × ℕ) × Memory.State → Prop
  | ((r, c), t) => r = k ∧ v.length = k ∧ c = (v.map List.length).sum ∧
    c ≤ 2 * replicaTotal s.mem e.states R k bankMeta ∧ t.frontier = s.frontier ∧
    (∀ a < e.stage, t.mem a = s.mem a) ∧
    (∀ a, e.stage + c ≤ a → (a < stageMeta ∨ stageMeta + 2 * k ≤ a) → t.mem a = s.mem a) ∧
    StagedHold e.stage stageMeta v t.mem

/-- **The staging loop.** Staging every replica in turn is coupled with the independent staging
passes of the replicas; the slices are recorded after one another. -/
theorem stageLoop_refines (w : ℕ) (s : Memory.State) (e : StageEnv) (prior : Rate)
    (hp : e.priorNum = prior.num ∧ e.priorDen = prior.den) (R rates bankMeta stageMeta : ℕ)
    (hreads : ∀ r < R, StageReads s.mem e R r rates bankMeta)
    (h0 : 0 < e.states) (hm : Fits w (e.states + 1)) (hfront : Fits w s.frontier)
    (hprod : ∀ i < e.states, 1 ≤ s.mem (rates + 2 * i) * e.priorDen ∧
      Fits w (s.mem (rates + 2 * i) * e.priorDen) ∧ Fits w (e.priorNum * s.mem (rates + 2 * i + 1)))
    (hroom : e.stage + 2 * replicaTotal s.mem e.states R R bankMeta + 1 ≤ stageMeta)
    (hmeta : stageMeta + 2 * R ≤ s.frontier) :
    Refines w (randIterate destStageStep (e, R, rates, bankMeta, stageMeta) R (0, 0)) s
      ((List.range R).mapM fun r =>
        normalize prior.value (tagCandidates s.mem e R r rates bankMeta))
      (StageLoopRel s e R bankMeta stageMeta R) := by
  refine Refines.iterate_mapM _ (StageLoopRel s e R bankMeta stageMeta) R
    (fun k hk v a t hR => ?_) ⟨rfl, rfl, rfl, by simp, rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun r hr => absurd hr (by simp)⟩
  obtain ⟨k', c⟩ := a
  obtain ⟨rfl, hvlen, hc, hcle, htf, hbelow, habove, hstaged⟩ := hR
  have hreadsT := stageReads_congr (hreads k' hk) hbelow
  have hcands := tagCandidates_congr (hreads k' hk) hbelow
  have hRT : bankTotal t.mem e.states R k' bankMeta = bankTotal s.mem e.states R k' bankMeta :=
    Finset.sum_congr rfl fun i hi => hbelow _ ((hreads k' hk) i (Finset.mem_range.mp hi)).2.2.2.1
  have hsucc : replicaTotal s.mem e.states R (k' + 1) bankMeta =
      replicaTotal s.mem e.states R k' bankMeta + bankTotal s.mem e.states R k' bankMeta :=
    Finset.sum_range_succ _ _
  have hmono : replicaTotal s.mem e.states R (k' + 1) bankMeta ≤
      replicaTotal s.mem e.states R R bankMeta :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hk)
  have hstageFits : Fits w (e.stage + c + 2 * bankTotal s.mem e.states R k' bankMeta + 2) :=
    hfront.of_le (by omega)
  have hfitsT : StageReplicaFits w (e, R, k', rates, bankMeta, c) t := by
    refine ⟨h0, hm, hfront.of_le (by omega), fun i hi => ?_, by rw [hRT]; exact hstageFits,
      by rw [hRT]; exact hfront.of_le (by omega)⟩
    obtain ⟨-, -, hr1, hr2, hw⟩ := hreadsT i hi
    obtain ⟨hp1, hp2, hp3⟩ := hprod i hi
    refine ⟨hr1, hr2, ⟨?_, ?_, ?_⟩, fun k hk => by simpa using hw k hk 1 (by omega)⟩
    · rw [hbelow _ (by omega)]; exact hp1
    · rw [hbelow _ (by omega)]; exact hp2
    · rw [hbelow _ hr1]; exact hp3
  have hv := valid_stageReplica hfitsT (by rw [hRT, htf]; omega)
  have h1 := Refines.of_thinLaw hv
    (ThinLaw.stageReplica w t e prior hp R k' rates bankMeta c hreadsT)
  rw [hcands] at h1
  rw [← bind_pure (normalize prior.value (tagCandidates s.mem e R k' rates bankMeta))]
  dsimp only [destStageStep]
  refine Refines.bind h1 fun tags htags c' t' hrel => ?_
  simp only [appendOut, Prod.mk.injEq] at hrel
  obtain ⟨rfl, rfl⟩ := hrel
  have htl : tags.length ≤ 2 * bankTotal s.mem e.states R k' bankMeta :=
    ((normalize_sublist _ _ htags).length_le.trans (List.length_map _).le).trans
      (length_tagCandidates_le s.mem e R k' rates bankMeta)
  refine Refines.lift_bind ⟨⟨show stageMeta + 2 * k' < t.frontier by omega,
    hfront.of_le (by omega)⟩, trivial⟩ ?_
  refine Refines.lift_bind ⟨⟨show stageMeta + 2 * k' + 1 < t.frontier by omega,
    hfront.of_le (by omega)⟩, trivial⟩ ?_
  refine Refines.pure ?_
  rw [clientState_write, clientState_write, Nat.add_sub_cancel_left]
  have hsum : c + tags.length ≤ 2 * replicaTotal s.mem e.states R R bankMeta := by omega
  refine ⟨rfl, by simp [hvlen], by simp [hc], by omega, htf, fun a ha => ?_, fun a ha ha' => ?_,
    fun r hr => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      writeTags_of_lt (by omega), hbelow a ha]
  · dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      writeTags_of_ge _ (by omega), habove a (by omega) (by omega)]
  · dsimp only
    rw [List.length_append, List.length_singleton] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : r < k' + 1) with hr' | rfl
    · obtain ⟨h1, h2, h3⟩ := hstaged r (by omega)
      have htake : (v ++ [tags]).take r = v.take r := List.take_append_of_le_length (by omega)
      have hget : (v ++ [tags])[r]'(by simp; omega) = v[r]'(by omega) :=
        List.getElem_append_left (by omega)
      have hpre : ((v.take r).map List.length).sum + v[r].length ≤ c :=
        hc ▸ sum_take_add_length_le v (by omega)
      rw [htake, hget]
      refine ⟨?_, ?_, fun kk hkk => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          writeTags_of_ge _ (by omega), h1]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          writeTags_of_ge _ (by omega), h2]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          writeTags_of_lt (by omega), h3 kk hkk]
    · subst hvlen
      have htake : (v ++ [tags]).take v.length = v := List.take_left' rfl
      have hget : (v ++ [tags])[v.length]'(by simp) = tags := by simp
      rw [htake, hget, ← hc]
      refine ⟨?_, ?_, fun kk hkk => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_self]
      · rw [Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          writeTags_getElem _ _ _ _ hkk]

/-! ## The finishing loop -/

/-- The banks of destination `j` for the replicas of `u`, written after `cnt0` rows of the next
cache: metadata, and each retained tag's membership row. -/
def NewBanksHold (e : DestEnv) (j cnt0 : ℕ) (u : List (List ℕ)) (src mem : ℕ → ℕ) : Prop :=
  ∀ r (hr : r < u.length),
    mem (e.newMeta + 2 * (e.replicas * j + r)) = cnt0 + ((u.take r).map List.length).sum ∧
    mem (e.newMeta + 2 * (e.replicas * j + r) + 1) = u[r].length ∧
    ∀ kk < u[r].length, ∀ jj < e.states,
      mem (e.newCache + e.states * (cnt0 + ((u.take r).map List.length).sum + kk) + jj) =
        if src (e.wit + e.states * u[r][kk]! + jj) = 0 then 0 else 1

/-- The relation of the finishing loop after `k` replicas with retained tags `u`. -/
def FinishLoopRel (s : Memory.State) (e : DestEnv) (j cnt0 tot0 fcap : ℕ) (v : List (List ℕ))
    (k : ℕ) (u : List (List ℕ)) : (ℕ × ℕ × ℕ) × Memory.State → Prop
  | ((r, cnt, tot), t) => r = k ∧ u.length = k ∧ cnt = cnt0 + (u.map List.length).sum ∧
    (u.map List.length).sum ≤ ((v.take k).map List.length).sum ∧
    tot = tot0 + (u.map List.length).sum ∧ t.frontier = s.frontier ∧
    (∀ a < s.frontier, (a < e.finish ∨ e.finish + fcap ≤ a) →
      (a < e.newCache + e.states * cnt0 ∨ e.newCache + e.states * cnt ≤ a) →
      (a < e.newMeta + 2 * (e.replicas * j) ∨ e.newMeta + 2 * (e.replicas * j + k) ≤ a) →
      t.mem a = s.mem a) ∧
    NewBanksHold e j cnt0 u s.mem t.mem

/-- **The finishing loop.** Thinning every staged slice in turn and copying the retained rows is
coupled with the independent second passes of the replicas. -/
theorem finishLoop_refines (w : ℕ) (s : Memory.State) (e : DestEnv) (j : ℕ) (next prior : Rate)
    (v : List (List ℕ)) (cnt0 tot0 count : ℕ) (hv : v.length = e.replicas)
    (hstaged : StagedHold e.stage e.stageMeta v s.mem)
    (htags : ∀ r (hr : r < v.length), ∀ tag ∈ v[r], tag < 2 * count)
    (hsum : (v.map List.length).sum ≤ 2 * count)
    (hfront : Fits w s.frontier)
    (hwit : e.wit + e.states * (2 * count) ≤ e.stage)
    (hstage : e.stage + 2 * count ≤ e.stageMeta) (hsm : e.stageMeta + 2 * e.replicas ≤ e.finish)
    (hfin : e.finish + 2 * count < s.frontier)
    (hnc : e.newCache + e.states * (cnt0 + 2 * count) ≤ e.newMeta)
    (hnm : e.newMeta + 2 * (e.replicas * j + e.replicas) ≤ e.wit)
    (hcount : Fits w (cnt0 + 2 * count)) :
    Refines w (randIterate destFinishStep (e.fin, j, next.num, next.den, prior.num, prior.den)
        e.replicas (0, cnt0, tot0)) s
      ((List.range e.replicas).mapM fun r =>
        normalize next.value ((v.getD r []).map fun tag => (tag, prior.value)))
      (FinishLoopRel s e j cnt0 tot0 (2 * count) v e.replicas) := by
  refine Refines.iterate_mapM _ (FinishLoopRel s e j cnt0 tot0 (2 * count) v) e.replicas
    (fun k hk u a t hR => ?_) ⟨rfl, rfl, by simp, by simp, by simp, rfl, fun _ _ _ _ _ => rfl,
      fun r hr => absurd hr (by simp)⟩
  obtain ⟨k', cnt, tot⟩ := a
  obtain ⟨rfl, hulen, hcnt, husum, htot', htf, hsame', hbanks⟩ := hR
  have hsame : ∀ a, (a < e.finish ∨ e.finish + 2 * count ≤ a) →
      (a < e.newCache + e.states * cnt0 ∨ e.newCache + e.states * cnt ≤ a) →
      (a < e.newMeta + 2 * (e.replicas * j) ∨ e.newMeta + 2 * (e.replicas * j + k') ≤ a) →
      a < s.frontier → t.mem a = s.mem a := fun a h1 h2 h3 h4 => hsame' a h4 h1 h2 h3
  have hkv : k' < v.length := hv ▸ hk
  obtain ⟨hs1, hs2, hs3⟩ := hstaged k' hkv
  set start := ((v.take k').map List.length).sum with hstart
  have hpre : start + v[k'].length ≤ (v.map List.length).sum := sum_take_add_length_le v hkv
  -- Memory below the finish area and outside the new rows and banks is as in `s`.
  have hpre' : ((v.take k').map List.length).sum ≤ (v.map List.length).sum := by omega
  have hkeep : ∀ a, a < e.finish → e.wit ≤ a → t.mem a = s.mem a := fun a ha ha' => by
    have : e.states * cnt ≤ e.states * (cnt0 + 2 * count) := Nat.mul_le_mul_left _ (by omega)
    exact hsame a (Or.inl ha) (Or.inr (by omega)) (Or.inr (by omega)) (by omega)
  have hread1 : t.mem (e.stageMeta + 2 * k') = start := by
    rw [hkeep _ (by omega) (by omega), hs1]
  have hread2 : t.mem (e.stageMeta + 2 * k' + 1) = v[k'].length := by
    rw [hkeep _ (by omega) (by omega), hs2]
  have hslice : ∀ kk (hkk : kk < v[k'].length), t.mem (e.stage + start + kk) = v[k'][kk] :=
    fun kk hkk => by rw [hkeep _ (by omega) (by omega), hs3 kk hkk]
  have hcands : (List.range v[k'].length).map (fun kk => (t.mem (e.stage + start + kk),
      prior.value)) = (v.getD k' []).map fun tag => (tag, prior.value) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkv, Option.getD_some]
    refine List.ext_getElem (by simp) fun kk h₁ _ => ?_
    have hkk : kk < v[k'].length := by simpa using h₁
    simp only [List.getElem_map, List.getElem_range]
    rw [hslice kk hkk]
  dsimp only [destFinishStep, DestEnv.fin]
  refine Refines.lift_bind ⟨show e.stageMeta + 2 * k' < t.frontier by omega, trivial⟩ ?_
  refine Refines.lift_bind ⟨show e.stageMeta + 2 * k' + 1 < t.frontier by omega, trivial⟩ ?_
  change Refines w (finishSlice (e.stage + t.mem (e.stageMeta + 2 * k'),
    t.mem (e.stageMeta + 2 * k' + 1), e.finish, next.num, next.den, prior.num, prior.den, 0) >>= _)
    t _ _
  rw [hread1, hread2]
  have hfs := Refines.of_thinLaw (valid_finishSlice (s := t) (by omega) (by omega)
    fun kk hkk => by
      have := htags k' hkv _ (List.getElem_mem hkk)
      rw [hslice kk hkk]
      exact hfront.of_le (by omega))
    (ThinLaw.finishSlice w t next prior (e.stage + start) v[k'].length e.finish 0 (by omega))
  rw [hcands] at hfs
  rw [← bind_pure (normalize next.value ((v.getD k' []).map fun tag => (tag, prior.value)))]
  refine Refines.bind hfs fun tags htags' c' t' hrel => ?_
  simp only [appendOut, Prod.mk.injEq, Nat.zero_add] at hrel
  obtain ⟨rfl, rfl⟩ := hrel
  have hsub : tags.Sublist v[k'] := by
    have := normalize_sublist _ _ htags'
    rwa [List.map_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkv,
      Option.getD_some, show (Prod.fst ∘ fun tag => (tag, prior.value)) = id from rfl,
      List.map_id] at this
  have htl : tags.length ≤ v[k'].length := hsub.length_le
  have htlt : ∀ kk (hkk : kk < tags.length), tags[kk] < 2 * count := fun kk hkk =>
    htags k' hkv _ (hsub.subset (List.getElem_mem hkk))
  have hcnt' : cnt + tags.length ≤ cnt0 + 2 * count := by omega
  have hmc : e.states * (cnt + tags.length) ≤ e.states * (cnt0 + 2 * count) :=
    Nat.mul_le_mul_left _ hcnt'
  set t1 : Memory.State := ⟨writeTags t.mem e.finish 0 tags, t.frontier⟩ with ht1
  have ht1fin : ∀ kk (hkk : kk < tags.length), t1.mem (e.finish + kk) = tags[kk] :=
    fun kk hkk => by simpa using writeTags_getElem t.mem e.finish 0 tags hkk
  have hcopy := copyRetained_spec (w := w) (s := t1) (m := e.states) (wit := e.wit)
    (src := e.finish) (cache := e.newCache) (first := cnt) (len := tags.length)
    ⟨by omega, fun kk hkk => by
      rw [ht1fin kk hkk]
      have := htlt kk hkk
      have : e.states * (tags[kk] + 1) ≤ e.states * (2 * count) := Nat.mul_le_mul_left _ this
      rw [Nat.mul_succ] at this
      omega, show e.finish + tags.length ≤ t.frontier by omega, hcount.of_le hcnt'⟩
    (show Fits w t.frontier by rw [htf]; exact hfront)
  obtain ⟨hvh, -, hmod, -, hf2, hrows⟩ := framedTriple_iff_realization.mp hcopy.2
  refine Refines.lift_bind hvh ?_
  set t2 := (Memory.spec 0).clientState t1 (copyRetained ((e.states, e.wit, e.finish, e.newCache,
    cnt), tags.length)) with ht2
  have hf2' : t2.frontier = s.frontier := hf2.trans htf
  have ht21 : ∀ a < s.frontier, (a < e.newCache + e.states * cnt ∨
      e.newCache + e.states * (cnt + tags.length) ≤ a) → t2.mem a = t1.mem a :=
    fun a ha hn => hmod.mem_eq_of_not_mem (by rw [ht1]; dsimp only; omega)
      (by simp only [Set.mem_Ico]; omega)
  have ht10 : ∀ a, (a < e.finish ∨ e.finish + tags.length ≤ a) → t1.mem a = t.mem a :=
    fun a ha => by
      rcases ha with ha | ha
      · exact writeTags_of_lt (by omega) tags
      · exact writeTags_of_ge tags (by omega)
  have hmeta : e.newCache + e.states * (cnt0 + 2 * count) ≤ e.newMeta := hnc
  refine Refines.lift_bind ⟨⟨show e.newMeta + 2 * (e.replicas * j + k') < t2.frontier by
    rw [hf2']; omega, hcount.of_le (by omega)⟩, trivial⟩ ?_
  refine Refines.lift_bind ⟨⟨show e.newMeta + 2 * (e.replicas * j + k') + 1 < t2.frontier by
    rw [hf2']; omega, hfront.of_le (by omega)⟩, trivial⟩ ?_
  refine Refines.pure ?_
  rw [clientState_write, clientState_write]
  have hsucc := sum_take_succ v hkv
  have hm1 : e.states * cnt0 ≤ e.states * cnt := Nat.mul_le_mul_left _ (by omega)
  have hm2 : e.states * cnt ≤ e.states * (cnt + tags.length) := Nat.mul_le_mul_left _ (by omega)
  have hsumu : ((u ++ [tags]).map List.length).sum = (u.map List.length).sum + tags.length := by
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
  refine ⟨rfl, by simp [hulen], by rw [hsumu]; omega, by rw [hsumu]; omega,
    by rw [hsumu]; omega, hf2', fun a ha h1 h2 h3 => ?_, fun r hr => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      ht21 a ha (by omega), ht10 a (by omega),
      hsame a h1 (by omega) (by omega) ha]
  · dsimp only
    rw [List.length_append, List.length_singleton] at hr
    -- Cells of the new banks below the finish area keep their values through the finish pass.
    have hkeep2 : ∀ a, a < e.newCache + e.states * cnt ∨
        e.newCache + e.states * (cnt + tags.length) ≤ a → a < e.finish →
        t2.mem a = t.mem a := fun a h1 h2 => by
      rw [ht21 a (by omega) h1, ht10 a (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : r < k' + 1) with hr' | rfl
    · obtain ⟨b1, b2, b3⟩ := hbanks r (by omega)
      have htake : (u ++ [tags]).take r = u.take r := List.take_append_of_le_length (by omega)
      have hget : (u ++ [tags])[r]'(by simp; omega) = u[r]'(by omega) :=
        List.getElem_append_left (by omega)
      have hpre2 : ((u.take r).map List.length).sum + u[r].length ≤ (u.map List.length).sum :=
        sum_take_add_length_le u (by omega)
      rw [htake, hget]
      refine ⟨?_, ?_, fun kk hkk jj hjj => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          hkeep2 _ (Or.inr (by omega)) (by omega), b1]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          hkeep2 _ (Or.inr (by omega)) (by omega), b2]
      · have : e.states * (cnt0 + ((u.take r).map List.length).sum + kk) + e.states ≤
            e.states * cnt := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          hkeep2 _ (Or.inl (by omega)) (by omega), b3 kk hkk jj hjj]
    · subst hulen
      have htake : (u ++ [tags]).take u.length = u := List.take_left' rfl
      have hget : (u ++ [tags])[u.length]'(by simp) = tags := by simp
      rw [htake, hget, ← hcnt]
      refine ⟨?_, ?_, fun kk hkk jj hjj => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_self]
      · rw [Function.update_self]
      · have hkm : e.states * (cnt + kk) + e.states ≤ e.states * (cnt + tags.length) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          hrows kk hkk jj hjj, ht1fin kk hkk]
        have hwr : e.wit + e.states * tags[kk] + jj < e.finish := by
          have := htlt kk hkk
          have : e.states * (tags[kk] + 1) ≤ e.states * (2 * count) := Nat.mul_le_mul_left _ this
          rw [Nat.mul_succ] at this
          omega
        rw [ht10 _ (Or.inl hwr), hkeep _ hwr (by omega)]
        simp [hkk]

end Cslib.Complexity.SharpNFA.Client
