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

/-- Word encoding of `DestEnv`. -/
word_enc_structure destEnvWords : DestEnv where
  states : wordWords,
  replicas : wordWords,
  beta : wordWords,
  gamma : wordWords,
  liveRow : wordWords,
  colF : wordWords,
  colT : wordWords,
  oldMeta : wordWords,
  oldRates : wordWords,
  wit : wordWords,
  stage : wordWords,
  stageMeta : wordWords,
  totals : wordWords,
  finish : wordWords,
  newCache : wordWords,
  newMeta : wordWords,
  newRates : wordWords

instance : WordEncoding DestEnv := ⟨17, destEnvWords⟩

/-- Stage replica `r` after cursor `c` and record its slice. -/
def destStageStep : (StageEnv × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) → Rand (ℕ × ℕ)
  | ((e, R, rates, bankMeta, stageMeta), (r, c)) => do
    let c' ← stageReplica (e, R, r, rates, bankMeta, c)
    OracleComp.liftRight (Memory.write (stageMeta + 2 * r) c)
    OracleComp.liftRight (Memory.write (stageMeta + 2 * r + 1) (c' - c))
    Pure.pure (r + 1, c')

/-- Thin the staged slice of replica `r` at the updated rate, copy the retained rows after the
`cnt` rows of the next cache, and record the new bank. -/
def destFinishStep : (DestEnv × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → Rand (ℕ × ℕ × ℕ)
  | ((e, j, nn, nd, pn, pd), (r, cnt, tot)) => do
    let first ← OracleComp.liftRight (Memory.read (e.stageMeta + 2 * r))
    let len ← OracleComp.liftRight (Memory.read (e.stageMeta + 2 * r + 1))
    let c ← finishSlice (e.stage + first, len, e.finish, nn, nd, pn, pd, 0)
    let _ ← OracleComp.liftRight (copyRetained ((e.states, e.wit, e.finish, e.newCache, cnt), c))
    OracleComp.liftRight (Memory.write (e.newMeta + 2 * (e.replicas * j + r)) cnt)
    OracleComp.liftRight (Memory.write (e.newMeta + 2 * (e.replicas * j + r) + 1) c)
    Pure.pure (r + 1, cnt + c, tot + c)

/-- Sample the bank of destination `j` after `cnt` rows of the next cache, with cumulative
total `tot`. Returns the next row count and total. -/
def destination : DestEnv × ℕ × ℕ × ℕ → Rand (ℕ × ℕ)
  | (e, j, cnt, tot) => do
    let prior ← OracleComp.liftRight
      (minimumRate (e.states, e.liveRow, e.colF + e.states * j, e.colT + e.states * j, e.oldRates))
    let _ ← randIterate destStageStep (⟨e.states, j, e.wit, e.stage, prior.1, prior.2⟩,
      e.replicas, e.oldRates, e.oldMeta, e.stageMeta) e.replicas (0, 0)
    let _ ← OracleComp.liftRight (groupTotals (e.stageMeta + 1, e.beta, e.gamma, e.totals))
    let middle ← OracleComp.liftRight (rankMedian (e.totals, e.gamma))
    let next ← OracleComp.liftRight (rateUpdate (prior.1, prior.2, e.beta, middle))
    OracleComp.liftRight (Memory.write (e.newRates + 2 * j) next.1)
    OracleComp.liftRight (Memory.write (e.newRates + 2 * j + 1) next.2)
    let fin ← randIterate destFinishStep (e, j, next.1, next.2, prior.1, prior.2) e.replicas
      (0, cnt, tot)
    Pure.pure (fin.2.1, fin.2.2)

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

theorem clientState_write (s : Memory.State) (a v : ℕ) :
    (Memory.spec 0).clientState s (Memory.write a v) = ⟨Function.update s.mem a v, s.frontier⟩ :=
  rfl

/-- The relation of the staging loop after `k` replicas with staged tags `v`, from memory `s`. -/
def StageLoopRel (s : Memory.State) (e : StageEnv) (R bankMeta stageMeta : ℕ) (k : ℕ)
    (v : List (List ℕ)) :
    (ℕ × ℕ) × Memory.State → Prop
  | ((r, c), t) => r = k ∧ v.length = k ∧ c = (v.map List.length).sum ∧
    c ≤ 2 * replicaTotal s.mem e.states R k bankMeta ∧ t.frontier = s.frontier ∧ (∀ a < e.stage, t.mem a = s.mem a) ∧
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
      ((List.range R).mapM fun r => normalize prior.value (tagCandidates s.mem e R r rates bankMeta))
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

end Cslib.Complexity.SharpNFA.Client
