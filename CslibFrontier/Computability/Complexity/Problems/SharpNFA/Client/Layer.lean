/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Banks
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Rates
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Thin
import CslibFrontier.Probability.PMF.Map

/-!
# Refinement of a destination's staging pass

The tags staged by `stageReplica` decode, through their witness rows, to the candidates
`cachedStateCandidates` of the decoded banks, in the same order and with the same rates. With
`normalize_map`, the decoded staged rows of a replica have the law of
`normalize prior (cachedStateCandidates …)`, the first thinning pass of `sampleCachedState_eq`.

## Main results

* `tagCandidates_decode`: the candidate tags decode to `cachedStateCandidates`.
* `stageReplica_law`: the law of the decoded staged rows of one replica.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The membership row of the witness row of a tag. -/
def tagRow (x : Instance) (mem : ℕ → ℕ) (wit tag : ℕ) : Vector Bool x.states :=
  decodeRow mem (wit + x.states * tag) x.states

theorem optionWord_eq_succ {m : ℕ} {o : Option (Fin m)} {i : ℕ} (hi : i < m) :
    optionWord o = i + 1 ↔ o = some ⟨i, hi⟩ := by
  cases o with
  | none => simp [optionWord]
  | some a => simp [optionWord, Fin.ext_iff]

/-- The banks of the decoded layer are the decoded metadata ranges of the cache. -/
theorem decodeBanks_replica (x : Instance) {R : ℕ} (mem : ℕ → ℕ) (cache bankMeta rates : ℕ)
    {i r : ℕ} (hi : i < x.states) (hr : r < R) :
    ((decodeBanks x R mem cache bankMeta rates)[i]?.bind fun row => row.replicas[r]?).getD [] =
      decodeBank mem cache x.states (mem (bankMeta + 2 * (R * i + r)))
        (mem (bankMeta + 2 * (R * i + r) + 1)) := by
  simp [decodeBanks, hi, hr]

theorem decodeBanks_rate (x : Instance) {R : ℕ} (mem : ℕ → ℕ) (cache bankMeta rates : ℕ)
    {i : ℕ} (hi : i < x.states) :
    ((decodeBanks x R mem cache bankMeta rates)[i]?.map StateSamples.rate).getD Rate.one =
      storedRate mem rates i := by
  simp [decodeBanks, hi, storedRate]

/-- **Candidates.** With the witness rows of the cache in memory, the candidate tags of replica
`r` for destination `j` decode to the cached candidates of the decoded banks. -/
theorem tagCandidates_decode (x : Instance) {R r count cache bankMeta rates wit stage pn pd : ℕ}
    {mem : ℕ → ℕ} (j : Fin x.states) (hr : r < R)
    (hwit : WitnessesHold x cache wit count mem mem)
    (hbanks : ∀ i < x.states,
      mem (bankMeta + 2 * (R * i + r)) + mem (bankMeta + 2 * (R * i + r) + 1) ≤ count) :
    (tagCandidates mem ⟨x.states, j.val, wit, stage, pn, pd⟩ R r rates bankMeta).map
        (fun e => (tagRow x mem wit e.1, e.2)) =
      cachedStateCandidates x (decodeBanks x R mem cache bankMeta rates) j r := by
  rw [cachedStateCandidates_eq, tagCandidates, List.map_flatMap,
    ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  simp only
  rw [decodeBanks_replica x mem cache bankMeta rates i.isLt hr,
    decodeBanks_rate x mem cache bankMeta rates i.isLt, decodeBank, List.flatMap_map,
    List.map_flatMap]
  refine List.flatMap_congr fun k hk => ?_
  have hk : k < mem (bankMeta + 2 * (R * i.val + r) + 1) := List.mem_range.mp hk
  set sample := mem (bankMeta + 2 * (R * i.val + r)) + k
  have hs : sample < count := by have := hbanks i i.isLt; omega
  have hentry (b : Bool) : mem (wit + x.states * (2 * sample + b.toNat) + j.val) =
      optionWord (x.predecessor (rowAt mem (cache + x.states * sample) x.states) b j) :=
    hwit sample hs b j
  have hpred : (fun c : Fin x.states =>
      (decodeRow mem (cache + x.states * sample) x.states)[c.val]) =
      rowAt mem (cache + x.states * sample) x.states := by
    funext c
    simp only [decodeRow, Vector.getElem_ofFn]
  have hrow (b : Bool) : tagRow x mem wit (2 * sample + b.toNat) =
      Vector.ofFn fun a =>
        (x.predecessor (rowAt mem (cache + x.states * sample) x.states) b a).isSome := by
    ext a ha
    have := hwit sample hs b ⟨a, ha⟩
    simp only [tagRow, decodeRow, Vector.getElem_ofFn]
    change decide (mem (wit + x.states * (2 * sample + b.toNat) + a) ≠ 0) = _
    rw [this]
    cases x.predecessor (rowAt mem (cache + x.states * sample) x.states) b ⟨a, ha⟩ <;> rfl
  have h0 := hentry false
  have h1 := hentry true
  have r0 := hrow false
  have r1 := hrow true
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at h0 h1 r0 r1
  rw [hpred]
  simp only [sampleCandidates, List.filter_cons, List.filter_nil, List.filterMap_cons,
    List.filterMap_nil, h0, h1, optionWord_eq_succ i.isLt, decide_eq_true_eq]
  simp only [Fin.eta]
  split_ifs <;> simp [r0, r1]

/-- Every candidate tag names an extension of a sample of the layer. -/
theorem tagCandidates_lt {mem : ℕ → ℕ} {e : StageEnv} {R r rates bankMeta count : ℕ}
    (hbanks : ∀ i < e.states,
      mem (bankMeta + 2 * (R * i + r)) + mem (bankMeta + 2 * (R * i + r) + 1) ≤ count)
    {c : ℕ × ℚ} (hc : c ∈ tagCandidates mem e R r rates bankMeta) : c.1 < 2 * count := by
  simp only [tagCandidates, sampleCandidates, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨i, hi, k, hk, tag, ⟨htag, -⟩, rfl⟩ := hc
  have := hbanks i hi
  rcases htag with rfl | rfl <;> dsimp only <;> omega

theorem writeTags_getElem (mem : ℕ → ℕ) (base c : ℕ) (tags : List ℕ) {k : ℕ}
    (hk : k < tags.length) : writeTags mem base c tags (base + c + k) = tags[k] := by
  induction tags generalizing mem c k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons t ts ih =>
    rw [writeTags]
    cases k with
    | zero =>
      rw [writeTags_of_lt (by omega), Nat.add_zero, Function.update_self]
      rfl
    | succ k =>
      rw [show base + c + (k + 1) = base + (c + 1) + k by omega, ih _ _ (by simpa using hk)]
      rfl

/-- The rows of the tags staged from cursor `c` on, read back from a final cursor and memory. -/
def stagedRows (x : Instance) (wit stage c : ℕ) (res : ℕ × Memory.State) :
    List (Vector Bool x.states) :=
  (List.range (res.1 - c)).map fun k => tagRow x res.2.mem wit (res.2.mem (stage + c + k))

theorem stagedRows_appendOut (x : Instance) (s : Memory.State) {wit stage c : ℕ}
    (tags : List ℕ) (hlt : ∀ tag ∈ tags, wit + x.states * tag + x.states ≤ stage + c) :
    stagedRows x wit stage c (appendOut s stage c tags) = tags.map (tagRow x s.mem wit) := by
  simp only [stagedRows, appendOut, Nat.add_sub_cancel_left]
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [writeTags_getElem _ _ _ _ (by simpa using h₁)]
  have hk := hlt _ (List.getElem_mem (by simpa using h₁))
  ext a ha
  simp only [tagRow, decodeRow, Vector.getElem_ofFn, rowAt]
  rw [writeTags_of_lt (by omega)]

/-- **The first thinning pass.** The rows of the tags staged for replica `r` have the law of
the first thinning pass of `sampleCachedState_eq`: `normalize` of the cached candidates of the
decoded banks at the first-stage rate. -/
theorem stageReplica_law (x : Instance) (w : ℕ) (s : Memory.State) (prior : Rate)
    (j : Fin x.states) {R r count cache bankMeta rates wit stage pn pd c : ℕ}
    (hp : pn = prior.num ∧ pd = prior.den) (hr : r < R)
    (hreads : StageReads s.mem ⟨x.states, j.val, wit, stage, pn, pd⟩ R r rates bankMeta)
    (hwit : WitnessesHold x cache wit count s.mem s.mem)
    (hbanks : ∀ i < x.states,
      s.mem (bankMeta + 2 * (R * i + r)) + s.mem (bankMeta + 2 * (R * i + r) + 1) ≤ count)
    (hstage : wit + x.states * (2 * count) ≤ stage) :
    (runAt w (stageReplica (⟨x.states, j.val, wit, stage, pn, pd⟩, R, r, rates, bankMeta, c)) s).map
        (stagedRows x wit stage c) =
      ProbComp.eval (normalize prior.value
        (cachedStateCandidates x (decodeBanks x R s.mem cache bankMeta rates) j r)) := by
  rw [ThinLaw.stageReplica w s _ prior hp R r rates bankMeta c hreads, PMF.map_comp,
    ← tagCandidates_decode x j hr hwit hbanks (stage := stage) (pn := pn) (pd := pd),
    ← normalize_map, ProbComp.eval_map]
  refine Probability.PMF.map_congr_on_support _ _ _ fun tags htags => ?_
  refine stagedRows_appendOut x s tags fun tag htag => ?_
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp ((normalize_sublist _ _ htags).subset htag)
  have h := tagCandidates_lt hbanks hc'
  have : x.states * (c'.1 + 1) ≤ x.states * (2 * count) := Nat.mul_le_mul_left _ h
  rw [Nat.mul_succ] at this
  omega

/-- **The second thinning pass.** The rows of the tags retained from a staged slice have the law
of the second thinning pass of `sampleCachedState_eq`: `normalize` at the updated rate, each
staged row carrying the first-stage rate as its prior. -/
theorem finishSlice_law (x : Instance) (w : ℕ) (s : Memory.State) (next prior : Rate)
    {src len out wit count c : ℕ} (hsrc : src + len ≤ out)
    (hslice : ∀ k < len, s.mem (src + k) < 2 * count)
    (hout : wit + x.states * (2 * count) ≤ out) :
    (runAt w (finishSlice (src, len, out, next.num, next.den, prior.num, prior.den, c)) s).map
        (stagedRows x wit out c) =
      ProbComp.eval (normalize next.value
        (((List.range len).map fun k => tagRow x s.mem wit (s.mem (src + k))).map
          fun row => (row, prior.value))) := by
  rw [ThinLaw.finishSlice w s next prior src len out c hsrc, PMF.map_comp, List.map_map]
  have hmap := normalize_map next.value
    ((List.range len).map fun k => (s.mem (src + k), prior.value)) (tagRow x s.mem wit)
  rw [List.map_map] at hmap
  rw [show ((fun row => (row, prior.value)) ∘ fun k => tagRow x s.mem wit (s.mem (src + k))) =
    (fun e : ℕ × ℚ => (tagRow x s.mem wit e.1, e.2)) ∘ fun k => (s.mem (src + k), prior.value)
    from rfl, ← hmap, ProbComp.eval_map]
  refine Probability.PMF.map_congr_on_support _ _ _ fun tags htags => ?_
  refine stagedRows_appendOut x s tags fun tag htag => ?_
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp ((normalize_sublist _ _ htags).subset htag)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc'
  have h := hslice k (List.mem_range.mp hk)
  have : x.states * (s.mem (src + k) + 1) ≤ x.states * (2 * count) := Nat.mul_le_mul_left _ h
  rw [Nat.mul_succ] at this
  dsimp only
  omega

end Cslib.Complexity.SharpNFA.Client
