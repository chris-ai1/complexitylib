/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Basic
public import CslibFrontier.DataStructure.StateTransition.Randomized
public import CslibFrontier.Computability.WordRAM.Realization.RandomLoop
public import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.UniformNat

/-!
# Thinning with private coins

The randomized phases of the sampler are `ProbOracleComp Memory.Op.Result` clients. A candidate
is kept by `thinTag`, whose coin is a uniform word `coinWord (q.num * p.den - 1)` compared with
`p.num * q.den`; this is `ProbComp.bernoulliRat (p.value / q.value)` in law
(`eval_ratioCoinDraw`). Loops are the library's `randIterate`.

A thinning scan appends the tags of its retained candidates to an output area. Its law is
`ThinLaw`: the run of the client is the law of `normalize rho L` for an explicit candidate list
`L`, read out through a deterministic function of the retained tags. `ThinLaw.bind` and
`ThinLaw.iterate` compose such laws along `normalize_append`, so a scan over sources, samples and
letters has the law of `normalize` over the concatenated candidate list. `thinTag` is a single
candidate (`ThinLaw.thinTag`), and a deterministic read-only prefix has the empty list.

## Main definitions

* `Rand`, `runAt`, `lift`: clients with coins, their run against memory at word size `w`, and
  deterministic memory clients inside them.
* `thinTag`, `stageReplica`, `finishSlice`: one candidate, the staging pass of a replica, and
  the second pass of a staged slice.
* `writeTags`, `appendOut`, `ThinLaw`: appended tags and the law of a thinning scan.

## Main results

* `eval_ratioCoinDraw`: the threshold coin has the law of `bernoulliRat (p.value / q.value)`.
* `ThinLaw.bind`, `ThinLaw.iterate`, `ThinLaw.pure`, `ThinLaw.thinTag`: the composition rules.
* `ThinLaw.stageReplica`, `ThinLaw.finishSlice`: the laws of the two passes.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- Memory clients with private uniform coins. -/
abbrev Rand (α : Type) := ProbOracleComp Memory.Op.Result α

/-- The joint law of the result and final memory of a client with coins at word size `w`. -/
noncomputable abbrev runAt {α : Type} (w : ℕ) (p : Rand α) (s : Memory.State) :
    PMF (α × Memory.State) :=
  (Memory.spec w).toRandomized.withCoins.run p s

/-- A deterministic memory client inside a client with coins. -/
abbrev lift {α : Type} (p : Memory.Prog α) : Rand α := OracleComp.liftRight p

theorem runAt_lift {α : Type} (w : ℕ) (p : Memory.Prog α) (s : Memory.State) :
    runAt w (lift p) s =
      PMF.pure ((Memory.spec 0).clientResult s p, (Memory.spec 0).clientState s p) := by
  rw [runAt, RandomizedSpec.withCoins_run_liftRight, StateTransitionSpec.run_toRandomized,
    ← clientResult_width w, ← clientState_width w]
  rfl

theorem runAt_bind {α β : Type} (w : ℕ) (p : Rand α) (k : α → Rand β) (s : Memory.State) :
    runAt w (p >>= k) s = (runAt w p s).bind fun (a, s') => runAt w (k a) s' :=
  RandomizedSpec.run_bind _ _ _ _

theorem runAt_pure {α : Type} (w : ℕ) (a : α) (s : Memory.State) :
    runAt w (pure a) s = PMF.pure (a, s) := rfl

/-! ## The rate-ratio coin -/

/-- The threshold comparison of a uniform draw is the Bernoulli coin of the rate ratio. -/
theorem eval_ratioCoinDraw (p q : Rate) :
    (ProbComp.eval (ProbComp.unifFin (q.num * p.den - 1))).map
        (fun u => decide (u.val < p.num * q.den)) =
      ProbComp.eval (ProbComp.bernoulliRat (p.value / q.value)) := by
  have hpos : 0 < q.num * p.den := Nat.mul_pos q.num_pos p.den_pos
  apply Probability.PMF.ext_bool
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [ProbComp.eval_unifFin, Probability.uniformFin_decide_lt, Nat.sub_add_cancel hpos,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ProbComp.toReal_eval_bernoulliRat_true, max_eq_left]
  · have hdReal : (0 : ℝ) < (q.num * p.den : ℕ) := by exact_mod_cast hpos
    rw [Rate.div_value, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_min,
      ← min_div_div_right hdReal.le, div_self hdReal.ne', min_comm]
  · exact_mod_cast (div_pos p.value_pos q.value_pos).le

/-! ## Thinning laws -/

/-- Write `tags` to the consecutive cells `base + cursor`, `base + cursor + 1`, …. -/
def writeTags (mem : ℕ → ℕ) (base cursor : ℕ) : List ℕ → ℕ → ℕ
  | [] => mem
  | t :: ts => writeTags (Function.update mem (base + cursor) t) base (cursor + 1) ts

theorem writeTags_append (mem : ℕ → ℕ) (base cursor : ℕ) (t₁ t₂ : List ℕ) :
    writeTags mem base cursor (t₁ ++ t₂) =
      writeTags (writeTags mem base cursor t₁) base (cursor + t₁.length) t₂ := by
  induction t₁ generalizing mem cursor with
  | nil => rfl
  | cons t ts ih =>
    rw [List.cons_append, writeTags, writeTags, ih, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1]

/-- Cells below the first written cell keep their contents. -/
theorem writeTags_of_lt {mem : ℕ → ℕ} {base cursor a : ℕ} (ha : a < base + cursor)
    (tags : List ℕ) : writeTags mem base cursor tags a = mem a := by
  induction tags generalizing mem cursor with
  | nil => rfl
  | cons t ts ih =>
    rw [writeTags, ih (by omega), Function.update_of_ne (by omega)]

/-- The retained tags appended from `cursor` on, as the cursor and the memory they leave. -/
def appendOut (s : Memory.State) (base cursor : ℕ) (tags : List ℕ) : ℕ × Memory.State :=
  (cursor + tags.length, ⟨writeTags s.mem base cursor tags, s.frontier⟩)

theorem appendOut_append (s : Memory.State) (base cursor : ℕ) (t₁ t₂ : List ℕ) :
    appendOut (appendOut s base cursor t₁).2 base (appendOut s base cursor t₁).1 t₂ =
      appendOut s base cursor (t₁ ++ t₂) := by
  simp only [appendOut, writeTags_append, List.length_append, Nat.add_assoc]

/-- The client `p` thins the candidates `L` at rate `rho`: its run from `s` is the law of the
retained candidates, read out by the deterministic `out`. -/
def ThinLaw {σ : Type} (w : ℕ) (p : Rand σ) (s : Memory.State) (rho : ℚ) (L : List (ℕ × ℚ))
    (out : List ℕ → σ × Memory.State) : Prop :=
  runAt w p s = (ProbComp.eval (normalize rho L)).map out

namespace ThinLaw

variable {σ τ : Type} {w : ℕ} {s : Memory.State} {rho : ℚ}

theorem normalize_nil (rho : ℚ) : normalize rho ([] : List (ℕ × ℚ)) = Pure.pure [] := by
  simpa using normalize_commonPrior rho 0 ([] : List ℕ)

/-- A return thins no candidate. -/
theorem pure {a : σ} {out : List ℕ → σ × Memory.State} (h : out [] = (a, s)) :
    ThinLaw w (Pure.pure a) s rho [] out := by
  simp only [ThinLaw, runAt_pure, normalize_nil, ProbComp.eval_pure, PMF.pure_map, h]

/-- **Sequencing.** The candidates of a scan followed by a continuation are concatenated, as long
as the continuation's candidates do not depend on the first scan's retained tags and its readout
continues the first one's. -/
theorem bind {p : Rand σ} {k : σ → Rand τ} {L₁ L₂ : List (ℕ × ℚ)}
    {out₁ : List ℕ → σ × Memory.State} {out : List ℕ → τ × Memory.State}
    (hp : ThinLaw w p s rho L₁ out₁)
    (hk : ∀ t₁, ThinLaw w (k (out₁ t₁).1) (out₁ t₁).2 rho L₂ fun t₂ => out (t₁ ++ t₂)) :
    ThinLaw w (p >>= k) s rho (L₁ ++ L₂) out := by
  unfold ThinLaw at hp hk ⊢
  rw [runAt_bind, hp, PMF.bind_map, normalize_append]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind]
  congr 1 with t₁
  rw [Function.comp_apply, hk t₁]
  simp only [PMF.pure_map]
  rfl

/-- A returned function of a scan's result. -/
theorem bind_pure {p : Rand σ} {g : σ → τ} {L : List (ℕ × ℚ)}
    {out₁ : List ℕ → σ × Memory.State} {out : List ℕ → τ × Memory.State}
    (hp : ThinLaw w p s rho L out₁) (h : ∀ t, out t = (g (out₁ t).1, (out₁ t).2)) :
    ThinLaw w (p >>= fun a => Pure.pure (g a)) s rho L out := by
  have := ThinLaw.bind (k := fun a => Pure.pure (g a)) (L₂ := []) (out := out) hp
    fun t₁ => ThinLaw.pure (by rw [List.append_nil, h])
  rwa [List.append_nil] at this

/-- A deterministic read-only prefix adds no candidate. -/
theorem lift_bind {α : Type} {q : Memory.Prog α} {k : α → Rand σ} {L : List (ℕ × ℚ)}
    {out : List ℕ → σ × Memory.State} (hq : (Memory.spec 0).clientState s q = s)
    (hk : ThinLaw w (k ((Memory.spec 0).clientResult s q)) s rho L out) :
    ThinLaw w (lift q >>= k) s rho L out := by
  unfold ThinLaw at hk ⊢
  rw [runAt_bind, runAt_lift, PMF.pure_bind, hq]
  exact hk

/-- Two clients with the same run have the same law. -/
theorem congr {p q : Rand σ} {L : List (ℕ × ℚ)} {out : List ℕ → σ × Memory.State}
    (h : ThinLaw w p s rho L out) (hpq : runAt w q s = runAt w p s) :
    ThinLaw w q s rho L out := hpq.trans h

end ThinLaw

/-- Keep the candidate `tag` with probability `(pn / pd) / (qn / qd)`, appending it at
`base + cursor` when retained; return the next cursor. The coin draws `u` below `qn * pd` and
keeps when `u < pn * qd`. -/
def thinTag : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Rand ℕ
  | (base, tag, pn, pd, qn, qd, cursor) => do
    let u ← coinWord (qn * pd - 1)
    if u < pn * qd then do
      OracleComp.liftRight (Memory.write (base + cursor) tag)
      Pure.pure (cursor + 1)
    else Pure.pure cursor

/-- **One candidate.** `thinTag` thins the single candidate `(tag, q.value)` at rate `p.value`. -/
theorem ThinLaw.thinTag (w : ℕ) (s : Memory.State) (base tag cursor : ℕ) (p q : Rate) :
    ThinLaw w (Client.thinTag (base, tag, p.num, p.den, q.num, q.den, cursor)) s p.value
      [(tag, q.value)] (appendOut s base cursor) := by
  have hn : normalize p.value [(tag, q.value)] =
      (fun keep => if keep then [tag] else []) <$>
        ProbComp.bernoulliRat (p.value / q.value) := by
    rw [show [(tag, q.value)] = [tag].map fun e => (e, q.value) from rfl, normalize_commonPrior]
    simp only [List.filterMapM_cons, List.filterMapM_nil, bind_pure_comp]
    rw [bind_map_left, ← bind_pure_comp]
    refine congrArg (ProbComp.bernoulliRat (p.value / q.value) >>= ·) (funext fun keep => ?_)
    cases keep <;> rfl
  unfold ThinLaw
  dsimp only [Client.thinTag]
  rw [hn, ProbComp.eval_map, ← eval_ratioCoinDraw, PMF.map_comp, PMF.map_comp,
    runAt, coinWord, bind_map_left, RandomizedSpec.withCoins_run_sample_bind,
    ← PMF.bind_pure_comp]
  congr 1 with u
  by_cases hu : u.val < p.num * q.den
  · simp only [Function.comp_apply, hu, decide_true, ↓reduceIte]
    rw [← runAt, runAt_bind, runAt_lift, PMF.pure_bind]
    rfl
  · simp only [Function.comp_apply, hu, decide_false, ↓reduceIte]
    rfl

/-! ## Loops -/

/-- **Loops.** If iteration `k < N`, run from the state that the retained tags `t` of the earlier
iterations reach, thins the candidates `L k` and continues the readout, the loop thins their
concatenation. -/
theorem ThinLaw.iterate {δ σ : Type} {w : ℕ} {rho : ℚ} (body : δ × σ → Rand σ) (d : δ)
    (L : ℕ → List (ℕ × ℚ)) (out : ℕ → List ℕ → σ × Memory.State) (N : ℕ)
    (hstep : ∀ k < N, ∀ t, ThinLaw w (body (d, (out k t).1)) (out k t).2 rho (L k)
      fun t' => out (k + 1) (t ++ t'))
    (n k : ℕ) (hn : k + n ≤ N) (t : List ℕ) :
    ThinLaw w (randIterate body d n (out k t).1) (out k t).2 rho
      ((List.range n).flatMap fun i => L (k + i)) fun t' => out (k + n) (t ++ t') := by
  induction n generalizing k t with
  | zero =>
    exact ThinLaw.pure (by simp)
  | succ n ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    refine ThinLaw.bind (hstep k (by omega) t) fun t₁ => ?_
    have := ih (k + 1) (by omega) (t ++ t₁)
    simp only [List.append_assoc, Nat.add_assoc, Nat.add_comm 1 n] at this
    simpa only [Nat.add_zero, Nat.add_comm 1, Nat.add_assoc] using this

/-! ## Staging: the first thinning pass of a destination -/

/-- The words of a destination's staging pass besides its loops' state. -/
structure StageEnv where
  /-- The number of states. -/
  states : ℕ
  /-- The destination. -/
  dest : ℕ
  /-- The witness rows. -/
  wit : ℕ
  /-- The output area for staged tags. -/
  stage : ℕ
  /-- The numerator of the first-stage rate. -/
  priorNum : ℕ
  /-- The denominator of the first-stage rate. -/
  priorDen : ℕ

/-- Word encoding of `StageEnv`. -/
word_enc_structure stageEnvWords : StageEnv where
  states : wordWords,
  dest : wordWords,
  wit : wordWords,
  stage : wordWords,
  priorNum : wordWords,
  priorDen : wordWords

instance : WordEncoding StageEnv := ⟨6, stageEnvWords⟩

/-- Test the tag against source `i`: it is a candidate when its witness entry for the
destination is `i + 1`; a candidate is kept with probability `prior / q`. -/
def stageTag : StageEnv × ℕ × ℕ × ℕ × ℕ × ℕ → Rand ℕ
  | (e, i, qn, qd, tag, cursor) => do
    let v ← OracleComp.liftRight (Memory.read (e.wit + e.states * tag + e.dest))
    if v = i + 1 then thinTag (e.stage, tag, e.priorNum, e.priorDen, qn, qd, cursor)
    else Pure.pure cursor

/-- Both extensions of sample `first + k` of a bank of source `i` with rate `qn / qd`. -/
def stageSampleStep : (StageEnv × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) → Rand (ℕ × ℕ)
  | ((e, i, qn, qd, first), (k, cursor)) => do
    let c ← stageTag (e, i, qn, qd, 2 * (first + k), cursor)
    let c' ← stageTag (e, i, qn, qd, 2 * (first + k) + 1, c)
    Pure.pure (k + 1, c')

/-- The bank of source `i` for replica `r`: its rate and samples are read from `rates` and
`bankMeta`. -/
def stageSourceStep : (StageEnv × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) → Rand (ℕ × ℕ)
  | ((e, R, r, rates, bankMeta), (i, cursor)) => do
    let qn ← OracleComp.liftRight (Memory.read (rates + 2 * i))
    let qd ← OracleComp.liftRight (Memory.read (rates + 2 * i + 1))
    let first ← OracleComp.liftRight (Memory.read (bankMeta + 2 * (R * i + r)))
    let len ← OracleComp.liftRight (Memory.read (bankMeta + 2 * (R * i + r) + 1))
    let res ← randIterate stageSampleStep (e, i, qn, qd, first) len (0, cursor)
    Pure.pure (i + 1, res.2)

/-- The staging pass of replica `r`: the sources in state order. Returns the next cursor. -/
def stageReplica : StageEnv × ℕ × ℕ × ℕ × ℕ × ℕ → Rand ℕ
  | (e, R, r, rates, bankMeta, cursor) => do
    let res ← randIterate stageSourceStep (e, R, r, rates, bankMeta) e.states (0, cursor)
    Pure.pure res.2

/-- The candidate tags of one sample's two extensions for source `i`, with the source rate. -/
def sampleCandidates (mem : ℕ → ℕ) (e : StageEnv) (i : ℕ) (q : ℚ) (sample : ℕ) :
    List (ℕ × ℚ) :=
  ([2 * sample, 2 * sample + 1].filter fun tag =>
    decide (mem (e.wit + e.states * tag + e.dest) = i + 1)).map fun tag => (tag, q)

/-- The candidate tags of replica `r`, in the scan order of `stageReplica`. -/
def tagCandidates (mem : ℕ → ℕ) (e : StageEnv) (R r rates bankMeta : ℕ) : List (ℕ × ℚ) :=
  (List.range e.states).flatMap fun i =>
    (List.range (mem (bankMeta + 2 * (R * i + r) + 1))).flatMap fun k =>
      sampleCandidates mem e i (storedRate mem rates i).value
        (mem (bankMeta + 2 * (R * i + r)) + k)

theorem appendOut_fst_snd (s : Memory.State) (base cursor : ℕ) (t : List ℕ) :
    (appendOut s base cursor t).2.frontier = s.frontier := rfl

/-- One candidate test, at any state reached by appending to the output area. -/
theorem ThinLaw.stageTag (w : ℕ) (s : Memory.State) (e : StageEnv) (prior q : Rate)
    (hp : e.priorNum = prior.num ∧ e.priorDen = prior.den) (i tag c : ℕ) (t : List ℕ)
    (hread : e.wit + e.states * tag + e.dest < e.stage) :
    ThinLaw w (Client.stageTag (e, i, q.num, q.den, tag, (appendOut s e.stage c t).1))
      (appendOut s e.stage c t).2 prior.value
      (if s.mem (e.wit + e.states * tag + e.dest) = i + 1 then [(tag, q.value)] else [])
      fun t' => appendOut s e.stage c (t ++ t') := by
  dsimp only [Client.stageTag]
  refine ThinLaw.lift_bind rfl ?_
  have hmem : (appendOut s e.stage c t).2.mem (e.wit + e.states * tag + e.dest) =
      s.mem (e.wit + e.states * tag + e.dest) := writeTags_of_lt (by omega) t
  change ThinLaw w (if (appendOut s e.stage c t).2.mem (e.wit + e.states * tag + e.dest) = i + 1
    then _ else _) _ _ _ _
  rw [hmem]
  split_ifs
  · rw [hp.1, hp.2]
    have h := ThinLaw.thinTag w (appendOut s e.stage c t).2 e.stage tag
      (appendOut s e.stage c t).1 prior q
    unfold ThinLaw at h ⊢
    rw [h]
    exact congrArg (PMF.map · _) (funext fun t' => appendOut_append s e.stage c t t')
  · exact ThinLaw.pure (by simp [appendOut])

theorem sampleCandidates_eq (mem : ℕ → ℕ) (e : StageEnv) (i : ℕ) (q : ℚ) (sample : ℕ) :
    sampleCandidates mem e i q sample =
      (if mem (e.wit + e.states * (2 * sample) + e.dest) = i + 1 then [(2 * sample, q)]
        else []) ++
      (if mem (e.wit + e.states * (2 * sample + 1) + e.dest) = i + 1 then
        [(2 * sample + 1, q)] else []) := by
  unfold sampleCandidates
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  split_ifs <;> rfl

/-- One sample's two candidate tests. -/
theorem ThinLaw.stageSampleStep (w : ℕ) (s : Memory.State) (e : StageEnv) (prior q : Rate)
    (hp : e.priorNum = prior.num ∧ e.priorDen = prior.den) (i first c k : ℕ)
    (hread : ∀ b < 2, e.wit + e.states * (2 * (first + k) + b) + e.dest < e.stage)
    (t : List ℕ) :
    ThinLaw w (Client.stageSampleStep ((e, i, q.num, q.den, first),
        (k, (appendOut s e.stage c t).1))) (appendOut s e.stage c t).2 prior.value
      (sampleCandidates s.mem e i q.value (first + k))
      fun t' => ((k + 1, (appendOut s e.stage c (t ++ t')).1),
        (appendOut s e.stage c (t ++ t')).2) := by
  rw [sampleCandidates_eq, Client.stageSampleStep]
  refine ThinLaw.bind
    (ThinLaw.stageTag w s e prior q hp i _ c t (by simpa using hread 0 (by omega))) fun t₁ => ?_
  have h₂ := ThinLaw.stageTag w s e prior q hp i (2 * (first + k) + 1) c (t ++ t₁)
    (hread 1 (by omega))
  exact ThinLaw.bind_pure h₂ fun t₂ => by simp only [List.append_assoc]

/-- The samples of one bank. -/
theorem ThinLaw.stageSamples (w : ℕ) (s : Memory.State) (e : StageEnv) (prior q : Rate)
    (hp : e.priorNum = prior.num ∧ e.priorDen = prior.den) (i first len c : ℕ)
    (hread : ∀ k < len, ∀ b < 2, e.wit + e.states * (2 * (first + k) + b) + e.dest < e.stage)
    (t₀ : List ℕ) :
    ThinLaw w (randIterate Client.stageSampleStep (e, i, q.num, q.den, first) len
        (0, (appendOut s e.stage c t₀).1)) (appendOut s e.stage c t₀).2 prior.value
      ((List.range len).flatMap fun k => sampleCandidates s.mem e i q.value (first + k))
      fun t' => ((len, (appendOut s e.stage c (t₀ ++ t')).1),
        (appendOut s e.stage c (t₀ ++ t')).2) := by
  let out : ℕ → List ℕ → (ℕ × ℕ) × Memory.State := fun k t =>
    ((k, (appendOut s e.stage c (t₀ ++ t)).1), (appendOut s e.stage c (t₀ ++ t)).2)
  have h := ThinLaw.iterate (w := w) (rho := prior.value) Client.stageSampleStep
    (e, i, q.num, q.den, first) (fun k => sampleCandidates s.mem e i q.value (first + k)) out len
    (fun k hk t => by
      have := ThinLaw.stageSampleStep w s e prior q hp i first c k (hread k hk) (t₀ ++ t)
      simpa only [out, List.append_assoc] using this) len 0 (by omega) []
  simpa only [out, List.append_nil, List.nil_append, Nat.zero_add] using h

/-- The memory a staging pass reads: rates valid, and every read below the output area. -/
def StageReads (mem : ℕ → ℕ) (e : StageEnv) (R r rates bankMeta : ℕ) : Prop :=
  ∀ i < e.states, 0 < mem (rates + 2 * i) ∧ mem (rates + 2 * i) ≤ mem (rates + 2 * i + 1) ∧
    rates + 2 * i + 1 < e.stage ∧ bankMeta + 2 * (R * i + r) + 1 < e.stage ∧
    ∀ k < mem (bankMeta + 2 * (R * i + r) + 1), ∀ b < 2,
      e.wit + e.states * (2 * (mem (bankMeta + 2 * (R * i + r)) + k) + b) + e.dest < e.stage

/-- One source bank. -/
theorem ThinLaw.stageSourceStep (w : ℕ) (s : Memory.State) (e : StageEnv) (prior : Rate)
    (hp : e.priorNum = prior.num ∧ e.priorDen = prior.den) (R r rates bankMeta c i : ℕ)
    (hi : i < e.states) (hreads : StageReads s.mem e R r rates bankMeta) (t₀ : List ℕ) :
    ThinLaw w (Client.stageSourceStep ((e, R, r, rates, bankMeta),
        (i, (appendOut s e.stage c t₀).1))) (appendOut s e.stage c t₀).2 prior.value
      ((List.range (s.mem (bankMeta + 2 * (R * i + r) + 1))).flatMap fun k =>
        sampleCandidates s.mem e i (storedRate s.mem rates i).value
          (s.mem (bankMeta + 2 * (R * i + r)) + k))
      fun t' => ((i + 1, (appendOut s e.stage c (t₀ ++ t')).1),
        (appendOut s e.stage c (t₀ ++ t')).2) := by
  obtain ⟨hpos, hle, hr, hm, hw⟩ := hreads i hi
  obtain ⟨hn, hd⟩ := storedRate_num_den ⟨hpos, hle⟩
  have hmem : ∀ a < e.stage, (appendOut s e.stage c t₀).2.mem a = s.mem a :=
    fun a ha => writeTags_of_lt (by omega) t₀
  rw [Client.stageSourceStep]
  refine ThinLaw.lift_bind rfl ?_
  refine ThinLaw.lift_bind rfl ?_
  refine ThinLaw.lift_bind rfl ?_
  refine ThinLaw.lift_bind rfl ?_
  change ThinLaw w (randIterate Client.stageSampleStep
    (e, i, (appendOut s e.stage c t₀).2.mem (rates + 2 * i),
      (appendOut s e.stage c t₀).2.mem (rates + 2 * i + 1),
      (appendOut s e.stage c t₀).2.mem (bankMeta + 2 * (R * i + r)))
    ((appendOut s e.stage c t₀).2.mem (bankMeta + 2 * (R * i + r) + 1))
    (0, (appendOut s e.stage c t₀).1) >>= fun res => Pure.pure (i + 1, res.2)) _ _ _ _
  rw [hmem _ (by omega), hmem _ hr, hmem _ (by omega), hmem _ hm, ← hn, ← hd]
  exact ThinLaw.bind_pure (ThinLaw.stageSamples w s e prior _ hp i _ _ c hw t₀)
    fun _ => rfl

/-- **Staging.** The staging pass of replica `r` thins the candidate tags at the first-stage
rate and appends the retained tags after `c`. -/
theorem ThinLaw.stageReplica (w : ℕ) (s : Memory.State) (e : StageEnv) (prior : Rate)
    (hp : e.priorNum = prior.num ∧ e.priorDen = prior.den) (R r rates bankMeta c : ℕ)
    (hreads : StageReads s.mem e R r rates bankMeta) :
    ThinLaw w (Client.stageReplica (e, R, r, rates, bankMeta, c)) s prior.value
      (tagCandidates s.mem e R r rates bankMeta) (appendOut s e.stage c) := by
  let out : ℕ → List ℕ → (ℕ × ℕ) × Memory.State := fun i t =>
    ((i, (appendOut s e.stage c t).1), (appendOut s e.stage c t).2)
  have h := ThinLaw.iterate (w := w) (rho := prior.value) Client.stageSourceStep
    (e, R, r, rates, bankMeta) _ out e.states
    (fun i hi t => ThinLaw.stageSourceStep w s e prior hp R r rates bankMeta c i hi hreads t)
    e.states 0 (by omega) []
  simp only [out, List.nil_append, Nat.zero_add] at h
  dsimp only [Client.stageReplica]
  exact ThinLaw.bind_pure h fun _ => rfl

/-! ## Finishing: the second thinning pass of a replica -/

/-- Thin the staged tag at `src + k` with probability `(nn / nd) / (pn / pd)`. -/
def finishStep : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) → Rand (ℕ × ℕ)
  | ((src, out, nn, nd, pn, pd), (k, cursor)) => do
    let tag ← OracleComp.liftRight (Memory.read (src + k))
    let c ← thinTag (out, tag, nn, nd, pn, pd, cursor)
    Pure.pure (k + 1, c)

/-- The second thinning pass of a staged slice of `len` tags at `src`, appending the retained
tags at `out + cursor`. Returns the next cursor. -/
def finishSlice : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Rand ℕ
  | (src, len, out, nn, nd, pn, pd, cursor) => do
    let res ← randIterate finishStep (src, out, nn, nd, pn, pd) len (0, cursor)
    Pure.pure res.2

/-- **The second thinning pass.** Each staged tag is a candidate with the first-stage rate as its
prior; they are thinned at the updated rate. -/
theorem ThinLaw.finishSlice (w : ℕ) (s : Memory.State) (next prior : Rate)
    (src len out c : ℕ) (hsrc : src + len ≤ out) :
    ThinLaw w (Client.finishSlice (src, len, out, next.num, next.den, prior.num, prior.den, c)) s
      next.value ((List.range len).map fun k => (s.mem (src + k), prior.value))
      (appendOut s out c) := by
  let o : ℕ → List ℕ → (ℕ × ℕ) × Memory.State := fun k t =>
    ((k, (appendOut s out c t).1), (appendOut s out c t).2)
  have h := ThinLaw.iterate (w := w) (rho := next.value) Client.finishStep
    (src, out, next.num, next.den, prior.num, prior.den)
    (fun k => [(s.mem (src + k), prior.value)]) o len (fun k hk t => by
      rw [Client.finishStep]
      refine ThinLaw.lift_bind rfl ?_
      change ThinLaw w (Client.thinTag (out, (appendOut s out c t).2.mem (src + k), next.num,
        next.den, prior.num, prior.den, (appendOut s out c t).1) >>= fun c' =>
          Pure.pure (k + 1, c')) _ _ _ _
      rw [show (appendOut s out c t).2.mem (src + k) = s.mem (src + k) from
        writeTags_of_lt (by omega) t]
      refine ThinLaw.bind_pure (ThinLaw.thinTag w _ out _ _ next prior) fun t' => ?_
      simp only [o, appendOut_append]) len 0 (by omega) []
  have h' : ThinLaw w (randIterate Client.finishStep
      (src, out, next.num, next.den, prior.num, prior.den) len (0, c)) s next.value
      ((List.range len).map fun k => (s.mem (src + k), prior.value))
      fun t' => ((len, (appendOut s out c t').1), (appendOut s out c t').2) := by
    simp only [o, List.nil_append, Nat.zero_add] at h
    rw [List.map_eq_flatMap]
    exact h
  dsimp only [Client.finishSlice]
  exact ThinLaw.bind_pure h' fun _ => rfl

end Cslib.Complexity.SharpNFA.Client
