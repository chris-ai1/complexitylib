/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Basic
public import CslibFrontier.DataStructure.StateTransition.Randomized
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.UniformNat

/-!
# Thinning with private coins

The randomized phases of the sampler are `ProbOracleComp Memory.Op.Result` clients. Their
coins are uniform draws: `ratioCoin` keeps a candidate with probability `p / q` for two
unreduced rates by drawing below `q.num * p.den` and comparing with `p.num * q.den`, which is
`ProbComp.bernoulliRat (p.value / q.value)` in law (`run_ratioCoin`).

A thinning scan appends the tags of its retained candidates to an output area. Its law is
`ThinLaw`: the run of the client is the law of `normalize rho L` for an explicit candidate list
`L`, read out through a deterministic function of the retained tags. `ThinLaw.bind` and
`ThinLaw.iterate` compose such laws along `normalize_append`, so a scan over sources, samples and
letters has the law of `normalize` over the concatenated candidate list. `thinTag` is a single
candidate (`ThinLaw.thinTag`), and a deterministic read-only prefix has the empty list.

## Main definitions

* `Rand`, `runAt`, `lift`: clients with coins, their run against memory at word size `w`, and
  deterministic memory clients inside them.
* `ratioCoin`, `thinTag`: one rate-ratio coin, and one candidate appended when retained.
* `iterateRand`: runtime-bounded iteration of a client with coins.
* `writeTags`, `ThinLaw`: appended tags and the law of a thinning scan.

## Main results

* `run_ratioCoin`: the coin has the law of `bernoulliRat (p.value / q.value)`.
* `ThinLaw.bind`, `ThinLaw.iterate`, `ThinLaw.pure`, `ThinLaw.thinTag`: the composition rules.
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

/-- Keep with probability `(pn / pd) / (qn / qd)`: draw `u` below `qn * pd` and keep when
`u < pn * qd`. -/
def ratioCoin (pn pd qn qd : ℕ) : Rand Bool := do
  let u ← ProbOracleComp.sample (ProbComp.unifFin (qn * pd - 1))
  pure (decide (u.val < pn * qd))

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

/-- **The coin.** It has the law of `bernoulliRat (p.value / q.value)` and leaves memory
unchanged. -/
theorem run_ratioCoin (w : ℕ) (p q : Rate) (s : Memory.State) :
    runAt w (ratioCoin p.num p.den q.num q.den) s =
      (ProbComp.eval (ProbComp.bernoulliRat (p.value / q.value))).map (·, s) := by
  rw [ratioCoin, runAt, RandomizedSpec.withCoins_run_sample_bind, ← eval_ratioCoinDraw,
    PMF.map_comp]
  rfl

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
`base + cursor` when retained; return the next cursor. -/
def thinTag (base tag pn pd qn qd cursor : ℕ) : Rand ℕ := do
  let keep ← ratioCoin pn pd qn qd
  if keep then do
    let _ ← lift (Memory.write (base + cursor) tag)
    Pure.pure (cursor + 1)
  else Pure.pure cursor

/-- **One candidate.** `thinTag` thins the single candidate `(tag, q.value)` at rate `p.value`. -/
theorem ThinLaw.thinTag (w : ℕ) (s : Memory.State) (base tag cursor : ℕ) (p q : Rate) :
    ThinLaw w (Client.thinTag base tag p.num p.den q.num q.den cursor) s p.value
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
  rw [Client.thinTag, runAt_bind, run_ratioCoin, PMF.bind_map, hn, ProbComp.eval_map,
    PMF.map_comp]
  rw [← PMF.bind_pure_comp]
  congr 1 with keep
  cases keep
  · rfl
  · simp only [Function.comp_apply, ite_true, runAt_bind, runAt_lift, PMF.pure_bind]
    rfl

/-! ## Loops -/

/-- Runtime-bounded iteration of a client with coins. -/
def iterateRand {δ σ : Type} (body : δ × σ → Rand σ) (d : δ) : ℕ → σ → Rand σ
  | 0, a => Pure.pure a
  | n + 1, a => do
    let a' ← body (d, a)
    iterateRand body d n a'

/-- **Loops.** If iteration `k`, run from the state that the retained tags `t` of the earlier
iterations reach, thins the candidates `L k` and continues the readout, the loop thins their
concatenation. -/
theorem ThinLaw.iterate {δ σ : Type} {w : ℕ} {rho : ℚ} (body : δ × σ → Rand σ) (d : δ)
    (L : ℕ → List (ℕ × ℚ)) (out : ℕ → List ℕ → σ × Memory.State)
    (hstep : ∀ k t, ThinLaw w (body (d, (out k t).1)) (out k t).2 rho (L k)
      fun t' => out (k + 1) (t ++ t'))
    (n k : ℕ) (t : List ℕ) :
    ThinLaw w (iterateRand body d n (out k t).1) (out k t).2 rho
      ((List.range n).flatMap fun i => L (k + i)) fun t' => out (k + n) (t ++ t') := by
  induction n generalizing k t with
  | zero =>
    exact ThinLaw.pure (by simp)
  | succ n ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    refine ThinLaw.bind (hstep k t) fun t₁ => ?_
    have := ih (k + 1) (t ++ t₁)
    simp only [List.append_assoc, Nat.add_assoc, Nat.add_comm 1 n] at this
    simpa only [Nat.add_zero, Nat.add_comm 1, Nat.add_assoc] using this

end Cslib.Complexity.SharpNFA.Client
