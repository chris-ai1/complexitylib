/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.RunCert
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Arena
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.TimeBound
import CslibFrontier.Tactic.RealizeRand
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# The whole sampler as a memory client

`countNFAClient` reads the header words `m, n, start, accept, p, t` at addresses `1, …, 6` of the
input `countNFAInput x p t`, computes the parameters `cubicParameters x p` (the batch count with
a ceiling-logarithm loop), the key logarithm `keyLog x p` (the ceiling logarithm of
`β + 2 * cap + 1`) and the key base `keyBase x p = (2 ^ keyLog x p) ^ n` (`keyRun`), allocates
the arena of `Client.Arena` and runs `outerRun` with `8 * t + 1` repetitions and
`5 * (n * keyLog x p)` radix passes (`arenaRun`). Calls pass their words through a bound tuple.

## Main definitions

* `countNFAInput`: the input encoding; `columnWords`: one transition matrix by column.
* `countNFAClient`, `keyRun`, `arenaRun`: the clients.
* `countNFAWidth`: the required word width; `cubicBound`: `n² m³ p² clog(2nm) (t + 1)`.

## Main results

* `input_columns`: the input matrices are in memory as `ColumnsHold` requires.
* `realizes_countNFAClient`: the certificate, with time budget `topTime`.
* `countNFAClient_refines`: the coupling with the repetitions of the cached core run.
* `topTime_le`: the time budget on an input is at most `2 ^ 40 * cubicBound x p t`.
-/

@[expose] public section

-- These certificates charge loop environment setup before entering the loop.
set_option realize.stageLoopEnv true

namespace Cslib.Complexity.SharpNFA

open Cslib.DataStructure

/-- The transition matrix of letter `letter`, by destination column, sources within a column:
the word `1` when the source steps to the destination and `0` otherwise. -/
def columnWords (x : Instance) (letter : Bool) : List ℕ :=
  (List.finRange x.states).flatMap fun target =>
    List.ofFn fun source : Fin x.states => if x.transition source letter target then 1 else 0

/-- **The input encoding.** The six header words `x.states, x.length, x.start, x.accept, p, t`
(state count, word length, initial and accepting state, inverse accuracy, confidence), followed
by the two transition matrices (`columnWords`), false first. The word length is a word, not
unary. -/
def countNFAInput (x : Instance) (p t : ℕ) : List ℕ :=
  [x.states, x.length, x.start.val, x.accept.val, p, t] ++
    columnWords x false ++ columnWords x true

theorem length_columnWords (x : Instance) (letter : Bool) :
    (columnWords x letter).length = x.states * x.states := by
  simp [columnWords, List.flatMap_ofFn_prod]

theorem length_countNFAInput (x : Instance) (p t : ℕ) :
    (countNFAInput x p t).length = 6 + 2 * (x.states * x.states) := by
  simp only [countNFAInput, List.length_append, length_columnWords, List.length_cons,
    List.length_nil]
  omega

/-- The matrices of the input are in the memory of the input convention, by column. -/
theorem input_columns (x : Instance) (p t : ℕ) :
    Client.ColumnsHold x (Client.inputCols x.states)
      (Memory.State.init (countNFAInput x p t)).mem := by
  intro letter i q
  have hk : x.states * q.val + i.val < x.states * x.states :=
    Nat.mul_add_lt_mul_of_lt_of_lt q.isLt i.isLt
  have hword : (columnWords x letter).getD (x.states * q.val + i.val) 0 =
      (x.transition i letter q).toNat := by
    rw [Nat.mul_comm, columnWords,
      List.getD_flatMap_ofFn (fun j i => if x.transition i letter j then 1 else 0)]
    cases x.transition i letter q <;> rfl
  change (WordRAM.Data.init (r := 0) (countNFAInput x p t)).mem _ = _
  rw [← hword, Client.inputCols, Nat.add_assoc, Nat.add_comm]
  generalize x.states * q.val + i.val = k at hk ⊢
  cases letter <;>
    simp [countNFAInput, Nat.add_comm 7, ← Nat.add_assoc, WordRAM.Data.init_mem_succ,
      List.getD_eq_getElem?_getD, List.getElem?_append, length_columnWords, hk]

theorem init_header (x : Instance) (p t : ℕ) :
    (Memory.State.init (countNFAInput x p t)).mem 1 = x.states ∧
    (Memory.State.init (countNFAInput x p t)).mem 2 = x.length ∧
    (Memory.State.init (countNFAInput x p t)).mem 3 = x.start.val ∧
    (Memory.State.init (countNFAInput x p t)).mem 4 = x.accept.val ∧
    (Memory.State.init (countNFAInput x p t)).mem 5 = p ∧
    (Memory.State.init (countNFAInput x p t)).mem 6 = t ∧
    (Memory.State.init (countNFAInput x p t)).frontier = 7 + 2 * (x.states * x.states) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change (countNFAInput x p t).length + 1 = _
  rw [length_countNFAInput]
  omega

end Cslib.Complexity.SharpNFA

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- One step of the ceiling binary logarithm of `X`: double the power while it is below `X`. -/
def clogStep : ℕ × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (X, (k, pw)) => if pw < X then pure (k + 1, 2 * pw) else pure (k, pw)

/-- One step of a power of `P`. -/
def powStep : ℕ × ℕ → Memory.Prog ℕ
  | (P, b) => pure (b * P)

/-- The function of `clogStep`. -/
def clogF (X : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := if a.2 < X then (a.1 + 1, 2 * a.2) else a

theorem iterate_pure {δ σ : Type} (f : δ → σ → σ) (d : δ) :
    ∀ (n : ℕ) (a : σ), iterate (fun x => pure (f x.1 x.2)) d n a = pure ((f d)^[n] a)
  | 0, _ => rfl
  | n + 1, a => by
    change pure (f d a) >>= _ = _
    rw [pure_bind, iterate_pure f d n, Function.iterate_succ_apply]

theorem clogStep_eq : clogStep = fun x => pure (clogF x.1 x.2) := by
  funext ⟨X, k, pw⟩
  simp only [clogStep, clogF]
  split_ifs <;> rfl

theorem powStep_eq : powStep = fun x => pure ((fun P b => b * P) x.1 x.2) := by
  funext ⟨P, b⟩
  rfl

theorem clogF_iterate (X : ℕ) :
    ∀ j, (clogF X)^[j] (0, 1) = (min j (Nat.clog 2 X), 2 ^ min j (Nat.clog 2 X))
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', clogF_iterate X j, clogF]
    by_cases hj : j < Nat.clog 2 X
    · have hp : 2 ^ j < X := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hj
      rw [min_eq_left hj.le, min_eq_left hj, ite_eq_left hp, pow_succ]
      ring_nf
    · have hc : min j (Nat.clog 2 X) = Nat.clog 2 X := min_eq_right (by omega)
      have hc' : min (j + 1) (Nat.clog 2 X) = Nat.clog 2 X := min_eq_right (by omega)
      rw [hc, hc', ite_eq_right (not_lt.mpr (Nat.le_pow_clog (by norm_num) X))]

/-- The logarithm loop with fuel `X` returns `clog 2 X` and `2 ^ clog 2 X`. -/
theorem iterate_clogStep (X : ℕ) :
    iterate clogStep X X (0, 1) = pure (Nat.clog 2 X, 2 ^ Nat.clog 2 X) := by
  rw [clogStep_eq, iterate_pure clogF, clogF_iterate,
    min_eq_right (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le)]

theorem iterate_powStep (P n : ℕ) : iterate powStep P n 1 = pure (P ^ n) := by
  rw [powStep_eq, iterate_pure (fun P b => b * P)]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]


/-- Allocate the arena and run the estimator. The words are
`m, n, start, accept, R, β, γ, cap, base, reps, passes`. -/
def arenaRun : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Rand ℕ
  | (m, n, start, accept, R, β, γ, cap, base, reps, passes) => do
    let keys ← Pure.pure (7 + 2 * (m * m))
    let live ← Pure.pure (keys + reps)
    let scratch ← Pure.pure (live + m * (n + 1))
    let initRates ← Pure.pure (scratch + 2 * m)
    let initMeta ← Pure.pure (initRates + 2 * m)
    let initCache ← Pure.pure (initMeta + 2 * (R * m))
    let cacheA ← Pure.pure (initCache + m * (3 * cap + R))
    let metaA ← Pure.pure (cacheA + m * (3 * cap))
    let ratesA ← Pure.pure (metaA + 2 * (R * m))
    let cacheB ← Pure.pure (ratesA + 2 * m)
    let metaB ← Pure.pure (cacheB + m * (3 * cap))
    let ratesB ← Pure.pure (metaB + 2 * (R * m))
    let wit ← Pure.pure (ratesB + 2 * m)
    let stage ← Pure.pure (wit + m * (2 * cap))
    let stageMeta ← Pure.pure (stage + 2 * cap + 1)
    let totals ← Pure.pure (stageMeta + 2 * R + 1)
    let finish ← Pure.pure (totals + γ)
    let recs ← Pure.pure (finish + 2 * cap + 1)
    let _ ← OracleComp.liftRight (Memory.allocDirty (recs + 3 * reps - keys))
    outerRun (⟨m, R, β, γ, cap, 7, 7 + m * m, live, initCache, initMeta, initRates, cacheA, metaA,
      ratesA, cacheB, metaB, ratesB, wit, stage, stageMeta, totals, finish⟩, n, start, accept,
      scratch, keys, base, recs, reps, passes)

/-- The arena of the words `(m, n, start, accept, R, β, γ, cap, base, reps, passes)`. -/
abbrev arenaOfWords (d : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ArenaParams :=
  ⟨d.1, d.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1,
    d.2.2.2.2.2.2.2.2.2.1⟩

/-- The arguments of `outerRun` in the arena. -/
abbrev outerArgs (d : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    CoreEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((arenaOfWords d).env, d.2.1, d.2.2.1, d.2.2.2.1, (arenaOfWords d).scratch,
    (arenaOfWords d).keys, d.2.2.2.2.2.2.2.2.1, (arenaOfWords d).recs, d.2.2.2.2.2.2.2.2.2.1,
    d.2.2.2.2.2.2.2.2.2.2)

/-- The domain of `arenaRun`: the input ends below the arena, the arena fits, and the estimator's
domain holds once it is allocated. -/
@[irreducible] def ArenaFits (w : ℕ) (d : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (s : Memory.State) : Prop :=
  0 < d.1 ∧ s.frontier = 7 + 2 * (d.1 * d.1) ∧ Fits w (arenaOfWords d).size ∧
    OuterFits w (outerArgs d) ⟨s.mem, (arenaOfWords d).size⟩

theorem arenaFits_iff {w : ℕ} {d : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    {s : Memory.State} : ArenaFits w d s ↔
      0 < d.1 ∧ s.frontier = 7 + 2 * (d.1 * d.1) ∧ Fits w (arenaOfWords d).size ∧
        OuterFits w (outerArgs d) ⟨s.mem, (arenaOfWords d).size⟩ := by
  unfold ArenaFits; rfl

/-- The time budget of `arenaRun`. -/
@[irreducible] def arenaTime (d : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  outerTime (arenaOfWords d).env d.2.1 d.2.2.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.2.2 + 1

theorem arenaTime_eq (d : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    arenaTime d =
      outerTime (arenaOfWords d).env d.2.1 d.2.2.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.2.2 + 1 := by
  unfold arenaTime; rfl

theorem realizes_arenaRun :
    RealizesRand .exact arenaRun WordEncoding.encode WordEncoding.encode ArenaFits
      (fun d _ => arenaTime d) (fun d _ => arenaTime d) := by
  realize [realizes_outerRun]
  all_goals
    try rw [arenaTime_eq]
    obtain ⟨hm, hfr, hS, hO⟩ := arenaFits_iff.mp h
    obtain ⟨m, n, start, accept, R, β, γ, cap, base, reps, passes⟩ := d
    dsimp only at *
    simp only [ArenaParams.size, ArenaParams.recs, ArenaParams.finish, ArenaParams.totals,
      ArenaParams.stageMeta, ArenaParams.stage, ArenaParams.wit, ArenaParams.ratesB,
      ArenaParams.metaB, ArenaParams.cacheB, ArenaParams.ratesA, ArenaParams.metaA,
      ArenaParams.cacheA, ArenaParams.initCache, ArenaParams.initMeta, ArenaParams.initRates,
      ArenaParams.scratch, ArenaParams.live, ArenaParams.keys] at hS
    have h1 : n + 1 ≤ m * (n + 1) := Nat.le_mul_of_pos_left _ hm
    have h2 : 3 * cap + R ≤ m * (3 * cap + R) := Nat.le_mul_of_pos_left _ hm
    have h3 : m ≤ m * m := Nat.le_mul_of_pos_left _ hm
  all_goals
    first
      | exact hS.of_le (by omega)
      | omega
      | (rw [hfr, Nat.add_sub_cancel' (by omega)]; exact hO)
      | exact Nat.le_succ_of_le le_rfl
      | (rw [memoryCost_allocDirty, Nat.add_comm]; exact le_rfl)

/-! ## The words of an instance -/

theorem ArenaParams.size_eq (a : ArenaParams) : a.size = 7 + 2 * (a.m * a.m) + a.reps +
    a.m * (a.n + 1) + 2 * a.m + 2 * a.m + 2 * (a.R * a.m) + a.m * (3 * a.cap + a.R) +
    a.m * (3 * a.cap) + 2 * (a.R * a.m) + 2 * a.m + a.m * (3 * a.cap) + 2 * (a.R * a.m) +
    2 * a.m + a.m * (2 * a.cap) + 2 * a.cap + 1 + 2 * a.R + 1 + a.γ + 2 * a.cap + 1 +
    3 * a.reps := rfl

theorem ArenaParams.recs_eq (a : ArenaParams) : a.recs + 3 * a.reps = a.size := rfl

theorem ArenaParams.keys_le_recs (a : ArenaParams) : a.keys + a.reps ≤ a.recs := by
  simp only [ArenaParams.recs, ArenaParams.finish, ArenaParams.totals, ArenaParams.stageMeta,
    ArenaParams.stage, ArenaParams.wit, ArenaParams.ratesB, ArenaParams.metaB,
    ArenaParams.cacheB, ArenaParams.ratesA, ArenaParams.metaA, ArenaParams.cacheA,
    ArenaParams.initCache, ArenaParams.initMeta, ArenaParams.initRates, ArenaParams.scratch,
    ArenaParams.live]
  omega

theorem cubicParameters_eq (x : Instance) (p : ℕ) :
    (cubicParameters x p).batchSize = 128 * (x.length + 1) * ((p + 1) * (p + 1)) ∧
    (cubicParameters x p).batches = 8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1 ∧
    (cubicParameters x p).sampleCap = 32 * (cubicParameters x p).batchSize *
      (cubicParameters x p).batches * (1 + x.length * x.states) := by
  simp [cubicParameters, sq]

/-- The binary logarithm of the key digits: `2 ^ keyLog x p > β + 2 * cap`. -/
def keyLog (x : Instance) (p : ℕ) : ℕ :=
  Nat.clog 2 ((cubicParameters x p).batchSize + 2 * (cubicParameters x p).sampleCap + 1)

/-- The base of the packed keys, `(2 ^ keyLog x p) ^ x.length`. -/
def keyBase (x : Instance) (p : ℕ) : ℕ := (2 ^ keyLog x p) ^ x.length

/-- The words `arenaRun` is called with on the input of `x`, `p`, `t`. -/
def clientWords (x : Instance) (p t : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (x.states, x.length, x.start.val, x.accept.val,
    (cubicParameters x p).batches * (cubicParameters x p).batchSize,
    (cubicParameters x p).batchSize, (cubicParameters x p).batches,
    (cubicParameters x p).sampleCap, keyBase x p, 8 * t + 1, 5 * (x.length * keyLog x p))

/-- The largest small word: the arena with the space of the radix passes. -/
def outerBound (x : Instance) (p t : ℕ) : ℕ :=
  (arenaOfWords (clientWords x p t)).size + 3 +
    5 * (x.length * keyLog x p) * (3 + 3 * (8 * t + 1))

/-- **The required word width**: the packed keys below `keyBase x p ^ 5`, and every address and
count below `outerBound x p t`. -/
def countNFAWidth (x : Instance) (p t : ℕ) : ℕ :=
  max (5 * (x.length * keyLog x p) + 1) (Nat.clog 2 (outerBound x p t + 1))

theorem fits_of_le_outerBound {x : Instance} {p t w v : ℕ} (hw : countNFAWidth x p t ≤ w)
    (hv : v ≤ outerBound x p t) : Fits w v := by
  have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (outerBound x p t + 1)
  have h2 : 2 ^ Nat.clog 2 (outerBound x p t + 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by norm_num) ((le_max_right _ _).trans hw)
  exact Nat.lt_of_lt_of_le (by omega) h2

theorem keyBase_pow_five (x : Instance) (p : ℕ) :
    keyBase x p ^ 5 = 2 ^ (5 * (x.length * keyLog x p)) := by
  rw [keyBase, ← pow_mul, ← pow_mul]
  ring_nf

theorem fits_keyBase {x : Instance} {p t w : ℕ} (hw : countNFAWidth x p t ≤ w) :
    Fits w (keyBase x p ^ 5) := by
  rw [keyBase_pow_five]
  exact Nat.pow_lt_pow_right (by norm_num) (by have := le_max_left _ _ |>.trans hw; omega)

theorem rate_lt_keyBase (x : Instance) (p : ℕ) (hn : 0 < x.length) :
    ((cubicParameters x p).batchSize + 2 * (cubicParameters x p).sampleCap) ^ x.length <
      keyBase x p :=
  Nat.pow_lt_pow_left (Nat.le_pow_clog (by norm_num) _) (by omega)

theorem one_le_keyBase (x : Instance) (p : ℕ) : 1 ≤ keyBase x p :=
  Nat.one_le_pow _ _ (Nat.one_le_two_pow)

/-- The layout and word facts of the arena of an instance. -/
theorem outerHyp_init (x : Instance) (p t w : ℕ) (hn : 0 < x.length)
    (hw : countNFAWidth x p t ≤ w) :
    CoreLayout x (cubicParameters x p) w (arenaOfWords (clientWords x p t)).env
      (inputCols x.states) (arenaOfWords (clientWords x p t)).scratch
      (arenaOfWords (clientWords x p t)).size ∧
    Fits w (arenaOfWords (clientWords x p t)).size ∧
    Fits w ((arenaOfWords (clientWords x p t)).size + 3 +
      5 * (x.length * keyLog x p) * (3 + 3 * (8 * t + 1))) := by
  have hm : 0 < x.states := x.start.pos
  have hβ : 0 < (cubicParameters x p).batchSize := by simp only [cubicParameters]; positivity
  have hS := ArenaParams.size_eq (arenaOfWords (clientWords x p t))
  have hB : outerBound x p t = (arenaOfWords (clientWords x p t)).size + 3 +
      5 * (x.length * keyLog x p) * (3 + 3 * (8 * t + 1)) := rfl
  have F : ∀ v, v ≤ (arenaOfWords (clientWords x p t)).size → Fits w v := fun v hv =>
    fits_of_le_outerBound hw (by omega)
  have hfit := fits_of_le_outerBound hw hB.ge
  rw [hS] at F
  simp only [arenaOfWords, clientWords] at hS F
  have h1 : x.length + 1 ≤ x.states * (x.length + 1) := Nat.le_mul_of_pos_left _ hm
  have h2 : 3 * (cubicParameters x p).sampleCap ≤
      x.states * (3 * (cubicParameters x p).sampleCap) := Nat.le_mul_of_pos_left _ hm
  have hK := rate_lt_keyBase x p hn
  have hK1 := one_le_keyBase x p
  have hkb := fits_keyBase (t := t) hw
  refine ⟨?_, F _ hS.le, hfit⟩
  refine arena_coreLayout x (cubicParameters x p) w (8 * t + 1) _ hβ le_rfl (F _ hS.le)
    (F _ (by omega)) (hkb.of_le ?_) (F _ (by omega)) (F _ (by omega))
  have := Nat.pow_le_pow_left hK.le 2
  rw [← pow_mul, Nat.mul_comm x.length 2] at this
  exact this.trans (Nat.pow_le_pow_right hK1 (show 2 ≤ 5 by norm_num))

/-- **The domain of the arena** on the input of an instance. -/
theorem arenaFits_init (x : Instance) (p t w : ℕ) (hn : 0 < x.length)
    (hw : countNFAWidth x p t ≤ w) :
    ArenaFits w (clientWords x p t) (Memory.State.init (countNFAInput x p t)) := by
  rw [arenaFits_iff]
  obtain ⟨hlay, hS, hfit⟩ := outerHyp_init x p t w hn hw
  have hm : 0 < x.states := x.start.pos
  have hkr := ArenaParams.keys_le_recs (arenaOfWords (clientWords x p t))
  refine ⟨hm, (init_header x p t).2.2.2.2.2.2, hS, x, cubicParameters x p,
    inputCols x.states, rfl, rfl, rfl, hlay, input_columns x p t, ?_, ?_, le_refl _,
    rate_lt_keyBase x p hn, fits_keyBase hw, hkr, le_refl _, (keyBase_pow_five x p).le,
    Nat.succ_pos _, hfit⟩
  · change 7 + x.states * x.states ≤ 7 + 2 * (x.states * x.states)
    omega
  · change 7 + x.states * x.states + x.states * x.states ≤ 7 + 2 * (x.states * x.states)
    omega

/-! ## The whole sampler -/

/-- The key logarithm and base from the parameters, then the arena and the estimator. The words
are `(m, n, start, accept, R, β, γ, cap, t)`. -/
def keyRun : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Rand ℕ
  | (m, n, start, accept, R, β, γ, cap, t) => do
    let lw ← OracleComp.liftRight (iterate clogStep (β + 2 * cap + 1) (β + 2 * cap + 1) (0, 1))
    let base ← OracleComp.liftRight (iterate powStep lw.2 n 1)
    let a ← Pure.pure (m, n, start, accept, R, β, γ, cap, base, 8 * t + 1, 5 * (n * lw.1))
    arenaRun a

/-- The words of `keyRun` on an instance. -/
def keyWords (x : Instance) (p t : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (x.states, x.length, x.start.val, x.accept.val,
    (cubicParameters x p).batches * (cubicParameters x p).batchSize,
    (cubicParameters x p).batchSize, (cubicParameters x p).batches,
    (cubicParameters x p).sampleCap, t)

/-- The domain of `keyRun`: the words of an instance on its input. -/
def KeyFits (w : ℕ) (d : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (s : Memory.State) : Prop :=
  ∃ (x : Instance) (p t : ℕ), d = keyWords x p t ∧
    s = Memory.State.init (countNFAInput x p t) ∧ 0 < x.length ∧ countNFAWidth x p t ≤ w

theorem two_rate_le_outerBound (x : Instance) (p t : ℕ) :
    2 * ((cubicParameters x p).batchSize + 2 * (cubicParameters x p).sampleCap + 1) +
      (8 * t + 1) + 5 * (x.length * keyLog x p) + 1 ≤ outerBound x p t := by
  have hS := ArenaParams.size_eq (arenaOfWords (clientWords x p t))
  have hm : 0 < x.states := x.start.pos
  have hγ : 0 < (cubicParameters x p).batches := by simp only [cubicParameters]; omega
  have hR : (cubicParameters x p).batchSize ≤
      (cubicParameters x p).batches * (cubicParameters x p).batchSize :=
    Nat.le_mul_of_pos_left _ hγ
  have hP : 5 * (x.length * keyLog x p) ≤ 5 * (x.length * keyLog x p) * (3 + 3 * (8 * t + 1)) :=
    Nat.le_mul_of_pos_right _ (by omega)
  unfold outerBound
  simp only [arenaOfWords, clientWords] at hS ⊢
  omega

theorem replicas_le_outerBound (x : Instance) (p t : ℕ) :
    (cubicParameters x p).batches * (cubicParameters x p).batchSize ≤ outerBound x p t := by
  have hS := ArenaParams.size_eq (arenaOfWords (clientWords x p t))
  unfold outerBound
  simp only [arenaOfWords, clientWords] at hS ⊢
  omega

theorem columnWords_le_one (x : Instance) (b : Bool) : ∀ v ∈ columnWords x b, v ≤ 1 := by
  intro v hv
  simp only [columnWords, List.mem_flatMap, List.mem_ofFn] at hv
  obtain ⟨_, -, i, rfl⟩ := hv
  split_ifs <;> omega

/-- The input of an instance fits at the required width. -/
theorem inputFits_init {x : Instance} {p t w : ℕ} (hw : countNFAWidth x p t ≤ w) :
    InputFits w (countNFAInput x p t) ∧ Fits w ((countNFAInput x p t).length + 1) := by
  have hS := ArenaParams.size_eq (arenaOfWords (clientWords x p t))
  have hm : 0 < x.states := x.start.pos
  have hb := two_rate_le_outerBound x p t
  obtain ⟨hB, -, -⟩ := cubicParameters_eq x p
  have h1 : x.length + 1 ≤ x.states * (x.length + 1) := Nat.le_mul_of_pos_left _ hm
  have h3 : x.states ≤ x.states * x.states := Nat.le_mul_of_pos_left _ hm
  have hp1 : p + 1 ≤ (p + 1) * (p + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hp2 : (p + 1) * (p + 1) ≤ 128 * (x.length + 1) * ((p + 1) * (p + 1)) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hO : (arenaOfWords (clientWords x p t)).size ≤ outerBound x p t := by
    unfold outerBound; omega
  simp only [arenaOfWords, clientWords] at hS hO
  have hs := x.start.isLt
  have ha := x.accept.isLt
  have F := fun v (hv : v ≤ outerBound x p t) => fits_of_le_outerBound hw hv
  refine ⟨⟨F _ ?_, fun v hv => F _ ?_⟩, F _ ?_⟩
  · rw [length_countNFAInput]; omega
  · simp only [countNFAInput, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((rfl | rfl | rfl | rfl | rfl | rfl) | hv) | hv
    all_goals first
      | omega
      | have := columnWords_le_one x _ v hv; omega
  · rw [length_countNFAInput]; omega

/-- The logarithm loop stays below twice its argument. -/
theorem iterationSafe_clog {w X : ℕ} {δ : Type} {d : δ} {body : δ × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)}
    {safe : ℕ → δ × (ℕ × ℕ) → Memory.State → Prop}
    (hbody : ∀ a, body (d, a) = clogStep (X, a)) (s : Memory.State) (hX : Fits w (2 * X + 1))
    (hs : ∀ a t, (if a.2 < X then Fits w (a.1 + 1) ∧ Fits w (2 * a.2) else True) →
      safe w (d, a) t) :
    iterationSafe body safe w d X (0, 1) s := by
  refine iterationSafe_of_invariant (fun j a t => a = (clogF X)^[j] (0, 1) ∧ t = s) ⟨rfl, rfl⟩
    fun j hj a t ⟨ha, ht⟩ => ?_
  rw [hbody, clogStep_eq]
  refine ⟨hs _ _ ?_, ?_, ?_⟩
  · rw [ha, clogF_iterate]
    split_ifs with h
    exact ⟨hX.of_le (by omega), hX.of_le (by omega)⟩
  · simp only [client_simps]
    rw [ha, Function.iterate_succ_apply']
  · simp only [client_simps]
    exact ht

/-- The power loop stays below its final value. -/
theorem iterationSafe_pow {w P n : ℕ} {δ : Type} {d : δ} {body : δ × ℕ → Memory.Prog ℕ}
    {safe : ℕ → δ × ℕ → Memory.State → Prop}
    (hbody : ∀ a, body (d, a) = powStep (P, a)) (s : Memory.State) (hP : Fits w (P ^ n))
    (hs : ∀ a t, Fits w (a * P) → safe w (d, a) t) :
    iterationSafe body safe w d n 1 s := by
  refine iterationSafe_of_invariant (fun j a t => a = P ^ j ∧ t = s) ⟨(pow_zero P).symm, rfl⟩
    fun j hj a t ⟨ha, ht⟩ => ?_
  rw [hbody, powStep_eq]
  refine ⟨hs _ _ ?_, ?_, ?_⟩
  · rw [ha, ← pow_succ]
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · subst h0; rw [zero_pow (by omega)]; exact hP.of_le (Nat.zero_le _)
    · exact hP.of_le (Nat.pow_le_pow_right h0 hj)
  · simp only [client_simps]
    rw [ha, pow_succ]
  · simp only [client_simps]
    exact ht

/-- The words of `arenaRun` from the words of `keyRun`. -/
abbrev arenaWords (d : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1,
    d.2.2.2.2.2.2.2.1,
    (2 ^ Nat.clog 2 (d.2.2.2.2.2.1 + 2 * d.2.2.2.2.2.2.2.1 + 1)) ^ d.2.1,
    8 * d.2.2.2.2.2.2.2.2 + 1,
    5 * (d.2.1 * Nat.clog 2 (d.2.2.2.2.2.1 + 2 * d.2.2.2.2.2.2.2.1 + 1)))

/-- The time budget of `keyRun`: the two loops and the arena. -/
def keyTime (d : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  d.2.2.2.2.2.1 + 2 * d.2.2.2.2.2.2.2.1 + 1 + d.2.1 + arenaTime (arenaWords d)

theorem realizes_keyRun :
    RealizesRand .exact keyRun WordEncoding.encode WordEncoding.encode KeyFits
      (fun d _ => keyTime d) (fun d _ => keyTime d) := by
  realize [realizes_arenaRun]
  all_goals
    obtain ⟨x, p, t, rfl, rfl, hn, hw⟩ := h
    simp only [keyWords, iterate_clogStep, iterate_powStep, client_simps] at *
  all_goals
    have hb := two_rate_le_outerBound x p t
    have F := fun v (hv : v ≤ outerBound x p t) => fits_of_le_outerBound hw hv
    simp only [keyLog] at hb
  all_goals
    first
      | exact F _ (by omega)
      | exact arenaFits_init x p t w hn hw
      | (refine iterationSafe_clog (X := (cubicParameters x p).batchSize +
            2 * (cubicParameters x p).sampleCap + 1) (fun _ => ?_) _ (F _ (by omega))
            fun _ _ h => h
         rfl)
      | (refine iterationSafe_pow (n := x.length) (P := 2 ^ keyLog x p) (fun _ => ?_) _
            ((fits_keyBase hw).of_le (Nat.le_self_pow (by norm_num) _)) fun _ _ h => h
         rfl)
      | (simp only [iterationWork_zero, keyTime, arenaWords]; omega)

/-- **The sampler.** Read the header `m, n, start, accept, p, t`, compute
`cubicParameters x p` (the batch count with the logarithm loop), and run `keyRun`. -/
def countNFAClient : Unit → Rand ℕ
  | () => do
    let m ← OracleComp.liftRight (Memory.read 1)
    let n ← OracleComp.liftRight (Memory.read 2)
    let start ← OracleComp.liftRight (Memory.read 3)
    let accept ← OracleComp.liftRight (Memory.read 4)
    let p ← OracleComp.liftRight (Memory.read 5)
    let t ← OracleComp.liftRight (Memory.read 6)
    let lg ← OracleComp.liftRight (iterate clogStep (16 * (1 + n * m)) (16 * (1 + n * m)) (0, 1))
    let β ← Pure.pure (128 * (n + 1) * ((p + 1) * (p + 1)))
    let γ ← Pure.pure (8 * lg.1 + 1)
    let a ← Pure.pure (m, n, start, accept, γ * β, β, γ, 32 * β * γ * (1 + n * m), t)
    keyRun a

/-- The domain of the sampler: the input of an instance of positive length, at a width of at
least `countNFAWidth`. -/
def TopFits (w : ℕ) (_ : Unit) (s : Memory.State) : Prop :=
  ∃ (x : Instance) (p t : ℕ), s = Memory.State.init (countNFAInput x p t) ∧ 0 < x.length ∧
    countNFAWidth x p t ≤ w

/-- The words `countNFAClient` passes to `keyRun` from the memory `s`. -/
def topWords (s : Memory.State) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (s.mem 1, s.mem 2, s.mem 3, s.mem 4,
    (8 * Nat.clog 2 (16 * (1 + s.mem 2 * s.mem 1)) + 1) *
      (128 * (s.mem 2 + 1) * ((s.mem 5 + 1) * (s.mem 5 + 1))),
    128 * (s.mem 2 + 1) * ((s.mem 5 + 1) * (s.mem 5 + 1)),
    8 * Nat.clog 2 (16 * (1 + s.mem 2 * s.mem 1)) + 1,
    32 * (128 * (s.mem 2 + 1) * ((s.mem 5 + 1) * (s.mem 5 + 1))) *
      (8 * Nat.clog 2 (16 * (1 + s.mem 2 * s.mem 1)) + 1) * (1 + s.mem 2 * s.mem 1), s.mem 6)

/-- The time budget of the sampler from the memory `s`. -/
def topTime (s : Memory.State) : ℕ :=
  16 * (1 + s.mem 2 * s.mem 1) + 6 + keyTime (topWords s)

theorem realizes_countNFAClient :
    RealizesRand .exact countNFAClient WordEncoding.encode WordEncoding.encode TopFits
      (fun _ s => topTime s) (fun _ s => topTime s) := by
  realize [realizes_keyRun]
  all_goals
    obtain ⟨x, p, t, rfl, hn, hw⟩ := h
    obtain ⟨e1, e2, e3, e4, e5, e6, -⟩ := init_header x p t
    try simp only [iterate_clogStep, client_simps, e1, e2, e3, e4, e5, e6]
    obtain ⟨hB, hG, hC⟩ := cubicParameters_eq x p
    have hb := two_rate_le_outerBound x p t
    rw [hC, hB, hG] at hb
    have F := fun v (hv : v ≤ outerBound x p t) => fits_of_le_outerBound hw hv
    have hm : 0 < x.states := x.start.pos
    have f1 : p + 1 ≤ (p + 1) * (p + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have f2 : 128 * (x.length + 1) ≤ 128 * (x.length + 1) * ((p + 1) * (p + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have f3 : (p + 1) * (p + 1) ≤ 128 * (x.length + 1) * ((p + 1) * (p + 1)) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have f4 : 128 * (x.length + 1) * ((p + 1) * (p + 1)) ≤
        (8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1) *
          (128 * (x.length + 1) * ((p + 1) * (p + 1))) := Nat.le_mul_of_pos_left _ (by omega)
    have f5 : 8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1 ≤
        (8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1) *
          (128 * (x.length + 1) * ((p + 1) * (p + 1))) := Nat.le_mul_of_pos_right _ (by positivity)
    have f7 : 32 * (128 * (x.length + 1) * ((p + 1) * (p + 1))) *
        (8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1) ≤
        32 * (128 * (x.length + 1) * ((p + 1) * (p + 1))) *
          (8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1) * (1 + x.length * x.states) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have f8 : 1 + x.length * x.states ≤
        32 * (128 * (x.length + 1) * ((p + 1) * (p + 1))) *
          (8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1) * (1 + x.length * x.states) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have f9 : 32 * (1 + x.length * x.states) ≤
        32 * (128 * (x.length + 1) * ((p + 1) * (p + 1))) *
          (8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1) * (1 + x.length * x.states) := by
      have : 32 ≤ 32 * (128 * (x.length + 1) * ((p + 1) * (p + 1))) *
          (8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1) :=
        Nat.le_mul_of_pos_right _ (by omega) |>.trans' (Nat.le_mul_of_pos_right _ (by positivity))
      exact Nat.mul_le_mul_right _ this
    have f10 : x.states ≤ x.states * x.states := Nat.le_mul_of_pos_left _ hm
    have f12 : 32 * (128 * (x.length + 1) * ((p + 1) * (p + 1))) ≤
        32 * (128 * (x.length + 1) * ((p + 1) * (p + 1))) *
          (8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hRb := replicas_le_outerBound x p t
    rw [hB, hG] at hRb
    have hX : 2 * (16 * (1 + x.length * x.states)) + 1 ≤ outerBound x p t := by omega
    have hX1 : 1 + x.length * x.states ≤ outerBound x p t := by omega
  all_goals
    try first
      | (refine iterationSafe_clog (X := 16 * (1 + x.length * x.states)) (fun _ => ?_) _
            (F _ hX) fun _ _ h => h
         rfl)
      | exact ⟨x, p, t, by simp only [keyWords, hB, hG, hC], rfl, hn, hw⟩
      | (simp only [topTime, topWords, iterationWork_zero, e1, e2, e3, e4, e5, e6]; omega)
  all_goals
    generalize 8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1 = G at *
    generalize 128 * (x.length + 1) * ((p + 1) * (p + 1)) = B at *
  all_goals with_reducible refine F _ ?_; omega


/-- **The sampler as a coupling.** On the input of an instance of positive length, at a width
of at least `countNFAWidth`, `countNFAClient` is coupled with `8 * t + 1` cached core runs; its
output decodes (in base `keyBase x p`) to their upper median. -/
theorem countNFAClient_refines (x : Instance) (p t w : ℕ) (hn : 0 < x.length)
    (hw : countNFAWidth x p t ≤ w) :
    Refines w (countNFAClient ()) (Memory.State.init (countNFAInput x p t))
      (((List.range (8 * t + 1)).mapM fun _ => runCachedCoreRate x (cubicParameters x p)) >>=
        Pure.pure) fun v o => decodeEstimate (keyBase x p) o.1 = medianValue v := by
  obtain ⟨e1, e2, e3, e4, e5, e6, hfr⟩ := init_header x p t
  have hm : 0 < x.states := x.start.pos
  have hR : ∀ a ≤ 6, a < (Memory.State.init (countNFAInput x p t)).frontier := fun a ha => by
    rw [hfr]; omega
  dsimp only [countNFAClient]
  refine Refines.lift_bind ⟨hR _ (by norm_num), trivial⟩ ?_
  rw [clientResult_read, clientState_read, e1]
  refine Refines.lift_bind ⟨hR _ (by norm_num), trivial⟩ ?_
  rw [clientResult_read, clientState_read, e2]
  refine Refines.lift_bind ⟨hR _ (by norm_num), trivial⟩ ?_
  rw [clientResult_read, clientState_read, e3]
  refine Refines.lift_bind ⟨hR _ (by norm_num), trivial⟩ ?_
  rw [clientResult_read, clientState_read, e4]
  refine Refines.lift_bind ⟨hR _ (by norm_num), trivial⟩ ?_
  rw [clientResult_read, clientState_read, e5]
  refine Refines.lift_bind ⟨hR _ (by norm_num), trivial⟩ ?_
  rw [clientResult_read, clientState_read, e6, iterate_clogStep]
  refine Refines.lift_bind trivial ?_
  simp only [client_simps, pure_bind]
  dsimp only [keyRun]
  rw [iterate_clogStep]
  refine Refines.lift_bind trivial ?_
  simp only [client_simps]
  rw [iterate_powStep]
  refine Refines.lift_bind trivial ?_
  simp only [client_simps, pure_bind]
  obtain ⟨hB, hG, hC⟩ := cubicParameters_eq x p
  rw [← hB, ← hG, ← hC]
  change Refines w (arenaRun (clientWords x p t)) _ _ _
  obtain ⟨hlay, hS, hfit⟩ := outerHyp_init x p t w hn hw
  have hwf : Memory.WellFormed w
      ⟨(Memory.State.init (countNFAInput x p t)).mem, (arenaOfWords (clientWords x p t)).size⟩ :=
    ⟨hS, (Memory.wellFormed_init (inputFits_init hw).1 (inputFits_init hw).2).mem_fits⟩
  have hfront : (Memory.State.init (countNFAInput x p t)).frontier +
      ((arenaOfWords (clientWords x p t)).recs + 3 * (arenaOfWords (clientWords x p t)).reps -
        (arenaOfWords (clientWords x p t)).keys) = (arenaOfWords (clientWords x p t)).size := by
    have h1 := (arenaOfWords (clientWords x p t)).keys_le_recs
    have h2 := (arenaOfWords (clientWords x p t)).recs_eq
    rw [hfr]
    change 7 + 2 * (x.states * x.states) + (_ - (7 + 2 * (x.states * x.states))) = _
    change 7 + 2 * (x.states * x.states) + _ ≤ _ at h1
    omega
  dsimp only [arenaRun]
  simp only [pure_bind]
  refine Refines.lift_bind ⟨(show Fits w _ from hS.of_le (le_of_eq hfront)), trivial⟩ ?_
  rw [clientState_allocDirty]
  have hO := outerRun_refines x (cubicParameters x p) w
    ⟨(Memory.State.init (countNFAInput x p t)).mem, (arenaOfWords (clientWords x p t)).size⟩
    _ _ _ _ (keyBase x p) _ (8 * t + 1) (5 * (x.length * keyLog x p)) hlay (input_columns x p t)
    hwf (by change 7 + x.states * x.states ≤ 7 + 2 * (x.states * x.states); omega)
    (by change 7 + x.states * x.states + x.states * x.states ≤ 7 + 2 * (x.states * x.states)
        omega) le_rfl (rate_lt_keyBase x p hn) (fits_keyBase hw)
    (arenaOfWords (clientWords x p t)).keys_le_recs (arenaOfWords (clientWords x p t)).recs_eq.le
    (keyBase_pow_five x p).le (Nat.succ_pos _) (hfit.of_le (by
      have : 5 * (x.length * keyLog x p) * (2 + 3 * (8 * t + 1)) ≤
          5 * (x.length * keyLog x p) * (3 + 3 * (8 * t + 1)) := Nat.mul_le_mul_left _ (by omega)
      dsimp only
      omega))
  convert hO using 2
  all_goals first | exact hfront | rfl

/-! ## The running time -/

/-- **The running-time bound**: `n ^ 2 * m ^ 3 * p ^ 2 * clog (2 n m) * (t + 1)`. -/
def cubicBound (x : Instance) (p t : ℕ) : ℕ :=
  x.length ^ 2 * x.states ^ 3 * p ^ 2 * Nat.clog 2 (2 * x.length * x.states) * (t + 1)

theorem clog_two_le_self (a : ℕ) : Nat.clog 2 a ≤ a :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

theorem batches_le (x : Instance) (hn : 0 < x.length) :
    8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1 ≤
      41 * Nat.clog 2 (2 * x.length * x.states) := by
  have hm : 0 < x.states := x.start.pos
  have hnm : 1 ≤ x.length * x.states := Nat.mul_le_mul hn hm
  have e : 2 * x.length * x.states = 2 * (x.length * x.states) := Nat.mul_assoc _ _ _
  have h1 : 1 ≤ Nat.clog 2 (2 * x.length * x.states) :=
    Nat.clog_pos (by norm_num) (by rw [e]; omega)
  have h2 : Nat.clog 2 (16 * (1 + x.length * x.states)) ≤
      Nat.clog 2 (2 * x.length * x.states) + 4 := by
    apply Nat.clog_le_of_le_pow
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * x.length * x.states)
    rw [pow_add]
    omega
  omega

theorem keyLog_aux {n m p L2 G : ℕ} (hn : 0 < n) (hm : 0 < m) (hp : 0 < p) (hL2 : 0 < L2)
    (hG : G ≤ 41 * L2) :
    128 * (n + 1) * ((p + 1) * (p + 1)) +
      2 * (32 * (128 * (n + 1) * ((p + 1) * (p + 1))) * G * (1 + n * m)) + 1 ≤
      2 ^ (64 * (n + m + p + L2)) := by
  have b1 := beta_le hn hp
  have b2 := cap_le (m := m) hn hm hp hG
  have P : n * (p * p) * L2 * (n * m) ≤ 2 ^ (2 * n + m + 2 * p + L2) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.lt_two_pow_self (n := n)).le
      (Nat.mul_le_mul (Nat.lt_two_pow_self (n := p)).le (Nat.lt_two_pow_self (n := p)).le))
      (Nat.lt_two_pow_self (n := L2)).le)
      (Nat.mul_le_mul (Nat.lt_two_pow_self (n := n)).le (Nat.lt_two_pow_self (n := m)).le)
    have e : 2 ^ (2 * n + m + 2 * p + L2) =
        2 ^ n * (2 ^ p * 2 ^ p) * 2 ^ L2 * (2 ^ n * 2 ^ m) := by ring
    rw [e]
    exact h
  have Q : n * (p * p) ≤ n * (p * p) * L2 * (n * m) := by
    have : 1 ≤ L2 * (n * m) := Nat.mul_pos hL2 (Nat.mul_pos hn hm)
    calc n * (p * p) = n * (p * p) * 1 := (Nat.mul_one _).symm
      _ ≤ n * (p * p) * (L2 * (n * m)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have hE : 1 ≤ 2 ^ (2 * n + m + 2 * p + L2) := Nat.one_le_two_pow
  calc _ ≤ 2 ^ 23 * 2 ^ (2 * n + m + 2 * p + L2) := by omega
    _ = 2 ^ (23 + (2 * n + m + 2 * p + L2)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (64 * (n + m + p + L2)) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem keyLog_le (x : Instance) (p : ℕ) (hn : 0 < x.length) (hp : 0 < p) :
    keyLog x p ≤ 64 * (x.length + x.states + p + Nat.clog 2 (2 * x.length * x.states)) := by
  unfold keyLog
  obtain ⟨hB, hG, hC⟩ := cubicParameters_eq x p
  have hm : 0 < x.states := x.start.pos
  rw [hC, hB, hG]
  exact Nat.clog_le_of_le_pow (keyLog_aux hn hm hp (Nat.clog_pos (by norm_num)
    (show 1 < 2 * x.length * x.states by
      rw [Nat.mul_assoc]; have := Nat.mul_le_mul hn hm; omega)) (batches_le x hn))

theorem topTime_le (x : Instance) (p t : ℕ) (hn : 0 < x.length) (hp : 0 < p) :
    topTime (Memory.State.init (countNFAInput x p t)) ≤ 2 ^ 40 * cubicBound x p t := by
  obtain ⟨e1, e2, e3, e4, e5, e6, -⟩ := init_header x p t
  have hm : 0 < x.states := x.start.pos
  have hnm : 1 ≤ x.length * x.states := Nat.mul_le_mul hn hm
  have e2nm : 2 * x.length * x.states = 2 * (x.length * x.states) := Nat.mul_assoc _ _ _
  have hL2 : 1 ≤ Nat.clog 2 (2 * x.length * x.states) :=
    Nat.clog_pos (by norm_num) (by rw [e2nm]; omega)
  have hL2le : Nat.clog 2 (2 * x.length * x.states) ≤ 2 * (x.length * x.states) := by
    exact (clog_two_le_self (2 * x.length * x.states)).trans e2nm.le
  have hG := batches_le x hn
  have hCT := coreTime_arith (p := p) hn hm hp hL2 hL2le hG
  have hCT' : ∀ c : CoreEnv, c.states = x.states →
      c.replicas = (8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1) *
        (128 * (x.length + 1) * ((p + 1) * (p + 1))) →
      c.gamma = 8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1 →
      c.cap = 32 * (128 * (x.length + 1) * ((p + 1) * (p + 1))) *
        (8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1) * (1 + x.length * x.states) →
      coreTime c x.length + 3 ≤ 2 ^ 34 * (x.length ^ 2 * x.states ^ 3 * p ^ 2 *
        Nat.clog 2 (2 * x.length * x.states)) := fun c h1 h2 h3 h4 => by
    unfold coreTime coreLoopStep
    rw [h1, h2, h3, h4]
    exact hCT
  have hX : 16 * (1 + x.length * x.states) + 6 +
      (128 * (x.length + 1) * ((p + 1) * (p + 1)) + 2 *
        (32 * (128 * (x.length + 1) * ((p + 1) * (p + 1))) *
          (8 * Nat.clog 2 (16 * (1 + x.length * x.states)) + 1) * (1 + x.length * x.states)) +
        1) + x.length + 1 ≤ 2 ^ 34 * (x.length ^ 2 * x.states ^ 3 * p ^ 2 *
          Nat.clog 2 (2 * x.length * x.states)) := by
    have b1 := beta_le hn hp
    have b2 := cap_le (m := x.states) hn hm hp hG
    set M := x.length ^ 2 * x.states ^ 3 * p ^ 2 * Nat.clog 2 (2 * x.length * x.states) with hM
    have hMpos : 0 < M := by positivity
    have d : ∀ u, u ∣ M → u ≤ M := fun u h => Nat.le_of_dvd hMpos h
    have v1 : x.length * (p * p) * Nat.clog 2 (2 * x.length * x.states) *
        (x.length * x.states) ≤ M := d _ ⟨x.states * x.states, by rw [hM]; ring⟩
    have v2 : x.length * (p * p) ≤ M :=
      d _ ⟨x.length * x.states ^ 3 * Nat.clog 2 (2 * x.length * x.states), by rw [hM]; ring⟩
    have v3 : x.length * x.states ≤ M :=
      d _ ⟨x.length * x.states ^ 2 * p ^ 2 * Nat.clog 2 (2 * x.length * x.states),
        by rw [hM]; ring⟩
    have v4 : x.length ≤ M :=
      d _ ⟨x.length * x.states ^ 3 * p ^ 2 * Nat.clog 2 (2 * x.length * x.states),
        by rw [hM]; ring⟩
    omega
  have hL := keyLog_le x p hn hp
  unfold keyLog at hL
  obtain ⟨hB, hGe, hC⟩ := cubicParameters_eq x p
  rw [hC, hB, hGe] at hL
  have hc := hCT' (arenaOfWords (arenaWords (topWords
    (Memory.State.init (countNFAInput x p t))))).env
    (by simp only [topWords, arenaOfWords, ArenaParams.env, e1])
    (by simp only [topWords, arenaOfWords, ArenaParams.env, e1, e2, e5])
    (by simp only [topWords, arenaOfWords, ArenaParams.env, e1, e2])
    (by simp only [topWords, arenaOfWords, ArenaParams.env, e1, e2, e5])
  simp only [topTime, topWords, keyTime, arenaWords, arenaTime_eq, outerTime, e1, e2, e3, e4, e5,
    e6, cubicBound] at hc ⊢
  have := time_arith (t := t) hn hm hp hL2 hL hc hX
  omega

end Cslib.Complexity.SharpNFA.Client
