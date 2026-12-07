/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.RunCert
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Arena
import CslibFrontier.Tactic.RealizeRand
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# The whole sampler as a memory client

`countNFAClient` reads the header words `m, n, start, accept, p, t` at addresses `1, …, 6`,
computes the parameters `cubicParameters x p`, a key width `n * L` with `L` the ceiling binary
logarithm of `β + 2 * cap + 1` and the base `(2 ^ L) ^ n`, allocates the arena of
`Client.Arena`, and runs `outerRun` with `8 * t + 1` repetitions and `5 * n * L` radix passes.

## Main definitions

* `clogStep`, `powStep`: the steps of the logarithm and power loops.
* `countNFAClient`: the client.
-/

@[expose] public section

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
    dsimp only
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
def arenaRun : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → Rand ℕ
  | ((m, n, start, accept), (R, β, γ, cap), (base, reps, passes)) => do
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

/-- The arena of the words `((m, n, start, accept), (R, β, γ, cap), (base, reps, passes))`. -/
abbrev arenaOfWords (d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ArenaParams :=
  ⟨d.1.1, d.1.2.1, d.2.1.1, d.2.1.2.1, d.2.1.2.2.1, d.2.1.2.2.2, d.2.2.2.1⟩

/-- The arguments of `outerRun` in the arena. -/
abbrev outerArgs (d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :
    CoreEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((arenaOfWords d).env, d.1.2.1, d.1.2.2.1, d.1.2.2.2, (arenaOfWords d).scratch,
    (arenaOfWords d).keys, d.2.2.1, (arenaOfWords d).recs, d.2.2.2.1, d.2.2.2.2)

/-- The domain of `arenaRun`: the input ends below the arena, the arena fits, and the estimator's
domain holds once it is allocated. -/
def ArenaFits (w : ℕ) (d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
    (s : Memory.State) : Prop :=
  0 < d.1.1 ∧ s.frontier = 7 + 2 * (d.1.1 * d.1.1) ∧ Fits w (arenaOfWords d).size ∧
    OuterFits w (outerArgs d) ⟨s.mem, (arenaOfWords d).size⟩

theorem realizes_arenaRun :
    RealizesRand .exact arenaRun WordEncoding.encode WordEncoding.encode ArenaFits
      (fun d _ => outerTime (arenaOfWords d).env d.1.2.1 d.2.2.2.1 d.2.2.2.2 + 1)
      (fun d _ => outerTime (arenaOfWords d).env d.1.2.1 d.2.2.2.1 d.2.2.2.2 + 1) := by
  realize [realizes_outerRun]
  all_goals
    obtain ⟨hm, hfr, hS, hO⟩ := h
    simp only [ArenaParams.size, ArenaParams.recs, ArenaParams.finish, ArenaParams.totals,
      ArenaParams.stageMeta, ArenaParams.stage, ArenaParams.wit, ArenaParams.ratesB,
      ArenaParams.metaB, ArenaParams.cacheB, ArenaParams.ratesA, ArenaParams.metaA,
      ArenaParams.cacheA, ArenaParams.initCache, ArenaParams.initMeta, ArenaParams.initRates,
      ArenaParams.scratch, ArenaParams.live, ArenaParams.keys] at hS
    have h1 : d.1.2.1 + 1 ≤ d.1.1 * (d.1.2.1 + 1) := Nat.le_mul_of_pos_left _ hm
    have h2 : 3 * d.2.1.2.2.2 + d.2.1.1 ≤ d.1.1 * (3 * d.2.1.2.2.2 + d.2.1.1) :=
      Nat.le_mul_of_pos_left _ hm
    have h3 : d.1.1 ≤ d.1.1 * d.1.1 := Nat.le_mul_of_pos_left _ hm
  all_goals
    first
      | exact hS.of_le (by omega)
      | omega
      | (rw [hfr, Nat.add_sub_cancel' (by omega)]; exact hO)
      | exact Nat.le_succ_of_le le_rfl
      | (rw [memoryCost_allocDirty, Nat.add_comm]; exact le_rfl)
end Cslib.Complexity.SharpNFA.Client
