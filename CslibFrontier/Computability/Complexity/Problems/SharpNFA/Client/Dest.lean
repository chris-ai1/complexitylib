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

theorem realizes_destStageStep :
    RealizesRand .exact destStageStep WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 1) (fun _ _ => 1) := by
  realize [realizes_stageReplica]
  all_goals trace_state
  all_goals sorry

end Cslib.Complexity.SharpNFA.Client
