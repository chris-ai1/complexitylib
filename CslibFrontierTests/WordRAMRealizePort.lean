/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Tactic.RealizeRand

/-! `realize` on the shapes reported in the last rounds of the #NFA sampler port: calls whose
staged arguments the kernel compared by unfolding the callee (R15). -/

namespace CslibFrontierTests.WordRAMRealizePort

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## Staged call arguments (R15) -/

/-- A client of large definitional height: each level calls the previous one three times. -/
def deep0 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← pure (x.1 + 1)
  let b ← pure (a + x.2)
  pure (a + b)

/-- The next level. -/
def deep1 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep0 x
  let b ← deep0 (a, x.1)
  deep0 (b, a)

/-- The next level. -/
def deep2 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep1 x
  let b ← deep1 (a, x.1)
  deep1 (b, a)

/-- The next level. -/
def deep3 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep2 x
  let b ← deep2 (a, x.1)
  deep2 (b, a)

/-- The next level. -/
def deep4 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep3 x
  let b ← deep3 (a, x.1)
  deep3 (b, a)

/-- The next level. -/
def deep5 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep4 x
  let b ← deep4 (a, x.1)
  deep4 (b, a)

/-- A callee by pattern matching that computes addresses and calls `deep5`, as the sampler's
arena client does. -/
def arena : ℕ × ℕ × ℕ → Memory.Prog ℕ
  | (m, n, r) => do
    let keys ← pure (7 + 2 * (m * m))
    let live ← pure (keys + r)
    let scratch ← pure (live + m * (n + 1))
    let x ← deep5 (scratch, live)
    deep5 (x, keys)

/-- A call with a tuple literal of computed words. -/
def caller : ℕ × ℕ → Memory.Prog ℕ
  | (m, t) => do
    let lw ← pure (m + t, m)
    arena (m, lw.1, 8 * t + 1)

/-- The computed words are staged before the call, and the staged call is restated as the call
by `pure_bind`: the kernel compares the two calls argument by argument instead of unfolding
`arena` (before, the kernel check of this declaration took half a minute). -/
example (h : Realizes .exact arena WordEncoding.encode WordEncoding.encode (fun _ _ _ => True)
      (fun _ _ => 0)) :
    Realizes .exact caller WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (d.1 + d.2) ∧ Fits w (8 * d.2 + 1)) (fun _ _ => 0) := by
  realize [h]
  all_goals first | exact h.1 | exact h.2

/-- The same call in a client with coins. -/
example (h : RealizesRand .exact (fun x => OracleComp.liftRight (arena x)) WordEncoding.encode
      WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 0)) :
    RealizesRand .exact (fun d : ℕ × ℕ => do
        let lw ← (pure (d.1 + d.2, d.1) : ProbOracleComp Memory.Op.Result (ℕ × ℕ))
        OracleComp.liftRight (arena (d.1, lw.1, 8 * d.2 + 1)))
      WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (d.1 + d.2) ∧ Fits w (8 * d.2 + 1)) (fun _ _ => 0)
      (fun _ _ => 0) := by
  realize [h]

end CslibFrontierTests.WordRAMRealizePort
