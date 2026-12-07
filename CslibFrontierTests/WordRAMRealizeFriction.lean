/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Tactic.Realize

/-! `realize` on the shapes reported while porting the #NFA sampler (friction F1, F3, F4, F8,
F10): loop domains in the client's terms, loop-invariant environment glue computed once,
discarded results, query-paid loops after certified calls, and named projections. -/

namespace CslibFrontierTests.WordRAMRealizeFriction

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- Compare the word at `totals + k` with `c`, counting the words below and up to `c`. -/
def countStep : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | ((totals, c), (k, lt, le)) => do
    let v ← Memory.read (totals + k)
    if v < c then pure (k + 1, lt + 1, le + 1)
    else if v = c then pure (k + 1, lt, le + 1) else pure (k + 1, lt, le)

def CountStepFits (w : ℕ) : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.State → Prop
  | ((totals, _), (k, lt, le)), _ =>
    Fits w (totals + k) ∧ Fits w (k + 1) ∧ Fits w (lt + 1) ∧ Fits w (le + 1)

theorem realizes_countStep :
    Realizes .exact countStep WordEncoding.encode WordEncoding.encode CountStepFits
      (fun _ _ => 0) := by
  realize as ⟨⟨totals, c⟩, ⟨k, lt, le⟩⟩
  trace_state
  all_goals sorry

/-- F8/F3: the loop environment `(totals, n / 2)` is computed once, before the loop. -/
def rankCount : ℕ × ℕ → Memory.Prog ℕ
  | (totals, n) => do
    let r ← iterate countStep (totals, n / 2) n (0, 0, 0)
    pure r.2.1

example : Realizes .exact rankCount WordEncoding.encode WordEncoding.encode
    (fun w d s => Fits w 2 ∧ iterationSafe countStep CountStepFits w (d.1, d.2 / 2) d.2 (0, 0, 0) s)
    (fun _ _ => 0) := by
  realize [realizes_countStep]
  trace_state
  all_goals sorry

/-- F10: discarded results. -/
def twoLoops : ℕ × ℕ → Memory.Prog ℕ
  | (totals, n) => do
    let _ ← iterate countStep (totals, 0) n (0, 0, 0)
    let _ ← iterate countStep (totals, 1) n (0, 0, 0)
    pure n

example : Realizes .exact twoLoops WordEncoding.encode WordEncoding.encode
    (fun w d s => True) (fun _ _ => 0) := by
  realize [realizes_countStep]
  trace_state
  all_goals sorry

/-- F4: the body begins with a certified call and writes afterwards. -/
def countThenWrite : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((totals, out), j) => do
    let r ← iterate countStep (totals, j) j (0, 0, 0)
    Memory.write (out + j) r.2.1
    pure (j + 1)

example (h : Realizes .exact countThenWrite WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun d : (ℕ × ℕ) × ℕ => iterate countThenWrite d.1 d.2 0)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [h]
  trace_state
  all_goals sorry

end CslibFrontierTests.WordRAMRealizeFriction
