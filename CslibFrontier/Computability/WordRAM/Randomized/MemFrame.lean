/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Law
public import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Tactic.SuppCases

/-!
# Memory frames for store-free randomized word-RAM programs

A random draw updates only its destination register. Consequently the existing syntactic
store-free test also implies memory preservation along every randomized execution.
-/

public section

namespace Cslib.WordRAM

/-- A store-free randomized program preserves memory on every supported execution. -/
theorem ExecRand.mem_eq {B : Basis} {r w : ℕ} {c : Code B r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRand w c x m) (hc : c.StoreFree)
    {z : Data r × ℕ} (hz : z ∈ m.support) : z.1.mem = x.mem := by
  induction h generalizing z with
  | op ho =>
    supp_cases hz
    exact (Exec.op ho).mem_eq hc
  | rand _ =>
    supp_cases hz
    rfl
  | seq _ _ ih₁ ih₂ =>
    supp_cases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    exact (ih₂ z₁ hz₁ hc.2 hz₂).trans (ih₁ hc.1 hz₁)
  | branch_pos _ _ ih =>
    supp_cases hz with ⟨z₀, hz₀, rfl⟩
    exact ih hc.1 (z := z₀) hz₀
  | branch_neg _ _ ih =>
    supp_cases hz with ⟨z₀, hz₀, rfl⟩
    exact ih hc.2 (z := z₀) hz₀
  | skip | loop_exit _ | loopUntil_exit _ =>
    supp_cases hz
    rfl
  | loop_iter _ _ _ ih₁ ih₂ | loopUntil_iter _ _ _ ih₁ ih₂ =>
    supp_cases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    exact (ih₂ z₁ hz₁ hc hz₂).trans (ih₁ hc hz₁)

/-- Add memory preservation to the postcondition of a store-free randomized program. -/
theorem ExecRandLaw.withStoreFree {B : Basis} {r w : ℕ} {c : Code B r} {x : Data r}
    {P : Data r → Prop} {T R : ℕ} {α : Type} {f : Data r → α} {μ : PMF α}
    (h : ExecRandLaw w c x P T R f μ) (hc : c.StoreFree) :
    ExecRandLaw w c x (fun y => P y ∧ y.mem = x.mem) T R f μ :=
  let ⟨m, hm, hq, hsup, hlaw⟩ := h
  ⟨m, hm, hq, fun z hz => ⟨⟨(hsup z hz).1, hm.mem_eq hc hz⟩, (hsup z hz).2⟩, hlaw⟩

end Cslib.WordRAM
