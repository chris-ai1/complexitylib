/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.DestFull
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.CoreRun
import CslibFrontier.Tactic.RealizeRand

/-!
# Certificates of the layers and the core run

## Main results

* `realizes_destLoopStep`: one destination of a layer with the cap check.
-/

@[expose] public section
namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## The destination loop of a layer -/

/-- The domain of `destLoopStep`: the destination step's, unless the layer was aborted. -/
def DestLoopFits (w : ℕ) : (DestEnv × ℕ) × (ℕ × ℕ × ℕ × ℕ) → Memory.State → Prop
  | ((e, _), (j, cnt, tot, ok)), s => Fits w (j + 1) ∧ (ok ≠ 0 → DestFits w (e, j, cnt, tot) s)

theorem realizes_destLoopStep :
    RealizesRand .exact destLoopStep WordEncoding.encode WordEncoding.encode DestLoopFits
      (fun d s => destTime d.1.1 s.mem) (fun d s => destTime d.1.1 s.mem) := by
  realize [realizes_destination]
  all_goals
    obtain ⟨⟨e, cap⟩, ⟨j, cnt, tot, ok⟩⟩ := d
    obtain ⟨hj, hd⟩ := h
    dsimp only at *
  · exact hj
  · exact hd hc
  · intro a s' _
    split_ifs
    · exact ⟨hj, hj.of_le (by omega)⟩
    · exact hj
  all_goals split_ifs <;> omega

end Cslib.Complexity.SharpNFA.Client
