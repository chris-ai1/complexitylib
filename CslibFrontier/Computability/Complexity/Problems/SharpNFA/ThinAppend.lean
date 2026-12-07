/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Rate
import CslibFrontier.Computability.WordRAM.Randomized.MemFrame

/-!
# Appending a retained #NFA sample on a word RAM

Use the exact rate-ratio coin for one candidate and append its reference at the write cursor
when it is retained. The bound includes the branch, memory write, and cursor update.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA
open WordRAM

/-- Thin a candidate into a compact output array. Registers 0–3 hold the two rates, register 8
holds the candidate reference, 9 is the write cursor, and 10 contains one. The loop can read
the updated cursor or the retention flag in register 7. -/
def thinAppend : Code .standard 11 :=
  .seq (Rate.ratioCoin.rename (Fin.castLE (by decide)))
    (.branch (.eq 7 10) (.seq (.op (.store 9 8)) (.op (.bin .add 9 9 10))) (.op (.copy 9 9)))

/-- A thinning draw either writes one reference and advances the cursor, or preserves the
cursor and memory. It uses exactly the rational coin of the two rates. -/
theorem thinAppend_law {w : ℕ} (p q : Rate) (x : Data 11)
    (hpnum : x.regs 0 = p.num) (hpden : x.regs 1 = p.den)
    (hqnum : x.regs 2 = q.num) (hqden : x.regs 3 = q.den)
    (hone : x.regs 10 = 1) (hcursor : Fits w (x.regs 9 + 1))
    (hn : Fits w (p.num * q.den)) (hd : Fits w (q.num * p.den)) :
    ExecRandLaw w thinAppend x (fun y =>
      y.regs 9 = x.regs 9 + (if y.regs 7 = 1 then 1 else 0) ∧
      y.mem = if y.regs 7 = 1 then (x.write (x.regs 9) (x.regs 8)).mem else x.mem)
      11 1 (fun y => decide (y.regs 7 = 1))
      (ProbComp.eval (ProbComp.bernoulliRat (p.value / q.value))) := by
  have hcoin := ((Rate.ratioCoin_law p q (x.comap (Fin.castLE (by decide))) hpnum hpden hqnum
    hqden hn hd).withStoreFree (by decide)).rename (Fin.castLE_injective _)
  refine ExecRandLaw.seq_det_right (T₁ := 8) (T₂ := 3) hcoin ?_
  rintro y ⟨small, ⟨-, hmem⟩, rfl⟩
  apply WP.exists_execWithin
  wram_exec [Data.extend_castLE_regs_of_le, hone]
  all_goals simp [hc, hmem]

end Cslib.Complexity.SharpNFA
