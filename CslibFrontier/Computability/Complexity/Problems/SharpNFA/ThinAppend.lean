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

private def ratioInAppend : Fin 8 → Fin 11 := Fin.castLE (by decide)

private theorem ratioInAppend_injective : Function.Injective ratioInAppend := Fin.castLE_injective _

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
  let yRate := x.comap ratioInAppend
  have hc := (Rate.ratioCoin_law p q yRate hpnum hpden hqnum hqden hn hd).withStoreFree (by decide)
  have he := hc.rename ratioInAppend_injective
  unfold thinAppend
  change ExecRandLaw w (.seq (Rate.ratioCoin.rename ratioInAppend) _) x _ _ _ _ _
  apply ExecRandLaw.seq_det_right (T₁ := 8) (T₂ := 3)
  · exact he
  · intro y ⟨small, ⟨_, hmem⟩, hy⟩
    have h8 : y.regs 8 = x.regs 8 := by
      rw [hy]
      exact Data.extend_castLE_regs_of_le small x _ (by decide)
    have h9 : y.regs 9 = x.regs 9 := by
      rw [hy]
      exact Data.extend_castLE_regs_of_le small x _ (by decide)
    have h10 : y.regs 10 = 1 := by
      rw [hy]
      exact (Data.extend_castLE_regs_of_le small x 10 (by decide)).trans hone
    have hm : y.mem = x.mem := hy ▸ hmem
    by_cases keep : y.regs 7 = 1
    · let middle := y.write (x.regs 9) (x.regs 8)
      let endState := middle.set 9 (x.regs 9 + 1)
      have hstore : ExecWithin (B := .standard) w (.op (.store 9 8)) y middle 1 := by
        simpa only [middle, h9, h8] using
          (ExecWithin.store (B := .standard) (x := y) (a := 9) (s := 8))
      have hinc : ExecWithin w (.op (.bin .add 9 9 10)) middle endState 1 := by
        simpa only [middle, endState, Data.write_regs, BinOp.eval, h9, h10] using
          (ExecWithin.bin (w := w) (d := (9 : Fin 11)) (i := 9) (j := 10) (x := middle)
            (f := .add)
            (by simpa only [middle, Data.write_regs, BinOp.eval, h9, h10] using hcursor))
      refine ⟨endState, ExecWithin.branch_pos (keep.trans h10.symm) (hstore.seq hinc), ?_, ?_⟩
      · simp [endState, middle, Data.set_regs, hm, keep]
      · simp [endState, middle, Data.set_regs]
    · have hnot : ¬(Cond.eq (7 : Fin 11) 10).Holds y := fun h => keep (h.trans h10)
      exact ⟨y, ExecWithin.branch_neg hnot ExecWithin.copy_self, by simp [keep, h9, hm], rfl⟩

end Cslib.Complexity.SharpNFA
