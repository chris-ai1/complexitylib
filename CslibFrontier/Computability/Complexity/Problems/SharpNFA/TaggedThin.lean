/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.ThinScan
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Thinning a source bank by canonical witness

The first thinning pass filters references by a fixed destination's witness field before making
a retention draw. The bank is represented by a contiguous range of reference numbers, whose
fields can be read with one multiplication, one addition and one indirect load.
-/

public section

namespace Cslib.Complexity.SharpNFA
open WordRAM

private def appendRegisters : Fin 11 → Fin 17 := Fin.castLE (by decide)

private abbrev cursor : Fin 17 := 8
private abbrev stride : Fin 17 := 13
private abbrev base : Fin 17 := 12
private abbrev tag : Fin 17 := 15
private abbrev tagAddr : Fin 17 := 16

private def readTag : Code .standard 17 := ram[
  tagAddr ← cursor * stride; tagAddr ← base + tagAddr; tag ← *tagAddr ]

private def chooseReference : Code .standard 17 :=
  .branch (.eq 15 14) (thinAppend.rename appendRegisters) (.op (.const 7 0))

private def advanceReference : Code .standard 17 :=
  .op (.bin .add 8 8 10)

private def thinTaggedBody : Code .standard 17 :=
  .seq readTag (.seq chooseReference advanceReference)

/-- Scan a range of reference IDs using witness fields at `base + id * stride`. Thin and
append exactly the references with the selected tag. Registers 8 and 11 delimit the
range, register 12 holds the base, register 13 holds the stride and register 14 the tag.
The other inputs and write cursor are those of `thinAppend`. -/
def thinTagged : Code .standard 17 := .loop (.lt 8 11) thinTaggedBody

private noncomputable def taggedCoin (p q : Rate) (eligible : Bool) : PMF Bool :=
  if eligible then ProbComp.eval (ProbComp.bernoulliRat (p.value / q.value)) else PMF.pure false

private theorem readTag_spec {w : ℕ} (x : Data 17)
    (hfit : Fits w (x.regs 12 + x.regs 8 * x.regs 13)) :
    ∃ y, ExecWithin w readTag x y 3 ∧ y.mem = x.mem ∧
      y.regs 15 = x.mem (x.regs 12 + x.regs 8 * x.regs 13) := by
  have hoff := hfit.of_le (Nat.le_add_left (x.regs 8 * x.regs 13) (x.regs 12))
  apply WP.exists_execWithin
  unfold readTag
  wram_exec [hoff, hfit]
  exact ⟨rfl, rfl⟩

private theorem chooseReference_law {w : ℕ} (p q : Rate) (x : Data 17)
    (hpnum : x.regs 0 = p.num) (hpden : x.regs 1 = p.den)
    (hqnum : x.regs 2 = q.num) (hqden : x.regs 3 = q.den) (hone : x.regs 10 = 1)
    (hcur : Fits w (x.regs 9 + 1)) (hn : Fits w (p.num * q.den))
    (hd : Fits w (q.num * p.den)) :
    ExecRandLaw w chooseReference x (fun y =>
      y.regs 9 = x.regs 9 + (if y.regs 7 = 1 then 1 else 0) ∧
      y.mem = if y.regs 7 = 1 then (x.write (x.regs 9) (x.regs 8)).mem else x.mem)
      12 1 (fun y => decide (y.regs 7 = 1))
      (taggedCoin p q (decide (x.regs 15 = x.regs 14))) := by
  by_cases h : x.regs 15 = x.regs 14
  · have hs : (Cond.eq (15 : Fin 17) 14).Holds x := h
    let small := x.comap appendRegisters
    have hc := thinAppend_law p q small hpnum hpden hqnum hqden hone hcur hn hd
    have hcall := hc.rename (Fin.castLE_injective (by decide : 11 ≤ 17))
    unfold chooseReference
    refine (ExecRandLaw.branch_pos hs hcall).mono ?_ (by decide) le_rfl |>.congr_law ?_
    · rintro y ⟨out, ⟨hout, hm⟩, rfl⟩
      change out.regs 9 = x.regs 9 + (if out.regs 7 = 1 then 1 else 0) at hout
      change out.mem = (if out.regs 7 = 1 then (x.write (x.regs 9) (x.regs 8)).mem
        else x.mem) at hm
      have h₉ := Data.extend_regs_of_eq (Fin.castLE_injective (by decide : 11 ≤ 17))
        out x 9 9 rfl
      have h₇ := Data.extend_regs_of_eq (Fin.castLE_injective (by decide : 11 ≤ 17))
        out x 7 7 rfl
      simpa only [appendRegisters, h₉, h₇, Data.extend_mem, small, Data.comap, Data.write] using
        And.intro hout hm
    · simp [taggedCoin, h]
  · have hs : ¬(Cond.eq (15 : Fin 17) 14).Holds x := h
    have hexec : ExecWithin (B := .standard) w (.op (.const (7 : Fin 17) 0))
        x (x.set 7 0) 1 := ExecWithin.const (fits_zero _)
    have hneg := ExecRandLaw.branch_neg (pos := thinAppend.rename appendRegisters) hs
      (ExecRandLaw.of_execWithin
      (f := fun y => decide (y.regs 7 = 1)) (P := (· = x.set 7 0)) hexec rfl)
    unfold chooseReference
    refine (hneg.mono ?_ (by decide) (by decide)).congr_law ?_
    · rintro y rfl
      simp [Data.set_regs]
    · simp [taggedCoin, h, Data.set_regs]

private theorem thinTaggedBody_law {w : ℕ} (p q : Rate) (x : Data 17)
    (hpnum : x.regs 0 = p.num) (hpden : x.regs 1 = p.den)
    (hqnum : x.regs 2 = q.num) (hqden : x.regs 3 = q.den) (hone : x.regs 10 = 1)
    (hcur : Fits w (x.regs 9 + 1)) (hnext : Fits w (x.regs 8 + 1))
    (haddr : Fits w (x.regs 12 + x.regs 8 * x.regs 13))
    (hn : Fits w (p.num * q.den)) (hd : Fits w (q.num * p.den)) :
    ExecRandLaw w thinTaggedBody x (fun y =>
      y.regs 8 = x.regs 8 + 1 ∧
      y.regs 9 = x.regs 9 + (if y.regs 7 = 1 then 1 else 0) ∧
      y.mem = if y.regs 7 = 1 then (x.write (x.regs 9) (x.regs 8)).mem else x.mem)
      16 1 (fun y => decide (y.regs 7 = 1))
      (taggedCoin p q (decide (x.mem (x.regs 12 + x.regs 8 * x.regs 13) = x.regs 14))) := by
  obtain ⟨mid, hr, hm, ht⟩ := readTag_spec x haddr
  have frame (i : Fin 17) (hi : readTag.Preserves i) : mid.regs i = x.regs i := hr.regs_eq hi
  have hr8 := frame 8 (by decide)
  have hr9 := frame 9 (by decide)
  have hr10 := frame 10 (by decide)
  have hr14 := frame 14 (by decide)
  obtain hmid : Fits w (mid.regs 9 + 1) := hr9 ▸ hcur
  have hchosen := chooseReference_law p q mid
    ((frame 0 (by decide)).trans hpnum) ((frame 1 (by decide)).trans hpden)
    ((frame 2 (by decide)).trans hqnum) ((frame 3 (by decide)).trans hqden)
    (hr10.trans hone) hmid hn hd
  rw [ht, hr14] at hchosen
  unfold thinTaggedBody
  apply ExecRandLaw.seq_det (T₁ := 3) (T₂ := 13) hr
  apply ExecRandLaw.seq_det_right (T₁ := 12) (T₂ := 1) hchosen.withRegisterFrame
  intro y ⟨⟨hout, hm'⟩, hframe⟩
  have hy₈ := (hframe 8 (by decide)).trans hr8
  have hy₁₀ := (hframe 10 (by decide)).trans (hr10.trans hone)
  have hinc : Fits w (BinOp.add.eval (y.regs 8) (y.regs 10)) := by
    simpa only [BinOp.eval, hy₈, hy₁₀] using hnext
  refine ⟨y.set 8 (x.regs 8 + 1), ?_, ?_, ?_⟩
  · simpa only [advanceReference, BinOp.eval, hy₈, hy₁₀] using
      (ExecWithin.bin (d := (8 : Fin 17)) (i := 8) (j := 10) hinc)
  · refine ⟨by simp [Data.set_regs], ?_, ?_⟩
    · simpa only [Data.set_regs, Function.update_of_ne (by decide : (9 : Fin 17) ≠ 8),
        Function.update_of_ne (by decide : (7 : Fin 17) ≠ 8), hr9] using hout
    · simpa only [Data.set_mem, Data.set_regs, Function.update_of_ne (by decide : (7 : Fin 17) ≠ 8),
        Data.write_mem, hr9, hr8, hm] using hm'
  · simp [Data.set_regs]

/-- The selected reference IDs in scan order, given the witness comparisons. -/
@[expose] def witnessReferences : ℕ → List Bool → List ℕ
  | _, [] => []
  | first, flag :: flags =>
    if flag then first :: witnessReferences (first + 1) flags
    else witnessReferences (first + 1) flags

private theorem taggedDistribution_cons (p q : Rate) (first : ℕ) (flag : Bool)
    (flags : List Bool) (retained : List ℕ) :
    thinDistribution p q (witnessReferences first (flag :: flags)) retained =
      (taggedCoin p q flag).bind fun keep =>
        thinDistribution p q (witnessReferences (first + 1) flags)
          (if keep then retained ++ [first] else retained) := by
  cases flag
  · simp [witnessReferences, taggedCoin]
  · simpa only [witnessReferences, taggedCoin, ↓reduceIte] using
      thinDistribution_cons p q first (witnessReferences (first + 1) flags) retained

/-- Scan all candidate positions, drawing only for positions with the selected tag. The
resulting bank has exactly the law of thinning the eligible IDs in order. All writes lie
in the reserved slice immediately after the retained output prefix. -/
theorem thinTagged_law_from (p q : Rate) (flags : List Bool) (retained : List ℕ)
    {w first output tagBase step wanted : ℕ} (x : Data 17)
    (hpnum : x.regs 0 = p.num) (hpden : x.regs 1 = p.den)
    (hqnum : x.regs 2 = q.num) (hqden : x.regs 3 = q.den)
    (hone : x.regs 10 = 1) (hstart : x.regs 8 = first)
    (hstop : x.regs 11 = first + flags.length) (hbase : x.regs 12 = tagBase)
    (hstep : x.regs 13 = step) (hwanted : x.regs 14 = wanted)
    (hcursor : x.regs 9 = output + retained.length)
    (htags : ∀ i (hi : i < flags.length),
      decide (x.mem (tagBase + (first + i) * step) = wanted) = flags[i])
    (hpre : Block.HoldsList output retained x.mem)
    (hfirst : Fits w (first + flags.length))
    (hbefore : tagBase + (first + flags.length) * step < output)
    (houtput : Fits w (output + retained.length + flags.length))
    (hn : Fits w (p.num * q.den)) (hd : Fits w (q.num * p.den)) :
    ExecRandLaw w thinTagged x (fun y =>
      y.regs 8 = first + flags.length ∧ output + retained.length ≤ y.regs 9 ∧
      y.regs 9 ≤ output + retained.length + flags.length ∧
      Modifies (Block.mk (output + retained.length) flags.length).footprint x.mem y.mem)
      (18 * flags.length + 2) flags.length (openedOutput 9 output)
      (thinDistribution p q (witnessReferences first flags) retained) := by
  induction flags generalizing x first retained with
  | nil =>
    have hloop : ¬(Cond.lt (8 : Fin 17) 11).Holds x := by simp [Cond.holds_lt, hstart, hstop]
    simp only [witnessReferences, thinDistribution, List.filterMapM_nil, map_pure,
      ProbComp.eval_pure, List.append_nil, List.length_nil, Nat.add_zero]
    exact (ExecRandLaw.loop_exit hloop (P := fun y => y.regs 8 = first ∧
        output + retained.length ≤ y.regs 9 ∧ y.regs 9 ≤ output + retained.length ∧
        Modifies (Block.mk (output + retained.length) 0).footprint x.mem y.mem)
      ⟨hstart, hcursor.ge, hcursor.le, Modifies.refl _ _⟩).congr_law
        (congrArg PMF.pure (openedOutput_eq hcursor hpre))
  | cons flag flags ih =>
    let k := output + retained.length
    have hc : (Cond.lt (8 : Fin 17) 11).Holds x := by simp [Cond.holds_lt, hstart, hstop]
    have hhead := htags 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hhead
    have haddr (i : ℕ) (hi : i ≤ first + (flag :: flags).length) :
        tagBase + i * step < output :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right step hi) _).trans_lt hbefore
    have hread : Fits w (x.regs 12 + x.regs 8 * x.regs 13) := by
      rw [hbase, hstart, hstep]
      exact houtput.of_le ((haddr _ (Nat.le_add_right _ _)).le.trans (by omega))
    have hnext : Fits w (x.regs 8 + 1) :=
      hfirst.of_le (by rw [hstart]; simp)
    have hwrite : Fits w (x.regs 9 + 1) :=
      houtput.of_le (by rw [hcursor]; simp)
    have hbody := thinTaggedBody_law p q x hpnum hpden hqnum hqden hone hwrite hnext hread hn hd
    rw [hbase, hstart, hstep, hwanted, hhead] at hbody
    have hh := ExecRandLaw.loop_iter
      (Q := fun y => y.regs 8 = first + (flag :: flags).length ∧
        output + retained.length ≤ y.regs 9 ∧
        y.regs 9 ≤ output + retained.length + (flag :: flags).length ∧
        Modifies (Block.mk k (flag :: flags).length).footprint x.mem y.mem)
      (κ := fun keep => thinDistribution p q (witnessReferences (first + 1) flags)
        (if keep then retained ++ [first] else retained))
      hc hbody.withRegisterFrame (by
        intro y ⟨⟨hy8, hy9, hmem⟩, hframe⟩
        let retain := y.regs 7 = 1
        let next := if retain then retained ++ [first] else retained
        have hmem' : y.mem = if retain then Function.update x.mem k first else x.mem := by
          simpa only [Data.write_mem, hcursor, hstart] using hmem
        have haway (a : ℕ) (ha : a ≠ k) : y.mem a = x.mem a := by
          rw [hmem']
          split
          · exact Function.update_of_ne ha _ _
          · rfl
        have hlen : next.length = retained.length + (if retain then 1 else 0) := by
          dsimp only [next]
          split <;> simp
        have hbounds : k ≤ output + next.length ∧ output + next.length ≤ k + 1 := by
          rw [hlen]
          dsimp only [k]
          split <;> omega
        have htags' (i : ℕ) (hi : i < flags.length) :
            decide (y.mem (tagBase + (first + 1 + i) * step) = wanted) = flags[i] := by
          rw [haway _ (by
            have he := haddr (first + 1 + i) (by simp only [List.length_cons]; omega)
            dsimp only [k]
            omega)]
          have hh := htags (i + 1) (by simp; omega)
          rw [show first + (i + 1) = first + 1 + i by omega] at hh
          exact hh
        have hpre' : Block.HoldsList output next y.mem := by
          dsimp only [next]
          rw [hmem']
          split
          · exact hpre.append_one _
          · exact hpre
        have hlength : first + 1 + flags.length = first + (flag :: flags).length := by simp; omega
        have ih' := ih next (first := first + 1) y ((hframe 0 (by decide)).trans hpnum)
          ((hframe 1 (by decide)).trans hpden) ((hframe 2 (by decide)).trans hqnum)
          ((hframe 3 (by decide)).trans hqden) ((hframe 10 (by decide)).trans hone)
          hy8
          ((hframe 11 (by decide)).trans (hstop.trans hlength.symm))
          ((hframe 12 (by decide)).trans hbase) ((hframe 13 (by decide)).trans hstep)
          ((hframe 14 (by decide)).trans hwanted)
          (by rw [hy9, hcursor, hlen]; simp only [retain, Nat.add_assoc])
          htags' hpre' (by simpa only [hlength] using hfirst)
          (by simpa only [hlength] using hbefore)
          (houtput.of_le (by simp only [List.length_cons] at *; omega))
        refine (ih'.mono ?_ le_rfl le_rfl).congr_law ?_
        · intro z ⟨hz, hlo, hhi, hmem⟩
          refine ⟨hz.trans hlength, by omega, by simp only [List.length_cons]; omega, ?_⟩
          intro a houtside
          simp only [Block.mem_footprint, Block.Owns, List.length_cons] at houtside
          have hd : a ∉ (Block.mk (output + next.length) flags.length).footprint := by
            simp only [Block.mem_footprint, Block.Owns]
            omega
          rw [hmem a hd]
          exact haway a (by
            intro ha
            subst a
            exact houtside ⟨le_rfl, by simp⟩)
        · simp only [next, retain, decide_eq_true_eq])
    rw [thinTagged, taggedDistribution_cons]
    exact hh.mono (fun _ h => h) (by simp; omega) (by simp; omega)

end Cslib.Complexity.SharpNFA
