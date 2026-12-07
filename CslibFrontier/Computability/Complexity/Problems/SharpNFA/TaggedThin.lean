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

private def thinTaggedBody : Code .standard 17 :=
  .seq readTag (.seq chooseReference (.op (.bin .add 8 8 10)))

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
  have hinj : Function.Injective appendRegisters := Fin.castLE_injective _
  by_cases h : x.regs 15 = x.regs 14
  · have hcall := (thinAppend_law p q (x.comap appendRegisters) hpnum hpden hqnum hqden hone
      hcur hn hd).rename hinj
    refine ((ExecRandLaw.branch_pos (cond := .eq 15 14) h hcall).mono ?_ (by decide)
      le_rfl).congr_law (by simp [taggedCoin, h])
    rintro y ⟨out, hout, rfl⟩
    rw [Data.extend_regs_of_eq hinj out x 9 9 rfl, Data.extend_regs_of_eq hinj out x 7 7 rfl,
      Data.extend_mem]
    exact hout
  · have hexec : ExecWithin (B := .standard) w (.op (.const (7 : Fin 17) 0)) x (x.set 7 0) 1 :=
      ExecWithin.const (fits_zero _)
    exact ((ExecRandLaw.branch_neg (cond := .eq 15 14) h (.of_execWithin hexec
      (by simp [Data.set_regs]))).mono (fun _ h => h) (by decide) (by decide)).congr_law
      (by simp [taggedCoin, h, Data.set_regs])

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
  have hr8 : mid.regs 8 = x.regs 8 := by regs_frame
  have hr9 : mid.regs 9 = x.regs 9 := by regs_frame
  have hr10 : mid.regs 10 = 1 := by regs_frame
  have hr14 : mid.regs 14 = x.regs 14 := by regs_frame
  have hchosen := chooseReference_law p q mid (by regs_frame) (by regs_frame) (by regs_frame)
    (by regs_frame) hr10 (hr9 ▸ hcur) hn hd
  rw [ht, hr14, hr9, hr8] at hchosen
  refine ExecRandLaw.seq_det (T₁ := 3) (T₂ := 13) hr
    (ExecRandLaw.seq_det_right (T₁ := 12) (T₂ := 1) hchosen.withRegisterFrame ?_)
  intro y ⟨hout, hframe⟩
  apply WP.exists_execWithin
  wram_exec [hframe 8 (by decide), hframe 10 (by decide), hr8, hr10]
  simpa [Data.write, hm] using hout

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
      output + retained.length ≤ y.regs 9 ∧
      y.regs 9 ≤ output + retained.length + flags.length ∧
      Modifies (Block.mk (output + retained.length) flags.length).footprint x.mem y.mem)
      (18 * flags.length + 2) flags.length (openedOutput 9 output)
      (thinDistribution p q (witnessReferences first flags) retained) := by
  induction flags generalizing x first retained with
  | nil =>
    have hloop : ¬(Cond.lt (8 : Fin 17) 11).Holds x := by simp [Cond.holds_lt, hstart, hstop]
    exact (ExecRandLaw.loop_exit hloop
      ⟨hcursor.ge, hcursor.le, Modifies.refl _ _⟩).congr_law
      (by simp [witnessReferences, thinDistribution, openedOutput_eq hcursor hpre])
  | cons flag flags ih =>
    have hhead := htags 0 (Nat.zero_lt_succ _)
    simp only [List.length_cons, Nat.add_zero, List.getElem_cons_zero]
      at hstop hfirst hbefore houtput hhead ⊢
    have hc : (Cond.lt (8 : Fin 17) 11).Holds x := by simp [Cond.holds_lt, hstart, hstop]
    have haddr (i : ℕ) (hi : i ≤ first + (flags.length + 1)) : tagBase + i * step < output :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right step hi) _).trans_lt hbefore
    have hread : Fits w (x.regs 12 + x.regs 8 * x.regs 13) := by
      rw [hbase, hstart, hstep]
      exact houtput.of_le ((haddr first (by omega)).le.trans (by omega))
    have hbody := thinTaggedBody_law p q x hpnum hpden hqnum hqden hone
      (houtput.of_le (by omega)) (hfirst.of_le (by omega)) hread hn hd
    simp only [Data.write, hbase, hstart, hstep, hwanted, hcursor, hhead] at hbody
    rw [thinTagged, taggedDistribution_cons]
    refine (ExecRandLaw.loop_iter (T₂ := 18 * flags.length + 2) (R₂ := flags.length) hc
      hbody.withRegisterFrame fun y ⟨⟨hy8, hy9, hmem⟩, hframe⟩ => ?_).mono (fun _ h => h)
      (by omega) (by omega)
    let next := if y.regs 7 = 1 then retained ++ [first] else retained
    have hlen : next.length = retained.length + (if y.regs 7 = 1 then 1 else 0) ∧
        next.length ≤ retained.length + 1 := by
      dsimp only [next]
      split <;> simp
    have haway (a : ℕ) (ha : a ≠ output + retained.length) : y.mem a = x.mem a := by
      rw [hmem]
      split
      · exact Function.update_of_ne ha _ _
      · rfl
    have htags' (i : ℕ) (hi : i < flags.length) :
        decide (y.mem (tagBase + (first + 1 + i) * step) = wanted) = flags[i] := by
      rw [haway _ (by have := haddr (first + 1 + i) (by omega); omega), Nat.add_right_comm]
      exact htags (i + 1) (Nat.succ_lt_succ hi)
    have hpre' : Block.HoldsList output next y.mem := by
      dsimp only [next]
      rw [hmem]
      split
      · exact hpre.append_one _
      · exact hpre
    have hlength : first + 1 + flags.length = first + (flags.length + 1) := by omega
    have ih' := ih next (first := first + 1) y ((hframe 0 (by decide)).trans hpnum)
      ((hframe 1 (by decide)).trans hpden) ((hframe 2 (by decide)).trans hqnum)
      ((hframe 3 (by decide)).trans hqden) ((hframe 10 (by decide)).trans hone) hy8
      ((hframe 11 (by decide)).trans (hstop.trans hlength.symm))
      ((hframe 12 (by decide)).trans hbase) ((hframe 13 (by decide)).trans hstep)
      ((hframe 14 (by decide)).trans hwanted) (by omega) htags' hpre' (hlength ▸ hfirst)
      (hlength ▸ hbefore) (houtput.of_le (by omega))
    refine (ih'.mono ?_ le_rfl le_rfl).congr_law (by simp [next])
    rintro z ⟨hlo, hhi, hmod⟩
    simp only [Modifies.block_iff] at hmod ⊢
    exact ⟨by omega, by omega,
      fun a h => (hmod a (by omega)).trans (haway a (by omega))⟩

end Cslib.Complexity.SharpNFA
