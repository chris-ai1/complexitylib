/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.ThinAppend
public import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Thinning a contiguous bank of sample references

A forward scan uses one exact rate-ratio coin per input reference and appends the retained
subsequence to a disjoint output bank. Its law and its worst-case instruction bound are both
stated over the ordinary randomized Word-RAM semantics.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA
open WordRAM

/-- Load a sample reference, thin it into the output bank, and advance the input cursor. -/
def thinBody : Code .standard 13 :=
  .seq (.op (.load 8 11)) <|
    .seq (thinAppend.rename (Fin.castLE (by decide))) (.op (.bin .add 11 11 10))

private theorem thinBody_law {w : ℕ} (p q : Rate) (x : Data 13)
    (hpnum : x.regs 0 = p.num) (hpden : x.regs 1 = p.den)
    (hqnum : x.regs 2 = q.num) (hqden : x.regs 3 = q.den) (hone : x.regs 10 = 1)
    (hinput : Fits w (x.regs 11 + 1)) (hcursor : Fits w (x.regs 9 + 1))
    (hn : Fits w (p.num * q.den)) (hd : Fits w (q.num * p.den)) :
    ExecRandLaw w thinBody x (fun y =>
      y.regs 11 = x.regs 11 + 1 ∧
      y.regs 9 = x.regs 9 + (if y.regs 7 = 1 then 1 else 0) ∧
      y.mem = if y.regs 7 = 1 then
        (x.write (x.regs 9) (x.mem (x.regs 11))).mem else x.mem)
      13 1 (fun y => decide (y.regs 7 = 1))
      (ProbComp.eval (ProbComp.bernoulliRat (p.value / q.value))) := by
  let loaded := x.set 8 (x.mem (x.regs 11))
  have hload : ExecWithin w (.op (.load 8 11)) x loaded 1 := ExecWithin.load (B := .standard)
  have hinj : Function.Injective (Fin.castLE (by decide) : Fin 11 → Fin 13) :=
    Fin.castLE_injective _
  have happend := ((thinAppend_law p q (loaded.comap (Fin.castLE (by decide))) hpnum hpden hqnum
    hqden hone hcursor hn hd).withPreserves (i := 10) (by decide)).rename hinj
  refine ExecRandLaw.seq_det (T₂ := 12) hload
    (ExecRandLaw.seq_det_right (T₁ := 11) (T₂ := 1) happend ?_)
  rintro y ⟨small, ⟨⟨h9, hmem⟩, h10⟩, rfl⟩
  have hy7 := Data.extend_regs_of_eq hinj small loaded 7 7 rfl
  have hy9 := (Data.extend_regs_of_eq hinj small loaded 9 9 rfl).trans h9
  have hy10 := (Data.extend_regs_of_eq hinj small loaded 10 10 rfl).trans (h10.trans hone)
  apply WP.exists_execWithin
  wram_exec [Data.extend_castLE_regs_of_le, hy10, loaded]
  simp [hy7, hy9, hmem, loaded, Data.comap]

/-- Scan a contiguous input array, making one retention draw per record. Registers 11 and 12
hold the input cursor and one-past-end address, respectively. -/
def thinSlice : Code .standard 13 := .loop (.lt 11 12) thinBody

/-- Read the compact bank between its base address and the write cursor. -/
def openedOutput {r : ℕ} (cursor : Fin r) (base : ℕ) (data : Data r) : List ℕ :=
  List.ofFn fun i : Fin (data.regs cursor - base) => data.mem (base + i.val)

/-- Recover the compact bank from its cursor and its memory assertions. -/
theorem openedOutput_eq {r base : ℕ} {cursor : Fin r} {data : Data r} {retained : List ℕ}
    (hcur : data.regs cursor = base + retained.length)
    (hmem : Block.HoldsList base retained data.mem) :
    openedOutput cursor base data = retained :=
  List.ext_getElem (by simp [openedOutput, hcur]) fun j _ hj => by
    simpa [openedOutput] using hmem.get j hj

/-- The compact bank read back from memory is stored at its base address. -/
theorem holds_openedOutput {r : ℕ} (cursor : Fin r) (output : ℕ) (s : Data r) :
    Block.HoldsList output (openedOutput cursor output s) s.mem := by
  intro i
  change s.mem (output + i.val) = (openedOutput cursor output s)[i.val]
  simp [openedOutput]

/-- Append the retained subsequence, preserving the original order of the input references. -/
noncomputable def thinDistribution (p q : Rate) (xs retained : List ℕ) : PMF (List ℕ) :=
  ProbComp.eval ((retained ++ ·) <$> xs.filterMapM fun a =>
    (fun keep => if keep then some a else none) <$> ProbComp.bernoulliRat (p.value / q.value))

/-- Peel the first retention draw from the distribution of a thinned bank. -/
theorem thinDistribution_cons (p q : Rate) (a : ℕ) (xs retained : List ℕ) :
    thinDistribution p q (a :: xs) retained =
      (ProbComp.eval (ProbComp.bernoulliRat (p.value / q.value))).bind
        (fun keep => thinDistribution p q xs (if keep then retained ++ [a] else retained)) := by
  simp only [thinDistribution, List.filterMapM_cons, ProbComp.eval_map, ProbComp.eval_bind,
    PMF.map_bind, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun keep => ?_)
  cases keep <;> simp [PMF.map_comp, Function.comp_def]

/-- A scan of a disjoint input slice realizes independent thinning with the same prior rate
throughout. It charges one draw per reference, and its only writes are inside the output
slice reserved after the retained prefix. -/
theorem thinSlice_law_from (p q : Rate) (xs retained : List ℕ) {w input output : ℕ}
    (x : Data 13) (hpnum : x.regs 0 = p.num) (hpden : x.regs 1 = p.den)
    (hqnum : x.regs 2 = q.num) (hqden : x.regs 3 = q.den) (hone : x.regs 10 = 1)
    (hin : x.regs 11 = input) (hstop : x.regs 12 = input + xs.length)
    (hout : x.regs 9 = output + retained.length) (hxs : Block.HoldsList input xs x.mem)
    (hpre : Block.HoldsList output retained x.mem)
    (hinput : Fits w (input + xs.length)) (houtput : Fits w (output + retained.length + xs.length))
    (hdisj : input + xs.length ≤ output + retained.length ∨
      output + retained.length + xs.length ≤ input)
    (hn : Fits w (p.num * q.den)) (hd : Fits w (q.num * p.den)) :
    ExecRandLaw w thinSlice x (fun y =>
      output + retained.length ≤ y.regs 9 ∧ y.regs 9 ≤ output + retained.length + xs.length ∧
      Modifies (Block.mk (output + retained.length) xs.length).footprint x.mem y.mem)
      (15 * xs.length + 2) xs.length (openedOutput 9 output)
      (thinDistribution p q xs retained) := by
  induction xs generalizing x input retained with
  | nil =>
    have hloop : ¬(Cond.lt (11 : Fin 13) 12).Holds x := by simp [Cond.holds_lt, hin, hstop]
    exact (ExecRandLaw.loop_exit hloop ⟨hout.ge, hout.le, Modifies.refl _ _⟩).congr_law
      (by simp [thinDistribution, openedOutput_eq hout hpre])
  | cons a xs ih =>
    simp only [List.length_cons] at hstop hinput houtput hdisj ⊢
    obtain ⟨hhead, htail⟩ := Block.holdsList_cons_iff.mp hxs
    have hexit : (Cond.lt (11 : Fin 13) 12).Holds x := by simp [Cond.holds_lt, hin, hstop]
    have hbody := thinBody_law p q x hpnum hpden hqnum hqden hone
      (hinput.of_le (by omega)) (houtput.of_le (by omega)) hn hd
    simp only [Data.write, hin, hout, hhead] at hbody
    rw [thinDistribution_cons]
    refine (ExecRandLaw.loop_iter (T₂ := 15 * xs.length + 2) (R₂ := xs.length) hexit
      hbody.withRegisterFrame fun y ⟨⟨hy11, hy9, hmem⟩, hframe⟩ => ?_).mono (fun _ h => h)
      (by omega) (by omega)
    let retained' := if y.regs 7 = 1 then retained ++ [a] else retained
    have hlen : retained'.length = retained.length + (if y.regs 7 = 1 then 1 else 0) ∧
        retained'.length ≤ retained.length + 1 := by
      dsimp only [retained']
      split <;> simp
    have hby (addr : ℕ) (hne : addr ≠ output + retained.length) : y.mem addr = x.mem addr := by
      rw [hmem]
      split
      · exact Function.update_of_ne hne a x.mem
      · rfl
    have hpre' : Block.HoldsList output retained' y.mem := by
      dsimp only [retained']
      rw [hmem]
      split
      · exact hpre.append_one a
      · exact hpre
    have hnext := ih retained' y ((hframe 0 (by decide)).trans hpnum)
      ((hframe 1 (by decide)).trans hpden) ((hframe 2 (by decide)).trans hqnum)
      ((hframe 3 (by decide)).trans hqden) ((hframe 10 (by decide)).trans hone) hy11
      (((hframe 12 (by decide)).trans hstop).trans (by omega)) (by omega)
      (htail.frame fun addr _ _ => hby addr (by omega)) hpre' (hinput.of_le (by omega))
      (houtput.of_le (by omega)) (by omega)
    refine (hnext.mono ?_ le_rfl le_rfl).congr_law (by simp [retained'])
    rintro z ⟨hzlo, hzhi, frame⟩
    simp only [Modifies.block_iff] at frame ⊢
    exact ⟨by omega, by omega,
      fun addr h => (frame addr (by omega)).trans (hby addr (by omega))⟩

end Cslib.Complexity.SharpNFA
