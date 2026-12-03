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

private def appendBank : Fin 11 → Fin 13 := Fin.castLE (by decide)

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
  have hload : ExecWithin w (.op (.load 8 11)) x loaded 1 :=
    ExecWithin.load (B := .standard)
  let sub := loaded.comap appendBank
  have hc : ExecRandLaw w thinAppend sub _ 11 1
      (fun y => decide (y.regs 7 = 1))
      (ProbComp.eval (ProbComp.bernoulliRat (p.value / q.value))) :=
    thinAppend_law p q sub (by simpa [sub, loaded, appendBank, Data.comap, Data.set_regs])
      (by simpa [sub, loaded, appendBank, Data.comap, Data.set_regs])
      (by simpa [sub, loaded, appendBank, Data.comap, Data.set_regs])
      (by simpa [sub, loaded, appendBank, Data.comap, Data.set_regs])
      (by simpa [sub, loaded, appendBank, Data.comap, Data.set_regs])
      (by simpa [sub, loaded, appendBank, Data.comap, Data.set_regs]) hn hd
  have hinj : Function.Injective appendBank := Fin.castLE_injective _
  have h10 : thinAppend.Preserves 10 := by decide
  have hcl := (hc.withPreserves h10).rename hinj
  unfold thinBody
  apply ExecRandLaw.seq_det (T₂ := 12) hload
  apply ExecRandLaw.seq_det_right (T₁ := 11) (T₂ := 1) hcl
  intro y ⟨small, ⟨⟨h9, hmem⟩, h10'⟩, hy⟩
  have hy11 : y.regs 11 = x.regs 11 := by
    rw [hy]
    exact (Data.extend_castLE_regs_of_le small loaded 11 (by decide)).trans
      (by simp [loaded, Data.set_regs])
  have hy10 : y.regs 10 = 1 := by
    rw [hy, Data.extend_regs_of_eq hinj small loaded 10 10 rfl, h10']
    simpa [sub, loaded, appendBank, Data.comap, Data.set_regs]
  have h7 : y.regs 7 = small.regs 7 := by
    rw [hy]
    exact Data.extend_regs_of_eq hinj small loaded 7 7 rfl
  refine ⟨y.set 11 (x.regs 11 + 1), ?_, ?_, rfl⟩
  · have hh : Fits w (BinOp.add.eval (y.regs 11) (y.regs 10)) := by
      simpa only [BinOp.eval, hy11, hy10] using hinput
    simpa only [BinOp.eval, hy11, hy10] using
      (ExecWithin.bin (d := (11 : Fin 13)) (i := 11) (j := 10) hh)
  · refine ⟨by simp [Data.set_regs], ?_, ?_⟩
    · simp only [Data.set_regs, Function.update_of_ne (by decide : (9 : Fin 13) ≠ 11),
        Function.update_of_ne (by decide : (7 : Fin 13) ≠ 11), h7]
      rw [hy, Data.extend_regs_of_eq hinj small loaded 9 9 rfl, h9]
      simp [sub, loaded, appendBank, Data.comap, Data.set_regs]
    · simp only [Data.set_mem, Data.set_regs, Function.update_of_ne (by decide : (7 : Fin 13) ≠ 11),
        h7]
      have h := congrArg Data.mem hy
      rw [Data.extend_mem] at h
      rw [h, hmem]
      simp [sub, loaded, appendBank, Data.comap, Data.set_regs, Data.write]

/-- Scan a contiguous input array, making one retention draw per record. Registers 11 and 12
hold the input cursor and one-past-end address, respectively. -/
def thinSlice : Code .standard 13 := .loop (.lt 11 12) thinBody

/-- Read the compact bank between its base address and the write cursor in register 9. -/
def openedOutput (base : ℕ) (data : Data 13) : List ℕ :=
  List.ofFn fun i : Fin (data.regs 9 - base) => data.mem (base + i.val)

private theorem openedOutput_eq {base : ℕ} {data : Data 13} {retained : List ℕ}
    (hcur : data.regs 9 = base + retained.length) (hmem : Block.HoldsList base retained data.mem) :
    openedOutput base data = retained := by
  apply List.ext_getElem
  · simp [openedOutput, hcur]
  · intro j hj hj'
    simp only [openedOutput, List.getElem_ofFn]
    exact hmem.get j hj'

/-- Append the retained subsequence, preserving the original order of the input references. -/
noncomputable def thinDistribution (p q : Rate) (xs retained : List ℕ) : PMF (List ℕ) :=
  ProbComp.eval ((retained ++ ·) <$> xs.filterMapM fun a =>
    (fun keep => if keep then some a else none) <$> ProbComp.bernoulliRat (p.value / q.value))

private theorem thinDistribution_cons (p q : Rate) (a : ℕ) (xs retained : List ℕ) :
    thinDistribution p q (a :: xs) retained =
      (ProbComp.eval (ProbComp.bernoulliRat (p.value / q.value))).bind
        (fun keep => thinDistribution p q xs (if keep then retained ++ [a] else retained)) := by
  let coin := ProbComp.bernoulliRat (p.value / q.value)
  let draws := xs.filterMapM (fun (v : ℕ) => (fun keep => if keep then some v else none) <$> coin)
  have he : (a :: xs).filterMapM (fun v => (fun keep => if keep then some v else none) <$> coin) =
      (do
        let keep ← coin
        let tail ← draws
        pure (if keep then a :: tail else tail)) := by
    simp only [List.filterMapM_cons, ← bind_pure_comp, bind_assoc, pure_bind]
    refine congrArg _ (funext fun keep => ?_)
    cases keep <;> simp [draws]
  unfold thinDistribution
  rw [show ProbComp.bernoulliRat (p.value / q.value) = coin from rfl, he]
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map, draws]
  refine congrArg _ (funext fun keep => ?_)
  cases keep <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.append_assoc,
    List.singleton_append, ← PMF.bind_pure_comp, Function.comp_def]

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
      y.regs 11 = input + xs.length ∧
      output + retained.length ≤ y.regs 9 ∧ y.regs 9 ≤ output + retained.length + xs.length ∧
      Modifies (Block.mk (output + retained.length) xs.length).footprint x.mem y.mem)
      (15 * xs.length + 2) xs.length (openedOutput output) (thinDistribution p q xs retained) := by
  induction xs generalizing x input retained with
  | nil =>
    have hloop : ¬(Cond.lt (11 : Fin 13) 12).Holds x := by simp [Cond.holds_lt, hin, hstop]
    simp only [thinDistribution, List.filterMapM_nil, map_pure, ProbComp.eval_pure,
      List.append_nil, List.length_nil, Nat.add_zero]
    exact (ExecRandLaw.loop_exit hloop (P := fun y => y.regs 11 = input ∧
        output + retained.length ≤ y.regs 9 ∧ y.regs 9 ≤ output + retained.length ∧
        Modifies (Block.mk (output + retained.length) 0).footprint x.mem y.mem)
      ⟨hin, hout.ge, hout.le, Modifies.refl _ _⟩).congr_law
        (congrArg PMF.pure (openedOutput_eq hout hpre))
  | cons a xs ih =>
    let k := output + retained.length
    have hexit : (Cond.lt (11 : Fin 13) 12).Holds x := by simp [Cond.holds_lt, hin, hstop]
    have hinput' : Fits w (x.regs 11 + 1) := hinput.of_le (by rw [hin]; simp)
    have hcursor : Fits w (x.regs 9 + 1) := houtput.of_le (by rw [hout]; simp)
    have hhead := (Block.holdsList_cons_iff.mp hxs).1
    have htail := (Block.holdsList_cons_iff.mp hxs).2
    let P (y : Data 13) := y.regs 11 = input + 1 ∧
      y.regs 9 = k + (if y.regs 7 = 1 then 1 else 0) ∧
      y.mem = if y.regs 7 = 1 then Function.update x.mem k a else x.mem
    let Q (y : Data 13) := P y ∧
      y.regs 0 = p.num ∧ y.regs 1 = p.den ∧ y.regs 2 = q.num ∧ y.regs 3 = q.den ∧
      y.regs 10 = 1 ∧ y.regs 12 = input + (a :: xs).length
    have hbody : ExecRandLaw w thinBody x Q 13 1 (fun y => decide (y.regs 7 = 1))
        (ProbComp.eval (ProbComp.bernoulliRat (p.value / q.value))) := by
      have hh := thinBody_law p q x hpnum hpden hqnum hqden hone hinput' hcursor hn hd
      have ht0 := ExecRandLaw.withPreserves (i := 0) hh (by decide)
      have ht1 := ExecRandLaw.withPreserves (i := 1) ht0 (by decide)
      have ht2 := ExecRandLaw.withPreserves (i := 2) ht1 (by decide)
      have ht3 := ExecRandLaw.withPreserves (i := 3) ht2 (by decide)
      have ht10 := ExecRandLaw.withPreserves (i := 10) ht3 (by decide)
      have ht := ExecRandLaw.withPreserves (i := 12) ht10 (by decide)
      refine ht.mono ?_ le_rfl le_rfl
      intro y ⟨⟨⟨⟨⟨⟨hh, h0⟩, h1⟩, h2⟩, h3⟩, h10⟩, h12⟩
      exact ⟨by simpa only [P, hin, hout, k, Data.write, hhead] using hh,
        h0.trans hpnum, h1.trans hpden, h2.trans hqnum, h3.trans hqden,
        h10.trans hone, h12.trans hstop⟩
    have hloop := ExecRandLaw.loop_iter (Q := fun y =>
      y.regs 11 = input + (a :: xs).length ∧
      output + retained.length ≤ y.regs 9 ∧
      y.regs 9 ≤ output + retained.length + (a :: xs).length ∧
      Modifies (Block.mk k (a :: xs).length).footprint x.mem y.mem)
      (κ := fun keep => thinDistribution p q xs (if keep then retained ++ [a] else retained))
      hexit hbody (by
        intro y ⟨⟨hy11, hy9, hmem⟩, h0, h1, h2, h3, h10, h12⟩
        let retained' := if y.regs 7 = 1 then retained ++ [a] else retained
        let k' := output + retained'.length
        have hby : ∀ addr, addr ≠ k → y.mem addr = x.mem addr := by
          intro d hd
          rw [hmem]
          split
          · exact Function.update_of_ne hd a x.mem
          · rfl
        have hprefixLen : retained'.length = retained.length + (if y.regs 7 = 1 then 1 else 0) := by
          simp only [retained']; split <;> simp
        have hk' : k ≤ k' ∧ k' ≤ k + 1 := by
          dsimp only [k', k]
          rw [hprefixLen]
          split <;> omega
        have htail' : Block.HoldsList (input + 1) xs y.mem := by
          apply htail.frame
          intro addr hlo hhi
          apply hby
          simp only [List.length_cons] at hdisj
          cases hdisj <;> omega
        have hpre' : Block.HoldsList output retained' y.mem := by
          dsimp only [retained']
          rw [hmem]
          split
          · exact hpre.append_one a
          · exact hpre
        have hi' : Fits w (input + 1 + xs.length) := by
          simpa only [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm input] using hinput
        have ho' : Fits w (output + retained'.length + xs.length) :=
          houtput.of_le (by simp only [List.length_cons]; omega)
        have hd' : input + 1 + xs.length ≤ output + retained'.length ∨
            output + retained'.length + xs.length ≤ input + 1 := by
          simp only [List.length_cons] at hdisj
          cases hdisj
          · left; omega
          · right; omega
        have hh := ih retained' y h0 h1 h2 h3 h10 hy11
          (by simp only [List.length_cons] at h12; omega)
          (by rw [hy9, hprefixLen]; omega)
          htail' hpre' hi' ho' hd'
        refine (hh.mono ?_ le_rfl le_rfl).congr_law ?_
        · intro z ⟨hz11, hzlo, hzhi, frame⟩
          refine ⟨by simp only [List.length_cons]; omega,
            by omega, by simp only [List.length_cons]; omega, ?_⟩
          intro addr houtside
          simp only [Block.mem_footprint, Block.Owns, List.length_cons] at houtside
          have hd : addr ∉ (Block.mk (output + retained'.length) xs.length).footprint := by
            simp only [Block.mem_footprint, Block.Owns]
            omega
          rw [frame addr hd]
          by_cases h : y.regs 7 = 1
          · exact hby addr (by
              intro hd
              subst addr
              apply houtside
              exact ⟨le_rfl, by simp⟩)
          · simpa only [ite_eq_right h] using congrFun hmem addr
        · simp only [retained', decide_eq_true_eq])
    rw [thinDistribution_cons]
    refine hloop.mono (fun _ h => h) (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega)

end Cslib.Complexity.SharpNFA
