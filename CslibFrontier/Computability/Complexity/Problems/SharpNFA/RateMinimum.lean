/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Rate
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Scanning live predecessor rates

A linear word-RAM scan reads the live-state row and the two incoming transition columns.
At every eligible predecessor it compares two unreduced rates by their cross-products.
-/

public section

namespace Cslib.Complexity.SharpNFA
open WordRAM

private def smallBank : Fin 6 → Fin 17 := Fin.castLE (by decide)

private def scanEligible : Code .standard 17 :=
  let index : Fin 17 := 6
  let liveBase : Fin 17 := 8
  let falseBase : Fin 17 := 9
  let trueBase : Fin 17 := 10
  let addr : Fin 17 := 13
  let live : Fin 17 := 14
  let edges : Fin 17 := 15
  let edge : Fin 17 := 16
  ram[ addr ← liveBase + index; live ← *addr;
    addr ← falseBase + index; edges ← *addr;
    addr ← trueBase + index; edge ← *addr;
    edges ← edges ||| edge; live ← live &&& edges ]

private def loadRate : Code .standard 17 :=
  let num : Fin 17 := 2
  let den : Fin 17 := 3
  let index : Fin 17 := 6
  let rateBase : Fin 17 := 11
  let one : Fin 17 := 12
  let addr : Fin 17 := 13
  ram[ addr ← index + index; addr ← rateBase + addr;
    num ← *addr; addr ← addr + one; den ← *addr ]

private def minimumStep : Code .standard 17 :=
  let index : Fin 17 := 6
  let one : Fin 17 := 12
  .seq scanEligible <| .seq
    (.branch (.eq 14 12) (.seq loadRate (Rate.smallerCode.rename (Fin.castLE (by decide))))
      (.op (.copy 0 0))) (.op (.bin .add index index one))

private def isEligible (live viaFalse viaTrue : ℕ → Bool) (i : ℕ) :=
  live i && (viaFalse i || viaTrue i)

private def asWord (b : Bool) : ℕ := if b then 1 else 0

private theorem scanEligible_spec {w i : ℕ} (x : Data 17)
    (hi : x.regs 6 = i)
    (hf₀ : Fits w (x.regs 8 + i)) (hf₁ : Fits w (x.regs 9 + i))
    (hf₂ : Fits w (x.regs 10 + i)) (h1 : Fits w 1)
    (live viaFalse viaTrue : ℕ → Bool)
    (h₀ : x.mem (x.regs 8 + i) = asWord (live i))
    (h₁ : x.mem (x.regs 9 + i) = asWord (viaFalse i))
    (h₂ : x.mem (x.regs 10 + i) = asWord (viaTrue i)) :
    ∃ y, ExecWithin w scanEligible x y 8 ∧ y.mem = x.mem ∧
      y.regs 14 = asWord (isEligible live viaFalse viaTrue i) := by
  have hw (b : Bool) : Fits w (asWord b) := h1.of_le (by cases b <;> decide)
  have he (a b : Bool) : asWord a ||| asWord b = asWord (a || b) := by
    cases a <;> cases b <;> decide
  have ha (a b : Bool) : asWord a &&& asWord b = asWord (a && b) := by
    cases a <;> cases b <;> decide
  apply WP.exists_execWithin
  unfold scanEligible
  wram_exec [hi, h₀, h₁, h₂, he, ha]
  · simp [isEligible]
  all_goals exact hw _

private theorem loadRate_spec {w i : ℕ} (q : Rate) (x : Data 17) (hi : x.regs 6 = i)
    (h1 : x.regs 12 = 1) (haddr : Fits w (x.regs 11 + 2 * i + 1))
    (hn : x.mem (x.regs 11 + 2 * i) = q.num)
    (hd : x.mem (x.regs 11 + 2 * i + 1) = q.den) :
    ∃ y, ExecWithin w loadRate x y 5 ∧ y.mem = x.mem ∧
      y.regs 2 = q.num ∧ y.regs 3 = q.den := by
  have hidx : Fits w (i + i) := haddr.of_le (by omega)
  have ha : Fits w (x.regs 11 + (i + i)) := haddr.of_le (by omega)
  have hn' : x.mem (x.regs 11 + (i + i)) = q.num := by convert hn using 2; omega
  have hd' : x.mem (x.regs 11 + (i + i) + 1) = q.den := by convert hd using 2; omega
  have ha' : Fits w (x.regs 11 + (i + i) + 1) := by convert haddr using 1; omega
  apply WP.exists_execWithin
  unfold loadRate
  wram_exec [hi, h1, hn', hd']
  simp [Data.set_regs]

private def minimumAt (live viaFalse viaTrue : ℕ → Bool) (rates : ℕ → Rate)
    (current : Rate) (i : ℕ) : Rate :=
  if isEligible live viaFalse viaTrue i then current.smaller (rates i) else current

private theorem minimumStep_spec {w i : ℕ} (x : Data 17) (p q : Rate)
    (hi : x.regs 6 = i) (h1 : x.regs 12 = 1) (hp : x.regs 0 = p.num ∧ x.regs 1 = p.den)
    (hfit₀ : Fits w (x.regs 8 + i)) (hfit₁ : Fits w (x.regs 9 + i))
    (hfit₂ : Fits w (x.regs 10 + i)) (haddr : Fits w (x.regs 11 + 2 * i + 1))
    (hincr : Fits w (i + 1))
    (live viaFalse viaTrue : ℕ → Bool)
    (h₀ : x.mem (x.regs 8 + i) = asWord (live i))
    (h₁ : x.mem (x.regs 9 + i) = asWord (viaFalse i))
    (h₂ : x.mem (x.regs 10 + i) = asWord (viaTrue i))
    (hn : x.mem (x.regs 11 + 2 * i) = q.num)
    (hd : x.mem (x.regs 11 + 2 * i + 1) = q.den)
    (hleft : Fits w (p.num * q.den)) (hright : Fits w (q.num * p.den)) :
    let out := if isEligible live viaFalse viaTrue i then p.smaller q else p
    ∃ y, ExecWithin w minimumStep x y 20 ∧ y.mem = x.mem ∧
      y.regs 6 = i + 1 ∧ y.regs 0 = out.num ∧ y.regs 1 = out.den := by
  dsimp only
  have hFit1 := hincr.of_le (by omega : 1 ≤ i + 1)
  obtain ⟨s, hs, hmem, hflag⟩ := scanEligible_spec x hi hfit₀ hfit₁ hfit₂ hFit1
    live viaFalse viaTrue h₀ h₁ h₂
  let select : Code .standard 17 :=
    .branch (.eq 14 12) (.seq loadRate (Rate.smallerCode.rename smallBank)) (.op (.copy 0 0))
  let out := if isEligible live viaFalse viaTrue i then p.smaller q else p
  have hs12 : s.regs 12 = 1 := by regs_frame
  have hs0 : s.regs 0 = p.num := hs.regs_eq (by decide) |>.trans hp.1
  have hs1 : s.regs 1 = p.den := hs.regs_eq (by decide) |>.trans hp.2
  have hyes : (Cond.eq (14 : Fin 17) 12).Holds s ↔ isEligible live viaFalse viaTrue i = true := by
    change s.regs 14 = s.regs 12 ↔ _
    rw [hflag, hs12]
    cases isEligible live viaFalse viaTrue i <;> decide
  have hselect : ∃ y, ExecWithin w select s y 11 ∧ y.mem = s.mem ∧
      y.regs 0 = out.num ∧ y.regs 1 = out.den := by
    by_cases h : isEligible live viaFalse viaTrue i = true
    · have hrateBase : s.regs 11 = x.regs 11 := by regs_frame
      obtain ⟨loaded, hload, hlmem, hl2, hl3⟩ := loadRate_spec q s (by regs_frame) hs12
        (by rwa [hrateBase]) (by rwa [hrateBase, hmem]) (by rwa [hrateBase, hmem])
      let sub := loaded.comap smallBank
      have hinj : Function.Injective smallBank := Fin.castLE_injective _
      obtain ⟨u, hu, hum, h0, h1⟩ := Rate.smallerCode_spec p q sub
        (by change loaded.regs 0 = _; regs_frame)
        (by change loaded.regs 1 = _; regs_frame) hl2 hl3 hleft hright
      let y := u.extend smallBank loaded
      refine ⟨y, ExecWithin.branch_pos (hyes.mpr h) (hload.seq (hu.rename hinj)), ?_, ?_, ?_⟩
      · exact hum.trans hlmem
      · simpa only [y, Data.extend_regs_of_eq hinj _ _ 0 0 rfl, out, ite_eq_left h] using h0
      · simpa only [y, Data.extend_regs_of_eq hinj _ _ 1 1 rfl, out, ite_eq_left h] using h1
    · refine ⟨s, (ExecWithin.branch_neg (fun hh => h (hyes.mp hh))
        ExecWithin.copy_self).mono (by decide), rfl, ?_, ?_⟩
      · simpa only [out, ite_eq_right h] using hs0
      · simpa only [out, ite_eq_right h] using hs1
  obtain ⟨r, hr, hrmem, hr0, hr1⟩ := hselect
  have hr6 : r.regs 6 = i := by regs_frame
  have hr12 : r.regs 12 = 1 := by regs_frame
  have hinc : ExecWithin w (.op (.bin .add 6 6 12)) r (r.set 6 (i + 1)) 1 := by
    have hh : Fits w (BinOp.add.eval (r.regs 6) (r.regs 12)) := by
      simpa only [BinOp.eval, hr6, hr12] using hincr
    simpa only [BinOp.eval, hr6, hr12] using
      (ExecWithin.bin (d := (6 : Fin 17)) (i := 6) (j := 12) (x := r) hh)
  refine ⟨r.set 6 (i + 1), hs.seq (hr.seq hinc), hrmem.trans hmem, ?_, ?_, ?_⟩
  · simp [Data.set_regs]
  · simpa [Data.set_regs] using hr0
  · simpa [Data.set_regs] using hr1

/-- Minimum over source rates with a live state and at least one edge to the destination. -/
def minimumLiveRate (states : ℕ) (live viaFalse viaTrue : ℕ → Bool) (rates : ℕ → Rate) : Rate :=
  (List.range states).foldl (minimumAt live viaFalse viaTrue rates) Rate.one

/-- The scan traverses the state indices in their ordinary finite order. -/
theorem minimumLiveRate_finRange (n : ℕ) (live viaFalse viaTrue : ℕ → Bool) (rates : ℕ → Rate) :
    minimumLiveRate n live viaFalse viaTrue rates =
      (List.finRange n).foldl
        (fun p i => if live i.val && (viaFalse i.val || viaTrue i.val) then
          p.smaller (rates i.val) else p) Rate.one := by
  rw [minimumLiveRate, ← List.map_coe_finRange_eq_range, List.foldl_map]
  rfl

private theorem minimumLiveRate_next (states : ℕ) (live viaFalse viaTrue : ℕ → Bool)
    (rates : ℕ → Rate) :
    minimumLiveRate (states + 1) live viaFalse viaTrue rates =
      minimumAt live viaFalse viaTrue rates (minimumLiveRate states live viaFalse viaTrue rates)
        states := by
  simp only [minimumLiveRate, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The scan chooses one supplied rate or the initial rate one, so component bounds persist. -/
theorem minimumLiveRate_components_le (states : ℕ) (live viaFalse viaTrue : ℕ → Bool)
    (rates : ℕ → Rate) {bound : ℕ} (h1 : 1 ≤ bound)
    (hrates : ∀ i < states, (rates i).num ≤ bound ∧ (rates i).den ≤ bound) :
    (minimumLiveRate states live viaFalse viaTrue rates).num ≤ bound ∧
      (minimumLiveRate states live viaFalse viaTrue rates).den ≤ bound := by
  induction states with
  | zero => exact ⟨h1, h1⟩
  | succ states ih =>
    rw [minimumLiveRate_next]
    have h := ih (fun i hi => hrates i (Nat.lt_succ_of_lt hi))
    unfold minimumAt
    split
    · unfold Rate.smaller
      split
      · exact h
      · exact hrates states (Nat.lt_succ_self _)
    · exact h

private def minimumInit : Code .standard 17 :=
  let num : Fin 17 := 0
  let den : Fin 17 := 1
  let index : Fin 17 := 6
  let one : Fin 17 := 12
  ram[ num ← #1; den ← #1; index ← #0; one ← #1 ]

/-- Scan the live-state row and the two incoming transition columns to compute the minimum.
The accumulated rate is in registers 0 and 1, the state count is in register 7, and the bases
of the three Boolean arrays and the rate table are in registers 8 through 11. -/
def minimumRateCode : Code .standard 17 :=
  .seq minimumInit (.loop (.lt 6 7) minimumStep)

/-- The scan returns the exact unreduced minimum and leaves the input tables unchanged. -/
theorem minimumRateCode_spec {w n bound : ℕ} (x : Data 17)
    (hcount : x.regs 7 = n) (h1 : Fits w 1) (hn : Fits w n)
    (hfit₀ : Fits w (x.regs 8 + n)) (hfit₁ : Fits w (x.regs 9 + n))
    (hfit₂ : Fits w (x.regs 10 + n)) (hfitR : Fits w (x.regs 11 + 2 * n))
    (live viaFalse viaTrue : ℕ → Bool) (rates : ℕ → Rate)
    (h₀ : ∀ i < n, x.mem (x.regs 8 + i) = if live i then 1 else 0)
    (h₁ : ∀ i < n, x.mem (x.regs 9 + i) = if viaFalse i then 1 else 0)
    (h₂ : ∀ i < n, x.mem (x.regs 10 + i) = if viaTrue i then 1 else 0)
    (hnumbers : ∀ i < n, x.mem (x.regs 11 + 2 * i) = (rates i).num)
    (hdenoms : ∀ i < n, x.mem (x.regs 11 + 2 * i + 1) = (rates i).den)
    (hbound : 1 ≤ bound) (hproducts : Fits w (bound * bound))
    (hrates : ∀ i < n, (rates i).num ≤ bound ∧ (rates i).den ≤ bound) :
    ∃ y, ExecWithin w minimumRateCode x y (22 * n + 6) ∧ y.mem = x.mem ∧
      y.regs 0 = (minimumLiveRate n live viaFalse viaTrue rates).num ∧
      y.regs 1 = (minimumLiveRate n live viaFalse viaTrue rates).den := by
  let acc (i : ℕ) := minimumLiveRate i live viaFalse viaTrue rates
  let P (i : ℕ) (y : Data 17) :=
    y.regs 0 = (acc i).num ∧ y.regs 1 = (acc i).den ∧
    y.regs 7 = n ∧ y.regs 12 = 1 ∧ y.mem = x.mem ∧
    y.regs 8 = x.regs 8 ∧ y.regs 9 = x.regs 9 ∧ y.regs 10 = x.regs 10 ∧ y.regs 11 = x.regs 11
  let start := (((x.set 0 1).set 1 1).set 6 0).set 12 1
  have hstart : P (start.regs 6) start := by
    simp [P, start, Data.set_regs, acc, minimumLiveRate, hcount, Rate.one]
  have hloop (y : Data 17) (hy : P (y.regs 6) y) (hi : y.regs 6 < n) :
      ∃ z, ExecWithin w minimumStep y z 20 ∧ P (y.regs 6 + 1) z ∧
        z.regs 6 = y.regs 6 + 1 := by
    obtain ⟨hy0, hy1, hy7, hy12, hymem, hy8, hy9, hy10, hy11⟩ := hy
    let i := y.regs 6
    have hc := minimumLiveRate_components_le i live viaFalse viaTrue rates hbound
      (fun j hj => hrates j (hj.trans hi))
    have hr := hrates i hi
    have hleft := hproducts.of_le (Nat.mul_le_mul hc.1 hr.2)
    have hright := hproducts.of_le (Nat.mul_le_mul hr.1 hc.2)
    obtain ⟨z, he, hm, hz, h0, h1⟩ := minimumStep_spec y (acc i) (rates i) rfl hy12 ⟨hy0, hy1⟩
      (by rw [hy8]; exact hfit₀.of_le (by omega)) (by rw [hy9]; exact hfit₁.of_le (by omega))
      (by rw [hy10]; exact hfit₂.of_le (by omega)) (by rw [hy11]; exact hfitR.of_le (by omega))
      (hn.of_le hi) live viaFalse viaTrue
      (by simpa only [hy8, hymem, i, asWord] using h₀ i hi)
      (by simpa only [hy9, hymem, i, asWord] using h₁ i hi)
      (by simpa only [hy10, hymem, i, asWord] using h₂ i hi)
      (by simpa only [hy11, hymem] using hnumbers i hi)
      (by simpa only [hy11, hymem] using hdenoms i hi) hleft hright
    have heq : acc (i + 1) = if isEligible live viaFalse viaTrue i
        then (acc i).smaller (rates i) else acc i :=
      minimumLiveRate_next i live viaFalse viaTrue rates
    refine ⟨z, he, ⟨heq ▸ ?_, heq ▸ ?_, by regs_frame, by regs_frame, hm.trans hymem,
      by regs_frame, by regs_frame, by regs_frame, by regs_frame⟩, hz⟩
    · exact h0
    · exact h1
  obtain ⟨y, hy, hyP, _⟩ := ExecWithin.loop_count P (fun z hz => hz.2.2.1) hloop
    (by simp [start, Data.set_regs]) hstart
  have hinit : ExecWithin w minimumInit x start 4 := by
    unfold minimumInit
    wram_exec [start]
  have hh : ExecWithin w minimumRateCode x y (22 * n + 6) := by
    refine (hinit.seq hy).mono ?_
    simp only [start, Data.set_regs, Function.update_of_ne (by decide : (6 : Fin 17) ≠ 12),
      Function.update_self, Nat.sub_zero]
    omega
  exact ⟨y, hh, hyP.2.2.2.2.1, hyP.1, hyP.2.1⟩

end Cslib.Complexity.SharpNFA
