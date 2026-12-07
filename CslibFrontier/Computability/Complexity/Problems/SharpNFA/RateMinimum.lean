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

private theorem scanEligible_spec {w i : ℕ} (x : Data 17)
    (hi : x.regs 6 = i)
    (hf₀ : Fits w (x.regs 8 + i)) (hf₁ : Fits w (x.regs 9 + i))
    (hf₂ : Fits w (x.regs 10 + i)) (h1 : Fits w 1)
    (live viaFalse viaTrue : ℕ → Bool)
    (h₀ : x.mem (x.regs 8 + i) = if live i then 1 else 0)
    (h₁ : x.mem (x.regs 9 + i) = if viaFalse i then 1 else 0)
    (h₂ : x.mem (x.regs 10 + i) = if viaTrue i then 1 else 0) :
    ∃ y, ExecWithin w scanEligible x y 8 ∧ y.mem = x.mem ∧
      y.regs 14 = if isEligible live viaFalse viaTrue i then 1 else 0 := by
  have hw (b : Bool) : Fits w (if b then 1 else 0) := h1.of_le (by cases b <;> decide)
  have he (a b : Bool) :
      (if a then 1 else 0) ||| (if b then 1 else 0) = if (a || b) then 1 else 0 := by
    cases a <;> cases b <;> rfl
  have ha (a b : Bool) :
      (if a then 1 else 0) &&& (if b then 1 else 0) = if (a && b) then 1 else 0 := by
    cases a <;> cases b <;> rfl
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
  rw [Nat.two_mul] at haddr hn hd
  apply WP.exists_execWithin
  unfold loadRate
  wram_exec [hi, h1, hn, hd]
  simp [Data.set_regs]

private def minimumAt (live viaFalse viaTrue : ℕ → Bool) (rates : ℕ → Rate)
    (current : Rate) (i : ℕ) : Rate :=
  if isEligible live viaFalse viaTrue i then current.smaller (rates i) else current

private theorem minimumStep_spec {w i : ℕ} (x : Data 17) (p : Rate)
    (hi : x.regs 6 = i) (h1 : x.regs 12 = 1) (hp : x.regs 0 = p.num ∧ x.regs 1 = p.den)
    (hfit₀ : Fits w (x.regs 8 + i)) (hfit₁ : Fits w (x.regs 9 + i))
    (hfit₂ : Fits w (x.regs 10 + i)) (haddr : Fits w (x.regs 11 + 2 * i + 1))
    (hincr : Fits w (i + 1))
    (live viaFalse viaTrue : ℕ → Bool) (rates : ℕ → Rate)
    (h₀ : x.mem (x.regs 8 + i) = if live i then 1 else 0)
    (h₁ : x.mem (x.regs 9 + i) = if viaFalse i then 1 else 0)
    (h₂ : x.mem (x.regs 10 + i) = if viaTrue i then 1 else 0)
    (hn : x.mem (x.regs 11 + 2 * i) = (rates i).num)
    (hd : x.mem (x.regs 11 + 2 * i + 1) = (rates i).den)
    (hleft : Fits w (p.num * (rates i).den)) (hright : Fits w ((rates i).num * p.den)) :
    ∃ y, ExecWithin w minimumStep x y 20 ∧ y.mem = x.mem ∧ y.regs 6 = i + 1 ∧
      y.regs 0 = (minimumAt live viaFalse viaTrue rates p i).num ∧
      y.regs 1 = (minimumAt live viaFalse viaTrue rates p i).den := by
  have hbit : Fits w 1 := hincr.of_le (by omega)
  apply WP.exists_execWithin
  unfold minimumStep minimumAt
  wram_call (scanEligible_spec x hi hfit₀ hfit₁ hfit₂ hbit live viaFalse viaTrue h₀ h₁ h₂)
    with s ⟨hmem, hflag⟩
  have hs0 : s.regs 0 = p.num := by regs_frame
  have hs1 : s.regs 1 = p.den := by regs_frame
  have hs6 : s.regs 6 = i := by regs_frame
  have hs11 : s.regs 11 = x.regs 11 := by regs_frame
  have hs12 : s.regs 12 = 1 := by regs_frame
  cases he : isEligible live viaFalse viaTrue i <;>
    simp only [he, Bool.false_eq_true, ite_false, ite_true] at hflag ⊢ <;>
    wram_exec [hflag, hs0, hs6, hs12]
  · simp [hmem, hs1]
  · wram_call (loadRate_spec (w := w) (rates i) s) [hs6, hs11, hs12, hmem, haddr, hn, hd]
      with l ⟨hlmem, hl2, hl3⟩
    wram_call (Rate.smallerCode_spec (w := w) p (rates i) _) renamed (Fin.castLE_injective _)
      [hl2, hl3, hleft, hright] with u ⟨⟨hum, hu0, hu1⟩, -⟩
    have hu6 : u.regs 6 = i := by regs_frame
    have hu12 : u.regs 12 = 1 := by regs_frame
    wram_exec [hu6, hu12]
    simpa [hum, hlmem, hmem] using And.intro hu0 hu1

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
    have h := ih fun i hi => hrates i (Nat.lt_succ_of_lt hi)
    rw [minimumLiveRate_next, minimumAt, Rate.smaller]
    split_ifs
    exacts [h, hrates states states.lt_succ_self, h]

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
    (hcount : x.regs 7 = n) (h1 : Fits w 1)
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
  have hloop (y : Data 17) (hy : P (y.regs 6) y) (hi : y.regs 6 < n) :
      ∃ z, ExecWithin w minimumStep y z 20 ∧ P (y.regs 6 + 1) z ∧
        z.regs 6 = y.regs 6 + 1 := by
    obtain ⟨hy0, hy1, hy7, hy12, hymem, hy8, hy9, hy10, hy11⟩ := hy
    simp only [← hymem, ← hy8, ← hy9, ← hy10, ← hy11]
      at h₀ h₁ h₂ hnumbers hdenoms hfit₀ hfit₁ hfit₂ hfitR
    have hc := minimumLiveRate_components_le (y.regs 6) live viaFalse viaTrue rates hbound
      (fun j hj => hrates j (hj.trans hi))
    have hr := hrates _ hi
    obtain ⟨z, he, hm, hz, h0, h1⟩ := minimumStep_spec y (acc (y.regs 6)) rfl hy12 ⟨hy0, hy1⟩
      (hfit₀.of_le (by omega)) (hfit₁.of_le (by omega)) (hfit₂.of_le (by omega))
      (hfitR.of_le (by omega)) (hfit₀.of_le (by omega)) live viaFalse viaTrue rates (h₀ _ hi)
      (h₁ _ hi) (h₂ _ hi) (hnumbers _ hi) (hdenoms _ hi)
      (hproducts.of_le (Nat.mul_le_mul hc.1 hr.2)) (hproducts.of_le (Nat.mul_le_mul hr.1 hc.2))
    rw [← minimumLiveRate_next] at h0 h1
    exact ⟨z, he, ⟨h0, h1, by regs_frame, by regs_frame, hm.trans hymem,
      by regs_frame, by regs_frame, by regs_frame, by regs_frame⟩, hz⟩
  apply WP.exists_execWithin
  unfold minimumRateCode minimumInit
  wram_exec
  wram_call (ExecWithin.loop_count (N := n) P (fun z hz => hz.2.2.1) hloop (by wram_simp; omega)
    (by simp [P, acc, minimumLiveRate, hcount, Rate.one])) with y ⟨hyP, -⟩
  wram_simp
  exact ⟨by omega, hyP.2.2.2.2.1, hyP.1, hyP.2.1⟩

end Cslib.Complexity.SharpNFA
