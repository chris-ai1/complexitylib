/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Rate
public import CslibFrontier.Algorithms.WordRAM.RadixSort.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import Mathlib.Tactic.Ring

/-!
# Exact radix keys for the outer #NFA median

Each successful core estimate is an unreduced reciprocal of a sampling rate. The integer
part of its scaled value determines its strict order, and the original numerator and
denominator retained in the low digits allow exact decoding. A radix pass count therefore
depends on the bounds on the two rate components.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA

/-- Put the scaled order key above the original denominator and numerator. All digits below
the order key have base `base`. A successful estimate is the reciprocal of its sampling rate. -/
def packedEstimate (base num den : ℕ) : ℕ :=
  (base ^ 2 * den / num * base + den) * base + num

/-- Read the original unreduced fraction. Code zero represents the estimate zero. -/
def decodeEstimate (base word : ℕ) : ℚ :=
  ((word / base % base : ℕ) : ℚ) / (word % base : ℕ)

/-- Packing retains the exact rational estimate. -/
theorem decode_packedEstimate {base num den : ℕ} (hn : num < base) (hd : den < base) :
    decodeEstimate base (packedEstimate base num den) = (den : ℚ) / num := by
  have hb : 0 < base := Nat.zero_le _ |>.trans_lt hn
  have hu : packedEstimate base num den % base = num := by
    simp [packedEstimate, Nat.mod_eq_of_lt hn]
  have hv : packedEstimate base num den / base % base = den := by
    rw [packedEstimate, Nat.mul_comm (_ + den) base, Nat.mul_add_div hb, Nat.div_eq_of_lt hn,
      Nat.add_zero]
    simp [Nat.mod_eq_of_lt hd]
  rw [decodeEstimate, hu, hv]

/-- The order key and both fraction digits use at most five base digits. -/
theorem packedEstimate_lt {base num den : ℕ} (hn : num < base) (hd : den < base) :
    packedEstimate base num den < base ^ 5 := by
  have hb : 0 < base := Nat.zero_le _ |>.trans_lt hn
  have htop : base ^ 2 * den / num < base ^ 3 :=
    (Nat.div_le_self _ _).trans_lt (by
      rw [pow_succ]
      exact Nat.mul_lt_mul_of_pos_left hd (by positivity))
  have hmid : base ^ 2 * den / num * base + den < base ^ 4 := by
    calc
      _ < (base ^ 2 * den / num + 1) * base := by simp only [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt htop)
  calc
    _ < (base ^ 2 * den / num * base + den + 1) * base := by
      simp only [packedEstimate, Nat.add_mul, Nat.one_mul]
      omega
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hmid)

/-- Scaling by a number larger than the product of two denominators separates the integer keys. -/
private theorem floor_scaled_lt_of_fraction_lt {num₁ den₁ num₂ den₂ scale : ℕ}
    (hd₁ : 0 < den₁) (hd₂ : 0 < den₂) (hscale : den₁ * den₂ ≤ scale)
    (hlt : num₁ * den₂ < num₂ * den₁) :
    scale * num₁ / den₁ < scale * num₂ / den₂ := by
  apply Nat.succ_le_iff.mp
  apply (Nat.le_div_iff_mul_le hd₂).mpr
  apply Nat.le_of_mul_le_mul_right _ hd₁
  calc
    (scale * num₁ / den₁ + 1) * den₂ * den₁ =
        (scale * num₁ / den₁ * den₁) * den₂ + den₁ * den₂ := by ring
    _ ≤ (scale * num₁) * den₂ + scale :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) hscale
    _ = scale * (num₁ * den₂ + 1) := by ring
    _ ≤ scale * (num₂ * den₁) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
    _ = scale * num₂ * den₁ := by ring

/-- Strict rational order implies strict key order, even for unreduced fractions. -/
theorem packedEstimate_order {base a b c d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hab : a < base) (hbb : b < base)
    (hcb : c < base) (hlt : (b : ℚ) / a < (d : ℚ) / c) :
    packedEstimate base a b < packedEstimate base c d := by
  have hmul : b * c < d * a := by
    have hh := (div_lt_div_iff₀ (by exact_mod_cast ha : (0 : ℚ) < a)
      (by exact_mod_cast hc : (0 : ℚ) < c)).mp hlt
    exact_mod_cast hh
  have htop := floor_scaled_lt_of_fraction_lt ha hc
    (show a * c ≤ base ^ 2 from by rw [pow_two]; exact Nat.mul_le_mul hab.le hcb.le) hmul
  have hmid : base ^ 2 * b / a * base + b < base ^ 2 * d / c * base + d := by
    calc
      _ < (base ^ 2 * b / a + 1) * base := by simp only [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ base ^ 2 * d / c * base := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt htop)
      _ ≤ _ := Nat.le_add_right _ _
  unfold packedEstimate
  calc
    _ < (base ^ 2 * b / a * base + b + 1) * base := by simp only [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ (base ^ 2 * d / c * base + d) * base := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hmid)
    _ ≤ _ := Nat.le_add_right _ _

open WordRAM
open Cslib.Algorithms.WordRAM.RadixSort (src len bits dst addr value)

/-- Pack the reciprocal of the rate in registers 1 and 2 using the base in register 0.
A zero first component signals an aborted estimate, encoded by zero. The packed word is in
register 4 and memory is preserved. -/
def packEstimateCode : Code .standard 5 :=
  let keyBase : Fin 5 := 0
  let keyNum : Fin 5 := 1
  let keyDen : Fin 5 := 2
  let keyZero : Fin 5 := 3
  let keyOut : Fin 5 := 4
  .seq (ram[ keyZero ← #0 ]) (.branch (.eq keyNum keyZero) (ram[ keyOut ← keyZero ]) (ram[
    keyOut ← keyBase * keyBase;
    keyOut ← keyOut * keyDen;
    keyOut ← keyOut / keyNum;
    keyOut ← keyOut * keyBase;
    keyOut ← keyOut + keyDen;
    keyOut ← keyOut * keyBase;
    keyOut ← keyOut + keyNum ]))

/-- The nonzero path packs a bounded fraction in ten instructions. -/
theorem packEstimateCode_spec {w base num den : ℕ} (x : Data 5)
    (hbase : x.regs 0 = base) (hnum : x.regs 1 = num) (hden : x.regs 2 = den)
    (hn : num < base) (hd : den < base) (hfit : Fits w (base ^ 5)) :
    ∃ y, ExecWithin w packEstimateCode x y 10 ∧ y.mem = x.mem ∧
      y.regs 4 = if num = 0 then 0 else packedEstimate base num den := by
  let top := base ^ 2 * den / num
  have hb : 1 ≤ base := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt hn)
  have hpow (i : ℕ) (hi : i ≤ 5) : Fits w (base ^ i) := hfit.of_le (Nat.pow_le_pow_right hb hi)
  have hpack := packedEstimate_lt hn hd
  have hsmall : top * base + den ≤ packedEstimate base num den := by
    unfold packedEstimate
    change top * base + den ≤ (top * base + den) * base + num
    exact (Nat.le_mul_of_pos_right _ hb).trans (Nat.le_add_right _ _)
  have hprod : Fits w (base ^ 2 * den) := (hpow 3 (by decide)).of_le
    (by rw [pow_succ]; exact Nat.mul_le_mul_left _ hd.le)
  have htop : Fits w top := hprod.of_le (Nat.div_le_self _ _)
  have htopBase : Fits w (top * base) :=
    hfit.of_le ((Nat.le_add_right _ _).trans (hsmall.trans hpack.le))
  have htopPlus : Fits w (top * base + den) := hfit.of_le (hsmall.trans hpack.le)
  have hmidBase : Fits w ((top * base + den) * base) :=
    hfit.of_le ((Nat.le_add_right _ _).trans hpack.le)
  have hout : Fits w ((top * base + den) * base + num) := hfit.of_le hpack.le
  have hsquare := hpow 2 (by decide)
  simp only [top, pow_two] at hsquare hprod htop htopBase htopPlus hmidBase hout
  apply WP.exists_execWithin
  unfold packEstimateCode
  wram_exec [hbase, hnum, hden]
  all_goals simp [packedEstimate, pow_two, *]

/-- Encode a completed core's rate, treating an abort as the zero estimate. -/
def estimateKey (base : ℕ) (rate : Option Rate) : ℕ :=
  (rate.map fun p => packedEstimate base p.num p.den).getD 0

/-- Interpret a completed core's rate as a count. -/
def estimateValue (rate : Option Rate) : ℚ := (rate.map fun p => p.value⁻¹).getD 0

theorem decode_estimateKey {base : ℕ} (p : Option Rate)
    (h : ∀ rate ∈ p, rate.num < base ∧ rate.den < base) :
    decodeEstimate base (estimateKey base p) = estimateValue p := by
  cases p with
  | none => simp [decodeEstimate, estimateKey, estimateValue]
  | some p =>
    obtain ⟨hn, hd⟩ := h p (by simp)
    simpa only [estimateKey, Option.map_some, Option.getD_some, estimateValue, Rate.value,
      inv_div] using decode_packedEstimate hn hd

private theorem estimateKey_lt {base : ℕ} (p : Option Rate) (hb : 0 < base)
    (h : ∀ rate ∈ p, rate.num < base ∧ rate.den < base) : estimateKey base p < base ^ 5 := by
  cases p with
  | none => simpa [estimateKey] using pow_pos hb 5
  | some p =>
    obtain ⟨hn, hd⟩ := h p (by simp)
    exact packedEstimate_lt hn hd

private theorem estimateValue_le_of_key_le {base : ℕ} (a b : Option Rate)
    (ha : ∀ rate ∈ a, rate.num < base ∧ rate.den < base)
    (hb : ∀ rate ∈ b, rate.num < base ∧ rate.den < base)
    (h : estimateKey base a ≤ estimateKey base b) : estimateValue a ≤ estimateValue b := by
  rcases a with _ | a <;> rcases b with _ | b
  · exact le_rfl
  · exact inv_nonneg.mpr b.value_pos.le
  · simp only [estimateKey, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
      packedEstimate] at h
    have hp := a.num_pos
    omega
  · by_contra hn
    have hh : (b.den : ℚ) / b.num < (a.den : ℚ) / a.num := by
      simpa only [estimateValue, Option.map_some, Option.getD_some, Rate.value, inv_div] using
        lt_of_not_ge hn
    have ha' := ha a (by simp)
    have hb' := hb b (by simp)
    exact (not_lt_of_ge h) (packedEstimate_order b.num_pos a.num_pos hb'.1 hb'.2 ha'.1 hh)

private theorem sorted_decode_eq_mergeSort
    {base : ℕ} (rates : List (Option Rate)) (sorted : List ℕ)
    (hperm : sorted.Perm (rates.map (estimateKey base))) (hord : sorted.Pairwise (· ≤ ·))
    (hrates : ∀ p ∈ rates, ∀ rate ∈ p, rate.num < base ∧ rate.den < base) :
    sorted.map (decodeEstimate base) =
      (rates.map estimateValue).mergeSort (fun a b => decide (a ≤ b)) := by
  have he : (rates.map (estimateKey base)).map (decodeEstimate base) = rates.map estimateValue := by
    rw [List.map_map]
    exact List.map_congr_left fun p hp => decode_estimateKey p (hrates _ hp)
  have hp : (sorted.map (decodeEstimate base)).Perm (rates.map estimateValue) := by
    rw [← he]
    exact hperm.map _
  have hs : (sorted.map (decodeEstimate base)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hord
    intro x y hx hy hxy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hx)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hy)
    rw [decode_estimateKey a (hrates a ha), decode_estimateKey b (hrates b hb)]
    exact estimateValue_le_of_key_le a b (hrates a ha) (hrates b hb) hxy
  exact (hp.trans (List.mergeSort_perm _ _).symm).eq_of_pairwise' hs
    (List.pairwise_mergeSort' (· ≤ ·) _)

/-- Sort the packed keys in place across the two radix buffers and return their upper median in
register 10. The argument list is nonempty, as it is for every amplified estimator. -/
def estimateMedianCode : Code .standard 16 :=
  let divisor : Fin 16 := 14
  ram[ ⟪Cslib.Algorithms.WordRAM.RadixSort.code⟫; divisor ← #2;
    addr ← len / divisor; addr ← src + addr; value ← *addr ]

/-- Decode the radix median to the exact rational median of the completed or aborted cores. -/
theorem estimateMedianCode_spec {w inputBase keyWidth : ℕ} (rates : List (Option Rate))
    (x : Data 16) (hne : 0 < rates.length)
    (hn : x.regs len = rates.length) (hsrc : x.regs src = inputBase)
    (hdst : x.regs dst = inputBase + rates.length) (hbits : x.regs bits = 5 * keyWidth)
    (hmem : Block.HoldsList inputBase (rates.map (estimateKey (2 ^ keyWidth))) x.mem)
    (hrates : ∀ p ∈ rates, ∀ rate ∈ p, rate.num < 2 ^ keyWidth ∧ rate.den < 2 ^ keyWidth)
    (hkeysFit : Fits w (2 ^ (5 * keyWidth))) (haddr : Fits w (inputBase + 2 * rates.length))
    (hbitFit : Fits w (5 * keyWidth)) (h2 : Fits w 2) :
    ∃ y, ExecWithin w estimateMedianCode x y
        (Cslib.Algorithms.WordRAM.RadixSort.timeBound rates.length (5 * keyWidth) + 4) ∧
      decodeEstimate (2 ^ keyWidth) (y.regs value) =
        ((rates.map estimateValue).mergeSort
          (fun a b => decide (a ≤ b)))[rates.length / 2]?.getD 0 ∧
      Modifies (Block.mk inputBase (2 * rates.length)).footprint x.mem y.mem := by
  let base := 2 ^ keyWidth
  let keys := rates.map (estimateKey base)
  have hlen : keys.length = rates.length := List.length_map _
  have hk (v : ℕ) (hv : v ∈ keys) : v < 2 ^ (5 * keyWidth) := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    have h := estimateKey_lt p (show 0 < base by positivity) (hrates _ hp)
    simpa only [base, ← pow_mul, Nat.mul_comm keyWidth 5] using h
  obtain ⟨z, he, hsorted, hperm, hord, hzbase, frame⟩ := Cslib.Algorithms.WordRAM.RadixSort.exec
    (base := inputBase) (keyBits := 5 * keyWidth) keys x (hn.trans hlen.symm) hsrc
    (by simpa only [hlen] using hdst) hbits hmem hk (fun v hv => hkeysFit.of_le (hk v hv).le)
    (by simpa only [hlen] using haddr) hbitFit h2
  let sorted := Cslib.Algorithms.WordRAM.RadixSort.passes (5 * keyWidth) keys
  have hlen' : sorted.length = rates.length := hperm.length_eq.trans hlen
  have hzlen : z.regs len = rates.length := (he.regs_eq (i := len) (by decide)).trans hn
  let mid := rates.length / 2
  have hm : mid < sorted.length := hlen'.symm ▸ Nat.div_lt_self hne (by decide)
  have hm' : Fits w mid := haddr.of_le (by dsimp only [mid]; omega)
  have hadd : Fits w (z.regs src + mid) := haddr.of_le (by
    rcases hzbase with heq | heq
    · rw [heq]
      omega
    · rw [heq, hlen]
      omega)
  have hread : z.mem (z.regs src + mid) = sorted[mid] := hsorted ⟨mid, hm⟩
  have hv : Fits w sorted[mid] := hkeysFit.of_le (hk _ (hperm.mem_iff.mp (List.getElem_mem hm))).le
  let next := (((z.set 14 2).set addr mid).set addr (z.regs src + mid)).set value sorted[mid]
  have hfinish : ExecWithin w (let divisor : Fin 16 := 14; ram[
      divisor ← #2; addr ← len / divisor; addr ← src + addr; value ← *addr ]) z next 4 := by
    dsimp only
    wram_exec [hzlen, mid, hread, next]
  refine ⟨next, ?_, ?_, by simpa only [next, Data.set_mem, hlen] using frame⟩
  · simpa only [estimateMedianCode, hlen] using he.seq hfinish
  · change decodeEstimate base sorted[mid] = _
    rw [← sorted_decode_eq_mergeSort rates sorted hperm hord hrates,
      List.getElem?_map, List.getElem?_eq_getElem hm]
    rfl

end Cslib.Complexity.SharpNFA
