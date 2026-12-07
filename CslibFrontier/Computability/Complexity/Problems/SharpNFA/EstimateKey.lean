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

/-- Appending a digit below a base keeps a strict order of the leading parts. -/
private theorem mul_add_lt_mul_add {a c d e base : ℕ} (h : a < c) (hd : d < base) :
    a * base + d < c * base + e :=
  calc
    _ < (a + 1) * base := by rw [Nat.add_one_mul]; omega
    _ ≤ c * base := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

/-- The order key and both fraction digits use at most five base digits. -/
theorem packedEstimate_lt {base num den : ℕ} (hn : num < base) (hd : den < base) :
    packedEstimate base num den < base ^ 5 := by
  have hb : 0 < base := Nat.zero_le _ |>.trans_lt hn
  have htop : base ^ 2 * den / num < base ^ 3 :=
    (Nat.div_le_self _ _).trans_lt (Nat.mul_lt_mul_of_pos_left hd (by positivity))
  exact (mul_add_lt_mul_add (e := 0) (mul_add_lt_mul_add (e := 0) htop hd) hn).trans_eq (by ring)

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
    exact_mod_cast (div_lt_div_iff₀ (by positivity) (by positivity)).mp hlt
  exact mul_add_lt_mul_add (mul_add_lt_mul_add (floor_scaled_lt_of_fraction_lt ha hc
    (show a * c ≤ base ^ 2 from pow_two base ▸ Nat.mul_le_mul hab.le hcb.le) hmul) hbb) hab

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
  have hb : 1 ≤ base := Nat.zero_le _ |>.trans_lt hn
  have hpack := packedEstimate_lt hn hd
  have hsquare : base * base ≤ base ^ 5 := pow_two base ▸ Nat.pow_le_pow_right hb (by decide)
  have hprod : base * base * den ≤ base ^ 5 := (Nat.mul_le_mul_left _ hd.le).trans
    (by rw [← pow_two, ← pow_succ]; exact Nat.pow_le_pow_right hb (by decide))
  have hmid : base * base * den / num * base + den ≤
      (base * base * den / num * base + den) * base := Nat.le_mul_of_pos_right _ hb
  simp only [packedEstimate, pow_two] at hpack
  apply WP.exists_execWithin
  unfold packEstimateCode
  wram_exec [hbase, hnum, hden, hsquare, hprod, hmid, hpack]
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
    obtain ⟨hn, hd⟩ := h p rfl
    simpa only [estimateKey, Option.map_some, Option.getD_some, estimateValue, Rate.value,
      inv_div] using decode_packedEstimate hn hd

private theorem estimateKey_lt {base : ℕ} (p : Option Rate) (hb : 0 < base)
    (h : ∀ rate ∈ p, rate.num < base ∧ rate.den < base) : estimateKey base p < base ^ 5 := by
  cases p with
  | none => simpa [estimateKey] using pow_pos hb 5
  | some p =>
    obtain ⟨hn, hd⟩ := h p rfl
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
  · refine le_of_not_gt fun hlt => (not_lt_of_ge h) (packedEstimate_order b.num_pos a.num_pos
      (hb b rfl).1 (hb b rfl).2 (ha a rfl).1 ?_)
    simpa only [estimateValue, Option.map_some, Option.getD_some, Rate.value, inv_div] using hlt

/-- A map that is monotone on the entries of a list commutes with sorting. -/
private theorem map_mergeSort_of_monotoneOn {α β : Type} [LinearOrder α] [LinearOrder β]
    (f : α → β) (l : List α) (hf : ∀ a ∈ l, ∀ b ∈ l, a ≤ b → f a ≤ f b) :
    (l.mergeSort fun a b => decide (a ≤ b)).map f =
      (l.map f).mergeSort fun a b => decide (a ≤ b) := by
  refine (((List.mergeSort_perm l _).map f).trans (List.mergeSort_perm _ _).symm).eq_of_pairwise'
    ?_ (List.pairwise_mergeSort' (· ≤ ·) _)
  rw [List.pairwise_map]
  exact (List.pairwise_mergeSort' (· ≤ ·) l).imp_of_mem fun ha hb =>
    hf _ (List.mem_mergeSort.mp ha) _ (List.mem_mergeSort.mp hb)

/-- Decode the radix median to the exact rational median of the completed or aborted cores. -/
theorem radixMedian_decode_spec {w inputBase keyWidth : ℕ} (rates : List (Option Rate))
    (x : Data 16) (hne : 0 < rates.length)
    (hn : x.regs len = rates.length) (hsrc : x.regs src = inputBase)
    (hdst : x.regs dst = inputBase + rates.length) (hbits : x.regs bits = 5 * keyWidth)
    (hmem : Block.HoldsList inputBase (rates.map (estimateKey (2 ^ keyWidth))) x.mem)
    (hrates : ∀ p ∈ rates, ∀ rate ∈ p, rate.num < 2 ^ keyWidth ∧ rate.den < 2 ^ keyWidth)
    (hkeysFit : Fits w (2 ^ (5 * keyWidth))) (haddr : Fits w (inputBase + 2 * rates.length))
    (hbitFit : Fits w (5 * keyWidth)) (h2 : Fits w 2) :
    ∃ y, ExecWithin w Cslib.Algorithms.WordRAM.RadixSort.medianCode x y
        (Cslib.Algorithms.WordRAM.RadixSort.timeBound rates.length (5 * keyWidth) + 4) ∧
      decodeEstimate (2 ^ keyWidth) (y.regs value) =
        ((rates.map estimateValue).mergeSort
          (fun a b => decide (a ≤ b)))[rates.length / 2]?.getD 0 ∧
      Modifies (Block.mk inputBase (2 * rates.length)).footprint x.mem y.mem := by
  let keys := rates.map (estimateKey (2 ^ keyWidth))
  have hlen : keys.length = rates.length := List.length_map _
  have hk (v : ℕ) (hv : v ∈ keys) : v < 2 ^ (5 * keyWidth) := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    simpa only [← pow_mul, Nat.mul_comm keyWidth 5] using
      estimateKey_lt p (by positivity) (hrates _ hp)
  obtain ⟨y, he, hmed, frame⟩ := Cslib.Algorithms.WordRAM.RadixSort.medianCode_spec
    (base := inputBase) (keyBits := 5 * keyWidth) keys x (hlen ▸ hne) (hn.trans hlen.symm) hsrc
    (hlen ▸ hdst) hbits hmem hk (fun v hv => hkeysFit.of_le (hk v hv).le) (hlen ▸ haddr) hbitFit h2
  have hsorted : (keys.mergeSort fun a b => decide (a ≤ b)).map (decodeEstimate (2 ^ keyWidth)) =
      (rates.map estimateValue).mergeSort fun a b => decide (a ≤ b) := by
    rw [map_mergeSort_of_monotoneOn, List.map_map]
    · exact congrArg (List.mergeSort · _) <| List.map_congr_left fun p hp =>
        decode_estimateKey p (hrates p hp)
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
      rw [decode_estimateKey a (hrates a ha), decode_estimateKey b (hrates b hb)]
      exact estimateValue_le_of_key_le a b (hrates a ha) (hrates b hb) huv
  rw [hlen] at he hmed frame
  refine ⟨y, he, ?_, frame⟩
  rw [hmed, ← hsorted, List.getElem?_map]
  cases (keys.mergeSort fun a b => decide (a ≤ b))[rates.length / 2]? <;> simp [decodeEstimate]

end Cslib.Complexity.SharpNFA
