/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.EstimateKey
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Sampler
import CslibFrontier.Foundations.Data.Nat.Clog
import Mathlib.Data.Nat.Sqrt

/-!
# Key width and median cost for cubic #NFA sampling

The component bound for the capped core fixes a radix width before the repetitions start.
The resulting median instruction bound fits within the cubic sample-budget scale.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA

/-- The key base is a power of two greater than every successful rate component. -/
def estimateKeyWidth (x : Instance) (params : SamplerParameters) : ℕ :=
  x.length * Nat.clog 2 (rateMultiplierBound x params) + 1

/-- The exact output rate fits in the two low fields of its radix key. -/
theorem runCoreRate_fits_key (x : Instance) (params : SamplerParameters) {rate : Rate}
    (hs : some rate ∈ (ProbComp.eval (runCoreRate x params)).support) :
    rate.num < 2 ^ estimateKeyWidth x params ∧ rate.den < 2 ^ estimateKeyWidth x params := by
  have hb : rateMultiplierBound x params ^ x.length < 2 ^ estimateKeyWidth x params := by
    calc
      _ ≤ (2 ^ Nat.clog 2 (rateMultiplierBound x params)) ^ x.length :=
        Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
      _ < _ := by
        rw [← pow_mul, estimateKeyWidth, Nat.mul_comm x.length]
        exact Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  exact (runCoreRate_bound x params hs).imp (·.trans_lt hb) (·.trans_lt hb)

private theorem cubicBudget_components (x : Instance) (p : ℕ) (hn : 0 < x.length) :
    let params := cubicParameters x p
    x.length ^ 2 ≤ params.sampleCap ∧ params.batchSize ≤ params.sampleCap ∧
      x.states ≤ params.sampleCap := by
  dsimp only
  let beta := (cubicParameters x p).batchSize
  let gamma := (cubicParameters x p).batches
  let count := 1 + x.length * x.states
  have hbeta : x.length ≤ beta := by
    have : 0 < (p + 1)^2 := by positivity
    simp only [beta, cubicParameters]
    exact (by omega : x.length ≤ 128 * (x.length + 1)).trans
      (Nat.le_mul_of_pos_right _ this)
  have hgamma : 1 ≤ gamma := by simp [gamma, cubicParameters]
  have hm : 1 ≤ x.states := Nat.zero_lt_of_lt x.start.isLt
  have hcountL : x.length ≤ count :=
    (Nat.le_mul_of_pos_right _ hm).trans (Nat.le_add_left _ _)
  have hcountM : x.states ≤ count :=
    (Nat.le_mul_of_pos_left _ hn).trans (Nat.le_add_left _ _)
  have hc : 1 ≤ count := Nat.le_add_right _ _
  have hbc : 1 ≤ beta := hn.trans_le hbeta
  have hmain : beta * count ≤ 32 * beta * gamma * count := by
    apply Nat.mul_le_mul_right
    calc
      beta ≤ 32 * beta := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ 32 * beta * gamma := Nat.le_mul_of_pos_right _ hgamma
  have hh : x.length ^ 2 ≤ 32 * beta * gamma * count ∧
      beta ≤ 32 * beta * gamma * count ∧ x.states ≤ 32 * beta * gamma * count := by
    rw [pow_two]
    exact ⟨(Nat.mul_le_mul hbeta hcountL).trans hmain,
      (Nat.le_mul_of_pos_right _ hc).trans hmain,
      hcountM.trans ((Nat.le_mul_of_pos_left _ hbc).trans hmain)⟩
  simpa only [beta, gamma, count, cubicParameters] using hh

private theorem rateMultiplierBound_le {x : Instance} {params : SamplerParameters}
    (hcap : 1 ≤ params.sampleCap) (hb : params.batchSize ≤ params.sampleCap)
    (hm : x.states ≤ params.sampleCap) :
    rateMultiplierBound x params ≤ (2 * params.sampleCap) ^ 4 := by
  let cap := params.sampleCap
  have hmax : max params.batchSize (params.batchSize * (x.states * (2 * cap))) ≤ 2 * cap ^ 3 := by
    apply max_le
    · have hp : cap ≤ cap ^ 3 := by
        simpa only [pow_one] using Nat.pow_le_pow_right hcap (by decide : 1 ≤ 3)
      exact hb.trans (hp.trans (Nat.le_mul_of_pos_left _ (by decide)))
    · calc
        _ ≤ cap * (cap * (2 * cap)) := by gcongr
        _ = _ := by ring
  rw [rateMultiplierBound]
  have hpow : cap ^ 3 ≤ cap ^ 4 := Nat.pow_le_pow_right hcap (by decide)
  have hpos : 0 < cap ^ 4 := Nat.pow_pos hcap
  calc
    _ ≤ 2 * cap ^ 3 + 1 := Nat.add_le_add_right hmax _
    _ ≤ 16 * cap ^ 4 := by omega
    _ = _ := by ring

private theorem clog_le_two_sqrt (n : ℕ) : Nat.clog 2 n ≤ 2 * n.sqrt := by
  apply Nat.clog_le_of_le_pow
  calc
    n ≤ (n.sqrt + 1)^2 := (Nat.lt_succ_sqrt' n).le
    _ ≤ (2 ^ n.sqrt)^2 :=
      Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n.sqrt))) _
    _ = _ := by rw [← pow_mul, Nat.mul_comm]

/-- The radix key width is bounded by the sample budget, independent of confidence. -/
theorem cubicEstimateKeyWidth_le (x : Instance) (p : ℕ) (hn : 0 < x.length) :
    estimateKeyWidth x (cubicParameters x p) ≤ 13 * (cubicParameters x p).sampleCap := by
  let params := cubicParameters x p
  let cap := params.sampleCap
  obtain ⟨hl, hb, hm⟩ := cubicBudget_components x p hn
  have hcap : 0 < cap := (Nat.pow_pos hn).trans_le hl
  have hs : x.length ≤ cap.sqrt := Nat.le_sqrt'.mpr hl
  have hwidth : Nat.clog 2 (rateMultiplierBound x params) ≤ 4 * (1 + Nat.clog 2 cap) := by
    apply Nat.clog_le_of_le_pow
    refine (rateMultiplierBound_le hcap hb hm).trans ?_
    rw [Nat.mul_comm 4, pow_mul, pow_add, pow_one]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.le_pow_clog Nat.one_lt_two _)) _
  have hsq := Nat.sqrt_le' cap
  have hl' : x.length ≤ cap := hs.trans (Nat.sqrt_le_self _)
  have hlog := clog_le_two_sqrt cap
  calc
    _ ≤ x.length * (4 * (1 + 2 * cap.sqrt)) + 1 := by
      unfold estimateKeyWidth
      gcongr
      exact hwidth.trans (by gcongr)
    _ = 4 * x.length + 8 * (x.length * cap.sqrt) + 1 := by ring
    _ ≤ 13 * cap := by
      have hh := Nat.mul_le_mul_right cap.sqrt hs
      rw [← pow_two] at hh
      omega

/-- The exact radix median costs linear time in repetitions after charging the key passes
to the sample budget. -/
theorem cubicMedianInstructionBound (x : Instance) (p t : ℕ) (hn : 0 < x.length) :
    Cslib.Algorithms.WordRAM.RadixSort.timeBound (8 * t + 1)
      (5 * estimateKeyWidth x (cubicParameters x p)) + 4 ≤
      2414 * (cubicParameters x p).sampleCap * (8 * t + 1) := by
  let cap := (cubicParameters x p).sampleCap
  let runs := 8 * t + 1
  have hh := cubicEstimateKeyWidth_le x p hn
  have hcap : 0 < cap := (Nat.pow_pos hn).trans_le (cubicBudget_components x p hn).1
  have hruns : 0 < runs := Nat.succ_pos _
  have hprod : 1 ≤ cap * runs := Nat.mul_pos hcap hruns
  unfold Cslib.Algorithms.WordRAM.RadixSort.timeBound
  rw [Nat.mul_assoc 2414]
  change 5 * estimateKeyWidth x (cubicParameters x p) * (22 * runs + 15) + 5 + 4 ≤
    2414 * (cap * runs)
  calc
    _ ≤ (5 * (13 * cap)) * (37 * runs) + 9 := by
      have hh' : 22 * runs + 15 ≤ 37 * runs := by omega
      change _ + 9 ≤ _
      exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 5 hh) hh') _
    _ = 2405 * (cap * runs) + 9 := by ring
    _ ≤ _ := by omega

/-- The histogram median's binary pass count is dominated by the batch size and the state
count, including when the inverse accuracy parameter is much larger than the input graph. -/
theorem cubicCountWidth_le (x : Instance) (p : ℕ) :
    Nat.clog 2 (2 * (cubicParameters x p).sampleCap + 1) ≤
      20 * ((cubicParameters x p).batchSize + x.states) := by
  let params := cubicParameters x p
  let a := 1 + x.length * x.states
  let b := params.batchSize
  let g := params.batches
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hb' : (x.length + 1) ≤ b := by
    change x.length + 1 ≤ 128 * (x.length + 1) * (p + 1)^2
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 128)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos p)))
  have hb : 1 ≤ b := (Nat.succ_pos _).trans_le hb'
  have hg : g ≤ 256 * a := by
    change 8 * Nat.clog 2 (16 * a) + 1 ≤ 256 * a
    have := Nat.clog_le_self 2 (16 * a)
    omega
  have hcap : params.sampleCap ≤ 8192 * b * a ^ 2 := by
    change 32 * b * g * a ≤ _
    calc
      _ ≤ 32 * b * (256 * a) * a := by gcongr
      _ = _ := by ring
  have ha₂ : a ≤ 2 ^ b * 2 ^ x.states := by
    calc
      a ≤ (b + 1) * (x.states + 1) := by
        dsimp only [a]
        have hm : x.length * x.states ≤ b * x.states :=
          Nat.mul_le_mul_right _ ((Nat.le_succ _).trans hb')
        rw [Nat.mul_succ, Nat.add_mul, one_mul]
        omega
      _ ≤ _ := Nat.mul_le_mul (Nat.lt_two_pow_self (n := b))
        (Nat.lt_two_pow_self (n := x.states))
  have hb₂ : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  have hab : 1 ≤ b * a ^ 2 := Nat.mul_pos hb (Nat.pow_pos ha)
  have he : 2 * params.sampleCap + 1 ≤ 2^15 * b * a^2 := by
    have he' : 2 * (8192 * b * a^2) = 16384 * (b * a^2) := by ring
    calc
      _ ≤ 2 * (8192 * b * a^2) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hcap) _
      _ ≤ _ := by rw [he', show 2 ^ 15 * b * a ^ 2 = 32768 * (b * a ^ 2) by ring]; omega
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ 2^15 * b * a^2 := he
    _ ≤ 2^15 * 2^b * (2^b * 2^x.states)^2 := by gcongr
    _ = 2 ^ (15 + 3 * b + 2 * x.states) := by rw [← pow_add, ← pow_add, ← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by change _ ≤ 20 * (b + x.states); omega)

/-- Accumulating all replica lengths, taking the integer radix median and updating a state
rate costs at most a constant times the replica count times the state count. -/
theorem cubicRateUpdateSteps_le (x : Instance) (p : ℕ) :
    let params := cubicParameters x p
    params.batches * (9 * params.batchSize + 9) +
      Cslib.Algorithms.WordRAM.RadixSort.timeBound params.batches
        (Nat.clog 2 (2 * params.sampleCap + 1)) + 26 ≤
      1530 * (params.batchSize * params.batches) * x.states := by
  let params := cubicParameters x p
  let b := params.batchSize
  let g := params.batches
  have hb : 1 ≤ b := by
    change 0 < 128 * (x.length + 1) * (p + 1)^2
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  have hg : 1 ≤ g := by change 1 ≤ 8 * _ + 1; omega
  have hm : 1 ≤ x.states := x.start.isLt.pos
  have hbM : b ≤ b * x.states := Nat.le_mul_of_pos_right _ hm
  have hmB : x.states ≤ b * x.states := Nat.le_mul_of_pos_left _ hb
  have hbits : Nat.clog 2 (2 * params.sampleCap + 1) ≤ 40 * (b * x.states) :=
    (cubicCountWidth_le x p).trans (by change 20 * (b + x.states) ≤ _; omega)
  have hc : 22 * g + 15 ≤ 37 * g := by omega
  have hG : 9 * b + 9 ≤ 18 * b := by omega
  have hl := Nat.mul_le_mul_left g hG
  have hk := Nat.mul_le_mul hbits hc
  have h1 : 1 ≤ b * g * x.states := Nat.mul_pos (Nat.mul_pos hb hg) hm
  have hbg : b * g ≤ b * g * x.states := Nat.le_mul_of_pos_right _ hm
  change g * (9 * b + 9) +
    Cslib.Algorithms.WordRAM.RadixSort.timeBound g (Nat.clog 2 (2 * params.sampleCap + 1)) + 26 ≤
    1530 * (b * g) * x.states
  unfold Cslib.Algorithms.WordRAM.RadixSort.timeBound
  rw [show 40 * (b * x.states) * (37 * g) = 1480 * (b * g * x.states) by ring] at hk
  rw [show g * (18 * b) = 18 * (b * g) by ring] at hl
  rw [show 1530 * (b * g) * x.states = 1530 * (b * g * x.states) by ring]
  omega

end Cslib.Complexity.SharpNFA
