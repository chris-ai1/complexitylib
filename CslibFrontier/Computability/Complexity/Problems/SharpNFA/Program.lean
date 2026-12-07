/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Header
public import CslibFrontier.Computability.WordRAM.Realization.Program.StandardRand

/-!
# A word-RAM program for binary #NFA

One fixed standard-basis flat program, obtained from the memory client `countNFAClient` by
`RealizesRand.exists_standard_init_program`, approximately counts the words of a given length
accepted by a binary NFA. The sampler prepares the live-state table once, then runs `8 t + 1`
independent capped cores, each a loop over the layers that extends the cached samples of every
state, thins them twice with exact rational coins and compacts the survivors; the output is the
upper median of the packed estimates.

The running-time theorem specializes Theorem 1.1 of the revised Meel–de Colnet manuscript,
“Towards Practical FPRAS for #NFA: Exploiting the Power of Dependence” (author-supplied PDF
dated October 22, 2026), to a binary alphabet and elementary Boolean products with witnesses.

## Deviations from the source

* The input encodes the prescribed length in a word rather than unary (`countNFAInput`).
* The program uses standard-basis arithmetic on explicitly bounded words (width at least
  `Client.countNFAWidth x p t`) and one instruction per bounded uniform draw.
* The cumulative sample cap and the batch sizes are those of `cubicParameters`; the output is
  the exact decoded law of the capped sampler `estimateCapped`, including the zero count for an
  empty accepted slice.
* The constant of the time bound is not explicit: it comes from the realization framework.

## Input and output

The input is `countNFAInput x p t`: the header `x.states, x.length, x.start, x.accept, p, t`
and the two transition matrices by destination column. The output word `k` is decoded by
`decodeCountNFA x p`, which reads the fraction of the two lowest digits of `k` in base
`Client.keyBase x p = (2 ^ Client.keyLog x p) ^ x.length`.

## Main results

* `countNFA_program`: one program for all instances and widths, halting on every path within
  `C * cubicBound x p t` instructions with exactly the law of `estimateCapped x p t`.
* `countNFA_program_error`: its output is a `1 ± 1 / p` approximation of the accepted-word count
  except with probability at most `2⁻ᵗ`.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The output word of a halted configuration, or `0`. -/
def haltedWord {r : ℕ} : RandCfg r → ℕ
  | .halted v _ => v
  | _ => 0

/-- **The decoder.** The output word read as the fraction of its two lowest digits in base
`Client.keyBase x p`. -/
def decodeCountNFA (x : Instance) (p : ℕ) {r : ℕ} (c : RandCfg r) : ℚ :=
  Client.decodeEstimate (Client.keyBase x p) (haltedWord c)

/-- **The #NFA program.** One fixed standard-basis flat program, which does not read the word
width, and a constant `C`: for every instance of positive length, every inverse accuracy
`p > 0`, every confidence `t` and every width `w ≥ countNFAWidth x p t`, the program halts on
every path within `C * n² m³ p² clog(2nm) (t + 1)` instructions on the input
`countNFAInput x p t`, makes at most as many `rand` calls, and its decoded output has exactly
the law of `estimateCapped x p t`. -/
theorem countNFA_program :
    ∃ (r C : ℕ) (prog : Program .standard r), ¬prog.ReadsWidth ∧
      ∀ (x : Instance) (p t w : ℕ), 0 < x.length → 0 < p → Client.countNFAWidth x p t ≤ w →
        RandHaltsWithin w prog (State.init (countNFAInput x p t))
            (C * Client.cubicBound x p t) ∧
          RandCallsBounded w prog (State.init (countNFAInput x p t))
            (C * Client.cubicBound x p t) (C * Client.cubicBound x p t) ∧
          (evalRand w prog (C * Client.cubicBound x p t)
            (State.init (countNFAInput x p t))).map (decodeCountNFA x p) =
            ProbComp.eval (estimateCapped x p t) := by
  obtain ⟨r, C, prog, hnr, frontier, h⟩ :=
    RealizesRand.exists_standard_init_program Client.realizes_countNFAClient 0
  refine ⟨r, (C + 1) * 2 ^ 40 + C + 1, prog, hnr, fun x p t w hn hp hw => ?_⟩
  have hin := Client.inputFits_init (x := x) (p := p) (t := t) hw
  have href := Client.countNFAClient_refines x p t w hn hw
  let F : RandCfg r → ℕ × Memory.State := fun c => match c with
    | .halted v y => (v, memoryState frontier y)
    | _ => (0, ⟨fun _ => 0, 0⟩)
  obtain ⟨hhalt, hcalls, hlaw⟩ := h w () (countNFAInput x p t) (fun j => j.elim0)
    (Nat.zero_le _) hin.2 hin.1 ⟨x, p, t, rfl, hn, hw⟩ href.1 F fun _ _ => rfl
  have hT := Client.topTime_le x p t hn hp
  have hB : 1 ≤ Client.cubicBound x p t := by
    unfold Client.cubicBound
    have hm : 0 < x.states := x.start.pos
    have hc : 0 < Nat.clog 2 (2 * x.length * x.states) := Nat.clog_pos (by norm_num)
      (by rw [Nat.mul_assoc]; have := Nat.mul_le_mul hn hm; omega)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hn 2) (pow_pos hm 3))
      (pow_pos hp 2)) hc) (Nat.succ_pos t)
  have e : ((C + 1) * 2 ^ 40 + C + 1) * Client.cubicBound x p t =
      C * (2 ^ 40 * Client.cubicBound x p t) + 2 ^ 40 * Client.cubicBound x p t +
        C * Client.cubicBound x p t + Client.cubicBound x p t := by ring
  have h2 : C * 1 ≤ C * Client.cubicBound x p t := Nat.mul_le_mul_left C hB
  have hle : C * (Client.topTime (Memory.State.init (countNFAInput x p t)) + 1) + 1 ≤
      ((C + 1) * 2 ^ 40 + C + 1) * Client.cubicBound x p t := by
    have h1 := Nat.mul_le_mul_left C (Nat.add_le_add_right hT 1)
    have e2 : C * (2 ^ 40 * Client.cubicBound x p t + 1) =
        C * (2 ^ 40 * Client.cubicBound x p t) + C := by ring
    omega
  refine ⟨hhalt.mono hle, (hcalls.of_randHaltsWithin hhalt hle).mono (by omega), ?_⟩
  · rw [evalRand_eq_of_randHaltsWithin hhalt hle]
    have e : decodeCountNFA x p (r := r) = (fun o : ℕ × Memory.State =>
        Client.decodeEstimate (Client.keyBase x p) o.1) ∘ F := by
      funext c
      cases c <;> rfl
    rw [e, ← PMF.map_comp, hlaw, PMF.map_comp]
    exact Client.law_of_refines x (cubicParameters x p) w _ (Client.keyBase x p) (8 * t + 1)
      (out := id) href

open scoped ENNReal in
/-- **Binary #NFA approximation.** The program of `countNFA_program` returns a multiplicative
`1 ± 1 / p` approximation of the number of accepted words of length `x.length`, except with
probability at most `2⁻ᵗ`, within `C * n² m³ p² clog(2nm) (t + 1)` instructions on every path. -/
theorem countNFA_program_error :
    ∃ (r C : ℕ) (prog : Program .standard r), ¬prog.ReadsWidth ∧
      ∀ (x : Instance) (p t w : ℕ), 0 < x.length → 0 < p → Client.countNFAWidth x p t ≤ w →
        RandHaltsWithin w prog (State.init (countNFAInput x p t))
            (C * Client.cubicBound x p t) ∧
          ((evalRand w prog (C * Client.cubicBound x p t)
            (State.init (countNFAInput x p t))).map (decodeCountNFA x p)).toOuterMeasure
            (Set.Icc ((1 - 1 / (p : ℚ)) * acceptedWordCount x)
              ((1 + 1 / (p : ℚ)) * acceptedWordCount x))ᶜ ≤ (1 / 2 : ℝ≥0∞) ^ t := by
  obtain ⟨r, C, prog, hnr, h⟩ := countNFA_program
  refine ⟨r, C, prog, hnr, fun x p t w hn hp hw => ?_⟩
  obtain ⟨hhalt, -, hlaw⟩ := h x p t w hn hp hw
  refine ⟨hhalt, ?_⟩
  rw [hlaw]
  exact estimateCapped_error_le x p t hn hp

end Cslib.Complexity.SharpNFA
