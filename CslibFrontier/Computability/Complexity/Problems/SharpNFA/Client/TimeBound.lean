/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Arithmetic of the running-time bound

`time_arith` bounds the time budget of the sampler client, written over its words, by
`n ^ 2 * m ^ 3 * p ^ 2 * L * (t + 1)` up to a constant, where `L` bounds the batch logarithm.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

theorem beta_le {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    128 * (n + 1) * ((p + 1) * (p + 1)) ≤ 1024 * (n * (p * p)) := by
  have h1 := Nat.mul_le_mul (show n + 1 ≤ 2 * n by omega)
    (Nat.mul_le_mul (show p + 1 ≤ 2 * p by omega) (show p + 1 ≤ 2 * p by omega))
  have e : 1024 * (n * (p * p)) = 128 * (2 * n * (2 * p * (2 * p))) := by ring
  rw [e, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 128 h1

theorem cap_le {n m p L2 G : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : 1 ≤ p) (hG : G ≤ 41 * L2) :
    32 * (128 * (n + 1) * ((p + 1) * (p + 1))) * G * (1 + n * m) ≤
      2686976 * (n * (p * p) * L2 * (n * m)) := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 32 (beta_le hn hp)) hG)
    (show 1 + n * m ≤ 2 * (n * m) by have := Nat.mul_le_mul hn hm; omega)
  have e : 2686976 * (n * (p * p) * L2 * (n * m)) =
      32 * (1024 * (n * (p * p))) * (41 * L2) * (2 * (n * m)) := by ring
  rw [e]
  exact h

theorem replicas_le {n p L2 G : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) (hG : G ≤ 41 * L2) :
    G * (128 * (n + 1) * ((p + 1) * (p + 1))) ≤ 41984 * (n * (p * p) * L2) := by
  have h := Nat.mul_le_mul hG (beta_le hn hp)
  have e : 41984 * (n * (p * p) * L2) = 41 * L2 * (1024 * (n * (p * p))) := by ring
  rw [e]
  exact h

theorem gamma_sq_le {n m L2 G : ℕ} (hL2le : L2 ≤ 2 * (n * m)) (hG : G ≤ 41 * L2) :
    G * G ≤ 3362 * (n * m * L2) := by
  have h := Nat.mul_le_mul hG (Nat.mul_le_mul_left 41 hL2le)
  have h' := Nat.mul_le_mul hG hG
  have e : 3362 * (n * m * L2) = 41 * L2 * (41 * (2 * (n * m))) := by ring
  rw [e]
  exact h'.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 41 hL2le))

/-- The core time is at most a constant times `n² m³ p² L`. -/
theorem coreTime_arith {n m p L2 G : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hL2 : 1 ≤ L2) (hL2le : L2 ≤ 2 * (n * m)) (hG : G ≤ 41 * L2) :
    m + (2 * ((2 * m + 1) * m) + 3 * m) * n + n + 1 +
      (2 * m + 2 * (m * (G * (128 * (n + 1) * ((p + 1) * (p + 1))))) +
        3 * m * (G * (128 * (n + 1) * ((p + 1) * (p + 1))))) +
      G * (128 * (n + 1) * ((p + 1) * (p + 1))) +
      n * (64 * (m + 1) ^ 2 * (G * (128 * (n + 1) * ((p + 1) * (p + 1))) + G * G + 1) + 1) +
      64 * (m + 1) ^ 2 * (32 * (128 * (n + 1) * ((p + 1) * (p + 1))) * G * (1 + n * m)) + 2 +
      3 ≤ 2 ^ 34 * (n ^ 2 * m ^ 3 * p ^ 2 * L2) := by
  generalize hR : G * (128 * (n + 1) * ((p + 1) * (p + 1))) = R
  generalize hC : 32 * (128 * (n + 1) * ((p + 1) * (p + 1))) * G * (1 + n * m) = C
  have bR : R ≤ 41984 * (n * (p * p) * L2) := hR ▸ replicas_le hn hp hG
  have bC : C ≤ 2686976 * (n * (p * p) * L2 * (n * m)) := hC ▸ cap_le hn hm hp hG
  have bG := gamma_sq_le hL2le hG
  have hm1 : (m + 1) ^ 2 ≤ 4 * (m * m) := by nlinarith
  set M := n ^ 2 * m ^ 3 * p ^ 2 * L2 with hM
  have hMpos : 0 < M := by positivity
  have d : ∀ u, u ∣ M → u ≤ M := fun u h => Nat.le_of_dvd hMpos h
  have v1 : n * (p * p) * L2 * (n * m) * (m * m) ≤ M := d _ ⟨1, by rw [hM]; ring⟩
  have v2 : n * (n * (p * p) * L2) * (m * m) ≤ M := d _ ⟨m, by rw [hM]; ring⟩
  have v3 : n * (n * m * L2) * (m * m) ≤ M := d _ ⟨p * p, by rw [hM]; ring⟩
  have v4 : n * (m * m) ≤ M := d _ ⟨n * m * p * p * L2, by rw [hM]; ring⟩
  have v5 : m * (n * (p * p) * L2) ≤ M := d _ ⟨n * m * m, by rw [hM]; ring⟩
  have v6 : m * m * n ≤ M := d _ ⟨n * m * p * p * L2, by rw [hM]; ring⟩
  have v7 : n * (p * p) * L2 ≤ M := d _ ⟨n * m ^ 3, by rw [hM]; ring⟩
  have v8 : n ≤ M := d _ ⟨n * m ^ 3 * p ^ 2 * L2, by rw [hM]; ring⟩
  have v9 : m ≤ M := d _ ⟨n ^ 2 * m ^ 2 * p ^ 2 * L2, by rw [hM]; ring⟩
  have v10 : m * n ≤ M := d _ ⟨n * m ^ 2 * p ^ 2 * L2, by rw [hM]; ring⟩
  -- products
  have p1 : m * R ≤ 41984 * M := (Nat.mul_le_mul_left m bR).trans (by
    rw [show m * (41984 * (n * (p * p) * L2)) = 41984 * (m * (n * (p * p) * L2)) by ring]
    exact Nat.mul_le_mul_left _ v5)
  have p2 : n * (64 * (m + 1) ^ 2 * (R + G * G + 1) + 1) ≤ 2 ^ 32 * M := by
    have h1 : n * (64 * (m + 1) ^ 2 * (R + G * G + 1) + 1) ≤
        n * (64 * (4 * (m * m)) * (41984 * (n * (p * p) * L2) + 3362 * (n * m * L2) + 1) + 1) :=
      Nat.mul_le_mul_left n (Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hm1) (by omega)) 1)
    have e : n * (64 * (4 * (m * m)) * (41984 * (n * (p * p) * L2) + 3362 * (n * m * L2) + 1) +
        1) = 256 * 41984 * (n * (n * (p * p) * L2) * (m * m)) +
          256 * 3362 * (n * (n * m * L2) * (m * m)) + 256 * (n * (m * m)) + n := by ring
    omega
  have p3 : 64 * (m + 1) ^ 2 * C ≤ 2 ^ 33 * M := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 64 hm1) bC
    have e : 64 * (4 * (m * m)) * (2686976 * (n * (p * p) * L2 * (n * m))) =
        64 * 4 * 2686976 * (n * (p * p) * L2 * (n * m) * (m * m)) := by ring
    omega
  have p4 : (2 * ((2 * m + 1) * m) + 3 * m) * n = 4 * (m * m * n) + 5 * (m * n) := by ring
  have p5 : 3 * m * R = 3 * (m * R) := by ring
  omega

/-- The time budget polynomial is at most a constant times `n² m³ p² L (t + 1)`. -/
theorem time_arith {n m p t L2 L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hL2 : 1 ≤ L2) (hL : L ≤ 64 * (n + m + p + L2)) {CT : ℕ}
    (hCT : CT + 3 ≤ 2 ^ 34 * (n ^ 2 * m ^ 3 * p ^ 2 * L2))
    {X : ℕ} (hX : 16 * (1 + n * m) + 6 + X + n + 1 ≤ 2 ^ 34 * (n ^ 2 * m ^ 3 * p ^ 2 * L2)) :
    16 * (1 + n * m) + 6 + X + n + 1 +
      ((8 * t + 1) * (CT + 3) + 4 * (8 * t + 1) + ((15 * (8 * t + 1) + 8) * (5 * (n * L)) + 1) +
        5 * (n * L) * (8 * t + 1 + 1)) ≤
      2 ^ 40 * (n ^ 2 * m ^ 3 * p ^ 2 * L2 * (t + 1)) := by
  set M := n ^ 2 * m ^ 3 * p ^ 2 * L2 with hM
  have hMpos : 0 < M := by positivity
  have d : ∀ u, u ∣ M → u ≤ M := fun u h => Nat.le_of_dvd hMpos h
  have hL' : n * L ≤ 256 * M := by
    have a1 : n * n ≤ M := d _ ⟨m ^ 3 * p ^ 2 * L2, by rw [hM]; ring⟩
    have a2 : n * p ≤ M := d _ ⟨n * m ^ 3 * p * L2, by rw [hM]; ring⟩
    have a3 : n * L2 ≤ M := d _ ⟨n * m ^ 3 * p ^ 2, by rw [hM]; ring⟩
    have a4 : n * m ≤ M := d _ ⟨n * m ^ 2 * p ^ 2 * L2, by rw [hM]; ring⟩
    have h1 := Nat.mul_le_mul_left n hL
    have e : n * (64 * (n + m + p + L2)) = 64 * (n * n) + 64 * (n * m) + 64 * (n * p) +
      64 * (n * L2) := by ring
    omega
  have e1 : (8 * t + 1) * (CT + 3) ≤ (8 * t + 1) * (2 ^ 34 * M) := Nat.mul_le_mul_left _ hCT
  have e2 := Nat.mul_le_mul_left (15 * (8 * t + 1) + 8) (Nat.mul_le_mul_left 5 hL')
  have e3 := Nat.mul_le_mul_right (8 * t + 1 + 1) (Nat.mul_le_mul_left 5 hL')
  have f1 : (8 * t + 1) * (2 ^ 34 * M) = 2 ^ 34 * (8 * (M * t)) + 2 ^ 34 * M := by ring
  have f2 : (15 * (8 * t + 1) + 8) * (5 * (256 * M)) = 1280 * (120 * (M * t)) + 1280 * 23 * M := by
    ring
  have f3 : 5 * (256 * M) * (8 * t + 1 + 1) = 1280 * (8 * (M * t)) + 1280 * 2 * M := by ring
  have f4 : 2 ^ 40 * (n ^ 2 * m ^ 3 * p ^ 2 * L2 * (t + 1)) = 2 ^ 40 * (M * t) + 2 ^ 40 * M := by
    rw [hM]; ring
  rw [f4]
  have : t ≤ M * t := Nat.le_mul_of_pos_left _ hMpos
  omega

end Cslib.Complexity.SharpNFA.Client
