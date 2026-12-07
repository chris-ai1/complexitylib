/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.DestLaw
import CslibFrontier.Tactic.RealizeRand

/-!
# The certificate of a destination step
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

theorem appended_stageReplica {w : ℕ} {e : StageEnv} {R r rates bankMeta c c' : ℕ}
    {s s' : Memory.State} (hr : ∀ i < e.states, bankMeta + 2 * (R * i + r) + 1 < e.stage)
    (h : (c', s') ∈ (runAt w (stageReplica (e, R, r, rates, bankMeta, c)) s).support) :
    Appended e.stage c (2 * bankTotal s.mem e.states R r bankMeta) s c' s' := by
  dsimp only [stageReplica] at h
  rw [mem_support_run_bind] at h
  obtain ⟨res, t, hres, h⟩ := h
  obtain ⟨rfl, rfl⟩ := mem_support_run_pure.mp h
  exact (stageSources_reached le_rfl hr hres).2

/-- The domain of `destStageStep`. -/
def DestStageFits (w : ℕ) : (StageEnv × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((e, R, rates, bankMeta, sm), (r, c)), s =>
    StageReplicaFits w (e, R, r, rates, bankMeta, c) s ∧ Fits w (sm + 2 * r + 1) ∧
      Fits w (r + 1)

theorem realizes_destStageStep :
    RealizesRand .exact destStageStep WordEncoding.encode WordEncoding.encode DestStageFits
      (fun d s => d.1.1.states *
        (5 * bankTotal s.mem d.1.1.states d.1.2.1 d.2.1 d.1.2.2.2.1 + 5) + 2)
      (fun d s => d.1.1.states *
        (2 * bankTotal s.mem d.1.1.states d.1.2.1 d.2.1 d.1.2.2.2.1)) := by
  realize [realizes_stageReplica]
  all_goals
    obtain ⟨⟨e, R, rates, bankMeta, sm⟩, ⟨r, c⟩⟩ := d
    obtain ⟨h1, h2, h3⟩ := h
    dsimp only at *
  · exact h1
  · intro a s' hs
    have happ := appended_stageReplica (fun i hi => (h1.2.2.2.1 i hi).2.1) hs
    exact ⟨h2.of_le (by omega), ⟨h2, happ.1⟩, h3⟩
  · simp only [memoryCost_write, pathMax_const]
    omega

theorem thinTag_outcome {w base tag pn pd qn qd cursor c' : ℕ} {s s' : Memory.State}
    (h : (c', s') ∈ (runAt w (thinTag (base, tag, pn, pd, qn, qd, cursor)) s).support) :
    (c' = cursor ∧ s' = s) ∨
      (c' = cursor + 1 ∧ s' = ⟨Function.update s.mem (base + cursor) tag, s.frontier⟩) := by
  dsimp only [thinTag] at h
  obtain ⟨u, -, hu⟩ := mem_support_run_coinWord_bind.mp h
  split_ifs at hu
  · rw [RandomizedSpec.run_bind, run_liftRight_eq, PMF.pure_bind] at hu
    obtain ⟨rfl, rfl⟩ := mem_support_run_pure.mp hu
    exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := mem_support_run_pure.mp hu
    exact Or.inl ⟨rfl, rfl⟩

/-- The outcomes of a second pass: the retained tags, written from `out`, are staged tags. -/
theorem finishSlice_outcome {w src len out nn nd pn pd c : ℕ} {s s' : Memory.State}
    (hsrc : src + len ≤ out)
    (h : (c, s') ∈ (runAt w (finishSlice (src, len, out, nn, nd, pn, pd, 0)) s).support) :
    Appended out 0 len s c s' ∧ ∀ kk < c, ∃ k < len, s'.mem (out + kk) = s.mem (src + k) := by
  dsimp only [finishSlice] at h
  rw [mem_support_run_bind] at h
  obtain ⟨res, t, hres, h⟩ := h
  obtain ⟨rfl, rfl⟩ := mem_support_run_pure.mp h
  have := randIterate_inv (w := w) (body := finishStep) (d := (src, out, nn, nd, pn, pd))
    (fun j b t => j ≤ len → b.1 = j ∧ Appended out 0 j s b.2 t ∧
      ∀ kk < b.2, ∃ k < j, t.mem (out + kk) = s.mem (src + k))
    (fun j b t hI b' t' hm hj => by
      obtain ⟨hb, happ, hvals⟩ := hI (by omega)
      obtain ⟨b1, b2⟩ := b
      dsimp only at hb happ hvals
      subst hb
      dsimp only [finishStep] at hm
      rw [mem_support_run_read_bind, mem_support_run_bind] at hm
      obtain ⟨c', u, hc', hm⟩ := hm
      obtain ⟨rfl, rfl⟩ := mem_support_run_pure.mp hm
      have hsrcm : t.mem (src + b1) = s.mem (src + b1) := happ.2.2.2 _ (by omega)
      rcases thinTag_outcome hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, happ.mono (by omega), fun kk hkk => by
          obtain ⟨k, hk, hv⟩ := hvals kk hkk; exact ⟨k, by omega, hv⟩⟩
      · refine ⟨rfl, ⟨by have := happ.1; omega, by have := happ.2.1; omega, happ.2.2.1,
          fun a ha => by
            dsimp only
            rw [Function.update_of_ne (by omega)]
            exact happ.2.2.2 a ha⟩, fun kk hkk => ?_⟩
        dsimp only
        by_cases hk : kk = b2
        · subst hk
          rw [Function.update_self, hsrcm]
          exact ⟨b1, by omega, rfl⟩
        · rw [Function.update_of_ne (by omega)]
          obtain ⟨k, hk', hv⟩ := hvals kk (by omega)
          exact ⟨k, by omega, hv⟩) len 0 (0, 0) s
    (fun _ => ⟨rfl, Appended.refl _ _ _ _, fun kk hkk => absurd hkk (by simp)⟩) res _ hres
    (by omega)
  rw [Nat.zero_add] at this
  exact ⟨this.2.1, this.2.2⟩

/-- The domain of `destFinishStep`. -/
def DestFinishFits (w : ℕ) : (FinEnv × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.State → Prop
  | ((e, j, nn, nd, pn, pd), (r, cnt, tot)), s =>
    Fits w (e.stageMeta + 2 * r + 1) ∧
      FinishSliceFits w (e.stage + s.mem (e.stageMeta + 2 * r), s.mem (e.stageMeta + 2 * r + 1),
        e.finish, nn, nd, pn, pd, 0) s ∧
      e.newCache + e.states * (cnt + s.mem (e.stageMeta + 2 * r + 1)) ≤ e.wit ∧
      (∀ k < s.mem (e.stageMeta + 2 * r + 1), e.wit + e.states *
        s.mem (e.stage + s.mem (e.stageMeta + 2 * r) + k) + e.states ≤ e.finish) ∧
      e.finish + s.mem (e.stageMeta + 2 * r + 1) ≤ s.frontier ∧
      Fits w (cnt + s.mem (e.stageMeta + 2 * r + 1)) ∧
      Fits w (tot + s.mem (e.stageMeta + 2 * r + 1)) ∧
      Fits w (e.newMeta + 2 * (e.replicas * j + r) + 1) ∧ Fits w (r + 1)

/-- At every outcome of the second pass, the copy of the retained rows is in its domain. -/
theorem copyFits_of_finishSlice {w w' : ℕ} {e : FinEnv} {j nn nd pn pd r cnt tot a : ℕ}
    {s s' : Memory.State} (h : DestFinishFits w ((e, j, nn, nd, pn, pd), (r, cnt, tot)) s)
    (hs : (a, s') ∈ (runAt w' (finishSlice (e.stage + s.mem (e.stageMeta + 2 * r),
      s.mem (e.stageMeta + 2 * r + 1), e.finish, nn, nd, pn, pd, 0)) s).support) :
    a ≤ s.mem (e.stageMeta + 2 * r + 1) ∧
      CopyFits w ((e.states, e.wit, e.finish, e.newCache, cnt), a) s' := by
  obtain ⟨h1, ⟨hs1, -⟩, h3, h4, h5, h6, -⟩ := h
  obtain ⟨⟨-, hle, hfr, -⟩, hvals⟩ := finishSlice_outcome hs1 hs
  simp only [Nat.zero_add] at hle
  have hm : e.states * (cnt + a) ≤ e.states * (cnt + s.mem (e.stageMeta + 2 * r + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  refine ⟨hle, by omega, fun kk hkk => ?_, by omega, h6.of_le (by omega)⟩
  obtain ⟨k, hk, hv⟩ := hvals kk hkk
  rw [hv]
  exact h4 k hk

theorem realizes_destFinishStep :
    RealizesRand .exact destFinishStep WordEncoding.encode WordEncoding.encode DestFinishFits
      (fun d s => (3 * d.1.1.states + 6) * s.mem (d.1.1.stageMeta + 2 * d.2.1 + 1) + 4)
      (fun d s => s.mem (d.1.1.stageMeta + 2 * d.2.1 + 1)) := by
  realize [realizes_finishSlice, realizes_copyRetained]
  all_goals
    obtain ⟨⟨e, j, nn, nd, pn, pd⟩, ⟨r, cnt, tot⟩⟩ := d
    have h' := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    dsimp only at *
  · exact h1.of_le (by omega)
  · exact h1
  · exact h2.2.2.2.2.of_le (by have := h2.1; omega)
  · exact h2
  · intro a s' hs
    obtain ⟨hle, hcf⟩ := copyFits_of_finishSlice h' hs
    exact ⟨hcf, ⟨h8.of_le (by omega), h8.of_le (by omega)⟩, ⟨h8, h8.of_le (by omega)⟩, h9,
      h6.of_le (by omega), h7.of_le (by omega)⟩
  · simp only [memoryCost_read, memoryCost_write]
    refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (pathMax_le fun a s' hs => ?_ :
        _ ≤ (3 * e.states + 2) * s.mem (e.stageMeta + 2 * r + 1) + 2) _) _) _).trans ?_
    · obtain ⟨hle, hcf⟩ := copyFits_of_finishSlice h' hs
      obtain ⟨⟨-, -, hfr, -⟩, -⟩ := finishSlice_outcome h2.1 hs
      have hcost := (copyRetained_spec hcf (hfr ▸ hmem.frontier_fits)).2.cost_le
      rw [← memoryCost_eq_totalCost] at hcost
      have : (3 * e.states + 1) * a ≤ (3 * e.states + 1) * s.mem (e.stageMeta + 2 * r + 1) :=
        Nat.mul_le_mul_left _ hle
      nlinarith
    · nlinarith

end Cslib.Complexity.SharpNFA.Client
