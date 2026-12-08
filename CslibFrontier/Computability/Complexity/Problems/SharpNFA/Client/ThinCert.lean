/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Refine
public import CslibFrontier.Computability.WordRAM.Realization.RandomRules
import CslibFrontier.Tactic.RealizeRand

/-!
# Certificates of the thinning passes

`RealizesRand` certificates, built by `realize`, for the clients with coins of
`SharpNFA.Client.Thin`: one candidate (`thinTag`), the staging pass of a replica
(`stageReplica`) and the second pass of a staged slice (`finishSlice`).
-/

@[expose] public section

-- These certificates charge loop environment setup before entering the loop.
set_option realize.stageLoopEnv true

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The domain of `thinTag`: the coin bound is positive and the products and the output address
fit a word. -/
def ThinTagFits (w : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Memory.State → Prop
  | (base, _, pn, pd, qn, qd, cursor), _ =>
    1 ≤ qn * pd ∧ Fits w (qn * pd) ∧ Fits w (pn * qd) ∧ Fits w (base + cursor + 1)

theorem realizes_thinTag :
    RealizesRand .exact thinTag WordEncoding.encode WordEncoding.encode ThinTagFits
      (fun _ _ => 1) (fun _ _ => 1) := by
  realize
  all_goals
    obtain ⟨base, tag, pn, pd, qn, qd, cursor⟩ := d
    obtain ⟨h1, h2, h3, h4⟩ := h
    dsimp only at *
  · intro i _
    refine ⟨h3, ?_⟩
    split_ifs
    exact ⟨h4.of_le (by omega), h4.of_le (by omega)⟩
  · refine Finset.sup_le fun i _ => ?_
    split_ifs <;> simp

/-- The domain of `stageTag`. -/
def StageTagFits (w : ℕ) : StageEnv × ℕ × ℕ × ℕ × ℕ × ℕ → Memory.State → Prop
  | (e, i, qn, qd, tag, cursor), s =>
    Fits w (e.wit + e.states * tag + e.dest) ∧ Fits w (i + 1) ∧
      (s.mem (e.wit + e.states * tag + e.dest) = i + 1 →
        ThinTagFits w (e.stage, tag, e.priorNum, e.priorDen, qn, qd, cursor) s)

theorem realizes_stageTag :
    RealizesRand .exact stageTag WordEncoding.encode WordEncoding.encode StageTagFits
      (fun _ _ => 2) (fun _ _ => 1) := by
  realize [realizes_thinTag]
  all_goals
    obtain ⟨e, i, qn, qd, tag, cursor⟩ := d
    obtain ⟨h1, h2, h3⟩ := h
  · exact h3 ‹_›
  · simp only [memoryCost_read]
    split_ifs <;> omega
  · split_ifs <;> omega

/-! ## Reached states -/

/-- The outcome `(c', s')` only appended at `base + cursor`, `base + cursor + 1`, …: the cursor
advanced by at most `k`, and memory below the first written cell and the frontier are kept. -/
def Appended (base cursor k : ℕ) (s : Memory.State) (c' : ℕ) (s' : Memory.State) : Prop :=
  cursor ≤ c' ∧ c' ≤ cursor + k ∧ s'.frontier = s.frontier ∧
    ∀ a < base + cursor, s'.mem a = s.mem a

theorem Appended.refl (base cursor k : ℕ) (s : Memory.State) : Appended base cursor k s cursor s :=
  ⟨le_rfl, Nat.le_add_right _ _, rfl, fun _ _ => rfl⟩

theorem Appended.trans {base c₁ c₂ c₃ k₁ k₂ : ℕ} {s₁ s₂ s₃ : Memory.State}
    (h₁ : Appended base c₁ k₁ s₁ c₂ s₂) (h₂ : Appended base c₂ k₂ s₂ c₃ s₃) :
    Appended base c₁ (k₁ + k₂) s₁ c₃ s₃ :=
  ⟨h₁.1.trans h₂.1, by have := h₁.2.1; have := h₂.2.1; omega, h₂.2.2.1.trans h₁.2.2.1,
    fun a ha => (h₂.2.2.2 a (by have := h₁.1; omega)).trans (h₁.2.2.2 a ha)⟩

theorem Appended.mono {base c k k' : ℕ} {s : Memory.State} {c' : ℕ} {s' : Memory.State}
    (h : Appended base c k s c' s') (hk : k ≤ k') : Appended base c k' s c' s' :=
  ⟨h.1, by have := h.2.1; omega, h.2.2⟩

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

theorem appended_thinTag {w base tag pn pd qn qd cursor c' : ℕ} {s s' : Memory.State}
    (h : (c', s') ∈ (runAt w (thinTag (base, tag, pn, pd, qn, qd, cursor)) s).support) :
    Appended base cursor 1 s c' s' := by
  rcases thinTag_outcome h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Appended.refl _ _ _ _
  · exact ⟨Nat.le_succ _, le_rfl, rfl, fun a ha => Function.update_of_ne (by omega) _ _⟩

theorem appended_stageTag {w : ℕ} {e : StageEnv} {i qn qd tag cursor c' : ℕ}
    {s s' : Memory.State}
    (h : (c', s') ∈ (runAt w (stageTag (e, i, qn, qd, tag, cursor)) s).support) :
    Appended e.stage cursor 1 s c' s' := by
  dsimp only [stageTag] at h
  rw [runAt, RandomizedSpec.run_bind, run_liftRight_eq, PMF.pure_bind] at h
  simp only [Memory.read, StateTransitionSpec.clientResult, StateTransitionSpec.clientState] at h
  split_ifs at h
  · exact appended_thinTag h
  · obtain ⟨rfl, rfl⟩ := mem_support_run_pure.mp h
    exact Appended.refl _ _ _ _

theorem mem_support_run_bind {α β : Type} {w : ℕ} {p : Rand α} {k : α → Rand β}
    {s s' : Memory.State} {b : β} :
    (b, s') ∈ (runAt w (p >>= k) s).support ↔
      ∃ a t, (a, t) ∈ (runAt w p s).support ∧ (b, s') ∈ (runAt w (k a) t).support := by
  rw [runAt_bind, PMF.mem_support_bind_iff]
  exact ⟨fun ⟨⟨a, t⟩, h₁, h₂⟩ => ⟨a, t, h₁, h₂⟩, fun ⟨a, t, h₁, h₂⟩ => ⟨(a, t), h₁, h₂⟩⟩

/-- The domain of `stageSampleStep`: both tags of the sample pass the candidate test's domain
at every reached memory. -/
def StageSampleFits (w : ℕ) : (StageEnv × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((e, i, qn, qd, first), (k, cursor)), _ =>
    0 < e.states ∧ Fits w (e.wit + e.states * (2 * (first + k) + 1) + e.dest) ∧
      Fits w (e.states + 1) ∧ i < e.states ∧
      e.wit + e.states * (2 * (first + k) + 1) + e.dest < e.stage ∧
      (1 ≤ qn * e.priorDen ∧ Fits w (qn * e.priorDen) ∧ Fits w (e.priorNum * qd)) ∧
      Fits w (e.stage + cursor + 2) ∧ Fits w (k + 1)

theorem realizes_stageSampleStep :
    RealizesRand .exact stageSampleStep WordEncoding.encode WordEncoding.encode StageSampleFits
      (fun _ _ => 4) (fun _ _ => 2) := by
  realize [realizes_stageTag]
  all_goals
    obtain ⟨⟨e, i, qn, qd, first⟩, ⟨k, cursor⟩⟩ := d
    obtain ⟨h0, h1, h2, h3, h4, ⟨h5, h6, h7⟩, h8, h9⟩ := h
    dsimp only at *
    have hm : 2 * (first + k) + 1 ≤ e.states * (2 * (first + k) + 1) :=
      Nat.le_mul_of_pos_left _ h0
    have hm' : e.states * (2 * (first + k)) + e.states = e.states * (2 * (first + k) + 1) := by
      ring
  · exact h1.of_le (by omega)
  · exact h1.of_le (by omega)
  · exact ⟨h1.of_le (by omega), h2.of_le (by omega), fun _ => ⟨h5, h6, h7, h8.of_le (by omega)⟩⟩
  · intro a s' hs
    obtain ⟨-, ha, hfr, hmem⟩ := appended_stageTag hs
    refine ⟨⟨⟨h1.of_le (by omega), h1.of_le (by omega)⟩, h1, h2.of_le (by omega),
      fun _ => ⟨h5, h6, h7, h8.of_le (by omega)⟩⟩, fun _ _ _ => h9⟩

theorem appended_stageSampleStep {w : ℕ} {e : StageEnv} {i qn qd first k cursor : ℕ}
    {b : ℕ × ℕ} {s s' : Memory.State}
    (h : (b, s') ∈
      (runAt w (stageSampleStep ((e, i, qn, qd, first), (k, cursor))) s).support) :
    b.1 = k + 1 ∧ Appended e.stage cursor 2 s b.2 s' := by
  dsimp only [stageSampleStep] at h
  rw [runAt_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨⟨c, t⟩, hc, h⟩ := h
  dsimp only at h
  rw [runAt_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨⟨c', t'⟩, hc', h⟩ := h
  obtain ⟨rfl, rfl⟩ := mem_support_run_pure.mp h
  exact ⟨rfl, (appended_stageTag hc).trans (appended_stageTag hc')⟩

/-- The domain of `stageSourceStep`. -/
def StageSourceFits (w : ℕ) : (StageEnv × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((e, R, r, rates, bankMeta), (i, cursor)), s =>
    0 < e.states ∧ i < e.states ∧ Fits w (e.states + 1) ∧ Fits w e.stage ∧
      rates + 2 * i + 1 < e.stage ∧ bankMeta + 2 * (R * i + r) + 1 < e.stage ∧
      (1 ≤ s.mem (rates + 2 * i) * e.priorDen ∧ Fits w (s.mem (rates + 2 * i) * e.priorDen) ∧
        Fits w (e.priorNum * s.mem (rates + 2 * i + 1))) ∧
      (∀ k < s.mem (bankMeta + 2 * (R * i + r) + 1), e.wit + e.states *
        (2 * (s.mem (bankMeta + 2 * (R * i + r)) + k) + 1) + e.dest < e.stage) ∧
      Fits w (e.stage + cursor + 2 * s.mem (bankMeta + 2 * (R * i + r) + 1) + 2) ∧
      Fits w (s.mem (bankMeta + 2 * (R * i + r) + 1) + 1)

theorem realizes_stageSourceStep :
    RealizesRand .exact stageSourceStep WordEncoding.encode WordEncoding.encode StageSourceFits
      (fun d s => 5 * s.mem (d.1.2.2.2.2 + 2 * (d.1.2.1 * d.2.1 + d.1.2.2.1) + 1) + 4)
      (fun d s => 2 * s.mem (d.1.2.2.2.2 + 2 * (d.1.2.1 * d.2.1 + d.1.2.2.1) + 1)) := by
  realize [realizes_stageSampleStep]
  all_goals
    obtain ⟨⟨e, R, r, rates, bankMeta⟩, ⟨i, cursor⟩⟩ := d
    obtain ⟨h0, h1, h2, h3, h4, h5, ⟨h6, h7, h8⟩, h9, h10, h11⟩ := h
    dsimp only at *
  · exact h3.of_le (by omega)
  · exact h3.of_le (by omega)
  · exact h3.of_le (by omega)
  · exact h3.of_le (by omega)
  · exact h3.of_le (by omega)
  · intro j hj b s' hs
    obtain ⟨hb, happ⟩ := randIterate_inv (w := w) (body := stageSampleStep)
      (d := (e, i, s.mem (rates + 2 * i), s.mem (rates + 2 * i + 1),
        s.mem (bankMeta + 2 * (R * i + r))))
      (fun j b s' => b.1 = j ∧ Appended e.stage cursor (2 * j) s b.2 s')
      (fun j b t ⟨hb, ht⟩ b' t' hm => by
        obtain ⟨b1, b2⟩ := b
        dsimp only at hb
        subst hb
        obtain ⟨hb', happ⟩ := appended_stageSampleStep hm
        exact ⟨hb', (ht.trans happ).mono (by omega)⟩) j 0 (0, cursor) s
      ⟨rfl, Appended.refl _ _ _ _⟩ b s' hs
    obtain ⟨-, hle, -, -⟩ := happ
    obtain ⟨b1, b2⟩ := b
    simp only [Nat.zero_add] at hb hle
    subst hb
    have hw := h9 b1 hj
    refine ⟨h0, h3.of_le hw.le, h2, h1, hw, ⟨h6, h7, h8⟩, h10.of_le (by omega),
      h11.of_le (by omega)⟩
  · intro _ _ _
    exact h2.of_le (by omega)
  · simp only [memoryCost_read]
    omega

/-- The number of samples in the banks of replica `r` over the states `i < m`. -/
def bankTotal (mem : ℕ → ℕ) (m R r bankMeta : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, mem (bankMeta + 2 * (R * i + r) + 1)

theorem bankTotal_succ (mem : ℕ → ℕ) (m R r bankMeta : ℕ) :
    bankTotal mem (m + 1) R r bankMeta =
      bankTotal mem m R r bankMeta + mem (bankMeta + 2 * (R * m + r) + 1) :=
  Finset.sum_range_succ _ _

theorem le_bankTotal {mem : ℕ → ℕ} {m R r bankMeta i : ℕ} (hi : i < m) :
    mem (bankMeta + 2 * (R * i + r) + 1) ≤ bankTotal mem m R r bankMeta :=
  Finset.single_le_sum (f := fun i => mem (bankMeta + 2 * (R * i + r) + 1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)

theorem appended_stageSourceStep {w : ℕ} {e : StageEnv} {R r rates bankMeta i cursor : ℕ}
    {b : ℕ × ℕ} {s s' : Memory.State}
    (h : (b, s') ∈
      (runAt w (stageSourceStep ((e, R, r, rates, bankMeta), (i, cursor))) s).support) :
    b.1 = i + 1 ∧
      Appended e.stage cursor (2 * s.mem (bankMeta + 2 * (R * i + r) + 1)) s b.2 s' := by
  dsimp only [stageSourceStep] at h
  rw [mem_support_run_read_bind, mem_support_run_read_bind, mem_support_run_read_bind,
    mem_support_run_read_bind, mem_support_run_bind] at h
  obtain ⟨res, t, hres, h⟩ := h
  obtain ⟨rfl, rfl⟩ := mem_support_run_pure.mp h
  obtain ⟨-, happ⟩ := randIterate_inv (w := w) (body := stageSampleStep)
    (d := (e, i, s.mem (rates + 2 * i), s.mem (rates + 2 * i + 1),
      s.mem (bankMeta + 2 * (R * i + r))))
    (fun j b s' => b.1 = j ∧ Appended e.stage cursor (2 * j) s b.2 s')
    (fun j b t ⟨hb, ht⟩ b' t' hm => by
      obtain ⟨b1, b2⟩ := b
      dsimp only at hb
      subst hb
      obtain ⟨hb', happ⟩ := appended_stageSampleStep hm
      exact ⟨hb', (ht.trans happ).mono (by omega)⟩) _ 0 (0, cursor) s
    ⟨rfl, Appended.refl _ _ _ _⟩ res _ hres
  exact ⟨rfl, by simpa using happ⟩

/-- The domain of `stageReplica`: the domain of every source bank, and room for every
candidate tag. -/
def StageReplicaFits (w : ℕ) : StageEnv × ℕ × ℕ × ℕ × ℕ × ℕ → Memory.State → Prop
  | (e, R, r, rates, bankMeta, c), s =>
    0 < e.states ∧ Fits w (e.states + 1) ∧ Fits w e.stage ∧
      (∀ i < e.states, rates + 2 * i + 1 < e.stage ∧ bankMeta + 2 * (R * i + r) + 1 < e.stage ∧
        (1 ≤ s.mem (rates + 2 * i) * e.priorDen ∧ Fits w (s.mem (rates + 2 * i) * e.priorDen) ∧
          Fits w (e.priorNum * s.mem (rates + 2 * i + 1))) ∧
        ∀ k < s.mem (bankMeta + 2 * (R * i + r) + 1), e.wit + e.states *
          (2 * (s.mem (bankMeta + 2 * (R * i + r)) + k) + 1) + e.dest < e.stage) ∧
      Fits w (e.stage + c + 2 * bankTotal s.mem e.states R r bankMeta + 2) ∧
      Fits w (bankTotal s.mem e.states R r bankMeta + 1)

/-- The states reached by the source loop of a staging pass. -/
theorem stageSources_reached {w : ℕ} {e : StageEnv} {R r rates bankMeta c j : ℕ}
    {b : ℕ × ℕ} {s s' : Memory.State} (hj : j ≤ e.states)
    (hr : ∀ i < e.states, bankMeta + 2 * (R * i + r) + 1 < e.stage)
    (h : (b, s') ∈
      (runAt w (randIterate stageSourceStep (e, R, r, rates, bankMeta) j (0, c)) s).support) :
    b.1 = j ∧ Appended e.stage c (2 * bankTotal s.mem j R r bankMeta) s b.2 s' := by
  have := randIterate_inv (w := w) (body := stageSourceStep) (d := (e, R, r, rates, bankMeta))
    (fun k b t => k ≤ e.states → b.1 = k ∧ Appended e.stage c (2 * bankTotal s.mem k R r bankMeta)
      s b.2 t)
    (fun k b t hI b' t' hm hk => by
      obtain ⟨hb, happ⟩ := hI (by omega)
      obtain ⟨b1, b2⟩ := b
      dsimp only at hb
      subst hb
      obtain ⟨hb', happ'⟩ := appended_stageSourceStep hm
      have hlen : t.mem (bankMeta + 2 * (R * b1 + r) + 1) =
          s.mem (bankMeta + 2 * (R * b1 + r) + 1) :=
        happ.2.2.2 _ (by have := hr b1 (by omega); have := happ.1; omega)
      rw [hlen] at happ'
      refine ⟨hb', (happ.trans happ').mono ?_⟩
      rw [bankTotal_succ]
      omega) j 0 (0, c) s (fun _ => ⟨rfl, by simpa [bankTotal] using Appended.refl _ _ 0 s⟩) b s' h
  simpa using this (by omega)

theorem realizes_stageReplica :
    RealizesRand .exact stageReplica WordEncoding.encode WordEncoding.encode StageReplicaFits
      (fun d s => d.1.states * (5 * bankTotal s.mem d.1.states d.2.1 d.2.2.1 d.2.2.2.2.1 + 5))
      (fun d s => d.1.states * (2 * bankTotal s.mem d.1.states d.2.1 d.2.2.1 d.2.2.2.2.1)) := by
  realize [realizes_stageSourceStep]
  all_goals
    obtain ⟨e, R, r, rates, bankMeta, c⟩ := d
    obtain ⟨h0, h1, h2, hi, h3, h4⟩ := h
    dsimp only at *
  · intro j hj b s' hs
    obtain ⟨hb, happ⟩ := stageSources_reached hj.le (fun i hi' => (hi i hi').2.1) hs
    obtain ⟨b1, b2⟩ := b
    dsimp only at hb happ
    subst hb
    obtain ⟨hr1, hr2, ⟨hp1, hp2, hp3⟩, hw⟩ := hi b1 hj
    obtain ⟨hc1, hc2, -, hmem⟩ := happ
    have hsame : ∀ a < e.stage, s'.mem a = s.mem a := fun a ha => hmem a (by omega)
    have hlen := le_bankTotal (mem := s.mem) (R := R) (r := r) (bankMeta := bankMeta) hj
    have hpre : bankTotal s.mem b1 R r bankMeta + s.mem (bankMeta + 2 * (R * b1 + r) + 1) ≤
        bankTotal s.mem e.states R r bankMeta := by
      rw [← bankTotal_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)
    refine ⟨h0, hj, h1, h2, hr1, hr2, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hsame _ (by omega)]; exact hp1
    · rw [hsame _ (by omega)]; exact hp2
    · rw [hsame _ (by omega)]; exact hp3
    · intro k hk
      rw [hsame (bankMeta + 2 * (R * b1 + r) + 1) hr2] at hk
      rw [hsame (bankMeta + 2 * (R * b1 + r)) (by omega)]
      exact hw k hk
    · rw [hsame (bankMeta + 2 * (R * b1 + r) + 1) hr2]
      exact h3.of_le (by omega)
    · rw [hsame (bankMeta + 2 * (R * b1 + r) + 1) hr2]
      exact h4.of_le (by omega)
  · refine Nat.mul_le_mul_left _ (Nat.succ_le_succ (Finset.sup_le fun j hj => pathMax_le
      fun b s' hs => ?_))
    rw [Finset.mem_range] at hj
    obtain ⟨hb, happ⟩ := stageSources_reached hj.le (fun i hi' => (hi i hi').2.1) hs
    rw [hb, happ.2.2.2 _ (by have := (hi j hj).2.1; omega)]
    have := le_bankTotal (mem := s.mem) (R := R) (r := r) (bankMeta := bankMeta) hj
    omega
  · refine Nat.mul_le_mul_left _ (Finset.sup_le fun j hj => pathMax_le fun b s' hs => ?_)
    rw [Finset.mem_range] at hj
    obtain ⟨hb, happ⟩ := stageSources_reached hj.le (fun i hi' => (hi i hi').2.1) hs
    rw [hb, happ.2.2.2 _ (by have := (hi j hj).2.1; omega)]
    have := le_bankTotal (mem := s.mem) (R := R) (r := r) (bankMeta := bankMeta) hj
    omega

/-- The domain of `finishStep`. -/
def FinishStepFits (w : ℕ) : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((src, out, nn, nd, pn, pd), (k, cursor)), _ =>
    Fits w (src + k + 1) ∧ 1 ≤ pn * nd ∧ Fits w (pn * nd) ∧ Fits w (nn * pd) ∧
      Fits w (out + cursor + 1)

theorem realizes_finishStep :
    RealizesRand .exact finishStep WordEncoding.encode WordEncoding.encode FinishStepFits
      (fun _ _ => 2) (fun _ _ => 1) := by
  realize [realizes_thinTag]
  all_goals
    obtain ⟨⟨src, out, nn, nd, pn, pd⟩, ⟨k, cursor⟩⟩ := d
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    dsimp only at *
  · exact h1.of_le (by omega)
  · exact ⟨h2, h3, h4, h5⟩
  · intro _ _ _
    exact h1.of_le (by omega)

theorem appended_finishStep {w : ℕ} {src out nn nd pn pd k cursor : ℕ} {b : ℕ × ℕ}
    {s s' : Memory.State}
    (h : (b, s') ∈
      (runAt w (finishStep ((src, out, nn, nd, pn, pd), (k, cursor))) s).support) :
    b.1 = k + 1 ∧ Appended out cursor 1 s b.2 s' := by
  dsimp only [finishStep] at h
  rw [mem_support_run_read_bind, mem_support_run_bind] at h
  obtain ⟨c, t, hc, h⟩ := h
  obtain ⟨rfl, rfl⟩ := mem_support_run_pure.mp h
  exact ⟨rfl, appended_thinTag hc⟩

/-- The domain of `finishSlice`: the staged slice lies below the output area, the coin's
products fit, and there is room for every staged tag. -/
def FinishSliceFits (w : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Memory.State → Prop
  | (src, len, out, nn, nd, pn, pd, c), _ =>
    src + len ≤ out ∧ 1 ≤ pn * nd ∧ Fits w (pn * nd) ∧ Fits w (nn * pd) ∧
      Fits w (out + c + len + 1)

theorem realizes_finishSlice :
    RealizesRand .exact finishSlice WordEncoding.encode WordEncoding.encode FinishSliceFits
      (fun d _ => 3 * d.2.1) (fun d _ => d.2.1) := by
  realize [realizes_finishStep]
  obtain ⟨src, len, out, nn, nd, pn, pd, c⟩ := d
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at *
  intro j hj b s' hs
  obtain ⟨hb, happ⟩ := randIterate_inv (w := w) (body := finishStep)
    (d := (src, out, nn, nd, pn, pd)) (fun j b s' => b.1 = j ∧ Appended out c j s b.2 s')
    (fun j b t ⟨hb, ht⟩ b' t' hm => by
      obtain ⟨b1, b2⟩ := b
      dsimp only at hb
      subst hb
      obtain ⟨hb', happ⟩ := appended_finishStep hm
      exact ⟨hb', ht.trans happ⟩) j 0 (0, c) s ⟨rfl, Appended.refl _ _ _ _⟩ b s' hs
  obtain ⟨-, hle, -, -⟩ := happ
  rw [Nat.zero_add] at hb
  exact ⟨h5.of_le (by omega), h2, h3, h4, h5.of_le (by omega)⟩

/-! ## Admissibility of the thinning passes -/

theorem valid_thinTag {w base tag pn pd qn qd cursor : ℕ} {s : Memory.State}
    (ha : base + cursor < s.frontier) (ht : Fits w tag) :
    RandValid w (thinTag (base, tag, pn, pd, qn, qd, cursor)) s := by
  dsimp only [thinTag]
  refine randValid_coinWord_bind fun i _ => ?_
  split_ifs
  · exact randValid_write_bind ha ht (randValid_pure _ _)
  · exact randValid_pure _ _

theorem valid_stageTag {w : ℕ} {e : StageEnv} {i qn qd tag cursor : ℕ} {s : Memory.State}
    (hr : e.wit + e.states * tag + e.dest < s.frontier) (ha : e.stage + cursor < s.frontier)
    (ht : Fits w tag) : RandValid w (stageTag (e, i, qn, qd, tag, cursor)) s := by
  dsimp only [stageTag]
  refine randValid_read_bind hr ?_
  split_ifs
  · exact valid_thinTag ha ht
  · exact randValid_pure _ _

/-- A staging pass is admissible when its reads lie below the output area and its candidate
tags fit below the frontier. -/
theorem valid_stageReplica {w : ℕ} {e : StageEnv} {R r rates bankMeta c : ℕ} {s : Memory.State}
    (h : StageReplicaFits w (e, R, r, rates, bankMeta, c) s)
    (hc : e.stage + c + 2 * bankTotal s.mem e.states R r bankMeta < s.frontier) :
    RandValid w (stageReplica (e, R, r, rates, bankMeta, c)) s := by
  obtain ⟨h0, h1, h2, hi, h3, h4⟩ := h
  dsimp only [stageReplica]
  refine randValid_bind ?_ fun _ _ _ => randValid_pure _ _
  refine randValid_randIterate (fun j b t => b.1 = j ∧
      Appended e.stage c (2 * bankTotal s.mem j R r bankMeta) s b.2 t) e.states
    (fun j hj b t hI => ?_) e.states 0 (0, c) s (by omega)
    ⟨rfl, by simpa [bankTotal] using Appended.refl _ _ 0 s⟩
  obtain ⟨hb, happ⟩ := hI
  obtain ⟨b1, b2⟩ := b
  dsimp only at hb happ
  subst hb
  have happ0 := happ
  obtain ⟨hr1, hr2, -, hw⟩ := hi b1 hj
  obtain ⟨hc1, hc2, htf, hmem⟩ := happ
  have hsame : ∀ a < e.stage, t.mem a = s.mem a := fun a ha => hmem a (by omega)
  have hpre : bankTotal s.mem b1 R r bankMeta + s.mem (bankMeta + 2 * (R * b1 + r) + 1) ≤
      bankTotal s.mem e.states R r bankMeta := by
    rw [← bankTotal_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)
  refine ⟨?_, fun b' t' hm => ?_⟩
  · dsimp only [stageSourceStep]
    refine randValid_read_bind (by omega) (randValid_read_bind (by omega)
      (randValid_read_bind (by omega) (randValid_read_bind (by omega) ?_)))
    refine randValid_bind ?_ fun _ _ _ => randValid_pure _ _
    rw [hsame _ hr2, hsame (bankMeta + 2 * (R * b1 + r)) (by omega)]
    refine randValid_randIterate (fun k b u => b.1 = k ∧ Appended e.stage b2 (2 * k) t b.2 u)
      (s.mem (bankMeta + 2 * (R * b1 + r) + 1)) (fun k hk b u hJ => ?_)
      (s.mem (bankMeta + 2 * (R * b1 + r) + 1)) 0 (0, b2) t (by omega) ⟨rfl, Appended.refl _ _ _ _⟩
    obtain ⟨hb, happ'⟩ := hJ
    obtain ⟨k1, k2⟩ := b
    dsimp only at hb happ'
    subst hb
    have happ1 := happ'
    obtain ⟨-, hk2, huf, -⟩ := happ'
    have hw0 := hw k1 hk
    have hpos : 2 * (s.mem (bankMeta + 2 * (R * b1 + r)) + k1) + 1 ≤
        e.states * (2 * (s.mem (bankMeta + 2 * (R * b1 + r)) + k1) + 1) :=
      Nat.le_mul_of_pos_left _ h0
    have hm' : e.states * (2 * (s.mem (bankMeta + 2 * (R * b1 + r)) + k1)) + e.states =
        e.states * (2 * (s.mem (bankMeta + 2 * (R * b1 + r)) + k1) + 1) := by ring
    refine ⟨?_, fun b' u' hm' => ?_⟩
    · dsimp only [stageSampleStep]
      refine randValid_bind (valid_stageTag (by omega) (by omega) (h2.of_le (by omega)))
        fun a u'' ha => ?_
      obtain ⟨-, ha2, huf', -⟩ := appended_stageTag ha
      exact randValid_bind (valid_stageTag (by omega) (by omega) (h2.of_le (by omega)))
        fun _ _ _ => randValid_pure _ _
    · obtain ⟨hb', happ''⟩ := appended_stageSampleStep hm'
      exact ⟨hb', (happ1.trans happ'').mono (by omega)⟩
  · obtain ⟨hb', happ'⟩ := appended_stageSourceStep hm
    rw [hsame _ hr2] at happ'
    refine ⟨hb', (happ0.trans happ').mono ?_⟩
    rw [bankTotal_succ]
    omega

/-- A second pass is admissible when the staged slice lies below the output area, which fits
below the frontier, and the staged tags fit a word. -/
theorem valid_finishSlice {w src len out nn nd pn pd c : ℕ} {s : Memory.State}
    (hsrc : src + len ≤ out) (hout : out + c + len < s.frontier)
    (htags : ∀ k < len, Fits w (s.mem (src + k))) :
    RandValid w (finishSlice (src, len, out, nn, nd, pn, pd, c)) s := by
  dsimp only [finishSlice]
  refine randValid_bind ?_ fun _ _ _ => randValid_pure _ _
  refine randValid_randIterate (fun k b u => b.1 = k ∧ Appended out c k s b.2 u) len
    (fun k hk b u hJ => ?_) len 0 (0, c) s (by omega) ⟨rfl, Appended.refl _ _ _ _⟩
  obtain ⟨hb, happ⟩ := hJ
  obtain ⟨k1, k2⟩ := b
  dsimp only at hb happ
  subst hb
  have happ1 := happ
  obtain ⟨-, hk2, huf, hmem⟩ := happ
  refine ⟨?_, fun b' u' hm => ?_⟩
  · dsimp only [finishStep]
    refine randValid_read_bind (by omega) ?_
    rw [hmem _ (by omega)]
    exact randValid_bind (valid_thinTag (by omega) (htags k1 hk)) fun _ _ _ => randValid_pure _ _
  · obtain ⟨hb', happ'⟩ := appended_finishStep hm
    exact ⟨hb', happ1.trans happ'⟩

end Cslib.Complexity.SharpNFA.Client
