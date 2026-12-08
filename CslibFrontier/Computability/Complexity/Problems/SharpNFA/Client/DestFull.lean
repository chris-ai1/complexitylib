/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.DestCert
import CslibFrontier.Tactic.RealizeRand

/-!
# The certificate of a whole destination step

The staging and finishing loops of a destination step are charged along potentials: a replica's
pass costs in proportion to its own banks (staging) or its own staged slice (finishing), and the
potentials are the samples of the remaining replicas. Charging every replica the maximum instead
would multiply the cost of a destination by the number of replicas.

## Main results

* `realizes_stageLoop`, `realizes_finishLoop`: the two loops, with amortized budgets.
-/

@[expose] public section

-- These certificates charge loop environment setup before entering the loop.
set_option realize.stageLoopEnv true

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## The staging loop -/

/-- The samples in the banks of the replicas `r, …, R - 1`. -/
def restTotal (mem : ℕ → ℕ) (m R r bankMeta : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico r R, bankTotal mem m R i bankMeta

theorem restTotal_of_lt {mem : ℕ → ℕ} {m R r bankMeta : ℕ} (hr : r < R) :
    restTotal mem m R r bankMeta =
      bankTotal mem m R r bankMeta + restTotal mem m R (r + 1) bankMeta := by
  rw [restTotal, restTotal, Finset.sum_eq_sum_Ico_succ_bot hr]

theorem bankTotal_congr {mem mem' : ℕ → ℕ} {m R r bankMeta : ℕ}
    (h : ∀ i < m, mem' (bankMeta + 2 * (R * i + r) + 1) = mem (bankMeta + 2 * (R * i + r) + 1)) :
    bankTotal mem' m R r bankMeta = bankTotal mem m R r bankMeta :=
  Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)

/-- A staging pass in its domain stays in it at a smaller cursor and at a memory that agrees
below the staging area. -/
theorem StageReplicaFits.of_le {w : ℕ} {e : StageEnv} {R r rates bankMeta c c' : ℕ}
    {s t : Memory.State} (h : StageReplicaFits w (e, R, r, rates, bankMeta, c') s) (hc : c ≤ c')
    (hmem : ∀ a < e.stage, t.mem a = s.mem a) :
    StageReplicaFits w (e, R, r, rates, bankMeta, c) t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hbt : bankTotal t.mem e.states R r bankMeta = bankTotal s.mem e.states R r bankMeta :=
    bankTotal_congr fun i hi => hmem _ (h4 i hi).2.1
  refine ⟨h1, h2, h3, fun i hi => ?_, h5.of_le (by omega), hbt ▸ h6⟩
  obtain ⟨ha, hb, hc', hd⟩ := h4 i hi
  rw [hmem _ (by omega), hmem _ ha, hmem _ (by omega),
    hmem (bankMeta + 2 * (R * i + r)) (by omega)]
  exact ⟨ha, hb, hc', hd⟩

/-- The outcomes of a staging step: the next replica, a cursor advanced by at most twice the
replica's samples, and memory unchanged below the staging area. -/
theorem destStageStep_outcome {w : ℕ} {e : StageEnv} {R rates bankMeta sm r c : ℕ}
    {b : ℕ × ℕ} {s s' : Memory.State} (hsm : e.stage ≤ sm)
    (hr : ∀ i < e.states, bankMeta + 2 * (R * i + r) + 1 < e.stage)
    (h : (b, s') ∈ (runAt w (destStageStep ((e, R, rates, bankMeta, sm), (r, c))) s).support) :
    b.1 = r + 1 ∧ c ≤ b.2 ∧ b.2 ≤ c + 2 * bankTotal s.mem e.states R r bankMeta ∧
      s'.frontier = s.frontier ∧ ∀ a < e.stage, s'.mem a = s.mem a := by
  dsimp only [destStageStep] at h
  rw [mem_support_run_bind] at h
  obtain ⟨c', t, hc', h⟩ := h
  have happ := appended_stageReplica hr hc'
  rw [mem_support_run_write_bind, mem_support_run_write_bind, mem_support_run_pure] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, happ.1, happ.2.1, happ.2.2.1, fun a ha => ?_⟩
  dsimp only
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  exact happ.2.2.2 a (by omega)

/-- The domain of the staging loop from replica `r₀` with cursor `c₀` up to the last replica:
every replica's pass is in its domain at the largest cursor it can start from. -/
def StageLoopFits (w : ℕ) :
    ((StageEnv × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | (((e, R, rates, bankMeta, sm), (r₀, c₀)), fuel), s =>
    r₀ + fuel = R ∧ e.stage ≤ sm ∧ Fits w (sm + 2 * R + 1) ∧
      ∀ r, r₀ ≤ r → r < R → StageReplicaFits w (e, R, r, rates, bankMeta,
        c₀ + 2 * ∑ i ∈ Finset.Ico r₀ r, bankTotal s.mem e.states R i bankMeta) s

theorem realizes_stageLoop :
    RealizesRand .exact
      (fun x : ((StageEnv × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
        randIterate destStageStep x.1.1 x.2 x.1.2)
      WordEncoding.encode WordEncoding.encode StageLoopFits
      (fun x s => x.2 * (5 * x.1.1.1.states + 3) +
        x.1.1.1.states * (5 * restTotal s.mem x.1.1.1.states x.1.1.2.1 x.1.2.1 x.1.1.2.2.2.1))
      (fun x s => x.1.1.1.states *
        (2 * restTotal s.mem x.1.1.1.states x.1.1.2.1 x.1.2.1 x.1.1.2.2.2.1)) := by
  refine (RealizesRand.iteratePotentialAt (D := id) WordEncoding.encode WordEncoding.encode
    (fun _ _ => rfl)
    (fun x s => x.1.1.states * (5 * restTotal s.mem x.1.1.states x.1.2.1 x.2.1 x.1.2.2.2.1))
    (fun x s => x.1.1.states * (2 * restTotal s.mem x.1.1.states x.1.2.1 x.2.1 x.1.2.2.2.1))
    (fun x _ => 5 * x.1.1.1.states + 2) (fun _ _ => 0) realizes_destStageStep).consequence ?_
  rintro w ⟨⟨⟨e, R, rates, bankMeta, sm⟩, ⟨r₀, c₀⟩⟩, fuel⟩ s - - ⟨hR, hsm, hfit, hfits⟩
  refine ⟨?_, le_rfl, by simp⟩
  have hinv := forall_reached_of_inv (w := w) (body := destStageStep)
    (d := (e, R, rates, bankMeta, sm)) (n := fuel) (a := (r₀, c₀)) (s := s)
    (fun j b t => j ≤ fuel → b.1 = r₀ + j ∧ c₀ ≤ b.2 ∧
      b.2 ≤ c₀ + 2 * ∑ i ∈ Finset.Ico r₀ (r₀ + j), bankTotal s.mem e.states R i bankMeta ∧
      t.frontier = s.frontier ∧ ∀ a < e.stage, t.mem a = s.mem a)
    (fun b t => b.1 < R ∧ c₀ ≤ b.2 ∧
      b.2 ≤ c₀ + 2 * ∑ i ∈ Finset.Ico r₀ b.1, bankTotal s.mem e.states R i bankMeta ∧
      r₀ ≤ b.1 ∧ ∀ a < e.stage, t.mem a = s.mem a)
    (fun _ => ⟨rfl, le_rfl, by simp, rfl, fun _ _ => rfl⟩)
    (fun j b t hI b' t' hm hj => by
      obtain ⟨hb1, hc0, hb2, htf, hmem⟩ := hI (by omega)
      obtain ⟨b1, b2⟩ := b
      dsimp only at hb1 hb2 hc0
      subst hb1
      have hr := (hfits (r₀ + j) (by omega) (by omega)).2.2.2.1
      obtain ⟨h1, h2, h3, h4, h5⟩ := destStageStep_outcome hsm (fun i hi => (hr i hi).2.1) hm
      have hbt : bankTotal t.mem e.states R (r₀ + j) bankMeta =
          bankTotal s.mem e.states R (r₀ + j) bankMeta :=
        bankTotal_congr fun i hi => hmem _ (hr i hi).2.1
      refine ⟨by omega, by omega, ?_, h4.trans htf, fun a ha => (h5 a ha).trans (hmem a ha)⟩
      rw [show r₀ + (j + 1) = r₀ + j + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      omega)
    (fun j hj b t hI => by
      obtain ⟨hb1, hc0, hb2, -, hmem⟩ := hI hj.le
      exact ⟨by omega, hc0, hb1 ▸ hb2, by omega, hmem⟩)
  intro j hj b t hm
  obtain ⟨hbR, hc0, hb2, hr0, hmem⟩ := hinv j hj b t hm
  obtain ⟨r, c⟩ := b
  dsimp only at hbR hc0 hb2 hr0
  have hF := (hfits r hr0 hbR).of_le hb2 hmem
  refine ⟨⟨hF, hfit.of_le (by omega), hfit.of_le (by omega)⟩, fun b' t' hm' => ?_⟩
  obtain ⟨h1, -, -, -, h5⟩ := destStageStep_outcome hsm (fun i hi => (hF.2.2.2.1 i hi).2.1) hm'
  obtain ⟨b1', b2'⟩ := b'
  dsimp only at h1 ⊢
  subst h1
  have hrest : restTotal t'.mem e.states R (r + 1) bankMeta =
      restTotal t.mem e.states R (r + 1) bankMeta :=
    Finset.sum_congr rfl fun i hi => bankTotal_congr fun k hk => h5 _ (by
      have := (hfits i (by have := Finset.mem_Ico.mp hi; omega)
        (Finset.mem_Ico.mp hi).2).2.2.2.1 k hk
      exact this.2.1)
  rw [hrest, restTotal_of_lt hbR]
  constructor <;> nlinarith

/-! ## The finishing loop -/

/-- The staged slice lengths of the replicas `r, …, R - 1`. -/
def restLen (mem : ℕ → ℕ) (stageMeta r R : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico r R, mem (stageMeta + 2 * i + 1)

theorem restLen_of_lt {mem : ℕ → ℕ} {stageMeta r R : ℕ} (hr : r < R) :
    restLen mem stageMeta r R = mem (stageMeta + 2 * r + 1) + restLen mem stageMeta (r + 1) R := by
  rw [restLen, restLen, Finset.sum_eq_sum_Ico_succ_bot hr]

/-- A finishing step in its domain stays in it at smaller counters and at a memory that agrees
between the witness rows and the retained tags. -/
theorem DestFinishFits.of_le {w : ℕ} {e : FinEnv} {j nn nd pn pd r cnt tot cnt' tot' : ℕ}
    {s t : Memory.State} (h : DestFinishFits w ((e, j, nn, nd, pn, pd), (r, cnt', tot')) s)
    (hc : cnt ≤ cnt') (ht : tot ≤ tot') (hws : e.wit ≤ e.stage) (hwm : e.stage ≤ e.stageMeta)
    (hsm : e.stageMeta + 2 * r + 1 < e.finish) (hf : t.frontier = s.frontier)
    (hmem : ∀ a, e.wit ≤ a → a < e.finish → t.mem a = s.mem a) :
    DestFinishFits w ((e, j, nn, nd, pn, pd), (r, cnt, tot)) t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hsrc := h2.1
  have hst : e.wit ≤ e.stageMeta := by omega
  have e1 : t.mem (e.stageMeta + 2 * r) = s.mem (e.stageMeta + 2 * r) := hmem _ (by omega)
    (by omega)
  have e2 : t.mem (e.stageMeta + 2 * r + 1) = s.mem (e.stageMeta + 2 * r + 1) :=
    hmem _ (by omega) hsm
  have hm : e.states * (cnt + s.mem (e.stageMeta + 2 * r + 1)) ≤
      e.states * (cnt' + s.mem (e.stageMeta + 2 * r + 1)) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨h1, ?_, ?_, fun k hk => ?_, ?_, ?_, ?_, h8, h9⟩
  · rw [e1, e2]; exact h2
  · rw [e2]; omega
  · rw [e2] at hk
    rw [e1, hmem (e.stage + s.mem (e.stageMeta + 2 * r) + k) (by omega) (by omega)]
    exact h4 k hk
  · rw [e2, hf]; exact h5
  · rw [e2]; exact h6.of_le (by omega)
  · rw [e2]; exact h7.of_le (by omega)

/-- The outcomes of a finishing step: the next replica, counters advanced by the number of
retained tags, at most the staged slice, and memory unchanged from the witness rows up to the
retained tags. -/
theorem destFinishStep_outcome {w : ℕ} {e : FinEnv} {j nn nd pn pd r cnt tot : ℕ}
    {b : ℕ × ℕ × ℕ} {s s' : Memory.State}
    (h : DestFinishFits w ((e, j, nn, nd, pn, pd), (r, cnt, tot)) s)
    (hmeta : e.newMeta + 2 * (e.replicas * j + r) + 1 < e.wit) (hfront : Fits w s.frontier)
    (hm : (b, s') ∈ (runAt w (destFinishStep ((e, j, nn, nd, pn, pd), (r, cnt, tot)))
      s).support) :
    ∃ c ≤ s.mem (e.stageMeta + 2 * r + 1), b = (r + 1, cnt + c, tot + c) ∧
      s'.frontier = s.frontier ∧ ∀ a, e.wit ≤ a → a < e.finish → s'.mem a = s.mem a := by
  have h' := h
  obtain ⟨-, h2, h3, -, -, -, -, -, -⟩ := h
  dsimp only [destFinishStep] at hm
  rw [mem_support_run_read_bind, mem_support_run_read_bind, mem_support_run_bind] at hm
  obtain ⟨c, t, hc, hm⟩ := hm
  obtain ⟨hle, hcf⟩ := copyFits_of_finishSlice h' hc
  obtain ⟨⟨-, -, htf, hbelow⟩, -⟩ := finishSlice_outcome h2.1 hc
  rw [mem_support_run_liftRight_bind] at hm
  have hcopy := (copyRetained_spec hcf (htf ▸ hfront)).2
  obtain ⟨-, -, ⟨-, hmod⟩, -, hcf'⟩ := framedTriple_iff_realization.mp hcopy
  rw [mem_support_run_write_bind, mem_support_run_write_bind, mem_support_run_pure] at hm
  obtain ⟨rfl, rfl⟩ := hm
  refine ⟨c, hle, rfl, hcf'.1.trans htf, fun a ha1 ha2 => ?_⟩
  dsimp only
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hcm : e.newCache + e.states * (cnt + c) ≤ e.wit := hcf.1
  rw [hmod a (by have := h'.2.2.2.2.1; omega) (fun ha => by
    have := (Set.mem_Ico.mp ha).2; omega)]
  exact hbelow a (by omega)

/-- The domain of the finishing loop from replica `r₀` with counters `cnt₀, tot₀` up to the
last replica: every replica's step is in its domain at the largest counters it can start from. -/
def FinishLoopFits (w : ℕ) :
    ((FinEnv × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ → Memory.State → Prop
  | (((e, j, nn, nd, pn, pd), (r₀, cnt₀, tot₀)), fuel), s =>
    r₀ + fuel = e.replicas ∧ e.wit ≤ e.stage ∧ e.stage ≤ e.stageMeta ∧
      e.stageMeta + 2 * e.replicas ≤ e.finish ∧
      e.newMeta + 2 * (e.replicas * j + e.replicas) ≤ e.wit ∧
      ∀ r, r₀ ≤ r → r < e.replicas → DestFinishFits w ((e, j, nn, nd, pn, pd),
        (r, cnt₀ + restLen s.mem e.stageMeta r₀ r, tot₀ + restLen s.mem e.stageMeta r₀ r)) s

theorem realizes_finishLoop :
    RealizesRand .exact
      (fun x : ((FinEnv × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ =>
        randIterate destFinishStep x.1.1 x.2 x.1.2)
      WordEncoding.encode WordEncoding.encode FinishLoopFits
      (fun x s => x.2 * 5 +
        (3 * x.1.1.1.states + 6) * restLen s.mem x.1.1.1.stageMeta x.1.2.1 x.1.1.1.replicas)
      (fun x s => restLen s.mem x.1.1.1.stageMeta x.1.2.1 x.1.1.1.replicas) := by
  refine (RealizesRand.iteratePotentialAt (D := id) WordEncoding.encode WordEncoding.encode
    (fun _ _ => rfl)
    (fun x s => (3 * x.1.1.states + 6) * restLen s.mem x.1.1.stageMeta x.2.1 x.1.1.replicas)
    (fun x s => restLen s.mem x.1.1.stageMeta x.2.1 x.1.1.replicas)
    (fun _ _ => 4) (fun _ _ => 0) realizes_destFinishStep).consequence ?_
  rintro w ⟨⟨⟨e, j, nn, nd, pn, pd⟩, ⟨r₀, cnt₀, tot₀⟩⟩, fuel⟩ s - hwf
    ⟨hR, hws, hwm, hsf, hnm, hfits⟩
  refine ⟨?_, le_rfl, by simp⟩
  have hfront := hwf.frontier_fits
  have hinv := forall_reached_of_inv (w := w) (body := destFinishStep)
    (d := (e, j, nn, nd, pn, pd)) (n := fuel) (a := (r₀, cnt₀, tot₀)) (s := s)
    (fun k b t => k ≤ fuel → b.1 = r₀ + k ∧ cnt₀ ≤ b.2.1 ∧
      b.2.1 ≤ cnt₀ + restLen s.mem e.stageMeta r₀ (r₀ + k) ∧ tot₀ ≤ b.2.2 ∧
      b.2.2 ≤ tot₀ + restLen s.mem e.stageMeta r₀ (r₀ + k) ∧
      t.frontier = s.frontier ∧ ∀ a, e.wit ≤ a → a < e.finish → t.mem a = s.mem a)
    (fun b t => r₀ ≤ b.1 ∧ b.1 < e.replicas ∧
      b.2.1 ≤ cnt₀ + restLen s.mem e.stageMeta r₀ b.1 ∧
      b.2.2 ≤ tot₀ + restLen s.mem e.stageMeta r₀ b.1 ∧
      t.frontier = s.frontier ∧ ∀ a, e.wit ≤ a → a < e.finish → t.mem a = s.mem a)
    (fun _ => ⟨rfl, le_rfl, by simp [restLen], le_rfl, by simp [restLen], rfl,
      fun _ _ _ => rfl⟩)
    (fun k b t hI b' t' hm hk => by
      obtain ⟨hb1, hc0, hc1, ht0, ht1, htf, hmem⟩ := hI (by omega)
      obtain ⟨b1, b2, b3⟩ := b
      dsimp only at hb1 hc0 hc1 ht0 ht1
      subst hb1
      have hF := (hfits (r₀ + k) (by omega) (by omega)).of_le hc1 ht1 hws hwm (by omega) htf hmem
      obtain ⟨c, hc, rfl, htf', hmem'⟩ := destFinishStep_outcome hF
        (by have := Nat.mul_le_mul_left e.replicas (show j * 1 ≤ j from by omega); omega)
        (htf ▸ hfront) hm
      have hlen : t.mem (e.stageMeta + 2 * (r₀ + k) + 1) =
          s.mem (e.stageMeta + 2 * (r₀ + k) + 1) := hmem _ (by omega) (by omega)
      rw [hlen] at hc
      have hsum : restLen s.mem e.stageMeta r₀ (r₀ + (k + 1)) =
          restLen s.mem e.stageMeta r₀ (r₀ + k) + s.mem (e.stageMeta + 2 * (r₀ + k) + 1) := by
        rw [restLen, show r₀ + (k + 1) = r₀ + k + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
        rfl
      dsimp only
      refine ⟨by omega, by omega, by omega, by omega, by omega, htf'.trans htf,
        fun a ha1 ha2 => (hmem' a ha1 ha2).trans (hmem a ha1 ha2)⟩)
    (fun k hk b t hI => by
      obtain ⟨hb1, -, hc1, -, ht1, htf, hmem⟩ := hI hk.le
      exact ⟨by omega, by omega, hb1 ▸ hc1, hb1 ▸ ht1, htf, hmem⟩)
  intro k hk b t hm
  obtain ⟨hr0, hrR, hc1, ht1, htf, hmem⟩ := hinv k hk b t hm
  obtain ⟨r, cnt, tot⟩ := b
  dsimp only at hr0 hrR hc1 ht1
  have hF := (hfits r hr0 hrR).of_le hc1 ht1 hws hwm (by omega) htf hmem
  refine ⟨hF, fun b' t' hm' => ?_⟩
  obtain ⟨c, hc, rfl, -, hmem'⟩ := destFinishStep_outcome hF
    (by have := Nat.mul_le_mul_left e.replicas (show j * 1 ≤ j from by omega); omega)
    (htf ▸ hfront) hm'
  have hrest : restLen t'.mem e.stageMeta (r + 1) e.replicas =
      restLen t.mem e.stageMeta (r + 1) e.replicas :=
    Finset.sum_congr rfl fun i hi => hmem' _ (by omega)
      (by have := (Finset.mem_Ico.mp hi).2; omega)
  rw [hrest, restLen_of_lt hrR]
  constructor <;> nlinarith

/-! ## A destination step -/

/-- The domain of a destination step: its coupling precondition at some sample count, and room
for the cumulative total. -/
def DestFits (w : ℕ) : DestEnv × ℕ × ℕ × ℕ → Memory.State → Prop
  | (e, j, cnt, tot), s => ∃ count B, DestPre w e j cnt count B s ∧ Fits w (tot + 2 * count)

/-- The samples in all banks of the current layer. -/
abbrev layerSamples (mem : ℕ → ℕ) (e : DestEnv) : ℕ :=
  replicaTotal mem e.states e.replicas e.replicas e.oldMeta

/-- The time budget of a destination step. -/
@[irreducible] def destTime (e : DestEnv) (mem : ℕ → ℕ) : ℕ :=
  32 * (e.states + 1) * (layerSamples mem e + e.replicas + e.gamma * e.gamma + 1)

/-- The first-stage rate of a destination step in the form its client computes it. -/
abbrev destMin (mem : ℕ → ℕ) (e : DestEnv) (j : ℕ) : Rate :=
  minimumFold (fun i => mem (e.liveRow + i) ≠ 0 &&
    (mem (e.colF + e.states * j + i) ≠ 0 || mem (e.colT + e.states * j + i) ≠ 0))
    (storedRate mem e.oldRates) e.states

/-- The staging environment of a destination step. -/
abbrev destStageEnv (mem : ℕ → ℕ) (e : DestEnv) (j : ℕ) : StageEnv :=
  ⟨e.states, j, e.wit, e.stage, (destMin mem e j).num, (destMin mem e j).den⟩

theorem destMin_le {w : ℕ} {e : DestEnv} {j cnt count B : ℕ} {s : Memory.State}
    (h : DestPre w e j cnt count B s) :
    (destMin s.mem e j).num ≤ B ∧ (destMin s.mem e j).den ≤ B :=
  minimumFold_le h.bound_pos fun i hi => by
    obtain ⟨h1, h2, h3⟩ := h.rates i hi
    rw [(storedRate_num_den ⟨h1, h2⟩).1, (storedRate_num_den ⟨h1, h2⟩).2]
    exact ⟨h2.trans h3, h3⟩

theorem destPre_prod {w : ℕ} {e : DestEnv} {j cnt count B : ℕ} {s : Memory.State}
    (h : DestPre w e j cnt count B s) :
    ∀ i < e.states, 1 ≤ s.mem (e.oldRates + 2 * i) * (destMin s.mem e j).den ∧
      Fits w (s.mem (e.oldRates + 2 * i) * (destMin s.mem e j).den) ∧
      Fits w ((destMin s.mem e j).num * s.mem (e.oldRates + 2 * i + 1)) := fun i hi => by
  have hpb := destMin_le h
  have hBB : B * B ≤ B * B * (e.beta + 2 * count) :=
    Nat.le_mul_of_pos_right _ (by have := h.beta_pos; omega)
  obtain ⟨h1, h2, h3⟩ := h.rates i hi
  have hp1 := (destMin s.mem e j).num_pos
  have hp2 := (destMin s.mem e j).den_pos
  refine ⟨Nat.succ_le_of_lt (Nat.mul_pos h1 hp2),
    h.prod_fit.of_le (le_trans ?_ hBB), h.prod_fit.of_le (le_trans ?_ hBB)⟩
  · exact Nat.mul_le_mul (h2.trans h3) hpb.2
  · exact Nat.mul_le_mul hpb.1 h3

/-- The outcomes of the staging loop of a destination step. -/
theorem destination_staged {w : ℕ} {e : DestEnv} {j cnt count B : ℕ} {s : Memory.State}
    (h : DestPre w e j cnt count B s) {a : ℕ × ℕ} {t : Memory.State}
    (ha : (a, t) ∈ (runAt w (randIterate destStageStep (destStageEnv s.mem e j, e.replicas,
      e.oldRates, e.oldMeta, e.stageMeta) e.replicas (0, 0)) s).support) :
    ∃ v : List (List ℕ), v.length = e.replicas ∧
      (v.map List.length).sum ≤ 2 * layerSamples s.mem e ∧ layerSamples s.mem e ≤ count ∧
      t.frontier = s.frontier ∧ (∀ a < e.stage, t.mem a = s.mem a) ∧
      (∀ a, e.stage + (v.map List.length).sum ≤ a →
        (a < e.stageMeta ∨ e.stageMeta + 2 * e.replicas ≤ a) → t.mem a = s.mem a) ∧
      StagedHold e.stage e.stageMeta v t.mem ∧
      ∀ r (hr : r < v.length), ∀ tag ∈ v[r], tag < 2 * count := by
  have hstage := stageLoop_refines w s (destStageEnv s.mem e j) (destMin s.mem e j) ⟨rfl, rfl⟩
    e.replicas e.oldRates e.oldMeta e.stageMeta (fun r hr => h.reads r hr) h.states_pos
    h.states_fit h.front (destPre_prod h)
    (by have := h.total; have := h.stage_le; dsimp only; omega)
    (by have := h.stageMeta_le; have := h.totals_le; have := h.finish_lt; omega)
  obtain ⟨v, hv, hrel⟩ := hstage.exists_of_mem_support ha
  obtain ⟨a1, a2⟩ := a
  obtain ⟨-, hvlen, hc, hcle, htf, hbelow, habove, hstaged⟩ := hrel
  dsimp only [destStageEnv] at hcle hbelow habove hstaged
  obtain ⟨-, hvsupp⟩ := mem_support_mapM_range _ e.replicas hv
  refine ⟨v, hvlen, hc ▸ hcle, h.total, htf, hbelow, fun a ha1 ha2 => habove a (by omega) ha2,
    hstaged, fun r hr tag ht => ?_⟩
  have hsub := normalize_sublist _ _ (hvsupp r hr)
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (hsub.subset ht)
  exact tagCandidates_lt (h.banks r (by omega)) hc'

theorem sum_bankTotal_le {mem : ℕ → ℕ} {m R bankMeta r : ℕ} (hr : r < R) :
    ∑ i ∈ Finset.Ico 0 r, bankTotal mem m R i bankMeta + bankTotal mem m R r bankMeta ≤
      replicaTotal mem m R R bankMeta := by
  rw [← Finset.sum_Ico_succ_top (Nat.zero_le r), replicaTotal, Finset.range_eq_Ico]
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))

theorem restLen_eq_take {stage stageMeta : ℕ} {v : List (List ℕ)} {mem : ℕ → ℕ}
    (hv : StagedHold stage stageMeta v mem) :
    ∀ r ≤ v.length, restLen mem stageMeta 0 r = ((v.take r).map List.length).sum
  | 0, _ => by simp [restLen]
  | r + 1, hr => by
    rw [restLen, Finset.sum_Ico_succ_top (Nat.zero_le r), ← restLen,
      restLen_eq_take hv r (by omega), sum_take_succ v (by omega), (hv r (by omega)).2.1]

/-! ## The second half of a destination step -/

/-- The facts the second half of a destination step needs after staging `v` at the first-stage
rate `prior`. -/
structure TailPre (w : ℕ) (e : DestEnv) (j cnt tot count B : ℕ) (prior : Rate)
    (v : List (List ℕ)) (t : Memory.State) : Prop where
  front : Fits w t.frontier
  states_pos : 0 < e.states
  states_fit : Fits w (e.states + 1)
  beta_pos : 0 < e.beta
  replicas_eq : e.replicas = e.gamma * e.beta
  bound_pos : 1 ≤ B
  prior_le : prior.num ≤ B ∧ prior.den ≤ B
  prod_fit : Fits w (B * B * (e.beta + 2 * count))
  vlen : v.length = e.replicas
  vsum : (v.map List.length).sum ≤ 2 * count
  staged : StagedHold e.stage e.stageMeta v t.mem
  tags : ∀ r (hr : r < v.length), ∀ tag ∈ v[r], tag < 2 * count
  wit_le : e.wit + e.states * (2 * count) ≤ e.stage
  stage_le : e.stage + 2 * count + 1 ≤ e.stageMeta
  stageMeta_le : e.stageMeta + 2 * e.replicas + 1 ≤ e.totals
  totals_le : e.totals + e.gamma ≤ e.finish
  finish_lt : e.finish + 2 * count < t.frontier
  newCache_le : e.newCache + e.states * (cnt + 2 * count) ≤ e.newMeta
  newMeta_le : e.newMeta + 2 * (e.replicas * j + e.replicas) ≤ e.newRates
  newRates_le : e.newRates + 2 * j + 2 ≤ e.wit
  cnt_fit : Fits w (cnt + 2 * count)
  tot_fit : Fits w (tot + 2 * count)

/-- The domain of `destTail`. -/
def TailFits (w : ℕ) : DestEnv × ℕ × ℕ × ℕ × ℕ × ℕ → Memory.State → Prop
  | (e, j, cnt, tot, pn, pd), t => ∃ count B v, ∃ prior : Rate, pn = prior.num ∧
    pd = prior.den ∧ TailPre w e j cnt tot count B prior v t

/-- The time budget of `destTail`. -/
def tailTime (e : DestEnv) (mem : ℕ → ℕ) : ℕ :=
  (e.beta + 1) * e.gamma + (e.gamma + 1) * e.gamma + 2 + e.replicas * 5 +
    (3 * e.states + 6) * restLen mem e.stageMeta 0 e.replicas

/-- The upper median of the batch totals of the staged slices `v`. -/
def batchMedian (beta gamma : ℕ) (v : List (List ℕ)) : ℕ :=
  ((replicaBatchTotals ⟨beta, gamma, 0⟩ fun r => (v.getD r []).length).mergeSort
    fun a b => decide (a ≤ b))[(replicaBatchTotals ⟨beta, gamma, 0⟩ fun r =>
      (v.getD r []).length).length / 2]?.getD 0

/-- The group totals of the staged slices, their memory and cost. -/
theorem tail_groupTotals {w : ℕ} {e : DestEnv} {j cnt tot count B : ℕ} {prior : Rate}
    {v : List (List ℕ)} {t : Memory.State} (h : TailPre w e j cnt tot count B prior v t) :
    GroupTotalsFits w (e.stageMeta + 1, e.beta, e.gamma, e.totals) t ∧
      memoryCost (groupTotals (e.stageMeta + 1, e.beta, e.gamma, e.totals)) t ≤
        (e.beta + 1) * e.gamma ∧
      Memory.Modifies (Set.Ico e.totals (e.totals + e.gamma)) t ((Memory.spec 0).clientState t
        (groupTotals (e.stageMeta + 1, e.beta, e.gamma, e.totals))) ∧
      ((Memory.spec 0).clientState t
        (groupTotals (e.stageMeta + 1, e.beta, e.gamma, e.totals))).frontier = t.frontier ∧
      valuesAt ((Memory.spec 0).clientState t
        (groupTotals (e.stageMeta + 1, e.beta, e.gamma, e.totals))).mem e.totals e.gamma =
        replicaBatchTotals ⟨e.beta, e.gamma, 0⟩ fun r => (v.getD r []).length := by
  have h2 := h.stageMeta_le; have h3 := h.totals_le; have h4 := h.finish_lt
  have h9 := h.replicas_eq
  have hlens : ∀ r < e.replicas, lengthAt t.mem (e.stageMeta + 1) r = (v.getD r []).length :=
    fun r hr => by
      rw [lengthAt, show e.stageMeta + 1 + 2 * r = e.stageMeta + 2 * r + 1 by ring,
        (h.staged r (by rw [h.vlen]; omega)).2.1, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [h.vlen]; omega), Option.getD_some]
  have hlsum : replicaLengthSum (lengthAt t.mem (e.stageMeta + 1)) 0
      (e.gamma * e.beta) = (v.map List.length).sum := by
    rw [← h9, ← h.vlen, ← replicaLengthSum_getD]
    exact Finset.sum_congr rfl fun r hr => by
      simp only [Nat.zero_add]
      exact hlens r (by simpa [h.vlen] using hr)
  have hgfits : GroupTotalsFits w (e.stageMeta + 1, e.beta, e.gamma, e.totals) t :=
    ⟨by omega, by omega, Or.inr (by omega),
      by rw [hlsum]; exact h.cnt_fit.of_le (by have := h.vsum; omega),
      h.prod_fit.of_le ((Nat.le_add_right _ _).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos h.bound_pos h.bound_pos)))⟩
  obtain ⟨-, hcost, hmod, -, hfr, htot⟩ :=
    framedTriple_iff_realization.mp (groupTotals_spec hgfits h.front).2
  refine ⟨hgfits, hcost, hmod, hfr, ?_⟩
  rw [valuesAt_groupTotals ⟨e.beta, e.gamma, 0⟩ htot]
  exact replicaBatchTotals_congr _ fun r hr => hlens r (by simpa [h9] using hr)

/-- The second half's writes keep the memory below the totals, away from the new rate. -/
theorem tail_mem {w : ℕ} {e : DestEnv} {j cnt tot count B : ℕ} {prior next : Rate}
    {v : List (List ℕ)} {s t2 : Memory.State} (hP : TailPre w e j cnt tot count B prior v s)
    (hmodg : Memory.Modifies (Set.Ico e.totals (e.totals + e.gamma)) s t2) :
    ∀ a < e.totals, (a < e.newRates + 2 * j ∨ e.newRates + 2 * j + 2 ≤ a) →
      Function.update (Function.update t2.mem (e.newRates + 2 * j) next.num)
        (e.newRates + 2 * j + 1) next.den a = s.mem a := fun a ha hr => by
  have h3 := hP.totals_le; have h4 := hP.finish_lt
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  exact hmodg.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)

theorem tail_restLen {w : ℕ} {e : DestEnv} {j cnt tot count B : ℕ} {prior next : Rate}
    {v : List (List ℕ)} {s t2 : Memory.State} (hP : TailPre w e j cnt tot count B prior v s)
    (hmodg : Memory.Modifies (Set.Ico e.totals (e.totals + e.gamma)) s t2) :
    restLen (Function.update (Function.update t2.mem (e.newRates + 2 * j) next.num)
      (e.newRates + 2 * j + 1) next.den) e.stageMeta 0 e.replicas =
      restLen s.mem e.stageMeta 0 e.replicas := by
  have h1 := hP.stage_le; have h2 := hP.stageMeta_le; have h5 := hP.newRates_le
  have h6 := hP.wit_le
  exact Finset.sum_congr rfl fun i hi => tail_mem hP hmodg _
    (by have := (Finset.mem_Ico.mp hi).2; omega) (by omega)

/-- The finishing loop of the second half is in its domain. -/
theorem tail_finishFits {w : ℕ} {e : DestEnv} {j cnt tot count B : ℕ} {prior next : Rate}
    {v : List (List ℕ)} {s t2 : Memory.State} (hP : TailPre w e j cnt tot count B prior v s)
    (hmodg : Memory.Modifies (Set.Ico e.totals (e.totals + e.gamma)) s t2)
    (hfr2 : t2.frontier = s.frontier)
    (hnext : next.num ≤ B * (e.beta + (v.map List.length).sum) ∧
      next.den ≤ B * (e.beta + (v.map List.length).sum)) :
    FinishLoopFits w (((e.fin, j, next.num, next.den, prior.num, prior.den), (0, cnt, tot)),
      e.replicas) ⟨Function.update (Function.update t2.mem (e.newRates + 2 * j) next.num)
        (e.newRates + 2 * j + 1) next.den, t2.frontier⟩ := by
  have h1 := hP.stage_le; have h2 := hP.stageMeta_le; have h3 := hP.totals_le
  have h4 := hP.finish_lt; have h5 := hP.newRates_le; have h6 := hP.wit_le
  have h7 := hP.newCache_le; have h8 := hP.newMeta_le; have hvl := hP.vlen
  have hvs := hP.vsum
  have h31 := tail_mem hP hmodg (next := next)
  have hBn : B * (e.beta + (v.map List.length).sum) ≤ B * B * (e.beta + 2 * count) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hP.bound_pos).trans'
      (by rw [Nat.one_mul]; omega))
  have hstaged3 : StagedHold e.stage e.stageMeta v
      (Function.update (Function.update t2.mem (e.newRates + 2 * j) next.num)
        (e.newRates + 2 * j + 1) next.den) := fun r hr => by
    obtain ⟨g1, g2, g3⟩ := hP.staged r hr
    have hpre := sum_take_add_length_le v hr
    refine ⟨?_, ?_, fun kk hkk => ?_⟩
    · rw [h31 (e.stageMeta + 2 * r) (by omega) (by omega), g1]
    · rw [h31 (e.stageMeta + 2 * r + 1) (by omega) (by omega), g2]
    · rw [h31 (e.stage + ((v.take r).map List.length).sum + kk) (by omega) (by omega),
        g3 kk hkk]
  refine ⟨by simp only [DestEnv.fin]; omega, by simp only [DestEnv.fin]; omega,
    by simp only [DestEnv.fin]; omega, by simp only [DestEnv.fin]; omega,
    by simp only [DestEnv.fin]; omega, fun r _ hr => ?_⟩
  simp only [DestEnv.fin] at hr ⊢
  rw [restLen_eq_take hstaged3 r (by omega)]
  obtain ⟨g1, g2, g3⟩ := hstaged3 r (by omega)
  have hpre := sum_take_add_length_le v (r := r) (by omega)
  dsimp only [DestFinishFits]
  rw [g1, g2]
  refine ⟨hP.front.of_le (by omega), ⟨by omega, ?_, ?_, ?_, hP.front.of_le (by omega)⟩, ?_,
    fun k hk => ?_, by rw [hfr2]; omega, hP.cnt_fit.of_le (by omega),
    hP.tot_fit.of_le (by omega), hP.front.of_le (by omega), hP.front.of_le (by omega)⟩
  · exact Nat.mul_pos prior.num_pos next.den_pos
  · exact hP.prod_fit.of_le ((Nat.mul_le_mul hP.prior_le.1 hnext.2).trans (by nlinarith))
  · exact hP.prod_fit.of_le ((Nat.mul_le_mul hnext.1 hP.prior_le.2).trans (by nlinarith))
  · have hm : e.states * (cnt + ((v.take r).map List.length).sum + v[r].length) ≤
        e.states * (cnt + 2 * count) := Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [g3 k hk]
    have htg := hP.tags r (by omega) _ (List.getElem_mem hk)
    have hm : e.states * v[r][k] + e.states ≤ e.states * (2 * count) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ htg
    omega

theorem realizes_destTail :
    RealizesRand .exact destTail WordEncoding.encode WordEncoding.encode TailFits
      (fun d t => tailTime d.1 t.mem) (fun d t => restLen t.mem d.1.stageMeta 0 d.1.replicas) := by
  realize [realizes_groupTotals, realizes_rankMedian, realizes_rateUpdate, realizes_finishLoop]
  all_goals
    obtain ⟨e, j, cnt, tot, pn, pd⟩ := d
    obtain ⟨count, B, v, prior, rfl, rfl, hP⟩ := h
    obtain ⟨hgfits, hcost2, hmodg, hfr2, hvals⟩ := tail_groupTotals hP
    generalize (Memory.spec 0).clientState s
      (groupTotals (e.stageMeta + 1, e.beta, e.gamma, e.totals)) = t2 at hmodg hfr2 hvals ⊢
    have h1 := hP.stage_le; have h2 := hP.stageMeta_le; have h3 := hP.totals_le
    have h4 := hP.finish_lt; have h5 := hP.newRates_le; have h6 := hP.wit_le
    have h7 := hP.newCache_le; have h8 := hP.newMeta_le; have h9 := hP.replicas_eq
    have hvs := hP.vsum
    obtain ⟨-, hcostm, -, hmres, hmst⟩ := framedTriple_iff_realization.mp
      (rankMedian_spec (w := w) (s := t2) (totals := e.totals) (n := e.gamma)
        (by rw [hfr2]; omega) (hfr2 ▸ hP.front))
    rw [hvals] at hmres
    have hS : replicaLengthSum (fun r => (v.getD r []).length) 0 (e.gamma * e.beta) =
        (v.map List.length).sum := by rw [← h9, ← hP.vlen, replicaLengthSum_getD]
    change _ = batchMedian e.beta e.gamma v at hmres
    have hmid : batchMedian e.beta e.gamma v ≤ (v.map List.length).sum := by
      have := median_batchTotals_le e.beta e.gamma (fun r => (v.getD r []).length)
      rw [hS] at this
      exact this
    have hnext : (prior.update e.beta (batchMedian e.beta e.gamma v) hP.beta_pos).num ≤
          B * (e.beta + (v.map List.length).sum) ∧
        (prior.update e.beta (batchMedian e.beta e.gamma v) hP.beta_pos).den ≤
          B * (e.beta + (v.map List.length).sum) := by
      have := destNext_le (gamma := e.gamma) hP.beta_pos v hP.prior_le
      rw [hS] at this
      exact this
    generalize batchMedian e.beta e.gamma v = mid at hmid hnext hmres ⊢
    try rw [hmres]
    try rw [hmst]
    try rw [rateUpdate_eq prior hP.beta_pos]
    generalize prior.update e.beta mid hP.beta_pos = next at hnext ⊢
    try rw [show (Memory.spec 0).clientState t2 (pure (next.num, next.den) :
      Memory.Prog (ℕ × ℕ)) = t2 from rfl]
    try simp only [StateTransitionSpec.clientResult_pure]
    have hBn : B * (e.beta + (v.map List.length).sum) ≤ B * B * (e.beta + 2 * count) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hP.bound_pos).trans'
        (by rw [Nat.one_mul]; omega))
    have hrest := tail_restLen hP hmodg (next := next)
  · exact hP.front.of_le (by omega)
  · exact hgfits
  · rw [hfr2]; omega
  · exact hP.states_fit.of_le (by have := hP.states_pos; omega)
  · exact hP.prod_fit.of_le ((Nat.mul_le_mul_right _ hP.prior_le.1).trans
      ((Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hBn))
  · exact hP.prod_fit.of_le ((Nat.mul_le_mul_right _ hP.prior_le.2).trans
      ((Nat.mul_le_mul_left _ (show mid ≤ e.beta + (v.map List.length).sum by omega)).trans hBn))
  · exact hP.front.of_le (by omega)
  · exact hP.front.of_le (by omega)
  · exact tail_finishFits hP hmodg hfr2 hnext
  · simp only [memoryCost_pure, memoryCost_write, DestEnv.fin]
    rw [hrest]
    change memoryCost (groupTotals (e.stageMeta + 1, e.beta, e.gamma, e.totals)) s +
      (memoryCost (rankMedian (e.totals, e.gamma)) t2 + (0 + (1 + (1 + (e.replicas * 5 +
        (3 * e.states + 6) * restLen s.mem e.stageMeta 0 e.replicas))))) ≤ tailTime e s.mem
    unfold tailTime
    omega
  · simp only [DestEnv.fin]
    rw [hrest]

theorem destTime_bound (m R γ β T X : ℕ) (hR : R = γ * β) (hX : X ≤ 2 * T) :
    5 * m + (R * (5 * m + 3) + m * (5 * T)) +
      ((β + 1) * γ + (γ + 1) * γ + 2 + R * 5 + (3 * m + 6) * X) ≤
      32 * (m + 1) * (T + R + γ * γ + 1) := by
  subst hR
  have h1 : (3 * m + 6) * X ≤ (3 * m + 6) * (2 * T) := Nat.mul_le_mul_left _ hX
  have h2 : γ ≤ γ * γ := Nat.le_mul_self γ
  have h3 : (m + 1) * γ ≤ (m + 1) * (γ * γ) := Nat.mul_le_mul_left _ h2
  ring_nf
  ring_nf at h1 h3
  omega

/-- The second half of a destination step costs at most its budget at every outcome of the
staging loop. -/
theorem pathMax_tail {w : ℕ} {e : DestEnv} {j cnt count B : ℕ} {s : Memory.State}
    (h : DestPre w e j cnt count B s) :
    pathMax (randIterate destStageStep (destStageEnv s.mem e j, e.replicas, e.oldRates,
        e.oldMeta, e.stageMeta) e.replicas (0, 0)) (fun _ t => tailTime e t.mem) s ≤
        (e.beta + 1) * e.gamma + (e.gamma + 1) * e.gamma + 2 + e.replicas * 5 +
          (3 * e.states + 6) * (2 * layerSamples s.mem e) ∧
      pathMax (randIterate destStageStep (destStageEnv s.mem e j, e.replicas, e.oldRates,
        e.oldMeta, e.stageMeta) e.replicas (0, 0))
        (fun _ t => restLen t.mem e.stageMeta 0 e.replicas) s ≤ 2 * layerSamples s.mem e := by
  have hlen : ∀ a t, (a, t) ∈ (runAt w (randIterate destStageStep (destStageEnv s.mem e j,
      e.replicas, e.oldRates, e.oldMeta, e.stageMeta) e.replicas (0, 0)) s).support →
      restLen t.mem e.stageMeta 0 e.replicas ≤ 2 * layerSamples s.mem e := fun a t ha => by
    obtain ⟨v, hvlen, hsum2, -, -, -, -, hstaged, -⟩ := destination_staged h ha
    rw [restLen_eq_take hstaged _ hvlen.ge, List.take_of_length_le hvlen.le]
    exact hsum2
  refine ⟨(pathMax_le_iff (w := w)).mpr fun a t ha => ?_,
    (pathMax_le_iff (w := w)).mpr fun a t ha => hlen a t ha⟩
  unfold tailTime
  have := Nat.mul_le_mul_left (3 * e.states + 6) (hlen a t ha)
  omega

theorem realizes_destination :
    RealizesRand .exact destination WordEncoding.encode WordEncoding.encode
      DestFits (fun d s => destTime d.1 s.mem) (fun d s => destTime d.1 s.mem) := by
  realize [realizes_minimumRate, realizes_stageLoop, realizes_destTail]
  all_goals
    obtain ⟨e, j, cnt, tot⟩ := d
    obtain ⟨count, B, hp, htot⟩ := h
    dsimp only
    obtain ⟨-, hcmin, -, hres, hst⟩ := framedTriple_iff_realization.mp
      (minimumRate_spec hp.minFits hp.front)
  · exact hp.front.of_le (by have := hp.minFits.2.1; omega)
  · exact hp.front.of_le (by have := hp.minFits.2.2.1; omega)
  · exact hp.minFits
  · rw [hres, hst]
    have h1 := hp.stage_le; have h2 := hp.stageMeta_le; have h3 := hp.totals_le
    have h4 := hp.finish_lt; have h5 := hp.total
    refine ⟨by omega, by dsimp only; omega, hp.front.of_le (by omega), fun r _ hr => ?_⟩
    have hrd := hp.reads r hr
    have hsum := sum_bankTotal_le (mem := s.mem) (m := e.states) (bankMeta := e.oldMeta) hr
    refine ⟨hp.states_pos, hp.states_fit, hp.front.of_le (by dsimp only; omega), fun i hi => ?_,
      hp.front.of_le (by dsimp only; omega), hp.front.of_le (by dsimp only; omega)⟩
    obtain ⟨-, -, g1, g2, g3⟩ := hrd i hi
    exact ⟨g1, g2, destPre_prod hp i hi, fun k hk => g3 k hk 1 (by omega)⟩
  · rw [hres, hst]
    intro a t1 ha
    obtain ⟨v, hvlen, hsum2, hT, htf, -, -, hstaged, htags⟩ := destination_staged hp ha
    exact ⟨count, B, v, destMin s.mem e j, rfl, rfl, ⟨htf ▸ hp.front, hp.states_pos,
      hp.states_fit, hp.beta_pos, hp.replicas_eq, hp.bound_pos, destMin_le hp, hp.prod_fit,
      hvlen, by omega, hstaged, htags, hp.wit_le, hp.stage_le, hp.stageMeta_le, hp.totals_le,
      htf ▸ hp.finish_lt, hp.newCache_le, hp.newMeta_le, hp.newRates_le, hp.cnt_fit, htot⟩⟩
  · rw [hres, hst]
    have hpm := pathMax_tail (w := w) hp
    have hrt : restTotal s.mem e.states e.replicas 0 e.oldMeta = layerSamples s.mem e := by
      rw [restTotal, layerSamples, replicaTotal, Finset.range_eq_Ico]
    have key : ∀ R', R' = e.replicas → ∀ A P, A ≤ 5 * e.states →
        P ≤ (e.beta + 1) * e.gamma + (e.gamma + 1) * e.gamma + 2 + e.replicas * 5 +
          (3 * e.states + 6) * (2 * layerSamples s.mem e) →
        A + (R' * (5 * e.states + 3) +
          e.states * (5 * restTotal s.mem e.states e.replicas 0 e.oldMeta) + P) ≤
          destTime e s.mem := by
      rintro R' rfl A P hA hP
      rw [hrt]
      unfold destTime
      have := destTime_bound e.states e.replicas e.gamma e.beta (layerSamples s.mem e)
        (2 * layerSamples s.mem e) hp.replicas_eq le_rfl
      omega
    exact key _ rfl _ _ hcmin hpm.1
  · rw [hres, hst]
    have hpm := pathMax_tail (w := w) hp
    have hrt : restTotal s.mem e.states e.replicas 0 e.oldMeta = layerSamples s.mem e := by
      rw [restTotal, layerSamples, replicaTotal, Finset.range_eq_Ico]
    have key : ∀ P, P ≤ 2 * layerSamples s.mem e →
        e.states * (2 * restTotal s.mem e.states e.replicas 0 e.oldMeta) + P ≤
          destTime e s.mem := by
      intro P hP
      rw [hrt]
      unfold destTime
      have := destTime_bound e.states e.replicas e.gamma e.beta (layerSamples s.mem e)
        (2 * layerSamples s.mem e) hp.replicas_eq le_rfl
      nlinarith
    exact key _ hpm.2

end Cslib.Complexity.SharpNFA.Client
