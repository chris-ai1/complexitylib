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
  dsimp only
  rw [hrest, restLen_of_lt hrR]
  constructor <;> nlinarith

end Cslib.Complexity.SharpNFA.Client
