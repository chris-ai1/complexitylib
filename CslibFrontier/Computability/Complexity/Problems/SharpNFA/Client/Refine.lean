/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Thin
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# Couplings of memory clients with coins and probabilistic programs

`Refines w p s P R` says that the client `p`, run from memory `s` at word size `w`, is
admissible on every path and is coupled with the probabilistic program `P`: some joint law has
the run of `p` and the law of `P` as marginals and relates each value of `P` to the client's
outcome by `R`. Couplings compose along `bind` and runtime-bounded loops, and they give the law of
any function of the outcome that `R` determines from the value of `P` (`Refines.map_eq`), and
invariants of every reached outcome (`Refines.exists_of_mem_support`).

The relation may leave memory that the specification does not describe (scratch areas, retired
banks) unconstrained, which keeps the refinement of a multi-phase client local.

## Main definitions

* `Refines`: an admissible client coupled with a probabilistic program through a relation.
* `loopSpec`: the specification of a runtime-bounded loop, step by step.

## Main results

* `Refines.pure`, `Refines.bind`, `Refines.lift_bind`, `Refines.iterate`, `Refines.mono`,
  `Refines.map_spec`, `Refines.of_thinLaw`: composition rules.
* `Refines.map_eq`, `Refines.exists_of_mem_support`: the law of a determined readout and the
  invariants of reached outcomes.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

variable {α β γ σ : Type} {w : ℕ}

/-- Admissibility of a client with coins at word size `w` from memory `s`. -/
abbrev Valid (w : ℕ) (p : Rand α) (s : Memory.State) : Prop :=
  (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s p

/-- The admissible client `p` from `s` is coupled with `P` through `R`. -/
def Refines (w : ℕ) (p : Rand α) (s : Memory.State) (P : ProbComp β)
    (R : β → α × Memory.State → Prop) : Prop :=
  Valid w p s ∧ ∃ μ : PMF (β × (α × Memory.State)), μ.map Prod.fst = ProbComp.eval P ∧
    μ.map Prod.snd = runAt w p s ∧ ∀ x ∈ μ.support, R x.1 x.2

/-! ## Admissibility -/

theorem valid_bind {p : Rand α} {k : α → Rand β} {s : Memory.State} (hp : Valid w p s)
    (hk : ∀ a s', (a, s') ∈ (runAt w p s).support → Valid w (k a) s') :
    Valid w (p >>= k) s :=
  StateTransitionSpec.DemonicValid.bind hp fun a s' _ hrun =>
    hk a s' (RandomizedSpec.mem_support_run_of_clientRun
      (D := (Memory.spec w).toRandomized.withCoins) hrun)

theorem valid_pure (a : α) (s : Memory.State) : Valid w (Pure.pure a) s := .pure _ _

theorem valid_coinWord_bind {n : ℕ} {k : ℕ → Rand α} {s : Memory.State}
    (hk : ∀ i ≤ n, Valid w (k i) s) : Valid w (coinWord n >>= k) s := by
  rw [coinWord, bind_map_left]
  exact RandomizedSpec.demonicValid_sample_bind fun i => hk i.val (Nat.lt_succ_iff.mp i.isLt)

theorem valid_liftRight_bind {q : Memory.Prog γ} {k : γ → Rand α} {s : Memory.State}
    (hq : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s q))
    (hk : Valid w (k ((Memory.spec 0).clientResult s q)) ((Memory.spec 0).clientState s q)) :
    Valid w (OracleComp.liftRight q >>= k) s :=
  valid_bind (RandomizedSpec.demonicValid_liftRight
    (StateTransitionSpec.toRandomized_demonicValid_of_validHistory hq)) fun a s' h => by
    rw [runAt_lift, PMF.support_pure, Set.mem_singleton_iff] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact hk

theorem valid_read_bind {a : ℕ} {k : ℕ → Rand α} {s : Memory.State} (ha : a < s.frontier)
    (hk : Valid w (k (s.mem a)) s) : Valid w (OracleComp.liftRight (Memory.read a) >>= k) s :=
  valid_liftRight_bind ⟨ha, trivial⟩ hk

theorem valid_write_bind {a v : ℕ} {k : Unit → Rand α} {s : Memory.State} (ha : a < s.frontier)
    (hv : Fits w v) (hk : Valid w (k ()) ⟨Function.update s.mem a v, s.frontier⟩) :
    Valid w (OracleComp.liftRight (Memory.write a v) >>= k) s :=
  valid_liftRight_bind ⟨⟨ha, hv⟩, trivial⟩ hk

/-- A loop is admissible when an iteration-indexed invariant gives each iteration's
admissibility and is kept by its reached outcomes. -/
theorem valid_randIterate {δ : Type} {body : δ × σ → Rand σ} {d : δ}
    (I : ℕ → σ → Memory.State → Prop) (N : ℕ)
    (h : ∀ j < N, ∀ a s, I j a s → Valid w (body (d, a)) s ∧
      ∀ b s', (b, s') ∈ (runAt w (body (d, a)) s).support → I (j + 1) b s') :
    ∀ n j a s, j + n ≤ N → I j a s → Valid w (randIterate body d n a) s
  | 0, _, a, s, _, _ => valid_pure a s
  | n + 1, j, a, s, hn, hI => valid_bind (h j (by omega) a s hI).1 fun b s' hb =>
      valid_randIterate I N h n (j + 1) b s' (by omega) ((h j (by omega) a s hI).2 b s' hb)

/-- An invariant kept by every admissible step holds at every reached state. -/
theorem RandomizedSpec.inv_of_mem_support' {D : RandomizedSpec} (I : D.State → Prop)
    (hI : ∀ s o, I s → D.valid s o → ∀ r s', (r, s') ∈ (D.law o s).support → I s')
    {p : D.toSpec.Client α} {s s' : D.toSpec.State} {a : α} (hv : D.toSpec.DemonicValid s p)
    (hs : I s) (h : (a, s') ∈ (D.run p s).support) : I s' := by
  induction hv generalizing a s' with
  | pure s b =>
    obtain ⟨-, rfl⟩ := Prod.ext_iff.mp ((PMF.mem_support_pure_iff _ _).mp h)
    exact hs
  | liftBind o k hv_o _ ih =>
    obtain ⟨⟨r, s₁⟩, hstep, hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    exact ih s₁ r hstep (hI _ o hs hv_o r s₁ hstep) hrest

/-- Every reached memory of an admissible client keeps word fit. -/
theorem wellFormed_of_mem_support {p : Rand α} {s s' : Memory.State} {a : α}
    (hv : Valid w p s) (hwf : Memory.WellFormed w s) (h : (a, s') ∈ (runAt w p s).support) :
    Memory.WellFormed w s' := by
  refine RandomizedSpec.inv_of_mem_support' (Memory.WellFormed w) ?_ hv hwf h
  intro t o ht hvo r t' hr
  cases o with
  | inl n =>
    rw [RandomizedSpec.withCoins_law_inl] at hr
    obtain ⟨_, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    exact ht
  | inr o =>
    change (r, t') ∈ (PMF.pure (((Memory.spec w).stepFn t o).2,
      ((Memory.spec w).stepFn t o).1)).support at hr
    rw [PMF.mem_support_pure_iff] at hr
    obtain ⟨-, rfl⟩ := Prod.mk.inj hr
    exact ht.step hvo

namespace Refines

variable {p : Rand α} {s : Memory.State} {P : ProbComp β} {R : β → α × Memory.State → Prop}

/-- Every reached outcome is related to some value of the specification. -/
theorem exists_of_mem_support (h : Refines w p s P R) {o : α × Memory.State}
    (ho : o ∈ (runAt w p s).support) : ∃ b ∈ (ProbComp.eval P).support, R b o := by
  obtain ⟨-, μ, h₁, h₂, h₃⟩ := h
  rw [← h₂, PMF.mem_support_map_iff] at ho
  obtain ⟨⟨b, o'⟩, hx, rfl⟩ := ho
  refine ⟨b, ?_, h₃ _ hx⟩
  rw [← h₁, PMF.mem_support_map_iff]
  exact ⟨_, hx, rfl⟩

/-- A readout that the relation determines from the specification has the specification's law. -/
theorem map_eq (h : Refines w p s P R) {f : β → γ} {g : α × Memory.State → γ}
    (hfg : ∀ b o, R b o → g o = f b) : (runAt w p s).map g = (ProbComp.eval P).map f := by
  obtain ⟨-, μ, h₁, h₂, h₃⟩ := h
  rw [← h₁, ← h₂, PMF.map_comp, PMF.map_comp]
  exact Probability.PMF.map_congr_on_support _ _ _ fun x hx => hfg x.1 x.2 (h₃ x hx)

theorem mono {R' : β → α × Memory.State → Prop} (h : Refines w p s P R)
    (hR : ∀ b o, R b o → R' b o) : Refines w p s P R' :=
  ⟨h.1, h.2.imp fun _ ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, fun x hx => hR _ _ (h₃ x hx)⟩⟩

/-- Relabel the specification's values. -/
theorem map_spec {R' : γ → α × Memory.State → Prop} (h : Refines w p s P R) (f : β → γ)
    (hR : ∀ b o, R b o → R' (f b) o) : Refines w p s (f <$> P) R' := by
  obtain ⟨hv, μ, h₁, h₂, h₃⟩ := h
  refine ⟨hv, μ.map (Prod.map f id), ?_, ?_, ?_⟩
  · rw [PMF.map_comp, ProbComp.eval_map, ← h₁, PMF.map_comp]
    rfl
  · rw [PMF.map_comp, ← h₂]
    rfl
  · intro x hx
    rw [PMF.mem_support_map_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hR _ _ (h₃ y hy)

/-- The related outcomes may be taken among the reached ones. -/
theorem with_support (h : Refines w p s P R) :
    Refines w p s P fun b o => R b o ∧ o ∈ (runAt w p s).support := by
  obtain ⟨hv, μ, h₁, h₂, h₃⟩ := h
  refine ⟨hv, μ, h₁, h₂, fun x hx => ⟨h₃ x hx, ?_⟩⟩
  rw [← h₂, PMF.mem_support_map_iff]
  exact ⟨x, hx, rfl⟩

/-- Word fit of the initial memory holds at the related outcomes. -/
theorem wellFormed (h : Refines w p s P R) (hwf : Memory.WellFormed w s) :
    Refines w p s P fun b o => R b o ∧ Memory.WellFormed w o.2 :=
  h.with_support.mono fun _ _ ⟨hr, hs⟩ => ⟨hr, wellFormed_of_mem_support h.1 hwf hs⟩

/-- A return is coupled with a return. -/
theorem pure {a : α} {b : β} (h : R b (a, s)) :
    Refines w (Pure.pure a) s (Pure.pure b) R :=
  ⟨.pure _ _, PMF.pure (b, (a, s)), by simp, by simp, by simpa using h⟩

/-- **Sequencing.** A coupling of the first client and one of the continuation at every related
outcome give a coupling of the sequence with the sequenced specification. -/
theorem bind {k : α → Rand γ} {Q : β → ProbComp σ} {R₂ : σ → γ × Memory.State → Prop}
    (hp : Refines w p s P R)
    (hk : ∀ b ∈ (ProbComp.eval P).support, ∀ a s', R b (a, s') →
      Refines w (k a) s' (Q b) R₂) :
    Refines w (p >>= k) s (P >>= Q) R₂ := by
  classical
  obtain ⟨hv, μ, h₁, h₂, h₃⟩ := hp
  have hsupp : ∀ x ∈ μ.support, x.1 ∈ (ProbComp.eval P).support := fun x hx => by
    rw [← h₁, PMF.mem_support_map_iff]
    exact ⟨x, hx, rfl⟩
  let ν : β × (α × Memory.State) → PMF (σ × (γ × Memory.State)) := fun x =>
    if hx : x.1 ∈ (ProbComp.eval P).support ∧ R x.1 x.2 then
      Classical.choose (hk x.1 hx.1 x.2.1 x.2.2 hx.2).2 else
      (ProbComp.eval (Q x.1)).bind fun c => (runAt w (k x.2.1) x.2.2).map fun o => (c, o)
  have hν : ∀ x ∈ μ.support, (ν x).map Prod.fst = ProbComp.eval (Q x.1) ∧
      (ν x).map Prod.snd = runAt w (k x.2.1) x.2.2 ∧ ∀ y ∈ (ν x).support, R₂ y.1 y.2 := by
    intro x hx
    have hx' : x.1 ∈ (ProbComp.eval P).support ∧ R x.1 x.2 := ⟨hsupp x hx, h₃ x hx⟩
    simp only [ν, dite_eq_left hx']
    exact Classical.choose_spec (hk x.1 hx'.1 x.2.1 x.2.2 hx'.2).2
  refine ⟨StateTransitionSpec.DemonicValid.bind hv fun a s' tr hrun => ?_, μ.bind ν, ?_, ?_, ?_⟩
  · have hm := RandomizedSpec.mem_support_run_of_clientRun
      (D := (Memory.spec w).toRandomized.withCoins) hrun
    rw [← runAt, ← h₂, PMF.mem_support_map_iff] at hm
    obtain ⟨x, hx, hxo⟩ := hm
    obtain ⟨hk', -⟩ := hk x.1 (hsupp x hx) a s' (hxo ▸ h₃ x hx)
    exact hk'
  · rw [PMF.map_bind, Probability.PMF.bind_congr_on_support μ _ _ fun x hx => (hν x hx).1,
      ProbComp.eval_bind, ← h₁, PMF.bind_map]
    rfl
  · rw [PMF.map_bind, Probability.PMF.bind_congr_on_support μ _ _ fun x hx => (hν x hx).2.1,
      runAt_bind, ← h₂, PMF.bind_map]
    rfl
  · intro y hy
    rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact (hν x hx).2.2 y hy

/-- A deterministic prefix with a valid history continues from its one outcome. -/
theorem lift_bind {q : Memory.Prog γ} {k : γ → Rand α}
    (hq : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s q))
    (hk : Refines w (k ((Memory.spec 0).clientResult s q)) ((Memory.spec 0).clientState s q) P R) :
    Refines w (OracleComp.liftRight q >>= k) s P R := by
  obtain ⟨hv, μ, h₁, h₂, h₃⟩ := hk
  refine ⟨StateTransitionSpec.DemonicValid.bind (RandomizedSpec.demonicValid_liftRight
      (StateTransitionSpec.toRandomized_demonicValid_of_validHistory hq))
    fun a s' tr hrun => ?_, μ, h₁, ?_, h₃⟩
  · have hm := RandomizedSpec.mem_support_run_of_clientRun
      (D := (Memory.spec w).toRandomized.withCoins) hrun
    rw [← runAt, runAt_lift, PMF.support_pure, Set.mem_singleton_iff] at hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
    exact hv
  · rw [runAt_bind, runAt_lift, PMF.pure_bind]
    exact h₂

/-- A thinning law of an admissible client is a coupling with its `normalize`. -/
theorem of_thinLaw {rho : ℚ} {L : List (ℕ × ℚ)} {out : List ℕ → α × Memory.State}
    (hv : Valid w p s) (h : ThinLaw w p s rho L out) :
    Refines w p s (normalize rho L) fun t o => o = out t :=
  ⟨hv, (ProbComp.eval (normalize rho L)).map fun t => (t, out t), by
    rw [PMF.map_comp]; exact PMF.map_id _,
    by rw [PMF.map_comp, h]; rfl, fun x hx => by
      rw [PMF.mem_support_map_iff] at hx
      obtain ⟨t, -, rfl⟩ := hx
      rfl⟩

end Refines

/-- The specification of `n` steps of a loop from step `k`, step by step. -/
def loopSpec (step : ℕ → β → ProbComp β) : ℕ → ℕ → β → ProbComp β
  | _, 0, v => Pure.pure v
  | k, n + 1, v => step k v >>= loopSpec step (k + 1) n

/-- **Loops.** If each iteration `k < N` is coupled with the step `step k` through the
iteration-indexed relation, the loop is coupled with the loop specification. -/
theorem Refines.iterate {δ : Type} {body : δ × σ → Rand σ} {d : δ} (step : ℕ → β → ProbComp β)
    (Rel : ℕ → β → σ × Memory.State → Prop) (N : ℕ)
    (h : ∀ k < N, ∀ v a s, Rel k v (a, s) →
      Refines w (body (d, a)) s (step k v) (Rel (k + 1))) :
    ∀ n k v a s, k + n ≤ N → Rel k v (a, s) →
      Refines w (randIterate body d n a) s (loopSpec step k n v) (Rel (k + n))
  | 0, k, v, a, s, _, hR => Refines.pure hR
  | n + 1, k, v, a, s, hn, hR => by
    have := Refines.bind (k := randIterate body d n) (Q := loopSpec step (k + 1) n)
      (h k (by omega) v a s hR) fun v' _ a' s' hR' =>
        (Refines.iterate step Rel N h n (k + 1) v' a' s' (by omega) hR').mono
          fun _ _ h => by rwa [Nat.add_right_comm, Nat.add_assoc] at h
    exact this

theorem loopSpec_append_mapM {τ : Type} (f : ℕ → ProbComp τ) :
    ∀ n k (v : List τ), loopSpec (fun k v => (fun t => v ++ [t]) <$> f k) k n v =
      (fun l => v ++ l) <$> (List.range' k n).mapM f
  | 0, k, v => by simp [loopSpec]
  | n + 1, k, v => by
    rw [loopSpec, List.range'_succ, List.mapM_cons]
    simp only [map_bind, bind_map_left, loopSpec_append_mapM f n (k + 1), Functor.map_map,
      List.append_assoc, List.singleton_append, bind_pure_comp]

/-- **Loops building a list.** If iteration `k < N` is coupled with `f k`, appending its value,
the loop is coupled with `(List.range N).mapM f`. -/
theorem Refines.iterate_mapM {δ τ : Type} {body : δ × σ → Rand σ} {d : δ}
    (f : ℕ → ProbComp τ) (Rel : ℕ → List τ → σ × Memory.State → Prop) (N : ℕ)
    (h : ∀ k < N, ∀ v a s, Rel k v (a, s) →
      Refines w (body (d, a)) s (f k) fun t o => Rel (k + 1) (v ++ [t]) o)
    {a : σ} {s : Memory.State} (h₀ : Rel 0 [] (a, s)) :
    Refines w (randIterate body d N a) s ((List.range N).mapM f) (Rel N) := by
  have := Refines.iterate (fun k v => (fun t => v ++ [t]) <$> f k) Rel N
    (fun k hk v a s hR => (h k hk v a s hR).map_spec _ fun _ _ h => h) N 0 [] a s
    (by omega) h₀
  rw [loopSpec_append_mapM, Nat.zero_add] at this
  simpa [List.range_eq_range'] using this

end Cslib.Complexity.SharpNFA.Client
