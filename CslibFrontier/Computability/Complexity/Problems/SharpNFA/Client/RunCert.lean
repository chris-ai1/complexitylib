/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.CoreCert
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Outer
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.MedianCert
import CslibFrontier.Tactic.RealizeRand

/-!
# Certificates of the core run, the repetitions and the estimator

`realize` certifies the core run (`coreRunBranch`, with the initial abort flag and the copy of the
last rates as branches), one repetition (`repStepBranch`, with the key's `if` as branches) and
the estimator `outerRun`, whose loop over the repetitions has a constant budget per repetition.
Their domains carry the hypotheses of the couplings (`coreRun_refines`, `repLoop_refines`,
`medianKey_spec`), which give the facts needed at the reached states.

## Main definitions

* `CoreRunFits`, `RepStepFits`, `OuterFits`: the domains.
* `coreTime`, `outerTime`: the explicit time budgets.

## Main results

* `coreRun_setup`: the live table and the initial banks, and the domain of the layer loop.
* `realizes_coreRun`, `realizes_repStep`, `realizes_outerRun`: the certificates.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- `coreRun` with the initial abort flag and the copy holding the last rates as branches, the
form `realize` certifies. -/
def coreRunBranch : CoreEnv × ℕ × ℕ × ℕ × ℕ → Rand (ℕ × ℕ × ℕ)
  | (c, n, start, accept, scratch) => do
    let _ ← OracleComp.liftRight
      (liveTable ⟨c.states, n, start, c.colF, c.colT, c.live, scratch⟩)
    let a ← OracleComp.liftRight (Memory.read (c.live + c.states * n + accept))
    if a = 0 then Pure.pure (0, 0, 0) else do
      let _ ← OracleComp.liftRight
        (initBanks ⟨c.states, c.replicas, start, c.live, c.initRates, c.initMeta, c.initCache⟩)
      let r ← if c.replicas < c.cap then randIterate coreStep c n (0, c.replicas, c.replicas, 1)
        else randIterate coreStep c n (0, c.replicas, c.replicas, 0)
      if r.2.2.2 = 0 then Pure.pure (0, 0, 0) else do
        let rates ← if n = 0 then Pure.pure c.initRates
          else if n % 2 = 0 then Pure.pure c.ratesB else Pure.pure c.ratesA
        let num ← OracleComp.liftRight (Memory.read (rates + 2 * accept))
        let den ← OracleComp.liftRight (Memory.read (rates + 2 * accept + 1))
        Pure.pure (1, num, den)

theorem coreRunBranch_eq (y : CoreEnv × ℕ × ℕ × ℕ × ℕ) : coreRunBranch y = coreRun y := by
  obtain ⟨c, n, start, accept, scratch⟩ := y
  have hrates : (c.oldCopy n).2.2 =
      if n = 0 then c.initRates else if n % 2 = 0 then c.ratesB else c.ratesA := by
    simp only [CoreEnv.oldCopy, CoreEnv.newCopy]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have h' : (n - 1) % 2 = 1 := by omega
        simp [hn.ne', h, h']
      · have h' : (n - 1) % 2 = 0 := by omega
        simp [hn.ne', h, h']
  simp only [coreRunBranch, coreRun, hrates]
  by_cases hR : c.replicas < c.cap <;> by_cases h0 : n = 0 <;> by_cases h2 : n % 2 = 0 <;>
    simp [hR, h0, h2]

/-- The domain of the core run: the arguments are those of an instance whose matrices are in
memory, with a core layout of the arena. -/
def CoreRunFits (w : ℕ) (y : CoreEnv × ℕ × ℕ × ℕ × ℕ) (s : Memory.State) : Prop :=
  ∃ (x : Instance) (params : SamplerParameters) (cols : Bool → ℕ), y.2.1 = x.length ∧
    y.2.2.1 = x.start.val ∧ y.2.2.2.1 = x.accept.val ∧
    CoreLayout x params w y.1 cols y.2.2.2.2 s.frontier ∧ ColumnsHold x cols s.mem

/-- The time budget of a core run over `n` layers. -/
def coreTime (c : CoreEnv) (n : ℕ) : ℕ :=
  c.states + (2 * ((2 * c.states + 1) * c.states) + 3 * c.states) * n + n + 1 +
    (2 * c.states + 2 * (c.states * c.replicas) + 3 * c.states * c.replicas) + c.replicas +
    n * (coreLoopStep c + 1) + 64 * (c.states + 1) ^ 2 * c.cap + 2

/-- The live table and the initial banks of a core run: their domains and costs, and the
domain of the loop over the layers after them. -/
theorem coreRun_setup {x : Instance} {params : SamplerParameters} {w : ℕ} {c : CoreEnv}
    {cols : Bool → ℕ} {scratch : ℕ} {s : Memory.State}
    (hlay : CoreLayout x params w c cols scratch s.frontier) (hcols : ColumnsHold x cols s.mem) :
    LiveFits ⟨x.states, x.length, x.start.val, cols false, cols true, c.live, scratch⟩ s ∧
    memoryCost (liveTable ⟨x.states, x.length, x.start.val, cols false, cols true, c.live,
      scratch⟩) s ≤ x.states + (2 * ((2 * x.states + 1) * x.states) + 3 * x.states) * x.length ∧
    ((Memory.spec 0).clientState s (liveTable ⟨x.states, x.length, x.start.val, cols false,
      cols true, c.live, scratch⟩)).frontier = s.frontier ∧
    InitFits w ⟨x.states, c.replicas, x.start.val, c.live, c.initRates, c.initMeta, c.initCache⟩
      ((Memory.spec 0).clientState s (liveTable ⟨x.states, x.length, x.start.val, cols false,
        cols true, c.live, scratch⟩)) ∧
    memoryCost (initBanks ⟨x.states, c.replicas, x.start.val, c.live, c.initRates, c.initMeta,
      c.initCache⟩) ((Memory.spec 0).clientState s (liveTable ⟨x.states, x.length, x.start.val,
        cols false, cols true, c.live, scratch⟩)) ≤
      2 * x.states + 2 * (x.states * c.replicas) + 3 * x.states * c.replicas ∧
    CoreLoopFits w ((c, (0, c.replicas, c.replicas, if c.replicas < c.cap then 1 else 0)),
      x.length) ((Memory.spec 0).clientState ((Memory.spec 0).clientState s
        (liveTable ⟨x.states, x.length, x.start.val, cols false, cols true, c.live, scratch⟩))
        (initBanks ⟨x.states, c.replicas, x.start.val, c.live, c.initRates, c.initMeta,
          c.initCache⟩)) := by
  have hpos : 0 < x.states := x.start.pos
  have hm := hlay.states; have hF := hlay.colF; have hT := hlay.colT
  have g1 := hlay.colF_le; have g2 := hlay.colT_le; have g3 := hlay.scratch_le
  have g4 := hlay.init₀; have g5 := hlay.init₁; have g6 := hlay.init₂; have g7 := hlay.init₃
  have hRm : x.states ≤ x.states * (x.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hLF : LiveFits ⟨x.states, x.length, x.start.val, cols false, cols true, c.live, scratch⟩
      s := by
    dsimp only [LiveFits]; rw [hF, hT]; exact ⟨g1, g2, g3, by omega, hpos⟩
  have hlt := liveTable_spec x (cols := cols) (n := x.length) (live := c.live)
    (scratch := scratch) (w := w) (s := s) hLF hlay.front hcols
  obtain ⟨-, hc1, hmod1, -, hf1, hlive1⟩ := framedTriple_iff_realization.mp hlt
  set t1 := (Memory.spec 0).clientState s
    (liveTable ⟨x.states, x.length, x.start.val, cols false, cols true, c.live, scratch⟩)
    with ht1
  have hcolsLt : ∀ (b : Bool) (i j : Fin x.states), cols b + x.states * j.val + i.val < c.live :=
    fun b i j => by
      have := mul_add_lt_mul i.isLt j.isLt
      cases b <;> omega
  have hcols1 : ColumnsHold x cols t1.mem := fun b i j =>
    (hmod1.mem_eq_of_not_mem (by have := hcolsLt b i j; omega) (by
      have := hcolsLt b i j; simp only [Set.mem_Ico]; omega)).trans (hcols b i j)
  have hlive0 : ∀ j : Fin x.states, t1.mem (c.live + j.val) ≠ 0 ↔ x.start = j := fun j => by
    have := congrFun (hlive1 0 (Nat.zero_le _)) j
    simp only [rowAt, Nat.mul_zero, Nat.add_zero, Instance.reachableAtLength] at this
    exact decide_eq_decide.mp this
  have hsR : x.start.val * c.replicas + c.replicas ≤ x.states * c.replicas := by
    have := Nat.mul_le_mul_right c.replicas (show x.start.val + 1 ≤ x.states from x.start.isLt)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hIF : InitFits w ⟨x.states, c.replicas, x.start.val, c.live, c.initRates, c.initMeta,
      c.initCache⟩ t1 := by
    dsimp only [InitFits]; rw [hf1]
    exact ⟨by omega, g5, g6, g7, hlay.front.of_le (by omega), hlay.front.of_le (by omega)⟩
  have hib := initBanks_spec x (w := w) (R := c.replicas) (live := c.live)
    (rates := c.initRates) (bankMeta := c.initMeta) (cache := c.initCache) (s := t1) hIF
    (hf1 ▸ hlay.front) hlive0
  obtain ⟨-, hc2, hmod2, -, hf2, hrates2, hmeta2, hdec2⟩ := framedTriple_iff_realization.mp hib
  refine ⟨hLF, hc1, hf1, hIF, hc2, ?_⟩
  set t2 := (Memory.spec 0).clientState t1
    (initBanks ⟨x.states, c.replicas, x.start.val, c.live, c.initRates, c.initMeta, c.initCache⟩)
    with ht2
  have hf2' : t2.frontier = s.frontier := hf2.trans hf1
  have hcols2 : ColumnsHold x cols t2.mem := fun b i j =>
    (hmod2.mem_eq_of_not_mem (by have := hcolsLt b i j; rw [hf1]; omega) (by
      have := hcolsLt b i j; simp only [Set.mem_Ico]; omega)).trans (hcols1 b i j)
  have hlive2 : LiveHolds x c.live x.length t2.mem := fun d hd => by
    rw [← hlive1 d hd]
    funext i
    have : x.states * d + i.val < x.states * (x.length + 1) := mul_add_lt_mul i.isLt (by omega)
    simp only [rowAt]
    rw [hmod2.mem_eq_of_not_mem (by rw [hf1]; omega) (by simp only [Set.mem_Ico]; omega)]
  have hbank := bankFacts_init x hcols2 hlive2 hrates2 hmeta2 hdec2
  have htot : (initialCachedSamples x c.replicas).total = c.replicas := by
    rw [initialCachedSamples_layout]
  by_cases hRc : c.replicas < c.cap
  · rw [ite_eq_left hRc]
    refine ⟨x, params, cols, scratch, some (initialCachedSamples x c.replicas), rfl,
      hf2' ▸ hlay, ⟨rfl, rfl, htot.symm, hRc.le, rfl, fun _ _ => rfl, ?_⟩, ?_⟩
    · simpa only [CoreEnv.oldCopy, ite_true, pow_zero] using hbank
    · intro cur hcur
      cases hcur
      rw [htot]
      exact hRc
  · rw [ite_eq_right hRc]
    exact ⟨x, params, cols, scratch, none, rfl, hf2' ▸ hlay, ⟨rfl, rfl, rfl, fun _ _ => rfl⟩,
      fun _ h => by cases h⟩

/-- The addresses of the readout of the last rates fit. -/
theorem coreRun_reads {x : Instance} {params : SamplerParameters} {w : ℕ} {c : CoreEnv}
    {cols : Bool → ℕ} {scratch F : ℕ} (hlay : CoreLayout x params w c cols scratch F) {ok : ℕ} :
    if ok = 0 then True else if x.length = 0 then Fits w (c.initRates + 2 * x.accept.val) ∧
      Fits w (c.initRates + 2 * x.accept.val + 1) ∧ Fits w 1
    else (2 ≠ 0 ∧ Fits w 2) ∧ if x.length % 2 = 0 then
      Fits w (c.ratesB + 2 * x.accept.val) ∧ Fits w (c.ratesB + 2 * x.accept.val + 1) ∧ Fits w 1
    else Fits w (c.ratesA + 2 * x.accept.val) ∧ Fits w (c.ratesA + 2 * x.accept.val + 1) ∧
      Fits w 1 := by
  have hpos : 0 < x.states := x.start.pos
  have hacc := x.accept.isLt
  have hlast := hlay.last
  have h1 : Fits w 1 := hlay.states_fit.of_le (by omega)
  have h2 : Fits w 2 := hlay.states_fit.of_le (by omega)
  have F := hlay.front
  simp only [CoreEnv.oldCopy, CoreEnv.newCopy] at hlast
  split_ifs at hlast ⊢ <;> dsimp only at hlast <;>
    first
      | (exfalso; omega)
      | exact And.intro (F.of_le (by omega)) (And.intro (F.of_le (by omega)) h1)
      | exact And.intro (And.intro (by omega) h2)
          (And.intro (F.of_le (by omega)) (And.intro (F.of_le (by omega)) h1))

theorem pathMax_flag_le (p : Rand (ℕ × ℕ × ℕ × ℕ)) (t : Memory.State) :
    pathMax p (fun a (_ : Memory.State) => if a.2.2.2 = 0 then 0 else 1 + 1) t ≤ 2 :=
  pathMax_le fun a _ _ => by split_ifs <;> omega

/-- **The core run.** -/
theorem realizes_coreRunBranch :
    RealizesRand .exact coreRunBranch WordEncoding.encode WordEncoding.encode
      CoreRunFits (fun y _ => coreTime y.1 y.2.1) (fun y _ => coreTime y.1 y.2.1) := by
  realize [realizes_liveTable, realizes_initBanks, realizes_coreLoop]
  all_goals
    obtain ⟨x, params, cols, hn, hst, hac, hlay, hcols⟩ := h
    have hpos : 0 < x.states := x.start.pos
    obtain ⟨hLF, hc1, hf1, hIF, hc2, hloop⟩ := coreRun_setup hlay hcols
    have hm := hlay.states; have hF := hlay.colF; have hT := hlay.colT
    have g3 := hlay.scratch_le; have g4 := hlay.init₀; have g5 := hlay.init₁
    have g6 := hlay.init₂; have g7 := hlay.init₃; have hlast := hlay.last
    have hacc := x.accept.isLt
    have hmn : x.states * x.length + x.accept.val < x.states * (x.length + 1) :=
      mul_add_lt_mul x.accept.isLt (Nat.lt_succ_self _)
    have hn1 : x.length + 1 ≤ x.states * (x.length + 1) := Nat.le_mul_of_pos_left _ hpos
    try simp only [hn, hst, hac, hm, ← hF, ← hT]
  · exact hLF
  · exact hlay.front.of_le (by omega)
  · exact hlay.front.of_le (by omega)
  · exact hIF
  · exact hlay.states_fit.of_le (by omega)
  · rw [ite_eq_left ‹_›] at hloop; exact hloop
  · exact fun _ _ _ => coreRun_reads hlay
  · rw [ite_eq_right ‹_›] at hloop; exact hloop
  · exact fun _ _ _ => coreRun_reads hlay
  all_goals
    simp only [memoryCost_read, ite_self, coreLoopStep, coreLoopPot, coreTime, hm]
    split_ifs
  all_goals
    try rw [show d.1.replicas + (d.1.cap - d.1.replicas) = d.1.cap by omega]
    have hq2 := fun ok => pathMax_flag_le (randIterate coreStep d.1 x.length
      (0, d.1.replicas, d.1.replicas, ok)) ((Memory.spec 0).clientState ((Memory.spec 0).clientState
        s (liveTable ⟨x.states, x.length, x.start.val, cols false, cols true, d.1.live,
          d.2.2.2.2⟩)) (initBanks ⟨x.states, d.1.replicas, x.start.val, d.1.live, d.1.initRates,
            d.1.initMeta, d.1.initCache⟩))
    have hq0 := hq2 0
    have hq1 := hq2 1
    generalize pathMax (randIterate coreStep d.1 x.length (0, d.1.replicas, d.1.replicas, 0))
      _ _ = q0 at hq0 ⊢
    generalize pathMax (randIterate coreStep d.1 x.length (0, d.1.replicas, d.1.replicas, 1))
      _ _ = q1 at hq1 ⊢
    generalize memoryCost (liveTable ⟨x.states, x.length, x.start.val, cols false, cols true,
      d.1.live, d.2.2.2.2⟩) s = A at hc1 ⊢
    generalize memoryCost (initBanks ⟨x.states, d.1.replicas, x.start.val, d.1.live,
      d.1.initRates, d.1.initMeta, d.1.initCache⟩) _ = B at hc2 ⊢
    have hmono : x.length * (64 * (x.states + 1) ^ 2 * (d.1.replicas + d.1.gamma * d.1.gamma + 1))
        ≤ x.length * (64 * (x.states + 1) ^ 2 * (d.1.replicas + d.1.gamma * d.1.gamma + 1) + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    generalize x.length * (64 * (x.states + 1) ^ 2 * (d.1.replicas + d.1.gamma * d.1.gamma + 1) +
      1) = L at hmono ⊢
    generalize x.length * (64 * (x.states + 1) ^ 2 * (d.1.replicas + d.1.gamma * d.1.gamma + 1))
      = L0 at hmono ⊢
    omega

theorem realizes_coreRun :
    RealizesRand .exact coreRun WordEncoding.encode WordEncoding.encode
      CoreRunFits (fun y _ => coreTime y.1 y.2.1) (fun y _ => coreTime y.1 y.2.1) :=
  realizes_coreRunBranch.congr coreRunBranch_eq

/-! ## One repetition -/

/-- `repStep` with the key's `if` as branches, the form `realize` certifies. -/
def repStepBranch : (CoreEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ → Rand ℕ
  | ((c, n, start, accept, scratch, keys, base), k) => do
    let r ← coreRun (c, n, start, accept, scratch)
    if r.1 = 0 then OracleComp.liftRight (Memory.write (keys + k) 0)
    else OracleComp.liftRight (Memory.write (keys + k)
      ((base * base * r.2.2 / r.2.1 * base + r.2.2) * base + r.2.1))
    Pure.pure (k + 1)

theorem repStepBranch_eq (y : (CoreEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) :
    repStepBranch y = repStep y := by
  obtain ⟨⟨c, n, start, accept, scratch, keys, base⟩, k⟩ := y
  simp only [repStepBranch, repStep, packedEstimate, pow_two]
  congr 1
  funext r
  split_ifs <;> rfl

theorem CoreLayout.coreRun_refines {x : Instance} {params : SamplerParameters} {w : ℕ}
    {c : CoreEnv} {cols : Bool → ℕ} {scratch : ℕ} {s : Memory.State}
    (hlay : CoreLayout x params w c cols scratch s.frontier) (hcols : ColumnsHold x cols s.mem) :
    Refines w (coreRun (c, x.length, x.start.val, x.accept.val, scratch)) s
      (runCachedCoreRate x params) fun o out => decodeCoreRate out.1 = o ∧
        (out.1.1 ≠ 0 → 0 < out.1.2.1 ∧ out.1.2.1 ≤ out.1.2.2 ∧
          out.1.2.2 ≤ (c.beta + 2 * c.cap) ^ x.length) ∧
        out.2.frontier = s.frontier ∧ ∀ a < c.live, out.2.mem a = s.mem a :=
  Client.coreRun_refines x params w s c cols scratch hlay.states hlay.colF hlay.colT hcols
    hlay.colF_le hlay.colT_le hlay.scratch_le hlay.init₀ hlay.init₁ hlay.init₂ hlay.init₃
    hlay.last hlay.layers hlay.beta hlay.gamma hlay.cap hlay.replicas hlay.beta_pos hlay.front
    hlay.states_fit hlay.prod hlay.cap_fit

/-- The domain of a repetition: a core run's, and room for the key `k` below the live table. -/
def RepStepFits (w : ℕ) (y : (CoreEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) (s : Memory.State) :
    Prop :=
  ∃ (x : Instance) (params : SamplerParameters) (cols : Bool → ℕ), y.1.2.1 = x.length ∧
    y.1.2.2.1 = x.start.val ∧ y.1.2.2.2.1 = x.accept.val ∧
    CoreLayout x params w y.1.1 cols y.1.2.2.2.2.1 s.frontier ∧ ColumnsHold x cols s.mem ∧
    y.1.2.2.2.2.2.1 + y.2 < y.1.1.live ∧
    (y.1.1.beta + 2 * y.1.1.cap) ^ x.length < y.1.2.2.2.2.2.2 ∧
    Fits w (y.1.2.2.2.2.2.2 ^ 5)

/-- The packed key of a rate below `base` and its intermediate words fit. -/
theorem packed_fits {w base num den : ℕ} (hn : 0 < num) (hnd : num ≤ den) (hd : den < base)
    (hb : Fits w (base ^ 5)) :
    num ≠ 0 ∧ Fits w ((base * base * den / num * base + den) * base + num) ∧
      Fits w (base * base * den / num * base + den) ∧ Fits w (base * base * den) ∧
      Fits w (base * base) := by
  have hlt := packedEstimate_lt (show num < base by omega) hd
  unfold packedEstimate at hlt
  rw [pow_two] at hlt
  have h1 : 1 ≤ base := by omega
  have e2 : base * base ≤ base * base * den := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : base * base * den ≤ base * base * den / num * base + den := by
    have : base * base * den / num * num ≤ base * base * den / num * base :=
      Nat.mul_le_mul_left _ (by omega)
    have := Nat.div_mul_le_self (base * base * den) num
    have := Nat.lt_div_mul_add (a := base * base * den) hn
    nlinarith
  have e4 : base * base * den / num * base + den ≤
      (base * base * den / num * base + den) * base + num :=
    Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ h1)
  exact ⟨by omega, hb.of_le hlt.le, hb.of_le (e4.trans hlt.le),
    hb.of_le ((e3.trans e4).trans hlt.le), hb.of_le (((e2.trans e3).trans e4).trans hlt.le)⟩

theorem realizes_repStepBranch :
    RealizesRand .exact repStepBranch WordEncoding.encode WordEncoding.encode RepStepFits
      (fun y _ => coreTime y.1.1 y.1.2.1 + 2) (fun y _ => coreTime y.1.1 y.1.2.1 + 2) := by
  realize [realizes_coreRun]
  all_goals
    obtain ⟨⟨c, n, start, accept, scratch, keys, base⟩, k⟩ := d
    obtain ⟨x, params, cols, hn, hst, hac, hlay, hcols, hkey, hbase, hbfit⟩ := h
    dsimp only at *
    subst hn hst hac
    have hfr := hlay.front
    have g3 := hlay.scratch_le; have g4 := hlay.init₀; have g5 := hlay.init₁
    have g6 := hlay.init₂; have g7 := hlay.init₃
    have hlive : keys + k + 1 ≤ s.frontier := by omega
  · exact ⟨x, params, cols, rfl, rfl, rfl, hlay, hcols⟩
  · intro a s' hm
    obtain ⟨o, -, -, hvalid, -, -⟩ := (hlay.coreRun_refines hcols).exists_of_mem_support hm
    obtain ⟨ok, num, den⟩ := a
    dsimp only at hvalid ⊢
    split_ifs with h0
    · exact ⟨hfr.of_le (by omega), hfr.of_le (by omega)⟩
    · obtain ⟨g1, g2, g3⟩ := hvalid h0
      exact ⟨⟨hfr.of_le (by omega), packed_fits g1 g2 (by omega) hbfit⟩, hfr.of_le (by omega)⟩
  have hp := pathMax_le (p := coreRun (c, x.length, x.start.val, x.accept.val, scratch))
    (s := s) (K := 1) (g := fun a s => if a.1 = 0 then memoryCost (Memory.write (keys + k) 0) s
      else memoryCost (Memory.write (keys + k)
        ((base * base * a.2.2 / a.2.1 * base + a.2.2) * base + a.2.1)) s)
    fun a s' _ => by split_ifs <;> simp only [memoryCost_write, le_refl]
  omega

theorem realizes_repStep :
    RealizesRand .exact repStep WordEncoding.encode WordEncoding.encode RepStepFits
      (fun y _ => coreTime y.1.1 y.1.2.1 + 2) (fun y _ => coreTime y.1.1 y.1.2.1 + 2) :=
  realizes_repStepBranch.congr repStepBranch_eq

/-- The domain of the estimator: the hypotheses of `outerRun_law`, with room for the passes. -/
def OuterFits (w : ℕ) (y : CoreEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (s : Memory.State) :
    Prop :=
  ∃ (x : Instance) (params : SamplerParameters) (cols : Bool → ℕ), y.2.1 = x.length ∧
    y.2.2.1 = x.start.val ∧ y.2.2.2.1 = x.accept.val ∧
    CoreLayout x params w y.1 cols y.2.2.2.2.1 s.frontier ∧ ColumnsHold x cols s.mem ∧
    y.1.colF + x.states * x.states ≤ y.2.2.2.2.2.1 ∧
    y.1.colT + x.states * x.states ≤ y.2.2.2.2.2.1 ∧
    y.2.2.2.2.2.1 + y.2.2.2.2.2.2.2.2.1 ≤ y.1.live ∧
    (y.1.beta + 2 * y.1.cap) ^ x.length < y.2.2.2.2.2.2.1 ∧ Fits w (y.2.2.2.2.2.2.1 ^ 5) ∧
    y.2.2.2.2.2.1 + y.2.2.2.2.2.2.2.2.1 ≤ y.2.2.2.2.2.2.2.1 ∧
    y.2.2.2.2.2.2.2.1 + 3 * y.2.2.2.2.2.2.2.2.1 ≤ s.frontier ∧
    y.2.2.2.2.2.2.1 ^ 5 ≤ 2 ^ y.2.2.2.2.2.2.2.2.2 ∧ 0 < y.2.2.2.2.2.2.2.2.1 ∧
    Fits w (s.frontier + 3 + y.2.2.2.2.2.2.2.2.2 * (3 + 3 * y.2.2.2.2.2.2.2.2.1))

/-- The time budget of the estimator with `reps` repetitions and `passes` radix passes. -/
def outerTime (c : CoreEnv) (n reps passes : ℕ) : ℕ :=
  reps * (coreTime c n + 3) + 4 * reps + ((15 * reps + 8) * passes + 1) + passes * (reps + 1)

/-- The states reached by `j ≤ reps` repetitions: the keys of the coupled rates, and word fit. -/
theorem rep_reached {x : Instance} {params : SamplerParameters} {w : ℕ} {c : CoreEnv}
    {cols : Bool → ℕ} {scratch keys base : ℕ} {s : Memory.State}
    (hlay : CoreLayout x params w c cols scratch s.frontier) (hcols : ColumnsHold x cols s.mem)
    (hwf : Memory.WellFormed w s)
    (hkF : c.colF + x.states * x.states ≤ keys) (hkT : c.colT + x.states * x.states ≤ keys)
    (hbase : (c.beta + 2 * c.cap) ^ x.length < base) (hbfit : Fits w (base ^ 5)) {j : ℕ}
    (hj : keys + j ≤ c.live) {b : ℕ} {t : Memory.State}
    (hm : (b, t) ∈ (runAt w (randIterate repStep
      (c, x.length, x.start.val, x.accept.val, scratch, keys, base) j 0) s).support) :
    ∃ v, RepRel s keys base j v (b, t) ∧ Memory.WellFormed w t := by
  obtain ⟨v, -, h⟩ := ((repLoop_refines x params w s c cols scratch keys base j hlay hcols hkF
    hkT hj hbase hbfit).wellFormed hwf).exists_of_mem_support hm
  exact ⟨v, h⟩

theorem realizes_outerRun :
    RealizesRand .exact outerRun WordEncoding.encode WordEncoding.encode OuterFits
      (fun y _ => outerTime y.1 y.2.1 y.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2)
      (fun y _ => outerTime y.1 y.2.1 y.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2) := by
  realize [realizes_repStep, realizes_medianKey]
  all_goals
    obtain ⟨c, n, start, accept, scratch, keys, base, recs, reps, passes⟩ := d
    obtain ⟨x, params, cols, hn, hst, hac, hlay, hcols, hkF, hkT, hkeys, hbase, hbfit, hrecs,
      hrin, hpass, hreps, hfit⟩ := h
    dsimp only at *
    subst hn hst hac
    have hbpos : 0 < base := Nat.pos_of_ne_zero fun h => by subst h; simp at hbase
  · intro j hj b t hm
    obtain ⟨v, ⟨rfl, hlen, htf, hlow, -, -⟩, -⟩ :=
      rep_reached hlay hcols hmem hkF hkT hbase hbfit (by omega) hm
    refine ⟨x, params, cols, rfl, rfl, rfl, htf ▸ hlay, fun bb i jj => ?_,
      by dsimp only; omega, hbase, hbfit⟩
    have := mul_add_lt_mul i.isLt jj.isLt
    have g1 := hlay.colF; have g2 := hlay.colT
    rw [hlow _ (by cases bb <;> omega)]
    exact hcols bb i jj
  · intro a t hm
    obtain ⟨v, ⟨-, hlen, htf, -, hkv, -⟩, -⟩ :=
      rep_reached hlay hcols hmem hkF hkT hbase hbfit hkeys hm
    refine ⟨v.map (estimateKey base), by rw [List.length_map, hlen], fun i h => ?_, hrecs,
      htf ▸ hrin, hreps, htf ▸ hfit⟩
    rw [List.length_map] at h
    rw [hkv i (by omega), List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h, Option.getD_some]
  all_goals
    have hp := pathMax_le_iff (w := w) (K := 4 * reps + ((15 * reps + 8) * passes + 1) +
        passes * (reps + 1))
      (p := randIterate repStep (c, x.length, x.start.val, x.accept.val, scratch, keys, base)
        reps 0) (s := s)
      (g := fun _ t => memoryCost (medianKey (keys, recs, reps, passes)) t +
        passes * (reps + 1)) |>.mpr fun a t hm => by
      obtain ⟨v, ⟨-, hlen, htf, -, hkv, hbnd⟩, hwt⟩ :=
        rep_reached hlay hcols hmem hkF hkT hbase hbfit hkeys hm
      have hks : ∀ i (h : i < (v.map (estimateKey base)).length),
          t.mem (keys + i) = (v.map (estimateKey base))[i] := fun i h => by
        rw [List.length_map] at h
        rw [hkv i (by omega), List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h, Option.getD_some]
      have hl : (v.map (estimateKey base)).length = reps := by rw [List.length_map, hlen]
      have hm := medianKey_spec (passes := passes) (recs := recs) hwt hks (by rw [hl]; omega)
        (by rw [hl, htf]; exact hrin)
        (fun k hk => by
          obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hk
          exact (estimateKey_lt o hbpos (hbnd o ho)).trans_le hpass)
        (by rw [hl]; exact hreps) (by
          rw [hl, htf]
          refine hfit.of_le ?_
          have : passes * (2 + 3 * reps) ≤ passes * (3 + 3 * reps) :=
            Nat.mul_le_mul_left _ (by omega)
          omega)
      rw [hl] at hm
      have hc := (framedTriple_iff_realization.mp hm).2.1
      omega
    unfold outerTime
    nlinarith
end Cslib.Complexity.SharpNFA.Client
