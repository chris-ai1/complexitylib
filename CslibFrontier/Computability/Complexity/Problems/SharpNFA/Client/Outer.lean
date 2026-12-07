/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.RepRun
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Client.Median

/-!
# The amplified estimator

`outerRun` runs the repetitions, takes the median key by radix sort and returns it. Decoded by
`decodeEstimate base` (the fraction of its two lowest digits in base `base`), its output has
exactly the law of `estimate` with the given parameters (`outerRun_law`).

## Main definitions

* `medianValue`: the upper median of the decoded estimates, as in `estimate_from_rates`.
* `outerRun`: the repetitions and the median.

## Main results

* `decode_median_keys`: the decoded median key is the median of the decoded estimates.
* `eval_mapM_congr`: independent runs of programs with equal laws have equal laws.
* `outerRun_law`: the law of the decoded output is `estimate`.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.Algorithms.WordRAM Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The upper median of the decoded estimates of the rates `v`. -/
def medianValue (v : List (Option Rate)) : ℚ :=
  let decoded := v.map fun rate => (rate.map fun p => p.value⁻¹).getD 0
  (decoded.mergeSort fun a b => decide (a ≤ b))[decoded.length / 2]?.getD 0

/-- **The median key.** The decoded upper median of the keys is the upper median of the decoded
estimates. -/
theorem decode_median_keys (base : ℕ) (v : List (Option Rate))
    (hv : ∀ o ∈ v, ∀ r ∈ o, r.num < base ∧ r.den < base) :
    decodeEstimate base (((v.map (estimateKey base)).mergeSort fun a b => decide (a ≤ b))[
      v.length / 2]?.getD 0) = medianValue v := by
  have hmono := map_mergeSort_of_monotoneOn (decodeEstimate base) (v.map (estimateKey base))
    fun a ha b hb hab => by
      obtain ⟨o₁, ho₁, rfl⟩ := List.mem_map.mp ha
      obtain ⟨o₂, ho₂, rfl⟩ := List.mem_map.mp hb
      rw [decode_estimateKey o₁ (hv o₁ ho₁), decode_estimateKey o₂ (hv o₂ ho₂)]
      exact estimateValue_le_of_key_le o₁ o₂ (hv o₁ ho₁) (hv o₂ ho₂) hab
  have hmap : (v.map (estimateKey base)).map (decodeEstimate base) = v.map estimateValue := by
    rw [List.map_map]
    exact List.map_congr_left fun o ho => decode_estimateKey o (hv o ho)
  rw [hmap] at hmono
  unfold medianValue
  dsimp only
  change _ = ((v.map estimateValue).mergeSort fun a b => decide (a ≤ b))[
    (v.map estimateValue).length / 2]?.getD 0
  rw [← hmono, List.length_map, List.getElem?_map]
  cases ((v.map (estimateKey base)).mergeSort fun a b => decide (a ≤ b))[v.length / 2]? with
  | none => simp [decodeEstimate]
  | some k => rfl

theorem eval_mapM_congr {τ : Type} (l : List ℕ) {f g : ℕ → ProbComp τ}
    (h : ∀ a, ProbComp.eval (f a) = ProbComp.eval (g a)) :
    ProbComp.eval (l.mapM f) = ProbComp.eval (l.mapM g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons, ProbComp.eval_bind, h a, ih]

/-- The amplified estimator: the repetitions and the median key. -/
def outerRun : CoreEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Rand ℕ
  | (c, n, start, accept, scratch, keys, base, recs, reps, passes) => do
    let _ ← randIterate repStep (c, n, start, accept, scratch, keys, base) reps 0
    OracleComp.liftRight (medianKey (keys, recs, reps, passes))

/-- **The amplified estimator as a coupling.** `outerRun` is coupled with the repetitions of the
cached core run; its decoded output is the upper median of the decoded rates. -/
theorem outerRun_refines (x : Instance) (params : SamplerParameters) (w : ℕ) (s : Memory.State)
    (c : CoreEnv) (cols : Bool → ℕ) (scratch keys base recs reps passes : ℕ)
    (hlay : CoreLayout x params w c cols scratch s.frontier) (hcols : ColumnsHold x cols s.mem)
    (hwf : Memory.WellFormed w s)
    (hkF : c.colF + x.states * x.states ≤ keys) (hkT : c.colT + x.states * x.states ≤ keys)
    (hkeys : keys + reps ≤ c.live) (hbase : (c.beta + 2 * c.cap) ^ x.length < base)
    (hbfit : Fits w (base ^ 5)) (hrecs : keys + reps ≤ recs)
    (hrin : recs + 3 * reps ≤ s.frontier) (hpass : base ^ 5 ≤ 2 ^ passes) (hreps : 0 < reps)
    (hfit : Fits w (s.frontier + passes * (2 + 3 * reps))) :
    Refines w (outerRun (c, x.length, x.start.val, x.accept.val, scratch, keys, base, recs, reps,
        passes)) s
      (((List.range reps).mapM fun _ => runCachedCoreRate x params) >>= Pure.pure)
      fun v o => decodeEstimate base o.1 = medianValue v := by
  have hrep := (repLoop_refines x params w s c cols scratch keys base reps hlay hcols hkF hkT
    hkeys hbase hbfit).wellFormed hwf
  have hbpos : 0 < base := Nat.pos_of_ne_zero fun h => by subst h; simp at hbase
  dsimp only [outerRun]
  refine Refines.bind hrep fun v _ a t ⟨⟨ha, hlen, htf, _, hkv, hbnd⟩, hwt⟩ => ?_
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
    (by rw [hl]; exact hreps) (by rw [hl, htf]; exact hfit)
  rw [hl] at hm
  obtain ⟨hvh, -, -, hres⟩ := framedTriple_iff_realization.mp hm
  rw [← bind_pure (OracleComp.liftRight (medianKey (keys, recs, reps, passes)))]
  refine Refines.lift_bind hvh (Refines.pure ?_)
  rw [hres]
  rw [← hlen]
  exact decode_median_keys base v hbnd

/-- A client coupled like `outerRun` has the decoded law of `estimate`. -/
theorem law_of_refines {α : Type} (x : Instance) (params : SamplerParameters) (w : ℕ)
    (s : Memory.State) (base reps : ℕ) {p : Rand α} {out : α → ℕ}
    (h : Refines w p s (((List.range reps).mapM fun _ => runCachedCoreRate x params) >>=
      Pure.pure) fun v o => decodeEstimate base (out o.1) = medianValue v) :
    (runAt w p s).map (fun o => decodeEstimate base (out o.1)) =
      ProbComp.eval (estimate x params reps) := by
  rw [h.map_eq (f := medianValue) fun v o h => h, bind_pure, estimate_from_rates,
    ProbComp.eval_map, eval_mapM_congr _ fun _ => eval_runCachedCoreRate x params]
  rfl

/-- **The amplified estimator.** Decoded by `decodeEstimate base`, the output of `outerRun` has
the law of `estimate` with `reps ≥ 1` repetitions. -/
theorem outerRun_law (x : Instance) (params : SamplerParameters) (w : ℕ) (s : Memory.State)
    (c : CoreEnv) (cols : Bool → ℕ) (scratch keys base recs reps passes : ℕ)
    (hlay : CoreLayout x params w c cols scratch s.frontier) (hcols : ColumnsHold x cols s.mem)
    (hwf : Memory.WellFormed w s)
    (hkF : c.colF + x.states * x.states ≤ keys) (hkT : c.colT + x.states * x.states ≤ keys)
    (hkeys : keys + reps ≤ c.live) (hbase : (c.beta + 2 * c.cap) ^ x.length < base)
    (hbfit : Fits w (base ^ 5)) (hrecs : keys + reps ≤ recs)
    (hrin : recs + 3 * reps ≤ s.frontier) (hpass : base ^ 5 ≤ 2 ^ passes) (hreps : 0 < reps)
    (hfit : Fits w (s.frontier + passes * (2 + 3 * reps))) :
    RandValid w (outerRun (c, x.length, x.start.val, x.accept.val, scratch, keys, base, recs, reps,
        passes)) s ∧
      (runAt w (outerRun (c, x.length, x.start.val, x.accept.val, scratch, keys, base, recs, reps,
        passes)) s).map (fun o => decodeEstimate base o.1) =
      ProbComp.eval (estimate x params reps) := by
  have h := outerRun_refines x params w s c cols scratch keys base recs reps passes hlay hcols hwf
    hkF hkT hkeys hbase hbfit hrecs hrin hpass hreps hfit
  exact ⟨h.1, law_of_refines x params w s base reps (out := id) h⟩

end Cslib.Complexity.SharpNFA.Client
