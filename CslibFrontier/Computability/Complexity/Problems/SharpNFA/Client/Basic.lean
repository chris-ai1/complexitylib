/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Sampler
public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# The cached #NFA sampler as a memory client: layout and abstraction

The modules under `SharpNFA/Client/` restate the native machine of `SharpNFA.Machine` as memory
clients: deterministic phases are `Memory.Prog` programs certified by `realize`, and the two
thinning phases are `ProbOracleComp Memory.Op.Result` programs whose coins are uniform draws. Each
phase has a refinement lemma that reads its result and final memory back through the abstraction
below and compares them with the objects of `SharpNFA.Sampler`, and a `Memory.FramedTriple` cost
bound. The algorithm and its cubic cost are those of the native machine.

## Memory layout

All cells hold words. With `m = x.states`, `n = x.length`, `R = batchSize * batches` replicas and
the sample cap `cap`:

* Input. The input convention `Memory.State.init (countNFAInput x p t)` puts the header at
  addresses `1, …, 6` and the transition matrices by destination column after it: the cell
  `cols b + m * j + i` is `1` when `x.transition i b j` and `0` otherwise, where `cols false = 7`
  and `cols true = 7 + m * m` (`ColumnsHold`).
* Boolean rows. A row of `m` cells at `base` holds `0` or `1`; it denotes `rowAt mem base m`
  (a cell is set when it is nonzero).
* Witness rows. A witness row of `m` cells holds, for each destination `j`, the word
  `optionWord (x.predecessor row b j)`: `0` for none and `i + 1` for the first witnessing
  source `i`. Its membership row is its nonzero pattern.
* Live table. Row `d ≤ n` at `live + m * d` is `x.reachableAtLength d`.
* Cache. Sample number `k` of the current layer is the membership row at `cache + m * k`. The
  samples of bank `(i, r)` (state `i`, replica `r`) are consecutive; their first number and
  count are the two cells at `bankMeta + 2 * (R * i + r)`. The rate of state `i` is the unreduced
  pair at `rates + 2 * i`. Two copies of `cache`, `bankMeta` and `rates` alternate between layers.
* Extensions. The witness rows of sample `k` for the letters `false, true` are at
  `wit + m * (2 * k + b)` (`b` as `0, 1`); the number `2 * k + b` is the sample's *tag*.
* Staging. A destination's first thinning pass appends tags to `stage`; replica `r`'s slice is
  given by the two cells at `stageMeta + 2 * r`. The second pass writes the retained tags of one
  slice to `finish`, and their membership rows are copied to the next cache.
* Group totals. The `batches` totals of a destination's staged slice lengths are at `totals`.

## Decomposition

1. `liveTable`: the live table, by `witnessRow` (one `witnessEntry` scan per destination) and
   `membershipRow` (union of two witness rows).
2. `initBanks`: the initial rates, bank metadata and cache rows (`initialCachedSamples`).
3. `prepareExtensions`: both witness rows of every sample of the layer.
4. Per destination `j` (`sampleCachedState_eq`):
   * `minimumRate`: the first-stage rate `cachedPredecessorRate`, scanning the live row and both
     columns of `j`;
   * `stageReplica` (randomized): for each replica, scan the source banks in state order, the
     samples in bank order and the two letters, select the tags whose witness entry for `j` is
     the source, and keep each with a coin of probability `prior / rate source`
     (`normalize prior (cachedStateCandidates …)`);
   * `groupTotals`, `rankMedian` and `rateUpdate`: `replicaBatchTotals`, `median` and
     `Rate.update`;
   * `finishReplica` (randomized): thin each staged slice with probability `next / prior`, then
     `copyRetained` writes the membership rows of the retained tags to the next cache and the
     bank metadata, counting them into the cumulative total.
5. The layer loop checks the cap after each destination (`sampleCachedLayer_some`); the core
   loop runs the layers and reads the accepting state's rate (`runCachedCoreRate_of_live`); the
   outer loop repeats the core and takes the median of the decoded estimates (`estimate`).

The coins of the thinning phases draw `u` uniform below `q.num * p.den` and keep a candidate
when `u < p.num * q.den`; this is `ProbComp.bernoulliRat (p.value / q.value)` in law
(`Rate.ratioCoin_law` does the same natively).

## Abstraction

`decodeRate`, `decodeRow` and `decodeBanks` read rates, rows and the banks of a layer back from
memory; refinement lemmas state that a phase's final memory decodes to the corresponding
`Sampler` object, given that its initial memory decodes to the inputs of that object.

## Main definitions

* `optionWord`, `rowAt`, `ColumnsHold`: words of optional states, Boolean rows, the input matrices.
* `decodeRate`, `decodeRow`, `decodeBank`, `decodeBanks`: the abstraction of a layer.
* `firstIndex`: the first index of a Boolean predicate below a bound, as a word.
-/

@[expose] public section

namespace Cslib.Complexity.SharpNFA.Client

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The word of an optional state: `0` for none and `i + 1` for state `i`. -/
def optionWord {m : ℕ} : Option (Fin m) → ℕ
  | none => 0
  | some i => i.val + 1

theorem optionWord_le {m : ℕ} (o : Option (Fin m)) : optionWord o ≤ m := by
  cases o with
  | none => exact Nat.zero_le _
  | some i => exact i.isLt

theorem optionWord_ne_zero {m : ℕ} (o : Option (Fin m)) : optionWord o ≠ 0 ↔ o.isSome := by
  cases o <;> simp [optionWord]

/-- The Boolean row of `m` cells at `base`; a cell is set when it is nonzero. -/
def rowAt (mem : ℕ → ℕ) (base m : ℕ) : Fin m → Bool := fun j => mem (base + j.val) ≠ 0

/-- The two transition matrices of `x` by destination column: source `i` of column `j` of the
matrix of letter `b` is the cell `cols b + x.states * j + i`, holding `1` or `0`. -/
def ColumnsHold (x : Instance) (cols : Bool → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (b : Bool) (i j : Fin x.states),
    mem (cols b + x.states * j.val + i.val) = (x.transition i b j).toNat

/-- An unreduced rate from its two words, or the unit rate if they do not form one. -/
def decodeRate (num den : ℕ) : Rate :=
  if h : 0 < num ∧ num ≤ den then ⟨num, den, h.1, h.2⟩ else Rate.one

theorem decodeRate_eq (p : Rate) : decodeRate p.num p.den = p := by
  rw [decodeRate, dite_eq_left ⟨p.num_pos, p.num_le_den⟩]

/-- The rates stored at `rates`, decoded. -/
def storedRate (mem : ℕ → ℕ) (rates i : ℕ) : Rate :=
  decodeRate (mem (rates + 2 * i)) (mem (rates + 2 * i + 1))

theorem storedRate_num_den {mem : ℕ → ℕ} {rates i : ℕ}
    (h : 0 < mem (rates + 2 * i) ∧ mem (rates + 2 * i) ≤ mem (rates + 2 * i + 1)) :
    (storedRate mem rates i).num = mem (rates + 2 * i) ∧
      (storedRate mem rates i).den = mem (rates + 2 * i + 1) := by
  simp only [storedRate, decodeRate, dite_eq_left h, and_self]

/-- The membership row of `m` cells at `base` as a vector. -/
def decodeRow (mem : ℕ → ℕ) (base m : ℕ) : Vector Bool m := Vector.ofFn (rowAt mem base m)

/-- The rows of `count` consecutive samples from sample number `first` of the cache at `cache`. -/
def decodeBank (mem : ℕ → ℕ) (cache m first count : ℕ) : List (Vector Bool m) :=
  (List.range count).map fun k => decodeRow mem (cache + m * (first + k)) m

/-- The banks of a layer: the rate of each state and the bank of each replica. -/
def decodeBanks (x : Instance) (R : ℕ) (mem : ℕ → ℕ) (cache bankMeta rates : ℕ) :
    Array (StateSamples (Vector Bool x.states)) :=
  (List.range x.states).toArray.map fun i =>
    ⟨decodeRate (mem (rates + 2 * i)) (mem (rates + 2 * i + 1)),
      (List.range R).toArray.map fun r =>
        decodeBank mem cache x.states (mem (bankMeta + 2 * (R * i + r)))
          (mem (bankMeta + 2 * (R * i + r) + 1))⟩

/-- The first index below `k` satisfying `P`, as `i + 1`, or `0` if there is none. -/
def firstIndex (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if firstIndex P k = 0 ∧ P k = true then k + 1 else firstIndex P k

theorem firstIndex_eq_find (P : ℕ → Bool) (k : ℕ) :
    firstIndex P k = ((List.range k).find? P).elim 0 (· + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [firstIndex, ih, List.range_succ, List.find?_append]
    cases h : (List.range k).find? P with
    | none => cases hk : P k <;> simp [hk]
    | some i => simp

theorem firstIndex_eq_optionWord {m : ℕ} (P : ℕ → Bool) (f : Fin m → Bool)
    (hP : ∀ i (hi : i < m), P i = f ⟨i, hi⟩) :
    firstIndex P m = optionWord ((List.finRange m).find? f) := by
  have hf : P ∘ Fin.val = f := funext fun i => hP i i.isLt
  rw [firstIndex_eq_find, ← List.map_coe_finRange_eq_range, List.find?_map, hf]
  cases (List.finRange m).find? f <;> rfl

theorem firstIndex_congr {P Q : ℕ → Bool} {k : ℕ} (h : ∀ i < k, P i = Q i) :
    firstIndex P k = firstIndex Q k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [firstIndex, firstIndex, ih fun i hi => h i (by omega), h k (by omega)]

theorem firstIndex_le (P : ℕ → Bool) (k : ℕ) : firstIndex P k ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [firstIndex]; split_ifs <;> omega

/-- The witness entry read from memory is the first witnessing predecessor. -/
theorem firstIndex_predecessor (x : Instance) {cols : Bool → ℕ} {mem : ℕ → ℕ}
    (hcols : ColumnsHold x cols mem) (row : Fin x.states → Bool) (rowWord : ℕ → ℕ)
    (hrow : ∀ i (hi : i < x.states), rowWord i ≠ 0 ↔ row ⟨i, hi⟩) (b : Bool) (j : Fin x.states) :
    firstIndex (fun i => rowWord i ≠ 0 && mem (cols b + x.states * j.val + i) ≠ 0) x.states =
      optionWord (x.predecessor row b j) := by
  refine firstIndex_eq_optionWord _ _ fun i hi => ?_
  have hc := hcols b ⟨i, hi⟩ j
  dsimp only at hc
  rw [hc]
  have hr := hrow i hi
  cases h : row ⟨i, hi⟩ <;> cases x.transition ⟨i, hi⟩ b j <;> simp_all

/-! ## General helpers

The lemmas of this section are not specific to the sampler; they are candidates for
`CslibFrontier.Computability.WordRAM.Realization`. -/

/-- A loop domain from an invariant of the reached iteration states. -/
theorem iterationSafe_of_invariant {δ σ : Type} {body : δ × σ → Memory.Prog σ}
    {safe : ℕ → δ × σ → Memory.State → Prop} {w : ℕ} {d : δ} {n : ℕ} {a : σ} {s : Memory.State}
    (I : ℕ → σ → Memory.State → Prop) (h₀ : I 0 a s)
    (hstep : ∀ k < n, ∀ a t, I k a t → safe w (d, a) t ∧
      I (k + 1) ((Memory.spec 0).clientResult t (body (d, a)))
        ((Memory.spec 0).clientState t (body (d, a)))) :
    iterationSafe body safe w d n a s := by
  suffices ∀ j k a t, k + j = n → I k a t → iterationSafe body safe w d j a t from
    this n 0 a s (Nat.zero_add n) h₀
  intro j
  induction j with
  | zero => intro _ _ _ _ _; trivial
  | succ j ih =>
    intro k a t hk hI
    obtain ⟨hs, hI'⟩ := hstep k (by omega) a t hI
    exact ⟨hs, ih (k + 1) _ _ (by omega) hI'⟩

end Cslib.Complexity.SharpNFA.Client
