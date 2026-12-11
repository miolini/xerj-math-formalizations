module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Holland's Schema Theorem

This file formalizes **Holland's schema theorem** (`Q357192`) in evolutionary computation
over binary strings `Fin L → Bool` (`L ≥ 2`).

A schema `H : Fin L → Option Bool` specifies fixed bits (`some b`) and wildcards (`none`),
with **order** `o(H)` (number of fixed positions) and **defining length** `δ(H)` (span between
the outermost fixed positions). Under fitness-proportionate selection, single-point crossover
with probability `p_c ∈ [0, 1]`, and independent bitwise mutation with probability `p_m ∈ [0, 1]`:

## Main Results

* `HollandSchema.crossover_safe_card`: out of `L - 1` single-point crossover cut sites,
  at least `(L - 1) - δ(H)` leave `H` unbroken.
* `HollandSchema.bernoulli_sub`: `(1 - p_m) ^ k ≥ 1 - k * p_m` for `p_m ∈ [0, 1]`.
* `HollandSchema.holland_schema_multiplicative`:
  `expectedCount ≥ m(H) * (f(H) / f̄) * (1 - p_c * δ(H) / (L - 1)) * (1 - p_m) ^ o(H)`.
* `HollandSchema.holland_schema_linearized`:
  `expectedCount ≥ m(H) * (f(H) / f̄) * (1 - p_c * δ(H) / (L - 1) - o(H) * p_m)`.
-/

public section

namespace HollandSchema

/-- A binary schema of length `L`: `some b` fixes bit `b`, `none` is a wildcard `*`. -/
abbrev Schema (L : ℕ) := Fin L → Option Bool

/-- A binary string `x : Fin L → Bool` matches schema `H` iff it agrees on all fixed positions. -/
def Schema.Matches {L : ℕ} (H : Schema L) (x : Fin L → Bool) : Prop :=
  ∀ i : Fin L, ∀ b : Bool, H i = some b → x i = b

instance {L : ℕ} (H : Schema L) : DecidablePred H.Matches :=
  fun x => inferInstanceAs (Decidable (∀ i : Fin L, ∀ b : Bool, H i = some b → x i = b))

/-- The set of fixed (non-wildcard) positions of `H`. -/
def Schema.fixedPositions {L : ℕ} (H : Schema L) : Finset (Fin L) :=
  Finset.univ.filter fun i => (H i).isSome

/-- The order `o(H)` of a schema `H`: the number of fixed positions. -/
def Schema.order {L : ℕ} (H : Schema L) : ℕ :=
  H.fixedPositions.card

/-- The defining length `δ(H)` of a schema `H`: the distance between its outermost fixed
positions (`0` if `H` has no fixed positions). -/
def Schema.definingLength {L : ℕ} (H : Schema L) : ℕ :=
  if h : H.fixedPositions.Nonempty then
    (H.fixedPositions.max' h).1 - (H.fixedPositions.min' h).1
  else 0

lemma Schema.definingLength_le {L : ℕ} (H : Schema L) :
    H.definingLength ≤ L - 1 := by
  unfold Schema.definingLength
  split_ifs with h
  · have hmax : (H.fixedPositions.max' h).1 < L := (H.fixedPositions.max' h).2
    omega
  · omega

/-- Single-point crossover of `x` and `y` at cut site `k : Fin (L - 1)` (taking `x` on
indices `≤ k` and `y` on indices `> k`). -/
def crossover {L : ℕ} (x y : Fin L → Bool) (k : Fin (L - 1)) : Fin L → Bool :=
  fun i => if i.1 ≤ k.1 then x i else y i

/-- A cut site `k : Fin (L - 1)` is safe for `H` if it does not split `H`'s fixed positions:
either all fixed positions are `> k` or all fixed positions are `≤ k`. -/
def IsSafeCut {L : ℕ} (H : Schema L) (k : Fin (L - 1)) : Prop :=
  (∀ i ∈ H.fixedPositions, k.1 < i.1) ∨ (∀ i ∈ H.fixedPositions, i.1 ≤ k.1)

instance {L : ℕ} (H : Schema L) : DecidablePred (IsSafeCut H) :=
  fun k => inferInstanceAs (Decidable
    ((∀ i ∈ H.fixedPositions, k.1 < i.1) ∨ (∀ i ∈ H.fixedPositions, i.1 ≤ k.1)))

lemma matches_crossover_of_safeCut {L : ℕ} {H : Schema L} {x y : Fin L → Bool}
    {k : Fin (L - 1)} (hx : H.Matches x) (hsafe : IsSafeCut H k) :
    H.Matches (crossover x y k) ∨ H.Matches (crossover y x k) := by
  rcases hsafe with hleft | hright
  · right
    intro i b hi
    have himem : i ∈ H.fixedPositions := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi]⟩
    have hlt : k.1 < i.1 := hleft i himem
    simp only [crossover, not_le.mpr hlt, ↓reduceIte]
    exact hx i b hi
  · left
    intro i b hi
    have himem : i ∈ H.fixedPositions := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi]⟩
    have hle : i.1 ≤ k.1 := hright i himem
    simp only [crossover, hle, ↓reduceIte]
    exact hx i b hi

/-- Out of `L - 1` cut sites, at least `(L - 1) - δ(H)` are safe for `H`. -/
theorem crossover_safe_card {L : ℕ} (hL : 2 ≤ L) (H : Schema L) :
    (L - 1) - H.definingLength ≤ (Finset.univ.filter (IsSafeCut H)).card := by
  by_cases hne : H.fixedPositions.Nonempty
  · let iMin := H.fixedPositions.min' hne
    let iMax := H.fixedPositions.max' hne
    have hδ : H.definingLength = iMax.1 - iMin.1 := by
      simp [Schema.definingLength, hne, iMax, iMin]
    have hsafe_sub : Finset.univ.filter (fun k : Fin (L - 1) => k.1 < iMin.1 ∨ iMax.1 ≤ k.1) ⊆
        Finset.univ.filter (IsSafeCut H) := by
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with hk1 | hk2
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl fun i hi => ?_⟩
        have hmin : iMin ≤ i := Finset.min'_le _ i hi
        exact lt_of_lt_of_le hk1 hmin
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr fun i hi => ?_⟩
        have hmax : i ≤ iMax := Finset.le_max' _ i hi
        exact le_trans hmax hk2
    have hunsafe_le : (Finset.univ.filter (fun k : Fin (L - 1) => iMin.1 ≤ k.1 ∧ k.1 < iMax.1)).card ≤
        iMax.1 - iMin.1 := by
      have hinj : ∀ a ∈ Finset.univ.filter (fun k : Fin (L - 1) => iMin.1 ≤ k.1 ∧ k.1 < iMax.1),
          ∀ b ∈ Finset.univ.filter (fun k : Fin (L - 1) => iMin.1 ≤ k.1 ∧ k.1 < iMax.1),
          a.1 = b.1 → a = b := fun a _ b _ hab => Fin.ext hab
      calc (Finset.univ.filter (fun k : Fin (L - 1) => iMin.1 ≤ k.1 ∧ k.1 < iMax.1)).card
          = ((Finset.univ.filter (fun k : Fin (L - 1) => iMin.1 ≤ k.1 ∧ k.1 < iMax.1)).image
              Fin.val).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Ico iMin.1 iMax.1).card := by
            refine Finset.card_le_card ?_
            intro m hm
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
            exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2
        _ = iMax.1 - iMin.1 := Nat.card_Ico iMin.1 iMax.1
    have hminmax : iMin.1 ≤ iMax.1 := Finset.min'_le _ iMax (Finset.max'_mem _ hne)
    have hcomp : (Finset.univ.filter (fun k : Fin (L - 1) => k.1 < iMin.1 ∨ iMax.1 ≤ k.1)).card +
        (Finset.univ.filter (fun k : Fin (L - 1) => iMin.1 ≤ k.1 ∧ k.1 < iMax.1)).card = L - 1 := by
      rw [← Finset.card_union_of_disjoint]
      · have hunion : Finset.univ.filter (fun k : Fin (L - 1) => k.1 < iMin.1 ∨ iMax.1 ≤ k.1) ∪
            Finset.univ.filter (fun k : Fin (L - 1) => iMin.1 ≤ k.1 ∧ k.1 < iMax.1) = Finset.univ := by
          ext k
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases h1 : k.1 < iMin.1
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : k.1 < iMax.1
            · exact Or.inr ⟨not_lt.mp h1, h2⟩
            · exact Or.inl (Or.inr (not_lt.mp h2))
        rw [hunion, Finset.card_fin]
      · rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 := (Finset.mem_filter.mp hk1).2
        have h2 := (Finset.mem_filter.mp hk2).2
        have h2a := h2.1
        have h2b := h2.2
        rcases h1 with h1 | h1 <;> omega
    have hle1 := Finset.card_le_card hsafe_sub
    omega
  · have hδ : H.definingLength = 0 := by simp [Schema.definingLength, hne]
    have hall : Finset.univ.filter (IsSafeCut H) = Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      left
      intro i hi
      exact absurd ⟨i, hi⟩ hne
    rw [hδ, hall, Finset.card_fin]
    omega

/-- Bernoulli's inequality for `1 - p`: `(1 - p) ^ k ≥ 1 - k * p` when `p ∈ [0, 1]`. -/
theorem bernoulli_sub {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * p ≤ (1 - p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1p : 0 ≤ 1 - p := by linarith
    have hmul := mul_le_mul_of_nonneg_right ih h1p
    have hk_p : 0 ≤ (k : ℝ) * p ^ 2 := by positivity
    nlinarith

/-- Population of `N` binary strings of length `L` with nonnegative fitnesses. -/
structure Population (L N : ℕ) where
  chrom : Fin N → (Fin L → Bool)
  fit : Fin N → ℝ
  fit_nonneg : ∀ i, 0 ≤ fit i

/-- Count `m(H, t)` of individuals in `pop` matching schema `H`. -/
def countMatch {L N : ℕ} (H : Schema L) (pop : Population L N) : ℕ :=
  (Finset.univ.filter fun i => H.Matches (pop.chrom i)).card

/-- Average fitness `f̄` of the population. -/
noncomputable def avgFit {L N : ℕ} (pop : Population L N) : ℝ :=
  (∑ i : Fin N, pop.fit i) / (N : ℝ)

/-- Average fitness `f(H)` of individuals matching schema `H` (`0` if `m(H, t) = 0`). -/
noncomputable def schemaAvgFit {L N : ℕ} (H : Schema L) (pop : Population L N) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i => H.Matches (pop.chrom i)), pop.fit i) /
    (countMatch H pop : ℝ)

/-- Crossover survival probability of a parent `x` paired with `y` under single-point
crossover with rate `p_c`: `1 - p_c` (no crossover) plus `p_c` times the fraction of
cut points at which the surviving offspring preserves `H`. -/
noncomputable def crossoverSurvivalProb {L : ℕ} (H : Schema L) (x y : Fin L → Bool)
    (p_c : ℝ) : ℝ :=
  (1 - p_c) * (if H.Matches x then 1 else 0) +
  p_c * (((Finset.univ.filter fun k : Fin (L - 1) =>
      H.Matches (crossover x y k) ∨ H.Matches (crossover y x k)).card : ℝ) / ((L - 1 : ℕ) : ℝ))

/-- Expected number of instances `E[m(H, t + 1)]` of schema `H` in the next generation
under fitness-proportionate selection, single-point crossover (`p_c`), and independent
bitwise mutation (`p_m`). -/
noncomputable def expectedNextCount {L N : ℕ} (H : Schema L) (pop : Population L N)
    (p_c p_m : ℝ) : ℝ :=
  let totalFit := ∑ i : Fin N, pop.fit i
  (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
    (pop.fit i / totalFit) * (pop.fit j / totalFit) *
      crossoverSurvivalProb H (pop.chrom i) (pop.chrom j) p_c * (1 - p_m) ^ H.order

private lemma selection_identity {L N : ℕ} (hN : 1 ≤ N) (H : Schema L) (pop : Population L N)
    (hm : 0 < countMatch H pop) (hfit : 0 < avgFit pop) :
    (N : ℝ) * ∑ i ∈ Finset.univ.filter (fun i => H.Matches (pop.chrom i)),
        (pop.fit i / (∑ k : Fin N, pop.fit k)) =
      (countMatch H pop : ℝ) * (schemaAvgFit H pop / avgFit pop) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmpos : (0 : ℝ) < (countMatch H pop : ℝ) := by exact_mod_cast hm
  have htot_pos : 0 < ∑ k : Fin N, pop.fit k := by
    unfold avgFit at hfit
    rw [lt_div_iff₀ hNpos, zero_mul] at hfit
    exact hfit
  unfold schemaAvgFit avgFit
  rw [← Finset.sum_div]
  field_simp

/-- **Holland's Schema Theorem (Multiplicative Form)**:
`E[m(H, t + 1)] ≥ m(H, t) * (f(H) / f̄) * (1 - p_c * δ(H) / (L - 1)) * (1 - p_m) ^ o(H)`. -/
theorem holland_schema_multiplicative {L N : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N)
    (H : Schema L) (pop : Population L N) {p_c p_m : ℝ}
    (hpc0 : 0 ≤ p_c) (hpc1 : p_c ≤ 1) (_hpm0 : 0 ≤ p_m) (hpm1 : p_m ≤ 1)
    (hm : 0 < countMatch H pop) (hfit : 0 < avgFit pop) :
    (countMatch H pop : ℝ) * (schemaAvgFit H pop / avgFit pop) *
        (1 - p_c * (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ)) * (1 - p_m) ^ H.order ≤
      expectedNextCount H pop p_c p_m := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hL1pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
  have htot_pos : 0 < ∑ k : Fin N, pop.fit k := by
    unfold avgFit at hfit
    rw [lt_div_iff₀ hNpos, zero_mul] at hfit
    exact hfit
  have hmut_nn : 0 ≤ (1 - p_m) ^ H.order := pow_nonneg (by linarith) _
  have hcross_ge : ∀ i j : Fin N, H.Matches (pop.chrom i) →
      1 - p_c * (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ) ≤
        crossoverSurvivalProb H (pop.chrom i) (pop.chrom j) p_c := by
    intro i j hi
    unfold crossoverSurvivalProb
    simp only [hi, ↓reduceIte, mul_one]
    have hsafe_sub : Finset.univ.filter (IsSafeCut H) ⊆
        Finset.univ.filter (fun k : Fin (L - 1) =>
          H.Matches (crossover (pop.chrom i) (pop.chrom j) k) ∨
          H.Matches (crossover (pop.chrom j) (pop.chrom i) k)) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        matches_crossover_of_safeCut hi (Finset.mem_filter.mp hk).2⟩
    have hcard_ge : ((L - 1 - H.definingLength : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun k : Fin (L - 1) =>
          H.Matches (crossover (pop.chrom i) (pop.chrom j) k) ∨
          H.Matches (crossover (pop.chrom j) (pop.chrom i) k)).card : ℝ) := by
      exact_mod_cast le_trans (crossover_safe_card hL H) (Finset.card_le_card hsafe_sub)
    have hδ_le : H.definingLength ≤ L - 1 := H.definingLength_le
    have hcast : ((L - 1 - H.definingLength : ℕ) : ℝ) =
        ((L - 1 : ℕ) : ℝ) - (H.definingLength : ℝ) :=
      Nat.cast_sub hδ_le
    have hdiv_ge : 1 - (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun k : Fin (L - 1) =>
          H.Matches (crossover (pop.chrom i) (pop.chrom j) k) ∨
          H.Matches (crossover (pop.chrom j) (pop.chrom i) k)).card : ℝ) / ((L - 1 : ℕ) : ℝ) := by
      calc 1 - (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ)
          = (((L - 1 : ℕ) : ℝ) - (H.definingLength : ℝ)) / ((L - 1 : ℕ) : ℝ) := by
            field_simp
        _ = ((L - 1 - H.definingLength : ℕ) : ℝ) / ((L - 1 : ℕ) : ℝ) := by rw [hcast]
        _ ≤ _ := div_le_div_of_nonneg_right hcard_ge hL1pos.le
    calc 1 - p_c * (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ)
        = (1 - p_c) + p_c * (1 - (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ)) := by ring
      _ ≤ (1 - p_c) + p_c * (((Finset.univ.filter fun k : Fin (L - 1) =>
            H.Matches (crossover (pop.chrom i) (pop.chrom j) k) ∨
            H.Matches (crossover (pop.chrom j) (pop.chrom i) k)).card : ℝ) /
            ((L - 1 : ℕ) : ℝ)) := by gcongr
  have hcross_nn : ∀ i j : Fin N, 0 ≤ crossoverSurvivalProb H (pop.chrom i) (pop.chrom j) p_c := by
    intro i j
    unfold crossoverSurvivalProb
    have h1 : 0 ≤ 1 - p_c := by linarith
    positivity
  let S := Finset.univ.filter (fun i : Fin N => H.Matches (pop.chrom i))
  have hsum_ge : ∑ i ∈ S, ∑ j : Fin N,
        (pop.fit i / ∑ k, pop.fit k) * (pop.fit j / ∑ k, pop.fit k) *
          (1 - p_c * (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ)) * (1 - p_m) ^ H.order ≤
      ∑ i : Fin N, ∑ j : Fin N,
        (pop.fit i / ∑ k, pop.fit k) * (pop.fit j / ∑ k, pop.fit k) *
          crossoverSurvivalProb H (pop.chrom i) (pop.chrom j) p_c * (1 - p_m) ^ H.order := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun i : Fin N => H.Matches (pop.chrom i)) Finset.univ) ?_)
    · refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ => ?_
      have hfit_i : 0 ≤ pop.fit i / ∑ k, pop.fit k := div_nonneg (pop.fit_nonneg i) htot_pos.le
      have hfit_j : 0 ≤ pop.fit j / ∑ k, pop.fit k := div_nonneg (pop.fit_nonneg j) htot_pos.le
      have hc := hcross_ge i j (Finset.mem_filter.mp hi).2
      gcongr
    · intro i _ _
      refine Finset.sum_nonneg fun j _ => ?_
      have hfit_i : 0 ≤ pop.fit i / ∑ k, pop.fit k := div_nonneg (pop.fit_nonneg i) htot_pos.le
      have hfit_j : 0 ≤ pop.fit j / ∑ k, pop.fit k := div_nonneg (pop.fit_nonneg j) htot_pos.le
      exact mul_nonneg (mul_nonneg (mul_nonneg hfit_i hfit_j) (hcross_nn i j)) hmut_nn
  have hsum_j_one : ∑ j : Fin N, (pop.fit j / ∑ k, pop.fit k) = 1 := by
    rw [← Finset.sum_div, div_self htot_pos.ne']
  have hLHS : (N : ℝ) * ∑ i ∈ S, ∑ j : Fin N,
        (pop.fit i / ∑ k, pop.fit k) * (pop.fit j / ∑ k, pop.fit k) *
          (1 - p_c * (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ)) * (1 - p_m) ^ H.order =
      (countMatch H pop : ℝ) * (schemaAvgFit H pop / avgFit pop) *
        (1 - p_c * (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ)) * (1 - p_m) ^ H.order := by
    have hinner : ∀ i ∈ S, ∑ j : Fin N,
          (pop.fit i / ∑ k, pop.fit k) * (pop.fit j / ∑ k, pop.fit k) *
            (1 - p_c * (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ)) * (1 - p_m) ^ H.order =
        (pop.fit i / ∑ k, pop.fit k) *
          ((1 - p_c * (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ)) * (1 - p_m) ^ H.order) := by
      intro i _
      calc ∑ j : Fin N,
            (pop.fit i / ∑ k, pop.fit k) * (pop.fit j / ∑ k, pop.fit k) *
              (1 - p_c * (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ)) * (1 - p_m) ^ H.order
          = (pop.fit i / ∑ k, pop.fit k) *
              ((1 - p_c * (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ)) * (1 - p_m) ^ H.order) *
              ∑ j : Fin N, (pop.fit j / ∑ k, pop.fit k) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = _ := by rw [hsum_j_one, mul_one]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← mul_assoc,
      selection_identity hN H pop hm hfit]
    ring
  unfold expectedNextCount
  rw [← hLHS]
  exact mul_le_mul_of_nonneg_left hsum_ge hNpos.le

/-- **Holland's Schema Theorem (Linearized Form)**:
`E[m(H, t + 1)] ≥ m(H, t) * (f(H) / f̄) * (1 - p_c * δ(H) / (L - 1) - o(H) * p_m)`. -/
theorem holland_schema_linearized {L N : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N)
    (H : Schema L) (pop : Population L N) {p_c p_m : ℝ}
    (hpc0 : 0 ≤ p_c) (hpc1 : p_c ≤ 1) (hpm0 : 0 ≤ p_m) (hpm1 : p_m ≤ 1)
    (hm : 0 < countMatch H pop) (hfit : 0 < avgFit pop) :
    (countMatch H pop : ℝ) * (schemaAvgFit H pop / avgFit pop) *
        (1 - p_c * (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ) - (H.order : ℝ) * p_m) ≤
      expectedNextCount H pop p_c p_m := by
  have hmult := holland_schema_multiplicative hL hN H pop hpc0 hpc1 hpm0 hpm1 hm hfit
  have hbern := bernoulli_sub hpm0 hpm1 H.order
  let a := 1 - p_c * (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ)
  have ha0 : 0 ≤ a := by
    dsimp only [a]
    have hL1pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
    have hδ_le : (H.definingLength : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by
      exact_mod_cast H.definingLength_le
    have hdiv_le : (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hL1pos).mpr hδ_le
    rw [mul_div_assoc]
    nlinarith
  have ha1 : a ≤ 1 := by
    dsimp only [a]
    have hnn : 0 ≤ p_c * (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ) := by positivity
    linarith
  have hlin_le : a - (H.order : ℝ) * p_m ≤ a * (1 - p_m) ^ H.order := by
    calc a - (H.order : ℝ) * p_m
        ≤ a - a * ((H.order : ℝ) * p_m) := by
          have hmul : a * ((H.order : ℝ) * p_m) ≤ 1 * ((H.order : ℝ) * p_m) :=
            mul_le_mul_of_nonneg_right ha1 (by positivity)
          linarith
      _ = a * (1 - (H.order : ℝ) * p_m) := by ring
      _ ≤ a * (1 - p_m) ^ H.order := mul_le_mul_of_nonneg_left hbern ha0
  have hsel_nn : 0 ≤ (countMatch H pop : ℝ) * (schemaAvgFit H pop / avgFit pop) := by
    have hnum_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => H.Matches (pop.chrom i)), pop.fit i :=
      Finset.sum_nonneg fun i _ => pop.fit_nonneg i
    have hs_nn : 0 ≤ schemaAvgFit H pop := div_nonneg hnum_nn (Nat.cast_nonneg _)
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hs_nn hfit.le)
  have hmul_le : (countMatch H pop : ℝ) * (schemaAvgFit H pop / avgFit pop) *
        (a - (H.order : ℝ) * p_m) ≤
      (countMatch H pop : ℝ) * (schemaAvgFit H pop / avgFit pop) *
        (a * (1 - p_m) ^ H.order) :=
    mul_le_mul_of_nonneg_left hlin_le hsel_nn
  have heq1 : a - (H.order : ℝ) * p_m =
      1 - p_c * (H.definingLength : ℝ) / ((L - 1 : ℕ) : ℝ) - (H.order : ℝ) * p_m := rfl
  rw [heq1] at hmul_le
  linarith [hmul_le, hmult]

end HollandSchema
