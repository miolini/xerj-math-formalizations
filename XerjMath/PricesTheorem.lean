module

public import Mathlib.Tactic

/-!
# Price's Theorem

This file formalizes Price's theorem (1970) in evolutionary genetics and statistics:
for a finite population with frequencies `q : ι → ℝ` (`∑ i, q i = 1`), trait values
`z : ι → ℝ`, fitnesses `w : ι → ℝ` with nonzero mean fitness `w̄ = ∑ i, q i * w i`,
offspring frequencies `q' i = q i * w i / w̄`, and offspring trait values
`z' i = z i + Δz i`, we have:
- `prices_theorem`: `w̄ * (E q' z' - E q z) = Cov q w z + E q (fun i => w i * Δz i)`
- `prices_theorem_counts`: count-based formulation with `n_i, n'_i = w_i * n_i`
- `robertson_price_identity`: when `Δz = 0`, `E q' z - E q z = Cov q w z / w̄`
- `fisher_fundamental_theorem`: when `z = w`, `Δz = 0`, `w̄ > 0`, `E q' w - E q w = Var q w / w̄ ≥ 0`.
-/

public section

namespace PricesTheorem

open scoped BigOperators

/-- Weighted expectation of `x : ι → ℝ` with respect to weights `q : ι → ℝ`. -/
def expectation {ι : Type*} [Fintype ι] (q x : ι → ℝ) : ℝ :=
  ∑ i : ι, q i * x i

/-- Weighted covariance of `x, y : ι → ℝ` with respect to weights `q : ι → ℝ`. -/
def covariance {ι : Type*} [Fintype ι] (q x y : ι → ℝ) : ℝ :=
  ∑ i : ι, q i * (x i - expectation q x) * (y i - expectation q y)

/-- Weighted variance of `x : ι → ℝ` with respect to weights `q : ι → ℝ`. -/
def variance {ι : Type*} [Fintype ι] (q x : ι → ℝ) : ℝ :=
  covariance q x x

lemma covariance_eq_expectation_mul_sub {ι : Type*} [Fintype ι] (q x y : ι → ℝ)
    (hq : ∑ i : ι, q i = 1) :
    covariance q x y = expectation q (fun i => x i * y i) - expectation q x * expectation q y := by
  unfold covariance expectation
  have h1 : ∑ i : ι, q i * (x i - ∑ j : ι, q j * x j) * (y i - ∑ j : ι, q j * y j) =
      ∑ i : ι, (q i * (x i * y i) - (∑ j : ι, q j * y j) * (q i * x i) -
        (∑ j : ι, q j * x j) * (q i * y i) +
        ((∑ j : ι, q j * x j) * (∑ j : ι, q j * y j)) * q i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hq]
  ring

lemma variance_nonneg {ι : Type*} [Fintype ι] (q x : ι → ℝ) (hq_nonneg : ∀ i, 0 ≤ q i) :
    0 ≤ variance q x := by
  unfold variance covariance
  refine Finset.sum_nonneg fun i _ => ?_
  have hsq : 0 ≤ (x i - expectation q x) * (x i - expectation q x) := mul_self_nonneg _
  nlinarith [hq_nonneg i]

/-- **Price's theorem** (frequency form): `w̄ * (E q' z' - E q z) = Cov q w z + E q (w * Δz)`. -/
theorem prices_theorem {ι : Type*} [Fintype ι]
    (q w z Δz : ι → ℝ) (hq : ∑ i : ι, q i = 1)
    (hw_ne : expectation q w ≠ 0) :
    let wbar := expectation q w
    let q' : ι → ℝ := fun i => q i * w i / wbar
    let z' : ι → ℝ := fun i => z i + Δz i
    wbar * (expectation q' z' - expectation q z) =
      covariance q w z + expectation q (fun i => w i * Δz i) := by
  dsimp only
  rw [covariance_eq_expectation_mul_sub q w z hq]
  unfold expectation at hw_ne ⊢
  have hq'_sum : ∑ i : ι, (q i * w i / ∑ j : ι, q j * w j) * (z i + Δz i) =
      (∑ i : ι, q i * (w i * z i) + ∑ i : ι, q i * (w i * Δz i)) / ∑ j : ι, q j * w j := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hq'_sum]
  field_simp [hw_ne]
  ring

/-- **Price's theorem** (population-count form): for type counts `n : ι → ℝ` with positive
total count `N = ∑ i, n i` and offspring counts `n' i = w i * n i` with `∑ i, n' i ≠ 0`,
`w̄ * (z̄' - z̄) = Cov(w, z) + E(w * Δz)`. -/
theorem prices_theorem_counts {ι : Type*} [Fintype ι]
    (n w z Δz : ι → ℝ)
    (hN : ∑ i : ι, n i ≠ 0)
    (hw_ne : expectation (fun i => n i / ∑ j : ι, n j) w ≠ 0) :
    let N := ∑ i : ι, n i
    let q : ι → ℝ := fun i => n i / N
    let n' : ι → ℝ := fun i => w i * n i
    let N' := ∑ i : ι, n' i
    let q' : ι → ℝ := fun i => n' i / N'
    let z' : ι → ℝ := fun i => z i + Δz i
    expectation q w * (expectation q' z' - expectation q z) =
      covariance q w z + expectation q (fun i => w i * Δz i) := by
  dsimp only
  have hq : ∑ i : ι, n i / ∑ j : ι, n j = 1 := by
    rw [← Finset.sum_div, div_self hN]
  have hN'_eq : ∑ i : ι, w i * n i =
      (∑ j : ι, n j) * expectation (fun i => n i / ∑ j : ι, n j) w := by
    unfold expectation at hw_ne ⊢
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hN]
  have hq'_eq : (fun i => w i * n i / ∑ j : ι, w j * n j) =
      (fun i => (n i / ∑ j : ι, n j) * w i / expectation (fun i => n i / ∑ j : ι, n j) w) := by
    ext i
    rw [hN'_eq]
    field_simp [hN, hw_ne]
  rw [hq'_eq]
  exact prices_theorem (fun i => n i / ∑ j : ι, n j) w z Δz hq hw_ne

/-- **Robertson-Price identity**: when there is no transmission bias (`Δz = 0`),
the change in mean trait equals `Cov(w, z) / w̄`. -/
theorem robertson_price_identity {ι : Type*} [Fintype ι]
    (q w z : ι → ℝ) (hq : ∑ i : ι, q i = 1) (hw_ne : expectation q w ≠ 0) :
    let wbar := expectation q w
    let q' : ι → ℝ := fun i => q i * w i / wbar
    expectation q' z - expectation q z = covariance q w z / wbar := by
  have h := prices_theorem q w z (fun _ => 0) hq hw_ne
  dsimp only at h ⊢
  simp only [add_zero, mul_zero, expectation, Finset.sum_const_zero] at h
  rw [eq_div_iff hw_ne]
  unfold expectation
  linarith

/-- **Fisher's fundamental theorem of natural selection**: when `z = w` and `Δz = 0`
with nonnegative frequencies `q` and `w̄ > 0`, the change in mean fitness equals
`Var(w) / w̄ ≥ 0`. -/
theorem fisher_fundamental_theorem {ι : Type*} [Fintype ι]
    (q w : ι → ℝ) (hq : ∑ i : ι, q i = 1) (hq_nonneg : ∀ i, 0 ≤ q i)
    (hw_pos : 0 < expectation q w) :
    let wbar := expectation q w
    let q' : ι → ℝ := fun i => q i * w i / wbar
    expectation q' w - expectation q w = variance q w / wbar ∧
      0 ≤ expectation q' w - expectation q w := by
  have hrob := robertson_price_identity q w w hq hw_pos.ne'
  dsimp only at hrob ⊢
  refine ⟨hrob, ?_⟩
  rw [hrob]
  exact div_nonneg (variance_nonneg q w hq_nonneg) hw_pos.le

end PricesTheorem
