module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The Equal Incircles Theorem

This file formalizes the **Equal incircles theorem** (a classic 1788 Japanese Sangaku theorem
in plane geometry): given a triangle with apex `A`, altitude `h > 0` to its base line, and
points `P_0, P_1, ..., P_n` in strictly increasing order along the base line, if all `n`
adjacent sub-triangles `△ A P_j P_{j+1}` have the same inradius `r`, then for every `k`
(`1 ≤ k ≤ n`), all `k`-combined sub-triangles `△ A P_i P_{i+k}` also have the same inradius,
given explicitly by `(h / 2) * (1 - (1 - 2 * r / h) ^ k)`.

## Main results

* `EqualIncircles.inradiusBase`: the inradius `h * (y - x) / (y - x + √(x² + h²) + √(y² + h²))`
  of the triangle with apex `(0, h)` and base endpoints `(x, 0), (y, 0)` (`x < y`, `h > 0`).
* `EqualIncircles.one_sub_two_mul_inradius_div_height`: the fundamental Sangaku factorization
  `1 - 2 * inradiusBase h x y / h = ((√(x² + h²) + x) / h) / ((√(y² + h²) + y) / h)`.
* `EqualIncircles.one_sub_two_mul_inradius_div_height_prod`: telescoping product identity over
  `k` consecutive sub-triangles.
* `EqualIncircles.equal_incircles_formula`: closed-form formula
  `inradiusBase h (x i) (x (i + k)) = (h / 2) * (1 - (1 - 2 * r / h) ^ k)`.
* `EqualIncircles.equal_incircles`: **Equal incircles theorem**: all `k`-combined sub-triangles
  have equal inradii.
* `EqualIncircles.equal_incircles_euclidean`: coordinate-free Euclidean form in any real inner
  product space `E` (including `EuclideanSpace ℝ (Fin 2)`), relating `inradiusBase` to the
  genuine Euclidean inradius `K / s` of `△ A (P i) (P j)`.
* `EqualIncircles.one_sub_two_mul_inradius_div_height_tan`: trigonometric form
  `1 - 2 * r / h = Real.tan (α / 2) * Real.tan (β / 2)` for base angles `α, β ∈ (0, π)`.
-/

public section

namespace EqualIncircles

open Finset Real
open scoped RealInnerProductSpace

/-- The inradius of the triangle with apex `(0, h)` (`h > 0`) and base endpoints `(x, 0), (y, 0)`
(`x < y`), equal to `Area / semiperimeter = h * (y - x) / (y - x + √(x² + h²) + √(y² + h²))`. -/
@[expose] noncomputable def inradiusBase (h x y : ℝ) : ℝ :=
  h * (y - x) / (y - x + √(x ^ 2 + h ^ 2) + √(y ^ 2 + h ^ 2))

private lemma sqrt_sq_add_sq_gt_abs {h x : ℝ} (hh : 0 < h) :
    |x| < √(x ^ 2 + h ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith)

private lemma sqrt_add_pos {h x : ℝ} (hh : 0 < h) :
    0 < √(x ^ 2 + h ^ 2) + x := by
  have h1 := sqrt_sq_add_sq_gt_abs (x := x) hh
  linarith [neg_abs_le x]

private lemma denom_pos {h x y : ℝ} (hxy : x < y) :
    0 < y - x + √(x ^ 2 + h ^ 2) + √(y ^ 2 + h ^ 2) := by
  have hx : 0 ≤ √(x ^ 2 + h ^ 2) := Real.sqrt_nonneg _
  have hy : 0 ≤ √(y ^ 2 + h ^ 2) := Real.sqrt_nonneg _
  linarith

/-- **Fundamental Sangaku factorization**:
for `h > 0` and `x < y`,
`1 - 2 * inradiusBase h x y / h = ((√(x² + h²) + x) / h) / ((√(y² + h²) + y) / h)`. -/
theorem one_sub_two_mul_inradius_div_height {h x y : ℝ} (hh : 0 < h) (hxy : x < y) :
    1 - 2 * inradiusBase h x y / h =
      ((√(x ^ 2 + h ^ 2) + x) / h) / ((√(y ^ 2 + h ^ 2) + y) / h) := by
  set dx := √(x ^ 2 + h ^ 2)
  set dy := √(y ^ 2 + h ^ 2)
  have hdx_sq : dx ^ 2 = x ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hdy_sq : dy ^ 2 = y ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hden : y - x + dx + dy ≠ 0 := (denom_pos hxy).ne'
  have huy : dy + y ≠ 0 := (sqrt_add_pos hh).ne'
  unfold inradiusBase
  field_simp [hh.ne', hden, huy]
  nlinarith [hdx_sq, hdy_sq]

/-- **Telescoping product identity**: for any strictly increasing sequence `x : ℕ → ℝ` along the
base line and apex height `h > 0`,
`1 - 2 * inradiusBase h (x i) (x (i + k)) / h = ∏ j ∈ range k, (1 - 2 * inradiusBase h (x (i + j)) (x (i + j + 1)) / h)`. -/
theorem one_sub_two_mul_inradius_div_height_prod {h : ℝ} (hh : 0 < h)
    {x : ℕ → ℝ} (hx : StrictMono x) (i : ℕ) :
    ∀ k : ℕ, 1 ≤ k →
      1 - 2 * inradiusBase h (x i) (x (i + k)) / h =
        ∏ j ∈ Finset.range k, (1 - 2 * inradiusBase h (x (i + j)) (x (i + j + 1)) / h) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [Finset.prod_range_succ, ← ih hm1]
      have h1 : x i < x (i + (m + 1)) := hx (by omega)
      have h2 : x i < x (i + m) := hx (by omega)
      have h3 : x (i + m) < x (i + m + 1) := hx (by omega)
      rw [one_sub_two_mul_inradius_div_height hh h1,
        one_sub_two_mul_inradius_div_height hh h2,
        one_sub_two_mul_inradius_div_height hh h3]
      have hne : √(x (i + m) ^ 2 + h ^ 2) + x (i + m) ≠ 0 := (sqrt_add_pos hh).ne'
      rw [show i + (m + 1) = i + m + 1 by omega]
      field_simp [hne, hh.ne']

/-- **Closed-form formula for the Equal Incircles theorem**:
if all `n` adjacent sub-triangles `△ A P_j P_{j+1}` (`j < n`) have the same inradius `r`, then
for every `k ≥ 1` and `i` with `i + k ≤ n`,
`inradiusBase h (x i) (x (i + k)) = (h / 2) * (1 - (1 - 2 * r / h) ^ k)`. -/
theorem equal_incircles_formula {h r : ℝ} (hh : 0 < h) {n : ℕ}
    {x : ℕ → ℝ} (hx : StrictMono x)
    (heq : ∀ j < n, inradiusBase h (x j) (x (j + 1)) = r)
    {i k : ℕ} (hk : 1 ≤ k) (hik : i + k ≤ n) :
    inradiusBase h (x i) (x (i + k)) = (h / 2) * (1 - (1 - 2 * r / h) ^ k) := by
  have hprod := one_sub_two_mul_inradius_div_height_prod hh hx i k hk
  have hconst : ∏ j ∈ Finset.range k,
      (1 - 2 * inradiusBase h (x (i + j)) (x (i + j + 1)) / h) = (1 - 2 * r / h) ^ k := by
    have hterm : ∀ j ∈ Finset.range k,
        1 - 2 * inradiusBase h (x (i + j)) (x (i + j + 1)) / h = 1 - 2 * r / h := by
      intro j hj
      have hj' : i + j < n := by
        have := Finset.mem_range.mp hj
        omega
      rw [heq (i + j) hj']
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  rw [hconst] at hprod
  have hmul : 2 * inradiusBase h (x i) (x (i + k)) / h = 1 - (1 - 2 * r / h) ^ k := by linarith
  have h2 : inradiusBase h (x i) (x (i + k)) = (h / 2) * (2 * inradiusBase h (x i) (x (i + k)) / h) := by
    field_simp [hh.ne']
  rw [h2, hmul]

/-- **The Equal Incircles theorem**:
if all `n` adjacent sub-triangles `△ A P_j P_{j+1}` (`j < n`) have equal inradius `r`, then for
every `k ≥ 1`, any two `k`-combined sub-triangles `△ A P_{i₁} P_{i₁+k}` and `△ A P_{i₂} P_{i₂+k}`
have the same inradius. -/
theorem equal_incircles {h r : ℝ} (hh : 0 < h) {n : ℕ}
    {x : ℕ → ℝ} (hx : StrictMono x)
    (heq : ∀ j < n, inradiusBase h (x j) (x (j + 1)) = r)
    {i₁ i₂ k : ℕ} (hk : 1 ≤ k) (h1 : i₁ + k ≤ n) (h2 : i₂ + k ≤ n) :
    inradiusBase h (x i₁) (x (i₁ + k)) = inradiusBase h (x i₂) (x (i₂ + k)) := by
  rw [equal_incircles_formula hh hx heq hk h1, equal_incircles_formula hh hx heq hk h2]

/-- **Coordinate-free Euclidean Equal Incircles theorem**:
in any real inner product space `E`, let `A` be the apex, `P₀` the foot of the altitude onto the
base line with unit direction `e` (`‖e‖ = 1`, `⟪A - P₀, e⟫ = 0`, `h = ‖A - P₀‖ > 0`), and
`P i = P₀ + x i • e` (`StrictMono x`). For any `i < j`, define the Euclidean inradius
`triInradius i j = (h * dist (P i) (P j) / 2) / ((dist (P i) (P j) + dist A (P i) + dist A (P j)) / 2)`.
If all adjacent triangles `△ A (P j) (P (j + 1))` (`j < n`) have equal inradius `r`, then all
`k`-combined triangles `△ A (P i) (P (i + k))` (`1 ≤ k`, `i + k ≤ n`) have equal inradius. -/
theorem equal_incircles_euclidean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A P₀ e : E) (he : ‖e‖ = 1) (horth : ⟪A - P₀, e⟫ = 0) (hA : A ≠ P₀)
    {x : ℕ → ℝ} (hx : StrictMono x) {n : ℕ} {r : ℝ}
    (heq : ∀ j < n,
      let P := fun m => P₀ + x m • e
      let h := ‖A - P₀‖
      (h * dist (P j) (P (j + 1)) / 2) /
        ((dist (P j) (P (j + 1)) + dist A (P j) + dist A (P (j + 1))) / 2) = r)
    {i₁ i₂ k : ℕ} (hk : 1 ≤ k) (h1 : i₁ + k ≤ n) (h2 : i₂ + k ≤ n) :
    let P := fun m => P₀ + x m • e
    let h := ‖A - P₀‖
    (h * dist (P i₁) (P (i₁ + k)) / 2) /
      ((dist (P i₁) (P (i₁ + k)) + dist A (P i₁) + dist A (P (i₁ + k))) / 2) =
    (h * dist (P i₂) (P (i₂ + k)) / 2) /
      ((dist (P i₂) (P (i₂ + k)) + dist A (P i₂) + dist A (P (i₂ + k))) / 2) := by
  intro P h
  have hh : 0 < h := norm_pos_iff.mpr (sub_ne_zero.mpr hA)
  have hdist_A : ∀ m : ℕ, dist A (P m) = √(x m ^ 2 + h ^ 2) := by
    intro m
    have hsq : dist A (P m) ^ 2 = x m ^ 2 + h ^ 2 := by
      rw [dist_eq_norm]
      have hsub : A - P m = (A - P₀) - x m • e := by dsimp only [P]; abel
      rw [hsub, norm_sub_sq_real, inner_smul_right, horth, mul_zero, norm_smul, Real.norm_eq_abs,
        he, mul_one, sq_abs]
      ring
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  have hdist_P : ∀ {a b : ℕ}, a < b → dist (P a) (P b) = x b - x a := by
    intro a b hab
    rw [dist_eq_norm]
    have hsub : P a - P b = -(x b - x a) • e := by
      dsimp only [P]
      rw [neg_smul, sub_smul]
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs, he, mul_one, abs_neg,
      abs_of_pos (sub_pos.mpr (hx hab))]
  have htri_eq : ∀ {a b : ℕ}, a < b →
      (h * dist (P a) (P b) / 2) /
        ((dist (P a) (P b) + dist A (P a) + dist A (P b)) / 2) =
        inradiusBase h (x a) (x b) := by
    intro a b hab
    rw [hdist_P hab, hdist_A a, hdist_A b, inradiusBase,
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have heq' : ∀ j < n, inradiusBase h (x j) (x (j + 1)) = r := by
    intro j hj
    rw [← htri_eq (Nat.lt_succ_self j)]
    exact heq j hj
  rw [htri_eq (by omega : i₁ < i₁ + k), htri_eq (by omega : i₂ < i₂ + k)]
  exact equal_incircles hh hx heq' hk h1 h2

/-- **Trigonometric form of the Sangaku identity**:
for base angles `α, β ∈ (0, π)` with `α + β < π`, the inradius `r` and altitude `h > 0`
satisfying `h / r = 1 + (cos(α/2)/sin(α/2) + cos(β/2)/sin(β/2)) ...` obey
`1 - 2 * r / h = Real.tan (α / 2) * Real.tan (β / 2)` when `x = -h / tan α`, `y = h / tan β`. -/
theorem one_sub_two_mul_inradius_div_height_tan {h α β : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hαπ : α < Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hsum : α + β < Real.pi) :
    1 - 2 * inradiusBase h (-h * Real.cos α / Real.sin α) (h * Real.cos β / Real.sin β) / h =
      Real.tan (α / 2) * Real.tan (β / 2) := by
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
  have hxy : -h * Real.cos α / Real.sin α < h * Real.cos β / Real.sin β := by
    rw [div_lt_div_iff₀ hsinα hsinβ]
    have hsin_add : 0 < Real.sin (α + β) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) hsum
    rw [Real.sin_add] at hsin_add
    nlinarith
  rw [one_sub_two_mul_inradius_div_height hh hxy]
  have hsqrtα : √((-h * Real.cos α / Real.sin α) ^ 2 + h ^ 2) = h / Real.sin α := by
    have hsq : (-h * Real.cos α / Real.sin α) ^ 2 + h ^ 2 = (h / Real.sin α) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq α
      field_simp [hsinα.ne']
      nlinarith
    rw [hsq, Real.sqrt_sq (div_pos hh hsinα).le]
  have hsqrtβ : √((h * Real.cos β / Real.sin β) ^ 2 + h ^ 2) = h / Real.sin β := by
    have hsq : (h * Real.cos β / Real.sin β) ^ 2 + h ^ 2 = (h / Real.sin β) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq β
      field_simp [hsinβ.ne']
      nlinarith
    rw [hsq, Real.sqrt_sq (div_pos hh hsinβ).le]
  rw [hsqrtα, hsqrtβ]
  have hhalf_α : (1 - Real.cos α) / Real.sin α = Real.tan (α / 2) := by
    have h1 : α = 2 * (α / 2) := by ring
    have hcos_pos : Real.cos (α / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    have hsin_pos : Real.sin (α / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    conv_lhs => rw [h1, Real.cos_two_mul', Real.sin_two_mul]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_pos, hsin_pos]
    nlinarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hhalf_β : (1 + Real.cos β) / Real.sin β = (Real.tan (β / 2))⁻¹ := by
    have h1 : β = 2 * (β / 2) := by ring
    have hcos_pos : Real.cos (β / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    have hsin_pos : Real.sin (β / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    conv_lhs => rw [h1, Real.cos_two_mul, Real.sin_two_mul]
    rw [Real.tan_eq_sin_div_cos, inv_div]
    field_simp [hcos_pos, hsin_pos]
    ring
  have hlhs : ((h / Real.sin α + -h * Real.cos α / Real.sin α) / h) /
      ((h / Real.sin β + h * Real.cos β / Real.sin β) / h) =
      ((1 - Real.cos α) / Real.sin α) / ((1 + Real.cos β) / Real.sin β) := by
    field_simp [hh.ne', hsinα.ne', hsinβ.ne']
    ring
  rw [hlhs, hhalf_α, hhalf_β, div_inv_eq_mul]

end EqualIncircles

end
