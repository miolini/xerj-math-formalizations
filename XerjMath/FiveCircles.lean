/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Algebra.BigOperators.Fin

/-!
# Five Circles Theorem (Miquel's Five Circles Theorem)

This file formalizes **Miquel's five circles theorem** (Xerj Math `Q5456213`, MSC 51M04):
given a circle `C` and five circles `C₀, C₁, C₂, C₃, C₄` (indexed by `Fin 5`) centered at
points `O i ∈ C` such that each `C i` and `C (i + 1)` intersect at a point `A i ∈ C`
(satisfying the cyclic orientation condition `∏ i, (O i - c₀) = - ∏ i, (A i - c₀)`),
let `B i` be the second intersection of `C i` and `C (i + 1)`. Then the five lines
`B i B (i + 1)` form a pentagram whose five vertices `P i = B i B (i + 1) ∩ B (i + 2) B (i + 3)`
lie on the respective circles `C (i + 2)`.

## Main results

- `FiveCircles.OnCircle`: predicate `dist z O = r` for a point `z : ℂ` on the circle `(O, r)`.
- `FiveCircles.OnLine`: predicate `∃ t : ℝ, z = p + t • (q - p)` for a point `z : ℂ` on the line `p q`.
- `FiveCircles.secondIntersection`: the second intersection `O₁ + O₂ - (O₁ - c₀) * (O₂ - c₀) / (A - c₀)`
  (shifted by `c₀`).
- `FiveCircles.five_circles_param`: the theorem in the symmetric unit-circle parameterization
  `A i = u i ^ 2`, `O i = -(u (i - 1) * u i)`.
- `FiveCircles.five_circles_unit`: Miquel's five circles theorem on the unit circle.
- `FiveCircles.five_circles`: Miquel's five circles theorem on an arbitrary circle `(c₀, R)` in `ℂ`.
-/

open Complex

namespace FiveCircles

/-! ### Auxiliary lemmas -/

private lemma conj_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    starRingEnd ℂ z = z⁻¹ := by
  have hmul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

private lemma norm_sq_sub_eq_of_unit {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ((a - b) * starRingEnd ℂ (a - b)) = 2 - a * b⁻¹ - b * a⁻¹ := by
  rw [map_sub, conj_eq_inv_of_norm_eq_one ha, conj_eq_inv_of_norm_eq_one hb]
  have ha0 : a ≠ 0 := fun h => by subst h; simp at ha
  have hb0 : b ≠ 0 := fun h => by subst h; simp at hb
  field_simp
  ring

private lemma sq_eq_mul_of_dist_eq_on_unit {a b o : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ‖o‖ = 1)
    (hab : a ≠ b) (hdist : dist a o = dist b o) :
    o ^ 2 = a * b := by
  have ha0 : a ≠ 0 := fun h => by subst h; simp at ha
  have hb0 : b ≠ 0 := fun h => by subst h; simp at hb
  have ho0 : o ≠ 0 := fun h => by subst h; simp at ho
  have hsq : ((a - o) * starRingEnd ℂ (a - o)) = ((b - o) * starRingEnd ℂ (b - o)) := by
    have h1 : (a - o) * starRingEnd ℂ (a - o) = ((dist a o : ℝ) ^ 2 : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, dist_eq_norm]
      norm_cast
    have h2 : (b - o) * starRingEnd ℂ (b - o) = ((dist b o : ℝ) ^ 2 : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, dist_eq_norm]
      norm_cast
    rw [h1, h2, hdist]
  rw [norm_sq_sub_eq_of_unit ha ho, norm_sq_sub_eq_of_unit hb ho] at hsq
  have hprod : (o ^ 2 - a * b) * (b - a) = 0 := by
    have hmul : (2 - a * o⁻¹ - o * a⁻¹) * (o * a * b) =
        (2 - b * o⁻¹ - o * b⁻¹) * (o * a * b) := by rw [hsq]
    field_simp at hmul
    linear_combination -hmul
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · exact absurd (sub_eq_zero.mp h).symm hab

private lemma exists_sq_unit {a : ℂ} (ha : ‖a‖ = 1) : ∃ u : ℂ, u ^ 2 = a ∧ ‖u‖ = 1 := by
  have ha0 : a ≠ 0 := fun h => by subst h; simp at ha
  refine ⟨Complex.exp (Complex.log a / 2), ?_, ?_⟩
  · rw [← Complex.exp_natCast_mul]
    have h2 : ((2 : ℕ) : ℂ) * (Complex.log a / 2) = Complex.log a := by norm_num; ring
    rw [h2, Complex.exp_log ha0]
  · have hu2 : ‖Complex.exp (Complex.log a / 2)‖ ^ 2 = 1 := by
      rw [← norm_pow, ← Complex.exp_natCast_mul]
      have h2 : ((2 : ℕ) : ℂ) * (Complex.log a / 2) = Complex.log a := by norm_num; ring
      rw [h2, Complex.exp_log ha0, ha]
    nlinarith [norm_nonneg (Complex.exp (Complex.log a / 2))]

private lemma exists_unit_param {A O : Fin 5 → ℂ}
    (hA : ∀ i, ‖A i‖ = 1) (hO : ∀ i, ‖O i‖ = 1)
    (hsq : ∀ i, O i ^ 2 = A (i - 1) * A i)
    (hprod : ∏ i, O i = -∏ i, A i) :
    ∃ u : Fin 5 → ℂ, (∀ i, ‖u i‖ = 1) ∧ (∀ i, A i = u i ^ 2) ∧
      (∀ i, O i = -(u (i - 1) * u i)) := by
  obtain ⟨u₀, hu₀_sq, hu₀_norm⟩ := exists_sq_unit (hA 0)
  have hO0 : ∀ i, O i ≠ 0 := fun i h => by have := hO i; rw [h, norm_zero] at this; norm_num at this
  have hu₀0 : u₀ ≠ 0 := fun h => by rw [h, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  obtain ⟨u₁, hu₁_def⟩ : ∃ x : ℂ, x = -(O 1 / u₀) := ⟨_, rfl⟩
  have hu₁0 : u₁ ≠ 0 := by rw [hu₁_def]; exact neg_ne_zero.mpr (div_ne_zero (hO0 1) hu₀0)
  obtain ⟨u₂, hu₂_def⟩ : ∃ x : ℂ, x = -(O 2 / u₁) := ⟨_, rfl⟩
  have hu₂0 : u₂ ≠ 0 := by rw [hu₂_def]; exact neg_ne_zero.mpr (div_ne_zero (hO0 2) hu₁0)
  obtain ⟨u₃, hu₃_def⟩ : ∃ x : ℂ, x = -(O 3 / u₂) := ⟨_, rfl⟩
  have hu₃0 : u₃ ≠ 0 := by rw [hu₃_def]; exact neg_ne_zero.mpr (div_ne_zero (hO0 3) hu₂0)
  obtain ⟨u₄, hu₄_def⟩ : ∃ x : ℂ, x = -(O 4 / u₃) := ⟨_, rfl⟩
  have hu₄0 : u₄ ≠ 0 := by rw [hu₄_def]; exact neg_ne_zero.mpr (div_ne_zero (hO0 4) hu₃0)
  let u : Fin 5 → ℂ := ![u₀, u₁, u₂, u₃, u₄]
  have hu_sq : ∀ i : Fin 5, A i = u i ^ 2 := by
    intro i
    fin_cases i
    · exact hu₀_sq.symm
    · change A 1 = u₁ ^ 2
      rw [hu₁_def, neg_sq, div_pow, hu₀_sq, hsq 1]
      have hA0 : A 0 ≠ 0 := fun h => by have := hA 0; rw [h, norm_zero] at this; norm_num at this
      have h10 : (1 : Fin 5) - 1 = 0 := by decide
      rw [h10, mul_div_cancel_left₀ _ hA0]
    · change A 2 = u₂ ^ 2
      have hu₁_sq : u₁ ^ 2 = A 1 := by
        rw [hu₁_def, neg_sq, div_pow, hu₀_sq, hsq 1]
        have hA0 : A 0 ≠ 0 := fun h => by have := hA 0; rw [h, norm_zero] at this; norm_num at this
        have h10 : (1 : Fin 5) - 1 = 0 := by decide
        rw [h10, mul_div_cancel_left₀ _ hA0]
      rw [hu₂_def, neg_sq, div_pow, hu₁_sq, hsq 2]
      have hA1 : A 1 ≠ 0 := fun h => by have := hA 1; rw [h, norm_zero] at this; norm_num at this
      have h21 : (2 : Fin 5) - 1 = 1 := by decide
      rw [h21, mul_div_cancel_left₀ _ hA1]
    · change A 3 = u₃ ^ 2
      have hu₁_sq : u₁ ^ 2 = A 1 := by
        rw [hu₁_def, neg_sq, div_pow, hu₀_sq, hsq 1]
        have hA0 : A 0 ≠ 0 := fun h => by have := hA 0; rw [h, norm_zero] at this; norm_num at this
        have h10 : (1 : Fin 5) - 1 = 0 := by decide
        rw [h10, mul_div_cancel_left₀ _ hA0]
      have hu₂_sq : u₂ ^ 2 = A 2 := by
        rw [hu₂_def, neg_sq, div_pow, hu₁_sq, hsq 2]
        have hA1 : A 1 ≠ 0 := fun h => by have := hA 1; rw [h, norm_zero] at this; norm_num at this
        have h21 : (2 : Fin 5) - 1 = 1 := by decide
        rw [h21, mul_div_cancel_left₀ _ hA1]
      rw [hu₃_def, neg_sq, div_pow, hu₂_sq, hsq 3]
      have hA2 : A 2 ≠ 0 := fun h => by have := hA 2; rw [h, norm_zero] at this; norm_num at this
      have h32 : (3 : Fin 5) - 1 = 2 := by decide
      rw [h32, mul_div_cancel_left₀ _ hA2]
    · change A 4 = u₄ ^ 2
      have hu₁_sq : u₁ ^ 2 = A 1 := by
        rw [hu₁_def, neg_sq, div_pow, hu₀_sq, hsq 1]
        have hA0 : A 0 ≠ 0 := fun h => by have := hA 0; rw [h, norm_zero] at this; norm_num at this
        have h10 : (1 : Fin 5) - 1 = 0 := by decide
        rw [h10, mul_div_cancel_left₀ _ hA0]
      have hu₂_sq : u₂ ^ 2 = A 2 := by
        rw [hu₂_def, neg_sq, div_pow, hu₁_sq, hsq 2]
        have hA1 : A 1 ≠ 0 := fun h => by have := hA 1; rw [h, norm_zero] at this; norm_num at this
        have h21 : (2 : Fin 5) - 1 = 1 := by decide
        rw [h21, mul_div_cancel_left₀ _ hA1]
      have hu₃_sq : u₃ ^ 2 = A 3 := by
        rw [hu₃_def, neg_sq, div_pow, hu₂_sq, hsq 3]
        have hA2 : A 2 ≠ 0 := fun h => by have := hA 2; rw [h, norm_zero] at this; norm_num at this
        have h32 : (3 : Fin 5) - 1 = 2 := by decide
        rw [h32, mul_div_cancel_left₀ _ hA2]
      rw [hu₄_def, neg_sq, div_pow, hu₃_sq, hsq 4]
      have hA3 : A 3 ≠ 0 := fun h => by have := hA 3; rw [h, norm_zero] at this; norm_num at this
      have h43 : (4 : Fin 5) - 1 = 3 := by decide
      rw [h43, mul_div_cancel_left₀ _ hA3]
  have hu_norm : ∀ i : Fin 5, ‖u i‖ = 1 := by
    intro i
    have h1 : ‖u i‖ ^ 2 = 1 := by
      rw [← norm_pow, ← hu_sq i, hA i]
    nlinarith [norm_nonneg (u i)]
  have hO_eq : ∀ i : Fin 5, O i = -(u (i - 1) * u i) := by
    intro i
    fin_cases i
    · change O 0 = -(u 4 * u 0)
      dsimp [u]
      have hprod' : O 0 * O 1 * O 2 * O 3 * O 4 = -(u₀ ^ 2 * u₁ ^ 2 * u₂ ^ 2 * u₃ ^ 2 * u₄ ^ 2) := by
        have h5 : ∏ j : Fin 5, O j = O 0 * O 1 * O 2 * O 3 * O 4 := by
          simp [Fin.prod_univ_five, mul_assoc]
        have h6 : ∏ j : Fin 5, A j = u₀ ^ 2 * u₁ ^ 2 * u₂ ^ 2 * u₃ ^ 2 * u₄ ^ 2 := by
          simp only [Fin.prod_univ_five, hu_sq]
          dsimp [u]
        rw [← h5, ← h6, hprod]
      have h1 : O 1 = -(u₀ * u₁) := by rw [hu₁_def]; field_simp
      have h2 : O 2 = -(u₁ * u₂) := by rw [hu₂_def]; field_simp
      have h3 : O 3 = -(u₂ * u₃) := by rw [hu₃_def]; field_simp
      have h4 : O 4 = -(u₃ * u₄) := by rw [hu₄_def]; field_simp
      rw [h1, h2, h3, h4] at hprod'
      have hne : u₀ * u₁ ^ 2 * u₂ ^ 2 * u₃ ^ 2 * u₄ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu₀0 (pow_ne_zero 2 hu₁0))
          (pow_ne_zero 2 hu₂0)) (pow_ne_zero 2 hu₃0)) hu₄0
      have hdiff : (O 0 + u₄ * u₀) * (u₀ * u₁ ^ 2 * u₂ ^ 2 * u₃ ^ 2 * u₄) = 0 := by
        linear_combination hprod'
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hdiff).resolve_right hne)
    · change O 1 = -(u 0 * u 1); dsimp [u]; rw [hu₁_def]; field_simp
    · change O 2 = -(u 1 * u 2); dsimp [u]; rw [hu₂_def]; field_simp
    · change O 3 = -(u 2 * u 3); dsimp [u]; rw [hu₃_def]; field_simp
    · change O 4 = -(u 3 * u 4); dsimp [u]; rw [hu₄_def]; field_simp
  exact ⟨u, hu_norm, hu_sq, hO_eq⟩

private lemma real_of_conj_eq {z : ℂ} (hz : starRingEnd ℂ z = z) :
    ∃ r : ℝ, z = (r : ℂ) := by
  refine ⟨z.re, ?_⟩
  have him : z.im = 0 := by
    have := congrArg Complex.im hz
    simp only [Complex.conj_im] at this
    linarith
  exact Complex.ext rfl (by simp [him])

private lemma unit_ratio_isReal {a b c d : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hden : (c + a) * (b - d) ≠ 0) :
    ∃ r : ℝ, ((a + b) * (c - d)) / ((c + a) * (b - d)) = (r : ℂ) := by
  apply real_of_conj_eq
  rw [map_div₀, map_mul, map_mul, map_add, map_sub, map_add, map_sub]
  rw [conj_eq_inv_of_norm_eq_one ha, conj_eq_inv_of_norm_eq_one hb,
    conj_eq_inv_of_norm_eq_one hc, conj_eq_inv_of_norm_eq_one hd]
  have ha0 : a ≠ 0 := fun h => by subst h; simp at ha
  have hb0 : b ≠ 0 := fun h => by subst h; simp at hb
  have hc0 : c ≠ 0 := fun h => by subst h; simp at hc
  have hd0 : d ≠ 0 := fun h => by subst h; simp at hd
  have hc_a : c + a ≠ 0 := left_ne_zero_of_mul hden
  have hb_d : b - d ≠ 0 := right_ne_zero_of_mul hden
  have hc_a' : c⁻¹ + a⁻¹ ≠ 0 := by
    intro h
    have h1 : (c⁻¹ + a⁻¹) * (c * a) = 0 := by rw [h, zero_mul]
    have h2 : a + c = 0 := by
      calc a + c = (c⁻¹ + a⁻¹) * (c * a) := by field_simp
        _ = 0 := h1
    exact hc_a (by linear_combination h2)
  have hb_d' : b⁻¹ - d⁻¹ ≠ 0 := by
    intro h
    have h1 : (b⁻¹ - d⁻¹) * (b * d) = 0 := by rw [h, zero_mul]
    have h2 : d - b = 0 := by
      calc d - b = (b⁻¹ - d⁻¹) * (b * d) := by field_simp
        _ = 0 := h1
    exact hb_d (by linear_combination -h2)
  rw [div_eq_div_iff (mul_ne_zero hc_a' hb_d') hden]
  field_simp
  ring

/-! ### Public definitions and main theorems -/

public section

/-- Predicate stating that `z : ℂ` lies on the circle with center `O` and radius `r`. -/
def OnCircle (O : ℂ) (r : ℝ) (z : ℂ) : Prop :=
  dist z O = r

/-- Predicate stating that `z : ℂ` lies on the real affine line through `p` and `q`. -/
def OnLine (p q z : ℂ) : Prop :=
  ∃ t : ℝ, z = p + t • (q - p)

/-- Two lines `p₁ q₁` and `p₂ q₂` in `ℂ` are non-parallel if `(q₁ - p₁) / (q₂ - p₂)`
has non-zero imaginary part. -/
def NonParallel (p₁ q₁ p₂ q₂ : ℂ) : Prop :=
  ((q₁ - p₁) / (q₂ - p₂)).im ≠ 0

/-- If two lines `p₁ q₁` and `p₂ q₂` are non-parallel, they have at most one common point. -/
theorem unique_inter_of_nonParallel {p₁ q₁ p₂ q₂ z₁ z₂ : ℂ}
    (hnp : NonParallel p₁ q₁ p₂ q₂)
    (hz₁₁ : OnLine p₁ q₁ z₁) (hz₁₂ : OnLine p₂ q₂ z₁)
    (hz₂₁ : OnLine p₁ q₁ z₂) (hz₂₂ : OnLine p₂ q₂ z₂) :
    z₁ = z₂ := by
  rcases hz₁₁ with ⟨t₁, rfl⟩
  rcases hz₁₂ with ⟨s₁, hs₁⟩
  rcases hz₂₁ with ⟨t₂, rfl⟩
  rcases hz₂₂ with ⟨s₂, hs₂⟩
  have h1 : (t₁ - t₂ : ℂ) * (q₁ - p₁) = (s₁ - s₂ : ℂ) * (q₂ - p₂) := by
    have hsub : (p₁ + (t₁ : ℝ) • (q₁ - p₁)) - (p₁ + (t₂ : ℝ) • (q₁ - p₁)) =
        (p₂ + (s₁ : ℝ) • (q₂ - p₂)) - (p₂ + (s₂ : ℝ) • (q₂ - p₂)) := by
      rw [← hs₁, ← hs₂]
    simp only [Complex.real_smul] at hsub
    linear_combination hsub
  have hq₂p₂ : q₂ - p₂ ≠ 0 := by
    intro h0
    apply hnp
    rw [h0, div_zero, Complex.zero_im]
  have hdiv : ((t₁ - t₂ : ℝ) : ℂ) * ((q₁ - p₁) / (q₂ - p₂)) = ((s₁ - s₂ : ℝ) : ℂ) := by
    have := congrArg (· / (q₂ - p₂)) h1
    rw [mul_div_assoc, mul_div_assoc, div_self hq₂p₂, mul_one] at this
    push_cast
    exact this
  have him := congrArg Complex.im hdiv
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
  have ht : t₁ = t₂ := by
    rcases mul_eq_zero.mp him with h | h
    · linarith
    · exact absurd h hnp
  subst ht
  rfl

/-- **Miquel's five circles theorem** in the symmetric unit-circle parameterization
`A i = u i ^ 2`, `O i = -(u (i - 1) * u i)` with `‖u i‖ = 1`:
the second intersection of `C i` and `C (i + 1)` is
`B i = -(u (i - 1) * u i + u i * u (i + 1) + u (i - 1) * u (i + 1))`,
and for each `i : Fin 5`, the pentagram vertex
`P i = -(u (i + 1) * u (i + 2) + u (i + 4) * u (i + 1) + u (i + 4) * u (i + 2))`
lies on the line `B i B (i + 1)`, on the line `B (i + 2) B (i + 3)`, and on circle `C (i + 2)`. -/
theorem five_circles_param (u : Fin 5 → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    let A : Fin 5 → ℂ := fun i => u i ^ 2
    let O : Fin 5 → ℂ := fun i => -(u (i - 1) * u i)
    let B : Fin 5 → ℂ := fun i => -(u (i - 1) * u i + u i * u (i + 1) + u (i - 1) * u (i + 1))
    let P : Fin 5 → ℂ := fun i =>
      -(u (i + 1) * u (i + 2) + u (i + 4) * u (i + 1) + u (i + 4) * u (i + 2))
    (∀ i, OnCircle (O i) (dist (A i) (O i)) (A (i - 1))) ∧
    (∀ i, OnCircle (O i) (dist (A i) (O i)) (B i)) ∧
    (∀ i, OnCircle (O (i + 1)) (dist (A (i + 1)) (O (i + 1))) (B i)) ∧
    (∀ i, B i ≠ B (i + 1) → OnLine (B i) (B (i + 1)) (P i)) ∧
    (∀ i, B (i + 2) ≠ B (i + 3) → OnLine (B (i + 2)) (B (i + 3)) (P i)) ∧
    (∀ i, OnCircle (O (i + 2)) (dist (A (i + 2)) (O (i + 2))) (P i)) := by
  intro A O B P
  have hB_eq : ∀ i, B i = O i + O (i + 1) - O i * O (i + 1) / A i := by
    intro i
    have hu_ne : u i ≠ 0 := fun h => by have := hu i; rw [h, norm_zero] at this; norm_num at this
    dsimp [A, O, B]
    have hi1 : (i + 1) - 1 = i := add_sub_cancel_right i 1
    rw [hi1]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- A (i - 1) lies on C i
    intro i
    dsimp [OnCircle, A, O]
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : u (i - 1) ^ 2 - -(u (i - 1) * u i) = u (i - 1) * (u (i - 1) + u i) := by ring
    have h2 : u i ^ 2 - -(u (i - 1) * u i) = u i * (u (i - 1) + u i) := by ring
    rw [h1, h2, norm_mul, norm_mul, hu (i - 1), hu i]
  · -- B i lies on C i
    intro i
    dsimp [OnCircle, A, O, B]
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : -(u (i - 1) * u i + u i * u (i + 1) + u (i - 1) * u (i + 1)) - -(u (i - 1) * u i) =
        -u (i + 1) * (u (i - 1) + u i) := by ring
    have h2 : u i ^ 2 - -(u (i - 1) * u i) = u i * (u (i - 1) + u i) := by ring
    rw [h1, h2, norm_mul, norm_mul, norm_neg, hu (i + 1), hu i]
  · -- B i lies on C (i + 1)
    intro i
    dsimp [OnCircle, A, O, B]
    rw [dist_eq_norm, dist_eq_norm]
    have hi1 : (i + 1) - 1 = i := add_sub_cancel_right i 1
    rw [hi1]
    have h1 : -(u (i - 1) * u i + u i * u (i + 1) + u (i - 1) * u (i + 1)) - -(u i * u (i + 1)) =
        -u (i - 1) * (u i + u (i + 1)) := by ring
    have h2 : u (i + 1) ^ 2 - -(u i * u (i + 1)) = u (i + 1) * (u i + u (i + 1)) := by ring
    rw [h1, h2, norm_mul, norm_mul, norm_neg, hu (i - 1), hu (i + 1)]
  · -- P i lies on line B i B (i + 1)
    intro i hne
    have hBdiff : B (i + 1) - B i = (u i + u (i + 1)) * (u (i + 4) - u (i + 2)) := by
      dsimp [B]
      have hi1 : (i + 1) - 1 = i := by fin_cases i <;> decide
      have hi2 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
      have hi3 : i - 1 = i + 4 := by fin_cases i <;> decide
      rw [hi1, hi2, hi3]
      ring
    have hden : (u i + u (i + 1)) * (u (i + 2) - u (i + 4)) ≠ 0 := by
      intro h0
      apply hne.symm
      rw [← sub_eq_zero, hBdiff]
      linear_combination -h0
    obtain ⟨r, hr⟩ := unit_ratio_isReal (hu (i + 1)) (hu (i + 2)) (hu i) (hu (i + 4)) hden
    refine ⟨1 - r, ?_⟩
    have hPdiff : P i - B (i + 1) = (u (i + 1) + u (i + 2)) * (u i - u (i + 4)) := by
      dsimp [P, B]
      have hi1 : (i + 1) - 1 = i := by fin_cases i <;> decide
      have hi2 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
      rw [hi1, hi2]
      ring
    have hmul : P i - B (i + 1) =
        ((r : ℂ) * ((u i + u (i + 1)) * (u (i + 2) - u (i + 4)))) := by
      rw [← hr, div_mul_cancel₀ _ hden, hPdiff]
    have hsub : P i - B i = ((1 - r : ℝ) : ℂ) * (B (i + 1) - B i) := by
      calc P i - B i = (P i - B (i + 1)) + (B (i + 1) - B i) := by ring
        _ = (r : ℂ) * ((u i + u (i + 1)) * (u (i + 2) - u (i + 4))) +
              (u i + u (i + 1)) * (u (i + 4) - u (i + 2)) := by rw [hmul, hBdiff]
        _ = (1 - (r : ℂ)) * ((u i + u (i + 1)) * (u (i + 4) - u (i + 2))) := by ring
        _ = ((1 - r : ℝ) : ℂ) * (B (i + 1) - B i) := by rw [hBdiff]; push_cast; ring
    rw [Complex.real_smul]
    linear_combination hsub
  · -- P i lies on line B (i + 2) B (i + 3)
    intro i hne
    have hBdiff : B (i + 3) - B (i + 2) = (u (i + 2) + u (i + 3)) * (u (i + 1) - u (i + 4)) := by
      dsimp [B]
      have hi1 : (i + 3) - 1 = i + 2 := by fin_cases i <;> decide
      have hi2 : (i + 3) + 1 = i + 4 := by fin_cases i <;> decide
      have hi3 : (i + 2) - 1 = i + 1 := by fin_cases i <;> decide
      have hi4 : (i + 2) + 1 = i + 3 := by fin_cases i <;> decide
      rw [hi1, hi2, hi3, hi4]
      ring
    have hden : (u (i + 3) + u (i + 2)) * (u (i + 1) - u (i + 4)) ≠ 0 := by
      intro h0
      apply hne.symm
      rw [← sub_eq_zero, hBdiff]
      linear_combination h0
    obtain ⟨r, hr⟩ := unit_ratio_isReal (hu (i + 2)) (hu (i + 1)) (hu (i + 3)) (hu (i + 4)) hden
    refine ⟨r, ?_⟩
    have hPdiff : P i - B (i + 2) = (u (i + 2) + u (i + 1)) * (u (i + 3) - u (i + 4)) := by
      dsimp [P, B]
      have hi1 : (i + 2) - 1 = i + 1 := by fin_cases i <;> decide
      have hi2 : (i + 2) + 1 = i + 3 := by fin_cases i <;> decide
      rw [hi1, hi2]
      ring
    have hmul : P i - B (i + 2) =
        ((r : ℂ) * ((u (i + 3) + u (i + 2)) * (u (i + 1) - u (i + 4)))) := by
      rw [← hr, div_mul_cancel₀ _ hden, hPdiff]
    rw [Complex.real_smul, hBdiff]
    have hmul' : P i - B (i + 2) = (r : ℂ) * ((u (i + 2) + u (i + 3)) * (u (i + 1) - u (i + 4))) := by
      rw [hmul]; ring
    linear_combination hmul'
  · -- P i lies on C (i + 2)
    intro i
    dsimp [OnCircle, A, O, P]
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : (i + 2) - 1 = i + 1 := by fin_cases i <;> decide
    rw [h1]
    have h2 : -(u (i + 1) * u (i + 2) + u (i + 4) * u (i + 1) + u (i + 4) * u (i + 2)) -
        -(u (i + 1) * u (i + 2)) = -u (i + 4) * (u (i + 1) + u (i + 2)) := by ring
    have h3 : u (i + 2) ^ 2 - -(u (i + 1) * u (i + 2)) =
        u (i + 2) * (u (i + 1) + u (i + 2)) := by ring
    rw [h2, h3, norm_mul, norm_mul, norm_neg, hu (i + 4), hu (i + 2)]

/-- **Miquel's five circles theorem (unit circle)**:
Let `A, O : Fin 5 → ℂ` lie on the unit circle (`‖A i‖ = 1`, `‖O i‖ = 1`) with `A (i - 1) ≠ A i`,
such that each circle `C i` (centered at `O i`) passes through `A (i - 1)` and `A i`,
and `∏ i, O i = -∏ i, A i`. Let `B i = O i + O (i + 1) - O i * O (i + 1) / A i` be the
second intersection of `C i` and `C (i + 1)`. Then for each `i : Fin 5` with `B i ≠ B (i + 1)`
and `B (i + 2) ≠ B (i + 3)`, there exists a point `P : ℂ` lying on the line `B i B (i + 1)`,
the line `B (i + 2) B (i + 3)`, and the circle `C (i + 2)`. -/
theorem five_circles_unit (A O : Fin 5 → ℂ)
    (hA : ∀ i, ‖A i‖ = 1) (hO : ∀ i, ‖O i‖ = 1)
    (hAne : ∀ i, A (i - 1) ≠ A i)
    (hcirc : ∀ i, dist (A (i - 1)) (O i) = dist (A i) (O i))
    (hprod : ∏ i, O i = -∏ i, A i) :
    let B : Fin 5 → ℂ := fun i => O i + O (i + 1) - O i * O (i + 1) / A i
    (∀ i, OnCircle (O i) (dist (A i) (O i)) (B i)) ∧
    (∀ i, OnCircle (O (i + 1)) (dist (A (i + 1)) (O (i + 1))) (B i)) ∧
    (∀ i, B i ≠ B (i + 1) → B (i + 2) ≠ B (i + 3) →
      ∃ P : ℂ, OnLine (B i) (B (i + 1)) P ∧
        OnLine (B (i + 2)) (B (i + 3)) P ∧
        OnCircle (O (i + 2)) (dist (A (i + 2)) (O (i + 2))) P) := by
  have hsq : ∀ i, O i ^ 2 = A (i - 1) * A i := fun i =>
    sq_eq_mul_of_dist_eq_on_unit (hA (i - 1)) (hA i) (hO i) (hAne i) (hcirc i)
  obtain ⟨u, hu, huA, huO⟩ := exists_unit_param hA hO hsq hprod
  have hparam := five_circles_param u hu
  have hA_eq : A = fun i => u i ^ 2 := funext huA
  have hO_eq : O = fun i => -(u (i - 1) * u i) := funext huO
  have hB_eq : (fun i => O i + O (i + 1) - O i * O (i + 1) / A i) =
      fun i => -(u (i - 1) * u i + u i * u (i + 1) + u (i - 1) * u (i + 1)) := by
    ext i
    have hu_ne : u i ≠ 0 := fun h => by have := hu i; rw [h, norm_zero] at this; norm_num at this
    rw [hA_eq, hO_eq]
    dsimp
    have hi1 : (i + 1) - 1 = i := add_sub_cancel_right i 1
    rw [hi1]
    field_simp
    ring
  rw [hB_eq, hA_eq, hO_eq]
  refine ⟨hparam.2.1, hparam.2.2.1, fun i h1 h2 => ?_⟩
  exact ⟨_, hparam.2.2.2.1 i h1, hparam.2.2.2.2.1 i h2, hparam.2.2.2.2.2 i⟩

/-- **Miquel's five circles theorem** on an arbitrary circle `C` in `ℂ` with center `c₀`
and radius `R > 0`:
if `A i, O i ∈ C`, `A (i - 1) ≠ A i`, each circle `C i` centered at `O i` passes through
`A (i - 1)` and `A i`, and `∏ i, (O i - c₀) = -∏ i, (A i - c₀)`, then for the second
intersections `B i = O i + O (i + 1) - c₀ - (O i - c₀) * (O (i + 1) - c₀) / (A i - c₀)`
of `C i` and `C (i + 1)`, every pentagram vertex `B i B (i + 1) ∩ B (i + 2) B (i + 3)`
lies on the circle `C (i + 2)`. -/
theorem five_circles (c₀ : ℂ) {R : ℝ} (hR : 0 < R) (A O : Fin 5 → ℂ)
    (hA : ∀ i, OnCircle c₀ R (A i)) (hO : ∀ i, OnCircle c₀ R (O i))
    (hAne : ∀ i, A (i - 1) ≠ A i)
    (hcirc : ∀ i, dist (A (i - 1)) (O i) = dist (A i) (O i))
    (hprod : ∏ i, (O i - c₀) = -∏ i, (A i - c₀)) :
    let B : Fin 5 → ℂ := fun i =>
      O i + O (i + 1) - c₀ - (O i - c₀) * (O (i + 1) - c₀) / (A i - c₀)
    (∀ i, OnCircle (O i) (dist (A i) (O i)) (B i)) ∧
    (∀ i, OnCircle (O (i + 1)) (dist (A (i + 1)) (O (i + 1))) (B i)) ∧
    (∀ i, B i ≠ B (i + 1) → B (i + 2) ≠ B (i + 3) →
      ∃ P : ℂ, OnLine (B i) (B (i + 1)) P ∧
        OnLine (B (i + 2)) (B (i + 3)) P ∧
        OnCircle (O (i + 2)) (dist (A (i + 2)) (O (i + 2))) P) := by
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let A' : Fin 5 → ℂ := fun i => (A i - c₀) / (R : ℂ)
  let O' : Fin 5 → ℂ := fun i => (O i - c₀) / (R : ℂ)
  have hA' : ∀ i, ‖A' i‖ = 1 := by
    intro i
    dsimp [A']
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, ← dist_eq_norm, hA i, div_self hR.ne']
  have hO' : ∀ i, ‖O' i‖ = 1 := by
    intro i
    dsimp [O']
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, ← dist_eq_norm, hO i, div_self hR.ne']
  have hAne' : ∀ i, A' (i - 1) ≠ A' i := by
    intro i h
    apply hAne i
    dsimp [A'] at h
    have h1 := congrArg (· * (R : ℂ)) h
    rw [div_mul_cancel₀ _ hR_ne, div_mul_cancel₀ _ hR_ne] at h1
    exact sub_left_inj.mp h1
  have hcirc' : ∀ i, dist (A' (i - 1)) (O' i) = dist (A' i) (O' i) := by
    intro i
    dsimp [A', O']
    have hsub1 : (A (i - 1) - c₀) / (R : ℂ) - (O i - c₀) / (R : ℂ) =
        (A (i - 1) - O i) / (R : ℂ) := by ring
    have hsub2 : (A i - c₀) / (R : ℂ) - (O i - c₀) / (R : ℂ) =
        (A i - O i) / (R : ℂ) := by ring
    rw [dist_eq_norm, dist_eq_norm, hsub1, hsub2, norm_div, norm_div, ← dist_eq_norm,
      ← dist_eq_norm, hcirc i]
  have hprod' : ∏ i, O' i = -∏ i, A' i := by
    dsimp [A', O']
    simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod, neg_div]
  have hunit := five_circles_unit A' O' hA' hO' hAne' hcirc' hprod'
  let B' : Fin 5 → ℂ := fun i => O' i + O' (i + 1) - O' i * O' (i + 1) / A' i
  let B : Fin 5 → ℂ := fun i =>
    O i + O (i + 1) - c₀ - (O i - c₀) * (O (i + 1) - c₀) / (A i - c₀)
  have hB_scale : ∀ i, B i = c₀ + (R : ℂ) * B' i := by
    intro i
    have hAi0 : A i - c₀ ≠ 0 := fun h => by
      have := hA i
      dsimp [OnCircle] at this
      rw [dist_eq_norm, h, norm_zero] at this
      linarith
    dsimp [B, B', A', O']
    field_simp
    ring
  have hdist_scale : ∀ z Oi, dist (c₀ + (R : ℂ) * z) Oi = R * dist z ((Oi - c₀) / (R : ℂ)) := by
    intro z Oi
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : c₀ + (R : ℂ) * z - Oi = (R : ℂ) * (z - (Oi - c₀) / (R : ℂ)) := by
      field_simp
      ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hline_scale : ∀ p q z : ℂ, OnLine p q z →
      OnLine (c₀ + (R : ℂ) * p) (c₀ + (R : ℂ) * q) (c₀ + (R : ℂ) * z) := by
    intro p q z ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [ht]
    simp only [Complex.real_smul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change OnCircle (O i) (dist (A i) (O i)) (B i)
    dsimp [OnCircle]
    rw [hB_scale i, hdist_scale]
    have h1 := hunit.1 i
    dsimp [OnCircle] at h1
    rw [h1]
    have hA_eq : A i = c₀ + (R : ℂ) * A' i := by dsimp [A']; field_simp; ring
    conv_rhs => rw [hA_eq, hdist_scale]
  · intro i
    change OnCircle (O (i + 1)) (dist (A (i + 1)) (O (i + 1))) (B i)
    dsimp [OnCircle]
    rw [hB_scale i, hdist_scale]
    have h1 := hunit.2.1 i
    dsimp [OnCircle] at h1
    rw [h1]
    have hA_eq : A (i + 1) = c₀ + (R : ℂ) * A' (i + 1) := by dsimp [A']; field_simp; ring
    conv_rhs => rw [hA_eq, hdist_scale]
  · intro i h1 h2
    change B i ≠ B (i + 1) at h1
    change B (i + 2) ≠ B (i + 3) at h2
    have h1' : B' i ≠ B' (i + 1) := fun h => h1 (by rw [hB_scale, hB_scale, h])
    have h2' : B' (i + 2) ≠ B' (i + 3) := fun h => h2 (by rw [hB_scale, hB_scale, h])
    obtain ⟨P', hP1, hP2, hP3⟩ := hunit.2.2 i h1' h2'
    refine ⟨c₀ + (R : ℂ) * P', ?_, ?_, ?_⟩
    · change OnLine (B i) (B (i + 1)) (c₀ + (R : ℂ) * P')
      rw [hB_scale, hB_scale]; exact hline_scale _ _ _ hP1
    · change OnLine (B (i + 2)) (B (i + 3)) (c₀ + (R : ℂ) * P')
      rw [hB_scale, hB_scale]; exact hline_scale _ _ _ hP2
    · dsimp [OnCircle] at hP3 ⊢
      rw [hdist_scale, hP3]
      have hA_eq : A (i + 2) = c₀ + (R : ℂ) * A' (i + 2) := by dsimp [A']; field_simp; ring
      conv_rhs => rw [hA_eq, hdist_scale]

end

end FiveCircles
