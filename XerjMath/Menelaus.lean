module

public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Menelaus's theorem

This file proves **Menelaus's theorem** (`Q193882` in the Xerj Math observatory) in an arbitrary
affine space over a field `K`, together with its Euclidean distance corollary over `ℝ`:

* `Menelaus.collinear_lineMap_iff`: for affinely independent points `A, B, C` and scalars
  `t₁, t₂, t₃ : K`, the points `AffineMap.lineMap B C t₁`, `AffineMap.lineMap C A t₂`, and
  `AffineMap.lineMap A B t₃` are collinear if and only if
  `t₁ * t₂ * t₃ + (1 - t₁) * (1 - t₂) * (1 - t₃) = 0`.
* `Menelaus.collinear_iff_mul_eq_neg_one`: in terms of signed division ratios
  `D -ᵥ B = r₁ • (C -ᵥ D)`, `E -ᵥ C = r₂ • (A -ᵥ E)`, `F -ᵥ A = r₃ • (B -ᵥ F)`, the points
  `D, E, F` are collinear if and only if `r₁ * r₂ * r₃ = -1`.
* `Menelaus.dist_mul_eq_of_collinear`: in a normed affine space over `ℝ`, if `D, E, F` are
  collinear, then `dist A F * dist B D * dist C E = dist F B * dist D C * dist E A`.
-/

namespace Menelaus

section Private

private lemma linear_combination_eq_zero_of_affineIndependent
    {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    {A B C : P} (hABC : AffineIndependent K ![A, B, C]) {a b : K}
    (h : a • (B -ᵥ A) + b • (C -ᵥ A) = 0) : a = 0 ∧ b = 0 := by
  have hli := (affineIndependent_iff_linearIndependent_vsub K ![A, B, C] (0 : Fin 3)).mp hABC
  have h0 :
      (a • (B -ᵥ A) + b • (C -ᵥ A) : V) =
        ∑ i : {x : Fin 3 // x ≠ 0},
          (if i.1 = 1 then a else b) • (![A, B, C] i.1 -ᵥ ![A, B, C] (0 : Fin 3)) := by
    have huniv :
        (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨x, hx⟩
      fin_cases x
      · exact absurd rfl hx
      · simp
      · simp
    rw [huniv, Finset.sum_pair (by decide)]
    simp
  rw [h0] at h
  have hcoeff := Fintype.linearIndependent_iff.mp hli (fun i => if i.1 = 1 then a else b) h
  exact ⟨by simpa using hcoeff ⟨1, by decide⟩, by simpa using hcoeff ⟨2, by decide⟩⟩

private lemma collinear_triple_iff_det_eq_zero
    {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    {A B C D E F : P} (hABC : AffineIndependent K ![A, B, C])
    {x₁ y₁ x₂ y₂ : K}
    (hDF : D -ᵥ F = x₁ • (B -ᵥ A) + y₁ • (C -ᵥ A))
    (hEF : E -ᵥ F = x₂ • (B -ᵥ A) + y₂ • (C -ᵥ A)) :
    Collinear K ({D, E, F} : Set P) ↔ x₁ * y₂ - x₂ * y₁ = 0 := by
  have hFmem : F ∈ ({D, E, F} : Set P) := by simp
  rw [collinear_iff_of_mem hFmem]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨c₁, hc₁⟩ := hw D (by simp)
    obtain ⟨c₂, hc₂⟩ := hw E (by simp)
    have hD' : D -ᵥ F = c₁ • w := by rw [hc₁, vadd_vsub]
    have hE' : E -ᵥ F = c₂ • w := by rw [hc₂, vadd_vsub]
    by_cases hc : c₁ = 0
    · rw [hc, zero_smul] at hD'
      rw [hDF] at hD'
      obtain ⟨hx₁, hy₁⟩ := linear_combination_eq_zero_of_affineIndependent hABC hD'
      rw [hx₁, hy₁]; ring
    · have hcomb : (c₂ / c₁) • (D -ᵥ F) - (E -ᵥ F) = 0 := by
        rw [hD', hE', smul_smul, div_mul_cancel₀ _ hc, sub_self]
      rw [hDF, hEF] at hcomb
      have hcomb' :
          ((c₂ / c₁) * x₁ - x₂) • (B -ᵥ A) + ((c₂ / c₁) * y₁ - y₂) • (C -ᵥ A) = 0 := by
        calc
          ((c₂ / c₁) * x₁ - x₂) • (B -ᵥ A) + ((c₂ / c₁) * y₁ - y₂) • (C -ᵥ A)
            = (c₂ / c₁) • (x₁ • (B -ᵥ A) + y₁ • (C -ᵥ A)) -
                (x₂ • (B -ᵥ A) + y₂ • (C -ᵥ A)) := by
              simp only [smul_add, smul_smul, sub_smul]
              abel
          _ = 0 := hcomb
      obtain ⟨hx, hy⟩ := linear_combination_eq_zero_of_affineIndependent hABC hcomb'
      have hx' : x₂ = (c₂ / c₁) * x₁ := by linear_combination -hx
      have hy' : y₂ = (c₂ / c₁) * y₁ := by linear_combination -hy
      rw [hx', hy']; ring
  · intro hdet
    by_cases hx₁ : x₁ ≠ 0
    · refine ⟨D -ᵥ F, ?_⟩
      intro p hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨1, by simp⟩
      · refine ⟨x₂ / x₁, ?_⟩
        rw [eq_vadd_iff_vsub_eq, hEF, hDF, smul_add, smul_smul, smul_smul]
        have h1 : (x₂ / x₁) * x₁ = x₂ := div_mul_cancel₀ x₂ hx₁
        have h2 : (x₂ / x₁) * y₁ = y₂ := by
          field_simp [hx₁]
          linear_combination -hdet
        rw [h1, h2]
      · exact ⟨0, by simp⟩
    · push Not at hx₁
      by_cases hy₁ : y₁ ≠ 0
      · refine ⟨D -ᵥ F, ?_⟩
        intro p hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨1, by simp⟩
        · refine ⟨y₂ / y₁, ?_⟩
          rw [eq_vadd_iff_vsub_eq, hEF, hDF, smul_add, smul_smul, smul_smul]
          have h1 : (y₂ / y₁) * x₁ = x₂ := by
            rw [hx₁, mul_zero]
            have : x₂ * y₁ = 0 := by linear_combination -hdet + y₂ * hx₁
            exact (mul_eq_zero.mp this).resolve_right hy₁ |>.symm
          have h2 : (y₂ / y₁) * y₁ = y₂ := div_mul_cancel₀ y₂ hy₁
          rw [h1, h2]
        · exact ⟨0, by simp⟩
      · push Not at hy₁
        have hDF0 : D = F := by
          rw [← vsub_eq_zero_iff_eq, hDF, hx₁, hy₁, zero_smul, zero_smul, add_zero]
        refine ⟨E -ᵥ F, ?_⟩
        intro p hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp [hDF0]⟩
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩

private lemma one_add_ne_zero_of_vsub_eq_smul
    {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    {X Y Z : P} (hXY : X ≠ Y) {r : K} (hZ : Z -ᵥ X = r • (Y -ᵥ Z)) :
    1 + r ≠ 0 := by
  intro h0
  have hr : r = -1 := by linear_combination h0
  rw [hr, neg_one_smul, neg_vsub_eq_vsub_rev] at hZ
  have hZ' : X -ᵥ Z = Y -ᵥ Z := by
    rw [← neg_vsub_eq_vsub_rev Z X, ← neg_vsub_eq_vsub_rev Z Y, hZ]
  exact hXY (vsub_left_cancel hZ')

private lemma eq_lineMap_of_vsub_eq_smul
    {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    {X Y Z : P} (hXY : X ≠ Y) {r : K} (hZ : Z -ᵥ X = r • (Y -ᵥ Z)) :
    Z = AffineMap.lineMap X Y (r / (1 + r)) := by
  have h1r : 1 + r ≠ 0 := one_add_ne_zero_of_vsub_eq_smul hXY hZ
  rw [AffineMap.lineMap_apply, eq_vadd_iff_vsub_eq]
  have hstep : (1 + r) • (Z -ᵥ X) = r • (Y -ᵥ X) := by
    calc
      (1 + r) • (Z -ᵥ X) = (Z -ᵥ X) + r • (Z -ᵥ X) := by rw [add_smul, one_smul]
      _ = r • (Y -ᵥ Z) + r • (Z -ᵥ X) := by rw [hZ]
      _ = r • ((Y -ᵥ Z) + (Z -ᵥ X)) := by rw [← smul_add]
      _ = r • (Y -ᵥ X) := by rw [vsub_add_vsub_cancel]
  have hinv := congrArg (fun v => (1 + r)⁻¹ • v) hstep
  simp only [smul_smul, inv_mul_cancel₀ h1r, one_smul] at hinv
  rw [hinv, div_eq_inv_mul]

end Private

public section

/-- **Menelaus's theorem** (barycentric / `lineMap` form): given three affinely independent points
`A, B, C` in an affine space over a field `K` and points `D = lineMap B C t₁`,
`E = lineMap C A t₂`, `F = lineMap A B t₃` on the three sidelines, `D, E, F` are collinear if and
only if `t₁ * t₂ * t₃ + (1 - t₁) * (1 - t₂) * (1 - t₃) = 0`. -/
theorem collinear_lineMap_iff
    {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    {A B C : P} (hABC : AffineIndependent K ![A, B, C]) (t₁ t₂ t₃ : K) :
    Collinear K ({AffineMap.lineMap B C t₁, AffineMap.lineMap C A t₂,
        AffineMap.lineMap A B t₃} : Set P) ↔
      t₁ * t₂ * t₃ + (1 - t₁) * (1 - t₂) * (1 - t₃) = 0 := by
  have hDF : AffineMap.lineMap B C t₁ -ᵥ AffineMap.lineMap A B t₃ =
      (1 - t₁ - t₃) • (B -ᵥ A) + t₁ • (C -ᵥ A) := by
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_assoc, vsub_vadd_eq_vsub_sub]
    have hCB : C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) := (vsub_sub_vsub_cancel_right C B A).symm
    rw [hCB, smul_sub]
    simp only [sub_smul, one_smul]
    abel
  have hEF : AffineMap.lineMap C A t₂ -ᵥ AffineMap.lineMap A B t₃ =
      (-t₃) • (B -ᵥ A) + (1 - t₂) • (C -ᵥ A) := by
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_assoc, vsub_vadd_eq_vsub_sub]
    rw [← neg_vsub_eq_vsub_rev C A, smul_neg]
    simp only [sub_smul, one_smul, neg_smul]
    abel
  rw [collinear_triple_iff_det_eq_zero hABC hDF hEF]
  have hid :
      (1 - t₁ - t₃) * (1 - t₂) - (-t₃) * t₁ =
        t₁ * t₂ * t₃ + (1 - t₁) * (1 - t₂) * (1 - t₃) := by ring
  rw [hid]

/-- **Menelaus's theorem** (signed division ratio form): given three affinely independent points
`A, B, C` in an affine space over a field `K` and points `D, E, F` on the sidelines `BC, CA, AB`
satisfying `D -ᵥ B = r₁ • (C -ᵥ D)`, `E -ᵥ C = r₂ • (A -ᵥ E)`, and `F -ᵥ A = r₃ • (B -ᵥ F)`,
the points `D, E, F` are collinear if and only if `r₁ * r₂ * r₃ = -1`. -/
theorem collinear_iff_mul_eq_neg_one
    {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    {A B C D E F : P} (hABC : AffineIndependent K ![A, B, C]) {r₁ r₂ r₃ : K}
    (hD : D -ᵥ B = r₁ • (C -ᵥ D))
    (hE : E -ᵥ C = r₂ • (A -ᵥ E))
    (hF : F -ᵥ A = r₃ • (B -ᵥ F)) :
    Collinear K ({D, E, F} : Set P) ↔ r₁ * r₂ * r₃ = -1 := by
  have hBC : B ≠ C := by
    intro h
    have := hABC.injective (show (![A, B, C] (1 : Fin 3)) = ![A, B, C] (2 : Fin 3) from h)
    exact absurd this (by decide)
  have hCA : C ≠ A := by
    intro h
    have := hABC.injective (show (![A, B, C] (2 : Fin 3)) = ![A, B, C] (0 : Fin 3) from h)
    exact absurd this (by decide)
  have hAB : A ≠ B := by
    intro h
    have := hABC.injective (show (![A, B, C] (0 : Fin 3)) = ![A, B, C] (1 : Fin 3) from h)
    exact absurd this (by decide)
  have h1r₁ : 1 + r₁ ≠ 0 := one_add_ne_zero_of_vsub_eq_smul hBC hD
  have h1r₂ : 1 + r₂ ≠ 0 := one_add_ne_zero_of_vsub_eq_smul hCA hE
  have h1r₃ : 1 + r₃ ≠ 0 := one_add_ne_zero_of_vsub_eq_smul hAB hF
  have hD' := eq_lineMap_of_vsub_eq_smul hBC hD
  have hE' := eq_lineMap_of_vsub_eq_smul hCA hE
  have hF' := eq_lineMap_of_vsub_eq_smul hAB hF
  rw [hD', hE', hF', collinear_lineMap_iff hABC]
  have hdenom : (1 + r₁) * (1 + r₂) * (1 + r₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1r₁ h1r₂) h1r₃
  have hfrac :
      (r₁ / (1 + r₁)) * (r₂ / (1 + r₂)) * (r₃ / (1 + r₃)) +
        (1 - r₁ / (1 + r₁)) * (1 - r₂ / (1 + r₂)) * (1 - r₃ / (1 + r₃)) =
        (r₁ * r₂ * r₃ + 1) / ((1 + r₁) * (1 + r₂) * (1 + r₃)) := by
    field_simp [h1r₁, h1r₂, h1r₃]
    ring
  rw [hfrac, div_eq_zero_iff]
  simp only [hdenom, or_false]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-- **Menelaus's theorem** (unsigned Euclidean distance product corollary): in a normed affine
space over `ℝ`, if `A, B, C` are affinely independent and collinear points `D, E, F` lie on the
sidelines `BC, CA, AB` with `D -ᵥ B = r₁ • (C -ᵥ D)`, `E -ᵥ C = r₂ • (A -ᵥ E)`,
`F -ᵥ A = r₃ • (B -ᵥ F)`, then
`dist A F * dist B D * dist C E = dist F B * dist D C * dist E A`. -/
theorem dist_mul_eq_of_collinear
    {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {A B C D E F : P} (hABC : AffineIndependent ℝ ![A, B, C]) {r₁ r₂ r₃ : ℝ}
    (hD : D -ᵥ B = r₁ • (C -ᵥ D))
    (hE : E -ᵥ C = r₂ • (A -ᵥ E))
    (hF : F -ᵥ A = r₃ • (B -ᵥ F))
    (hcol : Collinear ℝ ({D, E, F} : Set P)) :
    dist A F * dist B D * dist C E = dist F B * dist D C * dist E A := by
  have hprod : r₁ * r₂ * r₃ = -1 := (collinear_iff_mul_eq_neg_one hABC hD hE hF).mp hcol
  have hd1 : dist B D = |r₁| * dist D C := by
    rw [dist_comm B D, dist_eq_norm_vsub V D B, hD, norm_smul, Real.norm_eq_abs,
      dist_comm D C, dist_eq_norm_vsub V C D]
  have hd2 : dist C E = |r₂| * dist E A := by
    rw [dist_comm C E, dist_eq_norm_vsub V E C, hE, norm_smul, Real.norm_eq_abs,
      dist_comm E A, dist_eq_norm_vsub V A E]
  have hd3 : dist A F = |r₃| * dist F B := by
    rw [dist_comm A F, dist_eq_norm_vsub V F A, hF, norm_smul, Real.norm_eq_abs,
      dist_comm F B, dist_eq_norm_vsub V B F]
  have habs : |r₁| * |r₂| * |r₃| = 1 := by
    rw [← abs_mul, ← abs_mul, hprod, abs_neg, abs_one]
  rw [hd1, hd2, hd3]
  linear_combination (dist F B * dist D C * dist E A) * habs

end

end Menelaus
