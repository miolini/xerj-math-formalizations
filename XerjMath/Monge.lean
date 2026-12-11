module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Monge's Theorem

This file formalizes **Monge's theorem** (1798) in Euclidean and affine geometry: for any three
circles (or spheres in any dimension) with centers `O₁, O₂, O₃` and pairwise distinct positive
radii `r₁, r₂, r₃`, the three external centers of homothety (intersections of common external
tangents of each pair) are collinear. We also prove the internal/external variants (any two
internal homothety centers and the third external homothety center are collinear) and the
geometric tangent-line and homothety characterizations.

## Main results

* `Monge.externalHomothetyCenter` & `Monge.internalHomothetyCenter`: the external and internal
  centers of homothety of two circles/spheres `(O₁, r₁)` and `(O₂, r₂)`.
* `Monge.monge_theorem`: **Monge's theorem**: the three external homothety centers
  `P₁₂, P₂₃, P₃₁` are collinear (`Collinear ℝ {P₁₂, P₂₃, P₃₁}`).
* `Monge.monge_theorem_internal_external`: **internal/external variant**: one external homothety
  center `P₁₂` and two internal homothety centers `Q₂₃, Q₃₁` are collinear
  (`Collinear ℝ {P₁₂, Q₂₃, Q₃₁}`).
* `Monge.externalHomothetyCenter_mem_tangent`: any common external tangent line through points
  `T₁, T₂` with parallel radii `r₂ • (T₁ - O₁) = r₁ • (T₂ - O₂)` passes through
  `externalHomothetyCenter O₁ O₂ r₁ r₂`.
* `Monge.internalHomothetyCenter_mem_tangent`: any common internal tangent line through points
  `T₁, T₂` with antiparallel radii `r₂ • (T₁ - O₁) = -(r₁ • (T₂ - O₂))` passes through
  `internalHomothetyCenter O₁ O₂ r₁ r₂`.
* `Monge.externalHomothety_maps_sphere`: the homothety centered at `P₁₂` with ratio `r₂ / r₁`
  maps the sphere of center `O₁` and radius `r₁` onto the sphere of center `O₂` and radius `r₂`.
-/

public section

namespace Monge

open AffineMap

section Affine

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The external center of homothety of two circles/spheres with centers `O₁, O₂` and distinct
radii `r₁ ≠ r₂`. -/
@[expose] noncomputable def externalHomothetyCenter (O₁ O₂ : E) (r₁ r₂ : ℝ) : E :=
  (r₁ - r₂)⁻¹ • (r₁ • O₂ - r₂ • O₁)

/-- The internal center of homothety of two circles/spheres with centers `O₁, O₂` and radii
`r₁, r₂` (`r₁ + r₂ ≠ 0`). -/
@[expose] noncomputable def internalHomothetyCenter (O₁ O₂ : E) (r₁ r₂ : ℝ) : E :=
  (r₁ + r₂)⁻¹ • (r₁ • O₂ + r₂ • O₁)

private lemma collinear_of_affine_relation {P Q R : E} {a b c : ℝ}
    (hc : c ≠ 0) (hsum : a + b + c = 0) (hrel : a • P + b • Q + c • R = 0) :
    Collinear ℝ ({P, Q, R} : Set E) := by
  have hR : c • (R - P) = (-b) • (Q - P) := by
    have ha : a = -(b + c) := by linarith
    rw [ha] at hrel
    have h1 : c • (R - P) + b • (Q - P) = 0 := by
      calc c • (R - P) + b • (Q - P)
          = -(b + c) • P + b • Q + c • R := by module
        _ = 0 := hrel
    calc c • (R - P) = (c • (R - P) + b • (Q - P)) + (-b) • (Q - P) := by module
      _ = (-b) • (Q - P) := by rw [h1, zero_add]
  have hRP : R - P = (-b / c) • (Q - P) := by
    have h2 := congrArg (fun v : E => c⁻¹ • v) hR
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
    rw [h2, div_eq_inv_mul]
  rw [collinear_iff_of_mem (Set.mem_insert P _)]
  refine ⟨Q - P, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [vadd_eq_add]⟩
  · refine ⟨-b / c, ?_⟩
    rw [vadd_eq_add, ← hRP, sub_add_cancel]

/-- **Monge's theorem**: for any three circles (or spheres) with centers `O₁, O₂, O₃` and
pairwise distinct radii `r₁, r₂, r₃` (`r₂ ≠ 0`), the three external homothety centers
`P₁₂, P₂₃, P₃₁` are collinear. -/
theorem monge_theorem (O₁ O₂ O₃ : E) {r₁ r₂ r₃ : ℝ}
    (hr₂ : r₂ ≠ 0)
    (h12 : r₁ ≠ r₂) (h23 : r₂ ≠ r₃) (h31 : r₃ ≠ r₁) :
    Collinear ℝ ({externalHomothetyCenter O₁ O₂ r₁ r₂,
                  externalHomothetyCenter O₂ O₃ r₂ r₃,
                  externalHomothetyCenter O₃ O₁ r₃ r₁} : Set E) := by
  have h12' : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr h12
  have h23' : r₂ - r₃ ≠ 0 := sub_ne_zero.mpr h23
  have h31' : r₃ - r₁ ≠ 0 := sub_ne_zero.mpr h31
  refine collinear_of_affine_relation
    (a := r₃ * (r₁ - r₂)) (b := r₁ * (r₂ - r₃)) (c := r₂ * (r₃ - r₁))
    (mul_ne_zero hr₂ h31') (by ring) ?_
  simp only [externalHomothetyCenter, smul_smul]
  rw [mul_assoc, mul_inv_cancel₀ h12', mul_one,
      mul_assoc, mul_inv_cancel₀ h23', mul_one,
      mul_assoc, mul_inv_cancel₀ h31', mul_one]
  module

/-- **Monge's theorem (positive radii form)**: for `r₁, r₂, r₃ > 0` pairwise distinct, the three
external homothety centers are collinear. -/
theorem monge_theorem_pos (O₁ O₂ O₃ : E) {r₁ r₂ r₃ : ℝ}
    (_hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (_hr₃ : 0 < r₃)
    (h12 : r₁ ≠ r₂) (h23 : r₂ ≠ r₃) (h31 : r₃ ≠ r₁) :
    Collinear ℝ ({externalHomothetyCenter O₁ O₂ r₁ r₂,
                  externalHomothetyCenter O₂ O₃ r₂ r₃,
                  externalHomothetyCenter O₃ O₁ r₃ r₁} : Set E) :=
  monge_theorem O₁ O₂ O₃ hr₂.ne' h12 h23 h31

/-- **Monge's theorem (internal/external variant)**: for any three circles (or spheres) with
centers `O₁, O₂, O₃` and positive radii `r₁, r₂, r₃` with `r₁ ≠ r₂`, the external homothety center
`P₁₂` and the two internal homothety centers `Q₂₃, Q₃₁` are collinear. -/
theorem monge_theorem_internal_external (O₁ O₂ O₃ : E) {r₁ r₂ r₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (h12 : r₁ ≠ r₂) :
    Collinear ℝ ({externalHomothetyCenter O₁ O₂ r₁ r₂,
                  internalHomothetyCenter O₂ O₃ r₂ r₃,
                  internalHomothetyCenter O₃ O₁ r₃ r₁} : Set E) := by
  have h12' : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr h12
  have h23' : r₂ + r₃ ≠ 0 := by linarith
  have h31' : r₃ + r₁ ≠ 0 := by linarith
  refine collinear_of_affine_relation
    (a := r₃ * (r₁ - r₂)) (b := -(r₁ * (r₂ + r₃))) (c := r₂ * (r₃ + r₁))
    (mul_ne_zero hr₂.ne' h31') (by ring) ?_
  simp only [externalHomothetyCenter, internalHomothetyCenter, smul_smul, neg_mul]
  rw [mul_assoc, mul_inv_cancel₀ h12', mul_one,
      mul_assoc, mul_inv_cancel₀ h23', mul_one,
      mul_assoc, mul_inv_cancel₀ h31', mul_one]
  module

/-- The external homothety center lies on the line of centers `line[ℝ, O₁, O₂]`. -/
theorem externalHomothetyCenter_mem_line (O₁ O₂ : E) {r₁ r₂ : ℝ} (h12 : r₁ ≠ r₂) :
    externalHomothetyCenter O₁ O₂ r₁ r₂ ∈ line[ℝ, O₁, O₂] := by
  have h12' : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr h12
  have hline : externalHomothetyCenter O₁ O₂ r₁ r₂ = lineMap O₁ O₂ (r₁ / (r₁ - r₂)) := by
    rw [externalHomothetyCenter, lineMap_apply_module]
    have h1 : 1 - r₁ / (r₁ - r₂) = -(r₂ * (r₁ - r₂)⁻¹) := by field_simp [h12']; ring
    rw [h1, div_eq_inv_mul]
    module
  rw [hline]
  exact lineMap_mem_affineSpan_pair _ O₁ O₂

/-- The internal homothety center lies on the line of centers `line[ℝ, O₁, O₂]`. -/
theorem internalHomothetyCenter_mem_line (O₁ O₂ : E) {r₁ r₂ : ℝ} (h12 : r₁ + r₂ ≠ 0) :
    internalHomothetyCenter O₁ O₂ r₁ r₂ ∈ line[ℝ, O₁, O₂] := by
  have hline : internalHomothetyCenter O₁ O₂ r₁ r₂ = lineMap O₁ O₂ (r₁ / (r₁ + r₂)) := by
    rw [internalHomothetyCenter, lineMap_apply_module]
    have h1 : 1 - r₁ / (r₁ + r₂) = r₂ * (r₁ + r₂)⁻¹ := by field_simp [h12]; ring
    rw [h1, div_eq_inv_mul]
    module
  rw [hline]
  exact lineMap_mem_affineSpan_pair _ O₁ O₂

/-- **Common external tangent characterization**:
if `T₁, T₂` are points on two circles/spheres `(O₁, r₁)` and `(O₂, r₂)` (`r₁ ≠ r₂`) with parallel
outward radii `r₂ • (T₁ - O₁) = r₁ • (T₂ - O₂)` (as holds for any common external tangent), then
the line `line[ℝ, T₁, T₂]` passes through `externalHomothetyCenter O₁ O₂ r₁ r₂`. -/
theorem externalHomothetyCenter_mem_tangent {O₁ O₂ T₁ T₂ : E} {r₁ r₂ : ℝ}
    (h12 : r₁ ≠ r₂) (hpar : r₂ • (T₁ - O₁) = r₁ • (T₂ - O₂)) :
    externalHomothetyCenter O₁ O₂ r₁ r₂ ∈ line[ℝ, T₁, T₂] := by
  have h12' : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr h12
  have heq : r₁ • O₂ - r₂ • O₁ = r₁ • T₂ - r₂ • T₁ := by
    have hsub : r₁ • (T₂ - O₂) - r₂ • (T₁ - O₁) = 0 := by rw [hpar, sub_self]
    calc r₁ • O₂ - r₂ • O₁
        = (r₁ • T₂ - r₂ • T₁) - (r₁ • (T₂ - O₂) - r₂ • (T₁ - O₁)) := by module
      _ = r₁ • T₂ - r₂ • T₁ := by rw [hsub, sub_zero]
  have hline : externalHomothetyCenter O₁ O₂ r₁ r₂ = lineMap T₁ T₂ (r₁ / (r₁ - r₂)) := by
    rw [externalHomothetyCenter, heq, lineMap_apply_module]
    have h1 : 1 - r₁ / (r₁ - r₂) = -(r₂ * (r₁ - r₂)⁻¹) := by field_simp [h12']; ring
    rw [h1, div_eq_inv_mul]
    module
  rw [hline]
  exact lineMap_mem_affineSpan_pair _ T₁ T₂

/-- **Common internal tangent characterization**:
if `T₁, T₂` have antiparallel radii `r₂ • (T₁ - O₁) = -(r₁ • (T₂ - O₂))` (`r₁ + r₂ ≠ 0`, as holds
for any common internal tangent), then `line[ℝ, T₁, T₂]` passes through
`internalHomothetyCenter O₁ O₂ r₁ r₂`. -/
theorem internalHomothetyCenter_mem_tangent {O₁ O₂ T₁ T₂ : E} {r₁ r₂ : ℝ}
    (h12 : r₁ + r₂ ≠ 0) (hanti : r₂ • (T₁ - O₁) = -(r₁ • (T₂ - O₂))) :
    internalHomothetyCenter O₁ O₂ r₁ r₂ ∈ line[ℝ, T₁, T₂] := by
  have heq : r₁ • O₂ + r₂ • O₁ = r₁ • T₂ + r₂ • T₁ := by
    have hadd : r₁ • (T₂ - O₂) + r₂ • (T₁ - O₁) = 0 := by rw [hanti, add_neg_cancel]
    calc r₁ • O₂ + r₂ • O₁
        = (r₁ • T₂ + r₂ • T₁) - (r₁ • (T₂ - O₂) + r₂ • (T₁ - O₁)) := by module
      _ = r₁ • T₂ + r₂ • T₁ := by rw [hadd, sub_zero]
  have hline : internalHomothetyCenter O₁ O₂ r₁ r₂ = lineMap T₁ T₂ (r₁ / (r₁ + r₂)) := by
    rw [internalHomothetyCenter, heq, lineMap_apply_module]
    have h1 : 1 - r₁ / (r₁ + r₂) = r₂ * (r₁ + r₂)⁻¹ := by field_simp [h12]; ring
    rw [h1, div_eq_inv_mul]
    module
  rw [hline]
  exact lineMap_mem_affineSpan_pair _ T₁ T₂

end Affine

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Homothety property**: the dilation centered at `P₁₂ = externalHomothetyCenter O₁ O₂ r₁ r₂`
with scale factor `r₂ / r₁` maps the sphere `(O₁, r₁)` onto the sphere `(O₂, r₂)`. -/
theorem externalHomothety_maps_sphere {O₁ O₂ x : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h12 : r₁ ≠ r₂) :
    let P := externalHomothetyCenter O₁ O₂ r₁ r₂
    dist (P + (r₂ / r₁) • (x - P)) O₂ = r₂ ↔ dist x O₁ = r₁ := by
  intro P
  have h12' : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr h12
  have hshift : P + (r₂ / r₁) • (x - P) - O₂ = (r₂ / r₁) • (x - O₁) := by
    have hP : (1 - r₂ / r₁) • P = O₂ - (r₂ / r₁) • O₁ := by
      dsimp only [P, externalHomothetyCenter]
      rw [smul_smul]
      have hcoef : (1 - r₂ / r₁) * (r₁ - r₂)⁻¹ = r₁⁻¹ := by
        field_simp [hr₁.ne', h12']
      rw [hcoef, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hr₁.ne', one_smul,
        div_eq_inv_mul, mul_comm r₁⁻¹ r₂]
    calc P + (r₂ / r₁) • (x - P) - O₂
        = (1 - r₂ / r₁) • P + (r₂ / r₁) • x - O₂ := by module
      _ = (O₂ - (r₂ / r₁) • O₁) + (r₂ / r₁) • x - O₂ := by rw [hP]
      _ = (r₂ / r₁) • (x - O₁) := by module
  rw [dist_eq_norm, dist_eq_norm, hshift, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hr₂ hr₁)]
  constructor
  · intro h
    have hmul : r₂ * ‖x - O₁‖ = r₂ * r₁ := by
      have := congrArg (r₁ * ·) h
      rw [← mul_assoc, mul_div_cancel₀ _ hr₁.ne'] at this
      linarith
    exact mul_left_cancel₀ hr₂.ne' hmul
  · intro h
    rw [h, div_mul_cancel₀ _ hr₁.ne']

end Normed

end Monge

end
