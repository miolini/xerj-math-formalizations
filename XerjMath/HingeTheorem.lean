module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hinge theorem (SAS inequality)

This file proves the Hinge theorem / SAS inequality (`Q2607007` in the Xerj Math observatory /
Mathlib 1000+ list) in any real inner product space `V` and Euclidean affine space `P`:

* `HingeTheorem.hinge_vector_lt`, `HingeTheorem.hinge_vector_le`, `HingeTheorem.hinge_vector_eq`:
  vector forms in a real inner product space `V` — for nonzero vectors with `‖u₁‖ = ‖u₂‖` and
  `‖v₁‖ = ‖v₂‖`, `‖u₁ - v₁‖ < ‖u₂ - v₂‖ ↔ angle u₁ v₁ < angle u₂ v₂` (and the `≤` and `=` forms).
* `HingeTheorem.hinge_theorem`: affine Euclidean form — for triangles `A B C` and `A' B' C'`
  with `dist A B = dist A' B'`, `dist A C = dist A' C'`, `A ≠ B`, `A ≠ C`,
  `dist B C < dist B' C' ↔ ∠ B A C < ∠ B' A' C'`.
* `HingeTheorem.hinge_theorem_le`: non-strict form
  `dist B C ≤ dist B' C' ↔ ∠ B A C ≤ ∠ B' A' C'`.
* `HingeTheorem.sss_angle_eq`: SSS angle-equality corollary
  `dist B C = dist B' C' ↔ ∠ B A C = ∠ B' A' C'`.
-/

open InnerProductGeometry EuclideanGeometry Real
open scoped EuclideanGeometry

namespace HingeTheorem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Helper lemmas -/

private lemma norm_sub_sq_law_of_cosines (u v : V) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ‖u‖ * ‖v‖ * Real.cos (InnerProductGeometry.angle u v) := by
  rw [norm_sub_sq_real]
  have hcos : inner ℝ u v = ‖u‖ * ‖v‖ * Real.cos (InnerProductGeometry.angle u v) := by
    rw [InnerProductGeometry.cos_angle]
    by_cases hu : ‖u‖ = 0
    · rw [norm_eq_zero.mp hu]; simp
    · by_cases hv : ‖v‖ = 0
      · rw [norm_eq_zero.mp hv]; simp
      · field_simp
  linarith

private lemma cos_lt_cos_iff_of_mem_Icc {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) Real.pi) (hβ : β ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.cos β < Real.cos α ↔ α < β :=
  Real.strictAntiOn_cos.lt_iff_gt hβ hα

public section

/-- **Hinge theorem (vector form, strict)**: for nonzero vectors `u₁, v₁, u₂, v₂` in a real inner
product space with `‖u₁‖ = ‖u₂‖` and `‖v₁‖ = ‖v₂‖`,
`‖u₁ - v₁‖ < ‖u₂ - v₂‖ ↔ angle u₁ v₁ < angle u₂ v₂`. -/
theorem hinge_vector_lt {u₁ v₁ u₂ v₂ : V}
    (hu : ‖u₁‖ = ‖u₂‖) (hv : ‖v₁‖ = ‖v₂‖) (hu0 : ‖u₁‖ ≠ 0) (hv0 : ‖v₁‖ ≠ 0) :
    ‖u₁ - v₁‖ < ‖u₂ - v₂‖ ↔
      InnerProductGeometry.angle u₁ v₁ < InnerProductGeometry.angle u₂ v₂ := by
  have hpos : 0 < 2 * ‖u₁‖ * ‖v₁‖ := by
    have h1 : 0 < ‖u₁‖ := lt_of_le_of_ne (norm_nonneg u₁) (Ne.symm hu0)
    have h2 : 0 < ‖v₁‖ := lt_of_le_of_ne (norm_nonneg v₁) (Ne.symm hv0)
    positivity
  have h1 := norm_sub_sq_law_of_cosines u₁ v₁
  have h2 := norm_sub_sq_law_of_cosines u₂ v₂
  rw [← hu, ← hv] at h2
  have hsq : ‖u₁ - v₁‖ < ‖u₂ - v₂‖ ↔ ‖u₁ - v₁‖ ^ 2 < ‖u₂ - v₂‖ ^ 2 := by
    constructor
    · intro h; nlinarith [norm_nonneg (u₁ - v₁), norm_nonneg (u₂ - v₂)]
    · intro h; nlinarith [norm_nonneg (u₁ - v₁), norm_nonneg (u₂ - v₂)]
  have hcos : ‖u₁ - v₁‖ ^ 2 < ‖u₂ - v₂‖ ^ 2 ↔
      Real.cos (InnerProductGeometry.angle u₂ v₂) < Real.cos (InnerProductGeometry.angle u₁ v₁) := by
    rw [h1, h2]
    constructor <;> intro h <;> nlinarith
  rw [hsq, hcos]
  exact cos_lt_cos_iff_of_mem_Icc
    ⟨angle_nonneg u₁ v₁, angle_le_pi u₁ v₁⟩ ⟨angle_nonneg u₂ v₂, angle_le_pi u₂ v₂⟩

/-- **Hinge theorem (vector form, non-strict)**: for nonzero vectors `u₁, v₁, u₂, v₂` in a real
inner product space with `‖u₁‖ = ‖u₂‖` and `‖v₁‖ = ‖v₂‖`,
`‖u₁ - v₁‖ ≤ ‖u₂ - v₂‖ ↔ angle u₁ v₁ ≤ angle u₂ v₂`. -/
theorem hinge_vector_le {u₁ v₁ u₂ v₂ : V}
    (hu : ‖u₁‖ = ‖u₂‖) (hv : ‖v₁‖ = ‖v₂‖) (hu0 : ‖u₁‖ ≠ 0) (hv0 : ‖v₁‖ ≠ 0) :
    ‖u₁ - v₁‖ ≤ ‖u₂ - v₂‖ ↔
      InnerProductGeometry.angle u₁ v₁ ≤ InnerProductGeometry.angle u₂ v₂ := by
  have hu2 : ‖u₂‖ ≠ 0 := hu ▸ hu0
  have hv2 : ‖v₂‖ ≠ 0 := hv ▸ hv0
  rw [← not_lt, ← not_lt]
  exact not_congr (hinge_vector_lt hu.symm hv.symm hu2 hv2)

/-- **SSS angle equality (vector form)**: for nonzero vectors `u₁, v₁, u₂, v₂` in a real inner
product space with `‖u₁‖ = ‖u₂‖` and `‖v₁‖ = ‖v₂‖`,
`‖u₁ - v₁‖ = ‖u₂ - v₂‖ ↔ angle u₁ v₁ = angle u₂ v₂`. -/
theorem hinge_vector_eq {u₁ v₁ u₂ v₂ : V}
    (hu : ‖u₁‖ = ‖u₂‖) (hv : ‖v₁‖ = ‖v₂‖) (hu0 : ‖u₁‖ ≠ 0) (hv0 : ‖v₁‖ ≠ 0) :
    ‖u₁ - v₁‖ = ‖u₂ - v₂‖ ↔
      InnerProductGeometry.angle u₁ v₁ = InnerProductGeometry.angle u₂ v₂ := by
  have hu2 : ‖u₂‖ ≠ 0 := hu ▸ hu0
  have hv2 : ‖v₂‖ ≠ 0 := hv ▸ hv0
  rw [le_antisymm_iff, le_antisymm_iff, hinge_vector_le hu hv hu0 hv0,
    hinge_vector_le hu.symm hv.symm hu2 hv2]

variable {P : Type*} [MetricSpace P] [NormedAddTorsor V P]

/-- **The Hinge theorem (SAS inequality)**: given two triangles `A B C` and `A' B' C'` in a
Euclidean affine space with `dist A B = dist A' B'`, `dist A C = dist A' C'`, `A ≠ B`, `A ≠ C`,
`dist B C < dist B' C' ↔ ∠ B A C < ∠ B' A' C'`. -/
theorem hinge_theorem {A B C A' B' C' : P}
    (hAB : dist A B = dist A' B') (hAC : dist A C = dist A' C')
    (hAB_ne : A ≠ B) (hAC_ne : A ≠ C) :
    dist B C < dist B' C' ↔ ∠ B A C < ∠ B' A' C' := by
  have hu : ‖B -ᵥ A‖ = ‖B' -ᵥ A'‖ := by
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm B A, dist_comm B' A', hAB]
  have hv : ‖C -ᵥ A‖ = ‖C' -ᵥ A'‖ := by
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm C A, dist_comm C' A', hAC]
  have hu0 : ‖B -ᵥ A‖ ≠ 0 := by
    rw [← dist_eq_norm_vsub]; exact dist_ne_zero.mpr hAB_ne.symm
  have hv0 : ‖C -ᵥ A‖ ≠ 0 := by
    rw [← dist_eq_norm_vsub]; exact dist_ne_zero.mpr hAC_ne.symm
  have hd1 : dist B C = ‖(B -ᵥ A) - (C -ᵥ A)‖ := by
    rw [vsub_sub_vsub_cancel_right, dist_eq_norm_vsub]
  have hd2 : dist B' C' = ‖(B' -ᵥ A') - (C' -ᵥ A')‖ := by
    rw [vsub_sub_vsub_cancel_right, dist_eq_norm_vsub]
  rw [hd1, hd2, EuclideanGeometry.angle, EuclideanGeometry.angle]
  exact hinge_vector_lt hu hv hu0 hv0

/-- **The Hinge theorem (non-strict form)**:
`dist B C ≤ dist B' C' ↔ ∠ B A C ≤ ∠ B' A' C'`. -/
theorem hinge_theorem_le {A B C A' B' C' : P}
    (hAB : dist A B = dist A' B') (hAC : dist A C = dist A' C')
    (hAB_ne : A ≠ B) (hAC_ne : A ≠ C) :
    dist B C ≤ dist B' C' ↔ ∠ B A C ≤ ∠ B' A' C' := by
  have hAB'_ne : A' ≠ B' := by
    intro h; apply hAB_ne; exact dist_eq_zero.mp (by rw [hAB, h, dist_self])
  have hAC'_ne : A' ≠ C' := by
    intro h; apply hAC_ne; exact dist_eq_zero.mp (by rw [hAC, h, dist_self])
  rw [← not_lt, ← not_lt]
  exact not_congr (hinge_theorem hAB.symm hAC.symm hAB'_ne hAC'_ne)

/-- **SSS angle-equality corollary**: for two triangles `A B C` and `A' B' C'` with matching
adjacent sides `dist A B = dist A' B'`, `dist A C = dist A' C'` (`A ≠ B`, `A ≠ C`),
`dist B C = dist B' C' ↔ ∠ B A C = ∠ B' A' C'`. -/
theorem sss_angle_eq {A B C A' B' C' : P}
    (hAB : dist A B = dist A' B') (hAC : dist A C = dist A' C')
    (hAB_ne : A ≠ B) (hAC_ne : A ≠ C) :
    dist B C = dist B' C' ↔ ∠ B A C = ∠ B' A' C' := by
  have hAB'_ne : A' ≠ B' := by
    intro h; apply hAB_ne; exact dist_eq_zero.mp (by rw [hAB, h, dist_self])
  have hAC'_ne : A' ≠ C' := by
    intro h; apply hAC_ne; exact dist_eq_zero.mp (by rw [hAC, h, dist_self])
  rw [le_antisymm_iff, le_antisymm_iff, hinge_theorem_le hAB hAC hAB_ne hAC_ne,
    hinge_theorem_le hAB.symm hAC.symm hAB'_ne hAC'_ne]

end

end HingeTheorem
