/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Casey's Theorem

This file formalizes **Casey's theorem**, a generalization of Ptolemy's theorem to four circles
tangent to a given circle.

For circles `C_i` with centers `O_i` and radii `r_i` internally (or externally) tangent to a circle
of center `O` and radius `R > 0` at points `P_0, P_1, P_2, P_3` in cyclic order, we define the
common external tangent length `extTangentLen O_i O_j r_i r_j = √(dist O_i O_j ^ 2 - (r_i - r_j)^2)`,
prove the tangent-chord formulas `tangent_chord_formula_internal` and
`tangent_chord_formula_external`, and deduce `caseys_theorem_internal`, `caseys_theorem_external`,
and `ptolemy_from_casey`.
-/

namespace CaseysTheorem

public section

/-- The length of the common external tangent segment between two circles with centers `O₁, O₂`
and radii `r₁, r₂`. -/
@[expose] public noncomputable def extTangentLen (O₁ O₂ : EuclideanSpace ℝ (Fin 2))
    (r₁ r₂ : ℝ) : ℝ :=
  Real.sqrt (dist O₁ O₂ ^ 2 - (r₁ - r₂) ^ 2)

private lemma dist_scaled_sq (O P₁ P₂ : EuclideanSpace ℝ (Fin 2)) {R α₁ α₂ : ℝ}
    (hP₁ : dist P₁ O = R) (hP₂ : dist P₂ O = R) :
    dist (O + α₁ • (P₁ - O)) (O + α₂ • (P₂ - O)) ^ 2 - (R * α₁ - R * α₂) ^ 2 =
      α₁ * α₂ * dist P₁ P₂ ^ 2 := by
  let u₁ : EuclideanSpace ℝ (Fin 2) := P₁ - O
  let u₂ : EuclideanSpace ℝ (Fin 2) := P₂ - O
  have hu₁ : ‖u₁‖ = R := by simpa [u₁, dist_eq_norm] using hP₁
  have hu₂ : ‖u₂‖ = R := by simpa [u₂, dist_eq_norm] using hP₂
  have hdiff : (O + α₁ • (P₁ - O)) - (O + α₂ • (P₂ - O)) = α₁ • u₁ - α₂ • u₂ := by
    dsimp [u₁, u₂]
    module
  have hP12 : dist P₁ P₂ = ‖u₁ - u₂‖ := by
    rw [dist_eq_norm]
    congr 1
    simp [u₁, u₂]
  rw [dist_eq_norm, hdiff, hP12]
  rw [norm_sub_sq_real, norm_smul, norm_smul, hu₁, hu₂, real_inner_smul_left,
    real_inner_smul_right]
  have h12 : ‖u₁ - u₂‖ ^ 2 = R ^ 2 - 2 * @inner ℝ _ _ u₁ u₂ + R ^ 2 := by
    rw [norm_sub_sq_real, hu₁, hu₂]
  have ha₁ : (‖α₁‖ * R) ^ 2 = (α₁ * R) ^ 2 := by
    rw [Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have ha₂ : (‖α₂‖ * R) ^ 2 = (α₂ * R) ^ 2 := by
    rw [Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [ha₁, ha₂, h12]
  ring

/-- **Tangent-chord formula (internally tangent case)**: if circles of centers `O₁, O₂` and radii
`r₁, r₂ ≤ R` are internally tangent to the circle of center `O` and radius `R > 0` at `P₁, P₂`,
then `extTangentLen O₁ O₂ r₁ r₂ = (dist P₁ P₂ / R) * √((R - r₁) * (R - r₂))`. -/
public theorem tangent_chord_formula_internal (O P₁ P₂ O₁ O₂ : EuclideanSpace ℝ (Fin 2))
    {R r₁ r₂ : ℝ} (hR : 0 < R) (_hr₁ : r₁ ≤ R) (_hr₂ : r₂ ≤ R)
    (hP₁ : dist P₁ O = R) (hP₂ : dist P₂ O = R)
    (hO₁ : O₁ = O + ((R - r₁) / R) • (P₁ - O))
    (hO₂ : O₂ = O + ((R - r₂) / R) • (P₂ - O)) :
    extTangentLen O₁ O₂ r₁ r₂ =
      (dist P₁ P₂ / R) * Real.sqrt ((R - r₁) * (R - r₂)) := by
  unfold extTangentLen
  have hsq := dist_scaled_sq O P₁ P₂ (α₁ := (R - r₁) / R) (α₂ := (R - r₂) / R) hP₁ hP₂
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hrad : R * ((R - r₁) / R) - R * ((R - r₂) / R) = -(r₁ - r₂) := by
    field_simp [hR0]
    ring
  rw [hO₁, hO₂]
  have hdiff_sq : dist (O + ((R - r₁) / R) • (P₁ - O)) (O + ((R - r₂) / R) • (P₂ - O)) ^ 2 -
      (r₁ - r₂) ^ 2 = (dist P₁ P₂ / R) ^ 2 * ((R - r₁) * (R - r₂)) := by
    have h1 : (r₁ - r₂) ^ 2 = (R * ((R - r₁) / R) - R * ((R - r₂) / R)) ^ 2 := by
      rw [hrad, neg_sq]
    rw [h1, hsq]
    field_simp [hR0]
  rw [hdiff_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg dist_nonneg (le_of_lt hR))]

/-- **Tangent-chord formula (externally tangent case)**: if circles of centers `O₁, O₂` and radii
`r₁, r₂ ≥ 0` are externally tangent to the circle of center `O` and radius `R > 0` at `P₁, P₂`,
then `extTangentLen O₁ O₂ r₁ r₂ = (dist P₁ P₂ / R) * √((R + r₁) * (R + r₂))`. -/
public theorem tangent_chord_formula_external (O P₁ P₂ O₁ O₂ : EuclideanSpace ℝ (Fin 2))
    {R r₁ r₂ : ℝ} (hR : 0 < R) (_hr₁ : 0 ≤ r₁) (_hr₂ : 0 ≤ r₂)
    (hP₁ : dist P₁ O = R) (hP₂ : dist P₂ O = R)
    (hO₁ : O₁ = O + ((R + r₁) / R) • (P₁ - O))
    (hO₂ : O₂ = O + ((R + r₂) / R) • (P₂ - O)) :
    extTangentLen O₁ O₂ r₁ r₂ =
      (dist P₁ P₂ / R) * Real.sqrt ((R + r₁) * (R + r₂)) := by
  unfold extTangentLen
  have hsq := dist_scaled_sq O P₁ P₂ (α₁ := (R + r₁) / R) (α₂ := (R + r₂) / R) hP₁ hP₂
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hrad : R * ((R + r₁) / R) - R * ((R + r₂) / R) = r₁ - r₂ := by
    field_simp [hR0]
    ring
  rw [hO₁, hO₂]
  have hdiff_sq : dist (O + ((R + r₁) / R) • (P₁ - O)) (O + ((R + r₂) / R) • (P₂ - O)) ^ 2 -
      (r₁ - r₂) ^ 2 = (dist P₁ P₂ / R) ^ 2 * ((R + r₁) * (R + r₂)) := by
    have h1 : (r₁ - r₂) ^ 2 = (R * ((R + r₁) / R) - R * ((R + r₂) / R)) ^ 2 := by
      rw [hrad]
    rw [h1, hsq]
    field_simp [hR0]
  rw [hdiff_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg dist_nonneg (le_of_lt hR))]

private lemma dist_circle_pts (O P₁ P₂ : EuclideanSpace ℝ (Fin 2)) {R θ₁ θ₂ : ℝ}
    (hR : 0 ≤ R) (hθ : θ₁ ≤ θ₂) (hθ' : θ₂ ≤ θ₁ + 2 * Real.pi)
    (h10 : P₁ 0 = O 0 + R * Real.cos θ₁) (h11 : P₁ 1 = O 1 + R * Real.sin θ₁)
    (h20 : P₂ 0 = O 0 + R * Real.cos θ₂) (h21 : P₂ 1 = O 1 + R * Real.sin θ₂) :
    dist P₁ P₂ = 2 * R * Real.sin ((θ₂ - θ₁) / 2) := by
  have hsq : dist P₁ P₂ ^ 2 = (2 * R * Real.sin ((θ₂ - θ₁) / 2)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    rw [Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, h10, h11, h20, h21]
    have hcos : Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ = Real.cos (θ₂ - θ₁) := by
      rw [Real.cos_sub]; ring
    have hsin_sq : Real.sin ((θ₂ - θ₁) / 2) ^ 2 = (1 - Real.cos (θ₂ - θ₁)) / 2 := by
      have := Real.cos_two_mul ((θ₂ - θ₁) / 2)
      rw [show 2 * ((θ₂ - θ₁) / 2) = θ₂ - θ₁ by ring] at this
      have hsc := Real.sin_sq_add_cos_sq ((θ₂ - θ₁) / 2)
      linarith
    have hsc1 := Real.sin_sq_add_cos_sq θ₁
    have hsc2 := Real.sin_sq_add_cos_sq θ₂
    calc
      (O 0 + R * Real.cos θ₁ - (O 0 + R * Real.cos θ₂)) ^ 2 +
          (O 1 + R * Real.sin θ₁ - (O 1 + R * Real.sin θ₂)) ^ 2
          = R ^ 2 * ((Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) + (Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2) -
              2 * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂)) := by ring
      _ = R ^ 2 * (2 - 2 * Real.cos (θ₂ - θ₁)) := by rw [hsc1, hsc2, hcos]; ring
      _ = (2 * R * Real.sin ((θ₂ - θ₁) / 2)) ^ 2 := by rw [mul_pow, hsin_sq]; ring
  have hsin_nonneg : 0 ≤ Real.sin ((θ₂ - θ₁) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hrhs_nonneg : 0 ≤ 2 * R * Real.sin ((θ₂ - θ₁) / 2) := by positivity
  exact (sq_eq_sq₀ dist_nonneg hrhs_nonneg).mp hsq

/-- **Ptolemy's theorem** for four points in cyclic order on a circle of center `O` and
radius `R ≥ 0`. -/
public theorem ptolemy_cyclic (O : EuclideanSpace ℝ (Fin 2)) (P : Fin 4 → EuclideanSpace ℝ (Fin 2))
    {R : ℝ} (hR : 0 ≤ R) (θ : Fin 4 → ℝ)
    (h01 : θ 0 ≤ θ 1) (h12 : θ 1 ≤ θ 2) (h23 : θ 2 ≤ θ 3) (h30 : θ 3 ≤ θ 0 + 2 * Real.pi)
    (hP0 : ∀ i, P i 0 = O 0 + R * Real.cos (θ i))
    (hP1 : ∀ i, P i 1 = O 1 + R * Real.sin (θ i)) :
    dist (P 0) (P 1) * dist (P 2) (P 3) + dist (P 1) (P 2) * dist (P 0) (P 3) =
      dist (P 0) (P 2) * dist (P 1) (P 3) := by
  rw [dist_circle_pts O (P 0) (P 1) hR h01 (by linarith) (hP0 0) (hP1 0) (hP0 1) (hP1 1),
    dist_circle_pts O (P 2) (P 3) hR h23 (by linarith) (hP0 2) (hP1 2) (hP0 3) (hP1 3),
    dist_circle_pts O (P 1) (P 2) hR h12 (by linarith) (hP0 1) (hP1 1) (hP0 2) (hP1 2),
    dist_circle_pts O (P 0) (P 3) hR (by linarith) h30 (hP0 0) (hP1 0) (hP0 3) (hP1 3),
    dist_circle_pts O (P 0) (P 2) hR (by linarith) (by linarith) (hP0 0) (hP1 0) (hP0 2) (hP1 2),
    dist_circle_pts O (P 1) (P 3) hR (by linarith) (by linarith) (hP0 1) (hP1 1) (hP0 3) (hP1 3)]
  set x := (θ 1 - θ 0) / 2
  set y := (θ 2 - θ 1) / 2
  set z := (θ 3 - θ 2) / 2
  have h02 : (θ 2 - θ 0) / 2 = x + y := by simp only [x, y]; ring
  have h13 : (θ 3 - θ 1) / 2 = y + z := by simp only [y, z]; ring
  have h03 : (θ 3 - θ 0) / 2 = x + (y + z) := by simp only [x, y, z]; ring
  rw [h02, h13, h03]
  have htrig : Real.sin x * Real.sin z + Real.sin y * Real.sin (x + (y + z)) =
      Real.sin (x + y) * Real.sin (y + z) := by
    rw [Real.sin_add x (y + z), Real.sin_add y z, Real.cos_add y z, Real.sin_add x y]
    have hsc := Real.sin_sq_add_cos_sq y
    have hmul : Real.sin x * Real.sin z * (Real.sin y ^ 2 + Real.cos y ^ 2) =
        Real.sin x * Real.sin z := by rw [hsc, mul_one]
    linarith [hmul]
  calc
    2 * R * Real.sin x * (2 * R * Real.sin z) + 2 * R * Real.sin y * (2 * R * Real.sin (x + (y + z)))
        = 4 * R ^ 2 * (Real.sin x * Real.sin z + Real.sin y * Real.sin (x + (y + z))) := by ring
    _ = 4 * R ^ 2 * (Real.sin (x + y) * Real.sin (y + z)) := by rw [htrig]
    _ = 2 * R * Real.sin (x + y) * (2 * R * Real.sin (y + z)) := by ring

private lemma dist_circle_eq_R (O P : EuclideanSpace ℝ (Fin 2)) {R θ : ℝ}
    (hR : 0 ≤ R) (h0 : P 0 = O 0 + R * Real.cos θ) (h1 : P 1 = O 1 + R * Real.sin θ) :
    dist P O = R := by
  have hsq : dist P O ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, h0, h1, add_sub_cancel_left]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [hsc]
  exact (sq_eq_sq₀ dist_nonneg hR).mp hsq

/-- **Casey's theorem (internally tangent circles)**: for four circles with centers `O i` and radii
`r i ≤ R` internally tangent to a circle of center `O` and radius `R > 0` at points `P 0, P 1, P 2, P 3`
in cyclic order, the common external tangent lengths satisfy
`t₀₁ * t₂₃ + t₁₂ * t₀₃ = t₀₂ * t₁₃`. -/
public theorem caseys_theorem_internal (O : EuclideanSpace ℝ (Fin 2))
    (P O' : Fin 4 → EuclideanSpace ℝ (Fin 2)) (r : Fin 4 → ℝ)
    {R : ℝ} (hR : 0 < R) (hr : ∀ i, r i ≤ R) (θ : Fin 4 → ℝ)
    (h01 : θ 0 ≤ θ 1) (h12 : θ 1 ≤ θ 2) (h23 : θ 2 ≤ θ 3) (h30 : θ 3 ≤ θ 0 + 2 * Real.pi)
    (hP0 : ∀ i, P i 0 = O 0 + R * Real.cos (θ i))
    (hP1 : ∀ i, P i 1 = O 1 + R * Real.sin (θ i))
    (hO' : ∀ i, O' i = O + ((R - r i) / R) • (P i - O)) :
    extTangentLen (O' 0) (O' 1) (r 0) (r 1) * extTangentLen (O' 2) (O' 3) (r 2) (r 3) +
      extTangentLen (O' 1) (O' 2) (r 1) (r 2) * extTangentLen (O' 0) (O' 3) (r 0) (r 3) =
        extTangentLen (O' 0) (O' 2) (r 0) (r 2) * extTangentLen (O' 1) (O' 3) (r 1) (r 3) := by
  have hP : ∀ i, dist (P i) O = R := fun i =>
    dist_circle_eq_R O (P i) (le_of_lt hR) (hP0 i) (hP1 i)
  have ht : ∀ i j, extTangentLen (O' i) (O' j) (r i) (r j) =
      (dist (P i) (P j) / R) * Real.sqrt ((R - r i) * (R - r j)) := fun i j =>
    tangent_chord_formula_internal O (P i) (P j) (O' i) (O' j) hR (hr i) (hr j)
      (hP i) (hP j) (hO' i) (hO' j)
  rw [ht 0 1, ht 2 3, ht 1 2, ht 0 3, ht 0 2, ht 1 3]
  have hnn : ∀ i, 0 ≤ R - r i := fun i => sub_nonneg.mpr (hr i)
  have hsqrt0123 : Real.sqrt ((R - r 0) * (R - r 1)) * Real.sqrt ((R - r 2) * (R - r 3)) =
      Real.sqrt (((R - r 0) * (R - r 1)) * ((R - r 2) * (R - r 3))) :=
    (Real.sqrt_mul (mul_nonneg (hnn 0) (hnn 1)) _).symm
  have hsqrt1203 : Real.sqrt ((R - r 1) * (R - r 2)) * Real.sqrt ((R - r 0) * (R - r 3)) =
      Real.sqrt (((R - r 0) * (R - r 1)) * ((R - r 2) * (R - r 3))) := by
    rw [← Real.sqrt_mul (mul_nonneg (hnn 1) (hnn 2))]
    congr 1; ring
  have hsqrt0213 : Real.sqrt ((R - r 0) * (R - r 2)) * Real.sqrt ((R - r 1) * (R - r 3)) =
      Real.sqrt (((R - r 0) * (R - r 1)) * ((R - r 2) * (R - r 3))) := by
    rw [← Real.sqrt_mul (mul_nonneg (hnn 0) (hnn 2))]
    congr 1; ring
  have hptol := ptolemy_cyclic O P (le_of_lt hR) θ h01 h12 h23 h30 hP0 hP1
  set S := Real.sqrt (((R - r 0) * (R - r 1)) * ((R - r 2) * (R - r 3)))
  calc
    (dist (P 0) (P 1) / R) * Real.sqrt ((R - r 0) * (R - r 1)) *
        ((dist (P 2) (P 3) / R) * Real.sqrt ((R - r 2) * (R - r 3))) +
      (dist (P 1) (P 2) / R) * Real.sqrt ((R - r 1) * (R - r 2)) *
        ((dist (P 0) (P 3) / R) * Real.sqrt ((R - r 0) * (R - r 3)))
        = (dist (P 0) (P 1) * dist (P 2) (P 3) + dist (P 1) (P 2) * dist (P 0) (P 3)) *
            (S / R ^ 2) := by
          rw [mul_mul_mul_comm, hsqrt0123, mul_mul_mul_comm, hsqrt1203]
          ring
    _ = (dist (P 0) (P 2) * dist (P 1) (P 3)) * (S / R ^ 2) := by rw [hptol]
    _ = (dist (P 0) (P 2) / R) * Real.sqrt ((R - r 0) * (R - r 2)) *
          ((dist (P 1) (P 3) / R) * Real.sqrt ((R - r 1) * (R - r 3))) := by
          rw [mul_mul_mul_comm, hsqrt0213]
          ring

/-- **Casey's theorem (externally tangent circles)**: for four circles with centers `O' i` and
radii `r i ≥ 0` externally tangent to a circle of center `O` and radius `R > 0` at points
`P 0, P 1, P 2, P 3` in cyclic order, the common external tangent lengths satisfy
`t₀₁ * t₂₃ + t₁₂ * t₀₃ = t₀₂ * t₁₃`. -/
public theorem caseys_theorem_external (O : EuclideanSpace ℝ (Fin 2))
    (P O' : Fin 4 → EuclideanSpace ℝ (Fin 2)) (r : Fin 4 → ℝ)
    {R : ℝ} (hR : 0 < R) (hr : ∀ i, 0 ≤ r i) (θ : Fin 4 → ℝ)
    (h01 : θ 0 ≤ θ 1) (h12 : θ 1 ≤ θ 2) (h23 : θ 2 ≤ θ 3) (h30 : θ 3 ≤ θ 0 + 2 * Real.pi)
    (hP0 : ∀ i, P i 0 = O 0 + R * Real.cos (θ i))
    (hP1 : ∀ i, P i 1 = O 1 + R * Real.sin (θ i))
    (hO' : ∀ i, O' i = O + ((R + r i) / R) • (P i - O)) :
    extTangentLen (O' 0) (O' 1) (r 0) (r 1) * extTangentLen (O' 2) (O' 3) (r 2) (r 3) +
      extTangentLen (O' 1) (O' 2) (r 1) (r 2) * extTangentLen (O' 0) (O' 3) (r 0) (r 3) =
        extTangentLen (O' 0) (O' 2) (r 0) (r 2) * extTangentLen (O' 1) (O' 3) (r 1) (r 3) := by
  have hP : ∀ i, dist (P i) O = R := fun i =>
    dist_circle_eq_R O (P i) (le_of_lt hR) (hP0 i) (hP1 i)
  have ht : ∀ i j, extTangentLen (O' i) (O' j) (r i) (r j) =
      (dist (P i) (P j) / R) * Real.sqrt ((R + r i) * (R + r j)) := fun i j =>
    tangent_chord_formula_external O (P i) (P j) (O' i) (O' j) hR (hr i) (hr j)
      (hP i) (hP j) (hO' i) (hO' j)
  rw [ht 0 1, ht 2 3, ht 1 2, ht 0 3, ht 0 2, ht 1 3]
  have hnn : ∀ i, 0 ≤ R + r i := fun i => add_nonneg (le_of_lt hR) (hr i)
  have hsqrt0123 : Real.sqrt ((R + r 0) * (R + r 1)) * Real.sqrt ((R + r 2) * (R + r 3)) =
      Real.sqrt (((R + r 0) * (R + r 1)) * ((R + r 2) * (R + r 3))) :=
    (Real.sqrt_mul (mul_nonneg (hnn 0) (hnn 1)) _).symm
  have hsqrt1203 : Real.sqrt ((R + r 1) * (R + r 2)) * Real.sqrt ((R + r 0) * (R + r 3)) =
      Real.sqrt (((R + r 0) * (R + r 1)) * ((R + r 2) * (R + r 3))) := by
    rw [← Real.sqrt_mul (mul_nonneg (hnn 1) (hnn 2))]
    congr 1; ring
  have hsqrt0213 : Real.sqrt ((R + r 0) * (R + r 2)) * Real.sqrt ((R + r 1) * (R + r 3)) =
      Real.sqrt (((R + r 0) * (R + r 1)) * ((R + r 2) * (R + r 3))) := by
    rw [← Real.sqrt_mul (mul_nonneg (hnn 0) (hnn 2))]
    congr 1; ring
  have hptol := ptolemy_cyclic O P (le_of_lt hR) θ h01 h12 h23 h30 hP0 hP1
  set S := Real.sqrt (((R + r 0) * (R + r 1)) * ((R + r 2) * (R + r 3)))
  calc
    (dist (P 0) (P 1) / R) * Real.sqrt ((R + r 0) * (R + r 1)) *
        ((dist (P 2) (P 3) / R) * Real.sqrt ((R + r 2) * (R + r 3))) +
      (dist (P 1) (P 2) / R) * Real.sqrt ((R + r 1) * (R + r 2)) *
        ((dist (P 0) (P 3) / R) * Real.sqrt ((R + r 0) * (R + r 3)))
        = (dist (P 0) (P 1) * dist (P 2) (P 3) + dist (P 1) (P 2) * dist (P 0) (P 3)) *
            (S / R ^ 2) := by
          rw [mul_mul_mul_comm, hsqrt0123, mul_mul_mul_comm, hsqrt1203]
          ring
    _ = (dist (P 0) (P 2) * dist (P 1) (P 3)) * (S / R ^ 2) := by rw [hptol]
    _ = (dist (P 0) (P 2) / R) * Real.sqrt ((R + r 0) * (R + r 2)) *
          ((dist (P 1) (P 3) / R) * Real.sqrt ((R + r 1) * (R + r 3))) := by
          rw [mul_mul_mul_comm, hsqrt0213]
          ring

/-- **Ptolemy's theorem as a specialization of Casey's theorem**: setting all four radii to `0`
in `caseys_theorem_internal` recovers `|P₀P₁| |P₂P₃| + |P₁P₂| |P₀P₃| = |P₀P₂| |P₁P₃|`. -/
public theorem ptolemy_from_casey (O : EuclideanSpace ℝ (Fin 2))
    (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) (θ : Fin 4 → ℝ)
    (h01 : θ 0 ≤ θ 1) (h12 : θ 1 ≤ θ 2) (h23 : θ 2 ≤ θ 3) (h30 : θ 3 ≤ θ 0 + 2 * Real.pi)
    (hP0 : ∀ i, P i 0 = O 0 + R * Real.cos (θ i))
    (hP1 : ∀ i, P i 1 = O 1 + R * Real.sin (θ i)) :
    dist (P 0) (P 1) * dist (P 2) (P 3) + dist (P 1) (P 2) * dist (P 0) (P 3) =
      dist (P 0) (P 2) * dist (P 1) (P 3) := by
  have hcasey := caseys_theorem_internal O P P (fun _ => 0) hR (fun _ => le_of_lt hR)
    θ h01 h12 h23 h30 hP0 hP1 (fun i => by
      simp [div_self (ne_of_gt hR)])
  have htan : ∀ i j, extTangentLen (P i) (P j) 0 0 = dist (P i) (P j) := fun i j => by
    simp [extTangentLen, Real.sqrt_sq dist_nonneg]
  simpa only [htan] using hcasey

end

end CaseysTheorem
