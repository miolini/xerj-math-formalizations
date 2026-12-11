module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Casey's Theorem (Generalized Ptolemy Theorem)

This file formalizes **Casey's theorem** (the generalization of Ptolemy's theorem to four
circles tangent to a given circle `Γ`) in any real inner product space, in `ℂ`, and in
`EuclideanSpace ℝ (Fin 2)`:

* `Casey.externalTangentLength`: the common external tangent length
  `√(dist c₁ c₂ ^ 2 - (r₁ - r₂) ^ 2)` of two circles.
* `Casey.tangent_chord_internal` / `Casey.tangent_chord_external`:
  the tangent–chord formula `t_{ij} = (dist P_i P_j / R) * √((R ∓ r_i) * (R ∓ r_j))` in any real
  inner product space.
* `Casey.casey_internal` / `Casey.casey_external`:
  Casey's theorem `t₁₂ * t₃₄ + t₂₃ * t₄₁ = t₁₃ * t₂₄` from Ptolemy's relation in any real inner
  product space (covering both `ℂ` and `EuclideanSpace ℝ (Fin 2)`).
* `Casey.ptolemy_of_casey`: Ptolemy's theorem recovered as the `r_i = 0` specialization of Casey's
  theorem.
* `Casey.casey_complex_internal`, `Casey.casey_complex_external`, `Casey.ptolemy_complex`:
  full cyclic-order statements in `ℂ` for four points `O + R * exp (I * θ_k)` with
  `θ₁ ≤ θ₂ ≤ θ₃ ≤ θ₄ ≤ θ₁ + 2 * π`.
* `Casey.casey_euclidean2_internal`, `Casey.casey_euclidean2_external`,
  `Casey.ptolemy_euclidean2`: full cyclic-order statements in `EuclideanSpace ℝ (Fin 2)`.
-/

namespace Casey

private lemma sin_ptolemy (θ₁ θ₂ θ₃ θ₄ : ℝ) :
    Real.sin ((θ₂ - θ₁) / 2) * Real.sin ((θ₄ - θ₃) / 2) +
      Real.sin ((θ₃ - θ₂) / 2) * Real.sin ((θ₄ - θ₁) / 2) =
      Real.sin ((θ₃ - θ₁) / 2) * Real.sin ((θ₄ - θ₂) / 2) := by
  set a := (θ₂ - θ₁) / 2
  set b := (θ₃ - θ₂) / 2
  set c := (θ₄ - θ₃) / 2
  have hab : (θ₃ - θ₁) / 2 = a + b := by ring
  have hbc : (θ₄ - θ₂) / 2 = b + c := by ring
  have habc : (θ₄ - θ₁) / 2 = a + b + c := by ring
  rw [hab, hbc, habc, Real.sin_add, Real.sin_add, Real.sin_add, Real.cos_add]
  have hsc : Real.sin b ^ 2 + Real.cos b ^ 2 = 1 := Real.sin_sq_add_cos_sq b
  linear_combination -Real.sin a * Real.sin c * hsc

private lemma norm_sub_sq_scaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {R α β : ℝ} (hu : ‖u‖ = R) (hv : ‖v‖ = R) :
    ‖α • u - β • v‖ ^ 2 = (α - β) ^ 2 * R ^ 2 + α * β * ‖u - v‖ ^ 2 := by
  have h1 : ‖α • u - β • v‖ ^ 2 =
      ‖α • u‖ ^ 2 - 2 * inner ℝ (α • u) (β • v) + ‖β • v‖ ^ 2 :=
    norm_sub_sq_real (α • u) (β • v)
  have h2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 :=
    norm_sub_sq_real u v
  rw [h1, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    inner_smul_left, inner_smul_right, hu, hv, mul_pow, mul_pow, sq_abs, sq_abs]
  simp only [RCLike.conj_to_real]
  rw [hu, hv] at h2
  linear_combination -α * β * h2

private lemma dist_complex_circlePt (O : ℂ) {R θ₁ θ₂ : ℝ}
    (hR : 0 ≤ R) (h12 : θ₁ ≤ θ₂) (h21 : θ₂ ≤ θ₁ + 2 * Real.pi) :
    dist (O + (R : ℂ) * Complex.exp (Complex.I * θ₁))
         (O + (R : ℂ) * Complex.exp (Complex.I * θ₂)) =
      2 * R * Real.sin ((θ₂ - θ₁) / 2) := by
  have hsub : (O + (R : ℂ) * Complex.exp (Complex.I * θ₁)) -
      (O + (R : ℂ) * Complex.exp (Complex.I * θ₂)) =
      (R : ℂ) * (Complex.exp (Complex.I * θ₁) - Complex.exp (Complex.I * θ₂)) := by ring
  rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
  have hnorm_sq : ‖Complex.exp (Complex.I * θ₁) - Complex.exp (Complex.I * θ₂)‖ ^ 2 =
      (2 * Real.sin ((θ₂ - θ₁) / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, mul_comm Complex.I]
    have hcos_sub : Real.cos (θ₂ - θ₁) =
        Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁ := Real.cos_sub θ₂ θ₁
    have hcos_double : Real.cos (θ₂ - θ₁) = 1 - 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
      have := Real.cos_two_mul ((θ₂ - θ₁) / 2)
      have h2 : 2 * ((θ₂ - θ₁) / 2) = θ₂ - θ₁ := by ring
      rw [h2] at this
      linarith [Real.sin_sq_add_cos_sq ((θ₂ - θ₁) / 2)]
    linarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂, hcos_sub, hcos_double]
  have hsin_nonneg : 0 ≤ Real.sin ((θ₂ - θ₁) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hnorm_eq : ‖Complex.exp (Complex.I * θ₁) - Complex.exp (Complex.I * θ₂)‖ =
      2 * Real.sin ((θ₂ - θ₁) / 2) := by
    nlinarith [norm_nonneg (Complex.exp (Complex.I * θ₁) - Complex.exp (Complex.I * θ₂)),
      sq_nonneg (‖Complex.exp (Complex.I * θ₁) - Complex.exp (Complex.I * θ₂)‖ -
        2 * Real.sin ((θ₂ - θ₁) / 2))]
  rw [hnorm_eq]
  ring

public section

/-- The length of the common external tangent segment between two circles with centers `c₁, c₂`
and radii `r₁, r₂`. -/
noncomputable def externalTangentLength {E : Type*} [PseudoMetricSpace E]
    (c₁ c₂ : E) (r₁ r₂ : ℝ) : ℝ :=
  Real.sqrt (dist c₁ c₂ ^ 2 - (r₁ - r₂) ^ 2)

/-- The point at angle `θ` on the circle of center `O` and radius `R` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circlePt2 (O : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  O + R • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- **Tangent–chord formula (internally tangent circles)**:
If two circles of radii `r₁, r₂` (`0 ≤ r_i ≤ R`) are internally tangent to the circle of center `O`
and radius `R > 0` at `P₁, P₂`, so their centers are `c_i = O + ((R - r_i) / R) • (P_i - O)`, then
the common external tangent length is `(dist P₁ P₂ / R) * √((R - r₁) * (R - r₂))`. -/
theorem tangent_chord_internal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (O P₁ P₂ : E) {R r₁ r₂ : ℝ}
    (hR : 0 < R) (hP₁ : dist P₁ O = R) (hP₂ : dist P₂ O = R) :
    externalTangentLength
      (O + ((R - r₁) / R) • (P₁ - O)) (O + ((R - r₂) / R) • (P₂ - O)) r₁ r₂ =
      (dist P₁ P₂ / R) * Real.sqrt ((R - r₁) * (R - r₂)) := by
  unfold externalTangentLength
  have hsub : (O + ((R - r₁) / R) • (P₁ - O)) - (O + ((R - r₂) / R) • (P₂ - O)) =
      ((R - r₁) / R) • (P₁ - O) - ((R - r₂) / R) • (P₂ - O) := by abel
  rw [dist_eq_norm, hsub, norm_sub_sq_scaled (P₁ - O) (P₂ - O)
    (by simpa [dist_eq_norm] using hP₁) (by simpa [dist_eq_norm] using hP₂)]
  have hPsub : ‖(P₁ - O) - (P₂ - O)‖ = dist P₁ P₂ := by
    rw [sub_sub_sub_cancel_right, dist_eq_norm]
  rw [hPsub]
  have hRne : R ≠ 0 := ne_of_gt hR
  have halg : (((R - r₁) / R - (R - r₂) / R) ^ 2 * R ^ 2 +
      (R - r₁) / R * ((R - r₂) / R) * dist P₁ P₂ ^ 2) - (r₁ - r₂) ^ 2 =
      (dist P₁ P₂ / R) ^ 2 * ((R - r₁) * (R - r₂)) := by
    field_simp
    ring
  rw [halg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg dist_nonneg hR.le)]

/-- **Tangent–chord formula (externally tangent circles)**:
If two circles of radii `r₁, r₂` (`0 ≤ r_i`) are externally tangent to the circle of center `O`
and radius `R > 0` at `P₁, P₂`, so their centers are `c_i = O + ((R + r_i) / R) • (P_i - O)`, then
the common external tangent length is `(dist P₁ P₂ / R) * √((R + r₁) * (R + r₂))`. -/
theorem tangent_chord_external {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (O P₁ P₂ : E) {R r₁ r₂ : ℝ}
    (hR : 0 < R) (hP₁ : dist P₁ O = R) (hP₂ : dist P₂ O = R) :
    externalTangentLength
      (O + ((R + r₁) / R) • (P₁ - O)) (O + ((R + r₂) / R) • (P₂ - O)) r₁ r₂ =
      (dist P₁ P₂ / R) * Real.sqrt ((R + r₁) * (R + r₂)) := by
  unfold externalTangentLength
  have hsub : (O + ((R + r₁) / R) • (P₁ - O)) - (O + ((R + r₂) / R) • (P₂ - O)) =
      ((R + r₁) / R) • (P₁ - O) - ((R + r₂) / R) • (P₂ - O) := by abel
  rw [dist_eq_norm, hsub, norm_sub_sq_scaled (P₁ - O) (P₂ - O)
    (by simpa [dist_eq_norm] using hP₁) (by simpa [dist_eq_norm] using hP₂)]
  have hPsub : ‖(P₁ - O) - (P₂ - O)‖ = dist P₁ P₂ := by
    rw [sub_sub_sub_cancel_right, dist_eq_norm]
  rw [hPsub]
  have hRne : R ≠ 0 := ne_of_gt hR
  have halg : (((R + r₁) / R - (R + r₂) / R) ^ 2 * R ^ 2 +
      (R + r₁) / R * ((R + r₂) / R) * dist P₁ P₂ ^ 2) - (r₁ - r₂) ^ 2 =
      (dist P₁ P₂ / R) ^ 2 * ((R + r₁) * (R + r₂)) := by
    field_simp
    ring
  rw [halg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg dist_nonneg hR.le)]

/-- **Casey's theorem (internally tangent circles, general inner product space)**:
For four circles internally tangent to a circle `(O, R)` at four points `P₁, P₂, P₃, P₄`
satisfying Ptolemy's cyclic-order relation, the common external tangent lengths satisfy
`t₁₂ * t₃₄ + t₂₃ * t₄₁ = t₁₃ * t₂₄`. -/
theorem casey_internal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (O P₁ P₂ P₃ P₄ : E) {R r₁ r₂ r₃ r₄ : ℝ}
    (hR : 0 < R)
    (hP₁ : dist P₁ O = R) (hP₂ : dist P₂ O = R) (hP₃ : dist P₃ O = R) (hP₄ : dist P₄ O = R)
    (hr₁ : r₁ ≤ R) (hr₂ : r₂ ≤ R) (hr₃ : r₃ ≤ R) (hr₄ : r₄ ≤ R)
    (hptolemy : dist P₁ P₂ * dist P₃ P₄ + dist P₂ P₃ * dist P₄ P₁ = dist P₁ P₃ * dist P₂ P₄) :
    let c₁ := O + ((R - r₁) / R) • (P₁ - O)
    let c₂ := O + ((R - r₂) / R) • (P₂ - O)
    let c₃ := O + ((R - r₃) / R) • (P₃ - O)
    let c₄ := O + ((R - r₄) / R) • (P₄ - O)
    externalTangentLength c₁ c₂ r₁ r₂ * externalTangentLength c₃ c₄ r₃ r₄ +
      externalTangentLength c₂ c₃ r₂ r₃ * externalTangentLength c₄ c₁ r₄ r₁ =
      externalTangentLength c₁ c₃ r₁ r₃ * externalTangentLength c₂ c₄ r₂ r₄ := by
  dsimp only
  rw [tangent_chord_internal O P₁ P₂ hR hP₁ hP₂,
      tangent_chord_internal O P₃ P₄ hR hP₃ hP₄,
      tangent_chord_internal O P₂ P₃ hR hP₂ hP₃,
      tangent_chord_internal O P₄ P₁ hR hP₄ hP₁,
      tangent_chord_internal O P₁ P₃ hR hP₁ hP₃,
      tangent_chord_internal O P₂ P₄ hR hP₂ hP₄]
  have h1 : 0 ≤ R - r₁ := sub_nonneg.mpr hr₁
  have h2 : 0 ≤ R - r₂ := sub_nonneg.mpr hr₂
  have h3 : 0 ≤ R - r₃ := sub_nonneg.mpr hr₃
  have h4 : 0 ≤ R - r₄ := sub_nonneg.mpr hr₄
  rw [Real.sqrt_mul h1, Real.sqrt_mul h3, Real.sqrt_mul h2, Real.sqrt_mul h4,
      Real.sqrt_mul h1, Real.sqrt_mul h2]
  set s := Real.sqrt (R - r₁) * Real.sqrt (R - r₂) * Real.sqrt (R - r₃) * Real.sqrt (R - r₄)
  calc
    (dist P₁ P₂ / R) * (Real.sqrt (R - r₁) * Real.sqrt (R - r₂)) *
        ((dist P₃ P₄ / R) * (Real.sqrt (R - r₃) * Real.sqrt (R - r₄))) +
      (dist P₂ P₃ / R) * (Real.sqrt (R - r₂) * Real.sqrt (R - r₃)) *
        ((dist P₄ P₁ / R) * (Real.sqrt (R - r₄) * Real.sqrt (R - r₁)))
      = (dist P₁ P₂ * dist P₃ P₄ + dist P₂ P₃ * dist P₄ P₁) / R ^ 2 * s := by ring
    _ = (dist P₁ P₃ * dist P₂ P₄) / R ^ 2 * s := by rw [hptolemy]
    _ = (dist P₁ P₃ / R) * (Real.sqrt (R - r₁) * Real.sqrt (R - r₃)) *
          ((dist P₂ P₄ / R) * (Real.sqrt (R - r₂) * Real.sqrt (R - r₄))) := by ring

/-- **Casey's theorem (externally tangent circles, general inner product space)**:
For four circles externally tangent to a circle `(O, R)` at four points `P₁, P₂, P₃, P₄`
satisfying Ptolemy's cyclic-order relation, the common external tangent lengths satisfy
`t₁₂ * t₃₄ + t₂₃ * t₄₁ = t₁₃ * t₂₄`. -/
theorem casey_external {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (O P₁ P₂ P₃ P₄ : E) {R r₁ r₂ r₃ r₄ : ℝ}
    (hR : 0 < R)
    (hP₁ : dist P₁ O = R) (hP₂ : dist P₂ O = R) (hP₃ : dist P₃ O = R) (hP₄ : dist P₄ O = R)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃) (hr₄ : 0 ≤ r₄)
    (hptolemy : dist P₁ P₂ * dist P₃ P₄ + dist P₂ P₃ * dist P₄ P₁ = dist P₁ P₃ * dist P₂ P₄) :
    let c₁ := O + ((R + r₁) / R) • (P₁ - O)
    let c₂ := O + ((R + r₂) / R) • (P₂ - O)
    let c₃ := O + ((R + r₃) / R) • (P₃ - O)
    let c₄ := O + ((R + r₄) / R) • (P₄ - O)
    externalTangentLength c₁ c₂ r₁ r₂ * externalTangentLength c₃ c₄ r₃ r₄ +
      externalTangentLength c₂ c₃ r₂ r₃ * externalTangentLength c₄ c₁ r₄ r₁ =
      externalTangentLength c₁ c₃ r₁ r₃ * externalTangentLength c₂ c₄ r₂ r₄ := by
  dsimp only
  rw [tangent_chord_external O P₁ P₂ hR hP₁ hP₂,
      tangent_chord_external O P₃ P₄ hR hP₃ hP₄,
      tangent_chord_external O P₂ P₃ hR hP₂ hP₃,
      tangent_chord_external O P₄ P₁ hR hP₄ hP₁,
      tangent_chord_external O P₁ P₃ hR hP₁ hP₃,
      tangent_chord_external O P₂ P₄ hR hP₂ hP₄]
  have h1 : 0 ≤ R + r₁ := by linarith
  have h2 : 0 ≤ R + r₂ := by linarith
  have h3 : 0 ≤ R + r₃ := by linarith
  have h4 : 0 ≤ R + r₄ := by linarith
  rw [Real.sqrt_mul h1, Real.sqrt_mul h3, Real.sqrt_mul h2, Real.sqrt_mul h4,
      Real.sqrt_mul h1, Real.sqrt_mul h2]
  set s := Real.sqrt (R + r₁) * Real.sqrt (R + r₂) * Real.sqrt (R + r₃) * Real.sqrt (R + r₄)
  calc
    (dist P₁ P₂ / R) * (Real.sqrt (R + r₁) * Real.sqrt (R + r₂)) *
        ((dist P₃ P₄ / R) * (Real.sqrt (R + r₃) * Real.sqrt (R + r₄))) +
      (dist P₂ P₃ / R) * (Real.sqrt (R + r₂) * Real.sqrt (R + r₃)) *
        ((dist P₄ P₁ / R) * (Real.sqrt (R + r₄) * Real.sqrt (R + r₁)))
      = (dist P₁ P₂ * dist P₃ P₄ + dist P₂ P₃ * dist P₄ P₁) / R ^ 2 * s := by ring
    _ = (dist P₁ P₃ * dist P₂ P₄) / R ^ 2 * s := by rw [hptolemy]
    _ = (dist P₁ P₃ / R) * (Real.sqrt (R + r₁) * Real.sqrt (R + r₃)) *
          ((dist P₂ P₄ / R) * (Real.sqrt (R + r₂) * Real.sqrt (R + r₄))) := by ring

/-- **Ptolemy's theorem in `ℂ`** for four points in cyclic order on the circle `(O, R)`. -/
theorem ptolemy_complex (O : ℂ) {R θ₁ θ₂ θ₃ θ₄ : ℝ}
    (hR : 0 ≤ R) (h12 : θ₁ ≤ θ₂) (h23 : θ₂ ≤ θ₃) (h34 : θ₃ ≤ θ₄)
    (h41 : θ₄ ≤ θ₁ + 2 * Real.pi) :
    let P₁ := O + (R : ℂ) * Complex.exp (Complex.I * θ₁)
    let P₂ := O + (R : ℂ) * Complex.exp (Complex.I * θ₂)
    let P₃ := O + (R : ℂ) * Complex.exp (Complex.I * θ₃)
    let P₄ := O + (R : ℂ) * Complex.exp (Complex.I * θ₄)
    dist P₁ P₂ * dist P₃ P₄ + dist P₂ P₃ * dist P₄ P₁ = dist P₁ P₃ * dist P₂ P₄ := by
  dsimp only
  rw [dist_complex_circlePt O hR h12 (by linarith),
      dist_complex_circlePt O hR h34 (by linarith),
      dist_complex_circlePt O hR h23 (by linarith),
      dist_comm (O + (R : ℂ) * Complex.exp (Complex.I * θ₄)),
      dist_complex_circlePt O hR (by linarith) h41,
      dist_complex_circlePt O hR (by linarith) (by linarith),
      dist_complex_circlePt O hR (by linarith) (by linarith)]
  have h := sin_ptolemy θ₁ θ₂ θ₃ θ₄
  linear_combination 4 * R ^ 2 * h

/-- **Casey's theorem in `ℂ` (internally tangent circles)** for four circles internally tangent
to the circle `(O, R)` at four points in cyclic order `θ₁ ≤ θ₂ ≤ θ₃ ≤ θ₄ ≤ θ₁ + 2π`. -/
theorem casey_complex_internal (O : ℂ) {R θ₁ θ₂ θ₃ θ₄ r₁ r₂ r₃ r₄ : ℝ}
    (hR : 0 < R) (h12 : θ₁ ≤ θ₂) (h23 : θ₂ ≤ θ₃) (h34 : θ₃ ≤ θ₄)
    (h41 : θ₄ ≤ θ₁ + 2 * Real.pi)
    (hr₁ : r₁ ≤ R) (hr₂ : r₂ ≤ R) (hr₃ : r₃ ≤ R) (hr₄ : r₄ ≤ R) :
    let P₁ := O + (R : ℂ) * Complex.exp (Complex.I * θ₁)
    let P₂ := O + (R : ℂ) * Complex.exp (Complex.I * θ₂)
    let P₃ := O + (R : ℂ) * Complex.exp (Complex.I * θ₃)
    let P₄ := O + (R : ℂ) * Complex.exp (Complex.I * θ₄)
    let c₁ := O + ((R - r₁) / R) • (P₁ - O)
    let c₂ := O + ((R - r₂) / R) • (P₂ - O)
    let c₃ := O + ((R - r₃) / R) • (P₃ - O)
    let c₄ := O + ((R - r₄) / R) • (P₄ - O)
    externalTangentLength c₁ c₂ r₁ r₂ * externalTangentLength c₃ c₄ r₃ r₄ +
      externalTangentLength c₂ c₃ r₂ r₃ * externalTangentLength c₄ c₁ r₄ r₁ =
      externalTangentLength c₁ c₃ r₁ r₃ * externalTangentLength c₂ c₄ r₂ r₄ := by
  have hdist : ∀ θ : ℝ, dist (O + (R : ℂ) * Complex.exp (Complex.I * θ)) O = R := by
    intro θ
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact casey_internal O _ _ _ _ hR (hdist θ₁) (hdist θ₂) (hdist θ₃) (hdist θ₄)
    hr₁ hr₂ hr₃ hr₄ (ptolemy_complex O hR.le h12 h23 h34 h41)

/-- **Casey's theorem in `ℂ` (externally tangent circles)** for four circles externally tangent
to the circle `(O, R)` at four points in cyclic order `θ₁ ≤ θ₂ ≤ θ₃ ≤ θ₄ ≤ θ₁ + 2π`. -/
theorem casey_complex_external (O : ℂ) {R θ₁ θ₂ θ₃ θ₄ r₁ r₂ r₃ r₄ : ℝ}
    (hR : 0 < R) (h12 : θ₁ ≤ θ₂) (h23 : θ₂ ≤ θ₃) (h34 : θ₃ ≤ θ₄)
    (h41 : θ₄ ≤ θ₁ + 2 * Real.pi)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃) (hr₄ : 0 ≤ r₄) :
    let P₁ := O + (R : ℂ) * Complex.exp (Complex.I * θ₁)
    let P₂ := O + (R : ℂ) * Complex.exp (Complex.I * θ₂)
    let P₃ := O + (R : ℂ) * Complex.exp (Complex.I * θ₃)
    let P₄ := O + (R : ℂ) * Complex.exp (Complex.I * θ₄)
    let c₁ := O + ((R + r₁) / R) • (P₁ - O)
    let c₂ := O + ((R + r₂) / R) • (P₂ - O)
    let c₃ := O + ((R + r₃) / R) • (P₃ - O)
    let c₄ := O + ((R + r₄) / R) • (P₄ - O)
    externalTangentLength c₁ c₂ r₁ r₂ * externalTangentLength c₃ c₄ r₃ r₄ +
      externalTangentLength c₂ c₃ r₂ r₃ * externalTangentLength c₄ c₁ r₄ r₁ =
      externalTangentLength c₁ c₃ r₁ r₃ * externalTangentLength c₂ c₄ r₂ r₄ := by
  have hdist : ∀ θ : ℝ, dist (O + (R : ℂ) * Complex.exp (Complex.I * θ)) O = R := by
    intro θ
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact casey_external O _ _ _ _ hR (hdist θ₁) (hdist θ₂) (hdist θ₃) (hdist θ₄)
    hr₁ hr₂ hr₃ hr₄ (ptolemy_complex O hR.le h12 h23 h34 h41)

/-- **Ptolemy's theorem** recovered directly as the `r₁ = r₂ = r₃ = r₄ = 0` specialization of
`casey_complex_internal`. -/
theorem ptolemy_of_casey (O : ℂ) {R θ₁ θ₂ θ₃ θ₄ : ℝ}
    (hR : 0 < R) (h12 : θ₁ ≤ θ₂) (h23 : θ₂ ≤ θ₃) (h34 : θ₃ ≤ θ₄)
    (h41 : θ₄ ≤ θ₁ + 2 * Real.pi) :
    let P₁ := O + (R : ℂ) * Complex.exp (Complex.I * θ₁)
    let P₂ := O + (R : ℂ) * Complex.exp (Complex.I * θ₂)
    let P₃ := O + (R : ℂ) * Complex.exp (Complex.I * θ₃)
    let P₄ := O + (R : ℂ) * Complex.exp (Complex.I * θ₄)
    dist P₁ P₂ * dist P₃ P₄ + dist P₂ P₃ * dist P₄ P₁ = dist P₁ P₃ * dist P₂ P₄ := by
  have h := casey_complex_internal O hR h12 h23 h34 h41
    (r₁ := 0) (r₂ := 0) (r₃ := 0) (r₄ := 0) hR.le hR.le hR.le hR.le
  have hRne : R ≠ 0 := ne_of_gt hR
  simpa [externalTangentLength, div_self hRne, Real.sqrt_sq dist_nonneg] using h

private lemma dist_circlePt2 (O : EuclideanSpace ℝ (Fin 2)) {R θ₁ θ₂ : ℝ}
    (hR : 0 ≤ R) (h12 : θ₁ ≤ θ₂) (h21 : θ₂ ≤ θ₁ + 2 * Real.pi) :
    dist (circlePt2 O R θ₁) (circlePt2 O R θ₂) = 2 * R * Real.sin ((θ₂ - θ₁) / 2) := by
  have hsq : dist (circlePt2 O R θ₁) (circlePt2 O R θ₂) ^ 2 =
      (2 * R * Real.sin ((θ₂ - θ₁) / 2)) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two]
    simp only [circlePt2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.dist_eq, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcos_sub : Real.cos (θ₂ - θ₁) =
        Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁ := Real.cos_sub θ₂ θ₁
    have hcos_double : Real.cos (θ₂ - θ₁) = 1 - 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
      have := Real.cos_two_mul ((θ₂ - θ₁) / 2)
      have h2 : 2 * ((θ₂ - θ₁) / 2) = θ₂ - θ₁ := by ring
      rw [h2] at this
      linarith [Real.sin_sq_add_cos_sq ((θ₂ - θ₁) / 2)]
    have hsc1 := Real.sin_sq_add_cos_sq θ₁
    have hsc2 := Real.sin_sq_add_cos_sq θ₂
    have h1 : (O 0 + R * Real.cos θ₁ - (O 0 + R * Real.cos θ₂)) ^ 2 +
        (O 1 + R * Real.sin θ₁ - (O 1 + R * Real.sin θ₂)) ^ 2 =
        R ^ 2 * ((Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) + (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) -
          2 * (Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁)) := by ring
    rw [h1, ← hcos_sub, hcos_double]
    nlinarith [hsc1, hsc2]
  have hsin_nonneg : 0 ≤ Real.sin ((θ₂ - θ₁) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hrhs : 0 ≤ 2 * R * Real.sin ((θ₂ - θ₁) / 2) := by positivity
  nlinarith [dist_nonneg (x := circlePt2 O R θ₁) (y := circlePt2 O R θ₂),
    sq_nonneg (dist (circlePt2 O R θ₁) (circlePt2 O R θ₂) - 2 * R * Real.sin ((θ₂ - θ₁) / 2))]

private lemma dist_circlePt2_center (O : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    dist (circlePt2 O R θ) O = R := by
  have hsq : dist (circlePt2 O R θ) O ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two]
    simp only [circlePt2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.dist_eq, sq_abs,
      add_sub_cancel_left, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 =
        R ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    rw [h1, Real.sin_sq_add_cos_sq, mul_one]
  nlinarith [dist_nonneg (x := circlePt2 O R θ) (y := O),
    sq_nonneg (dist (circlePt2 O R θ) O - R)]

/-- **Ptolemy's theorem in `EuclideanSpace ℝ (Fin 2)`** for four points in cyclic order on the
circle `(O, R)`. -/
theorem ptolemy_euclidean2 (O : EuclideanSpace ℝ (Fin 2)) {R θ₁ θ₂ θ₃ θ₄ : ℝ}
    (hR : 0 ≤ R) (h12 : θ₁ ≤ θ₂) (h23 : θ₂ ≤ θ₃) (h34 : θ₃ ≤ θ₄)
    (h41 : θ₄ ≤ θ₁ + 2 * Real.pi) :
    dist (circlePt2 O R θ₁) (circlePt2 O R θ₂) * dist (circlePt2 O R θ₃) (circlePt2 O R θ₄) +
      dist (circlePt2 O R θ₂) (circlePt2 O R θ₃) * dist (circlePt2 O R θ₄) (circlePt2 O R θ₁) =
      dist (circlePt2 O R θ₁) (circlePt2 O R θ₃) * dist (circlePt2 O R θ₂) (circlePt2 O R θ₄) := by
  rw [dist_circlePt2 O hR h12 (by linarith),
      dist_circlePt2 O hR h34 (by linarith),
      dist_circlePt2 O hR h23 (by linarith),
      dist_comm (circlePt2 O R θ₄),
      dist_circlePt2 O hR (by linarith) h41,
      dist_circlePt2 O hR (by linarith) (by linarith),
      dist_circlePt2 O hR (by linarith) (by linarith)]
  have h := sin_ptolemy θ₁ θ₂ θ₃ θ₄
  linear_combination 4 * R ^ 2 * h

/-- **Casey's theorem in `EuclideanSpace ℝ (Fin 2)` (internally tangent circles)**. -/
theorem casey_euclidean2_internal (O : EuclideanSpace ℝ (Fin 2)) {R θ₁ θ₂ θ₃ θ₄ r₁ r₂ r₃ r₄ : ℝ}
    (hR : 0 < R) (h12 : θ₁ ≤ θ₂) (h23 : θ₂ ≤ θ₃) (h34 : θ₃ ≤ θ₄)
    (h41 : θ₄ ≤ θ₁ + 2 * Real.pi)
    (hr₁ : r₁ ≤ R) (hr₂ : r₂ ≤ R) (hr₃ : r₃ ≤ R) (hr₄ : r₄ ≤ R) :
    let P₁ := circlePt2 O R θ₁
    let P₂ := circlePt2 O R θ₂
    let P₃ := circlePt2 O R θ₃
    let P₄ := circlePt2 O R θ₄
    let c₁ := O + ((R - r₁) / R) • (P₁ - O)
    let c₂ := O + ((R - r₂) / R) • (P₂ - O)
    let c₃ := O + ((R - r₃) / R) • (P₃ - O)
    let c₄ := O + ((R - r₄) / R) • (P₄ - O)
    externalTangentLength c₁ c₂ r₁ r₂ * externalTangentLength c₃ c₄ r₃ r₄ +
      externalTangentLength c₂ c₃ r₂ r₃ * externalTangentLength c₄ c₁ r₄ r₁ =
      externalTangentLength c₁ c₃ r₁ r₃ * externalTangentLength c₂ c₄ r₂ r₄ :=
  casey_internal O _ _ _ _ hR
    (dist_circlePt2_center O hR.le θ₁) (dist_circlePt2_center O hR.le θ₂)
    (dist_circlePt2_center O hR.le θ₃) (dist_circlePt2_center O hR.le θ₄)
    hr₁ hr₂ hr₃ hr₄ (ptolemy_euclidean2 O hR.le h12 h23 h34 h41)

/-- **Casey's theorem in `EuclideanSpace ℝ (Fin 2)` (externally tangent circles)**. -/
theorem casey_euclidean2_external (O : EuclideanSpace ℝ (Fin 2)) {R θ₁ θ₂ θ₃ θ₄ r₁ r₂ r₃ r₄ : ℝ}
    (hR : 0 < R) (h12 : θ₁ ≤ θ₂) (h23 : θ₂ ≤ θ₃) (h34 : θ₃ ≤ θ₄)
    (h41 : θ₄ ≤ θ₁ + 2 * Real.pi)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃) (hr₄ : 0 ≤ r₄) :
    let P₁ := circlePt2 O R θ₁
    let P₂ := circlePt2 O R θ₂
    let P₃ := circlePt2 O R θ₃
    let P₄ := circlePt2 O R θ₄
    let c₁ := O + ((R + r₁) / R) • (P₁ - O)
    let c₂ := O + ((R + r₂) / R) • (P₂ - O)
    let c₃ := O + ((R + r₃) / R) • (P₃ - O)
    let c₄ := O + ((R + r₄) / R) • (P₄ - O)
    externalTangentLength c₁ c₂ r₁ r₂ * externalTangentLength c₃ c₄ r₃ r₄ +
      externalTangentLength c₂ c₃ r₂ r₃ * externalTangentLength c₄ c₁ r₄ r₁ =
      externalTangentLength c₁ c₃ r₁ r₃ * externalTangentLength c₂ c₄ r₂ r₄ :=
  casey_external O _ _ _ _ hR
    (dist_circlePt2_center O hR.le θ₁) (dist_circlePt2_center O hR.le θ₂)
    (dist_circlePt2_center O hR.le θ₃) (dist_circlePt2_center O hR.le θ₄)
    hr₁ hr₂ hr₃ hr₄ (ptolemy_euclidean2 O hR.le h12 h23 h34 h41)

end

end Casey
