module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic

/-!
# Feuerbach's Theorem (Xerj Math Q2190744)

This file formalizes Feuerbach's theorem (1822): in any non-degenerate triangle `ABC`,
the nine-point circle (with center `N` and radius `R / 2`) is:
1. Internally tangent to the incircle (center `I`, radius `r`): `dist N I = R / 2 - r`.
2. Externally tangent to all three excircles (centers `I_a, I_b, I_c`, radii `r_a, r_b, r_c`):
   `dist N I_a = R / 2 + r_a`, `dist N I_b = R / 2 + r_b`, `dist N I_c = R / 2 + r_c`.

We prove the theorems both in any real inner product space `E` (when the circumcenter `O`
lies in the plane of `A, B, C`, or given `a * b * c = 4 * R * K`) and unconditionally in
`EuclideanSpace ℝ (Fin 2)` and `ℂ`.
-/

public section

namespace Feuerbach

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Area of triangle `ABC` in a real inner product space, via the Gram determinant formula. -/
noncomputable def triangleArea (A B C : E) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 - (inner ℝ (B - A) (C - A)) ^ 2)

/-- Nine-point center of triangle `ABC` with circumcenter `O`:
the midpoint of `O` and the orthocenter `H = O + (A - O) + (B - O) + (C - O)`. -/
noncomputable def ninePointCenter (O A B C : E) : E :=
  O + (1 / 2 : ℝ) • ((A - O) + (B - O) + (C - O))

/-- Incenter of triangle `ABC`: barycentric combination `(a·A + b·B + c·C) / (a + b + c)`. -/
noncomputable def incenter (A B C : E) : E :=
  (dist B C + dist C A + dist A B)⁻¹ • (dist B C • A + dist C A • B + dist A B • C)

/-- `A`-excenter of triangle `ABC`: `(-a·A + b·B + c·C) / (-a + b + c)`. -/
noncomputable def excenterA (A B C : E) : E :=
  (-dist B C + dist C A + dist A B)⁻¹ • ((-dist B C) • A + dist C A • B + dist A B • C)

/-- `B`-excenter of triangle `ABC`: `(a·A - b·B + c·C) / (a - b + c)`. -/
noncomputable def excenterB (A B C : E) : E :=
  (dist B C - dist C A + dist A B)⁻¹ • (dist B C • A + (-dist C A) • B + dist A B • C)

/-- `C`-excenter of triangle `ABC`: `(a·A + b·B - c·C) / (a + b - c)`. -/
noncomputable def excenterC (A B C : E) : E :=
  (dist B C + dist C A - dist A B)⁻¹ • (dist B C • A + dist C A • B + (-dist A B) • C)

/-! ### Heron's formula and side-length positivity -/

lemma triangleArea_nonneg (A B C : E) : 0 ≤ triangleArea A B C := by
  unfold triangleArea
  positivity

/-- Heron's formula in squared form: `16 K² = (a + b + c)(-a + b + c)(a - b + c)(a + b - c)`. -/
theorem heron_sq (A B C : E) :
    16 * triangleArea A B C ^ 2 =
      (dist B C + dist C A + dist A B) *
      (-dist B C + dist C A + dist A B) *
      (dist B C - dist C A + dist A B) *
      (dist B C + dist C A - dist A B) := by
  have hcs : (inner ℝ (B - A) (C - A)) ^ 2 ≤ ‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 := by
    have h := abs_real_inner_le_norm (B - A) (C - A)
    have hsq : |inner ℝ (B - A) (C - A)| ^ 2 ≤ (‖B - A‖ * ‖C - A‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq
  have h1 : 16 * triangleArea A B C ^ 2 =
      4 * (‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 - (inner ℝ (B - A) (C - A)) ^ 2) := by
    unfold triangleArea
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hcs)]
    ring
  have hbc : ‖B - C‖ ^ 2 = ‖B - A‖ ^ 2 - 2 * inner ℝ (B - A) (C - A) + ‖C - A‖ ^ 2 := by
    have heq : B - C = (B - A) - (C - A) := by abel
    rw [heq, norm_sub_sq_real]
  have ha : dist B C = ‖B - C‖ := dist_eq_norm B C
  have hb : dist C A = ‖C - A‖ := dist_eq_norm C A
  have hc : dist A B = ‖B - A‖ := by rw [dist_comm, dist_eq_norm]
  rw [h1, ha, hb, hc]
  have hinner : 2 * inner ℝ (B - A) (C - A) = ‖B - A‖ ^ 2 + ‖C - A‖ ^ 2 - ‖B - C‖ ^ 2 := by
    linarith
  nlinarith

lemma triangleArea_cycle (A B C : E) : triangleArea B C A = triangleArea A B C := by
  have hsq : 16 * triangleArea B C A ^ 2 = 16 * triangleArea A B C ^ 2 := by
    rw [heron_sq, heron_sq]
    ring
  have h1 := triangleArea_nonneg B C A
  have h2 := triangleArea_nonneg A B C
  nlinarith

private lemma side_factors_pos {A B C : E} (hK : 0 < triangleArea A B C) :
    0 < dist B C + dist C A + dist A B ∧
    0 < -dist B C + dist C A + dist A B ∧
    0 < dist B C - dist C A + dist A B ∧
    0 < dist B C + dist C A - dist A B := by
  have hprod : 0 < (dist B C + dist C A + dist A B) *
      (-dist B C + dist C A + dist A B) *
      (dist B C - dist C A + dist A B) *
      (dist B C + dist C A - dist A B) := by
    rw [← heron_sq]; positivity
  have h1 : 0 ≤ dist B C + dist C A + dist A B := by
    linarith [dist_nonneg (x := B) (y := C), dist_nonneg (x := C) (y := A),
      dist_nonneg (x := A) (y := B)]
  have h2 : 0 ≤ -dist B C + dist C A + dist A B := by
    have := dist_triangle B A C; rw [dist_comm B A, dist_comm A C] at this; linarith
  have h3 : 0 ≤ dist B C - dist C A + dist A B := by
    have := dist_triangle C B A; rw [dist_comm C B, dist_comm B A] at this; linarith
  have h4 : 0 ≤ dist B C + dist C A - dist A B := by
    have := dist_triangle A C B; rw [dist_comm A C, dist_comm C B] at this; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h; push Not at h
    have : dist B C + dist C A + dist A B = 0 := le_antisymm h h1
    rw [this] at hprod; norm_num at hprod
  · by_contra h; push Not at h
    have : -dist B C + dist C A + dist A B = 0 := le_antisymm h h2
    rw [this] at hprod; norm_num at hprod
  · by_contra h; push Not at h
    have : dist B C - dist C A + dist A B = 0 := le_antisymm h h3
    rw [this] at hprod; norm_num at hprod
  · by_contra h; push Not at h
    have : dist B C + dist C A - dist A B = 0 := le_antisymm h h4
    rw [this] at hprod; norm_num at hprod

/-! ### Circumradius-area relation via the 3×3 Gram determinant -/

private lemma gram_det_eq {A B C O : E} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R) :
    let u := A - O
    let v := B - O
    let w := C - O
    4 * (‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2 +
      2 * inner ℝ u v * inner ℝ v w * inner ℝ w u -
      ‖u‖ ^ 2 * (inner ℝ v w) ^ 2 -
      ‖v‖ ^ 2 * (inner ℝ w u) ^ 2 -
      ‖w‖ ^ 2 * (inner ℝ u v) ^ 2) =
    R ^ 2 * (16 * triangleArea A B C ^ 2) - (dist B C * dist C A * dist A B) ^ 2 := by
  intro u v w
  have hu : ‖u‖ = R := by rw [← dist_eq_norm, dist_comm, hOA]
  have hv : ‖v‖ = R := by rw [← dist_eq_norm, dist_comm, hOB]
  have hw : ‖w‖ = R := by rw [← dist_eq_norm, dist_comm, hOC]
  have ha : dist B C ^ 2 = 2 * R ^ 2 - 2 * inner ℝ v w := by
    have : B - C = v - w := by simp [v, w]
    rw [dist_eq_norm, this, norm_sub_sq_real, hv, hw]; ring
  have hb : dist C A ^ 2 = 2 * R ^ 2 - 2 * inner ℝ w u := by
    have : C - A = w - u := by simp [w, u]
    rw [dist_eq_norm, this, norm_sub_sq_real, hw, hu]; ring
  have hc : dist A B ^ 2 = 2 * R ^ 2 - 2 * inner ℝ u v := by
    have : A - B = u - v := by simp [u, v]
    rw [dist_eq_norm, this, norm_sub_sq_real, hu, hv]; ring
  rw [heron_sq, hu, hv, hw]
  have h1 : (dist B C + dist C A + dist A B) * (-dist B C + dist C A + dist A B) *
      (dist B C - dist C A + dist A B) * (dist B C + dist C A - dist A B) =
      2 * dist B C ^ 2 * dist C A ^ 2 + 2 * dist C A ^ 2 * dist A B ^ 2 +
      2 * dist A B ^ 2 * dist B C ^ 2 -
      dist B C ^ 4 - dist C A ^ 4 - dist A B ^ 4 := by ring
  rw [h1]
  have hpow : (dist B C * dist C A * dist A B) ^ 2 =
      dist B C ^ 2 * dist C A ^ 2 * dist A B ^ 2 := by ring
  rw [hpow]
  have h4a : dist B C ^ 4 = (dist B C ^ 2) ^ 2 := by ring
  have h4b : dist C A ^ 4 = (dist C A ^ 2) ^ 2 := by ring
  have h4c : dist A B ^ 4 = (dist A B ^ 2) ^ 2 := by ring
  rw [h4a, h4b, h4c, ha, hb, hc]
  ring

/-- If the 3×3 Gram determinant of `A - O, B - O, C - O` vanishes, then `a * b * c = 4 * R * K`. -/
lemma circumradius_mul_area_of_gram_zero {A B C O : E} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hgram :
      ‖A - O‖ ^ 2 * ‖B - O‖ ^ 2 * ‖C - O‖ ^ 2 +
      2 * inner ℝ (A - O) (B - O) * inner ℝ (B - O) (C - O) * inner ℝ (C - O) (A - O) -
      ‖A - O‖ ^ 2 * (inner ℝ (B - O) (C - O)) ^ 2 -
      ‖B - O‖ ^ 2 * (inner ℝ (C - O) (A - O)) ^ 2 -
      ‖C - O‖ ^ 2 * (inner ℝ (A - O) (B - O)) ^ 2 = 0) :
    dist B C * dist C A * dist A B = 4 * R * triangleArea A B C := by
  have hsq := gram_det_eq hOA hOB hOC
  dsimp only at hsq
  rw [hgram, mul_zero] at hsq
  have hR : 0 ≤ R := hOA ▸ dist_nonneg
  have hK : 0 ≤ triangleArea A B C := triangleArea_nonneg A B C
  have habc : 0 ≤ dist B C * dist C A * dist A B := by positivity
  have h4RK : 0 ≤ 4 * R * triangleArea A B C := by positivity
  nlinarith [sq_nonneg (dist B C * dist C A * dist A B - 4 * R * triangleArea A B C)]

/-- When `O` lies in the affine plane of `A, B, C`, the circumradius satisfies `a b c = 4 R K`. -/
theorem circumradius_mul_area_of_coplanar {A B C O : E} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hcop : ∃ α β γ : ℝ, α + β + γ = 1 ∧ α • A + β • B + γ • C = O) :
    dist B C * dist C A * dist A B = 4 * R * triangleArea A B C := by
  apply circumradius_mul_area_of_gram_zero hOA hOB hOC
  rcases hcop with ⟨α, β, γ, hsum, hO⟩
  set u := A - O
  set v := B - O
  set w := C - O
  have hrel : α • u + β • v + γ • w = 0 := by
    have : α • (A - O) + β • (B - O) + γ • (C - O) =
        (α • A + β • B + γ • C) - (α + β + γ) • O := by
      simp [smul_sub, add_smul]; abel
    rw [this, hO, hsum, one_smul, sub_self]
  have h1 : α * ‖u‖ ^ 2 + β * inner ℝ u v + γ * inner ℝ w u = 0 := by
    have := congr_arg (inner ℝ u) hrel
    simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq,
      real_inner_comm w u] at this
    linarith
  have h2 : α * inner ℝ u v + β * ‖v‖ ^ 2 + γ * inner ℝ v w = 0 := by
    have := congr_arg (inner ℝ v) hrel
    simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq,
      real_inner_comm u v] at this
    linarith
  have h3 : α * inner ℝ w u + β * inner ℝ v w + γ * ‖w‖ ^ 2 = 0 := by
    have := congr_arg (inner ℝ w) hrel
    simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq,
      real_inner_comm v w] at this
    linarith
  have hne : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
    by_contra h; push Not at h; linarith
  rcases hne with hα | hβ | hγ
  · have : α * (‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2 +
        2 * inner ℝ u v * inner ℝ v w * inner ℝ w u -
        ‖u‖ ^ 2 * (inner ℝ v w) ^ 2 -
        ‖v‖ ^ 2 * (inner ℝ w u) ^ 2 -
        ‖w‖ ^ 2 * (inner ℝ u v) ^ 2) =
      (‖v‖ ^ 2 * ‖w‖ ^ 2 - (inner ℝ v w) ^ 2) * (α * ‖u‖ ^ 2 + β * inner ℝ u v + γ * inner ℝ w u) +
      (inner ℝ v w * inner ℝ w u - inner ℝ u v * ‖w‖ ^ 2) * (α * inner ℝ u v + β * ‖v‖ ^ 2 + γ * inner ℝ v w) +
      (inner ℝ u v * inner ℝ v w - ‖v‖ ^ 2 * inner ℝ w u) * (α * inner ℝ w u + β * inner ℝ v w + γ * ‖w‖ ^ 2) := by
      ring
    rw [h1, h2, h3] at this
    exact (mul_eq_zero.mp (by linarith)).resolve_left hα
  · have : β * (‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2 +
        2 * inner ℝ u v * inner ℝ v w * inner ℝ w u -
        ‖u‖ ^ 2 * (inner ℝ v w) ^ 2 -
        ‖v‖ ^ 2 * (inner ℝ w u) ^ 2 -
        ‖w‖ ^ 2 * (inner ℝ u v) ^ 2) =
      (inner ℝ v w * inner ℝ w u - inner ℝ u v * ‖w‖ ^ 2) * (α * ‖u‖ ^ 2 + β * inner ℝ u v + γ * inner ℝ w u) +
      (‖u‖ ^ 2 * ‖w‖ ^ 2 - (inner ℝ w u) ^ 2) * (α * inner ℝ u v + β * ‖v‖ ^ 2 + γ * inner ℝ v w) +
      (inner ℝ u v * inner ℝ w u - ‖u‖ ^ 2 * inner ℝ v w) * (α * inner ℝ w u + β * inner ℝ v w + γ * ‖w‖ ^ 2) := by
      ring
    rw [h1, h2, h3] at this
    exact (mul_eq_zero.mp (by linarith)).resolve_left hβ
  · have : γ * (‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2 +
        2 * inner ℝ u v * inner ℝ v w * inner ℝ w u -
        ‖u‖ ^ 2 * (inner ℝ v w) ^ 2 -
        ‖v‖ ^ 2 * (inner ℝ w u) ^ 2 -
        ‖w‖ ^ 2 * (inner ℝ u v) ^ 2) =
      (inner ℝ u v * inner ℝ v w - ‖v‖ ^ 2 * inner ℝ w u) * (α * ‖u‖ ^ 2 + β * inner ℝ u v + γ * inner ℝ w u) +
      (inner ℝ u v * inner ℝ w u - ‖u‖ ^ 2 * inner ℝ v w) * (α * inner ℝ u v + β * ‖v‖ ^ 2 + γ * inner ℝ v w) +
      (‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2) * (α * inner ℝ w u + β * inner ℝ v w + γ * ‖w‖ ^ 2) := by
      ring
    rw [h1, h2, h3] at this
    exact (mul_eq_zero.mp (by linarith)).resolve_left hγ

/-- In `EuclideanSpace ℝ (Fin 2)`, `a * b * c = 4 * R * K` holds unconditionally. -/
theorem circumradius_mul_area_euclidean2 {A B C O : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R) :
    dist B C * dist C A * dist A B = 4 * R * triangleArea A B C := by
  apply circumradius_mul_area_of_gram_zero hOA hOB hOC
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin 2), inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = x 0 * x 0 + x 1 * x 1 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, hinner]
  simp only [hnorm, hinner]
  ring

/-- In `ℂ`, `a * b * c = 4 * R * K` holds unconditionally. -/
theorem circumradius_mul_area_complex {A B C O : ℂ} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R) :
    dist B C * dist C A * dist A B = 4 * R * triangleArea A B C := by
  apply circumradius_mul_area_of_gram_zero hOA hOB hOC
  have hinner : ∀ x y : ℂ, inner ℝ x y = x.re * y.re + x.im * y.im := by
    intro x y
    rw [Complex.inner]
    simp [Complex.mul_re]
    ring
  have hnorm : ∀ x : ℂ, ‖x‖ ^ 2 = x.re * x.re + x.im * x.im := by
    intro x
    rw [← real_inner_self_eq_norm_sq, hinner]
  simp only [hnorm, hinner]
  ring

/-! ### Barycentric distance formulas from `O` and `N` -/

private lemma norm_lincomb_circumcenter_sq {A B C O : E} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (x y z : ℝ) :
    ‖x • (A - O) + y • (B - O) + z • (C - O)‖ ^ 2 =
      (x + y + z) ^ 2 * R ^ 2 -
        (y * z * dist B C ^ 2 + z * x * dist C A ^ 2 + x * y * dist A B ^ 2) := by
  set u := A - O
  set v := B - O
  set w := C - O
  have hu : ‖u‖ = R := by rw [← dist_eq_norm, dist_comm, hOA]
  have hv : ‖v‖ = R := by rw [← dist_eq_norm, dist_comm, hOB]
  have hw : ‖w‖ = R := by rw [← dist_eq_norm, dist_comm, hOC]
  have ha : dist B C ^ 2 = 2 * R ^ 2 - 2 * inner ℝ v w := by
    have : B - C = v - w := by simp [v, w]
    rw [dist_eq_norm, this, norm_sub_sq_real, hv, hw]; ring
  have hb : dist C A ^ 2 = 2 * R ^ 2 - 2 * inner ℝ w u := by
    have : C - A = w - u := by simp [w, u]
    rw [dist_eq_norm, this, norm_sub_sq_real, hw, hu]; ring
  have hc : dist A B ^ 2 = 2 * R ^ 2 - 2 * inner ℝ u v := by
    have : A - B = u - v := by simp [u, v]
    rw [dist_eq_norm, this, norm_sub_sq_real, hu, hv]; ring
  have hexp : ‖x • u + y • v + z • w‖ ^ 2 =
      x ^ 2 * ‖u‖ ^ 2 + y ^ 2 * ‖v‖ ^ 2 + z ^ 2 * ‖w‖ ^ 2 +
      2 * x * y * inner ℝ u v + 2 * y * z * inner ℝ v w + 2 * z * x * inner ℝ w u := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm v u,
      real_inner_comm w v, real_inner_comm u w]
    ring
  rw [hexp, hu, hv, hw, ha, hb, hc]
  ring

/-- Distance squared from the circumcenter `O` to any barycentric combination `α·A + β·B + γ·C`
(`α + β + γ = 1`). -/
theorem dist_circumcenter_barycentric_sq {A B C O : E} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    {α β γ : ℝ} (hsum : α + β + γ = 1) :
    dist O (α • A + β • B + γ • C) ^ 2 =
      R ^ 2 - (β * γ * dist B C ^ 2 + γ * α * dist C A ^ 2 + α * β * dist A B ^ 2) := by
  have heq : (α • A + β • B + γ • C) - O = α • (A - O) + β • (B - O) + γ • (C - O) := by
    have : α • (A - O) + β • (B - O) + γ • (C - O) =
        (α • A + β • B + γ • C) - (α + β + γ) • O := by
      simp [smul_sub, add_smul]; abel
    rw [this, hsum, one_smul]
  rw [dist_comm, dist_eq_norm, heq, norm_lincomb_circumcenter_sq hOA hOB hOC, hsum]
  ring

/-- Distance squared from the nine-point center `N` to any barycentric combination
`α·A + β·B + γ·C` (`α + β + γ = 1`). -/
theorem dist_ninePoint_barycentric_sq {A B C O : E} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    {α β γ : ℝ} (hsum : α + β + γ = 1) :
    dist (ninePointCenter O A B C) (α • A + β • B + γ • C) ^ 2 =
      R ^ 2 / 4 -
        ((1 / 2 - β) * (1 / 2 - γ) * dist B C ^ 2 +
         (1 / 2 - γ) * (1 / 2 - α) * dist C A ^ 2 +
         (1 / 2 - α) * (1 / 2 - β) * dist A B ^ 2) := by
  have heq : ninePointCenter O A B C - (α • A + β • B + γ • C) =
      (1 / 2 - α) • (A - O) + (1 / 2 - β) • (B - O) + (1 / 2 - γ) • (C - O) := by
    unfold ninePointCenter
    have hP : (α • A + β • B + γ • C) - O = α • (A - O) + β • (B - O) + γ • (C - O) := by
      have : α • (A - O) + β • (B - O) + γ • (C - O) =
          (α • A + β • B + γ • C) - (α + β + γ) • O := by
        simp [smul_sub, add_smul]; abel
      rw [this, hsum, one_smul]
    calc O + (1 / 2 : ℝ) • ((A - O) + (B - O) + (C - O)) - (α • A + β • B + γ • C)
        = (1 / 2 : ℝ) • ((A - O) + (B - O) + (C - O)) - ((α • A + β • B + γ • C) - O) := by abel
      _ = (1 / 2 : ℝ) • ((A - O) + (B - O) + (C - O)) -
            (α • (A - O) + β • (B - O) + γ • (C - O)) := by rw [hP]
      _ = (1 / 2 - α) • (A - O) + (1 / 2 - β) • (B - O) + (1 / 2 - γ) • (C - O) := by
            simp only [smul_add, sub_smul]; abel
  rw [dist_eq_norm, heq, norm_lincomb_circumcenter_sq hOA hOB hOC]
  have h1 : (1 / 2 - α) + (1 / 2 - β) + (1 / 2 - γ) = 1 / 2 := by linarith
  rw [h1]
  ring

/-! ### Euler's formula `OI² = R² - 2 R r` and Euler's inequality `2 r ≤ R` -/

/-- Euler's distance formula `dist O I ^ 2 = R ^ 2 - 2 * R * r`. -/
theorem dist_circumcenter_incenter_sq {A B C O : E} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hK : 0 < triangleArea A B C)
    (hcircum : dist B C * dist C A * dist A B = 4 * R * triangleArea A B C) :
    let s := (dist B C + dist C A + dist A B) / 2
    let r := triangleArea A B C / s
    dist O (incenter A B C) ^ 2 = R ^ 2 - 2 * R * r := by
  intro s r
  obtain ⟨hp, _, _, _⟩ := side_factors_pos hK
  set a := dist B C
  set b := dist C A
  set c := dist A B
  set d := a + b + c
  have hd : d ≠ 0 := ne_of_gt hp
  have hI : incenter A B C = (a / d) • A + (b / d) • B + (c / d) • C := by
    unfold incenter
    simp only [smul_add, smul_smul, div_eq_inv_mul]
    rfl
  have hsum : a / d + b / d + c / d = 1 := by
    field_simp [hd]; ring
  rw [hI, dist_circumcenter_barycentric_sq hOA hOB hOC hsum]
  have hs : s = d / 2 := rfl
  have hr : r = 2 * triangleArea A B C / d := by
    change triangleArea A B C / (d / 2) = 2 * triangleArea A B C / d
    field_simp [hd]
  rw [hr]
  field_simp [hd]
  nlinarith [hcircum]

/-- Euler's inequality `2 * r ≤ R`. -/
theorem two_mul_inradius_le_circumradius {A B C O : E} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hK : 0 < triangleArea A B C)
    (hcircum : dist B C * dist C A * dist A B = 4 * R * triangleArea A B C) :
    let s := (dist B C + dist C A + dist A B) / 2
    let r := triangleArea A B C / s
    2 * r ≤ R := by
  intro s r
  obtain ⟨_, h2, h3, h4⟩ := side_factors_pos hK
  have ha : 0 < dist B C := by linarith
  have hb : 0 < dist C A := by linarith
  have hc : 0 < dist A B := by linarith
  have hR : 0 < R := by
    have : 0 < 4 * R * triangleArea A B C := by rw [← hcircum]; positivity
    nlinarith
  have hsq : 0 ≤ R ^ 2 - 2 * R * r := by
    rw [← dist_circumcenter_incenter_sq hOA hOB hOC hK hcircum]
    exact sq_nonneg _
  nlinarith

/-! ### Feuerbach's theorem in any real inner product space -/

/-- **Feuerbach's theorem (incircle tangency, squared form)**: `dist N I ^ 2 = (R / 2 - r) ^ 2`. -/
theorem feuerbach_incircle_sq {A B C O : E} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hK : 0 < triangleArea A B C)
    (hcircum : dist B C * dist C A * dist A B = 4 * R * triangleArea A B C) :
    let s := (dist B C + dist C A + dist A B) / 2
    let r := triangleArea A B C / s
    dist (ninePointCenter O A B C) (incenter A B C) ^ 2 = (R / 2 - r) ^ 2 := by
  intro s r
  obtain ⟨hp, _, _, _⟩ := side_factors_pos hK
  set a := dist B C
  set b := dist C A
  set c := dist A B
  set d := a + b + c
  have hd : d ≠ 0 := ne_of_gt hp
  have hI : incenter A B C = (a / d) • A + (b / d) • B + (c / d) • C := by
    unfold incenter
    simp only [smul_add, smul_smul, div_eq_inv_mul]
    rfl
  have hsum : a / d + b / d + c / d = 1 := by
    field_simp [hd]; ring
  rw [hI, dist_ninePoint_barycentric_sq hOA hOB hOC hsum]
  have hr : r = 2 * triangleArea A B C / d := by
    change triangleArea A B C / (d / 2) = 2 * triangleArea A B C / d
    field_simp [hd]
  rw [hr]
  have hheron := heron_sq A B C
  change 16 * triangleArea A B C ^ 2 = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)
    at hheron
  have hcirc : a * b * c = 4 * R * triangleArea A B C := hcircum
  have halg :
      (d - 2 * b) * (d - 2 * c) * a ^ 2 +
      (d - 2 * c) * (d - 2 * a) * b ^ 2 +
      (d - 2 * a) * (d - 2 * b) * c ^ 2 =
      2 * d * a * b * c - (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
    dsimp only [d]; ring
  have hsub :
      (1 / 2 - b / d) * (1 / 2 - c / d) * a ^ 2 +
      (1 / 2 - c / d) * (1 / 2 - a / d) * b ^ 2 +
      (1 / 2 - a / d) * (1 / 2 - b / d) * c ^ 2 =
      R * (2 * triangleArea A B C / d) - (2 * triangleArea A B C / d) ^ 2 := by
    field_simp [hd]
    nlinarith [halg, hheron, hcirc]
  rw [hsub]
  ring

/-- **Feuerbach's theorem (incircle tangency)**:
the nine-point circle `(N, R / 2)` is internally tangent to the incircle `(I, r)`,
i.e., `dist N I = R / 2 - r`. -/
theorem feuerbach_incircle {A B C O : E} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hK : 0 < triangleArea A B C)
    (hcircum : dist B C * dist C A * dist A B = 4 * R * triangleArea A B C) :
    let s := (dist B C + dist C A + dist A B) / 2
    let r := triangleArea A B C / s
    dist (ninePointCenter O A B C) (incenter A B C) = R / 2 - r := by
  intro s r
  have hsq := feuerbach_incircle_sq hOA hOB hOC hK hcircum
  have hle := two_mul_inradius_le_circumradius hOA hOB hOC hK hcircum
  have h1 : 0 ≤ dist (ninePointCenter O A B C) (incenter A B C) := dist_nonneg
  have h2 : 0 ≤ R / 2 - r := by dsimp only [r, s] at hle ⊢; linarith
  dsimp only [r, s] at hsq h2 ⊢
  nlinarith

/-- **Feuerbach's theorem (`A`-excircle tangency, squared form)**:
`dist N I_a ^ 2 = (R / 2 + r_a) ^ 2`. -/
theorem feuerbach_excircleA_sq {A B C O : E} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hK : 0 < triangleArea A B C)
    (hcircum : dist B C * dist C A * dist A B = 4 * R * triangleArea A B C) :
    let s := (dist B C + dist C A + dist A B) / 2
    let r_a := triangleArea A B C / (s - dist B C)
    dist (ninePointCenter O A B C) (excenterA A B C) ^ 2 = (R / 2 + r_a) ^ 2 := by
  intro s r_a
  obtain ⟨_, hp, _, _⟩ := side_factors_pos hK
  set a := dist B C
  set b := dist C A
  set c := dist A B
  set d := -a + b + c
  have hd : d ≠ 0 := ne_of_gt hp
  have hIa : excenterA A B C = ((-a) / d) • A + (b / d) • B + (c / d) • C := by
    unfold excenterA
    simp only [smul_add, smul_smul, div_eq_inv_mul]
    rfl
  have hsum : (-a) / d + b / d + c / d = 1 := by
    field_simp [hd]; ring
  rw [hIa, dist_ninePoint_barycentric_sq hOA hOB hOC hsum]
  have hra : r_a = 2 * triangleArea A B C / d := by
    dsimp only [r_a, s, d]
    have hsd : (a + b + c) / 2 - a = (-a + b + c) / 2 := by ring
    rw [hsd]
    field_simp [hd]
  rw [hra]
  have hheron := heron_sq A B C
  change 16 * triangleArea A B C ^ 2 = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)
    at hheron
  have hcirc : a * b * c = 4 * R * triangleArea A B C := hcircum
  have halg :
      (d - 2 * b) * (d - 2 * c) * a ^ 2 +
      (d - 2 * c) * (d + 2 * a) * b ^ 2 +
      (d + 2 * a) * (d - 2 * b) * c ^ 2 =
      -2 * d * a * b * c - (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
    dsimp only [d]; ring
  have hsub :
      (1 / 2 - b / d) * (1 / 2 - c / d) * a ^ 2 +
      (1 / 2 - c / d) * (1 / 2 - (-a) / d) * b ^ 2 +
      (1 / 2 - (-a) / d) * (1 / 2 - b / d) * c ^ 2 =
      -(R * (2 * triangleArea A B C / d)) - (2 * triangleArea A B C / d) ^ 2 := by
    field_simp [hd]
    nlinarith [halg, hheron, hcirc]
  rw [hsub]
  ring

/-- **Feuerbach's theorem (`A`-excircle tangency)**:
the nine-point circle `(N, R / 2)` is externally tangent to the `A`-excircle `(I_a, r_a)`,
i.e., `dist N I_a = R / 2 + r_a`. -/
theorem feuerbach_excircleA {A B C O : E} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hK : 0 < triangleArea A B C)
    (hcircum : dist B C * dist C A * dist A B = 4 * R * triangleArea A B C) :
    let s := (dist B C + dist C A + dist A B) / 2
    let r_a := triangleArea A B C / (s - dist B C)
    dist (ninePointCenter O A B C) (excenterA A B C) = R / 2 + r_a := by
  intro s r_a
  have hsq := feuerbach_excircleA_sq hOA hOB hOC hK hcircum
  obtain ⟨_, hp, _, _⟩ := side_factors_pos hK
  have hR : 0 ≤ R := hOA ▸ dist_nonneg
  have hra : 0 ≤ r_a := by
    dsimp only [r_a, s]
    have : 0 < (dist B C + dist C A + dist A B) / 2 - dist B C := by linarith
    positivity
  have h1 : 0 ≤ dist (ninePointCenter O A B C) (excenterA A B C) := dist_nonneg
  have h2 : 0 ≤ R / 2 + r_a := by linarith
  nlinarith

/-- **Feuerbach's theorem (`B`-excircle tangency)**: `dist N I_b = R / 2 + r_b`. -/
theorem feuerbach_excircleB {A B C O : E} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hK : 0 < triangleArea A B C)
    (hcircum : dist B C * dist C A * dist A B = 4 * R * triangleArea A B C) :
    let s := (dist B C + dist C A + dist A B) / 2
    let r_b := triangleArea A B C / (s - dist C A)
    dist (ninePointCenter O A B C) (excenterB A B C) = R / 2 + r_b := by
  have hK' : 0 < triangleArea B C A := by rwa [triangleArea_cycle]
  have hcirc' : dist C A * dist A B * dist B C = 4 * R * triangleArea B C A := by
    rw [triangleArea_cycle]; linarith
  have h := feuerbach_excircleA hOB hOC hOA hK' hcirc'
  have hN : ninePointCenter O B C A = ninePointCenter O A B C := by
    unfold ninePointCenter; congr 1; congr 1; abel
  have hIb : excenterA B C A = excenterB A B C := by
    unfold excenterA excenterB
    have h1 : -dist C A + dist A B + dist B C = dist B C - dist C A + dist A B := by ring
    rw [h1]
    congr 1
    abel
  have hs : (dist C A + dist A B + dist B C) / 2 = (dist B C + dist C A + dist A B) / 2 := by ring
  dsimp only at h ⊢
  rwa [hN, hIb, triangleArea_cycle, hs] at h

/-- **Feuerbach's theorem (`C`-excircle tangency)**: `dist N I_c = R / 2 + r_c`. -/
theorem feuerbach_excircleC {A B C O : E} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hK : 0 < triangleArea A B C)
    (hcircum : dist B C * dist C A * dist A B = 4 * R * triangleArea A B C) :
    let s := (dist B C + dist C A + dist A B) / 2
    let r_c := triangleArea A B C / (s - dist A B)
    dist (ninePointCenter O A B C) (excenterC A B C) = R / 2 + r_c := by
  have hK' : 0 < triangleArea C A B := by rwa [triangleArea_cycle, triangleArea_cycle]
  have hcirc' : dist A B * dist B C * dist C A = 4 * R * triangleArea C A B := by
    rw [triangleArea_cycle, triangleArea_cycle]; linarith
  have h := feuerbach_excircleA hOC hOA hOB hK' hcirc'
  have hN : ninePointCenter O C A B = ninePointCenter O A B C := by
    unfold ninePointCenter; congr 1; congr 1; abel
  have hIc : excenterA C A B = excenterC A B C := by
    unfold excenterA excenterC
    have h1 : -dist A B + dist B C + dist C A = dist B C + dist C A - dist A B := by ring
    rw [h1]
    congr 1
    abel
  have hs : (dist A B + dist B C + dist C A) / 2 = (dist B C + dist C A + dist A B) / 2 := by ring
  dsimp only at h ⊢
  rwa [hN, hIc, triangleArea_cycle, triangleArea_cycle, hs] at h

/-! ### Specializations to `EuclideanSpace ℝ (Fin 2)` and `ℂ` -/

/-- **Feuerbach's theorem in `EuclideanSpace ℝ (Fin 2)`** (all four tangencies:
internal tangency with the incircle and external tangency with all three excircles). -/
theorem feuerbach_euclidean2 {A B C O : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hK : 0 < triangleArea A B C) :
    let s := (dist B C + dist C A + dist A B) / 2
    let r := triangleArea A B C / s
    let r_a := triangleArea A B C / (s - dist B C)
    let r_b := triangleArea A B C / (s - dist C A)
    let r_c := triangleArea A B C / (s - dist A B)
    dist (ninePointCenter O A B C) (incenter A B C) = R / 2 - r ∧
    dist (ninePointCenter O A B C) (excenterA A B C) = R / 2 + r_a ∧
    dist (ninePointCenter O A B C) (excenterB A B C) = R / 2 + r_b ∧
    dist (ninePointCenter O A B C) (excenterC A B C) = R / 2 + r_c := by
  have hcirc := circumradius_mul_area_euclidean2 hOA hOB hOC
  exact ⟨feuerbach_incircle hOA hOB hOC hK hcirc,
    feuerbach_excircleA hOA hOB hOC hK hcirc,
    feuerbach_excircleB hOA hOB hOC hK hcirc,
    feuerbach_excircleC hOA hOB hOC hK hcirc⟩

/-- **Feuerbach's theorem in `ℂ`** (all four tangencies:
internal tangency with the incircle and external tangency with all three excircles). -/
theorem feuerbach_complex {A B C O : ℂ} {R : ℝ}
    (hOA : dist O A = R) (hOB : dist O B = R) (hOC : dist O C = R)
    (hK : 0 < triangleArea A B C) :
    let s := (dist B C + dist C A + dist A B) / 2
    let r := triangleArea A B C / s
    let r_a := triangleArea A B C / (s - dist B C)
    let r_b := triangleArea A B C / (s - dist C A)
    let r_c := triangleArea A B C / (s - dist A B)
    dist (ninePointCenter O A B C) (incenter A B C) = R / 2 - r ∧
    dist (ninePointCenter O A B C) (excenterA A B C) = R / 2 + r_a ∧
    dist (ninePointCenter O A B C) (excenterB A B C) = R / 2 + r_b ∧
    dist (ninePointCenter O A B C) (excenterC A B C) = R / 2 + r_c := by
  have hcirc := circumradius_mul_area_complex hOA hOB hOC
  exact ⟨feuerbach_incircle hOA hOB hOC hK hcirc,
    feuerbach_excircleA hOA hOB hOC hK hcirc,
    feuerbach_excircleB hOA hOB hOC hK hcirc,
    feuerbach_excircleC hOA hOB hOC hK hcirc⟩

end Feuerbach

end
