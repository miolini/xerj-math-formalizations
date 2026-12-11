module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dandelin's theorem (Dandelin spheres)

This file proves Dandelin's theorem (`Q676413` in the Xerj Math observatory / Mathlib 1000+ list)
in 3D Euclidean space `EuclideanSpace ℝ (Fin 3)` via Dandelin spheres:

* `Dandelin.equal_tangent_dist`: **Equal tangent lemma** — any two tangent segments from a point
  `P` to a sphere `S(C, R)` have equal length (`dist P T₁ = dist P T₂`).
* `Dandelin.dandelin_ellipse`: **Dandelin's theorem (ellipse case)** — for a right circular cone
  of half-aperture `α ∈ (0, π/2)` and a cutting plane `x sin β + z cos β = h` (`h > 0`,
  `0 ≤ β < π/2 - α`), there exist two Dandelin spheres tangent to the cone and to the plane at
  foci `F₁, F₂` in the plane such that for every point `P` on the conic section,
  `dist P F₁ + dist P F₂` is a positive constant independent of `P`.
* `Dandelin.dandelin_hyperbola`: **Dandelin's theorem (hyperbola case)** — for
  `π/2 - α < β ≤ π/2`, there exist two Dandelin spheres (one in each nappe) tangent to the cone
  and to the plane at foci `F₁, F₂` such that for every point `P` on the double-cone section,
  `|dist P F₁ - dist P F₂|` is a positive constant independent of `P`.
* `Dandelin.dandelin_parabola`: **Dandelin's theorem (parabola case)** — for `β = π/2 - α`, there
  exists a Dandelin sphere tangent to the cone and to the plane at focus `F` such that for every
  point `P` on the section, `dist P F` equals the distance in the cutting plane from `P` to the
  directrix line `z = z₀ cos² α`.
-/

namespace Dandelin

abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def mkE3 (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

@[simp] private lemma mkE3_0 (x y z : ℝ) : (mkE3 x y z) 0 = x := rfl
@[simp] private lemma mkE3_1 (x y z : ℝ) : (mkE3 x y z) 1 = y := rfl
@[simp] private lemma mkE3_2 (x y z : ℝ) : (mkE3 x y z) 2 = z := rfl

private lemma norm_sq_e3 (P : E3) : ‖P‖ ^ 2 = P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_e3 (P Q : E3) : inner ℝ P Q = P 0 * Q 0 + P 1 * Q 1 + P 2 * Q 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mul_comm]

private lemma dist_sq_e3 (P Q : E3) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 + (P 2 - Q 2) ^ 2 := by
  rw [dist_eq_norm, norm_sq_e3]
  simp

private lemma norm_of_on_cone {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) {P : E3}
    (hcone : P 0 ^ 2 + P 1 ^ 2 = (P 2 * Real.tan α) ^ 2) :
    ‖P‖ = |P 2| / Real.cos α := by
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα2⟩
  have hsq : ‖P‖ ^ 2 = (|P 2| / Real.cos α) ^ 2 := by
    rw [norm_sq_e3, hcone, Real.tan_eq_sin_div_cos, div_pow, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq α
    field_simp [hc.ne']
    nlinarith
  have h1 : 0 ≤ ‖P‖ := norm_nonneg P
  have h2 : 0 ≤ |P 2| / Real.cos α := by positivity
  nlinarith

private lemma abs_x_le_of_on_cone {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) {P : E3}
    (hcone : P 0 ^ 2 + P 1 ^ 2 = (P 2 * Real.tan α) ^ 2) :
    |P 0| ≤ ‖P‖ * Real.sin α := by
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα2⟩
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  rw [norm_of_on_cone hα0 hα2 hcone]
  have hsq : |P 0| ^ 2 ≤ (|P 2| / Real.cos α * Real.sin α) ^ 2 := by
    rw [sq_abs]
    have hle : P 0 ^ 2 ≤ P 0 ^ 2 + P 1 ^ 2 := by nlinarith [sq_nonneg (P 1)]
    rw [hcone, Real.tan_eq_sin_div_cos] at hle
    have heq : (P 2 * (Real.sin α / Real.cos α)) ^ 2 = (|P 2| / Real.cos α * Real.sin α) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, div_pow, sq_abs]; ring
    linarith
  have hnn : 0 ≤ |P 2| / Real.cos α * Real.sin α := by positivity
  nlinarith [abs_nonneg (P 0)]

/-- For a sphere centered at `(0, 0, z₀)` of radius `|z₀| * sin α` inscribed in the cone of
half-aperture `α`, and any nonzero point `P` on the cone, there is a tangency point `T` on the
generator through `P` with `dist T C = |z₀| * sin α`, `inner ℝ (T - C) (P - T) = 0`, and
`dist P T = |‖P‖ - z₀ * cos α|` (when `P 2` and `z₀` have the same sign) or
`dist P T = ‖P‖ + |z₀| * cos α` (when they have opposite signs). -/
private lemma cone_sphere_tangent_upper {α z₀ : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    (hz₀ : 0 < z₀) {P : E3} (hP2 : 0 < P 2)
    (hcone : P 0 ^ 2 + P 1 ^ 2 = (P 2 * Real.tan α) ^ 2) :
    let C := mkE3 0 0 z₀
    let R := z₀ * Real.sin α
    ∃ T : E3, dist T C = R ∧ inner ℝ (T - C) (P - T) = 0 ∧
      dist P T = |‖P‖ - z₀ * Real.cos α| := by
  intro C R
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα2⟩
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hnormP : ‖P‖ = P 2 / Real.cos α := by
    rw [norm_of_on_cone hα0 hα2 hcone, abs_of_pos hP2]
  have hnormP_pos : 0 < ‖P‖ := by rw [hnormP]; positivity
  let t : ℝ := z₀ * Real.cos α / ‖P‖
  let T : E3 := t • P
  have hTP : P - T = (1 - t) • P := by simp [T, sub_smul]
  have hinner_CP : inner ℝ C P = z₀ * P 2 := by
    rw [inner_e3]
    simp [C, mkE3]
  have hinner_TC_P : inner ℝ (T - C) P = 0 := by
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hinner_CP]
    simp only [t, conj_trivial]
    have hP2_eq : P 2 = ‖P‖ * Real.cos α := by rw [hnormP]; field_simp [hc.ne']
    rw [hP2_eq]
    field_simp [hnormP_pos.ne']
    ring
  refine ⟨T, ?_, ?_, ?_⟩
  · -- `dist T C = z₀ * sin α`
    have hRnn : 0 ≤ R := by positivity
    have hsq : dist T C ^ 2 = R ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, inner_smul_left, real_inner_comm C P, hinner_CP]
      simp only [T, t, norm_smul, Real.norm_eq_abs, conj_trivial]
      have ht_pos : 0 < z₀ * Real.cos α / ‖P‖ := by positivity
      rw [abs_of_pos ht_pos]
      have hCsq : ‖C‖ ^ 2 = z₀ ^ 2 := by rw [norm_sq_e3]; simp [C, mkE3]
      have hP2_eq : P 2 = ‖P‖ * Real.cos α := by rw [hnormP]; field_simp [hc.ne']
      have hcs := Real.cos_sq_add_sin_sq α
      rw [hCsq, hP2_eq]
      field_simp [hnormP_pos.ne']
      nlinarith
    nlinarith [dist_nonneg (x := T) (y := C)]
  · -- `inner ℝ (T - C) (P - T) = 0`
    rw [hTP, inner_smul_right, hinner_TC_P, mul_zero]
  · -- `dist P T = |‖P‖ - z₀ * cos α|`
    rw [dist_eq_norm, hTP, norm_smul, Real.norm_eq_abs]
    have h1 : (1 - t) * ‖P‖ = ‖P‖ - z₀ * Real.cos α := by
      simp only [t]; field_simp [hnormP_pos.ne']
    conv_lhs => rw [← abs_of_pos hnormP_pos, ← abs_mul, h1]

/-- Opposite-nappe tangency: for a sphere centered at `(0, 0, -w₀)` (`w₀ > 0`) of radius
`w₀ * sin α` inscribed in the lower nappe, and a point `P` on the upper nappe (`P 2 > 0`),
there is a tangency point `T` on the lower nappe of the generator through `P` with
`dist P T = ‖P‖ + w₀ * cos α`. -/
private lemma cone_sphere_tangent_opp {α w₀ : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    (hw₀ : 0 < w₀) {P : E3} (hP2 : 0 < P 2)
    (hcone : P 0 ^ 2 + P 1 ^ 2 = (P 2 * Real.tan α) ^ 2) :
    let C := mkE3 0 0 (-w₀)
    let R := w₀ * Real.sin α
    ∃ T : E3, dist T C = R ∧ inner ℝ (T - C) (P - T) = 0 ∧
      dist P T = ‖P‖ + w₀ * Real.cos α := by
  intro C R
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα2⟩
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hnormP : ‖P‖ = P 2 / Real.cos α := by
    rw [norm_of_on_cone hα0 hα2 hcone, abs_of_pos hP2]
  have hnormP_pos : 0 < ‖P‖ := by rw [hnormP]; positivity
  let t : ℝ := -(w₀ * Real.cos α / ‖P‖)
  let T : E3 := t • P
  have hTP : P - T = (1 - t) • P := by simp [T, sub_smul]
  have hinner_CP : inner ℝ C P = -w₀ * P 2 := by
    rw [inner_e3]
    simp [C, mkE3]
  have hinner_TC_P : inner ℝ (T - C) P = 0 := by
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hinner_CP]
    simp only [t, conj_trivial]
    have hP2_eq : P 2 = ‖P‖ * Real.cos α := by rw [hnormP]; field_simp [hc.ne']
    rw [hP2_eq]
    field_simp [hnormP_pos.ne']
    ring
  refine ⟨T, ?_, ?_, ?_⟩
  · have hRnn : 0 ≤ R := by positivity
    have hsq : dist T C ^ 2 = R ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, inner_smul_left, real_inner_comm C P, hinner_CP]
      simp only [T, t, norm_smul, Real.norm_eq_abs, conj_trivial, abs_neg]
      have ht_pos : 0 < w₀ * Real.cos α / ‖P‖ := by positivity
      rw [abs_of_pos ht_pos]
      have hCsq : ‖C‖ ^ 2 = w₀ ^ 2 := by rw [norm_sq_e3]; simp [C, mkE3]
      have hP2_eq : P 2 = ‖P‖ * Real.cos α := by rw [hnormP]; field_simp [hc.ne']
      have hcs := Real.cos_sq_add_sin_sq α
      rw [hCsq, hP2_eq]
      field_simp [hnormP_pos.ne']
      nlinarith
    nlinarith [dist_nonneg (x := T) (y := C)]
  · rw [hTP, inner_smul_right, hinner_TC_P, mul_zero]
  · rw [dist_eq_norm, hTP, norm_smul, Real.norm_eq_abs]
    have h1 : 1 - t = (‖P‖ + w₀ * Real.cos α) / ‖P‖ := by
      simp only [t]; field_simp [hnormP_pos.ne']; ring
    have hpos : 0 < 1 - t := by rw [h1]; positivity
    rw [abs_of_pos hpos, h1]
    field_simp [hnormP_pos.ne']

/-- Helper: tangent point of a sphere `S(C, R)` to the plane `x sin β + z cos β = h`. -/
private lemma plane_sphere_tangent {C : E3} {R β h σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hR : 0 ≤ R) (htan : C 0 * Real.sin β + C 2 * Real.cos β + σ * R = h) :
    let F : E3 := C + (σ * R) • mkE3 (Real.sin β) 0 (Real.cos β)
    F 0 * Real.sin β + F 2 * Real.cos β = h ∧
    dist F C = R ∧
    ∀ P : E3, P 0 * Real.sin β + P 2 * Real.cos β = h → inner ℝ (F - C) (P - F) = 0 := by
  intro F
  have hcs := Real.cos_sq_add_sin_sq β
  have hn_norm : ‖mkE3 (Real.sin β) 0 (Real.cos β)‖ = 1 := by
    have hsq : ‖mkE3 (Real.sin β) 0 (Real.cos β)‖ ^ 2 = 1 := by
      rw [norm_sq_e3, mkE3_0, mkE3_1, mkE3_2]
      linarith
    nlinarith [norm_nonneg (mkE3 (Real.sin β) 0 (Real.cos β))]
  have hFplane : F 0 * Real.sin β + F 2 * Real.cos β = h := by
    simp only [F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE3_0, mkE3_2]
    calc (C 0 + σ * R * Real.sin β) * Real.sin β + (C 2 + σ * R * Real.cos β) * Real.cos β
        = C 0 * Real.sin β + C 2 * Real.cos β + σ * R * (Real.cos β ^ 2 + Real.sin β ^ 2) := by ring
      _ = C 0 * Real.sin β + C 2 * Real.cos β + σ * R * 1 := by rw [hcs]
      _ = h := by linarith
  refine ⟨hFplane, ?_, ?_⟩
  · have hFC : F - C = (σ * R) • mkE3 (Real.sin β) 0 (Real.cos β) := by simp [F]
    rw [dist_eq_norm, hFC, norm_smul, hn_norm, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hR]
    rcases hσ with rfl | rfl <;> simp
  · intro P hP
    have hFC : F - C = (σ * R) • mkE3 (Real.sin β) 0 (Real.cos β) := by simp [F]
    rw [hFC, inner_smul_left, inner_e3]
    simp only [PiLp.sub_apply, mkE3_0, mkE3_1, mkE3_2, conj_trivial, zero_mul, add_zero]
    have hdiff : Real.sin β * (P 0 - F 0) + Real.cos β * (P 2 - F 2) =
        (P 0 * Real.sin β + P 2 * Real.cos β) - (F 0 * Real.sin β + F 2 * Real.cos β) := by ring
    rw [hdiff, hP, hFplane, sub_self, mul_zero]

end Dandelin

public section

namespace Dandelin

/-- **Equal tangent lemma**: in any real inner product space, any two tangent segments from a
point `P` to a sphere centered at `C` of radius `R` have equal length. -/
theorem equal_tangent_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P C T₁ T₂ : E} {R : ℝ}
    (h1 : dist T₁ C = R) (horth1 : inner ℝ (T₁ - C) (P - T₁) = 0)
    (h2 : dist T₂ C = R) (horth2 : inner ℝ (T₂ - C) (P - T₂) = 0) :
    dist P T₁ = dist P T₂ := by
  have hpyth : ∀ T : E, dist T C = R → inner ℝ (T - C) (P - T) = 0 →
      dist P T ^ 2 + R ^ 2 = dist P C ^ 2 := by
    intro T hT horth
    rw [dist_eq_norm, dist_eq_norm, ← hT, dist_eq_norm]
    have hsplit : P - C = (P - T) + (T - C) := by abel
    rw [hsplit, norm_add_sq_real, real_inner_comm, horth]
    ring
  have hsq1 := hpyth T₁ h1 horth1
  have hsq2 := hpyth T₂ h2 horth2
  nlinarith [dist_nonneg (x := P) (y := T₁), dist_nonneg (x := P) (y := T₂)]

/-- **Dandelin's theorem (ellipse case)**: for a right circular cone of half-aperture
`α ∈ (0, π/2)` and a cutting plane `x sin β + z cos β = h` (`h > 0`, `0 ≤ β < π/2 - α`),
there exist two foci `F₁, F₂` in the cutting plane and a positive constant `L > 0` (the slant
distance between the two Dandelin spheres' circles of tangency) such that every point `P` on the
conic section satisfies `dist P F₁ + dist P F₂ = L`. -/
theorem dandelin_ellipse {α β h : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    (hβ0 : 0 ≤ β) (hαβ : α + β < Real.pi / 2) (hh : 0 < h) :
    ∃ (F₁ F₂ : EuclideanSpace ℝ (Fin 3)) (L : ℝ),
      0 < L ∧
      F₁ 0 * Real.sin β + F₁ 2 * Real.cos β = h ∧
      F₂ 0 * Real.sin β + F₂ 2 * Real.cos β = h ∧
      ∀ P : EuclideanSpace ℝ (Fin 3),
        0 ≤ P 2 →
        P 0 ^ 2 + P 1 ^ 2 = (P 2 * Real.tan α) ^ 2 →
        P 0 * Real.sin β + P 2 * Real.cos β = h →
        dist P F₁ + dist P F₂ = L := by
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα2⟩
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hβ2 : β < Real.pi / 2 := by linarith
  have hcβ : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ2⟩
  have hsβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith)
  -- `sin α < cos β` since `α < π/2 - β` and `sin` is strictly increasing on `[0, π/2]`.
  have hsin_lt_cos : Real.sin α < Real.cos β := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsum_pos : 0 < Real.cos β + Real.sin α := by linarith
  have hdiff_pos : 0 < Real.cos β - Real.sin α := by linarith
  let z₁ : ℝ := h / (Real.cos β + Real.sin α)
  let z₂ : ℝ := h / (Real.cos β - Real.sin α)
  have hz₁ : 0 < z₁ := by positivity
  have hz₂ : 0 < z₂ := by positivity
  have hz₁_lt_z₂ : z₁ < z₂ := by
    simp only [z₁, z₂]
    exact div_lt_div_of_pos_left hh hdiff_pos (by linarith)
  let C₁ : E3 := mkE3 0 0 z₁
  let C₂ : E3 := mkE3 0 0 z₂
  let R₁ : ℝ := z₁ * Real.sin α
  let R₂ : ℝ := z₂ * Real.sin α
  have htan1 : C₁ 0 * Real.sin β + C₁ 2 * Real.cos β + 1 * R₁ = h := by
    simp only [C₁, R₁, mkE3_0, mkE3_2, zero_mul, zero_add, one_mul, z₁]
    field_simp [hsum_pos.ne']
  have htan2 : C₂ 0 * Real.sin β + C₂ 2 * Real.cos β + (-1) * R₂ = h := by
    simp only [C₂, R₂, mkE3_0, mkE3_2, zero_mul, zero_add, neg_mul, one_mul, z₂]
    field_simp [hdiff_pos.ne']
    ring
  have hF1 := plane_sphere_tangent (C := C₁) (R := R₁) (β := β) (h := h) (σ := 1)
    (Or.inl rfl) (by positivity) htan1
  have hF2 := plane_sphere_tangent (C := C₂) (R := R₂) (β := β) (h := h) (σ := -1)
    (Or.inr rfl) (by positivity) htan2
  refine ⟨_, _, (z₂ - z₁) * Real.cos α, by nlinarith, hF1.1, hF2.1, ?_⟩
  intro P hP2_nn hcone hplane
  -- `P 2 > 0` because `P 2 = 0` would force `P 0 = 0` and hence `h = 0`, contradicting `h > 0`.
  have hP2_pos : 0 < P 2 := by
    rcases eq_or_lt_of_le hP2_nn with h0 | hpos
    · exfalso
      rw [← h0, zero_mul, zero_pow (by decide)] at hcone
      have hP0 : P 0 = 0 := by nlinarith [sq_nonneg (P 0), sq_nonneg (P 1)]
      rw [hP0, ← h0] at hplane
      linarith
    · exact hpos
  obtain ⟨T₁, hT₁_dist, hT₁_orth, hPT₁⟩ := cone_sphere_tangent_upper hα0 hα2 hz₁ hP2_pos hcone
  obtain ⟨T₂, hT₂_dist, hT₂_orth, hPT₂⟩ := cone_sphere_tangent_upper hα0 hα2 hz₂ hP2_pos hcone
  have heq1 : dist P _ = dist P T₁ :=
    equal_tangent_dist hF1.2.1 (hF1.2.2 P hplane) hT₁_dist hT₁_orth
  have heq2 : dist P _ = dist P T₂ :=
    equal_tangent_dist hF2.2.1 (hF2.2.2 P hplane) hT₂_dist hT₂_orth
  rw [heq1, heq2, hPT₁, hPT₂]
  -- Show `z₁ * cos α ≤ ‖P‖ ≤ z₂ * cos α`.
  have hnormP : ‖P‖ = P 2 / Real.cos α := by
    rw [norm_of_on_cone hα0 hα2 hcone, abs_of_pos hP2_pos]
  have hP2_eq : P 2 = ‖P‖ * Real.cos α := by rw [hnormP]; field_simp [hcα.ne']
  have habs_x := abs_x_le_of_on_cone hα0 hα2 hcone
  have hP0_le : P 0 ≤ ‖P‖ * Real.sin α := (le_abs_self (P 0)).trans habs_x
  have hP0_ge : -(‖P‖ * Real.sin α) ≤ P 0 := by linarith [neg_le_abs (P 0)]
  have hlo : z₁ * Real.cos α ≤ ‖P‖ := by
    simp only [z₁]
    rw [div_mul_eq_mul_div, div_le_iff₀ hsum_pos]
    have hcos_sq : Real.cos α ^ 2 ≤ 1 := by
      nlinarith [Real.cos_sq_add_sin_sq α, sq_nonneg (Real.sin α)]
    have hsin_le1 : Real.sin β ≤ 1 := Real.sin_le_one β
    have hcos_le1 : Real.cos α ≤ 1 := Real.cos_le_one α
    have h1 : P 0 * Real.sin β * Real.cos α ≤ ‖P‖ * Real.sin α := by
      calc P 0 * Real.sin β * Real.cos α
          ≤ ‖P‖ * Real.sin α * Real.sin β * Real.cos α :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP0_le hsβ) hcα.le
        _ = (‖P‖ * Real.sin α) * (Real.sin β * Real.cos α) := by ring
        _ ≤ (‖P‖ * Real.sin α) * (1 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsin_le1 hcos_le1 hcα.le zero_le_one)
              (by positivity)
        _ = ‖P‖ * Real.sin α := by ring
    have h2 : P 2 * Real.cos β * Real.cos α ≤ ‖P‖ * Real.cos β := by
      rw [hP2_eq]
      calc ‖P‖ * Real.cos α * Real.cos β * Real.cos α
          = (‖P‖ * Real.cos β) * Real.cos α ^ 2 := by ring
        _ ≤ (‖P‖ * Real.cos β) * 1 := mul_le_mul_of_nonneg_left hcos_sq (by positivity)
        _ = ‖P‖ * Real.cos β := mul_one _
    have hh_eq : h * Real.cos α = P 0 * Real.sin β * Real.cos α + P 2 * Real.cos β * Real.cos α := by
      rw [← hplane]; ring
    linarith
  have hhi : ‖P‖ ≤ z₂ * Real.cos α := by
    simp only [z₂]
    rw [div_mul_eq_mul_div, le_div_iff₀ hdiff_pos]
    have hcsα := Real.cos_sq_add_sin_sq α
    have hsin_add : Real.sin (α + β) ≤ 1 := Real.sin_le_one (α + β)
    rw [Real.sin_add] at hsin_add
    have h1 : -(‖P‖ * Real.sin α * Real.sin β * Real.cos α) ≤ P 0 * Real.sin β * Real.cos α := by
      have h_a : -(‖P‖ * Real.sin α) * Real.sin β ≤ P 0 * Real.sin β :=
        mul_le_mul_of_nonneg_right hP0_ge hsβ
      have h_b := mul_le_mul_of_nonneg_right h_a hcα.le
      linarith
    have h2 : h * Real.cos α = P 0 * Real.sin β * Real.cos α + ‖P‖ * Real.cos α ^ 2 * Real.cos β := by
      rw [← hplane, hP2_eq]; ring
    have h3 : 0 ≤ ‖P‖ * Real.sin α * (1 - (Real.sin α * Real.cos β + Real.cos α * Real.sin β)) :=
      mul_nonneg (by positivity) (by linarith)
    have hident : ‖P‖ * Real.cos α ^ 2 * Real.cos β - ‖P‖ * (Real.cos β - Real.sin α) -
        ‖P‖ * Real.sin α * Real.sin β * Real.cos α =
        ‖P‖ * Real.sin α * (1 - (Real.sin α * Real.cos β + Real.cos α * Real.sin β)) := by
      have : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith
      rw [this]; ring
    linarith
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  ring

/-- **Dandelin's theorem (hyperbola case)**: for a double right circular cone of half-aperture
`α ∈ (0, π/2)` and a cutting plane `x sin β + z cos β = h` (`h > 0`, `π/2 - α < β ≤ π/2`),
there exist two foci `F₁, F₂` in the cutting plane (tangent points of the two Dandelin spheres
in the upper and lower nappes) and a positive constant `L > 0` such that every point `P` on the
double-cone section satisfies `|dist P F₁ - dist P F₂| = L`. -/
theorem dandelin_hyperbola {α β h : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    (hαβ : Real.pi / 2 < α + β) (hβ2 : β ≤ Real.pi / 2) (hh : 0 < h) :
    ∃ (F₁ F₂ : EuclideanSpace ℝ (Fin 3)) (L : ℝ),
      0 < L ∧
      F₁ 0 * Real.sin β + F₁ 2 * Real.cos β = h ∧
      F₂ 0 * Real.sin β + F₂ 2 * Real.cos β = h ∧
      ∀ P : EuclideanSpace ℝ (Fin 3),
        P 0 ^ 2 + P 1 ^ 2 = (P 2 * Real.tan α) ^ 2 →
        P 0 * Real.sin β + P 2 * Real.cos β = h →
        |dist P F₁ - dist P F₂| = L := by
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα2⟩
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hβ0 : 0 < β := by linarith
  have hcβ : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hβ2⟩
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have hcos_lt_sin : Real.cos β < Real.sin α := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsum_pos : 0 < Real.sin α + Real.cos β := by linarith
  have hdiff_pos : 0 < Real.sin α - Real.cos β := by linarith
  let z₁ : ℝ := h / (Real.sin α + Real.cos β)
  let w₂ : ℝ := h / (Real.sin α - Real.cos β)
  have hz₁ : 0 < z₁ := by positivity
  have hw₂ : 0 < w₂ := by positivity
  let C₁ : E3 := mkE3 0 0 z₁
  let C₂ : E3 := mkE3 0 0 (-w₂)
  let R₁ : ℝ := z₁ * Real.sin α
  let R₂ : ℝ := w₂ * Real.sin α
  have htan1 : C₁ 0 * Real.sin β + C₁ 2 * Real.cos β + 1 * R₁ = h := by
    simp only [C₁, R₁, mkE3_0, mkE3_2, zero_mul, zero_add, one_mul, z₁]
    field_simp [hsum_pos.ne']
    ring
  have htan2 : C₂ 0 * Real.sin β + C₂ 2 * Real.cos β + 1 * R₂ = h := by
    simp only [C₂, R₂, mkE3_0, mkE3_2, zero_mul, zero_add, one_mul, w₂]
    field_simp [hdiff_pos.ne']
    ring
  have hF1 := plane_sphere_tangent (C := C₁) (R := R₁) (β := β) (h := h) (σ := 1)
    (Or.inl rfl) (by positivity) htan1
  have hF2 := plane_sphere_tangent (C := C₂) (R := R₂) (β := β) (h := h) (σ := 1)
    (Or.inl rfl) (by positivity) htan2
  refine ⟨_, _, (z₁ + w₂) * Real.cos α, by nlinarith, hF1.1, hF2.1, ?_⟩
  intro P hcone hplane
  have hP2_ne : P 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow (by decide)] at hcone
    have hP0 : P 0 = 0 := by nlinarith [sq_nonneg (P 0), sq_nonneg (P 1)]
    rw [hP0, h0] at hplane
    linarith
  have hcsα := Real.cos_sq_add_sin_sq α
  have hsin_le1 : Real.sin β ≤ 1 := Real.sin_le_one β
  have hcos_le1 : Real.cos α ≤ 1 := Real.cos_le_one α
  rcases lt_or_gt_of_ne hP2_ne with hP2_neg | hP2_pos
  · -- Lower branch: `P 2 < 0`. Reflect `P' = -P` to use the upper-nappe tangent lemmas!
    let P' : E3 := -P
    have hP'2 : 0 < P' 2 := by simp [P']; linarith
    have hcone' : P' 0 ^ 2 + P' 1 ^ 2 = (P' 2 * Real.tan α) ^ 2 := by
      simpa [P'] using hcone
    obtain ⟨T₂', hT₂'_dist, hT₂'_orth, hPT₂'⟩ :=
      cone_sphere_tangent_upper hα0 hα2 hw₂ hP'2 hcone'
    obtain ⟨T₁', hT₁'_dist, hT₁'_orth, hPT₁'⟩ :=
      cone_sphere_tangent_opp hα0 hα2 hz₁ hP'2 hcone'
    -- Negate back: `T₁ = -T₁'` is tangent to `S(C₁, R₁)` and `T₂ = -T₂'` is tangent to `S(C₂, R₂)`.
    have hneg_C1 : -(mkE3 0 0 (-z₁)) = C₁ := by ext i; fin_cases i <;> simp [C₁, mkE3]
    have hneg_C2 : -(mkE3 0 0 w₂) = C₂ := by ext i; fin_cases i <;> simp [C₂, mkE3]
    have hT₁_dist : dist (-T₁') C₁ = R₁ := by
      rw [← hneg_C1, dist_neg_neg]; exact hT₁'_dist
    have hT₁_orth : inner ℝ (-T₁' - C₁) (P - (-T₁')) = 0 := by
      have h1 : -T₁' - C₁ = -(T₁' - mkE3 0 0 (-z₁)) := by rw [← hneg_C1]; abel
      have h2 : P - (-T₁') = -(P' - T₁') := by simp [P']; abel
      rw [h1, h2, inner_neg_neg]; exact hT₁'_orth
    have hT₂_dist : dist (-T₂') C₂ = R₂ := by
      rw [← hneg_C2, dist_neg_neg]; exact hT₂'_dist
    have hT₂_orth : inner ℝ (-T₂' - C₂) (P - (-T₂')) = 0 := by
      have h1 : -T₂' - C₂ = -(T₂' - mkE3 0 0 w₂) := by rw [← hneg_C2]; abel
      have h2 : P - (-T₂') = -(P' - T₂') := by simp [P']; abel
      rw [h1, h2, inner_neg_neg]; exact hT₂'_orth
    have heq1 : dist P (C₁ + (1 * R₁) • mkE3 (Real.sin β) 0 (Real.cos β)) = dist P' T₁' := by
      rw [equal_tangent_dist hF1.2.1 (hF1.2.2 P hplane) hT₁_dist hT₁_orth]
      have : dist P (-T₁') = dist (-P) T₁' := by rw [← dist_neg_neg, neg_neg]
      exact this
    have heq2 : dist P (C₂ + (1 * R₂) • mkE3 (Real.sin β) 0 (Real.cos β)) = dist P' T₂' := by
      rw [equal_tangent_dist hF2.2.1 (hF2.2.2 P hplane) hT₂_dist hT₂_orth]
      have : dist P (-T₂') = dist (-P) T₂' := by rw [← dist_neg_neg, neg_neg]
      exact this
    rw [heq1, heq2, hPT₁', hPT₂']
    -- Show `w₂ * cos α ≤ ‖P'‖`:
    have hnormP' : ‖P'‖ = P' 2 / Real.cos α := by
      rw [norm_of_on_cone hα0 hα2 hcone', abs_of_pos hP'2]
    have hP'2_eq : P' 2 = ‖P'‖ * Real.cos α := by rw [hnormP']; field_simp [hcα.ne']
    have habs_x := abs_x_le_of_on_cone hα0 hα2 hcone'
    have hP0_le : P 0 ≤ ‖P'‖ * Real.sin α := by
      have : P 0 = -P' 0 := by simp [P']
      rw [this]; linarith [neg_le_abs (P' 0)]
    have hlo : w₂ * Real.cos α ≤ ‖P'‖ := by
      simp only [w₂]
      rw [div_mul_eq_mul_div, div_le_iff₀ hdiff_pos]
      have hP2_eq : P 2 = -(‖P'‖ * Real.cos α) := by
        have : P 2 = -P' 2 := by simp [P']
        rw [this, hP'2_eq]
      have hsin_add : Real.sin (α + β) ≤ 1 := Real.sin_le_one (α + β)
      rw [Real.sin_add] at hsin_add
      have h1' : P 0 * Real.sin β * Real.cos α ≤ ‖P'‖ * Real.sin α * Real.sin β * Real.cos α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP0_le hsβ.le) hcα.le
      have hhh : h * Real.cos α =
          P 0 * Real.sin β * Real.cos α - ‖P'‖ * Real.cos α ^ 2 * Real.cos β := by
        rw [← hplane, hP2_eq]; ring
      have h3' : 0 ≤ ‖P'‖ * Real.sin α * (1 - (Real.sin α * Real.cos β + Real.cos α * Real.sin β)) :=
        mul_nonneg (by positivity) (by linarith)
      have hident : ‖P'‖ * (Real.sin α - Real.cos β) -
          (‖P'‖ * Real.sin α * Real.sin β * Real.cos α - ‖P'‖ * Real.cos α ^ 2 * Real.cos β) =
          ‖P'‖ * Real.sin α * (1 - (Real.sin α * Real.cos β + Real.cos α * Real.sin β)) := by
        have : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith
        rw [this]; ring
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    have hdiff_eq : ‖P'‖ + z₁ * Real.cos α - (‖P'‖ - w₂ * Real.cos α) = (z₁ + w₂) * Real.cos α := by
      ring
    rw [hdiff_eq, abs_of_pos (mul_pos (by linarith) hcα)]
  · -- Upper branch: `P 2 > 0`.
    obtain ⟨T₁, hT₁_dist, hT₁_orth, hPT₁⟩ :=
      cone_sphere_tangent_upper hα0 hα2 hz₁ hP2_pos hcone
    obtain ⟨T₂, hT₂_dist, hT₂_orth, hPT₂⟩ :=
      cone_sphere_tangent_opp hα0 hα2 hw₂ hP2_pos hcone
    have heq1 : dist P _ = dist P T₁ :=
      equal_tangent_dist hF1.2.1 (hF1.2.2 P hplane) hT₁_dist hT₁_orth
    have heq2 : dist P _ = dist P T₂ :=
      equal_tangent_dist hF2.2.1 (hF2.2.2 P hplane) hT₂_dist hT₂_orth
    rw [heq1, heq2, hPT₁, hPT₂]
    have hnormP : ‖P‖ = P 2 / Real.cos α := by
      rw [norm_of_on_cone hα0 hα2 hcone, abs_of_pos hP2_pos]
    have hP2_eq : P 2 = ‖P‖ * Real.cos α := by rw [hnormP]; field_simp [hcα.ne']
    have habs_x := abs_x_le_of_on_cone hα0 hα2 hcone
    have hP0_le : P 0 ≤ ‖P‖ * Real.sin α := (le_abs_self (P 0)).trans habs_x
    have hlo : z₁ * Real.cos α ≤ ‖P‖ := by
      simp only [z₁]
      rw [div_mul_eq_mul_div, div_le_iff₀ hsum_pos]
      have hcos_sq : Real.cos α ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin α)]
      have h1 : P 0 * Real.sin β * Real.cos α ≤ ‖P‖ * Real.sin α := by
        calc P 0 * Real.sin β * Real.cos α
            ≤ ‖P‖ * Real.sin α * Real.sin β * Real.cos α :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP0_le hsβ.le) hcα.le
          _ = (‖P‖ * Real.sin α) * (Real.sin β * Real.cos α) := by ring
          _ ≤ (‖P‖ * Real.sin α) * (1 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hsin_le1 hcos_le1 hcα.le zero_le_one)
                (by positivity)
          _ = ‖P‖ * Real.sin α := by ring
      have h2 : P 2 * Real.cos β * Real.cos α ≤ ‖P‖ * Real.cos β := by
        rw [hP2_eq]
        calc ‖P‖ * Real.cos α * Real.cos β * Real.cos α
            = (‖P‖ * Real.cos β) * Real.cos α ^ 2 := by ring
          _ ≤ (‖P‖ * Real.cos β) * 1 := mul_le_mul_of_nonneg_left hcos_sq (by positivity)
          _ = ‖P‖ * Real.cos β := mul_one _
      have hh_eq : h * Real.cos α =
          P 0 * Real.sin β * Real.cos α + P 2 * Real.cos β * Real.cos α := by
        rw [← hplane]; ring
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    have hdiff_eq : ‖P‖ - z₁ * Real.cos α - (‖P‖ + w₂ * Real.cos α) = -((z₁ + w₂) * Real.cos α) := by
      ring
    rw [hdiff_eq, abs_neg, abs_of_pos (mul_pos (by linarith) hcα)]

/-- **Dandelin's theorem (parabola case)**: for a right circular cone of half-aperture
`α ∈ (0, π/2)` and a cutting plane parallel to a generator (`β = π/2 - α`, i.e.
`x cos α + z sin α = h` with `h > 0`), there exist a focus `F` in the cutting plane and a
directrix plane height `z_d = (h / (2 sin α)) cos² α` such that every point `P` on the parabolic
section has `dist P F` equal to the distance in the cutting plane from `P` to the directrix line
`{Q ∈ Π | Q 2 = z_d}` (namely `(P 2 - z_d) / cos α`). -/
theorem dandelin_parabola {α h : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (hh : 0 < h) :
    ∃ (F : EuclideanSpace ℝ (Fin 3)) (z_d : ℝ),
      F 0 * Real.cos α + F 2 * Real.sin α = h ∧
      ∀ P : EuclideanSpace ℝ (Fin 3),
        0 ≤ P 2 →
        P 0 ^ 2 + P 1 ^ 2 = (P 2 * Real.tan α) ^ 2 →
        P 0 * Real.cos α + P 2 * Real.sin α = h →
        z_d ≤ P 2 ∧ dist P F = (P 2 - z_d) / Real.cos α := by
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα2⟩
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  let β : ℝ := Real.pi / 2 - α
  have hsinβ : Real.sin β = Real.cos α := Real.sin_pi_div_two_sub α
  have hcosβ : Real.cos β = Real.sin α := Real.cos_pi_div_two_sub α
  let z₁ : ℝ := h / (2 * Real.sin α)
  have hz₁ : 0 < z₁ := by positivity
  let C₁ : E3 := mkE3 0 0 z₁
  let R₁ : ℝ := z₁ * Real.sin α
  have htan1 : C₁ 0 * Real.sin β + C₁ 2 * Real.cos β + 1 * R₁ = h := by
    simp only [C₁, R₁, mkE3_0, mkE3_2, zero_mul, zero_add, one_mul, hcosβ, z₁]
    field_simp [hsα.ne']
    ring
  have hF1 := plane_sphere_tangent (C := C₁) (R := R₁) (β := β) (h := h) (σ := 1)
    (Or.inl rfl) (by positivity) htan1
  refine ⟨C₁ + (1 * R₁) • mkE3 (Real.sin β) 0 (Real.cos β), z₁ * Real.cos α ^ 2, ?_, ?_⟩
  · simpa [hsinβ, hcosβ] using hF1.1
  · intro P hP2_nn hcone hplane
    have hP2_pos : 0 < P 2 := by
      rcases eq_or_lt_of_le hP2_nn with h0 | hpos
      · exfalso
        rw [← h0, zero_mul, zero_pow (by decide)] at hcone
        have hP0 : P 0 = 0 := by nlinarith [sq_nonneg (P 0), sq_nonneg (P 1)]
        rw [hP0, ← h0] at hplane
        linarith
      · exact hpos
    have hplaneβ : P 0 * Real.sin β + P 2 * Real.cos β = h := by
      simpa [hsinβ, hcosβ] using hplane
    obtain ⟨T₁, hT₁_dist, hT₁_orth, hPT₁⟩ :=
      cone_sphere_tangent_upper hα0 hα2 hz₁ hP2_pos hcone
    have heq1 : dist P _ = dist P T₁ :=
      equal_tangent_dist hF1.2.1 (hF1.2.2 P hplaneβ) hT₁_dist hT₁_orth
    have hnormP : ‖P‖ = P 2 / Real.cos α := by
      rw [norm_of_on_cone hα0 hα2 hcone, abs_of_pos hP2_pos]
    have habs_x := abs_x_le_of_on_cone hα0 hα2 hcone
    have hP0_le : P 0 ≤ ‖P‖ * Real.sin α := (le_abs_self (P 0)).trans habs_x
    have hlo : z₁ * Real.cos α ^ 2 ≤ P 2 := by
      simp only [z₁]
      have h1 : P 0 * Real.cos α ≤ P 2 * Real.sin α := by
        have := mul_le_mul_of_nonneg_right hP0_le hcα.le
        rw [hnormP] at this
        have heq : P 2 / Real.cos α * Real.sin α * Real.cos α = P 2 * Real.sin α := by
          field_simp [hcα.ne']
        linarith
      have h2 : h ≤ 2 * P 2 * Real.sin α := by linarith
      have h3 : h / (2 * Real.sin α) ≤ P 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hcos_sq_le : Real.cos α ^ 2 ≤ 1 := by
        nlinarith [Real.cos_sq_add_sin_sq α, sq_nonneg (Real.sin α)]
      nlinarith [div_nonneg hh.le (by positivity : (0 : ℝ) ≤ 2 * Real.sin α)]
    refine ⟨hlo, ?_⟩
    rw [heq1, hPT₁, hnormP]
    have hsub_eq : P 2 / Real.cos α - z₁ * Real.cos α = (P 2 - z₁ * Real.cos α ^ 2) / Real.cos α := by
      field_simp [hcα.ne']
    rw [hsub_eq, abs_of_nonneg (div_nonneg (by linarith) hcα.le)]

end Dandelin

end
