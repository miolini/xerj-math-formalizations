module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Morley's trisector theorem

This file proves Morley's trisector theorem (`Q913447` in the Xerj Math observatory): in any
triangle `ABC` in the complex plane `ℂ`, the three points of intersection `P, Q, R` of the
adjacent interior angle trisectors form an equilateral triangle, with side length
`8 * R_circ * sin α * sin β * sin γ`, where `R_circ` is the circumradius and `3α, 3β, 3γ`
are the interior angles of `ABC`.

Main results:

* `Morley.IsTrisectorIntersection`: characterizes the intersection `P` of the ray from `B`
  rotated by `+β` from `C - B` and the ray from `C` rotated by `-γ` from `B - C`.
* `Morley.sin_three_mul_eq_four_mul`: the trigonometric identity
  `sin (3 * θ) = 4 * sin θ * sin (π / 3 + θ) * sin (π / 3 - θ)`.
* `Morley.existsUnique_trisectorIntersection`: existence and uniqueness of the adjacent
  trisector intersection point `P`, with closed-form formula.
* `Morley.morley_side_length`: for any positively oriented triangle `A B C : ℂ` with
  circumradius `R_circ > 0` and interior angles `3α, 3β, 3γ` (`α + β + γ = π / 3`),
  `dist Q R = 8 * R_circ * sin α * sin β * sin γ`.
* `Morley.morley_trisector_theorem`: **Morley's trisector theorem** — the Morley triangle
  `P Q R` is equilateral (`dist P Q = dist Q R ∧ dist Q R = dist R P`) with all three side
  lengths equal to `8 * R_circ * sin α * sin β * sin γ`.
-/

namespace Morley

open Complex Real

public section

/-- `P : ℂ` is the intersection of the interior ray from `B` at angle `+β` from `C - B` and
the interior ray from `C` at angle `-γ` from `B - C`. -/
def IsTrisectorIntersection (B C P : ℂ) (β γ : ℝ) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
    P - B = (s : ℂ) * Complex.exp (Complex.I * β) * (C - B) ∧
    P - C = (t : ℂ) * Complex.exp (-Complex.I * γ) * (B - C)

/-- The triple-angle product identity
`sin (3 * θ) = 4 * sin θ * sin (π / 3 + θ) * sin (π / 3 - θ)`. -/
theorem sin_three_mul_eq_four_mul (θ : ℝ) :
    Real.sin (3 * θ) =
      4 * Real.sin θ * Real.sin (Real.pi / 3 + θ) * Real.sin (Real.pi / 3 - θ) := by
  rw [Real.sin_three_mul, Real.sin_add, Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
  have hsq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination -3 * Real.sin θ * hsq - Real.sin θ * Real.cos θ ^ 2 * h3

end

/-- Exact complex-plane Law of Sines identity: for `x + y + z = π`,
`sin x * exp (I * z) - sin y = sin z * exp (I * (π - x))`. -/
private lemma sin_exp_sub_sin {x y z : ℝ} (hsum : x + y + z = Real.pi) :
    (Real.sin x : ℂ) * Complex.exp (Complex.I * z) - (Real.sin y : ℂ) =
      (Real.sin z : ℂ) * Complex.exp (Complex.I * (Real.pi - x)) := by
  have hy : y = Real.pi - (x + z) := by linarith
  rw [show Complex.I * ((Real.pi : ℂ) - (x : ℂ)) = (((Real.pi - x : ℝ) : ℂ) * Complex.I) by
    push_cast; ring,
    show Complex.I * (z : ℂ) = (z : ℂ) * Complex.I by ring]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [hy, Real.sin_pi_sub, Real.sin_add, Real.cos_pi_sub]
    ring
  · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, sub_zero, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
    rw [Real.sin_pi_sub]
    ring

/-- Complex norm of `sin x * exp (I * z) - sin y` when `x + y + z = π` and `0 < z < π`. -/
private lemma norm_sin_exp_sub_sin {x y z : ℝ} (hsum : x + y + z = Real.pi)
    (hz0 : 0 < z) (hzpi : z < Real.pi) :
    ‖(Real.sin x : ℂ) * Complex.exp (Complex.I * z) - (Real.sin y : ℂ)‖ = Real.sin z := by
  rw [sin_exp_sub_sin hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hz0 hzpi)]
  have hexp : ‖Complex.exp (Complex.I * (Real.pi - x))‖ = 1 := by
    rw [show Complex.I * ((Real.pi : ℂ) - (x : ℂ)) = (((Real.pi - x : ℝ) : ℂ) * Complex.I) by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (Real.pi - x)
  rw [hexp, mul_one]

/-- Solving `s * exp (I * β) + t * exp (-I * γ) = 1` for real `s, t`. -/
private lemma solve_trisector_coeffs {β γ : ℝ} (hβγ0 : 0 < β + γ) (hβγpi : β + γ < Real.pi) :
    let s := Real.sin γ / Real.sin (β + γ)
    let t := Real.sin β / Real.sin (β + γ)
    (s : ℂ) * Complex.exp (Complex.I * β) + (t : ℂ) * Complex.exp (-Complex.I * γ) = 1 := by
  intro s t
  have hsin : Real.sin (β + γ) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβγ0 hβγpi).ne'
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.one_re,
      show Complex.I * (β : ℂ) = (β : ℂ) * Complex.I by ring,
      show -Complex.I * (γ : ℂ) = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    dsimp only [s, t]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hsin, Real.sin_add]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.one_im,
      show Complex.I * (β : ℂ) = (β : ℂ) * Complex.I by ring,
      show -Complex.I * (γ : ℂ) = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    dsimp only [s, t]
    field_simp [hsin]
    ring

public section

/-- Existence and uniqueness of the intersection `P` of the two adjacent angle trisectors
at `B` (angle `β`) and `C` (angle `γ`), whenever `B ≠ C`, `0 < β`, `0 < γ`, and
`β + γ < π`. -/
theorem existsUnique_trisectorIntersection {B C : ℂ} (hBC : B ≠ C)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hβγ : β + γ < Real.pi) :
    ∃! P : ℂ, IsTrisectorIntersection B C P β γ := by
  have hsin_pos : 0 < Real.sin (β + γ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hβγ
  have hsinβ_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  let s₀ : ℝ := Real.sin γ / Real.sin (β + γ)
  let t₀ : ℝ := Real.sin β / Real.sin (β + γ)
  let P₀ : ℂ := B + (s₀ : ℂ) * Complex.exp (Complex.I * β) * (C - B)
  refine ⟨P₀, ?_, ?_⟩
  · refine ⟨s₀, t₀, div_pos hsinγ_pos hsin_pos, div_pos hsinβ_pos hsin_pos, ?_, ?_⟩
    · simp only [P₀, add_sub_cancel_left]
    · have hcoeff := solve_trisector_coeffs (by linarith : 0 < β + γ) hβγ
      have hsub : P₀ - C = ((s₀ : ℂ) * Complex.exp (Complex.I * β) - 1) * (C - B) := by
        dsimp only [P₀]; ring
      rw [hsub]
      have h1 : (s₀ : ℂ) * Complex.exp (Complex.I * β) - 1 =
          -((t₀ : ℂ) * Complex.exp (-Complex.I * γ)) := by
        linear_combination hcoeff
      rw [h1]; ring
  · rintro P ⟨s, t, _, _, hPB, hPC⟩
    have hCB : C - B ≠ 0 := sub_ne_zero.mpr hBC.symm
    have hlin : ((s : ℂ) * Complex.exp (Complex.I * β) +
        (t : ℂ) * Complex.exp (-Complex.I * γ)) * (C - B) = 1 * (C - B) := by
      have : (P - B) - (P - C) = C - B := by ring
      rw [hPB, hPC] at this
      linear_combination this
    have heq : (s : ℂ) * Complex.exp (Complex.I * β) +
        (t : ℂ) * Complex.exp (-Complex.I * γ) = 1 :=
      mul_right_cancel₀ hCB hlin
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      Complex.one_re, Complex.one_im,
      show Complex.I * (β : ℂ) = (β : ℂ) * Complex.I by ring,
      show -Complex.I * (γ : ℂ) = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg] at hre him
    have hs_eq : s = s₀ := by
      dsimp only [s₀]
      rw [eq_div_iff hsin_pos.ne', Real.sin_add]
      linear_combination Real.sin γ * hre + Real.cos γ * him
    have hP_eq : P = B + (s : ℂ) * Complex.exp (Complex.I * β) * (C - B) := by
      linear_combination hPB
    rw [hP_eq, hs_eq]

/-- Closed-form formula for the unique trisector intersection point `P` in terms of `B` and `C`. -/
theorem trisectorIntersection_eq_left {B C P : ℂ} (hBC : B ≠ C)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hβγ : β + γ < Real.pi)
    (hP : IsTrisectorIntersection B C P β γ) :
    P - B = ((Real.sin γ / Real.sin (β + γ) : ℝ) : ℂ) * Complex.exp (Complex.I * β) * (C - B) := by
  obtain ⟨P₀, hP₀, huniq⟩ := existsUnique_trisectorIntersection hBC hβ hγ hβγ
  have h1 : P = P₀ := huniq P hP
  have hP₀' : IsTrisectorIntersection B C
      (B + ((Real.sin γ / Real.sin (β + γ) : ℝ) : ℂ) * Complex.exp (Complex.I * β) * (C - B))
      β γ := by
    have hsin_pos : 0 < Real.sin (β + γ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hβγ
    have hsinβ_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
    have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
    refine ⟨Real.sin γ / Real.sin (β + γ), Real.sin β / Real.sin (β + γ),
      div_pos hsinγ_pos hsin_pos, div_pos hsinβ_pos hsin_pos, by ring, ?_⟩
    have hcoeff := solve_trisector_coeffs (by linarith : 0 < β + γ) hβγ
    have h1' : ((Real.sin γ / Real.sin (β + γ) : ℝ) : ℂ) * Complex.exp (Complex.I * β) - 1 =
        -(((Real.sin β / Real.sin (β + γ) : ℝ) : ℂ) * Complex.exp (-Complex.I * γ)) := by
      linear_combination hcoeff
    linear_combination (C - B) * h1'
  have h2 := huniq _ hP₀'
  rw [h1, ← h2]
  ring

/-- Closed-form formula for the unique trisector intersection point `P` in terms of `C` and `B`. -/
theorem trisectorIntersection_eq_right {B C P : ℂ} (hBC : B ≠ C)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hβγ : β + γ < Real.pi)
    (hP : IsTrisectorIntersection B C P β γ) :
    P - C = ((Real.sin β / Real.sin (β + γ) : ℝ) : ℂ) * Complex.exp (-Complex.I * γ) * (B - C) := by
  have hleft := trisectorIntersection_eq_left hBC hβ hγ hβγ hP
  have hcoeff := solve_trisector_coeffs (by linarith : 0 < β + γ) hβγ
  dsimp only at hcoeff
  linear_combination hleft + (C - B) * hcoeff

/-- **Morley side-length theorem**: for any positively oriented triangle `A B C : ℂ` with
circumradius `R_circ > 0`, unit side direction `u` (`‖u‖ = 1`), and interior angles
`3α, 3β, 3γ > 0` (`α + β + γ = π / 3`), if `Q` is the adjacent trisector intersection on
side `CA` and `R` is the adjacent trisector intersection on side `AB`, then
`dist Q R = 8 * R_circ * sin α * sin β * sin γ`. -/
theorem morley_side_length {A B C Q R u : ℂ} {R_circ α β γ : ℝ}
    (hR : 0 < R_circ) (hu : ‖u‖ = 1)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi / 3)
    (hAB : B - A = ((2 * R_circ * Real.sin (3 * γ) : ℝ) : ℂ) * u)
    (hAC : C - A = ((2 * R_circ * Real.sin (3 * β) : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * α)) * u)
    (hQ : IsTrisectorIntersection C A Q γ α)
    (hR_pt : IsTrisectorIntersection A B R α β) :
    dist Q R = 8 * R_circ * Real.sin α * Real.sin β * Real.sin γ := by
  have h3β_pos : 0 < Real.sin (3 * β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h3γ_pos : 0 < Real.sin (3 * γ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
  have hAB_ne : A ≠ B := by
    intro heq
    have h0 : B - A = 0 := sub_eq_zero.mpr heq.symm
    rw [hAB] at h0
    have hcoef : ((2 * R_circ * Real.sin (3 * γ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    exact mul_ne_zero hcoef hu_ne h0
  have hCA_ne : C ≠ A := by
    intro heq
    have h0 : C - A = 0 := sub_eq_zero.mpr heq
    rw [hAC] at h0
    have hcoef : ((2 * R_circ * Real.sin (3 * β) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    exact mul_ne_zero (mul_ne_zero hcoef (Complex.exp_ne_zero _)) hu_ne h0
  -- Express `R - A` and `Q - A` via the closed-form Law of Sines
  have hRA := trisectorIntersection_eq_left hAB_ne hα hβ (by linarith) hR_pt
  have hQA := trisectorIntersection_eq_right hCA_ne hγ hα (by linarith) hQ
  have hsin_αβ : Real.sin (α + β) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hsin_γα : Real.sin (γ + α) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  -- Simplify `R - A` using `sin (3γ) = 4 sin γ sin (π/3 + γ) sin (α + β)`
  have hRA_simp : R - A =
      ((8 * R_circ * Real.sin β * Real.sin γ * Real.sin (Real.pi / 3 + γ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * α) * u := by
    rw [hRA, hAB]
    have h3γ := sin_three_mul_eq_four_mul γ
    have hsubγ : Real.pi / 3 - γ = α + β := by linarith
    rw [hsubγ] at h3γ
    have hscalar : (Real.sin β / Real.sin (α + β)) * (2 * R_circ * Real.sin (3 * γ)) =
        8 * R_circ * Real.sin β * Real.sin γ * Real.sin (Real.pi / 3 + γ) := by
      rw [h3γ]; field_simp [hsin_αβ]; ring
    calc ((Real.sin β / Real.sin (α + β) : ℝ) : ℂ) * Complex.exp (Complex.I * α) *
          (((2 * R_circ * Real.sin (3 * γ) : ℝ) : ℂ) * u)
        = (((Real.sin β / Real.sin (α + β)) * (2 * R_circ * Real.sin (3 * γ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * α) * u := by push_cast; ring
      _ = _ := by rw [hscalar]
  -- Simplify `Q - A` using `sin (3β) = 4 sin β sin (π/3 + β) sin (γ + α)`
  have hQA_simp : Q - A =
      ((8 * R_circ * Real.sin β * Real.sin γ * Real.sin (Real.pi / 3 + β) : ℝ) : ℂ) *
        Complex.exp (Complex.I * α) * Complex.exp (Complex.I * α) * u := by
    rw [hQA, hAC]
    have h3β := sin_three_mul_eq_four_mul β
    have hsubβ : Real.pi / 3 - β = γ + α := by linarith
    rw [hsubβ] at h3β
    have hscalar : (Real.sin γ / Real.sin (γ + α)) * (2 * R_circ * Real.sin (3 * β)) =
        8 * R_circ * Real.sin β * Real.sin γ * Real.sin (Real.pi / 3 + β) := by
      rw [h3β]; field_simp [hsin_γα]; ring
    have hexp : Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((3 * α : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc ((Real.sin γ / Real.sin (γ + α) : ℝ) : ℂ) * Complex.exp (-Complex.I * α) *
          (((2 * R_circ * Real.sin (3 * β) : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * α)) * u)
        = (((Real.sin γ / Real.sin (γ + α)) * (2 * R_circ * Real.sin (3 * β)) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((3 * α : ℝ) : ℂ))) * u := by
          push_cast; ring
      _ = _ := by rw [hscalar, hexp]; ring
  -- Subtract `R - A` from `Q - A` and take the norm
  have hQR : Q - R =
      (((8 * R_circ * Real.sin β * Real.sin γ : ℝ) : ℂ) * Complex.exp (Complex.I * α) * u) *
        ((Real.sin (Real.pi / 3 + β) : ℂ) * Complex.exp (Complex.I * α) -
          (Real.sin (Real.pi / 3 + γ) : ℂ)) := by
    have : Q - R = (Q - A) - (R - A) := by ring
    rw [this, hQA_simp, hRA_simp]
    push_cast; ring
  rw [Complex.dist_eq, hQR, norm_mul, norm_mul, norm_mul, hu, mul_one]
  have hnorm_exp : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
    rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I α
  have hnorm_diff :
      ‖(Real.sin (Real.pi / 3 + β) : ℂ) * Complex.exp (Complex.I * α) -
        (Real.sin (Real.pi / 3 + γ) : ℂ)‖ = Real.sin α :=
    norm_sin_exp_sub_sin (by linarith) hα (by linarith)
  have hpos_pref : 0 < 8 * R_circ * Real.sin β * Real.sin γ := by
    have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
    have hsinγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
    positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_pref, hnorm_exp, mul_one, hnorm_diff]
  ring

/-- **Morley's trisector theorem**: for any positively oriented triangle `A B C : ℂ` with
circumradius `R_circ > 0` and interior angles `3α, 3β, 3γ > 0` (`α + β + γ = π / 3`), the
intersections `P, Q, R` of the adjacent interior angle trisectors form an equilateral triangle
whose three side lengths all equal `8 * R_circ * sin α * sin β * sin γ`. -/
theorem morley_trisector_theorem {A B C P Q R u : ℂ} {R_circ α β γ : ℝ}
    (hR : 0 < R_circ) (hu : ‖u‖ = 1)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi / 3)
    (hAB : B - A = ((2 * R_circ * Real.sin (3 * γ) : ℝ) : ℂ) * u)
    (hAC : C - A = ((2 * R_circ * Real.sin (3 * β) : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * α)) * u)
    (hP : IsTrisectorIntersection B C P β γ)
    (hQ : IsTrisectorIntersection C A Q γ α)
    (hR_pt : IsTrisectorIntersection A B R α β) :
    dist P Q = dist Q R ∧ dist Q R = dist R P ∧
      dist P Q = 8 * R_circ * Real.sin α * Real.sin β * Real.sin γ := by
  -- Side `QR` directly from `morley_side_length`
  have hQR : dist Q R = 8 * R_circ * Real.sin α * Real.sin β * Real.sin γ :=
    morley_side_length hR hu hα hβ hγ hsum hAB hAC hQ hR_pt
  -- Cyclic shift 1: `(A, B, C) ↦ (B, C, A)` with `u₁ = exp (I * (π - 3β)) * u`
  let u₁ : ℂ := Complex.exp (Complex.I * (Real.pi - 3 * β)) * u
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp only [u₁]
    rw [norm_mul, hu, mul_one,
      show Complex.I * ((Real.pi : ℂ) - 3 * (β : ℂ)) = (((Real.pi - 3 * β : ℝ) : ℂ) * Complex.I) by
        push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (Real.pi - 3 * β)
  have hBC : C - B = ((2 * R_circ * Real.sin (3 * α) : ℝ) : ℂ) * u₁ := by
    have h1 : C - B = (C - A) - (B - A) := by ring
    rw [h1, hAC, hAB]
    have htri := sin_exp_sub_sin (x := 3 * β) (y := 3 * γ) (z := 3 * α) (by linarith)
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at htri
    dsimp only [u₁]
    calc ((2 * R_circ * Real.sin (3 * β) : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * α)) * u -
          ((2 * R_circ * Real.sin (3 * γ) : ℝ) : ℂ) * u
        = ((2 * R_circ : ℝ) : ℂ) *
            ((Real.sin (3 * β) : ℂ) * Complex.exp (Complex.I * (3 * α)) - (Real.sin (3 * γ) : ℂ)) * u := by
          push_cast; ring
      _ = ((2 * R_circ : ℝ) : ℂ) *
            ((Real.sin (3 * α) : ℂ) * Complex.exp (Complex.I * (Real.pi - 3 * β))) * u := by
          rw [htri]
      _ = _ := by push_cast; ring
  have hBA : A - B = ((2 * R_circ * Real.sin (3 * γ) : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * β)) * u₁ := by
    have h1 : A - B = -(B - A) := by ring
    rw [h1, hAB]
    dsimp only [u₁]
    have hexp : Complex.exp (Complex.I * (3 * β)) * Complex.exp (Complex.I * (Real.pi - 3 * β)) = -1 := by
      rw [← Complex.exp_add]
      have : Complex.I * (3 * (β : ℂ)) + Complex.I * ((Real.pi : ℂ) - 3 * (β : ℂ)) =
          (Real.pi : ℂ) * Complex.I := by ring
      rw [this, Complex.exp_pi_mul_I]
    calc -(((2 * R_circ * Real.sin (3 * γ) : ℝ) : ℂ) * u)
        = ((2 * R_circ * Real.sin (3 * γ) : ℝ) : ℂ) * (-1) * u := by ring
      _ = ((2 * R_circ * Real.sin (3 * γ) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (3 * β)) * Complex.exp (Complex.I * (Real.pi - 3 * β))) * u := by
          rw [hexp]
      _ = _ := by ring
  have hRP : dist R P = 8 * R_circ * Real.sin α * Real.sin β * Real.sin γ := by
    have h := morley_side_length hR hu₁ hβ hγ hα (by linarith) hBC hBA hR_pt hP
    linarith [show 8 * R_circ * Real.sin β * Real.sin γ * Real.sin α =
      8 * R_circ * Real.sin α * Real.sin β * Real.sin γ by ring]
  -- Cyclic shift 2: `(B, C, A) ↦ (C, A, B)` with `u₂ = exp (I * (π - 3γ)) * u₁`
  let u₂ : ℂ := Complex.exp (Complex.I * (Real.pi - 3 * γ)) * u₁
  have hu₂ : ‖u₂‖ = 1 := by
    dsimp only [u₂]
    rw [norm_mul, hu₁, mul_one,
      show Complex.I * ((Real.pi : ℂ) - 3 * (γ : ℂ)) = (((Real.pi - 3 * γ : ℝ) : ℂ) * Complex.I) by
        push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (Real.pi - 3 * γ)
  have hCA : A - C = ((2 * R_circ * Real.sin (3 * β) : ℝ) : ℂ) * u₂ := by
    have h1 : A - C = (A - B) - (C - B) := by ring
    rw [h1, hBA, hBC]
    have htri := sin_exp_sub_sin (x := 3 * γ) (y := 3 * α) (z := 3 * β) (by linarith)
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at htri
    dsimp only [u₂]
    calc ((2 * R_circ * Real.sin (3 * γ) : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * β)) * u₁ -
          ((2 * R_circ * Real.sin (3 * α) : ℝ) : ℂ) * u₁
        = ((2 * R_circ : ℝ) : ℂ) *
            ((Real.sin (3 * γ) : ℂ) * Complex.exp (Complex.I * (3 * β)) - (Real.sin (3 * α) : ℂ)) * u₁ := by
          push_cast; ring
      _ = ((2 * R_circ : ℝ) : ℂ) *
            ((Real.sin (3 * β) : ℂ) * Complex.exp (Complex.I * (Real.pi - 3 * γ))) * u₁ := by
          rw [htri]
      _ = _ := by push_cast; ring
  have hCB : B - C = ((2 * R_circ * Real.sin (3 * α) : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * γ)) * u₂ := by
    have h1 : B - C = -(C - B) := by ring
    rw [h1, hBC]
    dsimp only [u₂]
    have hexp : Complex.exp (Complex.I * (3 * γ)) * Complex.exp (Complex.I * (Real.pi - 3 * γ)) = -1 := by
      rw [← Complex.exp_add]
      have : Complex.I * (3 * (γ : ℂ)) + Complex.I * ((Real.pi : ℂ) - 3 * (γ : ℂ)) =
          (Real.pi : ℂ) * Complex.I := by ring
      rw [this, Complex.exp_pi_mul_I]
    calc -(((2 * R_circ * Real.sin (3 * α) : ℝ) : ℂ) * u₁)
        = ((2 * R_circ * Real.sin (3 * α) : ℝ) : ℂ) * (-1) * u₁ := by ring
      _ = ((2 * R_circ * Real.sin (3 * α) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (3 * γ)) * Complex.exp (Complex.I * (Real.pi - 3 * γ))) * u₁ := by
          rw [hexp]
      _ = _ := by ring
  have hPQ : dist P Q = 8 * R_circ * Real.sin α * Real.sin β * Real.sin γ := by
    have h := morley_side_length hR hu₂ hγ hα hβ (by linarith) hCA hCB hP hQ
    linarith [show 8 * R_circ * Real.sin γ * Real.sin α * Real.sin β =
      8 * R_circ * Real.sin α * Real.sin β * Real.sin γ by ring]
  exact ⟨by linarith, by linarith, hPQ⟩

end

end Morley
