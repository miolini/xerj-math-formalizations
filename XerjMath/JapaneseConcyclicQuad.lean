module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace JapaneseConcyclicQuad

open Complex

/-- Incenter of a triangle `A, B, C` in `ℂ` (or any normed/affine space over `ℝ`):
the weighted average `(a • A + b • B + c • C) / (a + b + c)` where `a = ‖B - C‖`,
`b = ‖C - A‖`, `c = ‖A - B‖`. -/
noncomputable def incenter (A B C : ℂ) : ℂ :=
  let a := ‖B - C‖
  let b := ‖C - A‖
  let c := ‖A - B‖
  ((a : ℂ) * A + (b : ℂ) * B + (c : ℂ) * C) / ((a + b + c : ℝ) : ℂ)

private lemma unit_exp_norm (θ : ℝ) : ‖Complex.exp (θ * I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private lemma unit_exp_mul_conj (θ : ℝ) :
    Complex.exp (θ * I) * star (Complex.exp (θ * I)) = 1 := by
  have hstar : star (Complex.exp (θ * I)) = Complex.exp (-(θ * I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_I]
  rw [hstar, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma norm_exp_sub_exp {α β : ℝ} (h0 : α < β) (h2pi : β < α + 2 * Real.pi) :
    ‖Complex.exp (β * I) - Complex.exp (α * I)‖ = 2 * Real.sin ((β - α) / 2) := by
  have hdiff : Complex.exp (β * I) - Complex.exp (α * I) =
      Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * I) * (2 * Real.sin ((β - α) / 2) * I) := by
    have h1 : Complex.exp (β * I) =
        Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * I) * Complex.exp ((((β - α) / 2 : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : Complex.exp (α * I) =
        Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * I) * Complex.exp (((-((β - α) / 2) : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, h2, ← mul_sub]
    congr 1
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hdiff, norm_mul, unit_exp_norm, one_mul, norm_mul, Complex.norm_I, mul_one,
    norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

private lemma side_length_mul_I {α β : ℝ} (h0 : α < β) (h2pi : β < α + 2 * Real.pi) :
    ((‖Complex.exp (β * I) - Complex.exp (α * I)‖ : ℝ) : ℂ) * I =
      Complex.exp ((β / 2) * I) / Complex.exp ((α / 2) * I) -
        Complex.exp ((α / 2) * I) / Complex.exp ((β / 2) * I) := by
  rw [norm_exp_sub_exp h0 h2pi]
  have hsub : Complex.exp ((β / 2) * I) / Complex.exp ((α / 2) * I) -
      Complex.exp ((α / 2) * I) / Complex.exp ((β / 2) * I) =
      Complex.exp ((((β - α) / 2 : ℝ) : ℂ) * I) -
        Complex.exp (((-((β - α) / 2) : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_sub, ← Complex.exp_sub]
    congr 2 <;> push_cast <;> ring
  rw [hsub, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- Explicit half-angle formula for the incenter of a triangle `A = e^{iα}, B = e^{iβ}, C = e^{iγ}`
with `α < β < γ < α + 2π`:
`incenter A B C = e^{i(α+β)/2} + e^{i(β+γ)/2} - e^{i(γ+α)/2}`. -/
theorem incenter_unit_circle {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ)
    (hγα : γ < α + 2 * Real.pi) :
    incenter (Complex.exp (α * I)) (Complex.exp (β * I)) (Complex.exp (γ * I)) =
      Complex.exp (((α + β) / 2) * I) + Complex.exp (((β + γ) / 2) * I) -
        Complex.exp (((γ + α) / 2) * I) := by
  set u := Complex.exp ((α / 2) * I)
  set v := Complex.exp ((β / 2) * I)
  set w := Complex.exp ((γ / 2) * I)
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hv0 : v ≠ 0 := Complex.exp_ne_zero _
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hA : Complex.exp (α * I) = u ^ 2 := by rw [← Complex.exp_natCast_mul]; congr 1; ring
  have hB : Complex.exp (β * I) = v ^ 2 := by rw [← Complex.exp_natCast_mul]; congr 1; ring
  have hC : Complex.exp (γ * I) = w ^ 2 := by rw [← Complex.exp_natCast_mul]; congr 1; ring
  have huv : Complex.exp (((α + β) / 2) * I) = u * v := by rw [← Complex.exp_add]; congr 1; ring
  have hvw : Complex.exp (((β + γ) / 2) * I) = v * w := by rw [← Complex.exp_add]; congr 1; ring
  have hwu : Complex.exp (((γ + α) / 2) * I) = w * u := by rw [← Complex.exp_add]; congr 1; ring
  rw [huv, hvw, hwu]
  set a := ‖Complex.exp (β * I) - Complex.exp (γ * I)‖
  set b := ‖Complex.exp (γ * I) - Complex.exp (α * I)‖
  set c := ‖Complex.exp (α * I) - Complex.exp (β * I)‖
  have ha_pos : 0 < a := by
    dsimp only [a]
    rw [norm_sub_rev, norm_exp_sub_exp hβγ (by linarith)]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hb_pos : 0 < b := by
    dsimp only [b]
    rw [norm_exp_sub_exp (by linarith) hγα]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [norm_sub_rev, norm_exp_sub_exp hαβ (by linarith)]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hsum_ne : ((a + b + c : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : 0 < a + b + c).ne'
  rw [incenter, div_eq_iff hsum_ne]
  apply mul_right_cancel₀ Complex.I_ne_zero
  have haI : (a : ℂ) * I = w / v - v / w := by
    simpa [a, norm_sub_rev] using side_length_mul_I hβγ (by linarith)
  have hbI : (b : ℂ) * I = w / u - u / w := by
    simpa [b] using side_length_mul_I (by linarith) hγα
  have hcI : (c : ℂ) * I = v / u - u / v := by
    simpa [c, norm_sub_rev] using side_length_mul_I hαβ (by linarith)
  calc
    ((a : ℂ) * Complex.exp (α * I) + (b : ℂ) * Complex.exp (β * I) +
        (c : ℂ) * Complex.exp (γ * I)) * I
        = ((a : ℂ) * u ^ 2 + (b : ℂ) * v ^ 2 + (c : ℂ) * w ^ 2) * I := by rw [hA, hB, hC]
    _ = ((a : ℂ) * I) * u ^ 2 + ((b : ℂ) * I) * v ^ 2 + ((c : ℂ) * I) * w ^ 2 := by ring
    _ = (w / v - v / w) * u ^ 2 + (w / u - u / w) * v ^ 2 + (v / u - u / v) * w ^ 2 := by
        rw [haI, hbI, hcI]
    _ = (u * v + v * w - w * u) * ((w / v - v / w) + (w / u - u / w) + (v / u - u / v)) := by
        field_simp [hu0, hv0, hw0]
        ring
    _ = (u * v + v * w - w * u) * ((a : ℂ) * I + (b : ℂ) * I + (c : ℂ) * I) := by
        rw [haI, hbI, hcI]
    _ = (u * v + v * w - w * u) * ((a + b + c : ℝ) : ℂ) * I := by
        push_cast
        ring

/-- **Japanese theorem for concyclic quadrilaterals** (unit-circle version):
Given four points `A, B, C, D` in cyclic order `α < β < γ < δ < α + 2π` on the unit circle,
the four incenters `I₁, I₂, I₃, I₄` of `△ABC, △BCD, △CDA, △DAB` form a rectangle:
1. `I₁ + I₃ = I₂ + I₄` (diagonals bisect each other),
2. `⟪I₂ - I₁, I₄ - I₁⟫_ℝ = 0` (adjacent sides are perpendicular),
3. `dist I₁ I₃ = dist I₂ I₄` (diagonals have equal length). -/
theorem japanese_theorem_unit_circle {α β γ δ : ℝ}
    (hαβ : α < β) (hβγ : β < γ) (hγδ : γ < δ) (hδα : δ < α + 2 * Real.pi) :
    let A := Complex.exp (α * I)
    let B := Complex.exp (β * I)
    let C := Complex.exp (γ * I)
    let D := Complex.exp (δ * I)
    let I₁ := incenter A B C
    let I₂ := incenter B C D
    let I₃ := incenter C D A
    let I₄ := incenter D A B
    I₁ + I₃ = I₂ + I₄ ∧
      @inner ℝ ℂ _ (I₂ - I₁) (I₄ - I₁) = 0 ∧
      dist I₁ I₃ = dist I₂ I₄ := by
  intro A B C D I₁ I₂ I₃ I₄
  set u := Complex.exp ((α / 2) * I)
  set v := Complex.exp ((β / 2) * I)
  set w := Complex.exp ((γ / 2) * I)
  set z := Complex.exp ((δ / 2) * I)
  have hI₁ : I₁ = u * v + v * w - w * u := by
    have h := incenter_unit_circle hαβ hβγ (by linarith)
    have h1 : Complex.exp (((α + β) / 2) * I) = u * v := by rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (((β + γ) / 2) * I) = v * w := by rw [← Complex.exp_add]; congr 1; ring
    have h3 : Complex.exp (((γ + α) / 2) * I) = w * u := by rw [← Complex.exp_add]; congr 1; ring
    rw [h1, h2, h3] at h
    exact h
  have hI₂ : I₂ = v * w + w * z - z * v := by
    have h := incenter_unit_circle hβγ hγδ (by linarith)
    have h1 : Complex.exp (((β + γ) / 2) * I) = v * w := by rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (((γ + δ) / 2) * I) = w * z := by rw [← Complex.exp_add]; congr 1; ring
    have h3 : Complex.exp (((δ + β) / 2) * I) = z * v := by rw [← Complex.exp_add]; congr 1; ring
    rw [h1, h2, h3] at h
    exact h
  have hI₃ : I₃ = w * z - z * u + u * w := by
    have hA' : Complex.exp (((α + 2 * Real.pi : ℝ) : ℂ) * I) = A := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hu' : Complex.exp ((((α + 2 * Real.pi : ℝ) : ℂ) / 2) * I) = -u := by
      have : (((α + 2 * Real.pi : ℝ) : ℂ) / 2) * I = (α / 2) * I + Real.pi * I := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    have h := incenter_unit_circle hγδ hδα (by linarith)
    rw [hA'] at h
    have h1 : Complex.exp (((γ + δ) / 2) * I) = w * z := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (((δ + ((α + 2 * Real.pi : ℝ) : ℂ)) / 2) * I) = z * (-u) := by
      rw [← hu', ← Complex.exp_add]; congr 1; ring
    have h3 : Complex.exp (((((α + 2 * Real.pi : ℝ) : ℂ) + γ) / 2) * I) = (-u) * w := by
      rw [← hu', ← Complex.exp_add]; congr 1; ring
    rw [h1, h2, h3] at h
    simpa [I₃, C, D, A] using h.trans (by ring)
  have hI₄ : I₄ = -z * u + u * v + v * z := by
    have hA' : Complex.exp (((α + 2 * Real.pi : ℝ) : ℂ) * I) = A := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hB' : Complex.exp (((β + 2 * Real.pi : ℝ) : ℂ) * I) = B := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hu' : Complex.exp ((((α + 2 * Real.pi : ℝ) : ℂ) / 2) * I) = -u := by
      have : (((α + 2 * Real.pi : ℝ) : ℂ) / 2) * I = (α / 2) * I + Real.pi * I := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    have hv' : Complex.exp ((((β + 2 * Real.pi : ℝ) : ℂ) / 2) * I) = -v := by
      have : (((β + 2 * Real.pi : ℝ) : ℂ) / 2) * I = (β / 2) * I + Real.pi * I := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    have h := incenter_unit_circle hδα (by linarith : α + 2 * Real.pi < β + 2 * Real.pi) (by linarith)
    rw [hA', hB'] at h
    have h1 : Complex.exp (((δ + ((α + 2 * Real.pi : ℝ) : ℂ)) / 2) * I) = z * (-u) := by
      rw [← hu', ← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (((((α + 2 * Real.pi : ℝ) : ℂ) + ((β + 2 * Real.pi : ℝ) : ℂ)) / 2) * I) =
        (-u) * (-v) := by
      rw [← hu', ← hv', ← Complex.exp_add]; congr 1; ring
    have h3 : Complex.exp (((((β + 2 * Real.pi : ℝ) : ℂ) + δ) / 2) * I) = (-v) * z := by
      rw [← hv', ← Complex.exp_add]; congr 1; ring
    rw [h1, h2, h3] at h
    simpa [I₄, D, A, B] using h.trans (by ring)
  have hmid : I₁ + I₃ = I₂ + I₄ := by
    rw [hI₁, hI₂, hI₃, hI₄]
    ring
  have horth : @inner ℝ ℂ _ (I₂ - I₁) (I₄ - I₁) = 0 := by
    have hd21 : I₂ - I₁ = (w - v) * (z + u) := by rw [hI₁, hI₂]; ring
    have hd41 : I₄ - I₁ = (v - u) * (z - w) := by rw [hI₁, hI₄]; ring
    have hu_conj : star u * u = 1 := by simpa [u, mul_comm] using unit_exp_mul_conj (α / 2)
    have hv_conj : star v * v = 1 := by simpa [v, mul_comm] using unit_exp_mul_conj (β / 2)
    have hw_conj : star w * w = 1 := by simpa [w, mul_comm] using unit_exp_mul_conj (γ / 2)
    have hz_conj : star z * z = 1 := by simpa [z, mul_comm] using unit_exp_mul_conj (δ / 2)
    let ξ := (I₂ - I₁) * star (I₄ - I₁)
    have hξ : star ξ = -ξ := by
      simp only [ξ, hd21, hd41, star_mul, star_sub, star_add, star_star]
      have hsu : star u = u⁻¹ := eq_inv_of_mul_eq_one_left hu_conj
      have hsv : star v = v⁻¹ := eq_inv_of_mul_eq_one_left hv_conj
      have hsw : star w = w⁻¹ := eq_inv_of_mul_eq_one_left hw_conj
      have hsz : star z = z⁻¹ := eq_inv_of_mul_eq_one_left hz_conj
      have hu0 : u ≠ 0 := Complex.exp_ne_zero _
      have hv0 : v ≠ 0 := Complex.exp_ne_zero _
      have hw0 : w ≠ 0 := Complex.exp_ne_zero _
      have hz0 : z ≠ 0 := Complex.exp_ne_zero _
      rw [hsu, hsv, hsw, hsz]
      field_simp [hu0, hv0, hw0, hz0]
      ring
    have hre : ξ.re = 0 := by
      have hconj := congrArg Complex.re hξ
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hconj
      linarith
    rw [real_inner_comm, Complex.inner]
    simpa [ξ] using hre
  have hdiag : dist I₁ I₃ = dist I₂ I₄ := by
    have h31 : I₃ - I₁ = (I₂ - I₁) + (I₄ - I₁) := by
      rw [eq_sub_iff_add_eq.mpr hmid.symm]
      ring
    have h24 : I₂ - I₄ = (I₂ - I₁) - (I₄ - I₁) := by ring
    have hnorm : ‖I₃ - I₁‖ ^ 2 = ‖I₂ - I₄‖ ^ 2 := by
      calc ‖I₃ - I₁‖ ^ 2
          = ‖(I₂ - I₁) + (I₄ - I₁)‖ ^ 2 := by rw [h31]
        _ = ‖I₂ - I₁‖ ^ 2 + 2 * @inner ℝ ℂ _ (I₂ - I₁) (I₄ - I₁) + ‖I₄ - I₁‖ ^ 2 :=
            norm_add_sq_real _ _
        _ = ‖I₂ - I₁‖ ^ 2 - 2 * @inner ℝ ℂ _ (I₂ - I₁) (I₄ - I₁) + ‖I₄ - I₁‖ ^ 2 := by
            rw [horth]; ring
        _ = ‖(I₂ - I₁) - (I₄ - I₁)‖ ^ 2 := (norm_sub_sq_real _ _).symm
        _ = ‖I₂ - I₄‖ ^ 2 := by rw [h24]
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev I₁ I₃]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm
  exact ⟨hmid, horth, hdiag⟩

/-- **Japanese theorem for concyclic quadrilaterals** (general circle `c + r • e^{iθ}`):
For any circle with center `c : ℂ` and positive radius `r > 0`, and four points in cyclic order
`α < β < γ < δ < α + 2π`, the four incenters form a rectangle. -/
theorem japanese_theorem_circle (c : ℂ) {r : ℝ} (hr : 0 < r) {α β γ δ : ℝ}
    (hαβ : α < β) (hβγ : β < γ) (hγδ : γ < δ) (hδα : δ < α + 2 * Real.pi) :
    let A := c + (r : ℂ) * Complex.exp (α * I)
    let B := c + (r : ℂ) * Complex.exp (β * I)
    let C := c + (r : ℂ) * Complex.exp (γ * I)
    let D := c + (r : ℂ) * Complex.exp (δ * I)
    let I₁ := incenter A B C
    let I₂ := incenter B C D
    let I₃ := incenter C D A
    let I₄ := incenter D A B
    I₁ + I₃ = I₂ + I₄ ∧
      @inner ℝ ℂ _ (I₂ - I₁) (I₄ - I₁) = 0 ∧
      dist I₁ I₃ = dist I₂ I₄ := by
  intro A B C D I₁ I₂ I₃ I₄
  have hscale : ∀ P Q R : ℂ, P ≠ Q →
      incenter (c + (r : ℂ) * P) (c + (r : ℂ) * Q) (c + (r : ℂ) * R) =
        c + (r : ℂ) * incenter P Q R := by
    intro P Q R hPQ
    simp only [incenter]
    have hsub1 : (c + (r : ℂ) * Q) - (c + (r : ℂ) * R) = (r : ℂ) * (Q - R) := by ring
    have hsub2 : (c + (r : ℂ) * R) - (c + (r : ℂ) * P) = (r : ℂ) * (R - P) := by ring
    have hsub3 : (c + (r : ℂ) * P) - (c + (r : ℂ) * Q) = (r : ℂ) * (P - Q) := by ring
    rw [hsub1, hsub2, hsub3, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    have hPQ_pos : 0 < ‖P - Q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPQ)
    have hsum_pos : 0 < ‖Q - R‖ + ‖R - P‖ + ‖P - Q‖ := by
      linarith [norm_nonneg (Q - R), norm_nonneg (R - P)]
    have hsum_ne : ((‖Q - R‖ + ‖R - P‖ + ‖P - Q‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsum_pos.ne'
    have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    set S : ℂ := ((‖Q - R‖ + ‖R - P‖ + ‖P - Q‖ : ℝ) : ℂ)
    have hnum : (↑(r * ‖Q - R‖) * (c + ↑r * P) + ↑(r * ‖R - P‖) * (c + ↑r * Q) +
        ↑(r * ‖P - Q‖) * (c + ↑r * R)) =
        (r : ℂ) * (S * c + (r : ℂ) * (↑‖Q - R‖ * P + ↑‖R - P‖ * Q + ↑‖P - Q‖ * R)) := by
      simp only [S]
      push_cast
      ring
    have hden : (↑(r * ‖Q - R‖ + r * ‖R - P‖ + r * ‖P - Q‖) : ℂ) = (r : ℂ) * S := by
      simp only [S]
      push_cast
      ring
    rw [hnum, hden, mul_div_mul_left _ _ hr_ne, add_div, mul_div_cancel_left₀ _ hsum_ne, mul_div_assoc]
  have hexp_ne : ∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ → θ₂ < θ₁ + 2 * Real.pi →
      Complex.exp (θ₁ * I) ≠ Complex.exp (θ₂ * I) := by
    intro θ₁ θ₂ h12 h21 h
    have hnorm : ‖Complex.exp (θ₂ * I) - Complex.exp (θ₁ * I)‖ = 0 := by rw [← h, sub_self, norm_zero]
    rw [norm_exp_sub_exp h12 h21] at hnorm
    have hsin : 0 < Real.sin ((θ₂ - θ₁) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  obtain ⟨hmid, horth, hdiag⟩ := japanese_theorem_unit_circle hαβ hβγ hγδ hδα
  have hI₁ : I₁ = c + (r : ℂ) * incenter (Complex.exp (α * I)) (Complex.exp (β * I)) (Complex.exp (γ * I)) :=
    hscale _ _ _ (hexp_ne α β hαβ (by linarith))
  have hI₂ : I₂ = c + (r : ℂ) * incenter (Complex.exp (β * I)) (Complex.exp (γ * I)) (Complex.exp (δ * I)) :=
    hscale _ _ _ (hexp_ne β γ hβγ (by linarith))
  have hI₃ : I₃ = c + (r : ℂ) * incenter (Complex.exp (γ * I)) (Complex.exp (δ * I)) (Complex.exp (α * I)) :=
    hscale _ _ _ (hexp_ne γ δ hγδ (by linarith))
  have hI₄ : I₄ = c + (r : ℂ) * incenter (Complex.exp (δ * I)) (Complex.exp (α * I)) (Complex.exp (β * I)) :=
    hscale _ _ _ (fun h => hexp_ne α δ (by linarith) hδα h.symm)
  rw [hI₁, hI₂, hI₃, hI₄]
  refine ⟨?_, ?_, ?_⟩
  · have hrmid : (r : ℂ) * (incenter (Complex.exp (α * I)) (Complex.exp (β * I)) (Complex.exp (γ * I)) +
        incenter (Complex.exp (γ * I)) (Complex.exp (δ * I)) (Complex.exp (α * I))) =
        (r : ℂ) * (incenter (Complex.exp (β * I)) (Complex.exp (γ * I)) (Complex.exp (δ * I)) +
        incenter (Complex.exp (δ * I)) (Complex.exp (α * I)) (Complex.exp (β * I))) :=
      congrArg ((r : ℂ) * ·) hmid
    linear_combination hrmid
  · have hsub1 : (c + (r : ℂ) * incenter (Complex.exp (β * I)) (Complex.exp (γ * I)) (Complex.exp (δ * I))) -
        (c + (r : ℂ) * incenter (Complex.exp (α * I)) (Complex.exp (β * I)) (Complex.exp (γ * I))) =
        r • (incenter (Complex.exp (β * I)) (Complex.exp (γ * I)) (Complex.exp (δ * I)) -
          incenter (Complex.exp (α * I)) (Complex.exp (β * I)) (Complex.exp (γ * I))) := by
      simp [Complex.real_smul]; ring
    have hsub2 : (c + (r : ℂ) * incenter (Complex.exp (δ * I)) (Complex.exp (α * I)) (Complex.exp (β * I))) -
        (c + (r : ℂ) * incenter (Complex.exp (α * I)) (Complex.exp (β * I)) (Complex.exp (γ * I))) =
        r • (incenter (Complex.exp (δ * I)) (Complex.exp (α * I)) (Complex.exp (β * I)) -
          incenter (Complex.exp (α * I)) (Complex.exp (β * I)) (Complex.exp (γ * I))) := by
      simp [Complex.real_smul]; ring
    rw [hsub1, hsub2, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  · simp only [dist_eq_norm]
    have hs1 : (c + (r : ℂ) * incenter (Complex.exp (α * I)) (Complex.exp (β * I)) (Complex.exp (γ * I))) -
        (c + (r : ℂ) * incenter (Complex.exp (γ * I)) (Complex.exp (δ * I)) (Complex.exp (α * I))) =
        (r : ℂ) * (incenter (Complex.exp (α * I)) (Complex.exp (β * I)) (Complex.exp (γ * I)) -
          incenter (Complex.exp (γ * I)) (Complex.exp (δ * I)) (Complex.exp (α * I))) := by ring
    have hs2 : (c + (r : ℂ) * incenter (Complex.exp (β * I)) (Complex.exp (γ * I)) (Complex.exp (δ * I))) -
        (c + (r : ℂ) * incenter (Complex.exp (δ * I)) (Complex.exp (α * I)) (Complex.exp (β * I))) =
        (r : ℂ) * (incenter (Complex.exp (β * I)) (Complex.exp (γ * I)) (Complex.exp (δ * I)) -
          incenter (Complex.exp (δ * I)) (Complex.exp (α * I)) (Complex.exp (β * I))) := by ring
    rw [hs1, hs2, norm_mul, norm_mul]
    congr 1
    simpa [dist_eq_norm] using hdiag

end JapaneseConcyclicQuad
