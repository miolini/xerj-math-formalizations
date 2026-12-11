module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marden's theorem

This file proves **Marden's theorem** (`Q1568612` in the Xerj Math observatory):
for a complex cubic polynomial `p(z) = (z - z₁)(z - z₂)(z - z₃)` whose roots `z₁, z₂, z₃ : ℂ`
are non-collinear, the roots `f₁, f₂ : ℂ` of `p'` are the foci of the Steiner inellipse of the
triangle `z₁ z₂ z₃` — the unique ellipse inscribed in the triangle and tangent to its three sides
at their midpoints `m₁₂ = (z₁ + z₂) / 2`, `m₂₃ = (z₂ + z₃) / 2`, `m₃₁ = (z₃ + z₁) / 2`.

* `Marden.marden_midpoints_equidistant`: the three midpoints `m₁₂, m₂₃, m₃₁` lie on the same
  ellipse with foci `f₁, f₂`, i.e., `dist m₁₂ f₁ + dist m₁₂ f₂ = dist m₂₃ f₁ + dist m₂₃ f₂` and
  `dist m₂₃ f₁ + dist m₂₃ f₂ = dist m₃₁ f₁ + dist m₃₁ f₂`.
* `Marden.marden_tangent_midpoint`: the ellipse with foci `f₁, f₂` through `m₁₂` is strictly
  tangent to the side line through `z₁, z₂` at `m₁₂`, i.e., for every point
  `w = AffineMap.lineMap z₁ z₂ t` (`t : ℝ`) with `w ≠ m₁₂`,
  `dist m₁₂ f₁ + dist m₁₂ f₂ < dist w f₁ + dist w f₂`.
* `Marden.marden_theorem`: combined statement asserting both equal focal-distance sums at all
  three midpoints and strict tangency to all three side lines at their respective midpoints.
-/

open Polynomial

namespace Marden

section Private

private lemma foci_sum_and_prod {z₁ z₂ z₃ f₁ f₂ : ℂ}
    (hderiv : Polynomial.derivative ((X - C z₁) * (X - C z₂) * (X - C z₃)) =
      C 3 * (X - C f₁) * (X - C f₂)) :
    3 * (f₁ + f₂) = 2 * (z₁ + z₂ + z₃) ∧
      3 * (f₁ * f₂) = z₁ * z₂ + z₂ * z₃ + z₃ * z₁ := by
  have h0 := congrArg (Polynomial.eval 0) hderiv
  have h1 := congrArg (Polynomial.eval 1) hderiv
  have hm1 := congrArg (Polynomial.eval (-1)) hderiv
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, mul_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at h0 h1 hm1
  constructor
  · linear_combination (h1 - hm1) / 2
  · linear_combination -h0

private lemma sq_sum_dist_centered {z₁ z₂ z₃ c : ℂ}
    (hsum : z₁ + z₂ + z₃ = 0)
    (hc : c ^ 2 = (z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2) / 6) :
    (dist ((z₁ + z₂) / 2) c + dist ((z₁ + z₂) / 2) (-c)) ^ 2 =
      (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2) / 3 + 2 * ‖c‖ ^ 2 := by
  set m : ℂ := (z₁ + z₂) / 2
  have hm : m = -z₃ / 2 := by
    dsimp [m]
    linear_combination hsum / 2
  have hprod : m ^ 2 - c ^ 2 = -(z₁ - z₂) ^ 2 / 12 := by
    rw [hm, hc]
    linear_combination ((z₃ - z₁ - z₂) / 12) * hsum
  have hnorm_prod : ‖m - c‖ * ‖m + c‖ = ‖z₁ - z₂‖ ^ 2 / 12 := by
    calc
      ‖m - c‖ * ‖m + c‖ = ‖(m - c) * (m + c)‖ := (norm_mul _ _).symm
      _ = ‖m ^ 2 - c ^ 2‖ := by ring_nf
      _ = ‖-(z₁ - z₂) ^ 2 / 12‖ := by rw [hprod]
      _ = ‖z₁ - z₂‖ ^ 2 / 12 := by
        rw [norm_div, norm_neg, norm_pow, show ‖(12 : ℂ)‖ = 12 by norm_num]
  have hpara1 : ‖m - c‖ ^ 2 + ‖m + c‖ ^ 2 = 2 * ‖m‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    ring
  have hpara2 : ‖z₁ + z₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 = 2 * ‖z₁‖ ^ 2 + 2 * ‖z₂‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    ring
  have hm_norm : ‖m‖ ^ 2 = ‖z₃‖ ^ 2 / 4 := by
    rw [hm, norm_div, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
    ring
  have hz3_norm : ‖z₁ + z₂‖ ^ 2 = ‖z₃‖ ^ 2 := by
    have : z₁ + z₂ = -z₃ := by linear_combination hsum
    rw [this, norm_neg]
  rw [dist_eq_norm, dist_eq_norm, sub_neg_eq_add]
  linear_combination hpara1 + 2 * hnorm_prod + 2 * hm_norm + hpara2 / 6 - hz3_norm / 6

private lemma strict_tangent_centered {z₁ z₂ z₃ c : ℂ}
    (hncol : ¬ Collinear ℝ ({z₁, z₂, z₃} : Set ℂ))
    (hsum : z₁ + z₂ + z₃ = 0)
    (hc : c ^ 2 = (z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2) / 6)
    {t : ℝ} (ht : t ≠ 0) :
    dist ((z₁ + z₂) / 2) c + dist ((z₁ + z₂) / 2) (-c) <
      dist ((z₁ + z₂) / 2 + (t : ℂ) * (z₂ - z₁)) c +
        dist ((z₁ + z₂) / 2 + (t : ℂ) * (z₂ - z₁)) (-c) := by
  set m : ℂ := (z₁ + z₂) / 2
  set d : ℂ := z₂ - z₁
  have hd : d ≠ 0 := by
    intro hd0
    apply hncol
    have hz : z₁ = z₂ := by linear_combination -hd0
    have hset : ({z₁, z₂, z₃} : Set ℂ) = {z₂, z₃} := by ext x; simp [hz]
    rw [hset]
    exact collinear_pair ℝ z₂ z₃
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  set u : ℂ := (m - c) / d
  set v : ℂ := (m + c) / d
  have hm : m = -z₃ / 2 := by
    dsimp [m]; linear_combination hsum / 2
  have huv : u * v = -1 / 12 := by
    have hprod : m ^ 2 - c ^ 2 = -d ^ 2 / 12 := by
      rw [hm, hc]; dsimp [d]
      linear_combination ((z₃ - z₁ - z₂) / 12) * hsum
    dsimp [u, v]
    field_simp [hd]
    linear_combination 12 * hprod
  have hu0 : u ≠ 0 := by
    intro h; rw [h, zero_mul] at huv; norm_num at huv
  have him_uv : (u + v).im ≠ 0 := by
    intro him0
    apply hncol
    have huv_sum : u + v = -z₃ / d := by
      dsimp [u, v]
      rw [← add_div, show (m - c) + (m + c) = 2 * m by ring, hm]
      ring
    set r : ℝ := (u + v).re
    have huv_real : u + v = (r : ℂ) := by
      apply Complex.ext
      · simp [r]
      · simpa using him0
    have hz3_eq : z₃ = -(r : ℂ) * d := by
      have : -z₃ / d = (r : ℂ) := huv_sum.symm.trans huv_real
      have hmul := congrArg (· * d) this
      rw [div_mul_cancel₀ _ hd] at hmul
      linear_combination -hmul
    rw [collinear_iff_of_mem (show z₁ ∈ ({z₁, z₂, z₃} : Set ℂ) by simp)]
    refine ⟨d, fun p hp => ?_⟩
    rcases hp with hp | hp | hp
    · exact ⟨0, by simp [hp]⟩
    · exact ⟨1, by simp [hp, d]⟩
    · refine ⟨(1 - 3 * r) / 2, ?_⟩
      rw [hp]
      change z₃ = (((1 - 3 * r) / 2 : ℝ) : ℂ) * d + z₁
      push_cast
      dsimp [d] at hz3_eq ⊢
      linear_combination (3 * hz3_eq - hsum) / 2
  set za : ℂ := u + (t : ℂ)
  set zb : ℂ := -(starRingEnd ℂ v) - (t : ℂ)
  have hza_norm : ‖za‖ = ‖u + (t : ℂ)‖ := rfl
  have hzb_norm : ‖zb‖ = ‖v + (t : ℂ)‖ := by
    have hconj : zb = -(starRingEnd ℂ (v + (t : ℂ))) := by
      simp [zb, map_add, Complex.conj_ofReal]
      ring
    rw [hconj, norm_neg, Complex.norm_conj]
  have hsum_norm : ‖za + zb‖ = ‖u‖ + ‖v‖ := by
    have hzab : za + zb = u - starRingEnd ℂ v := by dsimp [za, zb]; ring
    have hconj_uv : starRingEnd ℂ u * starRingEnd ℂ v = -1 / 12 := by
      have := congrArg (starRingEnd ℂ) huv
      simpa [map_mul, map_div₀, map_neg, map_one, map_ofNat] using this
    have hu_norm_sq : u * starRingEnd ℂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hv_bar : -(starRingEnd ℂ v) = (((‖v‖ / ‖u‖ : ℝ) : ℂ)) * u := by
      have hnorm_uv : ‖u‖ * ‖v‖ = 1 / 12 := by
        calc
          ‖u‖ * ‖v‖ = ‖u * v‖ := (norm_mul _ _).symm
          _ = ‖(-1 / 12 : ℂ)‖ := by rw [huv]
          _ = 1 / 12 := by norm_num
      have hu_pos : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
      have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) * (-(starRingEnd ℂ v)) = (1 / 12 : ℂ) * u := by
        calc
          ((‖u‖ ^ 2 : ℝ) : ℂ) * (-(starRingEnd ℂ v))
            = u * (-(starRingEnd ℂ u * starRingEnd ℂ v)) := by
              rw [← hu_norm_sq]; ring
          _ = u * (1 / 12 : ℂ) := by rw [hconj_uv]; ring
          _ = (1 / 12 : ℂ) * u := by ring
      have h2 : ((‖u‖ ^ 2 : ℝ) : ℂ) * (((‖v‖ / ‖u‖ : ℝ) : ℂ) * u) = (1 / 12 : ℂ) * u := by
        have hreal : ‖u‖ ^ 2 * (‖v‖ / ‖u‖) = 1 / 12 := by
          field_simp [hu_pos]
          linarith
        have hcast : (((‖u‖ ^ 2 * (‖v‖ / ‖u‖) : ℝ) : ℂ)) = (1 / 12 : ℂ) := by
          rw [hreal]; push_cast; rfl
        rw [← mul_assoc, ← Complex.ofReal_mul, hcast]
      have hu2_ne : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 hu_pos
      exact mul_left_cancel₀ hu2_ne (h1.trans h2.symm)
    rw [hzab, sub_eq_add_neg, hv_bar,
      show u + (((‖v‖ / ‖u‖ : ℝ) : ℂ)) * u = (((1 + ‖v‖ / ‖u‖ : ℝ) : ℂ)) * u by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hu_pos : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
    field_simp [hu_pos]
  have hprod_za_zb : za * starRingEnd ℂ zb = 1 / 12 - (t : ℂ) * (u + v) - (t : ℂ) ^ 2 := by
    have hzb_bar : starRingEnd ℂ zb = -v - (t : ℂ) := by
      simp [zb, map_sub, map_neg, Complex.conj_ofReal]
    rw [hzb_bar]
    dsimp [za]
    linear_combination -huv
  have him_prod : (za * starRingEnd ℂ zb).im ≠ 0 := by
    rw [hprod_za_zb]
    have him_eq : (1 / 12 - (t : ℂ) * (u + v) - (t : ℂ) ^ 2).im = -t * (u + v).im := by
      simp [Complex.sub_im, Complex.mul_im, sq]
    rw [him_eq]
    exact mul_ne_zero (neg_ne_zero.mpr ht) him_uv
  have hre_lt : (za * starRingEnd ℂ zb).re < ‖za‖ * ‖zb‖ := by
    have hnorm_sq : (za * starRingEnd ℂ zb).re ^ 2 + (za * starRingEnd ℂ zb).im ^ 2 =
        (‖za‖ * ‖zb‖) ^ 2 := by
      have h1 := Complex.normSq_apply (za * starRingEnd ℂ zb)
      rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj] at h1
      linarith [sq (za * starRingEnd ℂ zb).re, sq (za * starRingEnd ℂ zb).im]
    have him_pos : 0 < (za * starRingEnd ℂ zb).im ^ 2 := sq_pos_of_ne_zero him_prod
    nlinarith [norm_nonneg za, norm_nonneg zb, mul_nonneg (norm_nonneg za) (norm_nonneg zb)]
  have hsq_lt : (‖u‖ + ‖v‖) ^ 2 < (‖za‖ + ‖zb‖) ^ 2 := by
    have hsum_sq : ‖za + zb‖ ^ 2 = ‖za‖ ^ 2 + ‖zb‖ ^ 2 + 2 * (za * starRingEnd ℂ zb).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [← hsum_norm, hsum_sq]
    linarith
  have huv_lt : ‖u‖ + ‖v‖ < ‖u + (t : ℂ)‖ + ‖v + (t : ℂ)‖ := by
    rw [← hza_norm, ← hzb_norm]
    nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg za, norm_nonneg zb]
  have hmul_lt : ‖d‖ * (‖u‖ + ‖v‖) < ‖d‖ * (‖u + (t : ℂ)‖ + ‖v + (t : ℂ)‖) :=
    mul_lt_mul_of_pos_left huv_lt hd_pos
  have hlhs : ‖d‖ * (‖u‖ + ‖v‖) = dist m c + dist m (-c) := by
    rw [mul_add, ← norm_mul, ← norm_mul]
    dsimp [u, v]
    rw [mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hd, dist_eq_norm, dist_eq_norm, sub_neg_eq_add]
  have hrhs : ‖d‖ * (‖u + (t : ℂ)‖ + ‖v + (t : ℂ)‖) =
      dist (m + (t : ℂ) * d) c + dist (m + (t : ℂ) * d) (-c) := by
    rw [mul_add, ← norm_mul, ← norm_mul]
    have h1 : d * (u + (t : ℂ)) = m + (t : ℂ) * d - c := by
      dsimp [u]; field_simp [hd]; ring
    have h2 : d * (v + (t : ℂ)) = m + (t : ℂ) * d + c := by
      dsimp [v]; field_simp [hd]; ring
    rw [h1, h2, dist_eq_norm, dist_eq_norm, sub_neg_eq_add]
  linarith

private lemma centered_params {z₁ z₂ z₃ f₁ f₂ : ℂ}
    (hderiv : Polynomial.derivative ((X - C z₁) * (X - C z₂) * (X - C z₃)) =
      C 3 * (X - C f₁) * (X - C f₂)) :
    let g : ℂ := (z₁ + z₂ + z₃) / 3
    (z₁ - g) + (z₂ - g) + (z₃ - g) = 0 ∧
      f₂ - g = -(f₁ - g) ∧
      (f₁ - g) ^ 2 = ((z₁ - g) ^ 2 + (z₂ - g) ^ 2 + (z₃ - g) ^ 2) / 6 := by
  obtain ⟨hsum, hprod⟩ := foci_sum_and_prod hderiv
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination hsum / 3
  · linear_combination (f₁ / 3) * hsum - hprod / 3

private lemma dist_translate (a b g : ℂ) : dist (a - g) (b - g) = dist a b := by
  simp [dist_eq_norm]

private lemma not_collinear_translate {z₁ z₂ z₃ : ℂ}
    (hncol : ¬ Collinear ℝ ({z₁, z₂, z₃} : Set ℂ)) (g : ℂ) :
    ¬ Collinear ℝ ({z₁ - g, z₂ - g, z₃ - g} : Set ℂ) := by
  intro hcol
  apply hncol
  rw [collinear_iff_of_mem (show z₁ - g ∈ ({z₁ - g, z₂ - g, z₃ - g} : Set ℂ) by simp)] at hcol
  rcases hcol with ⟨v, hv⟩
  rw [collinear_iff_of_mem (show z₁ ∈ ({z₁, z₂, z₃} : Set ℂ) by simp)]
  refine ⟨v, fun p hp => ?_⟩
  rcases hp with hp | hp | hp
  · exact ⟨0, by simp [hp]⟩
  · obtain ⟨r, hr⟩ := hv (z₂ - g) (by simp)
    exact ⟨r, by rw [hp]; change z₂ = (r : ℂ) * v + z₁; change z₂ - g = (r : ℂ) * v + (z₁ - g) at hr; linear_combination hr⟩
  · obtain ⟨r, hr⟩ := hv (z₃ - g) (by simp)
    exact ⟨r, by rw [hp]; change z₃ = (r : ℂ) * v + z₁; change z₃ - g = (r : ℂ) * v + (z₁ - g) at hr; linear_combination hr⟩

end Private

public section

/-- **Marden's theorem** (equal focal-distance sums at the three midpoints): for any cubic
polynomial `p(z) = (z - z₁)(z - z₂)(z - z₃)` over `ℂ` whose derivative has roots `f₁, f₂`, the
three side midpoints `m₁₂ = (z₁ + z₂) / 2`, `m₂₃ = (z₂ + z₃) / 2`, `m₃₁ = (z₃ + z₁) / 2` all have
the same sum of distances to the two foci `f₁, f₂`. -/
theorem marden_midpoints_equidistant {z₁ z₂ z₃ f₁ f₂ : ℂ}
    (hderiv : Polynomial.derivative ((X - C z₁) * (X - C z₂) * (X - C z₃)) =
      C 3 * (X - C f₁) * (X - C f₂)) :
    dist ((z₁ + z₂) / 2) f₁ + dist ((z₁ + z₂) / 2) f₂ =
        dist ((z₂ + z₃) / 2) f₁ + dist ((z₂ + z₃) / 2) f₂ ∧
      dist ((z₂ + z₃) / 2) f₁ + dist ((z₂ + z₃) / 2) f₂ =
        dist ((z₃ + z₁) / 2) f₁ + dist ((z₃ + z₁) / 2) f₂ := by
  set g : ℂ := (z₁ + z₂ + z₃) / 3
  obtain ⟨hsum, hf2, hc⟩ := centered_params hderiv
  set w₁ : ℂ := z₁ - g
  set w₂ : ℂ := z₂ - g
  set w₃ : ℂ := z₃ - g
  set c : ℂ := f₁ - g
  have h12 : (dist ((z₁ + z₂) / 2) f₁ + dist ((z₁ + z₂) / 2) f₂) ^ 2 =
      (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 + ‖w₃‖ ^ 2) / 3 + 2 * ‖c‖ ^ 2 := by
    have hm : (z₁ + z₂) / 2 - g = (w₁ + w₂) / 2 := by dsimp [w₁, w₂]; ring
    rw [← dist_translate ((z₁ + z₂) / 2) f₁ g, ← dist_translate ((z₁ + z₂) / 2) f₂ g, hm, hf2]
    exact sq_sum_dist_centered hsum hc
  have h23 : (dist ((z₂ + z₃) / 2) f₁ + dist ((z₂ + z₃) / 2) f₂) ^ 2 =
      (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 + ‖w₃‖ ^ 2) / 3 + 2 * ‖c‖ ^ 2 := by
    have hm : (z₂ + z₃) / 2 - g = (w₂ + w₃) / 2 := by dsimp [w₂, w₃]; ring
    rw [← dist_translate ((z₂ + z₃) / 2) f₁ g, ← dist_translate ((z₂ + z₃) / 2) f₂ g, hm, hf2]
    have hsum' : w₂ + w₃ + w₁ = 0 := by linear_combination hsum
    have hc' : c ^ 2 = (w₂ ^ 2 + w₃ ^ 2 + w₁ ^ 2) / 6 := by linear_combination hc
    have := sq_sum_dist_centered hsum' hc'
    linarith
  have h31 : (dist ((z₃ + z₁) / 2) f₁ + dist ((z₃ + z₁) / 2) f₂) ^ 2 =
      (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 + ‖w₃‖ ^ 2) / 3 + 2 * ‖c‖ ^ 2 := by
    have hm : (z₃ + z₁) / 2 - g = (w₃ + w₁) / 2 := by dsimp [w₃, w₁]; ring
    rw [← dist_translate ((z₃ + z₁) / 2) f₁ g, ← dist_translate ((z₃ + z₁) / 2) f₂ g, hm, hf2]
    have hsum' : w₃ + w₁ + w₂ = 0 := by linear_combination hsum
    have hc' : c ^ 2 = (w₃ ^ 2 + w₁ ^ 2 + w₂ ^ 2) / 6 := by linear_combination hc
    have := sq_sum_dist_centered hsum' hc'
    linarith
  constructor
  · nlinarith [dist_nonneg (x := (z₁ + z₂) / 2) (y := f₁),
      dist_nonneg (x := (z₁ + z₂) / 2) (y := f₂),
      dist_nonneg (x := (z₂ + z₃) / 2) (y := f₁),
      dist_nonneg (x := (z₂ + z₃) / 2) (y := f₂)]
  · nlinarith [dist_nonneg (x := (z₂ + z₃) / 2) (y := f₁),
      dist_nonneg (x := (z₂ + z₃) / 2) (y := f₂),
      dist_nonneg (x := (z₃ + z₁) / 2) (y := f₁),
      dist_nonneg (x := (z₃ + z₁) / 2) (y := f₂)]

/-- **Marden's theorem** (strict tangency at a side midpoint): for non-collinear `z₁, z₂, z₃ : ℂ`
and roots `f₁, f₂` of the derivative of `(X - C z₁) * (X - C z₂) * (X - C z₃)`, the ellipse with
foci `f₁, f₂` passing through the midpoint `(z₁ + z₂) / 2` is strictly tangent to the line through
`z₁` and `z₂` at `(z₁ + z₂) / 2`: every other point `w = AffineMap.lineMap z₁ z₂ s` (`s : ℝ`)
on that line has strictly larger sum of distances to `f₁` and `f₂`. -/
theorem marden_tangent_midpoint {z₁ z₂ z₃ f₁ f₂ : ℂ}
    (hncol : ¬ Collinear ℝ ({z₁, z₂, z₃} : Set ℂ))
    (hderiv : Polynomial.derivative ((X - C z₁) * (X - C z₂) * (X - C z₃)) =
      C 3 * (X - C f₁) * (X - C f₂))
    {s : ℝ} (hs : AffineMap.lineMap z₁ z₂ s ≠ (z₁ + z₂) / 2) :
    dist ((z₁ + z₂) / 2) f₁ + dist ((z₁ + z₂) / 2) f₂ <
      dist (AffineMap.lineMap z₁ z₂ s) f₁ + dist (AffineMap.lineMap z₁ z₂ s) f₂ := by
  set g : ℂ := (z₁ + z₂ + z₃) / 3
  obtain ⟨hsum, hf2, hc⟩ := centered_params hderiv
  have hncol' := not_collinear_translate hncol g
  have ht : s - 1 / 2 ≠ 0 := by
    intro h0
    apply hs
    have hs' : s = 1 / 2 := by linarith
    rw [hs', AffineMap.lineMap_apply]
    change (((1 / 2 : ℝ) : ℂ) * (z₂ - z₁) + z₁) = (z₁ + z₂) / 2
    push_cast
    ring
  have hlt := strict_tangent_centered hncol' hsum hc ht
  have hm : (z₁ + z₂) / 2 - g = ((z₁ - g) + (z₂ - g)) / 2 := by ring
  have hw : AffineMap.lineMap z₁ z₂ s - g =
      ((z₁ - g) + (z₂ - g)) / 2 + ((s - 1 / 2 : ℝ) : ℂ) * ((z₂ - g) - (z₁ - g)) := by
    rw [AffineMap.lineMap_apply]
    change ((s : ℂ) * (z₂ - z₁) + z₁) - g = _
    push_cast
    ring
  rw [← dist_translate ((z₁ + z₂) / 2) f₁ g, ← dist_translate ((z₁ + z₂) / 2) f₂ g,
    ← dist_translate (AffineMap.lineMap z₁ z₂ s) f₁ g,
    ← dist_translate (AffineMap.lineMap z₁ z₂ s) f₂ g, hm, hw, hf2]
  exact hlt

/-- **Marden's theorem**: for non-collinear `z₁, z₂, z₃ : ℂ` and roots `f₁, f₂` of the derivative
of `(X - C z₁) * (X - C z₂) * (X - C z₃)`, the foci `f₁, f₂` define the Steiner inellipse of
triangle `z₁ z₂ z₃`: all three midpoints `m₁₂, m₂₃, m₃₁` have the same sum of distances to `f₁`
and `f₂`, and each side line is strictly tangent to this ellipse at its midpoint. -/
theorem marden_theorem {z₁ z₂ z₃ f₁ f₂ : ℂ}
    (hncol : ¬ Collinear ℝ ({z₁, z₂, z₃} : Set ℂ))
    (hderiv : Polynomial.derivative ((X - C z₁) * (X - C z₂) * (X - C z₃)) =
      C 3 * (X - C f₁) * (X - C f₂)) :
    (dist ((z₁ + z₂) / 2) f₁ + dist ((z₁ + z₂) / 2) f₂ =
        dist ((z₂ + z₃) / 2) f₁ + dist ((z₂ + z₃) / 2) f₂ ∧
      dist ((z₂ + z₃) / 2) f₁ + dist ((z₂ + z₃) / 2) f₂ =
        dist ((z₃ + z₁) / 2) f₁ + dist ((z₃ + z₁) / 2) f₂) ∧
    (∀ s : ℝ, AffineMap.lineMap z₁ z₂ s ≠ (z₁ + z₂) / 2 →
      dist ((z₁ + z₂) / 2) f₁ + dist ((z₁ + z₂) / 2) f₂ <
        dist (AffineMap.lineMap z₁ z₂ s) f₁ + dist (AffineMap.lineMap z₁ z₂ s) f₂) ∧
    (∀ s : ℝ, AffineMap.lineMap z₂ z₃ s ≠ (z₂ + z₃) / 2 →
      dist ((z₂ + z₃) / 2) f₁ + dist ((z₂ + z₃) / 2) f₂ <
        dist (AffineMap.lineMap z₂ z₃ s) f₁ + dist (AffineMap.lineMap z₂ z₃ s) f₂) ∧
    (∀ s : ℝ, AffineMap.lineMap z₃ z₁ s ≠ (z₃ + z₁) / 2 →
      dist ((z₃ + z₁) / 2) f₁ + dist ((z₃ + z₁) / 2) f₂ <
        dist (AffineMap.lineMap z₃ z₁ s) f₁ + dist (AffineMap.lineMap z₃ z₁ s) f₂) := by
  have hderiv23 : Polynomial.derivative ((X - C z₂) * (X - C z₃) * (X - C z₁)) =
      C 3 * (X - C f₁) * (X - C f₂) := by
    have : (X - C z₂) * (X - C z₃) * (X - C z₁) = (X - C z₁) * (X - C z₂) * (X - C z₃) := by ring
    rw [this, hderiv]
  have hderiv31 : Polynomial.derivative ((X - C z₃) * (X - C z₁) * (X - C z₂)) =
      C 3 * (X - C f₁) * (X - C f₂) := by
    have : (X - C z₃) * (X - C z₁) * (X - C z₂) = (X - C z₁) * (X - C z₂) * (X - C z₃) := by ring
    rw [this, hderiv]
  have hncol23 : ¬ Collinear ℝ ({z₂, z₃, z₁} : Set ℂ) := by
    have hset : ({z₂, z₃, z₁} : Set ℂ) = {z₁, z₂, z₃} := by ext x; simp [or_comm, or_left_comm]
    rwa [hset]
  have hncol31 : ¬ Collinear ℝ ({z₃, z₁, z₂} : Set ℂ) := by
    have hset : ({z₃, z₁, z₂} : Set ℂ) = {z₁, z₂, z₃} := by ext x; simp [or_comm, or_left_comm]
    rwa [hset]
  exact ⟨marden_midpoints_equidistant hderiv,
    fun _ hs => marden_tangent_midpoint hncol hderiv hs,
    fun _ hs => marden_tangent_midpoint hncol23 hderiv23 hs,
    fun _ hs => marden_tangent_midpoint hncol31 hderiv31 hs⟩

end

end Marden
