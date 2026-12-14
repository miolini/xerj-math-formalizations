module

public import Mathlib

/-!
# Carlson's Theorem

This file formalizes **Carlson's theorem** (`Q5042898`): if `f : ℂ → ℂ` is holomorphic on the
open right half-plane `{z : ℂ | 0 < z.re}`, continuous on its closure `{z : ℂ | 0 ≤ z.re}`,
satisfies exponential-type growth `‖f z‖ ≤ C * exp (τ * ‖z‖)` on `{z : ℂ | 0 ≤ z.re}`,
satisfies strictly sub-`π` exponential growth `‖f (y * I)‖ ≤ C * exp (k * |y|)` on the
imaginary axis for some `k < π`, and vanishes at all nonnegative integers `∀ n : ℕ, f n = 0`,
then `f z = 0` for all `z` with `0 ≤ z.re`.
-/

public section

namespace CarlsonsTheorem

open Complex Real Filter Topology Metric Set Bornology

private theorem sin_add_int_mul_pi_complex (z : ℂ) (n : ℤ) :
    Complex.sin (z + n * Real.pi) = (-1 : ℂ) ^ n * Complex.sin z := by
  have hcos : Complex.cos ((n : ℂ) * Real.pi) = (-1 : ℂ) ^ n := by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      Real.cos_int_mul_pi]
    push_cast
    rfl
  rw [Complex.sin_add, Complex.sin_int_mul_pi, hcos]
  ring

/-- Phragmén-Lindelöf bound on the closed right half-plane: if `f` has exponential-type growth
on `{z | 0 ≤ z.re}` and growth `C * exp (k * |y|)` on the imaginary axis, then
`‖f z‖ ≤ C * exp (max τ 0 * z.re + k * |z.im|)` for all `z` with `0 ≤ z.re`. -/
theorem right_half_plane_exp_bound
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.re})
    {C τ k : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C * Real.exp (τ * ‖z‖))
    (him : ∀ y : ℝ, ‖f (y * I)‖ ≤ C * Real.exp (k * |y|)) :
    ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C * Real.exp (max τ 0 * z.re + k * |z.im|) := by
  set A : ℝ := max τ 0
  have hA_ge : τ ≤ A := le_max_left τ 0
  intro z hz_re
  rcases le_total 0 z.im with hz_im | hz_im
  · -- First quadrant: `0 ≤ z.re` and `0 ≤ z.im`
    let h : ℂ → ℂ := fun w => f w * Complex.exp (-((A : ℂ) * w) + (k : ℂ) * I * w)
    have hh_diff : DiffContOnCl ℂ h (Ioi 0 ×ℂ Ioi 0) := by
      have hf1 : DiffContOnCl ℂ f (Ioi 0 ×ℂ Ioi 0) := hf.mono (fun _ hw => hw.1)
      have he : Differentiable ℂ (fun w : ℂ => Complex.exp (-((A : ℂ) * w) + (k : ℂ) * I * w)) :=
        ((differentiable_id.const_mul _).neg.add (differentiable_id.const_mul _)).cexp
      exact ⟨hf1.differentiableOn.mul he.differentiableOn,
        hf1.continuousOn.mul he.continuous.continuousOn⟩
    have hh_norm : ∀ w : ℂ, ‖h w‖ = ‖f w‖ * Real.exp (-(A * w.re) - k * w.im) := by
      intro w
      simp only [h, norm_mul, Complex.norm_exp]
      congr 1
      have : (-((A : ℂ) * w) + (k : ℂ) * I * w).re = -(A * w.re) - k * w.im := by
        simp [mul_re, sub_eq_add_neg]
      rw [this]
    have hh_growth : ∃ c < (2 : ℝ), ∃ B,
        h =O[cobounded ℂ ⊓ 𝓟 (Ioi 0 ×ℂ Ioi 0)] fun w => Real.exp (B * ‖w‖ ^ c) := by
      refine ⟨1, one_lt_two, τ + |A| + |k|, Asymptotics.IsBigO.of_bound C ?_⟩
      filter_upwards [eventually_inf_principal.2
        (Eventually.of_forall fun w (hw : w ∈ Ioi 0 ×ℂ Ioi 0) => hw)] with w hw
      rw [hh_norm, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one]
      have hfw := hgrowth w hw.1.le
      calc ‖f w‖ * Real.exp (-(A * w.re) - k * w.im)
          ≤ (C * Real.exp (τ * ‖w‖)) * Real.exp (|A| * ‖w‖ + |k| * ‖w‖) := by
            gcongr
            have h1 : -(A * w.re) ≤ |A| * ‖w‖ := by
              calc -(A * w.re) ≤ |A * w.re| := neg_le_abs _
                _ = |A| * |w.re| := abs_mul _ _
                _ ≤ |A| * ‖w‖ := mul_le_mul_of_nonneg_left (abs_re_le_norm w) (abs_nonneg A)
            have h2 : -(k * w.im) ≤ |k| * ‖w‖ := by
              calc -(k * w.im) ≤ |k * w.im| := neg_le_abs _
                _ = |k| * |w.im| := abs_mul _ _
                _ ≤ |k| * ‖w‖ := mul_le_mul_of_nonneg_left (abs_im_le_norm w) (abs_nonneg k)
            linarith
        _ = C * Real.exp ((τ + |A| + |k|) * ‖w‖) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hh_re : ∀ x : ℝ, 0 ≤ x → ‖h (x : ℂ)‖ ≤ C := by
      intro x hx
      rw [hh_norm, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have hfx := hgrowth x hx
      rw [Complex.norm_of_nonneg hx] at hfx
      calc ‖f x‖ * Real.exp (-(A * x))
          ≤ (C * Real.exp (τ * x)) * Real.exp (-(A * x)) := by gcongr
        _ = C * Real.exp ((τ - A) * x) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ C * Real.exp 0 := by
            gcongr
            exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hA_ge) hx
        _ = C := by simp
    have hh_im : ∀ y : ℝ, 0 ≤ y → ‖h (y * I)‖ ≤ C := by
      intro y hy
      rw [hh_norm]
      have hre0 : ((y : ℂ) * I).re = 0 := by simp
      have him0 : ((y : ℂ) * I).im = y := by simp
      rw [hre0, him0, mul_zero, neg_zero, zero_sub]
      calc ‖f (y * I)‖ * Real.exp (-(k * y))
          ≤ (C * Real.exp (k * |y|)) * Real.exp (-(k * y)) := by gcongr; exact him y
        _ = C := by
            rw [abs_of_nonneg hy, mul_assoc, ← Real.exp_add]
            simp
    have hPL := PhragmenLindelof.quadrant_I hh_diff hh_growth hh_re hh_im hz_re hz_im
    rw [hh_norm] at hPL
    rw [abs_of_nonneg hz_im]
    calc ‖f z‖ = ‖f z‖ * Real.exp (-(A * z.re) - k * z.im) * Real.exp (A * z.re + k * z.im) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ C * Real.exp (A * z.re + k * z.im) :=
          mul_le_mul_of_nonneg_right hPL (Real.exp_pos _).le
  · -- Fourth quadrant: `0 ≤ z.re` and `z.im ≤ 0`
    let h : ℂ → ℂ := fun w => f w * Complex.exp (-((A : ℂ) * w) - (k : ℂ) * I * w)
    have hh_diff : DiffContOnCl ℂ h (Ioi 0 ×ℂ Iio 0) := by
      have hf1 : DiffContOnCl ℂ f (Ioi 0 ×ℂ Iio 0) := hf.mono (fun _ hw => hw.1)
      have he : Differentiable ℂ (fun w : ℂ => Complex.exp (-((A : ℂ) * w) - (k : ℂ) * I * w)) :=
        ((differentiable_id.const_mul _).neg.sub (differentiable_id.const_mul _)).cexp
      exact ⟨hf1.differentiableOn.mul he.differentiableOn,
        hf1.continuousOn.mul he.continuous.continuousOn⟩
    have hh_norm : ∀ w : ℂ, ‖h w‖ = ‖f w‖ * Real.exp (-(A * w.re) + k * w.im) := by
      intro w
      simp only [h, norm_mul, Complex.norm_exp]
      congr 1
      have : (-((A : ℂ) * w) - (k : ℂ) * I * w).re = -(A * w.re) + k * w.im := by
        simp [mul_re, sub_eq_add_neg]
      rw [this]
    have hh_growth : ∃ c < (2 : ℝ), ∃ B,
        h =O[cobounded ℂ ⊓ 𝓟 (Ioi 0 ×ℂ Iio 0)] fun w => Real.exp (B * ‖w‖ ^ c) := by
      refine ⟨1, one_lt_two, τ + |A| + |k|, Asymptotics.IsBigO.of_bound C ?_⟩
      filter_upwards [eventually_inf_principal.2
        (Eventually.of_forall fun w (hw : w ∈ Ioi 0 ×ℂ Iio 0) => hw)] with w hw
      rw [hh_norm, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one]
      have hfw := hgrowth w hw.1.le
      calc ‖f w‖ * Real.exp (-(A * w.re) + k * w.im)
          ≤ (C * Real.exp (τ * ‖w‖)) * Real.exp (|A| * ‖w‖ + |k| * ‖w‖) := by
            refine mul_le_mul hfw (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
              (mul_nonneg hC (Real.exp_pos _).le)
            have h1 : -(A * w.re) ≤ |A| * ‖w‖ := by
              calc -(A * w.re) ≤ |A * w.re| := neg_le_abs _
                _ = |A| * |w.re| := abs_mul _ _
                _ ≤ |A| * ‖w‖ := mul_le_mul_of_nonneg_left (abs_re_le_norm w) (abs_nonneg A)
            have h2 : k * w.im ≤ |k| * ‖w‖ := by
              calc k * w.im ≤ |k * w.im| := le_abs_self _
                _ = |k| * |w.im| := abs_mul _ _
                _ ≤ |k| * ‖w‖ := mul_le_mul_of_nonneg_left (abs_im_le_norm w) (abs_nonneg k)
            linarith
        _ = C * Real.exp ((τ + |A| + |k|) * ‖w‖) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hh_re : ∀ x : ℝ, 0 ≤ x → ‖h (x : ℂ)‖ ≤ C := by
      intro x hx
      rw [hh_norm, ofReal_re, ofReal_im, mul_zero, add_zero]
      have hfx := hgrowth x hx
      rw [Complex.norm_of_nonneg hx] at hfx
      calc ‖f x‖ * Real.exp (-(A * x))
          ≤ (C * Real.exp (τ * x)) * Real.exp (-(A * x)) := by gcongr
        _ = C * Real.exp ((τ - A) * x) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ C * Real.exp 0 := by
            gcongr
            exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hA_ge) hx
        _ = C := by simp
    have hh_im : ∀ y : ℝ, y ≤ 0 → ‖h (y * I)‖ ≤ C := by
      intro y hy
      rw [hh_norm]
      have hre0 : ((y : ℂ) * I).re = 0 := by simp
      have him0 : ((y : ℂ) * I).im = y := by simp
      rw [hre0, him0, mul_zero, neg_zero, zero_add]
      calc ‖f (y * I)‖ * Real.exp (k * y)
          ≤ (C * Real.exp (k * |y|)) * Real.exp (k * y) := by gcongr; exact him y
        _ = C := by
            rw [abs_of_nonpos hy, mul_assoc, ← Real.exp_add]
            simp
    have hPL := PhragmenLindelof.quadrant_IV hh_diff hh_growth hh_re hh_im hz_re hz_im
    rw [hh_norm] at hPL
    rw [abs_of_nonpos hz_im]
    calc ‖f z‖ = ‖f z‖ * Real.exp (-(A * z.re) + k * z.im) * Real.exp (A * z.re + k * (-z.im)) := by
          rw [mul_assoc, ← Real.exp_add]
          have : -(A * z.re) + k * z.im + (A * z.re + k * (-z.im)) = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
      _ ≤ C * Real.exp (A * z.re + k * (-z.im)) :=
          mul_le_mul_of_nonneg_right hPL (Real.exp_pos _).le

/-- Exponential lower bound on `‖sin (π * w)‖` away from the real axis (`|w.im| ≥ 1/8`). -/
theorem sin_pi_lower_bound_im {w : ℂ} (hw : (1 : ℝ) / 8 ≤ |w.im|) :
    ((1 - Real.exp (-Real.pi / 4)) / 2) * Real.exp (Real.pi * |w.im|) ≤
      ‖Complex.sin (Real.pi * w)‖ := by
  have hsin : Complex.sin ((Real.pi : ℂ) * w) =
      (Complex.exp (-((Real.pi : ℂ) * w * I)) - Complex.exp ((Real.pi : ℂ) * w * I)) * I / 2 := by
    rw [Complex.sin]
    ring_nf
  rw [hsin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have hnorm1 : ‖Complex.exp (-((Real.pi : ℂ) * w * I))‖ = Real.exp (Real.pi * w.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp [mul_re]
  have hnorm2 : ‖Complex.exp ((Real.pi : ℂ) * w * I)‖ = Real.exp (-Real.pi * w.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp [mul_re]
  have htri : |Real.exp (Real.pi * w.im) - Real.exp (-Real.pi * w.im)| ≤
      ‖Complex.exp (-((Real.pi : ℂ) * w * I)) - Complex.exp ((Real.pi : ℂ) * w * I)‖ := by
    rw [← hnorm1, ← hnorm2]
    exact abs_norm_sub_norm_le _ _
  have habs : |Real.exp (Real.pi * w.im) - Real.exp (-Real.pi * w.im)| =
      Real.exp (Real.pi * |w.im|) - Real.exp (-(Real.pi * |w.im|)) := by
    rcases le_total 0 w.im with h | h
    · rw [abs_of_nonneg h, neg_mul, abs_of_nonneg]
      rw [sub_nonneg]
      exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    · rw [abs_of_nonpos h, mul_neg, neg_mul, neg_neg, abs_sub_comm, abs_of_nonneg]
      rw [sub_nonneg]
      exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have hle : Real.exp (-(Real.pi * |w.im|)) ≤ Real.exp (-Real.pi / 4) * Real.exp (Real.pi * |w.im|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have hmain : (1 - Real.exp (-Real.pi / 4)) * Real.exp (Real.pi * |w.im|) ≤
      |Real.exp (Real.pi * w.im) - Real.exp (-Real.pi * w.im)| := by
    rw [habs]
    linarith
  linarith

/-- Uniform positive lower bound on `‖sin (π * w)‖` on all circles `sphere (n : ℂ) (1/4)`. -/
theorem sin_pi_lower_bound_sphere :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ (n : ℤ) (w : ℂ), w ∈ sphere (n : ℂ) (1 / 4) →
      m₀ ≤ ‖Complex.sin (Real.pi * w)‖ := by
  have hcomp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hne : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  have hcont : ContinuousOn (fun u : ℂ => ‖Complex.sin ((Real.pi / 4 : ℂ) * u)‖) (sphere (0 : ℂ) 1) :=
    ((Complex.continuous_sin.comp (continuous_const.mul continuous_id)).norm).continuousOn
  obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨‖Complex.sin ((Real.pi / 4 : ℂ) * u₀)‖, norm_pos_iff.2 ?_, ?_⟩
  · intro hzero
    rw [Complex.sin_eq_zero_iff] at hzero
    obtain ⟨m, hm⟩ := hzero
    have hnorm : ‖(Real.pi / 4 : ℂ) * u₀‖ = ‖(m : ℂ) * Real.pi‖ := congrArg norm hm
    rw [norm_mul, norm_mul, mem_sphere_zero_iff_norm.1 hu₀, mul_one] at hnorm
    have hpi4 : ‖(Real.pi / 4 : ℂ)‖ = Real.pi / 4 := by
      rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (by positivity)]
    have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := Complex.norm_of_nonneg Real.pi_pos.le
    rw [hpi4, hpi, Complex.norm_intCast] at hnorm
    have hm_eq : (1 : ℝ) = 4 * |(m : ℝ)| := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have h' : Real.pi * (1 / 4) = Real.pi * |(m : ℝ)| := by
        calc Real.pi * (1 / 4) = Real.pi / 4 := by ring
          _ = |(m : ℝ)| * Real.pi := hnorm
          _ = Real.pi * |(m : ℝ)| := mul_comm _ _
      have h'' := mul_left_cancel₀ hpi_ne h'
      linarith
    have : 4 * |m| = 1 := by exact_mod_cast hm_eq.symm
    omega
  · intro n w hw
    have hw' : ‖w - (n : ℂ)‖ = 1 / 4 := mem_sphere_iff_norm.1 hw
    let u : ℂ := 4 * (w - (n : ℂ))
    have hu : u ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_cast,
        Complex.norm_of_nonneg (by norm_num), hw']
      norm_num
    have hper : Complex.sin ((Real.pi : ℂ) * w) =
        (-1 : ℂ) ^ n * Complex.sin ((Real.pi / 4 : ℂ) * u) := by
      have harg : (Real.pi : ℂ) * w = (Real.pi / 4 : ℂ) * u + n * Real.pi := by
        simp only [u]; ring
      rw [harg, sin_add_int_mul_pi_complex]
    rw [hper, norm_mul, Complex.norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    exact hmin hu

/-- Uniform positive lower bound on `‖sin (π * w)‖` away from `ℤ` in the strip `|w.im| ≤ 1/8`. -/
theorem sin_pi_lower_bound_box :
    ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ w : ℂ, |w.im| ≤ 1 / 8 → (∀ n : ℤ, 1 / 8 ≤ |w.re - n|) →
      m₁ ≤ ‖Complex.sin (Real.pi * w)‖ := by
  let K : Set ℂ := Icc (1 / 8 : ℝ) (7 / 8) ×ℂ Icc (-1 / 8 : ℝ) (1 / 8)
  have hcomp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hne : K.Nonempty := ⟨(1 / 2 : ℂ), by constructor <;> norm_num⟩
  have hcont : ContinuousOn (fun z : ℂ => ‖Complex.sin ((Real.pi : ℂ) * z)‖) K :=
    ((Complex.continuous_sin.comp (continuous_const.mul continuous_id)).norm).continuousOn
  obtain ⟨z₀, hz₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨‖Complex.sin ((Real.pi : ℂ) * z₀)‖, norm_pos_iff.2 ?_, ?_⟩
  · intro hzero
    rw [Complex.sin_eq_zero_iff] at hzero
    obtain ⟨m, hm⟩ := hzero
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hz_eq : z₀ = m := by
      apply mul_left_cancel₀ hpi_ne
      rw [hm, mul_comm]
    have hre : z₀.re = m := by simp [hz_eq]
    have hmem : z₀.re ∈ Icc (1 / 8 : ℝ) (7 / 8) := hz₀.1
    rw [hre] at hmem
    have hm1 : (1 : ℝ) / 8 ≤ (m : ℝ) := hmem.1
    have hm2 : (m : ℝ) ≤ 7 / 8 := hmem.2
    have h1 : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
    have h2 : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    omega
  · intro w him hdist
    let n : ℤ := ⌊w.re⌋
    let z : ℂ := w - n
    have hz_re_ge : 1 / 8 ≤ z.re := by
      have h0 : 0 ≤ w.re - n := sub_nonneg.2 (Int.floor_le w.re)
      have h1 := hdist n
      rw [abs_of_nonneg h0] at h1
      simpa [z] using h1
    have hz_re_le : z.re ≤ 7 / 8 := by
      have h0 : w.re - (n + 1 : ℤ) ≤ 0 := by
        have := Int.lt_floor_add_one w.re
        push_cast at this ⊢
        linarith
      have h1 := hdist (n + 1)
      rw [abs_of_nonpos h0] at h1
      push_cast at h1
      have : w.re - n ≤ 7 / 8 := by linarith
      simpa [z] using this
    have hz_mem : z ∈ K :=
      ⟨⟨hz_re_ge, hz_re_le⟩,
        ⟨by simp only [z, sub_im, intCast_im, sub_zero]; linarith [(abs_le.1 him).1],
         by simp only [z, sub_im, intCast_im, sub_zero]; linarith [(abs_le.1 him).2]⟩⟩
    have hper : Complex.sin ((Real.pi : ℂ) * w) =
        (-1 : ℂ) ^ n * Complex.sin ((Real.pi : ℂ) * z) := by
      have harg : (Real.pi : ℂ) * w = (Real.pi : ℂ) * z + n * Real.pi := by
        simp only [z]; ring
      rw [harg, sin_add_int_mul_pi_complex]
    rw [hper, norm_mul, Complex.norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    exact hmin hz_mem

/-- **Carlson's theorem** (`Q5042898`): if `f : ℂ → ℂ` is holomorphic on `{z | 0 < z.re}`,
continuous on `{z | 0 ≤ z.re}`, satisfies `‖f z‖ ≤ C * exp (τ * ‖z‖)` on `{z | 0 ≤ z.re}`,
satisfies `‖f (y * I)‖ ≤ C * exp (k * |y|)` on the imaginary axis with `k < π`, and vanishes
at all nonnegative integers `∀ n : ℕ, f n = 0`, then `f z = 0` for all `z` with `0 ≤ z.re`. -/
theorem carlsons_theorem
    {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.re})
    {C τ k : ℝ} (hk : k < Real.pi)
    (hgrowth : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C * Real.exp (τ * ‖z‖))
    (him : ∀ y : ℝ, ‖f (y * I)‖ ≤ C * Real.exp (k * |y|))
    (hzeros : ∀ n : ℕ, f n = 0) :
    ∀ z : ℂ, 0 ≤ z.re → f z = 0 := by
  classical
  by_cases hC : C ≤ 0
  · intro z hz
    have hle : ‖f z‖ ≤ 0 := (hgrowth z hz).trans
      (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le)
    exact norm_le_zero_iff.1 hle
  push Not at hC
  -- WLOG `0 ≤ k < π` and `0 ≤ A := max τ 0`
  set k' : ℝ := max k 0
  have hk'_lt : k' < Real.pi := max_lt hk Real.pi_pos
  have him' : ∀ y : ℝ, ‖f (y * I)‖ ≤ C * Real.exp (k' * |y|) := by
    intro y
    refine (him y).trans ?_
    gcongr
    exact le_max_left k 0
  have hf_bound := right_half_plane_exp_bound hf hC.le hgrowth him'
  set A : ℝ := max τ 0
  -- Define `G(w) = f(w) / sin(π w)` with removable singularities at `ℕ`
  let G : ℂ → ℂ := fun w =>
    if h : ∃ n : ℕ, w = (n : ℂ) then
      deriv f h.choose / ((Real.pi : ℂ) * (-1 : ℂ) ^ h.choose)
    else f w / Complex.sin ((Real.pi : ℂ) * w)
  have hG_eq_div : ∀ w : ℂ, (∀ n : ℕ, w ≠ n) →
      G w = f w / Complex.sin ((Real.pi : ℂ) * w) := by
    intro w hw
    simp only [G]
    rw [dite_eq_right]
    rintro ⟨n, rfl⟩
    exact False.elim (hw n rfl)
  have hG_diff : DifferentiableOn ℂ G {w : ℂ | 0 < w.re} := by
    intro w hw
    by_cases hnat : ∃ n : ℕ, w = (n : ℂ)
    · rcases hnat with ⟨n, rfl⟩
      have hn_pos : 0 < n := by
        change (0 : ℝ) < (n : ℂ).re at hw
        rw [natCast_re] at hw
        exact_mod_cast hw
      have hball_sub : ball (n : ℂ) (1 / 2) ⊆ {u : ℂ | 0 < u.re} := by
        intro u hu
        rw [mem_ball, dist_eq_norm] at hu
        have h1 : |(u - n).re| ≤ ‖u - n‖ := abs_re_le_norm _
        have h2 : (n : ℝ) - u.re ≤ |(u - n).re| := by
          rw [sub_re, natCast_re]
          exact (neg_le_abs _).trans_eq' (by ring)
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
        change 0 < u.re
        linarith
      have hmem_nhds : ball (n : ℂ) (1 / 2) ∈ 𝓝 (n : ℂ) := ball_mem_nhds _ (by norm_num)
      have hnum_diff : DifferentiableOn ℂ (dslope f n) (ball (n : ℂ) (1 / 2)) :=
        (differentiableOn_dslope hmem_nhds).2 (hf.differentiableOn.mono hball_sub)
      let S : ℂ → ℂ := fun u => Complex.sin ((Real.pi : ℂ) * u)
      have hS_diff : Differentiable ℂ S :=
        Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id)
      have hden_diff : DifferentiableOn ℂ (dslope S n) (ball (n : ℂ) (1 / 2)) :=
        (differentiableOn_dslope hmem_nhds).2 hS_diff.differentiableOn
      have hS_deriv : deriv S n = (Real.pi : ℂ) * (-1 : ℂ) ^ n := by
        have hd : HasDerivAt S ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * n)) n := by
          have h1 : HasDerivAt (fun u : ℂ => (Real.pi : ℂ) * u) (Real.pi : ℂ) (n : ℂ) := by
            simpa using (hasDerivAt_id (n : ℂ)).const_mul (Real.pi : ℂ)
          have h2 := (Complex.hasDerivAt_sin ((Real.pi : ℂ) * n)).comp (n : ℂ) h1
          rw [mul_comm (Complex.cos ((Real.pi : ℂ) * n)) (Real.pi : ℂ)] at h2
          exact h2
        rw [hd.deriv]
        congr 1
        rw [mul_comm, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
          Real.cos_nat_mul_pi]
        push_cast
        rfl
      have hden_ne : ∀ u ∈ ball (n : ℂ) (1 / 2), dslope S n u ≠ 0 := by
        intro u hu
        by_cases hun : u = n
        · rw [hun, dslope_same, hS_deriv]
          apply mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
          exact pow_ne_zero n (by norm_num)
        · rw [dslope_of_ne _ hun, slope_def_field]
          have hSn : S n = 0 := by
            simp only [S, mul_comm (Real.pi : ℂ) n, Complex.sin_nat_mul_pi]
          rw [hSn, sub_zero]
          apply div_ne_zero _ (sub_ne_zero.2 hun)
          intro hzero
          rw [Complex.sin_eq_zero_iff] at hzero
          obtain ⟨m, hm⟩ := hzero
          have hu_eq : u = (m : ℂ) := by
            apply mul_left_cancel₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
            rw [hm, mul_comm]
          rw [mem_ball, dist_eq_norm, hu_eq] at hu
          have hnorm : ‖((m : ℂ) - (n : ℂ))‖ = |((m : ℝ) - n)| := by
            rw [show ((m : ℂ) - (n : ℂ)) = (((m - n : ℝ)) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs]
          rw [hnorm] at hu
          have hmn : m = n := by
            by_contra hne
            have hge : (1 : ℝ) ≤ |((m : ℝ) - n)| := by
              have : (1 : ℤ) ≤ |m - (n : ℤ)| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne))
              exact_mod_cast this
            linarith
          exact hun (by rw [hu_eq]; exact_mod_cast hmn)
      have hquot_diff : DifferentiableOn ℂ (fun u => dslope f n u / dslope S n u)
          (ball (n : ℂ) (1 / 2)) :=
        hnum_diff.div hden_diff hden_ne
      have heq_on : EqOn G (fun u => dslope f n u / dslope S n u) (ball (n : ℂ) (1 / 2)) := by
        intro u hu
        by_cases hun : u = n
        · subst hun
          simp only [G]
          rw [dite_eq_left (⟨n, rfl⟩ : ∃ m : ℕ, (n : ℂ) = m)]
          have hchoose : (⟨n, rfl⟩ : ∃ m : ℕ, (n : ℂ) = m).choose = n := by
            have := (⟨n, rfl⟩ : ∃ m : ℕ, (n : ℂ) = m).choose_spec
            exact_mod_cast this.symm
          rw [hchoose, dslope_same, dslope_same, hS_deriv]
        · have hu_not_nat : ¬ ∃ m : ℕ, u = (m : ℂ) := by
            rintro ⟨m, rfl⟩
            rw [mem_ball, dist_eq_norm] at hu
            have hnorm : ‖((m : ℂ) - (n : ℂ))‖ = |((m : ℝ) - n)| := by
              rw [show ((m : ℂ) - (n : ℂ)) = (((m - n : ℝ)) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_eq_abs]
            rw [hnorm] at hu
            have hmn : m = n := by
              by_contra hne
              have : (1 : ℤ) ≤ |(m : ℤ) - n| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne))
              have : (1 : ℝ) ≤ |((m : ℝ) - n)| := by exact_mod_cast this
              linarith
            exact hun (by exact_mod_cast hmn)
          rw [hG_eq_div u (fun m hm => hu_not_nat ⟨m, hm⟩)]
          dsimp only
          rw [dslope_of_ne f hun, dslope_of_ne S hun, slope_def_field, slope_def_field]
          rw [hzeros n, sub_zero]
          have hSn : S n = 0 := by simp [S, mul_comm (Real.pi : ℂ) n, Complex.sin_nat_mul_pi]
          rw [hSn, sub_zero]
          have hsub : u - n ≠ 0 := sub_ne_zero.2 hun
          field_simp [hsub]
          rfl
      exact ((hquot_diff.congr heq_on).differentiableAt hmem_nhds).differentiableWithinAt
    · -- `w` is not a natural number, and `0 < w.re`, so `w` is not an integer
      have hw_not_int : ¬ ∃ m : ℤ, w = (m : ℂ) := by
        rintro ⟨m, rfl⟩
        have hm_pos : (0 : ℝ) < m := by simpa using hw
        have hm_nonneg : 0 ≤ m := by exact_mod_cast hm_pos.le
        exact hnat ⟨m.toNat, by exact_mod_cast (Int.toNat_of_nonneg hm_nonneg).symm⟩
      have hsin_ne : Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := by
        intro hzero
        rw [Complex.sin_eq_zero_iff] at hzero
        obtain ⟨m, hm⟩ := hzero
        exact hw_not_int ⟨m, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
          (by rw [hm, mul_comm])⟩
      let r : ℝ := min (w.re / 2) (min (‖w - ⌊w.re⌋‖ / 2) (‖w - ⌈w.re⌉‖ / 2))
      have hw_ne_floor : w ≠ (⌊w.re⌋ : ℂ) := fun h => hw_not_int ⟨⌊w.re⌋, h⟩
      have hw_ne_ceil : w ≠ (⌈w.re⌉ : ℂ) := fun h => hw_not_int ⟨⌈w.re⌉, h⟩
      have hr_pos : 0 < r := by
        simp only [r, lt_min_iff]
        exact ⟨half_pos hw, half_pos (norm_pos_iff.2 (sub_ne_zero.2 hw_ne_floor)),
          half_pos (norm_pos_iff.2 (sub_ne_zero.2 hw_ne_ceil))⟩
      have hball_not_nat : ∀ u ∈ ball w r, ∀ n : ℕ, u ≠ n := by
        intro u hu n rfl
        rw [mem_ball, dist_eq_norm] at hu
        have hfloor : (⌊w.re⌋ : ℝ) ≤ w.re := Int.floor_le w.re
        have hceil : w.re ≤ (⌈w.re⌉ : ℝ) := Int.le_ceil w.re
        have hdist_le : min (‖w - (⌊w.re⌋ : ℂ)‖) (‖w - (⌈w.re⌉ : ℂ)‖) ≤ ‖(n : ℂ) - w‖ := by
          rw [norm_sub_rev (n : ℂ) w]
          rcases le_or_gt (n : ℝ) w.re with hle | hgt
          · have hn_le : (n : ℤ) ≤ ⌊w.re⌋ := Int.le_floor.2 hle
            have hre_le : |(w.re - ⌊w.re⌋)| ≤ |(w.re - n)| := by
              rw [abs_of_nonneg (sub_nonneg.2 hfloor), abs_of_nonneg (sub_nonneg.2 hle)]
              have : (n : ℝ) ≤ ⌊w.re⌋ := by exact_mod_cast hn_le
              linarith
            have hnorm_le : ‖w - (⌊w.re⌋ : ℂ)‖ ≤ ‖w - (n : ℂ)‖ := by
              rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
                Complex.normSq_apply, Complex.normSq_apply]
              simp only [sub_re, sub_im, intCast_re, intCast_im, natCast_re, natCast_im, sub_zero]
              have hsq' : (w.re - ⌊w.re⌋) ^ 2 ≤ (w.re - n) ^ 2 := by
                rw [← sq_abs (w.re - ⌊w.re⌋), ← sq_abs (w.re - n)]
                exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2
              nlinarith
            exact (min_le_left _ _).trans hnorm_le
          · have hceil_le : ⌈w.re⌉ ≤ (n : ℤ) := Int.ceil_le.2 hgt.le
            have hre_le : |(w.re - ⌈w.re⌉)| ≤ |(w.re - n)| := by
              rw [abs_of_nonpos (sub_nonpos.2 hceil), abs_of_nonpos (sub_nonpos.2 hgt.le)]
              have : (⌈w.re⌉ : ℝ) ≤ n := by exact_mod_cast hceil_le
              linarith
            have hnorm_le : ‖w - (⌈w.re⌉ : ℂ)‖ ≤ ‖w - (n : ℂ)‖ := by
              rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
                Complex.normSq_apply, Complex.normSq_apply]
              simp only [sub_re, sub_im, intCast_re, intCast_im, natCast_re, natCast_im, sub_zero]
              have hsq' : (w.re - ⌈w.re⌉) ^ 2 ≤ (w.re - n) ^ 2 := by
                rw [← sq_abs (w.re - ⌈w.re⌉), ← sq_abs (w.re - n)]
                exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2
              nlinarith
            exact (min_le_right _ _).trans hnorm_le
        have hr1 : r ≤ ‖w - (⌊w.re⌋ : ℂ)‖ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hr2 : r ≤ ‖w - (⌈w.re⌉ : ℂ)‖ / 2 := (min_le_right _ _).trans (min_le_right _ _)
        rcases min_le_iff.1 hdist_le with h | h <;> linarith
      have hdiv_diff : DifferentiableAt ℂ (fun u => f u / Complex.sin ((Real.pi : ℂ) * u)) w := by
        refine DifferentiableAt.div (hf.differentiableOn.differentiableAt
          (isOpen_lt continuous_const continuous_re |>.mem_nhds hw)) ?_ hsin_ne
        exact (Complex.differentiable_sin.comp
          (differentiable_const _ |>.mul differentiable_id)).differentiableAt
      have hev : G =ᶠ[𝓝 w] fun u => f u / Complex.sin ((Real.pi : ℂ) * u) := by
        filter_upwards [ball_mem_nhds w hr_pos] with u hu
        exact hG_eq_div u (hball_not_nat u hu)
      exact (hdiv_diff.congr_of_eventuallyEq hev).differentiableWithinAt
  -- Exponential bound on `G` for `1 / 2 ≤ w.re`
  obtain ⟨m₀, _hm₀_pos, hm₀⟩ := sin_pi_lower_bound_sphere
  obtain ⟨m₁, _hm₁_pos, hm₁⟩ := sin_pi_lower_bound_box
  let c_im : ℝ := (1 - Real.exp (-Real.pi / 4)) / 2
  have hc_im_pos : 0 < c_im := by
    have : Real.exp (-Real.pi / 4) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
    dsimp only [c_im]
    linarith
  let M : ℝ := max (C * Real.exp (A / 2 + k' / 4) / m₀)
    (max (C / c_im) (C * Real.exp (k' / 8) / m₁))
  have hG_bound : ∀ w : ℂ, 1 / 2 ≤ w.re → ‖G w‖ ≤ M * Real.exp (A * w.re) := by
    intro w hw
    by_cases hball : ∃ n : ℕ, w ∈ ball (n : ℂ) (1 / 4)
    · rcases hball with ⟨n, hn⟩
      have hn_pos : (1 : ℝ) ≤ n := by
        rw [mem_ball, dist_eq_norm] at hn
        have h1 : w.re - n ≤ |(w - n).re| := by rw [sub_re, natCast_re]; exact le_abs_self _
        have h2 : |(w - n).re| ≤ ‖w - n‖ := abs_re_le_norm _
        have : (1 : ℝ) / 4 < n := by linarith
        have hn_nat : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
        exact_mod_cast hn_nat
      have hcb_sub : closedBall (n : ℂ) (1 / 4) ⊆ {u : ℂ | 0 < u.re} := by
        intro u hu
        rw [mem_closedBall, dist_eq_norm] at hu
        have h1 : (n : ℝ) - u.re ≤ |(u - n).re| := by
          rw [sub_re, natCast_re]; exact (neg_le_abs _).trans_eq' (by ring)
        have h2 : |(u - n).re| ≤ ‖u - n‖ := abs_re_le_norm _
        change 0 < u.re; linarith
      have hG_mmp : DiffContOnCl ℂ G (ball (n : ℂ) (1 / 4)) :=
        ⟨hG_diff.mono (ball_subset_closedBall.trans hcb_sub), by
          rw [closure_ball (n : ℂ) (by norm_num)]
          exact (hG_diff.mono hcb_sub).continuousOn⟩
      have hfront : ∀ u ∈ frontier (ball (n : ℂ) (1 / 4)),
          ‖G u‖ ≤ (C * Real.exp (A / 2 + k' / 4) / m₀) * Real.exp (A * w.re) := by
        intro u hu
        rw [frontier_ball (n : ℂ) (by norm_num)] at hu
        have hu_not_nat : ∀ m : ℕ, u ≠ m := by
          rintro m rfl
          rw [mem_sphere_iff_norm] at hu
          have hnorm : ‖((m : ℂ) - (n : ℂ))‖ = |((m : ℝ) - n)| := by
            rw [show ((m : ℂ) - (n : ℂ)) = (((m - n : ℝ)) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs]
          rw [hnorm] at hu
          by_cases hmn : m = n
          · rw [hmn] at hu; norm_num at hu
          · have : (1 : ℤ) ≤ |(m : ℤ) - n| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hmn))
            have : (1 : ℝ) ≤ |((m : ℝ) - n)| := by exact_mod_cast this
            linarith
        rw [hG_eq_div u hu_not_nat, norm_div]
        have hu_sphere : u ∈ sphere ((n : ℤ) : ℂ) (1 / 4) := by simpa using hu
        have hsin_lb := hm₀ n u hu_sphere
        have hu_re_nonneg : 0 ≤ u.re := (hcb_sub (sphere_subset_closedBall hu)).le
        have hfu := hf_bound u hu_re_nonneg
        rw [mem_sphere_iff_norm] at hu
        rw [mem_ball, dist_eq_norm] at hn
        have hu_re_le : u.re ≤ w.re + 1 / 2 := by
          have h1 : u.re - n ≤ ‖u - n‖ := by
            calc u.re - n ≤ |(u - n).re| := by rw [sub_re, natCast_re]; exact le_abs_self _
              _ ≤ ‖u - n‖ := abs_re_le_norm _
          have h2 : n - w.re ≤ ‖w - n‖ := by
            have := abs_re_le_norm (w - n)
            rw [sub_re, natCast_re] at this
            linarith [neg_le_abs (w.re - n)]
          linarith
        have hu_im_le : |u.im| ≤ 1 / 4 := by
          have := abs_im_le_norm (u - n)
          rw [sub_im, natCast_im, sub_zero] at this
          linarith
        calc ‖f u‖ / ‖Complex.sin ((Real.pi : ℂ) * u)‖
            ≤ (C * Real.exp (A * u.re + k' * |u.im|)) / m₀ := by gcongr
          _ ≤ (C * Real.exp (A * (w.re + 1 / 2) + k' * (1 / 4))) / m₀ := by gcongr
          _ = (C * Real.exp (A / 2 + k' / 4) / m₀) * Real.exp (A * w.re) := by
              rw [show A * (w.re + 1 / 2) + k' * (1 / 4) = (A / 2 + k' / 4) + A * w.re by ring,
                Real.exp_add]
              ring
      have hle_front := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG_mmp hfront
        (subset_closure hn)
      refine hle_front.trans ?_
      refine mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · push Not at hball
      have hw_not_nat : ∀ n : ℕ, w ≠ n := by
        intro n rfl
        exact hball n (mem_ball_self (by norm_num))
      rw [hG_eq_div w hw_not_nat, norm_div]
      by_cases him_ge : 1 / 8 ≤ |w.im|
      · have hsin_lb := sin_pi_lower_bound_im him_ge
        have hfu := hf_bound w (by linarith)
        calc ‖f w‖ / ‖Complex.sin ((Real.pi : ℂ) * w)‖
            ≤ (C * Real.exp (A * w.re + k' * |w.im|)) / (c_im * Real.exp (Real.pi * |w.im|)) := by
              gcongr
          _ = (C / c_im) * Real.exp (A * w.re + (k' - Real.pi) * |w.im|) := by
              rw [Real.exp_add, Real.exp_add]
              have h1 : Real.exp (k' * |w.im|) / Real.exp (Real.pi * |w.im|) =
                  Real.exp ((k' - Real.pi) * |w.im|) := by
                rw [← Real.exp_sub]; congr 1; ring
              calc C * (Real.exp (A * w.re) * Real.exp (k' * |w.im|)) / (c_im * Real.exp (Real.pi * |w.im|))
                  = (C / c_im) * (Real.exp (A * w.re) * (Real.exp (k' * |w.im|) / Real.exp (Real.pi * |w.im|))) := by ring_nf
                _ = (C / c_im) * (Real.exp (A * w.re) * Real.exp ((k' - Real.pi) * |w.im|)) := by rw [h1]
          _ ≤ (C / c_im) * Real.exp (A * w.re) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (div_nonneg hC.le hc_im_pos.le)
              have : (k' - Real.pi) * |w.im| ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hk'_lt.le) (abs_nonneg _)
              linarith
          _ ≤ M * Real.exp (A * w.re) := by
              gcongr
              exact (le_max_left _ _).trans (le_max_right _ _)
      · push Not at him_ge
        have hdist_int : ∀ n : ℤ, 1 / 8 ≤ |w.re - n| := by
          intro n
          rcases le_or_gt n 0 with hn | hn
          · have hre_ge : 1 / 2 ≤ w.re - n := by
              have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
              linarith
            rw [abs_of_nonneg (by linarith)]
            linarith
          · have hn_mem := hball n.toNat
            have hn_cast : ((n.toNat : ℕ) : ℂ) = (n : ℂ) := by
              exact_mod_cast Int.toNat_of_nonneg hn.le
            rw [mem_ball, dist_eq_norm, not_lt, hn_cast] at hn_mem
            have hsq : (1 / 4 : ℝ) ^ 2 ≤ ‖w - (n : ℂ)‖ ^ 2 :=
              pow_le_pow_left₀ (by norm_num) hn_mem 2
            rw [Complex.sq_norm, Complex.normSq_apply] at hsq
            simp only [sub_re, sub_im, intCast_re, intCast_im, sub_zero] at hsq
            have him_sq : w.im ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
              rw [← sq_abs w.im]
              exact pow_le_pow_left₀ (abs_nonneg _) him_ge.le 2
            have hre_sq : (1 / 8 : ℝ) ^ 2 ≤ (w.re - n) ^ 2 := by nlinarith
            rw [← sq_abs (w.re - n)] at hre_sq
            exact (abs_le_of_sq_le_sq' hre_sq (abs_nonneg _)).2
        have hsin_lb := hm₁ w him_ge.le hdist_int
        have hfu := hf_bound w (by linarith)
        calc ‖f w‖ / ‖Complex.sin ((Real.pi : ℂ) * w)‖
            ≤ (C * Real.exp (A * w.re + k' * |w.im|)) / m₁ := by gcongr
          _ ≤ (C * Real.exp (A * w.re + k' * (1 / 8))) / m₁ := by gcongr
          _ = (C * Real.exp (k' / 8) / m₁) * Real.exp (A * w.re) := by
              rw [Real.exp_add]; ring_nf
          _ ≤ M * Real.exp (A * w.re) := by
              gcongr
              exact (le_max_right _ _).trans (le_max_right _ _)
  -- Now apply `PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay`
  set ε : ℝ := (Real.pi - k') / Real.pi
  have hε_pos : 0 < ε := div_pos (sub_pos.2 hk'_lt) Real.pi_pos
  let H : ℂ → ℂ := fun z =>
    G (z + 1 / 2) * Complex.exp (-((ε : ℂ) * (z + 1 / 2) * Complex.log (z + 1 / 2)))
  have hH_diff : DiffContOnCl ℂ H {z : ℂ | 0 < z.re} := by
    let U : Set ℂ := {z : ℂ | -1 / 2 < z.re}
    have hcl_sub : closure {z : ℂ | 0 < z.re} ⊆ U := by
      rw [closure_setOfPred_lt_re]
      intro z (hz : 0 ≤ z.re)
      change -1 / 2 < z.re
      linarith
    have hH_U : DifferentiableOn ℂ H U := by
      intro z (hz : -1 / 2 < z.re)
      have hw_re : 0 < (z + 1 / 2).re := by
        simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat]
        norm_num; linarith
      have hG_at : DifferentiableAt ℂ G (z + 1 / 2) :=
        hG_diff.differentiableAt (isOpen_lt continuous_const continuous_re |>.mem_nhds hw_re)
      have hslit : z + 1 / 2 ∈ Complex.slitPlane := Or.inl hw_re
      have hlog_at : DifferentiableAt ℂ Complex.log (z + 1 / 2) :=
        Complex.differentiableAt_log hslit
      have hadd_at : DifferentiableAt ℂ (fun u : ℂ => u + 1 / 2) z :=
        differentiableAt_id.add_const _
      have h1 : DifferentiableAt ℂ (fun u : ℂ => G (u + 1 / 2)) z :=
        DifferentiableAt.comp (g := G) (f := fun u : ℂ => u + 1 / 2) z hG_at hadd_at
      have h2 : DifferentiableAt ℂ (fun u : ℂ =>
          Complex.exp (-((ε : ℂ) * (u + 1 / 2) * Complex.log (u + 1 / 2)))) z :=
        (((hadd_at.const_mul _).mul (hlog_at.comp z hadd_at)).neg).cexp
      exact (h1.mul h2).differentiableWithinAt
    exact ⟨hH_U.mono (fun z (hz : 0 < z.re) => by change -1 / 2 < z.re; linarith),
      (hH_U.mono hcl_sub).continuousOn⟩
  have hre_half : ∀ z : ℂ, (z + 1 / 2).re = z.re + 1 / 2 := fun z => by simp
  have hlog_re : ∀ w : ℂ, 0 < w.re →
      (-((ε : ℂ) * w * Complex.log w)).re =
        -(ε * w.re * Real.log ‖w‖) + ε * w.im * Complex.arg w := by
    intro w _hw
    have hlog_eq : Complex.log w = Real.log ‖w‖ + Complex.arg w * I := rfl
    rw [hlog_eq]
    simp [neg_re, mul_re]
    ring
  have hH_growth : ∃ c < (2 : ℝ), ∃ B,
      H =O[cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}] fun z => Real.exp (B * ‖z‖ ^ c) := by
    refine ⟨1, one_lt_two, A + ε * Real.log 2 + ε * (Real.pi / 2),
      Asymptotics.IsBigO.of_bound (M * Real.exp ((A + ε * Real.log 2 + ε * (Real.pi / 2)) / 2)) ?_⟩
    filter_upwards [eventually_inf_principal.2
      (Eventually.of_forall fun z (hz : z ∈ {z : ℂ | 0 < z.re}) => hz)] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one]
    set w : ℂ := z + 1 / 2
    have hw_re : 1 / 2 ≤ w.re := by rw [hre_half]; linarith
    have hw_pos : 0 < w.re := by linarith
    have hw_norm_ge : 1 / 2 ≤ ‖w‖ := hw_re.trans (re_le_norm w)
    have hlog_lb : -Real.log 2 ≤ Real.log ‖w‖ := by
      rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      exact Real.log_le_log (by norm_num) hw_norm_ge
    have harg_le : |Complex.arg w| ≤ Real.pi / 2 :=
      Complex.abs_arg_le_pi_div_two_iff.2 hw_pos.le
    have hexp_bound : ‖Complex.exp (-((ε : ℂ) * w * Complex.log w))‖ ≤
        Real.exp ((ε * Real.log 2 + ε * (Real.pi / 2)) * ‖w‖) := by
      rw [Complex.norm_exp, hlog_re w hw_pos]
      apply Real.exp_le_exp.2
      have h1 : -(ε * w.re * Real.log ‖w‖) ≤ ε * Real.log 2 * ‖w‖ := by
        calc -(ε * w.re * Real.log ‖w‖) = ε * w.re * (-Real.log ‖w‖) := by ring
          _ ≤ ε * w.re * Real.log 2 := by gcongr; linarith
          _ ≤ ε * ‖w‖ * Real.log 2 := by gcongr; exact re_le_norm w
          _ = ε * Real.log 2 * ‖w‖ := by ring
      have h2 : ε * w.im * Complex.arg w ≤ ε * (Real.pi / 2) * ‖w‖ := by
        calc ε * w.im * Complex.arg w ≤ |ε * w.im * Complex.arg w| := le_abs_self _
          _ = ε * |w.im| * |Complex.arg w| := by
              rw [abs_mul, abs_mul, abs_of_pos hε_pos]
          _ ≤ ε * ‖w‖ * (Real.pi / 2) := by
              gcongr
              exact abs_im_le_norm w
          _ = ε * (Real.pi / 2) * ‖w‖ := by ring
      linarith
    have hGw := hG_bound w hw_re
    have hw_norm_le : ‖w‖ ≤ ‖z‖ + 1 / 2 := by
      calc ‖z + 1 / 2‖ ≤ ‖z‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le z (1 / 2)
        _ = ‖z‖ + 1 / 2 := by
            congr 1
            rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_of_nonneg (by norm_num)]
    have hB_nonneg : 0 ≤ A + ε * Real.log 2 + ε * (Real.pi / 2) := by positivity
    calc ‖H z‖ = ‖G w‖ * ‖Complex.exp (-((ε : ℂ) * w * Complex.log w))‖ := norm_mul _ _
      _ ≤ (M * Real.exp (A * w.re)) * Real.exp ((ε * Real.log 2 + ε * (Real.pi / 2)) * ‖w‖) := by
          gcongr
      _ ≤ (M * Real.exp (A * ‖w‖)) * Real.exp ((ε * Real.log 2 + ε * (Real.pi / 2)) * ‖w‖) := by
          gcongr; exact re_le_norm w
      _ = M * Real.exp ((A + ε * Real.log 2 + ε * (Real.pi / 2)) * ‖w‖) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ M * Real.exp ((A + ε * Real.log 2 + ε * (Real.pi / 2)) * (‖z‖ + 1 / 2)) := by
          gcongr
      _ = M * Real.exp ((A + ε * Real.log 2 + ε * (Real.pi / 2)) / 2) *
            Real.exp ((A + ε * Real.log 2 + ε * (Real.pi / 2)) * ‖z‖) := by
          rw [show (A + ε * Real.log 2 + ε * (Real.pi / 2)) * (‖z‖ + 1 / 2) =
            (A + ε * Real.log 2 + ε * (Real.pi / 2)) / 2 +
            (A + ε * Real.log 2 + ε * (Real.pi / 2)) * ‖z‖ by ring, Real.exp_add]
          ring
  have hH_re : Asymptotics.SuperpolynomialDecay atTop Real.exp fun x : ℝ => ‖H x‖ := by
    intro n
    have hbound : ∀ᶠ x : ℝ in atTop,
        ‖Real.exp x ^ n * ‖H x‖‖ ≤ M * Real.exp (A / 2 + (n + A - ε * Real.log (x + 1 / 2)) * x) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hnonneg : 0 ≤ Real.exp x ^ n * ‖H x‖ := by positivity
      rw [Real.norm_of_nonneg hnonneg]
      set w : ℂ := (x : ℂ) + 1 / 2
      have hw_real : w = ((x + 1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      have hw_re : 1 / 2 ≤ w.re := by rw [hw_real, ofReal_re]; linarith
      have hw_pos : 0 < w.re := by linarith
      have hw_im : w.im = 0 := by rw [hw_real, ofReal_im]
      have hw_norm : ‖w‖ = x + 1 / 2 := by
        rw [hw_real, Complex.norm_of_nonneg (by linarith)]
      have hexp_val : ‖Complex.exp (-((ε : ℂ) * w * Complex.log w))‖ =
          Real.exp (-(ε * (x + 1 / 2) * Real.log (x + 1 / 2))) := by
        rw [Complex.norm_exp, hlog_re w hw_pos, hw_im, mul_zero, zero_mul, add_zero,
          hw_norm, hw_real, ofReal_re]
      have hGw := hG_bound w hw_re
      rw [hw_real, ofReal_re] at hGw
      have hH_le : ‖H (x : ℂ)‖ ≤ M * Real.exp (A * (x + 1 / 2) - ε * (x + 1 / 2) * Real.log (x + 1 / 2)) := by
        calc ‖H (x : ℂ)‖ = ‖G w‖ * ‖Complex.exp (-((ε : ℂ) * w * Complex.log w))‖ := norm_mul _ _
          _ ≤ (M * Real.exp (A * (x + 1 / 2))) * Real.exp (-(ε * (x + 1 / 2) * Real.log (x + 1 / 2))) := by
              rw [hexp_val, hw_real]
              exact mul_le_mul_of_nonneg_right hGw (Real.exp_pos _).le
          _ = M * Real.exp (A * (x + 1 / 2) - ε * (x + 1 / 2) * Real.log (x + 1 / 2)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2
      have hlog_pos : 0 ≤ Real.log (x + 1 / 2) := Real.log_nonneg (by linarith)
      calc Real.exp x ^ n * ‖H (x : ℂ)‖
          = Real.exp ((n : ℝ) * x) * ‖H (x : ℂ)‖ := by rw [← Real.exp_natCast_mul]
        _ ≤ Real.exp ((n : ℝ) * x) *
              (M * Real.exp (A * (x + 1 / 2) - ε * (x + 1 / 2) * Real.log (x + 1 / 2))) := by
            gcongr
        _ = M * Real.exp ((n : ℝ) * x + A * (x + 1 / 2) - ε * (x + 1 / 2) * Real.log (x + 1 / 2)) := by
            rw [← mul_assoc, mul_comm (Real.exp ((n : ℝ) * x)) M, mul_assoc, ← Real.exp_add]
            congr 2; ring
        _ ≤ M * Real.exp (A / 2 + (n + A - ε * Real.log (x + 1 / 2)) * x) := by
            gcongr
            have h_nonneg : 0 ≤ (ε / 2) * Real.log (x + 1 / 2) := by positivity
            have h_alg : (n : ℝ) * x + A * (x + 1 / 2) - ε * (x + 1 / 2) * Real.log (x + 1 / 2) =
                A / 2 + (n + A - ε * Real.log (x + 1 / 2)) * x - (ε / 2) * Real.log (x + 1 / 2) := by ring
            linarith
    have htend : Tendsto (fun x : ℝ => M * Real.exp (A / 2 + (n + A - ε * Real.log (x + 1 / 2)) * x))
        atTop (𝓝 0) := by
      have hlog_t : Tendsto (fun x : ℝ => Real.log (x + 1 / 2)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
      have hcoeff : ∀ᶠ x : ℝ in atTop, (n : ℝ) + A - ε * Real.log (x + 1 / 2) ≤ -1 := by
        filter_upwards [(hlog_t.const_mul_atTop hε_pos).eventually_ge_atTop ((n : ℝ) + A + 1)]
          with x hx
        linarith
      have hexp_le : ∀ᶠ x : ℝ in atTop,
          ‖M * Real.exp (A / 2 + (n + A - ε * Real.log (x + 1 / 2)) * x)‖ ≤
            M * Real.exp (A / 2 - x) := by
        filter_upwards [hcoeff, eventually_ge_atTop (0 : ℝ)] with x hcx hx0
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr
        nlinarith
      have hlim : Tendsto (fun x : ℝ => M * Real.exp (A / 2 - x)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => M * Real.exp (A / 2) * Real.exp (-x)) atTop (𝓝 0) := by
          simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
            (M * Real.exp (A / 2))
        refine h1.congr fun x => ?_
        rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
      exact squeeze_zero_norm' hexp_le hlim
    exact squeeze_zero_norm' hbound htend
  have hH_im : ∃ C_im : ℝ, ∀ y : ℝ, ‖H (y * I)‖ ≤ C_im := by
    refine ⟨(C * Real.exp (A / 2 + (ε / 2) * Real.log 2) /
      ((1 - Real.exp (-Real.pi / 2)) / 2)), fun y => ?_⟩
    set w : ℂ := (y : ℂ) * I + 1 / 2
    have hw_re : w.re = 1 / 2 := by simp [w]
    have hw_im : w.im = y := by simp [w]
    have hw_pos : 0 < w.re := by linarith
    have hw_not_nat : ∀ n : ℕ, w ≠ n := by
      intro n h
      have := congrArg Complex.re h
      rw [hw_re, natCast_re] at this
      have h2 : (1 : ℝ) = 2 * n := by linarith
      have : (1 : ℤ) = 2 * n := by exact_mod_cast h2
      omega
    rw [show H ((y : ℂ) * I) = G w * Complex.exp (-((ε : ℂ) * w * Complex.log w)) from rfl,
      norm_mul, hG_eq_div w hw_not_nat, norm_div]
    have hsin_w : Complex.sin ((Real.pi : ℂ) * w) = (Real.cosh (Real.pi * y) : ℂ) := by
      have harg : (Real.pi : ℂ) * w = Real.pi / 2 + (Real.pi * y : ℝ) * I := by
        simp only [w]; push_cast; ring
      rw [harg, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two]
      simp only [one_mul, zero_mul, add_zero, Complex.cos_mul_I]
      rw [← Complex.ofReal_cosh_ofReal_re, Complex.cosh_ofReal_re]
    have hcosh_lb : ((1 - Real.exp (-Real.pi / 2)) / 2) * Real.exp (Real.pi * |y|) ≤
        ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
      rw [hsin_w, Complex.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_eq]
      have h1 : Real.exp (Real.pi * |y|) ≤ Real.exp (Real.pi * y) + Real.exp (-(Real.pi * y)) := by
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]
          linarith [Real.exp_pos (-(Real.pi * y))]
        · rw [abs_of_nonpos hy, mul_neg]
          linarith [Real.exp_pos (Real.pi * y)]
      have h2 : (1 - Real.exp (-Real.pi / 2)) * Real.exp (Real.pi * |y|) ≤ Real.exp (Real.pi * |y|) := by
        have : Real.exp (-Real.pi / 2) ≥ 0 := (Real.exp_pos _).le
        nlinarith [Real.exp_pos (Real.pi * |y|)]
      linarith
    have hc_pos : 0 < (1 - Real.exp (-Real.pi / 2)) / 2 := by
      have : Real.exp (-Real.pi / 2) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
      linarith
    have hfw : ‖f w‖ ≤ C * Real.exp (A / 2 + k' * |y|) := by
      have := hf_bound w hw_pos.le
      rwa [hw_re, hw_im, mul_one_div] at this
    have hexp_w : ‖Complex.exp (-((ε : ℂ) * w * Complex.log w))‖ ≤
        Real.exp ((ε / 2) * Real.log 2 + (ε * (Real.pi / 2)) * |y|) := by
      rw [Complex.norm_exp, hlog_re w hw_pos, hw_re, hw_im]
      apply Real.exp_le_exp.2
      have hnorm_ge : 1 / 2 ≤ ‖w‖ := by rw [← hw_re]; exact re_le_norm w
      have hlog_lb : -Real.log 2 ≤ Real.log ‖w‖ := by
        rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
        exact Real.log_le_log (by norm_num) hnorm_ge
      have h1 : -(ε * (1 / 2) * Real.log ‖w‖) ≤ (ε / 2) * Real.log 2 := by nlinarith
      have harg_le : |Complex.arg w| ≤ Real.pi / 2 :=
        Complex.abs_arg_le_pi_div_two_iff.2 hw_pos.le
      have h2 : ε * y * Complex.arg w ≤ ε * (Real.pi / 2) * |y| := by
        calc ε * y * Complex.arg w ≤ |ε * y * Complex.arg w| := le_abs_self _
          _ = ε * |y| * |Complex.arg w| := by rw [abs_mul, abs_mul, abs_of_pos hε_pos]
          _ ≤ ε * |y| * (Real.pi / 2) := by gcongr
          _ = ε * (Real.pi / 2) * |y| := by ring
      linarith
    have hrate : k' + ε * (Real.pi / 2) - Real.pi ≤ 0 := by
      have : ε * (Real.pi / 2) = (Real.pi - k') / 2 := by
        simp only [ε]; field_simp [Real.pi_ne_zero]
      linarith
    calc ‖f w‖ / ‖Complex.sin ((Real.pi : ℂ) * w)‖ * ‖Complex.exp (-((ε : ℂ) * w * Complex.log w))‖
        ≤ (C * Real.exp (A / 2 + k' * |y|)) /
            (((1 - Real.exp (-Real.pi / 2)) / 2) * Real.exp (Real.pi * |y|)) *
            Real.exp ((ε / 2) * Real.log 2 + (ε * (Real.pi / 2)) * |y|) := by
          gcongr
      _ = (C * Real.exp (A / 2 + (ε / 2) * Real.log 2) / ((1 - Real.exp (-Real.pi / 2)) / 2)) *
            Real.exp ((k' + ε * (Real.pi / 2) - Real.pi) * |y|) := by
          have hA : Real.exp (A / 2 + (ε / 2) * Real.log 2) =
              Real.exp (A / 2) * Real.exp ((ε / 2) * Real.log 2) := Real.exp_add _ _
          have h1 : Real.exp (A / 2 + k' * |y|) = Real.exp (A / 2) * Real.exp (k' * |y|) :=
            Real.exp_add _ _
          have h2 : Real.exp ((ε / 2) * Real.log 2 + (ε * (Real.pi / 2)) * |y|) =
              Real.exp ((ε / 2) * Real.log 2) * Real.exp ((ε * (Real.pi / 2)) * |y|) :=
            Real.exp_add _ _
          have h3 : Real.exp (k' * |y|) * Real.exp ((ε * (Real.pi / 2)) * |y|) /
              Real.exp (Real.pi * |y|) = Real.exp ((k' + ε * (Real.pi / 2) - Real.pi) * |y|) := by
            rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
          rw [hA, h1, h2, ← h3]
          field_simp [hc_pos.ne', (Real.exp_pos (Real.pi * |y|)).ne']
      _ ≤ C * Real.exp (A / 2 + (ε / 2) * Real.log 2) / ((1 - Real.exp (-Real.pi / 2)) / 2) := by
          apply mul_le_of_le_one_right (by positivity)
          exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hrate (abs_nonneg y))
  have hH_zero := PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay
    hH_diff hH_growth hH_re hH_im
  -- Deduce `f w = 0` for `1 / 2 ≤ w.re`, hence on `{0 < w.re}` by identity theorem, hence on `{0 ≤ w.re}`
  have hf_half : ∀ w : ℂ, 1 / 2 ≤ w.re → f w = 0 := by
    intro w hw
    have hw' : 0 ≤ (w - 1 / 2).re := by simp; linarith
    have hHw := hH_zero hw'
    simp only [H, Pi.zero_apply, sub_add_cancel, mul_eq_zero, Complex.exp_ne_zero, or_false] at hHw
    by_cases hnat : ∃ n : ℕ, w = (n : ℂ)
    · rcases hnat with ⟨n, rfl⟩; exact hzeros n
    · rw [hG_eq_div w (fun n hn => hnat ⟨n, hn⟩)] at hHw
      by_cases hsin : Complex.sin ((Real.pi : ℂ) * w) = 0
      · rw [Complex.sin_eq_zero_iff] at hsin
        obtain ⟨m, hm⟩ := hsin
        have hw_eq : w = (m : ℂ) :=
          mul_left_cancel₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) (by rw [hm, mul_comm])
        have hm_pos : (0 : ℝ) < m := by
          have : (0 : ℝ) < w.re := by linarith
          rwa [hw_eq, intCast_re] at this
        exfalso
        exact hnat ⟨m.toNat, by rw [hw_eq]; exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast hm_pos.le : 0 ≤ m)).symm⟩
      · exact (div_eq_zero_iff.1 hHw).resolve_right hsin
  -- Identity theorem on `{w : ℂ | 0 < w.re}`
  have hf_open : EqOn f 0 {w : ℂ | 0 < w.re} := by
    have hU_open : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
    have hU_conn : IsPreconnected {w : ℂ | 0 < w.re} :=
      (convex_halfSpace_re_gt 0).isPreconnected
    have hf_anal : AnalyticOnNhd ℂ f {w : ℂ | 0 < w.re} :=
      hf.differentiableOn.analyticOnNhd hU_open
    refine hf_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn (z₀ := (1 : ℂ))
      (by simp) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re)] with w hw
    exact hf_half w hw.le
  -- Extend to closure `{w : ℂ | 0 ≤ w.re}` by continuity
  have hf_cl : EqOn f 0 {w : ℂ | 0 ≤ w.re} := by
    simpa only [closure_setOfPred_lt_re, Pi.zero_def] using
      hf_open.of_subset_closure hf.continuousOn continuousOn_const subset_closure .rfl
  exact hf_cl

end CarlsonsTheorem
