/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# 1D Morrey-Sobolev Embedding Theorem

This file formalizes the one-dimensional Sobolev embedding theorem `W^{1,p}([a, b]) ↪ C^{0, 1 - 1/p}([a, b])`
and `W^{1,p}([a, b]) ↪ L^∞([a, b])` for `1 < p`:
1. `morrey_sobolev_holder`: `|u x - u y| ≤ (∫ t in a..b, |u' t|^p)^(1/p) * |x - y|^(1 - 1/p)` for all `x, y ∈ [a, b]`.
2. `sobolev_linfty_bound` & `sobolev_sup_bound`:
   `|u x| ≤ (b - a)^(-1/p) * ‖u‖_{L^p} + (b - a)^(1 - 1/p) * ‖u'‖_{L^p}` for all `x ∈ [a, b]`.
3. `hilbert_sobolev_holder`: the `p = 2` Hilbert-Sobolev specialization `H¹([a, b]) ↪ C^{0, 1/2}([a, b])`.
-/

@[expose] public section

namespace SobolevEmbedding1D

open MeasureTheory Filter
open scoped ENNReal

section Helpers

private lemma memLp_of_le_sub {p : ℝ} {a b y x : ℝ} (hy : a ≤ y) (hx : x ≤ b) {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ioc a b))) :
    MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ioc y x)) :=
  hf.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc hy hx) le_rfl)

private lemma holder_interval_abs_le {p : ℝ} (hp : 1 < p) {y x : ℝ} (hyx : y ≤ x)
    {f : ℝ → ℝ} (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ioc y x))) :
    ∫ t in y..x, |f t| ≤ (∫ t in y..x, |f t| ^ p) ^ (1 / p) * (x - y) ^ (1 - 1 / p) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc y x)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    have hp1 : p - 1 ≠ 0 := by linarith
    have hp0 : p ≠ 0 := by linarith
    dsimp [q]
    field_simp [hp1, hp0]
    ring
  have h1q : 1 / q = 1 - 1 / p := by
    simp only [one_div]
    linarith [hpq.inv_add_inv_eq_one]
  have hf_abs : MemLp (fun t => |f t|) (ENNReal.ofReal p) (volume.restrict (Set.Ioc y x)) :=
    hf.abs
  have hg_one : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal q) (volume.restrict (Set.Ioc y x)) :=
    memLp_const 1
  have h_holder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ => zero_le_one)
    hf_abs hg_one
  have h_lhs : ∫ t in y..x, |f t| = ∫ t, |f t| * (1 : ℝ) ∂(volume.restrict (Set.Ioc y x)) := by
    rw [intervalIntegral.integral_of_le hyx]
    simp
  have h_rhs1 : ∫ t, |f t| ^ p ∂(volume.restrict (Set.Ioc y x)) = ∫ t in y..x, |f t| ^ p :=
    (intervalIntegral.integral_of_le hyx).symm
  have h_rhs2 : (∫ _t : ℝ, (1 : ℝ) ^ q ∂(volume.restrict (Set.Ioc y x))) ^ (1 / q) =
      (x - y) ^ (1 - 1 / p) := by
    simp only [Real.one_rpow, integral_const, Measure.restrict_apply_univ, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hyx), h1q]
  rw [← h_lhs, h_rhs1, h_rhs2] at h_holder
  exact h_holder

end Helpers

/-- **Part (1) — 1D Morrey-Sobolev Hölder embedding (`W^{1,p} ↪ C^{0, 1 - 1/p}`)**:
If `1 < p`, `a ≤ b`, `u' ∈ L^p([a, b])`, and `u x - u y = ∫ t in y..x, u' t` for all
`x, y ∈ [a, b]`, then
`|u x - u y| ≤ (∫ t in a..b, |u' t| ^ p) ^ (1 / p) * |x - y| ^ (1 - 1 / p)`. -/
theorem morrey_sobolev_holder {p : ℝ} (hp : 1 < p) {a b : ℝ} (hab : a ≤ b)
    {u u' : ℝ → ℝ} (hu'_mem : MemLp u' (ENNReal.ofReal p) (volume.restrict (Set.Ioc a b)))
    (h_ftc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, u x - u y = ∫ t in y..x, u' t)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |u x - u y| ≤ (∫ t in a..b, |u' t| ^ p) ^ (1 / p) * |x - y| ^ (1 - 1 / p) := by
  suffices h_ordered : ∀ {x₀ y₀ : ℝ}, x₀ ∈ Set.Icc a b → y₀ ∈ Set.Icc a b → y₀ ≤ x₀ →
      |u x₀ - u y₀| ≤ (∫ t in a..b, |u' t| ^ p) ^ (1 / p) * (x₀ - y₀) ^ (1 - 1 / p) by
    rcases le_total y x with hyx | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h_ordered hx hy hyx
    · rw [abs_sub_comm (u x) (u y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h_ordered hy hx hxy
  intro x₀ y₀ hx₀ hy₀ hyx
  have hu'_sub : MemLp u' (ENNReal.ofReal p) (volume.restrict (Set.Ioc y₀ x₀)) :=
    memLp_of_le_sub hy₀.1 hx₀.2 hu'_mem
  have hu'_int : IntervalIntegrable u' volume y₀ x₀ := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc y₀ x₀)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp.le
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hyx).mpr (hu'_sub.integrable h1_le)
  rw [h_ftc x₀ hx₀ y₀ hy₀]
  calc |∫ t in y₀..x₀, u' t|
      ≤ ∫ t in y₀..x₀, |u' t| := intervalIntegral.abs_integral_le_integral_abs hyx
    _ ≤ (∫ t in y₀..x₀, |u' t| ^ p) ^ (1 / p) * (x₀ - y₀) ^ (1 - 1 / p) :=
        holder_interval_abs_le hp hyx hu'_sub
    _ ≤ (∫ t in a..b, |u' t| ^ p) ^ (1 / p) * (x₀ - y₀) ^ (1 - 1 / p) := by
        gcongr
        · exact intervalIntegral.integral_nonneg hyx fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
        · rw [intervalIntegral.integral_of_le hyx, intervalIntegral.integral_of_le hab]
          have hu'_ab_p : Integrable (fun t => |u' t| ^ p) (volume.restrict (Set.Ioc a b)) := by
            have h_norm := hu'_mem.integrable_norm_rpow (by positivity) (by simp)
            simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using h_norm
          exact setIntegral_mono_set hu'_ab_p (Eventually.of_forall fun _ =>
            Real.rpow_nonneg (abs_nonneg _) _) (Eventually.of_forall (Set.Ioc_subset_Ioc hy₀.1 hx₀.2))

/-- **Part (2a) — `W^{1,p}([a, b]) ↪ L^∞([a, b])` Sobolev inequality**:
If `1 < p`, `a < b`, `u, u' ∈ L^p([a, b])`, and `u` satisfies FTC with derivative `u'`, then for
every `x ∈ [a, b]`:
`|u x| ≤ (b - a) ^ (-(1 / p)) * (∫ t in a..b, |u t| ^ p) ^ (1 / p) + (b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p)`. -/
theorem sobolev_linfty_bound {p : ℝ} (hp : 1 < p) {a b : ℝ} (hab : a < b)
    {u u' : ℝ → ℝ} (hu_mem : MemLp u (ENNReal.ofReal p) (volume.restrict (Set.Ioc a b)))
    (hu'_mem : MemLp u' (ENNReal.ofReal p) (volume.restrict (Set.Ioc a b)))
    (h_ftc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, u x - u y = ∫ t in y..x, u' t)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |u x| ≤ (b - a) ^ (-(1 / p)) * (∫ t in a..b, |u t| ^ p) ^ (1 / p) +
      (b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have h_pt : ∀ y ∈ Set.Icc a b, |u x| ≤ |u y| +
      (b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p) := by
    intro y hy
    have h_morrey := morrey_sobolev_holder hp hab.le hu'_mem h_ftc hx hy
    have h_xy_le : |x - y| ≤ b - a := abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
    have h_exp_nn : 0 ≤ 1 - 1 / p := by
      rw [sub_nonneg, div_le_one (by linarith)]
      exact hp.le
    have h_pow_le : |x - y| ^ (1 - 1 / p) ≤ (b - a) ^ (1 - 1 / p) :=
      Real.rpow_le_rpow (abs_nonneg _) h_xy_le h_exp_nn
    have h_mul : (∫ t in a..b, |u' t| ^ p) ^ (1 / p) * |x - y| ^ (1 - 1 / p) ≤
        (b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h_pow_le
        (Real.rpow_nonneg (intervalIntegral.integral_nonneg hab.le fun _ _ =>
          Real.rpow_nonneg (abs_nonneg _) _) _)
    linarith [abs_sub_abs_le_abs_sub (u x) (u y)]
  have hu_int : IntervalIntegrable (fun y => |u y|) volume a b := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp.le
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr (hu_mem.abs.integrable h1_le)
  have h_const_int : IntervalIntegrable (fun _ : ℝ =>
      (b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p)) volume a b :=
    intervalIntegrable_const
  have h_int_le : ∫ _y in a..b, |u x| ≤
      ∫ y in a..b, (|u y| + (b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p)) :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const (hu_int.add h_const_int) h_pt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hu_int h_const_int,
    intervalIntegral.integral_const, smul_eq_mul] at h_int_le
  have h_u_holder := holder_interval_abs_le hp hab.le hu_mem
  have h_avg : |u x| ≤ (b - a)⁻¹ * ((∫ y in a..b, |u y| ^ p) ^ (1 / p) * (b - a) ^ (1 - 1 / p)) +
      (b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p) := by
    have h_le1 : (b - a) * |u x| ≤ (∫ y in a..b, |u y| ^ p) ^ (1 / p) * (b - a) ^ (1 - 1 / p) +
        (b - a) * ((b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p)) := by
      linarith
    have h_le2 := mul_le_mul_of_nonneg_left h_le1 (inv_nonneg.mpr hba_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hba_pos.ne', one_mul, mul_add] at h_le2
    have h_cancel : (b - a)⁻¹ * ((b - a) * ((b - a) ^ (1 - 1 / p) *
        (∫ t in a..b, |u' t| ^ p) ^ (1 / p))) =
        (b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p) := by
      rw [← mul_assoc, inv_mul_cancel₀ hba_pos.ne', one_mul]
    linarith
  have h_pow_id : (b - a)⁻¹ * (b - a) ^ (1 - 1 / p) = (b - a) ^ (-(1 / p)) := by
    rw [← Real.rpow_neg_one (b - a), ← Real.rpow_add hba_pos]
    congr 1; ring
  calc |u x| ≤ (b - a)⁻¹ * (b - a) ^ (1 - 1 / p) * (∫ y in a..b, |u y| ^ p) ^ (1 / p) +
        (b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p) := by
          linarith [show (b - a)⁻¹ * ((∫ y in a..b, |u y| ^ p) ^ (1 / p) * (b - a) ^ (1 - 1 / p)) =
            (b - a)⁻¹ * (b - a) ^ (1 - 1 / p) * (∫ y in a..b, |u y| ^ p) ^ (1 / p) by ring]
    _ = (b - a) ^ (-(1 / p)) * (∫ t in a..b, |u t| ^ p) ^ (1 / p) +
        (b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p) := by rw [h_pow_id]

/-- **Part (2b) — Supremum form of `W^{1,p}([a, b]) ↪ L^∞([a, b])`**:
`sSup ((fun x => |u x|) '' Set.Icc a b) ≤ (b - a) ^ (-(1 / p)) * ‖u‖_{L^p} + (b - a) ^ (1 - 1 / p) * ‖u'‖_{L^p}`. -/
theorem sobolev_sup_bound {p : ℝ} (hp : 1 < p) {a b : ℝ} (hab : a < b)
    {u u' : ℝ → ℝ} (hu_mem : MemLp u (ENNReal.ofReal p) (volume.restrict (Set.Ioc a b)))
    (hu'_mem : MemLp u' (ENNReal.ofReal p) (volume.restrict (Set.Ioc a b)))
    (h_ftc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, u x - u y = ∫ t in y..x, u' t) :
    sSup ((fun x => |u x|) '' Set.Icc a b) ≤
      (b - a) ^ (-(1 / p)) * (∫ t in a..b, |u t| ^ p) ^ (1 / p) +
      (b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p) := by
  refine csSup_le ⟨|u a|, ⟨a, Set.left_mem_Icc.mpr hab.le, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact sobolev_linfty_bound hp hab hu_mem hu'_mem h_ftc hx

/-- **Part (3) — Hilbert-Sobolev specialization (`H¹([a, b]) ↪ C^{0, 1/2}([a, b])`)**:
For `p = 2`, `|u x - u y| ≤ (∫ t in a..b, u' t ^ 2) ^ (1 / 2 : ℝ) * |x - y| ^ (1 / 2 : ℝ)`. -/
theorem hilbert_sobolev_holder {a b : ℝ} (hab : a ≤ b)
    {u u' : ℝ → ℝ} (hu'_mem : MemLp u' 2 (volume.restrict (Set.Ioc a b)))
    (h_ftc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, u x - u y = ∫ t in y..x, u' t)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |u x - u y| ≤ (∫ t in a..b, u' t ^ 2) ^ (1 / 2 : ℝ) * |x - y| ^ (1 / 2 : ℝ) := by
  have hu'_ofReal : MemLp u' (ENNReal.ofReal 2) (volume.restrict (Set.Ioc a b)) := by
    simpa using hu'_mem
  have h := morrey_sobolev_holder (by norm_num : (1 : ℝ) < 2) hab hu'_ofReal h_ftc hx hy
  have h_sq : (fun t => |u' t| ^ (2 : ℝ)) = fun t => u' t ^ 2 := by
    ext t; norm_cast; exact sq_abs (u' t)
  have h_exp : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  simpa [h_sq, h_exp] using h

end SobolevEmbedding1D
