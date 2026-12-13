/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Intercept Theorem (Thales's Basic Proportionality Theorem)

This file formalizes the **Intercept theorem** in any real normed space `E`:
for two distinct lines through `S` with linearly independent directions `u, v : E` containing
`A = S + a • u`, `C = S + c • u` and `B = S + b • v`, `D = S + d • v` (`a, b, c, d ≠ 0`),
1. `intercept_signed_ratio`: if `AB ∥ CD`, then `a / c = b / d`.
2. `intercept_theorem`: if `AB ∥ CD`, then
   `dist S A / dist S C = dist S B / dist S D` and `dist S A / dist S C = dist A B / dist C D`.
3. `intercept_segment_ratio`: if `AB ∥ CD` and `A ≠ C`, then
   `dist S A / dist A C = dist S B / dist B D`.
4. `intercept_converse`: if `a / c = b / d`, then `AB ∥ CD`.
-/

namespace InterceptTheorem

public section

/-- Two nonzero vectors `x, y : E` are parallel when `x = t • y` for some `t ≠ 0`. -/
@[expose] public def ParallelVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ x = t • y

private lemma indep_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} (hind : ∀ α β : ℝ, α • u + β • v = 0 → α = 0 ∧ β = 0) :
    u ≠ 0 ∧ v ≠ 0 := by
  constructor
  · intro hu
    have h := (hind 1 0 (by simp [hu])).1
    exact one_ne_zero h
  · intro hv
    have h := (hind 0 1 (by simp [hv])).2
    exact one_ne_zero h

/-- **Intercept theorem (signed ratio)**: if `B - A` is parallel to `D - C`, then
`a / c = b / d`. -/
public theorem intercept_signed_ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S u v : E} {a b c d : ℝ}
    (hind : ∀ α β : ℝ, α • u + β • v = 0 → α = 0 ∧ β = 0)
    (hc : c ≠ 0) (hd : d ≠ 0)
    (hpar : ParallelVec ((S + b • v) - (S + a • u)) ((S + d • v) - (S + c • u))) :
    a / c = b / d := by
  rcases hpar with ⟨t, _, ht⟩
  have hlin : (t * c - a) • u + (b - t * d) • v = 0 := by
    calc (t * c - a) • u + (b - t * d) • v
        = ((S + b • v) - (S + a • u)) - t • ((S + d • v) - (S + c • u)) := by
          simp only [add_sub_add_left_eq_sub, smul_sub, sub_smul, mul_smul]; abel
      _ = 0 := by rw [ht, sub_self]
  obtain ⟨hu0, hv0⟩ := hind (t * c - a) (b - t * d) hlin
  have hac : a = t * c := by linarith
  have hbd : b = t * d := by linarith
  rw [hac, hbd, mul_div_cancel_right₀ _ hc, mul_div_cancel_right₀ _ hd]

/-- **Intercept theorem (distance ratios)**: if `AB ∥ CD`, then
`dist S A / dist S C = dist S B / dist S D` and `dist S A / dist S C = dist A B / dist C D`. -/
public theorem intercept_theorem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S u v : E} {a b c d : ℝ}
    (hind : ∀ α β : ℝ, α • u + β • v = 0 → α = 0 ∧ β = 0)
    (hc : c ≠ 0) (hd : d ≠ 0)
    (hpar : ParallelVec ((S + b • v) - (S + a • u)) ((S + d • v) - (S + c • u))) :
    dist S (S + a • u) / dist S (S + c • u) = dist S (S + b • v) / dist S (S + d • v) ∧
      dist S (S + a • u) / dist S (S + c • u) =
        dist (S + a • u) (S + b • v) / dist (S + c • u) (S + d • v) := by
  obtain ⟨hu_ne, hv_ne⟩ := indep_ne_zero hind
  have hratio : a / c = b / d := intercept_signed_ratio hind hc hd hpar
  rcases hpar with ⟨t, ht0, ht⟩
  have hlin : (t * c - a) • u + (b - t * d) • v = 0 := by
    calc (t * c - a) • u + (b - t * d) • v
        = ((S + b • v) - (S + a • u)) - t • ((S + d • v) - (S + c • u)) := by
          simp only [add_sub_add_left_eq_sub, smul_sub, sub_smul, mul_smul]; abel
      _ = 0 := by rw [ht, sub_self]
  obtain ⟨hu0, _⟩ := hind (t * c - a) (b - t * d) hlin
  have hac : a = t * c := by linarith
  have hDC_ne : (S + d • v) - (S + c • u) ≠ 0 := by
    intro h0
    have h1 : (-c) • u + d • v = 0 := by
      calc (-c) • u + d • v = (S + d • v) - (S + c • u) := by
            simp only [add_sub_add_left_eq_sub, neg_smul]; abel
        _ = 0 := h0
    exact hc (neg_eq_zero.mp (hind (-c) d h1).1)
  have hSA : dist S (S + a • u) = |a| * ‖u‖ := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hSC : dist S (S + c • u) = |c| * ‖u‖ := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hSB : dist S (S + b • v) = |b| * ‖v‖ := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hSD : dist S (S + d • v) = |d| * ‖v‖ := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  have hSA_SC : dist S (S + a • u) / dist S (S + c • u) = |t| := by
    rw [hSA, hSC, hac, abs_mul]
    have hc_abs : |c| ≠ 0 := abs_ne_zero.mpr hc
    field_simp [hu_norm, hc_abs]
  have hSB_SD : dist S (S + b • v) / dist S (S + d • v) = |t| := by
    rw [hSB, hSD]
    have hbd : b = t * d := by
      rw [hac, mul_div_cancel_right₀ _ hc] at hratio
      exact (div_eq_iff hd).mp hratio.symm
    rw [hbd, abs_mul]
    have hd_abs : |d| ≠ 0 := abs_ne_zero.mpr hd
    field_simp [hv_norm, hd_abs]
  have hAB_CD : dist (S + a • u) (S + b • v) / dist (S + c • u) (S + d • v) = |t| := by
    rw [dist_comm (S + a • u) (S + b • v), dist_comm (S + c • u) (S + d • v),
      dist_eq_norm, dist_eq_norm, ht, norm_smul, Real.norm_eq_abs]
    have hnorm_ne : ‖(S + d • v) - (S + c • u)‖ ≠ 0 := norm_ne_zero_iff.mpr hDC_ne
    field_simp [hnorm_ne]
  exact ⟨hSA_SC.trans hSB_SD.symm, hSA_SC.trans hAB_CD.symm⟩

/-- **Intercept theorem (segment-piece ratio)**: if `AB ∥ CD` and `a ≠ c`, then
`dist S A / dist A C = dist S B / dist B D`. -/
public theorem intercept_segment_ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S u v : E} {a b c d : ℝ}
    (hind : ∀ α β : ℝ, α • u + β • v = 0 → α = 0 ∧ β = 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hac_ne : a ≠ c)
    (hpar : ParallelVec ((S + b • v) - (S + a • u)) ((S + d • v) - (S + c • u))) :
    dist S (S + a • u) / dist (S + a • u) (S + c • u) =
      dist S (S + b • v) / dist (S + b • v) (S + d • v) := by
  obtain ⟨hu_ne, hv_ne⟩ := indep_ne_zero hind
  have hratio : a / c = b / d := intercept_signed_ratio hind hc hd hpar
  rcases hpar with ⟨t, _, ht⟩
  have hlin : (t * c - a) • u + (b - t * d) • v = 0 := by
    calc (t * c - a) • u + (b - t * d) • v
        = ((S + b • v) - (S + a • u)) - t • ((S + d • v) - (S + c • u)) := by
          simp only [add_sub_add_left_eq_sub, smul_sub, sub_smul, mul_smul]; abel
      _ = 0 := by rw [ht, sub_self]
  obtain ⟨hu0, _⟩ := hind (t * c - a) (b - t * d) hlin
  have hac : a = t * c := by linarith
  have hbd : b = t * d := by
    rw [hac, mul_div_cancel_right₀ _ hc] at hratio
    exact (div_eq_iff hd).mp hratio.symm
  have ht1 : 1 - t ≠ 0 := by
    intro h1
    apply hac_ne
    have : t = 1 := by linarith
    rw [hac, this, one_mul]
  have hSA : dist S (S + a • u) = |a| * ‖u‖ := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hAC : dist (S + a • u) (S + c • u) = |c - a| * ‖u‖ := by
    rw [dist_comm, dist_eq_norm, show (S + c • u) - (S + a • u) = (c - a) • u by
        simp only [add_sub_add_left_eq_sub, sub_smul],
      norm_smul, Real.norm_eq_abs]
  have hSB : dist S (S + b • v) = |b| * ‖v‖ := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hBD : dist (S + b • v) (S + d • v) = |d - b| * ‖v‖ := by
    rw [dist_comm, dist_eq_norm, show (S + d • v) - (S + b • v) = (d - b) • v by
        simp only [add_sub_add_left_eq_sub, sub_smul],
      norm_smul, Real.norm_eq_abs]
  have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  have h1t_abs : |1 - t| ≠ 0 := abs_ne_zero.mpr ht1
  have hc_abs : |c| ≠ 0 := abs_ne_zero.mpr hc
  have hd_abs : |d| ≠ 0 := abs_ne_zero.mpr hd
  rw [hSA, hAC, hSB, hBD, hac, hbd, show c - t * c = (1 - t) * c by ring,
    show d - t * d = (1 - t) * d by ring, abs_mul, abs_mul, abs_mul, abs_mul]
  field_simp [hu_norm, hv_norm, h1t_abs, hc_abs, hd_abs]

/-- **Converse of the Intercept theorem**: if `a / c = b / d` (`a, c, d ≠ 0`), then
`AB ∥ CD`. -/
public theorem intercept_converse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S u v : E) {a b c d : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hratio : a / c = b / d) :
    ParallelVec ((S + b • v) - (S + a • u)) ((S + d • v) - (S + c • u)) := by
  refine ⟨a / c, div_ne_zero ha hc, ?_⟩
  have hac : a = (a / c) * c := (div_mul_cancel₀ a hc).symm
  have hbd : b = (a / c) * d := (div_eq_iff hd).mp hratio.symm
  calc (S + b • v) - (S + a • u)
      = ((a / c) * d) • v - ((a / c) * c) • u := by
        rw [← hac, ← hbd]; simp only [add_sub_add_left_eq_sub]
    _ = (a / c) • ((S + d • v) - (S + c • u)) := by
        simp only [add_sub_add_left_eq_sub, smul_sub, mul_smul]

end

end InterceptTheorem
