/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# John's Ellipsoid Theorem (Loewner-John `√d` Rounding)

This file formalizes John's ellipsoid theorem for centrally symmetric convex bodies in `ℝ^d`:
1. `exists_max_volume_ellipsoid`: every compact, centrally symmetric convex body `K ⊆ ℝ^d` with
   nonempty interior contains a centered ellipsoid `E = A₀(B_2)` of maximal volume (`|det A₀|`).
2. `john_ball_rounding`: if the unit ball `B_2` is a maximum-volume centered ellipsoid inside a
   centrally symmetric convex set `K ⊆ ℝ^d`, then `K ⊆ √d • B_2`, i.e., `‖u‖ ≤ √d` for all `u ∈ K`.
3. `john_ellipsoid_theorem`: every compact, centrally symmetric convex body `K ⊆ ℝ^d` with
   nonempty interior admits an invertible linear map `A₀` such that
   `A₀(B_2) ⊆ K ⊆ √d • A₀(B_2)`.
-/

@[expose] public section

namespace JohnEllipsoid

open Metric InnerProductSpace
open scoped Pointwise

section Helpers

private lemma zero_mem_interior_of_symm_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (hK_int : (interior K).Nonempty) : (0 : E) ∈ interior K := by
  obtain ⟨x₀, hx₀⟩ := hK_int
  have h_neg : -x₀ ∈ interior K := by
    have h_pre : (Homeomorph.neg E) ⁻¹' K = K := by
      ext x; exact ⟨fun hx => by simpa using hK_symm (-x) hx, fun hx => hK_symm x hx⟩
    rw [← h_pre, ← (Homeomorph.neg E).preimage_interior K]
    simpa using hx₀
  have h0 : (0 : E) = ((1 / 2 : ℝ) • x₀) + ((1 / 2 : ℝ) • (-x₀)) := by
    rw [smul_neg, add_neg_cancel]
  rw [h0]
  exact hK_conv.interior hx₀ h_neg (by positivity) (by positivity) (by norm_num)

private lemma rankOneStretch_mem_convexHull {d : ℕ} (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (hB : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ K)
    {M : ℝ} (hM_gt : 1 < M) (hu : (M • n) ∈ K)
    {α β : ℝ} (hα_ge : 1 ≤ α) (hα_lt : α < M) (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    (h_quad_disc : α ^ 2 - β ^ 2 ≤ M ^ 2 * (1 - β ^ 2)) :
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      (α * inner ℝ n x) • n + β • (x - inner ℝ n x • n) ∈ K := by
  intro x hx
  rw [mem_closedBall, dist_zero_right] at hx
  let s : ℝ := inner ℝ n x
  let y : EuclideanSpace ℝ (Fin d) := x - s • n
  have hy_orth : inner ℝ n y = 0 := by
    dsimp [y, s]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
      sub_self]
  have hx_eq : x = s • n + y := by dsimp [y]; abel
  have h_pyth : s ^ 2 + ‖y‖ ^ 2 ≤ 1 := by
    have h1 : ‖x‖ ^ 2 = s ^ 2 + ‖y‖ ^ 2 := by
      conv_lhs => rw [hx_eq]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs,
        real_inner_smul_left, hy_orth, mul_zero, mul_zero, add_zero]
    nlinarith [norm_nonneg x]
  -- By symmetry `K = -K`, it suffices to prove for `s ≥ 0`.
  suffices h_nonneg : ∀ (s₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)),
      0 ≤ s₀ → inner ℝ n y₀ = 0 → s₀ ^ 2 + ‖y₀‖ ^ 2 ≤ 1 →
      (α * s₀) • n + β • y₀ ∈ K by
    by_cases hs : 0 ≤ s
    · exact h_nonneg s y hs hy_orth h_pyth
    · have h_neg_mem := h_nonneg (-s) (-y) (by linarith)
        (by rw [inner_neg_right, hy_orth, neg_zero]) (by simpa [neg_sq, norm_neg] using h_pyth)
      have h_eq_neg : (α * s) • n + β • y = -((α * -s) • n + β • -y) := by
        simp [smul_neg, neg_smul]; abel
      rw [h_eq_neg]
      exact hK_symm _ h_neg_mem
  intro s₀ y₀ hs₀ hy₀_orth h_pyth₀
  by_cases h_in_ball : (α * s₀) ^ 2 + β ^ 2 * ‖y₀‖ ^ 2 ≤ 1
  · refine hB ?_
    rw [mem_closedBall, dist_zero_right]
    have h_norm_sq : ‖(α * s₀) • n + β • y₀‖ ^ 2 = (α * s₀) ^ 2 + β ^ 2 * ‖y₀‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one,
        norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, hy₀_orth,
        mul_zero, mul_zero, mul_zero, add_zero]
      simp_rw [mul_pow, sq_abs]
      ring
    nlinarith [norm_nonneg ((α * s₀) • n + β • y₀)]
  · push Not at h_in_ball
    -- Since `(α s₀)^2 + β^2 ‖y₀‖^2 > 1` and `s₀^2 + ‖y₀‖^2 ≤ 1`, we have `s₀ > 1 / M` and `M α s₀ > 1`.
    have hs₀_sq_gt : 1 / M ^ 2 < s₀ ^ 2 := by
      by_contra h_le
      push Not at h_le
      have h_le' : (α * s₀) ^ 2 + β ^ 2 * ‖y₀‖ ^ 2 ≤ (α ^ 2 - β ^ 2) * s₀ ^ 2 + β ^ 2 := by
        nlinarith [sq_nonneg β]
      have h_diff_nn : 0 ≤ α ^ 2 - β ^ 2 := by nlinarith
      have h1 : (α ^ 2 - β ^ 2) * s₀ ^ 2 + β ^ 2 ≤ (α ^ 2 - β ^ 2) * (1 / M ^ 2) + β ^ 2 := by
        gcongr
      have h2 : (α ^ 2 - β ^ 2) * (1 / M ^ 2) + β ^ 2 ≤ 1 := by
        have hM2_pos : 0 < M ^ 2 := by positivity
        rw [← sub_nonneg]
        have : 1 - ((α ^ 2 - β ^ 2) * (1 / M ^ 2) + β ^ 2) =
            (M ^ 2 * (1 - β ^ 2) - (α ^ 2 - β ^ 2)) / M ^ 2 := by
          field_simp [hM2_pos.ne']; ring
        rw [this]
        exact div_nonneg (sub_nonneg.mpr h_quad_disc) hM2_pos.le
      linarith
    have hM_s₀_gt : 1 < M * s₀ := by
      have h1 : 1 < M ^ 2 * s₀ ^ 2 := by
        calc 1 = M ^ 2 * (1 / M ^ 2) := by field_simp [(by positivity : M ≠ 0)]
          _ < M ^ 2 * s₀ ^ 2 := mul_lt_mul_of_pos_left hs₀_sq_gt (by positivity)
      nlinarith [mul_nonneg (by linarith : 0 ≤ M) hs₀]
    have h_Mαs_gt : 1 < M * α * s₀ := by nlinarith
    let θ : ℝ := (M * α * s₀ - 1) / (M ^ 2 - 1)
    have hM2_sub_pos : 0 < M ^ 2 - 1 := by nlinarith
    have hθ_pos : 0 < θ := div_pos (by linarith) hM2_sub_pos
    have hs₀_le : s₀ ≤ 1 := by nlinarith [sq_nonneg ‖y₀‖]
    have hθ_lt_one : θ < 1 := by
      rw [div_lt_one hM2_sub_pos]
      nlinarith
    let z : EuclideanSpace ℝ (Fin d) := (1 - θ)⁻¹ • (((α * s₀) • n + β • y₀) - θ • (M • n))
    have hz_mem : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_closedBall, dist_zero_right]
      have h_one_sub_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt_one
      have hz_norm_sq : ‖z‖ ^ 2 = (1 - θ)⁻¹ ^ 2 * ((α * s₀ - θ * M) ^ 2 + β ^ 2 * ‖y₀‖ ^ 2) := by
        dsimp [z]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h_one_sub_pos.le), mul_pow]
        congr 1
        have h_vec : ((α * s₀) • n + β • y₀) - θ • (M • n) = (α * s₀ - θ * M) • n + β • y₀ := by
          rw [smul_smul, sub_smul]; abel
        rw [h_vec, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_left, real_inner_smul_right, hy₀_orth, mul_zero, mul_zero, mul_zero,
          add_zero]
      have h_quad_s : 0 ≤ (M - α * s₀) ^ 2 - (M ^ 2 - 1) * β ^ 2 * (1 - s₀ ^ 2) := by
        -- Quadratic in `s₀` with nonpositive discriminant `(M^2 - 1) β^2 ((α^2 - β^2) - M^2 (1 - β^2)) ≤ 0`.
        have h_lead_pos : 0 < α ^ 2 + (M ^ 2 - 1) * β ^ 2 := by positivity
        have h_id : (α ^ 2 + (M ^ 2 - 1) * β ^ 2) *
            ((M - α * s₀) ^ 2 - (M ^ 2 - 1) * β ^ 2 * (1 - s₀ ^ 2)) =
            ((α ^ 2 + (M ^ 2 - 1) * β ^ 2) * s₀ - M * α) ^ 2 +
              (M ^ 2 - 1) * β ^ 2 * (M ^ 2 * (1 - β ^ 2) - (α ^ 2 - β ^ 2)) := by
          ring
        have h_rhs_nn : 0 ≤ ((α ^ 2 + (M ^ 2 - 1) * β ^ 2) * s₀ - M * α) ^ 2 +
            (M ^ 2 - 1) * β ^ 2 * (M ^ 2 * (1 - β ^ 2) - (α ^ 2 - β ^ 2)) :=
          add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hM2_sub_pos.le (sq_nonneg β))
            (sub_nonneg.mpr h_quad_disc))
        rw [← h_id] at h_rhs_nn
        exact nonneg_of_mul_nonneg_right h_rhs_nn h_lead_pos
      have h_fθ : (α * s₀ - θ * M) ^ 2 + β ^ 2 * (1 - s₀ ^ 2) ≤ (1 - θ) ^ 2 := by
        have h_eq : (M ^ 2 - 1) * ((1 - θ) ^ 2 - (α * s₀ - θ * M) ^ 2 - β ^ 2 * (1 - s₀ ^ 2)) =
            (M - α * s₀) ^ 2 - (M ^ 2 - 1) * β ^ 2 * (1 - s₀ ^ 2) := by
          dsimp [θ]
          field_simp [hM2_sub_pos.ne']
          ring
        have h_nn : 0 ≤ (1 - θ) ^ 2 - (α * s₀ - θ * M) ^ 2 - β ^ 2 * (1 - s₀ ^ 2) := by
          rw [← h_eq] at h_quad_s
          exact nonneg_of_mul_nonneg_right h_quad_s hM2_sub_pos
        linarith
      have h_z_le_one : ‖z‖ ^ 2 ≤ 1 := by
        rw [hz_norm_sq]
        have h_y : (α * s₀ - θ * M) ^ 2 + β ^ 2 * ‖y₀‖ ^ 2 ≤ (1 - θ) ^ 2 := by
          have : β ^ 2 * ‖y₀‖ ^ 2 ≤ β ^ 2 * (1 - s₀ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β)
          linarith
        calc (1 - θ)⁻¹ ^ 2 * ((α * s₀ - θ * M) ^ 2 + β ^ 2 * ‖y₀‖ ^ 2)
            ≤ (1 - θ)⁻¹ ^ 2 * (1 - θ) ^ 2 := by gcongr
          _ = 1 := by field_simp [h_one_sub_pos.ne']
      nlinarith [norm_nonneg z]
    have h_comb : (α * s₀) • n + β • y₀ = θ • (M • n) + (1 - θ) • z := by
      dsimp [z]
      rw [smul_inv_smul₀ (sub_ne_zero.mpr hθ_lt_one.ne')]
      abel
    rw [h_comb]
    exact hK_conv hu (hB hz_mem) hθ_pos.le (sub_nonneg.mpr hθ_lt_one.le) (by ring)

end Helpers

/-- **Part 1 — Existence of a maximum-volume centered ellipsoid**:
For any compact, centrally symmetric convex body `K ⊆ EuclideanSpace ℝ (Fin d)` with nonempty
interior, there exists a continuous linear equivalence `A₀` such that `A₀(B_2) ⊆ K` and
`|det A| ≤ |det A₀|` for every `A` with `A(B_2) ⊆ K`. -/
theorem exists_max_volume_ellipsoid {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (hK_int : (interior K).Nonempty) :
    ∃ A₀ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      (A₀ '' closedBall 0 1 ⊆ K) ∧
      ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        A '' closedBall 0 1 ⊆ K →
        |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| ≤
          |LinearMap.det (A₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| := by
  have h0_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K :=
    zero_mem_interior_of_symm_convex hK_conv hK_symm hK_int
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := by positivity
  have hr'_sub : closedBall (0 : EuclideanSpace ℝ (Fin d)) r' ⊆ K := by
    intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    dsimp [r'] at hx
    exact hr_sub (by rw [mem_ball, dist_zero_right]; linarith)
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
  let S : Set (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    {A | A '' closedBall 0 1 ⊆ K}
  have hS_closed : IsClosed S := by
    have h_eq : S = ⋂ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) | A x ∈ K} := by
      ext A
      simp [S, Set.subset_def, mem_closedBall, dist_zero_right]
    rw [h_eq]
    refine isClosed_biInter fun x _ => ?_
    exact hK_comp.isClosed.preimage (ContinuousLinearMap.apply ℝ _ x).continuous
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max R 0, fun A hA => ?_⟩
    rw [mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun x => ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · have h_unit : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      have hx_ball : (‖x‖⁻¹ • x) ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_closedBall, dist_zero_right, h_unit]
      have hAx_K : A (‖x‖⁻¹ • x) ∈ K := hA ⟨‖x‖⁻¹ • x, hx_ball, rfl⟩
      have hAx_R : ‖A (‖x‖⁻¹ • x)‖ ≤ R := by
        have := hR hAx_K
        rwa [mem_closedBall, dist_zero_right] at this
      rw [map_smul, norm_smul, norm_inv, norm_norm,
        inv_mul_le_iff₀ (norm_pos_iff.mpr hx0), mul_comm] at hAx_R
      exact hAx_R.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))
  have hS_comp : IsCompact S := isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_ne : S.Nonempty := by
    refine ⟨r' • ContinuousLinearMap.id ℝ _, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hx
    refine hr'_sub ?_
    rw [mem_closedBall, dist_zero_right]
    change ‖r' • x‖ ≤ r'
    rw [norm_smul, Real.norm_of_nonneg hr'_pos.le]
    nlinarith
  have h_det_cont : Continuous (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
      |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|) := by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    simp_rw [← LinearMap.det_toMatrix b.toBasis]
    refine Continuous.abs (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_))
    have h_entry : (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap i j) =
        fun A => b.toBasis.repr (A (b j)) i := by
      ext A; simp [LinearMap.toMatrix_apply]
    rw [h_entry]
    have h_coord : Continuous (fun v : EuclideanSpace ℝ (Fin d) => b.toBasis.repr v i) :=
      (b.toBasis.coord i).continuous_of_finiteDimensional
    exact h_coord.comp (ContinuousLinearMap.apply ℝ _ (b j)).continuous
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := hS_comp.exists_isMaxOn hS_ne h_det_cont.continuousOn
  have h_r_det : |LinearMap.det ((r' • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| = r' ^ d := by
    have h_eq : ((r' • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = r' • LinearMap.id := rfl
    rw [h_eq, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_nonneg (pow_nonneg hr'_pos.le d)]
  have hA₀_det_ne : LinearMap.det (A₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    have h_ge := hA₀_max (show (r' • ContinuousLinearMap.id ℝ _) ∈ S from by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall, dist_zero_right] at hx
      refine hr'_sub ?_
      rw [mem_closedBall, dist_zero_right]
      change ‖r' • x‖ ≤ r'
      rw [norm_smul, Real.norm_of_nonneg hr'_pos.le]
      nlinarith)
    change |LinearMap.det ((r' • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| ≤
      |LinearMap.det (A₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| at h_ge
    rw [h_r_det] at h_ge
    have h_pos : 0 < r' ^ d := pow_pos hr'_pos d
    intro h_zero
    rw [h_zero, abs_zero] at h_ge
    linarith
  let e₀ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hA₀_det_ne)).toContinuousLinearEquiv
  have he₀_apply : ∀ x, e₀ x = A₀ x := fun x =>
    LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr hA₀_det_ne) x
  have he₀_det : LinearMap.det (e₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      LinearMap.det (A₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    congr 1; exact LinearMap.ext he₀_apply
  refine ⟨e₀, ?_, ?_⟩
  · have h_img : (e₀ '' closedBall 0 1) = (A₀ '' closedBall 0 1) := by
      ext y; simp [he₀_apply]
    rwa [h_img]
  · intro A hA
    rw [he₀_det]
    exact hA₀_max hA

/-- **Part 2 — John's `√d` rounding theorem (normalized to the unit ball)**:
If `B_2 = closedBall 0 1 ⊆ K` has maximal volume among all centered ellipsoids inside a centrally
symmetric convex set `K ⊆ EuclideanSpace ℝ (Fin d)`, then `K ⊆ √d • B_2`. -/
theorem john_ball_rounding {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (hB : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ K)
    (h_max : ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      A '' closedBall 0 1 ⊆ K →
      |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| ≤ 1) :
    K ⊆ Real.sqrt d • closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  intro u hu
  suffices hu_norm : ‖u‖ ≤ Real.sqrt d by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg d) with h0 | hpos
    · have hu0 : u = 0 := norm_le_zero_iff.mp (by linarith)
      rw [hu0]
      exact ⟨0, mem_closedBall_self zero_le_one, by simp⟩
    · refine ⟨(Real.sqrt d)⁻¹ • u, ?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_le_iff₀ hpos, mul_one]
        exact hu_norm
      · dsimp only; rw [smul_inv_smul₀ hpos.ne']
  by_contra hu_gt
  push Not at hu_gt
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd_ge2
  · have hd_eq : d = 0 := by omega
    subst hd_eq
    have hu0 : u = 0 := Subsingleton.elim u 0
    simp [hu0] at hu_gt
  · -- Case `d = 1`: stretch `B_2` isotropically to `‖u‖ • B_2 ⊆ conv{±u} ⊆ K`.
    have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt (Real.sqrt_nonneg (1 : ℕ)) hu_gt
    have hu_gt1 : 1 < ‖u‖ := by simpa using hu_gt
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ‖u‖ • ContinuousLinearMap.id ℝ _
    have hA_sub : A '' closedBall 0 1 ⊆ K := by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall, dist_zero_right] at hx
      have h_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 :=
        finrank_euclideanSpace_fin
      have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp hu_pos.ne'
      -- In 1D, `‖u‖ • x` lies on the segment between `-u` and `u`.
      let n : EuclideanSpace ℝ (Fin 1) := ‖u‖⁻¹ • u
      have hn : ‖n‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
      have h_col : ∃ c : ℝ, x = c • n := by
        have h_span : Submodule.span ℝ {n} = ⊤ := by
          refine Submodule.eq_top_of_finrank_eq ?_
          rw [h_dim, finrank_span_singleton (norm_ne_zero_iff.mp (by linarith))]
        have hx_mem : x ∈ Submodule.span ℝ {n} := h_span ▸ Submodule.mem_top
        rcases Submodule.mem_span_singleton.mp hx_mem with ⟨c, rfl⟩
        exact ⟨c, rfl⟩
      rcases h_col with ⟨c, rfl⟩
      have hc : |c| ≤ 1 := by
        rwa [norm_smul, Real.norm_eq_abs, hn, mul_one] at hx
      have h_eq : A (c • n) = ((1 + c) / 2) • u + ((1 - c) / 2) • (-u) := by
        have h_un : ‖u‖ • n = u := by dsimp [n]; rw [smul_inv_smul₀ hu_pos.ne']
        change ‖u‖ • (c • n) = _
        rw [smul_comm, h_un, smul_neg, ← sub_eq_add_neg, ← sub_smul]
        congr 1; ring
      rw [h_eq]
      have h_le := abs_le.mp hc
      exact hK_conv hu (hK_symm u hu) (by linarith) (by linarith) (by ring)
    have h_det := h_max A hA_sub
    have hA_det : LinearMap.det (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) = ‖u‖ := by
      have h_eq : (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
          ‖u‖ • LinearMap.id := rfl
      rw [h_eq, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
        pow_one]
    rw [hA_det, abs_of_pos hu_pos] at h_det
    linarith
  · -- Case `d ≥ 2`: rank-1 stretch along `n = u / ‖u‖`.
    have hd_pos : (0 : ℝ) < d := by positivity
    let M : ℝ := ‖u‖
    have hM2_gt : (d : ℝ) < M ^ 2 := by
      have h_sq : Real.sqrt d ^ 2 < M ^ 2 :=
        pow_lt_pow_left₀ hu_gt (Real.sqrt_nonneg d) (by norm_num)
      rwa [Real.sq_sqrt hd_pos.le] at h_sq
    have hM_gt : 1 < M := by
      have : (1 : ℝ) < d := by exact_mod_cast hd_ge2
      nlinarith [norm_nonneg u]
    let n : EuclideanSpace ℝ (Fin d) := M⁻¹ • u
    have hn : ‖n‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ (by linarith)]
    have hu_eq : u = M • n := by dsimp [n]; rw [smul_inv_smul₀ (by linarith)]
    have hu_Mn : M • n ∈ K := by rwa [← hu_eq]
    have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd_ge2
      linarith
    have hM2_sub_pos : 0 < M ^ 2 - 1 := by nlinarith
    -- Choose `c` strictly between `1 / (M^2 - 1)` and `1 / (d - 1)`.
    let c : ℝ := (1 / (M ^ 2 - 1) + 1 / ((d : ℝ) - 1)) / 2
    have hc_lo : 1 / (M ^ 2 - 1) < c := by
      have hlt : 1 / (M ^ 2 - 1) < 1 / ((d : ℝ) - 1) :=
        one_div_lt_one_div_of_lt hd_sub_pos (by linarith)
      dsimp [c]; linarith
    have hc_hi : c < 1 / ((d : ℝ) - 1) := by
      have hlt : 1 / (M ^ 2 - 1) < 1 / ((d : ℝ) - 1) :=
        one_div_lt_one_div_of_lt hd_sub_pos (by linarith)
      dsimp [c]; linarith
    have hc_pos : 0 < c := lt_trans (one_div_pos.mpr hM2_sub_pos) hc_lo
    -- `1 - (d - 1) * c > 0` and `(M^2 - 1) * c - 1 > 0`.
    have h_det_lin : 0 < 1 - ((d : ℝ) - 1) * c := by
      have : ((d : ℝ) - 1) * c < 1 := by
        calc ((d : ℝ) - 1) * c < ((d : ℝ) - 1) * (1 / ((d : ℝ) - 1)) :=
              mul_lt_mul_of_pos_left hc_hi hd_sub_pos
          _ = 1 := by field_simp [hd_sub_pos.ne']
      linarith
    have h_disc_lin : 0 < (M ^ 2 - 1) * c - 1 := by
      have : 1 < (M ^ 2 - 1) * c := by
        calc 1 = (M ^ 2 - 1) * (1 / (M ^ 2 - 1)) := by field_simp [hM2_sub_pos.ne']
          _ < (M ^ 2 - 1) * c := mul_lt_mul_of_pos_left hc_lo hM2_sub_pos
      linarith
    -- Pick `ε > 0` small enough for all bounds.
    let ε₀ : ℝ := min ((M - 1) / 2)
      (min (1 / (2 * c))
        (min ((1 - ((d : ℝ) - 1) * c) / (2 * (((d : ℝ) - 1) * c + 1)))
          ((2 * ((M ^ 2 - 1) * c - 1)) / (1 + M ^ 2 * c ^ 2))))
    have hε₀_pos : 0 < ε₀ := by positivity
    let α : ℝ := 1 + ε₀
    let β : ℝ := 1 - c * ε₀
    have hα_ge : 1 ≤ α := by dsimp [α]; linarith
    have hα_lt : α < M := by
      have : ε₀ ≤ (M - 1) / 2 := min_le_left _ _
      dsimp [α]; linarith
    have hβ_pos : 0 < β := by
      have : ε₀ ≤ 1 / (2 * c) := (min_le_right _ _).trans (min_le_left _ _)
      have : c * ε₀ ≤ 1 / 2 := by
        calc c * ε₀ ≤ c * (1 / (2 * c)) := mul_le_mul_of_nonneg_left this hc_pos.le
          _ = 1 / 2 := by field_simp [hc_pos.ne']
      dsimp [β]; linarith
    have hβ_le : β ≤ 1 := by dsimp [β]; nlinarith
    have h_quad_disc : α ^ 2 - β ^ 2 ≤ M ^ 2 * (1 - β ^ 2) := by
      have h_eps_le : ε₀ ≤ (2 * ((M ^ 2 - 1) * c - 1)) / (1 + M ^ 2 * c ^ 2) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h_alg : M ^ 2 * (1 - β ^ 2) - (α ^ 2 - β ^ 2) =
          ε₀ * (2 * ((M ^ 2 - 1) * c - 1) - (1 + (M ^ 2 - 1) * c ^ 2) * ε₀) := by
        dsimp [α, β]; ring
      have h_lin : (1 + (M ^ 2 - 1) * c ^ 2) * ε₀ ≤ (1 + M ^ 2 * c ^ 2) * ε₀ := by
        gcongr; nlinarith [sq_nonneg c]
      have h_bound : (1 + M ^ 2 * c ^ 2) * ε₀ ≤ 2 * ((M ^ 2 - 1) * c - 1) := by
        calc (1 + M ^ 2 * c ^ 2) * ε₀
            ≤ (1 + M ^ 2 * c ^ 2) * ((2 * ((M ^ 2 - 1) * c - 1)) / (1 + M ^ 2 * c ^ 2)) :=
              mul_le_mul_of_nonneg_left h_eps_le (by positivity)
          _ = 2 * ((M ^ 2 - 1) * c - 1) := by field_simp [(by positivity : 1 + M ^ 2 * c ^ 2 ≠ 0)]
      rw [← sub_nonneg, h_alg]
      exact mul_nonneg hε₀_pos.le (by linarith)
    let P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.smulRight (innerSL ℝ n) n
    let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      α • P + β • (ContinuousLinearMap.id ℝ _ - P)
    have hT_sub : T '' closedBall 0 1 ⊆ K := by
      rintro _ ⟨x, hx, rfl⟩
      have hT_app : T x = (α * inner ℝ n x) • n + β • (x - inner ℝ n x • n) := by
        simp [T, P, ContinuousLinearMap.smulRight_apply, smul_smul]
      rw [hT_app]
      exact rankOneStretch_mem_convexHull n hn hK_conv hK_symm hB hM_gt hu_Mn hα_ge hα_lt
        hβ_pos hβ_le h_quad_disc x hx
    have hT_det_le := h_max T hT_sub
    -- Extend `{n}` to an orthonormal basis `b` of `EuclideanSpace ℝ (Fin d)` with `b 0 = n`.
    let i0 : Fin d := ⟨0, by omega⟩
    let v0 : Fin d → EuclideanSpace ℝ (Fin d) := fun i => if i = i0 then n else 0
    have hv0 : Orthonormal ℝ (Set.domRestrict ({i0} : Set (Fin d)) v0) := by
      refine ⟨fun x => ?_, fun x y hxy => ?_⟩
      · have hx : x.1 = i0 := Set.mem_singleton_iff.mp x.2
        simp [Set.domRestrict, v0, hx, hn]
      · exfalso
        have hx : x.1 = i0 := Set.mem_singleton_iff.mp x.2
        have hy : y.1 = i0 := Set.mem_singleton_iff.mp y.2
        exact hxy (Subtype.ext (hx.trans hy.symm))
    obtain ⟨b, hb⟩ := hv0.exists_orthonormalBasis_extension_of_card_eq (by simp)
    have hb0 : b i0 = n := by simpa [v0] using hb i0 (Set.mem_singleton i0)
    have hT_basis : ∀ i : Fin d, T (b i) = (if i = i0 then α else β) • b i := by
      intro i
      by_cases hi : i = i0
      · subst hi
        have hP : P (b i0) = b i0 := by
          simp [P, hb0, ContinuousLinearMap.smulRight_apply, hn]
        simp [T, hP]
      · have hP : P (b i) = 0 := by
          have h_orth : inner ℝ n (b i) = 0 := by
            rw [← hb0]; exact b.orthonormal.2 (Ne.symm hi)
          simp [P, ContinuousLinearMap.smulRight_apply, h_orth]
        simp [T, hP, hi]
    have h_mat : LinearMap.toMatrix b.toBasis b.toBasis
        (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        Matrix.diagonal (fun i => if i = i0 then α else β) := by
      ext j i
      simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
      rw [b.coe_toBasis, hT_basis i, map_smul, ← b.coe_toBasis, b.toBasis.repr_self]
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : j ≠ i := Ne.symm hij
        simp [hij, hij']
    have hT_det : LinearMap.det (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        α * β ^ (d - 1) := by
      rw [← LinearMap.det_toMatrix b.toBasis, h_mat, Matrix.det_diagonal]
      have h_prod : (∏ i : Fin d, (if i = i0 then α else β)) =
          (if i0 = i0 then α else β) * ∏ i ∈ Finset.univ.erase i0, (if i = i0 then α else β) :=
        (Finset.mul_prod_erase Finset.univ (fun i => if i = i0 then α else β)
          (Finset.mem_univ i0)).symm
      rw [h_prod]
      simp only [↓reduceIte]
      congr 1
      have h_erase : ∀ i ∈ Finset.univ.erase i0, (if i = i0 then α else β) = β := fun i hi =>
        ite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hi)
      rw [Finset.prod_congr rfl h_erase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_fin]
    have hT_det_gt : 1 < α * β ^ (d - 1) := by
      -- Bernoulli's inequality: `(1 - c ε₀)^(d - 1) ≥ 1 - (d - 1) * c * ε₀`.
      have h_bern : 1 - ((d - 1 : ℕ) : ℝ) * (c * ε₀) ≤ β ^ (d - 1) := by
        dsimp [β]
        have h_ge_neg2 : -2 ≤ -(c * ε₀) := by linarith
        simpa [sub_eq_add_neg] using one_add_mul_le_pow h_ge_neg2 (d - 1)
      have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hd_cast, ← mul_assoc] at h_bern
      have h_eps_bound : ε₀ ≤ (1 - ((d : ℝ) - 1) * c) / (2 * (((d : ℝ) - 1) * c + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h_lin_prod : 1 < (1 + ε₀) * (1 - ((d : ℝ) - 1) * c * ε₀) := by
        have h_exp : (1 + ε₀) * (1 - ((d : ℝ) - 1) * c * ε₀) - 1 =
            ε₀ * ((1 - ((d : ℝ) - 1) * c) - ((d : ℝ) - 1) * c * ε₀) := by ring
        have h_pos2 : 0 < (1 - ((d : ℝ) - 1) * c) - ((d : ℝ) - 1) * c * ε₀ := by
          have h1 : ((d : ℝ) - 1) * c * ε₀ ≤ (((d : ℝ) - 1) * c + 1) * ε₀ := by
            gcongr; linarith
          have h2 : (((d : ℝ) - 1) * c + 1) * ε₀ ≤ (1 - ((d : ℝ) - 1) * c) / 2 := by
            calc (((d : ℝ) - 1) * c + 1) * ε₀
                ≤ (((d : ℝ) - 1) * c + 1) * ((1 - ((d : ℝ) - 1) * c) / (2 * (((d : ℝ) - 1) * c + 1))) :=
                  mul_le_mul_of_nonneg_left h_eps_bound (by positivity)
              _ = (1 - ((d : ℝ) - 1) * c) / 2 := by
                  field_simp [(by positivity : ((d : ℝ) - 1) * c + 1 ≠ 0)]
          linarith
        linarith [mul_pos hε₀_pos h_pos2]
      exact lt_of_lt_of_le h_lin_prod (mul_le_mul_of_nonneg_left h_bern (by linarith))
    rw [hT_det, abs_of_pos (mul_pos (by linarith) (pow_pos hβ_pos _))] at hT_det_le
    linarith

/-- **Part 3 — John's Ellipsoid Theorem**:
For every compact, centrally symmetric convex body `K ⊆ EuclideanSpace ℝ (Fin d)` with nonempty
interior, there exists a continuous linear equivalence `A₀` such that the centered ellipsoid
`E = A₀(B_2)` satisfies `E ⊆ K ⊆ √d • E`. -/
theorem john_ellipsoid_theorem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (hK_int : (interior K).Nonempty) :
    ∃ A₀ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      (A₀ '' closedBall 0 1 ⊆ K) ∧
      (K ⊆ Real.sqrt d • (A₀ '' closedBall 0 1)) := by
  obtain ⟨A₀, hA₀_sub, hA₀_max⟩ := exists_max_volume_ellipsoid hK_comp hK_conv hK_symm hK_int
  let K' : Set (EuclideanSpace ℝ (Fin d)) := A₀.symm '' K
  have hK'_conv : Convex ℝ K' :=
    hK_conv.linear_image (A₀.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  have hK'_symm : ∀ x ∈ K', -x ∈ K' := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, hK_symm y hy, map_neg A₀.symm y⟩
  have hB' : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ K' := by
    intro x hx
    exact ⟨A₀ x, hA₀_sub ⟨x, hx, rfl⟩, A₀.symm_apply_apply x⟩
  have h_det_A₀_ne :
      LinearMap.det (A₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    (A₀ : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)).isUnit_det'.ne_zero
  have h_max' : ∀ B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      B '' closedBall 0 1 ⊆ K' →
      |LinearMap.det (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| ≤ 1 := by
    intro B hB_sub
    let AB : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (A₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).comp B
    have hAB_sub : AB '' closedBall 0 1 ⊆ K := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hB_sub ⟨x, hx, rfl⟩ with ⟨y, hy, hy_eq⟩
      have h1 : A₀ (B x) = y := by
        have := congrArg A₀ hy_eq
        simpa [A₀.apply_symm_apply] using this.symm
      simpa [AB, h1] using hy
    have h_le := hA₀_max AB hAB_sub
    have h_det_comp :
        LinearMap.det (AB : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
          LinearMap.det (A₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) *
            LinearMap.det (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
      change LinearMap.det ((A₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).comp
        (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) = _
      exact LinearMap.det_comp _ _
    rw [h_det_comp, abs_mul] at h_le
    have h_pos : 0 < |LinearMap.det (A₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| :=
      abs_pos.mpr h_det_A₀_ne
    exact le_of_mul_le_mul_left (by linarith) h_pos
  have h_round := john_ball_rounding hK'_conv hK'_symm hB' h_max'
  refine ⟨A₀, hA₀_sub, fun u hu => ?_⟩
  have hu' : A₀.symm u ∈ K' := ⟨u, hu, rfl⟩
  rcases h_round hu' with ⟨x, hx, hx_eq⟩
  refine ⟨A₀ x, ⟨x, hx, rfl⟩, ?_⟩
  have h1 : A₀ (Real.sqrt d • x) = A₀ (A₀.symm u) := congrArg A₀ hx_eq
  rwa [map_smul, A₀.apply_symm_apply] at h1

end JohnEllipsoid
