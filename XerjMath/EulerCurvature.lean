/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib

@[expose] public section

/-!
# Euler's Theorem (Differential Geometry of Surfaces)

This file formalizes Euler's theorem on normal curvature and principal directions for a
self-adjoint shape operator `S : V →ₗ[ℝ] V` on a real inner product space `V`:

* `normalCurvature`: The normal curvature `κ_n(v) = ⟨S v, v⟩` in direction `v`.
* `euler_curvature_nd`: The `n`-dimensional generalization on `Module.finrank ℝ V = n`,
  providing an orthonormal eigenbasis `e : OrthonormalBasis (Fin n) ℝ V` with monotone
  principal curvatures `κ : Fin n → ℝ`, the directional formula
  `⟨S v, v⟩ = ∑ i, κ i * ⟨v, e i⟩²` (and `∑ i, κ i * cos² θ_i` for `v = ∑ cos θ_i • e_i`),
  `tr(S) = ∑ i, κ i`, and `det(S) = ∏ i, κ i`.
* `euler_curvature_2d`: Classical 2D Euler theorem: orthonormal principal directions `e₁, e₂`
  with `κ₁ ≤ κ₂`, `⟨S (cos θ • e₁ + sin θ • e₂), cos θ • e₁ + sin θ • e₂⟩ = κ₁ cos² θ + κ₂ sin² θ`,
  extremal characterization `κ₁ ≤ ⟨S v, v⟩ ≤ κ₂` for all unit `v` (attained at `e₁, e₂`),
  unit-circle parametrization `v = cos θ • e₁ + sin θ • e₂`, mean curvature
  `(κ₁ + κ₂) / 2 = (1 / 2) * tr(S)`, and Gaussian curvature `κ₁ * κ₂ = det(S)`.
-/

namespace EulerCurvature

open scoped RealInnerProductSpace

/-- The normal curvature `⟨S v, v⟩` of a shape operator `S` in direction `v`. -/
def normalCurvature {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : V →ₗ[ℝ] V) (v : V) : ℝ :=
  ⟪S v, v⟫

/-- `n`-dimensional Euler curvature theorem: a self-adjoint operator `S` on an `n`-dimensional
real inner product space admits an orthonormal eigenbasis `e` with nondecreasing principal
curvatures `κ`, satisfying `⟨S v, v⟩ = ∑ i, κ i * ⟨v, e i⟩²`, `tr(S) = ∑ i, κ i`, and
`det(S) = ∏ i, κ i`. -/
theorem euler_curvature_nd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (hn : Module.finrank ℝ V = n)
    {S : V →ₗ[ℝ] V} (hS : S.IsSymmetric) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ V) (κ : Fin n → ℝ),
      Monotone κ ∧
      (∀ i : Fin n, S (e i) = κ i • e i) ∧
      (∀ v : V, normalCurvature S v = ∑ i : Fin n, κ i * ⟪v, e i⟫ ^ 2) ∧
      (∀ θ : Fin n → ℝ,
        normalCurvature S (∑ i : Fin n, Real.cos (θ i) • e i) =
          ∑ i : Fin n, κ i * Real.cos (θ i) ^ 2) ∧
      LinearMap.trace ℝ V S = ∑ i : Fin n, κ i ∧
      LinearMap.det S = ∏ i : Fin n, κ i := by
  let b₀ := hS.eigenvectorBasis hn
  let μ₀ := hS.eigenvalues hn
  let e : OrthonormalBasis (Fin n) ℝ V := b₀.reindex Fin.revPerm
  let κ : Fin n → ℝ := fun i => μ₀ (Fin.rev i)
  have h_mono : Monotone κ := by
    intro i j hij
    exact hS.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hij)
  have h_eig : ∀ i : Fin n, S (e i) = κ i • e i := fun i => by
    have he : e i = b₀ (Fin.rev i) := by simp [e, Fin.revPerm]
    rw [he]
    exact (hS.hasEigenvector_eigenvectorBasis hn (Fin.rev i)).apply_eq_smul
  have h_ortho : ∀ i j : Fin n, ⟪e i, e j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp e.orthonormal
  have h_euler : ∀ v : V, normalCurvature S v = ∑ i : Fin n, κ i * ⟪v, e i⟫ ^ 2 := by
    intro v
    have hv : v = ∑ i : Fin n, ⟪e i, v⟫ • e i := (e.sum_repr' v).symm
    have hSv : S v = ∑ i : Fin n, (κ i * ⟪e i, v⟫) • e i := by
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, h_eig, smul_smul, mul_comm]
    calc normalCurvature S v
        = ⟪S v, v⟫ := rfl
      _ = ∑ i : Fin n, (κ i * ⟪e i, v⟫) * ⟪e i, v⟫ := by
          conv_lhs => rw [hSv, hv]
          simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
            h_ortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, RCLike.conj_to_real]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, κ i * ⟪v, e i⟫ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [real_inner_comm]
          ring
  have h_cos : ∀ θ : Fin n → ℝ,
      normalCurvature S (∑ i : Fin n, Real.cos (θ i) • e i) =
        ∑ i : Fin n, κ i * Real.cos (θ i) ^ 2 := by
    intro θ
    rw [h_euler]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h_inner : ⟪∑ j : Fin n, Real.cos (θ j) • e j, e i⟫ = Real.cos (θ i) := by
      simp only [sum_inner, inner_smul_left, h_ortho, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, RCLike.conj_to_real]
    rw [h_inner]
  have h_mat : LinearMap.toMatrix e.toBasis e.toBasis S = Matrix.diagonal κ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply, OrthonormalBasis.coe_toBasis,
      h_eig, OrthonormalBasis.coe_toBasis_repr_apply, map_smul, e.repr_self]
    simp only [eq_comm]
    split_ifs with hij <;> simp [hij]
  have h_trace : LinearMap.trace ℝ V S = ∑ i : Fin n, κ i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis S, h_mat, Matrix.trace_diagonal]
  have h_det : LinearMap.det S = ∏ i : Fin n, κ i := by
    rw [← LinearMap.det_toMatrix e.toBasis S, h_mat, Matrix.det_diagonal]
  exact ⟨e, κ, h_mono, h_eig, h_euler, h_cos, h_trace, h_det⟩

/-- Classical 2D Euler curvature theorem: for a self-adjoint shape operator `S` on a
2-dimensional real inner product space `V`, there exist orthonormal principal directions
`e₁, e₂` and principal curvatures `κ₁ ≤ κ₂` such that:
1. `S e₁ = κ₁ • e₁` and `S e₂ = κ₂ • e₂`,
2. Euler's formula: `⟨S (cos θ • e₁ + sin θ • e₂), cos θ • e₁ + sin θ • e₂⟩ = κ₁ cos² θ + κ₂ sin² θ`,
3. Unit-circle representation: every unit vector `v` is `cos θ • e₁ + sin θ • e₂` for some `θ`,
4. Extremal bounds: `κ₁ ≤ normalCurvature S v ≤ κ₂` for all unit `v` (attained at `e₁, e₂`),
5. Mean curvature `(κ₁ + κ₂) / 2 = (1 / 2) * tr(S)` and Gaussian curvature `κ₁ * κ₂ = det(S)`. -/
theorem euler_curvature_2d {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    {S : V →ₗ[ℝ] V} (hS : S.IsSymmetric) :
    ∃ (e₁ e₂ : V) (κ₁ κ₂ : ℝ),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      κ₁ ≤ κ₂ ∧
      S e₁ = κ₁ • e₁ ∧ S e₂ = κ₂ • e₂ ∧
      (∀ θ : ℝ,
        normalCurvature S (Real.cos θ • e₁ + Real.sin θ • e₂) =
          κ₁ * Real.cos θ ^ 2 + κ₂ * Real.sin θ ^ 2) ∧
      (∀ v : V, ‖v‖ = 1 →
        (∃ θ : ℝ, v = Real.cos θ • e₁ + Real.sin θ • e₂) ∧
        κ₁ ≤ normalCurvature S v ∧ normalCurvature S v ≤ κ₂) ∧
      normalCurvature S e₁ = κ₁ ∧ normalCurvature S e₂ = κ₂ ∧
      (κ₁ + κ₂) / 2 = (1 / 2 : ℝ) * LinearMap.trace ℝ V S ∧
      κ₁ * κ₂ = LinearMap.det S := by
  obtain ⟨e, κ, h_mono, h_eig, h_euler, _, h_trace, h_det⟩ := euler_curvature_nd hdim hS
  refine ⟨e 0, e 1, κ 0, κ 1, e.orthonormal.1 0, e.orthonormal.1 1,
    e.orthonormal.2 (by decide), h_mono (by decide), h_eig 0, h_eig 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    rw [h_euler, Fin.sum_univ_two]
    have h0 : ⟪Real.cos θ • e 0 + Real.sin θ • e 1, e 0⟫ = Real.cos θ := by
      simp [inner_add_left, inner_smul_left, e.orthonormal.1 0,
        e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
    have h1 : ⟪Real.cos θ • e 0 + Real.sin θ • e 1, e 1⟫ = Real.sin θ := by
      simp [inner_add_left, inner_smul_left, e.orthonormal.1 1,
        e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)]
    rw [h0, h1]
  · intro v hv
    have hv_rep : v = ⟪v, e 0⟫ • e 0 + ⟪v, e 1⟫ • e 1 := by
      have h := (e.sum_repr' v).symm
      rw [Fin.sum_univ_two] at h
      simpa [real_inner_comm] using h
    have h_sq_sum : ⟪v, e 0⟫ ^ 2 + ⟪v, e 1⟫ ^ 2 = 1 := by
      have h_norm := e.sum_sq_norm_inner_right v
      rw [Fin.sum_univ_two, hv, one_pow] at h_norm
      simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using h_norm
    have h_trig : ∃ θ : ℝ, Real.cos θ = ⟪v, e 0⟫ ∧ Real.sin θ = ⟪v, e 1⟫ := by
      refine ⟨Complex.arg (⟪v, e 0⟫ + ⟪v, e 1⟫ * Complex.I), ?_, ?_⟩
      · have h_norm_c : ‖(⟪v, e 0⟫ : ℂ) + (⟪v, e 1⟫ : ℂ) * Complex.I‖ = 1 := by
          rw [Complex.norm_add_mul_I, h_sq_sum, Real.sqrt_one]
        simpa [h_norm_c] using Complex.cos_arg (x := (⟪v, e 0⟫ : ℂ) + (⟪v, e 1⟫ : ℂ) * Complex.I)
          (by intro h0; rw [h0, norm_zero] at h_norm_c; norm_num at h_norm_c)
      · have h_norm_c : ‖(⟪v, e 0⟫ : ℂ) + (⟪v, e 1⟫ : ℂ) * Complex.I‖ = 1 := by
          rw [Complex.norm_add_mul_I, h_sq_sum, Real.sqrt_one]
        simpa [h_norm_c] using Complex.sin_arg (x := (⟪v, e 0⟫ : ℂ) + (⟪v, e 1⟫ : ℂ) * Complex.I)
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨θ, hθ0, hθ1⟩ := h_trig
      exact ⟨θ, by rw [hθ0, hθ1, ← hv_rep]⟩
    · rw [h_euler, Fin.sum_univ_two]
      have h_diff := mul_nonneg (sub_nonneg.mpr (h_mono (by decide : (0 : Fin 2) ≤ 1)))
        (sq_nonneg ⟪v, e 1⟫)
      have h_k0 : κ 0 * (⟪v, e 0⟫ ^ 2 + ⟪v, e 1⟫ ^ 2) = κ 0 := by rw [h_sq_sum, mul_one]
      linarith
    · rw [h_euler, Fin.sum_univ_two]
      have h_diff := mul_nonneg (sub_nonneg.mpr (h_mono (by decide : (0 : Fin 2) ≤ 1)))
        (sq_nonneg ⟪v, e 0⟫)
      have h_k1 : κ 1 * (⟪v, e 0⟫ ^ 2 + ⟪v, e 1⟫ ^ 2) = κ 1 := by rw [h_sq_sum, mul_one]
      linarith
  · rw [h_euler, Fin.sum_univ_two, e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)]
    simp [e.orthonormal.1 0]
  · rw [h_euler, Fin.sum_univ_two, e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
    simp [e.orthonormal.1 1]
  · rw [h_trace, Fin.sum_univ_two]; ring
  · rw [h_det, Fin.prod_univ_two]

end EulerCurvature
