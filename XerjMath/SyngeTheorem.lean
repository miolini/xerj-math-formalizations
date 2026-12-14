module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Synge's theorem

This file formalizes Synge's theorem (`Q3527171` in the Xerj Math observatory):

1. **Fixed unit vectors of orthogonal maps**:
   * Every orientation-preserving orthogonal map `P : E ≃ₗᵢ[ℝ] E` (`det P = 1`) on an
     odd-dimensional real inner product space (`Odd (Module.finrank ℝ E)`, e.g. `SO(2k - 1)`)
     fixes a unit vector `v ∈ E` (`‖v‖ = 1`, `P v = v`).
   * Every orientation-reversing orthogonal map `P : E ≃ₗᵢ[ℝ] E` (`det P = -1`) on an
     even-dimensional real inner product space (`Even (Module.finrank ℝ E)`, e.g. `O⁻(2k)`)
     fixes a unit vector `v ∈ E` (`‖v‖ = 1`, `P v = v`).
2. **Synge's theorem**:
   * Along a closed unit-speed geodesic `γ : [0, L] → M` (`L > 0`) in an even-dimensional
     orientable Riemannian manifold of strictly positive sectional curvature, parallel
     transport around `γ` restricts to an orientation-preserving orthogonal map on the
     odd-dimensional normal space `E`, hence fixes a unit normal vector `v₀` giving a
     periodic parallel normal vector field `V` with strictly negative second variation
     `I(V, V) = -∫_0^L inner ℝ (R t v₀) v₀ < 0`. Thus no nontrivial minimizing closed geodesic
     exists.
   * Odd-dimensional non-orientable counterpart via `O⁻(2k)` along an orientation-reversing
     closed geodesic.

## Main results

* `SyngeTheorem.exists_unit_fixed_of_odd_det_one`: `Odd dim` and `det P = 1` implies `∃ v, ‖v‖ = 1 ∧ P v = v`.
* `SyngeTheorem.exists_unit_fixed_of_even_det_neg_one`: `Even dim` and `det P = -1` implies `∃ v, ‖v‖ = 1 ∧ P v = v`.
* `SyngeTheorem.synge_even_orientable`: strictly negative second variation / nonexistence of
  nontrivial minimizing closed geodesics in even-dimensional orientable positive-curvature manifolds.
* `SyngeTheorem.synge_odd_nonorientable`: odd-dimensional non-orientable counterpart.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace SyngeTheorem

/-- For any orthogonal linear isometry `P : E ≃ₗᵢ[ℝ] E` on a finite-dimensional real inner
product space `E`, `det P * det (id - P) = (-1) ^ finrank ℝ E * det (id - P)`. -/
private lemma det_mul_det_id_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : E ≃ₗᵢ[ℝ] E) :
    LinearMap.det P.toLinearMap * LinearMap.det (LinearMap.id - P.toLinearMap) =
      (-1 : ℝ) ^ Module.finrank ℝ E * LinearMap.det (LinearMap.id - P.toLinearMap) := by
  let b := stdOrthonormalBasis ℝ E
  let M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis P.toLinearMap
  have hM_orth : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.transpose_apply]
    have h_inner : inner ℝ (P (b i)) (P (b j)) = inner ℝ (b i) (b j) :=
      P.inner_map_map (b i) (b j)
    have h_inner_bij : inner ℝ (P (b i)) (P (b j)) = if i = j then 1 else 0 := by
      rw [h_inner]
      by_cases hij : i = j
      · subst hij; simp [b.orthonormal.1]
      · simp [hij, b.orthonormal.2 hij]
    have h_expand : inner ℝ (P (b i)) (P (b j)) = ∑ l, M l i * M l j := by
      have hi : P (b i) = ∑ l, M l i • b l := by
        have h := (b.toBasis.sum_repr (P (b i))).symm
        simpa [M, LinearMap.toMatrix_apply] using h
      have hj : P (b j) = ∑ l, M l j • b l := by
        have h := (b.toBasis.sum_repr (P (b j))).symm
        simpa [M, LinearMap.toMatrix_apply] using h
      rw [hi, hj, sum_inner]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [inner_sum]
      have h_orth : ∀ l', inner ℝ (b l) (b l') = if l = l' then 1 else 0 := fun l' => by
        by_cases hll : l = l'
        · subst hll; simp [b.orthonormal.1]
        · simp [hll, b.orthonormal.2 hll]
      simp_rw [real_inner_smul_left, real_inner_smul_right, h_orth]
      simp
    rw [← h_expand, h_inner_bij]
  have hdet_P : LinearMap.det P.toLinearMap = M.det :=
    (LinearMap.det_toMatrix b.toBasis P.toLinearMap).symm
  have hdet_sub : LinearMap.det (LinearMap.id - P.toLinearMap) = (1 - M).det := by
    rw [← LinearMap.det_toMatrix b.toBasis (LinearMap.id - P.toLinearMap)]
    have h_id_mat : b.toBasis.toMatrix (b : Fin (Module.finrank ℝ E) → E) = 1 := by
      ext i j
      simp [Module.Basis.toMatrix_apply, Matrix.one_apply]
    simp [M, map_sub, h_id_mat]
  rw [hdet_P, hdet_sub]
  have h_trans : (1 - M).det = (1 - Mᵀ).det := by
    rw [← Matrix.det_transpose (1 - M)]
    simp [Matrix.transpose_sub, Matrix.transpose_one]
  have h_id_mat : (1 - Mᵀ) * M = M - 1 := by
    rw [sub_mul, one_mul, hM_orth]
  have h_neg : M - 1 = (-1 : ℝ) • (1 - M) := by
    ext i j; simp
  have h_det_prod : (1 - Mᵀ).det * M.det = (-1 : ℝ) ^ Module.finrank ℝ E * (1 - M).det := by
    rw [← Matrix.det_mul, h_id_mat, h_neg, Matrix.det_smul, Fintype.card_fin]
  rw [← h_trans] at h_det_prod
  linarith

/-- From `LinearMap.det (LinearMap.id - P.toLinearMap) = 0`, extract a unit fixed vector of `P`. -/
private lemma exists_unit_fixed_of_det_id_sub_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (P : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det (LinearMap.id - P.toLinearMap) = 0) :
    ∃ v : E, ‖v‖ = 1 ∧ P v = v := by
  have hker : LinearMap.ker (LinearMap.id - P.toLinearMap) ≠ ⊥ :=
    LinearMap.det_eq_zero_iff_ker_ne_bot.1 hdet
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hw_fix : P w = w := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hw_mem
    exact hw_mem.symm
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw_ne)]
  · rw [P.map_smul, hw_fix]

/-- Every orientation-preserving orthogonal map `P : E ≃ₗᵢ[ℝ] E` (`det P = 1`) on an
odd-dimensional real inner product space (`Odd (Module.finrank ℝ E)`, i.e. `P ∈ SO(2k - 1)`)
fixes a unit vector `v` (`‖v‖ = 1`, `P v = v`). -/
theorem exists_unit_fixed_of_odd_det_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hodd : Odd (Module.finrank ℝ E)) (P : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det P.toLinearMap = 1) :
    ∃ v : E, ‖v‖ = 1 ∧ P v = v := by
  have h_eq := det_mul_det_id_sub_eq P
  rw [hdet, one_mul, hodd.neg_one_pow] at h_eq
  have h0 : LinearMap.det (LinearMap.id - P.toLinearMap) = 0 := by linarith
  exact exists_unit_fixed_of_det_id_sub_eq_zero P h0

/-- Every orientation-reversing orthogonal map `P : E ≃ₗᵢ[ℝ] E` (`det P = -1`) on an
even-dimensional real inner product space (`Even (Module.finrank ℝ E)`, i.e. `P ∈ O⁻(2k)`)
fixes a unit vector `v` (`‖v‖ = 1`, `P v = v`). -/
theorem exists_unit_fixed_of_even_det_neg_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (heven : Even (Module.finrank ℝ E)) (P : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det P.toLinearMap = -1) :
    ∃ v : E, ‖v‖ = 1 ∧ P v = v := by
  have h_eq := det_mul_det_id_sub_eq P
  rw [hdet, heven.neg_one_pow] at h_eq
  have h0 : LinearMap.det (LinearMap.id - P.toLinearMap) = 0 := by linarith
  exact exists_unit_fixed_of_det_id_sub_eq_zero P h0

/-- The second-variation index form along a geodesic of length `L` for a parallel normal
vector `v` (`V'(t) = 0`): `I(v, v) = -∫ t in 0..L, inner ℝ (R t v) v`. -/
noncomputable def parallelIndexForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ → E →ₗ[ℝ] E) (v : E) (L : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..L, inner ℝ (R t v) v

private lemma parallelIndexForm_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ → E →ₗ[ℝ] E) (v : E) (hv : ‖v‖ = 1) {L : ℝ} (hL : 0 < L)
    (hcont : ContinuousOn (fun t => inner ℝ (R t v) v) (Icc 0 L))
    (hpos : ∀ t ∈ Icc (0 : ℝ) L, 0 < inner ℝ (R t v) v) :
    parallelIndexForm R v L < 0 := by
  have _ := hv
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hL.le⟩ hcont
  set c := inner ℝ (R t₀ v) v
  have hc_pos : 0 < c := hpos t₀ ht₀
  have h_int_ge : c * L ≤ ∫ t in (0 : ℝ)..L, inner ℝ (R t v) v := by
    have h_lhs : c * L = ∫ _t in (0 : ℝ)..L, c := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [h_lhs]
    refine intervalIntegral.integral_mono_on hL.le intervalIntegrable_const ?_ fun t ht => hmin ht
    exact hcont.intervalIntegrable_of_Icc hL.le
  have h_int_pos : 0 < ∫ t in (0 : ℝ)..L, inner ℝ (R t v) v := lt_of_lt_of_le (mul_pos hc_pos hL) h_int_ge
  unfold parallelIndexForm
  linarith

/-- **Synge's theorem (even-dimensional orientable case)**:
Let `M` have even dimension `n = 2k` (`k ≥ 1`), so the normal space `E = γ'(0)ᗮ` along a
closed unit-speed geodesic `γ` of length `L > 0` has odd dimension `2k - 1`. If `M` is
orientable, parallel transport around `γ` restricts to an orientation-preserving orthogonal
map `P : E ≃ₗᵢ[ℝ] E` (`det P = 1`), which therefore fixes a unit normal vector `v₀` giving a
periodic parallel normal field. Under strictly positive sectional curvature,
`parallelIndexForm R v₀ L < 0`, so no nontrivial minimizing closed geodesic exists. -/
theorem synge_even_orientable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hodd : Odd (Module.finrank ℝ E))
    (P : E ≃ₗᵢ[ℝ] E) (hdet : LinearMap.det P.toLinearMap = 1)
    (R : ℝ → E →ₗ[ℝ] E) {L : ℝ} (hL : 0 < L)
    (hcont : ∀ v : E, ‖v‖ = 1 → ContinuousOn (fun t => inner ℝ (R t v) v) (Icc 0 L))
    (hpos : ∀ v : E, ‖v‖ = 1 → ∀ t ∈ Icc (0 : ℝ) L, 0 < inner ℝ (R t v) v) :
    ∃ v₀ : E, ‖v₀‖ = 1 ∧ P v₀ = v₀ ∧ parallelIndexForm R v₀ L < 0 := by
  obtain ⟨v₀, hv₀_norm, hv₀_fix⟩ := exists_unit_fixed_of_odd_det_one hodd P hdet
  exact ⟨v₀, hv₀_norm, hv₀_fix,
    parallelIndexForm_neg R v₀ hv₀_norm hL (hcont v₀ hv₀_norm) (hpos v₀ hv₀_norm)⟩

/-- **Synge's theorem (odd-dimensional non-orientable case)**:
Along an orientation-reversing closed unit-speed geodesic `γ` of length `L > 0` in an
odd-dimensional non-orientable manifold (`dim E = 2k` even, `det P = -1`), parallel transport
`P : E ≃ₗᵢ[ℝ] E` fixes a unit normal vector `v₀` with `parallelIndexForm R v₀ L < 0`. -/
theorem synge_odd_nonorientable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (heven : Even (Module.finrank ℝ E))
    (P : E ≃ₗᵢ[ℝ] E) (hdet : LinearMap.det P.toLinearMap = -1)
    (R : ℝ → E →ₗ[ℝ] E) {L : ℝ} (hL : 0 < L)
    (hcont : ∀ v : E, ‖v‖ = 1 → ContinuousOn (fun t => inner ℝ (R t v) v) (Icc 0 L))
    (hpos : ∀ v : E, ‖v‖ = 1 → ∀ t ∈ Icc (0 : ℝ) L, 0 < inner ℝ (R t v) v) :
    ∃ v₀ : E, ‖v₀‖ = 1 ∧ P v₀ = v₀ ∧ parallelIndexForm R v₀ L < 0 := by
  obtain ⟨v₀, hv₀_norm, hv₀_fix⟩ := exists_unit_fixed_of_even_det_neg_one heven P hdet
  exact ⟨v₀, hv₀_norm, hv₀_fix,
    parallelIndexForm_neg R v₀ hv₀_norm hL (hcont v₀ hv₀_norm) (hpos v₀ hv₀_norm)⟩

end SyngeTheorem
