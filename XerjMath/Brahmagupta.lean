module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Brahmagupta's theorem

This file proves Brahmagupta's theorem (`Q1425308` in the Xerj Math observatory) in any real
inner product space `E` (including `EuclideanSpace ℝ (Fin 2)` and `ℂ`).

Main results:

* `Brahmagupta.power_of_point`: **Power of a point theorem** — if `A ≠ C` lie on a sphere
  of center `O` and radius `R`, and `M ∈ affineSpan ℝ {A, C}`, then
  `inner ℝ (A - M) (C - M) = dist O M ^ 2 - R ^ 2`.
* `Brahmagupta.brahmagupta`: **Brahmagupta's theorem** — if four points `A, B, C, D` lie on a
  sphere of center `O` and radius `R` (`A ≠ C`, `B ≠ D`), the diagonals `AC` and `BD` are
  perpendicular (`inner ℝ (C - A) (D - B) = 0`) and intersect at `M`, then the line joining `M`
  to `midpoint ℝ A D` is perpendicular to `BC`:
  `inner ℝ (midpoint ℝ A D - M) (C - B) = 0`.
* `Brahmagupta.brahmagupta_symm`: symmetric statement for `midpoint ℝ B C` and `AD`.
* `Brahmagupta.brahmagupta_euclidean2`: specialization to `EuclideanSpace ℝ (Fin 2)`.
* `Brahmagupta.brahmagupta_complex`: specialization to `ℂ`.
-/

namespace Brahmagupta

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Express `A - M` and `C - M` as real multiples of a unit vector along `C - A`. -/
private lemma exists_unit_collinear {A C M : E} (hAC : A ≠ C)
    (hM : M ∈ affineSpan ℝ ({A, C} : Set E)) :
    ∃ (e : E) (a c : ℝ), ‖e‖ = 1 ∧ a ≠ c ∧
      A - M = a • e ∧ C - M = c • e ∧ C - A = (c - a) • e := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hM
  obtain ⟨r, hr⟩ := hM
  have hnorm_pos : 0 < ‖C - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAC.symm)
  let e : E := ‖C - A‖⁻¹ • (C - A)
  refine ⟨e, -r * ‖C - A‖, (1 - r) * ‖C - A‖, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [e, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  · intro heq
    have : (1 : ℝ) * ‖C - A‖ = 0 := by linarith
    linarith
  · have hM_eq : M = r • (C - A) + A := by
      rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    have hAM : A - M = (-r) • (C - A) := by
      rw [hM_eq]; rw [neg_smul]; abel
    rw [hAM]
    simp only [e, smul_smul]
    congr 1
    field_simp [hnorm_pos.ne']
  · have hM_eq : M = r • (C - A) + A := by
      rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    have hCM : C - M = (1 - r) • (C - A) := by
      rw [hM_eq, sub_smul, one_smul]; abel
    rw [hCM]
    simp only [e, smul_smul]
    congr 1
    field_simp [hnorm_pos.ne']
  · simp only [e, smul_smul]
    have hcoef : ((1 - r) * ‖C - A‖ - -r * ‖C - A‖) * ‖C - A‖⁻¹ = 1 := by
      field_simp [hnorm_pos.ne']; ring
    rw [hcoef, one_smul]

/-- Vieta relation for two distinct points `a • e, c • e` on the sphere `‖x - P‖ = R`. -/
private lemma vieta_sphere {P e : E} {a c R : ℝ} (he : ‖e‖ = 1) (hac : a ≠ c)
    (ha : ‖a • e - P‖ = R) (hc : ‖c • e - P‖ = R) :
    a * c = ‖P‖ ^ 2 - R ^ 2 := by
  have ha2 : a ^ 2 - 2 * a * inner ℝ e P + ‖P‖ ^ 2 = R ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) ha
    rw [norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_left] at h
    simp only [conj_trivial] at h
    linarith
  have hc2 : c ^ 2 - 2 * c * inner ℝ e P + ‖P‖ ^ 2 = R ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hc
    rw [norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_left] at h
    simp only [conj_trivial] at h
    linarith
  have hdiff : (a - c) * (a + c - 2 * inner ℝ e P) = 0 := by linarith
  have hsum : a + c = 2 * inner ℝ e P := by
    have := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hac)
    linarith
  have hmul : 2 * a * inner ℝ e P = a * (a + c) := by rw [hsum]; ring
  linarith

public section

/-- **Power of a point theorem** in any real inner product space `E`:
if `A ≠ C` lie on the sphere of center `O` and radius `R` (`dist A O = R`, `dist C O = R`)
and `M` lies on the line `AC`, then `inner ℝ (A - M) (C - M) = dist O M ^ 2 - R ^ 2`. -/
theorem power_of_point {O A C M : E} {R : ℝ} (hAC : A ≠ C)
    (hA : dist A O = R) (hC : dist C O = R)
    (hM : M ∈ affineSpan ℝ ({A, C} : Set E)) :
    inner ℝ (A - M) (C - M) = dist O M ^ 2 - R ^ 2 := by
  obtain ⟨e, a, c, he, hac, hAM, hCM, _⟩ := exists_unit_collinear hAC hM
  have ha : ‖a • e - (O - M)‖ = R := by
    have : a • e - (O - M) = A - O := by rw [← hAM]; abel
    rw [this, ← dist_eq_norm]; exact hA
  have hc : ‖c • e - (O - M)‖ = R := by
    have : c • e - (O - M) = C - O := by rw [← hCM]; abel
    rw [this, ← dist_eq_norm]; exact hC
  have hv := vieta_sphere he hac ha hc
  rw [hAM, hCM, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he,
    dist_eq_norm]
  simp only [conj_trivial]
  linarith

/-- **Brahmagupta's theorem** in any real inner product space `E`:
if four points `A, B, C, D` lie on a sphere of center `O` and radius `R` (`A ≠ C`, `B ≠ D`),
and the diagonals `AC` and `BD` are orthogonal (`inner ℝ (C - A) (D - B) = 0`) and meet at `M`,
then the segment from `M` to `midpoint ℝ A D` is perpendicular to the opposite side `BC`:
`inner ℝ (midpoint ℝ A D - M) (C - B) = 0`. -/
theorem brahmagupta {O A B C D M : E} {R : ℝ}
    (hAC : A ≠ C) (hBD : B ≠ D)
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R) (hD : dist D O = R)
    (hMAC : M ∈ affineSpan ℝ ({A, C} : Set E))
    (hMBD : M ∈ affineSpan ℝ ({B, D} : Set E))
    (horth : inner ℝ (C - A) (D - B) = 0) :
    inner ℝ (midpoint ℝ A D - M) (C - B) = 0 := by
  obtain ⟨e₁, a, c, he₁, hac, hAM, hCM, hCA⟩ := exists_unit_collinear hAC hMAC
  obtain ⟨e₂, b, d, he₂, hbd, hBM, hDM, hDB⟩ := exists_unit_collinear hBD hMBD
  have he_orth : inner ℝ e₁ e₂ = 0 := by
    rw [hCA, hDB, inner_smul_left, inner_smul_right] at horth
    simp only [conj_trivial] at horth
    have hne1 : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
    have hne2 : d - b ≠ 0 := sub_ne_zero.mpr hbd.symm
    exact (mul_eq_zero.mp ((mul_eq_zero.mp horth).resolve_left hne1)).resolve_left hne2
  have he_orth' : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact he_orth
  have hpow1 := power_of_point hAC hA hC hMAC
  have hpow2 := power_of_point hBD hB hD hMBD
  have hac_eq_bd : a * c = b * d := by
    rw [hAM, hCM, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he₁] at hpow1
    rw [hBM, hDM, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he₂] at hpow2
    simp only [conj_trivial] at hpow1 hpow2
    linarith
  have hmid : midpoint ℝ A D - M = (1 / 2 : ℝ) • (a • e₁ + d • e₂) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, ← hAM, ← hDM]
    have h1 : (2 : ℝ)⁻¹ • (A + D) - M = (2 : ℝ)⁻¹ • ((A - M) + (D - M)) := by
      rw [smul_add, smul_add, smul_sub, smul_sub]
      have h2 : (2 : ℝ)⁻¹ • M + (2 : ℝ)⁻¹ • M = M := by
        rw [← add_smul]; norm_num
      conv_lhs => rw [← h2]
      abel
    simpa [one_div] using h1
  have hCB : C - B = c • e₁ - b • e₂ := by
    rw [← hCM, ← hBM]; abel
  rw [hmid, hCB, inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂, he_orth, he_orth']
  simp only [conj_trivial]
  linarith

/-- Symmetric form of **Brahmagupta's theorem**: the line joining `M` to `midpoint ℝ B C` is
perpendicular to `AD`. -/
theorem brahmagupta_symm {O A B C D M : E} {R : ℝ}
    (hAC : A ≠ C) (hBD : B ≠ D)
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R) (hD : dist D O = R)
    (hMAC : M ∈ affineSpan ℝ ({A, C} : Set E))
    (hMBD : M ∈ affineSpan ℝ ({B, D} : Set E))
    (horth : inner ℝ (C - A) (D - B) = 0) :
    inner ℝ (midpoint ℝ B C - M) (D - A) = 0 := by
  have hMAC' : M ∈ affineSpan ℝ ({C, A} : Set E) := by rwa [Set.pair_comm]
  have hMBD' : M ∈ affineSpan ℝ ({D, B} : Set E) := by rwa [Set.pair_comm]
  have horth' : inner ℝ (A - C) (B - D) = 0 := by
    have h1 : A - C = -(C - A) := by abel
    have h2 : B - D = -(D - B) := by abel
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg, horth]
  have h := brahmagupta hAC.symm hBD.symm hC hD hA hB hMAC' hMBD' horth'
  rw [midpoint_comm] at h
  have hDA : D - A = -(A - D) := by abel
  rw [hDA, inner_neg_right, h, neg_zero]

/-- **Brahmagupta's theorem** in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
theorem brahmagupta_euclidean2 {O A B C D M : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hAC : A ≠ C) (hBD : B ≠ D)
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R) (hD : dist D O = R)
    (hMAC : M ∈ affineSpan ℝ ({A, C} : Set (EuclideanSpace ℝ (Fin 2))))
    (hMBD : M ∈ affineSpan ℝ ({B, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (horth : inner ℝ (C - A) (D - B) = 0) :
    inner ℝ (midpoint ℝ A D - M) (C - B) = 0 :=
  brahmagupta hAC hBD hA hB hC hD hMAC hMBD horth

/-- **Brahmagupta's theorem** in the complex plane `ℂ` (as a real inner product space). -/
theorem brahmagupta_complex {O A B C D M : ℂ} {R : ℝ}
    (hAC : A ≠ C) (hBD : B ≠ D)
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R) (hD : dist D O = R)
    (hMAC : M ∈ affineSpan ℝ ({A, C} : Set ℂ))
    (hMBD : M ∈ affineSpan ℝ ({B, D} : Set ℂ))
    (horth : inner ℝ (C - A) (D - B) = 0) :
    inner ℝ (midpoint ℝ A D - M) (C - B) = 0 :=
  brahmagupta hAC hBD hA hB hC hD hMAC hMBD horth

end

end InnerProduct

end Brahmagupta
