module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Desargues's theorem

This file proves Desargues's theorem (`Q841893` in the Xerj Math observatory / Freek #87)
in both projective (homogeneous coordinates) and affine plane formulations over any field `K`:

* `Desargues.desargues_det_identity`: the exact projective identity
  `det ![(A₁ × A₂) × (B₁ × B₂), (A₂ × A₃) × (B₂ × B₃), (A₃ × A₁) × (B₃ × B₁)] = det ![A₁, A₂, A₃] * det ![B₁, B₂, B₃] * det ![A₁ × B₁, A₂ × B₂, A₃ × B₃]`.
* `Desargues.desargues_iff`: for two non-degenerate triangles, perspective from a point
  (`det ![A₁ × B₁, A₂ × B₂, A₃ × B₃] = 0`) if and only if perspective from a line
  (`det ![P, Q, R] = 0`).
* `Desargues.desargues_forward`: if `O ≠ 0` and `a_i • A_i - b_i • B_i = O`, then
  `det ![P, Q, R] = 0`.
* `Desargues.desargues_converse`: if `det ![A₁, A₂, A₃] ≠ 0`, `det ![B₁, B₂, B₃] ≠ 0`, and
  `det ![P, Q, R] = 0`, then there exists `O ≠ 0` on all three lines `A_i × B_i`.
* `Desargues.desargues_affine_forward` and `Desargues.desargues_affine_converse`: affine plane
  forms in `Fin 2 → K`.
-/

open Matrix

namespace Desargues

section MatrixIdentities

variable {K : Type*} [CommRing K]

private lemma det_fin3 (u v w : Fin 3 → K) :
    Matrix.det ![u, v, w] =
      u 0 * (v 1 * w 2 - v 2 * w 1) -
      u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0) := by
  change Matrix.det (Matrix.of ![u, v, w]) = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private def cof (A : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) K :=
  ![crossProduct (A 1) (A 2), crossProduct (A 2) (A 0), crossProduct (A 0) (A 1)]

private lemma cross_vecMul (A : Matrix (Fin 3) (Fin 3) K) (u v : Fin 3 → K) :
    crossProduct (u ᵥ* A) (v ᵥ* A) = crossProduct u v ᵥ* cof A := by
  ext i
  fin_cases i <;>
    simp only [cross_apply, cof, vecMul, dotProduct, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
    ring

private lemma cof_cof (A : Matrix (Fin 3) (Fin 3) K) :
    cof (cof A) = A.det • A := by
  ext i j
  rw [Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp only [cof, cross_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
    ring

private lemma det_cof (A : Matrix (Fin 3) (Fin 3) K) :
    (cof A).det = A.det ^ 2 := by
  rw [Matrix.det_fin_three A]
  change Matrix.det (Matrix.of ![crossProduct (A 1) (A 2), crossProduct (A 2) (A 0),
    crossProduct (A 0) (A 1)]) = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, cross_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The Desargues determinant identity when `A` is the identity matrix (`e₀, e₁, e₂`) and
`B = M` is an arbitrary `3 × 3` matrix. -/
private lemma desargues_identity_std (M : Matrix (Fin 3) (Fin 3) K) :
    let e₀ : Fin 3 → K := ![1, 0, 0]
    let e₁ : Fin 3 → K := ![0, 1, 0]
    let e₂ : Fin 3 → K := ![0, 0, 1]
    Matrix.det ![crossProduct (crossProduct e₀ e₁) (crossProduct (M 0) (M 1)),
                 crossProduct (crossProduct e₁ e₂) (crossProduct (M 1) (M 2)),
                 crossProduct (crossProduct e₂ e₀) (crossProduct (M 2) (M 0))] =
      M.det * Matrix.det ![crossProduct e₀ (M 0), crossProduct e₁ (M 1), crossProduct e₂ (M 2)] := by
  intro e₀ e₁ e₂
  rw [Matrix.det_fin_three M]
  simp only [det_fin3, cross_apply, e₀, e₁, e₂, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma det_eq_zero_of_dotProduct_eq_zero {K : Type*} [Field K] {ℓ u v w : Fin 3 → K}
    (hℓ : ℓ ≠ 0) (hu : dotProduct ℓ u = 0) (hv : dotProduct ℓ v = 0) (hw : dotProduct ℓ w = 0) :
    Matrix.det ![u, v, w] = 0 := by
  simp only [dotProduct, Fin.sum_univ_three] at hu hv hw
  rw [det_fin3]
  by_cases h0 : ℓ 0 ≠ 0
  · apply (mul_eq_zero.mp ?_).resolve_left h0
    linear_combination (v 1 * w 2 - v 2 * w 1) * hu - (u 1 * w 2 - u 2 * w 1) * hv +
      (u 1 * v 2 - u 2 * v 1) * hw
  · by_cases h1 : ℓ 1 ≠ 0
    · apply (mul_eq_zero.mp ?_).resolve_left h1
      linear_combination -(v 0 * w 2 - v 2 * w 0) * hu + (u 0 * w 2 - u 2 * w 0) * hv -
        (u 0 * v 2 - u 2 * v 0) * hw
    · by_cases h2 : ℓ 2 ≠ 0
      · apply (mul_eq_zero.mp ?_).resolve_left h2
        linear_combination (v 0 * w 1 - v 1 * w 0) * hu - (u 0 * w 1 - u 1 * w 0) * hv +
          (u 0 * v 1 - u 1 * v 0) * hw
      · push Not at h0 h1 h2
        exfalso; apply hℓ; ext i; fin_cases i <;> simp [h0, h1, h2]

private lemma det_eq_zero_of_all_cross_parallel {K : Type*} [Field K]
    {A₁ A₂ A₃ B₁ B₂ B₃ : Fin 3 → K} (hA : Matrix.det ![A₁, A₂, A₃] = 0) :
    Matrix.det ![crossProduct (crossProduct A₁ A₂) (crossProduct B₁ B₂),
                 crossProduct (crossProduct A₂ A₃) (crossProduct B₂ B₃),
                 crossProduct (crossProduct A₃ A₁) (crossProduct B₃ B₁)] = 0 := by
  have hL : ∀ (u v w x y z : Fin 3 → K),
      crossProduct u v = 0 → crossProduct w u = 0 →
      Matrix.det ![crossProduct u x, crossProduct v y, crossProduct w z] = 0 := by
    intro u v w x y z huv hwu
    by_cases hu : u = 0
    · subst hu
      simp only [cross_apply, det_fin3, Pi.zero_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · refine det_eq_zero_of_dotProduct_eq_zero hu ?_ ?_ ?_
      · simp only [dotProduct, cross_apply, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · have h0 := congrArg (fun f => f 0) huv
        have h1 := congrArg (fun f => f 1) huv
        have h2 := congrArg (fun f => f 2) huv
        simp only [cross_apply, Pi.zero_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
        simp only [dotProduct, cross_apply, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination y 0 * h0 + y 1 * h1 + y 2 * h2
      · have h0 := congrArg (fun f => f 0) hwu
        have h1 := congrArg (fun f => f 1) hwu
        have h2 := congrArg (fun f => f 2) hwu
        simp only [cross_apply, Pi.zero_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
        simp only [dotProduct, cross_apply, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -(z 0 * h0 + z 1 * h1 + z 2 * h2)
  apply hL
  · rw [det_fin3] at hA
    ext i; fin_cases i <;>
      simp only [cross_apply, Pi.zero_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination A₂ 0 * hA
    · linear_combination A₂ 1 * hA
    · linear_combination A₂ 2 * hA
  · rw [det_fin3] at hA
    ext i; fin_cases i <;>
      simp only [cross_apply, Pi.zero_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination A₁ 0 * hA
    · linear_combination A₁ 1 * hA
    · linear_combination A₁ 2 * hA

end MatrixIdentities

section FieldHelpers

variable {K : Type*} [Field K]

private lemma exists_orth_ne_zero_of_det_eq_zero {u v w : Fin 3 → K}
    (h : Matrix.det ![u, v, w] = 0) :
    ∃ ℓ : Fin 3 → K, ℓ ≠ 0 ∧ dotProduct ℓ u = 0 ∧ dotProduct ℓ v = 0 ∧ dotProduct ℓ w = 0 := by
  by_cases huv : crossProduct u v ≠ 0
  · refine ⟨crossProduct u v, huv, ?_, ?_, ?_⟩
    · simp only [dotProduct, cross_apply, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [dotProduct, cross_apply, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · rw [det_fin3] at h
      simp only [dotProduct, cross_apply, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination h
  · push Not at huv
    by_cases huw : crossProduct u w ≠ 0
    · refine ⟨crossProduct u w, huw, ?_, ?_, ?_⟩
      · simp only [dotProduct, cross_apply, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · rw [det_fin3] at h
        simp only [dotProduct, cross_apply, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -h
      · simp only [dotProduct, cross_apply, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · push Not at huw
      by_cases hvw : crossProduct v w ≠ 0
      · refine ⟨crossProduct v w, hvw, ?_, ?_, ?_⟩
        · rw [det_fin3] at h
          simp only [dotProduct, cross_apply, Fin.sum_univ_three, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination h
        · simp only [dotProduct, cross_apply, Fin.sum_univ_three, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        · simp only [dotProduct, cross_apply, Fin.sum_univ_three, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · push Not at hvw
        -- All pairwise cross products are 0; pick a nonzero vector orthogonal to the common line
        have h0 := congrArg (fun f => f 0) huv
        have h1 := congrArg (fun f => f 1) huv
        have h2 := congrArg (fun f => f 2) huv
        have huw0 := congrArg (fun f => f 0) huw
        have huw1 := congrArg (fun f => f 1) huw
        have huw2 := congrArg (fun f => f 2) huw
        have hvw0 := congrArg (fun f => f 0) hvw
        have hvw1 := congrArg (fun f => f 1) hvw
        have hvw2 := congrArg (fun f => f 2) hvw
        simp only [cross_apply, Pi.zero_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 huw0 huw1 huw2 hvw0 hvw1 hvw2
        by_cases hu0 : u 0 ≠ 0
        · refine ⟨![-u 1, u 0, 0], fun heq => hu0 (by simpa using congrArg (fun f : Fin 3 → K => f 1) heq),
            ?_, ?_, ?_⟩
          · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]; ring
          · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            linear_combination h2
          · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            linear_combination huw2
        · by_cases hu1 : u 1 ≠ 0
          · refine ⟨![u 1, -u 0, 0], fun heq => hu1 (by simpa using congrArg (fun f : Fin 3 → K => f 0) heq),
              ?_, ?_, ?_⟩
            · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val]; ring
            · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val]
              linear_combination -h2
            · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val]
              linear_combination -huw2
          · by_cases hu2 : u 2 ≠ 0
            · refine ⟨![0, u 2, -u 1], fun heq => hu2 (by simpa using congrArg (fun f : Fin 3 → K => f 1) heq),
                ?_, ?_, ?_⟩
              · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val]; ring
              · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val]
                linear_combination -h0
              · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val]
                linear_combination -huw0
            · push Not at hu0 hu1 hu2
              -- u = 0; find a nonzero vector orthogonal to v and w
              by_cases hv0 : v 0 ≠ 0
              · refine ⟨![-v 1, v 0, 0], fun heq => hv0 (by simpa using congrArg (fun f : Fin 3 → K => f 1) heq),
                  ?_, ?_, ?_⟩
                · simp [dotProduct, Fin.sum_univ_three, hu0, hu1, hu2]
                · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val]; ring
                · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val]
                  linear_combination hvw2
              · by_cases hv1 : v 1 ≠ 0
                · refine ⟨![v 1, -v 0, 0], fun heq => hv1 (by simpa using congrArg (fun f : Fin 3 → K => f 0) heq),
                    ?_, ?_, ?_⟩
                  · simp [dotProduct, Fin.sum_univ_three, hu0, hu1, hu2]
                  · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                      Matrix.cons_val]; ring
                  · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                      Matrix.cons_val]
                    linear_combination -hvw2
                · by_cases hv2 : v 2 ≠ 0
                  · refine ⟨![0, v 2, -v 1], fun heq => hv2 (by simpa using congrArg (fun f : Fin 3 → K => f 1) heq),
                      ?_, ?_, ?_⟩
                    · simp [dotProduct, Fin.sum_univ_three, hu0, hu1, hu2]
                    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                        Matrix.cons_val]; ring
                    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                        Matrix.cons_val]
                      linear_combination -hvw0
                  · push Not at hv0 hv1 hv2
                    -- u = 0 and v = 0; pick a nonzero vector orthogonal to w
                    by_cases hw0 : w 0 ≠ 0
                    · refine ⟨![-w 1, w 0, 0], fun heq => hw0 (by simpa using congrArg (fun f : Fin 3 → K => f 1) heq),
                        by simp [dotProduct, Fin.sum_univ_three, hu0, hu1, hu2],
                        by simp [dotProduct, Fin.sum_univ_three, hv0, hv1, hv2], ?_⟩
                      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                        Matrix.cons_val]; ring
                    · refine ⟨![1, 0, 0], fun heq => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrArg (fun f : Fin 3 → K => f 0) heq),
                        by simp [dotProduct, Fin.sum_univ_three, hu0, hu1, hu2],
                        by simp [dotProduct, Fin.sum_univ_three, hv0, hv1, hv2], ?_⟩
                      push Not at hw0
                      simp [dotProduct, Fin.sum_univ_three, hw0]

private def hom (p : Fin 2 → K) : Fin 3 → K := ![p 0, p 1, 1]

private lemma det_hom_eq (p q r : Fin 2 → K) :
    Matrix.det ![hom p, hom q, hom r] =
      (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by
  simp only [hom, det_fin3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma collinear_of_det_hom_eq_zero {p q r : Fin 2 → K}
    (h : Matrix.det ![hom p, hom q, hom r] = 0) :
    Collinear K ({p, q, r} : Set (Fin 2 → K)) := by
  rw [det_hom_eq] at h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases hpq : q = p
  · refine ⟨p, r - p, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [hpq]⟩
    · exact ⟨1, by simp⟩
  · refine ⟨p, q - p, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | hxr
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · rw [hxr]
      by_cases h0 : q 0 - p 0 ≠ 0
      · refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
        ext i
        fin_cases i
        · simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Fin.mk_zero]
          rw [div_mul_cancel₀ _ h0]
          ring
        · simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Fin.mk_one]
          field_simp [h0]
          linear_combination h
      · push Not at h0
        have h1 : q 1 - p 1 ≠ 0 := by
          intro h1
          apply hpq
          ext i
          fin_cases i
          · exact sub_eq_zero.mp h0
          · exact sub_eq_zero.mp h1
        have hr0 : r 0 - p 0 = 0 := by
          rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
          exact (mul_eq_zero.mp h).resolve_left h1
        refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
        ext i
        fin_cases i
        · simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Fin.mk_zero, h0, mul_zero, zero_add]
          exact sub_eq_zero.mp hr0
        · simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Fin.mk_one]
          rw [div_mul_cancel₀ _ h1]
          ring

private lemma det_hom_eq_zero_of_mem_affineSpan {a b p : Fin 2 → K}
    (hp : p ∈ affineSpan K ({a, b} : Set (Fin 2 → K))) :
    Matrix.det ![hom a, hom b, hom p] = 0 := by
  have hdir : p - a ∈ vectorSpan K ({a, b} : Set (Fin 2 → K)) := by
    simpa [vsub_eq_sub, direction_affineSpan] using
      AffineSubspace.vsub_mem_direction hp (left_mem_affineSpan_pair K a b)
  rw [vectorSpan_pair] at hdir
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdir
  rw [det_hom_eq]
  have h0 := congrArg (fun f : Fin 2 → K => f 0) ht
  have h1 := congrArg (fun f : Fin 2 → K => f 1) ht
  simp only [vsub_eq_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h0 h1
  linear_combination (b 0 - a 0) * (-h1) - (b 1 - a 1) * (-h0)

private lemma hom_intersection_eq_smul {a b c d p : Fin 2 → K}
    (hp1 : p ∈ affineSpan K ({a, b} : Set (Fin 2 → K)))
    (hp2 : p ∈ affineSpan K ({c, d} : Set (Fin 2 → K))) :
    crossProduct (crossProduct (hom a) (hom b)) (crossProduct (hom c) (hom d)) =
      (crossProduct (crossProduct (hom a) (hom b)) (crossProduct (hom c) (hom d)) 2) • hom p := by
  have hcol1 := det_hom_eq_zero_of_mem_affineSpan hp1
  have hcol2 := det_hom_eq_zero_of_mem_affineSpan hp2
  rw [det_hom_eq] at hcol1 hcol2
  ext i
  fin_cases i
  · simp only [cross_apply, hom, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.mk_zero]
    linear_combination -(d 0 - c 0) * hcol1 + (b 0 - a 0) * hcol2
  · simp only [cross_apply, hom, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.mk_one]
    linear_combination -(d 1 - c 1) * hcol1 + (b 1 - a 1) * hcol2
  · simp only [hom, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val, mul_one,
      Fin.reduceFinMk]

end FieldHelpers

end Desargues

public section

namespace Desargues

variable {K : Type*} [Field K]

/-- **Desargues's determinant identity**: over any field `K`, for any two triangles
`(A₁, A₂, A₃)` and `(B₁, B₂, B₃)` in homogeneous coordinates `Fin 3 → K`,
`det ![(A₁ × A₂) × (B₁ × B₂), (A₂ × A₃) × (B₂ × B₃), (A₃ × A₁) × (B₃ × B₁)] = det ![A₁, A₂, A₃] * det ![B₁, B₂, B₃] * det ![A₁ × B₁, A₂ × B₂, A₃ × B₃]`. -/
theorem desargues_det_identity (A₁ A₂ A₃ B₁ B₂ B₃ : Fin 3 → K) :
    Matrix.det ![crossProduct (crossProduct A₁ A₂) (crossProduct B₁ B₂),
                 crossProduct (crossProduct A₂ A₃) (crossProduct B₂ B₃),
                 crossProduct (crossProduct A₃ A₁) (crossProduct B₃ B₁)] =
      Matrix.det ![A₁, A₂, A₃] * Matrix.det ![B₁, B₂, B₃] *
        Matrix.det ![crossProduct A₁ B₁, crossProduct A₂ B₂, crossProduct A₃ B₃] := by
  by_cases hA : Matrix.det ![A₁, A₂, A₃] = 0
  · rw [hA, zero_mul, zero_mul]
    exact det_eq_zero_of_all_cross_parallel hA
  · let A : Matrix (Fin 3) (Fin 3) K := Matrix.of ![A₁, A₂, A₃]
    let B : Matrix (Fin 3) (Fin 3) K := Matrix.of ![B₁, B₂, B₃]
    have hAdet : A.det ≠ 0 := hA
    let M : Matrix (Fin 3) (Fin 3) K := B * A⁻¹
    have hMA : M * A = B := by
      dsimp only [M]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet),
        Matrix.mul_one]
    let e₀ : Fin 3 → K := ![1, 0, 0]
    let e₁ : Fin 3 → K := ![0, 1, 0]
    let e₂ : Fin 3 → K := ![0, 0, 1]
    have hA_row : A₁ = e₀ ᵥ* A ∧ A₂ = e₁ ᵥ* A ∧ A₃ = e₂ ᵥ* A := by
      refine ⟨?_, ?_, ?_⟩ <;>
        (ext j; simp [e₀, e₁, e₂, A, vecMul, dotProduct, Fin.sum_univ_three])
    have hB_row : B₁ = M 0 ᵥ* A ∧ B₂ = M 1 ᵥ* A ∧ B₃ = M 2 ᵥ* A := by
      have hrow : ∀ i : Fin 3, B i = M i ᵥ* A := by
        intro i
        ext j
        have hij := congrFun (congrFun hMA i) j
        simpa [Matrix.mul_apply, vecMul, dotProduct] using hij.symm
      exact ⟨hrow 0, hrow 1, hrow 2⟩
    -- Express the LHS matrix as (std LHS matrix) * cof (cof A) = (std LHS matrix) * (A.det • A)
    let L_std : Matrix (Fin 3) (Fin 3) K :=
      Matrix.of ![crossProduct (crossProduct e₀ e₁) (crossProduct (M 0) (M 1)),
                  crossProduct (crossProduct e₁ e₂) (crossProduct (M 1) (M 2)),
                  crossProduct (crossProduct e₂ e₀) (crossProduct (M 2) (M 0))]
    let R_std : Matrix (Fin 3) (Fin 3) K :=
      Matrix.of ![crossProduct e₀ (M 0), crossProduct e₁ (M 1), crossProduct e₂ (M 2)]
    have hLHS_mat :
        Matrix.of ![crossProduct (crossProduct A₁ A₂) (crossProduct B₁ B₂),
                    crossProduct (crossProduct A₂ A₃) (crossProduct B₂ B₃),
                    crossProduct (crossProduct A₃ A₁) (crossProduct B₃ B₁)] =
          L_std * (A.det • A) := by
      ext i j
      rw [← cof_cof A]
      fin_cases i
      · change (crossProduct (crossProduct A₁ A₂) (crossProduct B₁ B₂)) j =
          (L_std 0 ᵥ* cof (cof A)) j
        rw [hA_row.1, hA_row.2.1, hB_row.1, hB_row.2.1,
          cross_vecMul A, cross_vecMul A, cross_vecMul (cof A)]
        rfl
      · change (crossProduct (crossProduct A₂ A₃) (crossProduct B₂ B₃)) j =
          (L_std 1 ᵥ* cof (cof A)) j
        rw [hA_row.2.1, hA_row.2.2, hB_row.2.1, hB_row.2.2,
          cross_vecMul A, cross_vecMul A, cross_vecMul (cof A)]
        rfl
      · change (crossProduct (crossProduct A₃ A₁) (crossProduct B₃ B₁)) j =
          (L_std 2 ᵥ* cof (cof A)) j
        rw [hA_row.2.2, hA_row.1, hB_row.2.2, hB_row.1,
          cross_vecMul A, cross_vecMul A, cross_vecMul (cof A)]
        rfl
    have hRHS_mat :
        Matrix.of ![crossProduct A₁ B₁, crossProduct A₂ B₂, crossProduct A₃ B₃] =
          R_std * cof A := by
      ext i j
      fin_cases i
      · change (crossProduct A₁ B₁) j = (R_std 0 ᵥ* cof A) j
        rw [hA_row.1, hB_row.1, cross_vecMul A]; rfl
      · change (crossProduct A₂ B₂) j = (R_std 1 ᵥ* cof A) j
        rw [hA_row.2.1, hB_row.2.1, cross_vecMul A]; rfl
      · change (crossProduct A₃ B₃) j = (R_std 2 ᵥ* cof A) j
        rw [hA_row.2.2, hB_row.2.2, cross_vecMul A]; rfl
    have hLHS_det :
        Matrix.det ![crossProduct (crossProduct A₁ A₂) (crossProduct B₁ B₂),
                     crossProduct (crossProduct A₂ A₃) (crossProduct B₂ B₃),
                     crossProduct (crossProduct A₃ A₁) (crossProduct B₃ B₁)] =
          L_std.det * A.det ^ 4 := by
      change (Matrix.of ![crossProduct (crossProduct A₁ A₂) (crossProduct B₁ B₂),
                          crossProduct (crossProduct A₂ A₃) (crossProduct B₂ B₃),
                          crossProduct (crossProduct A₃ A₁) (crossProduct B₃ B₁)]).det = _
      rw [hLHS_mat, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin]
      ring
    have hRHS_det :
        Matrix.det ![crossProduct A₁ B₁, crossProduct A₂ B₂, crossProduct A₃ B₃] =
          R_std.det * A.det ^ 2 := by
      change (Matrix.of ![crossProduct A₁ B₁, crossProduct A₂ B₂, crossProduct A₃ B₃]).det = _
      rw [hRHS_mat, Matrix.det_mul, det_cof]
    have hB_det : B.det = M.det * A.det := by
      rw [← hMA, Matrix.det_mul]
    have hstd : L_std.det = M.det * R_std.det := desargues_identity_std M
    rw [hLHS_det, hRHS_det]
    change L_std.det * A.det ^ 4 = A.det * B.det * (R_std.det * A.det ^ 2)
    rw [hB_det, hstd]
    ring

/-- **Desargues's theorem** (projective equivalence): for two non-degenerate triangles
`(A₁, A₂, A₃)` and `(B₁, B₂, B₃)` in `ℙ²(K)`, the lines `A₁B₁, A₂B₂, A₃B₃` are concurrent
(`det ![A₁ × B₁, A₂ × B₂, A₃ × B₃] = 0`) if and only if the side intersections
`P = (A₁ × A₂) × (B₁ × B₂)`, `Q = (A₂ × A₃) × (B₂ × B₃)`, `R = (A₃ × A₁) × (B₃ × B₁)`
are collinear (`det ![P, Q, R] = 0`). -/
theorem desargues_iff {A₁ A₂ A₃ B₁ B₂ B₃ : Fin 3 → K}
    (hA : Matrix.det ![A₁, A₂, A₃] ≠ 0) (hB : Matrix.det ![B₁, B₂, B₃] ≠ 0) :
    Matrix.det ![crossProduct (crossProduct A₁ A₂) (crossProduct B₁ B₂),
                 crossProduct (crossProduct A₂ A₃) (crossProduct B₂ B₃),
                 crossProduct (crossProduct A₃ A₁) (crossProduct B₃ B₁)] = 0 ↔
      Matrix.det ![crossProduct A₁ B₁, crossProduct A₂ B₂, crossProduct A₃ B₃] = 0 := by
  rw [desargues_det_identity, mul_eq_zero, mul_eq_zero]
  simp [hA, hB]

/-- **Desargues's theorem** (forward direction): if two triangles `(A₁, A₂, A₃)` and `(B₁, B₂, B₃)`
are perspective from a center `O ≠ 0` (`a_i • A_i - b_i • B_i = O`), then the intersections of
corresponding sides `P, Q, R` are collinear (`Matrix.det ![P, Q, R] = 0`). -/
theorem desargues_forward {A₁ A₂ A₃ B₁ B₂ B₃ O : Fin 3 → K} {a₁ a₂ a₃ b₁ b₂ b₃ : K}
    (hO : O ≠ 0)
    (h1 : a₁ • A₁ - b₁ • B₁ = O) (h2 : a₂ • A₂ - b₂ • B₂ = O) (h3 : a₃ • A₃ - b₃ • B₃ = O) :
    Matrix.det ![crossProduct (crossProduct A₁ A₂) (crossProduct B₁ B₂),
                 crossProduct (crossProduct A₂ A₃) (crossProduct B₂ B₃),
                 crossProduct (crossProduct A₃ A₁) (crossProduct B₃ B₁)] = 0 := by
  have horth : ∀ (a b : K) (u v : Fin 3 → K), dotProduct (a • u - b • v) (crossProduct u v) = 0 := by
    intro a b u v
    simp only [dotProduct, cross_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hconc : Matrix.det ![crossProduct A₁ B₁, crossProduct A₂ B₂, crossProduct A₃ B₃] = 0 :=
    det_eq_zero_of_dotProduct_eq_zero hO
      (h1 ▸ horth a₁ b₁ A₁ B₁) (h2 ▸ horth a₂ b₂ A₂ B₂) (h3 ▸ horth a₃ b₃ A₃ B₃)
  rw [desargues_det_identity, hconc, mul_zero]

/-- **Desargues's theorem** (converse / dual direction): if two non-degenerate triangles
`(A₁, A₂, A₃)` and `(B₁, B₂, B₃)` are perspective from a line (`Matrix.det ![P, Q, R] = 0`), then
there exists a projective point `O ≠ 0` lying on all three lines `A₁ × B₁`, `A₂ × B₂`, `A₃ × B₃`. -/
theorem desargues_converse {A₁ A₂ A₃ B₁ B₂ B₃ : Fin 3 → K}
    (hA : Matrix.det ![A₁, A₂, A₃] ≠ 0) (hB : Matrix.det ![B₁, B₂, B₃] ≠ 0)
    (hPQR : Matrix.det ![crossProduct (crossProduct A₁ A₂) (crossProduct B₁ B₂),
                         crossProduct (crossProduct A₂ A₃) (crossProduct B₂ B₃),
                         crossProduct (crossProduct A₃ A₁) (crossProduct B₃ B₁)] = 0) :
    ∃ O : Fin 3 → K, O ≠ 0 ∧
      dotProduct O (crossProduct A₁ B₁) = 0 ∧
      dotProduct O (crossProduct A₂ B₂) = 0 ∧
      dotProduct O (crossProduct A₃ B₃) = 0 :=
  exists_orth_ne_zero_of_det_eq_zero ((desargues_iff hA hB).mp hPQR)

/-- **Desargues's theorem** (affine plane forward form): in `Fin 2 → K`, if two triangles
`(A₁, A₂, A₃)` and `(B₁, B₂, B₃)` are perspective from an affine point `O`
(`O ∈ line(A_i, B_i)` for `i = 1, 2, 3`), and the three corresponding side pairs are non-parallel
intersecting at `P, Q, R`, then `P, Q, R` are collinear. -/
theorem desargues_affine_forward {A₁ A₂ A₃ B₁ B₂ B₃ O P Q R : Fin 2 → K}
    (hO₁ : O ∈ affineSpan K ({A₁, B₁} : Set (Fin 2 → K)))
    (hO₂ : O ∈ affineSpan K ({A₂, B₂} : Set (Fin 2 → K)))
    (hO₃ : O ∈ affineSpan K ({A₃, B₃} : Set (Fin 2 → K)))
    (hP₁ : P ∈ affineSpan K ({A₁, A₂} : Set (Fin 2 → K)))
    (hP₂ : P ∈ affineSpan K ({B₁, B₂} : Set (Fin 2 → K)))
    (hP_nonpar : (A₂ 0 - A₁ 0) * (B₂ 1 - B₁ 1) - (A₂ 1 - A₁ 1) * (B₂ 0 - B₁ 0) ≠ 0)
    (hQ₁ : Q ∈ affineSpan K ({A₂, A₃} : Set (Fin 2 → K)))
    (hQ₂ : Q ∈ affineSpan K ({B₂, B₃} : Set (Fin 2 → K)))
    (hQ_nonpar : (A₃ 0 - A₂ 0) * (B₃ 1 - B₂ 1) - (A₃ 1 - A₂ 1) * (B₃ 0 - B₂ 0) ≠ 0)
    (hR₁ : R ∈ affineSpan K ({A₃, A₁} : Set (Fin 2 → K)))
    (hR₂ : R ∈ affineSpan K ({B₃, B₁} : Set (Fin 2 → K)))
    (hR_nonpar : (A₁ 0 - A₃ 0) * (B₁ 1 - B₃ 1) - (A₁ 1 - A₃ 1) * (B₁ 0 - B₃ 0) ≠ 0) :
    Collinear K ({P, Q, R} : Set (Fin 2 → K)) := by
  have hO_ne : hom O ≠ 0 :=
    fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [hom] using congrArg (fun f : Fin 3 → K => f 2) h)
  have horth : ∀ {a b : Fin 2 → K}, O ∈ affineSpan K ({a, b} : Set (Fin 2 → K)) →
      dotProduct (hom O) (crossProduct (hom a) (hom b)) = 0 := by
    intro a b hab
    have hdet := det_hom_eq_zero_of_mem_affineSpan hab
    rw [det_fin3] at hdet
    simp only [dotProduct, cross_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hdet
  have hconc : Matrix.det ![crossProduct (hom A₁) (hom B₁),
      crossProduct (hom A₂) (hom B₂), crossProduct (hom A₃) (hom B₃)] = 0 :=
    det_eq_zero_of_dotProduct_eq_zero hO_ne (horth hO₁) (horth hO₂) (horth hO₃)
  have hdet : Matrix.det ![crossProduct (crossProduct (hom A₁) (hom A₂)) (crossProduct (hom B₁) (hom B₂)),
      crossProduct (crossProduct (hom A₂) (hom A₃)) (crossProduct (hom B₂) (hom B₃)),
      crossProduct (crossProduct (hom A₃) (hom A₁)) (crossProduct (hom B₃) (hom B₁))] = 0 := by
    rw [desargues_det_identity, hconc, mul_zero]
  have hP := hom_intersection_eq_smul hP₁ hP₂
  have hQ := hom_intersection_eq_smul hQ₁ hQ₂
  have hR := hom_intersection_eq_smul hR₁ hR₂
  let cP := crossProduct (crossProduct (hom A₁) (hom A₂)) (crossProduct (hom B₁) (hom B₂)) 2
  let cQ := crossProduct (crossProduct (hom A₂) (hom A₃)) (crossProduct (hom B₂) (hom B₃)) 2
  let cR := crossProduct (crossProduct (hom A₃) (hom A₁)) (crossProduct (hom B₃) (hom B₁)) 2
  have hcP : cP ≠ 0 := by
    have : cP = (A₂ 0 - A₁ 0) * (B₂ 1 - B₁ 1) - (A₂ 1 - A₁ 1) * (B₂ 0 - B₁ 0) := by
      simp only [cP, cross_apply, hom, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [this]; exact hP_nonpar
  have hcQ : cQ ≠ 0 := by
    have : cQ = (A₃ 0 - A₂ 0) * (B₃ 1 - B₂ 1) - (A₃ 1 - A₂ 1) * (B₃ 0 - B₂ 0) := by
      simp only [cQ, cross_apply, hom, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [this]; exact hQ_nonpar
  have hcR : cR ≠ 0 := by
    have : cR = (A₁ 0 - A₃ 0) * (B₁ 1 - B₃ 1) - (A₁ 1 - A₃ 1) * (B₁ 0 - B₃ 0) := by
      simp only [cR, cross_apply, hom, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [this]; exact hR_nonpar
  rw [hP, hQ, hR] at hdet
  have hfactor : Matrix.det ![cP • hom P, cQ • hom Q, cR • hom R] =
      cP * cQ * cR * Matrix.det ![hom P, hom Q, hom R] := by
    simp only [det_fin3, Pi.smul_apply, smul_eq_mul]; ring
  rw [hfactor] at hdet
  exact collinear_of_det_hom_eq_zero
    ((mul_eq_zero.mp hdet).resolve_left (mul_ne_zero (mul_ne_zero hcP hcQ) hcR))

end Desargues

end
