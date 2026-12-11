module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pappus's hexagon theorem

This file proves Pappus's hexagon theorem (`Q851166` in the Xerj Math observatory / Mathlib 1000+
list) in both projective (homogeneous coordinates) and affine plane formulations over any field `K`:

* `PappusHexagon.pappus_det`: for `A₁, A₂, A₃, B₁, B₂, B₃ : Fin 3 → K` with
  `Matrix.det ![A₁, A₂, A₃] = 0` and `Matrix.det ![B₁, B₂, B₃] = 0`, the three cross-product
  intersections `P = (A₁ × B₂) × (A₂ × B₁)`, `Q = (A₁ × B₃) × (A₃ × B₁)`,
  `R = (A₂ × B₃) × (A₃ × B₂)` satisfy `Matrix.det ![P, Q, R] = 0`.
* `PappusHexagon.pappus_projective`: line-equation form (`dotProduct ℓ₁ A_i = 0`,
  `dotProduct ℓ₂ B_i = 0` with `ℓ₁ ≠ 0`, `ℓ₂ ≠ 0`).
* `PappusHexagon.pappus_affine`: affine plane form in `Fin 2 → K` using `Collinear` and
  `affineSpan`.
-/

open Matrix

namespace PappusHexagon

section AlgebraicIdentities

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

private lemma cross_cross_eq (a b c d : Fin 3 → K) :
    crossProduct (crossProduct a b) (crossProduct c d) =
      Matrix.det ![a, b, d] • c - Matrix.det ![a, b, c] • d := by
  ext i
  fin_cases i <;>
    simp only [cross_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      det_fin3, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
    ring

private lemma det_smul_add_left (c₁ c₂ : K) (u₁ u₂ v w : Fin 3 → K) :
    Matrix.det ![c₁ • u₁ + c₂ • u₂, v, w] =
      c₁ * Matrix.det ![u₁, v, w] + c₂ * Matrix.det ![u₂, v, w] := by
  simp only [det_fin3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma det_smul_add_mid (c₁ c₂ : K) (u v₁ v₂ w : Fin 3 → K) :
    Matrix.det ![u, c₁ • v₁ + c₂ • v₂, w] =
      c₁ * Matrix.det ![u, v₁, w] + c₂ * Matrix.det ![u, v₂, w] := by
  simp only [det_fin3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma det_smul_add_right (c₁ c₂ : K) (u v w₁ w₂ : Fin 3 → K) :
    Matrix.det ![u, v, c₁ • w₁ + c₂ • w₂] =
      c₁ * Matrix.det ![u, v, w₁] + c₂ * Matrix.det ![u, v, w₂] := by
  simp only [det_fin3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma det_linear_comb_four (v₁ v₂ v₃ v₄ : Fin 3 → K)
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : K) :
    Matrix.det ![a₁ • v₁ + a₂ • v₂ + a₃ • v₃ + a₄ • v₄,
                 b₁ • v₁ + b₂ • v₂ + b₃ • v₃ + b₄ • v₄,
                 c₁ • v₁ + c₂ • v₂ + c₃ • v₃ + c₄ • v₄] =
      Matrix.det ![![a₁, a₂, a₃], ![b₁, b₂, b₃], ![c₁, c₂, c₃]] * Matrix.det ![v₁, v₂, v₃] +
      Matrix.det ![![a₁, a₂, a₄], ![b₁, b₂, b₄], ![c₁, c₂, c₄]] * Matrix.det ![v₁, v₂, v₄] +
      Matrix.det ![![a₁, a₃, a₄], ![b₁, b₃, b₄], ![c₁, c₃, c₄]] * Matrix.det ![v₁, v₃, v₄] +
      Matrix.det ![![a₂, a₃, a₄], ![b₂, b₃, b₄], ![c₂, c₃, c₄]] * Matrix.det ![v₂, v₃, v₄] := by
  simp only [det_fin3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma pappus_det_of_linear_comb (A₁ A₂ B₁ B₂ : Fin 3 → K) (s t p q : K) :
    let A₃ := s • A₁ + t • A₂
    let B₃ := p • B₁ + q • B₂
    let P := crossProduct (crossProduct A₁ B₂) (crossProduct A₂ B₁)
    let Q := crossProduct (crossProduct A₁ B₃) (crossProduct A₃ B₁)
    let R := crossProduct (crossProduct A₂ B₃) (crossProduct A₃ B₂)
    Matrix.det ![P, Q, R] = 0 := by
  intro A₃ B₃ P Q R
  let x₁ := Matrix.det ![A₁, A₂, B₁]
  let x₂ := Matrix.det ![A₁, A₂, B₂]
  let y₁ := Matrix.det ![A₁, B₁, B₂]
  let y₂ := Matrix.det ![A₂, B₁, B₂]
  have hP : P = (0 : K) • A₁ + (-y₁) • A₂ + x₂ • B₁ + (0 : K) • B₂ := by
    dsimp only [P]
    rw [cross_cross_eq]
    have h1 : Matrix.det ![A₁, B₂, B₁] = -y₁ := by simp only [y₁, det_fin3]; ring
    have h2 : Matrix.det ![A₁, B₂, A₂] = -x₂ := by simp only [x₂, det_fin3]; ring
    rw [h1, h2]
    ext i; simp
  have hQ : Q = (-q * s * y₁) • A₁ + (-q * t * y₁) • A₂ + (p * t * x₁ + q * t * x₂) • B₁ +
      (0 : K) • B₂ := by
    dsimp only [Q]
    rw [cross_cross_eq]
    have h1 : Matrix.det ![A₁, B₃, B₁] = -q * y₁ := by
      dsimp only [B₃, y₁]
      simp only [det_fin3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : Matrix.det ![A₁, B₃, A₃] = -(p * t * x₁ + q * t * x₂) := by
      dsimp only [A₃, B₃, x₁, x₂]
      simp only [det_fin3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, h2]
    ext i
    simp only [A₃, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
    ring
  have hR : R = (p * s * y₂) • A₁ + (p * t * y₂) • A₂ + (0 : K) • B₁ +
      (-(p * s * x₁ + q * s * x₂)) • B₂ := by
    dsimp only [R]
    rw [cross_cross_eq]
    have h1 : Matrix.det ![A₂, B₃, B₂] = p * y₂ := by
      dsimp only [B₃, y₂]
      simp only [det_fin3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : Matrix.det ![A₂, B₃, A₃] = p * s * x₁ + q * s * x₂ := by
      dsimp only [A₃, B₃, x₁, x₂]
      simp only [det_fin3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, h2]
    ext i
    simp only [A₃, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
    ring
  rw [hP, hQ, hR, det_linear_comb_four A₁ A₂ B₁ B₂]
  change Matrix.det ![![0, -y₁, x₂], ![-q * s * y₁, -q * t * y₁, p * t * x₁ + q * t * x₂],
      ![p * s * y₂, p * t * y₂, 0]] * x₁ +
    Matrix.det ![![0, -y₁, 0], ![-q * s * y₁, -q * t * y₁, 0],
      ![p * s * y₂, p * t * y₂, -(p * s * x₁ + q * s * x₂)]] * x₂ +
    Matrix.det ![![0, x₂, 0], ![-q * s * y₁, p * t * x₁ + q * t * x₂, 0],
      ![p * s * y₂, 0, -(p * s * x₁ + q * s * x₂)]] * y₁ +
    Matrix.det ![![-y₁, x₂, 0], ![-q * t * y₁, p * t * x₁ + q * t * x₂, 0],
      ![p * t * y₂, 0, -(p * s * x₁ + q * s * x₂)]] * y₂ = 0
  simp only [det_fin3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma pappus_det_of_B2_smul (A₁ A₂ A₃ B₁ B₃ : Fin 3 → K) (c : K) :
    let B₂ := c • B₁
    let P := crossProduct (crossProduct A₁ B₂) (crossProduct A₂ B₁)
    let Q := crossProduct (crossProduct A₁ B₃) (crossProduct A₃ B₁)
    let R := crossProduct (crossProduct A₂ B₃) (crossProduct A₃ B₂)
    Matrix.det ![P, Q, R] = 0 := by
  intro B₂ P Q R
  have hP : P = (0 : K) • A₃ + (-Matrix.det ![A₁, B₂, A₂]) • B₁ := by
    dsimp only [P]
    rw [cross_cross_eq]
    have h1 : Matrix.det ![A₁, B₂, B₁] = 0 := by
      simp only [B₂, det_fin3, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, zero_smul, zero_sub, neg_smul]
    simp
  have hQ : Q = Matrix.det ![A₁, B₃, B₁] • A₃ + (-Matrix.det ![A₁, B₃, A₃]) • B₁ := by
    dsimp only [Q]
    rw [cross_cross_eq, sub_eq_add_neg, neg_smul]
  have hR : R = (c * Matrix.det ![A₂, B₃, B₁]) • A₃ + (-c * Matrix.det ![A₂, B₃, A₃]) • B₁ := by
    dsimp only [R]
    rw [cross_cross_eq]
    have h1 : Matrix.det ![A₂, B₃, B₂] = c * Matrix.det ![A₂, B₃, B₁] := by
      simp only [B₂, det_fin3, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1]
    ext i
    simp only [B₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hP, hQ, hR]
  simp only [det_fin3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma pappus_det_of_B1_zero (A₁ A₂ A₃ B₂ B₃ : Fin 3 → K) :
    let P := crossProduct (crossProduct A₁ B₂) (crossProduct A₂ (0 : Fin 3 → K))
    let Q := crossProduct (crossProduct A₁ B₃) (crossProduct A₃ (0 : Fin 3 → K))
    let R := crossProduct (crossProduct A₂ B₃) (crossProduct A₃ B₂)
    Matrix.det ![P, Q, R] = 0 := by
  intro P Q R
  have hP : P = 0 := by simp [P]
  rw [hP]
  simp only [det_fin3, Pi.zero_apply]
  ring

private lemma pappus_det_swap23 (A₁ A₂ A₃ B₁ B₂ B₃ : Fin 3 → K) :
    Matrix.det ![crossProduct (crossProduct A₁ B₂) (crossProduct A₂ B₁),
                 crossProduct (crossProduct A₁ B₃) (crossProduct A₃ B₁),
                 crossProduct (crossProduct A₂ B₃) (crossProduct A₃ B₂)] =
    Matrix.det ![crossProduct (crossProduct A₁ B₃) (crossProduct A₃ B₁),
                 crossProduct (crossProduct A₁ B₂) (crossProduct A₂ B₁),
                 crossProduct (crossProduct A₃ B₂) (crossProduct A₂ B₃)] := by
  have hR : crossProduct (crossProduct A₃ B₂) (crossProduct A₂ B₃) =
      -crossProduct (crossProduct A₂ B₃) (crossProduct A₃ B₂) := by
    ext i
    fin_cases i <;>
      simp only [cross_apply, Pi.neg_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
      ring
  rw [hR]
  simp only [det_fin3, Pi.neg_apply]
  ring

private lemma pappus_det_swap13 (A₁ A₂ A₃ B₁ B₂ B₃ : Fin 3 → K) :
    Matrix.det ![crossProduct (crossProduct A₁ B₂) (crossProduct A₂ B₁),
                 crossProduct (crossProduct A₁ B₃) (crossProduct A₃ B₁),
                 crossProduct (crossProduct A₂ B₃) (crossProduct A₃ B₂)] =
    Matrix.det ![crossProduct (crossProduct A₃ B₂) (crossProduct A₂ B₃),
                 crossProduct (crossProduct A₃ B₁) (crossProduct A₁ B₃),
                 crossProduct (crossProduct A₂ B₁) (crossProduct A₁ B₂)] := by
  have h1 : crossProduct (crossProduct A₃ B₂) (crossProduct A₂ B₃) =
      -crossProduct (crossProduct A₂ B₃) (crossProduct A₃ B₂) := by
    ext i
    fin_cases i <;>
      simp only [cross_apply, Pi.neg_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
      ring
  have h2 : crossProduct (crossProduct A₃ B₁) (crossProduct A₁ B₃) =
      -crossProduct (crossProduct A₁ B₃) (crossProduct A₃ B₁) := by
    ext i
    fin_cases i <;>
      simp only [cross_apply, Pi.neg_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
      ring
  have h3 : crossProduct (crossProduct A₂ B₁) (crossProduct A₁ B₂) =
      -crossProduct (crossProduct A₁ B₂) (crossProduct A₂ B₁) := by
    ext i
    fin_cases i <;>
      simp only [cross_apply, Pi.neg_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
      ring
  rw [h1, h2, h3]
  simp only [det_fin3, Pi.neg_apply]
  ring

end AlgebraicIdentities

section FieldHelpers

variable {K : Type*} [Field K]

private lemma exists_linear_dep_of_det_eq_zero {u v w : Fin 3 → K}
    (h : Matrix.det ![u, v, w] = 0) :
    ∃ a b c : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ a • u + b • v + c • w = 0 := by
  rw [det_fin3] at h
  by_cases h0 : v 1 * w 2 - v 2 * w 1 ≠ 0
  · refine ⟨v 1 * w 2 - v 2 * w 1, -(u 1 * w 2 - u 2 * w 1), u 1 * v 2 - u 2 * v 1,
      Or.inl h0, ?_⟩
    ext i; fin_cases i <;>
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination h
    · ring
    · ring
  · by_cases h1 : v 0 * w 2 - v 2 * w 0 ≠ 0
    · refine ⟨-(v 0 * w 2 - v 2 * w 0), u 0 * w 2 - u 2 * w 0, -(u 0 * v 2 - u 2 * v 0),
        Or.inl (neg_ne_zero.mpr h1), ?_⟩
      ext i; fin_cases i <;>
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
      · ring
      · linear_combination h
      · ring
    · by_cases h2 : v 0 * w 1 - v 1 * w 0 ≠ 0
      · refine ⟨v 0 * w 1 - v 1 * w 0, -(u 0 * w 1 - u 1 * w 0), u 0 * v 1 - u 1 * v 0,
          Or.inl h2, ?_⟩
        ext i; fin_cases i <;>
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
            Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
        · ring
        · ring
        · linear_combination h
      · push Not at h0 h1 h2
        by_cases hv0 : v 0 ≠ 0
        · refine ⟨0, -w 0, v 0, Or.inr (Or.inr hv0), ?_⟩
          ext i; fin_cases i <;>
            simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
              Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
          · ring
          · linear_combination h2
          · linear_combination h1
        · by_cases hv1 : v 1 ≠ 0
          · refine ⟨0, -w 1, v 1, Or.inr (Or.inr hv1), ?_⟩
            ext i; fin_cases i <;>
              simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
                Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
            · linear_combination -h2
            · ring
            · linear_combination h0
          · by_cases hv2 : v 2 ≠ 0
            · refine ⟨0, -w 2, v 2, Or.inr (Or.inr hv2), ?_⟩
              ext i; fin_cases i <;>
                simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
                  Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
              · linear_combination -h1
              · linear_combination -h0
              · ring
            · push Not at hv0 hv1 hv2
              refine ⟨0, 1, 0, Or.inr (Or.inl one_ne_zero), ?_⟩
              ext i; fin_cases i <;> simp [hv0, hv1, hv2]

private lemma det_eq_zero_of_dotProduct_eq_zero {ℓ u v w : Fin 3 → K} (hℓ : ℓ ≠ 0)
    (hu : dotProduct ℓ u = 0) (hv : dotProduct ℓ v = 0) (hw : dotProduct ℓ w = 0) :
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

private def hom (p : Fin 2 → K) : Fin 3 → K := ![p 0, p 1, 1]

private lemma det_hom_eq (p q r : Fin 2 → K) :
    Matrix.det ![hom p, hom q, hom r] =
      (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by
  simp only [hom, det_fin3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma det_hom_eq_zero_of_collinear {p q r : Fin 2 → K}
    (h : Collinear K ({p, q, r} : Set (Fin 2 → K))) :
    Matrix.det ![hom p, hom q, hom r] = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, v, hv⟩ := h
  obtain ⟨t₁, ht₁⟩ := hv p (by simp)
  obtain ⟨t₂, ht₂⟩ := hv q (by simp)
  obtain ⟨t₃, ht₃⟩ := hv r (by simp)
  rw [det_hom_eq, ht₁, ht₂, ht₃]
  simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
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

private lemma hom_intersection_eq_smul {a b c d p : Fin 2 → K}
    (hp1 : p ∈ affineSpan K ({a, b} : Set (Fin 2 → K)))
    (hp2 : p ∈ affineSpan K ({c, d} : Set (Fin 2 → K))) :
    crossProduct (crossProduct (hom a) (hom b)) (crossProduct (hom c) (hom d)) =
      (crossProduct (crossProduct (hom a) (hom b)) (crossProduct (hom c) (hom d)) 2) • hom p := by
  have hcol1 : Matrix.det ![hom a, hom b, hom p] = 0 := by
    have hdir : p - a ∈ vectorSpan K ({a, b} : Set (Fin 2 → K)) := by
      simpa [vsub_eq_sub, direction_affineSpan] using
        AffineSubspace.vsub_mem_direction hp1 (left_mem_affineSpan_pair K a b)
    rw [vectorSpan_pair] at hdir
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdir
    rw [det_hom_eq]
    have h0 := congrArg (fun f : Fin 2 → K => f 0) ht
    have h1 := congrArg (fun f : Fin 2 → K => f 1) ht
    simp only [vsub_eq_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h0 h1
    linear_combination (b 0 - a 0) * (-h1) - (b 1 - a 1) * (-h0)
  have hcol2 : Matrix.det ![hom c, hom d, hom p] = 0 := by
    have hdir : p - c ∈ vectorSpan K ({c, d} : Set (Fin 2 → K)) := by
      simpa [vsub_eq_sub, direction_affineSpan] using
        AffineSubspace.vsub_mem_direction hp2 (left_mem_affineSpan_pair K c d)
    rw [vectorSpan_pair] at hdir
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdir
    rw [det_hom_eq]
    have h0 := congrArg (fun f : Fin 2 → K => f 0) ht
    have h1 := congrArg (fun f : Fin 2 → K => f 1) ht
    simp only [vsub_eq_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h0 h1
    linear_combination (d 0 - c 0) * (-h1) - (d 1 - c 1) * (-h0)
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

end PappusHexagon

public section

namespace PappusHexagon

variable {K : Type*} [Field K]

/-- **Pappus's hexagon theorem** (determinant / homogeneous coordinate form): over any field `K`,
if `A₁, A₂, A₃ : Fin 3 → K` are coplanar (`det ![A₁, A₂, A₃] = 0`) and `B₁, B₂, B₃ : Fin 3 → K`
are coplanar (`det ![B₁, B₂, B₃] = 0`), then the three cross-product intersections
`P = (A₁ × B₂) × (A₂ × B₁)`, `Q = (A₁ × B₃) × (A₃ × B₁)`, `R = (A₂ × B₃) × (A₃ × B₂)`
satisfy `Matrix.det ![P, Q, R] = 0`. -/
theorem pappus_det {A₁ A₂ A₃ B₁ B₂ B₃ : Fin 3 → K}
    (hA : Matrix.det ![A₁, A₂, A₃] = 0) (hB : Matrix.det ![B₁, B₂, B₃] = 0) :
    Matrix.det ![crossProduct (crossProduct A₁ B₂) (crossProduct A₂ B₁),
                 crossProduct (crossProduct A₁ B₃) (crossProduct A₃ B₁),
                 crossProduct (crossProduct A₂ B₃) (crossProduct A₃ B₂)] = 0 := by
  -- Helper when A₃ = s • A₁ + t • A₂
  have hmain : ∀ (U₁ U₂ U₃ V₁ V₂ V₃ : Fin 3 → K),
      (∃ s t : K, U₃ = s • U₁ + t • U₂) → Matrix.det ![V₁, V₂, V₃] = 0 →
      Matrix.det ![crossProduct (crossProduct U₁ V₂) (crossProduct U₂ V₁),
                   crossProduct (crossProduct U₁ V₃) (crossProduct U₃ V₁),
                   crossProduct (crossProduct U₂ V₃) (crossProduct U₃ V₂)] = 0 := by
    rintro U₁ U₂ _ V₁ V₂ V₃ ⟨s, t, rfl⟩ hV
    obtain ⟨c₁, c₂, c₃, hne, hlin⟩ := exists_linear_dep_of_det_eq_zero hV
    by_cases hc₃ : c₃ ≠ 0
    · have hV₃ : V₃ = (-c₁ / c₃) • V₁ + (-c₂ / c₃) • V₂ := by
        ext i
        have hi := congrArg (fun f => f i) hlin
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        field_simp [hc₃]
        linear_combination hi
      rw [hV₃]
      exact pappus_det_of_linear_comb U₁ U₂ V₁ V₂ s t (-c₁ / c₃) (-c₂ / c₃)
    · push Not at hc₃
      subst hc₃
      by_cases hc₂ : c₂ ≠ 0
      · have hV₂ : V₂ = (-c₁ / c₂) • V₁ := by
          ext i
          have hi := congrArg (fun f => f i) hlin
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul,
            add_zero] at hi ⊢
          field_simp [hc₂]
          linear_combination hi
        rw [hV₂]
        exact pappus_det_of_B2_smul U₁ U₂ (s • U₁ + t • U₂) V₁ V₃ (-c₁ / c₂)
      · push Not at hc₂
        subst hc₂
        have hc₁ : c₁ ≠ 0 := by rcases hne with h | h | h <;> simp_all
        have hV₁ : V₁ = 0 := by
          ext i
          have hi := congrArg (fun f => f i) hlin
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul,
            add_zero] at hi ⊢
          exact (mul_eq_zero.mp hi).resolve_left hc₁
        rw [hV₁]
        exact pappus_det_of_B1_zero U₁ U₂ (s • U₁ + t • U₂) V₂ V₃
  obtain ⟨a₁, a₂, a₃, hne, hlin⟩ := exists_linear_dep_of_det_eq_zero hA
  by_cases ha₃ : a₃ ≠ 0
  · refine hmain A₁ A₂ A₃ B₁ B₂ B₃ ⟨-a₁ / a₃, -a₂ / a₃, ?_⟩ hB
    ext i
    have hi := congrArg (fun f => f i) hlin
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    field_simp [ha₃]
    linear_combination hi
  · push Not at ha₃
    by_cases ha₂ : a₂ ≠ 0
    · rw [pappus_det_swap23]
      have hB' : Matrix.det ![B₁, B₃, B₂] = 0 := by
        have : Matrix.det ![B₁, B₃, B₂] = -Matrix.det ![B₁, B₂, B₃] := by
          simp only [det_fin3]; ring
        rw [this, hB, neg_zero]
      refine hmain A₁ A₃ A₂ B₁ B₃ B₂ ⟨-a₁ / a₂, 0, ?_⟩ hB'
      ext i
      have hi := congrArg (fun f => f i) hlin
      simp only [ha₃, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul,
        add_zero] at hi ⊢
      field_simp [ha₂]
      linear_combination hi
    · push Not at ha₂
      have ha₁ : a₁ ≠ 0 := by rcases hne with h | h | h <;> simp_all
      rw [pappus_det_swap13]
      have hB' : Matrix.det ![B₃, B₂, B₁] = 0 := by
        have : Matrix.det ![B₃, B₂, B₁] = -Matrix.det ![B₁, B₂, B₃] := by
          simp only [det_fin3]; ring
        rw [this, hB, neg_zero]
      refine hmain A₃ A₂ A₁ B₃ B₂ B₁ ⟨0, 0, ?_⟩ hB'
      ext i
      have hi := congrArg (fun f => f i) hlin
      simp only [ha₂, ha₃, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul,
        add_zero] at hi ⊢
      exact (mul_eq_zero.mp hi).resolve_left ha₁

/-- **Pappus's hexagon theorem** (projective line-equation form): if `A₁, A₂, A₃` lie on a
projective line `ℓ₁ ≠ 0` (`dotProduct ℓ₁ A_i = 0`) and `B₁, B₂, B₃` lie on a projective line
`ℓ₂ ≠ 0` (`dotProduct ℓ₂ B_i = 0`), then the three intersection points `P, Q, R` are collinear
(`Matrix.det ![P, Q, R] = 0`). -/
theorem pappus_projective {ℓ₁ ℓ₂ A₁ A₂ A₃ B₁ B₂ B₃ : Fin 3 → K}
    (hℓ₁ : ℓ₁ ≠ 0) (hℓ₂ : ℓ₂ ≠ 0)
    (hA₁ : dotProduct ℓ₁ A₁ = 0) (hA₂ : dotProduct ℓ₁ A₂ = 0) (hA₃ : dotProduct ℓ₁ A₃ = 0)
    (hB₁ : dotProduct ℓ₂ B₁ = 0) (hB₂ : dotProduct ℓ₂ B₂ = 0) (hB₃ : dotProduct ℓ₂ B₃ = 0) :
    Matrix.det ![crossProduct (crossProduct A₁ B₂) (crossProduct A₂ B₁),
                 crossProduct (crossProduct A₁ B₃) (crossProduct A₃ B₁),
                 crossProduct (crossProduct A₂ B₃) (crossProduct A₃ B₂)] = 0 :=
  pappus_det (det_eq_zero_of_dotProduct_eq_zero hℓ₁ hA₁ hA₂ hA₃)
    (det_eq_zero_of_dotProduct_eq_zero hℓ₂ hB₁ hB₂ hB₃)

/-- **Pappus's hexagon theorem** (affine plane form): over any field `K`, if `A₁, A₂, A₃` are
collinear and `B₁, B₂, B₃` are collinear in `Fin 2 → K`, and `P, Q, R` are the affine intersections
of the three non-parallel line pairs `(A₁B₂, A₂B₁)`, `(A₁B₃, A₃B₁)`, `(A₂B₃, A₃B₂)`, then
`P, Q, R` are collinear. -/
theorem pappus_affine {A₁ A₂ A₃ B₁ B₂ B₃ P Q R : Fin 2 → K}
    (hA : Collinear K ({A₁, A₂, A₃} : Set (Fin 2 → K)))
    (hB : Collinear K ({B₁, B₂, B₃} : Set (Fin 2 → K)))
    (hP₁ : P ∈ affineSpan K ({A₁, B₂} : Set (Fin 2 → K)))
    (hP₂ : P ∈ affineSpan K ({A₂, B₁} : Set (Fin 2 → K)))
    (hP_nonpar : (B₂ 0 - A₁ 0) * (B₁ 1 - A₂ 1) - (B₂ 1 - A₁ 1) * (B₁ 0 - A₂ 0) ≠ 0)
    (hQ₁ : Q ∈ affineSpan K ({A₁, B₃} : Set (Fin 2 → K)))
    (hQ₂ : Q ∈ affineSpan K ({A₃, B₁} : Set (Fin 2 → K)))
    (hQ_nonpar : (B₃ 0 - A₁ 0) * (B₁ 1 - A₃ 1) - (B₃ 1 - A₁ 1) * (B₁ 0 - A₃ 0) ≠ 0)
    (hR₁ : R ∈ affineSpan K ({A₂, B₃} : Set (Fin 2 → K)))
    (hR₂ : R ∈ affineSpan K ({A₃, B₂} : Set (Fin 2 → K)))
    (hR_nonpar : (B₃ 0 - A₂ 0) * (B₂ 1 - A₃ 1) - (B₃ 1 - A₂ 1) * (B₂ 0 - A₃ 0) ≠ 0) :
    Collinear K ({P, Q, R} : Set (Fin 2 → K)) := by
  have hdet := pappus_det (det_hom_eq_zero_of_collinear hA) (det_hom_eq_zero_of_collinear hB)
  have hP := hom_intersection_eq_smul hP₁ hP₂
  have hQ := hom_intersection_eq_smul hQ₁ hQ₂
  have hR := hom_intersection_eq_smul hR₁ hR₂
  let cP := crossProduct (crossProduct (hom A₁) (hom B₂)) (crossProduct (hom A₂) (hom B₁)) 2
  let cQ := crossProduct (crossProduct (hom A₁) (hom B₃)) (crossProduct (hom A₃) (hom B₁)) 2
  let cR := crossProduct (crossProduct (hom A₂) (hom B₃)) (crossProduct (hom A₃) (hom B₂)) 2
  have hcP : cP ≠ 0 := by
    have : cP = (B₂ 0 - A₁ 0) * (B₁ 1 - A₂ 1) - (B₂ 1 - A₁ 1) * (B₁ 0 - A₂ 0) := by
      simp only [cP, cross_apply, hom, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [this]; exact hP_nonpar
  have hcQ : cQ ≠ 0 := by
    have : cQ = (B₃ 0 - A₁ 0) * (B₁ 1 - A₃ 1) - (B₃ 1 - A₁ 1) * (B₁ 0 - A₃ 0) := by
      simp only [cQ, cross_apply, hom, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [this]; exact hQ_nonpar
  have hcR : cR ≠ 0 := by
    have : cR = (B₃ 0 - A₂ 0) * (B₂ 1 - A₃ 1) - (B₃ 1 - A₂ 1) * (B₂ 0 - A₃ 0) := by
      simp only [cR, cross_apply, hom, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [this]; exact hR_nonpar
  rw [hP, hQ, hR] at hdet
  have hfactor : Matrix.det ![cP • hom P, cQ • hom Q, cR • hom R] =
      cP * cQ * cR * Matrix.det ![hom P, hom Q, hom R] := by
    simp only [det_fin3, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfactor] at hdet
  have hprod_ne : cP * cQ * cR ≠ 0 := mul_ne_zero (mul_ne_zero hcP hcQ) hcR
  exact collinear_of_det_hom_eq_zero ((mul_eq_zero.mp hdet).resolve_left hprod_ne)

end PappusHexagon

end
