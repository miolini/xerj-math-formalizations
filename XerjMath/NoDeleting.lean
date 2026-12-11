/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# No-Deleting Theorem (Q7269076)

This file formalizes the **quantum no-deleting theorem** (Pati & Braunstein, 2000):
in a finite-dimensional complex Hilbert space `H = ℂᵈ` (`d ≥ 2`) with ancilla space `A = ℂᵏ`,
no linear isometry `U` on `H ⊗ H ⊗ A` can delete one copy of an arbitrary unknown quantum
state `|ψ⟩ ⊗ |ψ⟩ ⊗ |a₀⟩ ↦ |ψ⟩ ⊗ |0⟩ ⊗ |a_ψ⟩` without moving an isometric copy of `|ψ⟩` into
the ancilla.

## Main definitions and results

* `NoDeleting.tensor3`: the tensor product state `|u⟩ ⊗ |v⟩ ⊗ |a⟩` in
  `EuclideanSpace ℂ (Fin d × Fin d × Fin k)`.
* `NoDeleting.IsDeletingMap`: a linear isometry `U` mapping `|ψ⟩ ⊗ |ψ⟩ ⊗ |a₀⟩` to
  `|ψ⟩ ⊗ |blank⟩ ⊗ |a_ψ⟩` for every unit vector `|ψ⟩`.
* `NoDeleting.ancilla_exists_isometry`: for any deleting map on `ℂᵈ` (`d ≥ 2`), there exists
  a linear isometry `V : ℂᵈ →ₗᵢ[ℂ] ℂᵏ` such that `a ψ = V ψ` for every unit vector `ψ`.
* `NoDeleting.ancilla_inner_eq`: `⟪a ψ, a φ⟫_ℂ = ⟪ψ, φ⟫_ℂ` for all unit vectors `ψ, φ` —
  the ancilla must carry a faithful isometric copy of the deleted state.
* `NoDeleting.ancilla_dim_ge`: the ancilla dimension must satisfy `d ≤ k`.
* `NoDeleting.no_deleting_constant_ancilla`: impossibility of deleting into a state-independent
  ancilla `|a₁⟩` when `d ≥ 2`.
* `NoDeleting.no_deleting_of_dim_lt`: impossibility of deleting into any ancilla of dimension
  `k < d` when `d ≥ 2`.
-/

namespace NoDeleting

open scoped InnerProductSpace

public section

/-- Tensor product state `|u⟩ ⊗ |v⟩ ⊗ |a⟩` in `EuclideanSpace ℂ (Fin d × Fin d × Fin k)`. -/
def tensor3 {d k : ℕ} (u v : EuclideanSpace ℂ (Fin d)) (a : EuclideanSpace ℂ (Fin k)) :
    EuclideanSpace ℂ (Fin d × Fin d × Fin k) :=
  WithLp.toLp 2 (fun p : Fin d × Fin d × Fin k => u p.1 * v p.2.1 * a p.2.2)

/-- Inner product of two product states factorizes:
    `⟪u₁ ⊗ v₁ ⊗ a₁, u₂ ⊗ v₂ ⊗ a₂⟫ = ⟪u₁, u₂⟫ * ⟪v₁, v₂⟫ * ⟪a₁, a₂⟫`. -/
theorem inner_tensor3 {d k : ℕ}
    (u₁ v₁ u₂ v₂ : EuclideanSpace ℂ (Fin d)) (a₁ a₂ : EuclideanSpace ℂ (Fin k)) :
    ⟪tensor3 u₁ v₁ a₁, tensor3 u₂ v₂ a₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ * ⟪a₁, a₂⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, tensor3,
    Fintype.sum_prod_type, Pi.star_apply, star_mul']
  calc ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin k,
          u₂ i * v₂ j * a₂ l * (star (u₁ i) * star (v₁ j) * star (a₁ l))
      = ∑ i : Fin d, ∑ j : Fin d,
          ((u₂ i * star (u₁ i)) * (v₂ j * star (v₁ j))) * ∑ l : Fin k, a₂ l * star (a₁ l) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
    _ = (∑ i : Fin d, (u₂ i * star (u₁ i)) * ∑ j : Fin d, v₂ j * star (v₁ j)) *
          ∑ l : Fin k, a₂ l * star (a₁ l) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ i : Fin d, u₂ i * star (u₁ i)) * (∑ j : Fin d, v₂ j * star (v₁ j)) *
          ∑ l : Fin k, a₂ l * star (a₁ l) := by
          rw [← Finset.sum_mul]

/-- Norm of a product state factorizes: `‖u ⊗ v ⊗ a‖ = ‖u‖ * ‖v‖ * ‖a‖`. -/
theorem norm_tensor3 {d k : ℕ}
    (u v : EuclideanSpace ℂ (Fin d)) (a : EuclideanSpace ℂ (Fin k)) :
    ‖tensor3 u v a‖ = ‖u‖ * ‖v‖ * ‖a‖ := by
  have hsq : ‖tensor3 u v a‖ ^ 2 = (‖u‖ * ‖v‖ * ‖a‖) ^ 2 := by
    have h1 : ⟪tensor3 u v a, tensor3 u v a⟫_ℂ =
        (((‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖a‖ ^ 2 : ℝ) : ℂ)) := by
      rw [inner_tensor3, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K]
      simp [Complex.ofReal_mul, Complex.ofReal_pow]
    have h2 : (⟪tensor3 u v a, tensor3 u v a⟫_ℂ).re = ‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖a‖ ^ 2 := by
      rw [h1, Complex.ofReal_re]
    have h3 : (⟪tensor3 u v a, tensor3 u v a⟫_ℂ).re = ‖tensor3 u v a‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    linarith [show (‖u‖ * ‖v‖ * ‖a‖) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖a‖ ^ 2 by ring]
  have hnn₁ : 0 ≤ ‖tensor3 u v a‖ := norm_nonneg _
  have hnn₂ : 0 ≤ ‖u‖ * ‖v‖ * ‖a‖ := by positivity
  nlinarith

/-- A linear isometry `U` on `H ⊗ H ⊗ A` is a deleting map with blank state `blank`,
    initial ancilla `a₀`, and final ancilla map `a` if `‖blank‖ = 1`, `‖a₀‖ = 1`, and
    `U (|ψ⟩ ⊗ |ψ⟩ ⊗ |a₀⟩) = |ψ⟩ ⊗ |blank⟩ ⊗ |a_ψ⟩` for every unit vector `ψ`. -/
def IsDeletingMap {d k : ℕ}
    (U : EuclideanSpace ℂ (Fin d × Fin d × Fin k) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin d × Fin d × Fin k))
    (blank : EuclideanSpace ℂ (Fin d))
    (a₀ : EuclideanSpace ℂ (Fin k))
    (a : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin k)) : Prop :=
  ‖blank‖ = 1 ∧ ‖a₀‖ = 1 ∧
  ∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 →
    U (tensor3 ψ ψ a₀) = tensor3 ψ blank (a ψ)

end

/-! ### Private Helpers -/

private lemma tensor3_add_left {d k : ℕ}
    (u₁ u₂ v : EuclideanSpace ℂ (Fin d)) (a : EuclideanSpace ℂ (Fin k)) :
    tensor3 (u₁ + u₂) v a = tensor3 u₁ v a + tensor3 u₂ v a := by
  ext p
  simp [tensor3, add_mul]

private lemma tensor3_add_mid {d k : ℕ}
    (u v₁ v₂ : EuclideanSpace ℂ (Fin d)) (a : EuclideanSpace ℂ (Fin k)) :
    tensor3 u (v₁ + v₂) a = tensor3 u v₁ a + tensor3 u v₂ a := by
  ext p
  simp [tensor3, mul_add, add_mul]

private lemma tensor3_smul_left {d k : ℕ} (c : ℂ)
    (u v : EuclideanSpace ℂ (Fin d)) (a : EuclideanSpace ℂ (Fin k)) :
    tensor3 (c • u) v a = c • tensor3 u v a := by
  ext p
  simp [tensor3, mul_assoc]

private lemma tensor3_smul_mid {d k : ℕ} (c : ℂ)
    (u v : EuclideanSpace ℂ (Fin d)) (a : EuclideanSpace ℂ (Fin k)) :
    tensor3 u (c • v) a = c • tensor3 u v a := by
  ext p
  simp [tensor3]
  ring

private lemma tensor3_smul_right {d k : ℕ} (c : ℂ)
    (u v : EuclideanSpace ℂ (Fin d)) (a : EuclideanSpace ℂ (Fin k)) :
    tensor3 u v (c • a) = c • tensor3 u v a := by
  ext p
  simp [tensor3]
  ring

private lemma tensor3_sum_left {d k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ (Fin d)) (v : EuclideanSpace ℂ (Fin d))
    (a : EuclideanSpace ℂ (Fin k)) :
    tensor3 (∑ i ∈ s, f i) v a = ∑ i ∈ s, tensor3 (f i) v a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext p; simp [tensor3]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, tensor3_add_left, ih, Finset.sum_insert hi]

private lemma tensor3_sum_mid {d k : ℕ} {ι : Type*} (s : Finset ι)
    (u : EuclideanSpace ℂ (Fin d)) (f : ι → EuclideanSpace ℂ (Fin d))
    (a : EuclideanSpace ℂ (Fin k)) :
    tensor3 u (∑ i ∈ s, f i) a = ∑ i ∈ s, tensor3 u (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext p; simp [tensor3]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, tensor3_add_mid, ih, Finset.sum_insert hi]

/-- Standard basis vector `eᵢ` in `EuclideanSpace ℂ (Fin d)`. -/
private noncomputable def stdBasis {d : ℕ} (i : Fin d) : EuclideanSpace ℂ (Fin d) :=
  EuclideanSpace.single i 1

private lemma norm_stdBasis {d : ℕ} (i : Fin d) : ‖stdBasis i‖ = 1 := by
  simp [stdBasis]

private lemma inner_stdBasis_self {d : ℕ} (i : Fin d) :
    ⟪stdBasis i, stdBasis i⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_stdBasis]
  simp

private lemma inner_stdBasis_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ⟪stdBasis i, stdBasis j⟫_ℂ = 0 := by
  simp [stdBasis, EuclideanSpace.inner_single_left, EuclideanSpace.single, hij.symm]

private lemma inner_stdBasis_left {d : ℕ} (i : Fin d) (ψ : EuclideanSpace ℂ (Fin d)) :
    ⟪stdBasis i, ψ⟫_ℂ = ψ i := by
  simp [stdBasis, EuclideanSpace.inner_single_left]

private lemma eq_sum_stdBasis {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    ψ = ∑ i : Fin d, ψ i • stdBasis i := by
  ext j
  simp [stdBasis, EuclideanSpace.single, Pi.single_apply]

/-- Partial contraction of the first two tensor factors of `H ⊗ H ⊗ A` against `⟨u, v|`,
    yielding a linear map `H ⊗ H ⊗ A →ₗ[ℂ] A`. -/
private def contract12 {d k : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d × Fin d × Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin k) where
  toFun X := WithLp.toLp 2 (fun l : Fin k =>
    ∑ i : Fin d, ∑ j : Fin d, star (u i) * star (v j) * X (i, j, l))
  map_add' X Y := by
    ext l
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext l
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

private lemma contract12_tensor3 {d k : ℕ}
    (u v x y : EuclideanSpace ℂ (Fin d)) (a : EuclideanSpace ℂ (Fin k)) :
    contract12 u v (tensor3 x y a) = (⟪u, x⟫_ℂ * ⟪v, y⟫_ℂ) • a := by
  ext l
  simp only [contract12, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    tensor3, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Pi.star_apply]
  calc ∑ i : Fin d, ∑ j : Fin d, star (u i) * star (v j) * (x i * y j * a l)
      = ∑ i : Fin d, (x i * star (u i)) * ((∑ j : Fin d, y j * star (v j)) * a l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ i : Fin d, x i * star (u i)) * (∑ j : Fin d, y j * star (v j)) * a l := by
          rw [← Finset.sum_mul, mul_assoc]

private lemma inner_self_eq_one_of_norm {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) : ⟪x, x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx]
  simp

private lemma norm_ancilla_eq_one {d k : ℕ}
    {U : EuclideanSpace ℂ (Fin d × Fin d × Fin k) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin d × Fin d × Fin k)}
    {blank : EuclideanSpace ℂ (Fin d)} {a₀ : EuclideanSpace ℂ (Fin k)}
    {a : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin k)}
    (hdel : IsDeletingMap U blank a₀ a)
    {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    ‖a ψ‖ = 1 := by
  have h1 : ‖U (tensor3 ψ ψ a₀)‖ = ‖tensor3 ψ blank (a ψ)‖ := congrArg norm (hdel.2.2 ψ hψ)
  rw [U.norm_map, norm_tensor3, norm_tensor3, hψ, hdel.1, hdel.2.1] at h1
  linarith

private lemma norm_superpos_pm {d : ℕ} {i j : Fin d} (hij : i ≠ j) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ‖((1 / Real.sqrt 2 : ℝ) : ℂ) • stdBasis i + ((s / Real.sqrt 2 : ℝ) : ℂ) • stdBasis j‖ = 1 := by
  set α : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  set β : ℂ := ((s / Real.sqrt 2 : ℝ) : ℂ)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hinner : ⟪α • stdBasis i + β • stdBasis j, α • stdBasis i + β • stdBasis j⟫_ℂ = 1 := by
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_stdBasis_self, inner_stdBasis_self, inner_stdBasis_ne hij, inner_stdBasis_ne hij.symm]
    simp only [mul_one, mul_zero, add_zero, zero_add]
    have hα : starRingEnd ℂ α = α := Complex.conj_ofReal _
    have hβ : starRingEnd ℂ β = β := Complex.conj_ofReal _
    rw [hα, hβ]
    simp only [α, β, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have hreal : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) +
        (s / Real.sqrt 2) * (s / Real.sqrt 2) = 1 := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) + (s / Real.sqrt 2) * (s / Real.sqrt 2)
          = (1 + s ^ 2) / (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = (1 + 1) / 2 := by rw [hs2, hsq2]
        _ = 1 := by norm_num
    rw [hreal, Complex.ofReal_one]
  have hsq : ‖α • stdBasis i + β • stdBasis j‖ ^ 2 = 1 := by
    have hre : (⟪α • stdBasis i + β • stdBasis j, α • stdBasis i + β • stdBasis j⟫_ℂ).re =
        ‖α • stdBasis i + β • stdBasis j‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← hre, hinner]; simp
  nlinarith [norm_nonneg (α • stdBasis i + β • stdBasis j)]

/-- Symmetrized off-diagonal basis tensor `½ (|eᵣ⟩ ⊗ |eₛ⟩ ⊗ |a₀⟩ + |eₛ⟩ ⊗ |eᵣ⟩ ⊗ |a₀⟩)`. -/
private noncomputable def symTensor {d k : ℕ} (a₀ : EuclideanSpace ℂ (Fin k)) (r s : Fin d) :
    EuclideanSpace ℂ (Fin d × Fin d × Fin k) :=
  ((1 / 2 : ℂ) • (tensor3 (stdBasis r) (stdBasis s) a₀ + tensor3 (stdBasis s) (stdBasis r) a₀))

private lemma symTensor_comm {d k : ℕ} (a₀ : EuclideanSpace ℂ (Fin k)) (r s : Fin d) :
    symTensor a₀ r s = symTensor a₀ s r := by
  simp [symTensor, add_comm]

private lemma symTensor_self {d k : ℕ} (a₀ : EuclideanSpace ℂ (Fin k)) (r : Fin d) :
    symTensor a₀ r r = tensor3 (stdBasis r) (stdBasis r) a₀ := by
  simp only [symTensor]
  rw [← two_smul ℂ (tensor3 (stdBasis r) (stdBasis r) a₀), smul_smul]
  norm_num

/-- Core Pati–Braunstein linearity lemma: for `r ≠ s`, the partial contraction of
    `U (|eᵣ⟩ ⊗ |eₛ⟩ ⊗ |a₀⟩ + |eₛ⟩ ⊗ |eᵣ⟩ ⊗ |a₀⟩)` against `⟨eᵣ, blank|` equals `a (eₛ)`,
    against `⟨eₛ, blank|` equals `a (eᵣ)`, and against `⟨eᵢ, blank|` (`i ≠ r, s`) equals `0`. -/
private lemma contract12_U_symTensor {d k : ℕ}
    {U : EuclideanSpace ℂ (Fin d × Fin d × Fin k) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin d × Fin d × Fin k)}
    {blank : EuclideanSpace ℂ (Fin d)} {a₀ : EuclideanSpace ℂ (Fin k)}
    {a : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin k)}
    (hdel : IsDeletingMap U blank a₀ a) (i r s : Fin d) :
    contract12 (stdBasis i) blank (U (symTensor a₀ r s)) =
      (if r = i then (1 / 2 : ℂ) • a (stdBasis s) else 0) +
      (if s = i then (1 / 2 : ℂ) • a (stdBasis r) else 0) := by
  have hblank : ⟪blank, blank⟫_ℂ = 1 := inner_self_eq_one_of_norm hdel.1
  by_cases hrs : r = s
  · subst hrs
    rw [symTensor_self, hdel.2.2 (stdBasis r) (norm_stdBasis r), contract12_tensor3, hblank,
      mul_one]
    by_cases hri : r = i
    · subst hri
      rw [inner_stdBasis_self, one_smul]
      simp only [↓reduceIte, ← add_smul]
      norm_num
    · rw [inner_stdBasis_ne (Ne.symm hri), zero_smul]
      simp [hri]
  · -- `r ≠ s`: use `ψ₊ = (eᵣ + eₛ)/√2` and `ψ₋ = (eᵣ - eₛ)/√2`
    set c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := by
      simp only [c, ne_eq, Complex.ofReal_eq_zero, one_div, inv_eq_zero]
      exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hc2 : c * c = (1 / 2 : ℂ) := by
      simp only [c, ← Complex.ofReal_mul]
      have : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [this]; norm_num
    -- Helper: expansion of `U (tensor3 (c • eᵣ + (σ * c) • eₛ) ... a₀)`
    have hexpand : ∀ (σ : ℂ), (σ = 1 ∨ σ = -1) →
        ‖c • stdBasis r + (σ * c) • stdBasis s‖ = 1 →
        (1 / 2 : ℂ) • tensor3 (stdBasis r) blank (a (stdBasis r)) +
        (1 / 2 : ℂ) • tensor3 (stdBasis s) blank (a (stdBasis s)) +
        σ • U (symTensor a₀ r s) =
        c • tensor3 (stdBasis r) blank (a (c • stdBasis r + (σ * c) • stdBasis s)) +
        (σ * c) • tensor3 (stdBasis s) blank (a (c • stdBasis r + (σ * c) • stdBasis s)) := by
      intro σ hσ hnorm
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
      have hLHS : tensor3 (c • stdBasis r + (σ * c) • stdBasis s)
            (c • stdBasis r + (σ * c) • stdBasis s) a₀ =
          (1 / 2 : ℂ) • tensor3 (stdBasis r) (stdBasis r) a₀ +
          (1 / 2 : ℂ) • tensor3 (stdBasis s) (stdBasis s) a₀ +
          σ • symTensor a₀ r s := by
        rw [tensor3_add_left, tensor3_add_mid, tensor3_add_mid,
          tensor3_smul_left, tensor3_smul_left, tensor3_smul_left, tensor3_smul_left,
          tensor3_smul_mid, tensor3_smul_mid, tensor3_smul_mid, tensor3_smul_mid,
          smul_smul, smul_smul, smul_smul, smul_smul]
        have h1 : c * c = (1 / 2 : ℂ) := hc2
        have h2 : (σ * c) * (σ * c) = (1 / 2 : ℂ) := by
          calc (σ * c) * (σ * c) = (σ * σ) * (c * c) := by ring
            _ = 1 * (1 / 2 : ℂ) := by rw [hσ2, hc2]
            _ = 1 / 2 := one_mul _
        have h3 : c * (σ * c) = σ * (1 / 2 : ℂ) := by
          calc c * (σ * c) = σ * (c * c) := by ring
            _ = σ * (1 / 2 : ℂ) := by rw [hc2]
        have h4 : (σ * c) * c = σ * (1 / 2 : ℂ) := by
          calc (σ * c) * c = σ * (c * c) := by ring
            _ = σ * (1 / 2 : ℂ) := by rw [hc2]
        rw [h1, h2, h3, h4]
        simp only [symTensor, smul_add, smul_smul]
        abel
      have hU := hdel.2.2 (c • stdBasis r + (σ * c) • stdBasis s) hnorm
      rw [hLHS, map_add, map_add, map_smul, map_smul, map_smul,
        hdel.2.2 (stdBasis r) (norm_stdBasis r),
        hdel.2.2 (stdBasis s) (norm_stdBasis s),
        tensor3_add_left, tensor3_smul_left, tensor3_smul_left] at hU
      exact hU
    have hnorm_pos : ‖c • stdBasis r + (1 * c) • stdBasis s‖ = 1 := by
      have h := norm_superpos_pm hrs 1 (Or.inl rfl)
      simpa [c] using h
    have hnorm_neg : ‖c • stdBasis r + ((-1 : ℂ) * c) • stdBasis s‖ = 1 := by
      have h := norm_superpos_pm hrs (-1) (Or.inr rfl)
      have hneg : (((-1 : ℝ) / Real.sqrt 2 : ℝ) : ℂ) = (-1 : ℂ) * c := by
        simp only [c]; push_cast; ring
      rwa [hneg] at h
    have hpos := hexpand 1 (Or.inl rfl) hnorm_pos
    have hneg := hexpand (-1) (Or.inr rfl) hnorm_neg
    -- Apply `contract12 (stdBasis r) blank` and `contract12 (stdBasis s) blank` to `hpos` and `hneg`
    have hproj_r_pos := congrArg (contract12 (stdBasis r) blank) hpos
    have hproj_s_pos := congrArg (contract12 (stdBasis s) blank) hpos
    have hproj_r_neg := congrArg (contract12 (stdBasis r) blank) hneg
    have hproj_s_neg := congrArg (contract12 (stdBasis s) blank) hneg
    simp only [map_add, map_smul, contract12_tensor3, hblank, mul_one,
      inner_stdBasis_self, inner_stdBasis_ne hrs, inner_stdBasis_ne (Ne.symm hrs),
      one_smul, zero_smul, smul_zero, add_zero, zero_add] at hproj_r_pos hproj_s_pos hproj_r_neg hproj_s_neg
    -- From `hproj_r_pos` and `hproj_s_pos` (both equal `c • a ψ₊`):
    -- `(1/2) • a eᵣ + Wᵣ = c • a ψ₊` and `(1/2) • a eₛ + Wₛ = c • a ψ₊`
    -- From `hproj_r_neg` and `hproj_s_neg` (equal `c • a ψ₋` and `-c • a ψ₋`):
    -- `(1/2) • a eᵣ - Wᵣ = c • a ψ₋` and `(1/2) • a eₛ - Wₛ = -c • a ψ₋`
    set Wᵣ := contract12 (stdBasis r) blank (U (symTensor a₀ r s))
    set Wₛ := contract12 (stdBasis s) blank (U (symTensor a₀ r s))
    have h1 : (1 / 2 : ℂ) • a (stdBasis r) + Wᵣ = (1 / 2 : ℂ) • a (stdBasis s) + Wₛ := by
      rw [hproj_r_pos, hproj_s_pos, one_mul]
    have h2 : (1 / 2 : ℂ) • a (stdBasis r) + (-1 : ℂ) • Wᵣ =
        -((1 / 2 : ℂ) • a (stdBasis s) + (-1 : ℂ) • Wₛ) := by
      rw [hproj_r_neg, hproj_s_neg]
      simp only [neg_one_mul, neg_smul, neg_neg]
    have hWᵣ : Wᵣ = (1 / 2 : ℂ) • a (stdBasis s) := by
      have hsub : (2 : ℂ) • Wᵣ = a (stdBasis s) := by
        have : ((1 / 2 : ℂ) • a (stdBasis r) + Wᵣ) -
            ((1 / 2 : ℂ) • a (stdBasis r) + (-1 : ℂ) • Wᵣ) =
            ((1 / 2 : ℂ) • a (stdBasis s) + Wₛ) -
            (-((1 / 2 : ℂ) • a (stdBasis s) + (-1 : ℂ) • Wₛ)) := by rw [h1, h2]
        have hl : ((1 / 2 : ℂ) • a (stdBasis r) + Wᵣ) -
            ((1 / 2 : ℂ) • a (stdBasis r) + (-1 : ℂ) • Wᵣ) = (2 : ℂ) • Wᵣ := by
          simp only [neg_one_smul]; module
        have hr : ((1 / 2 : ℂ) • a (stdBasis s) + Wₛ) -
            (-((1 / 2 : ℂ) • a (stdBasis s) + (-1 : ℂ) • Wₛ)) = a (stdBasis s) := by
          simp only [neg_one_smul]; module
        rw [hl, hr] at this
        exact this
      have := congrArg ((1 / 2 : ℂ) • ·) hsub
      simpa [smul_smul] using this
    have hWₛ : Wₛ = (1 / 2 : ℂ) • a (stdBasis r) := by
      have hadd : (2 : ℂ) • Wₛ = a (stdBasis r) := by
        have : ((1 / 2 : ℂ) • a (stdBasis r) + Wᵣ) +
            ((1 / 2 : ℂ) • a (stdBasis r) + (-1 : ℂ) • Wᵣ) =
            ((1 / 2 : ℂ) • a (stdBasis s) + Wₛ) +
            (-((1 / 2 : ℂ) • a (stdBasis s) + (-1 : ℂ) • Wₛ)) := by rw [h1, h2]
        have hl : ((1 / 2 : ℂ) • a (stdBasis r) + Wᵣ) +
            ((1 / 2 : ℂ) • a (stdBasis r) + (-1 : ℂ) • Wᵣ) = a (stdBasis r) := by
          simp only [neg_one_smul]; module
        have hr : ((1 / 2 : ℂ) • a (stdBasis s) + Wₛ) +
            (-((1 / 2 : ℂ) • a (stdBasis s) + (-1 : ℂ) • Wₛ)) = (2 : ℂ) • Wₛ := by
          simp only [neg_one_smul]; module
        rw [hl, hr] at this
        exact this.symm
      have := congrArg ((1 / 2 : ℂ) • ·) hadd
      simpa [smul_smul] using this
    by_cases hir : r = i
    · subst hir
      simp [Ne.symm hrs, Wᵣ, hWᵣ]
    · by_cases his : s = i
      · subst his
        simp [hrs, Wₛ, hWₛ]
      · -- `i ≠ r` and `i ≠ s`: apply `contract12 (stdBasis i) blank` to `hpos`!
        have hproj_i := congrArg (contract12 (stdBasis i) blank) hpos
        simp only [map_add, map_smul, contract12_tensor3, hblank, mul_one,
          inner_stdBasis_ne (Ne.symm hir), inner_stdBasis_ne (Ne.symm his),
          zero_smul, smul_zero, add_zero, zero_add, one_smul] at hproj_i
        simp [hir, his, hproj_i]

/-- For any deleting map on `ℂᵈ`, the ancilla output on EVERY unit vector `ψ` equals
    `∑ j, ψ j • a (stdBasis j)`. -/
private lemma ancilla_eq_linear_comb {d k : ℕ}
    {U : EuclideanSpace ℂ (Fin d × Fin d × Fin k) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin d × Fin d × Fin k)}
    {blank : EuclideanSpace ℂ (Fin d)} {a₀ : EuclideanSpace ℂ (Fin k)}
    {a : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin k)}
    (hdel : IsDeletingMap U blank a₀ a)
    {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    a ψ = ∑ j : Fin d, ψ j • a (stdBasis j) := by
  -- Pick an index `i` with `ψ i ≠ 0`
  have hex : ∃ i : Fin d, ψ i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ψ = 0 := by ext i; exact hall i
    rw [hzero, norm_zero] at hψ
    norm_num at hψ
  rcases hex with ⟨i, hi⟩
  -- Express `tensor3 ψ ψ a₀ = ∑ r, ∑ s, (ψ r * ψ s) • symTensor a₀ r s`
  have htensor : tensor3 ψ ψ a₀ =
      ∑ r : Fin d, ∑ s : Fin d, (ψ r * ψ s) • symTensor a₀ r s := by
    have hraw : tensor3 ψ ψ a₀ =
        ∑ r : Fin d, ∑ s : Fin d, (ψ r * ψ s) • tensor3 (stdBasis r) (stdBasis s) a₀ := by
      conv_lhs => rw [eq_sum_stdBasis ψ]
      rw [tensor3_sum_left]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [tensor3_sum_mid]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [tensor3_smul_left, tensor3_smul_mid, smul_smul]
    have hswap : ∑ r : Fin d, ∑ s : Fin d, (ψ r * ψ s) • tensor3 (stdBasis s) (stdBasis r) a₀ =
        ∑ r : Fin d, ∑ s : Fin d, (ψ r * ψ s) • tensor3 (stdBasis r) (stdBasis s) a₀ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [mul_comm]
    simp only [symTensor, smul_smul, smul_add, Finset.sum_add_distrib]
    have hfactor : ∀ (f : Fin d → Fin d → EuclideanSpace ℂ (Fin d × Fin d × Fin k)),
        ∑ r : Fin d, ∑ s : Fin d, (ψ r * ψ s * (1 / 2 : ℂ)) • f r s =
        (1 / 2 : ℂ) • ∑ r : Fin d, ∑ s : Fin d, (ψ r * ψ s) • f r s := fun f => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [smul_smul, mul_comm]
    rw [hfactor, hfactor, hswap, ← hraw, ← add_smul]
    norm_num
  -- Apply `contract12 (stdBasis i) blank ∘ U` to `hdel.2.2 ψ hψ`
  have hU := congrArg (contract12 (stdBasis i) blank) (hdel.2.2 ψ hψ)
  rw [contract12_tensor3, inner_stdBasis_left, inner_self_eq_one_of_norm hdel.1, mul_one] at hU
  rw [htensor, map_sum] at hU
  simp only [map_sum, map_smul, contract12_U_symTensor hdel] at hU
  -- Simplify the LHS double sum
  have hLHS : ∑ r : Fin d, ∑ s : Fin d, (ψ r * ψ s) •
      ((if r = i then (1 / 2 : ℂ) • a (stdBasis s) else 0) +
       (if s = i then (1 / 2 : ℂ) • a (stdBasis r) else 0)) =
      ψ i • ∑ j : Fin d, ψ j • a (stdBasis j) := by
    simp only [smul_add, Finset.sum_add_distrib]
    have hS₁ : ∑ r : Fin d, ∑ s : Fin d,
        (ψ r * ψ s) • (if r = i then (1 / 2 : ℂ) • a (stdBasis s) else 0) =
        ∑ s : Fin d, (ψ i * ψ s * (1 / 2 : ℂ)) • a (stdBasis s) := by
      have : ∀ r : Fin d, ∑ s : Fin d,
          (ψ r * ψ s) • (if r = i then (1 / 2 : ℂ) • a (stdBasis s) else 0) =
          if r = i then ∑ s : Fin d, (ψ i * ψ s * (1 / 2 : ℂ)) • a (stdBasis s) else 0 := by
        intro r
        by_cases hr : r = i
        · subst hr; simp [smul_smul]
        · simp [hr]
      simp_rw [this]
      simp
    have hS₂ : ∑ r : Fin d, ∑ s : Fin d,
        (ψ r * ψ s) • (if s = i then (1 / 2 : ℂ) • a (stdBasis r) else 0) =
        ∑ r : Fin d, (ψ i * ψ r * (1 / 2 : ℂ)) • a (stdBasis r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have : ∀ s : Fin d,
          (ψ r * ψ s) • (if s = i then (1 / 2 : ℂ) • a (stdBasis r) else 0) =
          if s = i then (ψ i * ψ r * (1 / 2 : ℂ)) • a (stdBasis r) else 0 := by
        intro s
        by_cases hs : s = i
        · subst hs; simp [smul_smul, mul_comm]
        · simp [hs]
      simp_rw [this]
      simp
    rw [hS₁, hS₂, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul, smul_smul]
    congr 1
    ring
  rw [hLHS] at hU
  exact smul_right_injective _ hi hU.symm

/-- The ancilla states `{a (eᵢ)}` form an orthonormal family in `A`. -/
private lemma orthonormal_ancilla_stdBasis {d k : ℕ}
    {U : EuclideanSpace ℂ (Fin d × Fin d × Fin k) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin d × Fin d × Fin k)}
    {blank : EuclideanSpace ℂ (Fin d)} {a₀ : EuclideanSpace ℂ (Fin k)}
    {a : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin k)}
    (hdel : IsDeletingMap U blank a₀ a) :
    Orthonormal ℂ (fun i : Fin d => a (stdBasis i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    exact inner_self_eq_one_of_norm (norm_ancilla_eq_one hdel (norm_stdBasis i))
  · simp only [hij, ↓reduceIte]
    -- Use `ψ = (eᵢ + eⱼ) / √2` and `φ = eᵢ`
    set c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    set ψ : EuclideanSpace ℂ (Fin d) := c • stdBasis i + c • stdBasis j
    have hψ : ‖ψ‖ = 1 := by
      simpa [ψ, c] using norm_superpos_pm hij 1 (Or.inl rfl)
    have haψ : a ψ = c • a (stdBasis i) + c • a (stdBasis j) := by
      rw [ancilla_eq_linear_comb hdel hψ]
      have hcoord : ∀ r : Fin d, ψ r = (if r = i then c else 0) + (if r = j then c else 0) := by
        intro r
        simp [ψ, stdBasis, EuclideanSpace.single, eq_comm]
      simp_rw [hcoord, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
      simp
    have hinner := U.inner_map_map (tensor3 (stdBasis i) (stdBasis i) a₀) (tensor3 ψ ψ a₀)
    rw [hdel.2.2 (stdBasis i) (norm_stdBasis i), hdel.2.2 ψ hψ,
      inner_tensor3, inner_tensor3,
      inner_self_eq_one_of_norm hdel.1, inner_self_eq_one_of_norm hdel.2.1,
      mul_one, mul_one] at hinner
    have heψ : ⟪stdBasis i, ψ⟫_ℂ = c := by
      rw [inner_stdBasis_left]
      simp [ψ, stdBasis, EuclideanSpace.single, hij]
    rw [heψ, haψ, inner_add_right, inner_smul_right, inner_smul_right,
      inner_self_eq_one_of_norm (norm_ancilla_eq_one hdel (norm_stdBasis i))] at hinner
    have hc_ne : c ≠ 0 := by
      simp only [c, ne_eq, Complex.ofReal_eq_zero, one_div, inv_eq_zero]
      exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hc2_ne : c * c ≠ 0 := mul_ne_zero hc_ne hc_ne
    have hfactor : c * c * (1 + ⟪a (stdBasis i), a (stdBasis j)⟫_ℂ) = c * c * 1 := by
      linear_combination hinner
    have h1 : 1 + ⟪a (stdBasis i), a (stdBasis j)⟫_ℂ = 1 := mul_left_cancel₀ hc2_ne hfactor
    linear_combination h1

/-! ### Main Theorems -/

public section

/-- **No-Deleting Theorem (Isometric Copy in Ancilla)**:
    For any linear isometry `U` deleting an unknown state `|ψ⟩ ∈ ℂᵈ` into an ancilla `ℂᵏ`,
    there exists a linear isometry `V : ℂᵈ →ₗᵢ[ℂ] ℂᵏ` such that `a ψ = V ψ` for every
    unit vector `ψ`. That is, deleting a copy of `|ψ⟩` necessarily moves an isometric copy
    of `|ψ⟩` into the ancilla. -/
theorem ancilla_exists_isometry {d k : ℕ}
    {U : EuclideanSpace ℂ (Fin d × Fin d × Fin k) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin d × Fin d × Fin k)}
    {blank : EuclideanSpace ℂ (Fin d)} {a₀ : EuclideanSpace ℂ (Fin k)}
    {a : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin k)}
    (hdel : IsDeletingMap U blank a₀ a) :
    ∃ V : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k),
      ∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 → a ψ = V ψ := by
  have horth := orthonormal_ancilla_stdBasis hdel
  let L : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin k) :=
    { toFun := fun ψ => ∑ j : Fin d, ψ j • a (stdBasis j)
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hinnerL : ∀ x y : EuclideanSpace ℂ (Fin d), ⟪L x, L y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp horth]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, starRingEnd_apply]
  let V : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k) :=
    L.isometryOfInner hinnerL
  refine ⟨V, fun ψ hψ => ?_⟩
  exact ancilla_eq_linear_comb hdel hψ

/-- **No-Deleting Theorem (Inner Product Preservation)**:
    For any deleting map on `ℂᵈ`, the ancilla outputs preserve all inner products of unit
    vectors: `⟪a ψ, a φ⟫_ℂ = ⟪ψ, φ⟫_ℂ`. -/
theorem ancilla_inner_eq {d k : ℕ}
    {U : EuclideanSpace ℂ (Fin d × Fin d × Fin k) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin d × Fin d × Fin k)}
    {blank : EuclideanSpace ℂ (Fin d)} {a₀ : EuclideanSpace ℂ (Fin k)}
    {a : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin k)}
    (hdel : IsDeletingMap U blank a₀ a)
    {ψ φ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    ⟪a ψ, a φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  obtain ⟨V, hV⟩ := ancilla_exists_isometry hdel
  rw [hV ψ hψ, hV φ hφ, V.inner_map_map]

/-- **No-Deleting Theorem (Ancilla Dimension Bound)**:
    Any deleting map on `ℂᵈ` requires an ancilla of dimension `k ≥ d`. -/
theorem ancilla_dim_ge {d k : ℕ}
    {U : EuclideanSpace ℂ (Fin d × Fin d × Fin k) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin d × Fin d × Fin k)}
    {blank : EuclideanSpace ℂ (Fin d)} {a₀ : EuclideanSpace ℂ (Fin k)}
    {a : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin k)}
    (hdel : IsDeletingMap U blank a₀ a) :
    d ≤ k := by
  have hli := (orthonormal_ancilla_stdBasis hdel).linearIndependent
  have hle := hli.fintype_card_le_finrank
  simpa [finrank_euclideanSpace_fin] using hle

/-- **No-Deleting Theorem (Impossibility with State-Independent Ancilla)**:
    In dimension `d ≥ 2`, there is NO linear isometry `U` on `H ⊗ H ⊗ A` that maps
    `|ψ⟩ ⊗ |ψ⟩ ⊗ |a₀⟩ ↦ |ψ⟩ ⊗ |blank⟩ ⊗ |a₁⟩` for all unit vectors `|ψ⟩` with a
    state-independent ancilla output `|a₁⟩`. -/
theorem no_deleting_constant_ancilla {d k : ℕ} (hd : 2 ≤ d)
    (U : EuclideanSpace ℂ (Fin d × Fin d × Fin k) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin d × Fin d × Fin k))
    (blank : EuclideanSpace ℂ (Fin d))
    (a₀ a₁ : EuclideanSpace ℂ (Fin k)) :
    ¬ IsDeletingMap U blank a₀ (fun _ => a₁) := by
  intro hdel
  let e₀ : Fin d := ⟨0, by omega⟩
  let e₁ : Fin d := ⟨1, by omega⟩
  have hne : e₀ ≠ e₁ := by simp [e₀, e₁]
  have h01 := ancilla_inner_eq hdel (norm_stdBasis e₀) (norm_stdBasis e₁)
  rw [inner_stdBasis_ne hne, inner_self_eq_one_of_norm (norm_ancilla_eq_one hdel (norm_stdBasis e₀))] at h01
  norm_num at h01

/-- **No-Deleting Theorem (Impossibility with Insufficient Ancilla Dimension)**:
    If `k < d`, there is NO linear isometry `U` on `H ⊗ H ⊗ A` that deletes an arbitrary
    unknown state `|ψ⟩ ∈ ℂᵈ` into any (even state-dependent) ancilla `|a_ψ⟩ ∈ ℂᵏ`. -/
theorem no_deleting_of_dim_lt {d k : ℕ} (h : k < d)
    (U : EuclideanSpace ℂ (Fin d × Fin d × Fin k) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin d × Fin d × Fin k))
    (blank : EuclideanSpace ℂ (Fin d))
    (a₀ : EuclideanSpace ℂ (Fin k))
    (a : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin k)) :
    ¬ IsDeletingMap U blank a₀ a := by
  intro hdel
  have hle := ancilla_dim_ge hdel
  omega

end

end NoDeleting
