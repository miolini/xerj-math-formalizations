/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Ring

/-!
# Frobenius Determinant Theorem

This file formalizes Dedekind's group determinant theorem for finite abelian groups and
the Frobenius determinant theorem for general finite groups (Q5505098).

## Main Definitions & Results

* `FrobeniusDeterminant.groupMatrix`: for a finite group `G` and `x : G → ℂ`, the group
  matrix `M g h = x (g * h⁻¹)`.
* `FrobeniusDeterminant.dedekind_determinant`: for a finite abelian group `G`,
  `Matrix.det (groupMatrix x) = ∏ ψ : AddChar (Additive G) ℂ, ∑ g : G, ψ (Additive.ofMul g) * x g`.
* `FrobeniusDeterminant.frobenius_determinant`: for a general finite group `G`, given a
  Wedderburn block decomposition intertwining the left-regular operator `groupMatrix x`
  with `d i` copies of `∑ g : G, x g • ρ i g` for each representation `(ρ i, d i)`,
  `Matrix.det (groupMatrix x) = ∏ i, (Matrix.det (∑ g : G, x g • ρ i g)) ^ (d i)`.
-/

public section

namespace FrobeniusDeterminant

open Matrix

/-- The group matrix of `x : G → ℂ` for a finite group `G`, defined by
`(groupMatrix x) g h = x (g * h⁻¹)`. -/
def groupMatrix {G : Type*} [Group G] (x : G → ℂ) : Matrix G G ℂ :=
  fun g h => x (g * h⁻¹)

section Dedekind

private lemma groupMatrix_mulVec_char {G : Type*} [CommGroup G] [Fintype G]
    (x : G → ℂ) (ψ : AddChar (Additive G) ℂ) :
    (groupMatrix x) *ᵥ (fun g => ψ (Additive.ofMul g)) =
      (∑ k : G, ψ (Additive.ofMul k⁻¹) * x k) • (fun g => ψ (Additive.ofMul g)) := by
  ext g
  simp only [Matrix.mulVec, dotProduct, groupMatrix, Pi.smul_apply, smul_eq_mul]
  let e : G ≃ G :=
    { toFun := fun h => g * h⁻¹
      invFun := fun k => k⁻¹ * g
      left_inv := fun h => by group
      right_inv := fun k => by group }
  rw [← Equiv.sum_comp e.symm]
  change ∑ k : G, x (g * (k⁻¹ * g)⁻¹) * ψ (Additive.ofMul (k⁻¹ * g)) = _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmul : ψ (Additive.ofMul (k⁻¹ * g)) =
      ψ (Additive.ofMul k⁻¹) * ψ (Additive.ofMul g) := by
    change ψ (Additive.ofMul k⁻¹ + Additive.ofMul g) = _
    exact ψ.map_add_eq_mul _ _
  have hinv : g * (k⁻¹ * g)⁻¹ = k := by group
  rw [hinv, hmul]
  ring

/-- **Dedekind's Group Determinant Theorem** (Q5505098):
for any finite abelian group `G` and `x : G → ℂ`,
`Matrix.det (groupMatrix x) = ∏ ψ : AddChar (Additive G) ℂ, ∑ g : G, ψ (Additive.ofMul g) * x g`. -/
theorem dedekind_determinant {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (x : G → ℂ) :
    Matrix.det (groupMatrix x) =
      ∏ ψ : AddChar (Additive G) ℂ, ∑ g : G, ψ (Additive.ofMul g) * x g := by
  let v : AddChar (Additive G) ℂ → (G → ℂ) := fun ψ g => ψ (Additive.ofMul g)
  have hv_lin : LinearIndependent ℂ v := by
    have hli := AddChar.linearIndependent (Additive G) ℂ
    let e : (Additive G → ℂ) ≃ₗ[ℂ] (G → ℂ) :=
      LinearEquiv.funCongrLeft ℂ ℂ Additive.toMul
    have hli' := hli.map' e.toLinearMap e.ker
    convert hli' using 1
    funext ψ g
    rfl
  have hcard : Fintype.card (AddChar (Additive G) ℂ) = Module.finrank ℂ (G → ℂ) := by
    rw [AddChar.card_eq, Fintype.card_additive, Module.finrank_pi]
  let B : Module.Basis (AddChar (Additive G) ℂ) ℂ (G → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hv_lin hcard
  have hB_apply : ∀ ψ : AddChar (Additive G) ℂ, B ψ = v ψ := by
    intro ψ; simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  let T : (G → ℂ) →ₗ[ℂ] (G → ℂ) := Matrix.mulVecLin (groupMatrix x)
  have hdet_eq : Matrix.det (groupMatrix x) = LinearMap.det T :=
    (Matrix.det_mulVecLin (groupMatrix x)).symm
  rw [hdet_eq, ← LinearMap.det_toMatrix B T]
  let eig : AddChar (Additive G) ℂ → ℂ := fun ψ => ∑ k : G, ψ (Additive.ofMul k⁻¹) * x k
  have hmat : LinearMap.toMatrix B B T = Matrix.diagonal eig := by
    ext ψ₁ ψ₂
    rw [LinearMap.toMatrix_apply, hB_apply ψ₂]
    have hmul : T (v ψ₂) = eig ψ₂ • v ψ₂ := by
      have h0 := groupMatrix_mulVec_char x ψ₂
      simpa [T, Matrix.mulVecLin_apply, eig, v] using h0
    rw [hmul, map_smul, ← hB_apply ψ₂, B.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : ψ₁ = ψ₂
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hmat, Matrix.det_diagonal]
  have hinv_bij : Function.Bijective (fun ψ : AddChar (Additive G) ℂ => (-ψ : AddChar (Additive G) ℂ)) :=
    ⟨fun a b h => neg_injective h, fun ψ => ⟨-ψ, neg_neg ψ⟩⟩
  rw [← Fintype.prod_bijective (fun ψ : AddChar (Additive G) ℂ => -ψ) hinv_bij _ _ (fun _ => rfl)]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  have hneg : (-ψ) (Additive.ofMul g⁻¹) = ψ (Additive.ofMul g) := by
    change ψ (-(Additive.ofMul g⁻¹)) = _
    have hg : -(Additive.ofMul g⁻¹) = Additive.ofMul g := by
      rw [ofMul_inv, neg_neg]
    rw [hg]
  rw [hneg]

end Dedekind

section Frobenius

/-- Block-diagonal matrix on `(i : ι) × Fin (d i) × Fin (d i)` applying `M i` to each
column `c : Fin (d i)` independently. -/
def blockRepMatrix {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (M : ∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Matrix ((i : ι) × Fin (d i) × Fin (d i)) ((i : ι) × Fin (d i) × Fin (d i)) ℂ :=
  fun ⟨i₁, r₁, c₁⟩ ⟨i₂, r₂, c₂⟩ =>
    if h : i₁ = i₂ then if c₁ = h ▸ c₂ then M i₁ r₁ (h ▸ r₂) else 0 else 0

private lemma det_blockDiagonal'_aux {α : Type*} [DecidableEq α]
    {m : α → Type*} [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
    (M : ∀ a : α, Matrix (m a) (m a) ℂ) (s : Finset α) :
    Matrix.det (Matrix.blockDiagonal' (fun a : s => M a.1)) = ∏ a ∈ s, Matrix.det (M a) := by
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty (Σ a : (∅ : Finset α), m a.1) :=
      ⟨fun ⟨⟨_, ha⟩, _⟩ => Finset.notMem_empty _ ha⟩
    rw [Matrix.det_isEmpty, Finset.prod_empty]
  | @insert a s ha ih =>
    let e : (Σ x : (insert a s : Finset α), m x.1) ≃ m a ⊕ (Σ x : s, m x.1) :=
      { toFun := fun ⟨⟨x, hx⟩, r⟩ =>
          if hxa : x = a then Sum.inl (hxa ▸ r)
          else Sum.inr ⟨⟨x, (Finset.mem_insert.mp hx).resolve_left hxa⟩, r⟩
        invFun := fun y => match y with
          | Sum.inl r => ⟨⟨a, Finset.mem_insert_self a s⟩, r⟩
          | Sum.inr ⟨⟨x, hx⟩, r⟩ => ⟨⟨x, Finset.mem_insert_of_mem hx⟩, r⟩
        left_inv := fun ⟨⟨x, hx⟩, r⟩ => by
          by_cases hxa : x = a
          · subst hxa; simp
          · simp [hxa]
        right_inv := fun y => match y with
          | Sum.inl r => by simp
          | Sum.inr ⟨⟨x, hx⟩, r⟩ => by
            have hxa : x ≠ a := fun h => ha (h ▸ hx)
            simp [hxa] }
    have hblk : Matrix.blockDiagonal' (fun x : (insert a s : Finset α) => M x.1) =
        Matrix.reindex e.symm e.symm
          (Matrix.fromBlocks (M a) 0 0 (Matrix.blockDiagonal' (fun x : s => M x.1))) := by
      ext ⟨⟨x₁, hx₁⟩, r₁⟩ ⟨⟨x₂, hx₂⟩, r₂⟩
      simp only [Matrix.blockDiagonal'_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      by_cases h1 : x₁ = a <;> by_cases h2 : x₂ = a
      · subst h1; subst h2; simp [e]
      · subst h1
        have hx2s : x₂ ∈ s := (Finset.mem_insert.mp hx₂).resolve_left h2
        have hne : (⟨x₁, hx₁⟩ : (insert x₁ s : Finset α)) ≠ ⟨x₂, hx₂⟩ := fun h =>
          h2 (congrArg Subtype.val h).symm
        simp [e, h2, hne]
      · subst h2
        have hx1s : x₁ ∈ s := (Finset.mem_insert.mp hx₁).resolve_left h1
        have hne : (⟨x₁, hx₁⟩ : (insert x₂ s : Finset α)) ≠ ⟨x₂, hx₂⟩ := fun h =>
          h1 (congrArg Subtype.val h)
        simp [e, h1, hne]
      · have hx1s : x₁ ∈ s := (Finset.mem_insert.mp hx₁).resolve_left h1
        have hx2s : x₂ ∈ s := (Finset.mem_insert.mp hx₂).resolve_left h2
        dsimp only [e]
        rw [Equiv.symm_symm, Equiv.coe_fn_mk]
        rw [dite_eq_right (fun h => absurd h h1), dite_eq_right (fun h => absurd h h2)]
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply]
        by_cases h12 : x₁ = x₂
        · subst h12; simp
        · have hne1 : (⟨x₁, hx₁⟩ : (insert a s : Finset α)) ≠ ⟨x₂, hx₂⟩ := fun h =>
            h12 (congrArg Subtype.val h)
          have hne2 : (⟨x₁, hx1s⟩ : s) ≠ ⟨x₂, hx2s⟩ := fun h =>
            h12 (congrArg Subtype.val h)
          simp [hne1, hne2]
    rw [hblk, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, ih, Finset.prod_insert ha]

lemma det_blockRepMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (M : ∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Matrix.det (blockRepMatrix M) = ∏ i : ι, (Matrix.det (M i)) ^ (d i) := by
  let e : ((i : ι) × Fin (d i) × Fin (d i)) ≃ Σ p : (i : ι) × Fin (d i), Fin (d p.1) :=
    { toFun := fun ⟨i, r, c⟩ => ⟨⟨i, c⟩, r⟩
      invFun := fun ⟨⟨i, c⟩, r⟩ => ⟨i, r, c⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let e2 : (Σ p : (i : ι) × Fin (d i), Fin (d p.1)) ≃
      (Σ p : (Finset.univ : Finset ((i : ι) × Fin (d i))), Fin (d p.1.1)) :=
    { toFun := fun ⟨p, r⟩ => ⟨⟨p, Finset.mem_univ p⟩, r⟩
      invFun := fun ⟨p, r⟩ => ⟨p.1, r⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hcong : blockRepMatrix M = Matrix.reindex (e.trans e2).symm (e.trans e2).symm
      (Matrix.blockDiagonal' (fun p : (Finset.univ : Finset ((i : ι) × Fin (d i))) => M p.1.1)) := by
    ext ⟨i₁, r₁, c₁⟩ ⟨i₂, r₂, c₂⟩
    simp only [blockRepMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, e, e2,
      Matrix.blockDiagonal'_apply]
    by_cases h1 : i₁ = i₂
    · subst h1
      by_cases h2 : c₁ = c₂
      · subst h2; simp; rfl
      · have hne : (⟨⟨i₁, c₁⟩, Finset.mem_univ _⟩ :
            (Finset.univ : Finset ((i : ι) × Fin (d i)))) ≠ ⟨⟨i₁, c₂⟩, Finset.mem_univ _⟩ := by
          intro h; apply h2; exact eq_of_heq (Sigma.ext_iff.mp (congrArg Subtype.val h)).2
        simp [h2, hne]
    · have hne : (⟨⟨i₁, c₁⟩, Finset.mem_univ _⟩ :
          (Finset.univ : Finset ((i : ι) × Fin (d i)))) ≠ ⟨⟨i₂, c₂⟩, Finset.mem_univ _⟩ := by
        intro h; exact h1 (Sigma.ext_iff.mp (congrArg Subtype.val h)).1
      simp [h1, hne]
  rw [hcong, Matrix.det_reindex_self,
    det_blockDiagonal'_aux (fun p : (i : ι) × Fin (d i) => M p.1) Finset.univ, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (Finset.prod_const (M i).det).trans (by rw [Finset.card_fin])

/-- **Frobenius Determinant Theorem** (Q5505098):
for a finite group `G`, if a linear equivalence
`B : (G → ℂ) ≃ₗ[ℂ] ((i : ι) × Fin (d i) × Fin (d i) → ℂ)`
intertwines the left-regular operator `(groupMatrix x).mulVecLin` with `blockRepMatrix (fun i => ∑ g, x g • ρ i g)`
(corresponding to the Wedderburn decomposition `ℂ[G] ≃ ⨁_i V_i^{⊕ d_i}`), then
`Matrix.det (groupMatrix x) = ∏ i : ι, (Matrix.det (∑ g : G, x g • ρ i g)) ^ (d i)`. -/
theorem frobenius_determinant {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (ρ : ∀ i : ι, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (x : G → ℂ)
    (B : (G → ℂ) ≃ₗ[ℂ] ((i : ι) × Fin (d i) × Fin (d i) → ℂ))
    (hB : ∀ v : G → ℂ,
      B ((groupMatrix x).mulVecLin v) =
        (blockRepMatrix (fun i => ∑ g : G, x g • ρ i g)).mulVecLin (B v)) :
    Matrix.det (groupMatrix x) =
      ∏ i : ι, (Matrix.det (∑ g : G, x g • ρ i g)) ^ (d i) := by
  have hinter : (B.toLinearMap ∘ₗ Matrix.mulVecLin (groupMatrix x) ∘ₗ B.symm.toLinearMap) =
      Matrix.mulVecLin (blockRepMatrix (fun i => ∑ g : G, x g • ρ i g)) := by
    apply LinearMap.ext
    intro w
    funext p
    have hw := congr_fun (hB (B.symm w)) p
    simpa using hw
  rw [← Matrix.det_mulVecLin (groupMatrix x),
    ← LinearMap.det_conj (Matrix.mulVecLin (groupMatrix x)) B]
  change LinearMap.det (B.toLinearMap ∘ₗ Matrix.mulVecLin (groupMatrix x) ∘ₗ B.symm.toLinearMap) = _
  rw [hinter, Matrix.det_mulVecLin, det_blockRepMatrix]

end Frobenius

end FrobeniusDeterminant
