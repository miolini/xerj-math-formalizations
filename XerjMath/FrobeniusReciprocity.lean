/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Induced

/-!
# Frobenius Reciprocity Theorem

This file formalizes the Frobenius reciprocity theorem for finite groups in both its
character-theoretic and representation-theoretic forms:

1. **Class-function inner product and induction/restriction**:
   - `charInner`: The normalized inner product `⟨χ₁, χ₂⟩_G = |G|⁻¹ ∑_{g ∈ G} χ₁(g) χ₂(g⁻¹)`.
   - `indClassFunction`: The induced class function `Ind_H^G χ` for `H ≤ G`.
   - `resClassFunction`: The restricted class function `Res_H^G ψ` for `H ≤ G`.
   - `frobenius_reciprocity_classFunction`: For any `χ : H → k` and any class function
     `ψ : G → k`, `⟨Ind_H^G χ, ψ⟩_G = ⟨χ, Res_H^G ψ⟩_H`.
2. **Character and representation-theoretic adjunction**:
   - `frobenius_reciprocity_character`: Specialization to `FDRep` characters.
   - `frobenius_reciprocity_hom`: `k`-linear equivalence
     `Hom_G(Ind_H^G V, W) ≃ₗ[k] Hom_H(V, Res_H^G W)` for `H ≤ G`.
   - `frobenius_reciprocity_finrank`: Equality of intertwining `finrank`s.
-/

@[expose] public section

namespace FrobeniusReciprocity

section ClassFunction

open Classical

/-- The normalized inner product of two functions `χ₁, χ₂ : G → k` on a finite group `G`:
`⟨χ₁, χ₂⟩_G = |G|⁻¹ * ∑ g : G, χ₁ g * χ₂ g⁻¹`. -/
noncomputable def charInner (G : Type*) [Group G] [Fintype G] {k : Type*} [Field k]
    (χ₁ χ₂ : G → k) : k :=
  (Fintype.card G : k)⁻¹ * ∑ g : G, χ₁ g * χ₂ g⁻¹

/-- A function `ψ : G → k` is a class function if it is invariant under conjugation. -/
def IsClassFunction (G : Type*) [Group G] {k : Type*} (ψ : G → k) : Prop :=
  ∀ x g : G, ψ (g * x * g⁻¹) = ψ x

/-- The induced class function `Ind_H^G χ : G → k` from a subgroup `H ≤ G` of a finite group `G`:
`(Ind_H^G χ)(g) = |H|⁻¹ * ∑ x ∈ G, (if x⁻¹ * g * x ∈ H then χ(x⁻¹ * g * x) else 0)`. -/
noncomputable def indClassFunction {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    {k : Type*} [Field k] (χ : H → k) (g : G) : k :=
  (Fintype.card H : k)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then χ ⟨x⁻¹ * g * x, h⟩ else 0

/-- The restricted class function `Res_H^G ψ : H → k` from `G` to a subgroup `H ≤ G`. -/
def resClassFunction {G : Type*} [Group G] (H : Subgroup G) {k : Type*} (ψ : G → k) (h : H) : k :=
  ψ h

lemma isClassFunction_indClassFunction {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    {k : Type*} [Field k] (χ : H → k) :
    IsClassFunction G (indClassFunction H χ) := by
  intro g y
  dsimp [indClassFunction]
  congr 1
  refine Fintype.sum_equiv
    ({ toFun := fun x => y⁻¹ * x
       invFun := fun x => y * x
       left_inv := fun x => by simp
       right_inv := fun x => by simp } : G ≃ G)
    (fun x => if h : x⁻¹ * (y * g * y⁻¹) * x ∈ H then χ ⟨x⁻¹ * (y * g * y⁻¹) * x, h⟩ else 0)
    (fun x => if h : x⁻¹ * g * x ∈ H then χ ⟨x⁻¹ * g * x, h⟩ else 0)
    fun x => ?_
  dsimp
  have hconj : (y⁻¹ * x)⁻¹ * g * (y⁻¹ * x) = x⁻¹ * (y * g * y⁻¹) * x := by
    simp [mul_assoc]
  by_cases h1 : x⁻¹ * (y * g * y⁻¹) * x ∈ H
  · have h2 : (y⁻¹ * x)⁻¹ * g * (y⁻¹ * x) ∈ H := hconj ▸ h1
    split_ifs
    exact congrArg χ (Subtype.ext hconj.symm)
  · have h2 : (y⁻¹ * x)⁻¹ * g * (y⁻¹ * x) ∉ H := hconj ▸ h1
    split_ifs
    rfl

lemma isClassFunction_resClassFunction {G : Type*} [Group G] (H : Subgroup G)
    {k : Type*} {ψ : G → k} (hψ : IsClassFunction G ψ) :
    IsClassFunction H (resClassFunction H ψ) := by
  intro x h
  exact hψ x h

lemma isClassFunction_inv {G : Type*} [Group G] {k : Type*} {ψ : G → k}
    (hψ : IsClassFunction G ψ) (x g : G) :
    ψ (g⁻¹ * x⁻¹ * g) = ψ x⁻¹ := by
  simpa using hψ x⁻¹ g⁻¹

/-- **Frobenius reciprocity for class functions**:
For a subgroup `H ≤ G` of a finite group `G` (with `(|G| : k) ≠ 0`), any function `χ : H → k`,
and any class function `ψ : G → k`,
`⟨Ind_H^G χ, ψ⟩_G = ⟨χ, Res_H^G ψ⟩_H`. -/
theorem frobenius_reciprocity_classFunction {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) {k : Type*} [Field k] [NeZero (Fintype.card G : k)]
    (χ : H → k) {ψ : G → k} (hψ : IsClassFunction G ψ) :
    charInner G (indClassFunction H χ) ψ = charInner H χ (resClassFunction H ψ) := by
  dsimp [charInner, indClassFunction, resClassFunction]
  have hG_ne : (Fintype.card G : k) ≠ 0 := NeZero.ne _
  calc (Fintype.card G : k)⁻¹ *
        ∑ g : G, ((Fintype.card H : k)⁻¹ *
          ∑ x : G, if h : x⁻¹ * g * x ∈ H then χ ⟨x⁻¹ * g * x, h⟩ else 0) * ψ g⁻¹
      = (Fintype.card G : k)⁻¹ * (Fintype.card H : k)⁻¹ *
          ∑ x : G, ∑ g : G,
            (if h : x⁻¹ * g * x ∈ H then χ ⟨x⁻¹ * g * x, h⟩ * ψ g⁻¹ else 0) := by
          rw [mul_assoc]
          congr 1
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ => ?_
          split_ifs <;> simp
    _ = (Fintype.card G : k)⁻¹ * (Fintype.card H : k)⁻¹ *
          ∑ x : G, ∑ y : G,
            (if h : y ∈ H then χ ⟨y, h⟩ * ψ y⁻¹ else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          refine Fintype.sum_equiv
            ({ toFun := fun g => x⁻¹ * g * x
               invFun := fun y => x * y * x⁻¹
               left_inv := fun g => by simp [mul_assoc]
               right_inv := fun y => by simp [mul_assoc] } : G ≃ G)
            (fun g => if h : x⁻¹ * g * x ∈ H then χ ⟨x⁻¹ * g * x, h⟩ * ψ g⁻¹ else 0)
            (fun y => if h : y ∈ H then χ ⟨y, h⟩ * ψ y⁻¹ else 0)
            fun g => ?_
          dsimp
          split_ifs with h
          · congr 1
            have hinv : (x⁻¹ * g * x)⁻¹ = x⁻¹ * g⁻¹ * x := by simp [mul_assoc]
            rw [hinv, isClassFunction_inv hψ g x]
          · rfl
    _ = (Fintype.card G : k)⁻¹ * (Fintype.card H : k)⁻¹ *
          ((Fintype.card G : k) * ∑ h : H, χ h * ψ (h⁻¹ : H)) := by
          congr 2
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          congr 1
          rw [← Fintype.sum_subtype_add_sum_subtype (p := (· ∈ H))
            (fun y => if h : y ∈ H then χ ⟨y, h⟩ * ψ y⁻¹ else 0)]
          have h1 : (∑ h : H, if h' : (h : G) ∈ H then χ ⟨(h : G), h'⟩ * ψ (h : G)⁻¹ else 0) =
              ∑ h : H, χ h * ψ (h⁻¹ : H) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            split_ifs with h'
            · rfl
            · exact absurd h.2 h'
          have h2 : (∑ h : {y : G // y ∉ H}, if h' : (h : G) ∈ H then χ ⟨(h : G), h'⟩ * ψ (h : G)⁻¹ else 0) = 0 := by
            refine Finset.sum_eq_zero fun h _ => ?_
            split_ifs with h'
            · exact absurd h' h.2
            · rfl
          rw [h1, h2, add_zero]
    _ = (Fintype.card H : k)⁻¹ * ∑ h : H, χ h * ψ (h⁻¹ : H) := by
          rw [mul_left_comm, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hG_ne, one_mul]

end ClassFunction

section Representation

open Classical

/-- **Frobenius reciprocity for characters of finite-dimensional representations**:
For `V : FDRep k H` and `W : FDRep k G`, `⟨Ind_H^G χ_V, χ_W⟩_G = ⟨χ_V, Res_H^G χ_W⟩_H`. -/
theorem frobenius_reciprocity_character {k : Type*} [Field k]
    {G : Type*} [Group G] [Fintype G] [NeZero (Fintype.card G : k)]
    (H : Subgroup G) (V : FDRep k H) (W : FDRep k G) :
    charInner G (indClassFunction H V.character) W.character =
      charInner H V.character (resClassFunction H W.character) :=
  frobenius_reciprocity_classFunction H V.character (fun x g => W.char_conj x g)

/-- **Representation-theoretic Frobenius reciprocity**:
For a subgroup `H ≤ G`, `V : Rep k H`, and `W : Rep k G`, there is a natural `k`-linear
equivalence `Hom_G(Ind_H^G V, W) ≃ₗ[k] Hom_H(V, Res_H^G W)`. -/
noncomputable def frobenius_reciprocity_hom {k : Type*} [CommRing k]
    {G : Type*} [Group G] (H : Subgroup G)
    (V : Rep k H) (W : Rep k G) :
    (Rep.ind H.subtype V ⟶ W) ≃ₗ[k] (V ⟶ Rep.res H.subtype W) :=
  Rep.indResHomEquiv H.subtype V W

/-- **Equality of intertwining dimensions** from Frobenius reciprocity:
`finrank k (Hom_G(Ind_H^G V, W)) = finrank k (Hom_H(V, Res_H^G W))`. -/
theorem frobenius_reciprocity_finrank {k : Type*} [Field k]
    {G : Type*} [Group G] (H : Subgroup G)
    (V : Rep k H) (W : Rep k G) :
    Module.finrank k (Rep.ind H.subtype V ⟶ W) =
      Module.finrank k (V ⟶ Rep.res H.subtype W) :=
  (frobenius_reciprocity_hom H V W).finrank_eq

end Representation

end FrobeniusReciprocity
