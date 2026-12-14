/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Gelfand-Naimark Theorem

This file formalizes the Gelfand-Naimark theorems for C*-algebras:
1. `gelfand_naimark_state_separates`: For every nonzero element `a` of a unital C*-algebra `A`,
   there exists a state `f : A →ₚ[ℂ] ℂ` (`f 1 = 1`) whose GNS representation is nontrivial on `a`.
2. `gelfand_naimark`: Every unital C*-algebra `A` admits an isometric *-representation
   `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` on a complex Hilbert space `H` (via the `ℓ²` direct sum of GNS
   representations over positive linear functionals).
3. `gelfand_naimark_commutative`: Every commutative unital C*-algebra `A` is isometrically
   *-isomorphic to `C(characterSpace ℂ A, ℂ)`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace NNReal ENNReal
open Complex ContinuousLinearMap

universe u

namespace GelfandNaimark

section Helpers

private lemma starAlgHom_norm_le {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  have h_spec : quasispectrum ℂ (φ (star a * a)) ⊆ quasispectrum ℂ (star a * a) :=
    NonUnitalAlgHom.quasispectrum_apply_subset φ (star a * a)
  have h_sr : spectralRadius ℂ (φ (star a * a)) ≤ spectralRadius ℂ (star a * a) := by
    refine iSup₂_le fun z hz => ?_
    exact le_iSup₂_of_le z (h_spec hz) le_rfl
  have h_sa1 : IsSelfAdjoint (star a * a) := IsSelfAdjoint.star_mul_self a
  have h_sa2 : IsSelfAdjoint (φ (star a * a)) := by
    rw [map_mul, map_star]
    exact IsSelfAdjoint.star_mul_self (φ a)
  rw [h_sa1.spectralRadius_eq_nnNorm, h_sa2.spectralRadius_eq_nnNorm] at h_sr
  have h_norm_sq : ‖φ a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    calc ‖φ a‖ ^ 2 = ‖φ a‖ * ‖φ a‖ := sq _
      _ = ‖star (φ a) * φ a‖ := (CStarRing.norm_star_mul_self).symm
      _ = ‖φ (star a * a)‖ := by rw [map_mul, map_star]
      _ ≤ ‖star a * a‖ := by exact_mod_cast h_sr
      _ = ‖a‖ * ‖a‖ := CStarRing.norm_star_mul_self
      _ = ‖a‖ ^ 2 := (sq _).symm
  nlinarith [norm_nonneg (φ a), norm_nonneg a]

private lemma exists_positiveLinearMap_ne_zero {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {b : A} (hb : b ≠ 0) (hb_sa : IsSelfAdjoint b) :
    ∃ f : A →ₚ[ℂ] ℂ, f 1 = 1 ∧ f b ≠ 0 := by
  have : Nontrivial A := ⟨⟨b, 0, hb⟩⟩
  have : IsStarNormal b := hb_sa.isStarNormal
  let E := StarAlgebra.elemental ℂ b
  let bE : E := ⟨b, StarAlgebra.elemental.self_mem ℂ b⟩
  have hbE_ne : bE ≠ 0 := fun h => hb (congrArg Subtype.val h)
  let g := gelfandStarTransform E bE
  have hg_ne : g ≠ 0 := by
    intro h
    have hnorm : ‖g‖ = ‖bE‖ := (gelfandTransform_isometry E).norm_map_of_map_zero (map_zero _) bE
    rw [h, norm_zero] at hnorm
    exact hbE_ne (norm_eq_zero.mp hnorm.symm)
  have h_exists_phi : ∃ φ : WeakDual.characterSpace ℂ E, g φ ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hg_ne
    ext φ
    exact h_all φ
  obtain ⟨φ, hφ_ne⟩ := h_exists_phi
  let φ_clm : E →L[ℂ] ℂ := (φ : WeakDual ℂ E)
  have hφ_norm : ‖φ_clm‖ ≤ 1 := WeakDual.CharacterSpace.norm_toStrongDual_le_one φ
  have hφ_one : φ_clm 1 = 1 := map_one φ
  have hφ_b : φ_clm bE ≠ 0 := hφ_ne
  obtain ⟨f₀, hf₀_ext, hf₀_norm⟩ := exists_extension_norm_eq E.toSubmodule φ_clm
  have hf₀_one : f₀ 1 = 1 := by
    have h1 : (1 : A) = ((⟨(1 : E), (1 : E).2⟩ : E.toSubmodule) : A) := rfl
    rw [h1]
    exact (hf₀_ext ⟨(1 : E), (1 : E).2⟩).trans hφ_one
  have hf₀_b : f₀ b ≠ 0 := by
    have hb_eq : b = (bE : A) := rfl
    rw [hb_eq, hf₀_ext bE]
    exact hφ_b
  have hf₀_norm_eq : (‖f₀‖ : ℂ) = f₀ 1 := by
    have h_le1 : ‖f₀‖ ≤ 1 := hf₀_norm.symm ▸ hφ_norm
    have h_ge1 : 1 ≤ ‖f₀‖ := by
      have h1 : (1 : ℝ) = ‖f₀ 1‖ := by rw [hf₀_one, norm_one]
      have h2 : ‖f₀ 1‖ ≤ ‖f₀‖ * ‖(1 : A)‖ := f₀.le_opNorm 1
      rw [norm_one, mul_one] at h2
      linarith
    have h_eq1 : ‖f₀‖ = 1 := le_antisymm h_le1 h_ge1
    rw [h_eq1, hf₀_one, Complex.ofReal_one]
  have hf₀_mono : Monotone f₀ := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr hf₀_norm_eq
  refine ⟨{ toLinearMap := f₀.toLinearMap, monotone' := hf₀_mono }, hf₀_one, hf₀_b⟩

private lemma gnsStarAlgHom_ne_zero_of_map_star_mul_self_ne_zero {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : A →ₚ[ℂ] ℂ) {a : A} (hfa : f (star a * a) ≠ 0) :
    f.gnsStarAlgHom a ≠ 0 := by
  intro h_zero
  have h_app : f.gnsStarAlgHom a (f.toPreGNS 1) = 0 := by simp [h_zero]
  have h_norm_sq : ((‖(f.gnsStarAlgHom a (f.toPreGNS 1) : f.GNS)‖ ^ 2 : ℝ) : ℂ) = f (star a * a) := by
    change ((‖(f.gnsNonUnitalStarAlgHom a (f.toPreGNS 1) : f.GNS)‖ ^ 2 : ℝ) : ℂ) = _
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
    change ((‖(f.toPreGNS (a * 1) : f.GNS)‖ ^ 2 : ℝ) : ℂ) = _
    rw [mul_one, UniformSpace.Completion.norm_coe]
    simpa using PositiveLinearMap.preGNS_norm_sq f (f.toPreGNS a)
  rw [h_app, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero] at h_norm_sq
  exact hfa h_norm_sq.symm

end Helpers

/-- **State Separation (GNS)**:
For every nonzero element `a` of a unital C*-algebra `A`, there exists a state `f : A →ₚ[ℂ] ℂ`
(`f 1 = 1`) whose GNS representation `f.gnsStarAlgHom` does not annihilate `a`. -/
theorem gelfand_naimark_state_separates {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : a ≠ 0) :
    ∃ f : A →ₚ[ℂ] ℂ, f 1 = 1 ∧ f.gnsStarAlgHom a ≠ 0 := by
  have h_sa_ne : star a * a ≠ 0 := by
    intro h
    have hnorm : ‖star a * a‖ = 0 := by rw [h, norm_zero]
    rw [CStarRing.norm_star_mul_self, mul_self_eq_zero] at hnorm
    exact ha (norm_eq_zero.mp hnorm)
  obtain ⟨f, hf1, hfb⟩ := exists_positiveLinearMap_ne_zero h_sa_ne (IsSelfAdjoint.star_mul_self a)
  exact ⟨f, hf1, gnsStarAlgHom_ne_zero_of_map_star_mul_self_ne_zero f hfb⟩

section UniversalRep

private lemma gnsMemLp {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) (ξ : lp (fun f : A →ₚ[ℂ] ℂ => f.GNS) 2) :
    Memℓp (fun f : A →ₚ[ℂ] ℂ => f.gnsStarAlgHom a (ξ f)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have h_xi := lp.memℓp ξ
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h_xi
  have h_bound : ∀ f : A →ₚ[ℂ] ℂ,
      ‖f.gnsStarAlgHom a (ξ f)‖ ^ (2 : ENNReal).toReal ≤
        ‖a‖ ^ (2 : ENNReal).toReal * ‖ξ f‖ ^ (2 : ENNReal).toReal := by
    intro f
    have h1 : ‖f.gnsStarAlgHom a (ξ f)‖ ≤ ‖a‖ * ‖ξ f‖ := by
      calc ‖f.gnsStarAlgHom a (ξ f)‖ ≤ ‖f.gnsStarAlgHom a‖ * ‖ξ f‖ :=
            (f.gnsStarAlgHom a).le_opNorm (ξ f)
        _ ≤ ‖a‖ * ‖ξ f‖ := by gcongr; exact starAlgHom_norm_le (f.gnsStarAlgHom) a
    have h2 : ‖f.gnsStarAlgHom a (ξ f)‖ ^ (2 : ℕ) ≤ (‖a‖ * ‖ξ f‖) ^ (2 : ℕ) := by
      gcongr
    simpa [mul_pow] using h2
  exact Summable.of_nonneg_of_le (fun f => by positivity) h_bound (h_xi.mul_left _)

private noncomputable def universalOp {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (a : A) :
    lp (fun f : A →ₚ[ℂ] ℂ => f.GNS) 2 →L[ℂ] lp (fun f : A →ₚ[ℂ] ℂ => f.GNS) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ξ => ⟨fun f => f.gnsStarAlgHom a (ξ f), gnsMemLp a ξ⟩
      map_add' := fun ξ η => by
        ext f
        change f.gnsStarAlgHom a (ξ f + η f) = f.gnsStarAlgHom a (ξ f) + f.gnsStarAlgHom a (η f)
        exact map_add (f.gnsStarAlgHom a) (ξ f) (η f)
      map_smul' := fun c ξ => by
        ext f
        change f.gnsStarAlgHom a (c • ξ f) = c • f.gnsStarAlgHom a (ξ f)
        exact map_smul (f.gnsStarAlgHom a) c (ξ f) }
    ‖a‖
    (fun ξ => by
      have h_xi := lp.memℓp ξ
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h_xi
      let η : lp (fun f : A →ₚ[ℂ] ℂ => f.GNS) 2 :=
        ⟨fun f => f.gnsStarAlgHom a (ξ f), gnsMemLp a ξ⟩
      change ‖η‖ ≤ ‖a‖ * ‖ξ‖
      have h_sq : ‖η‖ ^ 2 ≤ (‖a‖ * ‖ξ‖) ^ 2 := by
        have h_η_sum : ‖η‖ ^ (2 : ENNReal).toReal = ∑' f, ‖η f‖ ^ (2 : ENNReal).toReal :=
          lp.norm_rpow_eq_tsum (by norm_num) η
        have h_ξ_sum : ‖ξ‖ ^ (2 : ENNReal).toReal = ∑' f, ‖ξ f‖ ^ (2 : ENNReal).toReal :=
          lp.norm_rpow_eq_tsum (by norm_num) ξ
        have h_le_pt : ∀ f : A →ₚ[ℂ] ℂ,
            ‖η f‖ ^ (2 : ENNReal).toReal ≤ ‖a‖ ^ 2 * ‖ξ f‖ ^ (2 : ENNReal).toReal := by
          intro f
          have h1 : ‖f.gnsStarAlgHom a (ξ f)‖ ≤ ‖a‖ * ‖ξ f‖ :=
            ((f.gnsStarAlgHom a).le_opNorm (ξ f)).trans
              (mul_le_mul_of_nonneg_right (starAlgHom_norm_le _ a) (norm_nonneg _))
          have h2 : ‖f.gnsStarAlgHom a (ξ f)‖ ^ (2 : ℕ) ≤ (‖a‖ * ‖ξ f‖) ^ (2 : ℕ) := by gcongr
          simpa [η, mul_pow] using h2
        have h_sum_le : ∑' f, ‖η f‖ ^ (2 : ENNReal).toReal ≤
            ∑' f, ‖a‖ ^ 2 * ‖ξ f‖ ^ (2 : ENNReal).toReal :=
          Summable.tsum_le_tsum h_le_pt (by
            have h_m := lp.memℓp η
            rwa [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h_m)
            (h_xi.mul_left _)
        rw [tsum_mul_left, ← h_η_sum, ← h_ξ_sum] at h_sum_le
        simpa [mul_pow] using h_sum_le
      nlinarith [norm_nonneg η, mul_nonneg (norm_nonneg a) (norm_nonneg ξ)])

private noncomputable def universalRep (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] :
    A →⋆ₐ[ℂ] (lp (fun f : A →ₚ[ℂ] ℂ => f.GNS) 2 →L[ℂ] lp (fun f : A →ₚ[ℂ] ℂ => f.GNS) 2) where
  toFun := universalOp
  map_one' := by
    ext ξ f
    change (f.gnsStarAlgHom 1) (ξ f) = ξ f
    rw [map_one]
    rfl
  map_mul' a b := by
    ext ξ f
    change (f.gnsStarAlgHom (a * b)) (ξ f) = (f.gnsStarAlgHom a) ((f.gnsStarAlgHom b) (ξ f))
    simp [map_mul]
  map_zero' := by
    ext ξ f
    change (f.gnsStarAlgHom 0) (ξ f) = 0
    simp
  map_add' a b := by
    ext ξ f
    change (f.gnsStarAlgHom (a + b)) (ξ f) = (f.gnsStarAlgHom a) (ξ f) + (f.gnsStarAlgHom b) (ξ f)
    simp [map_add]
  map_smul' c a := by
    ext ξ f
    change (f.gnsStarAlgHom (c • a)) (ξ f) = c • (f.gnsStarAlgHom a) (ξ f)
    simp [map_smul]
  commutes' c := by
    ext ξ f
    dsimp [universalOp]
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    rfl
  map_star' a := by
    refine (ContinuousLinearMap.eq_adjoint_iff (universalOp (star a)) (universalOp a)).mpr ?_
    intro ξ η
    simp only [lp.inner_eq_tsum]
    refine tsum_congr fun f => ?_
    simp only [universalOp, LinearMap.mkContinuous_apply]
    change ⟪f.gnsStarAlgHom (star a) (ξ f), η f⟫_ℂ = ⟪ξ f, f.gnsStarAlgHom a (η f)⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_left (f.gnsStarAlgHom a) (η f) (ξ f)

end UniversalRep

/-- **Noncommutative Gelfand-Naimark Theorem**:
Every unital C*-algebra `A` admits an isometric *-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)`
on a complex Hilbert space `H`. -/
theorem gelfand_naimark (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), Isometry π := by
  refine ⟨lp (fun f : A →ₚ[ℂ] ℂ => f.GNS) 2, inferInstance, inferInstance, inferInstance,
    universalRep A, ?_⟩
  have h_inj : Function.Injective (universalRep A) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha_ne
    obtain ⟨f, _, hf_ne⟩ := gelfand_naimark_state_separates ha_ne
    have h_exists_v : ∃ v : f.GNS, f.gnsStarAlgHom a v ≠ 0 := by
      by_contra h_all
      push Not at h_all
      apply hf_ne
      ext v
      exact h_all v
    obtain ⟨v, hv⟩ := h_exists_v
    classical
    let ξ : lp (fun g : A →ₚ[ℂ] ℂ => g.GNS) 2 := lp.single 2 f v
    have h_zero : universalRep A a ξ f = 0 := by
      have h_eq : universalRep A a ξ = 0 := by rw [ha]; rfl
      rw [h_eq]
      rfl
    have h_val : universalRep A a ξ f = f.gnsStarAlgHom a v := by
      change (f.gnsStarAlgHom a) (lp.single 2 f v f) = f.gnsStarAlgHom a v
      rw [lp.coeFn_single, Pi.single_eq_same]
    rw [h_val] at h_zero
    exact hv h_zero
  exact AddMonoidHomClass.isometry_of_norm (universalRep A)
    (NonUnitalStarAlgHom.norm_map (universalRep A) h_inj)

/-- **Commutative Gelfand-Naimark Theorem**:
Every commutative unital C*-algebra `A` is isometrically *-isomorphic to the algebra of
continuous complex-valued functions `C(characterSpace ℂ A, ℂ)` on its character space. -/
theorem gelfand_naimark_commutative (A : Type*) [CommCStarAlgebra A] :
    ∃ e : A ≃⋆ₐ[ℂ] C(WeakDual.characterSpace ℂ A, ℂ), Isometry e :=
  ⟨gelfandStarTransform A, gelfandTransform_isometry A⟩

end GelfandNaimark
