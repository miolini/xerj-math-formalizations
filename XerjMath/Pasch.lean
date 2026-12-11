/-
Pasch's theorem (1882): if a line (or hyperplane) in a real affine/vector space does not pass
through any vertex of a triangle `ABC` and intersects the open side `AB`, then it intersects
exclusively one of the other two open sides `BC` or `CA`.
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Pasch

private lemma exists_mem_openSegment_affineMap_eq_iff
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ψ : V →ᵃ[ℝ] ℝ) (c : ℝ) {u v : V} (hu : ψ u ≠ c) (_hv : ψ v ≠ c) :
    (∃ x ∈ openSegment ℝ u v, ψ x = c) ↔ (ψ u - c) * (ψ v - c) < 0 := by
  constructor
  · rintro ⟨x, hx, hxc⟩
    rw [openSegment_eq_image_lineMap] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    have hval : ψ (AffineMap.lineMap u v t) = (1 - t) * ψ u + t * ψ v := by
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      simp [smul_eq_mul]
    rw [hval] at hxc
    have hsum : (1 - t) * (ψ u - c) + t * (ψ v - c) = 0 := by linarith
    have hsub : t * (ψ v - c) = -((1 - t) * (ψ u - c)) := by linarith
    have hprod : (1 - t) * t * ((ψ u - c) * (ψ v - c)) =
        -((1 - t) * (ψ u - c)) ^ 2 := by
      calc (1 - t) * t * ((ψ u - c) * (ψ v - c))
          = ((1 - t) * (ψ u - c)) * (t * (ψ v - c)) := by ring
        _ = -((1 - t) * (ψ u - c)) ^ 2 := by rw [hsub]; ring
    have hpos : 0 < (1 - t) * t := mul_pos (by linarith) ht0
    have hne : (1 - t) * (ψ u - c) ≠ 0 := mul_ne_zero (by linarith) (sub_ne_zero.mpr hu)
    have hsq : 0 < ((1 - t) * (ψ u - c)) ^ 2 := sq_pos_of_ne_zero hne
    nlinarith
  · intro hlt
    set α : ℝ := ψ u - c
    set β : ℝ := ψ v - c
    have hd : α - β ≠ 0 := by
      intro h
      have hαβ : α = β := sub_eq_zero.mp h
      rw [hαβ] at hlt
      nlinarith [sq_nonneg β]
    let t : ℝ := α / (α - β)
    have ht0 : 0 < t := by
      dsimp only [t]
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hu) with hα | hα
      · have hβ : 0 < β := by nlinarith
        exact div_pos_of_neg_of_neg hα (by linarith)
      · have hβ : β < 0 := by nlinarith
        exact div_pos hα (by linarith)
    have ht1 : t < 1 := by
      dsimp only [t]
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hu) with hα | hα
      · have hβ : 0 < β := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]; linarith
      · have hβ : β < 0 := by nlinarith
        rw [div_lt_one (by linarith)]; linarith
    refine ⟨AffineMap.lineMap u v t, ?_, ?_⟩
    · rw [openSegment_eq_image_lineMap]
      exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    · rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      simp only [smul_eq_mul]
      dsimp only [t, α, β] at hd ⊢
      field_simp [hd]
      ring

/-- **Pasch's theorem (general affine hyperplane form)**: in any real vector space `V`,
if an affine hyperplane `{x | ψ x = c}` avoids the vertices `A, B, C` and meets `openSegment ℝ A B`,
then it meets `openSegment ℝ B C` or `openSegment ℝ C A`, and not both. -/
theorem pasch_affineMap
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ψ : V →ᵃ[ℝ] ℝ) (c : ℝ) {A B C : V}
    (hA : ψ A ≠ c) (hB : ψ B ≠ c) (hC : ψ C ≠ c)
    (hAB : (openSegment ℝ A B ∩ {x : V | ψ x = c}).Nonempty) :
    ((openSegment ℝ B C ∩ {x : V | ψ x = c}).Nonempty ∧
      ¬ (openSegment ℝ C A ∩ {x : V | ψ x = c}).Nonempty) ∨
    ((openSegment ℝ C A ∩ {x : V | ψ x = c}).Nonempty ∧
      ¬ (openSegment ℝ B C ∩ {x : V | ψ x = c}).Nonempty) := by
  have hAB' : (ψ A - c) * (ψ B - c) < 0 :=
    (exists_mem_openSegment_affineMap_eq_iff ψ c hA hB).mp hAB
  have hBC_iff : (openSegment ℝ B C ∩ {x : V | ψ x = c}).Nonempty ↔
      (ψ B - c) * (ψ C - c) < 0 :=
    exists_mem_openSegment_affineMap_eq_iff ψ c hB hC
  have hCA_iff : (openSegment ℝ C A ∩ {x : V | ψ x = c}).Nonempty ↔
      (ψ C - c) * (ψ A - c) < 0 :=
    exists_mem_openSegment_affineMap_eq_iff ψ c hC hA
  rw [hBC_iff, hCA_iff]
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hA) with hα | hα <;>
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hC) with hγ | hγ
  · have hβ : 0 < ψ B - c := by nlinarith
    exact Or.inl ⟨by nlinarith, by nlinarith⟩
  · have hβ : 0 < ψ B - c := by nlinarith
    exact Or.inr ⟨by nlinarith, by nlinarith⟩
  · have hβ : ψ B - c < 0 := by nlinarith
    exact Or.inr ⟨by nlinarith, by nlinarith⟩
  · have hβ : ψ B - c < 0 := by nlinarith
    exact Or.inl ⟨by nlinarith, by nlinarith⟩

/-- **Pasch's theorem (linear hyperplane form)**: in any real vector space `V`, if a hyperplane
`{x | φ x = c}` avoids `A, B, C` and meets `openSegment ℝ A B`, then it meets `openSegment ℝ B C`
or `openSegment ℝ C A`, and not both. -/
theorem pasch_hyperplane
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V →ₗ[ℝ] ℝ) (c : ℝ) {A B C : V}
    (hA : φ A ≠ c) (hB : φ B ≠ c) (hC : φ C ≠ c)
    (hAB : (openSegment ℝ A B ∩ {x : V | φ x = c}).Nonempty) :
    ((openSegment ℝ B C ∩ {x : V | φ x = c}).Nonempty ∧
      ¬ (openSegment ℝ C A ∩ {x : V | φ x = c}).Nonempty) ∨
    ((openSegment ℝ C A ∩ {x : V | φ x = c}).Nonempty ∧
      ¬ (openSegment ℝ B C ∩ {x : V | φ x = c}).Nonempty) :=
  pasch_affineMap φ.toAffineMap c hA hB hC hAB

private def lineFunctionalFin2 (P Q : Fin 2 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (Q 1 - P 1) * x 0 - (Q 0 - P 0) * x 1
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma mem_affineSpan_pair_fin2_iff {P Q x : Fin 2 → ℝ} (hPQ : P ≠ Q) :
    x ∈ affineSpan ℝ ({P, Q} : Set (Fin 2 → ℝ)) ↔
      lineFunctionalFin2 P Q x = lineFunctionalFin2 P Q P := by
  let φ := lineFunctionalFin2 P Q
  constructor
  · intro hx
    have hsub : affineSpan ℝ ({P, Q} : Set (Fin 2 → ℝ)) ≤
        AffineSubspace.mk' P (LinearMap.ker φ) := by
      rw [affineSpan_le]
      rintro y (hy | hy)
      · rw [hy]; exact AffineSubspace.self_mem_mk' P _
      · rw [Set.mem_singleton_iff] at hy
        rw [hy, SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub]
        dsimp only [φ, lineFunctionalFin2, LinearMap.coe_mk, AddHom.coe_mk]
        ring
    have hx' := hsub hx
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub] at hx'
    exact sub_eq_zero.mp hx'
  · intro hφ
    have hdet : (Q 1 - P 1) * (x 0 - P 0) = (Q 0 - P 0) * (x 1 - P 1) := by
      dsimp only [φ, lineFunctionalFin2, LinearMap.coe_mk, AddHom.coe_mk] at hφ
      linarith
    have hne : Q 0 - P 0 ≠ 0 ∨ Q 1 - P 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hPQ
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]; linarith
      · simp only [Fin.mk_one, Fin.isValue]; linarith
    have hmem : ∀ t : ℝ, AffineMap.lineMap P Q t ∈ affineSpan ℝ ({P, Q} : Set (Fin 2 → ℝ)) :=
      fun t => AffineMap.lineMap_mem t
        (subset_affineSpan ℝ _ (Set.mem_insert P _))
        (subset_affineSpan ℝ _ (Set.mem_insert_of_mem P (Set.mem_singleton Q)))
    rcases hne with h0 | h1
    · let t : ℝ := (x 0 - P 0) / (Q 0 - P 0)
      have hx_eq : x = AffineMap.lineMap P Q t := by
        ext i
        rw [AffineMap.lineMap_apply_module]
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
          field_simp [h0]; ring
        · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
          field_simp [h0]; linarith
      rw [hx_eq]; exact hmem t
    · let t : ℝ := (x 1 - P 1) / (Q 1 - P 1)
      have hx_eq : x = AffineMap.lineMap P Q t := by
        ext i
        rw [AffineMap.lineMap_apply_module]
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
          field_simp [h1]; linarith
        · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
          field_simp [h1]; ring
      rw [hx_eq]; exact hmem t

/-- **Pasch's theorem in the affine plane `Fin 2 → ℝ`**: for any line `ℓ = affineSpan ℝ {P, Q}`
(`P ≠ Q`) avoiding the vertices `A, B, C`, if `ℓ` meets `openSegment ℝ A B`, then `ℓ` meets
`openSegment ℝ B C` or `openSegment ℝ C A`, and not both. -/
theorem pasch_fin2 {P Q A B C : Fin 2 → ℝ} (hPQ : P ≠ Q)
    (hA : A ∉ affineSpan ℝ ({P, Q} : Set (Fin 2 → ℝ)))
    (hB : B ∉ affineSpan ℝ ({P, Q} : Set (Fin 2 → ℝ)))
    (hC : C ∉ affineSpan ℝ ({P, Q} : Set (Fin 2 → ℝ)))
    (hAB : (openSegment ℝ A B ∩ (affineSpan ℝ ({P, Q} : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ))).Nonempty) :
    ((openSegment ℝ B C ∩ (affineSpan ℝ ({P, Q} : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ))).Nonempty ∧
      ¬ (openSegment ℝ C A ∩ (affineSpan ℝ ({P, Q} : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ))).Nonempty) ∨
    ((openSegment ℝ C A ∩ (affineSpan ℝ ({P, Q} : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ))).Nonempty ∧
      ¬ (openSegment ℝ B C ∩ (affineSpan ℝ ({P, Q} : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ))).Nonempty) := by
  have hset : (affineSpan ℝ ({P, Q} : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) =
      {x : Fin 2 → ℝ | lineFunctionalFin2 P Q x = lineFunctionalFin2 P Q P} := by
    ext x; exact mem_affineSpan_pair_fin2_iff hPQ
  rw [hset] at hAB ⊢
  exact pasch_hyperplane (lineFunctionalFin2 P Q) (lineFunctionalFin2 P Q P)
    (fun h => hA ((mem_affineSpan_pair_fin2_iff hPQ).mpr h))
    (fun h => hB ((mem_affineSpan_pair_fin2_iff hPQ).mpr h))
    (fun h => hC ((mem_affineSpan_pair_fin2_iff hPQ).mpr h))
    hAB

/-- **Pasch's theorem in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`**: for any line
`ℓ = affineSpan ℝ {P, Q}` (`P ≠ Q`) avoiding the vertices `A, B, C`, if `ℓ` meets
`openSegment ℝ A B`, then `ℓ` meets `openSegment ℝ B C` or `openSegment ℝ C A`, and not both. -/
theorem pasch_euclidean2 {P Q A B C : EuclideanSpace ℝ (Fin 2)} (hPQ : P ≠ Q)
    (hA : A ∉ affineSpan ℝ ({P, Q} : Set (EuclideanSpace ℝ (Fin 2))))
    (hB : B ∉ affineSpan ℝ ({P, Q} : Set (EuclideanSpace ℝ (Fin 2))))
    (hC : C ∉ affineSpan ℝ ({P, Q} : Set (EuclideanSpace ℝ (Fin 2))))
    (hAB : (openSegment ℝ A B ∩
      (affineSpan ℝ ({P, Q} : Set (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ((openSegment ℝ B C ∩
        (affineSpan ℝ ({P, Q} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      ¬ (openSegment ℝ C A ∩
        (affineSpan ℝ ({P, Q} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) ∨
    ((openSegment ℝ C A ∩
        (affineSpan ℝ ({P, Q} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      ¬ (openSegment ℝ B C ∩
        (affineSpan ℝ ({P, Q} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv
  let ea : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] (Fin 2 → ℝ) := e.toAffineEquiv
  have hmap_span : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ affineSpan ℝ ({P, Q} : Set (EuclideanSpace ℝ (Fin 2))) ↔
        ea x ∈ affineSpan ℝ ({ea P, ea Q} : Set (Fin 2 → ℝ)) := by
    intro x
    have h1 : AffineSubspace.map ea.toAffineMap
        (affineSpan ℝ ({P, Q} : Set (EuclideanSpace ℝ (Fin 2)))) =
        affineSpan ℝ ({ea P, ea Q} : Set (Fin 2 → ℝ)) := by
      rw [AffineSubspace.map_span, Set.image_pair]
      rfl
    rw [← h1, AffineSubspace.mem_map]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩; exact ea.injective hyx ▸ hy
  have hmap_seg : ∀ U V : EuclideanSpace ℝ (Fin 2),
      (openSegment ℝ U V ∩
        (affineSpan ℝ ({P, Q} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ↔
      (openSegment ℝ (ea U) (ea V) ∩
        (affineSpan ℝ ({ea P, ea Q} : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ))).Nonempty := by
    intro U V
    constructor
    · rintro ⟨x, hx_seg, hx_span⟩
      refine ⟨ea x, ?_, (hmap_span x).mp hx_span⟩
      rw [openSegment_eq_image_lineMap] at hx_seg ⊢
      obtain ⟨t, ht, rfl⟩ := hx_seg
      exact ⟨t, ht, (ea.toAffineMap.apply_lineMap U V t).symm⟩
    · rintro ⟨y, hy_seg, hy_span⟩
      refine ⟨ea.symm y, ?_, (hmap_span (ea.symm y)).mpr (by simpa using hy_span)⟩
      rw [openSegment_eq_image_lineMap] at hy_seg ⊢
      obtain ⟨t, ht, hy_eq⟩ := hy_seg
      refine ⟨t, ht, ?_⟩
      apply ea.injective
      rw [ea.apply_symm_apply]
      change ea.toAffineMap (AffineMap.lineMap U V t) = y
      rw [ea.toAffineMap.apply_lineMap]
      exact hy_eq
  rw [hmap_seg B C, hmap_seg C A]
  exact pasch_fin2
    (fun h => hPQ (ea.injective h))
    (fun h => hA ((hmap_span A).mpr h))
    (fun h => hB ((hmap_span B).mpr h))
    (fun h => hC ((hmap_span C).mpr h))
    ((hmap_seg A B).mp hAB)

end Pasch

end
