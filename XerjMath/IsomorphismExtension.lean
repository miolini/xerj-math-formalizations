module

public import Mathlib

public section

/-!
# The Isomorphism Extension Theorem

This file formalizes the **Isomorphism Extension Theorem** in field theory:

1. **Extension into an algebraically closed field (`exists_ringHom_extension_algClosed`)**:
   Given an algebraic field extension `K / F`, an algebraically closed field `L`, and any field
   homomorphism `σ : F →+* L`, there exists a field homomorphism `τ : K →+* L` extending `σ`,
   i.e., `τ (algebraMap F K x) = σ x` for all `x : F`.
2. **Surjectivity of extensions between algebraic closures (`isAlgClosed_extension_bijective`)**:
   Any `F`-algebra homomorphism `τ : K →ₐ[F] L` between algebraic extensions `K / F` and `L / F`
   with `K` algebraically closed is bijective.
3. **Extension to algebraic closures (`exists_algClosure_ringEquiv_extension`)**:
   Any field isomorphism `σ : F₁ ≃+* F₂` extends to a field isomorphism
   `τ : AlgebraicClosure F₁ ≃+* AlgebraicClosure F₂`.
4. **Isomorphism extension for splitting fields (`splittingField_ringEquiv_extension`)**:
   Given a field isomorphism `σ : F₁ ≃+* F₂`, a polynomial `p : Polynomial F₁`, a splitting
   field `K₁` of `p` over `F₁`, and a splitting field `K₂` of `p.map σ.toRingHom` over `F₂`,
   there exists a field isomorphism `τ : K₁ ≃+* K₂` extending `σ`, i.e.,
   `τ (algebraMap F₁ K₁ x) = algebraMap F₂ K₂ (σ x)` for all `x : F₁`.
-/

namespace IsomorphismExtension

/-- **Isomorphism Extension Theorem (Algebraic extension into an algebraically closed field)**:
Given an algebraic field extension `K / F`, an algebraically closed field `L`, and any field
homomorphism `σ : F →+* L`, there exists a field homomorphism `τ : K →+* L` extending `σ`. -/
theorem exists_ringHom_extension_algClosed {F K L : Type*} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed L] (σ : F →+* L) :
    ∃ τ : K →+* L, ∀ x : F, τ (algebraMap F K x) = σ x := by
  let _ : Algebra F L := σ.toAlgebra
  let φ : K →ₐ[F] L := IsAlgClosed.lift
  exact ⟨φ.toRingHom, φ.commutes⟩

/-- Any `F`-algebra homomorphism `τ : K →ₐ[F] L` from an algebraically closed algebraic
extension `K / F` to an algebraic extension `L / F` is bijective. -/
theorem isAlgClosed_extension_bijective {F K L : Type*} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K]
    [Algebra F L] [Algebra.IsAlgebraic F L] (τ : K →ₐ[F] L) :
    Function.Bijective τ := by
  refine ⟨τ.injective, fun y => ?_⟩
  have hy_int : IsIntegral F y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  let p : Polynomial F := minpoly F y
  have hp_ne : p ≠ 0 := minpoly.ne_zero hy_int
  have hsplitsK : (p.map (algebraMap F K)).Splits := IsAlgClosed.splits _
  obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset.mp hsplitsK
  have hlead : (p.map (algebraMap F K)).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero hp_ne)
  have hmapL : p.map (algebraMap F L) = (p.map (algebraMap F K)).map τ.toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    exact (τ.commutes x).symm
  have hy_root : (p.map (algebraMap F L)).eval y = 0 := by
    simpa [Polynomial.aeval_def] using minpoly.aeval F y
  rw [hmapL, hm, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod] at hy_root
  simp only [Multiset.map_map, Function.comp_apply, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Polynomial.eval_sub, Polynomial.eval_X] at hy_root
  rcases mul_eq_zero.mp hy_root with hC | hprod
  · exact absurd (τ.injective.eq_iff.mp (by simpa using hC)) hlead
  · simp only [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨a, _, ha⟩ := hprod
    exact ⟨a, (sub_eq_zero.mp ha).symm⟩

/-- **Isomorphism Extension Theorem (Algebraic closures)**:
Any field isomorphism `σ : F₁ ≃+* F₂` extends to a field isomorphism
`τ : AlgebraicClosure F₁ ≃+* AlgebraicClosure F₂`. -/
theorem exists_algClosure_ringEquiv_extension {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (σ : F₁ ≃+* F₂) :
    ∃ τ : AlgebraicClosure F₁ ≃+* AlgebraicClosure F₂,
      ∀ x : F₁, τ (algebraMap F₁ (AlgebraicClosure F₁) x) =
        algebraMap F₂ (AlgebraicClosure F₂) (σ x) := by
  let _ : Algebra F₁ (AlgebraicClosure F₂) :=
    ((algebraMap F₂ (AlgebraicClosure F₂)).comp σ.toRingHom).toAlgebra
  have halg₂ : Algebra.IsAlgebraic F₁ (AlgebraicClosure F₂) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨q, hq_ne, hq_root⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F₂) y).isIntegral
    refine IsIntegral.isAlgebraic ⟨q.map σ.symm.toRingHom, ?_, ?_⟩
    · exact Polynomial.Monic.map _ hq_ne
    · rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap F₁ (AlgebraicClosure F₂)).comp σ.symm.toRingHom =
          algebraMap F₂ (AlgebraicClosure F₂) := by
        ext z
        change algebraMap F₂ (AlgebraicClosure F₂) (σ (σ.symm z)) = _
        simp
      rw [hcomp]
      exact hq_root
  let φ : AlgebraicClosure F₁ →ₐ[F₁] AlgebraicClosure F₂ := IsAlgClosed.lift
  let e : AlgebraicClosure F₁ ≃ₐ[F₁] AlgebraicClosure F₂ :=
    AlgEquiv.ofBijective φ (isAlgClosed_extension_bijective φ)
  exact ⟨e.toRingEquiv, e.commutes⟩

/-- **Isomorphism Extension Theorem (Splitting fields)**:
Given a field isomorphism `σ : F₁ ≃+* F₂`, a polynomial `p : Polynomial F₁`, a splitting
field `K₁` of `p` over `F₁`, and a splitting field `K₂` of `p.map σ.toRingHom` over `F₂`,
there exists a field isomorphism `τ : K₁ ≃+* K₂` extending `σ`. -/
theorem splittingField_ringEquiv_extension {F₁ F₂ K₁ K₂ : Type*}
    [Field F₁] [Field F₂] [Field K₁] [Field K₂]
    [Algebra F₁ K₁] [Algebra F₂ K₂]
    (σ : F₁ ≃+* F₂) (p : Polynomial F₁)
    [hp₁ : Polynomial.IsSplittingField F₁ K₁ p]
    [hp₂ : Polynomial.IsSplittingField F₂ K₂ (p.map σ.toRingHom)] :
    ∃ τ : K₁ ≃+* K₂, ∀ x : F₁, τ (algebraMap F₁ K₁ x) = algebraMap F₂ K₂ (σ x) := by
  let _ : Algebra F₁ K₂ := ((algebraMap F₂ K₂).comp σ.toRingHom).toAlgebra
  have hmap_eq : p.map (algebraMap F₁ K₂) = (p.map σ.toRingHom).map (algebraMap F₂ K₂) := by
    rw [Polynomial.map_map]
    rfl
  have hsplit : Polynomial.IsSplittingField F₁ K₂ p :=
    { splits' := by
        rw [hmap_eq]
        exact hp₂.splits
      adjoin_rootSet' := by
        rw [eq_top_iff]
        have htop₂ : Algebra.adjoin F₂ ((p.map σ.toRingHom).rootSet K₂) = ⊤ := hp₂.adjoin_rootSet
        have hroot_eq : p.rootSet K₂ = (p.map σ.toRingHom).rootSet K₂ := by
          ext z
          simp only [Polynomial.mem_rootSet', Polynomial.aeval_def, hmap_eq, Polynomial.eval₂_map]
          rfl
        rw [hroot_eq]
        intro x _
        have hx₂ : x ∈ Algebra.adjoin F₂ ((p.map σ.toRingHom).rootSet K₂) := by
          rw [htop₂]
          trivial
        clear ‹x ∈ ⊤›
        induction hx₂ using Algebra.adjoin_induction with
        | mem z hz => exact Algebra.subset_adjoin hz
        | algebraMap r =>
          have hr : algebraMap F₂ K₂ r = algebraMap F₁ K₂ (σ.symm r) := by
            change algebraMap F₂ K₂ r = algebraMap F₂ K₂ (σ (σ.symm r))
            simp
          rw [hr]
          exact Subalgebra.algebraMap_mem _ _
        | add a b _ _ iha ihb => exact Subalgebra.add_mem _ iha ihb
        | mul a b _ _ iha ihb => exact Subalgebra.mul_mem _ iha ihb }
  let e₁ : K₁ ≃ₐ[F₁] Polynomial.SplittingField p := Polynomial.IsSplittingField.algEquiv K₁ p
  let e₂ : K₂ ≃ₐ[F₁] Polynomial.SplittingField p :=
    @Polynomial.IsSplittingField.algEquiv F₁ K₂ _ _ _ p hsplit
  let e : K₁ ≃ₐ[F₁] K₂ := e₁.trans e₂.symm
  exact ⟨e.toRingEquiv, e.commutes⟩

end IsomorphismExtension
