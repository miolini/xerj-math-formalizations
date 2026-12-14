module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.MatrixPolynomialAlgebra
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# Quillen's Patching Theorem

This file formalizes Quillen's patching theorem for finitely presented modules over polynomial
rings `R[X]`, together with Quillen's `GL_n` / algebra splitting lemma on `R_{fg}[X]`.

## Main results

* `QuillenPatching.quillen_algebra_splitting`: For any (possibly noncommutative) `R`-algebra `E`
  and coprime elements `f, g : R` (`IsCoprime f g`), every unit `u(X) ∈ (E_{fg}[X])ˣ` with
  `u(0) = 1` splits as `u(X) = u₁(X) * u₂(X)` where `u₁ ∈ (E_f[X])ˣ` and `u₂ ∈ (E_g[X])ˣ`
  both satisfy `uᵢ(0) = 1`.
* `QuillenPatching.quillen_gl_splitting`: Specialization to `GL_n(R_{fg}[X])`.
* `QuillenPatching.quillen_patching_ideal` and `QuillenPatching.quillen_patching_theorem`:
  For a finitely presented `R[X]`-module `M`, the patching locus `{f : R | IsExtendedAt R M f}`
  is an ideal of `R`, and `M` is extended from `R` if and only if `M_𝔪` is extended from `R_𝔪`
  for every maximal ideal `𝔪` of `R`.
-/

@[expose] public section

namespace QuillenPatching

open scoped Polynomial TensorProduct

section SplittingLemma

variable {R : Type*} [CommRing R]

/-- The canonical `R`-algebra map `Localization.Away f →ₐ[R] Localization.Away (f * g)`. -/
noncomputable def awayToMulLeft (f g : R) :
    Localization.Away f →ₐ[R] Localization.Away (f * g) :=
  let φ : Localization.Away f →+* Localization.Away (f * g) :=
    IsLocalization.Away.lift f
      (isUnit_of_mul_isUnit_left (y := algebraMap R (Localization.Away (f * g)) g) (by
        rw [← map_mul]
        exact IsLocalization.Away.algebraMap_isUnit (f * g)))
  { toRingHom := φ
    commutes' := fun r => IsLocalization.Away.lift_eq f _ r }

/-- The canonical `R`-algebra map `Localization.Away g →ₐ[R] Localization.Away (f * g)`. -/
noncomputable def awayToMulRight (f g : R) :
    Localization.Away g →ₐ[R] Localization.Away (f * g) :=
  let φ : Localization.Away g →+* Localization.Away (f * g) :=
    IsLocalization.Away.lift g
      (isUnit_of_mul_isUnit_right (x := algebraMap R (Localization.Away (f * g)) f) (by
        rw [← map_mul]
        exact IsLocalization.Away.algebraMap_isUnit (f * g)))
  { toRingHom := φ
    commutes' := fun r => IsLocalization.Away.lift_eq g _ r }

/-- Any element of `R_{fg}` has its `f`-denominators cleared by `f^n` into the image of `R_g`. -/
theorem exists_pow_mul_mem_awayToMulRight (f g : R) (x : Localization.Away (f * g)) :
    ∃ (n : ℕ) (y : Localization.Away g),
      (algebraMap R (Localization.Away (f * g)) f) ^ n * x = awayToMulRight f g y := by
  obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (f * g)) x
  dsimp only at hx
  have h_unit_g : IsUnit (algebraMap R (Localization.Away g) g) :=
    IsLocalization.Away.algebraMap_isUnit g
  obtain ⟨ug, hug⟩ := h_unit_g
  refine ⟨n, algebraMap R (Localization.Away g) r * (↑(ug⁻¹) : Localization.Away g) ^ n, ?_⟩
  have h_eq1 : x * (algebraMap R (Localization.Away (f * g)) (f * g)) ^ n =
      algebraMap R (Localization.Away (f * g)) r := by
    simpa [map_pow] using hx
  have h_map_ug : awayToMulRight f g (↑ug : Localization.Away g) =
      algebraMap R (Localization.Away (f * g)) g := by
    rw [hug]
    exact AlgHom.commutes (awayToMulRight f g) g
  have h_mul_inv : awayToMulRight f g (↑(ug⁻¹) : Localization.Away g) *
      algebraMap R (Localization.Away (f * g)) g = 1 := by
    rw [← h_map_ug, ← map_mul]
    simp
  rw [map_mul, AlgHom.commutes, map_pow]
  calc
    (algebraMap R (Localization.Away (f * g)) f) ^ n * x
        = (algebraMap R (Localization.Away (f * g)) f) ^ n * x *
            (awayToMulRight f g (↑(ug⁻¹) : Localization.Away g) *
              algebraMap R (Localization.Away (f * g)) g) ^ n := by
          rw [h_mul_inv, one_pow, mul_one]
    _ = x * (algebraMap R (Localization.Away (f * g)) f *
            algebraMap R (Localization.Away (f * g)) g) ^ n *
          (awayToMulRight f g (↑(ug⁻¹) : Localization.Away g)) ^ n := by
          ring
    _ = algebraMap R (Localization.Away (f * g)) r *
          (awayToMulRight f g (↑(ug⁻¹) : Localization.Away g)) ^ n := by
          rw [← map_mul, h_eq1]

/-- Same as `exists_pow_mul_mem_awayToMulRight`, for `g^n` into the image of `R_f`. -/
theorem exists_pow_mul_mem_awayToMulLeft (f g : R) (x : Localization.Away (f * g)) :
    ∃ (n : ℕ) (y : Localization.Away f),
      (algebraMap R (Localization.Away (f * g)) g) ^ n * x = awayToMulLeft f g y := by
  obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (f * g)) x
  dsimp only at hx
  have h_unit_f : IsUnit (algebraMap R (Localization.Away f) f) :=
    IsLocalization.Away.algebraMap_isUnit f
  obtain ⟨uf, huf⟩ := h_unit_f
  refine ⟨n, algebraMap R (Localization.Away f) r * (↑(uf⁻¹) : Localization.Away f) ^ n, ?_⟩
  have h_eq1 : x * (algebraMap R (Localization.Away (f * g)) (f * g)) ^ n =
      algebraMap R (Localization.Away (f * g)) r := by
    simpa [map_pow] using hx
  have h_map_uf : awayToMulLeft f g (↑uf : Localization.Away f) =
      algebraMap R (Localization.Away (f * g)) f := by
    rw [huf]
    exact AlgHom.commutes (awayToMulLeft f g) f
  have h_mul_inv : awayToMulLeft f g (↑(uf⁻¹) : Localization.Away f) *
      algebraMap R (Localization.Away (f * g)) f = 1 := by
    rw [← h_map_uf, ← map_mul]
    simp
  rw [map_mul, AlgHom.commutes, map_pow]
  calc
    (algebraMap R (Localization.Away (f * g)) g) ^ n * x
        = (algebraMap R (Localization.Away (f * g)) g) ^ n * x *
            (awayToMulLeft f g (↑(uf⁻¹) : Localization.Away f) *
              algebraMap R (Localization.Away (f * g)) f) ^ n := by
          rw [h_mul_inv, one_pow, mul_one]
    _ = x * (algebraMap R (Localization.Away (f * g)) f *
            algebraMap R (Localization.Away (f * g)) g) ^ n *
          (awayToMulLeft f g (↑(uf⁻¹) : Localization.Away f)) ^ n := by
          ring
    _ = algebraMap R (Localization.Away (f * g)) r *
          (awayToMulLeft f g (↑(uf⁻¹) : Localization.Away f)) ^ n := by
          rw [← map_mul, h_eq1]

/-- Clearing `f`-denominators for any element of `R_{fg} ⊗[R] E` (for an `R`-algebra `E`). -/
theorem exists_pow_smul_mem_range_right {E : Type*} [Ring E] [Algebra R E] (f g : R)
    (z : Localization.Away (f * g) ⊗[R] E) :
    ∃ (n : ℕ) (w : Localization.Away g ⊗[R] E),
      (f ^ n) • z = Algebra.TensorProduct.map (awayToMulRight f g) (AlgHom.id R E) w := by
  induction z using TensorProduct.inductionOn with
  | tmul x e =>
    obtain ⟨n, y, hy⟩ := exists_pow_mul_mem_awayToMulRight f g x
    refine ⟨n, y ⊗ₜ[R] e, ?_⟩
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← hy]
    simp [TensorProduct.smul_tmul', Algebra.smul_def]
  | add z₁ z₂ ih₁ ih₂ =>
    obtain ⟨n₁, w₁, hw₁⟩ := ih₁
    obtain ⟨n₂, w₂, hw₂⟩ := ih₂
    refine ⟨n₁ + n₂, (g ^ 0) • ((f ^ n₂) • w₁ + (f ^ n₁) • w₂), ?_⟩
    simp only [pow_zero, one_smul, map_add, map_smul]
    rw [← hw₁, ← hw₂]
    simp only [smul_add, smul_smul, ← pow_add]
    congr 2; ring

/-- Clearing `g`-denominators for any element of `R_{fg} ⊗[R] E` (for an `R`-algebra `E`). -/
theorem exists_pow_smul_mem_range_left {E : Type*} [Ring E] [Algebra R E] (f g : R)
    (z : Localization.Away (f * g) ⊗[R] E) :
    ∃ (n : ℕ) (w : Localization.Away f ⊗[R] E),
      (g ^ n) • z = Algebra.TensorProduct.map (awayToMulLeft f g) (AlgHom.id R E) w := by
  induction z using TensorProduct.inductionOn with
  | tmul x e =>
    obtain ⟨n, y, hy⟩ := exists_pow_mul_mem_awayToMulLeft f g x
    refine ⟨n, y ⊗ₜ[R] e, ?_⟩
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← hy]
    simp [TensorProduct.smul_tmul', Algebra.smul_def]
  | add z₁ z₂ ih₁ ih₂ =>
    obtain ⟨n₁, w₁, hw₁⟩ := ih₁
    obtain ⟨n₂, w₂, hw₂⟩ := ih₂
    refine ⟨n₁ + n₂, (g ^ n₂) • w₁ + (g ^ n₁) • w₂, ?_⟩
    simp only [map_add, map_smul]
    rw [← hw₁, ← hw₂]
    simp only [smul_add, smul_smul, ← pow_add]
    congr 2; ring

/-- Clearing `f`-denominators for a finite family of elements of `R_{fg} ⊗[R] E`. -/
theorem exists_pow_smul_finset_mem_range_right {E : Type*} [Ring E] [Algebra R E] (f g : R)
    {ι : Type*} (s : Finset ι) (z : ι → Localization.Away (f * g) ⊗[R] E) :
    ∃ (N : ℕ) (w : ι → Localization.Away g ⊗[R] E),
      ∀ i ∈ s, (f ^ N) • z i = Algebra.TensorProduct.map (awayToMulRight f g) (AlgHom.id R E) (w i) := by
  classical
  have h_each : ∀ i : ι, ∃ (n : ℕ) (w : Localization.Away g ⊗[R] E),
      (f ^ n) • z i = Algebra.TensorProduct.map (awayToMulRight f g) (AlgHom.id R E) w :=
    fun i => exists_pow_smul_mem_range_right f g (z i)
  choose n_fn w_fn hw_fn using h_each
  let N := s.sup n_fn
  refine ⟨N, fun i => (f ^ (N - n_fn i)) • w_fn i, fun i hi => ?_⟩
  have hle : n_fn i ≤ N := Finset.le_sup hi
  rw [map_smul, ← hw_fn i, smul_smul, ← pow_add, Nat.sub_add_cancel hle]

/-- Clearing `g`-denominators for a finite family of elements of `R_{fg} ⊗[R] E`. -/
theorem exists_pow_smul_finset_mem_range_left {E : Type*} [Ring E] [Algebra R E] (f g : R)
    {ι : Type*} (s : Finset ι) (z : ι → Localization.Away (f * g) ⊗[R] E) :
    ∃ (N : ℕ) (w : ι → Localization.Away f ⊗[R] E),
      ∀ i ∈ s, (g ^ N) • z i = Algebra.TensorProduct.map (awayToMulLeft f g) (AlgHom.id R E) (w i) := by
  classical
  have h_each : ∀ i : ι, ∃ (n : ℕ) (w : Localization.Away f ⊗[R] E),
      (g ^ n) • z i = Algebra.TensorProduct.map (awayToMulLeft f g) (AlgHom.id R E) w :=
    fun i => exists_pow_smul_mem_range_left f g (z i)
  choose n_fn w_fn hw_fn using h_each
  let N := s.sup n_fn
  refine ⟨N, fun i => (g ^ (N - n_fn i)) • w_fn i, fun i hi => ?_⟩
  have hle : n_fn i ≤ N := Finset.le_sup hi
  rw [map_smul, ← hw_fn i, smul_smul, ← pow_add, Nat.sub_add_cancel hle]

/-- If `w : Localization.Away g ⊗[R] E` maps to `0` in `Localization.Away (f * g) ⊗[R] E`,
then `(f ^ n) • w = 0` for some `n : ℕ`. -/
theorem exists_pow_smul_eq_zero_of_map_eq_zero_right {E : Type*} [Ring E] [Algebra R E]
    (f g : R) (w : Localization.Away g ⊗[R] E)
    (hw : Algebra.TensorProduct.map (awayToMulRight f g) (AlgHom.id R E) w = 0) :
    ∃ n : ℕ, (f ^ n) • w = 0 := by
  let A_g := Localization.Away g
  let f_g : A_g := algebraMap R A_g f
  let A_fg' := Localization.Away f_g
  have : IsLocalization.Away (f * g) A_fg' := IsLocalization.Away.mul A_g A_fg' g f
  let e_alg : Localization.Away (f * g) ≃ₐ[R] A_fg' :=
    IsLocalization.algEquiv (Submonoid.powers (f * g)) (Localization.Away (f * g)) A_fg'
  have he_alg : ∀ x : A_g, e_alg (awayToMulRight f g x) = algebraMap A_g A_fg' x := by
    have h_eq : (e_alg.toAlgHom.comp (awayToMulRight f g)).toRingHom =
        (IsScalarTower.toAlgHom R A_g A_fg').toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers g)
      ext r
      simp [IsScalarTower.algebraMap_apply R A_g A_fg' r]
      rfl
    exact fun x => RingHom.congr_fun h_eq x
  have h_tmul_zero : (1 : A_fg') ⊗ₜ[A_g] w = 0 := by
    let φ₁ : A_g ⊗[R] E →ₗ[R] A_fg' ⊗[A_g] (A_g ⊗[R] E) :=
      (((TensorProduct.AlgebraTensorModule.cancelBaseChange R A_g A_fg' A_fg' E).symm.toLinearMap.restrictScalars R).comp
        (TensorProduct.congr e_alg.toLinearEquiv (LinearEquiv.refl R E)).toLinearMap).comp
        (Algebra.TensorProduct.map (awayToMulRight f g) (AlgHom.id R E)).toLinearMap
    let φ₂ : A_g ⊗[R] E →ₗ[R] A_fg' ⊗[A_g] (A_g ⊗[R] E) :=
      (TensorProduct.mk A_g A_fg' (A_g ⊗[R] E) 1).restrictScalars R
    have hφ : φ₁ = φ₂ := by
      apply TensorProduct.ext'
      intro x e
      simp only [φ₁, φ₂, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
        TensorProduct.mk_apply, AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul, AlgEquiv.toLinearEquiv_apply,
        LinearEquiv.refl_apply, AlgHom.id_apply, he_alg]
      apply (TensorProduct.AlgebraTensorModule.cancelBaseChange R A_g A_fg' A_fg' E).injective
      simp only [LinearEquiv.apply_symm_apply,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
      rw [Algebra.smul_def (A := A_fg') (r := x), mul_one]
    have h1 : φ₁ w = 0 := by
      dsimp only [φ₁, LinearMap.comp_apply]
      rw [AlgHom.toLinearMap_apply, hw, map_zero, map_zero]
    rw [hφ] at h1
    exact h1
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers f_g)
      (TensorProduct.mk A_g A_fg' (A_g ⊗[R] E) 1)).mp h_tmul_zero
  refine ⟨n, ?_⟩
  simpa [f_g, ← map_pow, Algebra.smul_def] using hn

/-- If `w : Localization.Away f ⊗[R] E` maps to `0` in `Localization.Away (f * g) ⊗[R] E`,
then `(g ^ n) • w = 0` for some `n : ℕ`. -/
theorem exists_pow_smul_eq_zero_of_map_eq_zero_left {E : Type*} [Ring E] [Algebra R E]
    (f g : R) (w : Localization.Away f ⊗[R] E)
    (hw : Algebra.TensorProduct.map (awayToMulLeft f g) (AlgHom.id R E) w = 0) :
    ∃ n : ℕ, (g ^ n) • w = 0 := by
  let A_f := Localization.Away f
  let g_f : A_f := algebraMap R A_f g
  let A_fg' := Localization.Away g_f
  have : IsLocalization.Away (f * g) A_fg' := by
    rw [mul_comm]
    exact IsLocalization.Away.mul A_f A_fg' f g
  let e_alg : Localization.Away (f * g) ≃ₐ[R] A_fg' :=
    IsLocalization.algEquiv (Submonoid.powers (f * g)) (Localization.Away (f * g)) A_fg'
  have he_alg : ∀ x : A_f, e_alg (awayToMulLeft f g x) = algebraMap A_f A_fg' x := by
    have h_eq : (e_alg.toAlgHom.comp (awayToMulLeft f g)).toRingHom =
        (IsScalarTower.toAlgHom R A_f A_fg').toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      ext r
      simp [IsScalarTower.algebraMap_apply R A_f A_fg' r]
      rfl
    exact fun x => RingHom.congr_fun h_eq x
  have h_tmul_zero : (1 : A_fg') ⊗ₜ[A_f] w = 0 := by
    let φ₁ : A_f ⊗[R] E →ₗ[R] A_fg' ⊗[A_f] (A_f ⊗[R] E) :=
      (((TensorProduct.AlgebraTensorModule.cancelBaseChange R A_f A_fg' A_fg' E).symm.toLinearMap.restrictScalars R).comp
        (TensorProduct.congr e_alg.toLinearEquiv (LinearEquiv.refl R E)).toLinearMap).comp
        (Algebra.TensorProduct.map (awayToMulLeft f g) (AlgHom.id R E)).toLinearMap
    let φ₂ : A_f ⊗[R] E →ₗ[R] A_fg' ⊗[A_f] (A_f ⊗[R] E) :=
      (TensorProduct.mk A_f A_fg' (A_f ⊗[R] E) 1).restrictScalars R
    have hφ : φ₁ = φ₂ := by
      apply TensorProduct.ext'
      intro x e
      simp only [φ₁, φ₂, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
        TensorProduct.mk_apply, AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul, AlgEquiv.toLinearEquiv_apply,
        LinearEquiv.refl_apply, AlgHom.id_apply, he_alg]
      apply (TensorProduct.AlgebraTensorModule.cancelBaseChange R A_f A_fg' A_fg' E).injective
      simp only [LinearEquiv.apply_symm_apply,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
      rw [Algebra.smul_def (A := A_fg') (r := x), mul_one]
    have h1 : φ₁ w = 0 := by
      dsimp only [φ₁, LinearMap.comp_apply]
      rw [AlgHom.toLinearMap_apply, hw, map_zero, map_zero]
    rw [hφ] at h1
    exact h1
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers g_f)
      (TensorProduct.mk A_f A_fg' (A_f ⊗[R] E) 1)).mp h_tmul_zero
  refine ⟨n, ?_⟩
  simpa [g_f, ← map_pow, Algebra.smul_def] using hn

private lemma coeff_finset_sum {B : Type*} [Semiring B] {ι : Type*}
    (s : Finset ι) (g : ι → Polynomial B) (i : ℕ) :
    (∑ x ∈ s, g x).coeff i = ∑ x ∈ s, (g x).coeff i :=
  map_sum (Polynomial.lcoeff B i) g s

private lemma commute_X_poly {B : Type*} [Semiring B] (q : Polynomial B) : Commute q Polynomial.X := by
  ext i
  cases i <;> simp [Polynomial.coeff_X_mul, Polynomial.coeff_mul_X]

private lemma smul_X_eq {B : Type*} [Semiring B] [Algebra R B] (c : R) :
    c • (Polynomial.X : Polynomial B) = Polynomial.C (algebraMap R B c) * Polynomial.X := by
  ext i
  cases i <;> simp [Algebra.smul_def]

/-- Helper ring hom scaling the variable `X ↦ c • X` in `Polynomial B` for a central scalar `c : R`. -/
private noncomputable def scalePoly {B : Type*} [Semiring B] [Algebra R B] (c : R) :
    Polynomial B →+* Polynomial B :=
  Polynomial.eval₂RingHom' Polynomial.C (c • Polynomial.X) (fun b => by
    rw [smul_X_eq (R := R) c]
    have hcb : Commute (Polynomial.C b) (Polynomial.C (algebraMap R B c)) := by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, Algebra.commutes]
    exact hcb.mul_right (commute_X_poly (Polynomial.C b)))

private lemma scalePoly_coeff {B : Type*} [Semiring B] [Algebra R B] (c : R) (p : Polynomial B) (i : ℕ) :
    (scalePoly (R := R) c p).coeff i = (c ^ i) • p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, smul_add]
  | monomial n b =>
    simp only [scalePoly, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_monomial]
    rw [smul_X_eq (R := R) c, (commute_X_poly (Polynomial.C (algebraMap R B c))).mul_pow,
      ← map_pow, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with h
    · subst h; simp [Algebra.smul_def, ← map_pow, Algebra.commutes]
    · simp

private lemma scalePoly_map {B₁ B₂ : Type*} [Semiring B₁] [Algebra R B₁] [Semiring B₂] [Algebra R B₂]
    (φ : B₁ →ₐ[R] B₂) (c : R) (p : Polynomial B₁) :
    Polynomial.mapRingHom φ.toRingHom (scalePoly (R := R) c p) =
      scalePoly (R := R) c (Polynomial.mapRingHom φ.toRingHom p) := by
  ext i
  simp [scalePoly_coeff, map_smul]

private lemma scalePoly_comp {B : Type*} [Semiring B] [Algebra R B] (c₁ c₂ : R) (p : Polynomial B) :
    scalePoly (R := R) c₁ (scalePoly (R := R) c₂ p) = scalePoly (R := R) (c₁ * c₂) p := by
  ext i
  simp [scalePoly_coeff, smul_smul, mul_pow]

/-- Helper ring hom shifting `p(X) ↦ p(C X + Y)` in `(Polynomial B)[Y]`. -/
private noncomputable def evalShift {B : Type*} [Semiring B] :
    Polynomial B →+* Polynomial (Polynomial B) :=
  Polynomial.eval₂RingHom' (Polynomial.C.comp Polynomial.C) (Polynomial.C Polynomial.X + Polynomial.X)
    (fun b => by
      change Commute (Polynomial.C (Polynomial.C b)) (Polynomial.C Polynomial.X + Polynomial.X)
      have h1 : Commute (Polynomial.C (Polynomial.C b)) (Polynomial.C Polynomial.X) := by
        rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
        exact congrArg (Polynomial.C : Polynomial B →+* Polynomial (Polynomial B))
          (commute_X_poly (Polynomial.C b)).eq
      exact h1.add_right (commute_X_poly (Polynomial.C (Polynomial.C b))))

/-- Helper ring hom evaluating `Y ↦ c • X` in `(Polynomial B)[Y] →+* Polynomial B`. -/
private noncomputable def evalY {B : Type*} [Semiring B] [Algebra R B] (c : R) :
    Polynomial (Polynomial B) →+* Polynomial B :=
  Polynomial.eval₂RingHom' (RingHom.id (Polynomial B)) (c • Polynomial.X) (fun q => by
    rw [RingHom.id_apply, smul_X_eq (R := R) c]
    have hc : Commute q (Polynomial.C (algebraMap R B c)) := by
      ext i
      simp [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Algebra.commutes]
    exact hc.mul_right (commute_X_poly q))

private lemma evalY_map {B₁ B₂ : Type*} [Semiring B₁] [Algebra R B₁] [Semiring B₂] [Algebra R B₂]
    (φ : B₁ →ₐ[R] B₂) (c : R) (Q : Polynomial (Polynomial B₁)) :
    Polynomial.mapRingHom φ.toRingHom (evalY (R := R) c Q) =
      evalY (R := R) c (Polynomial.mapRingHom (Polynomial.mapRingHom φ.toRingHom) Q) := by
  have h_eq : (Polynomial.mapRingHom φ.toRingHom).comp (evalY (R := R) c) =
      (evalY (R := R) c).comp (Polynomial.mapRingHom (Polynomial.mapRingHom φ.toRingHom)) := by
    apply Polynomial.ringHom_ext
    · intro q; simp [evalY]
    · simp [evalY, smul_X_eq (R := R) c]
  exact RingHom.congr_fun h_eq Q

private lemma evalShift_coeff_zero {B : Type*} [Semiring B] (p : Polynomial B) :
    (evalShift p).coeff 0 = p := by
  have h_eq : (Polynomial.eval₂RingHom' (RingHom.id (Polynomial B)) 0
      (fun _ => Commute.zero_right _)).comp evalShift = RingHom.id (Polynomial B) := by
    apply Polynomial.ringHom_ext
    · intro b; simp [evalShift]
    · simp [evalShift]
  have h0 := RingHom.congr_fun h_eq p
  simpa [Polynomial.eval₂_at_zero] using h0

private lemma evalY_map_scalePoly_evalShift {B : Type*} [Semiring B] [Algebra R B]
    (c d : R) (hdc : d + c = 1) (p : Polynomial B) :
    evalY (R := R) c (Polynomial.mapRingHom (scalePoly (R := R) d) (evalShift p)) = p := by
  have h : ((evalY (R := R) c).comp (Polynomial.mapRingHom (scalePoly (R := R) d))).comp evalShift =
      RingHom.id (Polynomial B) := by
    apply Polynomial.ringHom_ext
    · intro b; simp [evalY, evalShift, scalePoly]
    · simp only [RingHom.comp_apply, RingHom.id_apply, evalShift, evalY, scalePoly,
        Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_X, map_add,
        Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval₂_C]
      rw [← add_smul, hdc, one_smul]
  exact RingHom.congr_fun h p

private lemma mapRingHom_scalePoly_comm {B₁ B₂ : Type*} [Semiring B₁] [Algebra R B₁]
    [Semiring B₂] [Algebra R B₂] (φ : B₁ →ₐ[R] B₂) (d : R) (Q : Polynomial (Polynomial B₁)) :
    Polynomial.mapRingHom (Polynomial.mapRingHom φ.toRingHom)
        (Polynomial.mapRingHom (scalePoly (R := R) d) Q) =
      Polynomial.mapRingHom (scalePoly (R := R) d)
        (Polynomial.mapRingHom (Polynomial.mapRingHom φ.toRingHom) Q) := by
  have h_eq : (Polynomial.mapRingHom (Polynomial.mapRingHom φ.toRingHom)).comp
        (Polynomial.mapRingHom (scalePoly (R := R) d)) =
      (Polynomial.mapRingHom (scalePoly (R := R) d)).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom φ.toRingHom)) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
      exact congrArg Polynomial.C (scalePoly_map φ d p)
    · simp
  exact RingHom.congr_fun h_eq Q

private lemma evalY_map_scalePoly {B : Type*} [Semiring B] [Algebra R B] (a c d : R)
    (Q : Polynomial (Polynomial B)) :
    evalY (R := R) a (Polynomial.mapRingHom (scalePoly (R := R) d) (scalePoly (R := R) c Q)) =
      evalY (R := R) (a * c) (Polynomial.mapRingHom (scalePoly (R := R) d) Q) := by
  have h_eq : ((evalY (R := R) a).comp (Polynomial.mapRingHom (scalePoly (R := R) d))).comp
        (scalePoly (R := R) (B := Polynomial B) c) =
      (evalY (R := R) (a * c)).comp (Polynomial.mapRingHom (scalePoly (R := R) d)) := by
    apply Polynomial.ringHom_ext
    · intro p; simp [evalY, scalePoly]
    · simp only [RingHom.comp_apply, evalY, scalePoly, Polynomial.eval₂RingHom'_apply,
        Polynomial.eval₂_X, smul_X_eq, map_mul, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.map_X, Polynomial.eval₂_C, RingHom.id_apply]
      rw [Polynomial.algebraMap_apply, Polynomial.eval₂_C, ← mul_assoc, ← map_mul,
        ← map_mul, mul_comm c a, map_mul, map_mul]
  exact RingHom.congr_fun h_eq Q

private lemma evalY_C {B : Type*} [Semiring B] [Algebra R B] (c : R) (q : Polynomial B) :
    evalY (R := R) c (Polynomial.C q) = q := by
  simp [evalY]

private lemma evalY_coeff_zero {B : Type*} [Semiring B] [Algebra R B] (c : R)
    (Q : Polynomial (Polynomial B)) :
    (evalY (R := R) c Q).coeff 0 = (Q.coeff 0).coeff 0 := by
  have hcc : Polynomial.constantCoeff.comp (evalY (R := R) c) =
      Polynomial.constantCoeff.comp (Polynomial.eval₂RingHom' (RingHom.id (Polynomial B)) 0
        (fun _ => Commute.zero_right _)) := by
    apply Polynomial.ringHom_ext
    · intro q; simp [evalY]
    · simp [evalY]
  have h := RingHom.congr_fun hcc Q
  simpa [Polynomial.constantCoeff_apply, Polynomial.eval₂_at_zero] using h

private lemma quillen_left_unit_lift {E : Type*} [Ring E] [Algebra R E] (f g : R)
    (u : (Polynomial (Localization.Away (f * g) ⊗[R] E))ˣ)
    (hu0 : u.1.coeff 0 = 1) :
    ∃ (u₁_base : (Polynomial (Localization.Away f ⊗[R] E))ˣ) (N_g : ℕ),
      u₁_base.1.coeff 0 = 1 ∧
      Polynomial.mapRingHom (Algebra.TensorProduct.map (awayToMulLeft f g) (AlgHom.id R E)).toRingHom u₁_base.1 =
        scalePoly (R := R) (g ^ N_g) u.1 := by
  classical
  let A_f := Localization.Away f ⊗[R] E
  let A_fg := Localization.Away (f * g) ⊗[R] E
  let φ₁ : A_f →ₐ[R] A_fg := Algebra.TensorProduct.map (awayToMulLeft f g) (AlgHom.id R E)
  have hu_inv0 : u⁻¹.1.coeff 0 = 1 := by
    have h := congrArg (fun p : Polynomial A_fg => p.coeff 0) u.mul_inv
    simp only [Polynomial.mul_coeff_zero, hu0, one_mul] at h
    simpa using h
  let s_u := u.1.support ∪ u⁻¹.1.support
  obtain ⟨N₁, w_u, hw_u⟩ := exists_pow_smul_finset_mem_range_left f g s_u (fun i => u.1.coeff i)
  obtain ⟨N₂, w_uinv, hw_uinv⟩ := exists_pow_smul_finset_mem_range_left f g s_u (fun i => u⁻¹.1.coeff i)
  let N₀ := max N₁ N₂
  let v₁_raw : Polynomial A_f :=
    1 + ∑ i ∈ u.1.support \ {0}, Polynomial.monomial i ((g ^ (i * N₀ - N₁)) • w_u i)
  let v₁_inv_raw : Polynomial A_f :=
    1 + ∑ i ∈ u⁻¹.1.support \ {0}, Polynomial.monomial i ((g ^ (i * N₀ - N₂)) • w_uinv i)
  have hv₁_raw0 : v₁_raw.coeff 0 = 1 := by
    dsimp only [v₁_raw]
    rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero, coeff_finset_sum,
      Finset.sum_eq_zero, add_zero]
    intro c hc
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hc
    simp [Polynomial.coeff_monomial, hc.2]
  have hv₁_inv_raw0 : v₁_inv_raw.coeff 0 = 1 := by
    dsimp only [v₁_inv_raw]
    rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero, coeff_finset_sum,
      Finset.sum_eq_zero, add_zero]
    intro c hc
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hc
    simp [Polynomial.coeff_monomial, hc.2]
  have hv₁_raw_map : Polynomial.mapRingHom φ₁.toRingHom v₁_raw = scalePoly (R := R) (g ^ N₀) u.1 := by
    ext i
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, scalePoly_coeff]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [hv₁_raw0, hu0]
      simp
    · dsimp only [v₁_raw]
      rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right (fun h => absurd h hi0),
        zero_add, coeff_finset_sum]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_sdiff, Finset.mem_singleton, hi0, not_false_eq_true, and_true]
      split_ifs with his
      · have hle : N₁ ≤ i * N₀ := le_trans (le_max_left N₁ N₂) (Nat.le_mul_of_pos_left N₀ (Nat.pos_of_ne_zero hi0))
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
        change (g ^ (i * N₀ - N₁)) • Algebra.TensorProduct.map (awayToMulLeft f g) (AlgHom.id R E) (w_u i) =
          ((g ^ N₀) ^ i) • u.1.coeff i
        rw [← hw_u i (Finset.mem_union_left _ his), smul_smul, ← pow_add, Nat.sub_add_cancel hle,
          ← pow_mul, mul_comm i N₀]
      · have h0 : u.1.coeff i = 0 := Polynomial.notMem_support_iff.mp his
        simp [h0]
  have hv₁_inv_raw_map : Polynomial.mapRingHom φ₁.toRingHom v₁_inv_raw = scalePoly (R := R) (g ^ N₀) u⁻¹.1 := by
    ext i
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, scalePoly_coeff]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [hv₁_inv_raw0, hu_inv0]
      simp
    · dsimp only [v₁_inv_raw]
      rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right (fun h => absurd h hi0),
        zero_add, coeff_finset_sum]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_sdiff, Finset.mem_singleton, hi0, not_false_eq_true, and_true]
      split_ifs with his
      · have hle : N₂ ≤ i * N₀ := le_trans (le_max_right N₁ N₂) (Nat.le_mul_of_pos_left N₀ (Nat.pos_of_ne_zero hi0))
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
        change (g ^ (i * N₀ - N₂)) • Algebra.TensorProduct.map (awayToMulLeft f g) (AlgHom.id R E) (w_uinv i) =
          ((g ^ N₀) ^ i) • u⁻¹.1.coeff i
        rw [← hw_uinv i (Finset.mem_union_right _ his), smul_smul, ← pow_add, Nat.sub_add_cancel hle,
          ← pow_mul, mul_comm i N₀]
      · have h0 : u⁻¹.1.coeff i = 0 := Polynomial.notMem_support_iff.mp his
        simp [h0]
  have herr₁_map : Polynomial.mapRingHom φ₁.toRingHom (v₁_raw * v₁_inv_raw - 1) = 0 := by
    rw [map_sub, map_one, map_mul, hv₁_raw_map, hv₁_inv_raw_map, ← map_mul]
    simp [u.mul_inv]
  have herr₂_map : Polynomial.mapRingHom φ₁.toRingHom (v₁_inv_raw * v₁_raw - 1) = 0 := by
    rw [map_sub, map_one, map_mul, hv₁_inv_raw_map, hv₁_raw_map, ← map_mul]
    simp [u.inv_mul]
  let s_err₁ := (v₁_raw * v₁_inv_raw - 1).support ∪ (v₁_inv_raw * v₁_raw - 1).support
  have herr₁_zero : ∀ i, ∃ m : ℕ, (g ^ m) • (v₁_raw * v₁_inv_raw - 1).coeff i = 0 := by
    intro i
    apply exists_pow_smul_eq_zero_of_map_eq_zero_left f g
    have h := congrArg (fun p : Polynomial A_fg => p.coeff i) herr₁_map
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at h
    exact h
  have herr₂_zero : ∀ i, ∃ m : ℕ, (g ^ m) • (v₁_inv_raw * v₁_raw - 1).coeff i = 0 := by
    intro i
    apply exists_pow_smul_eq_zero_of_map_eq_zero_left f g
    have h := congrArg (fun p : Polynomial A_fg => p.coeff i) herr₂_map
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at h
    exact h
  choose m₁ hm₁ using herr₁_zero
  choose m₂ hm₂ using herr₂_zero
  let M₁ := max (s_err₁.sup m₁) (s_err₁.sup m₂)
  let v₁ := scalePoly (R := R) (g ^ M₁) v₁_raw
  let v₁_inv := scalePoly (R := R) (g ^ M₁) v₁_inv_raw
  have hv₁_mul : v₁ * v₁_inv = 1 := by
    rw [← sub_eq_zero, show v₁ * v₁_inv - 1 = scalePoly (R := R) (g ^ M₁) (v₁_raw * v₁_inv_raw - 1) by
      simp [v₁, v₁_inv]]
    ext i
    simp only [scalePoly_coeff, Polynomial.coeff_zero]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [Polynomial.mul_coeff_zero, hv₁_raw0, hv₁_inv_raw0]
    · by_cases his : i ∈ (v₁_raw * v₁_inv_raw - 1).support
      · have hle : m₁ i ≤ M₁ := le_trans (Finset.le_sup (Finset.mem_union_left _ his)) (le_max_left _ _)
        have hpos : 0 < i := Nat.pos_of_ne_zero hi0
        have hpow : M₁ * i = (M₁ * i - m₁ i) + m₁ i :=
          (Nat.sub_add_cancel (le_trans hle (Nat.le_mul_of_pos_right M₁ hpos))).symm
        rw [← pow_mul, hpow, pow_add, ← smul_smul, hm₁ i, smul_zero]
      · have h0 : (v₁_raw * v₁_inv_raw - 1).coeff i = 0 := Polynomial.notMem_support_iff.mp his
        rw [h0, smul_zero]
  have hv₁_inv_mul : v₁_inv * v₁ = 1 := by
    rw [← sub_eq_zero, show v₁_inv * v₁ - 1 = scalePoly (R := R) (g ^ M₁) (v₁_inv_raw * v₁_raw - 1) by
      simp [v₁, v₁_inv]]
    ext i
    simp only [scalePoly_coeff, Polynomial.coeff_zero]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [Polynomial.mul_coeff_zero, hv₁_raw0, hv₁_inv_raw0]
    · by_cases his : i ∈ (v₁_inv_raw * v₁_raw - 1).support
      · have hle : m₂ i ≤ M₁ := le_trans (Finset.le_sup (Finset.mem_union_right _ his)) (le_max_right _ _)
        have hpos : 0 < i := Nat.pos_of_ne_zero hi0
        have hpow : M₁ * i = (M₁ * i - m₂ i) + m₂ i :=
          (Nat.sub_add_cancel (le_trans hle (Nat.le_mul_of_pos_right M₁ hpos))).symm
        rw [← pow_mul, hpow, pow_add, ← smul_smul, hm₂ i, smul_zero]
      · have h0 : (v₁_inv_raw * v₁_raw - 1).coeff i = 0 := Polynomial.notMem_support_iff.mp his
        rw [h0, smul_zero]
  obtain ⟨u₁_base, hu₁_base⟩ : ∃ u₁_base : (Polynomial A_f)ˣ, u₁_base.1 = v₁ :=
    ⟨⟨v₁, v₁_inv, hv₁_mul, hv₁_inv_mul⟩, rfl⟩
  let N_g := M₁ + N₀
  have hv₁_map : Polynomial.mapRingHom φ₁.toRingHom u₁_base.1 = scalePoly (R := R) (g ^ N_g) u.1 := by
    rw [hu₁_base]
    change Polynomial.mapRingHom φ₁.toRingHom (scalePoly (R := R) (g ^ M₁) v₁_raw) = _
    rw [scalePoly_map, hv₁_raw_map, scalePoly_comp, ← pow_add]
  refine ⟨u₁_base, N_g, ?_, hv₁_map⟩
  rw [hu₁_base]
  simp [scalePoly_coeff, v₁, hv₁_raw0]

private lemma quillen_right_shift_lift {E : Type*} [Ring E] [Algebra R E] (f g : R)
    (u : (Polynomial (Localization.Away (f * g) ⊗[R] E))ˣ) :
    ∃ (W_unit : (Polynomial (Polynomial (Localization.Away g ⊗[R] E)))ˣ) (K_f : ℕ),
      W_unit.1.coeff 0 = 1 ∧
      Polynomial.mapRingHom (Polynomial.mapRingHom
        (Algebra.TensorProduct.map (awayToMulRight f g) (AlgHom.id R E)).toRingHom) W_unit.1 =
        scalePoly (R := R) (f ^ K_f) (Polynomial.C u⁻¹.1 * evalShift u.1) := by
  classical
  let A_g := Localization.Away g ⊗[R] E
  let A_fg := Localization.Away (f * g) ⊗[R] E
  let : Ring A_g[X] := inferInstance
  let : Ring A_g[X][X] := inferInstance
  let : Ring A_fg[X] := inferInstance
  let : Ring A_fg[X][X] := inferInstance
  let φ₂ : A_g →ₐ[R] A_fg := Algebra.TensorProduct.map (awayToMulRight f g) (AlgHom.id R E)
  let Ψ : Polynomial (Polynomial A_fg) := Polynomial.C u⁻¹.1 * evalShift u.1
  let Ψ_inv : Polynomial (Polynomial A_fg) := evalShift u⁻¹.1 * Polynomial.C u.1
  have hΨ_mul : Ψ * Ψ_inv = 1 := by
    calc Ψ * Ψ_inv
        = Polynomial.C u⁻¹.1 * (evalShift u.1 * evalShift u⁻¹.1) * Polynomial.C u.1 := by
          simp only [Ψ, Ψ_inv, mul_assoc]
      _ = Polynomial.C u⁻¹.1 * evalShift (u.1 * u⁻¹.1) * Polynomial.C u.1 := by rw [← map_mul]
      _ = Polynomial.C u⁻¹.1 * 1 * Polynomial.C u.1 := by rw [u.mul_inv, map_one]
      _ = Polynomial.C (u⁻¹.1 * u.1) := by rw [mul_one, ← map_mul]
      _ = 1 := by rw [u.inv_mul, map_one]
  have hΨ_inv_mul : Ψ_inv * Ψ = 1 := by
    calc Ψ_inv * Ψ
        = evalShift u⁻¹.1 * (Polynomial.C u.1 * Polynomial.C u⁻¹.1) * evalShift u.1 := by
          simp only [Ψ, Ψ_inv, mul_assoc]
      _ = evalShift u⁻¹.1 * Polynomial.C (u.1 * u⁻¹.1) * evalShift u.1 := by rw [← map_mul]
      _ = evalShift u⁻¹.1 * 1 * evalShift u.1 := by rw [u.mul_inv, map_one]
      _ = evalShift (u⁻¹.1 * u.1) := by rw [mul_one, ← map_mul]
      _ = 1 := by rw [u.inv_mul, map_one]
  have hΨ0 : Ψ.coeff 0 = 1 := by
    simp [Ψ, evalShift_coeff_zero, u.inv_mul]
  have hΨ_inv0 : Ψ_inv.coeff 0 = 1 := by
    simp [Ψ_inv, evalShift_coeff_zero, u.inv_mul]
  -- Step 3: Clear `f`-denominators of `Ψ` and `Ψ_inv` into `Polynomial (Polynomial A_g)`
  let idx_Ψ := (Ψ.support ∪ Ψ_inv.support).biUnion fun j =>
    ((Ψ.coeff j).support ∪ (Ψ_inv.coeff j).support).image (fun i => (j, i))
  obtain ⟨K₁, w_Ψ, hw_Ψ⟩ := exists_pow_smul_finset_mem_range_right f g idx_Ψ
    (fun p : ℕ × ℕ => (Ψ.coeff p.1).coeff p.2)
  obtain ⟨K₂, w_Ψinv, hw_Ψinv⟩ := exists_pow_smul_finset_mem_range_right f g idx_Ψ
    (fun p : ℕ × ℕ => (Ψ_inv.coeff p.1).coeff p.2)
  let K₀ := max K₁ K₂
  let Q_g : Polynomial (Polynomial A_g) :=
    1 + ∑ j ∈ Ψ.support \ {0}, Polynomial.monomial j
      (∑ i ∈ (Ψ.coeff j).support, Polynomial.monomial i ((f ^ (j * K₀ - K₁)) • w_Ψ (j, i)))
  let Q_g_inv : Polynomial (Polynomial A_g) :=
    1 + ∑ j ∈ Ψ_inv.support \ {0}, Polynomial.monomial j
      (∑ i ∈ (Ψ_inv.coeff j).support, Polynomial.monomial i ((f ^ (j * K₀ - K₂)) • w_Ψinv (j, i)))
  have hQ_g0 : Q_g.coeff 0 = 1 := by
    dsimp only [Q_g]
    rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero, coeff_finset_sum,
      Finset.sum_eq_zero, add_zero]
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
    simp [Polynomial.coeff_monomial, hj.2]
  have hQ_g_inv0 : Q_g_inv.coeff 0 = 1 := by
    dsimp only [Q_g_inv]
    rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero, coeff_finset_sum,
      Finset.sum_eq_zero, add_zero]
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
    simp [Polynomial.coeff_monomial, hj.2]
  have hQ_g_map : Polynomial.mapRingHom (Polynomial.mapRingHom φ₂.toRingHom) Q_g =
      scalePoly (R := R) (f ^ K₀) Ψ := by
    have h_lhs : Polynomial.mapRingHom (Polynomial.mapRingHom φ₂.toRingHom) Q_g =
        1 + ∑ j ∈ Ψ.support \ {0}, Polynomial.monomial j
          (∑ i ∈ (Ψ.coeff j).support, Polynomial.monomial i (((f ^ K₀) ^ j) • (Ψ.coeff j).coeff i)) := by
      dsimp only [Q_g]
      rw [map_add, map_one, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j ≠ 0 := (Finset.mem_sdiff.mp hj).2 |> fun h => by simpa using h
      have hjs : j ∈ Ψ.support := (Finset.mem_sdiff.mp hj).1
      rw [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.coe_mapRingHom,
        Polynomial.map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.map_monomial]
      congr 1
      have hmem : (j, i) ∈ idx_Ψ := Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_union_left _ hjs, Finset.mem_image.mpr ⟨i, Finset.mem_union_left _ hi, rfl⟩⟩
      have hle : K₁ ≤ j * K₀ := le_trans (le_max_left K₁ K₂) (Nat.le_mul_of_pos_left K₀ (Nat.pos_of_ne_zero hj0))
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
      change (f ^ (j * K₀ - K₁)) • Algebra.TensorProduct.map (awayToMulRight f g) (AlgHom.id R E) (w_Ψ (j, i)) =
        ((f ^ K₀) ^ j) • (Ψ.coeff j).coeff i
      rw [← hw_Ψ (j, i) hmem, smul_smul, ← pow_add, Nat.sub_add_cancel hle, ← pow_mul, mul_comm j K₀]
    rw [h_lhs]
    ext j i
    rw [scalePoly_coeff, AddMonoidAlgebra.coeff_smul_apply]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [Polynomial.coeff_add, coeff_finset_sum]
      simp [hΨ0, Finsupp.single_apply]
    · rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right (fun h => absurd h hj0),
        zero_add, coeff_finset_sum]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_sdiff, Finset.mem_singleton, hj0, not_false_eq_true, and_true]
      split_ifs with hjs
      · rw [coeff_finset_sum]
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
        split_ifs with his
        · rfl
        · simp [Polynomial.notMem_support_iff.mp his]
      · simp [Polynomial.notMem_support_iff.mp hjs]
  have hQ_g_inv_map : Polynomial.mapRingHom (Polynomial.mapRingHom φ₂.toRingHom) Q_g_inv =
      scalePoly (R := R) (f ^ K₀) Ψ_inv := by
    have h_lhs : Polynomial.mapRingHom (Polynomial.mapRingHom φ₂.toRingHom) Q_g_inv =
        1 + ∑ j ∈ Ψ_inv.support \ {0}, Polynomial.monomial j
          (∑ i ∈ (Ψ_inv.coeff j).support, Polynomial.monomial i (((f ^ K₀) ^ j) • (Ψ_inv.coeff j).coeff i)) := by
      dsimp only [Q_g_inv]
      rw [map_add, map_one, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j ≠ 0 := (Finset.mem_sdiff.mp hj).2 |> fun h => by simpa using h
      have hjs : j ∈ Ψ_inv.support := (Finset.mem_sdiff.mp hj).1
      rw [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.coe_mapRingHom,
        Polynomial.map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.map_monomial]
      congr 1
      have hmem : (j, i) ∈ idx_Ψ := Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_union_right _ hjs, Finset.mem_image.mpr ⟨i, Finset.mem_union_right _ hi, rfl⟩⟩
      have hle : K₂ ≤ j * K₀ := le_trans (le_max_right K₁ K₂) (Nat.le_mul_of_pos_left K₀ (Nat.pos_of_ne_zero hj0))
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
      change (f ^ (j * K₀ - K₂)) • Algebra.TensorProduct.map (awayToMulRight f g) (AlgHom.id R E) (w_Ψinv (j, i)) =
        ((f ^ K₀) ^ j) • (Ψ_inv.coeff j).coeff i
      rw [← hw_Ψinv (j, i) hmem, smul_smul, ← pow_add, Nat.sub_add_cancel hle, ← pow_mul, mul_comm j K₀]
    rw [h_lhs]
    ext j i
    rw [scalePoly_coeff, AddMonoidAlgebra.coeff_smul_apply]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [Polynomial.coeff_add, coeff_finset_sum]
      simp [hΨ_inv0, Finsupp.single_apply]
    · rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right (fun h => absurd h hj0),
        zero_add, coeff_finset_sum]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_sdiff, Finset.mem_singleton, hj0, not_false_eq_true, and_true]
      split_ifs with hjs
      · rw [coeff_finset_sum]
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
        split_ifs with his
        · rfl
        · simp [Polynomial.notMem_support_iff.mp his]
      · simp [Polynomial.notMem_support_iff.mp hjs]
  have hQ_err₁_map : Polynomial.mapRingHom (Polynomial.mapRingHom φ₂.toRingHom)
      (Q_g * Q_g_inv - (1 : Polynomial (Polynomial A_g))) = 0 := by
    rw [map_sub, map_one, map_mul, hQ_g_map, hQ_g_inv_map, ← map_mul, hΨ_mul, map_one, sub_self]
  have hQ_err₂_map : Polynomial.mapRingHom (Polynomial.mapRingHom φ₂.toRingHom)
      (Q_g_inv * Q_g - (1 : Polynomial (Polynomial A_g))) = 0 := by
    rw [map_sub, map_one, map_mul, hQ_g_inv_map, hQ_g_map, ← map_mul, hΨ_inv_mul, map_one, sub_self]
  let idx_Q := ((Q_g * Q_g_inv - (1 : Polynomial (Polynomial A_g))).support ∪
      (Q_g_inv * Q_g - (1 : Polynomial (Polynomial A_g))).support).biUnion fun j =>
    (((Q_g * Q_g_inv - (1 : Polynomial (Polynomial A_g))).coeff j).support ∪
      ((Q_g_inv * Q_g - (1 : Polynomial (Polynomial A_g))).coeff j).support).image (fun i => (j, i))
  have hQ_err₁_zero : ∀ p : ℕ × ℕ, ∃ m : ℕ, (f ^ m) • ((Q_g * Q_g_inv - 1).coeff p.1).coeff p.2 = 0 := by
    intro p
    apply exists_pow_smul_eq_zero_of_map_eq_zero_right f g
    have h := congrArg (fun P : Polynomial (Polynomial A_fg) => (P.coeff p.1).coeff p.2) hQ_err₁_map
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_zero] at h
    exact h
  have hQ_err₂_zero : ∀ p : ℕ × ℕ, ∃ m : ℕ, (f ^ m) • ((Q_g_inv * Q_g - 1).coeff p.1).coeff p.2 = 0 := by
    intro p
    apply exists_pow_smul_eq_zero_of_map_eq_zero_right f g
    have h := congrArg (fun P : Polynomial (Polynomial A_fg) => (P.coeff p.1).coeff p.2) hQ_err₂_map
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_zero] at h
    exact h
  choose k₁ hk₁ using hQ_err₁_zero
  choose k₂ hk₂ using hQ_err₂_zero
  let M₂ := max (idx_Q.sup k₁) (idx_Q.sup k₂)
  let W_g := scalePoly (R := R) (f ^ M₂) Q_g
  let W_g_inv := scalePoly (R := R) (f ^ M₂) Q_g_inv
  have hW_g_mul : W_g * W_g_inv = 1 := by
    rw [← sub_eq_zero, show W_g * W_g_inv - 1 = scalePoly (R := R) (f ^ M₂) (Q_g * Q_g_inv - 1) by
      simp [W_g, W_g_inv]]
    ext j i
    simp only [scalePoly_coeff, AddMonoidAlgebra.coeff_smul_apply]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, hQ_g0, hQ_g_inv0]
      simp
    · by_cases hjs : j ∈ (Q_g * Q_g_inv - 1).support
      · by_cases his : i ∈ ((Q_g * Q_g_inv - 1).coeff j).support
        · have hmem : (j, i) ∈ idx_Q := Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_union_left _ hjs, Finset.mem_image.mpr ⟨i, Finset.mem_union_left _ his, rfl⟩⟩
          have hle : k₁ (j, i) ≤ M₂ := le_trans (Finset.le_sup hmem) (le_max_left _ _)
          have hpos : 0 < j := Nat.pos_of_ne_zero hj0
          have hpow : M₂ * j = (M₂ * j - k₁ (j, i)) + k₁ (j, i) :=
            (Nat.sub_add_cancel (le_trans hle (Nat.le_mul_of_pos_right M₂ hpos))).symm
          rw [← pow_mul, hpow, pow_add, ← smul_smul, hk₁ (j, i), smul_zero, Polynomial.coeff_zero,
            Polynomial.coeff_zero]
        · have h0 : ((Q_g * Q_g_inv - 1).coeff j).coeff i = 0 := Polynomial.notMem_support_iff.mp his
          rw [h0, smul_zero, Polynomial.coeff_zero, Polynomial.coeff_zero]
      · have h0 : (Q_g * Q_g_inv - 1).coeff j = 0 := Polynomial.notMem_support_iff.mp hjs
        rw [h0, Polynomial.coeff_zero, smul_zero, Polynomial.coeff_zero, Polynomial.coeff_zero]
  have hW_g_inv_mul : W_g_inv * W_g = 1 := by
    rw [← sub_eq_zero, show W_g_inv * W_g - 1 = scalePoly (R := R) (f ^ M₂) (Q_g_inv * Q_g - 1) by
      simp [W_g, W_g_inv]]
    ext j i
    simp only [scalePoly_coeff, AddMonoidAlgebra.coeff_smul_apply]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, hQ_g_inv0, hQ_g0]
      simp
    · by_cases hjs : j ∈ (Q_g_inv * Q_g - 1).support
      · by_cases his : i ∈ ((Q_g_inv * Q_g - 1).coeff j).support
        · have hmem : (j, i) ∈ idx_Q := Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_union_right _ hjs, Finset.mem_image.mpr ⟨i, Finset.mem_union_right _ his, rfl⟩⟩
          have hle : k₂ (j, i) ≤ M₂ := le_trans (Finset.le_sup hmem) (le_max_right _ _)
          have hpos : 0 < j := Nat.pos_of_ne_zero hj0
          have hpow : M₂ * j = (M₂ * j - k₂ (j, i)) + k₂ (j, i) :=
            (Nat.sub_add_cancel (le_trans hle (Nat.le_mul_of_pos_right M₂ hpos))).symm
          rw [← pow_mul, hpow, pow_add, ← smul_smul, hk₂ (j, i), smul_zero, Polynomial.coeff_zero,
            Polynomial.coeff_zero]
        · have h0 : ((Q_g_inv * Q_g - 1).coeff j).coeff i = 0 := Polynomial.notMem_support_iff.mp his
          rw [h0, smul_zero, Polynomial.coeff_zero, Polynomial.coeff_zero]
      · have h0 : (Q_g_inv * Q_g - 1).coeff j = 0 := Polynomial.notMem_support_iff.mp hjs
        rw [h0, Polynomial.coeff_zero, smul_zero, Polynomial.coeff_zero, Polynomial.coeff_zero]
  obtain ⟨W_unit, hW_unit⟩ : ∃ W_unit : (Polynomial (Polynomial A_g))ˣ, W_unit.1 = W_g :=
    ⟨⟨W_g, W_g_inv, hW_g_mul, hW_g_inv_mul⟩, rfl⟩
  let K_f := M₂ + K₀
  have hW_g_map : Polynomial.mapRingHom (Polynomial.mapRingHom φ₂.toRingHom) W_unit.1 =
      scalePoly (R := R) (f ^ K_f) Ψ := by
    rw [hW_unit]
    let φ₂_poly : Polynomial A_g →ₐ[R] Polynomial A_fg :=
      { toRingHom := Polynomial.mapRingHom φ₂.toRingHom
        commutes' := fun r => by simp }
    have h_eq : Polynomial.mapRingHom (Polynomial.mapRingHom φ₂.toRingHom) W_g =
        Polynomial.mapRingHom φ₂_poly.toRingHom (scalePoly (R := R) (f ^ M₂) Q_g) := rfl
    rw [h_eq, scalePoly_map, show Polynomial.mapRingHom φ₂_poly.toRingHom Q_g =
      Polynomial.mapRingHom (Polynomial.mapRingHom φ₂.toRingHom) Q_g from rfl,
      hQ_g_map, scalePoly_comp, ← pow_add]
  refine ⟨W_unit, K_f, ?_, hW_g_map⟩
  rw [hW_unit]
  simp [W_g, scalePoly_coeff, hQ_g0]

/-- **Quillen's algebra splitting lemma**:
Let `E` be an `R`-algebra and `f, g : R` be coprime (`IsCoprime f g`). Let
`u : (Polynomial (Localization.Away (f * g) ⊗[R] E))ˣ` satisfy `u(0) = 1`.
Then `u` splits as `u = map(toFg₁) u₁ * map(toFg₂) u₂` where
`u₁ : (Polynomial (Localization.Away f ⊗[R] E))ˣ` and
`u₂ : (Polynomial (Localization.Away g ⊗[R] E))ˣ` both satisfy `uᵢ(0) = 1`. -/
theorem quillen_algebra_splitting {E : Type*} [Ring E] [Algebra R E] (f g : R)
    (hfg : IsCoprime f g)
    (u : (Polynomial (Localization.Away (f * g) ⊗[R] E))ˣ)
    (hu0 : u.1.coeff 0 = 1) :
    ∃ (u₁ : (Polynomial (Localization.Away f ⊗[R] E))ˣ)
      (u₂ : (Polynomial (Localization.Away g ⊗[R] E))ˣ),
      u₁.1.coeff 0 = 1 ∧ u₂.1.coeff 0 = 1 ∧
      Polynomial.mapRingHom (Algebra.TensorProduct.map (awayToMulLeft f g) (AlgHom.id R E)).toRingHom u₁.1 *
        Polynomial.mapRingHom (Algebra.TensorProduct.map (awayToMulRight f g) (AlgHom.id R E)).toRingHom u₂.1 =
        u.1 := by
  let A_f := Localization.Away f ⊗[R] E
  let A_g := Localization.Away g ⊗[R] E
  let A_fg := Localization.Away (f * g) ⊗[R] E
  let φ₁ : A_f →ₐ[R] A_fg := Algebra.TensorProduct.map (awayToMulLeft f g) (AlgHom.id R E)
  let φ₂ : A_g →ₐ[R] A_fg := Algebra.TensorProduct.map (awayToMulRight f g) (AlgHom.id R E)
  obtain ⟨u₁_base, N_g, hu₁_base0, hv₁_map⟩ := quillen_left_unit_lift f g u hu0
  obtain ⟨W_unit, K_f, hW_unit0, hW_g_map⟩ := quillen_right_shift_lift f g u
  obtain ⟨a, b, hab⟩ := hfg.pow (m := K_f) (n := N_g)
  let d : R := b * g ^ N_g
  let u₁ : (Polynomial A_f)ˣ := Units.map (scalePoly (R := R) b).toMonoidHom u₁_base
  let ψ₂ : Polynomial (Polynomial A_g) →+* Polynomial A_g :=
    (evalY (R := R) a).comp (Polynomial.mapRingHom (scalePoly (R := R) d))
  let u₂ : (Polynomial A_g)ˣ := Units.map ψ₂.toMonoidHom W_unit
  refine ⟨u₁, u₂, ?_, ?_, ?_⟩
  · simp only [u₁, Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe]
    simp [scalePoly_coeff, hu₁_base0]
  · simp only [u₂, Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe, ψ₂,
      RingHom.comp_apply]
    rw [evalY_coeff_zero, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    simp [hW_unit0]
  · have h1 : Polynomial.mapRingHom φ₁.toRingHom u₁.1 = scalePoly (R := R) d u.1 := by
      simp only [u₁, Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe]
      rw [scalePoly_map φ₁ b u₁_base.1, hv₁_map, scalePoly_comp]
    have h2 : Polynomial.mapRingHom φ₂.toRingHom u₂.1 = scalePoly (R := R) d u⁻¹.1 * u.1 := by
      dsimp only [u₂, Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe, ψ₂,
        RingHom.comp_apply]
      rw [evalY_map, mapRingHom_scalePoly_comm, hW_g_map, evalY_map_scalePoly]
      simp only [map_mul, Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [evalY_C, ← Polynomial.coe_mapRingHom,
        evalY_map_scalePoly_evalShift (a * f ^ K_f) d (by dsimp [d]; rw [add_comm, hab]) u.1]
    change Polynomial.mapRingHom φ₁.toRingHom u₁.1 * Polynomial.mapRingHom φ₂.toRingHom u₂.1 = u.1
    rw [h1, h2, ← mul_assoc, ← map_mul (scalePoly (R := R) d), u.mul_inv, map_one, one_mul]

private noncomputable def tensorMatrixEquiv (A : Type*) [CommRing A] [Algebra R A]
    (n : Type*) [Fintype n] [DecidableEq n] :
    A ⊗[R] Matrix n n R ≃ₐ[R] Matrix n n A :=
  let f : A ⊗[R] Matrix n n R →ₐ[R] Matrix n n A :=
    Algebra.TensorProduct.lift
      ((Algebra.ofId A (Matrix n n A)).restrictScalars R)
      { toRingHom := (algebraMap R A).mapMatrix
        commutes' := fun r => by
          rw [Matrix.algebraMap_eq_diagonal, Matrix.algebraMap_eq_diagonal]
          ext i j
          by_cases hij : i = j <;> simp [hij] }
      (fun a m => by
        ext i j
        rw [AlgHom.restrictScalars_apply, Algebra.ofId_apply, Matrix.algebraMap_eq_diagonal]
        simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm])
  let g : Matrix n n A →ₗ[R] A ⊗[R] Matrix n n R :=
    { toFun := fun m => ∑ i : n, ∑ j : n, (m i j) ⊗ₜ[R] Matrix.single i j (1 : R)
      map_add' := fun m₁ m₂ => by
        simp only [Matrix.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun r m => by
        simp only [Matrix.smul_apply, RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.smul_tmul'] }
  have hf_tmul : ∀ (a : A) (m₀ : Matrix n n R),
      f (a ⊗ₜ[R] m₀) = a • m₀.map (algebraMap R A) := by
    intro a m₀
    ext i j
    change (Algebra.ofId A (Matrix n n A) a * (algebraMap R A).mapMatrix m₀) i j = _
    rw [Algebra.ofId_apply, Matrix.algebraMap_eq_diagonal]
    simp
  have hfg : f.toLinearMap.comp g = LinearMap.id := by
    ext m i j
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply, g,
      LinearMap.coe_mk, AddHom.coe_mk, map_sum, hf_tmul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, Matrix.single_apply, apply_ite (algebraMap R A),
      map_one, map_zero, mul_ite, mul_one, mul_zero]
    simp [ite_and]
  have hgf : g.comp f.toLinearMap = LinearMap.id := by
    apply TensorProduct.ext'
    intro a m
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply, g,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hm : m = ∑ i : n, ∑ j : n, (m i j) • Matrix.single i j (1 : R) := by
      ext i j
      rw [Matrix.sum_apply]
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    conv_rhs => rw [hm]
    simp only [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hf_tmul, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, mul_comm,
      ← Algebra.smul_def, TensorProduct.smul_tmul]
  AlgEquiv.ofLinearEquiv (LinearEquiv.ofLinearMap f.toLinearMap g hfg hgf)
    (fun x y => f.map_mul x y)

private lemma tensorMatrixEquiv_tmul (A : Type*) [CommRing A] [Algebra R A]
    (n : Type*) [Fintype n] [DecidableEq n] (a : A) (m₀ : Matrix n n R) :
    tensorMatrixEquiv (R := R) A n (a ⊗ₜ[R] m₀) = a • m₀.map (algebraMap R A) := by
  ext i j
  change (Algebra.ofId A (Matrix n n A) a * (algebraMap R A).mapMatrix m₀) i j = _
  rw [Algebra.ofId_apply, Matrix.algebraMap_eq_diagonal]
  simp

/-- **Quillen's `GL_n` splitting lemma**:
Let `f, g : R` be coprime (`IsCoprime f g`). Every matrix `M ∈ GL n (Polynomial (Localization.Away (f * g)))`
with `M(0) = 1` splits as `M = map(toFg₁) M₁ * map(toFg₂) M₂` where
`M₁ ∈ GL n (Polynomial (Localization.Away f))` and `M₂ ∈ GL n (Polynomial (Localization.Away g))`
both satisfy `Mᵢ(0) = 1`. -/
theorem quillen_gl_splitting {n : Type*} [Fintype n] [DecidableEq n] (f g : R)
    (hfg : IsCoprime f g)
    (M : Matrix.GeneralLinearGroup n (Polynomial (Localization.Away (f * g))))
    (hM0 : ∀ i j, (M.1 i j).coeff 0 = (1 : Matrix n n (Localization.Away (f * g))) i j) :
    ∃ (M₁ : Matrix.GeneralLinearGroup n (Polynomial (Localization.Away f)))
      (M₂ : Matrix.GeneralLinearGroup n (Polynomial (Localization.Away g))),
      (∀ i j, (M₁.1 i j).coeff 0 = (1 : Matrix n n (Localization.Away f)) i j) ∧
      (∀ i j, (M₂.1 i j).coeff 0 = (1 : Matrix n n (Localization.Away g)) i j) ∧
      (M₁.1.map (Polynomial.mapRingHom (awayToMulLeft f g).toRingHom)) *
        (M₂.1.map (Polynomial.mapRingHom (awayToMulRight f g).toRingHom)) = M.1 := by
  let e := fun (A : Type _) [CommRing A] [Algebra R A] =>
    ((matPolyEquiv : Matrix n n (Polynomial A) ≃ₐ[A]
        Polynomial (Matrix n n A)).restrictScalars R).trans
      (Polynomial.mapAlgEquiv (tensorMatrixEquiv (R := R) A n).symm)
  have he_coeff : ∀ (A : Type _) [CommRing A] [Algebra R A]
      (m : Matrix n n (Polynomial A)) (k : ℕ),
      (e A m).coeff k = (tensorMatrixEquiv (R := R) A n).symm (m.map fun p => p.coeff k) := by
    intro A _ _ m k
    dsimp [e]
    rw [Polynomial.coeff_map]
    refine congrArg (tensorMatrixEquiv (R := R) A n).symm ?_
    ext i j
    rw [Matrix.map_apply, matPolyEquiv_coeff_apply]
  have he_nat : ∀ (A B : Type _) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
      (φ : A →ₐ[R] B) (m : Matrix n n (Polynomial A)),
      e B (m.map (Polynomial.mapRingHom φ.toRingHom)) =
        (e A m).map (Algebra.TensorProduct.map φ (AlgHom.id R (Matrix n n R))).toRingHom := by
    intro A B _ _ _ _ φ m
    ext k
    rw [Polynomial.coeff_map, he_coeff]
    apply (tensorMatrixEquiv (R := R) B n).injective
    rw [AlgEquiv.apply_symm_apply]
    have hmap : ∀ x : A ⊗[R] Matrix n n R,
        tensorMatrixEquiv (R := R) B n
            ((Algebra.TensorProduct.map φ (AlgHom.id R (Matrix n n R))) x) =
          (tensorMatrixEquiv (R := R) A n x).map φ := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a m₀ =>
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          tensorMatrixEquiv_tmul, tensorMatrixEquiv_tmul]
        ext i j
        simp [smul_eq_mul, φ.commutes]
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy]
        ext i j
        simp [map_add]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hmap, he_coeff, AlgEquiv.apply_symm_apply]
    ext i j
    simp [Polynomial.coeff_map]
  let u : (Polynomial (Localization.Away (f * g) ⊗[R] Matrix n n R))ˣ :=
    Units.map (e (Localization.Away (f * g))).toRingHom.toMonoidHom M
  have hu0 : u.1.coeff 0 = 1 := by
    change (e (Localization.Away (f * g)) M.1).coeff 0 = 1
    rw [he_coeff]
    have hM_map : (M.1.map fun p => p.coeff 0) = 1 := by
      ext i j
      exact hM0 i j
    rw [hM_map, map_one]
  obtain ⟨u₁, u₂, hu₁0, hu₂0, hu_eq⟩ :=
    quillen_algebra_splitting (E := Matrix n n R) f g hfg u hu0
  let M₁ : Matrix.GeneralLinearGroup n (Polynomial (Localization.Away f)) :=
    Units.map (e (Localization.Away f)).symm.toRingHom.toMonoidHom u₁
  let M₂ : Matrix.GeneralLinearGroup n (Polynomial (Localization.Away g)) :=
    Units.map (e (Localization.Away g)).symm.toRingHom.toMonoidHom u₂
  refine ⟨M₁, M₂, ?_, ?_, ?_⟩
  · intro i j
    have h1 : (e (Localization.Away f) M₁.1).coeff 0 = 1 := by
      change (e (Localization.Away f) ((e (Localization.Away f)).symm u₁.1)).coeff 0 = 1
      rw [AlgEquiv.apply_symm_apply]
      exact hu₁0
    rw [he_coeff] at h1
    have h2 : M₁.1.map (fun p => p.coeff 0) = 1 := by
      simpa using congrArg (tensorMatrixEquiv (Localization.Away f) n) h1
    exact congrFun (congrFun h2 i) j
  · intro i j
    have h1 : (e (Localization.Away g) M₂.1).coeff 0 = 1 := by
      change (e (Localization.Away g) ((e (Localization.Away g)).symm u₂.1)).coeff 0 = 1
      rw [AlgEquiv.apply_symm_apply]
      exact hu₂0
    rw [he_coeff] at h1
    have h2 : M₂.1.map (fun p => p.coeff 0) = 1 := by
      simpa using congrArg (tensorMatrixEquiv (Localization.Away g) n) h1
    exact congrFun (congrFun h2 i) j
  · apply (e (Localization.Away (f * g))).injective
    rw [map_mul, he_nat, he_nat]
    have hM₁ : e (Localization.Away f) M₁.1 = u₁.1 := (e (Localization.Away f)).apply_symm_apply u₁.1
    have hM₂ : e (Localization.Away g) M₂.1 = u₂.1 := (e (Localization.Away g)).apply_symm_apply u₂.1
    rw [hM₁, hM₂]
    exact hu_eq

end SplittingLemma

section Patching

open scoped TensorProduct

universe u v w

/-- A module `M` over `R[X]` is *extended from `R`* if there exists an `R`-module `N`
such that `M` is isomorphic as an `R[X]`-module to `R[X] ⊗[R] N`. -/
def IsExtended (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module (Polynomial R) M] : Prop :=
  ∃ (N : Type (max u v)) (_ : AddCommGroup N) (_ : Module R N),
    Nonempty (M ≃ₗ[Polynomial R] Polynomial R ⊗[R] N)

/-- A module `M` over `R[X]` is *extended after base change to `A`* if `A[X] ⊗[R[X]] M`
is extended from `A`. -/
def IsExtendedBase (R : Type u) [CommRing R] (A : Type w) [CommRing A] [Algebra R A]
    (M : Type v) [AddCommGroup M] [Module (Polynomial R) M] : Prop :=
  letI : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  IsExtended A (Polynomial A ⊗[Polynomial R] M)

/-- A module `M` over `R[X]` is *extended at `f : R`* if `M_f` is extended from `R_f`. -/
def IsExtendedAt (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module (Polynomial R) M] (f : R) : Prop :=
  IsExtendedBase R (Localization.Away f) M

/-- A module `M` over `R[X]` is *extended at a prime ideal `𝔪`* if `M_𝔪` is extended
from `R_𝔪`. -/
def IsExtendedAtMaximal (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module (Polynomial R) M] (𝔪 : Ideal R) [𝔪.IsPrime] : Prop :=
  IsExtendedBase R (Localization.AtPrime 𝔪) M

private noncomputable def polyEvalZeroTensorEquiv (R : Type u) [CommRing R] (N : Type (max u v))
    [AddCommGroup N] [Module R N] :
    letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
    R ⊗[Polynomial R] (Polynomial R ⊗[R] N) ≃ₗ[R] N := by
  let : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
  have : IsScalarTower R (Polynomial R) R :=
    IsScalarTower.of_algebraMap_eq (fun r => (Polynomial.coeff_C_zero).symm)
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange R (Polynomial R) R R N).trans
    (TensorProduct.lid R N)

private noncomputable def polyBaseChangeTensorEquiv (R : Type u) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] (N : Type (max u v)) [AddCommGroup N] [Module R N] :
    letI : Algebra (Polynomial R) (Polynomial A) :=
      (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
    Polynomial A ⊗[Polynomial R] (Polynomial R ⊗[R] N) ≃ₗ[Polynomial A]
      Polynomial A ⊗[A] (A ⊗[R] N) := by
  letI : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  haveI : IsScalarTower R (Polynomial R) (Polynomial A) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap R (Polynomial A) r = Polynomial.map (algebraMap R A) (Polynomial.C r)
      simp)
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange R (Polynomial R) (Polynomial A)
    (Polynomial A) N).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A (Polynomial A) (Polynomial A) N).symm

private lemma isExtended_iff_tensor_zero (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module (Polynomial R) M] :
    letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
    IsExtended R M ↔ Nonempty (M ≃ₗ[Polynomial R] Polynomial R ⊗[R] (R ⊗[Polynomial R] M)) := by
  let : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
  have : IsScalarTower R (Polynomial R) R :=
    IsScalarTower.of_algebraMap_eq (fun r => (Polynomial.coeff_C_zero).symm)
  constructor
  · rintro ⟨N, _, _, ⟨φ⟩⟩
    have h1 : R ⊗[Polynomial R] M ≃ₗ[R] N :=
      (LinearEquiv.baseChange (Polynomial R) R _ _ φ).trans (polyEvalZeroTensorEquiv R N)
    refine ⟨φ.trans (LinearEquiv.baseChange R (Polynomial R) _ _ h1.symm)⟩
  · rintro ⟨φ⟩
    exact ⟨R ⊗[Polynomial R] M, inferInstance, inferInstance, ⟨φ⟩⟩

private lemma isExtended_baseChange (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] (M : Type v) [AddCommGroup M] [Module (Polynomial R) M]
    (h : IsExtended R M) : IsExtendedBase R A M := by
  let : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  rcases h with ⟨N, _, _, ⟨φ⟩⟩
  refine ⟨A ⊗[R] N, inferInstance, inferInstance, ⟨?_⟩⟩
  exact (LinearEquiv.baseChange (Polynomial R) (Polynomial A) M (Polynomial R ⊗[R] N) φ).trans
    (polyBaseChangeTensorEquiv R A N)

private lemma isExtendedBase_trans (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] (B : Type u) [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] (M : Type v) [AddCommGroup M] [Module (Polynomial R) M]
    (h : IsExtendedBase R A M) : IsExtendedBase R B M := by
  let : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  let : Algebra (Polynomial R) (Polynomial B) :=
    (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
  let : Algebra (Polynomial A) (Polynomial B) :=
    (Polynomial.mapRingHom (algebraMap A B)).toAlgebra
  have : IsScalarTower (Polynomial R) (Polynomial A) (Polynomial B) :=
    IsScalarTower.of_algebraMap_eq (fun p => by
      change Polynomial.map (algebraMap R B) p =
        Polynomial.map (algebraMap A B) (Polynomial.map (algebraMap R A) p)
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R A B])
  have hB : IsExtendedBase A B (Polynomial A ⊗[Polynomial R] M) :=
    isExtended_baseChange A B (Polynomial A ⊗[Polynomial R] M) h
  rcases hB with ⟨N, _, _, ⟨φ⟩⟩
  refine ⟨N, inferInstance, inferInstance, ⟨?_⟩⟩
  have e : Polynomial B ⊗[Polynomial R] M ≃ₗ[Polynomial B]
      Polynomial B ⊗[Polynomial A] (Polynomial A ⊗[Polynomial R] M) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (Polynomial R) (Polynomial A)
      (Polynomial B) (Polynomial B) M).symm
  exact e.trans φ

/-- Zariski descent for `S`-linear maps along a coprime pair `a, b : S`:
given `φ₁ : S_a ⊗[S] P →ₗ[S_a] S_a ⊗[S] Q` and `φ₂ : S_b ⊗[S] P →ₗ[S_b] S_b ⊗[S] Q`
that agree on `1 ⊗ₜ p` in `S_{ab} ⊗[S] Q`, there is a unique `S`-linear map `ψ : P →ₗ[S] Q`
satisfying `1 ⊗ₜ ψ p = φ₁ (1 ⊗ₜ p)` and `1 ⊗ₜ ψ p = φ₂ (1 ⊗ₜ p)`. -/
private lemma zariski_descent_hom {S : Type u} [CommRing S] (a b : S) (hab : IsCoprime a b)
    (P Q : Type*) [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]
    (φ₁ : Localization.Away a ⊗[S] P →ₗ[Localization.Away a] Localization.Away a ⊗[S] Q)
    (φ₂ : Localization.Away b ⊗[S] P →ₗ[Localization.Away b] Localization.Away b ⊗[S] Q)
    (h_agree : ∀ p : P,
      LinearMap.rTensor Q (awayToMulLeft a b).toLinearMap (φ₁ ((1 : Localization.Away a) ⊗ₜ[S] p)) =
        LinearMap.rTensor Q (awayToMulRight a b).toLinearMap (φ₂ ((1 : Localization.Away b) ⊗ₜ[S] p))) :
    ∃! ψ : P →ₗ[S] Q, ∀ p : P,
      (1 : Localization.Away a) ⊗ₜ[S] ψ p = φ₁ ((1 : Localization.Away a) ⊗ₜ[S] p) ∧
      (1 : Localization.Away b) ⊗ₜ[S] ψ p = φ₂ ((1 : Localization.Away b) ⊗ₜ[S] p) := by
  have : IsLocalizedModule (Submonoid.powers a)
      (TensorProduct.mk S (Localization.Away a) Q 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers a) (Localization.Away a) _).mpr
      (TensorProduct.isBaseChange _ _ _)
  have : IsLocalizedModule (Submonoid.powers b)
      (TensorProduct.mk S (Localization.Away b) Q 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers b) (Localization.Away b) _).mpr
      (TensorProduct.isBaseChange _ _ _)
  have : IsLocalizedModule (Submonoid.powers (a * b))
      (TensorProduct.mk S (Localization.Away (a * b)) Q 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers (a * b)) (Localization.Away (a * b)) _).mpr
      (TensorProduct.isBaseChange _ _ _)
  have huniq : ∀ p : P, ∀ q₁ q₂ : Q,
      (1 : Localization.Away a) ⊗ₜ[S] q₁ = φ₁ ((1 : Localization.Away a) ⊗ₜ[S] p) →
      (1 : Localization.Away b) ⊗ₜ[S] q₁ = φ₂ ((1 : Localization.Away b) ⊗ₜ[S] p) →
      (1 : Localization.Away a) ⊗ₜ[S] q₂ = φ₁ ((1 : Localization.Away a) ⊗ₜ[S] p) →
      (1 : Localization.Away b) ⊗ₜ[S] q₂ = φ₂ ((1 : Localization.Away b) ⊗ₜ[S] p) →
      q₁ = q₂ := by
    intro p q₁ q₂ ha₁ hb₁ ha₂ hb₂
    have ha_eq : TensorProduct.mk S (Localization.Away a) Q 1 q₁ =
        TensorProduct.mk S (Localization.Away a) Q 1 q₂ := ha₁.trans ha₂.symm
    have hb_eq : TensorProduct.mk S (Localization.Away b) Q 1 q₁ =
        TensorProduct.mk S (Localization.Away b) Q 1 q₂ := hb₁.trans hb₂.symm
    rw [← sub_eq_zero, ← map_sub, IsLocalizedModule.eq_zero_iff (Submonoid.powers a)] at ha_eq
    rw [← sub_eq_zero, ← map_sub, IsLocalizedModule.eq_zero_iff (Submonoid.powers b)] at hb_eq
    rcases ha_eq with ⟨⟨_, m, rfl⟩, hm⟩
    rcases hb_eq with ⟨⟨_, n, rfl⟩, hn⟩
    simp only [Submonoid.smul_def, smul_sub, sub_eq_zero] at hm hn
    obtain ⟨u, v, huv⟩ := hab.pow (m := m) (n := n)
    have h1 : (u * a ^ m + v * b ^ n) • q₁ = (u * a ^ m + v * b ^ n) • q₂ := by
      simp only [add_smul, mul_smul]
      rw [hm, hn]
    simpa [huv] using h1
  have hex : ∀ p : P, ∃ q : Q,
      (1 : Localization.Away a) ⊗ₜ[S] q = φ₁ ((1 : Localization.Away a) ⊗ₜ[S] p) ∧
      (1 : Localization.Away b) ⊗ₜ[S] q = φ₂ ((1 : Localization.Away b) ⊗ₜ[S] p) := by
    intro p
    obtain ⟨⟨q₁, ⟨_, n₁, rfl⟩⟩, hq₁⟩ := IsLocalizedModule.surj (Submonoid.powers a)
      (TensorProduct.mk S (Localization.Away a) Q 1) (φ₁ ((1 : Localization.Away a) ⊗ₜ[S] p))
    obtain ⟨⟨q₂, ⟨_, n₂, rfl⟩⟩, hq₂⟩ := IsLocalizedModule.surj (Submonoid.powers b)
      (TensorProduct.mk S (Localization.Away b) Q 1) (φ₂ ((1 : Localization.Away b) ⊗ₜ[S] p))
    simp only [Submonoid.smul_def] at hq₁ hq₂
    change a ^ n₁ • φ₁ ((1 : Localization.Away a) ⊗ₜ[S] p) = (1 : Localization.Away a) ⊗ₜ[S] q₁ at hq₁
    change b ^ n₂ • φ₂ ((1 : Localization.Away b) ⊗ₜ[S] p) = (1 : Localization.Away b) ⊗ₜ[S] q₂ at hq₂
    have h_ab : (1 : Localization.Away (a * b)) ⊗ₜ[S] (b ^ n₂ • q₁) =
        (1 : Localization.Away (a * b)) ⊗ₜ[S] (a ^ n₁ • q₂) := by
      have hL := congrArg (LinearMap.rTensor Q (awayToMulLeft a b).toLinearMap) hq₁
      have hR := congrArg (LinearMap.rTensor Q (awayToMulRight a b).toLinearMap) hq₂
      have hL' : (1 : Localization.Away (a * b)) ⊗ₜ[S] (b ^ n₂ • q₁) =
          (a ^ n₁ * b ^ n₂) • LinearMap.rTensor Q (awayToMulLeft a b).toLinearMap
            (φ₁ ((1 : Localization.Away a) ⊗ₜ[S] p)) := by
        rw [mul_comm (a ^ n₁), mul_smul, ← map_smul, hL]
        simp
      have hR' : (1 : Localization.Away (a * b)) ⊗ₜ[S] (a ^ n₁ • q₂) =
          (a ^ n₁ * b ^ n₂) • LinearMap.rTensor Q (awayToMulRight a b).toLinearMap
            (φ₂ ((1 : Localization.Away b) ⊗ₜ[S] p)) := by
        rw [mul_smul, ← map_smul, hR]
        simp
      rw [hL', hR', h_agree p]
    have h_ab' : TensorProduct.mk S (Localization.Away (a * b)) Q 1 (b ^ n₂ • q₁ - a ^ n₁ • q₂) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact h_ab
    rw [IsLocalizedModule.eq_zero_iff (Submonoid.powers (a * b))] at h_ab'
    rcases h_ab' with ⟨⟨_, k, rfl⟩, hk⟩
    simp only [Submonoid.smul_def, smul_sub, sub_eq_zero] at hk
    have hk' : b ^ (n₂ + k) • (a ^ k • q₁) = a ^ (n₁ + k) • (b ^ k • q₂) := by
      have h_lhs : b ^ (n₂ + k) • (a ^ k • q₁) = (a * b) ^ k • (b ^ n₂ • q₁) := by
        rw [← mul_smul, ← mul_smul, mul_pow]
        congr 1; ring
      have h_rhs : a ^ (n₁ + k) • (b ^ k • q₂) = (a * b) ^ k • (a ^ n₁ • q₂) := by
        rw [← mul_smul, ← mul_smul, mul_pow]
        congr 1; ring
      rw [h_lhs, h_rhs, hk]
    obtain ⟨u, v, huv⟩ := hab.pow (m := n₁ + k) (n := n₂ + k)
    let q := u • (a ^ k • q₁) + v • (b ^ k • q₂)
    refine ⟨q, ?_, ?_⟩
    · have ha : a ^ (n₁ + k) • q = a ^ k • q₁ := by
        dsimp [q]
        calc a ^ (n₁ + k) • (u • a ^ k • q₁ + v • b ^ k • q₂)
            = u • a ^ (n₁ + k) • a ^ k • q₁ + v • a ^ (n₁ + k) • b ^ k • q₂ := by
              rw [smul_add, smul_comm (a ^ (n₁ + k)) u, smul_comm (a ^ (n₁ + k)) v]
          _ = u • a ^ (n₁ + k) • a ^ k • q₁ + v • b ^ (n₂ + k) • a ^ k • q₁ := by
              rw [hk']
          _ = (u * a ^ (n₁ + k) + v * b ^ (n₂ + k)) • (a ^ k • q₁) := by
              rw [add_smul, mul_smul, mul_smul]
          _ = a ^ k • q₁ := by rw [huv, one_smul]
      have ha_eq : (a ^ (n₁ + k)) • ((1 : Localization.Away a) ⊗ₜ[S] q) =
          (a ^ (n₁ + k)) • φ₁ ((1 : Localization.Away a) ⊗ₜ[S] p) := by
        rw [← TensorProduct.tmul_smul, ha, TensorProduct.tmul_smul, pow_add,
          mul_comm (a ^ n₁) (a ^ k), mul_smul, ← hq₁]
      obtain ⟨ua, hua⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).pow (n₁ + k)
      have hua_eq : ua • ((1 : Localization.Away a) ⊗ₜ[S] q) =
          ua • φ₁ ((1 : Localization.Away a) ⊗ₜ[S] p) := by
        simpa [Units.smul_def, hua, ← map_pow, algebraMap_smul] using ha_eq
      simpa using congrArg (fun z => ua⁻¹ • z) hua_eq
    · have hb : b ^ (n₂ + k) • q = b ^ k • q₂ := by
        dsimp [q]
        calc b ^ (n₂ + k) • (u • a ^ k • q₁ + v • b ^ k • q₂)
            = u • b ^ (n₂ + k) • a ^ k • q₁ + v • b ^ (n₂ + k) • b ^ k • q₂ := by
              rw [smul_add, smul_comm (b ^ (n₂ + k)) u, smul_comm (b ^ (n₂ + k)) v]
          _ = u • a ^ (n₁ + k) • b ^ k • q₂ + v • b ^ (n₂ + k) • b ^ k • q₂ := by
              rw [hk']
          _ = (u * a ^ (n₁ + k) + v * b ^ (n₂ + k)) • (b ^ k • q₂) := by
              rw [add_smul, mul_smul, mul_smul]
          _ = b ^ k • q₂ := by rw [huv, one_smul]
      have hb_eq : (b ^ (n₂ + k)) • ((1 : Localization.Away b) ⊗ₜ[S] q) =
          (b ^ (n₂ + k)) • φ₂ ((1 : Localization.Away b) ⊗ₜ[S] p) := by
        rw [← TensorProduct.tmul_smul, hb, TensorProduct.tmul_smul, pow_add,
          mul_comm (b ^ n₂) (b ^ k), mul_smul, ← hq₂]
      obtain ⟨ub, hub⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away b) b).pow (n₂ + k)
      have hub_eq : ub • ((1 : Localization.Away b) ⊗ₜ[S] q) =
          ub • φ₂ ((1 : Localization.Away b) ⊗ₜ[S] p) := by
        simpa [Units.smul_def, hub, ← map_pow, algebraMap_smul] using hb_eq
      simpa using congrArg (fun z => ub⁻¹ • z) hub_eq
  choose f hf using hex
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, hf, ?_⟩
  · intro p₁ p₂
    refine huniq (p₁ + p₂) (f (p₁ + p₂)) (f p₁ + f p₂) (hf _).1 (hf _).2 ?_ ?_
    · rw [TensorProduct.tmul_add, (hf p₁).1, (hf p₂).1, ← map_add, ← TensorProduct.tmul_add]
    · rw [TensorProduct.tmul_add, (hf p₁).2, (hf p₂).2, ← map_add, ← TensorProduct.tmul_add]
  · intro r p
    refine huniq (r • p) (f (r • p)) (r • f p) (hf _).1 (hf _).2 ?_ ?_
    · rw [TensorProduct.tmul_smul, (hf p).1, ← LinearMap.map_smul_of_tower,
        ← TensorProduct.tmul_smul]
    · rw [TensorProduct.tmul_smul, (hf p).2, ← LinearMap.map_smul_of_tower,
        ← TensorProduct.tmul_smul]
  · intro ψ' hψ'
    ext p
    exact huniq p (ψ' p) (f p) (hψ' p).1 (hψ' p).2 (hf p).1 (hf p).2

/-- Zariski descent for module isomorphisms along a coprime pair `a, b : S`:
if `P` and `Q` become isomorphic over `S_a` and `S_b` via isomorphisms that agree over `S_{ab}`,
then `P ≃ₗ[S] Q`. -/
private lemma zariski_descent_equiv {S : Type u} [CommRing S] (a b : S) (hab : IsCoprime a b)
    (P Q : Type*) [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]
    (φ₁ : Localization.Away a ⊗[S] P ≃ₗ[Localization.Away a] Localization.Away a ⊗[S] Q)
    (φ₂ : Localization.Away b ⊗[S] P ≃ₗ[Localization.Away b] Localization.Away b ⊗[S] Q)
    (h_agree : ∀ p : P,
      LinearMap.rTensor Q (awayToMulLeft a b).toLinearMap (φ₁ ((1 : Localization.Away a) ⊗ₜ[S] p)) =
        LinearMap.rTensor Q (awayToMulRight a b).toLinearMap (φ₂ ((1 : Localization.Away b) ⊗ₜ[S] p))) :
    Nonempty (P ≃ₗ[S] Q) := by
  let : Algebra (Localization.Away a) (Localization.Away (a * b)) :=
    (awayToMulLeft a b).toRingHom.toAlgebra
  let : Algebra (Localization.Away b) (Localization.Away (a * b)) :=
    (awayToMulRight a b).toRingHom.toAlgebra
  have : IsScalarTower S (Localization.Away a) (Localization.Away (a * b)) :=
    IsScalarTower.of_algebraMap_eq (fun s => ((awayToMulLeft a b).commutes s).symm)
  have : IsScalarTower S (Localization.Away b) (Localization.Away (a * b)) :=
    IsScalarTower.of_algebraMap_eq (fun s => ((awayToMulRight a b).commutes s).symm)
  let Φ₁ : Localization.Away (a * b) ⊗[S] P ≃ₗ[Localization.Away (a * b)]
      Localization.Away (a * b) ⊗[S] Q :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange S (Localization.Away a)
      (Localization.Away (a * b)) (Localization.Away (a * b)) P).symm.trans
      ((LinearEquiv.baseChange _ _ _ _ φ₁).trans
        (TensorProduct.AlgebraTensorModule.cancelBaseChange S (Localization.Away a)
          (Localization.Away (a * b)) (Localization.Away (a * b)) Q))
  let Φ₂ : Localization.Away (a * b) ⊗[S] P ≃ₗ[Localization.Away (a * b)]
      Localization.Away (a * b) ⊗[S] Q :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange S (Localization.Away b)
      (Localization.Away (a * b)) (Localization.Away (a * b)) P).symm.trans
      ((LinearEquiv.baseChange _ _ _ _ φ₂).trans
        (TensorProduct.AlgebraTensorModule.cancelBaseChange S (Localization.Away b)
          (Localization.Away (a * b)) (Localization.Away (a * b)) Q))
  have hΦ₁_tmul_P : ∀ x : Localization.Away a ⊗[S] P,
      (TensorProduct.AlgebraTensorModule.cancelBaseChange S (Localization.Away a)
        (Localization.Away (a * b)) (Localization.Away (a * b)) P) ((1 : Localization.Away (a * b)) ⊗ₜ x) =
        LinearMap.rTensor P (awayToMulLeft a b).toLinearMap x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r m =>
      simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
      rw [Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  have hΦ₁_tmul_Q : ∀ x : Localization.Away a ⊗[S] Q,
      (TensorProduct.AlgebraTensorModule.cancelBaseChange S (Localization.Away a)
        (Localization.Away (a * b)) (Localization.Away (a * b)) Q) ((1 : Localization.Away (a * b)) ⊗ₜ x) =
        LinearMap.rTensor Q (awayToMulLeft a b).toLinearMap x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r m =>
      simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
      rw [Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  have hΦ₂_tmul_P : ∀ x : Localization.Away b ⊗[S] P,
      (TensorProduct.AlgebraTensorModule.cancelBaseChange S (Localization.Away b)
        (Localization.Away (a * b)) (Localization.Away (a * b)) P) ((1 : Localization.Away (a * b)) ⊗ₜ x) =
        LinearMap.rTensor P (awayToMulRight a b).toLinearMap x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r m =>
      simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
      rw [Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  have hΦ₂_tmul_Q : ∀ x : Localization.Away b ⊗[S] Q,
      (TensorProduct.AlgebraTensorModule.cancelBaseChange S (Localization.Away b)
        (Localization.Away (a * b)) (Localization.Away (a * b)) Q) ((1 : Localization.Away (a * b)) ⊗ₜ x) =
        LinearMap.rTensor Q (awayToMulRight a b).toLinearMap x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r m =>
      simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
      rw [Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  have hΦ_eq : Φ₁ = Φ₂ := by
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.restrictScalars_injective S
    apply TensorProduct.ext'
    intro r p
    have hr : r ⊗ₜ[S] p = r • ((1 : Localization.Away (a * b)) ⊗ₜ[S] p) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change Φ₁ (r ⊗ₜ[S] p) = Φ₂ (r ⊗ₜ[S] p)
    rw [hr, map_smul, map_smul]
    congr 1
    simp only [Φ₁, Φ₂, LinearEquiv.trans_apply,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
      LinearEquiv.baseChange_tmul, hΦ₁_tmul_Q, hΦ₂_tmul_Q]
    exact h_agree p
  have h_agree_symm : ∀ q : Q,
      LinearMap.rTensor P (awayToMulLeft a b).toLinearMap (φ₁.symm ((1 : Localization.Away a) ⊗ₜ[S] q)) =
        LinearMap.rTensor P (awayToMulRight a b).toLinearMap (φ₂.symm ((1 : Localization.Away b) ⊗ₜ[S] q)) := by
    intro q
    have hq := congrArg (fun (e : Localization.Away (a * b) ⊗[S] P ≃ₗ[Localization.Away (a * b)]
        Localization.Away (a * b) ⊗[S] Q) => e.symm ((1 : Localization.Away (a * b)) ⊗ₜ[S] q)) hΦ_eq
    simp only [Φ₁, Φ₂, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
      LinearEquiv.baseChange_symm_tmul] at hq
    rw [hΦ₁_tmul_P, hΦ₂_tmul_P] at hq
    exact hq
  obtain ⟨ψ, hψ, _⟩ := zariski_descent_hom a b hab P Q φ₁.toLinearMap φ₂.toLinearMap h_agree
  obtain ⟨ψ_inv, hψ_inv, _⟩ :=
    zariski_descent_hom a b hab Q P φ₁.symm.toLinearMap φ₂.symm.toLinearMap h_agree_symm
  obtain ⟨idP, _, hidP_uniq⟩ := zariski_descent_hom a b hab P P
    (LinearMap.id : Localization.Away a ⊗[S] P →ₗ[Localization.Away a] Localization.Away a ⊗[S] P)
    (LinearMap.id : Localization.Away b ⊗[S] P →ₗ[Localization.Away b] Localization.Away b ⊗[S] P)
    (fun p => by simp)
  obtain ⟨idQ, _, hidQ_uniq⟩ := zariski_descent_hom a b hab Q Q
    (LinearMap.id : Localization.Away a ⊗[S] Q →ₗ[Localization.Away a] Localization.Away a ⊗[S] Q)
    (LinearMap.id : Localization.Away b ⊗[S] Q →ₗ[Localization.Away b] Localization.Away b ⊗[S] Q)
    (fun q => by simp)
  have h_left : ψ_inv.comp ψ = LinearMap.id := by
    have h1 : ψ_inv.comp ψ = idP := hidP_uniq (ψ_inv.comp ψ) fun p =>
      ⟨(hψ_inv (ψ p)).1.trans ((congrArg φ₁.symm (hψ p).1).trans (φ₁.symm_apply_apply _)),
       (hψ_inv (ψ p)).2.trans ((congrArg φ₂.symm (hψ p).2).trans (φ₂.symm_apply_apply _))⟩
    have h2 : LinearMap.id = idP := hidP_uniq LinearMap.id (fun _ => ⟨rfl, rfl⟩)
    exact h1.trans h2.symm
  have h_right : ψ.comp ψ_inv = LinearMap.id := by
    have h1 : ψ.comp ψ_inv = idQ := hidQ_uniq (ψ.comp ψ_inv) fun q =>
      ⟨(hψ (ψ_inv q)).1.trans ((congrArg φ₁ (hψ_inv q).1).trans (φ₁.apply_symm_apply _)),
       (hψ (ψ_inv q)).2.trans ((congrArg φ₂ (hψ_inv q).2).trans (φ₂.apply_symm_apply _))⟩
    have h2 : LinearMap.id = idQ := hidQ_uniq LinearMap.id (fun _ => ⟨rfl, rfl⟩)
    exact h1.trans h2.symm
  exact ⟨LinearEquiv.ofLinearMap ψ ψ_inv h_right h_left⟩

/-- For a commutative `R`-algebra `A` and a (possibly noncommutative) `R`-algebra `E`,
`(A ⊗[R] E)[X] ≃ₐ[R] A[X] ⊗[R] E`. -/
private noncomputable def polyTensorHom (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] (E : Type*) [Ring E] [Algebra R E] :
    Polynomial A ⊗[R] E →ₐ[R] Polynomial (A ⊗[R] E) :=
  let incL : A →ₐ[R] A ⊗[R] E := Algebra.TensorProduct.includeLeft
  let incR : E →ₐ[R] A ⊗[R] E := Algebra.TensorProduct.includeRight
  Algebra.TensorProduct.lift
    (Polynomial.mapAlgHom incL)
    ((Polynomial.CAlgHom (R := R) (A := A ⊗[R] E)).comp incR)
    (fun p e => by
      rw [commute_iff_eq]
      ext k
      simp only [AlgHom.coe_comp, Function.comp_apply, Polynomial.CAlgHom_apply,
        Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coe_mapAlgHom,
        Polynomial.coeff_map]
      simp [incL, incR, Algebra.TensorProduct.tmul_mul_tmul])

/-- For a commutative `R`-algebra `A` and a (possibly noncommutative) `R`-algebra `E`,
`(A ⊗[R] E)[X] ≃ₐ[R] A[X] ⊗[R] E`. -/
private noncomputable def polyTensorEquiv (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] (E : Type*) [Ring E] [Algebra R E] :
    Polynomial (A ⊗[R] E) ≃ₐ[R] Polynomial A ⊗[R] E :=
  let f := polyTensorHom R A E
  let lmon (k : ℕ) : A →ₗ[R] Polynomial A :=
    { toFun := Polynomial.monomial k
      map_add' := fun x y => map_add (Polynomial.monomial k) x y
      map_smul' := fun r a => by simp [Algebra.smul_def] }
  let g : Polynomial (A ⊗[R] E) →ₗ[R] Polynomial A ⊗[R] E :=
    { toFun := fun q => q.sum fun k x =>
        (TensorProduct.map (lmon k) (LinearMap.id : E →ₗ[R] E)) x
      map_add' := fun q₁ q₂ => by
        rw [Polynomial.sum_add_index]
        · simp
        · intro k a₁ a₂; rw [map_add]
      map_smul' := fun r q => by
        simp only [RingHom.id_apply, Polynomial.sum_def]
        conv_lhs =>
          rw [Finset.sum_subset (Polynomial.support_smul r q) (fun k _ hk => by
            rw [Polynomial.notMem_support_iff.mp hk, map_zero])]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [AddMonoidAlgebra.coeff_smul_apply, map_smul] }
  have hf_tmul : ∀ (k : ℕ) (a : A) (e : E),
      f (Polynomial.monomial k a ⊗ₜ[R] e) = Polynomial.monomial k (a ⊗ₜ[R] e) := by
    intro k a e
    dsimp [f, polyTensorHom]
    ext m
    simp [Polynomial.coeff_monomial, Polynomial.CAlgHom_apply,
      Algebra.TensorProduct.tmul_mul_tmul]
  have hfg : f.toLinearMap.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply,
        map_add] at hq₁ hq₂ ⊢
      rw [hq₁, hq₂]
    | monomial k x =>
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply, g,
        LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hx : x = 0
      · simp [hx]
      · rw [Polynomial.sum_def, Polynomial.support_monomial _ hx, Finset.sum_singleton,
          Polynomial.coeff_monomial_same]
        clear hx
        induction x using TensorProduct.inductionOn with
        | tmul a e =>
          rw [TensorProduct.map_tmul, LinearMap.id_apply]
          change f (Polynomial.monomial k a ⊗ₜ[R] e) = Polynomial.monomial k (a ⊗ₜ[R] e)
          exact hf_tmul k a e
        | add x y hx' hy' =>
          rw [map_add, map_add, hx', hy', map_add (Polynomial.monomial k)]
  have hgf : g.comp f.toLinearMap = LinearMap.id := by
    apply TensorProduct.ext'
    intro p e
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply,
        TensorProduct.add_tmul, map_add] at hp₁ hp₂ ⊢
      rw [hp₁, hp₂]
    | monomial k a =>
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply,
        hf_tmul]
      dsimp [g]
      by_cases ha : a ⊗ₜ[R] e = (0 : A ⊗[R] E)
      · rw [ha, Polynomial.monomial_zero_right, Polynomial.sum_zero_index]
        have h_eq : Polynomial.monomial k a ⊗ₜ[R] e =
            (TensorProduct.map (lmon k) (LinearMap.id : E →ₗ[R] E)) (a ⊗ₜ[R] e) := rfl
        rw [h_eq, ha, map_zero]
      · rw [Polynomial.sum_def, Polynomial.support_monomial _ ha, Finset.sum_singleton,
          Polynomial.coeff_monomial_same, TensorProduct.map_tmul, LinearMap.id_apply]
        rfl
  (AlgEquiv.ofLinearEquiv (LinearEquiv.ofLinearMap f.toLinearMap g hfg hgf)
    (fun x y => f.map_mul x y)).symm

private lemma polyTensorEquiv_symm_tmul (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] (E : Type*) [Ring E] [Algebra R E] (p : Polynomial A) (e : E) :
    (polyTensorEquiv R A E).symm (p ⊗ₜ[R] e) =
      Polynomial.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] E) p *
        Polynomial.C ((1 : A) ⊗ₜ[R] e) :=
  by
    change polyTensorHom R A E (p ⊗ₜ[R] e) = _
    simp [polyTensorHom, Polynomial.CAlgHom_apply]

/-- For a finitely presented `R`-module `M₀` and a flat `R`-algebra `A`,
`(A ⊗[R] Module.End R M₀)[X] ≃ₐ[R] Module.End A[X] (A[X] ⊗[R] M₀)`. -/
private noncomputable def endPolyEquiv (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] [Module.Flat R A] (M₀ : Type*) [AddCommGroup M₀] [Module R M₀]
    [Module.FinitePresentation R M₀] :
    Polynomial (A ⊗[R] Module.End R M₀) ≃ₐ[R]
      Module.End (Polynomial A) (Polynomial A ⊗[R] M₀) :=
  haveI : Module.Flat A (Polynomial A) := Module.Flat.of_free
  haveI : Module.Flat R (Polynomial A) := Module.Flat.trans R A (Polynomial A)
  let bc : IsBaseChange (Polynomial A)
      (LinearMap.baseChangeHom R (Polynomial A) M₀ M₀) :=
    Module.FinitePresentation.isBaseChange_map R M₀ M₀ (Polynomial A)
  let h_alg : Polynomial A ⊗[R] Module.End R M₀ ≃ₐ[R]
      Module.End (Polynomial A) (Polynomial A ⊗[R] M₀) :=
    let φ : Polynomial A ⊗[R] Module.End R M₀ →ₐ[Polynomial A]
        Module.End (Polynomial A) (Polynomial A ⊗[R] M₀) :=
      LinearMap.tensorProductEnd (R := R) (A := Polynomial A) (M := M₀)
    have hφ_eq : φ.toLinearMap = bc.equiv.toLinearMap := by
      apply LinearMap.restrictScalars_injective R
      apply TensorProduct.ext'
      intro p f
      change φ (p ⊗ₜ[R] f) = bc.equiv (p ⊗ₜ[R] f)
      dsimp [φ]
      ext x
      erw [TensorProduct.liftAux_tmul]
    let e' : Polynomial A ⊗[R] Module.End R M₀ ≃ₐ[Polynomial A]
        Module.End (Polynomial A) (Polynomial A ⊗[R] M₀) :=
      AlgEquiv.ofBijective φ (by
        rw [← AlgHom.coe_toLinearMap, hφ_eq]
        exact bc.equiv.bijective)
    e'.restrictScalars R
  (polyTensorEquiv R A (Module.End R M₀)).trans h_alg

private lemma tensorProductEnd_tmul_one (R : Type u) [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] (M₀ : Type*) [AddCommGroup M₀] [Module R M₀]
    (s : S) (f : Module.End R M₀) (m : M₀) :
    (LinearMap.tensorProductEnd (R := R) (A := S) (M := M₀) (s ⊗ₜ[R] f)) ((1 : S) ⊗ₜ[R] m) =
      s ⊗ₜ[R] (f m) := by
  change ((LinearMap.tensorProduct R S M₀ M₀) (s ⊗ₜ[R] f)) (1 ⊗ₜ[R] m) = _
  dsimp [LinearMap.tensorProduct]
  simp [TensorProduct.smul_tmul']

private lemma endPolyEquiv_monomial_tmul (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] [Module.Flat R A] (M₀ : Type*) [AddCommGroup M₀] [Module R M₀]
    [Module.FinitePresentation R M₀] (k : ℕ) (a : A) (f : Module.End R M₀) (m : M₀) :
    endPolyEquiv R A M₀ (Polynomial.monomial k (a ⊗ₜ[R] f)) ((1 : Polynomial A) ⊗ₜ[R] m) =
      (Polynomial.monomial k a) ⊗ₜ[R] (f m) := by
  have h_inv : (polyTensorEquiv R A (Module.End R M₀)).symm
      (Polynomial.monomial k a ⊗ₜ[R] f) = Polynomial.monomial k (a ⊗ₜ[R] f) := by
    rw [polyTensorEquiv_symm_tmul]
    ext n
    simp [Polynomial.coeff_monomial, Algebra.TensorProduct.tmul_mul_tmul]
  have h_fwd : polyTensorEquiv R A (Module.End R M₀) (Polynomial.monomial k (a ⊗ₜ[R] f)) =
      Polynomial.monomial k a ⊗ₜ[R] f := by
    rw [← h_inv, AlgEquiv.apply_symm_apply]
  dsimp [endPolyEquiv]
  rw [h_fwd]
  exact tensorProductEnd_tmul_one R (Polynomial A) M₀ (Polynomial.monomial k a) f m

private noncomputable def polyEvalZeroTensorMap (R : Type u) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] (M₀ : Type*) [AddCommGroup M₀] [Module R M₀] :
    Polynomial A ⊗[R] M₀ →ₗ[A] A ⊗[R] M₀ :=
  TensorProduct.AlgebraTensorModule.map (Polynomial.aeval (0 : A)).toLinearMap
    (LinearMap.id : M₀ →ₗ[R] M₀)

private lemma polyEvalZeroTensorMap_tmul (R : Type u) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] (M₀ : Type*) [AddCommGroup M₀] [Module R M₀]
    (p : Polynomial A) (m : M₀) :
    polyEvalZeroTensorMap R A M₀ (p ⊗ₜ[R] m) = (p.coeff 0) ⊗ₜ[R] m := by
  simp [polyEvalZeroTensorMap, TensorProduct.AlgebraTensorModule.map_tmul,
    Polynomial.aeval_def, Polynomial.eval₂_at_zero]

private lemma endPolyEquiv_coeff_zero_iff (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] [Module.Flat R A] (M₀ : Type*) [AddCommGroup M₀] [Module R M₀]
    [Module.FinitePresentation R M₀] (u : Polynomial (A ⊗[R] Module.End R M₀)) :
    u.coeff 0 = 1 ↔ ∀ m : M₀,
      polyEvalZeroTensorMap R A M₀ (endPolyEquiv R A M₀ u ((1 : Polynomial A) ⊗ₜ[R] m)) =
        (1 : A) ⊗ₜ[R] m := by
  have h_eval : ∀ m : M₀,
      polyEvalZeroTensorMap R A M₀ (endPolyEquiv R A M₀ u ((1 : Polynomial A) ⊗ₜ[R] m)) =
        (LinearMap.tensorProductEnd (R := R) (A := A) (M := M₀) (u.coeff 0)) ((1 : A) ⊗ₜ[R] m) := by
    intro m
    induction u using Polynomial.induction_on' with
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [Polynomial.coeff_add, map_add, LinearMap.add_apply] at hu₁ hu₂ ⊢
      rw [hu₁, hu₂]
    | monomial k x =>
      induction x using TensorProduct.inductionOn with
      | tmul a f =>
        rw [endPolyEquiv_monomial_tmul, polyEvalZeroTensorMap_tmul]
        by_cases hk : k = 0
        · subst hk
          rw [Polynomial.coeff_monomial_same, Polynomial.coeff_monomial_same,
            tensorProductEnd_tmul_one]
        · simp [Polynomial.coeff_monomial, Ne.symm hk]
      | add x y hx hy =>
        simp only [map_add (Polynomial.monomial k), map_add, LinearMap.add_apply,
          Polynomial.coeff_add] at hx hy ⊢
        rw [hx, hy]
  have h_inj : Function.Injective (LinearMap.tensorProductEnd (R := R) (A := A) (M := M₀)) := by
    let bc := Module.FinitePresentation.isBaseChange_map R M₀ M₀ A
    have h_eq : (LinearMap.tensorProductEnd (R := R) (A := A) (M := M₀)).toLinearMap =
        bc.equiv.toLinearMap := by
      apply LinearMap.restrictScalars_injective R
      apply TensorProduct.ext'
      intro a f
      change (LinearMap.tensorProductEnd (R := R) (A := A) (M := M₀)) (a ⊗ₜ[R] f) =
        bc.equiv (a ⊗ₜ[R] f)
      rw [IsBaseChange.equiv_tmul]
      apply LinearMap.restrictScalars_injective R
      apply TensorProduct.ext'
      intro s m
      have hs : s ⊗ₜ[R] m = s • ((1 : A) ⊗ₜ[R] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change (LinearMap.tensorProductEnd (R := R) (A := A) (M := M₀) (a ⊗ₜ[R] f)) (s ⊗ₜ[R] m) =
        (a • (LinearMap.baseChangeHom R A M₀ M₀) f) (s ⊗ₜ[R] m)
      rw [hs, map_smul, map_smul, tensorProductEnd_tmul_one]
      simp [TensorProduct.smul_tmul']
    intro x y hxy
    apply bc.equiv.injective
    have h1 := LinearMap.congr_fun h_eq x
    have h2 := LinearMap.congr_fun h_eq y
    exact h1.symm.trans (hxy.trans h2)
  constructor
  · intro hu0 m
    rw [h_eval m, hu0, map_one]
    rfl
  · intro h_all
    apply h_inj
    rw [map_one]
    ext m
    have hm := h_all m
    rw [h_eval m] at hm
    exact hm

private lemma endPolyEquiv_nat (R : Type u) [CommRing R] (A B : Type u) [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Module.Flat R A] [Module.Flat R B]
    (φ : A →ₐ[R] B) (M₀ : Type*) [AddCommGroup M₀] [Module R M₀]
    [Module.FinitePresentation R M₀] (u : Polynomial (A ⊗[R] Module.End R M₀)) (m : M₀) :
    endPolyEquiv R B M₀
        (Polynomial.mapRingHom (Algebra.TensorProduct.map φ (AlgHom.id R (Module.End R M₀))).toRingHom u)
        ((1 : Polynomial B) ⊗ₜ[R] m) =
      LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ).toLinearMap
        (endPolyEquiv R A M₀ u ((1 : Polynomial A) ⊗ₜ[R] m)) := by
  induction u using Polynomial.induction_on' with
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, LinearMap.add_apply] at hu₁ hu₂ ⊢
    rw [hu₁, hu₂]
  | monomial k x =>
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial]
    induction x using TensorProduct.inductionOn with
    | tmul a f =>
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]
      rw [endPolyEquiv_monomial_tmul, endPolyEquiv_monomial_tmul, LinearMap.rTensor_tmul]
      simp
    | add x y hx hy =>
      simp only [map_add, map_add (Polynomial.monomial k), LinearMap.add_apply] at hx hy ⊢
      rw [hx, hy]

private noncomputable def polyTensorBaseChangeEquiv (R : Type u) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] (M : Type v) [AddCommGroup M] [Module (Polynomial R) M] :
    letI : Algebra (Polynomial R) (Polynomial A) :=
      (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
    letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
    letI : Algebra (Polynomial A) A := Polynomial.constantCoeff.toAlgebra
    A ⊗[Polynomial A] (Polynomial A ⊗[Polynomial R] M) ≃ₗ[A]
      A ⊗[R] (R ⊗[Polynomial R] M) := by
  letI : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
  letI : Algebra (Polynomial A) A := Polynomial.constantCoeff.toAlgebra
  letI : Algebra (Polynomial R) A := ((algebraMap R A).comp Polynomial.constantCoeff).toAlgebra
  haveI : IsScalarTower R (Polynomial R) R :=
    IsScalarTower.of_algebraMap_eq (fun r => (Polynomial.coeff_C_zero).symm)
  haveI : IsScalarTower (Polynomial R) (Polynomial A) A :=
    IsScalarTower.of_algebraMap_eq (fun p => by
      change algebraMap R A (p.coeff 0) = (p.map (algebraMap R A)).coeff 0
      rw [Polynomial.coeff_map])
  haveI : IsScalarTower (Polynomial R) R A :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e := (TensorProduct.AlgebraTensorModule.cancelBaseChange (Polynomial R) (Polynomial A) A A M).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (Polynomial R) R A A M).symm
  exact {
    toFun := e
    invFun := e.symm
    map_add' := e.map_add
    map_smul' := by convert e.map_smul
    left_inv := e.left_inv
    right_inv := e.right_inv
  }

private lemma polyTensorBaseChangeEquiv_one_tmul (R : Type u) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] (M : Type v) [AddCommGroup M] [Module (Polynomial R) M]
    (m : M) :
    letI : Algebra (Polynomial R) (Polynomial A) :=
      (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
    letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
    letI : Algebra (Polynomial A) A := Polynomial.constantCoeff.toAlgebra
    polyTensorBaseChangeEquiv R A M
      ((1 : A) ⊗ₜ[Polynomial A] ((1 : Polynomial A) ⊗ₜ[Polynomial R] m)) =
      (1 : A) ⊗ₜ[R] ((1 : R) ⊗ₜ[Polynomial R] m) := by
  let : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  let : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
  let : Algebra (Polynomial A) A := Polynomial.constantCoeff.toAlgebra
  let : Algebra (Polynomial R) A := ((algebraMap R A).comp Polynomial.constantCoeff).toAlgebra
  have : IsScalarTower R (Polynomial R) R :=
    IsScalarTower.of_algebraMap_eq (fun r => (Polynomial.coeff_C_zero).symm)
  have : IsScalarTower (Polynomial R) (Polynomial A) A :=
    IsScalarTower.of_algebraMap_eq (fun p => by
      change algebraMap R A (p.coeff 0) = (p.map (algebraMap R A)).coeff 0
      rw [Polynomial.coeff_map])
  have : IsScalarTower (Polynomial R) R A :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [polyTensorBaseChangeEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]

private noncomputable def polyEvalZeroBaseEquiv (R : Type u) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] (N : Type*) [AddCommGroup N] [Module R N] :
    letI : Algebra (Polynomial A) A := Polynomial.constantCoeff.toAlgebra
    A ⊗[Polynomial A] (Polynomial A ⊗[R] N) ≃ₗ[A] A ⊗[R] N := by
  letI : Algebra (Polynomial A) A := Polynomial.constantCoeff.toAlgebra
  haveI : IsScalarTower A (Polynomial A) A :=
    IsScalarTower.of_algebraMap_eq (fun a => (Polynomial.coeff_C_zero).symm)
  haveI : IsScalarTower R A (Polynomial A) :=
    IsScalarTower.of_algebraMap_eq (fun r => by simp)
  haveI : IsScalarTower R (Polynomial A) A :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap R A r = (Polynomial.C (algebraMap R A r)).coeff 0
      simp)
  have e1 : A ⊗[Polynomial A] (Polynomial A ⊗[R] N) ≃ₗ[A]
      A ⊗[Polynomial A] (Polynomial A ⊗[A] (A ⊗[R] N)) :=
    LinearEquiv.baseChange (Polynomial A) A _ _
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A (Polynomial A) (Polynomial A) N).symm
  have e2 : A ⊗[Polynomial A] (Polynomial A ⊗[A] (A ⊗[R] N)) ≃ₗ[A] A ⊗[R] N :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A (Polynomial A) A A (A ⊗[R] N)).trans
      (TensorProduct.lid A (A ⊗[R] N))
  exact e1.trans e2

private lemma polyEvalZeroBaseEquiv_tmul (R : Type u) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] (N : Type*) [AddCommGroup N] [Module R N]
    (x : Polynomial A ⊗[R] N) :
    letI : Algebra (Polynomial A) A := Polynomial.constantCoeff.toAlgebra
    polyEvalZeroBaseEquiv R A N ((1 : A) ⊗ₜ[Polynomial A] x) = polyEvalZeroTensorMap R A N x := by
  let : Algebra (Polynomial A) A := Polynomial.constantCoeff.toAlgebra
  have : IsScalarTower A (Polynomial A) A :=
    IsScalarTower.of_algebraMap_eq (fun a => (Polynomial.coeff_C_zero).symm)
  have : IsScalarTower R A (Polynomial A) :=
    IsScalarTower.of_algebraMap_eq (fun r => by simp)
  have : IsScalarTower R (Polynomial A) A :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap R A r = (Polynomial.C (algebraMap R A r)).coeff 0
      simp)
  induction x using TensorProduct.inductionOn with
  | tmul p n =>
    simp only [polyEvalZeroBaseEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, TensorProduct.lid_tmul,
      polyEvalZeroTensorMap_tmul]
    change ((p.coeff 0 * 1) • ((1 : A) ⊗ₜ[R] n)) = _
    rw [mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy =>
    rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

/-- Given `IsExtendedBase R A M`, construct an `A[X]`-linear isomorphism
`A[X] ⊗[R[X]] M ≃ₗ[A[X]] A[X] ⊗[R] M₀` that restricts to the canonical identification
at `X = 0`. -/
private noncomputable def normalizedExtendedEquivRaw (R : Type u) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] (M : Type v) [AddCommGroup M] [Module (Polynomial R) M]
    (hA : IsExtendedBase R A M) :
    letI : Algebra (Polynomial R) (Polynomial A) :=
      (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
    letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
    Polynomial A ⊗[Polynomial R] M ≃ₗ[Polynomial A]
      Polynomial A ⊗[R] (R ⊗[Polynomial R] M) :=
  letI : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
  letI : Algebra (Polynomial A) A := Polynomial.constantCoeff.toAlgebra
  haveI : IsScalarTower R A (Polynomial A) :=
    IsScalarTower.of_algebraMap_eq (fun r => by simp)
  let hA' := (isExtended_iff_tensor_zero A (Polynomial A ⊗[Polynomial R] M)).mp hA
  let φ₀ := Classical.choice hA'
  let e1 : Polynomial A ⊗[A] (A ⊗[R] (R ⊗[Polynomial R] M)) ≃ₗ[Polynomial A]
      Polynomial A ⊗[R] (R ⊗[Polynomial R] M) := by
    convert TensorProduct.AlgebraTensorModule.cancelBaseChange R A (Polynomial A) (Polynomial A)
      (R ⊗[Polynomial R] M)
  φ₀.trans ((LinearEquiv.baseChange A (Polynomial A)
    (A ⊗[Polynomial A] (Polynomial A ⊗[Polynomial R] M))
    (A ⊗[R] (R ⊗[Polynomial R] M)) (polyTensorBaseChangeEquiv R A M)).trans e1)

private noncomputable def normalizedExtendedEquiv (R : Type u) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] (M : Type v) [AddCommGroup M] [Module (Polynomial R) M]
    (hA : IsExtendedBase R A M) :
    letI : Algebra (Polynomial R) (Polynomial A) :=
      (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
    letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
    Polynomial A ⊗[Polynomial R] M ≃ₗ[Polynomial A]
      Polynomial A ⊗[R] (R ⊗[Polynomial R] M) :=
  letI : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
  letI : Algebra (Polynomial A) A := Polynomial.constantCoeff.toAlgebra
  haveI : IsScalarTower R A (Polynomial A) :=
    IsScalarTower.of_algebraMap_eq (fun r => by simp)
  let φ_raw := normalizedExtendedEquivRaw R A M hA
  let α : A ⊗[R] (R ⊗[Polynomial R] M) ≃ₗ[A] A ⊗[R] (R ⊗[Polynomial R] M) :=
    (polyTensorBaseChangeEquiv R A M).symm.trans
      ((LinearEquiv.baseChange (Polynomial A) A _ _ φ_raw).trans
        (polyEvalZeroBaseEquiv R A (R ⊗[Polynomial R] M)))
  let β : Polynomial A ⊗[R] (R ⊗[Polynomial R] M) ≃ₗ[Polynomial A]
      Polynomial A ⊗[R] (R ⊗[Polynomial R] M) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A (Polynomial A) (Polynomial A)
      (R ⊗[Polynomial R] M)).symm.trans
      ((LinearEquiv.baseChange A (Polynomial A) _ _ α.symm).trans
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R A (Polynomial A) (Polynomial A)
          (R ⊗[Polynomial R] M)))
  φ_raw.trans β

private lemma normalizedExtendedEquiv_eval_zero (R : Type u) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] (M : Type v) [AddCommGroup M] [Module (Polynomial R) M]
    (hA : IsExtendedBase R A M) :
    letI : Algebra (Polynomial R) (Polynomial A) :=
      (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
    letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
    letI : Algebra (Polynomial A) A := Polynomial.constantCoeff.toAlgebra
    (polyTensorBaseChangeEquiv R A M).symm.trans
      ((LinearEquiv.baseChange (Polynomial A) A _ _ (normalizedExtendedEquiv R A M hA)).trans
        (polyEvalZeroBaseEquiv R A (R ⊗[Polynomial R] M))) =
      LinearEquiv.refl A (A ⊗[R] (R ⊗[Polynomial R] M)) := by
  let : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  let : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
  let : Algebra (Polynomial A) A := Polynomial.constantCoeff.toAlgebra
  have : IsScalarTower R A (Polynomial A) :=
    IsScalarTower.of_algebraMap_eq (fun r => by simp)
  let φ_raw := normalizedExtendedEquivRaw R A M hA
  let α : A ⊗[R] (R ⊗[Polynomial R] M) ≃ₗ[A] A ⊗[R] (R ⊗[Polynomial R] M) :=
    (polyTensorBaseChangeEquiv R A M).symm.trans
      ((LinearEquiv.baseChange (Polynomial A) A _ _ φ_raw).trans
        (polyEvalZeroBaseEquiv R A (R ⊗[Polynomial R] M)))
  let β : Polynomial A ⊗[R] (R ⊗[Polynomial R] M) ≃ₗ[Polynomial A]
      Polynomial A ⊗[R] (R ⊗[Polynomial R] M) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A (Polynomial A) (Polynomial A)
      (R ⊗[Polynomial R] M)).symm.trans
      ((LinearEquiv.baseChange A (Polynomial A) _ _ α.symm).trans
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R A (Polynomial A) (Polynomial A)
          (R ⊗[Polynomial R] M)))
  have h_eq_def : normalizedExtendedEquiv R A M hA = φ_raw.trans β := rfl
  rw [h_eq_def]
  have hβ_eval : ∀ (y : A ⊗[R] (R ⊗[Polynomial R] M)),
      polyEvalZeroBaseEquiv R A (R ⊗[Polynomial R] M)
        ((LinearEquiv.baseChange (Polynomial A) A _ _ β)
          ((polyEvalZeroBaseEquiv R A (R ⊗[Polynomial R] M)).symm y)) = α.symm y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a m₀ =>
      have ha : a ⊗ₜ[R] m₀ = a • ((1 : A) ⊗ₜ[R] m₀) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ha, map_smul, map_smul, map_smul, map_smul]
      congr 1
      have h_symm_one : (polyEvalZeroBaseEquiv R A (R ⊗[Polynomial R] M)).symm
          ((1 : A) ⊗ₜ[R] m₀) = (1 : A) ⊗ₜ[Polynomial A] ((1 : Polynomial A) ⊗ₜ[R] m₀) := by
        apply (polyEvalZeroBaseEquiv R A (R ⊗[Polynomial R] M)).injective
        rw [LinearEquiv.apply_symm_apply, polyEvalZeroBaseEquiv_tmul, polyEvalZeroTensorMap_tmul,
          AddMonoidAlgebra.coeff_one_zero]
      rw [h_symm_one, LinearEquiv.baseChange_tmul]
      have hβ_one : β ((1 : Polynomial A) ⊗ₜ[R] m₀) =
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R A (Polynomial A) (Polynomial A)
            (R ⊗[Polynomial R] M)) ((1 : Polynomial A) ⊗ₜ[A] (α.symm ((1 : A) ⊗ₜ[R] m₀))) := by
        simp [β]
      rw [hβ_one, polyEvalZeroBaseEquiv_tmul]
      induction (α.symm ((1 : A) ⊗ₜ[R] m₀)) using TensorProduct.inductionOn with
      | tmul b m₁ =>
        rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
          Algebra.smul_def, mul_one, polyEvalZeroTensorMap_tmul]
        simp
      | add x y hx hy =>
        rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, hx, hy]
  ext x
  simp only [LinearEquiv.trans_apply, LinearEquiv.refl_apply]
  rw [LinearEquiv.baseChange_trans]
  change polyEvalZeroBaseEquiv R A (R ⊗[Polynomial R] M)
    ((LinearEquiv.baseChange (Polynomial A) A _ _ β)
      ((LinearEquiv.baseChange (Polynomial A) A _ _ φ_raw)
        ((polyTensorBaseChangeEquiv R A M).symm x))) = x
  have h_raw : (LinearEquiv.baseChange (Polynomial A) A _ _ φ_raw)
      ((polyTensorBaseChangeEquiv R A M).symm x) =
      (polyEvalZeroBaseEquiv R A (R ⊗[Polynomial R] M)).symm (α x) := by
    apply (polyEvalZeroBaseEquiv R A (R ⊗[Polynomial R] M)).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [h_raw, hβ_eval, LinearEquiv.symm_apply_apply]

/-- Helper: `LinearEquiv` induced by a unit in `Module.End S N`. -/
private noncomputable def endUnitToLinearEquiv {S : Type*} [CommRing S] {N : Type*}
    [AddCommGroup N] [Module S N] (u : (Module.End S N)ˣ) : N ≃ₗ[S] N :=
  LinearEquiv.ofLinearMap u.1 u.inv
    (LinearMap.ext fun x => congrArg (fun f : Module.End S N => f x) u.mul_inv)
    (LinearMap.ext fun x => congrArg (fun f : Module.End S N => f x) u.inv_mul)

/-- Helper: `polyEvalZeroTensorMap` commutes with polynomial coefficient map `φ`. -/
private lemma polyEvalZeroTensorMap_rTensor {R : Type u} [CommRing R]
    (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) (M₀ : Type*) [AddCommGroup M₀] [Module R M₀]
    (z : Polynomial A ⊗[R] M₀) :
    polyEvalZeroTensorMap R B M₀
      (LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ).toLinearMap z) =
    LinearMap.rTensor M₀ φ.toLinearMap (polyEvalZeroTensorMap R A M₀ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul p m =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, Polynomial.coe_mapAlgHom,
      polyEvalZeroTensorMap_tmul, Polynomial.coeff_map]
    rfl
  | add x y hx hy => simp [hx, hy]

/-- Helper: `polyEvalZeroTensorMap` respects scalar multiplication by `Polynomial A`
via `coeff 0`. -/
private lemma polyEvalZeroTensorMap_smul {R : Type u} [CommRing R]
    (A : Type u) [CommRing A] [Algebra R A]
    (M₀ : Type*) [AddCommGroup M₀] [Module R M₀]
    (p : Polynomial A) (z : Polynomial A ⊗[R] M₀) :
    polyEvalZeroTensorMap R A M₀ (p • z) = p.coeff 0 • polyEvalZeroTensorMap R A M₀ z := by
  induction z using TensorProduct.inductionOn with
  | tmul q m =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, polyEvalZeroTensorMap_tmul,
      polyEvalZeroTensorMap_tmul, Polynomial.mul_coeff_zero, TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy => simp [smul_add, hx, hy]

/-- Base-change an isomorphism `A[X] ⊗[R[X]] M ≃ₗ[A[X]] A[X] ⊗[R] M₀` along `φ : A →ₐ[R] B`. -/
private noncomputable def extendEquivBaseChange (R : Type u) [CommRing R] (A B : Type u)
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
    (M : Type v) [AddCommGroup M] [Module (Polynomial R) M] :
    letI : Algebra (Polynomial R) (Polynomial A) :=
      (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
    letI : Algebra (Polynomial R) (Polynomial B) :=
      (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
    letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
    (Polynomial A ⊗[Polynomial R] M ≃ₗ[Polynomial A]
      Polynomial A ⊗[R] (R ⊗[Polynomial R] M)) →
    (Polynomial B ⊗[Polynomial R] M ≃ₗ[Polynomial B]
      Polynomial B ⊗[R] (R ⊗[Polynomial R] M)) := by
  letI : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  letI : Algebra (Polynomial R) (Polynomial B) :=
    (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
  letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
  letI : Algebra (Polynomial A) (Polynomial B) :=
    (Polynomial.mapRingHom φ.toRingHom).toAlgebra
  haveI : IsScalarTower (Polynomial R) (Polynomial A) (Polynomial B) :=
    IsScalarTower.of_algebraMap_eq (fun p => by
      change p.map (algebraMap R B) = (p.map (algebraMap R A)).map φ
      rw [Polynomial.map_map]
      exact congr_arg (fun ψ => Polynomial.map ψ p) (RingHom.ext fun r => (φ.commutes r).symm))
  haveI : IsScalarTower R (Polynomial A) (Polynomial B) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change Polynomial.C (algebraMap R B r) = (Polynomial.C (algebraMap R A r)).map φ
      rw [Polynomial.map_C]
      exact congrArg Polynomial.C (φ.commutes r).symm)
  intro e
  let e1 := (TensorProduct.AlgebraTensorModule.cancelBaseChange (Polynomial R) (Polynomial A)
    (Polynomial B) (Polynomial B) M).symm
  let e2 := LinearEquiv.baseChange (Polynomial A) (Polynomial B)
    (Polynomial A ⊗[Polynomial R] M) (Polynomial A ⊗[R] (R ⊗[Polynomial R] M)) e
  let e3 := TensorProduct.AlgebraTensorModule.cancelBaseChange R (Polynomial A) (Polynomial B)
    (Polynomial B) (R ⊗[Polynomial R] M)
  let e123 := e1.trans (e2.trans e3)
  exact {
    toFun := e123
    invFun := e123.symm
    map_add' := e123.map_add
    map_smul' := by convert e123.map_smul
    left_inv := e123.left_inv
    right_inv := e123.right_inv
  }

private lemma extendEquivBaseChange_one_tmul (R : Type u) [CommRing R] (A B : Type u)
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
    (M : Type v) [AddCommGroup M] [Module (Polynomial R) M] :
    letI : Algebra (Polynomial R) (Polynomial A) :=
      (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
    letI : Algebra (Polynomial R) (Polynomial B) :=
      (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
    letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
    ∀ (e : Polynomial A ⊗[Polynomial R] M ≃ₗ[Polynomial A]
        Polynomial A ⊗[R] (R ⊗[Polynomial R] M)) (m : M),
    extendEquivBaseChange R A B φ M e (1 ⊗ₜ[Polynomial R] m) =
      LinearMap.rTensor (R ⊗[Polynomial R] M) (Polynomial.mapAlgHom φ).toLinearMap
        (e (1 ⊗ₜ[Polynomial R] m)) := by
  let : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  let : Algebra (Polynomial R) (Polynomial B) :=
    (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
  let : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
  let : Algebra (Polynomial A) (Polynomial B) :=
    (Polynomial.mapRingHom φ.toRingHom).toAlgebra
  have : IsScalarTower (Polynomial R) (Polynomial A) (Polynomial B) :=
    IsScalarTower.of_algebraMap_eq (fun p => by
      change p.map (algebraMap R B) = (p.map (algebraMap R A)).map φ
      rw [Polynomial.map_map]
      exact congr_arg (fun ψ => Polynomial.map ψ p) (RingHom.ext fun r => (φ.commutes r).symm))
  have : IsScalarTower R (Polynomial A) (Polynomial B) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change Polynomial.C (algebraMap R B r) = (Polynomial.C (algebraMap R A r)).map φ
      rw [Polynomial.map_C]
      exact congrArg Polynomial.C (φ.commutes r).symm)
  intro e m
  simp only [extendEquivBaseChange, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange_tmul]
  generalize e (1 ⊗ₜ[Polynomial R] m) = z
  induction z using TensorProduct.inductionOn with
  | tmul p m₀ =>
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
    rfl
  | add x y hx hy =>
    simp only [TensorProduct.tmul_add, map_add, hx, hy]

private lemma extendEquivBaseChange_eval_zero_eq (R : Type u) [CommRing R] (A₁ A₂ B : Type u)
    [CommRing A₁] [CommRing A₂] [CommRing B] [Algebra R A₁] [Algebra R A₂] [Algebra R B]
    [Module.Flat R A₁] [Module.Flat R A₂] (φ₁ : A₁ →ₐ[R] B) (φ₂ : A₂ →ₐ[R] B)
    (M : Type v) [AddCommGroup M] [Module (Polynomial R) M]
    (h₁ : IsExtendedBase R A₁ M) (h₂ : IsExtendedBase R A₂ M) :
    letI : Algebra (Polynomial R) (Polynomial B) :=
      (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
    letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
    ∀ x : Polynomial B ⊗[Polynomial R] M,
      polyEvalZeroTensorMap R B (R ⊗[Polynomial R] M)
        (extendEquivBaseChange R A₁ B φ₁ M (normalizedExtendedEquiv R A₁ M h₁) x) =
      polyEvalZeroTensorMap R B (R ⊗[Polynomial R] M)
        (extendEquivBaseChange R A₂ B φ₂ M (normalizedExtendedEquiv R A₂ M h₂) x) := by
  let : Algebra (Polynomial R) (Polynomial B) :=
    (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
  let : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
  have h_base : ∀ (C : Type u) [CommRing C] [Algebra R C]
      [Module.Flat R C] (hC : IsExtendedBase R C M) (m : M),
      letI : Algebra (Polynomial R) (Polynomial C) :=
        (Polynomial.mapRingHom (algebraMap R C)).toAlgebra
      polyEvalZeroTensorMap R C (R ⊗[Polynomial R] M)
        (normalizedExtendedEquiv R C M hC (1 ⊗ₜ[Polynomial R] m)) =
      (1 : C) ⊗ₜ[R] ((1 : R) ⊗ₜ[Polynomial R] m) := by
    intro C _ _ _ hC m
    let : Algebra (Polynomial R) (Polynomial C) :=
      (Polynomial.mapRingHom (algebraMap R C)).toAlgebra
    let : Algebra (Polynomial C) C := Polynomial.constantCoeff.toAlgebra
    have h0 := congrArg (fun e => e ((1 : C) ⊗ₜ[R] ((1 : R) ⊗ₜ[Polynomial R] m)))
      (normalizedExtendedEquiv_eval_zero R C M hC)
    simp only [LinearEquiv.trans_apply, LinearEquiv.refl_apply] at h0
    have h_symm : (polyTensorBaseChangeEquiv R C M).symm
        ((1 : C) ⊗ₜ[R] ((1 : R) ⊗ₜ[Polynomial R] m)) =
        (1 : C) ⊗ₜ[Polynomial C] ((1 : Polynomial C) ⊗ₜ[Polynomial R] m) := by
      apply (polyTensorBaseChangeEquiv R C M).injective
      rw [LinearEquiv.apply_symm_apply, polyTensorBaseChangeEquiv_one_tmul]
    rw [h_symm, LinearEquiv.baseChange_tmul, polyEvalZeroBaseEquiv_tmul] at h0
    exact h0
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul p m =>
    have hpm : p ⊗ₜ[Polynomial R] m = p • ((1 : Polynomial B) ⊗ₜ[Polynomial R] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hpm, map_smul]
    conv_rhs => arg 2; rw [map_smul]
    rw [polyEvalZeroTensorMap_smul, polyEvalZeroTensorMap_smul]
    congr 1
    rw [extendEquivBaseChange_one_tmul, extendEquivBaseChange_one_tmul,
      polyEvalZeroTensorMap_rTensor, polyEvalZeroTensorMap_rTensor,
      h_base A₁ h₁ m, h_base A₂ h₂ m]
    simp [LinearMap.rTensor_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private noncomputable def transEndUnit (R : Type u) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] [Module.Flat R A] (M : Type v) [AddCommGroup M]
    [Module (Polynomial R) M]
    (M₀ : Type*) [AddCommGroup M₀] [Module R M₀] [Module.FinitePresentation R M₀]
    [Algebra (Polynomial R) (Polynomial A)]
    (φ : Polynomial A ⊗[Polynomial R] M ≃ₗ[Polynomial A] Polynomial A ⊗[R] M₀)
    (u : (Polynomial (A ⊗[R] Module.End R M₀))ˣ) :
    Polynomial A ⊗[Polynomial R] M ≃ₗ[Polynomial A] Polynomial A ⊗[R] M₀ :=
  φ.trans (endUnitToLinearEquiv (Units.map (endPolyEquiv R A M₀).toRingHom.toMonoidHom u))

private lemma transEndUnit_apply (R : Type u) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] [Module.Flat R A] (M : Type v) [AddCommGroup M]
    [Module (Polynomial R) M]
    (M₀ : Type*) [AddCommGroup M₀] [Module R M₀] [Module.FinitePresentation R M₀]
    [Algebra (Polynomial R) (Polynomial A)]
    (φ : Polynomial A ⊗[Polynomial R] M ≃ₗ[Polynomial A] Polynomial A ⊗[R] M₀)
    (u : (Polynomial (A ⊗[R] Module.End R M₀))ˣ)
    (x : Polynomial A ⊗[Polynomial R] M) :
    transEndUnit R A M M₀ φ u x = endPolyEquiv R A M₀ u.1 (φ x) :=
  rfl

private lemma transEndUnit_agree (R : Type u) [CommRing R] (A₁ A₂ B : Type u)
    [CommRing A₁] [CommRing A₂] [CommRing B] [Algebra R A₁] [Algebra R A₂] [Algebra R B]
    [Module.Flat R A₁] [Module.Flat R A₂] [Module.Flat R B]
    (φ₁ : A₁ →ₐ[R] B) (φ₂ : A₂ →ₐ[R] B)
    (M : Type v) [AddCommGroup M] [Module (Polynomial R) M]
    [Module.FinitePresentation (Polynomial R) M] :
    letI : Algebra (Polynomial R) (Polynomial A₁) :=
      (Polynomial.mapRingHom (algebraMap R A₁)).toAlgebra
    letI : Algebra (Polynomial R) (Polynomial A₂) :=
      (Polynomial.mapRingHom (algebraMap R A₂)).toAlgebra
    letI : Algebra (Polynomial R) (Polynomial B) :=
      (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
    letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
    haveI : IsScalarTower R (Polynomial R) R :=
      IsScalarTower.of_algebraMap_eq (fun _ => (Polynomial.coeff_C_zero).symm)
    ∀ (e₁ : Polynomial A₁ ⊗[Polynomial R] M ≃ₗ[Polynomial A₁]
        Polynomial A₁ ⊗[R] (R ⊗[Polynomial R] M))
      (e₂ : Polynomial A₂ ⊗[Polynomial R] M ≃ₗ[Polynomial A₂]
        Polynomial A₂ ⊗[R] (R ⊗[Polynomial R] M))
      (u₁ : (Polynomial (A₁ ⊗[R] Module.End R (R ⊗[Polynomial R] M)))ˣ)
      (u₂ : (Polynomial (A₂ ⊗[R] Module.End R (R ⊗[Polynomial R] M)))ˣ)
      (_h_split : (Polynomial.mapRingHom (Algebra.TensorProduct.map φ₁
          (AlgHom.id R (Module.End R (R ⊗[Polynomial R] M)))).toRingHom) u₁.1 *
        (Polynomial.mapRingHom (Algebra.TensorProduct.map φ₂
          (AlgHom.id R (Module.End R (R ⊗[Polynomial R] M)))).toRingHom) u₂.1 =
        (endPolyEquiv R B (R ⊗[Polynomial R] M)).symm
          (((extendEquivBaseChange R A₂ B φ₂ M e₂).symm.trans
            (extendEquivBaseChange R A₁ B φ₁ M e₁)).toLinearMap)),
    ∀ m : M,
      LinearMap.rTensor (R ⊗[Polynomial R] M) (Polynomial.mapAlgHom φ₁).toLinearMap
        (transEndUnit R A₁ M (R ⊗[Polynomial R] M) e₁ u₁⁻¹ (1 ⊗ₜ[Polynomial R] m)) =
      LinearMap.rTensor (R ⊗[Polynomial R] M) (Polynomial.mapAlgHom φ₂).toLinearMap
        (transEndUnit R A₂ M (R ⊗[Polynomial R] M) e₂ u₂ (1 ⊗ₜ[Polynomial R] m)) := by
  let : Algebra (Polynomial R) (Polynomial A₁) :=
    (Polynomial.mapRingHom (algebraMap R A₁)).toAlgebra
  let : Algebra (Polynomial R) (Polynomial A₂) :=
    (Polynomial.mapRingHom (algebraMap R A₂)).toAlgebra
  let : Algebra (Polynomial R) (Polynomial B) :=
    (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
  let : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
  have : IsScalarTower R (Polynomial R) R :=
    IsScalarTower.of_algebraMap_eq (fun r => (Polynomial.coeff_C_zero).symm)
  intro e₁ e₂ u₁ u₂ h_split m
  let M₀ := R ⊗[Polynomial R] M
  let U₁ := Units.map (endPolyEquiv R A₁ M₀).toRingHom.toMonoidHom u₁
  let U₂ := Units.map (endPolyEquiv R A₂ M₀).toRingHom.toMonoidHom u₂
  let V₁ : (Module.End (Polynomial B) (Polynomial B ⊗[R] M₀))ˣ :=
    Units.map ((endPolyEquiv R B M₀).toRingHom.comp
      (Polynomial.mapRingHom (Algebra.TensorProduct.map φ₁
        (AlgHom.id R (Module.End R M₀))).toRingHom)).toMonoidHom u₁
  let V₂ : (Module.End (Polynomial B) (Polynomial B ⊗[R] M₀))ˣ :=
    Units.map ((endPolyEquiv R B M₀).toRingHom.comp
      (Polynomial.mapRingHom (Algebra.TensorProduct.map φ₂
        (AlgHom.id R (Module.End R M₀))).toRingHom)).toMonoidHom u₂
  let θ_equiv := (extendEquivBaseChange R A₂ B φ₂ M e₂).symm.trans
    (extendEquivBaseChange R A₁ B φ₁ M e₁)
  let θ : (Module.End (Polynomial B) (Polynomial B ⊗[R] M₀))ˣ :=
    ⟨θ_equiv.toLinearMap, θ_equiv.symm.toLinearMap,
      LinearMap.ext fun x => θ_equiv.apply_symm_apply x,
      LinearMap.ext fun x => θ_equiv.symm_apply_apply x⟩
  have hV_prod : V₁ * V₂ = θ := by
    have hu_map := congrArg (endPolyEquiv R B M₀) h_split
    apply Units.ext
    simpa [V₁, V₂, θ, θ_equiv, map_mul, M₀, AlgEquiv.apply_symm_apply] using hu_map
  have h_rTensor_smul : ∀ (C D : Type u) [CommRing C] [CommRing D] [Algebra R C] [Algebra R D]
      (χ : C →ₐ[R] D) (p : Polynomial C) (w : Polynomial C ⊗[R] M₀),
      LinearMap.rTensor M₀ (Polynomial.mapAlgHom χ).toLinearMap (p • w) =
        p.map χ.toRingHom • LinearMap.rTensor M₀ (Polynomial.mapAlgHom χ).toLinearMap w := by
    intro C D _ _ _ _ χ p w
    induction w using TensorProduct.inductionOn with
    | tmul q m₀ =>
      change (p * q).map χ.toRingHom ⊗ₜ[R] m₀ = (p.map χ.toRingHom * q.map χ.toRingHom) ⊗ₜ[R] m₀
      rw [Polynomial.map_mul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  have h_nat₁ : ∀ z : Polynomial A₁ ⊗[R] M₀,
      LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ₁).toLinearMap (U₁.1 z) =
      V₁.1 (LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ₁).toLinearMap z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul p m₀ =>
      have hp : p ⊗ₜ[R] m₀ = p • ((1 : Polynomial A₁) ⊗ₜ[R] m₀) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hp, map_smul, h_rTensor_smul]
      have h1 : LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ₁).toLinearMap
          (U₁.1 ((1 : Polynomial A₁) ⊗ₜ[R] m₀)) = V₁.1 ((1 : Polynomial B) ⊗ₜ[R] m₀) := by
        simpa [U₁, V₁] using (endPolyEquiv_nat R A₁ B φ₁ M₀ u₁.1 m₀).symm
      rw [h1, ← map_smul]
      congr 1
      rw [h_rTensor_smul]
      congr 1
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, Polynomial.coe_mapAlgHom,
        Polynomial.map_one]
    | add x y hx hy => simp [hx, hy]
  have h_nat₂ : ∀ z : Polynomial A₂ ⊗[R] M₀,
      LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ₂).toLinearMap (U₂.1 z) =
      V₂.1 (LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ₂).toLinearMap z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul p m₀ =>
      have hp : p ⊗ₜ[R] m₀ = p • ((1 : Polynomial A₂) ⊗ₜ[R] m₀) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hp, map_smul, h_rTensor_smul]
      have h1 : LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ₂).toLinearMap
          (U₂.1 ((1 : Polynomial A₂) ⊗ₜ[R] m₀)) = V₂.1 ((1 : Polynomial B) ⊗ₜ[R] m₀) := by
        simpa [U₂, V₂] using (endPolyEquiv_nat R A₂ B φ₂ M₀ u₂.1 m₀).symm
      rw [h1, ← map_smul]
      congr 1
      rw [h_rTensor_smul]
      congr 1
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, Polynomial.coe_mapAlgHom,
        Polynomial.map_one]
    | add x y hx hy => simp [hx, hy]
  have h_nat₁_inv : ∀ z : Polynomial A₁ ⊗[R] M₀,
      LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ₁).toLinearMap (U₁⁻¹.1 z) =
      V₁⁻¹.1 (LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ₁).toLinearMap z) := by
    intro z
    have h_app := congrArg (fun x => V₁⁻¹.1 x) (h_nat₁ (U₁⁻¹.1 z))
    have hU : U₁.1 (U₁⁻¹.1 z) = z := by
      change (U₁ * U₁⁻¹).1 z = z
      simp
    have hV : V₁⁻¹.1 (V₁.1 (LinearMap.rTensor M₀
        (Polynomial.mapAlgHom φ₁).toLinearMap (U₁⁻¹.1 z))) =
        LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ₁).toLinearMap (U₁⁻¹.1 z) := by
      change (V₁⁻¹ * V₁).1 _ = _
      simp
    rw [hU, hV] at h_app
    exact h_app.symm
  rw [transEndUnit_apply, transEndUnit_apply]
  change LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ₁).toLinearMap
      (U₁⁻¹.1 (e₁ (1 ⊗ₜ[Polynomial R] m))) =
    LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ₂).toLinearMap
      (U₂.1 (e₂ (1 ⊗ₜ[Polynomial R] m)))
  rw [h_nat₁_inv, h_nat₂, ← extendEquivBaseChange_one_tmul R A₁ B φ₁ M e₁ m,
    ← extendEquivBaseChange_one_tmul R A₂ B φ₂ M e₂ m]
  have h_θ : V₁.1 (V₂.1 (extendEquivBaseChange R A₂ B φ₂ M e₂ (1 ⊗ₜ[Polynomial R] m))) =
      extendEquivBaseChange R A₁ B φ₁ M e₁ (1 ⊗ₜ[Polynomial R] m) := by
    have h_mul := congrArg (fun (x : (Module.End (Polynomial B) (Polynomial B ⊗[R] M₀))ˣ) =>
      x.1 (extendEquivBaseChange R A₂ B φ₂ M e₂ (1 ⊗ₜ[Polynomial R] m))) hV_prod
    simpa [θ, θ_equiv] using h_mul
  have h_inv := congrArg (fun x => V₁⁻¹.1 x) h_θ
  have hV' : V₁⁻¹.1 (V₁.1 (V₂.1 (extendEquivBaseChange R A₂ B φ₂ M e₂
      (1 ⊗ₜ[Polynomial R] m)))) =
      V₂.1 (extendEquivBaseChange R A₂ B φ₂ M e₂ (1 ⊗ₜ[Polynomial R] m)) := by
    change (V₁⁻¹ * V₁).1 _ = _
    simp
  rw [hV'] at h_inv
  exact h_inv.symm

private lemma gluing_rTensor_comm (R : Type u) [CommRing R]
    (A₁ B L₁ L₂ : Type u) [CommRing A₁] [CommRing B] [CommRing L₁] [CommRing L₂]
    [Algebra R A₁] [Algebra R B] [Algebra R L₁] [Algebra R L₂]
    [Algebra (Polynomial R) L₁] [Algebra (Polynomial R) L₂]
    [IsScalarTower R (Polynomial R) L₁] [IsScalarTower R (Polynomial R) L₂]
    (φ : A₁ →ₐ[R] B) (M : Type v) [AddCommGroup M] [Module (Polynomial R) M]
    (M₀ : Type*) [AddCommGroup M₀] [Module R M₀] :
    letI : Algebra (Polynomial R) (Polynomial A₁) :=
      (Polynomial.mapRingHom (algebraMap R A₁)).toAlgebra
    letI : Algebra (Polynomial R) (Polynomial B) :=
      (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
    letI : IsScalarTower R (Polynomial R) (Polynomial A₁) :=
      IsScalarTower.of_algebraMap_eq (fun r => by
        change algebraMap R (Polynomial A₁) r = Polynomial.map (algebraMap R A₁) (Polynomial.C r)
        rw [Polynomial.map_C]; rfl)
    letI : IsScalarTower R (Polynomial R) (Polynomial B) :=
      IsScalarTower.of_algebraMap_eq (fun r => by
        change algebraMap R (Polynomial B) r = Polynomial.map (algebraMap R B) (Polynomial.C r)
        rw [Polynomial.map_C]; rfl)
    ∀ (e₁ : Polynomial A₁ ≃ₐ[Polynomial R] L₁)
      (e₂ : Polynomial B ≃ₐ[Polynomial R] L₂)
      (ψL : L₁ →ₐ[Polynomial R] L₂)
      (_h_comm : ∀ p : Polynomial A₁, ψL (e₁ p) = e₂ (Polynomial.map φ p))
      (ψ_src : Polynomial A₁ ⊗[Polynomial R] M ≃ₗ[Polynomial A₁] Polynomial A₁ ⊗[R] M₀)
      (m : M),
    letI : Algebra (Polynomial A₁) L₁ := e₁.toRingEquiv.toRingHom.toAlgebra
    letI : IsScalarTower (Polynomial R) (Polynomial A₁) L₁ :=
      IsScalarTower.of_algebraMap_eq (fun p => (e₁.commutes p).symm)
    letI : IsScalarTower R (Polynomial A₁) L₁ :=
      IsScalarTower.of_algebraMap_eq (fun r => by
        change algebraMap R L₁ r = e₁ (Polynomial.C (algebraMap R A₁ r))
        rw [← Polynomial.map_C (algebraMap R A₁)]
        change algebraMap R L₁ r = e₁ (algebraMap (Polynomial R) (Polynomial A₁) (Polynomial.C r))
        rw [e₁.commutes, ← Polynomial.algebraMap_eq]
        exact IsScalarTower.algebraMap_apply R (Polynomial R) L₁ r)
    letI : Algebra (Polynomial B) L₂ := e₂.toRingEquiv.toRingHom.toAlgebra
    letI : IsScalarTower R (Polynomial B) L₂ :=
      IsScalarTower.of_algebraMap_eq (fun r => by
        change algebraMap R L₂ r = e₂ (Polynomial.C (algebraMap R B r))
        rw [← Polynomial.map_C (algebraMap R B)]
        change algebraMap R L₂ r = e₂ (algebraMap (Polynomial R) (Polynomial B) (Polynomial.C r))
        rw [e₂.commutes, ← Polynomial.algebraMap_eq]
        exact IsScalarTower.algebraMap_apply R (Polynomial R) L₂ r)
    let e2L : Polynomial B →ₐ[R] L₂ :=
      { toRingHom := e₂.toRingEquiv.toRingHom
        commutes' := fun r => by
          change e₂ (Polynomial.C (algebraMap R B r)) = algebraMap R L₂ r
          rw [← Polynomial.map_C (algebraMap R B)]
          change e₂ (algebraMap (Polynomial R) (Polynomial B) (Polynomial.C r)) = algebraMap R L₂ r
          rw [e₂.commutes, ← Polynomial.algebraMap_eq]
          exact (IsScalarTower.algebraMap_apply R (Polynomial R) L₂ r).symm }
    let toL₂ : Polynomial B ⊗[R] M₀ →ₗ[R] L₂ ⊗[Polynomial R] (Polynomial R ⊗[R] M₀) :=
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange R (Polynomial R)
        L₂ L₂ M₀).symm.toLinearMap.restrictScalars R).comp
        (LinearMap.rTensor M₀ e2L.toLinearMap)
    let ψ₁ : L₁ ⊗[Polynomial R] M ≃ₗ[L₁] L₁ ⊗[Polynomial R] (Polynomial R ⊗[R] M₀) :=
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (Polynomial R) (Polynomial A₁) L₁ L₁ M).symm.trans
        ((LinearEquiv.baseChange (Polynomial A₁) L₁ (Polynomial A₁ ⊗[Polynomial R] M)
          (Polynomial A₁ ⊗[R] M₀) ψ_src).trans
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange R (Polynomial A₁) L₁ L₁ M₀).trans
            (TensorProduct.AlgebraTensorModule.cancelBaseChange R (Polynomial R) L₁ L₁ M₀).symm))
    LinearMap.rTensor (Polynomial R ⊗[R] M₀) ψL.toLinearMap (ψ₁ ((1 : L₁) ⊗ₜ[Polynomial R] m)) =
      toL₂ (LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ).toLinearMap
        (ψ_src (1 ⊗ₜ[Polynomial R] m))) := by
  let : Algebra (Polynomial R) (Polynomial A₁) :=
    (Polynomial.mapRingHom (algebraMap R A₁)).toAlgebra
  let : Algebra (Polynomial R) (Polynomial B) :=
    (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
  let : IsScalarTower R (Polynomial R) (Polynomial A₁) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap R (Polynomial A₁) r = Polynomial.map (algebraMap R A₁) (Polynomial.C r)
      rw [Polynomial.map_C]; rfl)
  let : IsScalarTower R (Polynomial R) (Polynomial B) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap R (Polynomial B) r = Polynomial.map (algebraMap R B) (Polynomial.C r)
      rw [Polynomial.map_C]; rfl)
  intro e₁ e₂ ψL h_comm ψ_src m e2L toL₂ ψ₁
  let : Algebra (Polynomial A₁) L₁ := e₁.toRingEquiv.toRingHom.toAlgebra
  let : IsScalarTower (Polynomial R) (Polynomial A₁) L₁ :=
    IsScalarTower.of_algebraMap_eq (fun p => (e₁.commutes p).symm)
  let : IsScalarTower R (Polynomial A₁) L₁ :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap R L₁ r = e₁ (Polynomial.C (algebraMap R A₁ r))
      rw [← Polynomial.map_C (algebraMap R A₁)]
      change algebraMap R L₁ r = e₁ (algebraMap (Polynomial R) (Polynomial A₁) (Polynomial.C r))
      rw [e₁.commutes, ← Polynomial.algebraMap_eq]
      exact IsScalarTower.algebraMap_apply R (Polynomial R) L₁ r)
  let : Algebra (Polynomial B) L₂ := e₂.toRingEquiv.toRingHom.toAlgebra
  let : IsScalarTower R (Polynomial B) L₂ :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap R L₂ r = e₂ (Polynomial.C (algebraMap R B r))
      rw [← Polynomial.map_C (algebraMap R B)]
      change algebraMap R L₂ r = e₂ (algebraMap (Polynomial R) (Polynomial B) (Polynomial.C r))
      rw [e₂.commutes, ← Polynomial.algebraMap_eq]
      exact IsScalarTower.algebraMap_apply R (Polynomial R) L₂ r)
  simp only [ψ₁, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange_tmul]
  have h_aux : ∀ z : Polynomial A₁ ⊗[R] M₀,
      LinearMap.rTensor (Polynomial R ⊗[R] M₀) ψL.toLinearMap
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange R (Polynomial R) L₁ L₁ M₀).symm
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange R (Polynomial A₁) L₁ L₁ M₀)
            ((1 : L₁) ⊗ₜ[Polynomial A₁] z))) =
      toL₂ (LinearMap.rTensor M₀ (Polynomial.mapAlgHom φ).toLinearMap z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul p m₀ =>
      simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
        LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        Polynomial.coe_mapAlgHom, LinearMap.comp_apply, toL₂]
      change (ψL (e₁ p * 1)) ⊗ₜ[Polynomial R] ((1 : Polynomial R) ⊗ₜ[R] m₀) =
        (e₂ (Polynomial.map φ p)) ⊗ₜ[Polynomial R] ((1 : Polynomial R) ⊗ₜ[R] m₀)
      rw [mul_one, h_comm]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy]
  exact h_aux (ψ_src (1 ⊗ₜ[Polynomial R] m))

/-- **Quillen's coprime gluing theorem**:
If `M` is a finitely presented `R[X]`-module, `f, g : R` are coprime (`IsCoprime f g`),
and `M` is extended after localization at `f` and at `g`, then `M` is extended from `R`. -/
private lemma quillen_coprime_gluing (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module (Polynomial R) M] [Module.FinitePresentation (Polynomial R) M]
    (f g : R) (hfg : IsCoprime f g) (hf : IsExtendedAt R M f) (hg : IsExtendedAt R M g) :
    IsExtended R M := by
  let instAlgR : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
  have instTowerR : IsScalarTower R (Polynomial R) R :=
    IsScalarTower.of_algebraMap_eq (fun r => (Polynomial.coeff_C_zero).symm)
  let M₀ := @TensorProduct (Polynomial R) _ R M _ _ instAlgR.toModule _
  let : AddCommGroup M₀ :=
    @TensorProduct.addCommGroup (Polynomial R) _ R M _ _ instAlgR.toModule _
  let : Module R M₀ :=
    let : Algebra (Polynomial R) R := instAlgR
    have : IsScalarTower R (Polynomial R) R := instTowerR
    TensorProduct.leftModule
  let A := Localization.Away f
  let B := Localization.Away g
  let AB := Localization.Away (f * g)
  have : Module.Flat R A := IsLocalization.flat A (Submonoid.powers f)
  have : Module.Flat R B := IsLocalization.flat B (Submonoid.powers g)
  have : Module.Flat R AB := IsLocalization.flat AB (Submonoid.powers (f * g))
  let : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  let : Algebra (Polynomial R) (Polynomial B) :=
    (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
  let : Algebra (Polynomial R) (Polynomial AB) :=
    (Polynomial.mapRingHom (algebraMap R AB)).toAlgebra
  let : Algebra (Polynomial A) (Polynomial AB) :=
    (Polynomial.mapRingHom (awayToMulLeft f g).toRingHom).toAlgebra
  let : Algebra (Polynomial B) (Polynomial AB) :=
    (Polynomial.mapRingHom (awayToMulRight f g).toRingHom).toAlgebra
  let : Algebra A AB := (awayToMulLeft f g).toRingHom.toAlgebra
  let : Algebra B AB := (awayToMulRight f g).toRingHom.toAlgebra
  have : IsScalarTower R A AB :=
    IsScalarTower.of_algebraMap_eq (fun r => ((awayToMulLeft f g).commutes r).symm)
  have : IsScalarTower R B AB :=
    IsScalarTower.of_algebraMap_eq (fun r => ((awayToMulRight f g).commutes r).symm)
  have : IsScalarTower R (Polynomial A) (Polynomial AB) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change Polynomial.C (algebraMap R AB r) =
        (Polynomial.C (algebraMap R A r)).map (awayToMulLeft f g)
      rw [Polynomial.map_C]
      exact congrArg Polynomial.C ((awayToMulLeft f g).commutes r).symm)
  have : IsScalarTower R (Polynomial B) (Polynomial AB) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change Polynomial.C (algebraMap R AB r) =
        (Polynomial.C (algebraMap R B r)).map (awayToMulRight f g)
      rw [Polynomial.map_C]
      exact congrArg Polynomial.C ((awayToMulRight f g).commutes r).symm)
  have : IsScalarTower (Polynomial R) (Polynomial A) (Polynomial AB) :=
    IsScalarTower.of_algebraMap_eq (fun p => by
      change p.map (algebraMap R AB) = (p.map (algebraMap R A)).map (awayToMulLeft f g)
      rw [Polynomial.map_map]
      exact congr_arg (fun φ => Polynomial.map φ p)
        (RingHom.ext fun r => ((awayToMulLeft f g).commutes r).symm))
  have : IsScalarTower (Polynomial R) (Polynomial B) (Polynomial AB) :=
    IsScalarTower.of_algebraMap_eq (fun p => by
      change p.map (algebraMap R AB) = (p.map (algebraMap R B)).map (awayToMulRight f g)
      rw [Polynomial.map_map]
      exact congr_arg (fun φ => Polynomial.map φ p)
        (RingHom.ext fun r => ((awayToMulRight f g).commutes r).symm))
  let φf := normalizedExtendedEquiv R A M hf
  let φg := normalizedExtendedEquiv R B M hg
  let Φf := extendEquivBaseChange R A AB (awayToMulLeft f g) M φf
  let Φg := extendEquivBaseChange R B AB (awayToMulRight f g) M φg
  let θ_equiv : Polynomial AB ⊗[R] M₀ ≃ₗ[Polynomial AB] Polynomial AB ⊗[R] M₀ :=
    Φg.symm.trans Φf
  let θ : (Module.End (Polynomial AB) (Polynomial AB ⊗[R] M₀))ˣ :=
    ⟨θ_equiv.toLinearMap, θ_equiv.symm.toLinearMap,
      LinearMap.ext fun x => θ_equiv.apply_symm_apply x,
      LinearMap.ext fun x => θ_equiv.symm_apply_apply x⟩
  let u : (Polynomial (AB ⊗[R] Module.End R M₀))ˣ :=
    Units.map (endPolyEquiv R AB M₀).symm.toRingHom.toMonoidHom θ
  let hΦf_eval := extendEquivBaseChange_eval_zero_eq R A B AB
    (awayToMulLeft f g) (awayToMulRight f g) M hf hg
  have hu0 : u.1.coeff 0 = 1 := by
    rw [endPolyEquiv_coeff_zero_iff R AB M₀ u.1]
    intro m₀
    have hu_eq : (endPolyEquiv R AB M₀) u.1 = θ.1 := by
      simp [u]
    rw [hu_eq]
    change polyEvalZeroTensorMap R AB M₀ (Φf (Φg.symm ((1 : Polynomial AB) ⊗ₜ[R] m₀))) =
      (1 : AB) ⊗ₜ[R] m₀
    rw [hΦf_eval, Φg.apply_symm_apply, polyEvalZeroTensorMap_tmul, AddMonoidAlgebra.coeff_one_zero]
  obtain ⟨u₁, u₂, hu_split⟩ :=
    quillen_algebra_splitting (E := Module.End R M₀) f g hfg u hu0
  let ψf := transEndUnit R A M M₀ φf u₁⁻¹
  let ψg := transEndUnit R B M M₀ φg u₂
  let hψ_agree := transEndUnit_agree R A B AB (awayToMulLeft f g) (awayToMulRight f g) M
    φf φg u₁ u₂ (by simpa [u, θ, θ_equiv] using hu_split.2.2)
  -- Transport `ψf`, `ψg`, and `hψ_agree` to `Localization.Away (Polynomial.C f)` and `Localization.Away (Polynomial.C g)`
  have hLocA : IsLocalization ((Submonoid.powers f).map Polynomial.C) (Polynomial A) :=
    Polynomial.isLocalization (Submonoid.powers f) A
  have hLocB : IsLocalization ((Submonoid.powers g).map Polynomial.C) (Polynomial B) :=
    Polynomial.isLocalization (Submonoid.powers g) B
  have hLocAB : IsLocalization ((Submonoid.powers (f * g)).map Polynomial.C) (Polynomial AB) :=
    Polynomial.isLocalization (Submonoid.powers (f * g)) AB
  rw [Submonoid.map_powers] at hLocA hLocB hLocAB
  have hLocAB' : IsLocalization.Away (Polynomial.C f * Polynomial.C g) (Polynomial AB) := by
    rw [← Polynomial.C_mul]
    exact hLocAB
  let eA : Polynomial A ≃ₐ[Polynomial R] Localization.Away (Polynomial.C f) :=
    IsLocalization.algEquiv (Submonoid.powers (Polynomial.C f)) (Polynomial A)
      (Localization.Away (Polynomial.C f))
  let eB : Polynomial B ≃ₐ[Polynomial R] Localization.Away (Polynomial.C g) :=
    IsLocalization.algEquiv (Submonoid.powers (Polynomial.C g)) (Polynomial B)
      (Localization.Away (Polynomial.C g))
  let eAB : Polynomial AB ≃ₐ[Polynomial R] Localization.Away (Polynomial.C f * Polynomial.C g) :=
    IsLocalization.algEquiv (Submonoid.powers (Polynomial.C f * Polynomial.C g)) (Polynomial AB)
      (Localization.Away (Polynomial.C f * Polynomial.C g))
  let : Algebra (Polynomial A) (Localization.Away (Polynomial.C f)) := eA.toRingHom.toAlgebra
  let : Algebra (Polynomial B) (Localization.Away (Polynomial.C g)) := eB.toRingHom.toAlgebra
  have : IsScalarTower (Polynomial R) (Polynomial A) (Localization.Away (Polynomial.C f)) :=
    IsScalarTower.of_algebraMap_eq (fun p => (eA.commutes p).symm)
  have : IsScalarTower (Polynomial R) (Polynomial B) (Localization.Away (Polynomial.C g)) :=
    IsScalarTower.of_algebraMap_eq (fun p => (eB.commutes p).symm)
  have : IsScalarTower R (Polynomial A) (Localization.Away (Polynomial.C f)) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap (Polynomial R) (Localization.Away (Polynomial.C f)) (Polynomial.C r) =
        eA (Polynomial.C (algebraMap R A r))
      rw [← eA.commutes (Polynomial.C r)]
      change eA (Polynomial.map (algebraMap R A) (Polynomial.C r)) = _
      rw [Polynomial.map_C])
  have : IsScalarTower R (Polynomial B) (Localization.Away (Polynomial.C g)) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap (Polynomial R) (Localization.Away (Polynomial.C g)) (Polynomial.C r) =
        eB (Polynomial.C (algebraMap R B r))
      rw [← eB.commutes (Polynomial.C r)]
      change eB (Polynomial.map (algebraMap R B) (Polynomial.C r)) = _
      rw [Polynomial.map_C])
  have : IsScalarTower R (Polynomial R) (Localization.Away (Polynomial.C f)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R (Polynomial R) (Localization.Away (Polynomial.C g)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let Q := Polynomial R ⊗[R] M₀
  let ψ₁ : Localization.Away (Polynomial.C f) ⊗[Polynomial R] M ≃ₗ[Localization.Away (Polynomial.C f)]
      Localization.Away (Polynomial.C f) ⊗[Polynomial R] Q := by
    let e1 := (TensorProduct.AlgebraTensorModule.cancelBaseChange (Polynomial R) (Polynomial A)
      (Localization.Away (Polynomial.C f)) (Localization.Away (Polynomial.C f)) M).symm
    let e2 := LinearEquiv.baseChange (Polynomial A) (Localization.Away (Polynomial.C f))
      _ _ ψf
    let e3 := TensorProduct.AlgebraTensorModule.cancelBaseChange R (Polynomial A)
      (Localization.Away (Polynomial.C f)) (Localization.Away (Polynomial.C f)) M₀
    let e4 := (TensorProduct.AlgebraTensorModule.cancelBaseChange R (Polynomial R)
      (Localization.Away (Polynomial.C f)) (Localization.Away (Polynomial.C f)) M₀).symm
    exact e1.trans (e2.trans (e3.trans e4))
  let ψ₂ : Localization.Away (Polynomial.C g) ⊗[Polynomial R] M ≃ₗ[Localization.Away (Polynomial.C g)]
      Localization.Away (Polynomial.C g) ⊗[Polynomial R] Q := by
    let e1 := (TensorProduct.AlgebraTensorModule.cancelBaseChange (Polynomial R) (Polynomial B)
      (Localization.Away (Polynomial.C g)) (Localization.Away (Polynomial.C g)) M).symm
    let e2 := LinearEquiv.baseChange (Polynomial B) (Localization.Away (Polynomial.C g))
      _ _ ψg
    let e3 := TensorProduct.AlgebraTensorModule.cancelBaseChange R (Polynomial B)
      (Localization.Away (Polynomial.C g)) (Localization.Away (Polynomial.C g)) M₀
    let e4 := (TensorProduct.AlgebraTensorModule.cancelBaseChange R (Polynomial R)
      (Localization.Away (Polynomial.C g)) (Localization.Away (Polynomial.C g)) M₀).symm
    exact e1.trans (e2.trans (e3.trans e4))
  have h_comm_left : ∀ p : Polynomial A,
      awayToMulLeft (Polynomial.C f) (Polynomial.C g) (eA p) =
      eAB (Polynomial.map (awayToMulLeft f g) p) := by
    have h_ring :
        (awayToMulLeft (Polynomial.C f) (Polynomial.C g)).toRingHom.comp eA.toRingHom =
        eAB.toRingHom.comp (Polynomial.mapRingHom (awayToMulLeft f g).toRingHom) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.C f))
      apply Polynomial.ringHom_ext
      · intro r
        change awayToMulLeft (Polynomial.C f) (Polynomial.C g)
            (eA (algebraMap (Polynomial R) (Polynomial A) (Polynomial.C r))) =
          eAB ((algebraMap (Polynomial R) (Polynomial A) (Polynomial.C r)).map (awayToMulLeft f g))
        rw [eA.commutes, (awayToMulLeft (Polynomial.C f) (Polynomial.C g)).commutes]
        change algebraMap (Polynomial R) (Localization.Away (Polynomial.C f * Polynomial.C g)) (Polynomial.C r) =
          eAB (((Polynomial.C r).map (algebraMap R A)).map (awayToMulLeft f g))
        rw [Polynomial.map_C, Polynomial.map_C]
        erw [(awayToMulLeft f g).commutes]
        rw [show Polynomial.C (algebraMap R AB r) = algebraMap (Polynomial R) (Polynomial AB) (Polynomial.C r) from by
            change _ = Polynomial.map (algebraMap R AB) (Polynomial.C r); rw [Polynomial.map_C],
          eAB.commutes]
      · change awayToMulLeft (Polynomial.C f) (Polynomial.C g)
            (eA (algebraMap (Polynomial R) (Polynomial A) Polynomial.X)) =
          eAB ((algebraMap (Polynomial R) (Polynomial A) Polynomial.X).map (awayToMulLeft f g))
        rw [eA.commutes, (awayToMulLeft (Polynomial.C f) (Polynomial.C g)).commutes]
        change algebraMap (Polynomial R) (Localization.Away (Polynomial.C f * Polynomial.C g)) Polynomial.X =
          eAB ((Polynomial.X.map (algebraMap R A)).map (awayToMulLeft f g))
        rw [Polynomial.map_X, Polynomial.map_X,
          show (Polynomial.X : Polynomial AB) = algebraMap (Polynomial R) (Polynomial AB) Polynomial.X from by
            change _ = Polynomial.map (algebraMap R AB) Polynomial.X; rw [Polynomial.map_X],
          eAB.commutes]
    exact fun p => RingHom.congr_fun h_ring p
  have h_comm_right : ∀ p : Polynomial B,
      awayToMulRight (Polynomial.C f) (Polynomial.C g) (eB p) =
      eAB (Polynomial.map (awayToMulRight f g) p) := by
    have h_ring :
        (awayToMulRight (Polynomial.C f) (Polynomial.C g)).toRingHom.comp eB.toRingHom =
        eAB.toRingHom.comp (Polynomial.mapRingHom (awayToMulRight f g).toRingHom) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.C g))
      apply Polynomial.ringHom_ext
      · intro r
        change awayToMulRight (Polynomial.C f) (Polynomial.C g)
            (eB (algebraMap (Polynomial R) (Polynomial B) (Polynomial.C r))) =
          eAB ((algebraMap (Polynomial R) (Polynomial B) (Polynomial.C r)).map (awayToMulRight f g))
        rw [eB.commutes, (awayToMulRight (Polynomial.C f) (Polynomial.C g)).commutes]
        change algebraMap (Polynomial R) (Localization.Away (Polynomial.C f * Polynomial.C g)) (Polynomial.C r) =
          eAB (((Polynomial.C r).map (algebraMap R B)).map (awayToMulRight f g))
        rw [Polynomial.map_C, Polynomial.map_C]
        erw [(awayToMulRight f g).commutes]
        rw [show Polynomial.C (algebraMap R AB r) = algebraMap (Polynomial R) (Polynomial AB) (Polynomial.C r) from by
            change _ = Polynomial.map (algebraMap R AB) (Polynomial.C r); rw [Polynomial.map_C],
          eAB.commutes]
      · change awayToMulRight (Polynomial.C f) (Polynomial.C g)
            (eB (algebraMap (Polynomial R) (Polynomial B) Polynomial.X)) =
          eAB ((algebraMap (Polynomial R) (Polynomial B) Polynomial.X).map (awayToMulRight f g))
        rw [eB.commutes, (awayToMulRight (Polynomial.C f) (Polynomial.C g)).commutes]
        change algebraMap (Polynomial R) (Localization.Away (Polynomial.C f * Polynomial.C g)) Polynomial.X =
          eAB ((Polynomial.X.map (algebraMap R B)).map (awayToMulRight f g))
        rw [Polynomial.map_X, Polynomial.map_X,
          show (Polynomial.X : Polynomial AB) = algebraMap (Polynomial R) (Polynomial AB) Polynomial.X from by
            change _ = Polynomial.map (algebraMap R AB) Polynomial.X; rw [Polynomial.map_X],
          eAB.commutes]
    exact fun p => RingHom.congr_fun h_ring p
  have h_agree_final : ∀ m : M,
      LinearMap.rTensor Q (awayToMulLeft (Polynomial.C f) (Polynomial.C g)).toLinearMap
        (ψ₁ ((1 : Localization.Away (Polynomial.C f)) ⊗ₜ[Polynomial R] m)) =
      LinearMap.rTensor Q (awayToMulRight (Polynomial.C f) (Polynomial.C g)).toLinearMap
        (ψ₂ ((1 : Localization.Away (Polynomial.C g)) ⊗ₜ[Polynomial R] m)) := by
    intro m
    let LAB := Localization.Away (Polynomial.C f * Polynomial.C g)
    let : Algebra (Polynomial AB) LAB := eAB.toRingHom.toAlgebra
    have : IsScalarTower R (Polynomial R) LAB :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let eAB_R : Polynomial AB →ₐ[R] LAB :=
      { eAB.toRingHom with
        commutes' := fun r => by
          change eAB (Polynomial.C (algebraMap R AB r)) = algebraMap R LAB r
          rw [show Polynomial.C (algebraMap R AB r) = algebraMap (Polynomial R) (Polynomial AB) (Polynomial.C r) from by
            change _ = Polynomial.map (algebraMap R AB) (Polynomial.C r); rw [Polynomial.map_C]]
          rw [eAB.commutes]
          rfl }
    let toLAB : Polynomial AB ⊗[R] M₀ →ₗ[R] LAB ⊗[Polynomial R] Q :=
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange R (Polynomial R)
        LAB LAB M₀).symm.toLinearMap.restrictScalars R).comp
        (LinearMap.rTensor M₀ eAB_R.toLinearMap)
    have h_left := gluing_rTensor_comm R A AB (Localization.Away (Polynomial.C f))
      (Localization.Away (Polynomial.C f * Polynomial.C g)) (awayToMulLeft f g) M M₀
      eA eAB (awayToMulLeft (Polynomial.C f) (Polynomial.C g)) h_comm_left ψf m
    have h_right := gluing_rTensor_comm R B AB (Localization.Away (Polynomial.C g))
      (Localization.Away (Polynomial.C f * Polynomial.C g)) (awayToMulRight f g) M M₀
      eB eAB (awayToMulRight (Polynomial.C f) (Polynomial.C g)) h_comm_right ψg m
    rw [h_left, h_right]
    exact congrArg toLAB (hψ_agree m)
  obtain ⟨e_final⟩ := zariski_descent_equiv (Polynomial.C f) (Polynomial.C g)
    (hfg.map Polynomial.C) M Q ψ₁ ψ₂ h_agree_final
  exact (isExtended_iff_tensor_zero R M).mpr ⟨e_final⟩

private lemma isExtendedBase_of_isExtended (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] (M : Type v) [AddCommGroup M] [Module (Polynomial R) M]
    (h : IsExtended R M) : IsExtendedBase R A M := by
  obtain ⟨N, _, _, ⟨e⟩⟩ := h
  let : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  refine ⟨A ⊗[R] N, inferInstance, inferInstance, ⟨?_⟩⟩
  exact (LinearEquiv.baseChange (Polynomial R) (Polynomial A) M (Polynomial R ⊗[R] N) e).trans
    (polyBaseChangeTensorEquiv R A N)

lemma isExtendedAt_zero (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module (Polynomial R) M] : IsExtendedAt R M 0 := by
  let A := Localization.Away (0 : R)
  have hsubA : Subsingleton A := by
    rw [← subsingleton_iff_zero_eq_one]
    have hu : IsUnit ((algebraMap R A) 0) :=
      IsLocalization.map_units A ⟨(0 : R), Submonoid.mem_powers 0⟩
    rw [map_zero] at hu
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
    simpa using hb
  have hsubPA : Subsingleton (Polynomial A) :=
    ⟨fun p q => by
      cases p; cases q; congr 1
      exact Finsupp.ext (fun _ => Subsingleton.elim _ _)⟩
  let : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  have hsub1 : Subsingleton (Polynomial A ⊗[Polynomial R] M) :=
    Module.subsingleton (Polynomial A) _
  have hsub2 : Subsingleton (Polynomial A ⊗[A] PUnit.{max u v + 1}) :=
    Module.subsingleton (Polynomial A) _
  refine ⟨PUnit.{max u v + 1}, inferInstance, inferInstance, ⟨?_⟩⟩
  exact
    { toFun := 0
      invFun := 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _
      map_smul' := fun _ _ => Subsingleton.elim _ _ }

lemma isExtendedAt_mul (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module (Polynomial R) M] (a f : R) (hf : IsExtendedAt R M f) :
    IsExtendedAt R M (a * f) := by
  let A := Localization.Away f
  let B := Localization.Away (a * f)
  let φ : A →ₐ[R] B := awayToMulRight a f
  let : Algebra A B := φ.toAlgebra
  have : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  exact isExtendedBase_trans R A B M hf

private lemma isExtendedAt_of_isExtendedBase_away (R B Bx : Type u) [CommRing R] [CommRing B]
    [CommRing Bx] [Algebra R B] [Algebra B Bx] [Algebra R Bx] [IsScalarTower R B Bx]
    (M : Type v) [AddCommGroup M] [Module (Polynomial R) M]
    (hBx : IsExtendedBase R Bx M) :
    letI : Algebra (Polynomial R) (Polynomial B) :=
      (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
    letI : Algebra (Polynomial B) (Polynomial Bx) :=
      (Polynomial.mapRingHom (algebraMap B Bx)).toAlgebra
    IsExtended Bx (Polynomial Bx ⊗[Polynomial B] (Polynomial B ⊗[Polynomial R] M)) := by
  let : Algebra (Polynomial R) (Polynomial B) :=
    (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
  let : Algebra (Polynomial R) (Polynomial Bx) :=
    (Polynomial.mapRingHom (algebraMap R Bx)).toAlgebra
  let : Algebra (Polynomial B) (Polynomial Bx) :=
    (Polynomial.mapRingHom (algebraMap B Bx)).toAlgebra
  let : IsScalarTower (Polynomial R) (Polynomial B) (Polynomial Bx) :=
    IsScalarTower.of_algebraMap_eq (fun p => by
      change Polynomial.map (algebraMap R Bx) p =
        Polynomial.map (algebraMap B Bx) (Polynomial.map (algebraMap R B) p)
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R B Bx])
  obtain ⟨N, _, _, ⟨e⟩⟩ := hBx
  refine ⟨N, inferInstance, inferInstance, ⟨?_⟩⟩
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange (Polynomial R) (Polynomial B)
    (Polynomial Bx) (Polynomial Bx) M).trans e

lemma isExtendedAt_add (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module (Polynomial R) M] [Module.FinitePresentation (Polynomial R) M]
    (f g : R) (hf : IsExtendedAt R M f) (hg : IsExtendedAt R M g) :
    IsExtendedAt R M (f + g) := by
  let B := Localization.Away (f + g)
  let : Algebra (Polynomial R) (Polynomial B) :=
    (Polynomial.mapRingHom (algebraMap R B)).toAlgebra
  let f' : B := algebraMap R B f
  let g' : B := algebraMap R B g
  have hcop : IsCoprime f' g' := by
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp
      (IsLocalization.map_units B ⟨f + g, Submonoid.mem_powers (f + g)⟩)
    refine ⟨u, u, ?_⟩
    calc u * f' + u * g' = u * (f' + g') := by ring
      _ = (algebraMap R B (f + g)) * u := by
        simp only [f', g', map_add, mul_comm]
      _ = 1 := hu
  have hLoc : ∀ (x : R), IsExtendedAt R M x →
      IsExtendedAt B (Polynomial B ⊗[Polynomial R] M) (algebraMap R B x) := by
    intro x hx
    let Ax := Localization.Away x
    let Bx := Localization.Away (algebraMap R B x)
    have hux : IsUnit (algebraMap R Bx x) := by
      have h1 : algebraMap R Bx x = algebraMap B Bx (algebraMap R B x) :=
        IsScalarTower.algebraMap_apply R B Bx x
      rw [h1]
      exact IsLocalization.map_units Bx ⟨algebraMap R B x, Submonoid.mem_powers _⟩
    let φ : Ax →ₐ[R] Bx :=
      { toRingHom := IsLocalization.Away.lift x hux
        commutes' := fun r => IsLocalization.lift_eq _ r }
    let : Algebra Ax Bx := φ.toAlgebra
    have : IsScalarTower R Ax Bx :=
      IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
    have hBx : IsExtendedBase R Bx M := isExtendedBase_trans R Ax Bx M hx
    exact isExtendedAt_of_isExtendedBase_away R B Bx M hBx
  exact quillen_coprime_gluing B (Polynomial B ⊗[Polynomial R] M) f' g' hcop
    (hLoc f hf) (hLoc g hg)

/-- The **patching ideal** of a finitely presented `R[X]`-module `M`, consisting of all
`f : R` such that `M_f` is extended from `R_f`. -/
noncomputable def patchingIdeal (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module (Polynomial R) M] [Module.FinitePresentation (Polynomial R) M] : Ideal R where
  carrier := {f : R | IsExtendedAt R M f}
  zero_mem' := isExtendedAt_zero R M
  add_mem' := isExtendedAt_add R M _ _
  smul_mem' := fun _ _ => isExtendedAt_mul R M _ _

/-- **Quillen's patching ideal theorem**:
For a finitely presented `R[X]`-module `M`, an element `f : R` belongs to the patching ideal
iff `M_f` is extended from `R_f`. -/
theorem quillen_patching_ideal (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module (Polynomial R) M] [Module.FinitePresentation (Polynomial R) M] (f : R) :
    f ∈ patchingIdeal R M ↔ IsExtendedAt R M f :=
  Iff.rfl

private noncomputable def evalZeroBaseChange (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] (M : Type v) [AddCommGroup M] [Module (Polynomial R) M] :
    letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
    letI : Algebra (Polynomial A) A := Polynomial.constantCoeff.toAlgebra
    letI : Algebra (Polynomial R) (Polynomial A) :=
      (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
    letI : IsScalarTower R (Polynomial R) R :=
      IsScalarTower.of_algebraMap_eq (fun _ => (Polynomial.coeff_C_zero).symm)
    A ⊗[Polynomial A] (Polynomial A ⊗[Polynomial R] M) ≃ₗ[A]
      A ⊗[R] (R ⊗[Polynomial R] M) := by
  letI : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
  letI : Algebra (Polynomial A) A := Polynomial.constantCoeff.toAlgebra
  letI : Algebra (Polynomial R) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  letI : Algebra (Polynomial R) A :=
    (RingHom.comp (algebraMap R A) Polynomial.constantCoeff).toAlgebra
  letI : Module R M := Module.compHom M (algebraMap R (Polynomial R))
  letI : IsScalarTower R (Polynomial R) M :=
    { smul_assoc := fun r p m => by
        rw [Algebra.smul_def, mul_smul]
        rfl }
  letI : IsScalarTower (Polynomial R) R A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower R (Polynomial R) R :=
    IsScalarTower.of_algebraMap_eq (fun r => (Polynomial.coeff_C_zero).symm)
  letI : IsScalarTower R (Polynomial R) A :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap R A r = algebraMap R A (Polynomial.constantCoeff (Polynomial.C r))
      rw [Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero])
  letI : IsScalarTower (Polynomial R) (Polynomial A) A :=
    IsScalarTower.of_algebraMap_eq (fun p => by
      change algebraMap R A (Polynomial.constantCoeff p) =
        Polynomial.constantCoeff (Polynomial.map (algebraMap R A) p)
      rw [Polynomial.constantCoeff_apply, Polynomial.constantCoeff_apply, Polynomial.coeff_map])
  have e1 := TensorProduct.AlgebraTensorModule.cancelBaseChange (Polynomial R) (Polynomial A)
    A A M
  have e2 := (TensorProduct.AlgebraTensorModule.cancelBaseChange (Polynomial R) R A A M).symm
  exact e1.trans e2

private lemma isExtendedAt_of_localizedModule_equiv (R Rs : Type u) [CommRing R] [CommRing Rs]
    [Algebra R Rs] (s : R) [IsLocalization.Away s Rs]
    (M : Type v) [AddCommGroup M] [Module (Polynomial R) M]
    (M₀ : Type (max u v)) [AddCommGroup M₀] [Module R M₀]
    (l' : LocalizedModule.Away (Polynomial.C s) M ≃ₗ[Localization (.powers (Polynomial.C s))]
      LocalizedModule.Away (Polynomial.C s) (Polynomial R ⊗[R] M₀)) :
    IsExtendedBase R Rs M := by
  let : Algebra (Polynomial R) (Polynomial Rs) :=
    (Polynomial.mapRingHom (algebraMap R Rs)).toAlgebra
  let : IsScalarTower R (Polynomial R) (Polynomial Rs) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap R (Polynomial Rs) r = Polynomial.map (algebraMap R Rs) (Polynomial.C r)
      rw [Polynomial.map_C]; rfl)
  have hLocS : IsLocalization ((Submonoid.powers s).map Polynomial.C) (Polynomial Rs) :=
    Polynomial.isLocalization (Submonoid.powers s) Rs
  rw [Submonoid.map_powers] at hLocS
  let e_poly : Localization.Away (Polynomial.C s) ≃ₐ[Polynomial R] Polynomial Rs :=
    (IsLocalization.algEquiv (Submonoid.powers (Polynomial.C s)) (Polynomial Rs)
      (Localization.Away (Polynomial.C s))).symm
  let : Algebra (Localization.Away (Polynomial.C s)) (Polynomial Rs) :=
    e_poly.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower (Polynomial R) (Localization.Away (Polynomial.C s)) (Polynomial Rs) :=
    IsScalarTower.of_algebraMap_eq (fun p => (e_poly.commutes p).symm)
  let eM : Polynomial Rs ⊗[Polynomial R] M ≃ₗ[Polynomial Rs]
      Polynomial Rs ⊗[Localization.Away (Polynomial.C s)]
        LocalizedModule.Away (Polynomial.C s) M :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (Polynomial R)
      (Localization.Away (Polynomial.C s)) (Polynomial Rs) (Polynomial Rs) M).symm.trans
      (LinearEquiv.baseChange (Localization.Away (Polynomial.C s)) (Polynomial Rs) _ _
        (LocalizedModule.equivTensorProduct (Submonoid.powers (Polynomial.C s)) M).symm)
  let eQ : Polynomial Rs ⊗[Localization.Away (Polynomial.C s)]
        LocalizedModule.Away (Polynomial.C s) (Polynomial R ⊗[R] M₀) ≃ₗ[Polynomial Rs]
      Polynomial Rs ⊗[Polynomial R] (Polynomial R ⊗[R] M₀) :=
    (LinearEquiv.baseChange (Localization.Away (Polynomial.C s)) (Polynomial Rs) _ _
      (LocalizedModule.equivTensorProduct (Submonoid.powers (Polynomial.C s))
        (Polynomial R ⊗[R] M₀))).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (Polynomial R)
        (Localization.Away (Polynomial.C s)) (Polynomial Rs) (Polynomial Rs)
        (Polynomial R ⊗[R] M₀))
  let e_final : Polynomial Rs ⊗[Polynomial R] M ≃ₗ[Polynomial Rs]
      Polynomial Rs ⊗[Rs] (Rs ⊗[R] M₀) :=
    eM.trans ((LinearEquiv.baseChange (Localization.Away (Polynomial.C s))
      (Polynomial Rs) _ _ l').trans (eQ.trans (polyBaseChangeTensorEquiv R Rs M₀)))
  exact ⟨Rs ⊗[R] M₀, inferInstance, inferInstance, ⟨e_final⟩⟩

private lemma quillen_patching_descent_step (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module (Polynomial R) M] [Module.FinitePresentation (Polynomial R) M]
    (Rₘ : Type u) [CommRing Rₘ] [Algebra R Rₘ] (S : Submonoid R) [IsLocalization S Rₘ]
    (hM𝔪 : IsExtendedBase R Rₘ M) :
    ∃ s ∈ S, IsExtendedAt R M s := by
  let instAlgR : Algebra (Polynomial R) R := Polynomial.constantCoeff.toAlgebra
  let instTowerR : IsScalarTower R (Polynomial R) R :=
    IsScalarTower.of_algebraMap_eq (fun r => (Polynomial.coeff_C_zero).symm)
  let M₀ := @TensorProduct (Polynomial R) _ R M _ _ instAlgR.toModule _
  let : AddCommGroup M₀ :=
    @TensorProduct.addCommGroup (Polynomial R) _ R M _ _ instAlgR.toModule _
  let : Module R M₀ :=
    let : Algebra (Polynomial R) R := instAlgR
    have : IsScalarTower R (Polynomial R) R := instTowerR
    TensorProduct.leftModule
  let Q := Polynomial R ⊗[R] M₀
  have : Module.FinitePresentation R M₀ :=
    let : Algebra (Polynomial R) R := instAlgR
    have : IsScalarTower R (Polynomial R) R := instTowerR
    inferInstance
  have : Module.FinitePresentation (Polynomial R) Q := inferInstance
  let : Algebra (Polynomial R) (Polynomial Rₘ) :=
    (Polynomial.mapRingHom (algebraMap R Rₘ)).toAlgebra
  let : IsScalarTower R (Polynomial R) (Polynomial Rₘ) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap R (Polynomial Rₘ) r = Polynomial.map (algebraMap R Rₘ) (Polynomial.C r)
      rw [Polynomial.map_C]; rfl)
  obtain ⟨N, _, _, ⟨eN⟩⟩ := hM𝔪
  obtain ⟨e_ext⟩ := (isExtended_iff_tensor_zero Rₘ _).mp ⟨N, inferInstance, inferInstance, ⟨eN⟩⟩
  let e_base :=
    let : Algebra (Polynomial R) R := instAlgR
    have : IsScalarTower R (Polynomial R) R := instTowerR
    evalZeroBaseChange R Rₘ M
  let l :=
    e_ext.trans ((LinearEquiv.baseChange Rₘ (Polynomial Rₘ) _ _ e_base).trans
      (polyBaseChangeTensorEquiv R Rₘ M₀).symm)
  have hLoc : IsLocalization (S.map Polynomial.C) (Polynomial Rₘ) :=
    Polynomial.isLocalization S Rₘ
  have hLM : IsLocalizedModule (S.map Polynomial.C)
      (TensorProduct.mk (Polynomial R) (Polynomial Rₘ) M 1) :=
    IsLocalization.tensorProduct_isLocalizedModule (S.map Polynomial.C) (Polynomial Rₘ)
  have hLQ : IsLocalizedModule (S.map Polynomial.C)
      (TensorProduct.mk (Polynomial R) (Polynomial Rₘ) Q 1) :=
    IsLocalization.tensorProduct_isLocalizedModule (S.map Polynomial.C) (Polynomial Rₘ)
  let l_lin : Polynomial Rₘ ⊗[Polynomial R] M ≃ₗ[Polynomial R] Polynomial Rₘ ⊗[Polynomial R] Q :=
    { toFun := fun x => l x
      invFun := fun y => l.symm y
      left_inv := l.left_inv
      right_inv := l.right_inv
      map_add' := l.map_add
      map_smul' := fun p x => by
        simp only [RingHom.id_apply]
        change l (algebraMap (Polynomial R) (Polynomial Rₘ) p • x) =
          algebraMap (Polynomial R) (Polynomial Rₘ) p • l x
        exact l.map_smul _ x }
  obtain ⟨r, hr, l', _⟩ := Module.FinitePresentation.exists_lift_equiv_of_isLocalizedModule
    (S := S.map Polynomial.C)
    (TensorProduct.mk (Polynomial R) (Polynomial Rₘ) M 1)
    (TensorProduct.mk (Polynomial R) (Polynomial Rₘ) Q 1)
    l_lin
  obtain ⟨s, hs, rfl⟩ := hr
  exact ⟨s, hs, isExtendedAt_of_localizedModule_equiv R (Localization.Away s) s M M₀ l'⟩

/-- **Quillen's patching theorem**:
A finitely presented `R[X]`-module `M` is extended from `R` if and only if for every
maximal ideal `𝔪` of `R`, the localization `M_𝔪` is extended from `R_𝔪`. -/
theorem quillen_patching_theorem (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module (Polynomial R) M] [Module.FinitePresentation (Polynomial R) M] :
    IsExtended R M ↔ ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], IsExtendedAtMaximal R M 𝔪 := by
  constructor
  · intro h 𝔪 _
    exact isExtendedBase_of_isExtended R (Localization.AtPrime 𝔪) M h
  · intro hmax
    have htop : patchingIdeal R M = ⊤ := by
      by_contra hne
      obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal (patchingIdeal R M) hne
      obtain ⟨s, hs_not_mem, hs_ext⟩ :=
        quillen_patching_descent_step R M (Localization.AtPrime 𝔪) 𝔪.primeCompl (hmax 𝔪)
      exact hs_not_mem (hle ((quillen_patching_ideal R M s).mpr hs_ext))
    have h1 : IsExtendedAt R M 1 := (quillen_patching_ideal R M 1).mp (htop ▸ Submodule.mem_top)
    let A := Localization.Away (1 : R)
    let e1 : A ≃ₐ[R] R := (IsLocalization.atOne R A).symm
    let e_poly : Polynomial A ≃ₐ[R] Polynomial R := Polynomial.mapAlgEquiv e1
    have h_alg_id : e_poly.toRingHom.comp (Polynomial.mapRingHom (algebraMap R A)) =
        RingHom.id (Polynomial R) := by
      apply Polynomial.ringHom_ext
      · intro r
        simp [e_poly]
      · simp [e_poly]
    have h_alg : ∀ p : Polynomial R,
        e_poly (Polynomial.map (algebraMap R A) p) = p :=
      fun p => RingHom.congr_fun h_alg_id p
    have h_alg' : ∀ q : Polynomial A,
        Polynomial.map (algebraMap R A) (e_poly q) = q := by
      intro q
      apply e_poly.injective
      exact h_alg (e_poly q)
    let : Algebra (Polynomial R) (Polynomial A) :=
      (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
    obtain ⟨N, _, _, ⟨e⟩⟩ := h1
    let : Module R N := Module.compHom N e1.symm.toRingHom
    let eM : M ≃ₗ[Polynomial R] Polynomial A ⊗[Polynomial R] M :=
      { toFun := fun m => (1 : Polynomial A) ⊗ₜ[Polynomial R] m
        invFun := TensorProduct.lift
          ({ toFun := fun q =>
              ({ toFun := fun m => (e_poly q) • m
                 map_add' := fun m₁ m₂ => smul_add (e_poly q) m₁ m₂
                 map_smul' := fun r m => by
                   simp only [RingHom.id_apply]
                   rw [← mul_smul, mul_comm, mul_smul] } : M →ₗ[Polynomial R] M)
             map_add' := fun q₁ q₂ => by ext m; simp [add_smul]
             map_smul' := fun r q => by
               ext m
               rw [Algebra.smul_def, map_mul]
               have h_alg_map : algebraMap (Polynomial R) (Polynomial A) r =
                   Polynomial.map (algebraMap R A) r := by
                 simp only [RingHom.algebraMap_toAlgebra, Polynomial.coe_mapRingHom]
               rw [h_alg_map, h_alg]
               change (r * e_poly q) • m = r • ((e_poly q) • m)
               rw [mul_smul] } :
              Polynomial A →ₗ[Polynomial R] (M →ₗ[Polynomial R] M))
        left_inv := fun m => by simp
        right_inv := fun z => by
          induction z using TensorProduct.inductionOn with
          | tmul q m =>
            simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
            change (1 : Polynomial A) ⊗ₜ[Polynomial R] ((e_poly q) • m) = q ⊗ₜ[Polynomial R] m
            rw [← TensorProduct.smul_tmul]
            change (Polynomial.map (algebraMap R A) (e_poly q) * 1) ⊗ₜ[Polynomial R] m =
              q ⊗ₜ[Polynomial R] m
            rw [mul_one, h_alg']
          | add x y hx hy =>
            dsimp only at hx hy ⊢
            rw [map_add, TensorProduct.tmul_add, hx, hy]
        map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
        map_smul' := fun p m => by
          simp only [RingHom.id_apply]
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul'] }
    let : Algebra A R := e1.toRingEquiv.toRingHom.toAlgebra
    let : IsScalarTower A R (Polynomial R) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let eN_symm : Polynomial R ⊗[R] N ≃ₗ[Polynomial R] Polynomial A ⊗[A] N :=
      { toFun := TensorProduct.lift
          ({ toFun := fun p =>
              ({ toFun := fun n => (e_poly.symm p) ⊗ₜ[A] n
                 map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
                 map_smul' := fun r n => by
                   simp only [RingHom.id_apply]
                   change e_poly.symm p ⊗ₜ[A] (e1.symm r • n) = r • (e_poly.symm p ⊗ₜ[A] n)
                   rw [← TensorProduct.smul_tmul,
                     show e1.symm r = algebraMap R A r from e1.symm.commutes r, algebraMap_smul]
                   rfl } : N →ₗ[R] Polynomial A ⊗[A] N)
             map_add' := fun p₁ p₂ => by
               ext n
               change (e_poly.symm (p₁ + p₂)) ⊗ₜ[A] n =
                 (e_poly.symm p₁) ⊗ₜ[A] n + (e_poly.symm p₂) ⊗ₜ[A] n
               rw [map_add, TensorProduct.add_tmul]
             map_smul' := fun r p => by
               ext n
               change (e_poly.symm (r • p)) ⊗ₜ[A] n = r • ((e_poly.symm p) ⊗ₜ[A] n)
               rw [map_smul]
               rfl } : Polynomial R →ₗ[R] (N →ₗ[R] Polynomial A ⊗[A] N))
        invFun := fun z =>
          (TensorProduct.lift
            ({ toFun := fun q =>
                ({ toFun := fun n => (e_poly q) ⊗ₜ[R] n
                   map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
                   map_smul' := fun a n => by
                     simp only [RingHom.id_apply]
                     have h_n : a • n = (e1 a) • n :=
                       congrArg (· • n) (e1.symm_apply_apply a).symm
                     rw [h_n, ← TensorProduct.smul_tmul (e1 a)]
                     rw [show (e1 a • e_poly q) = a • e_poly q from
                       (algebraMap_smul R a (e_poly q)).symm]
                     rfl } : N →ₗ[A] Polynomial R ⊗[R] N)
               map_add' := fun q₁ q₂ => by
                 ext n
                 change (e_poly (q₁ + q₂)) ⊗ₜ[R] n =
                   (e_poly q₁) ⊗ₜ[R] n + (e_poly q₂) ⊗ₜ[R] n
                 rw [map_add, TensorProduct.add_tmul]
               map_smul' := fun a q => by
                 ext n
                 change (e_poly (a • q)) ⊗ₜ[R] n = a • ((e_poly q) ⊗ₜ[R] n)
                 rw [Algebra.smul_def, map_mul]
                 change (Polynomial.map e1.toRingHom (Polynomial.C a) * e_poly q) ⊗ₜ[R] n =
                   a • ((e_poly q) ⊗ₜ[R] n)
                 rw [Polynomial.map_C]
                 change (Polynomial.C (e1 a) * e_poly q) ⊗ₜ[R] n = a • ((e_poly q) ⊗ₜ[R] n)
                 rw [← Polynomial.algebraMap_eq, ← Algebra.smul_def,
                   show (e1 a • e_poly q) = a • e_poly q from
                     (algebraMap_smul R a (e_poly q)).symm]
                 rfl } : Polynomial A →ₗ[A] (N →ₗ[A] Polynomial R ⊗[R] N))) z
        left_inv := fun z => by
          induction z using TensorProduct.inductionOn with
          | tmul p n => simp
          | add x y hx hy => simp only [map_add, hx, hy]
        right_inv := fun z => by
          induction z using TensorProduct.inductionOn with
          | tmul q n => simp
          | add x y hx hy => simp only [map_add, hx, hy]
        map_add' := fun _ _ => map_add _ _ _
        map_smul' := fun p z => by
          simp only [RingHom.id_apply]
          induction z using TensorProduct.inductionOn with
          | tmul q n =>
            simp only [TensorProduct.smul_tmul', TensorProduct.lift.tmul, LinearMap.coe_mk,
              AddHom.coe_mk]
            change (e_poly.symm (p * q)) ⊗ₜ[A] n = p • ((e_poly.symm q) ⊗ₜ[A] n)
            rw [map_mul, show e_poly.symm p = algebraMap (Polynomial R) (Polynomial A) p from by
              apply e_poly.injective; simp [h_alg]]
            rfl
          | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
    exact ⟨N, inferInstance, inferInstance, ⟨eM.trans ((e.restrictScalars (Polynomial R)).trans eN_symm.symm)⟩⟩

end Patching

end QuillenPatching
