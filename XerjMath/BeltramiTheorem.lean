/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace

/-!
# Beltrami's Theorem (Projective Flatness and Constant Sectional Curvature)

This file formalizes Beltrami's theorem in Riemannian geometry:
1. **Pointwise characterization (`beltrami_pointwise`)**: On a finite-dimensional real inner
   product space `E` of dimension `n ≥ 2`, an algebraic curvature tensor `R` has vanishing Weyl
   projective curvature tensor `W(X, Y)Z = R(X, Y)Z - (1 / (n - 1)) (Ric(Y, Z) X - Ric(X, Z) Y)`
   if and only if `R` has constant sectional curvature at that point, i.e.,
   `R(X, Y)Z = K (⟨Y, Z⟩ X - ⟨X, Z⟩ Y)` for some `K : ℝ`.
2. **Global Beltrami theorem (`beltrami_theorem`)**: In dimension `n ≥ 3`, if a differentiable
   field of algebraic curvature tensors `R` satisfies the second Bianchi identity with respect to
   a metric-compatible connection `Γ`, then `W = 0` everywhere if and only if `R` has globally
   constant sectional curvature `K : ℝ` (via Schur's lemma).
-/

public section

namespace BeltramiTheorem

open scoped RealInnerProductSpace

section Algebraic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An algebraic curvature tensor on a real inner product space `E`: skew-symmetric in the first
two arguments, skew-symmetric with respect to the inner product in the last two arguments, and
satisfying the first Bianchi identity. -/
structure IsAlgebraicCurvatureTensor (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop where
  skew_fst : ∀ X Y Z : E, R X Y Z = - R Y X Z
  skew_snd : ∀ X Y Z W : E, ⟪R X Y Z, W⟫ = - ⟪R X Y W, Z⟫
  bianchi_fst : ∀ X Y Z : E, R X Y Z + R Y Z X + R Z X Y = 0

omit [FiniteDimensional ℝ E] in
lemma IsAlgebraicCurvatureTensor.inner_self_eq_zero {R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hR : IsAlgebraicCurvatureTensor R) (X Y Z : E) : ⟪R X Y Z, Z⟫ = 0 := by
  have h := hR.skew_snd X Y Z Z
  linarith

/-- Endomorphism `U ↦ R U Y Z` used to define the Ricci tensor as a trace. -/
def ricciEndo (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (Y Z : E) : E →ₗ[ℝ] E where
  toFun U := R U Y Z
  map_add' U₁ U₂ := by simp
  map_smul' c U := by simp

/-- The Ricci tensor `Ric(Y, Z) = tr(U ↦ R(U, Y)Z)`. -/
noncomputable def ricci (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (Y Z : E) : ℝ :=
  LinearMap.trace ℝ E (ricciEndo R Y Z)

omit [FiniteDimensional ℝ E] in
lemma ricci_add_left (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (Y₁ Y₂ Z : E) :
    ricci R (Y₁ + Y₂) Z = ricci R Y₁ Z + ricci R Y₂ Z := by
  have h : ricciEndo R (Y₁ + Y₂) Z = ricciEndo R Y₁ Z + ricciEndo R Y₂ Z := by
    ext U; simp [ricciEndo]
  simp [ricci, h]

omit [FiniteDimensional ℝ E] in
lemma ricci_smul_left (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (c : ℝ) (Y Z : E) :
    ricci R (c • Y) Z = c * ricci R Y Z := by
  have h : ricciEndo R (c • Y) Z = c • ricciEndo R Y Z := by
    ext U; simp [ricciEndo]
  simp [ricci, h]

omit [FiniteDimensional ℝ E] in
lemma ricci_add_right (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (Y Z₁ Z₂ : E) :
    ricci R Y (Z₁ + Z₂) = ricci R Y Z₁ + ricci R Y Z₂ := by
  have h : ricciEndo R Y (Z₁ + Z₂) = ricciEndo R Y Z₁ + ricciEndo R Y Z₂ := by
    ext U; simp [ricciEndo]
  simp [ricci, h]

omit [FiniteDimensional ℝ E] in
lemma ricci_smul_right (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (c : ℝ) (Y Z : E) :
    ricci R Y (c • Z) = c * ricci R Y Z := by
  have h : ricciEndo R Y (c • Z) = c • ricciEndo R Y Z := by
    ext U; simp [ricciEndo]
  simp [ricci, h]

omit [FiniteDimensional ℝ E] in
lemma ricci_eq_sum_orthonormalBasis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (Y Z : E) :
    ricci R Y Z = ∑ i : Fin n, ⟪b i, R (b i) Y Z⟫ := by
  rw [ricci, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, ricciEndo,
    LinearMap.coe_mk, AddHom.coe_mk, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

/-- The Weyl projective curvature tensor of `R` on an `n`-dimensional space `E`:
`W(X, Y)Z = R(X, Y)Z - (1 / (n - 1)) • (Ric(Y, Z) • X - Ric(X, Z) • Y)`. -/
noncomputable def weylProjective (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (X Y Z : E) : E :=
  R X Y Z - (1 / ((Module.finrank ℝ E : ℝ) - 1)) • (ricci R Y Z • X - ricci R X Z • Y)

/-- `R` has constant sectional curvature `K : ℝ` if `R(X, Y)Z = K (⟨Y, Z⟩ X - ⟨X, Z⟩ Y)`. -/
def HasConstantSectionalCurvature (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (K : ℝ) : Prop :=
  ∀ X Y Z : E, R X Y Z = K • (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y)

lemma ricci_constCurvature {R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {K : ℝ}
    (hR : HasConstantSectionalCurvature R K) (Y Z : E) :
    ricci R Y Z = K * ((Module.finrank ℝ E : ℝ) - 1) * ⟪Y, Z⟫ := by
  let b := stdOrthonormalBasis ℝ E
  let n := Module.finrank ℝ E
  have h1 : ricci R Y Z = ∑ i : Fin n, ⟪b i, R (b i) Y Z⟫ :=
    ricci_eq_sum_orthonormalBasis b R Y Z
  rw [h1]
  have hsum : (∑ i : Fin n, ⟪b i, R (b i) Y Z⟫) =
      ∑ i : Fin n, K * (⟪Y, Z⟫ * ⟪b i, b i⟫ - ⟪b i, Z⟫ * ⟪b i, Y⟫) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hR (b i) Y Z, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right]
  rw [hsum, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hnorm : (∑ i : Fin n, ⟪Y, Z⟫ * ⟪b i, b i⟫) = (n : ℝ) * ⟪Y, Z⟫ := by
    have hbb : ∀ i : Fin n, ⟪b i, b i⟫ = 1 := fun i => by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    simp_rw [hbb, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hparseval : (∑ i : Fin n, ⟪b i, Z⟫ * ⟪b i, Y⟫) = ⟪Y, Z⟫ := by
    have hp := b.sum_inner_mul_inner Y Z
    simpa [mul_comm, real_inner_comm] using hp
  rw [hnorm, hparseval]
  ring

lemma weylProjective_eq_zero_of_constCurvature {R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {K : ℝ}
    (hn : 2 ≤ Module.finrank ℝ E) (hR : HasConstantSectionalCurvature R K) :
    ∀ X Y Z : E, weylProjective R X Y Z = 0 := by
  intro X Y Z
  have hne : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
    linarith
  rw [weylProjective, hR X Y Z, ricci_constCurvature hR Y Z, ricci_constCurvature hR X Z]
  have hsub :
      (1 / ((Module.finrank ℝ E : ℝ) - 1)) •
        ((K * ((Module.finrank ℝ E : ℝ) - 1) * ⟪Y, Z⟫) • X -
          (K * ((Module.finrank ℝ E : ℝ) - 1) * ⟪X, Z⟫) • Y) =
      K • (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y) := by
    rw [smul_sub, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
    congr 1
    · congr 1; field_simp [hne]
    · congr 1; field_simp [hne]
  rw [hsub, sub_self]

/-- **Pointwise Beltrami Theorem**: On a finite-dimensional real inner product space `E` of
dimension `n ≥ 2`, an algebraic curvature tensor `R` has vanishing Weyl projective curvature
tensor if and only if `R` has constant sectional curvature. -/
theorem beltrami_pointwise {R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hn : 2 ≤ Module.finrank ℝ E) (hR : IsAlgebraicCurvatureTensor R) :
    (∀ X Y Z : E, weylProjective R X Y Z = 0) ↔ ∃ K : ℝ, HasConstantSectionalCurvature R K := by
  constructor
  · intro hW
    have hne : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
      linarith
    have hR_eq : ∀ X Y Z : E,
        R X Y Z = (1 / ((Module.finrank ℝ E : ℝ) - 1)) • (ricci R Y Z • X - ricci R X Z • Y) := by
      intro X Y Z
      have := hW X Y Z
      rw [weylProjective, sub_eq_zero] at this
      exact this
    have h_inner_eq : ∀ X Y Z : E, ricci R Y Z * ⟪X, Z⟫ = ricci R X Z * ⟪Y, Z⟫ := by
      intro X Y Z
      have h0 : ⟪R X Y Z, Z⟫ = 0 := hR.inner_self_eq_zero X Y Z
      rw [hR_eq X Y Z, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left] at h0
      have h1 : ricci R Y Z * ⟪X, Z⟫ - ricci R X Z * ⟪Y, Z⟫ = 0 := by
        have hpos : (1 / ((Module.finrank ℝ E : ℝ) - 1)) ≠ 0 := div_ne_zero one_ne_zero hne
        exact (mul_eq_zero.mp h0).resolve_left hpos
      linarith
    let b := stdOrthonormalBasis ℝ E
    let n := Module.finrank ℝ E
    have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
    let i0 : Fin n := ⟨0, hn_pos⟩
    have h_self : ∀ i : Fin n, ⟪b i, b i⟫ = 1 := fun i => by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    have h_orth_b : ∀ {i j : Fin n}, i ≠ j → ⟪b i, b j⟫ = 0 := fun hij => b.orthonormal.2 hij
    have h_off : ∀ i j : Fin n, i ≠ j → ricci R (b j) (b i) = 0 := by
      intro i j hij
      have h1 := h_inner_eq (b i) (b j) (b i)
      have hii : ⟪b i, b i⟫ = 1 := h_self i
      have hji : ⟪b j, b i⟫ = 0 := h_orth_b (Ne.symm hij)
      rw [hii, hji] at h1
      linarith
    have h_on_eq : ∀ i j : Fin n, ricci R (b i) (b i) = ricci R (b j) (b j) := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · have h1 := h_inner_eq (b i + b j) (b i - b j) (b i + b j)
        have hii : ⟪b i, b i⟫ = 1 := h_self i
        have hjj : ⟪b j, b j⟫ = 1 := h_self j
        have hij0 : ⟪b i, b j⟫ = 0 := h_orth_b hij
        have hji0 : ⟪b j, b i⟫ = 0 := h_orth_b (Ne.symm hij)
        have h_orth : ⟪b i - b j, b i + b j⟫ = 0 := by
          rw [inner_sub_left, inner_add_right, inner_add_right, hii, hij0, hji0, hjj]
          ring
        have h_norm : ⟪b i + b j, b i + b j⟫ = 2 := by
          rw [inner_add_left, inner_add_right, inner_add_right, hii, hij0, hji0, hjj]
          ring
        rw [h_orth, h_norm, mul_zero] at h1
        have h_zero : ricci R (b i - b j) (b i + b j) = 0 := by linarith
        have h_exp : ricci R (b i - b j) (b i + b j) =
            ricci R (b i) (b i) + ricci R (b i) (b j) - ricci R (b j) (b i) - ricci R (b j) (b j) := by
          rw [sub_eq_add_neg, ricci_add_left, ← neg_one_smul ℝ (b j), ricci_smul_left,
            ricci_add_right, ricci_add_right]
          ring
        rw [h_exp, h_off j i (Ne.symm hij), h_off i j hij] at h_zero
        linarith
    let c : ℝ := ricci R (b i0) (b i0)
    have h_ricci_basis : ∀ i j : Fin n, ricci R (b i) (b j) = c * ⟪b i, b j⟫ := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [h_self i, mul_one]
        exact h_on_eq i i0
      · rw [h_orth_b hij, mul_zero]
        exact h_off j i (Ne.symm hij)
    have h_ricci_all : ∀ Y Z : E, ricci R Y Z = c * ⟪Y, Z⟫ := by
      intro Y Z
      have hY : Y = ∑ i : Fin n, ⟪b i, Y⟫ • b i := (b.sum_repr' Y).symm
      have hZ : Z = ∑ j : Fin n, ⟪b j, Z⟫ • b j := (b.sum_repr' Z).symm
      conv_lhs => rw [hY, hZ]
      have h_lin_Y : ∀ (s : Finset (Fin n)) (Z' : E),
          ricci R (∑ i ∈ s, ⟪b i, Y⟫ • b i) Z' = ∑ i ∈ s, ⟪b i, Y⟫ * ricci R (b i) Z' := by
        intro s Z'
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have : (0 : E) = (0 : ℝ) • (0 : E) := by simp
          rw [this, ricci_smul_left, zero_mul]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ricci_add_left, ricci_smul_left, ih]
      have h_lin_Z : ∀ (i : Fin n) (s : Finset (Fin n)),
          ricci R (b i) (∑ j ∈ s, ⟪b j, Z⟫ • b j) = ∑ j ∈ s, ⟪b j, Z⟫ * ricci R (b i) (b j) := by
        intro i s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have : (0 : E) = (0 : ℝ) • (0 : E) := by simp
          rw [this, ricci_smul_right, zero_mul]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ricci_add_right, ricci_smul_right, ih]
      rw [h_lin_Y]
      simp_rw [h_lin_Z, h_ricci_basis]
      have h_inn_Y : ∀ (s : Finset (Fin n)),
          ⟪∑ i ∈ s, ⟪b i, Y⟫ • b i, ∑ j : Fin n, ⟪b j, Z⟫ • b j⟫ =
            ∑ i ∈ s, ⟪b i, Y⟫ * ∑ j : Fin n, ⟪b j, Z⟫ * ⟪b i, b j⟫ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, inner_add_left, real_inner_smul_left, ih]
          congr 1
          rw [inner_sum]
          simp_rw [real_inner_smul_right]
      conv_rhs => rw [hY, hZ, h_inn_Y]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    refine ⟨c / ((Module.finrank ℝ E : ℝ) - 1), fun X Y Z => ?_⟩
    rw [hR_eq X Y Z, h_ricci_all Y Z, h_ricci_all X Z]
    rw [smul_sub, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  · rintro ⟨K, hK⟩
    exact weylProjective_eq_zero_of_constCurvature hn hK

end Algebraic

section Global

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A connection `Γ : E → E →ₗ[ℝ] E →ₗ[ℝ] E` is metric-compatible if
`⟪Γ x U X, Y⟫ + ⟪X, Γ x U Y⟫ = 0` for all `x, U, X, Y : E`. -/
def IsMetricConnection (Γ : E → E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop :=
  ∀ x U X Y : E, ⟪Γ x U X, Y⟫ + ⟪X, Γ x U Y⟫ = 0

/-- Covariant derivative `(∇_U R)(X, Y)Z` of a tensor field `R : E → (E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)`
with respect to a connection `Γ`. -/
noncomputable def covDerivCurvature (Γ : E → E →ₗ[ℝ] E →ₗ[ℝ] E)
    (R : E → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x U X Y Z : E) : E :=
  fderiv ℝ (fun y => R y X Y Z) x U + Γ x U (R x X Y Z) -
    R x (Γ x U X) Y Z - R x X (Γ x U Y) Z - R x X Y (Γ x U Z)

/-- Second Bianchi identity for `R` with respect to `Γ`. -/
def SatisfiesSecondBianchi (Γ : E → E →ₗ[ℝ] E →ₗ[ℝ] E)
    (R : E → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop :=
  ∀ x U X Y Z : E,
    covDerivCurvature Γ R x U X Y Z +
      covDerivCurvature Γ R x X Y U Z +
      covDerivCurvature Γ R x Y U X Z = 0

/-- The constant-curvature algebraic tensor `X, Y, Z ↦ ⟪Y, Z⟫ X - ⟪X, Z⟫ Y`. -/
@[expose] def unitCurvatureTensor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E where
  toFun X :=
    { toFun := fun Y =>
        { toFun := fun Z => ⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y
          map_add' := fun Z₁ Z₂ => by
            simp only [inner_add_right, add_smul]
            abel
          map_smul' := fun c Z => by
            simp only [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul] }
      map_add' := fun Y₁ Y₂ => by
        ext Z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, add_smul, LinearMap.add_apply,
          smul_add]
        abel
      map_smul' := fun c Y => by
        ext Z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_left, RingHom.id_apply,
          LinearMap.smul_apply, smul_sub, smul_smul, mul_comm] }
  map_add' X₁ X₂ := by
    ext Y Z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, LinearMap.add_apply, smul_add,
      add_smul]
    abel
  map_smul' c X := by
    ext Y Z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_left, RingHom.id_apply,
      LinearMap.smul_apply, smul_sub, smul_smul, mul_comm]

omit [FiniteDimensional ℝ E] in
lemma unitCurvatureTensor_apply (X Y Z : E) :
    unitCurvatureTensor E X Y Z = ⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y := rfl

omit [FiniteDimensional ℝ E] in
lemma hasConstantSectionalCurvature_iff_eq_smul {R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {K : ℝ} :
    HasConstantSectionalCurvature R K ↔ R = K • unitCurvatureTensor E := by
  constructor
  · intro h
    ext X Y Z
    exact h X Y Z
  · intro h X Y Z
    rw [h]
    rfl

omit [FiniteDimensional ℝ E] in
lemma covDerivCurvature_smul_unit {Γ : E → E →ₗ[ℝ] E →ₗ[ℝ] E} (hΓ : IsMetricConnection Γ)
    {K : E → ℝ} (hK : Differentiable ℝ K) (x U X Y Z : E) :
    covDerivCurvature Γ (fun y => K y • unitCurvatureTensor E) x U X Y Z =
      (fderiv ℝ K x U) • (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y) := by
  have hf : HasFDerivAt (fun y => K y • (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y))
      ((fderiv ℝ K x).smulRight (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y)) x :=
    (hK x).hasFDerivAt.smul_const (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y)
  have hf_eq : (fun y => (K y • unitCurvatureTensor E) X Y Z) =
      fun y => K y • (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y) := rfl
  rw [covDerivCurvature, hf_eq, hf.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, LinearMap.smul_apply, unitCurvatureTensor_apply,
    map_sub, map_smul]
  have h1 : ⟪Γ x U X, Z⟫ = - ⟪X, Γ x U Z⟫ := by linarith [hΓ x U X Z]
  have h2 : ⟪Γ x U Y, Z⟫ = - ⟪Y, Γ x U Z⟫ := by linarith [hΓ x U Y Z]
  rw [h1, h2]
  module

/-- **Global Beltrami Theorem (with Schur's Lemma)**: On a real inner product space `E` of
dimension `n ≥ 3`, let `R` be a differentiable field of algebraic curvature tensors satisfying
the second Bianchi identity for a metric-compatible connection `Γ`. Then `R` has vanishing Weyl
projective curvature tensor everywhere if and only if `R` has globally constant sectional
curvature `K : ℝ`. -/
theorem beltrami_theorem (hn : 3 ≤ Module.finrank ℝ E)
    {Γ : E → E →ₗ[ℝ] E →ₗ[ℝ] E} (hΓ : IsMetricConnection Γ)
    {R : E → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hR_diff : ∀ X Y Z : E, Differentiable ℝ (fun x => R x X Y Z))
    (hR_alg : ∀ x : E, IsAlgebraicCurvatureTensor (R x))
    (hR_bianchi : SatisfiesSecondBianchi Γ R) :
    (∀ x X Y Z : E, weylProjective (R x) X Y Z = 0) ↔
      ∃ K : ℝ, ∀ x : E, HasConstantSectionalCurvature (R x) K := by
  have hn2 : 2 ≤ Module.finrank ℝ E := le_trans (by norm_num) hn
  constructor
  · intro hW
    let b := stdOrthonormalBasis ℝ E
    have h_self : ∀ i, ⟪b i, b i⟫ = 1 := fun i => by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    have h_orth_b : ∀ {i j}, i ≠ j → ⟪b i, b j⟫ = 0 := fun hij => b.orthonormal.2 hij
    let n := Module.finrank ℝ E
    have hne : (n : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    let i0 : Fin n := ⟨0, lt_of_lt_of_le (by norm_num) hn⟩
    let K : E → ℝ := fun x => ricci (R x) (b i0) (b i0) / ((n : ℝ) - 1)
    have hR_eq : ∀ x : E, R x = K x • unitCurvatureTensor E := by
      intro x
      obtain ⟨k, hk⟩ := (beltrami_pointwise hn2 (hR_alg x)).mp (hW x)
      have hric : ricci (R x) (b i0) (b i0) = k * ((n : ℝ) - 1) * ⟪b i0, b i0⟫ :=
        ricci_constCurvature hk (b i0) (b i0)
      rw [h_self i0, mul_one] at hric
      have hk_eq : K x = k := by
        simp only [K, hric]
        field_simp [hne]
      rw [hk_eq]
      exact hasConstantSectionalCurvature_iff_eq_smul.mp hk
    have hK_diff : Differentiable ℝ K := by
      have h_ric_diff : Differentiable ℝ (fun x => ricci (R x) (b i0) (b i0)) := by
        have h_sum : (fun x => ricci (R x) (b i0) (b i0)) =
            fun x => ∑ i : Fin n, ⟪b i, R x (b i) (b i0) (b i0)⟫ := by
          ext x
          exact ricci_eq_sum_orthonormalBasis b (R x) (b i0) (b i0)
        rw [h_sum]
        refine Differentiable.fun_sum fun i _ => ?_
        exact (innerSL ℝ (b i)).differentiable.comp (hR_diff (b i) (b i0) (b i0))
      have hK_eq : K = fun x => ricci (R x) (b i0) (b i0) * ((n : ℝ) - 1)⁻¹ := by
        ext x; simp [K, div_eq_mul_inv]
      rw [hK_eq]
      exact h_ric_diff.mul_const (((n : ℝ) - 1)⁻¹)
    have hR_fun_eq : R = fun y => K y • unitCurvatureTensor E := funext hR_eq
    have h_fderiv_zero : ∀ x : E, fderiv ℝ K x = 0 := by
      intro x
      ext U
      have h_orth_pair : ∃ X Y : E, ⟪U, X⟫ = 0 ∧ ⟪U, Y⟫ = 0 ∧ ⟪X, Y⟫ = 0 ∧
          ⟪X, X⟫ = 1 ∧ ⟪Y, Y⟫ = 1 := by
        let j0 : Fin n := ⟨0, lt_of_lt_of_le (by norm_num) hn⟩
        let j1 : Fin n := ⟨1, lt_of_lt_of_le (by norm_num) hn⟩
        let j2 : Fin n := ⟨2, lt_of_lt_of_le (by norm_num) hn⟩
        have h01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
        have h02 : j0 ≠ j2 := by simp [j0, j2, Fin.ext_iff]
        have h12 : j1 ≠ j2 := by simp [j1, j2, Fin.ext_iff]
        let u0 := ⟪b j0, U⟫
        let u1 := ⟪b j1, U⟫
        let u2 := ⟪b j2, U⟫
        by_cases h_u01 : u0 = 0 ∧ u1 = 0
        · refine ⟨b j0, b j1, ?_, ?_, ?_, h_self j0, h_self j1⟩
          · rw [real_inner_comm]; exact h_u01.1
          · rw [real_inner_comm]; exact h_u01.2
          · exact h_orth_b h01
        · have hnorm_w1 : u0 ^ 2 + u1 ^ 2 > 0 := by
            rcases not_and_or.mp h_u01 with h | h
            · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
            · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
          let r1 := Real.sqrt (u0 ^ 2 + u1 ^ 2)
          let X := (1 / r1) • (u1 • b j0 - u0 • b j1)
          let w2 := (u0 * u2) • b j0 + (u1 * u2) • b j1 - (u0 ^ 2 + u1 ^ 2) • b j2
          have hw2_norm : ⟪w2, w2⟫ = (u0 ^ 2 + u1 ^ 2) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) := by
            have h00 := h_self j0
            have h11 := h_self j1
            have h22 := h_self j2
            have h01_0 := h_orth_b h01
            have h10_0 := h_orth_b (Ne.symm h01)
            have h02_0 := h_orth_b h02
            have h20_0 := h_orth_b (Ne.symm h02)
            have h12_0 := h_orth_b h12
            have h21_0 := h_orth_b (Ne.symm h12)
            simp only [w2, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
              real_inner_smul_left, real_inner_smul_right, h00, h11, h22, h01_0, h10_0,
              h02_0, h20_0, h12_0, h21_0]
            ring
          have hw2_pos : 0 < ⟪w2, w2⟫ := by
            rw [hw2_norm]
            exact mul_pos hnorm_w1 (add_pos_of_pos_of_nonneg hnorm_w1 (sq_nonneg _))
          let r2 := Real.sqrt ⟪w2, w2⟫
          let Y := (1 / r2) • w2
          refine ⟨X, Y, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [X, real_inner_smul_right, inner_sub_right,
              show ⟪U, b j0⟫ = u0 from real_inner_comm _ _,
              show ⟪U, b j1⟫ = u1 from real_inner_comm _ _]
            ring
          · simp only [Y, w2, real_inner_smul_right, inner_sub_right, inner_add_right,
              show ⟪U, b j0⟫ = u0 from real_inner_comm _ _,
              show ⟪U, b j1⟫ = u1 from real_inner_comm _ _,
              show ⟪U, b j2⟫ = u2 from real_inner_comm _ _]
            ring
          · have h00 := h_self j0
            have h11 := h_self j1
            have h01_0 := h_orth_b h01
            have h10_0 := h_orth_b (Ne.symm h01)
            have h02_0 := h_orth_b h02
            have h12_0 := h_orth_b h12
            simp only [X, Y, w2, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
              inner_sub_right, inner_add_right, h00, h11, h01_0, h10_0, h02_0, h12_0]
            ring
          · have h00 := h_self j0
            have h11 := h_self j1
            have h01_0 := h_orth_b h01
            have h10_0 := h_orth_b (Ne.symm h01)
            have hr1_sq : r1 ^ 2 = u0 ^ 2 + u1 ^ 2 := Real.sq_sqrt hnorm_w1.le
            simp only [X, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
              inner_sub_right, h00, h11, h01_0, h10_0]
            have h_alg : 1 / r1 * (u1 * (1 / r1 * (u1 * 1 - u0 * 0)) - u0 * (1 / r1 * (u1 * 0 - u0 * 1))) =
                (u0 ^ 2 + u1 ^ 2) / r1 ^ 2 := by ring
            rw [h_alg, hr1_sq, div_self hnorm_w1.ne']
          · have hr2_sq : r2 ^ 2 = ⟪w2, w2⟫ := Real.sq_sqrt hw2_pos.le
            simp only [Y, real_inner_smul_left, real_inner_smul_right]
            have h_alg : (1 / r2) * ((1 / r2) * ⟪w2, w2⟫) = ⟪w2, w2⟫ / r2 ^ 2 := by ring
            rw [h_alg, hr2_sq, div_self hw2_pos.ne']
      obtain ⟨X, Y, hUX, hUY, hXY, hXX, hYY⟩ := h_orth_pair
      have hbi := hR_bianchi x U X Y Y
      rw [hR_fun_eq] at hbi
      simp only [covDerivCurvature_smul_unit hΓ hK_diff] at hbi
      rw [hYY, hXY, hUY] at hbi
      have h_inner_bi := congrArg (fun v => ⟪v, X⟫) hbi
      simp only [inner_zero_left, inner_add_left, real_inner_smul_left, inner_sub_left,
        hXX, show ⟪Y, X⟫ = 0 from by rw [real_inner_comm]; exact hXY,
        show ⟪U, X⟫ = 0 from hUX] at h_inner_bi
      change (fderiv ℝ K x) U = 0
      linarith
    have hK_const : ∀ x y : E, K x = K y := fun x y =>
      is_const_of_fderiv_eq_zero hK_diff h_fderiv_zero x y
    refine ⟨K 0, fun x => ?_⟩
    rw [hasConstantSectionalCurvature_iff_eq_smul, ← hK_const x 0]
    exact hR_eq x
  · rintro ⟨K, hK⟩ x X Y Z
    exact weylProjective_eq_zero_of_constCurvature hn2 (hK x) X Y Z

end Global

end BeltramiTheorem
