module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Lovelock's theorem (Bianchi-identity form)

Abstract algebraic setting: `A` is the algebra of scalar functions on a manifold, `T` the
module of symmetric `(0,2)`-tensor fields, `Ω` the module of `1`-forms, `d : A → Ω` the
exterior derivative (a derivation), and `div : T → Ω` the divergence. A `BianchiData`
consists of the metric `g`, the Ricci tensor `Ric`, the scalar curvature `R` and the two
facts

* metric compatibility: `div (f • g) = d f` for every function `f`;
* the contracted second Bianchi identity: `2 • div Ric = d R`.

We prove that the Einstein tensor `G = Ric - (1/2) R g` is divergence free, that so is
`a G + Λ g` for constants `a`, `Λ`, and that for non-constant scalar curvature
(`d R ≠ 0`) the tensor `E = a Ric + b R g + Λ g` is divergence free if and only if
`b = -a/2`, i.e. if and only if `E = a G + Λ g`.
-/

@[expose] public section

namespace LovelockTheorem

variable {A T Ω : Type*} [CommRing A] [Algebra ℝ A]
  [AddCommGroup T] [Module A T] [Module ℝ T] [IsScalarTower ℝ A T]
  [AddCommGroup Ω] [Module A Ω] [Module ℝ Ω] [IsScalarTower ℝ A Ω]

/-- Geometric input: metric, Ricci tensor, scalar curvature, divergence, `d`, and the
metric compatibility and contracted second Bianchi identities. -/
structure BianchiData (A T Ω : Type*) [CommRing A] [Algebra ℝ A]
    [AddCommGroup T] [Module A T] [Module ℝ T] [IsScalarTower ℝ A T]
    [AddCommGroup Ω] [Module A Ω] [Module ℝ Ω] [IsScalarTower ℝ A Ω] where
  d : Derivation ℝ A Ω
  div : T →ₗ[ℝ] Ω
  g : T
  Ric : T
  R : A
  metric_compat : ∀ f : A, div (f • g) = d f
  bianchi : (2 : ℝ) • div Ric = d R

namespace BianchiData

variable (D : BianchiData A T Ω)

/-- The Einstein tensor `G = Ric - (1/2) R g`. -/
noncomputable def einstein : T := D.Ric - (1 / 2 : ℝ) • (D.R • D.g)

/-- The general candidate `E = a Ric + b R g + Λ g` with constant coefficients. -/
noncomputable def candidate (a b Λ : ℝ) : T := a • D.Ric + b • (D.R • D.g) + Λ • D.g

lemma div_g : D.div D.g = 0 := by
  have h := D.metric_compat 1
  simpa using h

lemma div_Rg : D.div (D.R • D.g) = D.d D.R := D.metric_compat D.R

lemma div_Ric : D.div D.Ric = (1 / 2 : ℝ) • D.d D.R := by
  rw [← D.bianchi, smul_smul]
  norm_num

/-- Divergence of the general candidate: `div E = (a/2 + b) • dR`. -/
lemma div_candidate (a b Λ : ℝ) :
    D.div (D.candidate a b Λ) = (a / 2 + b) • D.d D.R := by
  unfold candidate
  rw [map_add, map_add, D.div.map_smul a D.Ric, D.div.map_smul b (D.R • D.g),
    D.div.map_smul Λ D.g, D.div_Ric, D.div_Rg, D.div_g, smul_smul, smul_zero, add_zero, add_smul]
  simp [div_eq_mul_inv]

/-- The Einstein tensor is divergence free (contracted Bianchi identity). -/
theorem div_einstein : D.div D.einstein = 0 := by
  unfold einstein
  rw [map_sub, D.div.map_smul (1 / 2 : ℝ) (D.R • D.g), D.div_Ric, D.div_Rg]
  exact sub_self _

/-- `a G + Λ g` is divergence free. -/
theorem div_einstein_cosmological (a Λ : ℝ) :
    D.div (a • D.einstein + Λ • D.g) = 0 := by
  rw [map_add, D.div.map_smul a D.einstein, D.div.map_smul Λ D.g, D.div_einstein, D.div_g]
  simp

lemma candidate_eq_einstein (a Λ : ℝ) :
    D.candidate a (-a / 2) Λ = a • D.einstein + Λ • D.g := by
  unfold candidate einstein
  rw [smul_sub, smul_smul]
  have : a * (1 / 2 : ℝ) = a / 2 := by ring
  rw [this]
  have h2 : (-a / 2 : ℝ) = -(a / 2) := by ring
  rw [h2, neg_smul, sub_eq_add_neg]

/-- **Lovelock's theorem (divergence-free form)**: when the scalar curvature is not constant,
`E = a Ric + b R g + Λ g` is divergence free if and only if `b = -a/2`. -/
theorem div_candidate_eq_zero_iff (hR : D.d D.R ≠ 0) (a b Λ : ℝ) :
    D.div (D.candidate a b Λ) = 0 ↔ b = -a / 2 := by
  rw [D.div_candidate]
  constructor
  · intro h
    by_contra hb
    have hc : a / 2 + b ≠ 0 := fun h' => hb (by linarith)
    apply hR
    calc D.d D.R = (a / 2 + b)⁻¹ • (a / 2 + b) • D.d D.R := (inv_smul_smul₀ hc _).symm
      _ = 0 := by rw [h, smul_zero]
  · intro h
    have : a / 2 + b = 0 := by linarith
    rw [this, zero_smul]

/-- **Lovelock's theorem**: for non-constant scalar curvature, `E = a Ric + b R g + Λ g` is
divergence free if and only if `E = a G + Λ g` with `G` the Einstein tensor. -/
theorem lovelock (hR : D.d D.R ≠ 0) (a b Λ : ℝ) :
    D.div (D.candidate a b Λ) = 0 ↔ D.candidate a b Λ = a • D.einstein + Λ • D.g := by
  constructor
  · intro h
    have hb := (D.div_candidate_eq_zero_iff hR a b Λ).mp h
    rw [hb]
    exact D.candidate_eq_einstein a Λ
  · intro h
    rw [h]
    exact D.div_einstein_cosmological a Λ

/-- With constant scalar curvature every coefficient choice is divergence free. -/
theorem div_candidate_of_const (hR : D.d D.R = 0) (a b Λ : ℝ) :
    D.div (D.candidate a b Λ) = 0 := by
  rw [D.div_candidate, hR, smul_zero]

end BianchiData

end LovelockTheorem

end
