module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-!
# Furry's Theorem

This file formalizes **Furry's theorem** (Q26877569) for 4×4 complex Dirac gamma matrices
and closed fermion loops in QED.

## Main results

- `FurryTheorem.minkowskiEta`: the Minkowski metric `diag(1, -1, -1, -1)` on `Fin 4`.
- `FurryTheorem.IsDiracAlgebra`: predicate that `γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ`
  satisfies `{γ μ, γ ν} = 2 * η μ ν • 1`.
- `FurryTheorem.gamma5`: the chiral matrix `i γ⁰ γ¹ γ² γ³`, shown to anticommute with every `γ μ`
  and satisfy `(γ⁵)² = 1`.
- `FurryTheorem.trace_odd_gamma_eq_zero`: the trace of any product of an odd number of Dirac
  gamma matrices vanishes.
- `FurryTheorem.IsChargeConj`: predicate that an invertible matrix `C` satisfies
  `C * γ μ * C⁻¹ = -(γ μ)ᵀ`.
- `FurryTheorem.furry_fermion_loop`: for any odd number `2m + 1` of vertices, the sum of the
  two opposite-orientation closed fermion loop traces vanishes:
  `Tr(∏ (γ_{μ_k} S(p_k))) + Tr(∏_{rev} (S(-p_k) γ_{μ_k})) = 0`, for both general
  `C`-covariant propagators `S` and explicit Feynman propagators `(p̸ + m I)⁻¹` and
  polynomials in `p̸`.
-/

namespace FurryTheorem

open Matrix

public section

/-- The Minkowski metric `η = diag(1, -1, -1, -1)` on `Fin 4`. -/
def minkowskiEta (μ ν : Fin 4) : ℂ :=
  if μ = ν then (if μ = 0 then 1 else -1) else 0

/-- A family `γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ` satisfies the Dirac Clifford algebra if
`γ μ * γ ν + γ ν * γ μ = (2 * minkowskiEta μ ν) • 1` for all `μ, ν : Fin 4`. -/
def IsDiracAlgebra (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ μ ν : Fin 4, γ μ * γ ν + γ ν * γ μ = (2 * minkowskiEta μ ν) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

/-- The chiral matrix `γ⁵ = i γ⁰ γ¹ γ² γ³`. -/
def gamma5 (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Complex.I • (γ 0 * γ 1 * γ 2 * γ 3)

/-- An invertible matrix `C` is a charge-conjugation matrix for `γ` if
`C * γ μ * C⁻¹ = -(γ μ)ᵀ` for all `μ : Fin 4`. -/
def IsChargeConj (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (C : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  IsUnit C ∧ ∀ μ : Fin 4, C * γ μ * C⁻¹ = -(γ μ)ᵀ

/-- Feynman slash notation `p̸ = ∑ μ, p μ • γ μ`. -/
def slash (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ : Fin 4, p μ • γ μ

end

private lemma gamma_sq {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsDiracAlgebra γ)
    (μ : Fin 4) : γ μ * γ μ = minkowskiEta μ μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h := hγ μ μ
  have h2 : (2 : ℂ) • (γ μ * γ μ) = (2 * minkowskiEta μ μ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [two_smul]
    exact h
  have h2' : (2 : ℂ) • (γ μ * γ μ) = (2 : ℂ) • (minkowskiEta μ μ • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [h2, smul_smul]
  exact smul_right_injective (Matrix (Fin 4) (Fin 4) ℂ) (by norm_num : (2 : ℂ) ≠ 0) h2'

private lemma gamma_anticomm {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsDiracAlgebra γ)
    {μ ν : Fin 4} (hne : μ ≠ ν) : γ μ * γ ν = -(γ ν * γ μ) := by
  have h := hγ μ ν
  simp only [minkowskiEta, hne, ↓reduceIte, mul_zero, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- `γ⁵` anticommutes with every Dirac gamma matrix: `γ⁵ * γ μ = -γ μ * γ⁵`. -/
public lemma gamma5_anticomm {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsDiracAlgebra γ)
    (μ : Fin 4) : gamma5 γ * γ μ = -(γ μ * gamma5 γ) := by
  unfold gamma5
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_neg]
  congr 1
  fin_cases μ
  · have h30 := gamma_anticomm hγ (by decide : (3 : Fin 4) ≠ 0)
    have h20 := gamma_anticomm hγ (by decide : (2 : Fin 4) ≠ 0)
    have h10 := gamma_anticomm hγ (by decide : (1 : Fin 4) ≠ 0)
    calc γ 0 * γ 1 * γ 2 * γ 3 * γ 0
        = γ 0 * γ 1 * γ 2 * (γ 3 * γ 0) := by simp only [Matrix.mul_assoc]
      _ = γ 0 * γ 1 * γ 2 * -(γ 0 * γ 3) := by rw [h30]
      _ = -(γ 0 * γ 1 * (γ 2 * γ 0) * γ 3) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(γ 0 * γ 1 * -(γ 0 * γ 2) * γ 3) := by rw [h20]
      _ = γ 0 * (γ 1 * γ 0) * γ 2 * γ 3 := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = γ 0 * -(γ 0 * γ 1) * γ 2 * γ 3 := by rw [h10]
      _ = -(γ 0 * (γ 0 * γ 1 * γ 2 * γ 3)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · have h31 := gamma_anticomm hγ (by decide : (3 : Fin 4) ≠ 1)
    have h21 := gamma_anticomm hγ (by decide : (2 : Fin 4) ≠ 1)
    have h01 := gamma_anticomm hγ (by decide : (0 : Fin 4) ≠ 1)
    calc γ 0 * γ 1 * γ 2 * γ 3 * γ 1
        = γ 0 * γ 1 * γ 2 * (γ 3 * γ 1) := by simp only [Matrix.mul_assoc]
      _ = γ 0 * γ 1 * γ 2 * -(γ 1 * γ 3) := by rw [h31]
      _ = -(γ 0 * γ 1 * (γ 2 * γ 1) * γ 3) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(γ 0 * γ 1 * -(γ 1 * γ 2) * γ 3) := by rw [h21]
      _ = (γ 0 * γ 1) * γ 1 * γ 2 * γ 3 := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -(γ 1 * γ 0) * γ 1 * γ 2 * γ 3 := by rw [h01]
      _ = -(γ 1 * (γ 0 * γ 1 * γ 2 * γ 3)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
  · have h32 := gamma_anticomm hγ (by decide : (3 : Fin 4) ≠ 2)
    have h12 := gamma_anticomm hγ (by decide : (1 : Fin 4) ≠ 2)
    have h02 := gamma_anticomm hγ (by decide : (0 : Fin 4) ≠ 2)
    calc γ 0 * γ 1 * γ 2 * γ 3 * γ 2
        = γ 0 * γ 1 * γ 2 * (γ 3 * γ 2) := by simp only [Matrix.mul_assoc]
      _ = γ 0 * γ 1 * γ 2 * -(γ 2 * γ 3) := by rw [h32]
      _ = -(γ 0 * (γ 1 * γ 2) * γ 2 * γ 3) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(γ 0 * -(γ 2 * γ 1) * γ 2 * γ 3) := by rw [h12]
      _ = (γ 0 * γ 2) * γ 1 * γ 2 * γ 3 := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -(γ 2 * γ 0) * γ 1 * γ 2 * γ 3 := by rw [h02]
      _ = -(γ 2 * (γ 0 * γ 1 * γ 2 * γ 3)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
  · have h23 := gamma_anticomm hγ (by decide : (2 : Fin 4) ≠ 3)
    have h13 := gamma_anticomm hγ (by decide : (1 : Fin 4) ≠ 3)
    have h03 := gamma_anticomm hγ (by decide : (0 : Fin 4) ≠ 3)
    calc γ 0 * γ 1 * γ 2 * γ 3 * γ 3
        = γ 0 * γ 1 * (γ 2 * γ 3) * γ 3 := by simp only [Matrix.mul_assoc]
      _ = γ 0 * γ 1 * -(γ 3 * γ 2) * γ 3 := by rw [h23]
      _ = -(γ 0 * (γ 1 * γ 3) * γ 2 * γ 3) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(γ 0 * -(γ 3 * γ 1) * γ 2 * γ 3) := by rw [h13]
      _ = (γ 0 * γ 3) * γ 1 * γ 2 * γ 3 := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -(γ 3 * γ 0) * γ 1 * γ 2 * γ 3 := by rw [h03]
      _ = -(γ 3 * (γ 0 * γ 1 * γ 2 * γ 3)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]

/-- `(γ⁵)² = I`. -/
public lemma gamma5_sq {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsDiracAlgebra γ) :
    gamma5 γ * gamma5 γ = 1 := by
  have h30 := gamma_anticomm hγ (by decide : (3 : Fin 4) ≠ 0)
  have h20 := gamma_anticomm hγ (by decide : (2 : Fin 4) ≠ 0)
  have h10 := gamma_anticomm hγ (by decide : (1 : Fin 4) ≠ 0)
  have h31 := gamma_anticomm hγ (by decide : (3 : Fin 4) ≠ 1)
  have h21 := gamma_anticomm hγ (by decide : (2 : Fin 4) ≠ 1)
  have h32 := gamma_anticomm hγ (by decide : (3 : Fin 4) ≠ 2)
  have hs0 : γ 0 * γ 0 = 1 := by simpa [minkowskiEta] using gamma_sq hγ 0
  have hs1 : γ 1 * γ 1 = -1 := by simpa [minkowskiEta] using gamma_sq hγ 1
  have hs2 : γ 2 * γ 2 = -1 := by simpa [minkowskiEta] using gamma_sq hγ 2
  have hs3 : γ 3 * γ 3 = -1 := by simpa [minkowskiEta] using gamma_sq hγ 3
  have hprod : (γ 0 * γ 1 * γ 2 * γ 3) * (γ 0 * γ 1 * γ 2 * γ 3) = -1 := by
    calc (γ 0 * γ 1 * γ 2 * γ 3) * (γ 0 * γ 1 * γ 2 * γ 3)
        = γ 0 * γ 1 * γ 2 * (γ 3 * γ 0) * γ 1 * γ 2 * γ 3 := by simp only [Matrix.mul_assoc]
      _ = γ 0 * γ 1 * γ 2 * -(γ 0 * γ 3) * γ 1 * γ 2 * γ 3 := by rw [h30]
      _ = -(γ 0 * γ 1 * (γ 2 * γ 0) * γ 3 * γ 1 * γ 2 * γ 3) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(γ 0 * γ 1 * -(γ 0 * γ 2) * γ 3 * γ 1 * γ 2 * γ 3) := by rw [h20]
      _ = γ 0 * (γ 1 * γ 0) * γ 2 * γ 3 * γ 1 * γ 2 * γ 3 := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = γ 0 * -(γ 0 * γ 1) * γ 2 * γ 3 * γ 1 * γ 2 * γ 3 := by rw [h10]
      _ = -(γ 0 * γ 0) * γ 1 * γ 2 * γ 3 * γ 1 * γ 2 * γ 3 := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(γ 1 * γ 2 * (γ 3 * γ 1) * γ 2 * γ 3) := by rw [hs0]; simp only [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = -(γ 1 * γ 2 * -(γ 1 * γ 3) * γ 2 * γ 3) := by rw [h31]
      _ = γ 1 * (γ 2 * γ 1) * γ 3 * γ 2 * γ 3 := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = γ 1 * -(γ 1 * γ 2) * γ 3 * γ 2 * γ 3 := by rw [h21]
      _ = -(γ 1 * γ 1) * γ 2 * γ 3 * γ 2 * γ 3 := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = γ 2 * (γ 3 * γ 2) * γ 3 := by rw [hs1]; simp only [neg_neg, Matrix.one_mul, Matrix.mul_assoc]
      _ = γ 2 * -(γ 2 * γ 3) * γ 3 := by rw [h32]
      _ = -(γ 2 * γ 2) * (γ 3 * γ 3) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -1 := by rw [hs2, hs3]; simp
  unfold gamma5
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hprod]
  simp [Complex.I_mul_I]

private lemma gamma5_mul_prod {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsDiracAlgebra γ)
    (L : List (Fin 4)) :
    gamma5 γ * (L.map γ).prod = ((-1 : ℂ) ^ L.length) • ((L.map γ).prod * gamma5 γ) := by
  induction L with
  | nil => simp
  | cons μ L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc gamma5 γ * (γ μ * (L.map γ).prod)
        = (gamma5 γ * γ μ) * (L.map γ).prod := by rw [Matrix.mul_assoc]
      _ = -(γ μ * gamma5 γ) * (L.map γ).prod := by rw [gamma5_anticomm hγ μ]
      _ = -(γ μ * (gamma5 γ * (L.map γ).prod)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(γ μ * (((-1 : ℂ) ^ L.length) • ((L.map γ).prod * gamma5 γ))) := by rw [ih]
      _ = ((-1 : ℂ) ^ L.length * (-1)) • (γ μ * (L.map γ).prod * gamma5 γ) := by
          simp only [Matrix.mul_smul, mul_neg, mul_one, Matrix.mul_assoc]
          rw [neg_smul]

/-- **Vanishing of odd gamma traces**: the trace of any product of an odd number of Dirac
gamma matrices is `0`. -/
public theorem trace_odd_gamma_eq_zero {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracAlgebra γ) {L : List (Fin 4)} (hodd : Odd L.length) :
    Matrix.trace (L.map γ).prod = 0 := by
  have h1 : Matrix.trace (gamma5 γ * (L.map γ).prod * gamma5 γ) = Matrix.trace (L.map γ).prod := by
    rw [Matrix.trace_mul_cycle, gamma5_sq hγ, Matrix.one_mul]
  have h2 : Matrix.trace (gamma5 γ * (L.map γ).prod * gamma5 γ) =
      (-1 : ℂ) ^ L.length * Matrix.trace (L.map γ).prod := by
    rw [gamma5_mul_prod hγ L, Matrix.smul_mul, Matrix.mul_assoc, gamma5_sq hγ, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul]
  have hpow : (-1 : ℂ) ^ L.length = -1 := hodd.neg_one_pow
  rw [h1, hpow, neg_one_mul] at h2
  have h2z : (2 : ℂ) * Matrix.trace (L.map γ).prod = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr h2
  exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)

private lemma chargeConj_mul_inv {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    {C : Matrix (Fin 4) (Fin 4) ℂ} (hC : IsChargeConj γ C) :
    C * C⁻¹ = 1 ∧ C⁻¹ * C = 1 :=
  ⟨Matrix.mul_nonsing_inv C (hC.1.map Matrix.detMonoidHom),
    Matrix.nonsing_inv_mul C (hC.1.map Matrix.detMonoidHom)⟩

/-- Conjugation by `C` sends `slash γ p` to `(slash γ (-p))ᵀ`. -/
public lemma chargeConj_slash {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    {C : Matrix (Fin 4) (Fin 4) ℂ} (hC : IsChargeConj γ C) (p : Fin 4 → ℂ) :
    C * slash γ p * C⁻¹ = (slash γ (-p))ᵀ := by
  unfold slash
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.transpose_sum, Matrix.transpose_smul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hC.2 μ, Pi.neg_apply, neg_smul, smul_neg]

/-- Conjugation by `C` sends an invertible propagator `(slash γ p + m • 1)⁻¹` to
`((slash γ (-p) + m • 1)⁻¹)ᵀ`. -/
public lemma chargeConj_propagator {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    {C : Matrix (Fin 4) (Fin 4) ℂ} (hC : IsChargeConj γ C) (p : Fin 4 → ℂ) (m : ℂ)
    (hunit : IsUnit (slash γ p + m • (1 : Matrix (Fin 4) (Fin 4) ℂ))) :
    C * (slash γ p + m • (1 : Matrix (Fin 4) (Fin 4) ℂ))⁻¹ * C⁻¹ =
      ((slash γ (-p) + m • (1 : Matrix (Fin 4) (Fin 4) ℂ))⁻¹)ᵀ := by
  obtain ⟨hCCinv, hCinvC⟩ := chargeConj_mul_inv hC
  have hconj : C * (slash γ p + m • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * C⁻¹ =
      (slash γ (-p) + m • (1 : Matrix (Fin 4) (Fin 4) ℂ))ᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, chargeConj_slash hC p]
    simp [hCCinv]
  have hdet' : IsUnit (slash γ (-p) + m • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det := by
    rw [← Matrix.det_transpose, ← hconj, Matrix.det_mul, Matrix.det_mul]
    have hCi : IsUnit C⁻¹.det := by
      have : C.det * C⁻¹.det = 1 := by rw [← Matrix.det_mul, hCCinv, Matrix.det_one]
      exact ⟨⟨C⁻¹.det, C.det, mul_comm C⁻¹.det C.det ▸ this, this⟩, rfl⟩
    exact ((hC.1.map Matrix.detMonoidHom).mul (hunit.map Matrix.detMonoidHom)).mul hCi
  have hmul1 : (C * (slash γ p + m • (1 : Matrix (Fin 4) (Fin 4) ℂ))⁻¹ * C⁻¹) *
      (slash γ (-p) + m • (1 : Matrix (Fin 4) (Fin 4) ℂ))ᵀ = 1 := by
    calc (C * (slash γ p + m • 1)⁻¹ * C⁻¹) * (slash γ (-p) + m • 1)ᵀ
        = C * (slash γ p + m • 1)⁻¹ * C⁻¹ * (C * (slash γ p + m • 1) * C⁻¹) := by rw [hconj]
      _ = C * ((slash γ p + m • 1)⁻¹ * (C⁻¹ * C) * (slash γ p + m • 1)) * C⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = C * ((slash γ p + m • 1)⁻¹ * (slash γ p + m • 1)) * C⁻¹ := by
          rw [hCinvC, Matrix.mul_one]
      _ = C * 1 * C⁻¹ := by
          rw [Matrix.nonsing_inv_mul (slash γ p + m • (1 : Matrix (Fin 4) (Fin 4) ℂ))
            (by simpa using hunit.map Matrix.detMonoidHom)]
      _ = 1 := by rw [Matrix.mul_one, hCCinv]
  calc C * (slash γ p + m • 1)⁻¹ * C⁻¹
      = (C * (slash γ p + m • 1)⁻¹ * C⁻¹) * 1 := by rw [Matrix.mul_one]
    _ = (C * (slash γ p + m • 1)⁻¹ * C⁻¹) *
          ((slash γ (-p) + m • 1)ᵀ * ((slash γ (-p) + m • 1)⁻¹)ᵀ) := by
        have h' : (slash γ (-p) + m • (1 : Matrix (Fin 4) (Fin 4) ℂ))ᵀ *
            ((slash γ (-p) + m • (1 : Matrix (Fin 4) (Fin 4) ℂ))⁻¹)ᵀ = 1 := by
          rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet', Matrix.transpose_one]
        rw [h']
    _ = ((C * (slash γ p + m • 1)⁻¹ * C⁻¹) * (slash γ (-p) + m • 1)ᵀ) *
          ((slash γ (-p) + m • 1)⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
    _ = ((slash γ (-p) + m • 1)⁻¹)ᵀ := by rw [hmul1, Matrix.one_mul]

/-- Conjugation by `C` sends any polynomial `P(slash γ p)` to `(P(slash γ (-p)))ᵀ`. -/
public lemma chargeConj_poly_slash {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    {C : Matrix (Fin 4) (Fin 4) ℂ} (hC : IsChargeConj γ C) (p : Fin 4 → ℂ)
    (P : Polynomial ℂ) :
    C * P.eval₂ (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ)) (slash γ p) * C⁻¹ =
      (P.eval₂ (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ)) (slash γ (-p)))ᵀ := by
  obtain ⟨hCCinv, hCinvC⟩ := chargeConj_mul_inv hC
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [Polynomial.eval₂_add, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add, ihP, ihQ]
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow : ∀ k : ℕ, C * (slash γ p) ^ k * C⁻¹ = ((slash γ (-p)) ^ k)ᵀ := by
      intro k
      induction k with
      | zero => simp [hCCinv]
      | succ k ihk =>
        rw [pow_succ, pow_succ, Matrix.transpose_mul]
        calc C * ((slash γ p) ^ k * slash γ p) * C⁻¹
            = (C * (slash γ p) ^ k * C⁻¹) * (C * slash γ p * C⁻¹) := by
              simp only [Matrix.mul_assoc]
              congr 2
              rw [← Matrix.mul_assoc C⁻¹ C, hCinvC, Matrix.one_mul]
          _ = ((slash γ (-p)) ^ k)ᵀ * (slash γ (-p))ᵀ := by rw [ihk, chargeConj_slash hC p]
          _ = (slash γ (-p))ᵀ * ((slash γ (-p)) ^ k)ᵀ := by
              rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← pow_succ, ← pow_succ']
    simp only [Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, hpow n]

private lemma chargeConj_loop_prod {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    {C : Matrix (Fin 4) (Fin 4) ℂ} (hC : IsChargeConj γ C)
    (S : (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (hS : ∀ p, C * S p * C⁻¹ = (S (-p))ᵀ)
    (vertices : List (Fin 4 × (Fin 4 → ℂ))) :
    C * (vertices.map (fun vp => γ vp.1 * S vp.2)).prod * C⁻¹ =
      ((-1 : ℂ) ^ vertices.length) •
        (vertices.reverse.map (fun vp => S (-vp.2) * γ vp.1)).prodᵀ := by
  obtain ⟨hCCinv, hCinvC⟩ := chargeConj_mul_inv hC
  induction vertices with
  | nil => simp [hCCinv]
  | cons vp rest ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.reverse_cons,
      List.map_append, List.prod_append, List.map_nil, List.prod_nil, Matrix.mul_one,
      pow_succ]
    rw [Matrix.transpose_mul]
    have hstep : C * (γ vp.1 * S vp.2) * C⁻¹ = -(S (-vp.2) * γ vp.1)ᵀ := by
      calc C * (γ vp.1 * S vp.2) * C⁻¹
          = (C * γ vp.1 * C⁻¹) * (C * S vp.2 * C⁻¹) := by
            simp only [Matrix.mul_assoc]
            congr 2
            rw [← Matrix.mul_assoc C⁻¹ C, hCinvC, Matrix.one_mul]
        _ = -(γ vp.1)ᵀ * (S (-vp.2))ᵀ := by rw [hC.2 vp.1, hS vp.2]
        _ = -(S (-vp.2) * γ vp.1)ᵀ := by rw [Matrix.neg_mul, Matrix.transpose_mul]
    calc C * (γ vp.1 * S vp.2 * (rest.map (fun vp => γ vp.1 * S vp.2)).prod) * C⁻¹
        = (C * (γ vp.1 * S vp.2) * C⁻¹) *
            (C * (rest.map (fun vp => γ vp.1 * S vp.2)).prod * C⁻¹) := by
          simp only [Matrix.mul_assoc]
          congr 2
          rw [← Matrix.mul_assoc C⁻¹ C, hCinvC, Matrix.one_mul]
      _ = -(S (-vp.2) * γ vp.1)ᵀ *
            (((-1 : ℂ) ^ rest.length) • (rest.reverse.map (fun vp => S (-vp.2) * γ vp.1)).prodᵀ) := by
          rw [hstep, ih]
      _ = ((-1 : ℂ) ^ rest.length * (-1)) •
            ((S (-vp.2) * γ vp.1)ᵀ * (rest.reverse.map (fun vp => S (-vp.2) * γ vp.1)).prodᵀ) := by
          simp only [Matrix.mul_smul, Matrix.neg_mul, smul_neg, mul_neg, mul_one, neg_smul]

/-- **Furry's theorem for closed fermion loops**: for any odd number `2m + 1` of photon vertices
`(μ_k, p_k)` and any `C`-covariant fermion propagator `S` (`C * S(p) * C⁻¹ = (S(-p))ᵀ`), the
sum of the two opposite-orientation closed fermion loop traces vanishes:
`Tr(∏ (γ_{μ_k} S(p_k))) + Tr(∏_{rev} (S(-p_k) γ_{μ_k})) = 0`. -/
public theorem furry_fermion_loop {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    {C : Matrix (Fin 4) (Fin 4) ℂ} (hC : IsChargeConj γ C)
    (S : (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (hS : ∀ p, C * S p * C⁻¹ = (S (-p))ᵀ)
    {vertices : List (Fin 4 × (Fin 4 → ℂ))} (hodd : Odd vertices.length) :
    Matrix.trace (vertices.map (fun vp => γ vp.1 * S vp.2)).prod +
      Matrix.trace (vertices.reverse.map (fun vp => S (-vp.2) * γ vp.1)).prod = 0 := by
  have htr1 : Matrix.trace (C * (vertices.map (fun vp => γ vp.1 * S vp.2)).prod * C⁻¹) =
      Matrix.trace (vertices.map (fun vp => γ vp.1 * S vp.2)).prod := by
    rw [Matrix.trace_mul_cycle, (chargeConj_mul_inv hC).2, Matrix.one_mul]
  have htr2 : Matrix.trace (C * (vertices.map (fun vp => γ vp.1 * S vp.2)).prod * C⁻¹) =
      (-1 : ℂ) ^ vertices.length *
        Matrix.trace (vertices.reverse.map (fun vp => S (-vp.2) * γ vp.1)).prod := by
    rw [chargeConj_loop_prod hC S hS vertices, Matrix.trace_smul, Matrix.trace_transpose,
      smul_eq_mul]
  rw [htr1, hodd.neg_one_pow, neg_one_mul] at htr2
  exact add_eq_zero_iff_eq_neg.mpr htr2

/-- **Furry's theorem for explicit Feynman propagators** `S(p) = (p̸ + m I)⁻¹`: for any odd
number of vertices where each `p_k̸ + m I` is invertible, the opposite-orientation fermion
loop traces cancel identically. -/
public theorem furry_fermion_loop_propagator {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    {C : Matrix (Fin 4) (Fin 4) ℂ} (hC : IsChargeConj γ C) (m : ℂ)
    {vertices : List (Fin 4 × (Fin 4 → ℂ))} (hodd : Odd vertices.length)
    (hunit : ∀ vp ∈ vertices, IsUnit (slash γ vp.2 + m • (1 : Matrix (Fin 4) (Fin 4) ℂ))) :
    let S : (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun p => (slash γ p + m • 1)⁻¹
    Matrix.trace (vertices.map (fun vp => γ vp.1 * S vp.2)).prod +
      Matrix.trace (vertices.reverse.map (fun vp => S (-vp.2) * γ vp.1)).prod = 0 := by
  intro S
  have htr1 : Matrix.trace (C * (vertices.map (fun vp => γ vp.1 * S vp.2)).prod * C⁻¹) =
      Matrix.trace (vertices.map (fun vp => γ vp.1 * S vp.2)).prod := by
    rw [Matrix.trace_mul_cycle, (chargeConj_mul_inv hC).2, Matrix.one_mul]
  have hprod : C * (vertices.map (fun vp => γ vp.1 * S vp.2)).prod * C⁻¹ =
      ((-1 : ℂ) ^ vertices.length) •
        (vertices.reverse.map (fun vp => S (-vp.2) * γ vp.1)).prodᵀ := by
    obtain ⟨hCCinv, hCinvC⟩ := chargeConj_mul_inv hC
    clear htr1 hodd
    induction vertices with
    | nil => simp [hCCinv]
    | cons vp rest ih =>
      have hvp : C * S vp.2 * C⁻¹ = (S (-vp.2))ᵀ :=
        chargeConj_propagator hC vp.2 m (hunit vp (by simp))
      have ih' := ih (fun x hx => hunit x (by simp [hx]))
      simp only [List.map_cons, List.prod_cons, List.length_cons, List.reverse_cons,
        List.map_append, List.prod_append, List.map_nil, List.prod_nil, Matrix.mul_one,
        pow_succ]
      rw [Matrix.transpose_mul]
      have hstep : C * (γ vp.1 * S vp.2) * C⁻¹ = -(S (-vp.2) * γ vp.1)ᵀ := by
        calc C * (γ vp.1 * S vp.2) * C⁻¹
            = (C * γ vp.1 * C⁻¹) * (C * S vp.2 * C⁻¹) := by
              simp only [Matrix.mul_assoc]
              congr 2
              rw [← Matrix.mul_assoc C⁻¹ C, hCinvC, Matrix.one_mul]
          _ = -(γ vp.1)ᵀ * (S (-vp.2))ᵀ := by rw [hC.2 vp.1, hvp]
          _ = -(S (-vp.2) * γ vp.1)ᵀ := by rw [Matrix.neg_mul, Matrix.transpose_mul]
      calc C * (γ vp.1 * S vp.2 * (rest.map (fun vp => γ vp.1 * S vp.2)).prod) * C⁻¹
          = (C * (γ vp.1 * S vp.2) * C⁻¹) *
              (C * (rest.map (fun vp => γ vp.1 * S vp.2)).prod * C⁻¹) := by
            simp only [Matrix.mul_assoc]
            congr 2
            rw [← Matrix.mul_assoc C⁻¹ C, hCinvC, Matrix.one_mul]
        _ = -(S (-vp.2) * γ vp.1)ᵀ *
              (((-1 : ℂ) ^ rest.length) • (rest.reverse.map (fun vp => S (-vp.2) * γ vp.1)).prodᵀ) := by
            rw [hstep, ih']
        _ = ((-1 : ℂ) ^ rest.length * (-1)) •
              ((S (-vp.2) * γ vp.1)ᵀ * (rest.reverse.map (fun vp => S (-vp.2) * γ vp.1)).prodᵀ) := by
            simp only [Matrix.mul_smul, Matrix.neg_mul, smul_neg, mul_neg, mul_one, neg_smul]
  have htr2 : Matrix.trace (C * (vertices.map (fun vp => γ vp.1 * S vp.2)).prod * C⁻¹) =
      (-1 : ℂ) ^ vertices.length *
        Matrix.trace (vertices.reverse.map (fun vp => S (-vp.2) * γ vp.1)).prod := by
    rw [hprod, Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]
  rw [htr1, hodd.neg_one_pow, neg_one_mul] at htr2
  exact add_eq_zero_iff_eq_neg.mpr htr2

end FurryTheorem
