module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace FluctuationTheorem

open scoped BigOperators

/-- Entropy production `Σ(γ) = log(P(γ) / P(τ γ))` of a trajectory `γ`
under path measure `P` and time-reversal map `τ`. -/
noncomputable def entropyProd {Ω : Type*} (P : Ω → ℝ) (τ : Ω → Ω) (γ : Ω) : ℝ :=
  Real.log (P γ / P (τ γ))

/-- Time-reversal anti-symmetry of entropy production: `Σ(τ γ) = -Σ(γ)`. -/
theorem entropyProd_involutive {Ω : Type*} {P : Ω → ℝ} {τ : Ω → Ω}
    (hτ : Function.Involutive τ) (γ : Ω) :
    entropyProd P τ (τ γ) = -entropyProd P τ γ := by
  simp only [entropyProd, hτ γ]
  rw [← Real.log_inv, inv_div]

/-- Detailed fluctuation theorem (multiplicative form): for any trajectory space `Ω`,
positive probability distribution `P`, and time-reversal involution `τ`,
`P(Σ = a) = exp(a) * P(Σ = -a)`. -/
theorem detailed_fluctuation_theorem {Ω : Type*} [Fintype Ω]
    {P : Ω → ℝ} (hP_pos : ∀ γ, 0 < P γ)
    {τ : Ω → Ω} (hτ : Function.Involutive τ) (a : ℝ) :
    (∑ γ : Ω, if entropyProd P τ γ = a then P γ else 0) =
      Real.exp a * (∑ γ : Ω, if entropyProd P τ γ = -a then P γ else 0) := by
  have hterm : ∀ γ : Ω,
      (if entropyProd P τ γ = a then P γ else 0) =
        Real.exp a * (if entropyProd P τ (τ γ) = -a then P (τ γ) else 0) := by
    intro γ
    simp_rw [entropyProd_involutive hτ γ, neg_inj]
    split_ifs with h
    · have hlog : Real.log (P γ / P (τ γ)) = a := h
      have hdiv : P γ / P (τ γ) = Real.exp a := by
        rw [← hlog, Real.exp_log (div_pos (hP_pos γ) (hP_pos (τ γ)))]
      rw [← hdiv, div_mul_cancel₀ _ (hP_pos (τ γ)).ne']
    · simp
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv hτ.toPerm _ _ (fun γ => by
    by_cases h : entropyProd P τ (τ γ) = -a <;> simp [h])

/-- Detailed fluctuation theorem (ratio form): when `P(Σ = -a) ≠ 0`,
`P(Σ = a) / P(Σ = -a) = exp(a)`. -/
theorem detailed_fluctuation_theorem_div {Ω : Type*} [Fintype Ω]
    {P : Ω → ℝ} (hP_pos : ∀ γ, 0 < P γ)
    {τ : Ω → Ω} (hτ : Function.Involutive τ) {a : ℝ}
    (hneg : (∑ γ : Ω, if entropyProd P τ γ = -a then P γ else 0) ≠ 0) :
    (∑ γ : Ω, if entropyProd P τ γ = a then P γ else 0) /
      (∑ γ : Ω, if entropyProd P τ γ = -a then P γ else 0) = Real.exp a := by
  rw [detailed_fluctuation_theorem hP_pos hτ a, mul_div_cancel_right₀ _ hneg]

/-- Integral fluctuation theorem (Kawasaki / Seifert identity):
`E[exp(-Σ)] = 1`. -/
theorem integral_fluctuation_theorem {Ω : Type*} [Fintype Ω]
    {P : Ω → ℝ} (hP_pos : ∀ γ, 0 < P γ) (hP_sum : ∑ γ : Ω, P γ = 1)
    {τ : Ω → Ω} (hτ : Function.Involutive τ) :
    ∑ γ : Ω, P γ * Real.exp (-entropyProd P τ γ) = 1 := by
  have hterm : ∀ γ : Ω, P γ * Real.exp (-entropyProd P τ γ) = P (τ γ) := by
    intro γ
    simp only [entropyProd, Real.exp_neg, Real.exp_log (div_pos (hP_pos γ) (hP_pos (τ γ)))]
    rw [inv_div, mul_div_cancel₀ _ (hP_pos γ).ne']
  simp_rw [hterm]
  rw [Fintype.sum_equiv hτ.toPerm _ P (fun γ => by simp)]
  exact hP_sum

/-- Second law of thermodynamics (Jensen's inequality corollary):
mean entropy production is non-negative (`E[Σ] ≥ 0`). -/
theorem second_law_nonneg {Ω : Type*} [Fintype Ω]
    {P : Ω → ℝ} (hP_pos : ∀ γ, 0 < P γ) (hP_sum : ∑ γ : Ω, P γ = 1)
    {τ : Ω → Ω} (hτ : Function.Involutive τ) :
    0 ≤ ∑ γ : Ω, P γ * entropyProd P τ γ := by
  have hineq : ∑ γ : Ω, P γ * (-entropyProd P τ γ + 1) ≤
      ∑ γ : Ω, P γ * Real.exp (-entropyProd P τ γ) := by
    refine Finset.sum_le_sum fun γ _ => ?_
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hP_pos γ).le
  rw [integral_fluctuation_theorem hP_pos hP_sum hτ] at hineq
  have hsplit : ∑ γ : Ω, P γ * (-entropyProd P τ γ + 1) =
      -(∑ γ : Ω, P γ * entropyProd P τ γ) + ∑ γ : Ω, P γ := by
    simp_rw [mul_add, mul_neg, mul_one, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hsplit, hP_sum] at hineq
  linarith

/-- Second law equality characterization: mean entropy production is zero if and only if
the path measure is time-reversal symmetric (`P γ = P (τ γ)` for all `γ`). -/
theorem second_law_eq_zero_iff {Ω : Type*} [Fintype Ω]
    {P : Ω → ℝ} (hP_pos : ∀ γ, 0 < P γ) (hP_sum : ∑ γ : Ω, P γ = 1)
    {τ : Ω → Ω} (hτ : Function.Involutive τ) :
    (∑ γ : Ω, P γ * entropyProd P τ γ = 0) ↔ ∀ γ : Ω, P γ = P (τ γ) := by
  constructor
  · intro hzero γ
    have hdiff_zero : ∑ γ' : Ω,
        P γ' * (Real.exp (-entropyProd P τ γ') - (-entropyProd P τ γ' + 1)) = 0 := by
      simp_rw [mul_sub, mul_add, mul_neg, mul_one, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_neg_distrib,
        integral_fluctuation_theorem hP_pos hP_sum hτ, hzero, hP_sum]
      ring
    have hnonneg : ∀ γ' ∈ (Finset.univ : Finset Ω),
        0 ≤ P γ' * (Real.exp (-entropyProd P τ γ') - (-entropyProd P τ γ' + 1)) := by
      intro γ' _
      exact mul_nonneg (hP_pos γ').le (sub_nonneg.mpr (Real.add_one_le_exp _))
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero γ (Finset.mem_univ γ)
    rcases mul_eq_zero.mp hterm_zero with hP0 | hexp
    · exact absurd hP0 (hP_pos γ).ne'
    · have heq : -entropyProd P τ γ = 0 := by
        by_contra hne
        exact (Real.add_one_lt_exp hne).ne' (sub_eq_zero.mp hexp)
      have hlog : Real.log (P γ / P (τ γ)) = 0 := by
        simpa [entropyProd] using neg_eq_zero.mp heq
      have hdiv : P γ / P (τ γ) = 1 := by
        rw [← Real.exp_log (div_pos (hP_pos γ) (hP_pos (τ γ))), hlog, Real.exp_zero]
      exact (div_eq_one_iff_eq (hP_pos (τ γ)).ne').mp hdiv
  · intro hsym
    refine Finset.sum_eq_zero fun γ _ => ?_
    simp [entropyProd, hsym γ]

end FluctuationTheorem
