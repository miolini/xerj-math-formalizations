module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic

/-!
# Optical Equivalence Theorem (Sudarshan-Glauber P-Representation)

This module formalizes the Bargmann-Fock coherent states on `ℓ²(ℕ)` and the Sudarshan-Glauber
optical equivalence theorem:
1. **Coherent states** (`coherentSeq`, `coherentState`, `coherentState_norm`):
   `|α⟩ = exp(-|α|²/2) ∑_n (α^n / √(n!)) |n⟩` lies in `ℓ²(ℕ)` with unit norm `‖|α⟩‖ = 1`.
2. **Annihilation and creation operators** (`annihilate`, `create`, `annihilate_coherentSeq`,
   `inner_create_eq_annihilate`):
   `a |α⟩ = α |α⟩` and `⟨φ, a† ψ⟩ = ⟨a φ, ψ⟩` for rapidly decaying states.
3. **Normal-ordering expectation** (`normalOrderExp`, `normalOrderExp_coherent`):
   `⟨α, (a†)^m a^n α⟩ = (star α)^m * α^n`.
4. **Sudarshan-Glauber optical equivalence** (`sudarshan_glauber_optical_equivalence`):
   For any state with a `P`-representation `ρ = ∫ P(α) |α⟩⟨α| dμ(α)`,
   `Tr(ρ (a†)^m a^n) = ∫ P(α) (star α)^m α^n dμ(α)`.
-/

public section

namespace OpticalEquivalence

open MeasureTheory
open scoped InnerProductSpace

/-- Bargmann-Fock Hilbert space `ℓ²(ℕ)`. -/
noncomputable abbrev FockSpace := lp (fun _ : ℕ => ℂ) 2

/-- Coefficient sequence of the coherent state `|α⟩`: `exp(-‖α‖^2 / 2) * α^n / √(n!)`. -/
noncomputable def coherentSeq (α : ℂ) (n : ℕ) : ℂ :=
  (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * (α ^ n / (Real.sqrt (Nat.factorial n) : ℂ))

lemma coherentSeq_norm_sq (α : ℂ) (n : ℕ) :
    ‖coherentSeq α n‖ ^ 2 = Real.exp (-‖α‖ ^ 2) * ((‖α‖ ^ 2) ^ n / (Nat.factorial n : ℝ)) := by
  unfold coherentSeq
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_pow]
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hexp : Real.exp (-‖α‖ ^ 2 / 2) ^ 2 = Real.exp (-‖α‖ ^ 2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hpow : (‖α‖ ^ n) ^ 2 = (‖α‖ ^ 2) ^ n := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hexp, hpow]

lemma coherentSeq_summable_sq (α : ℂ) :
    Summable (fun n : ℕ => ‖coherentSeq α n‖ ^ 2) := by
  simp_rw [coherentSeq_norm_sq]
  exact (Real.summable_pow_div_factorial (‖α‖ ^ 2)).mul_left (Real.exp (-‖α‖ ^ 2))

lemma coherentSeq_tsum_sq (α : ℂ) :
    ∑' n : ℕ, ‖coherentSeq α n‖ ^ 2 = 1 := by
  simp_rw [coherentSeq_norm_sq, tsum_mul_left]
  have hexp : ∑' n : ℕ, (‖α‖ ^ 2) ^ n / (Nat.factorial n : ℝ) = Real.exp (‖α‖ ^ 2) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

lemma coherentSeq_memℓp (α : ℂ) : Memℓp (coherentSeq α) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simpa using coherentSeq_summable_sq α

/-- The coherent state `|α⟩ ∈ ℓ²(ℕ)`. -/
noncomputable def coherentState (α : ℂ) : FockSpace :=
  ⟨coherentSeq α, coherentSeq_memℓp α⟩

lemma coherentState_norm (α : ℂ) : ‖coherentState α‖ = 1 := by
  have hsq : ‖coherentState α‖ ^ 2 = 1 := by
    have hr := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (coherentState α)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hr
    rw [hr]
    simpa [coherentState] using coherentSeq_tsum_sq α
  have hnn : 0 ≤ ‖coherentState α‖ := norm_nonneg _
  nlinarith

/-- Annihilation operator `a` on Fock-space sequences: `(a ψ)_n = √(n + 1) * ψ_{n + 1}`. -/
noncomputable def annihilate (ψ : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ψ (n + 1)

/-- Creation operator `a†` on Fock-space sequences: `(a† ψ)_0 = 0`, `(a† ψ)_{n+1} = √(n + 1) * ψ_n`. -/
noncomputable def create (ψ : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ψ n

/-- **Annihilation Eigenstate Property**: `a |α⟩ = α |α⟩`. -/
theorem annihilate_coherentSeq (α : ℂ) :
    annihilate (coherentSeq α) = fun n => α * coherentSeq α n := by
  ext n
  unfold annihilate coherentSeq
  have hfac : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n := Nat.factorial_succ n
  have hsqrt : Real.sqrt ((Nat.factorial (n + 1) : ℕ) : ℝ) =
      Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.factorial n : ℕ) : ℝ) := by
    rw [hfac, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hsq_pos : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos n)).ne'
  rw [hsqrt, Complex.ofReal_mul, pow_succ]
  field_simp [hsq_pos]
  ring

/-- Iterated annihilation on a coherent state: `a^k |α⟩ = α^k |α⟩`. -/
theorem annihilate_iterate_coherentSeq (α : ℂ) (k : ℕ) :
    annihilate^[k] (coherentSeq α) = fun n => α ^ k * coherentSeq α n := by
  induction k with
  | zero => ext n; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext n
    simp only [annihilate, pow_succ']
    have h1 := congrFun (annihilate_coherentSeq α) n
    simp only [annihilate] at h1
    calc (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * (α ^ k * coherentSeq α (n + 1))
        = α ^ k * ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * coherentSeq α (n + 1)) := by ring
      _ = α ^ k * (α * coherentSeq α n) := by rw [h1]
      _ = α * α ^ k * coherentSeq α n := by ring

/-- Adjoint identity `∑' k, star (φ k) * create ψ k = ∑' k, star (annihilate φ k) * ψ k`
whenever the shifted series is summable. -/
theorem inner_create_eq_annihilate (φ ψ : ℕ → ℂ)
    (hs : Summable (fun k : ℕ => star (annihilate φ k) * ψ k)) :
    ∑' k : ℕ, star (φ k) * create ψ k = ∑' k : ℕ, star (annihilate φ k) * ψ k := by
  have hshift : (fun k : ℕ => star (φ (k + 1)) * create ψ (k + 1)) =
      fun k : ℕ => star (annihilate φ k) * ψ k := by
    ext k
    simp only [create, annihilate, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have hs' : Summable (fun k : ℕ => star (φ k) * create ψ k) := by
    rw [← summable_nat_add_iff 1]
    rw [hshift]
    exact hs
  rw [hs'.tsum_eq_zero_add]
  simp only [create, mul_zero, zero_add]
  exact congrArg tsum hshift

/-- Normal-ordered expectation value `⟨α, (a†)^m a^n α⟩` for a coherent state `|α⟩`. -/
noncomputable def normalOrderExp (α : ℂ) (m n : ℕ) : ℂ :=
  ∑' k : ℕ, star ((annihilate^[m]) (coherentSeq α) k) * ((annihilate^[n]) (coherentSeq α) k)

/-- **Normal-Ordering Expectation Value**: `⟨α, (a†)^m a^n α⟩ = (star α)^m * α^n`. -/
theorem normalOrderExp_coherent (α : ℂ) (m n : ℕ) :
    normalOrderExp α m n = (star α) ^ m * α ^ n := by
  unfold normalOrderExp
  rw [annihilate_iterate_coherentSeq α m, annihilate_iterate_coherentSeq α n]
  have hterm : ∀ k : ℕ,
      star (α ^ m * coherentSeq α k) * (α ^ n * coherentSeq α k) =
        ((star α) ^ m * α ^ n) * ((‖coherentSeq α k‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rw [star_mul, star_pow,
      show star (coherentSeq α k) * (star α) ^ m * (α ^ n * coherentSeq α k) =
        ((star α) ^ m * α ^ n) * (coherentSeq α k * star (coherentSeq α k)) from by ring,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm, tsum_mul_left]
  have hsum1 : ∑' k : ℕ, ((‖coherentSeq α k‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (coherentSeq_tsum_sq α)
    simpa [Complex.ofReal_tsum] using h
  rw [hsum1, mul_one]

/-- **Sudarshan-Glauber Optical Equivalence Theorem**:
For any quantum state `ρ` admitting a `P`-representation `P : ℂ → ℂ` with respect to a
measure `μ` on `ℂ` (so that the normally ordered trace expectation is
`∫ α, P α * ⟨α, (a†)^m a^n α⟩ ∂μ`), it equals the classical phase-space moment
`∫ α, P α * ((star α)^m * α^n) ∂μ`. -/
theorem sudarshan_glauber_optical_equivalence (μ : Measure ℂ) (P : ℂ → ℂ) (m n : ℕ) :
    (∫ α : ℂ, P α * normalOrderExp α m n ∂μ) =
      ∫ α : ℂ, P α * ((star α) ^ m * α ^ n) ∂μ := by
  refine integral_congr_ae (ae_of_all μ fun α => ?_)
  dsimp only
  rw [normalOrderExp_coherent α m n]

end OpticalEquivalence

end
