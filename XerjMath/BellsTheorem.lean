module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic

/-!
# Bell's Theorem (CHSH Inequality and Quantum Violation)

This file formalizes **Bell's theorem** (Q388525):
1. The deterministic and probabilistic (local hidden-variable) **CHSH inequality**:
   `|E(a, b) + E(a, b') + E(a', b) - E(a', b')| ≤ 2`.
2. **Quantum violation** using the 2-qubit Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2` and
   explicit Hermitian `±1`-valued Pauli observables `A₀, A₁, B₀, B₁`, yielding
   `S = 2√2 > 2`.
3. **No local hidden-variable model** can reproduce these quantum correlations.
-/

namespace BellsTheorem

open Matrix MeasureTheory Kronecker

public section

/-- Pauli-Z matrix `σ_z = [[1, 0], [0, -1]]`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Pauli-X matrix `σ_x = [[0, 1], [1, 0]]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Bell observable `A₀ = σ_z`. -/
noncomputable def obsA0 : Matrix (Fin 2) (Fin 2) ℂ := pauliZ

/-- Bell observable `A₁ = σ_x`. -/
noncomputable def obsA1 : Matrix (Fin 2) (Fin 2) ℂ := pauliX

/-- Bell observable `B₀ = (σ_z + σ_x) / √2`. -/
noncomputable def obsB0 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (pauliZ + pauliX)

/-- Bell observable `B₁ = (σ_z - σ_x) / √2`. -/
noncomputable def obsB1 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (pauliZ - pauliX)

/-- The 2-qubit Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2` on `Fin 2 × Fin 2`. -/
noncomputable def bellState : Fin 2 × Fin 2 → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt 2)⁻¹ : ℂ) else 0

/-- Quantum expectation value `⟨ψ | M | ψ⟩ = ∑ p, star (ψ p) * (M *ᵥ ψ) p`. -/
def quantumExp (ψ : Fin 2 × Fin 2 → ℂ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℂ :=
  star ψ ⬝ᵥ (M *ᵥ ψ)

/-- Hidden-variable correlation `E(X, Y) = ∫ ω, X ω * Y ω ∂μ`. -/
noncomputable def lhvCorr {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    (X Y : Λ → ℝ) : ℝ :=
  ∫ ω, X ω * Y ω ∂μ

end

/-- **Deterministic CHSH inequality**: for any `a₀, a₁, b₀, b₁ ∈ [-1, 1]`,
`|a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁| ≤ 2`. -/
public theorem chsh_deterministic {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) :
    |a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁| ≤ 2 := by
  have h1 : |a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁| =
      |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)| := by ring_nf
  rw [h1]
  have htri : |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)| ≤
      |a₀ * (b₀ + b₁)| + |a₁ * (b₀ - b₁)| := abs_add_le _ _
  have hm1 : |a₀ * (b₀ + b₁)| ≤ |b₀ + b₁| := by
    rw [abs_mul]
    calc |a₀| * |b₀ + b₁| ≤ 1 * |b₀ + b₁| := mul_le_mul_of_nonneg_right ha₀ (abs_nonneg _)
      _ = |b₀ + b₁| := one_mul _
  have hm2 : |a₁ * (b₀ - b₁)| ≤ |b₀ - b₁| := by
    rw [abs_mul]
    calc |a₁| * |b₀ - b₁| ≤ 1 * |b₀ - b₁| := mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _)
      _ = |b₀ - b₁| := one_mul _
  have hsum : |b₀ + b₁| + |b₀ - b₁| ≤ 2 := by
    rw [abs_le] at hb₀ hb₁
    rcases le_total 0 (b₀ + b₁) with hpos | hneg <;>
      rcases le_total 0 (b₀ - b₁) with hpos' | hneg'
    · rw [abs_of_nonneg hpos, abs_of_nonneg hpos']; linarith
    · rw [abs_of_nonneg hpos, abs_of_nonpos hneg']; linarith
    · rw [abs_of_nonpos hneg, abs_of_nonneg hpos']; linarith
    · rw [abs_of_nonpos hneg, abs_of_nonpos hneg']; linarith
  linarith

/-- **Probabilistic CHSH inequality (Local Hidden-Variable bound)**: for any probability space
`(Λ, μ)` and bounded measurable outcome functions `A₀, A₁, B₀, B₁ : Λ → ℝ` with values in
`[-1, 1]`, the CHSH combination of correlations satisfies
`|E(A₀, B₀) + E(A₀, B₁) + E(A₁, B₀) - E(A₁, B₁)| ≤ 2`. -/
public theorem chsh_lhv {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    [IsProbabilityMeasure μ] {A₀ A₁ B₀ B₁ : Λ → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hB₀_m : AEStronglyMeasurable B₀ μ) (hB₁_m : AEStronglyMeasurable B₁ μ)
    (hA₀ : ∀ ω, |A₀ ω| ≤ 1) (hA₁ : ∀ ω, |A₁ ω| ≤ 1)
    (hB₀ : ∀ ω, |B₀ ω| ≤ 1) (hB₁ : ∀ ω, |B₁ ω| ≤ 1) :
    |lhvCorr μ A₀ B₀ + lhvCorr μ A₀ B₁ + lhvCorr μ A₁ B₀ - lhvCorr μ A₁ B₁| ≤ 2 := by
  have hint : ∀ {X Y : Λ → ℝ}, AEStronglyMeasurable X μ → AEStronglyMeasurable Y μ →
      (∀ ω, |X ω| ≤ 1) → (∀ ω, |Y ω| ≤ 1) → Integrable (fun ω => X ω * Y ω) μ := by
    intro X Y hXm hYm hXb hYb
    refine Integrable.of_bound (hXm.mul hYm) 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |X ω| * |Y ω|
        ≤ 1 * |Y ω| := mul_le_mul_of_nonneg_right (hXb ω) (abs_nonneg _)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hYb ω) (by norm_num)
      _ = 1 := one_mul 1
  have h00 := hint hA₀_m hB₀_m hA₀ hB₀
  have h01 := hint hA₀_m hB₁_m hA₀ hB₁
  have h10 := hint hA₁_m hB₀_m hA₁ hB₀
  have h11 := hint hA₁_m hB₁_m hA₁ hB₁
  have h001 : Integrable (fun ω => A₀ ω * B₀ ω + A₀ ω * B₁ ω) μ := h00.add h01
  have h0010 : Integrable (fun ω => A₀ ω * B₀ ω + A₀ ω * B₁ ω + A₁ ω * B₀ ω) μ := h001.add h10
  have hcomb : lhvCorr μ A₀ B₀ + lhvCorr μ A₀ B₁ + lhvCorr μ A₁ B₀ - lhvCorr μ A₁ B₁ =
      ∫ ω, (A₀ ω * B₀ ω + A₀ ω * B₁ ω + A₁ ω * B₀ ω - A₁ ω * B₁ ω) ∂μ := by
    unfold lhvCorr
    rw [← integral_add h00 h01, ← integral_add h001 h10, ← integral_sub h0010 h11]
  rw [hcomb]
  have hbound : ∫ ω, ‖A₀ ω * B₀ ω + A₀ ω * B₁ ω + A₁ ω * B₀ ω - A₁ ω * B₁ ω‖ ∂μ ≤
      ∫ _ : Λ, (2 : ℝ) ∂μ := by
    refine integral_mono (((h00.add h01).add h10).sub h11).norm (integrable_const 2) ?_
    intro ω
    dsimp only
    rw [Real.norm_eq_abs]
    exact chsh_deterministic (hA₀ ω) (hA₁ ω) (hB₀ ω) (hB₁ ω)
  have hconst : ∫ _ : Λ, (2 : ℝ) ∂μ = 2 := by
    simp
  calc |∫ ω, (A₀ ω * B₀ ω + A₀ ω * B₁ ω + A₁ ω * B₀ ω - A₁ ω * B₁ ω) ∂μ|
      = ‖∫ ω, (A₀ ω * B₀ ω + A₀ ω * B₁ ω + A₁ ω * B₀ ω - A₁ ω * B₁ ω) ∂μ‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖A₀ ω * B₀ ω + A₀ ω * B₁ ω + A₁ ω * B₀ ω - A₁ ω * B₁ ω‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Λ, (2 : ℝ) ∂μ := hbound
    _ = 2 := hconst

/-- All four Bell observables `A₀, A₁, B₀, B₁` are Hermitian and involutive (`M² = 1`). -/
public theorem bell_observables_hermitian_involutive :
    obsA0.IsHermitian ∧ obsA0 * obsA0 = 1 ∧
    obsA1.IsHermitian ∧ obsA1 * obsA1 = 1 ∧
    obsB0.IsHermitian ∧ obsB0 * obsB0 = 1 ∧
    obsB1.IsHermitian ∧ obsB1 * obsB1 = 1 := by
  have hz_h : pauliZ.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
  have hx_h : pauliX.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
  have hz2 : pauliZ * pauliZ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply]
  have hx2 : pauliX * pauliX = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply]
  have hzx : pauliZ * pauliX + pauliX * pauliZ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX]
  have hr_conj : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    simp [Complex.conj_ofReal]
  have hr2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_inv, h]
  refine ⟨hz_h, hz2, hx_h, hx2, ?_, ?_, ?_, ?_⟩
  · change obsB0ᴴ = obsB0
    unfold obsB0
    rw [Matrix.conjTranspose_smul, hr_conj, Matrix.conjTranspose_add, hz_h.eq, hx_h.eq]
  · unfold obsB0
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr2, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, hz2, hx2]
    have hsum : (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliZ * pauliX +
        (pauliX * pauliZ + 1) = (2 : ℂ) • 1 := by
      calc 1 + pauliZ * pauliX + (pauliX * pauliZ + 1)
          = 1 + 1 + (pauliZ * pauliX + pauliX * pauliZ) := by abel
        _ = 1 + 1 + 0 := by rw [hzx]
        _ = (2 : ℂ) • 1 := by rw [add_zero, two_smul]
    rw [hsum, smul_smul]
    norm_num
  · change obsB1ᴴ = obsB1
    unfold obsB1
    rw [Matrix.conjTranspose_smul, hr_conj, Matrix.conjTranspose_sub, hz_h.eq, hx_h.eq]
  · unfold obsB1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr2, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, hz2, hx2]
    have hsum : (1 : Matrix (Fin 2) (Fin 2) ℂ) - pauliZ * pauliX -
        (pauliX * pauliZ - 1) = (2 : ℂ) • 1 := by
      calc 1 - pauliZ * pauliX - (pauliX * pauliZ - 1)
          = 1 + 1 - (pauliZ * pauliX + pauliX * pauliZ) := by abel
        _ = 1 + 1 - 0 := by rw [hzx]
        _ = (2 : ℂ) • 1 := by rw [sub_zero, two_smul]
    rw [hsum, smul_smul]
    norm_num

/-- The Bell state `|Φ⁺⟩` is normalized: `⟨Φ⁺ | Φ⁺⟩ = 1`. -/
public theorem bellState_norm_sq : star bellState ⬝ᵥ bellState = 1 := by
  simp only [dotProduct, bellState, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply]
  norm_num
  have h : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_inv, hsq]
  rw [h]
  norm_num

private lemma bell_exp_zz : quantumExp bellState (pauliZ ⊗ₖ pauliZ) = 1 := by
  simp only [quantumExp, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    kroneckerMap_apply, bellState, pauliZ, Pi.star_apply]
  norm_num [Complex.conj_ofReal]
  have h : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_inv, hsq]
  rw [h]
  norm_num

private lemma bell_exp_xx : quantumExp bellState (pauliX ⊗ₖ pauliX) = 1 := by
  simp only [quantumExp, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    kroneckerMap_apply, bellState, pauliX, Pi.star_apply]
  norm_num [Complex.conj_ofReal]
  have h : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_inv, hsq]
  rw [h]
  norm_num

private lemma bell_exp_zx : quantumExp bellState (pauliZ ⊗ₖ pauliX) = 0 := by
  simp only [quantumExp, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    kroneckerMap_apply, bellState, pauliZ, pauliX, Pi.star_apply]
  norm_num [Complex.conj_ofReal]

private lemma bell_exp_xz : quantumExp bellState (pauliX ⊗ₖ pauliZ) = 0 := by
  simp only [quantumExp, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    kroneckerMap_apply, bellState, pauliZ, pauliX, Pi.star_apply]
  norm_num [Complex.conj_ofReal]

private lemma quantumExp_add (ψ : Fin 2 × Fin 2 → ℂ)
    (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    quantumExp ψ (M + N) = quantumExp ψ M + quantumExp ψ N := by
  simp [quantumExp, Matrix.add_mulVec, dotProduct_add]

private lemma quantumExp_sub (ψ : Fin 2 × Fin 2 → ℂ)
    (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    quantumExp ψ (M - N) = quantumExp ψ M - quantumExp ψ N := by
  simp [quantumExp, Matrix.sub_mulVec, dotProduct_sub]

private lemma quantumExp_smul (ψ : Fin 2 × Fin 2 → ℂ) (c : ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    quantumExp ψ (c • M) = c * quantumExp ψ M := by
  simp [quantumExp, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Quantum violation of the CHSH inequality**: on the Bell state `|Φ⁺⟩`, the CHSH
expectation value equals `2 * √2 > 2`. -/
public theorem quantum_chsh_violation :
    quantumExp bellState (obsA0 ⊗ₖ obsB0) = ((Real.sqrt 2)⁻¹ : ℂ) ∧
    quantumExp bellState (obsA0 ⊗ₖ obsB1) = ((Real.sqrt 2)⁻¹ : ℂ) ∧
    quantumExp bellState (obsA1 ⊗ₖ obsB0) = ((Real.sqrt 2)⁻¹ : ℂ) ∧
    quantumExp bellState (obsA1 ⊗ₖ obsB1) = -((Real.sqrt 2)⁻¹ : ℂ) ∧
    quantumExp bellState (obsA0 ⊗ₖ obsB0 + obsA0 ⊗ₖ obsB1 + obsA1 ⊗ₖ obsB0 - obsA1 ⊗ₖ obsB1) =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) ∧
    (2 : ℝ) < 2 * Real.sqrt 2 := by
  have hkr_smul : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ),
      A ⊗ₖ (c • B) = c • (A ⊗ₖ B) := fun A B c => by
    ext p q; simp [kroneckerMap_apply, mul_left_comm]
  have hkr_add : ∀ (A B C : Matrix (Fin 2) (Fin 2) ℂ),
      A ⊗ₖ (B + C) = (A ⊗ₖ B) + (A ⊗ₖ C) := fun A B C => by
    ext p q; simp [kroneckerMap_apply, mul_add]
  have hkr_sub : ∀ (A B C : Matrix (Fin 2) (Fin 2) ℂ),
      A ⊗ₖ (B - C) = (A ⊗ₖ B) - (A ⊗ₖ C) := fun A B C => by
    ext p q; simp [kroneckerMap_apply, mul_sub]
  have h00 : quantumExp bellState (obsA0 ⊗ₖ obsB0) = ((Real.sqrt 2)⁻¹ : ℂ) := by
    unfold obsA0 obsB0
    rw [hkr_smul, quantumExp_smul, hkr_add,
      quantumExp_add, bell_exp_zz, bell_exp_zx, add_zero, mul_one]
  have h01 : quantumExp bellState (obsA0 ⊗ₖ obsB1) = ((Real.sqrt 2)⁻¹ : ℂ) := by
    unfold obsA0 obsB1
    rw [hkr_smul, quantumExp_smul, hkr_sub,
      quantumExp_sub, bell_exp_zz, bell_exp_zx, sub_zero, mul_one]
  have h10 : quantumExp bellState (obsA1 ⊗ₖ obsB0) = ((Real.sqrt 2)⁻¹ : ℂ) := by
    unfold obsA1 obsB0
    rw [hkr_smul, quantumExp_smul, hkr_add,
      quantumExp_add, bell_exp_xz, bell_exp_xx, zero_add, mul_one]
  have h11 : quantumExp bellState (obsA1 ⊗ₖ obsB1) = -((Real.sqrt 2)⁻¹ : ℂ) := by
    unfold obsA1 obsB1
    rw [hkr_smul, quantumExp_smul, hkr_sub,
      quantumExp_sub, bell_exp_xz, bell_exp_xx, zero_sub, mul_neg, mul_one]
  have hsum : quantumExp bellState
      (obsA0 ⊗ₖ obsB0 + obsA0 ⊗ₖ obsB1 + obsA1 ⊗ₖ obsB0 - obsA1 ⊗ₖ obsB1) =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
    rw [quantumExp_sub, quantumExp_add, quantumExp_add, h00, h01, h10, h11]
    have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    push_cast
    field_simp [hsq]
    rw [sq, h2]
    norm_num
  have hgt : (2 : ℝ) < 2 * Real.sqrt 2 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  exact ⟨h00, h01, h10, h11, hsum, hgt⟩

/-- **Bell's theorem**: NO local hidden-variable model `(Λ, μ, A₀, A₁, B₀, B₁)` with bounded
outcomes `|Aᵢ|, |Bⱼ| ≤ 1` can reproduce the quantum CHSH correlations `(1/√2, 1/√2, 1/√2, -1/√2)`
of the Bell state `|Φ⁺⟩`. -/
public theorem bells_theorem_no_lhv {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    [IsProbabilityMeasure μ] {A₀ A₁ B₀ B₁ : Λ → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hB₀_m : AEStronglyMeasurable B₀ μ) (hB₁_m : AEStronglyMeasurable B₁ μ)
    (hA₀ : ∀ ω, |A₀ ω| ≤ 1) (hA₁ : ∀ ω, |A₁ ω| ≤ 1)
    (hB₀ : ∀ ω, |B₀ ω| ≤ 1) (hB₁ : ∀ ω, |B₁ ω| ≤ 1) :
    ¬ (lhvCorr μ A₀ B₀ = (quantumExp bellState (obsA0 ⊗ₖ obsB0)).re ∧
       lhvCorr μ A₀ B₁ = (quantumExp bellState (obsA0 ⊗ₖ obsB1)).re ∧
       lhvCorr μ A₁ B₀ = (quantumExp bellState (obsA1 ⊗ₖ obsB0)).re ∧
       lhvCorr μ A₁ B₁ = (quantumExp bellState (obsA1 ⊗ₖ obsB1)).re) := by
  rintro ⟨e00, e01, e10, e11⟩
  have hbound := chsh_lhv μ hA₀_m hA₁_m hB₀_m hB₁_m hA₀ hA₁ hB₀ hB₁
  obtain ⟨h00, h01, h10, h11, _, hgt⟩ := quantum_chsh_violation
  rw [h00] at e00; rw [h01] at e01; rw [h10] at e10; rw [h11] at e11
  simp only [Complex.neg_re, Complex.inv_re, Complex.ofReal_re, Complex.normSq_ofReal] at e00 e01 e10 e11
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : Real.sqrt 2 / (Real.sqrt 2 * Real.sqrt 2) = (Real.sqrt 2)⁻¹ := by
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]
  rw [hinv] at e00 e01 e10 e11
  rw [e00, e01, e10, e11] at hbound
  have hval : (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ - -((Real.sqrt 2)⁻¹) =
      2 * Real.sqrt 2 := by
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]
    linarith
  rw [hval, abs_of_pos (by linarith)] at hbound
  linarith

end BellsTheorem
