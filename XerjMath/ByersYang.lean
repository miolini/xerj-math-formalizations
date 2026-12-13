module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

namespace ByersYang

open Complex Real Matrix

/-! ### Part 1: Continuum 1D Ring with Magnetic Flux `Φ` -/

/-- The covariant derivative `D_Φ ψ x = -i ψ'(x) - (Φ / L) ψ(x)` on a ring of circumference `L`. -/
noncomputable def covDeriv (L Φ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -I * deriv ψ x - (Φ / L : ℂ) * ψ x

/-- The continuum ring Hamiltonian `H(Φ) ψ = D_Φ (D_Φ ψ) + V ψ` with potential `V`. -/
noncomputable def ringHamiltonian (L Φ : ℝ) (V : ℝ → ℂ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  covDeriv L Φ (covDeriv L Φ ψ) x + V x * ψ x

/-- The large gauge transformation `U(x) = exp(i * 2π x / L)` corresponding to one flux quantum `Φ₀ = 2π`. -/
noncomputable def gaugeTransform (L : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (I * (2 * π * x / L)) * ψ x

/-- The inverse gauge transformation `U⁻¹(x) = exp(-i * 2π x / L)`. -/
noncomputable def gaugeTransformInv (L : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-I * (2 * π * x / L)) * ψ x

lemma gaugeTransform_left_inv (L : ℝ) (ψ : ℝ → ℂ) :
    gaugeTransformInv L (gaugeTransform L ψ) = ψ := by
  funext x
  simp only [gaugeTransformInv, gaugeTransform, ← mul_assoc, ← Complex.exp_add]
  simp

lemma gaugeTransform_right_inv (L : ℝ) (ψ : ℝ → ℂ) :
    gaugeTransform L (gaugeTransformInv L ψ) = ψ := by
  funext x
  simp only [gaugeTransformInv, gaugeTransform, ← mul_assoc, ← Complex.exp_add]
  simp

lemma gaugeTransform_preserves_periodic {L : ℝ} (hL : L ≠ 0) {ψ : ℝ → ℂ}
    (hper : ∀ x, ψ (x + L) = ψ x) (x : ℝ) :
    gaugeTransform L ψ (x + L) = gaugeTransform L ψ x := by
  simp only [gaugeTransform, hper x]
  congr 1
  have hexp : I * (2 * π * ((x + L : ℝ) : ℂ) / L) =
      I * (2 * π * (x : ℂ) / L) + 2 * π * I := by
    push_cast
    field_simp [hL]
  rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma gaugeTransform_preserves_normSq (L : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    ‖gaugeTransform L ψ x‖ ^ 2 = ‖ψ x‖ ^ 2 := by
  simp only [gaugeTransform, norm_mul]
  have h1 : ‖Complex.exp (I * (2 * π * (x : ℂ) / (L : ℂ)))‖ = 1 := by
    have : I * (2 * π * (x : ℂ) / (L : ℂ)) = ((2 * π * x / L : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [h1, one_mul]

lemma gaugeTransform_preserves_L2_norm (L : ℝ) (ψ : ℝ → ℂ) :
    ∫ x in (0 : ℝ)..L, ‖gaugeTransform L ψ x‖ ^ 2 = ∫ x in (0 : ℝ)..L, ‖ψ x‖ ^ 2 := by
  refine intervalIntegral.integral_congr fun x _ => ?_
  exact gaugeTransform_preserves_normSq L ψ x

lemma covDeriv_gaugeTransform {L : ℝ} (hL : L ≠ 0) (Φ : ℝ) {ψ : ℝ → ℂ}
    (hψ : Differentiable ℝ ψ) (x : ℝ) :
    covDeriv L (Φ + 2 * π) (gaugeTransform L ψ) x =
      gaugeTransform L (covDeriv L Φ ψ) x := by
  have hphase : HasDerivAt (fun t : ℝ => Complex.exp (I * (2 * π * t / L)))
      (Complex.exp (I * (2 * π * x / L)) * (I * (2 * π / L))) x := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => I * (2 * π * (t : ℂ) / L)) (I * (2 * π / L)) x := by
      convert h1.const_mul (I * (2 * π / (L : ℂ))) using 1
      · funext t; ring
      · ring
    exact h2.cexp
  have hmul : HasDerivAt (gaugeTransform L ψ)
      (Complex.exp (I * (2 * π * x / L)) * (I * (2 * π / L)) * ψ x +
        Complex.exp (I * (2 * π * x / L)) * deriv ψ x) x :=
    hphase.mul (hψ x).hasDerivAt
  simp only [covDeriv, gaugeTransform, hmul.deriv]
  have hL_C : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  push_cast
  have hI2 : I * I = -1 := Complex.I_mul_I
  calc -I * (cexp (I * (2 * ↑π * ↑x / ↑L)) * (I * (2 * ↑π / ↑L)) * ψ x +
          cexp (I * (2 * ↑π * ↑x / ↑L)) * deriv ψ x) -
        (↑Φ + 2 * ↑π) / ↑L * (cexp (I * (2 * ↑π * ↑x / ↑L)) * ψ x)
      = cexp (I * (2 * ↑π * ↑x / ↑L)) *
          (-(I * I) * (2 * ↑π / ↑L) * ψ x - I * deriv ψ x -
            (↑Φ + 2 * ↑π) / ↑L * ψ x) := by ring
    _ = cexp (I * (2 * ↑π * ↑x / ↑L)) * (-I * deriv ψ x - ↑Φ / ↑L * ψ x) := by
        rw [hI2]; ring

theorem ringHamiltonian_intertwine {L : ℝ} (hL : L ≠ 0) (Φ : ℝ) (V : ℝ → ℂ)
    {ψ : ℝ → ℂ} (hψ : Differentiable ℝ ψ) (hDψ : Differentiable ℝ (covDeriv L Φ ψ)) (x : ℝ) :
    ringHamiltonian L (Φ + 2 * π) V (gaugeTransform L ψ) x =
      gaugeTransform L (ringHamiltonian L Φ V ψ) x := by
  have h1 : covDeriv L (Φ + 2 * π) (gaugeTransform L ψ) =
      gaugeTransform L (covDeriv L Φ ψ) :=
    funext (covDeriv_gaugeTransform hL Φ hψ)
  simp only [ringHamiltonian, h1, covDeriv_gaugeTransform hL Φ hDψ x, gaugeTransform]
  ring

/-- **Byers-Yang theorem (continuum ring)**:
On a 1D ring of circumference `L > 0` with periodic boundary conditions, an energy `E : ℂ`
is an eigenvalue of `H(Φ)` on `C²` `L`-periodic functions if and only if `E` is an eigenvalue
of `H(Φ + 2π)` (one flux quantum `Φ₀ = 2π`). -/
theorem byers_yang_continuum {L : ℝ} (hL : L ≠ 0) (Φ : ℝ) (V : ℝ → ℂ) (E : ℂ) :
    (∃ ψ : ℝ → ℂ, ψ ≠ 0 ∧ (∀ x, ψ (x + L) = ψ x) ∧
      Differentiable ℝ ψ ∧ Differentiable ℝ (covDeriv L Φ ψ) ∧
      ∀ x, ringHamiltonian L Φ V ψ x = E * ψ x) ↔
    (∃ φ : ℝ → ℂ, φ ≠ 0 ∧ (∀ x, φ (x + L) = φ x) ∧
      Differentiable ℝ φ ∧ Differentiable ℝ (covDeriv L (Φ + 2 * π) φ) ∧
      ∀ x, ringHamiltonian L (Φ + 2 * π) V φ x = E * φ x) := by
  constructor
  · rintro ⟨ψ, hψ_ne, hper, hψ, hDψ, heig⟩
    refine ⟨gaugeTransform L ψ, ?_, gaugeTransform_preserves_periodic hL hper, ?_, ?_, ?_⟩
    · intro h0
      apply hψ_ne
      calc ψ = gaugeTransformInv L (gaugeTransform L ψ) := (gaugeTransform_left_inv L ψ).symm
        _ = gaugeTransformInv L 0 := by rw [h0]
        _ = 0 := by funext x; simp [gaugeTransformInv]
    · intro x
      have hphase : DifferentiableAt ℝ (fun t : ℝ => Complex.exp (I * (2 * π * t / L))) x := by
        fun_prop
      exact hphase.mul (hψ x)
    · rw [show covDeriv L (Φ + 2 * π) (gaugeTransform L ψ) =
          gaugeTransform L (covDeriv L Φ ψ) from funext (covDeriv_gaugeTransform hL Φ hψ)]
      intro x
      have hphase : DifferentiableAt ℝ (fun t : ℝ => Complex.exp (I * (2 * π * t / L))) x := by
        fun_prop
      exact hphase.mul (hDψ x)
    · intro x
      rw [ringHamiltonian_intertwine hL Φ V hψ hDψ x, gaugeTransform, heig x, gaugeTransform]
      ring
  · rintro ⟨φ, hφ_ne, hper, hφ, hDφ, heig⟩
    refine ⟨gaugeTransformInv L φ, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      apply hφ_ne
      calc φ = gaugeTransform L (gaugeTransformInv L φ) := (gaugeTransform_right_inv L φ).symm
        _ = gaugeTransform L 0 := by rw [h0]
        _ = 0 := by funext x; simp [gaugeTransform]
    · intro x
      simp only [gaugeTransformInv, hper x]
      congr 1
      have hexp : -I * (2 * π * ((x + L : ℝ) : ℂ) / L) =
          -I * (2 * π * (x : ℂ) / L) + (-1 : ℤ) * (2 * π * I) := by
        push_cast
        field_simp [hL]
        ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · intro x
      have hphase : DifferentiableAt ℝ (fun t : ℝ => Complex.exp (-I * (2 * π * t / L))) x := by
        fun_prop
      exact hphase.mul (hφ x)
    · have hinv_cov : covDeriv L Φ (gaugeTransformInv L φ) =
          gaugeTransformInv L (covDeriv L (Φ + 2 * π) φ) := by
        have h1 := funext (covDeriv_gaugeTransform hL Φ
          (fun x => by
            have hp : DifferentiableAt ℝ (fun t : ℝ => Complex.exp (-I * (2 * π * t / L))) x := by
              fun_prop
            exact hp.mul (hφ x)))
        rw [show (fun t : ℝ => Complex.exp (-I * (2 * π * t / L))) * φ = gaugeTransformInv L φ
          from rfl, gaugeTransform_right_inv] at h1
        rw [h1, gaugeTransform_left_inv]
      rw [hinv_cov]
      intro x
      have hphase : DifferentiableAt ℝ (fun t : ℝ => Complex.exp (-I * (2 * π * t / L))) x := by
        fun_prop
      exact hphase.mul (hDφ x)
    · intro x
      have hψ : Differentiable ℝ (gaugeTransformInv L φ) := fun y =>
        (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => Complex.exp (-I * (2 * π * t / L))) y).mul
          (hφ y)
      have hDψ : Differentiable ℝ (covDeriv L Φ (gaugeTransformInv L φ)) := by
        have h1 := funext (covDeriv_gaugeTransform hL Φ hψ)
        rw [gaugeTransform_right_inv] at h1
        have h2 : covDeriv L Φ (gaugeTransformInv L φ) =
            gaugeTransformInv L (covDeriv L (Φ + 2 * π) φ) := by
          rw [h1, gaugeTransform_left_inv]
        rw [h2]
        intro y
        exact (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => Complex.exp (-I * (2 * π * t / L))) y).mul
          (hDφ y)
      have hinter := ringHamiltonian_intertwine hL Φ V hψ hDψ x
      rw [gaugeTransform_right_inv, heig x] at hinter
      have happly := congr_arg (fun z => Complex.exp (-I * (2 * π * x / L)) * z) hinter
      dsimp only [gaugeTransform] at happly
      rw [← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add] at happly
      simp only [neg_mul, neg_add_cancel, Complex.exp_zero, one_mul] at happly
      rw [← happly]
      simp only [gaugeTransformInv, neg_mul]
      ring

/-! ### Part 2: Discrete Tight-Binding Ring and Partition Function `Z(Φ, β)` -/

/-- Tight-binding Hamiltonian on an `N`-site ring with hopping `t`, on-site potential `V`,
and magnetic flux `Φ` (Peierls phase `exp(i Φ / N)` per bond). -/
noncomputable def tightBindingMatrix {N : ℕ} [NeZero N] (t Φ : ℝ) (V : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k =>
    (if k = j + 1 then -(t : ℂ) * Complex.exp (I * (Φ / (N : ℂ))) else 0) +
    (if j = k + 1 then -(t : ℂ) * Complex.exp (-I * (Φ / (N : ℂ))) else 0) +
    (if j = k then (V j : ℂ) else 0)

/-- Discrete unitary gauge matrix `U_{jj} = exp(i * 2π j / N)` on an `N`-site ring. -/
noncomputable def discreteGaugeMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j : Fin N => Complex.exp (I * (2 * π * (j.1 : ℂ) / (N : ℂ)))

lemma discreteGaugeMatrix_unitary (N : ℕ) :
    discreteGaugeMatrix N * (discreteGaugeMatrix N)ᴴ = 1 ∧
      (discreteGaugeMatrix N)ᴴ * discreteGaugeMatrix N = 1 := by
  have hstar : (discreteGaugeMatrix N)ᴴ =
      Matrix.diagonal fun j : Fin N => Complex.exp (-I * (2 * π * (j.1 : ℂ) / (N : ℂ))) := by
    ext j k
    simp only [discreteGaugeMatrix, conjTranspose_apply, diagonal_apply]
    by_cases h : j = k
    · subst h
      simp only [↓reduceIte]
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [mul_comm, mul_left_comm, map_ofNat]
    · simp [h, Ne.symm h]
  rw [hstar]
  constructor
  · ext j k
    simp only [discreteGaugeMatrix, diagonal_mul_diagonal, diagonal_apply]
    split_ifs with h
    · subst h; rw [← Complex.exp_add]; simp
    · simp [h]
  · ext j k
    simp only [discreteGaugeMatrix, diagonal_mul_diagonal, diagonal_apply]
    split_ifs with h
    · subst h; rw [← Complex.exp_add]; simp
    · simp [h]

theorem tightBindingMatrix_intertwine {N : ℕ} [NeZero N] (t Φ : ℝ) (V : Fin N → ℝ) :
    tightBindingMatrix t (Φ + 2 * π) V =
      (discreteGaugeMatrix N)ᴴ * tightBindingMatrix t Φ V * discreteGaugeMatrix N := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hstar : (discreteGaugeMatrix N)ᴴ =
      Matrix.diagonal fun j : Fin N => Complex.exp (-I * (2 * π * (j.1 : ℂ) / (N : ℂ))) := by
    ext j k
    simp only [discreteGaugeMatrix, conjTranspose_apply, diagonal_apply]
    by_cases h : j = k
    · subst h
      simp only [↓reduceIte]
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [mul_comm, mul_left_comm, map_ofNat]
    · simp [h, Ne.symm h]
  rw [hstar]
  ext j k
  simp only [diagonal_mul, mul_diagonal, tightBindingMatrix, of_apply, discreteGaugeMatrix]
  have hphase_fwd : k = j + 1 →
      Complex.exp (-I * (2 * π * (j.1 : ℂ) / (N : ℂ))) *
        (-(t : ℂ) * Complex.exp (I * (Φ / (N : ℂ)))) *
        Complex.exp (I * (2 * π * (k.1 : ℂ) / (N : ℂ))) =
      -(t : ℂ) * Complex.exp (I * (((Φ + 2 * π : ℝ) : ℂ) / (N : ℂ))) := by
    intro hjk
    subst hjk
    have hval : ((j + 1 : Fin N).1 : ℂ) = (j.1 : ℂ) + 1 ∨
        ((j + 1 : Fin N).1 : ℂ) = (j.1 : ℂ) + 1 - (N : ℂ) := by
      have hmod : (j + 1 : Fin N).1 = (j.1 + 1) % N := by
        rw [Fin.val_add]; simp
      by_cases hwrap : j.1 + 1 < N
      · left
        rw [hmod, Nat.mod_eq_of_lt hwrap]
        push_cast; rfl
      · right
        have hj1 : j.1 + 1 = N := by omega
        rw [hmod, hj1, Nat.mod_self, Nat.cast_zero]
        have : (j.1 : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hj1
        rw [this, sub_self]
    rcases hval with hval | hval
    · rw [hval]
      have hexp : Complex.exp (-I * (2 * π * (j.1 : ℂ) / (N : ℂ))) *
          (-(t : ℂ) * Complex.exp (I * (Φ / (N : ℂ)))) *
          Complex.exp (I * (2 * π * ((j.1 : ℂ) + 1) / (N : ℂ))) =
          -(t : ℂ) * Complex.exp (-I * (2 * π * (j.1 : ℂ) / (N : ℂ)) +
            I * (Φ / (N : ℂ)) + I * (2 * π * ((j.1 : ℂ) + 1) / (N : ℂ))) := by
        rw [Complex.exp_add, Complex.exp_add]; ring
      rw [hexp]
      congr 2
      push_cast; field_simp [hN]; ring
    · rw [hval]
      have hexp : Complex.exp (-I * (2 * π * (j.1 : ℂ) / (N : ℂ))) *
          (-(t : ℂ) * Complex.exp (I * (Φ / (N : ℂ)))) *
          Complex.exp (I * (2 * π * ((j.1 : ℂ) + 1 - (N : ℂ)) / (N : ℂ))) =
          -(t : ℂ) * Complex.exp (-I * (2 * π * (j.1 : ℂ) / (N : ℂ)) +
            I * (Φ / (N : ℂ)) + I * (2 * π * ((j.1 : ℂ) + 1 - (N : ℂ)) / (N : ℂ))) := by
        rw [Complex.exp_add, Complex.exp_add]; ring
      rw [hexp]
      have h2pi : -I * (2 * π * (j.1 : ℂ) / (N : ℂ)) + I * (Φ / (N : ℂ)) +
          I * (2 * π * ((j.1 : ℂ) + 1 - (N : ℂ)) / (N : ℂ)) =
          I * (((Φ + 2 * π : ℝ) : ℂ) / (N : ℂ)) + (-1 : ℤ) * (2 * π * I) := by
        push_cast; field_simp [hN]; ring
      rw [h2pi, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hphase_bwd : j = k + 1 →
      Complex.exp (-I * (2 * π * (j.1 : ℂ) / (N : ℂ))) *
        (-(t : ℂ) * Complex.exp (-I * (Φ / (N : ℂ)))) *
        Complex.exp (I * (2 * π * (k.1 : ℂ) / (N : ℂ))) =
      -(t : ℂ) * Complex.exp (-I * (((Φ + 2 * π : ℝ) : ℂ) / (N : ℂ))) := by
    intro hjk
    subst hjk
    have hval : ((k + 1 : Fin N).1 : ℂ) = (k.1 : ℂ) + 1 ∨
        ((k + 1 : Fin N).1 : ℂ) = (k.1 : ℂ) + 1 - (N : ℂ) := by
      have hmod : (k + 1 : Fin N).1 = (k.1 + 1) % N := by
        rw [Fin.val_add]; simp
      by_cases hwrap : k.1 + 1 < N
      · left
        rw [hmod, Nat.mod_eq_of_lt hwrap]
        push_cast; rfl
      · right
        have hk1 : k.1 + 1 = N := by omega
        rw [hmod, hk1, Nat.mod_self, Nat.cast_zero]
        have : (k.1 : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hk1
        rw [this, sub_self]
    rcases hval with hval | hval
    · rw [hval]
      have hexp : Complex.exp (-I * (2 * π * ((k.1 : ℂ) + 1) / (N : ℂ))) *
          (-(t : ℂ) * Complex.exp (-I * (Φ / (N : ℂ)))) *
          Complex.exp (I * (2 * π * (k.1 : ℂ) / (N : ℂ))) =
          -(t : ℂ) * Complex.exp (-I * (2 * π * ((k.1 : ℂ) + 1) / (N : ℂ)) +
            -I * (Φ / (N : ℂ)) + I * (2 * π * (k.1 : ℂ) / (N : ℂ))) := by
        rw [Complex.exp_add, Complex.exp_add]; ring
      rw [hexp]
      congr 2
      push_cast; field_simp [hN]; ring
    · rw [hval]
      have hexp : Complex.exp (-I * (2 * π * ((k.1 : ℂ) + 1 - (N : ℂ)) / (N : ℂ))) *
          (-(t : ℂ) * Complex.exp (-I * (Φ / (N : ℂ)))) *
          Complex.exp (I * (2 * π * (k.1 : ℂ) / (N : ℂ))) =
          -(t : ℂ) * Complex.exp (-I * (2 * π * ((k.1 : ℂ) + 1 - (N : ℂ)) / (N : ℂ)) +
            -I * (Φ / (N : ℂ)) + I * (2 * π * (k.1 : ℂ) / (N : ℂ))) := by
        rw [Complex.exp_add, Complex.exp_add]; ring
      rw [hexp]
      have h2pi : -I * (2 * π * ((k.1 : ℂ) + 1 - (N : ℂ)) / (N : ℂ)) + -I * (Φ / (N : ℂ)) +
          I * (2 * π * (k.1 : ℂ) / (N : ℂ)) =
          -I * (((Φ + 2 * π : ℝ) : ℂ) / (N : ℂ)) + (1 : ℤ) * (2 * π * I) := by
        push_cast; field_simp [hN]; ring
      rw [h2pi, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [mul_add, mul_add, add_mul, add_mul]
  congr 1
  · congr 1
    · split_ifs with h
      · exact (hphase_fwd h).symm
      · simp
    · split_ifs with h
      · exact (hphase_bwd h).symm
      · simp
  · split_ifs with h
    · subst h
      rw [mul_comm _ (V j : ℂ), mul_assoc, ← Complex.exp_add]
      simp
    · simp

/-- **Byers-Yang theorem (partition function)**:
For the `N`-site tight-binding ring with magnetic flux `Φ`, the quantum partition function
`Z(Φ, β) = Tr(exp(-β H(Φ)))` is periodic in `Φ` with period `Φ₀ = 2π`. -/
theorem byers_yang_partition_function {N : ℕ} [NeZero N] (t Φ β : ℝ) (V : Fin N → ℝ) :
    Matrix.trace (NormedSpace.exp (-(β : ℂ) • tightBindingMatrix t (Φ + 2 * π) V)) =
      Matrix.trace (NormedSpace.exp (-(β : ℂ) • tightBindingMatrix t Φ V)) := by
  obtain ⟨hU1, hU2⟩ := discreteGaugeMatrix_unitary N
  let U := discreteGaugeMatrix N
  let u : (Matrix (Fin N) (Fin N) ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
  have hconj : -(β : ℂ) • tightBindingMatrix t (Φ + 2 * π) V =
      (↑(u⁻¹) : Matrix (Fin N) (Fin N) ℂ) * (-(β : ℂ) • tightBindingMatrix t Φ V) *
        (u : Matrix (Fin N) (Fin N) ℂ) := by
    rw [tightBindingMatrix_intertwine]
    change -(β : ℂ) • (Uᴴ * tightBindingMatrix t Φ V * U) =
      Uᴴ * (-(β : ℂ) • tightBindingMatrix t Φ V) * U
    simp
  rw [hconj]
  have hexp : NormedSpace.exp ((↑(u⁻¹) : Matrix (Fin N) (Fin N) ℂ) *
      (-(β : ℂ) • tightBindingMatrix t Φ V) * (u : Matrix (Fin N) (Fin N) ℂ)) =
      (↑(u⁻¹) : Matrix (Fin N) (Fin N) ℂ) *
        NormedSpace.exp (-(β : ℂ) • tightBindingMatrix t Φ V) * (u : Matrix (Fin N) (Fin N) ℂ) :=
    Matrix.exp_units_conj' u (-(β : ℂ) • tightBindingMatrix t Φ V)
  rw [hexp, Matrix.trace_mul_cycle, show ((u : Matrix (Fin N) (Fin N) ℂ) *
    (↑(u⁻¹) : Matrix (Fin N) (Fin N) ℂ)) = 1 from hU1, Matrix.one_mul]

end ByersYang
