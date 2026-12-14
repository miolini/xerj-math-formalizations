module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Positive Energy Theorem (Witten-Lichnerowicz Energy Identity)

Formalization of the integrated Witten-Lichnerowicz identity for a harmonic
spinor `ψ` (`D ψ = 0`) on an asymptotically flat Riemannian manifold `(M, μ)`:
from the pointwise Bochner-Lichnerowicz-Weitzenböck identity
`‖D ψ‖² = ‖∇ ψ‖² + (1/4) R ‖ψ‖² - div J` and the ADM boundary flux
`∫ div J dμ = E_ADM`, we deduce:
1. `E_ADM = ∫ (‖∇ ψ‖² + (1/4) R ‖ψ‖²) dμ`.
2. Nonnegativity `E_ADM ≥ 0` under the dominant energy condition `R ≥ 0`.
3. Rigidity: `E_ADM = 0` forces `∇ ψ = 0` and `R · ‖ψ‖² = 0` almost everywhere,
   and everywhere when the fields are continuous on a space with full support.
-/

@[expose] public section

namespace PositiveEnergyBochner

open MeasureTheory

/-- Integrated Witten-Lichnerowicz identity: for a harmonic spinor `Dψ = 0`
satisfying `‖Dψ x‖² = ‖∇ψ x‖² + (1/4) R x ‖ψ x‖² - divJ x` and `∫ divJ = E_ADM`,
the ADM energy equals `∫ (‖∇ψ x‖² + (1/4) R x ‖ψ x‖²) ∂μ`. -/
theorem witten_lichnerowicz_identity
    {M S V W : Type*} [MeasurableSpace M] {μ : Measure M}
    [NormedAddCommGroup S] [NormedAddCommGroup V] [NormedAddCommGroup W]
    {ψ : M → S} {nablaPsi : M → V} {diracPsi : M → W} {R divJ : M → ℝ} {E_ADM : ℝ}
    (h_lichnerowicz : ∀ x, ‖diracPsi x‖ ^ 2 =
      ‖nablaPsi x‖ ^ 2 + (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2 - divJ x)
    (h_harmonic : ∀ x, diracPsi x = 0)
    (h_adm : ∫ x, divJ x ∂μ = E_ADM) :
    E_ADM = ∫ x, (‖nablaPsi x‖ ^ 2 + (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2) ∂μ := by
  have h_eq : divJ = fun x => ‖nablaPsi x‖ ^ 2 + (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2 := by
    ext x
    have hL := h_lichnerowicz x
    rw [h_harmonic x, norm_zero, zero_pow two_ne_zero] at hL
    linarith
  rw [← h_adm, h_eq]

/-- Positive energy nonnegativity: under the dominant energy condition `R ≥ 0`,
if the energy density `‖∇ψ‖² + (1/4) R ‖ψ‖²` is integrable, then `E_ADM ≥ 0`. -/
theorem positive_energy_nonneg
    {M S V W : Type*} [MeasurableSpace M] {μ : Measure M}
    [NormedAddCommGroup S] [NormedAddCommGroup V] [NormedAddCommGroup W]
    {ψ : M → S} {nablaPsi : M → V} {diracPsi : M → W} {R divJ : M → ℝ} {E_ADM : ℝ}
    (h_lichnerowicz : ∀ x, ‖diracPsi x‖ ^ 2 =
      ‖nablaPsi x‖ ^ 2 + (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2 - divJ x)
    (h_harmonic : ∀ x, diracPsi x = 0)
    (h_adm : ∫ x, divJ x ∂μ = E_ADM)
    (hR : ∀ x, 0 ≤ R x) :
    0 ≤ E_ADM := by
  rw [witten_lichnerowicz_identity h_lichnerowicz h_harmonic h_adm]
  apply integral_nonneg
  intro x
  exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (hR x)) (sq_nonneg _))

/-- Positive energy rigidity (almost everywhere): under `R ≥ 0` and integrability
of the energy density, `E_ADM = 0` forces `∇ψ = 0` and `R · ‖ψ‖² = 0` almost everywhere. -/
theorem positive_energy_rigidity_ae
    {M S V W : Type*} [MeasurableSpace M] {μ : Measure M}
    [NormedAddCommGroup S] [NormedAddCommGroup V] [NormedAddCommGroup W]
    {ψ : M → S} {nablaPsi : M → V} {diracPsi : M → W} {R divJ : M → ℝ} {E_ADM : ℝ}
    (h_lichnerowicz : ∀ x, ‖diracPsi x‖ ^ 2 =
      ‖nablaPsi x‖ ^ 2 + (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2 - divJ x)
    (h_harmonic : ∀ x, diracPsi x = 0)
    (h_adm : ∫ x, divJ x ∂μ = E_ADM)
    (h_int : Integrable (fun x => ‖nablaPsi x‖ ^ 2 + (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2) μ)
    (hR : ∀ x, 0 ≤ R x)
    (hE0 : E_ADM = 0) :
    (∀ᵐ x ∂μ, nablaPsi x = 0) ∧ (∀ᵐ x ∂μ, R x * ‖ψ x‖ ^ 2 = 0) := by
  have h_int_zero : ∫ x, (‖nablaPsi x‖ ^ 2 + (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2) ∂μ = 0 := by
    rw [← witten_lichnerowicz_identity h_lichnerowicz h_harmonic h_adm, hE0]
  have h_nonneg : 0 ≤ᵐ[μ] fun x => ‖nablaPsi x‖ ^ 2 + (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2 := by
    filter_upwards with x
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (hR x)) (sq_nonneg _))
  have h_ae_zero :
      (fun x => ‖nablaPsi x‖ ^ 2 + (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae h_nonneg h_int).mp h_int_zero
  constructor
  · filter_upwards [h_ae_zero] with x hx
    have h1 : 0 ≤ ‖nablaPsi x‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (hR x)) (sq_nonneg _)
    have hx' : ‖nablaPsi x‖ ^ 2 + (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2 = 0 := hx
    have h_sq : ‖nablaPsi x‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_sq)
  · filter_upwards [h_ae_zero] with x hx
    have h1 : 0 ≤ ‖nablaPsi x‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (hR x)) (sq_nonneg _)
    have hx' : ‖nablaPsi x‖ ^ 2 + (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2 = 0 := hx
    linarith

/-- Positive energy rigidity (everywhere on continuous fields): if `μ` gives positive
measure to nonempty open sets and `∇ψ`, `R`, `ψ` are continuous, then `E_ADM = 0`
forces `∇ψ x = 0` and `R x * ‖ψ x‖² = 0` for all `x`. -/
theorem positive_energy_rigidity_continuous
    {M S V W : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [μ.IsOpenPosMeasure]
    [NormedAddCommGroup S] [NormedAddCommGroup V] [NormedAddCommGroup W]
    {ψ : M → S} {nablaPsi : M → V} {diracPsi : M → W} {R divJ : M → ℝ} {E_ADM : ℝ}
    (h_lichnerowicz : ∀ x, ‖diracPsi x‖ ^ 2 =
      ‖nablaPsi x‖ ^ 2 + (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2 - divJ x)
    (h_harmonic : ∀ x, diracPsi x = 0)
    (h_adm : ∫ x, divJ x ∂μ = E_ADM)
    (h_int : Integrable (fun x => ‖nablaPsi x‖ ^ 2 + (1 / 4 : ℝ) * R x * ‖ψ x‖ ^ 2) μ)
    (hR : ∀ x, 0 ≤ R x)
    (hE0 : E_ADM = 0)
    (h_cont_nabla : Continuous nablaPsi)
    (h_cont_R : Continuous R)
    (h_cont_psi : Continuous ψ) :
    (∀ x, nablaPsi x = 0) ∧ (∀ x, R x * ‖ψ x‖ ^ 2 = 0) := by
  obtain ⟨h_ae_nabla, h_ae_R⟩ :=
    positive_energy_rigidity_ae h_lichnerowicz h_harmonic h_adm h_int hR hE0
  constructor
  · have h_eq : nablaPsi = fun _ => 0 :=
      Continuous.ae_eq_iff_eq μ h_cont_nabla continuous_const |>.mp h_ae_nabla
    exact congrFun h_eq
  · have h_cont_prod : Continuous (fun x => R x * ‖ψ x‖ ^ 2) :=
      h_cont_R.mul ((h_cont_psi.norm).pow 2)
    have h_eq : (fun x => R x * ‖ψ x‖ ^ 2) = fun _ => 0 :=
      Continuous.ae_eq_iff_eq μ h_cont_prod continuous_const |>.mp h_ae_R
    exact congrFun h_eq

end PositiveEnergyBochner

end
