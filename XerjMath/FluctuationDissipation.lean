module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace FluctuationDissipation

open scoped BigOperators

/-- Unnormalized Boltzmann weight `exp(-β (H₀(s) - h B(s)))` at inverse temperature `β`
and perturbation strength `h`. -/
noncomputable def weight {S : Type*} (H₀ B : S → ℝ) (β h : ℝ) (s : S) : ℝ :=
  Real.exp (-β * (H₀ s - h * B s))

/-- Partition function `Z(h) = ∑ s, exp(-β (H₀(s) - h B(s)))`. -/
noncomputable def partitionFn {S : Type*} [Fintype S] (H₀ B : S → ℝ) (β h : ℝ) : ℝ :=
  ∑ s : S, weight H₀ B β h s

/-- Ensemble expectation `⟨A⟩_h = Z(h)⁻¹ ∑ s, A(s) exp(-β (H₀(s) - h B(s)))`. -/
noncomputable def expectation {S : Type*} [Fintype S] (H₀ B : S → ℝ) (β h : ℝ) (A : S → ℝ) : ℝ :=
  (partitionFn H₀ B β h)⁻¹ * ∑ s : S, A s * weight H₀ B β h s

/-- Ensemble covariance `Cov_h(A₁, A₂) = ⟨A₁ A₂⟩_h - ⟨A₁⟩_h ⟨A₂⟩_h`. -/
noncomputable def cov {S : Type*} [Fintype S] (H₀ B : S → ℝ) (β h : ℝ) (A₁ A₂ : S → ℝ) : ℝ :=
  expectation H₀ B β h (fun s => A₁ s * A₂ s) -
    expectation H₀ B β h A₁ * expectation H₀ B β h A₂

/-- Ensemble variance `Var_h(A) = Cov_h(A, A)`. -/
noncomputable def var {S : Type*} [Fintype S] (H₀ B : S → ℝ) (β h : ℝ) (A : S → ℝ) : ℝ :=
  cov H₀ B β h A A

private lemma weight_pos {S : Type*} (H₀ B : S → ℝ) (β h : ℝ) (s : S) :
    0 < weight H₀ B β h s :=
  Real.exp_pos _

private lemma partitionFn_pos {S : Type*} [Fintype S] [Nonempty S]
    (H₀ B : S → ℝ) (β h : ℝ) :
    0 < partitionFn H₀ B β h :=
  Finset.sum_pos (fun s _ => weight_pos H₀ B β h s) Finset.univ_nonempty

private lemma hasDerivAt_weight {S : Type*} (H₀ B : S → ℝ) (β h : ℝ) (s : S) :
    HasDerivAt (fun x => weight H₀ B β x s) (β * B s * weight H₀ B β h s) h := by
  have hlin : HasDerivAt (fun x => -β * (H₀ s - x * B s)) (β * B s) h := by
    have hx : HasDerivAt (fun x : ℝ => x) 1 h := hasDerivAt_id h
    simpa using ((hasDerivAt_const h (H₀ s)).sub (hx.mul_const (B s))).const_mul (-β)
  simpa [weight, mul_comm] using hlin.exp

/-- **Static fluctuation-dissipation (susceptibility) theorem**:
For a finite Gibbs-Boltzmann ensemble with perturbed Hamiltonian `H(h) = H₀ - h B`,
`d/dh ⟨A⟩_h = β Cov_h(A, B)`. -/
theorem fluctuation_dissipation_static {S : Type*} [Fintype S] [Nonempty S]
    (H₀ B A : S → ℝ) (β h : ℝ) :
    HasDerivAt (fun x => expectation H₀ B β x A) (β * cov H₀ B β h A B) h := by
  have hZ : HasDerivAt (fun x => partitionFn H₀ B β x)
      (∑ s : S, β * B s * weight H₀ B β h s) h :=
    HasDerivAt.fun_sum fun s _ => hasDerivAt_weight H₀ B β h s
  have hN : HasDerivAt (fun x => ∑ s : S, A s * weight H₀ B β x s)
      (∑ s : S, A s * (β * B s * weight H₀ B β h s)) h :=
    HasDerivAt.fun_sum fun s _ => (hasDerivAt_weight H₀ B β h s).const_mul (A s)
  have hZ_ne : partitionFn H₀ B β h ≠ 0 := (partitionFn_pos H₀ B β h).ne'
  have hquot := hN.div hZ hZ_ne
  have heq : ((fun x => ∑ s : S, A s * weight H₀ B β x s) / fun x => partitionFn H₀ B β x) =
      (fun x => expectation H₀ B β x A) := by
    ext x
    simp [expectation, div_eq_inv_mul]
  rw [heq] at hquot
  convert hquot using 1
  simp only [cov, expectation]
  have h1 : (∑ s : S, A s * (β * B s * weight H₀ B β h s)) =
      β * ∑ s : S, A s * B s * weight H₀ B β h s := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  have h2 : (∑ s : S, β * B s * weight H₀ B β h s) =
      β * ∑ s : S, B s * weight H₀ B β h s := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [h1, h2]
  field_simp [hZ_ne]

/-- Ensemble variance is always non-negative (`Var_h(A) ≥ 0`), expressed as
`⟨(A - ⟨A⟩_h)²⟩_h ≥ 0`. -/
theorem var_eq_expectation_sq {S : Type*} [Fintype S] [Nonempty S]
    (H₀ B A : S → ℝ) (β h : ℝ) :
    var H₀ B β h A =
      expectation H₀ B β h (fun s => (A s - expectation H₀ B β h A) ^ 2) := by
  have hZ_ne : partitionFn H₀ B β h ≠ 0 := (partitionFn_pos H₀ B β h).ne'
  set μ := expectation H₀ B β h A
  have hμ : μ = (partitionFn H₀ B β h)⁻¹ * ∑ s : S, A s * weight H₀ B β h s := rfl
  simp only [var, cov, expectation]
  have hsum : (∑ s : S, (A s - μ) ^ 2 * weight H₀ B β h s) =
      (∑ s : S, A s * A s * weight H₀ B β h s) -
        2 * μ * (∑ s : S, A s * weight H₀ B β h s) +
        μ ^ 2 * partitionFn H₀ B β h := by
    have hterm : ∀ s : S, (A s - μ) ^ 2 * weight H₀ B β h s =
        A s * A s * weight H₀ B β h s - 2 * μ * (A s * weight H₀ B β h s) +
          μ ^ 2 * weight H₀ B β h s := fun s => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, partitionFn]
  rw [← hμ]
  change _ = (partitionFn H₀ B β h)⁻¹ * ∑ s : S, (A s - μ) ^ 2 * weight H₀ B β h s
  rw [hsum, hμ]
  simp only [sq]
  field_simp [hZ_ne]
  ring

/-- Non-negativity of variance: `0 ≤ Var_h(A)`. -/
theorem var_nonneg {S : Type*} [Fintype S] [Nonempty S]
    (H₀ B A : S → ℝ) (β h : ℝ) :
    0 ≤ var H₀ B β h A := by
  rw [var_eq_expectation_sq]
  refine mul_nonneg (inv_nonneg.mpr (partitionFn_pos H₀ B β h).le) ?_
  exact Finset.sum_nonneg fun s _ => mul_nonneg (sq_nonneg _) (weight_pos H₀ B β h s).le

/-- Self-susceptibility is non-negative (`d/dh ⟨B⟩_h = β Var_h(B) ≥ 0`) for `0 ≤ β`. -/
theorem susceptibility_self_nonneg {S : Type*} [Fintype S] [Nonempty S]
    (H₀ B : S → ℝ) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) :
    HasDerivAt (fun x => expectation H₀ B β x B) (β * var H₀ B β h B) h ∧
      0 ≤ β * var H₀ B β h B :=
  ⟨fluctuation_dissipation_static H₀ B B β h, mul_nonneg hβ (var_nonneg H₀ B B β h)⟩

/-- **Green-Kubo / Einstein-Smoluchowski relation** for overdamped / Ornstein-Uhlenbeck
velocity autocorrelation `C(t) = (k_B T / m) exp(-(γ / m) t)`:
the diffusion coefficient `D = ∫_{0}^{∞} C(t) dt` equals `k_B T / γ`. -/
theorem green_kubo_einstein_smoluchowski {kB T m γ : ℝ} (hm : 0 < m) (hγ : 0 < γ) :
    ∫ t in Set.Ioi (0 : ℝ), (kB * T / m) * Real.exp (-(γ / m) * t) = kB * T / γ := by
  have hrate : 0 < γ / m := div_pos hγ hm
  let g : ℝ → ℝ := fun t => -(γ / m)⁻¹ * Real.exp (-(γ / m) * t)
  have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-(γ / m) * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun x => -(γ / m) * x) (-(γ / m)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(γ / m))
    have hexp := (hlin.exp).const_mul (-(γ / m)⁻¹)
    convert hexp using 1
    field_simp [hrate.ne']
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun t : ℝ => -(γ / m) * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate) Filter.tendsto_id
    have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-(γ / m) * t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa [g] using hexp.const_mul (-(γ / m)⁻¹)
  have hint : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(γ / m) * t) = (γ / m)⁻¹ := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv
      (fun t _ => (Real.exp_pos _).le) hg_tendsto]
    simp [g]
  rw [MeasureTheory.integral_const_mul, hint]
  field_simp [hm.ne', hγ.ne']

end FluctuationDissipation
