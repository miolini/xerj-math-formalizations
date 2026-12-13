module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

namespace HohenbergKohn

open MeasureTheory Complex
open scoped InnerProductSpace

section Abstract

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
variable {X : Type*} [MeasurableSpace X]

/-- Energy expectation value `⟨ψ, (H₀ + V v) ψ⟩` (real part) for a state `ψ`. -/
noncomputable def energyExpectation (H₀ : ℋ →ₗ[ℂ] ℋ) (V : (X → ℝ) → ℋ →ₗ[ℂ] ℋ)
    (v : X → ℝ) (ψ : ℋ) : ℝ :=
  (⟪ψ, (H₀ + V v) ψ⟫_ℂ).re

/-- A state `ψ` is a ground state of `H₀ + V v` with energy `E` if `‖ψ‖ = 1`,
`(H₀ + V v) ψ = E • ψ`, and `E` minimizes the Rayleigh-Ritz energy expectation over all
normalized states. -/
def IsGroundState (H₀ : ℋ →ₗ[ℂ] ℋ) (V : (X → ℝ) → ℋ →ₗ[ℂ] ℋ)
    (v : X → ℝ) (ψ : ℋ) (E : ℝ) : Prop :=
  ‖ψ‖ = 1 ∧ (H₀ + V v) ψ = (E : ℂ) • ψ ∧
    ∀ φ : ℋ, ‖φ‖ = 1 → E ≤ energyExpectation H₀ V v φ

/-- Non-degeneracy of a ground state `ψ` of `H₀ + V v`: any normalized state `φ` achieving
the ground-state energy `E` is a complex scalar multiple of `ψ`. -/
def IsNonDegenerateGroundState (H₀ : ℋ →ₗ[ℂ] ℋ) (V : (X → ℝ) → ℋ →ₗ[ℂ] ℋ)
    (v : X → ℝ) (ψ : ℋ) (E : ℝ) : Prop :=
  IsGroundState H₀ V v ψ E ∧
    ∀ φ : ℋ, ‖φ‖ = 1 → energyExpectation H₀ V v φ = E → ∃ c : ℂ, φ = c • ψ

/-- The Levy-Lieb universal density functional:
`F(ρ) = inf { ⟨ψ, H₀ ψ⟩ | ‖ψ‖ = 1 ∧ density ψ = ρ }`. -/
noncomputable def levyLieb (H₀ : ℋ →ₗ[ℂ] ℋ) (density : ℋ → X → ℝ) (ρ : X → ℝ) : ℝ :=
  sInf { e : ℝ | ∃ ψ : ℋ, ‖ψ‖ = 1 ∧ density ψ = ρ ∧ (⟪ψ, H₀ ψ⟫_ℂ).re = e }

/-- Ground-state energy `E₀(v) = inf { ⟨ψ, (H₀ + V v) ψ⟩ | ‖ψ‖ = 1 }`. -/
noncomputable def groundStateEnergy (H₀ : ℋ →ₗ[ℂ] ℋ) (V : (X → ℝ) → ℋ →ₗ[ℂ] ℋ)
    (v : X → ℝ) : ℝ :=
  sInf { e : ℝ | ∃ ψ : ℋ, ‖ψ‖ = 1 ∧ energyExpectation H₀ V v ψ = e }

lemma energyExpectation_eq_add (H₀ : ℋ →ₗ[ℂ] ℋ) (V : (X → ℝ) → ℋ →ₗ[ℂ] ℋ)
    (μ : Measure X) (density : ℋ → X → ℝ)
    (hV : ∀ (v : X → ℝ) (ψ : ℋ), (⟪ψ, V v ψ⟫_ℂ).re = ∫ x, v x * density ψ x ∂μ)
    (v : X → ℝ) (ψ : ℋ) :
    energyExpectation H₀ V v ψ = (⟪ψ, H₀ ψ⟫_ℂ).re + ∫ x, v x * density ψ x ∂μ := by
  unfold energyExpectation
  simp only [LinearMap.add_apply, inner_add_right, Complex.add_re]
  rw [hV v ψ]

omit [MeasurableSpace X] in
lemma energyExpectation_groundState (H₀ : ℋ →ₗ[ℂ] ℋ) (V : (X → ℝ) → ℋ →ₗ[ℂ] ℋ)
    {v : X → ℝ} {ψ : ℋ} {E : ℝ} (hψ : IsGroundState H₀ V v ψ E) :
    energyExpectation H₀ V v ψ = E := by
  unfold energyExpectation
  rw [hψ.2.1, inner_smul_right, inner_self_eq_norm_sq_to_K]
  have hnorm : ‖ψ‖ = 1 := hψ.1
  simp [hnorm]

/-- **Rayleigh-Ritz strict inequality / First Hohenberg-Kohn core lemma**:
If `ψ₁` and `ψ₂` are non-degenerate ground states of `H₀ + V v₁` and `H₀ + V v₂`
with the same electron density `density ψ₁ = density ψ₂`, then `ψ₁` and `ψ₂` must be
proportional (`∃ c : ℂ, ‖c‖ = 1 ∧ ψ₂ = c • ψ₁`), and hence `ψ₁` is an eigenstate of
`V v₁ - V v₂` with eigenvalue `E₁ - E₂`. -/
theorem hohenberg_kohn_first_eigenstate
    (H₀ : ℋ →ₗ[ℂ] ℋ) (V : (X → ℝ) → ℋ →ₗ[ℂ] ℋ) (μ : Measure X) (density : ℋ → X → ℝ)
    (hV : ∀ (v : X → ℝ) (ψ : ℋ), (⟪ψ, V v ψ⟫_ℂ).re = ∫ x, v x * density ψ x ∂μ)
    {v₁ v₂ : X → ℝ} {ψ₁ ψ₂ : ℋ} {E₁ E₂ : ℝ}
    (h₁ : IsNonDegenerateGroundState H₀ V v₁ ψ₁ E₁)
    (h₂ : IsNonDegenerateGroundState H₀ V v₂ ψ₂ E₂)
    (hρ : density ψ₁ = density ψ₂) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ ψ₂ = c • ψ₁) ∧
      (V v₁ - V v₂) ψ₁ = ((E₁ - E₂ : ℝ) : ℂ) • ψ₁ := by
  have hE₁ : energyExpectation H₀ V v₁ ψ₁ = E₁ := energyExpectation_groundState H₀ V h₁.1
  have hE₂ : energyExpectation H₀ V v₂ ψ₂ = E₂ := energyExpectation_groundState H₀ V h₂.1
  have hle₁ : E₁ ≤ energyExpectation H₀ V v₁ ψ₂ := h₁.1.2.2 ψ₂ h₂.1.1
  have hle₂ : E₂ ≤ energyExpectation H₀ V v₂ ψ₁ := h₂.1.2.2 ψ₁ h₁.1.1
  have hprop : ∃ c : ℂ, ψ₂ = c • ψ₁ := by
    by_contra hnot
    have hlt₁ : E₁ < energyExpectation H₀ V v₁ ψ₂ := by
      refine lt_of_le_of_ne hle₁ ?_
      intro heq
      exact hnot (h₁.2 ψ₂ h₂.1.1 heq.symm)
    have hlt₂ : E₂ < energyExpectation H₀ V v₂ ψ₁ := by
      refine lt_of_le_of_ne hle₂ ?_
      intro heq
      rcases h₂.2 ψ₁ h₁.1.1 heq.symm with ⟨d, hd⟩
      have hd0 : d ≠ 0 := by
        intro hd0
        rw [hd0, zero_smul] at hd
        have := h₁.1.1
        rw [hd, norm_zero] at this
        norm_num at this
      refine hnot ⟨d⁻¹, ?_⟩
      rw [hd, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    have hsum_lt : E₁ + E₂ < energyExpectation H₀ V v₁ ψ₂ + energyExpectation H₀ V v₂ ψ₁ :=
      add_lt_add hlt₁ hlt₂
    have hexp₁ : energyExpectation H₀ V v₁ ψ₂ =
        E₂ + ∫ x, v₁ x * density ψ₁ x ∂μ - ∫ x, v₂ x * density ψ₁ x ∂μ := by
      rw [energyExpectation_eq_add H₀ V μ density hV v₁ ψ₂]
      have h2eq : (⟪ψ₂, H₀ ψ₂⟫_ℂ).re = E₂ - ∫ x, v₂ x * density ψ₂ x ∂μ := by
        have := hE₂
        rw [energyExpectation_eq_add H₀ V μ density hV v₂ ψ₂] at this
        linarith
      rw [h2eq, hρ]
      ring
    have hexp₂ : energyExpectation H₀ V v₂ ψ₁ =
        E₁ + ∫ x, v₂ x * density ψ₁ x ∂μ - ∫ x, v₁ x * density ψ₁ x ∂μ := by
      rw [energyExpectation_eq_add H₀ V μ density hV v₂ ψ₁]
      have h1eq : (⟪ψ₁, H₀ ψ₁⟫_ℂ).re = E₁ - ∫ x, v₁ x * density ψ₁ x ∂μ := by
        have := hE₁
        rw [energyExpectation_eq_add H₀ V μ density hV v₁ ψ₁] at this
        linarith
      rw [h1eq]
      ring
    rw [hexp₁, hexp₂] at hsum_lt
    linarith
  rcases hprop with ⟨c, hc⟩
  have hcnorm : ‖c‖ = 1 := by
    have hnorm2 := h₂.1.1
    rw [hc, norm_smul, h₁.1.1, mul_one] at hnorm2
    exact hnorm2
  have hc0 : c ≠ 0 := by
    intro hc0
    rw [hc0, norm_zero] at hcnorm
    norm_num at hcnorm
  refine ⟨⟨c, hcnorm, hc⟩, ?_⟩
  have hH1 : (H₀ + V v₁) ψ₁ = (E₁ : ℂ) • ψ₁ := h₁.1.2.1
  have hH2 : (H₀ + V v₂) ψ₁ = (E₂ : ℂ) • ψ₁ := by
    have h2 := h₂.1.2.1
    rw [hc, map_smul, smul_comm (E₂ : ℂ) c ψ₁] at h2
    have h2' := congrArg (fun x => c⁻¹ • x) h2
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul, one_smul] at h2'
    exact h2'
  have hsub := congrArg₂ (· - ·) hH1 hH2
  simp only [LinearMap.add_apply, LinearMap.sub_apply] at hsub ⊢
  calc
    V v₁ ψ₁ - V v₂ ψ₁ = (H₀ ψ₁ + V v₁ ψ₁) - (H₀ ψ₁ + V v₂ ψ₁) := by abel
    _ = (E₁ : ℂ) • ψ₁ - (E₂ : ℂ) • ψ₁ := hsub
    _ = ((E₁ - E₂ : ℝ) : ℂ) • ψ₁ := by
      rw [Complex.ofReal_sub, sub_smul]

/-- **First Hohenberg-Kohn theorem (abstract potential uniqueness)**:
Under the hypotheses of `hohenberg_kohn_first_eigenstate`, if `V` is additive in the potential
and any eigenstate property `(V (v₁ - v₂)) ψ₁ = (ΔE : ℂ) • ψ₁` forces `v₁ - v₂` to equal
the constant `ΔE` almost everywhere, then `v₁` and `v₂` differ only by a constant `μ`-a.e. -/
theorem hohenberg_kohn_first
    (H₀ : ℋ →ₗ[ℂ] ℋ) (V : (X → ℝ) → ℋ →ₗ[ℂ] ℋ) (μ : Measure X) (density : ℋ → X → ℝ)
    (hV : ∀ (v : X → ℝ) (ψ : ℋ), (⟪ψ, V v ψ⟫_ℂ).re = ∫ x, v x * density ψ x ∂μ)
    (hV_sub : ∀ (v₁ v₂ : X → ℝ), V v₁ - V v₂ = V (v₁ - v₂))
    (hV_const : ∀ (u : X → ℝ) (ψ : ℋ) (c : ℝ),
      ‖ψ‖ = 1 → V u ψ = (c : ℂ) • ψ → ∀ᵐ x ∂μ, u x = c)
    {v₁ v₂ : X → ℝ} {ψ₁ ψ₂ : ℋ} {E₁ E₂ : ℝ}
    (h₁ : IsNonDegenerateGroundState H₀ V v₁ ψ₁ E₁)
    (h₂ : IsNonDegenerateGroundState H₀ V v₂ ψ₂ E₂)
    (hρ : density ψ₁ = density ψ₂) :
    ∃ c : ℝ, ∀ᵐ x ∂μ, v₁ x - v₂ x = c := by
  have heig := (hohenberg_kohn_first_eigenstate H₀ V μ density hV h₁ h₂ hρ).2
  rw [hV_sub] at heig
  exact ⟨E₁ - E₂, hV_const (v₁ - v₂) ψ₁ (E₁ - E₂) h₁.1.1 heig⟩

/-- **Second Hohenberg-Kohn theorem (variational inequality)**:
For any `N`-representable density `ρ`, the ground-state energy `E₀(v)` satisfies
`E₀(v) ≤ F(ρ) + ∫ v ρ dμ`. -/
theorem hohenberg_kohn_second_le
    (H₀ : ℋ →ₗ[ℂ] ℋ) (V : (X → ℝ) → ℋ →ₗ[ℂ] ℋ) (μ : Measure X) (density : ℋ → X → ℝ)
    (hV : ∀ (v : X → ℝ) (ψ : ℋ), (⟪ψ, V v ψ⟫_ℂ).re = ∫ x, v x * density ψ x ∂μ)
    (v : X → ℝ) (ρ : X → ℝ)
    (hbdd : BddBelow { e : ℝ | ∃ ψ : ℋ, ‖ψ‖ = 1 ∧ energyExpectation H₀ V v ψ = e })
    (hrep : ∃ ψ : ℋ, ‖ψ‖ = 1 ∧ density ψ = ρ) :
    groundStateEnergy H₀ V v ≤ levyLieb H₀ density ρ + ∫ x, v x * ρ x ∂μ := by
  have hle : groundStateEnergy H₀ V v - ∫ x, v x * ρ x ∂μ ≤ levyLieb H₀ density ρ := by
    unfold levyLieb
    refine le_csInf ?_ ?_
    · rcases hrep with ⟨ψ, hnorm, hρ⟩
      exact ⟨(⟪ψ, H₀ ψ⟫_ℂ).re, ψ, hnorm, hρ, rfl⟩
    · rintro e ⟨ψ, hnorm, hρ, rfl⟩
      rw [sub_le_iff_le_add]
      have hmem : (⟪ψ, H₀ ψ⟫_ℂ).re + ∫ x, v x * ρ x ∂μ ∈
          { e : ℝ | ∃ φ : ℋ, ‖φ‖ = 1 ∧ energyExpectation H₀ V v φ = e } := by
        refine ⟨ψ, hnorm, ?_⟩
        rw [energyExpectation_eq_add H₀ V μ density hV v ψ, hρ]
      exact csInf_le hbdd hmem
  linarith

/-- **Second Hohenberg-Kohn theorem (variational equality at the ground-state density)**:
If `ψ₀` is a ground state of `H₀ + V v` with energy `E₀` and density `ρ₀ = density ψ₀`,
then `E₀(v) = F(ρ₀) + ∫ v ρ₀ dμ = E₀`. -/
theorem hohenberg_kohn_second_eq
    (H₀ : ℋ →ₗ[ℂ] ℋ) (V : (X → ℝ) → ℋ →ₗ[ℂ] ℋ) (μ : Measure X) (density : ℋ → X → ℝ)
    (hV : ∀ (v : X → ℝ) (ψ : ℋ), (⟪ψ, V v ψ⟫_ℂ).re = ∫ x, v x * density ψ x ∂μ)
    {v : X → ℝ} {ψ₀ : ℋ} {E₀ : ℝ} (hψ₀ : IsGroundState H₀ V v ψ₀ E₀) :
    groundStateEnergy H₀ V v = E₀ ∧
      levyLieb H₀ density (density ψ₀) + ∫ x, v x * density ψ₀ x ∂μ = E₀ := by
  have hE₀ : energyExpectation H₀ V v ψ₀ = E₀ := energyExpectation_groundState H₀ V hψ₀
  have hbdd : BddBelow { e : ℝ | ∃ ψ : ℋ, ‖ψ‖ = 1 ∧ energyExpectation H₀ V v ψ = e } := by
    refine ⟨E₀, ?_⟩
    rintro e ⟨ψ, hnorm, rfl⟩
    exact hψ₀.2.2 ψ hnorm
  have hgs : groundStateEnergy H₀ V v = E₀ := by
    unfold groundStateEnergy
    refine le_antisymm ?_ ?_
    · exact csInf_le hbdd ⟨ψ₀, hψ₀.1, hE₀⟩
    · refine le_csInf ⟨E₀, ψ₀, hψ₀.1, hE₀⟩ ?_
      rintro e ⟨ψ, hnorm, rfl⟩
      exact hψ₀.2.2 ψ hnorm
  have hle_top : E₀ ≤ levyLieb H₀ density (density ψ₀) + ∫ x, v x * density ψ₀ x ∂μ := by
    rw [← hgs]
    exact hohenberg_kohn_second_le H₀ V μ density hV v (density ψ₀) hbdd ⟨ψ₀, hψ₀.1, rfl⟩
  have hle_bot : levyLieb H₀ density (density ψ₀) + ∫ x, v x * density ψ₀ x ∂μ ≤ E₀ := by
    have hbdd_F : BddBelow { e : ℝ | ∃ ψ : ℋ, ‖ψ‖ = 1 ∧ density ψ = density ψ₀ ∧
        (⟪ψ, H₀ ψ⟫_ℂ).re = e } := by
      refine ⟨E₀ - ∫ x, v x * density ψ₀ x ∂μ, ?_⟩
      rintro e ⟨ψ, hnorm, hρ, rfl⟩
      rw [sub_le_iff_le_add, ← hρ, ← energyExpectation_eq_add H₀ V μ density hV v ψ]
      exact hψ₀.2.2 ψ hnorm
    have hF_le : levyLieb H₀ density (density ψ₀) ≤ (⟪ψ₀, H₀ ψ₀⟫_ℂ).re := by
      unfold levyLieb
      exact csInf_le hbdd_F ⟨ψ₀, hψ₀.1, rfl, rfl⟩
    have hsum : (⟪ψ₀, H₀ ψ₀⟫_ℂ).re + ∫ x, v x * density ψ₀ x ∂μ = E₀ := by
      rw [← energyExpectation_eq_add H₀ V μ density hV v ψ₀, hE₀]
    linarith
  exact ⟨hgs, le_antisymm hle_bot hle_top⟩

end Abstract

section FiniteSite

/-- On the finite-site Hilbert space `EuclideanSpace ℂ (Fin n)`, the multiplication operator
associated to a real potential `v : Fin n → ℝ`. -/
noncomputable def sitePotentialOp {n : ℕ} (v : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun ψ := WithLp.toLp 2 (fun i => (v i : ℂ) * ψ i)
  map_add' ψ φ := by
    ext i
    simp [mul_add]
  map_smul' c ψ := by
    ext i
    simp [mul_left_comm]

/-- Electron density at site `i` for `ψ : EuclideanSpace ℂ (Fin n)`: `ρ_i(ψ) = ‖ψ_i‖^2`. -/
noncomputable def siteDensity {n : ℕ} (ψ : EuclideanSpace ℂ (Fin n)) (i : Fin n) : ℝ :=
  ‖ψ i‖ ^ 2

lemma sitePotentialOp_expectation {n : ℕ} (v : Fin n → ℝ) (ψ : EuclideanSpace ℂ (Fin n)) :
    (⟪ψ, sitePotentialOp v ψ⟫_ℂ).re =
      ∫ i, v i * siteDensity ψ i ∂(Measure.count : Measure (Fin n)) := by
  have hsum : (⟪ψ, sitePotentialOp v ψ⟫_ℂ).re = ∑ i : Fin n, v i * siteDensity ψ i := by
    rw [PiLp.inner_apply]
    simp only [Complex.re_sum, sitePotentialOp, LinearMap.coe_mk, AddHom.coe_mk,
      RCLike.inner_apply, siteDensity]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : (v i : ℂ) * ψ i * starRingEnd ℂ (ψ i) =
        (v i : ℂ) * (ψ i * starRingEnd ℂ (ψ i)) := by ring
    rw [hmul, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hsum]
  simp

/-- **First Hohenberg-Kohn theorem (finite-site concrete model)**:
On `EuclideanSpace ℂ (Fin n)`, if `ψ₁, ψ₂` are non-degenerate ground states of
`H₀ + sitePotentialOp v₁` and `H₀ + sitePotentialOp v₂` with the same site density
`siteDensity ψ₁ = siteDensity ψ₂`, and `ψ₁` is nonvanishing on all sites, then `v₁` and `v₂`
differ by a constant `c : ℝ` (`∀ i, v₁ i - v₂ i = c`). -/
theorem hohenberg_kohn_first_finiteSite {n : ℕ}
    (H₀ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    {v₁ v₂ : Fin n → ℝ} {ψ₁ ψ₂ : EuclideanSpace ℂ (Fin n)} {E₁ E₂ : ℝ}
    (h₁ : IsNonDegenerateGroundState H₀ sitePotentialOp v₁ ψ₁ E₁)
    (h₂ : IsNonDegenerateGroundState H₀ sitePotentialOp v₂ ψ₂ E₂)
    (hρ : siteDensity ψ₁ = siteDensity ψ₂)
    (hpos : ∀ i : Fin n, ψ₁ i ≠ 0) :
    ∃ c : ℝ, ∀ i : Fin n, v₁ i - v₂ i = c := by
  have heig := (hohenberg_kohn_first_eigenstate H₀ sitePotentialOp Measure.count siteDensity
    sitePotentialOp_expectation h₁ h₂ hρ).2
  refine ⟨E₁ - E₂, fun i => ?_⟩
  have hi := congrFun (congrArg WithLp.ofLp heig) i
  simp only [LinearMap.sub_apply, sitePotentialOp, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hi
  have hsub : ((v₁ i - v₂ i : ℝ) : ℂ) * ψ₁ i = ((E₁ - E₂ : ℝ) : ℂ) * ψ₁ i := by
    rw [Complex.ofReal_sub, sub_mul]
    exact hi
  have hC : ((v₁ i - v₂ i : ℝ) : ℂ) = ((E₁ - E₂ : ℝ) : ℂ) := mul_right_cancel₀ (hpos i) hsub
  exact Complex.ofReal_injective hC

end FiniteSite

end HohenbergKohn
