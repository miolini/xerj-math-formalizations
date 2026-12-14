module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Supersymmetry Nonrenormalization Theorems (Seiberg Holomorphy)

Formalization of Seiberg's holomorphy and `U(1)_R × U(1)_F` selection-rule
nonrenormalization theorem for the 4D `N = 1` Wess-Zumino superpotential
`W_tree(Φ, m, λ) = (1/2) m Φ² + (1/3) λ Φ³`.

Variables are indexed by `Fin 3`:
- `0`: chiral superfield `Φ` with spurion charges `(q_R, q_F) = (1, 1)`
- `1`: mass parameter `m` with spurion charges `(q_R, q_F) = (0, -2)`
- `2`: Yukawa coupling `λ` with spurion charges `(q_R, q_F) = (-1, -3)`

Any formal power series `W_eff` in `(Φ, m, λ)` carrying `U(1)_R × U(1)_F`
charge `(2, 0)` can only have nonzero coefficients at `(2, 1, 0)` (i.e. `m Φ²`)
and `(3, 0, 1)` (i.e. `λ Φ³`). Agreeing with `W_tree` at `λ = 0` and at
`m = 0` therefore forces `W_eff = W_tree` to all orders in perturbation theory.
-/

@[expose] public section

namespace SusyNonrenormalization

/-- Exponent vector for the `(2, 1, 0)` monomial `m Φ²`. -/
noncomputable def expMass : Fin 3 →₀ ℕ :=
  Finsupp.single 0 2 + Finsupp.single 1 1

/-- Exponent vector for the `(3, 0, 1)` monomial `λ Φ³`. -/
noncomputable def expYukawa : Fin 3 →₀ ℕ :=
  Finsupp.single 0 3 + Finsupp.single 2 1

/-- `U(1)_R` charge of a monomial `Φ^{e 0} m^{e 1} λ^{e 2}` under
`(q_R(Φ), q_R(m), q_R(λ)) = (1, 0, -1)`. -/
def qR (e : Fin 3 →₀ ℕ) : ℤ :=
  (e 0 : ℤ) - (e 2 : ℤ)

/-- `U(1)_F` flavor charge of a monomial `Φ^{e 0} m^{e 1} λ^{e 2}` under
`(q_F(Φ), q_F(m), q_F(λ)) = (1, -2, -3)`. -/
def qF (e : Fin 3 →₀ ℕ) : ℤ :=
  (e 0 : ℤ) - 2 * (e 1 : ℤ) - 3 * (e 2 : ℤ)

@[simp]
lemma qR_expMass : qR expMass = 2 := by
  simp [qR, expMass]

@[simp]
lemma qF_expMass : qF expMass = 0 := by
  simp [qF, expMass]

@[simp]
lemma qR_expYukawa : qR expYukawa = 2 := by
  simp [qR, expYukawa]

@[simp]
lemma qF_expYukawa : qF expYukawa = 0 := by
  simp [qF, expYukawa]

lemma expMass_ne_expYukawa : expMass ≠ expYukawa := by
  intro h
  have h1 := congrArg (fun f => f 1) h
  simp [expMass, expYukawa] at h1

/-- Seiberg's exponent selection rule: a monomial `Φ^a m^b λ^c` (`a, b, c : ℕ`)
has `q_R = 2` and `q_F = 0` if and only if `(a, b, c) = (2, 1, 0)` or `(3, 0, 1)`. -/
theorem seiberg_exponent_classification (e : Fin 3 →₀ ℕ) :
    (qR e = 2 ∧ qF e = 0) ↔ e = expMass ∨ e = expYukawa := by
  constructor
  · rintro ⟨hR, hF⟩
    have hR' : (e 0 : ℤ) - (e 2 : ℤ) = 2 := hR
    have hF' : (e 0 : ℤ) - 2 * (e 1 : ℤ) - 3 * (e 2 : ℤ) = 0 := hF
    have hbc : e 1 + e 2 = 1 := by omega
    have hb_or : (e 1 = 1 ∧ e 2 = 0) ∨ (e 1 = 0 ∧ e 2 = 1) := by omega
    rcases hb_or with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · left
      have ha : e 0 = 2 := by omega
      ext i
      fin_cases i <;> simp [expMass, ha, hb, hc]
    · right
      have ha : e 0 = 3 := by omega
      ext i
      fin_cases i <;> simp [expYukawa, ha, hb, hc]
  · rintro (rfl | rfl)
    · exact ⟨qR_expMass, qF_expMass⟩
    · exact ⟨qR_expYukawa, qF_expYukawa⟩

/-- Continuous `U(1)_R × U(1)_F` equivariance at the coefficient level over `ℂ`:
if `c * exp(i * (α * (qR e - 2) + β * qF e)) = c` for all `α, β : ℝ`,
then `c = 0` whenever `(qR e, qF e) ≠ (2, 0)`. -/
theorem u1_equivariant_coeff_eq_zero {c : ℂ} {e : Fin 3 →₀ ℕ}
    (h_inv : ∀ α β : ℝ,
      c * Complex.exp (Complex.I * ((α : ℂ) * ((qR e : ℂ) - 2) + (β : ℂ) * (qF e : ℂ))) = c)
    (hne : qR e ≠ 2 ∨ qF e ≠ 0) : c = 0 := by
  by_contra hc
  have h1 : ∀ α β : ℝ,
      Complex.exp (Complex.I * ((α : ℂ) * ((qR e : ℂ) - 2) + (β : ℂ) * (qF e : ℂ))) = 1 := by
    intro α β
    exact mul_left_cancel₀ hc (by simpa [mul_one] using h_inv α β)
  rcases hne with hR | hF
  · have h_pi := h1 (Real.pi / ((qR e : ℝ) - 2)) 0
    have h_nz : (qR e : ℂ) - 2 ≠ 0 := by
      intro h0
      apply hR
      exact_mod_cast sub_eq_zero.mp h0
    have h_arg :
        Complex.I * (((Real.pi / ((qR e : ℝ) - 2) : ℝ) : ℂ) * ((qR e : ℂ) - 2) +
          ((0 : ℝ) : ℂ) * (qF e : ℂ)) = Real.pi * Complex.I := by
      push_cast
      rw [div_mul_cancel₀ _ h_nz]
      ring
    rw [h_arg, Complex.exp_pi_mul_I] at h_pi
    norm_num at h_pi
  · have h_pi := h1 0 (Real.pi / (qF e : ℝ))
    have h_nz : (qF e : ℂ) ≠ 0 := by
      intro h0
      apply hF
      exact_mod_cast h0
    have h_arg :
        Complex.I * (((0 : ℝ) : ℂ) * ((qR e : ℂ) - 2) +
          ((Real.pi / (qF e : ℝ) : ℝ) : ℂ) * (qF e : ℂ)) = Real.pi * Complex.I := by
      push_cast
      rw [div_mul_cancel₀ _ h_nz]
      ring
    rw [h_arg, Complex.exp_pi_mul_I] at h_pi
    norm_num at h_pi

/-- Predicate expressing that a formal power series `W` in `(Φ, m, λ)` carries
`U(1)_R` charge `2` and `U(1)_F` charge `0`. -/
def HasCharge2_0 {R : Type*} [CommRing R] (W : MvPowerSeries (Fin 3) R) : Prop :=
  ∀ e : Fin 3 →₀ ℕ, MvPowerSeries.coeff e W ≠ 0 → qR e = 2 ∧ qF e = 0

/-- Tree-level Wess-Zumino superpotential `W_tree(Φ, m, λ) = (1/2) m Φ² + (1/3) λ Φ³`. -/
noncomputable def W_tree : MvPowerSeries (Fin 3) ℚ :=
  (1 / 2 : ℚ) • MvPowerSeries.monomial expMass 1 +
    (1 / 3 : ℚ) • MvPowerSeries.monomial expYukawa 1

lemma W_tree_hasCharge2_0 : HasCharge2_0 W_tree := by
  intro e he
  by_contra hq
  have hne : e ≠ expMass ∧ e ≠ expYukawa := by
    rw [seiberg_exponent_classification] at hq
    exact not_or.mp hq
  apply he
  simp [W_tree, MvPowerSeries.coeff_monomial, hne.1, hne.2]

@[simp]
lemma coeff_expMass_W_tree : MvPowerSeries.coeff expMass W_tree = 1 / 2 := by
  simp [W_tree, MvPowerSeries.coeff_monomial, expMass_ne_expYukawa]

@[simp]
lemma coeff_expYukawa_W_tree : MvPowerSeries.coeff expYukawa W_tree = 1 / 3 := by
  simp [W_tree, MvPowerSeries.coeff_monomial, expMass_ne_expYukawa.symm]

/-- Any formal power series `W` in `(Φ, m, λ)` with `U(1)_R × U(1)_F` charge `(2, 0)`
is a linear combination of `m Φ²` and `λ Φ³`. -/
theorem seiberg_superpotential_form {R : Type*} [CommRing R]
    (W : MvPowerSeries (Fin 3) R) (hW : HasCharge2_0 W) :
    W = MvPowerSeries.coeff expMass W • MvPowerSeries.monomial expMass (1 : R) +
        MvPowerSeries.coeff expYukawa W • MvPowerSeries.monomial expYukawa (1 : R) := by
  ext e
  by_cases hm : e = expMass
  · subst hm
    simp [MvPowerSeries.coeff_monomial, expMass_ne_expYukawa]
  · by_cases hy : e = expYukawa
    · subst hy
      simp [MvPowerSeries.coeff_monomial, expMass_ne_expYukawa.symm]
    · have hc : MvPowerSeries.coeff e W = 0 := by
        by_contra hnz
        have hq := hW e hnz
        rw [seiberg_exponent_classification] at hq
        rcases hq with rfl | rfl <;> contradiction
      simp [hc, MvPowerSeries.coeff_monomial, hm, hy]

/-- Seiberg's nonrenormalization theorem for the Wess-Zumino superpotential:
if `W_eff` has `U(1)_R × U(1)_F` charge `(2, 0)`, agrees with `W_tree` at `λ = 0`
(i.e. on all monomials with `e 2 = 0`), and agrees with `W_tree` at `m = 0`
(i.e. on all monomials with `e 1 = 0`), then `W_eff = W_tree` identically. -/
theorem seiberg_nonrenormalization (W_eff : MvPowerSeries (Fin 3) ℚ)
    (h_charge : HasCharge2_0 W_eff)
    (h_lam_zero : ∀ e : Fin 3 →₀ ℕ, e 2 = 0 →
      MvPowerSeries.coeff e W_eff = MvPowerSeries.coeff e W_tree)
    (h_m_zero : ∀ e : Fin 3 →₀ ℕ, e 1 = 0 →
      MvPowerSeries.coeff e W_eff = MvPowerSeries.coeff e W_tree) :
    W_eff = W_tree := by
  have hm : MvPowerSeries.coeff expMass W_eff = 1 / 2 := by
    have h0 : expMass 2 = 0 := by simp [expMass]
    rw [h_lam_zero expMass h0, coeff_expMass_W_tree]
  have hy : MvPowerSeries.coeff expYukawa W_eff = 1 / 3 := by
    have h0 : expYukawa 1 = 0 := by simp [expYukawa]
    rw [h_m_zero expYukawa h0, coeff_expYukawa_W_tree]
  rw [seiberg_superpotential_form W_eff h_charge, hm, hy]
  rfl

/-- All loop corrections `W_eff - W_tree` vanish identically to all orders in perturbation theory. -/
theorem loop_corrections_vanish (W_eff : MvPowerSeries (Fin 3) ℚ)
    (h_charge : HasCharge2_0 W_eff)
    (h_lam_zero : ∀ e : Fin 3 →₀ ℕ, e 2 = 0 →
      MvPowerSeries.coeff e W_eff = MvPowerSeries.coeff e W_tree)
    (h_m_zero : ∀ e : Fin 3 →₀ ℕ, e 1 = 0 →
      MvPowerSeries.coeff e W_eff = MvPowerSeries.coeff e W_tree) :
    W_eff - W_tree = 0 := by
  rw [seiberg_nonrenormalization W_eff h_charge h_lam_zero h_m_zero, sub_self]

end SusyNonrenormalization

end
