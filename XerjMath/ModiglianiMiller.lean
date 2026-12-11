module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Modigliani–Miller Theorem

This file formalizes the **Modigliani–Miller theorem** (`Q117553`) in corporate finance
and frictionless single-period arbitrage-free asset pricing:

1. **Proposition I (Capital Structure Irrelevance)**: In a frictionless, arbitrage-free
   single-period market, the total market value of a firm is invariant to its capital
   structure (`V_L = V_U`, proved both via replicating corporate debt/equity and via
   homemade leverage using the risk-free bond).
2. **Proposition II (Cost of Equity)**: The expected return on levered equity satisfies
   `r_E = r_A + (D_L / E_L) * (r_A - r_D)`.
3. **WACC Invariance**: The weighted average cost of capital `(E_L / V_L) * r_E + (D_L / V_L) * r_D`
   equals `r_A`, independent of leverage.
-/

@[expose] public section

namespace ModiglianiMiller

/-- A single-period frictionless market with two firms (`U` unlevered, `L` levered) having
identical uncertain operating cash flow `X : Ω → ℝ` and a risk-free rate `r`. -/
structure Market (Ω : Type*) where
  /-- Risk-free interest rate. -/
  r : ℝ
  /-- Uncertain operating cash flow of both firms. -/
  X : Ω → ℝ
  /-- Market value of unlevered firm `U` (100% equity). -/
  V_U : ℝ
  /-- Market value of levered firm `L`'s equity. -/
  E_L : ℝ
  /-- Market value of levered firm `L`'s risk-free debt. -/
  D_L : ℝ

/-- Total market value of the levered firm `V_L = E_L + D_L`. -/
def Market.V_L {Ω : Type*} (M : Market Ω) : ℝ := M.E_L + M.D_L

/-- A trading portfolio `(α_U, α_L, β_rf)` consisting of `α_U` shares of unlevered equity,
`α_L` shares of levered equity, and `β_rf` units of the risk-free bond (where 1 unit costs `1`
and pays `1 + r` at maturity). -/
structure Portfolio where
  α_U : ℝ
  α_L : ℝ
  β_rf : ℝ

/-- Initial cost of a portfolio in market `M`. -/
def Portfolio.cost {Ω : Type*} (M : Market Ω) (p : Portfolio) : ℝ :=
  p.α_U * M.V_U + p.α_L * M.E_L + p.β_rf

/-- Terminal payoff of a portfolio in state `ω` (with levered equity receiving
`X ω - (1 + r) * D_L`). -/
def Portfolio.payoff {Ω : Type*} (M : Market Ω) (p : Portfolio) (ω : Ω) : ℝ :=
  p.α_U * M.X ω + p.α_L * (M.X ω - (1 + M.r) * M.D_L) + p.β_rf * (1 + M.r)

/-- **No-arbitrage** (weak law of one price): no portfolio has strictly negative initial cost
while guaranteeing non-negative terminal payoff in every state `ω`. -/
def NoArbitrage {Ω : Type*} (M : Market Ω) : Prop :=
  ∀ p : Portfolio, (∀ ω : Ω, 0 ≤ p.payoff M ω) → 0 ≤ p.cost M

/-- Zero-payoff portfolios must have zero cost in an arbitrage-free market. -/
lemma cost_eq_zero_of_payoff_eq_zero {Ω : Type*} {M : Market Ω} (hNA : NoArbitrage M)
    (p : Portfolio) (hpay : ∀ ω : Ω, p.payoff M ω = 0) :
    p.cost M = 0 := by
  have h1 : 0 ≤ p.cost M := hNA p (fun ω => (hpay ω).ge)
  let negP : Portfolio := ⟨-p.α_U, -p.α_L, -p.β_rf⟩
  have hpay_neg : ∀ ω : Ω, 0 ≤ negP.payoff M ω := fun ω => by
    have := hpay ω
    simp only [Portfolio.payoff, negP] at this ⊢
    linarith
  have h2 : 0 ≤ negP.cost M := hNA negP hpay_neg
  simp only [Portfolio.cost, negP] at h2
  simp only [Portfolio.cost] at h1 ⊢
  linarith

/-- **Modigliani–Miller Proposition I (Capital Structure Irrelevance)** (`Q117553`):
In a frictionless arbitrage-free market (`NoArbitrage M`), the total market value of the
levered firm equals the market value of the unlevered firm: `M.V_L = M.V_U`.
Proved via **homemade leverage**: buying `1` share of unlevered equity and borrowing `D_L`
at the risk-free rate replicates `1` share of levered equity in every state `ω`. -/
theorem modigliani_miller_prop1 {Ω : Type*} {M : Market Ω} (hNA : NoArbitrage M) :
    M.V_L = M.V_U := by
  let p : Portfolio := ⟨1, -1, -M.D_L⟩
  have hpay : ∀ ω : Ω, p.payoff M ω = 0 := fun ω => by
    simp only [Portfolio.payoff, p]
    ring
  have hcost : p.cost M = 0 := cost_eq_zero_of_payoff_eq_zero hNA p hpay
  simp only [Portfolio.cost, p, Market.V_L] at hcost ⊢
  linarith

/-- **Homemade-leverage arbitrage witness**:
If `M.V_L ≠ M.V_U`, there is an explicit portfolio `p` with `p.cost M < 0` and
`∀ ω, p.payoff M ω = 0` (guaranteed arbitrage). -/
theorem homemade_leverage_arbitrage {Ω : Type*} {M : Market Ω} (hne : M.V_L ≠ M.V_U) :
    ∃ p : Portfolio, p.cost M < 0 ∧ ∀ ω : Ω, p.payoff M ω = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨⟨-1, 1, M.D_L⟩, ?_, fun ω => by simp [Portfolio.payoff]; ring⟩
    simp only [Portfolio.cost, Market.V_L] at hlt ⊢
    linarith
  · refine ⟨⟨1, -1, -M.D_L⟩, ?_, fun ω => by simp [Portfolio.payoff]; ring⟩
    simp only [Portfolio.cost, Market.V_L] at hgt ⊢
    linarith

/-- **Modigliani–Miller Proposition II (Cost of Equity)**:
Given `V_L = V_U` (with `V_L = E_L + D_L`, `V_U ≠ 0`, `E_L ≠ 0`), expected operating cash
flow `E_X`, asset return `r_A = E_X / V_U - 1`, risk-free debt cost `r_D`, and levered
equity return `r_E = (E_X - (1 + r_D) * D_L) / E_L - 1`, we have:
`r_E = r_A + (D_L / E_L) * (r_A - r_D)`. -/
theorem modigliani_miller_prop2 {V_U E_L D_L E_X r_A r_D r_E : ℝ}
    (hV : E_L + D_L = V_U) (hE : E_L ≠ 0)
    (hA : (1 + r_A) * V_U = E_X)
    (hEq : (1 + r_E) * E_L = E_X - (1 + r_D) * D_L) :
    r_E = r_A + (D_L / E_L) * (r_A - r_D) := by
  have h1 : (1 + r_E) * E_L = (1 + r_A) * (E_L + D_L) - (1 + r_D) * D_L := by
    rw [hV, hA, hEq]
  have h2 : r_E * E_L = r_A * E_L + D_L * (r_A - r_D) := by linarith
  field_simp [hE]
  linarith

/-- **Explicit return-definition form of Proposition II**:
Under `r_A = E_X / V_U - 1` and `r_E = (E_X - (1 + r_D) * D_L) / E_L - 1`,
Proposition II holds whenever `E_L + D_L = V_U`, `V_U ≠ 0`, `E_L ≠ 0`. -/
theorem modigliani_miller_prop2_of_expected {V_U E_L D_L E_X r_D : ℝ}
    (hV : E_L + D_L = V_U) (hVU : V_U ≠ 0) (hE : E_L ≠ 0) :
    let r_A := E_X / V_U - 1
    let r_E := (E_X - (1 + r_D) * D_L) / E_L - 1
    r_E = r_A + (D_L / E_L) * (r_A - r_D) := by
  intro r_A r_E
  refine modigliani_miller_prop2 (E_X := E_X) hV hE ?_ ?_
  · dsimp [r_A]; field_simp [hVU]; ring
  · dsimp [r_E]; field_simp [hE]; ring

/-- **WACC Invariance**:
Under Modigliani–Miller Propositions I and II (`V_L = E_L + D_L ≠ 0`, `E_L ≠ 0`),
the weighted average cost of capital equals the unlevered cost of capital `r_A`:
`(E_L / V_L) * r_E + (D_L / V_L) * r_D = r_A`. -/
theorem wacc_invariance {E_L D_L r_A r_D r_E : ℝ}
    (hV : E_L + D_L ≠ 0) (hE : E_L ≠ 0)
    (hProp2 : r_E = r_A + (D_L / E_L) * (r_A - r_D)) :
    (E_L / (E_L + D_L)) * r_E + (D_L / (E_L + D_L)) * r_D = r_A := by
  rw [hProp2]
  field_simp [hV, hE]
  ring

/-- **Combined Modigliani–Miller Theorem (Propositions I, II, and WACC invariance)**:
In an arbitrage-free market `M` with `M.V_U ≠ 0`, `M.E_L ≠ 0`, and expected operating cash
flow `E_X`, all three Modigliani–Miller conclusions hold simultaneously. -/
theorem modigliani_miller {Ω : Type*} {M : Market Ω} (hNA : NoArbitrage M)
    (hVU : M.V_U ≠ 0) (hEL : M.E_L ≠ 0) (E_X : ℝ) :
    let r_A := E_X / M.V_U - 1
    let r_E := (E_X - (1 + M.r) * M.D_L) / M.E_L - 1
    M.V_L = M.V_U ∧
      r_E = r_A + (M.D_L / M.E_L) * (r_A - M.r) ∧
      (M.E_L / M.V_L) * r_E + (M.D_L / M.V_L) * M.r = r_A := by
  have hI : M.V_L = M.V_U := modigliani_miller_prop1 hNA
  have hII := modigliani_miller_prop2_of_expected (r_D := M.r) (E_X := E_X) hI hVU hEL
  have hVL_ne : M.E_L + M.D_L ≠ 0 := by rw [← Market.V_L, hI]; exact hVU
  exact ⟨hI, hII, wacc_invariance hVL_ne hEL hII⟩

end ModiglianiMiller

end
