module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Carnot's Theorem (Thermodynamics)

This file formalizes **Carnot's theorem** (Q2347139) for heat engines operating between a
hot thermal reservoir at temperature `T_H > 0` and a cold thermal reservoir at temperature
`T_C > 0` (`T_C < T_H`):

- `CarnotThermodynamics.HeatEngine`: a cyclic heat engine absorbing `Q_H > 0` from the hot
  reservoir, rejecting `Q_C ≥ 0` to the cold reservoir, producing work `W = Q_H - Q_C`
  (First Law), with thermal efficiency `η = W / Q_H`.
- `CarnotThermodynamics.carnot_bound_of_clausius`: any engine satisfying the Clausius
  inequality `Q_H / T_H - Q_C / T_C ≤ 0` obeys `η ≤ 1 - T_C / T_H`.
- `CarnotThermodynamics.carnot_reversible_efficiency`: any reversible engine
  (`Q_H / T_H - Q_C / T_C = 0`) achieves the Carnot efficiency `1 - T_C / T_H`, and all
  reversible engines between the same two reservoirs have identical efficiency.
- `CarnotThermodynamics.carnot_kelvin_planck`: direct Kelvin-Planck proof via composite
  coupling with a reversed Carnot engine (refrigerator): no engine can exceed the efficiency
  of a reversible engine without violating the Kelvin-Planck statement of the Second Law.
-/

namespace CarnotThermodynamics

public section

/-- A cyclic heat engine absorbing heat `Q_H > 0` from a hot reservoir and rejecting
heat `Q_C ≥ 0` to a cold reservoir. -/
structure HeatEngine where
  Q_H : ℝ
  Q_C : ℝ
  hQ_H : 0 < Q_H
  hQ_C : 0 ≤ Q_C

/-- Net work output `W = Q_H - Q_C` by the First Law of Thermodynamics. -/
def HeatEngine.work (E : HeatEngine) : ℝ :=
  E.Q_H - E.Q_C

/-- Thermal efficiency `η = W / Q_H`. -/
noncomputable def HeatEngine.efficiency (E : HeatEngine) : ℝ :=
  E.work / E.Q_H

/-- Carnot efficiency `1 - T_C / T_H`. -/
noncomputable def carnotEfficiency (T_H T_C : ℝ) : ℝ :=
  1 - T_C / T_H

/-- Clausius inequality for an engine operating between temperatures `T_H` and `T_C`:
`Q_H / T_H - Q_C / T_C ≤ 0`. -/
def HeatEngine.SatisfiesClausius (E : HeatEngine) (T_H T_C : ℝ) : Prop :=
  E.Q_H / T_H - E.Q_C / T_C ≤ 0

/-- Reversibility condition for an engine operating between `T_H` and `T_C`:
`Q_H / T_H - Q_C / T_C = 0`. -/
def HeatEngine.IsReversible (E : HeatEngine) (T_H T_C : ℝ) : Prop :=
  E.Q_H / T_H - E.Q_C / T_C = 0

/-- Kelvin-Planck statement of the Second Law: a cyclic device exchanging net heat `Q_net`
with a single thermal reservoir (`Q_other = 0`) cannot produce strictly positive net work
`W_net = Q_net > 0`. -/
def KelvinPlanckSingleReservoir (Q_other W_net : ℝ) : Prop :=
  Q_other = 0 → W_net ≤ 0

end

/-- Efficiency formula `η = 1 - Q_C / Q_H`. -/
public lemma HeatEngine.efficiency_eq (E : HeatEngine) :
    E.efficiency = 1 - E.Q_C / E.Q_H := by
  unfold HeatEngine.efficiency HeatEngine.work
  have hne : E.Q_H ≠ 0 := ne_of_gt E.hQ_H
  field_simp [hne]

/-- **Carnot's theorem (upper bound from Clausius)**: every heat engine satisfying the
Clausius inequality `Q_H / T_H - Q_C / T_C ≤ 0` between reservoirs `0 < T_C < T_H` has
efficiency at most `1 - T_C / T_H`. -/
public theorem carnot_bound_of_clausius (E : HeatEngine) {T_H T_C : ℝ}
    (hTC : 0 < T_C) (hTH : T_C < T_H) (hCl : E.SatisfiesClausius T_H T_C) :
    E.efficiency ≤ carnotEfficiency T_H T_C := by
  have hTH_pos : 0 < T_H := lt_trans hTC hTH
  rw [E.efficiency_eq, carnotEfficiency]
  have hratio : T_C / T_H ≤ E.Q_C / E.Q_H := by
    rw [div_le_div_iff₀ hTH_pos E.hQ_H]
    unfold HeatEngine.SatisfiesClausius at hCl
    have h1 : E.Q_H * T_C ≤ E.Q_C * T_H := by
      have hmul := mul_le_mul_of_nonneg_right hCl (mul_nonneg (le_of_lt hTH_pos) (le_of_lt hTC))
      have hne1 : T_H ≠ 0 := ne_of_gt hTH_pos
      have hne2 : T_C ≠ 0 := ne_of_gt hTC
      have heq : (E.Q_H / T_H - E.Q_C / T_C) * (T_H * T_C) = E.Q_H * T_C - E.Q_C * T_H := by
        field_simp [hne1, hne2]
      linarith
    linarith
  linarith

/-- **Carnot's theorem (reversible efficiency)**: every reversible heat engine operating
between `0 < T_C < T_H` achieves the exact Carnot efficiency `1 - T_C / T_H`, and any two
reversible engines between the same reservoirs have equal efficiency. -/
public theorem carnot_reversible_efficiency (E : HeatEngine) {T_H T_C : ℝ}
    (hTC : 0 < T_C) (hTH : T_C < T_H) (hrev : E.IsReversible T_H T_C) :
    E.efficiency = carnotEfficiency T_H T_C := by
  have hTH_pos : 0 < T_H := lt_trans hTC hTH
  rw [E.efficiency_eq, carnotEfficiency]
  have hratio : T_C / T_H = E.Q_C / E.Q_H := by
    rw [div_eq_div_iff (ne_of_gt hTH_pos) (ne_of_gt E.hQ_H)]
    unfold HeatEngine.IsReversible at hrev
    have hne1 : T_H ≠ 0 := ne_of_gt hTH_pos
    have hne2 : T_C ≠ 0 := ne_of_gt hTC
    have heq : (E.Q_H / T_H - E.Q_C / T_C) * (T_H * T_C) = E.Q_H * T_C - E.Q_C * T_H := by
      field_simp [hne1, hne2]
    have hzero : E.Q_H * T_C - E.Q_C * T_H = 0 := by rw [← heq, hrev, zero_mul]
    linarith
  linarith

/-- All reversible engines operating between the same two reservoirs `0 < T_C < T_H` have
the same efficiency, regardless of working substance. -/
public theorem carnot_all_reversible_equal (E₁ E₂ : HeatEngine) {T_H T_C : ℝ}
    (hTC : 0 < T_C) (hTH : T_C < T_H)
    (hrev₁ : E₁.IsReversible T_H T_C) (hrev₂ : E₂.IsReversible T_H T_C) :
    E₁.efficiency = E₂.efficiency := by
  rw [carnot_reversible_efficiency E₁ hTC hTH hrev₁,
    carnot_reversible_efficiency E₂ hTC hTH hrev₂]

/-- **Carnot's theorem (direct Kelvin-Planck proof via composite coupling)**:
if an engine `E` and a reference engine `E_ref` are coupled so that `E` drives `E_ref` in
reverse with scaling `λ = E.Q_H / E_ref.Q_H > 0` (canceling net heat exchange with the hot
reservoir: `Q_H_net = E.Q_H - λ * E_ref.Q_H = 0`), then under the Kelvin-Planck Second Law
for the cold reservoir (`Q_H_net = 0 → W_net ≤ 0`), `E.efficiency ≤ E_ref.efficiency`. -/
public theorem carnot_kelvin_planck (E E_ref : HeatEngine)
    (hKP : let lam := E.Q_H / E_ref.Q_H
      KelvinPlanckSingleReservoir (E.Q_H - lam * E_ref.Q_H) (E.work - lam * E_ref.work)) :
    E.efficiency ≤ E_ref.efficiency := by
  let lam := E.Q_H / E_ref.Q_H
  have hQH_net : E.Q_H - lam * E_ref.Q_H = 0 := by
    have hne : E_ref.Q_H ≠ 0 := ne_of_gt E_ref.hQ_H
    dsimp only [lam]
    field_simp [hne]
    ring
  have hW_net : E.work - lam * E_ref.work ≤ 0 := hKP hQH_net
  have hdiv : E.work / E.Q_H ≤ (lam * E_ref.work) / E.Q_H := by
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt E.hQ_H)
  have heq : (lam * E_ref.work) / E.Q_H = E_ref.work / E_ref.Q_H := by
    have hne1 : E.Q_H ≠ 0 := ne_of_gt E.hQ_H
    have hne2 : E_ref.Q_H ≠ 0 := ne_of_gt E_ref.hQ_H
    dsimp only [lam]
    field_simp [hne1, hne2]
  unfold HeatEngine.efficiency
  linarith

/-- **Hot-reservoir Kelvin-Planck coupling**: if `E` has `E.Q_C > 0` and `E_ref` has
`E_ref.Q_C > 0`, scaling the reversed `E_ref` by `λ = E.Q_C / E_ref.Q_C` cancels net cold-
reservoir heat exchange (`Q_C_net = 0`), so Kelvin-Planck on the hot reservoir also forces
`E.efficiency ≤ E_ref.efficiency`. -/
public theorem carnot_kelvin_planck_cold_cancel (E E_ref : HeatEngine)
    (_hEC : 0 < E.Q_C) (hRefC : 0 < E_ref.Q_C)
    (hKP : let lam := E.Q_C / E_ref.Q_C
      KelvinPlanckSingleReservoir (E.Q_C - lam * E_ref.Q_C) (E.work - lam * E_ref.work)) :
    E.efficiency ≤ E_ref.efficiency := by
  let lam := E.Q_C / E_ref.Q_C
  have hQC_net : E.Q_C - lam * E_ref.Q_C = 0 := by
    have hne : E_ref.Q_C ≠ 0 := ne_of_gt hRefC
    dsimp only [lam]
    field_simp [hne]
    ring
  have hW_net : E.work - lam * E_ref.work ≤ 0 := hKP hQC_net
  have hle : E.work * E_ref.Q_C ≤ E.Q_C * E_ref.work := by
    have hmul := mul_le_mul_of_nonneg_right hW_net (le_of_lt hRefC)
    have hne : E_ref.Q_C ≠ 0 := ne_of_gt hRefC
    have heq : (E.work - lam * E_ref.work) * E_ref.Q_C =
        E.work * E_ref.Q_C - E.Q_C * E_ref.work := by
      dsimp only [lam]
      field_simp [hne]
    linarith
  rw [E.efficiency_eq, E_ref.efficiency_eq]
  have hratio : E_ref.Q_C / E_ref.Q_H ≤ E.Q_C / E.Q_H := by
    rw [div_le_div_iff₀ E_ref.hQ_H E.hQ_H]
    unfold HeatEngine.work at hle
    nlinarith [E.hQ_H, E_ref.hQ_H]
  linarith

end CarnotThermodynamics
