module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

/-!
# Alchian–Allen Theorem

This file formalizes the **Alchian–Allen theorem** (Q4713046, "shipping the good apples out")
in microeconomics.

## Main results

- `AlchianAllen.relativePrice_strictAntiOn`: for `0 < p_L < p_H`, the relative price
  `t ↦ (p_H + t) / (p_L + t)` is strictly decreasing on `[0, ∞)`.
- `AlchianAllen.relativePrice_lt`: for `0 < p_L < p_H` and `0 < t`,
  `(p_H + t) / (p_L + t) < p_H / p_L`.
- `AlchianAllen.relativePrice_tendsto_one`: as `t → ∞`, `(p_H + t) / (p_L + t) → 1`.
- `AlchianAllen.homothetic_relative_demand_increases`: if relative demand `x_H / x_L` is a
  strictly decreasing function of the relative price `p_H / p_L`, then adding a uniform per-unit
  fee `t > 0` strictly increases `x_H / x_L`.
- `AlchianAllen.ces_relative_demand_increases`: explicit verification for CES / Cobb–Douglas
  demand `((α_H / α_L) * (p_L / p_H)) ^ (1 / (1 - ρ))` (`ρ < 1`).
- `AlchianAllen.hicksian_three_good_identity` and `AlchianAllen.hicksian_three_good_pos`:
  the Borcherding–Silberberg 3-good Hicksian substitution identity and sufficient condition for
  `d(log(x_H^h / x_L^h))/dt > 0`.
-/

namespace AlchianAllen

/-- For `0 < p_L < p_H`, the relative price `t ↦ (p_H + t) / (p_L + t)` is strictly decreasing
on `[0, ∞)`. -/
public theorem relativePrice_strictAntiOn {p_H p_L : ℝ} (hpL : 0 < p_L) (hHL : p_L < p_H) :
    StrictAntiOn (fun t : ℝ => (p_H + t) / (p_L + t)) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 : 0 < p_L + t₁ := by linarith [Set.mem_Ici.mp ht₁]
  have h2 : 0 < p_L + t₂ := by linarith [Set.mem_Ici.mp ht₂]
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith

/-- **Alchian–Allen relative price theorem**: adding an equal positive per-unit shipping/transport
cost `t > 0` to both a high-quality good (`p_H`) and a low-quality good (`p_L`) with
`0 < p_L < p_H` strictly lowers the relative price of the high-quality good:
`(p_H + t) / (p_L + t) < p_H / p_L`. -/
public theorem relativePrice_lt {p_H p_L t : ℝ} (hpL : 0 < p_L) (hHL : p_L < p_H) (ht : 0 < t) :
    (p_H + t) / (p_L + t) < p_H / p_L := by
  simpa using relativePrice_strictAntiOn hpL hHL (Set.mem_Ici.mpr le_rfl) (le_of_lt ht) ht

/-- As the per-unit fee `t → ∞`, the relative price `(p_H + t) / (p_L + t)` converges to `1`. -/
public theorem relativePrice_tendsto_one (p_H p_L : ℝ) :
    Filter.Tendsto (fun t : ℝ => (p_H + t) / (p_L + t)) Filter.atTop (nhds 1) := by
  have hdiff : ∀ᶠ t : ℝ in Filter.atTop,
      (p_H + t) / (p_L + t) = 1 + (p_H - p_L) / (p_L + t) := by
    filter_upwards [Filter.eventually_gt_atTop (-p_L)] with t ht
    have hne : p_L + t ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [Filter.tendsto_congr' hdiff]
  have hadd : Filter.Tendsto (fun t : ℝ => p_L + t) Filter.atTop Filter.atTop :=
    tendsto_const_nhds.add_atTop Filter.tendsto_id
  have hzero : Filter.Tendsto (fun t : ℝ => (p_H - p_L) / (p_L + t)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hadd
  simpa using tendsto_const_nhds.add hzero

/-- **Alchian–Allen demand theorem (general homothetic / decreasing relative demand)**:
if the relative consumption ratio `R(p_H / p_L)` is strictly decreasing in the relative price
on `(0, ∞)`, then adding a uniform per-unit fee `t > 0` strictly increases relative consumption
of the higher-quality good. -/
public theorem homothetic_relative_demand_increases {R : ℝ → ℝ}
    (hR : StrictAntiOn R (Set.Ioi 0)) {p_H p_L t : ℝ}
    (hpL : 0 < p_L) (hHL : p_L < p_H) (ht : 0 < t) :
    R (p_H / p_L) < R ((p_H + t) / (p_L + t)) := by
  have hpos1 : (p_H + t) / (p_L + t) ∈ Set.Ioi (0 : ℝ) :=
    div_pos (by linarith) (by linarith)
  have hpos2 : p_H / p_L ∈ Set.Ioi (0 : ℝ) :=
    div_pos (by linarith) hpL
  exact hR hpos1 hpos2 (relativePrice_lt hpL hHL ht)

/-- **Alchian–Allen theorem for CES / Cobb–Douglas utility**: for `ρ < 1` and weights
`α_H, α_L > 0`, the relative demand `((α_H / α_L) * (p_L / p_H)) ^ (1 / (1 - ρ))` strictly
increases when a uniform per-unit fee `t > 0` is added. -/
public theorem ces_relative_demand_increases {α_H α_L ρ p_H p_L t : ℝ}
    (hαH : 0 < α_H) (hαL : 0 < α_L) (hρ : ρ < 1)
    (hpL : 0 < p_L) (hHL : p_L < p_H) (ht : 0 < t) :
    ((α_H / α_L) * (p_L / p_H)) ^ (1 / (1 - ρ)) <
      ((α_H / α_L) * ((p_L + t) / (p_H + t))) ^ (1 / (1 - ρ)) := by
  have hexp : 0 < 1 / (1 - ρ) := div_pos one_pos (sub_pos.mpr hρ)
  have hbase_pos : 0 < (α_H / α_L) * (p_L / p_H) :=
    mul_pos (div_pos hαH hαL) (div_pos hpL (by linarith))
  have hrel : p_L / p_H < (p_L + t) / (p_H + t) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hmul : (α_H / α_L) * (p_L / p_H) < (α_H / α_L) * ((p_L + t) / (p_H + t)) :=
    mul_lt_mul_of_pos_left hrel (div_pos hαH hαL)
  exact Real.rpow_lt_rpow (le_of_lt hbase_pos) hmul hexp

/-- **Borcherding–Silberberg 3-good Hicksian identity**: for Hicksian compensated price
derivatives `s_HH, s_HL, s_H3, s_LH, s_LL, s_L3` satisfying Euler homogeneity of degree `0`
(`p_H s_HH + p_L s_HL + p_3 s_H3 = 0` and `p_H s_LH + p_L s_LL + p_3 s_L3 = 0`), with
compensated elasticities `ε_ij = (p_j / x_i) * s_ij`, the logarithmic derivative of `x_H / x_L`
with respect to a uniform per-unit fee `t` satisfies:
`(s_HH + s_HL) / x_H - (s_LH + s_LL) / x_L = (ε_HL + ε_LH) * (1 / p_L - 1 / p_H) + (ε_L3 / p_L - ε_H3 / p_H)`. -/
public theorem hicksian_three_good_identity
    {p_H p_L p_3 x_H x_L s_HH s_HL s_H3 s_LH s_LL s_L3 : ℝ}
    (hpH : p_H ≠ 0) (hpL : p_L ≠ 0) (hxH : x_H ≠ 0) (hxL : x_L ≠ 0)
    (hhomH : p_H * s_HH + p_L * s_HL + p_3 * s_H3 = 0)
    (hhomL : p_H * s_LH + p_L * s_LL + p_3 * s_L3 = 0) :
    let ε_HL := (p_L / x_H) * s_HL
    let ε_H3 := (p_3 / x_H) * s_H3
    let ε_LH := (p_H / x_L) * s_LH
    let ε_L3 := (p_3 / x_L) * s_L3
    (s_HH + s_HL) / x_H - (s_LH + s_LL) / x_L =
      (ε_HL + ε_LH) * (1 / p_L - 1 / p_H) + (ε_L3 / p_L - ε_H3 / p_H) := by
  intro ε_HL ε_H3 ε_LH ε_L3
  have hsHH : s_HH = -(p_L * s_HL + p_3 * s_H3) / p_H := by
    rw [eq_div_iff hpH]; linarith
  have hsLL : s_LL = -(p_H * s_LH + p_3 * s_L3) / p_L := by
    rw [eq_div_iff hpL]; linarith
  rw [hsHH, hsLL]
  dsimp only [ε_HL, ε_H3, ε_LH, ε_L3]
  field_simp [hpH, hpL, hxH, hxL]
  ring

/-- **3-good Hicksian Alchian–Allen condition**: if `0 < p_L < p_H`, goods `H` and `L` are
net substitutes (`ε_HL + ε_LH > 0`), and `ε_H3 / p_H ≤ ε_L3 / p_L` (in particular, if `ε_H3 = ε_L3 ≥ 0`
or in the 2-good case `ε_H3 = ε_L3 = 0`), then the logarithmic derivative of the Hicksian
consumption ratio `x_H / x_L` with respect to `t` is strictly positive. -/
public theorem hicksian_three_good_pos
    {p_H p_L p_3 x_H x_L s_HH s_HL s_H3 s_LH s_LL s_L3 : ℝ}
    (hpL : 0 < p_L) (hHL : p_L < p_H) (hxH : 0 < x_H) (hxL : 0 < x_L)
    (hhomH : p_H * s_HH + p_L * s_HL + p_3 * s_H3 = 0)
    (hhomL : p_H * s_LH + p_L * s_LL + p_3 * s_L3 = 0)
    (hsub : 0 < (p_L / x_H) * s_HL + (p_H / x_L) * s_LH)
    (hthird : ((p_3 / x_H) * s_H3) / p_H ≤ ((p_3 / x_L) * s_L3) / p_L) :
    0 < (s_HH + s_HL) / x_H - (s_LH + s_LL) / x_L := by
  have hpH : p_H ≠ 0 := by linarith
  rw [hicksian_three_good_identity hpH (ne_of_gt hpL) (ne_of_gt hxH) (ne_of_gt hxL) hhomH hhomL]
  have hinv : 0 < 1 / p_L - 1 / p_H := by
    rw [sub_pos, one_div_lt_one_div (by linarith) hpL]
    exact hHL
  have h1 : 0 < ((p_L / x_H) * s_HL + (p_H / x_L) * s_LH) * (1 / p_L - 1 / p_H) :=
    mul_pos hsub hinv
  linarith

end AlchianAllen
