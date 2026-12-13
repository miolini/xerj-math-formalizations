module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Slope

/-!
# Charnov's Marginal Value Theorem

This file formalizes **Charnov's Marginal Value Theorem** (optimal foraging theory, Eric Charnov
1976): for a patch travel time `τ > 0` and a differentiable strictly concave patch gain function
`g : ℝ → ℝ` on `[0, ∞)` with `g 0 = 0`, define the average rate of gain
`gainRate τ g t = g t / (τ + t)`.

We prove:
1. `marginal_value_theorem`: `t* > 0` maximizes `gainRate τ g` on `(0, ∞)` if and only if
   `deriv g t* = g t* / (τ + t*)` (moreover `t*` strictly maximizes `gainRate τ g` over all `t ≥ 0`).
2. `marginal_value_unique`: the optimal patch residence time `t* > 0` is unique.
3. `marginal_value_comparative_statics`: if `0 < τ₁ < τ₂` with optimal residence times
   `t₁*, t₂* > 0`, then `t₁* < t₂*` (longer travel time implies longer optimal patch stay).
-/

@[expose] public section

namespace MarginalValueTheorem

open Set Filter Topology

/-- Average rate of gain `R(t) = g(t) / (τ + t)` for travel time `τ` and patch residence time `t`. -/
noncomputable def gainRate (τ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g t / (τ + t)

/-- Derivative of `gainRate τ g` at `t > 0` when `g` is differentiable at `t` and `τ > 0`. -/
theorem hasDerivAt_gainRate {τ : ℝ} {g : ℝ → ℝ} {t : ℝ}
    (hτ : 0 < τ) (ht : 0 < t) (hg : DifferentiableAt ℝ g t) :
    HasDerivAt (gainRate τ g)
      ((deriv g t * (τ + t) - g t) / (τ + t) ^ 2) t := by
  have hden : τ + t ≠ 0 := by linarith
  have h_id : HasDerivAt (fun s => τ + s) 1 t := (hasDerivAt_id t).const_add τ
  convert hg.hasDerivAt.div h_id hden using 1
  · rfl
  · ring

/-- At `t > 0`, `deriv (gainRate τ g) t = 0 ↔ deriv g t = g t / (τ + t)`. -/
theorem deriv_gainRate_eq_zero_iff {τ : ℝ} {g : ℝ → ℝ} {t : ℝ}
    (hτ : 0 < τ) (ht : 0 < t) (hg : DifferentiableAt ℝ g t) :
    deriv (gainRate τ g) t = 0 ↔ deriv g t = g t / (τ + t) := by
  have hden : τ + t ≠ 0 := by linarith
  rw [(hasDerivAt_gainRate hτ ht hg).deriv, div_eq_zero_iff, sq_eq_zero_iff, or_iff_left hden]
  constructor <;> intro h
  · field_simp [hden]; linarith
  · have := congrArg (· * (τ + t)) h
    field_simp [hden] at this
    linarith

/-- For a strictly concave function `g` on `[0, ∞)` differentiable at `a > 0`, the strict
tangent inequality `g b < g a + deriv g a * (b - a)` holds for all `b ≥ 0`, `b ≠ a`. -/
theorem strict_tangent_lt_of_strictConcaveOn {g : ℝ → ℝ}
    (hg_conc : StrictConcaveOn ℝ (Ici 0) g) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hab : b ≠ a) (hg_diff : DifferentiableAt ℝ g a) :
    g b < g a + deriv g a * (b - a) := by
  have h_tend : Tendsto (slope g a) (𝓝[≠] a) (𝓝 (deriv g a)) :=
    hasDerivAt_iff_tendsto_slope.mp hg_diff.hasDerivAt
  rcases lt_or_gt_of_ne hab with hba | hab'
  · set m : ℝ := (b + a) / 2
    have hbm : b < m := by dsimp [m]; linarith
    have hma : m < a := by dsimp [m]; linarith
    have hm0 : 0 ≤ m := by linarith
    have h_slope1 : (g a - g m) / (a - m) < (g m - g b) / (m - b) :=
      hg_conc.slope_anti_adjacent hb (le_of_lt ha) hbm hma
    have h_slope_ba : (g a - g m) / (a - m) < (g a - g b) / (a - b) := by
      have h_avg : (g a - g b) / (a - b) =
          ((g a - g m) / (a - m) + (g m - g b) / (m - b)) / 2 := by
        have h1 : a - b ≠ 0 := by linarith
        have h2 : a - m ≠ 0 := by linarith
        have h3 : m - b ≠ 0 := by linarith
        have hm2 : 2 * m = b + a := by dsimp [m]; ring
        field_simp [h1, h2, h3]
        have h2m : 2 * m - (b + a) = 0 := by linarith
        rw [← sub_eq_zero]
        linear_combination (g a - g m) * h2m
      linarith
    have h_ev : ∀ᶠ x in 𝓝[<] a, slope g a x ≤ (g a - g m) / (a - m) := by
      filter_upwards [Ioo_mem_nhdsLT hma] with x hx
      have hmx : m < x := hx.1
      have hxa : x < a := hx.2
      have hx0 : 0 ≤ x := by linarith
      have h_lt := hg_conc.slope_anti_adjacent hm0 (le_of_lt ha) hmx hxa
      have h_eq : slope g a x = (g a - g x) / (a - x) := by
        rw [slope_def_field]
        have hxa' : x - a ≠ 0 := by linarith
        field_simp [hxa']
        ring
      rw [h_eq]
      have h1 : a - x > 0 := by linarith
      have h2 : x - m > 0 := by linarith
      have h3 : a - m > 0 := by linarith
      rw [div_lt_div_iff₀ h1 h2] at h_lt
      rw [div_le_div_iff₀ h1 h3]
      nlinarith
    have h_le : deriv g a ≤ (g a - g m) / (a - m) :=
      le_of_tendsto (h_tend.mono_left (nhdsLT_le_nhdsNE a)) h_ev
    have h_lt_ba : deriv g a < (g a - g b) / (a - b) := lt_of_le_of_lt h_le h_slope_ba
    have h_ab_pos : 0 < a - b := by linarith
    have h_mul : deriv g a * (a - b) < g a - g b := (lt_div_iff₀ h_ab_pos).mp h_lt_ba
    linarith
  · set m : ℝ := (a + b) / 2
    have ham : a < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    have hm0 : 0 ≤ m := by linarith
    have h_slope1 : (g b - g m) / (b - m) < (g m - g a) / (m - a) :=
      hg_conc.slope_anti_adjacent (le_of_lt ha) hb ham hmb
    have h_slope_ab : (g b - g a) / (b - a) < (g m - g a) / (m - a) := by
      have h_avg : (g b - g a) / (b - a) =
          ((g b - g m) / (b - m) + (g m - g a) / (m - a)) / 2 := by
        have h1 : b - a ≠ 0 := by linarith
        have h2 : b - m ≠ 0 := by linarith
        have h3 : m - a ≠ 0 := by linarith
        have h2m : 2 * m - (a + b) = 0 := by dsimp [m]; linarith
        field_simp [h1, h2, h3]
        rw [← sub_eq_zero]
        linear_combination (g b - g m) * h2m - (g m - g a) * h2m
      linarith
    have h_ev : ∀ᶠ x in 𝓝[>] a, (g m - g a) / (m - a) ≤ slope g a x := by
      filter_upwards [Ioo_mem_nhdsGT ham] with x hx
      have hax : a < x := hx.1
      have hxm : x < m := hx.2
      have h_lt := hg_conc.slope_anti_adjacent (le_of_lt ha) hm0 hax hxm
      rw [slope_def_field]
      have h1 : m - x > 0 := by linarith
      have h2 : x - a > 0 := by linarith
      have h3 : m - a > 0 := by linarith
      rw [div_lt_div_iff₀ h1 h2] at h_lt
      rw [div_le_div_iff₀ h3 h2]
      nlinarith
    have h_le : (g m - g a) / (m - a) ≤ deriv g a :=
      ge_of_tendsto (h_tend.mono_left (nhdsGT_le_nhdsNE a)) h_ev
    have h_lt_ab : (g b - g a) / (b - a) < deriv g a := lt_of_lt_of_le h_slope_ab h_le
    have h_ba_pos : 0 < b - a := by linarith
    have h_mul : g b - g a < deriv g a * (b - a) := (div_lt_iff₀ h_ba_pos).mp h_lt_ab
    linarith

/-- If `deriv g t* = g t* / (τ + t*)` at `t* > 0`, then `t*` strictly maximizes `gainRate τ g`
over all `t ≥ 0`. -/
theorem marginal_value_strict_max {τ : ℝ} {g : ℝ → ℝ} {tstar : ℝ}
    (hτ : 0 < τ) (ht : 0 < tstar) (hg_conc : StrictConcaveOn ℝ (Ici 0) g)
    (hg_diff : DifferentiableAt ℝ g tstar)
    (h_tan : deriv g tstar = g tstar / (τ + tstar)) :
    ∀ t : ℝ, 0 ≤ t → t ≠ tstar → gainRate τ g t < gainRate τ g tstar := by
  intro t ht0 hne
  have h_gt := strict_tangent_lt_of_strictConcaveOn hg_conc ht ht0 hne hg_diff
  have hden_star : 0 < τ + tstar := by linarith
  have hden_t : 0 < τ + t := by linarith
  have h_gstar : g tstar = deriv g tstar * (τ + tstar) := by
    rw [h_tan]
    field_simp [ne_of_gt hden_star]
  have h_ineq : g t < deriv g tstar * (τ + t) := by
    calc
      g t < g tstar + deriv g tstar * (t - tstar) := h_gt
      _ = deriv g tstar * (τ + t) := by rw [h_gstar]; ring
  rw [gainRate, gainRate, ← h_tan]
  exact (div_lt_iff₀ hden_t).mpr h_ineq

/-- **Charnov's Marginal Value Theorem**:
for travel time `τ > 0` and a strictly concave differentiable patch gain function `g` on `[0, ∞)`,
a residence time `t* > 0` maximizes the average gain rate `gainRate τ g` on `(0, ∞)` if and only
if the marginal gain equals the average gain rate: `deriv g t* = g t* / (τ + t*)`. -/
theorem marginal_value_theorem {τ : ℝ} {g : ℝ → ℝ} {tstar : ℝ}
    (hτ : 0 < τ) (ht : tstar ∈ Ioi 0) (hg_conc : StrictConcaveOn ℝ (Ici 0) g)
    (hg_diff : DifferentiableAt ℝ g tstar) :
    IsMaxOn (gainRate τ g) (Ioi 0) tstar ↔ deriv g tstar = g tstar / (τ + tstar) := by
  constructor
  · intro hmax
    have h_loc : IsLocalMax (gainRate τ g) tstar := hmax.isLocalMax (Ioi_mem_nhds ht)
    have h_deriv : deriv (gainRate τ g) tstar = 0 := h_loc.deriv_eq_zero
    exact (deriv_gainRate_eq_zero_iff hτ ht hg_diff).mp h_deriv
  · intro h_tan t ht_pos
    by_cases h_eq : t = tstar
    · simp [h_eq]
    · exact le_of_lt (marginal_value_strict_max hτ ht hg_conc hg_diff h_tan t (le_of_lt ht_pos) h_eq)

/-- Uniqueness of the optimal patch residence time `t* > 0`. -/
theorem marginal_value_unique {τ : ℝ} {g : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hτ : 0 < τ) (ht₁ : t₁ ∈ Ioi 0) (ht₂ : t₂ ∈ Ioi 0)
    (hg_conc : StrictConcaveOn ℝ (Ici 0) g)
    (hg_diff₁ : DifferentiableAt ℝ g t₁)
    (hmax₁ : IsMaxOn (gainRate τ g) (Ioi 0) t₁)
    (hmax₂ : IsMaxOn (gainRate τ g) (Ioi 0) t₂) :
    t₁ = t₂ := by
  by_contra hne
  have htan₁ := (marginal_value_theorem hτ ht₁ hg_conc hg_diff₁).mp hmax₁
  have h_lt := marginal_value_strict_max hτ ht₁ hg_conc hg_diff₁ htan₁ t₂ (le_of_lt ht₂) (Ne.symm hne)
  have h_le : gainRate τ g t₁ ≤ gainRate τ g t₂ := hmax₂ ht₁
  linarith

/-- **Comparative statics (Charnov's travel-time prediction)**:
if `0 < τ₁ < τ₂` and `t₁*, t₂* > 0` are the optimal patch residence times for travel times
`τ₁` and `τ₂` respectively (with `g 0 = 0`), then `t₁* < t₂*`. -/
theorem marginal_value_comparative_statics {τ₁ τ₂ : ℝ} {g : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂)
    (hg0 : g 0 = 0) (hg_conc : StrictConcaveOn ℝ (Ici 0) g)
    (ht₁ : t₁ ∈ Ioi 0) (ht₂ : t₂ ∈ Ioi 0)
    (hg_diff₁ : DifferentiableAt ℝ g t₁) (hg_diff₂ : DifferentiableAt ℝ g t₂)
    (hmax₁ : IsMaxOn (gainRate τ₁ g) (Ioi 0) t₁)
    (hmax₂ : IsMaxOn (gainRate τ₂ g) (Ioi 0) t₂) :
    t₁ < t₂ := by
  have hτ₂ : 0 < τ₂ := lt_trans hτ₁ hτ₁₂
  have htan₁ := (marginal_value_theorem hτ₁ ht₁ hg_conc hg_diff₁).mp hmax₁
  have htan₂ := (marginal_value_theorem hτ₂ ht₂ hg_conc hg_diff₂).mp hmax₂
  have hg_pos₂ : 0 < g t₂ := by
    have h0 := strict_tangent_lt_of_strictConcaveOn hg_conc ht₂ le_rfl (ne_of_gt ht₂).symm hg_diff₂
    rw [hg0, htan₂] at h0
    have hden₂ : 0 < τ₂ + t₂ := by linarith [mem_Ioi.mp ht₂]
    have h_eq : g t₂ + g t₂ / (τ₂ + t₂) * (0 - t₂) = τ₂ * g t₂ / (τ₂ + t₂) := by
      field_simp [ne_of_gt hden₂]
      ring
    rw [h_eq] at h0
    by_contra hle
    push Not at hle
    have h_nonpos : τ₂ * g t₂ / (τ₂ + t₂) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hτ₂) hle)
        (le_of_lt hden₂)
    linarith
  by_contra hle
  push Not at hle
  have hden₁₂ : 0 < τ₁ + t₂ := by linarith [mem_Ioi.mp ht₂]
  have h_rate_lt : g t₂ / (τ₂ + t₂) < g t₂ / (τ₁ + t₂) :=
    div_lt_div_of_pos_left hg_pos₂ hden₁₂ (by linarith)
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [← heq] at htan₁
    linarith
  · have h_12 := strict_tangent_lt_of_strictConcaveOn hg_conc ht₁ (le_of_lt ht₂) (ne_of_lt hlt)
      hg_diff₁
    have h_21 := strict_tangent_lt_of_strictConcaveOn hg_conc ht₂ (le_of_lt ht₁) (ne_of_gt hlt)
      hg_diff₂
    have h_deriv_lt : deriv g t₁ < deriv g t₂ := by nlinarith
    have h_max_lt := marginal_value_strict_max hτ₁ ht₁ hg_conc hg_diff₁ htan₁ t₂ (le_of_lt ht₂)
      (ne_of_lt hlt)
    rw [gainRate, gainRate, ← htan₁] at h_max_lt
    linarith

end MarginalValueTheorem
