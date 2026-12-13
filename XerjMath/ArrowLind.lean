module

public import Mathlib

/-!
# The Arrow-Lind Theorem

This file formalizes the **Arrow-Lind theorem** (1970) in economics and decision theory:
for a risk-averse individual with initial wealth `w`, strictly increasing concave utility
`U : ℝ → ℝ` differentiable at `w` with `U'(w) > 0`, and a bounded zero-mean risky payoff
`X : Ω → ℝ` (`𝔼[X] = 0`) spread equally among `n` identical individuals (so each receives `X / n`),
1. `risk_premium_exists_unique`: for every `n ≥ 1`, there exists a unique per-capita risk
   premium `π_n` satisfying `U (w - π_n) = 𝔼[U (w + X / n)]`, with `|π_n| ≤ M / n`.
2. `expected_utility_first_order_zero`: `n * (𝔼[U (w + X / n)] - U w) → 0` as `n → ∞`.
3. `arrow_lind_theorem`: the total social cost of risk `n * π_n → 0` as `n → ∞`.
4. `arrow_lind_c2_rate`: when `U` is `C^2`, `n * π_n = O(1 / n)`.
-/

@[expose] public section

namespace ArrowLind

open Filter Topology MeasureTheory

private lemma integrable_utility_scaled {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {U : ℝ → ℝ} (hU_cont : Continuous U) {w : ℝ}
    {X : Ω → ℝ} (hX_meas : AEStronglyMeasurable X P) {M : ℝ} (hX_bdd : ∀ ω, |X ω| ≤ M)
    (n : ℕ) :
    Integrable (fun ω => U (w + X ω / (n : ℝ))) P := by
  have h_meas : AEStronglyMeasurable (fun ω => U (w + X ω / (n : ℝ))) P := by
    have h_eq : (fun ω => U (w + X ω / (n : ℝ))) = fun ω => U (w + X ω * (n : ℝ)⁻¹) := by
      ext ω; rw [div_eq_mul_inv]
    rw [h_eq]
    exact hU_cont.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (hX_meas.mul_const (n : ℝ)⁻¹))
  let B := sSup (U '' Set.Icc (w - |M| - 1) (w + |M| + 1))
  let B_neg := sInf (U '' Set.Icc (w - |M| - 1) (w + |M| + 1))
  have h_comp : IsCompact (U '' Set.Icc (w - |M| - 1) (w + |M| + 1)) :=
    isCompact_Icc.image hU_cont
  have h_bdd_above : BddAbove (U '' Set.Icc (w - |M| - 1) (w + |M| + 1)) :=
    h_comp.bddAbove
  have h_bdd_below : BddBelow (U '' Set.Icc (w - |M| - 1) (w + |M| + 1)) :=
    h_comp.bddBelow
  refine Integrable.of_bound h_meas (max |B| |B_neg|) (Eventually.of_forall fun ω => ?_)
  have h_mem : w + X ω / (n : ℝ) ∈ Set.Icc (w - |M| - 1) (w + |M| + 1) := by
    have h_div : |X ω / (n : ℝ)| ≤ |M| := by
      rw [abs_div, Nat.abs_cast]
      by_cases hn : n = 0
      · simp [hn]
      · have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        calc |X ω| / (n : ℝ) ≤ M / (n : ℝ) := div_le_div_of_nonneg_right (hX_bdd ω) (by positivity)
          _ ≤ M / 1 := div_le_div_of_nonneg_left (le_trans (abs_nonneg _) (hX_bdd ω)) zero_lt_one hn_ge
          _ = M := div_one M
          _ ≤ |M| := le_abs_self M
    have h_abs := abs_le.mp h_div
    exact ⟨by linarith, by linarith⟩
  have h_le_B : U (w + X ω / (n : ℝ)) ≤ B := le_csSup h_bdd_above ⟨_, h_mem, rfl⟩
  have h_ge_B : B_neg ≤ U (w + X ω / (n : ℝ)) := csInf_le h_bdd_below ⟨_, h_mem, rfl⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_le_abs B_neg, le_max_right |B| |B_neg|],
    by linarith [le_abs_self B, le_max_left |B| |B_neg|]⟩

/-- **Existence and uniqueness of per-capita risk premium**:
for any strictly increasing continuous utility `U : ℝ → ℝ`, bounded payoff `X`, and `n ≥ 1`,
there exists a unique `π_n : ℝ` such that `U (w - π_n) = ∫ ω, U (w + X ω / n) ∂P`,
and `|π_n| ≤ M / n`. -/
theorem risk_premium_exists_unique {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {U : ℝ → ℝ} (hU_mono : StrictMono U) (hU_cont : Continuous U) (w : ℝ)
    {X : Ω → ℝ} (hX_meas : AEStronglyMeasurable X P) {M : ℝ} (hX_bdd : ∀ ω, |X ω| ≤ M)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃! π_n : ℝ, U (w - π_n) = (∫ ω, U (w + X ω / (n : ℝ)) ∂P) ∧ |π_n| ≤ M / (n : ℝ) := by
  have hM_nonneg : 0 ≤ M := by
    have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact le_trans (abs_nonneg _) (hX_bdd hne.some)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h_int : Integrable (fun ω => U (w + X ω / (n : ℝ))) P :=
    integrable_utility_scaled P hU_cont hX_meas hX_bdd n
  have h_lb : U (w - M / (n : ℝ)) ≤ ∫ ω, U (w + X ω / (n : ℝ)) ∂P := by
    calc U (w - M / (n : ℝ)) = ∫ _ω, U (w - M / (n : ℝ)) ∂P := by simp
      _ ≤ ∫ ω, U (w + X ω / (n : ℝ)) ∂P := by
          refine integral_mono (integrable_const _) h_int fun ω => ?_
          apply hU_mono.monotone
          have h1 := (abs_le.mp (hX_bdd ω)).1
          have h2 : -(M / (n : ℝ)) ≤ X ω / (n : ℝ) := by
            rw [← neg_div]
            exact div_le_div_of_nonneg_right h1 hn_pos.le
          linarith
  have h_ub : ∫ ω, U (w + X ω / (n : ℝ)) ∂P ≤ U (w + M / (n : ℝ)) := by
    calc ∫ ω, U (w + X ω / (n : ℝ)) ∂P ≤ ∫ _ω, U (w + M / (n : ℝ)) ∂P := by
          refine integral_mono h_int (integrable_const _) fun ω => ?_
          apply hU_mono.monotone
          have h1 := (abs_le.mp (hX_bdd ω)).2
          have h2 : X ω / (n : ℝ) ≤ M / (n : ℝ) :=
            div_le_div_of_nonneg_right h1 hn_pos.le
          linarith
      _ = U (w + M / (n : ℝ)) := by simp
  have h_ivt : (∫ ω, U (w + X ω / (n : ℝ)) ∂P) ∈
      U '' Set.Icc (w - M / (n : ℝ)) (w + M / (n : ℝ)) :=
    intermediate_value_Icc
      (by have : 0 ≤ M / (n : ℝ) := div_nonneg hM_nonneg hn_pos.le; linarith)
      hU_cont.continuousOn ⟨h_lb, h_ub⟩
  obtain ⟨z, ⟨hz1, hz2⟩, hz_eq⟩ := h_ivt
  refine ⟨w - z, ⟨by simpa [sub_sub_cancel] using hz_eq, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
    fun π' ⟨hπ'_eq, _⟩ => ?_⟩
  have h_inj : w - π' = z := hU_mono.injective (hπ'_eq.trans hz_eq.symm)
  linarith

/-- **First-order expected utility vanishing**:
if `U` is continuous and differentiable at `w` with derivative `U'`, and `X` is bounded
with `∫ ω, X ω ∂P = 0`, then `n * (𝔼[U (w + X / n)] - U w) → 0` as `n → ∞`. -/
theorem expected_utility_first_order_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {U : ℝ → ℝ} (hU_cont : Continuous U) {w U' : ℝ} (hU_diff : HasDerivAt U U' w)
    {X : Ω → ℝ} (hX_meas : AEStronglyMeasurable X P) {M : ℝ} (hX_bdd : ∀ ω, |X ω| ≤ M)
    (hX_mean : ∫ ω, X ω ∂P = 0) :
    Tendsto (fun n : ℕ => (n : ℝ) * ((∫ ω, U (w + X ω / (n : ℝ)) ∂P) - U w))
      atTop (𝓝 0) := by
  have hM_nonneg : 0 ≤ M := by
    have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact le_trans (abs_nonneg _) (hX_bdd hne.some)
  have hX_int : Integrable X P :=
    Integrable.of_bound hX_meas M (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hX_bdd ω)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (2 * (M + 1))
  have hη_pos : 0 < η := by positivity
  have h_deriv := (hasDerivAt_iff_isLittleO_nhds_zero.mp hU_diff).bound hη_pos
  rw [Metric.eventually_nhds_iff] at h_deriv
  obtain ⟨δ, hδ_pos, hδ⟩ := h_deriv
  obtain ⟨N, hN⟩ := exists_nat_gt (M / δ)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := le_trans (le_max_right N 1) hn
    exact_mod_cast this
  have hn_gt : M / δ < n := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
  have h_M_div_lt : M / (n : ℝ) < δ := (div_lt_iff₀ hn_pos).mpr (by
    have := (div_lt_iff₀ hδ_pos).mp hn_gt
    linarith)
  have h_int_U := integrable_utility_scaled P hU_cont (w := w) hX_meas hX_bdd n
  have h_int_lin : Integrable (fun ω => U w + U' * (X ω / (n : ℝ))) P :=
    (integrable_const _).add ((hX_int.div_const (n : ℝ)).const_mul U')
  have h_eq_int :
      (∫ ω, U (w + X ω / (n : ℝ)) ∂P) - U w =
        ∫ ω, (U (w + X ω / (n : ℝ)) - U w - U' * (X ω / (n : ℝ))) ∂P := by
    have h1 : (∫ ω, (U (w + X ω / (n : ℝ)) - U w - U' * (X ω / (n : ℝ))) ∂P) =
        (∫ ω, U (w + X ω / (n : ℝ)) ∂P) - ∫ ω, (U w + U' * (X ω / (n : ℝ))) ∂P := by
      rw [← integral_sub h_int_U h_int_lin]
      refine integral_congr_ae (Eventually.of_forall fun ω => by ring)
    have h2 : ∫ ω, (U w + U' * (X ω / (n : ℝ))) ∂P = U w := by
      rw [integral_add (integrable_const _) ((hX_int.div_const (n : ℝ)).const_mul U'),
        integral_const_mul, integral_div, hX_mean, zero_div, mul_zero, add_zero,
        integral_const]
      simp
    rw [h1, h2]
  have h_bound_pt : ∀ ω,
      |U (w + X ω / (n : ℝ)) - U w - U' * (X ω / (n : ℝ))| ≤ η * (M / (n : ℝ)) := by
    intro ω
    have h_small : dist (X ω / (n : ℝ)) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast]
      calc |X ω| / (n : ℝ) ≤ M / (n : ℝ) := div_le_div_of_nonneg_right (hX_bdd ω) hn_pos.le
        _ < δ := h_M_div_lt
    have h_o := hδ h_small
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at h_o
    have h_abs_le : |X ω / (n : ℝ)| ≤ M / (n : ℝ) := by
      rw [abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (hX_bdd ω) hn_pos.le
    calc |U (w + X ω / (n : ℝ)) - U w - U' * (X ω / (n : ℝ))|
        ≤ η * |X ω / (n : ℝ)| := by simpa [mul_comm] using h_o
      _ ≤ η * (M / (n : ℝ)) := mul_le_mul_of_nonneg_left h_abs_le hη_pos.le
  rw [Real.dist_eq, sub_zero, abs_mul, Nat.abs_cast, h_eq_int]
  have h_int_abs : |∫ ω, (U (w + X ω / (n : ℝ)) - U w - U' * (X ω / (n : ℝ))) ∂P| ≤
      η * (M / (n : ℝ)) := by
    calc |∫ ω, (U (w + X ω / (n : ℝ)) - U w - U' * (X ω / (n : ℝ))) ∂P|
        ≤ ∫ ω, |U (w + X ω / (n : ℝ)) - U w - U' * (X ω / (n : ℝ))| ∂P := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun ω => U (w + X ω / (n : ℝ)) - U w - U' * (X ω / (n : ℝ)))
      _ ≤ ∫ _ω, η * (M / (n : ℝ)) ∂P :=
          integral_mono (h_int_U.sub h_int_lin |>.norm.congr (Eventually.of_forall fun ω => by
            simp [Real.norm_eq_abs, sub_sub])) (integrable_const _) h_bound_pt
      _ = η * (M / (n : ℝ)) := by simp
  calc (n : ℝ) * |∫ ω, (U (w + X ω / (n : ℝ)) - U w - U' * (X ω / (n : ℝ))) ∂P|
      ≤ (n : ℝ) * (η * (M / (n : ℝ))) := mul_le_mul_of_nonneg_left h_int_abs hn_pos.le
    _ = η * M := by field_simp [hn_pos.ne']
    _ < ε := by
        dsimp only [η]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1))]
        nlinarith

/-- **The Arrow-Lind Theorem**:
for a risk-averse individual with strictly increasing continuous utility `U : ℝ → ℝ`
differentiable at `w` with `U'(w) > 0`, and a bounded zero-mean risky payoff `X : Ω → ℝ`
(`∫ ω, X ω ∂P = 0`), if `π : ℕ → ℝ` is the per-capita risk premium
(`U (w - π n) = 𝔼[U (w + X / n)]` and `|π n| ≤ M / n`), then the total social cost of risk
`n * π n → 0` as `n → ∞`. -/
theorem arrow_lind_theorem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {U : ℝ → ℝ} (hU_cont : Continuous U) {w U' : ℝ} (hU_diff : HasDerivAt U U' w)
    (hU'_pos : 0 < U')
    {X : Ω → ℝ} (hX_meas : AEStronglyMeasurable X P) {M : ℝ} (hX_bdd : ∀ ω, |X ω| ≤ M)
    (hX_mean : ∫ ω, X ω ∂P = 0)
    (π : ℕ → ℝ)
    (hπ_eq : ∀ n : ℕ, 1 ≤ n → U (w - π n) = ∫ ω, U (w + X ω / (n : ℝ)) ∂P)
    (hπ_bdd : ∀ n : ℕ, 1 ≤ n → |π n| ≤ M / (n : ℝ)) :
    Tendsto (fun n : ℕ => (n : ℝ) * π n) atTop (𝓝 0) := by
  have hM_nonneg : 0 ≤ M := by
    have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact le_trans (abs_nonneg _) (hX_bdd hne.some)
  have h_eu := expected_utility_first_order_zero P hU_cont hU_diff hX_meas hX_bdd hX_mean
  have h_deriv := (hasDerivAt_iff_isLittleO_nhds_zero.mp hU_diff).bound (by positivity : 0 < U' / 2)
  rw [Metric.eventually_nhds_iff] at h_deriv
  obtain ⟨δ, hδ_pos, hδ⟩ := h_deriv
  rw [Metric.tendsto_atTop] at h_eu ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h_eu (ε * U' / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (M / δ)
  refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_N1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_N2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h_pi_small : dist (-π n) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg]
    have h_gt : M / δ < n := lt_of_lt_of_le hN₂ (by exact_mod_cast hn_N2)
    have h_div : M / (n : ℝ) < δ := (div_lt_iff₀ hn_pos).mpr (by
      have := (div_lt_iff₀ hδ_pos).mp h_gt
      linarith)
    exact (hπ_bdd n hn1).trans_lt h_div
  have h_o := hδ h_pi_small
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_neg] at h_o
  have h_o' : |U (w + -π n) - U w - U' * -π n| ≤ U' / 2 * |π n| := by
    simpa [mul_comm] using h_o
  have h_lb : (U' / 2) * |π n| ≤ |U (w - π n) - U w| := by
    have h1 : |U' * π n| - |U (w + -π n) - U w - U' * -π n| ≤ |U (w - π n) - U w| := by
      have h_eq : U' * π n = (U (w + -π n) - U w - U' * -π n) - (U (w - π n) - U w) := by
        rw [← sub_eq_add_neg]
        ring
      have h_tri : |U' * π n| ≤ |U (w + -π n) - U w - U' * -π n| + |U (w - π n) - U w| := by
        rw [h_eq]
        exact abs_sub _ _
      linarith
    rw [abs_mul, abs_of_pos hU'_pos] at h1
    linarith
  have h_eu_n := hN₁ n hn_N1
  rw [Real.dist_eq, sub_zero, ← hπ_eq n hn1, abs_mul, Nat.abs_cast] at h_eu_n
  rw [Real.dist_eq, sub_zero, abs_mul, Nat.abs_cast]
  have h_mul : (U' / 2) * ((n : ℝ) * |π n|) ≤ (n : ℝ) * |U (w - π n) - U w| := by
    calc (U' / 2) * ((n : ℝ) * |π n|) = (n : ℝ) * ((U' / 2) * |π n|) := by ring
      _ ≤ (n : ℝ) * |U (w - π n) - U w| := mul_le_mul_of_nonneg_left h_lb hn_pos.le
  have h_lt : (U' / 2) * ((n : ℝ) * |π n|) < ε * U' / 2 := h_mul.trans_lt h_eu_n
  have h_div := (lt_div_iff₀' (by positivity : 0 < U' / 2)).mpr h_lt
  calc (n : ℝ) * |π n| < ε * U' / 2 / (U' / 2) := h_div
    _ = ε := by field_simp [hU'_pos.ne']

/-- **Arrow-Lind theorem with `C²` convergence rate `O(1/n)`**:
if in addition `U` is `C²` (`ContDiff ℝ 2 U`), then `∃ C N, ∀ n ≥ N, |n * π n| ≤ C / n`. -/
theorem arrow_lind_c2_rate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {U : ℝ → ℝ} (hU_c2 : ContDiff ℝ 2 U) {w : ℝ} (hU'_pos : 0 < deriv U w)
    {X : Ω → ℝ} (hX_meas : AEStronglyMeasurable X P) {M : ℝ} (hX_bdd : ∀ ω, |X ω| ≤ M)
    (hX_mean : ∫ ω, X ω ∂P = 0)
    (π : ℕ → ℝ)
    (hπ_eq : ∀ n : ℕ, 1 ≤ n → U (w - π n) = ∫ ω, U (w + X ω / (n : ℝ)) ∂P)
    (hπ_bdd : ∀ n : ℕ, 1 ≤ n → |π n| ≤ M / (n : ℝ)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n → |(n : ℝ) * π n| ≤ C / (n : ℝ) := by
  have hU_cont : Continuous U := hU_c2.continuous
  have hU_diff : HasDerivAt U (deriv U w) w :=
    (hU_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hU'_c1 : ContDiff ℝ 1 (deriv U) := by
    simpa using (contDiff_succ_iff_deriv (n := 1)).mp hU_c2 |>.2.2
  obtain ⟨L, s, hs_nhds, hs_lip⟩ := hU'_c1.locallyLipschitz w
  rw [Metric.mem_nhds_iff] at hs_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := hs_nhds
  have h_taylor : ∀ h : ℝ, |h| < r →
      |U (w + h) - U w - deriv U w * h| ≤ (L : ℝ) * h ^ 2 := by
    intro h hh
    by_cases hh0 : h = 0
    · simp [hh0]
    · have h_mvt : ∃ c : ℝ, |c - w| < |h| ∧ (U (w + h) - U w) / h = deriv U c := by
        rcases lt_or_gt_of_ne hh0 with hh_neg | hh_pos
        · have h_le : w + h < w := by linarith
          obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope U (deriv U) h_le
            hU_cont.continuousOn (fun x _ =>
              (hU_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt)
          refine ⟨c, abs_lt.mpr ⟨by linarith [hc1.1, abs_of_neg hh_neg],
            by linarith [hc1.2, abs_of_neg hh_neg]⟩, ?_⟩
          rw [hc2]
          field_simp [hh0]
          ring
        · have h_lt : w < w + h := by linarith
          obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope U (deriv U) h_lt
            hU_cont.continuousOn (fun x _ =>
              (hU_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt)
          refine ⟨c, abs_lt.mpr ⟨by linarith [hc1.1, abs_of_pos hh_pos],
            by linarith [hc1.2, abs_of_pos hh_pos]⟩, ?_⟩
          rw [hc2, add_sub_cancel_left]
      obtain ⟨c, hc_mem, hc_eq⟩ := h_mvt
      have hc_ball : c ∈ s := hr_sub (by rw [Metric.mem_ball, Real.dist_eq]; exact hc_mem.trans hh)
      have hw_ball : w ∈ s := hr_sub (Metric.mem_ball_self hr_pos)
      have h_dist_le : |deriv U c - deriv U w| ≤ (L : ℝ) * |c - w| := by
        simpa [Real.dist_eq] using hs_lip.dist_le_mul c hc_ball w hw_ball
      have hc_w_le : |c - w| ≤ |h| := hc_mem.le
      have h_eq : U (w + h) - U w - deriv U w * h = (deriv U c - deriv U w) * h := by
        rw [← hc_eq]
        field_simp [hh0]
      rw [h_eq, abs_mul]
      calc |deriv U c - deriv U w| * |h|
          ≤ ((L : ℝ) * |c - w|) * |h| := mul_le_mul_of_nonneg_right h_dist_le (abs_nonneg _)
        _ ≤ ((L : ℝ) * |h|) * |h| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_w_le (NNReal.coe_nonneg _))
              (abs_nonneg _)
        _ = (L : ℝ) * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hM_nonneg : 0 ≤ M := by
    have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact le_trans (abs_nonneg _) (hX_bdd hne.some)
  have h_deriv_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp hU_diff).bound
    (by positivity : 0 < deriv U w / 2)
  rw [Metric.eventually_nhds_iff] at h_deriv_o
  obtain ⟨δ, hδ_pos, hδ⟩ := h_deriv_o
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (M / r)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (M / δ)
  let N := max (max N₁ N₂) 1
  let C := 2 * (L : ℝ) * M ^ 2 / deriv U w
  refine ⟨C, N, by positivity, le_max_right _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h_M_lt_r : M / (n : ℝ) < r := by
    have h1 : M / r < n := lt_of_lt_of_le hN₁
      (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    exact (div_lt_iff₀ hn_pos).mpr (by have := (div_lt_iff₀ hr_pos).mp h1; linarith)
  have h_M_lt_d : M / (n : ℝ) < δ := by
    have h1 : M / δ < n := lt_of_lt_of_le hN₂
      (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    exact (div_lt_iff₀ hn_pos).mpr (by have := (div_lt_iff₀ hδ_pos).mp h1; linarith)
  have hX_int : Integrable X P :=
    Integrable.of_bound hX_meas M (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hX_bdd ω)
  have h_int_U := integrable_utility_scaled P hU_cont (w := w) hX_meas hX_bdd n
  have h_int_lin : Integrable (fun ω => U w + deriv U w * (X ω / (n : ℝ))) P :=
    (integrable_const _).add ((hX_int.div_const (n : ℝ)).const_mul (deriv U w))
  have h_eq_int :
      (∫ ω, U (w + X ω / (n : ℝ)) ∂P) - U w =
        ∫ ω, (U (w + X ω / (n : ℝ)) - U w - deriv U w * (X ω / (n : ℝ))) ∂P := by
    have h1 : (∫ ω, (U (w + X ω / (n : ℝ)) - U w - deriv U w * (X ω / (n : ℝ))) ∂P) =
        (∫ ω, U (w + X ω / (n : ℝ)) ∂P) - ∫ ω, (U w + deriv U w * (X ω / (n : ℝ))) ∂P := by
      rw [← integral_sub h_int_U h_int_lin]
      refine integral_congr_ae (Eventually.of_forall fun ω => by ring)
    have h2 : ∫ ω, (U w + deriv U w * (X ω / (n : ℝ))) ∂P = U w := by
      rw [integral_add (integrable_const _) ((hX_int.div_const (n : ℝ)).const_mul _),
        integral_const_mul, integral_div, hX_mean, zero_div, mul_zero, add_zero,
        integral_const]
      simp
    rw [h1, h2]
  have h_bound_pt : ∀ ω,
      |U (w + X ω / (n : ℝ)) - U w - deriv U w * (X ω / (n : ℝ))| ≤
        (L : ℝ) * (M / (n : ℝ)) ^ 2 := by
    intro ω
    have h_abs : |X ω / (n : ℝ)| ≤ M / (n : ℝ) := by
      rw [abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (hX_bdd ω) hn_pos.le
    refine (h_taylor (X ω / (n : ℝ)) (h_abs.trans_lt h_M_lt_r)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    rw [← sq_abs (X ω / (n : ℝ))]
    exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
  have h_eu_le : |∫ ω, U (w + X ω / (n : ℝ)) ∂P - U w| ≤ (L : ℝ) * (M / (n : ℝ)) ^ 2 := by
    rw [h_eq_int]
    calc |∫ ω, (U (w + X ω / (n : ℝ)) - U w - deriv U w * (X ω / (n : ℝ))) ∂P|
        ≤ ∫ ω, |U (w + X ω / (n : ℝ)) - U w - deriv U w * (X ω / (n : ℝ))| ∂P := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun ω => U (w + X ω / (n : ℝ)) - U w - deriv U w * (X ω / (n : ℝ)))
      _ ≤ ∫ _ω, (L : ℝ) * (M / (n : ℝ)) ^ 2 ∂P :=
          integral_mono (h_int_U.sub h_int_lin |>.norm.congr (Eventually.of_forall fun ω => by
            simp [Real.norm_eq_abs, sub_sub])) (integrable_const _) h_bound_pt
      _ = (L : ℝ) * (M / (n : ℝ)) ^ 2 := by simp
  have h_pi_small : dist (-π n) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg]
    exact (hπ_bdd n hn1).trans_lt h_M_lt_d
  have h_o := hδ h_pi_small
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_neg] at h_o
  have h_o' : |U (w + -π n) - U w - deriv U w * -π n| ≤ deriv U w / 2 * |π n| := by
    simpa [mul_comm] using h_o
  have h_lb : (deriv U w / 2) * |π n| ≤ |U (w - π n) - U w| := by
    have h1 : |deriv U w * π n| - |U (w + -π n) - U w - deriv U w * -π n| ≤
        |U (w - π n) - U w| := by
      have h_eq : deriv U w * π n =
          (U (w + -π n) - U w - deriv U w * -π n) - (U (w - π n) - U w) := by
        rw [← sub_eq_add_neg]
        ring
      have h_tri : |deriv U w * π n| ≤
          |U (w + -π n) - U w - deriv U w * -π n| + |U (w - π n) - U w| := by
        rw [h_eq]; exact abs_sub _ _
      linarith
    rw [abs_mul, abs_of_pos hU'_pos] at h1
    linarith
  rw [hπ_eq n hn1] at h_lb
  have h_pi_le : |π n| ≤ (2 * (L : ℝ) * M ^ 2 / deriv U w) / (n : ℝ) ^ 2 := by
    have h1 := h_lb.trans h_eu_le
    rw [div_pow] at h1
    have h2 : |π n| ≤ ((L : ℝ) * (M ^ 2 / (n : ℝ) ^ 2)) / (deriv U w / 2) :=
      (le_div_iff₀' (by positivity : 0 < deriv U w / 2)).mpr h1
    refine h2.trans_eq ?_
    ring
  rw [abs_mul, Nat.abs_cast]
  calc (n : ℝ) * |π n| ≤ (n : ℝ) * (C / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h_pi_le hn_pos.le
    _ = C / (n : ℝ) := by field_simp [hn_pos.ne']

end ArrowLind
