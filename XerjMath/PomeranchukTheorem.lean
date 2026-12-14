module

public import Mathlib

/-!
# Pomeranchuk's Theorem (`Q4455003`)

This file formalizes Lindelöf's theorem (Phragmén-Lindelöf principle with asymptotic limits
along the real axis) on the upper half-plane `{z : ℂ | 0 < z.im}` and deduces
**Pomeranchuk's theorem** in scattering theory: if the forward scattering amplitude `F(E)`
is holomorphic in the upper half-plane, continuous up to the real axis with subexponential
growth, and `F(E) / (E + i)` has finite high-energy limits along `+∞` (particle scattering)
and `-∞` (antiparticle scattering via crossing symmetry), then the two limits coincide, so the
asymptotic total cross-sections are equal (`sigma_pos = sigma_neg`).

## Main Results

1. `PomeranchukTheorem.lindelof_upperHalfPlane_of_bounded`:
   If `f : ℂ → ℂ` is holomorphic on `{z | 0 < z.im}`, continuous and bounded on `{z | 0 ≤ z.im}`,
   and tends to `L_pos` as `x → +∞` and to `L_neg` as `x → -∞` along `ℝ`, then `L_pos = L_neg`.
2. `PomeranchukTheorem.bounded_upperHalfPlane_of_subexponential`:
   If `f` is holomorphic on `{z | 0 < z.im}`, continuous on `{z | 0 ≤ z.im}`, bounded by `M`
   on `ℝ`, and has subexponential growth on `{z | 0 ≤ z.im}`, then `‖f z‖ ≤ M` on `{z | 0 ≤ z.im}`.
3. `PomeranchukTheorem.lindelof_upperHalfPlane_of_subexponential`:
   Lindelöf's theorem for subexponentially growing functions on the upper half-plane.
4. `PomeranchukTheorem.pomeranchuk_theorem`:
   Pomeranchuk's equality of asymptotic particle and antiparticle total cross-sections
   `sigma_pos = sigma_neg` from forward-amplitude analyticity, subexponential growth, and the optical theorem.
-/

public section

namespace PomeranchukTheorem

open Complex Filter Topology

/-! ### 1. Conjugate-reflection holomorphicity on the upper half-plane -/

private lemma hasDerivAt_conj_reflect {f : ℂ → ℂ} {z₀ f' : ℂ}
    (hf : HasDerivAt f f' (-star z₀)) :
    HasDerivAt (fun z : ℂ => star (f (-star z))) (-star f') z₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have h_eq : slope (fun w => star (f (-star w))) z₀ =
      fun z => -star (slope f (-star z₀) (-star z)) := by
    ext z
    simp only [slope_def_field]
    have h_sub : -star z - -star z₀ = -star (z - z₀) := by simp; ring
    rw [h_sub]
    simp only [star_div₀, star_sub, star_neg, star_star, div_neg, neg_neg]
  rw [h_eq]
  have h_tend : Tendsto (fun z : ℂ => -star z) (𝓝[≠] z₀) (𝓝[≠] (-star z₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun z : ℂ => -star z) := continuous_neg.comp continuous_star
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro h_eq_z
      apply hz
      have := congrArg (fun w => -star w) h_eq_z
      simpa using this
  exact (continuous_neg.comp continuous_star).continuousAt.tendsto.comp (hf.comp h_tend)

private lemma diffContOnCl_conj_reflect {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.im}) :
    DiffContOnCl ℂ (fun z : ℂ => star (f (-star z))) {z : ℂ | 0 < z.im} := by
  constructor
  · intro z hz
    have hz' : -star z ∈ {w : ℂ | 0 < w.im} := by simpa using hz
    have hf' := (hf.differentiableAt (isOpen_lt continuous_const continuous_im) hz').hasDerivAt
    exact (hasDerivAt_conj_reflect hf').differentiableAt.differentiableWithinAt
  · rw [closure_setOfPred_lt_im]
    have hc : ContinuousOn (fun z : ℂ => -star z) {z : ℂ | 0 ≤ z.im} :=
      (continuous_neg.comp continuous_star).continuousOn
    refine continuous_star.comp_continuousOn (hf.continuousOn.comp hc fun z hz => ?_)
    rw [closure_setOfPred_lt_im]
    simpa using hz

/-! ### 2. Lindelöf's Theorem on the Upper Half-Plane (Bounded Case) -/

/-- Auxiliary lemma: if `f` is holomorphic on `{Im z > 0}`, continuous and bounded by `M` on
`{Im z ≥ 0}`, and `f x → L` as `x → +∞` along `ℝ`, then `f (I * y) → L` as `y → +∞`. -/
private lemma tendsto_im_axis_of_tendsto_atTop {f : ℂ → ℂ} {M : ℝ} {L : ℂ}
    (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.im})
    (hM : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ M)
    (h_lim : Tendsto (fun x : ℝ => f x) atTop (𝓝 L)) :
    Tendsto (fun y : ℝ => f (I * y)) atTop (𝓝 L) := by
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 le_rfl)
  let M' := max M ‖L‖ + 1
  have hM'_pos : 0 < M' := by positivity
  have h_bd_diff : ∀ z : ℂ, 0 ≤ z.im → ‖f z - L‖ ≤ 2 * M' := fun z hz => by
    calc ‖f z - L‖ ≤ ‖f z‖ + ‖L‖ := norm_sub_le _ _
      _ ≤ M + ‖L‖ := add_le_add (hM z hz) le_rfl
      _ ≤ M' + M' := add_le_add (le_trans (le_max_left M ‖L‖) (by dsimp [M']; linarith))
          (le_trans (le_max_right M ‖L‖) (by dsimp [M']; linarith))
      _ = 2 * M' := by ring
  have h_refl := diffContOnCl_conj_reflect hf
  -- Show `‖f (I * y) - L‖ ^ 2 ≤ ε` for all `ε > 0` and sufficiently large `y`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min 1 (ε ^ 2 / (8 * M' + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨R, hR_pos, hR⟩ : ∃ R > 0, ∀ x : ℝ, R ≤ x → ‖f x - L‖ ≤ δ := by
    obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp h_lim) δ hδ_pos
    refine ⟨max R₁ 1, by positivity, fun x hx => ?_⟩
    simpa [Complex.dist_eq] using (hR₁ x (le_trans (le_max_left _ _) hx)).le
  let R₀ := max 1 ((4 * M' * R) / δ)
  have hR₀_pos : 0 < R₀ := by positivity
  -- Define `h w = (f (I * w) - L) * (star (f (I * star w)) - star L) * (I * w / (I * w + I * R₀))`
  -- on the right half-plane `{w | 0 < w.re}`.
  let φ : ℂ → ℂ := fun w => I * w
  let h : ℂ → ℂ := fun w =>
    (f (I * w) - L) * (star (f (-star (I * w))) - star L) * ((I * w) / (I * w + I * (R₀ : ℂ)))
  have h_rot_mem : ∀ {w : ℂ}, 0 < w.re → 0 < (I * w).im := fun hw => by simpa using hw
  have h_rot_cl : ∀ {w : ℂ}, 0 ≤ w.re → 0 ≤ (I * w).im := fun hw => by simpa using hw
  have h_den_ne : ∀ {w : ℂ}, 0 ≤ w.re → I * w + I * (R₀ : ℂ) ≠ 0 := by
    intro w hw h0
    have him : (I * w + I * (R₀ : ℂ)).im = 0 := by rw [h0]; simp
    simp only [add_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, ofReal_re] at him
    linarith
  have hh_diff : DiffContOnCl ℂ h {w : ℂ | 0 < w.re} := by
    have h_mulI : DiffContOnCl ℂ (fun w : ℂ => I * w) {w : ℂ | 0 < w.re} :=
      (differentiable_const I |>.mul differentiable_id).diffContOnCl
    have hf_comp : DiffContOnCl ℂ (fun w => f (I * w) - L) {w : ℂ | 0 < w.re} := by
      have hc : DiffContOnCl ℂ (fun w => f (I * w)) {w : ℂ | 0 < w.re} := by
        constructor
        · intro w hw
          exact (hf.differentiableAt (isOpen_lt continuous_const continuous_im) (h_rot_mem hw)).comp w
            (h_mulI.differentiableAt (isOpen_lt continuous_const continuous_re) hw) |>.differentiableWithinAt
        · rw [closure_setOfPred_lt_re]
          refine hf.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun w hw => ?_
          rw [closure_setOfPred_lt_im]
          exact h_rot_cl hw
      exact ⟨hc.1.sub (differentiableOn_const L), hc.2.sub continuousOn_const⟩
    have hr_comp : DiffContOnCl ℂ (fun w => star (f (-star (I * w))) - star L) {w : ℂ | 0 < w.re} := by
      have hc : DiffContOnCl ℂ (fun w => star (f (-star (I * w)))) {w : ℂ | 0 < w.re} := by
        constructor
        · intro w hw
          exact (h_refl.differentiableAt (isOpen_lt continuous_const continuous_im) (h_rot_mem hw)).comp w
            (h_mulI.differentiableAt (isOpen_lt continuous_const continuous_re) hw) |>.differentiableWithinAt
        · rw [closure_setOfPred_lt_re]
          refine h_refl.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun w hw => ?_
          rw [closure_setOfPred_lt_im]
          exact h_rot_cl hw
      exact ⟨hc.1.sub (differentiableOn_const (star L)), hc.2.sub continuousOn_const⟩
    have hq_comp : DiffContOnCl ℂ (fun w => (I * w) / (I * w + I * (R₀ : ℂ))) {w : ℂ | 0 < w.re} := by
      constructor
      · intro w hw
        exact ((h_mulI.differentiableAt (isOpen_lt continuous_const continuous_re) hw).div
          ((h_mulI.differentiableAt (isOpen_lt continuous_const continuous_re) hw).add (differentiableAt_const _))
          (h_den_ne hw.le)).differentiableWithinAt
      · rw [closure_setOfPred_lt_re]
        refine (continuous_const.mul continuous_id).continuousOn.div
          ((continuous_const.mul continuous_id).continuousOn.add continuousOn_const) fun w hw => ?_
        exact h_den_ne hw
    exact ⟨(hf_comp.1.mul hr_comp.1).mul hq_comp.1, (hf_comp.2.mul hr_comp.2).mul hq_comp.2⟩
  -- Bound on `h` in the closed right half-plane (to get `O(1)` growth and boundedness on `[0, ∞)`)
  have hh_frac_le : ∀ w : ℂ, 0 ≤ w.re → ‖(I * w) / (I * w + I * (R₀ : ℂ))‖ ≤ 1 := by
    intro w hw
    rw [norm_div, div_le_one (norm_pos_iff.mpr (h_den_ne hw))]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, ofReal_re, ofReal_im,
      mul_zero, sub_zero, add_im, mul_im, zero_add]
    nlinarith [hw, hR₀_pos]
  have hh_global_bd : ∀ w : ℂ, 0 ≤ w.re → ‖h w‖ ≤ (2 * M') ^ 2 := by
    intro w hw
    dsimp [h]
    rw [norm_mul, norm_mul]
    have h1 : ‖f (I * w) - L‖ ≤ 2 * M' := h_bd_diff (I * w) (h_rot_cl hw)
    have h2 : ‖star (f (-star (I * w))) - star L‖ ≤ 2 * M' := by
      have h_eq : star (f (-star (I * w))) - star L = star (f (-star (I * w)) - L) := by simp
      rw [h_eq, norm_star]
      exact h_bd_diff (-star (I * w)) (by simpa using h_rot_cl hw)
    have h3 : ‖(I * w) / (I * w + I * (R₀ : ℂ))‖ ≤ 1 := hh_frac_le w hw
    calc ‖f (I * w) - L‖ * ‖star (f (-star (I * w))) - star L‖ *
          ‖(I * w) / (I * w + I * (R₀ : ℂ))‖
        ≤ (2 * M') * (2 * M') * 1 := by
          refine mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3
            (norm_nonneg _) (by positivity)
      _ = (2 * M') ^ 2 := by ring
  -- Bound on the imaginary axis `w = y * I`: `‖h (y * I)‖ ≤ 2 * M' * δ`
  have hh_im_bd : ∀ y : ℝ, ‖h (y * I)‖ ≤ 2 * M' * δ := by
    intro y
    dsimp [h]
    have h_iy : I * ((y : ℂ) * I) = -(y : ℂ) := by
      calc I * ((y : ℂ) * I) = (y : ℂ) * (I * I) := by ring
        _ = -(y : ℂ) := by rw [I_mul_I]; ring
    have h_refl_iy : -(starRingEnd ℂ) (-(y : ℂ)) = (y : ℂ) := by simp
    rw [h_iy, h_refl_iy, norm_mul, norm_mul]
    have h_frac : ‖(-(y : ℂ)) / (-(y : ℂ) + I * (R₀ : ℂ))‖ ≤ 1 := by
      have := hh_frac_le ((y : ℂ) * I) (by simp)
      rwa [h_iy] at this
    by_cases hy : R ≤ |y|
    · rcases le_total 0 y with hy0 | hy0
      · have hyR : R ≤ y := by rwa [abs_of_nonneg hy0] at hy
        have h2 : ‖star (f (y : ℂ)) - star L‖ ≤ δ := by
          have : star (f (y : ℂ)) - star L = star (f (y : ℂ) - L) := by simp
          rw [this, norm_star]
          exact hR y hyR
        have h1 : ‖f (-(y : ℂ)) - L‖ ≤ 2 * M' := h_bd_diff (-(y : ℂ)) (by simp)
        calc ‖f (-(y : ℂ)) - L‖ * ‖star (f (y : ℂ)) - star L‖ *
              ‖(-(y : ℂ)) / (-(y : ℂ) + I * (R₀ : ℂ))‖
            ≤ (2 * M') * δ * 1 :=
              mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h_frac
                (norm_nonneg _) (by positivity)
          _ = 2 * M' * δ := by ring
      · have hyR : R ≤ -y := by rwa [abs_of_nonpos hy0] at hy
        have h1 : ‖f (-(y : ℂ)) - L‖ ≤ δ := by
          simpa using hR (-y) hyR
        have h2 : ‖star (f (y : ℂ)) - star L‖ ≤ 2 * M' := by
          have : star (f (y : ℂ)) - star L = star (f (y : ℂ) - L) := by simp
          rw [this, norm_star]
          exact h_bd_diff (y : ℂ) (by simp)
        calc ‖f (-(y : ℂ)) - L‖ * ‖star (f (y : ℂ)) - star L‖ *
              ‖(-(y : ℂ)) / (-(y : ℂ) + I * (R₀ : ℂ))‖
            ≤ δ * (2 * M') * 1 :=
              mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h_frac
                (norm_nonneg _) (by positivity)
          _ = 2 * M' * δ := by ring
    · push Not at hy
      have h1 : ‖f (-(y : ℂ)) - L‖ ≤ 2 * M' := h_bd_diff (-(y : ℂ)) (by simp)
      have h2 : ‖star (f (y : ℂ)) - star L‖ ≤ 2 * M' := by
        have : star (f (y : ℂ)) - star L = star (f (y : ℂ) - L) := by simp
        rw [this, norm_star]
        exact h_bd_diff (y : ℂ) (by simp)
      have h_frac_small : ‖(-(y : ℂ)) / (-(y : ℂ) + I * (R₀ : ℂ))‖ ≤ R / R₀ := by
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        have h_den_ge : R₀ ≤ ‖-(y : ℂ) + I * (R₀ : ℂ)‖ := by
          rw [← sq_le_sq₀ hR₀_pos.le (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
          simp only [add_re, neg_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero,
            zero_mul, sub_zero, add_zero, add_im, neg_im, neg_zero, mul_im, one_mul, zero_add]
          nlinarith [sq_nonneg y]
        calc |y| / ‖-(y : ℂ) + I * (R₀ : ℂ)‖ ≤ |y| / R₀ :=
              div_le_div_of_nonneg_left (abs_nonneg y) hR₀_pos h_den_ge
          _ ≤ R / R₀ := div_le_div_of_nonneg_right hy.le hR₀_pos.le
      have hR₀_ge : (4 * M' * R) / δ ≤ R₀ := le_max_right _ _
      have h_prod : (2 * M') * (2 * M') * (R / R₀) ≤ 2 * M' * δ := by
        have h1' : 4 * M' * R ≤ δ * R₀ := by linarith [(div_le_iff₀ hδ_pos).mp hR₀_ge]
        calc (2 * M') * (2 * M') * (R / R₀)
            = M' * (4 * M' * R) / R₀ := by ring
          _ ≤ M' * (δ * R₀) / R₀ := by
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hM'_pos.le) hR₀_pos.le
          _ = M' * δ := by field_simp [hR₀_pos.ne']
          _ ≤ 2 * M' * δ := by nlinarith
      calc ‖f (-(y : ℂ)) - L‖ * ‖star (f (y : ℂ)) - star L‖ *
            ‖(-(y : ℂ)) / (-(y : ℂ) + I * (R₀ : ℂ))‖
          ≤ (2 * M') * (2 * M') * (R / R₀) :=
            mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h_frac_small
              (norm_nonneg _) (by positivity)
        _ ≤ 2 * M' * δ := h_prod
  -- Apply Phragmen-Lindelof in the right half-plane with `c = 0 < 2, B = 0`.
  have hh_growth : ∃ c < (2 : ℝ), ∃ B : ℝ,
      h =O[Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 < w.re}] fun w => Real.exp (B * ‖w‖ ^ c) := by
    refine ⟨0, by norm_num, 0, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨(2 * M') ^ 2, ?_⟩
    filter_upwards [inf_le_right (b := 𝓟 {w : ℂ | 0 < w.re}) (mem_principal_self _)] with w hw
    simpa using hh_global_bd w hw.le
  have hh_re_bd' : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖h x‖ := by
    refine ⟨(2 * M') ^ 2, Filter.eventually_map.mpr ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    exact hh_global_bd (x : ℂ) (by simpa using hx)
  have hh_pl : ∀ y : ℝ, 0 ≤ y → ‖h y‖ ≤ 2 * M' * δ := fun y hy =>
    PhragmenLindelof.right_half_plane_of_bounded_on_real hh_diff hh_growth hh_re_bd' hh_im_bd
      (by simpa using hy)
  -- For `y ≥ R₀`, `‖h y‖ = ‖f (I * y) - L‖^2 * (y / (y + R₀))`, and `y / (y + R₀) ≥ 1 / 2`.
  refine ⟨R₀, fun y hy => ?_⟩
  have hy_pos : 0 < y := lt_of_lt_of_le hR₀_pos hy
  have h_hy := hh_pl y hy_pos.le
  have h_hy_eq : ‖h y‖ = ‖f (I * (y : ℂ)) - L‖ ^ 2 * (y / (y + R₀)) := by
    dsimp [h]
    have h_refl_y : -(starRingEnd ℂ) (I * (y : ℂ)) = I * (y : ℂ) := by simp
    rw [h_refl_y, norm_mul, norm_mul]
    have h_prod_sq : ‖f (I * (y : ℂ)) - L‖ *
        ‖(starRingEnd ℂ) (f (I * (y : ℂ))) - (starRingEnd ℂ) L‖ =
        ‖f (I * (y : ℂ)) - L‖ ^ 2 := by
      have : (starRingEnd ℂ) (f (I * (y : ℂ))) - (starRingEnd ℂ) L =
          (starRingEnd ℂ) (f (I * (y : ℂ)) - L) := by simp
      rw [this, Complex.norm_conj, sq]
    have h_frac_eq : ‖(I * (y : ℂ)) / (I * (y : ℂ) + I * (R₀ : ℂ))‖ = y / (y + R₀) := by
      have h_num : I * (y : ℂ) = ((y : ℂ) * I) := by ring
      have h_den : (y : ℂ) * I + I * (R₀ : ℂ) = (((y + R₀ : ℝ) : ℂ) * I) := by push_cast; ring
      rw [norm_div, h_num, h_den, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hy_pos.le,
        Real.norm_of_nonneg (by linarith)]
    rw [h_prod_sq, h_frac_eq]
  have h_half : 1 / 2 ≤ y / (y + R₀) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h_sq_le : ‖f (I * (y : ℂ)) - L‖ ^ 2 * (1 / 2) ≤ 2 * M' * δ := by
    calc ‖f (I * (y : ℂ)) - L‖ ^ 2 * (1 / 2)
        ≤ ‖f (I * (y : ℂ)) - L‖ ^ 2 * (y / (y + R₀)) :=
          mul_le_mul_of_nonneg_left h_half (sq_nonneg _)
      _ = ‖h y‖ := h_hy_eq.symm
      _ ≤ 2 * M' * δ := h_hy
  have h_sq_lt : ‖f (I * (y : ℂ)) - L‖ ^ 2 < ε ^ 2 := by
    have h1 : ‖f (I * (y : ℂ)) - L‖ ^ 2 ≤ 4 * M' * δ := by linarith
    have h2 : δ ≤ ε ^ 2 / (8 * M' + 1) := min_le_right _ _
    have h3 : 4 * M' * δ ≤ 4 * M' * (ε ^ 2 / (8 * M' + 1)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 4 * M' * (ε ^ 2 / (8 * M' + 1)) < ε ^ 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos hε]
    exact lt_of_le_of_lt (h1.trans h3) h4
  have h_norm_lt : ‖f (I * (y : ℂ)) - L‖ < ε := by
    rw [← sq_lt_sq₀ (norm_nonneg _) hε.le]
    exact h_sq_lt
  simpa [Complex.dist_eq] using h_norm_lt

/-- **Lindelöf's theorem (bounded case)** on the upper half-plane: if `f` is holomorphic on
`{Im z > 0}`, continuous and bounded on `{Im z ≥ 0}`, and has finite limits `L_pos` as `x → +∞`
and `L_neg` as `x → -∞` along `ℝ`, then `L_pos = L_neg`. -/
theorem lindelof_upperHalfPlane_of_bounded {f : ℂ → ℂ} {M : ℝ} {L_pos L_neg : ℂ}
    (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.im})
    (hM : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ M)
    (h_top : Tendsto (fun x : ℝ => f x) atTop (𝓝 L_pos))
    (h_bot : Tendsto (fun x : ℝ => f x) atBot (𝓝 L_neg)) :
    L_pos = L_neg := by
  have h1 : Tendsto (fun y : ℝ => f (I * y)) atTop (𝓝 L_pos) :=
    tendsto_im_axis_of_tendsto_atTop hf hM h_top
  have hf_refl := diffContOnCl_conj_reflect hf
  have hM_refl : ∀ z : ℂ, 0 ≤ z.im → ‖star (f (-star z))‖ ≤ M := fun z hz => by
    rw [norm_star]; exact hM (-star z) (by simpa using hz)
  have h_bot_refl : Tendsto (fun x : ℝ => star (f (-star (x : ℂ)))) atTop (𝓝 (star L_neg)) := by
    have h_eq : (fun x : ℝ => star (f (-star (x : ℂ)))) = fun x : ℝ => star (f ((-x : ℝ) : ℂ)) := by
      ext x; simp
    rw [h_eq]
    exact continuous_star.continuousAt.tendsto.comp (h_bot.comp tendsto_neg_atTop_atBot)
  have h2_star : Tendsto (fun y : ℝ => star (f (-star (I * (y : ℂ))))) atTop (𝓝 (star L_neg)) :=
    tendsto_im_axis_of_tendsto_atTop hf_refl hM_refl h_bot_refl
  have h2 : Tendsto (fun y : ℝ => f (I * y)) atTop (𝓝 L_neg) := by
    have h_comp := continuous_star.continuousAt.tendsto.comp h2_star
    simpa [Function.comp_def] using h_comp
  exact tendsto_nhds_unique h1 h2

/-! ### 3. Subexponential Growth Extension (Phragmén-Lindelöf + Lindelöf) -/

/-- **Phragmén-Lindelöf boundedness** on the upper half-plane: if `f` is holomorphic on
`{Im z > 0}`, continuous on `{Im z ≥ 0}`, bounded by `M` on `ℝ`, and has subexponential
growth (`∀ ε > 0, ∃ C, ∀ z, 0 ≤ z.im → ‖f z‖ ≤ C * exp (ε * ‖z‖)`), then `‖f z‖ ≤ M`
for all `z` with `0 ≤ z.im`. -/
theorem bounded_upperHalfPlane_of_subexponential {f : ℂ → ℂ} {M : ℝ}
    (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.im})
    (h_real : ∀ x : ℝ, ‖f x‖ ≤ M)
    (h_subexp : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ C * Real.exp (ε * ‖z‖)) :
    ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ M := by
  intro z hz
  have h_delta : ∀ δ : ℝ, 0 < δ → ‖Complex.exp (-(δ : ℂ) * (-I * z)) * f z‖ ≤ M := by
    intro δ hδ
    let g : ℂ → ℂ := fun w => Complex.exp (-(δ : ℂ) * w) * f (I * w)
    have hg_diff : DiffContOnCl ℂ g {w : ℂ | 0 < w.re} := by
      have h_exp : DiffContOnCl ℂ (fun w : ℂ => Complex.exp (-(δ : ℂ) * w)) {w : ℂ | 0 < w.re} :=
        (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)).diffContOnCl
      have h_mulI : DiffContOnCl ℂ (fun w : ℂ => I * w) {w : ℂ | 0 < w.re} :=
        ((differentiable_const I).mul differentiable_id).diffContOnCl
      have hf_comp : DiffContOnCl ℂ (fun w => f (I * w)) {w : ℂ | 0 < w.re} := by
        constructor
        · intro w hw
          exact (hf.differentiableAt (isOpen_lt continuous_const continuous_im) (by simpa using hw)).comp w
            (h_mulI.differentiableAt (isOpen_lt continuous_const continuous_re) hw) |>.differentiableWithinAt
        · rw [closure_setOfPred_lt_re]
          refine hf.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun w hw => ?_
          rw [closure_setOfPred_lt_im]; simpa using hw
      exact ⟨h_exp.1.mul hf_comp.1, h_exp.2.mul hf_comp.2⟩
    obtain ⟨C, hC⟩ := h_subexp δ hδ
    have hg_growth : ∃ c < (2 : ℝ), ∃ B : ℝ,
        g =O[Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 < w.re}] fun w => Real.exp (B * ‖w‖ ^ c) := by
      refine ⟨1, by norm_num, δ, ?_⟩
      rw [Asymptotics.isBigO_iff]
      refine ⟨max C 0, ?_⟩
      filter_upwards [inf_le_right (b := 𝓟 {w : ℂ | 0 < w.re}) (mem_principal_self _)] with w hw
      dsimp [g]
      rw [norm_mul, Complex.norm_exp]
      have h_exp_le : Real.exp ((-(δ : ℂ) * w).re) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, zero_mul, sub_zero]
        nlinarith [hw.le, hδ]
      have h_f_le : ‖f (I * w)‖ ≤ C * Real.exp (δ * ‖w‖) := by
        have := hC (I * w) (by simpa using hw.le)
        rwa [norm_mul, Complex.norm_I, one_mul] at this
      have h_rhs_nonneg : 0 ≤ Real.exp (δ * ‖w‖ ^ (1 : ℝ)) := (Real.exp_pos _).le
      calc Real.exp ((-(δ : ℂ) * w).re) * ‖f (I * w)‖
          ≤ 1 * (C * Real.exp (δ * ‖w‖)) :=
            mul_le_mul h_exp_le h_f_le (norm_nonneg _) zero_le_one
        _ ≤ max C 0 * Real.exp (δ * ‖w‖ ^ (1 : ℝ)) := by
            rw [one_mul, Real.rpow_one]
            exact mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le
        _ = max C 0 * ‖Real.exp (δ * ‖w‖ ^ (1 : ℝ))‖ := by
            rw [Real.norm_of_nonneg h_rhs_nonneg]
    have hg_re_bd : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖g x‖ := by
      refine ⟨max C 0, Filter.eventually_map.mpr ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      dsimp [g]
      rw [norm_mul, Complex.norm_exp]
      have h_exp_eq : (-(δ : ℂ) * (x : ℂ)).re = -δ * x := by simp
      have h_f_le : ‖f (I * (x : ℂ))‖ ≤ C * Real.exp (δ * x) := by
        have := hC (I * (x : ℂ)) (by simpa using hx)
        rwa [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hx] at this
      rw [h_exp_eq]
      calc Real.exp (-δ * x) * ‖f (I * (x : ℂ))‖
          ≤ Real.exp (-δ * x) * (C * Real.exp (δ * x)) :=
            mul_le_mul_of_nonneg_left h_f_le (Real.exp_pos _).le
        _ = C * (Real.exp (-δ * x) * Real.exp (δ * x)) := by ring
        _ = C * Real.exp 0 := by rw [← Real.exp_add]; ring_nf
        _ = C := by simp
        _ ≤ max C 0 := le_max_left _ _
    have hg_im_bd : ∀ y : ℝ, ‖g (y * I)‖ ≤ M := fun y => by
      dsimp [g]
      rw [norm_mul, Complex.norm_exp]
      have h_re0 : (-(δ : ℂ) * ((y : ℂ) * I)).re = 0 := by simp
      have h_iy : I * ((y : ℂ) * I) = ((-y : ℝ) : ℂ) := by
        calc I * ((y : ℂ) * I) = (y : ℂ) * (I * I) := by ring
          _ = ((-y : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
      rw [h_re0, Real.exp_zero, one_mul, h_iy]
      exact h_real (-y)
    have h_pl := PhragmenLindelof.right_half_plane_of_bounded_on_real hg_diff hg_growth hg_re_bd
      hg_im_bd (z := -I * z) (by simpa using hz)
    have h_iz : I * (-I * z) = z := by
      calc I * (-I * z) = -(I * I) * z := by ring
        _ = z := by rw [I_mul_I]; ring
    dsimp [g] at h_pl
    rw [h_iz] at h_pl
    exact h_pl
  have h_tend : Tendsto (fun δ : ℝ => ‖Complex.exp (-(δ : ℂ) * (-I * z)) * f z‖) (𝓝[>] 0)
      (𝓝 ‖f z‖) := by
    have h0 : Tendsto (fun δ : ℝ => Complex.exp (-(δ : ℂ) * (-I * z)) * f z) (𝓝[>] 0)
        (𝓝 (Complex.exp (-(0 : ℂ) * (-I * z)) * f z)) := by
      refine Continuous.continuousAt ?_ |>.tendsto.mono_left nhdsWithin_le_nhds
      exact (Complex.continuous_exp.comp ((continuous_ofReal.neg).mul continuous_const)).mul
        continuous_const
    simpa using h0.norm
  exact le_of_tendsto h_tend (eventually_nhdsWithin_of_forall fun δ hδ => h_delta δ hδ)

/-- **Lindelöf's theorem (subexponential growth)** on the upper half-plane: if `f` is holomorphic
on `{Im z > 0}`, continuous on `{Im z ≥ 0}` with subexponential growth, and has finite limits
`L_pos` as `x → +∞` and `L_neg` as `x → -∞` along `ℝ`, then `L_pos = L_neg`. -/
theorem lindelof_upperHalfPlane_of_subexponential {f : ℂ → ℂ} {L_pos L_neg : ℂ}
    (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.im})
    (h_subexp : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ C * Real.exp (ε * ‖z‖))
    (h_top : Tendsto (fun x : ℝ => f x) atTop (𝓝 L_pos))
    (h_bot : Tendsto (fun x : ℝ => f x) atBot (𝓝 L_neg)) :
    L_pos = L_neg := by
  have h_real_bd : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M := by
    obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp h_top) 1 zero_lt_one
    obtain ⟨R₂_neg, hR₂_neg⟩ := (Metric.tendsto_atTop.mp (h_bot.comp tendsto_neg_atTop_atBot)) 1 zero_lt_one
    let R₂ := -R₂_neg
    have hR₂ : ∀ x ≤ R₂, dist (f x) L_neg < 1 := fun x hx => by
      have := hR₂_neg (-x) (by dsimp [R₂] at hx; linarith)
      simpa using this
    let a := min R₁ R₂
    let b := max R₁ R₂
    have h_cont_real : ContinuousOn (fun x : ℝ => ‖f x‖) (Set.Icc a b) := by
      refine ContinuousOn.norm ?_
      refine hf.continuousOn.comp continuous_ofReal.continuousOn fun x _ => ?_
      rw [closure_setOfPred_lt_im]; simp
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn h_cont_real).bddAbove
    refine ⟨max M₀ (max (‖L_pos‖ + 1) (‖L_neg‖ + 1)), fun x => ?_⟩
    by_cases hx1 : R₁ ≤ x
    · have h1 : ‖f x - L_pos‖ < 1 := by simpa [Complex.dist_eq] using hR₁ x hx1
      have : ‖f x‖ ≤ ‖L_pos‖ + 1 := by
        calc ‖f x‖ = ‖(f x - L_pos) + L_pos‖ := by ring_nf
          _ ≤ ‖f x - L_pos‖ + ‖L_pos‖ := norm_add_le _ _
          _ ≤ 1 + ‖L_pos‖ := add_le_add h1.le le_rfl
          _ = ‖L_pos‖ + 1 := by ring
      exact this.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · by_cases hx2 : x ≤ R₂
      · have h2 : ‖f x - L_neg‖ < 1 := by simpa [Complex.dist_eq] using hR₂ x hx2
        have : ‖f x‖ ≤ ‖L_neg‖ + 1 := by
          calc ‖f x‖ = ‖(f x - L_neg) + L_neg‖ := by ring_nf
            _ ≤ ‖f x - L_neg‖ + ‖L_neg‖ := norm_add_le _ _
            _ ≤ 1 + ‖L_neg‖ := add_le_add h2.le le_rfl
            _ = ‖L_neg‖ + 1 := by ring
        exact this.trans (le_trans (le_max_right _ _) (le_max_right _ _))
      · push Not at hx1 hx2
        have hx_icc : x ∈ Set.Icc a b := ⟨le_trans (min_le_right _ _) hx2.le,
          le_trans hx1.le (le_max_left _ _)⟩
        exact (hM₀ ⟨x, hx_icc, rfl⟩).trans (le_max_left _ _)
  obtain ⟨M, hM_real⟩ := h_real_bd
  exact lindelof_upperHalfPlane_of_bounded hf
    (bounded_upperHalfPlane_of_subexponential hf hM_real h_subexp) h_top h_bot

/-! ### 4. Pomeranchuk's Theorem -/

/-- **Pomeranchuk's theorem**: Suppose the forward scattering amplitude `F : ℂ → ℂ` is
holomorphic on the upper half-plane `{Im E > 0}`, continuous on `{Im E ≥ 0}`, and
`f(E) = F(E) / (E + i)` has subexponential growth on `{Im E ≥ 0}`. If the particle
and antiparticle total cross-sections (given by the optical theorem) have finite
high-energy limits `sigma_pos, sigma_neg : ℝ` as `E → +∞` (with `F(E) / (E + i)` having finite
limits `L_pos` as `E → +∞` and `L_neg` as `E → -∞` under crossing symmetry `σ_anti(E) ↔ -Im(F(-E) / (-E + i))`
or `F(-E) = conj(F(E))` giving `L_neg = L_pos`), then `sigma_pos = sigma_neg`. -/
theorem pomeranchuk_theorem {F : ℂ → ℂ} {L_pos L_neg : ℂ} {sigma_pos sigma_neg : ℝ}
    (hF : DiffContOnCl ℂ (fun E => F E / (E + I)) {E : ℂ | 0 < E.im})
    (h_subexp : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ E : ℂ, 0 ≤ E.im →
      ‖F E / (E + I)‖ ≤ C * Real.exp (ε * ‖E‖))
    (h_top : Tendsto (fun E : ℝ => F E / (E + I)) atTop (𝓝 L_pos))
    (h_bot : Tendsto (fun E : ℝ => F E / (E + I)) atBot (𝓝 L_neg))
    (h_opt_pos : Tendsto (fun E : ℝ => (F E).im / E) atTop (𝓝 sigma_pos))
    (h_opt_neg : Tendsto (fun E : ℝ => (F (-E)).im / (-E)) atTop (𝓝 sigma_neg)) :
    sigma_pos = sigma_neg := by
  have hL : L_pos = L_neg := lindelof_upperHalfPlane_of_subexponential hF h_subexp h_top h_bot
  have h_bot' : Tendsto (fun E : ℝ => F (-↑E) / ((-E : ℝ) + I)) atTop (𝓝 L_neg) :=
    by simpa [Function.comp_def] using h_bot.comp tendsto_neg_atTop_atBot
  have h_im_pos : Tendsto (fun E : ℝ => (F E / (E + I)).im) atTop (𝓝 L_pos.im) :=
    continuous_im.continuousAt.tendsto.comp h_top
  have h_im_neg : Tendsto (fun E : ℝ => (F (-E) / ((-E : ℝ) + I)).im) atTop (𝓝 L_neg.im) :=
    continuous_im.continuousAt.tendsto.comp h_bot'
  -- Relate `(F E / (E + I)).im` to `(F E).im / E` using `((E + I) / E) → 1`:
  -- `(F E).im / E = Im( (F E / (E + I)) * (1 + I / E) )`
  have h_eq_pos : ∀ᶠ E : ℝ in atTop,
      (F E).im / E = (F E / (E + I) * (1 + I / E)).im := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    have hE_ne : (E : ℂ) ≠ 0 := ofReal_ne_zero.mpr hE.ne'
    have hEI_ne : (E : ℂ) + I ≠ 0 := by
      intro h0
      have : ((E : ℂ) + I).im = 0 := by rw [h0]; simp
      simp at this
    have h_simp : (F E / ((E : ℂ) + I)) * (1 + I / (E : ℂ)) = F E / (E : ℂ) := by
      have : (1 : ℂ) + I / (E : ℂ) = ((E : ℂ) + I) / (E : ℂ) := by
        field_simp [hE_ne]
      rw [this, div_mul_div_cancel₀ hEI_ne]
    rw [h_simp]
    simp
  have h_eq_neg : ∀ᶠ E : ℝ in atTop,
      (F (-E)).im / (-E) = (F (-E) / ((-E : ℝ) + I) * (1 + I / (-E : ℝ))).im := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    have hE_ne : ((-E : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have hEI_ne : ((-E : ℝ) : ℂ) + I ≠ 0 := by
      intro h0
      have : (((-E : ℝ) : ℂ) + I).im = 0 := by rw [h0]; simp
      simp at this
    have h_simp : (F (-E) / (((-E : ℝ) : ℂ) + I)) * (1 + I / ((-E : ℝ) : ℂ)) =
        F (-E) / ((-E : ℝ) : ℂ) := by
      have : (1 : ℂ) + I / ((-E : ℝ) : ℂ) = (((-E : ℝ) : ℂ) + I) / ((-E : ℝ) : ℂ) := by
        field_simp [hE_ne]
      rw [this, div_mul_div_cancel₀ hEI_ne]
    rw [h_simp]
    rw [← ofReal_neg, div_ofReal_im]
  have h_one_pos : Tendsto (fun E : ℝ => (1 : ℂ) + I / (E : ℂ)) atTop (𝓝 1) := by
    have h_eq : (fun E : ℝ => (1 : ℂ) + I / (E : ℂ)) =
        fun E : ℝ => (1 : ℂ) + (((E⁻¹ : ℝ) : ℂ) * I) := by
      ext E; simp [div_eq_mul_inv, mul_comm]
    rw [h_eq]
    have h0 : Tendsto (fun E : ℝ => ((E⁻¹ : ℝ) : ℂ) * I) atTop (𝓝 (0 * I)) :=
      (continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero).mul_const I
    simpa using tendsto_const_nhds.add h0
  have h_one_neg : Tendsto (fun E : ℝ => (1 : ℂ) + I / ((-E : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h_eq : (fun E : ℝ => (1 : ℂ) + I / ((-E : ℝ) : ℂ)) =
        fun E : ℝ => (1 : ℂ) + ((((-E)⁻¹ : ℝ) : ℂ) * I) := by
      ext E; simp [div_eq_mul_inv, mul_comm]
    rw [h_eq]
    have h0 : Tendsto (fun E : ℝ => (((-E)⁻¹ : ℝ) : ℂ) * I) atTop (𝓝 (0 * I)) :=
      (continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atBot_zero.comp tendsto_neg_atTop_atBot)).mul_const I
    simpa using tendsto_const_nhds.add h0
  have h_lim_pos : Tendsto (fun E : ℝ => (F E).im / E) atTop (𝓝 L_pos.im) := by
    have h1 := continuous_im.continuousAt.tendsto.comp (h_top.mul h_one_pos)
    rw [mul_one] at h1
    exact h1.congr' (h_eq_pos.mono fun E hE => hE.symm)
  have h_lim_neg : Tendsto (fun E : ℝ => (F (-E)).im / (-E)) atTop (𝓝 L_neg.im) := by
    have h1 := continuous_im.continuousAt.tendsto.comp (h_bot'.mul h_one_neg)
    rw [mul_one] at h1
    exact h1.congr' (h_eq_neg.mono fun E hE => hE.symm)
  have hsigma_pos : sigma_pos = L_pos.im := tendsto_nhds_unique h_opt_pos h_lim_pos
  have hsigma_neg : sigma_neg = L_neg.im := tendsto_nhds_unique h_opt_neg h_lim_neg
  rw [hsigma_pos, hsigma_neg, hL]

end PomeranchukTheorem

end
