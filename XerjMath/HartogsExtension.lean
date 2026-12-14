module

public import Mathlib

/-!
# Hartogs's Extension Theorem (`Q383238`)

This file formalizes **Hartogs's extension theorem** in several complex variables:
any holomorphic function on a Hartogs figure
`(D(0, R) × B(0, r)) ∪ ((D(0, R) \ closedBall(0, r')) × B(0, R))`
in `ℂ × E` (for any finite-dimensional complex normed space `E`, and in particular `ℂ²` and
`ℂ^n` for `n ≥ 2`, as well as punctured polydisks) extends uniquely to a holomorphic function
on the entire polydisk `D(0, R) × B(0, R)`.

## Main Results

1. `HartogsExtension.hartogsFigure`, `HartogsExtension.polydisk`:
   Definitions of the Hartogs figure and polydisk in `ℂ × E`.
2. `HartogsExtension.hartogs_extension`:
   Existence and uniqueness of the holomorphic extension from `hartogsFigure R r r'` to
   `polydisk R` via Cauchy's integral formula in the first variable and the 1D identity theorem
   along complex lines in the second variable.
3. `HartogsExtension.hartogs_extension_C2`:
   Specialization to `ℂ × ℂ`.
4. `HartogsExtension.hartogs_extension_pi`:
   Specialization to `Fin n → ℂ` for `2 ≤ n`.
5. `HartogsExtension.hartogs_extension_punctured_polydisk`:
   Extension from a punctured polydisk `{(z, w) ∈ D(0, R)² | r' < ‖z‖ ∨ r' < ‖w‖}` to `D(0, R)²`.
-/

public section

namespace HartogsExtension

open Complex Metric Set Filter Topology Real MeasureTheory
open scoped Interval

/-! ### 1. Hartogs Figure and Polydisk -/

/-- The Hartogs figure in `ℂ × E`:
`(ball 0 R ×ˢ ball 0 r) ∪ ((ball 0 R \ closedBall 0 r') ×ˢ ball 0 R)`. -/
@[expose] noncomputable def hartogsFigure {E : Type*} [NormedAddCommGroup E] (R r r' : ℝ) : Set (ℂ × E) :=
  (ball (0 : ℂ) R ×ˢ ball (0 : E) r) ∪
    ((ball (0 : ℂ) R \ closedBall (0 : ℂ) r') ×ˢ ball (0 : E) R)

/-- The open polydisk `ball 0 R ×ˢ ball 0 R` in `ℂ × E`. -/
@[expose] noncomputable def polydisk {E : Type*} [NormedAddCommGroup E] (R : ℝ) : Set (ℂ × E) :=
  ball (0 : ℂ) R ×ˢ ball (0 : E) R

lemma hartogsFigure_subset_polydisk {E : Type*} [NormedAddCommGroup E]
    {R r r' : ℝ} (hrR : r ≤ R) :
    hartogsFigure (E := E) R r r' ⊆ polydisk R := by
  rintro ⟨z, w⟩ (⟨hz, hw⟩ | ⟨⟨hz, _⟩, hw⟩)
  · exact ⟨hz, ball_subset_ball hrR hw⟩
  · exact ⟨hz, hw⟩

lemma isOpen_hartogsFigure {E : Type*} [NormedAddCommGroup E] (R r r' : ℝ) :
    IsOpen (hartogsFigure (E := E) R r r') :=
  (isOpen_ball.prod isOpen_ball).union ((isOpen_ball.sdiff isClosed_closedBall).prod isOpen_ball)

lemma isOpen_polydisk {E : Type*} [NormedAddCommGroup E] (R : ℝ) :
    IsOpen (polydisk (E := E) R) :=
  isOpen_ball.prod isOpen_ball

/-! ### 2. Identity Theorem on Open Balls in Complex Normed Spaces -/

private lemma eqOn_ball_of_eqOn_subball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g₁ g₂ : E → ℂ} {R r : ℝ} (hr : 0 < r) (_hrR : r ≤ R)
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : E) R))
    (hg₂ : DifferentiableOn ℂ g₂ (ball (0 : E) R))
    (h_eq : EqOn g₁ g₂ (ball (0 : E) r)) :
    EqOn g₁ g₂ (ball (0 : E) R) := by
  intro w hw
  by_cases hw0 : w = 0
  · subst hw0
    exact h_eq (mem_ball_self hr)
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hw_lt : ‖w‖ < R := by simpa [mem_ball, dist_zero_right] using hw
    let ρ := R / ‖w‖
    have hρ_gt : 1 < ρ := (one_lt_div hw_pos).mpr hw_lt
    let γ : ℂ → E := fun t => t • w
    have hγ_diff : Differentiable ℂ γ := differentiable_id.smul_const w
    have hγ_maps : MapsTo γ (ball (0 : ℂ) ρ) (ball (0 : E) R) := by
      intro t ht
      rw [mem_ball, dist_zero_right, norm_smul]
      have ht_lt : ‖t‖ < R / ‖w‖ := by simpa [mem_ball, dist_zero_right] using ht
      calc ‖t‖ * ‖w‖ < (R / ‖w‖) * ‖w‖ := mul_lt_mul_of_pos_right ht_lt hw_pos
        _ = R := div_mul_cancel₀ R hw_pos.ne'
    have hg₁_line : AnalyticOnNhd ℂ (g₁ ∘ γ) (ball (0 : ℂ) ρ) :=
      (hg₁.comp hγ_diff.differentiableOn hγ_maps).analyticOnNhd isOpen_ball
    have hg₂_line : AnalyticOnNhd ℂ (g₂ ∘ γ) (ball (0 : ℂ) ρ) :=
      (hg₂.comp hγ_diff.differentiableOn hγ_maps).analyticOnNhd isOpen_ball
    have h_ev : (g₁ ∘ γ) =ᶠ[𝓝 (0 : ℂ)] (g₂ ∘ γ) := by
      have h_mem : ball (0 : ℂ) (r / ‖w‖) ∈ 𝓝 (0 : ℂ) :=
        isOpen_ball.mem_nhds (mem_ball_self (div_pos hr hw_pos))
      filter_upwards [h_mem] with t ht
      apply h_eq
      rw [mem_ball, dist_zero_right] at ht ⊢
      rw [norm_smul]
      calc ‖t‖ * ‖w‖ < (r / ‖w‖) * ‖w‖ := mul_lt_mul_of_pos_right ht hw_pos
        _ = r := div_mul_cancel₀ r hw_pos.ne'
    have h_line_eq := hg₁_line.eqOn_of_preconnected_of_eventuallyEq hg₂_line
      (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self (by positivity)) h_ev
    have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) ρ := by
      simpa [mem_ball, dist_zero_right] using hρ_gt
    simpa [γ] using h_line_eq h1_mem

/-! ### 3. Holomorphicity of the Cauchy Integral Extension -/

private lemma cauchyIntegral_differentiableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {f : ℂ × E → ℂ} {R ρ : ℝ} (hρ_pos : 0 < ρ)
    {U : Set (ℂ × E)} (hU_open : IsOpen U)
    (hU_sub : sphere (0 : ℂ) ρ ×ˢ ball (0 : E) R ⊆ U)
    (hfU : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ
      (fun p : ℂ × E => (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, ρ), (ζ - p.1)⁻¹ • f (ζ, p.2))
      (ball (0 : ℂ) ρ ×ˢ ball (0 : E) R) := by
  rintro ⟨z₀, w₀⟩ ⟨hz₀, hw₀⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  suffices h_int : DifferentiableAt ℂ
      (fun p : ℂ × E => ∫ θ in (0 : ℝ)..(2 * π),
        deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - p.1)⁻¹ • f (circleMap 0 ρ θ, p.2)))
      (z₀, w₀) by
    exact h_int.const_smul (2 * π * I : ℂ)⁻¹
  have hz₀_lt : ‖z₀‖ < ρ := by simpa [mem_ball, dist_zero_right] using hz₀
  have hw₀_lt : ‖w₀‖ < R := by simpa [mem_ball, dist_zero_right] using hw₀
  let δ₁ := (ρ - ‖z₀‖) / 2
  let δ₂ := (R - ‖w₀‖) / 2
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  let s : Set (ℂ × E) := closedBall z₀ δ₁ ×ˢ closedBall w₀ δ₂
  have hs_nhds : s ∈ 𝓝 (z₀, w₀) :=
    mem_nhds_prod_iff.mpr ⟨_, closedBall_mem_nhds z₀ hδ₁, _, closedBall_mem_nhds w₀ hδ₂, Subset.rfl⟩
  have hs_sub : ∀ p ∈ s, ‖p.1‖ ≤ ‖z₀‖ + δ₁ ∧ ‖p.2‖ ≤ ‖w₀‖ + δ₂ := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rw [mem_closedBall, dist_eq_norm] at hz hw
    refine ⟨?_, ?_⟩
    · calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ δ₁ + ‖z₀‖ := add_le_add hz le_rfl
        _ = ‖z₀‖ + δ₁ := by ring
    · calc ‖w‖ = ‖(w - w₀) + w₀‖ := by simp
        _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
        _ ≤ δ₂ + ‖w₀‖ := add_le_add hw le_rfl
        _ = ‖w₀‖ + δ₂ := by ring
  have h_gap : 0 < ρ - (‖z₀‖ + δ₁) := by dsimp [δ₁]; linarith
  have h_w_lt : ‖w₀‖ + δ₂ < R := by dsimp [δ₂]; linarith
  let G : (ℂ × E) → ℝ → ℂ := fun p θ =>
    deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - p.1)⁻¹ • f (circleMap 0 ρ θ, p.2))
  have h_mem_U : ∀ p ∈ s, ∀ θ : ℝ, (circleMap 0 ρ θ, p.2) ∈ U := by
    intro p hp θ
    apply hU_sub
    refine ⟨mem_sphere_zero_iff_norm.mpr (by simp [norm_circleMap_zero, abs_of_pos hρ_pos]), ?_⟩
    rw [mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (hs_sub p hp).2 h_w_lt
  have h_sub_ne : ∀ p ∈ s, ∀ θ : ℝ, circleMap 0 ρ θ - p.1 ≠ 0 := by
    intro p hp θ h0
    have h_eq : circleMap 0 ρ θ = p.1 := sub_eq_zero.mp h0
    have h_n1 : ‖circleMap 0 ρ θ‖ = ρ := by simp [norm_circleMap_zero, abs_of_pos hρ_pos]
    have h_n2 : ‖p.1‖ ≤ ‖z₀‖ + δ₁ := (hs_sub p hp).1
    rw [h_eq] at h_n1
    linarith
  let pairL : (ℂ × E) →L[ℂ] (ℂ × E) :=
    ((0 : E →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ E)).comp (ContinuousLinearMap.snd ℂ ℂ E)
  let G' : (ℂ × E) → ℝ → (ℂ × E) →L[ℂ] ℂ := fun p θ =>
    let ζ := circleMap 0 ρ θ
    let d1 : (ℂ × E) →L[ℂ] ℂ :=
      ((ζ - p.1)⁻¹ ^ 2 * f (ζ, p.2)) • ContinuousLinearMap.fst ℂ ℂ E
    let d2 : (ℂ × E) →L[ℂ] ℂ :=
      (ζ - p.1)⁻¹ • ((fderiv ℂ f (ζ, p.2)).comp pairL)
    deriv (circleMap 0 ρ) θ • (d1 + d2)
  have hG_diff : ∀ p ∈ s, ∀ θ : ℝ, HasFDerivAt (fun q => G q θ) (G' p θ) p := by
    intro p hp θ
    let ζ := circleMap 0 ρ θ
    have h_ne : ζ - p.1 ≠ 0 := h_sub_ne p hp θ
    have hf_at : HasFDerivAt f (fderiv ℂ f (ζ, p.2)) (ζ, p.2) :=
      (hfU.differentiableAt (hU_open.mem_nhds (h_mem_U p hp θ))).hasFDerivAt
    have h_pair : HasFDerivAt (fun q : ℂ × E => (ζ, q.2)) pairL p := by
      have h1 : HasFDerivAt (fun _ : ℂ × E => ζ) (0 : (ℂ × E) →L[ℂ] ℂ) p := hasFDerivAt_const ζ p
      have h2 : HasFDerivAt (fun q : ℂ × E => q.2) (ContinuousLinearMap.snd ℂ ℂ E) p :=
        ContinuousLinearMap.snd ℂ ℂ E |>.hasFDerivAt
      convert h1.prodMk h2 using 1
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ => ?_
      simp [pairL]
    have hf_comp : HasFDerivAt (fun q : ℂ × E => f (ζ, q.2))
        ((fderiv ℂ f (ζ, p.2)).comp pairL) p :=
      hf_at.comp p h_pair
    have h_inv : HasFDerivAt (fun q : ℂ × E => (ζ - q.1)⁻¹)
        (((ζ - p.1)⁻¹ ^ 2) • ContinuousLinearMap.fst ℂ ℂ E) p := by
      have h_sub : HasFDerivAt (fun q : ℂ × E => ζ - q.1) (-ContinuousLinearMap.fst ℂ ℂ E) p :=
        ((hasFDerivAt_const (𝕜 := ℂ) ζ p).sub
          (ContinuousLinearMap.fst ℂ ℂ E).hasFDerivAt).congr_fderiv (by simp)
      simpa [Function.comp_def, neg_smul, smul_neg, neg_neg, inv_pow] using
        (hasDerivAt_inv h_ne).comp_hasFDerivAt p h_sub
    have h_mul := h_inv.smul hf_comp
    convert h_mul.const_smul (deriv (circleMap 0 ρ) θ) using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ => ?_
    simp [G', pairL]
    ring
  have hf_cont : ContinuousOn f U := hfU.continuousOn
  have h_deriv_cm : Continuous (fun θ : ℝ => deriv (circleMap 0 ρ) θ) := by
    have h_eq : (fun θ : ℝ => deriv (circleMap 0 ρ) θ) = fun θ => circleMap 0 ρ θ * I := by
      ext θ; exact deriv_circleMap 0 ρ θ
    rw [h_eq]
    exact (continuous_circleMap 0 ρ).mul continuous_const
  have hG_cont_theta : ∀ p ∈ s, Continuous (fun θ : ℝ => G p θ) := fun p hp => by
    have hf_t : Continuous (fun θ : ℝ => f (circleMap 0 ρ θ, p.2)) :=
      hf_cont.comp_continuous ((continuous_circleMap 0 ρ).prodMk continuous_const)
        (fun θ => h_mem_U p hp θ)
    have hinv_t : Continuous (fun θ : ℝ => (circleMap 0 ρ θ - p.1)⁻¹) :=
      ((continuous_circleMap 0 ρ).sub continuous_const).inv₀ (fun θ => h_sub_ne p hp θ)
    exact h_deriv_cm.smul (hinv_t.smul hf_t)
  -- Uniform bound on `‖G' p θ‖` for `p ∈ s, θ ∈ uIcc 0 (2 * π)` via 1D Cauchy derivative bound.
  let K_base : Set (ℂ × E) := sphere (0 : ℂ) ρ ×ˢ closedBall w₀ δ₂
  have hK_cpt : IsCompact K_base :=
    (isCompact_sphere 0 ρ).prod (isCompact_closedBall w₀ δ₂)
  have hK_sub : K_base ⊆ U := by
    rintro ⟨ζ, w⟩ ⟨hζ, hw⟩
    apply hU_sub
    refine ⟨hζ, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_zero_right]
    calc ‖w‖ = ‖(w - w₀) + w₀‖ := by simp
      _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ δ₂ + ‖w₀‖ := add_le_add hw le_rfl
      _ < R := by dsimp [δ₂]; linarith
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := hK_cpt.exists_thickening_subset_open hU_open hK_sub
  let ε₁ := ε₀ / 2
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_lt : ε₁ < ε₀ := by dsimp [ε₁]; linarith
  have h_cthick_sub : cthickening ε₁ K_base ⊆ U :=
    (cthickening_subset_thickening' hε₀_pos hε₁_lt K_base).trans hε₀_sub
  have h_cthick_cpt : IsCompact (cthickening ε₁ K_base) := hK_cpt.cthickening
  obtain ⟨M_f, hM_f⟩ := (h_cthick_cpt.image_of_continuousOn (hf_cont.mono h_cthick_sub).norm).bddAbove
  have h_fderiv_bd : ∀ p ∈ s, ∀ θ : ℝ, ‖fderiv ℂ f (circleMap 0 ρ θ, p.2)‖ ≤ max M_f 0 / ε₁ := by
    intro p hp θ
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let ζ := circleMap 0 ρ θ
      have h_mem_K : (ζ, p.2) ∈ K_base :=
        ⟨mem_sphere_zero_iff_norm.mpr (by simp [ζ, norm_circleMap_zero, abs_of_pos hρ_pos]), hp.2⟩
      let r_t := ε₁ / ‖v‖
      have hr_t : 0 < r_t := div_pos hε₁_pos hv_pos
      let γ : ℂ → ℂ × E := fun t => (ζ, p.2) + t • v
      have hγ_maps : MapsTo γ (closedBall (0 : ℂ) r_t) (cthickening ε₁ K_base) := by
        intro t ht
        rw [mem_closedBall, dist_zero_right] at ht
        refine mem_cthickening_of_dist_le (γ t) (ζ, p.2) ε₁ K_base h_mem_K ?_
        rw [dist_eq_norm, show γ t - (ζ, p.2) = t • v by dsimp [γ]; simp, norm_smul]
        calc ‖t‖ * ‖v‖ ≤ (ε₁ / ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right ht hv_pos.le
          _ = ε₁ := div_mul_cancel₀ ε₁ hv_pos.ne'
      have hfγ_diff_cl : DifferentiableOn ℂ (f ∘ γ) (closedBall (0 : ℂ) r_t) :=
        hfU.comp (differentiable_const (ζ, p.2) |>.add (differentiable_id.smul_const v)).differentiableOn
          (fun t ht => h_cthick_sub (hγ_maps ht))
      have hfγ_diff : DiffContOnCl ℂ (f ∘ γ) (ball (0 : ℂ) r_t) :=
        ⟨hfγ_diff_cl.mono ball_subset_closedBall,
          hfγ_diff_cl.continuousOn.mono closure_ball_subset_closedBall⟩
      have h_sphere_bd : ∀ t ∈ sphere (0 : ℂ) r_t, ‖(f ∘ γ) t‖ ≤ max M_f 0 := fun t ht =>
        (hM_f ⟨γ t, hγ_maps (sphere_subset_closedBall ht), rfl⟩).trans (le_max_left _ _)
      have h_deriv_le := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_t hfγ_diff h_sphere_bd
      have h_deriv_eq : deriv (f ∘ γ) 0 = fderiv ℂ f (ζ, p.2) v := by
        have h1 : HasFDerivAt f (fderiv ℂ f (ζ, p.2)) (ζ, p.2) :=
          (hfU.differentiableAt (hU_open.mem_nhds (hK_sub h_mem_K))).hasFDerivAt
        have h2 : HasDerivAt γ v 0 := by
          have : γ = fun t : ℂ => (ζ, p.2) + t • v := rfl
          simpa [γ] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (ζ, p.2)
        have h1' : HasFDerivAt f (fderiv ℂ f (ζ, p.2)) (γ 0) := by simpa [γ] using h1
        exact (h1'.comp_hasDerivAt 0 h2).deriv
      rw [h_deriv_eq] at h_deriv_le
      calc ‖fderiv ℂ f (ζ, p.2) v‖ ≤ max M_f 0 / (ε₁ / ‖v‖) := h_deriv_le
        _ = (max M_f 0 / ε₁) * ‖v‖ := by rw [div_div_eq_mul_div]; ring
  have h_gap_pos : 0 < ρ - (‖z₀‖ + δ₁) := h_gap
  let B := ρ * ((ρ - (‖z₀‖ + δ₁))⁻¹ ^ 2 * max M_f 0 +
      (ρ - (‖z₀‖ + δ₁))⁻¹ * (max M_f 0 / ε₁ * ‖pairL‖))
  have h_bound : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc (0 : ℝ) (2 * π) → ∀ p ∈ s, ‖G' p θ‖ ≤ B := by
    refine Filter.Eventually.of_forall fun θ _ p hp => ?_
    let ζ := circleMap 0 ρ θ
    have h_inv_le : ‖(ζ - p.1)⁻¹‖ ≤ (ρ - (‖z₀‖ + δ₁))⁻¹ := by
      rw [norm_inv]
      refine inv_anti₀ h_gap_pos ?_
      have h1 : ‖ζ‖ = ρ := by simp [ζ, norm_circleMap_zero, abs_of_pos hρ_pos]
      have h2 : ‖p.1‖ ≤ ‖z₀‖ + δ₁ := (hs_sub p hp).1
      have h3 := norm_sub_norm_le ζ p.1
      linarith
    have h_f_le : ‖f (ζ, p.2)‖ ≤ max M_f 0 := by
      have h_mem_K : (ζ, p.2) ∈ K_base :=
        ⟨mem_sphere_zero_iff_norm.mpr (by simp [ζ, norm_circleMap_zero, abs_of_pos hρ_pos]), hp.2⟩
      exact (hM_f ⟨(ζ, p.2),
        mem_cthickening_of_dist_le (ζ, p.2) (ζ, p.2) ε₁ K_base h_mem_K (by simp [hε₁_pos.le]), rfl⟩).trans (le_max_left _ _)
    have h_deriv_norm : ‖deriv (circleMap 0 ρ) θ‖ = ρ := by
      rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hρ_pos]
    dsimp [G']
    rw [norm_smul, h_deriv_norm]
    refine mul_le_mul_of_nonneg_left ?_ hρ_pos.le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have h_fst : ‖ContinuousLinearMap.fst ℂ ℂ E‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
        simpa using norm_fst_le q
      calc ‖((ζ - p.1)⁻¹ ^ 2 * f (ζ, p.2)) • ContinuousLinearMap.fst ℂ ℂ E‖
          = ‖(ζ - p.1)⁻¹ ^ 2 * f (ζ, p.2)‖ * ‖ContinuousLinearMap.fst ℂ ℂ E‖ := norm_smul _ _
        _ ≤ (‖(ζ - p.1)⁻¹‖ ^ 2 * ‖f (ζ, p.2)‖) * 1 := by
            refine mul_le_mul ?_ h_fst (norm_nonneg _) (by positivity)
            rw [norm_mul, norm_pow]
        _ ≤ (ρ - (‖z₀‖ + δ₁))⁻¹ ^ 2 * max M_f 0 := by
            rw [mul_one]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h_inv_le 2) h_f_le (norm_nonneg _) (by positivity)
    · calc ‖(ζ - p.1)⁻¹ • ((fderiv ℂ f (ζ, p.2)).comp pairL)‖
          = ‖(ζ - p.1)⁻¹‖ * ‖(fderiv ℂ f (ζ, p.2)).comp pairL‖ := norm_smul _ _
        _ ≤ (ρ - (‖z₀‖ + δ₁))⁻¹ * (‖fderiv ℂ f (ζ, p.2)‖ * ‖pairL‖) :=
            mul_le_mul h_inv_le (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
        _ ≤ (ρ - (‖z₀‖ + δ₁))⁻¹ * (max M_f 0 / ε₁ * ‖pairL‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (h_fderiv_bd p hp θ) (norm_nonneg _)) (by positivity)
  have hF_meas : ∀ᶠ p in 𝓝 (z₀, w₀), AEStronglyMeasurable (G p) (volume.restrict (Ι 0 (2 * π))) := by
    filter_upwards [hs_nhds] with p hp
    exact (hG_cont_theta p hp).aestronglyMeasurable
  have hF_int : IntervalIntegrable (G (z₀, w₀)) volume 0 (2 * π) :=
    (hG_cont_theta (z₀, w₀) ⟨mem_closedBall_self hδ₁.le, mem_closedBall_self hδ₂.le⟩).intervalIntegrable 0 (2 * π)
  have hF'_meas : AEStronglyMeasurable (G' (z₀, w₀)) (volume.restrict (Ι 0 (2 * π))) := by
    let b := Module.finBasis ℂ (ℂ × E)
    let N_cut : ℕ := Nat.ceil ((∑ j, ‖b j‖) / ε₁) + 1
    let approx : ℕ → ℝ → (ℂ × E) →L[ℂ] ℂ := fun k θ =>
      ∑ i, (((k + N_cut : ℕ) : ℂ) *
        (f ((circleMap 0 ρ θ, w₀) + (((k + N_cut : ℕ) : ℂ)⁻¹) • b i) - f (circleMap 0 ρ θ, w₀))) •
        (b.coord i).toContinuousLinearMap
    have h_approx_cont : ∀ k : ℕ, Continuous (approx k) := fun k => by
      have h_term_c : ∀ i, Continuous (fun θ : ℝ =>
          (((k + N_cut : ℕ) : ℂ) *
            (f ((circleMap 0 ρ θ, w₀) + (((k + N_cut : ℕ) : ℂ)⁻¹) • b i) - f (circleMap 0 ρ θ, w₀))) •
            (b.coord i).toContinuousLinearMap) := fun i => by
        have h_scalar : Continuous (fun θ : ℝ =>
            ((k + N_cut : ℕ) : ℂ) *
              (f ((circleMap 0 ρ θ, w₀) + (((k + N_cut : ℕ) : ℂ)⁻¹) • b i) - f (circleMap 0 ρ θ, w₀))) := by
          refine continuous_const.mul (Continuous.sub ?_ ?_)
          · refine hf_cont.comp_continuous ?_ fun θ => ?_
            · exact ((continuous_circleMap 0 ρ).prodMk continuous_const).add continuous_const
            · apply h_cthick_sub
              have h_mem_K : (circleMap 0 ρ θ, w₀) ∈ K_base :=
                ⟨mem_sphere_zero_iff_norm.mpr (by simp [norm_circleMap_zero, abs_of_pos hρ_pos]),
                  mem_closedBall_self hδ₂.le⟩
              refine mem_cthickening_of_dist_le
                ((circleMap 0 ρ θ, w₀) + (((k + N_cut : ℕ) : ℂ)⁻¹) • b i)
                (circleMap 0 ρ θ, w₀) ε₁ K_base h_mem_K ?_
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Complex.norm_natCast]
              have h_sum_le : ‖b i‖ ≤ ∑ j, ‖b j‖ :=
                Finset.single_le_sum (fun j _ => norm_nonneg (b j)) (Finset.mem_univ i)
              have h_pos_k : (0 : ℝ) < (k + N_cut : ℕ) := by positivity
              have h_gt : (∑ j, ‖b j‖) / ε₁ < (k + N_cut : ℕ) :=
                (Nat.le_ceil ((∑ j, ‖b j‖) / ε₁)).trans_lt
                  (Nat.cast_lt.mpr (by omega : Nat.ceil ((∑ j, ‖b j‖) / ε₁) < k + N_cut))
              calc ((k + N_cut : ℕ) : ℝ)⁻¹ * ‖b i‖
                  ≤ ((k + N_cut : ℕ) : ℝ)⁻¹ * (∑ j, ‖b j‖) :=
                    mul_le_mul_of_nonneg_left h_sum_le (by positivity)
                _ ≤ ε₁ := by
                    rw [inv_mul_le_iff₀ h_pos_k]
                    linarith [(div_lt_iff₀ hε₁_pos).mp h_gt]
          · refine hf_cont.comp_continuous ((continuous_circleMap 0 ρ).prodMk continuous_const) fun θ => ?_
            exact hK_sub ⟨mem_sphere_zero_iff_norm.mpr (by simp [norm_circleMap_zero, abs_of_pos hρ_pos]),
              mem_closedBall_self hδ₂.le⟩
        exact h_scalar.smul continuous_const
      have h_sum_c : ∀ s : Finset (Fin (Module.finrank ℂ (ℂ × E))),
          Continuous (fun θ : ℝ => ∑ i ∈ s,
            (((k + N_cut : ℕ) : ℂ) *
              (f ((circleMap 0 ρ θ, w₀) + (((k + N_cut : ℕ) : ℂ)⁻¹) • b i) - f (circleMap 0 ρ θ, w₀))) •
              (b.coord i).toContinuousLinearMap) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp; exact continuous_const
        | insert i s hi ih =>
          simpa [Finset.sum_insert hi, Pi.add_def] using (h_term_c i).add ih
      exact h_sum_c Finset.univ
    have h_tend_fd : ∀ θ : ℝ, Tendsto (fun k => approx k θ) atTop (𝓝 (fderiv ℂ f (circleMap 0 ρ θ, w₀))) := by
      intro θ
      have h_ext : fderiv ℂ f (circleMap 0 ρ θ, w₀) =
          ∑ i, (fderiv ℂ f (circleMap 0 ρ θ, w₀) (b i)) • (b.coord i).toContinuousLinearMap := by
        have h_sum_apply : ∀ (s : Finset (Fin (Module.finrank ℂ (ℂ × E))))
            (g : Fin (Module.finrank ℂ (ℂ × E)) → (ℂ × E) →L[ℂ] ℂ) (v : ℂ × E),
            (∑ i ∈ s, g i) v = ∑ i ∈ s, g i v := fun s g v =>
          Finset.induction_on s (by simp) fun i s hi ih => by simp [Finset.sum_insert hi, ih]
        refine ContinuousLinearMap.ext fun v => ?_
        rw [h_sum_apply]
        conv_lhs => rw [← b.sum_repr v]
        simp only [map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (b.repr v i) * (fderiv ℂ f (circleMap 0 ρ θ, w₀)) (b i) =
          (fderiv ℂ f (circleMap 0 ρ θ, w₀)) (b i) * b.coord i v
        rw [b.coord_apply, mul_comm]
      rw [h_ext]
      have h_term : ∀ i, Tendsto (fun k : ℕ =>
          (((k + N_cut : ℕ) : ℂ) *
            (f ((circleMap 0 ρ θ, w₀) + (((k + N_cut : ℕ) : ℂ)⁻¹) • b i) - f (circleMap 0 ρ θ, w₀))) •
            (b.coord i).toContinuousLinearMap)
          atTop (𝓝 ((fderiv ℂ f (circleMap 0 ρ θ, w₀) (b i)) • (b.coord i).toContinuousLinearMap)) := by
        intro i
        refine Tendsto.smul ?_ tendsto_const_nhds
        have h_at : HasFDerivAt f (fderiv ℂ f (circleMap 0 ρ θ, w₀)) (circleMap 0 ρ θ, w₀) :=
          (hfU.differentiableAt (hU_open.mem_nhds (hK_sub
            ⟨mem_sphere_zero_iff_norm.mpr (by simp [norm_circleMap_zero, abs_of_pos hρ_pos]),
              mem_closedBall_self hδ₂.le⟩))).hasFDerivAt
        have h_line : HasDerivAt (fun t : ℂ => f ((circleMap 0 ρ θ, w₀) + t • b i))
            (fderiv ℂ f (circleMap 0 ρ θ, w₀) (b i)) 0 := by
          have h2 : HasDerivAt (fun t : ℂ => (circleMap 0 ρ θ, w₀) + t • b i) (b i) 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (b i)).const_add (circleMap 0 ρ θ, w₀)
          have h_at0 : HasFDerivAt f (fderiv ℂ f (circleMap 0 ρ θ, w₀))
              ((circleMap 0 ρ θ, w₀) + (0 : ℂ) • b i) := by
            simpa using h_at
          exact h_at0.comp_hasDerivAt 0 h2
        rw [hasDerivAt_iff_tendsto_slope] at h_line
        have h_seq : Tendsto (fun k : ℕ => (((k + N_cut : ℕ) : ℂ)⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h_r : Tendsto (fun k : ℕ => (((k + N_cut : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N_cut))
            simpa [Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp h_r
          · refine Filter.Eventually.of_forall fun k => ?_
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]
            omega
        have h_comp := h_line.comp h_seq
        have h_eq : (slope (fun t : ℂ => f ((circleMap 0 ρ θ, w₀) + t • b i)) 0 ∘
            fun k : ℕ => (((k + N_cut : ℕ) : ℂ)⁻¹)) =
            fun k : ℕ => ((k + N_cut : ℕ) : ℂ) *
              (f ((circleMap 0 ρ θ, w₀) + (((k + N_cut : ℕ) : ℂ)⁻¹) • b i) - f (circleMap 0 ρ θ, w₀)) := by
          ext k
          simp only [Function.comp_apply, slope_def_field, sub_zero, zero_smul,
            add_zero, div_inv_eq_mul]
          ring
        exact h_eq ▸ h_comp
      have h_sum_t : ∀ s : Finset (Fin (Module.finrank ℂ (ℂ × E))),
          Tendsto (fun k : ℕ => ∑ i ∈ s,
            (((k + N_cut : ℕ) : ℂ) *
              (f ((circleMap 0 ρ θ, w₀) + (((k + N_cut : ℕ) : ℂ)⁻¹) • b i) - f (circleMap 0 ρ θ, w₀))) •
              (b.coord i).toContinuousLinearMap)
            atTop (𝓝 (∑ i ∈ s, (fderiv ℂ f (circleMap 0 ρ θ, w₀) (b i)) • (b.coord i).toContinuousLinearMap)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih => simpa [Finset.sum_insert hi] using (h_term i).add ih
      exact h_sum_t Finset.univ
    have h_fd_meas : AEStronglyMeasurable (fun θ : ℝ => fderiv ℂ f (circleMap 0 ρ θ, w₀))
        (volume.restrict (Ι 0 (2 * π))) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun k => (h_approx_cont k).aestronglyMeasurable)
        (Filter.Eventually.of_forall h_tend_fd)
    have h_d1_meas : AEStronglyMeasurable (fun θ : ℝ =>
        ((circleMap 0 ρ θ - z₀)⁻¹ ^ 2 * f (circleMap 0 ρ θ, w₀)) • ContinuousLinearMap.fst ℂ ℂ E)
        (volume.restrict (Ι 0 (2 * π))) := by
      have h_c1 : Continuous (fun θ : ℝ => ((circleMap 0 ρ θ - z₀)⁻¹ ^ 2 * f (circleMap 0 ρ θ, w₀)) •
          ContinuousLinearMap.fst ℂ ℂ E) := by
        have h_coeff : Continuous (fun θ : ℝ => (circleMap 0 ρ θ - z₀)⁻¹ ^ 2 * f (circleMap 0 ρ θ, w₀)) := by
          refine Continuous.mul ?_ ?_
          · exact (((continuous_circleMap 0 ρ).sub continuous_const).inv₀
              (fun θ => h_sub_ne (z₀, w₀) ⟨mem_closedBall_self hδ₁.le, mem_closedBall_self hδ₂.le⟩ θ)).pow 2
          · exact hf_cont.comp_continuous ((continuous_circleMap 0 ρ).prodMk continuous_const)
              (fun θ => h_mem_U (z₀, w₀) ⟨mem_closedBall_self hδ₁.le, mem_closedBall_self hδ₂.le⟩ θ)
        exact h_coeff.smul continuous_const
      exact h_c1.aestronglyMeasurable
    have h_d2_meas : AEStronglyMeasurable (fun θ : ℝ =>
        (circleMap 0 ρ θ - z₀)⁻¹ • ((fderiv ℂ f (circleMap 0 ρ θ, w₀)).comp pairL))
        (volume.restrict (Ι 0 (2 * π))) := by
      have h_inv_c : Continuous (fun θ : ℝ => (circleMap 0 ρ θ - z₀)⁻¹) :=
        ((continuous_circleMap 0 ρ).sub continuous_const).inv₀
          (fun θ => h_sub_ne (z₀, w₀) ⟨mem_closedBall_self hδ₁.le, mem_closedBall_self hδ₂.le⟩ θ)
      have h_comp_m : AEStronglyMeasurable
          (fun θ : ℝ => (fderiv ℂ f (circleMap 0 ρ θ, w₀)).comp pairL)
          (volume.restrict (Ι 0 (2 * π))) :=
        ((ContinuousLinearMap.compL ℂ (ℂ × E) (ℂ × E) ℂ).flip pairL).continuous.comp_aestronglyMeasurable
          h_fd_meas
      exact h_inv_c.aestronglyMeasurable.smul h_comp_m
    exact h_deriv_cm.aestronglyMeasurable.smul (h_d1_meas.add h_d2_meas)
  have h_diff_ae : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * π) →
      ∀ p ∈ s, HasFDerivAt (fun q => G q θ) (G' p θ) p :=
    Filter.Eventually.of_forall fun θ _ p hp => hG_diff p hp θ
  exact (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le hs_nhds hF_meas hF_int
    hF'_meas h_bound intervalIntegrable_const h_diff_ae).differentiableAt

/-! ### 4. Hartogs's Extension Theorem -/

/-- **Hartogs's extension theorem** in `ℂ × E` (`E` finite-dimensional complex normed space):
any holomorphic function `f` on `hartogsFigure R r r'` (`0 < r ≤ R`, `0 < r' < R`) extends
uniquely to a holomorphic function `F` on the full polydisk `polydisk R = ball 0 R ×ˢ ball 0 R`. -/
theorem hartogs_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : ℂ × E → ℂ} {R r r' : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hr' : 0 ≤ r') (hr'R : r' < R)
    (hf : DifferentiableOn ℂ f (hartogsFigure (E := E) R r r')) :
    ∃! F : ℂ × E → ℂ,
      (∀ p ∉ polydisk (E := E) R, F p = 0) ∧
      DifferentiableOn ℂ F (polydisk (E := E) R) ∧
      EqOn F f (hartogsFigure (E := E) R r r') := by
  classical
  let ρ := (r' + R) / 2
  have hρ_gt : r' < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < R := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := lt_of_le_of_lt hr' hρ_gt
  let G_cauchy : ℂ × E → ℂ := fun p =>
    (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, ρ), (ζ - p.1)⁻¹ • f (ζ, p.2)
  have hU_sub : sphere (0 : ℂ) ρ ×ˢ ball (0 : E) R ⊆ hartogsFigure (E := E) R r r' := by
    rintro ⟨ζ, w⟩ ⟨hζ, hw⟩
    right
    rw [mem_sphere_zero_iff_norm] at hζ
    refine ⟨⟨?_, ?_⟩, hw⟩
    · rw [mem_ball, dist_zero_right, hζ]; exact hρ_lt
    · rw [mem_closedBall, dist_zero_right, hζ]; linarith
  have hG_diff : DifferentiableOn ℂ G_cauchy (ball (0 : ℂ) ρ ×ˢ ball (0 : E) R) :=
    cauchyIntegral_differentiableOn hρ_pos (isOpen_hartogsFigure R r r') hU_sub hf
  -- On `ball 0 ρ ×ˢ ball 0 r`, `G_cauchy` agrees with `f` by 1D Cauchy integral formula.
  have hG_eq_small : EqOn G_cauchy f (ball (0 : ℂ) ρ ×ˢ ball (0 : E) r) := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hf_slice : DifferentiableOn ℂ (fun ζ => f (ζ, w)) (closedBall (0 : ℂ) ρ) := by
      have h_maps : MapsTo (fun ζ : ℂ => (ζ, w)) (closedBall (0 : ℂ) ρ) (hartogsFigure (E := E) R r r') := by
        intro ζ hζ
        left
        refine ⟨?_, hw⟩
        rw [mem_closedBall, dist_zero_right] at hζ
        rw [mem_ball, dist_zero_right]
        linarith
      exact hf.comp (differentiable_id.prodMk (differentiable_const w)).differentiableOn h_maps
    have h_cif := (hf_slice.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz
    simpa [G_cauchy] using h_cif
  -- For each `z` with `r' < ‖z‖ < ρ`, `w ↦ G_cauchy (z, w)` and `w ↦ f (z, w)` are both
  -- holomorphic on `ball 0 R` and agree on `ball 0 r`, hence agree on `ball 0 R`!
  have hG_eq_overlap : EqOn G_cauchy f
      ((ball (0 : ℂ) ρ \ closedBall (0 : ℂ) r') ×ˢ ball (0 : E) R) := by
    rintro ⟨z, w⟩ ⟨⟨hz_ρ, hz_r'⟩, hw_R⟩
    have hg₁ : DifferentiableOn ℂ (fun w' => G_cauchy (z, w')) (ball (0 : E) R) :=
      hG_diff.comp (differentiable_const z |>.prodMk differentiable_id).differentiableOn
        (fun w' hw' => ⟨hz_ρ, hw'⟩)
    have hg₂ : DifferentiableOn ℂ (fun w' => f (z, w')) (ball (0 : E) R) := by
      have h_maps : MapsTo (fun w' : E => (z, w')) (ball (0 : E) R) (hartogsFigure (E := E) R r r') := by
        intro w' hw'
        right
        refine ⟨⟨?_, hz_r'⟩, hw'⟩
        rw [mem_ball, dist_zero_right] at hz_ρ ⊢
        linarith
      exact hf.comp (differentiable_const z |>.prodMk differentiable_id).differentiableOn h_maps
    have h_eq_r : EqOn (fun w' => G_cauchy (z, w')) (fun w' => f (z, w')) (ball (0 : E) r) :=
      fun w' hw' => hG_eq_small ⟨hz_ρ, hw'⟩
    exact eqOn_ball_of_eqOn_subball hr hrR hg₁ hg₂ h_eq_r hw_R
  -- Glue `G_cauchy` (on `ball 0 ρ ×ˢ ball 0 R`) and `f` (on `(ball 0 R \ closedBall 0 r') ×ˢ ball 0 R`)
  -- into `F` on `polydisk R`.
  let F : ℂ × E → ℂ := fun p =>
    if p ∈ polydisk (E := E) R then
      if ‖p.1‖ < ρ then G_cauchy p else f p
    else 0
  have hF_out : ∀ p ∉ polydisk (E := E) R, F p = 0 := fun p hp => by simp [F, hp]
  have hF_eq_G : EqOn F G_cauchy (ball (0 : ℂ) ρ ×ˢ ball (0 : E) R) := by
    rintro ⟨z, w⟩ ⟨hz_ρ, hw_R⟩
    have hz_lt : ‖z‖ < ρ := by simpa [mem_ball, dist_zero_right] using hz_ρ
    have h_poly : (z, w) ∈ polydisk (E := E) R := ⟨ball_subset_ball hρ_lt.le hz_ρ, hw_R⟩
    simp [F, h_poly, hz_lt]
  have hF_eq_f_shell : EqOn F f ((ball (0 : ℂ) R \ closedBall (0 : ℂ) r') ×ˢ ball (0 : E) R) := by
    rintro ⟨z, w⟩ ⟨⟨hz_R, hz_r'⟩, hw_R⟩
    simp only [F, polydisk, mem_prod, hz_R, hw_R, and_self, ↓reduceIte]
    split_ifs with h_lt
    · exact hG_eq_overlap ⟨⟨by simpa [mem_ball, dist_zero_right] using h_lt, hz_r'⟩, hw_R⟩
    · rfl
  have hF_diff : DifferentiableOn ℂ F (polydisk (E := E) R) := by
    rintro ⟨z, w⟩ ⟨hz_R, hw_R⟩
    by_cases hz_lt : ‖z‖ < ρ
    · have hz_ρ : z ∈ ball (0 : ℂ) ρ := by simpa [mem_ball, dist_zero_right] using hz_lt
      have h_open : IsOpen (ball (0 : ℂ) ρ ×ˢ ball (0 : E) R) := isOpen_ball.prod isOpen_ball
      have h_at : DifferentiableAt ℂ F (z, w) :=
        (hG_diff.congr hF_eq_G).differentiableAt (h_open.mem_nhds ⟨hz_ρ, hw_R⟩)
      exact h_at.differentiableWithinAt
    · have hz_r' : z ∉ closedBall (0 : ℂ) r' := by
        rw [mem_closedBall, dist_zero_right]
        linarith
      have h_open : IsOpen ((ball (0 : ℂ) R \ closedBall (0 : ℂ) r') ×ˢ ball (0 : E) R) :=
        (isOpen_ball.sdiff isClosed_closedBall).prod isOpen_ball
      have h_at : DifferentiableAt ℂ F (z, w) :=
        ((hf.mono (Set.subset_union_right)).congr hF_eq_f_shell).differentiableAt
          (h_open.mem_nhds ⟨⟨hz_R, hz_r'⟩, hw_R⟩)
      exact h_at.differentiableWithinAt
  have hF_eq_hf : EqOn F f (hartogsFigure (E := E) R r r') := by
    rintro ⟨z, w⟩ (⟨hz_R, hw_r⟩ | h_shell)
    · have hw_R : w ∈ ball (0 : E) R := ball_subset_ball hrR hw_r
      simp only [F, polydisk, mem_prod, hz_R, hw_R, and_self, ↓reduceIte]
      split_ifs with h_lt
      · exact hG_eq_small ⟨by simpa [mem_ball, dist_zero_right] using h_lt, hw_r⟩
      · have hz_r' : z ∉ closedBall (0 : ℂ) r' := by
          rw [mem_closedBall, dist_zero_right]; linarith
        exact rfl
    · exact hF_eq_f_shell h_shell
  -- Uniqueness via `eqOn_ball_of_eqOn_subball` in each variable.
  refine ⟨F, ⟨hF_out, hF_diff, hF_eq_hf⟩, ?_⟩
  rintro F' ⟨hF'_out, hF'_diff, hF'_eq⟩
  ext ⟨z, w⟩
  by_cases hp : (z, w) ∈ polydisk (E := E) R
  · have h_slice_F : DifferentiableOn ℂ (fun w' => F (z, w')) (ball (0 : E) R) :=
      hF_diff.comp (differentiable_const z |>.prodMk differentiable_id).differentiableOn
        (fun w' hw' => ⟨hp.1, hw'⟩)
    have h_slice_F' : DifferentiableOn ℂ (fun w' => F' (z, w')) (ball (0 : E) R) :=
      hF'_diff.comp (differentiable_const z |>.prodMk differentiable_id).differentiableOn
        (fun w' hw' => ⟨hp.1, hw'⟩)
    have h_sub_r : EqOn (fun w' => F' (z, w')) (fun w' => F (z, w')) (ball (0 : E) r) := by
      intro w' hw'
      have h_mem : (z, w') ∈ hartogsFigure (E := E) R r r' := Or.inl ⟨hp.1, hw'⟩
      exact (hF'_eq h_mem).trans (hF_eq_hf h_mem).symm
    exact eqOn_ball_of_eqOn_subball hr hrR h_slice_F' h_slice_F h_sub_r hp.2
  · rw [hF'_out _ hp, hF_out _ hp]

/-- Specialization of Hartogs's extension theorem to `ℂ²` (`ℂ × ℂ`). -/
theorem hartogs_extension_C2 {f : ℂ × ℂ → ℂ} {R r r' : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hr' : 0 ≤ r') (hr'R : r' < R)
    (hf : DifferentiableOn ℂ f (hartogsFigure (E := ℂ) R r r')) :
    ∃! F : ℂ × ℂ → ℂ,
      (∀ p ∉ polydisk (E := ℂ) R, F p = 0) ∧
      DifferentiableOn ℂ F (polydisk (E := ℂ) R) ∧
      EqOn F f (hartogsFigure (E := ℂ) R r r') :=
  hartogs_extension hr hrR hr' hr'R hf

/-- Specialization of Hartogs's extension theorem to `ℂ^n` (`Fin n → ℂ`) for `n ≥ 2`. -/
theorem hartogs_extension_pi {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℂ) → ℂ} {R r r' : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hr' : 0 ≤ r') (hr'R : r' < R)
    (hf : DifferentiableOn ℂ f
      {z : Fin n → ℂ | (z ⟨0, by omega⟩, fun i : Fin (n - 1) => z ⟨i.1 + 1, by omega⟩) ∈
        hartogsFigure (E := Fin (n - 1) → ℂ) R r r'}) :
    ∃! F : (Fin n → ℂ) → ℂ,
      (∀ z, (z ⟨0, by omega⟩, fun i : Fin (n - 1) => z ⟨i.1 + 1, by omega⟩) ∉
        polydisk (E := Fin (n - 1) → ℂ) R → F z = 0) ∧
      DifferentiableOn ℂ F
        {z : Fin n → ℂ | (z ⟨0, by omega⟩, fun i : Fin (n - 1) => z ⟨i.1 + 1, by omega⟩) ∈
          polydisk (E := Fin (n - 1) → ℂ) R} ∧
      EqOn F f
        {z : Fin n → ℂ | (z ⟨0, by omega⟩, fun i : Fin (n - 1) => z ⟨i.1 + 1, by omega⟩) ∈
          hartogsFigure (E := Fin (n - 1) → ℂ) R r r'} := by
  let splitL : (Fin n → ℂ) →L[ℂ] ℂ × (Fin (n - 1) → ℂ) :=
    { toFun := fun z => (z ⟨0, by omega⟩, fun i : Fin (n - 1) => z ⟨i.1 + 1, by omega⟩)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp
      cont := (continuous_apply _).prodMk (continuous_pi fun i => continuous_apply _) }
  let joinL : ℂ × (Fin (n - 1) → ℂ) →L[ℂ] (Fin n → ℂ) :=
    { toFun := fun p i => if h : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
      map_add' := fun p q => by
        ext i; by_cases h : i.1 = 0 <;> simp [h]
      map_smul' := fun c p => by
        ext i; by_cases h : i.1 = 0 <;> simp [h]
      cont := continuous_pi fun i => by
        by_cases h : i.1 = 0
        · simp [h]; exact continuous_fst
        · simp [h]; exact (continuous_apply _).comp continuous_snd }
  have h_left : ∀ z, joinL (splitL z) = z := fun z => by
    ext i
    dsimp [joinL, splitL]
    by_cases h : i.1 = 0
    · simp [h]
      exact congrArg z (Fin.ext h.symm)
    · simp [h]
      exact congrArg z (Fin.ext (by simp; omega))
  have h_right : ∀ p, splitL (joinL p) = p := fun ⟨z₀, w⟩ =>
    Prod.ext (by simp [splitL, joinL]) (funext fun i => by simp [splitL, joinL])
  have hf_prod : DifferentiableOn ℂ (f ∘ joinL)
      (hartogsFigure (E := Fin (n - 1) → ℂ) R r r') := by
    refine hf.comp joinL.differentiable.differentiableOn fun p hp => ?_
    have h_eq : (joinL p ⟨0, by omega⟩, fun i : Fin (n - 1) => joinL p ⟨i.1 + 1, by omega⟩) = p :=
      h_right p
    rw [Set.mem_ofPred_eq, h_eq]
    exact hp
  obtain ⟨G, ⟨hG_out, hG_diff, hG_eq⟩, hG_uniq⟩ :=
    hartogs_extension hr hrR hr' hr'R hf_prod
  refine ⟨G ∘ splitL, ⟨fun z hz => hG_out _ hz, ?_, ?_⟩, ?_⟩
  · exact hG_diff.comp splitL.differentiable.differentiableOn fun z hz => hz
  · intro z hz
    have h_eq := hG_eq hz
    dsimp [Function.comp_def] at h_eq
    change G (splitL z) = f (joinL (splitL z)) at h_eq
    rwa [h_left z] at h_eq
  · rintro F' ⟨hF'_out, hF'_diff, hF'_eq⟩
    have h_eq_G : F' ∘ joinL = G := by
      apply hG_uniq
      refine ⟨fun p hp => hF'_out (joinL p) ?_, ?_, ?_⟩
      · have h_eq : (joinL p ⟨0, by omega⟩, fun i : Fin (n - 1) => joinL p ⟨i.1 + 1, by omega⟩) = p :=
          h_right p
        rwa [h_eq]
      · exact hF'_diff.comp joinL.differentiable.differentiableOn fun p hp => by
          have h_eq : (joinL p ⟨0, by omega⟩, fun i : Fin (n - 1) => joinL p ⟨i.1 + 1, by omega⟩) = p :=
            h_right p
          rw [Set.mem_ofPred_eq, h_eq]
          exact hp
      · intro p hp
        dsimp [Function.comp_def]
        exact hF'_eq (by
          have h_eq : (joinL p ⟨0, by omega⟩, fun i : Fin (n - 1) => joinL p ⟨i.1 + 1, by omega⟩) = p :=
            h_right p
          rw [Set.mem_ofPred_eq, h_eq]
          exact hp)
    ext z
    calc F' z = (F' ∘ joinL) (splitL z) := by simp [h_left z]
      _ = G (splitL z) := by rw [h_eq_G]

/-- Punctured polydisk corollary in `ℂ²`: any holomorphic function on
`{(z, w) ∈ D(0, R)² | r' < ‖z‖ ∨ r' < ‖w‖}` extends uniquely to `D(0, R)²`. -/
theorem hartogs_extension_punctured_polydisk {f : ℂ × ℂ → ℂ} {R r' : ℝ}
    (hr' : 0 ≤ r') (hr'R : r' < R)
    (hf : DifferentiableOn ℂ f
      {p : ℂ × ℂ | p ∈ polydisk (E := ℂ) R ∧ (r' < ‖p.1‖ ∨ r' < ‖p.2‖)}) :
    ∃! F : ℂ × ℂ → ℂ,
      (∀ p ∉ polydisk (E := ℂ) R, F p = 0) ∧
      DifferentiableOn ℂ F (polydisk (E := ℂ) R) ∧
      EqOn F f {p : ℂ × ℂ | p ∈ polydisk (E := ℂ) R ∧ (r' < ‖p.1‖ ∨ r' < ‖p.2‖)} := by
  -- Use `r = (r' + R) / 2` and swap/combine with `hartogsFigure`:
  -- Wait: `hartogsFigure R r r'` contains `(ball 0 R ×ˢ ball 0 r)` which includes `(0, 0)`!
  -- Wait: the punctured polydisk `{p ∈ polydisk R | r' < ‖p.1‖ ∨ r' < ‖p.2‖}` does NOT contain `(0, 0)`!
  -- Instead, for any `w` with `r' < ‖w‖ < R`, `ball 0 R ×ˢ ball w (‖w‖ - r')` IS a disk in `w`,
  -- or simply shift `w` by `w₀` with `r' < ‖w₀‖ < R`? No, Cauchy integral in `p.1` on `C(0, ρ)`
  -- ALREADY works directly for ALL `(z, w) ∈ ball 0 ρ ×ˢ ball 0 R` because `C(0, ρ) ×ˢ ball 0 R`
  -- lies in `{p ∈ polydisk R | r' < ‖p.1‖}`!
  -- And on `ball 0 R ×ˢ (ball 0 R \ closedBall 0 r')`, `F = f` by 1D Cauchy integral formula!
  -- Let's prove it directly using `cauchyIntegral_differentiableOn`!
  classical
  let ρ := (r' + R) / 2
  have hρ_gt : r' < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < R := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := lt_of_le_of_lt hr' hρ_gt
  let U := {p : ℂ × ℂ | p ∈ polydisk (E := ℂ) R ∧ (r' < ‖p.1‖ ∨ r' < ‖p.2‖)}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {p : ℂ × ℂ | r' < ‖p.1‖ ∨ r' < ‖p.2‖} :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).union
        (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))
    exact (isOpen_polydisk R).inter h1
  have hU_sub : sphere (0 : ℂ) ρ ×ˢ ball (0 : ℂ) R ⊆ U := by
    rintro ⟨ζ, w⟩ ⟨hζ, hw⟩
    rw [mem_sphere_zero_iff_norm] at hζ
    refine ⟨⟨by rw [mem_ball, dist_zero_right, hζ]; exact hρ_lt, hw⟩, Or.inl ?_⟩
    linarith
  let G_cauchy : ℂ × ℂ → ℂ := fun p =>
    (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, ρ), (ζ - p.1)⁻¹ • f (ζ, p.2)
  have hG_diff : DifferentiableOn ℂ G_cauchy (ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) R) :=
    cauchyIntegral_differentiableOn hρ_pos hU_open hU_sub hf
  have hG_eq_outer_w : ∀ z ∈ ball (0 : ℂ) ρ, ∀ w ∈ ball (0 : ℂ) R \ closedBall (0 : ℂ) r',
      G_cauchy (z, w) = f (z, w) := by
    intro z hz w ⟨hw_R, hw_r'⟩
    have hw_gt : r' < ‖w‖ := by rw [mem_closedBall, dist_zero_right] at hw_r'; linarith
    have hf_slice : DifferentiableOn ℂ (fun ζ => f (ζ, w)) (closedBall (0 : ℂ) ρ) := by
      refine hf.comp (differentiable_id.prodMk (differentiable_const w)).differentiableOn ?_
      intro ζ hζ
      rw [mem_closedBall, dist_zero_right] at hζ
      exact ⟨⟨by rw [mem_ball, dist_zero_right]; linarith, hw_R⟩, Or.inr hw_gt⟩
    have h_cif := (hf_slice.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz
    simpa [G_cauchy] using h_cif
  -- For `r' < ‖z‖ < ρ`, `w ↦ G_cauchy (z, w)` and `w ↦ f (z, w)` are holomorphic on `ball 0 R`
  -- and agree on the nonempty open set `ball 0 R \ closedBall 0 r'` (e.g. near `w₀ = ((r' + R) / 2 : ℂ)`),
  -- hence agree on `ball 0 R` by the 1D identity theorem!
  have hG_eq_overlap : EqOn G_cauchy f
      ((ball (0 : ℂ) ρ \ closedBall (0 : ℂ) r') ×ˢ ball (0 : ℂ) R) := by
    rintro ⟨z, w⟩ ⟨⟨hz_ρ, hz_r'⟩, hw_R⟩
    have hz_gt : r' < ‖z‖ := by rw [mem_closedBall, dist_zero_right] at hz_r'; linarith
    have hg₁ : AnalyticOnNhd ℂ (fun w' => G_cauchy (z, w')) (ball (0 : ℂ) R) :=
      (hG_diff.comp (differentiable_const z |>.prodMk differentiable_id).differentiableOn
        (fun w' hw' => ⟨hz_ρ, hw'⟩)).analyticOnNhd isOpen_ball
    have hg₂ : AnalyticOnNhd ℂ (fun w' => f (z, w')) (ball (0 : ℂ) R) := by
      have hf_sl : DifferentiableOn ℂ (fun w' => f (z, w')) (ball (0 : ℂ) R) := by
        refine hf.comp (differentiable_const z |>.prodMk differentiable_id).differentiableOn ?_
        intro w' hw'
        exact ⟨⟨ball_subset_ball hρ_lt.le hz_ρ, hw'⟩, Or.inl hz_gt⟩
      exact hf_sl.analyticOnNhd isOpen_ball
    let w₀ : ℂ := ((r' + R) / 2 : ℝ)
    have hw₀_R : w₀ ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hw₀_r' : w₀ ∉ closedBall (0 : ℂ) r' := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have h_ev : (fun w' => G_cauchy (z, w')) =ᶠ[𝓝 w₀] (fun w' => f (z, w')) := by
      have h_mem : ball (0 : ℂ) R \ closedBall (0 : ℂ) r' ∈ 𝓝 w₀ :=
        (isOpen_ball.sdiff isClosed_closedBall).mem_nhds ⟨hw₀_R, hw₀_r'⟩
      filter_upwards [h_mem] with w' hw'
      exact hG_eq_outer_w z hz_ρ w' hw'
    exact hg₁.eqOn_of_preconnected_of_eventuallyEq hg₂ (convex_ball (0 : ℂ) R).isPreconnected
      hw₀_R h_ev hw_R
  let F : ℂ × ℂ → ℂ := fun p =>
    if p ∈ polydisk (E := ℂ) R then
      if ‖p.1‖ < ρ then G_cauchy p else f p
    else 0
  have hF_out : ∀ p ∉ polydisk (E := ℂ) R, F p = 0 := fun p hp => by simp [F, hp]
  have hF_eq_G : EqOn F G_cauchy (ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) R) := by
    rintro ⟨z, w⟩ ⟨hz_ρ, hw_R⟩
    have hz_lt : ‖z‖ < ρ := by simpa [mem_ball, dist_zero_right] using hz_ρ
    have h_poly : (z, w) ∈ polydisk (E := ℂ) R := ⟨ball_subset_ball hρ_lt.le hz_ρ, hw_R⟩
    simp [F, h_poly, hz_lt]
  have hF_eq_f_shell : EqOn F f ((ball (0 : ℂ) R \ closedBall (0 : ℂ) r') ×ˢ ball (0 : ℂ) R) := by
    rintro ⟨z, w⟩ ⟨⟨hz_R, hz_r'⟩, hw_R⟩
    simp only [F, polydisk, mem_prod, hz_R, hw_R, and_self, ↓reduceIte]
    split_ifs with h_lt
    · exact hG_eq_overlap ⟨⟨by simpa [mem_ball, dist_zero_right] using h_lt, hz_r'⟩, hw_R⟩
    · rfl
  have hF_diff : DifferentiableOn ℂ F (polydisk (E := ℂ) R) := by
    rintro ⟨z, w⟩ ⟨hz_R, hw_R⟩
    by_cases hz_lt : ‖z‖ < ρ
    · have hz_ρ : z ∈ ball (0 : ℂ) ρ := by simpa [mem_ball, dist_zero_right] using hz_lt
      exact ((hG_diff.congr hF_eq_G).differentiableAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hz_ρ, hw_R⟩)).differentiableWithinAt
    · have hz_r' : z ∉ closedBall (0 : ℂ) r' := by
        rw [mem_closedBall, dist_zero_right]; linarith
      have hf_shell : DifferentiableOn ℂ f ((ball (0 : ℂ) R \ closedBall (0 : ℂ) r') ×ˢ ball (0 : ℂ) R) := by
        refine hf.mono ?_
        rintro ⟨z', w'⟩ ⟨⟨hz'_R, hz'_r'⟩, hw'_R⟩
        rw [mem_closedBall, dist_zero_right] at hz'_r'
        exact ⟨⟨hz'_R, hw'_R⟩, Or.inl (by linarith)⟩
      exact ((hf_shell.congr hF_eq_f_shell).differentiableAt
        (((isOpen_ball.sdiff isClosed_closedBall).prod isOpen_ball).mem_nhds
          ⟨⟨hz_R, hz_r'⟩, hw_R⟩)).differentiableWithinAt
  have hF_eq_U : EqOn F f U := by
    rintro ⟨z, w⟩ ⟨⟨hz_R, hw_R⟩, h_or⟩
    simp only [F, polydisk, mem_prod, hz_R, hw_R, and_self, ↓reduceIte]
    split_ifs with h_lt
    · have hz_ρ : z ∈ ball (0 : ℂ) ρ := by simpa [mem_ball, dist_zero_right] using h_lt
      rcases h_or with hz_gt | hw_gt
      · exact hG_eq_overlap ⟨⟨hz_ρ, by rw [mem_closedBall, dist_zero_right]; linarith⟩, hw_R⟩
      · exact hG_eq_outer_w z hz_ρ w ⟨hw_R, by rw [mem_closedBall, dist_zero_right]; linarith⟩
    · rfl
  refine ⟨F, ⟨hF_out, hF_diff, hF_eq_U⟩, ?_⟩
  rintro F' ⟨hF'_out, hF'_diff, hF'_eq⟩
  ext ⟨z, w⟩
  by_cases hp : (z, w) ∈ polydisk (E := ℂ) R
  · have hg₁ : AnalyticOnNhd ℂ (fun w' => F' (z, w')) (ball (0 : ℂ) R) :=
      (hF'_diff.comp (differentiable_const z |>.prodMk differentiable_id).differentiableOn
        (fun w' hw' => ⟨hp.1, hw'⟩)).analyticOnNhd isOpen_ball
    have hg₂ : AnalyticOnNhd ℂ (fun w' => F (z, w')) (ball (0 : ℂ) R) :=
      (hF_diff.comp (differentiable_const z |>.prodMk differentiable_id).differentiableOn
        (fun w' hw' => ⟨hp.1, hw'⟩)).analyticOnNhd isOpen_ball
    let w₀ : ℂ := ((r' + R) / 2 : ℝ)
    have hw₀_R : w₀ ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hw₀_r' : w₀ ∉ closedBall (0 : ℂ) r' := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have h_ev : (fun w' => F' (z, w')) =ᶠ[𝓝 w₀] (fun w' => F (z, w')) := by
      have h_mem : ball (0 : ℂ) R \ closedBall (0 : ℂ) r' ∈ 𝓝 w₀ :=
        (isOpen_ball.sdiff isClosed_closedBall).mem_nhds ⟨hw₀_R, hw₀_r'⟩
      filter_upwards [h_mem] with w' hw'
      have h_in_U : (z, w') ∈ U := ⟨⟨hp.1, hw'.1⟩, Or.inr (by
        have := hw'.2; rw [mem_closedBall, dist_zero_right] at this; linarith)⟩
      rw [hF'_eq h_in_U, hF_eq_U h_in_U]
    exact hg₁.eqOn_of_preconnected_of_eventuallyEq hg₂ (convex_ball (0 : ℂ) R).isPreconnected
      hw₀_R h_ev hp.2
  · rw [hF'_out _ hp, hF_out _ hp]

end HartogsExtension

end
