module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace BertrandDiquetPuiseux

open Real MeasureTheory intervalIntegral Filter Topology

/-- Geodesic circle circumference `C(r) = ∫ θ in 0..2π, g r θ` for radial Jacobian `g`. -/
noncomputable def geodesicCircumference (g : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), g r θ

/-- Geodesic disk area `A(r) = ∫ ρ in 0..r, ∫ θ in 0..2π, g ρ θ` for radial Jacobian `g`. -/
noncomputable def geodesicArea (g : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..r, geodesicCircumference g ρ

/-- **Uniform Taylor expansion from the Jacobi equation**:
If `g(r, θ)` satisfies the Jacobi equation `g_{rr} + K(r, θ) g = 0` with `g(0, θ) = 0`,
`g_r(0, θ) = 1`, `g` and `K` bounded near `r = 0`, and `K(r, θ) → K₀` uniformly in `θ ∈ [0, 2π]`
as `r → 0⁺`, then `g(r, θ) = r - (K₀ / 6) r³ + o(r³)` uniformly in `θ ∈ [0, 2π]`. -/
theorem jacobi_taylor_expansion
    {g g_r g_rr K : ℝ → ℝ → ℝ} {K₀ r₀ B M : ℝ}
    (hr₀ : 0 < r₀) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hg0 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), g 0 θ = 0)
    (hgr0 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), g_r 0 θ = 1)
    (hg_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ∀ r ∈ Set.Icc 0 r₀,
      HasDerivAt (fun s => g s θ) (g_r r θ) r)
    (hgr_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ∀ r ∈ Set.Icc 0 r₀,
      HasDerivAt (fun s => g_r s θ) (g_rr r θ) r)
    (h_jacobi : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ∀ r ∈ Set.Icc 0 r₀,
      g_rr r θ + K r θ * g r θ = 0)
    (hg_bdd : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ∀ r ∈ Set.Icc 0 r₀, |g r θ| ≤ B)
    (hK_bdd : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ∀ r ∈ Set.Icc 0 r₀, |K r θ| ≤ M)
    (hK_unif : ∀ ε > 0, ∃ δ ∈ Set.Ioo 0 r₀, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π),
      ∀ r ∈ Set.Icc 0 δ, |K r θ - K₀| ≤ ε)
    (hgr_cont : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ContinuousOn (fun s => g_r s θ) (Set.Icc 0 r₀))
    (hgrr_cont : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ContinuousOn (fun s => g_rr s θ) (Set.Icc 0 r₀)) :
    ∀ ε > 0, ∃ δ ∈ Set.Ioo 0 r₀, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π),
      ∀ r ∈ Set.Icc 0 δ, |g r θ - (r - (K₀ / 6) * r ^ 3)| ≤ ε * r ^ 3 := by
  intro ε hε
  let η := min 1 (ε / (1 + |K₀| + 1))
  have hη_pos : 0 < η := lt_min one_pos (div_pos hε (by positivity))
  rcases hK_unif η hη_pos with ⟨δ₁, hδ₁_mem, hδ₁⟩
  let δ := min δ₁ (min r₀ (η / (M * B + 1)))
  have hδ_pos : 0 < δ := lt_min hδ₁_mem.1 (lt_min hr₀ (div_pos hη_pos (by positivity)))
  have hδ_le_r₀ : δ ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_lt_r₀ : δ < r₀ := lt_of_le_of_lt (min_le_left _ _) hδ₁_mem.2
  refine ⟨δ, ⟨hδ_pos, hδ_lt_r₀⟩, fun θ hθ r hr => ?_⟩
  have hr_r₀ : r ≤ r₀ := hr.2.trans hδ_le_r₀
  have hr_δ₁ : r ≤ δ₁ := hr.2.trans (min_le_left _ _)
  have hr_eta : r ≤ η / (M * B + 1) := hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Step 1: |g_r s θ - 1| ≤ η for s ∈ [0, r]
  have hgr_close : ∀ s ∈ Set.Icc 0 r, |g_r s θ - 1| ≤ η := by
    intro s hs
    have hs_r₀ : s ≤ r₀ := hs.2.trans hr_r₀
    have hint : IntervalIntegrable (fun u => g_rr u θ) volume 0 s :=
      ((hgrr_cont θ hθ).mono (Set.uIcc_of_le hs.1 ▸ Set.Icc_subset_Icc_right hs_r₀)).intervalIntegrable
    have hftc : g_r s θ - 1 = ∫ u in (0 : ℝ)..s, g_rr u θ := by
      rw [← hgr0 θ hθ]
      symm
      exact integral_eq_sub_of_hasDerivAt
        (fun u hu => hgr_deriv θ hθ u ⟨(Set.uIcc_of_le hs.1 ▸ hu).1,
          (Set.uIcc_of_le hs.1 ▸ hu).2.trans hs_r₀⟩) hint
    rw [hftc]
    have h_bd : ∀ u ∈ Set.uIoc 0 s, ‖g_rr u θ‖ ≤ M * B := by
      intro u hu
      have hu_mem : u ∈ Set.Icc 0 r₀ := by
        rw [Set.uIoc_of_le hs.1] at hu
        exact ⟨hu.1.le, hu.2.trans hs_r₀⟩
      have hjac := h_jacobi θ hθ u hu_mem
      have h_eq : g_rr u θ = -(K u θ * g u θ) := by linarith
      rw [Real.norm_eq_abs, h_eq, abs_neg, abs_mul]
      exact mul_le_mul (hK_bdd θ hθ u hu_mem) (hg_bdd θ hθ u hu_mem) (abs_nonneg _) hM
    have h_le := norm_integral_le_of_norm_le_const h_bd
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at h_le
    calc |∫ u in (0 : ℝ)..s, g_rr u θ|
        ≤ (M * B) * s := h_le
      _ ≤ (M * B + 1) * r := mul_le_mul (by linarith) hs.2 hs.1 (by positivity)
      _ ≤ (M * B + 1) * (η / (M * B + 1)) := mul_le_mul_of_nonneg_left hr_eta (by positivity)
      _ = η := by
        have hne : M * B + 1 ≠ 0 := by positivity
        field_simp
  -- Step 2: |g s θ - s| ≤ η * s for s ∈ [0, r]
  have hg_close : ∀ s ∈ Set.Icc 0 r, |g s θ - s| ≤ η * s := by
    intro s hs
    have hs_r₀ : s ≤ r₀ := hs.2.trans hr_r₀
    have hint : IntervalIntegrable (fun u => g_r u θ - 1) volume 0 s :=
      (((hgr_cont θ hθ).mono (Set.uIcc_of_le hs.1 ▸ Set.Icc_subset_Icc_right hs_r₀)).sub
        continuousOn_const).intervalIntegrable
    have hftc : g s θ - s = ∫ u in (0 : ℝ)..s, (g_r u θ - 1) := by
      have h_sub : (g s θ - s) - (g 0 θ - 0) = ∫ u in (0 : ℝ)..s, (g_r u θ - 1) := by
        symm
        exact integral_eq_sub_of_hasDerivAt
          (fun u hu => (hg_deriv θ hθ u ⟨(Set.uIcc_of_le hs.1 ▸ hu).1,
            (Set.uIcc_of_le hs.1 ▸ hu).2.trans hs_r₀⟩).sub (hasDerivAt_id u)) hint
      simpa [hg0 θ hθ] using h_sub
    rw [hftc]
    have h_bd : ∀ u ∈ Set.uIoc 0 s, ‖g_r u θ - 1‖ ≤ η := by
      intro u hu
      rw [Set.uIoc_of_le hs.1] at hu
      simpa [Real.norm_eq_abs] using hgr_close u ⟨hu.1.le, hu.2.trans hs.2⟩
    have h_le := norm_integral_le_of_norm_le_const h_bd
    simpa [Real.norm_eq_abs, abs_of_nonneg hs.1] using h_le
  -- Step 3: Remainder h(s) = g s θ - (s - (K₀ / 6) * s ^ 3)
  let h : ℝ → ℝ := fun s => g s θ - (s - (K₀ / 6) * s ^ 3)
  let h' : ℝ → ℝ := fun s => g_r s θ - (1 - (K₀ / 2) * s ^ 2)
  let h'' : ℝ → ℝ := fun s => g_rr s θ + K₀ * s
  have hh'_bound : ∀ u ∈ Set.Icc 0 r, |h' u| ≤ (ε / 2) * u ^ 2 := by
    intro u hu
    have hu_r₀ : u ≤ r₀ := hu.2.trans hr_r₀
    have hint : IntervalIntegrable h'' volume 0 u :=
      (((hgrr_cont θ hθ).mono (Set.uIcc_of_le hu.1 ▸ Set.Icc_subset_Icc_right hu_r₀)).add
        (continuousOn_const.mul continuousOn_id)).intervalIntegrable
    have hftc : h' u = ∫ s in (0 : ℝ)..u, h'' s := by
      have h0 : h' 0 = 0 := by simp [h', hgr0 θ hθ]
      have hsub : h' u - h' 0 = ∫ s in (0 : ℝ)..u, h'' s := by
        symm
        refine integral_eq_sub_of_hasDerivAt (fun s hs => ?_) hint
        have hs_r₀ : s ≤ r₀ := (Set.uIcc_of_le hu.1 ▸ hs).2.trans hu_r₀
        have hs_0 : 0 ≤ s := (Set.uIcc_of_le hu.1 ▸ hs).1
        have hd := (hgr_deriv θ hθ s ⟨hs_0, hs_r₀⟩).sub
          ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).const_mul (K₀ / 2)))
        refine hd.congr_deriv ?_
        simp [h'']
        ring
      rwa [h0, sub_zero] at hsub
    rw [hftc]
    have h_bd : ∀ s ∈ Set.Icc 0 u, ‖h'' s‖ ≤ ε * s := by
      intro s hs
      have hs_r : s ∈ Set.Icc 0 r := ⟨hs.1, hs.2.trans hu.2⟩
      have hs_δ₁ : s ∈ Set.Icc 0 δ₁ := ⟨hs.1, hs_r.2.trans hr_δ₁⟩
      have hs_r₀ : s ∈ Set.Icc 0 r₀ := ⟨hs.1, hs_r.2.trans hr_r₀⟩
      have hjac := h_jacobi θ hθ s hs_r₀
      have h_eq : h'' s = (K₀ - K s θ) * s - K s θ * (g s θ - s) := by
        simp only [h'']
        linarith
      rw [Real.norm_eq_abs, h_eq]
      have hK_diff : |K s θ - K₀| ≤ η := hδ₁ θ hθ s hs_δ₁
      have hK_abs : |K s θ| ≤ |K₀| + η := by
        have := abs_sub_abs_le_abs_sub (K s θ) K₀
        linarith
      have hg_c := hg_close s hs_r
      have hη_le1 : η ≤ 1 := min_le_left _ _
      have hη_eps : η ≤ ε / (1 + |K₀| + 1) := min_le_right _ _
      calc |(K₀ - K s θ) * s - K s θ * (g s θ - s)|
          ≤ |(K₀ - K s θ) * s| + |K s θ * (g s θ - s)| := abs_sub _ _
        _ = |K s θ - K₀| * s + |K s θ| * |g s θ - s| := by
            rw [abs_mul, abs_mul, abs_sub_comm K₀ (K s θ), abs_of_nonneg hs.1]
        _ ≤ η * s + (|K₀| + η) * (η * s) := by
            refine add_le_add (mul_le_mul_of_nonneg_right hK_diff hs.1) ?_
            exact mul_le_mul hK_abs hg_c (abs_nonneg _) (by positivity)
        _ = η * (1 + |K₀| + η) * s := by ring
        _ ≤ (ε / (1 + |K₀| + 1)) * (1 + |K₀| + 1) * s := by
            refine mul_le_mul_of_nonneg_right ?_ hs.1
            exact mul_le_mul hη_eps (by linarith) (by positivity) (by positivity)
        _ = ε * s := by
            have hne : 1 + |K₀| + 1 ≠ 0 := by positivity
            field_simp
    have h_int_le : |∫ s in (0 : ℝ)..u, h'' s| ≤ ∫ s in (0 : ℝ)..u, (ε * s) := by
      have hint_rhs : IntervalIntegrable (fun s => ε * s) volume 0 u :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have h_norm := intervalIntegral.norm_integral_le_integral_norm (a := 0) (b := u)
        (f := h'') (μ := volume) hu.1
      have h_mono := intervalIntegral.integral_mono_on (a := 0) (b := u) (μ := volume) hu.1
        hint.norm hint_rhs fun s hs => h_bd s hs
      simpa [Real.norm_eq_abs] using h_norm.trans h_mono
    have h_eval : ∫ s in (0 : ℝ)..u, (ε * s) = (ε / 2) * u ^ 2 := by
      have h_ftc := integral_eq_sub_of_hasDerivAt
        (f := fun s => (ε / 2) * s ^ 2) (f' := fun s => ε * s) (a := 0) (b := u)
        (fun s _ => ((hasDerivAt_pow 2 s).const_mul (ε / 2)).congr_deriv (by simp; ring))
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      rw [h_ftc]
      ring
    exact h_int_le.trans_eq h_eval
  have hint_h' : IntervalIntegrable h' volume 0 r :=
    (((hgr_cont θ hθ).mono (Set.uIcc_of_le hr.1 ▸ Set.Icc_subset_Icc_right hr_r₀)).sub
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_pow 2)))).intervalIntegrable
  have hftc_h : h r = ∫ u in (0 : ℝ)..r, h' u := by
    have h0 : h 0 = 0 := by simp [h, hg0 θ hθ]
    have hsub : h r - h 0 = ∫ u in (0 : ℝ)..r, h' u := by
      symm
      refine integral_eq_sub_of_hasDerivAt (fun u hu => ?_) hint_h'
      have hu_r₀ : u ≤ r₀ := (Set.uIcc_of_le hr.1 ▸ hu).2.trans hr_r₀
      have hu_0 : 0 ≤ u := (Set.uIcc_of_le hr.1 ▸ hu).1
      have hd := (hg_deriv θ hθ u ⟨hu_0, hu_r₀⟩).sub
        ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).const_mul (K₀ / 6)))
      refine hd.congr_deriv ?_
      simp [h']
      ring
    rwa [h0, sub_zero] at hsub
  rw [show g r θ - (r - (K₀ / 6) * r ^ 3) = h r from rfl, hftc_h]
  have h_int_le : |∫ u in (0 : ℝ)..r, h' u| ≤ ∫ u in (0 : ℝ)..r, ((ε / 2) * u ^ 2) := by
    have hint_rhs : IntervalIntegrable (fun u => (ε / 2) * u ^ 2) volume 0 r :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have h_norm := intervalIntegral.norm_integral_le_integral_norm (a := 0) (b := r)
      (f := h') (μ := volume) hr.1
    have h_mono := intervalIntegral.integral_mono_on (a := 0) (b := r) (μ := volume) hr.1
      hint_h'.norm hint_rhs fun u hu => by
        simpa [Real.norm_eq_abs] using hh'_bound u hu
    simpa [Real.norm_eq_abs] using h_norm.trans h_mono
  have h_eval : ∫ u in (0 : ℝ)..r, ((ε / 2) * u ^ 2) = (ε / 6) * r ^ 3 := by
    have h_ftc := integral_eq_sub_of_hasDerivAt
      (f := fun u => (ε / 6) * u ^ 3) (f' := fun u => (ε / 2) * u ^ 2) (a := 0) (b := r)
      (fun u _ => ((hasDerivAt_pow 3 u).const_mul (ε / 6)).congr_deriv (by simp; ring))
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _)
    rw [h_ftc]
    ring
  calc |∫ u in (0 : ℝ)..r, h' u|
      ≤ (ε / 6) * r ^ 3 := h_int_le.trans_eq h_eval
    _ ≤ ε * r ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr.1 3)

/-- **Bertrand-Diquet-Puiseux theorem (circumference and area limits)**:
If `g(r, θ) = r - (K₀ / 6) r³ + o(r³)` uniformly in `θ ∈ [0, 2π]` as `r → 0⁺`
(as proved in `jacobi_taylor_expansion`), then:
1. `lim_{r → 0⁺} 3 (2π r - C(r)) / (π r³) = K₀`,
2. `lim_{r → 0⁺} 12 (π r² - A(r)) / (π r⁴) = K₀`. -/
theorem bertrand_diguet_puiseux
    {g : ℝ → ℝ → ℝ} {K₀ r₀ : ℝ}
    (hg_int : ∀ r ∈ Set.Icc 0 r₀, IntervalIntegrable (g r) volume 0 (2 * π))
    (hC_int : ∀ r ∈ Set.Icc 0 r₀, IntervalIntegrable (geodesicCircumference g) volume 0 r)
    (h_taylor : ∀ ε > 0, ∃ δ ∈ Set.Ioo 0 r₀, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π),
      ∀ r ∈ Set.Icc 0 δ, |g r θ - (r - (K₀ / 6) * r ^ 3)| ≤ ε * r ^ 3) :
    Tendsto (fun r => 3 * (2 * π * r - geodesicCircumference g r) / (π * r ^ 3))
      (𝓝[>] 0) (𝓝 K₀) ∧
    Tendsto (fun r => 12 * (π * r ^ 2 - geodesicArea g r) / (π * r ^ 4))
      (𝓝[>] 0) (𝓝 K₀) := by
  have hC_bound : ∀ ε > 0, ∃ δ ∈ Set.Ioo 0 r₀, ∀ r ∈ Set.Icc 0 δ,
      |geodesicCircumference g r - (2 * π * r - (K₀ / 3) * π * r ^ 3)| ≤ 2 * π * ε * r ^ 3 := by
    intro ε hε
    rcases h_taylor ε hε with ⟨δ, hδ_mem, hδ⟩
    refine ⟨δ, hδ_mem, fun r hr => ?_⟩
    have hr_r₀ : r ∈ Set.Icc 0 r₀ := ⟨hr.1, hr.2.trans hδ_mem.2.le⟩
    have h_const_int : 2 * π * r - (K₀ / 3) * π * r ^ 3 =
        ∫ _θ in (0 : ℝ)..(2 * π), (r - (K₀ / 6) * r ^ 3) := by
      simp only [intervalIntegral.integral_const, sub_zero]
      ring
    rw [h_const_int, geodesicCircumference,
      ← intervalIntegral.integral_sub (hg_int r hr_r₀) intervalIntegrable_const]
    have h_bd : ∀ θ ∈ Set.uIoc 0 (2 * π),
        ‖g r θ - (r - (K₀ / 6) * r ^ 3)‖ ≤ ε * r ^ 3 := by
      intro θ hθ
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      simpa [Real.norm_eq_abs] using hδ θ ⟨hθ.1.le, hθ.2⟩ r hr
    have h_le := norm_integral_le_of_norm_le_const h_bd
    rw [Real.norm_eq_abs, sub_zero,
      abs_of_pos (show (0 : ℝ) < 2 * π by linarith [Real.pi_pos])] at h_le
    linarith
  constructor
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rcases hC_bound (ε / 12) (by positivity) with ⟨δ, hδ_mem, hδ⟩
    refine ⟨δ, hδ_mem.1, fun r hr_pos hr_dist => ?_⟩
    have hr_pos' : 0 < r := hr_pos
    have hr_lt : r < δ := by
      have := hr_dist
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos'] at this
      exact this
    have h_est := hδ r ⟨hr_pos'.le, hr_lt.le⟩
    rw [Real.dist_eq]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr_pos'.ne'
    have h_diff : 3 * (2 * π * r - geodesicCircumference g r) / (π * r ^ 3) - K₀ =
        3 * ((2 * π * r - (K₀ / 3) * π * r ^ 3) - geodesicCircumference g r) / (π * r ^ 3) := by
      field_simp
      ring
    rw [h_diff, abs_div, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_pos (mul_pos Real.pi_pos (pow_pos hr_pos' 3)), abs_sub_comm]
    calc 3 * |geodesicCircumference g r - (2 * π * r - (K₀ / 3) * π * r ^ 3)| / (π * r ^ 3)
        ≤ 3 * (2 * π * (ε / 12) * r ^ 3) / (π * r ^ 3) := by
          gcongr
      _ = ε / 2 := by
          field_simp
          ring
      _ < ε := half_lt_self hε
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rcases hC_bound (ε / 12) (by positivity) with ⟨δ, hδ_mem, hδ⟩
    refine ⟨δ, hδ_mem.1, fun r hr_pos hr_dist => ?_⟩
    have hr_pos' : 0 < r := hr_pos
    have hr_lt : r < δ := by
      have := hr_dist
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos'] at this
      exact this
    have hr_r₀ : r ∈ Set.Icc 0 r₀ := ⟨hr_pos'.le, hr_lt.le.trans hδ_mem.2.le⟩
    have h_poly_int : π * r ^ 2 - (K₀ / 12) * π * r ^ 4 =
        ∫ ρ in (0 : ℝ)..r, (2 * π * ρ - (K₀ / 3) * π * ρ ^ 3) := by
      have hint_poly : IntervalIntegrable (fun ρ => 2 * π * ρ - (K₀ / 3) * π * ρ ^ 3) volume 0 r :=
        ((continuous_const.mul continuous_id).sub
          (continuous_const.mul (continuous_pow 3))).intervalIntegrable _ _
      have h_ftc := integral_eq_sub_of_hasDerivAt
        (f := fun ρ => π * ρ ^ 2 - (K₀ / 12) * π * ρ ^ 4)
        (f' := fun ρ => 2 * π * ρ - (K₀ / 3) * π * ρ ^ 3) (a := 0) (b := r)
        (fun ρ _ => (((hasDerivAt_pow 2 ρ).const_mul π).sub
          ((hasDerivAt_pow 4 ρ).const_mul ((K₀ / 12) * π))).congr_deriv (by simp; ring))
        hint_poly
      rw [h_ftc]
      ring
    have hA_diff : |geodesicArea g r - (π * r ^ 2 - (K₀ / 12) * π * r ^ 4)| ≤
        (π * (ε / 12) / 2) * r ^ 4 := by
      rw [geodesicArea, h_poly_int]
      have hint_poly : IntervalIntegrable (fun ρ => 2 * π * ρ - (K₀ / 3) * π * ρ ^ 3) volume 0 r :=
        ((continuous_const.mul continuous_id).sub
          (continuous_const.mul (continuous_pow 3))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub (hC_int r hr_r₀) hint_poly]
      have hint_sub : IntervalIntegrable
          (fun ρ => geodesicCircumference g ρ - (2 * π * ρ - (K₀ / 3) * π * ρ ^ 3)) volume 0 r :=
        (hC_int r hr_r₀).sub hint_poly
      have hint_rhs : IntervalIntegrable (fun ρ => 2 * π * (ε / 12) * ρ ^ 3) volume 0 r :=
        (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
      have h_norm := intervalIntegral.norm_integral_le_integral_norm (a := 0) (b := r)
        (f := fun ρ => geodesicCircumference g ρ - (2 * π * ρ - (K₀ / 3) * π * ρ ^ 3))
        (μ := volume) hr_pos'.le
      have h_mono := intervalIntegral.integral_mono_on (a := 0) (b := r) (μ := volume)
        hr_pos'.le hint_sub.norm hint_rhs fun ρ hρ => by
          simpa [Real.norm_eq_abs] using hδ ρ ⟨hρ.1, hρ.2.trans hr_lt.le⟩
      have h_le : |∫ ρ in (0 : ℝ)..r,
          (geodesicCircumference g ρ - (2 * π * ρ - (K₀ / 3) * π * ρ ^ 3))| ≤
          ∫ ρ in (0 : ℝ)..r, (2 * π * (ε / 12) * ρ ^ 3) := by
        simpa [Real.norm_eq_abs] using h_norm.trans h_mono
      have h_eval : ∫ ρ in (0 : ℝ)..r, (2 * π * (ε / 12) * ρ ^ 3) =
          (π * (ε / 12) / 2) * r ^ 4 := by
        have h_ftc := integral_eq_sub_of_hasDerivAt
          (f := fun ρ => (π * (ε / 12) / 2) * ρ ^ 4)
          (f' := fun ρ => 2 * π * (ε / 12) * ρ ^ 3) (a := 0) (b := r)
          (fun ρ _ => ((hasDerivAt_pow 4 ρ).const_mul (π * (ε / 12) / 2)).congr_deriv
            (by simp; ring))
          hint_rhs
        rw [h_ftc]
        ring
      exact h_le.trans_eq h_eval
    rw [Real.dist_eq]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr_pos'.ne'
    have h_diff : 12 * (π * r ^ 2 - geodesicArea g r) / (π * r ^ 4) - K₀ =
        12 * ((π * r ^ 2 - (K₀ / 12) * π * r ^ 4) - geodesicArea g r) / (π * r ^ 4) := by
      field_simp
      ring
    rw [h_diff, abs_div, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_pos (mul_pos Real.pi_pos (pow_pos hr_pos' 4)), abs_sub_comm]
    calc 12 * |geodesicArea g r - (π * r ^ 2 - (K₀ / 12) * π * r ^ 4)| / (π * r ^ 4)
        ≤ 12 * ((π * (ε / 12) / 2) * r ^ 4) / (π * r ^ 4) := by
          gcongr
      _ = ε / 2 := by
          field_simp
      _ < ε := half_lt_self hε

end BertrandDiquetPuiseux
