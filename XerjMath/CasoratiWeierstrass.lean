module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Casorati–Weierstrass theorem

This file proves the Casorati–Weierstrass (Weierstrass–Casorati) theorem (`Q2226962` in the Xerj
Math observatory / Mathlib 1000+ list) for holomorphic functions on punctured disks in `ℂ`:

* `CasoratiWeierstrass.trichotomy`: **Isolated-singularity trichotomy** — for `f : ℂ → ℂ`
  holomorphic on `Metric.ball z₀ R \ {z₀}` (`0 < R`), either `f` has a finite limit at `z₀`
  (removable singularity), or `‖f z‖ → +∞` as `z → z₀` (pole), or `f '' (Metric.ball z₀ r \ {z₀})`
  is dense in `ℂ` for every `0 < r ≤ R`.
* `CasoratiWeierstrass.casorati_weierstrass`: **Casorati–Weierstrass theorem** — if `f` has an
  essential singularity at `z₀` (neither a finite limit nor `‖f z‖ → +∞`), then
  `Dense (f '' (Metric.ball z₀ r \ {z₀}))` for every `0 < r ≤ R`.
* `CasoratiWeierstrass.casorati_weierstrass_eps`: explicit `ε`-form — for every `0 < r ≤ R`,
  `w : ℂ`, and `ε > 0`, there exists `z ∈ Metric.ball z₀ r \ {z₀}` with `dist (f z) w < ε`.
* `CasoratiWeierstrass.casorati_weierstrass_of_unbounded_pow_mul`: polynomial-growth formulation —
  if no `(z - z₀) ^ k * f z` is bounded on any punctured ball `Metric.ball z₀ r \ {z₀}`
  (`0 < r ≤ R`), then `Dense (f '' (Metric.ball z₀ r \ {z₀}))` for every `0 < r ≤ R`.
-/

open Filter Topology Metric Complex

public section

namespace CasoratiWeierstrass

/-- **Isolated-singularity trichotomy**: if `f : ℂ → ℂ` is holomorphic on `Metric.ball z₀ R \ {z₀}`
(`0 < R`), then one of the following holds:
1. `∃ L : ℂ, Tendsto f (𝓝[≠] z₀) (𝓝 L)` (removable singularity),
2. `Tendsto (fun z => ‖f z‖) (𝓝[≠] z₀) atTop` (pole), or
3. `∀ r : ℝ, 0 < r → r ≤ R → Dense (f '' (Metric.ball z₀ r \ {z₀}))` (essential singularity). -/
theorem trichotomy {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (_hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R \ {z₀})) :
    (∃ L : ℂ, Tendsto f (𝓝[≠] z₀) (𝓝 L)) ∨
      Tendsto (fun z => ‖f z‖) (𝓝[≠] z₀) atTop ∨
      (∀ r : ℝ, 0 < r → r ≤ R → Dense (f '' (Metric.ball z₀ r \ {z₀}))) := by
  by_cases hdense : ∀ r : ℝ, 0 < r → r ≤ R → Dense (f '' (Metric.ball z₀ r \ {z₀}))
  · exact Or.inr (Or.inr hdense)
  · push Not at hdense
    obtain ⟨r, hr_pos, hr_le, hnot_dense⟩ := hdense
    rw [Metric.dense_iff] at hnot_dense
    push Not at hnot_dense
    obtain ⟨w, δ, hδ_pos, havoid⟩ := hnot_dense
    have hdist_ge : ∀ z ∈ Metric.ball z₀ r \ {z₀}, δ ≤ ‖f z - w‖ := by
      intro z hz
      by_contra hlt
      push Not at hlt
      have hmem : f z ∈ Metric.ball w δ ∩ f '' (Metric.ball z₀ r \ {z₀}) :=
        ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hlt, z, hz, rfl⟩
      rw [havoid] at hmem
      exact hmem
    have hne_w : ∀ z ∈ Metric.ball z₀ r \ {z₀}, f z - w ≠ 0 := fun z hz =>
      norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hdist_ge z hz))
    have hsub : Metric.ball z₀ r \ {z₀} ⊆ Metric.ball z₀ R \ {z₀} :=
      Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball hr_le)
    let g : ℂ → ℂ := fun z => (f z - w)⁻¹
    have hg_diff : DifferentiableOn ℂ g (Metric.ball z₀ r \ {z₀}) :=
      ((hf.mono hsub).sub (differentiableOn_const w)).inv hne_w
    have hg_bdd : BddAbove (norm ∘ g '' (Metric.ball z₀ r \ {z₀})) := by
      refine ⟨δ⁻¹, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      simp only [Function.comp_apply, g, norm_inv]
      exact inv_anti₀ hδ_pos (hdist_ge z hz)
    let G : ℂ → ℂ := Function.update g z₀ (limUnder (𝓝[≠] z₀) g)
    have hG_diff : DifferentiableOn ℂ G (Metric.ball z₀ r) :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds z₀ hr_pos)
        hg_diff hg_bdd
    have hG_cont : ContinuousAt G z₀ :=
      (hG_diff.differentiableAt (Metric.ball_mem_nhds z₀ hr_pos)).continuousAt
    have hG_eq_g : ∀ z, z ≠ z₀ → G z = g z := fun z hne => Function.update_of_ne hne _ _
    have hg_tend : Tendsto g (𝓝[≠] z₀) (𝓝 (G z₀)) := by
      have h1 : Tendsto G (𝓝[≠] z₀) (𝓝 (G z₀)) := hG_cont.tendsto.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hG_eq_g z hz
    by_cases hGz₀ : G z₀ = 0
    · right; left
      -- `‖g z‖ → 0⁺`, so `‖f z - w‖ = ‖g z‖⁻¹ → +∞`, hence `‖f z‖ → +∞`.
      have hnorm_g_tend : Tendsto (fun z => ‖g z‖) (𝓝[≠] z₀) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa [hGz₀] using hg_tend.norm, ?_⟩
        filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds z₀ hr_pos)] with z hz
        have hz' : z ∈ Metric.ball z₀ r \ {z₀} := ⟨hz.2, hz.1⟩
        exact norm_pos_iff.mpr (inv_ne_zero (hne_w z hz'))
      have hinv_tend : Tendsto (fun z => ‖g z‖⁻¹) (𝓝[≠] z₀) atTop :=
        Filter.Tendsto.inv_tendsto_nhdsGT_zero hnorm_g_tend
      have hsub_tend : Tendsto (fun z => ‖f z - w‖) (𝓝[≠] z₀) atTop := by
        refine hinv_tend.congr' ?_
        filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds z₀ hr_pos)] with z hz
        simp [g, norm_inv]
      rw [Filter.tendsto_atTop] at hsub_tend ⊢
      intro b
      filter_upwards [hsub_tend (b + ‖w‖)] with z hz
      have htri : ‖f z - w‖ ≤ ‖f z‖ + ‖w‖ := norm_sub_le (f z) w
      linarith
    · left
      refine ⟨w + (G z₀)⁻¹, ?_⟩
      have hlim : Tendsto (fun z => w + (g z)⁻¹) (𝓝[≠] z₀) (𝓝 (w + (G z₀)⁻¹)) :=
        tendsto_const_nhds.add (hg_tend.inv₀ hGz₀)
      refine hlim.congr' ?_
      filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds z₀ hr_pos)] with z _
      simp [g]

/-- **Casorati–Weierstrass theorem**: if `f : ℂ → ℂ` is holomorphic on `Metric.ball z₀ R \ {z₀}`
(`0 < R`) and has an essential singularity at `z₀` (neither a finite limit at `z₀` nor
`‖f z‖ → +∞` as `z → z₀`), then for every `0 < r ≤ R`, the image `f '' (Metric.ball z₀ r \ {z₀})`
is dense in `ℂ`. -/
theorem casorati_weierstrass {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R \ {z₀}))
    (hnot_rem : ¬ ∃ L : ℂ, Tendsto f (𝓝[≠] z₀) (𝓝 L))
    (hnot_pole : ¬ Tendsto (fun z => ‖f z‖) (𝓝[≠] z₀) atTop) :
    ∀ r : ℝ, 0 < r → r ≤ R → Dense (f '' (Metric.ball z₀ r \ {z₀})) := by
  rcases trichotomy hR hf with hrem | hpole | hdense
  · exact absurd hrem hnot_rem
  · exact absurd hpole hnot_pole
  · exact hdense

/-- **Casorati–Weierstrass theorem (`ε`-form)**: under the hypotheses of the Casorati–Weierstrass
theorem, for every `0 < r ≤ R`, every target `w : ℂ`, and every `ε > 0`, there exists
`z ∈ Metric.ball z₀ r \ {z₀}` such that `dist (f z) w < ε`. -/
theorem casorati_weierstrass_eps {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R \ {z₀}))
    (hnot_rem : ¬ ∃ L : ℂ, Tendsto f (𝓝[≠] z₀) (𝓝 L))
    (hnot_pole : ¬ Tendsto (fun z => ‖f z‖) (𝓝[≠] z₀) atTop)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ R) (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ Metric.ball z₀ r \ {z₀}, dist (f z) w < ε := by
  have hdense := casorati_weierstrass hR hf hnot_rem hnot_pole r hr_pos hr_le
  obtain ⟨_, hdist, z, hz, rfl⟩ := Metric.dense_iff.mp hdense w ε hε
  exact ⟨z, hz, by simpa [Metric.mem_ball] using hdist⟩

/-- **Casorati–Weierstrass theorem (unbounded polynomial-growth form)**: if `f : ℂ → ℂ` is
holomorphic on `Metric.ball z₀ R \ {z₀}` (`0 < R`) and there is no `k : ℕ` and `0 < r ≤ R` such
that `(z - z₀) ^ k * f z` is bounded on `Metric.ball z₀ r \ {z₀}`, then
`Dense (f '' (Metric.ball z₀ r \ {z₀}))` for every `0 < r ≤ R`. -/
theorem casorati_weierstrass_of_unbounded_pow_mul {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R \ {z₀}))
    (hess : ∀ (k : ℕ) (r : ℝ), 0 < r → r ≤ R →
      ¬ BddAbove ((fun z => ‖(z - z₀) ^ k * f z‖) '' (Metric.ball z₀ r \ {z₀}))) :
    ∀ r : ℝ, 0 < r → r ≤ R → Dense (f '' (Metric.ball z₀ r \ {z₀})) := by
  refine casorati_weierstrass hR hf ?_ ?_
  · -- Removable singularity contradicts `hess 0`.
    rintro ⟨L, hL⟩
    have hmem : ∀ᶠ z in 𝓝[≠] z₀, ‖f z - L‖ < 1 := by
      have h1 := Metric.tendsto_nhds.mp hL 1 zero_lt_one
      filter_upwards [h1] with z hz
      rwa [dist_eq_norm] at hz
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
    obtain ⟨ρ, hρ_pos, hρ⟩ := hmem
    let r : ℝ := min ρ R
    have hr_pos : 0 < r := lt_min hρ_pos hR
    have hr_le : r ≤ R := min_le_right _ _
    apply hess 0 r hr_pos hr_le
    refine ⟨‖L‖ + 1, ?_⟩
    rintro _ ⟨z, ⟨hz_ball, hz_ne⟩, rfl⟩
    simp only [pow_zero, one_mul]
    have h1 : ‖f z - L‖ < 1 := hρ (lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) (min_le_left _ _)) hz_ne
    have h2 : ‖f z‖ ≤ ‖f z - L‖ + ‖L‖ := by
      have := norm_add_le (f z - L) L
      simpa using this
    linarith
  · -- Pole contradicts `hess k` for `k = analyticOrderNatAt (update f⁻¹ z₀ 0) z₀`.
    intro hpole
    have hge1 : ∀ᶠ z in 𝓝[≠] z₀, (1 : ℝ) ≤ ‖f z‖ := Filter.tendsto_atTop.mp hpole 1
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hge1
    obtain ⟨ρ, hρ_pos, hρ⟩ := hge1
    let r₁ : ℝ := min ρ R
    have hr₁_pos : 0 < r₁ := lt_min hρ_pos hR
    have hr₁_le : r₁ ≤ R := min_le_right _ _
    have hne : ∀ z ∈ Metric.ball z₀ r₁ \ {z₀}, f z ≠ 0 := fun z hz =>
      norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
        (hρ (lt_of_lt_of_le (Metric.mem_ball.mp hz.1) (min_le_left _ _)) hz.2))
    let g : ℂ → ℂ := fun z => (f z)⁻¹
    have hg_diff : DifferentiableOn ℂ g (Metric.ball z₀ r₁ \ {z₀}) :=
      (hf.mono (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball hr₁_le))).inv hne
    have hg_bdd : BddAbove (norm ∘ g '' (Metric.ball z₀ r₁ \ {z₀})) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      simp only [Function.comp_apply, g, norm_inv]
      exact inv_le_one_of_one_le₀
        (hρ (lt_of_lt_of_le (Metric.mem_ball.mp hz.1) (min_le_left _ _)) hz.2)
    let G : ℂ → ℂ := Function.update g z₀ (limUnder (𝓝[≠] z₀) g)
    have hG_diff : DifferentiableOn ℂ G (Metric.ball z₀ r₁) :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds z₀ hr₁_pos)
        hg_diff hg_bdd
    have hG_an : AnalyticOnNhd ℂ G (Metric.ball z₀ r₁) := hG_diff.analyticOnNhd Metric.isOpen_ball
    have hG_ne_top : analyticOrderAt G z₀ ≠ ⊤ := by
      intro htop
      rw [analyticOrderAt_eq_top] at htop
      have hzero := hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball z₀ r₁).isPreconnected (Metric.mem_ball_self hr₁_pos) htop
      let z₁ : ℂ := z₀ + ((r₁ / 2 : ℝ) : ℂ)
      have hz₁_ball : z₁ ∈ Metric.ball z₀ r₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        dsimp only [z₁]
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      have hz₁_ne : z₁ ≠ z₀ := by
        intro h
        have : ((r₁ / 2 : ℝ) : ℂ) = 0 := by simpa [z₁] using h
        have : r₁ / 2 = 0 := by exact_mod_cast this
        linarith
      have hGz₁ : G z₁ = (f z₁)⁻¹ := Function.update_of_ne hz₁_ne _ _
      have h0 : (f z₁)⁻¹ = 0 := hGz₁ ▸ hzero hz₁_ball
      exact inv_ne_zero (hne z₁ ⟨hz₁_ball, hz₁_ne⟩) h0
    obtain ⟨h, hh_an, hh_ne, hGh⟩ := (hG_an z₀ (Metric.mem_ball_self hr₁_pos)).analyticOrderAt_ne_top.mp hG_ne_top
    set k : ℕ := analyticOrderNatAt G z₀
    have hh_cont : ContinuousAt h z₀ := hh_an.continuousAt
    have hnorm_pos : 0 < ‖h z₀‖ := norm_pos_iff.mpr hh_ne
    have hnhds_h : ∀ᶠ z in 𝓝 z₀, ‖h z₀‖ / 2 < ‖h z‖ :=
      hh_cont.norm.eventually (lt_mem_nhds (half_lt_self hnorm_pos))
    have hcomb : ∀ᶠ z in 𝓝 z₀, G z = (z - z₀) ^ k * h z ∧ ‖h z₀‖ / 2 < ‖h z‖ := by
      filter_upwards [hGh, hnhds_h] with z hz1 hz2
      exact ⟨by simpa [smul_eq_mul] using hz1, hz2⟩
    rw [Metric.eventually_nhds_iff] at hcomb
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := hcomb
    let r : ℝ := min r₁ r₂
    have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
    have hr_le : r ≤ R := le_trans (min_le_left _ _) hr₁_le
    apply hess k r hr_pos hr_le
    refine ⟨(‖h z₀‖ / 2)⁻¹, ?_⟩
    rintro _ ⟨z, ⟨hz_ball, hz_ne⟩, rfl⟩
    have hz_r₁ : z ∈ Metric.ball z₀ r₁ := Metric.ball_subset_ball (min_le_left _ _) hz_ball
    have hz_r₂ : dist z z₀ < r₂ := lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) (min_le_right _ _)
    obtain ⟨hGz_eq, hh_gt⟩ := hr₂ hz_r₂
    have hGz_inv : G z = (f z)⁻¹ := Function.update_of_ne hz_ne _ _
    have hpow_mul : (z - z₀) ^ k * f z = (h z)⁻¹ := by
      have hfz_ne : f z ≠ 0 := hne z ⟨hz_r₁, hz_ne⟩
      have hhz_ne : h z ≠ 0 := norm_pos_iff.mp (lt_trans (half_pos hnorm_pos) hh_gt)
      have h1 : (f z)⁻¹ = (z - z₀) ^ k * h z := hGz_inv ▸ hGz_eq
      have h2 : ((z - z₀) ^ k * f z) * h z = 1 := by
        calc
          ((z - z₀) ^ k * f z) * h z = ((z - z₀) ^ k * h z) * f z := by ring
          _ = (f z)⁻¹ * f z := by rw [← h1]
          _ = 1 := inv_mul_cancel₀ hfz_ne
      exact eq_inv_of_mul_eq_one_left h2
    dsimp only
    rw [hpow_mul, norm_inv]
    exact inv_anti₀ (half_pos hnorm_pos) (le_of_lt hh_gt)

end CasoratiWeierstrass

end
