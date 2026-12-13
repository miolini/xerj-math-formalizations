module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bloch's Theorem

This file formalizes Bloch's theorem in complex analysis:
for any holomorphic function `f : ℂ → ℂ` on the open unit disk `Metric.ball 0 1` with
`deriv f 0 = 1`, the image `f '' Metric.ball 0 1` contains an open disk `Metric.ball w (1 / 72)`.

## Main declarations

* `BlochTheorem.bloch_theorem`: Bloch's theorem with explicit universal constant `1 / 72` for
  functions complex differentiable on `Metric.ball 0 1` with `deriv f 0 = 1`.
* `BlochTheorem.bloch_theorem_closedBall`: corollary for functions differentiable on
  `Metric.closedBall 0 1`.
-/

open Complex Metric Filter Topology

namespace BlochTheorem

public section

/-- **Bloch's theorem**: for any function `f : ℂ → ℂ` complex differentiable on `ball 0 1` with
`deriv f 0 = 1`, the image `f '' ball 0 1` contains an open disk `ball w (1 / 72)`. -/
theorem bloch_theorem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hf0 : deriv f 0 = 1) :
    ∃ w : ℂ, ball w (1 / 72 : ℝ) ⊆ f '' ball 0 1 := by
  let R : ℝ := 2 / 3
  have hR_val : R = 2 / 3 := rfl
  have hR_pos : 0 < R := by norm_num [R]
  have hR_lt : R < 1 := by norm_num [R]
  have hf_anal : AnalyticOnNhd ℂ f (ball 0 1) := hf.analyticOnNhd isOpen_ball
  have hderiv_diff : DifferentiableOn ℂ (deriv f) (ball 0 1) := hf_anal.deriv.differentiableOn
  have hderiv_cont : ContinuousOn (deriv f) (closedBall 0 R) :=
    hderiv_diff.continuousOn.mono (closedBall_subset_ball hR_lt)
  let φ : ℂ → ℝ := fun z => (R - ‖z‖) * ‖deriv f z‖
  have hφ_cont : ContinuousOn φ (closedBall 0 R) :=
    (continuousOn_const.sub continuous_norm.continuousOn).mul
      (continuous_norm.comp_continuousOn hderiv_cont)
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR_pos.le
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn ⟨0, h0_mem⟩ hφ_cont
  have hφ_0 : φ 0 = R := by simp [φ, hf0]
  have hφ_ge : R ≤ φ z₀ := hφ_0 ▸ hz₀_max h0_mem
  have h_sub_pos : 0 < R - ‖z₀‖ := by
    by_contra hle
    push Not at hle
    have hφ_le : φ z₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (norm_nonneg _)
    linarith
  have h_deriv_pos : 0 < ‖deriv f z₀‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖deriv f z₀‖ = 0 := le_antisymm hle (norm_nonneg _)
    have hφ0 : φ z₀ = 0 := by simp [φ, h0]
    linarith
  let ρ : ℝ := (R - ‖z₀‖) / 2
  have hρ_def : ρ = (R - ‖z₀‖) / 2 := rfl
  have h2ρ : 2 * ρ = R - ‖z₀‖ := by rw [hρ_def]; ring
  have hρ_pos : 0 < ρ := half_pos h_sub_pos
  have h_ball_sub : ball z₀ ρ ⊆ ball 0 1 := by
    intro z hz
    rw [mem_ball, dist_eq_norm, sub_zero]
    rw [mem_ball, dist_eq_norm] at hz
    have : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_le_norm_sub_add z z₀
    linarith [h2ρ]
  have h_closed_sub : closedBall z₀ ρ ⊆ closedBall 0 R := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, sub_zero]
    rw [mem_closedBall, dist_eq_norm] at hz
    calc
      ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_le_norm_sub_add z z₀
      _ ≤ ρ + ‖z₀‖ := add_le_add_left hz _
      _ ≤ R := by linarith [h2ρ, h_sub_pos]
  have h_deriv_bound : ∀ z ∈ ball z₀ ρ, ‖deriv f z‖ ≤ 2 * ‖deriv f z₀‖ := by
    intro z hz
    have hz_closed : z ∈ closedBall 0 R := h_closed_sub (ball_subset_closedBall hz)
    have hφ_le : φ z ≤ φ z₀ := hz₀_max hz_closed
    rw [mem_ball, dist_eq_norm] at hz
    have hz_norm : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_le_norm_sub_add z z₀
    have h_R_sub : ρ ≤ R - ‖z‖ := by
      have : ‖z‖ ≤ ρ + ‖z₀‖ := le_trans hz_norm (add_le_add_left hz.le _)
      linarith [h2ρ]
    have h_mul : ρ * ‖deriv f z‖ ≤ (R - ‖z‖) * ‖deriv f z‖ :=
      mul_le_mul_of_nonneg_right h_R_sub (norm_nonneg _)
    have h_phi_z0 : φ z₀ = 2 * ρ * ‖deriv f z₀‖ := by
      simp only [φ, ρ]
      ring
    nlinarith
  have h_schwarz : ∀ z ∈ ball z₀ ρ,
      ‖deriv f z - deriv f z₀‖ ≤ 3 * ‖deriv f z₀‖ / ρ * ‖z - z₀‖ := by
    intro z hz
    have h_maps : Set.MapsTo (deriv f) (ball z₀ ρ) (closedBall (deriv f z₀) (3 * ‖deriv f z₀‖)) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      calc
        ‖deriv f w - deriv f z₀‖ ≤ ‖deriv f w‖ + ‖deriv f z₀‖ := norm_sub_le _ _
        _ ≤ 2 * ‖deriv f z₀‖ + ‖deriv f z₀‖ := by linarith [h_deriv_bound w hw]
        _ = 3 * ‖deriv f z₀‖ := by ring
    have h_dist := Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (hderiv_diff.mono h_ball_sub) h_maps hz
    simpa [dist_eq_norm] using h_dist
  let r : ℝ := ρ / 6
  have hr_def : r = ρ / 6 := rfl
  have hr_pos : 0 < r := by positivity
  have hr_lt_ρ : r < ρ := by linarith
  have h_closed_r_sub : closedBall z₀ r ⊆ ball z₀ ρ := closedBall_subset_ball hr_lt_ρ
  have h_closed_r_ball1 : closedBall z₀ r ⊆ ball 0 1 := h_closed_r_sub.trans h_ball_sub
  let g : ℂ → ℂ := fun z => f z - f z₀ - deriv f z₀ * (z - z₀)
  have hg_deriv : ∀ z ∈ closedBall z₀ r, ‖deriv g z‖ ≤ (1 / 2 : ℝ) * ‖deriv f z₀‖ := by
    intro z hz
    have hz_ball1 : z ∈ ball 0 1 := h_closed_r_ball1 hz
    have hf_at : DifferentiableAt ℂ f z := hf.differentiableAt (isOpen_ball.mem_nhds hz_ball1)
    have hg_at : HasDerivAt g (deriv f z - deriv f z₀) z := by
      have h1 : HasDerivAt (fun w => f w - f z₀) (deriv f z) z := hf_at.hasDerivAt.sub_const _
      have h2 : HasDerivAt (fun w => deriv f z₀ * (w - z₀)) (deriv f z₀ * 1) z :=
        ((hasDerivAt_id z).sub_const z₀).const_mul (deriv f z₀)
      simpa [g] using h1.fun_sub h2
    rw [hg_at.deriv]
    have hs := h_schwarz z (h_closed_r_sub hz)
    rw [mem_closedBall, dist_eq_norm] at hz
    calc
      ‖deriv f z - deriv f z₀‖ ≤ 3 * ‖deriv f z₀‖ / ρ * ‖z - z₀‖ := hs
      _ ≤ 3 * ‖deriv f z₀‖ / ρ * r := by gcongr
      _ = (1 / 2 : ℝ) * ‖deriv f z₀‖ := by
          simp only [r]
          field_simp [hρ_pos.ne']
          ring
  have hg_bound : ∀ z ∈ sphere z₀ r, ‖g z‖ ≤ (1 / 2 : ℝ) * ‖deriv f z₀‖ * r := by
    intro z hz
    have hz_cb : z ∈ closedBall z₀ r := sphere_subset_closedBall hz
    have hz0_cb : z₀ ∈ closedBall z₀ r := mem_closedBall_self hr_pos.le
    have hg_at_all : ∀ x ∈ closedBall z₀ r, DifferentiableAt ℂ g x := fun x hx => by
      have hf_at := hf.differentiableAt (isOpen_ball.mem_nhds (h_closed_r_ball1 hx))
      exact (hf_at.sub_const _).fun_sub ((differentiableAt_id.sub_const _).const_mul _)
    have h_mvt := (convex_closedBall z₀ r).norm_image_sub_le_of_norm_deriv_le
      hg_at_all hg_deriv hz0_cb hz_cb
    have hg0 : g z₀ = 0 := by simp [g]
    rw [hg0, sub_zero] at h_mvt
    have hzr : ‖z - z₀‖ = r := by simpa [mem_sphere_iff_norm] using hz
    rw [hzr] at h_mvt
    exact h_mvt
  have h_lower : ∀ z ∈ sphere z₀ r, (1 / 36 : ℝ) ≤ ‖f z - f z₀‖ := by
    intro z hz
    have hzr : ‖z - z₀‖ = r := by simpa [mem_sphere_iff_norm] using hz
    have h_alg : f z - f z₀ = deriv f z₀ * (z - z₀) + g z := by simp [g]
    have h_tri : ‖deriv f z₀ * (z - z₀)‖ - ‖g z‖ ≤ ‖f z - f z₀‖ := by
      rw [h_alg]
      have := norm_add_le (deriv f z₀ * (z - z₀) + g z) (-g z)
      simpa using this
    have h_prod : ‖deriv f z₀ * (z - z₀)‖ = ‖deriv f z₀‖ * r := by
      rw [norm_mul, hzr]
    have h_gb := hg_bound z hz
    have h_ge : (1 / 2 : ℝ) * ‖deriv f z₀‖ * r ≤ ‖f z - f z₀‖ := by linarith
    have h_const : (1 / 36 : ℝ) ≤ (1 / 2 : ℝ) * ‖deriv f z₀‖ * r := by
      have h_eq : (1 / 2 : ℝ) * ‖deriv f z₀‖ * r = (1 / 24 : ℝ) * φ z₀ := by
        simp only [r, ρ, φ]
        ring
      rw [h_eq]
      have hR_val' : (2 / 3 : ℝ) ≤ φ z₀ := hR_val ▸ hφ_ge
      linarith
    exact le_trans h_const h_ge
  have h_diff_cont : DiffContOnCl ℂ f (ball z₀ r) :=
    (hf.mono (closure_ball_subset_closedBall.trans h_closed_r_ball1)).diffContOnCl
  have h_nonconst : ∃ᶠ z in 𝓝 z₀, f z ≠ f z₀ := by
    have hf_at : DifferentiableAt ℂ f z₀ :=
      hf.differentiableAt (isOpen_ball.mem_nhds (h_closed_r_ball1 (mem_closedBall_self hr_pos.le)))
    have h_not_ev : ¬ ∀ᶠ z in 𝓝 z₀, f z = f z₀ := by
      intro h_ev
      have h_deriv0 : deriv f z₀ = 0 := by
        have h_const : HasDerivAt (fun _ => f z₀) 0 z₀ := hasDerivAt_const z₀ (f z₀)
        exact (h_const.congr_of_eventuallyEq h_ev).deriv
      rw [h_deriv0, norm_zero] at h_deriv_pos
      exact lt_irrefl 0 h_deriv_pos
    intro h_ev
    apply h_not_ev
    filter_upwards [h_ev] with z hz
    exact not_not.mp hz
  have h_sub_img := h_diff_cont.ball_subset_image_closedBall hr_pos h_lower h_nonconst
  refine ⟨f z₀, ?_⟩
  have h_rad : (1 / 72 : ℝ) = (1 / 36 : ℝ) / 2 := by norm_num
  rw [h_rad]
  exact h_sub_img.trans (Set.image_mono h_closed_r_ball1)

/-- Corollary of `bloch_theorem` for functions differentiable on `closedBall 0 1`. -/
theorem bloch_theorem_closedBall {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 1)) (hf0 : deriv f 0 = 1) :
    ∃ w : ℂ, ball w (1 / 72 : ℝ) ⊆ f '' ball 0 1 :=
  bloch_theorem (hf.mono ball_subset_closedBall) hf0

end

end BlochTheorem
