module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

/-!
# Earnshaw's Theorem

This file formalizes **Earnshaw's theorem** (Q1064471) for harmonic functions and
electrostatic potentials on `Fin n → ℝ`:

1. **Second-derivative / Hessian form**: if `φ : (Fin n → ℝ) → ℝ` has second directional
   derivatives `d2 i` along the coordinate axes at `x₀` with `∑ i, d2 i = 0` (Laplacian
   `Δφ(x₀) = 0`), then `φ` cannot have a nondegenerate local minimum (`∀ i, 0 < d2 i`) or
   nondegenerate local maximum (`∀ i, d2 i < 0`), and at any local extremum all `d2 i = 0`.
2. **Mean-value / strong maximum principle form**: if `φ : (Fin n → ℝ) → ℝ` (`n ≥ 1`)
   is continuous on `closedBall x₀ r` (`0 < r`) and satisfies the ball mean-value property
   `∫ y in closedBall x₀ r, φ y = (volume (closedBall x₀ r)).toReal * φ x₀`, then any local
   minimum or local maximum on `closedBall x₀ r` forces `φ` to be constant on `ball x₀ r`
   (and `closedBall x₀ r`); hence `φ` has **no strict local minimum** and **no strict local
   maximum** at `x₀`.
-/

namespace Earnshaw

open MeasureTheory

/-- **Earnshaw's theorem (second-derivative / Hessian form)**: if `φ : (Fin n → ℝ) → ℝ` has
second partial derivatives `d2 i` along the coordinate axes at `x₀` satisfying Laplace's
equation `∑ i, d2 i = 0`, then:
- `d2` cannot be strictly positive (`¬ ∀ i, 0 < d2 i`, when `0 < n`),
- `d2` cannot be strictly negative (`¬ ∀ i, d2 i < 0`, when `0 < n`),
- if `∀ i, 0 ≤ d2 i` (necessary condition for a local minimum), then `∀ i, d2 i = 0`,
- if `∀ i, d2 i ≤ 0` (necessary condition for a local maximum), then `∀ i, d2 i = 0`. -/
public theorem earnshaw_hessian {n : ℕ} (hn : 0 < n) (d2 : Fin n → ℝ)
    (hlap : ∑ i : Fin n, d2 i = 0) :
    (¬ ∀ i : Fin n, 0 < d2 i) ∧
    (¬ ∀ i : Fin n, d2 i < 0) ∧
    ((∀ i : Fin n, 0 ≤ d2 i) → ∀ i : Fin n, d2 i = 0) ∧
    ((∀ i : Fin n, d2 i ≤ 0) → ∀ i : Fin n, d2 i = 0) := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hpos
    have hsum : 0 < ∑ i : Fin n, d2 i :=
      Finset.sum_pos (fun i _ => hpos i) ⟨i₀, Finset.mem_univ i₀⟩
    linarith
  · intro hneg
    have hsum : ∑ i : Fin n, d2 i < 0 := by
      have : 0 < ∑ i : Fin n, (-d2 i) :=
        Finset.sum_pos (fun i _ => neg_pos.mpr (hneg i)) ⟨i₀, Finset.mem_univ i₀⟩
      simp only [Finset.sum_neg_distrib] at this
      linarith
    linarith
  · intro hnonneg i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hlap i (Finset.mem_univ i)
  · intro hnonpos i
    have hsum_neg : ∑ j : Fin n, (-d2 j) = 0 := by
      simp only [Finset.sum_neg_distrib, hlap, neg_zero]
    have hneg_zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => neg_nonneg.mpr (hnonpos j))).mp hsum_neg i (Finset.mem_univ i)
    linarith

/-- If a continuous function `g : (Fin n → ℝ) → ℝ` is nonnegative on `closedBall x₀ r` and
its integral over `closedBall x₀ r` is `0`, then `g` vanishes identically on `ball x₀ r`. -/
private lemma eq_zero_on_ball_of_nonneg_integral_zero {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ} {r : ℝ} (_hr : 0 < r)
    (hg_cont : ContinuousOn g (Metric.closedBall x₀ r))
    (hg_nonneg : ∀ y ∈ Metric.closedBall x₀ r, 0 ≤ g y)
    (hg_int : ∫ y in Metric.closedBall x₀ r, g y = 0) :
    ∀ y ∈ Metric.ball x₀ r, g y = 0 := by
  have hmeas_ball : MeasurableSet (Metric.closedBall x₀ r) := measurableSet_closedBall
  have hg_int_on : IntegrableOn g (Metric.closedBall x₀ r) volume :=
    hg_cont.integrableOn_compact (isCompact_closedBall x₀ r)
  have hae : ∀ᵐ y ∂(volume.restrict (Metric.closedBall x₀ r)), g y = 0 := by
    have hle : (volume.restrict (Metric.closedBall x₀ r)) ≤ volume := Measure.restrict_le_self
    have hae_nonneg : 0 ≤ᵐ[volume.restrict (Metric.closedBall x₀ r)] g :=
      ae_restrict_of_forall_mem hmeas_ball hg_nonneg
    exact (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hg_int_on).mp hg_int
  intro y hy
  by_contra hy_ne
  have hy_pos : 0 < g y := lt_of_le_of_ne (hg_nonneg y (Metric.ball_subset_closedBall hy)) (Ne.symm hy_ne)
  have hg_cont_at : ContinuousAt g y := by
    have hnhds : Metric.closedBall x₀ r ∈ nhds y :=
      Filter.mem_of_superset (Metric.ball_mem_nhds y (sub_pos.mpr (Metric.mem_ball.mp hy)))
        fun z hz => by
          rw [Metric.mem_closedBall]
          have h1 : dist z y < r - dist y x₀ := Metric.mem_ball.mp hz
          linarith [dist_triangle z y x₀]
    exact hg_cont.continuousAt hnhds
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont_at (g y / 2) (by linarith)
  let ρ := min δ (r - dist y x₀)
  have hρ_pos : 0 < ρ := lt_min hδ_pos (sub_pos.mpr (Metric.mem_ball.mp hy))
  have hsub_closed : Metric.ball y ρ ⊆ Metric.closedBall x₀ r := by
    intro z hz
    rw [Metric.mem_closedBall]
    have hzy : dist z y < ρ := Metric.mem_ball.mp hz
    have hρ2 : ρ ≤ r - dist y x₀ := min_le_right _ _
    linarith [dist_triangle z y x₀]
  have hpos_on : ∀ z ∈ Metric.ball y ρ, 0 < g z := by
    intro z hz
    have hzy : dist z y < δ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)
    have hdist : dist (g z) (g y) < g y / 2 := hδ hzy
    rw [Real.dist_eq] at hdist
    linarith [neg_lt_of_abs_lt hdist]
  have hvol_pos : 0 < volume.restrict (Metric.closedBall x₀ r) (Metric.ball y ρ) := by
    rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hsub_closed]
    exact Metric.measure_ball_pos volume y hρ_pos
  have hzero_ae : ∀ᵐ z ∂(volume.restrict (Metric.closedBall x₀ r)), z ∈ Metric.ball y ρ → g z = 0 :=
    hae.mono fun z hz _ => hz
  have hnot_empty : (Metric.ball y ρ ∩ {z | g z = 0}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub_null : Metric.ball y ρ ⊆ {z | g z ≠ 0} := by
      intro z hz hgz
      exact Set.notMem_empty z (hempty ▸ ⟨hz, hgz⟩)
    have hnull : volume.restrict (Metric.closedBall x₀ r) (Metric.ball y ρ) = 0 :=
      measure_mono_null hsub_null (ae_iff.mp hae)
    exact (ne_of_gt hvol_pos) hnull
  rcases hnot_empty with ⟨z, hz_ball, hz_zero⟩
  have hz0 : g z = 0 := hz_zero
  linarith [hpos_on z hz_ball]

/-- **Earnshaw's theorem (mean-value maximum principle)**: if `φ : (Fin n → ℝ) → ℝ` (`n ≥ 1`)
is continuous on `closedBall x₀ r` (`0 < r`) and satisfies the ball mean-value property
`∫ y in closedBall x₀ r, φ y = (volume (closedBall x₀ r)).toReal * φ x₀`, then:
- if `x₀` is a local minimum on `closedBall x₀ r`, then `φ` is constant on `ball x₀ r`
  (and hence `x₀` is NOT a strict local minimum);
- if `x₀` is a local maximum on `closedBall x₀ r`, then `φ` is constant on `ball x₀ r`
  (and hence `x₀` is NOT a strict local maximum). -/
public theorem earnshaw_mean_value {n : ℕ} (hn : 0 < n)
    (φ : (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn φ (Metric.closedBall x₀ r))
    (hmvp : ∫ y in Metric.closedBall x₀ r, φ y =
      (volume (Metric.closedBall x₀ r)).toReal * φ x₀) :
    ((∀ y ∈ Metric.closedBall x₀ r, φ x₀ ≤ φ y) →
      (∀ y ∈ Metric.ball x₀ r, φ y = φ x₀) ∧
      ¬ (∀ y ∈ Metric.closedBall x₀ r, y ≠ x₀ → φ x₀ < φ y)) ∧
    ((∀ y ∈ Metric.closedBall x₀ r, φ y ≤ φ x₀) →
      (∀ y ∈ Metric.ball x₀ r, φ y = φ x₀) ∧
      ¬ (∀ y ∈ Metric.closedBall x₀ r, y ≠ x₀ → φ y < φ x₀)) := by
  let e₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ (r / 2)
  have he₀_norm : ‖e₀‖ = r / 2 := by
    simp only [e₀, Pi.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
  have hy_mem : x₀ + e₀ ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, he₀_norm]
    linarith
  have hy_ne : x₀ + e₀ ≠ x₀ := by
    intro h
    have : e₀ = 0 := by simpa using h
    have : ‖e₀‖ = 0 := by rw [this, norm_zero]
    linarith [he₀_norm]
  have hconst_int : ∫ _ in Metric.closedBall x₀ r, φ x₀ =
      (volume (Metric.closedBall x₀ r)).toReal * φ x₀ := by
    simp [Measure.real_def, smul_eq_mul]
  have hφ_int : IntegrableOn φ (Metric.closedBall x₀ r) volume :=
    hcont.integrableOn_compact (isCompact_closedBall x₀ r)
  have hc_int : IntegrableOn (fun _ => φ x₀) (Metric.closedBall x₀ r) volume :=
    integrableOn_const (hs := measure_closedBall_lt_top.ne)
  refine ⟨?_, ?_⟩
  · intro hmin
    have hg_int : ∫ y in Metric.closedBall x₀ r, (φ y - φ x₀) = 0 := by
      rw [integral_sub hφ_int hc_int, hmvp, hconst_int, sub_self]
    have hball_eq : ∀ y ∈ Metric.ball x₀ r, φ y = φ x₀ := by
      intro y hy
      have hz : φ y - φ x₀ = 0 := eq_zero_on_ball_of_nonneg_integral_zero hr
        (hcont.sub continuousOn_const)
        (fun z hz => sub_nonneg.mpr (hmin z hz)) hg_int y hy
      linarith
    refine ⟨hball_eq, fun hstrict => ?_⟩
    have hlt := hstrict (x₀ + e₀) (Metric.ball_subset_closedBall hy_mem) hy_ne
    have heq := hball_eq (x₀ + e₀) hy_mem
    linarith
  · intro hmax
    have hg_int : ∫ y in Metric.closedBall x₀ r, (φ x₀ - φ y) = 0 := by
      rw [integral_sub hc_int hφ_int, hconst_int, hmvp, sub_self]
    have hball_eq : ∀ y ∈ Metric.ball x₀ r, φ y = φ x₀ := by
      intro y hy
      have hz : φ x₀ - φ y = 0 := eq_zero_on_ball_of_nonneg_integral_zero hr
        (continuousOn_const.sub hcont)
        (fun z hz => sub_nonneg.mpr (hmax z hz)) hg_int y hy
      linarith
    refine ⟨hball_eq, fun hstrict => ?_⟩
    have hlt := hstrict (x₀ + e₀) (Metric.ball_subset_closedBall hy_mem) hy_ne
    have heq := hball_eq (x₀ + e₀) hy_mem
    linarith

end Earnshaw
