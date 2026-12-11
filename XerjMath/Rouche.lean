module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rouché's theorem

This file proves Rouché's theorem (`Q1191862` in the Xerj Math observatory / Mathlib 1000+ list)
together with the Argument Principle on closed disks in `ℂ`:

* `Rouche.argument_principle_closedBall`: for a function `f` holomorphic on an open neighborhood
  of `Metric.closedBall c r` (`0 < r`) and non-vanishing on `Metric.sphere c r`, the zero set
  `{z ∈ Metric.ball c r | f z = 0}` is finite and
  `∮ z in C(c, r), deriv f z / f z = (2 * π * I) * ∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt f z`.
* `Rouche.rouche_integral_symmetric` and `Rouche.rouche_integral`: logarithmic-derivative
  circle integral equality under the symmetric Estermann condition `‖f z - g z‖ < ‖f z‖ + ‖g z‖`
  and the classical condition `‖g z‖ < ‖f z‖`.
* `Rouche.rouche_symmetric` and `Rouche.rouche`: equality of sums of zero multiplicities in
  `Metric.ball c r`.
* `Rouche.rouche_exists_zero_iff`: `(∃ z ∈ Metric.ball c r, f z = 0) ↔ (∃ z ∈ Metric.ball c r, f z + g z = 0)`.
-/

open Filter Topology Metric Complex

namespace Rouche

/-- If `closedBall c r ⊆ U` with `U` open, there exists `R > r` such that `closedBall c R ⊆ U`. -/
private lemma exists_closedBall_subset_of_isOpen {U : Set ℂ} (hU : IsOpen U) {c : ℂ} {r : ℝ}
    (hsub : Metric.closedBall c r ⊆ U) :
    ∃ R : ℝ, r < R ∧ Metric.closedBall c R ⊆ U := by
  classical
  have hcov : ∀ z ∈ Metric.closedBall c r, ∃ δ : ℝ, 0 < δ ∧ Metric.ball z (2 * δ) ⊆ U := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z (hsub hz)
    refine ⟨ε / 2, half_pos hε, ?_⟩
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hball
  choose δ hδ_pos hδ_sub using hcov
  have hcover : Metric.closedBall c r ⊆
      ⋃ z ∈ Metric.closedBall c r, Metric.ball z (if hz : z ∈ Metric.closedBall c r then δ z hz else 1) := by
    intro z hz
    refine Set.mem_iUnion₂.mpr ⟨z, hz, ?_⟩
    simp only [hz, ↓reduceDIte]
    exact Metric.mem_ball_self (hδ_pos z hz)
  obtain ⟨S, hS_sub, hS_fin, hS_cover⟩ := (isCompact_closedBall c r).elim_finite_subcover_image
    (fun z _ => Metric.isOpen_ball) hcover
  by_cases hSne : S.Nonempty
  · have hfin_ne : hS_fin.toFinset.Nonempty := by
      obtain ⟨z, hz⟩ := hSne
      exact ⟨z, hS_fin.mem_toFinset.mpr hz⟩
    let η : ℝ := hS_fin.toFinset.inf' hfin_ne
      (fun z => if hz : z ∈ Metric.closedBall c r then δ z hz else 1)
    have hη_pos : 0 < η := by
      rw [Finset.lt_inf'_iff]
      intro z hz
      have hz' : z ∈ Metric.closedBall c r := hS_sub (hS_fin.mem_toFinset.mp hz)
      simp only [hz', ↓reduceDIte]
      exact hδ_pos z hz'
    refine ⟨r + η / 2, by linarith, fun w hw => ?_⟩
    by_cases hwr : w ∈ Metric.closedBall c r
    · exact hsub hwr
    · -- Project `w` onto `closedBall c r` along the ray from `c` to `w`.
      rw [Metric.mem_closedBall] at hw hwr
      push Not at hwr
      have hr_nonneg : 0 ≤ r := by
        obtain ⟨z₀, hz₀⟩ := hSne
        have := hS_sub hz₀
        rw [Metric.mem_closedBall] at this
        exact le_trans dist_nonneg this
      have hw_pos : 0 < dist w c := by linarith
      let t : ℝ := r / dist w c
      have ht_nonneg : 0 ≤ t := div_nonneg hr_nonneg (le_of_lt hw_pos)
      have ht_le1 : t ≤ 1 := (div_le_one hw_pos).mpr (le_of_lt hwr)
      let w' : ℂ := c + (t : ℂ) * (w - c)
      have hw'_mem : w' ∈ Metric.closedBall c r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub' : w' - c = (t : ℂ) * (w - c) := by dsimp only [w']; ring
        rw [hsub', norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nonneg]
        dsimp only [t]
        rw [← dist_eq_norm, div_mul_cancel₀ _ (ne_of_gt hw_pos)]
      have hw'_dist : dist w w' ≤ η / 2 := by
        rw [dist_eq_norm]
        have hsub' : w - w' = ((1 - t : ℝ) : ℂ) * (w - c) := by
          dsimp only [w']; push_cast; ring
        rw [hsub', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
        have h1 : (1 - t) * dist w c = dist w c - r := by
          dsimp only [t]
          field_simp [ne_of_gt hw_pos]
        linarith
      obtain ⟨z, hzS, hw'z⟩ := Set.mem_iUnion₂.mp (hS_cover hw'_mem)
      have hzcl : z ∈ Metric.closedBall c r := hS_sub hzS
      simp only [hzcl, ↓reduceDIte, Metric.mem_ball] at hw'z
      have hη_le : η ≤ δ z hzcl := by
        have hle : η ≤ (if hx : z ∈ Metric.closedBall c r then δ z hx else 1) :=
          Finset.inf'_le (fun x => if hx : x ∈ Metric.closedBall c r then δ x hx else 1)
            (hS_fin.mem_toFinset.mpr hzS)
        simp only [hzcl, ↓reduceDIte] at hle
        exact hle
      apply hδ_sub z hzcl
      rw [Metric.mem_ball]
      linarith [dist_triangle w w' z]
  · -- `S = ∅` means `closedBall c r = ∅`, so `r < 0`.
    rw [Set.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    have hempty : Metric.closedBall c r = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      have := hS_cover hz
      simp at this
    have hr_neg : r < 0 := by
      by_contra h
      push Not at h
      have : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self h
      rw [hempty] at this
      exact this
    refine ⟨r / 2, by linarith, fun w hw => ?_⟩
    rw [Metric.mem_closedBall] at hw
    linarith [dist_nonneg (x := w) (y := c)]

/-- An analytic function on `ball c R` (`0 < r < R`) that never vanishes on `sphere c r` has
finite analytic order at every point of `ball c R` and only finitely many zeros in `closedBall c r`. -/
private lemma analyticOrderAt_ne_top_and_finite_zeros {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hf_ne : ∀ z ∈ Metric.sphere c r, f z ≠ 0) :
    (∀ z ∈ Metric.ball c R, analyticOrderAt f z ≠ ⊤) ∧
      {z ∈ Metric.closedBall c r | f z = 0}.Finite := by
  classical
  have hpoint_ne : c + (r : ℂ) ∈ Metric.sphere c r := by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hr)]
  have hpoint_ball : c + (r : ℂ) ∈ Metric.ball c R := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hr)]
    exact hrR
  have hne_top : ∀ z ∈ Metric.ball c R, analyticOrderAt f z ≠ ⊤ := by
    intro z hz htop
    rw [analyticOrderAt_eq_top] at htop
    have hzero := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball c R).isPreconnected hz htop
    exact hf_ne _ hpoint_ne (hzero hpoint_ball)
  refine ⟨hne_top, ?_⟩
  -- Every point `z ∈ closedBall c r` has an open neighborhood containing no other zeros of `f`.
  have hisol : ∀ z ∈ Metric.closedBall c r,
      ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ ∀ w ∈ V, w ≠ z → f w ≠ 0 := by
    intro z hz
    have hzR : z ∈ Metric.ball c R := Metric.closedBall_subset_ball hrR hz
    have hf_ev : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
      rcases (hf z hzR).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
      · exact absurd (analyticOrderAt_eq_top.mpr h0) (hne_top z hzR)
      · exact hne
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hf_ev
    obtain ⟨ε, hε, hball⟩ := hf_ev
    exact ⟨Metric.ball z ε, Metric.isOpen_ball, Metric.mem_ball_self hε,
      fun w hw hne => hball hw hne⟩
  choose V hV_open hV_mem hV_ne using hisol
  have hcover : Metric.closedBall c r ⊆
      ⋃ z ∈ Metric.closedBall c r, (if hz : z ∈ Metric.closedBall c r then V z hz else ∅) := by
    intro z hz
    refine Set.mem_iUnion₂.mpr ⟨z, hz, ?_⟩
    simp only [hz, ↓reduceDIte]
    exact hV_mem z hz
  obtain ⟨S, hS_sub, hS_fin, hS_cover⟩ := (isCompact_closedBall c r).elim_finite_subcover_image
    (fun z hz => by simp only [hz, ↓reduceDIte]; exact hV_open z hz) hcover
  refine hS_fin.subset fun w ⟨hw_cl, hw_zero⟩ => ?_
  obtain ⟨z, hzS, hwV⟩ := Set.mem_iUnion₂.mp (hS_cover hw_cl)
  have hzcl : z ∈ Metric.closedBall c r := hS_sub hzS
  simp only [hzcl, ↓reduceDIte] at hwV
  by_contra hnot
  have hne : w ≠ z := fun h => hnot (h ▸ hzS)
  exact hV_ne z hzcl w hwV hne hw_zero

/-- Factoring out a single zero `z₀ ∈ ball c R` of multiplicity `k = analyticOrderNatAt f z₀`
from an analytic function `f` on `ball c R`. -/
private lemma factor_single_zero {c : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball c R)) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball c R)
    (hne_top : analyticOrderAt f z₀ ≠ ⊤) :
    ∃ f₁ : ℂ → ℂ, AnalyticOnNhd ℂ f₁ (Metric.ball c R) ∧ f₁ z₀ ≠ 0 ∧
      (∀ w ∈ Metric.ball c R, f w = (w - z₀) ^ analyticOrderNatAt f z₀ * f₁ w) ∧
      (∀ w ∈ Metric.ball c R, w ≠ z₀ → analyticOrderNatAt f₁ w = analyticOrderNatAt f w) := by
  classical
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := (hf z₀ hz₀).analyticOrderAt_ne_top.mp hne_top
  set k : ℕ := analyticOrderNatAt f z₀
  let f₁ : ℂ → ℂ := fun w => if w = z₀ then g z₀ else f w / (w - z₀) ^ k
  have hf₁_eq_g : f₁ =ᶠ[𝓝 z₀] g := by
    filter_upwards [hfg] with w hw
    by_cases h : w = z₀
    · subst h; simp [f₁]
    · simp only [f₁, h, ↓reduceIte]
      have hne : (w - z₀) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr h)
      have hw' : f w = (w - z₀) ^ k * g w := by simpa [smul_eq_mul] using hw
      rw [hw', mul_div_cancel_left₀ _ hne]
  have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.ball c R) := by
    intro w hw
    by_cases h : w = z₀
    · subst h
      exact hg_an.congr hf₁_eq_g.symm
    · have hne : w - z₀ ≠ 0 := sub_ne_zero.mpr h
      have hpow_an : AnalyticAt ℂ (fun x => (x - z₀) ^ k) w :=
        ((analyticAt_id.sub analyticAt_const).pow k)
      have hdiv_an : AnalyticAt ℂ (fun x => f x / (x - z₀) ^ k) w :=
        (hf w hw).div hpow_an (pow_ne_zero k hne)
      refine hdiv_an.congr ?_
      filter_upwards [isOpen_ne.mem_nhds h] with x hx
      simp [f₁, hx]
  have hf₁_z₀ : f₁ z₀ ≠ 0 := by simpa [f₁] using hg_ne
  have hf_eq : ∀ w ∈ Metric.ball c R, f w = (w - z₀) ^ k * f₁ w := by
    intro w _
    by_cases h : w = z₀
    · rw [h]
      have h0 : f z₀ = (z₀ - z₀) ^ k * g z₀ := by simpa [smul_eq_mul] using hfg.self_of_nhds
      simpa [f₁] using h0
    · simp only [f₁, h, ↓reduceIte]
      have hne : (w - z₀) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr h)
      exact (mul_div_cancel₀ (f w) hne).symm
  have hord_eq : ∀ w ∈ Metric.ball c R, w ≠ z₀ →
      analyticOrderNatAt f₁ w = analyticOrderNatAt f w := by
    intro w hw hne
    have hpow_an : AnalyticAt ℂ (fun x => (x - z₀) ^ k) w :=
      ((analyticAt_id.sub analyticAt_const).pow k)
    have hpow_ne : (w - z₀) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hne)
    have hpow_ord : analyticOrderAt (fun x => (x - z₀) ^ k) w = 0 :=
      hpow_an.analyticOrderAt_eq_zero.mpr hpow_ne
    have hf_ev : f =ᶠ[𝓝 w] fun x => (x - z₀) ^ k * f₁ x := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with x hx
      exact hf_eq x hx
    have hord : analyticOrderAt f w = analyticOrderAt f₁ w := by
      rw [analyticOrderAt_congr hf_ev]
      change analyticOrderAt ((fun x => (x - z₀) ^ k) * f₁) w = analyticOrderAt f₁ w
      rw [analyticOrderAt_mul hpow_an (hf₁_an w hw), hpow_ord, zero_add]
    simp [analyticOrderNatAt, hord]
  exact ⟨f₁, hf₁_an, hf₁_z₀, hf_eq, hord_eq⟩

/-- Core induction for the Argument Principle on `ball c R` (`0 < r < R`):
if `f` is analytic on `ball c R`, non-vanishing on `sphere c r`, and has `n` distinct zeros in
`closedBall c r`, then `∮ z in C(c, r), deriv f z / f z = (2 * π * I) * ∑ z ∈ Z, analyticOrderNatAt f z`. -/
private lemma argument_principle_aux {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∀ (n : ℕ) (f : ℂ → ℂ), AnalyticOnNhd ℂ f (Metric.ball c R) →
      (∀ z ∈ Metric.sphere c r, f z ≠ 0) →
      ∀ (Z : Finset ℂ), (∀ z, z ∈ Z ↔ z ∈ Metric.closedBall c r ∧ f z = 0) →
        Z.card = n →
        (∮ z in C(c, r), deriv f z / f z) =
          (2 * Real.pi * Complex.I) * (∑ z ∈ Z, (analyticOrderNatAt f z : ℂ)) := by
  intro n
  induction n with
  | zero =>
    intro f hf hf_ne Z hZ hcard
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty, mul_zero]
    have hno_zero : ∀ z ∈ Metric.closedBall c r, f z ≠ 0 := by
      intro z hz hfz
      have : z ∈ Z := (hZ z).mpr ⟨hz, hfz⟩
      rw [Finset.card_eq_zero.mp hcard] at this
      exact Finset.notMem_empty z this
    have hdiff_cl : ∀ z ∈ Metric.closedBall c r,
        DifferentiableAt ℂ (fun w => deriv f w / f w) z := fun z hz => by
      have hzR : z ∈ Metric.ball c R := Metric.closedBall_subset_ball hrR hz
      have hfd : DifferentiableOn ℂ f (Metric.ball c R) := hf.differentiableOn
      have hderiv_diff : DifferentiableAt ℂ (deriv f) z :=
        (hfd.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hzR)
      exact hderiv_diff.div (hf z hzR).differentiableAt (hno_zero z hz)
    have hdc : DiffContOnCl ℂ (fun w => deriv f w / f w) (Metric.ball c r) := by
      refine ⟨fun z hz => (hdiff_cl z (Metric.ball_subset_closedBall hz)).differentiableWithinAt, ?_⟩
      rw [closure_ball c (ne_of_gt hr)]
      exact fun z hz => (hdiff_cl z hz).continuousAt.continuousWithinAt
    exact hdc.circleIntegral_eq_zero (le_of_lt hr)
  | succ n ih =>
    intro f hf hf_ne Z hZ hcard
    have hZ_ne : Z.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z₀, hz₀Z⟩ := hZ_ne
    have ⟨hz₀_cl, hz₀_zero⟩ := (hZ z₀).mp hz₀Z
    have hz₀_ball : z₀ ∈ Metric.ball c r := by
      rw [Metric.mem_closedBall] at hz₀_cl
      rw [Metric.mem_ball]
      refine lt_of_le_of_ne hz₀_cl fun heq => ?_
      exact hf_ne z₀ (Metric.mem_sphere.mpr heq) hz₀_zero
    have hz₀_R : z₀ ∈ Metric.ball c R := Metric.closedBall_subset_ball hrR hz₀_cl
    have hne_top : analyticOrderAt f z₀ ≠ ⊤ :=
      (analyticOrderAt_ne_top_and_finite_zeros hr hrR hf hf_ne).1 z₀ hz₀_R
    obtain ⟨f₁, hf₁_an, hf₁_z₀, hf_eq, hord_eq⟩ := factor_single_zero hf hz₀_R hne_top
    set k : ℕ := analyticOrderNatAt f z₀
    have hf₁_ne_sph : ∀ w ∈ Metric.sphere c r, f₁ w ≠ 0 := by
      intro w hw h0
      have hwR : w ∈ Metric.ball c R :=
        Metric.closedBall_subset_ball hrR (Metric.sphere_subset_closedBall hw)
      have := hf_eq w hwR
      rw [h0, mul_zero] at this
      exact hf_ne w hw this
    have hZ' : ∀ z, z ∈ Z.erase z₀ ↔ z ∈ Metric.closedBall c r ∧ f₁ z = 0 := by
      intro z
      rw [Finset.mem_erase, hZ]
      constructor
      · rintro ⟨hne, hcl, hfz⟩
        refine ⟨hcl, ?_⟩
        have hzR : z ∈ Metric.ball c R := Metric.closedBall_subset_ball hrR hcl
        have hmul := hf_eq z hzR
        rw [hfz] at hmul
        exact (mul_eq_zero.mp hmul.symm).resolve_left (pow_ne_zero k (sub_ne_zero.mpr hne))
      · rintro ⟨hcl, hf₁z⟩
        have hne : z ≠ z₀ := fun h => hf₁_z₀ (h ▸ hf₁z)
        have hzR : z ∈ Metric.ball c R := Metric.closedBall_subset_ball hrR hcl
        have hfz : f z = 0 := by rw [hf_eq z hzR, hf₁z, mul_zero]
        exact ⟨hne, hcl, hfz⟩
    have hcard' : (Z.erase z₀).card = n := by
      rw [Finset.card_erase_of_mem hz₀Z, hcard]
      omega
    have hih := ih f₁ hf₁_an hf₁_ne_sph (Z.erase z₀) hZ' hcard'
    -- On `sphere c r`, `deriv f w / f w = k * (w - z₀)⁻¹ + deriv f₁ w / f₁ w`.
    have hlog_eq : Set.EqOn (fun w => deriv f w / f w)
        (fun w => (k : ℂ) * (w - z₀)⁻¹ + deriv f₁ w / f₁ w) (Metric.sphere c r) := by
      intro w hw
      have hwR : w ∈ Metric.ball c R :=
        Metric.closedBall_subset_ball hrR (Metric.sphere_subset_closedBall hw)
      have hw_ne : w ≠ z₀ := by
        intro heq
        subst heq
        rw [Metric.mem_sphere] at hw
        rw [Metric.mem_ball] at hz₀_ball
        linarith
      have hsub_ne : w - z₀ ≠ 0 := sub_ne_zero.mpr hw_ne
      have hf₁_w_ne : f₁ w ≠ 0 := hf₁_ne_sph w hw
      have hderiv_f : deriv f w =
          ((k : ℂ) * (w - z₀) ^ (k - 1)) * f₁ w + (w - z₀) ^ k * deriv f₁ w := by
        have hev : f =ᶠ[𝓝 w] ((fun x => x - z₀) ^ k * f₁) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hwR] with x hx
          exact hf_eq x hx
        rw [hev.deriv_eq]
        have hd1 := ((hasDerivAt_id w).sub_const z₀).pow k
        have hd2 := (hf₁_an w hwR).differentiableAt.hasDerivAt
        simpa [mul_one] using (hd1.mul hd2).deriv
      have hfw : f w = (w - z₀) ^ k * f₁ w := hf_eq w hwR
      dsimp only
      rw [hderiv_f, hfw]
      rcases k with _ | k'
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]
        have hpow_ne : (w - z₀) ^ k' ≠ 0 := pow_ne_zero k' hsub_ne
        field_simp [hsub_ne, hpow_ne, hf₁_w_ne]
    have hint1 : CircleIntegrable (fun w => (k : ℂ) * (w - z₀)⁻¹) c r := by
      have hcont : ContinuousOn (fun w => (k : ℂ) * (w - z₀)⁻¹) (Metric.sphere c r) := by
        refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_)
        intro w hw
        rw [Metric.mem_sphere] at hw
        rw [Metric.mem_ball] at hz₀_ball
        exact sub_ne_zero.mpr (fun heq => by subst heq; linarith)
      exact hcont.circleIntegrable (le_of_lt hr)
    have hint2 : CircleIntegrable (fun w => deriv f₁ w / f₁ w) c r := by
      have hcont : ContinuousOn (fun w => deriv f₁ w / f₁ w) (Metric.sphere c r) := by
        refine ContinuousOn.div ?_ ?_ (fun w hw => hf₁_ne_sph w hw)
        · exact ((hf₁_an.differentiableOn.deriv Metric.isOpen_ball).continuousOn).mono
            (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hrR))
        · exact hf₁_an.continuousOn.mono
            (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hrR))
      exact hcont.circleIntegrable (le_of_lt hr)
    have hcongr : (∮ w in C(c, r), deriv f w / f w) =
        ∮ w in C(c, r), ((k : ℂ) * (w - z₀)⁻¹ + deriv f₁ w / f₁ w) :=
      circleIntegral.integral_congr (le_of_lt hr) hlog_eq
    have hinv : (∮ w in C(c, r), (w - z₀)⁻¹) = 2 * Real.pi * Complex.I := by
      simpa using circleIntegral.integral_sub_inv_of_mem_ball hz₀_ball
    rw [hcongr, circleIntegral.integral_add hint1 hint2,
      circleIntegral.integral_const_mul, hinv, hih]
    have hsum_congr : ∑ z ∈ Z.erase z₀, (analyticOrderNatAt f₁ z : ℂ) =
        ∑ z ∈ Z.erase z₀, (analyticOrderNatAt f z : ℂ) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hne : z ≠ z₀ := (Finset.mem_erase.mp hz).1
      have hcl : z ∈ Metric.closedBall c r := ((hZ z).mp (Finset.mem_erase.mp hz).2).1
      rw [hord_eq z (Metric.closedBall_subset_ball hrR hcl) hne]
    rw [hsum_congr, ← Finset.add_sum_erase Z (fun z => (analyticOrderNatAt f z : ℂ)) hz₀Z]
    dsimp only [k]
    ring

/-- The symmetric Estermann condition `‖f z - g z‖ < ‖f z‖ + ‖g z‖` guarantees that the linear
homotopy `h t z = (1 - t) * f z + t * g z` never vanishes for `t ∈ [0, 1]`. -/
private lemma homotopy_ne_zero {a b : ℂ} (h : ‖a - b‖ < ‖a‖ + ‖b‖) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b ≠ 0 := by
  intro hzero
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hzero
    rw [hzero, zero_sub, norm_neg, norm_zero, zero_add] at h
    exact lt_irrefl _ h
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
    · simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add] at hzero
      rw [hzero, sub_zero, norm_zero, add_zero] at h
      exact lt_irrefl _ h
    · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
      have ha_eq : a = -((t / (1 - t) : ℝ) : ℂ) * b := by
        have h1t_ne : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1t_pos)
        have hmul : ((1 - t : ℝ) : ℂ) * a = -((t : ℂ) * b) := eq_neg_of_add_eq_zero_left hzero
        calc
          a = ((1 - t : ℝ) : ℂ)⁻¹ * (((1 - t : ℝ) : ℂ) * a) := by
            rw [inv_mul_cancel_left₀ h1t_ne]
          _ = ((1 - t : ℝ) : ℂ)⁻¹ * -((t : ℂ) * b) := by rw [hmul]
          _ = -((t / (1 - t) : ℝ) : ℂ) * b := by push_cast; ring
      have hab : a - b = -(((t / (1 - t) + 1 : ℝ)) : ℂ) * b := by
        rw [ha_eq]; push_cast; ring
      have hnorm_a : ‖a‖ = (t / (1 - t)) * ‖b‖ := by
        rw [ha_eq, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (le_of_lt ht_pos) (le_of_lt h1t_pos))]
      have hnorm_ab : ‖a - b‖ = (t / (1 - t) + 1) * ‖b‖ := by
        rw [hab, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      linarith

/-- A continuous real-valued function on `[0, 1]` whose values are all natural numbers is constant
at its endpoints `0` and `1`. -/
private lemma eq_at_zero_one_of_continuousOn_nat {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hnat : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℕ, φ t = n) :
    φ 0 = φ 1 := by
  obtain ⟨n₀, hn₀⟩ := hnat 0 ⟨le_refl 0, zero_le_one⟩
  obtain ⟨n₁, hn₁⟩ := hnat 1 ⟨zero_le_one, le_refl 1⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnat_lt : n₀ < n₁ := by
      rw [hn₀, hn₁] at hlt
      exact_mod_cast hlt
    have hmem : (n₀ : ℝ) + 1 / 2 ∈ Set.Icc (φ 0) (φ 1) := by
      rw [hn₀, hn₁]
      constructor
      · linarith
      · have : (n₀ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast hnat_lt
        linarith
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont hmem
    obtain ⟨n, hn⟩ := hnat t ht
    rw [hn] at hφt
    have h2 : (2 * n : ℝ) = (2 * n₀ + 1 : ℝ) := by linarith
    have h2nat : 2 * n = 2 * n₀ + 1 := by exact_mod_cast h2
    omega
  · have hnat_lt : n₁ < n₀ := by
      rw [hn₀, hn₁] at hgt
      exact_mod_cast hgt
    have hmem : (n₁ : ℝ) + 1 / 2 ∈ Set.Icc (φ 1) (φ 0) := by
      rw [hn₀, hn₁]
      constructor
      · linarith
      · have : (n₁ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast hnat_lt
        linarith
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont hmem
    obtain ⟨n, hn⟩ := hnat t ht
    rw [hn] at hφt
    have h2 : (2 * n : ℝ) = (2 * n₁ + 1 : ℝ) := by linarith
    have h2nat : 2 * n = 2 * n₁ + 1 := by exact_mod_cast h2
    omega

end Rouche

public section

namespace Rouche

/-- **Argument Principle on a closed disk**: if `f : ℂ → ℂ` is holomorphic on an open neighborhood
`U` of `Metric.closedBall c r` (`0 < r`) and never vanishes on `Metric.sphere c r`, then the set
of zeros of `f` in `Metric.ball c r` is finite and
`∮ z in C(c, r), deriv f z / f z = (2 * π * I) * ∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt f z`. -/
theorem argument_principle_closedBall {U : Set ℂ} (hU : IsOpen U) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hf_ne : ∀ z ∈ Metric.sphere c r, f z ≠ 0) :
    {z ∈ Metric.ball c r | f z = 0}.Finite ∧
      (∮ z in C(c, r), deriv f z / f z) =
        (2 * Real.pi * Complex.I) * ((∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt f z : ℕ) : ℂ) := by
  classical
  obtain ⟨R, hrR, hR_sub⟩ := exists_closedBall_subset_of_isOpen hU hsub
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball c R) :=
    (hf.mono (Metric.ball_subset_closedBall.trans hR_sub)).analyticOnNhd Metric.isOpen_ball
  obtain ⟨hne_top, hfin_cl⟩ := analyticOrderAt_ne_top_and_finite_zeros hr hrR hf_an hf_ne
  have hZ_eq : {z ∈ Metric.ball c r | f z = 0} = {z ∈ Metric.closedBall c r | f z = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · exact fun ⟨hb, hz⟩ => ⟨Metric.ball_subset_closedBall hb, hz⟩
    · rintro ⟨hcl, hz⟩
      refine ⟨?_, hz⟩
      rw [Metric.mem_closedBall] at hcl
      rw [Metric.mem_ball]
      exact lt_of_le_of_ne hcl fun heq => hf_ne z (Metric.mem_sphere.mpr heq) hz
  have hfin_ball : {z ∈ Metric.ball c r | f z = 0}.Finite := hZ_eq ▸ hfin_cl
  refine ⟨hfin_ball, ?_⟩
  let Z : Finset ℂ := hfin_cl.toFinset
  have hZ_mem : ∀ z, z ∈ Z ↔ z ∈ Metric.closedBall c r ∧ f z = 0 := fun z => by
    simp [Z]
  have hint := argument_principle_aux hr hrR Z.card f hf_an hf_ne Z hZ_mem rfl
  -- Show `∑ᶠ z ∈ ball c r, analyticOrderNatAt f z = ∑ z ∈ Z, analyticOrderNatAt f z`.
  have hinter : Metric.ball c r ∩ Function.support (fun z => analyticOrderNatAt f z) = (Z : Set ℂ) := by
    ext z
    simp only [Set.mem_inter_iff, Function.mem_support, Finset.mem_coe, hZ_mem, ne_eq]
    constructor
    · rintro ⟨hzb, hord_ne⟩
      have hzR : z ∈ Metric.ball c R :=
        Metric.closedBall_subset_ball hrR (Metric.ball_subset_closedBall hzb)
      refine ⟨Metric.ball_subset_closedBall hzb, ?_⟩
      by_contra hfz
      have h0 : analyticOrderAt f z = 0 := (hf_an z hzR).analyticOrderAt_eq_zero.mpr hfz
      exact hord_ne (by simp [analyticOrderNatAt, h0])
    · rintro ⟨hcl, hfz⟩
      have hzb : z ∈ Metric.ball c r := by
        rw [Metric.mem_closedBall] at hcl
        rw [Metric.mem_ball]
        exact lt_of_le_of_ne hcl fun heq => hf_ne z (Metric.mem_sphere.mpr heq) hfz
      have hzR : z ∈ Metric.ball c R := Metric.closedBall_subset_ball hrR hcl
      refine ⟨hzb, fun h0 => ?_⟩
      have hord0 : analyticOrderAt f z = 0 := by
        have := ENat.natCast_toNat (hne_top z hzR)
        dsimp only [analyticOrderNatAt] at h0
        rw [h0] at this
        simpa using this.symm
      exact ((hf_an z hzR).analyticOrderAt_eq_zero.mp hord0) hfz
  have hfinsum : (∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt f z) =
      ∑ z ∈ Z, analyticOrderNatAt f z := by
    refine finsum_mem_eq_sum_of_inter_support_eq (fun z => analyticOrderNatAt f z) ?_
    rw [hinter]
    exact (Set.inter_eq_left.mpr (hinter ▸ Set.inter_subset_right)).symm
  rw [hfinsum, Nat.cast_sum]
  exact hint

/-- **Rouché's theorem (symmetric Estermann logarithmic-integral form)**: if `f, g : ℂ → ℂ` are
holomorphic on an open neighborhood `U` of `Metric.closedBall c r` (`0 < r`) and
`‖f z - g z‖ < ‖f z‖ + ‖g z‖` for all `z ∈ Metric.sphere c r`, then
`∮ z in C(c, r), deriv f z / f z = ∮ z in C(c, r), deriv g z / g z`. -/
theorem rouche_integral_symmetric {U : Set ℂ} (hU : IsOpen U) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hbound : ∀ z ∈ Metric.sphere c r, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    (∮ z in C(c, r), deriv f z / f z) = (∮ z in C(c, r), deriv g z / g z) := by
  let h : ℝ → ℂ → ℂ := fun t z => ((1 - t : ℝ) : ℂ) * f z + (t : ℂ) * g z
  have hh_diff : ∀ t : ℝ, DifferentiableOn ℂ (h t) U := fun t =>
    (hf.const_mul _).add (hg.const_mul _)
  have hh_deriv : ∀ t : ℝ, ∀ z ∈ U, deriv (h t) z =
      ((1 - t : ℝ) : ℂ) * deriv f z + (t : ℂ) * deriv g z := fun t z hz => by
    have hdf : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hdg : HasDerivAt g (deriv g z) z := (hg.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    exact ((hdf.const_mul _).add (hdg.const_mul _)).deriv
  have hh_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere c r, h t z ≠ 0 :=
    fun t ht z hz => homotopy_ne_zero (hbound z hz) ht
  let I_fn : ℝ → ℂ := fun t => (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, r), deriv (h t) z / h t z
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hI_nat : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℕ, I_fn t = n := fun t ht => by
    obtain ⟨_, hint⟩ := argument_principle_closedBall hU hr hsub (hh_diff t) (hh_ne t ht)
    refine ⟨∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt (h t) z, ?_⟩
    dsimp only [I_fn]
    rw [hint, inv_mul_cancel_left₀ h2pi_ne]
  -- Continuity of `I_fn` on `[0, 1]` via uniform bounds on the compact set `[0, 1] × sphere c r`.
  have hsph_comp : IsCompact (Metric.sphere c r) := isCompact_sphere c r
  have hsph_ne : (Metric.sphere c r).Nonempty := by
    refine ⟨c + (r : ℂ), ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hr)]
  have hsph_U : Metric.sphere c r ⊆ U := Metric.sphere_subset_closedBall.trans hsub
  have hf_cont : ContinuousOn f (Metric.sphere c r) := hf.continuousOn.mono hsph_U
  have hg_cont : ContinuousOn g (Metric.sphere c r) := hg.continuousOn.mono hsph_U
  have hdf_cont : ContinuousOn (deriv f) (Metric.sphere c r) :=
    (hf.deriv hU).continuousOn.mono hsph_U
  have hdg_cont : ContinuousOn (deriv g) (Metric.sphere c r) :=
    (hg.deriv hU).continuousOn.mono hsph_U
  -- Uniform lower bound `m > 0` for `‖h t z‖` on `[0, 1] × sphere c r`.
  have hprod_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere c r) :=
    isCompact_Icc.prod hsph_comp
  have hprod_ne : (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere c r).Nonempty :=
    ⟨(0, hsph_ne.some), ⟨le_refl 0, zero_le_one⟩, hsph_ne.some_mem⟩
  have hh_cont_prod : ContinuousOn (fun p : ℝ × ℂ => ‖h p.1 p.2‖)
      (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere c r) := by
    have h1 : ContinuousOn (fun p : ℝ × ℂ => ((1 - p.1 : ℝ) : ℂ))
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere c r) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℂ => f p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere c r) :=
      hf_cont.comp continuousOn_snd fun _ hp => hp.2
    have h3 : ContinuousOn (fun p : ℝ × ℂ => (p.1 : ℂ))
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere c r) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn
    have h4 : ContinuousOn (fun p : ℝ × ℂ => g p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere c r) :=
      hg_cont.comp continuousOn_snd fun _ hp => hp.2
    exact ((h1.mul h2).add (h3.mul h4)).norm
  obtain ⟨p_min, hp_min, hmin⟩ := hprod_comp.exists_isMinOn hprod_ne hh_cont_prod
  set m : ℝ := ‖h p_min.1 p_min.2‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hh_ne p_min.1 hp_min.1 p_min.2 hp_min.2)
  have hh_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere c r, m ≤ ‖h t z‖ :=
    fun t ht z hz => hmin (show (t, z) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere c r from ⟨ht, hz⟩)
  -- Uniform upper bounds on `sphere c r` for `f, g, deriv f, deriv g`.
  obtain ⟨z₁, _, hz₁⟩ := hsph_comp.exists_isMaxOn hsph_ne (hf_cont.add hg_cont |>.norm)
  obtain ⟨z₂, _, hz₂⟩ := hsph_comp.exists_isMaxOn hsph_ne (hf_cont.sub hg_cont |>.norm)
  obtain ⟨z₃, _, hz₃⟩ := hsph_comp.exists_isMaxOn hsph_ne (hdf_cont.norm)
  obtain ⟨z₄, _, hz₄⟩ := hsph_comp.exists_isMaxOn hsph_ne (hdg_cont.norm)
  obtain ⟨z₅, _, hz₅⟩ := hsph_comp.exists_isMaxOn hsph_ne (hf_cont.norm)
  obtain ⟨z₆, _, hz₆⟩ := hsph_comp.exists_isMaxOn hsph_ne (hg_cont.norm)
  set M_f : ℝ := ‖f z₅‖ + ‖g z₆‖ + 1
  set M_df : ℝ := ‖deriv f z₃‖ + ‖deriv g z₄‖ + 1
  have hM_f_pos : 0 < M_f := by positivity
  have hM_df_pos : 0 < M_df := by positivity
  have hI_cont : ContinuousOn I_fn (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    let C : ℝ := 2 * Real.pi * r * (2 * M_df * M_f / m ^ 2) / ‖(2 * Real.pi * Complex.I : ℂ)‖ + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC_pos, fun t ht hdist => ?_⟩
    have hint_t : CircleIntegrable (fun z => deriv (h t) z / h t z) c r :=
      (ContinuousOn.div (((hh_diff t).deriv hU).continuousOn.mono hsph_U)
        ((hh_diff t).continuousOn.mono hsph_U) (fun z hz => hh_ne t ht z hz)).circleIntegrable
        (le_of_lt hr)
    have hint_t0 : CircleIntegrable (fun z => deriv (h t₀) z / h t₀ z) c r :=
      (ContinuousOn.div (((hh_diff t₀).deriv hU).continuousOn.mono hsph_U)
        ((hh_diff t₀).continuousOn.mono hsph_U) (fun z hz => hh_ne t₀ ht₀ z hz)).circleIntegrable
        (le_of_lt hr)
    have hdiff_I : I_fn t - I_fn t₀ =
        (2 * Real.pi * Complex.I)⁻¹ *
          ∮ z in C(c, r), (deriv (h t) z / h t z - deriv (h t₀) z / h t₀ z) := by
      dsimp only [I_fn]
      rw [← mul_sub, circleIntegral.integral_sub hint_t hint_t0]
    have hpt_bound : ∀ z ∈ Metric.sphere c r,
        ‖deriv (h t) z / h t z - deriv (h t₀) z / h t₀ z‖ ≤
          (2 * M_df * M_f / m ^ 2) * |t - t₀| := by
      intro z hz
      have hzU : z ∈ U := hsph_U hz
      have hht_ne : h t z ≠ 0 := hh_ne t ht z hz
      have hht0_ne : h t₀ z ≠ 0 := hh_ne t₀ ht₀ z hz
      have halg : deriv (h t) z / h t z - deriv (h t₀) z / h t₀ z =
          ((deriv (h t) z - deriv (h t₀) z) * h t₀ z -
            deriv (h t₀) z * (h t z - h t₀ z)) / (h t z * h t₀ z) := by
        field_simp [hht_ne, hht0_ne]
        ring
      have hdh_sub : deriv (h t) z - deriv (h t₀) z =
          ((t - t₀ : ℝ) : ℂ) * (deriv g z - deriv f z) := by
        rw [hh_deriv t z hzU, hh_deriv t₀ z hzU]
        push_cast; ring
      have hh_sub : h t z - h t₀ z = ((t - t₀ : ℝ) : ℂ) * (g z - f z) := by
        dsimp only [h]
        push_cast; ring
      have hfz_le : ‖f z‖ ≤ ‖f z₅‖ := hz₅ hz
      have hgz_le : ‖g z‖ ≤ ‖g z₆‖ := hz₆ hz
      have hdfz_le : ‖deriv f z‖ ≤ ‖deriv f z₃‖ := hz₃ hz
      have hdgz_le : ‖deriv g z‖ ≤ ‖deriv g z₄‖ := hz₄ hz
      have hht0_le : ‖h t₀ z‖ ≤ M_f := by
        dsimp only [h, M_f]
        have htri := norm_add_le (((1 - t₀ : ℝ) : ℂ) * f z) ((t₀ : ℂ) * g z)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr ht₀.2), Real.norm_of_nonneg ht₀.1] at htri
        nlinarith [norm_nonneg (f z), norm_nonneg (g z), ht₀.1, ht₀.2]
      have hdht0_le : ‖deriv (h t₀) z‖ ≤ M_df := by
        rw [hh_deriv t₀ z hzU]
        dsimp only [M_df]
        have htri := norm_add_le (((1 - t₀ : ℝ) : ℂ) * deriv f z) ((t₀ : ℂ) * deriv g z)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr ht₀.2), Real.norm_of_nonneg ht₀.1] at htri
        nlinarith [norm_nonneg (deriv f z), norm_nonneg (deriv g z), ht₀.1, ht₀.2]
      have hdh_diff_le : ‖deriv (h t) z - deriv (h t₀) z‖ ≤ |t - t₀| * M_df := by
        rw [hdh_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        dsimp only [M_df]
        linarith [norm_sub_le (deriv g z) (deriv f z)]
      have hh_diff_le : ‖h t z - h t₀ z‖ ≤ |t - t₀| * M_f := by
        rw [hh_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        dsimp only [M_f]
        linarith [norm_sub_le (g z) (f z)]
      have hnum_le : ‖(deriv (h t) z - deriv (h t₀) z) * h t₀ z -
          deriv (h t₀) z * (h t z - h t₀ z)‖ ≤ 2 * M_df * M_f * |t - t₀| := by
        have htri := norm_sub_le ((deriv (h t) z - deriv (h t₀) z) * h t₀ z)
          (deriv (h t₀) z * (h t z - h t₀ z))
        rw [norm_mul, norm_mul] at htri
        have h1 : ‖deriv (h t) z - deriv (h t₀) z‖ * ‖h t₀ z‖ ≤ (|t - t₀| * M_df) * M_f :=
          mul_le_mul hdh_diff_le hht0_le (norm_nonneg _) (by positivity)
        have h2 : ‖deriv (h t₀) z‖ * ‖h t z - h t₀ z‖ ≤ M_df * (|t - t₀| * M_f) :=
          mul_le_mul hdht0_le hh_diff_le (norm_nonneg _) (by positivity)
        linarith
      have hden_ge : m ^ 2 ≤ ‖h t z * h t₀ z‖ := by
        rw [norm_mul, sq]
        exact mul_le_mul (hh_ge t ht z hz) (hh_ge t₀ ht₀ z hz) (le_of_lt hm_pos) (norm_nonneg _)
      rw [halg, norm_div]
      calc
        ‖(deriv (h t) z - deriv (h t₀) z) * h t₀ z - deriv (h t₀) z * (h t z - h t₀ z)‖ /
            ‖h t z * h t₀ z‖
          ≤ (2 * M_df * M_f * |t - t₀|) / m ^ 2 :=
            div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hm_pos) hden_ge
        _ = (2 * M_df * M_f / m ^ 2) * |t - t₀| := by ring
    rw [dist_eq_norm, hdiff_I, norm_mul, norm_inv]
    have hint_le := circleIntegral.norm_integral_le_of_norm_le_const (le_of_lt hr)
      (fun z hz => hpt_bound z (by simpa [abs_of_pos hr] using hz))
    have h2pi_norm_pos : 0 < ‖(2 * Real.pi * Complex.I : ℂ)‖ := norm_pos_iff.mpr h2pi_ne
    have hdist' : |t - t₀| < ε / C := by simpa [Real.dist_eq] using hdist
    have hle1 : ‖(2 * Real.pi * Complex.I : ℂ)‖⁻¹ *
        ‖∮ z in C(c, r), (deriv (h t) z / h t z - deriv (h t₀) z / h t₀ z)‖ ≤
        (2 * Real.pi * r * (2 * M_df * M_f / m ^ 2) / ‖(2 * Real.pi * Complex.I : ℂ)‖) * |t - t₀| := by
      have h1 := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt h2pi_norm_pos))
      have heq : ‖(2 * Real.pi * Complex.I : ℂ)‖⁻¹ *
          (2 * Real.pi * r * ((2 * M_df * M_f / m ^ 2) * |t - t₀|)) =
          (2 * Real.pi * r * (2 * M_df * M_f / m ^ 2) / ‖(2 * Real.pi * Complex.I : ℂ)‖) *
            |t - t₀| := by ring
      linarith
    have hle2 : (2 * Real.pi * r * (2 * M_df * M_f / m ^ 2) / ‖(2 * Real.pi * Complex.I : ℂ)‖) *
        |t - t₀| ≤ C * |t - t₀| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      dsimp only [C]; linarith
    have hlt3 : C * |t - t₀| < C * (ε / C) := mul_lt_mul_of_pos_left hdist' hC_pos
    rw [mul_div_cancel₀ _ (ne_of_gt hC_pos)] at hlt3
    linarith
  have hre_cont : ContinuousOn (fun t => (I_fn t).re) (Set.Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn hI_cont
  have hre_nat : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℕ, (I_fn t).re = n := fun t ht => by
    obtain ⟨n, hn⟩ := hI_nat t ht
    exact ⟨n, by rw [hn]; simp⟩
  have hre_eq : (I_fn 0).re = (I_fn 1).re := eq_at_zero_one_of_continuousOn_nat hre_cont hre_nat
  obtain ⟨n₀, hn₀⟩ := hI_nat 0 ⟨le_refl 0, zero_le_one⟩
  obtain ⟨n₁, hn₁⟩ := hI_nat 1 ⟨zero_le_one, le_refl 1⟩
  have hI_eq : I_fn 0 = I_fn 1 := by
    rw [hn₀, hn₁] at hre_eq ⊢
    simp only [Complex.natCast_re] at hre_eq
    have : n₀ = n₁ := by exact_mod_cast hre_eq
    rw [this]
  have hh0 : h 0 = f := by ext z; simp [h]
  have hh1 : h 1 = g := by ext z; simp [h]
  dsimp only [I_fn] at hI_eq
  rw [hh0, hh1] at hI_eq
  exact mul_left_cancel₀ (inv_ne_zero h2pi_ne) hI_eq

/-- **Rouché's theorem (classical logarithmic-integral form)**: if `f, g : ℂ → ℂ` are holomorphic
on an open neighborhood `U` of `Metric.closedBall c r` (`0 < r`) and `‖g z‖ < ‖f z‖` for all
`z ∈ Metric.sphere c r`, then
`∮ z in C(c, r), deriv (f + g) z / (f z + g z) = ∮ z in C(c, r), deriv f z / f z`. -/
theorem rouche_integral {U : Set ℂ} (hU : IsOpen U) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hbound : ∀ z ∈ Metric.sphere c r, ‖g z‖ < ‖f z‖) :
    (∮ z in C(c, r), deriv (f + g) z / (f z + g z)) = (∮ z in C(c, r), deriv f z / f z) := by
  have hsym : ∀ z ∈ Metric.sphere c r, ‖(f + g) z - f z‖ < ‖(f + g) z‖ + ‖f z‖ := by
    intro z hz
    simp only [Pi.add_apply, add_sub_cancel_left]
    linarith [hbound z hz, norm_nonneg (f z + g z)]
  simpa [Pi.add_apply] using rouche_integral_symmetric hU hr hsub (hf.add hg) hf hsym

/-- **Rouché's theorem (symmetric Estermann zero-counting form)**: if `f, g : ℂ → ℂ` are
holomorphic on an open neighborhood `U` of `Metric.closedBall c r` (`0 < r`) and
`‖f z - g z‖ < ‖f z‖ + ‖g z‖` for all `z ∈ Metric.sphere c r`, then `f` and `g` have the same
number of zeros in `Metric.ball c r`, counted with multiplicity. -/
theorem rouche_symmetric {U : Set ℂ} (hU : IsOpen U) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hbound : ∀ z ∈ Metric.sphere c r, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    (∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt f z) =
      (∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt g z) := by
  have hf_ne : ∀ z ∈ Metric.sphere c r, f z ≠ 0 := fun z hz => by
    have := homotopy_ne_zero (hbound z hz) ⟨le_refl 0, zero_le_one⟩
    simpa using this
  have hg_ne : ∀ z ∈ Metric.sphere c r, g z ≠ 0 := fun z hz => by
    have := homotopy_ne_zero (hbound z hz) ⟨zero_le_one, le_refl 1⟩
    simpa using this
  have hint_eq := rouche_integral_symmetric hU hr hsub hf hg hbound
  have ⟨_, hint_f⟩ := argument_principle_closedBall hU hr hsub hf hf_ne
  have ⟨_, hint_g⟩ := argument_principle_closedBall hU hr hsub hg hg_ne
  rw [hint_f, hint_g] at hint_eq
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact_mod_cast mul_left_cancel₀ h2pi_ne hint_eq

/-- **Rouché's theorem (classical zero-counting form)**: if `f, g : ℂ → ℂ` are holomorphic on an
open neighborhood `U` of `Metric.closedBall c r` (`0 < r`) and `‖g z‖ < ‖f z‖` for all
`z ∈ Metric.sphere c r`, then `f + g` and `f` have the same number of zeros in `Metric.ball c r`,
counted with multiplicity. -/
theorem rouche {U : Set ℂ} (hU : IsOpen U) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hbound : ∀ z ∈ Metric.sphere c r, ‖g z‖ < ‖f z‖) :
    (∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt (f + g) z) =
      (∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt f z) := by
  have hsym : ∀ z ∈ Metric.sphere c r, ‖(f + g) z - f z‖ < ‖(f + g) z‖ + ‖f z‖ := by
    intro z hz
    simp only [Pi.add_apply, add_sub_cancel_left]
    linarith [hbound z hz, norm_nonneg (f z + g z)]
  exact rouche_symmetric hU hr hsub (hf.add hg) hf hsym

/-- **Rouché's theorem (existence-of-zero form)**: under the hypotheses of Rouché's theorem,
`f` has a zero in `Metric.ball c r` if and only if `f + g` has a zero in `Metric.ball c r`. -/
theorem rouche_exists_zero_iff {U : Set ℂ} (hU : IsOpen U) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hbound : ∀ z ∈ Metric.sphere c r, ‖g z‖ < ‖f z‖) :
    (∃ z ∈ Metric.ball c r, f z = 0) ↔ (∃ z ∈ Metric.ball c r, f z + g z = 0) := by
  have hf_ne : ∀ z ∈ Metric.sphere c r, f z ≠ 0 := fun z hz h0 => by
    have hlt := hbound z hz
    rw [h0, norm_zero] at hlt
    linarith [norm_nonneg (g z)]
  have hfg_ne : ∀ z ∈ Metric.sphere c r, (f + g) z ≠ 0 := fun z hz h0 => by
    have hlt := hbound z hz
    have hfg0 : g z = -f z := eq_neg_of_add_eq_zero_right h0
    rw [hfg0, norm_neg] at hlt
    exact lt_irrefl _ hlt
  have hcount := rouche hU hr hsub hf hg hbound
  -- Helper: `∑ᶠ z ∈ ball c r, analyticOrderNatAt h z ≠ 0 ↔ ∃ z ∈ ball c r, h z = 0`.
  have hiff : ∀ {h : ℂ → ℂ}, DifferentiableOn ℂ h U →
      (∀ z ∈ Metric.sphere c r, h z ≠ 0) →
      ((∃ z ∈ Metric.ball c r, h z = 0) ↔
        (∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt h z) ≠ 0) := by
    classical
    intro h hh hh_ne
    obtain ⟨R, hrR, hR_sub⟩ := exists_closedBall_subset_of_isOpen hU hsub
    have hh_an : AnalyticOnNhd ℂ h (Metric.ball c R) :=
      (hh.mono (Metric.ball_subset_closedBall.trans hR_sub)).analyticOnNhd Metric.isOpen_ball
    obtain ⟨hne_top, hfin_cl⟩ := analyticOrderAt_ne_top_and_finite_zeros hr hrR hh_an hh_ne
    let Z : Finset ℂ := hfin_cl.toFinset
    have hZ_mem : ∀ z, z ∈ Z ↔ z ∈ Metric.closedBall c r ∧ h z = 0 := fun z => by simp [Z]
    have hinter : Metric.ball c r ∩ Function.support (fun z => analyticOrderNatAt h z) = (Z : Set ℂ) := by
      ext z
      simp only [Set.mem_inter_iff, Function.mem_support, Finset.mem_coe, hZ_mem, ne_eq]
      constructor
      · rintro ⟨hzb, hord_ne⟩
        have hzR : z ∈ Metric.ball c R :=
          Metric.closedBall_subset_ball hrR (Metric.ball_subset_closedBall hzb)
        refine ⟨Metric.ball_subset_closedBall hzb, ?_⟩
        by_contra hhz
        have h0 : analyticOrderAt h z = 0 := (hh_an z hzR).analyticOrderAt_eq_zero.mpr hhz
        exact hord_ne (by simp [analyticOrderNatAt, h0])
      · rintro ⟨hcl, hhz⟩
        have hzb : z ∈ Metric.ball c r := by
          rw [Metric.mem_closedBall] at hcl
          rw [Metric.mem_ball]
          exact lt_of_le_of_ne hcl fun heq => hh_ne z (Metric.mem_sphere.mpr heq) hhz
        have hzR : z ∈ Metric.ball c R := Metric.closedBall_subset_ball hrR hcl
        refine ⟨hzb, fun h0 => ?_⟩
        have hord0 : analyticOrderAt h z = 0 := by
          have := ENat.natCast_toNat (hne_top z hzR)
          dsimp only [analyticOrderNatAt] at h0
          rw [h0] at this
          simpa using this.symm
        exact ((hh_an z hzR).analyticOrderAt_eq_zero.mp hord0) hhz
    have hfinsum_h : (∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt h z) =
        ∑ z ∈ Z, analyticOrderNatAt h z := by
      refine finsum_mem_eq_sum_of_inter_support_eq (fun z => analyticOrderNatAt h z) ?_
      rw [hinter]
      exact (Set.inter_eq_left.mpr (hinter ▸ Set.inter_subset_right)).symm
    rw [hfinsum_h, ne_eq, Finset.sum_eq_zero_iff]
    push Not
    constructor
    · rintro ⟨z, hzb, hhz⟩
      have hzZ : z ∈ Z := (hZ_mem z).mpr ⟨Metric.ball_subset_closedBall hzb, hhz⟩
      have hpos : analyticOrderNatAt h z ≠ 0 := by
        have hz_in : z ∈ Metric.ball c r ∩ Function.support (fun w => analyticOrderNatAt h w) := by
          rw [hinter]; exact hzZ
        exact hz_in.2
      exact ⟨z, hzZ, hpos⟩
    · rintro ⟨z, hzZ, _⟩
      have ⟨hcl, hhz⟩ := (hZ_mem z).mp hzZ
      have hzb : z ∈ Metric.ball c r := by
        rw [Metric.mem_closedBall] at hcl
        rw [Metric.mem_ball]
        exact lt_of_le_of_ne hcl fun heq => hh_ne z (Metric.mem_sphere.mpr heq) hhz
      exact ⟨z, hzb, hhz⟩
  rw [hiff hf hf_ne, ← hcount, ← hiff (hf.add hg) hfg_ne]
  simp only [Pi.add_apply]

end Rouche

end
