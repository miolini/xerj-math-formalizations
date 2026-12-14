module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The F. and M. Riesz Theorem

This file formalizes the F. and M. Riesz theorem (`Q3527067`): every finite complex Borel measure
`μ` on the circle `AddCircle T` (`0 < T`, in particular `AddCircle (2 * π)`) whose negative
Fourier-Stieltjes coefficients vanish (`∫ e^{i n θ} dμ = 0` for all `n ≥ 1`) is absolutely
continuous with respect to Haar/Lebesgue measure on the circle.

## Main statements

* `FMRieszTheorem.isFiniteMeasure_variation`: the total variation of any `ComplexMeasure` is a
  finite measure.
* `FMRieszTheorem.absolutelyContinuous_haarAddCircle`: the F. and M. Riesz theorem with respect
  to `AddCircle.haarAddCircle`.
* `FMRieszTheorem.absolutelyContinuous_volume`: the F. and M. Riesz theorem with respect to
  Lebesgue measure `volume` on `AddCircle T`.
-/

@[expose] public section

open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal

namespace FMRieszTheorem

section FiniteVariation

/-- The total variation of any complex measure is a finite measure. -/
theorem isFiniteMeasure_variation {X : Type*} [MeasurableSpace X] (μ : ComplexMeasure X) :
    IsFiniteMeasure μ.variation := by
  have h_le : μ.variation ≤ (ComplexMeasure.re μ).totalVariation +
      (ComplexMeasure.im μ).totalVariation := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun E _ => ?_
    have h_re := SignedMeasure.eNorm_le_totalVariation (ComplexMeasure.re μ) E
    have h_im := SignedMeasure.eNorm_le_totalVariation (ComplexMeasure.im μ) E
    have h_norm : ‖μ E‖ₑ ≤ ‖ComplexMeasure.re μ E‖ₑ + ‖ComplexMeasure.im μ E‖ₑ := by
      have h1 : ‖μ E‖ ≤ ‖ComplexMeasure.re μ E‖ + ‖ComplexMeasure.im μ E‖ :=
        Complex.norm_le_abs_re_add_abs_im (μ E)
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h1
    exact h_norm.trans (add_le_add h_re h_im)
  have h_univ : μ.variation Set.univ < ∞ :=
    (h_le Set.univ).trans_lt (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩)
  exact ⟨h_univ⟩

end FiniteVariation

section CompactReduction

/-- To prove `μ ≪ᵥ haarAddCircle.toENNRealVectorMeasure` for a complex Borel measure `μ` on
`AddCircle T`, it suffices to prove `μ K = 0` for every compact set `K` of Haar measure zero. -/
private lemma absolutelyContinuous_of_compact_eq_zero {T : ℝ} [Fact (0 < T)]
    (μ : ComplexMeasure (AddCircle T))
    (hK : ∀ K : Set (AddCircle T), IsCompact K → AddCircle.haarAddCircle K = 0 → μ K = 0) :
    μ ≪ᵥ (AddCircle.haarAddCircle (T := T)).toENNRealVectorMeasure := by
  have : IsFiniteMeasure μ.variation := isFiniteMeasure_variation μ
  have : μ.variation.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ.variation
  refine VectorMeasure.AbsolutelyContinuous.mk fun E hE_meas hE_haar => ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hE_meas] at hE_haar
  by_contra h_ne
  have h_pos : 0 < ‖μ E‖ := norm_pos_iff.mpr h_ne
  have h_lt : μ.variation E - ENNReal.ofReal (‖μ E‖ / 2) < μ.variation E := by
    have h_fin : μ.variation E < ∞ := measure_lt_top _ _
    have h_pos_e : 0 < ENNReal.ofReal (‖μ E‖ / 2) := ENNReal.ofReal_pos.mpr (by positivity)
    by_cases h_zero : μ.variation E = 0
    · exfalso
      have := VectorMeasure.eNorm_measure_le_variation μ E
      rw [h_zero, nonpos_iff_eq_zero, eNorm_eq_zero] at this
      exact h_ne this
    · exact ENNReal.sub_lt_self h_fin.ne h_zero h_pos_e.ne'
  obtain ⟨K, hKE, hK_comp, hK_lt⟩ :=
    hE_meas.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) h_lt
  have hK_haar : AddCircle.haarAddCircle K = 0 :=
    le_antisymm ((measure_mono hKE).trans hE_haar.le) bot_le
  have hμK : μ K = 0 := hK K hK_comp hK_haar
  have h_diff_eq : μ (E \ K) = μ E := by
    have h_disj : Disjoint (E \ K) K := disjoint_sdiff_self_left
    have h_union : (E \ K) ∪ K = E := Set.sdiff_union_of_subset hKE
    have h_add := μ.of_union h_disj (hE_meas.diff hK_comp.measurableSet) hK_comp.measurableSet
    rw [h_union, hμK, add_zero] at h_add
    exact h_add.symm
  have h_var_diff : μ.variation (E \ K) = μ.variation E - μ.variation K :=
    measure_sdiff hKE hK_comp.nullMeasurableSet (measure_ne_top _ _)
  have h_le_half : μ.variation (E \ K) ≤ ENNReal.ofReal (‖μ E‖ / 2) := by
    rw [h_var_diff, tsub_le_iff_right, add_comm]
    exact tsub_le_iff_right.mp hK_lt.le
  have h_norm_le : ‖μ E‖ₑ ≤ μ.variation (E \ K) := by
    rw [← h_diff_eq]
    exact VectorMeasure.eNorm_measure_le_variation μ (E \ K)
  have h_contra : ‖μ E‖ ≤ ‖μ E‖ / 2 := by
    have h1 := h_norm_le.trans h_le_half
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact h1
  linarith

end CompactReduction

section HerglotzCircle

/-- The Herglotz-Riesz integral on `AddCircle T` of a real function `ψ`. -/
private noncomputable def herglotzCircle (T : ℝ) [Fact (0 < T)] (ψ : AddCircle T → ℝ) (z : ℂ) : ℂ :=
  ∫ φ : AddCircle T,
    ((AddCircle.fourier 1 φ + z) / (AddCircle.fourier 1 φ - z)) * (ψ φ : ℂ)
    ∂AddCircle.haarAddCircle

private lemma norm_fourier_eq_one {T : ℝ} (n : ℤ) (φ : AddCircle T) :
    ‖AddCircle.fourier n φ‖ = 1 := by
  rw [AddCircle.fourier_apply, Circle.norm_coe]

private lemma herglotzCircle_zero {T : ℝ} [Fact (0 < T)] (ψ : AddCircle T → ℝ) :
    herglotzCircle T ψ 0 = (∫ φ : AddCircle T, ψ φ ∂AddCircle.haarAddCircle : ℝ) := by
  simp only [herglotzCircle, add_zero, sub_zero]
  have h_eq : (fun φ : AddCircle T =>
      (AddCircle.fourier 1 φ / AddCircle.fourier 1 φ) * (ψ φ : ℂ)) =
      fun φ => (ψ φ : ℂ) := by
    ext φ
    have h_ne : AddCircle.fourier 1 φ ≠ 0 := by
      rw [← norm_pos_iff, norm_fourier_eq_one]
      exact zero_lt_one
    rw [div_self h_ne, one_mul]
  rw [h_eq, integral_complex_ofReal]

private lemma herglotzKernel_re {w z : ℂ} (hw : ‖w‖ = 1) (_hz : z ≠ w) :
    ((w + z) / (w - z)).re = (1 - ‖z‖ ^ 2) / ‖w - z‖ ^ 2 := by
  rw [Complex.div_re]
  have h_num : (w + z).re * (w - z).re + (w + z).im * (w - z).im = 1 - ‖z‖ ^ 2 := by
    have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hw
      rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
      linarith
    have hz_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
    linarith
  rw [← add_div, h_num, Complex.normSq_eq_norm_sq]

private lemma herglotzCircle_re {T : ℝ} [Fact (0 < T)] {ψ : AddCircle T → ℝ}
    (hψ : Continuous ψ) {z : ℂ} (hz : ‖z‖ < 1) :
    (herglotzCircle T ψ z).re =
      ∫ φ : AddCircle T, ((1 - ‖z‖ ^ 2) / ‖AddCircle.fourier 1 φ - z‖ ^ 2) * ψ φ
        ∂AddCircle.haarAddCircle := by
  have h_cont : Continuous fun φ : AddCircle T =>
      ((AddCircle.fourier 1 φ + z) / (AddCircle.fourier 1 φ - z)) * (ψ φ : ℂ) := by
    refine Continuous.mul ?_ (Complex.continuous_ofReal.comp hψ)
    refine Continuous.div ((AddCircle.fourier 1).continuous.add continuous_const)
      ((AddCircle.fourier 1).continuous.sub continuous_const) fun φ => ?_
    intro h0
    have h_eq := sub_eq_zero.mp h0
    have h1 := congrArg norm h_eq
    rw [norm_fourier_eq_one] at h1
    linarith
  have h_int : Integrable (fun φ : AddCircle T =>
      ((AddCircle.fourier 1 φ + z) / (AddCircle.fourier 1 φ - z)) * (ψ φ : ℂ))
      AddCircle.haarAddCircle := h_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [herglotzCircle, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm h_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
  have h_ne : z ≠ AddCircle.fourier 1 φ := by
    intro h_eq
    have := congrArg norm h_eq
    rw [norm_fourier_eq_one] at this
    linarith
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  rw [herglotzKernel_re (norm_fourier_eq_one 1 φ) h_ne]

private lemma herglotzCircle_re_nonneg {T : ℝ} [Fact (0 < T)] {ψ : AddCircle T → ℝ}
    (hψ : Continuous ψ) (hψ0 : ∀ φ, 0 ≤ ψ φ) {z : ℂ} (hz : ‖z‖ < 1) :
    0 ≤ (herglotzCircle T ψ z).re := by
  rw [herglotzCircle_re hψ hz]
  refine integral_nonneg fun φ => ?_
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact mul_nonneg (div_nonneg h1 (sq_nonneg _)) (hψ0 φ)

private lemma differentiableOn_herglotzCircle {T : ℝ} [Fact (0 < T)] {ψ : AddCircle T → ℝ}
    (hψ : Continuous ψ) :
    DifferentiableOn ℂ (herglotzCircle T ψ) (Metric.ball 0 1) := by
  intro z₀ hz₀
  rw [Metric.mem_ball, dist_zero_right] at hz₀
  set δ := (1 - ‖z₀‖) / 2 with hδ_def
  have hδ_pos : 0 < δ := by linarith
  have h_ball_sub : Metric.ball z₀ δ ⊆ Metric.ball 0 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
    linarith
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuousOn
  set C_deriv : ℝ := (2 * M) / δ ^ 2
  have h_deriv : HasDerivAt (herglotzCircle T ψ)
      (∫ φ : AddCircle T,
        (2 * AddCircle.fourier 1 φ / (AddCircle.fourier 1 φ - z₀) ^ 2) * (ψ φ : ℂ)
        ∂AddCircle.haarAddCircle) z₀ := by
    change HasDerivAt (fun z => ∫ φ : AddCircle T,
      ((AddCircle.fourier 1 φ + z) / (AddCircle.fourier 1 φ - z)) * (ψ φ : ℂ)
      ∂AddCircle.haarAddCircle) _ z₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := AddCircle.haarAddCircle)
      (F := fun z φ =>
        ((AddCircle.fourier 1 φ + z) / (AddCircle.fourier 1 φ - z)) * (ψ φ : ℂ))
      (F' := fun z φ =>
        (2 * AddCircle.fourier 1 φ / (AddCircle.fourier 1 φ - z) ^ 2) * (ψ φ : ℂ))
      (Metric.ball_mem_nhds z₀ hδ_pos) ?_ ?_ ?_ ?_ (integrable_const C_deriv) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z₀ hδ_pos] with z hz
      have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using h_ball_sub hz
      have h_ne0 : ∀ φ : AddCircle T, AddCircle.fourier 1 φ - z ≠ 0 := fun φ h0 => by
        have h1 := congrArg norm (sub_eq_zero.mp h0)
        rw [norm_fourier_eq_one] at h1
        linarith
      exact ((Continuous.div ((AddCircle.fourier 1).continuous.add continuous_const)
        ((AddCircle.fourier 1).continuous.sub continuous_const) h_ne0).mul
        (Complex.continuous_ofReal.comp hψ)).aestronglyMeasurable
    · refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      have h_ne0 : ∀ φ : AddCircle T, AddCircle.fourier 1 φ - z₀ ≠ 0 := fun φ h0 => by
        have h1 := congrArg norm (sub_eq_zero.mp h0)
        rw [norm_fourier_eq_one] at h1
        linarith
      exact (Continuous.div ((AddCircle.fourier 1).continuous.add continuous_const)
        ((AddCircle.fourier 1).continuous.sub continuous_const) h_ne0).mul
        (Complex.continuous_ofReal.comp hψ)
    · have h_ne0 : ∀ φ : AddCircle T, (AddCircle.fourier 1 φ - z₀) ^ 2 ≠ 0 := fun φ h0 => by
        have h1 := congrArg norm (sub_eq_zero.mp (sq_eq_zero_iff.mp h0))
        rw [norm_fourier_eq_one] at h1
        linarith
      exact ((Continuous.div (continuous_const.mul (AddCircle.fourier 1).continuous)
        (Continuous.pow ((AddCircle.fourier 1).continuous.sub continuous_const) 2) h_ne0).mul
        (Complex.continuous_ofReal.comp hψ)).aestronglyMeasurable
    · filter_upwards with φ
      intro z hz
      have h_sub_ge : δ ≤ ‖AddCircle.fourier 1 φ - z‖ := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have h1 : ‖AddCircle.fourier 1 φ‖ - ‖z‖ ≤ ‖AddCircle.fourier 1 φ - z‖ :=
          norm_sub_norm_le _ _
        have h2 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
          calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
            _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        rw [norm_fourier_eq_one] at h1
        linarith
      have h_sub_pos : 0 < ‖AddCircle.fourier 1 φ - z‖ := lt_of_lt_of_le hδ_pos h_sub_ge
      have hMφ : ‖(ψ φ : ℂ)‖ ≤ M := by
        simpa [Complex.norm_real] using hM φ (Set.mem_univ φ)
      rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, norm_fourier_eq_one, mul_one,
        norm_pow]
      calc (2 / ‖AddCircle.fourier 1 φ - z‖ ^ 2) * ‖(ψ φ : ℂ)‖
        _ ≤ (2 / δ ^ 2) * M := by gcongr
        _ = C_deriv := by ring
    · filter_upwards with φ
      intro z hz
      have h_sub_ne : AddCircle.fourier 1 φ - z ≠ 0 := by
        have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using h_ball_sub hz
        intro h0
        have h1 := congrArg norm (sub_eq_zero.mp h0)
        rw [norm_fourier_eq_one] at h1
        linarith
      have h_num : HasDerivAt (fun w : ℂ => AddCircle.fourier 1 φ + w) 1 z :=
        (hasDerivAt_id z).const_add _
      have h_den : HasDerivAt (fun w : ℂ => AddCircle.fourier 1 φ - w) (-1) z :=
        (hasDerivAt_id z).const_sub _
      have h_q := (h_num.div h_den h_sub_ne).mul_const (ψ φ : ℂ)
      convert h_q using 1
      ring_nf
  exact h_deriv.differentiableAt.differentiableWithinAt

private lemma integral_poisson_circle_eq_one {T : ℝ} [Fact (0 < T)] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : AddCircle T) :
    ∫ φ : AddCircle T, (1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2
      ∂AddCircle.haarAddCircle = 1 := by
  set z : ℂ := (r : ℂ) * AddCircle.fourier 1 θ
  have hz_norm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_fourier_eq_one, mul_one]
  have hz1 : ‖z‖ < 1 := hz_norm ▸ hr1
  have h_re : (herglotzCircle T (fun _ => (1 : ℝ)) z).re =
      ∫ φ : AddCircle T, (1 - r ^ 2) / ‖AddCircle.fourier 1 φ - z‖ ^ 2
        ∂AddCircle.haarAddCircle := by
    rw [herglotzCircle_re continuous_const hz1]
    simp [hz_norm]
  rw [← h_re]
  have h_herg_eq : herglotzCircle T (fun _ => (1 : ℝ)) z = 1 := by
    simp only [herglotzCircle, Complex.ofReal_one, mul_one]
    have h_tsum : ∀ φ : AddCircle T,
        (AddCircle.fourier 1 φ + z) / (AddCircle.fourier 1 φ - z) =
          1 + 2 * ∑' n : ℕ, (r : ℂ) ^ (n + 1) * (AddCircle.fourier 1 θ) ^ (n + 1) *
            AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) φ := by
      intro φ
      set u : ℂ := z * AddCircle.fourier (-1) φ
      have hu_norm : ‖u‖ = r := by
        rw [norm_mul, hz_norm, norm_fourier_eq_one, mul_one]
      have hu1 : ‖u‖ < 1 := hu_norm ▸ hr1
      have h_geom : (1 - u)⁻¹ = ∑' n : ℕ, u ^ n := (tsum_geometric_of_norm_lt_one hu1).symm
      have h_w_ne : AddCircle.fourier 1 φ ≠ 0 := by
        rw [← norm_pos_iff, norm_fourier_eq_one]
        exact zero_lt_one
      have h_inv_w : (AddCircle.fourier 1 φ)⁻¹ = AddCircle.fourier (-1) φ := by
        rw [← one_div, div_eq_iff h_w_ne, ← AddCircle.fourier_add]
        simp
      have h_w_sub_z_ne : AddCircle.fourier 1 φ - z ≠ 0 := by
        intro h0
        have := congrArg norm (sub_eq_zero.mp h0)
        rw [norm_fourier_eq_one, hz_norm] at this
        linarith
      have h_sub_ne : 1 - u ≠ 0 := by
        intro h0
        have := congrArg norm (sub_eq_zero.mp h0)
        rw [norm_one] at this
        linarith
      have h_alg : (AddCircle.fourier 1 φ + z) / (AddCircle.fourier 1 φ - z) =
          1 + 2 * (u * (1 - u)⁻¹) := by
        have hu_eq : u = z / AddCircle.fourier 1 φ := by
          rw [div_eq_mul_inv, h_inv_w]
        rw [hu_eq]
        field_simp [h_w_ne, h_w_sub_z_ne]
        ring
      rw [h_alg, h_geom, ← tsum_mul_left]
      congr 3
      funext n
      have h_pow : AddCircle.fourier (-1) φ ^ (n + 1) = AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) φ := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ih, ← AddCircle.fourier_add]
          congr 2
      calc u * u ^ n = u ^ (n + 1) := by rw [pow_succ']
        _ = (z * AddCircle.fourier (-1) φ) ^ (n + 1) := rfl
        _ = z ^ (n + 1) * AddCircle.fourier (-1) φ ^ (n + 1) := mul_pow _ _ _
        _ = (r : ℂ) ^ (n + 1) * (AddCircle.fourier 1 θ) ^ (n + 1) *
              AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) φ := by
            rw [h_pow, mul_pow]
    have h_int_eq : ∫ φ : AddCircle T,
        (AddCircle.fourier 1 φ + z) / (AddCircle.fourier 1 φ - z) ∂AddCircle.haarAddCircle =
        ∫ φ : AddCircle T,
          (1 + 2 * ∑' n : ℕ, (r : ℂ) ^ (n + 1) * (AddCircle.fourier 1 θ) ^ (n + 1) *
            AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) φ) ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae (Filter.Eventually.of_forall h_tsum)
    rw [h_int_eq, integral_add (integrable_const 1), integral_const_mul]
    · have h_tsum_int : ∫ φ : AddCircle T,
          (∑' n : ℕ, (r : ℂ) ^ (n + 1) * (AddCircle.fourier 1 θ) ^ (n + 1) *
            AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) φ) ∂AddCircle.haarAddCircle =
          ∑' n : ℕ, ∫ φ : AddCircle T,
            ((r : ℂ) ^ (n + 1) * (AddCircle.fourier 1 θ) ^ (n + 1) *
              AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) φ) ∂AddCircle.haarAddCircle := by
        refine integral_tsum ?_ ?_
        · intro n
          exact ((continuous_const.mul (AddCircle.fourier _).continuous).aestronglyMeasurable)
        · have h_bound : ∀ n : ℕ,
              ∫⁻ φ : AddCircle T, ‖(r : ℂ) ^ (n + 1) * (AddCircle.fourier 1 θ) ^ (n + 1) *
                AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) φ‖ₑ ∂AddCircle.haarAddCircle =
              ENNReal.ofReal (r ^ (n + 1)) := by
            intro n
            have h_nrm : ∀ φ : AddCircle T,
                ‖(r : ℂ) ^ (n + 1) * (AddCircle.fourier 1 θ) ^ (n + 1) *
                  AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) φ‖ₑ = ENNReal.ofReal (r ^ (n + 1)) := by
              intro φ
              rw [← ofReal_norm, norm_mul, norm_mul, norm_pow, norm_pow,
                norm_fourier_eq_one, norm_fourier_eq_one, one_pow, mul_one, mul_one,
                Complex.norm_real, Real.norm_of_nonneg hr0]
            simp_rw [h_nrm, lintegral_const, measure_univ, mul_one]
          simp_rw [h_bound]
          have h_sum : Summable fun n : ℕ => r ^ (n + 1) :=
            (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
          have h_lt : (∑' n : ℕ, ENNReal.ofReal (r ^ (n + 1))) < ∞ := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hr0 (n + 1)) h_sum]
            exact ENNReal.ofReal_lt_top
          exact h_lt.ne
      rw [h_tsum_int]
      have h_each_zero : ∀ n : ℕ,
          ∫ φ : AddCircle T,
            ((r : ℂ) ^ (n + 1) * (AddCircle.fourier 1 θ) ^ (n + 1) *
              AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) φ) ∂AddCircle.haarAddCircle = 0 := by
        intro n
        rw [integral_const_mul]
        have h_fourier_zero :
            ∫ φ : AddCircle T, AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) φ
              ∂AddCircle.haarAddCircle = 0 := by
          have h_orth := AddCircle.orthonormal_fourier (T := T)
          have h_ne' : (0 : ℤ) ≠ -((n + 1 : ℕ) : ℤ) := by omega
          have h_in := (orthonormal_iff_ite.mp h_orth) 0 (-((n + 1 : ℕ) : ℤ))
          simp only [h_ne', ↓reduceIte] at h_in
          rw [ContinuousMap.inner_toLp (@AddCircle.haarAddCircle T _)
            (AddCircle.fourier 0) (AddCircle.fourier (-((n + 1 : ℕ) : ℤ)))] at h_in
          simpa using h_in
        rw [h_fourier_zero, mul_zero]
      simp_rw [h_each_zero]
      simp
    · refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      refine Continuous.mul continuous_const ?_
      have h_unif : TendstoUniformly (fun N : ℕ => fun φ : AddCircle T =>
          ∑ n ∈ Finset.range N, (r : ℂ) ^ (n + 1) * (AddCircle.fourier 1 θ) ^ (n + 1) *
            AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) φ)
          (fun φ : AddCircle T => ∑' n : ℕ, (r : ℂ) ^ (n + 1) * (AddCircle.fourier 1 θ) ^ (n + 1) *
            AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) φ) atTop := by
        refine tendstoUniformly_tsum_nat (u := fun n => r ^ (n + 1)) ?_ ?_
        · exact (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
        · intro n φ
          rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_fourier_eq_one, norm_fourier_eq_one,
            one_pow, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact h_unif.continuous (Filter.Frequently.of_forall fun N => by fun_prop)
  rw [h_herg_eq, Complex.one_re]

private lemma norm_sub_mul_fourier_ge {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    {r : ℝ} (hr0 : 1 / 2 ≤ r) (_hr1 : r ≤ 1) :
    (1 / 2 : ℝ) * ‖w - z‖ ^ 2 ≤ ‖w - (r : ℂ) * z‖ ^ 2 := by
  have hz_ne : z ≠ 0 := by rw [← norm_pos_iff, hz]; exact zero_lt_one
  have hwz_norm : ‖w / z‖ = 1 := by rw [norm_div, hw, hz, div_one]
  set u := w / z
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hwz_norm
    rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    linarith
  have h_eq1 : ‖w - z‖ ^ 2 = ‖u - 1‖ ^ 2 := by
    have : w - z = z * (u - 1) := by dsimp [u]; field_simp [hz_ne]
    rw [this, norm_mul, hz, one_mul]
  have h_eq2 : ‖w - (r : ℂ) * z‖ ^ 2 = ‖u - (r : ℂ)‖ ^ 2 := by
    have : w - (r : ℂ) * z = z * (u - (r : ℂ)) := by dsimp [u]; field_simp [hz_ne]
    rw [this, norm_mul, hz, one_mul]
  rw [h_eq1, h_eq2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.ofReal_re, Complex.ofReal_im]
  have h_diff : (u.re - r) * (u.re - r) + u.im * u.im - r * ((u.re - 1) * (u.re - 1) + u.im * u.im) =
      (1 - r) ^ 2 := by
    nlinarith [hu_sq]
  have h_nonneg : 0 ≤ (1 - r) ^ 2 := sq_nonneg _
  have h_ge : r * ((u.re - 1) * (u.re - 1) + u.im * u.im) ≤ (u.re - r) * (u.re - r) + u.im * u.im := by
    linarith
  have h_u1_nonneg : 0 ≤ (u.re - 1) * (u.re - 1) + u.im * u.im := by nlinarith
  nlinarith

private lemma exists_r_herglotzCircle_re_ge {T : ℝ} [Fact (0 < T)] {ψ : AddCircle T → ℝ}
    (hψ : Continuous ψ) {K : Set (AddCircle T)} {c : ℝ} (hKc : ∀ θ ∈ K, c ≤ ψ θ) :
    ∃ r ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ θ ∈ K, c - 1 ≤ (herglotzCircle T ψ (r * AddCircle.fourier 1 θ)).re := by
  have h_unif : UniformContinuous ψ := CompactSpace.uniformContinuous_of_continuous hψ
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp h_unif (1 / 2) (by norm_num)
  have h_toCircle_inj : Function.Injective (AddCircle.fourier 1 : AddCircle T → ℂ) := by
    intro a b hab
    rw [AddCircle.fourier_one, AddCircle.fourier_one] at hab
    exact AddCircle.injective_toCircle (Fact.out : 0 < T).ne' (Subtype.coe_injective hab)
  have h_comp : IsCompact {p : AddCircle T × AddCircle T | δ ≤ dist p.1 p.2} :=
    (isCompact_univ.prod isCompact_univ).of_isClosed_subset
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
      (fun p _ => ⟨Set.mem_univ p.1, Set.mem_univ p.2⟩)
  have h_dist_pos : ∀ p ∈ {p : AddCircle T × AddCircle T | δ ≤ dist p.1 p.2},
      0 < ‖AddCircle.fourier 1 p.1 - AddCircle.fourier 1 p.2‖ := by
    intro p hp
    rw [norm_pos_iff, sub_ne_zero]
    intro h_eq
    have hp_eq := h_toCircle_inj h_eq
    have h_dist : δ ≤ dist p.1 p.2 := hp
    rw [hp_eq, dist_self] at h_dist
    linarith
  obtain ⟨m, hm_pos, hm_le⟩ : ∃ m > 0, ∀ φ θ : AddCircle T, δ ≤ dist φ θ →
      m ≤ ‖AddCircle.fourier 1 φ - AddCircle.fourier 1 θ‖ := by
    by_cases h_ne : ({p : AddCircle T × AddCircle T | δ ≤ dist p.1 p.2}).Nonempty
    · obtain ⟨p₀, hp₀, hp₀_min⟩ := h_comp.exists_isMinOn h_ne
        (((AddCircle.fourier 1).continuous.comp continuous_fst).sub
          ((AddCircle.fourier 1).continuous.comp continuous_snd)).norm.continuousOn
      have h_min : ∀ φ θ : AddCircle T, δ ≤ dist φ θ →
          ‖AddCircle.fourier 1 p₀.1 - AddCircle.fourier 1 p₀.2‖ ≤
            ‖AddCircle.fourier 1 φ - AddCircle.fourier 1 θ‖ :=
        fun φ θ hφθ => hp₀_min (show (φ, θ) ∈ {p : AddCircle T × AddCircle T | δ ≤ dist p.1 p.2} from hφθ)
      exact ⟨‖AddCircle.fourier 1 p₀.1 - AddCircle.fourier 1 p₀.2‖, h_dist_pos p₀ hp₀, h_min⟩
    · refine ⟨1, zero_lt_one, fun φ θ hφθ => False.elim (h_ne ⟨⟨φ, θ⟩, hφθ⟩)⟩
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0 (Set.mem_univ 0))
  set ε_r : ℝ := min (1 / 2) (m ^ 2 / (8 * (2 * M + 1)))
  have hε_pos : 0 < ε_r := lt_min (by norm_num) (by positivity)
  set r : ℝ := max (1 / 2) (1 - ε_r)
  have hr_ge : 1 / 2 ≤ r := le_max_left _ _
  have hr_lt : r < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨r, ⟨hr_ge, hr_lt⟩, fun θ hθ => ?_⟩
  have hr_pos : 0 ≤ r := by linarith
  have hz_norm : ‖(r : ℂ) * AddCircle.fourier 1 θ‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos, norm_fourier_eq_one, mul_one]
  have hz1 : ‖(r : ℂ) * AddCircle.fourier 1 θ‖ < 1 := by rw [hz_norm]; exact hr_lt
  rw [herglotzCircle_re hψ hz1]
  simp only [hz_norm]
  have h_one := integral_poisson_circle_eq_one hr_pos hr_lt θ
  have h_1mr_sq : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr (by nlinarith)
  have h_diff : ∫ φ : AddCircle T,
      ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * (ψ θ - ψ φ)
      ∂AddCircle.haarAddCircle ≤ 1 := by
    have h_pt : ∀ φ : AddCircle T,
        ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * |ψ θ - ψ φ| ≤
          ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * (1 / 2) +
          (1 - r ^ 2) / ((1 / 2) * m ^ 2) * (2 * M) := by
      intro φ
      have h_k_nonneg : 0 ≤ (1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2 :=
        div_nonneg h_1mr_sq (sq_nonneg _)
      by_cases h_near : dist φ θ < δ
      · have h_val : |ψ θ - ψ φ| ≤ 1 / 2 := by
          rw [← Real.dist_eq, dist_comm]
          exact (hδ h_near).le
        have h1 : ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) *
            |ψ θ - ψ φ| ≤
            ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * (1 / 2) :=
          mul_le_mul_of_nonneg_left h_val h_k_nonneg
        have h2 : 0 ≤ (1 - r ^ 2) / ((1 / 2) * m ^ 2) * (2 * M) := by positivity
        exact le_add_of_le_of_nonneg h1 h2
      · have h_far : δ ≤ dist φ θ := not_lt.mp h_near
        have h_den : (1 / 2 : ℝ) * m ^ 2 ≤
            ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2 := by
          have h1 := norm_sub_mul_fourier_ge (norm_fourier_eq_one 1 φ) (norm_fourier_eq_one 1 θ)
            hr_ge hr_lt.le
          have h2 : m ^ 2 ≤ ‖AddCircle.fourier 1 φ - AddCircle.fourier 1 θ‖ ^ 2 :=
            pow_le_pow_left₀ hm_pos.le (hm_le φ θ h_far) 2
          linarith
        have h_k_le : (1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2 ≤
            (1 - r ^ 2) / ((1 / 2) * m ^ 2) :=
          div_le_div_of_nonneg_left h_1mr_sq (by positivity) h_den
        have h_val : |ψ θ - ψ φ| ≤ 2 * M := by
          have hθM : |ψ θ| ≤ M := hM θ (Set.mem_univ θ)
          have hφM : |ψ φ| ≤ M := hM φ (Set.mem_univ φ)
          calc |ψ θ - ψ φ| ≤ |ψ θ| + |ψ φ| := abs_sub _ _
            _ ≤ M + M := add_le_add hθM hφM
            _ = 2 * M := by ring
        have h1 : ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) *
            |ψ θ - ψ φ| ≤ (1 - r ^ 2) / ((1 / 2) * m ^ 2) * (2 * M) :=
          mul_le_mul h_k_le h_val (abs_nonneg _) (div_nonneg h_1mr_sq (by positivity))
        have h2 : 0 ≤ ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) *
            (1 / 2) := mul_nonneg h_k_nonneg (by norm_num)
        linarith
    have h_cont_k : Continuous fun φ : AddCircle T =>
        (1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2 := by
      refine continuous_const.div (Continuous.pow ?_ 2) fun φ h0 => ?_
      · exact ((AddCircle.fourier 1).continuous.sub continuous_const).norm
      · have h_sub_zero : AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ = 0 := by
          rw [← norm_eq_zero]
          exact sq_eq_zero_iff.mp h0
        have h1 := congrArg norm (sub_eq_zero.mp h_sub_zero)
        rw [norm_fourier_eq_one, hz_norm] at h1
        linarith
    have h_int_left : Integrable (fun φ : AddCircle T =>
        ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * (ψ θ - ψ φ))
        AddCircle.haarAddCircle :=
      (h_cont_k.mul (continuous_const.sub hψ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h_int_right : Integrable (fun φ : AddCircle T =>
        ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * (1 / 2) +
          (1 - r ^ 2) / ((1 / 2) * m ^ 2) * (2 * M))
        AddCircle.haarAddCircle :=
      ((h_cont_k.mul continuous_const).add continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h_mono := integral_mono h_int_left h_int_right fun φ => by
      have h_le : ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) *
          (ψ θ - ψ φ) ≤
          ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) *
          |ψ θ - ψ φ| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg (by nlinarith) (sq_nonneg _))
      exact h_le.trans (h_pt φ)
    have h_int_half : Integrable (fun φ : AddCircle T =>
        ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * (1 / 2 : ℝ))
        AddCircle.haarAddCircle :=
      (h_cont_k.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add h_int_half (integrable_const _),
      integral_mul_const, h_one, integral_const] at h_mono
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at h_mono
    have h_tail_le : (1 - r ^ 2) / ((1 / 2) * m ^ 2) * (2 * M) ≤ 1 / 2 := by
      have h_1mr : 1 - r ≤ m ^ 2 / (8 * (2 * M + 1)) := by
        have := le_max_right (1 / 2 : ℝ) (1 - ε_r)
        have := min_le_right (1 / 2 : ℝ) (m ^ 2 / (8 * (2 * M + 1)))
        linarith
      have h_1mr2 : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
      have h_1mr_sq_le : 1 - r ^ 2 ≤ 2 * (m ^ 2 / (8 * (2 * M + 1))) :=
        h_1mr2.trans (mul_le_mul_of_nonneg_left h_1mr (by norm_num))
      calc (1 - r ^ 2) / ((1 / 2) * m ^ 2) * (2 * M)
        _ ≤ (2 * (m ^ 2 / (8 * (2 * M + 1)))) / ((1 / 2) * m ^ 2) * (2 * M) := by
            gcongr
        _ = M / (2 * M + 1) := by field_simp [hm_pos.ne']; ring
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    linarith
  have h_split : ψ θ - ∫ φ : AddCircle T,
      ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * ψ φ
      ∂AddCircle.haarAddCircle =
      ∫ φ : AddCircle T,
        ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * (ψ θ - ψ φ)
      ∂AddCircle.haarAddCircle := by
    have h_cont_k : Continuous fun φ : AddCircle T =>
        (1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2 := by
      refine continuous_const.div (Continuous.pow ?_ 2) fun φ h0 => ?_
      · exact ((AddCircle.fourier 1).continuous.sub continuous_const).norm
      · have h_sub_zero := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
        have h1 := congrArg norm h_sub_zero
        rw [norm_fourier_eq_one, hz_norm] at h1
        linarith
    have h_eq : (fun φ : AddCircle T =>
        ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * (ψ θ - ψ φ)) =
        fun φ =>
          ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * ψ θ -
          ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * ψ φ := by
      ext φ; ring
    have h_int_θ : Integrable (fun φ : AddCircle T =>
        ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * ψ θ)
        AddCircle.haarAddCircle :=
      (h_cont_k.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h_int_φ : Integrable (fun φ : AddCircle T =>
        ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * ψ φ)
        AddCircle.haarAddCircle :=
      (h_cont_k.mul hψ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h_eq' : (fun φ : AddCircle T =>
        ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) * ψ θ) =
        fun φ => ψ θ * ((1 - r ^ 2) / ‖AddCircle.fourier 1 φ - (r : ℂ) * AddCircle.fourier 1 θ‖ ^ 2) := by
      ext φ; ring
    rw [h_eq, integral_sub h_int_θ h_int_φ, h_eq',
      integral_const_mul (μ := AddCircle.haarAddCircle) (ψ θ), h_one, mul_one]
  linarith [hKc θ hθ]

end HerglotzCircle

section MainTheorem

private lemma norm_div_one_add_le_one {w : ℂ} (hw : 0 ≤ w.re) :
    ‖w / (1 + w)‖ ≤ 1 := by
  have h1_pos : 0 < (1 + w).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have h1_ne : 1 + w ≠ 0 := fun h => by rw [h, Complex.zero_re] at h1_pos; linarith
  rw [norm_div, div_le_one (norm_pos_iff.mpr h1_ne)]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
  nlinarith

private lemma norm_div_one_add_le_norm {w : ℂ} (hw : 0 ≤ w.re) :
    ‖w / (1 + w)‖ ≤ ‖w‖ := by
  have h_re : 1 ≤ (1 + w).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have h_norm : 1 ≤ ‖1 + w‖ := h_re.trans (Complex.re_le_norm _)
  rw [norm_div]
  exact div_le_self (norm_nonneg w) h_norm

/-- **F. and M. Riesz Theorem** (`Q3527067`), with respect to `AddCircle.haarAddCircle`:
every finite complex Borel measure `μ` on `AddCircle T` (`0 < T`) whose negative
Fourier-Stieltjes coefficients vanish (`∫ e^{i n θ} dμ = 0` for all `n ≥ 1`) is absolutely
continuous with respect to `AddCircle.haarAddCircle`. -/
theorem absolutelyContinuous_haarAddCircle {T : ℝ} [Fact (0 < T)]
    (μ : ComplexMeasure (AddCircle T))
    (h_vanish : ∀ n : ℕ, 1 ≤ n →
      ∫ᵛ θ, AddCircle.fourier (n : ℤ) θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] = 0) :
    μ ≪ᵥ (AddCircle.haarAddCircle (T := T)).toENNRealVectorMeasure := by
  have : IsFiniteMeasure μ.variation := isFiniteMeasure_variation μ
  refine absolutelyContinuous_of_compact_eq_zero μ fun K hK_comp hK_haar => ?_
  by_cases hK_ne : K = ∅
  · subst hK_ne; simp
  have hK_nonempty : K.Nonempty := Set.ne_empty_iff_nonempty.mp hK_ne
  have h_toCircle_inj : Function.Injective (AddCircle.fourier 1 : AddCircle T → ℂ) := by
    intro a b hab
    rw [AddCircle.fourier_one, AddCircle.fourier_one] at hab
    exact AddCircle.injective_toCircle (Fact.out : 0 < T).ne' (Subtype.coe_injective hab)
  have h_step : ∀ k : ℕ, 2 ≤ k → ∃ (V : Set (AddCircle T)) (ψ : AddCircle T → ℝ) (r : ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ Metric.thickening (1 / (k : ℝ)) K ∧
      Continuous ψ ∧ (∀ θ, 0 ≤ ψ θ) ∧ (∀ θ ∈ K, (k : ℝ) ≤ ψ θ) ∧
      (∀ θ ∉ V, ψ θ = 0) ∧
      (∫ φ : AddCircle T, ψ φ ∂AddCircle.haarAddCircle ≤ 1 / (2 * (k : ℝ))) ∧
      r ∈ Set.Ico (1 / 2 : ℝ) 1 ∧
      (∀ θ ∈ K, (k : ℝ) - 1 ≤ (herglotzCircle T ψ (r * AddCircle.fourier 1 θ)).re) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := by positivity
    have hε_lt : AddCircle.haarAddCircle K < 1 / (2 * (k : ℝ≥0∞) ^ 2) := by
      rw [hK_haar]
      have h_ne : (2 * (k : ℝ≥0∞) ^ 2) ≠ ∞ := by
        have hk_ne : (k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top k
        exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top hk_ne)
      exact ENNReal.div_pos one_ne_zero h_ne
    obtain ⟨U, hKU, hU_open, hU_lt⟩ := K.exists_isOpen_lt_of_lt _ hε_lt
    set V := U ∩ Metric.thickening (1 / (k : ℝ)) K
    have hV_open : IsOpen V := hU_open.inter Metric.isOpen_thickening
    have hKV : K ⊆ V := Set.subset_inter hKU (Metric.self_subset_thickening (by positivity) K)
    have hV_sub : V ⊆ Metric.thickening (1 / (k : ℝ)) K := Set.inter_subset_right
    have hV_haar : AddCircle.haarAddCircle V ≤ 1 / (2 * (k : ℝ≥0∞) ^ 2) :=
      (measure_mono Set.inter_subset_left).trans hU_lt.le
    have hVc_ne : Vᶜ.Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      intro h_empty
      have hV_univ : V = Set.univ := Set.compl_empty_iff.mp h_empty
      rw [hV_univ, measure_univ] at hV_haar
      have h_gt : (1 : ℝ≥0∞) < 2 * (k : ℝ≥0∞) ^ 2 := by
        have hk2 : (2 : ℝ≥0∞) ≤ k := by exact_mod_cast hk
        calc (1 : ℝ≥0∞) < 2 * 2 ^ 2 := by norm_num
          _ ≤ 2 * (k : ℝ≥0∞) ^ 2 := by gcongr
      have : (1 : ℝ≥0∞) ≤ 1 / (2 * (k : ℝ≥0∞) ^ 2) := hV_haar
      rw [one_div, ENNReal.le_inv_iff_le_inv, inv_one] at this
      exact not_le_of_gt h_gt (by simpa using this)
    set χ : AddCircle T → ℝ := fun θ =>
      Metric.infDist θ Vᶜ / (Metric.infDist θ K + Metric.infDist θ Vᶜ)
    have h_den_pos : ∀ θ : AddCircle T, 0 < Metric.infDist θ K + Metric.infDist θ Vᶜ := by
      intro θ
      have h1 : 0 ≤ Metric.infDist θ K := Metric.infDist_nonneg
      have h2 : 0 ≤ Metric.infDist θ Vᶜ := Metric.infDist_nonneg
      by_contra h_le
      have h_eq0 : Metric.infDist θ K + Metric.infDist θ Vᶜ = 0 := le_antisymm (not_lt.mp h_le) (add_nonneg h1 h2)
      have hK0 : Metric.infDist θ K = 0 := by linarith
      have hV0 : Metric.infDist θ Vᶜ = 0 := by linarith
      have h_inK : θ ∈ K := (hK_comp.isClosed.mem_iff_infDist_zero hK_nonempty).mpr hK0
      have h_inVc : θ ∈ Vᶜ := (hV_open.isClosed_compl.mem_iff_infDist_zero hVc_ne).mpr hV0
      exact h_inVc (hKV h_inK)
    have hχ_cont : Continuous χ :=
      (Metric.continuous_infDist_pt Vᶜ).div
        ((Metric.continuous_infDist_pt K).add (Metric.continuous_infDist_pt Vᶜ))
        fun θ => (h_den_pos θ).ne'
    have hχ_le_one : ∀ θ, χ θ ≤ 1 := fun θ => by
      dsimp [χ]
      rw [div_le_one (h_den_pos θ)]
      linarith [Metric.infDist_nonneg (x := θ) (s := K)]
    have hχ_nonneg : ∀ θ, 0 ≤ χ θ := fun θ =>
      div_nonneg Metric.infDist_nonneg (h_den_pos θ).le
    have hχ_K : ∀ θ ∈ K, χ θ = 1 := fun θ hθ => by
      have hK0 : Metric.infDist θ K = 0 := Metric.infDist_zero_of_mem hθ
      have hpos : 0 < Metric.infDist θ Vᶜ := by linarith [h_den_pos θ]
      dsimp [χ]
      rw [hK0, zero_add, div_self hpos.ne']
    have hχ_Vc : ∀ θ ∉ V, χ θ = 0 := fun θ hθ => by
      have hV0 : Metric.infDist θ Vᶜ = 0 := Metric.infDist_zero_of_mem hθ
      dsimp [χ]
      rw [hV0, zero_div]
    set ψ : AddCircle T → ℝ := fun θ => (k : ℝ) * χ θ
    have hψ_cont : Continuous ψ := continuous_const.mul hχ_cont
    have hψ_nonneg : ∀ θ, 0 ≤ ψ θ := fun θ => mul_nonneg hk_pos.le (hχ_nonneg θ)
    have hψ_K : ∀ θ ∈ K, (k : ℝ) ≤ ψ θ := fun θ hθ => by
      dsimp [ψ]; rw [hχ_K θ hθ, mul_one]
    have hψ_Vc : ∀ θ ∉ V, ψ θ = 0 := fun θ hθ => by
      dsimp [ψ]; rw [hχ_Vc θ hθ, mul_zero]
    have hψ_int : ∫ φ : AddCircle T, ψ φ ∂AddCircle.haarAddCircle ≤ 1 / (2 * (k : ℝ)) := by
      have h_le_ind : ∀ φ : AddCircle T, ψ φ ≤ V.indicator (fun _ => (k : ℝ)) φ := by
        intro φ
        by_cases hφ : φ ∈ V
        · rw [Set.indicator_of_mem hφ]
          dsimp [ψ]
          nlinarith [hχ_le_one φ]
        · rw [Set.indicator_of_notMem hφ, hψ_Vc φ hφ]
      have h_int_ψ : Integrable ψ AddCircle.haarAddCircle :=
        hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h_int_ind : Integrable (V.indicator (fun _ => (k : ℝ))) AddCircle.haarAddCircle :=
        (integrable_const _).indicator hV_open.measurableSet
      have h_mono := integral_mono h_int_ψ h_int_ind h_le_ind
      rw [integral_indicator hV_open.measurableSet, setIntegral_const, smul_eq_mul,
        Measure.real_def] at h_mono
      have h_haar_real : (AddCircle.haarAddCircle V).toReal ≤ 1 / (2 * (k : ℝ) ^ 2) := by
        have h_toReal := ENNReal.toReal_mono (by finiteness) hV_haar
        simpa using h_toReal
      calc ∫ φ : AddCircle T, ψ φ ∂AddCircle.haarAddCircle
        _ ≤ (AddCircle.haarAddCircle V).toReal * (k : ℝ) := h_mono
        _ ≤ (1 / (2 * (k : ℝ) ^ 2)) * (k : ℝ) := by gcongr
        _ = 1 / (2 * (k : ℝ)) := by field_simp [hk_pos.ne']
    obtain ⟨r, hr_mem, hr_ge⟩ := exists_r_herglotzCircle_re_ge hψ_cont hψ_K
    exact ⟨V, ψ, r, hV_open, hKV, hV_sub, hψ_cont, hψ_nonneg, hψ_K, hψ_Vc, hψ_int, hr_mem, hr_ge⟩
  choose V ψ r hV_open hKV hV_sub hψ_cont hψ_nonneg hψ_K hψ_Vc hψ_int hr_mem hr_ge using h_step
  let G : ℕ → ℂ → ℂ := fun k z =>
    if hk : 2 ≤ k then
      herglotzCircle T (ψ k hk) ((r k hk : ℂ) * z) /
        (1 + herglotzCircle T (ψ k hk) ((r k hk : ℂ) * z))
    else 0
  let g : ℕ → AddCircle T → ℂ := fun k θ => G k (AddCircle.fourier 1 θ)
  have hg_norm_le : ∀ k ≥ 2, ∀ θ : AddCircle T, ‖g k θ‖ ≤ 1 := by
    intro k hk θ
    simp only [g, G, hk, ↓reduceDIte]
    refine norm_div_one_add_le_one (herglotzCircle_re_nonneg (hψ_cont k hk) (hψ_nonneg k hk) ?_)
    have h_f1 : ‖AddCircle.fourier 1 θ‖ = 1 := norm_fourier_eq_one 1 θ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hr_mem k hk).1]),
      h_f1, mul_one]
    exact (hr_mem k hk).2
  have hg_cont : ∀ k, Continuous (g k) := by
    intro k
    by_cases hk : 2 ≤ k
    · have h_ball : ∀ θ : AddCircle T,
          (r k hk : ℂ) * AddCircle.fourier 1 θ ∈ Metric.ball (0 : ℂ) 1 := by
        intro θ
        have h_f1 : ‖AddCircle.fourier 1 θ‖ = 1 := norm_fourier_eq_one 1 θ
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [(hr_mem k hk).1]), h_f1, mul_one]
        exact (hr_mem k hk).2
      have h_herg_cont : Continuous fun θ : AddCircle T =>
          herglotzCircle T (ψ k hk) ((r k hk : ℂ) * AddCircle.fourier 1 θ) :=
        (differentiableOn_herglotzCircle (hψ_cont k hk)).continuousOn.comp_continuous
          (continuous_const.mul (AddCircle.fourier 1).continuous) h_ball
      have h_den_ne : ∀ θ : AddCircle T,
          1 + herglotzCircle T (ψ k hk) ((r k hk : ℂ) * AddCircle.fourier 1 θ) ≠ 0 := by
        intro θ h0
        have h_norm_lt : ‖(r k hk : ℂ) * AddCircle.fourier 1 θ‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using h_ball θ
        have h_re := herglotzCircle_re_nonneg (hψ_cont k hk) (hψ_nonneg k hk) h_norm_lt
        have h_add_re : (1 + herglotzCircle T (ψ k hk) ((r k hk : ℂ) * AddCircle.fourier 1 θ)).re = 0 := by
          rw [h0, Complex.zero_re]
        simp only [Complex.add_re, Complex.one_re] at h_add_re
        linarith
      refine (h_herg_cont.div (continuous_const.add h_herg_cont) h_den_ne).congr fun θ => ?_
      simp [g, G, hk]
    · refine continuous_zero.congr fun θ => ?_
      simp [g, G, hk]
  have hg_K_lim : ∀ θ ∈ K, Tendsto (fun k => g k θ) atTop (𝓝 1) := by
    intro θ hθ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N 2, fun k hk => ?_⟩
    have hk2 : 2 ≤ k := le_of_max_le_right hk
    have hkN : N ≤ k := le_of_max_le_left hk
    simp only [g, G, hk2, ↓reduceDIte, dist_eq_norm, norm_sub_rev]
    set w := herglotzCircle T (ψ k hk2) ((r k hk2 : ℂ) * AddCircle.fourier 1 θ)
    have hw_re : (k : ℝ) - 1 ≤ w.re := hr_ge k hk2 θ hθ
    have h1w_re : (k : ℝ) ≤ (1 + w).re := by
      simp only [Complex.add_re, Complex.one_re]; linarith
    have h1w_pos : 0 < (1 + w).re := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have h1w_ne : 1 + w ≠ 0 := fun h => by rw [h, Complex.zero_re] at h1w_pos; linarith
    have h_eq : 1 - w / (1 + w) = 1 / (1 + w) := by field_simp [h1w_ne]; ring
    rw [h_eq, norm_div, norm_one]
    have h1w_norm : (k : ℝ) ≤ ‖1 + w‖ := h1w_re.trans (Complex.re_le_norm _)
    have hk_pos : (0 : ℝ) < k := by positivity
    calc 1 / ‖1 + w‖ ≤ 1 / (k : ℝ) := div_le_div_of_nonneg_left zero_le_one hk_pos h1w_norm
      _ ≤ 1 / (N : ℝ) := by
          have hN_pos : (0 : ℝ) < N := lt_trans (by positivity) hN
          exact div_le_div_of_nonneg_left zero_le_one hN_pos (Nat.cast_le.mpr hkN)
      _ < ε := by
          rw [div_lt_iff₀ (lt_trans (by positivity) hN)]
          rw [div_lt_iff₀ hε] at hN
          linarith
  have hg_Kc_lim : ∀ θ ∉ K, Tendsto (fun k => g k θ) atTop (𝓝 0) := by
    intro θ hθ
    have hδ_pos : 0 < Metric.infDist θ K := by
      by_contra h_le
      have h0 : Metric.infDist θ K = 0 := le_antisymm (not_lt.mp h_le) Metric.infDist_nonneg
      exact hθ ((hK_comp.isClosed.mem_iff_infDist_zero hK_nonempty).mpr h0)
    set δ := Metric.infDist θ K / 2
    have hδ2_pos : 0 < δ := by positivity
    have h_comp_far : IsCompact {φ : AddCircle T | δ ≤ dist φ θ} :=
      isCompact_univ.of_isClosed_subset
        (isClosed_le continuous_const (continuous_id.dist continuous_const))
        (Set.subset_univ _)
    have hm_ex : ∃ m > 0, ∀ φ : AddCircle T, δ ≤ dist φ θ →
        m ≤ ‖AddCircle.fourier 1 φ - AddCircle.fourier 1 θ‖ := by
      by_cases hne : ({φ : AddCircle T | δ ≤ dist φ θ}).Nonempty
      · obtain ⟨φ₀, hφ₀, hφ₀_min⟩ := h_comp_far.exists_isMinOn hne
          ((AddCircle.fourier 1).continuous.sub continuous_const).norm.continuousOn
        have h_pos : 0 < ‖AddCircle.fourier 1 φ₀ - AddCircle.fourier 1 θ‖ := by
          rw [norm_pos_iff, sub_ne_zero]
          intro h_eq
          have h_eq' := h_toCircle_inj h_eq
          have h_dist : δ ≤ dist φ₀ θ := hφ₀
          rw [h_eq', dist_self] at h_dist
          linarith
        exact ⟨‖AddCircle.fourier 1 φ₀ - AddCircle.fourier 1 θ‖, h_pos,
          fun φ hφ => hφ₀_min (Set.mem_ofPred.mpr hφ)⟩
      · exact ⟨1, zero_lt_one, fun φ hφ => False.elim (hne ⟨φ, hφ⟩)⟩
    obtain ⟨m, hm_pos, hm_le⟩ := hm_ex
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / (m * ε))
    refine ⟨max (max N₁ N₂) 2, fun k hk => ?_⟩
    have hk2 : 2 ≤ k := le_of_max_le_right hk
    have hk1 : N₁ ≤ k := le_trans (le_max_left _ _) (le_of_max_le_left hk)
    have hk2' : N₂ ≤ k := le_trans (le_max_right _ _) (le_of_max_le_left hk)
    simp only [g, G, hk2, ↓reduceDIte, dist_zero_right]
    have h_re_nonneg : 0 ≤ (herglotzCircle T (ψ k hk2) ((r k hk2 : ℂ) * AddCircle.fourier 1 θ)).re :=
      herglotzCircle_re_nonneg (hψ_cont k hk2) (hψ_nonneg k hk2) (by
        have h_f1 : ‖AddCircle.fourier 1 θ‖ = 1 := norm_fourier_eq_one 1 θ
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hr_mem k hk2).1]),
          h_f1, mul_one]
        exact (hr_mem k hk2).2)
    have h_norm_le := norm_div_one_add_le_norm h_re_nonneg
    refine h_norm_le.trans_lt ?_
    have h_far_V : ∀ φ ∈ V k hk2, δ ≤ dist φ θ := by
      intro φ hφ
      have h_thick : φ ∈ Metric.thickening (1 / (k : ℝ)) K := hV_sub k hk2 hφ
      rw [Metric.mem_thickening_iff] at h_thick
      obtain ⟨y, hyK, hy_dist⟩ := h_thick
      have h_inf_le : Metric.infDist θ K ≤ dist θ y := Metric.infDist_le_dist_of_mem hyK
      have h_tri : dist θ y ≤ dist θ φ + dist φ y := dist_triangle θ φ y
      have h_k_lt : 1 / (k : ℝ) < δ := by
        have hk_pos : (0 : ℝ) < k := by positivity
        have hN₁_pos : (0 : ℝ) < N₁ := lt_trans (by positivity) hN₁
        calc 1 / (k : ℝ) ≤ 1 / (N₁ : ℝ) := div_le_div_of_nonneg_left zero_le_one hN₁_pos (Nat.cast_le.mpr hk1)
          _ < δ := by
              rw [div_lt_iff₀ hN₁_pos]
              rw [div_lt_iff₀ hδ2_pos] at hN₁
              linarith
      have h_inf_le' : 2 * δ ≤ dist θ y := by dsimp [δ]; linarith [h_inf_le]
      rw [dist_comm θ φ, dist_comm φ y] at h_tri
      rw [dist_comm φ y] at hy_dist
      linarith
    have h_pt_bound : ∀ φ : AddCircle T,
        ‖((AddCircle.fourier 1 φ + (r k hk2 : ℂ) * AddCircle.fourier 1 θ) /
          (AddCircle.fourier 1 φ - (r k hk2 : ℂ) * AddCircle.fourier 1 θ)) * (ψ k hk2 φ : ℂ)‖ ≤
          (2 * Real.sqrt 2 / m) * ψ k hk2 φ := by
      intro φ
      by_cases hφ : φ ∈ V k hk2
      · have h_den_sq : (1 / 2 : ℝ) * m ^ 2 ≤
            ‖AddCircle.fourier 1 φ - (r k hk2 : ℂ) * AddCircle.fourier 1 θ‖ ^ 2 := by
          have h1 := norm_sub_mul_fourier_ge (norm_fourier_eq_one 1 φ) (norm_fourier_eq_one 1 θ)
            (hr_mem k hk2).1 (hr_mem k hk2).2.le
          have h2 : m ^ 2 ≤ ‖AddCircle.fourier 1 φ - AddCircle.fourier 1 θ‖ ^ 2 :=
            pow_le_pow_left₀ hm_pos.le (hm_le φ (h_far_V φ hφ)) 2
          linarith
        have h_den : m / Real.sqrt 2 ≤
            ‖AddCircle.fourier 1 φ - (r k hk2 : ℂ) * AddCircle.fourier 1 θ‖ := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ m / Real.sqrt 2)]
          refine Real.sqrt_le_sqrt ?_
          rw [div_pow, Real.sq_sqrt (by norm_num)]
          linarith
        have h_num : ‖AddCircle.fourier 1 φ + (r k hk2 : ℂ) * AddCircle.fourier 1 θ‖ ≤ 2 := by
          calc ‖AddCircle.fourier 1 φ + (r k hk2 : ℂ) * AddCircle.fourier 1 θ‖
            _ ≤ ‖AddCircle.fourier 1 φ‖ + ‖(r k hk2 : ℂ) * AddCircle.fourier 1 θ‖ := norm_add_le _ _
            _ ≤ 1 + 1 := by
                rw [norm_fourier_eq_one, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (by linarith [(hr_mem k hk2).1]), norm_fourier_eq_one, mul_one]
                linarith [(hr_mem k hk2).2]
            _ = 2 := by norm_num
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (hψ_nonneg k hk2 φ)]
        have h_div : ‖AddCircle.fourier 1 φ + (r k hk2 : ℂ) * AddCircle.fourier 1 θ‖ /
            ‖AddCircle.fourier 1 φ - (r k hk2 : ℂ) * AddCircle.fourier 1 θ‖ ≤
            2 / (m / Real.sqrt 2) :=
          div_le_div₀ (by norm_num) h_num (by positivity) h_den
        have h_eq_div : (2 : ℝ) / (m / Real.sqrt 2) = 2 * Real.sqrt 2 / m := by
          field_simp [hm_pos.ne']
        rw [h_eq_div] at h_div
        exact mul_le_mul_of_nonneg_right h_div (hψ_nonneg k hk2 φ)
      · rw [hψ_Vc k hk2 φ hφ, Complex.ofReal_zero, mul_zero, norm_zero, mul_zero]
    have h_int_bound : ‖herglotzCircle T (ψ k hk2) ((r k hk2 : ℂ) * AddCircle.fourier 1 θ)‖ ≤
        (2 * Real.sqrt 2 / m) * ∫ φ : AddCircle T, ψ k hk2 φ ∂AddCircle.haarAddCircle := by
      have h_norm_int := norm_integral_le_integral_norm
        (fun φ : AddCircle T =>
          ((AddCircle.fourier 1 φ + (r k hk2 : ℂ) * AddCircle.fourier 1 θ) /
            (AddCircle.fourier 1 φ - (r k hk2 : ℂ) * AddCircle.fourier 1 θ)) * (ψ k hk2 φ : ℂ))
        (μ := AddCircle.haarAddCircle)
      have h_cont_int : Continuous fun φ : AddCircle T =>
          ‖((AddCircle.fourier 1 φ + (r k hk2 : ℂ) * AddCircle.fourier 1 θ) /
            (AddCircle.fourier 1 φ - (r k hk2 : ℂ) * AddCircle.fourier 1 θ)) * (ψ k hk2 φ : ℂ)‖ := by
        refine Continuous.norm (Continuous.mul ?_ (Complex.continuous_ofReal.comp (hψ_cont k hk2)))
        refine Continuous.div ((AddCircle.fourier 1).continuous.add continuous_const)
          ((AddCircle.fourier 1).continuous.sub continuous_const) fun φ h0 => ?_
        have h1 := congrArg norm (sub_eq_zero.mp h0)
        rw [norm_fourier_eq_one, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [(hr_mem k hk2).1]), norm_fourier_eq_one, mul_one] at h1
        linarith [(hr_mem k hk2).2]
      have h_mono : (∫ φ : AddCircle T,
            ‖((AddCircle.fourier 1 φ + (r k hk2 : ℂ) * AddCircle.fourier 1 θ) /
              (AddCircle.fourier 1 φ - (r k hk2 : ℂ) * AddCircle.fourier 1 θ)) * (ψ k hk2 φ : ℂ)‖
            ∂AddCircle.haarAddCircle) ≤
          ∫ φ : AddCircle T, (2 * Real.sqrt 2 / m) * ψ k hk2 φ ∂AddCircle.haarAddCircle :=
        integral_mono
          (h_cont_int.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((continuous_const.mul (hψ_cont k hk2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          h_pt_bound
      rw [integral_const_mul] at h_mono
      exact h_norm_int.trans h_mono
    have hk_pos : (0 : ℝ) < k := by positivity
    have h_sqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    calc ‖herglotzCircle T (ψ k hk2) ((r k hk2 : ℂ) * AddCircle.fourier 1 θ)‖
      _ ≤ (2 * Real.sqrt 2 / m) * (1 / (2 * (k : ℝ))) :=
          h_int_bound.trans (mul_le_mul_of_nonneg_left (hψ_int k hk2) (by positivity))
      _ = Real.sqrt 2 / (m * (k : ℝ)) := by field_simp [hm_pos.ne', hk_pos.ne']
      _ < 2 / (m * (k : ℝ)) := by gcongr
      _ ≤ 2 / (m * (N₂ : ℝ)) := by
          have hN₂_pos : (0 : ℝ) < N₂ := lt_trans (by positivity) hN₂
          gcongr
      _ < ε := by
          have hN₂_pos : (0 : ℝ) < N₂ := lt_trans (by positivity) hN₂
          rw [div_lt_iff₀ (mul_pos hm_pos hN₂_pos)]
          rw [div_lt_iff₀ (mul_pos hm_pos hε)] at hN₂
          nlinarith [hm_pos, hε]
  have hg_int_lim : Tendsto (fun k => ∫ᵛ θ, g k θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ]) atTop (𝓝 0) := by
    have h_int_eq : ∀ (k : ℕ) (hk : 2 ≤ k), ∃ c₀ : ℂ, ‖c₀‖ ≤ 1 / (2 * (k : ℝ)) ∧
        ∫ᵛ θ, g k θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] = c₀ * μ Set.univ := by
      intro k hk
      set R : ℝ := (1 + 1 / r k hk) / 2
      have hr_pos : 0 < r k hk := by linarith [(hr_mem k hk).1]
      have hr_lt : r k hk < 1 := (hr_mem k hk).2
      have h1_lt_R : 1 < R := by
        have : 1 < 1 / r k hk := one_lt_one_div hr_pos hr_lt
        dsimp [R]; linarith
      have hR_lt : R < 1 / r k hk := by
        have : 1 < 1 / r k hk := one_lt_one_div hr_pos hr_lt
        dsimp [R]; linarith
      have hR_pos : 0 < R := by linarith
      set Rnn : ℝ≥0 := ⟨R, hR_pos.le⟩
      have hG_diff : DifferentiableOn ℂ (G k) (Metric.closedBall 0 Rnn) := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        have h_rz_norm : ‖(r k hk : ℂ) * z‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          calc r k hk * ‖z‖ ≤ r k hk * R := mul_le_mul_of_nonneg_left hz hr_pos.le
            _ < r k hk * (1 / r k hk) := mul_lt_mul_of_pos_left hR_lt hr_pos
            _ = 1 := mul_one_div_cancel hr_pos.ne'
        have h_mem_ball : (r k hk : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
          rwa [Metric.mem_ball, dist_zero_right]
        have h_herg_diff : DifferentiableAt ℂ (fun w => herglotzCircle T (ψ k hk) ((r k hk : ℂ) * w)) z := by
          have h_at := (differentiableOn_herglotzCircle (hψ_cont k hk)).differentiableAt
            (Metric.isOpen_ball.mem_nhds h_mem_ball)
          exact h_at.comp z ((differentiableAt_id).const_mul (r k hk : ℂ))
        have h_den_ne : 1 + herglotzCircle T (ψ k hk) ((r k hk : ℂ) * z) ≠ 0 := by
          intro h0
          have h_re := herglotzCircle_re_nonneg (hψ_cont k hk) (hψ_nonneg k hk) h_rz_norm
          have h_add_re : (1 + herglotzCircle T (ψ k hk) ((r k hk : ℂ) * z)).re = 0 := by
            rw [h0, Complex.zero_re]
          simp only [Complex.add_re, Complex.one_re] at h_add_re
          linarith
        have h_quot := (h_herg_diff.div (h_herg_diff.const_add 1) h_den_ne).differentiableWithinAt
          (s := Metric.closedBall 0 Rnn)
        refine h_quot.congr (fun w _ => ?_) ?_
        · simp [G, hk]
        · simp [G, hk]
      have hp := hG_diff.hasFPowerSeriesOnBall (show (0 : ℝ≥0) < Rnn from hR_pos)
      let p := cauchyPowerSeries (G k) 0 Rnn
      let c : ℕ → ℂ := fun n => p n (fun _ => 1)
      have hc_sum : Summable fun n : ℕ => ‖c n‖ := by
        have h_s := p.summable_norm_mul_pow (r := (1 : ℝ≥0))
          ((show (1 : ℝ≥0∞) < Rnn by exact_mod_cast h1_lt_R).trans_le hp.r_le)
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h_s
        have h_norm_le : ‖c n‖ ≤ ‖p n‖ * ∏ _i : Fin n, ‖(1 : ℂ)‖ := (p n).le_opNorm _
        simp [c] at h_norm_le ⊢
      have hg_hasSum : ∀ θ : AddCircle T,
          HasSum (fun n : ℕ => c n * AddCircle.fourier (n : ℤ) θ) (g k θ) := by
        intro θ
        have h_mem : AddCircle.fourier 1 θ ∈ Metric.eball (0 : ℂ) (Rnn : ℝ≥0) := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_fourier_eq_one,
            ENNReal.ofReal_one]
          exact_mod_cast h1_lt_R
        have hs := hp.hasSum h_mem
        simp only [zero_add] at hs
        refine hs.congr_fun fun n => ?_
        have h_smul : p n (fun _ => AddCircle.fourier 1 θ) =
            (AddCircle.fourier 1 θ ^ n) • p n (fun _ => 1) := by
          have h := (p n).map_smul_univ (fun _ => AddCircle.fourier 1 θ) (fun _ => (1 : ℂ))
          simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] at h
          exact h
        have h_pow : ∀ m : ℕ, AddCircle.fourier 1 θ ^ m = AddCircle.fourier (m : ℤ) θ := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ, ih, ← AddCircle.fourier_add]
            congr 2
        rw [h_smul, smul_eq_mul, h_pow n, mul_comm]
      have h_tsum_eq : ∫ᵛ θ, g k θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] =
          ∑' n : ℕ, ∫ᵛ θ, c n * AddCircle.fourier (n : ℤ) θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] := by
        have h_fun_eq : g k = fun θ => ∑' n : ℕ, c n * AddCircle.fourier (n : ℤ) θ := by
          ext θ; exact (hg_hasSum θ).tsum_eq.symm
        rw [h_fun_eq]
        refine VectorMeasure.integral_tsum ?_ ?_
        · intro n
          exact (continuous_const.mul (AddCircle.fourier _).continuous).aestronglyMeasurable
        · have h_le : ∀ n : ℕ,
              ∫⁻ θ : AddCircle T, ‖c n * AddCircle.fourier (n : ℤ) θ‖ₑ ∂μ.variation =
                ‖c n‖ₑ * μ.variation Set.univ := by
            intro n
            have h_nrm : ∀ θ : AddCircle T, ‖c n * AddCircle.fourier (n : ℤ) θ‖ₑ = ‖c n‖ₑ := by
              intro θ
              rw [← ofReal_norm, norm_mul, norm_fourier_eq_one, mul_one, ofReal_norm]
            simp_rw [h_nrm, lintegral_const]
          simp_rw [h_le, ENNReal.tsum_mul_right]
          have h_sum_lt : (∑' n : ℕ, ‖c n‖ₑ) < ∞ := by
            simp_rw [← ofReal_norm]
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hc_sum]
            exact ENNReal.ofReal_lt_top
          exact (ENNReal.mul_lt_top h_sum_lt (measure_lt_top _ _)).ne
      have h_terms : ∀ n : ℕ, 1 ≤ n →
          ∫ᵛ θ, c n * AddCircle.fourier (n : ℤ) θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] = 0 := by
        intro n hn
        have h_int_f : Integrable (fun θ : AddCircle T => AddCircle.fourier (n : ℤ) θ) μ.variation :=
          (AddCircle.fourier (n : ℤ)).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h_mul : ∫ᵛ θ, c n * AddCircle.fourier (n : ℤ) θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] =
            c n * ∫ᵛ θ, AddCircle.fourier (n : ℤ) θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] := by
          have h_eq : (fun x : AddCircle T => c n * AddCircle.fourier (n : ℤ) x) =
              fun x : AddCircle T => (c n).re • AddCircle.fourier (n : ℤ) x +
                (c n).im • (I * AddCircle.fourier (n : ℤ) x) := by
            ext x
            rw [Complex.real_smul, Complex.real_smul]
            calc c n * AddCircle.fourier (n : ℤ) x
              _ = ((c n).re + (c n).im * I) * AddCircle.fourier (n : ℤ) x := by
                  rw [Complex.re_add_im]
              _ = ((c n).re : ℂ) * AddCircle.fourier (n : ℤ) x +
                  ((c n).im : ℂ) * (I * AddCircle.fourier (n : ℤ) x) := by ring
          have hfI : Integrable (fun x => I * AddCircle.fourier (n : ℤ) x) μ.variation :=
            h_int_f.const_mul I
          have h_smul1 : Integrable (fun x : AddCircle T => (c n).re • AddCircle.fourier (n : ℤ) x)
              μ.variation := h_int_f.smul (c n).re
          have h_smul2 : Integrable (fun x : AddCircle T =>
              (c n).im • (I * AddCircle.fourier (n : ℤ) x)) μ.variation := hfI.smul (c n).im
          rw [h_eq]
          rw [show (∫ᵛ x : AddCircle T,
              (c n).re • AddCircle.fourier (n : ℤ) x +
                (c n).im • (I * AddCircle.fourier (n : ℤ) x) ∂[(ContinuousLinearMap.mul ℝ ℂ); μ]) =
              (∫ᵛ x : AddCircle T, (c n).re • AddCircle.fourier (n : ℤ) x
                ∂[(ContinuousLinearMap.mul ℝ ℂ); μ]) +
              (∫ᵛ x : AddCircle T, (c n).im • (I * AddCircle.fourier (n : ℤ) x)
                ∂[(ContinuousLinearMap.mul ℝ ℂ); μ])
            from VectorMeasure.integral_add h_smul1 h_smul2]
          rw [VectorMeasure.integral_fun_smul, VectorMeasure.integral_fun_smul]
          have hI : ∫ᵛ x, I * AddCircle.fourier (n : ℤ) x ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] =
              I * ∫ᵛ x, AddCircle.fourier (n : ℤ) x ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] := by
            refine h_int_f.induction (P := fun f =>
              ∫ᵛ x, I * f x ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] =
                I * ∫ᵛ x, f x ∂[(ContinuousLinearMap.mul ℝ ℂ); μ]) ?_ ?_ ?_ ?_
            · intro a s hs
              have h_ind : (fun x => I * s.indicator (fun _ => a) x) =
                  s.indicator (fun _ => I * a) := by
                ext x; by_cases hx : x ∈ s <;> simp [hx]
              rw [h_ind, VectorMeasure.integral_indicator_const (I * a) hs,
                VectorMeasure.integral_indicator_const a hs]
              simp [mul_assoc]
            · intro f g _ hf_int hg_int hPf hPg
              have h_add : (fun x => I * (f + g) x) = (fun x => I * f x) + (fun x => I * g x) := by
                ext x; simp [mul_add]
              rw [h_add, VectorMeasure.integral_add (hf_int.const_mul I) (hg_int.const_mul I),
                VectorMeasure.integral_add hf_int hg_int, hPf, hPg, mul_add]
            · have h_cont1 : Continuous fun f : AddCircle T →₁[μ.variation] ℂ =>
                  ∫ᵛ x, I * f x ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] := by
                have h_map : Continuous fun f : AddCircle T →₁[μ.variation] ℂ =>
                    (ContinuousLinearMap.lsmul ℝ ℂ I : ℂ →L[ℝ] ℂ).compLp f :=
                  (ContinuousLinearMap.compLpL 1 μ.variation
                    (ContinuousLinearMap.lsmul ℝ ℂ I : ℂ →L[ℝ] ℂ)).continuous
                have h_int : Continuous fun f : AddCircle T →₁[μ.variation] ℂ =>
                    ∫ᵛ x, f x ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] :=
                  VectorMeasure.continuous_integral
                refine (h_int.comp h_map).congr fun f => ?_
                refine VectorMeasure.integral_congr_ae ?_
                filter_upwards [ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.lsmul ℝ ℂ I) f]
                  with x hx
                simpa using hx
              have h_cont2 : Continuous fun f : AddCircle T →₁[μ.variation] ℂ =>
                  I * ∫ᵛ x, f x ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] :=
                continuous_const.mul VectorMeasure.continuous_integral
              exact isClosed_eq h_cont1 h_cont2
            · intro f g hfg _ hPf
              have h1 : (fun x => I * f x) =ᵐ[μ.variation] fun x => I * g x :=
                hfg.mono fun x hx => by dsimp only; rw [hx]
              rw [← VectorMeasure.integral_congr_ae (B := ContinuousLinearMap.mul ℝ ℂ) (μ := μ) h1,
                ← VectorMeasure.integral_congr_ae (B := ContinuousLinearMap.mul ℝ ℂ) (μ := μ) hfg]
              exact hPf
          rw [hI, Complex.real_smul, Complex.real_smul]
          calc ((c n).re : ℂ) * ∫ᵛ x, AddCircle.fourier (n : ℤ) x ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] +
                ((c n).im : ℂ) * (I * ∫ᵛ x, AddCircle.fourier (n : ℤ) x ∂[(ContinuousLinearMap.mul ℝ ℂ); μ])
            _ = (((c n).re : ℂ) + ((c n).im : ℂ) * I) *
                  ∫ᵛ x, AddCircle.fourier (n : ℤ) x ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] := by ring
            _ = c n * ∫ᵛ x, AddCircle.fourier (n : ℤ) x ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] := by
                rw [Complex.re_add_im]
        rw [h_mul, h_vanish n hn, mul_zero]
      have h_sum_zero : ∑' n : ℕ,
          ∫ᵛ θ, c n * AddCircle.fourier (n : ℤ) θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] =
          ∫ᵛ θ, c 0 * AddCircle.fourier (0 : ℤ) θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] := by
        refine tsum_eq_single 0 fun n hn => h_terms n (Nat.pos_of_ne_zero hn)
      rw [h_sum_zero] at h_tsum_eq
      have h_zero_term : ∫ᵛ θ, c 0 * AddCircle.fourier (0 : ℤ) θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] =
          c 0 * μ Set.univ := by
        have h_one : (fun θ : AddCircle T => c 0 * AddCircle.fourier (0 : ℤ) θ) = fun _ => c 0 := by
          ext θ; simp
        rw [h_one, VectorMeasure.integral_const]
        simp
      have hc0_eq : c 0 = G k 0 := by
        have h0 := (hp.hasSum (Metric.mem_eball_self (by exact_mod_cast hR_pos : (0 : ℝ≥0∞) < Rnn))).tsum_eq
        simp only [zero_add] at h0
        have h_single : ∑' n : ℕ, p n (fun _ => 0) = p 0 (fun _ => 0) := by
          refine tsum_eq_single 0 fun n hn => ?_
          exact (p n).map_coord_zero ⟨0, Nat.pos_of_ne_zero hn⟩ rfl
        have hp0 : p 0 (fun _ => (0 : ℂ)) = p 0 (fun _ => 1) := by
          congr 1; ext i; exact Fin.elim0 i
        rw [← h0, h_single, hp0]
      have hc0_norm : ‖c 0‖ ≤ 1 / (2 * (k : ℝ)) := by
        rw [hc0_eq]
        simp only [G, hk, ↓reduceDIte, mul_zero]
        have h0_re := herglotzCircle_re_nonneg (hψ_cont k hk) (hψ_nonneg k hk)
          (by norm_num : ‖(0 : ℂ)‖ < 1)
        refine (norm_div_one_add_le_norm h0_re).trans ?_
        rw [herglotzCircle_zero, Complex.norm_real,
          Real.norm_of_nonneg (integral_nonneg (hψ_nonneg k hk))]
        exact hψ_int k hk
      exact ⟨c 0, hc0_norm, h_tsum_eq.trans h_zero_term⟩
    choose c₀ hc₀_norm hc₀_eq using fun k hk => h_int_eq k hk
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (‖μ Set.univ‖ / (2 * ε))
    refine ⟨max N 2, fun k hk => ?_⟩
    have hk2 : 2 ≤ k := le_of_max_le_right hk
    have hkN : N ≤ k := le_of_max_le_left hk
    rw [dist_zero_right, hc₀_eq k hk2, norm_mul]
    have hk_pos : (0 : ℝ) < k := by positivity
    calc ‖c₀ k hk2‖ * ‖μ Set.univ‖
      _ ≤ (1 / (2 * (k : ℝ))) * ‖μ Set.univ‖ := mul_le_mul_of_nonneg_right (hc₀_norm k hk2) (norm_nonneg _)
      _ = ‖μ Set.univ‖ / (2 * (k : ℝ)) := by ring
      _ ≤ ‖μ Set.univ‖ / (2 * (N : ℝ)) := by
          by_cases hμ0 : ‖μ Set.univ‖ = 0
          · simp [hμ0]
          · have hN_pos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
            gcongr
      _ < ε := by
          by_cases hμ0 : ‖μ Set.univ‖ = 0
          · simpa [hμ0] using hε
          · have hN_pos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
            rw [div_lt_iff₀ (mul_pos (by norm_num) hN_pos)]
            rw [div_lt_iff₀ (mul_pos (by norm_num) hε)] at hN
            linarith
  have hg_dom : Tendsto (fun k => ∫ᵛ θ, g k θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ]) atTop
      (𝓝 (∫ᵛ θ, K.indicator (fun _ => (1 : ℂ)) θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ])) := by
    refine VectorMeasure.tendsto_integral_filter_of_norm_le_const ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun k => (hg_cont k).aestronglyMeasurable
    · refine ⟨1, Filter.eventually_atTop.mpr ⟨2, fun k hk => Filter.Eventually.of_forall fun θ =>
        hg_norm_le k hk θ⟩⟩
    · refine Filter.Eventually.of_forall fun θ => ?_
      by_cases hθ : θ ∈ K
      · simpa [Set.indicator_of_mem hθ] using hg_K_lim θ hθ
      · simpa [Set.indicator_of_notMem hθ] using hg_Kc_lim θ hθ
  have h_ind_eq : ∫ᵛ θ, K.indicator (fun _ => (1 : ℂ)) θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] = μ K := by
    rw [VectorMeasure.integral_indicator_const (1 : ℂ) hK_comp.measurableSet]
    simp
  rw [h_ind_eq] at hg_dom
  exact tendsto_nhds_unique hg_dom hg_int_lim

/-- **F. and M. Riesz Theorem** (`Q3527067`), with respect to Lebesgue measure `volume` on
`AddCircle T` (`0 < T`). -/
theorem absolutelyContinuous_volume {T : ℝ} [Fact (0 < T)]
    (μ : ComplexMeasure (AddCircle T))
    (h_vanish : ∀ n : ℕ, 1 ≤ n →
      ∫ᵛ θ, AddCircle.fourier (n : ℤ) θ ∂[(ContinuousLinearMap.mul ℝ ℂ); μ] = 0) :
    μ ≪ᵥ (volume : Measure (AddCircle T)).toENNRealVectorMeasure := by
  have h_haar := absolutelyContinuous_haarAddCircle μ h_vanish
  refine VectorMeasure.AbsolutelyContinuous.mk fun s hs hvol => ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hvol
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
    mul_eq_zero] at hvol
  rcases hvol with hT0 | h_haar0
  · exfalso
    have hT_pos : (0 : ℝ) < T := Fact.out
    simp at hT0
    linarith
  · exact h_haar (by rwa [Measure.toENNRealVectorMeasure_apply_measurable hs])

end MainTheorem

end FMRieszTheorem
