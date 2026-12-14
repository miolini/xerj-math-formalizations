module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Farrell-Markushevich Theorem

This file formalizes the **Farrell-Markushevich theorem** on polynomial density in Bergman
spaces `A^p(Ω)` for `1 ≤ p < ∞`:
1. **Radial dilation `L^p` contraction bound** (`eLpNorm_radial_dilation_le`):
   On any measurable set `Ω ⊆ ℂ` with `r • Ω ⊆ Ω` (`r > 0`), the radial dilation
   `z ↦ u (r • z)` satisfies
   `eLpNorm (fun z => u (r • z)) p (volume.restrict Ω) ≤
     ENNReal.ofReal ((r ^ 2)⁻¹) ^ (1 / p.toReal) * eLpNorm u p (volume.restrict Ω)`.
2. **Radial dilation `L^p` continuity** (`radial_dilation_tendsto_eLpNorm`):
   For any bounded open star-shaped domain `Ω ⊆ ℂ` (`r • closure Ω ⊆ Ω` for `0 < r < 1`)
   and any `f ∈ L^p(Ω)` (`1 ≤ p < ∞`), `f_r(z) = f(r • z)` converges to `f` in `L^p(Ω)` as
   `r → 1⁻`.
3. **Uniform Taylor-polynomial approximation** (`taylorPolynomial_tendstoUniformlyOn_closedBall`):
   If `f : ℂ → ℂ` is holomorphic on `Metric.ball 0 R` (`0 < R`), then on any smaller closed
   disk `Metric.closedBall 0 r` (`0 < r < R`), the Taylor polynomials converge uniformly to `f`.
4. **Farrell-Markushevich theorem** (`farrell_markushevich_ball`, `farrell_markushevich_unitDisk`,
   and `farrell_markushevich_starDomain`):
   Holomorphic polynomials `ℂ[z]` are dense in `A^p(D)` on the open unit disk
   `D = Metric.ball (0 : ℂ) 1` (and any open disk `Metric.ball (0 : ℂ) R`), and radial
   dilation reduces polynomial density on any bounded open star-shaped domain `Ω` to
   uniform polynomial approximation of `f_r` on `closure Ω`.
-/

public section

namespace FarrellMarkushevich

open MeasureTheory Filter Topology Metric ENNReal
open scoped Pointwise

/-! ## Section 1: Radial Dilation in `L^p(Ω)` -/

private lemma qmp_radial_dilation {Ω : Set ℂ} {r : ℝ} (hr : 0 < r) (h_sub : r • Ω ⊆ Ω) :
    QuasiMeasurePreserving (r • ·) (volume.restrict Ω) (volume.restrict Ω) := by
  have h_meas_smul : Measurable (fun z : ℂ => r • z) := measurable_const_smul r
  refine ⟨h_meas_smul.aemeasurable, ?_⟩
  intro s hs
  obtain ⟨t, hst, ht_meas, ht_null⟩ := exists_measurable_superset_of_null hs
  have h_le : (Measure.map (r • ·) (volume.restrict Ω)) s ≤
      (Measure.map (r • ·) (volume.restrict Ω)) t := measure_mono hst
  rw [Measure.map_apply h_meas_smul ht_meas, Measure.restrict_apply (h_meas_smul ht_meas)] at h_le
  rw [Measure.restrict_apply ht_meas] at ht_null
  have h_sub_pre : (r • ·) ⁻¹' t ∩ Ω ⊆ (r • ·) ⁻¹' (t ∩ Ω) := by
    rintro z ⟨hzt, hzΩ⟩
    exact ⟨hzt, h_sub ⟨z, hzΩ, rfl⟩⟩
  have h_t_null : (volume : Measure ℂ) ((r • ·) ⁻¹' t ∩ Ω) = 0 := by
    refine measure_mono_null h_sub_pre ?_
    rw [Measure.addHaar_preimage_smul volume hr.ne', ht_null, mul_zero]
  exact le_antisymm (h_le.trans h_t_null.le) (zero_le)

/-- Radial dilation `z ↦ u (r • z)` on a set `Ω ⊆ ℂ` with `r • Ω ⊆ Ω` (`r > 0`) is bounded
in `L^p(Ω)` by `((r ^ 2)⁻¹) ^ (1 / p) * ‖u‖_{L^p(Ω)}`. -/
theorem eLpNorm_radial_dilation_le {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {r : ℝ} (hr : 0 < r)
    (h_sub : r • Ω ⊆ Ω) (u : ℂ → ℂ) (hu : AEStronglyMeasurable u (volume.restrict Ω)) :
    eLpNorm (fun z => u (r • z)) p (volume.restrict Ω) ≤
      ENNReal.ofReal ((r ^ 2)⁻¹) ^ (1 / p.toReal) * eLpNorm u p (volume.restrict Ω) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have h_pre : Ω ⊆ (r • ·) ⁻¹' Ω := fun z hz => h_sub ⟨z, hz, rfl⟩
  have h_meas_smul : Measurable (fun z : ℂ => r • z) := measurable_const_smul r
  have h_map : Measure.map (r • ·) (volume : Measure ℂ) =
      ENNReal.ofReal ((r ^ 2)⁻¹) • (volume : Measure ℂ) := by
    rw [Measure.map_addHaar_smul volume hr.ne']
    have h_finrank : Module.finrank ℝ ℂ = 2 := by
      rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
    rw [h_finrank, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
  have h_qmp : QuasiMeasurePreserving (r • ·) (volume.restrict Ω) (volume.restrict Ω) :=
    qmp_radial_dilation hr h_sub
  have hu_smul : AEStronglyMeasurable (fun z => u (r • z)) (volume.restrict Ω) :=
    hu.comp_quasiMeasurePreserving h_qmp
  rw [eLpNorm_eq_eLpNorm' hp0 hp_top hu_smul, eLpNorm_eq_eLpNorm' hp0 hp_top hu,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
  have h_aem_u : AEMeasurable (fun w => ‖u w‖ₑ ^ p.toReal) (volume.restrict Ω) :=
    hu.eNorm.pow_const p.toReal
  have h_lint : ∫⁻ z in Ω, ‖u (r • z)‖ₑ ^ p.toReal ∂volume ≤
      ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ w in Ω, ‖u w‖ₑ ^ p.toReal ∂volume := by
    calc ∫⁻ z in Ω, ‖u (r • z)‖ₑ ^ p.toReal ∂volume
        = ∫⁻ z, Ω.indicator (fun z => ‖u (r • z)‖ₑ ^ p.toReal) z ∂volume := by
          rw [← lintegral_indicator hΩ]
      _ ≤ ∫⁻ z, ((r • ·) ⁻¹' Ω).indicator (fun z => ‖u (r • z)‖ₑ ^ p.toReal) z ∂volume := by
          refine lintegral_mono fun z => ?_
          by_cases hz : z ∈ Ω
          · simp only [Set.indicator_of_mem hz, Set.indicator_of_mem (h_pre hz), le_rfl]
          · simp only [Set.indicator_of_notMem hz, zero_le]
      _ = ∫⁻ z, (Ω.indicator (fun w => ‖u w‖ₑ ^ p.toReal)) (r • z) ∂volume := by
          congr 1 with z
      _ = ∫⁻ w, Ω.indicator (fun w => ‖u w‖ₑ ^ p.toReal) w ∂(Measure.map (r • ·) volume) := by
          have h_aem_ind : AEMeasurable (Ω.indicator (fun w => ‖u w‖ₑ ^ p.toReal))
              (Measure.map (r • ·) (volume : Measure ℂ)) := by
            rw [h_map]
            exact ((aemeasurable_indicator_iff hΩ).mpr h_aem_u).smul_measure _
          exact (lintegral_map' h_aem_ind h_meas_smul.aemeasurable).symm
      _ = ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ w in Ω, ‖u w‖ₑ ^ p.toReal ∂volume := by
          rw [h_map, lintegral_smul_measure, lintegral_indicator hΩ, smul_eq_mul]
  calc (∫⁻ z in Ω, ‖u (r • z)‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ w in Ω, ‖u w‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow h_lint (by positivity)
    _ = ENNReal.ofReal ((r ^ 2)⁻¹) ^ (1 / p.toReal) *
          (∫⁻ w in Ω, ‖u w‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

/-- Radial dilation `f_r(z) = f(r • z)` converges to `f` in `L^p(Ω)` as `r → 1⁻` for any
bounded open star-shaped domain `Ω ⊆ ℂ` (`r • closure Ω ⊆ Ω` for `0 < r < 1`) and `1 ≤ p < ∞`. -/
theorem radial_dilation_tendsto_eLpNorm {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_star : ∀ r ∈ Set.Ioo (0 : ℝ) 1, r • closure Ω ⊆ Ω)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : ℂ → ℂ} (hf : MemLp f p (volume.restrict Ω)) :
    Tendsto (fun r : ℝ => eLpNorm (fun z => f (r • z) - f z) p (volume.restrict Ω))
      (𝓝[<] 1) (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨R, hR_pos, hΩ_sub⟩ := hΩ_bdd.subset_ball_lt 0 0
  have hΩ_meas : volume Ω < ∞ := hΩ_bdd.measure_lt_top
  let C : ℝ≥0∞ := ENNReal.ofReal (4 : ℝ) ^ (1 / p.toReal)
  have hC_lt : C < ∞ := ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_lt_top.ne
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ :=
    ENNReal.exists_pos_mul_lt (ENNReal.add_lt_top.mpr ⟨hC_lt, ENNReal.ofNat_lt_top (n := 2)⟩).ne hε.ne'
  let δ : ℝ≥0∞ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos one_pos
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  have hδ_lt_top : δ < ∞ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  have hδ_mul_lt : δ * (C + 2) < ε :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (zero_le)) hδ₀_lt
  obtain ⟨g, hg_supp, hg_err, hg_cont, _⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le hp_top hδ_ne
  have hg_unif : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  have h_unif_bound : ∃ η > 0, ∀ r ∈ Set.Ioo (max (1 / 2 : ℝ) (1 - η / (R + 1))) 1,
      eLpNorm (fun z => g (r • z) - g z) p (volume.restrict Ω) ≤ δ := by
    by_cases hΩ0 : volume Ω = 0
    · refine ⟨1, one_pos, fun r _ => ?_⟩
      simp [Measure.restrict_eq_zero.mpr hΩ0]
    · have hΩ_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hΩ0 hΩ_meas.ne
      have h_pow_pos : 0 < ((volume Ω) ^ (1 / p.toReal)).toReal := by
        rw [← ENNReal.toReal_rpow]
        exact Real.rpow_pos_of_pos hΩ_pos _
      let δ_real : ℝ := min 1 (δ.toReal / ((volume Ω) ^ (1 / p.toReal)).toReal)
      have hδ_real_pos : 0 < δ_real :=
        lt_min one_pos (div_pos (ENNReal.toReal_pos hδ_ne hδ_lt_top.ne) h_pow_pos)
      obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp hg_unif δ_real hδ_real_pos
      refine ⟨η, hη_pos, fun r hr => ?_⟩
      have h_pt : ∀ z ∈ Ω, ‖g (r • z) - g z‖ ≤ δ_real := by
        intro z hz
        have hzR : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hΩ_sub hz
        have h_dist : dist (r • z) z < η := by
          rw [dist_eq_norm, show r • z - z = (r - 1) • z by rw [sub_smul, one_smul],
            norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr.2.le), neg_sub]
          have h1r : 1 - r < η / (R + 1) := by
            linarith [lt_of_le_of_lt (le_max_right (1 / 2 : ℝ) (1 - η / (R + 1))) hr.1]
          calc (1 - r) * ‖z‖ ≤ (1 - r) * R := mul_le_mul_of_nonneg_left hzR.le (by linarith [hr.2])
            _ < (η / (R + 1)) * R := mul_lt_mul_of_pos_right h1r hR_pos
            _ < (η / (R + 1)) * (R + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (div_pos hη_pos (by linarith))
            _ = η := by field_simp [(by linarith : R + 1 ≠ 0)]
        rw [← dist_eq_norm]
        exact (hη h_dist).le
      have h_eLp_le : eLpNorm (fun z => g (r • z) - g z) p (volume.restrict Ω) ≤
          ENNReal.ofReal δ_real * (volume Ω) ^ (1 / p.toReal) := by
        have h_cont_diff : Continuous (fun z : ℂ => g (r • z) - g z) := by fun_prop
        calc eLpNorm (fun z => g (r • z) - g z) p (volume.restrict Ω)
            ≤ eLpNorm (fun _ : ℂ => (δ_real : ℝ)) p (volume.restrict Ω) := by
              refine eLpNorm_mono_ae h_cont_diff.aestronglyMeasurable ?_
              filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with z hz
              simpa [Real.norm_of_nonneg hδ_real_pos.le] using h_pt z hz
          _ = ENNReal.ofReal δ_real * (volume Ω) ^ (1 / p.toReal) := by
              rw [eLpNorm_const' _ hp0 hp_top]
              simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hδ_real_pos.le]
      refine h_eLp_le.trans ?_
      have h_vol_pow : ENNReal.ofReal ((volume Ω ^ (1 / p.toReal)).toReal) =
          volume Ω ^ (1 / p.toReal) :=
        ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg (by positivity) hΩ_meas.ne).ne
      calc ENNReal.ofReal δ_real * (volume Ω) ^ (1 / p.toReal)
          ≤ ENNReal.ofReal (δ.toReal / ((volume Ω) ^ (1 / p.toReal)).toReal) *
              (volume Ω) ^ (1 / p.toReal) := by
            gcongr; exact min_le_right _ _
        _ = ENNReal.ofReal δ.toReal := by
            nth_rw 2 [← h_vol_pow]
            rw [← ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg h_pow_pos.le),
              div_mul_cancel₀ _ h_pow_pos.ne']
        _ ≤ δ := ENNReal.ofReal_toReal_le
  obtain ⟨η, hη_pos, h_unif⟩ := h_unif_bound
  have h_mem : Set.Ioo (max (1 / 2 : ℝ) (1 - η / (R + 1))) 1 ∈ 𝓝[<] 1 := by
    refine Ioo_mem_nhdsLT ?_
    exact max_lt (by norm_num) (sub_lt_self 1 (div_pos hη_pos (by linarith)))
  refine Filter.mem_of_superset h_mem fun r hr => ?_
  have hr_half : (1 / 2 : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr.1
  have hr_pos : 0 < r := by linarith
  have hr_sub : r • Ω ⊆ Ω := (Set.smul_set_mono subset_closure).trans (hΩ_star r ⟨hr_pos, hr.2⟩)
  have h_fr_aesm : AEStronglyMeasurable (fun z => f (r • z)) (volume.restrict Ω) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_radial_dilation hr_pos hr_sub)
  have h_gr_aesm : AEStronglyMeasurable (fun z => g (r • z)) (volume.restrict Ω) :=
    (hg_cont.comp (continuous_const_smul r)).aestronglyMeasurable
  have h_f_sub_g_aesm : AEStronglyMeasurable (fun z => f z - g z) (volume.restrict Ω) :=
    hf.aestronglyMeasurable.sub hg_cont.aestronglyMeasurable
  have h_fr_sub_gr_aesm : AEStronglyMeasurable (fun z => f (r • z) - g (r • z)) (volume.restrict Ω) :=
    h_fr_aesm.sub h_gr_aesm
  have h_gr_sub_g_aesm : AEStronglyMeasurable (fun z => g (r • z) - g z) (volume.restrict Ω) :=
    h_gr_aesm.sub hg_cont.aestronglyMeasurable
  have h_dil_err : eLpNorm (fun z => f (r • z) - g (r • z)) p (volume.restrict Ω) ≤ C * δ := by
    have h1 := eLpNorm_radial_dilation_le hΩ_open.measurableSet hp0 hp_top hr_pos hr_sub
      (fun z => f z - g z) h_f_sub_g_aesm
    have h_r2 : (r ^ 2)⁻¹ ≤ 4 := by
      have hr2 : (1 / 4 : ℝ) ≤ r ^ 2 := by nlinarith
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      linarith
    have hC_le : ENNReal.ofReal ((r ^ 2)⁻¹) ^ (1 / p.toReal) ≤ C :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h_r2) (by positivity)
    exact h1.trans (mul_le_mul' hC_le hg_err)
  have h_eq : (fun z => f (r • z) - f z) =
      (fun z => (f (r • z) - g (r • z)) + ((g (r • z) - g z) + (g z - f z))) := by
    ext z; ring
  show eLpNorm (fun z => f (r • z) - f z) p (volume.restrict Ω) ≤ ε
  rw [h_eq]
  have h_tri1 := eLpNorm_add_le (μ := volume.restrict Ω) (f := fun z => f (r • z) - g (r • z))
    (g := fun z => (g (r • z) - g z) + (g z - f z)) hp1
  have h_tri2 := eLpNorm_add_le (μ := volume.restrict Ω) (f := fun z => g (r • z) - g z)
    (g := fun z => g z - f z) hp1
  have h_gf : eLpNorm (fun z => g z - f z) p (volume.restrict Ω) ≤ δ := by
    change eLpNorm (g - f) p (volume.restrict Ω) ≤ δ
    rw [eLpNorm_sub_comm]
    exact hg_err
  calc eLpNorm (fun z => (f (r • z) - g (r • z)) + ((g (r • z) - g z) + (g z - f z))) p
        (volume.restrict Ω)
      ≤ eLpNorm (fun z => f (r • z) - g (r • z)) p (volume.restrict Ω) +
          eLpNorm (fun z => (g (r • z) - g z) + (g z - f z)) p (volume.restrict Ω) := h_tri1
    _ ≤ C * δ + (eLpNorm (fun z => g (r • z) - g z) p (volume.restrict Ω) +
          eLpNorm (fun z => g z - f z) p (volume.restrict Ω)) := by
        gcongr
        exact h_tri2
    _ ≤ C * δ + (δ + δ) := by gcongr; exact h_unif r hr
    _ = δ * (C + 2) := by ring
    _ ≤ ε := hδ_mul_lt.le

/-! ## Section 2: Uniform Taylor-Polynomial Approximation on Disks -/

/-- The `n`-th Taylor polynomial of a formal multilinear series `p` on `ℂ`. -/
noncomputable def taylorPolynomial (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range n, Polynomial.C (p k fun _ => 1) * Polynomial.X ^ k

theorem taylorPolynomial_eval (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) (z : ℂ) :
    (taylorPolynomial p n).eval z = p.partialSum n z := by
  rw [← Polynomial.coe_evalRingHom z]
  simp only [taylorPolynomial, FormalMultilinearSeries.partialSum, map_sum, map_mul, map_pow,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h_smul : (fun _ : Fin k => z) = (fun _ : Fin k => z • (1 : ℂ)) := by
    ext _; simp
  rw [h_smul, ContinuousMultilinearMap.map_smul_univ]
  simp [Finset.prod_const, smul_eq_mul, mul_comm]

/-- For `f : ℂ → ℂ` holomorphic on `Metric.ball 0 R` (`0 < R`) and `0 < r < R`, the Taylor
polynomials of `f` at `0` converge uniformly to `f` on `Metric.closedBall 0 r`. -/
theorem taylorPolynomial_tendstoUniformlyOn_closedBall {R r : ℝ} (hr_pos : 0 < r) (hrR : r < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    ∃ P : ℕ → Polynomial ℂ,
      TendstoUniformlyOn (fun n z => (P n).eval z) f atTop (Metric.closedBall 0 r) := by
  let R' : ℝ := (r + R) / 2
  let r' : ℝ := (r + R') / 2
  have hrr' : r < r' := by dsimp only [r', R']; linarith
  have hr'R' : r' < R' := by dsimp only [r', R']; linarith
  have hR'R : R' < R := by dsimp only [R']; linarith
  have hr'_pos : 0 < r' := lt_trans hr_pos hrr'
  have hR'_pos : 0 < R' := lt_trans hr'_pos hr'R'
  let R'_nn : NNReal := ⟨R', hR'_pos.le⟩
  let r'_nn : NNReal := ⟨r', hr'_pos.le⟩
  have h_sub : Metric.closedBall (0 : ℂ) R'_nn ⊆ Metric.ball (0 : ℂ) R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hR'R
  have h_ps : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 R'_nn) 0 R'_nn :=
    (hf.mono h_sub).hasFPowerSeriesOnBall hR'_pos
  refine ⟨fun n => taylorPolynomial (cauchyPowerSeries f 0 R'_nn) n, ?_⟩
  have h_unif := (h_ps.tendstoUniformlyOn' (r' := r'_nn) (by exact_mod_cast hr'R')).mono
    (Metric.closedBall_subset_ball hrr')
  simpa only [sub_zero, taylorPolynomial_eval] using h_unif

/-! ## Section 3: Farrell-Markushevich Theorem -/

private lemma polynomial_aestronglyMeasurable (P : Polynomial ℂ) (μ : Measure ℂ) :
    AEStronglyMeasurable (fun z => P.eval z) μ := by
  have h_eq : (fun z => P.eval z) =
      fun z => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i := by
    ext z; exact Polynomial.eval_eq_sum_range (p := P) z
  rw [h_eq]
  exact Continuous.aestronglyMeasurable (by fun_prop)

/-- **Farrell-Markushevich Theorem on Open Disks**:
For any `0 < R`, `1 ≤ p < ∞`, and `f ∈ A^p(B(0, R))` (holomorphic on `Metric.ball 0 R` and
`MemLp f p (volume.restrict (Metric.ball 0 R))`), holomorphic polynomials `ℂ[z]` are dense
in `L^p(B(0, R))`: for every `ε > 0`, there exists `P : Polynomial ℂ` with
`eLpNorm (fun z => f z - P.eval z) p (volume.restrict (Metric.ball 0 R)) ≤ ε`. -/
theorem farrell_markushevich_ball {R : ℝ} (hR : 0 < R) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hf_lp : MemLp f p (volume.restrict (Metric.ball 0 R)))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ P : Polynomial ℂ,
      eLpNorm (fun z => f z - P.eval z) p (volume.restrict (Metric.ball 0 R)) ≤ ε := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let Ω : Set ℂ := Metric.ball 0 R
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hΩ_star : ∀ r ∈ Set.Ioo (0 : ℝ) 1, r • closure Ω ⊆ Ω := by
    rintro r ⟨hr0, hr1⟩ w ⟨z, hz, rfl⟩
    have hz' : ‖z‖ ≤ R := by
      have hz_cl : z ∈ Metric.closedBall (0 : ℂ) R := by
        simpa [Ω, closure_ball (0 : ℂ) hR.ne'] using hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_cl
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le]
    calc r * ‖z‖ ≤ r * R := mul_le_mul_of_nonneg_left hz' hr0.le
      _ < 1 * R := mul_lt_mul_of_pos_right hr1 hR
      _ = R := one_mul R
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ :=
    ENNReal.exists_pos_mul_lt (a := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top hε
  let δ : ℝ≥0∞ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos one_pos
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  have hδ_lt_top : δ < ∞ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  have h_two_δ : δ + δ ≤ ε := by
    have : δ * 2 ≤ ε :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (zero_le)).trans hδ₀_lt.le
    rwa [mul_two] at this
  have h_tend := radial_dilation_tendsto_eLpNorm hΩ_open hΩ_bdd hΩ_star hp1 hp_top hf_lp
  have h_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      eLpNorm (fun z => f (r • z) - f z) p (volume.restrict Ω) ≤ δ :=
    (ENNReal.tendsto_nhds_zero.mp h_tend) δ hδ_pos
  have h_ioo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨r, hr_lt, hr_ioo⟩ := (h_ev.and h_ioo).exists
  have hr_pos : 0 < r := hr_ioo.1
  have hr1 : r < 1 := hr_ioo.2
  -- Approximate `z ↦ f (r • z)` uniformly on `closure Ω = closedBall 0 R` by Taylor polynomials.
  have hrR_pos : 0 < r * R := mul_pos hr_pos hR
  have hrR_lt : r * R < R := by nlinarith
  obtain ⟨P_seq, hP_unif⟩ :=
    taylorPolynomial_tendstoUniformlyOn_closedBall hrR_pos hrR_lt hf_diff
  have hΩ_meas : volume Ω < ∞ := hΩ_bdd.measure_lt_top
  have hΩ_pos : 0 < volume Ω := Metric.measure_ball_pos volume 0 hR
  have h_pow_pos : 0 < ((volume Ω) ^ (1 / p.toReal)).toReal := by
    rw [← ENNReal.toReal_rpow]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hΩ_pos.ne' hΩ_meas.ne) _
  let η : ℝ := min 1 (δ.toReal / ((volume Ω) ^ (1 / p.toReal)).toReal)
  have hη_pos : 0 < η :=
    lt_min one_pos (div_pos (ENNReal.toReal_pos hδ_ne hδ_lt_top.ne) h_pow_pos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hP_unif) η hη_pos)
  refine ⟨(P_seq N).comp (Polynomial.C (r : ℂ) * Polynomial.X), ?_⟩
  let Q : Polynomial ℂ := (P_seq N).comp (Polynomial.C (r : ℂ) * Polynomial.X)
  have hQ_eval : ∀ z : ℂ, Q.eval z = (P_seq N).eval (r • z) := by
    intro z
    simp [Q, Polynomial.eval_comp, Complex.real_smul]
  have h_unif_err : ∀ z ∈ Ω, ‖f (r • z) - Q.eval z‖ ≤ η := by
    intro z hz
    rw [hQ_eval z]
    have hrz : r • z ∈ Metric.closedBall (0 : ℂ) (r * R) := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le]
      exact mul_le_mul_of_nonneg_left hz.le hr_pos.le
    rw [← dist_eq_norm]
    exact (hN N le_rfl (r • z) hrz).le
  have h_eLp_Q : eLpNorm (fun z => f (r • z) - Q.eval z) p (volume.restrict Ω) ≤ δ := by
    have hr_sub : r • Ω ⊆ Ω := (Set.smul_set_mono subset_closure).trans (hΩ_star r hr_ioo)
    have h_aesm_err : AEStronglyMeasurable (fun z => f (r • z) - Q.eval z) (volume.restrict Ω) :=
      (hf_lp.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_radial_dilation hr_pos hr_sub)).sub
        (polynomial_aestronglyMeasurable Q (volume.restrict Ω))
    have h_vol_pow : ENNReal.ofReal ((volume Ω ^ (1 / p.toReal)).toReal) =
        volume Ω ^ (1 / p.toReal) :=
      ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg (by positivity) hΩ_meas.ne).ne
    calc eLpNorm (fun z => f (r • z) - Q.eval z) p (volume.restrict Ω)
        ≤ eLpNorm (fun _ : ℂ => (η : ℝ)) p (volume.restrict Ω) := by
          refine eLpNorm_mono_ae h_aesm_err ?_
          filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with z hz
          simpa [Real.norm_of_nonneg hη_pos.le] using h_unif_err z hz
      _ = ENNReal.ofReal η * (volume Ω) ^ (1 / p.toReal) := by
          rw [eLpNorm_const' _ hp0 hp_top]
          simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hη_pos.le]
      _ ≤ ENNReal.ofReal (δ.toReal / ((volume Ω) ^ (1 / p.toReal)).toReal) *
            (volume Ω) ^ (1 / p.toReal) := by
          gcongr; exact min_le_right _ _
      _ = ENNReal.ofReal δ.toReal := by
          nth_rw 2 [← h_vol_pow]
          rw [← ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg h_pow_pos.le),
            div_mul_cancel₀ _ h_pow_pos.ne']
      _ ≤ δ := ENNReal.ofReal_toReal_le
  have h_fr_f : eLpNorm (fun z => f z - f (r • z)) p (volume.restrict Ω) ≤ δ := by
    change eLpNorm (f - fun z => f (r • z)) p (volume.restrict Ω) ≤ δ
    rw [eLpNorm_sub_comm]
    exact hr_lt
  change eLpNorm (fun z => f z - Q.eval z) p (volume.restrict Ω) ≤ ε
  have h_eq : (fun z => f z - Q.eval z) =
      (fun z => (f z - f (r • z)) + (f (r • z) - Q.eval z)) := by
    ext z; ring
  rw [h_eq]
  have h_tri := eLpNorm_add_le (μ := volume.restrict Ω) (f := fun z => f z - f (r • z))
    (g := fun z => f (r • z) - Q.eval z) hp1
  exact h_tri.trans ((add_le_add h_fr_f h_eLp_Q).trans h_two_δ)

/-- **Farrell-Markushevich Theorem on the Open Unit Disk** `D = Metric.ball (0 : ℂ) 1`. -/
theorem farrell_markushevich_unitDisk {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_lp : MemLp f p (volume.restrict (Metric.ball 0 1)))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ P : Polynomial ℂ,
      eLpNorm (fun z => f z - P.eval z) p (volume.restrict (Metric.ball 0 1)) ≤ ε :=
  farrell_markushevich_ball one_pos hp1 hp_top hf_diff hf_lp hε

/-- **Farrell-Markushevich Reduction on Star-Shaped Domains**:
On any bounded open star-shaped domain `Ω ⊆ ℂ` (`r • closure Ω ⊆ Ω` for `0 < r < 1`),
if each radial dilation `z ↦ f (r • z)` admits uniform polynomial approximation on `Ω`,
then holomorphic polynomials are `L^p(Ω)`-dense for `f`. -/
theorem farrell_markushevich_starDomain {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_star : ∀ r ∈ Set.Ioo (0 : ℝ) 1, r • closure Ω ⊆ Ω)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : ℂ → ℂ} (hf_lp : MemLp f p (volume.restrict Ω))
    (hf_unif : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ η > 0,
      ∃ P : Polynomial ℂ, ∀ z ∈ Ω, ‖f (r • z) - P.eval z‖ ≤ η)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ P : Polynomial ℂ, eLpNorm (fun z => f z - P.eval z) p (volume.restrict Ω) ≤ ε := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ :=
    ENNReal.exists_pos_mul_lt (a := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top hε
  let δ : ℝ≥0∞ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos one_pos
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  have hδ_lt_top : δ < ∞ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  have h_two_δ : δ + δ ≤ ε := by
    have : δ * 2 ≤ ε :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (zero_le)).trans hδ₀_lt.le
    rwa [mul_two] at this
  have h_tend := radial_dilation_tendsto_eLpNorm hΩ_open hΩ_bdd hΩ_star hp1 hp_top hf_lp
  have h_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      eLpNorm (fun z => f (r • z) - f z) p (volume.restrict Ω) ≤ δ :=
    (ENNReal.tendsto_nhds_zero.mp h_tend) δ hδ_pos
  obtain ⟨r, hr_lt, hr_ioo⟩ := (h_ev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hr_pos : 0 < r := hr_ioo.1
  have hr1 : r < 1 := hr_ioo.2
  have hΩ_meas : volume Ω < ∞ := hΩ_bdd.measure_lt_top
  have hr_sub : r • Ω ⊆ Ω := (Set.smul_set_mono subset_closure).trans (hΩ_star r hr_ioo)
  have h_fr_aesm : AEStronglyMeasurable (fun z => f (r • z)) (volume.restrict Ω) :=
    hf_lp.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_radial_dilation hr_pos hr_sub)
  by_cases hΩ0 : volume Ω = 0
  · refine ⟨0, ?_⟩
    simp [Measure.restrict_eq_zero.mpr hΩ0]
  · have h_pow_pos : 0 < ((volume Ω) ^ (1 / p.toReal)).toReal := by
      rw [← ENNReal.toReal_rpow]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hΩ0 hΩ_meas.ne) _
    let η : ℝ := min 1 (δ.toReal / ((volume Ω) ^ (1 / p.toReal)).toReal)
    have hη_pos : 0 < η :=
      lt_min one_pos (div_pos (ENNReal.toReal_pos hδ_ne hδ_lt_top.ne) h_pow_pos)
    obtain ⟨P, hP⟩ := hf_unif r hr_ioo η hη_pos
    refine ⟨P, ?_⟩
    have h_vol_pow : ENNReal.ofReal ((volume Ω ^ (1 / p.toReal)).toReal) =
        volume Ω ^ (1 / p.toReal) :=
      ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg (by positivity) hΩ_meas.ne).ne
    have h_eLp_P : eLpNorm (fun z => f (r • z) - P.eval z) p (volume.restrict Ω) ≤ δ := by
      calc eLpNorm (fun z => f (r • z) - P.eval z) p (volume.restrict Ω)
          ≤ eLpNorm (fun _ : ℂ => (η : ℝ)) p (volume.restrict Ω) := by
            refine eLpNorm_mono_ae
              (h_fr_aesm.sub (polynomial_aestronglyMeasurable P (volume.restrict Ω))) ?_
            filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with z hz
            simpa [Real.norm_of_nonneg hη_pos.le] using hP z hz
        _ = ENNReal.ofReal η * (volume Ω) ^ (1 / p.toReal) := by
            rw [eLpNorm_const' _ hp0 hp_top]
            simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hη_pos.le]
        _ ≤ ENNReal.ofReal (δ.toReal / ((volume Ω) ^ (1 / p.toReal)).toReal) *
              (volume Ω) ^ (1 / p.toReal) := by
            gcongr; exact min_le_right _ _
        _ = ENNReal.ofReal δ.toReal := by
            nth_rw 2 [← h_vol_pow]
            rw [← ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg h_pow_pos.le),
              div_mul_cancel₀ _ h_pow_pos.ne']
        _ ≤ δ := ENNReal.ofReal_toReal_le
    have h_eq : (fun z => f z - P.eval z) =
        (fun z => (f z - f (r • z)) + (f (r • z) - P.eval z)) := by
      ext z; ring
    rw [h_eq]
    have h_tri := eLpNorm_add_le (μ := volume.restrict Ω) (f := fun z => f z - f (r • z))
      (g := fun z => f (r • z) - P.eval z) hp1
    have h_fr_f : eLpNorm (fun z => f z - f (r • z)) p (volume.restrict Ω) ≤ δ := by
      change eLpNorm (f - fun z => f (r • z)) p (volume.restrict Ω) ≤ δ
      rw [eLpNorm_sub_comm]
      exact hr_lt
    exact h_tri.trans ((add_le_add h_fr_f h_eLp_P).trans h_two_δ)

end FarrellMarkushevich
