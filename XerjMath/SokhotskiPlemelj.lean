module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace SokhotskiPlemelj

open Real Complex MeasureTheory intervalIntegral Filter Topology

/-- The truncated symmetric-neighborhood integral `(∫ x in -a..-δ, f x / x) + (∫ x in δ..b, f x / x)`. -/
noncomputable def pvTruncated (f : ℝ → ℂ) (a b δ : ℝ) : ℂ :=
  (∫ x in (-a)..(-δ), f x / (x : ℂ)) + (∫ x in δ..b, f x / (x : ℂ))

/-- The Cauchy principal value `p.v. ∫_{-a}^b f(x)/x dx = lim_{δ → 0⁺} pvTruncated f a b δ`. -/
noncomputable def pvIntegral (f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (pvTruncated f a b)

private lemma sub_mul_I_ne_zero (x σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) :
    (x : ℂ) - (σ * ε : ℂ) * I ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  rw [← Complex.ofReal_mul] at him
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_sub,
    Complex.zero_im] at him
  rcases hσ with rfl | rfl <;> linarith

private lemma g_intervalIntegrable {f : ℝ → ℂ} {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf_cont : ContinuousOn f (Set.Icc (-a) b))
    (hf_lip : ∀ x ∈ Set.Icc (-a) b, ‖f x - f 0‖ ≤ C * |x|) :
    IntervalIntegrable (fun x : ℝ => (f x - f 0) / (x : ℂ)) volume (-a) b := by
  let g : ℝ → ℂ := fun x => (f x - f 0) / (x : ℂ)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc (-a) b)) := by
    have h_cont_diff : ContinuousOn g (Set.Icc (-a) b \ {0}) := by
      refine (hf_cont.mono Set.sdiff_subset |>.sub continuousOn_const).div
        (Complex.continuous_ofReal.continuousOn.mono Set.sdiff_subset) ?_
      intro x hx
      exact Complex.ofReal_ne_zero.mpr hx.2
    have h_ae : AEStronglyMeasurable g (volume.restrict (Set.Icc (-a) b \ {0})) :=
      h_cont_diff.aestronglyMeasurable (measurableSet_Icc.diff (measurableSet_singleton 0))
    have h_eq : volume.restrict (Set.Ioc (-a) b) ≤ volume.restrict (Set.Icc (-a) b \ {0}) +
        volume.restrict ({0} : Set ℝ) := Measure.le_iff.mpr fun s _ =>
      calc volume.restrict (Set.Ioc (-a) b) s
          ≤ volume.restrict (Set.Icc (-a) b) s :=
            Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl s
        _ ≤ volume.restrict ((Set.Icc (-a) b \ {0}) ∪ {0}) s :=
            Measure.restrict_mono (by intro x hx; by_cases hx0 : x = 0 <;> simp [hx, hx0]) le_rfl s
        _ ≤ volume.restrict (Set.Icc (-a) b \ {0}) s + volume.restrict {0} s :=
            Measure.restrict_union_le _ _ s
    have h_ae_sing : AEStronglyMeasurable g (volume.restrict ({0} : Set ℝ)) := by
      rw [Measure.restrict_eq_zero.mpr (measure_singleton 0)]
      exact aestronglyMeasurable_zero_measure g
    exact (h_ae.add_measure h_ae_sing).mono_measure h_eq
  have h_int_Ioc : IntegrableOn g (Set.Ioc (-a) b) volume := by
    have h_bdd : ∀ᵐ x ∂volume.restrict (Set.Ioc (-a) b), ‖g x‖ ≤ max C 0 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun x hx => by
        by_cases hx0 : x = 0
        · simp [g, hx0]
        · simp only [g, norm_div, Complex.norm_real, Real.norm_eq_abs]
          have h_l := hf_lip x ⟨hx.1.le, hx.2⟩
          rw [div_le_iff₀ (abs_pos.mpr hx0)]
          exact h_l.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    exact IntegrableOn.of_bound measure_Ioc_lt_top hg_meas (max C 0) h_bdd
  refine ⟨h_int_Ioc, ?_⟩
  rw [Set.Ioc_eq_empty (by linarith)]
  exact integrableOn_empty

/-- Existence and explicit formula for the Cauchy principal value:
`pvTruncated f a b δ → ∫_{-a}^b (f(x) - f(0))/x dx + f(0) * (log b - log a)` as `δ → 0⁺`. -/
theorem tendsto_pvTruncated
    {f : ℝ → ℂ} {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf_cont : ContinuousOn f (Set.Icc (-a) b))
    (hf_lip : ∀ x ∈ Set.Icc (-a) b, ‖f x - f 0‖ ≤ C * |x|) :
    Tendsto (pvTruncated f a b) (𝓝[>] 0)
      (𝓝 ((∫ x in (-a)..b, (f x - f 0) / (x : ℂ)) +
        f 0 * ((Real.log b - Real.log a : ℝ) : ℂ))) := by
  let g : ℝ → ℂ := fun x => (f x - f 0) / (x : ℂ)
  have hg_int : IntervalIntegrable g volume (-a) b :=
    g_intervalIntegrable ha hb hf_cont hf_lip
  have hg_int_sub : ∀ u v, -a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable g volume u v := by
    intro u v hu huv hv
    exact hg_int.mono_set (by
      rw [Set.uIcc_of_le huv, Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc hu hv)
  have h_decomp : ∀ δ ∈ Set.Ioo 0 (min a b),
      pvTruncated f a b δ =
        (∫ x in (-a)..(-δ), g x) + (∫ x in δ..b, g x) +
          f 0 * ((Real.log b - Real.log a : ℝ) : ℂ) := by
    intro δ hδ
    have hδ_pos : 0 < δ := hδ.1
    have hδ_a : δ < a := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ_b : δ < b := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    have h_inv_int_neg : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (-a) (-δ) := by
      refine ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun x hx => ?_)
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact ne_of_lt (lt_of_le_of_lt hx.2 (neg_lt_zero.mpr hδ_pos))
    have h_inv_int_pos : IntervalIntegrable (fun x : ℝ => x⁻¹) volume δ b := by
      refine ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun x hx => ?_)
      rw [Set.uIcc_of_le hδ_b.le] at hx
      exact ne_of_gt (lt_of_lt_of_le hδ_pos hx.1)
    have h_inv_1 : ∫ x in (-a)..(-δ), (1 : ℂ) / (x : ℂ) =
        ((Real.log δ - Real.log a : ℝ) : ℂ) := by
      have h_real : ∫ x in (-a)..(-δ), (x : ℝ)⁻¹ = Real.log δ - Real.log a := by
        have h_deriv : ∀ x ∈ Set.uIcc (-a) (-δ), HasDerivAt Real.log x⁻¹ x := by
          intro x hx
          rw [Set.uIcc_of_le (by linarith)] at hx
          exact Real.hasDerivAt_log (ne_of_lt (lt_of_le_of_lt hx.2 (neg_lt_zero.mpr hδ_pos)))
        rw [integral_eq_sub_of_hasDerivAt h_deriv h_inv_int_neg, Real.log_neg_eq_log,
          Real.log_neg_eq_log]
      have h_c : (fun x : ℝ => (1 : ℂ) / (x : ℂ)) = fun x : ℝ => ((x⁻¹ : ℝ) : ℂ) := by
        ext x; simp
      rw [h_c, intervalIntegral.integral_ofReal, h_real]
    have h_inv_2 : ∫ x in δ..b, (1 : ℂ) / (x : ℂ) =
        ((Real.log b - Real.log δ : ℝ) : ℂ) := by
      have h_real : ∫ x in δ..b, (x : ℝ)⁻¹ = Real.log b - Real.log δ := by
        have h_deriv : ∀ x ∈ Set.uIcc δ b, HasDerivAt Real.log x⁻¹ x := by
          intro x hx
          rw [Set.uIcc_of_le hδ_b.le] at hx
          exact Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hδ_pos hx.1))
        exact integral_eq_sub_of_hasDerivAt h_deriv h_inv_int_pos
      have h_c : (fun x : ℝ => (1 : ℂ) / (x : ℂ)) = fun x : ℝ => ((x⁻¹ : ℝ) : ℂ) := by
        ext x; simp
      rw [h_c, intervalIntegral.integral_ofReal, h_real]
    have h_inv_int1 : IntervalIntegrable (fun x : ℝ => f 0 * (1 / (x : ℂ))) volume (-a) (-δ) := by
      refine IntervalIntegrable.const_mul ?_ (f 0)
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (Complex.continuous_ofReal.continuousOn) fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_lt (lt_of_le_of_lt hx.2 (neg_lt_zero.mpr hδ_pos)))
    have h_inv_int2 : IntervalIntegrable (fun x : ℝ => f 0 * (1 / (x : ℂ))) volume δ b := by
      refine IntervalIntegrable.const_mul ?_ (f 0)
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (Complex.continuous_ofReal.continuousOn) fun x hx => ?_
      rw [Set.uIcc_of_le hδ_b.le] at hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hδ_pos hx.1))
    have h_g1 := hg_int_sub (-a) (-δ) le_rfl (by linarith) (by linarith)
    have h_g2 := hg_int_sub δ b (by linarith) (by linarith) le_rfl
    have h1 : ∫ x in (-a)..(-δ), f x / (x : ℂ) =
        (∫ x in (-a)..(-δ), g x) + f 0 * ((Real.log δ - Real.log a : ℝ) : ℂ) := by
      have heq : (fun x : ℝ => f x / (x : ℂ)) = fun x => g x + f 0 * (1 / (x : ℂ)) := by
        ext x; simp only [g]; ring
      rw [heq, intervalIntegral.integral_add h_g1 h_inv_int1,
        intervalIntegral.integral_const_mul, h_inv_1]
    have h2 : ∫ x in δ..b, f x / (x : ℂ) =
        (∫ x in δ..b, g x) + f 0 * ((Real.log b - Real.log δ : ℝ) : ℂ) := by
      have heq : (fun x : ℝ => f x / (x : ℂ)) = fun x => g x + f 0 * (1 / (x : ℂ)) := by
        ext x; simp only [g]; ring
      rw [heq, intervalIntegral.integral_add h_g2 h_inv_int2,
        intervalIntegral.integral_const_mul, h_inv_2]
    unfold pvTruncated
    rw [h1, h2]
    push_cast
    ring
  have h_prim_cont : ContinuousAt (fun y => ∫ x in (-a)..y, g x) 0 := by
    have h_on : ContinuousOn (fun y => ∫ x in (-a)..y, g x) (Set.Icc (-a) b) := by
      simpa [Set.uIcc_of_le (by linarith : -a ≤ b)] using
        intervalIntegral.continuousOn_primitive_interval' hg_int Set.left_mem_uIcc
    have h_mem : Set.Icc (-a) b ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hb
    exact h_on.continuousAt h_mem
  have h_tend1 : Tendsto (fun δ : ℝ => ∫ x in (-a)..(-δ), g x) (𝓝[>] 0)
      (𝓝 (∫ x in (-a)..(0 : ℝ), g x)) := by
    have h_neg : Tendsto (fun δ : ℝ => -δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact h_prim_cont.tendsto.comp h_neg
  have h_tend2 : Tendsto (fun δ : ℝ => ∫ x in δ..b, g x) (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..b, g x)) := by
    have h_eq : ∀ δ ∈ Set.Ioo 0 (min a b),
        (∫ x in δ..b, g x) = (∫ x in (-a)..b, g x) - (∫ x in (-a)..δ, g x) := by
      intro δ hδ
      have hδ_pos : 0 < δ := hδ.1
      have hδ_b : δ < b := lt_of_lt_of_le hδ.2 (min_le_right _ _)
      have h1 := hg_int_sub (-a) δ (by linarith) (by linarith) (by linarith)
      have h2 := hg_int_sub δ b (by linarith) hδ_b.le le_rfl
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      ring
    have h_sub : Tendsto (fun δ : ℝ => (∫ x in (-a)..b, g x) - (∫ x in (-a)..δ, g x)) (𝓝[>] 0)
        (𝓝 ((∫ x in (-a)..b, g x) - (∫ x in (-a)..(0 : ℝ), g x))) :=
      tendsto_const_nhds.sub (h_prim_cont.tendsto.mono_left nhdsWithin_le_nhds)
    have h_adj : (∫ x in (-a)..b, g x) - (∫ x in (-a)..(0 : ℝ), g x) = ∫ x in (0 : ℝ)..b, g x := by
      have h1 := hg_int_sub (-a) 0 (by linarith) (by linarith) hb.le
      have h2 := hg_int_sub 0 b (by linarith) hb.le le_rfl
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      ring
    rw [h_adj] at h_sub
    exact h_sub.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT (lt_min ha hb)) fun δ hδ =>
      (h_eq δ hδ).symm)
  have h_sum_lim : Tendsto (fun δ : ℝ => (∫ x in (-a)..(-δ), g x) + (∫ x in δ..b, g x) +
      f 0 * ((Real.log b - Real.log a : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 ((∫ x in (-a)..b, g x) + f 0 * ((Real.log b - Real.log a : ℝ) : ℂ))) := by
    have h_adj : (∫ x in (-a)..(0 : ℝ), g x) + (∫ x in (0 : ℝ)..b, g x) = ∫ x in (-a)..b, g x := by
      have h1 := hg_int_sub (-a) 0 (by linarith) (by linarith) hb.le
      have h2 := hg_int_sub 0 b (by linarith) hb.le le_rfl
      exact intervalIntegral.integral_add_adjacent_intervals h1 h2
    simpa [h_adj] using (h_tend1.add h_tend2).add tendsto_const_nhds
  exact h_sum_lim.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT (lt_min ha hb)) fun δ hδ =>
    (h_decomp δ hδ).symm)

theorem pvIntegral_eq
    {f : ℝ → ℂ} {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf_cont : ContinuousOn f (Set.Icc (-a) b))
    (hf_lip : ∀ x ∈ Set.Icc (-a) b, ‖f x - f 0‖ ≤ C * |x|) :
    pvIntegral f a b =
      (∫ x in (-a)..b, (f x - f 0) / (x : ℂ)) +
        f 0 * ((Real.log b - Real.log a : ℝ) : ℂ) :=
  (tendsto_pvTruncated ha hb hf_cont hf_lip).limUnder_eq

private lemma tendsto_integral_inv_sub_eps_I
    {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun ε : ℝ => ∫ x in (-a)..b, (1 : ℂ) / ((x : ℂ) - (σ * ε : ℂ) * I))
      (𝓝[>] 0)
      (𝓝 (((Real.log b - Real.log a : ℝ) : ℂ) + (σ : ℂ) * I * (π : ℂ))) := by
  have h_int_eq : ∀ ε : ℝ, 0 < ε →
      (∫ x in (-a)..b, (1 : ℂ) / ((x : ℂ) - (σ * ε : ℂ) * I)) =
        (((1 / 2 : ℝ) * (Real.log (b ^ 2 + ε ^ 2) - Real.log (a ^ 2 + ε ^ 2)) : ℝ) : ℂ) +
          (σ : ℂ) * I * ((Real.arctan (b / ε) + Real.arctan (a / ε) : ℝ) : ℂ) := by
    intro ε hε
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have h_denom_pos : ∀ x : ℝ, 0 < x ^ 2 + ε ^ 2 := fun x => by positivity
    have h_split : (fun x : ℝ => (1 : ℂ) / ((x : ℂ) - (σ * ε : ℂ) * I)) =
        fun x : ℝ => (((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) +
          (σ : ℂ) * I * ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ)) := by
      ext x
      have h_ne1 : (x : ℂ) - (σ * ε : ℂ) * I ≠ 0 := sub_mul_I_ne_zero x σ ε hσ hε
      have h_ne2 : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
        have h0 : ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h_denom_pos x).ne'
        simpa using h0
      push_cast
      rw [mul_div_assoc', ← add_div, div_eq_div_iff h_ne1 h_ne2]
      have hσ_c : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
      calc (1 : ℂ) * (↑x ^ 2 + ↑ε ^ 2)
          = ↑x ^ 2 + (σ : ℂ) ^ 2 * ↑ε ^ 2 := by rw [hσ_c, one_mul, one_mul]
        _ = (↑x + (σ : ℂ) * ↑ε * I) * (↑x - (σ : ℂ) * ↑ε * I) := by
            linear_combination (↑σ * ↑ε) ^ 2 * Complex.I_sq
        _ = (↑x + (σ : ℂ) * I * ↑ε) * (↑x - (σ : ℂ) * ↑ε * I) := by ring
    have h_cont1 : Continuous (fun x : ℝ => x / (x ^ 2 + ε ^ 2)) :=
      continuous_id.div (by continuity) fun x => (h_denom_pos x).ne'
    have h_cont2 : Continuous (fun x : ℝ => ε / (x ^ 2 + ε ^ 2)) :=
      continuous_const.div (by continuity) fun x => (h_denom_pos x).ne'
    have h_int_c1 : IntervalIntegrable (fun x : ℝ => ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ)) volume (-a) b :=
      (Complex.continuous_ofReal.comp h_cont1).intervalIntegrable (-a) b
    have h_int_c2 : IntervalIntegrable (fun x : ℝ => (σ : ℂ) * I * ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ)) volume (-a) b :=
      ((Complex.continuous_ofReal.comp h_cont2).intervalIntegrable (-a) b).const_mul _
    rw [h_split, intervalIntegral.integral_add h_int_c1 h_int_c2,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
    have h_int1 : ∫ x in (-a)..b, x / (x ^ 2 + ε ^ 2) =
        (1 / 2 : ℝ) * (Real.log (b ^ 2 + ε ^ 2) - Real.log (a ^ 2 + ε ^ 2)) := by
      have h_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (t ^ 2 + ε ^ 2))
          (x / (x ^ 2 + ε ^ 2)) x := by
        intro x
        have hd_inner : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * x) x := by
          convert (hasDerivAt_pow 2 x).add (hasDerivAt_const x (ε ^ 2)) using 1
          ring
        have hd_log := (hd_inner.log (h_denom_pos x).ne').const_mul (1 / 2 : ℝ)
        refine hd_log.congr_deriv ?_
        field_simp
      rw [integral_eq_sub_of_hasDerivAt (fun x _ => h_deriv x) (h_cont1.intervalIntegrable _ _)]
      simp only [neg_sq]
      ring
    have h_int2 : ∫ x in (-a)..b, ε / (x ^ 2 + ε ^ 2) =
        Real.arctan (b / ε) + Real.arctan (a / ε) := by
      have h_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.arctan (t / ε))
          (ε / (x ^ 2 + ε ^ 2)) x := by
        intro x
        have hd_inner : HasDerivAt (fun t : ℝ => t / ε) (1 / ε) x :=
          (hasDerivAt_id x).div_const ε
        have hd_arc := hd_inner.arctan
        refine hd_arc.congr_deriv ?_
        have hε_ne : ε ≠ 0 := hε.ne'
        field_simp
        ring
      rw [integral_eq_sub_of_hasDerivAt (fun x _ => h_deriv x) (h_cont2.intervalIntegrable _ _)]
      rw [neg_div, Real.arctan_neg, sub_neg_eq_add]
    rw [h_int1, h_int2]
  have h_re_lim : Tendsto
      (fun ε : ℝ => (1 / 2 : ℝ) * (Real.log (b ^ 2 + ε ^ 2) - Real.log (a ^ 2 + ε ^ 2)))
      (𝓝[>] 0) (𝓝 (Real.log b - Real.log a)) := by
    have h_cont_b : ContinuousAt (fun ε : ℝ => Real.log (b ^ 2 + ε ^ 2)) 0 :=
      (Real.continuousAt_log (by positivity)).comp (continuousAt_const.add (continuous_pow 2).continuousAt)
    have h_cont_a : ContinuousAt (fun ε : ℝ => Real.log (a ^ 2 + ε ^ 2)) 0 :=
      (Real.continuousAt_log (by positivity)).comp (continuousAt_const.add (continuous_pow 2).continuousAt)
    have h_lim : Tendsto
        (fun ε : ℝ => (1 / 2 : ℝ) * (Real.log (b ^ 2 + ε ^ 2) - Real.log (a ^ 2 + ε ^ 2)))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * (Real.log (b ^ 2 + 0 ^ 2) - Real.log (a ^ 2 + 0 ^ 2)))) :=
      ((h_cont_b.tendsto.sub h_cont_a.tendsto).const_mul (1 / 2 : ℝ)).mono_left
        nhdsWithin_le_nhds
    have h_eq0 : (1 / 2 : ℝ) * (Real.log (b ^ 2 + 0 ^ 2) - Real.log (a ^ 2 + 0 ^ 2)) =
        Real.log b - Real.log a := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.log_pow, Nat.cast_ofNat]
      ring
    rwa [h_eq0] at h_lim
  have h_im_lim : Tendsto (fun ε : ℝ => Real.arctan (b / ε) + Real.arctan (a / ε))
      (𝓝[>] 0) (𝓝 π) := by
    have h_b : Tendsto (fun ε : ℝ => b / ε) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.pos_mul_atTop hb tendsto_inv_nhdsGT_zero
    have h_a : Tendsto (fun ε : ℝ => a / ε) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.pos_mul_atTop ha tendsto_inv_nhdsGT_zero
    have h_arc_b := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h_b
    have h_arc_a := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h_a
    have h_sum := h_arc_b.add h_arc_a
    simpa [add_halves] using h_sum
  have h_comb : Tendsto (fun ε : ℝ =>
      (((1 / 2 : ℝ) * (Real.log (b ^ 2 + ε ^ 2) - Real.log (a ^ 2 + ε ^ 2)) : ℝ) : ℂ) +
        (σ : ℂ) * I * ((Real.arctan (b / ε) + Real.arctan (a / ε) : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 (((Real.log b - Real.log a : ℝ) : ℂ) + (σ : ℂ) * I * (π : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp h_re_lim).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp h_im_lim).const_mul ((σ : ℂ) * I))
  exact h_comb.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε =>
    (h_int_eq ε hε).symm)

private theorem sokhotski_plemelj_signed
    {f : ℝ → ℂ} {a b C σ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : σ = 1 ∨ σ = -1)
    (hf_cont : ContinuousOn f (Set.Icc (-a) b))
    (hf_lip : ∀ x ∈ Set.Icc (-a) b, ‖f x - f 0‖ ≤ C * |x|) :
    Tendsto (fun ε : ℝ => ∫ x in (-a)..b, f x / ((x : ℂ) - (σ * ε : ℂ) * I))
      (𝓝[>] 0)
      (𝓝 (pvIntegral f a b + (σ : ℂ) * I * (π : ℂ) * f 0)) := by
  let F : ℝ → ℝ → ℂ := fun ε x => (f x - f 0) / ((x : ℂ) - (σ * ε : ℂ) * I)
  let g : ℝ → ℂ := fun x => (f x - f 0) / (x : ℂ)
  have hg_int : IntervalIntegrable g volume (-a) b :=
    g_intervalIntegrable ha hb hf_cont hf_lip
  have hF_dom : Tendsto (fun ε : ℝ => ∫ x in (-a)..b, F ε x) (𝓝[>] 0)
      (𝓝 (∫ x in (-a)..b, g x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => max C 0) ?_ ?_ (intervalIntegrable_const) ?_
    · refine Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => ?_
      have h_cont_F : ContinuousOn (F ε) (Set.Icc (-a) b) := by
        refine (hf_cont.sub continuousOn_const).div
          ((Complex.continuous_ofReal.sub continuous_const).continuousOn) ?_
        intro x _
        exact sub_mul_I_ne_zero x σ ε hσ hε
      have h_ae : AEStronglyMeasurable (F ε) (volume.restrict (Set.Icc (-a) b)) :=
        h_cont_F.aestronglyMeasurable measurableSet_Icc
      exact h_ae.mono_measure (Measure.restrict_mono (by
        rw [Set.uIoc_of_le (by linarith)]
        exact Set.Ioc_subset_Icc_self) le_rfl)
    · refine Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => ?_
      exact Filter.Eventually.of_forall fun x hx => by
        rw [Set.uIoc_of_le (by linarith)] at hx
        have h_lip := hf_lip x ⟨hx.1.le, hx.2⟩
        have h_denom : |x| ≤ ‖(x : ℂ) - (σ * ε : ℂ) * I‖ := by
          have h_sq : x ^ 2 ≤ Complex.normSq ((x : ℂ) - (σ * ε : ℂ) * I) := by
            rw [← Complex.ofReal_mul]
            simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
              Complex.ofReal_im, Complex.mul_im, add_zero, zero_sub]
            nlinarith [sq_nonneg (σ * ε)]
          have := Real.sqrt_le_sqrt h_sq
          simpa [Complex.norm_def, Real.sqrt_sq_eq_abs] using this
        have h_pos_d : 0 < ‖(x : ℂ) - (σ * ε : ℂ) * I‖ :=
          norm_pos_iff.mpr (sub_mul_I_ne_zero x σ ε hσ hε)
        simp only [F, norm_div]
        rw [div_le_iff₀ h_pos_d]
        calc ‖f x - f 0‖ ≤ C * |x| := h_lip
          _ ≤ (max C 0) * |x| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
          _ ≤ (max C 0) * ‖(x : ℂ) - (σ * ε : ℂ) * I‖ :=
            mul_le_mul_of_nonneg_left h_denom (le_max_right _ _)
    · have h0 : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact measure_singleton 0
      filter_upwards [h0] with x hx _
      have h_lim : Tendsto (fun ε : ℝ => (x : ℂ) - (σ * ε : ℂ) * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
        have h_c : ContinuousAt (fun ε : ℝ => (x : ℂ) - (σ * ε : ℂ) * I) 0 :=
          continuousAt_const.sub
            ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).mul continuousAt_const)
        simpa using h_c.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.div h_lim (Complex.ofReal_ne_zero.mpr hx)
  have h_inv_lim := tendsto_integral_inv_sub_eps_I ha hb hσ
  have h_sum := hF_dom.add (h_inv_lim.const_mul (f 0))
  have h_target : (∫ x in (-a)..b, g x) + f 0 * (((Real.log b - Real.log a : ℝ) : ℂ) +
      (σ : ℂ) * I * (π : ℂ)) =
      pvIntegral f a b + (σ : ℂ) * I * (π : ℂ) * f 0 := by
    rw [pvIntegral_eq ha hb hf_cont hf_lip]
    ring
  rw [h_target] at h_sum
  refine h_sum.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => ?_)
  have h_cont_F : ContinuousOn (F ε) (Set.Icc (-a) b) := by
    refine (hf_cont.sub continuousOn_const).div
      ((Complex.continuous_ofReal.sub continuous_const).continuousOn) ?_
    intro x _
    exact sub_mul_I_ne_zero x σ ε hσ hε
  have hF_int : IntervalIntegrable (F ε) volume (-a) b :=
    h_cont_F.intervalIntegrable_of_Icc (by linarith)
  have h_inv_int : IntervalIntegrable (fun x : ℝ => f 0 * ((1 : ℂ) / ((x : ℂ) - (σ * ε : ℂ) * I)))
      volume (-a) b := by
    refine IntervalIntegrable.const_mul ?_ (f 0)
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.div (Complex.continuous_ofReal.sub continuous_const) ?_
    intro x
    exact sub_mul_I_ne_zero x σ ε hσ hε
  have h_int_eq' : ∫ x in (-a)..b, f x / ((x : ℂ) - (σ * ε : ℂ) * I) =
      ∫ x in (-a)..b, (F ε x + f 0 * ((1 : ℂ) / ((x : ℂ) - (σ * ε : ℂ) * I))) :=
    intervalIntegral.integral_congr fun x _ => by simp only [F]; ring
  dsimp only
  rw [h_int_eq', intervalIntegral.integral_add hF_int h_inv_int, intervalIntegral.integral_const_mul]

/-- **Sokhotski-Plemelj theorem (`-iε` shift)**:
`lim_{ε → 0⁺} ∫_{-a}^b f(x) / (x - iε) dx = p.v. ∫_{-a}^b f(x) / x dx + iπ f(0)`. -/
theorem sokhotski_plemelj_plus
    {f : ℝ → ℂ} {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf_cont : ContinuousOn f (Set.Icc (-a) b))
    (hf_lip : ∀ x ∈ Set.Icc (-a) b, ‖f x - f 0‖ ≤ C * |x|) :
    Tendsto (fun ε : ℝ => ∫ x in (-a)..b, f x / ((x : ℂ) - (ε : ℂ) * I))
      (𝓝[>] 0)
      (𝓝 (pvIntegral f a b + I * (π : ℂ) * f 0)) := by
  simpa using sokhotski_plemelj_signed ha hb (Or.inl rfl) hf_cont hf_lip

/-- **Sokhotski-Plemelj theorem (`+iε` shift)**:
`lim_{ε → 0⁺} ∫_{-a}^b f(x) / (x + iε) dx = p.v. ∫_{-a}^b f(x) / x dx - iπ f(0)`. -/
theorem sokhotski_plemelj_minus
    {f : ℝ → ℂ} {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf_cont : ContinuousOn f (Set.Icc (-a) b))
    (hf_lip : ∀ x ∈ Set.Icc (-a) b, ‖f x - f 0‖ ≤ C * |x|) :
    Tendsto (fun ε : ℝ => ∫ x in (-a)..b, f x / ((x : ℂ) + (ε : ℂ) * I))
      (𝓝[>] 0)
      (𝓝 (pvIntegral f a b - I * (π : ℂ) * f 0)) := by
  simpa [sub_eq_add_neg, neg_mul] using
    sokhotski_plemelj_signed ha hb (Or.inr rfl) hf_cont hf_lip

end SokhotskiPlemelj
