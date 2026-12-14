module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Berger-Kazdan Comparison Theorem and Wirtinger Inequality

Formalization of:
1. **Wirtinger's inequality** (`wirtinger_ineq`, `wirtinger_eq_iff`):
   for `L > 0` and any `C¹` function `y : ℝ → ℝ` on `[0, L]` with `y(0) = y(L) = 0`,
   `(π / L)² ∫_0^L y(t)² dt ≤ ∫_0^L y'(t)² dt`,
   with equality if and only if `y(t) = c * sin(π t / L)` on `[0, L]`.
2. **Berger-Kazdan comparison theorem** (`berger_kazdan_ineq`, `berger_kazdan_eq_iff`):
   for any `C²` solution `y` of `y'' + q(t) y = 0` on `[0, π]` with `q` continuous on `[0, π]`,
   `y(0) = y(π) = 0`, and `y > 0` on `(0, π)`,
   `∫_0^π q(t) sin²(t) dt ≤ π / 2`,
   with equality if and only if `y(t) = c * sin(t)` for some `c > 0` and `q(t) = 1` on `[0, π]`.
-/

noncomputable section

open Filter Topology MeasureTheory intervalIntegral

public section

namespace BergerKazdan

section Helpers

private lemma integral_cos_sq_zero_pi :
    ∫ t in (0 : ℝ)..Real.pi, (Real.cos t) ^ 2 = Real.pi / 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x => x / 2 + Real.sin x * Real.cos x / 2) ((Real.cos t) ^ 2) t := by
    intro t _
    have h1 := ((hasDerivAt_id t).div_const 2).add
      (((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).div_const 2)
    convert h1 using 1
    · ext x; simp
    · nlinarith [Real.sin_sq_add_cos_sq t]
  have hint : IntervalIntegrable (fun t => (Real.cos t) ^ 2) volume 0 Real.pi :=
    (Real.continuous_cos.pow 2).intervalIntegrable 0 Real.pi
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_zero, Real.sin_pi]

private lemma sin_pos_of_mem_Ioo {L t : ℝ} (hL : 0 < L) (ht : t ∈ Set.Ioo 0 L) :
    0 < Real.sin (Real.pi * t / L) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos Real.pi_pos ht.1) hL
  · rw [div_lt_iff₀ hL]
    nlinarith [Real.pi_pos, ht.2]

private lemma sin_ne_zero_of_mem_Icc_sub {L ε t : ℝ} (hL : 0 < L)
    (hε : 0 < ε) (ht : t ∈ Set.Icc ε (L - ε)) :
    Real.sin (Real.pi * t / L) ≠ 0 :=
  (sin_pos_of_mem_Ioo hL ⟨lt_of_lt_of_le hε ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩).ne'

private lemma integral_eq_zero_of_nonneg_of_continuousOn
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    (hint : ∫ t in a..b, f t = 0) :
    ∀ t ∈ Set.Icc a b, f t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < f t := lt_of_le_of_ne (hf_nonneg t ht) (Ne.symm hne)
  have hcont_at : ContinuousWithinAt f (Set.Icc a b) t := hf_cont t ht
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨δ, hδ, hδ_prop⟩ := hcont_at (f t / 2) (by linarith)
  let c : ℝ := max a (t - δ / 2)
  let d : ℝ := min b (t + δ / 2)
  have hcd : c < d := by
    dsimp [c, d]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [ht.1]⟩, ⟨by linarith [ht.2], by linarith⟩⟩
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hsub_cd : Set.Icc c d ⊆ Set.Icc a b := fun s hs => ⟨hac.trans hs.1, hs.2.trans hdb⟩
  have hf_int : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable_of_Icc hab.le
  have h_lower : ∀ s ∈ Set.Icc c d, f t / 2 ≤ f s := by
    intro s hs
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      have hs1 : t - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
      have hs2 : s ≤ t + δ / 2 := hs.2.trans (min_le_right _ _)
      constructor <;> linarith
    have hdist_f := hδ_prop (hsub_cd hs) hdist
    rw [Real.dist_eq, abs_lt] at hdist_f
    linarith

  have h_int_cd : (d - c) * (f t / 2) ≤ ∫ s in c..d, f s := by
    have h1 : ∫ _ in c..d, (f t / 2) = (d - c) * (f t / 2) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← h1]
    have hsub_uIcc : Set.uIcc c d ⊆ Set.uIcc a b :=
      Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hac, hcd.le.trans hdb⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨hac.trans hcd.le, hdb⟩))
    exact intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
      (hf_int.mono_set hsub_uIcc) h_lower
  have h_ac : 0 ≤ ∫ s in a..c, f s :=
    intervalIntegral.integral_nonneg hac fun s hs =>
      hf_nonneg s ⟨hs.1, hs.2.trans (hcd.le.trans hdb)⟩
  have h_db : 0 ≤ ∫ s in d..b, f s :=
    intervalIntegral.integral_nonneg hdb fun s hs =>
      hf_nonneg s ⟨(hac.trans hcd.le).trans hs.1, hs.2⟩
  have h_split1 : (∫ s in a..c, f s) + (∫ s in c..d, f s) = ∫ s in a..d, f s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
        (Set.mem_uIcc.mpr (Or.inl ⟨hac, hcd.le.trans hdb⟩))))
      (hf_int.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hac, hcd.le.trans hdb⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨hac.trans hcd.le, hdb⟩))))
  have h_split2 : (∫ s in a..d, f s) + (∫ s in d..b, f s) = ∫ s in a..b, f s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
        (Set.mem_uIcc.mpr (Or.inl ⟨hac.trans hcd.le, hdb⟩))))
      (hf_int.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hac.trans hcd.le, hdb⟩))
        (Set.right_mem_uIcc)))
  have h_pos_int : 0 < (d - c) * (f t / 2) := mul_pos (sub_pos.mpr hcd) (by linarith)
  linarith


end Helpers

section Wirtinger

private lemma wirtinger_pointwise_identity {L : ℝ} (hL : 0 < L)
    {y y' : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Ioo 0 L)
    (hy : HasDerivAt y (y' t) t) :
    HasDerivAt
      (fun x => (y x) ^ 2 * (Real.pi / L * Real.cos (Real.pi * x / L)) / Real.sin (Real.pi * x / L))
      ((y' t) ^ 2 - (Real.pi / L) ^ 2 * (y t) ^ 2 -
        (y' t - y t * (Real.pi / L * Real.cos (Real.pi * t / L)) / Real.sin (Real.pi * t / L)) ^ 2)
      t := by
  have hsin_ne : Real.sin (Real.pi * t / L) ≠ 0 := (sin_pos_of_mem_Ioo hL ht).ne'
  have harg : HasDerivAt (fun x => Real.pi * x / L) (Real.pi / L) t := by
    have h1 : HasDerivAt (fun x => Real.pi / L * x) (Real.pi / L * 1) t :=
      (hasDerivAt_id t).const_mul (Real.pi / L)
    convert h1 using 1
    · ext x; ring
    · ring
  have hsin : HasDerivAt (fun x => Real.sin (Real.pi * x / L))
      (Real.cos (Real.pi * t / L) * (Real.pi / L)) t :=
    harg.sin
  have hcos : HasDerivAt (fun x => Real.cos (Real.pi * x / L))
      (-Real.sin (Real.pi * t / L) * (Real.pi / L)) t :=
    harg.cos
  have hnum : HasDerivAt
      (fun x => (y x) ^ 2 * (Real.pi / L * Real.cos (Real.pi * x / L)))
      ((2 * y t * y' t) * (Real.pi / L * Real.cos (Real.pi * t / L)) +
        (y t) ^ 2 * (Real.pi / L * (-Real.sin (Real.pi * t / L) * (Real.pi / L))))
      t := by
    have hy2 : HasDerivAt (fun x => (y x) ^ 2) (2 * y t * y' t) t := by
      convert hy.mul hy using 1
      · ext x; simp [sq]
      · ring
    exact hy2.mul (hcos.const_mul (Real.pi / L))
  have hdiv := hnum.div hsin hsin_ne
  convert hdiv using 1
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * t / L)
  field_simp [hsin_ne]
  nlinarith [hsc]

private lemma tendsto_sin_div_self_nhdsWithin :
    Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
  have h := Real.hasDerivAt_sin 0
  rw [hasDerivAt_iff_tendsto_slope, Real.cos_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
  simp [slope_def_field, Real.sin_zero]

private lemma wirtinger_boundary_tendsto_zero {L : ℝ} (hL : 0 < L)
    {y y' : ℝ → ℝ} (hy0 : y 0 = 0) (hy : HasDerivAt y (y' 0) 0) :
    Tendsto (fun ε : ℝ =>
      (y ε) ^ 2 * (Real.pi / L * Real.cos (Real.pi * ε / L)) / Real.sin (Real.pi * ε / L))
      (𝓝[>] 0) (𝓝 0) := by
  have h_y : Tendsto y (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto y (𝓝[>] 0) (𝓝 (y 0)) := hy.continuousAt.continuousWithinAt
    rwa [hy0] at h0
  have h_slope : Tendsto (fun ε : ℝ => y ε / ε) (𝓝[>] 0) (𝓝 (y' 0)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hy
    have h2 : Tendsto (slope y 0) (𝓝[>] 0) (𝓝 (y' 0)) :=
      h1.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp [slope_def_field, hy0]
  have h_arg : Tendsto (fun ε : ℝ => Real.pi * ε / L) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : ContinuousAt (fun ε : ℝ => Real.pi * ε / L) 0 :=
        ((continuous_const.mul continuous_id).div_const L).continuousAt
      rw [ContinuousAt, mul_zero, zero_div] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact ne_of_gt (div_pos (mul_pos Real.pi_pos hε) hL)
  have h_sin_div : Tendsto (fun ε : ℝ => (Real.pi * ε / L) / Real.sin (Real.pi * ε / L))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 := (tendsto_sin_div_self_nhdsWithin.comp h_arg).inv₀ one_ne_zero
    simpa [inv_one] using h1
  have h_cos : Tendsto (fun ε : ℝ => Real.cos (Real.pi * ε / L)) (𝓝[>] 0) (𝓝 1) := by
    have : (1 : ℝ) = Real.cos (Real.pi * 0 / L) := by simp [Real.cos_zero]
    nth_rw 1 [this]
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id |>.div_const L)).continuousAt.continuousWithinAt
  have hprod := ((h_y.mul h_slope).mul h_sin_div).mul h_cos
  simp only [zero_mul, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  field_simp [hε.ne', Real.pi_ne_zero, hL.ne']

private lemma wirtinger_boundary_tendsto_L {L : ℝ} (hL : 0 < L)
    {y y' : ℝ → ℝ} (hyL : y L = 0) (hy : HasDerivAt y (y' L) L) :
    Tendsto (fun ε : ℝ =>
      (y (L - ε)) ^ 2 * (Real.pi / L * Real.cos (Real.pi * (L - ε) / L)) /
        Real.sin (Real.pi * (L - ε) / L))
      (𝓝[>] 0) (𝓝 0) := by
  let z : ℝ → ℝ := fun u => y (L - u)
  let z' : ℝ → ℝ := fun u => -y' (L - u)
  have hz0 : z 0 = 0 := by simp [z, hyL]
  have hz : HasDerivAt z (z' 0) 0 := by
    have hsub : HasDerivAt (fun u : ℝ => L - u) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub L
    have hcomp := hy.comp_of_eq 0 hsub (by simp)
    convert hcomp using 1
    · ext u; rfl
    · dsimp [z']; simp
  have hlim := (wirtinger_boundary_tendsto_zero hL hz0 hz).neg
  simp only [neg_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  have hsin_eq : Real.sin (Real.pi * (L - ε) / L) = Real.sin (Real.pi * ε / L) := by
    have h1 : Real.pi * (L - ε) / L = Real.pi - Real.pi * ε / L := by
      field_simp [hL.ne']
    rw [h1, Real.sin_pi_sub]
  have hcos_eq : Real.cos (Real.pi * (L - ε) / L) = -Real.cos (Real.pi * ε / L) := by
    have h1 : Real.pi * (L - ε) / L = Real.pi - Real.pi * ε / L := by
      field_simp [hL.ne']
    rw [h1, Real.cos_pi_sub]
  simp only [z, hsin_eq, hcos_eq]
  ring

/-- **Wirtinger's inequality**: for `L > 0` and any `C¹` function `y : ℝ → ℝ` on `[0, L]`
with `y(0) = y(L) = 0`, `(π / L)² ∫_0^L y(t)² dt ≤ ∫_0^L y'(t)² dt`. -/
theorem wirtinger_ineq {L : ℝ} (hL : 0 < L)
    (y y' : ℝ → ℝ)
    (hy_cont : ContinuousOn y (Set.Icc 0 L))
    (hy' : ∀ t ∈ Set.Icc 0 L, HasDerivAt y (y' t) t)
    (hy'_cont : ContinuousOn y' (Set.Icc 0 L))
    (hy0 : y 0 = 0) (hyL : y L = 0) :
    (Real.pi / L) ^ 2 * ∫ t in (0 : ℝ)..L, (y t) ^ 2 ≤
      ∫ t in (0 : ℝ)..L, (y' t) ^ 2 := by
  let f : ℝ → ℝ := fun t => (y' t) ^ 2 - (Real.pi / L) ^ 2 * (y t) ^ 2
  let B : ℝ → ℝ := fun x =>
    (y x) ^ 2 * (Real.pi / L * Real.cos (Real.pi * x / L)) / Real.sin (Real.pi * x / L)
  let R : ℝ → ℝ := fun t =>
    (y' t - y t * (Real.pi / L * Real.cos (Real.pi * t / L)) / Real.sin (Real.pi * t / L)) ^ 2
  have hf_cont : ContinuousOn f (Set.Icc 0 L) :=
    (hy'_cont.pow 2).sub (continuousOn_const.mul (hy_cont.pow 2))
  have hf_int : IntervalIntegrable f volume 0 L := hf_cont.intervalIntegrable_of_Icc hL.le
  have h_sub_ge : ∀ ε ∈ Set.Ioo (0 : ℝ) (L / 2),
      B (L - ε) - B ε ≤ ∫ t in ε..(L - ε), f t := by
    intro ε hε
    have hε_le : ε ≤ L - ε := by linarith [hε.2]
    have hsub_Icc : Set.Icc ε (L - ε) ⊆ Set.Icc 0 L := fun t ht =>
      ⟨le_trans hε.1.le ht.1, le_trans ht.2 (by linarith [hε.1])⟩
    have hsin_cont : ContinuousOn (fun t => Real.sin (Real.pi * t / L)) (Set.Icc ε (L - ε)) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id |>.div_const L)).continuousOn
    have hR_cont : ContinuousOn R (Set.Icc ε (L - ε)) := by
      refine ContinuousOn.pow ?_ 2
      refine (hy'_cont.mono hsub_Icc).sub ?_
      refine ContinuousOn.div ?_ hsin_cont (fun t ht => sin_ne_zero_of_mem_Icc_sub hL hε.1 ht)
      exact (hy_cont.mono hsub_Icc).mul
        (continuousOn_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id |>.div_const L)).continuousOn)
    have hR_int : IntervalIntegrable R volume ε (L - ε) := hR_cont.intervalIntegrable_of_Icc hε_le
    have hf_sub_int : IntervalIntegrable f volume ε (L - ε) :=
      (hf_cont.mono hsub_Icc).intervalIntegrable_of_Icc hε_le
    have h_deriv : ∀ t ∈ Set.uIcc ε (L - ε), HasDerivAt B (f t - R t) t := by
      intro t ht
      rw [Set.uIcc_of_le hε_le] at ht
      have ht_oo : t ∈ Set.Ioo 0 L := ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hε.1])⟩
      exact wirtinger_pointwise_identity hL ht_oo (hy' t (hsub_Icc ht))
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (hf_sub_int.sub hR_int)
    have h_sub_eq : ∫ t in ε..(L - ε), (f t - R t) =
        (∫ t in ε..(L - ε), f t) - ∫ t in ε..(L - ε), R t :=
      intervalIntegral.integral_sub hf_sub_int hR_int
    have hR_nonneg : 0 ≤ ∫ t in ε..(L - ε), R t :=
      intervalIntegral.integral_nonneg hε_le fun t _ => sq_nonneg _
    linarith

  have hB_lim : Tendsto (fun ε : ℝ => B (L - ε) - B ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 := wirtinger_boundary_tendsto_L hL hyL (hy' L ⟨hL.le, le_rfl⟩)
    have h2 := wirtinger_boundary_tendsto_zero hL hy0 (hy' 0 ⟨le_rfl, hL.le⟩)
    simpa using h1.sub h2
  have hf_lim : Tendsto (fun ε : ℝ => ∫ t in ε..(L - ε), f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..L, f t)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hL.le⟩)
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have h_ev := Ioo_mem_nhdsGT (lt_min (half_pos hL) (div_pos hδ (by positivity : (0 : ℝ) < 2 * (M + 1))))
    filter_upwards [h_ev] with ε hε
    have hε_half : ε < L / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε_bound : ε < δ / (2 * (M + 1)) := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hsub1 : Set.uIcc 0 ε ⊆ Set.uIcc 0 L :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith⟩))
    have hsub2 : Set.uIcc ε (L - ε) ⊆ Set.uIcc 0 L :=
      Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith [hε.1]⟩))
    have hsub3 : Set.uIcc (L - ε) L ⊆ Set.uIcc 0 L :=
      Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith [hε.1]⟩))
        Set.right_mem_uIcc
    have h_adj1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set hsub1) (hf_int.mono_set hsub2)
    have h_adj2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith [hε.1]⟩))))
      (hf_int.mono_set hsub3)
    have h_diff : (∫ t in ε..(L - ε), f t) - ∫ t in (0 : ℝ)..L, f t =
        -((∫ t in (0 : ℝ)..ε, f t) + ∫ t in (L - ε)..L, f t) := by linarith
    have h_b1 : ‖∫ t in (0 : ℝ)..ε, f t‖ ≤ M * |ε - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
        rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hM t ⟨h1.le, h2.trans (by linarith)⟩
        · linarith [hε.1]
    have h_b2 : ‖∫ t in (L - ε)..L, f t‖ ≤ M * |L - (L - ε)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
        rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hM t ⟨le_trans (by linarith) h1.le, h2⟩
        · linarith [hε.1]
    rw [Real.dist_eq, h_diff, abs_neg]
    have h_b1' : |∫ t in (0 : ℝ)..ε, f t| ≤ M * ε := by
      simpa [Real.norm_eq_abs, abs_of_pos hε.1] using h_b1
    have h_b2' : |∫ t in (L - ε)..L, f t| ≤ M * ε := by
      have : L - (L - ε) = ε := by ring
      rw [this, abs_of_pos hε.1] at h_b2
      simpa [Real.norm_eq_abs] using h_b2
    have hM_lt : 2 * M * ε < δ := by
      have h1 : 2 * (M + 1) * ε < δ := by
        rw [lt_div_iff₀ (by positivity)] at hε_bound
        linarith

      nlinarith [hε.1]
    calc |(∫ t in (0 : ℝ)..ε, f t) + ∫ t in (L - ε)..L, f t|
        ≤ |∫ t in (0 : ℝ)..ε, f t| + |∫ t in (L - ε)..L, f t| := abs_add_le _ _
      _ ≤ M * ε + M * ε := add_le_add h_b1' h_b2'
      _ < δ := by linarith
  have h_ge : 0 ≤ ∫ t in (0 : ℝ)..L, f t := by
    refine le_of_tendsto_of_tendsto hB_lim hf_lim ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with ε hε
    exact h_sub_ge ε hε
  have hy_int : IntervalIntegrable (fun t => (y t) ^ 2) volume 0 L :=
    (hy_cont.pow 2).intervalIntegrable_of_Icc hL.le
  have hy'_int : IntervalIntegrable (fun t => (y' t) ^ 2) volume 0 L :=
    (hy'_cont.pow 2).intervalIntegrable_of_Icc hL.le
  have h_eq : ∫ t in (0 : ℝ)..L, f t =
      (∫ t in (0 : ℝ)..L, (y' t) ^ 2) - (Real.pi / L) ^ 2 * ∫ t in (0 : ℝ)..L, (y t) ^ 2 := by
    dsimp [f]
    rw [intervalIntegral.integral_sub hy'_int (hy_int.const_mul _), intervalIntegral.integral_const_mul]
  linarith

/-- **Equality case in Wirtinger's inequality**:
`(π / L)² ∫_0^L y(t)² dt = ∫_0^L y'(t)² dt` if and only if `y(t) = c * sin(π t / L)` on `[0, L]`. -/
theorem wirtinger_eq_iff {L : ℝ} (hL : 0 < L)
    (y y' : ℝ → ℝ)
    (hy_cont : ContinuousOn y (Set.Icc 0 L))
    (hy' : ∀ t ∈ Set.Icc 0 L, HasDerivAt y (y' t) t)
    (hy'_cont : ContinuousOn y' (Set.Icc 0 L))
    (hy0 : y 0 = 0) (hyL : y L = 0) :
    ∫ t in (0 : ℝ)..L, (y' t) ^ 2 = (Real.pi / L) ^ 2 * ∫ t in (0 : ℝ)..L, (y t) ^ 2 ↔
      ∃ c : ℝ, ∀ t ∈ Set.Icc 0 L, y t = c * Real.sin (Real.pi * t / L) := by
  let f : ℝ → ℝ := fun t => (y' t) ^ 2 - (Real.pi / L) ^ 2 * (y t) ^ 2
  let B : ℝ → ℝ := fun x =>
    (y x) ^ 2 * (Real.pi / L * Real.cos (Real.pi * x / L)) / Real.sin (Real.pi * x / L)
  let R : ℝ → ℝ := fun t =>
    (y' t - y t * (Real.pi / L * Real.cos (Real.pi * t / L)) / Real.sin (Real.pi * t / L)) ^ 2
  have hf_cont : ContinuousOn f (Set.Icc 0 L) :=
    (hy'_cont.pow 2).sub (continuousOn_const.mul (hy_cont.pow 2))
  have hf_int : IntervalIntegrable f volume 0 L := hf_cont.intervalIntegrable_of_Icc hL.le
  have hy_int : IntervalIntegrable (fun t => (y t) ^ 2) volume 0 L :=
    (hy_cont.pow 2).intervalIntegrable_of_Icc hL.le
  have hy'_int : IntervalIntegrable (fun t => (y' t) ^ 2) volume 0 L :=
    (hy'_cont.pow 2).intervalIntegrable_of_Icc hL.le
  have hf_eq : ∫ t in (0 : ℝ)..L, f t =
      (∫ t in (0 : ℝ)..L, (y' t) ^ 2) - (Real.pi / L) ^ 2 * ∫ t in (0 : ℝ)..L, (y t) ^ 2 := by
    dsimp [f]
    rw [intervalIntegral.integral_sub hy'_int (hy_int.const_mul _), intervalIntegral.integral_const_mul]
  have hB_lim : Tendsto (fun ε : ℝ => B (L - ε) - B ε) (𝓝[>] 0) (𝓝 0) :=
    (wirtinger_boundary_tendsto_L hL hyL (hy' L ⟨hL.le, le_rfl⟩)).sub
      (wirtinger_boundary_tendsto_zero hL hy0 (hy' 0 ⟨le_rfl, hL.le⟩)) |> fun h => by
        simpa using h
  have hf_lim : Tendsto (fun ε : ℝ => ∫ t in ε..(L - ε), f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..L, f t)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hL.le⟩)
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have h_ev := Ioo_mem_nhdsGT (lt_min (half_pos hL) (div_pos hδ (by positivity : (0 : ℝ) < 2 * (M + 1))))
    filter_upwards [h_ev] with ε hε
    have hε_half : ε < L / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε_bound : ε < δ / (2 * (M + 1)) := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hsub1 : Set.uIcc 0 ε ⊆ Set.uIcc 0 L :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith⟩))
    have hsub2 : Set.uIcc ε (L - ε) ⊆ Set.uIcc 0 L :=
      Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith [hε.1]⟩))
    have hsub3 : Set.uIcc (L - ε) L ⊆ Set.uIcc 0 L :=
      Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith [hε.1]⟩))
        Set.right_mem_uIcc
    have h_adj1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set hsub1) (hf_int.mono_set hsub2)
    have h_adj2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith [hε.1]⟩))))
      (hf_int.mono_set hsub3)
    have h_diff : (∫ t in ε..(L - ε), f t) - ∫ t in (0 : ℝ)..L, f t =
        -((∫ t in (0 : ℝ)..ε, f t) + ∫ t in (L - ε)..L, f t) := by linarith
    have h_b1 : |∫ t in (0 : ℝ)..ε, f t| ≤ M * ε := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ε) (f := f) (C := M)
        fun t ht => by
          rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hM t ⟨h1.le, h2.trans (by linarith)⟩
          · linarith [hε.1]
      simpa [Real.norm_eq_abs, abs_of_pos hε.1] using h1
    have h_b2 : |∫ t in (L - ε)..L, f t| ≤ M * ε := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := L - ε) (b := L) (f := f) (C := M)
        fun t ht => by
          rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hM t ⟨le_trans (by linarith) h1.le, h2⟩
          · linarith [hε.1]
      have : L - (L - ε) = ε := by ring
      rw [this, abs_of_pos hε.1] at h1
      simpa [Real.norm_eq_abs] using h1
    have hM_lt : 2 * M * ε < δ := by
      have h1 : 2 * (M + 1) * ε < δ := by
        rw [lt_div_iff₀ (by positivity)] at hε_bound
        linarith
      nlinarith [hε.1]
    rw [Real.dist_eq, h_diff, abs_neg]
    calc |(∫ t in (0 : ℝ)..ε, f t) + ∫ t in (L - ε)..L, f t|
        ≤ |∫ t in (0 : ℝ)..ε, f t| + |∫ t in (L - ε)..L, f t| := abs_add_le _ _
      _ ≤ M * ε + M * ε := add_le_add h_b1 h_b2
      _ < δ := by linarith
  have h_ftc_eq : ∀ ε ∈ Set.Ioo (0 : ℝ) (L / 2),
      ∫ t in ε..(L - ε), R t = (∫ t in ε..(L - ε), f t) - (B (L - ε) - B ε) := by
    intro ε hε
    have hε_le : ε ≤ L - ε := by linarith [hε.2]
    have hsub_Icc : Set.Icc ε (L - ε) ⊆ Set.Icc 0 L := fun t ht =>
      ⟨le_trans hε.1.le ht.1, le_trans ht.2 (by linarith [hε.1])⟩
    have hsin_cont : ContinuousOn (fun t => Real.sin (Real.pi * t / L)) (Set.Icc ε (L - ε)) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id |>.div_const L)).continuousOn
    have hR_cont : ContinuousOn R (Set.Icc ε (L - ε)) := by
      refine ContinuousOn.pow ?_ 2
      refine (hy'_cont.mono hsub_Icc).sub ?_
      refine ContinuousOn.div ?_ hsin_cont (fun t ht => sin_ne_zero_of_mem_Icc_sub hL hε.1 ht)
      exact (hy_cont.mono hsub_Icc).mul
        (continuousOn_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id |>.div_const L)).continuousOn)
    have hR_int : IntervalIntegrable R volume ε (L - ε) := hR_cont.intervalIntegrable_of_Icc hε_le
    have hf_sub_int : IntervalIntegrable f volume ε (L - ε) :=
      (hf_cont.mono hsub_Icc).intervalIntegrable_of_Icc hε_le
    have h_deriv : ∀ t ∈ Set.uIcc ε (L - ε), HasDerivAt B (f t - R t) t := by
      intro t ht
      rw [Set.uIcc_of_le hε_le] at ht
      have ht_oo : t ∈ Set.Ioo 0 L := ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hε.1])⟩
      exact wirtinger_pointwise_identity hL ht_oo (hy' t (hsub_Icc ht))
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (hf_sub_int.sub hR_int)
    have h_sub_eq : ∫ t in ε..(L - ε), (f t - R t) =
        (∫ t in ε..(L - ε), f t) - ∫ t in ε..(L - ε), R t :=
      intervalIntegral.integral_sub hf_sub_int hR_int
    linarith
  constructor
  · intro heq
    have hf_zero : ∫ t in (0 : ℝ)..L, f t = 0 := by linarith
    have hR_zero_on : ∀ δ ∈ Set.Ioo (0 : ℝ) (L / 2), ∫ t in δ..(L - δ), R t = 0 := by
      intro δ hδ
      have h_le : ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
          ∫ t in δ..(L - δ), R t ≤ (∫ t in ε..(L - ε), f t) - (B (L - ε) - B ε) := by
        intro ε hε
        have hε_oo : ε ∈ Set.Ioo (0 : ℝ) (L / 2) := ⟨hε.1, lt_trans hε.2 hδ.2⟩
        rw [← h_ftc_eq ε hε_oo]
        have hε_le : ε ≤ L - ε := by linarith [hε_oo.2]
        have hsub_Icc : Set.Icc ε (L - ε) ⊆ Set.Icc 0 L := fun t ht =>
          ⟨le_trans hε.1.le ht.1, le_trans ht.2 (by linarith [hε.1])⟩
        have hsin_cont : ContinuousOn (fun t => Real.sin (Real.pi * t / L)) (Set.Icc ε (L - ε)) :=
          (Real.continuous_sin.comp (continuous_const.mul continuous_id |>.div_const L)).continuousOn
        have hR_cont : ContinuousOn R (Set.Icc ε (L - ε)) := by
          refine ContinuousOn.pow ?_ 2
          refine (hy'_cont.mono hsub_Icc).sub ?_
          refine ContinuousOn.div ?_ hsin_cont (fun t ht => sin_ne_zero_of_mem_Icc_sub hL hε.1 ht)
          exact (hy_cont.mono hsub_Icc).mul
            (continuousOn_const.mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id |>.div_const L)).continuousOn)
        have hR_int : IntervalIntegrable R volume ε (L - ε) := hR_cont.intervalIntegrable_of_Icc hε_le
        have h1 : (∫ t in ε..δ, R t) + ∫ t in δ..(L - ε), R t = ∫ t in ε..(L - ε), R t :=
          intervalIntegral.integral_add_adjacent_intervals
            (hR_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
              (Set.mem_uIcc.mpr (Or.inl ⟨hε.2.le, by linarith [hδ.2]⟩))))
            (hR_int.mono_set (Set.uIcc_subset_uIcc
              (Set.mem_uIcc.mpr (Or.inl ⟨hε.2.le, by linarith [hδ.2]⟩))
              Set.right_mem_uIcc))
        have h2 : (∫ t in δ..(L - δ), R t) + ∫ t in (L - δ)..(L - ε), R t = ∫ t in δ..(L - ε), R t :=
          intervalIntegral.integral_add_adjacent_intervals
            (hR_int.mono_set (Set.uIcc_subset_uIcc
              (Set.mem_uIcc.mpr (Or.inl ⟨hε.2.le, by linarith [hδ.2]⟩))
              (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hδ.2], by linarith [hε.2]⟩))))
            (hR_int.mono_set (Set.uIcc_subset_uIcc
              (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hδ.2], by linarith [hε.2]⟩))
              Set.right_mem_uIcc))
        have h_nonneg1 : 0 ≤ ∫ t in ε..δ, R t :=
          intervalIntegral.integral_nonneg hε.2.le fun _ _ => sq_nonneg _
        have h_nonneg2 : 0 ≤ ∫ t in (L - δ)..(L - ε), R t :=
          intervalIntegral.integral_nonneg (by linarith [hε.2]) fun _ _ => sq_nonneg _
        linarith
      have h_lim_rhs : Tendsto (fun ε : ℝ => (∫ t in ε..(L - ε), f t) - (B (L - ε) - B ε))
          (𝓝[>] 0) (𝓝 0) := by
        rw [hf_zero] at hf_lim
        simpa using hf_lim.sub hB_lim
      have h_le_zero : ∫ t in δ..(L - δ), R t ≤ 0 := by
        refine le_of_tendsto_of_tendsto tendsto_const_nhds h_lim_rhs ?_
        filter_upwards [Ioo_mem_nhdsGT hδ.1] with ε hε
        exact h_le ε hε
      have h_ge_zero : 0 ≤ ∫ t in δ..(L - δ), R t :=
        intervalIntegral.integral_nonneg (by linarith [hδ.2]) fun _ _ => sq_nonneg _
      linarith
    have hR_zero_Ioo : ∀ t ∈ Set.Ioo 0 L,
        y' t - y t * (Real.pi / L * Real.cos (Real.pi * t / L)) / Real.sin (Real.pi * t / L) = 0 := by
      intro t ht
      let δ : ℝ := min (t / 2) ((L - t) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2))
      have hδ_lt : δ < L / 2 := by
        have h1 : δ ≤ t / 2 := min_le_left _ _
        have h2 : δ ≤ (L - t) / 2 := min_le_right _ _
        linarith
      have h_t_mem : t ∈ Set.Icc δ (L - δ) :=
        ⟨le_trans (min_le_left _ _) (by linarith [ht.1]),
         by have := min_le_right (t / 2) ((L - t) / 2); linarith⟩
      have hsub_Icc : Set.Icc δ (L - δ) ⊆ Set.Icc 0 L := fun s hs =>
        ⟨le_trans hδ_pos.le hs.1, le_trans hs.2 (by linarith [hδ_pos])⟩
      have hsin_cont : ContinuousOn (fun s => Real.sin (Real.pi * s / L)) (Set.Icc δ (L - δ)) :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id |>.div_const L)).continuousOn
      have hR_cont : ContinuousOn R (Set.Icc δ (L - δ)) := by
        refine ContinuousOn.pow ?_ 2
        refine (hy'_cont.mono hsub_Icc).sub ?_
        refine ContinuousOn.div ?_ hsin_cont (fun s hs => sin_ne_zero_of_mem_Icc_sub hL hδ_pos hs)
        exact (hy_cont.mono hsub_Icc).mul
          (continuousOn_const.mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id |>.div_const L)).continuousOn)
      have hR_t := integral_eq_zero_of_nonneg_of_continuousOn (by linarith : δ < L - δ)
        hR_cont (fun _ _ => sq_nonneg _) (hR_zero_on δ ⟨hδ_pos, hδ_lt⟩) t h_t_mem
      exact sq_eq_zero_iff.mp hR_t
    have h_quot_deriv : ∀ t ∈ Set.Ioo 0 L,
        HasDerivAt (fun x => y x / Real.sin (Real.pi * x / L)) 0 t := by
      intro t ht
      have hsin_ne : Real.sin (Real.pi * t / L) ≠ 0 := (sin_pos_of_mem_Ioo hL ht).ne'
      have harg : HasDerivAt (fun x => Real.pi * x / L) (Real.pi / L) t := by
        have h1 : HasDerivAt (fun x => Real.pi / L * x) (Real.pi / L * 1) t :=
          (hasDerivAt_id t).const_mul (Real.pi / L)
        convert h1 using 1
        · ext x; ring
        · ring
      have hdiv := (hy' t ⟨ht.1.le, ht.2.le⟩).div harg.sin hsin_ne
      convert hdiv using 1
      have h0 := hR_zero_Ioo t ht
      have h1 : y' t = y t * (Real.pi / L * Real.cos (Real.pi * t / L)) / Real.sin (Real.pi * t / L) :=
        sub_eq_zero.mp h0
      rw [h1]
      field_simp [hsin_ne]
      ring
    have h_const : ∀ x ∈ Set.Ioo 0 L, ∀ z ∈ Set.Ioo 0 L,
        y x / Real.sin (Real.pi * x / L) = y z / Real.sin (Real.pi * z / L) := by
      intro x hx z hz
      exact Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo 0 L)
        (f := fun t => y t / Real.sin (Real.pi * t / L))
        (fun t ht => (h_quot_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [fderivWithin_of_isOpen isOpen_Ioo ht, (h_quot_deriv t ht).hasFDerivAt.fderiv]
          simp)
        hx hz
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ t ∈ Set.Ioo 0 L, y t = c * Real.sin (Real.pi * t / L) := by
      refine ⟨y (L / 2) / Real.sin (Real.pi * (L / 2) / L), fun t ht => ?_⟩
      have hmid : L / 2 ∈ Set.Ioo 0 L := ⟨half_pos hL, half_lt_self hL⟩
      have h := h_const t ht (L / 2) hmid
      have hsin_ne : Real.sin (Real.pi * t / L) ≠ 0 := (sin_pos_of_mem_Ioo hL ht).ne'
      rw [div_eq_iff hsin_ne] at h
      linarith
    refine ⟨c, fun t ht => ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [hy0]
    · rcases eq_or_lt_of_le ht.2 with htL_eq | htL
      · have hpi : Real.pi * L / L = Real.pi := by field_simp [hL.ne']
        rw [htL_eq, hyL, hpi, Real.sin_pi, mul_zero]
      · exact hc t ⟨ht0, htL⟩
  · rintro ⟨c, hc⟩
    have h_R_zero : ∀ t ∈ Set.Ioo 0 L, R t = 0 := by
      intro t ht
      have h_deriv_sin : HasDerivAt (fun x => c * Real.sin (Real.pi * x / L))
          (c * (Real.cos (Real.pi * t / L) * (Real.pi / L))) t := by
        have harg : HasDerivAt (fun x => Real.pi * x / L) (Real.pi / L) t := by
          have h1 : HasDerivAt (fun x => Real.pi / L * x) (Real.pi / L * 1) t :=
            (hasDerivAt_id t).const_mul (Real.pi / L)
          convert h1 using 1
          · ext x; ring
          · ring
        exact harg.sin.const_mul c
      have h_eq_on : Set.EqOn y (fun x => c * Real.sin (Real.pi * x / L)) (Set.Ioo 0 L) :=
        fun x hx => hc x ⟨hx.1.le, hx.2.le⟩
      have hy'_eq : y' t = c * (Real.cos (Real.pi * t / L) * (Real.pi / L)) := by
        have h1 := hy' t ⟨ht.1.le, ht.2.le⟩
        have h2 : HasDerivAt y (c * (Real.cos (Real.pi * t / L) * (Real.pi / L))) t :=
          h_deriv_sin.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds ht) h_eq_on)
        exact HasDerivAt.unique h1 h2
      have hyt_eq : y t = c * Real.sin (Real.pi * t / L) := hc t ⟨ht.1.le, ht.2.le⟩
      have hsin_ne : Real.sin (Real.pi * t / L) ≠ 0 := (sin_pos_of_mem_Ioo hL ht).ne'
      dsimp [R]
      rw [hy'_eq, hyt_eq]
      have : c * (Real.cos (Real.pi * t / L) * (Real.pi / L)) -
          c * Real.sin (Real.pi * t / L) * (Real.pi / L * Real.cos (Real.pi * t / L)) /
            Real.sin (Real.pi * t / L) = 0 := by
        field_simp [hsin_ne]; ring
      rw [this, zero_pow two_ne_zero]
    have hf_sub_zero : ∀ ε ∈ Set.Ioo (0 : ℝ) (L / 2),
        ∫ t in ε..(L - ε), f t = B (L - ε) - B ε := by
      intro ε hε
      have h1 := h_ftc_eq ε hε
      have hR_int_zero : ∫ t in ε..(L - ε), R t = 0 := by
        have h_congr : ∫ t in ε..(L - ε), R t = ∫ _ in ε..(L - ε), (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (by linarith [hε.2] : ε ≤ L - ε)] at ht
          exact h_R_zero t ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hε.1])⟩
        rw [h_congr, intervalIntegral.integral_zero]
      linarith
    have hf_lim_zero : Tendsto (fun ε : ℝ => ∫ t in ε..(L - ε), f t) (𝓝[>] 0) (𝓝 0) := by
      refine hB_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with ε hε
      exact (hf_sub_zero ε hε).symm
    have hf_zero : ∫ t in (0 : ℝ)..L, f t = 0 := tendsto_nhds_unique hf_lim hf_lim_zero
    linarith

end Wirtinger

section BergerKazdanMain

private lemma berger_kazdan_pointwise_identity
    {y y' y'' q : ℝ → ℝ} {t : ℝ}
    (hyt : y t ≠ 0) (hy : HasDerivAt y (y' t) t) (hy' : HasDerivAt y' (y'' t) t)
    (hode : y'' t + q t * y t = 0) :
    HasDerivAt
      (fun x => (y' x / y x) * (Real.sin x) ^ 2)
      ((Real.cos t) ^ 2 - q t * (Real.sin t) ^ 2 -
        ((y' t / y t) * Real.sin t - Real.cos t) ^ 2)
      t := by
  have hsin2 : HasDerivAt (fun x => (Real.sin x) ^ 2) (2 * Real.sin t * Real.cos t) t := by
    convert (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t) using 1
    · ext x; simp [sq]
    · ring
  have hquot : HasDerivAt (fun x => y' x / y x)
      ((y'' t * y t - y' t * y' t) / (y t) ^ 2) t :=
    hy'.div hy hyt
  have hmul := hquot.mul hsin2
  convert hmul using 1
  have hode' : y'' t = -q t * y t := by linarith
  rw [hode']
  field_simp [hyt]
  ring

private lemma ode_deriv_ne_zero_left
    {y y' y'' q : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Set.Icc 0 Real.pi))
    (hy' : ∀ t ∈ Set.Icc 0 Real.pi, HasDerivAt y (y' t) t)
    (hy'_cont : ContinuousOn y' (Set.Icc 0 Real.pi))
    (hy'' : ∀ t ∈ Set.Icc 0 Real.pi, HasDerivAt y' (y'' t) t)
    (hq_cont : ContinuousOn q (Set.Icc 0 Real.pi))
    (hy0 : y 0 = 0)
    (hy_pos : ∀ t ∈ Set.Ioo 0 Real.pi, 0 < y t)
    (hode : ∀ t ∈ Set.Ioo 0 Real.pi, y'' t + q t * y t = 0) :
    y' 0 ≠ 0 := by
  intro hy'0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, Real.pi_pos.le⟩)
  let δ : ℝ := min (1 / (2 * (M + 1))) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (half_pos Real.pi_pos)
  have hδ_pi : δ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)
  have hsub_Icc : Set.Icc 0 δ ⊆ Set.Icc 0 Real.pi := fun t ht => ⟨ht.1, ht.2.trans hδ_pi.le⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := δ)).exists_isMaxOn
      ⟨0, le_rfl, hδ_pos.le⟩ (hy_cont.mono hsub_Icc).abs
  let S : ℝ := |y t₀|
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (hy_pos δ ⟨hδ_pos, hδ_pi⟩) ((le_abs_self (y δ)).trans (ht₀_max ⟨hδ_pos.le, le_rfl⟩))
  have hy'_bound : ∀ s ∈ Set.Icc 0 δ, |y' s| ≤ δ * (M * S) := by
    intro s hs
    have h_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) s, |y' s - y' ε| ≤ δ * (M * S) := by
      intro ε hε
      have h_mvt := norm_image_sub_le_of_norm_deriv_le_segment'
        (a := ε) (b := s) (f := y') (f' := y'') (C := M * S)
        (fun x hx => (hy'' x (hsub_Icc ⟨le_trans hε.1.le hx.1, hx.2.trans hs.2⟩)).hasDerivWithinAt)
        (fun x hx => by
          have hx_pi : x ∈ Set.Ioo 0 Real.pi :=
            ⟨lt_of_lt_of_le hε.1 hx.1, lt_trans hx.2 (hs.2.trans_lt hδ_pi)⟩
          have hx_δ : x ∈ Set.Icc 0 δ := ⟨le_trans hε.1.le hx.1, hx.2.le.trans hs.2⟩
          have hode_x : y'' x = -q x * y x := by linarith [hode x hx_pi]
          have hqx : |q x| ≤ M := by simpa [Real.norm_eq_abs] using hM x (hsub_Icc hx_δ)
          have hyx : |y x| ≤ S := ht₀_max hx_δ
          rw [Real.norm_eq_abs, hode_x, abs_mul, abs_neg]
          exact mul_le_mul hqx hyx (abs_nonneg _) hM_nonneg)
        s ⟨hε.2.le, le_rfl⟩
      rw [Real.norm_eq_abs] at h_mvt
      calc |y' s - y' ε| ≤ M * S * (s - ε) := h_mvt
        _ ≤ M * S * δ := mul_le_mul_of_nonneg_left (by linarith [hε.1, hs.2])
            (mul_nonneg hM_nonneg (abs_nonneg _))
        _ = δ * (M * S) := by ring
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [hy'0]
      exact mul_nonneg hδ_pos.le (mul_nonneg hM_nonneg (abs_nonneg _))
    · have h_lim : Tendsto (fun ε : ℝ => |y' s - y' ε|) (𝓝[>] 0) (𝓝 |y' s|) := by
        have h_at : Tendsto y' (𝓝[Set.Icc 0 Real.pi] 0) (𝓝 (y' 0)) :=
          hy'_cont 0 ⟨le_rfl, Real.pi_pos.le⟩
        have h_y' : Tendsto y' (𝓝[>] 0) (𝓝 0) := by
          rw [hy'0] at h_at
          refine h_at.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_id.mono_left nhdsWithin_le_nhds) ?_)
          filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
          exact ⟨hε.1.le, hε.2.le⟩
        simpa using (tendsto_const_nhds.sub h_y').abs
      refine le_of_tendsto h_lim ?_
      filter_upwards [Ioo_mem_nhdsGT hs_pos] with ε hε
      exact h_eps ε hε
  have h_mvt_y := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := δ) (f := y) (f' := y') (C := δ * (M * S))
    (fun x hx => (hy' x (hsub_Icc hx)).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hy'_bound x ⟨hx.1, hx.2.le⟩)
    t₀ ht₀_mem
  have hS_le : S ≤ δ ^ 2 * M * S := by
    rw [hy0, sub_zero, Real.norm_eq_abs] at h_mvt_y
    calc S = |y t₀| := rfl
      _ ≤ δ * (M * S) * (t₀ - 0) := h_mvt_y
      _ ≤ δ * (M * S) * δ := by
          refine mul_le_mul_of_nonneg_left (by linarith [ht₀_mem.2])
            (mul_nonneg hδ_pos.le (mul_nonneg hM_nonneg (abs_nonneg _)))
      _ = δ ^ 2 * M * S := by ring
  have hδ_le : δ ≤ 1 / (2 * (M + 1)) := min_le_left _ _
  have h_contr : δ ^ 2 * M ≤ 1 / 4 := by
    have h1 : δ * (M + 1) ≤ 1 / 2 := by
      calc δ * (M + 1) ≤ (1 / (2 * (M + 1))) * (M + 1) :=
            mul_le_mul_of_nonneg_right hδ_le (by positivity)
        _ = 1 / 2 := by field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]
    have h2 : δ * M ≤ 1 / 2 := by nlinarith [hδ_pos]
    have h3 : δ ≤ 1 / 2 := by
      have : 1 ≤ M + 1 := by linarith
      nlinarith
    nlinarith
  nlinarith

private lemma ode_deriv_ne_zero_right
    {y y' y'' q : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Set.Icc 0 Real.pi))
    (hy' : ∀ t ∈ Set.Icc 0 Real.pi, HasDerivAt y (y' t) t)
    (hy'_cont : ContinuousOn y' (Set.Icc 0 Real.pi))
    (hy'' : ∀ t ∈ Set.Icc 0 Real.pi, HasDerivAt y' (y'' t) t)
    (hq_cont : ContinuousOn q (Set.Icc 0 Real.pi))
    (hy_pi : y Real.pi = 0)
    (hy_pos : ∀ t ∈ Set.Ioo 0 Real.pi, 0 < y t)
    (hode : ∀ t ∈ Set.Ioo 0 Real.pi, y'' t + q t * y t = 0) :
    y' Real.pi ≠ 0 := by
  let z : ℝ → ℝ := fun t => y (Real.pi - t)
  let z' : ℝ → ℝ := fun t => -y' (Real.pi - t)
  let z'' : ℝ → ℝ := fun t => y'' (Real.pi - t)
  let q_rev : ℝ → ℝ := fun t => q (Real.pi - t)
  have hmap : Set.MapsTo (fun t => Real.pi - t) (Set.Icc 0 Real.pi) (Set.Icc 0 Real.pi) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcont_rev : Continuous (fun t : ℝ => Real.pi - t) := continuous_const.sub continuous_id
  have hz_deriv : ∀ t ∈ Set.Icc 0 Real.pi, HasDerivAt z (z' t) t := by
    intro t ht
    have hsub : HasDerivAt (fun u : ℝ => Real.pi - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub Real.pi
    convert (hy' (Real.pi - t) (hmap ht)).comp t hsub using 1
    · ext u; rfl
    · dsimp [z']; ring
  have hz'_deriv : ∀ t ∈ Set.Icc 0 Real.pi, HasDerivAt z' (z'' t) t := by
    intro t ht
    have hsub : HasDerivAt (fun u : ℝ => Real.pi - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub Real.pi
    convert ((hy'' (Real.pi - t) (hmap ht)).comp t hsub).neg using 1
    · ext u; rfl
    · dsimp [z'']; ring
  have hz'_ne := ode_deriv_ne_zero_left
    (hy_cont.comp hcont_rev.continuousOn hmap)
    hz_deriv
    (hy'_cont.comp hcont_rev.continuousOn hmap).neg
    hz'_deriv
    (hq_cont.comp hcont_rev.continuousOn hmap)
    (by simp [hy_pi])
    (fun t ht => hy_pos (Real.pi - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht => hode (Real.pi - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  intro h
  apply hz'_ne
  simp [z', h]

private lemma berger_kazdan_boundary_tendsto_zero
    {y y' : ℝ → ℝ} (hy0 : y 0 = 0) (hy : HasDerivAt y (y' 0) 0)
    (hy'_cont : ContinuousOn y' (Set.Icc 0 Real.pi)) (hy'0 : y' 0 ≠ 0) :
    Tendsto (fun ε : ℝ => (y' ε / y ε) * (Real.sin ε) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h_y' : Tendsto y' (𝓝[>] 0) (𝓝 (y' 0)) := by
    have h_at : Tendsto y' (𝓝[Set.Icc 0 Real.pi] 0) (𝓝 (y' 0)) :=
      hy'_cont 0 ⟨le_rfl, Real.pi_pos.le⟩
    refine h_at.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_id.mono_left nhdsWithin_le_nhds) ?_)
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    exact ⟨hε.1.le, hε.2.le⟩
  have h_slope_inv : Tendsto (fun ε : ℝ => ε / y ε) (𝓝[>] 0) (𝓝 ((y' 0)⁻¹)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hy
    have h2 : Tendsto (slope y 0) (𝓝[>] 0) (𝓝 (y' 0)) :=
      h1.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
    have h3 : Tendsto (fun ε : ℝ => y ε / ε) (𝓝[>] 0) (𝓝 (y' 0)) := by
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp [slope_def_field, hy0]
    simpa [inv_div] using h3.inv₀ hy'0
  have h_sin_div : Tendsto (fun ε : ℝ => Real.sin ε / ε) (𝓝[>] 0) (𝓝 1) :=
    tendsto_sin_div_self_nhdsWithin.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
  have h_sin : Tendsto Real.sin (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt Real.sin 0 := Real.continuous_sin.continuousAt
    rw [ContinuousAt, Real.sin_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hprod := ((h_y'.mul h_slope_inv).mul h_sin_div).mul h_sin
  simp only [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  field_simp [hε.ne']

private lemma berger_kazdan_boundary_tendsto_pi
    {y y' : ℝ → ℝ} (hy_pi : y Real.pi = 0) (hy : HasDerivAt y (y' Real.pi) Real.pi)
    (hy'_cont : ContinuousOn y' (Set.Icc 0 Real.pi)) (hy'_pi : y' Real.pi ≠ 0) :
    Tendsto (fun ε : ℝ => (y' (Real.pi - ε) / y (Real.pi - ε)) * (Real.sin (Real.pi - ε)) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let z : ℝ → ℝ := fun u => y (Real.pi - u)
  let z' : ℝ → ℝ := fun u => -y' (Real.pi - u)
  have hz0 : z 0 = 0 := by simp [z, hy_pi]
  have hz : HasDerivAt z (z' 0) 0 := by
    have hsub : HasDerivAt (fun u : ℝ => Real.pi - u) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub Real.pi
    convert hy.comp_of_eq 0 hsub (by simp) using 1
    · ext u; rfl
    · dsimp [z']; simp
  have hmap : Set.MapsTo (fun t => Real.pi - t) (Set.Icc 0 Real.pi) (Set.Icc 0 Real.pi) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hz'_cont : ContinuousOn z' (Set.Icc 0 Real.pi) :=
    (hy'_cont.comp (continuous_const.sub continuous_id).continuousOn hmap).neg
  have hlim := (berger_kazdan_boundary_tendsto_zero hz0 hz hz'_cont (by simp [z', hy'_pi])).neg
  simp only [neg_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  simp only [z, z', Real.sin_pi_sub]
  ring

/-- **Berger-Kazdan comparison theorem**:
if `y : ℝ → ℝ` is `C²` on `[0, π]` with `q` continuous on `[0, π]`, `y(0) = y(π) = 0`,
`y > 0` on `(0, π)`, and `y'' + q(t) y = 0` on `(0, π)`, then
`∫_0^π q(t) sin²(t) dt ≤ π / 2`. -/
theorem berger_kazdan_ineq
    (y y' y'' q : ℝ → ℝ)
    (hy_cont : ContinuousOn y (Set.Icc 0 Real.pi))
    (hy' : ∀ t ∈ Set.Icc 0 Real.pi, HasDerivAt y (y' t) t)
    (hy'_cont : ContinuousOn y' (Set.Icc 0 Real.pi))
    (hy'' : ∀ t ∈ Set.Icc 0 Real.pi, HasDerivAt y' (y'' t) t)
    (hq_cont : ContinuousOn q (Set.Icc 0 Real.pi))
    (hy0 : y 0 = 0) (hy_pi : y Real.pi = 0)
    (hy_pos : ∀ t ∈ Set.Ioo 0 Real.pi, 0 < y t)
    (hode : ∀ t ∈ Set.Ioo 0 Real.pi, y'' t + q t * y t = 0) :
    ∫ t in (0 : ℝ)..Real.pi, q t * (Real.sin t) ^ 2 ≤ Real.pi / 2 := by
  let f : ℝ → ℝ := fun t => (Real.cos t) ^ 2 - q t * (Real.sin t) ^ 2
  let B : ℝ → ℝ := fun x => (y' x / y x) * (Real.sin x) ^ 2
  let R : ℝ → ℝ := fun t => ((y' t / y t) * Real.sin t - Real.cos t) ^ 2
  have hf_cont : ContinuousOn f (Set.Icc 0 Real.pi) :=
    (Real.continuous_cos.pow 2).continuousOn.sub
      (hq_cont.mul (Real.continuous_sin.pow 2).continuousOn)
  have hf_int : IntervalIntegrable f volume 0 Real.pi :=
    hf_cont.intervalIntegrable_of_Icc Real.pi_pos.le
  have hy'0 : y' 0 ≠ 0 :=
    ode_deriv_ne_zero_left hy_cont hy' hy'_cont hy'' hq_cont hy0 hy_pos hode
  have hy'_pi : y' Real.pi ≠ 0 :=
    ode_deriv_ne_zero_right hy_cont hy' hy'_cont hy'' hq_cont hy_pi hy_pos hode
  have h_sub_ge : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      B (Real.pi - ε) - B ε ≤ ∫ t in ε..(Real.pi - ε), f t := by
    intro ε hε
    have hε_le : ε ≤ Real.pi - ε := by linarith [hε.2]
    have hsub_Icc : Set.Icc ε (Real.pi - ε) ⊆ Set.Icc 0 Real.pi := fun t ht =>
      ⟨le_trans hε.1.le ht.1, le_trans ht.2 (by linarith [hε.1])⟩
    have h_pos_sub : ∀ t ∈ Set.Icc ε (Real.pi - ε), y t ≠ 0 := fun t ht =>
      (hy_pos t ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hε.1])⟩).ne'
    have hR_cont : ContinuousOn R (Set.Icc ε (Real.pi - ε)) := by
      refine ContinuousOn.pow ?_ 2
      refine ContinuousOn.sub ?_ Real.continuous_cos.continuousOn
      exact ((hy'_cont.mono hsub_Icc).div (hy_cont.mono hsub_Icc) h_pos_sub).mul
        Real.continuous_sin.continuousOn
    have hR_int : IntervalIntegrable R volume ε (Real.pi - ε) :=
      hR_cont.intervalIntegrable_of_Icc hε_le
    have hf_sub_int : IntervalIntegrable f volume ε (Real.pi - ε) :=
      (hf_cont.mono hsub_Icc).intervalIntegrable_of_Icc hε_le
    have h_deriv : ∀ t ∈ Set.uIcc ε (Real.pi - ε), HasDerivAt B (f t - R t) t := by
      intro t ht
      rw [Set.uIcc_of_le hε_le] at ht
      have ht_oo : t ∈ Set.Ioo 0 Real.pi :=
        ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hε.1])⟩
      exact berger_kazdan_pointwise_identity (hy_pos t ht_oo).ne'
        (hy' t (hsub_Icc ht)) (hy'' t (hsub_Icc ht)) (hode t ht_oo)
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (hf_sub_int.sub hR_int)
    have h_sub_eq : ∫ t in ε..(Real.pi - ε), (f t - R t) =
        (∫ t in ε..(Real.pi - ε), f t) - ∫ t in ε..(Real.pi - ε), R t :=
      intervalIntegral.integral_sub hf_sub_int hR_int
    have hR_nonneg : 0 ≤ ∫ t in ε..(Real.pi - ε), R t :=
      intervalIntegral.integral_nonneg hε_le fun _ _ => sq_nonneg _
    linarith
  have hB_lim : Tendsto (fun ε : ℝ => B (Real.pi - ε) - B ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 := berger_kazdan_boundary_tendsto_pi hy_pi (hy' Real.pi ⟨Real.pi_pos.le, le_rfl⟩) hy'_cont hy'_pi
    have h2 := berger_kazdan_boundary_tendsto_zero hy0 (hy' 0 ⟨le_rfl, Real.pi_pos.le⟩) hy'_cont hy'0
    simpa [B, Real.sin_pi_sub] using h1.sub h2
  have hf_lim : Tendsto (fun ε : ℝ => ∫ t in ε..(Real.pi - ε), f t)
      (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..Real.pi, f t)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, Real.pi_pos.le⟩)
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have h_ev := Ioo_mem_nhdsGT
      (lt_min (half_pos Real.pi_pos) (div_pos hδ (by positivity : (0 : ℝ) < 2 * (M + 1))))
    filter_upwards [h_ev] with ε hε
    have hε_half : ε < Real.pi / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε_bound : ε < δ / (2 * (M + 1)) := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hsub1 : Set.uIcc 0 ε ⊆ Set.uIcc 0 Real.pi :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε_half, Real.pi_pos]⟩))
    have hsub2 : Set.uIcc ε (Real.pi - ε) ⊆ Set.uIcc 0 Real.pi :=
      Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε_half, Real.pi_pos]⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hε_half, Real.pi_pos], by linarith [hε.1]⟩))
    have hsub3 : Set.uIcc (Real.pi - ε) Real.pi ⊆ Set.uIcc 0 Real.pi :=
      Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hε_half, Real.pi_pos], by linarith [hε.1]⟩))
        Set.right_mem_uIcc
    have h_adj1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set hsub1) (hf_int.mono_set hsub2)
    have h_adj2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hε_half, Real.pi_pos], by linarith [hε.1]⟩))))
      (hf_int.mono_set hsub3)
    have h_diff : (∫ t in ε..(Real.pi - ε), f t) - ∫ t in (0 : ℝ)..Real.pi, f t =
        -((∫ t in (0 : ℝ)..ε, f t) + ∫ t in (Real.pi - ε)..Real.pi, f t) := by linarith
    have h_b1 : |∫ t in (0 : ℝ)..ε, f t| ≤ M * ε := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ε) (f := f) (C := M)
        fun t ht => by
          rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hM t ⟨h1.le, h2.trans (by linarith)⟩
          · linarith [hε.1]
      simpa [Real.norm_eq_abs, abs_of_pos hε.1] using h1
    have h_b2 : |∫ t in (Real.pi - ε)..Real.pi, f t| ≤ M * ε := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.pi - ε) (b := Real.pi)
        (f := f) (C := M) fun t ht => by
          rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hM t ⟨le_trans (by linarith) h1.le, h2⟩
          · linarith [hε.1]
      have : Real.pi - (Real.pi - ε) = ε := by ring
      rw [this, abs_of_pos hε.1] at h1
      simpa [Real.norm_eq_abs] using h1
    have hM_lt : 2 * M * ε < δ := by
      have h1 : 2 * (M + 1) * ε < δ := by
        rw [lt_div_iff₀ (by positivity)] at hε_bound
        linarith
      nlinarith [hε.1]
    rw [Real.dist_eq, h_diff, abs_neg]
    calc |(∫ t in (0 : ℝ)..ε, f t) + ∫ t in (Real.pi - ε)..Real.pi, f t|
        ≤ |∫ t in (0 : ℝ)..ε, f t| + |∫ t in (Real.pi - ε)..Real.pi, f t| := abs_add_le _ _
      _ ≤ M * ε + M * ε := add_le_add h_b1 h_b2
      _ < δ := by linarith
  have h_ge : 0 ≤ ∫ t in (0 : ℝ)..Real.pi, f t := by
    refine le_of_tendsto_of_tendsto hB_lim hf_lim ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε
    exact h_sub_ge ε hε
  have hcos_int : IntervalIntegrable (fun t => (Real.cos t) ^ 2) volume 0 Real.pi :=
    (Real.continuous_cos.pow 2).intervalIntegrable 0 Real.pi
  have hqsin_int : IntervalIntegrable (fun t => q t * (Real.sin t) ^ 2) volume 0 Real.pi :=
    (hq_cont.mul (Real.continuous_sin.pow 2).continuousOn).intervalIntegrable_of_Icc Real.pi_pos.le
  have h_eq : ∫ t in (0 : ℝ)..Real.pi, f t =
      Real.pi / 2 - ∫ t in (0 : ℝ)..Real.pi, q t * (Real.sin t) ^ 2 := by
    dsimp [f]
    rw [intervalIntegral.integral_sub hcos_int hqsin_int, integral_cos_sq_zero_pi]
  linarith

/-- **Equality case in the Berger-Kazdan comparison theorem**:
`∫_0^π q(t) sin²(t) dt = π / 2` if and only if `y(t) = c * sin(t)` on `[0, π]` for some `c > 0`
and `q(t) = 1` on `[0, π]`. -/
theorem berger_kazdan_eq_iff
    (y y' y'' q : ℝ → ℝ)
    (hy_cont : ContinuousOn y (Set.Icc 0 Real.pi))
    (hy' : ∀ t ∈ Set.Icc 0 Real.pi, HasDerivAt y (y' t) t)
    (hy'_cont : ContinuousOn y' (Set.Icc 0 Real.pi))
    (hy'' : ∀ t ∈ Set.Icc 0 Real.pi, HasDerivAt y' (y'' t) t)
    (hq_cont : ContinuousOn q (Set.Icc 0 Real.pi))
    (hy0 : y 0 = 0) (hy_pi : y Real.pi = 0)
    (hy_pos : ∀ t ∈ Set.Ioo 0 Real.pi, 0 < y t)
    (hode : ∀ t ∈ Set.Ioo 0 Real.pi, y'' t + q t * y t = 0) :
    ∫ t in (0 : ℝ)..Real.pi, q t * (Real.sin t) ^ 2 = Real.pi / 2 ↔
      ∃ c : ℝ, 0 < c ∧ (∀ t ∈ Set.Icc 0 Real.pi, y t = c * Real.sin t) ∧
        (∀ t ∈ Set.Icc 0 Real.pi, q t = 1) := by
  constructor
  · intro heq
    let f : ℝ → ℝ := fun t => (Real.cos t) ^ 2 - q t * (Real.sin t) ^ 2
    let B : ℝ → ℝ := fun x => (y' x / y x) * (Real.sin x) ^ 2
    let R : ℝ → ℝ := fun t => ((y' t / y t) * Real.sin t - Real.cos t) ^ 2
    have hf_cont : ContinuousOn f (Set.Icc 0 Real.pi) :=
      (Real.continuous_cos.pow 2).continuousOn.sub
        (hq_cont.mul (Real.continuous_sin.pow 2).continuousOn)
    have hf_int : IntervalIntegrable f volume 0 Real.pi :=
      hf_cont.intervalIntegrable_of_Icc Real.pi_pos.le
    have hy'0 : y' 0 ≠ 0 :=
      ode_deriv_ne_zero_left hy_cont hy' hy'_cont hy'' hq_cont hy0 hy_pos hode
    have hy'_pi : y' Real.pi ≠ 0 :=
      ode_deriv_ne_zero_right hy_cont hy' hy'_cont hy'' hq_cont hy_pi hy_pos hode
    have hB_lim : Tendsto (fun ε : ℝ => B (Real.pi - ε) - B ε) (𝓝[>] 0) (𝓝 0) := by
      have h1 := berger_kazdan_boundary_tendsto_pi hy_pi (hy' Real.pi ⟨Real.pi_pos.le, le_rfl⟩) hy'_cont hy'_pi
      have h2 := berger_kazdan_boundary_tendsto_zero hy0 (hy' 0 ⟨le_rfl, Real.pi_pos.le⟩) hy'_cont hy'0
      simpa [B, Real.sin_pi_sub] using h1.sub h2
    have hf_zero : ∫ t in (0 : ℝ)..Real.pi, f t = 0 := by
      have hcos_int : IntervalIntegrable (fun t => (Real.cos t) ^ 2) volume 0 Real.pi :=
        (Real.continuous_cos.pow 2).intervalIntegrable 0 Real.pi
      have hqsin_int : IntervalIntegrable (fun t => q t * (Real.sin t) ^ 2) volume 0 Real.pi :=
        (hq_cont.mul (Real.continuous_sin.pow 2).continuousOn).intervalIntegrable_of_Icc Real.pi_pos.le
      dsimp [f]
      rw [intervalIntegral.integral_sub hcos_int hqsin_int, integral_cos_sq_zero_pi, heq, sub_self]
    have h_lim_I : Tendsto (fun ε : ℝ => ∫ t in ε..(Real.pi - ε), f t)
        (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..Real.pi, f t)) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
      have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, Real.pi_pos.le⟩)
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have h_ev := Ioo_mem_nhdsGT
        (lt_min (half_pos Real.pi_pos) (div_pos hδ (by positivity : (0 : ℝ) < 2 * (M + 1))))
      filter_upwards [h_ev] with ε hε
      have hε_half : ε < Real.pi / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hε_bound : ε < δ / (2 * (M + 1)) := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hsub1 : Set.uIcc 0 ε ⊆ Set.uIcc 0 Real.pi :=
        Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε_half, Real.pi_pos]⟩))
      have hsub2 : Set.uIcc ε (Real.pi - ε) ⊆ Set.uIcc 0 Real.pi :=
        Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε_half, Real.pi_pos]⟩))
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hε_half, Real.pi_pos], by linarith [hε.1]⟩))
      have hsub3 : Set.uIcc (Real.pi - ε) Real.pi ⊆ Set.uIcc 0 Real.pi :=
        Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hε_half, Real.pi_pos], by linarith [hε.1]⟩))
          Set.right_mem_uIcc
      have h_adj1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_int.mono_set hsub1) (hf_int.mono_set hsub2)
      have h_adj2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hε_half, Real.pi_pos], by linarith [hε.1]⟩))))
        (hf_int.mono_set hsub3)
      have h_diff : (∫ t in ε..(Real.pi - ε), f t) - ∫ t in (0 : ℝ)..Real.pi, f t =
          -((∫ t in (0 : ℝ)..ε, f t) + ∫ t in (Real.pi - ε)..Real.pi, f t) := by linarith
      have h_b1 : |∫ t in (0 : ℝ)..ε, f t| ≤ M * ε := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ε) (f := f) (C := M)
          fun t ht => by
            rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hM t ⟨h1.le, h2.trans (by linarith)⟩
            · linarith [hε.1]
        simpa [Real.norm_eq_abs, abs_of_pos hε.1] using h1
      have h_b2 : |∫ t in (Real.pi - ε)..Real.pi, f t| ≤ M * ε := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.pi - ε) (b := Real.pi)
          (f := f) (C := M) fun t ht => by
            rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hM t ⟨le_trans (by linarith) h1.le, h2⟩
            · linarith [hε.1]
        have : Real.pi - (Real.pi - ε) = ε := by ring
        rw [this, abs_of_pos hε.1] at h1
        simpa [Real.norm_eq_abs] using h1
      have hM_lt : 2 * M * ε < δ := by
        have h1 : 2 * (M + 1) * ε < δ := by
          rw [lt_div_iff₀ (by positivity)] at hε_bound
          linarith
        nlinarith [hε.1]
      rw [Real.dist_eq, h_diff, abs_neg]
      calc |(∫ t in (0 : ℝ)..ε, f t) + ∫ t in (Real.pi - ε)..Real.pi, f t|
          ≤ |∫ t in (0 : ℝ)..ε, f t| + |∫ t in (Real.pi - ε)..Real.pi, f t| := abs_add_le _ _
        _ ≤ M * ε + M * ε := add_le_add h_b1 h_b2
        _ < δ := by linarith
    have hf_lim : Tendsto (fun ε : ℝ => ∫ t in ε..(Real.pi - ε), f t) (𝓝[>] 0) (𝓝 0) := by
      rwa [hf_zero] at h_lim_I
    have h_ftc_eq : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        ∫ t in ε..(Real.pi - ε), R t = (∫ t in ε..(Real.pi - ε), f t) - (B (Real.pi - ε) - B ε) := by
      intro ε hε
      have hε_le : ε ≤ Real.pi - ε := by linarith [hε.2]
      have hsub_Icc : Set.Icc ε (Real.pi - ε) ⊆ Set.Icc 0 Real.pi := fun t ht =>
        ⟨le_trans hε.1.le ht.1, le_trans ht.2 (by linarith [hε.1])⟩
      have h_pos_sub : ∀ t ∈ Set.Icc ε (Real.pi - ε), y t ≠ 0 := fun t ht =>
        (hy_pos t ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hε.1])⟩).ne'
      have hR_cont : ContinuousOn R (Set.Icc ε (Real.pi - ε)) := by
        refine ContinuousOn.pow ?_ 2
        refine ContinuousOn.sub ?_ Real.continuous_cos.continuousOn
        exact ((hy'_cont.mono hsub_Icc).div (hy_cont.mono hsub_Icc) h_pos_sub).mul
          Real.continuous_sin.continuousOn
      have hR_int : IntervalIntegrable R volume ε (Real.pi - ε) :=
        hR_cont.intervalIntegrable_of_Icc hε_le
      have hf_sub_int : IntervalIntegrable f volume ε (Real.pi - ε) :=
        (hf_cont.mono hsub_Icc).intervalIntegrable_of_Icc hε_le
      have h_deriv : ∀ t ∈ Set.uIcc ε (Real.pi - ε), HasDerivAt B (f t - R t) t := by
        intro t ht
        rw [Set.uIcc_of_le hε_le] at ht
        have ht_oo : t ∈ Set.Ioo 0 Real.pi :=
          ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hε.1])⟩
        exact berger_kazdan_pointwise_identity (hy_pos t ht_oo).ne'
          (hy' t (hsub_Icc ht)) (hy'' t (hsub_Icc ht)) (hode t ht_oo)
      have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (hf_sub_int.sub hR_int)
      have h_sub_eq : ∫ t in ε..(Real.pi - ε), (f t - R t) =
          (∫ t in ε..(Real.pi - ε), f t) - ∫ t in ε..(Real.pi - ε), R t :=
        intervalIntegral.integral_sub hf_sub_int hR_int
      linarith
    have hR_zero_on : ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∫ t in δ..(Real.pi - δ), R t = 0 := by
      intro δ hδ
      have h_le : ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
          ∫ t in δ..(Real.pi - δ), R t ≤ (∫ t in ε..(Real.pi - ε), f t) - (B (Real.pi - ε) - B ε) := by
        intro ε hε
        have hε_oo : ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨hε.1, lt_trans hε.2 hδ.2⟩
        rw [← h_ftc_eq ε hε_oo]
        have hε_le : ε ≤ Real.pi - ε := by linarith [hε_oo.2]
        have hsub_Icc : Set.Icc ε (Real.pi - ε) ⊆ Set.Icc 0 Real.pi := fun t ht =>
          ⟨le_trans hε.1.le ht.1, le_trans ht.2 (by linarith [hε.1])⟩
        have h_pos_sub : ∀ t ∈ Set.Icc ε (Real.pi - ε), y t ≠ 0 := fun t ht =>
          (hy_pos t ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hε.1])⟩).ne'
        have hR_cont : ContinuousOn R (Set.Icc ε (Real.pi - ε)) := by
          refine ContinuousOn.pow ?_ 2
          refine ContinuousOn.sub ?_ Real.continuous_cos.continuousOn
          exact ((hy'_cont.mono hsub_Icc).div (hy_cont.mono hsub_Icc) h_pos_sub).mul
            Real.continuous_sin.continuousOn
        have hR_int : IntervalIntegrable R volume ε (Real.pi - ε) :=
          hR_cont.intervalIntegrable_of_Icc hε_le
        have h1 : (∫ t in ε..δ, R t) + ∫ t in δ..(Real.pi - ε), R t = ∫ t in ε..(Real.pi - ε), R t :=
          intervalIntegral.integral_add_adjacent_intervals
            (hR_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
              (Set.mem_uIcc.mpr (Or.inl ⟨hε.2.le, by linarith [hδ.2]⟩))))
            (hR_int.mono_set (Set.uIcc_subset_uIcc
              (Set.mem_uIcc.mpr (Or.inl ⟨hε.2.le, by linarith [hδ.2]⟩))
              Set.right_mem_uIcc))
        have h2 : (∫ t in δ..(Real.pi - δ), R t) + ∫ t in (Real.pi - δ)..(Real.pi - ε), R t =
            ∫ t in δ..(Real.pi - ε), R t :=
          intervalIntegral.integral_add_adjacent_intervals
            (hR_int.mono_set (Set.uIcc_subset_uIcc
              (Set.mem_uIcc.mpr (Or.inl ⟨hε.2.le, by linarith [hδ.2]⟩))
              (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hδ.2], by linarith [hε.2]⟩))))
            (hR_int.mono_set (Set.uIcc_subset_uIcc
              (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hδ.2], by linarith [hε.2]⟩))
              Set.right_mem_uIcc))
        have h_nonneg1 : 0 ≤ ∫ t in ε..δ, R t :=
          intervalIntegral.integral_nonneg hε.2.le fun _ _ => sq_nonneg _
        have h_nonneg2 : 0 ≤ ∫ t in (Real.pi - δ)..(Real.pi - ε), R t :=
          intervalIntegral.integral_nonneg (by linarith [hε.2]) fun _ _ => sq_nonneg _
        linarith
      have h_lim_rhs : Tendsto (fun ε : ℝ => (∫ t in ε..(Real.pi - ε), f t) - (B (Real.pi - ε) - B ε))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using hf_lim.sub hB_lim
      have h_le_zero : ∫ t in δ..(Real.pi - δ), R t ≤ 0 := by
        refine le_of_tendsto_of_tendsto tendsto_const_nhds h_lim_rhs ?_
        filter_upwards [Ioo_mem_nhdsGT hδ.1] with ε hε
        exact h_le ε hε
      have h_ge_zero : 0 ≤ ∫ t in δ..(Real.pi - δ), R t :=
        intervalIntegral.integral_nonneg (by linarith [hδ.2]) fun _ _ => sq_nonneg _
      linarith
    have hR_zero_Ioo : ∀ t ∈ Set.Ioo 0 Real.pi, (y' t / y t) * Real.sin t - Real.cos t = 0 := by
      intro t ht
      let δ : ℝ := min (t / 2) ((Real.pi - t) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2))
      have hδ_lt : δ < Real.pi / 2 := by
        have h1 : δ ≤ t / 2 := min_le_left _ _
        have h2 : δ ≤ (Real.pi - t) / 2 := min_le_right _ _
        linarith
      have h_t_mem : t ∈ Set.Icc δ (Real.pi - δ) :=
        ⟨le_trans (min_le_left _ _) (by linarith [ht.1]),
         by have := min_le_right (t / 2) ((Real.pi - t) / 2); linarith⟩
      have hsub_Icc : Set.Icc δ (Real.pi - δ) ⊆ Set.Icc 0 Real.pi := fun s hs =>
        ⟨le_trans hδ_pos.le hs.1, le_trans hs.2 (by linarith [hδ_pos])⟩
      have h_pos_sub : ∀ s ∈ Set.Icc δ (Real.pi - δ), y s ≠ 0 := fun s hs =>
        (hy_pos s ⟨lt_of_lt_of_le hδ_pos hs.1, lt_of_le_of_lt hs.2 (by linarith [hδ_pos])⟩).ne'
      have hR_cont : ContinuousOn R (Set.Icc δ (Real.pi - δ)) := by
        refine ContinuousOn.pow ?_ 2
        refine ContinuousOn.sub ?_ Real.continuous_cos.continuousOn
        exact ((hy'_cont.mono hsub_Icc).div (hy_cont.mono hsub_Icc) h_pos_sub).mul
          Real.continuous_sin.continuousOn
      have hR_t := integral_eq_zero_of_nonneg_of_continuousOn (by linarith : δ < Real.pi - δ)
        hR_cont (fun _ _ => sq_nonneg _) (hR_zero_on δ ⟨hδ_pos, hδ_lt⟩) t h_t_mem
      exact sq_eq_zero_iff.mp hR_t
    have h_quot_deriv : ∀ t ∈ Set.Ioo 0 Real.pi, HasDerivAt (fun x => y x / Real.sin x) 0 t := by
      intro t ht
      have hsin_ne : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
      have hdiv := (hy' t ⟨ht.1.le, ht.2.le⟩).div (Real.hasDerivAt_sin t) hsin_ne
      convert hdiv using 1
      have h0 := hR_zero_Ioo t ht
      have hyt := (hy_pos t ht).ne'
      field_simp [hsin_ne, hyt]
      have h1 : y' t * Real.sin t = Real.cos t * y t := by
        have h2 : (y' t / y t) * Real.sin t = Real.cos t := sub_eq_zero.mp h0
        rw [div_mul_eq_mul_div, div_eq_iff hyt] at h2
        exact h2
      linarith
    have h_const : ∀ x ∈ Set.Ioo 0 Real.pi, ∀ z ∈ Set.Ioo 0 Real.pi,
        y x / Real.sin x = y z / Real.sin z := by
      intro x hx z hz
      exact Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo 0 Real.pi)
        (fun t ht => (h_quot_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [fderivWithin_of_isOpen isOpen_Ioo ht, (h_quot_deriv t ht).hasFDerivAt.fderiv]
          simp)
        hx hz
    let c : ℝ := y (Real.pi / 2)
    have hc_pos : 0 < c := hy_pos (Real.pi / 2) ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
    have hy_eq : ∀ t ∈ Set.Icc 0 Real.pi, y t = c * Real.sin t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [hy0]
      · rcases eq_or_lt_of_le ht.2 with ht_pi | htpi
        · rw [ht_pi, hy_pi, Real.sin_pi, mul_zero]
        · have h := h_const t ⟨ht0, htpi⟩ (Real.pi / 2)
            ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
          simp only [Real.sin_pi_div_two, div_one] at h
          have hsin_ne : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht0 htpi).ne'
          rw [div_eq_iff hsin_ne] at h
          exact h
    have hq_Ioo : ∀ t ∈ Set.Ioo 0 Real.pi, q t = 1 := by
      intro t ht
      have h_eq_on : Set.EqOn y (fun x => c * Real.sin x) (Set.Ioo 0 Real.pi) :=
        fun x hx => hy_eq x ⟨hx.1.le, hx.2.le⟩
      have hy'_eq : ∀ x ∈ Set.Ioo 0 Real.pi, y' x = c * Real.cos x := by
        intro x hx
        have h1 := hy' x ⟨hx.1.le, hx.2.le⟩
        have h2 : HasDerivAt y (c * Real.cos x) x :=
          ((Real.hasDerivAt_sin x).const_mul c).congr_of_eventuallyEq
            (Eventually.mono (isOpen_Ioo.mem_nhds hx) h_eq_on)
        exact HasDerivAt.unique h1 h2
      have hy''_eq : y'' t = -c * Real.sin t := by
        have h1 := hy'' t ⟨ht.1.le, ht.2.le⟩
        have h2 : HasDerivAt (fun x => c * Real.cos x) (-c * Real.sin t) t := by
          convert ((Real.hasDerivAt_cos t).const_mul c) using 1
          ring
        have h3 : HasDerivAt y' (-c * Real.sin t) t :=
          h2.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds ht) hy'_eq)
        exact HasDerivAt.unique h1 h3
      have h_ode_t := hode t ht
      rw [hy''_eq, hy_eq t ⟨ht.1.le, ht.2.le⟩] at h_ode_t
      have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
      have h_mul : (q t - 1) * (c * Real.sin t) = 0 := by linarith
      rcases mul_eq_zero.mp h_mul with hq1 | hcsin
      · linarith
      · linarith [mul_pos hc_pos hsin_pos]
    have hq_Icc : ∀ t ∈ Set.Icc 0 Real.pi, q t = 1 := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with ht0_eq | ht0
      · have h_at : Tendsto q (𝓝[>] 0) (𝓝 (q 0)) := by
          have h_cont0 : Tendsto q (𝓝[Set.Icc 0 Real.pi] 0) (𝓝 (q 0)) :=
            hq_cont 0 ⟨le_rfl, Real.pi_pos.le⟩
          refine h_cont0.comp ?_
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
          exact ⟨hε.1.le, hε.2.le⟩
        have h_one : Tendsto q (𝓝[>] 0) (𝓝 1) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
          exact (hq_Ioo ε hε).symm
        have hq0 : q 0 = 1 := tendsto_nhds_unique h_at h_one
        rw [← ht0_eq, hq0]
      · rcases eq_or_lt_of_le ht.2 with ht_pi | htpi
        · rw [ht_pi]
          have h_at : Tendsto (fun ε => q (Real.pi - ε)) (𝓝[>] 0) (𝓝 (q Real.pi)) := by
            have h_cont_pi : Tendsto q (𝓝[Set.Icc 0 Real.pi] Real.pi) (𝓝 (q Real.pi)) :=
              hq_cont Real.pi ⟨Real.pi_pos.le, le_rfl⟩
            refine h_cont_pi.comp ?_
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · have h1 : Tendsto (fun ε : ℝ => Real.pi - ε) (𝓝 0) (𝓝 (Real.pi - 0)) :=
                (continuous_const.sub continuous_id).continuousAt
              simp only [sub_zero] at h1
              exact h1.mono_left nhdsWithin_le_nhds
            · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
              exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
          have h_one : Tendsto (fun ε => q (Real.pi - ε)) (𝓝[>] 0) (𝓝 1) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
            exact (hq_Ioo (Real.pi - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩).symm
          exact tendsto_nhds_unique h_at h_one
        · exact hq_Ioo t ⟨ht0, htpi⟩
    exact ⟨c, hc_pos, hy_eq, hq_Icc⟩
  · rintro ⟨c, _, _, hq⟩
    have h_congr : ∫ t in (0 : ℝ)..Real.pi, q t * (Real.sin t) ^ 2 =
        ∫ t in (0 : ℝ)..Real.pi, (Real.sin t) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at ht
      rw [hq t ht, one_mul]
    rw [h_congr]
    have h_sin_cos : ∫ t in (0 : ℝ)..Real.pi, (Real.sin t) ^ 2 =
        ∫ t in (0 : ℝ)..Real.pi, ((1 : ℝ) - (Real.cos t) ^ 2) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      linarith [Real.sin_sq_add_cos_sq t]
    have hcos_int : IntervalIntegrable (fun t => (Real.cos t) ^ 2) volume 0 Real.pi :=
      ((Real.continuous_cos.pow 2 : Continuous fun t => (Real.cos t) ^ 2).intervalIntegrable 0 Real.pi)
    rw [h_sin_cos, intervalIntegral.integral_sub intervalIntegrable_const hcos_int,
      intervalIntegral.integral_const, integral_cos_sq_zero_pi]
    simp [smul_eq_mul]
    ring

end BergerKazdanMain

end BergerKazdan

end

end