module

public import Mathlib

@[expose] public section

namespace TitchmarshConvolution

open MeasureTheory Filter Topology Complex
open scoped Real

/-- Volterra convolution `(f * g)(t) = ∫ s in 0..t, f s * g (t - s)`. -/
noncomputable def conv (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f s * g (t - s)

lemma conv_comm (f g : ℝ → ℝ) (t : ℝ) : conv f g t = conv g f t := by
  unfold conv
  have h := intervalIntegral.integral_comp_sub_left (fun s => g s * f (t - s)) t (a := 0) (b := t)
  simp only [sub_zero, sub_self, sub_sub_cancel] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun s _ => ?_
  ring

lemma conv_shift {f g : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ s ∈ Set.Ico 0 a, f s = 0) (hg : ∀ s ∈ Set.Ico 0 b, g s = 0)
    {t : ℝ} (ht : 0 ≤ t)
    (hf_cont : ContinuousOn f (Set.Icc 0 (a + b + t)))
    (hg_cont : ContinuousOn g (Set.Icc 0 (a + b + t))) :
    conv (fun u => f (a + u)) (fun v => g (b + v)) t = conv f g (a + b + t) := by
  unfold conv
  have h1 : ∫ s in (0 : ℝ)..t, f (a + s) * g (b + (t - s)) =
      ∫ u in a..(a + t), f u * g (a + b + t - u) := by
    have h := intervalIntegral.integral_comp_add_left
      (fun u => f u * g (a + b + t - u)) a (a := 0) (b := t)
    simp only [add_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring_nf
  rw [h1]
  have h_cont : ContinuousOn (fun u => f u * g (a + b + t - u)) (Set.Icc 0 (a + b + t)) := by
    refine hf_cont.mul (hg_cont.comp (continuous_const.sub continuous_id).continuousOn ?_)
    intro u hu
    exact ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
  have h_int : IntervalIntegrable (fun u => f u * g (a + b + t - u)) volume 0 (a + b + t) :=
    (h_cont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have h0a : ∫ u in (0 : ℝ)..a, f u * g (a + b + t - u) = 0 := by
    rw [intervalIntegral.integral_of_le ha]
    have h_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 a)), f u * g (a + b + t - u) = 0 := by
      have h_ne : ∀ᵐ u ∂volume, u ≠ a := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h_ne] with u hu hne
      rw [hf u ⟨hu.1.le, lt_of_le_of_ne hu.2 hne⟩, zero_mul]
    exact MeasureTheory.integral_eq_zero_of_ae h_ae
  have hat : ∫ u in (a + t)..(a + b + t), f u * g (a + b + t - u) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have h_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioc (a + t) (a + b + t))),
        f u * g (a + b + t - u) = 0 := by
      have h_ne : ∀ᵐ u ∂volume, u ≠ a + t := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h_ne] with u hu hne
      have h_lt : a + b + t - u < b := by
        have : a + t < u := lt_of_le_of_ne hu.1.le (Ne.symm hne)
        linarith
      rw [hg (a + b + t - u) ⟨by linarith [hu.2], h_lt⟩, mul_zero]
    exact MeasureTheory.integral_eq_zero_of_ae h_ae
  have h_sub1 : Set.uIcc 0 a ⊆ Set.uIcc 0 (a + b + t) := by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_right (by linarith)
  have h_sub2 : Set.uIcc a (a + b + t) ⊆ Set.uIcc 0 (a + b + t) := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_left ha
  have h_sub3 : Set.uIcc a (a + t) ⊆ Set.uIcc a (a + b + t) := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_right (by linarith)
  have h_sub4 : Set.uIcc (a + t) (a + b + t) ⊆ Set.uIcc a (a + b + t) := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_left (by linarith)
  have h_int_at : IntervalIntegrable (fun u => f u * g (a + b + t - u)) volume a (a + b + t) :=
    h_int.mono_set h_sub2
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (h_int.mono_set h_sub1) h_int_at
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (h_int_at.mono_set h_sub3) (h_int_at.mono_set h_sub4)
  linarith

/-- Mikusinski's exponential moment lemma: if `h` is continuous on `[0, A]` (`0 < A`) and
`∫ v in 0..A, exp (n * v) * h v` is uniformly bounded for `n : ℕ`, then `h = 0` on `[0, A]`. -/
lemma eq_zero_of_exp_integral_bounded {A : ℝ} (hA : 0 < A) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 A))
    (hbound : ∃ C : ℝ, ∀ n : ℕ, |∫ v in (0 : ℝ)..A, Real.exp ((n : ℝ) * v) * h v| ≤ C) :
    ∀ v ∈ Set.Icc 0 A, h v = 0 := by
  obtain ⟨C, hC⟩ := hbound
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h_int_abs : IntervalIntegrable (fun v => |h v|) volume 0 A :=
    ((continuous_abs.comp_continuousOn hh).mono (by rw [Set.uIcc_of_le hA.le])).intervalIntegrable
  have h_int_h : IntervalIntegrable h volume 0 A :=
    (hh.mono (by rw [Set.uIcc_of_le hA.le])).intervalIntegrable
  have h_int_zero : ∀ x ∈ Set.Ioo 0 A, ∫ v in x..A, h v = 0 := by
    intro x hx
    let Φ : ℕ → ℝ → ℝ := fun n v => 1 - Real.exp (-Real.exp ((n : ℝ) * (v - x)))
    have hΦ_bound : ∀ n : ℕ, |∫ v in (0 : ℝ)..A, Φ n v * h v| ≤
        C * (Real.exp (Real.exp (-(n : ℝ) * x)) - 1) := by
      intro n
      let F_term : ℕ → ℝ → ℝ := fun k v =>
        ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
          Real.exp (-(((k + 1 : ℕ) : ℝ) * (n : ℝ) * x)) *
          (Real.exp ((((k + 1) * n : ℕ) : ℝ) * v) * h v)
      have h_sum_eq : ∀ v, Φ n v * h v = ∑' k : ℕ, F_term k v := by
        intro v
        let y := Real.exp ((n : ℝ) * (v - x))
        have hy_exp : Real.exp (-y) = ∑' k : ℕ, (-y) ^ k / (k.factorial : ℝ) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ)]
          simp [smul_eq_mul, inv_mul_eq_div]
        have h_summable : Summable (fun k : ℕ => (-y) ^ k / (k.factorial : ℝ)) := by
          simpa using Real.summable_pow_div_factorial (-y)
        have h1_sub : 1 - Real.exp (-y) =
            ∑' k : ℕ, ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) * y ^ (k + 1) := by
          have h0 := h_summable.tsum_eq_zero_add
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
          rw [hy_exp, h0, sub_add_cancel_left, ← tsum_neg]
          congr 1
          ext k
          rw [neg_pow, show -((-1 : ℝ) ^ (k + 1) * y ^ (k + 1) / ((k + 1).factorial : ℝ)) =
            ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) * y ^ (k + 1) by
              rw [pow_succ]; ring]
        calc
          Φ n v * h v = (1 - Real.exp (-y)) * h v := rfl
          _ = (∑' k : ℕ, ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) * y ^ (k + 1)) * h v := by
              rw [h1_sub]
          _ = ∑' k : ℕ, (((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) * y ^ (k + 1)) * h v := by
              rw [← tsum_mul_right]
          _ = ∑' k : ℕ, F_term k v := by
              congr 1
              ext k
              simp only [F_term, y, ← Real.exp_natCast_mul]
              have hexp : Real.exp (((k + 1 : ℕ) : ℝ) * ((n : ℝ) * (v - x))) =
                  Real.exp (-(((k + 1 : ℕ) : ℝ) * (n : ℝ) * x)) *
                    Real.exp ((((k + 1) * n : ℕ) : ℝ) * v) := by
                rw [← Real.exp_add]
                congr 1
                push_cast
                ring
              rw [hexp]
              ring
      have h_int_F : ∀ k : ℕ, IntervalIntegrable (F_term k) volume 0 A := by
        intro k
        refine IntervalIntegrable.const_mul ?_ _
        have h_cont : ContinuousOn (fun v => Real.exp ((((k + 1) * n : ℕ) : ℝ) * v) * h v)
            (Set.Icc 0 A) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hh
        exact (h_cont.mono (by rw [Set.uIcc_of_le hA.le])).intervalIntegrable
      have h_norm_int : Summable (fun k : ℕ => ∫ v in (0 : ℝ)..A, ‖F_term k v‖) := by
        obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
          (continuous_abs.comp_continuousOn hh)).bddAbove
        have hM' : ∀ v ∈ Set.Icc 0 A, |h v| ≤ M := fun v hv => hM ⟨v, hv, rfl⟩
        have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0 ⟨le_rfl, hA.le⟩)
        let r : ℝ := Real.exp ((n : ℝ) * (A - x))
        have h_sum_r : Summable (fun k : ℕ => (A * M) * (r ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
          refine Summable.mul_left _ ?_
          exact (Real.summable_pow_div_factorial r).comp_injective Nat.succ_injective
        refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) h_sum_r
        · exact intervalIntegral.integral_nonneg hA.le (fun _ _ => norm_nonneg _)
        · have h_le : ∫ v in (0 : ℝ)..A, ‖F_term k v‖ ≤
              ∫ _v in (0 : ℝ)..A, (M * (r ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
            refine intervalIntegral.integral_mono_on hA.le
              (h_int_F k).norm intervalIntegrable_const fun v hv => ?_
            simp only [F_term, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
              one_pow, Nat.abs_cast, Real.abs_exp]
            have h_exp : Real.exp (-(((k + 1 : ℕ) : ℝ) * (n : ℝ) * x)) *
                Real.exp ((((k + 1) * n : ℕ) : ℝ) * v) ≤ r ^ (k + 1) := by
              rw [← Real.exp_add, ← Real.exp_natCast_mul]
              refine Real.exp_le_exp.mpr ?_
              push_cast
              have hkn0 : (0 : ℝ) ≤ ((k : ℝ) + 1) * (n : ℝ) := by positivity
              nlinarith [hv.2]
            calc
              1 / ((k + 1).factorial : ℝ) *
                  Real.exp (-(((k + 1 : ℕ) : ℝ) * (n : ℝ) * x)) *
                  (Real.exp ((((k + 1) * n : ℕ) : ℝ) * v) * |h v|)
                = (Real.exp (-(((k + 1 : ℕ) : ℝ) * (n : ℝ) * x)) *
                    Real.exp ((((k + 1) * n : ℕ) : ℝ) * v)) / ((k + 1).factorial : ℝ) * |h v| := by
                  ring
              _ ≤ (r ^ (k + 1) / ((k + 1).factorial : ℝ)) * M := by
                  gcongr
                  exact hM' v hv
              _ = M * (r ^ (k + 1) / ((k + 1).factorial : ℝ)) := by ring
          have h_le' : ∫ v in (0 : ℝ)..A, ‖F_term k v‖ ≤
              M * (A * (r ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
            simpa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_assoc, mul_div_assoc]
              using h_le
          linarith
      have h_swap : ∫ v in (0 : ℝ)..A, Φ n v * h v =
          ∑' k : ℕ, ∫ v in (0 : ℝ)..A, F_term k v := by
        have h_int_F_set : ∀ k : ℕ, Integrable (F_term k) (volume.restrict (Set.Ioc 0 A)) := by
          intro k
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hA.le).mp (h_int_F k)
        have h_norm_int_set : Summable (fun k : ℕ => ∫ v in Set.Ioc 0 A, ‖F_term k v‖) := by
          simpa only [intervalIntegral.integral_of_le hA.le] using h_norm_int
        have h_enorm_ne_top : ∑' k : ℕ, ∫⁻ v in Set.Ioc 0 A, ‖F_term k v‖ₑ ≠ ⊤ := by
          have h_eq : (fun k : ℕ => ∫⁻ v in Set.Ioc 0 A, ‖F_term k v‖ₑ) =
              fun k : ℕ => ENNReal.ofReal (∫ v in Set.Ioc 0 A, ‖F_term k v‖) := by
            ext k
            rw [ofReal_integral_norm_eq_lintegral_eNorm (h_int_F_set k)]
          rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg
            (fun k => integral_nonneg fun _ => norm_nonneg _) h_norm_int_set]
          exact ENNReal.ofReal_ne_top
        have h_tsum := integral_tsum (fun k => (h_int_F_set k).aestronglyMeasurable) h_enorm_ne_top
        simp only [intervalIntegral.integral_of_le hA.le]
        rw [← h_tsum]
        refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
        exact h_sum_eq v
      rw [h_swap]
      let q : ℝ := Real.exp (-(n : ℝ) * x)
      have h_term_le : ∀ k : ℕ, |∫ v in (0 : ℝ)..A, F_term k v| ≤
          C * (q ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        intro k
        have h_pull : ∫ v in (0 : ℝ)..A, F_term k v =
            ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
              Real.exp (-(((k + 1 : ℕ) : ℝ) * (n : ℝ) * x)) *
              ∫ v in (0 : ℝ)..A, Real.exp ((((k + 1) * n : ℕ) : ℝ) * v) * h v := by
          simp [F_term, intervalIntegral.integral_const_mul]
        rw [h_pull, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          Nat.abs_cast, Real.abs_exp]
        have hq : Real.exp (-(((k + 1 : ℕ) : ℝ) * (n : ℝ) * x)) = q ^ (k + 1) := by
          simp only [q, ← Real.exp_natCast_mul]
          congr 1
          push_cast
          ring
        rw [hq]
        calc
          1 / ((k + 1).factorial : ℝ) * q ^ (k + 1) *
              |∫ v in (0 : ℝ)..A, Real.exp ((((k + 1) * n : ℕ) : ℝ) * v) * h v|
            ≤ 1 / ((k + 1).factorial : ℝ) * q ^ (k + 1) * C := by
                gcongr
                exact hC ((k + 1) * n)
          _ = C * (q ^ (k + 1) / ((k + 1).factorial : ℝ)) := by ring
      have h_sum_q : Summable (fun k : ℕ => C * (q ^ (k + 1) / ((k + 1).factorial : ℝ))) :=
        Summable.mul_left C ((Real.summable_pow_div_factorial q).comp_injective Nat.succ_injective)
      have h_tsum_q : ∑' k : ℕ, C * (q ^ (k + 1) / ((k + 1).factorial : ℝ)) =
          C * (Real.exp q - 1) := by
        rw [tsum_mul_left]
        congr 1
        have hexp : Real.exp q = ∑' k : ℕ, q ^ k / (k.factorial : ℝ) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ)]
          simp [smul_eq_mul, inv_mul_eq_div]
        have h_sub : ∑' k : ℕ, q ^ (k + 1) / ((k + 1).factorial : ℝ) =
            (∑' k : ℕ, q ^ k / (k.factorial : ℝ)) - 1 := by
          have h0 := (Real.summable_pow_div_factorial q).tsum_eq_zero_add
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
          linarith
        rw [h_sub, hexp]
      rw [← h_tsum_q]
      have h_abs_tsum : |∑' k : ℕ, ∫ v in (0 : ℝ)..A, F_term k v| ≤
          ∑' k : ℕ, |∫ v in (0 : ℝ)..A, F_term k v| := by
        have h_summ : Summable (fun k : ℕ => ‖∫ v in (0 : ℝ)..A, F_term k v‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h_term_le h_sum_q
        exact norm_tsum_le_tsum_norm h_summ
      refine h_abs_tsum.trans (Summable.tsum_le_tsum h_term_le ?_ h_sum_q)
      exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h_term_le h_sum_q
    have h_tendsto_zero : Tendsto (fun n : ℕ => ∫ v in (0 : ℝ)..A, Φ n v * h v) atTop (nhds 0) := by
      have h_rhs : Tendsto (fun n : ℕ => C * (Real.exp (Real.exp (-(n : ℝ) * x)) - 1))
          atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => -(n : ℝ) * x) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_mul_const hx.1
        have h2 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) * x)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp h1
        have h3 : Tendsto (fun n : ℕ => C * (Real.exp (Real.exp (-(n : ℝ) * x)) - 1))
            atTop (nhds (C * (Real.exp 0 - 1))) :=
          ((Real.continuous_exp.continuousAt.tendsto.comp h2).sub tendsto_const_nhds).const_mul C
        simpa using h3
      have h_lhs : Tendsto (fun n : ℕ => -(C * (Real.exp (Real.exp (-(n : ℝ) * x)) - 1)))
          atTop (nhds 0) := by
        simpa using h_rhs.neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lhs h_rhs ?_ ?_
      · refine Eventually.of_forall fun n => ?_
        have h_abs := hΦ_bound n
        rw [abs_le] at h_abs
        exact h_abs.1
      · refine Eventually.of_forall fun n => ?_
        exact (le_abs_self _).trans (hΦ_bound n)
    have h_tendsto_ind : Tendsto (fun n : ℕ => ∫ v in (0 : ℝ)..A, Φ n v * h v)
        atTop (nhds (∫ v in (0 : ℝ)..A, Set.indicator (Set.Ioi x) h v)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun v => |h v|) ?_ ?_ h_int_abs ?_
      · refine Eventually.of_forall fun n => ?_
        have h_cont : ContinuousOn (fun v => Φ n v * h v) (Set.Icc 0 A) := by
          refine (ContinuousOn.sub continuousOn_const ?_).mul hh
          exact (Real.continuous_exp.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).neg).continuousOn
        have h_int_n : IntervalIntegrable (fun v => Φ n v * h v) volume 0 A :=
          (h_cont.mono (by rw [Set.uIcc_of_le hA.le])).intervalIntegrable
        rw [Set.uIoc_of_le hA.le]
        exact h_int_n.1.aestronglyMeasurable
      · refine Eventually.of_forall fun n => ?_
        refine ae_of_all _ fun v _ => ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hΦ0 : 0 ≤ Φ n v := by
          simp only [Φ, sub_nonneg]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)
        have hΦ1 : Φ n v ≤ 1 := by
          simp only [Φ, sub_le_self_iff]
          exact (Real.exp_pos _).le
        rw [abs_of_nonneg hΦ0]
        exact mul_le_of_le_one_left (abs_nonneg _) hΦ1
      · have h_ne : ∀ᵐ v ∂volume, v ≠ x :=
          ae_iff.mpr (by simp)
        filter_upwards [h_ne] with v hv _
        rcases lt_or_gt_of_ne hv with hv_lt | hv_gt
        · rw [Set.indicator_of_notMem (not_lt.mpr hv_lt.le)]
          have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (v - x)) atTop atBot :=
            tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.mpr hv_lt)
          have h2 : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (v - x))) atTop (nhds 0) :=
            Real.tendsto_exp_atBot.comp h1
          have h3 : Tendsto (fun n : ℕ => Φ n v) atTop (nhds 0) := by
            have h2' := Real.continuous_exp.continuousAt.tendsto.comp h2.neg
            simpa [Φ] using (tendsto_const_nhds (x := (1 : ℝ))).sub h2'
          simpa using h3.mul_const (h v)
        · rw [Set.indicator_of_mem hv_gt]
          have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (v - x)) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hv_gt)
          have h2 : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (v - x))) atTop atTop :=
            Real.tendsto_exp_atTop.comp h1
          have h3 : Tendsto (fun n : ℕ => Real.exp (-Real.exp ((n : ℝ) * (v - x)))) atTop (nhds 0) :=
            Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h2)
          have h4 : Tendsto (fun n : ℕ => Φ n v) atTop (nhds 1) := by
            simpa [Φ] using (tendsto_const_nhds (x := (1 : ℝ))).sub h3
          simpa using h4.mul_const (h v)
    have h_ind_eq_zero : ∫ v in (0 : ℝ)..A, Set.indicator (Set.Ioi x) h v = 0 :=
      tendsto_nhds_unique h_tendsto_ind h_tendsto_zero
    have h_eq_xA : ∫ v in (0 : ℝ)..A, Set.indicator (Set.Ioi x) h v = ∫ v in x..A, h v := by
      rw [intervalIntegral.integral_of_le hA.le, intervalIntegral.integral_of_le hx.2.le,
        setIntegral_indicator measurableSet_Ioi]
      congr 2
      ext v
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hx.1.trans h1, h2⟩, h1⟩⟩
    linarith
  have h_oo : ∀ x ∈ Set.Ioo 0 A, h x = 0 := by
    intro x hx
    have h_deriv_right : HasDerivAt (fun y => ∫ v in (0 : ℝ)..y, h v) (h x) x := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
      · exact h_int_h.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
          (Set.mem_uIcc.mpr (Or.inl ⟨hx.1.le, hx.2.le⟩)))
      · exact (hh.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
      · exact hh.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have h_deriv_const : HasDerivAt (fun y => (∫ v in (0 : ℝ)..A, h v) - ∫ v in (0 : ℝ)..y, h v)
        (-h x) x :=
      ((hasDerivAt_const x (∫ v in (0 : ℝ)..A, h v)).sub h_deriv_right).congr_deriv (by ring)
    have h_ev : (fun y => ∫ v in y..A, h v) =ᶠ[nhds x]
        (fun y => (∫ v in (0 : ℝ)..A, h v) - ∫ v in (0 : ℝ)..y, h v) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have := intervalIntegral.integral_add_adjacent_intervals
        (h_int_h.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
          (Set.mem_uIcc.mpr (Or.inl ⟨hy.1.le, hy.2.le⟩))))
        (h_int_h.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨hy.1.le, hy.2.le⟩)) (Set.right_mem_uIcc)))
      linarith
    have h_deriv : HasDerivAt (fun y => ∫ v in y..A, h v) (-h x) x :=
      h_deriv_const.congr_of_eventuallyEq h_ev
    have h_deriv0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    have h_ev0 : (fun y => ∫ v in y..A, h v) =ᶠ[nhds x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact h_int_zero y hy
    have h_eq : -h x = 0 := h_deriv.unique (h_deriv0.congr_of_eventuallyEq h_ev0)
    linarith
  have h_closure : Set.Icc (0 : ℝ) A ⊆ closure (Set.Ioo 0 A) := by
    rw [closure_Ioo hA.ne]
  intro v hv
  exact Set.EqOn.of_subset_closure (fun x hx => h_oo x hx) hh continuousOn_const
    Set.Ioo_subset_Icc_self h_closure hv

section HalfDiskPoisson

/-- Reflection-adjusted Herglotz-Riesz kernel for the right half-disk. -/
noncomputable def halfDiskKernel (w z : ℂ) : ℂ :=
  (w + z) / (w - z) - (-starRingEnd ℂ w + z) / (-starRingEnd ℂ w - z)

lemma halfDiskKernel_re_imag_axis (w : ℂ) (y : ℝ) (hw : w ≠ y * I) :
    (halfDiskKernel w (y * I)).re = 0 := by
  have h1 : w - (y : ℂ) * I ≠ 0 := sub_ne_zero.mpr hw
  have hnorm_eq : ‖-starRingEnd ℂ w - (y : ℂ) * I‖ ^ 2 = ‖w - (y : ℂ) * I‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, neg_re, conj_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, sub_im, neg_im, conj_im]
    ring
  have h2 : -starRingEnd ℂ w - (y : ℂ) * I ≠ 0 := by
    intro h0
    have : ‖-starRingEnd ℂ w - (y : ℂ) * I‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
    rw [hnorm_eq] at this
    exact h1 (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
  simp only [halfDiskKernel, sub_re]
  rw [Complex.div_re, Complex.div_re, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    hnorm_eq]
  simp only [add_re, sub_re, neg_re, conj_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
    I_im, mul_one, sub_zero, add_im, sub_im, neg_im, conj_im, add_zero]
  ring

lemma halfDiskKernel_re_eq_poisson_sub {w z : ℂ} :
    (halfDiskKernel w z).re =
      poissonKernel 0 z w - poissonKernel 0 z (-starRingEnd ℂ w) := by
  simp only [halfDiskKernel, sub_re, poissonKernel_eq_re_herglotzRieszKernel,
    Function.comp_apply, herglotzRieszKernel_def, sub_zero]

lemma halfDiskKernel_re_real {R x θ : ℝ} (hR : 0 < R) (hx0 : 0 < x) (hxR : x < R) :
    (halfDiskKernel (R * Complex.exp (θ * I)) x).re =
      (R ^ 2 - x ^ 2) * (4 * x * R * Real.cos θ) /
        (‖R * Complex.exp (θ * I) - x‖ ^ 2 * ‖R * Complex.exp (θ * I) + x‖ ^ 2) := by
  rw [halfDiskKernel_re_eq_poisson_sub]
  simp only [poissonKernel_def, sub_zero]
  have hw_norm : ‖(R : ℂ) * Complex.exp (θ * I)‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hconj_norm : ‖-starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I))‖ = R := by
    rw [norm_neg, Complex.norm_conj, hw_norm]
  have hnorm_x : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have h_add_norm : ‖-starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I)) - (x : ℂ)‖ =
      ‖(R : ℂ) * Complex.exp (θ * I) + x‖ := by
    have h1 : -starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I)) - (x : ℂ) =
        -(starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I) + x)) := by
      simp [add_comm, sub_eq_add_neg]
    rw [h1, norm_neg, Complex.norm_conj]
  have h_sub_norm : ‖(x : ℂ) - (R : ℂ) * Complex.exp (θ * I)‖ =
      ‖(R : ℂ) * Complex.exp (θ * I) - x‖ := norm_sub_rev _ _
  rw [hw_norm, hconj_norm, hnorm_x, h_add_norm]
  have h_diff_sq : ‖(R : ℂ) * Complex.exp (θ * I) + x‖ ^ 2 -
      ‖(R : ℂ) * Complex.exp (θ * I) - x‖ ^ 2 = 4 * x * R * Real.cos θ := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, sub_re, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero, add_im, sub_im, mul_im]
    ring
  have hne1 : ‖(R : ℂ) * Complex.exp (θ * I) - x‖ ≠ 0 := by
    refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_)
    intro heq
    have := congr_arg norm heq
    rw [hw_norm, hnorm_x] at this
    linarith
  have hne2 : ‖(R : ℂ) * Complex.exp (θ * I) + x‖ ≠ 0 := by
    refine norm_ne_zero_iff.mpr ?_
    intro heq
    have := congr_arg norm (eq_neg_of_add_eq_zero_left heq)
    rw [hw_norm, norm_neg, hnorm_x] at this
    linarith
  rw [← h_diff_sq]
  field_simp [hne1, hne2]

lemma poissonKernel_sub_nonneg {w z : ℂ} (hw_re : 0 ≤ w.re) (hz_re : 0 ≤ z.re)
    (hzw : ‖z‖ < ‖w‖) :
    0 ≤ poissonKernel 0 z w - poissonKernel 0 z (-starRingEnd ℂ w) := by
  simp only [poissonKernel_def, sub_zero, sub_nonneg]
  have hw_sq : ‖-starRingEnd ℂ w‖ ^ 2 = ‖w‖ ^ 2 := by rw [norm_neg, Complex.norm_conj]
  rw [hw_sq]
  have h_num : 0 ≤ ‖w‖ ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, norm_nonneg w]
  have h_den1 : 0 < ‖w - z‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ?_))
    intro heq
    rw [heq] at hzw
    exact lt_irrefl _ hzw
  have h_den_le : ‖w - z‖ ^ 2 ≤ ‖-starRingEnd ℂ w - z‖ ^ 2 := by
    rw [norm_sub_rev w z, norm_sub_rev (-starRingEnd ℂ w) z]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, neg_re, conj_re, sub_im, neg_im, conj_im]
    nlinarith [mul_nonneg hw_re hz_re]
  exact div_le_div_of_nonneg_left h_num h_den1 h_den_le

/-- Holomorphic Poisson-like integral on the half-disk. -/
noncomputable def halfDiskIntegral (R : ℝ) (ψ : ℝ → ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * (π : ℂ))) * ∫ θ in (-π / 2)..(π / 2), halfDiskKernel (R * Complex.exp (θ * I)) z * (ψ θ : ℂ)

lemma differentiableOn_halfDiskIntegral {R : ℝ} (hR : 0 < R) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc (-π / 2) (π / 2))) :
    DifferentiableOn ℂ (halfDiskIntegral R ψ) (Metric.ball 0 R) := by
  intro z₀ hz₀
  rw [Metric.mem_ball, dist_zero_right] at hz₀
  have hδ : 0 < (R - ‖z₀‖) / 2 := by linarith
  let δ := (R - ‖z₀‖) / 2
  let F_int : ℂ → ℝ → ℂ := fun z θ =>
    halfDiskKernel (R * Complex.exp (θ * I)) z * (ψ θ : ℂ)
  let F'_int : ℂ → ℝ → ℂ := fun z θ =>
    let w := (R : ℂ) * Complex.exp (θ * I)
    ((2 * w) / (w - z) ^ 2 - (2 * (-starRingEnd ℂ w)) / (-starRingEnd ℂ w - z) ^ 2) * (ψ θ : ℂ)
  obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_abs.comp_continuousOn hψ)).bddAbove
  have hMψ' : ∀ θ ∈ Set.Icc (-π / 2) (π / 2), |ψ θ| ≤ Mψ := fun θ hθ => hMψ ⟨θ, hθ, rfl⟩
  have hMψ0 : 0 ≤ max Mψ 0 := le_max_right _ _
  have hw_norm : ∀ θ : ℝ, ‖(R : ℂ) * Complex.exp (θ * I)‖ = R := fun θ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_dist : ∀ z ∈ Metric.ball z₀ δ, ∀ θ : ℝ,
      δ ≤ ‖(R : ℂ) * Complex.exp (θ * I) - z‖ ∧
      δ ≤ ‖-starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I)) - z‖ := by
    intro z hz θ
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_norm : ‖z‖ < ‖z₀‖ + δ := by
      have := norm_sub_norm_le z z₀
      linarith
    have h1 : δ ≤ ‖(R : ℂ) * Complex.exp (θ * I) - z‖ := by
      have := norm_sub_norm_le ((R : ℂ) * Complex.exp (θ * I)) z
      rw [hw_norm] at this
      linarith [show R - (‖z₀‖ + δ) = δ by dsimp [δ]; ring]
    have h2 : δ ≤ ‖-starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I)) - z‖ := by
      have := norm_sub_norm_le (-starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I))) z
      rw [norm_neg, Complex.norm_conj, hw_norm] at this
      linarith [show R - (‖z₀‖ + δ) = δ by dsimp [δ]; ring]
    exact ⟨h1, h2⟩
  have h_cont_F : ∀ z ∈ Metric.ball z₀ δ, ContinuousOn (F_int z) (Set.Icc (-π / 2) (π / 2)) := by
    intro z hz
    refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.continuousOn.comp hψ (Set.mapsTo_univ _ _))
    have h_w : Continuous (fun θ : ℝ => (R : ℂ) * Complex.exp (θ * I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div (h_w.continuousOn.add continuousOn_const)
        (h_w.continuousOn.sub continuousOn_const) fun θ _ => ?_
      exact norm_ne_zero_iff.mp (hδ.trans_le (hw_dist z hz θ).1).ne'
    · have h_wc : Continuous (fun θ : ℝ => -starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I))) :=
        (Complex.continuous_conj.comp h_w).neg
      refine ContinuousOn.div (h_wc.continuousOn.add continuousOn_const)
        (h_wc.continuousOn.sub continuousOn_const) fun θ _ => ?_
      exact norm_ne_zero_iff.mp (hδ.trans_le (hw_dist z hz θ).2).ne'
  have h_cont_F' : ContinuousOn (F'_int z₀) (Set.Icc (-π / 2) (π / 2)) := by
    refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.continuousOn.comp hψ (Set.mapsTo_univ _ _))
    have h_w : Continuous (fun θ : ℝ => (R : ℂ) * Complex.exp (θ * I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have h_wc : Continuous (fun θ : ℝ => -starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I))) :=
      (Complex.continuous_conj.comp h_w).neg
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div (continuousOn_const.mul h_w.continuousOn)
        ((h_w.continuousOn.sub continuousOn_const).pow 2) fun θ _ => ?_
      exact pow_ne_zero 2 (norm_ne_zero_iff.mp (hδ.trans_le (hw_dist z₀ (Metric.mem_ball_self hδ) θ).1).ne')
    · refine ContinuousOn.div (continuousOn_const.mul h_wc.continuousOn)
        ((h_wc.continuousOn.sub continuousOn_const).pow 2) fun θ _ => ?_
      exact pow_ne_zero 2 (norm_ne_zero_iff.mp (hδ.trans_le (hw_dist z₀ (Metric.mem_ball_self hδ) θ).2).ne')
  have h_le_pi : (-π / 2 : ℝ) ≤ π / 2 := by linarith [Real.pi_pos]
  have h_deriv_at : HasDerivAt (fun z => ∫ θ in (-π / 2)..(π / 2), F_int z θ)
      (∫ θ in (-π / 2)..(π / 2), F'_int z₀ θ) z₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F_int) (F' := F'_int) (x₀ := z₀) (s := Metric.ball z₀ δ)
      (bound := fun _ => (4 * R / δ ^ 2) * max Mψ 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Metric.ball_mem_nhds z₀ hδ
    · filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
      rw [Set.uIoc_of_le h_le_pi]
      exact ((h_cont_F z hz).mono (by rw [Set.uIcc_of_le h_le_pi])).intervalIntegrable.1.aestronglyMeasurable
    · exact ((h_cont_F z₀ (Metric.mem_ball_self hδ)).mono (by rw [Set.uIcc_of_le h_le_pi])).intervalIntegrable
    · rw [Set.uIoc_of_le h_le_pi]
      exact (h_cont_F'.mono (by rw [Set.uIcc_of_le h_le_pi])).intervalIntegrable.1.aestronglyMeasurable
    · refine ae_of_all _ fun θ hθ z hz => ?_
      rw [Set.uIoc_of_le h_le_pi] at hθ
      have hθ_icc : θ ∈ Set.Icc (-π / 2) (π / 2) := ⟨hθ.1.le, hθ.2⟩
      have hd1 := (hw_dist z hz θ).1
      have hd2 := (hw_dist z hz θ).2
      have h_w_norm : ‖2 * ((R : ℂ) * Complex.exp (θ * I))‖ = 2 * R := by
        rw [norm_mul, Complex.norm_ofNat, hw_norm]
      have h_wc_norm : ‖2 * (-starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I)))‖ = 2 * R := by
        rw [norm_mul, Complex.norm_ofNat, norm_neg, Complex.norm_conj, hw_norm]
      simp only [F'_int, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h_sub_le : ‖2 * ((R : ℂ) * Complex.exp (θ * I)) /
            ((R : ℂ) * Complex.exp (θ * I) - z) ^ 2 -
          2 * (-starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I))) /
            (-starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I)) - z) ^ 2‖ ≤ 4 * R / δ ^ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_div, norm_div, norm_pow, norm_pow, h_w_norm, h_wc_norm]
        have h1 : 2 * R / ‖(R : ℂ) * Complex.exp (θ * I) - z‖ ^ 2 ≤ 2 * R / δ ^ 2 := by
          gcongr
        have h2 : 2 * R / ‖-starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I)) - z‖ ^ 2 ≤ 2 * R / δ ^ 2 := by
          gcongr
        have h_sum_eq : 2 * R / δ ^ 2 + 2 * R / δ ^ 2 = 4 * R / δ ^ 2 := by ring
        linarith
      exact mul_le_mul h_sub_le ((hMψ' θ hθ_icc).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun θ hθ z hz => ?_
      rw [Set.uIoc_of_le h_le_pi] at hθ
      have hd1 : (R : ℂ) * Complex.exp (θ * I) - z ≠ 0 :=
        norm_ne_zero_iff.mp (hδ.trans_le (hw_dist z hz θ).1).ne'
      have hd2 : -starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I)) - z ≠ 0 :=
        norm_ne_zero_iff.mp (hδ.trans_le (hw_dist z hz θ).2).ne'
      have h_rat (w : ℂ) (hwz : w - z ≠ 0) :
          HasDerivAt (fun u => (w + u) / (w - u)) (2 * w / (w - z) ^ 2) z := by
        have h_num : HasDerivAt (fun u => w + u) 1 z := by
          simpa using (hasDerivAt_id z).const_add w
        have h_den : HasDerivAt (fun u => w - u) (-1) z := by
          simpa using (hasDerivAt_id z).const_sub w
        convert h_num.div h_den hwz using 1
        ring
      have hk := (h_rat _ hd1).sub (h_rat _ hd2)
      exact hk.mul_const (ψ θ : ℂ)
  exact ((hasDerivAt_const z₀ (1 / (2 * (π : ℂ)))).mul h_deriv_at).differentiableAt.differentiableWithinAt

lemma halfDiskIntegral_re_imag_axis {R : ℝ} (hR : 0 < R) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc (-π / 2) (π / 2))) {y : ℝ} (hy : |y| < R) :
    (halfDiskIntegral R ψ (y * I)).re = 0 := by
  unfold halfDiskIntegral
  have h_le_pi : (-π / 2 : ℝ) ≤ π / 2 := by linarith [Real.pi_pos]
  have h_real : (1 / (2 * (π : ℂ))) = (((1 / (2 * π) : ℝ) : ℂ)) := by push_cast; rfl
  rw [h_real, Complex.re_ofReal_mul]
  have h_int : IntervalIntegrable
      (fun θ => halfDiskKernel (R * Complex.exp (θ * I)) (y * I) * (ψ θ : ℂ))
      volume (-π / 2) (π / 2) := by
    have hw_ne : ∀ θ : ℝ, (R : ℂ) * Complex.exp (θ * I) - (y : ℂ) * I ≠ 0 := by
      intro θ heq
      have := congr_arg norm (sub_eq_zero.mp heq)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp_ofReal_mul_I,
        mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at this
      linarith
    have hw_ne2 : ∀ θ : ℝ, -starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I)) - (y : ℂ) * I ≠ 0 := by
      intro θ heq
      have := congr_arg norm (sub_eq_zero.mp heq)
      rw [norm_neg, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one] at this
      linarith
    have h_w : Continuous (fun θ : ℝ => (R : ℂ) * Complex.exp (θ * I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have h_wc : Continuous (fun θ : ℝ => -starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I))) :=
      (Complex.continuous_conj.comp h_w).neg
    have h_cont : ContinuousOn
        (fun θ : ℝ => halfDiskKernel (R * Complex.exp (θ * I)) (y * I) * (ψ θ : ℂ))
        (Set.Icc (-π / 2 : ℝ) (π / 2)) := by
      refine ContinuousOn.mul (ContinuousOn.sub ?_ ?_)
        (Complex.continuous_ofReal.continuousOn.comp hψ (fun (_ : ℝ) _ => Set.mem_univ _))
      · exact ContinuousOn.div (h_w.continuousOn.add continuousOn_const)
          (h_w.continuousOn.sub continuousOn_const) fun θ _ => hw_ne θ
      · exact ContinuousOn.div (h_wc.continuousOn.add continuousOn_const)
          (h_wc.continuousOn.sub continuousOn_const) fun θ _ => hw_ne2 θ
    exact (h_cont.mono (by rw [Set.uIcc_of_le h_le_pi])).intervalIntegrable
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm h_int]
  have h_zero : ∫ θ in (-π / 2)..(π / 2),
      Complex.reCLM (halfDiskKernel (R * Complex.exp (θ * I)) (y * I) * (ψ θ : ℂ)) = 0 := by
    refine intervalIntegral.integral_zero.symm.trans (intervalIntegral.integral_congr fun θ _ => ?_) |>.symm
    have hw_ne : (R : ℂ) * Complex.exp (θ * I) ≠ (y : ℂ) * I := by
      intro heq
      have := congr_arg norm heq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp_ofReal_mul_I,
        mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at this
      linarith
    simp [Complex.reCLM_apply, halfDiskKernel_re_imag_axis _ y hw_ne]
  rw [h_zero, mul_zero]

lemma halfDiskIntegral_re_real {R x : ℝ} (hR : 0 < R) (hx0 : 0 < x) (hxR : x < R)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc (-π / 2) (π / 2))) :
    (halfDiskIntegral R ψ x).re =
      (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2),
        ((R ^ 2 - x ^ 2) * (4 * x * R * Real.cos θ) /
          (‖R * Complex.exp (θ * I) - x‖ ^ 2 * ‖R * Complex.exp (θ * I) + x‖ ^ 2)) * ψ θ := by
  unfold halfDiskIntegral
  have h_le_pi : (-π / 2 : ℝ) ≤ π / 2 := by linarith [Real.pi_pos]
  have h_real : (1 / (2 * (π : ℂ))) = (((1 / (2 * π) : ℝ) : ℂ)) := by push_cast; rfl
  rw [h_real, Complex.re_ofReal_mul]
  have h_int : IntervalIntegrable
      (fun θ => halfDiskKernel (R * Complex.exp (θ * I)) x * (ψ θ : ℂ))
      volume (-π / 2) (π / 2) := by
    have hw_ne : ∀ θ : ℝ, (R : ℂ) * Complex.exp (θ * I) - (x : ℂ) ≠ 0 := by
      intro θ heq
      have := congr_arg norm (sub_eq_zero.mp heq)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp_ofReal_mul_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] at this
      linarith
    have hw_ne2 : ∀ θ : ℝ, -starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I)) - (x : ℂ) ≠ 0 := by
      intro θ heq
      have := congr_arg norm (sub_eq_zero.mp heq)
      rw [norm_neg, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hx0] at this
      linarith
    have h_w : Continuous (fun θ : ℝ => (R : ℂ) * Complex.exp (θ * I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have h_wc : Continuous (fun θ : ℝ => -starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I))) :=
      (Complex.continuous_conj.comp h_w).neg
    have h_cont : ContinuousOn
        (fun θ : ℝ => halfDiskKernel (R * Complex.exp (θ * I)) x * (ψ θ : ℂ))
        (Set.Icc (-π / 2 : ℝ) (π / 2)) := by
      refine ContinuousOn.mul (ContinuousOn.sub ?_ ?_)
        (Complex.continuous_ofReal.continuousOn.comp hψ (fun (_ : ℝ) _ => Set.mem_univ _))
      · exact ContinuousOn.div (h_w.continuousOn.add continuousOn_const)
          (h_w.continuousOn.sub continuousOn_const) fun θ _ => hw_ne θ
      · exact ContinuousOn.div (h_wc.continuousOn.add continuousOn_const)
          (h_wc.continuousOn.sub continuousOn_const) fun θ _ => hw_ne2 θ
    exact (h_cont.mono (by rw [Set.uIcc_of_le h_le_pi])).intervalIntegrable
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm h_int]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  rw [halfDiskKernel_re_real hR hx0 hxR]

lemma poissonKernel_circleIntegral {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ < R) :
    ∫ θ in (-π)..π, poissonKernel 0 z (R * Complex.exp (θ * I)) = 2 * π := by
  have h_avg_c : Real.circleAverage (poissonKernel 0 z • (fun _ : ℂ => (1 : ℂ))) 0 R = 1 := by
    have h_diff : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (Metric.ball 0 R) :=
      (differentiableOn_const (1 : ℂ)).diffContOnCl
    exact h_diff.circleAverage_poissonKernel_smul (c := 0) (R := R)
      (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have h_avg : Real.circleAverage (poissonKernel 0 z) 0 R = 1 := by
    have h_re := congr_arg Complex.re h_avg_c
    rw [Real.circleAverage_def] at h_re ⊢
    simp only [smul_eq_mul, Complex.real_smul] at h_re ⊢
    rw [show (fun θ : ℝ => (poissonKernel 0 z • fun _ : ℂ => (1 : ℂ)) (circleMap 0 R θ)) =
      (fun θ : ℝ => (poissonKernel 0 z (circleMap 0 R θ) : ℂ)) by ext θ; simp [Complex.real_smul]]
      at h_re
    have h_int : IntervalIntegrable (fun θ : ℝ => (poissonKernel 0 z (circleMap 0 R θ) : ℂ))
        volume 0 (2 * π) := by
      have h_cont : Continuous (fun θ : ℝ => (poissonKernel 0 z (circleMap 0 R θ) : ℂ)) := by
        refine Complex.continuous_ofReal.comp ?_
        simp only [poissonKernel_def, sub_zero]
        have h_c : Continuous (circleMap 0 R) := continuous_circleMap 0 R
        refine Continuous.div ((h_c.norm.pow 2).sub continuous_const)
          ((h_c.sub continuous_const).norm.pow 2) fun θ => ?_
        refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_))
        intro heq
        have := congr_arg norm heq
        simp only [circleMap, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one] at this
        linarith [hz]
      exact h_cont.intervalIntegrable _ _
    rw [Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm h_int] at h_re
    simpa [Complex.reCLM_apply] using h_re
  rw [Real.circleAverage_def] at h_avg
  have h_per : Function.Periodic (fun θ : ℝ => poissonKernel 0 z (R * Complex.exp (θ * I))) (2 * π) := by
    intro θ
    dsimp only
    have hexp : Complex.exp (((θ + 2 * π : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have h_eq : ∫ θ in (-π)..π, poissonKernel 0 z (R * Complex.exp (θ * I)) =
      ∫ θ in (0 : ℝ)..(2 * π), poissonKernel 0 z (R * Complex.exp (θ * I)) := by
    have h := h_per.intervalIntegral_add_eq (-π) 0
    simpa [show (-π : ℝ) + 2 * π = π by ring, show (0 : ℝ) + 2 * π = 2 * π by ring] using h
  rw [h_eq]
  have h_cmap : (fun θ : ℝ => poissonKernel 0 z (R * Complex.exp (θ * I))) =
      (fun θ : ℝ => poissonKernel 0 z (circleMap 0 R θ)) := by
    ext θ
    simp [circleMap, mul_comm]
  rw [h_cmap]
  have h_simp : (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), poissonKernel 0 z (circleMap 0 R θ) = 1 := by
    simpa [smul_eq_mul] using h_avg
  have h2pi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [h2pi] at h_simp ⊢
  linarith

lemma cos_le_cos_of_mem_Icc {δ α : ℝ} (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) (hαδ : α ≤ 2 * π - δ) :
    Real.cos α ≤ Real.cos δ := by
  by_cases hα : α ≤ π
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 hα hδα
  · push Not at hα
    have h1 : 0 ≤ 2 * π - α := by linarith
    have h2 : 2 * π - α ≤ π := by linarith
    have h3 : δ ≤ 2 * π - α := by linarith
    rw [← Real.cos_two_pi_sub α]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 h2 h3

lemma poissonKernel_le_of_cos_le {R r φ θ δ : ℝ} (hr0 : 0 < r) (hrR : r < R)
    (hδ0 : 0 < δ) (hδπ : δ < π / 2)
    (hcos : Real.cos (φ - θ) ≤ Real.cos δ) :
    poissonKernel 0 (r * Complex.exp (φ * I)) (R * Complex.exp (θ * I)) ≤
      (R ^ 2 - r ^ 2) / (2 * R * r * (1 - Real.cos δ)) := by
  simp only [poissonKernel_def, sub_zero]
  have hw_norm : ‖(R : ℂ) * Complex.exp (θ * I)‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr0.trans hrR),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_norm : ‖(r : ℂ) * Complex.exp (φ * I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hw_norm, hz_norm]
  have h_cos_lt : Real.cos δ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ0.le, by linarith⟩ hδ0
  have h_den_pos : 0 < 2 * R * r * (1 - Real.cos δ) :=
    mul_pos (mul_pos (mul_pos two_pos (hr0.trans hrR)) hr0) (sub_pos.mpr h_cos_lt)
  have h_norm_sq : ‖(R : ℂ) * Complex.exp (θ * I) - (r : ℂ) * Complex.exp (φ * I)‖ ^ 2 =
      R ^ 2 + r ^ 2 - 2 * R * r * Real.cos (φ - θ) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, sub_im, mul_im, add_zero]
    rw [Real.cos_sub]
    have h1 := Real.cos_sq_add_sin_sq θ
    have h2 := Real.cos_sq_add_sin_sq φ
    nlinarith [sq_nonneg R, sq_nonneg r]
  rw [h_norm_sq]
  refine div_le_div_of_nonneg_left (by nlinarith) h_den_pos ?_
  have h_sq_ge : 2 * R * r ≤ R ^ 2 + r ^ 2 := by nlinarith [sq_nonneg (R - r)]
  nlinarith [mul_pos (hr0.trans hrR) hr0]

lemma halfDiskIntegral_re_lower_bound {R : ℝ} (hR : 0 < R) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc (-π / 2) (π / 2)))
    (hψ_neg : ψ (-π / 2) ≤ 0) (hψ_pos : ψ (π / 2) ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ ∈ Set.Ioo 0 R, ∀ r ∈ Set.Ioo r₀ R, ∀ φ ∈ Set.Icc (-π / 2) (π / 2),
      ψ φ - ε ≤ (halfDiskIntegral R ψ (r * Complex.exp (φ * I))).re := by
  have h_le_pi : (-π / 2 : ℝ) ≤ π / 2 := by linarith [Real.pi_pos]
  obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_abs.comp_continuousOn hψ)).bddAbove
  have hMψ' : ∀ θ ∈ Set.Icc (-π / 2) (π / 2), |ψ θ| ≤ Mψ := fun θ hθ => hMψ ⟨θ, hθ, rfl⟩
  have hMψ0 : 0 ≤ Mψ := (abs_nonneg _).trans (hMψ' 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have h_uc : UniformContinuousOn ψ (Set.Icc (-π / 2) (π / 2)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hψ
  rw [Metric.uniformContinuousOn_iff] at h_uc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h_uc (ε / 4) (by linarith)
  let δ := min δ₁ (π / 4)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by linarith [Real.pi_pos])
  have hδ_le : δ ≤ δ₁ := min_le_left _ _
  have hδ_pi4 : δ ≤ π / 4 := min_le_right _ _
  have hδ_pi2 : δ < π / 2 := lt_of_le_of_lt hδ_pi4 (by linarith [Real.pi_pos])
  have h_cos_lt : Real.cos δ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ_pos.le, by linarith⟩ hδ_pos
  have h_tendsto_zero : Tendsto
      (fun r : ℝ => (R ^ 2 - r ^ 2) / (2 * R * r * (1 - Real.cos δ)))
      (nhdsWithin R (Set.Iio R)) (nhds 0) := by
    have h_cont : ContinuousAt
        (fun r : ℝ => (R ^ 2 - r ^ 2) / (2 * R * r * (1 - Real.cos δ))) R := by
      refine ContinuousAt.div (continuousAt_const.sub (continuousAt_id.pow 2)) ?_ ?_
      · exact ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
      · exact (mul_pos (mul_pos (mul_pos two_pos hR) hR) (sub_pos.mpr h_cos_lt)).ne'
    have h0 : (R ^ 2 - R ^ 2) / (2 * R * R * (1 - Real.cos δ)) = 0 := by simp
    rw [← h0]
    exact h_cont.continuousWithinAt.tendsto
  have h_ev1 : ∀ᶠ r in nhdsWithin R (Set.Iio R),
      (R ^ 2 - r ^ 2) / (2 * R * r * (1 - Real.cos δ)) * (2 * Mψ + 1) < ε / 4 := by
    have h_mul := h_tendsto_zero.mul_const (2 * Mψ + 1)
    rw [zero_mul] at h_mul
    exact h_mul.eventually (gt_mem_nhds (by linarith))
  have h_ev2 : ∀ᶠ r in nhdsWithin R (Set.Iio R), R / 2 < r :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (by linarith))
  have h_ev := h_ev1.and h_ev2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  obtain ⟨η, hη_pos, hη⟩ := h_ev
  let r₀ := max (R / 2) (R - η / 2)
  refine ⟨r₀, ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
    max_lt (by linarith) (by linarith)⟩, fun r hr φ hφ => ?_⟩
  have hr_half : R / 2 < r := lt_of_le_of_lt (le_max_left _ _) hr.1
  have hr_pos : 0 < r := lt_trans (by linarith) hr_half
  have hr_dist : dist r R < η := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
    have := lt_of_le_of_lt (le_max_right _ _) hr.1
    linarith
  have h_r_bound := (hη hr_dist hr.2).1
  -- Set up the Poisson difference kernel `Pdiff θ`
  let z : ℂ := r * Complex.exp (φ * I)
  have hz_norm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_re : 0 ≤ z.re := by
    simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
    exact mul_nonneg hr_pos.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2⟩)
  let Pdiff : ℝ → ℝ := fun θ =>
    poissonKernel 0 z (R * Complex.exp (θ * I)) -
      poissonKernel 0 z (-starRingEnd ℂ (R * Complex.exp (θ * I)))
  have hPdiff_nonneg : ∀ θ ∈ Set.Icc (-π / 2) (π / 2), 0 ≤ Pdiff θ := by
    intro θ hθ
    refine poissonKernel_sub_nonneg ?_ hz_re ?_
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
      exact mul_nonneg hR.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
    · rw [hz_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr.2
  have hP1_nonneg : ∀ θ : ℝ, 0 ≤ poissonKernel 0 z (R * Complex.exp (θ * I)) := by
    intro θ
    simp only [poissonKernel_def, sub_zero]
    have hw : ‖(R : ℂ) * Complex.exp (θ * I)‖ = R := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hw, hz_norm]
    exact div_nonneg (by nlinarith [hr.2, hr_pos, hR]) (sq_nonneg _)
  have hP2_nonneg : ∀ θ : ℝ, 0 ≤ poissonKernel 0 z (-starRingEnd ℂ (R * Complex.exp (θ * I))) := by
    intro θ
    simp only [poissonKernel_def, sub_zero]
    have hw : ‖-starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I))‖ = R := by
      rw [norm_neg, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hw, hz_norm]
    exact div_nonneg (by nlinarith [hr.2, hr_pos, hR]) (sq_nonneg _)
  have hPdiff_le_P1 : ∀ θ : ℝ, Pdiff θ ≤ poissonKernel 0 z (R * Complex.exp (θ * I)) :=
    fun θ => sub_le_self _ (hP2_nonneg θ)
  have h_re_eq : (halfDiskIntegral R ψ z).re = (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), Pdiff θ * ψ θ := by
    unfold halfDiskIntegral
    have h_real : (1 / (2 * (π : ℂ))) = (((1 / (2 * π) : ℝ) : ℂ)) := by push_cast; rfl
    rw [h_real, Complex.re_ofReal_mul]
    have h_int : IntervalIntegrable
        (fun θ => halfDiskKernel (R * Complex.exp (θ * I)) z * (ψ θ : ℂ))
        volume (-π / 2) (π / 2) := by
      have hw_ne : ∀ θ : ℝ, (R : ℂ) * Complex.exp (θ * I) - z ≠ 0 := by
        intro θ heq
        have := congr_arg norm (sub_eq_zero.mp heq)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          Complex.norm_exp_ofReal_mul_I, mul_one, hz_norm] at this
        linarith [hr.2]
      have hw_ne2 : ∀ θ : ℝ, -starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I)) - z ≠ 0 := by
        intro θ heq
        have := congr_arg norm (sub_eq_zero.mp heq)
        rw [norm_neg, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          Complex.norm_exp_ofReal_mul_I, mul_one, hz_norm] at this
        linarith [hr.2]
      have h_w : Continuous (fun θ : ℝ => (R : ℂ) * Complex.exp (θ * I)) :=
        continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      have h_wc : Continuous (fun θ : ℝ => -starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I))) :=
        (Complex.continuous_conj.comp h_w).neg
      have h_cont : ContinuousOn
          (fun θ : ℝ => halfDiskKernel (R * Complex.exp (θ * I)) z * (ψ θ : ℂ))
          (Set.Icc (-π / 2 : ℝ) (π / 2)) := by
        refine ContinuousOn.mul (ContinuousOn.sub ?_ ?_)
          (Complex.continuous_ofReal.continuousOn.comp hψ (fun (_ : ℝ) _ => Set.mem_univ _))
        · exact ContinuousOn.div (h_w.continuousOn.add continuousOn_const)
            (h_w.continuousOn.sub continuousOn_const) fun θ _ => hw_ne θ
        · exact ContinuousOn.div (h_wc.continuousOn.add continuousOn_const)
            (h_wc.continuousOn.sub continuousOn_const) fun θ _ => hw_ne2 θ
      exact (h_cont.mono (by rw [Set.uIcc_of_le h_le_pi])).intervalIntegrable
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm h_int]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Pdiff]
    rw [halfDiskKernel_re_eq_poisson_sub]
  -- Continuity and integrability of P1, P2, Pdiff
  have hP1_cont : Continuous (fun θ : ℝ => poissonKernel 0 z (R * Complex.exp (θ * I))) := by
    simp only [poissonKernel_def, sub_zero]
    have h_w : Continuous (fun θ : ℝ => (R : ℂ) * Complex.exp (θ * I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    refine Continuous.div ((h_w.norm.pow 2).sub continuous_const)
      ((h_w.sub continuous_const).norm.pow 2) fun θ => ?_
    refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_))
    intro heq
    have := congr_arg norm heq
    rw [hz_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      Complex.norm_exp_ofReal_mul_I, mul_one] at this
    linarith [hr.2]
  have hP2_cont : Continuous (fun θ : ℝ => poissonKernel 0 z (-starRingEnd ℂ (R * Complex.exp (θ * I)))) := by
    simp only [poissonKernel_def, sub_zero]
    have h_wc : Continuous (fun θ : ℝ => -starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I))) :=
      (Complex.continuous_conj.comp (continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).neg
    refine Continuous.div ((h_wc.norm.pow 2).sub continuous_const)
      ((h_wc.sub continuous_const).norm.pow 2) fun θ => ?_
    refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_))
    intro heq
    have := congr_arg norm heq
    rw [hz_norm, norm_neg, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one] at this
    linarith [hr.2]
  have hPdiff_cont : Continuous Pdiff := hP1_cont.sub hP2_cont
  have hPdiff_int : IntervalIntegrable Pdiff volume (-π / 2) (π / 2) :=
    hPdiff_cont.intervalIntegrable _ _
  have hPdiff_ψ_int : IntervalIntegrable (fun θ => Pdiff θ * ψ θ) volume (-π / 2) (π / 2) :=
    ((hPdiff_cont.continuousOn.mul hψ).mono (by rw [Set.uIcc_of_le h_le_pi])).intervalIntegrable
  let w : ℝ := (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), Pdiff θ
  have hw0 : 0 ≤ w := by
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg h_le_pi fun θ hθ => hPdiff_nonneg θ hθ
  have hw1 : w ≤ 1 := by
    have h_le1 : ∫ θ in (-π / 2)..(π / 2), Pdiff θ ≤
        ∫ θ in (-π / 2)..(π / 2), poissonKernel 0 z (R * Complex.exp (θ * I)) :=
      intervalIntegral.integral_mono_on h_le_pi hPdiff_int (hP1_cont.intervalIntegrable _ _)
        fun θ _ => hPdiff_le_P1 θ
    have h_le2 : ∫ θ in (-π / 2)..(π / 2), poissonKernel 0 z (R * Complex.exp (θ * I)) ≤
        ∫ θ in (-π)..π, poissonKernel 0 z (R * Complex.exp (θ * I)) := by
      rw [intervalIntegral.integral_of_le h_le_pi,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (-π : ℝ) ≤ π)]
      refine setIntegral_mono_set (hP1_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (ae_of_all _ fun θ => hP1_nonneg θ)
        (Eventually.of_forall fun _ h => Set.Ioc_subset_Ioc (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) h)
    have h_circ := poissonKernel_circleIntegral hR (by rw [hz_norm]; exact hr.2)
    have h_2pi : 0 < 2 * π := by positivity
    calc w = (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), Pdiff θ := rfl
      _ ≤ (1 / (2 * π)) * (2 * π) := by gcongr; linarith
      _ = 1 := by field_simp
  -- Bound `(H_half z).re - w * ψ φ`
  have h_diff_bound : - (ε / 2) ≤ (halfDiskIntegral R ψ z).re - w * ψ φ := by
    rw [h_re_eq]
    have h_eq_int : (1 / (2 * π)) * (∫ θ in (-π / 2)..(π / 2), Pdiff θ * ψ θ) - w * ψ φ =
        (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), Pdiff θ * (ψ θ - ψ φ) := by
      calc (1 / (2 * π)) * (∫ θ in (-π / 2)..(π / 2), Pdiff θ * ψ θ) - w * ψ φ
        _ = (1 / (2 * π)) * ((∫ θ in (-π / 2)..(π / 2), Pdiff θ * ψ θ) -
              ∫ θ in (-π / 2)..(π / 2), Pdiff θ * ψ φ) := by
            have h_pull : ∫ θ in (-π / 2)..(π / 2), Pdiff θ * ψ φ =
                (∫ θ in (-π / 2)..(π / 2), Pdiff θ) * ψ φ :=
              intervalIntegral.integral_mul_const (ψ φ) Pdiff
            simp only [w, h_pull]
            ring
        _ = (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), Pdiff θ * (ψ θ - ψ φ) := by
            congr 1
            calc (∫ θ in (-π / 2)..(π / 2), Pdiff θ * ψ θ) -
                  ∫ θ in (-π / 2)..(π / 2), Pdiff θ * ψ φ
              _ = ∫ θ in (-π / 2)..(π / 2), (Pdiff θ * ψ θ - Pdiff θ * ψ φ) :=
                  (intervalIntegral.integral_sub hPdiff_ψ_int (hPdiff_int.mul_const (ψ φ))).symm
              _ = ∫ θ in (-π / 2)..(π / 2), Pdiff θ * (ψ θ - ψ φ) :=
                  intervalIntegral.integral_congr fun θ _ => by ring
    rw [h_eq_int]
    let B : ℝ := (R ^ 2 - r ^ 2) / (2 * R * r * (1 - Real.cos δ))
    have hB0 : 0 ≤ B := by
      have h_den : 0 < 2 * R * r * (1 - Real.cos δ) :=
        mul_pos (mul_pos (mul_pos two_pos hR) hr_pos) (sub_pos.mpr h_cos_lt)
      exact div_nonneg (by nlinarith [hr.2, hr_pos, hR]) h_den.le
    have h_pt_bound : ∀ θ ∈ Set.Icc (-π / 2) (π / 2),
        -(Pdiff θ * (ε / 4) + B * (2 * Mψ)) ≤ Pdiff θ * (ψ θ - ψ φ) := by
      intro θ hθ
      have hPθ := hPdiff_nonneg θ hθ
      by_cases h_near : |θ - φ| < δ
      · have hψ_diff := hδ₁ θ hθ φ hφ (by rw [Real.dist_eq]; exact h_near.trans_le hδ_le)
        rw [Real.dist_eq, abs_lt] at hψ_diff
        have h1 : Pdiff θ * (-(ε / 4)) ≤ Pdiff θ * (ψ θ - ψ φ) :=
          mul_le_mul_of_nonneg_left hψ_diff.1.le hPθ
        have h2 : 0 ≤ B * (2 * Mψ) := by positivity
        linarith
      · push Not at h_near
        have h_cos_le : Real.cos (φ - θ) ≤ Real.cos δ := by
          rw [← Real.cos_abs (φ - θ)]
          have h_abs_ge : δ ≤ |φ - θ| := by rwa [abs_sub_comm]
          have h_abs_le : |φ - θ| ≤ π := by
            rw [abs_le]
            constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]
          exact Real.cos_le_cos_of_nonneg_of_le_pi hδ_pos.le h_abs_le h_abs_ge
        have hP1_le : poissonKernel 0 z (R * Complex.exp (θ * I)) ≤ B :=
          poissonKernel_le_of_cos_le hr_pos hr.2 hδ_pos hδ_pi2 h_cos_le
        have hP_le : Pdiff θ ≤ B := (hPdiff_le_P1 θ).trans hP1_le
        have h_abs_diff : -(2 * Mψ) ≤ ψ θ - ψ φ := by
          have h1 := abs_le.mp (hMψ' θ hθ)
          have h2 := abs_le.mp (hMψ' φ hφ)
          linarith
        have h1 : -(B * (2 * Mψ)) ≤ Pdiff θ * (ψ θ - ψ φ) := by
          calc -(B * (2 * Mψ)) = B * (-(2 * Mψ)) := by ring
            _ ≤ Pdiff θ * (-(2 * Mψ)) := by
                have := mul_le_mul_of_nonneg_right hP_le (by linarith : (0 : ℝ) ≤ 2 * Mψ)
                linarith
            _ ≤ Pdiff θ * (ψ θ - ψ φ) := mul_le_mul_of_nonneg_left h_abs_diff hPθ
        have h2 : 0 ≤ Pdiff θ * (ε / 4) := by positivity
        linarith
    have h_int_bound : ∫ θ in (-π / 2)..(π / 2), -(Pdiff θ * (ε / 4) + B * (2 * Mψ)) ≤
        ∫ θ in (-π / 2)..(π / 2), Pdiff θ * (ψ θ - ψ φ) := by
      refine intervalIntegral.integral_mono_on h_le_pi
        ((hPdiff_int.mul_const _).add intervalIntegrable_const).neg
        (((hPdiff_cont.continuousOn.mul (hψ.sub continuousOn_const)).mono
          (by rw [Set.uIcc_of_le h_le_pi])).intervalIntegrable) h_pt_bound
    have h_rhs_eval : (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), -(Pdiff θ * (ε / 4) + B * (2 * Mψ)) =
        -(w * (ε / 4) + B * (2 * Mψ) * (1 / 2)) := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_add
        (hPdiff_int.mul_const _) intervalIntegrable_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const, smul_eq_mul]
      have h_pi_ne : π ≠ 0 := Real.pi_ne_zero
      simp only [w]
      field_simp [h_pi_ne]
      ring
    have h_int_mul : -((w * (ε / 4) + B * (2 * Mψ) * (1 / 2))) ≤
        (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), Pdiff θ * (ψ θ - ψ φ) := by
      rw [← h_rhs_eval]
      exact mul_le_mul_of_nonneg_left h_int_bound (by positivity)
    have h_w_eps : w * (ε / 4) ≤ ε / 4 := by nlinarith
    have h_B_eps : B * (2 * Mψ) * (1 / 2) < ε / 4 := by
      have : B * (2 * Mψ) ≤ B * (2 * Mψ + 1) := by gcongr; linarith
      linarith
    linarith
  -- Compare `w * ψ φ` with `ψ φ`
  by_cases hψ_small : ψ φ ≤ ε / 2
  · by_cases hψ_nonpos : ψ φ ≤ 0
    · have : ψ φ ≤ w * ψ φ := by nlinarith
      linarith
    · push Not at hψ_nonpos
      have : 0 ≤ w * ψ φ := mul_nonneg hw0 hψ_nonpos.le
      linarith
  · push Not at hψ_small
    -- Since `ψ (±π/2) ≤ 0` and `ψ φ > ε / 2`, we must have `φ ∈ [-π/2 + δ, π/2 - δ]`
    have hφ_left : -π / 2 + δ ≤ φ := by
      by_contra hlt
      push Not at hlt
      have hdist : dist φ (-π / 2) < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hφ.1])]
        linarith
      have hdiff := hδ₁ φ hφ (-π / 2) ⟨le_rfl, h_le_pi⟩ hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith
    have hφ_right : φ ≤ π / 2 - δ := by
      by_contra hlt
      push Not at hlt
      have hdist : dist φ (π / 2) < δ₁ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hφ.2])]
        linarith
      have hdiff := hδ₁ φ hφ (π / 2) ⟨h_le_pi, le_rfl⟩ hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith
    -- Now bound `1 - w` using `poissonKernel_circleIntegral`
    let B : ℝ := (R ^ 2 - r ^ 2) / (2 * R * r * (1 - Real.cos δ))
    have h_one_sub_w : 1 - w ≤ B := by
      have h_circ := poissonKernel_circleIntegral hR (by rw [hz_norm]; exact hr.2)
      have h_split1 := intervalIntegral.integral_add_adjacent_intervals
        (hP1_cont.intervalIntegrable (μ := volume) (-π) (-π / 2))
        (hP1_cont.intervalIntegrable (μ := volume) (-π / 2) (π / 2))
      have h_split2 := intervalIntegral.integral_add_adjacent_intervals
        (hP1_cont.intervalIntegrable (μ := volume) (-π) (π / 2))
        (hP1_cont.intervalIntegrable (μ := volume) (π / 2) π)
      have h_int_eq : ∫ θ in (-π)..π, poissonKernel 0 z (R * Complex.exp (θ * I)) =
          (∫ θ in (-π)..(-π / 2), poissonKernel 0 z (R * Complex.exp (θ * I))) +
          (∫ θ in (-π / 2)..(π / 2), poissonKernel 0 z (R * Complex.exp (θ * I))) +
          (∫ θ in (π / 2)..π, poissonKernel 0 z (R * Complex.exp (θ * I))) := by linarith
      have h_left_le : ∫ θ in (-π)..(-π / 2), poissonKernel 0 z (R * Complex.exp (θ * I)) ≤
          ∫ _θ in (-π)..(-π / 2), B := by
        refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (hP1_cont.intervalIntegrable _ _) intervalIntegrable_const fun θ hθ => ?_
        refine poissonKernel_le_of_cos_le hr_pos hr.2 hδ_pos hδ_pi2 ?_
        rw [← Real.cos_abs (φ - θ)]
        have h_abs_eq : |φ - θ| = φ - θ := abs_of_nonneg (by linarith [hθ.2, hφ_left])
        rw [h_abs_eq]
        exact cos_le_cos_of_mem_Icc hδ_pos.le (by linarith [hθ.2, hφ_left]) (by linarith [hθ.1, hφ_right])
      have h_right_le : ∫ θ in (π / 2)..π, poissonKernel 0 z (R * Complex.exp (θ * I)) ≤
          ∫ _θ in (π / 2)..π, B := by
        refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (hP1_cont.intervalIntegrable _ _) intervalIntegrable_const fun θ hθ => ?_
        refine poissonKernel_le_of_cos_le hr_pos hr.2 hδ_pos hδ_pi2 ?_
        rw [← Real.cos_abs (φ - θ), abs_sub_comm]
        have h_abs_eq : |θ - φ| = θ - φ := abs_of_nonneg (by linarith [hθ.1, hφ_right])
        rw [h_abs_eq]
        exact cos_le_cos_of_mem_Icc hδ_pos.le (by linarith [hθ.1, hφ_right]) (by linarith [hθ.2, hφ_left])
      have h_p2_le : ∫ θ in (-π / 2)..(π / 2),
            poissonKernel 0 z (-starRingEnd ℂ (R * Complex.exp (θ * I))) ≤
          ∫ _θ in (-π / 2)..(π / 2), B := by
        refine intervalIntegral.integral_mono_on h_le_pi
          (hP2_cont.intervalIntegrable _ _) intervalIntegrable_const fun θ hθ => ?_
        have h_wc_eq : -starRingEnd ℂ ((R : ℂ) * Complex.exp (θ * I)) =
            (R : ℂ) * Complex.exp (((π - θ : ℝ) : ℂ) * I) := by
          have hexp : Complex.exp (((π - θ : ℝ) : ℂ) * I) = -Complex.exp (-(θ : ℂ) * I) := by
            push_cast
            rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, neg_div, one_div,
              ← Complex.exp_neg, neg_mul]
          rw [hexp, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          simp [Complex.conj_I]
        rw [h_wc_eq]
        refine poissonKernel_le_of_cos_le hr_pos hr.2 hδ_pos hδ_pi2 ?_
        rw [← Real.cos_abs (φ - (π - θ)), abs_sub_comm]
        have h_abs_eq : |π - θ - φ| = π - θ - φ := abs_of_nonneg (by linarith [hθ.2, hφ_right])
        rw [h_abs_eq]
        exact cos_le_cos_of_mem_Icc hδ_pos.le (by linarith [hθ.2, hφ_right]) (by linarith [hθ.1, hφ_left])
      have h_pdiff_eq : ∫ θ in (-π / 2)..(π / 2), Pdiff θ =
          (∫ θ in (-π / 2)..(π / 2), poissonKernel 0 z (R * Complex.exp (θ * I))) -
          (∫ θ in (-π / 2)..(π / 2), poissonKernel 0 z (-starRingEnd ℂ (R * Complex.exp (θ * I)))) :=
        intervalIntegral.integral_sub (hP1_cont.intervalIntegrable _ _) (hP2_cont.intervalIntegrable _ _)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h_left_le h_right_le h_p2_le
      have h_sum_2pi : 2 * π - ∫ θ in (-π / 2)..(π / 2), Pdiff θ ≤ 2 * π * B := by
        linarith
      have h_pi_ne : π ≠ 0 := Real.pi_ne_zero
      calc 1 - w = (1 / (2 * π)) * (2 * π - ∫ θ in (-π / 2)..(π / 2), Pdiff θ) := by
            simp only [w]; field_simp [h_pi_ne]
        _ ≤ (1 / (2 * π)) * (2 * π * B) := mul_le_mul_of_nonneg_left h_sum_2pi (by positivity)
        _ = B := by field_simp [h_pi_ne]
    have h_loss : (1 - w) * ψ φ ≤ ε / 2 := by
      have hψ_le_M : ψ φ ≤ Mψ := (le_abs_self _).trans (hMψ' φ hφ)
      have h1 : (1 - w) * ψ φ ≤ B * Mψ :=
        mul_le_mul h_one_sub_w hψ_le_M (by linarith) (by linarith [hw1])
      have h2 : B * Mψ ≤ B * (2 * Mψ + 1) := by
        have hB0 : 0 ≤ B := (show 0 ≤ 1 - w by linarith).trans h_one_sub_w
        nlinarith
      linarith
    linarith

/-- Half-disk Poisson-Jensen bound: if `F` is entire, `‖F (y * I)‖ ≤ C₁` for `y ∈ ℝ`,
`0 < C₁`, `0 < R`, and `F` has no zeros on the right semicircle `R * exp(θ * I)` (`θ ∈ [-π/2, π/2]`),
then for all `x ∈ (0, R)`, `‖F x‖ / C₁ ≤ Real.exp ((H_half R ψ x).re)`. -/
lemma half_disk_norm_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) {C₁ R : ℝ}
    (hC₁ : 0 < C₁) (hR : 0 < R)
    (hF_imag : ∀ y : ℝ, ‖F (y * I)‖ ≤ C₁)
    (hF_ne : ∀ θ ∈ Set.Icc (-π / 2) (π / 2), F (R * Complex.exp (θ * I)) ≠ 0)
    {x : ℝ} (hx0 : 0 < x) (hxR : x < R) :
    ‖F x‖ / C₁ ≤ Real.exp (
      (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2),
        ((R ^ 2 - x ^ 2) * (4 * x * R * Real.cos θ) /
          (‖R * Complex.exp (θ * I) - x‖ ^ 2 * ‖R * Complex.exp (θ * I) + x‖ ^ 2)) *
          Real.log (‖F (R * Complex.exp (θ * I))‖ / C₁)) := by
  let ψ : ℝ → ℝ := fun θ => Real.log (‖F (R * Complex.exp (θ * I))‖ / C₁)
  have hψ : ContinuousOn ψ (Set.Icc (-π / 2) (π / 2)) := by
    intro θ hθ
    refine ContinuousAt.continuousWithinAt ?_
    refine (Real.continuousAt_log (div_ne_zero (norm_ne_zero_iff.mpr (hF_ne θ hθ)) hC₁.ne')).comp
      (f := fun θ : ℝ => ‖F (R * Complex.exp (θ * I))‖ / C₁) ?_
    refine (ContinuousAt.norm (hF.continuous.continuousAt.comp ?_)).div_const C₁
    exact continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
      (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
  have hψ_neg : ψ (-π / 2) ≤ 0 := by
    simp only [ψ]
    refine Real.log_nonpos (div_nonneg (norm_nonneg _) hC₁.le) ((div_le_one hC₁).mpr ?_)
    have h_eq : (R : ℂ) * Complex.exp (((-π / 2 : ℝ) : ℂ) * I) = ((-R : ℝ) : ℂ) * I := by
      push_cast
      rw [neg_div, neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
      ring
    rw [h_eq]
    exact hF_imag (-R)
  have hψ_pos : ψ (π / 2) ≤ 0 := by
    simp only [ψ]
    refine Real.log_nonpos (div_nonneg (norm_nonneg _) hC₁.le) ((div_le_one hC₁).mpr ?_)
    have h_eq : (R : ℂ) * Complex.exp (((π / 2 : ℝ) : ℂ) * I) = (R : ℂ) * I := by
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
    rw [h_eq]
    exact hF_imag R
  rw [← halfDiskIntegral_re_real hR hx0 hxR hψ]
  let g_holo : ℂ → ℂ := fun z => F z * Complex.exp (-halfDiskIntegral R ψ z) / C₁
  have hg_norm_x : ‖g_holo x‖ = ‖F x‖ / C₁ * Real.exp (-(halfDiskIntegral R ψ x).re) := by
    simp only [g_holo, norm_div, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hC₁]
    ring
  suffices h_le_one : ∀ ε > 0, ‖g_holo x‖ ≤ Real.exp ε by
    have h_le : ‖g_holo x‖ ≤ 1 := by
      by_contra hlt
      push Not at hlt
      have h_log : 0 < Real.log ‖g_holo x‖ := Real.log_pos hlt
      have h_eps := h_le_one (Real.log ‖g_holo x‖ / 2) (by linarith)
      have := Real.log_le_log (by positivity) h_eps
      rw [Real.log_exp] at this
      linarith
    rw [hg_norm_x, Real.exp_neg] at h_le
    calc ‖F x‖ / C₁ = ‖F x‖ / C₁ * (Real.exp (halfDiskIntegral R ψ x).re)⁻¹ *
            Real.exp (halfDiskIntegral R ψ x).re := by
          field_simp
      _ ≤ 1 * Real.exp (halfDiskIntegral R ψ x).re :=
          mul_le_mul_of_nonneg_right h_le (Real.exp_pos _).le
      _ = Real.exp (halfDiskIntegral R ψ x).re := one_mul _
  intro ε hε
  obtain ⟨r₀, hr₀, hr₀_bound⟩ := halfDiskIntegral_re_lower_bound hR hψ hψ_neg hψ_pos (ε := ε / 2) (by linarith)
  -- Uniform continuity of `z ↦ ‖F z‖ / C₁` on `closedBall 0 R` gives `‖F (r * e^{iφ})‖ / C₁ ≤ exp(ψ φ + ε/2)`
  have h_norm_cont : Continuous (fun z : ℂ => ‖F z‖ / C₁) :=
    hF.continuous.norm.div_const C₁
  have h_uc_norm : UniformContinuousOn (fun z : ℂ => ‖F z‖ / C₁) (Metric.closedBall 0 R) :=
    (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous h_norm_cont.continuousOn
  have h_min_pos : ∃ m > 0, ∀ θ ∈ Set.Icc (-π / 2) (π / 2), m ≤ ‖F (R * Complex.exp (θ * I))‖ / C₁ := by
    have h_cont_arc : ContinuousOn (fun θ : ℝ => ‖F (R * Complex.exp (θ * I))‖ / C₁)
        (Set.Icc (-π / 2) (π / 2)) := by
      refine h_norm_cont.continuousOn.comp ?_ (fun _ _ => Set.mem_univ _)
      exact (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).continuousOn
    obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h_cont_arc
    refine ⟨‖F (R * Complex.exp (θ₀ * I))‖ / C₁, ?_, fun θ hθ => hmin hθ⟩
    exact div_pos (norm_pos_iff.mpr (hF_ne θ₀ hθ₀)) hC₁
  obtain ⟨m, hm_pos, hm⟩ := h_min_pos
  let η₁ := m * (Real.exp (ε / 2) - 1)
  have hη₁_pos : 0 < η₁ := mul_pos hm_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
  rw [Metric.uniformContinuousOn_iff] at h_uc_norm
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := h_uc_norm η₁ hη₁_pos
  let r := max (max r₀ x) (R - min (R - max r₀ x) δ₂ / 2)
  have h_lt_step : max r₀ x < R - min (R - max r₀ x) δ₂ / 2 := by
    have h1 : 0 < min (R - max r₀ x) δ₂ := lt_min (by linarith [max_lt hr₀.2 hxR]) hδ₂_pos
    have h2 : min (R - max r₀ x) δ₂ ≤ R - max r₀ x := min_le_left _ _
    linarith
  have hr_gt_r₀ : r₀ < r :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h_lt_step (le_max_right _ _))
  have hr_gt_x : x < r :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h_lt_step (le_max_right _ _))
  have hr_lt_R : r < R := by
    have h1 : max r₀ x < R := max_lt hr₀.2 hxR
    have h2 : R - min (R - max r₀ x) δ₂ / 2 < R := by
      have : 0 < min (R - max r₀ x) δ₂ / 2 := by positivity
      linarith
    exact max_lt h1 h2
  have hr_pos : 0 < r := hr₀.1.trans hr_gt_r₀
  have hR_sub_r : R - r < δ₂ := by
    have := le_max_right (max r₀ x) (R - min (R - max r₀ x) δ₂ / 2)
    have hmin_le : min (R - max r₀ x) δ₂ ≤ δ₂ := min_le_right _ _
    have hmin_pos : 0 < min (R - max r₀ x) δ₂ := lt_min (by linarith [max_lt hr₀.2 hxR]) hδ₂_pos
    linarith
  let U : Set ℂ := Metric.ball 0 r ∩ {z : ℂ | 0 < z.re}
  have hU_bdd : Bornology.IsBounded U := (Metric.isBounded_ball).subset Set.inter_subset_left
  have hg_diff : DifferentiableOn ℂ g_holo (Metric.ball 0 R) := by
    refine ((hF.differentiableOn.mul ((differentiableOn_halfDiskIntegral hR hψ).neg.cexp)).div_const _)
  have hcl_sub : closure U ⊆ Metric.ball 0 R := by
    refine (closure_mono Set.inter_subset_left).trans ?_
    rw [closure_ball 0 hr_pos.ne']
    exact Metric.closedBall_subset_ball hr_lt_R
  have hg_diffCl : DiffContOnCl ℂ g_holo U := by
    refine ⟨hg_diff.mono (Set.inter_subset_left.trans (Metric.ball_subset_ball hr_lt_R.le)), ?_⟩
    exact (hg_diff.continuousOn).mono hcl_sub
  have hx_mem_cl : (x : ℂ) ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro δ' hδ'
    let x' : ℝ := min (x + δ' / 2) ((x + r) / 2)
    have hx'_pos : 0 < x' := lt_min (by linarith) (by linarith)
    have hx_le_x' : x ≤ x' := le_min (by linarith) (by linarith)
    refine ⟨(x' : ℂ), ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx'_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
      exact hx'_pos
    · rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hx_le_x')]
      have hx'_le : x' ≤ x + δ' / 2 := min_le_left _ _
      linarith
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_diffCl (fun z hz => ?_) hx_mem_cl
  have hz_cl : z ∈ closure U := frontier_subset_closure hz
  have hz_ball : z ∈ Metric.closedBall 0 r := by
    have := closure_mono Set.inter_subset_left hz_cl
    rwa [closure_ball 0 hr_pos.ne'] at this
  have hz_re : 0 ≤ z.re := by
    have h_closed : IsClosed {w : ℂ | 0 ≤ w.re} := isClosed_le continuous_const Complex.continuous_re
    exact (h_closed.closure_subset_iff.mpr
      (fun _ hw => Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hw))))
      (closure_mono Set.inter_subset_right hz_cl)
  have hz_not_U : z ∉ U := fun hzu => by
    have h_open : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    rw [h_open.frontier_eq] at hz
    exact hz.2 hzu
  rw [Metric.mem_closedBall, dist_zero_right] at hz_ball
  by_cases hz_re0 : z.re = 0
  · -- On the imaginary axis `z = z.im * I`
    have hz_eq : z = (z.im : ℂ) * I := Complex.ext (by simp [hz_re0]) (by simp)
    rw [hz_eq]
    have h_re0 := halfDiskIntegral_re_imag_axis hR hψ (y := z.im) (by
      have := hz_ball
      rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at this
      exact lt_of_le_of_lt this hr_lt_R)
    simp only [g_holo, norm_div, norm_mul, Complex.norm_exp, Complex.neg_re, h_re0, neg_zero,
      Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC₁]
    exact ((div_le_one hC₁).mpr (hF_imag z.im)).trans (Real.one_le_exp hε.le)
  · -- On the right semicircle `‖z‖ = r`, `0 < z.re`
    have hz_re_pos : 0 < z.re := lt_of_le_of_ne hz_re (Ne.symm hz_re0)
    have hz_norm : ‖z‖ = r := by
      refine le_antisymm hz_ball ?_
      by_contra hlt
      push Not at hlt
      exact hz_not_U ⟨by simpa [Metric.mem_ball, dist_zero_right] using hlt, hz_re_pos⟩
    have hz_ne0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact hr_pos.ne')
    let φ : ℝ := z.arg
    have hφ_mem : φ ∈ Set.Icc (-π / 2) (π / 2) := by
      have h_ioc := Complex.arg_mem_Ioc z
      have h_cos : 0 ≤ Real.cos φ := by
        rw [Complex.cos_arg hz_ne0]
        exact div_nonneg hz_re (norm_nonneg z)
      constructor
      · by_contra hlt
        push Not at hlt
        have h_lt0 : Real.cos φ < 0 := by
          rw [← Real.cos_neg φ, ← Real.cos_pi_div_two]
          exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [h_ioc.1]⟩ (by linarith)
        linarith
      · by_contra hlt
        push Not at hlt
        have h_lt0 : Real.cos φ < 0 := by
          rw [← Real.cos_pi_div_two]
          exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], h_ioc.2⟩ hlt
        linarith
    have hz_polar : z = (r : ℂ) * Complex.exp (φ * I) := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hz_norm] at this
      exact this.symm
    have h_re_lb := hr₀_bound r ⟨hr_gt_r₀, hr_lt_R⟩ φ hφ_mem
    have h_dist_R : dist z ((R : ℂ) * Complex.exp (φ * I)) < δ₂ := by
      rw [hz_polar, dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr_lt_R)]
      linarith
    have h_norm_diff := hδ₂ z (Metric.mem_closedBall.mpr (by rw [dist_zero_right, hz_norm]; exact hr_lt_R.le))
      ((R : ℂ) * Complex.exp (φ * I)) (Metric.mem_closedBall.mpr (by
        rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          Complex.norm_exp_ofReal_mul_I, mul_one])) h_dist_R
    rw [Real.dist_eq] at h_norm_diff
    have h_ratio_le : ‖F z‖ / C₁ ≤ (‖F ((R : ℂ) * Complex.exp (φ * I))‖ / C₁) * Real.exp (ε / 2) := by
      have h1 : ‖F z‖ / C₁ ≤ ‖F ((R : ℂ) * Complex.exp (φ * I))‖ / C₁ + η₁ := by
        linarith [(abs_lt.mp h_norm_diff).2]
      have h2 : η₁ ≤ (‖F ((R : ℂ) * Complex.exp (φ * I))‖ / C₁) * (Real.exp (ε / 2) - 1) := by
        dsimp [η₁]
        exact mul_le_mul_of_nonneg_right (hm φ hφ_mem) (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
      linarith
    have h_exp_psi : ‖F ((R : ℂ) * Complex.exp (φ * I))‖ / C₁ = Real.exp (ψ φ) := by
      simp only [ψ]
      exact (Real.exp_log (div_pos (norm_pos_iff.mpr (hF_ne φ hφ_mem)) hC₁)).symm
    rw [h_exp_psi, ← Real.exp_add] at h_ratio_le
    simp only [g_holo, norm_div, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hC₁]
    rw [hz_polar] at h_ratio_le ⊢
    calc ‖F ((r : ℂ) * Complex.exp (φ * I))‖ *
          Real.exp (-(halfDiskIntegral R ψ ((r : ℂ) * Complex.exp (φ * I))).re) / C₁
      _ = (‖F ((r : ℂ) * Complex.exp (φ * I))‖ / C₁) *
          Real.exp (-(halfDiskIntegral R ψ ((r : ℂ) * Complex.exp (φ * I))).re) := by ring
      _ ≤ Real.exp (ψ φ + ε / 2) *
          Real.exp (-(halfDiskIntegral R ψ ((r : ℂ) * Complex.exp (φ * I))).re) :=
          mul_le_mul_of_nonneg_right h_ratio_le (Real.exp_pos _).le
      _ = Real.exp (ψ φ + ε / 2 - (halfDiskIntegral R ψ ((r : ℂ) * Complex.exp (φ * I))).re) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ε := Real.exp_le_exp.mpr (by linarith)

end HalfDiskPoisson

section LaplaceTransform

/-- Finite-interval Laplace transform `∫ u in 0..T, exp (z * (T - u)) * f u`. -/
noncomputable def laplaceT (f : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..T, Complex.exp (z * ((T - u : ℝ) : ℂ)) * (f u : ℂ)

lemma differentiable_laplaceT {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    Differentiable ℂ (laplaceT f T) := by
  intro z₀
  let F_int : ℂ → ℝ → ℂ := fun z u => Complex.exp (z * ((T - u : ℝ) : ℂ)) * (f u : ℂ)
  let F'_int : ℂ → ℝ → ℂ := fun z u =>
    ((T - u : ℝ) : ℂ) * Complex.exp (z * ((T - u : ℝ) : ℂ)) * (f u : ℂ)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_abs.comp_continuousOn hf)).bddAbove
  have hM' : ∀ u ∈ Set.Icc 0 T, |f u| ≤ M := fun u hu => hM ⟨u, hu, rfl⟩
  have h_deriv : HasDerivAt (laplaceT f T) (∫ u in (0 : ℝ)..T, F'_int z₀ u) z₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F_int) (F' := F'_int) (x₀ := z₀) (s := Metric.ball z₀ 1)
      (bound := fun _ => T * Real.exp ((‖z₀‖ + 1) * T) * max M 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Metric.ball_mem_nhds z₀ one_pos
    · filter_upwards [Metric.ball_mem_nhds z₀ one_pos] with z _
      rw [Set.uIoc_of_le hT]
      have h_cont : ContinuousOn (F_int z) (Set.Icc 0 T) := by
        refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.continuousOn.comp hf (fun _ _ => Set.mem_univ _))
        exact (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).continuousOn
      exact (h_cont.mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable.1.aestronglyMeasurable
    · have h_cont : ContinuousOn (F_int z₀) (Set.Icc 0 T) := by
        refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.continuousOn.comp hf (fun _ _ => Set.mem_univ _))
        exact (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).continuousOn
      exact (h_cont.mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
    · rw [Set.uIoc_of_le hT]
      have h_cont : ContinuousOn (F'_int z₀) (Set.Icc 0 T) := by
        refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_)
          (Complex.continuous_ofReal.continuousOn.comp hf (fun _ _ => Set.mem_univ _))
        · exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
        · exact (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).continuousOn
      exact (h_cont.mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable.1.aestronglyMeasurable
    · refine ae_of_all _ fun u hu z hz => ?_
      rw [Set.uIoc_of_le hT] at hu
      have hu_icc : u ∈ Set.Icc 0 T := ⟨hu.1.le, hu.2⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have := norm_sub_norm_le z z₀
        linarith
      have h_tu : 0 ≤ T - u := by linarith [hu_icc.2]
      have h_tu_le : T - u ≤ T := by linarith [hu_icc.1]
      have h_re_le : (z * ((T - u : ℝ) : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
        calc (z * ((T - u : ℝ) : ℂ)).re = z.re * (T - u) := by simp
          _ ≤ ‖z‖ * (T - u) := mul_le_mul_of_nonneg_right (Complex.re_le_norm z) h_tu
          _ ≤ (‖z₀‖ + 1) * T := mul_le_mul hz_norm h_tu_le h_tu (by positivity)
      simp only [F'_int, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        abs_of_nonneg h_tu]
      have h1 : Real.exp (z * ((T - u : ℝ) : ℂ)).re ≤ Real.exp ((‖z₀‖ + 1) * T) :=
        Real.exp_le_exp.mpr h_re_le
      have h2 : |f u| ≤ max M 0 := (hM' u hu_icc).trans (le_max_left _ _)
      exact mul_le_mul (mul_le_mul h_tu_le h1 (Real.exp_pos _).le hT) h2 (abs_nonneg _) (by positivity)
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun u _ z _ => ?_
      have h_mul : HasDerivAt (fun w : ℂ => w * ((T - u : ℝ) : ℂ)) ((T - u : ℝ) : ℂ) z := by
        simpa using (hasDerivAt_id z).mul_const ((T - u : ℝ) : ℂ)
      have h_exp : HasDerivAt (fun w : ℂ => Complex.exp (w * ((T - u : ℝ) : ℂ)))
          (Complex.exp (z * ((T - u : ℝ) : ℂ)) * ((T - u : ℝ) : ℂ)) z :=
        (Complex.hasDerivAt_exp _).comp z h_mul
      convert h_exp.mul_const (f u : ℂ) using 1
      ring
  exact h_deriv.differentiableAt

lemma norm_laplaceT_le_of_re_nonpos {f : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hM : ∀ u ∈ Set.Icc 0 T, |f u| ≤ M) {z : ℂ} (hz : z.re ≤ 0) :
    ‖laplaceT f T z‖ ≤ T * M := by
  unfold laplaceT
  have h_le : ‖∫ u in (0 : ℝ)..T, Complex.exp (z * ((T - u : ℝ) : ℂ)) * (f u : ℂ)‖ ≤
      M * |T - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [Set.uIoc_of_le hT] at hu
    have hu_icc : u ∈ Set.Icc 0 T := ⟨hu.1.le, hu.2⟩
    simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have h_re : (z * ((T - u : ℝ) : ℂ)).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hz (by linarith [hu_icc.2])
    calc Real.exp (z * ((T - u : ℝ) : ℂ)).re * |f u|
      _ ≤ 1 * M := mul_le_mul (Real.exp_le_one_iff.mpr h_re) (hM u hu_icc) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  rw [sub_zero, abs_of_nonneg hT, mul_comm] at h_le
  exact h_le

lemma norm_laplaceT_le_of_re_nonneg {f : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hM : ∀ u ∈ Set.Icc 0 T, |f u| ≤ M) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖laplaceT f T z‖ ≤ T * M * Real.exp (T * z.re) := by
  unfold laplaceT
  have h_le : ‖∫ u in (0 : ℝ)..T, Complex.exp (z * ((T - u : ℝ) : ℂ)) * (f u : ℂ)‖ ≤
      (M * Real.exp (T * z.re)) * |T - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [Set.uIoc_of_le hT] at hu
    have hu_icc : u ∈ Set.Icc 0 T := ⟨hu.1.le, hu.2⟩
    simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have h_re : (z * ((T - u : ℝ) : ℂ)).re ≤ T * z.re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith [hu_icc.1]
    calc Real.exp (z * ((T - u : ℝ) : ℂ)).re * |f u|
      _ ≤ Real.exp (T * z.re) * M :=
          mul_le_mul (Real.exp_le_exp.mpr h_re) (hM u hu_icc) (abs_nonneg _) (Real.exp_pos _).le
      _ = M * Real.exp (T * z.re) := mul_comm _ _
  rw [sub_zero, abs_of_nonneg hT] at h_le
  linarith [h_le]

lemma norm_laplaceT_mul_le {f g : ℝ → ℝ} {T Mf Mg : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (hMf : ∀ u ∈ Set.Icc 0 T, |f u| ≤ Mf) (hMg : ∀ v ∈ Set.Icc 0 T, |g v| ≤ Mg)
    (hMf0 : 0 ≤ Mf) (hMg0 : 0 ≤ Mg)
    (hconv : ∀ t ∈ Set.Icc 0 T, conv f g t = 0)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖laplaceT f T z * laplaceT g T z‖ ≤ T ^ 2 * Mf * Mg * Real.exp (T * z.re) := by
  let Φ : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (z * ((2 * T - p.1 - p.2 : ℝ) : ℂ)) * ((f p.1 * g p.2 : ℝ) : ℂ)
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T ×ˢ Set.Icc 0 T) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_fst).sub continuous_snd)))).continuousOn
    · exact Complex.continuous_ofReal.continuousOn.comp
        ((hf.comp (continuousOn_fst (s := Set.Icc 0 T ×ˢ Set.Icc 0 T))
            (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T) => hp.1)).mul
          (hg.comp (continuousOn_snd (s := Set.Icc 0 T ×ˢ Set.Icc 0 T))
            (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T) => hp.2)))
        (fun _ _ => Set.mem_univ _)
  have hΦ_int : IntegrableOn Φ (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) :=
    (hΦ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have h_prod_eq : laplaceT f T z * laplaceT g T z = ∫ p in Set.Ioc 0 T ×ˢ Set.Ioc 0 T, Φ p := by
    unfold laplaceT
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    have h_fub : ∫ p in Set.Ioc 0 T ×ˢ Set.Ioc 0 T, Φ p =
        ∫ u in Set.Ioc 0 T, ∫ v in Set.Ioc 0 T, Φ (u, v) := by
      rw [MeasureTheory.Measure.volume_eq_prod]
      exact MeasureTheory.setIntegral_prod Φ hΦ_int
    rw [h_fub]
    have h_inner : (∫ u in Set.Ioc 0 T,
        Complex.exp (z * ((T - u : ℝ) : ℂ)) * (f u : ℂ)) *
        ∫ v in Set.Ioc 0 T, Complex.exp (z * ((T - v : ℝ) : ℂ)) * (g v : ℂ) =
        ∫ u in Set.Ioc 0 T,
          (Complex.exp (z * ((T - u : ℝ) : ℂ)) * (f u : ℂ)) *
            ∫ v in Set.Ioc 0 T, Complex.exp (z * ((T - v : ℝ) : ℂ)) * (g v : ℂ) :=
      (MeasureTheory.integral_mul_const _ _).symm
    rw [h_inner]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
    simp only [Φ, Complex.ofReal_mul]
    have hexp : Complex.exp (z * ((T - u : ℝ) : ℂ)) * Complex.exp (z * ((T - v : ℝ) : ℂ)) =
        Complex.exp (z * ((2 * T - u - v : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hexp]
    ring
  rw [h_prod_eq]
  let S₁ : Set (ℝ × ℝ) := { p ∈ Set.Ioc 0 T ×ˢ Set.Ioc 0 T | p.1 + p.2 ≤ T }
  let S₂ : Set (ℝ × ℝ) := { p ∈ Set.Ioc 0 T ×ˢ Set.Ioc 0 T | T < p.1 + p.2 }
  have hS₁_meas : MeasurableSet S₁ :=
    (measurableSet_Ioc.prod measurableSet_Ioc).inter (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
  have hS₂_meas : MeasurableSet S₂ :=
    (measurableSet_Ioc.prod measurableSet_Ioc).inter (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
  have h_disj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun p hp1 hp2 => not_lt.mpr hp1.2 hp2.2
  have h_union : S₁ ∪ S₂ = Set.Ioc 0 T ×ˢ Set.Ioc 0 T := by
    ext p
    simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hle : p.1 + p.2 ≤ T
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, lt_of_not_ge hle⟩
  rw [← h_union, MeasureTheory.setIntegral_union h_disj hS₂_meas
    (hΦ_int.mono_set (fun p hp => hp.1)) (hΦ_int.mono_set (fun p hp => hp.1))]
  have hS₁_zero : ∫ p in S₁, Φ p = 0 := by
    let Ψ : ℝ → ℝ → ℂ := fun u t =>
      if u ∈ Set.Ioc 0 T ∧ t ∈ Set.Ioc 0 T ∧ u < t then
        Complex.exp (z * ((2 * T - t : ℝ) : ℂ)) * ((f u * g (t - u) : ℝ) : ℂ)
      else 0
    let T_tri : Set (ℝ × ℝ) := { p ∈ Set.Ioc 0 T ×ˢ Set.Ioc 0 T | p.1 < p.2 }
    have hT_tri_meas : MeasurableSet T_tri :=
      (measurableSet_Ioc.prod measurableSet_Ioc).inter (measurableSet_lt measurable_fst measurable_snd)
    have h_eq : Function.uncurry Ψ =
        Set.indicator T_tri (fun p =>
          Complex.exp (z * ((2 * T - p.2 : ℝ) : ℂ)) * ((f p.1 * g (p.2 - p.1) : ℝ) : ℂ)) := by
      ext ⟨u, t⟩
      simp only [Function.uncurry_apply_pair, Ψ]
      by_cases h1 : (u, t) ∈ T_tri
      · have h2 : u ∈ Set.Ioc 0 T ∧ t ∈ Set.Ioc 0 T ∧ u < t := by
          simp only [T_tri, Set.mem_ofPred_eq, Set.mem_prod] at h1
          exact ⟨h1.1.1, h1.1.2, h1.2⟩
        simp [h1, h2]
      · have h2 : ¬(u ∈ Set.Ioc 0 T ∧ t ∈ Set.Ioc 0 T ∧ u < t) := by
          intro h
          exact h1 ⟨⟨h.1, h.2.1⟩, h.2.2⟩
        simp only [Set.indicator_of_notMem h1, h2, ↓reduceIte]
    have hΨ_int : Integrable (Function.uncurry Ψ) (volume.prod volume) := by
      let K_tri : Set (ℝ × ℝ) := { p ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T | p.1 ≤ p.2 }
      have hK_compact : IsCompact K_tri :=
        (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
          ((isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst continuous_snd))
          (fun _ hp => hp.1)
      have h_cont : ContinuousOn (fun p : ℝ × ℝ =>
          Complex.exp (z * ((2 * T - p.2 : ℝ) : ℂ)) * ((f p.1 * g (p.2 - p.1) : ℝ) : ℂ)) K_tri := by
        refine ContinuousOn.mul ?_ ?_
        · exact (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)))).continuousOn
        · refine Complex.continuous_ofReal.continuousOn.comp ?_ (fun _ _ => Set.mem_univ _)
          refine (hf.comp (continuousOn_fst (s := K_tri))
              (fun (p : ℝ × ℝ) (hp : p ∈ K_tri) => hp.1.1)).mul
            (hg.comp (continuousOn_snd.sub continuousOn_fst) fun (p : ℝ × ℝ) hp => ?_)
          have hp1 : p ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T := hp.1
          have hp2 : p.1 ≤ p.2 := hp.2
          exact ⟨by linarith [hp2], by linarith [hp1.1.1, hp1.2.2]⟩
      have h_sub : T_tri ⊆ K_tri := fun p hp =>
        ⟨⟨Set.Ioc_subset_Icc_self hp.1.1, Set.Ioc_subset_Icc_self hp.1.2⟩, hp.2.le⟩
      have h_int_on : IntegrableOn (fun p : ℝ × ℝ =>
          Complex.exp (z * ((2 * T - p.2 : ℝ) : ℂ)) * ((f p.1 * g (p.2 - p.1) : ℝ) : ℂ))
          T_tri (volume.prod volume) :=
        (h_cont.integrableOn_compact hK_compact).mono_set h_sub
      rw [h_eq, MeasureTheory.integrable_indicator_iff hT_tri_meas]
      exact h_int_on
    have h_fub1 : ∫ p in S₁, Φ p = ∫ u : ℝ, ∫ t : ℝ, Ψ u t := by
      have h_ind_eq : ∫ p in S₁, Φ p = ∫ p : ℝ × ℝ, S₁.indicator Φ p := by
        rw [← MeasureTheory.integral_indicator hS₁_meas]
      rw [h_ind_eq]
      have h_ind_int : Integrable (S₁.indicator Φ) (volume.prod volume) := by
        rw [MeasureTheory.integrable_indicator_iff hS₁_meas]
        exact hΦ_int.mono_set (fun _ hp => hp.1)
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod _ h_ind_int]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      by_cases hu : u ∈ Set.Ioc 0 T
      · have h_sub_eq := MeasureTheory.integral_sub_right_eq_self
          (μ := volume) (fun v => S₁.indicator Φ (u, v)) u
        rw [← h_sub_eq]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only [Set.indicator, S₁, Set.mem_ofPred_eq, Set.mem_prod, Ψ]
        split_ifs with h1 h2 h3
        · simp only [Φ]
          have h_exp : (2 * T - u - (t - u) : ℝ) = 2 * T - t := by ring
          rw [h_exp]
        · exfalso; apply h2
          exact ⟨hu, ⟨by linarith [h1.1.2.1, hu.1], by linarith [h1.2]⟩, by linarith [h1.1.2.1]⟩
        · exfalso; apply h1
          exact ⟨⟨hu, ⟨by linarith [h3.2.2], by linarith [h3.2.1.2, hu.1]⟩⟩, by linarith [h3.2.1.2]⟩
        · rfl
      · have h_l : (fun v => S₁.indicator Φ (u, v)) = 0 := by
          ext v
          simp only [Set.indicator, S₁, Set.mem_ofPred_eq, Set.mem_prod, Pi.zero_apply]
          split_ifs with h1
          · exact absurd h1.1.1 hu
          · rfl
        have h_r : (fun t => Ψ u t) = 0 := by
          ext t
          simp only [Ψ, Pi.zero_apply]
          split_ifs with h1
          · exact absurd h1.1 hu
          · rfl
        simp [h_l, h_r]
    rw [h_fub1, MeasureTheory.integral_integral_swap hΨ_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
    dsimp only
    simp only [Pi.zero_apply]
    by_cases ht : t ∈ Set.Ioc 0 T
    · have h_inner : ∫ u : ℝ, Ψ u t =
          Complex.exp (z * ((2 * T - t : ℝ) : ℂ)) * ((conv f g t : ℝ) : ℂ) := by
        have h_ae_u : (fun u : ℝ => Ψ u t) =ᶠ[ae volume]
            Set.indicator (Set.Ioc 0 t) (fun u =>
              Complex.exp (z * ((2 * T - t : ℝ) : ℂ)) * ((f u * g (t - u) : ℝ) : ℂ)) := by
          have h_ne : ∀ᵐ u ∂volume, u ≠ t := ae_iff.mpr (by simp)
          filter_upwards [h_ne] with u hu_ne
          simp only [Ψ]
          by_cases h1 : u ∈ Set.Ioc 0 t
          · have hu_lt : u < t := lt_of_le_of_ne h1.2 hu_ne
            have h2 : u ∈ Set.Ioc 0 T ∧ t ∈ Set.Ioc 0 T ∧ u < t :=
              ⟨⟨h1.1, h1.2.trans ht.2⟩, ht, hu_lt⟩
            simp [h2, h1]
          · have h2 : ¬(u ∈ Set.Ioc 0 T ∧ t ∈ Set.Ioc 0 T ∧ u < t) := fun h => h1 ⟨h.1.1, h.2.2.le⟩
            simp only [Set.indicator_of_notMem h1, h2, ↓reduceIte]
        rw [integral_congr_ae h_ae_u, MeasureTheory.integral_indicator measurableSet_Ioc,
          MeasureTheory.integral_const_mul]
        congr 1
        unfold conv
        rw [intervalIntegral.integral_of_le ht.1.le]
        have h_fg_cont : ContinuousOn (fun u : ℝ => f u * g (t - u)) (Set.Icc 0 t) := by
          refine (hf.mono (Set.Icc_subset_Icc_right ht.2)).mul ?_
          refine hg.comp (continuous_const.sub continuous_id).continuousOn fun u hu => ?_
          exact ⟨by linarith [hu.2], by linarith [hu.1, ht.2]⟩
        have h_fg_int : Integrable (fun u : ℝ => f u * g (t - u)) (volume.restrict (Set.Ioc 0 t)) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp
            ((h_fg_cont.mono (by rw [Set.uIcc_of_le ht.1.le])).intervalIntegrable)
        have h_comm := Complex.ofRealCLM.integral_comp_comm h_fg_int
        simp only [Complex.ofRealCLM_apply] at h_comm
        exact h_comm
      rw [h_inner, hconv t (Set.Ioc_subset_Icc_self ht), Complex.ofReal_zero, mul_zero]
    · have h_zero : (fun u => Ψ u t) = 0 := by
        ext u
        simp only [Ψ, Pi.zero_apply]
        split_ifs with h1
        · exact absurd h1.2.1 ht
        · rfl
      simp [h_zero]
  have hS₂_le : ‖∫ p in S₂, Φ p‖ ≤ T ^ 2 * Mf * Mg * Real.exp (T * z.re) := by
    have h_bound : ∀ p ∈ S₂, ‖Φ p‖ ≤ Mf * Mg * Real.exp (T * z.re) := by
      intro p hp
      have hp1 : p.1 ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self hp.1.1
      have hp2 : p.2 ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self hp.1.2
      simp only [Φ, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have h_re : (z * ((2 * T - p.1 - p.2 : ℝ) : ℂ)).re ≤ T * z.re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        have := mul_le_mul_of_nonneg_left (show 2 * T - p.1 - p.2 ≤ T by linarith [hp.2]) hz
        linarith
      calc Real.exp (z * ((2 * T - p.1 - p.2 : ℝ) : ℂ)).re * (|f p.1| * |g p.2|)
        _ ≤ Real.exp (T * z.re) * (Mf * Mg) :=
            mul_le_mul (Real.exp_le_exp.mpr h_re)
              (mul_le_mul (hMf p.1 hp1) (hMg p.2 hp2) (abs_nonneg _) hMf0)
              (by positivity) (Real.exp_pos _).le
        _ = Mf * Mg * Real.exp (T * z.re) := by ring
    have h_meas_le : (volume S₂).toReal ≤ T ^ 2 := by
      have h_sub : S₂ ⊆ Set.Ioc 0 T ×ˢ Set.Ioc 0 T := fun _ hp => hp.1
      have h_prod_vol : volume (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) = ENNReal.ofReal T * ENNReal.ofReal T := by
        rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
          Real.volume_Ioc, sub_zero]
      calc (volume S₂).toReal ≤ (volume (Set.Ioc 0 T ×ˢ Set.Ioc 0 T)).toReal :=
            ENNReal.toReal_mono (by rw [h_prod_vol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
              (measure_mono h_sub)
        _ = T ^ 2 := by
            rw [h_prod_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hT, sq]
    have hS₂_fin : volume S₂ < ⊤ := by
      have h_sub : S₂ ⊆ Set.Ioc 0 T ×ˢ Set.Ioc 0 T := fun _ hp => hp.1
      refine lt_of_le_of_lt (measure_mono h_sub) ?_
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) (by simp)
    calc ‖∫ p in S₂, Φ p‖ ≤ (Mf * Mg * Real.exp (T * z.re)) * volume.real S₂ :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const hS₂_fin h_bound
      _ = (volume S₂).toReal * (Mf * Mg * Real.exp (T * z.re)) := by
          rw [MeasureTheory.measureReal_def]; ring
      _ ≤ T ^ 2 * (Mf * Mg * Real.exp (T * z.re)) :=
          mul_le_mul_of_nonneg_right h_meas_le (by positivity)
      _ = T ^ 2 * Mf * Mg * Real.exp (T * z.re) := by ring
  rw [hS₁_zero, zero_add]
  exact hS₂_le

end LaplaceTransform

section Titchmarsh

private lemma integral_cos_half_pi :
    ∫ θ in (-π / 2)..(π / 2), Real.cos θ = 2 := by
  rw [integral_cos, Real.sin_pi_div_two, neg_div, Real.sin_neg, Real.sin_pi_div_two]
  ring

private lemma integral_cos_sq_half_pi :
    ∫ θ in (-π / 2)..(π / 2), Real.cos θ ^ 2 = π / 2 := by
  have h_eq : (fun θ : ℝ => Real.cos θ ^ 2) = fun θ => 1 / 2 + Real.cos (2 * θ) / 2 := by
    ext θ
    rw [Real.cos_sq]
  rw [h_eq, intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous fun θ : ℝ => Real.cos (2 * θ) / 2).intervalIntegrable _ _)]
  have h_cos2 : ∫ θ in (-π / 2)..(π / 2), Real.cos (2 * θ) / 2 = 0 := by
    rw [intervalIntegral.integral_div]
    have h := intervalIntegral.integral_comp_mul_left (fun u => Real.cos u) (two_ne_zero : (2 : ℝ) ≠ 0)
      (a := -π / 2) (b := π / 2)
    simp only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), integral_cos,
      Real.sin_pi, Real.sin_neg] at h
    rw [h]
    norm_num
  rw [h_cos2, add_zero, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma vanish_on_third_of_laplaceT_bound {f : ℝ → ℝ} {T M C₁ : ℝ}
    (hT : 0 < T) (hf : ContinuousOn f (Set.Icc 0 T))
    (hM : ∀ u ∈ Set.Icc 0 T, |f u| ≤ M)
    (h_bound : ∀ x : ℝ, 0 ≤ x → ‖laplaceT f T x‖ ≤ C₁ * Real.exp ((2 * T / 3) * x)) :
    ∀ s ∈ Set.Icc 0 (T / 3), f s = 0 := by
  have h_mom : ∀ n : ℕ, |∫ v in (0 : ℝ)..(T / 3), Real.exp ((n : ℝ) * v) * f (T / 3 - v)| ≤
      C₁ + (2 * T / 3) * M := by
    intro n
    have h_split := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := T / 3) (c := T)
      (μ := volume) (f := fun u : ℝ =>
        Complex.exp (((n : ℝ) : ℂ) * ((T / 3 - u : ℝ) : ℂ)) * (f u : ℂ))
      ?left_int ?right_int
    · -- `laplaceT f T n * exp(-2T/3 * n) = ∫_0^T exp(n*(T/3 - u)) f(u) du`
      have h_lap_eq : laplaceT f T (n : ℂ) * Complex.exp (-(((2 * T / 3 : ℝ) : ℂ) * (n : ℂ))) =
          ∫ u in (0 : ℝ)..T, Complex.exp (((n : ℝ) : ℂ) * ((T / 3 - u : ℝ) : ℂ)) * (f u : ℂ) := by
        unfold laplaceT
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun u _ => ?_
        have hexp : Complex.exp ((n : ℂ) * ((T - u : ℝ) : ℂ)) *
            Complex.exp (-(((2 * T / 3 : ℝ) : ℂ) * (n : ℂ))) =
            Complex.exp (((n : ℝ) : ℂ) * ((T / 3 - u : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [← hexp]
        ring
      have h_norm_lap : ‖laplaceT f T (n : ℂ) * Complex.exp (-(((2 * T / 3 : ℝ) : ℂ) * (n : ℂ)))‖ ≤ C₁ := by
        rw [norm_mul, Complex.norm_exp]
        have h_re : (-(((2 * T / 3 : ℝ) : ℂ) * (n : ℂ))).re = -((2 * T / 3) * (n : ℝ)) := by
          simp
        rw [h_re, Real.exp_neg]
        have hn := h_bound n (Nat.cast_nonneg n)
        calc ‖laplaceT f T (n : ℂ)‖ * (Real.exp ((2 * T / 3) * (n : ℝ)))⁻¹
          _ ≤ (C₁ * Real.exp ((2 * T / 3) * (n : ℝ))) * (Real.exp ((2 * T / 3) * (n : ℝ)))⁻¹ :=
              mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr (Real.exp_pos _).le)
          _ = C₁ := by field_simp [(Real.exp_pos _).ne']
      have h_tail_le : ‖∫ u in (T / 3)..T,
          Complex.exp (((n : ℝ) : ℂ) * ((T / 3 - u : ℝ) : ℂ)) * (f u : ℂ)‖ ≤ (2 * T / 3) * M := by
        have h_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := T / 3) (b := T)
          (C := M) (f := fun u : ℝ =>
            Complex.exp (((n : ℝ) : ℂ) * ((T / 3 - u : ℝ) : ℂ)) * (f u : ℂ)) fun u hu => ?_
        · rw [show |T - T / 3| = 2 * T / 3 by rw [abs_of_nonneg (by linarith)]; ring] at h_le
          linarith
        · rw [Set.uIoc_of_le (by linarith)] at hu
          simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
          have h_re : (((n : ℝ) : ℂ) * ((T / 3 - u : ℝ) : ℂ)).re ≤ 0 := by
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
            exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith [hu.1])
          calc Real.exp (((n : ℝ) : ℂ) * ((T / 3 - u : ℝ) : ℂ)).re * |f u|
            _ ≤ 1 * M := mul_le_mul (Real.exp_le_one_iff.mpr h_re)
                (hM u ⟨by linarith [hu.1], hu.2⟩) (abs_nonneg _) zero_le_one
            _ = M := one_mul M
      have h_head_eq : ∫ u in (0 : ℝ)..(T / 3),
          Complex.exp (((n : ℝ) : ℂ) * ((T / 3 - u : ℝ) : ℂ)) * (f u : ℂ) =
          ((∫ v in (0 : ℝ)..(T / 3), Real.exp ((n : ℝ) * v) * f (T / 3 - v) : ℝ) : ℂ) := by
        have h_sub := intervalIntegral.integral_comp_sub_left
          (fun v : ℝ => Real.exp ((n : ℝ) * v) * f (T / 3 - v)) (T / 3) (a := 0) (b := T / 3)
        simp only [sub_zero, sub_self] at h_sub
        rw [← h_sub]
        have h_cont_r : ContinuousOn (fun u : ℝ => Real.exp ((n : ℝ) * (T / 3 - u)) * f u)
            (Set.Icc 0 (T / 3)) := by
          refine ((Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).continuousOn).mul
            (hf.mono (Set.Icc_subset_Icc_right (by linarith)))
        have h_int_r : Integrable (fun u : ℝ => Real.exp ((n : ℝ) * (T / 3 - u)) * f u)
            (volume.restrict (Set.Ioc 0 (T / 3))) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
            ((h_cont_r.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable)
        have h_comm := Complex.ofRealCLM.integral_comp_comm h_int_r
        simp only [Complex.ofRealCLM_apply] at h_comm
        rw [intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith)]
        have h_eq_integrand : ∫ u in Set.Ioc 0 (T / 3),
            Complex.exp (((n : ℝ) : ℂ) * ((T / 3 - u : ℝ) : ℂ)) * (f u : ℂ) =
            ∫ u in Set.Ioc 0 (T / 3), ((Real.exp ((n : ℝ) * (T / 3 - u)) * f u : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
          push_cast
          rfl
        rw [h_eq_integrand, h_comm]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
        rw [sub_sub_cancel]
      rw [← h_lap_eq] at h_split
      have h_head_norm : ‖∫ u in (0 : ℝ)..(T / 3),
          Complex.exp (((n : ℝ) : ℂ) * ((T / 3 - u : ℝ) : ℂ)) * (f u : ℂ)‖ ≤
          C₁ + (2 * T / 3) * M := by
        have h_eq : ∫ u in (0 : ℝ)..(T / 3),
            Complex.exp (((n : ℝ) : ℂ) * ((T / 3 - u : ℝ) : ℂ)) * (f u : ℂ) =
            laplaceT f T (n : ℂ) * Complex.exp (-(((2 * T / 3 : ℝ) : ℂ) * (n : ℂ))) -
            ∫ u in (T / 3)..T,
              Complex.exp (((n : ℝ) : ℂ) * ((T / 3 - u : ℝ) : ℂ)) * (f u : ℂ) :=
          eq_sub_of_add_eq h_split
        rw [h_eq]
        exact (norm_sub_le _ _).trans (add_le_add h_norm_lap h_tail_le)
      rw [h_head_eq, Complex.norm_real, Real.norm_eq_abs] at h_head_norm
      exact h_head_norm
    case left_int =>
      have h_cont : ContinuousOn (fun u : ℝ =>
          Complex.exp (((n : ℝ) : ℂ) * ((T / 3 - u : ℝ) : ℂ)) * (f u : ℂ)) (Set.Icc 0 (T / 3)) := by
        refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.continuousOn.comp
          (hf.mono (Set.Icc_subset_Icc_right (by linarith))) (fun _ _ => Set.mem_univ _))
        exact (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).continuousOn
      exact (h_cont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
    case right_int =>
      have h_cont : ContinuousOn (fun u : ℝ =>
          Complex.exp (((n : ℝ) : ℂ) * ((T / 3 - u : ℝ) : ℂ)) * (f u : ℂ)) (Set.Icc (T / 3) T) := by
        refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.continuousOn.comp
          (hf.mono (Set.Icc_subset_Icc_left (by linarith))) (fun _ _ => Set.mem_univ _))
        exact (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).continuousOn
      exact (h_cont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hh_cont : ContinuousOn (fun v : ℝ => f (T / 3 - v)) (Set.Icc 0 (T / 3)) := by
    refine hf.comp (continuous_const.sub continuous_id).continuousOn fun v hv => ?_
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have h_vanish := eq_zero_of_exp_integral_bounded (A := T / 3) (by linarith) hh_cont ⟨_, h_mom⟩
  intro s hs
  have h_v := h_vanish (T / 3 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa using h_v

private lemma exists_radius_avoiding_zeros {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (hF_ne : F ≠ 0) (hG_ne : G ≠ 0) (n : ℕ) :
    ∃ R ∈ Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2),
      (∀ θ : ℝ, F (R * Complex.exp (θ * I)) ≠ 0) ∧
      (∀ θ : ℝ, G (R * Complex.exp (θ * I)) ≠ 0) := by
  have h_fin_zeros : ∀ {H : ℂ → ℂ}, Differentiable ℂ H → H ≠ 0 →
      ({z ∈ Metric.closedBall (0 : ℂ) ((n : ℝ) + 2) | H z = 0}).Finite := by
    intro H hH hH_ne
    by_contra h_inf
    have h_comp : IsCompact (Metric.closedBall (0 : ℂ) ((n : ℝ) + 2)) := isCompact_closedBall _ _
    obtain ⟨z₀, _, hz₀_acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h_inf h_comp (fun _ hz => hz.1)
    have h_freq : ∃ᶠ z in 𝓝[≠] z₀, H z = 0 :=
      (accPt_iff_frequently_nhdsNE.mp hz₀_acc).mono fun _ hz => hz.2
    have h_eq0 : Set.EqOn H 0 Set.univ :=
      (hH.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ z₀) h_freq
    exact hH_ne (funext fun z => h_eq0 (Set.mem_univ z))
  have h_fin_F := h_fin_zeros hF hF_ne
  have h_fin_G := h_fin_zeros hG hG_ne
  let bad : Set ℝ := norm '' ({z ∈ Metric.closedBall (0 : ℂ) ((n : ℝ) + 2) | F z = 0} ∪
    {z ∈ Metric.closedBall (0 : ℂ) ((n : ℝ) + 2) | G z = 0})
  have h_bad_fin : bad.Finite := (h_fin_F.union h_fin_G).image norm
  have h_icc_inf : (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2)).Infinite := Set.Icc_infinite (by linarith)
  obtain ⟨R, hR_mem, hR_not⟩ := (h_icc_inf.sdiff h_bad_fin).nonempty
  refine ⟨R, hR_mem, fun θ h0 => hR_not ?_, fun θ h0 => hR_not ?_⟩
  · refine ⟨(R : ℂ) * Complex.exp (θ * I), Or.inl ⟨?_, h0⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [hR_mem.1]), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hR_mem.2
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hR_mem.1]),
        Complex.norm_exp_ofReal_mul_I, mul_one]
  · refine ⟨(R : ℂ) * Complex.exp (θ * I), Or.inr ⟨?_, h0⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [hR_mem.1]), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hR_mem.2
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hR_mem.1]),
        Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma laplaceT_bound_of_freq {F : ℂ → ℂ} {T C₁ : ℝ} {R : ℕ → ℝ}
    (hT : 0 < T) (hC₁ : 0 < C₁) (hF_diff : Differentiable ℂ F)
    (hF_imag : ∀ y : ℝ, ‖F (y * I)‖ ≤ C₁)
    (hF_right : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ C₁ * Real.exp (T * z.re))
    (hR_mem : ∀ n : ℕ, R n ∈ Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2))
    (hR_F : ∀ n : ℕ, ∀ θ : ℝ, F ((R n : ℂ) * Complex.exp (θ * I)) ≠ 0)
    (hF_freq : ∃ᶠ n in atTop,
      ((1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2),
        Real.cos θ * Real.log (‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁)) / R n ≤
        7 * T / 48) :
    ∀ x : ℝ, 0 ≤ x → ‖F x‖ ≤ C₁ * Real.exp ((2 * T / 3) * x) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simpa using hF_imag 0
  have h_ev_R : ∀ᶠ n in atTop, 400 * x < R n := by
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_gt (400 * x)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := (hR_mem n).1
    have h2 : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  obtain ⟨n, hn_big, hn_le⟩ := (hF_freq.and_eventually h_ev_R).exists
  have hRn_pos : 0 < R n := by linarith [(hR_mem n).1]
  have hxR : x < R n := by linarith [hn_big]
  have h_hd := half_disk_norm_bound hF_diff hC₁ hRn_pos hF_imag (fun θ _ => hR_F n θ) hx0 hxR
  let u : ℝ → ℝ := fun θ => Real.log (‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁)
  let D : ℝ → ℝ := fun θ => T * R n * Real.cos θ - u θ
  let K₀ : ℝ → ℝ := fun θ =>
    ((R n) ^ 2 - x ^ 2) * (4 * x * R n) /
      (‖(R n : ℂ) * Complex.exp (θ * I) - x‖ ^ 2 * ‖(R n : ℂ) * Complex.exp (θ * I) + x‖ ^ 2)
  have h_le_pi : (-π / 2 : ℝ) ≤ π / 2 := by linarith [Real.pi_pos]
  have hu_cont : Continuous u := by
    refine Continuous.log (Continuous.div_const (hF_diff.continuous.comp ?_).norm C₁) fun θ => ?_
    · exact continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))
    · exact div_ne_zero (norm_ne_zero_iff.mpr (hR_F n θ)) hC₁.ne'
  have hD_nonneg : ∀ θ ∈ Set.Icc (-π / 2) (π / 2), 0 ≤ D θ := by
    intro θ hθ
    simp only [D, u, sub_nonneg]
    have h_cos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
    have hw_re : 0 ≤ ((R n : ℂ) * Complex.exp (θ * I)).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
      exact mul_nonneg hRn_pos.le h_cos0
    have h_ub := hF_right _ hw_re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at h_ub
    have h_div : ‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁ ≤ Real.exp (T * (R n * Real.cos θ)) := by
      rw [div_le_iff₀ hC₁]
      linarith
    have h_log := Real.log_le_log (div_pos (norm_pos_iff.mpr (hR_F n θ)) hC₁) h_div
    rw [Real.log_exp] at h_log
    linarith
  have hK₀_cont : Continuous K₀ := by
    have h_w : Continuous (fun θ : ℝ => (R n : ℂ) * Complex.exp (θ * I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    refine Continuous.div continuous_const
      (((h_w.sub continuous_const).norm.pow 2).mul ((h_w.add continuous_const).norm.pow 2)) fun θ => ?_
    refine mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_)))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_))
    · intro heq
      have := congr_arg norm heq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRn_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hx0] at this
      linarith
    · intro heq
      have := congr_arg norm (eq_neg_of_add_eq_zero_left heq)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRn_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hx0] at this
      linarith
  let c_hi : ℝ := 1 + 20 * x / R n
  let c_lo : ℝ := 1 - 20 * x / R n
  have hc_lo_pos : 0 < c_lo := by
    dsimp [c_lo]
    rw [sub_pos, div_lt_one hRn_pos]
    linarith
  have hK₀_bounds : ∀ θ : ℝ,
      c_lo * (4 * x / R n) ≤ K₀ θ ∧ K₀ θ ≤ c_hi * (4 * x / R n) := by
    intro θ
    have hw_norm : ‖(R n : ℂ) * Complex.exp (θ * I)‖ = R n := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRn_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hx_norm : ‖(x : ℂ)‖ = x := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    have h_lo1 : R n - x ≤ ‖(R n : ℂ) * Complex.exp (θ * I) - x‖ := by
      have := norm_sub_norm_le ((R n : ℂ) * Complex.exp (θ * I)) x
      rwa [hw_norm, hx_norm] at this
    have h_lo2 : R n - x ≤ ‖(R n : ℂ) * Complex.exp (θ * I) + x‖ := by
      have := norm_sub_norm_le ((R n : ℂ) * Complex.exp (θ * I)) (-x)
      rw [hw_norm, norm_neg, hx_norm, sub_neg_eq_add] at this
      exact this
    have h_hi1 : ‖(R n : ℂ) * Complex.exp (θ * I) - x‖ ≤ R n + x := by
      refine (norm_sub_le _ _).trans ?_
      rw [hw_norm, hx_norm]
    have h_hi2 : ‖(R n : ℂ) * Complex.exp (θ * I) + x‖ ≤ R n + x := by
      refine (norm_add_le _ _).trans ?_
      rw [hw_norm, hx_norm]
    have h_den_lo : (R n - x) ^ 4 ≤
        ‖(R n : ℂ) * Complex.exp (θ * I) - x‖ ^ 2 * ‖(R n : ℂ) * Complex.exp (θ * I) + x‖ ^ 2 := by
      have h1 : (R n - x) ^ 2 ≤ ‖(R n : ℂ) * Complex.exp (θ * I) - x‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) h_lo1 2
      have h2 : (R n - x) ^ 2 ≤ ‖(R n : ℂ) * Complex.exp (θ * I) + x‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) h_lo2 2
      calc (R n - x) ^ 4 = (R n - x) ^ 2 * (R n - x) ^ 2 := by ring
        _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h_den_hi :
        ‖(R n : ℂ) * Complex.exp (θ * I) - x‖ ^ 2 * ‖(R n : ℂ) * Complex.exp (θ * I) + x‖ ^ 2 ≤
        (R n + x) ^ 4 := by
      have h1 : ‖(R n : ℂ) * Complex.exp (θ * I) - x‖ ^ 2 ≤ (R n + x) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h_hi1 2
      have h2 : ‖(R n : ℂ) * Complex.exp (θ * I) + x‖ ^ 2 ≤ (R n + x) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h_hi2 2
      calc ‖(R n : ℂ) * Complex.exp (θ * I) - x‖ ^ 2 * ‖(R n : ℂ) * Complex.exp (θ * I) + x‖ ^ 2
        _ ≤ (R n + x) ^ 2 * (R n + x) ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (R n + x) ^ 4 := by ring
    have h_num_nonneg : 0 ≤ (R n ^ 2 - x ^ 2) * (4 * x * R n) :=
      mul_nonneg (sub_nonneg.mpr (sq_le_sq' (by linarith) hxR.le)) (by positivity)
    have h_sub_pos : 0 < R n - x := by linarith
    have h_add_pos : 0 < R n + x := by linarith
    have h_den_pos : 0 < ‖(R n : ℂ) * Complex.exp (θ * I) - x‖ ^ 2 *
        ‖(R n : ℂ) * Complex.exp (θ * I) + x‖ ^ 2 :=
      mul_pos (sq_pos_of_pos (lt_of_lt_of_le h_sub_pos h_lo1))
        (sq_pos_of_pos (lt_of_lt_of_le h_sub_pos h_lo2))
    constructor
    · have h1 : ((R n) ^ 2 - x ^ 2) * (4 * x * R n) / (R n + x) ^ 4 ≤ K₀ θ :=
        div_le_div_of_nonneg_left h_num_nonneg h_den_pos h_den_hi
      have h2 : c_lo * (4 * x / R n) ≤ ((R n) ^ 2 - x ^ 2) * (4 * x * R n) / (R n + x) ^ 4 := by
        have h_eq_lhs : c_lo * (4 * x / R n) = ((R n - 20 * x) * (4 * x)) / R n ^ 2 := by
          dsimp [c_lo]; field_simp [hRn_pos.ne']
        rw [h_eq_lhs, div_le_div_iff₀ (sq_pos_of_pos hRn_pos) (pow_pos h_add_pos 4)]
        have h_poly : (R n ^ 2 - x ^ 2) * (4 * x * R n) * R n ^ 2 -
            (R n - 20 * x) * (4 * x) * (R n + x) ^ 4 =
            4 * x * (16 * R n ^ 4 * x + 73 * R n ^ 3 * x ^ 2 + 116 * R n ^ 2 * x ^ 3 +
              79 * R n * x ^ 4 + 20 * x ^ 5) := by ring
        have h_pos : 0 ≤ 4 * x * (16 * R n ^ 4 * x + 73 * R n ^ 3 * x ^ 2 +
            116 * R n ^ 2 * x ^ 3 + 79 * R n * x ^ 4 + 20 * x ^ 5) := by positivity
        linarith
      exact h2.trans h1
    · have h1 : K₀ θ ≤ ((R n) ^ 2 - x ^ 2) * (4 * x * R n) / (R n - x) ^ 4 :=
        div_le_div_of_nonneg_left h_num_nonneg (by positivity) h_den_lo
      have h2 : ((R n) ^ 2 - x ^ 2) * (4 * x * R n) / (R n - x) ^ 4 ≤ c_hi * (4 * x / R n) := by
        have h_eq_rhs : c_hi * (4 * x / R n) = ((R n + 20 * x) * (4 * x)) / R n ^ 2 := by
          dsimp [c_hi]; field_simp [hRn_pos.ne']
        rw [h_eq_rhs, div_le_div_iff₀ (pow_pos h_sub_pos 4) (sq_pos_of_pos hRn_pos)]
        have h_poly : (R n + 20 * x) * (4 * x) * (R n - x) ^ 4 -
            (R n ^ 2 - x ^ 2) * (4 * x * R n) * R n ^ 2 =
            4 * x * (R n ^ 3 * x * (16 * R n - 73 * x) + R n * x ^ 3 * (116 * R n - 79 * x) +
              20 * x ^ 5) := by ring
        have h_pos : 0 ≤ 4 * x * (R n ^ 3 * x * (16 * R n - 73 * x) +
            R n * x ^ 3 * (116 * R n - 79 * x) + 20 * x ^ 5) := by
          have : 0 ≤ 16 * R n - 73 * x := by linarith
          have : 0 ≤ 116 * R n - 79 * x := by linarith
          positivity
        linarith
      exact h1.trans h2
  -- Now bound the integral in `h_hd`
  have h_split_int : ∫ θ in (-π / 2)..(π / 2), K₀ θ * Real.cos θ * u θ =
      (∫ θ in (-π / 2)..(π / 2), K₀ θ * (T * R n * Real.cos θ ^ 2)) -
      (∫ θ in (-π / 2)..(π / 2), K₀ θ * Real.cos θ * D θ) := by
    have h_int1 : IntervalIntegrable (fun θ => K₀ θ * (T * R n * Real.cos θ ^ 2)) volume (-π / 2) (π / 2) :=
      (hK₀_cont.mul (continuous_const.mul (Real.continuous_cos.pow 2))).intervalIntegrable _ _
    have h_int2 : IntervalIntegrable (fun θ => K₀ θ * Real.cos θ * D θ) volume (-π / 2) (π / 2) :=
      ((hK₀_cont.mul Real.continuous_cos).mul
        ((continuous_const.mul Real.continuous_cos).sub hu_cont)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub h_int1 h_int2]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp [D]
    ring
  have h_term1 : (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), K₀ θ * (T * R n * Real.cos θ ^ 2) ≤
      c_hi * T * x := by
    have h_pt : ∀ θ ∈ Set.Icc (-π / 2) (π / 2),
        K₀ θ * (T * R n * Real.cos θ ^ 2) ≤ (c_hi * (4 * x / R n) * T * R n) * Real.cos θ ^ 2 := by
      intro θ _
      have := mul_le_mul_of_nonneg_right (hK₀_bounds θ).2 (by positivity : 0 ≤ T * R n * Real.cos θ ^ 2)
      linarith [show c_hi * (4 * x / R n) * (T * R n * Real.cos θ ^ 2) =
        c_hi * (4 * x / R n) * T * R n * Real.cos θ ^ 2 by ring]
    have h_mono : (∫ θ in (-π / 2)..(π / 2), K₀ θ * (T * R n * Real.cos θ ^ 2)) ≤
        ∫ θ in (-π / 2)..(π / 2), (c_hi * (4 * x / R n) * T * R n) * Real.cos θ ^ 2 := by
      refine intervalIntegral.integral_mono_on (μ := volume) h_le_pi ?_ ?_ h_pt
      · exact (hK₀_cont.mul (continuous_const.mul (Real.continuous_cos.pow 2))).intervalIntegrable _ _
      · exact (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, integral_cos_sq_half_pi] at h_mono
    have h_pi_ne : π ≠ 0 := Real.pi_ne_zero
    calc (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), K₀ θ * (T * R n * Real.cos θ ^ 2)
      _ ≤ (1 / (2 * π)) * ((c_hi * (4 * x / R n) * T * R n) * (π / 2)) :=
          mul_le_mul_of_nonneg_left h_mono (by positivity)
      _ = c_hi * T * x := by field_simp [h_pi_ne, hRn_pos.ne']; ring
  have h_term2 : (c_lo * (4 * x / R n)) * (∫ θ in (-π / 2)..(π / 2), Real.cos θ * D θ) ≤
      ∫ θ in (-π / 2)..(π / 2), K₀ θ * Real.cos θ * D θ := by
    have h_pt : ∀ θ ∈ Set.Icc (-π / 2) (π / 2),
        (c_lo * (4 * x / R n)) * (Real.cos θ * D θ) ≤ K₀ θ * Real.cos θ * D θ := by
      intro θ hθ
      have h_cos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
      have h_mul := mul_le_mul_of_nonneg_right (hK₀_bounds θ).1 (mul_nonneg h_cos0 (hD_nonneg θ hθ))
      linarith [show K₀ θ * (Real.cos θ * D θ) = K₀ θ * Real.cos θ * D θ by ring]
    have h_mono : (∫ θ in (-π / 2)..(π / 2), (c_lo * (4 * x / R n)) * (Real.cos θ * D θ)) ≤
        ∫ θ in (-π / 2)..(π / 2), K₀ θ * Real.cos θ * D θ := by
      refine intervalIntegral.integral_mono_on h_le_pi ?_ ?_ h_pt
      · exact (continuous_const.mul (Real.continuous_cos.mul
          ((continuous_const.mul Real.continuous_cos).sub hu_cont))).intervalIntegrable _ _
      · exact ((hK₀_cont.mul Real.continuous_cos).mul
          ((continuous_const.mul Real.continuous_cos).sub hu_cont)).intervalIntegrable _ _
    rwa [intervalIntegral.integral_const_mul] at h_mono
  have hD_eval : (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), Real.cos θ * D θ =
      (T / 4) * R n - ((1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), Real.cos θ * u θ) := by
    have h_eq : (fun θ : ℝ => Real.cos θ * D θ) =
        fun θ => T * R n * Real.cos θ ^ 2 - Real.cos θ * u θ := by
      ext θ; dsimp [D]; ring
    have h_u_cont' : Continuous fun θ : ℝ => Real.cos θ * u θ := Real.continuous_cos.mul hu_cont
    rw [h_eq, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ : ℝ => T * R n * Real.cos θ ^ 2).intervalIntegrable
        (-π / 2) (π / 2))
      (h_u_cont'.intervalIntegrable (-π / 2) (π / 2)),
      intervalIntegral.integral_const_mul, integral_cos_sq_half_pi]
    have h_pi_ne : π ≠ 0 := Real.pi_ne_zero
    rw [mul_sub]
    congr 1
    field_simp [h_pi_ne]
    norm_num
  have h_exp_le : (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2),
      ((R n ^ 2 - x ^ 2) * (4 * x * R n * Real.cos θ) /
        (‖(R n : ℂ) * Complex.exp (θ * I) - x‖ ^ 2 * ‖(R n : ℂ) * Complex.exp (θ * I) + x‖ ^ 2)) *
        Real.log (‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁) ≤ (2 * T / 3) * x := by
    have h_eq_K₀ : (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2),
        ((R n ^ 2 - x ^ 2) * (4 * x * R n * Real.cos θ) /
          (‖(R n : ℂ) * Complex.exp (θ * I) - x‖ ^ 2 * ‖(R n : ℂ) * Complex.exp (θ * I) + x‖ ^ 2)) *
          Real.log (‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁) =
        (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), K₀ θ * Real.cos θ * u θ := by
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp [K₀, u]
      ring
    rw [h_eq_K₀, h_split_int, mul_sub]
    have h_t2 : c_lo * (T - 4 * ((1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), Real.cos θ * u θ) / R n) * x ≤
        (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), K₀ θ * Real.cos θ * D θ := by
      have h_mul := mul_le_mul_of_nonneg_left h_term2 (by positivity : 0 ≤ 1 / (2 * π))
      have h_lhs_eq : (1 / (2 * π)) * (c_lo * (4 * x / R n) * ∫ θ in (-π / 2)..(π / 2), Real.cos θ * D θ) =
          c_lo * (4 * x / R n) * ((1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), Real.cos θ * D θ) := by ring
      rw [h_lhs_eq, hD_eval] at h_mul
      convert h_mul using 1
      field_simp [hRn_pos.ne']
    have h_m_le : (T - 4 * ((1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), Real.cos θ * u θ) / R n) ≥
        5 * T / 12 := by
      dsimp only [u]
      rw [mul_div_assoc]
      linarith [hn_big]
    have h_c_bound : c_hi * T - c_lo * (5 * T / 12) ≤ 2 * T / 3 := by
      dsimp [c_hi, c_lo]
      have h_xR : 340 * x ≤ R n := by linarith
      have h_div : x / R n ≤ 1 / 340 := by
        rw [div_le_div_iff₀ hRn_pos (by norm_num)]
        linarith
      have h_rw : (1 + 20 * x / R n) * T - (1 - 20 * x / R n) * (5 * T / 12) =
          (7 / 12 + 85 / 3 * (x / R n)) * T := by ring
      rw [h_rw]
      nlinarith [hT, h_div]
    have h_t2' : c_lo * (5 * T / 12) * x ≤
        (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), K₀ θ * Real.cos θ * D θ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_m_le hc_lo_pos.le) hx0.le).trans h_t2
    nlinarith [h_term1, h_t2', h_c_bound, hx0]
  have h_final := h_hd.trans (Real.exp_le_exp.mpr h_exp_le)
  rw [div_le_iff₀ hC₁] at h_final
  linarith

/-- Local Titchmarsh theorem: if `conv f g = 0` on `[0, T]` (`T > 0`), then either `f = 0` on
`[0, T / 3]` or `g = 0` on `[0, T / 3]`. -/
lemma titchmarsh_local {f g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (hconv : ∀ t ∈ Set.Icc 0 T, conv f g t = 0) :
    (∀ s ∈ Set.Icc 0 (T / 3), f s = 0) ∨ (∀ s ∈ Set.Icc 0 (T / 3), g s = 0) := by
  let F := laplaceT f T
  let G := laplaceT g T
  by_cases hF0 : F = 0
  · left
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (continuous_abs.comp_continuousOn hf)).bddAbove
    refine vanish_on_third_of_laplaceT_bound (C₁ := 1) hT hf (fun u hu => hM ⟨u, hu, rfl⟩)
      (fun x _ => ?_)
    rw [show laplaceT f T (x : ℂ) = F (x : ℂ) from rfl, hF0]
    simp [Real.exp_pos _ |>.le]
  by_cases hG0 : G = 0
  · right
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (continuous_abs.comp_continuousOn hg)).bddAbove
    refine vanish_on_third_of_laplaceT_bound (C₁ := 1) hT hg (fun u hu => hM ⟨u, hu, rfl⟩)
      (fun x _ => ?_)
    rw [show laplaceT g T (x : ℂ) = G (x : ℂ) from rfl, hG0]
    simp [Real.exp_pos _ |>.le]
  obtain ⟨Mf', hMf'⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_abs.comp_continuousOn hf)).bddAbove
  obtain ⟨Mg', hMg'⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_abs.comp_continuousOn hg)).bddAbove
  let Mf := max Mf' 1
  let Mg := max Mg' 1
  have hMf : ∀ u ∈ Set.Icc 0 T, |f u| ≤ Mf := fun u hu => (hMf' ⟨u, hu, rfl⟩).trans (le_max_left _ _)
  have hMg : ∀ v ∈ Set.Icc 0 T, |g v| ≤ Mg := fun v hv => (hMg' ⟨v, hv, rfl⟩).trans (le_max_left _ _)
  have hMf0 : 0 < Mf := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMg0 : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C₁ : ℝ := T * Mf
  let C₂ : ℝ := T * Mg
  let C : ℝ := T ^ 2 * Mf * Mg
  have hC₁ : 0 < C₁ := mul_pos hT hMf0
  have hC₂ : 0 < C₂ := mul_pos hT hMg0
  have hC : 0 < C := mul_pos (mul_pos (sq_pos_of_pos hT) hMf0) hMg0
  have hF_diff : Differentiable ℂ F := differentiable_laplaceT hT.le hf
  have hG_diff : Differentiable ℂ G := differentiable_laplaceT hT.le hg
  choose R hR_mem hR_F hR_G using fun n : ℕ =>
    exists_radius_avoiding_zeros hF_diff hG_diff hF0 hG0 n
  let mF : ℕ → ℝ := fun n => (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2),
    Real.cos θ * Real.log (‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁)
  let mG : ℕ → ℝ := fun n => (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2),
    Real.cos θ * Real.log (‖G ((R n : ℂ) * Complex.exp (θ * I))‖ / C₂)
  let K_const : ℝ := (1 / π) * |Real.log (C / (C₁ * C₂))|
  have hm_sum : ∀ n : ℕ, mF n + mG n ≤ (T / 4) * R n + K_const := by
    intro n
    have hRn_pos : 0 < R n := by linarith [(hR_mem n).1]
    have h_le_pi : (-π / 2 : ℝ) ≤ π / 2 := by linarith [Real.pi_pos]
    have h_cont_F : Continuous (fun θ : ℝ =>
        Real.cos θ * Real.log (‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁)) := by
      refine Real.continuous_cos.mul (Continuous.log ?_ fun θ =>
        div_ne_zero (norm_ne_zero_iff.mpr (hR_F n θ)) hC₁.ne')
      exact Continuous.div_const (hF_diff.continuous.comp (continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).norm C₁
    have h_cont_G : Continuous (fun θ : ℝ =>
        Real.cos θ * Real.log (‖G ((R n : ℂ) * Complex.exp (θ * I))‖ / C₂)) := by
      refine Real.continuous_cos.mul (Continuous.log ?_ fun θ =>
        div_ne_zero (norm_ne_zero_iff.mpr (hR_G n θ)) hC₂.ne')
      exact Continuous.div_const (hG_diff.continuous.comp (continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).norm C₂
    have h_pt : ∀ θ ∈ Set.Icc (-π / 2) (π / 2),
        Real.cos θ * Real.log (‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁) +
          Real.cos θ * Real.log (‖G ((R n : ℂ) * Complex.exp (θ * I))‖ / C₂) ≤
        |Real.log (C / (C₁ * C₂))| * Real.cos θ + T * R n * Real.cos θ ^ 2 := by
      intro θ hθ
      have h_cos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
      have hw_re : 0 ≤ ((R n : ℂ) * Complex.exp (θ * I)).re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
        exact mul_nonneg hRn_pos.le h_cos0
      have h_mul_ub := norm_laplaceT_mul_le hT.le hf hg hMf hMg hMf0.le hMg0.le hconv hw_re
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at h_mul_ub
      have h_div_ub : ‖F ((R n : ℂ) * Complex.exp (θ * I)) * G ((R n : ℂ) * Complex.exp (θ * I))‖ /
          (C₁ * C₂) ≤ (C / (C₁ * C₂)) * Real.exp (T * (R n * Real.cos θ)) := by
        rw [show (C / (C₁ * C₂)) * Real.exp (T * (R n * Real.cos θ)) =
            (C * Real.exp (T * (R n * Real.cos θ))) / (C₁ * C₂) by ring,
          div_le_div_iff_of_pos_right (mul_pos hC₁ hC₂)]
        calc ‖F ((R n : ℂ) * Complex.exp (θ * I)) * G ((R n : ℂ) * Complex.exp (θ * I))‖
          _ ≤ C * Real.exp (T * (R n * Real.cos θ)) := h_mul_ub
      have h_pos_F : 0 < ‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁ :=
        div_pos (norm_pos_iff.mpr (hR_F n θ)) hC₁
      have h_pos_G : 0 < ‖G ((R n : ℂ) * Complex.exp (θ * I))‖ / C₂ :=
        div_pos (norm_pos_iff.mpr (hR_G n θ)) hC₂
      have h_log_sum : Real.log (‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁) +
          Real.log (‖G ((R n : ℂ) * Complex.exp (θ * I))‖ / C₂) ≤
          Real.log (C / (C₁ * C₂)) + T * R n * Real.cos θ := by
        rw [← Real.log_mul h_pos_F.ne' h_pos_G.ne',
          show (‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁) *
            (‖G ((R n : ℂ) * Complex.exp (θ * I))‖ / C₂) =
            ‖F ((R n : ℂ) * Complex.exp (θ * I)) * G ((R n : ℂ) * Complex.exp (θ * I))‖ /
              (C₁ * C₂) by rw [norm_mul]; ring]
        have h_log := Real.log_le_log (mul_pos h_pos_F h_pos_G |>.trans_eq
          (by rw [norm_mul]; ring)) h_div_ub
        rw [Real.log_mul (div_pos hC (mul_pos hC₁ hC₂)).ne' (Real.exp_pos _).ne',
          Real.log_exp] at h_log
        linarith
      calc Real.cos θ * Real.log (‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁) +
            Real.cos θ * Real.log (‖G ((R n : ℂ) * Complex.exp (θ * I))‖ / C₂)
        _ = Real.cos θ * (Real.log (‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁) +
              Real.log (‖G ((R n : ℂ) * Complex.exp (θ * I))‖ / C₂)) := by ring
        _ ≤ Real.cos θ * (Real.log (C / (C₁ * C₂)) + T * R n * Real.cos θ) :=
            mul_le_mul_of_nonneg_left h_log_sum h_cos0
        _ ≤ Real.cos θ * (|Real.log (C / (C₁ * C₂))| + T * R n * Real.cos θ) := by
            gcongr
            exact le_abs_self _
        _ = |Real.log (C / (C₁ * C₂))| * Real.cos θ + T * R n * Real.cos θ ^ 2 := by ring
    have h_int_rhs : ∫ θ in (-π / 2)..(π / 2),
        (|Real.log (C / (C₁ * C₂))| * Real.cos θ + T * R n * Real.cos θ ^ 2) =
        2 * |Real.log (C / (C₁ * C₂))| + T * R n * (π / 2) := by
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ : ℝ => |Real.log (C / (C₁ * C₂))| * Real.cos θ).intervalIntegrable
          (-π / 2) (π / 2))
        ((by fun_prop : Continuous fun θ : ℝ => T * R n * Real.cos θ ^ 2).intervalIntegrable
          (-π / 2) (π / 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_half_pi, integral_cos_sq_half_pi]
      ring
    have h_sum_int : mF n + mG n = (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2),
        (Real.cos θ * Real.log (‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁) +
          Real.cos θ * Real.log (‖G ((R n : ℂ) * Complex.exp (θ * I))‖ / C₂)) := by
      simp only [mF, mG]
      rw [← mul_add, ← intervalIntegral.integral_add (h_cont_F.intervalIntegrable _ _)
        (h_cont_G.intervalIntegrable _ _)]
    rw [h_sum_int]
    have h_mono : (∫ θ in (-π / 2)..(π / 2),
          (Real.cos θ * Real.log (‖F ((R n : ℂ) * Complex.exp (θ * I))‖ / C₁) +
            Real.cos θ * Real.log (‖G ((R n : ℂ) * Complex.exp (θ * I))‖ / C₂))) ≤
        ∫ θ in (-π / 2)..(π / 2),
          (|Real.log (C / (C₁ * C₂))| * Real.cos θ + T * R n * Real.cos θ ^ 2) := by
      refine intervalIntegral.integral_mono_on (μ := volume) h_le_pi ?_ ?_ h_pt
      · exact (h_cont_F.add h_cont_G).intervalIntegrable _ _
      · exact ((continuous_const.mul Real.continuous_cos).add
          (continuous_const.mul (Real.continuous_cos.pow 2))).intervalIntegrable _ _
    rw [h_int_rhs] at h_mono
    have h_pi_ne : π ≠ 0 := Real.pi_ne_zero
    calc (1 / (2 * π)) * ∫ θ in (-π / 2)..(π / 2), _
      _ ≤ (1 / (2 * π)) * (2 * |Real.log (C / (C₁ * C₂))| + T * R n * (π / 2)) :=
          mul_le_mul_of_nonneg_left h_mono (by positivity)
      _ = (T / 4) * R n + K_const := by
          dsimp [K_const]
          field_simp [h_pi_ne]
          ring
  have h_freq : (∃ᶠ n in atTop, mF n / R n ≤ 7 * T / 48) ∨
      (∃ᶠ n in atTop, mG n / R n ≤ 7 * T / 48) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (24 * K_const / T)
    have h_ev : ∀ᶠ n in atTop, mF n / R n ≤ 7 * T / 48 ∨ mG n / R n ≤ 7 * T / 48 := by
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have hRn_pos : 0 < R n := by linarith [(hR_mem n).1]
      have hN_le : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      have h_K_le : K_const / R n ≤ T / 24 := by
        rw [div_le_div_iff₀ hRn_pos (by norm_num)]
        have h1 : 24 * K_const < T * (N : ℝ) := by
          rw [← div_lt_iff₀' hT]
          exact hN
        have h2 : T * (N : ℝ) ≤ T * R n := mul_le_mul_of_nonneg_left (by linarith [(hR_mem n).1]) hT.le
        linarith
      have h_sum_div : mF n / R n + mG n / R n ≤ 7 * T / 24 := by
        have h_d := div_le_div_of_nonneg_right (hm_sum n) hRn_pos.le
        rw [add_div, add_div, mul_div_cancel_right₀ _ hRn_pos.ne'] at h_d
        linarith
      by_contra h_neither
      push Not at h_neither
      linarith
    by_contra h_not
    push Not at h_not
    obtain ⟨n, h1, h2, h3⟩ := (h_ev.and (h_not.1.and h_not.2)).exists
    rcases h1 with hF | hG
    · exact (not_le_of_gt h2) hF
    · exact (not_le_of_gt h3) hG
  rcases h_freq with hF_freq | hG_freq
  · left
    refine vanish_on_third_of_laplaceT_bound (C₁ := C₁) hT hf hMf ?_
    exact laplaceT_bound_of_freq hT hC₁ hF_diff
      (fun y => norm_laplaceT_le_of_re_nonpos hT.le hMf (by simp))
      (fun z hz => norm_laplaceT_le_of_re_nonneg hT.le hMf hz)
      hR_mem hR_F hF_freq
  · right
    refine vanish_on_third_of_laplaceT_bound (C₁ := C₂) hT hg hMg ?_
    exact laplaceT_bound_of_freq hT hC₂ hG_diff
      (fun y => norm_laplaceT_le_of_re_nonpos hT.le hMg (by simp))
      (fun z hz => norm_laplaceT_le_of_re_nonneg hT.le hMg hz)
      hR_mem hR_G hG_freq

/-- **Titchmarsh's convolution theorem** on `[0, T]`: if `f, g` are continuous on `[0, T]` (`0 < T`)
and `(f * g)(t) = 0` for all `t ∈ [0, T]`, then there exist `a, b ≥ 0` with `T ≤ a + b` such that
`f = 0` on `[0, a)` and `g = 0` on `[0, b)`. -/
theorem titchmarsh_convolution {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (hconv : ∀ t ∈ Set.Icc 0 T, conv f g t = 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ T ≤ a + b ∧
      (∀ s ∈ Set.Ico 0 a, f s = 0) ∧ (∀ s ∈ Set.Ico 0 b, g s = 0) := by
  let S_f : Set ℝ := { x ∈ Set.Icc 0 T | ∀ s ∈ Set.Ico 0 x, f s = 0 }
  let S_g : Set ℝ := { y ∈ Set.Icc 0 T | ∀ s ∈ Set.Ico 0 y, g s = 0 }
  have hSf_ne : S_f.Nonempty := ⟨0, ⟨le_rfl, hT.le⟩, fun _ hs => by linarith [hs.1, hs.2]⟩
  have hSg_ne : S_g.Nonempty := ⟨0, ⟨le_rfl, hT.le⟩, fun _ hs => by linarith [hs.1, hs.2]⟩
  have hSf_bdd : BddAbove S_f := ⟨T, fun _ hx => hx.1.2⟩
  have hSg_bdd : BddAbove S_g := ⟨T, fun _ hy => hy.1.2⟩
  let a := sSup S_f
  let b := sSup S_g
  have ha0 : 0 ≤ a := le_csSup hSf_bdd ⟨⟨le_rfl, hT.le⟩, fun _ hs => by linarith [hs.1, hs.2]⟩
  have hb0 : 0 ≤ b := le_csSup hSg_bdd ⟨⟨le_rfl, hT.le⟩, fun _ hs => by linarith [hs.1, hs.2]⟩
  have haT : a ≤ T := csSup_le hSf_ne fun _ hx => hx.1.2
  have hbT : b ≤ T := csSup_le hSg_ne fun _ hy => hy.1.2
  have ha_van : ∀ s ∈ Set.Ico 0 a, f s = 0 := by
    intro s hs
    obtain ⟨x, hx, hsx⟩ := (lt_csSup_iff hSf_bdd hSf_ne).mp hs.2
    exact hx.2 s ⟨hs.1, hsx⟩
  have hb_van : ∀ s ∈ Set.Ico 0 b, g s = 0 := by
    intro s hs
    obtain ⟨y, hy, hsy⟩ := (lt_csSup_iff hSg_bdd hSg_ne).mp hs.2
    exact hy.2 s ⟨hs.1, hsy⟩
  refine ⟨a, b, ha0, hb0, ?_, ha_van, hb_van⟩
  by_contra hlt
  push Not at hlt
  let T₁ := T - (a + b)
  have hT₁ : 0 < T₁ := by linarith
  let f₁ : ℝ → ℝ := fun u => f (a + u)
  let g₁ : ℝ → ℝ := fun v => g (b + v)
  have hf₁ : ContinuousOn f₁ (Set.Icc 0 T₁) := by
    refine hf.comp (continuous_const.add continuous_id).continuousOn fun u hu => ?_
    exact ⟨by linarith [hu.1], by linarith [hu.2, hb0]⟩
  have hg₁ : ContinuousOn g₁ (Set.Icc 0 T₁) := by
    refine hg.comp (continuous_const.add continuous_id).continuousOn fun v hv => ?_
    exact ⟨by linarith [hv.1], by linarith [hv.2, ha0]⟩
  have hconv₁ : ∀ t ∈ Set.Icc 0 T₁, conv f₁ g₁ t = 0 := by
    intro t ht
    rw [conv_shift ha0 hb0 ha_van hb_van ht.1
      (hf.mono (Set.Icc_subset_Icc_right (by linarith [ht.2])))
      (hg.mono (Set.Icc_subset_Icc_right (by linarith [ht.2])))]
    exact hconv (a + b + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases titchmarsh_local hT₁ hf₁ hg₁ hconv₁ with h_f₁ | h_g₁
  · have h_mem : a + T₁ / 3 ∈ S_f := by
      refine ⟨⟨by linarith, by linarith⟩, fun s hs => ?_⟩
      by_cases hsa : s < a
      · exact ha_van s ⟨hs.1, hsa⟩
      · push Not at hsa
        have h_eq : f s = f₁ (s - a) := by simp [f₁]
        rw [h_eq]
        exact h_f₁ (s - a) ⟨by linarith, by linarith [hs.2]⟩
    have := le_csSup hSf_bdd h_mem
    linarith
  · have h_mem : b + T₁ / 3 ∈ S_g := by
      refine ⟨⟨by linarith, by linarith⟩, fun s hs => ?_⟩
      by_cases hsb : s < b
      · exact hb_van s ⟨hs.1, hsb⟩
      · push Not at hsb
        have h_eq : g s = g₁ (s - b) := by simp [g₁]
        rw [h_eq]
        exact h_g₁ (s - b) ⟨by linarith, by linarith [hs.2]⟩
    have := le_csSup hSg_bdd h_mem
    linarith

/-- **Titchmarsh's no-zero-divisors theorem**: if `f, g : ℝ → ℝ` are continuous on `[0, ∞)` and
`(f * g)(t) = 0` for all `t ≥ 0`, then either `f = 0` on `[0, ∞)` or `g = 0` on `[0, ∞)`. -/
theorem titchmarsh_no_zero_divisors {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hconv : ∀ t ≥ 0, conv f g t = 0) :
    (∀ t ≥ 0, f t = 0) ∨ (∀ t ≥ 0, g t = 0) := by
  by_contra h_neither
  push Not at h_neither
  obtain ⟨⟨t₁, ht₁, hf_ne⟩, ⟨t₂, ht₂, hg_ne⟩⟩ := h_neither
  let T := 2 * (max t₁ t₂ + 1)
  have hT : 0 < T := by positivity
  obtain ⟨a, b, ha0, hb0, hab, ha_van, hb_van⟩ := titchmarsh_convolution hT
    (hf.mono (fun _ hu => hu.1)) (hg.mono (fun _ hv => hv.1))
    (fun t ht => hconv t ht.1)
  have h_or : max t₁ t₂ + 1 ≤ a ∨ max t₁ t₂ + 1 ≤ b := by
    by_contra h_both
    push Not at h_both
    linarith
  rcases h_or with ha_big | hb_big
  · exact hf_ne (ha_van t₁ ⟨ht₁, lt_of_le_of_lt (le_max_left t₁ t₂) (by linarith)⟩)
  · exact hg_ne (hb_van t₂ ⟨ht₂, lt_of_le_of_lt (le_max_right t₁ t₂) (by linarith)⟩)

end Titchmarsh

end TitchmarshConvolution
