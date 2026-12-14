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
    (hf : ∀ s ∈ Set.Icc 0 a, f s = 0) (hg : ∀ s ∈ Set.Icc 0 b, g s = 0)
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
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    rw [hf u ⟨hu.1.le, hu.2⟩, zero_mul]
  have hat : ∫ u in (a + t)..(a + b + t), f u * g (a + b + t - u) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    rw [hg (a + b + t - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩, mul_zero]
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
    (hf : ContinuousOn f (Set.Icc 0 T)) (hM : ∀ u ∈ Set.Icc 0 T, |f u| ≤ M) (hM0 : 0 ≤ M)
    {z : ℂ} (hz : z.re ≤ 0) :
    ‖laplaceT f T z‖ ≤ T * M := by
  unfold laplaceT
  have h_le : ‖∫ u in (0 : ℝ)..T, Complex.exp (z * ((T - u : ℝ) : ℂ)) * (f u : ℂ)‖ ≤
      ∫ _u in (0 : ℝ)..T, M := by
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
  simpa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using h_le

lemma norm_laplaceT_le_of_re_nonneg {f : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Set.Icc 0 T)) (hM : ∀ u ∈ Set.Icc 0 T, |f u| ≤ M) (hM0 : 0 ≤ M)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖laplaceT f T z‖ ≤ T * M * Real.exp (T * z.re) := by
  unfold laplaceT
  have h_le : ‖∫ u in (0 : ℝ)..T, Complex.exp (z * ((T - u : ℝ) : ℂ)) * (f u : ℂ)‖ ≤
      ∫ _u in (0 : ℝ)..T, M * Real.exp (T * z.re) := by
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
  have h_simp : ∫ _u in (0 : ℝ)..T, M * Real.exp (T * z.re) = T * M * Real.exp (T * z.re) := by
    simp [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_assoc]
  linarith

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
        ((hf.comp continuousOn_fst (fun _ hp => hp.1)).mul
          (hg.comp continuousOn_snd (fun _ hp => hp.2))) (fun _ _ => Set.mem_univ _)
  have hΦ_int : IntegrableOn Φ (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) :=
    (hΦ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have h_prod_eq : laplaceT f T z * laplaceT g T z = ∫ p in Set.Ioc 0 T ×ˢ Set.Ioc 0 T, Φ p := by
    unfold laplaceT
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    have h_fub : ∫ p in Set.Ioc 0 T ×ˢ Set.Ioc 0 T, Φ p =
        ∫ u in Set.Ioc 0 T, ∫ v in Set.Ioc 0 T, Φ (u, v) := by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact MeasureTheory.setIntegral_prod Φ hΦ_int
    rw [h_fub, ← MeasureTheory.integral_mul_const]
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
    have hΨ_int : Integrable (Function.uncurry Ψ) (volume.prod volume) := by
      -- `Ψ u t` is supported on `Ioc 0 T ×ˢ Ioc 0 T` and bounded there
      have h_eq : Function.uncurry Ψ =
          Set.indicator (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) (fun p =>
            if p.1 < p.2 then Complex.exp (z * ((2 * T - p.2 : ℝ) : ℂ)) * ((f p.1 * g (p.2 - p.1) : ℝ) : ℂ) else 0) := by
        ext ⟨u, t⟩
        simp only [Function.uncurry_apply_pair, Ψ, Set.indicator, Set.mem_prod]
        split_ifs with h1 h2 h3 <;> try rfl
        · exact absurd ⟨h1.1, h1.2.1⟩ h2
        · exact absurd h1.2.2 h3
        · exact absurd ⟨h2.1, h2.2, h3⟩ h1
      rw [h_eq, MeasureTheory.integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioc)]
      have h_cont : ContinuousOn (fun p : ℝ × ℝ =>
          Complex.exp (z * ((2 * T - p.2 : ℝ) : ℂ)) * ((f p.1 * g (p.2 - p.1) : ℝ) : ℂ))
          { p ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T | p.1 ≤ p.2 } := by
        refine ContinuousOn.mul ?_ ?_
        · exact (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)))).continuousOn
        · refine Complex.continuous_ofReal.continuousOn.comp ?_ (fun _ _ => Set.mem_univ _)
          refine (hf.comp continuousOn_fst (fun _ hp => hp.1.1)).mul
            (hg.comp (continuousOn_snd.sub continuousOn_fst) fun p hp => ?_)
          exact ⟨by linarith [hp.2], by linarith [hp.1.1.1, hp.1.2.2]⟩
      -- Bound `‖Ψ‖` by a constant on `Ioc 0 T ×ˢ Ioc 0 T`
      obtain ⟨Mf, hMf'⟩ := (isCompact_Icc.image_of_continuousOn
        (continuous_abs.comp_continuousOn hf)).bddAbove
      obtain ⟨Mg, hMg'⟩ := (isCompact_Icc.image_of_continuousOn
        (continuous_abs.comp_continuousOn hg)).bddAbove
      have h_meas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          if p.1 < p.2 then Complex.exp (z * ((2 * T - p.2 : ℝ) : ℂ)) * ((f p.1 * g (p.2 - p.1) : ℝ) : ℂ) else 0)
          ((volume.prod volume).restrict (Set.Ioc 0 T ×ˢ Set.Ioc 0 T)) := by
        refine AEStronglyMeasurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_
          aestronglyMeasurable_zero
        refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioc.prod measurableSet_Ioc)
        -- Actually use `h_cont.mono` on `{ p ∈ Ioc 0 T ×ˢ Ioc 0 T | p.1 < p.2 }`, or `ite` with `p.1 < p.2`
        sorry
      sorry
    sorry
  have hS₂_le : ‖∫ p in S₂, Φ p‖ ≤ T ^ 2 * Mf * Mg * Real.exp (T * z.re) := by
    have h_bound : ∀ p ∈ S₂, ‖Φ p‖ ≤ Mf * Mg * Real.exp (T * z.re) := by
      intro p hp
      have hp1 : p.1 ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self hp.1.1
      have hp2 : p.2 ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self hp.1.2
      simp only [Φ, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have h_re : (z * ((2 * T - p.1 - p.2 : ℝ) : ℂ)).re ≤ T * z.re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right (by linarith [hp.2]) hz
      calc Real.exp (z * ((2 * T - p.1 - p.2 : ℝ) : ℂ)).re * (|f p.1| * |g p.2|)
        _ ≤ Real.exp (T * z.re) * (Mf * Mg) :=
            mul_le_mul (Real.exp_le_exp.mpr h_re)
              (mul_le_mul (hMf p.1 hp1) (hMg p.2 hp2) (abs_nonneg _) hMf0)
              (by positivity) (Real.exp_pos _).le
        _ = Mf * Mg * Real.exp (T * z.re) := by ring
    have h_meas_le : (volume (S₂)).toReal ≤ T ^ 2 := by
      have h_sub : S₂ ⊆ Set.Ioc 0 T ×ˢ Set.Ioc 0 T := fun _ hp => hp.1
      calc (volume S₂).toReal ≤ (volume (Set.Ioc 0 T ×ˢ Set.Ioc 0 T)).toReal :=
            ENNReal.toReal_mono (by
              rw [← MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
              exact ENNReal.mul_ne_top (by simp) (by simp)) (measure_mono h_sub)
        _ = T ^ 2 := by
            rw [← MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
              ENNReal.toReal_mul, Real.volume_real_Ioc_of_le hT, sub_zero, sq]
    calc ‖∫ p in S₂, Φ p‖ ≤ (volume S₂).toReal * (Mf * Mg * Real.exp (T * z.re)) :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const (by
            have h_sub : S₂ ⊆ Set.Ioc 0 T ×ˢ Set.Ioc 0 T := fun _ hp => hp.1
            exact lt_of_le_of_lt (measure_mono h_sub) (by
              rw [← MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
              exact ENNReal.mul_lt_top (by simp) (by simp))) h_bound
      _ ≤ T ^ 2 * (Mf * Mg * Real.exp (T * z.re)) :=
          mul_le_mul_of_nonneg_right h_meas_le (by positivity)
      _ = T ^ 2 * Mf * Mg * Real.exp (T * z.re) := by ring
  rw [hS₁_zero, zero_add]
  exact hS₂_le

end LaplaceTransform

end TitchmarshConvolution
