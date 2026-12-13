module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

namespace RaikovTheorem

open Complex Real MeasureTheory NNReal

private lemma hasDerivAt_powerSeries (c : ℕ → ℂ)
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖c (n + 1)‖ * R ^ n))
    (z : ℂ) :
    HasDerivAt (fun w : ℂ => ∑' n : ℕ, c n * w ^ n)
      (∑' n : ℕ, ((n : ℂ) + 1) * c (n + 1) * z ^ n) z := by
  let R : ℝ := ‖z‖ + 1
  have hR : 0 ≤ R := by positivity
  have hu : Summable (fun n : ℕ =>
      if n = 0 then (0 : ℝ) else (n : ℝ) * ‖c n‖ * R ^ (n - 1)) := by
    rw [← summable_nat_add_iff
      (f := fun n => if n = 0 then (0 : ℝ) else (n : ℝ) * ‖c n‖ * R ^ (n - 1)) 1]
    simpa [Nat.add_eq_zero_iff] using hc R hR
  have hderiv : HasDerivAt (fun w : ℂ => ∑' n : ℕ, c n * w ^ n)
      (∑' n : ℕ, c n * (n : ℂ) * z ^ (n - 1)) z := by
    refine hasDerivAt_tsum_of_isPreconnected (g' := fun n y => c n * (n : ℂ) * y ^ (n - 1))
      hu Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected ?_ ?_
      (Metric.mem_ball_self (by positivity) : (0 : ℂ) ∈ Metric.ball 0 R)
      ?_ (by simp [R] : z ∈ Metric.ball (0 : ℂ) R)
    · intro n y _
      have hd : HasDerivAt (fun w : ℂ => w ^ n) ((n : ℂ) * y ^ (n - 1)) y := by
        simpa using (hasDerivAt_pow n y)
      simpa [mul_assoc] using hd.const_mul (c n)
    · intro n y hy
      rcases n with _ | n
      · simp
      · have hyR : ‖y‖ ≤ R := by
          rw [Metric.mem_ball, dist_zero_right] at hy
          exact hy.le
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
        calc ‖c (n + 1) * ((n : ℂ) + 1) * y ^ n‖
            = ‖c (n + 1)‖ * ‖(n : ℂ) + 1‖ * ‖y‖ ^ n := by
                simp only [norm_mul, norm_pow]
          _ = ((n : ℝ) + 1) * ‖c (n + 1)‖ * ‖y‖ ^ n := by
                have hnorm : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
                  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
                    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                rw [hnorm]; ring
          _ ≤ ((n : ℝ) + 1) * ‖c (n + 1)‖ * R ^ n := by
                gcongr
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      have hn0 : n ≠ 0 := by simpa using hn
      simp [hn0]
  have hshift : (∑' n : ℕ, c n * (n : ℂ) * z ^ (n - 1)) =
      ∑' n : ℕ, ((n : ℂ) + 1) * c (n + 1) * z ^ n := by
    have hsum_norm : Summable (fun n => ‖c n * (n : ℂ) * z ^ (n - 1)‖) := by
      refine hu.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      rcases n with _ | n
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, norm_mul, norm_pow]
        have hnorm : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hnorm]
        calc ‖c (n + 1)‖ * ((n : ℝ) + 1) * ‖z‖ ^ n
            = ((n : ℝ) + 1) * ‖c (n + 1)‖ * ‖z‖ ^ n := by ring
          _ ≤ ((n : ℝ) + 1) * ‖c (n + 1)‖ * R ^ n := by
              gcongr
              linarith [norm_nonneg z]
    rw [hsum_norm.of_norm.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one,
      add_tsub_cancel_right]
    refine tsum_congr fun n => ?_
    ring
  simpa [hshift] using hderiv

private lemma entire_powerSeries_coeffs {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ c : ℕ → ℂ, (∀ R : ℝ, 0 ≤ R → Summable (fun n => ‖c n‖ * R ^ n)) ∧
      (∀ z : ℂ, HasSum (fun n => c n * z ^ n) (f z)) := by
  have hp := hf.hasFPowerSeriesOnBall (0 : ℂ) one_pos
  refine ⟨fun n => (cauchyPowerSeries f 0 1).coeff n, ?_, ?_⟩
  · intro R hR
    let r : ℝ≥0 := ⟨R, hR⟩
    have hr : (r : ENNReal) < (cauchyPowerSeries f 0 1).radius :=
      lt_of_lt_of_le ENNReal.coe_lt_top hp.r_le
    have hsum := (cauchyPowerSeries f 0 1).summable_norm_mul_pow hr
    refine hsum.congr fun n => ?_
    rw [← FormalMultilinearSeries.mkPiRing_coeff_eq (cauchyPowerSeries f 0 1) n,
      ContinuousMultilinearMap.norm_mkPiRing]
    rfl
  · intro z
    have hz : z ∈ Metric.eball (0 : ℂ) ⊤ := by simp
    have hsum := hp.hasSum hz
    rw [zero_add] at hsum
    refine hsum.congr_fun fun n => ?_
    simp only [← FormalMultilinearSeries.mkPiRing_coeff_eq,
      ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin,
      smul_eq_mul, mul_comm]
    rfl

private lemma exists_log_of_entire_ne_zero (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hne : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧ ∀ z, f z = f 0 * Complex.exp (g z) := by
  let h : ℂ → ℂ := fun z => deriv f z / f z
  have hh_diff : Differentiable ℂ h := hf.deriv.div hf hne
  obtain ⟨a, ha_sum, ha_val⟩ := entire_powerSeries_coeffs hh_diff
  let b : ℕ → ℂ := fun n => match n with
    | 0 => 0
    | k + 1 => a k / ((k : ℂ) + 1)
  have hb_sum : ∀ R : ℝ, 0 ≤ R → Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖b (n + 1)‖ * R ^ n) := by
    intro R hR
    refine (ha_sum R hR).congr fun n => ?_
    simp only [b, norm_div]
    have hnorm : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm]
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  let g : ℂ → ℂ := fun z => ∑' n : ℕ, b n * z ^ n
  have hg_deriv : ∀ z, HasDerivAt g (h z) z := by
    intro z
    have hd := hasDerivAt_powerSeries b hb_sum z
    have htsum : (∑' n : ℕ, ((n : ℂ) + 1) * b (n + 1) * z ^ n) = h z := by
      rw [← (ha_val z).tsum_eq]
      refine tsum_congr fun n => ?_
      simp only [b]
      have hne0 : (n : ℂ) + 1 ≠ 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      field_simp
    rwa [htsum] at hd
  have hg_diff : Differentiable ℂ g := fun z => (hg_deriv z).differentiableAt
  have hg0 : g 0 = 0 := by
    simp only [g]
    rw [tsum_eq_single 0]
    · simp [b]
    · intro n hn
      rcases n with _ | n
      · exact absurd rfl hn
      · simp
  let F : ℂ → ℂ := fun z => f z * Complex.exp (-g z)
  have hF_deriv : ∀ z, HasDerivAt F 0 z := by
    intro z
    have hf' := (hf z).hasDerivAt
    have hg' := (hg_deriv z).neg.cexp
    have hmul := hf'.mul hg'
    convert hmul using 1
    simp only [h]
    field_simp [hne z]
    ring
  have hF_const : ∀ z, F z = F 0 :=
    fun z => is_const_of_deriv_eq_zero (fun w => (hF_deriv w).differentiableAt)
      (fun w => (hF_deriv w).deriv) z 0
  refine ⟨g, hg_diff, hg0, fun z => ?_⟩
  have hz := hF_const z
  simp only [F, hg0, neg_zero, Complex.exp_zero, mul_one] at hz
  calc f z = f z * (Complex.exp (-g z) * Complex.exp (g z)) := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = (f z * Complex.exp (-g z)) * Complex.exp (g z) := by ring
    _ = f 0 * Complex.exp (g z) := by rw [hz]

private lemma integral_cexp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (I * (m : ℂ) * θ) =
      if m = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [mul_comm]
  · have hm0 : I * (m : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t : ℝ => Complex.exp (I * (m : ℂ) * t) / (I * (m : ℂ)))
          (Complex.exp (I * (m : ℂ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ :=
        Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => I * (m : ℂ) * t) (I * (m : ℂ)) θ := by
        simpa using h1.const_mul (I * (m : ℂ))
      have h3 := h2.cexp.div_const (I * (m : ℂ))
      simpa [mul_div_cancel_right₀ _ hm0] using h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
    · have h2pi : Complex.exp (I * (m : ℂ) * ↑(2 * π)) = 1 := by
        have : I * (m : ℂ) * ↑(2 * π) = (m : ℂ) * (2 * π * I) := by
          push_cast; ring
        rw [this]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [h2pi]
      simp
    · exact (Continuous.intervalIntegrable (by fun_prop) 0 (2 * π))

private lemma affine_of_entire_re_le (g : ℂ → ℂ) (hg : Differentiable ℂ g) (hg0 : g 0 = 0)
    (A B : ℝ) (hbound : ∀ z : ℂ, (g z).re ≤ A + B * ‖z‖) :
    ∃ c₁ : ℂ, ∀ z : ℂ, g z = c₁ * z := by
  obtain ⟨c, hc_sum, hc_val⟩ := entire_powerSeries_coeffs hg
  have hc0 : c 0 = 0 := by
    have h0 := (hc_val 0).tsum_eq
    rw [tsum_eq_single 0] at h0
    · simpa [hg0] using h0
    · intro n hn
      rcases n with _ | n
      · exact absurd rfl hn
      · simp
  have hc_high : ∀ n : ℕ, 2 ≤ n → c n = 0 := by
    intro n hn
    have hR_bound : ∀ R : ℝ, 0 < R → ‖c n‖ * R ^ n ≤ 2 * max (A + B * R) 0 := by
      intro R hR
      let M : ℝ := max (A + B * R) 0
      have hM_nonneg : 0 ≤ M := le_max_right _ _
      have hre_le : ∀ θ : ℝ, (g (R * Complex.exp (I * θ))).re ≤ M := by
        intro θ
        refine (hbound _).trans ?_
        have hnorm : ‖(R : ℂ) * Complex.exp (I * θ)‖ = R := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
            mul_comm I _, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm]
        exact le_max_left _ _
      have hterm_int : ∀ (k : ℤ),
          ∫ θ in (0 : ℝ)..(2 * π),
            g (R * Complex.exp (I * θ)) * Complex.exp (I * (k : ℂ) * θ) =
            ∑' m : ℕ, ∫ θ in (0 : ℝ)..(2 * π),
              c m * (R : ℂ) ^ m * Complex.exp (I * ((m : ℤ) + k : ℂ) * θ) := by
        intro k
        have hfun : (fun θ : ℝ => g (R * Complex.exp (I * θ)) * Complex.exp (I * (k : ℂ) * θ)) =
            fun θ : ℝ => ∑' m : ℕ,
              c m * (R : ℂ) ^ m * Complex.exp (I * ((m : ℤ) + k : ℂ) * θ) := by
          funext θ
          have hsum := (hc_val ((R : ℂ) * Complex.exp (I * θ))).mul_right (Complex.exp (I * (k : ℂ) * θ))
          rw [← hsum.tsum_eq]
          refine tsum_congr fun m => ?_
          rw [mul_pow, ← Complex.exp_natCast_mul]
          have hexp : Complex.exp (↑m * (I * ↑θ)) * Complex.exp (I * ↑k * ↑θ) =
              Complex.exp (I * ((m : ℤ) + k : ℂ) * ↑θ) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          calc c m * ((R : ℂ) ^ m * Complex.exp (↑m * (I * ↑θ))) * Complex.exp (I * ↑k * ↑θ)
              = c m * (R : ℂ) ^ m * (Complex.exp (↑m * (I * ↑θ)) * Complex.exp (I * ↑k * ↑θ)) := by
                  ring
            _ = c m * (R : ℂ) ^ m * Complex.exp (I * ((m : ℤ) + k : ℂ) * ↑θ) := by
                  rw [hexp]
        rw [hfun]
        have hpi : (0 : ℝ) ≤ 2 * π := by positivity
        rw [intervalIntegral.integral_of_le hpi]
        simp_rw [intervalIntegral.integral_of_le hpi]
        have hF_int : ∀ m : ℕ, Integrable
            (fun θ : ℝ => c m * (R : ℂ) ^ m * Complex.exp (I * ((m : ℤ) + k : ℂ) * θ))
            (volume.restrict (Set.Ioc 0 (2 * π))) := fun m =>
          (Continuous.integrableOn_Ioc (by fun_prop)).integrable
        have hF_sum : Summable (fun m : ℕ =>
            ∫ θ in Set.Ioc 0 (2 * π),
              ‖c m * (R : ℂ) ^ m * Complex.exp (I * ((m : ℤ) + k : ℂ) * θ)‖) := by
          have hbound_norm : Summable (fun m : ℕ => (2 * π) * (‖c m‖ * R ^ m)) :=
            (hc_sum R hR.le).const_smul (2 * π)
          refine hbound_norm.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
            fun m => ?_
          have hle : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π),
              ‖c m * (R : ℂ) ^ m * Complex.exp (I * ((m : ℤ) + k : ℂ) * θ)‖ ≤
                ‖c m‖ * R ^ m := by
            intro θ _
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
            have h1 : ‖Complex.exp (I * ((m : ℤ) + k : ℂ) * θ)‖ = 1 := by
              have : I * ((m : ℤ) + k : ℂ) * ↑θ = (((m : ℤ) + k : ℝ) * θ : ℝ) * I := by
                push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [h1, mul_one]
          rw [← intervalIntegral.integral_of_le hpi]
          calc ∫ θ in (0 : ℝ)..(2 * π),
                  ‖c m * (R : ℂ) ^ m * Complex.exp (I * ((m : ℤ) + k : ℂ) * θ)‖
              ≤ ∫ θ in (0 : ℝ)..(2 * π), (‖c m‖ * R ^ m) := by
                  refine intervalIntegral.integral_mono_on hpi
                    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * π))
                    intervalIntegrable_const fun θ hθ => hle θ hθ
            _ = (2 * π) * (‖c m‖ * R ^ m) := by
                  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        exact (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq.symm
      have hint_pos : ∫ θ in (0 : ℝ)..(2 * π),
          g (R * Complex.exp (I * θ)) * Complex.exp (I * ((-(n : ℤ) : ℤ) : ℂ) * θ) =
          (2 * π : ℂ) * c n * (R : ℂ) ^ n := by
        rw [hterm_int (-(n : ℤ)), tsum_eq_single n]
        · rw [intervalIntegral.integral_const_mul]
          have hexp : (fun θ : ℝ => Complex.exp (I * ((n : ℤ) + (-(n : ℤ) : ℤ) : ℂ) * θ)) =
              fun θ : ℝ => Complex.exp (I * ((0 : ℤ) : ℂ) * θ) := by
            funext θ; congr 2; push_cast; ring
          convert congr_arg (fun x => c n * (R : ℂ) ^ n * x) (integral_cexp_int_mul_I 0) using 1
          · congr 1
            refine intervalIntegral.integral_congr fun θ _ => ?_
            congr 2; push_cast; ring
          · simp [mul_comm, mul_left_comm, mul_assoc]
        · intro m hm
          rw [intervalIntegral.integral_const_mul]
          have hm_ne : (m : ℤ) + -(n : ℤ) ≠ 0 := by omega
          have h0 := integral_cexp_int_mul_I ((m : ℤ) + -(n : ℤ))
          rw [ite_eq_right_iff.mpr fun h => absurd h hm_ne] at h0
          convert congr_arg (fun x => c m * (R : ℂ) ^ m * x) h0 using 1
          · congr 1
            refine intervalIntegral.integral_congr fun θ _ => ?_
            congr 2; push_cast; ring
          · simp
      have hint_neg : ∫ θ in (0 : ℝ)..(2 * π),
          g (R * Complex.exp (I * θ)) * Complex.exp (I * ((n : ℤ) : ℂ) * θ) = 0 := by
        rw [hterm_int (n : ℤ)]
        have hzero : ∀ m : ℕ, ∫ θ in (0 : ℝ)..(2 * π),
            c m * (R : ℂ) ^ m * Complex.exp (I * ((m : ℤ) + (n : ℤ) : ℂ) * θ) = 0 := by
          intro m
          rw [intervalIntegral.integral_const_mul]
          have hm_ne : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
          have hexp : (fun θ : ℝ => Complex.exp (I * ((m : ℤ) + (n : ℤ) : ℂ) * θ)) =
              fun θ : ℝ => Complex.exp (I * (((m : ℤ) + (n : ℤ) : ℤ) : ℂ) * θ) := by
            funext θ; congr 2; push_cast; ring
          rw [hexp, integral_cexp_int_mul_I ((m : ℤ) + (n : ℤ))]
          simp [hm_ne]
        simp_rw [hzero]
        exact tsum_zero
      have hint_conj : ∫ θ in (0 : ℝ)..(2 * π),
          starRingEnd ℂ (g (R * Complex.exp (I * θ))) *
            Complex.exp (I * ((-(n : ℤ) : ℤ) : ℂ) * θ) = 0 := by
        have hcont_g : Continuous (fun θ : ℝ => g (R * Complex.exp (I * θ))) :=
          hg.continuous.comp (continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
        have hcont_e : Continuous (fun θ : ℝ => Complex.exp (I * (n : ℤ) * θ)) :=
          Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
        have hconj_int : ∫ θ in (0 : ℝ)..(2 * π),
            starRingEnd ℂ (g (R * Complex.exp (I * θ)) * Complex.exp (I * (n : ℤ) * θ)) =
            starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * π),
              g (R * Complex.exp (I * θ)) * Complex.exp (I * (n : ℤ) * θ)) := by
          have hc := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
            (μ := volume) (Continuous.intervalIntegrable (hcont_g.mul hcont_e) 0 (2 * π))
          simpa using hc
        rw [hint_neg, map_zero] at hconj_int
        refine Eq.trans ?_ hconj_int
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [map_mul, ← Complex.exp_conj]
        congr 1
        congr 1
        push_cast
        simp [mul_comm, mul_left_comm]
      have hint_zero : ∫ θ in (0 : ℝ)..(2 * π), (g (R * Complex.exp (I * θ))).re = 0 := by
        have h0 : ∫ θ in (0 : ℝ)..(2 * π), g (R * Complex.exp (I * θ)) = 0 := by
          have h0' := hterm_int 0
          simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
            add_zero] at h0'
          rw [h0']
          have hzero : ∀ m : ℕ, ∫ θ in (0 : ℝ)..(2 * π),
              c m * (R : ℂ) ^ m * Complex.exp (I * ((m : ℤ) : ℂ) * θ) = 0 := by
            intro m
            rw [intervalIntegral.integral_const_mul]
            by_cases hm : m = 0
            · subst hm; simp [hc0]
            · have h0 := integral_cexp_int_mul_I (m : ℤ)
              rw [ite_eq_right_iff.mpr fun h => absurd h (Int.natCast_ne_zero.mpr hm)] at h0
              rw [h0, mul_zero]
          simp_rw [hzero]
          exact tsum_zero
        have hcont_g : Continuous (fun θ : ℝ => g (R * Complex.exp (I * θ))) :=
          hg.continuous.comp (continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
        have hre := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
          (Continuous.intervalIntegrable hcont_g 0 (2 * π))
        change (∫ θ in (0 : ℝ)..(2 * π), (g (R * Complex.exp (I * θ))).re) =
          (∫ θ in (0 : ℝ)..(2 * π), g (R * Complex.exp (I * θ))).re at hre
        rw [hre, h0, Complex.zero_re]
      have hint_re : ∫ θ in (0 : ℝ)..(2 * π),
          ((2 * (g (R * Complex.exp (I * θ))).re - 2 * M : ℝ) : ℂ) *
            Complex.exp (I * ((-(n : ℤ) : ℤ) : ℂ) * θ) =
          (2 * π : ℂ) * c n * (R : ℂ) ^ n := by
        have h1 : IntervalIntegrable
            (fun θ : ℝ => g (R * Complex.exp (I * θ)) *
              Complex.exp (I * ((-(n : ℤ) : ℤ) : ℂ) * θ))
            volume 0 (2 * π) :=
          Continuous.intervalIntegrable ((hg.continuous.comp (by fun_prop)).mul (by fun_prop)) 0 (2 * π)
        have h2 : IntervalIntegrable
            (fun θ : ℝ => starRingEnd ℂ (g (R * Complex.exp (I * θ))) *
              Complex.exp (I * ((-(n : ℤ) : ℤ) : ℂ) * θ))
            volume 0 (2 * π) :=
          Continuous.intervalIntegrable
            (((Complex.continuous_conj.comp (hg.continuous.comp (by fun_prop)))).mul (by fun_prop))
            0 (2 * π)
        have h3 : IntervalIntegrable
            (fun θ : ℝ => (2 * M : ℂ) * Complex.exp (I * ((-(n : ℤ) : ℤ) : ℂ) * θ))
            volume 0 (2 * π) :=
          Continuous.intervalIntegrable (by fun_prop) 0 (2 * π)
        have hadd := intervalIntegral.integral_add h1 h2
        rw [hint_pos, hint_conj, add_zero] at hadd
        have hM_int : ∫ θ in (0 : ℝ)..(2 * π),
            (2 * M : ℂ) * Complex.exp (I * ((-(n : ℤ) : ℤ) : ℂ) * θ) = 0 := by
          rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul_I (-(n : ℤ))]
          have hne0 : (-(n : ℤ)) ≠ 0 := by omega
          simp [hne0]
        have hsub := intervalIntegral.integral_sub (h1.add h2) h3
        rw [hadd, hM_int, sub_zero] at hsub
        refine Eq.trans ?_ hsub
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have hsum_conj : g (R * Complex.exp (I * θ)) +
            starRingEnd ℂ (g (R * Complex.exp (I * θ))) =
            (2 * (g (R * Complex.exp (I * θ))).re : ℂ) := by
          rw [Complex.add_conj]
          push_cast; ring
        push_cast
        rw [← hsum_conj]
        ring
      have hnorm_eq : ‖(2 * π : ℂ) * c n * (R : ℂ) ^ n‖ = (2 * π) * (‖c n‖ * R ^ n) := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
          show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        ring
      have hnorm_le : ‖∫ θ in (0 : ℝ)..(2 * π),
          ((2 * (g (R * Complex.exp (I * θ))).re - 2 * M : ℝ) : ℂ) *
            Complex.exp (I * ((-(n : ℤ) : ℤ) : ℂ) * θ)‖ ≤
          ∫ θ in (0 : ℝ)..(2 * π), (2 * M - 2 * (g (R * Complex.exp (I * θ))).re) := by
        have hpi : (0 : ℝ) ≤ 2 * π := by positivity
        refine (intervalIntegral.norm_integral_le_integral_norm hpi).trans_eq ?_
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [norm_mul, Complex.norm_real]
        have hnorm_exp : ‖Complex.exp (I * ((-(n : ℤ) : ℤ) : ℂ) * θ)‖ = 1 := by
          have : I * ((-(n : ℤ) : ℤ) : ℂ) * ↑θ = ((-(n : ℤ) : ℝ) * θ : ℝ) * I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hnorm_exp, mul_one, Real.norm_of_nonpos (by linarith [hre_le θ])]
        ring
      have h_rhs : ∫ θ in (0 : ℝ)..(2 * π), (2 * M - 2 * (g (R * Complex.exp (I * θ))).re) =
          4 * π * M := by
        have hi1 : IntervalIntegrable (fun _ : ℝ => 2 * M) volume 0 (2 * π) :=
          intervalIntegrable_const
        have hi2 : IntervalIntegrable (fun θ : ℝ => 2 * (g (R * Complex.exp (I * θ))).re)
            volume 0 (2 * π) :=
          Continuous.intervalIntegrable
            (continuous_const.mul (Complex.continuous_re.comp (hg.continuous.comp (by fun_prop))))
            0 (2 * π)
        rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, hint_zero, mul_zero, sub_zero, sub_zero, smul_eq_mul]
        ring
      have hfinal : (2 * π) * (‖c n‖ * R ^ n) ≤ 4 * π * M := by
        calc (2 * π) * (‖c n‖ * R ^ n)
            = ‖(2 * π : ℂ) * c n * (R : ℂ) ^ n‖ := hnorm_eq.symm
          _ = ‖∫ θ in (0 : ℝ)..(2 * π),
                ((2 * (g (R * Complex.exp (I * θ))).re - 2 * M : ℝ) : ℂ) *
                  Complex.exp (I * ((-(n : ℤ) : ℤ) : ℂ) * θ)‖ := by rw [hint_re]
          _ ≤ ∫ θ in (0 : ℝ)..(2 * π), (2 * M - 2 * (g (R * Complex.exp (I * θ))).re) := hnorm_le
          _ = 4 * π * M := h_rhs
      have hpi_pos : (0 : ℝ) < 2 * π := by positivity
      nlinarith
    by_contra hne0
    have hcn_pos : 0 < ‖c n‖ := norm_pos_iff.mpr hne0
    let R : ℝ := max 1 (4 * (|A| + |B| + 1) / ‖c n‖)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := by linarith
    have hbd := hR_bound R hR_pos
    have hM_le : max (A + B * R) 0 ≤ (|A| + |B| + 1) * R := by
      refine max_le ?_ (by positivity)
      calc A + B * R ≤ |A| + |B| * R := by
            linarith [le_abs_self A, mul_le_mul_of_nonneg_right (le_abs_self B) hR_pos.le]
        _ ≤ |A| * R + |B| * R := by
            gcongr; exact le_mul_of_one_le_right (abs_nonneg A) hR1
        _ ≤ (|A| + |B| + 1) * R := by nlinarith
    have hRn : R ^ 2 ≤ R ^ n := pow_le_pow_right₀ hR1 hn
    have h2 : ‖c n‖ * R ^ 2 ≤ 2 * (|A| + |B| + 1) * R := by
      calc ‖c n‖ * R ^ 2 ≤ ‖c n‖ * R ^ n := by gcongr
        _ ≤ 2 * max (A + B * R) 0 := hbd
        _ ≤ 2 * ((|A| + |B| + 1) * R) := by gcongr
        _ = 2 * (|A| + |B| + 1) * R := by ring
    have h3 : ‖c n‖ * R ≤ 2 * (|A| + |B| + 1) := by
      nlinarith
    have hR_ge : 4 * (|A| + |B| + 1) / ‖c n‖ ≤ R := le_max_right _ _
    have h4 : 4 * (|A| + |B| + 1) ≤ ‖c n‖ * R := by
      rw [div_le_iff₀ hcn_pos] at hR_ge
      nlinarith
    linarith [abs_nonneg A, abs_nonneg B]
  refine ⟨c 1, fun z => ?_⟩
  have hsum := (hc_val z).tsum_eq
  rw [← hsum, tsum_eq_single 1]
  · simp
  · intro n hn
    rcases n with _ | _ | n
    · simp [hc0]
    · exact absurd rfl hn
    · simp [hc_high (n + 2) (by omega)]

/-- **Raikov's theorem**:
If two independent `ℕ`-valued random variables with probability mass functions `p, q : ℕ → ℝ`
have a sum distributed as `Poisson(λ)` with `λ > 0`, then both `p` and `q` are Poisson
distributions with parameters `lam1, lam2 ≥ 0` satisfying `lam1 + lam2 = λ`. -/
theorem raikov_theorem (p q : ℕ → ℝ) (lam : ℝ)
    (hlam : 0 < lam)
    (hp_nonneg : ∀ n, 0 ≤ p n) (hq_nonneg : ∀ n, 0 ≤ q n)
    (hp_sum : ∑' n, p n = 1) (_hq_sum : ∑' n, q n = 1)
    (hconv : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), p k * q (n - k)) =
      Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) :
    ∃ lam1 lam2 : ℝ, 0 ≤ lam1 ∧ 0 ≤ lam2 ∧ lam1 + lam2 = lam ∧
      (∀ n : ℕ, p n = Real.exp (-lam1) * lam1 ^ n / (n.factorial : ℝ)) ∧
      (∀ n : ℕ, q n = Real.exp (-lam2) * lam2 ^ n / (n.factorial : ℝ)) := by
  have h0 := hconv 0
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one, div_one] at h0
  have hp0_pos : 0 < p 0 := by
    by_contra hle
    have hp00 : p 0 = 0 := le_antisymm (not_lt.mp hle) (hp_nonneg 0)
    rw [hp00, zero_mul] at h0
    exact (Real.exp_pos (-lam)).ne h0
  have hq0_pos : 0 < q 0 := by
    by_contra hle
    have hq00 : q 0 = 0 := le_antisymm (not_lt.mp hle) (hq_nonneg 0)
    rw [hq00, mul_zero] at h0
    exact (Real.exp_pos (-lam)).ne h0
  have hp_bound : ∀ n : ℕ, p n ≤ (Real.exp (-lam) / q 0) * (lam ^ n / (n.factorial : ℝ)) := by
    intro n
    have hle : p n * q 0 ≤ ∑ k ∈ Finset.range (n + 1), p k * q (n - k) := by
      have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
      simpa [Nat.sub_self] using Finset.single_le_sum (f := fun k => p k * q (n - k))
        (fun k _ => mul_nonneg (hp_nonneg k) (hq_nonneg (n - k))) hmem
    rw [hconv n] at hle
    calc p n = (p n * q 0) / q 0 := (mul_div_cancel_right₀ _ hq0_pos.ne').symm
      _ ≤ (Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) / q 0 :=
          div_le_div_of_nonneg_right hle hq0_pos.le
      _ = (Real.exp (-lam) / q 0) * (lam ^ n / (n.factorial : ℝ)) := by ring
  have hq_bound : ∀ n : ℕ, q n ≤ (Real.exp (-lam) / p 0) * (lam ^ n / (n.factorial : ℝ)) := by
    intro n
    have hle : p 0 * q n ≤ ∑ k ∈ Finset.range (n + 1), p k * q (n - k) := by
      have hmem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
      simpa using Finset.single_le_sum (f := fun k => p k * q (n - k))
        (fun k _ => mul_nonneg (hp_nonneg k) (hq_nonneg (n - k))) hmem
    rw [hconv n] at hle
    calc q n = (p 0 * q n) / p 0 := (mul_div_cancel_left₀ _ hp0_pos.ne').symm
      _ ≤ (Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) / p 0 :=
          div_le_div_of_nonneg_right hle hp0_pos.le
      _ = (Real.exp (-lam) / p 0) * (lam ^ n / (n.factorial : ℝ)) := by ring
  let P : ℂ → ℂ := fun z => ∑' n : ℕ, (p n : ℂ) * z ^ n
  let Q : ℂ → ℂ := fun z => ∑' n : ℕ, (q n : ℂ) * z ^ n
  have hP_summable : ∀ z : ℂ, Summable (fun n : ℕ => (p n : ℂ) * z ^ n) := by
    intro z
    refine Summable.of_norm_bounded (g := fun n : ℕ =>
      (Real.exp (-lam) / q 0) * ((lam * ‖z‖) ^ n / (n.factorial : ℝ))) ?_ ?_
    · exact (Real.summable_pow_div_factorial (lam * ‖z‖)).mul_left _
    · intro n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hp_nonneg n), mul_pow]
      calc p n * ‖z‖ ^ n
          ≤ ((Real.exp (-lam) / q 0) * (lam ^ n / (n.factorial : ℝ))) * ‖z‖ ^ n := by
              gcongr; exact hp_bound n
        _ = (Real.exp (-lam) / q 0) * (lam ^ n * ‖z‖ ^ n / (n.factorial : ℝ)) := by ring
  have hQ_summable : ∀ z : ℂ, Summable (fun n : ℕ => (q n : ℂ) * z ^ n) := by
    intro z
    refine Summable.of_norm_bounded (g := fun n : ℕ =>
      (Real.exp (-lam) / p 0) * ((lam * ‖z‖) ^ n / (n.factorial : ℝ))) ?_ ?_
    · exact (Real.summable_pow_div_factorial (lam * ‖z‖)).mul_left _
    · intro n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hq_nonneg n), mul_pow]
      calc q n * ‖z‖ ^ n
          ≤ ((Real.exp (-lam) / p 0) * (lam ^ n / (n.factorial : ℝ))) * ‖z‖ ^ n := by
              gcongr; exact hq_bound n
        _ = (Real.exp (-lam) / p 0) * (lam ^ n * ‖z‖ ^ n / (n.factorial : ℝ)) := by ring
  have hP_diff : Differentiable ℂ P := by
    refine fun z => (hasDerivAt_powerSeries (fun n => (p n : ℂ)) ?_ z).differentiableAt
    intro R hR
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((Real.summable_pow_div_factorial (lam * R)).mul_left ((Real.exp (-lam) / q 0) * lam))
    rw [Complex.norm_real, Real.norm_of_nonneg (hp_nonneg (n + 1))]
    have hle := hp_bound (n + 1)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ'] at hle
    calc (n + 1 : ℝ) * p (n + 1) * R ^ n
        ≤ (n + 1 : ℝ) * ((Real.exp (-lam) / q 0) *
            (lam * lam ^ n / (((n : ℝ) + 1) * (n.factorial : ℝ)))) * R ^ n := by gcongr
      _ = (Real.exp (-lam) / q 0) * lam * ((lam * R) ^ n / (n.factorial : ℝ)) := by
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          rw [mul_pow]; field_simp
  have hPQ : ∀ z : ℂ, P z * Q z = Complex.exp (lam * (z - 1)) := by
    intro z
    have hmul := (hP_summable z).hasSum.mul (hQ_summable z).hasSum
    have htsum_eq : P z * Q z =
        ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          ((p k : ℂ) * z ^ k) * ((q (n - k) : ℂ) * z ^ (n - k)) :=
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
        (hP_summable z).norm (hQ_summable z).norm
    rw [htsum_eq]
    have hterm : ∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 1), ((p k : ℂ) * z ^ k) * ((q (n - k) : ℂ) * z ^ (n - k))) =
        (Complex.exp (-lam) * ((lam * z) ^ n / (n.factorial : ℂ))) := by
      intro n
      have h1 : ∀ k ∈ Finset.range (n + 1),
          ((p k : ℂ) * z ^ k) * ((q (n - k) : ℂ) * z ^ (n - k)) =
          ((p k * q (n - k) : ℝ) : ℂ) * z ^ n := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc ((p k : ℂ) * z ^ k) * ((q (n - k) : ℂ) * z ^ (n - k))
            = ((p k : ℂ) * (q (n - k) : ℂ)) * (z ^ k * z ^ (n - k)) := by ring
          _ = ((p k * q (n - k) : ℝ) : ℂ) * z ^ (k + (n - k)) := by
              rw [← Complex.ofReal_mul, pow_add]
          _ = ((p k * q (n - k) : ℝ) : ℂ) * z ^ n := by
              rw [Nat.add_sub_cancel' hkn]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
      have hconvC : (∑ k ∈ Finset.range (n + 1), ((p k * q (n - k) : ℝ) : ℂ)) =
          ((Real.exp (-lam) * lam ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sum, hconv n]
      rw [hconvC]
      push_cast
      rw [mul_pow]
      ring
    simp_rw [hterm, _root_.tsum_mul_left]
    have hexp_sum : (∑' n : ℕ, (lam * z) ^ n / (n.factorial : ℂ)) = Complex.exp (lam * z) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [hexp_sum, ← Complex.exp_add]
    congr 1
    ring
  have hP_ne : ∀ z : ℂ, P z ≠ 0 := by
    intro z hPz
    have h0 := hPQ z
    rw [hPz, zero_mul] at h0
    exact Complex.exp_ne_zero _ h0.symm
  obtain ⟨g, hg_diff, hg0, hg_eq⟩ := exists_log_of_entire_ne_zero P hP_diff hP_ne
  have hP_norm_bound : ∀ z : ℂ, ‖P z‖ ≤ (Real.exp (-lam) / q 0) * Real.exp (lam * ‖z‖) := by
    intro z
    calc ‖P z‖ ≤ ∑' n : ℕ, ‖(p n : ℂ) * z ^ n‖ :=
          norm_tsum_le_tsum_norm (hP_summable z).norm
      _ ≤ ∑' n : ℕ, (Real.exp (-lam) / q 0) * ((lam * ‖z‖) ^ n / (n.factorial : ℝ)) := by
          refine Summable.tsum_le_tsum (fun n => ?_) (hP_summable z).norm
            ((Real.summable_pow_div_factorial (lam * ‖z‖)).mul_left _)
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hp_nonneg n), mul_pow]
          calc p n * ‖z‖ ^ n
              ≤ ((Real.exp (-lam) / q 0) * (lam ^ n / (n.factorial : ℝ))) * ‖z‖ ^ n := by
                  gcongr; exact hp_bound n
            _ = (Real.exp (-lam) / q 0) * (lam ^ n * ‖z‖ ^ n / (n.factorial : ℝ)) := by ring
      _ = (Real.exp (-lam) / q 0) * ∑' n : ℕ, (lam * ‖z‖) ^ n / (n.factorial : ℝ) :=
          tsum_mul_left
      _ = (Real.exp (-lam) / q 0) * Real.exp (lam * ‖z‖) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hP0 : P 0 = (p 0 : ℂ) := by
    simp only [P]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      rcases n with _ | n
      · exact absurd rfl hn
      · simp
  have hg_re_le : ∀ z : ℂ, (g z).re ≤ Real.log (Real.exp (-lam) / (p 0 * q 0)) + lam * ‖z‖ := by
    intro z
    have hnorm : ‖P z‖ = p 0 * Real.exp (g z).re := by
      rw [hg_eq z, hP0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nonneg 0),
        Complex.norm_exp]
    have hexp_le : Real.exp (g z).re ≤ (Real.exp (-lam) / (p 0 * q 0)) * Real.exp (lam * ‖z‖) := by
      have h1 := hP_norm_bound z
      rw [hnorm] at h1
      calc Real.exp (g z).re = (p 0 * Real.exp (g z).re) / p 0 := by
            field_simp [hp0_pos.ne']
        _ ≤ ((Real.exp (-lam) / q 0) * Real.exp (lam * ‖z‖)) / p 0 := by
            gcongr
        _ = (Real.exp (-lam) / (p 0 * q 0)) * Real.exp (lam * ‖z‖) := by
            field_simp [hp0_pos.ne', hq0_pos.ne']
    have hpos_const : 0 < Real.exp (-lam) / (p 0 * q 0) := by
      exact div_pos (Real.exp_pos _) (mul_pos hp0_pos hq0_pos)
    calc (g z).re = Real.log (Real.exp (g z).re) := (Real.log_exp _).symm
      _ ≤ Real.log ((Real.exp (-lam) / (p 0 * q 0)) * Real.exp (lam * ‖z‖)) :=
          Real.log_le_log (Real.exp_pos _) hexp_le
      _ = Real.log (Real.exp (-lam) / (p 0 * q 0)) + lam * ‖z‖ := by
          rw [Real.log_mul hpos_const.ne' (Real.exp_pos _).ne', Real.log_exp]
  obtain ⟨c₁, hc₁⟩ := affine_of_entire_re_le g hg_diff hg0
    (Real.log (Real.exp (-lam) / (p 0 * q 0))) lam hg_re_le
  have hP_exp : ∀ z : ℂ, P z = (p 0 : ℂ) * Complex.exp (c₁ * z) := by
    intro z
    rw [hg_eq z, hP0, hc₁ z]
  have hp_taylor : ∀ n : ℕ, (p n : ℂ) = (p 0 : ℂ) * c₁ ^ n / (n.factorial : ℂ) := by
    intro n
    have hP_series : HasFPowerSeriesOnBall P
        (fun m => ContinuousMultilinearMap.mkPiRing ℂ (Fin m) (p m : ℂ)) 0 ⊤ :=
      { r_le := (FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => by
          have hsum := (hP_summable (r : ℂ)).norm
          refine hsum.congr fun m => ?_
          simp [ContinuousMultilinearMap.norm_mkPiRing, Real.norm_of_nonneg (hp_nonneg m)]).ge
        r_pos := bot_lt_top
        hasSum := fun {z} _ => by
          rw [zero_add]
          refine (hP_summable z).hasSum.congr_fun fun m => ?_
          rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin,
            smul_eq_mul, mul_comm] }
    have hexp_series : HasFPowerSeriesOnBall (fun z : ℂ => (p 0 : ℂ) * Complex.exp (c₁ * z))
        (fun m => ContinuousMultilinearMap.mkPiRing ℂ (Fin m)
          ((p 0 : ℂ) * c₁ ^ m / (m.factorial : ℂ))) 0 ⊤ :=
      { r_le := (FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => by
          have hsum : Summable (fun m : ℕ =>
              ‖(p 0 : ℂ)‖ * ((‖c₁‖ * (r : ℝ)) ^ m / (m.factorial : ℝ))) :=
            (Real.summable_pow_div_factorial (‖c₁‖ * (r : ℝ))).mul_left _
          refine hsum.congr fun m => ?_
          rw [ContinuousMultilinearMap.norm_mkPiRing, norm_div, norm_mul, norm_pow,
            Complex.norm_natCast, mul_pow]
          ring).ge
        r_pos := bot_lt_top
        hasSum := fun {z} _ => by
          rw [zero_add]
          have hexp_has : HasSum (fun m : ℕ => (c₁ * z) ^ m / (m.factorial : ℂ))
              (Complex.exp (c₁ * z)) := by
            rw [Complex.exp_eq_exp_ℂ]
            exact NormedSpace.expSeries_div_hasSum_exp (c₁ * z)
          have hmul_has := hexp_has.const_smul (p 0 : ℂ)
          refine hmul_has.congr_fun fun m => ?_
          rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin,
            smul_eq_mul, smul_eq_mul, mul_pow]
          ring }
    have heq_series : HasFPowerSeriesOnBall P
        (fun m => ContinuousMultilinearMap.mkPiRing ℂ (Fin m)
          ((p 0 : ℂ) * c₁ ^ m / (m.factorial : ℂ))) 0 ⊤ :=
      hexp_series.congr fun {z} _ => (hP_exp z).symm
    have hcoeff_eq := hP_series.hasFPowerSeriesAt.eq_formalMultilinearSeries
      heq_series.hasFPowerSeriesAt
    have hn := congr_fun hcoeff_eq n
    have hn1 := congr_arg (fun f => f (fun _ => (1 : ℂ))) hn
    simpa [ContinuousMultilinearMap.mkPiRing_apply] using hn1
  have hc1_eq : c₁ = ((p 1 / p 0 : ℝ) : ℂ) := by
    have h1 := hp_taylor 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    have hp0C : (p 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0_pos.ne'
    push_cast
    rw [h1]
    field_simp [hp0C]
  let lam1 : ℝ := p 1 / p 0
  have hlam1_nonneg : 0 ≤ lam1 := div_nonneg (hp_nonneg 1) hp0_pos.le
  have hP1 : P 1 = 1 := by
    have hp_sum_C : (∑' n : ℕ, (p n : ℂ)) = 1 := by
      rw [← Complex.ofReal_tsum, hp_sum, Complex.ofReal_one]
    simpa [P] using hp_sum_C
  have hp0_eq : p 0 = Real.exp (-lam1) := by
    have h1 := hP_exp 1
    rw [hP1, hc1_eq, mul_one, ← Complex.ofReal_exp] at h1
    have h1' : (1 : ℝ) = p 0 * Real.exp lam1 := by
      rw [← Complex.ofReal_mul] at h1
      exact Complex.ofReal_injective h1
    rw [Real.exp_neg]
    exact eq_inv_of_mul_eq_one_left (by linarith)
  have hp_final : ∀ n : ℕ, p n = Real.exp (-lam1) * lam1 ^ n / (n.factorial : ℝ) := by
    intro n
    have hn := hp_taylor n
    rw [hc1_eq, show (p 1 / p 0 : ℝ) = lam1 from rfl, hp0_eq] at hn
    exact Complex.ofReal_injective (by
      have : ((Real.exp (-lam1) * lam1 ^ n / (n.factorial : ℝ) : ℝ) : ℂ) =
          ↑(Real.exp (-lam1)) * ↑lam1 ^ n / ↑n.factorial := by push_cast; rfl
      rw [this]
      exact hn)
  have hP_poisson : ∀ z : ℂ, P z = Complex.exp ((lam1 : ℂ) * (z - 1)) := by
    intro z
    rw [hP_exp z, hp0_eq, hc1_eq, show (p 1 / p 0 : ℝ) = lam1 from rfl,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  let lam2 : ℝ := lam - lam1
  have hQ_poisson : ∀ z : ℂ, Q z = Complex.exp ((lam2 : ℂ) * (z - 1)) := by
    intro z
    have h := hPQ z
    rw [hP_poisson z] at h
    have hmul : Complex.exp ((lam1 : ℂ) * (z - 1)) * Q z =
        Complex.exp ((lam1 : ℂ) * (z - 1)) * Complex.exp ((lam2 : ℂ) * (z - 1)) := by
      rw [h, ← Complex.exp_add]
      congr 1
      push_cast [lam2]
      ring
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hmul
  have hq_final : ∀ n : ℕ, q n = Real.exp (-lam2) * lam2 ^ n / (n.factorial : ℝ) := by
    intro n
    have hQ_series : HasFPowerSeriesOnBall Q
        (fun m => ContinuousMultilinearMap.mkPiRing ℂ (Fin m) (q m : ℂ)) 0 ⊤ :=
      { r_le := (FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => by
          have hsum := (hQ_summable (r : ℂ)).norm
          refine hsum.congr fun m => ?_
          simp [ContinuousMultilinearMap.norm_mkPiRing, Real.norm_of_nonneg (hq_nonneg m)]).ge
        r_pos := bot_lt_top
        hasSum := fun {z} _ => by
          rw [zero_add]
          refine (hQ_summable z).hasSum.congr_fun fun m => ?_
          rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin,
            smul_eq_mul, mul_comm] }
    have hexp_series : HasFPowerSeriesOnBall (fun z : ℂ => Complex.exp ((lam2 : ℂ) * (z - 1)))
        (fun m => ContinuousMultilinearMap.mkPiRing ℂ (Fin m)
          ((Real.exp (-lam2) * lam2 ^ m / (m.factorial : ℝ) : ℝ) : ℂ)) 0 ⊤ :=
      { r_le := (FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => by
          have hsum : Summable (fun m : ℕ =>
              Real.exp (-lam2) * ((|lam2| * (r : ℝ)) ^ m / (m.factorial : ℝ))) :=
            (Real.summable_pow_div_factorial (|lam2| * (r : ℝ))).mul_left _
          refine hsum.congr fun m => ?_
          rw [ContinuousMultilinearMap.norm_mkPiRing, Complex.norm_real,
            Real.norm_eq_abs, abs_div, abs_mul,
            abs_of_pos (Real.exp_pos _), abs_pow]
          have hfac : |(m.factorial : ℝ)| = (m.factorial : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg m.factorial)
          rw [hfac, mul_pow]
          ring).ge
        r_pos := bot_lt_top
        hasSum := fun {z} _ => by
          rw [zero_add]
          have hexp_has : HasSum (fun m : ℕ => ((lam2 : ℂ) * z) ^ m / (m.factorial : ℂ))
              (Complex.exp ((lam2 : ℂ) * z)) := by
            rw [Complex.exp_eq_exp_ℂ]
            exact NormedSpace.expSeries_div_hasSum_exp ((lam2 : ℂ) * z)
          have hmul_has := hexp_has.const_smul (Complex.exp (-(lam2 : ℂ)))
          have hcexp : Complex.exp (-(lam2 : ℂ)) * Complex.exp ((lam2 : ℂ) * z) =
              Complex.exp ((lam2 : ℂ) * (z - 1)) := by
            rw [← Complex.exp_add]
            congr 1
            ring
          rw [← hcexp]
          refine hmul_has.congr_fun fun m => ?_
          rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin,
            smul_eq_mul, smul_eq_mul, mul_pow]
          push_cast
          ring }
    have heq_series : HasFPowerSeriesOnBall Q
        (fun m => ContinuousMultilinearMap.mkPiRing ℂ (Fin m)
          ((Real.exp (-lam2) * lam2 ^ m / (m.factorial : ℝ) : ℝ) : ℂ)) 0 ⊤ :=
      hexp_series.congr fun {z} _ => (hQ_poisson z).symm
    have hcoeff_eq := hQ_series.hasFPowerSeriesAt.eq_formalMultilinearSeries
      heq_series.hasFPowerSeriesAt
    have hn := congr_arg (fun f => f (fun _ => (1 : ℂ))) (congr_fun hcoeff_eq n)
    simp only [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin,
      one_pow, smul_eq_mul, one_mul] at hn
    exact Complex.ofReal_injective hn
  have hlam2_nonneg : 0 ≤ lam2 := by
    have hq1 := hq_final 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hq1
    have hprod : 0 ≤ Real.exp (-lam2) * lam2 := hq1 ▸ hq_nonneg 1
    exact (mul_nonneg_iff_of_pos_left (Real.exp_pos (-lam2))).mp hprod
  exact ⟨lam1, lam2, hlam1_nonneg, hlam2_nonneg, by ring, hp_final, hq_final⟩

end RaikovTheorem
