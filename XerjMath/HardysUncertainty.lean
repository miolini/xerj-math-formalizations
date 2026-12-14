module

public import Mathlib

public section

/-!
# Hardy's Uncertainty Principle (Q4455037)

We formalize Hardy's uncertainty principle for the Fourier transform on `ℝ`:

If `f : ℝ → ℂ` is measurable, `a > 0`, `b > 0` with `a * b > 1`, and for some `C : ℝ`,
- `‖f x‖ ≤ C * Real.exp (-Real.pi * a * x ^ 2)` for all `x : ℝ`, and
- `‖∫ x : ℝ, f x * Complex.exp (-2 * Real.pi * Complex.I * x * ξ)‖ ≤ C * Real.exp (-Real.pi * b * ξ ^ 2)`
  for all `ξ : ℝ`,
then `f =ᵐ[MeasureTheory.volume] 0`.
-/

namespace HardysUncertainty

open Filter Topology Complex MeasureTheory

/-- An entire function of exponential type `A ≥ 0` that decays on `[0, ∞)` at rate `B > A`
is identically zero. -/
theorem entire_eq_zero_of_exp_type_and_decay {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {A B C C₁ : ℝ} (hA : 0 ≤ A) (hAB : A < B) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (h_growth : ∀ w : ℂ, ‖g w‖ ≤ C₁ * Real.exp (A * ‖w‖))
    (h_decay : ∀ x : ℝ, 0 ≤ x → ‖g x‖ ≤ C * Real.exp (-B * x)) :
    g = 0 := by
  let M : ℝ := max C C₁
  have hM : 0 ≤ M := le_trans hC (le_max_left _ _)
  -- Step 1: Show `g (y * I)` has superexponential decay as `y → +∞`.
  have h_imag_decay : ∀ n : ℕ, Tendsto (fun y : ℝ => Real.exp (n * y) * ‖g (y * I)‖)
      atTop (𝓝 0) := by
    intro n
    have hε_ev : ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi / 2 ∧
        ((n : ℝ) + 1) * Real.sin ε ≤ B * Real.cos ε - A := by
      have h_lim : Tendsto (fun ε : ℝ => B * Real.cos ε - A - ((n : ℝ) + 1) * Real.sin ε)
          (𝓝[>] 0) (𝓝 (B - A)) := by
        have hcont : Continuous (fun ε : ℝ => B * Real.cos ε - A - ((n : ℝ) + 1) * Real.sin ε) := by
          fun_prop
        have h0 : B * Real.cos 0 - A - ((n : ℝ) + 1) * Real.sin 0 = B - A := by simp
        rw [← h0]
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < Real.pi / 2 :=
        nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_div_two_pos)
      have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < B * Real.cos ε - A - ((n : ℝ) + 1) * Real.sin ε :=
        h_lim.eventually (lt_mem_nhds (sub_pos.mpr hAB))
      obtain ⟨ε, ⟨hε_lt, hε_ineq⟩, hε_pos⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
      exact ⟨ε, hε_pos, hε_lt, by linarith⟩
    obtain ⟨ε, hε_pos, hε_lt, hε_ineq⟩ := hε_ev
    have hsin_pos : 0 < Real.sin ε :=
      Real.sin_pos_of_pos_of_lt_pi hε_pos (hε_lt.trans (half_lt_self Real.pi_pos))
    let u : ℝ := -B
    let v : ℝ := (B * Real.cos ε - A) / Real.sin ε
    have hv_ge : (n : ℝ) + 1 ≤ v := by
      rw [le_div_iff₀ hsin_pos]
      exact hε_ineq
    let Φ : ℂ → ℂ := fun ζ =>
      g (Complex.exp ζ) * Complex.exp (-((u : ℂ) + (v : ℂ) * I) * Complex.exp ζ)
    have hΦ_diff : Differentiable ℂ Φ :=
      (hg.comp differentiable_exp).mul (differentiable_exp.comp (differentiable_const _ |>.mul differentiable_exp))
    have hb_pos : 0 < Real.pi - ε := by linarith [Real.pi_pos]
    have hΦ_strip : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ Real.pi - ε → ‖Φ ζ‖ ≤ M := by
      intro ζ hζ0 hζb
      refine PhragmenLindelof.horizontal_strip hΦ_diff.diffContOnCl ?_ ?_ ?_ hζ0 hζb
      · let c_exp : ℝ := (1 + Real.pi / (Real.pi - ε)) / 2
        have hc_gt1 : 1 < c_exp := by
          have h1 : 1 < Real.pi / (Real.pi - ε) := (one_lt_div hb_pos).mpr (by linarith)
          dsimp only [c_exp]; linarith
        have hc_lt : c_exp < Real.pi / (Real.pi - ε) := by
          have h1 : 1 < Real.pi / (Real.pi - ε) := (one_lt_div hb_pos).mpr (by linarith)
          dsimp only [c_exp]; linarith
        refine ⟨c_exp, by simpa using hc_lt, A + ‖(u : ℂ) + (v : ℂ) * I‖ + 1,
          Asymptotics.IsBigO.of_bound (max C₁ 1) ?_⟩
        filter_upwards with z
        rw [Real.norm_eq_abs, Real.abs_exp]
        have h_exp_norm : ‖Complex.exp z‖ = Real.exp z.re := Complex.norm_exp z
        have h1 : ‖g (Complex.exp z)‖ ≤ C₁ * Real.exp (A * Real.exp z.re) := by
          simpa [h_exp_norm] using h_growth (Complex.exp z)
        have h2 : ‖Complex.exp (-((u : ℂ) + (v : ℂ) * I) * Complex.exp z)‖ ≤
            Real.exp (‖(u : ℂ) + (v : ℂ) * I‖ * Real.exp z.re) := by
          rw [Complex.norm_exp]
          gcongr
          calc (-((u : ℂ) + (v : ℂ) * I) * Complex.exp z).re
              ≤ ‖-((u : ℂ) + (v : ℂ) * I) * Complex.exp z‖ := Complex.re_le_norm _
            _ = ‖(u : ℂ) + (v : ℂ) * I‖ * Real.exp z.re := by
                rw [norm_mul, norm_neg, h_exp_norm]
        have h3 : Real.exp z.re ≤ Real.exp (c_exp * |z.re|) := by
          gcongr
          calc z.re ≤ |z.re| := le_abs_self _
            _ = 1 * |z.re| := (one_mul _).symm
            _ ≤ c_exp * |z.re| := mul_le_mul_of_nonneg_right hc_gt1.le (abs_nonneg _)
        have hexp_le : (A + ‖(u : ℂ) + (v : ℂ) * I‖) * Real.exp z.re ≤
            (A + ‖(u : ℂ) + (v : ℂ) * I‖ + 1) * Real.exp (c_exp * |z.re|) :=
          mul_le_mul (by linarith) h3 (Real.exp_pos _).le (by positivity)
        calc ‖Φ z‖ = ‖g (Complex.exp z)‖ * ‖Complex.exp (-((u : ℂ) + (v : ℂ) * I) * Complex.exp z)‖ :=
              norm_mul _ _
          _ ≤ (C₁ * Real.exp (A * Real.exp z.re)) *
                Real.exp (‖(u : ℂ) + (v : ℂ) * I‖ * Real.exp z.re) := by gcongr
          _ = C₁ * Real.exp ((A + ‖(u : ℂ) + (v : ℂ) * I‖) * Real.exp z.re) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ max C₁ 1 * Real.exp ((A + ‖(u : ℂ) + (v : ℂ) * I‖ + 1) * Real.exp (c_exp * |z.re|)) :=
              mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hexp_le)
                (Real.exp_pos _).le (le_trans zero_le_one (le_max_right _ _))
      · intro z hz
        have hze : Complex.exp z = (Real.exp z.re : ℂ) := by
          rw [← Complex.re_add_im z, hz]
          simp [← Complex.ofReal_exp]
        have h_re_eq : (-((u : ℂ) + (v : ℂ) * I) * (Real.exp z.re : ℂ)).re = B * Real.exp z.re := by
          simp only [u, neg_mul, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
            mul_one, neg_neg]
        calc ‖Φ z‖ = ‖g (Real.exp z.re : ℂ)‖ * Real.exp ((-((u : ℂ) + (v : ℂ) * I) * (Real.exp z.re : ℂ)).re) := by
              simp only [Φ, hze, norm_mul, Complex.norm_exp]
          _ = ‖g (Real.exp z.re : ℂ)‖ * Real.exp (B * Real.exp z.re) := by rw [h_re_eq]
          _ ≤ (C * Real.exp (-B * Real.exp z.re)) * Real.exp (B * Real.exp z.re) := by
              gcongr
              exact h_decay (Real.exp z.re) (Real.exp_pos _).le
          _ = C := by
              rw [mul_assoc, ← Real.exp_add]
              simp
          _ ≤ M := le_max_left _ _
      · intro z hz
        have hze : Complex.exp z = (Real.exp z.re : ℂ) * (-Real.cos ε + Real.sin ε * I) := by
          rw [← Complex.re_add_im z, hz, Complex.exp_add, ← Complex.ofReal_exp,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp [Real.cos_pi_sub, Real.sin_pi_sub]
        have h_norm_e : ‖Complex.exp z‖ = Real.exp z.re := Complex.norm_exp z
        have h_re_eq : (-((u : ℂ) + (v : ℂ) * I) * Complex.exp z).re = -A * Real.exp z.re := by
          rw [hze]
          have h1 : (-((u : ℂ) + (v : ℂ) * I) * ((Real.exp z.re : ℂ) * (-Real.cos ε + Real.sin ε * I))).re =
              Real.exp z.re * (u * Real.cos ε + v * Real.sin ε) := by
            simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.mul_im,
              Complex.add_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
              Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
            ring
          rw [h1]
          have h2 : u * Real.cos ε + v * Real.sin ε = -A := by
            dsimp only [u, v]
            field_simp [hsin_pos.ne']
            ring
          rw [h2]; ring
        calc ‖Φ z‖ = ‖g (Complex.exp z)‖ * Real.exp ((-((u : ℂ) + (v : ℂ) * I) * Complex.exp z).re) := by
              simp only [Φ, norm_mul, Complex.norm_exp]
          _ ≤ (C₁ * Real.exp (A * Real.exp z.re)) * Real.exp (-A * Real.exp z.re) := by
              rw [h_re_eq]
              gcongr
              simpa [h_norm_e] using h_growth (Complex.exp z)
          _ = C₁ := by
              rw [mul_assoc, ← Real.exp_add]
              simp
          _ ≤ M := le_max_right _ _
    have h_bound_y : ∀ y : ℝ, 0 < y → ‖g (y * I)‖ ≤ M * Real.exp (-v * y) := by
      intro y hy
      let ζ : ℂ := Real.log y + (Real.pi / 2 : ℝ) * I
      have hζ0 : 0 ≤ ζ.im := by simp [ζ]; positivity
      have hζb : ζ.im ≤ Real.pi - ε := by simp [ζ]; linarith [hε_lt]
      have hΦ_le := hΦ_strip ζ hζ0 hζb
      have hζ_exp : Complex.exp ζ = (y : ℂ) * I := by
        dsimp only [ζ]
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hy]
        push_cast
        rw [Complex.exp_pi_div_two_mul_I]
      have h_re_eq : (-((u : ℂ) + (v : ℂ) * I) * ((y : ℂ) * I)).re = v * y := by
        simp [Complex.mul_re, Complex.add_re]
      have hΦ_norm : ‖Φ ζ‖ = ‖g ((y : ℂ) * I)‖ * Real.exp (v * y) := by
        simp only [Φ, hζ_exp, norm_mul, Complex.norm_exp, h_re_eq]
      rw [hΦ_norm] at hΦ_le
      calc ‖g ((y : ℂ) * I)‖ = (‖g ((y : ℂ) * I)‖ * Real.exp (v * y)) * Real.exp (-v * y) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ M * Real.exp (-v * y) := by gcongr
    have h_tend_zero : Tendsto (fun y : ℝ => M * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend_zero ?_ ?_
    · filter_upwards with y; positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      calc Real.exp (n * y) * ‖g (y * I)‖ ≤ Real.exp (n * y) * (M * Real.exp (-v * y)) := by
            gcongr; exact h_bound_y y hy
        _ = M * Real.exp ((n - v) * y) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ M * Real.exp (-y) := by
            gcongr
            nlinarith
  -- Step 2: Apply `PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay`
  -- to `H z = g (I * z) * Complex.exp (I * A * z)`.
  let H : ℂ → ℂ := fun z => g (I * z) * Complex.exp (I * (A : ℂ) * z)
  have hH_diff : Differentiable ℂ H :=
    (hg.comp (differentiable_const I |>.mul differentiable_id)).mul
      (differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id))
  have hH_zero : Set.EqOn H 0 {z : ℂ | 0 ≤ z.re} := by
    refine PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay
      hH_diff.diffContOnCl ?_ ?_ ?_
    · refine ⟨1, one_lt_two, 2 * A, Asymptotics.IsBigO.of_bound (max C₁ 1) ?_⟩
      filter_upwards [(eventually_cobounded_le_norm 1).filter_mono inf_le_left] with z hz
      rw [Real.norm_eq_abs, Real.abs_exp]
      have h1 : ‖g (I * z)‖ ≤ C₁ * Real.exp (A * ‖z‖) := by
        simpa [norm_mul, Complex.norm_I, one_mul] using h_growth (I * z)
      have h2 : ‖Complex.exp (I * (A : ℂ) * z)‖ ≤ Real.exp (A * ‖z‖) := by
        rw [Complex.norm_exp]
        gcongr
        calc (I * (A : ℂ) * z).re ≤ ‖I * (A : ℂ) * z‖ := Complex.re_le_norm _
          _ = A * ‖z‖ := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_of_nonneg hA]
      calc ‖H z‖ = ‖g (I * z)‖ * ‖Complex.exp (I * (A : ℂ) * z)‖ := norm_mul _ _
        _ ≤ (C₁ * Real.exp (A * ‖z‖)) * Real.exp (A * ‖z‖) := by gcongr
        _ = C₁ * Real.exp (2 * A * (‖z‖ ^ (1 : ℝ))) := by
            rw [Real.rpow_one, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ max C₁ 1 * Real.exp (2 * A * (‖z‖ ^ (1 : ℝ))) := by
            gcongr; exact le_max_left _ _
    · intro n
      refine (h_imag_decay n).congr' ?_
      filter_upwards with y
      have h_exp_norm : ‖Complex.exp (I * (A : ℂ) * (y : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re]
      simp only [H, norm_mul, h_exp_norm, mul_one, Real.exp_natCast_mul]
      rw [mul_comm I (y : ℂ)]
    · refine ⟨M, fun y => ?_⟩
      have h_iz : I * ((y : ℂ) * I) = (-y : ℂ) := by
        calc I * ((y : ℂ) * I) = (y : ℂ) * (I * I) := by ring
          _ = -(y : ℂ) := by rw [I_mul_I]; ring
      have h_re_exp : (I * (A : ℂ) * ((y : ℂ) * I)).re = -A * y := by
        rw [show I * (A : ℂ) * ((y : ℂ) * I) = -((A * y : ℝ) : ℂ) by
          push_cast; calc I * (A : ℂ) * ((y : ℂ) * I) = (A : ℂ) * (y : ℂ) * (I * I) := by ring
            _ = -((A : ℂ) * (y : ℂ)) := by rw [I_mul_I]; ring]
        simp
      have h_norm_exp : ‖Complex.exp (I * (A : ℂ) * ((y : ℂ) * I))‖ = Real.exp (-A * y) := by
        rw [Complex.norm_exp, h_re_exp]
      rw [show ‖H ((y : ℂ) * I)‖ = ‖g (-y : ℂ)‖ * Real.exp (-A * y) by
        simp [H, h_iz, h_norm_exp]]
      by_cases hy : 0 ≤ y
      · calc ‖g (-y : ℂ)‖ * Real.exp (-A * y)
            ≤ (C₁ * Real.exp (A * ‖(-y : ℂ)‖)) * Real.exp (-A * y) := by
              gcongr; exact h_growth (-y : ℂ)
          _ = C₁ := by
              rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hy, mul_assoc, ← Real.exp_add]
              simp
          _ ≤ M := le_max_right _ _
      · push Not at hy
        have hny : 0 ≤ -y := by linarith
        calc ‖g (-y : ℂ)‖ * Real.exp (-A * y)
            ≤ (C * Real.exp (-B * (-y))) * Real.exp (-A * y) := by
              gcongr; simpa only [Complex.ofReal_neg] using h_decay (-y) hny
          _ = C * Real.exp ((B - A) * y) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ C * 1 := by
              gcongr
              rw [Real.exp_le_one_iff]
              nlinarith
          _ = C := mul_one _
          _ ≤ M := le_max_left _ _
  -- Step 3: Deduce `g = 0` on `ℂ` by the identity principle.
  have hg_zero_open : Set.EqOn g 0 {w : ℂ | 0 < w.im} := by
    intro w hw
    have hw_im : 0 < w.im := Set.mem_ofPred_eq.mp hw
    have hw_re : 0 ≤ (-I * w).re := by simp; exact hw_im.le
    have hH0 := hH_zero hw_re
    have h_iz : I * (-I * w) = w := by
      calc I * (-I * w) = -(I * I) * w := by ring
        _ = w := by rw [I_mul_I]; ring
    simp only [H, Pi.zero_apply, h_iz, mul_eq_zero, Complex.exp_ne_zero, or_false] at hH0
    exact hH0
  ext w
  refine hg.differentiableOn.analyticOnNhd isOpen_univ
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ (I : ℂ)) ?_ (Set.mem_univ w)
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmem : (I : ℂ) ∈ {z : ℂ | 0 < z.im} := by simp
  exact Filter.Eventually.mono (hopen.mem_nhds hmem) fun z hz => hg_zero_open hz

private lemma entire_power_series_hasSum {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun n : ℕ => (cauchyPowerSeries f 0 1).coeff n * z ^ n) (f z) := by
  have hp := hf.hasFPowerSeriesOnBall 0 (zero_lt_one' NNReal)
  have hs := hp.hasSum (by simp : z ∈ Metric.eball (0 : ℂ) ⊤)
  simp only [zero_add] at hs
  refine hs.congr_fun fun n => ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  norm_cast

private lemma entire_coeff_parity {f : ℂ → ℂ} (hf : Differentiable ℂ f) (s : ℂ)
    (hs : ∀ z : ℂ, f (-z) = s * f z) (n : ℕ) :
    (cauchyPowerSeries f 0 1).coeff n = s * (-1 : ℂ) ^ n * (cauchyPowerSeries f 0 1).coeff n := by
  let p := cauchyPowerSeries f 0 1
  have hp1 : HasFPowerSeriesAt f p 0 :=
    (hf.hasFPowerSeriesOnBall 0 (zero_lt_one' NNReal)).hasFPowerSeriesAt
  have hp1' : HasFPowerSeriesAt f p ((-ContinuousLinearMap.id ℂ ℂ) 0) := by simpa using hp1
  have hp2 : HasFPowerSeriesAt (fun z => f (-z))
      (p.compContinuousLinearMap (-ContinuousLinearMap.id ℂ ℂ)) 0 := by
    change HasFPowerSeriesAt (f ∘ ⇑(-ContinuousLinearMap.id ℂ ℂ))
      (p.compContinuousLinearMap (-ContinuousLinearMap.id ℂ ℂ)) 0
    exact hp1'.compContinuousLinearMap (u := -ContinuousLinearMap.id ℂ ℂ)
  have hp3 : HasFPowerSeriesAt (fun z => s * f z) (s • p) 0 := by
    change HasFPowerSeriesAt (s • f) (s • p) 0
    exact hp1.const_smul (c := s)
  have heq_f : (fun z => f (-z)) = (fun z => s * f z) := funext hs
  rw [heq_f] at hp2
  have heq_p := hp2.eq_formalMultilinearSeries hp3
  have h_eval := congrArg (fun (q : FormalMultilinearSeries ℂ ℂ ℂ) => q.coeff n) heq_p
  have h_lhs : (p.compContinuousLinearMap (-ContinuousLinearMap.id ℂ ℂ)).coeff n =
      (-1 : ℂ) ^ n * p.coeff n := by
    change (p n) (fun _ => (-1 : ℂ)) = (-1 : ℂ) ^ n * p.coeff n
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
  have h_rhs : (s • p).coeff n = s * p.coeff n := by
    change (s • p n) (fun _ => 1) = s * (p n) (fun _ => 1)
    simp
  rw [h_lhs, h_rhs] at h_eval
  calc p.coeff n = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * p.coeff n) := by
        rw [← mul_assoc, ← mul_pow]; simp
    _ = (-1 : ℂ) ^ n * (s * p.coeff n) := by rw [h_eval]
    _ = s * (-1 : ℂ) ^ n * p.coeff n := by ring

private noncomputable def evenSeries (c : ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, c (2 * n) * w ^ n

private lemma differentiable_even_power_series (c : ℕ → ℂ)
    (hc : ∀ z : ℂ, Summable (fun n : ℕ => c n * z ^ n)) :
    Differentiable ℂ (evenSeries c) := by
  intro w₀
  let R : ℝ := ‖w₀‖ + 1
  have hR_pos : 0 < R := by positivity
  have h_diff_on : DifferentiableOn ℂ (evenSeries c) (Metric.ball 0 R) := by
    let r₀ : ℝ := Real.sqrt (R + 1)
    have hsum_r0 : Summable (fun k : ℕ => c k * (r₀ : ℂ) ^ k) := hc (r₀ : ℂ)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsum_r0.tendsto_atTop_zero 1 zero_lt_one
    let M : ℝ := 1 + ∑ k ∈ Finset.range N₀, ‖c k * (r₀ : ℂ) ^ k‖
    have hM_bd : ∀ k : ℕ, ‖c k‖ * r₀ ^ k ≤ M := fun k => by
      have h1 : ‖c k * (r₀ : ℂ) ^ k‖ ≤ M := by
        by_cases hk : k < N₀
        · have := Finset.single_le_sum (fun i _ => norm_nonneg (c i * (r₀ : ℂ) ^ i))
            (Finset.mem_range.mpr hk)
          linarith
        · have := (hN₀ k (Nat.le_of_not_lt hk)).le
          rw [dist_zero_right] at this
          have hs : 0 ≤ ∑ i ∈ Finset.range N₀, ‖c i * (r₀ : ℂ) ^ i‖ :=
            Finset.sum_nonneg fun _ _ => norm_nonneg _
          linarith
      rwa [norm_mul, Complex.norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
    have h_summable_bound : Summable (fun n : ℕ => M * (R / (R + 1)) ^ n) := by
      refine (summable_geometric_of_lt_one (div_nonneg hR_pos.le (by linarith))
        ((div_lt_one (by linarith)).mpr (by linarith))).mul_left M
    refine differentiableOn_tsum_of_summable_norm h_summable_bound
      (fun n => (differentiable_const _ |>.mul (differentiable_pow n)).differentiableOn)
      Metric.isOpen_ball (fun n w hw => ?_)
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_pow]
    have h_even_bd : ‖c (2 * n)‖ * (R + 1) ^ n ≤ M := by
      have hr0_sq : r₀ ^ (2 * n) = (R + 1) ^ n := by
        dsimp only [r₀]
        rw [pow_mul, Real.sq_sqrt (by linarith)]
      simpa [hr0_sq] using hM_bd (2 * n)
    calc ‖c (2 * n)‖ * ‖w‖ ^ n ≤ ‖c (2 * n)‖ * R ^ n := by gcongr
      _ = (‖c (2 * n)‖ * (R + 1) ^ n) * (R / (R + 1)) ^ n := by
          rw [div_pow, mul_assoc]; congr 1; field_simp [(pow_pos (by linarith : 0 < R + 1) n).ne']
      _ ≤ M * (R / (R + 1)) ^ n := by gcongr
  exact h_diff_on.differentiableAt (Metric.isOpen_ball.mem_nhds (by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith))

private lemma even_part_eq_zero {Fe : ℂ → ℂ} (hFe_diff : Differentiable ℂ Fe)
    (hFe_even : ∀ z : ℂ, Fe (-z) = Fe z)
    {α β C C₁ : ℝ} (hα : 0 < α) (hαβ : α < β) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hFe_growth : ∀ z : ℂ, ‖Fe z‖ ≤ C₁ * Real.exp (α * z.im ^ 2))
    (hFe_decay : ∀ x : ℝ, ‖Fe x‖ ≤ C * Real.exp (-β * x ^ 2)) :
    Fe = 0 := by
  obtain ⟨ce, hce_sum, hce_odd⟩ : ∃ ce : ℕ → ℂ,
      (∀ z : ℂ, HasSum (fun n : ℕ => ce n * z ^ n) (Fe z)) ∧ (∀ n : ℕ, ce (2 * n + 1) = 0) := by
    refine ⟨fun n => (cauchyPowerSeries Fe 0 1).coeff n, entire_power_series_hasSum hFe_diff, fun n => ?_⟩
    have h := entire_coeff_parity hFe_diff 1 (fun z => by simpa using hFe_even z) (2 * n + 1)
    have hpow : (-1 : ℂ) ^ (2 * n + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hpow, one_mul, neg_one_mul] at h
    have h2 : (2 : ℂ) * (cauchyPowerSeries Fe 0 1).coeff (2 * n + 1) = 0 := by
      rw [← one_add_one_eq_two, add_mul, one_mul]
      exact add_eq_zero_iff_eq_neg.mpr h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hge_diff : Differentiable ℂ (evenSeries ce) :=
    differentiable_even_power_series ce fun z => (hce_sum z).summable
  have hge_eq : ∀ z : ℂ, evenSeries ce (z ^ 2) = Fe z := fun z => by
    have hs := hce_sum z
    have heven : Summable (fun n : ℕ => ce (2 * n) * z ^ (2 * n)) :=
      hs.summable.comp_injective fun _ _ h => by omega
    have hodd : Summable (fun n : ℕ => ce (2 * n + 1) * z ^ (2 * n + 1)) :=
      hs.summable.comp_injective fun _ _ h => by omega
    have hsplit := tsum_even_add_odd (f := fun n => ce n * z ^ n) heven hodd
    have hodd0 : (∑' n : ℕ, ce (2 * n + 1) * z ^ (2 * n + 1)) = 0 := by
      simp_rw [hce_odd, zero_mul, tsum_zero]
    rw [hodd0, add_zero, hs.tsum_eq] at hsplit
    rw [← hsplit]
    dsimp only [evenSeries]
    refine tsum_congr fun n => ?_
    rw [pow_mul]
  have hge_growth : ∀ w : ℂ, ‖evenSeries ce w‖ ≤ C₁ * Real.exp (α * ‖w‖) := fun w => by
    by_cases hw : w = 0
    · subst hw
      have h0 : evenSeries ce 0 = Fe 0 := by
        have h' := hge_eq 0
        rwa [sq, mul_zero] at h'
      rw [h0]
      have hg0 := hFe_growth 0
      simp only [Complex.zero_im, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Real.exp_zero, mul_one, norm_zero] at hg0 ⊢
      exact hg0
    · let z : ℂ := Complex.exp (Complex.log w / 2)
      have hz2 : z ^ 2 = w := by
        dsimp only [z]
        rw [← Complex.exp_natCast_mul]
        norm_num
        rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log hw]
      have hz_im : z.im ^ 2 ≤ ‖w‖ := by
        calc z.im ^ 2 ≤ ‖z‖ ^ 2 :=
              sq_le_sq' (neg_le_of_abs_le (abs_im_le_norm z)) (le_of_abs_le (abs_im_le_norm z))
          _ = ‖z ^ 2‖ := (norm_pow z 2).symm
          _ = ‖w‖ := by rw [hz2]
      calc ‖evenSeries ce w‖ = ‖Fe z‖ := by rw [← hz2, hge_eq]
        _ ≤ C₁ * Real.exp (α * z.im ^ 2) := hFe_growth z
        _ ≤ C₁ * Real.exp (α * ‖w‖) := by gcongr
  have hge_decay : ∀ x : ℝ, 0 ≤ x → ‖evenSeries ce x‖ ≤ C * Real.exp (-β * x) := fun x hx => by
    let z : ℂ := (Real.sqrt x : ℂ)
    have hz2 : z ^ 2 = (x : ℂ) := by
      dsimp only [z]; rw [← Complex.ofReal_pow, Real.sq_sqrt hx]
    calc ‖evenSeries ce x‖ = ‖Fe (Real.sqrt x)‖ := by rw [← hz2, hge_eq]
      _ ≤ C * Real.exp (-β * (Real.sqrt x) ^ 2) := hFe_decay (Real.sqrt x)
      _ = C * Real.exp (-β * x) := by rw [Real.sq_sqrt hx]
  have hge0 := entire_eq_zero_of_exp_type_and_decay hge_diff hα.le hαβ hC hC₁ hge_growth hge_decay
  ext z
  rw [← hge_eq z, hge0]
  rfl

private lemma odd_part_eq_zero {Fo : ℂ → ℂ} (hFo_diff : Differentiable ℂ Fo)
    (hFo_odd : ∀ z : ℂ, Fo (-z) = -Fo z)
    {α β C C₁ : ℝ} (hα : 0 < α) (hαβ : α < β) (_hC : 0 ≤ C) (_hC₁ : 0 ≤ C₁)
    (hFo_growth : ∀ z : ℂ, ‖Fo z‖ ≤ C₁ * Real.exp (α * z.im ^ 2))
    (hFo_decay : ∀ x : ℝ, ‖Fo x‖ ≤ C * Real.exp (-β * x ^ 2)) :
    Fo = 0 := by
  obtain ⟨co, hco_sum, hco_even⟩ : ∃ co : ℕ → ℂ,
      (∀ z : ℂ, HasSum (fun n : ℕ => co n * z ^ n) (Fo z)) ∧ (∀ n : ℕ, co (2 * n) = 0) := by
    refine ⟨fun n => (cauchyPowerSeries Fo 0 1).coeff n, entire_power_series_hasSum hFo_diff, fun n => ?_⟩
    have h := entire_coeff_parity hFo_diff (-1) (fun z => by simpa using hFo_odd z) (2 * n)
    have hpow : (-1 : ℂ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, mul_one, neg_one_mul] at h
    have h2 : (2 : ℂ) * (cauchyPowerSeries Fo 0 1).coeff (2 * n) = 0 := by
      rw [← one_add_one_eq_two, add_mul, one_mul]
      exact add_eq_zero_iff_eq_neg.mpr h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  let co' : ℕ → ℂ := fun k => co (k + 1)
  have hgo_diff : Differentiable ℂ (evenSeries co') := by
    exact differentiable_even_power_series co' (fun z => by
      by_cases hz : z = 0
      · subst hz
        refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
        have hk0 : k ≠ 0 := by simpa using hk
        simp [hk0]
      · have hs := (hco_sum z).summable
        rw [← summable_nat_add_iff 1] at hs
        exact (hs.div_const z).congr fun k => by
          dsimp only [co']; rw [pow_succ]; field_simp [hz])
  have hgo_eq : ∀ z : ℂ, z * evenSeries co' (z ^ 2) = Fo z := fun z => by
    have hs := hco_sum z
    have heven : Summable (fun n : ℕ => co (2 * n) * z ^ (2 * n)) :=
      hs.summable.comp_injective fun _ _ h => by omega
    have hodd : Summable (fun n : ℕ => co (2 * n + 1) * z ^ (2 * n + 1)) :=
      hs.summable.comp_injective fun _ _ h => by omega
    have hsplit := tsum_even_add_odd (f := fun n => co n * z ^ n) heven hodd
    have heven0 : (∑' n : ℕ, co (2 * n) * z ^ (2 * n)) = 0 := by
      simp_rw [hco_even, zero_mul, tsum_zero]
    rw [heven0, zero_add, hs.tsum_eq] at hsplit
    rw [← hsplit]
    dsimp only [evenSeries, co']
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← pow_mul, mul_left_comm, ← pow_succ']
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hgo_diff.continuous.continuousOn
  have hM₁_nn : 0 ≤ M₁ :=
    (norm_nonneg (evenSeries co' 0)).trans (hM₁ 0 (Metric.mem_closedBall_self zero_le_one))
  have hgo_growth : ∀ w : ℂ, ‖evenSeries co' w‖ ≤ max M₁ C₁ * Real.exp (α * ‖w‖) := fun w => by
    by_cases hw : ‖w‖ ≤ 1
    · calc ‖evenSeries co' w‖ ≤ M₁ := hM₁ w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
        _ ≤ max M₁ C₁ := le_max_left _ _
        _ ≤ max M₁ C₁ * Real.exp (α * ‖w‖) :=
            le_mul_of_one_le_right (le_trans hM₁_nn (le_max_left _ _))
              (Real.one_le_exp (mul_nonneg hα.le (norm_nonneg w)))
    · push Not at hw
      have hw_ne : w ≠ 0 := by intro h; subst h; simp at hw; linarith
      let z : ℂ := Complex.exp (Complex.log w / 2)
      have hz2 : z ^ 2 = w := by
        dsimp only [z]; rw [← Complex.exp_natCast_mul]
        norm_num; rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log hw_ne]
      have hz_norm_ge : 1 ≤ ‖z‖ := by
        have h1 : 1 ≤ ‖z‖ ^ 2 := by rw [← norm_pow, hz2]; exact hw.le
        nlinarith [norm_nonneg z]
      have hz_im : z.im ^ 2 ≤ ‖w‖ := by
        calc z.im ^ 2 ≤ ‖z‖ ^ 2 :=
              sq_le_sq' (neg_le_of_abs_le (abs_im_le_norm z)) (le_of_abs_le (abs_im_le_norm z))
          _ = ‖z ^ 2‖ := (norm_pow z 2).symm
          _ = ‖w‖ := by rw [hz2]
      calc ‖evenSeries co' w‖ = ‖z * evenSeries co' (z ^ 2)‖ / ‖z‖ := by
            rw [hz2, norm_mul, mul_div_cancel_left₀ _ (by linarith)]
        _ = ‖Fo z‖ / ‖z‖ := by rw [hgo_eq]
        _ ≤ ‖Fo z‖ := div_le_self (norm_nonneg _) hz_norm_ge
        _ ≤ C₁ * Real.exp (α * z.im ^ 2) := hFo_growth z
        _ ≤ max M₁ C₁ * Real.exp (α * ‖w‖) := by gcongr; exact le_max_right _ _
  have hgo_decay : ∀ x : ℝ, 0 ≤ x →
      ‖evenSeries co' x‖ ≤ max (M₁ * Real.exp β) C * Real.exp (-β * x) := fun x hx => by
    by_cases hx1 : x ≤ 1
    · calc ‖evenSeries co' x‖ ≤ M₁ := hM₁ (x : ℂ) (by
            simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
              Real.norm_of_nonneg hx] using hx1)
        _ = (M₁ * Real.exp β) * Real.exp (-β * 1) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ (M₁ * Real.exp β) * Real.exp (-β * x) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
              (mul_nonneg hM₁_nn (Real.exp_pos β).le)
        _ ≤ max (M₁ * Real.exp β) C * Real.exp (-β * x) := by gcongr; exact le_max_left _ _
    · push Not at hx1
      let z : ℂ := (Real.sqrt x : ℂ)
      have hz2 : z ^ 2 = (x : ℂ) := by
        dsimp only [z]; rw [← Complex.ofReal_pow, Real.sq_sqrt hx]
      have hz_ge1 : 1 ≤ Real.sqrt x := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1.le
      calc ‖evenSeries co' x‖ = ‖z * evenSeries co' (z ^ 2)‖ / ‖z‖ := by
            rw [hz2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x),
              mul_div_cancel_left₀ _ (by linarith)]
        _ = ‖Fo (Real.sqrt x)‖ / Real.sqrt x := by
            rw [hgo_eq, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
        _ ≤ ‖Fo (Real.sqrt x)‖ := div_le_self (norm_nonneg _) hz_ge1
        _ ≤ C * Real.exp (-β * (Real.sqrt x) ^ 2) := hFo_decay (Real.sqrt x)
        _ = C * Real.exp (-β * x) := by rw [Real.sq_sqrt hx]
        _ ≤ max (M₁ * Real.exp β) C * Real.exp (-β * x) := by gcongr; exact le_max_right _ _
  have hgo0 := entire_eq_zero_of_exp_type_and_decay hgo_diff hα.le hαβ
    (by positivity) (by positivity) hgo_growth hgo_decay
  ext z
  rw [← hgo_eq z, hgo0]
  simp only [Pi.zero_apply, mul_zero]

/-- An entire function `F` satisfying `‖F z‖ ≤ C₁ * exp (α * z.im ^ 2)` on `ℂ` and
`‖F x‖ ≤ C * exp (-β * x ^ 2)` on `ℝ` with `0 < α < β` is identically zero. -/
theorem entire_eq_zero_of_im_sq_and_real_decay {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {α β C C₁ : ℝ} (hα : 0 < α) (hαβ : α < β) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (h_growth : ∀ z : ℂ, ‖F z‖ ≤ C₁ * Real.exp (α * z.im ^ 2))
    (h_decay : ∀ x : ℝ, ‖F x‖ ≤ C * Real.exp (-β * x ^ 2)) :
    F = 0 := by
  let Fe : ℂ → ℂ := fun z => (F z + F (-z)) / 2
  let Fo : ℂ → ℂ := fun z => (F z - F (-z)) / 2
  have hFe_diff : Differentiable ℂ Fe := (hF.add (hF.comp differentiable_neg)).div_const 2
  have hFo_diff : Differentiable ℂ Fo := (hF.sub (hF.comp differentiable_neg)).div_const 2
  have hFe_growth : ∀ z : ℂ, ‖Fe z‖ ≤ C₁ * Real.exp (α * z.im ^ 2) := fun z => by
    have h1 := h_growth z
    have h2 : ‖F (-z)‖ ≤ C₁ * Real.exp (α * z.im ^ 2) := by
      simpa [Complex.neg_im, neg_sq] using h_growth (-z)
    calc ‖Fe z‖ = ‖F z + F (-z)‖ / 2 := by simp [Fe]
      _ ≤ (‖F z‖ + ‖F (-z)‖) / 2 := by gcongr; exact norm_add_le _ _
      _ ≤ C₁ * Real.exp (α * z.im ^ 2) := by linarith
  have hFo_growth : ∀ z : ℂ, ‖Fo z‖ ≤ C₁ * Real.exp (α * z.im ^ 2) := fun z => by
    have h1 := h_growth z
    have h2 : ‖F (-z)‖ ≤ C₁ * Real.exp (α * z.im ^ 2) := by
      simpa [Complex.neg_im, neg_sq] using h_growth (-z)
    calc ‖Fo z‖ = ‖F z - F (-z)‖ / 2 := by simp [Fo]
      _ ≤ (‖F z‖ + ‖F (-z)‖) / 2 := by gcongr; exact norm_sub_le _ _
      _ ≤ C₁ * Real.exp (α * z.im ^ 2) := by linarith
  have hFe_decay : ∀ x : ℝ, ‖Fe x‖ ≤ C * Real.exp (-β * x ^ 2) := fun x => by
    have h1 := h_decay x
    have h2 : ‖F (-x : ℂ)‖ ≤ C * Real.exp (-β * x ^ 2) := by
      simpa [Complex.ofReal_neg, neg_sq] using h_decay (-x)
    calc ‖Fe x‖ = ‖F x + F (-x : ℂ)‖ / 2 := by simp [Fe]
      _ ≤ (‖F x‖ + ‖F (-x : ℂ)‖) / 2 := by gcongr; exact norm_add_le _ _
      _ ≤ C * Real.exp (-β * x ^ 2) := by linarith
  have hFo_decay : ∀ x : ℝ, ‖Fo x‖ ≤ C * Real.exp (-β * x ^ 2) := fun x => by
    have h1 := h_decay x
    have h2 : ‖F (-x : ℂ)‖ ≤ C * Real.exp (-β * x ^ 2) := by
      simpa [Complex.ofReal_neg, neg_sq] using h_decay (-x)
    calc ‖Fo x‖ = ‖F x - F (-x : ℂ)‖ / 2 := by simp [Fo]
      _ ≤ (‖F x‖ + ‖F (-x : ℂ)‖) / 2 := by gcongr; exact norm_sub_le _ _
      _ ≤ C * Real.exp (-β * x ^ 2) := by linarith
  have hFe_zero := even_part_eq_zero hFe_diff (fun z => by simp [Fe, add_comm])
    hα hαβ hC hC₁ hFe_growth hFe_decay
  have hFo_zero := odd_part_eq_zero hFo_diff (fun z => by simp [Fo]; ring)
    hα hαβ hC hC₁ hFo_growth hFo_decay
  ext z
  simp only [Pi.zero_apply]
  have hFez : Fe z = 0 := congrFun hFe_zero z
  have hFoz : Fo z = 0 := congrFun hFo_zero z
  dsimp only [Fe, Fo] at hFez hFoz
  linear_combination hFez + hFoz

private lemma integral_gaussian_kernel_eq_one {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ t : ℝ, Real.sqrt (ε / Real.pi) * Real.exp (-ε * (t - x) ^ 2) = 1 := by
  rw [MeasureTheory.integral_const_mul, integral_sub_right_eq_self (fun t => Real.exp (-ε * t ^ 2)) x,
    integral_gaussian]
  rw [← Real.sqrt_mul (div_nonneg hε.le Real.pi_pos.le)]
  have h1 : ε / Real.pi * (Real.pi / ε) = 1 := by field_simp [hε.ne', Real.pi_ne_zero]
  rw [h1, Real.sqrt_one]

private lemma integrable_cexp_fourier_gaussian {f : ℝ → ℂ} (hf : Integrable f)
    {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Integrable (Function.uncurry fun ξ x : ℝ =>
      f x * Complex.exp (-(c : ℂ)⁻¹ * (ξ : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((t - x : ℝ) : ℂ) * (ξ : ℂ))) (volume.prod volume) := by
  have h_prod : Integrable (fun p : ℝ × ℝ => Real.exp (-c⁻¹ * p.1 ^ 2) * ‖f p.2‖)
      (volume.prod volume) :=
    (integrable_exp_neg_mul_sq (inv_pos.mpr hc)).mul_prod hf.norm
  refine h_prod.mono' ?_ ?_
  · exact (hf.aestronglyMeasurable.comp_snd).mul (by fun_prop)
  · filter_upwards with p
    have h_re : (-(c : ℂ)⁻¹ * (p.1 : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((t - p.2 : ℝ) : ℂ) * (p.1 : ℂ)).re = -c⁻¹ * p.1 ^ 2 := by
      rw [show (-(c : ℂ)⁻¹ * (p.1 : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((t - p.2 : ℝ) : ℂ) * (p.1 : ℂ)) =
          ((-c⁻¹ * p.1 ^ 2 : ℝ) : ℂ) + ((2 * Real.pi * (t - p.2) * p.1 : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    dsimp only [Function.uncurry]
    rw [norm_mul, Complex.norm_exp, h_re, mul_comm (‖f p.2‖)]

/-- If `f : ℝ → ℂ` is integrable and its Fourier integral vanishes everywhere on `ℝ`, then
`f =ᵐ[volume] 0`. -/
theorem ae_eq_zero_of_fourierIntegral_eq_zero {f : ℝ → ℂ} (hf : Integrable f)
    (hF : ∀ ξ : ℝ, (∫ x : ℝ, f x * Complex.exp (-2 * ↑Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) = 0) :
    f =ᵐ[volume] 0 := by
  -- Step 1: Convolve `f` with `exp (-ε * (t - x)^2)` to get `0` for all `t : ℝ` and `ε > 0`.
  have h_conv_zero : ∀ (ε : ℝ), 0 < ε → ∀ t : ℝ,
      (∫ x : ℝ, f x * (Real.exp (-ε * (t - x) ^ 2) : ℂ)) = 0 := by
    intro ε hε t
    let c : ℝ := ε / Real.pi ^ 2
    have hc : 0 < c := div_pos hε (sq_pos_of_pos Real.pi_pos)
    have h_int := integrable_cexp_fourier_gaussian hf hc t
    have h_swap := MeasureTheory.integral_integral_swap h_int
    have h_lhs : (∫ ξ : ℝ, ∫ x : ℝ, f x * Complex.exp (-(c⁻¹ : ℂ) * (ξ : ℂ) ^ 2 +
        2 * ↑Real.pi * Complex.I * ((t - x : ℝ) : ℂ) * (ξ : ℂ))) = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [Pi.zero_apply]
      have h_eq : (fun x : ℝ => f x * Complex.exp (-(c⁻¹ : ℂ) * (ξ : ℂ) ^ 2 +
          2 * ↑Real.pi * Complex.I * ((t - x : ℝ) : ℂ) * (ξ : ℂ))) =
          (fun x : ℝ => Complex.exp (-(c⁻¹ : ℂ) * (ξ : ℂ) ^ 2 +
            2 * ↑Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) *
            (f x * Complex.exp (-2 * ↑Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)))) := by
        ext x
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [h_eq, MeasureTheory.integral_const_mul, hF ξ, mul_zero]
    rw [h_lhs] at h_swap
    have h_rhs : (∫ x : ℝ, ∫ ξ : ℝ, f x * Complex.exp (-(c⁻¹ : ℂ) * (ξ : ℂ) ^ 2 +
        2 * ↑Real.pi * Complex.I * ((t - x : ℝ) : ℂ) * (ξ : ℂ))) =
        (↑Real.pi / (c⁻¹ : ℂ)) ^ (1 / 2 : ℂ) *
          ∫ x : ℝ, f x * (Real.exp (-ε * (t - x) ^ 2) : ℂ) := by
      have h_inner : ∀ x : ℝ, (∫ ξ : ℝ, f x * Complex.exp (-(c⁻¹ : ℂ) * (ξ : ℂ) ^ 2 +
          2 * ↑Real.pi * Complex.I * ((t - x : ℝ) : ℂ) * (ξ : ℂ))) =
          ((↑Real.pi / (c⁻¹ : ℂ)) ^ (1 / 2 : ℂ)) * (f x * (Real.exp (-ε * (t - x) ^ 2) : ℂ)) := fun x => by
        rw [MeasureTheory.integral_const_mul]
        have hb : (-(c⁻¹ : ℂ)).re < 0 := by simp [inv_pos.mpr hc]
        have hq := integral_cexp_quadratic hb (2 * ↑Real.pi * Complex.I * ((t - x : ℝ) : ℂ)) 0
        simp only [add_zero] at hq
        rw [hq, neg_neg]
        have h_exp_eq : Complex.exp (0 - (2 * ↑Real.pi * Complex.I * ((t - x : ℝ) : ℂ)) ^ 2 /
            (4 * -(c⁻¹ : ℂ))) = (Real.exp (-ε * (t - x) ^ 2) : ℂ) := by
          rw [Complex.ofReal_exp]
          congr 1
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
          dsimp only [c]
          push_cast
          field_simp [hpi, hc_ne]
          rw [Complex.I_sq]
          ring
        rw [h_exp_eq]
        ring
      simp_rw [h_inner, MeasureTheory.integral_const_mul]
    rw [h_rhs] at h_swap
    have h_pref_ne : (↑Real.pi / (c⁻¹ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
      have h_pos : 0 < Real.pi / c⁻¹ := div_pos Real.pi_pos (inv_pos.mpr hc)
      rw [show (↑Real.pi / (c⁻¹ : ℂ)) = ((Real.pi / c⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow h_pos.le]
      exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h_pos _).ne'
    exact (mul_eq_zero.mp h_swap.symm).resolve_left h_pref_ne
  -- Step 2: Integrate against `Set.Ioo a b` and let `ε = (n + 1) → ∞`.
  have h_Ioo_zero : ∀ a b : ℝ, ∫ x in Set.Ioo a b, f x = 0 := by
    intro a b
    by_cases hab : a < b
    · let K : ℕ → ℝ → ℝ := fun n x =>
        ∫ t in Set.Ioo a b, Real.sqrt (((n : ℝ) + 1) / Real.pi) *
          Real.exp (-((n : ℝ) + 1) * (t - x) ^ 2)
      have hK_int_zero : ∀ n : ℕ, (∫ x : ℝ, f x * (K n x : ℂ)) = 0 := fun n => by
        let ε : ℝ := (n : ℝ) + 1
        have hε : 0 < ε := by positivity
        have h_prod_int : Integrable (Function.uncurry fun t x : ℝ =>
            f x * ((Real.sqrt (ε / Real.pi) * Real.exp (-ε * (t - x) ^ 2) : ℝ) : ℂ))
            ((volume.restrict (Set.Ioo a b)).prod volume) := by
          have h_bd : Integrable (fun p : ℝ × ℝ => Real.sqrt (ε / Real.pi) * ‖f p.2‖)
              ((volume.restrict (Set.Ioo a b)).prod volume) := by
            have h_fin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
              ⟨by simp [Real.volume_Ioo]⟩
            exact (integrable_const (Real.sqrt (ε / Real.pi))).mul_prod hf.norm
          refine h_bd.mono' ((hf.aestronglyMeasurable.comp_snd).mul (by fun_prop)) ?_
          filter_upwards with p
          dsimp only [Function.uncurry]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
          rw [mul_comm (‖f p.2‖)]
          gcongr
          exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (by
            nlinarith [sq_nonneg (p.1 - p.2)]))
        have h_swap := MeasureTheory.integral_integral_swap h_prod_int
        have h_lhs : (∫ t in Set.Ioo a b, ∫ x : ℝ, f x *
            ((Real.sqrt (ε / Real.pi) * Real.exp (-ε * (t - x) ^ 2) : ℝ) : ℂ)) = 0 := by
          refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
          simp only [Pi.zero_apply]
          have h_eq : (fun x : ℝ => f x *
              ((Real.sqrt (ε / Real.pi) * Real.exp (-ε * (t - x) ^ 2) : ℝ) : ℂ)) =
              (fun x : ℝ => (Real.sqrt (ε / Real.pi) : ℂ) *
                (f x * (Real.exp (-ε * (t - x) ^ 2) : ℂ))) := by
            ext x; push_cast; ring
          rw [h_eq, MeasureTheory.integral_const_mul, h_conv_zero ε hε t, mul_zero]
        rw [h_lhs] at h_swap
        refine Eq.trans ?_ h_swap.symm
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]
      have hK_bd : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ K n x ∧ K n x ≤ 1 := fun n x => by
        let ε : ℝ := (n : ℝ) + 1
        have hε : 0 < ε := by positivity
        have h_int_full : Integrable (fun t : ℝ =>
            Real.sqrt (ε / Real.pi) * Real.exp (-ε * (t - x) ^ 2)) := by
          have := (integrable_exp_neg_mul_sq hε).comp_sub_right x
          exact this.const_mul _
        refine ⟨MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun t _ =>
          mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le, ?_⟩
        calc K n x ≤ ∫ t : ℝ, Real.sqrt (ε / Real.pi) * Real.exp (-ε * (t - x) ^ 2) :=
              MeasureTheory.setIntegral_le_integral h_int_full
                (Filter.Eventually.of_forall fun t => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
          _ = 1 := integral_gaussian_kernel_eq_one hε x
      have hK_lim : ∀ᵐ x : ℝ ∂volume,
          Tendsto (fun n : ℕ => f x * (K n x : ℂ)) atTop
            (𝓝 (f x * ((Set.Ioo a b).indicator (fun _ => (1 : ℝ)) x : ℂ))) := by
        have hae : ∀ᵐ x : ℝ ∂volume, x ≠ a ∧ x ≠ b := by
          have h1 : ∀ᵐ x : ℝ ∂volume, x ≠ a :=
            ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
          have h2 : ∀ᵐ x : ℝ ∂volume, x ≠ b :=
            ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
          exact h1.and h2
        filter_upwards [hae] with x ⟨hxa, hxb⟩
        have h_mul_lim : Tendsto (fun n : ℕ => K n x) atTop
            (𝓝 ((Set.Ioo a b).indicator (fun _ => (1 : ℝ)) x)) →
            Tendsto (fun n : ℕ => f x * (K n x : ℂ)) atTop
              (𝓝 (f x * ((Set.Ioo a b).indicator (fun _ => (1 : ℂ)) x))) := fun h => by
          have h_ind : (↑((Set.Ioo a b).indicator (fun _ => (1 : ℝ)) x) : ℂ) =
              (Set.Ioo a b).indicator (fun _ => (1 : ℂ)) x := by
            by_cases hx : x ∈ Set.Ioo a b <;> simp [hx]
          rw [← h_ind]
          exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp h)
        refine h_mul_lim ?_
        by_cases hx : x ∈ Set.Ioo a b
        · rw [Set.indicator_of_mem hx]
          have h_comp : ∀ n : ℕ, K n x = 1 -
              ∫ t in (Set.Ioo a b)ᶜ, Real.sqrt (((n : ℝ) + 1) / Real.pi) *
                Real.exp (-((n : ℝ) + 1) * (t - x) ^ 2) := fun n => by
            let ε : ℝ := (n : ℝ) + 1
            have hε : 0 < ε := by positivity
            have h_int_full : Integrable (fun t : ℝ =>
                Real.sqrt (ε / Real.pi) * Real.exp (-ε * (t - x) ^ 2)) :=
              ((integrable_exp_neg_mul_sq hε).comp_sub_right x).const_mul _
            have h_add := MeasureTheory.integral_add_compl (measurableSet_Ioo (a := a) (b := b)) h_int_full
            rw [integral_gaussian_kernel_eq_one hε x] at h_add
            exact eq_sub_of_add_eq h_add
          simp_rw [h_comp]
          have h_tail_zero : Tendsto (fun n : ℕ =>
              ∫ t in (Set.Ioo a b)ᶜ, Real.sqrt (((n : ℝ) + 1) / Real.pi) *
                Real.exp (-((n : ℝ) + 1) * (t - x) ^ 2)) atTop (𝓝 0) := by
            let δ : ℝ := min (x - a) (b - x)
            have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
            have h_sub : (Set.Ioo a b)ᶜ ⊆ {t : ℝ | δ ≤ |t - x|} := fun t ht => by
              simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt, Set.mem_ofPred_eq] at ht ⊢
              by_cases hta : t ≤ a
              · exact (le_trans (min_le_left _ _) (by linarith)).trans (neg_le_abs _)
              · push Not at hta
                exact (le_trans (min_le_right _ _) (by linarith [ht hta])).trans (le_abs_self _)
            have h_bound : ∀ n : ℕ, 0 ≤ ∫ t in (Set.Ioo a b)ᶜ, Real.sqrt (((n : ℝ) + 1) / Real.pi) *
                Real.exp (-((n : ℝ) + 1) * (t - x) ^ 2) := fun n =>
              MeasureTheory.setIntegral_nonneg measurableSet_Ioo.compl fun t _ =>
                mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
            have h_upper : ∀ n : ℕ, ∫ t in (Set.Ioo a b)ᶜ, Real.sqrt (((n : ℝ) + 1) / Real.pi) *
                Real.exp (-((n : ℝ) + 1) * (t - x) ^ 2) ≤
                Real.exp (-((n : ℝ) + 1) / 2 * δ ^ 2) *
                  Real.sqrt (((n : ℝ) + 1) / Real.pi) * Real.sqrt (2 * Real.pi / ((n : ℝ) + 1)) := fun n => by
              let ε : ℝ := (n : ℝ) + 1
              have hε : 0 < ε := by positivity
              have h_int_half : Integrable (fun t : ℝ =>
                  (Real.exp (-ε / 2 * δ ^ 2) * Real.sqrt (ε / Real.pi)) * Real.exp (-(ε / 2) * (t - x) ^ 2)) :=
                ((integrable_exp_neg_mul_sq (by positivity : 0 < ε / 2)).comp_sub_right x).const_mul _
              calc ∫ t in (Set.Ioo a b)ᶜ, Real.sqrt (ε / Real.pi) * Real.exp (-ε * (t - x) ^ 2)
                  ≤ ∫ t in (Set.Ioo a b)ᶜ, (Real.exp (-ε / 2 * δ ^ 2) *
                      Real.sqrt (ε / Real.pi)) * Real.exp (-(ε / 2) * (t - x) ^ 2) := by
                    refine MeasureTheory.setIntegral_mono_on
                      (((integrable_exp_neg_mul_sq hε).comp_sub_right x).const_mul _).integrableOn
                      h_int_half.integrableOn measurableSet_Ioo.compl fun t ht => ?_
                    have hdt : δ ^ 2 ≤ (t - x) ^ 2 := by
                      rw [← sq_abs (t - x)]
                      exact sq_le_sq' (by linarith [hδ.le, abs_nonneg (t - x)]) (h_sub ht)
                    calc Real.sqrt (ε / Real.pi) * Real.exp (-ε * (t - x) ^ 2)
                        = Real.sqrt (ε / Real.pi) *
                            (Real.exp (-ε / 2 * (t - x) ^ 2) * Real.exp (-(ε / 2) * (t - x) ^ 2)) := by
                          rw [← Real.exp_add]; congr 2; ring
                      _ ≤ Real.sqrt (ε / Real.pi) *
                            (Real.exp (-ε / 2 * δ ^ 2) * Real.exp (-(ε / 2) * (t - x) ^ 2)) :=
                          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                            (Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ ε / 2 by positivity]))
                            (Real.exp_pos _).le) (Real.sqrt_nonneg _)
                      _ = (Real.exp (-ε / 2 * δ ^ 2) *
                            Real.sqrt (ε / Real.pi)) * Real.exp (-(ε / 2) * (t - x) ^ 2) := by ring
                _ ≤ ∫ t : ℝ, (Real.exp (-ε / 2 * δ ^ 2) *
                      Real.sqrt (ε / Real.pi)) * Real.exp (-(ε / 2) * (t - x) ^ 2) :=
                    MeasureTheory.setIntegral_le_integral h_int_half (Filter.Eventually.of_forall fun t => by positivity)
                _ = Real.exp (-ε / 2 * δ ^ 2) * Real.sqrt (ε / Real.pi) * Real.sqrt (2 * Real.pi / ε) := by
                    rw [MeasureTheory.integral_const_mul,
                      integral_sub_right_eq_self (fun t => Real.exp (-(ε / 2) * t ^ 2)) x,
                      integral_gaussian]
                    congr 2; field_simp
            have h_simp_lim : Tendsto (fun n : ℕ =>
                Real.exp (-((n : ℝ) + 1) / 2 * δ ^ 2) *
                  Real.sqrt (((n : ℝ) + 1) / Real.pi) * Real.sqrt (2 * Real.pi / ((n : ℝ) + 1)))
                atTop (𝓝 0) := by
              have h_const : ∀ n : ℕ,
                  Real.sqrt (((n : ℝ) + 1) / Real.pi) * Real.sqrt (2 * Real.pi / ((n : ℝ) + 1)) =
                    Real.sqrt 2 := fun n => by
                have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                rw [← Real.sqrt_mul (by positivity)]
                congr 1; field_simp [hn.ne', Real.pi_ne_zero]
              have h_eq : (fun n : ℕ =>
                  Real.exp (-((n : ℝ) + 1) / 2 * δ ^ 2) *
                    Real.sqrt (((n : ℝ) + 1) / Real.pi) * Real.sqrt (2 * Real.pi / ((n : ℝ) + 1))) =
                  (fun n : ℕ => Real.exp (-((n : ℝ) + 1) / 2 * δ ^ 2) * Real.sqrt 2) := by
                ext n; rw [mul_assoc, h_const n]
              rw [h_eq]
              have h_exp0 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1) / 2 * δ ^ 2)) atTop (𝓝 0) := by
                simp_rw [show ∀ n : ℕ, -((n : ℝ) + 1) / 2 * δ ^ 2 = -(((n : ℝ) + 1) * (δ ^ 2 / 2))
                  from fun n => by ring]
                have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (δ ^ 2 / 2)) atTop atTop :=
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
                    (by positivity)
                exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
              simpa using h_exp0.mul_const (Real.sqrt 2)
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_simp_lim
              (Filter.Eventually.of_forall h_bound) (Filter.Eventually.of_forall h_upper)
          simpa using tendsto_const_nhds.sub h_tail_zero
        · rw [Set.indicator_of_notMem hx]
          have hx_out : x < a ∨ b < x := by
            by_cases h1 : x < a
            · exact Or.inl h1
            · by_cases h2 : b < x
              · exact Or.inr h2
              · exfalso
                exact hx ⟨lt_of_le_of_ne (not_lt.mp h1) hxa.symm,
                  lt_of_le_of_ne (not_lt.mp h2) hxb⟩
          let δ : ℝ := if x < a then a - x else x - b
          have hδ : 0 < δ := by
            rcases hx_out with h1 | h2
            · simp [δ, h1]
            · have hna : ¬x < a := by linarith
              simp [δ, hna]; linarith
          have h_sub : Set.Ioo a b ⊆ {t : ℝ | δ ≤ |t - x|} := fun t ht => by
            rcases hx_out with h1 | h2
            · have h1' : δ = a - x := by simp [δ, h1]
              rw [h1']
              exact (by linarith [ht.1] : a - x ≤ t - x).trans (le_abs_self _)
            · have hna : ¬x < a := by linarith
              have h2' : δ = x - b := by simp [δ, hna]
              rw [h2']
              exact (by linarith [ht.2] : x - b ≤ -(t - x)).trans (neg_le_abs _)
          have h_bound : ∀ n : ℕ, 0 ≤ K n x := fun n => (hK_bd n x).1
          have h_upper : ∀ n : ℕ, K n x ≤
              Real.exp (-((n : ℝ) + 1) / 2 * δ ^ 2) * Real.sqrt 2 := fun n => by
            let ε : ℝ := (n : ℝ) + 1
            have hε : 0 < ε := by positivity
            have h_int_half : Integrable (fun t : ℝ =>
                (Real.exp (-ε / 2 * δ ^ 2) * Real.sqrt (ε / Real.pi)) * Real.exp (-(ε / 2) * (t - x) ^ 2)) :=
              ((integrable_exp_neg_mul_sq (by positivity : 0 < ε / 2)).comp_sub_right x).const_mul _
            calc K n x
                ≤ ∫ t in Set.Ioo a b, (Real.exp (-ε / 2 * δ ^ 2) *
                    Real.sqrt (ε / Real.pi)) * Real.exp (-(ε / 2) * (t - x) ^ 2) := by
                  refine MeasureTheory.setIntegral_mono_on
                    (((integrable_exp_neg_mul_sq hε).comp_sub_right x).const_mul _).integrableOn
                    h_int_half.integrableOn measurableSet_Ioo fun t ht => ?_
                  have hdt : δ ^ 2 ≤ (t - x) ^ 2 := by
                    rw [← sq_abs (t - x)]
                    exact sq_le_sq' (by linarith [hδ.le, abs_nonneg (t - x)]) (h_sub ht)
                  calc Real.sqrt (ε / Real.pi) * Real.exp (-ε * (t - x) ^ 2)
                      = Real.sqrt (ε / Real.pi) *
                          (Real.exp (-ε / 2 * (t - x) ^ 2) * Real.exp (-(ε / 2) * (t - x) ^ 2)) := by
                        rw [← Real.exp_add]; congr 2; ring
                    _ ≤ Real.sqrt (ε / Real.pi) *
                          (Real.exp (-ε / 2 * δ ^ 2) * Real.exp (-(ε / 2) * (t - x) ^ 2)) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                          (Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ ε / 2 by positivity]))
                          (Real.exp_pos _).le) (Real.sqrt_nonneg _)
                    _ = (Real.exp (-ε / 2 * δ ^ 2) *
                          Real.sqrt (ε / Real.pi)) * Real.exp (-(ε / 2) * (t - x) ^ 2) := by ring
              _ ≤ ∫ t : ℝ, (Real.exp (-ε / 2 * δ ^ 2) *
                    Real.sqrt (ε / Real.pi)) * Real.exp (-(ε / 2) * (t - x) ^ 2) :=
                  MeasureTheory.setIntegral_le_integral h_int_half (Filter.Eventually.of_forall fun t => by positivity)
              _ = Real.exp (-ε / 2 * δ ^ 2) * Real.sqrt (ε / Real.pi) * Real.sqrt (2 * Real.pi / ε) := by
                  rw [MeasureTheory.integral_const_mul,
                    integral_sub_right_eq_self (fun t => Real.exp (-(ε / 2) * t ^ 2)) x,
                    integral_gaussian]
                  congr 2; field_simp
              _ = Real.exp (-ε / 2 * δ ^ 2) * Real.sqrt 2 := by
                  rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
                  congr 2; field_simp [hε.ne', Real.pi_ne_zero]
          have h_simp_lim : Tendsto (fun n : ℕ =>
              Real.exp (-((n : ℝ) + 1) / 2 * δ ^ 2) * Real.sqrt 2) atTop (𝓝 0) := by
            have h_exp0 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1) / 2 * δ ^ 2)) atTop (𝓝 0) := by
              simp_rw [show ∀ n : ℕ, -((n : ℝ) + 1) / 2 * δ ^ 2 = -(((n : ℝ) + 1) * (δ ^ 2 / 2))
                from fun n => by ring]
              have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (δ ^ 2 / 2)) atTop atTop :=
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
                  (by positivity)
              exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
            simpa using h_exp0.mul_const (Real.sqrt 2)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_simp_lim
            (Filter.Eventually.of_forall h_bound) (Filter.Eventually.of_forall h_upper)
      have hK_cont : ∀ n : ℕ, Continuous (K n) := fun n => by
        let ε : ℝ := (n : ℝ) + 1
        have h_fin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
        refine MeasureTheory.continuous_of_dominated (bound := fun _ => Real.sqrt (ε / Real.pi))
          (fun x => by fun_prop) (fun x => Filter.Eventually.of_forall fun t => ?_)
          (integrable_const _) (Filter.Eventually.of_forall fun t => by fun_prop)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (by
          nlinarith [sq_nonneg (t - x), show (0 : ℝ) ≤ ε by positivity]))
      have h_dct := MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
        (fun n => hf.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp (hK_cont n)).aestronglyMeasurable) hf.norm
        (fun n => Filter.Eventually.of_forall fun x => by
          dsimp only [Pi.mul_apply, Function.comp_def]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK_bd n x).1]
          exact mul_le_of_le_one_right (norm_nonneg _) (hK_bd n x).2)
        hK_lim
      have h_dct' := h_dct.congr fun n => hK_int_zero n
      have h_lim0 : (∫ x : ℝ, f x * ((Set.Ioo a b).indicator (fun _ => (1 : ℝ)) x : ℂ)) = 0 :=
        tendsto_nhds_unique h_dct' tendsto_const_nhds
      have h_ind : (fun x : ℝ => f x * ((Set.Ioo a b).indicator (fun _ => (1 : ℝ)) x : ℂ)) =
          (Set.Ioo a b).indicator f := by
        ext x
        by_cases hx : x ∈ Set.Ioo a b <;> simp [hx]
      rwa [h_ind, MeasureTheory.integral_indicator measurableSet_Ioo] at h_lim0
    · have h_empty : Set.Ioo a b = ∅ := Set.Ioo_eq_empty hab
      simp [h_empty]
  -- Step 3: Conclude `f =ᵐ[volume] 0` by `MeasurableSpace.induction_on_inter` on `Ioo (-N) N`.
  have h_ae_N : ∀ N : ℕ, f =ᵐ[volume.restrict (Set.Ioo (-N : ℝ) N)] 0 := fun N => by
    let μN : Measure ℝ := volume.restrict (Set.Ioo (-N : ℝ) N)
    have : IsFiniteMeasure μN := ⟨by simp [μN, Real.volume_Ioo]⟩
    have h_all : ∀ s : Set ℝ, MeasurableSet s → ∫ x in s, f x ∂μN = 0 := by
      intro s hs
      have h_inter_Ioo : ∀ a b : ℝ, ∫ x in Set.Ioo a b, f x ∂μN = 0 := fun a b => by
        dsimp only [μN]
        rw [MeasureTheory.Measure.restrict_restrict measurableSet_Ioo, Set.Ioo_inter_Ioo]
        exact h_Ioo_zero (max a (-N)) (min b N)
      let C_sys : Set (Set ℝ) := {s | ∃ a b : ℝ, s = Set.Ioo a b}
      have h_gen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom C_sys := by
        refine le_antisymm ?_ ?_
        · rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Ioo_rat]
          refine MeasurableSpace.generateFrom_mono ?_
          intro s hs_rat
          simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs_rat
          rcases hs_rat with ⟨q, r, _, rfl⟩
          exact ⟨q, r, rfl⟩
        · refine MeasurableSpace.generateFrom_le ?_
          rintro s ⟨a, b, rfl⟩
          exact measurableSet_Ioo
      refine (@MeasurableSpace.induction_on_inter ℝ _ (fun s _ => ∫ x in s, f x ∂μN = 0)
        C_sys h_gen ?_ ?_ ?_ ?_ ?_) s hs
      · rintro _ ⟨a₁, b₁, rfl⟩ _ ⟨a₂, b₂, rfl⟩ _
        exact ⟨max a₁ a₂, min b₁ b₂, Set.Ioo_inter_Ioo⟩
      · exact MeasureTheory.setIntegral_empty
      · rintro _ ⟨a, b, rfl⟩
        exact h_inter_Ioo a b
      · intro t ht h_int_t
        have h_univ : ∫ x, f x ∂μN = 0 := by
          simpa [μN] using h_Ioo_zero (-N : ℝ) N
        have h_add := MeasureTheory.integral_add_compl ht (hf.integrableOn (s := Set.Ioo (-N : ℝ) N))
        rw [h_int_t, zero_add, h_univ] at h_add
        exact h_add
      · intro g h_disj h_meas h_int_g
        have h_sum := MeasureTheory.integral_iUnion h_meas h_disj
          (hf.integrableOn (s := Set.Ioo (-N : ℝ) N)).integrableOn
        rw [tsum_congr h_int_g, tsum_zero] at h_sum
        exact h_sum
    exact hf.integrableOn.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => h_all s hs
  rw [Filter.EventuallyEq, ae_iff]
  have h_sub : {x : ℝ | ¬f x = 0} ⊆ ⋃ N : ℕ, {x : ℝ | x ∈ Set.Ioo (-N : ℝ) N ∧ ¬f x = 0} := by
    intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    refine Set.mem_iUnion.mpr ⟨N, ?_, hx⟩
    exact abs_lt.mp hN
  refine measure_mono_null h_sub (measure_iUnion_null fun N => ?_)
  have hN := h_ae_N N
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply'] at hN
  · have h_eq_set : {x : ℝ | x ∈ Set.Ioo (-N : ℝ) N ∧ ¬f x = 0} =
        {a | ¬f a = 0} ∩ Set.Ioo (-N : ℝ) N := by
      ext x; exact and_comm
    rw [h_eq_set]
    exact hN
  · exact measurableSet_Ioo

/-- **Hardy's Uncertainty Principle**: If `f : ℝ → ℂ` is measurable, `a > 0`, `b > 0` with
`a * b > 1`, and for some `C : ℝ`:
- `‖f x‖ ≤ C * Real.exp (-Real.pi * a * x ^ 2)` for all `x : ℝ`,
- `‖∫ x : ℝ, f x * Complex.exp (-2 * ↑Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))‖ ≤ C * Real.exp (-Real.pi * b * ξ ^ 2)`
  for all `ξ : ℝ`,
then `f =ᵐ[volume] 0`. -/
theorem hardys_uncertainty_principle {f : ℝ → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1 < a * b)
    (hf_bd : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-Real.pi * a * x ^ 2))
    (hf_hat_bd : ∀ ξ : ℝ,
      ‖∫ x : ℝ, f x * Complex.exp (-2 * ↑Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))‖ ≤
        C * Real.exp (-Real.pi * b * ξ ^ 2)) :
    f =ᵐ[volume] 0 := by
  have _ := hb
  have hC : 0 ≤ C := by
    have h0 := hf_bd 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one] at h0
    exact (norm_nonneg (f 0)).trans h0
  have hf_int : Integrable f := by
    refine (integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi * a) |>.const_mul C).mono'
      hf_meas (Filter.Eventually.of_forall fun x => ?_)
    simpa [neg_mul] using hf_bd x
  let F : ℂ → ℂ := fun z =>
    ∫ x : ℝ, f x * Complex.exp (-2 * ↑Real.pi * Complex.I * (x : ℂ) * z)
  have hF_integrable : ∀ z : ℂ,
      Integrable (fun x : ℝ => f x * Complex.exp (-2 * ↑Real.pi * Complex.I * (x : ℂ) * z)) := by
    intro z
    have h_bd : Integrable (fun x : ℝ => C * Real.exp (Real.pi / a * z.im ^ 2) *
        Real.exp (-(Real.pi * a) * (x - z.im / a) ^ 2)) :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi * a)).comp_sub_right (z.im / a)).const_mul _
    refine h_bd.mono' (hf_meas.mul (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
    have h_re : (-2 * ↑Real.pi * Complex.I * (x : ℂ) * z).re = 2 * Real.pi * x * z.im := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [norm_mul, Complex.norm_exp, h_re]
    have h_sq : -Real.pi * a * x ^ 2 + 2 * Real.pi * x * z.im =
        Real.pi / a * z.im ^ 2 + (-(Real.pi * a) * (x - z.im / a) ^ 2) := by
      field_simp [ha.ne']
      ring
    calc ‖f x‖ * Real.exp (2 * Real.pi * x * z.im)
        ≤ (C * Real.exp (-Real.pi * a * x ^ 2)) * Real.exp (2 * Real.pi * x * z.im) := by
          gcongr; exact hf_bd x
      _ = C * Real.exp (Real.pi / a * z.im ^ 2) * Real.exp (-(Real.pi * a) * (x - z.im / a) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, h_sq, Real.exp_add, mul_assoc]
  have hF_diff : Differentiable ℂ F := by
    intro z₀
    let r : ℝ := 1
    let bound : ℝ → ℝ := fun x =>
      2 * Real.pi * |x| * (C * Real.exp (-Real.pi * a * x ^ 2 + 2 * Real.pi * |x| * (‖z₀‖ + 1)))
    have h_bound_int : Integrable bound := by
      let δ : ℝ := Real.pi * a / 2
      have hδ : 0 < δ := by positivity
      have h_dom : ∀ x : ℝ, ‖bound x‖ ≤
          (2 * Real.pi * C * Real.exp (Real.pi / (2 * a) * (2 * (‖z₀‖ + 1)) ^ 2)) *
            (|x| * Real.exp (-δ * x ^ 2)) := fun x => by
        dsimp only [bound]
        rw [Real.norm_of_nonneg (by positivity)]
        have h_ineq : -Real.pi * a * x ^ 2 + 2 * Real.pi * |x| * (‖z₀‖ + 1) ≤
            Real.pi / (2 * a) * (2 * (‖z₀‖ + 1)) ^ 2 + (-δ * x ^ 2) := by
          have h_alg : -Real.pi * a * x ^ 2 + 2 * Real.pi * |x| * (‖z₀‖ + 1) =
              Real.pi / (2 * a) * (2 * (‖z₀‖ + 1)) ^ 2 + (-δ * x ^ 2) -
                Real.pi * a / 2 * (|x| - 2 * (‖z₀‖ + 1) / a) ^ 2 := by
            dsimp only [δ]
            rw [← sq_abs x]
            field_simp [ha.ne']
            ring
          linarith [show 0 ≤ Real.pi * a / 2 * (|x| - 2 * (‖z₀‖ + 1) / a) ^ 2 by positivity]
        calc 2 * Real.pi * |x| * (C * Real.exp (-Real.pi * a * x ^ 2 + 2 * Real.pi * |x| * (‖z₀‖ + 1)))
            ≤ 2 * Real.pi * |x| *
                (C * Real.exp (Real.pi / (2 * a) * (2 * (‖z₀‖ + 1)) ^ 2 + (-δ * x ^ 2))) := by
              gcongr
          _ = 2 * Real.pi * C * Real.exp (Real.pi / (2 * a) * (2 * (‖z₀‖ + 1)) ^ 2) *
                (|x| * Real.exp (-δ * x ^ 2)) := by
              rw [Real.exp_add]; ring
      have h_abs_int : Integrable (fun x : ℝ => |x| * Real.exp (-δ * x ^ 2)) := by
        have h_le : ∀ x : ℝ, ‖|x| * Real.exp (-δ * x ^ 2)‖ ≤
            Real.exp (1 / (2 * δ)) * Real.exp (-(δ / 2) * x ^ 2) := fun x => by
          rw [Real.norm_of_nonneg (by positivity)]
          have hx_le : |x| ≤ Real.exp (δ / 2 * x ^ 2 + 1 / (2 * δ)) := by
            have h1 : |x| ≤ δ / 2 * x ^ 2 + 1 / (2 * δ) := by
              have h_alg : δ / 2 * x ^ 2 + 1 / (2 * δ) - |x| = (δ * |x| - 1) ^ 2 / (2 * δ) := by
                rw [← sq_abs x]; field_simp [hδ.ne']; ring
              linarith [div_nonneg (sq_nonneg (δ * |x| - 1)) (by positivity : 0 ≤ 2 * δ)]
            exact h1.trans (Real.add_one_le_exp _ |>.trans' (by linarith))
          calc |x| * Real.exp (-δ * x ^ 2)
              ≤ Real.exp (δ / 2 * x ^ 2 + 1 / (2 * δ)) * Real.exp (-δ * x ^ 2) := by gcongr
            _ = Real.exp (1 / (2 * δ)) * Real.exp (-(δ / 2) * x ^ 2) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        exact ((integrable_exp_neg_mul_sq (by positivity : 0 < δ / 2)).const_mul _).mono'
          (by fun_prop) (Filter.Eventually.of_forall h_le)
      exact (h_abs_int.const_mul _).mono' (by fun_prop) (Filter.Eventually.of_forall h_dom)
    let F' : ℂ → ℝ → ℂ := fun z x =>
      f x * (-2 * ↑Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (x : ℂ) * z)
    have h_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z x => f x * Complex.exp (-2 * ↑Real.pi * Complex.I * (x : ℂ) * z))
      (F' := F') (x₀ := z₀) (s := Metric.ball z₀ 1) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      (Filter.Eventually.of_forall fun z => (hf_meas.mul (by fun_prop)))
      (hF_integrable z₀)
      (by fun_prop)
      (Filter.Eventually.of_forall fun x z hz => by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
          calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
            _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ ≤ 1 + ‖z₀‖ := by linarith
            _ = ‖z₀‖ + 1 := add_comm _ _
        have h_re : (-2 * ↑Real.pi * Complex.I * (x : ℂ) * z).re ≤ 2 * Real.pi * |x| * (‖z₀‖ + 1) := by
          have h1 : (-2 * ↑Real.pi * Complex.I * (x : ℂ) * z).re ≤
              ‖-2 * ↑Real.pi * Complex.I * (x : ℂ) * z‖ := Complex.re_le_norm _
          have h2 : ‖-2 * ↑Real.pi * Complex.I * (x : ℂ) * z‖ = 2 * Real.pi * |x| * ‖z‖ := by
            simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs]
          calc (-2 * ↑Real.pi * Complex.I * (x : ℂ) * z).re ≤ 2 * Real.pi * |x| * ‖z‖ := h1.trans_eq h2
            _ ≤ 2 * Real.pi * |x| * (‖z₀‖ + 1) := by gcongr
        dsimp only [F', bound]
        rw [norm_mul, norm_mul, show (-2 * ↑Real.pi * Complex.I * (x : ℂ)) = -(2 * ↑Real.pi * Complex.I * (x : ℂ)) by ring,
          norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        calc ‖f x‖ * (2 * Real.pi * |x|) * Real.exp (-(2 * ↑Real.pi * Complex.I * (x : ℂ)) * z).re
            = ‖f x‖ * (2 * Real.pi * |x|) * Real.exp (-2 * ↑Real.pi * Complex.I * (x : ℂ) * z).re := by
              congr 3; ring
          _ ≤ (C * Real.exp (-Real.pi * a * x ^ 2)) * (2 * Real.pi * |x|) *
                Real.exp (2 * Real.pi * |x| * (‖z₀‖ + 1)) := by
              gcongr; exact hf_bd x
          _ = 2 * Real.pi * |x| * (C * Real.exp (-Real.pi * a * x ^ 2 + 2 * Real.pi * |x| * (‖z₀‖ + 1))) := by
              rw [Real.exp_add]; ring)
      h_bound_int
      (Filter.Eventually.of_forall fun x z _ => by
        have hd : HasDerivAt (fun w : ℂ => Complex.exp (-2 * ↑Real.pi * Complex.I * (x : ℂ) * w))
            (Complex.exp (-2 * ↑Real.pi * Complex.I * (x : ℂ) * z) * (-2 * ↑Real.pi * Complex.I * (x : ℂ))) z := by
          have hl : HasDerivAt (fun w : ℂ => (-2 * ↑Real.pi * Complex.I * (x : ℂ)) * w)
              (-2 * ↑Real.pi * Complex.I * (x : ℂ)) z := by
            simpa using (hasDerivAt_id z).const_mul (-2 * ↑Real.pi * Complex.I * (x : ℂ))
          exact hl.cexp
        simpa [F', mul_assoc, mul_left_comm, mul_comm] using hd.const_mul (f x))
    exact h_deriv.2.differentiableAt
  have hF_growth : ∀ z : ℂ, ‖F z‖ ≤ (C / Real.sqrt a) * Real.exp (Real.pi / a * z.im ^ 2) := by
    intro z
    calc ‖F z‖ ≤ ∫ x : ℝ, ‖f x * Complex.exp (-2 * ↑Real.pi * Complex.I * (x : ℂ) * z)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, C * Real.exp (Real.pi / a * z.im ^ 2) *
            Real.exp (-(Real.pi * a) * (x - z.im / a) ^ 2) := by
          refine MeasureTheory.integral_mono (hF_integrable z).norm
            (((integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi * a)).comp_sub_right
              (z.im / a)).const_mul _) fun x => ?_
          have h_re : (-2 * ↑Real.pi * Complex.I * (x : ℂ) * z).re = 2 * Real.pi * x * z.im := by
            simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              Complex.re_ofNat, Complex.im_ofNat]
            ring
          rw [norm_mul, Complex.norm_exp, h_re]
          have h_sq : -Real.pi * a * x ^ 2 + 2 * Real.pi * x * z.im =
              Real.pi / a * z.im ^ 2 + (-(Real.pi * a) * (x - z.im / a) ^ 2) := by
            field_simp [ha.ne']; ring
          calc ‖f x‖ * Real.exp (2 * Real.pi * x * z.im)
              ≤ (C * Real.exp (-Real.pi * a * x ^ 2)) * Real.exp (2 * Real.pi * x * z.im) := by
                gcongr; exact hf_bd x
            _ = C * Real.exp (Real.pi / a * z.im ^ 2) * Real.exp (-(Real.pi * a) * (x - z.im / a) ^ 2) := by
                rw [mul_assoc, ← Real.exp_add, h_sq, Real.exp_add, mul_assoc]
      _ = C * Real.exp (Real.pi / a * z.im ^ 2) * (1 / Real.sqrt a) := by
          rw [MeasureTheory.integral_const_mul,
            integral_sub_right_eq_self (fun x => Real.exp (-(Real.pi * a) * x ^ 2)) (z.im / a),
            integral_gaussian]
          congr 1
          rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
          field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, Real.sqrt_ne_zero'.mpr ha]
      _ = (C / Real.sqrt a) * Real.exp (Real.pi / a * z.im ^ 2) := by ring
  have hF_decay : ∀ ξ : ℝ, ‖F ξ‖ ≤ C * Real.exp (-Real.pi * b * ξ ^ 2) := fun ξ => hf_hat_bd ξ
  have hαβ : Real.pi / a < Real.pi * b := by
    rw [div_lt_iff₀ ha]
    nlinarith [Real.pi_pos]
  have hF_zero := entire_eq_zero_of_im_sq_and_real_decay hF_diff (by positivity) hαβ
    hC (div_nonneg hC (Real.sqrt_nonneg a)) hF_growth (fun ξ => by simpa [neg_mul] using hF_decay ξ)
  exact ae_eq_zero_of_fourierIntegral_eq_zero hf_int fun ξ => congrFun hF_zero (ξ : ℂ)

end HardysUncertainty
