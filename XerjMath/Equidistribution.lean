module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weyl's Equidistribution Theorem (Xerj Math Q3984052)

This file formalizes Weyl's criterion (1916) and Weyl's equidistribution theorem for
irrational rotations:

1. **Weyl's criterion (continuous 1-periodic functions, `weyl_criterion_continuous` and
   `weyl_criterion_real`)**: A sequence `x : ℕ → ℝ` satisfies
   `(1 / N) * ∑ n < N, f (x n) → ∫ t in 0..1, f t` for every continuous 1-periodic
   function `f` if and only if for every nonzero integer `k : ℤ`,
   `(1 / N) * ∑ n < N, exp (2πi k x_n) → 0`.
2. **Interval equidistribution from Weyl's criterion (`tendsto_card_fract_mem_Icc_of_weyl`,
   `tendsto_card_fract_mem_Ico_of_weyl`, `tendsto_card_fract_mem_Ioo_of_weyl`)**:
   If `x` satisfies Weyl's exponential-sum criterion, then for every `0 ≤ a ≤ b ≤ 1`,
   `#{n < N | Int.fract (x n) ∈ I} / N → b - a` for `I = Icc a b`, `Ico a b`, `Ioo a b`.
3. **Weyl's equidistribution theorem for irrational rotations
   (`weyl_equidistribution_continuous`, `weyl_equidistribution_real`,
   `weyl_equidistribution_Icc`, `weyl_equidistribution_Ico`, `weyl_equidistribution_Ioo`)**:
   For any irrational `α : ℝ`, the sequence `n ↦ (n : ℝ) * α` (equivalently `Int.fract (n * α)`)
   satisfies Weyl's criterion and is equidistributed modulo `1`.
-/

open Filter Topology MeasureTheory Finset

public section

namespace Equidistribution

/-- Normalized Weyl exponential sum `(1 / N) ∑_{n < N} exp (2πi k x_n)`. -/
noncomputable def weylExpSum (x : ℕ → ℝ) (k : ℤ) (N : ℕ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N,
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x n : ℂ))

/-- For `T = 1`, `AddCircle.fourier k (t : AddCircle 1) = exp (2πi k t)`. -/
private lemma fourier_one_eq_exp (k : ℤ) (t : ℝ) :
    AddCircle.fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- The interval integral `∫ t in 0..1, exp (2πi k t)` equals `1` if `k = 0` and `0` otherwise. -/
private lemma integral_exp_two_pi_I_mul (k : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ite_false]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hk
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := h1.cexp.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp c = 1 := by
      dsimp [c]
      rw [Complex.exp_eq_one_iff]
      exact ⟨k, by ring⟩
    simp [h1]

/-- For a continuous function `g : C(AddCircle 1, ℂ)`, `t ↦ g (t : AddCircle 1)` is continuous. -/
private lemma continuous_comp_coe (g : C(AddCircle (1 : ℝ), ℂ)) :
    Continuous (fun t : ℝ => g (t : AddCircle (1 : ℝ))) :=
  g.continuous.comp (QuotientAddGroup.continuous_mk)

/-- The set of `g : C(AddCircle 1, ℂ)` whose Birkhoff averages along `x` converge to `∫_0^1 g`. -/
private lemma tendsto_of_mem_weyl_submodule (x : ℕ → ℝ)
    (hweyl : ∀ k : ℤ, k ≠ 0 → Tendsto (weylExpSum x k) atTop (nhds 0))
    (g : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, g (x n : AddCircle (1 : ℝ)))
      atTop (nhds (∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ)))) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  -- Define the submodule `S` of functions satisfying the convergence property.
  let P : C(AddCircle (1 : ℝ), ℂ) → Prop := fun f =>
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f (x n : AddCircle (1 : ℝ)))
      atTop (nhds (∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ))))
  let S : Submodule ℂ C(AddCircle (1 : ℝ), ℂ) :=
    { carrier := {f | P f}
      zero_mem' := by
        simp [P]
      add_mem' := by
        intro f₁ f₂ hf₁ hf₂
        show P (f₁ + f₂)
        unfold P at hf₁ hf₂ ⊢
        have hsum : (fun N : ℕ =>
            ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (f₁ + f₂) (x n : AddCircle (1 : ℝ))) =
            (fun N : ℕ =>
              ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f₁ (x n : AddCircle (1 : ℝ)) +
              ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f₂ (x n : AddCircle (1 : ℝ))) := by
          ext N
          simp [Finset.sum_add_distrib, mul_add]
        rw [hsum]
        have hint : ∫ t in (0 : ℝ)..1, (f₁ + f₂) (t : AddCircle (1 : ℝ)) =
            (∫ t in (0 : ℝ)..1, f₁ (t : AddCircle (1 : ℝ))) +
            (∫ t in (0 : ℝ)..1, f₂ (t : AddCircle (1 : ℝ))) :=
          intervalIntegral.integral_add
            ((continuous_comp_coe f₁).intervalIntegrable 0 1)
            ((continuous_comp_coe f₂).intervalIntegrable 0 1)
        rw [hint]
        exact hf₁.add hf₂
      smul_mem' := by
        intro c f hf
        show P (c • f)
        unfold P at hf ⊢
        have hsmul : (fun N : ℕ =>
            ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (c • f) (x n : AddCircle (1 : ℝ))) =
            (fun N : ℕ =>
              c * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f (x n : AddCircle (1 : ℝ)))) := by
          ext N
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          ring
        rw [hsmul]
        have hint : ∫ t in (0 : ℝ)..1, (c • f) (t : AddCircle (1 : ℝ)) =
            c * ∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ)) := by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact intervalIntegral.integral_const_mul c _
        rw [hint]
        exact hf.const_mul c }
  -- Every Fourier monomial lies in `S`.
  have hfourier : ∀ k : ℤ, AddCircle.fourier (T := (1 : ℝ)) k ∈ S := by
    intro k
    show P (AddCircle.fourier (T := (1 : ℝ)) k)
    unfold P
    simp_rw [fourier_one_eq_exp]
    rw [integral_exp_two_pi_I_mul]
    by_cases hk : k = 0
    · subst hk
      simp only [ite_true]
      have hev : (fun N : ℕ => ((N : ℂ)⁻¹) *
          ∑ n ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I * (0 : ℤ) * (x n : ℂ)))
          =ᶠ[atTop] fun _ => (1 : ℂ) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [inv_mul_cancel₀ hN0]
      exact tendsto_const_nhds.congr' hev.symm
    · simp only [hk, ite_false]
      exact hweyl k hk
  -- `S` is closed in `C(AddCircle 1, ℂ)`.
  have hclosed : IsClosed (S : Set C(AddCircle (1 : ℝ), ℂ)) := by
    rw [← closure_subset_iff_isClosed]
    intro f hf
    show P f
    unfold P
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.mem_closure_iff] at hf
    obtain ⟨h, hhS, hdist⟩ := hf (ε / 3) (by linarith)
    have hnorm : ‖f - h‖ < ε / 3 := by rwa [← dist_eq_norm]
    have hpt : ∀ z : AddCircle (1 : ℝ), ‖f z - h z‖ ≤ ‖f - h‖ := fun z =>
      ContinuousMap.norm_coe_le_norm (f - h) z
    have hlim : Tendsto
        (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, h (x n : AddCircle (1 : ℝ)))
        atTop (nhds (∫ t in (0 : ℝ)..1, h (t : AddCircle (1 : ℝ)))) := hhS
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N₀, hN₀⟩ := hlim (ε / 3) (by linarith)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    set Af := ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f (x n : AddCircle (1 : ℝ))
    set Ah := ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, h (x n : AddCircle (1 : ℝ))
    set If := ∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ))
    set Ih := ∫ t in (0 : ℝ)..1, h (t : AddCircle (1 : ℝ))
    have hd1 : dist Af Ah ≤ ‖f - h‖ := by
      rw [dist_eq_norm]
      have hdiff : Af - Ah = ((N : ℂ)⁻¹) *
          ∑ n ∈ Finset.range N, (f (x n : AddCircle (1 : ℝ)) - h (x n : AddCircle (1 : ℝ))) := by
        dsimp [Af, Ah]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ n ∈ Finset.range N,
          (f (x n : AddCircle (1 : ℝ)) - h (x n : AddCircle (1 : ℝ)))‖ ≤
          (N : ℝ) * ‖f - h‖ := by
        calc ‖∑ n ∈ Finset.range N,
              (f (x n : AddCircle (1 : ℝ)) - h (x n : AddCircle (1 : ℝ)))‖
            ≤ ∑ n ∈ Finset.range N,
              ‖f (x n : AddCircle (1 : ℝ)) - h (x n : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.range N, ‖f - h‖ :=
              Finset.sum_le_sum fun n _ => hpt (x n : AddCircle (1 : ℝ))
          _ = (N : ℝ) * ‖f - h‖ := by simp
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N,
              (f (x n : AddCircle (1 : ℝ)) - h (x n : AddCircle (1 : ℝ)))‖
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖f - h‖) := by gcongr
        _ = ‖f - h‖ := by field_simp [hNpos.ne']
    have hd2 : dist Ah Ih < ε / 3 := hN₀ N hN0
    have hd3 : dist Ih If ≤ ‖f - h‖ := by
      rw [dist_comm, dist_eq_norm]
      have hsub : If - Ih =
          ∫ t in (0 : ℝ)..1, (f (t : AddCircle (1 : ℝ)) - h (t : AddCircle (1 : ℝ))) :=
        (intervalIntegral.integral_sub
          ((continuous_comp_coe f).intervalIntegrable 0 1)
          ((continuous_comp_coe h).intervalIntegrable 0 1)).symm
      rw [hsub]
      calc ‖∫ t in (0 : ℝ)..1, (f (t : AddCircle (1 : ℝ)) - h (t : AddCircle (1 : ℝ)))‖
          ≤ ‖f - h‖ * |(1 : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hpt _
        _ = ‖f - h‖ := by simp
    linarith [dist_triangle Af Ah If, dist_triangle Ah Ih If]
  -- Since the span of Fourier monomials is dense in `C(AddCircle 1, ℂ)`, `S = ⊤`.
  have hspan_le : Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ))) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hfourier k
  have htop : (Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ)))).topologicalClosure ≤ S := by
    intro f hf
    exact hclosed.closure_subset_iff.mpr hspan_le hf
  rw [AddCircle.span_fourier_closure_eq_top] at htop
  exact htop trivial

/-- **Weyl's criterion (1916)** for complex-valued continuous 1-periodic functions. -/
theorem weyl_criterion_continuous (x : ℕ → ℝ) :
    (∀ f : ℝ → ℂ, Continuous f → Function.Periodic f 1 →
      Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f (x n))
        atTop (nhds (∫ t in (0 : ℝ)..1, f t))) ↔
    (∀ k : ℤ, k ≠ 0 → Tendsto (weylExpSum x k) atTop (nhds 0)) := by
  constructor
  · intro h k hk
    have hcont : Continuous (fun t : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) := by fun_prop
    have hper : Function.Periodic (fun t : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) 1 := by
      intro t
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((t + 1 : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) *
          Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      dsimp only
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hres := h _ hcont hper
    rw [integral_exp_two_pi_I_mul] at hres
    unfold weylExpSum
    simpa [hk] using hres
  · intro hweyl f hf_cont hf_per
    let g : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨hf_per.lift, by
        rw [isQuotientMap_quotient_mk'.continuous_iff]
        convert hf_cont using 1
        ext t
        exact Function.Periodic.lift_coe hf_per t⟩
    have hg_eq : ∀ t : ℝ, g (t : AddCircle (1 : ℝ)) = f t := fun t =>
      Function.Periodic.lift_coe hf_per t
    simpa [hg_eq] using tendsto_of_mem_weyl_submodule x hweyl g

/-- **Weyl's criterion** for real-valued continuous 1-periodic functions. -/
theorem weyl_criterion_real (x : ℕ → ℝ)
    (hweyl : ∀ k : ℤ, k ≠ 0 → Tendsto (weylExpSum x k) atTop (nhds 0))
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Function.Periodic f 1) :
    Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N, f (x n))
      atTop (nhds (∫ t in (0 : ℝ)..1, f t)) := by
  have hc := (weyl_criterion_continuous x).mpr hweyl (fun t => (f t : ℂ))
    (Complex.continuous_ofReal.comp hf_cont) (fun t => by simp [hf_per t])
  have hre := (Complex.continuous_re.tendsto _).comp hc
  have hfn : (fun N : ℕ => ((((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (f (x n) : ℂ))).re) =
      (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N, f (x n)) := by
    ext N
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint : (∫ t in (0 : ℝ)..1, (f t : ℂ)).re = ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  simpa [Function.comp_def, hfn, hint] using hre

/-! ### Interval equidistribution from Weyl's criterion -/

/-- A continuous piecewise-linear trapezoid bump on `[0, 1]` vanishing outside `(a, b)` and
equal to `1` on `[a + δ, b - δ]`. -/
private noncomputable def trapBump (a b δ : ℝ) (t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - a) / δ) ((b - t) / δ)))

private lemma trapBump_nonneg (a b δ t : ℝ) : 0 ≤ trapBump a b δ t :=
  le_max_left _ _

private lemma trapBump_le_one (a b δ t : ℝ) : trapBump a b δ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma trapBump_zero_of_le_left {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a) :
    trapBump a b δ t = 0 := by
  unfold trapBump
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

private lemma trapBump_zero_of_ge_right {a b δ t : ℝ} (hδ : 0 < δ) (ht : b ≤ t) :
    trapBump a b δ t = 0 := by
  unfold trapBump
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

private lemma trapBump_one_of_mem {a b δ t : ℝ} (hδ : 0 < δ)
    (h1 : a + δ ≤ t) (h2 : t ≤ b - δ) : trapBump a b δ t = 1 := by
  unfold trapBump
  have hL : 1 ≤ (t - a) / δ := (one_le_div hδ).mpr (by linarith)
  have hR : 1 ≤ (b - t) / δ := (one_le_div hδ).mpr (by linarith)
  rw [min_eq_left (le_min hL hR), max_eq_right zero_le_one]

private lemma continuous_trapBump_fract {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 < δ) :
    Continuous (fun t : ℝ => trapBump a b δ (Int.fract t)) := by
  have htrap_cont : Continuous (trapBump a b δ) := by
    unfold trapBump; fun_prop
  have h0 : trapBump a b δ 0 = 0 := trapBump_zero_of_le_left hδ ha
  have h1 : trapBump a b δ 1 = 0 := trapBump_zero_of_ge_right hδ hb
  -- Check continuity at every `t₀ : ℝ`
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases hint : ∃ m : ℤ, t₀ = m
  · rcases hint with ⟨m, rfl⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont0 := Metric.continuousAt_iff.mp (htrap_cont.continuousAt (x := 0)) ε hε
    have hcont1 := Metric.continuousAt_iff.mp (htrap_cont.continuousAt (x := 1)) ε hε
    obtain ⟨r₀, hr₀, hbd₀⟩ := hcont0
    obtain ⟨r₁, hr₁, hbd₁⟩ := hcont1
    refine ⟨min (min r₀ r₁) (1 / 2), by positivity, fun t ht => ?_⟩
    have hlt_half : |t - (m : ℝ)| < 1 / 2 := by
      rw [Real.dist_eq] at ht
      exact lt_of_lt_of_le ht (min_le_right _ _)
    have hlt₀ : |t - (m : ℝ)| < r₀ := by
      rw [Real.dist_eq] at ht
      exact lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _))
    have hlt₁ : |t - (m : ℝ)| < r₁ := by
      rw [Real.dist_eq] at ht
      exact lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_right _ _))
    rw [Int.fract_intCast, h0]
    by_cases hge : (m : ℝ) ≤ t
    · have hfl : ⌊t⌋ = m := by
        rw [Int.floor_eq_iff]
        exact ⟨hge, by linarith [(abs_lt.mp hlt_half).2]⟩
      have hfr : Int.fract t = t - (m : ℝ) := by rw [Int.fract, hfl]
      rw [hfr]
      have hd : dist (t - (m : ℝ)) 0 < r₀ := by simpa [Real.dist_eq] using hlt₀
      simpa [h0] using hbd₀ hd
    · push Not at hge
      have hfl : ⌊t⌋ = m - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith [(abs_lt.mp hlt_half).1], by linarith⟩
      have hfr : Int.fract t = t - (m : ℝ) + 1 := by
        rw [Int.fract, hfl]; push_cast; ring
      rw [hfr]
      have hd : dist (t - (m : ℝ) + 1) 1 < r₁ := by
        simpa [Real.dist_eq, add_sub_cancel_right] using hlt₁
      simpa [h1] using hbd₁ hd
  · -- `t₀` is not an integer, so `Int.fract` is continuous at `t₀`!
    have hfl_lt : (⌊t₀⌋ : ℝ) < t₀ := by
      rcases lt_or_eq_of_le (Int.floor_le t₀) with hlt | heq
      · exact hlt
      · exact absurd ⟨⌊t₀⌋, heq.symm⟩ hint
    have hfr_cont : ContinuousAt Int.fract t₀ := by
      have hev : Int.fract =ᶠ[nhds t₀] fun t => t - (⌊t₀⌋ : ℝ) := by
        filter_upwards [Ioo_mem_nhds hfl_lt (Int.lt_floor_add_one t₀)] with t ht
        have hfl : ⌊t⌋ = ⌊t₀⌋ := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
        rw [Int.fract, hfl]
      exact (continuousAt_id.sub continuousAt_const).congr hev.symm
    exact htrap_cont.continuousAt.comp hfr_cont

/-- Lower bound for open-interval hit frequency under Weyl's criterion. -/
private lemma eventually_card_fract_mem_Ioo_ge (x : ℕ → ℝ)
    (hweyl : ∀ k : ℤ, k ≠ 0 → Tendsto (weylExpSum x k) atTop (nhds 0))
    {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (b - a) - ε < ((#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo a b} : ℝ) / (N : ℝ)) := by
  by_cases hsmall : b - a < ε
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hnn : 0 ≤ ((#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo a b} : ℝ) / (N : ℝ)) := by
      positivity
    linarith
  · push Not at hsmall
    set δ : ℝ := ε / 4
    have hδ : 0 < δ := by positivity
    have h2δ : 2 * δ < b - a := by dsimp [δ]; linarith
    set g : ℝ → ℝ := fun t => trapBump a b δ (Int.fract t)
    have hg_cont : Continuous g := continuous_trapBump_fract ha hb hδ
    have hg_per : Function.Periodic g 1 := fun t => by simp [g]
    have hlim := weyl_criterion_real x hweyl hg_cont hg_per
    -- Lower bound `∫ t in 0..1, g t ≥ (b - a) - 2 * δ`.
    have hint_ge : (b - a) - 2 * δ ≤ ∫ t in (0 : ℝ)..1, g t := by
      have hg_eq_ae : Set.EqOn g (trapBump a b δ) (Set.Ico 0 1) := by
        intro t ht
        dsimp [g]
        rw [Int.fract_eq_self.mpr ht]
      have hint_eq : ∫ t in (0 : ℝ)..1, g t = ∫ t in (0 : ℝ)..1, trapBump a b δ t := by
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        rw [← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
        exact setIntegral_congr_fun measurableSet_Ico hg_eq_ae
      rw [hint_eq]
      have htrap_cont : Continuous (trapBump a b δ) := by unfold trapBump; fun_prop
      have h1 : ∫ t in (0 : ℝ)..(a + δ), trapBump a b δ t ≥ 0 :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => trapBump_nonneg a b δ t
      have h3 : ∫ t in (b - δ)..1, trapBump a b δ t ≥ 0 :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => trapBump_nonneg a b δ t
      have h2 : ∫ t in (a + δ)..(b - δ), trapBump a b δ t = (b - a) - 2 * δ := by
        have heq : Set.EqOn (trapBump a b δ) (fun _ => (1 : ℝ)) (Set.uIcc (a + δ) (b - δ)) := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact trapBump_one_of_mem hδ ht.1 ht.2
        rw [intervalIntegral.integral_congr heq]
        simp
        ring
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (htrap_cont.intervalIntegrable (μ := volume) 0 (a + δ))
        (htrap_cont.intervalIntegrable (μ := volume) (a + δ) 1)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (htrap_cont.intervalIntegrable (μ := volume) (a + δ) (b - δ))
        (htrap_cont.intervalIntegrable (μ := volume) (b - δ) 1)
      linarith
    have hδ_lt : 2 * δ < ε := by dsimp [δ]; linarith
    have hev := (tendsto_order.mp hlim).1 ((b - a) - ε) (by linarith)
    filter_upwards [hev, eventually_ge_atTop 1] with N hN_lim hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_le : ∑ n ∈ Finset.range N, g (x n) ≤
        (#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo a b} : ℝ) := by
      have h1 : ∑ n ∈ Finset.range N, g (x n) ≤
          ∑ n ∈ Finset.range N, (if Int.fract (x n) ∈ Set.Ioo a b then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro n _
        by_cases hmem : Int.fract (x n) ∈ Set.Ioo a b
        · simp only [hmem, ite_true]; exact trapBump_le_one _ _ _ _
        · simp only [hmem, ite_false]
          simp only [Set.mem_Ioo, not_and_or, not_lt] at hmem
          rcases hmem with hle | hge
          · rw [show g (x n) = 0 from trapBump_zero_of_le_left hδ hle]
          · rw [show g (x n) = 0 from trapBump_zero_of_ge_right hδ hge]
      simpa [Finset.sum_boole] using h1
    have hdiv : ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N, g (x n) ≤
        ((#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo a b} : ℝ) / (N : ℝ)) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
    linarith

/-- **Interval equidistribution (`Icc`)**: Under Weyl's criterion, the fraction of `n < N` with
`Int.fract (x n) ∈ [a, b]` converges to `b - a`. -/
theorem tendsto_card_fract_mem_Icc_of_weyl (x : ℕ → ℝ)
    (hweyl : ∀ k : ℤ, k ≠ 0 → Tendsto (weylExpSum x k) atTop (nhds 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ =>
      ((#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Icc a b} : ℝ) / (N : ℝ)))
      atTop (nhds (b - a)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlo := eventually_card_fract_mem_Ioo_ge x hweyl ha hab hb hε
  have hleft := eventually_card_fract_mem_Ioo_ge x hweyl le_rfl ha (hab.trans hb) (half_pos hε)
  have hright := eventually_card_fract_mem_Ioo_ge x hweyl (ha.trans hab) hb le_rfl (half_pos hε)
  have hev := (hlo.and (hleft.and hright)).and (eventually_ge_atTop 1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, hN1⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  -- `Ioo a b ⊆ Icc a b` gives the lower bound
  have hsub_lo : #{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo a b} ≤
      #{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Icc a b} :=
    Finset.card_le_card fun n hn => by
      simp only [mem_filter, Set.mem_Ioo, Set.mem_Icc] at hn ⊢
      exact ⟨hn.1, hn.2.1.le, hn.2.2.le⟩
  have hlo_cc : (b - a) - ε <
      (#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Icc a b} : ℝ) / (N : ℝ) := by
    have : (#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo a b} : ℝ) / (N : ℝ) ≤
        (#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Icc a b} : ℝ) / (N : ℝ) := by
      gcongr
    linarith
  -- Disjointness of `Ioo 0 a`, `Icc a b`, `Ioo b 1` inside `range N` gives the upper bound
  have hdisj1 : Disjoint
      {n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo 0 a}
      {n ∈ Finset.range N | Int.fract (x n) ∈ Set.Icc a b} := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [mem_filter, Set.mem_Ioo, Set.mem_Icc] at hn1 hn2
    linarith
  have hdisj2 : Disjoint
      ({n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo 0 a} ∪
       {n ∈ Finset.range N | Int.fract (x n) ∈ Set.Icc a b})
      {n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo b 1} := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [mem_union, mem_filter, Set.mem_Ioo, Set.mem_Icc] at hn1 hn2
    rcases hn1 with h | h <;> linarith
  have hcard_sum :
      #{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo 0 a} +
      #{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Icc a b} +
      #{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo b 1} ≤ N := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
    calc _ ≤ #(Finset.range N) := Finset.card_le_card (by
            intro n hn
            simp only [mem_union, mem_filter] at hn
            rcases hn with (h | h) | h <;> exact h.1)
      _ = N := Finset.card_range N
  have hdiv_sum :
      (#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo 0 a} : ℝ) / (N : ℝ) +
      (#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Icc a b} : ℝ) / (N : ℝ) +
      (#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo b 1} : ℝ) / (N : ℝ) ≤ 1 := by
    rw [← add_div, ← add_div, div_le_one hNpos]
    exact_mod_cast hcard_sum
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Interval equidistribution (`Ico`)**: Under Weyl's criterion, the fraction of `n < N` with
`Int.fract (x n) ∈ [a, b)` converges to `b - a`. -/
theorem tendsto_card_fract_mem_Ico_of_weyl (x : ℕ → ℝ)
    (hweyl : ∀ k : ℤ, k ≠ 0 → Tendsto (weylExpSum x k) atTop (nhds 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ =>
      ((#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ico a b} : ℝ) / (N : ℝ)))
      atTop (nhds (b - a)) := by
  have hcc := tendsto_card_fract_mem_Icc_of_weyl x hweyl ha hab hb
  rw [Metric.tendsto_atTop] at hcc ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hcc ε hε
  have hlo := eventually_card_fract_mem_Ioo_ge x hweyl ha hab hb hε
  rw [Filter.eventually_atTop] at hlo
  obtain ⟨N₂, hN₂⟩ := hlo
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
  have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
  have hle1 : #{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo a b} ≤
      #{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ico a b} :=
    Finset.card_le_card fun n hn => by
      simp only [mem_filter, Set.mem_Ioo, Set.mem_Ico] at hn ⊢
      exact ⟨hn.1, hn.2.1.le, hn.2.2⟩
  have hle2 : #{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ico a b} ≤
      #{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Icc a b} :=
    Finset.card_le_card fun n hn => by
      simp only [mem_filter, Set.mem_Ico, Set.mem_Icc] at hn ⊢
      exact ⟨hn.1, hn.2.1, hn.2.2.le⟩
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hd1 : (#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo a b} : ℝ) / (N : ℝ) ≤
      (#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ico a b} : ℝ) / (N : ℝ) := by gcongr
  have hd2 : (#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ico a b} : ℝ) / (N : ℝ) ≤
      (#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Icc a b} : ℝ) / (N : ℝ) := by gcongr
  rw [Real.dist_eq, abs_lt] at h1 ⊢
  constructor <;> linarith

/-- **Interval equidistribution (`Ioo`)**: Under Weyl's criterion, the fraction of `n < N` with
`Int.fract (x n) ∈ (a, b)` converges to `b - a`. -/
theorem tendsto_card_fract_mem_Ioo_of_weyl (x : ℕ → ℝ)
    (hweyl : ∀ k : ℤ, k ≠ 0 → Tendsto (weylExpSum x k) atTop (nhds 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ =>
      ((#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo a b} : ℝ) / (N : ℝ)))
      atTop (nhds (b - a)) := by
  have hcc := tendsto_card_fract_mem_Icc_of_weyl x hweyl ha hab hb
  rw [Metric.tendsto_atTop] at hcc ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hcc ε hε
  have hlo := eventually_card_fract_mem_Ioo_ge x hweyl ha hab hb hε
  rw [Filter.eventually_atTop] at hlo
  obtain ⟨N₂, hN₂⟩ := hlo
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
  have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
  have hle : #{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo a b} ≤
      #{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Icc a b} :=
    Finset.card_le_card fun n hn => by
      simp only [mem_filter, Set.mem_Ioo, Set.mem_Icc] at hn ⊢
      exact ⟨hn.1, hn.2.1.le, hn.2.2.le⟩
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hd : (#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Ioo a b} : ℝ) / (N : ℝ) ≤
      (#{n ∈ Finset.range N | Int.fract (x n) ∈ Set.Icc a b} : ℝ) / (N : ℝ) := by gcongr
  rw [Real.dist_eq, abs_lt] at h1 ⊢
  constructor <;> linarith

/-! ### Weyl's equidistribution theorem for irrational rotations -/

/-- Exponential sum cancellation for irrational rotations `n ↦ n * α`. -/
theorem weylExpSum_irrational_tendsto_zero {α : ℝ} (hα : Irrational α) (k : ℤ) (hk : k ≠ 0) :
    Tendsto (weylExpSum (fun n : ℕ => (n : ℝ) * α) k) atTop (nhds 0) := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ))
  have hz_ne : z ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hkm : (k : ℂ) * (α : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2piI
      linear_combination hm
    have hkm_real : (k : ℝ) * α = (m : ℝ) := by
      exact_mod_cast hkm
    have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hrat : α = ((m / k : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hk_real, mul_comm]
      exact hkm_real
    exact hα ⟨(m / k : ℚ), hrat.symm⟩
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]
    have : (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) =
        ((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hden_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (ε * ‖z - 1‖))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [dist_zero_right]
  have hsum_eq : ∑ n ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((n : ℝ) * α : ℝ) : ℂ)) =
      ∑ n ∈ Finset.range N, z ^ n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [z]
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  unfold weylExpSum
  rw [hsum_eq, geom_sum_eq hz_ne, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
  have hnum : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hz_norm, one_pow]; norm_num
  have hbound : (N : ℝ)⁻¹ * (‖z ^ N - 1‖ / ‖z - 1‖) ≤ 2 / ((N : ℝ) * ‖z - 1‖) := by
    rw [inv_mul_eq_div, div_div, mul_comm ‖z - 1‖ (N : ℝ)]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hlt : 2 / ((N : ℝ) * ‖z - 1‖) < ε := by
    rw [div_lt_iff₀ (mul_pos hNpos hden_pos)]
    have hgt : 2 / (ε * ‖z - 1‖) < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN0)
    have := (div_lt_iff₀ (mul_pos hε hden_pos)).mp hgt
    linarith
  exact lt_of_le_of_lt hbound hlt

/-- **Weyl's equidistribution theorem** (complex continuous 1-periodic functions):
for any irrational `α : ℝ`, `(1 / N) ∑_{n < N} f (n * α) → ∫ t in 0..1, f t`. -/
theorem weyl_equidistribution_continuous {α : ℝ} (hα : Irrational α)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_per : Function.Periodic f 1) :
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f ((n : ℝ) * α))
      atTop (nhds (∫ t in (0 : ℝ)..1, f t)) :=
  (weyl_criterion_continuous _).mpr (weylExpSum_irrational_tendsto_zero hα) f hf_cont hf_per

/-- **Weyl's equidistribution theorem** (real continuous 1-periodic functions):
for any irrational `α : ℝ`, `(1 / N) ∑_{n < N} f (n * α) → ∫ t in 0..1, f t`. -/
theorem weyl_equidistribution_real {α : ℝ} (hα : Irrational α)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Function.Periodic f 1) :
    Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N, f ((n : ℝ) * α))
      atTop (nhds (∫ t in (0 : ℝ)..1, f t)) :=
  weyl_criterion_real _ (weylExpSum_irrational_tendsto_zero hα) hf_cont hf_per

/-- **Weyl's equidistribution theorem (`Icc`)**:
for any irrational `α : ℝ` and `0 ≤ a ≤ b ≤ 1`,
`#{n < N | Int.fract (n * α) ∈ [a, b]} / N → b - a`. -/
theorem weyl_equidistribution_Icc {α : ℝ} (hα : Irrational α)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ =>
      ((((Finset.range N).filter fun n : ℕ =>
          Int.fract ((n : ℝ) * α) ∈ Set.Icc a b).card : ℝ) / (N : ℝ)))
      atTop (nhds (b - a)) :=
  tendsto_card_fract_mem_Icc_of_weyl (fun n : ℕ => (n : ℝ) * α)
    (weylExpSum_irrational_tendsto_zero hα) ha hab hb

/-- **Weyl's equidistribution theorem (`Ico`)**:
for any irrational `α : ℝ` and `0 ≤ a ≤ b ≤ 1`,
`#{n < N | Int.fract (n * α) ∈ [a, b)} / N → b - a`. -/
theorem weyl_equidistribution_Ico {α : ℝ} (hα : Irrational α)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ =>
      ((((Finset.range N).filter fun n : ℕ =>
          Int.fract ((n : ℝ) * α) ∈ Set.Ico a b).card : ℝ) / (N : ℝ)))
      atTop (nhds (b - a)) :=
  tendsto_card_fract_mem_Ico_of_weyl (fun n : ℕ => (n : ℝ) * α)
    (weylExpSum_irrational_tendsto_zero hα) ha hab hb

/-- **Weyl's equidistribution theorem (`Ioo`)**:
for any irrational `α : ℝ` and `0 ≤ a ≤ b ≤ 1`,
`#{n < N | Int.fract (n * α) ∈ (a, b)} / N → b - a`. -/
theorem weyl_equidistribution_Ioo {α : ℝ} (hα : Irrational α)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ =>
      ((((Finset.range N).filter fun n : ℕ =>
          Int.fract ((n : ℝ) * α) ∈ Set.Ioo a b).card : ℝ) / (N : ℝ)))
      atTop (nhds (b - a)) :=
  tendsto_card_fract_mem_Ioo_of_weyl (fun n : ℕ => (n : ℝ) * α)
    (weylExpSum_irrational_tendsto_zero hα) ha hab hb

end Equidistribution

end
