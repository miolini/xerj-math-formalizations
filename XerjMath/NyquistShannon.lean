module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nyquist-Shannon Sampling Theorem

We formalize the Nyquist-Shannon (Whittaker-Shannon) sampling theorem in Lean 4:
for any `B > 0` and any square-integrable spectrum `fHat ∈ L²([-B, B], ℂ)`,
the `B`-bandlimited signal
`f(t) = ∫ ω in (-B)..B, fHat ω * exp(2π i ω t)`
is exactly reconstructed from its uniform samples at rate `2B` via the
cardinal series
`HasSum (fun n : ℤ => f (n / (2 * B)) * normalizedSinc (2 * B * t - n)) (f t)`.

We also prove:
- `sampling_series_continuous`: specialization to continuous spectra on `[-B, B]`.
- `sampling_cardinal_orthogonality` and `sampling_at_sample_point`: Kronecker-delta property at sample points.
- `sampling_uniqueness`: two `B`-bandlimited `L²` signals agreeing at all sample points `n / (2B)` are identical.
- `sampling_parseval_energy`: sample energy identity `∑' n : ℤ, ‖f (n / (2B))‖^2 = 2B * ∫ ω in (-B)..B, ‖fHat ω‖^2`.
-/

open MeasureTheory Set Complex Real intervalIntegral

public section

namespace NyquistShannon

/-- Normalized cardinal sine function `sinc_norm(x) = sin(π x) / (π x)` (with `sinc_norm(0) = 1`). -/
noncomputable def normalizedSinc (x : ℝ) : ℝ :=
  Real.sinc (Real.pi * x)

theorem normalizedSinc_zero : normalizedSinc 0 = 1 := by
  simp [normalizedSinc]

theorem normalizedSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    normalizedSinc x = Real.sin (Real.pi * x) / (Real.pi * x) :=
  Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)

theorem normalizedSinc_neg (x : ℝ) : normalizedSinc (-x) = normalizedSinc x := by
  simp [normalizedSinc, mul_neg]

theorem abs_normalizedSinc_le_one (x : ℝ) : |normalizedSinc x| ≤ 1 :=
  Real.abs_sinc_le_one (Real.pi * x)

@[fun_prop]
theorem continuous_normalizedSinc : Continuous normalizedSinc := by
  unfold normalizedSinc
  fun_prop

/-- At integer arguments `n : ℤ`, `normalizedSinc n` equals `1` if `n = 0` and `0` otherwise. -/
theorem normalizedSinc_int (n : ℤ) :
    normalizedSinc (n : ℝ) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [normalizedSinc_zero]
  · have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [normalizedSinc_of_ne_zero hn']
    have hsin : Real.sin (Real.pi * (n : ℝ)) = 0 := by
      rw [mul_comm]
      exact Real.sin_int_mul_pi n
    simp [hn, hsin]

/-- Cardinal orthogonality at sample points: `normalizedSinc (k - n) = if k = n then 1 else 0`. -/
theorem sampling_cardinal_orthogonality (k n : ℤ) :
    normalizedSinc ((k : ℝ) - (n : ℝ)) = if k = n then 1 else 0 := by
  by_cases hkn : k = n
  · subst hkn; simp [normalizedSinc_zero]
  · have hkns : k - n ≠ 0 := sub_ne_zero.mpr hkn
    rw [show (k : ℝ) - (n : ℝ) = ((k - n : ℤ) : ℝ) by push_cast; ring, normalizedSinc_int]
    simp [hkn, hkns]

/-- Integral of `exp(2π i ω x)` over `[-B, B]` equals `2B * normalizedSinc(2B x)`. -/
theorem integral_cexp_symm {B : ℝ} (hB : 0 < B) (x : ℝ) :
    (∫ ω in (-B)..B, Complex.exp (2 * Real.pi * Complex.I * ((ω : ℂ) * (x : ℂ)))) =
      ((2 * B : ℝ) : ℂ) * (normalizedSinc (2 * B * x) : ℂ) := by
  by_cases hx : x = 0
  · subst hx
    simp [normalizedSinc_zero]
    ring
  · set c : ℂ := 2 * Real.pi * Complex.I * (x : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, ofReal_eq_zero, Real.pi_ne_zero,
        I_ne_zero, or_self, hx, not_false_eq_true]
    have hderiv : ∀ ω ∈ Set.uIcc (-B) B,
        HasDerivAt (fun ω : ℝ => Complex.exp (c * (ω : ℂ)) / c)
          (Complex.exp (2 * Real.pi * Complex.I * ((ω : ℂ) * (x : ℂ)))) ω := by
      intro ω _
      have h1 : HasDerivAt (fun ω : ℝ => c * (ω : ℂ)) c ω := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ω)).const_mul c
      have h2 := h1.cexp.div_const c
      have hval : Complex.exp (c * (ω : ℂ)) * c / c =
          Complex.exp (2 * Real.pi * Complex.I * ((ω : ℂ) * (x : ℂ))) := by
        rw [mul_div_cancel_right₀ _ hc]
        congr 1; simp only [c]; ring
      rwa [hval] at h2
    have hint : IntervalIntegrable
        (fun ω : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((ω : ℂ) * (x : ℂ)))) volume (-B) B :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_pos : c * (B : ℂ) = ((2 * Real.pi * B * x : ℝ) : ℂ) * Complex.I := by
      simp only [c]; push_cast; ring
    have hexp_neg : c * ((-B : ℝ) : ℂ) = -(((2 * Real.pi * B * x : ℝ) : ℂ) * Complex.I) := by
      simp only [c]; push_cast; ring
    rw [hexp_pos, hexp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg]
    have h2Bx : 2 * B * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hB.ne') hx
    rw [normalizedSinc_of_ne_zero h2Bx]
    have hpi : Real.pi * (2 * B * x) = 2 * Real.pi * B * x := by ring
    rw [hpi]
    push_cast
    have hden : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) ≠ 0 := hc
    have hden2 : (Real.pi : ℂ) * (2 * (B : ℂ) * (x : ℂ)) ≠ 0 := by
      norm_cast
      exact mul_ne_zero Real.pi_ne_zero h2Bx
    simp only [c]
    field_simp [hden, hden2]
    ring

/-- A `B`-bandlimited signal synthesized from its frequency spectrum `fHat` on `[-B, B]`. -/
noncomputable def bandlimitedSignal (B : ℝ) (fHat : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ ω in (-B)..B, fHat ω * Complex.exp (2 * Real.pi * Complex.I * ((ω : ℂ) * (t : ℂ)))

section SamplingTheorem

private theorem memLp_of_continuousOn_Ioc {B : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-B) B)) :
    MemLp f 2 (volume.restrict (Set.Ioc (-B) B)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hmem : MemLp f 2 (volume.restrict (Set.Icc (-B) B)) := by
    refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C ?_
    exact ae_restrict_of_forall_mem measurableSet_Icc hC
  exact hmem.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)

private theorem memLp_cexp_Ioc {B : ℝ} (t : ℝ) :
    MemLp (fun ω : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((ω : ℂ) * (t : ℂ)))) 2
      (volume.restrict (Set.Ioc (-B) B)) :=
  memLp_of_continuousOn_Ioc (by fun_prop : Continuous _).continuousOn

private theorem liftIoc_mul {T a : ℝ} [Fact (0 < T)] (f g : ℝ → ℂ) (z : AddCircle T) :
    AddCircle.liftIoc T a f z * AddCircle.liftIoc T a g z =
      AddCircle.liftIoc T a (fun ω => f ω * g ω) z :=
  rfl

private theorem liftIoc_star {T a : ℝ} [Fact (0 < T)] (f : ℝ → ℂ) (z : AddCircle T) :
    star (AddCircle.liftIoc T a f z) = AddCircle.liftIoc T a (fun ω => star (f ω)) z :=
  rfl

private theorem liftIoc_comp_fourier {T a : ℝ} [Fact (0 < T)] (f : ℝ → ℂ) (n : ℤ)
    (z : AddCircle T) :
    AddCircle.liftIoc T a f z * AddCircle.fourier n z =
      AddCircle.liftIoc T a (fun ω => f ω * AddCircle.fourier n (ω : AddCircle T)) z := by
  simp only [AddCircle.liftIoc, Function.comp_apply]
  congr 2
  exact ((AddCircle.equivIoc T a).symm_apply_apply z).symm

/-- **Nyquist-Shannon sampling theorem** (`L²` spectrum version):
for `B > 0` and `fHat ∈ L²([-B, B], ℂ)`, the `B`-bandlimited signal `f = bandlimitedSignal B fHat`
satisfies the Whittaker-Shannon sampling series at every `t : ℝ`. -/
theorem sampling_series_L2 {B : ℝ} (hB : 0 < B) {fHat : ℝ → ℂ}
    (hfHat : MemLp fHat 2 (volume.restrict (Set.Ioc (-B) B))) (t : ℝ) :
    HasSum
      (fun n : ℤ =>
        bandlimitedSignal B fHat ((n : ℝ) / (2 * B)) *
          (normalizedSinc (2 * B * t - (n : ℝ)) : ℂ))
      (bandlimitedSignal B fHat t) := by
  set T : ℝ := 2 * B
  have hT : Fact (0 < T) := ⟨by dsimp [T]; linarith⟩
  have hTB : -B + T = B := by dsimp [T]; ring
  have hfHat' : MemLp fHat 2 (volume.restrict (Set.Ioc (-B) (-B + T))) := by
    rwa [hTB]
  have hF_mem : MemLp (AddCircle.liftIoc T (-B) fHat) 2 (@AddCircle.haarAddCircle T hT) :=
    hfHat'.memLp_liftIoc.haarAddCircle
  let F : Lp ℂ 2 (@AddCircle.haarAddCircle T hT) := hF_mem.toLp (AddCircle.liftIoc T (-B) fHat)
  let e_fn : ℝ → ℂ := fun ω => Complex.exp (-2 * Real.pi * Complex.I * ((ω : ℂ) * (t : ℂ)))
  have he_mem : MemLp e_fn 2 (volume.restrict (Set.Ioc (-B) (-B + T))) := by
    rw [hTB]
    exact memLp_cexp_Ioc t
  have hE_mem : MemLp (AddCircle.liftIoc T (-B) e_fn) 2 (@AddCircle.haarAddCircle T hT) :=
    he_mem.memLp_liftIoc.haarAddCircle
  let E : Lp ℂ 2 (@AddCircle.haarAddCircle T hT) := hE_mem.toLp (AddCircle.liftIoc T (-B) e_fn)
  -- Step 1: L² Fourier series of F paired with E
  have hL2 := AddCircle.hasSum_fourier_series_L2 F
  have hinner_sum :
      HasSum (fun n : ℤ => AddCircle.fourierCoeff F n * inner ℂ E (AddCircle.fourierLp 2 n))
        (inner ℂ E F) := by
    have hmap := (innerSL ℂ E).hasSum hL2
    refine hmap.congr_fun fun n => ?_
    simp only [innerSL_apply_apply, inner_smul_right]
  -- Step 2: Evaluate `inner ℂ E F`
  have hEF : inner ℂ E F = ((T : ℂ)⁻¹) * bandlimitedSignal B fHat t := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun z => inner ℂ (E z) (F z)) =ᵐ[@AddCircle.haarAddCircle T hT]
        (fun z => AddCircle.liftIoc T (-B) (fun ω => star (e_fn ω) * fHat ω) z) := by
      filter_upwards [hE_mem.coeFn_toLp, hF_mem.coeFn_toLp] with z hzE hzF
      dsimp only [E, F]
      rw [RCLike.inner_apply', hzE, hzF]
      rfl
    rw [integral_congr_ae hae, AddCircle.integral_haarAddCircle,
      AddCircle.integral_liftIoc_eq_intervalIntegral, hTB, Complex.real_smul, Complex.ofReal_inv]
    congr 1
    refine intervalIntegral.integral_congr fun ω _ => ?_
    simp only [e_fn, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  -- Step 3: Evaluate `AddCircle.fourierCoeff F n`
  have hcoeff : ∀ n : ℤ,
      AddCircle.fourierCoeff F n = ((T : ℂ)⁻¹) * bandlimitedSignal B fHat (-(n : ℝ) / (2 * B)) := by
    intro n
    have hae : (fun z => @AddCircle.fourier T (-n) z • F z) =ᵐ[@AddCircle.haarAddCircle T hT]
        (fun z => @AddCircle.fourier T (-n) z • AddCircle.liftIoc T (-B) fHat z) := by
      filter_upwards [hF_mem.coeFn_toLp] with z hzF
      dsimp only [F]
      rw [hzF]
    change ∫ z : AddCircle T, @AddCircle.fourier T (-n) z • F z ∂AddCircle.haarAddCircle = _
    rw [integral_congr_ae hae]
    change AddCircle.fourierCoeff (AddCircle.liftIoc T (-B) fHat) n = _
    rw [AddCircle.fourierCoeff_liftIoc_eq, AddCircle.fourierCoeffOn_eq_integral, hTB,
      show B - (-B) = T by dsimp [T]; ring, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, one_div]
    congr 1
    refine intervalIntegral.integral_congr fun ω _ => ?_
    simp only [AddCircle.fourier_coe_apply, smul_eq_mul]
    rw [mul_comm]
    congr 1
    congr 1
    dsimp [T]
    push_cast
    ring
  -- Step 4: Evaluate `inner ℂ E (AddCircle.fourierLp 2 n)`
  have hbasis : ∀ n : ℤ,
      inner ℂ E (AddCircle.fourierLp 2 n) = (normalizedSinc (2 * B * t + (n : ℝ)) : ℂ) := by
    intro n
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun z => inner ℂ (E z) ((AddCircle.fourierLp 2 n) z)) =ᵐ[@AddCircle.haarAddCircle T hT]
        (fun z => AddCircle.liftIoc T (-B)
          (fun ω => star (e_fn ω) * @AddCircle.fourier T n (ω : AddCircle T)) z) := by
      filter_upwards [hE_mem.coeFn_toLp, AddCircle.coeFn_fourierLp 2 n] with z hzE hzn
      dsimp only [E]
      rw [RCLike.inner_apply', hzE, hzn]
      exact liftIoc_comp_fourier (fun ω => star (e_fn ω)) n z
    rw [integral_congr_ae hae, AddCircle.integral_haarAddCircle,
      AddCircle.integral_liftIoc_eq_intervalIntegral, hTB, Complex.real_smul, Complex.ofReal_inv]
    have hint_eq : (∫ ω in (-B)..B, star (e_fn ω) * @AddCircle.fourier T n (ω : AddCircle T)) =
        ∫ ω in (-B)..B, Complex.exp (2 * Real.pi * Complex.I *
          ((ω : ℂ) * ((t + (n : ℝ) / (2 * B) : ℝ) : ℂ))) := by
      refine intervalIntegral.integral_congr fun ω _ => ?_
      simp only [e_fn, AddCircle.fourier_coe_apply, Complex.star_def, ← Complex.exp_conj, map_mul,
        map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      congr 1
      dsimp [T]
      push_cast
      field_simp [hB.ne']
    rw [hint_eq, integral_cexp_symm hB (t + (n : ℝ) / (2 * B))]
    have h2B_eq : 2 * B * (t + (n : ℝ) / (2 * B)) = 2 * B * t + (n : ℝ) := by
      field_simp [hB.ne']
    rw [h2B_eq]
    have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.out.ne'
    dsimp [T] at hT_ne ⊢
    rw [← mul_assoc, inv_mul_cancel₀ hT_ne, one_mul]
  -- Step 5: Combine and reindex `n ↦ -n`
  rw [hEF] at hinner_sum
  simp_rw [hcoeff, hbasis] at hinner_sum
  have hscaled := hinner_sum.mul_left (T : ℂ)
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.out.ne'
  have hscaled_rhs : (T : ℂ) * ((T : ℂ)⁻¹ * bandlimitedSignal B fHat t) =
      bandlimitedSignal B fHat t := by
    rw [← mul_assoc, mul_inv_cancel₀ hT_ne, one_mul]
  rw [hscaled_rhs] at hscaled
  have hscaled' :
      HasSum (fun n : ℤ =>
        bandlimitedSignal B fHat (-(n : ℝ) / (2 * B)) * (normalizedSinc (2 * B * t + (n : ℝ)) : ℂ))
        (bandlimitedSignal B fHat t) :=
    hscaled.congr_fun fun n => by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hT_ne, one_mul]
  rw [← (Equiv.neg ℤ).hasSum_iff]
  refine hscaled'.congr_fun fun n => ?_
  simp only [Function.comp_def, Equiv.neg_apply, Int.cast_neg, neg_neg, sub_eq_add_neg]
  rfl

/-- **Nyquist-Shannon sampling theorem** for continuous spectra on `[-B, B]`. -/
theorem sampling_series_continuous {B : ℝ} (hB : 0 < B) {fHat : ℝ → ℂ}
    (hfHat : ContinuousOn fHat (Set.Icc (-B) B)) (t : ℝ) :
    HasSum
      (fun n : ℤ =>
        bandlimitedSignal B fHat ((n : ℝ) / (2 * B)) *
          (normalizedSinc (2 * B * t - (n : ℝ)) : ℂ))
      (bandlimitedSignal B fHat t) :=
  sampling_series_L2 hB (memLp_of_continuousOn_Ioc hfHat) t

/-- **Sampling uniqueness theorem**: if two `B`-bandlimited `L²` signals agree at all Nyquist
sample points `n / (2B)` (`n : ℤ`), then they are equal everywhere. -/
theorem sampling_uniqueness {B : ℝ} (hB : 0 < B) {fHat₁ fHat₂ : ℝ → ℂ}
    (hf₁ : MemLp fHat₁ 2 (volume.restrict (Set.Ioc (-B) B)))
    (hf₂ : MemLp fHat₂ 2 (volume.restrict (Set.Ioc (-B) B)))
    (hsamples : ∀ n : ℤ,
      bandlimitedSignal B fHat₁ ((n : ℝ) / (2 * B)) =
        bandlimitedSignal B fHat₂ ((n : ℝ) / (2 * B))) :
    ∀ t : ℝ, bandlimitedSignal B fHat₁ t = bandlimitedSignal B fHat₂ t := by
  intro t
  have h1 := sampling_series_L2 hB hf₁ t
  have h2 := sampling_series_L2 hB hf₂ t
  have h1' : HasSum
      (fun n : ℤ =>
        bandlimitedSignal B fHat₂ ((n : ℝ) / (2 * B)) *
          (normalizedSinc (2 * B * t - (n : ℝ)) : ℂ))
      (bandlimitedSignal B fHat₁ t) := by
    refine h1.congr_fun fun n => ?_
    rw [hsamples n]
  exact h1'.unique h2

/-- **Parseval's energy identity for Nyquist samples**:
the sum of squared magnitudes of the Nyquist samples equals `2B` times the spectral `L²` energy. -/
theorem sampling_parseval_energy {B : ℝ} (hB : 0 < B) {fHat : ℝ → ℂ}
    (hfHat : MemLp fHat 2 (volume.restrict (Set.Ioc (-B) B))) :
    HasSum (fun n : ℤ => ‖bandlimitedSignal B fHat ((n : ℝ) / (2 * B))‖ ^ 2)
      ((2 * B) * ∫ ω in (-B)..B, ‖fHat ω‖ ^ 2) := by
  have h2B : -B < B := by linarith
  have hparseval := AddCircle.hasSum_sq_fourierCoeffOn h2B hfHat
  have hcoeff : ∀ n : ℤ,
      AddCircle.fourierCoeffOn h2B fHat n =
        ((2 * B : ℝ) : ℂ)⁻¹ * bandlimitedSignal B fHat (-(n : ℝ) / (2 * B)) := by
    intro n
    rw [AddCircle.fourierCoeffOn_eq_integral, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, one_div]
    have hsub : B - (-B) = 2 * B := by ring
    rw [hsub]
    congr 1
    refine intervalIntegral.integral_congr fun ω _ => ?_
    simp only [AddCircle.fourier_coe_apply, smul_eq_mul]
    rw [mul_comm]
    congr 1
    congr 1
    push_cast
    ring
  have hnorm : ∀ n : ℤ,
      ‖AddCircle.fourierCoeffOn h2B fHat n‖ ^ 2 =
        (2 * B)⁻¹ ^ 2 * ‖bandlimitedSignal B fHat (-(n : ℝ) / (2 * B))‖ ^ 2 := by
    intro n
    rw [hcoeff n, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      mul_pow]
  have hparseval' := hparseval.congr_fun fun n => (hnorm n).symm
  have hscaled := hparseval'.mul_left ((2 * B) ^ 2)
  have h2B_ne : 2 * B ≠ 0 := by linarith
  have hsub : B - (-B) = 2 * B := by ring
  rw [hsub, smul_eq_mul] at hscaled
  have hscaled_rhs : (2 * B) ^ 2 * ((2 * B)⁻¹ * ∫ ω in (-B)..B, ‖fHat ω‖ ^ 2) =
      (2 * B) * ∫ ω in (-B)..B, ‖fHat ω‖ ^ 2 := by
    field_simp [h2B_ne]
  rw [hscaled_rhs] at hscaled
  have hscaled' : HasSum
      (fun n : ℤ => ‖bandlimitedSignal B fHat (-(n : ℝ) / (2 * B))‖ ^ 2)
      ((2 * B) * ∫ ω in (-B)..B, ‖fHat ω‖ ^ 2) :=
    hscaled.congr_fun fun n => by field_simp [h2B_ne]
  rw [← (Equiv.neg ℤ).hasSum_iff]
  refine hscaled'.congr_fun fun n => ?_
  simp only [Function.comp_def, Equiv.neg_apply, Int.cast_neg]

end SamplingTheorem

end NyquistShannon
