module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace GirsanovTheorem

open MeasureTheory ProbabilityTheory Real ENNReal

/-! ### Part 1: Cameron-Martin-Girsanov Theorem on `ℝ` and `ℝ^n` -/

/-- One-dimensional Doléans-Dade exponential weight `exp(θ z - ½ θ²)`. -/
noncomputable def doleansDade1D (θ z : ℝ) : ℝ :=
  Real.exp (θ * z - (1 / 2 : ℝ) * θ ^ 2)

@[fun_prop]
private lemma measurable_doleansDade1D (θ : ℝ) : Measurable (doleansDade1D θ) :=
  ((measurable_const.mul measurable_id).sub measurable_const).exp

/-- Product of `gaussianPDF 0 1 z` and `doleansDade1D θ z` equals `gaussianPDF θ 1 z`. -/
private lemma gaussianPDF_mul_doleansDade1D (θ z : ℝ) :
    gaussianPDF 0 1 z * ENNReal.ofReal (doleansDade1D θ z) = gaussianPDF θ 1 z := by
  have h_real : gaussianPDFReal 0 1 z * doleansDade1D θ z = gaussianPDFReal θ 1 z := by
    simp only [gaussianPDFReal, doleansDade1D, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z), h_real]

/-- **Cameron-Martin-Girsanov theorem (1D)**:
Reweighting `gaussianReal 0 1` by `doleansDade1D θ` yields `gaussianReal θ 1`. -/
theorem cameron_martin_girsanov_1d_withDensity (θ : ℝ) :
    (gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal (doleansDade1D θ z)) =
      gaussianReal θ 1 := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  rw [gaussianReal_of_var_ne_zero 0 hv, gaussianReal_of_var_ne_zero θ hv,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1)
      (by fun_prop : Measurable (fun z => ENNReal.ofReal (doleansDade1D θ z)))]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact gaussianPDF_mul_doleansDade1D θ z

/-- Expectation of `doleansDade1D θ` under `gaussianReal 0 1` is `1`. -/
theorem cameron_martin_girsanov_1d_expectation (θ : ℝ) :
    ∫ z, doleansDade1D θ z ∂(gaussianReal 0 1) = 1 := by
  have h_pos : ∀ z, 0 ≤ doleansDade1D θ z := fun z => Real.exp_nonneg _
  have h_lint : ∫⁻ z, ENNReal.ofReal (doleansDade1D θ z) ∂(gaussianReal 0 1) = 1 := by
    have h_wd := cameron_martin_girsanov_1d_withDensity θ
    have h_univ := congr_arg (fun μ : Measure ℝ => μ Set.univ) h_wd
    simpa [withDensity_apply _ MeasurableSet.univ, measure_univ] using h_univ
  have h_meas : Measurable (doleansDade1D θ) :=
    ((measurable_const.mul measurable_id).sub measurable_const).exp
  have h_fin : HasFiniteIntegral (doleansDade1D θ) (gaussianReal 0 1) := by
    rw [HasFiniteIntegral]
    have h_enorm : (fun z => ‖doleansDade1D θ z‖ₑ) = fun z => ENNReal.ofReal (doleansDade1D θ z) := by
      funext z
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h_pos z)]
    rw [h_enorm, h_lint]
    exact ENNReal.one_lt_top
  have h_int : Integrable (doleansDade1D θ) (gaussianReal 0 1) :=
    ⟨h_meas.aestronglyMeasurable, h_fin⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h_pos) h_int.aestronglyMeasurable]
  simp [h_lint]

/-- Under `dℚ = doleansDade1D θ d(gaussianReal 0 1)`, `z ↦ z - θ` is standard Gaussian `N(0, 1)`. -/
theorem cameron_martin_girsanov_1d (θ : ℝ) :
    ((gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal (doleansDade1D θ z))).map
        (fun z => z - θ) = gaussianReal 0 1 := by
  rw [cameron_martin_girsanov_1d_withDensity, gaussianReal_map_sub_const]
  simp

/-- **Cameron-Martin-Girsanov theorem (1D random variable on a probability space)**:
If `Z ~ N(0, 1)` under `ℙ`, then under `dℚ = exp(θ Z - ½ θ²) dℙ`, `ℚ` is a probability
measure and `Z - θ ~ N(0, 1)` under `ℚ`. -/
theorem cameron_martin_girsanov_1d_rv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZ_law : P.map Z = gaussianReal 0 1) (θ : ℝ) :
    let M : Ω → ℝ := fun ω => doleansDade1D θ (Z ω)
    let Q : Measure Ω := P.withDensity (fun ω => ENNReal.ofReal (M ω))
    IsProbabilityMeasure Q ∧ ∫ ω, M ω ∂P = 1 ∧ Q.map (fun ω => Z ω - θ) = gaussianReal 0 1 := by
  intro M Q
  have hM_meas : Measurable M :=
    ((measurable_const.mul measurable_id).sub measurable_const).exp.comp hZ
  have h_map_wd : Q.map Z =
      (gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal (doleansDade1D θ z)) := by
    rw [← hZ_law]
    ext s hs
    rw [Measure.map_apply hZ hs, withDensity_apply _ (hZ hs), withDensity_apply _ hs]
    exact (setLIntegral_map hs (ENNReal.measurable_ofReal.comp (measurable_doleansDade1D θ)) hZ).symm
  have h_univ : Q Set.univ = 1 := by
    have h1 := congr_arg (fun μ : Measure ℝ => μ Set.univ) h_map_wd
    rw [Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ] at h1
    rw [h1, cameron_martin_girsanov_1d_withDensity, measure_univ]
  have h_prob : IsProbabilityMeasure Q := ⟨h_univ⟩
  have h_exp : ∫ ω, M ω ∂P = 1 := by
    have h_eq : ∫ ω, M ω ∂P = ∫ z, doleansDade1D θ z ∂(P.map Z) := by
      rw [integral_map hZ.aemeasurable]
      exact ((measurable_const.mul measurable_id).sub measurable_const).exp.aestronglyMeasurable
    rw [h_eq, hZ_law]
    exact cameron_martin_girsanov_1d_expectation θ
  have h_shifted : Q.map (fun ω => Z ω - θ) = gaussianReal 0 1 := by
    have h_comp : (fun ω => Z ω - θ) = (fun z => z - θ) ∘ Z := rfl
    rw [h_comp, ← Measure.map_map (measurable_sub_const θ) hZ, h_map_wd,
      cameron_martin_girsanov_1d_withDensity, gaussianReal_map_sub_const]
    simp
  exact ⟨h_prob, h_exp, h_shifted⟩

/-- Standard Gaussian measure `N(0, I_n)` on `Fin n → ℝ`. -/
noncomputable def stdGaussian (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

/-- Vector Doléans-Dade exponential weight `exp(⟨θ, z⟩ - ½ ‖θ‖²)` on `Fin n → ℝ`. -/
noncomputable def doleansDadeVec {n : ℕ} (θ z : Fin n → ℝ) : ℝ :=
  Real.exp ((∑ i : Fin n, θ i * z i) - (1 / 2 : ℝ) * ∑ i : Fin n, θ i ^ 2)

private lemma doleansDadeVec_eq_prod {n : ℕ} (θ z : Fin n → ℝ) :
    doleansDadeVec θ z = ∏ i : Fin n, doleansDade1D (θ i) (z i) := by
  simp only [doleansDadeVec, doleansDade1D]
  rw [← Real.exp_sum]
  congr 1
  simp [Finset.sum_sub_distrib, Finset.mul_sum]

private lemma lintegral_pi_prod {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ z : Fin n → ℝ, ∏ i : Fin n, f i (z i) ∂(stdGaussian n) =
      ∏ i : Fin n, ∫⁻ x : ℝ, f i x ∂(gaussianReal 0 1) := by
  induction n with
  | zero => simp [stdGaussian]
  | succ m ih =>
      let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
      have he : MeasurePreserving e (stdGaussian (m + 1))
          ((gaussianReal 0 1).prod (stdGaussian m)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) 0
      have : IsProbabilityMeasure (stdGaussian m) := by dsimp [stdGaussian]; infer_instance
      have h_comp : (∫⁻ z : Fin (m + 1) → ℝ, ∏ i : Fin (m + 1), f i (z i) ∂(stdGaussian (m + 1))) =
          ∫⁻ p : ℝ × (Fin m → ℝ),
            f 0 p.1 * ∏ i : Fin m, f (Fin.succ i) (p.2 i) ∂((gaussianReal 0 1).prod (stdGaussian m)) := by
        rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
        refine lintegral_congr (fun p => ?_)
        rw [Fin.prod_univ_succ]
        rfl
      rw [h_comp, lintegral_prod]
      · have h_in : ∀ x : ℝ, (∫⁻ y : Fin m → ℝ,
            f 0 x * ∏ i : Fin m, f (Fin.succ i) (y i) ∂(stdGaussian m)) =
            f 0 x * ∏ i : Fin m, ∫⁻ t : ℝ, f (Fin.succ i) t ∂(gaussianReal 0 1) := by
          intro x
          have h_prod_m : Measurable (fun y : Fin m → ℝ => ∏ i : Fin m, f (Fin.succ i) (y i)) :=
            Finset.measurable_prod Finset.univ fun (i : Fin m) _ =>
              (hf (Fin.succ i)).comp (measurable_pi_apply i)
          rw [lintegral_const_mul (f 0 x) h_prod_m,
            ih (fun i => f (Fin.succ i)) (fun i => hf (Fin.succ i))]
        simp_rw [h_in]
        rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]
      · exact ((hf 0).comp measurable_fst).mul
          ((Finset.measurable_prod _ fun (i : Fin m) _ =>
            (hf (Fin.succ i)).comp (measurable_pi_apply i)).comp measurable_snd) |>.aemeasurable

/-- **Cameron-Martin-Girsanov theorem (`ℝ^n`)**:
Reweighting `stdGaussian n` by `doleansDadeVec θ` yields `Measure.pi (fun i => gaussianReal (θ i) 1)`,
with expectation `1`, and `z ↦ z - θ` has law `stdGaussian n` under the reweighted measure. -/
theorem cameron_martin_girsanov_pi (n : ℕ) (θ : Fin n → ℝ) :
    (stdGaussian n).withDensity (fun z => ENNReal.ofReal (doleansDadeVec θ z)) =
        Measure.pi (fun i => gaussianReal (θ i) 1) ∧
      ∫ z, doleansDadeVec θ z ∂(stdGaussian n) = 1 ∧
      ((stdGaussian n).withDensity (fun z => ENNReal.ofReal (doleansDadeVec θ z))).map
        (fun z => z - θ) = stdGaussian n := by
  have h_wd : (stdGaussian n).withDensity (fun z => ENNReal.ofReal (doleansDadeVec θ z)) =
      Measure.pi (fun i => gaussianReal (θ i) 1) := by
    refine Measure.pi_eq (fun s hs => ?_) |>.symm
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    have h_prod : (fun z : Fin n → ℝ => ENNReal.ofReal (doleansDadeVec θ z)) =
        fun z => ∏ i : Fin n, ENNReal.ofReal (doleansDade1D (θ i) (z i)) := by
      funext z
      rw [doleansDadeVec_eq_prod]
      exact ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.exp_nonneg _)
    rw [h_prod]
    have h_ind : (Set.univ.pi s).indicator (fun z : Fin n → ℝ =>
          ∏ i : Fin n, ENNReal.ofReal (doleansDade1D (θ i) (z i))) =
        fun z => ∏ i : Fin n, (s i).indicator (fun x => ENNReal.ofReal (doleansDade1D (θ i) x)) (z i) := by
      funext z
      by_cases hz : z ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hz]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
      · rw [Set.indicator_of_notMem hz]
        simp only [Set.mem_univ_pi, not_forall] at hz
        obtain ⟨i, hi⟩ := hz
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs), h_ind]
    have h_meas_ind : ∀ i : Fin n,
        Measurable (fun x => (s i).indicator (fun y => ENNReal.ofReal (doleansDade1D (θ i) y)) x) :=
      fun i => (ENNReal.measurable_ofReal.comp
        ((measurable_const.mul measurable_id).sub measurable_const).exp).indicator (hs i)
    rw [lintegral_pi_prod _ h_meas_ind]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i),
      cameron_martin_girsanov_1d_withDensity (θ i)]
  have h_exp : ∫ z, doleansDadeVec θ z ∂(stdGaussian n) = 1 := by
    have h_pos : ∀ z, 0 ≤ doleansDadeVec θ z := fun z => Real.exp_nonneg _
    have h_lint : ∫⁻ z, ENNReal.ofReal (doleansDadeVec θ z) ∂(stdGaussian n) = 1 := by
      have h1 := congr_arg (fun μ : Measure (Fin n → ℝ) => μ Set.univ) h_wd
      simpa [withDensity_apply _ MeasurableSet.univ, measure_univ] using h1
    have h_meas : Measurable (doleansDadeVec θ) := by
      refine Measurable.exp ((Finset.measurable_sum _ fun i _ =>
        measurable_const.mul (measurable_pi_apply i)).sub measurable_const)
    have h_fin : HasFiniteIntegral (doleansDadeVec θ) (stdGaussian n) := by
      rw [HasFiniteIntegral]
      have h_enorm : (fun z => ‖doleansDadeVec θ z‖ₑ) = fun z => ENNReal.ofReal (doleansDadeVec θ z) := by
        funext z
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h_pos z)]
      rw [h_enorm, h_lint]
      exact ENNReal.one_lt_top
    have h_int : Integrable (doleansDadeVec θ) (stdGaussian n) :=
      ⟨h_meas.aestronglyMeasurable, h_fin⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h_pos) h_int.aestronglyMeasurable]
    simp [h_lint]
  have h_map : ((stdGaussian n).withDensity (fun z => ENNReal.ofReal (doleansDadeVec θ z))).map
      (fun z => z - θ) = stdGaussian n := by
    rw [h_wd]
    refine Measure.pi_eq (fun s hs => ?_) |>.symm
    have h_sub_meas : Measurable (fun z : Fin n → ℝ => z - θ) :=
      measurable_id.sub measurable_const
    rw [Measure.map_apply h_sub_meas (MeasurableSet.univ_pi hs)]
    have h_pre : (fun z : Fin n → ℝ => z - θ) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i => (fun x => x - θ i) ⁻¹' s i) := by
      ext z; simp
    rw [h_pre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Measure.map_apply (measurable_sub_const (θ i)) (hs i),
      gaussianReal_map_sub_const]
    simp
  exact ⟨h_wd, h_exp, h_map⟩

/-! ### Part 2: Discrete-Time Girsanov Theorem for Filtrations -/

/-- Discrete-time Doléans-Dade exponential process
`Z_n(ω) = ∏ k ∈ Finset.range n, exp(θ_k(ω) ΔW_k(ω) - ½ θ_k(ω)²)`. -/
noncomputable def doleansDadeProcess {Ω : Type*} (θ ΔW : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ Finset.range n, doleansDade1D (θ k ω) (ΔW k ω)

/-- Drifted process `W̃_n(ω) = W_n(ω) - ∑ k ∈ Finset.range n, θ_k(ω)`. -/
noncomputable def driftedProcess {Ω : Type*} (W θ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  W n ω - ∑ k ∈ Finset.range n, θ k ω

private lemma doleansDade1D_le_exp_add (C b z : ℝ) (hb : |b| ≤ C) :
    doleansDade1D b z ≤ Real.exp (C * z) + Real.exp ((-C) * z) := by
  have h1 : b * z ≤ C * |z| := by
    calc b * z ≤ |b * z| := le_abs_self _
      _ = |b| * |z| := abs_mul b z
      _ ≤ C * |z| := mul_le_mul_of_nonneg_right hb (abs_nonneg z)
  have h2 : b * z - (1 / 2 : ℝ) * b ^ 2 ≤ C * |z| := by linarith [sq_nonneg b]
  have h3 : Real.exp (C * |z|) ≤ Real.exp (C * z) + Real.exp ((-C) * z) := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      linarith [Real.exp_pos ((-C) * z)]
    · rw [abs_of_neg hz]
      have h_eq : C * (-z) = (-C) * z := by ring
      rw [h_eq]
      linarith [Real.exp_pos (C * z)]
  exact (Real.exp_le_exp.mpr h2).trans h3

private lemma integrable_exp_mul_gaussian (c : ℝ) :
    Integrable (fun z : ℝ => Real.exp (c * z)) (gaussianReal 0 1) := by
  have h_eq : (fun z : ℝ => Real.exp (c * z)) =
      fun z => Real.exp ((1 / 2 : ℝ) * c ^ 2) * doleansDade1D c z := by
    funext z
    simp only [doleansDade1D, ← Real.exp_add]
    congr 1
    ring
  rw [h_eq]
  have h_pos : ∀ z, 0 ≤ doleansDade1D c z := fun z => Real.exp_nonneg _
  have h_lint : ∫⁻ z, ENNReal.ofReal (doleansDade1D c z) ∂(gaussianReal 0 1) = 1 := by
    have h_wd := cameron_martin_girsanov_1d_withDensity c
    have h_univ := congr_arg (fun μ : Measure ℝ => μ Set.univ) h_wd
    simpa [withDensity_apply _ MeasurableSet.univ, measure_univ] using h_univ
  have h_fin : HasFiniteIntegral (doleansDade1D c) (gaussianReal 0 1) := by
    rw [HasFiniteIntegral]
    have h_enorm : (fun z => ‖doleansDade1D c z‖ₑ) = fun z => ENNReal.ofReal (doleansDade1D c z) := by
      funext z; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h_pos z)]
    rw [h_enorm, h_lint]
    exact ENNReal.one_lt_top
  exact Integrable.const_mul ⟨(measurable_doleansDade1D c).aestronglyMeasurable, h_fin⟩ _

private lemma integrable_abs_mul_doleansDade1D (c θ : ℝ) :
    Integrable (fun z : ℝ => |z - c| * doleansDade1D θ z) (gaussianReal 0 1) := by
  have h_bound : ∀ z : ℝ, |z - c| * doleansDade1D θ z ≤
      Real.exp (|z - c|) * (Real.exp (|θ| * z) + Real.exp ((-|θ|) * z)) := by
    intro z
    have h_abs : |z - c| ≤ Real.exp (|z - c|) := by linarith [Real.add_one_le_exp (|z - c|)]
    have h_d := doleansDade1D_le_exp_add (|θ|) θ z le_rfl
    exact mul_le_mul h_abs h_d (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h_exp_abs : ∀ z : ℝ, Real.exp (|z - c|) ≤
      Real.exp (|c|) * (Real.exp z + Real.exp (-z)) := by
    intro z
    have h1 : |z - c| ≤ |z| + |c| := by simpa [sub_eq_add_neg] using abs_add_le z (-c)
    have h2 : Real.exp (|z| + |c|) = Real.exp (|c|) * Real.exp (|z|) := by
      rw [Real.exp_add, mul_comm]
    have h3 : Real.exp (|z|) ≤ Real.exp z + Real.exp (-z) := by
      rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hz]; linarith [Real.exp_pos (-z)]
      · rw [abs_of_neg hz]; linarith [Real.exp_pos z]
    calc Real.exp (|z - c|) ≤ Real.exp (|z| + |c|) := Real.exp_le_exp.mpr h1
      _ = Real.exp (|c|) * Real.exp (|z|) := h2
      _ ≤ Real.exp (|c|) * (Real.exp z + Real.exp (-z)) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
  have h_dom : Integrable (fun z : ℝ =>
      Real.exp (|c|) * (Real.exp ((1 + |θ|) * z) + Real.exp ((1 - |θ|) * z) +
        Real.exp ((-1 + |θ|) * z) + Real.exp ((-1 - |θ|) * z))) (gaussianReal 0 1) := by
    refine (((((integrable_exp_mul_gaussian (1 + |θ|)).add
      (integrable_exp_mul_gaussian (1 - |θ|))).add
      (integrable_exp_mul_gaussian (-1 + |θ|))).add
      (integrable_exp_mul_gaussian (-1 - |θ|))).const_mul (Real.exp (|c|)))
  refine h_dom.mono ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact ((continuous_abs.measurable.comp (measurable_id.sub_const c)).mul
      (measurable_doleansDade1D θ)).aestronglyMeasurable
  · have h_norm : ‖|z - c| * doleansDade1D θ z‖ = |z - c| * doleansDade1D θ z :=
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
    rw [h_norm, Real.norm_of_nonneg (by positivity)]
    have h_step := (h_bound z).trans (mul_le_mul_of_nonneg_right (h_exp_abs z) (by positivity))
    have h_e1 : Real.exp (|c|) * Real.exp z * Real.exp (|θ| * z) =
        Real.exp (|c|) * Real.exp ((1 + |θ|) * z) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h_e2 : Real.exp (|c|) * Real.exp z * Real.exp ((-|θ|) * z) =
        Real.exp (|c|) * Real.exp ((1 - |θ|) * z) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h_e3 : Real.exp (|c|) * Real.exp (-z) * Real.exp (|θ| * z) =
        Real.exp (|c|) * Real.exp ((-1 + |θ|) * z) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h_e4 : Real.exp (|c|) * Real.exp (-z) * Real.exp ((-|θ|) * z) =
        Real.exp (|c|) * Real.exp ((-1 - |θ|) * z) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h_alg : Real.exp (|c|) * (Real.exp z + Real.exp (-z)) * (Real.exp (|θ| * z) + Real.exp ((-|θ|) * z)) =
        Real.exp (|c|) * (Real.exp ((1 + |θ|) * z) + Real.exp ((1 - |θ|) * z) +
          Real.exp ((-1 + |θ|) * z) + Real.exp ((-1 - |θ|) * z)) := by
      calc Real.exp (|c|) * (Real.exp z + Real.exp (-z)) * (Real.exp (|θ| * z) + Real.exp ((-|θ|) * z))
          = Real.exp (|c|) * Real.exp z * Real.exp (|θ| * z) +
              Real.exp (|c|) * Real.exp z * Real.exp ((-|θ|) * z) +
              Real.exp (|c|) * Real.exp (-z) * Real.exp (|θ| * z) +
              Real.exp (|c|) * Real.exp (-z) * Real.exp ((-|θ|) * z) := by ring
        _ = _ := by rw [h_e1, h_e2, h_e3, h_e4]; ring
    linarith

private lemma indepFun_of_indep_comap {Ω β : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} (_hm : m ≤ mΩ)
    {Y : Ω → ℝ} {G : Ω → β} (h_ind : Indep (MeasurableSpace.comap Y inferInstance) m P)
    (hG : @Measurable Ω β m _ G) (_hY : Measurable Y) :
    IndepFun G Y P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 : m.MeasurableSet' (G ⁻¹' s) := hG hs
  have h2 : (MeasurableSpace.comap Y inferInstance).MeasurableSet' (Y ⁻¹' t) := ⟨t, ht, rfl⟩
  simpa using h_ind.symm (G ⁻¹' s) (Y ⁻¹' t) h1 h2

private lemma measurable_mono_dom {Ω β : Type*} {m₁ m₂ : MeasurableSpace Ω} [MeasurableSpace β]
    (hm : m₁ ≤ m₂) {f : Ω → β} (hf : @Measurable Ω β m₁ _ f) : @Measurable Ω β m₂ _ f :=
  fun _ hs => hm _ (hf hs)

private lemma measurable_prod_sub {Ω : Type*} (m : MeasurableSpace Ω) {f θ : Ω → ℝ}
    (hf : @Measurable Ω ℝ m _ f) (hθ : @Measurable Ω ℝ m _ θ) :
    @Measurable Ω (ℝ × ℝ) m _ (fun ω => (f ω, θ ω)) := by
  let _ := m; exact hf.prodMk hθ

private lemma measurable_abs_sub {Ω : Type*} (m : MeasurableSpace Ω) {f : Ω → ℝ}
    (hf : @Measurable Ω ℝ m _ f) :
    @Measurable Ω ℝ m _ (fun ω => |f ω|) := by
  let _ := m; exact continuous_abs.measurable.comp hf

private lemma measurable_indicator_sub {Ω : Type*} (m : MeasurableSpace Ω) {f : Ω → ℝ}
    {A : Set Ω} (hf : @Measurable Ω ℝ m _ f) (hA : @MeasurableSet Ω m A) :
    @Measurable Ω ℝ m _ (A.indicator f) := by
  let _ := m; exact hf.indicator hA

private lemma measurable_doleansDade_step {Ω : Type*} [MeasurableSpace Ω]
    {f θ ΔW : Ω → ℝ} (hf : Measurable f) (hθ : Measurable θ) (hΔW : Measurable ΔW) :
    Measurable (fun ω => f ω * doleansDade1D (θ ω) (ΔW ω)) :=
  hf.mul (((hθ.mul hΔW).sub ((hθ.pow_const 2).const_mul (1 / 2 : ℝ))).exp)

private lemma setIntegral_indep_gaussian {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {f θ Y : Ω → ℝ} (hf : @Measurable Ω ℝ m _ f) (hθ : @Measurable Ω ℝ m _ θ)
    (hY : Measurable Y)
    (h_ind : Indep (MeasurableSpace.comap Y inferInstance) m P)
    (hY_law : P.map Y = gaussianReal 0 1)
    (hf_int : Integrable f P) (hθ_bdd : ∃ C : ℝ, ∀ ω, |θ ω| ≤ C)
    {A : Set Ω} (hA : @MeasurableSet Ω m A) :
    Integrable (fun ω => f ω * doleansDade1D (θ ω) (Y ω)) P ∧
      ∫ ω in A, f ω * doleansDade1D (θ ω) (Y ω) ∂P = ∫ ω in A, f ω ∂P := by
  obtain ⟨C, hC⟩ := hθ_bdd
  let G : Ω → ℝ × ℝ := fun ω => (f ω, θ ω)
  have hG_m : @Measurable Ω (ℝ × ℝ) m _ G := measurable_prod_sub m hf hθ
  have hG : Measurable G := measurable_mono_dom hm hG_m
  have hGY : IndepFun G Y P := indepFun_of_indep_comap m hm h_ind hG_m hY
  have h_prod : P.map (fun ω => (G ω, Y ω)) = (P.map G).prod (gaussianReal 0 1) := by
    rw [← hY_law]
    exact (indepFun_iff_map_prod_eq_prod_map_map hG.aemeasurable hY.aemeasurable).mp hGY
  have h_int_exp : ∫ z : ℝ, (Real.exp (C * z) + Real.exp ((-C) * z)) ∂(gaussianReal 0 1) =
      2 * Real.exp ((1 / 2 : ℝ) * C ^ 2) := by
    have h1 := integral_add (integrable_exp_mul_gaussian C) (integrable_exp_mul_gaussian (-C))
    have hC1 : ∫ z : ℝ, Real.exp (C * z) ∂(gaussianReal 0 1) = Real.exp ((1 / 2 : ℝ) * C ^ 2) := by
      have h_eq : (fun z : ℝ => Real.exp (C * z)) =
          fun z => Real.exp ((1 / 2 : ℝ) * C ^ 2) * doleansDade1D C z := by
        funext z; simp only [doleansDade1D, ← Real.exp_add]; congr 1; ring
      rw [h_eq, integral_const_mul, cameron_martin_girsanov_1d_expectation C, mul_one]
    have hC2 : ∫ z : ℝ, Real.exp ((-C) * z) ∂(gaussianReal 0 1) = Real.exp ((1 / 2 : ℝ) * C ^ 2) := by
      have h_eq : (fun z : ℝ => Real.exp ((-C) * z)) =
          fun z => Real.exp ((1 / 2 : ℝ) * C ^ 2) * doleansDade1D (-C) z := by
        funext z; simp only [doleansDade1D, ← Real.exp_add]; congr 1; ring
      rw [h_eq, integral_const_mul, cameron_martin_girsanov_1d_expectation (-C), mul_one]
    rw [h1, hC1, hC2]
    ring
  have h_int_prod : Integrable (fun ω => f ω * doleansDade1D (θ ω) (Y ω)) P := by
    have hf' : Measurable f := measurable_mono_dom hm hf
    have hθ' : Measurable θ := measurable_mono_dom hm hθ
    have h_meas : Measurable (fun ω => f ω * doleansDade1D (θ ω) (Y ω)) :=
      hf'.mul (((hθ'.mul hY).sub ((hθ'.pow_const 2).const_mul (1 / 2 : ℝ))).exp)
    have h_exp_Y_int : Integrable (fun ω => Real.exp (C * Y ω) + Real.exp ((-C) * Y ω)) P := by
      have h_sum_int : Integrable (fun z : ℝ => Real.exp (C * z) + Real.exp ((-C) * z)) (P.map Y) := by
        rw [hY_law]
        exact (integrable_exp_mul_gaussian C).add (integrable_exp_mul_gaussian (-C))
      exact h_sum_int.comp_measurable hY
    have h_ind_abs : IndepFun (fun ω => |f ω|) Y P :=
      indepFun_of_indep_comap m hm h_ind (measurable_abs_sub m hf) hY
    have h_ind_exp : IndepFun (fun ω => |f ω|)
        (fun ω => Real.exp (C * Y ω) + Real.exp ((-C) * Y ω)) P :=
      h_ind_abs.comp measurable_id
        ((measurable_const.mul measurable_id |>.exp).add
          (measurable_const.mul measurable_id |>.exp) :
          Measurable (fun z : ℝ => Real.exp (C * z) + Real.exp ((-C) * z)))
    have h_dom : Integrable (fun ω => |f ω| * (Real.exp (C * Y ω) + Real.exp ((-C) * Y ω))) P :=
      h_ind_exp.integrable_mul hf_int.abs h_exp_Y_int
    refine h_dom.mono h_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [doleansDade1D]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
    exact mul_le_mul_of_nonneg_left (doleansDade1D_le_exp_add C (θ ω) (Y ω) (hC ω)) (abs_nonneg _)
  let f_A : Ω → ℝ := A.indicator f
  have hfA_m : @Measurable Ω ℝ m _ f_A := measurable_indicator_sub m hf hA
  have hfA_meas : @Measurable Ω ℝ mΩ _ f_A := measurable_mono_dom hm hfA_m
  let GA : Ω → ℝ × ℝ := fun ω => (f_A ω, θ ω)
  have hGA_m : @Measurable Ω (ℝ × ℝ) m _ GA := measurable_prod_sub m hfA_m hθ
  have hGA : @Measurable Ω (ℝ × ℝ) mΩ _ GA := measurable_mono_dom hm hGA_m
  have hGAY : IndepFun GA Y P := indepFun_of_indep_comap m hm h_ind hGA_m hY
  have h_prodA : P.map (fun ω => (GA ω, Y ω)) = (P.map GA).prod (gaussianReal 0 1) := by
    rw [← hY_law]
    exact (indepFun_iff_map_prod_eq_prod_map_map hGA.aemeasurable hY.aemeasurable).mp hGAY
  have h_eq_ind : (∫ ω in A, f ω * doleansDade1D (θ ω) (Y ω) ∂P) =
      ∫ ω, f_A ω * doleansDade1D (θ ω) (Y ω) ∂P := by
    rw [← integral_indicator (hm _ hA)]
    congr 1; funext ω
    by_cases hω : ω ∈ A <;> simp [f_A, hω]
  have h_int_A : Integrable (fun p : (ℝ × ℝ) × ℝ => p.1.1 * doleansDade1D p.1.2 p.2)
      ((P.map GA).prod (gaussianReal 0 1)) := by
    rw [← h_prodA]
    refine (integrable_map_measure ?_ (hGA.prodMk hY).aemeasurable).mpr ?_
    · exact (measurable_fst.fst.mul ((measurable_fst.snd.mul measurable_snd).sub
        ((measurable_fst.snd.pow_const 2).const_mul (1 / 2 : ℝ))).exp).aestronglyMeasurable
    · exact h_int_prod.indicator (hm _ hA) |>.congr (Filter.Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ A <;> simp [GA, f_A, hω])
  rw [h_eq_ind]
  have h_map_int : (∫ ω, f_A ω * doleansDade1D (θ ω) (Y ω) ∂P) =
      ∫ p : (ℝ × ℝ) × ℝ, p.1.1 * doleansDade1D p.1.2 p.2 ∂((P.map GA).prod (gaussianReal 0 1)) := by
    rw [← h_prodA, integral_map (hGA.prodMk hY).aemeasurable]
    exact (measurable_fst.fst.mul ((measurable_fst.snd.mul measurable_snd).sub
      ((measurable_fst.snd.pow_const 2).const_mul (1 / 2 : ℝ))).exp).aestronglyMeasurable
  rw [h_map_int, integral_prod _ h_int_A]
  have h_inner : ∀ p₁ : ℝ × ℝ,
      (∫ z : ℝ, p₁.1 * doleansDade1D p₁.2 z ∂(gaussianReal 0 1)) = p₁.1 := by
    intro p₁
    rw [integral_const_mul, cameron_martin_girsanov_1d_expectation p₁.2, mul_one]
  simp_rw [h_inner]
  rw [integral_map hGA.aemeasurable measurable_fst.aestronglyMeasurable,
    ← integral_indicator (hm _ hA)]
  exact ⟨h_int_prod, rfl⟩

/-- **Girsanov's theorem (discrete-time Doléans-Dade martingale)**:
For a filtration `(ℱ_k)`, adapted bounded drift `θ_k`, and independent `N(0, 1)` increments
`ΔW_k`, the Doléans-Dade exponential `Z_n = ∏_{k < n} exp(θ_k ΔW_k - ½ θ_k²)` is a
`P`-martingale with `𝔼[Z_n] = 1` for all `n`. -/
theorem girsanov_doleansDade_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (ΔW θ : ℕ → Ω → ℝ)
    (hΔW_adapt : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ΔW k))
    (hΔW_indep : ∀ k, Indep (MeasurableSpace.comap (ΔW k) inferInstance) (ℱ k) P)
    (hΔW_law : ∀ k, P.map (ΔW k) = gaussianReal 0 1)
    (hθ_adapt : ∀ k, StronglyMeasurable[ℱ k] (θ k))
    (hθ_bdd : ∀ k, ∃ C : ℝ, ∀ ω, |θ k ω| ≤ C) :
    Martingale (doleansDadeProcess θ ΔW) ℱ P ∧
      ∀ n : ℕ, ∫ ω, doleansDadeProcess θ ΔW n ω ∂P = 1 := by
  have h_adapt : StronglyAdapted ℱ (doleansDadeProcess θ ΔW) := by
    intro n
    induction n with
    | zero =>
        have h0 : doleansDadeProcess θ ΔW 0 = fun _ => 1 := by
          funext ω; simp [doleansDadeProcess]
        rw [h0]
        exact stronglyMeasurable_const
    | succ k ih =>
        have h_eq : doleansDadeProcess θ ΔW (k + 1) =
            fun ω => doleansDadeProcess θ ΔW k ω * doleansDade1D (θ k ω) (ΔW k ω) := by
          funext ω; simp [doleansDadeProcess, Finset.prod_range_succ]
        rw [h_eq]
        have h1 : @Measurable Ω ℝ (ℱ (k + 1)) _ (doleansDadeProcess θ ΔW k) :=
          ih.measurable.mono (ℱ.mono (Nat.le_succ k)) le_rfl
        have h2 : @Measurable Ω ℝ (ℱ (k + 1)) _ (θ k) :=
          (hθ_adapt k).measurable.mono (ℱ.mono (Nat.le_succ k)) le_rfl
        have h3 : @Measurable Ω ℝ (ℱ (k + 1)) _ (ΔW k) := (hΔW_adapt k).measurable
        exact (@measurable_doleansDade_step Ω (ℱ (k + 1)) _ _ _ h1 h2 h3).stronglyMeasurable
  have h_int : ∀ n : ℕ, Integrable (doleansDadeProcess θ ΔW n) P := by
    intro n
    induction n with
    | zero =>
        have h0 : doleansDadeProcess θ ΔW 0 = fun _ => 1 := by
          funext ω; simp [doleansDadeProcess]
        rw [h0]
        exact integrable_const 1
    | succ k ih =>
        have h_eq : doleansDadeProcess θ ΔW (k + 1) =
            fun ω => doleansDadeProcess θ ΔW k ω * doleansDade1D (θ k ω) (ΔW k ω) := by
          funext ω; simp [doleansDadeProcess, Finset.prod_range_succ]
        rw [h_eq]
        exact (setIntegral_indep_gaussian (ℱ k) P (ℱ.le k) (h_adapt k).measurable
          (hθ_adapt k).measurable
          (measurable_mono_dom (ℱ.le (k + 1)) (hΔW_adapt k).measurable)
          (hΔW_indep k) (hΔW_law k) ih (hθ_bdd k) MeasurableSet.univ).1
  have h_mart : Martingale (doleansDadeProcess θ ΔW) ℱ P := by
    refine martingale_nat h_adapt h_int fun k => ?_
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) (h_int (k + 1))
      (fun A _ _ => (h_int k).integrableOn) ?_ (h_adapt k).aestronglyMeasurable)
    intro A hA _
    have h_eq : doleansDadeProcess θ ΔW (k + 1) =
        fun ω => doleansDadeProcess θ ΔW k ω * doleansDade1D (θ k ω) (ΔW k ω) := by
      funext ω; simp [doleansDadeProcess, Finset.prod_range_succ]
    rw [h_eq]
    exact (setIntegral_indep_gaussian (ℱ k) P (ℱ.le k) (h_adapt k).measurable
      (hθ_adapt k).measurable
      (measurable_mono_dom (ℱ.le (k + 1)) (hΔW_adapt k).measurable)
      (hΔW_indep k) (hΔW_law k) (h_int k) (hθ_bdd k) hA).2.symm
  have h_exp : ∀ n : ℕ, ∫ ω, doleansDadeProcess θ ΔW n ω ∂P = 1 := by
    intro n
    induction n with
    | zero => simp [doleansDadeProcess]
    | succ k ih =>
        have h_eq : doleansDadeProcess θ ΔW (k + 1) =
            fun ω => doleansDadeProcess θ ΔW k ω * doleansDade1D (θ k ω) (ΔW k ω) := by
          funext ω; simp [doleansDadeProcess, Finset.prod_range_succ]
        rw [h_eq]
        have h_int_univ := (setIntegral_indep_gaussian (ℱ k) P (ℱ.le k) (h_adapt k).measurable
          (hθ_adapt k).measurable
          (measurable_mono_dom (ℱ.le (k + 1)) (hΔW_adapt k).measurable)
          (hΔW_indep k) (hΔW_law k) (h_int k) (hθ_bdd k) MeasurableSet.univ).2
        simp only [Measure.restrict_univ] at h_int_univ
        rw [h_int_univ, ih]
  exact ⟨h_mart, h_exp⟩

private lemma integral_shifted_doleansDade1D (c : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ z : ℝ, φ (z - c) * doleansDade1D c z ∂(gaussianReal 0 1) =
      ∫ y : ℝ, φ y ∂(gaussianReal 0 1) := by
  let μ : Measure ℝ := (gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal (doleansDade1D c z))
  have h_wd : ∫ z : ℝ, φ (z - c) ∂μ =
      ∫ z : ℝ, φ (z - c) * doleansDade1D c z ∂(gaussianReal 0 1) := by
    dsimp only [μ]
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun z => ENNReal.ofReal (doleansDade1D c z))
      (ENNReal.measurable_ofReal.comp (measurable_doleansDade1D c))
      (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [doleansDade1D]
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm]
  have h_map : ∫ z : ℝ, φ (z - c) ∂μ = ∫ y : ℝ, φ y ∂(gaussianReal 0 1) := by
    have h_eq : ∫ y : ℝ, φ y ∂(μ.map (fun z => z - c)) = ∫ z : ℝ, φ (z - c) ∂μ :=
      integral_map (measurable_sub_const c).aemeasurable hφ.aestronglyMeasurable
    rw [← h_eq, cameron_martin_girsanov_1d c]
  rw [← h_wd, h_map]

private lemma integrable_linear_bound_doleansDade1D (A_φ B_φ c θ : ℝ) :
    Integrable (fun z : ℝ => (A_φ + B_φ * |z - c|) * doleansDade1D θ z) (gaussianReal 0 1) := by
  have h1 : Integrable (fun z : ℝ => A_φ * doleansDade1D θ z) (gaussianReal 0 1) := by
    have h_pos : ∀ z, 0 ≤ doleansDade1D θ z := fun z => Real.exp_nonneg _
    have h_lint : ∫⁻ z, ENNReal.ofReal (doleansDade1D θ z) ∂(gaussianReal 0 1) = 1 := by
      have h_wd := cameron_martin_girsanov_1d_withDensity θ
      have h_univ := congr_arg (fun μ : Measure ℝ => μ Set.univ) h_wd
      simpa [withDensity_apply _ MeasurableSet.univ, measure_univ] using h_univ
    have h_fin : HasFiniteIntegral (doleansDade1D θ) (gaussianReal 0 1) := by
      rw [HasFiniteIntegral]
      have h_enorm : (fun z => ‖doleansDade1D θ z‖ₑ) = fun z => ENNReal.ofReal (doleansDade1D θ z) := by
        funext z; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h_pos z)]
      rw [h_enorm, h_lint]
      exact ENNReal.one_lt_top
    exact Integrable.const_mul ⟨(measurable_doleansDade1D θ).aestronglyMeasurable, h_fin⟩ A_φ
  have h2 : Integrable (fun z : ℝ => B_φ * (|z - c| * doleansDade1D θ z)) (gaussianReal 0 1) :=
    (integrable_abs_mul_doleansDade1D c θ).const_mul B_φ
  have h_eq : (fun z : ℝ => (A_φ + B_φ * |z - c|) * doleansDade1D θ z) =
      fun z => A_φ * doleansDade1D θ z + B_φ * (|z - c| * doleansDade1D θ z) := by
    funext z; ring
  rw [h_eq]
  exact h1.add h2

private lemma setIntegral_indep_gaussian_shifted {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {f θ Y : Ω → ℝ} (hf : @Measurable Ω ℝ m _ f) (hθ : @Measurable Ω ℝ m _ θ)
    (hY : Measurable Y)
    (h_ind : Indep (MeasurableSpace.comap Y inferInstance) m P)
    (hY_law : P.map Y = gaussianReal 0 1)
    (hf_int : Integrable f P) (hθ_bdd : ∃ C : ℝ, ∀ ω, |θ ω| ≤ C)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (A_φ B_φ : ℝ) (hA_φ : 0 ≤ A_φ) (hB_φ : 0 ≤ B_φ)
    (hφ_bound : ∀ x, |φ x| ≤ A_φ + B_φ * |x|)
    {A : Set Ω} (hA : @MeasurableSet Ω m A) :
    Integrable (fun ω => f ω * φ (Y ω - θ ω) * doleansDade1D (θ ω) (Y ω)) P ∧
      ∫ ω in A, f ω * φ (Y ω - θ ω) * doleansDade1D (θ ω) (Y ω) ∂P =
        (∫ ω in A, f ω ∂P) * ∫ y : ℝ, φ y ∂(gaussianReal 0 1) := by
  obtain ⟨C, hC⟩ := hθ_bdd
  have h_int_prod : Integrable (fun ω => f ω * φ (Y ω - θ ω) * doleansDade1D (θ ω) (Y ω)) P := by
    have hf' : Measurable f := measurable_mono_dom hm hf
    have hθ' : Measurable θ := measurable_mono_dom hm hθ
    have h_meas : Measurable (fun ω => f ω * φ (Y ω - θ ω) * doleansDade1D (θ ω) (Y ω)) :=
      (hf'.mul (hφ.comp (hY.sub hθ'))).mul
        (((hθ'.mul hY).sub ((hθ'.pow_const 2).const_mul (1 / 2 : ℝ))).exp)
    let ψ : ℝ → ℝ := fun z => ((A_φ + B_φ * C) + B_φ * |z|) * (Real.exp (C * z) + Real.exp ((-C) * z))
    have hψ_meas : Measurable ψ :=
      ((measurable_const.add (measurable_const.mul continuous_abs.measurable)).mul
        ((measurable_const.mul measurable_id |>.exp).add
          (measurable_const.mul measurable_id |>.exp)))
    have hψ_int : Integrable ψ (gaussianReal 0 1) := by
      have h1 := integrable_linear_bound_doleansDade1D (A_φ + B_φ * C) B_φ 0 C
      have h2 := integrable_linear_bound_doleansDade1D (A_φ + B_φ * C) B_φ 0 (-C)
      have h_eq : ψ = fun z =>
          Real.exp ((1 / 2 : ℝ) * C ^ 2) *
            (((A_φ + B_φ * C) + B_φ * |z - 0|) * doleansDade1D C z +
              ((A_φ + B_φ * C) + B_φ * |z - 0|) * doleansDade1D (-C) z) := by
        funext z
        simp only [ψ, sub_zero, doleansDade1D, neg_sq]
        have h1' : Real.exp ((1 / 2 : ℝ) * C ^ 2) * Real.exp (C * z - (1 / 2 : ℝ) * C ^ 2) =
            Real.exp (C * z) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2' : Real.exp ((1 / 2 : ℝ) * C ^ 2) * Real.exp (-C * z - (1 / 2 : ℝ) * C ^ 2) =
            Real.exp ((-C) * z) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ((A_φ + B_φ * C) + B_φ * |z|) * (Real.exp (C * z) + Real.exp ((-C) * z))
            = ((A_φ + B_φ * C) + B_φ * |z|) *
                (Real.exp ((1 / 2 : ℝ) * C ^ 2) * Real.exp (C * z - (1 / 2 : ℝ) * C ^ 2)) +
              ((A_φ + B_φ * C) + B_φ * |z|) *
                (Real.exp ((1 / 2 : ℝ) * C ^ 2) * Real.exp (-C * z - (1 / 2 : ℝ) * C ^ 2)) := by
              rw [h1', h2']; ring
          _ = _ := by ring
      rw [h_eq]
      exact (h1.add h2).const_mul _
    have hψ_Y_int : Integrable (fun ω => ψ (Y ω)) P := by
      have hψ' : Integrable ψ (P.map Y) := by rw [hY_law]; exact hψ_int
      exact hψ'.comp_measurable hY
    have h_ind_abs : IndepFun (fun ω => |f ω|) Y P :=
      indepFun_of_indep_comap m hm h_ind (measurable_abs_sub m hf) hY
    have h_ind_ψ : IndepFun (fun ω => |f ω|) (fun ω => ψ (Y ω)) P :=
      h_ind_abs.comp measurable_id hψ_meas
    have h_dom : Integrable (fun ω => |f ω| * ψ (Y ω)) P :=
      h_ind_ψ.integrable_mul hf_int.abs hψ_Y_int
    refine h_dom.mono h_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    have h_phi_b : |φ (Y ω - θ ω)| ≤ (A_φ + B_φ * C) + B_φ * |Y ω| := by
      have h1 := hφ_bound (Y ω - θ ω)
      have h2 : |Y ω - θ ω| ≤ |Y ω| + C := by
        have h_tri : |Y ω - θ ω| ≤ |Y ω| + |θ ω| := by
          simpa [sub_eq_add_neg] using abs_add_le (Y ω) (-θ ω)
        linarith [hC ω]
      have h3 : B_φ * |Y ω - θ ω| ≤ B_φ * (|Y ω| + C) :=
        mul_le_mul_of_nonneg_left h2 hB_φ
      linarith
    have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hC ω)
    have h_lin_nn : 0 ≤ (A_φ + B_φ * C) + B_φ * |Y ω| := by positivity
    dsimp only [doleansDade1D]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg _)
        (mul_nonneg h_lin_nn (by positivity)))]
    have h_prod_le : |f ω| * |φ (Y ω - θ ω)| * Real.exp (θ ω * Y ω - (1 / 2 : ℝ) * θ ω ^ 2) ≤
        |f ω| * (((A_φ + B_φ * C) + B_φ * |Y ω|) * (Real.exp (C * Y ω) + Real.exp ((-C) * Y ω))) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact mul_le_mul h_phi_b (doleansDade1D_le_exp_add C (θ ω) (Y ω) (hC ω))
        (Real.exp_nonneg _) h_lin_nn
    exact h_prod_le
  let f_A : Ω → ℝ := A.indicator f
  have hfA_m : @Measurable Ω ℝ m _ f_A := measurable_indicator_sub m hf hA
  have hfA_meas : Measurable f_A := measurable_mono_dom hm hfA_m
  let GA : Ω → ℝ × ℝ := fun ω => (f_A ω, θ ω)
  have hGA_m : @Measurable Ω (ℝ × ℝ) m _ GA := measurable_prod_sub m hfA_m hθ
  have hGA : Measurable GA := measurable_mono_dom hm hGA_m
  have hGAY : IndepFun GA Y P := indepFun_of_indep_comap m hm h_ind hGA_m hY
  have h_prodA : P.map (fun ω => (GA ω, Y ω)) = (P.map GA).prod (gaussianReal 0 1) := by
    rw [← hY_law]
    exact (indepFun_iff_map_prod_eq_prod_map_map hGA.aemeasurable hY.aemeasurable).mp hGAY
  have h_eq_ind : (∫ ω in A, f ω * φ (Y ω - θ ω) * doleansDade1D (θ ω) (Y ω) ∂P) =
      ∫ ω, f_A ω * φ (Y ω - θ ω) * doleansDade1D (θ ω) (Y ω) ∂P := by
    rw [← integral_indicator (hm _ hA)]
    congr 1; funext ω
    by_cases hω : ω ∈ A <;> simp [f_A, hω]
  have h_Φ_meas : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      p.1.1 * φ (p.2 - p.1.2) * doleansDade1D p.1.2 p.2) :=
    (measurable_fst.fst.mul (hφ.comp (measurable_snd.sub measurable_fst.snd))).mul
      (((measurable_fst.snd.mul measurable_snd).sub
        ((measurable_fst.snd.pow_const 2).const_mul (1 / 2 : ℝ))).exp)
  have h_int_A : Integrable (fun p : (ℝ × ℝ) × ℝ =>
      p.1.1 * φ (p.2 - p.1.2) * doleansDade1D p.1.2 p.2) ((P.map GA).prod (gaussianReal 0 1)) := by
    rw [← h_prodA]
    refine (integrable_map_measure h_Φ_meas.aestronglyMeasurable (hGA.prodMk hY).aemeasurable).mpr ?_
    exact (h_int_prod.indicator (hm _ hA)).congr (Filter.Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ A <;> simp [GA, f_A, hω])
  rw [h_eq_ind]
  have h_map_int : (∫ ω, f_A ω * φ (Y ω - θ ω) * doleansDade1D (θ ω) (Y ω) ∂P) =
      ∫ p : (ℝ × ℝ) × ℝ, p.1.1 * φ (p.2 - p.1.2) * doleansDade1D p.1.2 p.2
        ∂((P.map GA).prod (gaussianReal 0 1)) := by
    rw [← h_prodA, integral_map (hGA.prodMk hY).aemeasurable h_Φ_meas.aestronglyMeasurable]
  rw [h_map_int, integral_prod _ h_int_A]
  have h_inner : ∀ p₁ : ℝ × ℝ,
      (∫ z : ℝ, p₁.1 * φ (z - p₁.2) * doleansDade1D p₁.2 z ∂(gaussianReal 0 1)) =
        p₁.1 * ∫ y : ℝ, φ y ∂(gaussianReal 0 1) := by
    intro p₁
    have h_assoc : (fun z : ℝ => p₁.1 * φ (z - p₁.2) * doleansDade1D p₁.2 z) =
        fun z => p₁.1 * (φ (z - p₁.2) * doleansDade1D p₁.2 z) := by
      funext z; ring
    rw [h_assoc, integral_const_mul, integral_shifted_doleansDade1D p₁.2 hφ]
  simp_rw [h_inner]
  rw [integral_mul_const, integral_map hGA.aemeasurable measurable_fst.aestronglyMeasurable,
    ← integral_indicator (hm _ hA)]
  exact ⟨h_int_prod, rfl⟩

private lemma setIntegral_tail_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (ΔW θ : ℕ → Ω → ℝ)
    (hΔW_adapt : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ΔW k))
    (hΔW_indep : ∀ k, Indep (MeasurableSpace.comap (ΔW k) inferInstance) (ℱ k) P)
    (hΔW_law : ∀ k, P.map (ΔW k) = gaussianReal 0 1)
    (hθ_adapt : ∀ k, StronglyMeasurable[ℱ k] (θ k))
    (hθ_bdd : ∀ k, ∃ C : ℝ, ∀ ω, |θ k ω| ≤ C)
    {k N : ℕ} (hkN : k ≤ N) {g : Ω → ℝ} (hg_m : @Measurable Ω ℝ (ℱ k) _ g)
    (hg_int : Integrable (fun ω => g ω * doleansDadeProcess θ ΔW k ω) P)
    {A : Set Ω} (hA : @MeasurableSet Ω (ℱ k) A) :
    Integrable (fun ω => g ω * doleansDadeProcess θ ΔW N ω) P ∧
      ∫ ω in A, g ω * doleansDadeProcess θ ΔW N ω ∂P =
        ∫ ω in A, g ω * doleansDadeProcess θ ΔW k ω ∂P := by
  induction N with
  | zero =>
      have hk0 : k = 0 := Nat.le_zero.mp hkN
      subst hk0
      exact ⟨hg_int, rfl⟩
  | succ m ih =>
      rcases Nat.lt_or_eq_of_le hkN with hlt | heq
      · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
        obtain ⟨ih_int, ih_eq⟩ := ih hkm
        have hZ_m : @Measurable Ω ℝ (ℱ m) _ (doleansDadeProcess θ ΔW m) := by
          clear ih ih_int ih_eq hkN hlt hkm
          induction m with
          | zero =>
              have h0 : doleansDadeProcess θ ΔW 0 = fun _ => 1 := by
                funext ω; simp [doleansDadeProcess]
              rw [h0]
              let _ := ℱ 0; exact measurable_const
          | succ j ihj =>
              have h_eq : doleansDadeProcess θ ΔW (j + 1) =
                  fun ω => doleansDadeProcess θ ΔW j ω * doleansDade1D (θ j ω) (ΔW j ω) := by
                funext ω; simp [doleansDadeProcess, Finset.prod_range_succ]
              rw [h_eq]
              have h1 : @Measurable Ω ℝ (ℱ (j + 1)) _ (doleansDadeProcess θ ΔW j) :=
                measurable_mono_dom (ℱ.mono (Nat.le_succ j)) ihj
              have h2 : @Measurable Ω ℝ (ℱ (j + 1)) _ (θ j) :=
                measurable_mono_dom (ℱ.mono (Nat.le_succ j)) (hθ_adapt j).measurable
              exact @measurable_doleansDade_step Ω (ℱ (j + 1)) _ _ _ h1 h2 (hΔW_adapt j).measurable
        have hgm : @Measurable Ω ℝ (ℱ m) _ (fun ω => g ω * doleansDadeProcess θ ΔW m ω) := by
          let _ := ℱ m; exact (measurable_mono_dom (ℱ.mono hkm) hg_m).mul hZ_m
        have hAm : @MeasurableSet Ω (ℱ m) A := (ℱ.mono hkm) _ hA
        have h_step := setIntegral_indep_gaussian (ℱ m) P (ℱ.le m) hgm
          (hθ_adapt m).measurable (measurable_mono_dom (ℱ.le (m + 1)) (hΔW_adapt m).measurable)
          (hΔW_indep m) (hΔW_law m) ih_int (hθ_bdd m) hAm
        have h_eq_prod : (fun ω => g ω * doleansDadeProcess θ ΔW (m + 1) ω) =
            fun ω => (g ω * doleansDadeProcess θ ΔW m ω) * doleansDade1D (θ m ω) (ΔW m ω) := by
          funext ω; simp [doleansDadeProcess, Finset.prod_range_succ, mul_assoc]
        rw [h_eq_prod]
        exact ⟨h_step.1, h_step.2.trans ih_eq⟩
      · subst heq
        exact ⟨hg_int, rfl⟩

/-- **Girsanov's theorem (discrete-time change of measure and `Q`-martingale)**:
For a horizon `N`, define `dQ = Z_N dP` where `Z_N = doleansDadeProcess θ ΔW N`. Then:
1. `Q` is a probability measure.
2. For every `k < N`, the shifted increment `ΔW̃_k = ΔW_k - θ_k` has standard normal law
   `N(0, 1)` under `Q` and is `Q`-independent of `ℱ_k`.
3. If `W` has increments `W_{k+1} - W_k = ΔW_k` and `W_0 = 0`,
   then `W̃_n = W_n - ∑_{k<n} θ_k` satisfies `Q[W̃_{k+1} | ℱ_k] =ᵐ[Q] W̃_k` for all `k < N`. -/
theorem girsanov_discrete_theorem {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (ΔW θ W : ℕ → Ω → ℝ) (N : ℕ)
    (hΔW_adapt : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ΔW k))
    (hΔW_indep : ∀ k, Indep (MeasurableSpace.comap (ΔW k) inferInstance) (ℱ k) P)
    (hΔW_law : ∀ k, P.map (ΔW k) = gaussianReal 0 1)
    (hθ_adapt : ∀ k, StronglyMeasurable[ℱ k] (θ k))
    (hθ_bdd : ∀ k, ∃ C : ℝ, ∀ ω, |θ k ω| ≤ C)
    (hW0 : ∀ ω, W 0 ω = 0)
    (hW_inc : ∀ k ω, W (k + 1) ω - W k ω = ΔW k ω) :
    let Q : Measure Ω := P.withDensity (fun ω => ENNReal.ofReal (doleansDadeProcess θ ΔW N ω))
    let W_tilde : ℕ → Ω → ℝ := driftedProcess W θ
    IsProbabilityMeasure Q ∧
      (∀ k < N, Q.map (fun ω => ΔW k ω - θ k ω) = gaussianReal 0 1 ∧
        Indep (MeasurableSpace.comap (fun ω => ΔW k ω - θ k ω) inferInstance) (ℱ k) Q) ∧
      (∀ k < N, Integrable (W_tilde (k + 1)) Q ∧ Integrable (W_tilde k) Q ∧
        Q[W_tilde (k + 1) | ℱ k] =ᵐ[Q] W_tilde k) := by
  intro Q W_tilde
  have ⟨hZ_mart, hZ_exp⟩ := girsanov_doleansDade_martingale P ℱ ΔW θ hΔW_adapt hΔW_indep
    hΔW_law hθ_adapt hθ_bdd
  have hZ_meas : ∀ n, @Measurable Ω ℝ (ℱ n) _ (doleansDadeProcess θ ΔW n) := fun n =>
    (hZ_mart.stronglyAdapted n).measurable
  have hZ_nonneg : ∀ n ω, 0 ≤ doleansDadeProcess θ ΔW n ω := fun n ω =>
    Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hZ_int : ∀ n, Integrable (doleansDadeProcess θ ΔW n) P := fun n =>
    hZ_mart.integrable n
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have h_eq : ∫⁻ ω, ENNReal.ofReal (doleansDadeProcess θ ΔW N ω) ∂P =
        ENNReal.ofReal (∫ ω, doleansDadeProcess θ ΔW N ω ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hZ_int N) (ae_of_all _ (hZ_nonneg N))]
    rw [h_eq, hZ_exp N, ENNReal.ofReal_one]
  have h_key : ∀ k < N, ∀ {φ : ℝ → ℝ} (hφ : Measurable φ) (A_φ B_φ : ℝ)
      (hA_φ : 0 ≤ A_φ) (hB_φ : 0 ≤ B_φ) (hφ_bound : ∀ x, |φ x| ≤ A_φ + B_φ * |x|)
      {A : Set Ω} (hA : @MeasurableSet Ω (ℱ k) A),
      Integrable (fun ω => φ (ΔW k ω - θ k ω)) Q ∧
        ∫ ω in A, φ (ΔW k ω - θ k ω) ∂Q =
          Q.real A * ∫ y : ℝ, φ y ∂(gaussianReal 0 1) := by
    intro k hkN φ hφ A_φ B_φ hA_φ hB_φ hφ_bound A hA
    have h_step := setIntegral_indep_gaussian_shifted (ℱ k) P (ℱ.le k) (hZ_meas k)
      (hθ_adapt k).measurable (measurable_mono_dom (ℱ.le (k + 1)) (hΔW_adapt k).measurable)
      (hΔW_indep k) (hΔW_law k) (hZ_int k) (hθ_bdd k) hφ A_φ B_φ hA_φ hB_φ hφ_bound hA
    have hθk : @Measurable Ω ℝ (ℱ (k + 1)) _ (θ k) :=
      measurable_mono_dom (ℱ.mono (Nat.le_succ k)) (hθ_adapt k).measurable
    have hg_m : @Measurable Ω ℝ (ℱ (k + 1)) _ (fun ω => φ (ΔW k ω - θ k ω)) := by
      let _ := ℱ (k + 1)
      exact hφ.comp ((hΔW_adapt k).measurable.sub hθk)
    have h_int_k1 : Integrable (fun ω => φ (ΔW k ω - θ k ω) * doleansDadeProcess θ ΔW (k + 1) ω) P := by
      refine h_step.1.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp [doleansDadeProcess, Finset.prod_range_succ, mul_assoc, mul_left_comm]
    have h_tail := setIntegral_tail_eq P ℱ ΔW θ hΔW_adapt hΔW_indep hΔW_law hθ_adapt hθ_bdd
      (Nat.succ_le_of_lt hkN) hg_m h_int_k1 ((ℱ.mono (Nat.le_succ k)) _ hA)
    have hZN_meas : Measurable (doleansDadeProcess θ ΔW N) :=
      measurable_mono_dom (ℱ.le N) (hZ_meas N)
    have h_wd_nn : Q = P.withDensity (fun ω =>
        (((Real.toNNReal ∘ doleansDadeProcess θ ΔW N) ω : NNReal) : ℝ≥0∞)) := rfl
    have h_int_Q : Integrable (fun ω => φ (ΔW k ω - θ k ω)) Q := by
      rw [h_wd_nn, integrable_withDensity_iff_integrable_smul₀
        (f := Real.toNNReal ∘ doleansDadeProcess θ ΔW N)
        (measurable_real_toNNReal.comp hZN_meas).aemeasurable]
      refine h_tail.1.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp [NNReal.smul_def, Real.coe_toNNReal _ (hZ_nonneg N ω), smul_eq_mul, mul_comm]
    have h_eq_Q : (∫ ω in A, φ (ΔW k ω - θ k ω) ∂Q) =
        ∫ ω in A, φ (ΔW k ω - θ k ω) * doleansDadeProcess θ ΔW N ω ∂P := by
      rw [h_wd_nn, setIntegral_withDensity_eq_setIntegral_smul₀
        (f := Real.toNNReal ∘ doleansDadeProcess θ ΔW N)
        (measurable_real_toNNReal.comp hZN_meas).aemeasurable _ (ℱ.le k _ hA)]
      refine setIntegral_congr_fun (ℱ.le k _ hA) (fun ω _ => ?_)
      simp [NNReal.smul_def, Real.coe_toNNReal _ (hZ_nonneg N ω), smul_eq_mul, mul_comm]
    have h_eq_k1 : (∫ ω in A, φ (ΔW k ω - θ k ω) * doleansDadeProcess θ ΔW (k + 1) ω ∂P) =
        (∫ ω in A, doleansDadeProcess θ ΔW k ω ∂P) * ∫ y : ℝ, φ y ∂(gaussianReal 0 1) := by
      rw [← h_step.2]
      refine setIntegral_congr_fun (ℱ.le k _ hA) (fun ω _ => ?_)
      simp only [doleansDadeProcess, Finset.prod_range_succ]; ring
    have h_Q_real : Q.real A = ∫ ω in A, doleansDadeProcess θ ΔW k ω ∂P := by
      have h_tail_1 := setIntegral_tail_eq P ℱ ΔW θ hΔW_adapt hΔW_indep hΔW_law hθ_adapt hθ_bdd
        (le_of_lt hkN) (g := fun _ => (1 : ℝ)) (by let _ := ℱ k; exact measurable_const)
        (by simpa using hZ_int k) hA
      have h_set_1 : (∫ ω in A, (1 : ℝ) * doleansDadeProcess θ ΔW N ω ∂P) =
          ∫ ω in A, doleansDadeProcess θ ΔW k ω ∂P := by
        simpa using h_tail_1.2
      rw [← h_set_1]
      rw [measureReal_def, withDensity_apply _ (ℱ.le k _ hA)]
      rw [← ofReal_integral_eq_lintegral_ofReal (hZ_int N).integrableOn
        (ae_of_all _ (hZ_nonneg N))]
      rw [ENNReal.toReal_ofReal (integral_nonneg (hZ_nonneg N))]
      simp
    rw [h_eq_Q, h_tail.2, h_eq_k1, h_Q_real]
    exact ⟨h_int_Q, rfl⟩
  have h_inc_law_indep : ∀ k < N, Q.map (fun ω => ΔW k ω - θ k ω) = gaussianReal 0 1 ∧
      Indep (MeasurableSpace.comap (fun ω => ΔW k ω - θ k ω) inferInstance) (ℱ k) Q := by
    intro k hkN
    have h_dW_m : Measurable (fun ω => ΔW k ω - θ k ω) :=
      (measurable_mono_dom (ℱ.le (k + 1)) (hΔW_adapt k).measurable).sub
        (measurable_mono_dom (ℱ.le k) (hθ_adapt k).measurable)
    have h_law : Q.map (fun ω => ΔW k ω - θ k ω) = gaussianReal 0 1 := by
      ext S hS
      have h_res := h_key k hkN (measurable_one.indicator hS) 1 0 zero_le_one le_rfl
        (fun x => by by_cases hx : x ∈ S <;> simp [hx]) MeasurableSet.univ
      have h_lhs : (∫ ω in Set.univ, S.indicator (fun _ => (1 : ℝ)) (ΔW k ω - θ k ω) ∂Q) =
          (Q.map (fun ω => ΔW k ω - θ k ω)).real S := by
        have h_ind_eq : (fun ω => S.indicator (fun _ => (1 : ℝ)) (ΔW k ω - θ k ω)) =
            ((fun ω => ΔW k ω - θ k ω) ⁻¹' S).indicator (fun _ => (1 : ℝ)) := by
          funext ω; by_cases h : ΔW k ω - θ k ω ∈ S <;> simp [h]
        simp only [Measure.restrict_univ, h_ind_eq, integral_indicator (h_dW_m hS),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.map_apply h_dW_m hS]
      have h_rhs : (Q.real Set.univ * ∫ y : ℝ, S.indicator (fun _ => (1 : ℝ)) y ∂(gaussianReal 0 1)) =
          (gaussianReal 0 1).real S := by
        rw [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
        simp only [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      have h_real_eq : (Q.map (fun ω => ΔW k ω - θ k ω)).real S = (gaussianReal 0 1).real S := by
        rw [← h_lhs, ← h_rhs]; exact h_res.2
      rw [measureReal_def, measureReal_def] at h_real_eq
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h_real_eq
    have h_ind : Indep (MeasurableSpace.comap (fun ω => ΔW k ω - θ k ω) inferInstance) (ℱ k) Q := by
      rw [Indep_iff]
      intro t1 t2 ht1 ht2
      rcases ht1 with ⟨S, hS, rfl⟩
      have h_res := h_key k hkN (measurable_one.indicator hS) 1 0 zero_le_one le_rfl
        (fun x => by by_cases hx : x ∈ S <;> simp [hx]) ht2
      have h_lhs : (∫ ω in t2, S.indicator (fun _ => (1 : ℝ)) (ΔW k ω - θ k ω) ∂Q) =
          Q.real (t2 ∩ (fun ω => ΔW k ω - θ k ω) ⁻¹' S) := by
        rw [← integral_indicator (ℱ.le k _ ht2)]
        have h_eq : t2.indicator (fun ω => S.indicator (fun _ => (1 : ℝ)) (ΔW k ω - θ k ω)) =
            (t2 ∩ (fun ω => ΔW k ω - θ k ω) ⁻¹' S).indicator (fun _ => (1 : ℝ)) := by
          funext ω
          by_cases h1 : ω ∈ t2 <;> by_cases h2 : ΔW k ω - θ k ω ∈ S <;> simp [h1, h2]
        rw [h_eq]
        simp only [integral_indicator ((ℱ.le k _ ht2).inter (h_dW_m hS)),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      have h_rhs : (Q.real t2 * ∫ y : ℝ, S.indicator (fun _ => (1 : ℝ)) y ∂(gaussianReal 0 1)) =
          Q.real ((fun ω => ΔW k ω - θ k ω) ⁻¹' S) * Q.real t2 := by
        simp only [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        rw [← h_law, Measure.map_apply h_dW_m hS, mul_comm]
      have h_real_eq : Q.real (((fun ω => ΔW k ω - θ k ω) ⁻¹' S) ∩ t2) =
          Q.real ((fun ω => ΔW k ω - θ k ω) ⁻¹' S) * Q.real t2 := by
        rw [Set.inter_comm, ← h_lhs, ← h_rhs]; exact h_res.2
      rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul] at h_real_eq
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp h_real_eq
    exact ⟨h_law, h_ind⟩
  have hW_adapt : ∀ n, StronglyMeasurable[ℱ n] (W_tilde n) := by
    intro n
    induction n with
    | zero =>
        have h0 : W_tilde 0 = 0 := by funext ω; simp [W_tilde, driftedProcess, hW0]
        rw [h0]
        exact stronglyMeasurable_const
    | succ k ih =>
        have h_eq : W_tilde (k + 1) = fun ω => W_tilde k ω + (ΔW k ω - θ k ω) := by
          funext ω
          simp only [W_tilde, driftedProcess, Finset.sum_range_succ]
          have := hW_inc k ω
          linarith
        rw [h_eq]
        have h1 : StronglyMeasurable[ℱ (k + 1)] (W_tilde k) := ih.mono (ℱ.mono (Nat.le_succ k))
        have h2 : StronglyMeasurable[ℱ (k + 1)] (ΔW k) := hΔW_adapt k
        have h3 : StronglyMeasurable[ℱ (k + 1)] (θ k) :=
          (hθ_adapt k).mono (ℱ.mono (Nat.le_succ k))
        exact h1.add (h2.sub h3)
  have hW_int : ∀ n ≤ N, Integrable (W_tilde n) Q := by
    intro n hn
    induction n with
    | zero =>
        have h0 : W_tilde 0 = 0 := by funext ω; simp [W_tilde, driftedProcess, hW0]
        rw [h0]
        exact integrable_zero _ _ _
    | succ k ih =>
        have h_eq : W_tilde (k + 1) = fun ω => W_tilde k ω + (ΔW k ω - θ k ω) := by
          funext ω
          simp only [W_tilde, driftedProcess, Finset.sum_range_succ]
          have := hW_inc k ω
          linarith
        rw [h_eq]
        have hkN : k < N := Nat.lt_of_succ_le hn
        have h_inc_int := (h_key k hkN measurable_id 0 1 le_rfl zero_le_one
          (fun x => by simp) MeasurableSet.univ).1
        exact (ih (Nat.le_of_lt hkN)).add h_inc_int
  refine ⟨hQ_prob, h_inc_law_indep, fun k hkN => ?_⟩
  have h1 := hW_int (k + 1) hkN
  have h2 := hW_int k hkN.le
  refine ⟨h1, h2, ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) h1
    (fun A _ _ => h2.integrableOn) ?_ (hW_adapt k).aestronglyMeasurable).symm
  intro A hA _
  have h_eq : W_tilde (k + 1) = fun ω => W_tilde k ω + (ΔW k ω - θ k ω) := by
    funext ω
    simp only [W_tilde, driftedProcess, Finset.sum_range_succ]
    have := hW_inc k ω
    linarith
  have h_inc_int := (h_key k hkN measurable_id 0 1 le_rfl zero_le_one
    (fun x => by simp) hA)
  have h_int_0 : ∫ y : ℝ, y ∂(gaussianReal 0 1) = 0 := by
    have h_neg : (gaussianReal 0 1).map (fun y => -y) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    have h_eq_neg : ∫ y : ℝ, y ∂(gaussianReal 0 1) = ∫ y : ℝ, -y ∂(gaussianReal 0 1) := by
      conv_lhs => rw [← h_neg]
      exact integral_map measurable_neg.aemeasurable measurable_id.aestronglyMeasurable
    rw [integral_neg] at h_eq_neg
    linarith
  have h_zero : ∫ ω in A, (ΔW k ω - θ k ω) ∂Q = 0 := by
    have h_k := h_inc_int.2
    dsimp only [id] at h_k
    rw [h_int_0, mul_zero] at h_k
    exact h_k
  have h_inc_int' : Integrable (fun ω => ΔW k ω - θ k ω) Q := h_inc_int.1
  rw [h_eq]
  symm
  rw [integral_add h2.integrableOn h_inc_int'.integrableOn, h_zero, add_zero]

end GirsanovTheorem
