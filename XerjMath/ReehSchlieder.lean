module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Reeh-Schlieder Theorem

Formalization of the Reeh-Schlieder theorem in axiomatic quantum field theory:

1. **Spectral analyticity on the upper half-plane**:
   For a positive-energy spectral measure supported on `[0, ∞)` with integrable spectral
   density `g : ℝ → ℂ`, the matrix element
   `F(z) = ∫ E in Set.Ici 0, Complex.exp (Complex.I * z * E) * g E ∂μ`
   is continuous on the closed upper half-plane `{z : ℂ | 0 ≤ z.im}` and holomorphic
   (`DifferentiableOn ℂ`) on the open upper half-plane `{z : ℂ | 0 < z.im}`.
2. **Boundary uniqueness (Schwarz reflection / rectangle Cauchy integral)**:
   If `F : ℂ → ℂ` is holomorphic on `{Im z > 0}`, continuous on `{Im z ≥ 0}`, and vanishes
   on a nonempty open real interval `(a, b)`, then `F(z) = 0` for all `z` with `0 ≤ z.im`,
   and in particular `F(t) = 0` for all `t : ℝ`.
3. **Cyclicity of the vacuum**:
   For a local algebra `𝒜(𝒪)` invariant under small time translations `|t| < δ` of a
   positive-energy unitary time-translation group `U(t)` leaving `Ω` invariant, any
   vector `ψ` orthogonal to `𝒜(𝒪) Ω` is orthogonal to `U(t) (A Ω)` for all `t : ℝ`,
   and hence `ψ = 0` by global cyclicity; thus `𝒜(𝒪) Ω` is dense in the Hilbert space.
-/

@[expose] public section

namespace ReehSchlieder

open MeasureTheory Complex
open scoped InnerProductSpace Topology

section SpectralAnalyticity

/-- On `{z : ℂ | 0 ≤ z.im}` and `E ≥ 0`, `‖Complex.exp (Complex.I * z * E)‖ ≤ 1`. -/
lemma norm_exp_I_mul_le_one {z : ℂ} (hz : 0 ≤ z.im) {E : ℝ} (hE : 0 ≤ E) :
    ‖Complex.exp (Complex.I * z * (E : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre : (Complex.I * z * (E : ℂ)).re = -(z.im * E) := by
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  rw [hre]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz hE))

/-- **Continuity on the closed upper half-plane `{Im z ≥ 0}`**:
the positive-energy spectral integral `F(z) = ∫ E in [0, ∞), exp (i z E) g(E) dμ(E)` is
continuous on `{z : ℂ | 0 ≤ z.im}`. -/
theorem spectral_matrix_element_continuousOn
    (μ : Measure ℝ) (g : ℝ → ℂ)
    (hg : IntegrableOn g (Set.Ici 0) μ) :
    ContinuousOn
      (fun z : ℂ => ∫ E in Set.Ici 0, Complex.exp (Complex.I * z * (E : ℂ)) * g E ∂μ)
      {z : ℂ | 0 ≤ z.im} := by
  refine continuousOn_of_dominated
    (bound := fun E => ‖g E‖)
    (μ := μ.restrict (Set.Ici 0)) ?_ ?_ hg.norm ?_
  · intro z _
    have hcont : Continuous (fun E : ℝ => Complex.exp (Complex.I * z * (E : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · intro z hz
    filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE
    rw [norm_mul]
    have h1 := norm_exp_I_mul_le_one hz hE
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  · filter_upwards with E
    exact (by fun_prop : Continuous fun z : ℂ =>
      Complex.exp (Complex.I * z * (E : ℂ)) * g E).continuousOn

/-- **Holomorphicity on the open upper half-plane `{Im z > 0}`**:
the positive-energy spectral integral `F(z) = ∫ E in [0, ∞), exp (i z E) g(E) dμ(E)` is
complex differentiable on `{z : ℂ | 0 < z.im}`. -/
theorem spectral_matrix_element_differentiableOn
    (μ : Measure ℝ) (g : ℝ → ℂ)
    (hg : IntegrableOn g (Set.Ici 0) μ) :
    DifferentiableOn ℂ
      (fun z : ℂ => ∫ E in Set.Ici 0, Complex.exp (Complex.I * z * (E : ℂ)) * g E ∂μ)
      {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.im := hz₀
  let r : ℝ := z₀.im / 2
  have hr_pos : 0 < r := half_pos hz₀_pos
  let F : ℂ → ℝ → ℂ := fun z E => Complex.exp (Complex.I * z * (E : ℂ)) * g E
  let F' : ℂ → ℝ → ℂ := fun z E => (Complex.I * (E : ℂ)) * Complex.exp (Complex.I * z * (E : ℂ)) * g E
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (μ.restrict (Set.Ici 0)) := by
    refine Filter.Eventually.of_forall fun z => ?_
    have hcont : Continuous (fun E : ℝ => Complex.exp (Complex.I * z * (E : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hF_int : Integrable (F z₀) (μ.restrict (Set.Ici 0)) := by
    refine hg.norm.mono' (by
      have hcont : Continuous (fun E : ℝ => Complex.exp (Complex.I * z₀ * (E : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      exact hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_exp_I_mul_le_one hz₀_pos.le hE)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (μ.restrict (Set.Ici 0)) := by
    have hcont1 : Continuous (fun E : ℝ => (Complex.I * (E : ℂ)) * Complex.exp (Complex.I * z₀ * (E : ℂ))) :=
      (continuous_const.mul Complex.continuous_ofReal).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    exact hcont1.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have h_bound : ∀ᵐ E ∂(μ.restrict (Set.Ici 0)),
      ∀ z ∈ Metric.ball z₀ r, ‖F' z E‖ ≤ (1 / r) * ‖g E‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE z hz
    have hE_nn : 0 ≤ E := hE
    have hz_im : r ≤ z.im := by
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have him : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
      have := him.trans hz.le
      rw [abs_le] at this
      linarith [show r = z₀.im / 2 from rfl]
    have hre : (Complex.I * z * (E : ℂ)).re = -(z.im * E) := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    have h1 : E * Real.exp (-(r * E)) ≤ 1 / r := by
      have hexp_ge : r * E ≤ Real.exp (r * E) := by
        linarith [Real.add_one_le_exp (r * E)]
      have hexp_pos : 0 < Real.exp (r * E) := Real.exp_pos _
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hexp_pos hr_pos]
      nlinarith
    calc ‖F' z E‖
        = ‖Complex.I * (E : ℂ)‖ * ‖Complex.exp (Complex.I * z * (E : ℂ))‖ * ‖g E‖ := by
          dsimp [F']; rw [norm_mul, norm_mul]
      _ = E * Real.exp (-(z.im * E)) * ‖g E‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hE_nn,
            Complex.norm_exp, hre]
      _ ≤ E * Real.exp (-(r * E)) * ‖g E‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ hE_nn
          exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hz_im hE_nn))
      _ ≤ (1 / r) * ‖g E‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have h_bound_int : Integrable (fun E => (1 / r) * ‖g E‖) (μ.restrict (Set.Ici 0)) :=
    hg.norm.const_mul (1 / r)
  have h_diff : ∀ᵐ E ∂(μ.restrict (Set.Ici 0)),
      ∀ z ∈ Metric.ball z₀ r, HasDerivAt (F · E) (F' z E) z := by
    filter_upwards with E z _
    have hlin : HasDerivAt (fun w : ℂ => Complex.I * w * (E : ℂ)) (Complex.I * (E : ℂ)) z := by
      have h1 : HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I z := by
        simpa using (hasDerivAt_id z).const_mul Complex.I
      simpa using h1.mul_const (E : ℂ)
    have hexp := hlin.cexp
    simpa [F, F', mul_comm, mul_assoc, mul_left_comm] using hexp.mul_const (g E)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hr_pos) hF_meas hF_int hF'_meas h_bound h_bound_int h_diff).2
  exact hd.differentiableAt.differentiableWithinAt

end SpectralAnalyticity

section BoundaryUniqueness

/-- Extension of `F` by zero to the open lower half-plane. -/
noncomputable def extZero (F : ℂ → ℂ) (z : ℂ) : ℂ := if 0 ≤ z.im then F z else 0

/-- Rectangle boundary integral in the form used by `Complex.integral_boundary_rect_*`. -/
noncomputable def rectS (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * Complex.I)) -
    (∫ x : ℝ in z.re..w.re, f (x + w.im * Complex.I)) +
    Complex.I • (∫ y : ℝ in z.im..w.im, f (w.re + y * Complex.I)) -
    Complex.I • (∫ y : ℝ in z.im..w.im, f (z.re + y * Complex.I))

lemma extZero_eq_zero_of_im_nonpos {F : ℂ → ℂ} {a b : ℝ}
    (hzero : ∀ x ∈ Set.Ioo a b, F (x : ℂ) = 0) {z : ℂ} (hz : z.re ∈ Set.Ioo a b)
    (him : z.im ≤ 0) : extZero F z = 0 := by
  unfold extZero
  split_ifs with h
  · have hz0 : z.im = 0 := le_antisymm him h
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hz0)
    exact (congrArg F hz').trans (hzero _ hz)
  · rfl

lemma extZero_continuousOn {F : ℂ → ℂ} {a b : ℝ}
    (hcont : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hzero : ∀ x ∈ Set.Ioo a b, F (x : ℂ) = 0) :
    ContinuousOn (extZero F) {z : ℂ | z.re ∈ Set.Ioo a b} := by
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hcl' : IsClosed {z : ℂ | z.im ≤ 0} := isClosed_le Complex.continuous_im continuous_const
  unfold extZero
  refine ContinuousOn.if (p := fun z : ℂ => 0 ≤ z.im) ?_ ?_ continuousOn_const
  · intro z hz
    have hfr := hz.2
    rw [frontier_eq_closure_inter_closure] at hfr
    have h1 : 0 ≤ z.im := closure_minimal (fun _ h => h) hcl hfr.1
    have h2 : z.im ≤ 0 := by
      refine closure_minimal (fun w hw => ?_) hcl' hfr.2
      exact (not_le.mp (show ¬ (0 ≤ w.im) from hw)).le
    have hz0 : z.im = 0 := le_antisymm h2 h1
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hz0)
    exact (congrArg F hz').trans (hzero _ hz.1)
  · exact hcont.mono fun z hz => closure_minimal (fun _ h => h) hcl hz.2

lemma vert_continuous {G : ℂ → ℂ} {a b : ℝ}
    (hG : ContinuousOn G {z : ℂ | z.re ∈ Set.Ioo a b}) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    Continuous (fun t : ℝ => G ((x : ℂ) + (t : ℂ) * Complex.I)) :=
  hG.comp_continuous (by fun_prop) (fun t => by simpa using hx)

lemma rectS_split {G : ℂ → ℂ} {a b : ℝ}
    (hG : ContinuousOn G {z : ℂ | z.re ∈ Set.Ioo a b}) {x₁ x₂ : ℝ}
    (h₁ : x₁ ∈ Set.Ioo a b) (h₂ : x₂ ∈ Set.Ioo a b) (y₁ y₂ : ℝ) :
    rectS G ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ =
      rectS G ⟨x₁, 0⟩ ⟨x₂, y₂⟩ - rectS G ⟨x₁, 0⟩ ⟨x₂, y₁⟩ := by
  have e₂ : (∫ t : ℝ in y₁..y₂, G ((x₂ : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t : ℝ in (0 : ℝ)..y₂, G ((x₂ : ℂ) + (t : ℂ) * Complex.I)) -
        ∫ t : ℝ in (0 : ℝ)..y₁, G ((x₂ : ℂ) + (t : ℂ) * Complex.I) :=
    (intervalIntegral.integral_interval_sub_left
      ((vert_continuous hG h₂).intervalIntegrable _ _)
      ((vert_continuous hG h₂).intervalIntegrable _ _)).symm
  have e₁ : (∫ t : ℝ in y₁..y₂, G ((x₁ : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t : ℝ in (0 : ℝ)..y₂, G ((x₁ : ℂ) + (t : ℂ) * Complex.I)) -
        ∫ t : ℝ in (0 : ℝ)..y₁, G ((x₁ : ℂ) + (t : ℂ) * Complex.I) :=
    (intervalIntegral.integral_interval_sub_left
      ((vert_continuous hG h₁).intervalIntegrable _ _)
      ((vert_continuous hG h₁).intervalIntegrable _ _)).symm
  unfold rectS
  dsimp only
  rw [e₂, e₁]
  simp only [smul_eq_mul]
  ring

lemma rectS_axis {F : ℂ → ℂ} {a b : ℝ}
    (hdiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hcont : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hzero : ∀ x ∈ Set.Ioo a b, F (x : ℂ) = 0) {x₁ x₂ : ℝ}
    (h₁ : x₁ ∈ Set.Ioo a b) (h₂ : x₂ ∈ Set.Ioo a b) (y : ℝ) :
    rectS (extZero F) ⟨x₁, 0⟩ ⟨x₂, y⟩ = 0 := by
  have hline : ∀ x ∈ Set.uIcc x₁ x₂, x ∈ Set.Ioo a b := fun x hx =>
    Set.OrdConnected.uIcc_subset Set.ordConnected_Ioo h₁ h₂ hx
  have hzl : ∀ x ∈ Set.Ioo a b, ∀ t : ℝ, t ≤ 0 →
      extZero F ((x : ℂ) + (t : ℂ) * Complex.I) = 0 := fun x hx t ht =>
    extZero_eq_zero_of_im_nonpos hzero (z := (x : ℂ) + (t : ℂ) * Complex.I)
      (by simpa using hx) (by simpa using ht)
  rcases le_total y 0 with hy | hy
  · have hB : ∀ s : ℝ, s ≤ 0 → (∫ x : ℝ in x₁..x₂,
        extZero F ((x : ℂ) + (s : ℂ) * Complex.I)) = 0 := fun s hs => by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ))
        (fun x hx => hzl x (hline x hx) s hs)]
      simp
    have hV : ∀ x ∈ Set.Ioo a b, (∫ t : ℝ in (0 : ℝ)..y,
        extZero F ((x : ℂ) + (t : ℂ) * Complex.I)) = 0 := fun x hx => by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) (fun t ht => by
        refine hzl x hx t ?_
        rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1, h.2])]
      simp
    show (∫ x : ℝ in x₁..x₂, extZero F ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) -
      (∫ x : ℝ in x₁..x₂, extZero F ((x : ℂ) + (y : ℂ) * Complex.I)) +
      Complex.I • (∫ t : ℝ in (0 : ℝ)..y, extZero F ((x₂ : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I • (∫ t : ℝ in (0 : ℝ)..y, extZero F ((x₁ : ℂ) + (t : ℂ) * Complex.I)) = 0
    rw [hB 0 le_rfl, hB y hy, hV x₂ h₂, hV x₁ h₁]
    simp
  · have hdiffG : DifferentiableOn ℂ (extZero F) {z : ℂ | 0 < z.im} :=
      hdiff.congr fun z hz => by simp [extZero, le_of_lt (show 0 < z.im from hz)]
    have hGc := extZero_continuousOn hcont hzero
    have hsub : ((Set.uIcc ((⟨x₁, 0⟩ : ℂ).re) ((⟨x₂, y⟩ : ℂ).re)) ×ℂ
        (Set.uIcc ((⟨x₁, 0⟩ : ℂ).im) ((⟨x₂, y⟩ : ℂ).im))) ⊆
          {z : ℂ | z.re ∈ Set.Ioo a b} := fun z hz => hline z.re hz.1
    have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      (extZero F) ⟨x₁, 0⟩ ⟨x₂, y⟩ (hGc.mono hsub) (hdiffG.mono (fun z hz => by
        have := hz.2.1
        simp only [Set.mem_ofPred_eq]
        have hmin : min (⟨x₁, 0⟩ : ℂ).im (⟨x₂, y⟩ : ℂ).im = 0 := min_eq_left hy
        rw [hmin] at this
        exact this))
    exact h

theorem uhp_boundary_uniqueness
    {F : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hdiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hcont : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hzero : ∀ x ∈ Set.Ioo a b, F (x : ℂ) = 0) :
    ∀ z : ℂ, 0 ≤ z.im → F z = 0 := by
  set S : Set ℂ := {z : ℂ | z.re ∈ Set.Ioo a b} with hS
  have hSopen : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hSconv : Convex ℝ S := (convex_Ioo a b).linear_preimage Complex.reLm
  have hGc : ContinuousOn (extZero F) S := extZero_continuousOn hcont hzero
  have hcons : Complex.IsConservativeOn (extZero F) S := by
    intro z w hzw
    have hz : z.re ∈ Set.Ioo a b := hzw (show z ∈ _ from ⟨Set.left_mem_uIcc, Set.left_mem_uIcc⟩)
    have hw : w.re ∈ Set.Ioo a b := hzw (show w ∈ _ from ⟨Set.right_mem_uIcc, Set.right_mem_uIcc⟩)
    rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
    show rectS (extZero F) z w = 0
    have h1 := rectS_split hGc hz hw z.im w.im
    rw [rectS_axis hdiff hcont hzero hz hw, rectS_axis hdiff hcont hzero hz hw, sub_zero] at h1
    exact h1
  have hGd : DifferentiableOn ℂ (extZero F) S :=
    (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hSopen).mp ⟨hcons, hGc⟩
  have hana : AnalyticOnNhd ℂ (extZero F) S := hGd.analyticOnNhd hSopen
  let c : ℝ := (a + b) / 2
  have hc : c ∈ Set.Ioo a b := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  let z₀ : ℂ := (c : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I
  have hz₀S : z₀ ∈ S := by simpa [z₀, hS] using hc
  have hz₀im : z₀.im < 0 := by simp [z₀]
  have hev : ∀ᶠ z in 𝓝 z₀, extZero F z = 0 := by
    have hopen : IsOpen (S ∩ {z : ℂ | z.im < 0}) :=
      hSopen.inter (isOpen_lt Complex.continuous_im continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hz₀S, hz₀im⟩] with z hz
    exact extZero_eq_zero_of_im_nonpos hzero hz.1 hz.2.le
  have hG0 : Set.EqOn (extZero F) 0 S :=
    hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hSconv.isPreconnected hz₀S
      (hev.filter_mono nhdsWithin_le_nhds).frequently
  -- F vanishes on the upper half-plane
  have hUopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hUconv : Convex ℝ {z : ℂ | 0 < z.im} := (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm
  have hanaF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.im} := hdiff.analyticOnNhd hUopen
  let w₀ : ℂ := (c : ℂ) + ((1 : ℝ) : ℂ) * Complex.I
  have hw₀S : w₀ ∈ S := by simpa [w₀, hS] using hc
  have hw₀U : w₀ ∈ {z : ℂ | 0 < z.im} := by simp [w₀]
  have hevF : ∀ᶠ z in 𝓝 w₀, F z = 0 := by
    have hopen : IsOpen (S ∩ {z : ℂ | 0 < z.im}) := hSopen.inter hUopen
    filter_upwards [hopen.mem_nhds ⟨hw₀S, hw₀U⟩] with z hz
    have := hG0 hz.1
    simpa [extZero, le_of_lt (show 0 < z.im from hz.2)] using this
  have hF0 : Set.EqOn F 0 {z : ℂ | 0 < z.im} :=
    hanaF.eqOn_zero_of_preconnected_of_frequently_eq_zero hUconv.isPreconnected hw₀U
      (hevF.filter_mono nhdsWithin_le_nhds).frequently
  intro z hz
  rcases lt_or_eq_of_le hz with hpos | _
  · exact hF0 hpos
  · have hcl : z ∈ closure {z : ℂ | 0 < z.im} := by
      rw [Complex.closure_setOfPred_lt_im]; exact hz
    have hcw : ContinuousWithinAt F {z : ℂ | 0 < z.im} z :=
      (hcont z hz).mono fun w (hw : 0 < w.im) => (le_of_lt hw : 0 ≤ w.im)
    have hmem := hcw.mem_closure_image hcl
    have himg : F '' {z : ℂ | 0 < z.im} ⊆ {0} := by
      rintro _ ⟨w, hw, rfl⟩
      exact hF0 hw
    have : F z ∈ closure ({0} : Set ℂ) := closure_mono himg hmem
    rwa [closure_singleton, Set.mem_singleton_iff] at this

end BoundaryUniqueness

section Cyclicity

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- **Reeh-Schlieder Vacuum Cyclicity Theorem (Abstract)**:
given a unitary time-translation group `U : ℝ → ℋ →ₗ[ℂ] ℋ`, vacuum `Ω : ℋ`, and a local
operator family `𝒜_local : Set (ℋ →ₗ[ℂ] ℋ)` such that:
1. Local invariance: for every `A ∈ 𝒜_local`, there exists `δ > 0` such that for all
   `t ∈ (-δ, δ)`, `U t (A Ω)` lies in `Submodule.span ℂ {B Ω | B ∈ 𝒜_local}`.
2. Positive-energy analyticity: for every `ψ : ℋ` and `A ∈ 𝒜_local`, `t ↦ ⟪ψ, U t (A Ω)⟫_ℂ`
   is the real-axis restriction of a function `F : ℂ → ℂ` holomorphic on `{Im z > 0}` and
   continuous on `{Im z ≥ 0}`.
3. Global cyclicity: `(Submodule.span ℂ {v : ℋ | ∃ A ∈ 𝒜_local, ∃ t : ℝ, v = U t (A Ω)})ᗮ = ⊥`.

Then `Ω` is cyclic for `𝒜_local`: `(Submodule.span ℂ {B Ω | B ∈ 𝒜_local})ᗮ = ⊥`. -/
theorem reeh_schlieder_cyclicity
    (U : ℝ → ℋ →ₗ[ℂ] ℋ) (Ω : ℋ) (𝒜_local : Set (ℋ →ₗ[ℂ] ℋ))
    (hlocal : ∀ A ∈ 𝒜_local, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ,
      U t (A Ω) ∈ Submodule.span ℂ {B Ω | B ∈ 𝒜_local})
    (hholo : ∀ (ψ : ℋ) (A : ℋ →ₗ[ℂ] ℋ), A ∈ 𝒜_local →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
        ContinuousOn F {z : ℂ | 0 ≤ z.im} ∧
        ∀ t : ℝ, F (t : ℂ) = ⟪ψ, U t (A Ω)⟫_ℂ)
    (hglobal : (Submodule.span ℂ {v : ℋ | ∃ A ∈ 𝒜_local, ∃ t : ℝ, v = U t (A Ω)})ᗮ = ⊥) :
    (Submodule.span ℂ {B Ω | B ∈ 𝒜_local})ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro ψ hψ
  have hψ_local : ∀ w ∈ Submodule.span ℂ {B Ω | B ∈ 𝒜_local}, ⟪w, ψ⟫_ℂ = 0 :=
    fun w hw => hψ w hw
  have hψ_global : ψ ∈ (Submodule.span ℂ {v : ℋ | ∃ A ∈ 𝒜_local, ∃ t : ℝ, v = U t (A Ω)})ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro v hv
    induction hv using Submodule.span_induction with
    | mem v hv_mem =>
      rcases hv_mem with ⟨A, hA, t, rfl⟩
      rcases hlocal A hA with ⟨δ, hδ, hloc⟩
      rcases hholo ψ A hA with ⟨F, hdiff, hcont, hF⟩
      have hzero : ∀ s ∈ Set.Ioo (-δ) δ, F (s : ℂ) = 0 := by
        intro s hs
        rw [hF s, ← inner_conj_symm, hψ_local (U s (A Ω)) (hloc s hs), map_zero]
      have hF0 : F (t : ℂ) = 0 := uhp_boundary_uniqueness (by linarith) hdiff hcont hzero (t : ℂ) (by simp)
      rw [hF t] at hF0
      rw [← inner_conj_symm, hF0, map_zero]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
    | smul c _ _ ih => rw [inner_smul_left, ih, mul_zero]
  rw [hglobal] at hψ_global
  exact hψ_global

/-- **Reeh-Schlieder Cyclicity (Dense Range / Complete Hilbert Space Form)**:
combining `spectral_matrix_element_continuousOn`, `spectral_matrix_element_differentiableOn`,
`uhp_boundary_uniqueness`, and `reeh_schlieder_cyclicity`, when every matrix element
`t ↦ ⟪ψ, U t (A Ω)⟫_ℂ` is given by a positive-energy spectral integral on `[0, ∞)`,
`Submodule.span ℂ {B Ω | B ∈ 𝒜_local}` is dense in `ℋ` (`topologicalClosure = ⊤`). -/
theorem reeh_schlieder_spectral_cyclicity [CompleteSpace ℋ]
    (U : ℝ → ℋ →ₗ[ℂ] ℋ) (Ω : ℋ) (𝒜_local : Set (ℋ →ₗ[ℂ] ℋ))
    (hlocal : ∀ A ∈ 𝒜_local, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ,
      U t (A Ω) ∈ Submodule.span ℂ {B Ω | B ∈ 𝒜_local})
    (hspec : ∀ (ψ : ℋ) (A : ℋ →ₗ[ℂ] ℋ), A ∈ 𝒜_local →
      ∃ (μ : Measure ℝ) (g : ℝ → ℂ), IntegrableOn g (Set.Ici 0) μ ∧
        ∀ t : ℝ, ⟪ψ, U t (A Ω)⟫_ℂ =
          ∫ E in Set.Ici 0, Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) * g E ∂μ)
    (hglobal : (Submodule.span ℂ {v : ℋ | ∃ A ∈ 𝒜_local, ∃ t : ℝ, v = U t (A Ω)})ᗮ = ⊥) :
    (Submodule.span ℂ {B Ω | B ∈ 𝒜_local}).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  refine reeh_schlieder_cyclicity U Ω 𝒜_local hlocal ?_ hglobal
  intro ψ A hA
  rcases hspec ψ A hA with ⟨μ, g, hg, hF⟩
  refine ⟨fun z => ∫ E in Set.Ici 0, Complex.exp (Complex.I * z * (E : ℂ)) * g E ∂μ,
    spectral_matrix_element_differentiableOn μ g hg,
    spectral_matrix_element_continuousOn μ g hg, fun t => (hF t).symm⟩

end Cyclicity

end ReehSchlieder

end
