module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace GreensTheorem

open MeasureTheory intervalIntegral Filter

/-- Partial derivative `∂f/∂x` of a function `f : ℝ × ℝ → ℝ`. -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun u : ℝ => f (u, p.2)) p.1

/-- Partial derivative `∂f/∂y` of a function `f : ℝ × ℝ → ℝ`. -/
noncomputable def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun v : ℝ => f (p.1, v)) p.2

private lemma differentiableAt_partialX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    DifferentiableAt ℝ (fun u : ℝ => f (u, y)) x :=
  (hf.differentiable one_ne_zero (x, y)).comp x ((differentiableAt_id).prodMk (differentiableAt_const y))

private lemma differentiableAt_partialY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    DifferentiableAt ℝ (fun v : ℝ => f (x, v)) y :=
  (hf.differentiable one_ne_zero (x, y)).comp y ((differentiableAt_const x).prodMk differentiableAt_id)

private lemma continuous_partialX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialX f) := by
  have h_eq : partialX f = fun p : ℝ × ℝ => fderiv ℝ f p (1, 0) := by
    funext p
    have h1 : HasDerivAt (fun u : ℝ => (u, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hf.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 h1).deriv
  rw [h_eq]
  exact ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private lemma continuous_partialY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialY f) := by
  have h_eq : partialY f = fun p : ℝ × ℝ => fderiv ℝ f p (0, 1) := by
    funext p
    have h1 : HasDerivAt (fun v : ℝ => (p.1, v)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hf.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 h1).deriv
  rw [h_eq]
  exact ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private lemma intervalIntegral_swap_of_le {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x in a..b, ∫ y in c..d, f (x, y)) = ∫ y in c..d, ∫ x in a..b, f (x, y) := by
  let S : Set (ℝ × ℝ) := Set.Ioc a b ×ˢ Set.Ioc c d
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hS_int : IntegrableOn f S volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have h_ind_int : Integrable (S.indicator f) (volume.prod volume) :=
    (integrable_indicator_iff hS_meas).mpr hS_int
  have h1 : (∫ x in a..b, ∫ y in c..d, f (x, y)) = ∫ x : ℝ, ∫ y : ℝ, S.indicator f (x, y) := by
    have h_inner : ∀ x : ℝ, (∫ y : ℝ, S.indicator f (x, y)) =
        (Set.Ioc a b).indicator (fun x => ∫ y in c..d, f (x, y)) x := by
      intro x
      by_cases hx : x ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hx, intervalIntegral.integral_of_le hcd,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ Set.Ioc c d
        · simp [S, hx, hy]
        · simp [S, hx, hy]
      · rw [Set.indicator_of_notMem hx]
        have h0 : (fun y : ℝ => S.indicator f (x, y)) = 0 := by
          funext y
          simp [S, hx]
        simp [h0]
    simp_rw [h_inner, MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hab]
  have h2 : (∫ y in c..d, ∫ x in a..b, f (x, y)) = ∫ y : ℝ, ∫ x : ℝ, S.indicator f (x, y) := by
    have h_inner : ∀ y : ℝ, (∫ x : ℝ, S.indicator f (x, y)) =
        (Set.Ioc c d).indicator (fun y => ∫ x in a..b, f (x, y)) y := by
      intro y
      by_cases hy : y ∈ Set.Ioc c d
      · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le hab,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Set.Ioc a b
        · simp [S, hx, hy]
        · simp [S, hx, hy]
      · rw [Set.indicator_of_notMem hy]
        have h0 : (fun x : ℝ => S.indicator f (x, y)) = 0 := by
          funext x
          simp [S, hy]
        simp [h0]
    simp_rw [h_inner, MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hcd]
  rw [h1, h2]
  exact integral_integral_swap (f := fun x y => S.indicator f (x, y)) h_ind_int

private lemma intervalIntegral_swap {f : ℝ × ℝ → ℝ} (hf : Continuous f) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, f (x, y)) = ∫ y in c..d, ∫ x in a..b, f (x, y) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm b a]
    simp_rw [intervalIntegral.integral_symm b a]
    rw [intervalIntegral.integral_neg, this b a (le_of_not_ge hab)]
  wlog hcd : c ≤ d generalizing c d
  · simp_rw [intervalIntegral.integral_symm d c]
    rw [intervalIntegral.integral_neg, this d c (le_of_not_ge hcd)]
  exact intervalIntegral_swap_of_le hf hab hcd

/-- **Green's theorem on a rectangle** `[a, b] × [c, d]`:
for `C¹` functions `P, Q : ℝ × ℝ → ℝ`,
`∫ x in a..b, ∫ y in c..d, (∂Q/∂x (x,y) - ∂P/∂y (x,y)) = (∫ x in a..b, P (x, c)) + (∫ y in c..d, Q (b, y)) - (∫ x in a..b, P (x, d)) - (∫ y in c..d, Q (a, y))`. -/
theorem greens_theorem_rectangle (P Q : ℝ × ℝ → ℝ) (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q)
    (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, (partialX Q (x, y) - partialY P (x, y))) =
      (∫ x in a..b, P (x, c)) + (∫ y in c..d, Q (b, y)) -
        (∫ x in a..b, P (x, d)) - (∫ y in c..d, Q (a, y)) := by
  have hQx_cont : Continuous (partialX Q) := continuous_partialX hQ
  have hPy_cont : Continuous (partialY P) := continuous_partialY hP
  have h_inner_sub : ∀ x : ℝ,
      (∫ y in c..d, (partialX Q (x, y) - partialY P (x, y))) =
        (∫ y in c..d, partialX Q (x, y)) - ∫ y in c..d, partialY P (x, y) := by
    intro x
    exact intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (hQx_cont.comp (continuous_const.prodMk continuous_id)) c d)
      (Continuous.intervalIntegrable (hPy_cont.comp (continuous_const.prodMk continuous_id)) c d)
  simp_rw [h_inner_sub]
  have h_outer_Qx_int : IntervalIntegrable (fun x => ∫ y in c..d, partialX Q (x, y)) volume a b := by
    have hc : Continuous (fun x => ∫ y in c..d, partialX Q (x, y)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y => partialX Q (x, y)) hQx_cont c d
    exact hc.intervalIntegrable a b
  have h_outer_Py_int : IntervalIntegrable (fun x => ∫ y in c..d, partialY P (x, y)) volume a b := by
    have hc : Continuous (fun x => ∫ y in c..d, partialY P (x, y)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y => partialY P (x, y)) hPy_cont c d
    exact hc.intervalIntegrable a b
  rw [intervalIntegral.integral_sub h_outer_Qx_int h_outer_Py_int]
  have h_Py_ftc : ∀ x : ℝ, (∫ y in c..d, partialY P (x, y)) = P (x, d) - P (x, c) := by
    intro x
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => (differentiableAt_partialY hP x y).hasDerivAt)
      (Continuous.intervalIntegrable (hPy_cont.comp (continuous_const.prodMk continuous_id)) c d)
  have h_Py_int : (∫ x in a..b, ∫ y in c..d, partialY P (x, y)) =
      (∫ x in a..b, P (x, d)) - ∫ x in a..b, P (x, c) := by
    simp_rw [h_Py_ftc]
    exact intervalIntegral.integral_sub
      (Continuous.intervalIntegrable ((hP.continuous).comp (continuous_id.prodMk continuous_const)) a b)
      (Continuous.intervalIntegrable ((hP.continuous).comp (continuous_id.prodMk continuous_const)) a b)
  have h_Qx_swap : (∫ x in a..b, ∫ y in c..d, partialX Q (x, y)) =
      ∫ y in c..d, ∫ x in a..b, partialX Q (x, y) :=
    intervalIntegral_swap hQx_cont a b c d
  have h_Qx_ftc : ∀ y : ℝ, (∫ x in a..b, partialX Q (x, y)) = Q (b, y) - Q (a, y) := by
    intro y
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (differentiableAt_partialX hQ x y).hasDerivAt)
      (Continuous.intervalIntegrable (hQx_cont.comp (continuous_id.prodMk continuous_const)) a b)
  have h_Qx_int : (∫ x in a..b, ∫ y in c..d, partialX Q (x, y)) =
      (∫ y in c..d, Q (b, y)) - ∫ y in c..d, Q (a, y) := by
    rw [h_Qx_swap]
    simp_rw [h_Qx_ftc]
    exact intervalIntegral.integral_sub
      (Continuous.intervalIntegrable ((hQ.continuous).comp (continuous_const.prodMk continuous_id)) c d)
      (Continuous.intervalIntegrable ((hQ.continuous).comp (continuous_const.prodMk continuous_id)) c d)
  rw [h_Qx_int, h_Py_int]
  ring

/-- **Green's theorem on a Type I simple region** `{(x, y) | a ≤ x ≤ b ∧ g₁(x) ≤ y ≤ g₂(x)}`
for the `-∂P/∂y` component:
`∫ x in a..b, ∫ y in g₁ x .. g₂ x, (-∂P/∂y (x, y)) = (∫ x in a..b, P (x, g₁ x)) - ∫ x in a..b, P (x, g₂ x)`. -/
theorem greens_theorem_typeI (P : ℝ × ℝ → ℝ) (hP : ContDiff ℝ 1 P)
    (g₁ g₂ : ℝ → ℝ) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (a b : ℝ) :
    (∫ x in a..b, ∫ y in g₁ x..g₂ x, (-partialY P (x, y))) =
      (∫ x in a..b, P (x, g₁ x)) - ∫ x in a..b, P (x, g₂ x) := by
  have hPy_cont : Continuous (partialY P) := continuous_partialY hP
  have h_inner : ∀ x : ℝ, (∫ y in g₁ x..g₂ x, (-partialY P (x, y))) = P (x, g₁ x) - P (x, g₂ x) := by
    intro x
    rw [intervalIntegral.integral_neg]
    have hftc : (∫ y in g₁ x..g₂ x, partialY P (x, y)) = P (x, g₂ x) - P (x, g₁ x) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => (differentiableAt_partialY hP x y).hasDerivAt)
        (Continuous.intervalIntegrable (hPy_cont.comp (continuous_const.prodMk continuous_id))
          (g₁ x) (g₂ x))
    rw [hftc]
    ring
  simp_rw [h_inner]
  exact intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (hP.continuous.comp (continuous_id.prodMk hg₁)) a b)
    (Continuous.intervalIntegrable (hP.continuous.comp (continuous_id.prodMk hg₂)) a b)

/-- **Green's theorem on a Type II simple region** `{(x, y) | c ≤ y ≤ d ∧ h₁(y) ≤ x ≤ h₂(y)}`
for the `∂Q/∂x` component:
`∫ y in c..d, ∫ x in h₁ y .. h₂ y, ∂Q/∂x (x, y) = (∫ y in c..d, Q (h₂ y, y)) - ∫ y in c..d, Q (h₁ y, y)`. -/
theorem greens_theorem_typeII (Q : ℝ × ℝ → ℝ) (hQ : ContDiff ℝ 1 Q)
    (h₁ h₂ : ℝ → ℝ) (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) (c d : ℝ) :
    (∫ y in c..d, ∫ x in h₁ y..h₂ y, partialX Q (x, y)) =
      (∫ y in c..d, Q (h₂ y, y)) - ∫ y in c..d, Q (h₁ y, y) := by
  have hQx_cont : Continuous (partialX Q) := continuous_partialX hQ
  have h_inner : ∀ y : ℝ, (∫ x in h₁ y..h₂ y, partialX Q (x, y)) = Q (h₂ y, y) - Q (h₁ y, y) := by
    intro y
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (differentiableAt_partialX hQ x y).hasDerivAt)
      (Continuous.intervalIntegrable (hQx_cont.comp (continuous_id.prodMk continuous_const))
        (h₁ y) (h₂ y))
  simp_rw [h_inner]
  exact intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (hQ.continuous.comp (hh₂.prodMk continuous_id)) c d)
    (Continuous.intervalIntegrable (hQ.continuous.comp (hh₁.prodMk continuous_id)) c d)

/-- **Green's theorem on a Type III region** (simultaneously Type I and Type II):
If `D ⊆ ℝ × ℝ` is bounded and measurable, equals `{(x, y) | x ∈ [a, b] ∧ g₁ x ≤ y ≤ g₂ x}`
up to measure zero, and equals `{(x, y) | y ∈ [c, d] ∧ h₁ y ≤ x ≤ h₂ y}` up to measure zero,
then `∫ p in D, (∂Q/∂x p - ∂P/∂y p) = ((∫ x in a..b, P (x, g₁ x)) - ∫ x in a..b, P (x, g₂ x)) + ((∫ y in c..d, Q (h₂ y, y)) - ∫ y in c..d, Q (h₁ y, y))`. -/
theorem greens_theorem_typeIII (P Q : ℝ × ℝ → ℝ) (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q)
    (D : Set (ℝ × ℝ))
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (g₁ g₂ h₁ h₂ : ℝ → ℝ)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (hg_le : ∀ x ∈ Set.Icc a b, g₁ x ≤ g₂ x)
    (hh_le : ∀ y ∈ Set.Icc c d, h₁ y ≤ h₂ y)
    (hD_I : D = {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (g₁ p.1) (g₂ p.1)})
    (hD_II : D = {p : ℝ × ℝ | p.2 ∈ Set.Icc c d ∧ p.1 ∈ Set.Icc (h₁ p.2) (h₂ p.2)}) :
    ∫ p in D, (partialX Q p - partialY P p) =
      ((∫ x in a..b, P (x, g₁ x)) - ∫ x in a..b, P (x, g₂ x)) +
        ((∫ y in c..d, Q (h₂ y, y)) - ∫ y in c..d, Q (h₁ y, y)) := by
  have hQx_cont : Continuous (partialX Q) := continuous_partialX hQ
  have hPy_cont : Continuous (partialY P) := continuous_partialY hP
  have hD_compact : IsCompact D := by
    rw [hD_I]
    obtain ⟨m1, hm1⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁.continuousOn
    obtain ⟨m2, hm2⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂.continuousOn
    let M : ℝ := max (max (|a|) (|b|)) (max m1 m2)
    have hsub : {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (g₁ p.1) (g₂ p.1)} ⊆
        Set.Icc a b ×ˢ Set.Icc (-max m1 m2) (max m1 m2) := by
      intro p hp
      refine ⟨hp.1, ?_, ?_⟩
      · have := hm1 p.1 hp.1
        rw [Real.norm_eq_abs] at this
        linarith [neg_abs_le (g₁ p.1), le_max_left m1 m2, hp.2.1]
      · have := hm2 p.1 hp.1
        rw [Real.norm_eq_abs] at this
        linarith [le_abs_self (g₂ p.1), le_max_right m1 m2, hp.2.2]
    have hclosed : IsClosed {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (g₁ p.1) (g₂ p.1)} := by
      have h1 : IsClosed {p : ℝ × ℝ | p.1 ∈ Set.Icc a b} :=
        isClosed_Icc.preimage continuous_fst
      have h2 : IsClosed {p : ℝ × ℝ | g₁ p.1 ≤ p.2} :=
        isClosed_le (hg₁.comp continuous_fst) continuous_snd
      have h3 : IsClosed {p : ℝ × ℝ | p.2 ≤ g₂ p.1} :=
        isClosed_le continuous_snd (hg₂.comp continuous_fst)
      simpa [Set.ofPred_and] using h1.inter (h2.inter h3)
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub
  have hD_meas : MeasurableSet D := hD_compact.measurableSet
  have hQx_int : IntegrableOn (partialX Q) D volume :=
    hQx_cont.continuousOn.integrableOn_compact hD_compact
  have hPy_int : IntegrableOn (partialY P) D volume :=
    hPy_cont.continuousOn.integrableOn_compact hD_compact
  rw [integral_sub hQx_int hPy_int]
  have h_typeI_eq : -(∫ p in D, partialY P p) =
      (∫ x in a..b, P (x, g₁ x)) - ∫ x in a..b, P (x, g₂ x) := by
    rw [← greens_theorem_typeI P hP g₁ g₂ hg₁ hg₂ a b, ← MeasureTheory.integral_neg]
    have h_fub : (∫ p in D, (-partialY P p)) =
        ∫ x : ℝ, ∫ y : ℝ, D.indicator (fun q => -partialY P q) (x, y) := by
      rw [← MeasureTheory.integral_indicator hD_meas]
      exact integral_prod (fun q => D.indicator (fun r => -partialY P r) q)
        ((integrable_indicator_iff hD_meas).mpr hPy_int.neg)
    have h_inner : ∀ x : ℝ, (∫ y : ℝ, D.indicator (fun q => -partialY P q) (x, y)) =
        (Set.Icc a b).indicator (fun x => ∫ y in g₁ x..g₂ x, (-partialY P (x, y))) x := by
      intro x
      by_cases hx : x ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hx, intervalIntegral.integral_of_le (hg_le x hx),
          ← integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ Set.Icc (g₁ x) (g₂ x)
        · have hp : (x, y) ∈ D := by rw [hD_I]; exact ⟨hx, hy⟩
          simp [hp, hy]
        · have hp : (x, y) ∉ D := by rw [hD_I]; exact fun h => hy h.2
          simp [hp, hy]
      · rw [Set.indicator_of_notMem hx]
        have h0 : (fun y : ℝ => D.indicator (fun q => -partialY P q) (x, y)) = 0 := by
          funext y
          have hp : (x, y) ∉ D := by rw [hD_I]; exact fun h => hx h.1
          simp [hp]
        simp [h0]
    rw [h_fub]
    simp_rw [h_inner, MeasureTheory.integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have h_typeII_eq : (∫ p in D, partialX Q p) =
      (∫ y in c..d, Q (h₂ y, y)) - ∫ y in c..d, Q (h₁ y, y) := by
    rw [← greens_theorem_typeII Q hQ h₁ h₂ hh₁ hh₂ c d]
    have h_fub : (∫ p in D, partialX Q p) =
        ∫ y : ℝ, ∫ x : ℝ, D.indicator (partialX Q) (x, y) := by
      rw [← MeasureTheory.integral_indicator hD_meas]
      exact integral_prod_symm (fun q => D.indicator (partialX Q) q)
        ((integrable_indicator_iff hD_meas).mpr hQx_int)
    have h_inner : ∀ y : ℝ, (∫ x : ℝ, D.indicator (partialX Q) (x, y)) =
        (Set.Icc c d).indicator (fun y => ∫ x in h₁ y..h₂ y, partialX Q (x, y)) y := by
      intro y
      by_cases hy : y ∈ Set.Icc c d
      · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le (hh_le y hy),
          ← integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Set.Icc (h₁ y) (h₂ y)
        · have hp : (x, y) ∈ D := by rw [hD_II]; exact ⟨hy, hx⟩
          simp [hp, hx]
        · have hp : (x, y) ∉ D := by rw [hD_II]; exact fun h => hx h.2
          simp [hp, hx]
      · rw [Set.indicator_of_notMem hy]
        have h0 : (fun x : ℝ => D.indicator (partialX Q) (x, y)) = 0 := by
          funext x
          have hp : (x, y) ∉ D := by rw [hD_II]; exact fun h => hy h.1
          simp [hp]
        simp [h0]
    rw [h_fub]
    simp_rw [h_inner, MeasureTheory.integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
  rw [sub_eq_add_neg, h_typeII_eq, h_typeI_eq, add_comm]

/-- **Green's theorem area formula** on a rectangle `[a, b] × [c, d]`:
`Area([a,b] × [c,d]) = ½ ∮ (x dy - y dx)`. -/
theorem area_formula_rectangle (a b c d : ℝ) :
    (b - a) * (d - c) =
      ((∫ _ in a..b, (-c / 2)) + (∫ _ in c..d, (b / 2)) -
        (∫ _ in a..b, (-d / 2)) - (∫ _ in c..d, (a / 2))) := by
  have hP : ContDiff ℝ 1 (fun p : ℝ × ℝ => (-1 / 2 : ℝ) * p.2) := by fun_prop
  have hQ : ContDiff ℝ 1 (fun p : ℝ × ℝ => (1 / 2 : ℝ) * p.1) := by fun_prop
  have hG := greens_theorem_rectangle (fun p : ℝ × ℝ => (-1 / 2 : ℝ) * p.2)
    (fun p : ℝ × ℝ => (1 / 2 : ℝ) * p.1) hP hQ a b c d
  have h_integrand : ∀ x y : ℝ,
      partialX (fun p : ℝ × ℝ => (1 / 2 : ℝ) * p.1) (x, y) -
        partialY (fun p : ℝ × ℝ => (-1 / 2 : ℝ) * p.2) (x, y) = 1 := by
    intro x y
    have hx : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * u) (1 / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
    have hy : HasDerivAt (fun v : ℝ => (-1 / 2 : ℝ) * v) (-1 / 2) y := by
      simpa using (hasDerivAt_id y).const_mul (-1 / 2 : ℝ)
    rw [partialX, partialY, hx.deriv, hy.deriv]
    ring
  simp_rw [h_integrand] at hG
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hG ⊢
  linarith

/-- **Green's theorem area formula** on a Type III region `D`:
`Area(D) = ½ ∮_{∂D} (x dy - y dx)`. -/
theorem area_formula_typeIII (D : Set (ℝ × ℝ))
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (g₁ g₂ h₁ h₂ : ℝ → ℝ)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (hg_le : ∀ x ∈ Set.Icc a b, g₁ x ≤ g₂ x)
    (hh_le : ∀ y ∈ Set.Icc c d, h₁ y ≤ h₂ y)
    (hD_I : D = {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (g₁ p.1) (g₂ p.1)})
    (hD_II : D = {p : ℝ × ℝ | p.2 ∈ Set.Icc c d ∧ p.1 ∈ Set.Icc (h₁ p.2) (h₂ p.2)}) :
    (volume D).toReal =
      ((∫ x in a..b, (-g₁ x / 2)) - ∫ x in a..b, (-g₂ x / 2)) +
        ((∫ y in c..d, (h₂ y / 2)) - ∫ y in c..d, (h₁ y / 2)) := by
  have hP : ContDiff ℝ 1 (fun p : ℝ × ℝ => (-1 / 2 : ℝ) * p.2) := by fun_prop
  have hQ : ContDiff ℝ 1 (fun p : ℝ × ℝ => (1 / 2 : ℝ) * p.1) := by fun_prop
  have hG := greens_theorem_typeIII (fun p : ℝ × ℝ => (-1 / 2 : ℝ) * p.2)
    (fun p : ℝ × ℝ => (1 / 2 : ℝ) * p.1)
    hP hQ D a b c d hab hcd g₁ g₂ h₁ h₂ hg₁ hg₂ hh₁ hh₂ hg_le hh_le hD_I hD_II
  have h_integrand : ∀ p : ℝ × ℝ,
      partialX (fun q : ℝ × ℝ => (1 / 2 : ℝ) * q.1) p -
        partialY (fun q : ℝ × ℝ => (-1 / 2 : ℝ) * q.2) p = 1 := by
    intro p
    have hx : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * u) (1 / 2) p.1 := by
      simpa using (hasDerivAt_id p.1).const_mul (1 / 2 : ℝ)
    have hy : HasDerivAt (fun v : ℝ => (-1 / 2 : ℝ) * v) (-1 / 2) p.2 := by
      simpa using (hasDerivAt_id p.2).const_mul (-1 / 2 : ℝ)
    rw [partialX, partialY, hx.deriv, hy.deriv]
    ring
  simp_rw [h_integrand, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hG
  convert hG using 2
  · congr 1
    · refine intervalIntegral.integral_congr fun x _ => ?_; ring
    · refine intervalIntegral.integral_congr fun x _ => ?_; ring
  · congr 1
    · refine intervalIntegral.integral_congr fun y _ => ?_; ring
    · refine intervalIntegral.integral_congr fun y _ => ?_; ring

end GreensTheorem
