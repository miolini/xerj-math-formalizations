/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Cameron-Martin Theorem

This file formalizes the Cameron-Martin theorem for Gaussian measures:
1. (`cameronMartin_one`, `cameronMartin_fin`) On `ℝ` and finite-dimensional product Gaussian
   spaces `(Fin n → ℝ, ∏ i, N(0, 1))`, the translated measure `γ.map (· + h)` is mutually
   absolutely continuous with respect to `γ` with explicit Radon-Nikodym density
   `exp (∑ i, h i * x i - (1 / 2) * ∑ i, (h i) ^ 2)`.
2. (`cameronMartin_equiv_of_summable`, `cameronMartin_mutuallySingular_of_not_summable`,
   `cameronMartin_dichotomy`) On the infinite product Gaussian space
   `(ℕ → ℝ, Measure.infinitePi (fun _ => gaussianReal 0 1))`, `γ.map (· + h)` and `γ` are
   mutually absolutely continuous if `∑' n, (h n) ^ 2 < ∞` (`h ∈ ℓ²`), and mutually singular
   otherwise.
-/

namespace CameronMartin

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

section FiniteDimensional

/-- Explicit 1D Cameron-Martin density: translating `gaussianReal 0 1` by `h : ℝ` multiplies
its density by `exp (h * x - h ^ 2 / 2)`. -/
theorem cameronMartin_one (h : ℝ) :
    (gaussianReal 0 1).map (· + h) =
      (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (Real.exp (h * x - h ^ 2 / 2))) := by
  rw [gaussianReal_map_add_const, zero_add]
  rw [gaussianReal_of_var_ne_zero h one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [← withDensity_mul volume]
  · refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
    simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · exact ENNReal.measurable_ofReal.comp (by fun_prop)
  · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (by fun_prop))

/-- Radon-Nikodym derivative of the translated 1D standard Gaussian measure. -/
theorem rnDeriv_cameronMartin_one (h : ℝ) :
    ∂((gaussianReal 0 1).map (· + h))/∂(gaussianReal 0 1) =ᵐ[gaussianReal 0 1]
      fun x => ENNReal.ofReal (Real.exp (h * x - h ^ 2 / 2)) := by
  rw [cameronMartin_one h]
  refine Measure.rnDeriv_withDensity (gaussianReal 0 1) ?_
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (by fun_prop))

private lemma integral_exp_mul_gaussianReal (t : ℝ) :
    ∫ x : ℝ, Real.exp (t * x) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  have h_pdf := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero
    (f := fun x : ℝ => Real.exp (t * x))
  rw [h_pdf]
  simp_rw [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have h_eq : (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (t * x)) =
      fun x : ℝ => Real.exp (t ^ 2 / 2) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-((x - t) ^ 2 / 2))) := by
    ext x
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (t * x)
      _ = (√(2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * Real.exp (t * x)) := mul_assoc _ _ _
      _ = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2 + t * x) := by rw [← Real.exp_add]
      _ = (√(2 * Real.pi))⁻¹ * Real.exp (t ^ 2 / 2 + -((x - t) ^ 2 / 2)) := by congr 2; ring
      _ = Real.exp (t ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-((x - t) ^ 2 / 2))) := by
          rw [Real.exp_add]; ring
  rw [h_eq, integral_const_mul]
  have h_int_one : ∫ x : ℝ, (√(2 * Real.pi))⁻¹ * Real.exp (-((x - t) ^ 2 / 2)) = 1 := by
    have h_pdf_t := integral_gaussianReal_eq_integral_smul (μ := t) (v := 1) one_ne_zero
      (f := fun _ : ℝ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one, integral_const, Measure.real_def, measure_univ,
      ENNReal.toReal_one] at h_pdf_t
    simpa [gaussianPDFReal, NNReal.coe_one, mul_one, neg_div] using h_pdf_t.symm
  rw [h_int_one, mul_one]

private lemma integrable_pi_fintype_prod {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (g : ι → ℝ → ℝ) (hg : ∀ i, Integrable (g i) (μ i)) :
    Integrable (fun x : ι → ℝ => ∏ i, g i (x i)) (Measure.pi μ) := by
  let e := (Fintype.equivFin ι).symm
  have h_mp := measurePreserving_piCongrLeft μ e
  rw [← h_mp.integrable_comp_emb (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).measurableEmbedding]
  have h_fin : ∀ (n : ℕ) (ν : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
      (f : ∀ j : Fin n, ℝ → ℝ), (∀ j, Integrable (f j) (ν j)) →
      Integrable (fun x : Fin n → ℝ => ∏ j, f j (x j)) (Measure.pi ν) := by
    intro n
    induction n with
    | zero => intro _ _ _ _; exact integrable_const _
    | succ k ihk =>
      intro ν _ f hf
      have h_mp_cons := (measurePreserving_piFinSuccAbove (fun j => ν j) 0).symm
      rw [← h_mp_cons.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm.measurableEmbedding]
      have h_eq : ((fun x : Fin (k + 1) → ℝ => ∏ j, f j (x j)) ∘
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm) =
          fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j) := by
        ext p; simp [Fin.prod_univ_succ]
      rw [h_eq]
      exact (hf 0).mul_prod (ihk (fun j => ν j.succ) (fun j => f j.succ) (fun j => hf j.succ))
  convert h_fin (Fintype.card ι) (fun j => μ (e j)) (fun j => g (e j))
    (fun j => hg (e j)) using 1
  ext x
  simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft]
  exact (Fintype.prod_equiv e _ _ (fun i => by simp [Equiv.piCongrLeft_apply_apply])).symm

private lemma pi_withDensity_ofReal {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι → ℝ → ℝ) (hf_nonneg : ∀ i y, 0 ≤ f i y)
    (_hf_meas : ∀ i, Measurable (f i)) (hf_int : ∀ i, Integrable (f i) (μ i))
    (hf_one : ∀ i, ∫ y, f i y ∂(μ i) = 1) :
    Measure.pi (fun i => (μ i).withDensity (fun y => ENNReal.ofReal (f i y))) =
      (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  have : ∀ i, IsProbabilityMeasure ((μ i).withDensity (fun y => ENNReal.ofReal (f i y))) := by
    intro i
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf_int i).restrict (ae_of_all _ (hf_nonneg i))]
    simp [hf_one i]
  refine Measure.pi_eq (μ := fun i => (μ i).withDensity (fun y => ENNReal.ofReal (f i y)))
    fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have h_ind_eq : ∀ x : ι → ℝ,
      (Set.univ.pi s).indicator (fun x => ENNReal.ofReal (∏ i, f i (x i))) x =
        ENNReal.ofReal (∏ i, (s i).indicator (f i) (x i)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      have h_zero : ∏ j, (s j).indicator (f j) (x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
      simp [h_zero]
  have h_int_prod : Integrable (fun x : ι → ℝ => ∏ i, (s i).indicator (f i) (x i)) (Measure.pi μ) := by
    have h_ind_int : ∀ i, Integrable ((s i).indicator (f i)) (μ i) :=
      fun i => (hf_int i).indicator (hs i)
    let e := (Fintype.equivFin ι).symm
    have h_mp := measurePreserving_piCongrLeft μ e
    rw [← h_mp.integrable_comp_emb (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).measurableEmbedding]
    have h_fin : ∀ (n : ℕ) (ν : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
        (g : ∀ j : Fin n, ℝ → ℝ), (∀ j, Integrable (g j) (ν j)) →
        Integrable (fun x : Fin n → ℝ => ∏ j, g j (x j)) (Measure.pi ν) := by
      intro n
      induction n with
      | zero => intro _ _ _ _; exact integrable_const _
      | succ k ihk =>
        intro ν _ g hg
        have h_mp_cons := (measurePreserving_piFinSuccAbove (fun j => ν j) 0).symm
        rw [← h_mp_cons.integrable_comp_emb
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm.measurableEmbedding]
        have h_eq : ((fun x : Fin (k + 1) → ℝ => ∏ j, g j (x j)) ∘
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm) =
            fun p : ℝ × (Fin k → ℝ) => g 0 p.1 * ∏ j : Fin k, g j.succ (p.2 j) := by
          ext p; simp [Fin.prod_univ_succ]
        rw [h_eq]
        exact (hg 0).mul_prod (ihk (fun j => ν j.succ) (fun j => g j.succ) (fun j => hg j.succ))
    convert h_fin (Fintype.card ι) (fun j => μ (e j)) (fun j => (s (e j)).indicator (f (e j)))
      (fun j => h_ind_int (e j)) using 1
    ext x
    simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft]
    exact Fintype.prod_equiv (Fintype.equivFin ι) _ _
      (fun i => by simp [Equiv.piCongrLeft_apply, e])
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [h_ind_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal h_int_prod
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => hf_nonneg i _) _)]
  rw [integral_fintype_prod_eq_prod]
  have h_prod_ofReal : ENNReal.ofReal (∏ i, ∫ x, (s i).indicator (f i) x ∂μ i) =
      ∏ i, ENNReal.ofReal (∫ x, (s i).indicator (f i) x ∂μ i) :=
    ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
      (f := fun i => ∫ x, (s i).indicator (f i) x ∂μ i) (fun i _ => integral_nonneg fun y =>
      Set.indicator_nonneg (fun _ _ => hf_nonneg i _) y)
  rw [h_prod_ofReal]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h_ind : (fun a => ENNReal.ofReal ((s i).indicator (f i) a)) =
      (s i).indicator (fun a => ENNReal.ofReal (f i a)) := by
    ext a; by_cases ha : a ∈ s i <;> simp [ha]
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i), ← h_ind,
    ← ofReal_integral_eq_lintegral_ofReal ((hf_int i).indicator (hs i))
      (ae_of_all _ fun y => Set.indicator_nonneg (fun _ _ => hf_nonneg i _) y)]

/-- **Finite-dimensional Cameron-Martin theorem**: for the standard product Gaussian measure
`γ = Measure.pi (fun _ : Fin n => gaussianReal 0 1)` on `Fin n → ℝ` and any `h : Fin n → ℝ`,
`γ.map (· + h) = γ.withDensity (fun x => ENNReal.ofReal (Real.exp (∑ i, h i * x i - (1 / 2) * ∑ i, (h i) ^ 2)))`. -/
theorem cameronMartin_fin (n : ℕ) (h : Fin n → ℝ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (· + h) =
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).withDensity
        (fun x => ENNReal.ofReal
          (Real.exp (∑ i : Fin n, h i * x i - (1 / 2 : ℝ) * ∑ i : Fin n, (h i) ^ 2))) := by
  let γ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have h_map_pi : γ.map (· + h) = Measure.pi (fun i : Fin n => (gaussianReal 0 1).map (· + h i)) := by
    have h_eq : (fun x : Fin n → ℝ => x + h) = fun x i => x i + h i := rfl
    rw [h_eq]
    dsimp only [γ]
    exact Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1)
      (fun i => (measurable_add_const (h i)).aemeasurable)
  rw [h_map_pi]
  simp_rw [cameronMartin_one]
  have h_int_one : ∀ i : Fin n, ∫ y : ℝ, Real.exp (h i * y - (h i) ^ 2 / 2) ∂(gaussianReal 0 1) = 1 := by
    intro i
    have h_eq : (fun y : ℝ => Real.exp (h i * y - (h i) ^ 2 / 2)) =
        fun y => Real.exp (-(h i) ^ 2 / 2) * Real.exp (h i * y) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    rw [h_eq, integral_const_mul, integral_exp_mul_gaussianReal, ← Real.exp_add,
      show -(h i) ^ 2 / 2 + (h i) ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have h_int : ∀ i : Fin n, Integrable (fun y : ℝ => Real.exp (h i * y - (h i) ^ 2 / 2)) (gaussianReal 0 1) := by
    intro i
    have h_eq : (fun y : ℝ => Real.exp (h i * y - (h i) ^ 2 / 2)) =
        fun y => Real.exp (-(h i) ^ 2 / 2) * Real.exp (h i * y) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    rw [h_eq]
    refine Integrable.const_mul ?_ _
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
    rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have h_eq2 : (fun y : ℝ => (ENNReal.ofReal (gaussianPDFReal 0 1 y)).toReal • Real.exp (h i * y)) =
        fun y => Real.exp ((h i) ^ 2 / 2) * gaussianPDFReal (h i) 1 y := by
      ext y
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
      simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      have h_exp : Real.exp (-y ^ 2 / 2) * Real.exp (h i * y) =
          Real.exp ((h i) ^ 2 / 2) * Real.exp (-(y - h i) ^ 2 / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * Real.exp (h i * y)
        _ = (√(2 * Real.pi))⁻¹ * (Real.exp (-y ^ 2 / 2) * Real.exp (h i * y)) := mul_assoc _ _ _
        _ = (√(2 * Real.pi))⁻¹ * (Real.exp ((h i) ^ 2 / 2) * Real.exp (-(y - h i) ^ 2 / 2)) := by
            rw [h_exp]
        _ = Real.exp ((h i) ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(y - h i) ^ 2 / 2)) := by
            ring
    rw [h_eq2]
    exact (integrable_gaussianPDFReal (h i) 1).const_mul _
  rw [pi_withDensity_ofReal (fun _ => gaussianReal 0 1)
    (fun i y => Real.exp (h i * y - (h i) ^ 2 / 2))
    (fun _ _ => Real.exp_nonneg _)
    (fun i => Real.measurable_exp.comp (by fun_prop))
    h_int h_int_one]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← Real.exp_sum]
  congr 2
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

/-- Radon-Nikodym derivative of the translated finite-dimensional standard Gaussian measure. -/
theorem rnDeriv_cameronMartin_fin (n : ℕ) (h : Fin n → ℝ) :
    ∂((Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (· + h))/∂(Measure.pi
        (fun _ : Fin n => gaussianReal 0 1)) =ᵐ[Measure.pi (fun _ : Fin n => gaussianReal 0 1)]
      fun x => ENNReal.ofReal
        (Real.exp (∑ i : Fin n, h i * x i - (1 / 2 : ℝ) * ∑ i : Fin n, (h i) ^ 2)) := by
  rw [cameronMartin_fin n h]
  refine Measure.rnDeriv_withDensity _ ?_
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
  refine Measurable.sub ?_ measurable_const
  exact Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul (measurable_pi_apply i)

end FiniteDimensional

section InfiniteDimensional

private lemma integrable_sq_cylinder (I : Finset ℕ) (h : ℕ → ℝ) :
    Integrable (fun x : ℕ → ℝ => (∏ i ∈ I, Real.exp (h i * x i - (h i) ^ 2 / 2)) ^ 2)
      (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)) := by
  let γ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
  let f : ℕ → ℝ → ℝ := fun i y => Real.exp (2 * h i * y - (h i) ^ 2)
  have h_sq : (fun x : ℕ → ℝ => (∏ i ∈ I, Real.exp (h i * x i - (h i) ^ 2 / 2)) ^ 2) =
      fun x : ℕ → ℝ => (fun y : ∀ _ : I, ℝ => ∏ i : I, f i.1 (y i)) (I.restrict x) := by
    ext x
    change (∏ i ∈ I, Real.exp (h i * x i - (h i) ^ 2 / 2)) ^ 2 = ∏ i : I, f i.1 (x i.1)
    rw [← Finset.prod_pow, ← Finset.prod_coe_sort I]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [f]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h_sq]
  change Integrable ((fun y : ∀ _ : I, ℝ => ∏ i : I, f i.1 (y i)) ∘
    (I.restrict : (ℕ → ℝ) → ∀ _ : I, ℝ)) _
  refine (integrable_map_measure (g := fun y : ∀ _ : I, ℝ => ∏ i : I, f i.1 (y i)) ?_
    (Finset.measurable_restrict (X := fun _ : ℕ => ℝ) I).aemeasurable).mp ?_
  · exact (Finset.measurable_prod Finset.univ fun i _ =>
      Real.measurable_exp.comp (by fun_prop)).aestronglyMeasurable
  rw [Measure.infinitePi_map_restrict]
  refine integrable_pi_fintype_prod (fun _ : I => gaussianReal 0 1) (fun i => f i.1) fun i => ?_
  have h_eq : f i.1 = fun y : ℝ => Real.exp (-(h i.1) ^ 2) * Real.exp (2 * h i.1 * y) := by
    ext y; dsimp [f]; rw [← Real.exp_add]; congr 1; ring
  rw [h_eq]
  refine Integrable.const_mul ?_ _
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h_eq2 : (fun y : ℝ => (ENNReal.ofReal (gaussianPDFReal 0 1 y)).toReal • Real.exp (2 * h i.1 * y)) =
      fun y => Real.exp ((2 * h i.1) ^ 2 / 2) * gaussianPDFReal (2 * h i.1) 1 y := by
    ext y
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have h_exp : Real.exp (-y ^ 2 / 2) * Real.exp (2 * h i.1 * y) =
        Real.exp ((2 * h i.1) ^ 2 / 2) * Real.exp (-(y - 2 * h i.1) ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * Real.exp (2 * h i.1 * y)
      _ = (√(2 * Real.pi))⁻¹ * (Real.exp (-y ^ 2 / 2) * Real.exp (2 * h i.1 * y)) := mul_assoc _ _ _
      _ = (√(2 * Real.pi))⁻¹ * (Real.exp ((2 * h i.1) ^ 2 / 2) * Real.exp (-(y - 2 * h i.1) ^ 2 / 2)) := by
          rw [h_exp]
      _ = Real.exp ((2 * h i.1) ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(y - 2 * h i.1) ^ 2 / 2)) := by
          ring
  rw [h_eq2]
  exact (integrable_gaussianPDFReal (2 * h i.1) 1).const_mul _

private lemma l2_bound_cylinder {I : Finset ℕ} (h : ℕ → ℝ) :
    ∫ x : ℕ → ℝ, (∏ i ∈ I, Real.exp (h i * x i - (h i) ^ 2 / 2)) ^ 2
        ∂(Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)) =
      Real.exp (∑ i ∈ I, (h i) ^ 2) := by
  let γ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
  let f : ℕ → ℝ → ℝ := fun i y => Real.exp (2 * h i * y - (h i) ^ 2)
  have h_sq : (fun x : ℕ → ℝ => (∏ i ∈ I, Real.exp (h i * x i - (h i) ^ 2 / 2)) ^ 2) =
      fun x : ℕ → ℝ => (fun y : ∀ _ : I, ℝ => ∏ i : I, f i.1 (y i)) (I.restrict x) := by
    ext x
    change (∏ i ∈ I, Real.exp (h i * x i - (h i) ^ 2 / 2)) ^ 2 = ∏ i : I, f i.1 (x i.1)
    rw [← Finset.prod_pow, ← Finset.prod_coe_sort I]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [f]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h_sq]
  have h_int_map : ∫ x : ℕ → ℝ, (fun y : ∀ _ : I, ℝ => ∏ i : I, f i.1 (y i)) (I.restrict x) ∂γ =
      ∫ y : ∀ _ : I, ℝ, ∏ i : I, f i.1 (y i) ∂(γ.map I.restrict) :=
    (integral_map (Finset.measurable_restrict (X := fun _ : ℕ => ℝ) I).aemeasurable
      (Finset.measurable_prod Finset.univ fun i _ =>
        Real.measurable_exp.comp ((measurable_const.mul (measurable_pi_apply i)).sub measurable_const)).aestronglyMeasurable).symm
  rw [h_int_map, Measure.infinitePi_map_restrict, integral_fintype_prod_eq_prod]
  have h_each : ∀ i : I, ∫ y : ℝ, f i.1 y ∂(gaussianReal 0 1) = Real.exp ((h i.1) ^ 2) := by
    intro i
    have h_eq : f i.1 = fun y : ℝ => Real.exp (-(h i.1) ^ 2) * Real.exp (2 * h i.1 * y) := by
      ext y; dsimp [f]; rw [← Real.exp_add]; congr 1; ring
    rw [h_eq, integral_const_mul, integral_exp_mul_gaussianReal, ← Real.exp_add]
    congr 1; ring
  rw [Finset.prod_congr rfl (fun i _ => h_each i), ← Real.exp_sum,
    ← Finset.sum_coe_sort I (fun i => (h i) ^ 2)]

private lemma ac_of_cylinder_bound {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {𝒜 : Set (Set Ω)} (h𝒜_gen : ‹MeasurableSpace Ω› = MeasurableSpace.generateFrom 𝒜)
    (h𝒜_empty : ∅ ∈ 𝒜) (h𝒜_compl : ∀ s ∈ 𝒜, sᶜ ∈ 𝒜)
    (h𝒜_inter : ∀ s ∈ 𝒜, ∀ t ∈ 𝒜, s ∩ t ∈ 𝒜)
    {C : ℝ} (hC : 0 ≤ C)
    (h_bound : ∀ s ∈ 𝒜, (ν s).toReal ≤ C * Real.sqrt (μ s).toReal) :
    ν ≪ μ := by
  let m : Measure Ω := (1 / 2 : ℝ≥0∞) • (μ + ν)
  have hm_prob : IsProbabilityMeasure m := ⟨by
    simp only [m, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have h_approx : ∀ s, MeasurableSet s → ∀ δ : ℝ, 0 < δ →
      ∃ c ∈ 𝒜, (m (symmDiff s c)).toReal < δ := by
    intro s hs
    rw [h𝒜_gen] at hs
    refine MeasurableSpace.generateFrom_induction 𝒜 (fun s _ =>
      ∀ δ : ℝ, 0 < δ → ∃ c ∈ 𝒜, (m (symmDiff s c)).toReal < δ) ?_ ?_ ?_ ?_ s hs
    · intro c hc _ δ hδ
      exact ⟨c, hc, by simp [symmDiff_self, hδ]⟩
    · intro δ hδ
      exact ⟨∅, h𝒜_empty, by simp [hδ]⟩
    · intro t _ ih δ hδ
      obtain ⟨c, hc, htc⟩ := ih δ hδ
      refine ⟨cᶜ, h𝒜_compl c hc, ?_⟩
      rwa [show symmDiff tᶜ cᶜ = symmDiff t c by ext x; simp [symmDiff]; tauto]
    ·
        intro f hf_meas ih δ hδ
        let U : Set Ω := ⋃ n, f n
        let U_N : ℕ → Set Ω := fun N => ⋃ n ∈ Finset.range N, f n
        have h_mono : Monotone U_N := fun M N hMN x hx => by
          simp only [U_N, mem_iUnion, Finset.mem_range, exists_prop] at hx ⊢
          obtain ⟨n, hn, hnx⟩ := hx
          exact ⟨n, lt_of_lt_of_le hn hMN, hnx⟩
        have h_eq_U : U = ⋃ N, U_N N := by
          ext x; simp only [U, U_N, mem_iUnion, Finset.mem_range, exists_prop]
          exact ⟨fun ⟨n, hnx⟩ => ⟨n + 1, n, Nat.lt_succ_self n, hnx⟩, fun ⟨_, n, _, hnx⟩ => ⟨n, hnx⟩⟩
        have h_tend : Tendsto (fun N => m (U_N N)) atTop (𝓝 (m U)) := by
          rw [h_eq_U]
          exact tendsto_measure_iUnion_atTop h_mono
        have h_tend_real : Tendsto (fun N => (m (U_N N)).toReal) atTop (𝓝 (m U).toReal) :=
          (ENNReal.continuousAt_toReal (measure_ne_top m U)).tendsto.comp h_tend
        rw [Metric.tendsto_atTop] at h_tend_real
        obtain ⟨N, hN⟩ := h_tend_real (δ / 2) (by positivity)
        have hN_diff : (m (U \ U_N N)).toReal < δ / 2 := by
          have h_sub_N : U_N N ⊆ U := iUnion₂_subset fun n _ => subset_iUnion f n
          have h_meas_N : MeasurableSet (U_N N) :=
            Finset.measurableSet_biUnion (Finset.range N) fun n _ => by
              rw [h𝒜_gen]; exact hf_meas n
          rw [measure_sdiff h_sub_N h_meas_N.nullMeasurableSet (measure_ne_top m _),
            ENNReal.toReal_sub_of_le (measure_mono h_sub_N) (measure_ne_top m _)]
          have h_dist := hN N le_rfl
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
            (ENNReal.toReal_mono (measure_ne_top m U) (measure_mono h_sub_N)))] at h_dist
          exact h_dist
        have h_each : ∀ n : ℕ, ∃ c ∈ 𝒜, (m (symmDiff (f n) c)).toReal < δ / (2 * (N + 1)) :=
          fun n => ih n (δ / (2 * (N + 1))) (by positivity)
        choose c hc_mem hc_lt using h_each
        have h𝒜_union : ∀ k : ℕ, (⋃ n ∈ Finset.range k, c n) ∈ 𝒜 := by
          intro k
          induction k with
          | zero => simpa using h𝒜_empty
          | succ k ihk =>
            have h_eq : (⋃ n ∈ Finset.range (k + 1), c n) =
                (⋃ n ∈ Finset.range k, c n) ∪ c k := by
              ext x; simp only [mem_iUnion, Finset.mem_range, mem_union, exists_prop]
              constructor
              · rintro ⟨n, hn, hnx⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | rfl
                · exact Or.inl ⟨n, h, hnx⟩
                · exact Or.inr hnx
              · rintro (⟨n, hn, hnx⟩ | hkx)
                · exact ⟨n, Nat.lt_succ_of_lt hn, hnx⟩
                · exact ⟨k, Nat.lt_succ_self k, hkx⟩
            rw [h_eq, show (⋃ n ∈ Finset.range k, c n) ∪ c k =
              ((⋃ n ∈ Finset.range k, c n)ᶜ ∩ (c k)ᶜ)ᶜ by ext x; simp]
            exact h𝒜_compl _ (h𝒜_inter _ (h𝒜_compl _ ihk) _ (h𝒜_compl _ (hc_mem k)))
        refine ⟨⋃ n ∈ Finset.range N, c n, h𝒜_union N, ?_⟩
        have h_symm1 : symmDiff (U_N N) (⋃ n ∈ Finset.range N, c n) ⊆
            ⋃ n ∈ Finset.range N, symmDiff (f n) (c n) := by
          intro x hx
          rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
          · simp only [U_N, mem_iUnion, Finset.mem_range, exists_prop] at hx1 hx2 ⊢
            obtain ⟨n, hn, hfn⟩ := hx1
            exact ⟨n, hn, Or.inl ⟨hfn, fun hcn => hx2 ⟨n, hn, hcn⟩⟩⟩
          · simp only [U_N, mem_iUnion, Finset.mem_range, exists_prop] at hx1 hx2 ⊢
            obtain ⟨n, hn, hcn⟩ := hx1
            exact ⟨n, hn, Or.inr ⟨hcn, fun hfn => hx2 ⟨n, hn, hfn⟩⟩⟩
        have h_symm1_meas : (m (symmDiff (U_N N) (⋃ n ∈ Finset.range N, c n))).toReal < δ / 2 := by
          have h_le : m (symmDiff (U_N N) (⋃ n ∈ Finset.range N, c n)) ≤
              ∑ n ∈ Finset.range N, m (symmDiff (f n) (c n)) :=
            (measure_mono h_symm1).trans (measure_biUnion_finset_le _ _)
          have h_le_real : (m (symmDiff (U_N N) (⋃ n ∈ Finset.range N, c n))).toReal ≤
              ∑ n ∈ Finset.range N, (m (symmDiff (f n) (c n))).toReal := by
            have := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun n _ => measure_ne_top m _) h_le
            rwa [ENNReal.toReal_sum (fun n _ => measure_ne_top m _)] at this
          have h_sum_lt : ∑ n ∈ Finset.range N, (m (symmDiff (f n) (c n))).toReal < δ / 2 := by
            rcases eq_or_ne N 0 with rfl | hN0
            · simp; positivity
            calc ∑ n ∈ Finset.range N, (m (symmDiff (f n) (c n))).toReal
              _ < ∑ _n ∈ Finset.range N, (δ / (2 * (N + 1))) :=
                  Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)⟩
                    fun n _ => hc_lt n
              _ = N * (δ / (2 * (N + 1))) := by simp [Finset.sum_const, nsmul_eq_mul]
              _ < δ / 2 := by
                  have hN1 : (0 : ℝ) < N + 1 := by positivity
                  have : (N : ℝ) / (N + 1) < 1 := (div_lt_one hN1).mpr (by linarith)
                  calc (N : ℝ) * (δ / (2 * (N + 1)))
                    _ = ((N : ℝ) / (N + 1)) * (δ / 2) := by field_simp
                    _ < 1 * (δ / 2) := mul_lt_mul_of_pos_right this (by positivity)
                    _ = δ / 2 := one_mul _
          exact lt_of_le_of_lt h_le_real h_sum_lt
        have h_symm2 : symmDiff U (⋃ n ∈ Finset.range N, c n) ⊆
            (U \ U_N N) ∪ symmDiff (U_N N) (⋃ n ∈ Finset.range N, c n) := by
          intro x hx
          rcases hx with ⟨hxU, hxc⟩ | ⟨hxc, hxU⟩
          · by_cases hxUN : x ∈ U_N N
            · exact Or.inr (Or.inl ⟨hxUN, hxc⟩)
            · exact Or.inl ⟨hxU, hxUN⟩
          · refine Or.inr (Or.inr ⟨hxc, fun hxUN => hxU ?_⟩)
            exact (iUnion₂_subset fun n _ => subset_iUnion f n) hxUN
        calc (m (symmDiff U (⋃ n ∈ Finset.range N, c n))).toReal
          _ ≤ (m ((U \ U_N N) ∪ symmDiff (U_N N) (⋃ n ∈ Finset.range N, c n))).toReal :=
              ENNReal.toReal_mono (measure_ne_top m _) (measure_mono h_symm2)
          _ ≤ (m (U \ U_N N) + m (symmDiff (U_N N) (⋃ n ∈ Finset.range N, c n))).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top m _, measure_ne_top m _⟩)
                (measure_union_le _ _)
          _ = (m (U \ U_N N)).toReal + (m (symmDiff (U_N N) (⋃ n ∈ Finset.range N, c n))).toReal :=
              ENNReal.toReal_add (measure_ne_top m _) (measure_ne_top m _)
          _ < δ / 2 + δ / 2 := add_lt_add hN_diff h_symm1_meas
          _ = δ := add_halves δ
  intro s hμs
  let t := toMeasurable μ s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable μ s
  have hμt : μ t = 0 := by rwa [measure_toMeasurable]
  suffices h_zero : (ν t).toReal = 0 by
    have hνt : ν t = 0 := (ENNReal.toReal_eq_zero_iff (ν t)).mp h_zero |>.resolve_right (measure_ne_top ν t)
    exact measure_mono_null (subset_toMeasurable μ s) hνt
  refine le_antisymm ?_ ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  let δ : ℝ := min (ε / 4) ((ε / (2 * (C + 1))) ^ 2 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨c, hc, hmc⟩ := h_approx t ht_meas δ hδ
  have hm_eq : ∀ t : Set Ω, (μ t).toReal ≤ 2 * (m t).toReal ∧ (ν t).toReal ≤ 2 * (m t).toReal := by
    intro t
    have hm_t : (m t).toReal = (1 / 2 : ℝ) * ((μ t).toReal + (ν t).toReal) := by
      simp only [m, smul_apply, add_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_add (measure_ne_top μ t) (measure_ne_top ν t)]
      norm_num
    constructor <;> linarith [ENNReal.toReal_nonneg (a := μ t), ENNReal.toReal_nonneg (a := ν t)]
  have hμ_symm : (μ (symmDiff t c)).toReal < 2 * δ := by linarith [(hm_eq (symmDiff t c)).1]
  have hν_symm : (ν (symmDiff t c)).toReal < 2 * δ := by linarith [(hm_eq (symmDiff t c)).2]
  have hμc : (μ c).toReal < 2 * δ := by
    have h_sub : c ⊆ t ∪ symmDiff t c := fun x hxc => by
      by_cases hxt : x ∈ t
      · exact Or.inl hxt
      · exact Or.inr (Or.inr ⟨hxc, hxt⟩)
    calc (μ c).toReal
      _ ≤ (μ t + μ (symmDiff t c)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
            ((measure_mono h_sub).trans (measure_union_le _ _))
      _ = (μ t).toReal + (μ (symmDiff t c)).toReal :=
          ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)
      _ = (μ (symmDiff t c)).toReal := by simp [hμt]
      _ < 2 * δ := hμ_symm
  have hνc : (ν c).toReal ≤ C * Real.sqrt (2 * δ) :=
    (h_bound c hc).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hμc.le) hC)
  have hνs_le : (ν t).toReal ≤ (ν c).toReal + (ν (symmDiff t c)).toReal := by
    have h_sub : t ⊆ c ∪ symmDiff t c := fun x hxt => by
      by_cases hxc : x ∈ c
      · exact Or.inl hxc
      · exact Or.inr (Or.inl ⟨hxt, hxc⟩)
    calc (ν t).toReal
      _ ≤ (ν c + ν (symmDiff t c)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ν _⟩)
            ((measure_mono h_sub).trans (measure_union_le _ _))
      _ = (ν c).toReal + (ν (symmDiff t c)).toReal :=
          ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)
  have h_sqrt_le : C * Real.sqrt (2 * δ) ≤ ε / 2 := by
    have h1 : 2 * δ ≤ (ε / (2 * (C + 1))) ^ 2 := by
      have : δ ≤ (ε / (2 * (C + 1))) ^ 2 / 2 := min_le_right _ _
      linarith
    have h2 : Real.sqrt (2 * δ) ≤ ε / (2 * (C + 1)) := by
      calc Real.sqrt (2 * δ)
        _ ≤ Real.sqrt ((ε / (2 * (C + 1))) ^ 2) := Real.sqrt_le_sqrt h1
        _ = ε / (2 * (C + 1)) := Real.sqrt_sq (by positivity)
    calc C * Real.sqrt (2 * δ)
      _ ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left h2 hC
      _ ≤ (C + 1) * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : C + 1 ≠ 0)]
  have h_2δ_le : 2 * δ ≤ ε / 2 := by
    have : δ ≤ ε / 4 := min_le_left _ _
    linarith
  linarith

private lemma cameronMartin_ac_of_summable (h : ℕ → ℝ) (hh : Summable (fun n => (h n) ^ 2)) :
    let γ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
    γ.map (· + h) ≪ γ := by
  intro γ
  let C : ℝ := Real.sqrt (Real.exp (∑' n : ℕ, (h n) ^ 2))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ac_of_cylinder_bound (𝒜 := measurableCylinders (fun _ : ℕ => ℝ))
    generateFrom_measurableCylinders.symm
    (by rw [mem_measurableCylinders]; exact ⟨∅, ∅, MeasurableSet.empty, by simp⟩)
    (fun _ hc => by
      rw [mem_measurableCylinders] at hc ⊢
      obtain ⟨I, S, hS, rfl⟩ := hc
      exact ⟨I, Sᶜ, hS.compl, by ext x; simp [cylinder]⟩)
    (fun _ hc₁ _ hc₂ => by
      rw [mem_measurableCylinders] at hc₁ hc₂ ⊢
      obtain ⟨I₁, S₁, hS₁, rfl⟩ := hc₁
      obtain ⟨I₂, S₂, hS₂, rfl⟩ := hc₂
      exact ⟨I₁ ∪ I₂, (Finset.restrict₂ (π := fun _ : ℕ => ℝ) Finset.subset_union_left ⁻¹' S₁) ∩
          (Finset.restrict₂ (π := fun _ : ℕ => ℝ) Finset.subset_union_right ⁻¹' S₂),
        ((hS₁.preimage (Finset.measurable_restrict₂ (X := fun _ : ℕ => ℝ) Finset.subset_union_left)).inter
          (hS₂.preimage (Finset.measurable_restrict₂ (X := fun _ : ℕ => ℝ) Finset.subset_union_right))),
        by ext x; simp [cylinder]; rfl⟩)
    hC ?_
  intro s hs
  rw [mem_measurableCylinders] at hs
  obtain ⟨I, S, hS, rfl⟩ := hs
  let γ_I : Measure (∀ _ : I, ℝ) := Measure.pi (fun _ : I => gaussianReal 0 1)
  have hγ_I : γ.map I.restrict = γ_I :=
    Measure.infinitePi_map_restrict (μ := fun _ : ℕ => gaussianReal 0 1) (I := I)
  have h_map_I : (γ.map (· + h)).map I.restrict = γ_I.map (· + I.restrict h) := by
    rw [Measure.map_map (Finset.measurable_restrict (X := fun _ : ℕ => ℝ) I) (measurable_add_const h)]
    have h_comp : (I.restrict : (ℕ → ℝ) → ∀ _ : I, ℝ) ∘ (· + h) = (· + I.restrict h) ∘ I.restrict := by
      ext x i; rfl
    rw [h_comp, ← Measure.map_map (measurable_add_const (I.restrict h))
      (Finset.measurable_restrict (X := fun _ : ℕ => ℝ) I), hγ_I]
  have h_wd_I : γ_I.map (· + I.restrict h) =
      γ_I.withDensity (fun y => ENNReal.ofReal (∏ i : I, Real.exp (h i * y i - (h i) ^ 2 / 2))) := by
    have h_map_pi : γ_I.map (· + I.restrict h) =
        Measure.pi (fun i : I => (gaussianReal 0 1).map (· + h i)) := by
      have h_eq : (fun y : ∀ _ : I, ℝ => y + I.restrict h) = fun y i => y i + h i.1 := rfl
      rw [h_eq]
      dsimp only [γ_I]
      exact Measure.pi_map_pi (μ := fun _ : I => gaussianReal 0 1)
        (fun i => (measurable_add_const (h i.1)).aemeasurable)
    rw [h_map_pi]
    simp_rw [cameronMartin_one]
    have h_int_one : ∀ i : I, ∫ y : ℝ, Real.exp (h i.1 * y - (h i.1) ^ 2 / 2) ∂(gaussianReal 0 1) = 1 := by
      intro i
      have h_eq : (fun y : ℝ => Real.exp (h i.1 * y - (h i.1) ^ 2 / 2)) =
          fun y => Real.exp (-(h i.1) ^ 2 / 2) * Real.exp (h i.1 * y) := by
        ext y; rw [← Real.exp_add]; congr 1; ring
      rw [h_eq, integral_const_mul, integral_exp_mul_gaussianReal, ← Real.exp_add,
        show -(h i.1) ^ 2 / 2 + (h i.1) ^ 2 / 2 = 0 by ring, Real.exp_zero]
    have h_int : ∀ i : I, Integrable (fun y : ℝ => Real.exp (h i.1 * y - (h i.1) ^ 2 / 2)) (gaussianReal 0 1) := by
      intro i
      have h_eq : (fun y : ℝ => Real.exp (h i.1 * y - (h i.1) ^ 2 / 2)) =
          fun y => Real.exp (-(h i.1) ^ 2 / 2) * Real.exp (h i.1 * y) := by
        ext y; rw [← Real.exp_add]; congr 1; ring
      rw [h_eq]
      refine Integrable.const_mul ?_ _
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
      rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have h_eq2 : (fun y : ℝ => (ENNReal.ofReal (gaussianPDFReal 0 1 y)).toReal • Real.exp (h i.1 * y)) =
          fun y => Real.exp ((h i.1) ^ 2 / 2) * gaussianPDFReal (h i.1) 1 y := by
        ext y
        rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
        simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
        have h_exp : Real.exp (-y ^ 2 / 2) * Real.exp (h i.1 * y) =
            Real.exp ((h i.1) ^ 2 / 2) * Real.exp (-(y - h i.1) ^ 2 / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * Real.exp (h i.1 * y)
          _ = (√(2 * Real.pi))⁻¹ * (Real.exp (-y ^ 2 / 2) * Real.exp (h i.1 * y)) := mul_assoc _ _ _
          _ = (√(2 * Real.pi))⁻¹ * (Real.exp ((h i.1) ^ 2 / 2) * Real.exp (-(y - h i.1) ^ 2 / 2)) := by
              rw [h_exp]
          _ = Real.exp ((h i.1) ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(y - h i.1) ^ 2 / 2)) := by
              ring
      rw [h_eq2]
      exact (integrable_gaussianPDFReal (h i.1) 1).const_mul _
    refine pi_withDensity_ofReal (ι := I) (fun _ : I => gaussianReal 0 1)
      (fun i y => Real.exp (h i.1 * y - (h i.1) ^ 2 / 2))
      (fun _ _ => Real.exp_nonneg _)
      (fun i => Real.measurable_exp.comp (by fun_prop))
      h_int h_int_one
  have h_cyl_eq : (γ.map (· + h)) (cylinder I S) =
      ∫⁻ x in cylinder I S, ENNReal.ofReal (∏ i ∈ I, Real.exp (h i * x i - (h i) ^ 2 / 2)) ∂γ := by
    rw [cylinder, ← Measure.map_apply (Finset.measurable_restrict (X := fun _ : ℕ => ℝ) I) hS,
      h_map_I, h_wd_I, withDensity_apply _ hS, ← hγ_I, setLIntegral_map hS]
    · congr 1
      ext x
      congr 1
      exact Finset.prod_coe_sort I (fun i => Real.exp (h i * x i - (h i) ^ 2 / 2))
    · exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod Finset.univ fun i _ =>
        Real.measurable_exp.comp (by fun_prop))
    · exact Finset.measurable_restrict (X := fun _ : ℕ => ℝ) I
  let D : (ℕ → ℝ) → ℝ := fun x => ∏ i ∈ I, Real.exp (h i * x i - (h i) ^ 2 / 2)
  have hD_nonneg : ∀ x, 0 ≤ D x := fun x => Finset.prod_nonneg fun i _ => Real.exp_nonneg _
  have hD_meas : Measurable D := Finset.measurable_prod I fun i _ =>
    Real.measurable_exp.comp (by fun_prop)
  have h_cyl_meas : MeasurableSet (cylinder (α := fun _ : ℕ => ℝ) I S) := by
    rw [cylinder]
    exact hS.preimage (Finset.measurable_restrict (X := fun _ : ℕ => ℝ) I)
  have hD2_int : Integrable (fun x => (D x) ^ 2) γ := integrable_sq_cylinder I h
  have hD_int : Integrable D γ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hD2_int) hD_meas.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hD_nonneg x)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (D x - 1)]
  have h_real_eq : ((γ.map (· + h)) (cylinder I S)).toReal = ∫ x in cylinder I S, D x ∂γ := by
    rw [h_cyl_eq, ← ofReal_integral_eq_lintegral_ofReal (hD_int.integrableOn)
      (ae_of_all _ fun x => hD_nonneg x), ENNReal.toReal_ofReal]
    exact setIntegral_nonneg h_cyl_meas fun x _ => hD_nonneg x
  rw [h_real_eq]
  have h_cs : (∫ x in cylinder I S, D x ∂γ) ^ 2 ≤
      (γ (cylinder I S)).toReal * ∫ x, (D x) ^ 2 ∂γ := by
    by_cases hγ0 : (γ (cylinder I S)).toReal = 0
    · have h_null : γ (cylinder I S) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hγ0 |>.resolve_right (measure_ne_top γ _)
      rw [Measure.restrict_eq_zero.mpr h_null]
      simp [mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    have hγ_pos : 0 < (γ (cylinder I S)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hγ0)
    let t : ℝ := (∫ x in cylinder I S, D x ∂γ) / (γ (cylinder I S)).toReal
    have h_nonneg : 0 ≤ ∫ x in cylinder I S, (D x - t) ^ 2 ∂γ :=
      setIntegral_nonneg h_cyl_meas fun x _ => sq_nonneg _
    have h_eq : (fun x => (D x - t) ^ 2) = fun x => (D x) ^ 2 - 2 * t * D x + t ^ 2 := by
      ext x; ring
    have h_int_D2_s : IntegrableOn (fun x => (D x) ^ 2) (cylinder I S) γ := hD2_int.integrableOn
    have h_int_sub : IntegrableOn (fun x => (D x) ^ 2 - 2 * t * D x) (cylinder I S) γ :=
      h_int_D2_s.sub (hD_int.integrableOn.const_mul (2 * t))
    rw [h_eq, integral_add h_int_sub (integrableOn_const (hs := measure_ne_top γ _)),
      integral_sub h_int_D2_s (hD_int.integrableOn.const_mul (2 * t)),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def] at h_nonneg
    have h_le_all : ∫ x in cylinder I S, (D x) ^ 2 ∂γ ≤ ∫ x, (D x) ^ 2 ∂γ :=
      setIntegral_le_integral hD2_int (ae_of_all _ fun x => sq_nonneg _)
    have h_alg : 2 * t * (∫ x in cylinder I S, D x ∂γ) - (γ (cylinder I S)).toReal * t ^ 2 =
        (∫ x in cylinder I S, D x ∂γ) ^ 2 / (γ (cylinder I S)).toReal := by
      dsimp [t]; field_simp [hγ_pos.ne']; ring
    have h_div : (∫ x in cylinder I S, D x ∂γ) ^ 2 / (γ (cylinder I S)).toReal ≤
        ∫ x, (D x) ^ 2 ∂γ := by linarith
    exact ((div_le_iff₀ hγ_pos).mp h_div).trans_eq (mul_comm _ _)
  have h_l2_le : ∫ x, (D x) ^ 2 ∂γ ≤ C ^ 2 := by
    rw [l2_bound_cylinder h]
    dsimp [C]
    rw [Real.sq_sqrt (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (hh.sum_le_tsum I fun n _ => sq_nonneg (h n))
  have h_sq_le : (∫ x in cylinder I S, D x ∂γ) ^ 2 ≤ (C * Real.sqrt (γ (cylinder I S)).toReal) ^ 2 := by
    calc (∫ x in cylinder I S, D x ∂γ) ^ 2
      _ ≤ (γ (cylinder I S)).toReal * ∫ x, (D x) ^ 2 ∂γ := h_cs
      _ ≤ (γ (cylinder I S)).toReal * C ^ 2 :=
          mul_le_mul_of_nonneg_left h_l2_le ENNReal.toReal_nonneg
      _ = C ^ 2 * (Real.sqrt (γ (cylinder I S)).toReal) ^ 2 := by
          rw [Real.sq_sqrt ENNReal.toReal_nonneg, mul_comm]
      _ = (C * Real.sqrt (γ (cylinder I S)).toReal) ^ 2 := by ring
  exact le_of_sq_le_sq h_sq_le (mul_nonneg hC (Real.sqrt_nonneg _))

/-- **Cameron-Martin equivalence**: on the infinite product standard Gaussian space
`(ℕ → ℝ, Measure.infinitePi (fun _ => gaussianReal 0 1))`, if `Summable (fun n => (h n) ^ 2)`,
then `γ.map (· + h)` and `γ` are mutually absolutely continuous (`γ.map (· + h) ≪ γ` and
`γ ≪ γ.map (· + h)`). -/
theorem cameronMartin_equiv_of_summable (h : ℕ → ℝ) (hh : Summable (fun n => (h n) ^ 2)) :
    let γ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
    γ.map (· + h) ≪ γ ∧ γ ≪ γ.map (· + h) := by
  intro γ
  refine ⟨cameronMartin_ac_of_summable h hh, ?_⟩
  have hh_neg : Summable (fun n => (-h n) ^ 2) := by simpa using hh
  have h_neg := cameronMartin_ac_of_summable (-h) hh_neg
  have h_push := h_neg.map (measurable_add_const h)
  rw [Measure.map_map (measurable_add_const h) (measurable_add_const (-h))] at h_push
  have h_id : (fun x : ℕ → ℝ => x + h) ∘ (fun x : ℕ → ℝ => x + -h) = id := by
    ext x n; simp
  simpa [h_id] using h_push

/-- **Cameron-Martin singularity**: on the infinite product standard Gaussian space
`(ℕ → ℝ, Measure.infinitePi (fun _ => gaussianReal 0 1))`, if `¬ Summable (fun n => (h n) ^ 2)`,
then `γ.map (· + h)` and `γ` are mutually singular (`Measure.MutuallySingular (γ.map (· + h)) γ`). -/
theorem cameronMartin_mutuallySingular_of_not_summable (h : ℕ → ℝ)
    (hh : ¬ Summable (fun n => (h n) ^ 2)) :
    let γ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
    Measure.MutuallySingular (γ.map (· + h)) γ := by
  intro γ
  let a : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N, (h n) ^ 2
  have ha_unbdd : ∀ B : ℝ, ∃ N : ℕ, B ≤ a N := by
    intro B
    by_contra h_bdd
    push Not at h_bdd
    exact hh (summable_of_sum_range_le (fun n => sq_nonneg (h n)) fun N => (h_bdd N).le)
  have h_subseq : ∀ k : ℕ, ∃ N : ℕ, 4 * (2 : ℝ) ^ k ≤ a N := fun k => ha_unbdd _
  choose N_seq hN_seq using h_subseq
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun k x => (∑ n ∈ Finset.range (N_seq k), h n * x n) / a (N_seq k)
  have hZ_meas : ∀ k, Measurable (Z k) := fun k =>
    (Finset.measurable_sum _ fun n _ => measurable_const.mul (measurable_pi_apply n)).div_const _
  have hZ_law : ∀ k, γ.map (Z k) = gaussianReal 0 (Real.toNNReal (1 / a (N_seq k))) := by
    intro k
    have ha_pos : 0 < a (N_seq k) := by
      have : (4 : ℝ) * (2 : ℝ) ^ k > 0 := by positivity
      linarith [hN_seq k]
    let c : ℕ → ℝ := fun n => h n / a (N_seq k)
    have hZ_eq : Z k = fun x : ℕ → ℝ => ∑ n ∈ Finset.range (N_seq k), c n * x n := by
      ext x
      dsimp [Z, c]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hZ_eq]
    refine Measure.ext_of_charFun ?_
    have h_indep_all : iIndepFun (fun n (x : ℕ → ℝ) => c n * x n) γ :=
      iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1)
        (X := fun n y => c n * y) (fun n => by fun_prop)
    have h_cf := (h_indep_all.restrict (Finset.range (N_seq k))).charFun_map_fun_finsetSum_eq_prod
      (fun n _ => (measurable_const.mul (measurable_pi_apply n)).aemeasurable)
    have h_law_n : ∀ n : ℕ, γ.map (fun x : ℕ → ℝ => c n * x n) =
        gaussianReal 0 (Real.toNNReal ((c n) ^ 2)) := by
      intro n
      have h_eval : γ.map (fun x : ℕ → ℝ => x n) = gaussianReal 0 1 := Measure.infinitePi_map_eval _ n
      have h_comp : (fun x : ℕ → ℝ => c n * x n) = (c n * ·) ∘ (fun x : ℕ → ℝ => x n) := rfl
      rw [h_comp, ← Measure.map_map (measurable_const_mul (c n)) (measurable_pi_apply n),
        h_eval, gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      ext
      simp [Real.coe_toNNReal _ (sq_nonneg _)]
    ext t
    have h_cf_t : charFun (Measure.map (fun x => ∑ n ∈ Finset.range (N_seq k), c n * x n) γ) t =
        ∏ n ∈ Finset.range (N_seq k), charFun (Measure.map (fun x => c n * x n) γ) t := by
      have h1 := congrFun h_cf t
      simp only [Finset.prod_apply] at h1
      convert h1 using 1
    rw [h_cf_t]
    simp only [h_law_n, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    rw [← Complex.exp_sum]
    congr 1
    have h_sq_sum : ∑ n ∈ Finset.range (N_seq k), (c n) ^ 2 = 1 / a (N_seq k) := by
      dsimp [c, a]
      simp_rw [div_pow, ← Finset.sum_div]
      have h_ne : (∑ n ∈ Finset.range (N_seq k), h n ^ 2) ≠ 0 := ha_pos.ne'
      field_simp [h_ne]
    have h_coe : ∀ r : ℝ, 0 ≤ r → ((Real.toNNReal r : ℝ) : ℂ) = (r : ℂ) := fun r hr => by
      rw [Real.coe_toNNReal r hr]
    have h_sum_coe : (∑ n ∈ Finset.range (N_seq k), ((Real.toNNReal ((c n) ^ 2) : ℝ) : ℂ)) =
        ((Real.toNNReal (1 / a (N_seq k)) : ℝ) : ℂ) := by
      simp_rw [h_coe _ (sq_nonneg _), h_coe _ (div_nonneg zero_le_one ha_pos.le)]
      exact_mod_cast h_sq_sum
    calc ∑ x ∈ Finset.range (N_seq k), -(↑(c x ^ 2).toNNReal * ↑t ^ 2 / 2 : ℂ)
      _ = -(∑ x ∈ Finset.range (N_seq k), (↑(c x ^ 2).toNNReal : ℂ)) * ↑t ^ 2 / 2 := by
          have h_term : ∀ x, -(↑(c x ^ 2).toNNReal * ↑t ^ 2 / 2 : ℂ) =
              -(↑(c x ^ 2).toNNReal : ℂ) * (↑t ^ 2 / 2 : ℂ) := fun x => by ring
          simp_rw [h_term, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
          ring
      _ = -(↑(1 / a (N_seq k)).toNNReal : ℂ) * ↑t ^ 2 / 2 := by rw [h_sum_coe]
      _ = -(↑(1 / a (N_seq k)).toNNReal * ↑t ^ 2 / 2 : ℂ) := by ring
  have h_cheb : ∀ k, γ { x : ℕ → ℝ | 1 / 2 ≤ |Z k x| } ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k
    have ha_pos : 0 < a (N_seq k) := by
      have : (4 : ℝ) * (2 : ℝ) ^ k > 0 := by positivity
      linarith [hN_seq k]
    have h_law := hZ_law k
    have h_eq_set : { x : ℕ → ℝ | 1 / 2 ≤ |Z k x| } = Z k ⁻¹' { y : ℝ | 1 / 2 ≤ ‖y‖ } := by
      ext x; simp [Real.norm_eq_abs]
    rw [h_eq_set, ← Measure.map_apply (hZ_meas k)
      (measurableSet_le measurable_const measurable_norm), h_law]
    have h_var : Var[id; gaussianReal 0 (Real.toNNReal (1 / a (N_seq k)))] = 1 / a (N_seq k) := by
      rw [variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]
    have h_cheb_g := meas_ge_le_variance_div_sq (μ := gaussianReal 0 (Real.toNNReal (1 / a (N_seq k))))
      (X := id) (memLp_id_gaussianReal 2) (by norm_num : (0 : ℝ) < 1 / 2)
    simp only [id_eq, integral_id_gaussianReal, sub_zero, ← Real.norm_eq_abs, h_var] at h_cheb_g
    refine h_cheb_g.trans (ENNReal.ofReal_le_ofReal ?_)
    have h_4 : (1 / a (N_seq k)) / (1 / 2 : ℝ) ^ 2 = 4 / a (N_seq k) := by ring
    rw [h_4, div_le_iff₀ ha_pos]
    have h1 : 4 * (2 : ℝ) ^ k ≤ a (N_seq k) := hN_seq k
    have h2 : (1 / 2 : ℝ) ^ k * a (N_seq k) ≥ (1 / 2 : ℝ) ^ k * (4 * (2 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (1 / 2 : ℝ) ^ k * (4 * (2 : ℝ) ^ k) = 4 := by
      rw [mul_comm ((1 / 2 : ℝ) ^ k), mul_assoc, ← mul_pow]; norm_num
    linarith
  have h_sum_ne_top : ∑' k : ℕ, γ { x : ℕ → ℝ | 1 / 2 ≤ |Z k x| } ≠ ⊤ := by
    have h_sum_half : ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) =
        ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ k) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
    exact ne_of_lt (lt_of_le_of_lt (tsum_le_tsum h_cheb) (by rw [h_sum_half]; exact ENNReal.ofReal_lt_top))
  let S₀ : Set (ℕ → ℝ) := { x : ℕ → ℝ | ∀ᶠ k in atTop, |Z k x| < 1 / 2 }
  let S₁ : Set (ℕ → ℝ) := { x : ℕ → ℝ | ∀ᶠ k in atTop, |Z k x - 1| < 1 / 2 }
  have hS₀_meas : MeasurableSet S₀ := by
    have : S₀ = ⋃ N : ℕ, ⋂ k ≥ N, { x : ℕ → ℝ | |Z k x| < 1 / 2 } := by
      ext x; simp [S₀, eventually_atTop]
    rw [this]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_norm.comp (hZ_meas k)) measurable_const
  have hS₁_meas : MeasurableSet S₁ := by
    have : S₁ = ⋃ N : ℕ, ⋂ k ≥ N, { x : ℕ → ℝ | |Z k x - 1| < 1 / 2 } := by
      ext x; simp [S₁, eventually_atTop]
    rw [this]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_norm.comp ((hZ_meas k).sub measurable_const)) measurable_const
  have hS₀_full : γ S₀ᶜ = 0 := by
    have h_compl : S₀ᶜ = Filter.limsup (fun k => { x : ℕ → ℝ | 1 / 2 ≤ |Z k x| }) atTop := by
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, S₀, Filter.eventually_atTop, not_forall, not_exists,
        not_lt, Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop, exists_prop]
    rw [h_compl]
    exact measure_limsup_atTop_eq_zero h_sum_ne_top
  have hS₁_full : (γ.map (· + h)) S₁ᶜ = 0 := by
    rw [Measure.map_apply (measurable_add_const h) hS₁_meas.compl]
    have h_pre : (· + h) ⁻¹' S₁ᶜ = S₀ᶜ := by
      ext x
      have hZ_shift : ∀ k, Z k (x + h) - 1 = Z k x := by
        intro k
        have ha_pos : 0 < a (N_seq k) := by
          have : (4 : ℝ) * (2 : ℝ) ^ k > 0 := by positivity
          linarith [hN_seq k]
        dsimp [Z, a]
        have h_add : ∑ n ∈ Finset.range (N_seq k), h n * (x n + h n) =
            (∑ n ∈ Finset.range (N_seq k), h n * x n) + ∑ n ∈ Finset.range (N_seq k), (h n) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_
          ring
        rw [h_add, add_div, div_self ha_pos.ne']
        ring
      simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, S₁, S₀, hZ_shift]
    rw [h_pre]
    exact hS₀_full
  have h_disj : Disjoint S₁ S₀ := by
    rw [Set.disjoint_left]
    intro x hx1 hx0
    obtain ⟨k, hk1, hk0⟩ := (hx1.and hx0).exists
    have h_tri : (1 : ℝ) ≤ |Z k x| + |Z k x - 1| := by
      calc (1 : ℝ) = |Z k x - (Z k x - 1)| := by norm_num
        _ ≤ |Z k x| + |Z k x - 1| := abs_sub _ _
    linarith
  exact ⟨S₁ᶜ, hS₁_meas.compl, hS₁_full,
    by simpa using measure_mono_null h_disj.subset_compl_right hS₀_full⟩

/-- **Cameron-Martin dichotomy**: for the infinite product standard Gaussian measure `γ` on
`ℕ → ℝ` and any shift `h : ℕ → ℝ`, `γ.map (· + h)` is mutually absolutely continuous with `γ`
if `Summable (fun n => (h n) ^ 2)`, and mutually singular with `γ` otherwise. -/
theorem cameronMartin_dichotomy (h : ℕ → ℝ) :
    let γ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
    (Summable (fun n => (h n) ^ 2) → γ.map (· + h) ≪ γ ∧ γ ≪ γ.map (· + h)) ∧
      (¬ Summable (fun n => (h n) ^ 2) → Measure.MutuallySingular (γ.map (· + h)) γ) :=
  ⟨cameronMartin_equiv_of_summable h, cameronMartin_mutuallySingular_of_not_summable h⟩

end InfiniteDimensional

end CameronMartin
