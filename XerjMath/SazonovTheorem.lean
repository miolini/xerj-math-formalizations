module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import XerjMath.MinlosTheorem

/-!
# Sazonov's Theorem

Formalization of Sazonov's theorem for probability measures on the separable Hilbert space
`ℓ² = lp (fun _ : ℕ => ℝ) 2`:

1. **Gaussian-Fubini identity** (`gaussian_pi_charFun_eq`): for independent centered Gaussians
   `ξ_k ~ N(0, v)` on `Fin n → ℝ`,
   `∫ ξ, exp (I * ∑ k, ξ_k y_k) dγ_n(ξ) = exp (-v * (∑ k, y_k^2) / 2)`.
2. **Sazonov finite-dimensional tail bound** (`sazonov_fin_tail_bound`): if the characteristic
   function `φ_n` of a probability measure `P_n` on `Fin n → ℝ` satisfies
   `1 - Re (φ_n ξ) ≤ ε` whenever `∑ k, w_k ξ_k^2 < δ`, then for every `R > 0`,
   `P_n {y | R^2 < ∑ k, y_k^2} ≤ ENNReal.ofReal (3 * (ε + 2 * (∑ k, w_k) / (δ * R^2)))`.
3. **Sazonov existence & `ℓ²`-concentration** (`sazonov_measure_of_continuous`): a projective
   family of finite-dimensional probability measures whose characteristic functional is continuous
   at `0` in a trace-class seminorm `∑' k, w_k ξ_k^2` extends to a tight countably additive
   Borel probability measure `μ` on `ℕ → ℝ` concentrated on `ℓ²` (`μ {y | Summable (y ·)^2} = 1`).
4. **Converse** (`sazonov_continuous_of_tight`): the characteristic functional of any tight Borel
   probability measure on `ℓ²` is continuous at `0` in a trace-class Sazonov seminorm
   `∑' k, w_k x_k^2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace

namespace SazonovTheorem

section GaussianFubini

/-- Variance bound `∫ t : ℝ, t^2 ∂(gaussianReal 0 v) = v`. -/
lemma integral_sq_gaussianReal (v : ℝ≥0) :
    ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa using h

/-- **Gaussian-Fubini identity** on `Fin n → ℝ`:
for `γ_n = Measure.pi (fun _ : Fin n => gaussianReal 0 v)`,
`∫ ξ, exp (I * ∑ k, ξ_k y_k) dγ_n(ξ) = exp (-v * (∑ k, y_k^2) / 2)`. -/
theorem gaussian_pi_charFun_eq (n : ℕ) (v : ℝ≥0) (y : Fin n → ℝ) :
    ∫ ξ : Fin n → ℝ, Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (y k : ℂ))
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 v) =
      Complex.exp (-(v : ℂ) * (∑ k : Fin n, (y k : ℂ) ^ 2) / 2) := by
  have hind : (fun ξ : Fin n → ℝ => Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (y k : ℂ))) =
      fun ξ => ∏ k : Fin n, Complex.exp ((ξ k : ℂ) * (y k : ℂ) * Complex.I) := by
    ext ξ
    rw [← Complex.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hind]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin n => gaussianReal 0 v)
    (fun k (t : ℝ) => Complex.exp ((t : ℂ) * (y k : ℂ) * Complex.I))]
  have hfac : ∀ k : Fin n, (∫ t : ℝ, Complex.exp ((t : ℂ) * (y k : ℂ) * Complex.I) ∂(gaussianReal 0 v)) =
      Complex.exp (-(v : ℂ) * (y k : ℂ) ^ 2 / 2) := by
    intro k
    have h := charFun_gaussianReal (μ := 0) (v := v) (y k)
    rw [charFun_apply_real] at h
    simpa [mul_comm, mul_assoc, mul_left_comm, neg_div] using h
  simp_rw [hfac, ← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]

end GaussianFubini

section TailBound

/-- Elementary bound `1 - exp (-1 / 2) ≥ 1 / 3`. -/
lemma one_sub_exp_neg_half_ge : (1 / 3 : ℝ) ≤ 1 - Real.exp (-(1 / 2 : ℝ)) := by
  have hexp : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hinv : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    rw [Real.exp_neg]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) hexp
    linarith
  linarith

/-- **Sazonov finite-dimensional tail bound**:
if `P_n` is a probability measure on `Fin n → ℝ` whose characteristic function
`φ_n ξ = ∫ y, exp (I * ∑ k, ξ_k y_k) dP_n(y)` satisfies `1 - (φ_n ξ).re ≤ ε` whenever
`∑ k, w k * (ξ k)^2 < δ`, then for every `R > 0`,
`P_n {y | R^2 < ∑ k, (y k)^2} ≤ ENNReal.ofReal (3 * (ε + 2 * (∑ k, w k) / (δ * R^2)))`. -/
theorem sazonov_fin_tail_bound {n : ℕ} (P_n : Measure (Fin n → ℝ)) [IsProbabilityMeasure P_n]
    (w : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k)
    {ε δ R : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hR : 0 < R)
    (hcont : ∀ ξ : Fin n → ℝ, (∑ k : Fin n, w k * (ξ k) ^ 2) < δ →
      1 - (∫ y : Fin n → ℝ, Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (y k : ℂ)) ∂P_n).re ≤ ε) :
    P_n {y : Fin n → ℝ | R ^ 2 < ∑ k : Fin n, (y k) ^ 2} ≤
      ENNReal.ofReal (3 * (ε + 2 * (∑ k : Fin n, w k) / (δ * R ^ 2))) := by
  let v : ℝ≥0 := ⟨1 / R ^ 2, by positivity⟩
  let γ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 v
  have : IsProbabilityMeasure γ := inferInstance
  let f : (Fin n → ℝ) → (Fin n → ℝ) → ℂ := fun ξ y =>
    Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (y k : ℂ))
  have hf_int : Integrable (Function.uncurry f) (γ.prod P_n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p => ?_)
    dsimp [Function.uncurry, f]
    have hre : (Complex.I * ∑ k : Fin n, (p.1 k : ℂ) * (p.2 k : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hfubini : (∫ ξ : Fin n → ℝ, (∫ y : Fin n → ℝ, f ξ y ∂P_n) ∂γ) =
      ∫ y : Fin n → ℝ, (∫ ξ : Fin n → ℝ, f ξ y ∂γ) ∂P_n :=
    integral_integral_swap hf_int
  have hrhs : (∫ y : Fin n → ℝ, (∫ ξ : Fin n → ℝ, f ξ y ∂γ) ∂P_n).re =
      ∫ y : Fin n → ℝ, Real.exp (-(∑ k : Fin n, (y k) ^ 2) / (2 * R ^ 2)) ∂P_n := by
    have h1 : ∀ y : Fin n → ℝ, (∫ ξ : Fin n → ℝ, f ξ y ∂γ) =
        ((Real.exp (-(∑ k : Fin n, (y k) ^ 2) / (2 * R ^ 2)) : ℝ) : ℂ) := by
      intro y
      have hg := gaussian_pi_charFun_eq n v y
      dsimp [f, γ]
      have hv : (v : ℝ) = 1 / R ^ 2 := rfl
      rw [hg, Complex.ofReal_exp]
      congr 1
      rw [hv]
      push_cast
      ring
    simp_rw [h1]
    have hre_int : Integrable (fun y : Fin n → ℝ =>
        ((Real.exp (-(∑ k : Fin n, (y k) ^ 2) / (2 * R ^ 2)) : ℝ) : ℂ)) P_n := by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by continuity)) 1
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by
        rw [neg_div, neg_nonpos]
        exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hre_int]
    rfl
  have hlhs_int : Integrable (fun ξ : Fin n → ℝ => ∫ y : Fin n → ℝ, f ξ y ∂P_n) γ :=
    hf_int.integral_prod_left
  have hlhs_re : 1 - (∫ ξ : Fin n → ℝ, (∫ y : Fin n → ℝ, f ξ y ∂P_n) ∂γ).re =
      ∫ ξ : Fin n → ℝ, (1 - (∫ y : Fin n → ℝ, f ξ y ∂P_n).re) ∂γ := by
    have hre_int : Integrable (fun ξ : Fin n → ℝ => (∫ y : Fin n → ℝ, f ξ y ∂P_n).re) γ :=
      Complex.reCLM.integrable_comp hlhs_int
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hlhs_int]
    simp only [Complex.reCLM_apply]
    rw [integral_sub (integrable_const 1) hre_int]
    simp
  -- Lower bound on `1 - ∫ exp(-‖y‖^2 / (2 R^2)) dP_n`
  have hlower : (1 / 3 : ℝ) * (P_n {y : Fin n → ℝ | R ^ 2 < ∑ k : Fin n, (y k) ^ 2}).toReal ≤
      1 - ∫ y : Fin n → ℝ, Real.exp (-(∑ k : Fin n, (y k) ^ 2) / (2 * R ^ 2)) ∂P_n := by
    let S : Set (Fin n → ℝ) := {y : Fin n → ℝ | R ^ 2 < ∑ k : Fin n, (y k) ^ 2}
    have hSm : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
    let g : (Fin n → ℝ) → ℝ := fun y => 1 - Real.exp (-(∑ k : Fin n, (y k) ^ 2) / (2 * R ^ 2))
    have hg_nn : ∀ y, 0 ≤ g y := fun y => by
      dsimp [g]
      have harg : -(∑ k : Fin n, (y k) ^ 2) / (2 * R ^ 2) ≤ 0 := by
        rw [neg_div, neg_nonpos]
        exact div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
      linarith [Real.exp_le_one_iff.mpr harg]
    have hg_int : Integrable g P_n := by
      refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (hg_nn y)]
      have : 0 < Real.exp (-(∑ k : Fin n, (y k) ^ 2) / (2 * R ^ 2)) := Real.exp_pos _
      dsimp [g]; linarith
    have hg_eq : 1 - ∫ y : Fin n → ℝ, Real.exp (-(∑ k : Fin n, (y k) ^ 2) / (2 * R ^ 2)) ∂P_n =
        ∫ y : Fin n → ℝ, g y ∂P_n := by
      have hexp_int : Integrable (fun y : Fin n → ℝ => Real.exp (-(∑ k : Fin n, (y k) ^ 2) / (2 * R ^ 2))) P_n := by
        refine Integrable.of_bound (Continuous.aestronglyMeasurable (by continuity)) 1
          (Filter.Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by
          rw [neg_div, neg_nonpos]
          exact div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity))
      have h_one : (1 : ℝ) = ∫ _ : Fin n → ℝ, (1 : ℝ) ∂P_n := by simp
      conv_lhs => rw [h_one, ← integral_sub (integrable_const 1) hexp_int]
    rw [hg_eq]
    calc (1 / 3 : ℝ) * (P_n S).toReal
        = ∫ _ in S, (1 / 3 : ℝ) ∂P_n := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∫ y in S, g y ∂P_n := by
          refine setIntegral_mono_on (integrableOn_const (hs := (measure_ne_top P_n S)))
            hg_int.integrableOn hSm fun y hy => ?_
          have hgt : R ^ 2 < ∑ k : Fin n, (y k) ^ 2 := hy
          have harg : -(∑ k : Fin n, (y k) ^ 2) / (2 * R ^ 2) ≤ -(1 / 2 : ℝ) := by
            rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
            linarith
          have hexp_le := Real.exp_le_exp.mpr harg
          have h13 := one_sub_exp_neg_half_ge
          dsimp [g]
          linarith
      _ ≤ ∫ y : Fin n → ℝ, g y ∂P_n :=
          setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nn)
  -- Upper bound on `∫ (1 - Re φ_n(ξ)) dγ(ξ)`
  have hupper : (∫ ξ : Fin n → ℝ, (1 - (∫ y : Fin n → ℝ, f ξ y ∂P_n).re) ∂γ) ≤
      ε + 2 * (∑ k : Fin n, w k) / (δ * R ^ 2) := by
    let A : Set (Fin n → ℝ) := {ξ : Fin n → ℝ | δ ≤ ∑ k : Fin n, w k * (ξ k) ^ 2}
    have hAm : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
    let q : (Fin n → ℝ) → ℝ := fun ξ => 1 - (∫ y : Fin n → ℝ, f ξ y ∂P_n).re
    have hq_le2 : ∀ ξ, q ξ ≤ 2 := fun ξ => by
      have hnorm : ‖∫ y : Fin n → ℝ, f ξ y ∂P_n‖ ≤ 1 := by
        calc ‖∫ y : Fin n → ℝ, f ξ y ∂P_n‖
            ≤ ∫ y : Fin n → ℝ, ‖f ξ y‖ ∂P_n := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : Fin n → ℝ, (1 : ℝ) ∂P_n := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const 1) (Filter.Eventually.of_forall fun y => ?_)
              dsimp [f]
              have hre : (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (y k : ℂ)).re = 0 := by
                simp [Complex.mul_re, Complex.I_re, Complex.I_im, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
              rw [Complex.norm_exp, hre, Real.exp_zero]
          _ = 1 := by simp
      have hre_ge : -1 ≤ (∫ y : Fin n → ℝ, f ξ y ∂P_n).re := by
        have := (Complex.abs_re_le_norm (∫ y : Fin n → ℝ, f ξ y ∂P_n)).trans hnorm
        linarith [(abs_le.mp this).1]
      dsimp [q]; linarith
    have hq_int : Integrable q γ :=
      (integrable_const 1).sub (Complex.reCLM.integrable_comp hlhs_int)
    have heval : ∀ k : Fin n, Measure.map (fun ξ : Fin n → ℝ => ξ k) γ = gaussianReal 0 v :=
      fun k => (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 v) k).map_eq
    have hsq_int_1d : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 v) := by
      have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
      simpa using hmem.integrable_sq
    have hsq_int : ∀ k : Fin n, Integrable (fun ξ : Fin n → ℝ => (ξ k) ^ 2) γ := by
      intro k
      have hm : AEMeasurable (fun ξ : Fin n → ℝ => ξ k) γ := (measurable_pi_apply k).aemeasurable
      change Integrable ((fun t : ℝ => t ^ 2) ∘ fun ξ : Fin n → ℝ => ξ k) γ
      rw [← integrable_map_measure (Continuous.aestronglyMeasurable (by continuity)) hm, heval k]
      exact hsq_int_1d
    have hsum_int : ∀ s : Finset (Fin n),
        Integrable (fun ξ : Fin n → ℝ => ∑ k ∈ s, w k * (ξ k) ^ 2) γ := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((hsq_int a).const_mul (w a)).add ih
    have hW_int : Integrable (fun ξ : Fin n → ℝ => ∑ k : Fin n, w k * (ξ k) ^ 2) γ :=
      hsum_int Finset.univ
    have hW_eval : (∫ ξ : Fin n → ℝ, (∑ k : Fin n, w k * (ξ k) ^ 2) ∂γ) =
        (∑ k : Fin n, w k) / R ^ 2 := by
      have hterm : ∀ k : Fin n, (∫ ξ : Fin n → ℝ, w k * (ξ k) ^ 2 ∂γ) = w k / R ^ 2 := by
        intro k
        rw [integral_const_mul]
        have him := integral_map (μ := γ) (measurable_pi_apply k).aemeasurable
          (Continuous.aestronglyMeasurable (by continuity) : AEStronglyMeasurable (fun t : ℝ => t ^ 2)
            (Measure.map (fun ξ : Fin n → ℝ => ξ k) γ))
        rw [heval k, integral_sq_gaussianReal] at him
        change w k * ∫ ξ : Fin n → ℝ, (fun t : ℝ => t ^ 2) (ξ k) ∂γ = w k / R ^ 2
        have hv : (v : ℝ) = 1 / R ^ 2 := rfl
        rw [← him, hv]
        ring
      have hsum_eval : ∀ s : Finset (Fin n),
          (∫ ξ : Fin n → ℝ, (∑ k ∈ s, w k * (ξ k) ^ 2) ∂γ) = ∑ k ∈ s, w k / R ^ 2 := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          have hadd := integral_add ((hsq_int a).const_mul (w a)) (hsum_int s)
          rw [hadd, hterm a, ih]
      rw [hsum_eval Finset.univ, Finset.sum_div]
    have hpt : ∀ ξ : Fin n → ℝ, q ξ ≤ ε + (2 / δ) * ∑ k : Fin n, w k * (ξ k) ^ 2 := by
      intro ξ
      have hW_nn : 0 ≤ ∑ k : Fin n, w k * (ξ k) ^ 2 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)
      by_cases hlt : (∑ k : Fin n, w k * (ξ k) ^ 2) < δ
      · have hqε := hcont ξ hlt
        have : 0 ≤ (2 / δ) * ∑ k : Fin n, w k * (ξ k) ^ 2 := mul_nonneg (by positivity) hW_nn
        dsimp [q] at hqε ⊢
        linarith
      · have hge : δ ≤ ∑ k : Fin n, w k * (ξ k) ^ 2 := le_of_not_gt hlt
        have h2 : 2 ≤ (2 / δ) * ∑ k : Fin n, w k * (ξ k) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 2 / δ)
          rwa [div_mul_cancel₀ _ hδ.ne'] at this
        linarith [hq_le2 ξ]
    have hint_rhs : Integrable (fun ξ : Fin n → ℝ => ε + (2 / δ) * ∑ k : Fin n, w k * (ξ k) ^ 2) γ :=
      (integrable_const ε).add (hW_int.const_mul (2 / δ))
    calc (∫ ξ : Fin n → ℝ, q ξ ∂γ)
        ≤ ∫ ξ : Fin n → ℝ, (ε + (2 / δ) * ∑ k : Fin n, w k * (ξ k) ^ 2) ∂γ :=
          integral_mono hq_int hint_rhs hpt
      _ = ε + (2 / δ) * ((∑ k : Fin n, w k) / R ^ 2) := by
          rw [integral_add (integrable_const ε) (hW_int.const_mul (2 / δ)),
            integral_const_mul, hW_eval]
          simp
      _ = ε + 2 * (∑ k : Fin n, w k) / (δ * R ^ 2) := by ring
  have hcomb : (1 / 3 : ℝ) * (P_n {y : Fin n → ℝ | R ^ 2 < ∑ k : Fin n, (y k) ^ 2}).toReal ≤
      ε + 2 * (∑ k : Fin n, w k) / (δ * R ^ 2) := by
    calc (1 / 3 : ℝ) * (P_n {y : Fin n → ℝ | R ^ 2 < ∑ k : Fin n, (y k) ^ 2}).toReal
        ≤ 1 - ∫ y : Fin n → ℝ, Real.exp (-(∑ k : Fin n, (y k) ^ 2) / (2 * R ^ 2)) ∂P_n := hlower
      _ = 1 - (∫ ξ : Fin n → ℝ, (∫ y : Fin n → ℝ, f ξ y ∂P_n) ∂γ).re := by rw [hfubini, hrhs]
      _ = ∫ ξ : Fin n → ℝ, (1 - (∫ y : Fin n → ℝ, f ξ y ∂P_n).re) ∂γ := hlhs_re
      _ ≤ ε + 2 * (∑ k : Fin n, w k) / (δ * R ^ 2) := hupper
  have htoReal : (P_n {y : Fin n → ℝ | R ^ 2 < ∑ k : Fin n, (y k) ^ 2}).toReal ≤
      3 * (ε + 2 * (∑ k : Fin n, w k) / (δ * R ^ 2)) := by linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top P_n _)]
  exact ENNReal.ofReal_le_ofReal htoReal

end TailBound

section SazonovConcentration

/-- **Sazonov existence and `ℓ²`-concentration**:
given a projective family `P` of probability measures on `ℝ^J` (`J : Finset ℕ`) whose
characteristic functional is continuous at `0` in the trace-class Sazonov seminorm
`∑ k, w k * (ξ k)^2` (`0 ≤ w k`, `Summable w`), the Kolmogorov extension `μ` on `ℕ → ℝ`
concentrates on `ℓ²`: `μ {y | Summable (fun k => (y k)^2)} = 1`. -/
theorem sazonov_measure_of_continuous
    (P : ∀ J : Finset ℕ, Measure (J → ℝ)) [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ) P)
    (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw_sum : Summable w)
    (hcont : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (ξ : Fin n → ℝ), (∑ k : Fin n, w k * (ξ k) ^ 2) < δ →
        1 - (MinlosTheorem.finCharFun P (Finset.range n)
          (fun j => ξ ⟨j.1, Finset.mem_range.mp j.2⟩)).re ≤ ε) :
    ∃ μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P ∧
      μ {y : ℕ → ℝ | Summable (fun k => (y k) ^ 2)} = 1 := by
  obtain ⟨μ, hμ_prob, hμ_lim, _⟩ := MinlosTheorem.minlos_exists P hP
  refine ⟨μ, hμ_prob, hμ_lim, ?_⟩
  have htail_n : ∀ (n : ℕ) {ε δ R : ℝ}, 0 < ε → 0 < δ → 0 < R →
      (∀ (ξ : Fin n → ℝ), (∑ k : Fin n, w k * (ξ k) ^ 2) < δ →
        1 - (MinlosTheorem.finCharFun P (Finset.range n)
          (fun j => ξ ⟨j.1, Finset.mem_range.mp j.2⟩)).re ≤ ε) →
      μ {y : ℕ → ℝ | R ^ 2 < ∑ k ∈ Finset.range n, (y k) ^ 2} ≤
        ENNReal.ofReal (3 * (ε + 2 * (∑' k : ℕ, w k) / (δ * R ^ 2))) := by
    intro n ε δ R hε hδ hR hcond
    let e : (Finset.range n) ≃ Fin n :=
      { toFun := fun j => ⟨j.1, Finset.mem_range.mp j.2⟩
        invFun := fun k => ⟨k.1, Finset.mem_range.mpr k.2⟩
        left_inv := fun j => rfl
        right_inv := fun k => rfl }
    let π : (Finset.range n → ℝ) → Fin n → ℝ := fun z k => z (e.symm k)
    have hπ_meas : Measurable π :=
      measurable_pi_iff.mpr fun k => measurable_pi_apply (e.symm k)
    let P_n : Measure (Fin n → ℝ) := (P (Finset.range n)).map π
    have : IsProbabilityMeasure P_n :=
      ⟨by rw [Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hP_n_cond : ∀ ξ : Fin n → ℝ, (∑ k : Fin n, w k * (ξ k) ^ 2) < δ →
        1 - (∫ y : Fin n → ℝ, Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (y k : ℂ)) ∂P_n).re ≤ ε := by
      intro ξ hξ
      have heq : (∫ y : Fin n → ℝ, Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (y k : ℂ)) ∂P_n) =
          MinlosTheorem.finCharFun P (Finset.range n) (fun j => ξ (e j)) := by
        dsimp [P_n, MinlosTheorem.finCharFun]
        rw [integral_map hπ_meas.aemeasurable (Continuous.aestronglyMeasurable (by continuity))]
        congr 1
        ext z
        congr 2
        rw [← Equiv.sum_comp e]
        rfl
      rw [heq]
      exact hcond ξ hξ
    have htb := sazonov_fin_tail_bound P_n (fun k => w k.1) (fun k => hw k.1) hε.le hδ hR hP_n_cond
    have hsum_le : (∑ k : Fin n, w k.1) ≤ ∑' k : ℕ, w k := by
      have h1 : (∑ k : Fin n, w k.1) = ∑ k ∈ Finset.range n, w k := by
        rw [Finset.sum_range]
      rw [h1]
      exact hw_sum.sum_le_tsum (Finset.range n) fun k _ => hw k
    have htb' : P_n {y : Fin n → ℝ | R ^ 2 < ∑ k : Fin n, (y k) ^ 2} ≤
        ENNReal.ofReal (3 * (ε + 2 * (∑' k : ℕ, w k) / (δ * R ^ 2))) := by
      refine htb.trans (ENNReal.ofReal_le_ofReal ?_)
      have hdiv : (∑ k : Fin n, w k.1) / (δ * R ^ 2) ≤ (∑' k : ℕ, w k) / (δ * R ^ 2) :=
        div_le_div_of_nonneg_right hsum_le (by positivity)
      have hdiv2 : 2 * (∑ k : Fin n, w k.1) / (δ * R ^ 2) ≤ 2 * (∑' k : ℕ, w k) / (δ * R ^ 2) := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hdiv zero_le_two
      linarith
    have hpre : {y : ℕ → ℝ | R ^ 2 < ∑ k ∈ Finset.range n, (y k) ^ 2} =
        (Finset.range n).restrict ⁻¹' (π ⁻¹' {y : Fin n → ℝ | R ^ 2 < ∑ k : Fin n, (y k) ^ 2}) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, π, Finset.restrict]
      rw [Finset.sum_range]
      rfl
    have hm1 : MeasurableSet {y : Fin n → ℝ | R ^ 2 < ∑ k : Fin n, (y k) ^ 2} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [hpre, ← Measure.map_apply (Finset.range n).measurable_restrict (hπ_meas hm1),
      hμ_lim (Finset.range n), ← Measure.map_apply hπ_meas hm1]
    exact htb'
  -- Pass `n → ∞` to bound `μ {y | ¬ Summable (y ·)^2}` for every `R > 0`
  have hnot_sum : ∀ ε : ℝ, 0 < ε →
      μ {y : ℕ → ℝ | ¬ Summable fun k => (y k) ^ 2} ≤ ENNReal.ofReal (3 * ε) := by
    intro ε hε
    obtain ⟨δ, hδ, hcond⟩ := hcont ε hε
    have hle_R : ∀ R : ℝ, 0 < R →
        μ {y : ℕ → ℝ | ¬ Summable fun k => (y k) ^ 2} ≤
          ENNReal.ofReal (3 * (ε + 2 * (∑' k : ℕ, w k) / (δ * R ^ 2))) := by
      intro R hR
      let S : ℕ → Set (ℕ → ℝ) := fun n => {y : ℕ → ℝ | R ^ 2 < ∑ k ∈ Finset.range n, (y k) ^ 2}
      have hS_sub : {y : ℕ → ℝ | ¬ Summable fun k => (y k) ^ 2} ⊆ ⋃ n : ℕ, S n := by
        intro y hy
        by_contra hmem
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt, S] at hmem
        exact hy (summable_of_sum_range_le (fun k => sq_nonneg (y k)) hmem)
      have hS_mono : Monotone S := by
        intro m n hmn y hy
        dsimp [S] at hy ⊢
        exact hy.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
          fun k _ _ => sq_nonneg _)
      have hS_meas : ∀ n, MeasurableSet (S n) := fun n =>
        measurableSet_lt measurable_const (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).pow_const 2)
      calc μ {y : ℕ → ℝ | ¬ Summable fun k => (y k) ^ 2}
          ≤ μ (⋃ n : ℕ, S n) := measure_mono hS_sub
        _ = ⨆ n : ℕ, μ (S n) := hS_mono.measure_iUnion
        _ ≤ ENNReal.ofReal (3 * (ε + 2 * (∑' k : ℕ, w k) / (δ * R ^ 2))) :=
            iSup_le fun n => htail_n n hε hδ hR (hcond n)
    have hlim_R : Tendsto (fun R : ℕ => ENNReal.ofReal (3 * (ε + 2 * (∑' k : ℕ, w k) / (δ * ((R : ℝ) + 1) ^ 2))))
        atTop (𝓝 (ENNReal.ofReal (3 * ε))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun R : ℕ => 2 * (∑' k : ℕ, w k) / (δ * ((R : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        refine Filter.Tendsto.const_mul_atTop hδ ?_
        exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds.add h0).const_mul 3
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_R
      (Filter.Eventually.of_forall fun m : ℕ => hle_R ((m : ℝ) + 1) (Nat.cast_add_one_pos m))
  have hzero : μ {y : ℕ → ℝ | ¬ Summable fun k => (y k) ^ 2} = 0 := by
    refine le_antisymm ?_ bot_le
    have hlim0 : Tendsto (fun n : ℕ => ENNReal.ofReal ((3 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using ht.const_mul (3 : ℝ)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 (Filter.Eventually.of_forall fun m : ℕ =>
      hnot_sum ((1 : ℝ) / ((m : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos m)))
  have hmeas_sum : MeasurableSet {y : ℕ → ℝ | Summable fun k => (y k) ^ 2} := by
    have heq : {y : ℕ → ℝ | Summable fun k => (y k) ^ 2} =
        ⋃ R : ℕ, ⋂ n : ℕ, {y : ℕ → ℝ | ∑ k ∈ Finset.range n, (y k) ^ 2 ≤ (R : ℝ)} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro hy
        obtain ⟨R, hR⟩ := exists_nat_ge (∑' k : ℕ, (y k) ^ 2)
        refine ⟨R, fun n => (hy.sum_le_tsum (Finset.range n) fun k _ => sq_nonneg _).trans hR⟩
      · rintro ⟨R, hR⟩
        exact summable_of_sum_range_le (fun k => sq_nonneg _) hR
    rw [heq]
    refine MeasurableSet.iUnion fun R => MeasurableSet.iInter fun n => ?_
    exact measurableSet_le (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).pow_const 2)
      measurable_const
  rw [← prob_compl_eq_zero_iff hmeas_sum]
  exact hzero

end SazonovConcentration

section SazonovConverse

/-- **Converse of Sazonov's theorem**:
for any tight Borel probability measure `μ` on a Hilbert space `H` (with countable orthonormal
basis `b : OrthonormalBasis ℕ ℝ H`), its characteristic functional
`φ x = ∫ y, exp (⟪y, x⟫_ℝ * I) ∂μ` is continuous at `0` in a trace-class Sazonov quadratic
form `Q x = ∫ y in K, ⟪y, x⟫_ℝ ^ 2 ∂μ` (`∑' k, Q (b k) < ∞`). -/
theorem sazonov_continuous_of_tight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (b : ℕ → H) (hb : Orthonormal ℝ b)
    (μ : Measure H) [IsProbabilityMeasure μ]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set H, IsCompact K ∧ μ Kᶜ ≤ ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Set H) (Q : H → ℝ), IsCompact K ∧ MeasurableSet K ∧
      (∀ x : H, Q x = ∫ y in K, ⟪y, x⟫_ℝ ^ 2 ∂μ) ∧
      Summable (fun k : ℕ => Q (b k)) ∧
      ∀ x : H, Q x < (ε / 2) ^ 2 →
        ‖1 - ∫ y : H, Complex.exp ((⟪y, x⟫_ℝ : ℂ) * Complex.I) ∂μ‖ ≤ ε := by
  obtain ⟨K, hKc, hK_tail⟩ := htight (ε / 4) (by linarith)
  let Q : H → ℝ := fun x => ∫ y in K, ⟪y, x⟫_ℝ ^ 2 ∂μ
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hK_bdd : ∃ M : ℝ, ∀ y ∈ K, ‖y‖ ≤ M := by
    obtain ⟨M, hM⟩ := hKc.isBounded.subset_closedBall 0
    refine ⟨max M 0, fun y hy => ?_⟩
    have := hM hy
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := hK_bdd
  have hQ_trace : Summable (fun k : ℕ => Q (b k)) := by
    refine summable_of_sum_range_le (c := M ^ 2) (fun k => integral_nonneg fun y => sq_nonneg _) fun n => ?_
    have hint_k : ∀ k : ℕ, IntegrableOn (fun y : H => ⟪y, b k⟫_ℝ ^ 2) K μ := fun k =>
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact hKc
    have hsum_int_k : ∀ s : Finset ℕ, IntegrableOn (fun y : H => ∑ k ∈ s, ⟪y, b k⟫_ℝ ^ 2) K μ := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hint_k a).add ih
    have hsum_eval : ∀ s : Finset ℕ,
        (∑ k ∈ s, ∫ y in K, ⟪y, b k⟫_ℝ ^ 2 ∂μ) = ∫ y in K, (∑ k ∈ s, ⟪y, b k⟫_ℝ ^ 2) ∂μ := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [ih, ← integral_add (hint_k a) (hsum_int_k s)]
    rw [hsum_eval (Finset.range n)]
    have hle : ∀ y ∈ K, (∑ k ∈ Finset.range n, ⟪y, b k⟫_ℝ ^ 2) ≤ M ^ 2 := by
      intro y hy
      have hbess : (∑ k ∈ Finset.range n, ⟪y, b k⟫_ℝ ^ 2) ≤ ‖y‖ ^ 2 := by
        simpa [sq, real_inner_comm] using hb.sum_inner_products_le y (s := Finset.range n)
      exact hbess.trans (pow_le_pow_left₀ (norm_nonneg y) (hM y hy) 2)
    calc ∫ y in K, (∑ k ∈ Finset.range n, ⟪y, b k⟫_ℝ ^ 2) ∂μ
        ≤ ∫ _ in K, M ^ 2 ∂μ :=
          setIntegral_mono_on (hsum_int_k (Finset.range n))
            (integrableOn_const (hs := measure_ne_top μ K)) hKm hle
      _ = M ^ 2 * (μ K).toReal := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ M ^ 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
          have h1 : μ K ≤ 1 := (measure_mono (Set.subset_univ K)).trans measure_univ.le
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
      _ = M ^ 2 := mul_one _
  refine ⟨K, Q, hKc, hKm, fun _ => rfl, hQ_trace, fun x hx => ?_⟩
  have h1_exp : ∀ θ : ℝ, ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ| := by
    intro θ
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const Complex.I
      simpa [mul_comm] using h1.cexp
    have hsub : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
        ∫ t in (0 : ℝ)..θ, Complex.I * Complex.exp ((t : ℂ) * Complex.I) := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ)
        (fun t _ => hderiv t) (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      simpa using hint.symm
    rw [norm_sub_rev, hsub]
    calc ‖∫ t in (0 : ℝ)..θ, Complex.I * Complex.exp ((t : ℂ) * Complex.I)‖
        ≤ |∫ t in (0 : ℝ)..θ, ‖Complex.I * Complex.exp ((t : ℂ) * Complex.I)‖| :=
          intervalIntegral.norm_integral_le_abs_integral_norm
      _ = |∫ _ in (0 : ℝ)..θ, (1 : ℝ)| := by
          congr 1
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
          simp
      _ = |θ| := by simp
  have hf_int : Integrable (fun y : H => Complex.exp ((⟪y, x⟫_ℝ : ℂ) * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y => ?_)
    rw [Complex.norm_exp]
    simp
  have hdiff_eq : (1 : ℂ) - ∫ y : H, Complex.exp ((⟪y, x⟫_ℝ : ℂ) * Complex.I) ∂μ =
      ∫ y : H, (1 - Complex.exp ((⟪y, x⟫_ℝ : ℂ) * Complex.I)) ∂μ := by
    rw [integral_sub (integrable_const 1) hf_int]
    simp
  have hdiff_int : Integrable (fun y : H => (1 : ℂ) - Complex.exp ((⟪y, x⟫_ℝ : ℂ) * Complex.I)) μ :=
    (integrable_const 1).sub hf_int
  rw [hdiff_eq]
  calc ‖∫ y : H, (1 - Complex.exp ((⟪y, x⟫_ℝ : ℂ) * Complex.I)) ∂μ‖
      ≤ ∫ y : H, ‖1 - Complex.exp ((⟪y, x⟫_ℝ : ℂ) * Complex.I)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = (∫ y in K, ‖1 - Complex.exp ((⟪y, x⟫_ℝ : ℂ) * Complex.I)‖ ∂μ) +
          (∫ y in Kᶜ, ‖1 - Complex.exp ((⟪y, x⟫_ℝ : ℂ) * Complex.I)‖ ∂μ) :=
        (integral_add_compl hKm hdiff_int.norm).symm
    _ ≤ (∫ y in K, |⟪y, x⟫_ℝ| ∂μ) + (∫ _ in Kᶜ, (2 : ℝ) ∂μ) := by
        refine add_le_add ?_ ?_
        · refine setIntegral_mono_on hdiff_int.norm.integrableOn
            ((Continuous.continuousOn (by fun_prop)).integrableOn_compact hKc) hKm fun y _ => h1_exp _
        · refine setIntegral_mono_on hdiff_int.norm.integrableOn
            (integrableOn_const (hs := measure_ne_top μ Kᶜ)) hKm.compl fun y _ => ?_
          calc ‖(1 : ℂ) - Complex.exp ((⟪y, x⟫_ℝ : ℂ) * Complex.I)‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((⟪y, x⟫_ℝ : ℂ) * Complex.I)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_one, Complex.norm_exp]; simp; norm_num
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add ?_ ?_
        · let r : ℝ := ∫ y in K, |⟪y, x⟫_ℝ| ∂μ
          have hr_nn : 0 ≤ r := integral_nonneg fun _ => abs_nonneg _
          have h1 : IntegrableOn (fun y : H => |⟪y, x⟫_ℝ|) K μ :=
            (Continuous.continuousOn (by fun_prop)).integrableOn_compact hKc
          have h2 : IntegrableOn (fun y : H => |⟪y, x⟫_ℝ| ^ 2) K μ :=
            (Continuous.continuousOn (by fun_prop)).integrableOn_compact hKc
          have hc : IntegrableOn (fun _ : H => r ^ 2) K μ :=
            integrableOn_const (hs := measure_ne_top μ K)
          have h2r : IntegrableOn (fun y : H => 2 * r * |⟪y, x⟫_ℝ|) K μ :=
            h1.const_mul (2 * r)
          have h0 : 0 ≤ ∫ y in K, (|⟪y, x⟫_ℝ| - r) ^ 2 ∂μ :=
            integral_nonneg fun _ => sq_nonneg _
          have hexp_int : (∫ y in K, (|⟪y, x⟫_ℝ| - r) ^ 2 ∂μ) =
              Q x - 2 * r ^ 2 + r ^ 2 * (μ K).toReal := by
            have heq : ∀ y : H, (|⟪y, x⟫_ℝ| - r) ^ 2 =
                |⟪y, x⟫_ℝ| ^ 2 - 2 * r * |⟪y, x⟫_ℝ| + r ^ 2 := fun y => by ring
            simp_rw [heq]
            have hadd := integral_add (h2.sub h2r) hc
            have hsub := integral_sub h2 h2r
            dsimp at hadd hsub
            rw [hadd, hsub, integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (μ.real K)]
            have hsq : (∫ y in K, |⟪y, x⟫_ℝ| ^ 2 ∂μ) = Q x :=
              setIntegral_congr_fun hKm fun y _ => sq_abs _
            rw [hsq]
            change Q x - 2 * r * r + r ^ 2 * (μ K).toReal = Q x - 2 * r ^ 2 + r ^ 2 * (μ K).toReal
            ring
          have hmeas_le1 : (μ K).toReal ≤ 1 := by
            have h1' : μ K ≤ 1 := (measure_mono (Set.subset_univ K)).trans measure_univ.le
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1')
          have hsq_le : r ^ 2 ≤ Q x := by
            have : r ^ 2 * (μ K).toReal ≤ r ^ 2 :=
              mul_le_of_le_one_right (sq_nonneg r) hmeas_le1
            linarith
          have hsq_lt : r ^ 2 < (ε / 2) ^ 2 := hsq_le.trans_lt hx
          nlinarith
        · rw [setIntegral_const, smul_eq_mul, mul_comm]
          have hto : μ.real Kᶜ ≤ ε / 4 :=
            ENNReal.toReal_le_of_le_ofReal (by linarith) hK_tail
          linarith
    _ = ε := by ring

end SazonovConverse

end SazonovTheorem

end

