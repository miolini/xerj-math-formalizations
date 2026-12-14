/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mermin-Wagner Theorem

This file formalizes the Mermin-Wagner theorem for finite-range `O(2)` (XY) spin models in
dimensions `d = 1` and `d = 2`:

1. **Classical Bogoliubov inequality** (`bogoliubov_inequality`): For any `C²` `2π`-periodic
   Hamiltonian `H : (Fin N → ℝ) → ℝ` at inverse temperature `β > 0`, any `C¹` `2π`-periodic
   observable `F : (Fin N → ℝ) → ℂ`, and any spin-wave coefficients `c : Fin N → ℂ`,
   `‖⟨D_c F⟩‖² ≤ β · ⟨‖F‖²⟩ · (⟨D_c^* D_c H⟩).re`.
2. **XY / `O(2)` model on the `d`-dimensional discrete torus**: Finite-range symmetric couplings `J`,
   magnetic field `h > 0`, Gibbs expectation, and magnetization per site `m_L(β, h)`.
3. **Infrared / spin-wave bound** (`xy_infrared_bound`):
   `m_L(β, h)² · (1 / |Λ_L|) ∑_k (β (ω_J(k) + h))⁻¹ ≤ 1`.
4. **Mermin-Wagner theorem in 1D and 2D** (`mermin_wagner_1d`, `mermin_wagner_2d`): At any positive
   inverse temperature `β > 0`, the magnetization per site vanishes in the thermodynamic and
   zero-field limit `L → ∞`, `h → 0⁺`.
-/

public section

namespace MerminWagner

open scoped Real Topology BigOperators
open MeasureTheory

/-! ## Torus integration by parts and the classical Bogoliubov inequality -/

section Bogoliubov

/-- Product Lebesgue measure on `(0, 2π]^N`. -/
noncomputable def torusMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N => volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))

instance (N : ℕ) : IsFiniteMeasure (torusMeasure N) := by
  unfold torusMeasure
  infer_instance

private lemma torusMeasure_univ_pos (N : ℕ) : 0 < (torusMeasure N) Set.univ := by
  unfold torusMeasure
  rw [Measure.pi_univ, Finset.prod_const, Finset.card_fin]
  refine ENNReal.pow_pos ?_ _
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero]
  exact ENNReal.ofReal_pos.mpr Real.two_pi_pos

private lemma torusMeasure_integral_eq_zero_of_hasDerivAt {n : ℕ} (i : Fin (n + 1))
    (G G' : (Fin (n + 1) → ℝ) → ℂ)
    (_hG_cont : Continuous G) (hG'_cont : Continuous G')
    (hG'_bound : ∃ C : ℝ, ∀ θ, ‖G' θ‖ ≤ C)
    (hderiv : ∀ θ : Fin n → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) (2 * π),
      HasDerivAt (fun s => G (i.insertNth s θ)) (G' (i.insertNth t θ)) t)
    (hper : ∀ θ : Fin n → ℝ, G (i.insertNth (2 * π) θ) = G (i.insertNth 0 θ)) :
    ∫ θ, G' θ ∂(torusMeasure (n + 1)) = 0 := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero]
        exact ENNReal.ofReal_lt_top⟩
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
      (μ₀.prod (torusMeasure n)) (torusMeasure (n + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₀) i).symm
  rcases hG'_bound with ⟨C, hC⟩
  have hcont_prod : Continuous (fun p : ℝ × (Fin n → ℝ) => G' (i.insertNth p.1 p.2)) := by
    refine hG'_cont.comp (continuous_pi fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simpa using continuous_fst
    · rcases Fin.exists_succAbove_eq hj with ⟨k, rfl⟩
      convert (continuous_apply k).comp continuous_snd using 1
      funext p; simp
  have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) => G' (i.insertNth p.1 p.2))
      (μ₀.prod (torusMeasure n)) :=
    Integrable.of_bound hcont_prod.aestronglyMeasurable C (ae_of_all _ fun p => hC _)
  rw [← hmp.integral_comp' (fun θ => G' θ)]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
  change ∫ p : ℝ × (Fin n → ℝ), G' (i.insertNth p.1 p.2) ∂(μ₀.prod (torusMeasure n)) = 0
  rw [integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (ae_of_all _ fun θ => ?_)
  dsimp only
  have h_eq : ∫ t : ℝ, G' (i.insertNth t θ) ∂μ₀ =
      ∫ t in (0 : ℝ)..(2 * π), G' (i.insertNth t θ) := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [h_eq]
  have hcont_t : ContinuousOn (fun t : ℝ => G' (i.insertNth t θ)) (Set.uIcc 0 (2 * π)) := by
    refine (hG'_cont.comp (continuous_pi fun j => ?_)).continuousOn
    by_cases hj : j = i
    · subst hj
      convert continuous_id using 1
      funext t; simp
    · rcases Fin.exists_succAbove_eq hj with ⟨k, rfl⟩
      convert (continuous_const : Continuous (fun _ : ℝ => θ k)) using 1
      funext t; simp
  have hint_t : IntervalIntegrable (fun t : ℝ => G' (i.insertNth t θ)) volume 0 (2 * π) :=
    hcont_t.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hderiv θ t (by rwa [Set.uIcc_of_le Real.two_pi_pos.le] at ht)) hint_t,
    hper θ, sub_self]
  rfl

/-- Partition function `Z = ∫ exp(-β H(θ)) dθ` on `(0, 2π]^N`. -/
noncomputable def partitionFn {N : ℕ} (H : (Fin N → ℝ) → ℝ) (β : ℝ) : ℝ :=
  ∫ θ, Real.exp (-β * H θ) ∂(torusMeasure N)

/-- Gibbs expectation `⟨F⟩ = (∫ F(θ) exp(-β H(θ)) dθ) / Z` on `(0, 2π]^N`. -/
noncomputable def gibbsExpect {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : (Fin N → ℝ) → ℝ) (β : ℝ) (F : (Fin N → ℝ) → E) : E :=
  (partitionFn H β)⁻¹ • ∫ θ, Real.exp (-β * H θ) • F θ ∂(torusMeasure N)

lemma partitionFn_pos {N : ℕ} (H : (Fin N → ℝ) → ℝ) (hH_cont : Continuous H)
    (hH_bound : ∃ C : ℝ, ∀ θ, |H θ| ≤ C) (β : ℝ) :
    0 < partitionFn H β := by
  rcases hH_bound with ⟨C, hC⟩
  have hle : ∀ θ, Real.exp (-|β| * C) ≤ Real.exp (-β * H θ) := fun θ => by
    refine Real.exp_le_exp.mpr ?_
    have h1 : -|β| * C ≤ -(|β| * |H θ|) := by
      nlinarith [abs_nonneg β, hC θ]
    have h2 : -(|β| * |H θ|) ≤ -β * H θ := by
      have h_abs := neg_abs_le (-β * H θ)
      rw [abs_mul, abs_neg] at h_abs
      exact h_abs
    exact h1.trans h2
  have hint : Integrable (fun θ => Real.exp (-β * H θ)) (torusMeasure N) :=
    Integrable.of_bound (Real.continuous_exp.comp (continuous_const.mul hH_cont)).aestronglyMeasurable
      (Real.exp (|β| * C)) (ae_of_all _ fun θ => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.mpr ?_
        have := le_abs_self (-β * H θ)
        rw [abs_mul, abs_neg] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hC θ) (abs_nonneg β)))
  have hmono : ∫ _ : Fin N → ℝ, Real.exp (-|β| * C) ∂(torusMeasure N) ≤ partitionFn H β :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) hint (ae_of_all _ hle)
  have hpos_const : 0 < ∫ _ : Fin N → ℝ, Real.exp (-|β| * C) ∂(torusMeasure N) := by
    rw [integral_const, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos (torusMeasure_univ_pos N).ne' (measure_ne_top _ _))
      (Real.exp_pos _)
  exact lt_of_lt_of_le hpos_const hmono

private lemma integrable_finset_sum' {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero _ _ _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum' {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s f fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private lemma continuous_finset_sum' {α E ι : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- **Classical Bogoliubov inequality**: For any `C²` `2π`-periodic Hamiltonian `H` at inverse
temperature `β > 0`, any `C¹` `2π`-periodic observable `F : (Fin N → ℝ) → ℂ`, and any weights
`c : Fin N → ℂ`,
`‖⟨D_c F⟩‖² ≤ β · ⟨‖F‖²⟩ · (⟨D_c^* D_c H⟩).re`. -/
theorem bogoliubov_inequality {n : ℕ}
    (H : (Fin (n + 1) → ℝ) → ℝ) (hH_cont : Continuous H)
    (hH_bound : ∃ C : ℝ, ∀ θ, |H θ| ≤ C)
    (dH : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    (hdH_cont : ∀ i, Continuous (dH i))
    (hdH_bound : ∀ i, ∃ C : ℝ, ∀ θ, |dH i θ| ≤ C)
    (hdH_deriv : ∀ (i : Fin (n + 1)) (θ : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun s => H (i.insertNth s θ)) (dH i (i.insertNth t θ)) t)
    (hH_per : ∀ (i : Fin (n + 1)) (θ : Fin n → ℝ),
      H (i.insertNth (2 * π) θ) = H (i.insertNth 0 θ))
    (ddH : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    (hddH_cont : ∀ i j, Continuous (ddH i j))
    (hddH_bound : ∀ i j, ∃ C : ℝ, ∀ θ, |ddH i j θ| ≤ C)
    (hddH_deriv : ∀ (i j : Fin (n + 1)) (θ : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun s => dH j (i.insertNth s θ)) (ddH i j (i.insertNth t θ)) t)
    (hdH_per : ∀ (i j : Fin (n + 1)) (θ : Fin n → ℝ),
      dH j (i.insertNth (2 * π) θ) = dH j (i.insertNth 0 θ))
    (F : (Fin (n + 1) → ℝ) → ℂ) (hF_cont : Continuous F)
    (hF_bound : ∃ C : ℝ, ∀ θ, ‖F θ‖ ≤ C)
    (dF : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℂ)
    (hdF_cont : ∀ i, Continuous (dF i))
    (hdF_bound : ∀ i, ∃ C : ℝ, ∀ θ, ‖dF i θ‖ ≤ C)
    (hdF_deriv : ∀ (i : Fin (n + 1)) (θ : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun s => F (i.insertNth s θ)) (dF i (i.insertNth t θ)) t)
    (hF_per : ∀ (i : Fin (n + 1)) (θ : Fin n → ℝ),
      F (i.insertNth (2 * π) θ) = F (i.insertNth 0 θ))
    (c : Fin (n + 1) → ℂ) {β : ℝ} (hβ : 0 < β) :
    ‖gibbsExpect H β (fun θ => ∑ i, c i * dF i θ)‖ ^ 2 ≤
      β * gibbsExpect H β (fun θ => ‖F θ‖ ^ 2) *
        (gibbsExpect H β (fun θ => ∑ i, ∑ j, star (c i) * c j * (ddH i j θ : ℂ))).re := by
  let μ := torusMeasure (n + 1)
  let Z := partitionFn H β
  have hZ : 0 < Z := partitionFn_pos H hH_cont hH_bound β
  let w : (Fin (n + 1) → ℝ) → ℝ := fun θ => Real.exp (-β * H θ)
  have hw_cont : Continuous w := Real.continuous_exp.comp (continuous_const.mul hH_cont)
  rcases hH_bound with ⟨CH, hCH⟩
  have hw_bound : ∀ θ, w θ ≤ Real.exp (β * CH) := fun θ => by
    refine Real.exp_le_exp.mpr ?_
    have := le_abs_self (-β * H θ)
    rw [abs_mul, abs_neg, abs_of_pos hβ] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hCH θ) hβ.le)
  have hw_pos : ∀ θ, 0 < w θ := fun θ => Real.exp_pos _
  -- Step 1: Integration by parts for F * w
  have hibp_F : ∀ i : Fin (n + 1),
      ∫ θ, (w θ : ℂ) * dF i θ ∂μ = β • ∫ θ, (w θ : ℂ) * F θ * (dH i θ : ℂ) ∂μ := by
    intro i
    let G : (Fin (n + 1) → ℝ) → ℂ := fun θ => (w θ : ℂ) * F θ
    let G' : (Fin (n + 1) → ℝ) → ℂ := fun θ =>
      (w θ : ℂ) * dF i θ - (β : ℂ) * (w θ : ℂ) * F θ * (dH i θ : ℂ)
    have hG_cont : Continuous G := (Complex.continuous_ofReal.comp hw_cont).mul hF_cont
    have hG'_cont : Continuous G' :=
      ((Complex.continuous_ofReal.comp hw_cont).mul (hdF_cont i)).sub
        ((((continuous_const.mul (Complex.continuous_ofReal.comp hw_cont)).mul hF_cont).mul
          (Complex.continuous_ofReal.comp (hdH_cont i))))
    rcases hF_bound with ⟨CF, hCF⟩
    have hCF_nn : 0 ≤ CF := (norm_nonneg _).trans (hCF 0)
    rcases hdF_bound i with ⟨CdF, hCdF⟩
    have hCdF_nn : 0 ≤ CdF := (norm_nonneg _).trans (hCdF 0)
    rcases hdH_bound i with ⟨CdH, hCdH⟩
    have hCdH_nn : 0 ≤ CdH := (abs_nonneg _).trans (hCdH 0)
    have hG'_bound : ∃ C : ℝ, ∀ θ, ‖G' θ‖ ≤ C := by
      refine ⟨Real.exp (β * CH) * CdF + β * Real.exp (β * CH) * CF * CdH, fun θ => ?_⟩
      calc ‖G' θ‖
          ≤ ‖(w θ : ℂ) * dF i θ‖ + ‖(β : ℂ) * (w θ : ℂ) * F θ * (dH i θ : ℂ)‖ := norm_sub_le _ _
        _ ≤ Real.exp (β * CH) * CdF + β * Real.exp (β * CH) * CF * CdH := by
            refine add_le_add ?_ ?_
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos θ).le]
              exact mul_le_mul (hw_bound θ) (hCdF θ) (norm_nonneg _) (Real.exp_pos _).le
            · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
                Real.norm_of_nonneg (hw_pos θ).le, Real.norm_eq_abs]
              exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hw_bound θ) hβ.le)
                (hCF θ) (norm_nonneg _) (by positivity)) (hCdH θ) (abs_nonneg _) (by positivity)
    have hderiv : ∀ θ t, HasDerivAt (fun s => G (i.insertNth s θ)) (G' (i.insertNth t θ)) t := by
      intro θ t
      have hw_deriv : HasDerivAt (fun s => (w (i.insertNth s θ) : ℂ))
          (((-β * dH i (i.insertNth t θ) * w (i.insertNth t θ) : ℝ) : ℂ)) t := by
        have h1 : HasDerivAt (fun s => -β * H (i.insertNth s θ))
            (-β * dH i (i.insertNth t θ)) t :=
          (hdH_deriv i θ t).const_mul (-β)
        have h2 : HasDerivAt (fun s => w (i.insertNth s θ))
            (Real.exp (-β * H (i.insertNth t θ)) * (-β * dH i (i.insertNth t θ))) t :=
          h1.exp
        have h2' : HasDerivAt (fun s => (w (i.insertNth s θ) : ℂ))
            ((Real.exp (-β * H (i.insertNth t θ)) * (-β * dH i (i.insertNth t θ)) : ℝ) : ℂ) t :=
          h2.ofReal_comp
        convert h2' using 1
        dsimp only [w]
        push_cast
        ring
      have hmul := hw_deriv.mul (hdF_deriv i θ t)
      convert hmul using 1
      simp only [G', Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    have hper : ∀ θ, G (i.insertNth (2 * π) θ) = G (i.insertNth 0 θ) := fun θ => by
      simp [G, w, hH_per i θ, hF_per i θ]
    have h0 := torusMeasure_integral_eq_zero_of_hasDerivAt i G G' hG_cont hG'_cont hG'_bound
      (fun θ t _ => hderiv θ t) hper
    have hint1 : Integrable (fun θ => (w θ : ℂ) * dF i θ) μ :=
      Integrable.of_bound ((Complex.continuous_ofReal.comp hw_cont).mul (hdF_cont i)).aestronglyMeasurable
        (Real.exp (β * CH) * CdF) (ae_of_all _ fun θ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos θ).le]
          exact mul_le_mul (hw_bound θ) (hCdF θ) (norm_nonneg _) (Real.exp_pos _).le)
    have hint2 : Integrable (fun θ => (β : ℂ) * (w θ : ℂ) * F θ * (dH i θ : ℂ)) μ :=
      Integrable.of_bound
        ((((continuous_const.mul (Complex.continuous_ofReal.comp hw_cont)).mul hF_cont).mul
          (Complex.continuous_ofReal.comp (hdH_cont i)))).aestronglyMeasurable
        (β * Real.exp (β * CH) * CF * CdH) (ae_of_all _ fun θ => by
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
            Real.norm_of_nonneg (hw_pos θ).le, Real.norm_eq_abs]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hw_bound θ) hβ.le)
            (hCF θ) (norm_nonneg _) (by positivity)) (hCdH θ) (abs_nonneg _) (by positivity))
    change ∫ θ, ((w θ : ℂ) * dF i θ - (β : ℂ) * (w θ : ℂ) * F θ * (dH i θ : ℂ)) ∂μ = 0 at h0
    rw [integral_sub hint1 hint2, sub_eq_zero] at h0
    rw [h0]
    have heq2 : (fun θ => (β : ℂ) * (w θ : ℂ) * F θ * (dH i θ : ℂ)) =
        (fun θ => (β : ℂ) * ((w θ : ℂ) * F θ * (dH i θ : ℂ))) := by
      funext θ; ring
    rw [heq2, integral_const_mul]
    simp [Complex.real_smul]
  -- Step 2: Integration by parts for dH j * w
  have hibp_H : ∀ i j : Fin (n + 1),
      β * ∫ θ, w θ * (dH i θ * dH j θ) ∂μ = ∫ θ, w θ * ddH i j θ ∂μ := by
    intro i j
    let G : (Fin (n + 1) → ℝ) → ℂ := fun θ => ((w θ * dH j θ : ℝ) : ℂ)
    let G' : (Fin (n + 1) → ℝ) → ℂ := fun θ =>
      ((w θ * ddH i j θ - β * w θ * (dH i θ * dH j θ) : ℝ) : ℂ)
    have hG_cont : Continuous G := Complex.continuous_ofReal.comp (hw_cont.mul (hdH_cont j))
    have hG'_cont : Continuous G' :=
      Complex.continuous_ofReal.comp
        ((hw_cont.mul (hddH_cont i j)).sub
          ((continuous_const.mul hw_cont).mul ((hdH_cont i).mul (hdH_cont j))))
    rcases hdH_bound i with ⟨CdHi, hCdHi⟩
    have hCdHi_nn : 0 ≤ CdHi := (abs_nonneg _).trans (hCdHi 0)
    rcases hdH_bound j with ⟨CdHj, hCdHj⟩
    have hCdHj_nn : 0 ≤ CdHj := (abs_nonneg _).trans (hCdHj 0)
    rcases hddH_bound i j with ⟨CddH, hCddH⟩
    have hCddH_nn : 0 ≤ CddH := (abs_nonneg _).trans (hCddH 0)
    have hG'_bound : ∃ C : ℝ, ∀ θ, ‖G' θ‖ ≤ C := by
      refine ⟨Real.exp (β * CH) * CddH + β * Real.exp (β * CH) * (CdHi * CdHj), fun θ => ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |w θ * ddH i j θ - β * w θ * (dH i θ * dH j θ)|
          ≤ |w θ * ddH i j θ| + |β * w θ * (dH i θ * dH j θ)| := abs_sub _ _
        _ ≤ Real.exp (β * CH) * CddH + β * Real.exp (β * CH) * (CdHi * CdHj) := by
            refine add_le_add ?_ ?_
            · rw [abs_mul, abs_of_pos (hw_pos θ)]
              exact mul_le_mul (hw_bound θ) (hCddH θ) (abs_nonneg _) (Real.exp_pos _).le
            · simp only [abs_mul, abs_of_pos hβ, abs_of_pos (hw_pos θ)]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hw_bound θ) hβ.le)
                (mul_le_mul (hCdHi θ) (hCdHj θ) (abs_nonneg _) hCdHi_nn)
                (by positivity) (by positivity)
    have hderiv : ∀ θ t, HasDerivAt (fun s => G (i.insertNth s θ)) (G' (i.insertNth t θ)) t := by
      intro θ t
      have hw_deriv : HasDerivAt (fun s => w (i.insertNth s θ))
          (-β * dH i (i.insertNth t θ) * w (i.insertNth t θ)) t := by
        have h1 := ((hdH_deriv i θ t).const_mul (-β)).exp
        convert h1 using 1
        ring
      have hmul := (hw_deriv.mul (hddH_deriv i j θ t)).ofReal_comp
      convert hmul using 1
      simp only [G']
      congr 1
      ring
    have hper : ∀ θ, G (i.insertNth (2 * π) θ) = G (i.insertNth 0 θ) := fun θ => by
      simp [G, w, hH_per i θ, hdH_per i j θ]
    have h0 := torusMeasure_integral_eq_zero_of_hasDerivAt i G G' hG_cont hG'_cont hG'_bound
      (fun θ t _ => hderiv θ t) hper
    have h0_re := congr_arg Complex.re h0
    simp only [G', Complex.zero_re] at h0_re
    have hint_re : Integrable (fun θ => w θ * ddH i j θ - β * w θ * (dH i θ * dH j θ)) μ :=
      Integrable.of_bound
        ((hw_cont.mul (hddH_cont i j)).sub
          ((continuous_const.mul hw_cont).mul ((hdH_cont i).mul (hdH_cont j)))).aestronglyMeasurable
        (Real.exp (β * CH) * CddH + β * Real.exp (β * CH) * (CdHi * CdHj))
        (ae_of_all _ fun θ => by
          rw [Real.norm_eq_abs]
          calc |w θ * ddH i j θ - β * w θ * (dH i θ * dH j θ)|
              ≤ |w θ * ddH i j θ| + |β * w θ * (dH i θ * dH j θ)| := abs_sub _ _
            _ ≤ Real.exp (β * CH) * CddH + β * Real.exp (β * CH) * (CdHi * CdHj) := by
                refine add_le_add ?_ ?_
                · rw [abs_mul, abs_of_pos (hw_pos θ)]
                  exact mul_le_mul (hw_bound θ) (hCddH θ) (abs_nonneg _) (Real.exp_pos _).le
                · simp only [abs_mul, abs_of_pos hβ, abs_of_pos (hw_pos θ)]
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (hw_bound θ) hβ.le)
                    (mul_le_mul (hCdHi θ) (hCdHj θ) (abs_nonneg _) hCdHi_nn)
                    (by positivity) (by positivity))
    have h_re_eq : (∫ θ, ((w θ * ddH i j θ - β * w θ * (dH i θ * dH j θ) : ℝ) : ℂ) ∂μ).re =
        ∫ θ, (w θ * ddH i j θ - β * w θ * (dH i θ * dH j θ)) ∂μ := by
      rw [integral_complex_ofReal]
      simp
    rw [h_re_eq] at h0_re
    have hint1 : Integrable (fun θ => w θ * ddH i j θ) μ :=
      Integrable.of_bound (hw_cont.mul (hddH_cont i j)).aestronglyMeasurable
        (Real.exp (β * CH) * CddH) (ae_of_all _ fun θ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos θ)]
          exact mul_le_mul (hw_bound θ) (hCddH θ) (abs_nonneg _) (Real.exp_pos _).le)
    have hint2 : Integrable (fun θ => β * w θ * (dH i θ * dH j θ)) μ :=
      Integrable.of_bound ((continuous_const.mul hw_cont).mul ((hdH_cont i).mul (hdH_cont j))).aestronglyMeasurable
        (β * Real.exp (β * CH) * (CdHi * CdHj)) (ae_of_all _ fun θ => by
          rw [Real.norm_eq_abs]
          simp only [abs_mul, abs_of_pos hβ, abs_of_pos (hw_pos θ)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hw_bound θ) hβ.le)
            (mul_le_mul (hCdHi θ) (hCdHj θ) (abs_nonneg _) hCdHi_nn)
            (by positivity) (by positivity))
    rw [integral_sub hint1 hint2, sub_eq_zero] at h0_re
    have heq2 : (fun θ => β * w θ * (dH i θ * dH j θ)) =
        (fun θ => β * (w θ * (dH i θ * dH j θ))) := by
      funext θ; ring
    rw [heq2, integral_const_mul] at h0_re
    exact h0_re.symm
  -- Step 3: Cauchy-Schwarz on L²(w dμ)
  let DH : (Fin (n + 1) → ℝ) → ℂ := fun θ => ∑ i, c i * (dH i θ : ℂ)
  rcases hF_bound with ⟨CF, hCF⟩
  have hCF_nn : 0 ≤ CF := (norm_nonneg _).trans (hCF 0)
  have hint_F_DH : Integrable (fun θ => (w θ : ℂ) * F θ * DH θ) μ := by
    have hsum : (fun θ => (w θ : ℂ) * F θ * DH θ) =
        fun θ => ∑ i, (w θ : ℂ) * F θ * (c i * (dH i θ : ℂ)) := by
      funext θ; simp only [DH, Finset.mul_sum]
    rw [hsum]
    refine integrable_finset_sum' _ _ fun i _ => ?_
    rcases hdH_bound i with ⟨CdHi, hCdHi⟩
    have hCdHi_nn : 0 ≤ CdHi := (abs_nonneg _).trans (hCdHi 0)
    refine Integrable.of_bound
      ((((Complex.continuous_ofReal.comp hw_cont).mul hF_cont).mul
        (continuous_const.mul (Complex.continuous_ofReal.comp (hdH_cont i))))).aestronglyMeasurable
      (Real.exp (β * CH) * CF * (‖c i‖ * CdHi)) (ae_of_all _ fun θ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos θ).le,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul (hw_bound θ) (hCF θ) (norm_nonneg _) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left (hCdHi θ) (norm_nonneg _)) (by positivity) (by positivity)
  have hLHS_eq : ∫ θ, (w θ : ℂ) * ∑ i, c i * dF i θ ∂μ =
      β • ∫ θ, (w θ : ℂ) * F θ * DH θ ∂μ := by
    have hsum1 : (fun θ => (w θ : ℂ) * ∑ i, c i * dF i θ) =
        fun θ => ∑ i, c i * ((w θ : ℂ) * dF i θ) := by
      funext θ; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum1, integral_finset_sum' _ _ fun i _ => ?_]
    · simp_rw [integral_const_mul, hibp_F]
      have hsum2 : (fun θ => (w θ : ℂ) * F θ * DH θ) =
          fun θ => ∑ i, c i * ((w θ : ℂ) * F θ * (dH i θ : ℂ)) := by
        funext θ; simp only [DH, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum2, integral_finset_sum' _ _ fun i _ => ?_]
      · simp_rw [integral_const_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Complex.real_smul]; ring
      · rcases hdH_bound i with ⟨CdHi, hCdHi⟩
        have hCdHi_nn : 0 ≤ CdHi := (abs_nonneg _).trans (hCdHi 0)
        exact Integrable.of_bound
          ((continuous_const.mul (((Complex.continuous_ofReal.comp hw_cont).mul hF_cont).mul
            (Complex.continuous_ofReal.comp (hdH_cont i))))).aestronglyMeasurable
          (‖c i‖ * (Real.exp (β * CH) * CF * CdHi)) (ae_of_all _ fun θ => by
            simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos θ).le, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul (hw_bound θ) (hCF θ) (norm_nonneg _) (Real.exp_pos _).le)
                (hCdHi θ) (abs_nonneg _) (by positivity)) (norm_nonneg _))
    · rcases hdF_bound i with ⟨CdFi, hCdFi⟩
      exact Integrable.of_bound
        ((continuous_const.mul ((Complex.continuous_ofReal.comp hw_cont).mul (hdF_cont i)))).aestronglyMeasurable
        (‖c i‖ * (Real.exp (β * CH) * CdFi)) (ae_of_all _ fun θ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos θ).le]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hw_bound θ) (hCdFi θ) (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _))
  -- Cauchy-Schwarz via 0 ≤ ∫ w * ‖F - t * star(DH)‖^2 for real t
  have hCS : ‖∫ θ, (w θ : ℂ) * F θ * DH θ ∂μ‖ ^ 2 ≤
      (∫ θ, w θ * ‖F θ‖ ^ 2 ∂μ) * (∫ θ, w θ * ‖DH θ‖ ^ 2 ∂μ) := by
    let A : ℝ := ∫ θ, w θ * ‖F θ‖ ^ 2 ∂μ
    let B : ℝ := ∫ θ, w θ * ‖DH θ‖ ^ 2 ∂μ
    let I : ℂ := ∫ θ, (w θ : ℂ) * F θ * DH θ ∂μ
    have hA_nonneg : 0 ≤ A := integral_nonneg fun θ => mul_nonneg (hw_pos θ).le (sq_nonneg _)
    have hB_nonneg : 0 ≤ B := integral_nonneg fun θ => mul_nonneg (hw_pos θ).le (sq_nonneg _)
    have h_quad : ∀ t : ℝ, 0 ≤ A - 2 * t * ‖I‖ + t ^ 2 * B := by
      intro t
      by_cases hI0 : I = 0
      · simp only [hI0, norm_zero, mul_zero, sub_zero]
        exact add_nonneg hA_nonneg (mul_nonneg (sq_nonneg t) hB_nonneg)
      · let α : ℂ := (t : ℂ) * (star I / ‖I‖)
        have hα_norm : ‖α‖ = |t| := by
          simp [α, Complex.norm_real, div_self (norm_ne_zero_iff.mpr hI0)]
        have h_nonneg : 0 ≤ ∫ θ, w θ * ‖F θ - star α * star (DH θ)‖ ^ 2 ∂μ :=
          integral_nonneg fun θ => mul_nonneg (hw_pos θ).le (sq_nonneg _)
        have h_expand : ∀ θ, w θ * ‖F θ - star α * star (DH θ)‖ ^ 2 =
            w θ * ‖F θ‖ ^ 2 - 2 * ((α * ((w θ : ℂ) * F θ * DH θ)).re) +
              t ^ 2 * (w θ * ‖DH θ‖ ^ 2) := by
          intro θ
          have hnorm_sq : ‖F θ - star α * star (DH θ)‖ ^ 2 =
              ‖F θ‖ ^ 2 - 2 * (α * (F θ * DH θ)).re + t ^ 2 * ‖DH θ‖ ^ 2 := by
            have h1 : (‖F θ - star α * star (DH θ)‖ ^ 2 : ℝ) =
                Complex.normSq (F θ - star α * star (DH θ)) := by
              rw [Complex.normSq_eq_norm_sq]
            have h2 : Complex.normSq (F θ - star α * star (DH θ)) =
                Complex.normSq (F θ) - 2 * (α * (F θ * DH θ)).re +
                  Complex.normSq (star α * star (DH θ)) := by
              rw [Complex.normSq_sub]
              simp only [Complex.star_def, Complex.mul_re, Complex.mul_im,
                Complex.conj_re, Complex.conj_im]
              ring
            rw [h1, h2, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj,
              Complex.normSq_conj]
            simp_rw [Complex.normSq_eq_norm_sq]
            rw [hα_norm, sq_abs]
          rw [hnorm_sq]
          have hre : w θ * (α * (F θ * DH θ)).re = (α * ((w θ : ℂ) * F θ * DH θ)).re := by
            have : α * ((w θ : ℂ) * F θ * DH θ) = (w θ : ℂ) * (α * (F θ * DH θ)) := by ring
            rw [this, Complex.re_ofReal_mul]
          linarith
        have hF_sq_int : Integrable (fun θ => w θ * ‖F θ‖ ^ 2) μ :=
          Integrable.of_bound (hw_cont.mul (hF_cont.norm.pow 2)).aestronglyMeasurable
            (Real.exp (β * CH) * CF ^ 2) (ae_of_all _ fun θ => by
              rw [Real.norm_of_nonneg (mul_nonneg (hw_pos θ).le (sq_nonneg _))]
              exact mul_le_mul (hw_bound θ) (pow_le_pow_left₀ (norm_nonneg _) (hCF θ) 2)
                (sq_nonneg _) (Real.exp_pos _).le)
        have hDH_cont : Continuous DH :=
          continuous_finset_sum' _ _ fun i _ =>
            continuous_const.mul (Complex.continuous_ofReal.comp (hdH_cont i))
        have hDH_bound : ∃ CDH : ℝ, ∀ θ, ‖DH θ‖ ≤ CDH := by
          let CdH := fun i => (hdH_bound i).choose
          have hCdH : ∀ i θ, |dH i θ| ≤ CdH i := fun i => (hdH_bound i).choose_spec
          refine ⟨∑ i, ‖c i‖ * CdH i, fun θ => (norm_sum_le _ _).trans ?_⟩
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hCdH i θ) (norm_nonneg _)
        rcases hDH_bound with ⟨CDH, hCDH⟩
        have hDH_sq_int : Integrable (fun θ => w θ * ‖DH θ‖ ^ 2) μ :=
          Integrable.of_bound (hw_cont.mul (hDH_cont.norm.pow 2)).aestronglyMeasurable
            (Real.exp (β * CH) * CDH ^ 2) (ae_of_all _ fun θ => by
              rw [Real.norm_of_nonneg (mul_nonneg (hw_pos θ).le (sq_nonneg _))]
              exact mul_le_mul (hw_bound θ) (pow_le_pow_left₀ (norm_nonneg _) (hCDH θ) 2)
                (sq_nonneg _) (Real.exp_pos _).le)
        have hre_int : Integrable (fun θ => (α * ((w θ : ℂ) * F θ * DH θ)).re) μ :=
          (hint_F_DH.const_mul α).re
        have h_re_I : ∫ θ, (α * ((w θ : ℂ) * F θ * DH θ)).re ∂μ = t * ‖I‖ := by
          change ∫ θ, RCLike.re (α * ((w θ : ℂ) * F θ * DH θ)) ∂μ = t * ‖I‖
          rw [integral_re (hint_F_DH.const_mul α), integral_const_mul]
          have hαI : α * I = ((t * ‖I‖ : ℝ) : ℂ) := by
            simp only [α]
            have hmul : star I * I = ((‖I‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul']
              simp
            calc ((t : ℂ) * (star I / ↑‖I‖)) * I
                = (t : ℂ) * ((star I * I) / ↑‖I‖) := by ring
              _ = (t : ℂ) * (↑(‖I‖ ^ 2) / ↑‖I‖) := by rw [hmul]
              _ = ((t * ‖I‖ : ℝ) : ℂ) := by
                  push_cast
                  field_simp [norm_ne_zero_iff.mpr hI0]
          change (α * I).re = t * ‖I‖
          rw [hαI, Complex.ofReal_re]
        have h_int_nonneg : 0 ≤ ∫ θ, (w θ * ‖F θ‖ ^ 2 - 2 * (α * ((w θ : ℂ) * F θ * DH θ)).re +
            t ^ 2 * (w θ * ‖DH θ‖ ^ 2)) ∂μ := by
          simpa only [← h_expand] using h_nonneg
        have h_eq_int : ∫ θ, (w θ * ‖F θ‖ ^ 2 - 2 * (α * ((w θ : ℂ) * F θ * DH θ)).re +
            t ^ 2 * (w θ * ‖DH θ‖ ^ 2)) ∂μ = A - 2 * t * ‖I‖ + t ^ 2 * B := by
          have hi1 := integral_add (hF_sq_int.sub (hre_int.const_mul 2)) (hDH_sq_int.const_mul (t ^ 2))
          have hi2 := integral_sub hF_sq_int (hre_int.const_mul 2)
          change ∫ a, ((fun θ => w θ * ‖F θ‖ ^ 2) - fun x => 2 * (α * (↑(w x) * F x * DH x)).re) a +
              t ^ 2 * (w a * ‖DH a‖ ^ 2) ∂μ = _
          rw [hi1]
          dsimp only [Pi.sub_apply]
          rw [hi2, integral_const_mul, integral_const_mul, h_re_I]
          change A - 2 * (t * ‖I‖) + t ^ 2 * B = A - 2 * t * ‖I‖ + t ^ 2 * B
          ring
        linarith
    -- Conclude ‖I‖^2 ≤ A * B from quadratic nonnegativity
    by_cases hB0 : B = 0
    · have h2 : ∀ t : ℝ, 0 ≤ A - 2 * t * ‖I‖ := fun t => by simpa [hB0] using h_quad t
      by_contra! hlt
      have hI_ne : ‖I‖ ≠ 0 := fun h => by
        change A * B < ‖I‖ ^ 2 at hlt
        rw [h, hB0, mul_zero] at hlt
        norm_num at hlt
      have hI_pos : 0 < ‖I‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hI_ne)
      have := h2 ((A + 1) / (2 * ‖I‖))
      have hcalc : 2 * ((A + 1) / (2 * ‖I‖)) * ‖I‖ = A + 1 := by
        field_simp [hI_pos.ne']
      linarith
    · have hB_pos : 0 < B := lt_of_le_of_ne hB_nonneg (Ne.symm hB0)
      have hmin := h_quad (‖I‖ / B)
      have hcalc : A - 2 * (‖I‖ / B) * ‖I‖ + (‖I‖ / B) ^ 2 * B = A - ‖I‖ ^ 2 / B := by
        field_simp [hB_pos.ne']; ring
      rw [hcalc] at hmin
      have := mul_le_mul_of_nonneg_right hmin hB_pos.le
      rw [sub_mul, div_mul_cancel₀ _ hB_pos.ne', zero_mul] at this
      linarith
  -- Step 4: Identify ∫ w * ‖DH‖^2 with (1/β) * (∫ w * ∑ i, j, star(c i) * c j * ddH i j).re
  have hRHS_eq : β * ∫ θ, w θ * ‖DH θ‖ ^ 2 ∂μ =
      (∫ θ, (w θ : ℂ) * ∑ i, ∑ j, star (c i) * c j * (ddH i j θ : ℂ) ∂μ).re := by
    have hpt : ∀ θ, ((w θ * ‖DH θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, star (c i) * c j * ((w θ * (dH i θ * dH j θ) : ℝ) : ℂ) := by
      intro θ
      have hnorm : ((‖DH θ‖ ^ 2 : ℝ) : ℂ) = star (DH θ) * DH θ := by
        rw [Complex.star_def, Complex.conj_mul']
        simp
      rw [Complex.ofReal_mul, hnorm]
      simp only [DH, star_sum, star_mul']
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    have hint_dH_prod : ∀ i j : Fin (n + 1), Integrable (fun θ => w θ * (dH i θ * dH j θ)) μ := by
      intro i j
      rcases hdH_bound i with ⟨CdHi, hCdHi⟩
      have hCdHi_nn : 0 ≤ CdHi := (abs_nonneg _).trans (hCdHi 0)
      rcases hdH_bound j with ⟨CdHj, hCdHj⟩
      have hCdHj_nn : 0 ≤ CdHj := (abs_nonneg _).trans (hCdHj 0)
      exact Integrable.of_bound (hw_cont.mul ((hdH_cont i).mul (hdH_cont j))).aestronglyMeasurable
        (Real.exp (β * CH) * (CdHi * CdHj)) (ae_of_all _ fun θ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos θ), abs_mul]
          exact mul_le_mul (hw_bound θ)
            (mul_le_mul (hCdHi θ) (hCdHj θ) (abs_nonneg _) hCdHi_nn)
            (by positivity) (Real.exp_pos _).le)
    have hint_ddH : ∀ i j : Fin (n + 1), Integrable (fun θ => w θ * ddH i j θ) μ := by
      intro i j
      rcases hddH_bound i j with ⟨CddH, hCddH⟩
      exact Integrable.of_bound (hw_cont.mul (hddH_cont i j)).aestronglyMeasurable
        (Real.exp (β * CH) * CddH) (ae_of_all _ fun θ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos θ)]
          exact mul_le_mul (hw_bound θ) (hCddH θ) (abs_nonneg _) (Real.exp_pos _).le)
    have h_int_eq1 : ((∫ θ, w θ * ‖DH θ‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ∑ i, ∑ j, star (c i) * c j * ((∫ θ, w θ * (dH i θ * dH j θ) ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal (f := fun θ => w θ * ‖DH θ‖ ^ 2)]
      simp_rw [hpt]
      rw [integral_finset_sum' _ _ fun i _ => integrable_finset_sum' _ _ fun j _ =>
        ((hint_dH_prod i j).ofReal.const_mul _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum' _ _ fun j _ => (hint_dH_prod i j).ofReal.const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_complex_ofReal]
    have h_int_eq2 : ∫ θ, (w θ : ℂ) * ∑ i, ∑ j, star (c i) * c j * (ddH i j θ : ℂ) ∂μ =
        ∑ i, ∑ j, star (c i) * c j * ((∫ θ, w θ * ddH i j θ ∂μ : ℝ) : ℂ) := by
      have hsum : (fun θ => (w θ : ℂ) * ∑ i, ∑ j, star (c i) * c j * (ddH i j θ : ℂ)) =
          fun θ => ∑ i, ∑ j, star (c i) * c j * ((w θ * ddH i j θ : ℝ) : ℂ) := by
        funext θ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [hsum, integral_finset_sum' _ _ fun i _ => integrable_finset_sum' _ _ fun j _ =>
        (hint_ddH i j).ofReal.const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum' _ _ fun j _ => (hint_ddH i j).ofReal.const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_complex_ofReal]
    have h_lhs_c : (((β * ∫ θ, w θ * ‖DH θ‖ ^ 2 ∂μ : ℝ) : ℂ)) =
        ∫ θ, (w θ : ℂ) * ∑ i, ∑ j, star (c i) * c j * (ddH i j θ : ℂ) ∂μ := by
      rw [Complex.ofReal_mul, h_int_eq1, h_int_eq2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := congr_arg (fun r : ℝ => (r : ℂ)) (hibp_H i j)
      push_cast at this
      calc (β : ℂ) * (star (c i) * c j * ↑(∫ θ, w θ * (dH i θ * dH j θ) ∂μ))
          = star (c i) * c j * ((β : ℂ) * ↑(∫ θ, w θ * (dH i θ * dH j θ) ∂μ)) := by ring
        _ = star (c i) * c j * ↑(∫ θ, w θ * ddH i j θ ∂μ) := by rw [this]
    have h_re := congr_arg Complex.re h_lhs_c
    simpa using h_re
  -- Step 5: Assemble the Bogoliubov inequality
  have hZ_ne : Z ≠ 0 := hZ.ne'
  have hLHS_norm : ‖gibbsExpect H β (fun θ => ∑ i, c i * dF i θ)‖ ^ 2 =
      Z⁻¹ ^ 2 * β ^ 2 * ‖∫ θ, (w θ : ℂ) * F θ * DH θ ∂μ‖ ^ 2 := by
    simp only [gibbsExpect, Z, w]
    change ‖Z⁻¹ • ∫ θ, (w θ : ℂ) * ∑ i, c i * dF i θ ∂μ‖ ^ 2 = _
    rw [hLHS_eq, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZ.le),
      Real.norm_of_nonneg hβ.le]
    ring
  rw [hLHS_norm]
  calc Z⁻¹ ^ 2 * β ^ 2 * ‖∫ θ, (w θ : ℂ) * F θ * DH θ ∂μ‖ ^ 2
      ≤ Z⁻¹ ^ 2 * β ^ 2 * ((∫ θ, w θ * ‖F θ‖ ^ 2 ∂μ) * (∫ θ, w θ * ‖DH θ‖ ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = β * (Z⁻¹ * ∫ θ, w θ * ‖F θ‖ ^ 2 ∂μ) *
          (Z⁻¹ * (β * ∫ θ, w θ * ‖DH θ‖ ^ 2 ∂μ)) := by ring
    _ = β * gibbsExpect H β (fun θ => ‖F θ‖ ^ 2) *
          (gibbsExpect H β (fun θ => ∑ i, ∑ j, star (c i) * c j * (ddH i j θ : ℂ))).re := by
        rw [hRHS_eq]
        simp only [gibbsExpect, Z, w, smul_eq_mul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rfl

end Bogoliubov

/-! ## Finite-range `O(2)` / XY model and the infrared spin-wave bound -/

section XYModel

/-- Finite-range interaction coupling `J : (Fin d → ℤ) → ℝ` supported on `supp`. -/
structure FiniteRangeCoupling (d : ℕ) where
  supp : Finset (Fin d → ℤ)
  J : (Fin d → ℤ) → ℝ

/-- Equivalence between `d`-dimensional torus sites `Fin d → Fin L` and `Fin (L ^ d)`. -/
noncomputable def siteEquiv (d L : ℕ) : (Fin d → Fin L) ≃ Fin (L ^ d) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_fin])

/-- Torus translation `x + r (mod L)` on `Fin d → Fin L`. -/
def shiftSite {d L : ℕ} [NeZero L] (x : Fin d → Fin L) (r : Fin d → ℤ) : Fin d → Fin L :=
  fun μ =>
    ⟨(((x μ : ℤ) + r μ) % (L : ℤ)).toNat, by
      have hLpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr (NeZero.pos L)
      have hnonneg : 0 ≤ ((x μ : ℤ) + r μ) % (L : ℤ) := Int.emod_nonneg _ hLpos.ne'
      have hlt : ((x μ : ℤ) + r μ) % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos _ hLpos
      omega⟩

/-- XY / `O(2)` Hamiltonian on the `d`-dimensional discrete torus of side `L` with field `h`. -/
noncomputable def xyHamiltonian {d : ℕ} (C : FiniteRangeCoupling d) (L : ℕ) [NeZero L] (h : ℝ)
    (θ : Fin (L ^ d) → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
    C.J r * Real.cos (θ (siteEquiv d L x) - θ (siteEquiv d L (shiftSite x r))) -
    h * ∑ i : Fin (L ^ d), Real.cos (θ i)

/-- Magnetization per site `m_L(β, h)` for the XY model at inverse temperature `β` and field `h`. -/
noncomputable def xyMagnetization {d : ℕ} (C : FiniteRangeCoupling d) (L : ℕ) [NeZero L]
    (β h : ℝ) : ℝ :=
  gibbsExpect (xyHamiltonian C L h) β
    (fun θ => ((L ^ d : ℝ))⁻¹ * ∑ i : Fin (L ^ d), Real.cos (θ i))

/-- Spin-wave dispersion `ω_J(k) = ∑ r, |J(r)| (1 - cos(2π k·r / L))`. -/
noncomputable def couplingDispersion {d : ℕ} (C : FiniteRangeCoupling d) (L : ℕ)
    (k : Fin d → Fin L) : ℝ :=
  ∑ r ∈ C.supp, |C.J r| * (1 - Real.cos (2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L))

lemma couplingDispersion_nonneg {d : ℕ} (C : FiniteRangeCoupling d) (L : ℕ) (k : Fin d → Fin L) :
    0 ≤ couplingDispersion C L k := by
  refine Finset.sum_nonneg fun r _ => ?_
  exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (Real.cos_le_one _))

private lemma norm_exp_I_mul_ofReal' (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private noncomputable def fourierMode {d L : ℕ} (k x : Fin d → Fin L) : ℂ :=
  Complex.exp (Complex.I * ↑(2 * π * (∑ μ : Fin d, (k μ : ℝ) * (x μ : ℝ)) / L))

private lemma norm_fourierMode {d L : ℕ} (k x : Fin d → Fin L) :
    ‖fourierMode k x‖ = 1 := by
  unfold fourierMode
  exact norm_exp_I_mul_ofReal' _

private lemma fourierMode_shift {d L : ℕ} [NeZero L] (k x : Fin d → Fin L) (r : Fin d → ℤ) :
    fourierMode k (shiftSite x r) =
      fourierMode k x *
        Complex.exp (Complex.I * ↑(2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L)) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  have h_mod : ∀ μ : Fin d, ∃ q : ℤ,
      ((shiftSite x r μ : ℕ) : ℝ) = (x μ : ℝ) + (r μ : ℝ) - (q : ℝ) * L := by
    intro μ
    have hLℤ : (0 : ℤ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    have hnonneg : 0 ≤ ((x μ : ℤ) + r μ) % (L : ℤ) := Int.emod_nonneg _ hLℤ.ne'
    let q : ℤ := ((x μ : ℤ) + r μ) / (L : ℤ)
    refine ⟨q, ?_⟩
    have hdiv : ((x μ : ℤ) + r μ) % (L : ℤ) = (x μ : ℤ) + r μ - q * (L : ℤ) := by
      have := Int.emod_def ((x μ : ℤ) + r μ) (L : ℤ)
      rw [this]
      ring
    have hcoe : ((shiftSite x r μ : ℕ) : ℤ) = ((x μ : ℤ) + r μ) % (L : ℤ) := by
      simp only [shiftSite]
      exact Int.toNat_of_nonneg hnonneg
    rw [← Int.cast_natCast (R := ℝ), hcoe, hdiv]
    push_cast
    ring
  choose q hq using h_mod
  let Q : ℤ := ∑ μ : Fin d, (k μ : ℤ) * q μ
  have h_angle :
      2 * π * (∑ μ : Fin d, (k μ : ℝ) * (shiftSite x r μ : ℝ)) / L =
        2 * π * (∑ μ : Fin d, (k μ : ℝ) * (x μ : ℝ)) / L +
          2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L - (Q : ℝ) * (2 * π) := by
    have hsum : (∑ μ : Fin d, (k μ : ℝ) * (shiftSite x r μ : ℝ)) =
        (∑ μ : Fin d, (k μ : ℝ) * (x μ : ℝ)) + (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) -
          (Q : ℝ) * L := by
      simp only [Q, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hq μ]
      ring
    rw [hsum]
    field_simp [hLne]
  unfold fourierMode
  rw [h_angle]
  have h_per : Complex.exp (Complex.I * ↑(2 * π * (∑ μ : Fin d, (k μ : ℝ) * (x μ : ℝ)) / L +
      2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L - (Q : ℝ) * (2 * π))) =
      Complex.exp (Complex.I * ↑(2 * π * (∑ μ : Fin d, (k μ : ℝ) * (x μ : ℝ)) / L +
        2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L) + (-Q : ℤ) * (2 * π * Complex.I)) := by
    congr 1
    push_cast
    ring
  rw [h_per, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma fourierMode_orthog {d L : ℕ} [NeZero L] (x y : Fin d → Fin L) :
    (∑ k : Fin d → Fin L, fourierMode k x * star (fourierMode k y)) =
      if x = y then ((L ^ d : ℕ) : ℂ) else 0 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  have h1d : ∀ μ : Fin d,
      (∑ m : Fin L, Complex.exp (Complex.I * ↑(2 * π * (m : ℝ) * (x μ : ℝ) / L)) *
        star (Complex.exp (Complex.I * ↑(2 * π * (m : ℝ) * (y μ : ℝ) / L)))) =
        if x μ = y μ then (L : ℂ) else 0 := by
    intro μ
    let ζ : ℂ := Complex.exp (Complex.I * ↑(2 * π * ((x μ : ℝ) - (y μ : ℝ)) / L))
    have hterm : ∀ m : Fin L,
        Complex.exp (Complex.I * ↑(2 * π * (m : ℝ) * (x μ : ℝ) / L)) *
          star (Complex.exp (Complex.I * ↑(2 * π * (m : ℝ) * (y μ : ℝ) / L))) =
          ζ ^ (m : ℕ) := by
      intro m
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      dsimp only [ζ]
      rw [← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun m => ζ ^ m)]
    by_cases hxy : x μ = y μ
    · simp only [hxy, ↓reduceIte]
      have hζ1 : ζ = 1 := by
        simp only [ζ, hxy, sub_self, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero]
      simp [hζ1]
    · simp only [hxy, ↓reduceIte]
      have hζL : ζ ^ L = 1 := by
        simp only [ζ, ← Complex.exp_natCast_mul]
        have hLneC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
        have hexp : (L : ℂ) * (Complex.I * ↑(2 * π * ((x μ : ℝ) - (y μ : ℝ)) / L)) =
            (((x μ : ℤ) - (y μ : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
          push_cast [Int.cast_sub, Int.cast_natCast]
          field_simp [hLneC]
        rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
      have hζ_ne1 : ζ ≠ 1 := by
        intro hζ1
        have hangle : ∃ k : ℤ, 2 * π * ((x μ : ℝ) - (y μ : ℝ)) / L = k * (2 * π) := by
          rw [Complex.exp_eq_one_iff] at hζ1
          rcases hζ1 with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hk' : ((2 * π * ((x μ : ℝ) - (y μ : ℝ)) / L : ℝ) : ℂ) * Complex.I =
              ((k * (2 * π) : ℝ) : ℂ) * Complex.I := by
            push_cast at hk ⊢
            linear_combination hk
          exact Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hk')
        rcases hangle with ⟨k, hk⟩
        have hdiv : ((x μ : ℤ) - (y μ : ℤ)) = k * (L : ℤ) := by
          have h1 : ((x μ : ℝ) - (y μ : ℝ)) = (k : ℝ) * L := by
            have h2π : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
            rw [mul_div_assoc] at hk
            have hk' : 2 * π * (((x μ : ℝ) - (y μ : ℝ)) / L) = 2 * π * (k : ℝ) := by linarith
            have := mul_left_cancel₀ h2π hk'
            exact (div_eq_iff hLne).mp this
          exact_mod_cast h1
        have hlt1 : -(L : ℤ) < (x μ : ℤ) - (y μ : ℤ) := by omega
        have hlt2 : (x μ : ℤ) - (y μ : ℤ) < (L : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        subst hk0
        simp only [zero_mul, sub_eq_zero, Int.natCast_inj] at hdiv
        exact hxy (Fin.ext hdiv)
      have hgeom : (ζ - 1) * ∑ m ∈ Finset.range L, ζ ^ m = ζ ^ L - 1 := by
        simpa [mul_comm] using mul_geom_sum ζ L
      rw [hζL, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne1)
  have hprod : ∀ k : Fin d → Fin L,
      fourierMode k x * star (fourierMode k y) =
        ∏ μ : Fin d, (Complex.exp (Complex.I * ↑(2 * π * (k μ : ℝ) * (x μ : ℝ) / L)) *
          star (Complex.exp (Complex.I * ↑(2 * π * (k μ : ℝ) * (y μ : ℝ) / L)))) := by
    intro k
    unfold fourierMode
    rw [Finset.prod_mul_distrib]
    simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    push_cast
    simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    ring
  simp_rw [hprod]
  have hps := (Fintype.prod_sum (fun (μ : Fin d) (m : Fin L) =>
    Complex.exp (Complex.I * ↑(2 * π * (m : ℝ) * (x μ : ℝ) / L)) *
      star (Complex.exp (Complex.I * ↑(2 * π * (m : ℝ) * (y μ : ℝ) / L))))).symm
  rw [hps]
  simp_rw [h1d]
  by_cases hxy : x = y
  · simp only [hxy, ↓reduceIte, Finset.prod_const, Finset.card_fin, Nat.cast_pow]
  · simp only [hxy, ↓reduceIte]
    have hne : ∃ μ : Fin d, x μ ≠ y μ := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    rcases hne with ⟨μ, hμ⟩
    exact Finset.prod_eq_zero (Finset.mem_univ μ) (by simp [hμ])

private lemma discrete_parseval {d L : ℕ} [NeZero L] (θ : Fin (L ^ d) → ℝ) :
    (∑ k : Fin d → Fin L,
      ‖∑ i : Fin (L ^ d), star (fourierMode k ((siteEquiv d L).symm i)) *
        Complex.exp (Complex.I * (θ i : ℂ))‖ ^ 2) = ((L ^ d : ℝ) ^ 2) := by
  let e := siteEquiv d L
  let z : (Fin d → Fin L) → ℂ := fun x => Complex.exp (Complex.I * (θ (e x) : ℂ))
  have hz_norm : ∀ x, ‖z x‖ = 1 := fun x => Complex.norm_exp_I_mul_ofReal _
  have hnorm_sq : ∀ k : Fin d → Fin L,
      (‖∑ i : Fin (L ^ d), star (fourierMode k (e.symm i)) *
        Complex.exp (Complex.I * (θ i : ℂ))‖ ^ 2 : ℂ) =
        ∑ x : Fin d → Fin L, ∑ y : Fin d → Fin L,
          (fourierMode k x * star (fourierMode k y)) * (star (z x) * z y) := by
    intro k
    have hreindex : (∑ i : Fin (L ^ d), star (fourierMode k (e.symm i)) *
        Complex.exp (Complex.I * (θ i : ℂ))) =
        ∑ x : Fin d → Fin L, star (fourierMode k x) * z x := by
      rw [← Equiv.sum_comp e.symm]
      simp [z, e]
    rw [hreindex, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.star_def, map_mul, Complex.conj_conj]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have hsum_c : ((∑ k : Fin d → Fin L,
      ‖∑ i : Fin (L ^ d), star (fourierMode k (e.symm i)) *
        Complex.exp (Complex.I * (θ i : ℂ))‖ ^ 2 : ℝ) : ℂ) = (((L ^ d : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [hnorm_sq]
    rw [Finset.sum_comm]
    have h_inner : ∀ x : Fin d → Fin L,
        (∑ k : Fin d → Fin L, ∑ y : Fin d → Fin L,
          (fourierMode k x * star (fourierMode k y)) * (star (z x) * z y)) =
          ((L ^ d : ℕ) : ℂ) * (star (z x) * z x) := by
      intro x
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, fourierMode_orthog]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [h_inner]
    have hzz : ∀ x, star (z x) * z x = 1 := fun x => by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        hz_norm, one_pow, Complex.ofReal_one]
    simp only [hzz, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  exact Complex.ofReal_inj.mp hsum_c

/-- **Infrared / spin-wave bound** for the finite-range XY model on the `d`-dimensional torus:
`m_L(β, h)^2 * (|Λ_L|⁻¹ ∑_{k} (β * (ω_J(k) + h))⁻¹) ≤ 1`. -/
theorem xy_infrared_bound {d : ℕ} (C : FiniteRangeCoupling d) (L : ℕ) [NeZero L]
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    xyMagnetization C L β h ^ 2 *
      (((L ^ d : ℝ))⁻¹ * ∑ k : Fin d → Fin L, (β * (couplingDispersion C L k + h))⁻¹) ≤ 1 := by
  have hL_pos : 0 < L := NeZero.pos L
  have hN_pos : 0 < L ^ d := Nat.pow_pos hL_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
  let e := siteEquiv d L
  -- Transfer Hamiltonian to `Fin (n + 1) → ℝ` via `Fin.cast hn`
  let castN : Fin (n + 1) ≃ Fin (L ^ d) := (Fin.castOrderIso hn).toEquiv.symm
  let H : (Fin (n + 1) → ℝ) → ℝ := fun θ => xyHamiltonian C L h (θ ∘ castN.symm)
  let dH : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i θ =>
    (1 / 2 : ℝ) * ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
      C.J r * Real.sin (θ (castN.symm (e x)) - θ (castN.symm (e (shiftSite x r)))) *
        ((if castN.symm (e x) = i then (1 : ℝ) else 0) -
         (if castN.symm (e (shiftSite x r)) = i then (1 : ℝ) else 0)) +
    h * Real.sin (θ i)
  let ddH : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i j θ =>
    (1 / 2 : ℝ) * ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
      C.J r * Real.cos (θ (castN.symm (e x)) - θ (castN.symm (e (shiftSite x r)))) *
        ((if castN.symm (e x) = i then (1 : ℝ) else 0) -
         (if castN.symm (e (shiftSite x r)) = i then (1 : ℝ) else 0)) *
        ((if castN.symm (e x) = j then (1 : ℝ) else 0) -
         (if castN.symm (e (shiftSite x r)) = j then (1 : ℝ) else 0)) +
    (if i = j then h * Real.cos (θ i) else 0)
  have h_insert_deriv : ∀ (i a : Fin (n + 1)) (θ : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun s => (i.insertNth s θ : Fin (n + 1) → ℝ) a) (if a = i then 1 else 0) t := by
    intro i a θ t
    by_cases hai : a = i
    · subst hai
      simp only [↓reduceIte, Fin.insertNth_apply_same]
      exact hasDerivAt_id t
    · simp only [hai, ↓reduceIte]
      rcases Fin.exists_succAbove_eq hai with ⟨j, rfl⟩
      simp only [Fin.insertNth_apply_succAbove]
      exact hasDerivAt_const t _
  have hH_cont : Continuous H := by
    refine Continuous.sub ?_ ?_
    · refine continuous_const.mul (continuous_finset_sum' _ _ fun x _ =>
        continuous_finset_sum' _ _ fun r _ => continuous_const.mul (Real.continuous_cos.comp
          ((continuous_apply (castN.symm (e x))).sub
           (continuous_apply (castN.symm (e (shiftSite x r)))))))
    · refine continuous_const.mul (continuous_finset_sum' _ _ fun i _ =>
        Real.continuous_cos.comp (continuous_apply (castN.symm i)))
  have hH_bound : ∃ M : ℝ, ∀ θ, |H θ| ≤ M := by
    refine ⟨(1 / 2 : ℝ) * (L ^ d : ℝ) * (∑ r ∈ C.supp, |C.J r|) + |h| * (L ^ d : ℝ), fun θ => ?_⟩
    unfold H xyHamiltonian
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ x : Fin d → Fin L, |∑ r ∈ C.supp,
            C.J r * Real.cos (θ (castN.symm (e x)) - θ (castN.symm (e (shiftSite x r))))|
          ≤ ∑ _x : Fin d → Fin L, ∑ r ∈ C.supp, |C.J r| := by
              refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun r _ => ?_)
              rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        _ = (L ^ d : ℝ) * ∑ r ∈ C.supp, |C.J r| := by
              simp [Finset.sum_const, Fintype.card_fin]
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin (L ^ d), |Real.cos (θ (castN.symm i))|
          ≤ ∑ _i : Fin (L ^ d), (1 : ℝ) := Finset.sum_le_sum fun i _ => Real.abs_cos_le_one _
        _ = (L ^ d : ℝ) := by simp
  have hdH_cont : ∀ i, Continuous (dH i) := fun i => by
    refine Continuous.add ?_ (continuous_const.mul (Real.continuous_sin.comp (continuous_apply i)))
    refine continuous_const.mul (continuous_finset_sum' _ _ fun x _ =>
      continuous_finset_sum' _ _ fun r _ =>
        (continuous_const.mul (Real.continuous_sin.comp
          ((continuous_apply (castN.symm (e x))).sub
           (continuous_apply (castN.symm (e (shiftSite x r))))))).mul continuous_const)
  have hdH_bound : ∀ i, ∃ M : ℝ, ∀ θ, |dH i θ| ≤ M := fun i => by
    refine ⟨(1 / 2 : ℝ) * (L ^ d : ℝ) * (∑ r ∈ C.supp, |C.J r| * 2) + |h|, fun θ => ?_⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ x : Fin d → Fin L, |∑ r ∈ C.supp, C.J r * Real.sin _ * _|
          ≤ ∑ _x : Fin d → Fin L, ∑ r ∈ C.supp, |C.J r| * 2 := by
              refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun r _ => ?_)
              rw [abs_mul, abs_mul]
              refine mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
                ?_ (abs_nonneg _) (abs_nonneg _)
              refine (abs_sub _ _).trans ?_
              split_ifs <;> norm_num
        _ = (L ^ d : ℝ) * ∑ r ∈ C.supp, |C.J r| * 2 := by
              simp [Finset.sum_const, Fintype.card_fin]
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hdH_deriv : ∀ (i : Fin (n + 1)) (θ : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun s => H (i.insertNth s θ)) (dH i (i.insertNth t θ)) t := by
    intro i θ t
    have h1 : HasDerivAt (fun s => -(1 / 2 : ℝ) * ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
        C.J r * Real.cos ((i.insertNth s θ : Fin (n + 1) → ℝ) (castN.symm (e x)) -
          (i.insertNth s θ : Fin (n + 1) → ℝ) (castN.symm (e (shiftSite x r)))))
        ((1 / 2 : ℝ) * ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
          C.J r * Real.sin ((i.insertNth t θ : Fin (n + 1) → ℝ) (castN.symm (e x)) -
            (i.insertNth t θ : Fin (n + 1) → ℝ) (castN.symm (e (shiftSite x r)))) *
          ((if castN.symm (e x) = i then (1 : ℝ) else 0) -
           (if castN.symm (e (shiftSite x r)) = i then (1 : ℝ) else 0))) t := by
      have hsum : HasDerivAt (fun s => ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
          C.J r * Real.cos ((i.insertNth s θ : Fin (n + 1) → ℝ) (castN.symm (e x)) -
            (i.insertNth s θ : Fin (n + 1) → ℝ) (castN.symm (e (shiftSite x r)))))
          (∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
            C.J r * (-Real.sin ((i.insertNth t θ : Fin (n + 1) → ℝ) (castN.symm (e x)) -
              (i.insertNth t θ : Fin (n + 1) → ℝ) (castN.symm (e (shiftSite x r)))) *
            ((if castN.symm (e x) = i then (1 : ℝ) else 0) -
             (if castN.symm (e (shiftSite x r)) = i then (1 : ℝ) else 0)))) t := by
        refine HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun r _ => ?_
        exact ((Real.hasDerivAt_cos _).comp t
          ((h_insert_deriv i (castN.symm (e x)) θ t).sub
           (h_insert_deriv i (castN.symm (e (shiftSite x r))) θ t))).const_mul (C.J r)
      refine (hsum.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    have h2 : HasDerivAt (fun s => h * ∑ j : Fin (L ^ d),
        Real.cos ((i.insertNth s θ : Fin (n + 1) → ℝ) (castN.symm j)))
        (-h * Real.sin ((i.insertNth t θ : Fin (n + 1) → ℝ) i)) t := by
      have hsum : HasDerivAt (fun s => ∑ j : Fin (L ^ d),
          Real.cos ((i.insertNth s θ : Fin (n + 1) → ℝ) (castN.symm j)))
          (∑ j : Fin (L ^ d), -Real.sin ((i.insertNth t θ : Fin (n + 1) → ℝ) (castN.symm j)) *
            (if castN.symm j = i then (1 : ℝ) else 0)) t :=
        HasDerivAt.fun_sum fun j _ =>
          (Real.hasDerivAt_cos _).comp t (h_insert_deriv i (castN.symm j) θ t)
      have hsum_eq : (∑ j : Fin (L ^ d), -Real.sin ((i.insertNth t θ : Fin (n + 1) → ℝ) (castN.symm j)) *
          (if castN.symm j = i then (1 : ℝ) else 0)) =
          -Real.sin ((i.insertNth t θ : Fin (n + 1) → ℝ) i) := by
        rw [← Equiv.sum_comp castN]
        simp
      rw [hsum_eq] at hsum
      convert hsum.const_mul h using 1
      ring
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [dH]
    ring
  have hH_per : ∀ (i : Fin (n + 1)) (θ : Fin n → ℝ),
      H (i.insertNth (2 * π) θ) = H (i.insertNth 0 θ) := by
    intro i θ
    have hcos : ∀ a b : Fin (n + 1),
        Real.cos ((i.insertNth (2 * π) θ : Fin (n + 1) → ℝ) a -
          (i.insertNth (2 * π) θ : Fin (n + 1) → ℝ) b) =
          Real.cos ((i.insertNth 0 θ : Fin (n + 1) → ℝ) a -
            (i.insertNth 0 θ : Fin (n + 1) → ℝ) b) := by
      intro a b
      by_cases ha : a = i <;> by_cases hb : b = i
      · simp [ha, hb]
      · rcases Fin.exists_succAbove_eq hb with ⟨jb, rfl⟩
        simp [ha]
      · rcases Fin.exists_succAbove_eq ha with ⟨ja, rfl⟩
        subst hb
        simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        have : θ ja - 2 * π = (θ ja - 0) - 2 * π := by ring
        rw [this, Real.cos_sub_two_pi]
      · rcases Fin.exists_succAbove_eq ha with ⟨ja, rfl⟩
        rcases Fin.exists_succAbove_eq hb with ⟨jb, rfl⟩
        simp
    have hcos1 : ∀ j : Fin (L ^ d),
        Real.cos ((i.insertNth (2 * π) θ : Fin (n + 1) → ℝ) (castN.symm j)) =
          Real.cos ((i.insertNth 0 θ : Fin (n + 1) → ℝ) (castN.symm j)) := by
      intro j
      by_cases hj : castN.symm j = i
      · simp [hj]
      · rcases Fin.exists_succAbove_eq hj with ⟨jj, hjj⟩
        rw [← hjj]
        simp
    unfold H xyHamiltonian
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
      simp only [Function.comp_apply]
      rw [hcos]
    · congr 1
      exact Finset.sum_congr rfl fun j _ => hcos1 j
  have hddH_cont : ∀ i j, Continuous (ddH i j) := fun i j => by
    refine Continuous.add ?_ ?_
    · refine continuous_const.mul (continuous_finset_sum' _ _ fun x _ =>
        continuous_finset_sum' _ _ fun r _ =>
          ((continuous_const.mul (Real.continuous_cos.comp
            ((continuous_apply (castN.symm (e x))).sub
             (continuous_apply (castN.symm (e (shiftSite x r))))))).mul
            continuous_const).mul continuous_const)
    · split_ifs
      · exact continuous_const.mul (Real.continuous_cos.comp (continuous_apply i))
      · exact continuous_const
  have hddH_bound : ∀ i j, ∃ M : ℝ, ∀ θ, |ddH i j θ| ≤ M := fun i j => by
    refine ⟨(1 / 2 : ℝ) * (L ^ d : ℝ) * (∑ r ∈ C.supp, |C.J r| * 4) + |h|, fun θ => ?_⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ x : Fin d → Fin L, |∑ r ∈ C.supp, C.J r * Real.cos _ * _ * _|
          ≤ ∑ _x : Fin d → Fin L, ∑ r ∈ C.supp, |C.J r| * 4 := by
              refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun r _ => ?_)
              rw [abs_mul, abs_mul, abs_mul]
              have hc1 : |(if castN.symm (e x) = i then (1 : ℝ) else 0) -
                  (if castN.symm (e (shiftSite x r)) = i then (1 : ℝ) else 0)| ≤ 2 :=
                (abs_sub _ _).trans (by split_ifs <;> norm_num)
              have hc2 : |(if castN.symm (e x) = j then (1 : ℝ) else 0) -
                  (if castN.symm (e (shiftSite x r)) = j then (1 : ℝ) else 0)| ≤ 2 :=
                (abs_sub _ _).trans (by split_ifs <;> norm_num)
              calc |C.J r| * |Real.cos _| * |_ - _| * |_ - _|
                  ≤ |C.J r| * 1 * 2 * 2 := by
                      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
                        (Real.abs_cos_le_one _) (abs_nonneg (C.J r))) hc1 (abs_nonneg _)
                        (mul_nonneg (abs_nonneg _) zero_le_one))
                        hc2 (abs_nonneg _) (by positivity)
                _ = |C.J r| * 4 := by ring
        _ = (L ^ d : ℝ) * ∑ r ∈ C.supp, |C.J r| * 4 := by
              simp [Finset.sum_const, Fintype.card_fin]
    · split_ifs
      · rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      · simp
  have hddH_deriv : ∀ (i j : Fin (n + 1)) (θ : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun s => dH j (i.insertNth s θ)) (ddH i j (i.insertNth t θ)) t := by
    intro i j θ t
    have h1 : HasDerivAt (fun s => (1 / 2 : ℝ) * ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
          C.J r * Real.sin ((i.insertNth s θ : Fin (n + 1) → ℝ) (castN.symm (e x)) -
            (i.insertNth s θ : Fin (n + 1) → ℝ) (castN.symm (e (shiftSite x r)))) *
          ((if castN.symm (e x) = j then (1 : ℝ) else 0) -
           (if castN.symm (e (shiftSite x r)) = j then (1 : ℝ) else 0)))
        ((1 / 2 : ℝ) * ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
          C.J r * Real.cos ((i.insertNth t θ : Fin (n + 1) → ℝ) (castN.symm (e x)) -
            (i.insertNth t θ : Fin (n + 1) → ℝ) (castN.symm (e (shiftSite x r)))) *
          ((if castN.symm (e x) = i then (1 : ℝ) else 0) -
           (if castN.symm (e (shiftSite x r)) = i then (1 : ℝ) else 0)) *
          ((if castN.symm (e x) = j then (1 : ℝ) else 0) -
           (if castN.symm (e (shiftSite x r)) = j then (1 : ℝ) else 0))) t := by
      have hsum : HasDerivAt (fun s => ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
          C.J r * Real.sin ((i.insertNth s θ : Fin (n + 1) → ℝ) (castN.symm (e x)) -
            (i.insertNth s θ : Fin (n + 1) → ℝ) (castN.symm (e (shiftSite x r)))) *
          ((if castN.symm (e x) = j then (1 : ℝ) else 0) -
           (if castN.symm (e (shiftSite x r)) = j then (1 : ℝ) else 0)))
          (∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
            C.J r * (Real.cos ((i.insertNth t θ : Fin (n + 1) → ℝ) (castN.symm (e x)) -
              (i.insertNth t θ : Fin (n + 1) → ℝ) (castN.symm (e (shiftSite x r)))) *
            ((if castN.symm (e x) = i then (1 : ℝ) else 0) -
             (if castN.symm (e (shiftSite x r)) = i then (1 : ℝ) else 0))) *
            ((if castN.symm (e x) = j then (1 : ℝ) else 0) -
             (if castN.symm (e (shiftSite x r)) = j then (1 : ℝ) else 0))) t := by
        refine HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun r _ => ?_
        exact (((Real.hasDerivAt_sin _).comp t
          ((h_insert_deriv i (castN.symm (e x)) θ t).sub
           (h_insert_deriv i (castN.symm (e (shiftSite x r))) θ t))).const_mul (C.J r)).mul_const _
      refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    have h2 : HasDerivAt (fun s => h * Real.sin ((i.insertNth s θ : Fin (n + 1) → ℝ) j))
        (if i = j then h * Real.cos ((i.insertNth t θ : Fin (n + 1) → ℝ) i) else 0) t := by
      by_cases hij : i = j
      · subst hij
        simpa using ((Real.hasDerivAt_sin _).comp t (h_insert_deriv i i θ t)).const_mul h
      · have hij' : j ≠ i := Ne.symm hij
        simp only [hij, ↓reduceIte]
        rcases Fin.exists_succAbove_eq hij' with ⟨jj, rfl⟩
        simpa using hasDerivAt_const t (h * Real.sin (θ jj))
    exact h1.add h2
  have hdH_per : ∀ (i j : Fin (n + 1)) (θ : Fin n → ℝ),
      dH j (i.insertNth (2 * π) θ) = dH j (i.insertNth 0 θ) := by
    intro i j θ
    have hsin : ∀ a b : Fin (n + 1),
        Real.sin ((i.insertNth (2 * π) θ : Fin (n + 1) → ℝ) a -
          (i.insertNth (2 * π) θ : Fin (n + 1) → ℝ) b) =
          Real.sin ((i.insertNth 0 θ : Fin (n + 1) → ℝ) a -
            (i.insertNth 0 θ : Fin (n + 1) → ℝ) b) := by
      intro a b
      by_cases ha : a = i <;> by_cases hb : b = i
      · simp [ha, hb]
      · rcases Fin.exists_succAbove_eq hb with ⟨jb, rfl⟩
        simp [ha]
      · rcases Fin.exists_succAbove_eq ha with ⟨ja, rfl⟩
        subst hb
        simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        have : θ ja - 2 * π = (θ ja - 0) - 2 * π := by ring
        rw [this, Real.sin_sub_two_pi]
      · rcases Fin.exists_succAbove_eq ha with ⟨ja, rfl⟩
        rcases Fin.exists_succAbove_eq hb with ⟨jb, rfl⟩
        simp
    have hsin1 : Real.sin ((i.insertNth (2 * π) θ : Fin (n + 1) → ℝ) j) =
        Real.sin ((i.insertNth 0 θ : Fin (n + 1) → ℝ) j) := by
      by_cases hj : j = i
      · simp [hj]
      · rcases Fin.exists_succAbove_eq hj with ⟨jj, rfl⟩
        simp
    dsimp only [dH]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
      rw [hsin]
    · rw [hsin1]
  -- Now apply Bogoliubov's inequality for each wavevector `k : Fin d → Fin L`
  have h_mode_bound : ∀ k : Fin d → Fin L,
      ((L ^ d : ℝ) ^ 2) * xyMagnetization C L β h ^ 2 ≤
        β * (gibbsExpect H β (fun θ =>
          ‖∑ i : Fin (n + 1), star (fourierMode k (e.symm (castN i))) *
            Complex.exp (Complex.I * (θ i : ℂ))‖ ^ 2)) *
          ((L ^ d : ℝ) * (couplingDispersion C L k + h)) := by
    intro k
    let c : Fin (n + 1) → ℂ := fun i => fourierMode k (e.symm (castN i))
    let F : (Fin (n + 1) → ℝ) → ℂ := fun θ =>
      ∑ j : Fin (n + 1), star (c j) * Complex.exp (Complex.I * (θ j : ℂ))
    let dF : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℂ := fun i θ =>
      star (c i) * Complex.I * Complex.exp (Complex.I * (θ i : ℂ))
    have hF_cont : Continuous F := continuous_finset_sum' _ _ fun j _ =>
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply j))))
    have hF_bound : ∃ M : ℝ, ∀ θ, ‖F θ‖ ≤ M := by
      refine ⟨(L ^ d : ℝ), fun θ => ?_⟩
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      calc ∑ j : Fin (n + 1), ‖star (c j) * Complex.exp (Complex.I * (θ j : ℂ))‖
          = ∑ _j : Fin (n + 1), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_mul, norm_star, norm_fourierMode, norm_exp_I_mul_ofReal', mul_one]
        _ = (L ^ d : ℝ) := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
              norm_cast
              exact hn.symm
    have hdF_cont : ∀ i, Continuous (dF i) := fun i =>
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply i))))
    have hdF_bound : ∀ i, ∃ M : ℝ, ∀ θ, ‖dF i θ‖ ≤ M := fun i =>
      ⟨1, fun θ => by
        simp only [dF, c, norm_mul, norm_star, norm_fourierMode, Complex.norm_I,
          norm_exp_I_mul_ofReal', mul_one, le_refl]⟩
    have hdF_deriv : ∀ (i : Fin (n + 1)) (θ : Fin n → ℝ) (t : ℝ),
        HasDerivAt (fun s => F (i.insertNth s θ)) (dF i (i.insertNth t θ)) t := by
      intro i θ t
      have hterm : ∀ j : Fin (n + 1),
          HasDerivAt (fun s => star (c j) *
              Complex.exp (Complex.I * ((i.insertNth s θ : Fin (n + 1) → ℝ) j : ℂ)))
            (if j = i then star (c i) * Complex.I *
              Complex.exp (Complex.I * ((i.insertNth t θ : Fin (n + 1) → ℝ) i : ℂ))
              else 0) t := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [↓reduceIte, Fin.insertNth_apply_same]
          have hlin : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
          convert (hlin.cexp).const_mul (star (c j)) using 1
          ring
        · simp only [hj, ↓reduceIte]
          rcases Fin.exists_succAbove_eq hj with ⟨jj, rfl⟩
          simp only [Fin.insertNth_apply_succAbove]
          exact hasDerivAt_const t _
      convert HasDerivAt.fun_sum fun j _ => hterm j using 1
      simp [dF]
    have hF_per : ∀ (i : Fin (n + 1)) (θ : Fin n → ℝ),
        F (i.insertNth (2 * π) θ) = F (i.insertNth 0 θ) := by
      intro i θ
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj
        simp only [Fin.insertNth_apply_same, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        have : Complex.I * ↑(2 * π) = (1 : ℤ) * (2 * π * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      · rcases Fin.exists_succAbove_eq hj with ⟨jj, rfl⟩
        simp
    have hbog := bogoliubov_inequality H hH_cont hH_bound dH hdH_cont hdH_bound hdH_deriv hH_per
      ddH hddH_cont hddH_bound hddH_deriv hdH_per F hF_cont hF_bound dF hdF_cont hdF_bound
      hdF_deriv hF_per c hβ
    -- Relate LHS of `hbog` to `xyMagnetization`
    have hc_norm : ∀ i, ‖c i‖ = 1 := fun i => norm_fourierMode k _
    have h_DF_pt : ∀ θ : Fin (n + 1) → ℝ,
        (∑ i : Fin (n + 1), c i * dF i θ) =
          Complex.I * ∑ i : Fin (n + 1), Complex.exp (Complex.I * (θ i : ℂ)) := by
      intro θ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcc : c i * star (c i) = 1 := by
        rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq, hc_norm, one_pow, Complex.ofReal_one]
      calc c i * (star (c i) * Complex.I * Complex.exp (Complex.I * (θ i : ℂ)))
          = (c i * star (c i)) * (Complex.I * Complex.exp (Complex.I * (θ i : ℂ))) := by ring
        _ = Complex.I * Complex.exp (Complex.I * (θ i : ℂ)) := by rw [hcc, one_mul]
    have h_LHS_ge : ((L ^ d : ℝ) ^ 2) * xyMagnetization C L β h ^ 2 ≤
        ‖gibbsExpect H β (fun θ => ∑ i, c i * dF i θ)‖ ^ 2 := by
      simp_rw [h_DF_pt]
      have h_int_re : (gibbsExpect H β (fun θ => Complex.I * ∑ i, Complex.exp (Complex.I * (θ i : ℂ)))) =
          Complex.I * gibbsExpect H β (fun θ => ∑ i, Complex.exp (Complex.I * (θ i : ℂ))) := by
        simp only [gibbsExpect, Complex.real_smul]
        have h_pull : (fun θ : Fin (n + 1) → ℝ =>
            (Real.exp (-β * H θ) : ℂ) * (Complex.I * ∑ i, Complex.exp (Complex.I * (θ i : ℂ)))) =
            fun θ => Complex.I * ((Real.exp (-β * H θ) : ℂ) * ∑ i, Complex.exp (Complex.I * (θ i : ℂ))) := by
          funext θ
          ring
        rw [h_pull, integral_const_mul]
        ring
      rw [h_int_re, norm_mul, Complex.norm_I, one_mul]
      have h_re_eq : (gibbsExpect H β (fun θ => ∑ i, Complex.exp (Complex.I * (θ i : ℂ)))).re =
          (L ^ d : ℝ) * xyMagnetization C L β h := by
        have hw_cont : Continuous (fun θ => Real.exp (-β * H θ)) :=
          Real.continuous_exp.comp (continuous_const.mul hH_cont)
        have h_sum_int : Integrable (fun θ => (Real.exp (-β * H θ) : ℂ) *
            ∑ i : Fin (n + 1), Complex.exp (Complex.I * (θ i : ℂ))) (torusMeasure (n + 1)) := by
          rcases hH_bound with ⟨CH, hCH⟩
          refine Integrable.of_bound
            (((Complex.continuous_ofReal.comp hw_cont).mul (continuous_finset_sum' _ _ fun i _ =>
              Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_apply i))))).aestronglyMeasurable)
            (Real.exp (β * CH) * (n + 1 : ℝ)) (ae_of_all _ fun θ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (norm_nonneg _) (Real.exp_pos _).le
          · have := le_abs_self (-β * H θ)
            rw [abs_mul, abs_neg, abs_of_pos hβ] at this
            exact this.trans (mul_le_mul_of_nonneg_left (hCH θ) hβ.le)
          · refine (norm_sum_le _ _).trans ?_
            simp
        simp only [gibbsExpect, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM h_sum_int]
        -- Compare `partitionFn H β` and `partitionFn (xyHamiltonian C L h) β` via `measurePreserving`
        let mp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) castN.symm)
            (torusMeasure (L ^ d)) (torusMeasure (n + 1)) :=
          MeasureTheory.measurePreserving_piCongrLeft
            (fun _ => volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) castN.symm
        have hZ_eq : partitionFn H β = partitionFn (xyHamiltonian C L h) β := by
          unfold partitionFn
          rw [← mp.integral_comp']
          refine integral_congr_ae (ae_of_all _ fun θ => ?_)
          simp only [H, MeasurableEquiv.coe_piCongrLeft]
          rfl
        have hnum_eq :
            (∫ θ, Complex.reCLM ((Real.exp (-β * H θ) : ℂ) *
              ∑ i : Fin (n + 1), Complex.exp (Complex.I * (θ i : ℂ))) ∂torusMeasure (n + 1)) =
            ∫ θ, Real.exp (-β * xyHamiltonian C L h θ) * ∑ i : Fin (L ^ d), Real.cos (θ i)
              ∂torusMeasure (L ^ d) := by
          rw [← mp.integral_comp']
          refine integral_congr_ae (ae_of_all _ fun θ => ?_)
          have hHθ : H (MeasurableEquiv.piCongrLeft (fun _ => ℝ) castN.symm θ) =
              xyHamiltonian C L h θ := by
            simp only [H, MeasurableEquiv.coe_piCongrLeft]
            rfl
          dsimp only
          rw [hHθ]
          simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
          congr 1
          rw [← Equiv.sum_comp castN]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]
          congr 1
        rw [hZ_eq, hnum_eq]
        unfold xyMagnetization gibbsExpect
        simp only [smul_eq_mul]
        have hNne : (L ^ d : ℝ) ≠ 0 := by positivity
        have h_pull : (fun θ : Fin (L ^ d) → ℝ => Real.exp (-β * xyHamiltonian C L h θ) *
            (((L ^ d : ℝ))⁻¹ * ∑ i : Fin (L ^ d), Real.cos (θ i))) =
            fun θ => ((L ^ d : ℝ))⁻¹ * (Real.exp (-β * xyHamiltonian C L h θ) *
              ∑ i : Fin (L ^ d), Real.cos (θ i)) := by
          funext θ; ring
        rw [h_pull, integral_const_mul]
        field_simp [hNne]
      have h_abs_le := Complex.abs_re_le_norm
        (gibbsExpect H β (fun θ => ∑ i, Complex.exp (Complex.I * (θ i : ℂ))))
      rw [h_re_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (L : ℝ) ^ d)] at h_abs_le
      have hsq : ((L ^ d : ℝ) * |xyMagnetization C L β h|) ^ 2 ≤
          ‖gibbsExpect H β (fun θ => ∑ i, Complex.exp (Complex.I * (θ i : ℂ)))‖ ^ 2 := by
        have hnn : 0 ≤ (L ^ d : ℝ) * |xyMagnetization C L β h| := by positivity
        nlinarith [hnn, norm_nonneg (gibbsExpect H β (fun θ => ∑ i, Complex.exp (Complex.I * (θ i : ℂ))))]
      calc ((L ^ d : ℝ) ^ 2) * xyMagnetization C L β h ^ 2
          = ((L ^ d : ℝ) * |xyMagnetization C L β h|) ^ 2 := by rw [mul_pow, sq_abs]
        _ ≤ _ := hsq
    -- Bound RHS of `hbog` by `(L ^ d : ℝ) * (couplingDispersion C L k + h)`
    have h_RHS_le : (gibbsExpect H β (fun θ => ∑ i, ∑ j, star (c i) * c j * (ddH i j θ : ℂ))).re ≤
        (L ^ d : ℝ) * (couplingDispersion C L k + h) := by
      have h_pt : ∀ θ : Fin (n + 1) → ℝ,
          (∑ i, ∑ j, star (c i) * c j * (ddH i j θ : ℂ)).re ≤
            (L ^ d : ℝ) * (couplingDispersion C L k + h) := by
        intro θ
        have h_eq : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), star (c i) * c j * (ddH i j θ : ℂ)) =
            (1 / 2 : ℂ) * ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
              ((C.J r * Real.cos (θ (castN.symm (e x)) - θ (castN.symm (e (shiftSite x r)))) : ℝ) : ℂ) *
                ((‖c (castN.symm (e x)) - c (castN.symm (e (shiftSite x r)))‖ ^ 2 : ℝ) : ℂ) +
            ∑ i : Fin (n + 1), ((h * Real.cos (θ i) : ℝ) : ℂ) := by
          have h_fact : ∀ a b : Fin (n + 1),
              (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), star (c i) * c j *
                ((((if a = i then (1 : ℝ) else 0) - (if b = i then (1 : ℝ) else 0)) *
                  ((if a = j then (1 : ℝ) else 0) - (if b = j then (1 : ℝ) else 0)) : ℝ) : ℂ)) =
                ((‖c a - c b‖ ^ 2 : ℝ) : ℂ) := by
            intro a b
            have h1 : (∑ i : Fin (n + 1), star (c i) *
                (((if a = i then (1 : ℝ) else 0) - (if b = i then (1 : ℝ) else 0) : ℝ) : ℂ)) =
                star (c a) - star (c b) := by
              simp_rw [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, apply_ite]
              simp
            have h2 : (∑ j : Fin (n + 1), c j *
                (((if a = j then (1 : ℝ) else 0) - (if b = j then (1 : ℝ) else 0) : ℝ) : ℂ)) =
                c a - c b := by
              simp_rw [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, apply_ite]
              simp
            calc ∑ i, ∑ j, star (c i) * c j *
                  ((((if a = i then (1 : ℝ) else 0) - (if b = i then (1 : ℝ) else 0)) *
                    ((if a = j then (1 : ℝ) else 0) - (if b = j then (1 : ℝ) else 0)) : ℝ) : ℂ)
                = (∑ i, star (c i) *
                    (((if a = i then (1 : ℝ) else 0) - (if b = i then (1 : ℝ) else 0) : ℝ) : ℂ)) *
                  (∑ j, c j *
                    (((if a = j then (1 : ℝ) else 0) - (if b = j then (1 : ℝ) else 0) : ℝ) : ℂ)) := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
              _ = star (c a - c b) * (c a - c b) := by rw [h1, h2, star_sub]
              _ = ((‖c a - c b‖ ^ 2 : ℝ) : ℂ) := by
                    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
                      Complex.normSq_eq_norm_sq]
          have h_split : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), star (c i) * c j * (ddH i j θ : ℂ)) =
              (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), star (c i) * c j *
                (((1 / 2 : ℝ) * ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
                  C.J r * Real.cos (θ (castN.symm (e x)) - θ (castN.symm (e (shiftSite x r)))) *
                    ((if castN.symm (e x) = i then (1 : ℝ) else 0) -
                     (if castN.symm (e (shiftSite x r)) = i then (1 : ℝ) else 0)) *
                    ((if castN.symm (e x) = j then (1 : ℝ) else 0) -
                     (if castN.symm (e (shiftSite x r)) = j then (1 : ℝ) else 0)) : ℝ) : ℂ)) +
              (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), star (c i) * c j *
                (((if i = j then h * Real.cos (θ i) else 0 : ℝ) : ℂ))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [ddH]
            push_cast
            ring
          rw [h_split]
          congr 1
          · have h_reord : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), star (c i) * c j *
                (((1 / 2 : ℝ) * ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
                  C.J r * Real.cos (θ (castN.symm (e x)) - θ (castN.symm (e (shiftSite x r)))) *
                    ((if castN.symm (e x) = i then (1 : ℝ) else 0) -
                     (if castN.symm (e (shiftSite x r)) = i then (1 : ℝ) else 0)) *
                    ((if castN.symm (e x) = j then (1 : ℝ) else 0) -
                     (if castN.symm (e (shiftSite x r)) = j then (1 : ℝ) else 0)) : ℝ) : ℂ)) =
                (1 / 2 : ℂ) * ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
                  ((C.J r * Real.cos (θ (castN.symm (e x)) - θ (castN.symm (e (shiftSite x r)))) : ℝ) : ℂ) *
                  (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), star (c i) * c j *
                    ((((if castN.symm (e x) = i then (1 : ℝ) else 0) -
                       (if castN.symm (e (shiftSite x r)) = i then (1 : ℝ) else 0)) *
                      ((if castN.symm (e x) = j then (1 : ℝ) else 0) -
                       (if castN.symm (e (shiftSite x r)) = j then (1 : ℝ) else 0)) : ℝ) : ℂ)) := by
              simp_rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
              conv_lhs =>
                arg 2; ext i
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              conv_lhs =>
                arg 2; ext i
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              push_cast
              ring
            rw [h_reord]
            congr 1
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
            rw [h_fact]
          · refine Finset.sum_congr rfl fun i _ => ?_
            have hdiag : (∑ j : Fin (n + 1), star (c i) * c j *
                (((if i = j then h * Real.cos (θ i) else 0 : ℝ) : ℂ))) =
                star (c i) * c i * ((h * Real.cos (θ i) : ℝ) : ℂ) := by
              simp [apply_ite]
            rw [hdiag]
            have hcc : star (c i) * c i = 1 := by
              rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
                hc_norm, one_pow, Complex.ofReal_one]
            rw [hcc, one_mul]
        rw [h_eq]
        have hdiff_norm : ∀ (x : Fin d → Fin L) (r : Fin d → ℤ),
            ‖c (castN.symm (e x)) - c (castN.symm (e (shiftSite x r)))‖ ^ 2 =
              2 * (1 - Real.cos (2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L)) := by
          intro x r
          have hc1 : c (castN.symm (e x)) = fourierMode k x := by simp [c]
          have hc2 : c (castN.symm (e (shiftSite x r))) =
              fourierMode k x * Complex.exp (Complex.I * ↑(2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L)) := by
            dsimp only [c]
            rw [castN.apply_symm_apply, e.symm_apply_apply]
            exact fourierMode_shift k x r
          rw [hc1, hc2]
          let α := 2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L
          have hfac : fourierMode k x - fourierMode k x * Complex.exp (Complex.I * ↑α) =
              fourierMode k x * (1 - Complex.exp (Complex.I * ↑α)) := by ring
          rw [hfac, norm_mul, norm_fourierMode, one_mul, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
          rw [mul_comm Complex.I ↑α, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
          have hcs := Real.cos_sq_add_sin_sq α
          nlinarith
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_sum]
        norm_num
        have h1 : (1 / 2 : ℝ) * ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
            C.J r * Real.cos (θ (castN.symm (e x)) - θ (castN.symm (e (shiftSite x r)))) *
              ‖c (castN.symm (e x)) - c (castN.symm (e (shiftSite x r)))‖ ^ 2 ≤
            (L ^ d : ℝ) * couplingDispersion C L k := by
          simp_rw [hdiff_norm]
          calc (1 / 2 : ℝ) * ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
                C.J r * Real.cos (θ (castN.symm (e x)) - θ (castN.symm (e (shiftSite x r)))) *
                  (2 * (1 - Real.cos (2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L)))
              = ∑ x : Fin d → Fin L, ∑ r ∈ C.supp,
                  C.J r * Real.cos (θ (castN.symm (e x)) - θ (castN.symm (e (shiftSite x r)))) *
                    (1 - Real.cos (2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r _ => by ring
            _ ≤ ∑ _x : Fin d → Fin L, couplingDispersion C L k := by
                  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun r _ => ?_
                  have hnn : 0 ≤ 1 - Real.cos (2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L) :=
                    sub_nonneg.mpr (Real.cos_le_one _)
                  have hJ : C.J r * Real.cos (θ (castN.symm (e x)) - θ (castN.symm (e (shiftSite x r)))) ≤ |C.J r| := by
                    calc C.J r * Real.cos _ ≤ |C.J r * Real.cos _| := le_abs_self _
                      _ = |C.J r| * |Real.cos _| := abs_mul _ _
                      _ ≤ |C.J r| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
                  exact mul_le_mul_of_nonneg_right hJ hnn
            _ = (L ^ d : ℝ) * couplingDispersion C L k := by
                  simp [Finset.sum_const, Fintype.card_fin]
        have h2 : ∑ i : Fin (n + 1), h * Real.cos (θ i) ≤ (L ^ d : ℝ) * h := by
          calc ∑ i : Fin (n + 1), h * Real.cos (θ i)
              ≤ ∑ _i : Fin (n + 1), h := Finset.sum_le_sum fun i _ =>
                  mul_le_of_le_one_right hh.le (Real.cos_le_one _)
            _ = (L ^ d : ℝ) * h := by
                  have hcard : ((n + 1 : ℕ) : ℝ) = (L : ℝ) ^ d := by
                    norm_cast
                    exact hn.symm
                  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                  rw [hcard]
        linarith
      -- Average `h_pt` over the Gibbs measure
      have h_int : Integrable (fun θ => (Real.exp (-β * H θ) : ℂ) *
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), star (c i) * c j * (ddH i j θ : ℂ))
          (torusMeasure (n + 1)) := by
        rcases hH_bound with ⟨CH, hCH⟩
        have hw_cont : Continuous (fun θ => Real.exp (-β * H θ)) :=
          Real.continuous_exp.comp (continuous_const.mul hH_cont)
        have hdd_cont : Continuous (fun θ => ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            star (c i) * c j * (ddH i j θ : ℂ)) :=
          continuous_finset_sum' _ _ fun i _ => continuous_finset_sum' _ _ fun j _ =>
            continuous_const.mul (Complex.continuous_ofReal.comp (hddH_cont i j))
        have hM : ∃ M : ℝ, ∀ θ, ‖∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            star (c i) * c j * (ddH i j θ : ℂ)‖ ≤ M := by
          choose Mdd hMdd using hddH_bound
          refine ⟨∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖star (c i)‖ * ‖c j‖ * Mdd i j, fun θ => ?_⟩
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hMdd i j θ) (by positivity)
        rcases hM with ⟨M, hM⟩
        refine Integrable.of_bound
          ((Complex.continuous_ofReal.comp hw_cont).mul hdd_cont).aestronglyMeasurable
          (Real.exp (β * CH) * M) (ae_of_all _ fun θ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hM θ) (norm_nonneg _) (Real.exp_pos _).le
        have := le_abs_self (-β * H θ)
        rw [abs_mul, abs_neg, abs_of_pos hβ] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hCH θ) hβ.le)
      have hZ_pos : 0 < partitionFn H β := partitionFn_pos H hH_cont hH_bound β
      simp only [gibbsExpect, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM h_int]
      simp only [Complex.reCLM_apply]
      have h_le_int : (∫ θ, ((Real.exp (-β * H θ) : ℂ) *
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), star (c i) * c j * (ddH i j θ : ℂ)).re
          ∂torusMeasure (n + 1)) ≤
          ∫ θ, Real.exp (-β * H θ) * ((L ^ d : ℝ) * (couplingDispersion C L k + h))
            ∂torusMeasure (n + 1) := by
        refine integral_mono_ae h_int.re ?_ (ae_of_all _ fun θ => ?_)
        · rcases hH_bound with ⟨CH, hCH⟩
          have hw_cont : Continuous (fun θ => Real.exp (-β * H θ)) :=
            Real.continuous_exp.comp (continuous_const.mul hH_cont)
          refine Integrable.of_bound (hw_cont.mul continuous_const).aestronglyMeasurable
            (Real.exp (β * CH) * |(L ^ d : ℝ) * (couplingDispersion C L k + h)|)
            (ae_of_all _ fun θ => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
          have := le_abs_self (-β * H θ)
          rw [abs_mul, abs_neg, abs_of_pos hβ] at this
          exact this.trans (mul_le_mul_of_nonneg_left (hCH θ) hβ.le)
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_le_mul_of_nonneg_left (h_pt θ) (Real.exp_pos _).le
      rw [integral_mul_const] at h_le_int
      calc (partitionFn H β)⁻¹ * ∫ θ, ((Real.exp (-β * H θ) : ℂ) *
            ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), star (c i) * c j * (ddH i j θ : ℂ)).re
            ∂torusMeasure (n + 1)
          ≤ (partitionFn H β)⁻¹ * (partitionFn H β * ((L ^ d : ℝ) * (couplingDispersion C L k + h))) :=
            mul_le_mul_of_nonneg_left h_le_int (inv_nonneg.mpr hZ_pos.le)
        _ = (L ^ d : ℝ) * (couplingDispersion C L k + h) := by
            field_simp [hZ_pos.ne']
    -- Combine `h_LHS_ge`, `hbog`, `h_RHS_le`
    have hF_sq_nn : 0 ≤ gibbsExpect H β (fun θ => ‖F θ‖ ^ 2) := by
      unfold gibbsExpect
      rw [smul_eq_mul]
      refine mul_nonneg (inv_nonneg.mpr (partitionFn_pos H hH_cont hH_bound β).le) ?_
      exact integral_nonneg fun θ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    calc ((L ^ d : ℝ) ^ 2) * xyMagnetization C L β h ^ 2
        ≤ ‖gibbsExpect H β (fun θ => ∑ i, c i * dF i θ)‖ ^ 2 := h_LHS_ge
      _ ≤ β * gibbsExpect H β (fun θ => ‖F θ‖ ^ 2) *
            (gibbsExpect H β (fun θ => ∑ i, ∑ j, star (c i) * c j * (ddH i j θ : ℂ))).re := hbog
      _ ≤ β * gibbsExpect H β (fun θ => ‖F θ‖ ^ 2) * ((L ^ d : ℝ) * (couplingDispersion C L k + h)) := by
            refine mul_le_mul_of_nonneg_left h_RHS_le (mul_nonneg hβ.le hF_sq_nn)
  -- Divide each mode bound by `β * (L ^ d) * (ω_J(k) + h)` and sum over `k`
  have h_sum_modes :
      (L ^ d : ℝ) * xyMagnetization C L β h ^ 2 *
        ∑ k : Fin d → Fin L, (β * (couplingDispersion C L k + h))⁻¹ ≤
        ∑ k : Fin d → Fin L, gibbsExpect H β (fun θ =>
          ‖∑ i : Fin (n + 1), star (fourierMode k (e.symm (castN i))) *
            Complex.exp (Complex.I * (θ i : ℂ))‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hdenom : 0 < β * (couplingDispersion C L k + h) :=
      mul_pos hβ (add_pos_of_nonneg_of_pos (couplingDispersion_nonneg C L k) hh)
    have hL_d_pos : (0 : ℝ) < (L : ℝ) ^ d := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hdenom]
    have hm := h_mode_bound k
    have hmul : ((L ^ d : ℝ) * xyMagnetization C L β h ^ 2) * (L ^ d : ℝ) =
        ((L ^ d : ℝ) ^ 2) * xyMagnetization C L β h ^ 2 := by ring
    nlinarith [hm, hL_d_pos]
  -- Evaluate the RHS sum using `discrete_parseval`
  have h_rhs_parseval :
      (∑ k : Fin d → Fin L, gibbsExpect H β (fun θ =>
        ‖∑ i : Fin (n + 1), star (fourierMode k (e.symm (castN i))) *
          Complex.exp (Complex.I * (θ i : ℂ))‖ ^ 2)) = (L ^ d : ℝ) ^ 2 := by
    have h_int_k : ∀ k : Fin d → Fin L, Integrable (fun θ => Real.exp (-β * H θ) *
        ‖∑ i : Fin (n + 1), star (fourierMode k (e.symm (castN i))) *
          Complex.exp (Complex.I * (θ i : ℂ))‖ ^ 2) (torusMeasure (n + 1)) := by
      intro k
      rcases hH_bound with ⟨CH, hCH⟩
      have hw_cont : Continuous (fun θ => Real.exp (-β * H θ)) :=
        Real.continuous_exp.comp (continuous_const.mul hH_cont)
      have hcont : Continuous (fun θ : Fin (n + 1) → ℝ =>
          ‖∑ i : Fin (n + 1), star (fourierMode k (e.symm (castN i))) *
            Complex.exp (Complex.I * (θ i : ℂ))‖ ^ 2) :=
        ((continuous_finset_sum' _ _ fun i _ => continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_apply i))))).norm).pow 2
      refine Integrable.of_bound (hw_cont.mul hcont).aestronglyMeasurable
        (Real.exp (β * CH) * (L ^ d : ℝ) ^ 2) (ae_of_all _ fun θ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (sq_nonneg _) (Real.exp_pos _).le
      · have := le_abs_self (-β * H θ)
        rw [abs_mul, abs_neg, abs_of_pos hβ] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hCH θ) hβ.le)
      · have hnorm : ‖∑ i : Fin (n + 1), star (fourierMode k (e.symm (castN i))) *
            Complex.exp (Complex.I * (θ i : ℂ))‖ ≤ (L ^ d : ℝ) := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          calc ∑ i : Fin (n + 1), ‖star (fourierMode k (e.symm (castN i))) *
                Complex.exp (Complex.I * (θ i : ℂ))‖
              = ∑ _i : Fin (n + 1), (1 : ℝ) := Finset.sum_congr rfl fun i _ => by
                  rw [norm_mul, norm_star, norm_fourierMode, norm_exp_I_mul_ofReal', mul_one]
            _ = (L ^ d : ℝ) := by
                  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
                  norm_cast
                  exact hn.symm
        nlinarith [norm_nonneg (∑ i : Fin (n + 1), star (fourierMode k (e.symm (castN i))) *
          Complex.exp (Complex.I * (θ i : ℂ)))]
    simp only [gibbsExpect, smul_eq_mul, ← Finset.mul_sum]
    rw [← integral_finset_sum' _ _ fun k _ => h_int_k k]
    have h_pt_parseval : ∀ θ : Fin (n + 1) → ℝ,
        (∑ k : Fin d → Fin L, Real.exp (-β * H θ) *
          ‖∑ i : Fin (n + 1), star (fourierMode k (e.symm (castN i))) *
            Complex.exp (Complex.I * (θ i : ℂ))‖ ^ 2) =
          Real.exp (-β * H θ) * ((L ^ d : ℝ) ^ 2) := by
      intro θ
      rw [← Finset.mul_sum]
      congr 1
      have h := discrete_parseval (θ ∘ castN.symm)
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      rw [← Equiv.sum_comp castN.symm]
      rfl
    simp_rw [h_pt_parseval, integral_mul_const]
    have hZ_pos : 0 < partitionFn H β := partitionFn_pos H hH_cont hH_bound β
    have hZ_eq : (∫ θ, Real.exp (-β * H θ) ∂torusMeasure (n + 1)) = partitionFn H β := rfl
    rw [hZ_eq]
    field_simp [hZ_pos.ne']
  rw [h_rhs_parseval] at h_sum_modes
  have hL_d_pos : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  calc xyMagnetization C L β h ^ 2 *
        (((L ^ d : ℝ))⁻¹ * ∑ k : Fin d → Fin L, (β * (couplingDispersion C L k + h))⁻¹)
      = ((L ^ d : ℝ) ^ 2)⁻¹ * ((L ^ d : ℝ) * xyMagnetization C L β h ^ 2 *
          ∑ k : Fin d → Fin L, (β * (couplingDispersion C L k + h))⁻¹) := by
          field_simp [hL_d_pos.ne']
    _ ≤ ((L ^ d : ℝ) ^ 2)⁻¹ * (L ^ d : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h_sum_modes (by positivity)
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hL_d_pos.ne')

end XYModel

/-! ## Mermin-Wagner theorem in dimensions `d = 1` and `d = 2` -/

section MerminWagner1D2D

private lemma one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hmono_sin : Monotone (fun t : ℝ => t - Real.sin t) :=
    monotone_of_hasDerivAt_nonneg (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      (fun t => sub_nonneg.mpr (Real.cos_le_one t))
  have hmono_sq : MonotoneOn (fun t : ℝ => t ^ 2 / 2 - (1 - Real.cos t)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_pow 2).div_const 2).sub (continuous_const.sub Real.continuous_cos) |>.continuousOn
    · exact (((differentiable_pow 2).div_const 2).sub
        (differentiable_const _ |>.sub Real.differentiable_cos)).differentiableOn
    · intro t ht
      have hderiv : HasDerivAt (fun s : ℝ => s ^ 2 / 2 - (1 - Real.cos s)) (t - Real.sin t) t := by
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        have h2 : HasDerivAt (fun s : ℝ => 1 - Real.cos s) (Real.sin t) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1
          ring
        exact h1.sub h2
      rw [hderiv.deriv]
      have ht0 : (0 : ℝ) ≤ t := interior_subset ht
      have h0 := hmono_sin ht0
      simpa using h0
  have h_abs := hmono_sq (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.cos_zero,
    sub_self] at h_abs
  rw [Real.cos_abs, sq_abs] at h_abs
  linarith

private noncomputable def couplingConstant {d : ℕ} (C : FiniteRangeCoupling d) : ℝ :=
  (1 / 2 : ℝ) * (2 * π) ^ 2 * (d : ℝ) * ∑ r ∈ C.supp, |C.J r| * ∑ μ : Fin d, (r μ : ℝ) ^ 2

private lemma couplingConstant_nonneg {d : ℕ} (C : FiniteRangeCoupling d) :
    0 ≤ couplingConstant C := by
  unfold couplingConstant
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => ?_)
  exact mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun μ _ => sq_nonneg _)

private lemma couplingDispersion_le {d : ℕ} (C : FiniteRangeCoupling d) (L : ℕ) [NeZero L]
    (k : Fin d → Fin L) :
    couplingDispersion C L k ≤
      couplingConstant C * ∑ μ : Fin d, ((k μ : ℝ) / L) ^ 2 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  unfold couplingDispersion couplingConstant
  have hterm : ∀ r ∈ C.supp,
      |C.J r| * (1 - Real.cos (2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L)) ≤
        (1 / 2 : ℝ) * (2 * π) ^ 2 * (d : ℝ) *
          (|C.J r| * ∑ μ : Fin d, (r μ : ℝ) ^ 2) * ∑ μ : Fin d, ((k μ : ℝ) / L) ^ 2 := by
    intro r _
    have h1 := one_sub_cos_le_sq_div_two (2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L)
    have h2 : (2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L) ^ 2 / 2 =
        (1 / 2 : ℝ) * (2 * π) ^ 2 * (∑ μ : Fin d, ((k μ : ℝ) / L) * (r μ : ℝ)) ^ 2 := by
      have hsum : (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L =
          ∑ μ : Fin d, ((k μ : ℝ) / L) * (r μ : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun μ _ => by ring
      rw [mul_div_assoc, hsum, mul_pow]
      ring
    have hcs : (∑ μ : Fin d, ((k μ : ℝ) / L) * (r μ : ℝ)) ^ 2 ≤
        (d : ℝ) * ∑ μ : Fin d, (((k μ : ℝ) / L) * (r μ : ℝ)) ^ 2 := by
      let f : Fin d → ℝ := fun μ => ((k μ : ℝ) / L) * (r μ : ℝ)
      have hnn : 0 ≤ ∑ μ : Fin d, ∑ ν : Fin d, (f μ - f ν) ^ 2 :=
        Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => sq_nonneg _
      have hexp : (∑ μ : Fin d, ∑ ν : Fin d, (f μ - f ν) ^ 2) =
          2 * (d : ℝ) * (∑ μ : Fin d, f μ ^ 2) - 2 * (∑ μ : Fin d, f μ) ^ 2 := by
        have hsq : ∀ μ ν : Fin d, (f μ - f ν) ^ 2 = f μ ^ 2 - 2 * (f μ * f ν) + f ν ^ 2 :=
          fun μ ν => by ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith
    have hprod : ∑ μ : Fin d, (((k μ : ℝ) / L) * (r μ : ℝ)) ^ 2 ≤
        (∑ μ : Fin d, (r μ : ℝ) ^ 2) * ∑ μ : Fin d, ((k μ : ℝ) / L) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun μ _ => ?_
      rw [Finset.mul_sum]
      have hsingle : (((k μ : ℝ) / L) * (r μ : ℝ)) ^ 2 =
          (r μ : ℝ) ^ 2 * ((k μ : ℝ) / L) ^ 2 := by ring
      rw [hsingle]
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun ν => (r μ : ℝ) ^ 2 * ((k ν : ℝ) / L) ^ 2)
        (fun ν _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ μ)
    have hle : 1 - Real.cos (2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L) ≤
        (1 / 2 : ℝ) * (2 * π) ^ 2 * (d : ℝ) *
          (∑ μ : Fin d, (r μ : ℝ) ^ 2) * ∑ μ : Fin d, ((k μ : ℝ) / L) ^ 2 := by
      calc 1 - Real.cos (2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L)
          ≤ (2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L) ^ 2 / 2 := h1
        _ = (1 / 2 : ℝ) * (2 * π) ^ 2 * (∑ μ : Fin d, ((k μ : ℝ) / L) * (r μ : ℝ)) ^ 2 := h2
        _ ≤ (1 / 2 : ℝ) * (2 * π) ^ 2 * ((d : ℝ) * ∑ μ : Fin d, (((k μ : ℝ) / L) * (r μ : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ (1 / 2 : ℝ) * (2 * π) ^ 2 *
              ((d : ℝ) * ((∑ μ : Fin d, (r μ : ℝ) ^ 2) * ∑ μ : Fin d, ((k μ : ℝ) / L) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg d))
              (by positivity)
        _ = _ := by ring
    calc |C.J r| * (1 - Real.cos (2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L))
        ≤ |C.J r| * ((1 / 2 : ℝ) * (2 * π) ^ 2 * (d : ℝ) *
            (∑ μ : Fin d, (r μ : ℝ) ^ 2) * ∑ μ : Fin d, ((k μ : ℝ) / L) ^ 2) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = _ := by ring
  calc ∑ r ∈ C.supp, |C.J r| * (1 - Real.cos (2 * π * (∑ μ : Fin d, (k μ : ℝ) * (r μ : ℝ)) / L))
      ≤ ∑ r ∈ C.supp, (1 / 2 : ℝ) * (2 * π) ^ 2 * (d : ℝ) *
          (|C.J r| * ∑ μ : Fin d, (r μ : ℝ) ^ 2) * ∑ μ : Fin d, ((k μ : ℝ) / L) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = ((1 / 2 : ℝ) * (2 * π) ^ 2 * (d : ℝ) * ∑ r ∈ C.supp, |C.J r| * ∑ μ : Fin d, (r μ : ℝ) ^ 2) *
          ∑ μ : Fin d, ((k μ : ℝ) / L) ^ 2 := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm

/-- **Mermin-Wagner theorem in 1D**: For any finite-range `O(2)` / XY model on the 1D torus and
any positive inverse temperature `β > 0`, the magnetization per site vanishes in the thermodynamic
and zero-field limit `L → ∞`, `h → 0⁺`. -/
theorem mermin_wagner_1d (C : FiniteRangeCoupling 1) {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ h₀ > 0, ∃ L₀ : ℕ, ∀ {h : ℝ}, 0 < h → h < h₀ → ∀ {L : ℕ} [NeZero L], L₀ ≤ L →
      |xyMagnetization C L β h| < ε := by
  let A : ℝ := couplingConstant C + 1
  have hA : 0 < A := by linarith [couplingConstant_nonneg C]
  let M : ℝ := ε⁻¹ ^ 2 + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min (1 / 4 : ℝ) (1 / (4 * β * A * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ 1 / (4 * β * A * M) := min_le_right _ _
  refine ⟨A * δ ^ 2, mul_pos hA (sq_pos_of_pos hδ_pos), Nat.ceil (2 / δ) + 1, ?_⟩
  intro h hh_pos hh_lt L _ hL
  have hL_real : 2 / δ ≤ (L : ℝ) := by
    have h1 : (Nat.ceil (2 / δ) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hL
    have h2 : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
    linarith
  have hδL_ge : 2 ≤ δ * (L : ℝ) := by
    have := (div_le_iff₀ hδ_pos).mp hL_real
    linarith
  let K : ℕ := Nat.floor (δ * (L : ℝ))
  have hK_le : (K : ℝ) ≤ δ * (L : ℝ) := Nat.floor_le (by linarith)
  have hK_gt : δ * (L : ℝ) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have hK_ge_half : δ * (L : ℝ) / 2 ≤ (K : ℝ) := by linarith
  have hK_pos : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast this
  have hK_lt_L : K < L := by
    have hKL : (K : ℝ) < (L : ℝ) := by
      calc (K : ℝ) ≤ δ * (L : ℝ) := hK_le
        _ ≤ (1 / 4 : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right hδ_le1 (Nat.cast_nonneg L)
        _ < (L : ℝ) := by
            have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
            linarith
    exact_mod_cast hKL
  -- Box `S = {k : Fin 1 → Fin L | 1 ≤ (k 0 : ℕ) ∧ (k 0 : ℕ) ≤ K}`
  let S : Finset (Fin 1 → Fin L) :=
    Finset.univ.filter fun k => 1 ≤ (k 0 : ℕ) ∧ (k 0 : ℕ) ≤ K
  have hS_card : S.card = K := by
    have hcard_Icc : (Finset.Icc 1 K).card = K := by simp
    rw [← hcard_Icc]
    refine Finset.card_bij (fun k _ => (k 0 : ℕ)) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hk).2
    · intro k1 _ k2 _ h12
      ext μ
      fin_cases μ
      exact h12
    · intro m hm
      have hm_mem := Finset.mem_Icc.mp hm
      refine ⟨fun _ => ⟨m, lt_of_le_of_lt hm_mem.2 hK_lt_L⟩, ?_, rfl⟩
      simp [S, hm_mem.1, hm_mem.2]
  -- Lower bound each term in `S`
  have h_term_lb : ∀ k ∈ S,
      (2 * β * A * δ ^ 2)⁻¹ ≤ (β * (couplingDispersion C L k + h))⁻¹ := by
    intro k hk
    have hk_mem := (Finset.mem_filter.mp hk).2
    have hk_le : (k 0 : ℝ) ≤ K := by exact_mod_cast hk_mem.2
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    have hdisp : couplingDispersion C L k ≤ A * δ ^ 2 := by
      have h1 := couplingDispersion_le C L k
      have h2 : ∑ μ : Fin 1, ((k μ : ℝ) / L) ^ 2 = ((k 0 : ℝ) / L) ^ 2 := by
        simp
      have h3 : ((k 0 : ℝ) / L) ^ 2 ≤ δ ^ 2 := by
        have hk0 : 0 ≤ (k 0 : ℝ) / L := div_nonneg (Nat.cast_nonneg _) hLpos.le
        have hkδ : (k 0 : ℝ) / L ≤ δ := by
          rw [div_le_iff₀ hLpos]
          exact hk_le.trans hK_le
        nlinarith
      calc couplingDispersion C L k
          ≤ couplingConstant C * (((k 0 : ℝ) / L) ^ 2) := by rwa [h2] at h1
        _ ≤ A * δ ^ 2 := by
            refine mul_le_mul (by linarith [couplingConstant_nonneg C]) h3 (sq_nonneg _) hA.le
    have hdenom_pos : 0 < β * (couplingDispersion C L k + h) :=
      mul_pos hβ (add_pos_of_nonneg_of_pos (couplingDispersion_nonneg C L k) hh_pos)
    have hdenom_le : β * (couplingDispersion C L k + h) ≤ 2 * β * A * δ ^ 2 := by
      nlinarith
    exact (inv_le_inv₀ (by positivity) hdenom_pos).mpr hdenom_le
  have h_ir_sum_lb : M ≤ ((L ^ 1 : ℝ))⁻¹ *
      ∑ k : Fin 1 → Fin L, (β * (couplingDispersion C L k + h))⁻¹ := by
    have h_sub : (S.card : ℝ) * (2 * β * A * δ ^ 2)⁻¹ ≤
        ∑ k : Fin 1 → Fin L, (β * (couplingDispersion C L k + h))⁻¹ := by
      calc (S.card : ℝ) * (2 * β * A * δ ^ 2)⁻¹
          = ∑ _k ∈ S, (2 * β * A * δ ^ 2)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ S, (β * (couplingDispersion C L k + h))⁻¹ := Finset.sum_le_sum h_term_lb
        _ ≤ ∑ k : Fin 1 → Fin L, (β * (couplingDispersion C L k + h))⁻¹ :=
            Finset.sum_le_univ_sum_of_nonneg fun k =>
              inv_nonneg.mpr (mul_nonneg hβ.le (add_nonneg (couplingDispersion_nonneg C L k) hh_pos.le))
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    calc M ≤ (4 * β * A * δ)⁻¹ := by
          rw [le_inv_comm₀ hM (by positivity)]
          have h1 : 4 * β * A * δ ≤ 4 * β * A * (1 / (4 * β * A * M)) :=
            mul_le_mul_of_nonneg_left hδ_le2 (by positivity)
          have h2 : 4 * β * A * (1 / (4 * β * A * M)) = M⁻¹ := by
            field_simp [hβ.ne', hA.ne', hM.ne']
          linarith
      _ = (δ / 2) * (2 * β * A * δ ^ 2)⁻¹ := by
          field_simp [hβ.ne', hA.ne', hδ_pos.ne']
          ring
      _ ≤ ((K : ℝ) / L) * (2 * β * A * δ ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [le_div_iff₀ hLpos]
          linarith [hK_ge_half]
      _ = ((L ^ 1 : ℝ))⁻¹ * ((S.card : ℝ) * (2 * β * A * δ ^ 2)⁻¹) := by
          rw [hS_card, pow_one]
          ring
      _ ≤ ((L ^ 1 : ℝ))⁻¹ * ∑ k : Fin 1 → Fin L, (β * (couplingDispersion C L k + h))⁻¹ :=
          mul_le_mul_of_nonneg_left h_sub (by positivity)
  have h_bound := xy_infrared_bound C L hβ hh_pos
  have h_sq_le : xyMagnetization C L β h ^ 2 * M ≤ 1 :=
    (mul_le_mul_of_nonneg_left h_ir_sum_lb (sq_nonneg _)).trans h_bound
  have h_sq_lt : xyMagnetization C L β h ^ 2 < ε ^ 2 := by
    have h1 : 1 < ε ^ 2 * M := by
      have : ε ^ 2 * (ε⁻¹ ^ 2 + 1) = 1 + ε ^ 2 := by
        field_simp [hε.ne']
      nlinarith [sq_pos_of_pos hε]
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt h_sq_le h1) hM.le
  exact lt_of_lt_of_eq (sq_lt_sq.mp h_sq_lt) (abs_of_pos hε)

/-- **Mermin-Wagner theorem in 2D**: For any finite-range `O(2)` / XY model on the 2D torus and
any positive inverse temperature `β > 0`, the magnetization per site vanishes in the thermodynamic
and zero-field limit `L → ∞`, `h → 0⁺`. -/
theorem mermin_wagner_2d (C : FiniteRangeCoupling 2) {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ h₀ > 0, ∃ L₀ : ℕ, ∀ {h : ℝ}, 0 < h → h < h₀ → ∀ {L : ℕ} [NeZero L], L₀ ≤ L →
      |xyMagnetization C L β h| < ε := by
  let A : ℝ := couplingConstant C + 1
  have hA : 0 < A := by linarith [couplingConstant_nonneg C]
  let M : ℝ := ε⁻¹ ^ 2 + 1
  have hM : 0 < M := by positivity
  let J : ℕ := Nat.ceil (β * (8 * A + 1) * M) + 1
  have hJ_ge : β * (8 * A + 1) * M ≤ (J : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let h₀ : ℝ := (1 / 4 : ℝ) ^ (J + 2)
  have hh₀ : 0 < h₀ := by positivity
  refine ⟨h₀, hh₀, 2 ^ (J + 2), ?_⟩
  intro h hh_pos hh_lt L _ hL
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hsqrt_lt : Real.sqrt h * (L : ℝ) < (L : ℝ) / (2 ^ (J + 2) : ℝ) := by
    have hsqrt_h : Real.sqrt h < (1 / 2 : ℝ) ^ (J + 2) := by
      have hsq : h < ((1 / 2 : ℝ) ^ (J + 2)) ^ 2 := by
        calc h < (1 / 4 : ℝ) ^ (J + 2) := hh_lt
          _ = ((1 / 2 : ℝ) ^ (J + 2)) ^ 2 := by
                rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (J + 2),
                  pow_mul]
      exact Real.sqrt_lt' (by positivity) |>.mpr hsq
    calc Real.sqrt h * (L : ℝ)
        < (1 / 2 : ℝ) ^ (J + 2) * (L : ℝ) := mul_lt_mul_of_pos_right hsqrt_h hLpos
      _ = (L : ℝ) / (2 ^ (J + 2) : ℝ) := by
            rw [one_div, inv_pow, mul_comm, div_eq_mul_inv]
  have hex_j : ∃ j : ℕ, Real.sqrt h * (L : ℝ) ≤ (2 ^ j : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.sqrt h * (L : ℝ))
    exact ⟨m, hm.le.trans (by exact_mod_cast Nat.lt_two_pow_self.le)⟩
  classical
  let j₀ : ℕ := Nat.find hex_j
  have hj₀_spec : Real.sqrt h * (L : ℝ) ≤ (2 ^ j₀ : ℝ) := Nat.find_spec hex_j
  have hj₀_bound : 2 ^ (j₀ + J) ≤ L := by
    by_cases hj0 : j₀ = 0
    · rw [hj0, zero_add]
      exact (Nat.pow_le_pow_right (by norm_num) (by omega : J ≤ J + 2)).trans hL
    · have hj₀_pred : (2 ^ (j₀ - 1) : ℝ) < Real.sqrt h * (L : ℝ) := by
        by_contra hle
        push Not at hle
        have := Nat.find_min hex_j (Nat.pred_lt hj0)
        exact this hle
      have hpow : (2 ^ (j₀ + J) : ℝ) < (L : ℝ) := by
        have h1 : (2 ^ j₀ : ℝ) = 2 * (2 ^ (j₀ - 1) : ℝ) := by
          have : j₀ = (j₀ - 1) + 1 := (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hj0)).symm
          conv_lhs => rw [this, pow_succ']
        calc (2 ^ (j₀ + J) : ℝ) = (2 ^ j₀ : ℝ) * (2 ^ J : ℝ) := by rw [pow_add]
          _ = 2 * (2 ^ (j₀ - 1) : ℝ) * (2 ^ J : ℝ) := by rw [h1]
          _ < 2 * ((L : ℝ) / (2 ^ (J + 2) : ℝ)) * (2 ^ J : ℝ) := by
                refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
                  (hj₀_pred.trans hsqrt_lt) (by norm_num)) (by positivity)
          _ = (L : ℝ) / 2 := by
                rw [pow_add]
                field_simp
          _ < (L : ℝ) := by linarith
      exact_mod_cast hpow.le
  -- Dyadic shell `B j`
  let B : ℕ → Finset (Fin 2 → Fin L) := fun j =>
    Finset.univ.filter fun k =>
      (2 ^ j ≤ (k 0 : ℕ) ∧ (k 0 : ℕ) < 2 ^ (j + 1)) ∧
      (2 ^ j ≤ (k 1 : ℕ) ∧ (k 1 : ℕ) < 2 ^ (j + 1))
  have hB_card : ∀ j : ℕ, 2 ^ (j + 1) ≤ L → (B j).card = 2 ^ (2 * j) := by
    intro j hjL
    have h_range_card : (Finset.range (2 ^ j) ×ˢ Finset.range (2 ^ j)).card = 2 ^ (2 * j) := by
      simp [Finset.card_product, Finset.card_range, ← pow_add, two_mul]
    rw [← h_range_card]
    refine Finset.card_bij (fun k _ => ((k 0 : ℕ) - 2 ^ j, (k 1 : ℕ) - 2 ^ j)) ?_ ?_ ?_
    · intro k hk
      have hk_mem := (Finset.mem_filter.mp hk).2
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
      · have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
        omega
      · have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
        omega
    · intro k1 hk1 k2 hk2 h12
      have h1 := (Finset.mem_filter.mp hk1).2
      have h2 := (Finset.mem_filter.mp hk2).2
      have heq0 : (k1 0 : ℕ) = (k2 0 : ℕ) := by
        have := congr_arg Prod.fst h12
        dsimp only at this
        omega
      have heq1 : (k1 1 : ℕ) = (k2 1 : ℕ) := by
        have := congr_arg Prod.snd h12
        dsimp only at this
        omega
      ext μ
      fin_cases μ
      · exact heq0
      · exact heq1
    · intro p hp
      have hp_mem := Finset.mem_product.mp hp
      have hp0 : p.1 < 2 ^ j := Finset.mem_range.mp hp_mem.1
      have hp1 : p.2 < 2 ^ j := Finset.mem_range.mp hp_mem.2
      have hpow2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
      let k : Fin 2 → Fin L := fun μ => match μ with
        | 0 => ⟨2 ^ j + p.1, by omega⟩
        | 1 => ⟨2 ^ j + p.2, by omega⟩
      refine ⟨k, ?_, ?_⟩
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp [k]
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · ext <;> simp [k]
  have hB_disj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) (fun m => B (j₀ + m)) := by
    intro m1 _ m2 _ hm
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2.1
    have h2 := (Finset.mem_filter.mp hk2).2.1
    rcases lt_or_gt_of_ne hm with hlt | hlt
    · have hle : j₀ + m1 + 1 ≤ j₀ + m2 := by omega
      have hpow : 2 ^ (j₀ + m1 + 1) ≤ 2 ^ (j₀ + m2) := Nat.pow_le_pow_right (by norm_num) hle
      omega
    · have hle : j₀ + m2 + 1 ≤ j₀ + m1 := by omega
      have hpow : 2 ^ (j₀ + m2 + 1) ≤ 2 ^ (j₀ + m1) := Nat.pow_le_pow_right (by norm_num) hle
      omega
  have h_shell_lb : ∀ m ∈ Finset.range J,
      (L ^ 2 : ℝ) / (β * (8 * A + 1)) ≤
        ∑ k ∈ B (j₀ + m), (β * (couplingDispersion C L k + h))⁻¹ := by
    intro m hm
    have hm_lt : m < J := Finset.mem_range.mp hm
    let j := j₀ + m
    have hjL : 2 ^ (j + 1) ≤ L :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : j + 1 ≤ j₀ + J)).trans hj₀_bound
    have hh_le_j : h ≤ ((2 ^ j : ℝ) / L) ^ 2 := by
      have hsqrt_le_j : Real.sqrt h * (L : ℝ) ≤ (2 ^ j : ℝ) :=
        hj₀_spec.trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right j₀ m))
      have hdiv : Real.sqrt h ≤ (2 ^ j : ℝ) / L := (le_div_iff₀ hLpos).mpr hsqrt_le_j
      calc h = (Real.sqrt h) ^ 2 := (Real.sq_sqrt hh_pos.le).symm
        _ ≤ ((2 ^ j : ℝ) / L) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiv 2
    have h_term : ∀ k ∈ B j,
        (β * ((8 * A + 1) * ((2 ^ j : ℝ) / L) ^ 2))⁻¹ ≤
          (β * (couplingDispersion C L k + h))⁻¹ := by
      intro k hk
      have hk_mem := (Finset.mem_filter.mp hk).2
      have hk0 : (k 0 : ℝ) ≤ 2 * (2 ^ j : ℝ) := by
        have : (k 0 : ℕ) ≤ 2 ^ (j + 1) := hk_mem.1.2.le
        have : ((k 0 : ℕ) : ℝ) ≤ (2 ^ (j + 1) : ℝ) := by exact_mod_cast this
        simpa [pow_succ'] using this
      have hk1 : (k 1 : ℝ) ≤ 2 * (2 ^ j : ℝ) := by
        have : (k 1 : ℕ) ≤ 2 ^ (j + 1) := hk_mem.2.2.le
        have : ((k 1 : ℕ) : ℝ) ≤ (2 ^ (j + 1) : ℝ) := by exact_mod_cast this
        simpa [pow_succ'] using this
      have hdisp : couplingDispersion C L k ≤ 8 * A * ((2 ^ j : ℝ) / L) ^ 2 := by
        have h1 := couplingDispersion_le C L k
        have h2 : ∑ μ : Fin 2, ((k μ : ℝ) / L) ^ 2 = ((k 0 : ℝ) / L) ^ 2 + ((k 1 : ℝ) / L) ^ 2 := by
          simp [Fin.sum_univ_two]
        have h3 : ((k 0 : ℝ) / L) ^ 2 + ((k 1 : ℝ) / L) ^ 2 ≤ 8 * ((2 ^ j : ℝ) / L) ^ 2 := by
          have hk0_sq : ((k 0 : ℝ) / L) ^ 2 ≤ 4 * ((2 ^ j : ℝ) / L) ^ 2 := by
            have : (k 0 : ℝ) / L ≤ 2 * (2 ^ j : ℝ) / L :=
              div_le_div_of_nonneg_right hk0 hLpos.le
            have hnn : 0 ≤ (k 0 : ℝ) / L := div_nonneg (Nat.cast_nonneg _) hLpos.le
            calc ((k 0 : ℝ) / L) ^ 2 ≤ (2 * (2 ^ j : ℝ) / L) ^ 2 := pow_le_pow_left₀ hnn this 2
              _ = 4 * ((2 ^ j : ℝ) / L) ^ 2 := by ring
          have hk1_sq : ((k 1 : ℝ) / L) ^ 2 ≤ 4 * ((2 ^ j : ℝ) / L) ^ 2 := by
            have : (k 1 : ℝ) / L ≤ 2 * (2 ^ j : ℝ) / L :=
              div_le_div_of_nonneg_right hk1 hLpos.le
            have hnn : 0 ≤ (k 1 : ℝ) / L := div_nonneg (Nat.cast_nonneg _) hLpos.le
            calc ((k 1 : ℝ) / L) ^ 2 ≤ (2 * (2 ^ j : ℝ) / L) ^ 2 := pow_le_pow_left₀ hnn this 2
              _ = 4 * ((2 ^ j : ℝ) / L) ^ 2 := by ring
          linarith
        calc couplingDispersion C L k
            ≤ couplingConstant C * (((k 0 : ℝ) / L) ^ 2 + ((k 1 : ℝ) / L) ^ 2) := by
                rwa [h2] at h1
          _ ≤ A * (8 * ((2 ^ j : ℝ) / L) ^ 2) :=
                mul_le_mul (by linarith [couplingConstant_nonneg C]) h3
                  (add_nonneg (sq_nonneg _) (sq_nonneg _)) hA.le
          _ = 8 * A * ((2 ^ j : ℝ) / L) ^ 2 := by ring
      have hdenom_pos : 0 < β * (couplingDispersion C L k + h) :=
        mul_pos hβ (add_pos_of_nonneg_of_pos (couplingDispersion_nonneg C L k) hh_pos)
      have hdenom_le : β * (couplingDispersion C L k + h) ≤
          β * ((8 * A + 1) * ((2 ^ j : ℝ) / L) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hβ.le
        linarith
      exact (inv_le_inv₀ (by positivity) hdenom_pos).mpr hdenom_le
    calc (L ^ 2 : ℝ) / (β * (8 * A + 1))
        = (2 ^ (2 * j) : ℝ) * (β * ((8 * A + 1) * ((2 ^ j : ℝ) / L) ^ 2))⁻¹ := by
            have hpow : (2 ^ (2 * j) : ℝ) = ((2 ^ j : ℝ) ^ 2) := by
              rw [two_mul, pow_add]; ring
            rw [hpow]
            field_simp [hLpos.ne', hβ.ne', (by linarith : 8 * A + 1 ≠ 0)]
      _ = ((B j).card : ℝ) * (β * ((8 * A + 1) * ((2 ^ j : ℝ) / L) ^ 2))⁻¹ := by
            rw [hB_card j hjL]
            push_cast
            rfl
      _ = ∑ _k ∈ B j, (β * ((8 * A + 1) * ((2 ^ j : ℝ) / L) ^ 2))⁻¹ := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ B j, (β * (couplingDispersion C L k + h))⁻¹ := Finset.sum_le_sum h_term
  have h_ir_sum_lb : M ≤ ((L ^ 2 : ℝ))⁻¹ *
      ∑ k : Fin 2 → Fin L, (β * (couplingDispersion C L k + h))⁻¹ := by
    have h_union : ∑ m ∈ Finset.range J, ∑ k ∈ B (j₀ + m), (β * (couplingDispersion C L k + h))⁻¹ ≤
        ∑ k : Fin 2 → Fin L, (β * (couplingDispersion C L k + h))⁻¹ := by
      rw [← Finset.sum_biUnion hB_disj]
      refine Finset.sum_le_univ_sum_of_nonneg fun k =>
        inv_nonneg.mpr (mul_nonneg hβ.le (add_nonneg (couplingDispersion_nonneg C L k) hh_pos.le))
    have h_sum_lb : (J : ℝ) * ((L ^ 2 : ℝ) / (β * (8 * A + 1))) ≤
        ∑ k : Fin 2 → Fin L, (β * (couplingDispersion C L k + h))⁻¹ := by
      calc (J : ℝ) * ((L ^ 2 : ℝ) / (β * (8 * A + 1)))
          = ∑ _m ∈ Finset.range J, (L ^ 2 : ℝ) / (β * (8 * A + 1)) := by
              simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range J, ∑ k ∈ B (j₀ + m), (β * (couplingDispersion C L k + h))⁻¹ :=
              Finset.sum_le_sum h_shell_lb
        _ ≤ ∑ k : Fin 2 → Fin L, (β * (couplingDispersion C L k + h))⁻¹ := h_union
    calc M ≤ (J : ℝ) / (β * (8 * A + 1)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [hJ_ge]
      _ = ((L ^ 2 : ℝ))⁻¹ * ((J : ℝ) * ((L ^ 2 : ℝ) / (β * (8 * A + 1)))) := by
          field_simp [hLpos.ne']
      _ ≤ ((L ^ 2 : ℝ))⁻¹ * ∑ k : Fin 2 → Fin L, (β * (couplingDispersion C L k + h))⁻¹ :=
          mul_le_mul_of_nonneg_left h_sum_lb (by positivity)
  have h_bound := xy_infrared_bound C L hβ hh_pos
  have h_sq_le : xyMagnetization C L β h ^ 2 * M ≤ 1 :=
    (mul_le_mul_of_nonneg_left h_ir_sum_lb (sq_nonneg _)).trans h_bound
  have h_sq_lt : xyMagnetization C L β h ^ 2 < ε ^ 2 := by
    have h1 : 1 < ε ^ 2 * M := by
      have : ε ^ 2 * (ε⁻¹ ^ 2 + 1) = 1 + ε ^ 2 := by
        field_simp [hε.ne']
      nlinarith [sq_pos_of_pos hε]
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt h_sq_le h1) hM.le
  exact lt_of_lt_of_eq (sq_lt_sq.mp h_sq_lt) (abs_of_pos hε)

end MerminWagner1D2D

end MerminWagner
