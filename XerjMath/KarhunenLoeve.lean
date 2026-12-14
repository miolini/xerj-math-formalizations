/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Karhunen-Loève Theorem

This file formalizes the Karhunen-Loève theorem for a centered, mean-square continuous `L²`
stochastic process `X : ℝ → Ω → ℝ` on a compact interval `[a, b]` with covariance kernel
`K(s, t) = ∫ ω, X s ω * X t ω ∂μ` and Mercer orthonormal eigenpairs `(e_k, λ_k)`.

We prove:
1. `klCoeff_mean_zero`: the KL coefficients `Z_k(ω) = ∫ t in a..b, X t ω * e_k t` are centered.
2. `klCoeff_orthogonal`: the KL coefficients are orthogonal with `𝔼[Z_j Z_k] = λ_k δ_{j,k}`.
3. `karhunen_loeve_mse_eq`, `karhunen_loeve_expansion`, and `karhunen_loeve_sup_tendsto`:
   `sup_{t ∈ [a, b]} 𝔼[(X_t - ∑_{k < N} Z_k e_k(t))²] → 0` as `N → ∞`.
4. `karhunen_loeve_optimal`: among all `N`-dimensional orthonormal systems `{φ_1, ..., φ_N}` on
   `[a, b]`, the top `N` KL eigenfunctions minimize total integrated mean-square truncation error.
-/

@[expose] public section

namespace KarhunenLoeve

open MeasureTheory Filter Topology

/-- The Karhunen-Loève random coefficient `Z(ω) = ∫ t in a..b, X t ω * e t` of a process `X`
against a basis function `e`. -/
noncomputable def klCoeff {Ω : Type*} (X : ℝ → Ω → ℝ) (e : ℝ → ℝ) (a b : ℝ) (ω : Ω) : ℝ :=
  ∫ t in a..b, X t ω * e t

section Helpers

private lemma continuousOn_sq_bound {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc a b, |φ t| ≤ M := by
  have h_ne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn h_ne hφ.abs
  refine ⟨|φ t₀|, abs_nonneg _, fun t ht => ht₀ ht⟩

private lemma intervalIntegrable_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, intervalIntegral.integral_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma continuousOn_sum {ι α : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_sum {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero Ω ℝ μ
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma continuousOn_intervalIntegral_of_Icc {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc a b)) :
    ContinuousOn (fun s => ∫ t in a..b, F s t) (Set.Icc a b) := by
  have h_uc : UniformContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  rw [Metric.uniformContinuousOn_iff] at h_uc
  obtain ⟨δ, hδ, hδ_unif⟩ := h_uc (ε / (b - a + 1)) (by positivity)
  refine ⟨δ, hδ, fun s' hs' h_dist => ?_⟩
  have h1 : IntervalIntegrable (fun t => F s' t) volume a b :=
    (hF.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht => ⟨hs', ht⟩).intervalIntegrable_of_Icc hab
  have h2 : IntervalIntegrable (fun t => F s t) volume a b :=
    (hF.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht => ⟨hs, ht⟩).intervalIntegrable_of_Icc hab
  rw [Real.dist_eq, ← intervalIntegral.integral_sub h1 h2]
  calc |∫ t in a..b, (F s' t - F s t)|
      ≤ ∫ t in a..b, |F s' t - F s t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _t in a..b, ε / (b - a + 1) := by
        refine intervalIntegral.integral_mono_on hab (h1.sub h2).abs intervalIntegrable_const
          fun t ht => ?_
        have h_pdist : dist (s', t) (s, t) < δ := by
          rw [Prod.dist_eq, dist_self]
          exact max_lt h_dist hδ
        have h_fdist := hδ_unif (s', t) ⟨hs', ht⟩ (s, t) ⟨hs, ht⟩ h_pdist
        rw [Real.dist_eq] at h_fdist
        exact h_fdist.le
    _ = (b - a) * (ε / (b - a + 1)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ < ε := by
        have h_lt : b - a < b - a + 1 := by linarith
        calc (b - a) * (ε / (b - a + 1))
            < (b - a + 1) * (ε / (b - a + 1)) := mul_lt_mul_of_pos_right h_lt (by positivity)
          _ = ε := by field_simp [(by linarith [sub_nonneg.mpr hab] : b - a + 1 ≠ 0)]

private lemma integrable_uncurry_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {a b : ℝ} {X : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Ioc a b)).prod μ))
    (hX_L2 : ∀ t ∈ Set.Icc a b, MemLp (X t) 2 μ)
    {C : ℝ} (hX_bdd : ∀ t ∈ Set.Icc a b, ∫ ω, X t ω ^ 2 ∂μ ≤ C) :
    Integrable (fun p : ℝ × Ω => X p.1 p.2 ^ 2) ((volume.restrict (Set.Ioc a b)).prod μ) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  change Integrable (Function.uncurry fun t ω => X t ω ^ 2) ((volume.restrict (Set.Ioc a b)).prod μ)
  rw [integrable_prod_iff (show AEStronglyMeasurable
      (Function.uncurry fun t ω => X t ω ^ 2) ((volume.restrict (Set.Ioc a b)).prod μ) from
    hX_meas.pow 2)]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hX_L2 t (Set.Ioc_subset_Icc_self ht)).integrable_sq
  · have h_asm : AEStronglyMeasurable (fun t => ∫ ω, ‖X t ω ^ 2‖ ∂μ)
        (volume.restrict (Set.Ioc a b)) :=
      (hX_meas.pow 2).norm.integral_prod_right'
    refine Integrable.of_mem_Icc (0 : ℝ) (max C 0) h_asm.aemeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp only [Function.uncurry]
    have h_nn : 0 ≤ ∫ ω, ‖X t ω ^ 2‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    have h_eq : ∫ ω, ‖X t ω ^ 2‖ ∂μ = ∫ ω, X t ω ^ 2 ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp [Real.norm_of_nonneg (sq_nonneg _)]
    rw [h_eq] at h_nn ⊢
    exact ⟨h_nn, le_trans (hX_bdd t (Set.Ioc_subset_Icc_self ht)) (le_max_left _ _)⟩

private lemma integrable_prod_mul_fun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) {X : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Ioc a b)).prod μ))
    (hX_sq : Integrable (fun p : ℝ × Ω => X p.1 p.2 ^ 2) ((volume.restrict (Set.Ioc a b)).prod μ))
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc a b)) :
    Integrable (fun p : ℝ × Ω => X p.1 p.2 * φ p.1) ((volume.restrict (Set.Ioc a b)).prod μ) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨M, _, hM⟩ := continuousOn_sq_bound hab hφ
  have hφ_meas : AEStronglyMeasurable (fun p : ℝ × Ω => φ p.1)
      ((volume.restrict (Set.Ioc a b)).prod μ) :=
    ((hφ.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have h_dom : Integrable (fun p : ℝ × Ω => (X p.1 p.2 ^ 2 + M ^ 2) / 2)
      ((volume.restrict (Set.Ioc a b)).prod μ) :=
    (hX_sq.add (integrable_const (M ^ 2))).div_const 2
  refine h_dom.mono' (hX_meas.mul hφ_meas) ?_
  have h_ae : ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Set.Ioc a b)).prod μ), p.1 ∈ Set.Ioc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h_ae] with p hp
  have hφp : |φ p.1| ≤ M := hM p.1 (Set.Ioc_subset_Icc_self hp)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |X p.1 p.2| * |φ p.1| ≤ |X p.1 p.2| * M :=
    mul_le_mul_of_nonneg_left hφp (abs_nonneg _)
  have h2 : |X p.1 p.2| * M ≤ (X p.1 p.2 ^ 2 + M ^ 2) / 2 := by
    nlinarith [sq_nonneg (|X p.1 p.2| - M), sq_abs (X p.1 p.2)]
  exact h1.trans h2

private lemma integrable_prod_mul_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a b : ℝ} (hab : a ≤ b) {X : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Ioc a b)).prod μ))
    (hX_sq : Integrable (fun p : ℝ × Ω => X p.1 p.2 ^ 2) ((volume.restrict (Set.Ioc a b)).prod μ))
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc a b)) :
    Integrable (fun p : ℝ × Ω => (X p.1 p.2 * φ p.1) ^ 2)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
  obtain ⟨M, _, hM⟩ := continuousOn_sq_bound hab hφ
  have hφ_meas : AEStronglyMeasurable (fun p : ℝ × Ω => φ p.1)
      ((volume.restrict (Set.Ioc a b)).prod μ) :=
    ((hφ.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  refine (hX_sq.mul_const (M ^ 2)).mono' ((hX_meas.mul hφ_meas).pow 2) ?_
  have h_ae : ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Set.Ioc a b)).prod μ), p.1 ∈ Set.Ioc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h_ae] with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← sq_abs (φ p.1)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM p.1 (Set.Ioc_subset_Icc_self hp)) 2

private lemma sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hg_sq : IntervalIntegrable (fun t => g t ^ 2) volume a b) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  have h_pos : 0 < b - a := sub_pos.mpr hab_lt
  let I₁ : ℝ := ∫ t in a..b, g t
  let c : ℝ := (b - a)⁻¹ * I₁
  have h_nn : 0 ≤ ∫ t in a..b, (g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have h_expand : (fun t => (g t - c) ^ 2) = fun t => g t ^ 2 - 2 * c * g t + c ^ 2 := by
    ext t; ring
  have h_int_eq : ∫ t in a..b, (g t - c) ^ 2 =
      (∫ t in a..b, g t ^ 2) - 2 * c * I₁ + (b - a) * c ^ 2 := by
    rw [h_expand, intervalIntegral.integral_add
      (hg_sq.sub (hg.const_mul (2 * c))) intervalIntegrable_const,
      intervalIntegral.integral_sub hg_sq (hg.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  rw [h_int_eq] at h_nn
  have h_alg : (b - a) * ((∫ t in a..b, g t ^ 2) - 2 * c * I₁ + (b - a) * c ^ 2) =
      (b - a) * (∫ t in a..b, g t ^ 2) - I₁ ^ 2 := by
    dsimp [c]
    field_simp [h_pos.ne']
    ring
  have h_mul := mul_nonneg h_pos.le h_nn
  rw [h_alg] at h_mul
  linarith

private lemma klCoeff_memLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) {X : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Ioc a b)).prod μ))
    (hX_sq : Integrable (fun p : ℝ × Ω => X p.1 p.2 ^ 2) ((volume.restrict (Set.Ioc a b)).prod μ))
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc a b)) :
    MemLp (klCoeff X φ a b) 2 μ := by
  have h_int := integrable_prod_mul_fun μ hab hX_meas hX_sq hφ
  have h_sq_int := integrable_prod_mul_sq μ hab hX_meas hX_sq hφ
  have h_asm : AEStronglyMeasurable (klCoeff X φ a b) μ := by
    have h1 : AEStronglyMeasurable (fun ω => ∫ t in Set.Ioc a b, X t ω * φ t) μ :=
      h_int.integral_prod_right.aestronglyMeasurable
    refine h1.congr (Eventually.of_forall fun ω => ?_)
    dsimp [klCoeff]
    rw [intervalIntegral.integral_of_le hab]
  refine (memLp_two_iff_integrable_sq h_asm).mpr ?_
  have h_tonelli : Integrable (fun ω => ∫ t in Set.Ioc a b, (X t ω * φ t) ^ 2) μ :=
    h_sq_int.integral_prod_right
  refine (h_tonelli.const_mul (b - a)).mono' (h_asm.pow 2) ?_
  filter_upwards [h_int.swap.prod_right_ae, h_sq_int.swap.prod_right_ae] with ω hω1 hω2
  simp only [Function.comp_def, Prod.swap_prod_mk] at hω1 hω2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h_le := sq_intervalIntegral_le hab
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hω1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hω2)
  dsimp [klCoeff]
  rw [← intervalIntegral.integral_of_le hab]
  exact h_le

private lemma integral_klCoeff_mul_right {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) {X : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Ioc a b)).prod μ))
    (hX_L2 : ∀ t ∈ Set.Icc a b, MemLp (X t) 2 μ)
    (hX_sq : Integrable (fun p : ℝ × Ω => X p.1 p.2 ^ 2) ((volume.restrict (Set.Ioc a b)).prod μ))
    {t : ℝ} (ht : t ∈ Set.Icc a b) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc a b)) :
    ∫ ω, X t ω * klCoeff X φ a b ω ∂μ = ∫ s in a..b, (∫ ω, X t ω * X s ω ∂μ) * φ s := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have h_int := integrable_prod_mul_fun μ hab hX_meas hX_sq hφ
  have h_sq_int := integrable_prod_mul_sq μ hab hX_meas hX_sq hφ
  have hXt_sq_prod : Integrable (fun p : ℝ × Ω => X t p.2 ^ 2)
      ((volume.restrict (Set.Ioc a b)).prod μ) :=
    (hX_L2 t ht).integrable_sq.comp_snd (volume.restrict (Set.Ioc a b))
  have hXt_meas_prod : AEStronglyMeasurable (fun p : ℝ × Ω => X t p.2)
      ((volume.restrict (Set.Ioc a b)).prod μ) :=
    (hX_L2 t ht).aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have h_prod_int : Integrable (fun p : ℝ × Ω => X t p.2 * (X p.1 p.2 * φ p.1))
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    refine (show Integrable (fun p : ℝ × Ω => (X t p.2 ^ 2 + (X p.1 p.2 * φ p.1) ^ 2) / 2) _
      from (hXt_sq_prod.add h_sq_int).div_const 2).mono'
      (hXt_meas_prod.mul h_int.aestronglyMeasurable) ?_
    filter_upwards with p
    calc ‖X t p.2 * (X p.1 p.2 * φ p.1)‖
        = |X t p.2| * |X p.1 p.2 * φ p.1| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ (X t p.2 ^ 2 + (X p.1 p.2 * φ p.1) ^ 2) / 2 := by
          nlinarith [sq_nonneg (|X t p.2| - |X p.1 p.2 * φ p.1|), sq_abs (X t p.2),
            sq_abs (X p.1 p.2 * φ p.1)]
  have h_lhs_eq : ∫ ω, X t ω * klCoeff X φ a b ω ∂μ =
      ∫ ω, (∫ s in Set.Ioc a b, X t ω * (X s ω * φ s)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h_int.swap.prod_right_ae] with ω _
    dsimp [klCoeff]
    rw [intervalIntegral.integral_of_le hab, ← integral_const_mul]
  have h_swap := integral_integral_swap
    (show Integrable (Function.uncurry fun s ω => X t ω * (X s ω * φ s)) _ from h_prod_int)
  rw [h_lhs_eq, ← h_swap, intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun ω => by ring)

private lemma integral_klCoeff_mul_klCoeff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) {X : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Ioc a b)).prod μ))
    (hX_L2 : ∀ t ∈ Set.Icc a b, MemLp (X t) 2 μ)
    (hX_sq : Integrable (fun p : ℝ × Ω => X p.1 p.2 ^ 2) ((volume.restrict (Set.Ioc a b)).prod μ))
    {φ ψ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc a b)) (hψ : ContinuousOn ψ (Set.Icc a b)) :
    ∫ ω, klCoeff X φ a b ω * klCoeff X ψ a b ω ∂μ =
      ∫ s in a..b, (∫ t in a..b, (∫ ω, X s ω * X t ω ∂μ) * ψ t) * φ s := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have h_int_φ := integrable_prod_mul_fun μ hab hX_meas hX_sq hφ
  have h_sq_φ := integrable_prod_mul_sq μ hab hX_meas hX_sq hφ
  have hZ_ψ := klCoeff_memLp μ hab hX_meas hX_sq hψ
  have hZ_ψ_sq : Integrable (fun p : ℝ × Ω => klCoeff X ψ a b p.2 ^ 2)
      ((volume.restrict (Set.Ioc a b)).prod μ) :=
    hZ_ψ.integrable_sq.comp_snd (volume.restrict (Set.Ioc a b))
  have hZ_ψ_meas : AEStronglyMeasurable (fun p : ℝ × Ω => klCoeff X ψ a b p.2)
      ((volume.restrict (Set.Ioc a b)).prod μ) :=
    hZ_ψ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have h_prod_int : Integrable (fun p : ℝ × Ω => (X p.1 p.2 * φ p.1) * klCoeff X ψ a b p.2)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    refine (show Integrable (fun p : ℝ × Ω => ((X p.1 p.2 * φ p.1) ^ 2 + klCoeff X ψ a b p.2 ^ 2) / 2) _
      from (h_sq_φ.add hZ_ψ_sq).div_const 2).mono'
      (h_int_φ.aestronglyMeasurable.mul hZ_ψ_meas) ?_
    filter_upwards with p
    calc ‖(X p.1 p.2 * φ p.1) * klCoeff X ψ a b p.2‖
        = |X p.1 p.2 * φ p.1| * |klCoeff X ψ a b p.2| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ ((X p.1 p.2 * φ p.1) ^ 2 + klCoeff X ψ a b p.2 ^ 2) / 2 := by
          nlinarith [sq_nonneg (|X p.1 p.2 * φ p.1| - |klCoeff X ψ a b p.2|),
            sq_abs (X p.1 p.2 * φ p.1), sq_abs (klCoeff X ψ a b p.2)]
  have h_lhs_eq : ∫ ω, klCoeff X φ a b ω * klCoeff X ψ a b ω ∂μ =
      ∫ ω, (∫ s in Set.Ioc a b, (X s ω * φ s) * klCoeff X ψ a b ω) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h_int_φ.swap.prod_right_ae] with ω _
    dsimp [klCoeff]
    rw [intervalIntegral.integral_of_le hab, ← integral_mul_const]
  have h_swap := integral_integral_swap
    (show Integrable (Function.uncurry fun s ω => (X s ω * φ s) * klCoeff X ψ a b ω) _ from h_prod_int)
  rw [h_lhs_eq, ← h_swap, intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have hs_cc : s ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hs
  have h_pull : ∫ ω, (X s ω * φ s) * klCoeff X ψ a b ω ∂μ =
      (∫ ω, X s ω * klCoeff X ψ a b ω ∂μ) * φ s := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ω => by ring)
  rw [h_pull, integral_klCoeff_mul_right μ hab hX_meas hX_L2 hX_sq hs_cc hψ]

private lemma bessel_interval_le {a b : ℝ} (hab : a ≤ b) {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ_cont : ∀ i, ContinuousOn (φ i) (Set.Icc a b))
    (hφ_ortho : ∀ i j, ∫ t in a..b, φ i t * φ j t = if i = j then 1 else 0)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc a b)) :
    ∑ i : Fin N, (∫ t in a..b, g t * φ i t) ^ 2 ≤ ∫ t in a..b, g t ^ 2 := by
  let c : Fin N → ℝ := fun i => ∫ t in a..b, g t * φ i t
  have h_nn : 0 ≤ ∫ t in a..b, (g t - ∑ i : Fin N, c i * φ i t) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have hg_sq : IntervalIntegrable (fun t => g t ^ 2) volume a b :=
    (hg_cont.pow 2).intervalIntegrable_of_Icc hab
  have h_cross : ∀ i : Fin N, IntervalIntegrable (fun t => g t * (c i * φ i t)) volume a b :=
    fun i => (hg_cont.mul (continuousOn_const.mul (hφ_cont i))).intervalIntegrable_of_Icc hab
  have h_sum_int : IntervalIntegrable (fun t => ∑ i : Fin N, c i * φ i t) volume a b :=
    intervalIntegrable_sum Finset.univ fun i _ =>
      (continuousOn_const.mul (hφ_cont i)).intervalIntegrable_of_Icc hab
  have h_sq_sum : IntervalIntegrable (fun t => (∑ i : Fin N, c i * φ i t) ^ 2) volume a b := by
    have hcont : ContinuousOn (fun t => (∑ i : Fin N, c i * φ i t) ^ 2) (Set.Icc a b) :=
      (continuousOn_sum Finset.univ fun i _ => continuousOn_const.mul (hφ_cont i)).pow 2
    exact hcont.intervalIntegrable_of_Icc hab
  have h_g_sum : IntervalIntegrable (fun t => 2 * g t * ∑ i : Fin N, c i * φ i t) volume a b := by
    have hcont : ContinuousOn (fun t => 2 * g t * ∑ i : Fin N, c i * φ i t) (Set.Icc a b) :=
      (continuousOn_const.mul hg_cont).mul
        (continuousOn_sum Finset.univ fun i _ => continuousOn_const.mul (hφ_cont i))
    exact hcont.intervalIntegrable_of_Icc hab
  have h_expand : (fun t => (g t - ∑ i : Fin N, c i * φ i t) ^ 2) =
      fun t => g t ^ 2 - 2 * g t * (∑ i : Fin N, c i * φ i t) +
        (∑ i : Fin N, c i * φ i t) ^ 2 := by
    ext t; ring
  have h_int1 : ∫ t in a..b, 2 * g t * ∑ i : Fin N, c i * φ i t = 2 * ∑ i : Fin N, c i ^ 2 := by
    have h_eq : (fun t => 2 * g t * ∑ i : Fin N, c i * φ i t) =
        fun t => ∑ i : Fin N, 2 * c i * (g t * φ i t) := by
      ext t; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have h_ii1 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        IntervalIntegrable (fun t => 2 * c i * (g t * φ i t)) volume a b := fun i _ =>
      (continuousOn_const.mul (hg_cont.mul (hφ_cont i))).intervalIntegrable_of_Icc hab
    rw [h_eq, intervalIntegral_finset_sum h_ii1]
    have h_term : ∀ i : Fin N, ∫ t in a..b, 2 * c i * (g t * φ i t) = 2 * c i ^ 2 := fun i => by
      rw [intervalIntegral.integral_const_mul]; dsimp [c]; ring
    simp_rw [h_term, ← Finset.mul_sum]
  have h_int2 : ∫ t in a..b, (∑ i : Fin N, c i * φ i t) ^ 2 = ∑ i : Fin N, c i ^ 2 := by
    have h_eq : (fun t => (∑ i : Fin N, c i * φ i t) ^ 2) =
        fun t => ∑ i : Fin N, ∑ j : Fin N, c i * c j * (φ i t * φ j t) := by
      ext t; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have h_ii2 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        IntervalIntegrable (fun t => ∑ j : Fin N, c i * c j * (φ i t * φ j t)) volume a b :=
      fun i _ => (continuousOn_sum Finset.univ fun j _ =>
        continuousOn_const.mul ((hφ_cont i).mul (hφ_cont j))).intervalIntegrable_of_Icc hab
    rw [h_eq, intervalIntegral_finset_sum h_ii2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h_ii3 : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        IntervalIntegrable (fun t => c i * c j * (φ i t * φ j t)) volume a b := fun j _ =>
      (continuousOn_const.mul ((hφ_cont i).mul (hφ_cont j))).intervalIntegrable_of_Icc hab
    rw [intervalIntegral_finset_sum h_ii3]
    have h_inner : ∀ j : Fin N,
        ∫ t in a..b, c i * c j * (φ i t * φ j t) = if i = j then c i ^ 2 else 0 := fun j => by
      rw [intervalIntegral.integral_const_mul, hφ_ortho i j]
      split_ifs with hij
      · subst hij; ring
      · simp
    simp_rw [h_inner]
    simp
  rw [h_expand, intervalIntegral.integral_add (hg_sq.sub h_g_sum) h_sq_sum,
    intervalIntegral.integral_sub hg_sq h_g_sum, h_int1, h_int2] at h_nn
  linarith

end Helpers

/-- **Part (1a) — Centered KL coefficients**: for a centered `L²` process `X` and any
continuous `e_k` on `[a, b]`, the Karhunen-Loève coefficient `Z_k = ∫ t in a..b, X t ω * e_k t`
has expectation zero: `𝔼[Z_k] = 0`. -/
theorem klCoeff_mean_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) {X : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Ioc a b)).prod μ))
    (hX_L2 : ∀ t ∈ Set.Icc a b, MemLp (X t) 2 μ)
    (hX_center : ∀ t ∈ Set.Icc a b, ∫ ω, X t ω ∂μ = 0)
    {K : ℝ → ℝ → ℝ} (hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc a b))
    (hK_eq : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, K s t = ∫ ω, X s ω * X t ω ∂μ)
    {e : ℝ → ℝ} (he_cont : ContinuousOn e (Set.Icc a b)) :
    ∫ ω, klCoeff X e a b ω ∂μ = 0 := by
  have hK_diag : ContinuousOn (fun t => K t t) (Set.Icc a b) :=
    hK_cont.comp (continuousOn_id.prodMk continuousOn_id) fun t ht => ⟨ht, ht⟩
  obtain ⟨C, _, hC⟩ := continuousOn_sq_bound hab hK_diag
  have hX_bdd : ∀ t ∈ Set.Icc a b, ∫ ω, X t ω ^ 2 ∂μ ≤ C := fun t ht => by
    have h1 : ∫ ω, X t ω ^ 2 ∂μ = K t t := by
      rw [hK_eq t ht t ht]
      refine integral_congr_ae (Eventually.of_forall fun ω => by ring)
    rw [h1]
    exact le_trans (le_abs_self _) (hC t ht)
  have hX_sq := integrable_uncurry_sq_of_memLp μ hX_meas hX_L2 hX_bdd
  have h_int := integrable_prod_mul_fun μ hab hX_meas hX_sq he_cont
  have h_eq : ∫ ω, klCoeff X e a b ω ∂μ = ∫ ω, (∫ t in Set.Ioc a b, X t ω * e t) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp [klCoeff]; rw [intervalIntegral.integral_of_le hab]
  have h_swap := integral_integral_swap
    (show Integrable (Function.uncurry fun t ω => X t ω * e t) _ from h_int)
  rw [h_eq, ← h_swap]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  rw [integral_mul_const, hX_center t (Set.Ioc_subset_Icc_self ht), zero_mul]

/-- **Part (1b) — Orthogonality of KL coefficients**: if `e` is an orthonormal family of
eigenfunctions of the covariance operator `K` with eigenvalues `λ`, then
`𝔼[Z_j * Z_k] = λ_k * δ_{j,k}`. -/
theorem klCoeff_orthogonal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) {X : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Ioc a b)).prod μ))
    (hX_L2 : ∀ t ∈ Set.Icc a b, MemLp (X t) 2 μ)
    {K : ℝ → ℝ → ℝ} (hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc a b))
    (hK_eq : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, K s t = ∫ ω, X s ω * X t ω ∂μ)
    {e : ℕ → ℝ → ℝ} (he_cont : ∀ k, ContinuousOn (e k) (Set.Icc a b))
    (he_ortho : ∀ j k, ∫ t in a..b, e j t * e k t = if j = k then 1 else 0)
    {lam : ℕ → ℝ}
    (h_eig : ∀ k, ∀ s ∈ Set.Icc a b, ∫ t in a..b, K s t * e k t = lam k * e k s)
    (j k : ℕ) :
    ∫ ω, klCoeff X (e j) a b ω * klCoeff X (e k) a b ω ∂μ = if j = k then lam k else 0 := by
  have hK_diag : ContinuousOn (fun t => K t t) (Set.Icc a b) :=
    hK_cont.comp (continuousOn_id.prodMk continuousOn_id) fun t ht => ⟨ht, ht⟩
  obtain ⟨C, _, hC⟩ := continuousOn_sq_bound hab hK_diag
  have hX_bdd : ∀ t ∈ Set.Icc a b, ∫ ω, X t ω ^ 2 ∂μ ≤ C := fun t ht => by
    have h1 : ∫ ω, X t ω ^ 2 ∂μ = K t t := by
      rw [hK_eq t ht t ht]
      refine integral_congr_ae (Eventually.of_forall fun ω => by ring)
    rw [h1]
    exact le_trans (le_abs_self _) (hC t ht)
  have hX_sq := integrable_uncurry_sq_of_memLp μ hX_meas hX_L2 hX_bdd
  rw [integral_klCoeff_mul_klCoeff μ hab hX_meas hX_L2 hX_sq (he_cont j) (he_cont k)]
  have h_inner : ∀ s ∈ Set.Icc a b,
      (∫ t in a..b, (∫ ω, X s ω * X t ω ∂μ) * e k t) * e j s =
        lam k * (e j s * e k s) := fun s hs => by
    have h_ker : ∫ t in a..b, (∫ ω, X s ω * X t ω ∂μ) * e k t =
        ∫ t in a..b, K s t * e k t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht_cc : t ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at ht
      rw [hK_eq s hs t ht_cc]
    rw [h_ker, h_eig k s hs]
    ring
  have h_eq_int : ∫ s in a..b, (∫ t in a..b, (∫ ω, X s ω * X t ω ∂μ) * e k t) * e j s =
      ∫ s in a..b, lam k * (e j s * e k s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs_cc : s ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at hs
    exact h_inner s hs_cc
  rw [h_eq_int, intervalIntegral.integral_const_mul, he_ortho j k]
  split_ifs <;> simp

/-- **Mean-square truncation identity**: for every `t ∈ [a, b]` and every `N : ℕ`,
`𝔼[(X_t - ∑_{k < N} Z_k e_k(t))²] = K(t, t) - ∑_{k < N} λ_k e_k(t)²`. -/
theorem karhunen_loeve_mse_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) {X : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Ioc a b)).prod μ))
    (hX_L2 : ∀ t ∈ Set.Icc a b, MemLp (X t) 2 μ)
    {K : ℝ → ℝ → ℝ} (hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc a b))
    (hK_eq : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, K s t = ∫ ω, X s ω * X t ω ∂μ)
    {e : ℕ → ℝ → ℝ} (he_cont : ∀ k, ContinuousOn (e k) (Set.Icc a b))
    (he_ortho : ∀ j k, ∫ t in a..b, e j t * e k t = if j = k then 1 else 0)
    {lam : ℕ → ℝ}
    (h_eig : ∀ k, ∀ s ∈ Set.Icc a b, ∫ t in a..b, K s t * e k t = lam k * e k s)
    (N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∫ ω, (X t ω - ∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t) ^ 2 ∂μ =
      K t t - ∑ k ∈ Finset.range N, lam k * e k t ^ 2 := by
  have hK_diag : ContinuousOn (fun t => K t t) (Set.Icc a b) :=
    hK_cont.comp (continuousOn_id.prodMk continuousOn_id) fun s hs => ⟨hs, hs⟩
  obtain ⟨C, _, hC⟩ := continuousOn_sq_bound hab hK_diag
  have hX_bdd : ∀ s ∈ Set.Icc a b, ∫ ω, X s ω ^ 2 ∂μ ≤ C := fun s hs => by
    have h1 : ∫ ω, X s ω ^ 2 ∂μ = K s s := by
      rw [hK_eq s hs s hs]
      refine integral_congr_ae (Eventually.of_forall fun ω => by ring)
    rw [h1]
    exact le_trans (le_abs_self _) (hC s hs)
  have hX_sq := integrable_uncurry_sq_of_memLp μ hX_meas hX_L2 hX_bdd
  have hZ_L2 : ∀ k, MemLp (klCoeff X (e k) a b) 2 μ :=
    fun k => klCoeff_memLp μ hab hX_meas hX_sq (he_cont k)
  have hXt_sq : Integrable (fun ω => X t ω ^ 2) μ := (hX_L2 t ht).integrable_sq
  have h_sum_cross : Integrable (fun ω => ∑ k ∈ Finset.range N,
      2 * e k t * (X t ω * klCoeff X (e k) a b ω)) μ :=
    integrable_sum (Finset.range N) fun k _ =>
      ((hX_L2 t ht).integrable_mul (hZ_L2 k)).const_mul (2 * e k t)
  have h_prod_int : ∀ j k, Integrable (fun ω =>
      e j t * e k t * (klCoeff X (e j) a b ω * klCoeff X (e k) a b ω)) μ :=
    fun j k => ((hZ_L2 j).integrable_mul (hZ_L2 k)).const_mul (e j t * e k t)
  have h_sum_prod : Integrable (fun ω => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      e j t * e k t * (klCoeff X (e j) a b ω * klCoeff X (e k) a b ω)) μ :=
    integrable_sum (Finset.range N) fun j _ => integrable_sum (Finset.range N) fun k _ => h_prod_int j k
  have h_expand : (fun ω => (X t ω - ∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t) ^ 2) =
      fun ω => X t ω ^ 2 -
        (∑ k ∈ Finset.range N, 2 * e k t * (X t ω * klCoeff X (e k) a b ω)) +
        (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          e j t * e k t * (klCoeff X (e j) a b ω * klCoeff X (e k) a b ω)) := by
    ext ω
    have h1 : 2 * X t ω * ∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t =
        ∑ k ∈ Finset.range N, 2 * e k t * (X t ω * klCoeff X (e k) a b ω) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have h2 : (∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t) ^ 2 =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          e j t * e k t * (klCoeff X (e j) a b ω * klCoeff X (e k) a b ω) := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    linarith [show (X t ω - ∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t) ^ 2 =
      X t ω ^ 2 - 2 * X t ω * (∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t) +
        (∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t) ^ 2 by ring]
  rw [h_expand, integral_add (f := fun ω => X t ω ^ 2 -
      ∑ k ∈ Finset.range N, 2 * e k t * (X t ω * klCoeff X (e k) a b ω))
    (g := fun ω => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      e j t * e k t * (klCoeff X (e j) a b ω * klCoeff X (e k) a b ω))
    (hXt_sq.sub h_sum_cross) h_sum_prod,
    integral_sub (f := fun ω => X t ω ^ 2) (g := fun ω => ∑ k ∈ Finset.range N,
      2 * e k t * (X t ω * klCoeff X (e k) a b ω)) hXt_sq h_sum_cross]
  have h_term1 : ∫ ω, X t ω ^ 2 ∂μ = K t t := by
    rw [hK_eq t ht t ht]
    refine integral_congr_ae (Eventually.of_forall fun ω => by ring)
  have h_term2 : ∫ ω, ∑ k ∈ Finset.range N, 2 * e k t * (X t ω * klCoeff X (e k) a b ω) ∂μ =
      2 * ∑ k ∈ Finset.range N, lam k * e k t ^ 2 := by
    have h_int_k : ∀ k ∈ Finset.range N,
        Integrable (fun ω => 2 * e k t * (X t ω * klCoeff X (e k) a b ω)) μ := fun k _ =>
      ((hX_L2 t ht).integrable_mul (hZ_L2 k)).const_mul (2 * e k t)
    rw [integral_sum (Finset.range N) h_int_k]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_klCoeff_mul_right μ hab hX_meas hX_L2 hX_sq ht (he_cont k)]
    have h_ker : ∫ s in a..b, (∫ ω, X t ω * X s ω ∂μ) * e k s = ∫ s in a..b, K t s * e k s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs_cc : s ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at hs
      rw [hK_eq t ht s hs_cc]
    rw [h_ker, h_eig k t ht]
    ring
  have h_term3 : ∫ ω, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      e j t * e k t * (klCoeff X (e j) a b ω * klCoeff X (e k) a b ω) ∂μ =
      ∑ k ∈ Finset.range N, lam k * e k t ^ 2 := by
    have h_int_j : ∀ j ∈ Finset.range N, Integrable (fun ω => ∑ k ∈ Finset.range N,
        e j t * e k t * (klCoeff X (e j) a b ω * klCoeff X (e k) a b ω)) μ :=
      fun j _ => integrable_sum (Finset.range N) fun k _ => h_prod_int j k
    rw [integral_sum (Finset.range N) h_int_j]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_sum (Finset.range N) fun k _ => h_prod_int j k]
    have h_jk : ∀ k, ∫ ω, e j t * e k t * (klCoeff X (e j) a b ω * klCoeff X (e k) a b ω) ∂μ =
        if j = k then lam j * e j t ^ 2 else 0 := fun k => by
      rw [integral_const_mul, klCoeff_orthogonal μ hab hX_meas hX_L2 hK_cont hK_eq he_cont he_ortho
        h_eig j k]
      split_ifs with hjk
      · subst hjk; ring
      · simp
    simp_rw [h_jk]; simp [hj]
  rw [h_term1, h_term2, h_term3]
  ring

/-- **Part (2a) — Karhunen-Loève expansion (uniform mean-square convergence)**:
`sup_{t ∈ [a, b]} 𝔼[(X_t - ∑_{k < N} Z_k e_k(t))²] → 0` as `N → ∞`, expressed uniformly over
`t ∈ [a, b]`. -/
theorem karhunen_loeve_expansion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) {X : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Ioc a b)).prod μ))
    (hX_L2 : ∀ t ∈ Set.Icc a b, MemLp (X t) 2 μ)
    {K : ℝ → ℝ → ℝ} (hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc a b))
    (hK_eq : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, K s t = ∫ ω, X s ω * X t ω ∂μ)
    {e : ℕ → ℝ → ℝ} (he_cont : ∀ k, ContinuousOn (e k) (Set.Icc a b))
    (he_ortho : ∀ j k, ∫ t in a..b, e j t * e k t = if j = k then 1 else 0)
    {lam : ℕ → ℝ}
    (h_eig : ∀ k, ∀ s ∈ Set.Icc a b, ∫ t in a..b, K s t * e k t = lam k * e k s)
    (h_mercer : TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) => ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2)
      (Function.uncurry K) atTop (Set.Icc a b ×ˢ Set.Icc a b)) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Set.Icc a b,
      ∫ ω, (X t ω - ∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t) ^ 2 ∂μ < ε := by
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at h_mercer
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h_mercer ε hε)
  refine ⟨N₀, fun N hN t ht => ?_⟩
  rw [karhunen_loeve_mse_eq μ hab hX_meas hX_L2 hK_cont hK_eq he_cont he_ortho h_eig N ht]
  have h_dist := hN₀ N hN (t, t) ⟨ht, ht⟩
  rw [Real.dist_eq] at h_dist
  have h_eq : Function.uncurry K (t, t) - ∑ k ∈ Finset.range N, lam k * e k t * e k t =
      K t t - ∑ k ∈ Finset.range N, lam k * e k t ^ 2 := by
    dsimp [Function.uncurry]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [← h_eq]
  exact lt_of_le_of_lt (le_abs_self _) h_dist

/-- **Part (2b) — Karhunen-Loève expansion (supremum form)**:
`Tendsto (fun N => sSup ((fun t => 𝔼[(X_t - ∑_{k < N} Z_k e_k(t))²]) '' Set.Icc a b)) atTop (𝓝 0)`. -/
theorem karhunen_loeve_sup_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) {X : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Ioc a b)).prod μ))
    (hX_L2 : ∀ t ∈ Set.Icc a b, MemLp (X t) 2 μ)
    {K : ℝ → ℝ → ℝ} (hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc a b))
    (hK_eq : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, K s t = ∫ ω, X s ω * X t ω ∂μ)
    {e : ℕ → ℝ → ℝ} (he_cont : ∀ k, ContinuousOn (e k) (Set.Icc a b))
    (he_ortho : ∀ j k, ∫ t in a..b, e j t * e k t = if j = k then 1 else 0)
    {lam : ℕ → ℝ}
    (h_eig : ∀ k, ∀ s ∈ Set.Icc a b, ∫ t in a..b, K s t * e k t = lam k * e k s)
    (h_mercer : TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) => ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2)
      (Function.uncurry K) atTop (Set.Icc a b ×ˢ Set.Icc a b)) :
    Tendsto (fun N => sSup ((fun t =>
      ∫ ω, (X t ω - ∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t) ^ 2 ∂μ) '' Set.Icc a b))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := karhunen_loeve_expansion μ hab hX_meas hX_L2 hK_cont hK_eq he_cont he_ortho
    h_eig h_mercer (ε / 2) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have h_ne : ((fun t => ∫ ω, (X t ω -
      ∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t) ^ 2 ∂μ) '' Set.Icc a b).Nonempty :=
    ⟨_, ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩⟩
  have h_nn : 0 ≤ sSup ((fun t => ∫ ω, (X t ω -
      ∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t) ^ 2 ∂μ) '' Set.Icc a b) := by
    refine le_csSup_of_le ⟨ε / 2, ?_⟩ ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩
      (integral_nonneg fun _ => sq_nonneg _)
    rintro y ⟨t, ht, rfl⟩
    exact (hN₀ N hN t ht).le
  rw [abs_of_nonneg h_nn]
  have h_le : sSup ((fun t => ∫ ω, (X t ω -
      ∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t) ^ 2 ∂μ) '' Set.Icc a b) ≤ ε / 2 := by
    refine csSup_le h_ne ?_
    rintro y ⟨t, ht, rfl⟩
    exact (hN₀ N hN t ht).le
  linarith

/-- **Part (3) — Karhunen-Loève truncation optimality**:
Among all `N`-dimensional orthonormal systems `{φ_0, ..., φ_{N-1}}` on `[a, b]`, the top `N` KL
eigenfunctions (ordered with nonincreasing eigenvalues `lam`) minimize the total integrated
mean-square error `∫ t in a..b, 𝔼[(X_t - ∑_{i} ⟨X, φ_i⟩ φ_i(t))²]`. -/
theorem karhunen_loeve_optimal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) {X : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Ioc a b)).prod μ))
    (hX_L2 : ∀ t ∈ Set.Icc a b, MemLp (X t) 2 μ)
    {K : ℝ → ℝ → ℝ} (hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc a b))
    (hK_eq : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, K s t = ∫ ω, X s ω * X t ω ∂μ)
    {e : ℕ → ℝ → ℝ} (he_cont : ∀ k, ContinuousOn (e k) (Set.Icc a b))
    (he_ortho : ∀ j k, ∫ t in a..b, e j t * e k t = if j = k then 1 else 0)
    {lam : ℕ → ℝ} (hlam_anti : Antitone lam)
    (h_eig : ∀ k, ∀ s ∈ Set.Icc a b, ∫ t in a..b, K s t * e k t = lam k * e k s)
    (h_mercer : TendstoUniformlyOn
      (fun M (p : ℝ × ℝ) => ∑ k ∈ Finset.range M, lam k * e k p.1 * e k p.2)
      (Function.uncurry K) atTop (Set.Icc a b ×ˢ Set.Icc a b))
    {N : ℕ} {φ : Fin N → ℝ → ℝ} (hφ_cont : ∀ i, ContinuousOn (φ i) (Set.Icc a b))
    (hφ_ortho : ∀ i j, ∫ t in a..b, φ i t * φ j t = if i = j then 1 else 0) :
    (∫ t in a..b, ∫ ω, (X t ω - ∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t) ^ 2 ∂μ) ≤
      ∫ t in a..b, ∫ ω, (X t ω - ∑ i : Fin N, klCoeff X (φ i) a b ω * φ i t) ^ 2 ∂μ := by
  have hK_diag : ContinuousOn (fun t => K t t) (Set.Icc a b) :=
    hK_cont.comp (continuousOn_id.prodMk continuousOn_id) fun s hs => ⟨hs, hs⟩
  obtain ⟨C, _, hC⟩ := continuousOn_sq_bound hab hK_diag
  have hX_bdd : ∀ s ∈ Set.Icc a b, ∫ ω, X s ω ^ 2 ∂μ ≤ C := fun s hs => by
    have h1 : ∫ ω, X s ω ^ 2 ∂μ = K s s := by
      rw [hK_eq s hs s hs]
      refine integral_congr_ae (Eventually.of_forall fun ω => by ring)
    rw [h1]
    exact le_trans (le_abs_self _) (hC s hs)
  have hX_sq := integrable_uncurry_sq_of_memLp μ hX_meas hX_L2 hX_bdd
  -- Nonnegativity of `lam k` via `lam k = 𝔼[Z_k^2]`.
  have hlam_nn : ∀ k, 0 ≤ lam k := fun k => by
    have h_eq := klCoeff_orthogonal μ hab hX_meas hX_L2 hK_cont hK_eq he_cont he_ortho h_eig k k
    simp only [↓reduceIte] at h_eq
    rw [← h_eq]
    exact integral_nonneg fun ω => mul_self_nonneg _
  -- Compute integrated MSE for the KL truncation.
  have h_kl_err :
      (∫ t in a..b, ∫ ω, (X t ω - ∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t) ^ 2 ∂μ) =
        (∫ t in a..b, K t t) - ∑ k ∈ Finset.range N, lam k := by
    have h_pt : Set.EqOn
        (fun t => ∫ ω, (X t ω - ∑ k ∈ Finset.range N, klCoeff X (e k) a b ω * e k t) ^ 2 ∂μ)
        (fun t => K t t - ∑ k ∈ Finset.range N, lam k * e k t ^ 2) (Set.uIcc a b) := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact karhunen_loeve_mse_eq μ hab hX_meas hX_L2 hK_cont hK_eq he_cont he_ortho h_eig N ht
    rw [intervalIntegral.integral_congr h_pt]
    have h_int_sum : IntervalIntegrable (fun t => ∑ k ∈ Finset.range N, lam k * e k t ^ 2)
        volume a b :=
      intervalIntegrable_sum (Finset.range N) fun k _ =>
        (continuousOn_const.mul ((he_cont k).pow 2)).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_sub (hK_diag.intervalIntegrable_of_Icc hab) h_int_sum]
    congr 1
    have h_ii_kl : ∀ k ∈ Finset.range N,
        IntervalIntegrable (fun t => lam k * e k t ^ 2) volume a b := fun k _ =>
      (continuousOn_const.mul ((he_cont k).pow 2)).intervalIntegrable_of_Icc hab
    rw [intervalIntegral_finset_sum h_ii_kl]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]
    have hek : ∫ t in a..b, e k t ^ 2 = 1 := by
      simpa [sq] using he_ortho k k
    rw [hek, mul_one]
  -- Compute integrated MSE for any orthonormal system `φ`.
  have h_phi_pt : ∀ t ∈ Set.Icc a b,
      ∫ ω, (X t ω - ∑ i : Fin N, klCoeff X (φ i) a b ω * φ i t) ^ 2 ∂μ =
        K t t -
        2 * ∑ i : Fin N, (∫ s in a..b, K t s * φ i s) * φ i t +
        ∑ i : Fin N, ∑ j : Fin N,
          (∫ s in a..b, (∫ u in a..b, K s u * φ j u) * φ i s) * φ i t * φ j t := by
    intro t ht
    have hZ_L2 : ∀ i, MemLp (klCoeff X (φ i) a b) 2 μ :=
      fun i => klCoeff_memLp μ hab hX_meas hX_sq (hφ_cont i)
    have hXt_sq : Integrable (fun ω => X t ω ^ 2) μ := (hX_L2 t ht).integrable_sq
    have h_sum_cross : Integrable (fun ω => ∑ i : Fin N,
        2 * φ i t * (X t ω * klCoeff X (φ i) a b ω)) μ :=
      integrable_sum _ fun i _ =>
        ((hX_L2 t ht).integrable_mul (hZ_L2 i)).const_mul (2 * φ i t)
    have h_prod_int : ∀ i j, Integrable (fun ω =>
        φ i t * φ j t * (klCoeff X (φ i) a b ω * klCoeff X (φ j) a b ω)) μ :=
      fun i j => ((hZ_L2 i).integrable_mul (hZ_L2 j)).const_mul (φ i t * φ j t)
    have h_sum_prod : Integrable (fun ω => ∑ i : Fin N, ∑ j : Fin N,
        φ i t * φ j t * (klCoeff X (φ i) a b ω * klCoeff X (φ j) a b ω)) μ :=
      integrable_sum _ fun i _ => integrable_sum _ fun j _ => h_prod_int i j
    have h_expand : (fun ω => (X t ω - ∑ i : Fin N, klCoeff X (φ i) a b ω * φ i t) ^ 2) =
        fun ω => X t ω ^ 2 -
          (∑ i : Fin N, 2 * φ i t * (X t ω * klCoeff X (φ i) a b ω)) +
          (∑ i : Fin N, ∑ j : Fin N,
            φ i t * φ j t * (klCoeff X (φ i) a b ω * klCoeff X (φ j) a b ω)) := by
      ext ω
      have h1 : 2 * X t ω * ∑ i : Fin N, klCoeff X (φ i) a b ω * φ i t =
          ∑ i : Fin N, 2 * φ i t * (X t ω * klCoeff X (φ i) a b ω) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have h2 : (∑ i : Fin N, klCoeff X (φ i) a b ω * φ i t) ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N,
            φ i t * φ j t * (klCoeff X (φ i) a b ω * klCoeff X (φ j) a b ω) := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      linarith [show (X t ω - ∑ i : Fin N, klCoeff X (φ i) a b ω * φ i t) ^ 2 =
        X t ω ^ 2 - 2 * X t ω * (∑ i : Fin N, klCoeff X (φ i) a b ω * φ i t) +
          (∑ i : Fin N, klCoeff X (φ i) a b ω * φ i t) ^ 2 by ring]
    rw [h_expand, integral_add (f := fun ω => X t ω ^ 2 -
        ∑ i : Fin N, 2 * φ i t * (X t ω * klCoeff X (φ i) a b ω))
      (g := fun ω => ∑ i : Fin N, ∑ j : Fin N,
        φ i t * φ j t * (klCoeff X (φ i) a b ω * klCoeff X (φ j) a b ω))
      (hXt_sq.sub h_sum_cross) h_sum_prod,
      integral_sub (f := fun ω => X t ω ^ 2) (g := fun ω => ∑ i : Fin N,
        2 * φ i t * (X t ω * klCoeff X (φ i) a b ω)) hXt_sq h_sum_cross]
    have h_t1 : ∫ ω, X t ω ^ 2 ∂μ = K t t := by
      rw [hK_eq t ht t ht]
      refine integral_congr_ae (Eventually.of_forall fun ω => by ring)
    have h_t2 : ∫ ω, ∑ i : Fin N, 2 * φ i t * (X t ω * klCoeff X (φ i) a b ω) ∂μ =
        2 * ∑ i : Fin N, (∫ s in a..b, K t s * φ i s) * φ i t := by
      have h_int_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          Integrable (fun ω => 2 * φ i t * (X t ω * klCoeff X (φ i) a b ω)) μ := fun i _ =>
        ((hX_L2 t ht).integrable_mul (hZ_L2 i)).const_mul (2 * φ i t)
      rw [integral_sum Finset.univ h_int_i]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_klCoeff_mul_right μ hab hX_meas hX_L2 hX_sq ht (hφ_cont i)]
      have h_ker : ∫ s in a..b, (∫ ω, X t ω * X s ω ∂μ) * φ i s = ∫ s in a..b, K t s * φ i s := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hs_cc : s ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at hs
        rw [hK_eq t ht s hs_cc]
      rw [h_ker]; ring
    have h_t3 : ∫ ω, ∑ i : Fin N, ∑ j : Fin N,
        φ i t * φ j t * (klCoeff X (φ i) a b ω * klCoeff X (φ j) a b ω) ∂μ =
        ∑ i : Fin N, ∑ j : Fin N,
          (∫ s in a..b, (∫ u in a..b, K s u * φ j u) * φ i s) * φ i t * φ j t := by
      have h_int_i : ∀ i ∈ (Finset.univ : Finset (Fin N)), Integrable (fun ω => ∑ j : Fin N,
          φ i t * φ j t * (klCoeff X (φ i) a b ω * klCoeff X (φ j) a b ω)) μ :=
        fun i _ => integrable_sum Finset.univ fun j _ => h_prod_int i j
      rw [integral_sum Finset.univ h_int_i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sum Finset.univ fun j _ => h_prod_int i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul,
        integral_klCoeff_mul_klCoeff μ hab hX_meas hX_L2 hX_sq (hφ_cont i) (hφ_cont j)]
      have h_ker : ∫ s in a..b, (∫ u in a..b, (∫ ω, X s ω * X u ω ∂μ) * φ j u) * φ i s =
          ∫ s in a..b, (∫ u in a..b, K s u * φ j u) * φ i s := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hs_cc : s ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at hs
        congr 1
        refine intervalIntegral.integral_congr fun u hu => ?_
        have hu_cc : u ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at hu
        rw [hK_eq s hs_cc u hu_cc]
      rw [h_ker]; ring
    rw [h_t1, h_t2, h_t3]
  -- Continuity of `t ↦ ∫ s in a..b, K t s * φ i s` on `[a, b]`.
  have hT_cont : ∀ i : Fin N, ContinuousOn (fun t => ∫ s in a..b, K t s * φ i s) (Set.Icc a b) := by
    intro i
    have h_joint : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2 * φ i p.2) (Set.Icc a b ×ˢ Set.Icc a b) :=
      hK_cont.mul ((hφ_cont i).comp continuousOn_snd fun _ hp => hp.2)
    exact continuousOn_intervalIntegral_of_Icc hab h_joint
  have h_phi_err :
      (∫ t in a..b, ∫ ω, (X t ω - ∑ i : Fin N, klCoeff X (φ i) a b ω * φ i t) ^ 2 ∂μ) =
        (∫ t in a..b, K t t) -
          ∑ i : Fin N, ∫ t in a..b, (∫ s in a..b, K t s * φ i s) * φ i t := by
    have h_eq : Set.EqOn
        (fun t => ∫ ω, (X t ω - ∑ i : Fin N, klCoeff X (φ i) a b ω * φ i t) ^ 2 ∂μ)
        (fun t => K t t -
          2 * ∑ i : Fin N, (∫ s in a..b, K t s * φ i s) * φ i t +
          ∑ i : Fin N, ∑ j : Fin N,
            (∫ s in a..b, (∫ u in a..b, K s u * φ j u) * φ i s) * φ i t * φ j t)
        (Set.uIcc a b) := fun t ht => h_phi_pt t (by rwa [Set.uIcc_of_le hab] at ht)
    rw [intervalIntegral.integral_congr h_eq]
    have h_int_cross : IntervalIntegrable
        (fun t => 2 * ∑ i : Fin N, (∫ s in a..b, K t s * φ i s) * φ i t) volume a b :=
      (continuousOn_const.mul (continuousOn_sum Finset.univ fun i _ =>
        (hT_cont i).mul (hφ_cont i))).intervalIntegrable_of_Icc hab
    have h_int_quad : IntervalIntegrable (fun t => ∑ i : Fin N, ∑ j : Fin N,
        (∫ s in a..b, (∫ u in a..b, K s u * φ j u) * φ i s) * φ i t * φ j t) volume a b :=
      (continuousOn_sum Finset.univ fun i _ => continuousOn_sum Finset.univ fun j _ =>
        (continuousOn_const.mul (hφ_cont i)).mul (hφ_cont j)).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_add
      ((hK_diag.intervalIntegrable_of_Icc hab).sub h_int_cross) h_int_quad,
      intervalIntegral.integral_sub (hK_diag.intervalIntegrable_of_Icc hab) h_int_cross]
    have h_int_cross_val :
        ∫ t in a..b, 2 * ∑ i : Fin N, (∫ s in a..b, K t s * φ i s) * φ i t =
          2 * ∑ i : Fin N, ∫ t in a..b, (∫ s in a..b, K t s * φ i s) * φ i t := by
      have h_ii_c : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          IntervalIntegrable (fun t => (∫ s in a..b, K t s * φ i s) * φ i t) volume a b :=
        fun i _ => ((hT_cont i).mul (hφ_cont i)).intervalIntegrable_of_Icc hab
      rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum h_ii_c]
    have h_int_quad_val :
        ∫ t in a..b, ∑ i : Fin N, ∑ j : Fin N,
            (∫ s in a..b, (∫ u in a..b, K s u * φ j u) * φ i s) * φ i t * φ j t =
          ∑ i : Fin N, ∫ t in a..b, (∫ s in a..b, K t s * φ i s) * φ i t := by
      have h_ii_q1 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          IntervalIntegrable (fun t => ∑ j : Fin N,
            (∫ s in a..b, (∫ u in a..b, K s u * φ j u) * φ i s) * φ i t * φ j t) volume a b :=
        fun i _ => (continuousOn_sum Finset.univ fun j _ =>
          (continuousOn_const.mul (hφ_cont i)).mul (hφ_cont j)).intervalIntegrable_of_Icc hab
      rw [intervalIntegral_finset_sum h_ii_q1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h_ii_q2 : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          IntervalIntegrable (fun t =>
            (∫ s in a..b, (∫ u in a..b, K s u * φ j u) * φ i s) * φ i t * φ j t) volume a b :=
        fun j _ => ((continuousOn_const.mul (hφ_cont i)).mul (hφ_cont j)).intervalIntegrable_of_Icc hab
      rw [intervalIntegral_finset_sum h_ii_q2]
      have h_inner : ∀ j : Fin N,
          ∫ t in a..b, (∫ s in a..b, (∫ u in a..b, K s u * φ j u) * φ i s) * φ i t * φ j t =
            if i = j then ∫ t in a..b, (∫ s in a..b, K t s * φ i s) * φ i t else 0 := fun j => by
        have h_assoc : (fun t => (∫ s in a..b, (∫ u in a..b, K s u * φ j u) * φ i s) * φ i t * φ j t) =
            fun t => (∫ s in a..b, (∫ u in a..b, K s u * φ j u) * φ i s) * (φ i t * φ j t) := by
          ext t; ring
        rw [h_assoc, intervalIntegral.integral_const_mul, hφ_ortho i j]
        split_ifs with hij
        · subst hij; ring
        · simp
      simp_rw [h_inner]; simp
    rw [h_int_cross_val, h_int_quad_val]
    ring
  rw [h_kl_err, h_phi_err]
  -- Now it suffices to prove `∑ i : Fin N, ⟨T_K φ_i, φ_i⟩ ≤ ∑ k < N, lam k`.
  suffices h_trace : ∑ i : Fin N, ∫ t in a..b, (∫ s in a..b, K t s * φ i s) * φ i t ≤
      ∑ k ∈ Finset.range N, lam k by
    linarith
  -- Express `⟨T_K φ_i, φ_i⟩` via Mercer's expansion: `∑' k, lam k * c_{i, k}^2`.
  let c : Fin N → ℕ → ℝ := fun i k => ∫ t in a..b, φ i t * e k t
  have h_quad_mercer : ∀ i : Fin N,
      Tendsto (fun M => ∑ k ∈ Finset.range M, lam k * c i k ^ 2) atTop
        (𝓝 (∫ t in a..b, (∫ s in a..b, K t s * φ i s) * φ i t)) := by
    intro i
    -- Use uniform convergence of Mercer's series on `[a, b] × [a, b]`.
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M_φ, _, hM_φ⟩ := continuousOn_sq_bound hab (hφ_cont i)
    have h_len_pos : 0 < (b - a + 1) ^ 2 * (M_φ + 1) ^ 2 := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at h_mercer
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (h_mercer (ε / ((b - a + 1) ^ 2 * (M_φ + 1) ^ 2)) (div_pos hε h_len_pos))
    refine ⟨M₀, fun M hM => ?_⟩
    have h_sum_eq : ∑ k ∈ Finset.range M, lam k * c i k ^ 2 =
        ∫ t in a..b, (∫ s in a..b,
          (∑ k ∈ Finset.range M, lam k * e k t * e k s) * φ i s) * φ i t := by
      have h_int_s : ∀ t : ℝ,
          ∫ s in a..b, (∑ k ∈ Finset.range M, lam k * e k t * e k s) * φ i s =
            ∑ k ∈ Finset.range M, lam k * e k t * c i k := fun t => by
        have h_eq : (fun s => (∑ k ∈ Finset.range M, lam k * e k t * e k s) * φ i s) =
            fun s => ∑ k ∈ Finset.range M, (lam k * e k t) * (φ i s * e k s) := by
          ext s; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        have h_ii_s : ∀ k ∈ Finset.range M,
            IntervalIntegrable (fun s => lam k * e k t * (φ i s * e k s)) volume a b := fun k _ =>
          (continuousOn_const.mul ((hφ_cont i).mul (he_cont k))).intervalIntegrable_of_Icc hab
        rw [h_eq, intervalIntegral_finset_sum h_ii_s]
        refine Finset.sum_congr rfl fun k _ => by rw [intervalIntegral.integral_const_mul]
      simp_rw [h_int_s]
      have h_eq2 : (fun t => (∑ k ∈ Finset.range M, lam k * e k t * c i k) * φ i t) =
          fun t => ∑ k ∈ Finset.range M, (lam k * c i k) * (φ i t * e k t) := by
        ext t; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      have h_ii_t : ∀ k ∈ Finset.range M,
          IntervalIntegrable (fun t => (lam k * c i k) * (φ i t * e k t)) volume a b := fun k _ =>
        (continuousOn_const.mul ((hφ_cont i).mul (he_cont k))).intervalIntegrable_of_Icc hab
      rw [h_eq2, intervalIntegral_finset_sum h_ii_t]
      refine Finset.sum_congr rfl fun k _ => by
        rw [intervalIntegral.integral_const_mul]; dsimp [c]; ring
    rw [h_sum_eq, Real.dist_eq]
    have h_diff_int :
        (∫ t in a..b, (∫ s in a..b, (∑ k ∈ Finset.range M, lam k * e k t * e k s) * φ i s) * φ i t) -
          (∫ t in a..b, (∫ s in a..b, K t s * φ i s) * φ i t) =
          ∫ t in a..b, (∫ s in a..b,
            ((∑ k ∈ Finset.range M, lam k * e k t * e k s) - K t s) * φ i s) * φ i t := by
      have hS_cont : ContinuousOn (fun p : ℝ × ℝ =>
          (∑ k ∈ Finset.range M, lam k * e k p.1 * e k p.2) * φ i p.2)
          (Set.Icc a b ×ˢ Set.Icc a b) :=
        ((continuousOn_sum (Finset.range M) fun k _ =>
          (continuousOn_const.mul ((he_cont k).comp continuousOn_fst
            fun _ hp => (Set.mem_prod.mp hp).1)).mul
            ((he_cont k).comp continuousOn_snd
            fun _ hp => (Set.mem_prod.mp hp).2))).mul
          ((hφ_cont i).comp continuousOn_snd fun _ hp => (Set.mem_prod.mp hp).2)
      have hTS_cont : ContinuousOn (fun t =>
          ∫ s in a..b, (∑ k ∈ Finset.range M, lam k * e k t * e k s) * φ i s) (Set.Icc a b) :=
        continuousOn_intervalIntegral_of_Icc hab
          (F := fun t s => (∑ k ∈ Finset.range M, lam k * e k t * e k s) * φ i s) hS_cont
      rw [← intervalIntegral.integral_sub
        (f := fun t => (∫ s in a..b, (∑ k ∈ Finset.range M, lam k * e k t * e k s) * φ i s) * φ i t)
        (g := fun t => (∫ s in a..b, K t s * φ i s) * φ i t)
        ((hTS_cont.mul (hφ_cont i)).intervalIntegrable_of_Icc hab)
        (((hT_cont i).mul (hφ_cont i)).intervalIntegrable_of_Icc hab)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht_cc : t ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at ht
      rw [← sub_mul]
      congr 1
      have h1 : IntervalIntegrable (fun s => (∑ k ∈ Finset.range M, lam k * e k t * e k s) * φ i s)
          volume a b :=
        ((continuousOn_sum (Finset.range M) fun k _ =>
          continuousOn_const.mul (he_cont k)).mul (hφ_cont i)).intervalIntegrable_of_Icc hab
      have h2 : IntervalIntegrable (fun s => K t s * φ i s) volume a b :=
        ((hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs => ⟨ht_cc, hs⟩).mul (hφ_cont i)).intervalIntegrable_of_Icc hab
      rw [← intervalIntegral.integral_sub h1 h2]
      refine intervalIntegral.integral_congr fun s _ => by ring
    rw [h_diff_int]
    have h_inner_bound : ∀ t ∈ Set.Icc a b,
        |(∫ s in a..b, ((∑ k ∈ Finset.range M, lam k * e k t * e k s) - K t s) * φ i s) * φ i t| ≤
          (b - a) * (ε / ((b - a + 1) ^ 2 * (M_φ + 1) ^ 2)) * (M_φ + 1) ^ 2 := by
      intro t ht
      rw [abs_mul]
      have h_s_bound : |∫ s in a..b, ((∑ k ∈ Finset.range M, lam k * e k t * e k s) - K t s) * φ i s| ≤
          (b - a) * ((ε / ((b - a + 1) ^ 2 * (M_φ + 1) ^ 2)) * (M_φ + 1)) := by
        have h_int_sub : IntervalIntegrable (fun s =>
            ((∑ k ∈ Finset.range M, lam k * e k t * e k s) - K t s) * φ i s) volume a b :=
          (((continuousOn_sum (Finset.range M) fun k _ =>
            continuousOn_const.mul (he_cont k)).sub
            (hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun s hs => ⟨ht, hs⟩)).mul (hφ_cont i)).intervalIntegrable_of_Icc hab
        calc |∫ s in a..b, ((∑ k ∈ Finset.range M, lam k * e k t * e k s) - K t s) * φ i s|
            ≤ ∫ s in a..b, |((∑ k ∈ Finset.range M, lam k * e k t * e k s) - K t s) * φ i s| :=
              intervalIntegral.abs_integral_le_integral_abs hab
          _ ≤ ∫ _s in a..b, (ε / ((b - a + 1) ^ 2 * (M_φ + 1) ^ 2)) * (M_φ + 1) := by
              refine intervalIntegral.integral_mono_on hab h_int_sub.abs
                intervalIntegrable_const fun s hs => ?_
              rw [abs_mul]
              have h_dist := hM₀ M hM (t, s) ⟨ht, hs⟩
              rw [Real.dist_eq, abs_sub_comm] at h_dist
              exact mul_le_mul h_dist.le (le_trans (hM_φ s hs) (by linarith))
                (abs_nonneg _) (by positivity)
          _ = (b - a) * ((ε / ((b - a + 1) ^ 2 * (M_φ + 1) ^ 2)) * (M_φ + 1)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
      calc |∫ s in a..b, ((∑ k ∈ Finset.range M, lam k * e k t * e k s) - K t s) * φ i s| * |φ i t|
          ≤ ((b - a) * ((ε / ((b - a + 1) ^ 2 * (M_φ + 1) ^ 2)) * (M_φ + 1))) * (M_φ + 1) :=
            mul_le_mul h_s_bound (le_trans (hM_φ t ht) (by linarith)) (abs_nonneg _) (by positivity)
        _ = (b - a) * (ε / ((b - a + 1) ^ 2 * (M_φ + 1) ^ 2)) * (M_φ + 1) ^ 2 := by ring
    have h_outer_int : IntervalIntegrable (fun t =>
        (∫ s in a..b, ((∑ k ∈ Finset.range M, lam k * e k t * e k s) - K t s) * φ i s) * φ i t)
        volume a b := by
      have h_diff_joint : ContinuousOn (fun p : ℝ × ℝ =>
          ((∑ k ∈ Finset.range M, lam k * e k p.1 * e k p.2) - K p.1 p.2) * φ i p.2)
          (Set.Icc a b ×ˢ Set.Icc a b) :=
        (((continuousOn_sum (Finset.range M) fun k _ =>
          (continuousOn_const.mul ((he_cont k).comp continuousOn_fst
            fun _ hp => (Set.mem_prod.mp hp).1)).mul
            ((he_cont k).comp continuousOn_snd
            fun _ hp => (Set.mem_prod.mp hp).2)).sub hK_cont)).mul
          ((hφ_cont i).comp continuousOn_snd fun _ hp => (Set.mem_prod.mp hp).2)
      exact ((continuousOn_intervalIntegral_of_Icc hab
        (F := fun t s => ((∑ k ∈ Finset.range M, lam k * e k t * e k s) - K t s) * φ i s)
        h_diff_joint).mul (hφ_cont i)).intervalIntegrable_of_Icc hab
    calc |∫ t in a..b, (∫ s in a..b,
            ((∑ k ∈ Finset.range M, lam k * e k t * e k s) - K t s) * φ i s) * φ i t|
        ≤ ∫ t in a..b, |(∫ s in a..b,
            ((∑ k ∈ Finset.range M, lam k * e k t * e k s) - K t s) * φ i s) * φ i t| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _t in a..b, (b - a) * (ε / ((b - a + 1) ^ 2 * (M_φ + 1) ^ 2)) * (M_φ + 1) ^ 2 :=
          intervalIntegral.integral_mono_on hab h_outer_int.abs intervalIntegrable_const
            h_inner_bound
      _ = (b - a) ^ 2 * (M_φ + 1) ^ 2 * (ε / ((b - a + 1) ^ 2 * (M_φ + 1) ^ 2)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ < ε := by
          have h1 : (b - a) ^ 2 * (M_φ + 1) ^ 2 < (b - a + 1) ^ 2 * (M_φ + 1) ^ 2 := by
            gcongr
            · linarith [sub_nonneg.mpr hab]
          calc (b - a) ^ 2 * (M_φ + 1) ^ 2 * (ε / ((b - a + 1) ^ 2 * (M_φ + 1) ^ 2))
              < ((b - a + 1) ^ 2 * (M_φ + 1) ^ 2) * (ε / ((b - a + 1) ^ 2 * (M_φ + 1) ^ 2)) :=
                mul_lt_mul_of_pos_right h1 (by positivity)
            _ = ε := by field_simp [h_len_pos.ne']
  -- Ky Fan / Schur-Horn trace bound for every finite truncation `M ≥ N`.
  have h_finite_bound : ∀ M ≥ N,
      ∑ i : Fin N, ∑ k ∈ Finset.range M, lam k * c i k ^ 2 ≤ ∑ k ∈ Finset.range N, lam k := by
    intro M hMN
    rw [Finset.sum_comm]
    let w : ℕ → ℝ := fun k => ∑ i : Fin N, c i k ^ 2
    have hw_nn : ∀ k, 0 ≤ w k := fun k => Finset.sum_nonneg fun i _ => sq_nonneg _
    have hw_le_one : ∀ k, w k ≤ 1 := fun k => by
      have h_b := bessel_interval_le hab hφ_cont hφ_ortho (he_cont k)
      have h_ek : ∫ t in a..b, e k t ^ 2 = 1 := by simpa [sq] using he_ortho k k
      have h_eq : (∑ i : Fin N, (∫ t in a..b, e k t * φ i t) ^ 2) = w k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; refine intervalIntegral.integral_congr fun t _ => mul_comm _ _
      linarith
    have hw_sum_le : ∑ k ∈ Finset.range M, w k ≤ (N : ℝ) := by
      rw [Finset.sum_comm]
      calc ∑ i : Fin N, ∑ k ∈ Finset.range M, c i k ^ 2
          ≤ ∑ i : Fin N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h_b := bessel_interval_le hab (fun (k : Fin M) => he_cont k.1)
              (fun j k => by simp [he_ortho j.1 k.1, Fin.ext_iff]) (hφ_cont i)
            have h_phi_i : ∫ t in a..b, φ i t ^ 2 = 1 := by simpa [sq] using hφ_ortho i i
            have h_sum_eq : (∑ k : Fin M, (∫ t in a..b, φ i t * e k.1 t) ^ 2) =
                ∑ k ∈ Finset.range M, c i k ^ 2 := by
              rw [Fin.sum_univ_eq_sum_range (fun k => (∫ t in a..b, φ i t * e k t) ^ 2)]
            linarith
        _ = (N : ℝ) := by simp
    have h_split_sum : ∑ k ∈ Finset.range M, lam k * w k =
        (∑ k ∈ Finset.range N, lam k * w k) +
          ∑ k ∈ Finset.Ico N M, lam k * w k := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive (fun k => lam k * w k) (Nat.zero_le N) hMN,
        ← Finset.range_eq_Ico]
    have h_split_w : ∑ k ∈ Finset.range M, w k =
        (∑ k ∈ Finset.range N, w k) + ∑ k ∈ Finset.Ico N M, w k := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive w (Nat.zero_le N) hMN,
        ← Finset.range_eq_Ico]
    have h_term_lo : ∑ k ∈ Finset.range N, lam k * (1 - w k) ≥
        ∑ k ∈ Finset.range N, lam N * (1 - w k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_le : k ≤ N := (Finset.mem_range.mp hk).le
      exact mul_le_mul_of_nonneg_right (hlam_anti hk_le) (sub_nonneg.mpr (hw_le_one k))
    have h_term_hi : ∑ k ∈ Finset.Ico N M, lam k * w k ≤
        ∑ k ∈ Finset.Ico N M, lam N * w k := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_ge : N ≤ k := (Finset.mem_Ico.mp hk).1
      exact mul_le_mul_of_nonneg_right (hlam_anti hk_ge) (hw_nn k)
    have h_diff_nn : 0 ≤ (∑ k ∈ Finset.range N, lam k) - ∑ k ∈ Finset.range M, lam k * w k := by
      calc (∑ k ∈ Finset.range N, lam k) - ∑ k ∈ Finset.range M, lam k * w k
          = (∑ k ∈ Finset.range N, lam k * (1 - w k)) - ∑ k ∈ Finset.Ico N M, lam k * w k := by
            rw [h_split_sum]
            have : ∑ k ∈ Finset.range N, lam k * (1 - w k) =
                (∑ k ∈ Finset.range N, lam k) - ∑ k ∈ Finset.range N, lam k * w k := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
            linarith
        _ ≥ (∑ k ∈ Finset.range N, lam N * (1 - w k)) - ∑ k ∈ Finset.Ico N M, lam N * w k :=
            sub_le_sub h_term_lo h_term_hi
        _ = lam N * ((N : ℝ) - ∑ k ∈ Finset.range M, w k) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, h_split_w]
            simp [Finset.sum_sub_distrib]
            ring
        _ ≥ 0 := mul_nonneg (hlam_nn N) (sub_nonneg.mpr hw_sum_le)
    have h_lhs_eq : (∑ k ∈ Finset.range M, ∑ i : Fin N, lam k * c i k ^ 2) =
        ∑ k ∈ Finset.range M, lam k * w k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [w]; rw [Finset.mul_sum]
    linarith
  have h_sum_lim : Tendsto (fun M => ∑ i : Fin N, ∑ k ∈ Finset.range M, lam k * c i k ^ 2)
      atTop (𝓝 (∑ i : Fin N, ∫ t in a..b, (∫ s in a..b, K t s * φ i s) * φ i t)) := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h_quad_mercer i).add ih
  exact le_of_tendsto h_sum_lim (eventually_atTop.mpr ⟨N, h_finite_bound⟩)

end KarhunenLoeve
