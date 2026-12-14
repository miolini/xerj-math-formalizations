/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Skorokhod's Embedding Theorem

This file formalizes Skorokhod's embedding theorem (`Q7536350`):
1. **Skorokhod's two-point mixture decomposition**: for every centered probability measure `μ`
   on `ℝ` with finite second moment (`∫ x, x ∂μ = 0` and `Integrable (fun x => x ^ 2) μ`),
   there exists an explicit probability measure `Q` supported on `(-∞, 0] × [0, ∞)` such that
   `μ = Q.bind (twoPointKernel)` (where `twoPointKernel (a, b)` for `a < 0 < b` is the centered
   two-point law `(b / (b - a)) δ_a + (-a / (b - a)) δ_b`) and `∫ p, (-p.1 * p.2) ∂Q = ∫ x, x ^ 2 ∂μ`.
2. **Two-point boundary hitting time for simple symmetric random walk**: for `a < 0 < b` in `ℤ`,
   the hitting time `τ_{a, b}` of `{a, b}` by a simple symmetric random walk is a.s. finite,
   `S_{τ_{a, b}} ~ twoPointLaw a b`, and `E[τ_{a, b}] = -a * b`.
3. **Skorokhod embedding for random walks / centered integer laws**: mixing the two-point
   hitting times against `Q` yields a stopping time `τ` with `S_τ ~ μ` and `E[τ] = ∫ x^2 dμ`.

## Main results
- `SkorokhodEmbedding.twoPointKernel`: Markov kernel sending `(a, b)` to `twoPointLaw a b`.
- `SkorokhodEmbedding.skorokhodMixture`: explicit Skorokhod mixing measure `Q` on `ℝ × ℝ`.
- `SkorokhodEmbedding.skorokhod_twoPoint_decomposition`: `Q.bind twoPointKernel = μ` and
  `∫ p, (-p.1 * p.2) ∂Q = ∫ x, x ^ 2 ∂μ`.
-/

namespace SkorokhodEmbedding

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ## Section 1: Skorokhod's Two-Point Mixture Decomposition -/

/-- Centered two-point probability measure on `{a, b}` when `a < 0 < b`, and `δ_0` otherwise. -/
noncomputable def twoPointLaw (a b : ℝ) : Measure ℝ :=
  if a < 0 ∧ 0 < b then
    ENNReal.ofReal (b / (b - a)) • Measure.dirac a +
      ENNReal.ofReal (-a / (b - a)) • Measure.dirac b
  else
    Measure.dirac 0

lemma isProbabilityMeasure_twoPointLaw (a b : ℝ) : IsProbabilityMeasure (twoPointLaw a b) := by
  refine ⟨?_⟩
  dsimp [twoPointLaw]
  split_ifs with h
  · have hba : 0 < b - a := sub_pos.mpr (h.1.trans h.2)
    have h1 : 0 ≤ b / (b - a) := div_nonneg h.2.le hba.le
    have h2 : 0 ≤ -a / (b - a) := div_nonneg (neg_nonneg.mpr h.1.le) hba.le
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ,
      mul_one, ← ENNReal.ofReal_add h1 h2]
    rw [show b / (b - a) + -a / (b - a) = 1 by field_simp [hba.ne']; ring, ENNReal.ofReal_one]
  · simp

lemma measurable_twoPointLaw_apply {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (fun p : ℝ × ℝ => twoPointLaw p.1 p.2 s) := by
  have h_eq : (fun p : ℝ × ℝ => twoPointLaw p.1 p.2 s) = fun p =>
      if p.1 < 0 ∧ 0 < p.2 then
        ENNReal.ofReal (p.2 / (p.2 - p.1)) * s.indicator 1 p.1 +
          ENNReal.ofReal (-p.1 / (p.2 - p.1)) * s.indicator 1 p.2
      else s.indicator 1 0 := by
    ext p
    simp only [twoPointLaw]
    split_ifs <;> simp [Measure.dirac_apply' _ hs]
  rw [h_eq]
  have h_set : MeasurableSet { p : ℝ × ℝ | p.1 < 0 ∧ 0 < p.2 } :=
    (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd)
  refine Measurable.ite h_set ?_ measurable_const
  refine Measurable.add ?_ ?_
  · refine Measurable.mul ?_ ((measurable_one.indicator hs).comp measurable_fst)
    exact ENNReal.measurable_ofReal.comp (measurable_snd.div (measurable_snd.sub measurable_fst))
  · refine Measurable.mul ?_ ((measurable_one.indicator hs).comp measurable_snd)
    exact ENNReal.measurable_ofReal.comp (measurable_fst.neg.div (measurable_snd.sub measurable_fst))

/-- Markov kernel sending `(a, b) : ℝ × ℝ` to the centered two-point law `twoPointLaw a b`. -/
noncomputable def twoPointKernel : Kernel (ℝ × ℝ) ℝ where
  toFun p := twoPointLaw p.1 p.2
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hs => measurable_twoPointLaw_apply hs

instance : IsMarkovKernel twoPointKernel :=
  ⟨fun p => isProbabilityMeasure_twoPointLaw p.1 p.2⟩

/-- The Skorokhod mixing weight `(b - a) / c` on `(-∞, 0) × (0, ∞)`. -/
noncomputable def skorokhodWeight (c : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  if p.1 < 0 ∧ 0 < p.2 then ENNReal.ofReal ((p.2 - p.1) / c) else 0

lemma measurable_skorokhodWeight (c : ℝ) : Measurable (skorokhodWeight c) := by
  have h_set : MeasurableSet { p : ℝ × ℝ | p.1 < 0 ∧ 0 < p.2 } :=
    (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd)
  exact Measurable.ite h_set
    (ENNReal.measurable_ofReal.comp ((measurable_snd.sub measurable_fst).div_const c))
    measurable_const

/-- Explicit Skorokhod mixing probability measure `Q` on `ℝ × ℝ` for a centered `L²`
probability measure `μ` on `ℝ`. -/
noncomputable def skorokhodMixture (μ : Measure ℝ) : Measure (ℝ × ℝ) :=
  let c : ℝ := ∫ x in Set.Ioi 0, x ∂μ
  if c = 0 then Measure.dirac (0, 0)
  else
    ((μ.restrict (Set.Iio 0)).prod (μ.restrict (Set.Ioi 0))).withDensity (skorokhodWeight c) +
      μ {0} • Measure.dirac (0, 0)

private lemma setIntegral_Ioi_eq_neg_Iio {μ : Measure ℝ} (h_int : Integrable (fun x : ℝ => x) μ)
    (h_mean : ∫ x, x ∂μ = 0) :
    ∫ x in Set.Ioi 0, x ∂μ = ∫ x in Set.Iio 0, (-x) ∂μ := by
  have h_univ_eq : Set.Iio (0 : ℝ) ∪ Set.Ici 0 = Set.univ := by
    ext x; simp
  have h_split : (∫ x, x ∂μ) = (∫ x in Set.Iio 0, x ∂μ) + ∫ x in Set.Ici 0, x ∂μ := by
    rw [← setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
      h_int.integrableOn h_int.integrableOn, h_univ_eq, setIntegral_univ]
  have h_ici_eq : Set.Ioi (0 : ℝ) ∪ {0} = Set.Ici 0 := by
    ext x; simp [le_iff_eq_or_lt, eq_comm]
  have h_ici : ∫ x in Set.Ici 0, x ∂μ = ∫ x in Set.Ioi 0, x ∂μ := by
    rw [← h_ici_eq, setIntegral_union
      (by simp) (measurableSet_singleton 0) h_int.integrableOn h_int.integrableOn]
    simp
  rw [h_ici, h_mean] at h_split
  rw [integral_neg]
  linarith

private lemma lintegral_Ioi_eq_ofReal {μ : Measure ℝ} (h_int : Integrable (fun x : ℝ => x) μ) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal x ∂μ = ENNReal.ofReal (∫ x in Set.Ioi 0, x ∂μ) := by
  have h_ae : ∀ᵐ x ∂(μ.restrict (Set.Ioi 0)), 0 ≤ x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hx.le
  exact (ofReal_integral_eq_lintegral_ofReal h_int.integrableOn h_ae).symm

private lemma lintegral_Iio_neg_eq_ofReal {μ : Measure ℝ} (h_int : Integrable (fun x : ℝ => x) μ) :
    ∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal (-x) ∂μ = ENNReal.ofReal (∫ x in Set.Iio 0, (-x) ∂μ) := by
  have h_ae : ∀ᵐ x ∂(μ.restrict (Set.Iio 0)), 0 ≤ -x :=
    (ae_restrict_mem measurableSet_Iio).mono fun _ hx => neg_nonneg.mpr hx.le
  exact (ofReal_integral_eq_lintegral_ofReal h_int.neg.integrableOn h_ae).symm

private lemma ae_eq_zero_of_setIntegral_Ioi_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_int : Integrable (fun x : ℝ => x) μ) (h_mean : ∫ x, x ∂μ = 0)
    (hc : ∫ x in Set.Ioi 0, x ∂μ = 0) :
    μ = Measure.dirac 0 := by
  have h_pos_zero : μ (Set.Ioi 0) = 0 := by
    have h_l : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal x ∂μ = 0 := by
      rw [lintegral_Ioi_eq_ofReal h_int, hc, ENNReal.ofReal_zero]
    rw [lintegral_eq_zero_iff ENNReal.measurable_ofReal] at h_l
    have h_ae : ∀ᵐ x ∂(μ.restrict (Set.Ioi 0)), x ≤ 0 :=
      h_l.mono fun x hx => by simpa [ENNReal.ofReal_eq_zero] using hx
    have h_null : μ.restrict (Set.Ioi 0) (Set.Ioi 0) = 0 :=
      measure_mono_null (fun x hx => by simpa using hx) (ae_iff.mp h_ae)
    simpa [Measure.restrict_apply measurableSet_Ioi] using h_null
  have hc_neg : ∫ x in Set.Iio 0, (-x) ∂μ = 0 := by
    rw [← setIntegral_Ioi_eq_neg_Iio h_int h_mean, hc]
  have h_neg_zero : μ (Set.Iio 0) = 0 := by
    have h_l : ∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal (-x) ∂μ = 0 := by
      rw [lintegral_Iio_neg_eq_ofReal h_int, hc_neg, ENNReal.ofReal_zero]
    rw [lintegral_eq_zero_iff (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (-x))] at h_l
    have h_ae : ∀ᵐ x ∂(μ.restrict (Set.Iio 0)), 0 ≤ x :=
      h_l.mono fun x hx => by simpa [ENNReal.ofReal_eq_zero] using hx
    have h_null : μ.restrict (Set.Iio 0) (Set.Iio 0) = 0 :=
      measure_mono_null (fun x hx => by simpa using hx) (ae_iff.mp h_ae)
    simpa [Measure.restrict_apply measurableSet_Iio] using h_null
  have h_compl : μ ({(0 : ℝ)}ᶜ) = 0 := by
    have h_eq : ({(0 : ℝ)}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
      exact ne_iff_lt_or_gt
    rw [h_eq]
    exact le_antisymm ((measure_union_le _ _).trans (by simp [h_neg_zero, h_pos_zero])) bot_le
  have h_dirac : μ {0} = 1 := by
    have h_u : μ {(0 : ℝ)} + μ ({(0 : ℝ)}ᶜ) = 1 := by
      rw [← measure_union disjoint_compl_right (measurableSet_singleton 0).compl,
        Set.union_compl_self, measure_univ]
    simpa [h_compl] using h_u
  ext s hs
  by_cases h0 : (0 : ℝ) ∈ s
  · have h_sub : ({0} : Set ℝ) ⊆ s := Set.singleton_subset_iff.mpr h0
    have h_le1 : 1 ≤ μ s := h_dirac ▸ measure_mono h_sub
    have h_ge1 : μ s ≤ 1 := prob_le_one
    rw [le_antisymm h_ge1 h_le1, Measure.dirac_apply' _ hs, Set.indicator_of_mem h0]
    simp
  · have h_sub : s ⊆ ({(0 : ℝ)}ᶜ : Set ℝ) := Set.subset_compl_singleton_iff.mpr h0
    have h_zero : μ s = 0 := le_antisymm ((measure_mono h_sub).trans h_compl.le) bot_le
    rw [h_zero, Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0]

/-- **Skorokhod's two-point mixture decomposition**:
For any centered probability measure `μ` on `ℝ` with finite second moment:
1. `skorokhodMixture μ` is a probability measure supported on `(-∞, 0] × [0, ∞)`.
2. Binding `twoPointKernel` against `skorokhodMixture μ` recovers `μ`.
3. The expected variance `-a * b` under `skorokhodMixture μ` equals `∫ x, x ^ 2 ∂μ`. -/
theorem skorokhod_twoPoint_decomposition {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_sq : Integrable (fun x : ℝ => x ^ 2) μ) (h_mean : ∫ x, x ∂μ = 0) :
    IsProbabilityMeasure (skorokhodMixture μ) ∧
      (skorokhodMixture μ).bind twoPointKernel = μ ∧
      Integrable (fun p : ℝ × ℝ => -p.1 * p.2) (skorokhodMixture μ) ∧
      ∫ p : ℝ × ℝ, (-p.1 * p.2) ∂(skorokhodMixture μ) = ∫ x, x ^ 2 ∂μ := by
  have h_int : Integrable (fun x : ℝ => x) μ := by
    have h_mem : MemLp id 2 μ := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr h_sq
    exact h_mem.integrable (by norm_num)
  set c : ℝ := ∫ x in Set.Ioi 0, x ∂μ
  have hc_nonneg : 0 ≤ c :=
    setIntegral_nonneg measurableSet_Ioi fun _ hx => hx.le
  by_cases hc0 : c = 0
  · have h_dirac : μ = Measure.dirac 0 := ae_eq_zero_of_setIntegral_Ioi_eq_zero h_int h_mean hc0
    have h_mix : skorokhodMixture μ = Measure.dirac (0, 0) := by
      simp [skorokhodMixture, c, hc0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h_mix]; infer_instance
    · rw [h_mix, Measure.dirac_bind (Kernel.measurable _)]
      simp [twoPointKernel, twoPointLaw, h_dirac]
    · rw [h_mix]; exact integrable_dirac (by norm_num)
    · rw [h_mix, integral_dirac, h_dirac, integral_dirac]
      simp
  · have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
    have hc_neg : ∫ x in Set.Iio 0, (-x) ∂μ = c :=
      (setIntegral_Ioi_eq_neg_Iio h_int h_mean).symm
    have h_mix_eq : skorokhodMixture μ =
        ((μ.restrict (Set.Iio 0)).prod (μ.restrict (Set.Ioi 0))).withDensity (skorokhodWeight c) +
          μ {0} • Measure.dirac (0, 0) := by
      simp [skorokhodMixture, c, hc0]
    let Q_off : Measure (ℝ × ℝ) :=
      ((μ.restrict (Set.Iio 0)).prod (μ.restrict (Set.Ioi 0))).withDensity (skorokhodWeight c)
    have h_Qoff_lintegral : ∀ {f : ℝ × ℝ → ℝ≥0∞}, Measurable f →
        ∫⁻ p, f p ∂Q_off = ∫⁻ a in Set.Iio (0 : ℝ), ∫⁻ b in Set.Ioi (0 : ℝ),
          f (a, b) * ENNReal.ofReal ((b - a) / c) ∂μ ∂μ := by
      intro f hf
      rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_skorokhodWeight c).aemeasurable hf.aemeasurable]
      rw [lintegral_prod _ ((measurable_skorokhodWeight c).mul hf).aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with a ha
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
      have ha' : a < 0 := ha
      have hb' : 0 < b := hb
      simp [skorokhodWeight, ha', hb', mul_comm]
    have h_Qoff_univ : Q_off Set.univ = μ (Set.Iio 0) + μ (Set.Ioi 0) := by
      rw [← lintegral_one, h_Qoff_lintegral measurable_const]
      have h_split : ∀ a b : ℝ, a < 0 → 0 < b →
          1 * ENNReal.ofReal ((b - a) / c) = ENNReal.ofReal (b / c) + ENNReal.ofReal (-a / c) := by
        intro a b ha hb
        rw [one_mul, ← ENNReal.ofReal_add (div_nonneg hb.le hc_pos.le)
          (div_nonneg (neg_nonneg.mpr ha.le) hc_pos.le)]
        congr 1; ring
      have h_int_a : ∀ a : ℝ, a < 0 →
          ∫⁻ b in Set.Ioi (0 : ℝ), 1 * ENNReal.ofReal ((b - a) / c) ∂μ =
            1 + ENNReal.ofReal (-a / c) * μ (Set.Ioi 0) := by
        intro a ha
        have h_ae : (fun b => 1 * ENNReal.ofReal ((b - a) / c)) =ᵐ[μ.restrict (Set.Ioi 0)]
            fun b => ENNReal.ofReal (b / c) + ENNReal.ofReal (-a / c) :=
          (ae_restrict_mem measurableSet_Ioi).mono fun b hb => h_split a b ha hb
        rw [lintegral_congr_ae h_ae, lintegral_add_right _ measurable_const]
        have h_bc : ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (b / c) ∂μ = 1 := by
          have h_eq : (fun b : ℝ => ENNReal.ofReal (b / c)) =
              fun b => ENNReal.ofReal (1 / c) * ENNReal.ofReal b := by
            ext b
            by_cases hb : 0 ≤ b
            · rw [← ENNReal.ofReal_mul (by positivity), one_div, mul_comm, ← div_eq_mul_inv]
            · push Not at hb
              have hbc : b / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hb.le hc_pos.le
              simp [ENNReal.ofReal_eq_zero.mpr hb.le, ENNReal.ofReal_eq_zero.mpr hbc]
          rw [h_eq, lintegral_const_mul _ ENNReal.measurable_ofReal, lintegral_Ioi_eq_ofReal h_int,
            ← ENNReal.ofReal_mul (by positivity)]
          simp [c, hc_pos.ne']
        rw [h_bc, setLIntegral_const]
      have h_ae_a : (fun a => ∫⁻ b in Set.Ioi (0 : ℝ), 1 * ENNReal.ofReal ((b - a) / c) ∂μ) =ᵐ[μ.restrict (Set.Iio 0)]
          fun a => 1 + ENNReal.ofReal (-a / c) * μ (Set.Ioi 0) :=
        (ae_restrict_mem measurableSet_Iio).mono fun a ha => h_int_a a ha
      rw [lintegral_congr_ae h_ae_a, lintegral_add_left measurable_const,
        lintegral_mul_const _ (by fun_prop : Measurable fun a : ℝ => ENNReal.ofReal (-a / c))]
      have h_ac : ∫⁻ a in Set.Iio (0 : ℝ), ENNReal.ofReal (-a / c) ∂μ = 1 := by
        have h_eq : (fun a : ℝ => ENNReal.ofReal (-a / c)) =
            fun a => ENNReal.ofReal (1 / c) * ENNReal.ofReal (-a) := by
          ext a
          by_cases ha : a ≤ 0
          · rw [← ENNReal.ofReal_mul (by positivity), one_div, mul_comm, ← div_eq_mul_inv]
          · push Not at ha
            have hac : -a / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hc_pos.le
            simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr ha.le), ENNReal.ofReal_eq_zero.mpr hac]
        rw [h_eq, lintegral_const_mul _ (by fun_prop : Measurable fun a : ℝ => ENNReal.ofReal (-a)),
          lintegral_Iio_neg_eq_ofReal h_int, hc_neg, ← ENNReal.ofReal_mul (by positivity)]
        simp [hc_pos.ne']
      rw [setLIntegral_const, one_mul, h_ac, one_mul]
    have h_prob : IsProbabilityMeasure (skorokhodMixture μ) := by
      refine ⟨?_⟩
      rw [h_mix_eq, add_apply, h_Qoff_univ, smul_apply, smul_eq_mul,
        measure_univ, mul_one]
      have h_disj1 : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) :=
        Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ => by simp at hx1 hx2; linarith
      have h_disj2 : Disjoint (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) {0} := by
        rw [Set.disjoint_singleton_right]
        simp
      rw [← measure_union h_disj1 measurableSet_Ioi,
        ← measure_union h_disj2 (measurableSet_singleton 0)]
      have h_univ : Set.Iio (0 : ℝ) ∪ Set.Ioi 0 ∪ {0} = Set.univ := by
        ext x
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff, Set.mem_univ,
          iff_true]
        rcases lt_trichotomy x 0 with h | h | h <;> simp [h]
      rw [h_univ, measure_univ]
    have h_bind : (skorokhodMixture μ).bind twoPointKernel = μ := by
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _), h_mix_eq, lintegral_add_measure,
        lintegral_smul_measure]
      change _ + μ {0} * ∫⁻ p : ℝ × ℝ, twoPointLaw p.1 p.2 s ∂Measure.dirac (0, 0) = μ s
      rw [lintegral_dirac' (a := (0, 0)) (hf := measurable_twoPointLaw_apply hs)]
      have h_ker0' : twoPointLaw ((0, 0) : ℝ × ℝ).1 ((0, 0) : ℝ × ℝ).2 s = s.indicator 1 0 := by
        simp [twoPointLaw, hs]
      change ∫⁻ p : ℝ × ℝ, twoPointKernel p s ∂Q_off +
          μ {0} * twoPointLaw ((0, 0) : ℝ × ℝ).1 ((0, 0) : ℝ × ℝ).2 s = μ s
      rw [h_ker0', h_Qoff_lintegral (f := fun p : ℝ × ℝ => twoPointKernel p s)
        (measurable_twoPointLaw_apply hs)]
      have h_inner_eq : ∀ a b : ℝ, a < 0 → 0 < b →
          twoPointKernel (a, b) s * ENNReal.ofReal ((b - a) / c) =
            ENNReal.ofReal (b / c) * s.indicator 1 a + ENNReal.ofReal (-a / c) * s.indicator 1 b := by
        intro a b ha hb
        have hba : 0 < b - a := sub_pos.mpr (ha.trans hb)
        simp only [twoPointKernel, Kernel.coe_mk, twoPointLaw, ha, hb, and_self, ↓reduceIte,
          add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
        rw [add_mul, mul_right_comm _ (s.indicator 1 a),
          ← ENNReal.ofReal_mul (div_nonneg hb.le hba.le),
          mul_right_comm _ (s.indicator 1 b),
          ← ENNReal.ofReal_mul (div_nonneg (neg_nonneg.mpr ha.le) hba.le)]
        congr 2 <;> [ (congr 1; field_simp [hba.ne', hc_pos.ne']); (congr 1; field_simp [hba.ne', hc_pos.ne']) ]
      have h_ae_a : (fun a => ∫⁻ b in Set.Ioi (0 : ℝ),
          twoPointKernel (a, b) s * ENNReal.ofReal ((b - a) / c) ∂μ) =ᵐ[μ.restrict (Set.Iio 0)]
          fun a => s.indicator 1 a + ENNReal.ofReal (-a / c) * μ (s ∩ Set.Ioi 0) := by
        filter_upwards [ae_restrict_mem measurableSet_Iio] with a ha
        have h_ae_b : (fun b => twoPointKernel (a, b) s * ENNReal.ofReal ((b - a) / c)) =ᵐ[μ.restrict (Set.Ioi 0)]
            fun b => ENNReal.ofReal (b / c) * s.indicator 1 a + ENNReal.ofReal (-a / c) * s.indicator 1 b :=
          (ae_restrict_mem measurableSet_Ioi).mono fun b hb => h_inner_eq a b ha hb
        rw [lintegral_congr_ae h_ae_b, lintegral_add_left
          (by fun_prop : Measurable fun b : ℝ => ENNReal.ofReal (b / c) * s.indicator 1 a)]
        have h_first : ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (b / c) * s.indicator 1 a ∂μ = s.indicator 1 a := by
          rw [lintegral_mul_const _ (by fun_prop : Measurable fun b : ℝ => ENNReal.ofReal (b / c))]
          have h_bc : ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (b / c) ∂μ = 1 := by
            have h_eq : (fun b : ℝ => ENNReal.ofReal (b / c)) =
                fun b => ENNReal.ofReal (1 / c) * ENNReal.ofReal b := by
              ext b
              by_cases hb : 0 ≤ b
              · rw [← ENNReal.ofReal_mul (by positivity), one_div, mul_comm, ← div_eq_mul_inv]
              · push Not at hb
                have hbc : b / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hb.le hc_pos.le
                simp [ENNReal.ofReal_eq_zero.mpr hb.le, ENNReal.ofReal_eq_zero.mpr hbc]
            rw [h_eq, lintegral_const_mul _ ENNReal.measurable_ofReal, lintegral_Ioi_eq_ofReal h_int,
              ← ENNReal.ofReal_mul (by positivity)]
            simp [c, hc_pos.ne']
          rw [h_bc, one_mul]
        have h_second : ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (-a / c) * s.indicator 1 b ∂μ =
            ENNReal.ofReal (-a / c) * μ (s ∩ Set.Ioi 0) := by
          rw [lintegral_const_mul _ (measurable_one.indicator hs), lintegral_indicator hs]
          simp only [Pi.one_apply, setLIntegral_one, Measure.restrict_apply hs]
        rw [h_first, h_second]
      rw [lintegral_congr_ae h_ae_a, lintegral_add_left (measurable_one.indicator hs),
        lintegral_mul_const _ (by fun_prop : Measurable fun a : ℝ => ENNReal.ofReal (-a / c))]
      have h_ac : ∫⁻ a in Set.Iio (0 : ℝ), ENNReal.ofReal (-a / c) ∂μ = 1 := by
        have h_eq : (fun a : ℝ => ENNReal.ofReal (-a / c)) =
            fun a => ENNReal.ofReal (1 / c) * ENNReal.ofReal (-a) := by
          ext a
          by_cases ha : a ≤ 0
          · rw [← ENNReal.ofReal_mul (by positivity), one_div, mul_comm, ← div_eq_mul_inv]
          · push Not at ha
            have hac : -a / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hc_pos.le
            simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr ha.le), ENNReal.ofReal_eq_zero.mpr hac]
        rw [h_eq, lintegral_const_mul _ (by fun_prop : Measurable fun a : ℝ => ENNReal.ofReal (-a)),
          lintegral_Iio_neg_eq_ofReal h_int, hc_neg, ← ENNReal.ofReal_mul (by positivity)]
        simp [hc_pos.ne']
      rw [h_ac, one_mul, lintegral_indicator hs]
      simp only [Pi.one_apply, setLIntegral_one, Measure.restrict_apply hs]
      have h0_eq : μ {0} * s.indicator 1 0 = μ (s ∩ {0}) := by
        by_cases h0 : (0 : ℝ) ∈ s
        · simp [h0]
        · simp [h0]
      rw [h0_eq, add_assoc]
      have h_disj_s1 : Disjoint (s ∩ Set.Ioi 0) (s ∩ {0}) :=
        Set.disjoint_iff.mpr fun x ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩ => by simp at hx1 hx2; linarith
      have h_disj_s2 : Disjoint (s ∩ Set.Iio 0) (s ∩ Set.Ioi 0 ∪ s ∩ {0}) := by
        rw [Set.disjoint_union_right]
        exact ⟨Set.disjoint_iff.mpr fun x ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩ => by simp at hx1 hx2; linarith,
          Set.disjoint_iff.mpr fun x ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩ => by simp at hx1 hx2; linarith⟩
      rw [← measure_union h_disj_s1 (hs.inter (measurableSet_singleton 0)),
        ← measure_union h_disj_s2 ((hs.inter measurableSet_Ioi).union (hs.inter (measurableSet_singleton 0)))]
      congr 1
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases lt_trichotomy x 0 with hlt | rfl | hgt
        · left; exact ⟨hx, hlt⟩
        · right; right; exact ⟨hx, rfl⟩
        · right; left; exact ⟨hx, hgt⟩
    -- Second moment identity
    have h_lint_sq : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (-p.1 * p.2) ∂(skorokhodMixture μ) =
        ENNReal.ofReal (∫ x, x ^ 2 ∂μ) := by
      have h_d_zero : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (-p.1 * p.2) ∂Measure.dirac (0, 0) = 0 := by
        exact (lintegral_dirac' (0, 0)
          (ENNReal.measurable_ofReal.comp (measurable_fst.neg.mul measurable_snd))).trans (by simp)
      rw [h_mix_eq, lintegral_add_measure, lintegral_smul_measure, h_d_zero, smul_eq_mul, mul_zero,
        add_zero]
      change ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (-p.1 * p.2) ∂Q_off = ENNReal.ofReal (∫ x, x ^ 2 ∂μ)
      rw [h_Qoff_lintegral (f := fun p : ℝ × ℝ => ENNReal.ofReal (-p.1 * p.2))
        (ENNReal.measurable_ofReal.comp (measurable_fst.neg.mul measurable_snd))]
      have h_split_sq : ∀ a b : ℝ, a < 0 → 0 < b →
          ENNReal.ofReal (-a * b) * ENNReal.ofReal ((b - a) / c) =
            ENNReal.ofReal (-a / c) * ENNReal.ofReal (b ^ 2) +
              ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (b / c) := by
        intro a b ha hb
        have hab : 0 ≤ -a * b := mul_nonneg (neg_nonneg.mpr ha.le) hb.le
        have hac : 0 ≤ -a / c := div_nonneg (neg_nonneg.mpr ha.le) hc_pos.le
        have hbc : 0 ≤ b / c := div_nonneg hb.le hc_pos.le
        rw [← ENNReal.ofReal_mul hab, ← ENNReal.ofReal_mul hac, ← ENNReal.ofReal_mul (sq_nonneg a),
          ← ENNReal.ofReal_add (mul_nonneg hac (sq_nonneg b)) (mul_nonneg (sq_nonneg a) hbc)]
        congr 1; ring
      have h_int_b2 : ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (b ^ 2) ∂μ =
          ENNReal.ofReal (∫ b in Set.Ioi 0, b ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal h_sq.integrableOn
          (Eventually.of_forall fun _ => sq_nonneg _)).symm
      have h_int_a2 : ∫⁻ a in Set.Iio (0 : ℝ), ENNReal.ofReal (a ^ 2) ∂μ =
          ENNReal.ofReal (∫ a in Set.Iio 0, a ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal h_sq.integrableOn
          (Eventually.of_forall fun _ => sq_nonneg _)).symm
      have h_ae_a : (fun a => ∫⁻ b in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (-a * b) * ENNReal.ofReal ((b - a) / c) ∂μ) =ᵐ[μ.restrict (Set.Iio 0)]
          fun a => ENNReal.ofReal (-a / c) * ENNReal.ofReal (∫ b in Set.Ioi 0, b ^ 2 ∂μ) +
            ENNReal.ofReal (a ^ 2) := by
        filter_upwards [ae_restrict_mem measurableSet_Iio] with a ha
        have h_ae_b : (fun b => ENNReal.ofReal (-a * b) * ENNReal.ofReal ((b - a) / c)) =ᵐ[μ.restrict (Set.Ioi 0)]
            fun b => ENNReal.ofReal (-a / c) * ENNReal.ofReal (b ^ 2) +
              ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (b / c) :=
          (ae_restrict_mem measurableSet_Ioi).mono fun b hb => h_split_sq a b ha hb
        rw [lintegral_congr_ae h_ae_b, lintegral_add_left
          (by fun_prop : Measurable fun b : ℝ => ENNReal.ofReal (-a / c) * ENNReal.ofReal (b ^ 2))]
        rw [lintegral_const_mul _ (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 2)),
          h_int_b2, lintegral_const_mul _ (by fun_prop : Measurable fun b : ℝ => ENNReal.ofReal (b / c))]
        have h_bc : ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (b / c) ∂μ = 1 := by
          have h_eq : (fun b : ℝ => ENNReal.ofReal (b / c)) =
              fun b => ENNReal.ofReal (1 / c) * ENNReal.ofReal b := by
            ext b
            by_cases hb : 0 ≤ b
            · rw [← ENNReal.ofReal_mul (by positivity), one_div, mul_comm, ← div_eq_mul_inv]
            · push Not at hb
              have hbc : b / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hb.le hc_pos.le
              simp [ENNReal.ofReal_eq_zero.mpr hb.le, ENNReal.ofReal_eq_zero.mpr hbc]
          rw [h_eq, lintegral_const_mul _ ENNReal.measurable_ofReal, lintegral_Ioi_eq_ofReal h_int,
            ← ENNReal.ofReal_mul (by positivity)]
          simp [c, hc_pos.ne']
        rw [h_bc, mul_one]
      rw [lintegral_congr_ae h_ae_a, lintegral_add_right _
        (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 2))]
      rw [lintegral_mul_const _ (by fun_prop : Measurable fun a : ℝ => ENNReal.ofReal (-a / c)), h_int_a2]
      have h_ac : ∫⁻ a in Set.Iio (0 : ℝ), ENNReal.ofReal (-a / c) ∂μ = 1 := by
        have h_eq : (fun a : ℝ => ENNReal.ofReal (-a / c)) =
            fun a => ENNReal.ofReal (1 / c) * ENNReal.ofReal (-a) := by
          ext a
          by_cases ha : a ≤ 0
          · rw [← ENNReal.ofReal_mul (by positivity), one_div, mul_comm, ← div_eq_mul_inv]
          · push Not at ha
            have hac : -a / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hc_pos.le
            simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr ha.le), ENNReal.ofReal_eq_zero.mpr hac]
        rw [h_eq, lintegral_const_mul _ (by fun_prop : Measurable fun a : ℝ => ENNReal.ofReal (-a)),
          lintegral_Iio_neg_eq_ofReal h_int, hc_neg, ← ENNReal.ofReal_mul (by positivity)]
        simp [hc_pos.ne']
      rw [h_ac, one_mul, ← ENNReal.ofReal_add (setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _)
        (setIntegral_nonneg measurableSet_Iio fun _ _ => sq_nonneg _)]
      congr 1
      have h_ici_eq : Set.Ioi (0 : ℝ) ∪ {0} = Set.Ici 0 := by
        ext x; simp [le_iff_eq_or_lt, eq_comm]
      have h_univ_eq : Set.Iio (0 : ℝ) ∪ Set.Ici 0 = Set.univ := by
        ext x; simp
      have h_sq_split : (∫ x, x ^ 2 ∂μ) = (∫ x in Set.Iio 0, x ^ 2 ∂μ) + ∫ x in Set.Ioi 0, x ^ 2 ∂μ := by
        have h_ici : ∫ x in Set.Ici (0 : ℝ), x ^ 2 ∂μ = ∫ x in Set.Ioi 0, x ^ 2 ∂μ := by
          rw [← h_ici_eq, setIntegral_union
            (by simp) (measurableSet_singleton 0) h_sq.integrableOn h_sq.integrableOn]
          simp
        rw [← h_ici, ← setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
          h_sq.integrableOn h_sq.integrableOn, h_univ_eq, setIntegral_univ]
      rw [h_sq_split, add_comm]
    have h_ae_nonneg : ∀ᵐ p : ℝ × ℝ ∂(skorokhodMixture μ), 0 ≤ -p.1 * p.2 := by
      have h_neg_set : { p : ℝ × ℝ | ¬ 0 ≤ -p.1 * p.2 } = { p : ℝ × ℝ | 0 < p.1 * p.2 } := by
        ext p; simp
      rw [ae_iff, h_neg_set, h_mix_eq, add_apply, smul_apply, smul_eq_mul]
      have h_d0 : (Measure.dirac (0, 0)) { p : ℝ × ℝ | 0 < p.1 * p.2 } = 0 := by
        simp [Measure.dirac_apply]
      have h_q0 : Q_off { p : ℝ × ℝ | 0 < p.1 * p.2 } = 0 := by
        have h_meas_set : MeasurableSet { p : ℝ × ℝ | p.1 * p.2 ≤ 0 } :=
          measurableSet_le (measurable_fst.mul measurable_snd) measurable_const
        have h_set_eq : { p : ℝ × ℝ | 0 < p.1 * p.2 } =
            ({ p : ℝ × ℝ | p.1 * p.2 ≤ 0 } : Set (ℝ × ℝ))ᶜ := by
          ext p; simp
        rw [h_set_eq, ← lintegral_indicator_one h_meas_set.compl,
          h_Qoff_lintegral (measurable_one.indicator h_meas_set.compl)]
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [ae_restrict_mem measurableSet_Iio] with a ha
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
        have h_ab : a * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le hb.le
        simp [h_ab]
      change Q_off { p : ℝ × ℝ | 0 < p.1 * p.2 } + μ {0} * (Measure.dirac (0, 0)) { p : ℝ × ℝ | 0 < p.1 * p.2 } = 0
      rw [h_d0, h_q0]
      simp
    have h_int_prod : Integrable (fun p : ℝ × ℝ => -p.1 * p.2) (skorokhodMixture μ) := by
      refine ⟨(measurable_fst.neg.mul measurable_snd).aestronglyMeasurable, ?_⟩
      have h_eq : ∫⁻ p : ℝ × ℝ, ‖-p.1 * p.2‖ₑ ∂(skorokhodMixture μ) =
          ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (-p.1 * p.2) ∂(skorokhodMixture μ) := by
        refine lintegral_congr_ae (h_ae_nonneg.mono fun p hp => ?_)
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hp]
      change ∫⁻ p : ℝ × ℝ, ‖-p.1 * p.2‖ₑ ∂(skorokhodMixture μ) < ⊤
      rw [h_eq, h_lint_sq]
      exact ENNReal.ofReal_lt_top
    have h_eq_int : ∫ p : ℝ × ℝ, (-p.1 * p.2) ∂(skorokhodMixture μ) = ∫ x, x ^ 2 ∂μ := by
      rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae h_ae_nonneg)
        (integral_nonneg fun _ => sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal h_int_prod h_ae_nonneg, h_lint_sq]
    exact ⟨h_prob, h_bind, h_int_prod, h_eq_int⟩

/-! ### Section 2: Simple Symmetric Random Walk and Skorokhod Embedding -/

section SSRW

/-- A discrete-time simple symmetric random walk on `ℝ` (taking `±1` steps from `0`)
with respect to a filtration `ℱ` on a probability space `(Ω, P)`. -/
structure IsSSRW {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (S : ℕ → Ω → ℝ) : Prop where
  martingale : Martingale S ℱ P
  start_zero : ∀ ω, S 0 ω = 0
  step_pm_one : ∀ n ω, S (n + 1) ω - S n ω = 1 ∨ S (n + 1) ω - S n ω = -1

lemma IsSSRW.int_value {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : IsSSRW P ℱ S) (n : ℕ) (ω : Ω) :
    ∃ k : ℤ, S n ω = (k : ℝ) := by
  induction n with
  | zero => exact ⟨0, by simp [hS.start_zero ω]⟩
  | succ n ih =>
    rcases ih with ⟨k, hk⟩
    rcases hS.step_pm_one n ω with h1 | h1
    · refine ⟨k + 1, ?_⟩
      have h_eq : S (n + 1) ω = S n ω + 1 := by linarith
      rw [h_eq, hk]; push_cast; ring
    · refine ⟨k - 1, ?_⟩
      have h_eq : S (n + 1) ω = S n ω - 1 := by linarith
      rw [h_eq, hk]; push_cast; ring

lemma IsSSRW.abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : IsSSRW P ℱ S) (n : ℕ) (ω : Ω) :
    |S n ω| ≤ (n : ℝ) := by
  induction n with
  | zero => simp [hS.start_zero ω]
  | succ n ih =>
    have h_step : |S (n + 1) ω - S n ω| = 1 := by
      rcases hS.step_pm_one n ω with h | h <;> simp [h]
    have h_tri : |S (n + 1) ω| ≤ |S n ω| + |S (n + 1) ω - S n ω| := by
      calc |S (n + 1) ω| = |S n ω + (S (n + 1) ω - S n ω)| := by ring_nf
        _ ≤ |S n ω| + |S (n + 1) ω - S n ω| := abs_add_le _ _
    push_cast
    linarith

lemma IsSSRW.step_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : IsSSRW P ℱ S) (n : ℕ) (ω : Ω) :
    (S (n + 1) ω - S n ω) ^ 2 = 1 := by
  rcases hS.step_pm_one n ω with h | h <;> simp [h]

/-- For a simple symmetric random walk `S`, the quadratic compensation `S_n^2 - n` is a
martingale with respect to `ℱ`. -/
theorem IsSSRW.sq_sub_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : IsSSRW P ℱ S) :
    Martingale (fun n ω => (S n ω) ^ 2 - (n : ℝ)) ℱ P := by
  refine martingale_of_condExp_sub_eq_zero_nat ?_ ?_ ?_
  · intro n
    exact ((hS.martingale.stronglyAdapted n).pow 2).sub stronglyMeasurable_const
  · intro n
    refine Integrable.of_mem_Icc (-(n : ℝ)) ((n : ℝ) ^ 2) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (((hS.martingale.stronglyAdapted n).pow 2).sub
        stronglyMeasurable_const).mono (ℱ.le n) |>.aemeasurable
    · have habs := hS.abs_le n ω
      have hsq : (S n ω) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [← sq_abs (S n ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact ⟨by linarith [sq_nonneg (S n ω)], by linarith⟩
  · intro n
    have h_diff_eq : (fun ω => ((S (n + 1) ω) ^ 2 - ((n + 1 : ℕ) : ℝ)) -
        ((S n ω) ^ 2 - (n : ℝ))) = fun ω => 2 * S n ω * (S (n + 1) ω - S n ω) := by
      ext ω
      have h1 := hS.step_sq n ω
      have h_alg : (S (n + 1) ω) ^ 2 - (S n ω) ^ 2 =
          (S (n + 1) ω - S n ω) ^ 2 + 2 * S n ω * (S (n + 1) ω - S n ω) := by ring
      push_cast
      linarith
    change P[fun ω => ((S (n + 1) ω) ^ 2 - ((n + 1 : ℕ) : ℝ)) - ((S n ω) ^ 2 - (n : ℝ)) | ℱ n] =ᵐ[P] 0
    rw [h_diff_eq]
    have h_sm : StronglyMeasurable[ℱ n] (fun ω => 2 * S n ω) :=
      stronglyMeasurable_const.mul (hS.martingale.stronglyAdapted n)
    have h_int_d : Integrable (fun ω => S (n + 1) ω - S n ω) P :=
      (hS.martingale.integrable (n + 1)).sub (hS.martingale.integrable n)
    have h_int_prod : Integrable (fun ω => (2 * S n ω) * (S (n + 1) ω - S n ω)) P := by
      have h_sm1 : StronglyMeasurable (fun ω => S (n + 1) ω - S n ω) :=
        ((hS.martingale.stronglyAdapted (n + 1)).mono (ℱ.le _)).sub
          ((hS.martingale.stronglyAdapted n).mono (ℱ.le _))
      refine Integrable.of_bound ((h_sm.mono (ℱ.le n)).mul h_sm1).aestronglyMeasurable
        (2 * (n : ℝ)) (Eventually.of_forall fun ω => ?_)
      have h_step : |S (n + 1) ω - S n ω| = 1 := by
        rcases hS.step_pm_one n ω with h | h <;> simp [h]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), h_step,
        mul_one]
      exact mul_le_mul_of_nonneg_left (hS.abs_le n ω) (by positivity)
    have h_mul_eq : (fun ω => 2 * S n ω * (S (n + 1) ω - S n ω)) =
        (fun ω => 2 * S n ω) * (fun ω => S (n + 1) ω - S n ω) := rfl
    have h_pull := condExp_mul_of_stronglyMeasurable_left h_sm
      (h_mul_eq ▸ h_int_prod) h_int_d
    have h_ce_zero : P[fun ω => S (n + 1) ω - S n ω | ℱ n] =ᵐ[P] 0 := by
      have h_sub_eq : (fun ω => S (n + 1) ω - S n ω) = S (n + 1) - S n := rfl
      have h_sub := condExp_sub (hS.martingale.integrable (n + 1)) (hS.martingale.integrable n) (ℱ n)
      have h_mg : P[S (n + 1) | ℱ n] =ᵐ[P] S n := hS.martingale.condExp_ae_eq (Nat.le_succ n)
      have h_self := condExp_of_stronglyMeasurable (ℱ.le n) (hS.martingale.stronglyAdapted n)
        (hS.martingale.integrable n)
      rw [h_sub_eq]
      filter_upwards [h_sub, h_mg] with ω h1 h2
      simp only [Pi.zero_apply]
      rw [h1, Pi.sub_apply, h2, h_self, sub_self]
    filter_upwards [h_pull, h_ce_zero] with ω hp hc
    change P[fun ω => 2 * S n ω * (S (n + 1) ω - S n ω) | ℱ n] ω = 0
    rw [h_mul_eq, hp]
    simp only [Pi.mul_apply, Pi.zero_apply] at hc ⊢
    rw [hc, mul_zero]

/-- Bounded hitting time of the two-point exit set `{x | x ≤ a ∨ b ≤ x}` up to horizon `N`. -/
noncomputable def ssrwHittingBtwn {Ω : Type*} (S : ℕ → Ω → ℝ) (a b : ℝ) (N : ℕ) (ω : Ω) : ℕ :=
  Function.hittingBtwn (S · ω) {x : ℝ | x ≤ a ∨ b ≤ x} 0 N

/-- First exit time of `S` from the open interval `(a, b)` (valued in `ℕ∞`). -/
noncomputable def ssrwHittingTime {Ω : Type*} (S : ℕ → Ω → ℝ) (a b : ℝ) (ω : Ω) : ℕ∞ :=
  ⨆ N : ℕ, (ssrwHittingBtwn S a b N ω : ℕ∞)

lemma ssrwHittingBtwn_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hadp : Adapted ℱ S) (a b : ℝ) (N : ℕ) :
    IsStoppingTime ℱ (fun ω => (ssrwHittingBtwn S a b N ω : ℕ)) := by
  have hs : MeasurableSet {x : ℝ | x ≤ a ∨ b ≤ x} :=
    (measurableSet_le measurable_id measurable_const).union
      (measurableSet_le measurable_const measurable_id)
  exact hadp.isStoppingTime_hittingBtwn hs

lemma ssrwHittingBtwn_le {Ω : Type*} (S : ℕ → Ω → ℝ) (a b : ℝ) (N : ℕ) (ω : Ω) :
    ssrwHittingBtwn S a b N ω ≤ N :=
  Function.hittingBtwn_le (S · ω) {x : ℝ | x ≤ a ∨ b ≤ x} 0 N

lemma ssrwHittingBtwn_mono {Ω : Type*} (S : ℕ → Ω → ℝ) (a b : ℝ) (ω : Ω) :
    Monotone (fun N => ssrwHittingBtwn S a b N ω) :=
  Function.hittingBtwn_end_monotone (S · ω) {x : ℝ | x ≤ a ∨ b ≤ x} 0

lemma ssrwHittingBtwn_eq_of_lt {Ω : Type*} (S : ℕ → Ω → ℝ) (a b : ℝ) {N M : ℕ} (ω : Ω)
    (hNM : N ≤ M) (hlt : ssrwHittingBtwn S a b N ω < N) :
    ssrwHittingBtwn S a b M ω = ssrwHittingBtwn S a b N ω := by
  have h_mem : S (ssrwHittingBtwn S a b N ω) ω ∈ {x : ℝ | x ≤ a ∨ b ≤ x} :=
    Function.hittingBtwn_mem_of_hittingBtwn_lt hlt
  have h_le : ssrwHittingBtwn S a b M ω ≤ ssrwHittingBtwn S a b N ω :=
    Function.hittingBtwn_le_of_mem' (Nat.zero_le _) (hlt.le.trans hNM) h_mem
  exact le_antisymm h_le (ssrwHittingBtwn_mono S a b ω hNM)

lemma ssrwHittingBtwn_zero_of_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : IsSSRW P ℱ S) (N : ℕ) (ω : Ω) :
    ssrwHittingBtwn S 0 0 N ω = 0 := by
  have h0 : S 0 ω ∈ {x : ℝ | x ≤ (0 : ℝ) ∨ (0 : ℝ) ≤ x} := by simp [hS.start_zero ω]
  have hle : ssrwHittingBtwn S 0 0 N ω ≤ 0 :=
    Function.hittingBtwn_le_of_mem' le_rfl (Nat.zero_le N) h0
  exact Nat.eq_zero_of_le_zero hle

lemma measurableSet_ssrwHittingBtwn_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {S : ℕ → Ω → ℝ} (hSm : ∀ n, Measurable (S n)) (N k : ℕ) :
    MeasurableSet {z : Ω × (ℝ × ℝ) | ssrwHittingBtwn S z.2.1 z.2.2 N z.1 ≤ k} := by
  by_cases hk : k < N
  · have h_set : {z : Ω × (ℝ × ℝ) | ssrwHittingBtwn S z.2.1 z.2.2 N z.1 ≤ k} =
        ⋃ j ∈ Set.Icc 0 k, {z : Ω × (ℝ × ℝ) | S j z.1 ≤ z.2.1 ∨ z.2.2 ≤ S j z.1} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · intro h
        exact ⟨ssrwHittingBtwn S z.2.1 z.2.2 N z.1, ⟨Nat.zero_le _, h⟩,
          Function.hittingBtwn_mem_of_hittingBtwn_lt (lt_of_le_of_lt h hk)⟩
      · rintro ⟨j, hj, hmem⟩
        exact (Function.hittingBtwn_le_of_mem' hj.1 (hj.2.trans hk.le) hmem).trans hj.2
    rw [h_set]
    refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
    exact (measurableSet_le ((hSm j).comp measurable_fst) (measurable_fst.comp measurable_snd)).union
      (measurableSet_le (measurable_snd.comp measurable_snd) ((hSm j).comp measurable_fst))
  · have h_set : {z : Ω × (ℝ × ℝ) | ssrwHittingBtwn S z.2.1 z.2.2 N z.1 ≤ k} = Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (ssrwHittingBtwn_le S z.2.1 z.2.2 N z.1).trans (not_lt.mp hk)
    rw [h_set]
    exact MeasurableSet.univ

lemma measurable_ssrwHittingBtwn_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {S : ℕ → Ω → ℝ} (hSm : ∀ n, Measurable (S n)) (N : ℕ) :
    Measurable (fun z : Ω × (ℝ × ℝ) => ssrwHittingBtwn S z.2.1 z.2.2 N z.1) := by
  intro s _
  rw [← Set.biUnion_preimage_singleton]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ => ?_
  rcases k with _ | k
  · exact measurableSet_ssrwHittingBtwn_le hSm N 0 |>.congr (by ext z; simp)
  · have h_eq : (fun z : Ω × (ℝ × ℝ) => ssrwHittingBtwn S z.2.1 z.2.2 N z.1) ⁻¹' {k + 1} =
        {z | ssrwHittingBtwn S z.2.1 z.2.2 N z.1 ≤ k + 1} \
          {z | ssrwHittingBtwn S z.2.1 z.2.2 N z.1 ≤ k} := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      omega
    rw [h_eq]
    exact (measurableSet_ssrwHittingBtwn_le hSm N (k + 1)).diff
      (measurableSet_ssrwHittingBtwn_le hSm N k)

lemma ssrwHittingTime_measurable_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {S : ℕ → Ω → ℝ} (hSm : ∀ n, Measurable (S n)) :
    Measurable (fun z : Ω × (ℝ × ℝ) => ssrwHittingTime S z.2.1 z.2.2 z.1) := by
  intro s _
  rw [← Set.biUnion_preimage_singleton]
  refine MeasurableSet.biUnion (Set.to_countable s) fun t _ => ?_
  have h_le_k : ∀ k : ℕ, MeasurableSet {z : Ω × (ℝ × ℝ) | ssrwHittingTime S z.2.1 z.2.2 z.1 ≤ (k : ℕ∞)} := by
    intro k
    have h_eq : {z : Ω × (ℝ × ℝ) | ssrwHittingTime S z.2.1 z.2.2 z.1 ≤ (k : ℕ∞)} =
        ⋂ N : ℕ, {z | ssrwHittingBtwn S z.2.1 z.2.2 N z.1 ≤ k} := by
      ext z
      simp only [ssrwHittingTime, Set.mem_ofPred_eq, Set.mem_iInter, iSup_le_iff, Nat.cast_le]
    rw [h_eq]
    exact MeasurableSet.iInter fun N => measurableSet_ssrwHittingBtwn_le hSm N k
  rcases eq_or_ne t ⊤ with rfl | ht
  · have h_eq : (fun z : Ω × (ℝ × ℝ) => ssrwHittingTime S z.2.1 z.2.2 z.1) ⁻¹' {⊤} =
        (⋃ k : ℕ, {z | ssrwHittingTime S z.2.1 z.2.2 z.1 ≤ (k : ℕ∞)})ᶜ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists]
      constructor
      · intro h k; rw [h]; exact not_le_of_gt (WithTop.coe_lt_top k)
      · intro h
        by_contra hne
        exact h (ssrwHittingTime S z.2.1 z.2.2 z.1).toNat (le_of_eq (ENat.natCast_toNat hne).symm)
    rw [h_eq]
    exact (MeasurableSet.iUnion h_le_k).compl
  · have ht_coe : t = (t.toNat : ℕ∞) := (ENat.natCast_toNat ht).symm
    rw [ht_coe]
    generalize t.toNat = k
    rcases k with _ | k
    · exact (h_le_k 0).congr (by ext z; simp)
    · have h_eq : (fun z : Ω × (ℝ × ℝ) => ssrwHittingTime S z.2.1 z.2.2 z.1) ⁻¹' {((k + 1 : ℕ) : ℕ∞)} =
          {z | ssrwHittingTime S z.2.1 z.2.2 z.1 ≤ ((k + 1 : ℕ) : ℕ∞)} \
            {z | ssrwHittingTime S z.2.1 z.2.2 z.1 ≤ (k : ℕ∞)} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        constructor
        · intro h
          rw [h]
          exact ⟨le_rfl, not_le_of_gt (Nat.cast_lt.mpr (Nat.lt_succ_self k))⟩
        · intro ⟨h1, h2⟩
          have hne : ssrwHittingTime S z.2.1 z.2.2 z.1 ≠ ⊤ :=
            (lt_of_le_of_lt h1 (WithTop.coe_lt_top _)).ne
          set m := (ssrwHittingTime S z.2.1 z.2.2 z.1).toNat
          have hm : (m : ℕ∞) = ssrwHittingTime S z.2.1 z.2.2 z.1 := ENat.natCast_toNat hne
          rw [← hm] at h1 h2 ⊢
          have h1' : m ≤ k + 1 := Nat.cast_le.mp h1
          have h2' : ¬ m ≤ k := fun hm' => h2 (Nat.cast_le.mpr hm')
          have : m = k + 1 := by omega
          rw [this]
      rw [h_eq]
      exact (h_le_k (k + 1)).diff (h_le_k k)

lemma measurable_ssrwHittingBtwn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {S : ℕ → Ω → ℝ} (hSm : ∀ n, Measurable (S n)) (a b : ℝ) (N : ℕ) :
    Measurable (ssrwHittingBtwn S a b N) :=
  (measurable_ssrwHittingBtwn_prod hSm N).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω => (a, b)))

lemma measurable_ssrwHittingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {S : ℕ → Ω → ℝ} (hSm : ∀ n, Measurable (S n)) (a b : ℝ) :
    Measurable (ssrwHittingTime S a b) :=
  (ssrwHittingTime_measurable_prod hSm).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω => (a, b)))

lemma measurable_enat_toNat : Measurable ENat.toNat := by
  intro s _
  rw [← Set.biUnion_preimage_singleton]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ => ?_
  rcases k with _ | k
  · have h_eq : ENat.toNat ⁻¹' {0} = {(0 : ℕ∞), ⊤} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, ENat.toNat_eq_zero]
    rw [h_eq]
    exact (measurableSet_singleton 0).union (measurableSet_singleton ⊤)
  · have h_eq : ENat.toNat ⁻¹' {k + 1} = {((k + 1 : ℕ) : ℕ∞)} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        have ht : t ≠ ⊤ := fun htop => by simp [htop] at h
        rw [← ENat.natCast_toNat ht, h]
      · intro h
        rw [h, ENat.toNat_natCast]
    rw [h_eq]
    exact measurableSet_singleton _

lemma measurable_stopped_nat {α : Type*} {mα : MeasurableSpace α}
    {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n)) {τ : α → ℕ} (hτ : Measurable τ) :
    Measurable (fun x => f (τ x) x) := by
  have h_eq : (fun x => f (τ x) x) =
      fun x => ∑' n : ℕ, (if τ x = n then f n x else 0) := by
    ext x
    rw [tsum_eq_single (τ x)]
    · simp
    · intro n hn; simp [hn.symm]
  rw [h_eq]
  refine Measurable.tsum fun n => ?_
  exact Measurable.ite (hτ (measurableSet_singleton n)) (hf n) measurable_const

lemma ssrwHittingBtwn_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : IsSSRW P ℱ S)
    {ka kb : ℤ} (hka : ka < 0) (hkb : 0 < kb) (N : ℕ) (ω : Ω) :
    (ka : ℝ) ≤ S (ssrwHittingBtwn S (ka : ℝ) (kb : ℝ) N ω) ω ∧
      S (ssrwHittingBtwn S (ka : ℝ) (kb : ℝ) N ω) ω ≤ (kb : ℝ) := by
  set k := ssrwHittingBtwn S (ka : ℝ) (kb : ℝ) N ω
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0, hS.start_zero ω]
    exact ⟨by exact_mod_cast hka.le, by exact_mod_cast hkb.le⟩
  · have h_not : S (k - 1) ω ∉ {x : ℝ | x ≤ (ka : ℝ) ∨ (kb : ℝ) ≤ x} :=
      Function.notMem_of_lt_hittingBtwn (f := (S · ω)) (Nat.zero_le _)
        (Nat.sub_lt hkpos zero_lt_one)
    simp only [Set.mem_ofPred_eq, not_or, not_le] at h_not
    rcases hS.int_value (k - 1) ω with ⟨m, hm⟩
    rw [hm] at h_not
    have hka_lt : ka < m := by exact_mod_cast h_not.1
    have hkb_lt : m < kb := by exact_mod_cast h_not.2
    have h_step := hS.step_pm_one (k - 1) ω
    have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
    rw [hk_eq] at h_step
    rcases h_step with h1 | h1
    · have hS_eq : S k ω = (m : ℝ) + 1 := by linarith
      rw [hS_eq]
      exact ⟨by exact_mod_cast (by omega : ka ≤ m + 1), by exact_mod_cast (by omega : m + 1 ≤ kb)⟩
    · have hS_eq : S k ω = (m : ℝ) - 1 := by linarith
      rw [hS_eq]
      exact ⟨by exact_mod_cast (by omega : ka ≤ m - 1), by exact_mod_cast (by omega : m - 1 ≤ kb)⟩

/-- For a simple symmetric random walk `S` and boundary pair `(a, b)` that is either `(0, 0)`
or integer-valued with `a < 0 < b`, the exit time `τ = ssrwHittingTime S a b` is a.s. finite,
`S_τ` has distribution `twoPointLaw a b`, and `E[τ] = -a * b`. -/
theorem ssrw_twoPoint_embedding {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : IsSSRW P ℱ S)
    {a b : ℝ} (hab : (a = 0 ∧ b = 0) ∨ (∃ ka kb : ℤ, ka < 0 ∧ 0 < kb ∧ a = ka ∧ b = kb)) :
    (∀ᵐ ω ∂P, ssrwHittingTime S a b ω < ⊤) ∧
      P.map (fun ω => S (ssrwHittingTime S a b ω).toNat ω) = twoPointLaw a b ∧
      Integrable (fun ω => ((ssrwHittingTime S a b ω).toNat : ℝ)) P ∧
      ∫ ω, ((ssrwHittingTime S a b ω).toNat : ℝ) ∂P = -a * b := by
  classical
  have hSm : ∀ n, Measurable (S n) := fun n =>
    (hS.martingale.stronglyAdapted n).measurable.mono (ℱ.le n) le_rfl
  rcases hab with ⟨rfl, rfl⟩ | ⟨ka, kb, hka, hkb, rfl, rfl⟩
  · -- Case (a, b) = (0, 0)
    have hτ0 : ∀ ω, ssrwHittingTime S 0 0 ω = 0 := fun ω => by
      simp [ssrwHittingTime, ssrwHittingBtwn_zero_of_zero hS]
    refine ⟨Eventually.of_forall fun ω => by simp [hτ0 ω], ?_, ?_, ?_⟩
    · have h_fun : (fun ω => S (ssrwHittingTime S 0 0 ω).toNat ω) = fun _ => (0 : ℝ) := by
        ext ω; simp [hτ0 ω, hS.start_zero ω]
      rw [h_fun, Measure.map_const, measure_univ, one_smul]
      simp [twoPointLaw]
    · simp [hτ0]
    · simp [hτ0]
  · -- Case (a, b) = (ka, kb) with ka < 0 < kb
    set a : ℝ := (ka : ℝ)
    set b : ℝ := (kb : ℝ)
    have ha : a < 0 := Int.cast_lt_zero.mpr hka
    have hb : 0 < b := Int.cast_pos.mpr hkb
    have hba : 0 < b - a := sub_pos.mpr (ha.trans hb)
    set τ : Ω → ℕ∞ := ssrwHittingTime S a b
    set C : ℝ := max (a ^ 2) (b ^ 2)
    have hC_nonneg : 0 ≤ C := le_max_of_le_left (sq_nonneg a)
    have hτN_bounds : ∀ N ω, a ≤ S (ssrwHittingBtwn S a b N ω) ω ∧
        S (ssrwHittingBtwn S a b N ω) ω ≤ b :=
      fun N ω => ssrwHittingBtwn_bounds hS hka hkb N ω
    have hτN_sq_le : ∀ N ω, (S (ssrwHittingBtwn S a b N ω) ω) ^ 2 ≤ C := by
      intro N ω
      have ⟨h1, h2⟩ := hτN_bounds N ω
      by_cases hx : 0 ≤ S (ssrwHittingBtwn S a b N ω) ω
      · exact (pow_le_pow_left₀ hx h2 2).trans (le_max_right _ _)
      · push Not at hx
        have h_neg : -S (ssrwHittingBtwn S a b N ω) ω ≤ -a := by linarith
        have h_sq : (S (ssrwHittingBtwn S a b N ω) ω) ^ 2 ≤ a ^ 2 := by
          calc (S (ssrwHittingBtwn S a b N ω) ω) ^ 2
              = (-S (ssrwHittingBtwn S a b N ω) ω) ^ 2 := by ring
            _ ≤ (-a) ^ 2 := pow_le_pow_left₀ (by linarith) h_neg 2
            _ = a ^ 2 := by ring
        exact h_sq.trans (le_max_left _ _)
    have hτN_int_S : ∀ N, ∫ ω, S (ssrwHittingBtwn S a b N ω) ω ∂P = 0 := by
      intro N
      have hτN := ssrwHittingBtwn_isStoppingTime hS.martingale.stronglyAdapted.adapted a b N
      have h_le : ∀ ω, (ssrwHittingBtwn S a b N ω : WithTop ℕ) ≤ N :=
        fun ω => Nat.cast_le.mpr (ssrwHittingBtwn_le S a b N ω)
      have h_os := hS.martingale.stoppedValue_ae_eq_condExp_of_le_const hτN h_le
      change stoppedValue S (fun ω => (ssrwHittingBtwn S a b N ω : WithTop ℕ)) =ᵐ[P]
        P[S N | hτN.measurableSpace] at h_os
      have h_mg0 := hS.martingale.condExp_ae_eq (Nat.zero_le N)
      have h_sv : stoppedValue S (fun ω => (ssrwHittingBtwn S a b N ω : WithTop ℕ)) =
          fun ω => S (ssrwHittingBtwn S a b N ω) ω := rfl
      rw [← h_sv, integral_congr_ae h_os, integral_condExp (hτN.measurableSpace_le_of_le h_le),
        ← integral_condExp (ℱ.le 0), integral_congr_ae h_mg0]
      simp [hS.start_zero]
    have hτN_int_eq : ∀ N, ∫ ω, (ssrwHittingBtwn S a b N ω : ℝ) ∂P =
        ∫ ω, (S (ssrwHittingBtwn S a b N ω) ω) ^ 2 ∂P := by
      intro N
      have hτN := ssrwHittingBtwn_isStoppingTime hS.martingale.stronglyAdapted.adapted a b N
      have h_le : ∀ ω, (ssrwHittingBtwn S a b N ω : WithTop ℕ) ≤ N :=
        fun ω => Nat.cast_le.mpr (ssrwHittingBtwn_le S a b N ω)
      have h_mg2 := hS.sq_sub_martingale
      have h_os := h_mg2.stoppedValue_ae_eq_condExp_of_le_const hτN h_le
      change stoppedValue (fun n ω => (S n ω) ^ 2 - (n : ℝ))
          (fun ω => (ssrwHittingBtwn S a b N ω : WithTop ℕ)) =ᵐ[P]
        P[fun ω => (S N ω) ^ 2 - (N : ℝ) | hτN.measurableSpace] at h_os
      have h_mg0 := h_mg2.condExp_ae_eq (Nat.zero_le N)
      have h_int_sub : ∫ ω, ((S (ssrwHittingBtwn S a b N ω) ω) ^ 2 -
          (ssrwHittingBtwn S a b N ω : ℝ)) ∂P = 0 := by
        have h_sv : stoppedValue (fun n ω => (S n ω) ^ 2 - (n : ℝ))
            (fun ω => (ssrwHittingBtwn S a b N ω : WithTop ℕ)) =
            fun ω => (S (ssrwHittingBtwn S a b N ω) ω) ^ 2 - (ssrwHittingBtwn S a b N ω : ℝ) := rfl
        rw [← h_sv, integral_congr_ae h_os, integral_condExp (hτN.measurableSpace_le_of_le h_le),
          ← integral_condExp (ℱ.le 0), integral_congr_ae h_mg0]
        simp [hS.start_zero]
      have h_int_S2 : Integrable (fun ω => (S (ssrwHittingBtwn S a b N ω) ω) ^ 2) P := by
        refine Integrable.of_bound
          ((measurable_stopped_nat hSm (measurable_ssrwHittingBtwn hSm a b N)).pow_const 2).aestronglyMeasurable
          C (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hτN_sq_le N ω
      have h_int_τN : Integrable (fun ω => (ssrwHittingBtwn S a b N ω : ℝ)) P := by
        refine Integrable.of_bound
          (measurable_from_top.comp (measurable_ssrwHittingBtwn hSm a b N)).aestronglyMeasurable
          (N : ℝ) (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast h_le ω
      rw [integral_sub h_int_S2 h_int_τN] at h_int_sub
      linarith
    have hτN_le_C : ∀ N, ∫ ω, (ssrwHittingBtwn S a b N ω : ℝ) ∂P ≤ C := by
      intro N
      rw [hτN_int_eq N]
      calc ∫ ω, (S (ssrwHittingBtwn S a b N ω) ω) ^ 2 ∂P
          ≤ ∫ _, C ∂P := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
              (integrable_const C) (Eventually.of_forall fun ω => hτN_sq_le N ω)
        _ = C := by simp
    -- Show P(τ = ⊤) = 0 via Markov's inequality on {τ_N = N}
    have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ := by
      have h_sub_N : ∀ N : ℕ, {ω | τ ω = ⊤} ⊆ {ω | (N : ℝ) ≤ (ssrwHittingBtwn S a b N ω : ℝ)} := by
        intro N ω hω
        have h_not_lt : ¬ ssrwHittingBtwn S a b N ω < N := by
          intro hlt
          have h_stab : ∀ M, ssrwHittingBtwn S a b M ω ≤ ssrwHittingBtwn S a b N ω := by
            intro M
            rcases le_or_gt N M with hNM | hMN
            · rw [ssrwHittingBtwn_eq_of_lt S a b ω hNM hlt]
            · exact ssrwHittingBtwn_mono S a b ω hMN.le
          have h_le_top : τ ω ≤ (ssrwHittingBtwn S a b N ω : ℕ∞) :=
            iSup_le fun M => by exact_mod_cast h_stab M
          have h_lt_top : τ ω < ⊤ := lt_of_le_of_lt h_le_top (WithTop.coe_lt_top _)
          exact h_lt_top.ne hω
        exact_mod_cast not_lt.mp h_not_lt
      have h_null : P {ω | τ ω = ⊤} = 0 := by
        have h_real_zero : P.real {ω | τ ω = ⊤} = 0 := by
          refine le_antisymm ?_ measureReal_nonneg
          refine le_of_forall_pos_le_add fun ε hε => ?_
          obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
          have hN_pos : (0 : ℝ) < N := by
            have : 0 ≤ C / ε := div_nonneg hC_nonneg hε.le
            linarith
          have h_int_τN : Integrable (fun ω => (ssrwHittingBtwn S a b N ω : ℝ)) P := by
            refine Integrable.of_bound
              (measurable_from_top.comp (measurable_ssrwHittingBtwn hSm a b N)).aestronglyMeasurable
              (N : ℝ) (Eventually.of_forall fun ω => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast ssrwHittingBtwn_le S a b N ω
          have h_markov := mul_meas_ge_le_integral_of_nonneg
            (Eventually.of_forall fun ω => (Nat.cast_nonneg (ssrwHittingBtwn S a b N ω)))
            h_int_τN (N : ℝ)
          have h_mono := measureReal_mono (h_sub_N N) (measure_ne_top P _)
          have h1 : (N : ℝ) * P.real {ω | τ ω = ⊤} ≤ C :=
            (mul_le_mul_of_nonneg_left h_mono hN_pos.le).trans (h_markov.trans (hτN_le_C N))
          have h2 : P.real {ω | τ ω = ⊤} ≤ C / N := (le_div_iff₀' hN_pos).mpr h1
          have h3 : C / N < ε := (div_lt_iff₀ hN_pos).mpr (by
            have := (div_lt_iff₀ hε).mp hN
            linarith)
          linarith
        rw [measureReal_def] at h_real_zero
        exact (ENNReal.toReal_eq_zero_iff (P {ω | τ ω = ⊤})).mp h_real_zero |>.resolve_right
          (measure_ne_top P _)
      exact ae_iff.mpr (by simpa using h_null)
    -- Eventual stabilization a.e.
    have h_ev : ∀ᵐ ω ∂P, ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ssrwHittingBtwn S a b N ω = (τ ω).toNat ∧
          ssrwHittingBtwn S a b N ω < N ∧
          (S (τ ω).toNat ω = a ∨ S (τ ω).toNat ω = b) := by
      filter_upwards [hτ_fin] with ω hω
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hω.ne
      have hk_toNat : (τ ω).toNat = k := by rw [← hk]; rfl
      have h_le_k : ∀ N, ssrwHittingBtwn S a b N ω ≤ k := by
        intro N
        have : (ssrwHittingBtwn S a b N ω : ℕ∞) ≤ τ ω :=
          le_iSup (fun M => (ssrwHittingBtwn S a b M ω : ℕ∞)) N
        rw [← hk] at this
        exact Nat.cast_le.mp this
      -- Since ⨆ N, τ_N = k, there exists N₁ with τ_{N₁} = k
      have h_ex : ∃ N₁, ssrwHittingBtwn S a b N₁ ω = k := by
        by_contra h_neg
        push Not at h_neg
        have h_lt : ∀ N, ssrwHittingBtwn S a b N ω < k := fun N =>
          lt_of_le_of_ne (h_le_k N) (h_neg N)
        have hk_pos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · exfalso; exact absurd (h_lt 0) (Nat.not_lt_zero _)
          · exact hpos
        have h_le_pred : ∀ N, (ssrwHittingBtwn S a b N ω : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞) := fun N => by
          exact_mod_cast Nat.le_pred_of_lt (h_lt N)
        have h_sup : τ ω ≤ ((k - 1 : ℕ) : ℕ∞) := iSup_le h_le_pred
        rw [← hk] at h_sup
        have : k ≤ k - 1 := Nat.cast_le.mp h_sup
        omega
      obtain ⟨N₁, hN₁⟩ := h_ex
      refine ⟨max N₁ (k + 1), fun N hN => ?_⟩
      have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
      have hNk : k < N := Nat.lt_of_succ_le ((le_max_right N₁ (k + 1)).trans hN)
      have h_eq : ssrwHittingBtwn S a b N ω = k :=
        le_antisymm (h_le_k N) (hN₁ ▸ ssrwHittingBtwn_mono S a b ω hN1)
      have hlt : ssrwHittingBtwn S a b N ω < N := h_eq.symm ▸ hNk
      have h_mem : S k ω ∈ {x : ℝ | x ≤ a ∨ b ≤ x} := by
        rw [← h_eq]
        exact Function.hittingBtwn_mem_of_hittingBtwn_lt hlt
      have h_bds := hτN_bounds N ω
      rw [h_eq] at h_bds
      have h_ab : S k ω = a ∨ S k ω = b := by
        rcases h_mem with h_le | h_ge
        · left; linarith
        · right; linarith
      exact ⟨by rw [hk_toNat, h_eq], hlt, by rw [hk_toNat]; exact h_ab⟩
    -- Integrability of τ.toNat via Monotone Convergence
    have hτ_meas : Measurable (fun ω => (τ ω).toNat) :=
      measurable_enat_toNat.comp (measurable_ssrwHittingTime hSm a b)
    have hτ_int : Integrable (fun ω => ((τ ω).toNat : ℝ)) P := by
      have h_lint : ∫⁻ ω, ENNReal.ofReal ((τ ω).toNat : ℝ) ∂P ≤ ENNReal.ofReal C := by
        have h_ae_sup : (fun ω => ENNReal.ofReal ((τ ω).toNat : ℝ)) =ᵐ[P]
            fun ω => ⨆ N : ℕ, ENNReal.ofReal (ssrwHittingBtwn S a b N ω : ℝ) := by
          filter_upwards [h_ev] with ω ⟨N₀, hN₀⟩
          refine le_antisymm ?_ ?_
          · obtain ⟨h_eq, _, _⟩ := hN₀ N₀ le_rfl
            rw [← h_eq]
            exact le_iSup (fun N => ENNReal.ofReal (ssrwHittingBtwn S a b N ω : ℝ)) N₀
          · refine iSup_le fun N => ENNReal.ofReal_le_ofReal ?_
            rcases le_or_gt N₀ N with h1 | h2
            · rw [(hN₀ N h1).1]
            · exact_mod_cast (ssrwHittingBtwn_mono S a b ω h2.le).trans_eq (hN₀ N₀ le_rfl).1
        rw [lintegral_congr_ae h_ae_sup, lintegral_iSup]
        · refine iSup_le fun N => ?_
          have h_int_τN : Integrable (fun ω => (ssrwHittingBtwn S a b N ω : ℝ)) P := by
            refine Integrable.of_bound
              (measurable_from_top.comp (measurable_ssrwHittingBtwn hSm a b N)).aestronglyMeasurable
              (N : ℝ) (Eventually.of_forall fun ω => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast ssrwHittingBtwn_le S a b N ω
          rw [← ofReal_integral_eq_lintegral_ofReal h_int_τN
            (Eventually.of_forall fun _ => Nat.cast_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hτN_le_C N)
        · exact fun N => ENNReal.measurable_ofReal.comp
            (measurable_from_top.comp (measurable_ssrwHittingBtwn hSm a b N))
        · intro N M hNM ω
          exact ENNReal.ofReal_le_ofReal (by exact_mod_cast ssrwHittingBtwn_mono S a b ω hNM)
      refine ⟨(measurable_from_top.comp hτ_meas).aestronglyMeasurable, ?_⟩
      have h_eq : (fun ω => ‖((τ ω).toNat : ℝ)‖ₑ) = fun ω => ENNReal.ofReal ((τ ω).toNat : ℝ) := by
        ext ω
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      change ∫⁻ ω, ‖((τ ω).toNat : ℝ)‖ₑ ∂P < ⊤
      rw [h_eq]
      exact lt_of_le_of_lt h_lint ENNReal.ofReal_lt_top
    -- Dominated convergence for S(τ) and S(τ)^2
    have hS_τ_meas : Measurable (fun ω => S (τ ω).toNat ω) := measurable_stopped_nat hSm hτ_meas
    have hS_τ_int_zero : ∫ ω, S (τ ω).toNat ω ∂P = 0 := by
      have h_tend := tendsto_integral_of_dominated_convergence
        (F := fun N ω => S (ssrwHittingBtwn S a b N ω) ω)
        (f := fun ω => S (τ ω).toNat ω)
        (bound := fun _ => max (-a) b)
        (fun N => (measurable_stopped_nat hSm (measurable_ssrwHittingBtwn hSm a b N)).aestronglyMeasurable)
        (integrable_const (max (-a) b) : Integrable _ P)
        (fun N => Eventually.of_forall fun ω => ?_)
        ?ae_lim
      · have h_const : Tendsto (fun N => ∫ ω, S (ssrwHittingBtwn S a b N ω) ω ∂P) atTop (𝓝 0) := by
          simp only [hτN_int_S]
          exact tendsto_const_nhds
        exact tendsto_nhds_unique h_tend h_const
      · rw [Real.norm_eq_abs, abs_le]
        have ⟨h1, h2⟩ := hτN_bounds N ω
        exact ⟨by linarith [le_max_left (-a) b], by linarith [le_max_right (-a) b]⟩
      case ae_lim =>
        filter_upwards [h_ev] with ω ⟨N₀, hN₀⟩
        refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
        rw [(hN₀ N hN).1]
    have h_int_τ_eq_sq : ∫ ω, ((τ ω).toNat : ℝ) ∂P = ∫ ω, (S (τ ω).toNat ω) ^ 2 ∂P := by
      have h_tend_S2 := tendsto_integral_of_dominated_convergence
        (F := fun N ω => (S (ssrwHittingBtwn S a b N ω) ω) ^ 2)
        (f := fun ω => (S (τ ω).toNat ω) ^ 2)
        (bound := fun _ => C)
        (fun N => ((measurable_stopped_nat hSm
          (measurable_ssrwHittingBtwn hSm a b N)).pow_const 2).aestronglyMeasurable)
        (integrable_const C)
        (fun N => Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hτN_sq_le N ω)
        (by
          filter_upwards [h_ev] with ω ⟨N₀, hN₀⟩
          refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
          rw [(hN₀ N hN).1])
      have h_tend_τ : Tendsto (fun N => ∫ ω, (ssrwHittingBtwn S a b N ω : ℝ) ∂P) atTop
          (𝓝 (∫ ω, ((τ ω).toNat : ℝ) ∂P)) := by
        refine tendsto_integral_of_dominated_convergence
          (bound := fun ω => ((τ ω).toNat : ℝ))
          (fun N => (measurable_from_top.comp (measurable_ssrwHittingBtwn hSm a b N)).aestronglyMeasurable)
          hτ_int
          (fun N => ?_)
          ?ae_lim2
        · filter_upwards [h_ev] with ω ⟨N₀, hN₀⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          rcases le_or_gt N₀ N with h1 | h2
          · rw [(hN₀ N h1).1]
          · exact_mod_cast (ssrwHittingBtwn_mono S a b ω h2.le).trans_eq (hN₀ N₀ le_rfl).1
        case ae_lim2 =>
          filter_upwards [h_ev] with ω ⟨N₀, hN₀⟩
          refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
          rw [(hN₀ N hN).1]
      have h_eq_fn : (fun N => ∫ ω, (ssrwHittingBtwn S a b N ω : ℝ) ∂P) =
          fun N => ∫ ω, (S (ssrwHittingBtwn S a b N ω) ω) ^ 2 ∂P := funext hτN_int_eq
      rw [h_eq_fn] at h_tend_τ
      exact tendsto_nhds_unique h_tend_τ h_tend_S2
    -- Identify the distribution of S(τ) as twoPointLaw a b and compute E[τ] = -a * b
    have h_ae_ab : ∀ᵐ ω ∂P, S (τ ω).toNat ω = a ∨ S (τ ω).toNat ω = b := by
      filter_upwards [h_ev] with ω ⟨N₀, hN₀⟩
      exact (hN₀ N₀ le_rfl).2.2
    let A : Set Ω := {ω | S (τ ω).toNat ω = a}
    let B : Set Ω := {ω | S (τ ω).toNat ω = b}
    have hA_meas : MeasurableSet A := hS_τ_meas (measurableSet_singleton a)
    have hB_meas : MeasurableSet B := hS_τ_meas (measurableSet_singleton b)
    have h_disj : Disjoint A B := by
      rw [Set.disjoint_iff]
      intro ω ⟨h1, h2⟩
      simp only [A, B, Set.mem_ofPred_eq] at h1 h2
      linarith
    have h_union_ae : P ((A ∪ B)ᶜ) = 0 := by
      have h_ae : ∀ᵐ ω ∂P, ω ∈ A ∪ B := h_ae_ab
      exact ae_iff.mp h_ae
    have h_sum_one : P.real A + P.real B = 1 := by
      have h_compl : P (A ∪ B) + P ((A ∪ B)ᶜ) = 1 := by
        rw [measure_add_measure_compl (hA_meas.union hB_meas), measure_univ]
      rw [h_union_ae, add_zero] at h_compl
      have h_un : P A + P B = 1 := by
        rw [← measure_union h_disj hB_meas, h_compl]
      have h1 := congrArg ENNReal.toReal h_un
      rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ENNReal.toReal_one] at h1
      simpa [measureReal_def] using h1
    have h_ind_eq : (fun ω => S (τ ω).toNat ω) =ᵐ[P]
        fun ω => A.indicator (fun _ => a) ω + B.indicator (fun _ => b) ω := by
      filter_upwards [h_ae_ab] with ω hω
      rcases hω with h1 | h2
      · have hωA : ω ∈ A := h1
        have hωB : ω ∉ B := fun hb => Set.disjoint_left.mp h_disj hωA hb
        simp [h1, hωA, hωB]
      · have hωB : ω ∈ B := h2
        have hωA : ω ∉ A := fun ha => Set.disjoint_right.mp h_disj hωB ha
        simp [h2, hωA, hωB]
    have h_lin : P.real A * a + P.real B * b = 0 := by
      have h_int_ind : ∫ ω, (A.indicator (fun _ => a) ω + B.indicator (fun _ => b) ω) ∂P = 0 := by
        rw [← integral_congr_ae h_ind_eq]
        exact hS_τ_int_zero
      rw [integral_add ((integrable_const _).indicator hA_meas)
        ((integrable_const _).indicator hB_meas),
        integral_indicator_const _ hA_meas, integral_indicator_const _ hB_meas,
        smul_eq_mul, smul_eq_mul] at h_int_ind
      exact h_int_ind
    have h_pA : P.real A = b / (b - a) := by
      have h_eq : (b - a) * P.real A = b := by
        calc (b - a) * P.real A = b * (P.real A + P.real B) - (P.real A * a + P.real B * b) := by ring
          _ = b * 1 - 0 := by rw [h_sum_one, h_lin]
          _ = b := by ring
      field_simp [hba.ne']
      linarith
    have h_pB : P.real B = -a / (b - a) := by
      have h_eq : (b - a) * P.real B = -a := by
        calc (b - a) * P.real B = -a * (P.real A + P.real B) + (P.real A * a + P.real B * b) := by ring
          _ = -a * 1 + 0 := by rw [h_sum_one, h_lin]
          _ = -a := by ring
      field_simp [hba.ne']
      linarith
    have h_PA_enn : P A = ENNReal.ofReal (b / (b - a)) := by
      rw [← h_pA, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    have h_PB_enn : P B = ENNReal.ofReal (-a / (b - a)) := by
      rw [← h_pB, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    refine ⟨hτ_fin, ?_, hτ_int, ?_⟩
    · ext s hs
      rw [Measure.map_apply hS_τ_meas hs]
      have h_ae_set : (fun ω => S (τ ω).toNat ω) ⁻¹' s =ᵐ[P]
          ((if a ∈ s then A else ∅) ∪ (if b ∈ s then B else ∅) : Set Ω) := by
        filter_upwards [h_ae_ab] with ω hω
        change (S (τ ω).toNat ω ∈ s) ↔ (ω ∈ (if a ∈ s then A else ∅) ∪ (if b ∈ s then B else ∅))
        rcases hω with h1 | h2
        · have hωA : ω ∈ A := h1
          have hωB : ω ∉ B := fun hb => Set.disjoint_left.mp h_disj hωA hb
          by_cases has : a ∈ s <;> by_cases hbs : b ∈ s <;> simp [h1, hωA, hωB, has, hbs]
        · have hωB : ω ∈ B := h2
          have hωA : ω ∉ A := fun ha => Set.disjoint_right.mp h_disj hωB ha
          by_cases has : a ∈ s <;> by_cases hbs : b ∈ s <;> simp [h2, hωA, hωB, has, hbs]
      rw [measure_congr h_ae_set, measure_union]
      · simp only [twoPointLaw, ha, hb, and_self, ↓reduceIte, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hs]
        by_cases ha_s : a ∈ s <;> by_cases hb_s : b ∈ s <;> simp [ha_s, hb_s, h_PA_enn, h_PB_enn]
      · by_cases ha_s : a ∈ s <;> by_cases hb_s : b ∈ s <;> simp [ha_s, hb_s, h_disj]
      · by_cases hb_s : b ∈ s <;> simp [hb_s, hB_meas]
    · rw [h_int_τ_eq_sq]
      have h_ind_sq : (fun ω => (S (τ ω).toNat ω) ^ 2) =ᵐ[P]
          fun ω => A.indicator (fun _ => a ^ 2) ω + B.indicator (fun _ => b ^ 2) ω := by
        filter_upwards [h_ae_ab] with ω hω
        rcases hω with h1 | h2
        · have hωA : ω ∈ A := h1
          have hωB : ω ∉ B := fun hb => Set.disjoint_left.mp h_disj hωA hb
          simp [h1, hωA, hωB]
        · have hωB : ω ∈ B := h2
          have hωA : ω ∉ A := fun ha => Set.disjoint_right.mp h_disj hωB ha
          simp [h2, hωA, hωB]
      rw [integral_congr_ae h_ind_sq,
        integral_add ((integrable_const _).indicator hA_meas)
          ((integrable_const _).indicator hB_meas),
        integral_indicator_const _ hA_meas, integral_indicator_const _ hB_meas,
        smul_eq_mul, smul_eq_mul, h_pA, h_pB]
      field_simp [hba.ne']
      ring

lemma skorokhodMixture_int_ae {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_int_supp : ∀ᵐ x ∂μ, ∃ k : ℤ, (k : ℝ) = x) :
    ∀ᵐ p : ℝ × ℝ ∂(skorokhodMixture μ),
      (p.1 = 0 ∧ p.2 = 0) ∨ (∃ ka kb : ℤ, ka < 0 ∧ 0 < kb ∧ p.1 = ka ∧ p.2 = kb) := by
  dsimp only [skorokhodMixture]
  split_ifs with h_pos
  · rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) (by simp : Measure.dirac ((0, 0) : ℝ × ℝ) ({(0, 0)}ᶜ) = 0)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h0
    apply hp
    left; simp [h0]
  · rw [ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · rw [ae_withDensity_iff (measurable_skorokhodWeight _)]
      have h_int_Iio : ∀ᵐ a ∂(μ.restrict (Set.Iio 0)), ∃ ka : ℤ, ka < 0 ∧ a = (ka : ℝ) := by
        filter_upwards [ae_restrict_of_ae h_int_supp, ae_restrict_mem measurableSet_Iio] with a ha1 ha2
        rcases ha1 with ⟨ka, rfl⟩
        exact ⟨ka, by simpa using ha2, rfl⟩
      have h_int_Ioi : ∀ᵐ b ∂(μ.restrict (Set.Ioi 0)), ∃ kb : ℤ, 0 < kb ∧ b = (kb : ℝ) := by
        filter_upwards [ae_restrict_of_ae h_int_supp, ae_restrict_mem measurableSet_Ioi] with b hb1 hb2
        rcases hb1 with ⟨kb, rfl⟩
        exact ⟨kb, by simpa using hb2, rfl⟩
      have h_prod : ∀ᵐ p : ℝ × ℝ ∂((μ.restrict (Set.Iio 0)).prod (μ.restrict (Set.Ioi 0))),
          (∃ ka : ℤ, ka < 0 ∧ p.1 = (ka : ℝ)) ∧ (∃ kb : ℤ, 0 < kb ∧ p.2 = (kb : ℝ)) := by
        set μ₁ := μ.restrict (Set.Iio (0 : ℝ))
        set μ₂ := μ.restrict (Set.Ioi (0 : ℝ))
        have h1 : μ₁ {a : ℝ | ¬ ∃ ka : ℤ, ka < 0 ∧ a = (ka : ℝ)} = 0 := ae_iff.mp h_int_Iio
        have h2 : μ₂ {b : ℝ | ¬ ∃ kb : ℤ, 0 < kb ∧ b = (kb : ℝ)} = 0 := ae_iff.mp h_int_Ioi
        have h1_prod : (μ₁.prod μ₂) ({a : ℝ | ¬ ∃ ka : ℤ, ka < 0 ∧ a = (ka : ℝ)} ×ˢ Set.univ) = 0 := by
          rw [Measure.prod_prod, h1, zero_mul]
        have h2_prod : (μ₁.prod μ₂) (Set.univ ×ˢ {b : ℝ | ¬ ∃ kb : ℤ, 0 < kb ∧ b = (kb : ℝ)}) = 0 := by
          rw [Measure.prod_prod, h2, mul_zero]
        have h_ae1 : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₂), ∃ ka : ℤ, ka < 0 ∧ p.1 = (ka : ℝ) := by
          rw [ae_iff]
          exact measure_mono_null (fun p hp => by
            simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true]
            exact hp) h1_prod
        have h_ae2 : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₂), ∃ kb : ℤ, 0 < kb ∧ p.2 = (kb : ℝ) := by
          rw [ae_iff]
          exact measure_mono_null (fun p hp => by
            simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, true_and]
            exact hp) h2_prod
        exact h_ae1.and h_ae2
      filter_upwards [h_prod] with p ⟨⟨ka, hka, hp1⟩, ⟨kb, hkb, hp2⟩⟩ _
      right; exact ⟨ka, kb, hka, hkb, hp1, hp2⟩
    · rw [ae_iff]
      refine measure_mono_null (fun p hp => ?_)
        (by simp : (μ {0} • Measure.dirac ((0, 0) : ℝ × ℝ)) ({(0, 0)}ᶜ) = 0)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h0
      apply hp
      left; simp [h0]

/-- **Skorokhod's Embedding Theorem** (for simple symmetric random walk):
Given any centered probability measure `μ` on `ℝ` with finite second moment (`∫ x² dμ < ∞`)
supported on `ℤ`, and any simple symmetric random walk `S` on `(Ω, P)`, on the randomized
product probability space `(Ω × (ℝ × ℝ), P.prod (skorokhodMixture μ))`, the stopping time
`τ(ω, (a, b)) = ssrwHittingTime S a b ω` is almost surely finite, embeds `μ` as
`Law(S_τ) = μ`, and satisfies Wald's second identity `E[τ] = ∫ x² dμ`. -/
theorem skorokhod_embedding_ssrw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : IsSSRW P ℱ S)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h_sq : Integrable (fun x : ℝ => x ^ 2) μ)
    (h_mean : ∫ x, x ∂μ = 0) (h_int_supp : ∀ᵐ x ∂μ, ∃ k : ℤ, (k : ℝ) = x) :
    let Q := skorokhodMixture μ
    let M := P.prod Q
    let τ : Ω × (ℝ × ℝ) → ℕ∞ := fun z => ssrwHittingTime S z.2.1 z.2.2 z.1
    IsProbabilityMeasure M ∧
      Measurable τ ∧
      (∀ᵐ z ∂M, τ z < ⊤) ∧
      M.map (fun z => S (τ z).toNat z.1) = μ ∧
      Integrable (fun z => ((τ z).toNat : ℝ)) M ∧
      ∫ z, ((τ z).toNat : ℝ) ∂M = ∫ x, x ^ 2 ∂μ := by
  intro Q M τ
  classical
  have hSm : ∀ n, Measurable (S n) := fun n =>
    (hS.martingale.stronglyAdapted n).measurable.mono (ℱ.le n) le_rfl
  obtain ⟨hQ_prob, hQ_bind, hQ_int, hQ_eq⟩ := skorokhod_twoPoint_decomposition h_sq h_mean
  have hM_prob : IsProbabilityMeasure M := inferInstance
  have hτ_meas : Measurable τ := ssrwHittingTime_measurable_prod hSm
  have hQ_ae := skorokhodMixture_int_ae h_int_supp
  have h_ae_fin : ∀ᵐ z ∂M, τ z < ⊤ := by
    have h_meas_set : MeasurableSet {z : Ω × (ℝ × ℝ) | ¬ τ z < ⊤} :=
      (hτ_meas (measurableSet_singleton (⊤ : ℕ∞))).congr (by ext z; simp [lt_top_iff_ne_top])
    rw [ae_iff]
    change M {z : Ω × (ℝ × ℝ) | ¬ τ z < ⊤} = 0
    rw [Measure.prod_apply_symm h_meas_set]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hQ_ae] with p hp
    have h_fin := (ssrw_twoPoint_embedding hS hp).1
    rw [ae_iff] at h_fin
    exact h_fin
  have h_lint : ∫⁻ z, ENNReal.ofReal ((τ z).toNat : ℝ) ∂M = ENNReal.ofReal (∫ x, x ^ 2 ∂μ) := by
    have h_meas_f : Measurable (fun z : Ω × (ℝ × ℝ) => ENNReal.ofReal ((τ z).toNat : ℝ)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_from_top.comp (measurable_enat_toNat.comp hτ_meas))
    rw [lintegral_prod_symm _ h_meas_f.aemeasurable]
    have h_ae_inner : (fun p : ℝ × ℝ => ∫⁻ ω, ENNReal.ofReal ((τ (ω, p)).toNat : ℝ) ∂P) =ᵐ[Q]
        fun p : ℝ × ℝ => ENNReal.ofReal (-p.1 * p.2) := by
      filter_upwards [hQ_ae] with p hp
      obtain ⟨_, _, h_int_p, h_eq_p⟩ := ssrw_twoPoint_embedding hS hp
      change ∫⁻ ω, ENNReal.ofReal ((ssrwHittingTime S p.1 p.2 ω).toNat : ℝ) ∂P =
        ENNReal.ofReal (-p.1 * p.2)
      rw [← ofReal_integral_eq_lintegral_ofReal h_int_p
        (Eventually.of_forall fun _ => Nat.cast_nonneg _), h_eq_p]
    have h_ae_nonneg_Q : ∀ᵐ p : ℝ × ℝ ∂Q, 0 ≤ -p.1 * p.2 := by
      filter_upwards [hQ_ae] with p hp
      rcases hp with ⟨h1, h2⟩ | ⟨ka, kb, hka, hkb, h1, h2⟩
      · simp [h1, h2]
      · rw [h1, h2]
        have hka' : (ka : ℝ) < 0 := Int.cast_lt_zero.mpr hka
        have hkb' : 0 < (kb : ℝ) := Int.cast_pos.mpr hkb
        exact mul_nonneg (neg_nonneg.mpr hka'.le) hkb'.le
    rw [lintegral_congr_ae h_ae_inner,
      ← ofReal_integral_eq_lintegral_ofReal hQ_int h_ae_nonneg_Q, hQ_eq]
  have hM_int : Integrable (fun z => ((τ z).toNat : ℝ)) M := by
    refine ⟨(measurable_from_top.comp (measurable_enat_toNat.comp hτ_meas)).aestronglyMeasurable, ?_⟩
    have h_eq : (fun z => ‖((τ z).toNat : ℝ)‖ₑ) = fun z => ENNReal.ofReal ((τ z).toNat : ℝ) := by
      ext z; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    change ∫⁻ z, ‖((τ z).toNat : ℝ)‖ₑ ∂M < ⊤
    rw [h_eq, h_lint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hM_prob, hτ_meas, h_ae_fin, ?_, hM_int, ?_⟩
  · ext s hs
    have hS_τ_meas : Measurable (fun z : Ω × (ℝ × ℝ) => S (τ z).toNat z.1) :=
      measurable_stopped_nat (fun n => (hSm n).comp measurable_fst)
        (measurable_enat_toNat.comp hτ_meas)
    rw [Measure.map_apply hS_τ_meas hs, ← hQ_bind, Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.prod_apply_symm (hs.preimage hS_τ_meas)]
    refine lintegral_congr_ae ?_
    filter_upwards [hQ_ae] with p hp
    have h_map := (ssrw_twoPoint_embedding hS hp).2.1
    have hS_p_meas : Measurable (fun ω => S (ssrwHittingTime S p.1 p.2 ω).toNat ω) :=
      measurable_stopped_nat hSm (measurable_enat_toNat.comp (measurable_ssrwHittingTime hSm p.1 p.2))
    have h_pre : (fun ω => (ω, p)) ⁻¹' ((fun z : Ω × (ℝ × ℝ) => S (τ z).toNat z.1) ⁻¹' s) =
        (fun ω => S (ssrwHittingTime S p.1 p.2 ω).toNat ω) ⁻¹' s := rfl
    rw [h_pre, ← Measure.map_apply hS_p_meas hs, h_map]
    rfl
  · rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => Nat.cast_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hM_int (Eventually.of_forall fun _ => Nat.cast_nonneg _),
      h_lint]

end SSRW

end SkorokhodEmbedding
