module

public import Mathlib

/-!
# The Vitali-Hahn-Saks Theorem

This file formalizes the **Vitali-Hahn-Saks theorem**:
given a finite measure `ν` on a measurable space `(Ω, ℱ)` and a sequence of finite signed measures
`μ n : SignedMeasure Ω` such that `μ n ≪ ν` for all `n` and `lim_{n→∞} μ n E` exists in `ℝ`
for every measurable set `E`, we prove:
1. `{μ n}` is **uniformly absolutely continuous** with respect to `ν`:
   `∀ ε > 0, ∃ δ > 0, ∀ E, MeasurableSet E → ν E < δ → ∀ n, |μ n E| ≤ ε`,
   proved via the Baire category theorem on the complete metric space of `ν`-a.e. indicator
   functions in `L¹(ν)`.
2. The setwise limit `μ_lim E = lim_{n→∞} μ n E` is a countably additive `SignedMeasure Ω`
   satisfying `μ_lim ≪ ν`.
-/

@[expose] public section

namespace VitaliHahnSaks

open Filter Topology MeasureTheory
open scoped ENNReal symmDiff

private lemma finite_ac_eps_delta {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] (h_ac : μ ≪ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ E : Set Ω, MeasurableSet E → ν E < δ → (μ E).toReal < ε := by
  by_contra h_neg
  push Not at h_neg
  have h_seq : ∀ k : ℕ, ∃ E : Set Ω,
      MeasurableSet E ∧ ν E < (1 / 2 : ℝ≥0∞) ^ (k + 1) ∧ ε ≤ (μ E).toReal := by
    intro k
    have hk_pos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ (k + 1) :=
      ENNReal.pow_pos (by norm_num) _
    exact h_neg ((1 / 2 : ℝ≥0∞) ^ (k + 1)) hk_pos
  choose E hE_meas hE_nu hE_mu using h_seq
  let T : ℕ → Set Ω := fun m => ⋃ k ≥ m, E k
  have hT_meas : ∀ m, MeasurableSet (T m) := fun m =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hE_meas k
  let L : Set Ω := ⋂ m, T m
  have hL_meas : MeasurableSet L := MeasurableSet.iInter hT_meas
  have h_nu_sum : (∑' k : ℕ, ν (E k)) ≠ ⊤ := by
    have h_le : (∑' k : ℕ, ν (E k)) ≤ ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) :=
      tsum_le_tsum (fun k => (hE_nu k).le)
    have h_geom : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) = 1 := by
      have h1 : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) =
          (1 / 2 : ℝ≥0∞) * ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        ext k
        rw [pow_succ']
      have h_sub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 :=
        ENNReal.sub_eq_of_eq_add (by norm_num)
          (by simpa [one_div] using ENNReal.inv_two_add_inv_two.symm)
      rw [h1, ENNReal.tsum_geometric, h_sub]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [h_geom] at h_le
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h_le
  have hL_nu : ν L = 0 := by
    have hL_eq : L = Filter.limsup E atTop := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      rfl
    rw [hL_eq]
    exact measure_limsup_atTop_eq_zero h_nu_sum
  have hL_mu : μ L = 0 := h_ac hL_nu
  have h_anti : Antitone T := fun m n hmn => Set.iUnion₂_mono' fun k hk => ⟨k, hmn.trans hk, le_rfl⟩
  have h_tend : Tendsto (fun m => μ (T m)) atTop (𝓝 (μ L)) :=
    tendsto_measure_iInter_atTop (fun m => (hT_meas m).nullMeasurableSet) h_anti
      ⟨0, measure_ne_top μ _⟩
  rw [hL_mu] at h_tend
  have h_eps_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  obtain ⟨m, hm⟩ := eventually_atTop.mp (h_tend (Iio_mem_nhds h_eps_pos))
  have h_le_Tm : ENNReal.ofReal ε ≤ μ (T m) := by
    have h1 : ENNReal.ofReal ε ≤ μ (E m) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E m))]
      exact ENNReal.ofReal_le_ofReal (hE_mu m)
    exact h1.trans (measure_mono fun ω hω => Set.mem_iUnion₂.mpr ⟨m, le_rfl, hω⟩)
  have hm_lt : μ (T m) < ENNReal.ofReal ε := hm m le_rfl
  exact absurd (h_le_Tm.trans_lt hm_lt) (lt_irrefl _)

private lemma signedMeasure_ac_totalVariation {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {s : SignedMeasure Ω}
    (h_ac : ∀ E : Set Ω, MeasurableSet E → ν E = 0 → s E = 0) :
    s.totalVariation ≪ ν := by
  have h1 : s ≪ᵥ ν.toENNRealVectorMeasure :=
    VectorMeasure.AbsolutelyContinuous.mk fun E hE hνE => by
      rw [Measure.toENNRealVectorMeasure_apply_measurable hE] at hνE
      exact h_ac E hE hνE
  rw [SignedMeasure.absolutelyContinuous_ennreal_iff,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at h1
  exact h1

private lemma signedMeasure_abs_le_totalVariation {Ω : Type*} [MeasurableSpace Ω]
    (s : SignedMeasure Ω) {E : Set Ω} (hE : MeasurableSet E) :
    |s E| ≤ (s.totalVariation E).toReal := by
  have h_eq : s = s.toJordanDecomposition.toSignedMeasure :=
    s.toSignedMeasure_toJordanDecomposition.symm
  conv_lhs => rw [h_eq]
  rw [JordanDecomposition.toSignedMeasure, _root_.sub_apply,
    Measure.toSignedMeasure_apply_measurable hE, Measure.toSignedMeasure_apply_measurable hE,
    measureReal_def, measureReal_def, SignedMeasure.totalVariation, FunLike.coe_add, Pi.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])

private lemma signedMeasure_eps_delta {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {s : SignedMeasure Ω}
    (h_ac : ∀ E : Set Ω, MeasurableSet E → ν E = 0 → s E = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ E : Set Ω, MeasurableSet E → ν E < δ → |s E| < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := finite_ac_eps_delta (signedMeasure_ac_totalVariation h_ac) hε
  refine ⟨δ, hδ_pos, fun E hE hνE => ?_⟩
  exact (signedMeasure_abs_le_totalVariation s hE).trans_lt (hδ E hE hνE)

private def IndicatorSet {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) : Set (Lp ℝ 1 ν) :=
  {f : Lp ℝ 1 ν | ∀ᵐ ω ∂ν, f ω = 0 ∨ f ω = 1}

private lemma isClosed_indicatorSet {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) :
    IsClosed (IndicatorSet ν) := by
  have h_seq : IsSeqClosed (IndicatorSet ν) := by
    intro u f hu h_tend
    obtain ⟨φ, -, hφ_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (E := ℝ) h_tend).exists_seq_tendsto_ae
    have h_all : ∀ᵐ ω ∂ν, ∀ k, u (φ k) ω = 0 ∨ u (φ k) ω = 1 :=
      ae_all_iff.mpr fun k => hu (φ k)
    filter_upwards [hφ_ae, h_all] with ω hω_lim hω_mem
    have h_closed : IsClosed ({(0 : ℝ), 1} : Set ℝ) :=
      isClosed_singleton.union isClosed_singleton
    have h_mem : ∀ k, u (φ k) ω ∈ ({(0 : ℝ), 1} : Set ℝ) := fun k => hω_mem k
    exact h_closed.mem_of_tendsto hω_lim (Eventually.of_forall h_mem)
  exact h_seq.isClosed

private noncomputable def indOfSet {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {E : Set Ω} (hE : MeasurableSet E) : IndicatorSet ν :=
  ⟨indicatorConstLp 1 hE (measure_ne_top ν E) (1 : ℝ), by
    filter_upwards [indicatorConstLp_coeFn (E := ℝ)] with ω hω
    rw [hω]
    by_cases h : ω ∈ E <;> simp [h]⟩

private noncomputable def setOfInd {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (f : IndicatorSet ν) : Set Ω :=
  toMeasurable ν {ω | (f.1 : Ω → ℝ) ω = 1}

private lemma measurableSet_setOfInd {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (f : IndicatorSet ν) : MeasurableSet (setOfInd f) :=
  measurableSet_toMeasurable ν _

private lemma setOfInd_ae_eq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (f : IndicatorSet ν) :
    (setOfInd f).indicator (fun _ => (1 : ℝ)) =ᵐ[ν] (f.1 : Ω → ℝ) := by
  have h_null : NullMeasurableSet {ω | (f.1 : Ω → ℝ) ω = 1} ν :=
    ((Lp.aestronglyMeasurable f.1).aemeasurable.nullMeasurable
      (measurableSet_singleton (1 : ℝ)))
  have h_ae : setOfInd f =ᵐ[ν] {ω | (f.1 : Ω → ℝ) ω = 1} :=
    h_null.toMeasurable_ae_eq
  filter_upwards [h_ae, f.2] with ω hω_set hω_01
  have h_iff : ω ∈ setOfInd f ↔ (f.1 : Ω → ℝ) ω = 1 := by
    simpa [Set.mem_ofPred_eq] using hω_set
  by_cases h1 : (f.1 : Ω → ℝ) ω = 1
  · have h_mem : ω ∈ setOfInd f := h_iff.mpr h1
    simp [h_mem, h1]
  · have h_not : ω ∉ setOfInd f := fun hm => h1 (h_iff.mp hm)
    rcases hω_01 with h0 | h1'
    · simp [h_not, h0]
    · exact absurd h1' h1

private lemma indOfSet_setOfInd {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (f : IndicatorSet ν) :
    indOfSet ν (measurableSet_setOfInd f) = f := by
  have h_ind : ((indOfSet ν (measurableSet_setOfInd f)).1 : Ω → ℝ) =ᵐ[ν]
      (setOfInd f).indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn (hs := measurableSet_setOfInd f) (hμs := measure_ne_top ν _)
  exact Subtype.ext (Lp.ext (h_ind.trans (setOfInd_ae_eq f)))

private lemma setOfInd_indOfSet_ae {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {E : Set Ω} (hE : MeasurableSet E) :
    ν (setOfInd (indOfSet ν hE) ∆ E) = 0 := by
  have h_ind : (indicatorConstLp 1 hE (measure_ne_top ν E) (1 : ℝ) : Ω → ℝ) =ᵐ[ν]
      E.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  have h_ae : (setOfInd (indOfSet ν hE)).indicator (fun _ => (1 : ℝ)) =ᵐ[ν]
      E.indicator (fun _ => (1 : ℝ)) :=
    (setOfInd_ae_eq _).trans h_ind
  have h_sub : (setOfInd (indOfSet ν hE) ∆ E : Set Ω) ⊆
      {ω | (setOfInd (indOfSet ν hE)).indicator (fun _ => (1 : ℝ)) ω ≠
        E.indicator (fun _ => (1 : ℝ)) ω} := by
    intro ω hω
    rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  exact measure_mono_null h_sub (ae_iff.mp h_ae)

private lemma dist_ind_eq {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (f g : IndicatorSet ν) :
    dist f g = (ν (setOfInd f ∆ setOfInd g)).toReal := by
  change dist f.1 g.1 = _
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  have h_ae : (fun ω => ‖(f.1 - g.1 : Lp ℝ 1 ν) ω‖ₑ) =ᵐ[ν]
      (setOfInd f ∆ setOfInd g).indicator (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [Lp.coeFn_sub f.1 g.1, setOfInd_ae_eq f, setOfInd_ae_eq g] with ω hsub hf hg
    rw [hsub, Pi.sub_apply, ← hf, ← hg]
    by_cases h1 : ω ∈ setOfInd f <;> by_cases h2 : ω ∈ setOfInd g <;>
      simp [h1, h2, Set.mem_symmDiff]
  rw [lintegral_congr_ae h_ae,
    lintegral_indicator (measurableSet_setOfInd f |>.symmDiff (measurableSet_setOfInd g)),
    setLIntegral_const, one_mul]

private lemma dist_indOfSet_eq {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    dist (indOfSet ν hA) (indOfSet ν hB) = (ν (A ∆ B)).toReal := by
  rw [dist_ind_eq]
  congr 1
  have h1 := setOfInd_indOfSet_ae ν hA
  have h2 := setOfInd_indOfSet_ae ν hB
  apply measure_congr
  have hae1 : (setOfInd (indOfSet ν hA) : Set Ω) =ᵐ[ν] A := by
    have h1' : ∀ᵐ ω ∂ν, ω ∉ setOfInd (indOfSet ν hA) ∆ A := ae_iff.mpr (by simpa using h1)
    filter_upwards [h1'] with ω hω
    by_cases h_mem : ω ∈ A <;> simp [Set.mem_symmDiff, h_mem] at hω ⊢ <;> exact hω
  have hae2 : (setOfInd (indOfSet ν hB) : Set Ω) =ᵐ[ν] B := by
    have h2' : ∀ᵐ ω ∂ν, ω ∉ setOfInd (indOfSet ν hB) ∆ B := ae_iff.mpr (by simpa using h2)
    filter_upwards [h2'] with ω hω
    by_cases h_mem : ω ∈ B <;> simp [Set.mem_symmDiff, h_mem] at hω ⊢ <;> exact hω
  exact hae1.symmDiff hae2

/-- **Vitali-Hahn-Saks theorem (uniform absolute continuity)**:
on a measurable space `(Ω, ℱ)` with a finite measure `ν`, if `μ : ℕ → SignedMeasure Ω`
satisfies `μ n ≪ ν` for all `n` and `lim_{n→∞} μ n E` exists in `ℝ` for every measurable set `E`,
then `{μ n}` is uniformly absolutely continuous with respect to `ν`:
for every `ε > 0`, there exists `δ > 0` such that `ν E < δ → ∀ n, |μ n E| ≤ ε`. -/
theorem vitali_hahn_saks_uniform_ac {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (μ : ℕ → SignedMeasure Ω)
    (h_ac : ∀ n : ℕ, ∀ E : Set Ω, MeasurableSet E → ν E = 0 → μ n E = 0)
    (h_conv : ∀ E : Set Ω, MeasurableSet E → ∃ l : ℝ, Tendsto (fun n => μ n E) atTop (𝓝 l)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ E : Set Ω, MeasurableSet E → ν E < δ → ∀ n : ℕ, |μ n E| ≤ ε := by
  intro ε hε
  have : CompleteSpace (IndicatorSet ν) := (isClosed_indicatorSet ν).completeSpace_coe
  have : Nonempty (IndicatorSet ν) := ⟨indOfSet ν MeasurableSet.empty⟩
  let F : ℕ → IndicatorSet ν → ℝ := fun n f => μ n (setOfInd f)
  have hF_ind : ∀ n {E : Set Ω} (hE : MeasurableSet E), F n (indOfSet ν hE) = μ n E := by
    intro n E hE
    dsimp only [F]
    have h_diff := setOfInd_indOfSet_ae ν hE
    have h_sdiff1 : ν (setOfInd (indOfSet ν hE) \ E) = 0 :=
      measure_mono_null Set.subset_union_left h_diff
    have h_sdiff2 : ν (E \ setOfInd (indOfSet ν hE)) = 0 :=
      measure_mono_null Set.subset_union_right h_diff
    have h1 : μ n (setOfInd (indOfSet ν hE) \ E) = 0 :=
      h_ac n _ ((measurableSet_setOfInd _).diff hE) h_sdiff1
    have h2 : μ n (E \ setOfInd (indOfSet ν hE)) = 0 :=
      h_ac n _ (hE.diff (measurableSet_setOfInd _)) h_sdiff2
    have h_eq1 : setOfInd (indOfSet ν hE) =
        (setOfInd (indOfSet ν hE) ∩ E) ∪ (setOfInd (indOfSet ν hE) \ E) :=
      (Set.inter_union_sdiff _ _).symm
    have h_eq2 : E = (setOfInd (indOfSet ν hE) ∩ E) ∪ (E \ setOfInd (indOfSet ν hE)) := by
      ext ω; simp [and_comm]; tauto
    have h_lhs : μ n (setOfInd (indOfSet ν hE)) = μ n (setOfInd (indOfSet ν hE) ∩ E) := by
      conv_lhs => rw [h_eq1]
      rw [VectorMeasure.of_union
        (Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right)
        ((measurableSet_setOfInd (indOfSet ν hE)).inter hE)
        ((measurableSet_setOfInd (indOfSet ν hE)).diff hE), h1, add_zero]
    have h_rhs : μ n E = μ n (setOfInd (indOfSet ν hE) ∩ E) := by
      conv_lhs => rw [h_eq2]
      rw [VectorMeasure.of_union
        (Disjoint.mono_left Set.inter_subset_left disjoint_sdiff_self_right)
        ((measurableSet_setOfInd (indOfSet ν hE)).inter hE)
        (hE.diff (measurableSet_setOfInd (indOfSet ν hE))), h2, add_zero]
    rw [h_lhs, h_rhs]
  have hF_cont : ∀ n, Continuous (F n) := by
    intro n
    rw [Metric.continuous_iff]
    intro f η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := finite_ac_eps_delta (signedMeasure_ac_totalVariation (h_ac n))
      (by linarith : 0 < η / 2)
    let δ_real : ℝ := if δ = ⊤ then 1 else δ.toReal
    have hδ_real_pos : 0 < δ_real := by
      by_cases htop : δ = ⊤
      · simp [δ_real, htop]
      · simp [δ_real, htop, ENNReal.toReal_pos hδ_pos.ne' htop]
    refine ⟨δ_real, hδ_real_pos, fun g hfg => ?_⟩
    rw [dist_ind_eq] at hfg
    have hν_lt : ν (setOfInd g ∆ setOfInd f) < δ := by
      by_cases htop : δ = ⊤
      · rw [htop]
        exact measure_lt_top ν _
      · rw [← ENNReal.ofReal_toReal (measure_ne_top ν _),
          ← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hδ_pos.ne' htop) |>.mpr
          (by simpa [δ_real, htop] using hfg)
    have h_eq1 : setOfInd g = (setOfInd g ∩ setOfInd f) ∪ (setOfInd g \ setOfInd f) :=
      (Set.inter_union_sdiff _ _).symm
    have h_eq2 : setOfInd f = (setOfInd g ∩ setOfInd f) ∪ (setOfInd f \ setOfInd g) := by
      ext ω; simp [and_comm]; tauto
    have h_sub : F n g - F n f =
        μ n (setOfInd g \ setOfInd f) - μ n (setOfInd f \ setOfInd g) := by
      dsimp only [F]
      have h_g : μ n (setOfInd g) =
          μ n (setOfInd g ∩ setOfInd f) + μ n (setOfInd g \ setOfInd f) := by
        conv_lhs => rw [h_eq1]
        exact VectorMeasure.of_union
          (Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right)
          ((measurableSet_setOfInd g).inter (measurableSet_setOfInd f))
          ((measurableSet_setOfInd g).diff (measurableSet_setOfInd f))
      have h_f : μ n (setOfInd f) =
          μ n (setOfInd g ∩ setOfInd f) + μ n (setOfInd f \ setOfInd g) := by
        conv_lhs => rw [h_eq2]
        exact VectorMeasure.of_union
          (Disjoint.mono_left Set.inter_subset_left disjoint_sdiff_self_right)
          ((measurableSet_setOfInd g).inter (measurableSet_setOfInd f))
          ((measurableSet_setOfInd f).diff (measurableSet_setOfInd g))
      rw [h_g, h_f]
      ring
    rw [Real.dist_eq, h_sub]
    have h_tv := hδ (setOfInd g ∆ setOfInd f)
      ((measurableSet_setOfInd g).symmDiff (measurableSet_setOfInd f)) hν_lt
    have h_le1 : |μ n (setOfInd g \ setOfInd f)| ≤
        ((μ n).totalVariation (setOfInd g ∆ setOfInd f)).toReal := by
      refine (signedMeasure_abs_le_totalVariation (μ n)
        ((measurableSet_setOfInd g).diff (measurableSet_setOfInd f))).trans ?_
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.subset_union_left)
    have h_le2 : |μ n (setOfInd f \ setOfInd g)| ≤
        ((μ n).totalVariation (setOfInd g ∆ setOfInd f)).toReal := by
      refine (signedMeasure_abs_le_totalVariation (μ n)
        ((measurableSet_setOfInd f).diff (measurableSet_setOfInd g))).trans ?_
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.subset_union_right)
    calc |μ n (setOfInd g \ setOfInd f) - μ n (setOfInd f \ setOfInd g)|
        ≤ |μ n (setOfInd g \ setOfInd f)| + |μ n (setOfInd f \ setOfInd g)| := abs_sub _ _
      _ < η / 2 + η / 2 := add_lt_add (h_le1.trans_lt h_tv) (h_le2.trans_lt h_tv)
      _ = η := add_halves η
  let C : ℕ → Set (IndicatorSet ν) := fun N =>
    {f | ∀ m n, N ≤ m → N ≤ n → |F m f - F n f| ≤ ε / 3}
  have hC_closed : ∀ N, IsClosed (C N) := fun N => by
    have h_eq : C N = ⋂ (m ≥ N) (n ≥ N), {f : IndicatorSet ν | |F m f - F n f| ≤ ε / 3} := by
      ext f
      simp only [Set.mem_iInter, C, Set.mem_ofPred_eq]
      constructor <;> intro h m hm n hn <;> exact h m n hm hn
    rw [h_eq]
    refine isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_iInter fun n => isClosed_iInter fun _ => ?_
    exact isClosed_Iic.preimage ((hF_cont m).sub (hF_cont n)).abs
  have hC_cover : (⋃ N : ℕ, C N) = Set.univ := by
    ext f
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, C, Set.mem_ofPred_eq]
    obtain ⟨l, hl⟩ := h_conv (setOfInd f) (measurableSet_setOfInd f)
    have h_cauchy := hl.cauchySeq
    rw [Metric.cauchySeq_iff] at h_cauchy
    obtain ⟨N, hN⟩ := h_cauchy (ε / 3) (by positivity)
    refine ⟨N, fun m n hm hn => ?_⟩
    exact (hN m hm n hn).le
  have h_baire : ∃ N : ℕ, (interior (C N)).Nonempty := by
    by_contra h_empty
    push Not at h_empty
    have h_dense := dense_iUnion_interior_of_closed hC_closed hC_cover
    simp_rw [h_empty, Set.iUnion_empty] at h_dense
    exact Set.not_nonempty_empty (h_dense.nonempty : (∅ : Set (IndicatorSet ν)).Nonempty)
  obtain ⟨N, f₀, hf₀⟩ := h_baire
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hf₀
  obtain ⟨r, hr_pos, hr_sub⟩ := hf₀
  have h_fin_ac : ∀ k ≤ N, ∃ δ_k : ℝ≥0∞, 0 < δ_k ∧
      ∀ E : Set Ω, MeasurableSet E → ν E < δ_k → |μ k E| < ε / 3 :=
    fun k _ => signedMeasure_eps_delta (h_ac k) (by positivity)
  choose δ_fin hδ_fin_pos hδ_fin using h_fin_ac
  let δ₀ : ℝ≥0∞ := (Finset.range (N + 1)).inf (fun k => if hk : k ≤ N then δ_fin k hk else ⊤)
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_inf_iff]
    · intro k hk
      rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      by_cases hk' : k ≤ N
      · simp only [hk', ↓reduceDIte]
        exact hδ_fin_pos k hk'
      · simp only [hk', ↓reduceDIte]
        exact ENNReal.zero_lt_top
    · exact ENNReal.zero_lt_top
  let δ : ℝ≥0∞ := min δ₀ (ENNReal.ofReal r)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (ENNReal.ofReal_pos.mpr hr_pos)
  refine ⟨δ, hδ_pos, fun E hE hνE n => ?_⟩
  by_cases hn : n ≤ N
  · have hν_lt : ν E < δ_fin n hn := by
      refine hνE.trans_le ((min_le_left _ _).trans ?_)
      have hn' : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
      have h_le := Finset.inf_le (f := fun k => if hk : k ≤ N then δ_fin k hk else ⊤) hn'
      simpa [hn] using h_le
    exact (hδ_fin n hn E hE hν_lt).le.trans (by linarith)
  · have hn_ge : N ≤ n := by omega
    let E₀ := setOfInd f₀
    have hE₀ := measurableSet_setOfInd f₀
    let f₁ := indOfSet ν (MeasurableSet.union hE₀ hE)
    let f₂ := indOfSet ν (MeasurableSet.diff hE₀ hE)
    have hf₁_dist : dist f₁ f₀ < r := by
      rw [← indOfSet_setOfInd ν f₀, dist_indOfSet_eq ν (MeasurableSet.union hE₀ hE) hE₀]
      have h_symm : (E₀ ∪ E) ∆ E₀ ⊆ E := by
        intro ω hω
        rcases hω with ⟨h1 | h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd h1 h2
        · exact h1
        · exact absurd (Or.inl h1) h2
      have h_nu : ν ((E₀ ∪ E) ∆ E₀) < ENNReal.ofReal r :=
        (measure_mono h_symm).trans_lt (hνE.trans_le (min_le_right _ _))
      exact ENNReal.toReal_lt_of_lt_ofReal h_nu
    have hf₂_dist : dist f₂ f₀ < r := by
      rw [← indOfSet_setOfInd ν f₀, dist_indOfSet_eq ν (MeasurableSet.diff hE₀ hE) hE₀]
      have h_symm : (E₀ \ E) ∆ E₀ ⊆ E := by
        intro ω hω
        rcases hω with ⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩
        · exact absurd h1 h2
        · by_contra hE_not
          exact h2 ⟨h1, hE_not⟩
      have h_nu : ν ((E₀ \ E) ∆ E₀) < ENNReal.ofReal r :=
        (measure_mono h_symm).trans_lt (hνE.trans_le (min_le_right _ _))
      exact ENNReal.toReal_lt_of_lt_ofReal h_nu
    have hf₁_mem : f₁ ∈ C N := hr_sub hf₁_dist
    have hf₂_mem : f₂ ∈ C N := hr_sub hf₂_dist
    have h_split : ∀ k, μ k E = F k f₁ - F k f₂ := fun k => by
      rw [hF_ind k (MeasurableSet.union hE₀ hE), hF_ind k (MeasurableSet.diff hE₀ hE)]
      have h_eq : E₀ ∪ E = (E₀ \ E) ∪ E := by
        ext ω; by_cases h : ω ∈ E <;> simp [h]
      have h_disj : Disjoint (E₀ \ E) E := disjoint_sdiff_self_left
      rw [h_eq, VectorMeasure.of_union h_disj (MeasurableSet.diff hE₀ hE) hE]
      ring
    have h1 : |F n f₁ - F N f₁| ≤ ε / 3 := hf₁_mem n N hn_ge le_rfl
    have h2 : |F N f₂ - F n f₂| ≤ ε / 3 := hf₂_mem N n le_rfl hn_ge
    have hN_lt : |μ N E| < ε / 3 := by
      have hν_lt : ν E < δ_fin N le_rfl := by
        refine hνE.trans_le ((min_le_left _ _).trans ?_)
        have hN' : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
        have h_le := Finset.inf_le (f := fun k => if hk : k ≤ N then δ_fin k hk else ⊤) hN'
        simpa using h_le
      exact hδ_fin N le_rfl E hE hν_lt
    rw [h_split n]
    have h_tri : F n f₁ - F n f₂ =
        (F n f₁ - F N f₁) + (μ N E) + (F N f₂ - F n f₂) := by
      rw [h_split N]; ring
    rw [h_tri]
    calc |(F n f₁ - F N f₁) + μ N E + (F N f₂ - F n f₂)|
        ≤ |F n f₁ - F N f₁| + |μ N E| + |F N f₂ - F n f₂| := by
          linarith [abs_add_le ((F n f₁ - F N f₁) + μ N E) (F N f₂ - F n f₂),
            abs_add_le (F n f₁ - F N f₁) (μ N E)]
      _ ≤ ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

/-- **Vitali-Hahn-Saks theorem (setwise limit is a countably additive signed measure)**:
under the hypotheses of `vitali_hahn_saks_uniform_ac`, there exists a `SignedMeasure Ω`
`μ_lim` such that `μ n E → μ_lim E` for every measurable set `E` and `μ_lim ≪ ν`. -/
theorem vitali_hahn_saks_limit {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (μ : ℕ → SignedMeasure Ω)
    (h_ac : ∀ n : ℕ, ∀ E : Set Ω, MeasurableSet E → ν E = 0 → μ n E = 0)
    (h_conv : ∀ E : Set Ω, MeasurableSet E → ∃ l : ℝ, Tendsto (fun n => μ n E) atTop (𝓝 l)) :
    ∃ μ_lim : SignedMeasure Ω,
      (∀ E : Set Ω, MeasurableSet E → Tendsto (fun n => μ n E) atTop (𝓝 (μ_lim E))) ∧
      (∀ E : Set Ω, MeasurableSet E → ν E = 0 → μ_lim E = 0) := by
  classical
  let L : Set Ω → ℝ := fun E =>
    if hE : MeasurableSet E then (h_conv E hE).choose else 0
  have hL_tend : ∀ E (hE : MeasurableSet E), Tendsto (fun n => μ n E) atTop (𝓝 (L E)) := by
    intro E hE
    simp only [L, hE, ↓reduceDIte]
    exact (h_conv E hE).choose_spec
  have hL_empty : L ∅ = 0 := by
    have h1 := hL_tend ∅ MeasurableSet.empty
    have h2 : (fun n => μ n ∅) = fun _ => 0 := by ext n; simp
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hL_add : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      L (A ∪ B) = L A + L B := by
    intro A B hA hB hAB
    have h1 := hL_tend (A ∪ B) (hA.union hB)
    have h2 := (hL_tend A hA).add (hL_tend B hB)
    have h_eq : (fun n => μ n (A ∪ B)) = fun n => μ n A + μ n B := by
      ext n; exact VectorMeasure.of_union hAB hA hB
    rw [h_eq] at h1
    exact tendsto_nhds_unique h1 h2
  have hL_fin_sum : ∀ (s : ℕ → Set Ω), (∀ i, MeasurableSet (s i)) →
      Pairwise (fun i j => Disjoint (s i) (s j)) →
      ∀ F : Finset ℕ, L (⋃ i ∈ F, s i) = ∑ i ∈ F, L (s i) := by
    intro s hs hdisj F
    induction F using Finset.induction_on with
    | empty => simp [hL_empty]
    | @insert a F ha ih =>
      rw [Finset.sum_insert ha]
      have h_eq : (⋃ i ∈ insert a F, s i) = s a ∪ (⋃ i ∈ F, s i) := by
        ext ω; simp [Finset.mem_insert]
      have h_mF : MeasurableSet (⋃ i ∈ F, s i) :=
        MeasurableSet.biUnion (Finset.countable_toSet F) fun i _ => hs i
      have h_d : Disjoint (s a) (⋃ i ∈ F, s i) := by
        rw [Set.disjoint_iUnion₂_right]
        intro i hi
        exact hdisj (fun h => ha (h ▸ hi))
      rw [h_eq, hL_add _ _ (hs a) h_mF h_d, ih]
  have hL_unif : ∀ ε > 0, ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ E, MeasurableSet E → ν E < δ → |L E| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := vitali_hahn_saks_uniform_ac ν μ h_ac h_conv ε hε
    refine ⟨δ, hδ_pos, fun E hE hνE => ?_⟩
    exact le_of_tendsto (hL_tend E hE).abs (Eventually.of_forall (hδ E hE hνE))
  have hL_ac : ∀ E, MeasurableSet E → ν E = 0 → L E = 0 := by
    intro E hE hνE
    by_contra h_ne
    have h_pos : 0 < |L E| / 2 := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := hL_unif (|L E| / 2) h_pos
    have h_le' : |L E| ≤ |L E| / 2 := hδ E hE (hνE ▸ hδ_pos)
    linarith [abs_nonneg (L E)]
  have hL_iUnion : ∀ (s : ℕ → Set Ω), (∀ i, MeasurableSet (s i)) →
      Pairwise (fun i j => Disjoint (s i) (s j)) →
      HasSum (fun i => L (s i)) (L (⋃ i, s i)) := by
    intro s hs hdisj
    rw [HasSum]
    change Tendsto (fun F : Finset ℕ => ∑ i ∈ F, L (s i)) atTop (𝓝 (L (⋃ i, s i)))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hL_unif (ε / 2) (by positivity)
    let T : ℕ → Set Ω := fun m => ⋃ k ≥ m, s k
    have hT_meas : ∀ m, MeasurableSet (T m) := fun m =>
      MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hs k
    have hT_inter : (⋂ m, T m) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_iUnion, T, Set.mem_empty_iff_false, iff_false, not_forall,
        not_exists]
      by_cases h_ex : ∃ k, ω ∈ s k
      · obtain ⟨k, hk⟩ := h_ex
        refine ⟨k + 1, fun j hj hωj => ?_⟩
        exact (hdisj (by omega : j ≠ k)).le_bot ⟨hωj, hk⟩
      · push Not at h_ex
        exact ⟨0, fun j _ => h_ex j⟩
    have h_anti : Antitone T := fun m n hmn => Set.iUnion₂_mono' fun k hk => ⟨k, hmn.trans hk, le_rfl⟩
    have h_tend_nu : Tendsto (fun m => ν (T m)) atTop (𝓝 (ν ∅)) := by
      rw [← hT_inter]
      exact tendsto_measure_iInter_atTop (fun m => (hT_meas m).nullMeasurableSet) h_anti
        ⟨0, measure_ne_top ν _⟩
    rw [measure_empty] at h_tend_nu
    obtain ⟨K, hK⟩ := eventually_atTop.mp (h_tend_nu (Iio_mem_nhds hδ_pos))
    refine ⟨Finset.range K, fun F hF => ?_⟩
    let R_F : Set Ω := ⋃ i ∈ (Set.univ \ (F : Set ℕ)), s i
    have hR_meas : MeasurableSet R_F :=
      MeasurableSet.biUnion (Set.to_countable _) fun i _ => hs i
    have h_sub_TK : R_F ⊆ T K := by
      intro ω hω
      simp only [R_F, Set.mem_iUnion, Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and] at hω
      obtain ⟨i, hiF, hωi⟩ := hω
      have hiK : K ≤ i := by
        by_contra h_lt
        rw [not_le] at h_lt
        exact hiF (hF (Finset.mem_range.mpr h_lt))
      exact Set.mem_iUnion₂.mpr ⟨i, hiK, hωi⟩
    have h_nu_RF : ν R_F < δ := (measure_mono h_sub_TK).trans_lt (hK K le_rfl)
    have h_union_eq : (⋃ i, s i) = (⋃ i ∈ F, s i) ∪ R_F := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_union, R_F, Set.mem_sdiff, Set.mem_univ, Finset.mem_coe,
        true_and]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hiF : i ∈ F
        · exact Or.inl ⟨i, hiF, hi⟩
        · exact Or.inr ⟨i, hiF, hi⟩
      · rintro (⟨i, _, hi⟩ | ⟨i, _, hi⟩) <;> exact ⟨i, hi⟩
    have h_mF : MeasurableSet (⋃ i ∈ F, s i) :=
      MeasurableSet.biUnion (Finset.countable_toSet F) fun i _ => hs i
    have h_dF : Disjoint (⋃ i ∈ F, s i) R_F := by
      rw [Set.disjoint_iUnion₂_left]
      intro i hi
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hdisj (fun h => hj.2 (h ▸ hi))
    rw [Real.dist_eq, h_union_eq, hL_add _ _ h_mF hR_meas h_dF, hL_fin_sum s hs hdisj F]
    have h_eq_diff : (∑ i ∈ F, L (s i)) - (∑ i ∈ F, L (s i) + L R_F) = -L R_F := by ring
    rw [h_eq_diff, abs_neg]
    exact (hδ R_F hR_meas h_nu_RF).trans_lt (by linarith)
  let μ_lim : SignedMeasure Ω :=
    { measureOf' := L
      empty' := hL_empty
      not_measurable' := fun E hE => by simp [L, hE]
      m_iUnion' := fun s hs hdisj => hL_iUnion s hs hdisj }
  exact ⟨μ_lim, hL_tend, hL_ac⟩

end VitaliHahnSaks
