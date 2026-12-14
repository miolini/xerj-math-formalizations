module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable

import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.Tactic.Linarith

/-!
# Dunford-Pettis theorem

This file formalizes the Dunford-Pettis theorem (`Q1530275` in the Xerj Math observatory):
for a finite measure space `(X, μ)` and a subset `K ⊆ L¹(μ)` (`Lp ℝ 1 μ`), `K` is uniformly
integrable (bounded in `L¹` and uniformly absolutely continuous) if and only if `K` is
relatively weakly compact in `L¹(μ)`.

## Main definitions and results

* `DunfordPettis.IsRelativelyWeaklyCompact`: `IsCompact (closure (toWeakSpace ℝ E '' K))`.
* `DunfordPettis.IsUniformlyIntegrable`: `UniformIntegrable (fun f : K => (f.1 : X → ℝ)) 1 μ`.
* `DunfordPettis.uniformIntegrable_of_isRelativelyWeaklyCompact`: relatively weakly compact
  subsets of `L¹(μ)` are uniformly integrable.
* `DunfordPettis.isRelativelyWeaklyCompact_of_uniformIntegrable`: uniformly integrable subsets
  of `L¹(μ)` are relatively weakly compact.
* `DunfordPettis.dunford_pettis`: `IsUniformlyIntegrable μ K ↔ IsRelativelyWeaklyCompact K`.
-/

public section

open Filter MeasureTheory Set Topology ENNReal

namespace DunfordPettis

/-- A subset `K` of a real normed space `E` is relatively weakly compact if the closure of
its image in `WeakSpace ℝ E` is compact. -/
def IsRelativelyWeaklyCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) : Prop :=
  IsCompact (closure ((toWeakSpace ℝ E) '' K))

/-- A subset `K ⊆ L¹(μ)` is uniformly integrable if the family `(f.1 : X → ℝ)` for `f ∈ K`
satisfies `MeasureTheory.UniformIntegrable · 1 μ` (equi-integrable and `L¹`-bounded). -/
def IsUniformlyIntegrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : Set (Lp ℝ 1 μ)) : Prop :=
  UniformIntegrable (fun f : K => (f.1 : X → ℝ)) 1 μ

section Helpers

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private lemma lp_norm_eq_integral_norm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : Lp ℝ 1 μ) : ‖f‖ = ∫ x, ‖(f : X → ℝ) x‖ ∂μ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    ← ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn f),
    ENNReal.toReal_ofReal (integral_nonneg (fun x => norm_nonneg ((f : X → ℝ) x)))]

/-- The continuous linear functional `f ↦ ∫ x in s, f x ∂μ` on `Lp ℝ 1 μ` for a
measurable set `s`. -/
private noncomputable def dualIndicator {s : Set X} (_hs : MeasurableSet s) :
    StrongDual ℝ (Lp ℝ 1 μ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x in s, (f : X → ℝ) x ∂μ
      map_add' := fun f g => by
        have hf : IntegrableOn (f : X → ℝ) s μ := (L1.integrable_coeFn f).integrableOn
        have hg : IntegrableOn (g : X → ℝ) s μ := (L1.integrable_coeFn g).integrableOn
        calc ∫ x in s, ((f + g : Lp ℝ 1 μ) : X → ℝ) x ∂μ
            = ∫ x in s, ((f : X → ℝ) x + (g : X → ℝ) x) ∂μ :=
              integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))
          _ = (∫ x in s, (f : X → ℝ) x ∂μ) + ∫ x in s, (g : X → ℝ) x ∂μ :=
              integral_add hf hg
      map_smul' := fun c f => by
        calc ∫ x in s, ((c • f : Lp ℝ 1 μ) : X → ℝ) x ∂μ
            = ∫ x in s, c * (f : X → ℝ) x ∂μ :=
              integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))
          _ = c * ∫ x in s, (f : X → ℝ) x ∂μ := integral_const_mul c _ }
    1
    (fun f => by
      rw [one_mul]
      calc ‖∫ x in s, (f : X → ℝ) x ∂μ‖
          ≤ ∫ x in s, ‖(f : X → ℝ) x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖(f : X → ℝ) x‖ ∂μ :=
            setIntegral_le_integral (L1.integrable_coeFn f).norm (ae_of_all _ fun _ => norm_nonneg _)
        _ = ‖f‖ := (lp_norm_eq_integral_norm μ f).symm)

omit [IsFiniteMeasure μ] in
private lemma dualIndicator_apply {s : Set X} (hs : MeasurableSet s) (f : Lp ℝ 1 μ) :
    dualIndicator μ hs f = ∫ x in s, (f : X → ℝ) x ∂μ := rfl

omit [IsFiniteMeasure μ] in
private lemma dualIndicator_norm_le {s : Set X} (hs : MeasurableSet s) :
    ‖dualIndicator μ hs‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- For a finite measure `μ` and a measurable set `s`, `indicatorConstLp 1 hs (measure_ne_top μ s) 1`
has `L¹` norm `(μ s).toReal`. -/
private noncomputable def lpInd {s : Set X} (hs : MeasurableSet s) : Lp ℝ 1 μ :=
  indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ)

private lemma lpInd_norm_eq {s : Set X} (hs : MeasurableSet s) :
    ‖lpInd μ hs‖ = (μ s).toReal := by
  rw [lpInd, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp [Measure.real]

private lemma dualIndicator_lpInd {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dualIndicator μ hs (lpInd μ ht) = (μ (t ∩ s)).toReal := by
  rw [dualIndicator_apply, lpInd]
  have hae : (indicatorConstLp 1 ht (measure_ne_top μ t) (1 : ℝ) : X → ℝ) =ᵐ[μ]
      t.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  rw [integral_congr_ae (ae_restrict_of_ae hae), setIntegral_indicator ht,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real, inter_comm]

/-- Representation of any `φ : StrongDual ℝ (Lp ℝ 1 μ)` by an `L^∞` function `h`
(i.e. `Measurable h`, `∀ᵐ x ∂μ, |h x| ≤ ‖φ‖`, and `φ f = ∫ x, h x * f x ∂μ`). -/
private lemma dual_representation (φ : StrongDual ℝ (Lp ℝ 1 μ)) :
    ∃ h : X → ℝ, Measurable h ∧ (∀ᵐ x ∂μ, |h x| ≤ ‖φ‖) ∧
      ∀ f : Lp ℝ 1 μ, φ f = ∫ x, h x * (f : X → ℝ) x ∂μ := by
  classical
  let ν_fun : Set X → ℝ := fun s => if hs : MeasurableSet s then φ (lpInd μ hs) else 0
  have hν_empty : ν_fun ∅ = 0 := by
    simp only [ν_fun, MeasurableSet.empty, ↓reduceDIte]
    have h0 : lpInd μ MeasurableSet.empty = 0 := by
      rw [← norm_eq_zero, lpInd_norm_eq, measure_empty, ENNReal.toReal_zero]
    rw [h0, map_zero]
  have hν_add : ∀ (f : ℕ → Set X), (∀ i, MeasurableSet (f i)) →
      Pairwise (fun i j => Disjoint (f i) (f j)) →
      HasSum (fun i => ν_fun (f i)) (ν_fun (⋃ i, f i)) := by
    intro f hf hdisj
    have hU : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
    simp only [ν_fun, hf, hU, ↓reduceDIte]
    have h_tendsto : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, lpInd μ (hf i))
        atTop (𝓝 (lpInd μ hU)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h_tail : Tendsto (fun N : ℕ => (μ (⋃ i ≥ N, f i)).toReal) atTop (𝓝 0) := by
        have h_dec : Tendsto (fun N : ℕ => μ (⋃ i ≥ N, f i)) atTop (𝓝 0) := by
          have h_inter : (⋂ N : ℕ, ⋃ i ≥ N, f i) = ∅ := by
            ext x; simp only [mem_iInter, mem_iUnion, mem_empty_iff_false, iff_false, not_forall,
              not_exists]
            by_cases hx : ∃ i, x ∈ f i
            · rcases hx with ⟨i, hxi⟩
              refine ⟨i + 1, fun j hj hxj => ?_⟩
              have hne : i ≠ j := by omega
              exact (hdisj hne).le_bot ⟨hxi, hxj⟩
            · push Not at hx
              exact ⟨0, fun j _ => hx j⟩
          have h_meas_iInter : μ (⋂ N, ⋃ i ≥ N, f i) = 0 := by rw [h_inter, measure_empty]
          rw [← h_meas_iInter]
          refine tendsto_measure_iInter_atTop (fun N => (MeasurableSet.iUnion fun i =>
            MeasurableSet.iUnion fun _ => hf i).nullMeasurableSet) ?_ ⟨0, measure_ne_top μ _⟩
          intro i j hij
          exact iUnion₂_subset fun k hk => subset_iUnion₂_of_subset k (le_trans hij hk) (Subset.rfl)
        exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_dec
      rcases (Metric.tendsto_atTop.1 h_tail) ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have h_diff : lpInd μ hU - ∑ i ∈ Finset.range n, lpInd μ (hf i) =
          lpInd μ (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun (_ : n ≤ i) => hf i) := by
        ext1
        have h1 : (lpInd μ hU : X → ℝ) =ᵐ[μ] (⋃ i, f i).indicator (fun _ => (1 : ℝ)) :=
          indicatorConstLp_coeFn
        have h2 : ((∑ i ∈ Finset.range n, lpInd μ (hf i) : Lp ℝ 1 μ) : X → ℝ) =ᵐ[μ]
            fun x => ∑ i ∈ Finset.range n, (f i).indicator (fun _ => (1 : ℝ)) x := by
          clear hN h_tail hn
          induction n with
          | zero =>
            filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
            simpa using hx
          | succ n ih =>
            have h_add : (∑ i ∈ Finset.range (n + 1), lpInd μ (hf i)) =
                (∑ i ∈ Finset.range n, lpInd μ (hf i)) + lpInd μ (hf n) :=
              Finset.sum_range_succ _ _
            have h_ind : (lpInd μ (hf n) : X → ℝ) =ᵐ[μ] (f n).indicator (fun _ => (1 : ℝ)) :=
              indicatorConstLp_coeFn
            rw [h_add]
            filter_upwards [Lp.coeFn_add (∑ i ∈ Finset.range n, lpInd μ (hf i)) (lpInd μ (hf n)),
              ih, h_ind] with x hx1 hx2 hx3
            rw [hx1, Pi.add_apply, hx2, hx3, Finset.sum_range_succ]
        have h3 : (lpInd μ (MeasurableSet.iUnion fun i =>
            MeasurableSet.iUnion fun (_ : n ≤ i) => hf i) : X → ℝ) =ᵐ[μ]
            (⋃ i ≥ n, f i).indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
        filter_upwards [Lp.coeFn_sub (lpInd μ hU) (∑ i ∈ Finset.range n, lpInd μ (hf i)),
          h1, h2, h3] with x hsub hx1 hx2 hx3
        rw [hsub, Pi.sub_apply, hx1, hx2, hx3]
        by_cases hx : ∃ i, x ∈ f i
        · rcases hx with ⟨i, hxi⟩
          have h_uniq : ∀ j, x ∈ f j → j = i := fun j hxj =>
            by_contra fun hji => (hdisj hji).le_bot ⟨hxj, hxi⟩
          have h_lhs1 : (⋃ k, f k).indicator (fun _ => (1 : ℝ)) x = 1 :=
            indicator_of_mem (mem_iUnion.2 ⟨i, hxi⟩) _
          have h_sum : (∑ k ∈ Finset.range n, (f k).indicator (fun _ => (1 : ℝ)) x) =
              if i < n then 1 else 0 := by
            by_cases hin : i < n
            · simp only [hin, ↓reduceIte]
              rw [Finset.sum_eq_single i]
              · exact indicator_of_mem hxi _
              · intro j _ hji
                exact indicator_of_notMem (fun hxj => hji (h_uniq j hxj)) _
              · intro hi; exact absurd (Finset.mem_range.2 hin) hi
            · simp only [hin, ↓reduceIte]
              rw [Finset.sum_eq_zero]
              intro j hj
              exact indicator_of_notMem (fun hxj => hin (by
                rw [h_uniq j hxj] at hj; exact Finset.mem_range.1 hj)) _
          rw [h_lhs1, h_sum]
          by_cases hin : i < n
          · simp only [hin, ↓reduceIte, sub_self]
            refine (indicator_of_notMem ?_ _).symm
            simp only [mem_iUnion, exists_prop, not_exists, not_and]
            intro j hj hxj
            rw [h_uniq j hxj] at hj; omega
          · simp only [hin, ↓reduceIte, sub_zero]
            refine (indicator_of_mem ?_ (fun _ => (1 : ℝ))).symm
            exact mem_iUnion₂.2 ⟨i, le_of_not_gt hin, hxi⟩
        · push Not at hx
          have h0_1 : (⋃ k, f k).indicator (fun _ => (1 : ℝ)) x = 0 :=
            indicator_of_notMem (by simpa using hx) _
          have h0_2 : (∑ k ∈ Finset.range n, (f k).indicator (fun _ => (1 : ℝ)) x) = 0 :=
            Finset.sum_eq_zero fun k _ => indicator_of_notMem (hx k) _
          have h0_3 : (⋃ i ≥ n, f i).indicator (fun _ => (1 : ℝ)) x = 0 :=
            indicator_of_notMem (by simp only [mem_iUnion, exists_prop, not_exists, not_and]; exact fun i _ => hx i) _
          rw [h0_1, h0_2, h0_3, sub_zero]
      rw [dist_comm, dist_eq_norm, h_diff, lpInd_norm_eq]
      simpa [Real.dist_eq] using hN n hn
    have h_phi : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, φ (lpInd μ (hf i)))
        atTop (𝓝 (φ (lpInd μ hU))) := by
      have h_eq_fn : (fun N : ℕ => ∑ i ∈ Finset.range N, φ (lpInd μ (hf i))) =
          fun N : ℕ => φ (∑ i ∈ Finset.range N, lpInd μ (hf i)) := by
        ext N; exact (map_sum φ _ _).symm
      rw [h_eq_fn]
      exact φ.continuous.continuousAt.tendsto.comp h_tendsto
    have h_summable : Summable (fun i => φ (lpInd μ (hf i))) := by
      refine Summable.of_norm_bounded (g := fun i => ‖φ‖ * (μ (f i)).toReal) ?_ (fun i => ?_)
      · have h_meas_sum : Summable (fun i => (μ (f i)).toReal) := by
          refine summable_of_sum_range_le (fun _ => ENNReal.toReal_nonneg)
            (c := (μ (⋃ i, f i)).toReal) fun n => ?_
          rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top μ (f i))]
          refine ENNReal.toReal_mono (measure_ne_top μ _) ?_
          rw [← measure_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun i _ => hf i)]
          exact measure_mono (iUnion₂_subset fun i _ => subset_iUnion f i)
        exact h_meas_sum.mul_left ‖φ‖
      · calc ‖φ (lpInd μ (hf i))‖ ≤ ‖φ‖ * ‖lpInd μ (hf i)‖ := φ.le_opNorm _
          _ = ‖φ‖ * (μ (f i)).toReal := by rw [lpInd_norm_eq]
    exact h_summable.hasSum_iff_tendsto_nat.2 h_phi
  let ν : SignedMeasure X :=
    { measureOf' := ν_fun
      empty' := hν_empty
      not_measurable' := fun _ hs => by simp [ν_fun, hs]
      m_iUnion' := hν_add }
  have hν_ac : ν ≪ᵥ μ.toENNRealVectorMeasure := by
    intro s hμs
    by_cases hs : MeasurableSet s
    · have hμs0 : μ s = 0 := by simpa [hs] using hμs
      have h0 : lpInd μ hs = 0 := by
        rw [← norm_eq_zero, lpInd_norm_eq, hμs0, ENNReal.toReal_zero]
      simp [ν, ν_fun, hs, h0]
    · simp [ν, ν_fun, hs]
  let h : X → ℝ := ν.rnDeriv μ
  have hm_h : Measurable h := ν.measurable_rnDeriv μ
  have hint_h : Integrable h μ := ν.integrable_rnDeriv μ
  have h_eq_ν : μ.withDensityᵥ h = ν := ν.withDensityᵥ_rnDeriv_eq μ hν_ac
  have h_eval_ind : ∀ {s : Set X} (hs : MeasurableSet s),
      ∫ x in s, h x ∂μ = φ (lpInd μ hs) := by
    intro s hs
    have h1 : (μ.withDensityᵥ h) s = ν s := by rw [h_eq_ν]
    rw [withDensityᵥ_apply hint_h hs] at h1
    exact h1.trans (by dsimp [ν, ν_fun]; simp [hs])
  have h_bound_pos : μ { x | ‖φ‖ < h x } = 0 := by
    by_contra hne
    let s : Set X := { x | ‖φ‖ < h x }
    have hs : MeasurableSet s := measurableSet_lt measurable_const hm_h
    have hpos : 0 < ∫ x in s, (h x - ‖φ‖) ∂μ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have h_eq : Function.support (fun x => h x - ‖φ‖) ∩ s = s := by
          ext x; simp [s]; intro hx; linarith
        rw [h_eq]
        exact pos_iff_ne_zero.2 hne
      · refine ae_restrict_of_forall_mem hs fun x hx => sub_nonneg.2 (le_of_lt hx)
      · exact (hint_h.sub (integrable_const _)).integrableOn
    have hle : ∫ x in s, h x ∂μ ≤ ‖φ‖ * (μ s).toReal := by
      rw [h_eval_ind hs]
      calc φ (lpInd μ hs) ≤ ‖φ (lpInd μ hs)‖ := le_abs_self _
        _ ≤ ‖φ‖ * ‖lpInd μ hs‖ := φ.le_opNorm _
        _ = ‖φ‖ * (μ s).toReal := by rw [lpInd_norm_eq]
    have hsub : ∫ x in s, (h x - ‖φ‖) ∂μ = (∫ x in s, h x ∂μ) - ‖φ‖ * (μ s).toReal := by
      rw [integral_sub hint_h.integrableOn (integrable_const _).integrableOn,
        setIntegral_const, smul_eq_mul, mul_comm]
      rfl
    linarith
  have h_bound_neg : μ { x | h x < -‖φ‖ } = 0 := by
    by_contra hne
    let s : Set X := { x | h x < -‖φ‖ }
    have hs : MeasurableSet s := measurableSet_lt hm_h measurable_const
    have hpos : 0 < ∫ x in s, (-‖φ‖ - h x) ∂μ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have h_eq : Function.support (fun x => -‖φ‖ - h x) ∩ s = s := by
          ext x; simp [s]; intro hx; linarith
        rw [h_eq]
        exact pos_iff_ne_zero.2 hne
      · refine ae_restrict_of_forall_mem hs fun x hx => sub_nonneg.2 (le_of_lt hx)
      · exact ((integrable_const _).sub hint_h).integrableOn
    have hle : -(‖φ‖ * (μ s).toReal) ≤ ∫ x in s, h x ∂μ := by
      rw [h_eval_ind hs]
      have h1 : |φ (lpInd μ hs)| ≤ ‖φ‖ * (μ s).toReal := by
        calc |φ (lpInd μ hs)| = ‖φ (lpInd μ hs)‖ := rfl
          _ ≤ ‖φ‖ * ‖lpInd μ hs‖ := φ.le_opNorm _
          _ = ‖φ‖ * (μ s).toReal := by rw [lpInd_norm_eq]
      exact (abs_le.1 h1).1
    have hsub : ∫ x in s, (-‖φ‖ - h x) ∂μ = -(‖φ‖ * (μ s).toReal) - ∫ x in s, h x ∂μ := by
      rw [integral_sub (integrable_const _).integrableOn hint_h.integrableOn,
        setIntegral_const, smul_eq_mul, mul_comm, neg_mul]
      rfl
    linarith
  have hae_bound : ∀ᵐ x ∂μ, |h x| ≤ ‖φ‖ := by
    have h1 : ∀ᵐ x ∂μ, h x ≤ ‖φ‖ := by
      rw [ae_iff]
      convert h_bound_pos using 2
      ext x; simp
    have h2 : ∀ᵐ x ∂μ, -‖φ‖ ≤ h x := by
      rw [ae_iff]
      convert h_bound_neg using 2
      ext x; simp
    filter_upwards [h1, h2] with x hx1 hx2
    exact abs_le.2 ⟨hx2, hx1⟩
  let ψ : StrongDual ℝ (Lp ℝ 1 μ) :=
    LinearMap.mkContinuous
      { toFun := fun f => ∫ x, h x * (f : X → ℝ) x ∂μ
        map_add' := fun f g => by
          have hf : Integrable (fun x => h x * (f : X → ℝ) x) μ := by
            refine (L1.integrable_coeFn f).norm.const_mul ‖φ‖ |>.mono'
              (hm_h.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
            filter_upwards [hae_bound] with x hx
            simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg _)
          have hg : Integrable (fun x => h x * (g : X → ℝ) x) μ := by
            refine (L1.integrable_coeFn g).norm.const_mul ‖φ‖ |>.mono'
              (hm_h.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) ?_
            filter_upwards [hae_bound] with x hx
            simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg _)
          calc ∫ x, h x * ((f + g : Lp ℝ 1 μ) : X → ℝ) x ∂μ
              = ∫ x, (h x * (f : X → ℝ) x + h x * (g : X → ℝ) x) ∂μ := by
                refine integral_congr_ae ?_
                filter_upwards [Lp.coeFn_add f g] with x hx
                rw [hx, Pi.add_apply, mul_add]
            _ = (∫ x, h x * (f : X → ℝ) x ∂μ) + ∫ x, h x * (g : X → ℝ) x ∂μ := integral_add hf hg
        map_smul' := fun c f => by
          calc ∫ x, h x * ((c • f : Lp ℝ 1 μ) : X → ℝ) x ∂μ
              = ∫ x, c * (h x * (f : X → ℝ) x) ∂μ := by
                refine integral_congr_ae ?_
                filter_upwards [Lp.coeFn_smul c f] with x hx
                rw [hx, Pi.smul_apply, smul_eq_mul]; ring
            _ = c * ∫ x, h x * (f : X → ℝ) x ∂μ := integral_const_mul c _ }
      ‖φ‖
      (fun f => by
        calc ‖∫ x, h x * (f : X → ℝ) x ∂μ‖
            ≤ ∫ x, ‖h x * (f : X → ℝ) x‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ x, ‖φ‖ * ‖(f : X → ℝ) x‖ ∂μ := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                ((L1.integrable_coeFn f).norm.const_mul ‖φ‖) ?_
              filter_upwards [hae_bound] with x hx
              simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg _)
          _ = ‖φ‖ * ‖f‖ := by rw [integral_const_mul, ← lp_norm_eq_integral_norm μ f])
  have h_eq_ind : ∀ {s : Set X} (hs : MeasurableSet s), φ (lpInd μ hs) = ψ (lpInd μ hs) := by
    intro s hs
    rw [← h_eval_ind hs]
    change ∫ x in s, h x ∂μ = ∫ x, h x * (lpInd μ hs : X → ℝ) x ∂μ
    have hae : (lpInd μ hs : X → ℝ) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    rw [← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx, indicator_apply, indicator_apply]
    split_ifs <;> simp
  have h_eq_simple : ∀ g : Lp.simpleFunc ℝ 1 μ, φ (g : Lp ℝ 1 μ) = ψ (g : Lp ℝ 1 μ) := by
    intro g
    refine Lp.simpleFunc.induction (by norm_num) ?_ ?_ g
    · intro c s hs hμs
      have h_ind_eq : ((Lp.simpleFunc.indicatorConst 1 hs hμs.ne c : Lp.simpleFunc ℝ 1 μ) : Lp ℝ 1 μ) =
          c • lpInd μ hs := by
        ext1
        have h_coe : ((Lp.simpleFunc.indicatorConst 1 hs hμs.ne c : Lp.simpleFunc ℝ 1 μ) : Lp ℝ 1 μ) =
            indicatorConstLp 1 hs hμs.ne c := rfl
        rw [h_coe]
        have h1 : (indicatorConstLp 1 hs hμs.ne c : X → ℝ) =ᵐ[μ] s.indicator (fun _ => c) :=
          indicatorConstLp_coeFn
        have h3 : (lpInd μ hs : X → ℝ) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
        filter_upwards [h1, Lp.coeFn_smul c (lpInd μ hs), h3]
          with x hx1 hx2 hx3
        rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]
        by_cases hxs : x ∈ s <;> simp [hxs]
      rw [h_ind_eq, map_smul, map_smul, h_eq_ind hs]
    · intro g₁ g₂ _ _ _ h1 h2
      exact (map_add φ _ _).trans ((congrArg₂ (· + ·) h1 h2).trans (map_add ψ _ _).symm)
  have h_eq_all : φ = ψ := by
    ext f
    have h_fun : (φ : Lp ℝ 1 μ → ℝ) = ψ :=
      (Lp.simpleFunc.denseRange (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).equalizer
        φ.continuous ψ.continuous (funext fun g => h_eq_simple g)
    exact congr_fun h_fun f
  refine ⟨h, hm_h, hae_bound, fun f => ?_⟩
  rw [h_eq_all]; rfl

end Helpers

/-- Forward direction of the Dunford-Pettis theorem: every relatively weakly compact subset
of `L¹(μ)` is uniformly integrable. -/
theorem uniformIntegrable_of_isRelativelyWeaklyCompact {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {K : Set (Lp ℝ 1 μ)}
    (hK : IsRelativelyWeaklyCompact K) : IsUniformlyIntegrable μ K := by
  -- Step 1: Uniform L¹-boundedness via Banach-Steinhaus
  have h_bdd_weak : ∀ φ : StrongDual ℝ (Lp ℝ 1 μ), ∃ C : ℝ, ∀ f ∈ K, |φ f| ≤ C := by
    intro φ
    let φ_w : WeakSpace ℝ (Lp ℝ 1 μ) → ℝ := fun x => φ ((toWeakSpace ℝ (Lp ℝ 1 μ)).symm x)
    have hcont : Continuous φ_w := by
      change Continuous (fun x => WeakSpace.pairing ℝ (Lp ℝ 1 μ) x φ)
      fun_prop
    have hcomp : IsCompact (φ_w '' closure ((toWeakSpace ℝ (Lp ℝ 1 μ)) '' K)) :=
      hK.image hcont
    obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall 0
    refine ⟨C, fun f hf => ?_⟩
    have hmem : φ f ∈ φ_w '' closure ((toWeakSpace ℝ (Lp ℝ 1 μ)) '' K) :=
      ⟨toWeakSpace ℝ (Lp ℝ 1 μ) f, subset_closure ⟨f, hf, rfl⟩, by simp [φ_w]⟩
    simpa [Real.dist_eq] using hC hmem
  let J : K → StrongDual ℝ (Lp ℝ 1 μ) →L[ℝ] ℝ :=
    fun f => (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 1 μ) f.1)
  have h_bs : ∃ C : ℝ, ∀ f : K, ‖J f‖ ≤ C := by
    have h_pt : ∀ φ : StrongDual ℝ (Lp ℝ 1 μ), ∃ C : ℝ, ∀ f : K, ‖J f φ‖ ≤ C := by
      intro φ
      obtain ⟨C, hC⟩ := h_bdd_weak φ
      exact ⟨C, fun f => hC f.1 f.2⟩
    obtain ⟨C, hC⟩ := banach_steinhaus h_pt
    exact ⟨C, fun f => hC f⟩
  obtain ⟨C, hC⟩ := h_bs
  have hK_bdd : ∀ f ∈ K, ‖f‖ ≤ C := by
    intro f hf
    by_cases hf0 : f = 0
    · subst hf0; simpa using le_trans (norm_nonneg (J ⟨0, hf⟩)) (hC ⟨0, hf⟩)
    · obtain ⟨φ, hφ_norm, hφ_eval⟩ := exists_dual_vector ℝ f (norm_ne_zero_iff.2 hf0)
      have hφ_abs : |φ f| = ‖f‖ := by
        simp [hφ_eval]
      calc ‖f‖ = ‖φ f‖ := hφ_abs.symm
        _ = ‖J ⟨f, hf⟩ φ‖ := rfl
        _ ≤ ‖J ⟨f, hf⟩‖ * ‖φ‖ := (J ⟨f, hf⟩).le_opNorm φ
        _ = ‖J ⟨f, hf⟩‖ := by rw [hφ_norm, mul_one]
        _ ≤ C := hC ⟨f, hf⟩
  -- Step 2: Uniform integrability via sliding-hump / weak cluster point contradiction
  have h_unif : UnifIntegrable (fun f : K => (f.1 : X → ℝ)) 1 μ := by
    by_contra h_not
    rw [unifIntegrable_iff'] at h_not
    push Not at h_not
    rcases h_not with ⟨ε_e, hε_e_pos, h_neg⟩
    -- Obtain a real ε > 0 from hε_e_pos : 0 < ε_e
    obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < ε_e := by
      by_cases htop : ε_e = ⊤
      · subst htop; exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
      · refine ⟨ε_e.toReal / 2, half_pos (ENNReal.toReal_pos hε_e_pos.ne' htop), ?_⟩
        exact (ENNReal.ofReal_lt_iff_lt_toReal (half_pos (ENNReal.toReal_pos hε_e_pos.ne' htop)).le htop).2
          (half_lt_self (ENNReal.toReal_pos hε_e_pos.ne' htop))
    have h_bad : ∀ δ : ℝ, 0 < δ → ∃ (f : K) (s : Set X), MeasurableSet s ∧
        μ s ≤ ENNReal.ofReal δ ∧ ε < ∫ x in s, |(f.1 : X → ℝ) x| ∂μ := by
      intro δ hδ
      rcases h_neg (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ) with ⟨f, s, hs, hμs, hgt⟩
      refine ⟨f, s, hs, hμs, ?_⟩
      have he : eLpNorm (f.1 : X → ℝ) 1 (μ.restrict s) =
          ENNReal.ofReal (∫ x in s, |(f.1 : X → ℝ) x| ∂μ) := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f.1).restrict,
          ← ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn f.1).integrableOn]
        rfl
      have hlt : ENNReal.ofReal ε < ENNReal.ofReal (∫ x in s, |(f.1 : X → ℝ) x| ∂μ) :=
        lt_of_lt_of_le hε_lt (he ▸ hgt.le)
      by_contra hle
      push Not at hle
      exact absurd hlt (not_lt_of_ge (ENNReal.ofReal_le_ofReal hle))
    have h_abs_cont_single : ∀ (f : Lp ℝ 1 μ) (η : ℝ), 0 < η →
        ∃ δ > 0, ∀ s : Set X, MeasurableSet s → μ s ≤ ENNReal.ofReal δ →
          ∫ x in s, |(f : X → ℝ) x| ∂μ ≤ η := by
      intro f η hη
      have hui : UnifIntegrable (fun _ : Unit => (f : X → ℝ)) 1 μ :=
        unifIntegrable_const le_rfl (by norm_num) (Lp.memLp f)
      rcases (unifIntegrable_iff'.1 hui) (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη) with
        ⟨δ_e, hδ_e_pos, hδ_e⟩
      obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < δ_e := by
        by_cases htop : δ_e = ⊤
        · subst htop; exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
        · refine ⟨δ_e.toReal / 2, half_pos (ENNReal.toReal_pos hδ_e_pos.ne' htop), ?_⟩
          exact (ENNReal.ofReal_lt_iff_lt_toReal (half_pos (ENNReal.toReal_pos hδ_e_pos.ne' htop)).le htop).2
            (half_lt_self (ENNReal.toReal_pos hδ_e_pos.ne' htop))
      refine ⟨δ, hδ_pos, fun s hs hμs => ?_⟩
      have h1 := hδ_e () s hs (hμs.trans hδ_lt.le)
      have he : eLpNorm (f : X → ℝ) 1 (μ.restrict s) =
          ENNReal.ofReal (∫ x in s, |(f : X → ℝ) x| ∂μ) := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f).restrict,
          ← ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn f).integrableOn]
        rfl
      rw [he] at h1
      exact (ENNReal.ofReal_le_ofReal_iff hη.le).1 h1
    have h_abs_cont_fin : ∀ (n : ℕ) (F : Fin (n + 1) → K) (η : ℝ), 0 < η →
        ∃ δ > 0, ∀ j : Fin (n + 1), ∀ s : Set X, MeasurableSet s → μ s ≤ ENNReal.ofReal δ →
          ∫ x in s, |((F j).1 : X → ℝ) x| ∂μ ≤ η := by
      intro n F η hη
      choose δ hδ_pos hδ_le using fun j : Fin (n + 1) => h_abs_cont_single (F j).1 η hη
      let δ_min := (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty δ
      refine ⟨δ_min, (Finset.lt_inf'_iff _).2 fun j _ => hδ_pos j, fun j s hs hμs => ?_⟩
      exact hδ_le j s hs (hμs.trans (ENNReal.ofReal_le_ofReal (Finset.inf'_le δ (Finset.mem_univ j))))
    -- Build inductive prefixes (f_n, E_n, δ_n)
    let Prefix (n : ℕ) := { P : Fin (n + 1) → K × Set X × ℝ //
      (∀ i, MeasurableSet (P i).2.1) ∧
      (∀ i, 0 < (P i).2.2) ∧
      (∀ i, ε < ∫ x in (P i).2.1, |((P i).1.1 : X → ℝ) x| ∂μ) ∧
      (∀ i : Fin (n + 1), ∀ j ≤ i, ∀ s : Set X, MeasurableSet s →
        μ s ≤ ENNReal.ofReal (P i).2.2 → ∫ x in s, |((P j).1.1 : X → ℝ) x| ∂μ ≤ ε / 8) ∧
      (∀ i : Fin n, μ (P i.succ).2.1 ≤ ENNReal.ofReal ((P i.castSucc).2.2 / 2) ∧
        (P i.succ).2.2 ≤ (P i.castSucc).2.2 / 2) }
    have hP0 : Nonempty (Prefix 0) := by
      rcases h_bad (1 / 2) (by norm_num) with ⟨f₀, E₀, hE₀, _, hint₀⟩
      rcases h_abs_cont_single f₀.1 (ε / 8) (by positivity) with ⟨δ₀, hδ₀_pos, hδ₀_ac⟩
      refine ⟨⟨fun _ => (f₀, E₀, δ₀), fun _ => hE₀, fun _ => hδ₀_pos, fun _ => hint₀, ?_, ?_⟩⟩
      · intro i j _ s hs hμs
        exact hδ₀_ac s hs hμs
      · intro i; exact Fin.elim0 i
    let hP_step : ∀ n, Prefix n → Prefix (n + 1) := by
      intro n ⟨P, hPm, hPpos, hPint, hPac, hPdec⟩
      let δ_prev := (P ⟨n, Nat.lt_succ_self n⟩).2.2
      have hδ_prev_pos : 0 < δ_prev := hPpos _
      have h_ex_bad := h_bad (δ_prev / 2) (by positivity)
      let f_next := Classical.choose h_ex_bad
      have h_ex_bad1 := Classical.choose_spec h_ex_bad
      let E_next := Classical.choose h_ex_bad1
      have h_bad_spec := Classical.choose_spec h_ex_bad1
      let F_next : Fin (n + 2) → K := Fin.snoc (fun i => (P i).1) f_next
      have h_ex_ac := h_abs_cont_fin (n + 1) F_next (ε / 8) (by positivity)
      let δ_raw := Classical.choose h_ex_ac
      have h_ac_spec := Classical.choose_spec h_ex_ac
      let δ_next := min δ_raw (δ_prev / 2)
      have hδ_next_pos : 0 < δ_next := lt_min h_ac_spec.1 (by positivity)
      refine ⟨Fin.snoc P (f_next, E_next, δ_next), ?_, ?_, ?_, ?_, ?_⟩
      · intro i; cases i using Fin.lastCases with
        | last => simpa using h_bad_spec.1
        | cast j => simpa using hPm j
      · intro i; cases i using Fin.lastCases with
        | last => simpa using hδ_next_pos
        | cast j => simpa using hPpos j
      · intro i; cases i using Fin.lastCases with
        | last => simpa using h_bad_spec.2.2
        | cast j => simpa using hPint j
      · intro i j hji s hs hμs
        cases i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last] at hμs
          have hμs' : μ s ≤ ENNReal.ofReal δ_raw :=
            hμs.trans (ENNReal.ofReal_le_ofReal (min_le_left δ_raw (δ_prev / 2)))
          cases j using Fin.lastCases with
          | last => simpa [F_next] using h_ac_spec.2 (Fin.last _) s hs hμs'
          | cast j' => simpa [F_next] using h_ac_spec.2 j'.castSucc s hs hμs'
        | cast i' =>
          cases j using Fin.lastCases with
          | last => exact absurd (Fin.le_def.1 hji) (not_le_of_gt i'.isLt)
          | cast j' =>
            rw [Fin.snoc_castSucc] at hμs
            simpa using hPac i' j' (Fin.le_def.1 hji) s hs hμs
      · intro i
        cases i using Fin.lastCases with
        | last =>
          rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          exact ⟨h_bad_spec.2.1, min_le_right δ_raw (δ_prev / 2)⟩
        | cast i' =>
          rw [← Fin.castSucc_succ i', Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hPdec i'
    let P_seq : (n : ℕ) → Prefix n := Nat.rec hP0.some hP_step
    have hP_agree : ∀ m n (hm : m ≤ n) (i : Fin (m + 1)),
        (P_seq n).1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hm)⟩ = (P_seq m).1 i := by
      intro m n hm
      induction hm with
      | refl => intro i; rfl
      | @step k hk ih =>
        intro i
        have hlt : i.1 < k + 1 := Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hk)
        have h_snoc : (P_seq (k + 1)).1 ⟨i.1, Nat.lt_succ_of_lt hlt⟩ =
            (P_seq k).1 ⟨i.1, hlt⟩ := by
          change (hP_step k (P_seq k)).1 ⟨i.1, Nat.lt_succ_of_lt hlt⟩ = (P_seq k).1 ⟨i.1, hlt⟩
          rcases P_seq k with ⟨P, hP⟩
          dsimp only [hP_step]
          exact Fin.snoc_castSucc _ _ ⟨i.1, hlt⟩
        exact h_snoc.trans (ih i)
    let f_seq : ℕ → K := fun n => ((P_seq n).1 ⟨n, Nat.lt_succ_self n⟩).1
    let E_seq : ℕ → Set X := fun n => ((P_seq n).1 ⟨n, Nat.lt_succ_self n⟩).2.1
    let δ_seq : ℕ → ℝ := fun n => ((P_seq n).1 ⟨n, Nat.lt_succ_self n⟩).2.2
    have hE_meas : ∀ n, MeasurableSet (E_seq n) := fun n => (P_seq n).2.1 _
    have hδ_pos : ∀ n, 0 < δ_seq n := fun n => (P_seq n).2.2.1 _
    have h_int_E : ∀ n, ε < ∫ x in E_seq n, |(f_seq n).1 x| ∂μ := fun n => (P_seq n).2.2.2.1 _
    have h_ac_seq : ∀ n m, m ≤ n → ∀ s : Set X, MeasurableSet s → μ s ≤ ENNReal.ofReal (δ_seq n) →
        ∫ x in s, |(f_seq m).1 x| ∂μ ≤ ε / 8 := by
      intro n m hmn s hs hμs
      have hagree := hP_agree m n hmn ⟨m, Nat.lt_succ_self m⟩
      have hle : (⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.succ_le_succ hmn)⟩ : Fin (n + 1)) ≤
          ⟨n, Nat.lt_succ_self n⟩ := hmn
      have hac := (P_seq n).2.2.2.2.1 ⟨n, Nat.lt_succ_self n⟩ _ hle s hs hμs
      simpa [f_seq, δ_seq, hagree] using hac
    have h_dec_seq : ∀ n, μ (E_seq (n + 1)) ≤ ENNReal.ofReal (δ_seq n / 2) ∧
        δ_seq (n + 1) ≤ δ_seq n / 2 := by
      intro n
      have hagree := hP_agree n (n + 1) (Nat.le_succ n) ⟨n, Nat.lt_succ_self n⟩
      have hdec := (P_seq (n + 1)).2.2.2.2.2 ⟨n, Nat.lt_succ_self n⟩
      simpa [E_seq, δ_seq, hagree] using hdec
    have hδ_pow : ∀ n k, δ_seq (n + k) ≤ δ_seq n * (1 / 2 : ℝ) ^ k := by
      intro n k
      induction k with
      | zero => simp
      | succ k ih =>
        calc δ_seq (n + (k + 1)) = δ_seq ((n + k) + 1) := by ring_nf
          _ ≤ δ_seq (n + k) / 2 := (h_dec_seq (n + k)).2
          _ ≤ (δ_seq n * (1 / 2 : ℝ) ^ k) / 2 := by linarith
          _ = δ_seq n * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have hE_tail_meas : ∀ n, μ (⋃ m > n, E_seq m) ≤ ENNReal.ofReal (δ_seq n) := by
      intro n
      have h_eq : (⋃ m > n, E_seq m) = ⋃ k : ℕ, E_seq (n + k + 1) := by
        ext x; simp only [mem_iUnion, gt_iff_lt, exists_prop]
        constructor
        · rintro ⟨m, hmn, hxm⟩
          refine ⟨m - (n + 1), ?_⟩
          have : n + (m - (n + 1)) + 1 = m := by omega
          rwa [this]
        · rintro ⟨k, hxk⟩
          exact ⟨n + k + 1, by omega, hxk⟩
      rw [h_eq]
      refine le_trans (measure_iUnion_le _) ?_
      have h_term : ∀ k : ℕ, μ (E_seq (n + k + 1)) ≤ ENNReal.ofReal (δ_seq n * (1 / 2 : ℝ) ^ (k + 1)) := by
        intro k
        have h1 := (h_dec_seq (n + k)).1
        have h2 := hδ_pow n k
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [pow_succ]; linarith
      refine le_trans (tsum_le_tsum h_term) ?_
      have h_sum_real : Summable (fun k : ℕ => δ_seq n * (1 / 2 : ℝ) ^ (k + 1)) :=
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          Nat.succ_injective).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hδ_pos n).le (by positivity)) h_sum_real]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [tsum_mul_left]
      have h_half : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
        simp only [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)]
        norm_num
      rw [h_half, mul_one]
    let A : ℕ → Set X := fun n => E_seq n \ ⋃ m > n, E_seq m
    have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
      (hE_meas n).diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hE_meas _)
    have hA_disj : Pairwise (fun m n => Disjoint (A m) (A n)) := by
      intro m n hmn
      rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
      rintro x ⟨hxm, hxn⟩
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · exact hxm.2 (mem_iUnion₂.2 ⟨n, hlt, hxn.1⟩)
      · exact hxn.2 (mem_iUnion₂.2 ⟨m, hgt, hxm.1⟩)
    have h_int_A : ∀ n, 7 * ε / 8 ≤ ∫ x in A n, |(f_seq n).1 x| ∂μ := by
      intro n
      have h_diff_meas : MeasurableSet (E_seq n ∩ ⋃ m > n, E_seq m) :=
        (hE_meas n).inter (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hE_meas _)
      have h_tail_le : ∫ x in E_seq n ∩ ⋃ m > n, E_seq m, |(f_seq n).1 x| ∂μ ≤ ε / 8 :=
        h_ac_seq n n le_rfl _ h_diff_meas ((measure_mono inter_subset_right).trans (hE_tail_meas n))
      have h_union : E_seq n = A n ∪ (E_seq n ∩ ⋃ m > n, E_seq m) := by
        ext x; simp [A]
      have h_disj_AE : Disjoint (A n) (E_seq n ∩ ⋃ m > n, E_seq m) := by
        rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
        rintro x ⟨hxA, ⟨_, hxU⟩⟩
        exact hxA.2 hxU
      have h_split : ∫ x in E_seq n, |(f_seq n).1 x| ∂μ =
          (∫ x in A n, |(f_seq n).1 x| ∂μ) +
            ∫ x in E_seq n ∩ ⋃ m > n, E_seq m, |(f_seq n).1 x| ∂μ := by
        conv_lhs => rw [h_union]
        exact setIntegral_union h_disj_AE h_diff_meas (L1.integrable_coeFn (f_seq n).1).norm.integrableOn
          (L1.integrable_coeFn (f_seq n).1).norm.integrableOn
      linarith [h_int_E n]
    let B : ℕ → Set X := fun n =>
      if 7 * ε / 16 ≤ ∫ x in A n ∩ { x | 0 ≤ (f_seq n).1 x }, (f_seq n).1 x ∂μ
      then A n ∩ { x | 0 ≤ (f_seq n).1 x }
      else A n ∩ { x | (f_seq n).1 x < 0 }
    have hB_meas : ∀ n, MeasurableSet (B n) := by
      intro n
      have hm := (Lp.stronglyMeasurable (f_seq n).1).measurable
      dsimp only [B]
      split_ifs
      · exact (hA_meas n).inter (measurableSet_le measurable_const hm)
      · exact (hA_meas n).inter (measurableSet_lt hm measurable_const)
    have hB_sub : ∀ n, B n ⊆ A n := fun n => by
      dsimp only [B]; split_ifs <;> exact inter_subset_left
    have hB_disj : Pairwise (fun m n => Disjoint (B m) (B n)) :=
      fun m n hmn => (hA_disj hmn).mono (hB_sub m) (hB_sub n)
    have h_int_B : ∀ n, 7 * ε / 16 ≤ |∫ x in B n, (f_seq n).1 x ∂μ| := by
      intro n
      have hm := (Lp.stronglyMeasurable (f_seq n).1).measurable
      let s_pos := A n ∩ { x | 0 ≤ (f_seq n).1 x }
      let s_neg := A n ∩ { x | (f_seq n).1 x < 0 }
      have hs_pos : MeasurableSet s_pos := (hA_meas n).inter (measurableSet_le measurable_const hm)
      have hs_neg : MeasurableSet s_neg := (hA_meas n).inter (measurableSet_lt hm measurable_const)
      have h_split : ∫ x in A n, |(f_seq n).1 x| ∂μ =
          (∫ x in s_pos, (f_seq n).1 x ∂μ) + ∫ x in s_neg, (-(f_seq n).1 x) ∂μ := by
        have hU : A n = s_pos ∪ s_neg := by
          ext x; simp only [s_pos, s_neg, mem_union, mem_inter_iff, mem_ofPred_eq]
          by_cases h : 0 ≤ (f_seq n).1 x
          · simp [h]
          · simp [h, not_le.1 h]
        have hd : Disjoint s_pos s_neg := by
          rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
          rintro x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
          simp only [mem_ofPred_eq] at h1 h2
          linarith
        conv_lhs => rw [hU]
        have hint_abs : Integrable (fun x => |(f_seq n).1 x|) μ :=
          (L1.integrable_coeFn (f_seq n).1).norm
        rw [setIntegral_union hd hs_neg hint_abs.integrableOn hint_abs.integrableOn]
        congr 1
        · refine setIntegral_congr_fun hs_pos fun x hx => abs_of_nonneg (by simpa [s_pos] using hx.2)
        · refine setIntegral_congr_fun hs_neg fun x hx => abs_of_neg (by simpa [s_neg] using hx.2)
      dsimp only [B]
      split_ifs with hcase
      · exact hcase.trans (le_abs_self _)
      · have h_neg_ge : 7 * ε / 16 ≤ ∫ x in s_neg, (-(f_seq n).1 x) ∂μ := by
          linarith [h_int_A n]
        rw [integral_neg] at h_neg_ge
        exact h_neg_ge.trans (neg_le_abs _)
    -- Cantor diagonalization on m ↦ n ↦ dualIndicator μ (hB_meas m) (f_seq n).1
    have h_diag : ∃ (k : ℕ → ℕ) (L : ℕ → ℝ), StrictMono k ∧
        ∀ m, Tendsto (fun j => dualIndicator μ (hB_meas m) (f_seq (k j)).1) atTop (𝓝 (L m)) := by
      let a : ℕ → ℕ → ℝ := fun m n => dualIndicator μ (hB_meas m) (f_seq n).1
      have ha_bdd : ∀ m n, |a m n| ≤ max C 0 := fun m n => by
        calc |a m n| = ‖dualIndicator μ (hB_meas m) (f_seq n).1‖ := rfl
          _ ≤ ‖dualIndicator μ (hB_meas m)‖ * ‖(f_seq n).1‖ := (dualIndicator μ (hB_meas m)).le_opNorm _
          _ ≤ 1 * C := mul_le_mul (dualIndicator_norm_le μ _) (hK_bdd _ (f_seq n).2)
              (norm_nonneg _) zero_le_one
          _ = C := one_mul C
          _ ≤ max C 0 := le_max_left _ _
      have h_sub_step : ∀ (m : ℕ) (φ : ℕ → ℕ), StrictMono φ →
          ∃ (ψ : ℕ → ℕ) (l : ℝ), StrictMono ψ ∧
            Tendsto (fun j => a m (φ (ψ j))) atTop (𝓝 l) := by
        intro m φ _
        have hmem : ∀ j, a m (φ j) ∈ Icc (-max C 0) (max C 0) := fun j =>
          abs_le.1 (ha_bdd m (φ j))
        rcases isCompact_Icc.tendsto_subseq hmem with ⟨l, _, ψ, hψ_mono, hψ_tend⟩
        exact ⟨ψ, l, hψ_mono, hψ_tend⟩
      let SubSeq := { φ : ℕ → ℕ // StrictMono φ }
      let step_sub : ℕ → SubSeq → Σ' (ψ : ℕ → ℕ) (l : ℝ),
          StrictMono ψ ∧ (∃ (φ' : SubSeq), True) := fun _ φ => ⟨φ.1, 0, φ.2, ⟨φ, trivial⟩⟩
      let next_data : (m : ℕ) → (φ : SubSeq) → { p : SubSeq × ℝ //
          ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ p.1.1 = φ.1 ∘ ψ ∧
            Tendsto (fun j => a m (p.1.1 j)) atTop (𝓝 p.2) } := by
        intro m φ
        let h := h_sub_step m φ.1 φ.2
        let ψ := Classical.choose h
        let l := Classical.choose (Classical.choose_spec h)
        have hspec := Classical.choose_spec (Classical.choose_spec h)
        refine ⟨(⟨φ.1 ∘ ψ, φ.2.comp hspec.1⟩, l), ψ, hspec.1, rfl, hspec.2⟩
      let seq : ℕ → SubSeq × ℝ := Nat.rec
        (⟨id, strictMono_id⟩, 0)
        (fun m prev => (next_data m prev.1).1)
      have h_seq_mono : ∀ m, StrictMono (seq m).1.1 := fun m => (seq m).1.2
      have h_seq_comp : ∀ m n, m ≤ n → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          (seq n).1.1 = (seq m).1.1 ∘ ψ := by
        intro m n hmn
        induction hmn with
        | refl => exact ⟨id, strictMono_id, rfl⟩
        | @step k hk ih =>
          rcases ih with ⟨ψ₁, hψ₁, hcomp₁⟩
          rcases (next_data k (seq k).1).2 with ⟨ψ₂, hψ₂, hcomp₂, _⟩
          refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, ?_⟩
          change (next_data k (seq k).1).1.1.1 = _
          rw [hcomp₂, hcomp₁, Function.comp_assoc]
      have h_diag_mono : StrictMono (fun j => (seq j).1.1 j) := by
        refine strictMono_nat_of_lt_succ fun j => ?_
        rcases (next_data j (seq j).1).2 with ⟨ψ, hψ, hcomp, _⟩
        change (seq j).1.1 j < (next_data j (seq j).1).1.1.1 (j + 1)
        rw [hcomp]
        exact (seq j).1.2 (lt_of_lt_of_le (Nat.lt_succ_self j) (hψ.id_le (j + 1)))
      refine ⟨fun j => (seq j).1.1 j, fun m => (next_data m (seq m).1).1.2, h_diag_mono, ?_⟩
      intro m
      rcases (next_data m (seq m).1).2 with ⟨_, _, _, htend⟩
      have h_tail_eq : ∀ j, j ≥ m + 1 →
          ∃ t ≥ j, (seq j).1.1 j = (seq (m + 1)).1.1 t := by
        intro j hj
        rcases h_seq_comp (m + 1) j hj with ⟨ψ, hψ, hcomp⟩
        refine ⟨ψ j, hψ.id_le j, ?_⟩
        rw [hcomp]; rfl
      rw [Metric.tendsto_atTop] at htend ⊢
      intro η hη
      rcases htend η hη with ⟨N, hN⟩
      refine ⟨max N (m + 1), fun j hj => ?_⟩
      rcases h_tail_eq j (le_trans (le_max_right _ _) hj) with ⟨t, htj, heq⟩
      dsimp only
      rw [heq]
      exact hN t (le_trans (le_trans (le_max_left _ _) hj) htj)
    rcases h_diag with ⟨k, L, hk_mono, hk_tend⟩
    -- Choose sparse subsequence r : ℕ → ℕ
    have h_sparse : ∃ r : ℕ → ℕ, StrictMono r ∧
        ∀ s, ∑ i ∈ Finset.range s,
          |dualIndicator μ (hB_meas (k (r i))) (f_seq (k (r s))).1 - L (k (r i))| ≤ ε / 32 := by
      have h_next : ∀ (s : ℕ) (r_prev : Fin (s + 1) → ℕ),
          ∃ r_next > r_prev ⟨s, Nat.lt_succ_self s⟩, ∀ i : Fin (s + 1),
            |dualIndicator μ (hB_meas (k (r_prev i))) (f_seq (k r_next)).1 - L (k (r_prev i))| ≤
              ε / (32 * (s + 1)) := by
        intro s r_prev
        have h_all : ∀ i : Fin (s + 1), ∃ N_i, ∀ j ≥ N_i,
            |dualIndicator μ (hB_meas (k (r_prev i))) (f_seq (k j)).1 - L (k (r_prev i))| ≤
              ε / (32 * (s + 1)) := by
          intro i
          have ht := Metric.tendsto_atTop.1 (hk_tend (k (r_prev i))) (ε / (32 * (s + 1))) (by positivity)
          rcases ht with ⟨N_i, hN_i⟩
          exact ⟨N_i, fun j hj => (hN_i j hj).le⟩
        choose N_i hN_i using h_all
        let M := max (r_prev ⟨s, Nat.lt_succ_self s⟩ + 1)
          ((Finset.univ : Finset (Fin (s + 1))).sup N_i)
        refine ⟨M, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), fun i => ?_⟩
        exact hN_i i M (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _))
      let R_pre : (s : ℕ) → { r : Fin (s + 1) → ℕ // StrictMono r ∧
          ∀ t : Fin (s + 1), ∀ i : Fin t.1,
            |dualIndicator μ (hB_meas (k (r ⟨i.1, Nat.lt_trans i.isLt t.isLt⟩))) (f_seq (k (r t))).1 -
              L (k (r ⟨i.1, Nat.lt_trans i.isLt t.isLt⟩))| ≤ ε / (32 * t.1) } :=
        Nat.rec ⟨fun _ => 0, fun i j hij => by
              have hi := Fin.eq_zero i
              have hj := Fin.eq_zero j
              simp [hi, hj] at hij,
            fun t i => absurd i.isLt (by have := Nat.lt_one_iff.1 t.isLt; omega)⟩
          (fun s prev =>
            let hex := h_next s prev.1
            let r_next := Classical.choose hex
            let hr_spec := Classical.choose_spec hex
            ⟨Fin.snoc prev.1 r_next,
              fun i j hij => by
                cases j using Fin.lastCases with
                | last =>
                  cases i using Fin.lastCases with
                  | last => exact absurd hij (lt_irrefl _)
                  | cast i' =>
                    have hi_le : prev.1 i' ≤ prev.1 ⟨s, Nat.lt_succ_self s⟩ :=
                      prev.2.1.monotone (Fin.le_def.2 (Nat.le_of_lt_succ i'.isLt))
                    have hr_gt : prev.1 ⟨s, Nat.lt_succ_self s⟩ < r_next := hr_spec.1
                    rw [Fin.snoc_last, Fin.snoc_castSucc]
                    exact lt_of_le_of_lt hi_le hr_gt
                | cast j' =>
                  cases i using Fin.lastCases with
                  | last => exact absurd (Fin.lt_def.1 hij) (not_lt_of_ge (Nat.le_of_lt j'.isLt))
                  | cast i' =>
                    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
                    exact prev.2.1 (Fin.castSucc_lt_castSucc_iff.1 hij),
              fun t i => by
                cases t using Fin.lastCases with
                | last =>
                  have hi' := hr_spec.2 ⟨i.1, i.isLt⟩
                  have h_idx : (⟨i.1, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ : Fin (s + 2)) =
                      (⟨i.1, i.isLt⟩ : Fin (s + 1)).castSucc := rfl
                  rw [Fin.snoc_last, h_idx, Fin.snoc_castSucc]
                  simpa [Fin.val_last] using hi'
                | cast t' =>
                  have h_idx : (⟨i.1, Nat.lt_trans i.isLt (Nat.lt_succ_of_lt t'.isLt)⟩ : Fin (s + 2)) =
                      (⟨i.1, Nat.lt_trans i.isLt t'.isLt⟩ : Fin (s + 1)).castSucc := rfl
                  rw [Fin.snoc_castSucc, h_idx, Fin.snoc_castSucc]
                  exact prev.2.2 t' i⟩)
      have h_agree : ∀ s t (hst : s ≤ t) (i : Fin (s + 1)),
          (R_pre t).1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hst)⟩ = (R_pre s).1 i := by
        intro s t hst
        induction hst with
        | refl => intro i; rfl
        | @step m hm ih =>
          intro i
          have hlt : i.1 < m + 1 := Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hm)
          have h1 : (R_pre (m + 1)).1 ⟨i.1, Nat.lt_succ_of_lt hlt⟩ = (R_pre m).1 ⟨i.1, hlt⟩ := by
            dsimp only [R_pre]
            exact Fin.snoc_castSucc _ _ ⟨i.1, hlt⟩
          exact h1.trans (ih i)
      let r : ℕ → ℕ := fun s => (R_pre s).1 ⟨s, Nat.lt_succ_self s⟩
      refine ⟨r, strictMono_nat_of_lt_succ fun s => ?_, fun s => ?_⟩
      · have h1 := h_agree s (s + 1) (Nat.le_succ s) ⟨s, Nat.lt_succ_self s⟩
        dsimp only [r]
        rw [← h1]
        exact (R_pre (s + 1)).2.1 (Nat.lt_succ_self s)
      · calc ∑ i ∈ Finset.range s,
              |dualIndicator μ (hB_meas (k (r i))) (f_seq (k (r s))).1 - L (k (r i))|
            ≤ ∑ _i ∈ Finset.range s, (ε / (32 * s)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have his : i < s := Finset.mem_range.1 hi
              have hag := h_agree i s his.le ⟨i, Nat.lt_succ_self i⟩
              have hbd := (R_pre s).2.2 ⟨s, Nat.lt_succ_self s⟩ ⟨i, his⟩
              simpa [r, hag] using hbd
          _ = s * (ε / (32 * s)) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ε / 32 := by
              rcases eq_or_ne s 0 with rfl | hs0
              · simp; positivity
              · have hspos : (0 : ℝ) < s := Nat.cast_pos.2 (Nat.pos_of_ne_zero hs0)
                field_simp; linarith
    rcases h_sparse with ⟨r, hr_mono, hr_sum⟩
    -- Take a weak cluster point g of s ↦ f_seq (k (r s))
    have h_clust : ∃ g : Lp ℝ 1 μ,
        ClusterPt (toWeakSpace ℝ (Lp ℝ 1 μ) g)
          (map (fun s => toWeakSpace ℝ (Lp ℝ 1 μ) (f_seq (k (r s))).1) atTop) := by
      have h_mem : map (fun s : ℕ => toWeakSpace ℝ (Lp ℝ 1 μ) (f_seq (k (r s))).1) atTop ≤
          𝓟 (closure ((toWeakSpace ℝ (Lp ℝ 1 μ)) '' K)) :=
        tendsto_principal.2 (Eventually.of_forall fun (s : ℕ) =>
          subset_closure (Set.mem_image_of_mem _ (f_seq (k (r s))).2))
      rcases hK.exists_clusterPt h_mem with ⟨g_w, _, hg_clust⟩
      exact ⟨(toWeakSpace ℝ (Lp ℝ 1 μ)).symm g_w, by simpa using hg_clust⟩
    rcases h_clust with ⟨g, hg_clust⟩
    have hg_eval : ∀ φ : StrongDual ℝ (Lp ℝ 1 μ),
        ClusterPt (φ g) (map (fun s => φ (f_seq (k (r s))).1) atTop) := by
      intro φ
      let φ_w : WeakSpace ℝ (Lp ℝ 1 μ) → ℝ := fun x => φ ((toWeakSpace ℝ (Lp ℝ 1 μ)).symm x)
      have hcont : Continuous φ_w := by
        change Continuous (fun x => WeakSpace.pairing ℝ (Lp ℝ 1 μ) x φ)
        fun_prop
      have h1 : ClusterPt (φ g) (map φ_w (map (fun s => toWeakSpace ℝ (Lp ℝ 1 μ) (f_seq (k (r s))).1) atTop)) :=
        hg_clust.map hcont.continuousAt tendsto_id
      simpa [φ_w, map_map, Function.comp_def] using h1
    have hg_L : ∀ i : ℕ, dualIndicator μ (hB_meas (k (r i))) g = L (k (r i)) := by
      intro i
      have ht : Tendsto (fun s => dualIndicator μ (hB_meas (k (r i))) (f_seq (k (r s))).1)
          atTop (𝓝 (L (k (r i)))) :=
        (hk_tend (k (r i))).comp hr_mono.tendsto_atTop
      have h_ne : NeBot (𝓝 (dualIndicator μ (hB_meas (k (r i))) g) ⊓ 𝓝 (L (k (r i)))) :=
        Filter.NeBot.mono (hg_eval (dualIndicator μ (hB_meas (k (r i))))) (inf_le_inf_left _ ht)
      exact eq_of_nhds_neBot h_ne
    -- Now test against A_big := ⋃ s, B (k (r s))
    let A_big : Set X := ⋃ s : ℕ, B (k (r s))
    have hA_big_meas : MeasurableSet A_big := MeasurableSet.iUnion fun s => hB_meas (k (r s))
    have h_g_small : ∃ S₀ : ℕ, ∀ s ≥ S₀,
        |dualIndicator μ (hB_meas (k (r s))) g| ≤ ε / 32 ∧
        ∫ x in ⋃ i > s, B (k (r i)), |g x| ∂μ ≤ ε / 32 := by
      rcases h_abs_cont_single g (ε / 32) (by positivity) with ⟨δ_g, hδ_g_pos, hδ_g_ac⟩
      have h_pow_tend : Tendsto (fun m : ℕ => δ_seq 0 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul (δ_seq 0)
      rcases (Metric.tendsto_atTop.1 h_pow_tend) δ_g hδ_g_pos with ⟨M₀, hM₀⟩
      refine ⟨M₀ + 1, fun s hs => ?_⟩
      have hδ_le_g : ∀ m ≥ M₀, δ_seq m ≤ δ_g := fun m hm => by
        have h1 := hδ_pow 0 m
        simp only [zero_add] at h1
        have h2 : δ_seq 0 * (1 / 2 : ℝ) ^ m < δ_g := by
          have hm0 := hM₀ m hm
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hδ_pos 0).le (by positivity))] at hm0
          exact hm0
        exact h1.trans h2.le
      have hs_m1 : s - 1 ≥ M₀ := by omega
      have h_sub_B : B (k (r s)) ⊆ ⋃ m > s - 1, E_seq m := by
        refine subset_iUnion₂_of_subset (k (r s)) ?_ ((hB_sub _).trans sdiff_subset)
        have hkr : s ≤ k (r s) := hk_mono.id_le (r s) |>.trans' (hr_mono.id_le s)
        omega
      have h_sub_tail : (⋃ i > s, B (k (r i))) ⊆ ⋃ m > s, E_seq m := by
        refine iUnion₂_subset fun i hi => ?_
        refine subset_iUnion₂_of_subset (k (r i)) ?_ ((hB_sub _).trans sdiff_subset)
        have hkr : i ≤ k (r i) := hk_mono.id_le (r i) |>.trans' (hr_mono.id_le i)
        omega
      have hμ_B : μ (B (k (r s))) ≤ ENNReal.ofReal δ_g :=
        (measure_mono h_sub_B).trans ((hE_tail_meas (s - 1)).trans (ENNReal.ofReal_le_ofReal (hδ_le_g _ hs_m1)))
      have hμ_tail : μ (⋃ i > s, B (k (r i))) ≤ ENNReal.ofReal δ_g :=
        (measure_mono h_sub_tail).trans ((hE_tail_meas s).trans (ENNReal.ofReal_le_ofReal (hδ_le_g _ (by omega))))
      refine ⟨?_, hδ_g_ac _ (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hB_meas _) hμ_tail⟩
      rw [dualIndicator_apply]
      calc |∫ x in B (k (r s)), (g : X → ℝ) x ∂μ|
          ≤ ∫ x in B (k (r s)), |(g : X → ℝ) x| ∂μ := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x => (g : X → ℝ) x)
        _ ≤ ε / 32 := hδ_g_ac _ (hB_meas _) hμ_B
    rcases h_g_small with ⟨S₀, hS₀⟩
    have h_diff_ge : ∀ s ≥ S₀,
        7 * ε / 32 ≤ |dualIndicator μ hA_big_meas (f_seq (k (r s))).1 - dualIndicator μ hA_big_meas g| := by
      intro s hs
      have h_disj_r : Pairwise (fun i j => Disjoint (B (k (r i))) (B (k (r j)))) :=
        fun i j hij => hB_disj ((hk_mono.comp hr_mono).injective.ne hij)
      let P₁ := ⋃ i ∈ Finset.range s, B (k (r i))
      let P₂ := B (k (r s))
      let P₃ := ⋃ i > s, B (k (r i))
      have hP₁ : MeasurableSet P₁ := Finset.measurableSet_biUnion _ fun i _ => hB_meas _
      have hP₂ : MeasurableSet P₂ := hB_meas _
      have hP₃ : MeasurableSet P₃ := MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hB_meas _
      have h_split_A : A_big = P₁ ∪ (P₂ ∪ P₃) := by
        ext x; simp only [A_big, P₁, P₂, P₃, mem_iUnion, mem_union, Finset.mem_range, exists_prop, gt_iff_lt]
        constructor
        · rintro ⟨i, hi⟩
          rcases lt_trichotomy i s with hlt | rfl | hgt
          · exact Or.inl ⟨i, hlt, hi⟩
          · exact Or.inr (Or.inl hi)
          · exact Or.inr (Or.inr ⟨i, hgt, hi⟩)
        · rintro (⟨i, _, hi⟩ | hi | ⟨i, _, hi⟩) <;> exact ⟨_, hi⟩
      have hd₁₂ : Disjoint P₁ P₂ :=
        disjoint_iUnion₂_left.2 fun i hi => h_disj_r (Finset.mem_range.1 hi).ne
      have hd₁₃ : Disjoint P₁ P₃ :=
        disjoint_iUnion₂_left.2 fun i hi => disjoint_iUnion₂_right.2 fun j hj =>
          h_disj_r (by have := Finset.mem_range.1 hi; omega)
      have hd₂₃ : Disjoint P₂ P₃ :=
        disjoint_iUnion₂_right.2 fun j hj => h_disj_r hj.ne
      have h_int_split : ∀ (u : Lp ℝ 1 μ),
          dualIndicator μ hA_big_meas u =
            dualIndicator μ hP₁ u + dualIndicator μ hP₂ u + dualIndicator μ hP₃ u := by
        intro u
        simp only [dualIndicator_apply]
        rw [h_split_A, setIntegral_union (disjoint_union_right.2 ⟨hd₁₂, hd₁₃⟩) (hP₂.union hP₃)
          (L1.integrable_coeFn u).integrableOn (L1.integrable_coeFn u).integrableOn,
          setIntegral_union hd₂₃ hP₃ (L1.integrable_coeFn u).integrableOn
          (L1.integrable_coeFn u).integrableOn, add_assoc]
      have hP₁_sum : ∀ (u : Lp ℝ 1 μ),
          dualIndicator μ hP₁ u = ∑ i ∈ Finset.range s, dualIndicator μ (hB_meas (k (r i))) u := by
        intro u
        simp only [dualIndicator_apply, P₁]
        rw [integral_biUnion_finset _ (fun i _ => hB_meas _) (fun i _ j _ hij => h_disj_r hij)
          (fun i _ => (L1.integrable_coeFn u).integrableOn)]
      have h₁ : |dualIndicator μ hP₁ (f_seq (k (r s))).1 - dualIndicator μ hP₁ g| ≤ ε / 32 := by
        rw [hP₁_sum, hP₁_sum, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have heq : ∑ i ∈ Finset.range s,
            |dualIndicator μ (hB_meas (k (r i))) (f_seq (k (r s))).1 -
              dualIndicator μ (hB_meas (k (r i))) g| =
            ∑ i ∈ Finset.range s,
              |dualIndicator μ (hB_meas (k (r i))) (f_seq (k (r s))).1 - L (k (r i))| :=
          Finset.sum_congr rfl fun i _ => by rw [hg_L i]
        rw [heq]
        exact hr_sum s
      have h₂ : 13 * ε / 32 ≤ |dualIndicator μ hP₂ (f_seq (k (r s))).1 - dualIndicator μ hP₂ g| := by
        have h_f : 7 * ε / 16 ≤ |dualIndicator μ hP₂ (f_seq (k (r s))).1| := h_int_B (k (r s))
        have h_g : |dualIndicator μ hP₂ g| ≤ ε / 32 := (hS₀ s hs).1
        have h_tri : |dualIndicator μ hP₂ (f_seq (k (r s))).1| ≤
            |dualIndicator μ hP₂ (f_seq (k (r s))).1 - dualIndicator μ hP₂ g| + |dualIndicator μ hP₂ g| := by
          simpa [sub_add_cancel] using abs_add_le
            (dualIndicator μ hP₂ (f_seq (k (r s))).1 - dualIndicator μ hP₂ g)
            (dualIndicator μ hP₂ g)
        linarith
      have h₃ : |dualIndicator μ hP₃ (f_seq (k (r s))).1 - dualIndicator μ hP₃ g| ≤ 5 * ε / 32 := by
        have hP₃_sub : P₃ ⊆ ⋃ m > k (r s), E_seq m := by
          refine iUnion₂_subset fun i hi => ?_
          refine subset_iUnion₂_of_subset (k (r i)) ((hk_mono.comp hr_mono) hi)
            ((hB_sub _).trans sdiff_subset)
        have h_f3 : |dualIndicator μ hP₃ (f_seq (k (r s))).1| ≤ ε / 8 := by
          rw [dualIndicator_apply]
          calc |∫ x in P₃, ((f_seq (k (r s))).1 : X → ℝ) x ∂μ|
              ≤ ∫ x in P₃, |((f_seq (k (r s))).1 : X → ℝ) x| ∂μ := by
                simpa [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun x => ((f_seq (k (r s))).1 : X → ℝ) x)
            _ ≤ ε / 8 := h_ac_seq (k (r s)) (k (r s)) le_rfl P₃ hP₃
                ((measure_mono hP₃_sub).trans (hE_tail_meas (k (r s))))
        have h_g3 : |dualIndicator μ hP₃ g| ≤ ε / 32 := by
          rw [dualIndicator_apply]
          have hni : |∫ x in P₃, (g : X → ℝ) x ∂μ| ≤ ∫ x in P₃, |(g : X → ℝ) x| ∂μ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => (g : X → ℝ) x)
          exact hni.trans (hS₀ s hs).2
        calc |dualIndicator μ hP₃ (f_seq (k (r s))).1 - dualIndicator μ hP₃ g|
            ≤ |dualIndicator μ hP₃ (f_seq (k (r s))).1| + |dualIndicator μ hP₃ g| := abs_sub _ _
          _ ≤ ε / 8 + ε / 32 := add_le_add h_f3 h_g3
          _ = 5 * ε / 32 := by ring
      rw [h_int_split (f_seq (k (r s))).1, h_int_split g]
      have h_rearr : (dualIndicator μ hP₁ (f_seq (k (r s))).1 + dualIndicator μ hP₂ (f_seq (k (r s))).1 +
            dualIndicator μ hP₃ (f_seq (k (r s))).1) -
          (dualIndicator μ hP₁ g + dualIndicator μ hP₂ g + dualIndicator μ hP₃ g) =
          (dualIndicator μ hP₂ (f_seq (k (r s))).1 - dualIndicator μ hP₂ g) +
          ((dualIndicator μ hP₁ (f_seq (k (r s))).1 - dualIndicator μ hP₁ g) +
            (dualIndicator μ hP₃ (f_seq (k (r s))).1 - dualIndicator μ hP₃ g)) := by ring
      rw [h_rearr]
      have h_tri := abs_add_le
        ((dualIndicator μ hP₂ (f_seq (k (r s))).1 - dualIndicator μ hP₂ g) +
          ((dualIndicator μ hP₁ (f_seq (k (r s))).1 - dualIndicator μ hP₁ g) +
            (dualIndicator μ hP₃ (f_seq (k (r s))).1 - dualIndicator μ hP₃ g)))
        (-((dualIndicator μ hP₁ (f_seq (k (r s))).1 - dualIndicator μ hP₁ g) +
          (dualIndicator μ hP₃ (f_seq (k (r s))).1 - dualIndicator μ hP₃ g)))
      have h_abs13 : |((dualIndicator μ hP₁ (f_seq (k (r s))).1 - dualIndicator μ hP₁ g) +
            (dualIndicator μ hP₃ (f_seq (k (r s))).1 - dualIndicator μ hP₃ g))| ≤ 6 * ε / 32 := by
        calc _ ≤ |dualIndicator μ hP₁ (f_seq (k (r s))).1 - dualIndicator μ hP₁ g| +
              |dualIndicator μ hP₃ (f_seq (k (r s))).1 - dualIndicator μ hP₃ g| := abs_add_le _ _
          _ ≤ ε / 32 + 5 * ε / 32 := add_le_add h₁ h₃
          _ = 6 * ε / 32 := by ring
      simp only [add_neg_cancel_right, abs_neg] at h_tri
      linarith
    have h_clust_A := hg_eval (dualIndicator μ hA_big_meas)
    have h_ball : Metric.ball (dualIndicator μ hA_big_meas g) (7 * ε / 32) ∈
        𝓝 (dualIndicator μ hA_big_meas g) := Metric.ball_mem_nhds _ (by positivity)
    have h_ev : { x | x ∉ Metric.ball (dualIndicator μ hA_big_meas g) (7 * ε / 32) } ∈
        map (fun s => dualIndicator μ hA_big_meas (f_seq (k (r s))).1) atTop := by
      rw [mem_map, mem_atTop_sets]
      refine ⟨S₀, fun s hs => ?_⟩
      simp only [mem_preimage, mem_ofPred_eq, Metric.mem_ball, Real.dist_eq, not_lt]
      exact h_diff_ge s hs
    have h_bot : (𝓝 (dualIndicator μ hA_big_meas g) ⊓
        map (fun s => dualIndicator μ hA_big_meas (f_seq (k (r s))).1) atTop) = ⊥ :=
      Filter.inf_eq_bot_iff.2 ⟨_, h_ball, _, h_ev, by ext x; simp⟩
    exact h_clust_A.ne h_bot
  refine ⟨h_unif, ?_⟩
  rw [iSup_lt_iff]
  refine ⟨ENNReal.ofReal (max C 0), ENNReal.ofReal_lt_top, fun f => ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f.1),
    ← ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn f.1)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← lp_norm_eq_integral_norm μ f.1]
  exact le_trans (hK_bdd f.1 f.2) (le_max_left C 0)

/-- Backward direction of the Dunford-Pettis theorem: every uniformly integrable subset of
`L¹(μ)` is relatively weakly compact. -/
theorem isRelativelyWeaklyCompact_of_uniformIntegrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {K : Set (Lp ℝ 1 μ)}
    (hK : IsUniformlyIntegrable μ K) : IsRelativelyWeaklyCompact K := by
  classical
  let S : Set (WeakSpace ℝ (Lp ℝ 1 μ)) := (toWeakSpace ℝ (Lp ℝ 1 μ)) '' K
  have hb : Bornology.IsBounded ((toWeakSpace ℝ (Lp ℝ 1 μ)) ⁻¹' S) := by
    have hpre : (toWeakSpace ℝ (Lp ℝ 1 μ)) ⁻¹' S = K :=
      Set.preimage_image_eq K (toWeakSpace ℝ (Lp ℝ 1 μ)).injective
    rw [hpre]
    obtain ⟨C_e, hC_e_lt, hC_e⟩ := iSup_lt_iff.1 hK.iSup_eLpNorm_lt
    refine isBounded_iff_forall_norm_le.2 ⟨C_e.toReal, fun f hf => ?_⟩
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono hC_e_lt.ne (hC_e ⟨f, hf⟩)
  refine NormedSpace.isCompact_closure_of_isBounded ℝ (Lp ℝ 1 μ) S hb ?_
  intro Φ hΦ
  -- Φ : WeakDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))
  let ν_fun : Set X → ℝ := fun s =>
    if hs : MeasurableSet s then Φ (dualIndicator μ hs) else 0
  have hν_empty : ν_fun ∅ = 0 := by
    simp only [ν_fun, MeasurableSet.empty, ↓reduceDIte]
    have h0 : dualIndicator μ MeasurableSet.empty = 0 := by
      ext f; simp [dualIndicator_apply]
    rw [h0, map_zero]
  have hν_small : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s : Set X, MeasurableSet s → μ s ≤ ENNReal.ofReal δ → |ν_fun s| ≤ ε := by
    intro ε hε
    rcases (unifIntegrable_iff'.1 hK.unifIntegrable) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε) with
      ⟨δ_e, hδ_e_pos, hδ_e⟩
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < δ_e := by
      by_cases htop : δ_e = ⊤
      · subst htop; exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
      · refine ⟨δ_e.toReal / 2, half_pos (ENNReal.toReal_pos hδ_e_pos.ne' htop), ?_⟩
        exact (ENNReal.ofReal_lt_iff_lt_toReal (half_pos (ENNReal.toReal_pos hδ_e_pos.ne' htop)).le htop).2
          (half_lt_self (ENNReal.toReal_pos hδ_e_pos.ne' htop))
    refine ⟨δ, hδ_pos, fun s hs hμs => ?_⟩
    simp only [ν_fun, hs, ↓reduceDIte]
    refine le_of_forall_pos_lt_add fun η hη => ?_
    let φ_s : StrongDual ℝ (Lp ℝ 1 μ) := dualIndicator μ hs
    let eval_s : WeakDual ℝ (StrongDual ℝ (Lp ℝ 1 μ)) → ℝ := fun Ψ => Ψ φ_s
    have hcont : Continuous eval_s := WeakDual.continuous_eval continuous_id φ_s
    have hball : Metric.ball (eval_s Φ) η ∈ 𝓝 (eval_s Φ) := Metric.ball_mem_nhds _ hη
    have hmem_nhds : eval_s ⁻¹' Metric.ball (eval_s Φ) η ∈ 𝓝 Φ := hcont.continuousAt.preimage_mem_nhds hball
    rcases mem_closure_iff_nhds.1 hΦ _ hmem_nhds with ⟨Ψ, hΨ_dist, _, ⟨f, hf, rfl⟩, rfl⟩
    have h_dist : |dualIndicator μ hs f - Φ φ_s| < η := by
      rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hΨ_dist
      exact hΨ_dist
    have hf_le : |dualIndicator μ hs f| ≤ ε := by
      have h1 := hδ_e ⟨f, hf⟩ s hs (hμs.trans hδ_lt.le)
      have he : eLpNorm (f : X → ℝ) 1 (μ.restrict s) =
          ENNReal.ofReal (∫ x in s, |(f : X → ℝ) x| ∂μ) := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f).restrict,
          ← ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn f).integrableOn]
        rfl
      rw [he] at h1
      have h2 := (ENNReal.ofReal_le_ofReal_iff hε.le).1 h1
      rw [dualIndicator_apply]
      have hni : |∫ x in s, (f : X → ℝ) x ∂μ| ≤ ∫ x in s, |(f : X → ℝ) x| ∂μ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => (f : X → ℝ) x)
      exact hni.trans h2
    calc |Φ φ_s|
        ≤ |Φ φ_s - dualIndicator μ hs f| + |dualIndicator μ hs f| := by
          simpa [sub_add_cancel] using abs_add_le
            (Φ φ_s - dualIndicator μ hs f) (dualIndicator μ hs f)
      _ = |dualIndicator μ hs f - Φ φ_s| + |dualIndicator μ hs f| := by
          rw [abs_sub_comm]
      _ < η + ε := add_lt_add_of_lt_of_le h_dist hf_le
      _ = ε + η := add_comm _ _
  have hν_fin_add : ∀ {s t : Set X}, MeasurableSet s → MeasurableSet t → Disjoint s t →
      ν_fun (s ∪ t) = ν_fun s + ν_fun t := by
    intro s t hs ht hd
    simp only [ν_fun, hs, ht, hs.union ht, ↓reduceDIte]
    have hsum : dualIndicator μ (hs.union ht) = dualIndicator μ hs + dualIndicator μ ht := by
      ext f
      change dualIndicator μ (hs.union ht) f = dualIndicator μ hs f + dualIndicator μ ht f
      rw [dualIndicator_apply, dualIndicator_apply, dualIndicator_apply]
      exact setIntegral_union hd ht (L1.integrable_coeFn f).integrableOn
        (L1.integrable_coeFn f).integrableOn
    rw [hsum, map_add]
  have hν_add : ∀ (f : ℕ → Set X), (∀ i, MeasurableSet (f i)) →
      Pairwise (fun i j => Disjoint (f i) (f j)) →
      HasSum (fun i => ν_fun (f i)) (ν_fun (⋃ i, f i)) := by
    intro f hf hdisj
    have hU : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
    have h_diff_eq : ∀ N : ℕ, ν_fun (⋃ i, f i) - ∑ i ∈ Finset.range N, ν_fun (f i) =
        ν_fun (⋃ i ≥ N, f i) := by
      intro N
      have h_split : (⋃ i, f i) = (⋃ i ∈ Finset.range N, f i) ∪ (⋃ i ≥ N, f i) := by
        ext x; simp only [mem_iUnion, mem_union, Finset.mem_range, exists_prop, ge_iff_le]
        constructor
        · rintro ⟨i, hi⟩
          by_cases h : i < N
          · exact Or.inl ⟨i, h, hi⟩
          · exact Or.inr ⟨i, le_of_not_gt h, hi⟩
        · rintro (⟨i, _, hi⟩ | ⟨i, _, hi⟩) <;> exact ⟨_, hi⟩
      have hd_split : Disjoint (⋃ i ∈ Finset.range N, f i) (⋃ i ≥ N, f i) :=
        disjoint_iUnion₂_left.2 fun i hi => disjoint_iUnion₂_right.2 fun j hj =>
          hdisj (by have := Finset.mem_range.1 hi; omega)
      have h_part : ν_fun (⋃ i ∈ Finset.range N, f i) = ∑ i ∈ Finset.range N, ν_fun (f i) := by
        clear h_split hd_split
        induction N with
        | zero => simp [hν_empty]
        | succ N ih =>
          rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
          have h_u : (⋃ i ∈ insert N (Finset.range N), f i) = f N ∪ ⋃ i ∈ Finset.range N, f i := by
            ext x; simp only [mem_iUnion, Finset.mem_insert, Finset.mem_range, mem_union]
            constructor
            · rintro ⟨i, rfl | hiN, hxi⟩
              · exact Or.inl hxi
              · exact Or.inr ⟨i, hiN, hxi⟩
            · rintro (hxN | ⟨i, hiN, hxi⟩)
              · exact ⟨N, Or.inl rfl, hxN⟩
              · exact ⟨i, Or.inr hiN, hxi⟩
          have hd_N : Disjoint (f N) (⋃ i ∈ Finset.range N, f i) :=
            disjoint_iUnion₂_right.2 fun i hi => hdisj (Finset.mem_range.1 hi).ne'
          rw [h_u, hν_fin_add (hf N) (Finset.measurableSet_biUnion _ fun i _ => hf i) hd_N, ih, add_comm]
      rw [h_split, hν_fin_add (Finset.measurableSet_biUnion _ fun i _ => hf i)
        (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hf _) hd_split, h_part]
      ring
    have h_tendsto : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, ν_fun (f i)) atTop (𝓝 (ν_fun (⋃ i, f i))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases hν_small (ε / 2) (by positivity) with ⟨δ, hδ_pos, hδ_le⟩
      have h_tail_dec : Tendsto (fun N : ℕ => μ (⋃ i ≥ N, f i)) atTop (𝓝 0) := by
        have h_inter : (⋂ N : ℕ, ⋃ i ≥ N, f i) = ∅ := by
          ext x; simp only [mem_iInter, mem_iUnion, mem_empty_iff_false, iff_false, not_forall,
            not_exists]
          by_cases hx : ∃ i, x ∈ f i
          · rcases hx with ⟨i, hxi⟩
            refine ⟨i + 1, fun j hj hxj => ?_⟩
            exact (hdisj (by omega : i ≠ j)).le_bot ⟨hxi, hxj⟩
          · push Not at hx
            exact ⟨0, fun j _ => hx j⟩
        have h_meas_iInter : μ (⋂ N, ⋃ i ≥ N, f i) = 0 := by rw [h_inter, measure_empty]
        rw [← h_meas_iInter]
        refine tendsto_measure_iInter_atTop (fun N => (MeasurableSet.iUnion fun i =>
          MeasurableSet.iUnion fun _ => hf i).nullMeasurableSet) ?_ ⟨0, measure_ne_top μ _⟩
        intro i j hij
        exact iUnion₂_subset fun k hk => subset_iUnion₂_of_subset k (le_trans hij hk) (Subset.rfl)
      have h_ev_small : ∀ᶠ N in atTop, μ (⋃ i ≥ N, f i) ≤ ENNReal.ofReal δ :=
        h_tail_dec.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hδ_pos))
      rcases h_ev_small.exists_forall_of_atTop with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, abs_sub_comm, h_diff_eq n]
      have h1 := hδ_le _ (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hf _) (hN n hn)
      linarith
    have h_summable : Summable (fun i => ν_fun (f i)) := by
      let Φ_s : StrongDual ℝ (Lp ℝ 1 μ) →L[ℝ] ℝ := Φ
      have h_abs_sum : Summable (fun i => |ν_fun (f i)|) := by
        refine summable_of_sum_range_le (fun _ => abs_nonneg _) (c := 2 * ‖Φ_s‖) fun n => ?_
        let F_pos := (Finset.range n).filter (fun i => 0 ≤ ν_fun (f i))
        let F_neg := (Finset.range n).filter (fun i => ν_fun (f i) < 0)
        have h_part_sum : ∀ F : Finset ℕ, ν_fun (⋃ i ∈ F, f i) = ∑ i ∈ F, ν_fun (f i) := by
          intro F
          induction F using Finset.induction_on with
          | empty => simp [hν_empty]
          | @insert a F ha ih =>
            rw [Finset.sum_insert ha]
            have h_u : (⋃ i ∈ insert a F, f i) = f a ∪ ⋃ i ∈ F, f i := by
              ext x; simp only [mem_iUnion, Finset.mem_insert, mem_union]
              constructor
              · rintro ⟨i, rfl | hiF, hxi⟩
                · exact Or.inl hxi
                · exact Or.inr ⟨i, hiF, hxi⟩
              · rintro (hxa | ⟨i, hiF, hxi⟩)
                · exact ⟨a, Or.inl rfl, hxa⟩
                · exact ⟨i, Or.inr hiF, hxi⟩
            have hd_a : Disjoint (f a) (⋃ i ∈ F, f i) :=
              disjoint_iUnion₂_right.2 fun i hi => hdisj (fun h => ha (h ▸ hi))
            rw [h_u, hν_fin_add (hf a) (Finset.measurableSet_biUnion _ fun i _ => hf i) hd_a, ih]
        have h_bd : ∀ F : Finset ℕ, |∑ i ∈ F, ν_fun (f i)| ≤ ‖Φ_s‖ := by
          intro F
          rw [← h_part_sum F]
          have hFm : MeasurableSet (⋃ i ∈ F, f i) := Finset.measurableSet_biUnion _ fun i _ => hf i
          simp only [ν_fun, hFm, ↓reduceDIte]
          calc |Φ (dualIndicator μ hFm)|
              = ‖Φ_s (dualIndicator μ hFm)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖Φ_s‖ * ‖dualIndicator μ hFm‖ := Φ_s.le_opNorm _
            _ ≤ ‖Φ_s‖ * 1 := mul_le_mul_of_nonneg_left (dualIndicator_norm_le μ hFm) (norm_nonneg Φ_s)
            _ = ‖Φ_s‖ := mul_one _
        have h_pos : ∑ i ∈ F_pos, |ν_fun (f i)| = ∑ i ∈ F_pos, ν_fun (f i) :=
          Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.1 hi).2
        have h_neg : ∑ i ∈ F_neg, |ν_fun (f i)| = - ∑ i ∈ F_neg, ν_fun (f i) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i hi => abs_of_neg (Finset.mem_filter.1 hi).2
        have h_split_F : ∑ i ∈ Finset.range n, |ν_fun (f i)| =
            (∑ i ∈ F_pos, |ν_fun (f i)|) + ∑ i ∈ F_neg, |ν_fun (f i)| := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i => 0 ≤ ν_fun (f i))]
          congr 2; ext i; simp [F_neg]
        rw [h_split_F, h_pos, h_neg]
        linarith [le_abs_self (∑ i ∈ F_pos, ν_fun (f i)), neg_le_abs (∑ i ∈ F_neg, ν_fun (f i)),
          h_bd F_pos, h_bd F_neg]
      exact h_abs_sum.of_abs
    exact h_summable.hasSum_iff_tendsto_nat.2 h_tendsto
  let ν : SignedMeasure X :=
    { measureOf' := ν_fun
      empty' := hν_empty
      not_measurable' := fun _ hs => by simp [ν_fun, hs]
      m_iUnion' := hν_add }
  have hν_ac : ν ≪ᵥ μ.toENNRealVectorMeasure := by
    intro s hμs
    by_cases hs : MeasurableSet s
    · have hμs0 : μ s = 0 := by simpa [hs] using hμs
      by_contra hne
      have hpos : 0 < |ν s| / 2 := by positivity
      rcases hν_small (|ν s| / 2) hpos with ⟨δ, _, hδ_le⟩
      have hle : |ν_fun s| ≤ |ν s| / 2 := hδ_le s hs (by rw [hμs0]; positivity)
      have h_eq : ν s = ν_fun s := rfl
      rw [← h_eq] at hle
      linarith [abs_pos.2 hne]
    · simp [ν, ν_fun, hs]
  let g_fun : X → ℝ := ν.rnDeriv μ
  have hint_g : Integrable g_fun μ := ν.integrable_rnDeriv μ
  let g : Lp ℝ 1 μ := (memLp_one_iff_integrable.2 hint_g).toLp g_fun
  have hg_ae : (g : X → ℝ) =ᵐ[μ] g_fun := MemLp.coeFn_toLp _
  have h_eq_ind : ∀ {s : Set X} (hs : MeasurableSet s),
      Φ (dualIndicator μ hs) = dualIndicator μ hs g := by
    intro s hs
    have h1 : (μ.withDensityᵥ g_fun) s = ν s := by rw [ν.withDensityᵥ_rnDeriv_eq μ hν_ac]
    rw [withDensityᵥ_apply hint_g hs] at h1
    have h2 : ∫ x in s, g_fun x ∂μ = ∫ x in s, (g : X → ℝ) x ∂μ :=
      integral_congr_ae (ae_restrict_of_ae hg_ae.symm)
    rw [dualIndicator_apply, ← h2, h1]
    simp [ν, ν_fun, hs]
  refine ⟨toWeakSpace ℝ (Lp ℝ 1 μ) g, ?_⟩
  refine DFunLike.ext _ _ fun φ => ?_
  change φ g = Φ φ
  obtain ⟨h, hm_h, hae_h, hφ_eq⟩ := dual_representation μ φ
  let Φ_s : StrongDual ℝ (Lp ℝ 1 μ) →L[ℝ] ℝ := Φ
  let eval_g : StrongDual ℝ (Lp ℝ 1 μ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun ψ => ψ g
        map_add' := fun ψ₁ ψ₂ => rfl
        map_smul' := fun c ψ => rfl }
      ‖g‖
      (fun ψ => by rw [mul_comm]; exact ψ.le_opNorm g)
  have h_approx : ∀ n : ℕ, 0 < n → ∃ φ_n : StrongDual ℝ (Lp ℝ 1 μ),
      Φ_s φ_n = eval_g φ_n ∧ ‖φ - φ_n‖ ≤ 1 / (n : ℝ) := by
    intro n hn
    let M : ℤ := Int.ceil ((n : ℝ) * ‖φ‖) + 1
    let s_k : ℤ → Set X := fun k => { x | |h x| ≤ ‖φ‖ ∧ Int.floor ((n : ℝ) * h x) = k }
    have hs_k : ∀ k, MeasurableSet (s_k k) := fun k =>
      (measurableSet_le (continuous_abs.measurable.comp hm_h) measurable_const).inter
        ((Measurable.comp Int.measurable_floor (measurable_const.mul hm_h)) (measurableSet_singleton k))
    let φ_n : StrongDual ℝ (Lp ℝ 1 μ) :=
      ∑ k ∈ Finset.Icc (-M) M, ((k : ℝ) / n) • dualIndicator μ (hs_k k)
    refine ⟨φ_n, ?_, ?_⟩
    · simp only [φ_n, map_sum, map_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      exact h_eq_ind (hs_k k)
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
      have h_phi_n_eval : φ_n f =
          ∫ x, (∑ k ∈ Finset.Icc (-M) M, ((k : ℝ) / n) * (s_k k).indicator (fun _ => (1 : ℝ)) x) *
            (f : X → ℝ) x ∂μ := by
        simp only [φ_n, sum_apply, smul_apply, smul_eq_mul, dualIndicator_apply]
        have h_term : ∀ k : ℤ, ((k : ℝ) / n) * ∫ x in s_k k, (f : X → ℝ) x ∂μ =
            ∫ x, (((k : ℝ) / n) * (s_k k).indicator (fun _ => (1 : ℝ)) x) * (f : X → ℝ) x ∂μ := by
          intro k
          rw [← integral_indicator (hs_k k), ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          simp only [indicator_apply]; split_ifs <;> ring
        simp_rw [h_term]
        rw [← integral_finsetSum]
        · refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          rw [Finset.sum_mul]
        · intro k _
          have hint_ind : Integrable (fun x => (s_k k).indicator (fun _ => (1 : ℝ)) x * (f : X → ℝ) x) μ := by
            have h_ind_eq : (fun x => (s_k k).indicator (fun _ => (1 : ℝ)) x * (f : X → ℝ) x) =
                (s_k k).indicator (fun x => (f : X → ℝ) x) := by
              ext x; simp [indicator_apply]
            rw [h_ind_eq]
            exact ((L1.integrable_coeFn f).integrableOn).integrable_indicator (hs_k k)
          have h_eq : (fun x => ((k : ℝ) / n * (s_k k).indicator (fun _ => (1 : ℝ)) x) * (f : X → ℝ) x) =
              fun x => ((k : ℝ) / n) * ((s_k k).indicator (fun _ => (1 : ℝ)) x * (f : X → ℝ) x) := by
            ext x; ring
          rw [h_eq]
          exact hint_ind.const_mul _
      rw [sub_apply, hφ_eq f, h_phi_n_eval, ← integral_sub]
      · have hnorm : ‖f‖ = ∫ x, ‖(f : X → ℝ) x‖ ∂μ := by
          rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm,
            ← ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn f),
            ENNReal.toReal_ofReal (integral_nonneg (fun x => norm_nonneg ((f : X → ℝ) x)))]
          exact Lp.aestronglyMeasurable f
        calc ‖∫ x, (h x * (f : X → ℝ) x -
              (∑ k ∈ Finset.Icc (-M) M, ((k : ℝ) / n) * (s_k k).indicator (fun _ => (1 : ℝ)) x) *
                (f : X → ℝ) x) ∂μ‖
            ≤ ∫ x, ‖h x * (f : X → ℝ) x -
              (∑ k ∈ Finset.Icc (-M) M, ((k : ℝ) / n) * (s_k k).indicator (fun _ => (1 : ℝ)) x) *
                (f : X → ℝ) x‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ x, (1 / (n : ℝ)) * ‖(f : X → ℝ) x‖ ∂μ := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                ((L1.integrable_coeFn f).norm.const_mul _) ?_
              filter_upwards [hae_h] with x hx
              have h_sub : h x * (f : X → ℝ) x -
                  (∑ k ∈ Finset.Icc (-M) M, ((k : ℝ) / n) * (s_k k).indicator (fun _ => (1 : ℝ)) x) *
                    (f : X → ℝ) x =
                  (h x - ∑ k ∈ Finset.Icc (-M) M,
                    ((k : ℝ) / n) * (s_k k).indicator (fun _ => (1 : ℝ)) x) * (f : X → ℝ) x := by ring
              rw [h_sub, norm_mul]
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              let k₀ := Int.floor ((n : ℝ) * h x)
              have hk₀_mem : k₀ ∈ Finset.Icc (-M) M := by
                rw [Finset.mem_Icc]
                have h_abs : |(n : ℝ) * h x| ≤ (n : ℝ) * ‖φ‖ := by
                  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
                  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)
                have h1 : -((n : ℝ) * ‖φ‖) ≤ (n : ℝ) * h x := (abs_le.1 h_abs).1
                have h2 : (n : ℝ) * h x ≤ (n : ℝ) * ‖φ‖ := (abs_le.1 h_abs).2
                constructor
                · have : (-M : ℝ) ≤ (k₀ : ℝ) := by
                    have hfl := Int.lt_floor_add_one ((n : ℝ) * h x)
                    have hce := Int.le_ceil ((n : ℝ) * ‖φ‖)
                    push_cast [M]
                    linarith
                  exact_mod_cast this
                · have : (k₀ : ℝ) ≤ (M : ℝ) := by
                    have hfl := Int.floor_le ((n : ℝ) * h x)
                    have hce := Int.le_ceil ((n : ℝ) * ‖φ‖)
                    push_cast [M]
                    linarith
                  exact_mod_cast this
              have hsum_eq : ∑ k ∈ Finset.Icc (-M) M,
                  ((k : ℝ) / n) * (s_k k).indicator (fun _ => (1 : ℝ)) x = (k₀ : ℝ) / n := by
                rw [Finset.sum_eq_single k₀]
                · rw [indicator_of_mem (show x ∈ s_k k₀ from ⟨hx, rfl⟩), mul_one]
                · intro k _ hkk₀
                  rw [indicator_of_notMem (fun (hk : x ∈ s_k k) => hkk₀ hk.2.symm), mul_zero]
                · intro hnot; exact absurd hk₀_mem hnot
              rw [hsum_eq, Real.norm_eq_abs, abs_le]
              have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
              have hfl1 : (k₀ : ℝ) ≤ (n : ℝ) * h x := Int.floor_le _
              have hfl2 : (n : ℝ) * h x < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
              have h1 : (k₀ : ℝ) / n ≤ h x := (div_le_iff₀ hn_pos).2 (by linarith)
              have h2 : h x < ((k₀ : ℝ) + 1) / n := (lt_div_iff₀ hn_pos).2 (by linarith)
              rw [add_div] at h2
              constructor <;> linarith
          _ = (1 / (n : ℝ)) * ‖f‖ := by rw [integral_const_mul, ← hnorm]
      · refine (L1.integrable_coeFn f).norm.const_mul ‖φ‖ |>.mono'
          (hm_h.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
        filter_upwards [hae_h] with x hx
        simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      · have hint_sum : ∀ S : Finset ℤ,
            Integrable (fun x => (∑ k ∈ S, ((k : ℝ) / n) * (s_k k).indicator (fun _ => (1 : ℝ)) x) *
              (f : X → ℝ) x) μ := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih =>
            have hint_a : Integrable (fun x => ((a : ℝ) / n * (s_k a).indicator (fun _ => (1 : ℝ)) x) *
                (f : X → ℝ) x) μ := by
              have hint_ind : Integrable (fun x => (s_k a).indicator (fun _ => (1 : ℝ)) x * (f : X → ℝ) x) μ := by
                have h_ind_eq : (fun x => (s_k a).indicator (fun _ => (1 : ℝ)) x * (f : X → ℝ) x) =
                    (s_k a).indicator (fun x => (f : X → ℝ) x) := by
                  ext x; simp [indicator_apply]
                rw [h_ind_eq]
                exact ((L1.integrable_coeFn f).integrableOn).integrable_indicator (hs_k a)
              have h_eq : (fun x => ((a : ℝ) / n * (s_k a).indicator (fun _ => (1 : ℝ)) x) * (f : X → ℝ) x) =
                  fun x => ((a : ℝ) / n) * ((s_k a).indicator (fun _ => (1 : ℝ)) x * (f : X → ℝ) x) := by
                ext x; ring
              rw [h_eq]
              exact hint_ind.const_mul _
            have h_eq : (fun x => (∑ k ∈ insert a S, ((k : ℝ) / n) * (s_k k).indicator (fun _ => (1 : ℝ)) x) *
                (f : X → ℝ) x) = fun x =>
                (((a : ℝ) / n * (s_k a).indicator (fun _ => (1 : ℝ)) x) * (f : X → ℝ) x) +
                ((∑ k ∈ S, ((k : ℝ) / n) * (s_k k).indicator (fun _ => (1 : ℝ)) x) * (f : X → ℝ) x) := by
              ext x; rw [Finset.sum_insert ha, add_mul]
            rw [h_eq]
            exact hint_a.add ih
        exact hint_sum _
  have h_tend : Tendsto (fun n : ℕ => if hn : 0 < n then (h_approx n hn).choose else 0) atTop (𝓝 φ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N + 1, fun n hn => ?_⟩
    have hn_pos : 0 < n := by omega
    simp only [hn_pos, ↓reduceDIte]
    rw [dist_comm, dist_eq_norm]
    have hle := (h_approx n hn_pos).choose_spec.2
    have hlt : 1 / (n : ℝ) < ε := by
      calc 1 / (n : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
            gcongr; exact_mod_cast hn
        _ < ε := hN
    exact lt_of_le_of_lt hle hlt
  have h1 : Tendsto (fun n : ℕ => Φ_s (if hn : 0 < n then (h_approx n hn).choose else 0)) atTop (𝓝 (Φ_s φ)) :=
    Φ_s.continuous.continuousAt.tendsto.comp h_tend
  have h2 : Tendsto (fun n : ℕ => eval_g (if hn : 0 < n then (h_approx n hn).choose else 0)) atTop (𝓝 (eval_g φ)) :=
    eval_g.continuous.continuousAt.tendsto.comp h_tend
  have h_ev_eq : ∀ᶠ n in atTop,
      Φ_s (if hn : 0 < n then (h_approx n hn).choose else 0) =
      eval_g (if hn : 0 < n then (h_approx n hn).choose else 0) := by
    rw [eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    simp only [show 0 < n by omega, ↓reduceDIte]
    exact (h_approx n (by omega)).choose_spec.1
  exact (tendsto_nhds_unique_of_frequently_eq h1 h2 h_ev_eq.frequently).symm

/-- **Dunford-Pettis theorem** (`Q1530275`): for a finite measure space `(X, μ)`, a subset
`K ⊆ L¹(μ)` is uniformly integrable if and only if it is relatively weakly compact. -/
theorem dunford_pettis {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {K : Set (Lp ℝ 1 μ)} :
    IsUniformlyIntegrable μ K ↔ IsRelativelyWeaklyCompact K :=
  ⟨isRelativelyWeaklyCompact_of_uniformIntegrable μ, uniformIntegrable_of_isRelativelyWeaklyCompact μ⟩

end DunfordPettis
