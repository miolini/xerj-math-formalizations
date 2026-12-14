/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Choquet-Bishop-de Leeuw Representation Theorem

This file formalizes the Choquet-Bishop-de Leeuw representation theorem for compact convex sets
`K` in a locally convex Hausdorff topological vector space `E` over `ℝ`:
* `ChoquetRepresentation.HasBarycenter`: a probability measure `μ` on `K` represents `x₀ ∈ K`
  when `∫ x, φ x ∂μ = φ x₀` for every continuous linear functional `φ : E →L[ℝ] ℝ`.
* `ChoquetRepresentation.ChoquetLe` and `ChoquetRepresentation.IsChoquetMaximal`: the Choquet
  dilation preorder on `ProbabilityMeasure K` and maximality.
* `ChoquetRepresentation.exists_choquetMaximal`: every `x₀ ∈ K` is the barycenter of a
  Choquet-maximal probability measure `μ` on `K` (via Prokhorov compactness and Zorn's lemma).
* `ChoquetRepresentation.upperEnvelope`: the concave upper envelope `f̂` of `f ∈ C(K, ℝ)`.
* `ChoquetRepresentation.choquetMaximal_upperEnvelope_eq`: for a Choquet-maximal measure `μ`,
  `∫ f dμ = ∫ f̂ dμ` for every continuous convex `f ∈ C(K, ℝ)` (via Hahn-Banach and
  Riesz-Markov-Kakutani).
* `ChoquetRepresentation.mem_extremePoints_iff_forall_upperEnvelope_eq`: characterization of
  `extremePoints ℝ K` as the intersection of coincidence sets `{x | f x = f̂ x}`.
* `ChoquetRepresentation.choquet_metrizable`: in the metrizable (second-countable) case,
  every Choquet-maximal probability measure is supported on `extremePoints ℝ K`.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped CompactlySupported

namespace ChoquetRepresentation

section Definitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [MeasurableSpace E]

/-- A probability measure `μ` on `K ⊆ E` has barycenter `x₀` if `∫ x, φ x ∂μ = φ x₀` for
every continuous linear functional `φ : E →L[ℝ] ℝ`. -/
def HasBarycenter (K : Set E) (μ : ProbabilityMeasure K) (x₀ : E) : Prop :=
  ∀ φ : E →L[ℝ] ℝ, ∫ x : K, φ x ∂μ = φ x₀

/-- A continuous function `f : C(K, ℝ)` is convex on the convex set `K`. -/
def IsConvexOnK {K : Set E} (hK : Convex ℝ K) (f : C(K, ℝ)) : Prop :=
  ∀ (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
    f ⟨a • (x : E) + b • (y : E), hK x.2 y.2 ha hb hab⟩ ≤ a * f x + b * f y

/-- A continuous function `g : C(K, ℝ)` is concave on the convex set `K`. -/
def IsConcaveOnK {K : Set E} (hK : Convex ℝ K) (g : C(K, ℝ)) : Prop :=
  IsConvexOnK hK (-g)

/-- The Choquet preorder on `ProbabilityMeasure K`: `μ ≼ ν` if `∫ f dμ ≤ ∫ f dν` for all
continuous convex `f : C(K, ℝ)`. -/
def ChoquetLe {K : Set E} (hK : Convex ℝ K) (μ ν : ProbabilityMeasure K) : Prop :=
  ∀ f : C(K, ℝ), IsConvexOnK hK f → ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν

/-- A probability measure `μ` on `K` is Choquet-maximal if `μ ≼ ν` implies `ν ≼ μ`. -/
def IsChoquetMaximal {K : Set E} (hK : Convex ℝ K) (μ : ProbabilityMeasure K) : Prop :=
  ∀ ν : ProbabilityMeasure K, ChoquetLe hK μ ν → ChoquetLe hK ν μ

/-- The concave upper envelope `f̂` of `f : C(K, ℝ)` on `K`. -/
noncomputable def upperEnvelope {K : Set E} (hK : Convex ℝ K) (f : C(K, ℝ)) (x : K) : ℝ :=
  sInf { r : ℝ | ∃ (g : C(K, ℝ)), IsConcaveOnK hK g ∧ (∀ y : K, f y ≤ g y) ∧ g x = r }

end Definitions

section MaximalExistence

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
private lemma choquetLe_refl {K : Set E} (hK : Convex ℝ K) (μ : ProbabilityMeasure K) :
    ChoquetLe hK μ μ := fun _ _ => le_rfl

omit [BorelSpace E] in
private lemma choquetLe_trans {K : Set E} (hK : Convex ℝ K)
    {μ ν ρ : ProbabilityMeasure K} (h₁ : ChoquetLe hK μ ν) (h₂ : ChoquetLe hK ν ρ) :
    ChoquetLe hK μ ρ := fun f hf => (h₁ f hf).trans (h₂ f hf)

omit [BorelSpace E] in
private lemma hasBarycenter_of_choquetLe {K : Set E} (hK : Convex ℝ K)
    {μ ν : ProbabilityMeasure K} {x₀ : E} (hμ : HasBarycenter K μ x₀)
    (hμν : ChoquetLe hK μ ν) : HasBarycenter K ν x₀ := by
  intro φ
  let f : C(K, ℝ) := ⟨fun x => φ x, φ.continuous.comp continuous_subtypeVal⟩
  have hf_conv : IsConvexOnK hK f := by
    intro x y a b _ _ _
    simp only [f, ContinuousMap.coe_mk, map_add, map_smul, smul_eq_mul, le_refl]
  have hnf_conv : IsConvexOnK hK (-f) := by
    intro x y a b _ _ _
    simp only [f, FunLike.coe_neg, Pi.neg_apply, ContinuousMap.coe_mk,
      map_add, map_smul, smul_eq_mul]
    linarith
  have h1 : ∫ x : K, f x ∂μ ≤ ∫ x : K, f x ∂ν := hμν f hf_conv
  have h2 : ∫ x : K, (-f) x ∂μ ≤ ∫ x : K, (-f) x ∂ν := hμν (-f) hnf_conv
  have h2' : ∫ x : K, f x ∂ν ≤ ∫ x : K, f x ∂μ := by
    simpa [FunLike.coe_neg, integral_neg] using h2
  have h_eq : ∫ x : K, φ x ∂ν = ∫ x : K, φ x ∂μ := le_antisymm h2' h1
  rw [h_eq, hμ φ]

private lemma dirac_hasBarycenter {K : Set E} (x₀ : E) (hx₀ : x₀ ∈ K) :
    HasBarycenter K ⟨Measure.dirac ⟨x₀, hx₀⟩, Measure.dirac.isProbabilityMeasure⟩ x₀ := by
  intro φ
  rw [ProbabilityMeasure.coe_mk]
  exact integral_dirac' (fun x : K => φ x) ⟨x₀, hx₀⟩
    (φ.continuous.comp continuous_subtypeVal).stronglyMeasurable

private lemma isClosed_hasBarycenter {K : Set E} (hK_comp : IsCompact K) (x₀ : E) :
    IsClosed {μ : ProbabilityMeasure K | HasBarycenter K μ x₀} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have h_eq : {μ : ProbabilityMeasure K | HasBarycenter K μ x₀} =
      ⋂ φ : E →L[ℝ] ℝ, {μ : ProbabilityMeasure K | ∫ x : K, φ x ∂μ = φ x₀} := by
    ext μ; simp [HasBarycenter]
  rw [h_eq]
  refine isClosed_iInter fun φ => ?_
  let f : C(K, ℝ) := ⟨fun x => φ x, φ.continuous.comp continuous_subtypeVal⟩
  have h_cont : Continuous (fun μ : ProbabilityMeasure K => ∫ x : K, f x ∂μ) :=
    ProbabilityMeasure.continuous_integral_of_compactSpace f
  exact isClosed_singleton.preimage h_cont

private lemma isClosed_choquetLe {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (μ : ProbabilityMeasure K) :
    IsClosed {ν : ProbabilityMeasure K | ChoquetLe hK_conv μ ν} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have h_eq : {ν : ProbabilityMeasure K | ChoquetLe hK_conv μ ν} =
      ⋂ (f : C(K, ℝ)) (_ : IsConvexOnK hK_conv f),
        {ν : ProbabilityMeasure K | ∫ x : K, f x ∂μ ≤ ∫ x : K, f x ∂ν} := by
    ext ν; simp [ChoquetLe]
  rw [h_eq]
  refine isClosed_iInter fun f => isClosed_iInter fun _ => ?_
  have h_cont : Continuous (fun ν : ProbabilityMeasure K => ∫ x : K, f x ∂ν) :=
    ProbabilityMeasure.continuous_integral_of_compactSpace f
  exact isClosed_Ici.preimage h_cont

/-- **Existence of Choquet-maximal representing measures**: for any compact convex set `K ⊆ E`
and `x₀ ∈ K`, there exists a Choquet-maximal probability measure `μ` on `K` with barycenter `x₀`. -/
theorem exists_choquetMaximal [T2Space E] {K : Set E} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ μ : ProbabilityMeasure K, HasBarycenter K μ x₀ ∧ IsChoquetMaximal hK_conv μ := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let S : Set (ProbabilityMeasure K) := {μ | HasBarycenter K μ x₀}
  have hS_closed : IsClosed S := isClosed_hasBarycenter hK_comp x₀
  let μ₀ : S := ⟨⟨Measure.dirac ⟨x₀, hx₀⟩, Measure.dirac.isProbabilityMeasure⟩,
    dirac_hasBarycenter x₀ hx₀⟩
  let _ : Preorder (ProbabilityMeasure K) :=
    { le := ChoquetLe hK_conv
      le_refl := choquetLe_refl hK_conv
      le_trans := fun _ _ _ => choquetLe_trans hK_conv }
  have h_zorn : ∃ m ∈ S, ∀ a ∈ S, ChoquetLe hK_conv m a → ChoquetLe hK_conv a m := by
    refine zorn_le₀ S (fun C hCS hC_chain => ?_)
    by_cases hC_ne : C.Nonempty
    · let F : C → Set (ProbabilityMeasure K) := fun c =>
        S ∩ {ν | ChoquetLe hK_conv c.1 ν}
      have hF_closed : ∀ c : C, IsClosed (F c) := fun c =>
        hS_closed.inter (isClosed_choquetLe hK_comp hK_conv c.1)
      have hF_fip : ∀ t : Finset C, (⋂ c ∈ t, F c).Nonempty := by
        intro t
        by_cases ht : t.Nonempty
        · have h_max : ∃ c₀ ∈ t, ∀ c ∈ t, ChoquetLe hK_conv c.1 c₀.1 := by
            induction t using Finset.induction_on with
            | empty => simp at ht
            | @insert a s has ih =>
              by_cases hs : s.Nonempty
              · obtain ⟨c₀, hc₀_mem, hc₀_max⟩ := ih hs
                by_cases hac : ChoquetLe hK_conv a.1 c₀.1
                · refine ⟨c₀, Finset.mem_insert_of_mem hc₀_mem, fun c hc => ?_⟩
                  rcases Finset.mem_insert.mp hc with rfl | hc'
                  · exact hac
                  · exact hc₀_max c hc'
                · have hca : ChoquetLe hK_conv c₀.1 a.1 := by
                    rcases eq_or_ne a.1 c₀.1 with h_eq | h_ne
                    · rw [h_eq]; exact choquetLe_refl hK_conv c₀.1
                    · exact (hC_chain a.2 c₀.2 h_ne).resolve_left hac
                  refine ⟨a, Finset.mem_insert_self a s, fun c hc => ?_⟩
                  rcases Finset.mem_insert.mp hc with rfl | hc'
                  · exact choquetLe_refl hK_conv c.1
                  · exact choquetLe_trans hK_conv (hc₀_max c hc') hca
              · rw [Finset.not_nonempty_iff_eq_empty] at hs
                subst hs
                exact ⟨a, Finset.mem_singleton_self a, fun c hc => by
                  rw [Finset.mem_singleton.mp hc]; exact choquetLe_refl hK_conv a.1⟩
          obtain ⟨c₀, _, hc₀_max⟩ := h_max
          refine ⟨c₀.1, Set.mem_iInter₂.mpr fun c hc => ⟨hCS c₀.2, hc₀_max c hc⟩⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at ht
          subst ht
          exact ⟨μ₀.1, by simp⟩
      obtain ⟨μ_ub, _, hμ_ub⟩ := isCompact_univ.inter_iInter_nonempty F hF_closed fun t => by
        simpa using hF_fip t
      obtain ⟨c_any, hc_any⟩ := hC_ne
      have hμ_in_S : μ_ub ∈ S := (Set.mem_iInter.mp hμ_ub ⟨c_any, hc_any⟩).1
      exact ⟨μ_ub, hμ_in_S, fun c hc => (Set.mem_iInter.mp hμ_ub ⟨c, hc⟩).2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hC_ne
      subst hC_ne
      exact ⟨μ₀.1, μ₀.2, fun c hc => False.elim hc⟩
  obtain ⟨m, hm_S, hm_max⟩ := h_zorn
  refine ⟨m, hm_S, fun ν hμν => ?_⟩
  have hν_bary : HasBarycenter K ν x₀ := hasBarycenter_of_choquetLe hK_conv hm_S hμν
  exact hm_max ν hν_bary hμν

end MaximalExistence

section UpperEnvelope

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isConcaveOnK_const {K : Set E} (hK : Convex ℝ K) (c : ℝ) :
    IsConcaveOnK hK (ContinuousMap.const K c) := by
  intro x y a b _ _ hab
  simp only [FunLike.coe_neg, Pi.neg_apply, ContinuousMap.const_apply]
  rw [← add_mul, hab, one_mul]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isConcaveOnK_add {K : Set E} (hK : Convex ℝ K) {g₁ g₂ : C(K, ℝ)}
    (hg₁ : IsConcaveOnK hK g₁) (hg₂ : IsConcaveOnK hK g₂) :
    IsConcaveOnK hK (g₁ + g₂) := by
  intro x y a b ha hb hab
  have h1 := hg₁ x y a b ha hb hab
  have h2 := hg₂ x y a b ha hb hab
  simp only [FunLike.coe_neg, Pi.neg_apply, FunLike.coe_add, Pi.add_apply] at h1 h2 ⊢
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isConcaveOnK_smul {K : Set E} (hK : Convex ℝ K) {g : C(K, ℝ)}
    (hg : IsConcaveOnK hK g) {c : ℝ} (hc : 0 ≤ c) :
    IsConcaveOnK hK (c • g) := by
  intro x y a b ha hb hab
  have h1 := hg x y a b ha hb hab
  simp only [FunLike.coe_neg, Pi.neg_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  nlinarith

omit [MeasurableSpace E] [BorelSpace E] in
private lemma upperEnvelope_bddBelow {K : Set E} (hK : Convex ℝ K) (f : C(K, ℝ)) (x : K) :
    BddBelow { r : ℝ | ∃ (g : C(K, ℝ)), IsConcaveOnK hK g ∧ (∀ y : K, f y ≤ g y) ∧ g x = r } :=
  ⟨f x, fun _ ⟨_g, _, hfg, hgx⟩ => hgx ▸ hfg x⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma upperEnvelope_nonempty {K : Set E} (hK_comp : IsCompact K) (hK : Convex ℝ K)
    (f : C(K, ℝ)) (x : K) :
    { r : ℝ | ∃ (g : C(K, ℝ)), IsConcaveOnK hK g ∧ (∀ y : K, f y ≤ g y) ∧ g x = r }.Nonempty := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  exact ⟨‖f‖, ContinuousMap.const K ‖f‖, isConcaveOnK_const hK ‖f‖, fun y =>
    (le_abs_self (f y)).trans (ContinuousMap.norm_coe_le_norm f y), rfl⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma le_upperEnvelope {K : Set E} (hK_comp : IsCompact K) (hK : Convex ℝ K)
    (f : C(K, ℝ)) (x : K) : f x ≤ upperEnvelope hK f x :=
  le_csInf (upperEnvelope_nonempty hK_comp hK f x) fun _ ⟨_g, _, hfg, hgx⟩ => hgx ▸ hfg x

omit [MeasurableSpace E] [BorelSpace E] in
private lemma upperEnvelope_le_of_concave {K : Set E} (hK : Convex ℝ K)
    {f g : C(K, ℝ)} (hg : IsConcaveOnK hK g) (hfg : ∀ y : K, f y ≤ g y) (x : K) :
    upperEnvelope hK f x ≤ g x :=
  csInf_le (upperEnvelope_bddBelow hK f x) ⟨g, hg, hfg, rfl⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma upperEnvelope_neg_of_convex {K : Set E} (hK_comp : IsCompact K) (hK : Convex ℝ K)
    {f : C(K, ℝ)} (hf : IsConvexOnK hK f) (x : K) :
    upperEnvelope hK (-f) x = -f x :=
  le_antisymm (upperEnvelope_le_of_concave hK (by simpa [IsConcaveOnK] using hf) (fun _ => le_rfl) x)
    (le_upperEnvelope hK_comp hK (-f) x)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma upperEnvelope_add_le {K : Set E} (hK_comp : IsCompact K) (hK : Convex ℝ K)
    (f₁ f₂ : C(K, ℝ)) (x : K) :
    upperEnvelope hK (f₁ + f₂) x ≤ upperEnvelope hK f₁ x + upperEnvelope hK f₂ x := by
  have h1 : ∀ r₁ ∈ { r : ℝ | ∃ g, IsConcaveOnK hK g ∧ (∀ y, f₁ y ≤ g y) ∧ g x = r },
      ∀ r₂ ∈ { r : ℝ | ∃ g, IsConcaveOnK hK g ∧ (∀ y, f₂ y ≤ g y) ∧ g x = r },
      upperEnvelope hK (f₁ + f₂) x ≤ r₁ + r₂ := by
    rintro r₁ ⟨g₁, hg₁, hfg₁, rfl⟩ r₂ ⟨g₂, hg₂, hfg₂, rfl⟩
    exact upperEnvelope_le_of_concave hK (isConcaveOnK_add hK hg₁ hg₂)
      (fun y => add_le_add (hfg₁ y) (hfg₂ y)) x
  have h2 : ∀ r₁ ∈ { r : ℝ | ∃ g, IsConcaveOnK hK g ∧ (∀ y, f₁ y ≤ g y) ∧ g x = r },
      upperEnvelope hK (f₁ + f₂) x - r₁ ≤ upperEnvelope hK f₂ x := by
    intro r₁ hr₁
    refine le_csInf (upperEnvelope_nonempty hK_comp hK f₂ x) fun r₂ hr₂ => ?_
    linarith [h1 r₁ hr₁ r₂ hr₂]
  have h3 : upperEnvelope hK (f₁ + f₂) x - upperEnvelope hK f₂ x ≤ upperEnvelope hK f₁ x :=
    le_csInf (upperEnvelope_nonempty hK_comp hK f₁ x) fun r₁ hr₁ => by linarith [h2 r₁ hr₁]
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private lemma upperEnvelope_smul {K : Set E} (hK_comp : IsCompact K) (hK : Convex ℝ K)
    (f : C(K, ℝ)) {c : ℝ} (hc : 0 < c) (x : K) :
    upperEnvelope hK (c • f) x = c * upperEnvelope hK f x := by
  refine le_antisymm ?_ ?_
  · have h1 : ∀ r ∈ { r : ℝ | ∃ g, IsConcaveOnK hK g ∧ (∀ y, f y ≤ g y) ∧ g x = r },
        upperEnvelope hK (c • f) x / c ≤ r := by
      rintro r ⟨g, hg, hfg, rfl⟩
      rw [div_le_iff₀ hc]
      have h_le : ∀ y : K, (c • f) y ≤ (c • g) y := fun y => by
        simpa [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using
          mul_le_mul_of_nonneg_left (hfg y) hc.le
      have := upperEnvelope_le_of_concave hK (isConcaveOnK_smul hK hg hc.le) h_le x
      simpa [mul_comm] using this
    rw [mul_comm, ← div_le_iff₀ hc]
    exact le_csInf (upperEnvelope_nonempty hK_comp hK f x) h1
  · refine le_csInf (upperEnvelope_nonempty hK_comp hK (c • f) x) fun r ⟨g, hg, hfg, hr⟩ => ?_
    rw [← hr]
    have hc_inv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    have h_le := upperEnvelope_le_of_concave hK (isConcaveOnK_smul hK hg hc_inv)
      (fun y => by
        have := mul_le_mul_of_nonneg_left (hfg y) hc_inv
        simpa [hc.ne'] using this) x
    have := mul_le_mul_of_nonneg_left h_le hc.le
    simpa [hc.ne'] using this

private lemma upperEnvelope_measurable {K : Set E} (hK_comp : IsCompact K) (hK : Convex ℝ K)
    (f : C(K, ℝ)) : Measurable (upperEnvelope hK f) := by
  refine measurable_of_Iio fun r => ?_
  have h_open : IsOpen (upperEnvelope hK f ⁻¹' Set.Iio r) := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    simp only [Set.mem_preimage, Set.mem_Iio, upperEnvelope] at hx
    obtain ⟨s, ⟨g, hg, hfg, rfl⟩, hsr⟩ :=
      (csInf_lt_iff (upperEnvelope_bddBelow hK f x) (upperEnvelope_nonempty hK_comp hK f x)).mp hx
    refine ⟨g ⁻¹' Set.Iio r, fun y hy => ?_, g.continuous.isOpen_preimage _ isOpen_Iio, hsr⟩
    exact lt_of_le_of_lt (upperEnvelope_le_of_concave hK hg hfg y) hy
  exact h_open.measurableSet

private lemma upperEnvelope_integrable {K : Set E} (hK_comp : IsCompact K) (hK : Convex ℝ K)
    (f : C(K, ℝ)) (μ : ProbabilityMeasure K) :
    Integrable (upperEnvelope hK f) μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  refine Integrable.of_bound (upperEnvelope_measurable hK_comp hK f).aestronglyMeasurable ‖f‖ ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, upperEnvelope_le_of_concave hK (isConcaveOnK_const hK ‖f‖)
    (fun y => (le_abs_self (f y)).trans (ContinuousMap.norm_coe_le_norm f y)) x⟩
  have h1 : -‖f‖ ≤ f x := (abs_le.mp (ContinuousMap.norm_coe_le_norm f x)).1
  exact h1.trans (le_upperEnvelope hK_comp hK f x)

omit [AddCommGroup E] [Module ℝ E] in
private lemma exists_probMeasure_of_sublinear [T2Space E] {K : Set E}
    (hK_comp : IsCompact K) (p : C(K, ℝ) → ℝ)
    (hp_add : ∀ g₁ g₂ : C(K, ℝ), p (g₁ + g₂) ≤ p g₁ + p g₂)
    (hp_smul : ∀ (c : ℝ), 0 < c → ∀ g : C(K, ℝ), p (c • g) = c * p g)
    (hp0 : 0 ≤ p 0)
    (hp_nonpos : ∀ g : C(K, ℝ), (∀ x, g x ≤ 0) → p g ≤ 0)
    (hp_one : p (ContinuousMap.const K 1) = 1)
    (hp_neg_one : p (-(ContinuousMap.const K 1)) = -1)
    (f : C(K, ℝ)) (hf0 : f ≠ 0) :
    ∃ ν : ProbabilityMeasure K,
      (ν : Measure K).Regular ∧ ∫ x, f x ∂ν = p f ∧ ∀ g : C(K, ℝ), ∫ x, g x ∂ν ≤ p g := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let L₀ : C(K, ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton f (p f) hf0
  have hL₀_le : ∀ x : L₀.domain, L₀ x ≤ p x.1 := by
    rintro ⟨g, hg⟩
    change g ∈ Submodule.span ℝ {f} at hg
    rw [Submodule.mem_span_singleton] at hg
    obtain ⟨c, rfl⟩ := hg
    have hval : L₀ ⟨c • f, Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton f))⟩ =
        c * p f := by
      have h1 : L₀ (c • ⟨f, Submodule.mem_span_singleton_self f⟩) =
          c • L₀ ⟨f, Submodule.mem_span_singleton_self f⟩ := L₀.map_smul c _
      rw [LinearPMap.mkSpanSingleton_apply ℝ ℝ hf0 (p f)] at h1
      change L₀ (c • ⟨f, Submodule.mem_span_singleton_self f⟩) = c * p f
      simpa [smul_eq_mul] using h1
    change L₀ ⟨c • f, _⟩ ≤ p (c • f)
    rw [hval]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hmc : 0 < -c := neg_pos.mpr hc
      have h_sub : 0 ≤ p f + p (-f) := by
        have := hp_add f (-f)
        rw [add_neg_cancel] at this
        linarith
      have h_neg_smul : c • f = (-c) • (-f) := by rw [smul_neg, neg_smul, neg_neg]
      rw [h_neg_smul, hp_smul (-c) hmc (-f)]
      nlinarith
    · simp [hp0]
    · rw [hp_smul c hc f]
  obtain ⟨L, hL_ext, hL_le⟩ := exists_extension_of_le_sublinear L₀ p hp_smul hp_add hL₀_le
  have hL_f : L f = p f := by
    have hmem : f ∈ L₀.domain := Submodule.subset_span (Set.mem_singleton f)
    have h1 := hL_ext ⟨f, hmem⟩
    have h2 : L₀ ⟨f, hmem⟩ = p f := LinearPMap.mkSpanSingleton_apply ℝ ℝ hf0 (p f)
    exact h1.trans h2
  have hL_nonneg : ∀ g : C(K, ℝ), (∀ x, 0 ≤ g x) → 0 ≤ L g := by
    intro g hg
    have h_ng : p (-g) ≤ 0 := hp_nonpos (-g) fun x => by simp [hg x]
    have h1 : L (-g) ≤ p (-g) := hL_le (-g)
    rw [map_neg] at h1
    linarith
  let Λ : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g => L ⟨g, g.continuous⟩
      map_add' := fun g₁ g₂ => L.map_add _ _
      map_smul' := fun c g => L.map_smul c _
      monotone' := fun g₁ g₂ hgg => by
        have h_diff : 0 ≤ L (⟨g₂, g₂.continuous⟩ - ⟨g₁, g₁.continuous⟩) :=
          hL_nonneg _ fun x => sub_nonneg.mpr (hgg x)
        rw [map_sub] at h_diff
        linarith }
  let μ' : Measure K := RealRMK.rieszMeasure Λ
  have h_one : L (ContinuousMap.const K 1) = 1 := by
    have h1 : L (ContinuousMap.const K 1) ≤ p (ContinuousMap.const K 1) := hL_le _
    have h2 : L (-(ContinuousMap.const K 1)) ≤ p (-(ContinuousMap.const K 1)) := hL_le _
    rw [hp_one] at h1
    rw [map_neg, hp_neg_one] at h2
    linarith
  have hμ'_prob : IsProbabilityMeasure μ' := by
    constructor
    let one_cc : C_c(K, ℝ) := ⟨ContinuousMap.const K 1, HasCompactSupport.of_compactSpace _⟩
    have h_int_one : ∫ _ : K, (1 : ℝ) ∂μ' = 1 := by
      simpa [one_cc, Λ, μ'] using (RealRMK.integral_rieszMeasure Λ one_cc).trans h_one
    have h_meas_one : (∫ _ : K, (1 : ℝ) ∂μ') = (μ' Set.univ).toReal := by
      simp [integral_const, Measure.real_def]
    rw [h_int_one] at h_meas_one
    have h_fin : μ' Set.univ ≠ ⊤ := measure_ne_top μ' Set.univ
    rw [← ENNReal.ofReal_toReal h_fin, h_meas_one.symm, ENNReal.ofReal_one]
  let ν : ProbabilityMeasure K := ⟨μ', hμ'_prob⟩
  have hν_eq : ∀ g : C(K, ℝ), ∫ x, g x ∂ν = L g := by
    intro g
    let g_cc : C_c(K, ℝ) := ⟨g, HasCompactSupport.of_compactSpace _⟩
    exact RealRMK.integral_rieszMeasure Λ g_cc
  refine ⟨ν, RealRMK.regular_rieszMeasure Λ, ?_, fun g => ?_⟩
  · rw [hν_eq f, hL_f]
  · rw [hν_eq g]; exact hL_le g

/-- **Characterization of Choquet-maximal measures**: for a Choquet-maximal probability
measure `μ` on a compact convex set `K ⊆ E` and any continuous convex `f : C(K, ℝ)`,
`∫ f dμ = ∫ f̂ dμ`, and hence `f = f̂` `μ`-almost everywhere. -/
theorem choquetMaximal_upperEnvelope_eq [T2Space E] {K : Set E} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) {μ : ProbabilityMeasure K} (hμ : IsChoquetMaximal hK_conv μ)
    {f : C(K, ℝ)} (hf : IsConvexOnK hK_conv f) :
    ∫ x, upperEnvelope hK_conv f x ∂μ = ∫ x, f x ∂μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  by_cases hf0 : f = 0
  · subst hf0
    have h0 : ∀ x, upperEnvelope hK_conv (0 : C(K, ℝ)) x = 0 := fun x =>
      le_antisymm (upperEnvelope_le_of_concave hK_conv (isConcaveOnK_const hK_conv 0)
        (fun _ => le_rfl) x) (le_upperEnvelope hK_comp hK_conv 0 x)
    simp [h0]
  let p : C(K, ℝ) → ℝ := fun g => ∫ x, upperEnvelope hK_conv g x ∂μ
  have hp_add : ∀ g₁ g₂ : C(K, ℝ), p (g₁ + g₂) ≤ p g₁ + p g₂ := by
    intro g₁ g₂
    dsimp [p]
    rw [← integral_add (upperEnvelope_integrable hK_comp hK_conv g₁ μ)
      (upperEnvelope_integrable hK_comp hK_conv g₂ μ)]
    exact integral_mono (upperEnvelope_integrable hK_comp hK_conv (g₁ + g₂) μ)
      ((upperEnvelope_integrable hK_comp hK_conv g₁ μ).add
        (upperEnvelope_integrable hK_comp hK_conv g₂ μ))
      (upperEnvelope_add_le hK_comp hK_conv g₁ g₂)
  have hp_smul : ∀ (c : ℝ), 0 < c → ∀ g : C(K, ℝ), p (c • g) = c * p g := by
    intro c hc g
    dsimp [p]
    simp_rw [upperEnvelope_smul hK_comp hK_conv g hc]
    exact integral_const_mul c _
  have hp0 : 0 ≤ p 0 := by
    dsimp [p]
    exact integral_nonneg fun x => le_upperEnvelope hK_comp hK_conv 0 x
  have hp_nonpos : ∀ g : C(K, ℝ), (∀ x, g x ≤ 0) → p g ≤ 0 := fun g hg => by
    dsimp [p]
    refine integral_nonpos_of_ae (ae_of_all _ fun x => ?_)
    exact upperEnvelope_le_of_concave hK_conv (isConcaveOnK_const hK_conv 0) hg x
  have hp_one : p (ContinuousMap.const K 1) = 1 := by
    dsimp [p]
    have h_eq : ∀ x, upperEnvelope hK_conv (1 : C(K, ℝ)) x = 1 := fun x =>
      le_antisymm (upperEnvelope_le_of_concave hK_conv (isConcaveOnK_const hK_conv 1)
        (fun _ => le_rfl) x) (le_upperEnvelope hK_comp hK_conv (1 : C(K, ℝ)) x)
    rw [integral_congr_ae (ae_of_all _ h_eq)]
    rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hp_neg_one : p (-(ContinuousMap.const K 1)) = -1 := by
    dsimp [p]
    have h_eq : ∀ x, upperEnvelope hK_conv (-1 : C(K, ℝ)) x = -1 := fun x =>
      le_antisymm (upperEnvelope_le_of_concave hK_conv (isConcaveOnK_const hK_conv (-1))
        (fun _ => le_rfl) x) (le_upperEnvelope hK_comp hK_conv (-1 : C(K, ℝ)) x)
    rw [integral_congr_ae (ae_of_all _ h_eq)]
    rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  obtain ⟨ν, _, hν_f, hν_le⟩ := exists_probMeasure_of_sublinear hK_comp p hp_add hp_smul
    hp0 hp_nonpos hp_one hp_neg_one f hf0
  have hμν : ChoquetLe hK_conv μ ν := by
    intro g hg
    have h_le : ∫ x, (-g) x ∂ν ≤ p (-g) := hν_le (-g)
    have hp_ng : p (-g) = -∫ x, g x ∂μ := by
      dsimp [p]
      have h_eq : ∀ x, upperEnvelope hK_conv (-g) x = -g x :=
        upperEnvelope_neg_of_convex hK_comp hK_conv hg
      simp_rw [h_eq]
      exact integral_neg (fun x => g x)
    have h_int_ng : ∫ x, (-g) x ∂ν = -∫ x, g x ∂ν := by
      simp [integral_neg]
    linarith
  have hνμ : ChoquetLe hK_conv ν μ := hμ ν hμν
  have h_le_1 : ∫ x, f x ∂μ ≤ ∫ x, upperEnvelope hK_conv f x ∂μ :=
    integral_mono (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (upperEnvelope_integrable hK_comp hK_conv f μ) (le_upperEnvelope hK_comp hK_conv f)
  have h_le_2 : ∫ x, upperEnvelope hK_conv f x ∂μ ≤ ∫ x, f x ∂μ := by
    calc ∫ x, upperEnvelope hK_conv f x ∂μ
      _ = p f := rfl
      _ = ∫ x, f x ∂ν := hν_f.symm
      _ ≤ ∫ x, f x ∂μ := hνμ f hf
  exact le_antisymm h_le_2 h_le_1

end UpperEnvelope

section ChoquetTheorem

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_dual_ne_zero {x₀ : E} (hx₀ : x₀ ≠ 0) :
    ∃ φ : E →L[ℝ] ℝ, φ x₀ ≠ 0 := by
  have h_open : IsOpen ({x₀}ᶜ : Set E) := isClosed_singleton.isOpen_compl
  have h_mem : (0 : E) ∈ ({x₀}ᶜ : Set E) := by simp [hx₀.symm]
  obtain ⟨s, ⟨hs₀, hs_open, hs_conv⟩, hs_sub⟩ :=
    (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.mp (h_open.mem_nhds h_mem)
  have hx₀_not : x₀ ∉ s := fun h => hs_sub h rfl
  obtain ⟨φ, hφ, _⟩ := separate_convex_open_set hs₀ hs_conv hs_open hx₀_not
  exact ⟨φ, by rw [hφ]; exact one_ne_zero⟩

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
private lemma exists_barycenter_of_probMeasure {K : Set E} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (_hK_ne : K.Nonempty) (ν : ProbabilityMeasure K) :
    ∃ y ∈ K, HasBarycenter K ν y := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let Fset : Finset (E →L[ℝ] ℝ) → Set K := fun F =>
    {y : K | ∀ φ ∈ F, φ y = ∫ z : K, φ z ∂ν}
  have hF_closed : ∀ F, IsClosed (Fset F) := by
    intro F
    have h_eq : Fset F = ⋂ φ ∈ F, {y : K | φ y = ∫ z : K, φ z ∂ν} := by
      ext y; simp [Fset]
    rw [h_eq]
    refine isClosed_biInter fun φ _ => ?_
    exact isClosed_singleton.preimage (φ.continuous.comp continuous_subtypeVal)
  have hF_ne : ∀ F : Finset (E →L[ℝ] ℝ), (Fset F).Nonempty := by
    intro F
    let Φ : K → (F → ℝ) := fun z φ => φ.1 z
    have hΦ_cont : Continuous Φ := continuous_pi fun φ => φ.1.continuous.comp continuous_subtypeVal
    let S_F : Set (F → ℝ) := Φ '' Set.univ
    have hS_comp : IsCompact S_F := isCompact_univ.image hΦ_cont
    have hS_closed : IsClosed S_F := hS_comp.isClosed
    have hS_conv : Convex ℝ S_F := by
      rintro _ ⟨y, _, rfl⟩ _ ⟨z, _, rfl⟩ a b ha hb hab
      refine ⟨⟨a • y.1 + b • z.1, hK_conv y.2 z.2 ha hb hab⟩, Set.mem_univ _, ?_⟩
      ext φ
      simp only [Φ, map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    let v : F → ℝ := fun φ => ∫ z : K, φ.1 z ∂ν
    by_cases hv : v ∈ S_F
    · obtain ⟨y, _, hy⟩ := hv
      refine ⟨y, fun φ hφ => ?_⟩
      have := congrFun hy ⟨φ, hφ⟩
      simpa [Φ, v] using this
    · obtain ⟨L, u, hL_lt, hL_gt⟩ :=
        geometric_hahn_banach_point_closed hS_conv hS_closed hv
      have h_int_v : L v = ∫ z : K, L (Φ z) ∂ν := by
        have h_pi : v = ∑ φ : F, v φ • Pi.single (M := fun _ : F => ℝ) φ (1 : ℝ) := by
          ext ψ
          simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        have h_Φ_pi : ∀ z : K, Φ z = ∑ φ : F, Φ z φ • Pi.single (M := fun _ : F => ℝ) φ (1 : ℝ) := by
          intro z; ext ψ
          simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        have h_int_sum : (∑ φ : F, ∫ z : K, (Φ z φ * L (Pi.single (M := fun _ : F => ℝ) φ (1 : ℝ))) ∂ν) =
            ∫ z : K, (∑ φ : F, Φ z φ * L (Pi.single (M := fun _ : F => ℝ) φ (1 : ℝ))) ∂ν := by
          rw [integral_finsetSum]
          intro φ _
          exact ((φ.1.continuous.comp continuous_subtypeVal).mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        calc L v
          _ = L (∑ φ : F, v φ • Pi.single (M := fun _ : F => ℝ) φ (1 : ℝ)) := by rw [← h_pi]
          _ = ∑ φ : F, v φ * L (Pi.single (M := fun _ : F => ℝ) φ (1 : ℝ)) := by
              simp [map_sum, map_smul, smul_eq_mul]
          _ = ∑ φ : F, ∫ z : K, (Φ z φ * L (Pi.single (M := fun _ : F => ℝ) φ (1 : ℝ))) ∂ν := by
              refine Finset.sum_congr rfl fun φ _ => ?_
              dsimp [v, Φ]
              rw [← integral_mul_const]
          _ = ∫ z : K, (∑ φ : F, Φ z φ * L (Pi.single (M := fun _ : F => ℝ) φ (1 : ℝ))) ∂ν := h_int_sum
          _ = ∫ z : K, L (Φ z) ∂ν := by
              refine integral_congr_ae (ae_of_all _ fun z => ?_)
              conv_rhs => dsimp only; rw [h_Φ_pi z]
              simp only [map_sum, map_smul, smul_eq_mul]
      have h_ge_u : u ≤ ∫ z : K, L (Φ z) ∂ν := by
        have h_const : ∫ _ : K, u ∂ν = u := by simp [integral_const]
        rw [← h_const]
        refine integral_mono (continuous_const.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) ?_ fun z => (hL_gt (Φ z) ⟨z, Set.mem_univ _, rfl⟩).le
        exact (L.continuous.comp hΦ_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      linarith
  have hF_fip : ∀ t : Finset (Finset (E →L[ℝ] ℝ)), (Set.univ ∩ ⋂ F ∈ t, Fset F).Nonempty := by
    intro t
    obtain ⟨y, hy⟩ := hF_ne (t.biUnion id)
    exact ⟨y, Set.mem_univ _, Set.mem_iInter₂.mpr fun F hF => fun φ hφ =>
      hy φ (Finset.mem_biUnion.mpr ⟨F, hF, hφ⟩)⟩
  obtain ⟨y, _, hy⟩ := isCompact_univ.inter_iInter_nonempty Fset hF_closed hF_fip
  exact ⟨y.1, y.2, fun φ => (Set.mem_iInter.mp hy {φ} φ (Finset.mem_singleton_self φ)).symm⟩

/-- **Extreme points characterization**: `x ∈ extremePoints ℝ K` iff `f x = upperEnvelope f x`
for every continuous convex function `f : C(K, ℝ)`. -/
theorem mem_extremePoints_iff_forall_upperEnvelope_eq {K : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (x : K) :
    (x : E) ∈ Set.extremePoints ℝ K ↔
      ∀ f : C(K, ℝ), IsConvexOnK hK_conv f → f x = upperEnvelope hK_conv f x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  constructor
  · intro hx f _
    refine le_antisymm (le_upperEnvelope hK_comp hK_conv f x) ?_
    by_cases hf0 : f = 0
    · subst hf0
      have h0 : upperEnvelope hK_conv (0 : C(K, ℝ)) x = 0 :=
        le_antisymm (upperEnvelope_le_of_concave hK_conv (isConcaveOnK_const hK_conv 0)
          (fun _ => le_rfl) x) (le_upperEnvelope hK_comp hK_conv 0 x)
      simp [h0]
    let p : C(K, ℝ) → ℝ := fun g => upperEnvelope hK_conv g x
    have hp_add : ∀ g₁ g₂ : C(K, ℝ), p (g₁ + g₂) ≤ p g₁ + p g₂ := fun g₁ g₂ =>
      upperEnvelope_add_le hK_comp hK_conv g₁ g₂ x
    have hp_smul : ∀ (c : ℝ), 0 < c → ∀ g : C(K, ℝ), p (c • g) = c * p g := fun c hc g =>
      upperEnvelope_smul hK_comp hK_conv g hc x
    have hp0 : 0 ≤ p 0 := le_upperEnvelope hK_comp hK_conv 0 x
    have hp_nonpos : ∀ g : C(K, ℝ), (∀ y, g y ≤ 0) → p g ≤ 0 := fun g hg =>
      upperEnvelope_le_of_concave hK_conv (isConcaveOnK_const hK_conv 0) hg x
    have hp_one : p (ContinuousMap.const K 1) = 1 :=
      le_antisymm (upperEnvelope_le_of_concave hK_conv (isConcaveOnK_const hK_conv 1)
        (fun _ => le_rfl) x) (le_upperEnvelope hK_comp hK_conv (ContinuousMap.const K 1) x)
    have hp_neg_one : p (-(ContinuousMap.const K 1)) = -1 :=
      le_antisymm (upperEnvelope_le_of_concave hK_conv (isConcaveOnK_const hK_conv (-1))
        (fun _ => le_rfl) x) (le_upperEnvelope hK_comp hK_conv (-(ContinuousMap.const K 1)) x)
    obtain ⟨ν, hν_reg, hν_f, hν_le⟩ := exists_probMeasure_of_sublinear hK_comp p hp_add hp_smul
      hp0 hp_nonpos hp_one hp_neg_one f hf0
    have hν_bary : HasBarycenter K ν x := by
      intro φ
      let g : C(K, ℝ) := ⟨fun z => φ z, φ.continuous.comp continuous_subtypeVal⟩
      have hg_conc : IsConcaveOnK hK_conv g := by
        intro u v a b _ _ _
        simp [g, map_add, map_smul, smul_eq_mul]
      have hng_conc : IsConcaveOnK hK_conv (-g) := by
        intro u v a b _ _ _
        simp only [g, ContinuousMap.coe_mk, neg_neg,
          map_add, map_smul, smul_eq_mul, le_refl]
      have h1 : ∫ z : K, g z ∂ν ≤ φ x := by
        calc ∫ z : K, g z ∂ν
          _ ≤ p g := hν_le g
          _ ≤ g x := upperEnvelope_le_of_concave hK_conv hg_conc (fun _ => le_rfl) x
          _ = φ x := rfl
      have h2 : ∫ z : K, (-g) z ∂ν ≤ -φ x := by
        calc ∫ z : K, (-g) z ∂ν
          _ ≤ p (-g) := hν_le (-g)
          _ ≤ (-g) x := upperEnvelope_le_of_concave hK_conv hng_conc (fun _ => le_rfl) x
          _ = -φ x := rfl
      have h2' : -∫ z : K, g z ∂ν ≤ -φ x := by
        simpa [integral_neg] using h2
      have h_eq : ∫ z : K, g z ∂ν = φ x := le_antisymm h1 (by linarith)
      exact h_eq
    have hν_lt_zero : ∀ φ : E →L[ℝ] ℝ, (ν : Measure K) {z : K | φ z < φ x} = 0 := by
      intro φ
      let A : Set K := {z : K | φ z < φ x}
      have hA_meas : MeasurableSet A :=
        (isOpen_Iio.preimage (φ.continuous.comp continuous_subtypeVal)).measurableSet
      by_contra hA_ne
      have hA_pos : 0 < (ν : Measure K) A := pos_iff_ne_zero.mpr hA_ne
      have hA_le_one : (ν : Measure K) A ≤ 1 := by
        calc (ν : Measure K) A ≤ (ν : Measure K) Set.univ := measure_mono (Set.subset_univ A)
          _ = 1 := measure_univ
      by_cases hA_one : (ν : Measure K) A = 1
      · have h_compl : (ν : Measure K) Aᶜ = 0 := by
          rw [measure_compl hA_meas (measure_ne_top _ _), hA_one, measure_univ, tsub_self]
        have h_ae_nonneg : 0 ≤ᵐ[(ν : Measure K)] fun z : K => φ x - φ z := by
          rw [EventuallyLE, ae_iff]
          refine measure_mono_null (fun z hz => ?_) h_compl
          intro hzA
          exact hz (sub_nonneg.mpr (le_of_lt hzA))
        have h_int_zero : ∫ z : K, (φ x - φ z) ∂ν = 0 := by
          have h_sub : ∫ z : K, (φ x - φ z) ∂ν = (∫ _ : K, φ x ∂ν) - ∫ z : K, φ z ∂ν :=
            integral_sub (integrable_const (φ x))
              ((φ.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
          rw [h_sub, integral_const, hν_bary φ]
          simp
        have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae h_ae_nonneg
          ((continuous_const.sub (φ.continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).mp h_int_zero
        have h_sub_null : (ν : Measure K) A = 0 := by
          refine measure_mono_null (fun z hz => ?_) (ae_iff.mp h_ae_zero)
          simp only [Set.mem_ofPred_eq, Pi.zero_apply]
          exact sub_ne_zero.mpr (ne_of_gt hz)
        exact hA_ne h_sub_null
      · have hA_lt_one : (ν : Measure K) A < 1 := lt_of_le_of_ne hA_le_one hA_one
        have hAc_pos : 0 < (ν : Measure K) Aᶜ := by
          rw [measure_compl hA_meas (measure_ne_top _ _), measure_univ]
          exact tsub_pos_of_lt hA_lt_one
        let μ₁m : Measure K := ((ν : Measure K) A)⁻¹ • (ν : Measure K).restrict A
        let μ₂m : Measure K := ((ν : Measure K) Aᶜ)⁻¹ • (ν : Measure K).restrict Aᶜ
        have hμ₁_prob : IsProbabilityMeasure μ₁m := ⟨by
          simp only [μ₁m, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
            Set.univ_inter]
          exact ENNReal.inv_mul_cancel hA_pos.ne' (measure_ne_top _ _)⟩
        have hμ₂_prob : IsProbabilityMeasure μ₂m := ⟨by
          simp only [μ₂m, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
            Set.univ_inter]
          exact ENNReal.inv_mul_cancel hAc_pos.ne' (measure_ne_top _ _)⟩
        let μ₁ : ProbabilityMeasure K := ⟨μ₁m, hμ₁_prob⟩
        let μ₂ : ProbabilityMeasure K := ⟨μ₂m, hμ₂_prob⟩
        obtain ⟨y₁, hy₁_K, hy₁_bary⟩ := exists_barycenter_of_probMeasure hK_comp hK_conv ⟨x.1, x.2⟩ μ₁
        obtain ⟨y₂, hy₂_K, hy₂_bary⟩ := exists_barycenter_of_probMeasure hK_comp hK_conv ⟨x.1, x.2⟩ μ₂
        let q : ℝ := ((ν : Measure K) A).toReal
        have hq_pos : 0 < q := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top _ _)
        have hq_lt_one : q < 1 := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hA_lt_one
        have h1mq : 1 - q = ((ν : Measure K) Aᶜ).toReal := by
          rw [measure_compl hA_meas (measure_ne_top _ _), measure_univ,
            ENNReal.toReal_sub_of_le hA_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
        have h_comb_bary : ∀ ψ : E →L[ℝ] ℝ, ψ (q • y₁ + (1 - q) • y₂) = ψ x := by
          intro ψ
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hy₁_bary ψ, ← hy₂_bary ψ,
            ← hν_bary ψ]
          have h_int_ψ : Integrable (fun z : K => ψ z) (ν : Measure K) :=
            (ψ.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have h1 : ∫ z : K, ψ z ∂μ₁ = q⁻¹ * ∫ z in A, ψ z ∂(ν : Measure K) := by
            simp [μ₁, μ₁m, integral_smul_measure, ENNReal.toReal_inv, q]
          have h2 : ∫ z : K, ψ z ∂μ₂ = (1 - q)⁻¹ * ∫ z in Aᶜ, ψ z ∂(ν : Measure K) := by
            simp [μ₂, μ₂m, integral_smul_measure, ENNReal.toReal_inv, h1mq]
          rw [h1, h2, mul_inv_cancel_left₀ hq_pos.ne', mul_inv_cancel_left₀ (by linarith)]
          exact integral_add_compl hA_meas h_int_ψ
        have h_comb_eq : q • y₁ + (1 - q) • y₂ = x := by
          by_contra h_ne
          obtain ⟨ψ, hψ⟩ := exists_dual_ne_zero (sub_ne_zero.mpr h_ne)
          exact hψ (by rw [map_sub, h_comb_bary ψ, sub_self])
        have h_seg : (x : E) ∈ openSegment ℝ y₁ y₂ :=
          ⟨q, 1 - q, hq_pos, by linarith, by ring, h_comb_eq⟩
        have hy₁_eq : y₁ = x := (mem_extremePoints_iff_left.mp hx).2 y₁ hy₁_K y₂ hy₂_K h_seg
        have h_ae_nonneg : 0 ≤ᵐ[(ν : Measure K).restrict A] fun z : K => φ x - φ z :=
          (ae_restrict_mem hA_meas).mono fun z hz => sub_nonneg.mpr (le_of_lt hz)
        have h_int_zero : ∫ z in A, (φ x - φ z) ∂(ν : Measure K) = 0 := by
          have h_int_φA : ∫ z in A, φ z ∂(ν : Measure K) = q * φ x := by
            have h1 : ∫ z : K, φ z ∂μ₁ = q⁻¹ * ∫ z in A, φ z ∂(ν : Measure K) := by
              simp [μ₁, μ₁m, integral_smul_measure, ENNReal.toReal_inv, q]
            have h2 : ∫ z : K, φ z ∂μ₁ = φ x := by rw [hy₁_bary φ, hy₁_eq]
            rw [h2] at h1
            field_simp [hq_pos.ne'] at h1 ⊢
            linarith
          have h_sub : ∫ z in A, (φ x - φ z) ∂(ν : Measure K) =
              (∫ _ in A, φ x ∂(ν : Measure K)) - ∫ z in A, φ z ∂(ν : Measure K) :=
            integral_sub (integrable_const (φ x)).integrableOn
              (((φ.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)).integrableOn)
          rw [h_sub]
          simp only [setIntegral_const, smul_eq_mul, Measure.real_def]
          rw [h_int_φA]
          ring
        have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae h_ae_nonneg
          (((continuous_const.sub (φ.continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integrableOn)).mp h_int_zero
        have h_null : (ν : Measure K).restrict A A = 0 := by
          refine measure_mono_null (fun z hz => ?_) (ae_iff.mp h_ae_zero)
          simp only [Set.mem_ofPred_eq, Pi.zero_apply]
          exact sub_ne_zero.mpr (ne_of_gt hz)
        rw [Measure.restrict_apply hA_meas, Set.inter_self] at h_null
        exact hA_ne h_null
    have hν_ne_zero : ∀ φ : E →L[ℝ] ℝ, (ν : Measure K) {z : K | φ z ≠ φ x} = 0 := by
      intro φ
      have h_eq : {z : K | φ z ≠ φ x} = {z : K | φ z < φ x} ∪ {z : K | (-φ) z < (-φ) x} := by
        ext z
        change φ z ≠ φ x ↔ φ z < φ x ∨ -(φ z) < -(φ x)
        rw [neg_lt_neg_iff]
        exact ne_iff_lt_or_gt
      rw [h_eq]
      exact measure_union_null (hν_lt_zero φ) (hν_lt_zero (-φ))
    have hν_compl_zero : (ν : Measure K) ({x}ᶜ : Set K) = 0 := by
      by_contra h_ne
      have h_open : IsOpen ({x}ᶜ : Set K) := isClosed_singleton.isOpen_compl
      obtain ⟨F, hF_sub, hF_comp, hF_pos⟩ :=
        hν_reg.innerRegular h_open 0 (pos_iff_ne_zero.mpr h_ne)
      let pick : F → E →L[ℝ] ℝ := fun y =>
        Classical.choose (exists_dual_ne_zero (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (hF_sub y.2))))
      have h_cov2 : F ⊆ ⋃ (y : F), {z : K | pick y z ≠ pick y x} := by
        intro y hy
        have hφ := Classical.choose_spec (exists_dual_ne_zero (sub_ne_zero.mpr
          (Subtype.coe_ne_coe.mpr (hF_sub hy))))
        exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, fun h => hφ (by rw [map_sub, h, sub_self])⟩
      obtain ⟨t, ht⟩ := hF_comp.elim_finite_subcover (fun y : F => {z : K | pick y z ≠ pick y x})
        (fun y => isOpen_compl_singleton.preimage ((pick y).continuous.comp continuous_subtypeVal))
        h_cov2
      have h_union_zero : (ν : Measure K) (⋃ y ∈ t, {z : K | pick y z ≠ pick y x}) = 0 :=
        (measure_biUnion_null_iff t.countable_toSet).mpr fun y _ => hν_ne_zero (pick y)
      exact hF_pos.ne' (measure_mono_null ht h_union_zero)
    have h_ae_eq_x : ∀ᵐ z ∂(ν : Measure K), f z = f x := by
      rw [ae_iff]
      refine measure_mono_null (fun z hz => ?_) hν_compl_zero
      intro hzx
      exact hz (by rw [Set.mem_singleton_iff.mp hzx])
    refine le_of_eq ?_
    calc upperEnvelope hK_conv f x
      _ = ∫ z, f z ∂ν := hν_f.symm
      _ = ∫ _ : K, f x ∂ν := integral_congr_ae h_ae_eq_x
      _ = f x := by simp [integral_const]
  · intro h_all
    rw [mem_extremePoints_iff_left]
    refine ⟨x.2, fun y hy z hz hxyz => ?_⟩
    by_contra hyz
    have h_sep : ∃ φ : E →L[ℝ] ℝ, φ y ≠ φ z := by
      obtain ⟨a, b, ha, hb, hab, h_eq⟩ := hxyz
      have hyz_ne : y ≠ z := by
        intro h_yz
        subst h_yz
        have : y = x := by
          calc y = (a + b) • y := by rw [hab, one_smul]
            _ = a • y + b • y := add_smul a b y
            _ = x := h_eq
        exact hyz this
      obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (sub_ne_zero.mpr hyz_ne)
      exact ⟨φ, fun h => hφ (by rw [map_sub, h, sub_self])⟩
    obtain ⟨φ, hφ⟩ := h_sep
    let f : C(K, ℝ) := ⟨fun w => (φ w - φ x) ^ 2,
      ((φ.continuous.comp continuous_subtypeVal).sub continuous_const).pow 2⟩
    have hf_conv : IsConvexOnK hK_conv f := by
      intro u v a b ha hb hab
      simp only [f, ContinuousMap.coe_mk, map_add, map_smul, smul_eq_mul]
      have h_eq : a * φ u + b * φ v - φ x = a * (φ u - φ x) + b * (φ v - φ x) := by
        calc a * φ u + b * φ v - φ x
          _ = a * φ u + b * φ v - (a + b) * φ x := by rw [hab, one_mul]
          _ = a * (φ u - φ x) + b * (φ v - φ x) := by ring
      rw [h_eq]
      nlinarith [sq_nonneg ((φ u - φ x) - (φ v - φ x)), mul_nonneg ha hb]
    obtain ⟨a, b, ha, hb, hab, h_eq_seg⟩ := hxyz
    have h_fx : f x = 0 := by simp [f]
    have h_mid : 0 < a * f ⟨y, hy⟩ + b * f ⟨z, hz⟩ := by
      simp only [f, ContinuousMap.coe_mk]
      have h_ne0 : φ y - φ x ≠ 0 ∨ φ z - φ x ≠ 0 := by
        by_contra h_both
        push Not at h_both
        exact hφ (by linarith [h_both.1, h_both.2])
      rcases h_ne0 with h1 | h2
      · linarith [mul_pos ha (sq_pos_iff.mpr h1), mul_nonneg hb.le (sq_nonneg (φ z - φ x))]
      · linarith [mul_pos hb (sq_pos_iff.mpr h2), mul_nonneg ha.le (sq_nonneg (φ y - φ x))]
    have h_le_env : a * f ⟨y, hy⟩ + b * f ⟨z, hz⟩ ≤ upperEnvelope hK_conv f x := by
      refine le_csInf (upperEnvelope_nonempty hK_comp hK_conv f x) fun r ⟨g, hg, hfg, hr⟩ => ?_
      rw [← hr]
      have h_conc := hg ⟨y, hy⟩ ⟨z, hz⟩ a b ha.le hb.le hab
      simp only [FunLike.coe_neg, Pi.neg_apply] at h_conc
      have h_pt : (⟨a • y + b • z, hK_conv hy hz ha.le hb.le hab⟩ : K) = x := by
        ext; exact h_eq_seg
      rw [h_pt] at h_conc
      nlinarith [hfg ⟨y, hy⟩, hfg ⟨z, hz⟩]
    have h_eq := h_all f hf_conv
    linarith

/-- **Choquet representation theorem (metrizable / second-countable case)**:
if `K ⊆ E` is compact convex and `K` has a countable basis (`SecondCountableTopology K`),
then every `x₀ ∈ K` is the barycenter of a probability measure `μ` on `K` giving full measure
to `extremePoints ℝ K`. -/
theorem choquet_metrizable {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    [SecondCountableTopology K] {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ μ : ProbabilityMeasure K, HasBarycenter K μ x₀ ∧
      (μ : Measure K) {x : K | (x : E) ∈ Set.extremePoints ℝ K} = 1 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨μ, hμ_bary, hμ_max⟩ := exists_choquetMaximal hK_comp hK_conv hx₀
  refine ⟨μ, hμ_bary, ?_⟩
  let C_conv : Set C(K, ℝ) := {f : C(K, ℝ) | IsConvexOnK hK_conv f}
  have hC_sep : TopologicalSpace.SeparableSpace C_conv := inferInstance
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C_conv
  have h_ae_eq : ∀ f ∈ D, ∀ᵐ x ∂(μ : Measure K), (f : C(K, ℝ)) x = upperEnvelope hK_conv f x := by
    intro f _
    have h_int_eq := choquetMaximal_upperEnvelope_eq hK_comp hK_conv hμ_max f.2
    have h_ae_nonneg : 0 ≤ᵐ[(μ : Measure K)] fun x => upperEnvelope hK_conv f.1 x - f.1 x :=
      ae_of_all _ fun x => sub_nonneg.mpr (le_upperEnvelope hK_comp hK_conv f.1 x)
    have h_int_sub : ∫ x, (upperEnvelope hK_conv f.1 x - f.1 x) ∂(μ : Measure K) = 0 := by
      rw [integral_sub (upperEnvelope_integrable hK_comp hK_conv f.1 μ)
        (f.1.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        h_int_eq, sub_self]
    have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae h_ae_nonneg
      ((upperEnvelope_integrable hK_comp hK_conv f.1 μ).sub
        (f.1.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))).mp
      h_int_sub
    exact h_ae_zero.mono fun x hx => (sub_eq_zero.mp hx).symm
  have h_ae_all : ∀ᵐ x ∂(μ : Measure K), ∀ f ∈ D, (f : C(K, ℝ)) x = upperEnvelope hK_conv f x :=
    (ae_ball_iff hD_count).mpr h_ae_eq
  have h_ext_eq : {x : K | (x : E) ∈ Set.extremePoints ℝ K} =
      ⋂ f ∈ D, {x : K | (f : C(K, ℝ)) x = upperEnvelope hK_conv f x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hx f _
      exact (mem_extremePoints_iff_forall_upperEnvelope_eq hK_comp hK_conv x).mp hx f.1 f.2
    · intro hx
      rw [mem_extremePoints_iff_forall_upperEnvelope_eq hK_comp hK_conv x]
      intro f hf
      refine le_antisymm (le_upperEnvelope hK_comp hK_conv f x) ?_
      by_contra h_lt
      push Not at h_lt
      let ε : ℝ := (upperEnvelope hK_conv f x - f x) / 3
      have hε : 0 < ε := by dsimp [ε]; linarith
      have h_ball : (Metric.ball (⟨f, hf⟩ : C_conv) ε ∩ D).Nonempty :=
        hD_dense.inter_open_nonempty _ Metric.isOpen_ball ⟨⟨f, hf⟩, Metric.mem_ball_self hε⟩
      obtain ⟨g, hg_ball, hgD⟩ := h_ball
      have h_dist : dist (g : C(K, ℝ)) f < ε := hg_ball
      have h_g_le : ∀ y : K, (g : C(K, ℝ)) y ≤ f y + ε := fun y => by
        have h_le : |(g : C(K, ℝ)) y - f y| ≤ dist (g : C(K, ℝ)) f := by
          simpa [Real.norm_eq_abs, dist_eq_norm] using
            ContinuousMap.norm_coe_le_norm ((g : C(K, ℝ)) - f) y
        linarith [(abs_lt.mp (h_le.trans_lt h_dist)).2]
      have h_env_le : upperEnvelope hK_conv g x ≤ upperEnvelope hK_conv f x + ε := by
        have h1 : upperEnvelope hK_conv g x ≤
            upperEnvelope hK_conv (f + ContinuousMap.const K ε) x := by
          refine le_csInf (upperEnvelope_nonempty hK_comp hK_conv _ x) fun r ⟨h, hh, hfh, hr⟩ => ?_
          rw [← hr]
          exact upperEnvelope_le_of_concave hK_conv hh (fun y => (h_g_le y).trans (hfh y)) x
        have h2 := upperEnvelope_add_le hK_comp hK_conv f (ContinuousMap.const K ε) x
        have h3 : upperEnvelope hK_conv (ContinuousMap.const K ε) x = ε :=
          le_antisymm (upperEnvelope_le_of_concave hK_conv (isConcaveOnK_const hK_conv ε)
            (fun _ => le_rfl) x) (le_upperEnvelope hK_comp hK_conv (ContinuousMap.const K ε) x)
        linarith
      have h_gx_ge : f x - ε < (g : C(K, ℝ)) x := by
        have h_le : |(g : C(K, ℝ)) x - f x| ≤ dist (g : C(K, ℝ)) f := by
          simpa [Real.norm_eq_abs, dist_eq_norm] using
            ContinuousMap.norm_coe_le_norm ((g : C(K, ℝ)) - f) x
        linarith [(abs_lt.mp (h_le.trans_lt h_dist)).1]
      have h_eq := hx g hgD
      have h_env_ge : upperEnvelope hK_conv f x - ε ≤ upperEnvelope hK_conv g x := by
        have h_f_le : ∀ y : K, f y ≤ (g : C(K, ℝ)) y + ε := fun y => by
          have h_le : |(g : C(K, ℝ)) y - f y| ≤ dist (g : C(K, ℝ)) f := by
            simpa [Real.norm_eq_abs, dist_eq_norm] using
              ContinuousMap.norm_coe_le_norm ((g : C(K, ℝ)) - f) y
          linarith [(abs_lt.mp (h_le.trans_lt h_dist)).1]
        have h1 : upperEnvelope hK_conv f x ≤
            upperEnvelope hK_conv ((g : C(K, ℝ)) + ContinuousMap.const K ε) x := by
          refine le_csInf (upperEnvelope_nonempty hK_comp hK_conv _ x) fun r ⟨h, hh, hgh, hr⟩ => ?_
          rw [← hr]
          exact upperEnvelope_le_of_concave hK_conv hh (fun y => (h_f_le y).trans (hgh y)) x
        have h2 := upperEnvelope_add_le hK_comp hK_conv g (ContinuousMap.const K ε) x
        have h3 : upperEnvelope hK_conv (ContinuousMap.const K ε) x = ε :=
          le_antisymm (upperEnvelope_le_of_concave hK_conv (isConcaveOnK_const hK_conv ε)
            (fun _ => le_rfl) x) (le_upperEnvelope hK_comp hK_conv (ContinuousMap.const K ε) x)
        linarith
      have h_gx_le : (g : C(K, ℝ)) x < f x + ε := by
        have h_le : |(g : C(K, ℝ)) x - f x| ≤ dist (g : C(K, ℝ)) f := by
          simpa [Real.norm_eq_abs, dist_eq_norm] using
            ContinuousMap.norm_coe_le_norm ((g : C(K, ℝ)) - f) x
        linarith [(abs_lt.mp (h_le.trans_lt h_dist)).2]
      dsimp [ε] at h_env_ge h_gx_le
      linarith
  have h_meas_ext : MeasurableSet {x : K | (x : E) ∈ Set.extremePoints ℝ K} := by
    rw [h_ext_eq]
    refine MeasurableSet.biInter hD_count fun f _ => ?_
    exact measurableSet_eq_fun f.1.continuous.measurable (upperEnvelope_measurable hK_comp hK_conv f.1)
  have h_null_compl : (μ : Measure K) {x : K | (x : E) ∈ Set.extremePoints ℝ K}ᶜ = 0 := by
    rw [h_ext_eq]
    have h_ae_mem : ∀ᵐ x ∂(μ : Measure K), x ∈ ⋂ f ∈ D, {x : K | (f : C(K, ℝ)) x = upperEnvelope hK_conv f x} :=
      h_ae_all.mono fun x hx => Set.mem_iInter₂.mpr hx
    rwa [ae_iff] at h_ae_mem
  have h_compl := measure_compl h_meas_ext (measure_ne_top (μ : Measure K) _)
  rw [h_null_compl, measure_univ] at h_compl
  have h_le1 : (μ : Measure K) {x : K | (x : E) ∈ Set.extremePoints ℝ K} ≤ 1 := by
    calc (μ : Measure K) {x : K | (x : E) ∈ Set.extremePoints ℝ K}
      _ ≤ (μ : Measure K) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have h_ge1 : 1 ≤ (μ : Measure K) {x : K | (x : E) ∈ Set.extremePoints ℝ K} :=
    tsub_eq_zero_iff_le.mp h_compl.symm
  exact le_antisymm h_le1 h_ge1

end ChoquetTheorem

end ChoquetRepresentation
