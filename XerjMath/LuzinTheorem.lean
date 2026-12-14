/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Luzin's Theorem

We formalize Luzin's theorem in measure theory: for a finite regular (or weakly regular /
inner regular) Borel measure `μ` on a topological space `X` and a measurable function
`f : X → Y` into a second-countable topological space `Y`, for every `ε > 0` there exists
a closed (respectively compact) subset `K ⊆ X` such that `μ Kᶜ < ε` and `f` is continuous
on `K` (`ContinuousOn f K`).

The proof uses a countable basis `{U_n}` of `Y`, approximating each `f⁻¹' U_n` and its
complement from inside by closed sets `F_n ⊆ f⁻¹' U_n` and `G_n ⊆ (f⁻¹' U_n)ᶜ`, and taking
`K = ⋂ n, (F_n ∪ G_n)`. On `K`, each `f⁻¹' U_n` coincides with the open set `G_nᶜ`, so `f`
is continuous on `K`.

## Main Results

* `LuzinTheorem.luzin_closed`: Luzin's theorem yielding a closed set `K` for `[WeaklyRegular μ]`.
* `LuzinTheorem.luzin_compact`: Luzin's theorem yielding a compact closed set `K` for
  `[InnerRegularCompactLTTop μ]` on a `[BorelSpace X] [R1Space X]`.
* `LuzinTheorem.luzin_real`: Specialization of `luzin_closed` to `Y = ℝ`.
* `LuzinTheorem.luzin_ae_measurable`: Version for `AEMeasurable` functions `f : X → Y`.
-/

@[expose] public section

namespace LuzinTheorem

open MeasureTheory TopologicalSpace Set
open scoped ENNReal

private lemma continuousOn_of_basis_compl_open {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {K : Set X} {B : ℕ → Set Y}
    (hB_basis : IsTopologicalBasis (Set.range B))
    (hK_pre : ∀ n, ∃ U : Set X, IsOpen U ∧ K ∩ f ⁻¹' (B n) = K ∩ U) :
    ContinuousOn f K := by
  rw [continuousOn_iff]
  intro x hx V hV hfxV
  obtain ⟨S, ⟨n, rfl⟩, hfxB, hBV⟩ := hB_basis.mem_nhds_iff.mp (hV.mem_nhds hfxV)
  obtain ⟨U, hU_open, hKU⟩ := hK_pre n
  have hxU : x ∈ U := by
    have hxK : x ∈ K ∩ f ⁻¹' (B n) := ⟨hx, hfxB⟩
    rw [hKU] at hxK
    exact hxK.2
  refine ⟨U, hU_open, hxU, ?_⟩
  intro y hy
  have hyK : y ∈ K ∩ U := ⟨hy.2, hy.1⟩
  rw [← hKU] at hyK
  exact hBV hyK.2

private lemma exists_nat_basis_of_secondCountable (Y : Type*)
    [TopologicalSpace Y] [SecondCountableTopology Y] [Nonempty Y] :
    ∃ B : ℕ → Set Y, (∀ n, IsOpen (B n)) ∧ IsTopologicalBasis (Set.range B) := by
  obtain ⟨ℬ, hℬ_ct, -, hℬ_basis⟩ := exists_countable_basis Y
  have hℬ_ne : ℬ.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨U, hU, _⟩ := hℬ_basis.mem_nhds_iff.mp (isOpen_univ.mem_nhds (mem_univ y))
    rw [h_empty] at hU
    exact hU
  obtain ⟨B, hB⟩ := hℬ_ct.exists_eq_range hℬ_ne
  refine ⟨B, fun n => ?_, ?_⟩
  · exact hℬ_basis.isOpen (hB ▸ Set.mem_range_self n)
  · rwa [← hB]

private lemma tsum_two_pow_inv_add_three (ε : ℝ≥0∞) :
    (∑' n : ℕ, (ε / 2 ^ (n + 3) + ε / 2 ^ (n + 3))) = ε / 2 := by
  have h_term : ∀ n : ℕ, ε / 2 ^ (n + 3) + ε / 2 ^ (n + 3) = ε * (1 / 2) ^ (n + 2) := by
    intro n
    rw [← two_mul, div_eq_mul_inv, div_eq_mul_inv]
    have h_pow : (2 : ℝ≥0∞) ^ (n + 3) = 2 * 2 ^ (n + 2) := by
      rw [pow_succ']
    rw [h_pow, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))]
    rw [← mul_assoc 2 ε _, mul_comm 2 ε, mul_assoc ε 2 _,
      ← mul_assoc 2 (2 : ℝ≥0∞)⁻¹ _, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
    simp [ENNReal.inv_pow]
  simp_rw [h_term, ENNReal.tsum_mul_left]
  have h_sum : (∑' n : ℕ, ((1 / 2 : ℝ≥0∞) ^ (n + 2))) = 1 / 2 := by
    have h_shift : (∑' n : ℕ, ((1 / 2 : ℝ≥0∞) ^ (n + 2))) =
        (1 / 2 : ℝ≥0∞) ^ 2 * ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n := by
      rw [← ENNReal.tsum_mul_left]
      congr 1; ext n; rw [← pow_add, add_comm 2 n]
    rw [h_shift, ENNReal.tsum_geometric]
    norm_num
    rw [sq, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]
  rw [h_sum, one_div, ← div_eq_mul_inv]

/-- **Luzin's Theorem (Closed Set Form)**:
For a finite weakly regular measure `μ` on a topological space `X` with `[OpensMeasurableSpace X]`
and a measurable function `f : X → Y` into a second-countable topological space `Y` with
`[OpensMeasurableSpace Y]`, for every `ε > 0` there exists a closed set `K ⊆ X` such that
`μ Kᶜ < ε` and `f` is continuous on `K`. -/
theorem luzin_closed {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {f : X → Y} (hf : Measurable f) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set X, IsClosed K ∧ μ Kᶜ < ε ∧ ContinuousOn f K := by
  by_cases hY : IsEmpty Y
  · refine ⟨∅, isClosed_empty, ?_, continuousOn_empty f⟩
    have h_univ_empty : (Set.univ : Set X) = ∅ := by
      ext x; simp only [mem_univ, mem_empty_iff_false, iff_false]
      exact fun _ => hY.false (f x)
    rw [compl_empty, h_univ_empty, measure_empty]
    exact hε
  rw [not_isEmpty_iff] at hY
  obtain ⟨B, hB_open, hB_basis⟩ := exists_nat_basis_of_secondCountable Y
  let ε' : ℝ≥0∞ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  have hε'_top : ε' ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
  have h_term_pos : ∀ n : ℕ, ε' / 2 ^ (n + 3) ≠ 0 := fun n => by
    apply ENNReal.div_ne_zero.mpr
    exact ⟨hε'_pos.ne', ENNReal.pow_ne_top (by norm_num)⟩
  have h_approx : ∀ n : ℕ, ∃ F G : Set X,
      F ⊆ f ⁻¹' (B n) ∧ IsClosed F ∧ μ ((f ⁻¹' (B n)) \ F) < ε' / 2 ^ (n + 3) ∧
      G ⊆ (f ⁻¹' (B n))ᶜ ∧ IsClosed G ∧ μ (((f ⁻¹' (B n))ᶜ) \ G) < ε' / 2 ^ (n + 3) := by
    intro n
    have hA : MeasurableSet (f ⁻¹' (B n)) := hf (hB_open n).measurableSet
    obtain ⟨F, hFA, hFc, hFμ⟩ := hA.exists_isClosed_sdiff_lt (measure_ne_top μ _) (h_term_pos n)
    obtain ⟨G, hGA, hGc, hGμ⟩ := hA.compl.exists_isClosed_sdiff_lt (measure_ne_top μ _) (h_term_pos n)
    exact ⟨F, G, hFA, hFc, hFμ, hGA, hGc, hGμ⟩
  choose F G hFA hFc hFμ hGA hGc hGμ using h_approx
  let K : Set X := ⋂ n : ℕ, (F n ∪ G n)
  refine ⟨K, isClosed_iInter fun n => (hFc n).union (hGc n), ?_, ?_⟩
  · have h_compl_sub : Kᶜ ⊆ ⋃ n : ℕ, (((f ⁻¹' (B n)) \ F n) ∪ ((f ⁻¹' (B n))ᶜ \ G n)) := by
      intro x hx
      simp only [K, compl_iInter, mem_iUnion, mem_compl_iff, mem_union, not_or] at hx ⊢
      rcases hx with ⟨n, hxF, hxG⟩
      refine ⟨n, ?_⟩
      by_cases hfx : x ∈ f ⁻¹' (B n)
      · exact Or.inl ⟨hfx, hxF⟩
      · exact Or.inr ⟨hfx, hxG⟩
    have h_meas_le : μ Kᶜ ≤ ∑' n : ℕ, (ε' / 2 ^ (n + 3) + ε' / 2 ^ (n + 3)) := by
      calc
        μ Kᶜ ≤ μ (⋃ n : ℕ, (((f ⁻¹' (B n)) \ F n) ∪ ((f ⁻¹' (B n))ᶜ \ G n))) :=
          measure_mono h_compl_sub
        _ ≤ ∑' n : ℕ, μ (((f ⁻¹' (B n)) \ F n) ∪ ((f ⁻¹' (B n))ᶜ \ G n)) :=
          measure_iUnion_le _
        _ ≤ ∑' n : ℕ, (μ ((f ⁻¹' (B n)) \ F n) + μ (((f ⁻¹' (B n))ᶜ) \ G n)) :=
          tsum_le_tsum (fun n => measure_union_le _ _)
        _ ≤ ∑' n : ℕ, (ε' / 2 ^ (n + 3) + ε' / 2 ^ (n + 3)) :=
          tsum_le_tsum (fun n => add_le_add (hFμ n).le (hGμ n).le)
    rw [tsum_two_pow_inv_add_three ε'] at h_meas_le
    have h_half_lt : ε' / 2 < ε' := ENNReal.half_lt_self hε'_pos.ne' hε'_top
    exact lt_of_le_of_lt h_meas_le (lt_of_lt_of_le h_half_lt hε'_le)
  · refine continuousOn_of_basis_compl_open hB_basis fun n => ⟨(G n)ᶜ, (hGc n).isOpen_compl, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_compl_iff]
    constructor
    · rintro ⟨hxK, hfx⟩
      refine ⟨hxK, fun hxG => hGA n hxG hfx⟩
    · rintro ⟨hxK, hxG⟩
      refine ⟨hxK, ?_⟩
      have hxFG : x ∈ F n ∪ G n := Set.mem_iInter.mp hxK n
      rcases hxFG with hxF | hxG'
      · exact hFA n hxF
      · exact absurd hxG' hxG

/-- **Luzin's Theorem (Compact Set Form)**:
For a finite Borel measure `μ` that is inner regular on finite-measure sets with respect to
compact sets (`[InnerRegularCompactLTTop μ]`) on an `R1Space` `X` (`[BorelSpace X]`),
and a measurable function `f : X → Y` into a second-countable topological space `Y` with
`[OpensMeasurableSpace Y]`, for every `ε > 0` there exists a compact closed set `K ⊆ X` such
that `μ Kᶜ < ε` and `f` is continuous on `K`. -/
theorem luzin_compact {X Y : Type*}
    [TopologicalSpace X] [R1Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {f : X → Y} (hf : Measurable f) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ IsClosed K ∧ μ Kᶜ < ε ∧ ContinuousOn f K := by
  by_cases hY : IsEmpty Y
  · refine ⟨∅, isCompact_empty, isClosed_empty, ?_, continuousOn_empty f⟩
    have h_univ_empty : (Set.univ : Set X) = ∅ := by
      ext x; simp only [mem_univ, mem_empty_iff_false, iff_false]
      exact fun _ => hY.false (f x)
    rw [compl_empty, h_univ_empty, measure_empty]
    exact hε
  rw [not_isEmpty_iff] at hY
  obtain ⟨B, hB_open, hB_basis⟩ := exists_nat_basis_of_secondCountable Y
  let ε' : ℝ≥0∞ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  have hε'_top : ε' ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
  have hε'_half_ne : ε' / 2 ≠ 0 := by
    apply ENNReal.div_ne_zero.mpr ⟨hε'_pos.ne', by norm_num⟩
  obtain ⟨K₀, -, hK₀_comp, hK₀_closed, hK₀μ⟩ :=
    MeasurableSet.univ.exists_isCompact_isClosed_sdiff_lt (measure_ne_top μ _) hε'_half_ne
  rw [← compl_eq_univ_sdiff] at hK₀μ
  have h_term_pos : ∀ n : ℕ, ε' / 2 ^ (n + 4) ≠ 0 := fun n => by
    apply ENNReal.div_ne_zero.mpr
    exact ⟨hε'_pos.ne', ENNReal.pow_ne_top (by norm_num)⟩
  have h_approx : ∀ n : ℕ, ∃ F G : Set X,
      F ⊆ f ⁻¹' (B n) ∧ IsClosed F ∧ μ ((f ⁻¹' (B n)) \ F) < ε' / 2 ^ (n + 4) ∧
      G ⊆ (f ⁻¹' (B n))ᶜ ∧ IsClosed G ∧ μ (((f ⁻¹' (B n))ᶜ) \ G) < ε' / 2 ^ (n + 4) := by
    intro n
    have hA : MeasurableSet (f ⁻¹' (B n)) := hf (hB_open n).measurableSet
    obtain ⟨F, hFA, _, hFc, hFμ⟩ :=
      hA.exists_isCompact_isClosed_sdiff_lt (measure_ne_top μ _) (h_term_pos n)
    obtain ⟨G, hGA, _, hGc, hGμ⟩ :=
      hA.compl.exists_isCompact_isClosed_sdiff_lt (measure_ne_top μ _) (h_term_pos n)
    exact ⟨F, G, hFA, hFc, hFμ, hGA, hGc, hGμ⟩
  choose F G hFA hFc hFμ hGA hGc hGμ using h_approx
  let K₁ : Set X := ⋂ n : ℕ, (F n ∪ G n)
  have hK₁_closed : IsClosed K₁ := isClosed_iInter fun n => (hFc n).union (hGc n)
  let K : Set X := K₀ ∩ K₁
  refine ⟨K, hK₀_comp.inter_right hK₁_closed, hK₀_closed.inter hK₁_closed, ?_, ?_⟩
  · have h_compl_K₁ : K₁ᶜ ⊆ ⋃ n : ℕ, (((f ⁻¹' (B n)) \ F n) ∪ ((f ⁻¹' (B n))ᶜ \ G n)) := by
      intro x hx
      simp only [K₁, compl_iInter, mem_iUnion, mem_compl_iff, mem_union, not_or] at hx ⊢
      rcases hx with ⟨n, hxF, hxG⟩
      refine ⟨n, ?_⟩
      by_cases hfx : x ∈ f ⁻¹' (B n)
      · exact Or.inl ⟨hfx, hxF⟩
      · exact Or.inr ⟨hfx, hxG⟩
    have h_meas_K₁ : μ K₁ᶜ ≤ ∑' n : ℕ, ((ε' / 2) / 2 ^ (n + 3) + (ε' / 2) / 2 ^ (n + 3)) := by
      calc
        μ K₁ᶜ ≤ μ (⋃ n : ℕ, (((f ⁻¹' (B n)) \ F n) ∪ ((f ⁻¹' (B n))ᶜ \ G n))) :=
          measure_mono h_compl_K₁
        _ ≤ ∑' n : ℕ, μ (((f ⁻¹' (B n)) \ F n) ∪ ((f ⁻¹' (B n))ᶜ \ G n)) :=
          measure_iUnion_le _
        _ ≤ ∑' n : ℕ, (μ ((f ⁻¹' (B n)) \ F n) + μ (((f ⁻¹' (B n))ᶜ) \ G n)) :=
          tsum_le_tsum (fun n => measure_union_le _ _)
        _ ≤ ∑' n : ℕ, ((ε' / 2) / 2 ^ (n + 3) + (ε' / 2) / 2 ^ (n + 3)) := by
          refine tsum_le_tsum (fun n => add_le_add ?_ ?_)
          · have h_eq : (ε' / 2) / 2 ^ (n + 3) = ε' / 2 ^ (n + 4) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
                ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
                mul_comm (2 : ℝ≥0∞) (2 ^ (n + 3)), ← pow_succ,
                show n + 3 + 1 = n + 4 from rfl, ← div_eq_mul_inv]
            rw [h_eq]; exact (hFμ n).le
          · have h_eq : (ε' / 2) / 2 ^ (n + 3) = ε' / 2 ^ (n + 4) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
                ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
                mul_comm (2 : ℝ≥0∞) (2 ^ (n + 3)), ← pow_succ,
                show n + 3 + 1 = n + 4 from rfl, ← div_eq_mul_inv]
            rw [h_eq]; exact (hGμ n).le
    rw [tsum_two_pow_inv_add_three (ε' / 2)] at h_meas_K₁
    have h_half_lt : (ε' / 2) / 2 < ε' / 2 :=
      ENNReal.half_lt_self hε'_half_ne (ENNReal.div_ne_top hε'_top (by norm_num))
    calc
      μ Kᶜ = μ (K₀ᶜ ∪ K₁ᶜ) := by rw [compl_inter]
      _ ≤ μ K₀ᶜ + μ K₁ᶜ := measure_union_le _ _
      _ < ε' / 2 + ε' / 2 := ENNReal.add_lt_add hK₀μ (lt_of_le_of_lt h_meas_K₁ h_half_lt)
      _ = ε' := ENNReal.add_halves ε'
      _ ≤ ε := hε'_le
  · have h_cont₁ : ContinuousOn f K₁ := by
      refine continuousOn_of_basis_compl_open hB_basis fun n =>
        ⟨(G n)ᶜ, (hGc n).isOpen_compl, ?_⟩
      ext x
      simp only [mem_inter_iff, mem_compl_iff]
      constructor
      · rintro ⟨hxK, hfx⟩
        refine ⟨hxK, fun hxG => hGA n hxG hfx⟩
      · rintro ⟨hxK, hxG⟩
        refine ⟨hxK, ?_⟩
        have hxFG : x ∈ F n ∪ G n := Set.mem_iInter.mp hxK n
        rcases hxFG with hxF | hxG'
        · exact hFA n hxF
        · exact absurd hxG' hxG
    exact h_cont₁.mono inter_subset_right

/-- **Luzin's Theorem (Real-Valued Specialization)**:
For a finite weakly regular measure `μ` on a topological space `X` with `[OpensMeasurableSpace X]`
and a measurable function `f : X → ℝ`, for every `ε > 0` there exists a closed set `K ⊆ X`
such that `μ Kᶜ < ε` and `f` is continuous on `K`. -/
theorem luzin_real {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {f : X → ℝ} (hf : Measurable f) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set X, IsClosed K ∧ μ Kᶜ < ε ∧ ContinuousOn f K :=
  luzin_closed hf hε

/-- **Luzin's Theorem (a.e.-Measurable Form)**:
For a finite weakly regular measure `μ` on a topological space `X` with `[OpensMeasurableSpace X]`
and an `AEMeasurable` function `f : X → Y` into a second-countable topological space `Y` with
`[OpensMeasurableSpace Y]`, for every `ε > 0` there exists a closed set `K ⊆ X` such that
`μ Kᶜ < ε` and `f` is continuous on `K`. -/
theorem luzin_ae_measurable {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {f : X → Y} (hf : AEMeasurable f μ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set X, IsClosed K ∧ μ Kᶜ < ε ∧ ContinuousOn f K := by
  let g := hf.mk f
  have hg_meas : Measurable g := hf.measurable_mk
  have h_ae : ∀ᵐ x ∂μ, f x = g x := hf.ae_eq_mk
  let N : Set X := toMeasurable μ { x | f x ≠ g x }
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ _
  have hN_zero : μ N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp h_ae
  let ε' : ℝ≥0∞ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hε'_top : ε' ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
  have hε'_half_pos : 0 < ε' / 2 := ENNReal.div_pos hε'_pos.ne' (by norm_num)
  have hε'_half_ne : ε' / 2 ≠ 0 := hε'_half_pos.ne'
  obtain ⟨K₁, hK₁_closed, hK₁μ, hK₁_cont⟩ := luzin_closed (μ := μ) hg_meas hε'_half_pos
  obtain ⟨K₂, hK₂_sub, hK₂_closed, hK₂μ⟩ :=
    MeasurableSet.exists_isClosed_sdiff_lt (μ := μ) hN_meas.compl (measure_ne_top μ _) hε'_half_ne
  refine ⟨K₁ ∩ K₂, hK₁_closed.inter hK₂_closed, ?_, ?_⟩
  · have h_compl_K₂ : μ K₂ᶜ < ε' / 2 := by
      have h_sub : K₂ᶜ ⊆ (Nᶜ \ K₂) ∪ N := fun x hx => by
        by_cases hxN : x ∈ N
        · exact Or.inr hxN
        · exact Or.inl ⟨hxN, hx⟩
      calc
        μ K₂ᶜ ≤ μ ((Nᶜ \ K₂) ∪ N) := measure_mono h_sub
        _ ≤ μ (Nᶜ \ K₂) + μ N := measure_union_le _ _
        _ = μ (Nᶜ \ K₂) := by rw [hN_zero, add_zero]
        _ < ε' / 2 := hK₂μ
    calc
      μ (K₁ ∩ K₂)ᶜ = μ (K₁ᶜ ∪ K₂ᶜ) := by rw [compl_inter]
      _ ≤ μ K₁ᶜ + μ K₂ᶜ := measure_union_le _ _
      _ < ε' / 2 + ε' / 2 := ENNReal.add_lt_add hK₁μ h_compl_K₂
      _ = ε' := ENNReal.add_halves ε'
      _ ≤ ε := min_le_left ε 1
  · have h_eq_on : Set.EqOn f g (K₁ ∩ K₂) := fun x hx => by
      by_contra h_ne
      have hxN : x ∈ N := subset_toMeasurable μ _ h_ne
      exact hK₂_sub hx.2 hxN
    exact (hK₁_cont.mono inter_subset_left).congr h_eq_on

end LuzinTheorem
