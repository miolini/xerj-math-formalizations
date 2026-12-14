module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Stein-Stromberg Theorem (Dimension-Independent Maximal Bounds)

This file formalizes the core analytic machinery of the **Stein-Stromberg theorem**:
1. **1D Centered Hardy-Littlewood Maximal Operator** (`hlMaximal1D`):
   - `hlMaximal1D_weak_one_one`: Weak `(1, 1)` bound on `ℝ` with constant `≤ 2`, proved via a
     2-coloring / interval-selection covering lemma (`interval_two_color_cover`) for open
     intervals on `ℝ`.
   - `hlMaximal1D_strong_Lp`: Marcinkiewicz strong `(p, p)` bound for `1 < p` via layer-cake
     integration and Tonelli's theorem, with explicit constant
     `C_p = (2^(p + 1) * p / (p - 1))^(1 / p)`.
2. **Minkowski's Integral Inequality** (`minkowski_lintegral_le`):
   - General `L^p` Minkowski integral inequality for `ℝ≥0∞`-valued measurable kernels on
     `σ`-finite measure spaces for `1 ≤ p`.
3. **Stein's Dimension-Independent `L^p(ℝ^d)` Bound**:
   - `dirMaximal_strong_Lp`: For any unit direction `θ` in `EuclideanSpace ℝ (Fin d)`, the
     centered directional maximal operator `dirMaximal f θ` satisfies the exact same `L^p` bound
     with constant `C_p` independent of the dimension `d` and direction `θ`.
   - `dirMaximalAvg_strong_Lp`: Averaging `dirMaximal f θ` over any probability measure `σ` on the
     unit sphere `S^{d-1}` yields a dimension-independent `L^p(ℝ^d)` bound with constant `C_p`
     via Minkowski's integral inequality.
-/

public section

open scoped ENNReal MeasureTheory Topology
open MeasureTheory Set

namespace SteinStromberg

/-! ## Section 1: 1D Hardy-Littlewood Maximal Operator and Weak (1, 1) Bound -/

/-- The 1D centered Hardy-Littlewood maximal operator on `ℝ` (taking values in `ℝ≥0∞`). -/
noncomputable def hlMaximal1D (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ r : { r : ℝ // 0 < r },
    (ENNReal.ofReal (2 * r.1))⁻¹ * ∫⁻ t in Set.Ioo (x - r.1) (x + r.1), (‖f t‖₊ : ℝ≥0∞)

/-- The superlevel set `{x | α < hlMaximal1D f x}` is open in `ℝ` for every `f : ℝ → ℝ` and `α`. -/
theorem isOpen_hlMaximal1D_gt (f : ℝ → ℝ) (α : ℝ≥0∞) :
    IsOpen {x : ℝ | α < hlMaximal1D f x} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  simp only [hlMaximal1D, lt_iSup_iff] at hx
  obtain ⟨⟨r, hr⟩, hxr⟩ := hx
  let I := ∫⁻ t in Set.Ioo (x - r) (x + r), (‖f t‖₊ : ℝ≥0∞)
  have hI_pos : 0 < I := by
    by_contra h0
    have hI0 : I = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    simp [I, hI0] at hxr
  have h_ex_r' : ∃ r' : ℝ, r < r' ∧ α < (ENNReal.ofReal (2 * r'))⁻¹ * I := by
    by_cases hI_top : I = ⊤
    · refine ⟨r + 1, by linarith, ?_⟩
      have hne : (ENNReal.ofReal (2 * (r + 1)))⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
      rw [hI_top, ENNReal.mul_top hne]
      exact lt_top_iff_ne_top.mpr (ne_top_of_lt hxr)
    · have hα_top : α ≠ ⊤ := ne_top_of_lt hxr
      have h_real : α.toReal < (2 * r)⁻¹ * I.toReal := by
        have h_lt := ENNReal.toReal_strict_mono (by
          rw [← ENNReal.ofReal_inv_of_pos (by linarith)]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_top) hxr
        rwa [ENNReal.toReal_mul, ← ENNReal.ofReal_inv_of_pos (by linarith),
          ENNReal.toReal_ofReal (by positivity)] at h_lt
      have h_cont : ContinuousAt (fun r' : ℝ => (2 * r')⁻¹ * I.toReal) r :=
        ((continuousAt_const.mul continuousAt_id).inv₀ (by simp; linarith)).mul continuousAt_const
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (h_cont.eventually (lt_mem_nhds h_real))
      have hr'_pos : 0 < r + δ / 2 := by linarith
      refine ⟨r + δ / 2, by linarith, ?_⟩
      have h_real' : α.toReal < (2 * (r + δ / 2))⁻¹ * I.toReal := by
        apply hδ
        rw [Real.dist_eq, show (r + δ / 2) - r = δ / 2 by ring, abs_of_pos (by linarith)]
        linarith
      have hI_pos_real : 0 < I.toReal := ENNReal.toReal_pos hI_pos.ne' hI_top
      rw [← ENNReal.ofReal_toReal hα_top, ← ENNReal.ofReal_toReal hI_top,
        ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr h_real'
  obtain ⟨r', hr', h_sub⟩ := h_ex_r'
  have hr'_pos : 0 < r' := lt_trans hr hr'
  refine ⟨Set.Ioo (x - (r' - r)) (x + (r' - r)), ?_, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
  intro y hy
  have h_Ioo_sub : Set.Ioo (x - r) (x + r) ⊆ Set.Ioo (y - r') (y + r') := by
    intro t ht
    exact ⟨by linarith [ht.1, hy.2], by linarith [ht.2, hy.1]⟩
  have hI_le : I ≤ ∫⁻ t in Set.Ioo (y - r') (y + r'), (‖f t‖₊ : ℝ≥0∞) :=
    lintegral_mono_set h_Ioo_sub
  calc α < (ENNReal.ofReal (2 * r'))⁻¹ * I := h_sub
    _ ≤ (ENNReal.ofReal (2 * r'))⁻¹ * ∫⁻ t in Set.Ioo (y - r') (y + r'), (‖f t‖₊ : ℝ≥0∞) := by gcongr
    _ ≤ hlMaximal1D f y := le_iSup (fun s : { s : ℝ // 0 < s } =>
        (ENNReal.ofReal (2 * s.1))⁻¹ * ∫⁻ t in Set.Ioo (y - s.1) (y + s.1), (‖f t‖₊ : ℝ≥0∞))
        ⟨r', hr'_pos⟩

/-- `hlMaximal1D f` is Borel measurable for any function `f : ℝ → ℝ`. -/
theorem measurable_hlMaximal1D (f : ℝ → ℝ) : Measurable (hlMaximal1D f) :=
  measurable_of_Ioi fun α => (isOpen_hlMaximal1D_gt f α).measurableSet

/-- **2-Coloring Interval Selection Lemma**: Any finite family of nonempty open intervals
`(a i, b i)` in `ℝ` contains two disjoint subfamilies `s₁, s₂` such that the intervals in `s₁`
are pairwise disjoint, the intervals in `s₂` are pairwise disjoint, and `s₁ ∪ s₂` covers the
same union as `s`. -/
lemma interval_two_color_cover {ι : Type*} [DecidableEq ι] (a b : ι → ℝ) :
    ∀ (s : Finset ι), (∀ i ∈ s, a i < b i) →
      ∃ s₁ s₂ : Finset ι,
        s₁ ⊆ s ∧ s₂ ⊆ s ∧ Disjoint s₁ s₂ ∧
        (s₁ : Set ι).PairwiseDisjoint (fun i => Set.Ioo (a i) (b i)) ∧
        (s₂ : Set ι).PairwiseDisjoint (fun i => Set.Ioo (a i) (b i)) ∧
        (⋃ i ∈ s, Set.Ioo (a i) (b i)) ⊆
          (⋃ i ∈ s₁, Set.Ioo (a i) (b i)) ∪ (⋃ i ∈ s₂, Set.Ioo (a i) (b i)) := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hab
    by_cases hs_empty : s = ∅
    · subst hs_empty
      exact ⟨∅, ∅, Subset.rfl, Subset.rfl, Finset.disjoint_empty_left _, by simp, by simp, by simp⟩
    · have hs_ne : s.Nonempty := Finset.ne_empty_iff_nonempty.mp hs_empty
      -- Choose `i₀ ∈ s` minimizing `a i`, and among minimizers maximizing `b i`.
      obtain ⟨m, hm_mem, hm_min⟩ := s.exists_min_image a hs_ne
      let s_min := s.filter (fun i => a i = a m)
      have hs_min_ne : s_min.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm_mem, rfl⟩⟩
      obtain ⟨i₀, hi₀_fmem, hi₀_max⟩ := s_min.exists_max_image b hs_min_ne
      have hi₀_mem : i₀ ∈ s := (Finset.mem_filter.mp hi₀_fmem).1
      have hi₀_a_eq : a i₀ = a m := (Finset.mem_filter.mp hi₀_fmem).2
      have hi₀_a_min : ∀ i ∈ s, a i₀ ≤ a i := fun i hi => by rw [hi₀_a_eq]; exact hm_min i hi
      have hi₀_b_max : ∀ i ∈ s, a i = a i₀ → b i ≤ b i₀ := fun i hi ha =>
        hi₀_max i (Finset.mem_filter.mpr ⟨hi, ha.trans hi₀_a_eq⟩)
      -- `s'` consists of intervals extending strictly past `b i₀`.
      let s' := s.filter (fun i => b i₀ < b i)
      have hs'_sub : s' ⊆ s := Finset.filter_subset _ _
      have hi₀_not_s' : i₀ ∉ s' := fun h => lt_irrefl (b i₀) (Finset.mem_filter.mp h).2
      -- Any `i ∈ s \ s'` is contained in `Ioo (a i₀) (b i₀)`.
      have h_cov_drop : ∀ i ∈ s, i ∉ s' →
          Set.Ioo (a i) (b i) ⊆ Set.Ioo (a i₀) (b i₀) := by
        intro i hi his' x hx
        have hbi : b i ≤ b i₀ := not_lt.mp (fun hlt => his' (Finset.mem_filter.mpr ⟨hi, hlt⟩))
        exact ⟨lt_of_le_of_lt (hi₀_a_min i hi) hx.1, lt_of_lt_of_le hx.2 hbi⟩
      by_cases h_ov : ∃ j ∈ s', a j < b i₀
      · -- Case 2: Some interval in `s'` overlaps `Ioo (a i₀) (b i₀)`.
        let s_ov := s'.filter (fun j => a j < b i₀)
        have hs_ov_ne : s_ov.Nonempty := by
          obtain ⟨j, hj, hja⟩ := h_ov
          exact ⟨j, Finset.mem_filter.mpr ⟨hj, hja⟩⟩
        obtain ⟨i₁, hi₁_fmem, hi₁_max⟩ := s_ov.exists_max_image b hs_ov_ne
        have hi₁_s' : i₁ ∈ s' := (Finset.mem_filter.mp hi₁_fmem).1
        have hi₁_mem : i₁ ∈ s := hs'_sub hi₁_s'
        have hi₁_a_lt : a i₁ < b i₀ := (Finset.mem_filter.mp hi₁_fmem).2
        have hi₁_b_gt : b i₀ < b i₁ := (Finset.mem_filter.mp hi₁_s').2
        let s'' := s'.filter (fun j => b i₁ < b j)
        let u := insert i₁ s''
        have hu_ssub : u ⊂ s := by
          refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨i₀, hi₀_mem, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj''
            · exact hi₁_mem
            · exact hs'_sub (Finset.mem_filter.mp hj'').1
          · intro hi₀u
            rcases Finset.mem_insert.mp hi₀u with h01 | hi₀''
            · rw [h01] at hi₁_b_gt; exact lt_irrefl _ hi₁_b_gt
            · exact hi₀_not_s' (Finset.mem_filter.mp hi₀'').1
        have hu_ab : ∀ j ∈ u, a j < b j := fun j hj => hab j (hu_ssub.1 hj)
        obtain ⟨t₁, t₂, ht₁_sub, ht₂_sub, ht_disj, ht₁_pw, ht₂_pw, hu_cov⟩ := ih u hu_ssub hu_ab
        -- Every `j ∈ s''` has `b i₀ ≤ a j`, so `Ioo (a i₀) (b i₀)` is disjoint from `Ioo (a j) (b j)`.
        have hi₀_disj_s'' : ∀ j ∈ s'', Disjoint (Set.Ioo (a i₀) (b i₀)) (Set.Ioo (a j) (b j)) := by
          intro j hj''
          have hj_s' : j ∈ s' := (Finset.mem_filter.mp hj'').1
          have hjb : b i₁ < b j := (Finset.mem_filter.mp hj'').2
          have hja : b i₀ ≤ a j := by
            by_contra hlt
            push Not at hlt
            have hle := hi₁_max j (Finset.mem_filter.mpr ⟨hj_s', hlt⟩)
            linarith
          exact Set.disjoint_left.mpr fun x hx0 hxj => by linarith [hx0.2, hxj.1]
        -- Helper: `Ioo (a j) (b j) ⊆ Ioo (a i₀) (b i₀) ∪ Ioo (a i₁) (b i₁)` for `j ∈ s' \ s''`.
        have h_cov_mid : ∀ j ∈ s', j ∉ s'' →
            Set.Ioo (a j) (b j) ⊆ Set.Ioo (a i₀) (b i₀) ∪ Set.Ioo (a i₁) (b i₁) := by
          intro j hj_s' hj'' x hx
          have hjb : b j ≤ b i₁ := not_lt.mp (fun hlt => hj'' (Finset.mem_filter.mpr ⟨hj_s', hlt⟩))
          by_cases hxb : x < b i₀
          · exact Or.inl ⟨lt_of_le_of_lt (hi₀_a_min j (hs'_sub hj_s')) hx.1, hxb⟩
          · push Not at hxb
            exact Or.inr ⟨lt_of_lt_of_le hi₁_a_lt hxb, lt_of_lt_of_le hx.2 hjb⟩
        -- Helper: inserting `i₀` into a `t ⊆ s''` preserves pairwise disjointness.
        have ins_pw : ∀ (t : Finset ι), (∀ j ∈ t, j ∈ s'') →
            (t : Set ι).PairwiseDisjoint (fun k => Set.Ioo (a k) (b k)) →
            ((insert i₀ t : Finset ι) : Set ι).PairwiseDisjoint (fun k => Set.Ioo (a k) (b k)) := by
          intro t ht_s'' ht_pw
          rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
          refine ⟨ht_pw, fun j hj _ => ?_⟩
          exact hi₀_disj_s'' j (ht_s'' j hj)
        -- Place `i₀` in whichever of `t₁, t₂` does not contain `i₁`.
        by_cases hi₁_t₁ : i₁ ∈ t₁
        · have hi₁_not_t₂ : i₁ ∉ t₂ := fun h => Finset.disjoint_left.mp ht_disj hi₁_t₁ h
          have ht₂_s'' : ∀ j ∈ t₂, j ∈ s'' := fun j hj => by
            rcases Finset.mem_insert.mp (ht₂_sub hj) with rfl | hj''
            · exact absurd hj hi₁_not_t₂
            · exact hj''
          refine ⟨t₁, insert i₀ t₂, ?_, ?_, ?_, ht₁_pw, ins_pw t₂ ht₂_s'' ht₂_pw, ?_⟩
          · exact ht₁_sub.trans hu_ssub.1
          · exact Finset.insert_subset_iff.mpr ⟨hi₀_mem, ht₂_sub.trans hu_ssub.1⟩
          · refine Finset.disjoint_insert_right.mpr ⟨?_, ht_disj⟩
            intro hi₀t₁
            exact absurd (hu_ssub.1 (ht₁_sub hi₀t₁)) (fun _ => by
              rcases Finset.mem_insert.mp (ht₁_sub hi₀t₁) with h01 | hi₀''
              · rw [h01] at hi₁_b_gt; exact lt_irrefl _ hi₁_b_gt
              · exact hi₀_not_s' (Finset.mem_filter.mp hi₀'').1)
          · intro x hx
            simp only [Set.mem_iUnion, exists_prop] at hx
            obtain ⟨j, hj, hxj⟩ := hx
            by_cases hjs' : j ∈ s'
            · by_cases hjs'' : j ∈ s''
              · have hxu : x ∈ ⋃ k ∈ u, Set.Ioo (a k) (b k) :=
                  Set.mem_biUnion (Finset.mem_insert_of_mem hjs'') hxj
                rcases hu_cov hxu with hx1 | hx2
                · exact Or.inl hx1
                · simp only [Set.mem_iUnion, exists_prop] at hx2
                  rcases hx2 with ⟨k, hk, hkx⟩
                  exact Or.inr (Set.mem_biUnion (Finset.mem_insert_of_mem hk) hkx)
              · rcases h_cov_mid j hjs' hjs'' hxj with hx0 | hx1
                · exact Or.inr (Set.mem_biUnion (Finset.mem_insert_self _ _) hx0)
                · have hxu : x ∈ ⋃ k ∈ u, Set.Ioo (a k) (b k) :=
                    Set.mem_biUnion (Finset.mem_insert_self _ _) hx1
                  rcases hu_cov hxu with h1 | h2
                  · exact Or.inl h1
                  · simp only [Set.mem_iUnion, exists_prop] at h2
                    rcases h2 with ⟨k, hk, hkx⟩
                    exact Or.inr (Set.mem_biUnion (Finset.mem_insert_of_mem hk) hkx)
            · exact Or.inr (Set.mem_biUnion (Finset.mem_insert_self _ _) (h_cov_drop j hj hjs' hxj))
        · have ht₁_s'' : ∀ j ∈ t₁, j ∈ s'' := fun j hj => by
            rcases Finset.mem_insert.mp (ht₁_sub hj) with rfl | hj''
            · exact absurd hj hi₁_t₁
            · exact hj''
          refine ⟨insert i₀ t₁, t₂, ?_, ?_, ?_, ins_pw t₁ ht₁_s'' ht₁_pw, ht₂_pw, ?_⟩
          · exact Finset.insert_subset_iff.mpr ⟨hi₀_mem, ht₁_sub.trans hu_ssub.1⟩
          · exact ht₂_sub.trans hu_ssub.1
          · refine Finset.disjoint_insert_left.mpr ⟨?_, ht_disj⟩
            intro hi₀t₂
            rcases Finset.mem_insert.mp (ht₂_sub hi₀t₂) with h01 | hi₀''
            · rw [h01] at hi₁_b_gt; exact lt_irrefl _ hi₁_b_gt
            · exact hi₀_not_s' (Finset.mem_filter.mp hi₀'').1
          · intro x hx
            simp only [Set.mem_iUnion, exists_prop] at hx
            obtain ⟨j, hj, hxj⟩ := hx
            by_cases hjs' : j ∈ s'
            · by_cases hjs'' : j ∈ s''
              · have hxu : x ∈ ⋃ k ∈ u, Set.Ioo (a k) (b k) :=
                  Set.mem_biUnion (Finset.mem_insert_of_mem hjs'') hxj
                rcases hu_cov hxu with hx1 | hx2
                · simp only [Set.mem_iUnion, exists_prop] at hx1
                  exact Or.inl (Set.mem_biUnion (Finset.mem_insert_of_mem hx1.choose_spec.1)
                    hx1.choose_spec.2)
                · exact Or.inr hx2
              · rcases h_cov_mid j hjs' hjs'' hxj with hx0 | hx1
                · exact Or.inl (Set.mem_biUnion (Finset.mem_insert_self _ _) hx0)
                · have hxu : x ∈ ⋃ k ∈ u, Set.Ioo (a k) (b k) :=
                    Set.mem_biUnion (Finset.mem_insert_self _ _) hx1
                  rcases hu_cov hxu with h1 | h2
                  · simp only [Set.mem_iUnion, exists_prop] at h1
                    exact Or.inl (Set.mem_biUnion (Finset.mem_insert_of_mem h1.choose_spec.1)
                      h1.choose_spec.2)
                  · exact Or.inr h2
            · exact Or.inl (Set.mem_biUnion (Finset.mem_insert_self _ _) (h_cov_drop j hj hjs' hxj))
      · -- Case 1: No interval in `s'` overlaps `Ioo (a i₀) (b i₀)`.
        push Not at h_ov
        have hs'_ssub : s' ⊂ s :=
          Finset.ssubset_iff_of_subset hs'_sub |>.mpr ⟨i₀, hi₀_mem, hi₀_not_s'⟩
        obtain ⟨t₁, t₂, ht₁_sub, ht₂_sub, ht_disj, ht₁_pw, ht₂_pw, hs'_cov⟩ :=
          ih s' hs'_ssub (fun j hj => hab j (hs'_sub hj))
        have hi₀_disj_s' : ∀ j ∈ s', Disjoint (Set.Ioo (a i₀) (b i₀)) (Set.Ioo (a j) (b j)) := by
          intro j hj
          exact Set.disjoint_left.mpr fun x hx0 hxj => by linarith [hx0.2, hxj.1, h_ov j hj]
        have ht₁_pw' :
            ((insert i₀ t₁ : Finset ι) : Set ι).PairwiseDisjoint (fun k => Set.Ioo (a k) (b k)) := by
          rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
          exact ⟨ht₁_pw, fun j hj _ => hi₀_disj_s' j (ht₁_sub hj)⟩
        refine ⟨insert i₀ t₁, t₂, Finset.insert_subset_iff.mpr ⟨hi₀_mem, ht₁_sub.trans hs'_sub⟩,
          ht₂_sub.trans hs'_sub, ?_, ht₁_pw', ht₂_pw, ?_⟩
        · exact Finset.disjoint_insert_left.mpr ⟨fun hi₀t₂ => hi₀_not_s' (ht₂_sub hi₀t₂), ht_disj⟩
        · intro x hx
          simp only [Set.mem_iUnion, exists_prop] at hx
          obtain ⟨j, hj, hxj⟩ := hx
          by_cases hjs' : j ∈ s'
          · have hxs' : x ∈ ⋃ k ∈ s', Set.Ioo (a k) (b k) := Set.mem_biUnion hjs' hxj
            rcases hs'_cov hxs' with h1 | h2
            · simp only [Set.mem_iUnion, exists_prop] at h1
              exact Or.inl (Set.mem_biUnion (Finset.mem_insert_of_mem h1.choose_spec.1)
                h1.choose_spec.2)
            · exact Or.inr h2
          · exact Or.inl (Set.mem_biUnion (Finset.mem_insert_self _ _) (h_cov_drop j hj hjs' hxj))

/-- Weak `(1, 1)` bound on compact subsets of `{x | α < hlMaximal1D f x}`. -/
lemma hlMaximal1D_weak_one_one_compact (f : ℝ → ℝ) {α : ℝ≥0∞}
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ {x : ℝ | α < hlMaximal1D f x}) :
    α * volume K ≤ 2 * ∫⁻ t, (‖f t‖₊ : ℝ≥0∞) := by
  have h_ex : ∀ x ∈ K, ∃ r : { r : ℝ // 0 < r },
      α * ENNReal.ofReal (2 * r.1) ≤ ∫⁻ t in Set.Ioo (x - r.1) (x + r.1), (‖f t‖₊ : ℝ≥0∞) := by
    intro x hx
    have hlt := hK_sub hx
    simp only [hlMaximal1D, lt_iSup_iff] at hlt
    obtain ⟨r, hr⟩ := hlt
    refine ⟨r, ?_⟩
    rw [← ENNReal.div_eq_inv_mul] at hr
    exact ENNReal.mul_le_of_le_div hr.le
  choose r_fn hr_fn using h_ex
  have h_open_cov : K ⊆ ⋃ x : K, Set.Ioo (x.1 - (r_fn x.1 x.2).1) (x.1 + (r_fn x.1 x.2).1) := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have hrpos := (r_fn x hx).2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun x : K => Set.Ioo (x.1 - (r_fn x.1 x.2).1) (x.1 + (r_fn x.1 x.2).1))
    (fun _ => isOpen_Ioo) h_open_cov
  let a : K → ℝ := fun x => x.1 - (r_fn x.1 x.2).1
  let b : K → ℝ := fun x => x.1 + (r_fn x.1 x.2).1
  have hab : ∀ x ∈ s, a x < b x := fun x _ => by
    dsimp only [a, b]; linarith [(r_fn x.1 x.2).2]
  obtain ⟨s₁, s₂, hs₁, hs₂, _, hs₁_pw, hs₂_pw, hs_cov⟩ := interval_two_color_cover a b s hab
  have hK_cov : K ⊆ (⋃ x ∈ s₁, Set.Ioo (a x) (b x)) ∪ (⋃ x ∈ s₂, Set.Ioo (a x) (b x)) :=
    hs.trans hs_cov
  have h_vol_K : volume K ≤ (∑ x ∈ s₁, volume (Set.Ioo (a x) (b x))) +
      (∑ x ∈ s₂, volume (Set.Ioo (a x) (b x))) := by
    calc volume K
        ≤ volume ((⋃ x ∈ s₁, Set.Ioo (a x) (b x)) ∪ (⋃ x ∈ s₂, Set.Ioo (a x) (b x))) :=
          measure_mono hK_cov
      _ ≤ volume (⋃ x ∈ s₁, Set.Ioo (a x) (b x)) + volume (⋃ x ∈ s₂, Set.Ioo (a x) (b x)) :=
          measure_union_le _ _
      _ ≤ (∑ x ∈ s₁, volume (Set.Ioo (a x) (b x))) + (∑ x ∈ s₂, volume (Set.Ioo (a x) (b x))) :=
          add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)
  have h_int_sub : ∀ t : Finset K, t ⊆ s →
      (t : Set K).PairwiseDisjoint (fun x => Set.Ioo (a x) (b x)) →
      α * ∑ x ∈ t, volume (Set.Ioo (a x) (b x)) ≤ ∫⁻ y, (‖f y‖₊ : ℝ≥0∞) := by
    intro t _ ht_pw
    rw [Finset.mul_sum]
    have h_term : ∀ x ∈ t, α * volume (Set.Ioo (a x) (b x)) ≤
        ∫⁻ y in Set.Ioo (a x) (b x), (‖f y‖₊ : ℝ≥0∞) := by
      intro x _
      rw [Real.volume_Ioo]
      have h_len : b x - a x = 2 * (r_fn x.1 x.2).1 := by dsimp only [a, b]; ring
      rw [h_len]
      exact hr_fn x.1 x.2
    calc ∑ x ∈ t, α * volume (Set.Ioo (a x) (b x))
        ≤ ∑ x ∈ t, ∫⁻ y in Set.Ioo (a x) (b x), (‖f y‖₊ : ℝ≥0∞) := Finset.sum_le_sum h_term
      _ = ∫⁻ y in ⋃ x ∈ t, Set.Ioo (a x) (b x), (‖f y‖₊ : ℝ≥0∞) :=
          (lintegral_biUnion_finset ht_pw (fun _ _ => measurableSet_Ioo) _).symm
      _ ≤ ∫⁻ y, (‖f y‖₊ : ℝ≥0∞) := lintegral_mono' Measure.restrict_le_self le_rfl
  calc α * volume K
      ≤ α * ((∑ x ∈ s₁, volume (Set.Ioo (a x) (b x))) +
          (∑ x ∈ s₂, volume (Set.Ioo (a x) (b x)))) := by gcongr
    _ = α * (∑ x ∈ s₁, volume (Set.Ioo (a x) (b x))) +
          α * (∑ x ∈ s₂, volume (Set.Ioo (a x) (b x))) := mul_add _ _ _
    _ ≤ (∫⁻ y, (‖f y‖₊ : ℝ≥0∞)) + (∫⁻ y, (‖f y‖₊ : ℝ≥0∞)) :=
        add_le_add (h_int_sub s₁ hs₁ hs₁_pw) (h_int_sub s₂ hs₂ hs₂_pw)
    _ = 2 * ∫⁻ y, (‖f y‖₊ : ℝ≥0∞) := (two_mul _).symm

/-- **1D Hardy-Littlewood Weak `(1, 1)` Inequality** with constant `≤ 2`. -/
theorem hlMaximal1D_weak_one_one (f : ℝ → ℝ) {α : ℝ≥0∞} (hα : 0 < α) :
    α * volume {x : ℝ | α < hlMaximal1D f x} ≤ 2 * ∫⁻ t, (‖f t‖₊ : ℝ≥0∞) := by
  by_cases hα_top : α = ⊤
  · subst hα_top
    have h_empty : {x : ℝ | (⊤ : ℝ≥0∞) < hlMaximal1D f x} = ∅ := by
      ext x; simp [not_top_lt]
    rw [h_empty, measure_empty, mul_zero]
    exact bot_le
  · have h_open : IsOpen {x : ℝ | α < hlMaximal1D f x} := isOpen_hlMaximal1D_gt f α
    rw [h_open.measure_eq_iSup_isCompact]
    rw [ENNReal.mul_iSup]
    refine iSup_le fun K => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hK_sub => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hK => ?_
    exact hlMaximal1D_weak_one_one_compact f hK hK_sub

/-! ## Section 2: Marcinkiewicz Strong (p, p) Bound in 1D -/

/-- Pointwise subadditivity of `hlMaximal1D` when `f` is measurable. -/
lemma hlMaximal1D_add_le {f g : ℝ → ℝ} (hf : Measurable f) (x : ℝ) :
    hlMaximal1D (fun y => f y + g y) x ≤ hlMaximal1D f x + hlMaximal1D g x := by
  refine iSup_le fun r => ?_
  have h_int : ∫⁻ t in Set.Ioo (x - r.1) (x + r.1), (‖f t + g t‖₊ : ℝ≥0∞) ≤
      (∫⁻ t in Set.Ioo (x - r.1) (x + r.1), (‖f t‖₊ : ℝ≥0∞)) +
      (∫⁻ t in Set.Ioo (x - r.1) (x + r.1), (‖g t‖₊ : ℝ≥0∞)) := by
    calc ∫⁻ t in Set.Ioo (x - r.1) (x + r.1), (‖f t + g t‖₊ : ℝ≥0∞)
        ≤ ∫⁻ t in Set.Ioo (x - r.1) (x + r.1), ((‖f t‖₊ : ℝ≥0∞) + (‖g t‖₊ : ℝ≥0∞)) := by
          refine lintegral_mono fun t => ?_
          calc (‖f t + g t‖₊ : ℝ≥0∞) ≤ ↑(‖f t‖₊ + ‖g t‖₊) := ENNReal.coe_le_coe.mpr (nnNorm_add_le _ _)
            _ = _ := ENNReal.coe_add _ _
      _ = _ := lintegral_add_left (hf.nnNorm.coe_nnreal_ennreal) _
  calc (ENNReal.ofReal (2 * r.1))⁻¹ * ∫⁻ t in Set.Ioo (x - r.1) (x + r.1), (‖f t + g t‖₊ : ℝ≥0∞)
      ≤ (ENNReal.ofReal (2 * r.1))⁻¹ *
          ((∫⁻ t in Set.Ioo (x - r.1) (x + r.1), (‖f t‖₊ : ℝ≥0∞)) +
           (∫⁻ t in Set.Ioo (x - r.1) (x + r.1), (‖g t‖₊ : ℝ≥0∞))) := by gcongr
    _ = (ENNReal.ofReal (2 * r.1))⁻¹ * (∫⁻ t in Set.Ioo (x - r.1) (x + r.1), (‖f t‖₊ : ℝ≥0∞)) +
          (ENNReal.ofReal (2 * r.1))⁻¹ * (∫⁻ t in Set.Ioo (x - r.1) (x + r.1), (‖g t‖₊ : ℝ≥0∞)) :=
        mul_add _ _ _
    _ ≤ hlMaximal1D f x + hlMaximal1D g x :=
        add_le_add (le_iSup (fun s : { s : ℝ // 0 < s } =>
          (ENNReal.ofReal (2 * s.1))⁻¹ * ∫⁻ t in Set.Ioo (x - s.1) (x + s.1), (‖f t‖₊ : ℝ≥0∞)) r)
          (le_iSup (fun s : { s : ℝ // 0 < s } =>
            (ENNReal.ofReal (2 * s.1))⁻¹ * ∫⁻ t in Set.Ioo (x - s.1) (x + s.1), (‖g t‖₊ : ℝ≥0∞)) r)

/-- Pointwise `L^∞` bound for `hlMaximal1D`. -/
lemma hlMaximal1D_le_of_bound {f : ℝ → ℝ} {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M) (x : ℝ) :
    hlMaximal1D f x ≤ ENNReal.ofReal M := by
  refine iSup_le fun ⟨r, hr⟩ => ?_
  have h_int : ∫⁻ t in Set.Ioo (x - r) (x + r), (‖f t‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal M * ENNReal.ofReal (2 * r) := by
    calc ∫⁻ t in Set.Ioo (x - r) (x + r), (‖f t‖₊ : ℝ≥0∞)
        ≤ ∫⁻ _ in Set.Ioo (x - r) (x + r), ENNReal.ofReal M := by
          refine lintegral_mono fun t => ?_
          rw [show (‖f t‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖f t‖ from Real.eNorm_eq_ofReal_abs (f t)]
          exact ENNReal.ofReal_le_ofReal (hf t)
      _ = ENNReal.ofReal M * volume (Set.Ioo (x - r) (x + r)) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal M * ENNReal.ofReal (2 * r) := by
          rw [Real.volume_Ioo, show x + r - (x - r) = 2 * r by ring]
  calc (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ t in Set.Ioo (x - r) (x + r), (‖f t‖₊ : ℝ≥0∞)
      ≤ (ENNReal.ofReal (2 * r))⁻¹ * (ENNReal.ofReal M * ENNReal.ofReal (2 * r)) := by gcongr
    _ = ENNReal.ofReal M * ((ENNReal.ofReal (2 * r))⁻¹ * ENNReal.ofReal (2 * r)) := by ring
    _ = ENNReal.ofReal M := by
        rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top,
          mul_one]

/-- Integral of `p * t ^ (p - 1)` over `Ioo 0 c` for `c ≥ 0`, `p > 0`. -/
lemma lintegral_Ioo_rpow {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) :
    ∫⁻ t in Set.Ioo (0 : ℝ) c, ENNReal.ofReal (p * t ^ (p - 1)) = ENNReal.ofReal (c ^ p) := by
  by_cases hc0 : c = 0
  · subst hc0; simp [Real.zero_rpow hp.ne']
  have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have h_int : IntervalIntegrable (fun t : ℝ => p * t ^ (p - 1)) volume 0 c :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul p
  have h_eq : (∫ t in (0 : ℝ)..c, p * t ^ (p - 1)) = c ^ p := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p - 1)),
      show p - 1 + 1 = p by ring, Real.zero_rpow hp.ne', sub_zero]
    field_simp [hp.ne']
  rw [← h_eq, intervalIntegral.integral_of_le hc, ofReal_integral_eq_lintegral_ofReal h_int.1]
  · exact setLIntegral_congr Ioo_ae_eq_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg hp.le (Real.rpow_nonneg ht.1.le _)

/-- Layer-cake representation for `a ^ p` (`a : ℝ≥0∞`, `0 < p`). -/
lemma ennreal_rpow_eq_lintegral_Ioi (a : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    a ^ p = ∫⁻ t in Set.Ioi (0 : ℝ),
      if ENNReal.ofReal t < a then ENNReal.ofReal (p * t ^ (p - 1)) else 0 := by
  by_cases ha0 : a = 0
  · subst ha0; simp [ENNReal.zero_rpow_of_pos hp]
  by_cases hat : a = ⊤
  · subst hat
    rw [ENNReal.top_rpow_of_pos hp]
    have h_all : ∀ t ∈ Set.Ioi (0 : ℝ),
        (if ENNReal.ofReal t < (⊤ : ℝ≥0∞) then ENNReal.ofReal (p * t ^ (p - 1)) else 0) =
          ENNReal.ofReal (p * t ^ (p - 1)) := fun t _ => by simp [ENNReal.ofReal_lt_top]
    rw [setLIntegral_congr_fun measurableSet_Ioi h_all]
    refine Eq.symm (eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun M hM => ?_))
    have hM_top : M ≠ ⊤ := hM.ne
    let N : ℝ := (M.toReal + 1) ^ (1 / p)
    have hN_pos : 0 < N := Real.rpow_pos_of_pos (by linarith [ENNReal.toReal_nonneg (a := M)]) _
    have hMN : M ≤ ENNReal.ofReal (N ^ p) := by
      have hNp : N ^ p = M.toReal + 1 := by
        dsimp only [N]
        rw [← Real.rpow_mul (by linarith [ENNReal.toReal_nonneg (a := M)]),
          one_div_mul_cancel hp.ne', Real.rpow_one]
      rw [hNp]
      conv_lhs => rw [← ENNReal.ofReal_toReal hM_top]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact hMN.trans ((lintegral_Ioo_rpow hN_pos.le hp).symm.trans_le
      (lintegral_mono_set Set.Ioo_subset_Ioi_self))
  · have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 hat
    have h_ind : ∀ t ∈ Set.Ioi (0 : ℝ),
        (if ENNReal.ofReal t < a then ENNReal.ofReal (p * t ^ (p - 1)) else 0) =
          (Set.Ioo (0 : ℝ) a.toReal).indicator (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t := by
      intro t ht
      have h_iff : ENNReal.ofReal t < a ↔ t < a.toReal := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hat]
        exact ENNReal.ofReal_lt_ofReal_iff ha_pos
      by_cases hta : t < a.toReal
      · simp only [h_iff.mpr hta, ↓reduceIte]
        rw [Set.indicator_of_mem (⟨ht, hta⟩ : t ∈ Set.Ioo 0 a.toReal)]
      · simp only [mt h_iff.mp hta, ↓reduceIte]
        rw [Set.indicator_of_notMem (fun (h : t ∈ Set.Ioo 0 a.toReal) => hta h.2)]
    rw [setLIntegral_congr_fun measurableSet_Ioi h_ind,
      lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self,
      lintegral_Ioo_rpow ha_pos.le hp, ← ENNReal.ofReal_rpow_of_pos ha_pos,
      ENNReal.ofReal_toReal hat]

/-- Layer-cake formula for `ℝ≥0∞`-valued measurable functions. -/
lemma lintegral_rpow_eq_lintegral_meas_lt_ennreal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {g : α → ℝ≥0∞} (hg : Measurable g) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, g x ^ p ∂μ =
      ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < g x} *
        ENNReal.ofReal (t ^ (p - 1)) := by
  have h_step : ∫⁻ x, g x ^ p ∂μ = ∫⁻ x, (∫⁻ t in Set.Ioi (0 : ℝ),
      (if ENNReal.ofReal t < g x then ENNReal.ofReal (p * t ^ (p - 1)) else 0) ∂volume) ∂μ := by
    refine lintegral_congr fun x => ennreal_rpow_eq_lintegral_Ioi (g x) hp
  rw [h_step]
  have h_meas : Measurable (Function.uncurry fun (x : α) (t : ℝ) =>
      if ENNReal.ofReal t < g x then ENNReal.ofReal (p * t ^ (p - 1)) else 0) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst)
    · exact ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_snd.pow_const _))
  rw [lintegral_lintegral_swap h_meas.aemeasurable]
  have h_inner : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫⁻ x, (if ENNReal.ofReal t < g x then ENNReal.ofReal (p * t ^ (p - 1)) else 0) ∂μ) =
        ENNReal.ofReal p * (μ {x | ENNReal.ofReal t < g x} * ENNReal.ofReal (t ^ (p - 1))) := by
    intro t ht
    have h_eq : (fun x => if ENNReal.ofReal t < g x then ENNReal.ofReal (p * t ^ (p - 1)) else 0) =
        {x | ENNReal.ofReal t < g x}.indicator (fun _ => ENNReal.ofReal (p * t ^ (p - 1))) := by
      ext x; simp [Set.indicator]
    rw [h_eq, lintegral_indicator (measurableSet_lt measurable_const hg), lintegral_const,
      Measure.restrict_apply_univ, ENNReal.ofReal_mul hp.le]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h_inner, lintegral_const_mul _]
  have h_anti : Antitone (fun t : ℝ => μ {x | ENNReal.ofReal t < g x}) := fun t₁ t₂ h12 =>
    measure_mono (fun x hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h12) hx)
  exact (h_anti.measurable.mul (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)))

/-- **1D Hardy-Littlewood Marcinkiewicz Strong `(p, p)` Bound** for `1 < p`. -/
theorem hlMaximal1D_strong_Lp (f : ℝ → ℝ) (hf : Measurable f) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, hlMaximal1D f x ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((2 ^ (p + 1) * p / (p - 1)) ^ (1 / p)) *
        (∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have h_const_pos : 0 < 2 ^ (p + 1) * p / (p - 1) := by positivity
  have h_main : ∫⁻ x, hlMaximal1D f x ^ p ≤
      ENNReal.ofReal (2 ^ (p + 1) * p / (p - 1)) * ∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ p := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_ennreal volume (measurable_hlMaximal1D f) hp_pos]
    have h_slice : ∀ t ∈ Set.Ioi (0 : ℝ),
        volume {x : ℝ | ENNReal.ofReal t < hlMaximal1D f x} * ENNReal.ofReal (t ^ (p - 1)) ≤
          ENNReal.ofReal (4 * t ^ (p - 2)) *
            ∫⁻ x, (if t / 2 < ‖f x‖ then (‖f x‖₊ : ℝ≥0∞) else 0) := by
      intro t ht
      have ht_pos : 0 < t := ht
      let f₁ : ℝ → ℝ := fun x => if ‖f x‖ ≤ t / 2 then 0 else f x
      let f₂ : ℝ → ℝ := fun x => if ‖f x‖ ≤ t / 2 then f x else 0
      have hf₁_meas : Measurable f₁ := Measurable.ite (measurableSet_le hf.norm measurable_const) measurable_const hf
      have hf_eq : f = fun x => f₁ x + f₂ x := by
        ext x; dsimp only [f₁, f₂]; split_ifs <;> simp
      have hf₂_bd : ∀ x, ‖f₂ x‖ ≤ t / 2 := fun x => by
        dsimp only [f₂]; split_ifs with h
        · exact h
        · simp; linarith
      have h_sub : {x : ℝ | ENNReal.ofReal t < hlMaximal1D f x} ⊆
          {x : ℝ | ENNReal.ofReal (t / 2) < hlMaximal1D f₁ x} := by
        intro x hx
        have h_add : hlMaximal1D f x ≤ hlMaximal1D f₁ x + hlMaximal1D f₂ x := by
          conv_lhs => rw [hf_eq]
          exact hlMaximal1D_add_le hf₁_meas x
        have h2 : hlMaximal1D f₂ x ≤ ENNReal.ofReal (t / 2) :=
          hlMaximal1D_le_of_bound hf₂_bd x
        have h_t2 : ENNReal.ofReal t = ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
        by_contra h_le
        have h_le' : hlMaximal1D f₁ x ≤ ENNReal.ofReal (t / 2) := not_lt.mp h_le
        have h_contra : hlMaximal1D f x ≤ ENNReal.ofReal t := by
          calc hlMaximal1D f x ≤ hlMaximal1D f₁ x + hlMaximal1D f₂ x := h_add
            _ ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := add_le_add h_le' h2
            _ = ENNReal.ofReal t := h_t2.symm
        exact not_lt_of_ge h_contra hx
      have h_weak := hlMaximal1D_weak_one_one f₁ (α := ENNReal.ofReal (t / 2))
        (ENNReal.ofReal_pos.mpr (by linarith))
      have h_vol_le : volume {x : ℝ | ENNReal.ofReal t < hlMaximal1D f x} ≤
          (ENNReal.ofReal (t / 2))⁻¹ * (2 * ∫⁻ x, (‖f₁ x‖₊ : ℝ≥0∞)) := by
        refine (measure_mono h_sub).trans ?_
        rw [← ENNReal.div_eq_inv_mul]
        exact ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by linarith)).ne')
          (Or.inl ENNReal.ofReal_ne_top) |>.mpr (by rw [mul_comm]; exact h_weak)
      have hf₁_norm : ∀ x, (‖f₁ x‖₊ : ℝ≥0∞) = if t / 2 < ‖f x‖ then (‖f x‖₊ : ℝ≥0∞) else 0 := by
        intro x; dsimp only [f₁]
        by_cases h1 : ‖f x‖ ≤ t / 2
        · simp only [h1, ↓reduceIte, not_lt.mpr h1, nnNorm_zero, ENNReal.coe_zero]
        · simp only [h1, ↓reduceIte, not_le.mp h1]
      simp_rw [hf₁_norm] at h_vol_le
      calc volume {x : ℝ | ENNReal.ofReal t < hlMaximal1D f x} * ENNReal.ofReal (t ^ (p - 1))
          ≤ ((ENNReal.ofReal (t / 2))⁻¹ * (2 * ∫⁻ x, (if t / 2 < ‖f x‖ then (‖f x‖₊ : ℝ≥0∞) else 0))) *
              ENNReal.ofReal (t ^ (p - 1)) := by gcongr
        _ = (ENNReal.ofReal (t / 2)⁻¹ * 2 * ENNReal.ofReal (t ^ (p - 1))) *
              ∫⁻ x, (if t / 2 < ‖f x‖ then (‖f x‖₊ : ℝ≥0∞) else 0) := by
            rw [ENNReal.ofReal_inv_of_pos (by linarith)]; ring
        _ = ENNReal.ofReal (4 * t ^ (p - 2)) *
              ∫⁻ x, (if t / 2 < ‖f x‖ then (‖f x‖₊ : ℝ≥0∞) else 0) := by
            congr 1
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            conv_rhs => rw [show p - 2 = (p - 1) - 1 by ring, Real.rpow_sub ht_pos, Real.rpow_one]
            rw [inv_div]
            ring
    calc ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
          volume {x : ℝ | ENNReal.ofReal t < hlMaximal1D f x} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (4 * t ^ (p - 2)) *
              ∫⁻ x, (if t / 2 < ‖f x‖ then (‖f x‖₊ : ℝ≥0∞) else 0) :=
          mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun t ht => h_slice t ht)
      _ = ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x,
            (if t / 2 < ‖f x‖ then ENNReal.ofReal (4 * t ^ (p - 2)) * (‖f x‖₊ : ℝ≥0∞) else 0) := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
          rw [← lintegral_const_mul _ (Measurable.ite (measurableSet_lt measurable_const hf.norm)
            (hf.nnNorm.coe_nnreal_ennreal) measurable_const)]
          refine lintegral_congr fun x => ?_
          split_ifs <;> simp
      _ = ENNReal.ofReal p * ∫⁻ x, ∫⁻ t in Set.Ioi (0 : ℝ),
            (if t / 2 < ‖f x‖ then ENNReal.ofReal (4 * t ^ (p - 2)) * (‖f x‖₊ : ℝ≥0∞) else 0) := by
          congr 1
          have h_m : Measurable (Function.uncurry fun (t : ℝ) (x : ℝ) =>
              if t / 2 < ‖f x‖ then ENNReal.ofReal (4 * t ^ (p - 2)) * (‖f x‖₊ : ℝ≥0∞) else 0) := by
            refine Measurable.ite ?_ ?_ measurable_const
            · exact measurableSet_lt (measurable_fst.div_const 2) (hf.norm.comp measurable_snd)
            · exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const _))).mul
                ((hf.nnNorm.coe_nnreal_ennreal).comp measurable_snd)
          exact lintegral_lintegral_swap h_m.aemeasurable
      _ = ENNReal.ofReal (2 ^ (p + 1) * p / (p - 1)) * ∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ p := by
          rw [← lintegral_const_mul _ (hf.nnNorm.coe_nnreal_ennreal.pow_const p),
            ← lintegral_const_mul _]
          · refine lintegral_congr fun x => ?_
            by_cases hfx : ‖f x‖ = 0
            · have h_zero : ∀ t ∈ Set.Ioi (0 : ℝ),
                  (if t / 2 < ‖f x‖ then ENNReal.ofReal (4 * t ^ (p - 2)) * (‖f x‖₊ : ℝ≥0∞) else 0) = 0 := by
                intro t ht
                have h_not : ¬ (t / 2 < ‖f x‖) := by linarith [ht.out]
                simp only [h_not, ↓reduceIte]
              rw [setLIntegral_congr_fun measurableSet_Ioi h_zero, lintegral_zero, mul_zero]
              have hnn0 : (‖f x‖₊ : ℝ≥0∞) = 0 := by simp [norm_eq_zero.mp hfx]
              rw [hnn0, ENNReal.zero_rpow_of_pos hp_pos, mul_zero]
            · have hfx_pos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx)
              have h_ind : ∀ t ∈ Set.Ioi (0 : ℝ),
                  (if t / 2 < ‖f x‖ then ENNReal.ofReal (4 * t ^ (p - 2)) * (‖f x‖₊ : ℝ≥0∞) else 0) =
                    (Set.Ioo (0 : ℝ) (2 * ‖f x‖)).indicator
                      (fun t => ENNReal.ofReal (4 * t ^ (p - 2)) * (‖f x‖₊ : ℝ≥0∞)) t := by
                intro t ht
                by_cases hlt : t / 2 < ‖f x‖
                · simp only [hlt, ↓reduceIte]
                  rw [Set.indicator_of_mem (⟨ht, by linarith⟩ : t ∈ Set.Ioo 0 (2 * ‖f x‖))]
                · simp only [hlt, ↓reduceIte]
                  rw [Set.indicator_of_notMem
                    (fun (h : t ∈ Set.Ioo 0 (2 * ‖f x‖)) => hlt (by linarith [h.2]))]
              rw [setLIntegral_congr_fun measurableSet_Ioi h_ind,
                lintegral_indicator measurableSet_Ioo,
                Measure.restrict_restrict measurableSet_Ioo,
                Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
              have h_int_t : ∫⁻ t in Set.Ioo (0 : ℝ) (2 * ‖f x‖), ENNReal.ofReal (4 * t ^ (p - 2)) =
                  ENNReal.ofReal (4 / (p - 1) * (2 * ‖f x‖) ^ (p - 1)) := by
                have h_eq : (fun t : ℝ => 4 * t ^ (p - 2)) =
                    fun t : ℝ => (4 / (p - 1)) * ((p - 1) * t ^ ((p - 1) - 1)) := by
                  ext t
                  have hp1_ne : p - 1 ≠ 0 := by linarith
                  have hm1_ne : -1 + p ≠ 0 := by linarith
                  ring_nf; field_simp [hp1_ne, hm1_ne]; ring
                have h_res := lintegral_Ioo_rpow (c := 2 * ‖f x‖) (p := p - 1) (by linarith) (by linarith)
                calc ∫⁻ t in Set.Ioo (0 : ℝ) (2 * ‖f x‖), ENNReal.ofReal (4 * t ^ (p - 2))
                    = ∫⁻ t in Set.Ioo (0 : ℝ) (2 * ‖f x‖),
                        ENNReal.ofReal (4 / (p - 1)) * ENNReal.ofReal ((p - 1) * t ^ ((p - 1) - 1)) := by
                      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
                      rw [← ENNReal.ofReal_mul (by positivity)]
                      congr 1
                      have hp1_ne : p - 1 ≠ 0 := by linarith
                      have hm1_ne : -1 + p ≠ 0 := by linarith
                      ring_nf; field_simp [hp1_ne, hm1_ne]; ring
                  _ = ENNReal.ofReal (4 / (p - 1)) * ENNReal.ofReal ((2 * ‖f x‖) ^ (p - 1)) := by
                      rw [lintegral_const_mul (ENNReal.ofReal (4 / (p - 1))) (by fun_prop), h_res]
                  _ = ENNReal.ofReal (4 / (p - 1) * (2 * ‖f x‖) ^ (p - 1)) :=
                      (ENNReal.ofReal_mul (by positivity)).symm
              rw [lintegral_mul_const (‖f x‖₊ : ℝ≥0∞) (by fun_prop), h_int_t,
                show (‖f x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖f x‖ from Real.eNorm_eq_ofReal_abs (f x),
                ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul hp_pos.le]
              conv_rhs => rw [ENNReal.ofReal_rpow_of_pos hfx_pos, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [Real.mul_rpow (by norm_num) (by positivity),
                show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
                show p * (2 ^ (2 : ℝ) / (p - 1) * (2 ^ (p - 1) * ‖f x‖ ^ (p - 1)) * ‖f x‖) =
                  (2 ^ (2 : ℝ) * 2 ^ (p - 1)) * (‖f x‖ ^ (p - 1) * ‖f x‖) * (p / (p - 1)) by ring,
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                show (2 : ℝ) + (p - 1) = p + 1 by ring,
                show ‖f x‖ ^ (p - 1) * ‖f x‖ = ‖f x‖ ^ ((p - 1) + 1) by
                  rw [Real.rpow_add hfx_pos, Real.rpow_one],
                show (p - 1) + 1 = p by ring]
              ring
          · exact Measurable.lintegral_prod_right' (Measurable.ite
              (measurableSet_lt (measurable_snd.div_const 2) (hf.norm.comp measurable_fst))
              ((ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_snd.pow_const _))).mul
                ((hf.nnNorm.coe_nnreal_ennreal).comp measurable_fst))
              measurable_const)
  calc (∫⁻ x, hlMaximal1D f x ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal (2 ^ (p + 1) * p / (p - 1)) * ∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow h_main (by positivity)
    _ = ENNReal.ofReal ((2 ^ (p + 1) * p / (p - 1)) ^ (1 / p)) *
          (∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_pos h_const_pos]

/-! ## Section 3: Minkowski's Integral Inequality -/

/-- **Minkowski's Integral Inequality** for `ℝ≥0∞`-valued measurable kernels with `1 ≤ p` and
`IsFiniteMeasure σ`. -/
theorem minkowski_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SigmaFinite μ] (σ : Measure β) [IsFiniteMeasure σ]
    {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, F x y ∂σ) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂σ := by
  by_cases hp1 : p = 1
  · subst hp1
    simp only [ENNReal.rpow_one, one_div, inv_one]
    exact (lintegral_lintegral_swap hF.aemeasurable).le
  have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
  have hp_pos : 0 < p := by linarith
  -- Finite-measure exhaustion + truncation reduces to the case where LHS is finite.
  have h_fin_case : ∀ (G : α → β → ℝ≥0∞), Measurable (Function.uncurry G) →
      (∫⁻ x, (∫⁻ y, G x y ∂σ) ^ p ∂μ) < ⊤ →
      (∫⁻ x, (∫⁻ y, G x y ∂σ) ^ p ∂μ) ^ (1 / p) ≤
        ∫⁻ y, (∫⁻ x, G x y ^ p ∂μ) ^ (1 / p) ∂σ := by
    intro G hG hA_lt
    let I : α → ℝ≥0∞ := fun x => ∫⁻ y, G x y ∂σ
    let A : ℝ≥0∞ := ∫⁻ x, I x ^ p ∂μ
    by_cases hA0 : A = 0
    · dsimp only [A] at hA0; rw [hA0, ENNReal.zero_rpow_of_pos (by positivity)]; exact bot_le
    have hI_meas : Measurable I := hG.lintegral_prod_right'
    let q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := by
      refine Real.HolderConjugate.conjExponent hp_gt
    have hq_pos : 0 < q := hpq.symm.pos
    have h_step : A ≤ (∫⁻ y, (∫⁻ x, G x y ^ p ∂μ) ^ (1 / p) ∂σ) * A ^ (1 / q) := by
      calc A = ∫⁻ x, I x * I x ^ (p - 1) ∂μ := by
            refine lintegral_congr fun x => ?_
            by_cases hx0 : I x = 0
            · simp [hx0, hp_pos]
            by_cases hxt : I x = ⊤
            · simp [hxt, hp_pos, show 0 < p - 1 by linarith]
            symm
            calc I x * I x ^ (p - 1) = I x ^ (1 : ℝ) * I x ^ (p - 1) := by rw [ENNReal.rpow_one]
              _ = I x ^ ((1 : ℝ) + (p - 1)) := (ENNReal.rpow_add _ _ hx0 hxt).symm
              _ = I x ^ p := by ring_nf
        _ = ∫⁻ x, ∫⁻ y, G x y * I x ^ (p - 1) ∂σ ∂μ := by
            refine lintegral_congr fun x => ?_
            exact (lintegral_mul_const _ (hG.comp (measurable_const.prodMk measurable_id))).symm
        _ = ∫⁻ y, ∫⁻ x, G x y * I x ^ (p - 1) ∂μ ∂σ := by
            refine lintegral_lintegral_swap ?_
            exact (hG.mul ((hI_meas.pow_const _).comp measurable_fst)).aemeasurable
        _ ≤ ∫⁻ y, (∫⁻ x, G x y ^ p ∂μ) ^ (1 / p) *
              (∫⁻ x, (I x ^ (p - 1)) ^ q ∂μ) ^ (1 / q) ∂σ := by
            refine lintegral_mono fun y => ?_
            exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
              (hG.comp (measurable_id.prodMk measurable_const)).aemeasurable
              (hI_meas.pow_const _).aemeasurable
        _ = (∫⁻ y, (∫⁻ x, G x y ^ p ∂μ) ^ (1 / p) ∂σ) * A ^ (1 / q) := by
            have h_Iq : (∫⁻ x, (I x ^ (p - 1)) ^ q ∂μ) = A := by
              refine lintegral_congr fun x => ?_
              rw [← ENNReal.rpow_mul, show (p - 1) * q = p by
                dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]]
            rw [h_Iq]
            exact lintegral_mul_const _ ((hG.pow_const p).lintegral_prod_left'.pow_const (1 / p))
    have hAq_pos : A ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hA_lt.ne).ne'
    have hAq_top : A ^ (1 / q) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA_lt.ne).ne
    have hA_split : A = A ^ (1 / p) * A ^ (1 / q) := by
      simp only [one_div]
      rw [← ENNReal.rpow_add _ _ hA0 hA_lt.ne, hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
    conv_lhs at h_step => rw [hA_split]
    calc A ^ (1 / p) = (A ^ (1 / p) * A ^ (1 / q)) * (A ^ (1 / q))⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hAq_pos hAq_top, mul_one]
      _ ≤ ((∫⁻ y, (∫⁻ x, G x y ^ p ∂μ) ^ (1 / p) ∂σ) * A ^ (1 / q)) * (A ^ (1 / q))⁻¹ := by gcongr
      _ = ∫⁻ y, (∫⁻ x, G x y ^ p ∂μ) ^ (1 / p) ∂σ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hAq_pos hAq_top, mul_one]
  -- Approximate `F` from below by bounded truncations supported on `spanningSets μ n`.
  classical
  let G : ℕ → α → β → ℝ≥0∞ := fun n x y =>
    if x ∈ spanningSets μ n then min (F x y) (n : ℝ≥0∞) else 0
  have hG_meas : ∀ n, Measurable (Function.uncurry (G n)) := fun n => by
    change Measurable fun p : α × β => if p.1 ∈ spanningSets μ n then min (F p.1 p.2) (n : ℝ≥0∞) else 0
    exact Measurable.ite ((measurableSet_spanningSets μ n).preimage measurable_fst)
      (hF.min measurable_const) measurable_const
  have hG_mono : Monotone G := fun m n hmn x y => by
    dsimp only [G]
    split_ifs with hm hn hn
    · exact min_le_min le_rfl (Nat.cast_le.mpr hmn)
    · exact absurd (monotone_spanningSets μ hmn hm) hn
    · exact bot_le
    · exact le_rfl
  have hG_sup : ∀ x y, ⨆ n, G n x y = F x y := fun x y => by
    have hx_univ : x ∈ ⋃ i, spanningSets μ i := by rw [iUnion_spanningSets μ]; exact Set.mem_univ x
    obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hx_univ
    refine le_antisymm (iSup_le fun n => by dsimp only [G]; split_ifs; exact min_le_left _ _; exact bot_le) ?_
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    by_cases hct : c = ⊤
    · exact absurd (hct ▸ hc) not_top_lt
    obtain ⟨k, hk⟩ := exists_nat_gt c.toReal
    let m := max n₀ k
    have hm_set : x ∈ spanningSets μ m := monotone_spanningSets μ (le_max_left n₀ k) hn₀
    have hc_le_m : c ≤ (m : ℝ≥0∞) := by
      calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hct).symm
        _ ≤ ENNReal.ofReal (k : ℝ) := ENNReal.ofReal_le_ofReal hk.le
        _ = (k : ℝ≥0∞) := ENNReal.ofReal_natCast k
        _ ≤ (m : ℝ≥0∞) := Nat.cast_le.mpr (le_max_right n₀ k)
    have hc_le_G : c ≤ G m x y := by
      dsimp only [G]; simp only [hm_set, ↓reduceIte]; exact le_min hc.le hc_le_m
    exact hc_le_G.trans (le_iSup (fun n => G n x y) m)
  have hG_fin : ∀ n, ∫⁻ x, (∫⁻ y, G n x y ∂σ) ^ p ∂μ < ⊤ := fun n => by
    have h_bd : ∀ x, (∫⁻ y, G n x y ∂σ) ^ p ≤
        (spanningSets μ n).indicator (fun _ => ((n : ℝ≥0∞) * σ Set.univ) ^ p) x := fun x => by
      dsimp only [G]
      by_cases hx : x ∈ spanningSets μ n
      · rw [Set.indicator_of_mem hx]
        refine ENNReal.rpow_le_rpow ?_ hp_pos.le
        calc ∫⁻ y, (if x ∈ spanningSets μ n then min (F x y) (n : ℝ≥0∞) else 0) ∂σ
            ≤ ∫⁻ _, (n : ℝ≥0∞) ∂σ := lintegral_mono fun y => by simp only [hx, ↓reduceIte]; exact min_le_right _ _
          _ = (n : ℝ≥0∞) * σ Set.univ := lintegral_const _
      · rw [Set.indicator_of_notMem hx]
        have h0 : (∫⁻ y, (if x ∈ spanningSets μ n then min (F x y) (n : ℝ≥0∞) else 0) ∂σ) = 0 := by
          simp [hx]
        rw [h0, ENNReal.zero_rpow_of_pos hp_pos]
    calc ∫⁻ x, (∫⁻ y, G n x y ∂σ) ^ p ∂μ
        ≤ ∫⁻ x, (spanningSets μ n).indicator (fun _ => ((n : ℝ≥0∞) * σ Set.univ) ^ p) x ∂μ :=
          lintegral_mono h_bd
      _ = ((n : ℝ≥0∞) * σ Set.univ) ^ p * μ (spanningSets μ n) := by
          rw [lintegral_indicator (measurableSet_spanningSets μ n), lintegral_const,
            Measure.restrict_apply_univ]
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hp_pos.le (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_ne_top σ _)))
          (measure_spanningSets_lt_top μ n)
  have h_lhs_sup : (∫⁻ x, (∫⁻ y, F x y ∂σ) ^ p ∂μ) ≤ ⨆ n, ∫⁻ x, (∫⁻ y, G n x y ∂σ) ^ p ∂μ := by
    have h_inner : ∀ x, (∫⁻ y, F x y ∂σ) ^ p ≤ ⨆ n, (∫⁻ y, G n x y ∂σ) ^ p := fun x => by
      have h_int : ∫⁻ y, F x y ∂σ = ⨆ n, ∫⁻ y, G n x y ∂σ := by
        rw [← lintegral_iSup (f := fun n y => G n x y)
          (fun n => (hG_meas n).comp (measurable_const.prodMk measurable_id))
          (fun m n hmn y => hG_mono hmn x y)]
        exact lintegral_congr fun y => (hG_sup x y).symm
      rw [h_int]
      refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
      have hc_lt : c ^ (1 / p) < ⨆ n, ∫⁻ y, G n x y ∂σ := by
        by_contra h_le
        have h_le' : ⨆ n, ∫⁻ y, G n x y ∂σ ≤ c ^ (1 / p) := not_lt.mp h_le
        have h_pow := ENNReal.rpow_le_rpow h_le' hp_pos.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h_pow
        exact not_lt_of_ge h_pow hc
      obtain ⟨n, hn⟩ := lt_iSup_iff.mp hc_lt
      have h_pow := ENNReal.rpow_le_rpow hn.le hp_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h_pow
      exact h_pow.trans (le_iSup (fun k => (∫⁻ y, G k x y ∂σ) ^ p) n)
    calc ∫⁻ x, (∫⁻ y, F x y ∂σ) ^ p ∂μ
        ≤ ∫⁻ x, ⨆ n, (∫⁻ y, G n x y ∂σ) ^ p ∂μ := lintegral_mono h_inner
      _ = ⨆ n, ∫⁻ x, (∫⁻ y, G n x y ∂σ) ^ p ∂μ :=
          lintegral_iSup (fun n => ((hG_meas n).lintegral_prod_right').pow_const p)
            (fun m n hmn x => ENNReal.rpow_le_rpow (lintegral_mono fun y => hG_mono hmn x y) hp_pos.le)
  have h_sup_le : ⨆ n, ∫⁻ x, (∫⁻ y, G n x y ∂σ) ^ p ∂μ ≤
      (∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂σ) ^ p := by
    refine iSup_le fun n => ?_
    have hn_le : (∫⁻ x, (∫⁻ y, G n x y ∂σ) ^ p ∂μ) ^ (1 / p) ≤
        ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂σ := by
      calc (∫⁻ x, (∫⁻ y, G n x y ∂σ) ^ p ∂μ) ^ (1 / p)
          ≤ ∫⁻ y, (∫⁻ x, G n x y ^ p ∂μ) ^ (1 / p) ∂σ := h_fin_case (G n) (hG_meas n) (hG_fin n)
        _ ≤ ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂σ := by
            refine lintegral_mono fun y => ENNReal.rpow_le_rpow (lintegral_mono fun x =>
              ENNReal.rpow_le_rpow (by rw [← hG_sup x y]; exact le_iSup (fun k => G k x y) n) hp_pos.le)
              (by positivity)
    have h_pow := ENNReal.rpow_le_rpow hn_le hp_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h_pow
  have h_final := ENNReal.rpow_le_rpow (h_lhs_sup.trans h_sup_le) (by positivity : 0 ≤ 1 / p)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at h_final

/-! ## Section 4: Stein's Dimension-Independent L^p(ℝ^d) Bound -/

/-- The centered directional Hardy-Littlewood maximal operator on `EuclideanSpace ℝ (Fin d)`
along a direction `θ`. -/
noncomputable def dirMaximal {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ r : { r : ℝ // 0 < r },
    (ENNReal.ofReal (2 * r.1))⁻¹ * ∫⁻ t in Set.Ioo (-r.1) r.1, (‖f (x + t • θ)‖₊ : ℝ≥0∞)

/-- `dirMaximal f θ x` equals the countable supremum over positive rationals `q`. -/
lemma dirMaximal_eq_iSup_rat {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ x : EuclideanSpace ℝ (Fin d)) :
    dirMaximal f θ x = ⨆ q : { q : ℚ // 0 < q },
      (ENNReal.ofReal (2 * (q.1 : ℝ)))⁻¹ *
        ∫⁻ t in Set.Ioo (-(q.1 : ℝ)) (q.1 : ℝ), (‖f (x + t • θ)‖₊ : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨r, hr⟩ => ?_
    let I := ∫⁻ t in Set.Ioo (-r) r, (‖f (x + t • θ)‖₊ : ℝ≥0∞)
    refine le_of_forall_lt_imp_le_of_dense fun α hα => ?_
    have h_ex_q : ∃ q : ℚ, r < q ∧ α < (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ * I := by
      by_cases hI_top : I = ⊤
      · obtain ⟨q, hq⟩ := exists_rat_gt r
        refine ⟨q, hq, ?_⟩
        have hq_pos : (0 : ℝ) < q := lt_trans hr hq
        have hne : (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ ≠ 0 :=
          ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
        rw [hI_top, ENNReal.mul_top hne]
        exact lt_top_iff_ne_top.mpr (ne_top_of_lt hα)
      · have hI_pos : 0 < I := by
          by_contra h0
          have hI0 : I = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
          simp [I, hI0] at hα
        have hα_top : α ≠ ⊤ := ne_top_of_lt hα
        have h_real : α.toReal < (2 * r)⁻¹ * I.toReal := by
          have h_lt := ENNReal.toReal_strict_mono (by
            rw [← ENNReal.ofReal_inv_of_pos (by linarith)]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_top) hα
          rwa [ENNReal.toReal_mul, ← ENNReal.ofReal_inv_of_pos (by linarith),
            ENNReal.toReal_ofReal (by positivity)] at h_lt
        have h_cont : ContinuousAt (fun r' : ℝ => (2 * r')⁻¹ * I.toReal) r :=
          ((continuousAt_const.mul continuousAt_id).inv₀ (by simp; linarith)).mul continuousAt_const
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (h_cont.eventually (lt_mem_nhds h_real))
        obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show r < r + δ by linarith)
        have hq_pos : (0 : ℝ) < q := lt_trans hr hq_gt
        have h_real' : α.toReal < (2 * (q : ℝ))⁻¹ * I.toReal := by
          apply hδ
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          linarith
        refine ⟨q, hq_gt, ?_⟩
        have hI_pos_real : 0 < I.toReal := ENNReal.toReal_pos hI_pos.ne' hI_top
        rw [← ENNReal.ofReal_toReal hα_top, ← ENNReal.ofReal_toReal hI_top,
          ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr h_real'
    obtain ⟨q, hq_gt, hq_lt⟩ := h_ex_q
    have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp (lt_trans hr hq_gt)
    have h_sub : Set.Ioo (-r) r ⊆ Set.Ioo (-(q : ℝ)) (q : ℝ) :=
      Set.Ioo_subset_Ioo (by linarith) (by linarith)
    calc α ≤ (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ * I := hq_lt.le
      _ ≤ (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ *
            ∫⁻ t in Set.Ioo (-(q : ℝ)) (q : ℝ), (‖f (x + t • θ)‖₊ : ℝ≥0∞) := by
          gcongr; exact lintegral_mono_set h_sub
      _ ≤ _ := le_iSup (fun s : { s : ℚ // 0 < s } =>
          (ENNReal.ofReal (2 * (s.1 : ℝ)))⁻¹ *
            ∫⁻ t in Set.Ioo (-(s.1 : ℝ)) (s.1 : ℝ), (‖f (x + t • θ)‖₊ : ℝ≥0∞)) ⟨q, hq_pos⟩
  · refine iSup_le fun ⟨q, hq⟩ => ?_
    exact le_iSup (fun r : { r : ℝ // 0 < r } =>
      (ENNReal.ofReal (2 * r.1))⁻¹ * ∫⁻ t in Set.Ioo (-r.1) r.1, (‖f (x + t • θ)‖₊ : ℝ≥0∞))
      ⟨(q : ℝ), Rat.cast_pos.mpr hq⟩

/-- Joint measurability of `(x, θ) ↦ dirMaximal f θ x` when `f` is measurable. -/
lemma measurable_dirMaximal_prod {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry fun (x θ : EuclideanSpace ℝ (Fin d)) => dirMaximal f θ x) := by
  have h_eq : (Function.uncurry fun (x θ : EuclideanSpace ℝ (Fin d)) => dirMaximal f θ x) =
      fun p => ⨆ q : { q : ℚ // 0 < q },
        (ENNReal.ofReal (2 * (q.1 : ℝ)))⁻¹ *
          ∫⁻ t in Set.Ioo (-(q.1 : ℝ)) (q.1 : ℝ), (‖f (p.1 + t • p.2)‖₊ : ℝ≥0∞) := by
    ext ⟨x, θ⟩
    exact dirMaximal_eq_iSup_rat f θ x
  rw [h_eq]
  refine Measurable.iSup fun q => Measurable.const_mul ?_ _
  have h_ker : Measurable (Function.uncurry fun (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (t : ℝ) => (‖f (p.1 + t • p.2)‖₊ : ℝ≥0∞)) := by
    refine (hf.comp ?_).nnNorm.coe_nnreal_ennreal
    exact (continuous_fst.fst.add (continuous_snd.smul continuous_fst.snd)).measurable
  exact h_ker.lintegral_prod_right'

set_option maxHeartbeats 400000 in
/-- **Stein's Dimension-Independent Directional `L^p(ℝ^d)` Bound**:
For any unit vector `θ` in `EuclideanSpace ℝ (Fin d)` (`‖θ‖ = 1`) and `1 < p`, the directional
maximal operator `dirMaximal f θ` satisfies the exact same `L^p` bound as in dimension 1,
with constant `C_p = (2^(p + 1) * p / (p - 1))^(1 / p)` independent of `d` and `θ`. -/
theorem dirMaximal_strong_Lp {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Measurable f)
    (θ : EuclideanSpace ℝ (Fin d)) (hθ : ‖θ‖ = 1) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, dirMaximal f θ x ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((2 ^ (p + 1) * p / (p - 1)) ^ (1 / p)) *
        (∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) := by
  have hd : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd_eq
    have hθ0 : θ = 0 := Subsingleton.elim θ 0
    rw [hθ0, norm_zero] at hθ
    exact zero_ne_one hθ
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  -- Extend `θ` to an orthonormal basis `b` of `EuclideanSpace ℝ (Fin (d' + 1))` with `b 0 = θ`.
  let v : Fin (d' + 1) → EuclideanSpace ℝ (Fin (d' + 1)) := fun i => if i = 0 then θ else 0
  have hv : Orthonormal ℝ (({0} : Set (Fin (d' + 1))).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = 0 := Set.mem_singleton_iff.mp i.2
    have hj : j.1 = 0 := Set.mem_singleton_iff.mp j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp only [Set.domRestrict_apply, v, hi, ↓reduceIte, real_inner_self_eq_norm_sq, hθ, one_pow]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp) hv
  have hb0 : b 0 = θ := by simpa [v] using hb 0 (Set.mem_singleton 0)
  let e₁ : ℝ × (Fin d' → ℝ) ≃ᵐ (Fin (d' + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) 0).symm
  let e₂ : (Fin (d' + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d' + 1)) :=
    (MeasurableEquiv.toLp 2 (Fin (d' + 1) → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
  let e : ℝ × (Fin d' → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d' + 1)) := e₁.trans e₂
  have he_mp : MeasurePreserving e (volume.prod volume) volume := by
    have he₁ : MeasurePreserving e₁ (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) 0).symm
    have he₂ : MeasurePreserving e₂ volume volume :=
      b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin (d' + 1)))
    exact he₂.comp he₁
  have hb_single : b.repr.symm (WithLp.toLp 2 (Pi.single (0 : Fin (d' + 1)) (1 : ℝ))) = θ := by
    rw [← hb0]
    exact b.repr.symm_apply_eq.mpr (by ext i; simp [OrthonormalBasis.repr_self, Pi.single_apply])
  have he_add : ∀ (t : ℝ) (y' : Fin d' → ℝ) (s : ℝ),
      e (t, y') + s • θ = e (t + s, y') := by
    intro t y' s
    dsimp only [e, e₁, e₂, MeasurableEquiv.trans_apply]
    change b.repr.symm (WithLp.toLp 2 (Fin.insertNth 0 t y')) + s • θ =
      b.repr.symm (WithLp.toLp 2 (Fin.insertNth 0 (t + s) y'))
    rw [← hb_single, ← map_smul, ← map_add]
    congr 1
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.insertNth_apply_same,
        Pi.single_eq_same, mul_one]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.insertNth,
        Fin.succAboveCases, Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ,
        Pi.single_eq_of_ne (Fin.succ_ne_zero j), mul_zero, add_zero]
  have h_dir_eq : ∀ (t : ℝ) (y' : Fin d' → ℝ),
      dirMaximal f θ (e (t, y')) = hlMaximal1D (fun s => f (e (s, y'))) t := by
    intro t y'
    refine iSup_congr fun ⟨r, hr⟩ => ?_
    congr 1
    have h_shift : ∫⁻ s in Set.Ioo (-r) r, (‖f (e (t + s, y'))‖₊ : ℝ≥0∞) =
        ∫⁻ u in Set.Ioo (t - r) (t + r), (‖f (e (u, y'))‖₊ : ℝ≥0∞) := by
      have h_map : MeasurePreserving (fun s : ℝ => t + s) volume volume :=
        measurePreserving_add_left volume t
      rw [← h_map.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft t)
        (fun u => (‖f (e (u, y'))‖₊ : ℝ≥0∞)) (Set.Ioo (t - r) (t + r))]
      congr 2
      ext s
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [← h_shift]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    rw [he_add t y' s]
  have hp_pos : 0 < p := by linarith
  have h_const_pos : 0 < 2 ^ (p + 1) * p / (p - 1) := by positivity
  have h_dir_meas : Measurable (fun x => dirMaximal f θ x) :=
    (measurable_dirMaximal_prod hf).comp (measurable_id.prodMk measurable_const)
  have he_int : ∀ (φ : EuclideanSpace ℝ (Fin (d' + 1)) → ℝ≥0∞), Measurable φ →
      ∫⁻ x, φ x = ∫⁻ y' : Fin d' → ℝ, ∫⁻ t : ℝ, φ (e (t, y')) := by
    intro φ hφ
    rw [← he_mp.lintegral_comp_emb e.measurableEmbedding]
    exact lintegral_prod_symm _ (hφ.comp e.measurable).aemeasurable
  have h_main : ∫⁻ x, dirMaximal f θ x ^ p ≤
      ENNReal.ofReal (2 ^ (p + 1) * p / (p - 1)) * ∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ p := by
    rw [he_int _ (h_dir_meas.pow_const p), he_int _ (hf.nnNorm.coe_nnreal_ennreal.pow_const p)]
    rw [← lintegral_const_mul _]
    · refine lintegral_mono fun y' => ?_
      have h_1d := hlMaximal1D_strong_Lp (fun s => f (e (s, y')))
        (hf.comp (e.measurable.comp (measurable_id.prodMk measurable_const))) hp
      have h_pow : ∫⁻ t : ℝ, hlMaximal1D (fun s => f (e (s, y'))) t ^ p ≤
          ENNReal.ofReal (2 ^ (p + 1) * p / (p - 1)) *
            ∫⁻ t : ℝ, (‖f (e (t, y'))‖₊ : ℝ≥0∞) ^ p := by
        have h_rpow := ENNReal.rpow_le_rpow h_1d hp_pos.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
          ENNReal.rpow_one, ENNReal.rpow_one,
          ← ENNReal.ofReal_rpow_of_pos h_const_pos, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h_rpow
        exact h_rpow
      calc ∫⁻ t : ℝ, dirMaximal f θ (e (t, y')) ^ p
          = ∫⁻ t : ℝ, hlMaximal1D (fun s => f (e (s, y'))) t ^ p :=
            lintegral_congr fun t => by rw [h_dir_eq t y']
        _ ≤ _ := h_pow
    · exact ((hf.nnNorm.coe_nnreal_ennreal.pow_const p).comp e.measurable).lintegral_prod_left'
  calc (∫⁻ x, dirMaximal f θ x ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal (2 ^ (p + 1) * p / (p - 1)) * ∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow h_main (by positivity)
    _ = ENNReal.ofReal ((2 ^ (p + 1) * p / (p - 1)) ^ (1 / p)) *
          (∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_pos h_const_pos]

/-- **Stein's Dimension-Independent Directional-Average `L^p(ℝ^d)` Bound**:
Averaging `dirMaximal f θ` over any probability measure `σ` supported on the unit sphere
`{θ | ‖θ‖ = 1}` in `ℝ^d` satisfies the dimension-independent `L^p` bound with constant
`C_p = (2^(p + 1) * p / (p - 1))^(1 / p)`. -/
theorem dirMaximalAvg_strong_Lp {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Measurable f)
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure σ]
    (hσ : σ {θ | ‖θ‖ ≠ 1} = 0) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, (∫⁻ θ, dirMaximal f θ x ∂σ) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((2 ^ (p + 1) * p / (p - 1)) ^ (1 / p)) *
        (∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) := by
  have h_mink := minkowski_lintegral_le (volume : Measure (EuclideanSpace ℝ (Fin d))) σ
    (measurable_dirMaximal_prod hf) hp.le
  refine h_mink.trans ?_
  have h_ae : ∀ᵐ θ ∂σ,
      (∫⁻ x, dirMaximal f θ x ^ p) ^ (1 / p) ≤
        ENNReal.ofReal ((2 ^ (p + 1) * p / (p - 1)) ^ (1 / p)) *
          (∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) := by
    filter_upwards [ae_iff.mpr hσ] with θ hθ
    exact dirMaximal_strong_Lp f hf θ hθ hp
  calc ∫⁻ θ, (∫⁻ x, dirMaximal f θ x ^ p) ^ (1 / p) ∂σ
      ≤ ∫⁻ _, ENNReal.ofReal ((2 ^ (p + 1) * p / (p - 1)) ^ (1 / p)) *
          (∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) ∂σ := lintegral_mono_ae h_ae
    _ = (ENNReal.ofReal ((2 ^ (p + 1) * p / (p - 1)) ^ (1 / p)) *
          (∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ p) ^ (1 / p)) * σ Set.univ := lintegral_const _
    _ = _ := by rw [measure_univ, mul_one]

end SteinStromberg

