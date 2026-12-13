module

public import Mathlib

/-!
# The Ryll-Nardzewski Fixed-Point Theorem

This file formalizes **Ryll-Nardzewski's fixed-point theorem** (1967) for a real normed space `E`:
if `K ⊆ E` is nonempty, compact, and convex, and `S` is a nonempty semigroup of continuous
affine self-maps of `K` that is **distal** on `K` (`∀ x ∈ K, ∀ y ∈ K, x ≠ y → 0 < ⨅ T : S, ‖T.1 x - T.1 y‖`),
then there exists a common fixed point `x ∈ K` such that `∀ T ∈ S, T x = x`.
We also deduce the corollary for any nonempty semigroup of affine isometries of `K`.
-/

@[expose] public section

namespace RyllNardzewski

open Filter Topology

/-- A map `T : E → E` is **affine on `K`** if it preserves all convex combinations of pairs
of points in `K`. -/
def IsAffineOn {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) (T : E → E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    T (a • x + b • y) = a • T x + b • T y

/-- A family `S : Set (E → E)` is **distal on `K`** if for all distinct `x, y ∈ K`,
`⨅ T : S, ‖T.1 x - T.1 y‖ > 0` (equivalently, `∃ δ > 0, ∀ T ∈ S, δ ≤ ‖T x - T y‖` when `S.Nonempty`). -/
def IsDistalOn {E : Type*} [NormedAddCommGroup E] (K : Set E) (S : Set (E → E)) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ δ : ℝ, 0 < δ ∧ ∀ T ∈ S, δ ≤ ‖T x - T y‖

private lemma mapsTo_convexHull_of_isAffineOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K A : Set E} {T : E → E} (hK_conv : Convex ℝ K) (hA_sub : A ⊆ K)
    (hT_aff : IsAffineOn K T) (hT_maps : Set.MapsTo T A A) :
    Set.MapsTo T (convexHull ℝ A) (convexHull ℝ A) := by
  let C : Set E := {z ∈ K | T z ∈ convexHull ℝ A}
  have hC_conv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    refine ⟨hK_conv hx.1 hy.1 ha hb hab, ?_⟩
    rw [hT_aff x hx.1 y hy.1 a b ha hb hab]
    exact (convex_convexHull ℝ A) hx.2 hy.2 ha hb hab
  have hA_sub_C : A ⊆ C := fun x hx => ⟨hA_sub hx, subset_convexHull ℝ A (hT_maps hx)⟩
  have h_sub : convexHull ℝ A ⊆ C := convexHull_min hA_sub_C hC_conv
  intro z hz
  exact (h_sub hz).2

private lemma mapsTo_closure_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K A : Set E} {T : E → E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA_sub : A ⊆ K) (hT_cont : ContinuousOn T K) (hT_aff : IsAffineOn K T)
    (hT_maps : Set.MapsTo T A A) :
    Set.MapsTo T (closure (convexHull ℝ A)) (closure (convexHull ℝ A)) := by
  have h_hull_sub : convexHull ℝ A ⊆ K := convexHull_min hA_sub hK_conv
  have h_cl_sub : closure (convexHull ℝ A) ⊆ K := closure_minimal h_hull_sub hK_closed
  have h_maps_hull : Set.MapsTo T (convexHull ℝ A) (convexHull ℝ A) :=
    mapsTo_convexHull_of_isAffineOn hK_conv hA_sub hT_aff hT_maps
  intro z hz
  have hzK : z ∈ K := h_cl_sub hz
  have h_tend : Tendsto T (𝓝[K] z) (𝓝 (T z)) := hT_cont.continuousWithinAt hzK
  rw [mem_closure_iff_nhds]
  intro U hU
  have h_pre : T ⁻¹' U ∈ 𝓝[K] z := h_tend hU
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at h_pre
  obtain ⟨V, hV_nhds, hV_sub⟩ := h_pre
  obtain ⟨w, hwV, hw_hull⟩ := mem_closure_iff_nhds.mp hz V hV_nhds
  exact ⟨T w, hV_sub ⟨hwV, h_hull_sub hw_hull⟩, h_maps_hull hw_hull⟩

private lemma extremePoint_not_mem_closure_convexHull_sdiff_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {p : E} (hp_ext : p ∈ K.extremePoints ℝ) {r : ℝ} (hr : 0 < r) :
    p ∉ closure (convexHull ℝ (K \ Metric.ball p r)) := by
  classical
  let A : Set E := K \ Metric.ball p r
  by_cases hA_ne : A.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hA_ne
    have h_cl : closure (convexHull ℝ A) = ∅ := by simp [hA_ne]
    rw [h_cl]
    exact Set.notMem_empty p
  have hA_comp : IsCompact A := hK_comp.diff Metric.isOpen_ball
  have h_cover_balls : ∃ t : Finset E, (↑t : Set E) ⊆ A ∧
      A ⊆ ⋃ z ∈ t, Metric.closedBall z (r / 4) := by
    have h_open : A ⊆ ⋃ z ∈ A, Metric.ball z (r / 4) := fun z hz =>
      Set.mem_biUnion hz (Metric.mem_ball_self (by positivity))
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hA_comp.elim_finite_subcover_image
      (fun z _ => Metric.isOpen_ball) h_open
    refine ⟨hs_fin.toFinset, fun z hz => hs_sub (hs_fin.mem_toFinset.mp hz), fun z hz => ?_⟩
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (hs_cov hz)
    exact Set.mem_iUnion₂.mpr ⟨w, hs_fin.mem_toFinset.mpr hw, Metric.ball_subset_closedBall hzw⟩
  obtain ⟨t, ht_sub, ht_cov⟩ := h_cover_balls
  have ht_ne : t.Nonempty := by
    obtain ⟨a, ha⟩ := hA_ne
    obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.mp (ht_cov ha)
    exact ⟨z, hz⟩
  let B : t → Set E := fun z => K ∩ Metric.closedBall z.1 (r / 4)
  have hB_comp : ∀ z : t, IsCompact (B z) := fun z =>
    hK_comp.inter_right Metric.isClosed_closedBall
  have hB_conv : ∀ z : t, Convex ℝ (B z) := fun z =>
    hK_conv.inter (convex_closedBall z.1 (r / 4))
  have hB_ne : ∀ z : t, (B z).Nonempty := fun z =>
    ⟨z.1, (ht_sub z.2).1, Metric.mem_closedBall_self (by positivity)⟩
  have hp_not_B : ∀ z : t, p ∉ B z := fun z hpB => by
    have hz_not : z.1 ∉ Metric.ball p r := (ht_sub z.2).2
    rw [Metric.mem_ball, not_lt] at hz_not
    have hp_ball : p ∈ Metric.closedBall z.1 (r / 4) := hpB.2
    rw [Metric.mem_closedBall, dist_comm] at hp_ball
    linarith
  have : Nonempty t := ⟨⟨ht_ne.choose, ht_ne.choose_spec⟩⟩
  let W : Set (t → ℝ) := {w | (∀ z, 0 ≤ w z) ∧ ∑ z : t, w z = 1}
  have hW_comp : IsCompact W := by
    have hW_sub : W ⊆ Set.pi Set.univ fun _ : t => Set.Icc (0 : ℝ) 1 := fun w hw z _ =>
      ⟨hw.1 z, (Finset.single_le_sum (fun u _ => hw.1 u) (Finset.mem_univ z)).trans_eq hw.2⟩
    have hW_closed : IsClosed W := by
      have h1 : IsClosed {w : t → ℝ | ∀ z, 0 ≤ w z} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)
      have h2 : IsClosed {w : t → ℝ | ∑ z : t, w z = 1} := by
        refine isClosed_eq ?_ continuous_const
        clear h1
        induction (Finset.univ : Finset t) using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert z s hz ih =>
          simp only [Finset.sum_insert hz]
          exact (continuous_apply z).add ih
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hW_closed hW_sub
  let P_space := W × (∀ z : t, B z)
  have hP_comp : IsCompact (Set.univ : Set P_space) := by
    rw [isCompact_univ_iff]
    have : CompactSpace W := isCompact_iff_compactSpace.mp hW_comp
    have : ∀ z : t, CompactSpace (B z) := fun z => isCompact_iff_compactSpace.mp (hB_comp z)
    exact inferInstance
  let Φ : P_space → E := fun p => ∑ z : t, (p.1.1 z) • (p.2 z).1
  have hΦ_cont : Continuous Φ := by
    change Continuous (fun p : P_space => ∑ z ∈ (Finset.univ : Finset t), (p.1.1 z) • (p.2 z).1)
    induction (Finset.univ : Finset t) using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert z s hz ih =>
      simp only [Finset.sum_insert hz]
      exact (((continuous_apply z).comp (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_subtypeVal.comp ((continuous_apply z).comp continuous_snd))).add ih
  let H : Set E := Φ '' Set.univ
  have hH_comp : IsCompact H := hP_comp.image hΦ_cont
  have hH_conv : Convex ℝ H := by
    rintro x ⟨⟨wx, bx⟩, -, rfl⟩ y ⟨⟨wy, by_⟩, -, rfl⟩ a b ha hb hab
    let w : t → ℝ := fun z => a * wx.1 z + b * wy.1 z
    have hw_mem : w ∈ W := by
      refine ⟨fun z => add_nonneg (mul_nonneg ha (wx.2.1 z)) (mul_nonneg hb (wy.2.1 z)), ?_⟩
      simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, wx.2.2, wy.2.2, mul_one]
      exact hab
    have hb_ex : ∀ z : t, ∃ bz : B z, (w z) • (bz : E) =
        (a * wx.1 z) • (bx z : E) + (b * wy.1 z) • (by_ z : E) := by
      intro z
      by_cases hw0 : w z = 0
      · have h1 : a * wx.1 z = 0 := by
          have := mul_nonneg ha (wx.2.1 z)
          have := mul_nonneg hb (wy.2.1 z)
          linarith
        have h2 : b * wy.1 z = 0 := by
          have := mul_nonneg ha (wx.2.1 z)
          have := mul_nonneg hb (wy.2.1 z)
          linarith
        refine ⟨bx z, ?_⟩
        simp [hw0, h1, h2]
      · have hw_pos : 0 < w z := lt_of_le_of_ne (hw_mem.1 z) (Ne.symm hw0)
        let α := (a * wx.1 z) / w z
        let β := (b * wy.1 z) / w z
        have hα : 0 ≤ α := div_nonneg (mul_nonneg ha (wx.2.1 z)) hw_pos.le
        have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb (wy.2.1 z)) hw_pos.le
        have hαβ : α + β = 1 := by
          dsimp only [α, β, w]
          rw [← add_div, div_self hw_pos.ne']
        have hz_mem : α • (bx z : E) + β • (by_ z : E) ∈ B z :=
          hB_conv z (bx z).2 (by_ z).2 hα hβ hαβ
        refine ⟨⟨_, hz_mem⟩, ?_⟩
        rw [smul_add, smul_smul, smul_smul]
        dsimp only [α, β]
        rw [mul_div_cancel₀ _ hw_pos.ne', mul_div_cancel₀ _ hw_pos.ne']
    choose bz hbz using hb_ex
    refine ⟨⟨⟨w, hw_mem⟩, bz⟩, Set.mem_univ _, ?_⟩
    dsimp only [Φ]
    simp_rw [hbz, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum]
  have hA_sub_H : A ⊆ H := fun x hx => by
    obtain ⟨z₀, hz₀, hx_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
    let w : t → ℝ := fun z => if z = ⟨z₀, hz₀⟩ then 1 else 0
    have hw_mem : w ∈ W := by
      refine ⟨fun z => by simp only [w]; split_ifs <;> norm_num, ?_⟩
      simp [w]
    let b : ∀ z : t, B z := fun z =>
      if h : z = ⟨z₀, hz₀⟩ then ⟨x, hx.1, h ▸ hx_ball⟩ else ⟨z.1, (ht_sub z.2).1,
        Metric.mem_closedBall_self (by positivity)⟩
    refine ⟨⟨⟨w, hw_mem⟩, b⟩, Set.mem_univ _, ?_⟩
    dsimp only [Φ]
    simp [w, b]
  have hD_sub_H : closure (convexHull ℝ A) ⊆ H :=
    closure_minimal (convexHull_min hA_sub_H hH_conv) hH_comp.isClosed
  intro hpD
  obtain ⟨⟨w, b⟩, -, hp_eq⟩ := hD_sub_H hpD
  have h_sum1 : ∑ z : t, w.1 z = 1 := w.2.2
  have h_ex_pos : ∃ z₀ : t, 0 < w.1 z₀ := by
    by_contra h_all
    push Not at h_all
    have h_le0 : ∑ z : t, w.1 z ≤ 0 := Finset.sum_nonpos fun z _ => h_all z
    linarith
  obtain ⟨z₀, hz₀_pos⟩ := h_ex_pos
  have hp_val : ∑ z : t, (w.1 z) • (b z : E) = p := hp_eq
  by_cases hz₀_one : w.1 z₀ = 1
  · have h_others : ∀ z : t, z ≠ z₀ → w.1 z = 0 := fun z hne => by
      have h_le : w.1 z₀ + w.1 z ≤ ∑ u : t, w.1 u := by
        have h_pair : ({z₀, z} : Finset t) ⊆ Finset.univ := Finset.subset_univ _
        have h_sum_pair := Finset.sum_le_sum_of_subset_of_nonneg h_pair (fun u _ _ => w.2.1 u)
        rw [Finset.sum_pair hne.symm] at h_sum_pair
        exact h_sum_pair
      linarith [w.2.1 z]
    have hp_b : (b z₀ : E) = p := by
      rw [← hp_val, Finset.sum_eq_single z₀ (fun z _ hne => by simp [h_others z hne]) (by simp),
        hz₀_one, one_smul]
    exact hp_not_B z₀ (hp_b ▸ (b z₀).2)
  · have hz₀_lt : w.1 z₀ < 1 := by
      have h_le : w.1 z₀ ≤ ∑ z : t, w.1 z :=
        Finset.single_le_sum (fun z _ => w.2.1 z) (Finset.mem_univ z₀)
      exact lt_of_le_of_ne (h_le.trans_eq h_sum1) hz₀_one
    let rem : ℝ := 1 - w.1 z₀
    have hrem_pos : 0 < rem := by linarith
    let q : E := rem⁻¹ • ∑ z ∈ Finset.univ.erase z₀, (w.1 z) • (b z : E)
    have hq_mem : q ∈ K := by
      let w' : t → ℝ := fun z => if z = z₀ then 0 else rem⁻¹ * w.1 z
      have hw'_nonneg : ∀ z ∈ Finset.univ.erase z₀, 0 ≤ rem⁻¹ * w.1 z := fun z _ =>
        mul_nonneg (inv_nonneg.mpr hrem_pos.le) (w.2.1 z)
      have hw'_sum : ∑ z ∈ Finset.univ.erase z₀, rem⁻¹ * w.1 z = 1 := by
        rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ z₀), h_sum1]
        exact inv_mul_cancel₀ hrem_pos.ne'
      have hq_eq : q = ∑ z ∈ Finset.univ.erase z₀, (rem⁻¹ * w.1 z) • (b z : E) := by
        dsimp only [q]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [smul_smul]
      rw [hq_eq]
      exact hK_conv.sum_mem hw'_nonneg hw'_sum fun z _ => (b z).2.1
    have hp_comb : w.1 z₀ • (b z₀ : E) + rem • q = p := by
      dsimp only [q]
      rw [smul_smul, mul_inv_cancel₀ hrem_pos.ne', one_smul,
        Finset.add_sum_erase Finset.univ (fun z => (w.1 z) • (b z : E)) (Finset.mem_univ z₀)]
      exact hp_val
    have hb_eq_p : (b z₀ : E) = p :=
      (mem_extremePoints_iff_left.mp hp_ext).2 (b z₀ : E) (b z₀).2.1 q hq_mem
        ⟨w.1 z₀, rem, hz₀_pos, hrem_pos, by linarith, hp_comb⟩
    exact hp_not_B z₀ (hb_eq_p ▸ (b z₀).2)

/-- **Ryll-Nardzewski fixed-point theorem**:
for a nonempty compact convex set `K` in a real normed space `E` and a nonempty semigroup `S`
of continuous affine maps `T : E → E` mapping `K` into `K` that is distal on `K`,
there exists a common fixed point `x ∈ K` with `∀ T ∈ S, T x = x`. -/
theorem ryll_nardzewski_fixed_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {S : Set (E → E)} (hS_ne : S.Nonempty)
    (hS_semi : ∀ T₁ ∈ S, ∀ T₂ ∈ S, (T₁ ∘ T₂) ∈ S)
    (hS_cont : ∀ T ∈ S, ContinuousOn T K)
    (hS_maps : ∀ T ∈ S, Set.MapsTo T K K)
    (hS_aff : ∀ T ∈ S, IsAffineOn K T)
    (hS_distal : IsDistalOn K S) :
    ∃ x ∈ K, ∀ T ∈ S, T x = x := by
  let ℱ : Set (Set E) :=
    {C | C ⊆ K ∧ C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧ ∀ T ∈ S, Set.MapsTo T C C}
  have hK_mem : K ∈ ℱ := ⟨Set.Subset.rfl, hK_ne, hK_comp, hK_conv, hS_maps⟩
  have h_zorn : ∃ K₀ ∈ ℱ, ∀ C ∈ ℱ, C ⊆ K₀ → C = K₀ := by
    obtain ⟨K₀, _, hK₀_min⟩ := zorn_superset_nonempty ℱ (fun c hc_sub hc_chain hc_ne => by
      let I := ⋂₀ c
      have hI_sub : I ⊆ K := by
        obtain ⟨C₀, hC₀⟩ := hc_ne
        exact (Set.sInter_subset_of_mem hC₀).trans (hc_sub hC₀).1
      have hI_ne : I.Nonempty := by
        have : Nonempty c := hc_ne.to_subtype
        have hc_dir : DirectedOn (· ⊇ ·) c := fun A hA B hB =>
          (hc_chain.total hA hB).elim (fun h => ⟨A, hA, Set.Subset.rfl, h⟩)
            (fun h => ⟨B, hB, h, Set.Subset.rfl⟩)
        exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hc_dir
          (fun C hC => (hc_sub hC).2.1) (fun C hC => (hc_sub hC).2.2.1)
          (fun C hC => (hc_sub hC).2.2.1.isClosed)
      have hI_comp : IsCompact I := by
        obtain ⟨C₀, hC₀⟩ := hc_ne
        exact (hc_sub hC₀).2.2.1.of_isClosed_subset
          (isClosed_sInter fun C hC => (hc_sub hC).2.2.1.isClosed)
          (Set.sInter_subset_of_mem hC₀)
      have hI_conv : Convex ℝ I := convex_sInter fun C hC => (hc_sub hC).2.2.2.1
      have hI_maps : ∀ T ∈ S, Set.MapsTo T I I := fun T hT x hx C hC =>
        (hc_sub hC).2.2.2.2 T hT (hx C hC)
      exact ⟨I, ⟨hI_sub, hI_ne, hI_comp, hI_conv, hI_maps⟩, fun C hC => Set.sInter_subset_of_mem hC⟩)
      K hK_mem
    exact ⟨K₀, hK₀_min.prop, fun C hC hCK => hK₀_min.eq_of_le hC hCK⟩
  obtain ⟨K₀, ⟨hK₀_sub, hK₀_ne, hK₀_comp, hK₀_conv, hK₀_maps⟩, hK₀_min⟩ := h_zorn
  have hK₀_sing : ∀ x ∈ K₀, ∀ y ∈ K₀, x = y := by
    intro x hx y hy
    by_contra hxy
    obtain ⟨δ, hδ_pos, hδ⟩ := hS_distal x (hK₀_sub hx) y (hK₀_sub hy) hxy
    let m : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hm_mem : m ∈ K₀ := hK₀_conv hx hy (by norm_num) (by norm_num) (by norm_num)
    let A_orb : Set E := {z | ∃ T ∈ S, z = T m}
    let O : Set E := closure (convexHull ℝ A_orb)
    have hA_sub : A_orb ⊆ K₀ := by
      rintro z ⟨T, hT, rfl⟩
      exact hK₀_maps T hT hm_mem
    have hO_sub : O ⊆ K₀ := closure_minimal (convexHull_min hA_sub hK₀_conv) hK₀_comp.isClosed
    have hO_ne : O.Nonempty := by
      obtain ⟨T, hT⟩ := hS_ne
      exact ⟨T m, subset_closure (subset_convexHull ℝ A_orb ⟨T, hT, rfl⟩)⟩
    have hO_comp : IsCompact O := hK₀_comp.of_isClosed_subset isClosed_closure hO_sub
    have hO_conv : Convex ℝ O := (convex_convexHull ℝ A_orb).closure
    have hO_maps : ∀ T' ∈ S, Set.MapsTo T' O O := fun T' hT' => by
      have hT'_cont : ContinuousOn T' K₀ := (hS_cont T' hT').mono hK₀_sub
      have hT'_aff : IsAffineOn K₀ T' := fun a ha b hb c d hc hd hcd =>
        hS_aff T' hT' a (hK₀_sub ha) b (hK₀_sub hb) c d hc hd hcd
      have hT'_A : Set.MapsTo T' A_orb A_orb := by
        rintro z ⟨T, hT, rfl⟩
        exact ⟨T' ∘ T, hS_semi T' hT' T hT, rfl⟩
      exact mapsTo_closure_convexHull hK₀_comp.isClosed hK₀_conv hA_sub hT'_cont hT'_aff hT'_A
    have hO_mem : O ∈ ℱ := ⟨hO_sub.trans hK₀_sub, hO_ne, hO_comp, hO_conv, hO_maps⟩
    have hO_eq : O = K₀ := hK₀_min O hO_mem hO_sub
    obtain ⟨p, hp_ext⟩ := hK₀_comp.extremePoints_nonempty hK₀_ne
    have hp_mem : p ∈ K₀ := extremePoints_subset hp_ext
    let D : Set E := closure (convexHull ℝ (K₀ \ Metric.ball p (δ / 2)))
    have hp_not_D : p ∉ D :=
      extremePoint_not_mem_closure_convexHull_sdiff_ball hK₀_comp hK₀_conv hp_ext (by positivity)
    obtain ⟨f, α, h_sep⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _).closure isClosed_closure hp_not_D
    have h_slice : ∀ z ∈ K₀, α < f z → z ∈ Metric.ball p (δ / 2) := fun z hzK hfz => by
      by_contra hz_not
      have hz_D : z ∈ D := subset_closure (subset_convexHull ℝ _ ⟨hzK, hz_not⟩)
      exact absurd (h_sep.1 z hz_D) (not_lt.mpr hfz.le)
    let M : ℝ := sSup (f '' K₀)
    have h_img_comp : IsCompact (f '' K₀) := hK₀_comp.image f.continuous
    obtain ⟨q, hqK, hq_max⟩ := hK₀_comp.exists_isMaxOn hK₀_ne f.continuous.continuousOn
    have hqM : f q = M := by
      apply le_antisymm (le_csSup h_img_comp.bddAbove ⟨q, hqK, rfl⟩)
      exact csSup_le (hK₀_ne.image f) (fun y ⟨z, hzK, hy⟩ => hy ▸ hq_max hzK)
    have hM_ge : ∀ z ∈ K₀, f z ≤ M := fun z hz => le_csSup h_img_comp.bddAbove ⟨z, hz, rfl⟩
    have hM_gt : α < M := lt_of_lt_of_le h_sep.2 (hM_ge p hp_mem)
    let η : ℝ := (M - α) / 2
    have hη_pos : 0 < η := by positivity
    have hq_cl : q ∈ O := hO_eq ▸ hqK
    have h_open_half : IsOpen {z : E | M - η < f z} := isOpen_lt continuous_const f.continuous
    obtain ⟨z', hz'_half, hz'_hull⟩ :=
      mem_closure_iff.mp hq_cl {z : E | M - η < f z} h_open_half (by dsimp; linarith)
    have hz'_ex : ∃ T₁ ∈ S, M - η < f (T₁ m) := by
      by_contra h_none
      push Not at h_none
      have h_sub_half : A_orb ⊆ {z : E | f z ≤ M - η} := by
        rintro z ⟨T, hT, rfl⟩
        exact h_none T hT
      have h_conv_half : Convex ℝ {z : E | f z ≤ M - η} := by
        intro a ha b hb u v hu hv huv
        change f (u • a + v • b) ≤ M - η
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have h1 : u * f a ≤ u * (M - η) := mul_le_mul_of_nonneg_left ha hu
        have h2 : v * f b ≤ v * (M - η) := mul_le_mul_of_nonneg_left hb hv
        calc u * f a + v * f b ≤ u * (M - η) + v * (M - η) := add_le_add h1 h2
          _ = (u + v) * (M - η) := by ring
          _ = M - η := by rw [huv, one_mul]
      have hz'_le : f z' ≤ M - η := convexHull_min h_sub_half h_conv_half hz'_hull
      exact absurd hz'_half (not_lt.mpr hz'_le)
    obtain ⟨T₁, hT₁, hT₁_gt⟩ := hz'_ex
    have hT₁_aff : T₁ m = (1 / 2 : ℝ) • T₁ x + (1 / 2 : ℝ) • T₁ y :=
      hS_aff T₁ hT₁ x (hK₀_sub hx) y (hK₀_sub hy) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
        (by norm_num)
    have hf_mid : (f (T₁ x) + f (T₁ y)) / 2 > M - η := by
      have : f (T₁ m) = (f (T₁ x) + f (T₁ y)) / 2 := by
        rw [hT₁_aff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      linarith
    have hx1 : T₁ x ∈ K₀ := hK₀_maps T₁ hT₁ hx
    have hy1 : T₁ y ∈ K₀ := hK₀_maps T₁ hT₁ hy
    have hfx_gt : α < f (T₁ x) := by
      have := hM_ge (T₁ y) hy1
      dsimp only [η] at hf_mid
      linarith
    have hfy_gt : α < f (T₁ y) := by
      have := hM_ge (T₁ x) hx1
      dsimp only [η] at hf_mid
      linarith
    have hx_ball : T₁ x ∈ Metric.ball p (δ / 2) := h_slice (T₁ x) hx1 hfx_gt
    have hy_ball : T₁ y ∈ Metric.ball p (δ / 2) := h_slice (T₁ y) hy1 hfy_gt
    have h_dist_lt : ‖T₁ x - T₁ y‖ < δ := by
      rw [← dist_eq_norm]
      calc dist (T₁ x) (T₁ y) ≤ dist (T₁ x) p + dist p (T₁ y) := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add hx_ball (by simpa [dist_comm] using hy_ball)
        _ = δ := add_halves δ
    exact absurd (hδ T₁ hT₁) (not_le.mpr h_dist_lt)
  obtain ⟨x, hx⟩ := hK₀_ne
  refine ⟨x, hK₀_sub hx, fun T hT => ?_⟩
  exact hK₀_sing (T x) (hK₀_maps T hT hx) x hx

/-- **Ryll-Nardzewski fixed-point theorem for affine isometries**:
every nonempty semigroup of affine isometries of a nonempty compact convex set `K` in a real
normed space `E` has a common fixed point in `K`. -/
theorem ryll_nardzewski_isometries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {S : Set (E → E)} (hS_ne : S.Nonempty)
    (hS_semi : ∀ T₁ ∈ S, ∀ T₂ ∈ S, (T₁ ∘ T₂) ∈ S)
    (hS_maps : ∀ T ∈ S, Set.MapsTo T K K)
    (hS_aff : ∀ T ∈ S, IsAffineOn K T)
    (hS_iso : ∀ T ∈ S, ∀ x ∈ K, ∀ y ∈ K, ‖T x - T y‖ = ‖x - y‖) :
    ∃ x ∈ K, ∀ T ∈ S, T x = x := by
  have hS_cont : ∀ T ∈ S, ContinuousOn T K := fun T hT => by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hxy => ?_⟩
    rw [dist_eq_norm, hS_iso T hT y hy x hx, ← dist_eq_norm]
    exact hxy
  have hS_distal : IsDistalOn K S := fun x hx y hy hxy =>
    ⟨‖x - y‖, norm_pos_iff.mpr (sub_ne_zero.mpr hxy), fun T hT => (hS_iso T hT x hx y hy).ge⟩
  exact ryll_nardzewski_fixed_point hK_ne hK_comp hK_conv hS_ne hS_semi hS_cont hS_maps hS_aff
    hS_distal

end RyllNardzewski
