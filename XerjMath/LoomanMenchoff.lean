module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Looman-Menchoff Theorem

This file formalizes the **Looman-Menchoff theorem**: if `U ⊆ ℂ` is an open set and `f : ℂ → ℂ`
is continuous on `U`, has partial derivatives `∂f/∂x` and `∂f/∂y` at every point of `U`, and
satisfies the Cauchy-Riemann equation `∂f/∂y = i · ∂f/∂x` everywhere on `U`, then `f` is
holomorphic (`DifferentiableOn ℂ f U`).

We also provide the real-and-imaginary-parts formulation `looman_menchoff_real_imag` in terms of
`u = Re ∘ f` and `v = Im ∘ f` satisfying `∂u/∂x = ∂v/∂y` and `∂u/∂y = -∂v/∂x`.

The proof follows the classical Baire category + Morera's theorem argument:
1. Let `Ω` be the set of points in `U` having no open neighborhood on which `f` is holomorphic.
   `Ω` is closed in `U`, hence a `BaireSpace`.
2. Applying Baire's theorem to the sets `F_N` where the horizontal and vertical difference
   quotients are bounded by `N + 1`, we obtain a ball `ball z₀ r ⊆ U` on which `‖fx z‖ ≤ N + 1`
   for `z ∈ Ω ∩ ball z₀ r`.
3. Covering `closedBall 0 (N + 1)` by finitely many `ε/2`-balls and applying Baire's theorem a
   second time yields a sub-ball `ball z₁ r₁` on which `f(w + h) - f(w) - h * c_j` and
   `f(w + i h) - f(w) - i h * c_j` are bounded by `ε |h|` for `w ∈ Ω ∩ ball z₁ r₁`.
4. Splitting any rectangle `R ⊆ ball z₁ r₁` into small sub-rectangles of bounded aspect ratio
   and bounding the boundary integral around the convex hull of `Q ∩ Ω` yields
   `‖∫_∂R f dz‖ ≤ 14 ε * area(R)` for every `ε > 0`, hence `IsConservativeOn f (ball z₁ r₁)`.
5. By Morera's theorem (`Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn`),
   `f` is holomorphic on `ball z₁ r₁`, contradicting `z₁ ∈ Ω`.
-/

public section

namespace LoomanMenchoff

open Complex Metric Set Filter Topology MeasureTheory intervalIntegral
open scoped NNReal Interval

section RectIntegrals

private noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, f (x + c * I)) - (∫ x in a..b, f (x + d * I)) +
    I • (∫ y in c..d, f (b + y * I)) - I • (∫ y in c..d, f (a + y * I))

private lemma rectBoundaryIntegral_eq_zero_of_continuousOn_of_differentiableOn
    {f : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : ContinuousOn f (Icc a b ×ℂ Icc c d))
    (hd : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo c d)) :
    rectBoundaryIntegral f a b c d = 0 := by
  have hc' : ContinuousOn f (uIcc a b ×ℂ uIcc c d) := by
    simpa [uIcc_of_le hab, uIcc_of_le hcd] using hc
  have hd' : DifferentiableOn ℂ f (Ioo (min (a + c * I).re (b + d * I).re) (max (a + c * I).re (b + d * I).re) ×ℂ
      Ioo (min (a + c * I).im (b + d * I).im) (max (a + c * I).im (b + d * I).im)) := by
    intro x hx
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add, min_eq_left hab, max_eq_right hab, min_eq_left hcd,
      max_eq_right hcd] at hx
    exact (hd x hx).mono fun z hz => by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, add_im, mul_im, zero_add, min_eq_left hab, max_eq_right hab, min_eq_left hcd,
        max_eq_right hcd] at hz
      exact hz
  have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
    (a + c * I) (b + d * I) (by simpa using hc') (by simpa using hd')
  simpa [rectBoundaryIntegral] using h

private lemma rectBoundaryIntegral_split_x {f : ℂ → ℂ} {a a' b c d : ℝ}
    (ha : a ≤ a') (hb : a' ≤ b) (hcd : c ≤ d)
    (hc : ContinuousOn f (Icc a b ×ℂ Icc c d)) :
    rectBoundaryIntegral f a b c d =
      rectBoundaryIntegral f a a' c d + rectBoundaryIntegral f a' b c d := by
  have hab : a ≤ b := le_trans ha hb
  have h_horiz : ∀ y ∈ Icc c d,
      IntervalIntegrable (fun x => f (x + y * I)) volume a a' ∧
      IntervalIntegrable (fun x => f (x + y * I)) volume a' b := by
    intro y hy
    constructor
    · refine (hc.comp (by fun_prop) (fun x hx => ?_)).intervalIntegrable
      rw [uIcc_of_le ha] at hx
      exact ⟨⟨by simpa using hx.1, by simpa using le_trans hx.2 hb⟩,
        ⟨by simpa using hy.1, by simpa using hy.2⟩⟩
    · refine (hc.comp (by fun_prop) (fun x hx => ?_)).intervalIntegrable
      rw [uIcc_of_le hb] at hx
      exact ⟨⟨by simpa using le_trans ha hx.1, by simpa using hx.2⟩,
        ⟨by simpa using hy.1, by simpa using hy.2⟩⟩
  have h1 := (h_horiz c (left_mem_Icc.mpr hcd)).1
  have h2 := (h_horiz c (left_mem_Icc.mpr hcd)).2
  have h3 := (h_horiz d (right_mem_Icc.mpr hcd)).1
  have h4 := (h_horiz d (right_mem_Icc.mpr hcd)).2
  dsimp only [rectBoundaryIntegral]
  rw [← integral_add_adjacent_intervals h1 h2, ← integral_add_adjacent_intervals h3 h4]
  ring

private lemma rectBoundaryIntegral_split_y {f : ℂ → ℂ} {a b c c' d : ℝ}
    (hab : a ≤ b) (hc_le : c ≤ c') (hd_le : c' ≤ d)
    (hc : ContinuousOn f (Icc a b ×ℂ Icc c d)) :
    rectBoundaryIntegral f a b c d =
      rectBoundaryIntegral f a b c c' + rectBoundaryIntegral f a b c' d := by
  have hcd : c ≤ d := le_trans hc_le hd_le
  have h_vert : ∀ x ∈ Icc a b,
      IntervalIntegrable (fun y => f (x + y * I)) volume c c' ∧
      IntervalIntegrable (fun y => f (x + y * I)) volume c' d := by
    intro x hx
    constructor
    · refine (hc.comp (by fun_prop) (fun y hy => ?_)).intervalIntegrable
      rw [uIcc_of_le hc_le] at hy
      exact ⟨⟨by simpa using hx.1, by simpa using hx.2⟩,
        ⟨by simpa using hy.1, by simpa using le_trans hy.2 hd_le⟩⟩
    · refine (hc.comp (by fun_prop) (fun y hy => ?_)).intervalIntegrable
      rw [uIcc_of_le hd_le] at hy
      exact ⟨⟨by simpa using hx.1, by simpa using hx.2⟩,
        ⟨by simpa using le_trans hc_le hy.1, by simpa using hy.2⟩⟩
  have h1 := (h_vert b (right_mem_Icc.mpr hab)).1
  have h2 := (h_vert b (right_mem_Icc.mpr hab)).2
  have h3 := (h_vert a (left_mem_Icc.mpr hab)).1
  have h4 := (h_vert a (left_mem_Icc.mpr hab)).2
  dsimp only [rectBoundaryIntegral]
  rw [← integral_add_adjacent_intervals h1 h2, ← integral_add_adjacent_intervals h3 h4]
  simp only [smul_add]
  ring

private lemma rectBoundaryIntegral_sub_linear {f : ℂ → ℂ} (c₀ : ℂ) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hc : ContinuousOn f (Icc a b ×ℂ Icc c d)) :
    rectBoundaryIntegral f a b c d = rectBoundaryIntegral (fun z => f z - c₀ * z) a b c d := by
  have h_lin : rectBoundaryIntegral (fun z => c₀ * z) a b c d = 0 := by
    refine rectBoundaryIntegral_eq_zero_of_continuousOn_of_differentiableOn hab hcd
      (continuous_const.mul continuous_id).continuousOn
      (differentiable_const c₀ |>.mul differentiable_id).differentiableOn
  have h_eq : ∀ z, f z = (f z - c₀ * z) + c₀ * z := fun z => by ring
  have h_sub : ContinuousOn (fun z => f z - c₀ * z) (Icc a b ×ℂ Icc c d) :=
    hc.sub (continuous_const.mul continuous_id).continuousOn
  have h_int : ∀ (g : ℂ → ℂ), ContinuousOn g (Icc a b ×ℂ Icc c d) →
      (IntervalIntegrable (fun x => g (x + c * I)) volume a b ∧
       IntervalIntegrable (fun x => g (x + d * I)) volume a b ∧
       IntervalIntegrable (fun y => g (b + y * I)) volume c d ∧
       IntervalIntegrable (fun y => g (a + y * I)) volume c d) := by
    intro g hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hg.comp (by fun_prop) (fun x hx => ⟨by simpa [uIcc_of_le hab] using hx,
        by simpa using left_mem_Icc.mpr hcd⟩)).intervalIntegrable
    · exact (hg.comp (by fun_prop) (fun x hx => ⟨by simpa [uIcc_of_le hab] using hx,
        by simpa using right_mem_Icc.mpr hcd⟩)).intervalIntegrable
    · exact (hg.comp (by fun_prop) (fun y hy => ⟨by simpa using right_mem_Icc.mpr hab,
        by simpa [uIcc_of_le hcd] using hy⟩)).intervalIntegrable
    · exact (hg.comp (by fun_prop) (fun y hy => ⟨by simpa using left_mem_Icc.mpr hab,
        by simpa [uIcc_of_le hcd] using hy⟩)).intervalIntegrable
  obtain ⟨h1, h2, h3, h4⟩ := h_int _ h_sub
  obtain ⟨k1, k2, k3, k4⟩ := h_int _ (continuous_const.mul continuous_id).continuousOn
  have h_add : rectBoundaryIntegral f a b c d =
      rectBoundaryIntegral (fun z => f z - c₀ * z) a b c d +
        rectBoundaryIntegral (fun z => c₀ * z) a b c d := by
    have h_c1 : (∫ x in a..b, f (x + c * I)) =
        (∫ x in a..b, (fun z => f z - c₀ * z) (x + c * I)) +
          (∫ x in a..b, (fun z => c₀ * z) (x + c * I)) :=
      (integral_congr_ae (ae_of_all _ fun x _ => h_eq _)).trans
        (intervalIntegral.integral_add h1 k1)
    have h_c2 : (∫ x in a..b, f (x + d * I)) =
        (∫ x in a..b, (fun z => f z - c₀ * z) (x + d * I)) +
          (∫ x in a..b, (fun z => c₀ * z) (x + d * I)) :=
      (integral_congr_ae (ae_of_all _ fun x _ => h_eq _)).trans
        (intervalIntegral.integral_add h2 k2)
    have h_c3 : (∫ y in c..d, f (b + y * I)) =
        (∫ y in c..d, (fun z => f z - c₀ * z) (b + y * I)) +
          (∫ y in c..d, (fun z => c₀ * z) (b + y * I)) :=
      (integral_congr_ae (ae_of_all _ fun y _ => h_eq _)).trans
        (intervalIntegral.integral_add h3 k3)
    have h_c4 : (∫ y in c..d, f (a + y * I)) =
        (∫ y in c..d, (fun z => f z - c₀ * z) (a + y * I)) +
          (∫ y in c..d, (fun z => c₀ * z) (a + y * I)) :=
      (integral_congr_ae (ae_of_all _ fun y _ => h_eq _)).trans
        (intervalIntegral.integral_add h4 k4)
    dsimp only [rectBoundaryIntegral]
    rw [h_c1, h_c2, h_c3, h_c4]
    simp only [smul_add]
    ring
  rw [h_add, h_lin, add_zero]

private lemma rectBoundaryIntegral_bound_of_approx {f : ℂ → ℂ} {Ω : Set ℂ} {c₀ : ℂ}
    {ε δ : ℝ} (hε : 0 ≤ ε)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h_size_x : b - a ≤ δ) (h_size_y : d - c ≤ δ)
    (h_aspect_x : b - a ≤ 2 * (d - c)) (h_aspect_y : d - c ≤ 2 * (b - a))
    (hc : ContinuousOn f (Icc a b ×ℂ Icc c d))
    (hd : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo c d \ Ω))
    (hE_compact : IsCompact ((Icc a b ×ℂ Icc c d) ∩ Ω))
    (h_approx : ∀ w ∈ (Icc a b ×ℂ Icc c d) ∩ Ω, ∀ h : ℝ, |h| ≤ δ →
      ‖f (w + h) - f w - h * c₀‖ ≤ ε * |h| ∧
      ‖f (w + h * I) - f w - (h * I) * c₀‖ ≤ ε * |h|) :
    ‖rectBoundaryIntegral f a b c d‖ ≤ 14 * ε * (b - a) * (d - c) := by
  let R := Icc a b ×ℂ Icc c d
  let E := R ∩ Ω
  by_cases hE : E = ∅
  · have h_sub : Ioo a b ×ℂ Ioo c d ⊆ Ioo a b ×ℂ Ioo c d \ Ω := by
      intro z hz
      refine ⟨hz, fun hΩ => ?_⟩
      have h_mem : z ∈ E := ⟨⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩, hΩ⟩
      rw [hE] at h_mem
      exact h_mem
    have hd' : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo c d) :=
      fun z hz => (hd z (h_sub hz)).mono h_sub
    rw [rectBoundaryIntegral_eq_zero_of_continuousOn_of_differentiableOn hab hcd hc hd',
      norm_zero]
    positivity
  · obtain ⟨w₀, hw₀⟩ := Set.ne_empty_iff_nonempty.mp hE
    have hE_ne : E.Nonempty := ⟨w₀, hw₀⟩
    have hE_bdd : BddBelow (re '' E) ∧ BddAbove (re '' E) ∧
        BddBelow (im '' E) ∧ BddAbove (im '' E) := by
      refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
      · rintro x ⟨w, hw, rfl⟩; exact hw.1.1.1
      · rintro x ⟨w, hw, rfl⟩; exact hw.1.1.2
      · rintro y ⟨w, hw, rfl⟩; exact hw.1.2.1
      · rintro y ⟨w, hw, rfl⟩; exact hw.1.2.2
    let a' := sInf (re '' E)
    let b' := sSup (re '' E)
    let c' := sInf (im '' E)
    let d' := sSup (im '' E)
    have ha_le : a ≤ a' := le_csInf (hE_ne.image re) (fun _ ⟨w, hw, hx⟩ => hx ▸ hw.1.1.1)
    have hb_le : b' ≤ b := csSup_le (hE_ne.image re) (fun _ ⟨w, hw, hx⟩ => hx ▸ hw.1.1.2)
    have hc_le : c ≤ c' := le_csInf (hE_ne.image im) (fun _ ⟨w, hw, hy⟩ => hy ▸ hw.1.2.1)
    have hd_le : d' ≤ d := csSup_le (hE_ne.image im) (fun _ ⟨w, hw, hy⟩ => hy ▸ hw.1.2.2)
    have ha'b' : a' ≤ b' := csInf_le_csSup (hE_ne.image re) hE_bdd.1 hE_bdd.2.1
    have hc'd' : c' ≤ d' := csInf_le_csSup (hE_ne.image im) hE_bdd.2.2.1 hE_bdd.2.2.2
    have h_split_1 : rectBoundaryIntegral f a b c d = rectBoundaryIntegral f a' b' c' d' := by
      have hs1 := rectBoundaryIntegral_split_x ha_le (le_trans ha'b' hb_le) hcd hc
      have hs2 := rectBoundaryIntegral_split_x ha'b' hb_le hcd
        (hc.mono fun z hz => ⟨⟨le_trans ha_le hz.1.1, hz.1.2⟩, hz.2⟩)
      have hs3 := rectBoundaryIntegral_split_y ha'b' hc_le (le_trans hc'd' hd_le)
        (hc.mono fun z hz => ⟨⟨le_trans ha_le hz.1.1, le_trans hz.1.2 hb_le⟩, hz.2⟩)
      have hs4 := rectBoundaryIntegral_split_y ha'b' hc'd' hd_le
        (hc.mono fun z hz => ⟨⟨le_trans ha_le hz.1.1, le_trans hz.1.2 hb_le⟩,
          ⟨le_trans hc_le hz.2.1, hz.2.2⟩⟩)
      have hz1 : rectBoundaryIntegral f a a' c d = 0 := by
        refine rectBoundaryIntegral_eq_zero_of_continuousOn_of_differentiableOn ha_le hcd
          (hc.mono fun z hz => ⟨⟨hz.1.1, le_trans hz.1.2 (le_trans ha'b' hb_le)⟩, hz.2⟩) ?_
        intro z hz
        have h_sub : Ioo a a' ×ℂ Ioo c d ⊆ Ioo a b ×ℂ Ioo c d \ Ω := by
          intro w hw
          refine ⟨⟨⟨hw.1.1, lt_of_lt_of_le hw.1.2 (le_trans ha'b' hb_le)⟩, hw.2⟩, fun hΩ => ?_⟩
          have hw_R : w ∈ R := ⟨⟨hw.1.1.le, le_trans hw.1.2.le (le_trans ha'b' hb_le)⟩,
            Ioo_subset_Icc_self hw.2⟩
          have h_inf : a' ≤ w.re := csInf_le hE_bdd.1 ⟨w, ⟨hw_R, hΩ⟩, rfl⟩
          linarith [hw.1.2]
        exact (hd z (h_sub hz)).mono h_sub
      have hz2 : rectBoundaryIntegral f b' b c d = 0 := by
        refine rectBoundaryIntegral_eq_zero_of_continuousOn_of_differentiableOn hb_le hcd
          (hc.mono fun z hz => ⟨⟨le_trans (le_trans ha_le ha'b') hz.1.1, hz.1.2⟩, hz.2⟩) ?_
        intro z hz
        have h_sub : Ioo b' b ×ℂ Ioo c d ⊆ Ioo a b ×ℂ Ioo c d \ Ω := by
          intro w hw
          refine ⟨⟨⟨lt_of_le_of_lt (le_trans ha_le ha'b') hw.1.1, hw.1.2⟩, hw.2⟩, fun hΩ => ?_⟩
          have hw_R : w ∈ R := ⟨⟨le_trans (le_trans ha_le ha'b') hw.1.1.le, hw.1.2.le⟩,
            Ioo_subset_Icc_self hw.2⟩
          have h_sup : w.re ≤ b' := le_csSup hE_bdd.2.1 ⟨w, ⟨hw_R, hΩ⟩, rfl⟩
          linarith [hw.1.1]
        exact (hd z (h_sub hz)).mono h_sub
      have hz3 : rectBoundaryIntegral f a' b' c c' = 0 := by
        refine rectBoundaryIntegral_eq_zero_of_continuousOn_of_differentiableOn ha'b' hc_le
          (hc.mono fun z hz => ⟨⟨le_trans ha_le hz.1.1, le_trans hz.1.2 hb_le⟩,
            ⟨hz.2.1, le_trans hz.2.2 (le_trans hc'd' hd_le)⟩⟩) ?_
        intro z hz
        have h_sub : Ioo a' b' ×ℂ Ioo c c' ⊆ Ioo a b ×ℂ Ioo c d \ Ω := by
          intro w hw
          refine ⟨⟨⟨lt_of_le_of_lt ha_le hw.1.1, lt_of_lt_of_le hw.1.2 hb_le⟩,
            ⟨hw.2.1, lt_of_lt_of_le hw.2.2 (le_trans hc'd' hd_le)⟩⟩, fun hΩ => ?_⟩
          have hw_R : w ∈ R := ⟨⟨le_trans ha_le hw.1.1.le, le_trans hw.1.2.le hb_le⟩,
            ⟨hw.2.1.le, le_trans hw.2.2.le (le_trans hc'd' hd_le)⟩⟩
          have h_inf : c' ≤ w.im := csInf_le hE_bdd.2.2.1 ⟨w, ⟨hw_R, hΩ⟩, rfl⟩
          linarith [hw.2.2]
        exact (hd z (h_sub hz)).mono h_sub
      have hz4 : rectBoundaryIntegral f a' b' d' d = 0 := by
        refine rectBoundaryIntegral_eq_zero_of_continuousOn_of_differentiableOn ha'b' hd_le
          (hc.mono fun z hz => ⟨⟨le_trans ha_le hz.1.1, le_trans hz.1.2 hb_le⟩,
            ⟨le_trans (le_trans hc_le hc'd') hz.2.1, hz.2.2⟩⟩) ?_
        intro z hz
        have h_sub : Ioo a' b' ×ℂ Ioo d' d ⊆ Ioo a b ×ℂ Ioo c d \ Ω := by
          intro w hw
          refine ⟨⟨⟨lt_of_le_of_lt ha_le hw.1.1, lt_of_lt_of_le hw.1.2 hb_le⟩,
            ⟨lt_of_le_of_lt (le_trans hc_le hc'd') hw.2.1, hw.2.2⟩⟩, fun hΩ => ?_⟩
          have hw_R : w ∈ R := ⟨⟨le_trans ha_le hw.1.1.le, le_trans hw.1.2.le hb_le⟩,
            ⟨le_trans (le_trans hc_le hc'd') hw.2.1.le, hw.2.2.le⟩⟩
          have h_sup : w.im ≤ d' := le_csSup hE_bdd.2.2.2 ⟨w, ⟨hw_R, hΩ⟩, rfl⟩
          linarith [hw.2.1]
        exact (hd z (h_sub hz)).mono h_sub
      rw [hs1, hs2, hs3, hs4, hz1, hz2, hz3, hz4]
      ring
    have hc' : ContinuousOn f (Icc a' b' ×ℂ Icc c' d') :=
      hc.mono fun z hz => ⟨⟨le_trans ha_le hz.1.1, le_trans hz.1.2 hb_le⟩,
        ⟨le_trans hc_le hz.2.1, le_trans hz.2.2 hd_le⟩⟩
    rw [h_split_1, rectBoundaryIntegral_sub_linear c₀ ha'b' hc'd' hc']
    let g : ℂ → ℂ := fun z => f z - c₀ * z
    have hg_lip : ∀ w ∈ E, ∀ h : ℝ, |h| ≤ δ →
        ‖g (w + h) - g w‖ ≤ ε * |h| ∧ ‖g (w + h * I) - g w‖ ≤ ε * |h| := by
      intro w hw h hh
      have h1 := h_approx w hw h hh
      refine ⟨?_, ?_⟩
      · have : g (w + h) - g w = f (w + h) - f w - h * c₀ := by simp [g]; ring
        rw [this]; exact h1.1
      · have : g (w + h * I) - g w = f (w + h * I) - f w - (h * I) * c₀ := by simp [g]; ring
        rw [this]; exact h1.2
    -- Attain `a', b', c', d'` on the compact nonempty set `E`.
    have h_re_cpt : IsCompact (re '' E) := hE_compact.image continuous_re
    have h_im_cpt : IsCompact (im '' E) := hE_compact.image continuous_im
    obtain ⟨w_a, hw_a, hwa_eq⟩ := h_re_cpt.isClosed.csInf_mem (hE_ne.image re) hE_bdd.1
    obtain ⟨w_b, hw_b, hwb_eq⟩ := h_re_cpt.isClosed.csSup_mem (hE_ne.image re) hE_bdd.2.1
    obtain ⟨w_c, hw_c, hwc_eq⟩ := h_im_cpt.isClosed.csInf_mem (hE_ne.image im) hE_bdd.2.2.1
    obtain ⟨w_d, hw_d, hwd_eq⟩ := h_im_cpt.isClosed.csSup_mem (hE_ne.image im) hE_bdd.2.2.2
    have ha'_mem : a' ∈ re '' E := ⟨w_a, hw_a, hwa_eq⟩
    have hb'_mem : b' ∈ re '' E := ⟨w_b, hw_b, hwb_eq⟩
    have hc'_mem : c' ∈ im '' E := ⟨w_c, hw_c, hwc_eq⟩
    have hd'_mem : d' ∈ im '' E := ⟨w_d, hw_d, hwd_eq⟩
    have hw_a_re : w_a.re = a' := hwa_eq
    have hw_b_re : w_b.re = b' := hwb_eq
    have hw_c_im : w_c.im = c' := hwc_eq
    have hw_d_im : w_d.im = d' := hwd_eq
    have h_horiz_bd : ∀ x ∈ Icc a' b',
        ‖g (x + c' * I) - g (x + d' * I)‖ ≤ ε * (3 * (b' - a') + (d' - c')) := by
      intro x hx
      have hwc_re : w_c.re ∈ Icc a' b' := ⟨csInf_le hE_bdd.1 ⟨w_c, hw_c, rfl⟩,
        le_csSup hE_bdd.2.1 ⟨w_c, hw_c, rfl⟩⟩
      have hwd_re : w_d.re ∈ Icc a' b' := ⟨csInf_le hE_bdd.1 ⟨w_d, hw_d, rfl⟩,
        le_csSup hE_bdd.2.1 ⟨w_d, hw_d, rfl⟩⟩
      have h1 : ‖g (x + c' * I) - g w_c‖ ≤ ε * (b' - a') := by
        have h_eq : x + c' * I = w_c + ((x - w_c.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hw_c_im]
        rw [h_eq]
        have h_abs : |x - w_c.re| ≤ δ := by
          rw [abs_le]
          have hba : b' - a' ≤ δ := le_trans (sub_le_sub hb_le ha_le) h_size_x
          constructor <;> linarith [hx.1, hx.2, hwc_re.1, hwc_re.2]
        refine (hg_lip w_c hw_c (x - w_c.re) h_abs).1.trans ?_
        apply mul_le_mul_of_nonneg_left _ hε
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, hwc_re.1, hwc_re.2]
      have h2 : ‖g (w_c.re + d' * I) - g w_c‖ ≤ ε * (d' - c') := by
        have h_eq : (w_c.re : ℂ) + d' * I = w_c + ((d' - c' : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp [hw_c_im]
        rw [h_eq]
        have h_abs : |d' - c'| ≤ δ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hc'd')]
          exact le_trans (sub_le_sub hd_le hc_le) h_size_y
        refine (hg_lip w_c hw_c (d' - c') h_abs).2.trans ?_
        rw [abs_of_nonneg (sub_nonneg.mpr hc'd')]
      have h3 : ‖g (w_c.re + d' * I) - g w_d‖ ≤ ε * (b' - a') := by
        have h_eq : (w_c.re : ℂ) + d' * I = w_d + ((w_c.re - w_d.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hw_d_im]
        rw [h_eq]
        have h_abs : |w_c.re - w_d.re| ≤ δ := by
          rw [abs_le]
          have hba : b' - a' ≤ δ := le_trans (sub_le_sub hb_le ha_le) h_size_x
          constructor <;> linarith [hwc_re.1, hwc_re.2, hwd_re.1, hwd_re.2]
        refine (hg_lip w_d hw_d (w_c.re - w_d.re) h_abs).1.trans ?_
        apply mul_le_mul_of_nonneg_left _ hε
        rw [abs_le]
        constructor <;> linarith [hwc_re.1, hwc_re.2, hwd_re.1, hwd_re.2]
      have h4 : ‖g (x + d' * I) - g w_d‖ ≤ ε * (b' - a') := by
        have h_eq : x + d' * I = w_d + ((x - w_d.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hw_d_im]
        rw [h_eq]
        have h_abs : |x - w_d.re| ≤ δ := by
          rw [abs_le]
          have hba : b' - a' ≤ δ := le_trans (sub_le_sub hb_le ha_le) h_size_x
          constructor <;> linarith [hx.1, hx.2, hwd_re.1, hwd_re.2]
        refine (hg_lip w_d hw_d (x - w_d.re) h_abs).1.trans ?_
        apply mul_le_mul_of_nonneg_left _ hε
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, hwd_re.1, hwd_re.2]
      calc
        ‖g (x + c' * I) - g (x + d' * I)‖
            = ‖(g (x + c' * I) - g w_c) - (g (w_c.re + d' * I) - g w_c) +
                (g (w_c.re + d' * I) - g w_d) - (g (x + d' * I) - g w_d)‖ := by
              congr 1; ring
        _ ≤ ‖g (x + c' * I) - g w_c‖ + ‖g (w_c.re + d' * I) - g w_c‖ +
              ‖g (w_c.re + d' * I) - g w_d‖ + ‖g (x + d' * I) - g w_d‖ := by
            exact (norm_sub_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
        _ ≤ ε * (b' - a') + ε * (d' - c') + ε * (b' - a') + ε * (b' - a') :=
            add_le_add (add_le_add (add_le_add h1 h2) h3) h4
        _ = ε * (3 * (b' - a') + (d' - c')) := by ring
    have h_vert_bd : ∀ y ∈ Icc c' d',
        ‖g (b' + y * I) - g (a' + y * I)‖ ≤ ε * (3 * (d' - c') + (b' - a')) := by
      intro y hy
      have hwa_im : w_a.im ∈ Icc c' d' := ⟨csInf_le hE_bdd.2.2.1 ⟨w_a, hw_a, rfl⟩,
        le_csSup hE_bdd.2.2.2 ⟨w_a, hw_a, rfl⟩⟩
      have hwb_im : w_b.im ∈ Icc c' d' := ⟨csInf_le hE_bdd.2.2.1 ⟨w_b, hw_b, rfl⟩,
        le_csSup hE_bdd.2.2.2 ⟨w_b, hw_b, rfl⟩⟩
      have h1 : ‖g (b' + y * I) - g w_b‖ ≤ ε * (d' - c') := by
        have h_eq : b' + y * I = w_b + ((y - w_b.im : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp [hw_b_re]
        rw [h_eq]
        have h_abs : |y - w_b.im| ≤ δ := by
          rw [abs_le]
          have hdc : d' - c' ≤ δ := le_trans (sub_le_sub hd_le hc_le) h_size_y
          constructor <;> linarith [hy.1, hy.2, hwb_im.1, hwb_im.2]
        refine (hg_lip w_b hw_b (y - w_b.im) h_abs).2.trans ?_
        apply mul_le_mul_of_nonneg_left _ hε
        rw [abs_le]
        constructor <;> linarith [hy.1, hy.2, hwb_im.1, hwb_im.2]
      have h2 : ‖g (a' + w_b.im * I) - g w_b‖ ≤ ε * (b' - a') := by
        have h_eq : a' + w_b.im * I = w_b + ((a' - b' : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hw_b_re]
        rw [h_eq]
        have h_abs : |a' - b'| ≤ δ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha'b')]
          exact le_trans (sub_le_sub hb_le ha_le) h_size_x
        refine (hg_lip w_b hw_b (a' - b') h_abs).1.trans ?_
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha'b')]
      have h3 : ‖g (a' + w_b.im * I) - g w_a‖ ≤ ε * (d' - c') := by
        have h_eq : a' + w_b.im * I = w_a + ((w_b.im - w_a.im : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp [hw_a_re]
        rw [h_eq]
        have h_abs : |w_b.im - w_a.im| ≤ δ := by
          rw [abs_le]
          have hdc : d' - c' ≤ δ := le_trans (sub_le_sub hd_le hc_le) h_size_y
          constructor <;> linarith [hwa_im.1, hwa_im.2, hwb_im.1, hwb_im.2]
        refine (hg_lip w_a hw_a (w_b.im - w_a.im) h_abs).2.trans ?_
        apply mul_le_mul_of_nonneg_left _ hε
        rw [abs_le]
        constructor <;> linarith [hwa_im.1, hwa_im.2, hwb_im.1, hwb_im.2]
      have h4 : ‖g (a' + y * I) - g w_a‖ ≤ ε * (d' - c') := by
        have h_eq : a' + y * I = w_a + ((y - w_a.im : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp [hw_a_re]
        rw [h_eq]
        have h_abs : |y - w_a.im| ≤ δ := by
          rw [abs_le]
          have hdc : d' - c' ≤ δ := le_trans (sub_le_sub hd_le hc_le) h_size_y
          constructor <;> linarith [hy.1, hy.2, hwa_im.1, hwa_im.2]
        refine (hg_lip w_a hw_a (y - w_a.im) h_abs).2.trans ?_
        apply mul_le_mul_of_nonneg_left _ hε
        rw [abs_le]
        constructor <;> linarith [hy.1, hy.2, hwa_im.1, hwa_im.2]
      calc
        ‖g (b' + y * I) - g (a' + y * I)‖
            = ‖(g (b' + y * I) - g w_b) - (g (a' + w_b.im * I) - g w_b) +
                (g (a' + w_b.im * I) - g w_a) - (g (a' + y * I) - g w_a)‖ := by
              congr 1; ring
        _ ≤ ‖g (b' + y * I) - g w_b‖ + ‖g (a' + w_b.im * I) - g w_b‖ +
              ‖g (a' + w_b.im * I) - g w_a‖ + ‖g (a' + y * I) - g w_a‖ := by
            exact (norm_sub_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
        _ ≤ ε * (d' - c') + ε * (b' - a') + ε * (d' - c') + ε * (d' - c') :=
            add_le_add (add_le_add (add_le_add h1 h2) h3) h4
        _ = ε * (3 * (d' - c') + (b' - a')) := by ring
    have hg_cont : ContinuousOn g (Icc a' b' ×ℂ Icc c' d') :=
      hc'.sub (continuous_const.mul continuous_id).continuousOn
    have h_int_x : ‖(∫ x in a'..b', g (x + c' * I)) - (∫ x in a'..b', g (x + d' * I))‖ ≤
        ε * (3 * (b' - a') + (d' - c')) * (b' - a') := by
      have hi1 : IntervalIntegrable (fun x => g (x + c' * I)) volume a' b' :=
        (hg_cont.comp (by fun_prop) (fun x hx => ⟨by simpa [uIcc_of_le ha'b'] using hx,
          by simpa using left_mem_Icc.mpr hc'd'⟩)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun x => g (x + d' * I)) volume a' b' :=
        (hg_cont.comp (by fun_prop) (fun x hx => ⟨by simpa [uIcc_of_le ha'b'] using hx,
          by simpa using right_mem_Icc.mpr hc'd'⟩)).intervalIntegrable
      rw [← integral_sub hi1 hi2]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ε * (3 * (b' - a') + (d' - c'))) ?_).trans ?_
      · intro x hx
        rw [uIoc_of_le ha'b'] at hx
        exact h_horiz_bd x (Ioc_subset_Icc_self hx)
      · rw [abs_of_nonneg (sub_nonneg.mpr ha'b')]
    have h_int_y : ‖I • (∫ y in c'..d', g (b' + y * I)) -
          I • (∫ y in c'..d', g (a' + y * I))‖ ≤
        ε * (3 * (d' - c') + (b' - a')) * (d' - c') := by
      have hi1 : IntervalIntegrable (fun y => g (b' + y * I)) volume c' d' :=
        (hg_cont.comp (by fun_prop) (fun y hy => ⟨by simpa using right_mem_Icc.mpr ha'b',
          by simpa [uIcc_of_le hc'd'] using hy⟩)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun y => g (a' + y * I)) volume c' d' :=
        (hg_cont.comp (by fun_prop) (fun y hy => ⟨by simpa using left_mem_Icc.mpr ha'b',
          by simpa [uIcc_of_le hc'd'] using hy⟩)).intervalIntegrable
      rw [← smul_sub, norm_smul, norm_I, one_mul, ← integral_sub hi1 hi2]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ε * (3 * (d' - c') + (b' - a'))) ?_).trans ?_
      · intro y hy
        rw [uIoc_of_le hc'd'] at hy
        exact h_vert_bd y (Ioc_subset_Icc_self hy)
      · rw [abs_of_nonneg (sub_nonneg.mpr hc'd')]
    have h_sum_bd : ‖rectBoundaryIntegral g a' b' c' d'‖ ≤
        ε * (3 * (b - a) ^ 2 + 2 * (b - a) * (d - c) + 3 * (d - c) ^ 2) := by
      have hba : b' - a' ≤ b - a := sub_le_sub hb_le ha_le
      have hdc : d' - c' ≤ d - c := sub_le_sub hd_le hc_le
      have hba0 : 0 ≤ b' - a' := sub_nonneg.mpr ha'b'
      have hdc0 : 0 ≤ d' - c' := sub_nonneg.mpr hc'd'
      calc
        ‖rectBoundaryIntegral g a' b' c' d'‖
            = ‖((∫ x in a'..b', g (x + c' * I)) - (∫ x in a'..b', g (x + d' * I))) +
                (I • (∫ y in c'..d', g (b' + y * I)) - I • (∫ y in c'..d', g (a' + y * I)))‖ := by
              dsimp only [rectBoundaryIntegral]; congr 1; ring
        _ ≤ ‖(∫ x in a'..b', g (x + c' * I)) - (∫ x in a'..b', g (x + d' * I))‖ +
              ‖I • (∫ y in c'..d', g (b' + y * I)) - I • (∫ y in c'..d', g (a' + y * I))‖ :=
            norm_add_le _ _
        _ ≤ ε * (3 * (b' - a') + (d' - c')) * (b' - a') +
              ε * (3 * (d' - c') + (b' - a')) * (d' - c') := add_le_add h_int_x h_int_y
        _ ≤ ε * (3 * (b - a) + (d - c)) * (b - a) +
              ε * (3 * (d - c) + (b - a)) * (d - c) := by
            gcongr
        _ = ε * (3 * (b - a) ^ 2 + 2 * (b - a) * (d - c) + 3 * (d - c) ^ 2) := by ring
    refine h_sum_bd.trans ?_
    have h_sq1 : (b - a) ^ 2 ≤ 2 * (b - a) * (d - c) := by
      nlinarith [sub_nonneg.mpr hab]
    have h_sq2 : (d - c) ^ 2 ≤ 2 * (b - a) * (d - c) := by
      nlinarith [sub_nonneg.mpr hcd]
    nlinarith [hε]

private lemma rectBoundaryIntegral_split_finset_x {f : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (m : ℕ) (hm : 0 < m)
    (hc : ContinuousOn f (Icc a b ×ℂ Icc c d)) :
    rectBoundaryIntegral f a b c d =
      ∑ i ∈ Finset.range m,
        rectBoundaryIntegral f
          (a + (i : ℝ) * ((b - a) / m)) (a + ((i + 1 : ℕ) : ℝ) * ((b - a) / m)) c d := by
  have hx_eq : ∀ k : ℕ, k ≤ m →
      rectBoundaryIntegral f a (a + (k : ℝ) * ((b - a) / m)) c d =
        ∑ i ∈ Finset.range k,
          rectBoundaryIntegral f
            (a + (i : ℝ) * ((b - a) / m)) (a + ((i + 1 : ℕ) : ℝ) * ((b - a) / m)) c d := by
    intro k hk
    induction k with
    | zero => simp [rectBoundaryIntegral]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
      have h0 : a ≤ a + (k : ℝ) * ((b - a) / m) := by
        have : 0 ≤ (k : ℝ) * ((b - a) / m) := by positivity
        linarith
      have h1 : a + (k : ℝ) * ((b - a) / m) ≤ a + ((k + 1 : ℕ) : ℝ) * ((b - a) / m) := by
        have h_nonneg : 0 ≤ (b - a) / m := by positivity
        push_cast
        linarith
      have h2 : a + ((k + 1 : ℕ) : ℝ) * ((b - a) / m) ≤ b := by
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk
        have h_nonneg : 0 ≤ (b - a) / m := by positivity
        calc
          a + ((k + 1 : ℕ) : ℝ) * ((b - a) / m)
              ≤ a + (m : ℝ) * ((b - a) / m) := by gcongr
          _ = b := by
            have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
            field_simp [hm_ne]
            ring
      exact rectBoundaryIntegral_split_x h0 h1 hcd
        (hc.mono fun z hz => ⟨⟨hz.1.1, le_trans hz.1.2 h2⟩, hz.2⟩)
  have h_end := hx_eq m le_rfl
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h_b : a + (m : ℝ) * ((b - a) / m) = b := by field_simp [hm_ne]; ring
  rwa [h_b] at h_end

private lemma rectBoundaryIntegral_split_finset_y {f : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (n : ℕ) (hn : 0 < n)
    (hc : ContinuousOn f (Icc a b ×ℂ Icc c d)) :
    rectBoundaryIntegral f a b c d =
      ∑ j ∈ Finset.range n,
        rectBoundaryIntegral f a b
          (c + (j : ℝ) * ((d - c) / n)) (c + ((j + 1 : ℕ) : ℝ) * ((d - c) / n)) := by
  have hy_eq : ∀ k : ℕ, k ≤ n →
      rectBoundaryIntegral f a b c (c + (k : ℝ) * ((d - c) / n)) =
        ∑ j ∈ Finset.range k,
          rectBoundaryIntegral f a b
            (c + (j : ℝ) * ((d - c) / n)) (c + ((j + 1 : ℕ) : ℝ) * ((d - c) / n)) := by
    intro k hk
    induction k with
    | zero => simp [rectBoundaryIntegral]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
      have h0 : c ≤ c + (k : ℝ) * ((d - c) / n) := by
        have : 0 ≤ (k : ℝ) * ((d - c) / n) := by positivity
        linarith
      have h1 : c + (k : ℝ) * ((d - c) / n) ≤ c + ((k + 1 : ℕ) : ℝ) * ((d - c) / n) := by
        have h_nonneg : 0 ≤ (d - c) / n := by positivity
        push_cast
        linarith
      have h2 : c + ((k + 1 : ℕ) : ℝ) * ((d - c) / n) ≤ d := by
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
        have h_nonneg : 0 ≤ (d - c) / n := by positivity
        calc
          c + ((k + 1 : ℕ) : ℝ) * ((d - c) / n)
              ≤ c + (n : ℝ) * ((d - c) / n) := by gcongr
          _ = d := by
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            field_simp [hn_ne]
            ring
      exact rectBoundaryIntegral_split_y hab h0 h1
        (hc.mono fun z hz => ⟨hz.1, ⟨hz.2.1, le_trans hz.2.2 h2⟩⟩)
  have h_end := hy_eq n le_rfl
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h_d : c + (n : ℝ) * ((d - c) / n) = d := by field_simp [hn_ne]; ring
  rwa [h_d] at h_end

private lemma rectBoundaryIntegral_bound_of_grid {f : ℂ → ℂ} {Ω : Set ℂ} {c₀ : ℂ}
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : ContinuousOn f (Icc a b ×ℂ Icc c d))
    (hd : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo c d \ Ω))
    (hE_compact : IsCompact ((Icc a b ×ℂ Icc c d) ∩ Ω))
    (h_approx : ∀ w ∈ (Icc a b ×ℂ Icc c d) ∩ Ω, ∀ h : ℝ, |h| ≤ δ →
      ‖f (w + h) - f w - h * c₀‖ ≤ ε * |h| ∧
      ‖f (w + h * I) - f w - (h * I) * c₀‖ ≤ ε * |h|) :
    ‖rectBoundaryIntegral f a b c d‖ ≤ 14 * ε * (b - a) * (d - c) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [rectBoundaryIntegral]
  rcases eq_or_lt_of_le hcd with rfl | hcd_lt
  · simp [rectBoundaryIntegral]
  let s : ℝ := min (min (b - a) (d - c)) δ
  have hs_pos : 0 < s := lt_min (lt_min (sub_pos.mpr hab_lt) (sub_pos.mpr hcd_lt)) hδ
  have hs_x : s ≤ b - a := (min_le_left _ _).trans (min_le_left _ _)
  have hs_y : s ≤ d - c := (min_le_left _ _).trans (min_le_right _ _)
  have hs_δ : s ≤ δ := min_le_right _ _
  let m : ℕ := Nat.ceil ((b - a) / s)
  let n : ℕ := Nat.ceil ((d - c) / s)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hab_lt) hs_pos)
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hcd_lt) hs_pos)
  have hm_ge : (b - a) / s ≤ m := Nat.le_ceil _
  have hn_ge : (d - c) / s ≤ n := Nat.le_ceil _
  have hm_lt : (m : ℝ) < (b - a) / s + 1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hab) hs_pos.le)
  have hn_lt : (n : ℝ) < (d - c) / s + 1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hcd) hs_pos.le)
  have hm_le_2 : (m : ℝ) ≤ 2 * ((b - a) / s) := by
    have h1 : 1 ≤ (b - a) / s := (one_le_div hs_pos).mpr hs_x
    linarith
  have hn_le_2 : (n : ℝ) ≤ 2 * ((d - c) / s) := by
    have h1 : 1 ≤ (d - c) / s := (one_le_div hs_pos).mpr hs_y
    linarith
  let dx : ℝ := (b - a) / m
  let dy : ℝ := (d - c) / n
  have hdx_pos : 0 < dx := div_pos (sub_pos.mpr hab_lt) (Nat.cast_pos.mpr hm_pos)
  have hdy_pos : 0 < dy := div_pos (sub_pos.mpr hcd_lt) (Nat.cast_pos.mpr hn_pos)
  have hdx_le_s : dx ≤ s := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
    calc
      b - a = s * ((b - a) / s) := by field_simp [hs_pos.ne']
      _ ≤ s * m := mul_le_mul_of_nonneg_left hm_ge hs_pos.le
      _ = s * (m : ℝ) := rfl
  have hdy_le_s : dy ≤ s := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
    calc
      d - c = s * ((d - c) / s) := by field_simp [hs_pos.ne']
      _ ≤ s * n := mul_le_mul_of_nonneg_left hn_ge hs_pos.le
      _ = s * (n : ℝ) := rfl
  have hs_le_2dx : s ≤ 2 * dx := by
    have : s * (m : ℝ) ≤ 2 * (b - a) := by
      calc
        s * (m : ℝ) ≤ s * (2 * ((b - a) / s)) := mul_le_mul_of_nonneg_left hm_le_2 hs_pos.le
        _ = 2 * (b - a) := by field_simp [hs_pos.ne']
    dsimp only [dx]
    have h_div : s ≤ 2 * (b - a) / m := (le_div_iff₀ (Nat.cast_pos.mpr hm_pos)).mpr this
    simpa [mul_div_assoc] using h_div
  have hs_le_2dy : s ≤ 2 * dy := by
    have : s * (n : ℝ) ≤ 2 * (d - c) := by
      calc
        s * (n : ℝ) ≤ s * (2 * ((d - c) / s)) := mul_le_mul_of_nonneg_left hn_le_2 hs_pos.le
        _ = 2 * (d - c) := by field_simp [hs_pos.ne']
    dsimp only [dy]
    have h_div : s ≤ 2 * (d - c) / n := (le_div_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr this
    simpa [mul_div_assoc] using h_div
  have h_aspect_x : dx ≤ 2 * dy := hdx_le_s.trans hs_le_2dy
  have h_aspect_y : dy ≤ 2 * dx := hdy_le_s.trans hs_le_2dx
  rw [rectBoundaryIntegral_split_finset_x hab hcd m hm_pos hc]
  have h_sum_split :
      (∑ i ∈ Finset.range m, rectBoundaryIntegral f (a + (i : ℝ) * dx) (a + ((i + 1 : ℕ) : ℝ) * dx) c d) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        rectBoundaryIntegral f (a + (i : ℝ) * dx) (a + ((i + 1 : ℕ) : ℝ) * dx)
          (c + (j : ℝ) * dy) (c + ((j + 1 : ℕ) : ℝ) * dy) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    have h_ai : a ≤ a + (i : ℝ) * dx := by
      have : 0 ≤ (i : ℝ) * dx := by positivity
      linarith
    have h_ai1 : a + (i : ℝ) * dx ≤ a + ((i + 1 : ℕ) : ℝ) * dx := by push_cast; linarith
    have h_bi1 : a + ((i + 1 : ℕ) : ℝ) * dx ≤ b := by
      have h_le : ((i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hi_lt
      calc
        a + ((i + 1 : ℕ) : ℝ) * dx ≤ a + (m : ℝ) * dx := by gcongr
        _ = b := by
          dsimp only [dx]
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          field_simp [hm_ne]; ring
    exact rectBoundaryIntegral_split_finset_y h_ai1 hcd n hn_pos
      (hc.mono fun z hz => ⟨⟨le_trans h_ai hz.1.1, le_trans hz.1.2 h_bi1⟩, hz.2⟩)
  rw [h_sum_split]
  have h_cell_bd : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range n,
      ‖rectBoundaryIntegral f (a + (i : ℝ) * dx) (a + ((i + 1 : ℕ) : ℝ) * dx)
        (c + (j : ℝ) * dy) (c + ((j + 1 : ℕ) : ℝ) * dy)‖ ≤ 14 * ε * dx * dy := by
    intro i hi j hj
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hj_lt : j < n := Finset.mem_range.mp hj
    let ai := a + (i : ℝ) * dx
    let bi := a + ((i + 1 : ℕ) : ℝ) * dx
    let cj := c + (j : ℝ) * dy
    let dj := c + ((j + 1 : ℕ) : ℝ) * dy
    have hai_ge : a ≤ ai := by
      dsimp only [ai]
      have : 0 ≤ (i : ℝ) * dx := by positivity
      linarith
    have hbi_le : bi ≤ b := by
      have h_le : ((i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hi_lt
      calc
        bi ≤ a + (m : ℝ) * dx := by dsimp only [bi]; gcongr
        _ = b := by
          dsimp only [dx]
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          field_simp [hm_ne]; ring
    have hcj_ge : c ≤ cj := by
      dsimp only [cj]
      have : 0 ≤ (j : ℝ) * dy := by positivity
      linarith
    have hdj_le : dj ≤ d := by
      have h_le : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj_lt
      calc
        dj ≤ c + (n : ℝ) * dy := by dsimp only [dj]; gcongr
        _ = d := by
          dsimp only [dy]
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          field_simp [hn_ne]; ring
    have h_diff_x : bi - ai = dx := by dsimp only [ai, bi]; push_cast; ring
    have h_diff_y : dj - cj = dy := by dsimp only [cj, dj]; push_cast; ring
    have hab_i : ai ≤ bi := by linarith
    have hcd_j : cj ≤ dj := by linarith
    have h_sub_R : Icc ai bi ×ℂ Icc cj dj ⊆ Icc a b ×ℂ Icc c d := fun z hz =>
      ⟨⟨le_trans hai_ge hz.1.1, le_trans hz.1.2 hbi_le⟩,
        ⟨le_trans hcj_ge hz.2.1, le_trans hz.2.2 hdj_le⟩⟩
    have h_sub_Ioo : Ioo ai bi ×ℂ Ioo cj dj \ Ω ⊆ Ioo a b ×ℂ Ioo c d \ Ω := fun z hz =>
      ⟨⟨⟨lt_of_le_of_lt hai_ge hz.1.1.1, lt_of_lt_of_le hz.1.1.2 hbi_le⟩,
        ⟨lt_of_le_of_lt hcj_ge hz.1.2.1, lt_of_lt_of_le hz.1.2.2 hdj_le⟩⟩, hz.2⟩
    have h_cpt_ij : IsCompact ((Icc ai bi ×ℂ Icc cj dj) ∩ Ω) := by
      have h_eq : (Icc ai bi ×ℂ Icc cj dj) ∩ Ω =
          (Icc ai bi ×ℂ Icc cj dj) ∩ ((Icc a b ×ℂ Icc c d) ∩ Ω) := by
        ext z; simp only [mem_inter_iff]; tauto
      rw [h_eq]
      exact hE_compact.inter_left (isClosed_Icc.reProdIm isClosed_Icc)
    have h_bd := rectBoundaryIntegral_bound_of_approx hε hab_i hcd_j
      (h_diff_x ▸ hdx_le_s.trans hs_δ) (h_diff_y ▸ hdy_le_s.trans hs_δ)
      (by rw [h_diff_x, h_diff_y]; exact h_aspect_x)
      (by rw [h_diff_x, h_diff_y]; exact h_aspect_y)
      (hc.mono h_sub_R) (hd.mono h_sub_Ioo) h_cpt_ij
      (fun w hw => h_approx w ⟨h_sub_R hw.1, hw.2⟩)
    rwa [h_diff_x, h_diff_y] at h_bd
  calc
    ‖∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        rectBoundaryIntegral f (a + (i : ℝ) * dx) (a + ((i + 1 : ℕ) : ℝ) * dx)
          (c + (j : ℝ) * dy) (c + ((j + 1 : ℕ) : ℝ) * dy)‖
        ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
          ‖rectBoundaryIntegral f (a + (i : ℝ) * dx) (a + ((i + 1 : ℕ) : ℝ) * dx)
            (c + (j : ℝ) * dy) (c + ((j + 1 : ℕ) : ℝ) * dy)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _ ∈ Finset.range m, ∑ _ ∈ Finset.range n, 14 * ε * dx * dy :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h_cell_bd i hi j hj
    _ = (m : ℝ) * (n : ℝ) * (14 * ε * dx * dy) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ = 14 * ε * (b - a) * (d - c) := by
        dsimp only [dx, dy]
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        field_simp [hm_ne, hn_ne]

end RectIntegrals

section LipschitzFTC

/-- 1D Fundamental Theorem of Calculus for a `K`-Lipschitz function `h : ℝ → ℂ`:
`∫ x in a..b, deriv h x = h b - h a`. -/
private lemma lipschitz_intervalIntegral_deriv_eq_sub {h : ℝ → ℂ} {K : ℝ≥0}
    (hh : LipschitzWith K h) (a b : ℝ) :
    ∫ x in a..b, deriv h x = h b - h a := by
  have h_ae : ∀ᵐ x ∂(volume : Measure ℝ), DifferentiableAt ℝ h x :=
    hh.ae_differentiableAt_real
  let D : ℕ → ℝ → ℂ := fun n x => (h (x + 1 / ((n : ℝ) + 1)) - h x) * ((n : ℝ) + 1)
  have hD_meas : ∀ n, AEStronglyMeasurable (D n) volume := fun n =>
    (((hh.continuous.comp (continuous_id.add continuous_const)).sub hh.continuous).mul
      continuous_const).aestronglyMeasurable
  have hD_bound : ∀ n, ∀ x, ‖D n x‖ ≤ (K : ℝ) := fun n x => by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn_norm : ‖(((n : ℝ) : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      have h0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      calc ‖(((n : ℝ) : ℂ) + 1)‖ = ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖ := by push_cast; rfl
        _ = (n : ℝ) + 1 := by rw [Complex.norm_real, Real.norm_of_nonneg h0]
    rw [norm_mul, hn_norm]
    have h_lip := hh.dist_le_mul (x + 1 / ((n : ℝ) + 1)) x
    rw [Complex.dist_eq] at h_lip
    simp only [Real.dist_eq, add_sub_cancel_left, abs_of_pos (one_div_pos.mpr hn_pos)] at h_lip
    calc
      ‖h (x + 1 / ((n : ℝ) + 1)) - h x‖ * ((n : ℝ) + 1)
          ≤ ((K : ℝ) * (1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right h_lip hn_pos.le
      _ = (K : ℝ) := by field_simp [hn_pos.ne']
  have hD_tendsto : ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun n => D n x) atTop (𝓝 (deriv h x)) := by
    filter_upwards [h_ae] with x hx
    have h_slope := hx.hasDerivAt.tendsto_slope_zero
    have h_inv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => one_div_ne_zero (by positivity)⟩
    have h_comp := h_slope.comp h_inv
    refine h_comp.congr fun n => ?_
    have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [Function.comp_apply, D]
    rw [one_div, inv_inv, Complex.real_smul, mul_comm]
    push_cast
    rfl
  have h_lim_int : Tendsto (fun n => ∫ x in a..b, D n x) atTop (𝓝 (∫ x in a..b, deriv h x)) := by
    simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    refine Tendsto.const_smul ?_ _
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (K : ℝ))
      (fun n => (hD_meas n).restrict) (integrableOn_const (hs := measure_uIoc_lt_top.ne))
      (fun n => ae_of_all _ fun x => hD_bound n x) (ae_restrict_of_ae hD_tendsto)
  have h_shift : ∀ n, ∫ x in a..b, D n x =
      ((n : ℝ) + 1) * ((∫ x in b..(b + 1 / ((n : ℝ) + 1)), h x) -
        (∫ x in a..(a + 1 / ((n : ℝ) + 1)), h x)) := by
    intro n
    let d : ℝ := 1 / ((n : ℝ) + 1)
    have h_int1 : IntervalIntegrable (fun x => h (x + d)) volume a b :=
      (hh.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    have h_int2 : IntervalIntegrable h volume a b := hh.continuous.intervalIntegrable _ _
    dsimp only [D]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub h_int1 h_int2,
      intervalIntegral.integral_comp_add_right h d]
    have h_adj1 : (∫ x in (a + d)..(b + d), h x) =
        (∫ x in (a + d)..b, h x) + (∫ x in b..(b + d), h x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hh.continuous.intervalIntegrable _ _) (hh.continuous.intervalIntegrable _ _)).symm
    have h_adj2 : (∫ x in a..b, h x) =
        (∫ x in a..(a + d), h x) + (∫ x in (a + d)..b, h x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hh.continuous.intervalIntegrable _ _) (hh.continuous.intervalIntegrable _ _)).symm
    rw [h_adj1, h_adj2]
    ring
  have h_avg_tendsto : ∀ c : ℝ,
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ∫ x in c..(c + 1 / ((n : ℝ) + 1)), h x)
        atTop (𝓝 (h c)) := by
    intro c
    have h_hasDeriv : HasDerivAt (fun t : ℝ => ∫ x in c..t, h x) (h c) c :=
      intervalIntegral.integral_hasDerivAt_right (hh.continuous.intervalIntegrable _ _)
        (hh.continuous.stronglyMeasurableAtFilter _ _) hh.continuous.continuousAt
    have h_slope := h_hasDeriv.tendsto_slope_zero
    have h_inv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => one_div_ne_zero (by positivity)⟩
    refine (h_slope.comp h_inv).congr fun n => ?_
    have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [Function.comp_apply, intervalIntegral.integral_same, sub_zero]
    rw [one_div, inv_inv, Complex.real_smul]
    push_cast
    rfl
  have h_lim_rhs : Tendsto (fun n => ∫ x in a..b, D n x) atTop (𝓝 (h b - h a)) := by
    simp_rw [h_shift, mul_sub]
    exact (h_avg_tendsto b).sub (h_avg_tendsto a)
  exact tendsto_nhds_unique h_lim_int h_lim_rhs

end LipschitzFTC

section LipschitzRectBoundary

open Classical in
/-- The set of isolated points of any subset `S : Set ℝ` is countable. -/
private lemma countable_isolated_points_real (S : Set ℝ) :
    {x ∈ S | ∃ r > 0, S ∩ Ioo (x - r) (x + r) ⊆ {x}}.Countable := by
  let S_iso := {x ∈ S | ∃ r > 0, S ∩ Ioo (x - r) (x + r) ⊆ {x}}
  have h_pair : ∀ x : S_iso, ∃ q : ℚ × ℚ,
      (q.1 : ℝ) < x.1 ∧ (x.1 : ℝ) < q.2 ∧
        (S ∩ Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ {x.1}) := by
    rintro ⟨x, hxS, r, hr, hsub⟩
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self x hr)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right x hr)
    refine ⟨(q₁, q₂), hq₁_hi, hq₂_lo, fun y ⟨hyS, hy_lo, hy_hi⟩ => ?_⟩
    exact hsub ⟨hyS, hq₁_lo.trans hy_lo, hy_hi.trans hq₂_hi⟩
  choose q hq using h_pair
  have h_inj : Function.Injective q := by
    intro x₁ x₂ h_eq
    have h1 := hq x₁
    have h2 := hq x₂
    rw [h_eq] at h1
    have hx₁_mem : (x₁ : ℝ) ∈ {x₂.1} :=
      h2.2.2 ⟨x₁.2.1, h1.1, h1.2.1⟩
    exact Subtype.ext (mem_singleton_iff.mp hx₁_mem)
  exact h_inj.countable

/-- Measurable pointwise limsup in `ℝ` via `EReal`, used to represent directional derivatives
of a Lipschitz function on `ℝ × ℝ` as a jointly measurable function. -/
private noncomputable def limQuotReal (u : ℕ → ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Filter.atTop.limsup (fun n => (u n p : EReal))).toReal

private lemma measurable_limQuotReal {u : ℕ → ℝ × ℝ → ℝ}
    (hu : ∀ n, Measurable (u n)) : Measurable (limQuotReal u) :=
  measurable_ereal_toReal.comp
    (Measurable.limsup (fun n => measurable_coe_real_ereal.comp (hu n)))

private lemma abs_limQuotReal_le {u : ℕ → ℝ × ℝ → ℝ} {K : ℝ} (_hK : 0 ≤ K)
    (hu : ∀ n p, |u n p| ≤ K) (p : ℝ × ℝ) : |limQuotReal u p| ≤ K := by
  have h_le : Filter.atTop.limsup (fun n => (u n p : EReal)) ≤ (K : EReal) :=
    Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n =>
      EReal.coe_le_coe_iff.mpr (neg_le_of_abs_le (hu n p)))
      (Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr ((le_abs_self (u n p)).trans (hu n p)))
  have h_ge : ((-K : ℝ) : EReal) ≤ Filter.atTop.limsup (fun n => (u n p : EReal)) :=
    Filter.le_limsup_of_frequently_le (Frequently.of_forall fun n =>
      EReal.coe_le_coe_iff.mpr (neg_le_of_abs_le (hu n p)))
  have h_ne_bot : Filter.atTop.limsup (fun n => (u n p : EReal)) ≠ ⊥ := fun h => by
    rw [h] at h_ge
    exact not_le_of_gt (EReal.bot_lt_coe (-K)) h_ge
  have h_ne_top : Filter.atTop.limsup (fun n => (u n p : EReal)) ≠ ⊤ := fun h => by
    rw [h] at h_le
    exact not_le_of_gt (EReal.coe_lt_top K) h_le
  have h_toReal_le : limQuotReal u p ≤ K := by
    rw [limQuotReal, ← EReal.toReal_coe K]
    exact EReal.toReal_le_toReal h_le h_ne_bot (EReal.coe_ne_top K)
  have h_toReal_ge : -K ≤ limQuotReal u p := by
    rw [limQuotReal, ← EReal.toReal_coe (-K)]
    exact EReal.toReal_le_toReal h_ge (EReal.coe_ne_bot (-K)) h_ne_top
  exact abs_le.mpr ⟨h_toReal_ge, h_toReal_le⟩

private lemma limQuotReal_eq_of_tendsto {u : ℕ → ℝ × ℝ → ℝ} {p : ℝ × ℝ} {L : ℝ}
    (h : Tendsto (fun n => u n p) atTop (𝓝 L)) : limQuotReal u p = L := by
  have hE : Tendsto (fun n => (u n p : EReal)) atTop (𝓝 (L : EReal)) :=
    EReal.tendsto_coe.mpr h
  rw [limQuotReal, hE.limsup_eq, EReal.toReal_coe]

private noncomputable def lipDerivX (g : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (limQuotReal (fun n q => ((g (((q.1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (q.2 : ℂ) * I) -
      g ((q.1 : ℂ) + (q.2 : ℂ) * I)) * (((n : ℝ) + 1 : ℝ) : ℂ)).re) p : ℂ) +
    (limQuotReal (fun n q => ((g (((q.1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (q.2 : ℂ) * I) -
      g ((q.1 : ℂ) + (q.2 : ℂ) * I)) * (((n : ℝ) + 1 : ℝ) : ℂ)).im) p : ℂ) * I

private noncomputable def lipDerivY (g : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (limQuotReal (fun n q => ((g ((q.1 : ℂ) + ((q.2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) -
      g ((q.1 : ℂ) + (q.2 : ℂ) * I)) * (((n : ℝ) + 1 : ℝ) : ℂ)).re) p : ℂ) +
    (limQuotReal (fun n q => ((g ((q.1 : ℂ) + ((q.2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) -
      g ((q.1 : ℂ) + (q.2 : ℂ) * I)) * (((n : ℝ) + 1 : ℝ) : ℂ)).im) p : ℂ) * I

private lemma measurable_lipDerivX {g : ℂ → ℂ} (hg : Continuous g) :
    Measurable (lipDerivX g) := by
  refine Measurable.add (Complex.measurable_ofReal.comp (measurable_limQuotReal fun n => ?_))
    ((Complex.measurable_ofReal.comp (measurable_limQuotReal fun n => ?_)).mul measurable_const)
  · exact (Complex.continuous_re.comp (((hg.comp (by fun_prop)).sub (hg.comp (by fun_prop))).mul
      continuous_const)).measurable
  · exact (Complex.continuous_im.comp (((hg.comp (by fun_prop)).sub (hg.comp (by fun_prop))).mul
      continuous_const)).measurable

private lemma measurable_lipDerivY {g : ℂ → ℂ} (hg : Continuous g) :
    Measurable (lipDerivY g) := by
  refine Measurable.add (Complex.measurable_ofReal.comp (measurable_limQuotReal fun n => ?_))
    ((Complex.measurable_ofReal.comp (measurable_limQuotReal fun n => ?_)).mul measurable_const)
  · exact (Complex.continuous_re.comp (((hg.comp (by fun_prop)).sub (hg.comp (by fun_prop))).mul
      continuous_const)).measurable
  · exact (Complex.continuous_im.comp (((hg.comp (by fun_prop)).sub (hg.comp (by fun_prop))).mul
      continuous_const)).measurable

private lemma norm_lipDerivX_le {g : ℂ → ℂ} {K : ℝ≥0} (hg : LipschitzWith K g) (p : ℝ × ℝ) :
    ‖lipDerivX g p‖ ≤ 2 * (K : ℝ) := by
  have h_bd : ∀ (n : ℕ) (q : ℝ × ℝ),
      ‖(g (((q.1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (q.2 : ℂ) * I) -
          g ((q.1 : ℂ) + (q.2 : ℂ) * I)) * (((n : ℝ) + 1 : ℝ) : ℂ)‖ ≤ K := by
    intro n q
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
    have hn_norm : ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖ = (n : ℝ) + 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hn_pos.le]
    rw [norm_mul, hn_norm]
    have h_lip := hg.dist_le_mul (((q.1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (q.2 : ℂ) * I)
      ((q.1 : ℂ) + (q.2 : ℂ) * I)
    rw [Complex.dist_eq, Complex.dist_eq] at h_lip
    have h_sub : ((q.1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (q.2 : ℂ) * I - ((q.1 : ℂ) + (q.2 : ℂ) * I) =
        ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [h_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn_pos)] at h_lip
    calc ‖g (((q.1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (q.2 : ℂ) * I) - g ((q.1 : ℂ) + (q.2 : ℂ) * I)‖ *
          ((n : ℝ) + 1)
        ≤ ((K : ℝ) * (1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h_lip hn_pos.le
      _ = K := by field_simp [hn_pos.ne']
  have h1 := abs_limQuotReal_le K.2 (fun n q => (Complex.abs_re_le_norm _).trans (h_bd n q)) p
  have h2 := abs_limQuotReal_le K.2 (fun n q => (Complex.abs_im_le_norm _).trans (h_bd n q)) p
  calc ‖lipDerivX g p‖
      ≤ ‖(limQuotReal _ p : ℂ)‖ + ‖(limQuotReal _ p : ℂ) * I‖ := norm_add_le _ _
    _ = |limQuotReal _ p| + |limQuotReal _ p| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (K : ℝ) + (K : ℝ) := add_le_add h1 h2
    _ = 2 * (K : ℝ) := by ring

private lemma norm_lipDerivY_le {g : ℂ → ℂ} {K : ℝ≥0} (hg : LipschitzWith K g) (p : ℝ × ℝ) :
    ‖lipDerivY g p‖ ≤ 2 * (K : ℝ) := by
  have h_bd : ∀ (n : ℕ) (q : ℝ × ℝ),
      ‖(g ((q.1 : ℂ) + ((q.2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) - g (q.1 + q.2 * I)) *
        (((n : ℝ) + 1 : ℝ) : ℂ)‖ ≤ K := by
    intro n q
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn_norm : ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖ = (n : ℝ) + 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hn_pos.le]
    rw [norm_mul, hn_norm]
    have h_lip := hg.dist_le_mul ((q.1 : ℂ) + ((q.2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) (q.1 + q.2 * I)
    rw [Complex.dist_eq, Complex.dist_eq] at h_lip
    have h_sub : (q.1 : ℂ) + ((q.2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I - ((q.1 : ℂ) + (q.2 : ℂ) * I) =
        ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I := by push_cast; ring
    rw [h_sub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hn_pos)] at h_lip
    calc ‖g ((q.1 : ℂ) + ((q.2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) - g (q.1 + q.2 * I)‖ * ((n : ℝ) + 1)
        ≤ ((K : ℝ) * (1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h_lip hn_pos.le
      _ = K := by field_simp [hn_pos.ne']
  have h1 := abs_limQuotReal_le K.2 (fun n q => (Complex.abs_re_le_norm _).trans (h_bd n q)) p
  have h2 := abs_limQuotReal_le K.2 (fun n q => (Complex.abs_im_le_norm _).trans (h_bd n q)) p
  calc ‖lipDerivY g p‖
      ≤ ‖(limQuotReal _ p : ℂ)‖ + ‖(limQuotReal _ p : ℂ) * I‖ := norm_add_le _ _
    _ = |limQuotReal _ p| + |limQuotReal _ p| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (K : ℝ) + (K : ℝ) := add_le_add h1 h2
    _ = 2 * (K : ℝ) := by ring

private lemma lipDerivX_eq_deriv {g : ℂ → ℂ} {x y : ℝ}
    (hx : DifferentiableAt ℝ (fun t : ℝ => g (t + y * I)) x) :
    lipDerivX g (x, y) = deriv (fun t : ℝ => g (t + y * I)) x := by
  have h_inv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => one_div_ne_zero (by positivity)⟩
  have h_tend : Tendsto (fun n : ℕ =>
      (g (((x + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I) - g ((x : ℂ) + (y : ℂ) * I)) *
        (((n : ℝ) + 1 : ℝ) : ℂ))
      atTop (𝓝 (deriv (fun t : ℝ => g (t + y * I)) x)) := by
    refine (hx.hasDerivAt.tendsto_slope_zero.comp h_inv).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [one_div, inv_inv, Complex.real_smul, mul_comm]
  have h_re : limQuotReal (fun (n : ℕ) q => ((g (((q.1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (q.2 : ℂ) * I) -
      g ((q.1 : ℂ) + (q.2 : ℂ) * I)) * (((n : ℝ) + 1 : ℝ) : ℂ)).re) (x, y) =
      (deriv (fun t : ℝ => g (t + y * I)) x).re :=
    limQuotReal_eq_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp h_tend)
  have h_im : limQuotReal (fun (n : ℕ) q => ((g (((q.1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (q.2 : ℂ) * I) -
      g ((q.1 : ℂ) + (q.2 : ℂ) * I)) * (((n : ℝ) + 1 : ℝ) : ℂ)).im) (x, y) =
      (deriv (fun t : ℝ => g (t + y * I)) x).im :=
    limQuotReal_eq_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp h_tend)
  dsimp only [lipDerivX]
  rw [h_re, h_im]
  exact Complex.re_add_im _

private lemma lipDerivY_eq_deriv {g : ℂ → ℂ} {x y : ℝ}
    (hy : DifferentiableAt ℝ (fun s : ℝ => g (x + s * I)) y) :
    lipDerivY g (x, y) = deriv (fun s : ℝ => g (x + s * I)) y := by
  have h_inv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => one_div_ne_zero (by positivity)⟩
  have h_tend : Tendsto (fun n : ℕ =>
      (g ((x : ℂ) + ((y + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) - g ((x : ℂ) + (y : ℂ) * I)) *
        (((n : ℝ) + 1 : ℝ) : ℂ))
      atTop (𝓝 (deriv (fun s : ℝ => g (x + s * I)) y)) := by
    refine (hy.hasDerivAt.tendsto_slope_zero.comp h_inv).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [one_div, inv_inv, Complex.real_smul, mul_comm]
  have h_re : limQuotReal (fun (n : ℕ) q => ((g ((q.1 : ℂ) + ((q.2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) -
      g ((q.1 : ℂ) + (q.2 : ℂ) * I)) * (((n : ℝ) + 1 : ℝ) : ℂ)).re) (x, y) =
      (deriv (fun s : ℝ => g (x + s * I)) y).re :=
    limQuotReal_eq_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp h_tend)
  have h_im : limQuotReal (fun (n : ℕ) q => ((g ((q.1 : ℂ) + ((q.2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) -
      g ((q.1 : ℂ) + (q.2 : ℂ) * I)) * (((n : ℝ) + 1 : ℝ) : ℂ)).im) (x, y) =
      (deriv (fun s : ℝ => g (x + s * I)) y).im :=
    limQuotReal_eq_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp h_tend)
  dsimp only [lipDerivY]
  rw [h_re, h_im]
  exact Complex.re_add_im _

private lemma lipschitz_rectBoundaryIntegral_eq {g : ℂ → ℂ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    rectBoundaryIntegral g a b c d =
      ∫ p in Ioc a b ×ˢ Ioc c d, (I * lipDerivX g p - lipDerivY g p) := by
  have hQ_lt_top : volume (Ioc a b ×ˢ Ioc c d) < ⊤ :=
    (MeasureTheory.measure_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hX_int : IntegrableOn (fun p => I * lipDerivX g p) (Ioc a b ×ˢ Ioc c d) volume := by
    refine IntegrableOn.of_bound hQ_lt_top
      ((measurable_const.mul (measurable_lipDerivX hg.continuous)).aestronglyMeasurable.restrict)
      (2 * (K : ℝ)) (ae_of_all _ fun p => ?_)
    rw [norm_mul, Complex.norm_I, one_mul]
    exact norm_lipDerivX_le hg p
  have hY_int : IntegrableOn (lipDerivY g) (Ioc a b ×ˢ Ioc c d) volume := by
    refine IntegrableOn.of_bound hQ_lt_top
      ((measurable_lipDerivY hg.continuous).aestronglyMeasurable.restrict)
      (2 * (K : ℝ)) (ae_of_all _ fun p => norm_lipDerivY_le hg p)
  have h_prod_X : ∫ p in Ioc a b ×ˢ Ioc c d, I * lipDerivX g p =
      ∫ y in Ioc c d, ∫ x in Ioc a b, I * lipDerivX g (x, y) := by
    change ∫ p in Ioc a b ×ˢ Ioc c d, I * lipDerivX g p ∂(volume.prod volume) = _
    rw [MeasureTheory.setIntegral_prod _ hX_int]
    refine MeasureTheory.integral_integral_swap ?_
    change Integrable (fun p : ℝ × ℝ => I * lipDerivX g p)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))
    rw [MeasureTheory.Measure.prod_restrict]
    exact hX_int.integrable
  have h_prod_Y : ∫ p in Ioc a b ×ˢ Ioc c d, lipDerivY g p =
      ∫ x in Ioc a b, ∫ y in Ioc c d, lipDerivY g (x, y) := by
    change ∫ p in Ioc a b ×ˢ Ioc c d, lipDerivY g p ∂(volume.prod volume) = _
    exact MeasureTheory.setIntegral_prod _ hY_int
  have h_lhs_Y : I • (∫ y in c..d, g (b + y * I)) - I • (∫ y in c..d, g (a + y * I)) =
      ∫ p in Ioc a b ×ˢ Ioc c d, I * lipDerivX g p := by
    rw [h_prod_X]
    have hi1 : IntervalIntegrable (fun y => g (b + y * I)) volume c d :=
      (hg.continuous.comp (by fun_prop)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y => g (a + y * I)) volume c d :=
      (hg.continuous.comp (by fun_prop)).intervalIntegrable _ _
    rw [← smul_sub, ← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_smul,
      intervalIntegral.integral_of_le hcd]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    have hy_lip : LipschitzWith K (fun t : ℝ => g (t + y * I)) := by
      have h1 : LipschitzWith (1 : ℝ≥0) (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) :=
        LipschitzWith.of_dist_le_mul fun t₁ t₂ => by
          rw [NNReal.coe_one, one_mul, Complex.dist_eq, Real.dist_eq]
          have h_sub : (t₁ : ℂ) + y * I - ((t₂ : ℂ) + y * I) = ((t₁ - t₂ : ℝ) : ℂ) := by push_cast; ring
          rw [h_sub, Complex.norm_real, Real.norm_eq_abs]
      simpa only [mul_one, Function.comp_def] using hg.comp h1
    have h_ftc := lipschitz_intervalIntegral_deriv_eq_sub hy_lip a b
    rw [intervalIntegral.integral_of_le hab] at h_ftc
    rw [← h_ftc, smul_eq_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hy_lip.ae_differentiableAt_real] with x hx _
    exact (congrArg (I * ·) (lipDerivX_eq_deriv hx)).symm
  have h_lhs_X : (∫ x in a..b, g (x + c * I)) - (∫ x in a..b, g (x + d * I)) =
      - ∫ p in Ioc a b ×ˢ Ioc c d, lipDerivY g p := by
    rw [h_prod_Y, ← MeasureTheory.integral_neg]
    have hi1 : IntervalIntegrable (fun x => g (x + c * I)) volume a b :=
      (hg.continuous.comp (by fun_prop)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => g (x + d * I)) volume a b :=
      (hg.continuous.comp (by fun_prop)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_of_le hab]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    have hx_lip : LipschitzWith K (fun s : ℝ => g (x + s * I)) := by
      have h1 : LipschitzWith (1 : ℝ≥0) (fun s : ℝ => (x : ℂ) + (s : ℂ) * I) :=
        LipschitzWith.of_dist_le_mul fun s₁ s₂ => by
          rw [NNReal.coe_one, one_mul, Complex.dist_eq, Real.dist_eq]
          have h_sub : (x : ℂ) + s₁ * I - ((x : ℂ) + s₂ * I) = ((s₁ - s₂ : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [h_sub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      simpa only [mul_one, Function.comp_def] using hg.comp h1
    have h_ftc := lipschitz_intervalIntegral_deriv_eq_sub hx_lip c d
    rw [intervalIntegral.integral_of_le hcd] at h_ftc
    rw [← neg_sub (g (x + d * I)) (g (x + c * I)), ← h_ftc]
    congr 1
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hx_lip.ae_differentiableAt_real] with y hy _
    exact (lipDerivY_eq_deriv hy).symm
  dsimp only [rectBoundaryIntegral]
  have h_rearr : (∫ x in a..b, g (x + c * I)) - (∫ x in a..b, g (x + d * I)) +
      I • (∫ y in c..d, g (b + y * I)) - I • (∫ y in c..d, g (a + y * I)) =
      ((∫ x in a..b, g (x + c * I)) - (∫ x in a..b, g (x + d * I))) +
      (I • (∫ y in c..d, g (b + y * I)) - I • (∫ y in c..d, g (a + y * I))) := by ring
  rw [h_rearr, h_lhs_X, h_lhs_Y, MeasureTheory.integral_sub hX_int hY_int]
  ring

private lemma lipschitz_rectBoundaryIntegral_le_area {g f fx fy : ℂ → ℂ} {K : ℝ≥0}
    (hg : LipschitzWith K g) {E U : Set ℂ} (hE_closed : IsClosed E) (hU : IsOpen U)
    (hEU : E ⊆ U) (hf_cont : ContinuousOn f U) (hfg : EqOn f g E)
    (hfx : ∀ z ∈ U, HasDerivAt (fun x : ℝ => f (x + z.im * I)) (fx z) z.re)
    (hfy : ∀ z ∈ U, HasDerivAt (fun y : ℝ => f (z.re + y * I)) (fy z) z.im)
    (hCR : ∀ z ∈ E, fy z = I * fx z)
    (hfx_bd : ∀ z ∈ E, ‖fx z‖ ≤ K) (hfy_bd : ∀ z ∈ E, ‖fy z‖ ≤ K)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ‖rectBoundaryIntegral g a b c d‖ ≤
      4 * (K : ℝ) * (volume ((Ioc a b ×ˢ Ioc c d) \
        {p : ℝ × ℝ | (p.1 : ℂ) + p.2 * I ∈ E})).toReal := by
  rw [lipschitz_rectBoundaryIntegral_eq hg hab hcd]
  let E' : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.1 : ℂ) + p.2 * I ∈ E}
  have hE'_closed : IsClosed E' := hE_closed.preimage (by fun_prop)
  have hE'_meas : MeasurableSet E' := hE'_closed.measurableSet
  let Q : Set (ℝ × ℝ) := Ioc a b ×ˢ Ioc c d
  have hQ_meas : MeasurableSet Q := measurableSet_Ioc.prod measurableSet_Ioc
  have hQ_lt_top : volume Q < ⊤ :=
    (MeasureTheory.measure_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have h_int_Q : IntegrableOn (fun p => I * lipDerivX g p - lipDerivY g p) Q volume := by
    refine IntegrableOn.of_bound hQ_lt_top
      (((measurable_const.mul (measurable_lipDerivX hg.continuous)).sub
        (measurable_lipDerivY hg.continuous)).aestronglyMeasurable.restrict)
      (4 * (K : ℝ)) (ae_of_all _ fun p => ?_)
    calc ‖I * lipDerivX g p - lipDerivY g p‖
        ≤ ‖I * lipDerivX g p‖ + ‖lipDerivY g p‖ := norm_sub_le _ _
      _ = ‖lipDerivX g p‖ + ‖lipDerivY g p‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ 2 * (K : ℝ) + 2 * (K : ℝ) := add_le_add (norm_lipDerivX_le hg p) (norm_lipDerivY_le hg p)
      _ = 4 * (K : ℝ) := by ring
  have h_split : (∫ p in Q, (I * lipDerivX g p - lipDerivY g p)) =
      (∫ p in Q ∩ E', (I * lipDerivX g p - lipDerivY g p)) +
      (∫ p in Q \ E', (I * lipDerivX g p - lipDerivY g p)) := by
    rw [← MeasureTheory.setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hQ_meas.diff hE'_meas) (h_int_Q.mono_set inter_subset_left) (h_int_Q.mono_set sdiff_subset),
      inter_union_sdiff]
  let fU : ℂ → ℂ := U.indicator f
  have hfU_meas : Measurable fU := by
    classical
    rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := ℂ)]
    refine MeasurableSpace.comap_le_iff_le_map.mpr (MeasurableSpace.generateFrom_le fun s hs => ?_)
    have h_pre : fU ⁻¹' s = if (0 : ℂ) ∈ s then (U ∩ f ⁻¹' s) ∪ Uᶜ else U ∩ f ⁻¹' s := by
      ext z
      by_cases hz : z ∈ U <;> by_cases h0 : (0 : ℂ) ∈ s <;> simp [fU, hz, h0]
    change MeasurableSet (fU ⁻¹' s)
    rw [h_pre]
    have h_open : IsOpen (U ∩ f ⁻¹' s) := ContinuousOn.isOpen_inter_preimage hf_cont hU hs
    split_ifs
    · exact h_open.measurableSet.union hU.measurableSet.compl
    · exact h_open.measurableSet
  let SX : ℕ → Set (ℝ × ℝ) := fun n => {p : ℝ × ℝ | (p.1 : ℂ) + p.2 * I ∈ U ∧
    ((p.1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + p.2 * I ∈ U}
  let SY : ℕ → Set (ℝ × ℝ) := fun n => {p : ℝ × ℝ | (p.1 : ℂ) + p.2 * I ∈ U ∧
    (p.1 : ℂ) + ((p.2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I ∈ U}
  let qX : ℕ → ℝ × ℝ → ℂ := fun n =>
    (SX n).indicator fun p =>
      (fU (((p.1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + p.2 * I) - fU ((p.1 : ℂ) + p.2 * I)) *
        ((n : ℝ) + 1)
  let qY : ℕ → ℝ × ℝ → ℂ := fun n =>
    (SY n).indicator fun p =>
      (fU ((p.1 : ℂ) + ((p.2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) - fU ((p.1 : ℂ) + p.2 * I)) *
        ((n : ℝ) + 1)
  have hSX_meas : ∀ n, MeasurableSet (SX n) := fun n =>
    ((hU.preimage (by fun_prop)).inter (hU.preimage (by fun_prop))).measurableSet
  have hSY_meas : ∀ n, MeasurableSet (SY n) := fun n =>
    ((hU.preimage (by fun_prop)).inter (hU.preimage (by fun_prop))).measurableSet
  have hqX_meas : ∀ n, Measurable (qX n) := fun n =>
    Measurable.indicator (((hfU_meas.comp (by fun_prop)).sub (hfU_meas.comp (by fun_prop))).mul
      measurable_const) (hSX_meas n)
  have hqY_meas : ∀ n, Measurable (qY n) := fun n =>
    Measurable.indicator (((hfU_meas.comp (by fun_prop)).sub (hfU_meas.comp (by fun_prop))).mul
      measurable_const) (hSY_meas n)
  let FX : ℝ × ℝ → ℂ := fun p =>
    (limQuotReal (fun n q => (qX n q).re) p : ℂ) +
      (limQuotReal (fun n q => (qX n q).im) p : ℂ) * I
  let FY : ℝ × ℝ → ℂ := fun p =>
    (limQuotReal (fun n q => (qY n q).re) p : ℂ) +
      (limQuotReal (fun n q => (qY n q).im) p : ℂ) * I
  have hFX_meas : Measurable FX :=
    (Complex.measurable_ofReal.comp (measurable_limQuotReal fun n =>
      Complex.continuous_re.measurable.comp (hqX_meas n))).add
      ((Complex.measurable_ofReal.comp (measurable_limQuotReal fun n =>
        Complex.continuous_im.measurable.comp (hqX_meas n))).mul measurable_const)
  have hFY_meas : Measurable FY :=
    (Complex.measurable_ofReal.comp (measurable_limQuotReal fun n =>
      Complex.continuous_re.measurable.comp (hqY_meas n))).add
      ((Complex.measurable_ofReal.comp (measurable_limQuotReal fun n =>
        Complex.continuous_im.measurable.comp (hqY_meas n))).mul measurable_const)
  have hFX_eq : ∀ p ∈ E', FX p = fx ((p.1 : ℂ) + p.2 * I) := by
    intro p hpE
    have hpU : (p.1 : ℂ) + p.2 * I ∈ U := hEU hpE
    have h_inv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => one_div_ne_zero (by positivity)⟩
    have h_has := hfx ((p.1 : ℂ) + p.2 * I) hpU
    have h_slope : Tendsto (fun n : ℕ =>
        (f (((p.1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + p.2 * I) - f ((p.1 : ℂ) + p.2 * I)) *
          ((n : ℝ) + 1)) atTop (𝓝 (fx ((p.1 : ℂ) + p.2 * I))) := by
      refine (h_has.tendsto_slope_zero.comp h_inv).congr fun n => ?_
      simp only [Function.comp_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, zero_add]
      rw [one_div, inv_inv, Complex.real_smul, mul_comm]
      push_cast
      rfl
    have h_ev : ∀ᶠ n : ℕ in atTop, p ∈ SX n := by
      have h_nhds : {t : ℝ | ((p.1 + t : ℝ) : ℂ) + p.2 * I ∈ U} ∈ 𝓝 (0 : ℝ) :=
        (hU.preimage (by fun_prop)).mem_nhds (by simpa using hpU)
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat h_nhds] with n hn
      exact ⟨hpU, hn⟩
    have h_qX_tend : Tendsto (fun n => qX n p) atTop (𝓝 (fx ((p.1 : ℂ) + p.2 * I))) := by
      refine h_slope.congr' ?_
      filter_upwards [h_ev] with n hn
      dsimp only [qX]
      rw [indicator_of_mem hn]
      dsimp only [fU]
      rw [indicator_of_mem hn.1, indicator_of_mem hn.2]
    have h_re : limQuotReal (fun n q => (qX n q).re) p = (fx ((p.1 : ℂ) + p.2 * I)).re :=
      limQuotReal_eq_of_tendsto (u := fun n q => (qX n q).re)
        (Complex.continuous_re.continuousAt.tendsto.comp h_qX_tend)
    have h_im : limQuotReal (fun n q => (qX n q).im) p = (fx ((p.1 : ℂ) + p.2 * I)).im :=
      limQuotReal_eq_of_tendsto (u := fun n q => (qX n q).im)
        (Complex.continuous_im.continuousAt.tendsto.comp h_qX_tend)
    dsimp only [FX]
    rw [h_re, h_im]
    exact Complex.re_add_im _
  have hFY_eq : ∀ p ∈ E', FY p = fy ((p.1 : ℂ) + p.2 * I) := by
    intro p hpE
    have hpU : (p.1 : ℂ) + p.2 * I ∈ U := hEU hpE
    have h_inv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => one_div_ne_zero (by positivity)⟩
    have h_has := hfy ((p.1 : ℂ) + p.2 * I) hpU
    have h_slope : Tendsto (fun n : ℕ =>
        (f ((p.1 : ℂ) + ((p.2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) - f ((p.1 : ℂ) + p.2 * I)) *
          ((n : ℝ) + 1)) atTop (𝓝 (fy ((p.1 : ℂ) + p.2 * I))) := by
      refine (h_has.tendsto_slope_zero.comp h_inv).congr fun n => ?_
      simp only [Function.comp_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, zero_add]
      rw [one_div, inv_inv, Complex.real_smul, mul_comm]
      push_cast
      rfl
    have h_ev : ∀ᶠ n : ℕ in atTop, p ∈ SY n := by
      have h_nhds : {s : ℝ | (p.1 : ℂ) + ((p.2 + s : ℝ) : ℂ) * I ∈ U} ∈ 𝓝 (0 : ℝ) :=
        (hU.preimage (by fun_prop)).mem_nhds (by simpa using hpU)
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat h_nhds] with n hn
      exact ⟨hpU, hn⟩
    have h_qY_tend : Tendsto (fun n => qY n p) atTop (𝓝 (fy ((p.1 : ℂ) + p.2 * I))) := by
      refine h_slope.congr' ?_
      filter_upwards [h_ev] with n hn
      dsimp only [qY]
      rw [indicator_of_mem hn]
      dsimp only [fU]
      rw [indicator_of_mem hn.1, indicator_of_mem hn.2]
    have h_re : limQuotReal (fun n q => (qY n q).re) p = (fy ((p.1 : ℂ) + p.2 * I)).re :=
      limQuotReal_eq_of_tendsto (u := fun n q => (qY n q).re)
        (Complex.continuous_re.continuousAt.tendsto.comp h_qY_tend)
    have h_im : limQuotReal (fun n q => (qY n q).im) p = (fy ((p.1 : ℂ) + p.2 * I)).im :=
      limQuotReal_eq_of_tendsto (u := fun n q => (qY n q).im)
        (Complex.continuous_im.continuousAt.tendsto.comp h_qY_tend)
    dsimp only [FY]
    rw [h_re, h_im]
    exact Complex.re_add_im _
  have hFX_int : IntegrableOn (fun p => I * FX p) (Q ∩ E') volume := by
    refine IntegrableOn.of_bound ((MeasureTheory.measure_mono inter_subset_left).trans_lt hQ_lt_top)
      ((measurable_const.mul hFX_meas).aestronglyMeasurable.restrict) (K : ℝ) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem (hQ_meas.inter hE'_meas)] with p ⟨_, hpE⟩
    rw [norm_mul, Complex.norm_I, one_mul, hFX_eq p hpE]
    exact hfx_bd _ hpE
  have hFY_int : IntegrableOn FY (Q ∩ E') volume := by
    refine IntegrableOn.of_bound ((MeasureTheory.measure_mono inter_subset_left).trans_lt hQ_lt_top)
      (hFY_meas.aestronglyMeasurable.restrict) (K : ℝ) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem (hQ_meas.inter hE'_meas)] with p ⟨_, hpE⟩
    rw [hFY_eq p hpE]
    exact hfy_bd _ hpE
  have hGX_int_QE : IntegrableOn (fun p => I * lipDerivX g p) (Q ∩ E') volume := by
    refine IntegrableOn.of_bound ((MeasureTheory.measure_mono inter_subset_left).trans_lt hQ_lt_top)
      ((measurable_const.mul (measurable_lipDerivX hg.continuous)).aestronglyMeasurable.restrict)
      (2 * (K : ℝ)) (ae_of_all _ fun p => ?_)
    rw [norm_mul, Complex.norm_I, one_mul]
    exact norm_lipDerivX_le hg p
  have hGY_int_QE : IntegrableOn (lipDerivY g) (Q ∩ E') volume := by
    refine IntegrableOn.of_bound ((MeasureTheory.measure_mono inter_subset_left).trans_lt hQ_lt_top)
      ((measurable_lipDerivY hg.continuous).aestronglyMeasurable.restrict)
      (2 * (K : ℝ)) (ae_of_all _ fun p => norm_lipDerivY_le hg p)
  have h_eq_X : ∫ p in Q ∩ E', I * lipDerivX g p = ∫ p in Q ∩ E', I * FX p := by
    have h_ind1 : (∫ p in Q ∩ E', I * lipDerivX g p) =
        ∫ p in Q, E'.indicator (fun p => I * lipDerivX g p) p := by
      rw [← MeasureTheory.setIntegral_indicator hE'_meas]
    have h_ind2 : (∫ p in Q ∩ E', I * FX p) =
        ∫ p in Q, E'.indicator (fun p => I * FX p) p := by
      rw [← MeasureTheory.setIntegral_indicator hE'_meas]
    rw [h_ind1, h_ind2]
    have hi1 : IntegrableOn (E'.indicator fun p => I * lipDerivX g p) Q volume :=
      (MeasureTheory.integrableOn_indicator_iff hE'_meas.nullMeasurableSet).mpr
        (by rwa [inter_comm])
    have hi2 : IntegrableOn (E'.indicator fun p => I * FX p) Q volume :=
      (MeasureTheory.integrableOn_indicator_iff hE'_meas.nullMeasurableSet).mpr
        (by rwa [inter_comm])
    change ∫ p in Q, E'.indicator (fun p => I * lipDerivX g p) p ∂(volume.prod volume) =
      ∫ p in Q, E'.indicator (fun p => I * FX p) p ∂(volume.prod volume)
    rw [MeasureTheory.setIntegral_prod _ hi1, MeasureTheory.setIntegral_prod _ hi2]
    have h_swap1 : (∫ x in Ioc a b, ∫ y in Ioc c d, E'.indicator (fun p => I * lipDerivX g p) (x, y)) =
        ∫ y in Ioc c d, ∫ x in Ioc a b, E'.indicator (fun p => I * lipDerivX g p) (x, y) := by
      refine MeasureTheory.integral_integral_swap ?_
      change Integrable (E'.indicator fun p => I * lipDerivX g p)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))
      rw [MeasureTheory.Measure.prod_restrict]
      exact hi1.integrable
    have h_swap2 : (∫ x in Ioc a b, ∫ y in Ioc c d, E'.indicator (fun p => I * FX p) (x, y)) =
        ∫ y in Ioc c d, ∫ x in Ioc a b, E'.indicator (fun p => I * FX p) (x, y) := by
      refine MeasureTheory.integral_integral_swap ?_
      change Integrable (E'.indicator fun p => I * FX p)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))
      rw [MeasureTheory.Measure.prod_restrict]
      exact hi2.integrable
    rw [h_swap1, h_swap2]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    let S : Set ℝ := {x : ℝ | (x, y) ∈ E'}
    have hS_iso : {x ∈ S | ∃ r > 0, S ∩ Ioo (x - r) (x + r) ⊆ {x}}.Countable :=
      countable_isolated_points_real S
    have hy_lip : LipschitzWith K (fun t : ℝ => g (t + y * I)) := by
      have h1 : LipschitzWith (1 : ℝ≥0) (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) :=
        LipschitzWith.of_dist_le_mul fun t₁ t₂ => by
          rw [NNReal.coe_one, one_mul, Complex.dist_eq, Real.dist_eq]
          have h_sub : (t₁ : ℂ) + y * I - ((t₂ : ℂ) + y * I) = ((t₁ - t₂ : ℝ) : ℂ) := by push_cast; ring
          rw [h_sub, Complex.norm_real, Real.norm_eq_abs]
      simpa only [mul_one, Function.comp_def] using hg.comp h1
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hy_lip.ae_differentiableAt_real, hS_iso.ae_notMem volume] with x hx_diff hx_niso _
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem (s := E') (a := (x, y)) hxS,
        Set.indicator_of_mem (s := E') (a := (x, y)) hxS,
        hFX_eq (x, y) hxS, lipDerivX_eq_deriv hx_diff]
      congr 1
      have hx_noniso : ∀ r > 0, ∃ t ∈ S, t ≠ x ∧ t ∈ Ioo (x - r) (x + r) := by
        intro r hr
        by_contra h_none
        push Not at h_none
        exact hx_niso ⟨hxS, r, hr, fun t ⟨htS, ht_int⟩ => by
          by_contra h_ne
          exact h_none t htS h_ne ht_int⟩
      choose seq hseq using fun n : ℕ => hx_noniso (1 / ((n : ℝ) + 1)) (by positivity)
      have h_seq_tend : Tendsto seq atTop (𝓝[≠] x) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hseq n).2.1⟩
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Real.norm_eq_abs]
        exact (abs_sub_lt_iff.mpr ⟨by linarith [(hseq n).2.2.2], by linarith [(hseq n).2.2.1]⟩).le
      have h_g_tend : Tendsto (fun n => (seq n - x)⁻¹ • (g ((seq n : ℂ) + y * I) - g ((x : ℂ) + y * I)))
          atTop (𝓝 (deriv (fun t : ℝ => g (t + y * I)) x)) :=
        hx_diff.hasDerivAt.tendsto_slope.comp h_seq_tend
      have h_f_tend : Tendsto (fun n => (seq n - x)⁻¹ • (f ((seq n : ℂ) + y * I) - f ((x : ℂ) + y * I)))
          atTop (𝓝 (fx ((x : ℂ) + y * I))) := by
        have h_has := hfx ((x : ℂ) + y * I) (hEU hxS)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, zero_add] at h_has
        exact h_has.tendsto_slope.comp h_seq_tend
      refine tendsto_nhds_unique h_g_tend (h_f_tend.congr fun n => ?_)
      rw [hfg (hseq n).1, hfg hxS]
    · rw [Set.indicator_of_notMem (s := E') (a := (x, y)) hxS,
        Set.indicator_of_notMem (s := E') (a := (x, y)) hxS]
  have h_eq_Y : ∫ p in Q ∩ E', lipDerivY g p = ∫ p in Q ∩ E', FY p := by
    have h_ind1 : (∫ p in Q ∩ E', lipDerivY g p) =
        ∫ p in Q, E'.indicator (lipDerivY g) p := by
      rw [← MeasureTheory.setIntegral_indicator hE'_meas]
    have h_ind2 : (∫ p in Q ∩ E', FY p) =
        ∫ p in Q, E'.indicator FY p := by
      rw [← MeasureTheory.setIntegral_indicator hE'_meas]
    rw [h_ind1, h_ind2]
    have hi1 : IntegrableOn (E'.indicator (lipDerivY g)) Q volume :=
      (MeasureTheory.integrableOn_indicator_iff hE'_meas.nullMeasurableSet).mpr
        (by rwa [inter_comm])
    have hi2 : IntegrableOn (E'.indicator FY) Q volume :=
      (MeasureTheory.integrableOn_indicator_iff hE'_meas.nullMeasurableSet).mpr
        (by rwa [inter_comm])
    change ∫ p in Q, E'.indicator (lipDerivY g) p ∂(volume.prod volume) =
      ∫ p in Q, E'.indicator FY p ∂(volume.prod volume)
    rw [MeasureTheory.setIntegral_prod _ hi1, MeasureTheory.setIntegral_prod _ hi2]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    let S : Set ℝ := {y : ℝ | (x, y) ∈ E'}
    have hS_iso : {y ∈ S | ∃ r > 0, S ∩ Ioo (y - r) (y + r) ⊆ {y}}.Countable :=
      countable_isolated_points_real S
    have hx_lip : LipschitzWith K (fun s : ℝ => g (x + s * I)) := by
      have h1 : LipschitzWith (1 : ℝ≥0) (fun s : ℝ => (x : ℂ) + (s : ℂ) * I) :=
        LipschitzWith.of_dist_le_mul fun s₁ s₂ => by
          rw [NNReal.coe_one, one_mul, Complex.dist_eq, Real.dist_eq]
          have h_sub : (x : ℂ) + s₁ * I - ((x : ℂ) + s₂ * I) = ((s₁ - s₂ : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [h_sub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      simpa only [mul_one, Function.comp_def] using hg.comp h1
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hx_lip.ae_differentiableAt_real, hS_iso.ae_notMem volume] with y hy_diff hy_niso _
    by_cases hyS : y ∈ S
    · rw [Set.indicator_of_mem (s := E') (a := (x, y)) hyS,
        Set.indicator_of_mem (s := E') (a := (x, y)) hyS,
        hFY_eq (x, y) hyS, lipDerivY_eq_deriv hy_diff]
      have hy_noniso : ∀ r > 0, ∃ s ∈ S, s ≠ y ∧ s ∈ Ioo (y - r) (y + r) := by
        intro r hr
        by_contra h_none
        push Not at h_none
        exact hy_niso ⟨hyS, r, hr, fun s ⟨hsS, hs_int⟩ => by
          by_contra h_ne
          exact h_none s hsS h_ne hs_int⟩
      choose seq hseq using fun n : ℕ => hy_noniso (1 / ((n : ℝ) + 1)) (by positivity)
      have h_seq_tend : Tendsto seq atTop (𝓝[≠] y) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hseq n).2.1⟩
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Real.norm_eq_abs]
        exact (abs_sub_lt_iff.mpr ⟨by linarith [(hseq n).2.2.2], by linarith [(hseq n).2.2.1]⟩).le
      have h_g_tend : Tendsto (fun n => (seq n - y)⁻¹ • (g ((x : ℂ) + seq n * I) - g ((x : ℂ) + y * I)))
          atTop (𝓝 (deriv (fun s : ℝ => g (x + s * I)) y)) :=
        hy_diff.hasDerivAt.tendsto_slope.comp h_seq_tend
      have h_f_tend : Tendsto (fun n => (seq n - y)⁻¹ • (f ((x : ℂ) + seq n * I) - f ((x : ℂ) + y * I)))
          atTop (𝓝 (fy ((x : ℂ) + y * I))) := by
        have h_has := hfy ((x : ℂ) + y * I) (hEU hyS)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, zero_add] at h_has
        exact h_has.tendsto_slope.comp h_seq_tend
      refine tendsto_nhds_unique h_g_tend (h_f_tend.congr fun n => ?_)
      rw [hfg (hseq n).1, hfg hyS]
    · rw [Set.indicator_of_notMem (s := E') (a := (x, y)) hyS,
        Set.indicator_of_notMem (s := E') (a := (x, y)) hyS]
  have h_zero_QE : ∫ p in Q ∩ E', (I * lipDerivX g p - lipDerivY g p) = 0 := by
    rw [MeasureTheory.integral_sub hGX_int_QE hGY_int_QE, h_eq_X, h_eq_Y,
      ← MeasureTheory.integral_sub hFX_int hFY_int]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun p ⟨_, hpE⟩ => ?_
    rw [hFX_eq p hpE, hFY_eq p hpE, hCR _ hpE, sub_self]
  rw [h_split, h_zero_QE, zero_add]
  refine (MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := 4 * (K : ℝ))
    ((MeasureTheory.measure_mono sdiff_subset).trans_lt hQ_lt_top) ?_).trans ?_
  · intro p _
    calc ‖I * lipDerivX g p - lipDerivY g p‖
        ≤ ‖I * lipDerivX g p‖ + ‖lipDerivY g p‖ := norm_sub_le _ _
      _ = ‖lipDerivX g p‖ + ‖lipDerivY g p‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ 2 * (K : ℝ) + 2 * (K : ℝ) := add_le_add (norm_lipDerivX_le hg p) (norm_lipDerivY_le hg p)
      _ = 4 * (K : ℝ) := by ring
  · dsimp only [MeasureTheory.Measure.real]
    rw [mul_comm]

open Classical in
private lemma rectBoundaryIntegral_cell_bound
    {f g fx fy : ℂ → ℂ} {Ω U E : Set ℂ} {N : ℕ} {K : ℝ≥0} {δ t ai bi cj dj : ℝ}
    (hδ_pos : 0 < δ) (ht_pos : 0 < t) (ht_lt : t < 1 / 4)
    (hai_lt : ai < bi) (hcj_lt : cj < dj)
    (hdx_le : bi - ai ≤ δ) (hdy_le : dj - cj ≤ δ)
    (h_aspect_x : bi - ai ≤ 2 * (dj - cj)) (h_aspect_y : dj - cj ≤ 2 * (bi - ai))
    (hU : IsOpen U) (hf_cont : ContinuousOn f U)
    (hRU_sub : Icc ai bi ×ℂ Icc cj dj ⊆ U)
    (hd_sub : DifferentiableOn ℂ f (Ioo ai bi ×ℂ Ioo cj dj \ Ω))
    (hE_eq : E ∩ (Icc ai bi ×ℂ Icc cj dj) = Ω ∩ (Icc ai bi ×ℂ Icc cj dj))
    (hE_closed : IsClosed E) (hEU : E ⊆ U)
    (hg_lip : LipschitzWith K g) (hfg : EqOn f g E)
    (hfx : ∀ z ∈ U, HasDerivAt (fun x : ℝ => f (x + z.im * I)) (fx z) z.re)
    (hfy : ∀ z ∈ U, HasDerivAt (fun y : ℝ => f (z.re + y * I)) (fy z) z.im)
    (hCR : ∀ z ∈ E, fy z = I * fx z)
    (hfx_K : ∀ z ∈ E, ‖fx z‖ ≤ K) (hfy_K : ∀ z ∈ E, ‖fy z‖ ≤ K)
    (h_approx : ∀ w ∈ (Icc ai bi ×ℂ Icc cj dj) ∩ Ω, ∀ h : ℝ, |h| ≤ δ →
      ‖f (w + h) - f w‖ ≤ ((N : ℝ) + 1) * |h| ∧
      ‖f (w + h * I) - f w‖ ≤ ((N : ℝ) + 1) * |h|) :
    ‖rectBoundaryIntegral f ai bi cj dj‖ ≤
      (if ((Icc ai bi ×ℂ Icc cj dj) ∩ E).Nonempty then
        (14 * ((N : ℝ) + 1) / (t ^ 2)) *
          (volume ((Ioc ai bi ×ˢ Ioc cj dj) \ {p : ℝ × ℝ | (p.1 : ℂ) + p.2 * I ∈ E})).toReal +
          (64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * (bi - ai) * (dj - cj)
      else 0) := by
  classical
  let dx : ℝ := bi - ai
  let dy : ℝ := dj - cj
  let η : ℝ := t ^ 2
  have hdx_pos : 0 < dx := sub_pos.mpr hai_lt
  have hdy_pos : 0 < dy := sub_pos.mpr hcj_lt
  have hη_pos : 0 < η := sq_pos_of_pos ht_pos
  have hab_i : ai ≤ bi := hai_lt.le
  have hcd_j : cj ≤ dj := hcj_lt.le
  let E' : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.1 : ℂ) + p.2 * I ∈ E}
  have hE'_closed : IsClosed E' := hE_closed.preimage (by fun_prop)
  have hE'_meas : MeasurableSet E' := hE'_closed.measurableSet
  have h_grid_sub : ∀ x₁ x₂ y₁ y₂, ai ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ bi → cj ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ dj →
      ‖rectBoundaryIntegral f x₁ x₂ y₁ y₂‖ ≤ 14 * ((N : ℝ) + 1) * (x₂ - x₁) * (y₂ - y₁) := by
    intro x₁ x₂ y₁ y₂ hx₁ hx₁₂ hx₂ hy₁ hy₁₂ hy₂
    have h_sub_rect : Icc x₁ x₂ ×ℂ Icc y₁ y₂ ⊆ Icc ai bi ×ℂ Icc cj dj := fun z hz =>
      ⟨⟨le_trans hx₁ hz.1.1, le_trans hz.1.2 hx₂⟩,
        ⟨le_trans hy₁ hz.2.1, le_trans hz.2.2 hy₂⟩⟩
    have h_cpt_sub : IsCompact ((Icc x₁ x₂ ×ℂ Icc y₁ y₂) ∩ Ω) := by
      have h_eq_inter : (Icc x₁ x₂ ×ℂ Icc y₁ y₂) ∩ Ω = (Icc x₁ x₂ ×ℂ Icc y₁ y₂) ∩ E := by
        ext z
        simp only [mem_inter_iff]
        constructor
        · rintro ⟨hz1, hz2⟩
          have hz_big := h_sub_rect hz1
          have h_mem : z ∈ Ω ∩ (Icc ai bi ×ℂ Icc cj dj) := ⟨hz2, hz_big⟩
          rw [← hE_eq] at h_mem
          exact ⟨hz1, h_mem.1⟩
        · rintro ⟨hz1, hz2⟩
          have hz_big := h_sub_rect hz1
          have h_mem : z ∈ E ∩ (Icc ai bi ×ℂ Icc cj dj) := ⟨hz2, hz_big⟩
          rw [hE_eq] at h_mem
          exact ⟨hz1, h_mem.1⟩
      rw [h_eq_inter]
      exact (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset
        ((isClosed_Icc.reProdIm isClosed_Icc).inter hE_closed) inter_subset_left
    refine rectBoundaryIntegral_bound_of_grid (c₀ := 0) (by positivity) hδ_pos
      hx₁₂ hy₁₂ (hf_cont.mono (h_sub_rect.trans hRU_sub))
      (hd_sub.mono fun z hz => ⟨⟨⟨lt_of_le_of_lt hx₁ hz.1.1.1, lt_of_lt_of_le hz.1.1.2 hx₂⟩,
        ⟨lt_of_le_of_lt hy₁ hz.1.2.1, lt_of_lt_of_le hz.1.2.2 hy₂⟩⟩, hz.2⟩)
      h_cpt_sub
      (fun w hw h hh => by
        have hw_sub : w ∈ (Icc ai bi ×ℂ Icc cj dj) ∩ Ω := ⟨h_sub_rect hw.1, hw.2⟩
        have h_ap := h_approx w hw_sub h hh
        exact ⟨by simpa using h_ap.1, by simpa using h_ap.2⟩)
  by_cases h_cell_ne : ((Icc ai bi ×ℂ Icc cj dj) ∩ E).Nonempty
  · simp only [h_cell_ne, ↓reduceIte]
    let B : Set (ℝ × ℝ) := (Ioc ai bi ×ˢ Ioc cj dj) \ E'
    let A : ℝ := (volume B).toReal
    by_cases hA : η * dx * dy ≤ A
    · have h_bd := h_grid_sub ai bi cj dj le_rfl hab_i le_rfl le_rfl hcd_j le_rfl
      have h_le_A : 14 * ((N : ℝ) + 1) * dx * dy ≤ (14 * ((N : ℝ) + 1) / η) * A := by
        calc 14 * ((N : ℝ) + 1) * dx * dy
            = (14 * ((N : ℝ) + 1) / η) * (η * dx * dy) := by field_simp [hη_pos.ne']
          _ ≤ (14 * ((N : ℝ) + 1) / η) * A :=
              mul_le_mul_of_nonneg_left hA (by positivity)
      have h_nonneg : 0 ≤ (64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * dx * dy := by positivity
      exact (h_bd.trans h_le_A).trans (le_add_of_nonneg_right h_nonneg)
    · push Not at hA
      have hB_meas : MeasurableSet B := (measurableSet_Ioc.prod measurableSet_Ioc).diff hE'_meas
      have hB_fin : volume B ≠ ⊤ := ne_of_lt
        ((MeasureTheory.measure_mono (sdiff_subset.trans (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))).trans_lt
          (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
      have hB_lt : volume B < ENNReal.ofReal (η * dx * dy) := by
        rw [← ENNReal.ofReal_toReal hB_fin]
        exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hA
      have h_tonelli_y : volume B = ∫⁻ y, volume {x | (x, y) ∈ B} := by
        change (volume.prod volume) B = _
        exact MeasureTheory.Measure.prod_apply_symm hB_meas
      have h_tonelli_x : volume B = ∫⁻ x, volume {y | (x, y) ∈ B} := by
        change (volume.prod volume) B = _
        exact MeasureTheory.Measure.prod_apply hB_meas
      have h_slice_y : ∀ y₁ y₂, cj ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ dj → y₂ - y₁ = t * dy →
          ∃ y₀ ∈ Ioc y₁ y₂, volume {x ∈ Ioc ai bi | (x, y₀) ∉ E'} < ENNReal.ofReal (t * dx) := by
        intro y₁ y₂ hy₁ hy₁₂ hy₂ hy_len
        by_contra h_all
        push Not at h_all
        have h_ge : ENNReal.ofReal (η * dx * dy) ≤ volume B := by
          calc ENNReal.ofReal (η * dx * dy)
              = ENNReal.ofReal (t * dx) * ENNReal.ofReal (t * dy) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 1; dsimp only [η]; ring
            _ = ∫⁻ _ in Ioc y₁ y₂, ENNReal.ofReal (t * dx) := by
                  rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc, hy_len, mul_comm]
            _ ≤ ∫⁻ y in Ioc y₁ y₂, volume {x ∈ Ioc ai bi | (x, y) ∉ E'} :=
                  MeasureTheory.setLIntegral_mono' measurableSet_Ioc fun y hy => h_all y hy
            _ ≤ ∫⁻ y in Ioc y₁ y₂, volume {x | (x, y) ∈ B} := by
                  refine MeasureTheory.setLIntegral_mono' measurableSet_Ioc fun y hy => ?_
                  exact MeasureTheory.measure_mono fun x hx =>
                    ⟨⟨hx.1, ⟨lt_of_le_of_lt hy₁ hy.1, le_trans hy.2 hy₂⟩⟩, hx.2⟩
            _ ≤ ∫⁻ y, volume {x | (x, y) ∈ B} := MeasureTheory.setLIntegral_le_lintegral _ _
            _ = volume B := h_tonelli_y.symm
        exact not_lt_of_ge h_ge hB_lt
      have h_slice_x : ∀ x₁ x₂, ai ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ bi → x₂ - x₁ = t * dx →
          ∃ x₀ ∈ Ioc x₁ x₂, volume {y ∈ Ioc cj dj | (x₀, y) ∉ E'} < ENNReal.ofReal (t * dy) := by
        intro x₁ x₂ hx₁ hx₁₂ hx₂ hx_len
        by_contra h_all
        push Not at h_all
        have h_ge : ENNReal.ofReal (η * dx * dy) ≤ volume B := by
          calc ENNReal.ofReal (η * dx * dy)
              = ENNReal.ofReal (t * dy) * ENNReal.ofReal (t * dx) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 1; dsimp only [η]; ring
            _ = ∫⁻ _ in Ioc x₁ x₂, ENNReal.ofReal (t * dy) := by
                  rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc, hx_len, mul_comm]
            _ ≤ ∫⁻ x in Ioc x₁ x₂, volume {y ∈ Ioc cj dj | (x, y) ∉ E'} :=
                  MeasureTheory.setLIntegral_mono' measurableSet_Ioc fun x hx => h_all x hx
            _ ≤ ∫⁻ x in Ioc x₁ x₂, volume {y | (x, y) ∈ B} := by
                  refine MeasureTheory.setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
                  exact MeasureTheory.measure_mono fun y hy =>
                    ⟨⟨⟨lt_of_le_of_lt hx₁ hx.1, le_trans hx.2 hx₂⟩, hy.1⟩, hy.2⟩
            _ ≤ ∫⁻ x, volume {y | (x, y) ∈ B} := MeasureTheory.setLIntegral_le_lintegral _ _
            _ = volume B := h_tonelli_x.symm
        exact not_lt_of_ge h_ge hB_lt
      obtain ⟨c'', hc''_mem, hc''_vol⟩ := h_slice_y cj (cj + t * dy) le_rfl
        (by linarith [mul_pos ht_pos hdy_pos]) (by nlinarith [ht_lt]) (by ring)
      obtain ⟨d'', hd''_mem, hd''_vol⟩ := h_slice_y (dj - t * dy) dj
        (by nlinarith [ht_lt]) (by linarith [mul_pos ht_pos hdy_pos]) le_rfl (by ring)
      obtain ⟨a'', ha''_mem, ha''_vol⟩ := h_slice_x ai (ai + t * dx) le_rfl
        (by linarith [mul_pos ht_pos hdx_pos]) (by nlinarith [ht_lt]) (by ring)
      obtain ⟨b'', hb''_mem, hb''_vol⟩ := h_slice_x (bi - t * dx) bi
        (by nlinarith [ht_lt]) (by linarith [mul_pos ht_pos hdx_pos]) le_rfl (by ring)
      have ha''_ge : ai ≤ a'' := ha''_mem.1.le
      have hb''_le : b'' ≤ bi := hb''_mem.2
      have ha''b'' : a'' ≤ b'' := by nlinarith [ha''_mem.2, hb''_mem.1, ht_lt]
      have hc''_ge : cj ≤ c'' := hc''_mem.1.le
      have hd''_le : d'' ≤ dj := hd''_mem.2
      have hc''d'' : c'' ≤ d'' := by nlinarith [hc''_mem.2, hd''_mem.1, ht_lt]
      have h_near_y : ∀ y₀ ∈ Icc cj dj,
          volume {x ∈ Ioc ai bi | (x, y₀) ∉ E'} < ENNReal.ofReal (t * dx) →
          ∀ x ∈ Icc ai bi, ‖f (x + y₀ * I) - g (x + y₀ * I)‖ ≤ ((N : ℝ) + 1 + (K : ℝ)) * (t * dx) := by
        intro y₀ hy₀ h_vol x hx
        have h_ex_x' : ∃ x' ∈ Icc ai bi, (x', y₀) ∈ E' ∧ |x - x'| ≤ t * dx := by
          by_cases hx_hi : x + t * dx ≤ bi
          · have h_sub_I : Ioc x (x + t * dx) ⊆ Ioc ai bi := Ioc_subset_Ioc hx.1 hx_hi
            have h_ne : (Ioc x (x + t * dx) ∩ {x' | (x', y₀) ∈ E'}).Nonempty := by
              by_contra h_emp
              rw [Set.not_nonempty_iff_eq_empty] at h_emp
              have h_sub_compl : Ioc x (x + t * dx) ⊆ {x' ∈ Ioc ai bi | (x', y₀) ∉ E'} := by
                intro x' hx'
                refine ⟨h_sub_I hx', fun hE' => ?_⟩
                have : x' ∈ Ioc x (x + t * dx) ∩ {x' | (x', y₀) ∈ E'} := ⟨hx', hE'⟩
                rw [h_emp] at this
                exact this
              have h_le := MeasureTheory.measure_mono (μ := volume) h_sub_compl
              rw [Real.volume_Ioc, add_sub_cancel_left] at h_le
              exact not_lt_of_ge h_le h_vol
            obtain ⟨x', hx'_I, hx'E⟩ := h_ne
            exact ⟨x', ⟨le_trans hx.1 hx'_I.1.le, le_trans hx'_I.2 hx_hi⟩, hx'E,
              abs_sub_le_iff.mpr ⟨by linarith [hx'_I.1, hx'_I.2], by linarith [hx'_I.1, hx'_I.2]⟩⟩
          · push Not at hx_hi
            have hx_lo : ai ≤ x - t * dx := by nlinarith [hx.1, hx.2, ht_lt]
            have h_sub_I : Ioc (x - t * dx) x ⊆ Ioc ai bi := Ioc_subset_Ioc hx_lo hx.2
            have h_ne : (Ioc (x - t * dx) x ∩ {x' | (x', y₀) ∈ E'}).Nonempty := by
              by_contra h_emp
              rw [Set.not_nonempty_iff_eq_empty] at h_emp
              have h_sub_compl : Ioc (x - t * dx) x ⊆ {x' ∈ Ioc ai bi | (x', y₀) ∉ E'} := by
                intro x' hx'
                refine ⟨h_sub_I hx', fun hE' => ?_⟩
                have : x' ∈ Ioc (x - t * dx) x ∩ {x' | (x', y₀) ∈ E'} := ⟨hx', hE'⟩
                rw [h_emp] at this
                exact this
              have h_le := MeasureTheory.measure_mono (μ := volume) h_sub_compl
              rw [Real.volume_Ioc, sub_sub_cancel] at h_le
              exact not_lt_of_ge h_le h_vol
            obtain ⟨x', hx'_I, hx'E⟩ := h_ne
            exact ⟨x', ⟨le_trans hx_lo hx'_I.1.le, le_trans hx'_I.2 hx.2⟩, hx'E,
              abs_sub_le_iff.mpr ⟨by linarith [hx'_I.1, hx'_I.2], by linarith [hx'_I.1, hx'_I.2]⟩⟩
        obtain ⟨x', hx'_Icc, hx'E, hx_dist⟩ := h_ex_x'
        have hx'_mem : (x' : ℂ) + y₀ * I ∈ (Icc ai bi ×ℂ Icc cj dj) ∩ Ω := by
          have h_mem : (x' : ℂ) + y₀ * I ∈ E ∩ (Icc ai bi ×ℂ Icc cj dj) :=
            ⟨hx'E, ⟨by simpa using hx'_Icc, by simpa using hy₀⟩⟩
          rw [hE_eq] at h_mem
          exact ⟨h_mem.2, h_mem.1⟩
        have h_f_diff : ‖f ((x : ℂ) + y₀ * I) - f ((x' : ℂ) + y₀ * I)‖ ≤ ((N : ℝ) + 1) * (t * dx) := by
          have h_eq_add : ((x' : ℂ) + y₀ * I) + (x - x' : ℝ) = (x : ℂ) + y₀ * I := by push_cast; ring
          have h_le_δ : |x - x'| ≤ δ := hx_dist.trans (by nlinarith [hdx_le, ht_lt])
          have h_ap := (h_approx ((x' : ℂ) + y₀ * I) hx'_mem (x - x') h_le_δ).1
          rw [h_eq_add] at h_ap
          exact h_ap.trans (mul_le_mul_of_nonneg_left hx_dist (by positivity))
        have h_g_diff : ‖g ((x' : ℂ) + y₀ * I) - g ((x : ℂ) + y₀ * I)‖ ≤ (K : ℝ) * (t * dx) := by
          have h_lip := hg_lip.dist_le_mul ((x' : ℂ) + y₀ * I) ((x : ℂ) + y₀ * I)
          have h_sub : ((x' : ℂ) + y₀ * I) - ((x : ℂ) + y₀ * I) = ((x' - x : ℝ) : ℂ) := by push_cast; ring
          rw [Complex.dist_eq, Complex.dist_eq, h_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_sub_comm] at h_lip
          exact h_lip.trans (mul_le_mul_of_nonneg_left hx_dist K.2)
        calc ‖f ((x : ℂ) + y₀ * I) - g ((x : ℂ) + y₀ * I)‖
            = ‖(f ((x : ℂ) + y₀ * I) - f ((x' : ℂ) + y₀ * I)) +
                (g ((x' : ℂ) + y₀ * I) - g ((x : ℂ) + y₀ * I))‖ := by rw [← hfg hx'E]; ring_nf
          _ ≤ ‖f ((x : ℂ) + y₀ * I) - f ((x' : ℂ) + y₀ * I)‖ +
                ‖g ((x' : ℂ) + y₀ * I) - g ((x : ℂ) + y₀ * I)‖ := norm_add_le _ _
          _ ≤ ((N : ℝ) + 1) * (t * dx) + (K : ℝ) * (t * dx) := add_le_add h_f_diff h_g_diff
          _ = ((N : ℝ) + 1 + (K : ℝ)) * (t * dx) := by ring
      have h_near_x : ∀ x₀ ∈ Icc ai bi,
          volume {y ∈ Ioc cj dj | (x₀, y) ∉ E'} < ENNReal.ofReal (t * dy) →
          ∀ y ∈ Icc cj dj, ‖f (x₀ + y * I) - g (x₀ + y * I)‖ ≤ ((N : ℝ) + 1 + (K : ℝ)) * (t * dy) := by
        intro x₀ hx₀ h_vol y hy
        have h_ex_y' : ∃ y' ∈ Icc cj dj, (x₀, y') ∈ E' ∧ |y - y'| ≤ t * dy := by
          by_cases hy_hi : y + t * dy ≤ dj
          · have h_sub_I : Ioc y (y + t * dy) ⊆ Ioc cj dj := Ioc_subset_Ioc hy.1 hy_hi
            have h_ne : (Ioc y (y + t * dy) ∩ {y' | (x₀, y') ∈ E'}).Nonempty := by
              by_contra h_emp
              rw [Set.not_nonempty_iff_eq_empty] at h_emp
              have h_sub_compl : Ioc y (y + t * dy) ⊆ {y' ∈ Ioc cj dj | (x₀, y') ∉ E'} := by
                intro y' hy'
                refine ⟨h_sub_I hy', fun hE' => ?_⟩
                have : y' ∈ Ioc y (y + t * dy) ∩ {y' | (x₀, y') ∈ E'} := ⟨hy', hE'⟩
                rw [h_emp] at this
                exact this
              have h_le := MeasureTheory.measure_mono (μ := volume) h_sub_compl
              rw [Real.volume_Ioc, add_sub_cancel_left] at h_le
              exact not_lt_of_ge h_le h_vol
            obtain ⟨y', hy'_I, hy'E⟩ := h_ne
            exact ⟨y', ⟨le_trans hy.1 hy'_I.1.le, le_trans hy'_I.2 hy_hi⟩, hy'E,
              abs_sub_le_iff.mpr ⟨by linarith [hy'_I.1, hy'_I.2], by linarith [hy'_I.1, hy'_I.2]⟩⟩
          · push Not at hy_hi
            have hy_lo : cj ≤ y - t * dy := by nlinarith [hy.1, hy.2, ht_lt]
            have h_sub_I : Ioc (y - t * dy) y ⊆ Ioc cj dj := Ioc_subset_Ioc hy_lo hy.2
            have h_ne : (Ioc (y - t * dy) y ∩ {y' | (x₀, y') ∈ E'}).Nonempty := by
              by_contra h_emp
              rw [Set.not_nonempty_iff_eq_empty] at h_emp
              have h_sub_compl : Ioc (y - t * dy) y ⊆ {y' ∈ Ioc cj dj | (x₀, y') ∉ E'} := by
                intro y' hy'
                refine ⟨h_sub_I hy', fun hE' => ?_⟩
                have : y' ∈ Ioc (y - t * dy) y ∩ {y' | (x₀, y') ∈ E'} := ⟨hy', hE'⟩
                rw [h_emp] at this
                exact this
              have h_le := MeasureTheory.measure_mono (μ := volume) h_sub_compl
              rw [Real.volume_Ioc, sub_sub_cancel] at h_le
              exact not_lt_of_ge h_le h_vol
            obtain ⟨y', hy'_I, hy'E⟩ := h_ne
            exact ⟨y', ⟨le_trans hy_lo hy'_I.1.le, le_trans hy'_I.2 hy.2⟩, hy'E,
              abs_sub_le_iff.mpr ⟨by linarith [hy'_I.1, hy'_I.2], by linarith [hy'_I.1, hy'_I.2]⟩⟩
        obtain ⟨y', hy'_Icc, hy'E, hy_dist⟩ := h_ex_y'
        have hy'_mem : (x₀ : ℂ) + y' * I ∈ (Icc ai bi ×ℂ Icc cj dj) ∩ Ω := by
          have h_mem : (x₀ : ℂ) + y' * I ∈ E ∩ (Icc ai bi ×ℂ Icc cj dj) :=
            ⟨hy'E, ⟨by simpa using hx₀, by simpa using hy'_Icc⟩⟩
          rw [hE_eq] at h_mem
          exact ⟨h_mem.2, h_mem.1⟩
        have h_f_diff : ‖f ((x₀ : ℂ) + y * I) - f ((x₀ : ℂ) + y' * I)‖ ≤ ((N : ℝ) + 1) * (t * dy) := by
          have h_eq_add : ((x₀ : ℂ) + y' * I) + ((y - y' : ℝ) : ℂ) * I = (x₀ : ℂ) + y * I := by push_cast; ring
          have h_le_δ : |y - y'| ≤ δ := hy_dist.trans (by nlinarith [hdy_le, ht_lt])
          have h_ap := (h_approx ((x₀ : ℂ) + y' * I) hy'_mem (y - y') h_le_δ).2
          rw [h_eq_add] at h_ap
          exact h_ap.trans (mul_le_mul_of_nonneg_left hy_dist (by positivity))
        have h_g_diff : ‖g ((x₀ : ℂ) + y' * I) - g ((x₀ : ℂ) + y * I)‖ ≤ (K : ℝ) * (t * dy) := by
          have h_lip := hg_lip.dist_le_mul ((x₀ : ℂ) + y' * I) ((x₀ : ℂ) + y * I)
          have h_sub : ((x₀ : ℂ) + y' * I) - ((x₀ : ℂ) + y * I) = ((y' - y : ℝ) : ℂ) * I := by push_cast; ring
          rw [Complex.dist_eq, Complex.dist_eq, h_sub, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h_lip
          exact h_lip.trans (mul_le_mul_of_nonneg_left hy_dist K.2)
        calc ‖f ((x₀ : ℂ) + y * I) - g ((x₀ : ℂ) + y * I)‖
            = ‖(f ((x₀ : ℂ) + y * I) - f ((x₀ : ℂ) + y' * I)) +
                (g ((x₀ : ℂ) + y' * I) - g ((x₀ : ℂ) + y * I))‖ := by rw [← hfg hy'E]; ring_nf
          _ ≤ ‖f ((x₀ : ℂ) + y * I) - f ((x₀ : ℂ) + y' * I)‖ +
                ‖g ((x₀ : ℂ) + y' * I) - g ((x₀ : ℂ) + y * I)‖ := norm_add_le _ _
          _ ≤ ((N : ℝ) + 1) * (t * dy) + (K : ℝ) * (t * dy) := add_le_add h_f_diff h_g_diff
          _ = ((N : ℝ) + 1 + (K : ℝ)) * (t * dy) := by ring
      have hc''_Icc : c'' ∈ Icc cj dj := ⟨hc''_ge, le_trans hc''d'' hd''_le⟩
      have hd''_Icc : d'' ∈ Icc cj dj := ⟨le_trans hc''_ge hc''d'', hd''_le⟩
      have ha''_Icc : a'' ∈ Icc ai bi := ⟨ha''_ge, le_trans ha''b'' hb''_le⟩
      have hb''_Icc : b'' ∈ Icc ai bi := ⟨le_trans ha''_ge ha''b'', hb''_le⟩
      have h_c''_bd := h_near_y c'' hc''_Icc hc''_vol
      have h_d''_bd := h_near_y d'' hd''_Icc hd''_vol
      have h_a''_bd := h_near_x a'' ha''_Icc ha''_vol
      have h_b''_bd := h_near_x b'' hb''_Icc hb''_vol
      have h_hc : ContinuousOn f (Icc ai bi ×ℂ Icc cj dj) := hf_cont.mono hRU_sub
      have h_split_rect : rectBoundaryIntegral f ai bi cj dj =
          rectBoundaryIntegral f ai a'' cj dj + rectBoundaryIntegral f b'' bi cj dj +
          rectBoundaryIntegral f a'' b'' cj c'' + rectBoundaryIntegral f a'' b'' d'' dj +
          rectBoundaryIntegral f a'' b'' c'' d'' := by
        rw [rectBoundaryIntegral_split_x ha''_ge (le_trans ha''b'' hb''_le) hcd_j h_hc]
        rw [rectBoundaryIntegral_split_x ha''b'' hb''_le hcd_j (h_hc.mono fun z hz =>
          ⟨⟨le_trans ha''_ge hz.1.1, hz.1.2⟩, hz.2⟩)]
        rw [rectBoundaryIntegral_split_y ha''b'' hc''_ge (le_trans hc''d'' hd''_le) (h_hc.mono fun z hz =>
          ⟨⟨le_trans ha''_ge hz.1.1, le_trans hz.1.2 hb''_le⟩, hz.2⟩)]
        rw [rectBoundaryIntegral_split_y ha''b'' hc''d'' hd''_le (h_hc.mono fun z hz =>
          ⟨⟨le_trans ha''_ge hz.1.1, le_trans hz.1.2 hb''_le⟩, ⟨le_trans hc''_ge hz.2.1, hz.2.2⟩⟩)]
        ring
      have h_s1 : ‖rectBoundaryIntegral f ai a'' cj dj‖ ≤ 14 * ((N : ℝ) + 1) * t * dx * dy := by
        have h1 := h_grid_sub ai a'' cj dj le_rfl ha''_ge (le_trans ha''b'' hb''_le) le_rfl hcd_j le_rfl
        have h_ax : a'' - ai ≤ t * dx := by linarith [ha''_mem.2]
        calc ‖rectBoundaryIntegral f ai a'' cj dj‖
            ≤ 14 * ((N : ℝ) + 1) * (a'' - ai) * dy := h1
          _ ≤ 14 * ((N : ℝ) + 1) * (t * dx) * dy := by gcongr
          _ = 14 * ((N : ℝ) + 1) * t * dx * dy := by ring
      have h_s2 : ‖rectBoundaryIntegral f b'' bi cj dj‖ ≤ 14 * ((N : ℝ) + 1) * t * dx * dy := by
        have h1 := h_grid_sub b'' bi cj dj (le_trans ha''_ge ha''b'') hb''_le le_rfl le_rfl hcd_j le_rfl
        have h_bx : bi - b'' ≤ t * dx := by linarith [hb''_mem.1]
        calc ‖rectBoundaryIntegral f b'' bi cj dj‖
            ≤ 14 * ((N : ℝ) + 1) * (bi - b'') * dy := h1
          _ ≤ 14 * ((N : ℝ) + 1) * (t * dx) * dy := by gcongr
          _ = 14 * ((N : ℝ) + 1) * t * dx * dy := by ring
      have h_s3 : ‖rectBoundaryIntegral f a'' b'' cj c''‖ ≤ 14 * ((N : ℝ) + 1) * t * dx * dy := by
        have h1 := h_grid_sub a'' b'' cj c'' ha''_ge ha''b'' hb''_le le_rfl hc''_ge (le_trans hc''d'' hd''_le)
        have h_bx : b'' - a'' ≤ dx := by linarith [ha''_ge, hb''_le]
        have h_cy : c'' - cj ≤ t * dy := by linarith [hc''_mem.2]
        calc ‖rectBoundaryIntegral f a'' b'' cj c''‖
            ≤ 14 * ((N : ℝ) + 1) * (b'' - a'') * (c'' - cj) := h1
          _ ≤ 14 * ((N : ℝ) + 1) * dx * (t * dy) := by gcongr
          _ = 14 * ((N : ℝ) + 1) * t * dx * dy := by ring
      have h_s4 : ‖rectBoundaryIntegral f a'' b'' d'' dj‖ ≤ 14 * ((N : ℝ) + 1) * t * dx * dy := by
        have h1 := h_grid_sub a'' b'' d'' dj ha''_ge ha''b'' hb''_le (le_trans hc''_ge hc''d'') hd''_le le_rfl
        have h_bx : b'' - a'' ≤ dx := by linarith [ha''_ge, hb''_le]
        have h_dy : dj - d'' ≤ t * dy := by linarith [hd''_mem.1]
        calc ‖rectBoundaryIntegral f a'' b'' d'' dj‖
            ≤ 14 * ((N : ℝ) + 1) * (b'' - a'') * (dj - d'') := h1
          _ ≤ 14 * ((N : ℝ) + 1) * dx * (t * dy) := by gcongr
          _ = 14 * ((N : ℝ) + 1) * t * dx * dy := by ring
      have h_fg_Q'' : ‖rectBoundaryIntegral f a'' b'' c'' d'' - rectBoundaryIntegral g a'' b'' c'' d''‖ ≤
          8 * ((N : ℝ) + 1 + (K : ℝ)) * t * dx * dy := by
        have h_sub_int : rectBoundaryIntegral f a'' b'' c'' d'' - rectBoundaryIntegral g a'' b'' c'' d'' =
            rectBoundaryIntegral (fun z => f z - g z) a'' b'' c'' d'' := by
          have h_hc_Q : ContinuousOn f (Icc a'' b'' ×ℂ Icc c'' d'') :=
            h_hc.mono fun z hz => ⟨⟨le_trans ha''_ge hz.1.1, le_trans hz.1.2 hb''_le⟩,
              ⟨le_trans hc''_ge hz.2.1, le_trans hz.2.2 hd''_le⟩⟩
          have h_hg_Q : ContinuousOn g (Icc a'' b'' ×ℂ Icc c'' d'') := hg_lip.continuous.continuousOn
          have hf1 : IntervalIntegrable (fun x => f (x + c'' * I)) volume a'' b'' :=
            (h_hc_Q.comp (by fun_prop) (fun x hx => ⟨by simpa [uIcc_of_le ha''b''] using hx,
              by simpa using left_mem_Icc.mpr hc''d''⟩)).intervalIntegrable
          have hf2 : IntervalIntegrable (fun x => f (x + d'' * I)) volume a'' b'' :=
            (h_hc_Q.comp (by fun_prop) (fun x hx => ⟨by simpa [uIcc_of_le ha''b''] using hx,
              by simpa using right_mem_Icc.mpr hc''d''⟩)).intervalIntegrable
          have hf3 : IntervalIntegrable (fun y => f (b'' + y * I)) volume c'' d'' :=
            (h_hc_Q.comp (by fun_prop) (fun y hy => ⟨by simpa using right_mem_Icc.mpr ha''b'',
              by simpa [uIcc_of_le hc''d''] using hy⟩)).intervalIntegrable
          have hf4 : IntervalIntegrable (fun y => f (a'' + y * I)) volume c'' d'' :=
            (h_hc_Q.comp (by fun_prop) (fun y hy => ⟨by simpa using left_mem_Icc.mpr ha''b'',
              by simpa [uIcc_of_le hc''d''] using hy⟩)).intervalIntegrable
          have hg1 : IntervalIntegrable (fun x => g (x + c'' * I)) volume a'' b'' :=
            (h_hg_Q.comp (by fun_prop) (fun x hx => ⟨by simpa [uIcc_of_le ha''b''] using hx,
              by simpa using left_mem_Icc.mpr hc''d''⟩)).intervalIntegrable
          have hg2 : IntervalIntegrable (fun x => g (x + d'' * I)) volume a'' b'' :=
            (h_hg_Q.comp (by fun_prop) (fun x hx => ⟨by simpa [uIcc_of_le ha''b''] using hx,
              by simpa using right_mem_Icc.mpr hc''d''⟩)).intervalIntegrable
          have hg3 : IntervalIntegrable (fun y => g (b'' + y * I)) volume c'' d'' :=
            (h_hg_Q.comp (by fun_prop) (fun y hy => ⟨by simpa using right_mem_Icc.mpr ha''b'',
              by simpa [uIcc_of_le hc''d''] using hy⟩)).intervalIntegrable
          have hg4 : IntervalIntegrable (fun y => g (a'' + y * I)) volume c'' d'' :=
            (h_hg_Q.comp (by fun_prop) (fun y hy => ⟨by simpa using left_mem_Icc.mpr ha''b'',
              by simpa [uIcc_of_le hc''d''] using hy⟩)).intervalIntegrable
          have h_rearr : rectBoundaryIntegral f a'' b'' c'' d'' - rectBoundaryIntegral g a'' b'' c'' d'' =
              ((∫ x in a''..b'', f (x + c'' * I)) - (∫ x in a''..b'', g (x + c'' * I))) -
              ((∫ x in a''..b'', f (x + d'' * I)) - (∫ x in a''..b'', g (x + d'' * I))) +
              I • ((∫ y in c''..d'', f (b'' + y * I)) - (∫ y in c''..d'', g (b'' + y * I))) -
              I • ((∫ y in c''..d'', f (a'' + y * I)) - (∫ y in c''..d'', g (a'' + y * I))) := by
            dsimp only [rectBoundaryIntegral]; simp only [smul_sub]; ring
          rw [h_rearr, ← intervalIntegral.integral_sub hf1 hg1, ← intervalIntegral.integral_sub hf2 hg2,
            ← intervalIntegral.integral_sub hf3 hg3, ← intervalIntegral.integral_sub hf4 hg4]
          dsimp only [rectBoundaryIntegral]
        rw [h_sub_int]
        dsimp only [rectBoundaryIntegral]
        have h_i1 : ‖∫ x in a''..b'', (f (x + c'' * I) - g (x + c'' * I))‖ ≤
            2 * ((N : ℝ) + 1 + (K : ℝ)) * t * dx * dy := by
          have h_b : ‖∫ x in a''..b'', (f (x + c'' * I) - g (x + c'' * I))‖ ≤
              ((N : ℝ) + 1 + (K : ℝ)) * (t * dx) * dx := by
            refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ((N : ℝ) + 1 + (K : ℝ)) * (t * dx))
              fun x hx => ?_).trans ?_
            · rw [uIoc_of_le ha''b''] at hx
              exact h_c''_bd x ⟨le_trans ha''_ge (Ioc_subset_Icc_self hx).1,
                le_trans (Ioc_subset_Icc_self hx).2 hb''_le⟩
            · rw [abs_of_nonneg (sub_nonneg.mpr ha''b'')]
              have h_bx : b'' - a'' ≤ dx := by linarith [ha''_ge, hb''_le]
              gcongr
          calc ‖∫ x in a''..b'', (f (x + c'' * I) - g (x + c'' * I))‖
              ≤ ((N : ℝ) + 1 + (K : ℝ)) * (t * dx) * dx := h_b
            _ ≤ ((N : ℝ) + 1 + (K : ℝ)) * (t * dx) * (2 * dy) := by gcongr
            _ = 2 * ((N : ℝ) + 1 + (K : ℝ)) * t * dx * dy := by ring
        have h_i2 : ‖∫ x in a''..b'', (f (x + d'' * I) - g (x + d'' * I))‖ ≤
            2 * ((N : ℝ) + 1 + (K : ℝ)) * t * dx * dy := by
          have h_b : ‖∫ x in a''..b'', (f (x + d'' * I) - g (x + d'' * I))‖ ≤
              ((N : ℝ) + 1 + (K : ℝ)) * (t * dx) * dx := by
            refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ((N : ℝ) + 1 + (K : ℝ)) * (t * dx))
              fun x hx => ?_).trans ?_
            · rw [uIoc_of_le ha''b''] at hx
              exact h_d''_bd x ⟨le_trans ha''_ge (Ioc_subset_Icc_self hx).1,
                le_trans (Ioc_subset_Icc_self hx).2 hb''_le⟩
            · rw [abs_of_nonneg (sub_nonneg.mpr ha''b'')]
              have h_bx : b'' - a'' ≤ dx := by linarith [ha''_ge, hb''_le]
              gcongr
          calc ‖∫ x in a''..b'', (f (x + d'' * I) - g (x + d'' * I))‖
              ≤ ((N : ℝ) + 1 + (K : ℝ)) * (t * dx) * dx := h_b
            _ ≤ ((N : ℝ) + 1 + (K : ℝ)) * (t * dx) * (2 * dy) := by gcongr
            _ = 2 * ((N : ℝ) + 1 + (K : ℝ)) * t * dx * dy := by ring
        have h_i3 : ‖I • ∫ y in c''..d'', (f (b'' + y * I) - g (b'' + y * I))‖ ≤
            2 * ((N : ℝ) + 1 + (K : ℝ)) * t * dx * dy := by
          rw [norm_smul, Complex.norm_I, one_mul]
          have h_b : ‖∫ y in c''..d'', (f (b'' + y * I) - g (b'' + y * I))‖ ≤
              ((N : ℝ) + 1 + (K : ℝ)) * (t * dy) * dy := by
            refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ((N : ℝ) + 1 + (K : ℝ)) * (t * dy))
              fun y hy => ?_).trans ?_
            · rw [uIoc_of_le hc''d''] at hy
              exact h_b''_bd y ⟨le_trans hc''_ge (Ioc_subset_Icc_self hy).1,
                le_trans (Ioc_subset_Icc_self hy).2 hd''_le⟩
            · rw [abs_of_nonneg (sub_nonneg.mpr hc''d'')]
              have h_dy : d'' - c'' ≤ dy := by linarith [hc''_ge, hd''_le]
              gcongr
          calc ‖∫ y in c''..d'', (f (b'' + y * I) - g (b'' + y * I))‖
              ≤ ((N : ℝ) + 1 + (K : ℝ)) * (t * dy) * dy := h_b
            _ ≤ ((N : ℝ) + 1 + (K : ℝ)) * (t * dy) * (2 * dx) := by gcongr
            _ = 2 * ((N : ℝ) + 1 + (K : ℝ)) * t * dx * dy := by ring
        have h_i4 : ‖I • ∫ y in c''..d'', (f (a'' + y * I) - g (a'' + y * I))‖ ≤
            2 * ((N : ℝ) + 1 + (K : ℝ)) * t * dx * dy := by
          rw [norm_smul, Complex.norm_I, one_mul]
          have h_b : ‖∫ y in c''..d'', (f (a'' + y * I) - g (a'' + y * I))‖ ≤
              ((N : ℝ) + 1 + (K : ℝ)) * (t * dy) * dy := by
            refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ((N : ℝ) + 1 + (K : ℝ)) * (t * dy))
              fun y hy => ?_).trans ?_
            · rw [uIoc_of_le hc''d''] at hy
              exact h_a''_bd y ⟨le_trans hc''_ge (Ioc_subset_Icc_self hy).1,
                le_trans (Ioc_subset_Icc_self hy).2 hd''_le⟩
            · rw [abs_of_nonneg (sub_nonneg.mpr hc''d'')]
              have h_dy : d'' - c'' ≤ dy := by linarith [hc''_ge, hd''_le]
              gcongr
          calc ‖∫ y in c''..d'', (f (a'' + y * I) - g (a'' + y * I))‖
              ≤ ((N : ℝ) + 1 + (K : ℝ)) * (t * dy) * dy := h_b
            _ ≤ ((N : ℝ) + 1 + (K : ℝ)) * (t * dy) * (2 * dx) := by gcongr
            _ = 2 * ((N : ℝ) + 1 + (K : ℝ)) * t * dx * dy := by ring
        calc ‖((∫ x in a''..b'', (f (x + c'' * I) - g (x + c'' * I))) -
                (∫ x in a''..b'', (f (x + d'' * I) - g (x + d'' * I))) +
                I • (∫ y in c''..d'', (f (b'' + y * I) - g (b'' + y * I))) -
                I • (∫ y in c''..d'', (f (a'' + y * I) - g (a'' + y * I))))‖
            ≤ ‖∫ x in a''..b'', (f (x + c'' * I) - g (x + c'' * I))‖ +
              ‖∫ x in a''..b'', (f (x + d'' * I) - g (x + d'' * I))‖ +
              ‖I • ∫ y in c''..d'', (f (b'' + y * I) - g (b'' + y * I))‖ +
              ‖I • ∫ y in c''..d'', (f (a'' + y * I) - g (a'' + y * I))‖ := by
                calc ‖_‖ ≤ ‖_‖ + ‖I • ∫ y in c''..d'', (f (a'' + y * I) - g (a'' + y * I))‖ := norm_sub_le _ _
                  _ ≤ ‖_‖ + ‖I • ∫ y in c''..d'', (f (b'' + y * I) - g (b'' + y * I))‖ + _ := by
                      gcongr; exact norm_add_le _ _
                  _ ≤ _ := by gcongr; exact norm_sub_le _ _
          _ ≤ 8 * ((N : ℝ) + 1 + (K : ℝ)) * t * dx * dy := by linarith
      have h_g_Q'' : ‖rectBoundaryIntegral g a'' b'' c'' d''‖ ≤ 4 * (K : ℝ) * t * dx * dy := by
        have h_lip_bd := lipschitz_rectBoundaryIntegral_le_area hg_lip hE_closed hU hEU
          hf_cont hfg hfx hfy hCR hfx_K hfy_K ha''b'' hc''d''
        have h_sub_B : (Ioc a'' b'' ×ˢ Ioc c'' d'') \ E' ⊆ B :=
          sdiff_subset_sdiff_left (Set.prod_mono (Ioc_subset_Ioc ha''_ge hb''_le)
            (Ioc_subset_Ioc hc''_ge hd''_le))
        have h_vol_le : (volume ((Ioc a'' b'' ×ˢ Ioc c'' d'') \ E')).toReal ≤ A :=
          ENNReal.toReal_mono hB_fin (MeasureTheory.measure_mono h_sub_B)
        calc ‖rectBoundaryIntegral g a'' b'' c'' d''‖
            ≤ 4 * (K : ℝ) * (volume ((Ioc a'' b'' ×ˢ Ioc c'' d'') \ E')).toReal := h_lip_bd
          _ ≤ 4 * (K : ℝ) * A := mul_le_mul_of_nonneg_left h_vol_le (by positivity)
          _ ≤ 4 * (K : ℝ) * (η * dx * dy) := mul_le_mul_of_nonneg_left hA.le (by positivity)
          _ = 4 * (K : ℝ) * (t * (t * dx * dy)) := by dsimp only [η]; ring
          _ ≤ 4 * (K : ℝ) * (1 * (t * dx * dy)) := by
              gcongr; exact ht_lt.le.trans (by norm_num)
          _ = 4 * (K : ℝ) * t * dx * dy := by ring
      have h_Q'' : ‖rectBoundaryIntegral f a'' b'' c'' d''‖ ≤
          (8 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * dx * dy := by
        calc ‖rectBoundaryIntegral f a'' b'' c'' d''‖
            ≤ ‖rectBoundaryIntegral f a'' b'' c'' d'' - rectBoundaryIntegral g a'' b'' c'' d''‖ +
                ‖rectBoundaryIntegral g a'' b'' c'' d''‖ := norm_le_norm_sub_add _ _
          _ ≤ 8 * ((N : ℝ) + 1 + (K : ℝ)) * t * dx * dy + 4 * (K : ℝ) * t * dx * dy :=
              add_le_add h_fg_Q'' h_g_Q''
          _ = (8 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * dx * dy := by ring
      calc ‖rectBoundaryIntegral f ai bi cj dj‖
          ≤ ‖rectBoundaryIntegral f ai a'' cj dj‖ + ‖rectBoundaryIntegral f b'' bi cj dj‖ +
            ‖rectBoundaryIntegral f a'' b'' cj c''‖ + ‖rectBoundaryIntegral f a'' b'' d'' dj‖ +
            ‖rectBoundaryIntegral f a'' b'' c'' d''‖ := by
              rw [h_split_rect]
              calc ‖_‖ ≤ ‖_‖ + ‖rectBoundaryIntegral f a'' b'' c'' d''‖ := norm_add_le _ _
                _ ≤ ‖_‖ + ‖rectBoundaryIntegral f a'' b'' d'' dj‖ + _ := by gcongr; exact norm_add_le _ _
                _ ≤ ‖_‖ + ‖rectBoundaryIntegral f a'' b'' cj c''‖ + _ + _ := by gcongr; exact norm_add_le _ _
                _ ≤ _ := by gcongr; exact norm_add_le _ _
        _ ≤ 14 * ((N : ℝ) + 1) * t * dx * dy + 14 * ((N : ℝ) + 1) * t * dx * dy +
            14 * ((N : ℝ) + 1) * t * dx * dy + 14 * ((N : ℝ) + 1) * t * dx * dy +
            (8 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * dx * dy := by gcongr
        _ = (64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * dx * dy := by ring
        _ ≤ (14 * ((N : ℝ) + 1) / η) * A + (64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * dx * dy :=
            le_add_of_nonneg_left (by positivity)
  · simp only [h_cell_ne, ↓reduceIte]
    refine le_of_eq (norm_eq_zero.mpr ?_)
    refine rectBoundaryIntegral_eq_zero_of_continuousOn_of_differentiableOn hab_i hcd_j
      (hf_cont.mono hRU_sub) (hd_sub.mono fun z hz => ⟨hz, fun hzΩ => ?_⟩)
    have hz_mem : z ∈ Ω ∩ (Icc ai bi ×ℂ Icc cj dj) :=
      ⟨hzΩ, ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩⟩
    rw [← hE_eq] at hz_mem
    exact h_cell_ne ⟨z, ⟨hz_mem.2, hz_mem.1⟩⟩

private lemma rectBoundaryIntegral_eq_zero_of_lipschitzOn
    {f fx fy : ℂ → ℂ} {Ω U : Set ℂ} {N : ℕ} {δ a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1 / ((N : ℝ) + 1))
    (h_side_x : b - a ≤ δ) (h_side_y : d - c ≤ δ)
    (hRU : Icc a b ×ℂ Icc c d ⊆ U) (hU : IsOpen U) (hf_cont : ContinuousOn f U)
    (hd : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo c d \ Ω))
    (hΩ_closed : IsClosed ((Icc a b ×ℂ Icc c d) ∩ Ω))
    (hfx : ∀ z ∈ U, HasDerivAt (fun x : ℝ => f (x + z.im * I)) (fx z) z.re)
    (hfy : ∀ z ∈ U, HasDerivAt (fun y : ℝ => f (z.re + y * I)) (fy z) z.im)
    (hCR : ∀ z ∈ U, fy z = I * fx z)
    (h_approx : ∀ w ∈ (Icc a b ×ℂ Icc c d) ∩ Ω, ∀ h : ℝ, |h| ≤ δ →
      ‖f (w + h) - f w‖ ≤ ((N : ℝ) + 1) * |h| ∧
      ‖f (w + h * I) - f w‖ ≤ ((N : ℝ) + 1) * |h|)
    (hfx_bd : ∀ w ∈ (Icc a b ×ℂ Icc c d) ∩ Ω, ‖fx w‖ ≤ (N : ℝ) + 1)
    (hfy_bd : ∀ w ∈ (Icc a b ×ℂ Icc c d) ∩ Ω, ‖fy w‖ ≤ (N : ℝ) + 1) :
    rectBoundaryIntegral f a b c d = 0 := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [rectBoundaryIntegral]
  rcases eq_or_lt_of_le hcd with rfl | hcd_lt
  · simp [rectBoundaryIntegral]
  let R : Set ℂ := Icc a b ×ℂ Icc c d
  let E : Set ℂ := R ∩ Ω
  by_cases hE_empty : E = ∅
  · refine rectBoundaryIntegral_eq_zero_of_continuousOn_of_differentiableOn hab hcd
      (hf_cont.mono hRU) (hd.mono fun z hz => ⟨hz, fun hzΩ => ?_⟩)
    have hzE : z ∈ E := ⟨⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩, hzΩ⟩
    rw [hE_empty] at hzE
    exact hzE
  have hE_ne : E.Nonempty := Set.ne_empty_iff_nonempty.mp hE_empty
  have h_lip_E : ∀ w₁ ∈ E, ∀ w₂ ∈ E, ‖f w₁ - f w₂‖ ≤ 2 * ((N : ℝ) + 1) * dist w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂
    let w₃ : ℂ := w₂.re + w₁.im * I
    have hw₃_R : w₃ ∈ R := ⟨by simpa [w₃] using hw₂.1.1, by simpa [w₃] using hw₁.1.2⟩
    have hw₃_U : w₃ ∈ U := hRU hw₃_R
    have hw₃_eq1 : w₁ + (w₂.re - w₁.re : ℝ) = w₃ := by
      apply Complex.ext <;> simp [w₃]
    have hw₃_eq2 : w₂ + ((w₁.im - w₂.im : ℝ) : ℂ) * I = w₃ := by
      apply Complex.ext <;> simp [w₃]
    have hx_le : |w₂.re - w₁.re| ≤ δ := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hw₁.1.1.1, hw₁.1.1.2, hw₂.1.1.1, hw₂.1.1.2]
    have hy_le : |w₁.im - w₂.im| ≤ δ := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hw₁.1.2.1, hw₁.1.2.2, hw₂.1.2.1, hw₂.1.2.2]
    have h1 := (h_approx w₁ hw₁ (w₂.re - w₁.re) hx_le).1
    have h2 := (h_approx w₂ hw₂ (w₁.im - w₂.im) hy_le).2
    rw [hw₃_eq1] at h1
    rw [hw₃_eq2] at h2
    have h_re_norm : |w₂.re - w₁.re| ≤ dist w₁ w₂ := by
      rw [Complex.dist_eq]
      calc |w₂.re - w₁.re| = |-(w₁.re - w₂.re)| := by ring_nf
        _ = |(w₁ - w₂).re| := by rw [abs_neg, Complex.sub_re]
        _ ≤ ‖w₁ - w₂‖ := Complex.abs_re_le_norm _
    have h_im_norm : |w₁.im - w₂.im| ≤ dist w₁ w₂ := by
      rw [Complex.dist_eq]
      calc |w₁.im - w₂.im| = |(w₁ - w₂).im| := by rw [Complex.sub_im]
        _ ≤ ‖w₁ - w₂‖ := Complex.abs_im_le_norm _
    calc ‖f w₁ - f w₂‖
        = ‖(f w₁ - f w₃) + (f w₃ - f w₂)‖ := by ring_nf
      _ ≤ ‖f w₁ - f w₃‖ + ‖f w₃ - f w₂‖ := norm_add_le _ _
      _ = ‖f w₃ - f w₁‖ + ‖f w₃ - f w₂‖ := by rw [norm_sub_rev (f w₁) (f w₃)]
      _ ≤ ((N : ℝ) + 1) * |w₂.re - w₁.re| + ((N : ℝ) + 1) * |w₁.im - w₂.im| := add_le_add h1 h2
      _ ≤ ((N : ℝ) + 1) * dist w₁ w₂ + ((N : ℝ) + 1) * dist w₁ w₂ := by gcongr
      _ = 2 * ((N : ℝ) + 1) * dist w₁ w₂ := by ring
  let L₁ : ℝ≥0 := ⟨2 * ((N : ℝ) + 1), by positivity⟩
  have h_lip_re : LipschitzOnWith L₁ (fun z => (f z).re) E := by
    refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ => ?_
    rw [Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (h_lip_E w₁ hw₁ w₂ hw₂)
  have h_lip_im : LipschitzOnWith L₁ (fun z => (f z).im) E := by
    refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ => ?_
    rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (h_lip_E w₁ hw₁ w₂ hw₂)
  obtain ⟨g₁, hg₁_lip, hg₁_eq⟩ := h_lip_re.extend_real
  obtain ⟨g₂, hg₂_lip, hg₂_eq⟩ := h_lip_im.extend_real
  let g : ℂ → ℂ := fun z => (g₁ z : ℂ) + (g₂ z : ℂ) * I
  let K : ℝ≥0 := ⟨4 * ((N : ℝ) + 1), by positivity⟩
  have hg_lip : LipschitzWith K g := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    rw [Complex.dist_eq]
    have h_sub : g z₁ - g z₂ = ((g₁ z₁ - g₁ z₂ : ℝ) : ℂ) + ((g₂ z₁ - g₂ z₂ : ℝ) : ℂ) * I := by
      dsimp only [g]; push_cast; ring
    rw [h_sub]
    calc ‖((g₁ z₁ - g₁ z₂ : ℝ) : ℂ) + ((g₂ z₁ - g₂ z₂ : ℝ) : ℂ) * I‖
        ≤ ‖((g₁ z₁ - g₁ z₂ : ℝ) : ℂ)‖ + ‖((g₂ z₁ - g₂ z₂ : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = dist (g₁ z₁) (g₁ z₂) + dist (g₂ z₁) (g₂ z₂) := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.dist_eq, Real.dist_eq]
      _ ≤ (L₁ : ℝ) * dist z₁ z₂ + (L₁ : ℝ) * dist z₁ z₂ :=
          add_le_add (hg₁_lip.dist_le_mul z₁ z₂) (hg₂_lip.dist_le_mul z₁ z₂)
      _ = (K : ℝ) * dist z₁ z₂ := by
          dsimp only [K, L₁]
          erw [NNReal.coe_mk, NNReal.coe_mk]
          ring
  have hfg : EqOn f g E := fun z hz => by
    dsimp only [g]
    rw [← hg₁_eq hz, ← hg₂_eq hz]
    exact (Complex.re_add_im (f z)).symm
  have hfx_K : ∀ z ∈ E, ‖fx z‖ ≤ K := fun z hz =>
    (hfx_bd z hz).trans (by change (N : ℝ) + 1 ≤ 4 * ((N : ℝ) + 1); linarith)
  have hfy_K : ∀ z ∈ E, ‖fy z‖ ≤ K := fun z hz =>
    (hfy_bd z hz).trans (by change (N : ℝ) + 1 ≤ 4 * ((N : ℝ) + 1); linarith)
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  let C_t : ℝ := (64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * (b - a) * (d - c)
  have hC_t_pos : 0 < C_t := by
    have h1 : 0 < 64 * ((N : ℝ) + 1) + 12 * (K : ℝ) := by positivity
    have h2 : 0 < b - a := sub_pos.mpr hab_lt
    have h3 : 0 < d - c := sub_pos.mpr hcd_lt
    positivity
  let t : ℝ := min (1 / 8) (ε / (4 * C_t))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt : t < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_bd : C_t * t ≤ ε / 4 := by
    calc C_t * t ≤ C_t * (ε / (4 * C_t)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_t_pos.le
      _ = ε / 4 := by field_simp [hC_t_pos.ne']
  let η : ℝ := t ^ 2
  have hη_pos : 0 < η := sq_pos_of_pos ht_pos
  have h_sqrt_η : Real.sqrt η = t := Real.sqrt_sq ht_pos.le
  let E' : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.1 : ℂ) + p.2 * I ∈ E}
  have hE'_closed : IsClosed E' := hΩ_closed.preimage (by fun_prop)
  have hE'_meas : MeasurableSet E' := hE'_closed.measurableSet
  have hE'_ne : E'.Nonempty := by
    obtain ⟨w, hw⟩ := hE_ne
    refine ⟨(w.re, w.im), ?_⟩
    simpa [E', Complex.re_add_im w] using hw
  let s_min : ℝ := min (b - a) (d - c)
  have hs_min_pos : 0 < s_min := lt_min (sub_pos.mpr hab_lt) (sub_pos.mpr hcd_lt)
  let E'_m : ℕ → Set (ℝ × ℝ) := fun k =>
    (Icc a b ×ˢ Icc c d) ∩ {p : ℝ × ℝ | Metric.infDist p E' ≤ 2 * s_min / ((k : ℝ) + 1)}
  have hE'_m_meas : ∀ k, MeasurableSet (E'_m k) := fun k =>
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (isClosed_le (Metric.continuous_infDist_pt (s := E')) continuous_const).measurableSet
  have hE'_m_anti : Antitone E'_m := by
    intro k₁ k₂ hk p ⟨hpR, hpD⟩
    exact ⟨hpR, hpD.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (show ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hk 1))⟩
  have h_iInter_eq : (⋂ k : ℕ, E'_m k \ E') = ∅ := by
    ext p
    simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
    intro hp
    have h_inf0 : Metric.infDist p E' = 0 := by
      refine le_antisymm ?_ Metric.infDist_nonneg
      refine le_of_forall_pos_le_add fun δ' hδ' => ?_
      rw [zero_add]
      obtain ⟨k, hk⟩ := exists_nat_gt (2 * s_min / δ')
      have h_le := (hp k).1.2
      have h_lt : 2 * s_min / ((k : ℝ) + 1) < δ' := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 2 * s_min / δ' < (k : ℝ) + 1 :=
          lt_trans hk (lt_add_one (k : ℝ))
        exact ((div_lt_iff₀ hδ').mp h1).trans_eq (mul_comm _ _)
      exact h_le.trans h_lt.le
    exact (hp 0).2 ((hE'_closed.mem_iff_infDist_zero hE'_ne).mpr h_inf0)
  have h_tend_vol : Tendsto (fun k : ℕ => volume (E'_m k \ E')) atTop (𝓝 0) := by
    have h_fin : volume (E'_m 0 \ E') ≠ ⊤ := by
      refine ne_of_lt ((MeasureTheory.measure_mono (sdiff_subset.trans inter_subset_left)).trans_lt ?_)
      exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have h_iInter : Tendsto (fun k : ℕ => volume (E'_m k \ E')) atTop
        (𝓝 (volume (⋂ k : ℕ, E'_m k \ E'))) :=
      MeasureTheory.tendsto_measure_iInter_atTop
        (fun k => ((hE'_m_meas k).diff hE'_meas).nullMeasurableSet)
        (fun k₁ k₂ hk => sdiff_subset_sdiff_left (hE'_m_anti hk)) ⟨0, h_fin⟩
    rwa [h_iInter_eq, measure_empty] at h_iInter
  have h_tend_real : Tendsto (fun k : ℕ => (volume (E'_m k \ E')).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_tend_vol
  have h_ev_vol : ∀ᶠ k : ℕ in atTop,
      (14 * ((N : ℝ) + 1) / η) * (volume (E'_m k \ E')).toReal ≤ ε / 2 := by
    have h_mul : Tendsto (fun k : ℕ => (14 * ((N : ℝ) + 1) / η) * (volume (E'_m k \ E')).toReal)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 14 * ((N : ℝ) + 1) / η)).mul h_tend_real
    exact h_mul.eventually (ge_mem_nhds (by positivity))
  obtain ⟨k₀, hk₀⟩ := (Filter.eventually_atTop.mp h_ev_vol)
  have hk₀_vol : (14 * ((N : ℝ) + 1) / η) * (volume (E'_m k₀ \ E')).toReal ≤ ε / 2 := hk₀ k₀ le_rfl
  let s : ℝ := s_min / ((k₀ : ℝ) + 1)
  have hs_pos : 0 < s := div_pos hs_min_pos (by positivity)
  have hs_x : s ≤ b - a := by
    calc s = s_min / ((k₀ : ℝ) + 1) := rfl
      _ ≤ s_min / 1 := div_le_div_of_nonneg_left hs_min_pos.le zero_lt_one (by linarith)
      _ = s_min := div_one _
      _ ≤ b - a := min_le_left _ _
  have hs_y : s ≤ d - c := by
    calc s = s_min / ((k₀ : ℝ) + 1) := rfl
      _ ≤ s_min / 1 := div_le_div_of_nonneg_left hs_min_pos.le zero_lt_one (by linarith)
      _ = s_min := div_one _
      _ ≤ d - c := min_le_right _ _
  let m : ℕ := Nat.ceil ((b - a) / s)
  let n : ℕ := Nat.ceil ((d - c) / s)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hab_lt) hs_pos)
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hcd_lt) hs_pos)
  have hm_ge : (b - a) / s ≤ m := Nat.le_ceil _
  have hn_ge : (d - c) / s ≤ n := Nat.le_ceil _
  have hm_lt : (m : ℝ) < (b - a) / s + 1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hab) hs_pos.le)
  have hn_lt : (n : ℝ) < (d - c) / s + 1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hcd) hs_pos.le)
  have hm_le_2 : (m : ℝ) ≤ 2 * ((b - a) / s) := by
    have h1 : 1 ≤ (b - a) / s := (one_le_div hs_pos).mpr hs_x
    linarith
  have hn_le_2 : (n : ℝ) ≤ 2 * ((d - c) / s) := by
    have h1 : 1 ≤ (d - c) / s := (one_le_div hs_pos).mpr hs_y
    linarith
  let dx : ℝ := (b - a) / m
  let dy : ℝ := (d - c) / n
  have hdx_pos : 0 < dx := div_pos (sub_pos.mpr hab_lt) (Nat.cast_pos.mpr hm_pos)
  have hdy_pos : 0 < dy := div_pos (sub_pos.mpr hcd_lt) (Nat.cast_pos.mpr hn_pos)
  have hdx_le_s : dx ≤ s := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
    calc b - a = s * ((b - a) / s) := by field_simp [hs_pos.ne']
      _ ≤ s * m := mul_le_mul_of_nonneg_left hm_ge hs_pos.le
      _ = s * (m : ℝ) := rfl
  have hdy_le_s : dy ≤ s := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
    calc d - c = s * ((d - c) / s) := by field_simp [hs_pos.ne']
      _ ≤ s * n := mul_le_mul_of_nonneg_left hn_ge hs_pos.le
      _ = s * (n : ℝ) := rfl
  have hs_le_2dx : s ≤ 2 * dx := by
    have : s * (m : ℝ) ≤ 2 * (b - a) := by
      calc s * (m : ℝ) ≤ s * (2 * ((b - a) / s)) := mul_le_mul_of_nonneg_left hm_le_2 hs_pos.le
        _ = 2 * (b - a) := by field_simp [hs_pos.ne']
    dsimp only [dx]
    simpa [mul_div_assoc] using (le_div_iff₀ (Nat.cast_pos.mpr hm_pos)).mpr this
  have hs_le_2dy : s ≤ 2 * dy := by
    have : s * (n : ℝ) ≤ 2 * (d - c) := by
      calc s * (n : ℝ) ≤ s * (2 * ((d - c) / s)) := mul_le_mul_of_nonneg_left hn_le_2 hs_pos.le
        _ = 2 * (d - c) := by field_simp [hs_pos.ne']
    dsimp only [dy]
    simpa [mul_div_assoc] using (le_div_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr this
  have h_aspect_x : dx ≤ 2 * dy := hdx_le_s.trans hs_le_2dy
  have h_aspect_y : dy ≤ 2 * dx := hdy_le_s.trans hs_le_2dx
  have hdx_le : dx ≤ δ := by
    calc dx ≤ b - a := div_le_self (sub_nonneg.mpr hab) (by exact_mod_cast hm_pos)
      _ ≤ δ := h_side_x
  have hdy_le : dy ≤ δ := by
    calc dy ≤ d - c := div_le_self (sub_nonneg.mpr hcd) (by exact_mod_cast hn_pos)
      _ ≤ δ := h_side_y
  rw [rectBoundaryIntegral_split_finset_x hab hcd m hm_pos (hf_cont.mono hRU)]
  have h_sum_split :
      (∑ i ∈ Finset.range m, rectBoundaryIntegral f (a + (i : ℝ) * dx) (a + ((i + 1 : ℕ) : ℝ) * dx) c d) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        rectBoundaryIntegral f (a + (i : ℝ) * dx) (a + ((i + 1 : ℕ) : ℝ) * dx)
          (c + (j : ℝ) * dy) (c + ((j + 1 : ℕ) : ℝ) * dy) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    have h_ai : a ≤ a + (i : ℝ) * dx := by
      have : 0 ≤ (i : ℝ) * dx := by positivity
      linarith
    have h_ai1 : a + (i : ℝ) * dx ≤ a + ((i + 1 : ℕ) : ℝ) * dx := by push_cast; linarith
    have h_bi1 : a + ((i + 1 : ℕ) : ℝ) * dx ≤ b := by
      have h_le : ((i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hi_lt
      calc a + ((i + 1 : ℕ) : ℝ) * dx ≤ a + (m : ℝ) * dx := by gcongr
        _ = b := by dsimp only [dx]; have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'; field_simp [hm_ne]; ring
    exact rectBoundaryIntegral_split_finset_y h_ai1 hcd n hn_pos
      ((hf_cont.mono hRU).mono fun z hz => ⟨⟨le_trans h_ai hz.1.1, le_trans hz.1.2 h_bi1⟩, hz.2⟩)
  rw [h_sum_split]
  let cell : ℕ × ℕ → Set (ℝ × ℝ) := fun ⟨i, j⟩ =>
    Ioc (a + (i : ℝ) * dx) (a + ((i + 1 : ℕ) : ℝ) * dx) ×ˢ
      Ioc (c + (j : ℝ) * dy) (c + ((j + 1 : ℕ) : ℝ) * dy)
  have h_cell_bd : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range n,
      ‖rectBoundaryIntegral f (a + (i : ℝ) * dx) (a + ((i + 1 : ℕ) : ℝ) * dx)
        (c + (j : ℝ) * dy) (c + ((j + 1 : ℕ) : ℝ) * dy)‖ ≤
      (if ((Icc (a + (i : ℝ) * dx) (a + ((i + 1 : ℕ) : ℝ) * dx) ×ℂ
          Icc (c + (j : ℝ) * dy) (c + ((j + 1 : ℕ) : ℝ) * dy)) ∩ E).Nonempty then
        (14 * ((N : ℝ) + 1) / η) * (volume (cell (i, j) \ E')).toReal +
          (64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * dx * dy
      else 0) := by
    intro i hi j hj
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hj_lt : j < n := Finset.mem_range.mp hj
    let ai := a + (i : ℝ) * dx
    let bi := a + ((i + 1 : ℕ) : ℝ) * dx
    let cj := c + (j : ℝ) * dy
    let dj := c + ((j + 1 : ℕ) : ℝ) * dy
    have hai_ge : a ≤ ai := by
      dsimp only [ai]
      have : 0 ≤ (i : ℝ) * dx := by positivity
      linarith
    have hbi_le : bi ≤ b := by
      have h_le : ((i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hi_lt
      calc bi ≤ a + (m : ℝ) * dx := by dsimp only [bi]; gcongr
        _ = b := by dsimp only [dx]; have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'; field_simp [hm_ne]; ring
    have hcj_ge : c ≤ cj := by
      dsimp only [cj]
      have : 0 ≤ (j : ℝ) * dy := by positivity
      linarith
    have hdj_le : dj ≤ d := by
      have h_le : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj_lt
      calc dj ≤ c + (n : ℝ) * dy := by dsimp only [dj]; gcongr
        _ = d := by dsimp only [dy]; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'; field_simp [hn_ne]; ring
    have h_diff_x : bi - ai = dx := by dsimp only [ai, bi]; push_cast; ring
    have h_diff_y : dj - cj = dy := by dsimp only [cj, dj]; push_cast; ring
    have hab_i : ai ≤ bi := by linarith
    have hcd_j : cj ≤ dj := by linarith
    have h_sub_R : Icc ai bi ×ℂ Icc cj dj ⊆ R := fun z hz =>
      ⟨⟨le_trans hai_ge hz.1.1, le_trans hz.1.2 hbi_le⟩,
        ⟨le_trans hcj_ge hz.2.1, le_trans hz.2.2 hdj_le⟩⟩
    have h_sub_Ioo : Ioo ai bi ×ℂ Ioo cj dj \ Ω ⊆ Ioo a b ×ℂ Ioo c d \ Ω := fun z hz =>
      ⟨⟨⟨lt_of_le_of_lt hai_ge hz.1.1.1, lt_of_lt_of_le hz.1.1.2 hbi_le⟩,
        ⟨lt_of_le_of_lt hcj_ge hz.1.2.1, lt_of_lt_of_le hz.1.2.2 hdj_le⟩⟩, hz.2⟩
    have h_E_eq : E ∩ (Icc ai bi ×ℂ Icc cj dj) = Ω ∩ (Icc ai bi ×ℂ Icc cj dj) := by
      ext z
      exact ⟨fun ⟨hzE, hzR⟩ => ⟨hzE.2, hzR⟩, fun ⟨hzΩ, hzR⟩ => ⟨⟨h_sub_R hzR, hzΩ⟩, hzR⟩⟩
    have hai_lt : ai < bi := by linarith
    have hcj_lt : cj < dj := by linarith
    have h_cb := rectBoundaryIntegral_cell_bound hδ_pos ht_pos ht_lt hai_lt hcj_lt
      (by linarith [hdx_le]) (by linarith [hdy_le]) (by linarith [h_aspect_x])
      (by linarith [h_aspect_y]) hU hf_cont (h_sub_R.trans hRU) (hd.mono h_sub_Ioo)
      h_E_eq hΩ_closed (inter_subset_left.trans hRU) hg_lip hfg hfx hfy
      (fun z hz => hCR z (hRU hz.1)) hfx_K hfy_K (fun w hw h hh =>
        h_approx w ⟨h_sub_R hw.1, hw.2⟩ h hh)
    simpa only [h_diff_x, h_diff_y] using h_cb
  let active : Finset (ℕ × ℕ) :=
    (Finset.range m ×ˢ Finset.range n).filter fun p =>
      ((Icc (a + (p.1 : ℝ) * dx) (a + ((p.1 + 1 : ℕ) : ℝ) * dx) ×ℂ
        Icc (c + (p.2 : ℝ) * dy) (c + ((p.2 + 1 : ℕ) : ℝ) * dy)) ∩ E).Nonempty
  have h_disj : Set.PairwiseDisjoint (active : Set (ℕ × ℕ)) fun p => cell p \ E' := by
    rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hx1, _⟩ ⟨hx2, _⟩
    have h_ne_pair : i₁ ≠ i₂ ∨ j₁ ≠ j₂ := by
      by_contra h_eq
      push Not at h_eq
      exact hne (Prod.ext h_eq.1 h_eq.2)
    rcases h_ne_pair with hi_ne | hj_ne
    · rcases lt_or_gt_of_ne hi_ne with hlt | hlt
      · have hle : ((i₁ + 1 : ℕ) : ℝ) ≤ i₂ := by exact_mod_cast hlt
        have h_le' : a + ((i₁ + 1 : ℕ) : ℝ) * dx ≤ a + (i₂ : ℝ) * dx := by gcongr
        linarith [hx1.1.2, hx2.1.1]
      · have hle : ((i₂ + 1 : ℕ) : ℝ) ≤ i₁ := by exact_mod_cast hlt
        have h_le' : a + ((i₂ + 1 : ℕ) : ℝ) * dx ≤ a + (i₁ : ℝ) * dx := by gcongr
        linarith [hx2.1.2, hx1.1.1]
    · rcases lt_or_gt_of_ne hj_ne with hlt | hlt
      · have hle : ((j₁ + 1 : ℕ) : ℝ) ≤ j₂ := by exact_mod_cast hlt
        have h_le' : c + ((j₁ + 1 : ℕ) : ℝ) * dy ≤ c + (j₂ : ℝ) * dy := by gcongr
        linarith [hx1.2.2, hx2.2.1]
      · have hle : ((j₂ + 1 : ℕ) : ℝ) ≤ j₁ := by exact_mod_cast hlt
        have h_le' : c + ((j₂ + 1 : ℕ) : ℝ) * dy ≤ c + (j₁ : ℝ) * dy := by gcongr
        linarith [hx2.2.2, hx1.2.1]
  have h_sub_Em : ∀ p ∈ active, cell p \ E' ⊆ E'_m k₀ \ E' := by
    rintro ⟨i, j⟩ hp ⟨x, y⟩ ⟨hxy_cell, hxy_nE⟩
    refine ⟨⟨?_, ?_⟩, hxy_nE⟩
    · have hp_mem := (Finset.mem_filter.mp hp).1
      have hi_lt : i < m := Finset.mem_range.mp (Finset.mem_product.mp hp_mem).1
      have hj_lt : j < n := Finset.mem_range.mp (Finset.mem_product.mp hp_mem).2
      have hbi_le : a + ((i + 1 : ℕ) : ℝ) * dx ≤ b := by
        have h_le : ((i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hi_lt
        calc a + ((i + 1 : ℕ) : ℝ) * dx ≤ a + (m : ℝ) * dx := by gcongr
          _ = b := by dsimp only [dx]; have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'; field_simp [hm_ne]; ring
      have hdj_le : c + ((j + 1 : ℕ) : ℝ) * dy ≤ d := by
        have h_le : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj_lt
        calc c + ((j + 1 : ℕ) : ℝ) * dy ≤ c + (n : ℝ) * dy := by gcongr
          _ = d := by dsimp only [dy]; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'; field_simp [hn_ne]; ring
      have h0x : 0 ≤ (i : ℝ) * dx := by positivity
      have h0y : 0 ≤ (j : ℝ) * dy := by positivity
      exact ⟨⟨by linarith [hxy_cell.1.1], le_trans hxy_cell.1.2 hbi_le⟩,
        ⟨by linarith [hxy_cell.2.1], le_trans hxy_cell.2.2 hdj_le⟩⟩
    · obtain ⟨w, hw_cell, hwE⟩ := (Finset.mem_filter.mp hp).2
      have hwE' : (w.re, w.im) ∈ E' := by simpa [E', Complex.re_add_im w] using hwE
      have h_dist_le : dist (x, y) (w.re, w.im) ≤ dx + dy := by
        have h_len_x : a + ((i + 1 : ℕ) : ℝ) * dx = a + (i : ℝ) * dx + dx := by push_cast; ring
        have h_len_y : c + ((j + 1 : ℕ) : ℝ) * dy = c + (j : ℝ) * dy + dy := by push_cast; ring
        have h1 : dist x w.re ≤ dx := by
          rw [Real.dist_eq, abs_sub_le_iff]
          constructor <;> linarith [hxy_cell.1.1.le, hxy_cell.1.2, hw_cell.1.1, hw_cell.1.2, h_len_x]
        have h2 : dist y w.im ≤ dy := by
          rw [Real.dist_eq, abs_sub_le_iff]
          constructor <;> linarith [hxy_cell.2.1.le, hxy_cell.2.2, hw_cell.2.1, hw_cell.2.2, h_len_y]
        calc dist (x, y) (w.re, w.im)
            = max (dist x w.re) (dist y w.im) := Prod.dist_eq
          _ ≤ max dx dy := max_le_max h1 h2
          _ ≤ dx + dy := max_le (le_add_of_nonneg_right hdy_pos.le)
              (le_add_of_nonneg_left hdx_pos.le)
      have h_dxdy : dx + dy ≤ 2 * s_min / ((k₀ : ℝ) + 1) := by
        calc dx + dy ≤ s + s := add_le_add hdx_le_s hdy_le_s
          _ = 2 * s_min / ((k₀ : ℝ) + 1) := by dsimp only [s]; ring
      exact (Metric.infDist_le_dist_of_mem hwE').trans (h_dist_le.trans h_dxdy)
  have h_sum_vol : ∑ p ∈ active, (volume (cell p \ E')).toReal ≤ (volume (E'_m k₀ \ E')).toReal := by
    have h_meas_cell : ∀ p, MeasurableSet (cell p \ E') := fun p =>
      (measurableSet_Ioc.prod measurableSet_Ioc).diff hE'_meas
    have h_fin_Em : volume (E'_m k₀ \ E') ≠ ⊤ := ne_of_lt
      ((MeasureTheory.measure_mono (sdiff_subset.trans inter_subset_left)).trans_lt
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
    have h_bi : volume (⋃ p ∈ active, cell p \ E') = ∑ p ∈ active, volume (cell p \ E') :=
      MeasureTheory.measure_biUnion_finset h_disj fun p _ => h_meas_cell p
    have h_le_enn : ∑ p ∈ active, volume (cell p \ E') ≤ volume (E'_m k₀ \ E') := by
      rw [← h_bi]
      exact MeasureTheory.measure_mono (Set.iUnion₂_subset h_sub_Em)
    rw [← ENNReal.toReal_sum fun p hp => ne_of_lt
      (lt_of_le_of_lt (MeasureTheory.measure_mono (h_sub_Em p hp)) h_fin_Em.lt_top)]
    exact ENNReal.toReal_mono h_fin_Em h_le_enn
  have h_total_bd : ‖∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      rectBoundaryIntegral f (a + (i : ℝ) * dx) (a + ((i + 1 : ℕ) : ℝ) * dx)
        (c + (j : ℝ) * dy) (c + ((j + 1 : ℕ) : ℝ) * dy)‖ ≤ ε := by
    calc ‖∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, _‖
        ≤ ∑ i ∈ Finset.range m, ‖∑ j ∈ Finset.range n, _‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, ‖_‖ :=
          Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
          (if ((Icc (a + (i : ℝ) * dx) (a + ((i + 1 : ℕ) : ℝ) * dx) ×ℂ
              Icc (c + (j : ℝ) * dy) (c + ((j + 1 : ℕ) : ℝ) * dy)) ∩ E).Nonempty then
            (14 * ((N : ℝ) + 1) / η) * (volume (cell (i, j) \ E')).toReal +
              (64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * dx * dy
          else 0) := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h_cell_bd i hi j hj
      _ = ∑ p ∈ active, ((14 * ((N : ℝ) + 1) / η) * (volume (cell p \ E')).toReal +
            (64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * dx * dy) := by
          rw [← Finset.sum_product']
          symm
          exact Finset.sum_filter _ _
      _ ≤ ∑ p ∈ active, (14 * ((N : ℝ) + 1) / η) * (volume (cell p \ E')).toReal +
            ∑ _p ∈ Finset.range m ×ˢ Finset.range n,
              (64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * dx * dy := by
          rw [Finset.sum_add_distrib]
          exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
            (s := active) (t := Finset.range m ×ˢ Finset.range n)
            (Finset.filter_subset _ _) fun _ _ _ => by positivity) _
      _ = (14 * ((N : ℝ) + 1) / η) * ∑ p ∈ active, (volume (cell p \ E')).toReal +
            (m : ℝ) * (n : ℝ) * ((64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * dx * dy) := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_product, Finset.card_range,
            Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ (14 * ((N : ℝ) + 1) / η) * (volume (E'_m k₀ \ E')).toReal + C_t * t := by
          have h_area : (m : ℝ) * (n : ℝ) * dx * dy = (b - a) * (d - c) := by
            dsimp only [dx, dy]
            have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
            field_simp [hm_ne, hn_ne]
          have h_mn : (m : ℝ) * (n : ℝ) * ((64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * dx * dy) =
              C_t * t := by
            dsimp only [C_t]
            calc (m : ℝ) * (n : ℝ) * ((64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * dx * dy)
                = (64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * ((m : ℝ) * (n : ℝ) * dx * dy) := by ring
              _ = (64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * t * ((b - a) * (d - c)) := by rw [h_area]
              _ = (64 * ((N : ℝ) + 1) + 12 * (K : ℝ)) * (b - a) * (d - c) * t := by ring
          rw [h_mn]
          gcongr
      _ ≤ ε / 2 + ε / 4 := add_le_add hk₀_vol ht_bd
      _ ≤ ε := by linarith
  exact h_total_bd

end LipschitzRectBoundary

section LoomanMenchoffTheorem

/-- **Looman-Menchoff theorem**: if `U ⊆ ℂ` is open and `f : ℂ → ℂ` is continuous on `U`,
has partial derivatives `fx` and `fy` at every point of `U`, and satisfies the Cauchy-Riemann
equation `fy z = I * fx z` everywhere on `U`, then `f` is holomorphic on `U`. -/
theorem looman_menchoff {U : Set ℂ} (hU : IsOpen U) {f fx fy : ℂ → ℂ}
    (hf_cont : ContinuousOn f U)
    (hfx : ∀ z ∈ U, HasDerivAt (fun x : ℝ => f (x + z.im * I)) (fx z) z.re)
    (hfy : ∀ z ∈ U, HasDerivAt (fun y : ℝ => f (z.re + y * I)) (fy z) z.im)
    (hCR : ∀ z ∈ U, fy z = I * fx z) :
    DifferentiableOn ℂ f U := by
  let V : Set ℂ := {z ∈ U | ∃ r > 0, ball z r ⊆ U ∧ DifferentiableOn ℂ f (ball z r)}
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, r, hr, hrU, hdiff⟩
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z hr) fun w hw => ?_
    refine ⟨hrU hw, r - dist w z, sub_pos.mpr (mem_ball.mp hw),
      (ball_subset_ball' (by linarith)).trans hrU,
      hdiff.mono (ball_subset_ball' (by linarith))⟩
  have hf_diff_V : DifferentiableOn ℂ f V := by
    rintro z ⟨hzU, r, hr, hrU, hdiff⟩
    exact ((hdiff z (mem_ball_self hr)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt
  let Ω : Set ℂ := U \ V
  by_cases hΩ_empty : Ω = ∅
  · have hUV : U ⊆ V := fun z hz => by
      by_contra hzV
      have h_mem : z ∈ Ω := ⟨hz, hzV⟩
      rw [hΩ_empty] at h_mem
      exact h_mem
    exact hf_diff_V.mono hUV
  · exfalso
    have hΩ_gdelta : IsGδ Ω := hU.isGδ.inter hV_open.isClosed_compl.isGδ
    have : BaireSpace Ω := hΩ_gdelta.baireSpace_of_t2Space_locallyCompactSpace
    have : Nonempty Ω := (Set.ne_empty_iff_nonempty.mp hΩ_empty).to_subtype
    -- Helper: closedness in `Ω` of uniform difference-quotient bounds.
    have h_closed_approx : ∀ (c₀ : ℂ) (ε δ : ℝ),
        IsClosed {z : Ω | ∀ h : ℝ, |h| ≤ δ →
          ((z : ℂ) + h ∈ U → ‖f ((z : ℂ) + h) - f (z : ℂ) - h * c₀‖ ≤ ε * |h|) ∧
          ((z : ℂ) + h * I ∈ U → ‖f ((z : ℂ) + h * I) - f (z : ℂ) - (h * I) * c₀‖ ≤ ε * |h|)} := by
      intro c₀ ε δ
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_and_or, not_le] at hz
      rcases hz with ⟨h, hh, h_or⟩
      rcases h_or with ⟨hzU, hz_gt⟩ | ⟨hzU, hz_gt⟩
      · have hz_nhds : {w : Ω | (w : ℂ) + h ∈ U} ∈ 𝓝 z :=
          (hU.preimage (continuous_subtypeVal.add continuous_const)).mem_nhds hzU
        have h_cont_diff : ContinuousAt
            (fun w : Ω => ‖f ((w : ℂ) + h) - f (w : ℂ) - h * c₀‖) z := by
          have hc1 : ContinuousAt (fun w : Ω => f ((w : ℂ) + h)) z :=
            ((hf_cont ((z : ℂ) + h) hzU).continuousAt (hU.mem_nhds hzU)).comp
              (f := fun w : Ω => (w : ℂ) + h)
              (continuous_subtypeVal.add continuous_const).continuousAt
          have hc2 : ContinuousAt (fun w : Ω => f (w : ℂ)) z :=
            ((hf_cont (z : ℂ) z.2.1).continuousAt (hU.mem_nhds z.2.1)).comp
              continuous_subtypeVal.continuousAt
          exact ((hc1.sub hc2).sub continuousAt_const).norm
        have h_gt_nhds : {w : Ω | ε * |h| < ‖f ((w : ℂ) + h) - f (w : ℂ) - h * c₀‖} ∈ 𝓝 z :=
          h_cont_diff.eventually (lt_mem_nhds hz_gt)
        refine Filter.mem_of_superset (Filter.inter_mem hz_nhds h_gt_nhds) fun w ⟨hwU, hw_gt⟩ => ?_
        simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_and_or, not_le]
        exact ⟨h, hh, Or.inl ⟨hwU, hw_gt⟩⟩
      · have hz_nhds : {w : Ω | (w : ℂ) + h * I ∈ U} ∈ 𝓝 z :=
          (hU.preimage (continuous_subtypeVal.add continuous_const)).mem_nhds hzU
        have h_cont_diff : ContinuousAt
            (fun w : Ω => ‖f ((w : ℂ) + h * I) - f (w : ℂ) - (h * I) * c₀‖) z := by
          have hc1 : ContinuousAt (fun w : Ω => f ((w : ℂ) + h * I)) z :=
            ((hf_cont ((z : ℂ) + h * I) hzU).continuousAt (hU.mem_nhds hzU)).comp
              (f := fun w : Ω => (w : ℂ) + h * I)
              (continuous_subtypeVal.add continuous_const).continuousAt
          have hc2 : ContinuousAt (fun w : Ω => f (w : ℂ)) z :=
            ((hf_cont (z : ℂ) z.2.1).continuousAt (hU.mem_nhds z.2.1)).comp
              continuous_subtypeVal.continuousAt
          exact ((hc1.sub hc2).sub continuousAt_const).norm
        have h_gt_nhds : {w : Ω | ε * |h| < ‖f ((w : ℂ) + h * I) - f (w : ℂ) - (h * I) * c₀‖} ∈ 𝓝 z :=
          h_cont_diff.eventually (lt_mem_nhds hz_gt)
        refine Filter.mem_of_superset (Filter.inter_mem hz_nhds h_gt_nhds) fun w ⟨hwU, hw_gt⟩ => ?_
        simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_and_or, not_le]
        exact ⟨h, hh, Or.inr ⟨hwU, hw_gt⟩⟩
    -- First Baire step: bound `‖fx z‖ ≤ N + 1` on a nonempty open subset of `Ω`.
    let F : ℕ → Set Ω := fun N =>
      {z : Ω | ∀ h : ℝ, |h| ≤ 1 / ((N : ℝ) + 1) →
        ((z : ℂ) + h ∈ U → ‖f ((z : ℂ) + h) - f (z : ℂ) - h * 0‖ ≤ ((N : ℝ) + 1) * |h|) ∧
        ((z : ℂ) + h * I ∈ U → ‖f ((z : ℂ) + h * I) - f (z : ℂ) - (h * I) * 0‖ ≤ ((N : ℝ) + 1) * |h|)}
    have hF_closed : ∀ N, IsClosed (F N) := fun N => h_closed_approx 0 ((N : ℝ) + 1) (1 / ((N : ℝ) + 1))
    have hF_cover : ⋃ N : ℕ, F N = univ := by
      ext z
      simp only [mem_iUnion, mem_univ, iff_true]
      have hx_ev : ∀ᶠ h : ℝ in 𝓝 0, ‖f ((z : ℂ) + h) - f (z : ℂ)‖ ≤ (‖fx (z : ℂ)‖ + 1) * |h| := by
        have h_o := hasDerivAt_iff_isLittleO_nhds_zero.mp (hfx (z : ℂ) z.2.1)
        rw [Asymptotics.isLittleO_iff] at h_o
        filter_upwards [h_o zero_lt_one] with h hh
        have h_eq1 : ((z : ℂ).re + h : ℝ) + (z : ℂ).im * I = (z : ℂ) + h := by
          apply Complex.ext <;> simp
        have h_eq2 : ((z : ℂ).re : ℂ) + (z : ℂ).im * I = (z : ℂ) := Complex.re_add_im (z : ℂ)
        rw [h_eq1, h_eq2, Complex.real_smul] at hh
        have h_tri := norm_le_norm_sub_add (f ((z : ℂ) + h) - f (z : ℂ)) ((h : ℂ) * fx (z : ℂ))
        have h_mul : ‖(h : ℂ) * fx (z : ℂ)‖ = |h| * ‖fx (z : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [Real.norm_eq_abs, one_mul] at hh
        nlinarith [norm_nonneg (f ((z : ℂ) + h) - f (z : ℂ))]
      have hy_ev : ∀ᶠ h : ℝ in 𝓝 0, ‖f ((z : ℂ) + h * I) - f (z : ℂ)‖ ≤ (‖fy (z : ℂ)‖ + 1) * |h| := by
        have h_o := hasDerivAt_iff_isLittleO_nhds_zero.mp (hfy (z : ℂ) z.2.1)
        rw [Asymptotics.isLittleO_iff] at h_o
        filter_upwards [h_o zero_lt_one] with h hh
        have h_eq1 : ((z : ℂ).re : ℂ) + ((z : ℂ).im + h : ℝ) * I = (z : ℂ) + h * I := by
          apply Complex.ext <;> simp
        have h_eq2 : ((z : ℂ).re : ℂ) + (z : ℂ).im * I = (z : ℂ) := Complex.re_add_im (z : ℂ)
        rw [h_eq1, h_eq2, Complex.real_smul] at hh
        have h_tri := norm_le_norm_sub_add (f ((z : ℂ) + h * I) - f (z : ℂ)) ((h : ℂ) * fy (z : ℂ))
        have h_mul : ‖(h : ℂ) * fy (z : ℂ)‖ = |h| * ‖fy (z : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [Real.norm_eq_abs, one_mul] at hh
        nlinarith [norm_nonneg (f ((z : ℂ) + h * I) - f (z : ℂ))]
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hx_ev.and hy_ev)
      obtain ⟨N, hN⟩ := exists_nat_gt (max (max (‖fx (z : ℂ)‖ + 1) (‖fy (z : ℂ)‖ + 1)) (1 / δ))
      refine ⟨N, fun h hh => ?_⟩
      have hN1 : ‖fx (z : ℂ)‖ + 1 ≤ (N : ℝ) + 1 := by
        have h_le : ‖fx (z : ℂ)‖ + 1 ≤ (N : ℝ) :=
          le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN.le
        exact h_le.trans (le_add_of_nonneg_right zero_le_one)
      have hN2 : ‖fy (z : ℂ)‖ + 1 ≤ (N : ℝ) + 1 := by
        have h_le : ‖fy (z : ℂ)‖ + 1 ≤ (N : ℝ) :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN.le
        exact h_le.trans (le_add_of_nonneg_right zero_le_one)
      have hh_ball : h ∈ ball (0 : ℝ) δ := by
        rw [mem_ball, Real.dist_eq, sub_zero]
        have h_inv_lt : 1 / ((N : ℝ) + 1) < δ := by
          have h1 : 1 / δ < (N : ℝ) + 1 :=
            lt_of_le_of_lt (le_max_right _ _) (lt_trans hN (lt_add_one (N : ℝ)))
          exact (one_div_lt hδ_pos (by positivity)).mp h1
        exact lt_of_le_of_lt hh h_inv_lt
      have h_pair := hδ_sub hh_ball
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simpa using h_pair.1.trans (mul_le_mul_of_nonneg_right hN1 (abs_nonneg h))
      · simpa using h_pair.2.trans (mul_le_mul_of_nonneg_right hN2 (abs_nonneg h))
    obtain ⟨N, z₀, hz₀_int⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
    have h_nhds_FN : F N ∈ 𝓝 z₀ := mem_interior_iff_mem_nhds.mp hz₀_int
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at h_nhds_FN
    obtain ⟨t_nhds, ht_nhds, ht_sub⟩ := h_nhds_FN
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp ht_nhds
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds z₀.2.1)
    let r₀ : ℝ := min (min r₁ (r₂ / 4)) (1 / (4 * ((N : ℝ) + 1)))
    have hr₀_pos : 0 < r₀ := lt_min (lt_min hr₁_pos (by positivity)) (by positivity)
    have hr₀_r₁ : r₀ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hr₀_r₂ : 3 * r₀ < r₂ := by
      have h1 : r₀ ≤ r₂ / 4 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hr₀_N : 2 * r₀ ≤ 1 / ((N : ℝ) + 1) := by
      have h1 : r₀ ≤ 1 / (4 * ((N : ℝ) + 1)) := min_le_right _ _
      calc 2 * r₀ ≤ 2 * (1 / (4 * ((N : ℝ) + 1))) := by gcongr
        _ = 1 / (2 * ((N : ℝ) + 1)) := by field_simp; ring
        _ ≤ 1 / ((N : ℝ) + 1) := by gcongr; linarith
    have h_ball_U : ball (z₀ : ℂ) (3 * r₀) ⊆ U :=
      (ball_subset_ball hr₀_r₂.le).trans hr₂_sub
    have h_ball_r₀_U : ball (z₀ : ℂ) r₀ ⊆ U :=
      (ball_subset_ball (by linarith)).trans h_ball_U
    have h_approx_ball : ∀ w ∈ ball (z₀ : ℂ) r₀ ∩ Ω, ∀ h : ℝ, |h| ≤ 2 * r₀ →
        ‖f (w + h) - f w‖ ≤ ((N : ℝ) + 1) * |h| ∧
        ‖f (w + h * I) - f w‖ ≤ ((N : ℝ) + 1) * |h| := by
      intro w hw h hh
      have hw_FN := @ht_sub ⟨w, hw.2⟩ (hr₁_sub (ball_subset_ball hr₀_r₁ hw.1))
      have hh_N : |h| ≤ 1 / ((N : ℝ) + 1) := hh.trans hr₀_N
      have hw_h_U : w + h ∈ U := by
        refine h_ball_U ?_
        rw [mem_ball]
        calc dist (w + h) (z₀ : ℂ) ≤ dist (w + h) w + dist w (z₀ : ℂ) := dist_triangle _ _ _
          _ = |h| + dist w (z₀ : ℂ) := by
              rw [Complex.dist_eq, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
          _ < 2 * r₀ + r₀ := add_lt_add_of_le_of_lt hh (mem_ball.mp hw.1)
          _ = 3 * r₀ := by ring
      have hw_hI_U : w + h * I ∈ U := by
        refine h_ball_U ?_
        rw [mem_ball]
        calc dist (w + h * I) (z₀ : ℂ) ≤ dist (w + h * I) w + dist w (z₀ : ℂ) := dist_triangle _ _ _
          _ = |h| + dist w (z₀ : ℂ) := by
              rw [Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs]
          _ < 2 * r₀ + r₀ := add_lt_add_of_le_of_lt hh (mem_ball.mp hw.1)
          _ = 3 * r₀ := by ring
      have h_pair := hw_FN h hh_N
      exact ⟨by simpa using h_pair.1 hw_h_U, by simpa using h_pair.2 hw_hI_U⟩
    have hfx_bd_ball : ∀ w ∈ ball (z₀ : ℂ) r₀ ∩ Ω, ‖fx w‖ ≤ (N : ℝ) + 1 := by
      intro w hw
      have h_inv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun k => one_div_ne_zero (by positivity)⟩
      have h_has := hfx w (h_ball_r₀_U hw.1)
      have h_tend : Tendsto (fun k : ℕ =>
          ‖(1 / ((k : ℝ) + 1))⁻¹ • (f (w + (1 / ((k : ℝ) + 1) : ℝ)) - f w)‖)
          atTop (𝓝 ‖fx w‖) := by
        refine ContinuousAt.tendsto (continuous_norm.continuousAt) |>.comp ?_
        refine (h_has.tendsto_slope_zero.comp h_inv).congr fun k => ?_
        simp only [Function.comp_apply]
        have h_eq1 : ((w.re + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) + (w.im : ℂ) * I =
            w + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) := by apply Complex.ext <;> simp
        have h_eq2 : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
        rw [h_eq1, h_eq2]
      refine le_of_tendsto h_tend ?_
      have h_ev : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / ((k : ℝ) + 1) ≤ 2 * r₀ :=
        tendsto_one_div_add_atTop_nhds_zero_nat (ge_mem_nhds (by positivity : (0 : ℝ) < 2 * r₀))
      filter_upwards [h_ev] with k hk
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have h_ap := (h_approx_ball w hw (1 / ((k : ℝ) + 1)) (by rwa [abs_of_pos hk_pos])).1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk_pos]
      calc (1 / ((k : ℝ) + 1))⁻¹ * ‖f (w + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) - f w‖
          ≤ (1 / ((k : ℝ) + 1))⁻¹ * (((N : ℝ) + 1) * |1 / ((k : ℝ) + 1)|) :=
            mul_le_mul_of_nonneg_left h_ap (by positivity)
        _ = (N : ℝ) + 1 := by
            rw [abs_of_pos hk_pos]; field_simp [hk_pos.ne']
    have hfy_bd_ball : ∀ w ∈ ball (z₀ : ℂ) r₀ ∩ Ω, ‖fy w‖ ≤ (N : ℝ) + 1 := by
      intro w hw
      rw [hCR w (h_ball_r₀_U hw.1), norm_mul, Complex.norm_I, one_mul]
      exact hfx_bd_ball w hw
    have h_cons : Complex.IsConservativeOn f (ball (z₀ : ℂ) r₀) := by
      intro z₁ z₂ h_rect
      let a' : ℝ := min z₁.re z₂.re
      let b' : ℝ := max z₁.re z₂.re
      let c' : ℝ := min z₁.im z₂.im
      let d' : ℝ := max z₁.im z₂.im
      have ha'b' : a' ≤ b' := min_le_max
      have hc'd' : c' ≤ d' := min_le_max
      have hR_ball : Icc a' b' ×ℂ Icc c' d' ⊆ ball (z₀ : ℂ) r₀ := by
        simpa only [Complex.Rectangle, uIcc] using h_rect
      have h_sx : b' - a' ≤ 2 * r₀ := by
        rcases eq_or_lt_of_le ha'b' with h_eq | _
        · linarith
        · have hz1 : (a' : ℂ) + c' * I ∈ ball (z₀ : ℂ) r₀ :=
            hR_ball ⟨by simp [ha'b'], by simp [hc'd']⟩
          have hz2 : (b' : ℂ) + c' * I ∈ ball (z₀ : ℂ) r₀ :=
            hR_ball ⟨by simp [ha'b'], by simp [hc'd']⟩
          have h_dist : dist ((b' : ℂ) + c' * I) ((a' : ℂ) + c' * I) < 2 * r₀ := by
            calc dist ((b' : ℂ) + c' * I) ((a' : ℂ) + c' * I)
                ≤ dist ((b' : ℂ) + c' * I) (z₀ : ℂ) + dist (z₀ : ℂ) ((a' : ℂ) + c' * I) :=
                  dist_triangle _ _ _
              _ < r₀ + r₀ := add_lt_add (mem_ball.mp hz2) (by rw [dist_comm]; exact mem_ball.mp hz1)
              _ = 2 * r₀ := by ring
          have h_sub : ((b' : ℂ) + c' * I) - ((a' : ℂ) + c' * I) = ((b' - a' : ℝ) : ℂ) := by
            push_cast; ring
          rw [Complex.dist_eq, h_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ha'b')] at h_dist
          exact h_dist.le
      have h_sy : d' - c' ≤ 2 * r₀ := by
        rcases eq_or_lt_of_le hc'd' with h_eq | _
        · linarith
        · have hz1 : (a' : ℂ) + c' * I ∈ ball (z₀ : ℂ) r₀ :=
            hR_ball ⟨by simp [ha'b'], by simp [hc'd']⟩
          have hz2 : (a' : ℂ) + d' * I ∈ ball (z₀ : ℂ) r₀ :=
            hR_ball ⟨by simp [ha'b'], by simp [hc'd']⟩
          have h_dist : dist ((a' : ℂ) + d' * I) ((a' : ℂ) + c' * I) < 2 * r₀ := by
            calc dist ((a' : ℂ) + d' * I) ((a' : ℂ) + c' * I)
                ≤ dist ((a' : ℂ) + d' * I) (z₀ : ℂ) + dist (z₀ : ℂ) ((a' : ℂ) + c' * I) :=
                  dist_triangle _ _ _
              _ < r₀ + r₀ := add_lt_add (mem_ball.mp hz2) (by rw [dist_comm]; exact mem_ball.mp hz1)
              _ = 2 * r₀ := by ring
          have h_sub : ((a' : ℂ) + d' * I) - ((a' : ℂ) + c' * I) = ((d' - c' : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [Complex.dist_eq, h_sub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc'd')] at h_dist
          exact h_dist.le
      have h_zero : rectBoundaryIntegral f a' b' c' d' = 0 := by
        refine rectBoundaryIntegral_eq_zero_of_lipschitzOn ha'b' hc'd' (by positivity) hr₀_N
          h_sx h_sy (hR_ball.trans h_ball_r₀_U) hU hf_cont
          (hf_diff_V.mono fun z ⟨hz_ioo, hzΩ⟩ => by
            have hzR : z ∈ ball (z₀ : ℂ) r₀ := hR_ball ⟨Ioo_subset_Icc_self hz_ioo.1, Ioo_subset_Icc_self hz_ioo.2⟩
            have hzU : z ∈ U := h_ball_r₀_U hzR
            by_contra hzV
            exact hzΩ ⟨hzU, hzV⟩)
          (by
            have h_eq_inter : (Icc a' b' ×ℂ Icc c' d') ∩ Ω =
                (Icc a' b' ×ℂ Icc c' d') ∩ Vᶜ := by
              ext z
              exact ⟨fun ⟨hzR, hzΩ⟩ => ⟨hzR, hzΩ.2⟩,
                fun ⟨hzR, hznV⟩ => ⟨hzR, ⟨h_ball_r₀_U (hR_ball hzR), hznV⟩⟩⟩
            rw [h_eq_inter]
            exact (isClosed_Icc.reProdIm isClosed_Icc).inter hV_open.isClosed_compl)
          hfx hfy hCR
          (fun w ⟨hwR, hwΩ⟩ h hh => h_approx_ball w ⟨hR_ball hwR, hwΩ⟩ h hh)
          (fun w ⟨hwR, hwΩ⟩ => hfx_bd_ball w ⟨hR_ball hwR, hwΩ⟩)
          (fun w ⟨hwR, hwΩ⟩ => hfy_bd_ball w ⟨hR_ball hwR, hwΩ⟩)
      -- Deduce `rectBoundaryIntegral f z₁.re z₂.re z₁.im z₂.im = 0` from `h_zero`.
      have h_eq_sign : rectBoundaryIntegral f z₁.re z₂.re z₁.im z₂.im = 0 := by
        dsimp only [rectBoundaryIntegral] at h_zero ⊢
        rcases le_total z₁.re z₂.re with hx_le | hx_le <;> rcases le_total z₁.im z₂.im with hy_le | hy_le
        · simp only [a', b', c', d', min_eq_left hx_le, max_eq_right hx_le,
            min_eq_left hy_le, max_eq_right hy_le] at h_zero
          exact h_zero
        · simp only [a', b', c', d', min_eq_left hx_le, max_eq_right hx_le,
            min_eq_right hy_le, max_eq_left hy_le] at h_zero
          rw [intervalIntegral.integral_symm z₁.im z₂.im,
            intervalIntegral.integral_symm z₁.im z₂.im] at h_zero
          simp only [smul_eq_mul, mul_neg] at h_zero
          linear_combination -h_zero
        · simp only [a', b', c', d', min_eq_right hx_le, max_eq_left hx_le,
            min_eq_left hy_le, max_eq_right hy_le] at h_zero
          rw [intervalIntegral.integral_symm z₁.re z₂.re,
            intervalIntegral.integral_symm z₁.re z₂.re] at h_zero
          linear_combination -h_zero
        · simp only [a', b', c', d', min_eq_right hx_le, max_eq_left hx_le,
            min_eq_right hy_le, max_eq_left hy_le] at h_zero
          rw [intervalIntegral.integral_symm z₁.re z₂.re,
            intervalIntegral.integral_symm z₁.re z₂.re,
            intervalIntegral.integral_symm z₁.im z₂.im,
            intervalIntegral.integral_symm z₁.im z₂.im] at h_zero
          simp only [smul_eq_mul, mul_neg] at h_zero
          linear_combination h_zero
      dsimp only [Complex.wedgeIntegral]
      rw [intervalIntegral.integral_symm z₁.re z₂.re, intervalIntegral.integral_symm z₁.im z₂.im]
      simp only [smul_eq_mul]
      rw [show (∫ x in z₁.im..z₂.im, f (↑z₁.re + ↑x * I)) =
          ∫ y in z₁.im..z₂.im, f (↑z₁.re + ↑y * I) from rfl]
      dsimp only [rectBoundaryIntegral] at h_eq_sign
      simp only [smul_eq_mul] at h_eq_sign
      linear_combination h_eq_sign
    have hf_diff_ball : DifferentiableOn ℂ f (ball (z₀ : ℂ) r₀) :=
      (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_ball).mp
        ⟨h_cons, hf_cont.mono h_ball_r₀_U⟩
    exact z₀.2.2 ⟨z₀.2.1, r₀, hr₀_pos, h_ball_r₀_U, hf_diff_ball⟩

/-- **Looman-Menchoff theorem (real and imaginary parts)**: if `U ⊆ ℂ` is open and
`f : ℂ → ℂ` is continuous on `U` with real part `u = Re ∘ f` and imaginary part `v = Im ∘ f`
having partial derivatives everywhere on `U` satisfying the Cauchy-Riemann equations
`∂u/∂x = ∂v/∂y` and `∂u/∂y = -∂v/∂x` on `U`, then `f` is holomorphic on `U`. -/
theorem looman_menchoff_real_imag {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    {ux uy vx vy : ℂ → ℝ} (hf_cont : ContinuousOn f U)
    (hux : ∀ z ∈ U, HasDerivAt (fun x : ℝ => (f (x + z.im * I)).re) (ux z) z.re)
    (huy : ∀ z ∈ U, HasDerivAt (fun y : ℝ => (f (z.re + y * I)).re) (uy z) z.im)
    (hvx : ∀ z ∈ U, HasDerivAt (fun x : ℝ => (f (x + z.im * I)).im) (vx z) z.re)
    (hvy : ∀ z ∈ U, HasDerivAt (fun y : ℝ => (f (z.re + y * I)).im) (vy z) z.im)
    (hCR1 : ∀ z ∈ U, ux z = vy z) (hCR2 : ∀ z ∈ U, uy z = -vx z) :
    DifferentiableOn ℂ f U := by
  let fx : ℂ → ℂ := fun z => (ux z : ℂ) + (vx z : ℂ) * I
  let fy : ℂ → ℂ := fun z => (uy z : ℂ) + (vy z : ℂ) * I
  refine looman_menchoff hU hf_cont (fx := fx) (fy := fy) ?_ ?_ ?_
  · intro z hz
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.re (hux z hz))
    have h2 := ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I).hasFDerivAt.comp_hasDerivAt
      z.re (hvx z hz))
    simpa [fx, Complex.re_add_im] using (h1.add h2).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (Complex.re_add_im _).symm)
  · intro z hz
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.im (huy z hz))
    have h2 := ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I).hasFDerivAt.comp_hasDerivAt
      z.im (hvy z hz))
    simpa [fy, Complex.re_add_im] using (h1.add h2).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (Complex.re_add_im _).symm)
  · intro z hz
    dsimp only [fx, fy]
    rw [hCR1 z hz, hCR2 z hz]
    push_cast
    ring_nf
    simp [Complex.I_sq]

end LoomanMenchoffTheorem

end LoomanMenchoff
