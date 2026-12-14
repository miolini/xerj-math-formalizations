module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Edge-of-the-Wedge Theorem

This file formalizes the **edge-of-the-wedge theorem** and its core consequences in one and several
complex variables:

1. **1D Painleve / Edge-of-the-Wedge theorem** (`painleve_edge_of_the_wedge`,
   `edge_of_the_wedge_identity`):
   given two holomorphic functions `f_pos` on `{Im z > 0}` and `f_neg` on `{Im z < 0}` with
   matching continuous boundary values `b` on an open set `I ⊆ ℝ`, their glued extension
   `glue f_pos f_neg b` is holomorphic on `ℂ \ (ℝ \ I) = {z | z.im ≠ 0 ∨ z.re ∈ I}` via Morera's
   theorem (`Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn`). Consequently, if
   `b` vanishes on a nonempty open subset of `I` (and `I` is connected, or on each connected
   component), then `f_pos` and `f_neg` vanish identically.
2. **Schwarz reflection principle** (`schwarz_reflection_principle`):
   a holomorphic function `f` on `{Im z > 0}` with continuous real boundary values on an open
   subset `I ⊆ ℝ` extends holomorphically to `{z | z.im ≠ 0 ∨ z.re ∈ I}` by `z ↦ star (f (star z))`
   on `{Im z < 0}`.
3. **`n`-dimensional tube-domain diagonal-slice edge-of-the-wedge theorem**
   (`tube_diagonal_edge_of_the_wedge`):
   for holomorphic functions `f_pos, f_neg : (Fin n → ℂ) → ℂ` on opposite tube domains
   `ℝ^n + i C` and `ℝ^n - i C` (where `C ⊆ ℝ^n` is an open cone) with matching continuous boundary
   values on an open set `Ω ⊆ ℝ^n`, every complex line `ζ ↦ x₀ + ζ • y` (`x₀ ∈ Ω`, `y ∈ C`)
   admits a 1D holomorphic extension across `ζ ∈ ℝ` near `0`.
-/

public section

namespace EdgeOfTheWedge

open Complex Filter Topology Set
open scoped Interval

section OneDimensional

/-- The open domain `ℂ \ (ℝ \ I) = {z : ℂ | z.im ≠ 0 ∨ z.re ∈ I}` on which two functions on the
upper and lower half-planes with matching boundary values on `I` glue. -/
@[expose]
def gluedDomain (I : Set ℝ) : Set ℂ :=
  {z : ℂ | z.im ≠ 0 ∨ z.re ∈ I}

lemma isOpen_gluedDomain {I : Set ℝ} (hI : IsOpen I) : IsOpen (gluedDomain I) := by
  have h_eq : gluedDomain I =
      {z : ℂ | 0 < z.im} ∪ {z : ℂ | z.im < 0} ∪ {z : ℂ | z.re ∈ I} := by
    ext z
    simp only [gluedDomain, mem_union, mem_ofPred_eq, ne_iff_lt_or_gt]
    tauto
  rw [h_eq]
  refine ((isOpen_lt continuous_const Complex.continuous_im).union
    (isOpen_lt Complex.continuous_im continuous_const)).union ?_
  exact hI.preimage Complex.continuous_re

/-- The glued function taking `f_pos` on `{Im z > 0}`, `f_neg` on `{Im z < 0}`, and `b z.re` on
`ℝ`. -/
@[expose]
noncomputable def glue (f_pos f_neg : ℂ → ℂ) (b : ℝ → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.im then f_pos z else if z.im < 0 then f_neg z else b z.re

lemma glue_of_im_pos {f_pos f_neg : ℂ → ℂ} {b : ℝ → ℂ} {z : ℂ} (hz : 0 < z.im) :
    glue f_pos f_neg b z = f_pos z := by
  simp [glue, hz]

lemma glue_of_im_neg {f_pos f_neg : ℂ → ℂ} {b : ℝ → ℂ} {z : ℂ} (hz : z.im < 0) :
    glue f_pos f_neg b z = f_neg z := by
  simp [glue, hz, not_lt.mpr hz.le]

lemma glue_of_im_zero {f_pos f_neg : ℂ → ℂ} {b : ℝ → ℂ} {z : ℂ} (hz : z.im = 0) :
    glue f_pos f_neg b z = b z.re := by
  simp [glue, hz]

private lemma continuousOn_glue {I : Set ℝ} (hI : IsOpen I)
    {f_pos f_neg : ℂ → ℂ} {b : ℝ → ℂ}
    (hf_pos : DifferentiableOn ℂ f_pos {z : ℂ | 0 < z.im})
    (hf_neg : DifferentiableOn ℂ f_neg {z : ℂ | z.im < 0})
    (hb_cont : ContinuousOn b I)
    (h_pos_lim : ∀ x ∈ I, Tendsto f_pos (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (b x)))
    (h_neg_lim : ∀ x ∈ I, Tendsto f_neg (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (b x))) :
    ContinuousOn (glue f_pos f_neg b) (gluedDomain I) := by
  intro z₀ hz₀
  refine ContinuousWithinAt.mono ?_ (subset_univ _)
  rw [continuousWithinAt_univ]
  rcases lt_trichotomy z₀.im 0 with h_neg | h_zero | h_pos
  · have h_nhds : {z : ℂ | z.im < 0} ∈ 𝓝 z₀ :=
      (isOpen_lt Complex.continuous_im continuous_const).mem_nhds h_neg
    have h_eq : glue f_pos f_neg b =ᶠ[𝓝 z₀] f_neg := by
      filter_upwards [h_nhds] with z hz
      exact glue_of_im_neg hz
    exact ((hf_neg.continuousOn z₀ h_neg).continuousAt h_nhds).congr_of_eventuallyEq h_eq
  · have hz₀I : z₀.re ∈ I := by
      rcases hz₀ with h_ne | h_mem
      · exact (h_ne h_zero).elim
      · exact h_mem
    have hz₀_eq : (z₀.re : ℂ) = z₀ := by
      apply Complex.ext <;> simp [h_zero]
    rw [ContinuousAt, glue_of_im_zero h_zero, Metric.tendsto_nhds]
    intro ε hε
    have h_pos_ev : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] z₀, dist (f_pos z) (b z₀.re) < ε := by
      have hp := h_pos_lim z₀.re hz₀I
      rw [hz₀_eq, Metric.tendsto_nhds] at hp
      exact hp ε hε
    have h_neg_ev : ∀ᶠ z in 𝓝[{z : ℂ | z.im < 0}] z₀, dist (f_neg z) (b z₀.re) < ε := by
      have hn := h_neg_lim z₀.re hz₀I
      rw [hz₀_eq, Metric.tendsto_nhds] at hn
      exact hn ε hε
    have h_b_ev : ∀ᶠ x in 𝓝 z₀.re, dist (b x) (b z₀.re) < ε := by
      have hb := (hb_cont z₀.re hz₀I).continuousAt (hI.mem_nhds hz₀I)
      rw [ContinuousAt, Metric.tendsto_nhds] at hb
      exact hb ε hε
    rw [eventually_nhdsWithin_iff] at h_pos_ev h_neg_ev
    have h_re_ev : ∀ᶠ z : ℂ in 𝓝 z₀, dist (b z.re) (b z₀.re) < ε :=
      Complex.continuous_re.continuousAt.tendsto.eventually h_b_ev
    filter_upwards [h_pos_ev, h_neg_ev, h_re_ev] with z hzp hzn hzb
    rcases lt_trichotomy z.im 0 with hzm | hzz | hzp'
    · rw [glue_of_im_neg hzm]; exact hzn hzm
    · rw [glue_of_im_zero hzz]; exact hzb
    · rw [glue_of_im_pos hzp']; exact hzp hzp'
  · have h_nhds : {z : ℂ | 0 < z.im} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds h_pos
    have h_eq : glue f_pos f_neg b =ᶠ[𝓝 z₀] f_pos := by
      filter_upwards [h_nhds] with z hz
      exact glue_of_im_pos hz
    exact ((hf_pos.continuousOn z₀ h_pos).continuousAt h_nhds).congr_of_eventuallyEq h_eq

private lemma rect_boundary_zero_of_im_nonneg {I : Set ℝ}
    {f_pos f_neg : ℂ → ℂ} {b : ℝ → ℂ}
    (hf_pos : DifferentiableOn ℂ f_pos {z : ℂ | 0 < z.im})
    (h_cont : ContinuousOn (glue f_pos f_neg b) (gluedDomain I))
    {z w : ℂ} (hzw : Rectangle z w ⊆ gluedDomain I)
    (hz_im : 0 ≤ z.im) (hw_im : 0 ≤ w.im) :
    wedgeIntegral z w (glue f_pos f_neg b) = -wedgeIntegral w z (glue f_pos f_neg b) := by
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (glue f_pos f_neg b) z w (h_cont.mono hzw) ?_
  have h_sub : (Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)) ⊆
      {ζ : ℂ | 0 < ζ.im} := by
    intro ζ hζ
    have h_im_gt : min z.im w.im < ζ.im := hζ.2.1
    exact lt_of_le_of_lt (le_min hz_im hw_im) h_im_gt
  refine (hf_pos.mono h_sub).congr fun ζ hζ => glue_of_im_pos (h_sub hζ)

private lemma rect_boundary_zero_of_im_nonpos {I : Set ℝ}
    {f_pos f_neg : ℂ → ℂ} {b : ℝ → ℂ}
    (hf_neg : DifferentiableOn ℂ f_neg {z : ℂ | z.im < 0})
    (h_cont : ContinuousOn (glue f_pos f_neg b) (gluedDomain I))
    {z w : ℂ} (hzw : Rectangle z w ⊆ gluedDomain I)
    (hz_im : z.im ≤ 0) (hw_im : w.im ≤ 0) :
    wedgeIntegral z w (glue f_pos f_neg b) = -wedgeIntegral w z (glue f_pos f_neg b) := by
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (glue f_pos f_neg b) z w (h_cont.mono hzw) ?_
  have h_sub : (Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)) ⊆
      {ζ : ℂ | ζ.im < 0} := by
    intro ζ hζ
    have h_im_lt : ζ.im < max z.im w.im := hζ.2.2
    exact lt_of_lt_of_le h_im_lt (max_le hz_im hw_im)
  refine (hf_neg.mono h_sub).congr fun ζ hζ => glue_of_im_neg (h_sub hζ)

private lemma isConservativeOn_glue {I : Set ℝ} (hI : IsOpen I)
    {f_pos f_neg : ℂ → ℂ} {b : ℝ → ℂ}
    (hf_pos : DifferentiableOn ℂ f_pos {z : ℂ | 0 < z.im})
    (hf_neg : DifferentiableOn ℂ f_neg {z : ℂ | z.im < 0})
    (hb_cont : ContinuousOn b I)
    (h_pos_lim : ∀ x ∈ I, Tendsto f_pos (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (b x)))
    (h_neg_lim : ∀ x ∈ I, Tendsto f_neg (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (b x))) :
    IsConservativeOn (glue f_pos f_neg b) (gluedDomain I) := by
  have h_cont : ContinuousOn (glue f_pos f_neg b) (gluedDomain I) :=
    continuousOn_glue hI hf_pos hf_neg hb_cont h_pos_lim h_neg_lim
  intro z w hzw
  by_cases h_both_pos : 0 ≤ z.im ∧ 0 ≤ w.im
  · exact rect_boundary_zero_of_im_nonneg hf_pos h_cont hzw h_both_pos.1 h_both_pos.2
  by_cases h_both_neg : z.im ≤ 0 ∧ w.im ≤ 0
  · exact rect_boundary_zero_of_im_nonpos hf_neg h_cont hzw h_both_neg.1 h_both_neg.2
  -- Otherwise one of z.im, w.im is > 0 and the other is < 0, so split at im = 0
  have h_split : (z.im < 0 ∧ 0 < w.im) ∨ (w.im < 0 ∧ 0 < z.im) := by
    push Not at h_both_pos h_both_neg
    rcases lt_trichotomy z.im 0 with hz_neg | hz_zero | hz_pos
    · exact Or.inl ⟨hz_neg, h_both_neg hz_neg.le⟩
    · exfalso
      have h1 : w.im < 0 := h_both_pos hz_zero.ge
      have h2 : 0 < w.im := h_both_neg hz_zero.le
      linarith
    · exact Or.inr ⟨h_both_pos hz_pos.le, hz_pos⟩
  let z₀ : ℂ := (z.re : ℂ)
  let w₀ : ℂ := (w.re : ℂ)
  have h_zero_mem_uIcc : (0 : ℝ) ∈ [[z.im, w.im]] := by
    rcases h_split with ⟨hz, hw⟩ | ⟨hw, hz⟩
    · exact mem_uIcc_of_le hz.le hw.le
    · exact mem_uIcc_of_ge hw.le hz.le
  have hzw_sub_bot : Rectangle z w₀ ⊆ gluedDomain I := by
    intro ζ hζ
    refine hzw ⟨?_, ?_⟩
    · have hw0_re : w₀.re = w.re := by simp [w₀]
      simpa [hw0_re] using hζ.1
    · have h_im_sub : [[z.im, w₀.im]] ⊆ [[z.im, w.im]] := by
        have hw0_im : w₀.im = 0 := by simp [w₀]
        rw [hw0_im]
        exact uIcc_subset_uIcc_left h_zero_mem_uIcc
      exact h_im_sub hζ.2
  have hzw_sub_top : Rectangle z₀ w ⊆ gluedDomain I := by
    intro ζ hζ
    refine hzw ⟨?_, ?_⟩
    · have hz0_re : z₀.re = z.re := by simp [z₀]
      simpa [hz0_re] using hζ.1
    · have h_im_sub : [[z₀.im, w.im]] ⊆ [[z.im, w.im]] := by
        have hz0_im : z₀.im = 0 := by simp [z₀]
        rw [hz0_im]
        exact uIcc_subset_uIcc_right h_zero_mem_uIcc
      exact h_im_sub hζ.2
  have h_bot : wedgeIntegral z w₀ (glue f_pos f_neg b) +
      wedgeIntegral w₀ z (glue f_pos f_neg b) = 0 := by
    rw [add_eq_zero_iff_eq_neg]
    rcases h_split with ⟨hz, _⟩ | ⟨_, hz⟩
    · exact rect_boundary_zero_of_im_nonpos hf_neg h_cont hzw_sub_bot hz.le (by simp [w₀])
    · exact rect_boundary_zero_of_im_nonneg hf_pos h_cont hzw_sub_bot hz.le (by simp [w₀])
  have h_top : wedgeIntegral z₀ w (glue f_pos f_neg b) +
      wedgeIntegral w z₀ (glue f_pos f_neg b) = 0 := by
    rw [add_eq_zero_iff_eq_neg]
    rcases h_split with ⟨_, hw⟩ | ⟨hw, _⟩
    · exact rect_boundary_zero_of_im_nonneg hf_pos h_cont hzw_sub_top (by simp [z₀]) hw.le
    · exact rect_boundary_zero_of_im_nonpos hf_neg h_cont hzw_sub_top (by simp [z₀]) hw.le
  have h_sum_zero : wedgeIntegral z w (glue f_pos f_neg b) +
      wedgeIntegral w z (glue f_pos f_neg b) = 0 := by
    rw [wedgeIntegral_add_wedgeIntegral_eq] at h_bot h_top ⊢
    have h_bot' : (∫ x in z.re..w.re, glue f_pos f_neg b (x + z.im * Complex.I)) -
        (∫ x in z.re..w.re, glue f_pos f_neg b (x + 0 * Complex.I)) +
        Complex.I • (∫ y in z.im..0, glue f_pos f_neg b (w.re + y * Complex.I)) -
        Complex.I • (∫ y in z.im..0, glue f_pos f_neg b (z.re + y * Complex.I)) = 0 := by
      simpa [z₀, w₀] using h_bot
    have h_top' : (∫ x in z.re..w.re, glue f_pos f_neg b (x + 0 * Complex.I)) -
        (∫ x in z.re..w.re, glue f_pos f_neg b (x + w.im * Complex.I)) +
        Complex.I • (∫ y in 0..w.im, glue f_pos f_neg b (w.re + y * Complex.I)) -
        Complex.I • (∫ y in 0..w.im, glue f_pos f_neg b (z.re + y * Complex.I)) = 0 := by
      simpa [z₀, w₀] using h_top
    have h_vert_w : (∫ y in z.im..0, glue f_pos f_neg b (w.re + y * Complex.I)) +
        (∫ y in 0..w.im, glue f_pos f_neg b (w.re + y * Complex.I)) =
        ∫ y in z.im..w.im, glue f_pos f_neg b (w.re + y * Complex.I) := by
      refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
      · refine ContinuousOn.intervalIntegrable (h_cont.comp (by fun_prop) fun y hy => ?_)
        refine hzw ⟨by simp, ?_⟩
        simpa using uIcc_subset_uIcc_left h_zero_mem_uIcc hy
      · refine ContinuousOn.intervalIntegrable (h_cont.comp (by fun_prop) fun y hy => ?_)
        refine hzw ⟨by simp, ?_⟩
        simpa using uIcc_subset_uIcc_right h_zero_mem_uIcc hy
    have h_vert_z : (∫ y in z.im..0, glue f_pos f_neg b (z.re + y * Complex.I)) +
        (∫ y in 0..w.im, glue f_pos f_neg b (z.re + y * Complex.I)) =
        ∫ y in z.im..w.im, glue f_pos f_neg b (z.re + y * Complex.I) := by
      refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
      · refine ContinuousOn.intervalIntegrable (h_cont.comp (by fun_prop) fun y hy => ?_)
        refine hzw ⟨by simp, ?_⟩
        simpa using uIcc_subset_uIcc_left h_zero_mem_uIcc hy
      · refine ContinuousOn.intervalIntegrable (h_cont.comp (by fun_prop) fun y hy => ?_)
        refine hzw ⟨by simp, ?_⟩
        simpa using uIcc_subset_uIcc_right h_zero_mem_uIcc hy
    calc (∫ x in z.re..w.re, glue f_pos f_neg b (x + z.im * Complex.I)) -
          (∫ x in z.re..w.re, glue f_pos f_neg b (x + w.im * Complex.I)) +
          Complex.I • (∫ y in z.im..w.im, glue f_pos f_neg b (w.re + y * Complex.I)) -
          Complex.I • (∫ y in z.im..w.im, glue f_pos f_neg b (z.re + y * Complex.I))
        = ((∫ x in z.re..w.re, glue f_pos f_neg b (x + z.im * Complex.I)) -
            (∫ x in z.re..w.re, glue f_pos f_neg b (x + 0 * Complex.I)) +
            Complex.I • (∫ y in z.im..0, glue f_pos f_neg b (w.re + y * Complex.I)) -
            Complex.I • (∫ y in z.im..0, glue f_pos f_neg b (z.re + y * Complex.I))) +
          ((∫ x in z.re..w.re, glue f_pos f_neg b (x + 0 * Complex.I)) -
            (∫ x in z.re..w.re, glue f_pos f_neg b (x + w.im * Complex.I)) +
            Complex.I • (∫ y in 0..w.im, glue f_pos f_neg b (w.re + y * Complex.I)) -
            Complex.I • (∫ y in 0..w.im, glue f_pos f_neg b (z.re + y * Complex.I))) := by
          rw [← h_vert_w, ← h_vert_z, smul_add, smul_add]
          abel
      _ = 0 + 0 := by rw [h_bot', h_top']
      _ = 0 := zero_add 0
  exact add_eq_zero_iff_eq_neg.mp h_sum_zero

/-- **1D Painleve / Edge-of-the-Wedge Theorem**: if `f_pos` is holomorphic on `{Im z > 0}` and
`f_neg` is holomorphic on `{Im z < 0}` with matching continuous boundary values `b` on an open
set `I ⊆ ℝ`, then `glue f_pos f_neg b` is holomorphic (`DifferentiableOn ℂ`) on
`ℂ \ (ℝ \ I) = gluedDomain I`. -/
theorem painleve_edge_of_the_wedge {I : Set ℝ} (hI : IsOpen I)
    {f_pos f_neg : ℂ → ℂ} {b : ℝ → ℂ}
    (hf_pos : DifferentiableOn ℂ f_pos {z : ℂ | 0 < z.im})
    (hf_neg : DifferentiableOn ℂ f_neg {z : ℂ | z.im < 0})
    (hb_cont : ContinuousOn b I)
    (h_pos_lim : ∀ x ∈ I, Tendsto f_pos (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (b x)))
    (h_neg_lim : ∀ x ∈ I, Tendsto f_neg (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (b x))) :
    DifferentiableOn ℂ (glue f_pos f_neg b) (gluedDomain I) := by
  rw [← isConservativeOn_and_continuousOn_iff_isDifferentiableOn (isOpen_gluedDomain hI)]
  exact ⟨isConservativeOn_glue hI hf_pos hf_neg hb_cont h_pos_lim h_neg_lim,
    continuousOn_glue hI hf_pos hf_neg hb_cont h_pos_lim h_neg_lim⟩

private lemma isPreconnected_gluedDomain {I : Set ℝ} (hI_ne : I.Nonempty) :
    IsPreconnected (gluedDomain I) := by
  obtain ⟨x₀, hx₀⟩ := hI_ne
  have h_upper : IsPreconnected {z : ℂ | 0 < z.im} := by
    have h_conv : Convex ℝ {z : ℂ | 0 < z.im} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_add] at hab; simp [hab, hy]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
    exact h_conv.isPreconnected
  have h_lower : IsPreconnected {z : ℂ | z.im < 0} := by
    have h_conv : Convex ℝ {z : ℂ | z.im < 0} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_add] at hab; simp [hab, hy]
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha_pos hx)
          (mul_nonpos_of_nonneg_of_nonpos hb hy.le)
    exact h_conv.isPreconnected
  have h_line : IsPreconnected {z : ℂ | z.re = x₀} := by
    have h_eq : {z : ℂ | z.re = x₀} = (fun y : ℝ => (x₀ : ℂ) + (y : ℂ) * Complex.I) '' univ := by
      ext z
      simp only [mem_ofPred_eq, mem_image, mem_univ, true_and]
      constructor
      · intro hz; exact ⟨z.im, by apply Complex.ext <;> simp [hz]⟩
      · rintro ⟨y, rfl⟩; simp
    rw [h_eq]
    exact isPreconnected_univ.image _ (by fun_prop)
  have h_line_sub : {z : ℂ | z.re = x₀} ⊆ gluedDomain I := by
    intro z hz
    right
    rw [hz]
    exact hx₀
  have h_upper_sub : {z : ℂ | 0 < z.im} ⊆ gluedDomain I := fun z hz => Or.inl hz.ne'
  have h_lower_sub : {z : ℂ | z.im < 0} ⊆ gluedDomain I := fun z hz => Or.inl hz.ne
  have h_ul : IsPreconnected ({z : ℂ | 0 < z.im} ∪ {z : ℂ | z.re = x₀}) :=
    IsPreconnected.union ((x₀ : ℂ) + Complex.I) (by simp) (by simp) h_upper h_line
  have h_ull : IsPreconnected (({z : ℂ | 0 < z.im} ∪ {z : ℂ | z.re = x₀}) ∪ {z : ℂ | z.im < 0}) :=
    IsPreconnected.union ((x₀ : ℂ) - Complex.I) (Or.inr (by simp)) (by simp) h_ul h_lower
  refine IsPreconnected.subset_closure h_ull ?_ ?_
  · exact union_subset (union_subset h_upper_sub h_line_sub) h_lower_sub
  · intro z _
    rcases lt_trichotomy z.im 0 with hzm | hzz | hzp
    · exact subset_closure (Or.inr hzm)
    · rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨z + ((ε / 2 : ℝ) : ℂ) * Complex.I, Or.inl (Or.inl ?_), ?_⟩
      · simp [hzz, half_pos hε]
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
        simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        rw [abs_of_pos (half_pos hε)]
        linarith
    · exact subset_closure (Or.inl (Or.inl hzp))

/-- **Edge-of-the-Wedge Identity Principle**: if `f_pos` on `{Im z > 0}` and `f_neg` on `{Im z < 0}`
have matching continuous boundary values `b` on a nonempty open set `I ⊆ ℝ`, and `b` vanishes on
a nonempty open interval `(a, c) ⊆ I` (with `a < c`), then `f_pos` vanishes identically on
`{Im z > 0}` and `f_neg` vanishes identically on `{Im z < 0}`. -/
theorem edge_of_the_wedge_identity {I : Set ℝ} (hI : IsOpen I)
    {f_pos f_neg : ℂ → ℂ} {b : ℝ → ℂ}
    (hf_pos : DifferentiableOn ℂ f_pos {z : ℂ | 0 < z.im})
    (hf_neg : DifferentiableOn ℂ f_neg {z : ℂ | z.im < 0})
    (hb_cont : ContinuousOn b I)
    (h_pos_lim : ∀ x ∈ I, Tendsto f_pos (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (b x)))
    (h_neg_lim : ∀ x ∈ I, Tendsto f_neg (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (b x)))
    {a c : ℝ} (hac : a < c) (h_sub : Ioo a c ⊆ I) (hb_zero : ∀ x ∈ Ioo a c, b x = 0) :
    (∀ z : ℂ, 0 < z.im → f_pos z = 0) ∧ (∀ z : ℂ, z.im < 0 → f_neg z = 0) := by
  have h_diff : DifferentiableOn ℂ (glue f_pos f_neg b) (gluedDomain I) :=
    painleve_edge_of_the_wedge hI hf_pos hf_neg hb_cont h_pos_lim h_neg_lim
  have h_anal : AnalyticOnNhd ℂ (glue f_pos f_neg b) (gluedDomain I) :=
    h_diff.analyticOnNhd (isOpen_gluedDomain hI)
  let x₀ : ℝ := (a + c) / 2
  have hx₀_Ioo : x₀ ∈ Ioo a c := by dsimp only [x₀]; exact ⟨by linarith, by linarith⟩
  have hx₀_mem : (x₀ : ℂ) ∈ gluedDomain I := Or.inr (h_sub hx₀_Ioo)
  have h_freq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), glue f_pos f_neg b z = 0 := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs
    obtain ⟨U, hU, h_sub_s⟩ := hs
    obtain ⟨ε, hε, h_ball⟩ := Metric.mem_nhds_iff.mp hU
    let δ : ℝ := min (ε / 2) ((c - a) / 4)
    have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
    refine ⟨((x₀ + δ : ℝ) : ℂ), h_sub_s ⟨h_ball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have h_sub : ((x₀ + δ : ℝ) : ℂ) - (x₀ : ℂ) = (δ : ℂ) := by push_cast; ring
      rw [h_sub, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · intro h_eq
      have h_re := congrArg Complex.re h_eq
      simp only [Complex.ofReal_re] at h_re
      linarith
    · have h_in : x₀ + δ ∈ Ioo a c := by
        have hδ_le : δ ≤ (c - a) / 4 := min_le_right _ _
        dsimp only [x₀]
        exact ⟨by linarith, by linarith⟩
      rw [glue_of_im_zero (by simp)]
      exact hb_zero _ h_in
  have h_eq_zero : EqOn (glue f_pos f_neg b) 0 (gluedDomain I) :=
    h_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (isPreconnected_gluedDomain ⟨x₀, h_sub hx₀_Ioo⟩) hx₀_mem h_freq
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have h_mem : z ∈ gluedDomain I := Or.inl hz.ne'
    simpa [glue_of_im_pos hz] using h_eq_zero h_mem
  · have h_mem : z ∈ gluedDomain I := Or.inl hz.ne
    simpa [glue_of_im_neg hz] using h_eq_zero h_mem

end OneDimensional

section SchwarzReflection

/-- **Schwarz Reflection Principle**: a holomorphic function `f` on the upper half-plane
`{Im z > 0}` with continuous real boundary values `b : ℝ → ℝ` on an open set `I ⊆ ℝ` extends
holomorphically to `gluedDomain I = {z | z.im ≠ 0 ∨ z.re ∈ I}` via `z ↦ star (f (star z))` on
`{Im z < 0}`, satisfying `F (star z) = star (F z)` on `gluedDomain I`. -/
theorem schwarz_reflection_principle {I : Set ℝ} (hI : IsOpen I)
    {f : ℂ → ℂ} {b : ℝ → ℝ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hb_cont : ContinuousOn b I)
    (hf_lim : ∀ x ∈ I, Tendsto f (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (b x : ℂ))) :
    let f_ref : ℂ → ℂ := fun z => star (f (star z))
    let F : ℂ → ℂ := glue f f_ref (fun x => (b x : ℂ))
    DifferentiableOn ℂ F (gluedDomain I) ∧
      (∀ z : ℂ, 0 < z.im → F z = f z) ∧
      (∀ z : ℂ, z.im < 0 → F z = star (f (star z))) ∧
      (∀ z ∈ gluedDomain I, F (star z) = star (F z)) := by
  intro f_ref F
  have hf_ref_diff : DifferentiableOn ℂ f_ref {z : ℂ | z.im < 0} := by
    intro z₀ hz₀
    have hz₀_star : 0 < (star z₀).im := by simpa [Complex.conj_im] using hz₀
    have h_nhds : {z : ℂ | 0 < z.im} ∈ 𝓝 (star z₀) :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀_star
    have hf_at : HasDerivAt f (deriv f (star z₀)) (star z₀) :=
      ((hf (star z₀) hz₀_star).differentiableAt h_nhds).hasDerivAt
    have h_ref_at : HasDerivAt f_ref (star (deriv f (star z₀))) z₀ := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h_tend := (hasDerivAt_iff_tendsto_slope_zero.mp hf_at)
      have h_conj_lim : Tendsto (fun t : ℂ => star (t⁻¹ • (f (star z₀ + t) - f (star z₀))))
          (𝓝[≠] 0) (𝓝 (star (deriv f (star z₀)))) :=
        continuous_star.continuousAt.tendsto.comp h_tend
      have h_comp : Tendsto (fun t : ℂ => star t) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h0 : Tendsto (fun t : ℂ => star t) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
            simpa using (continuous_star.continuousAt (x := (0 : ℂ))).tendsto
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          simpa using ht
      have h_eq : Tendsto (fun t : ℂ => star ((star t)⁻¹ • (f (star z₀ + star t) - f (star z₀))))
          (𝓝[≠] 0) (𝓝 (star (deriv f (star z₀)))) := h_conj_lim.comp h_comp
      refine h_eq.congr' ?_
      filter_upwards with t
      simp only [f_ref, smul_eq_mul, star_add]
      rw [star_mul', star_sub, star_inv₀, star_star, mul_comm]
    exact h_ref_at.differentiableAt.differentiableWithinAt
  have hb_cont_C : ContinuousOn (fun x => (b x : ℂ)) I :=
    Complex.continuous_ofReal.comp_continuousOn hb_cont
  have hf_ref_lim : ∀ x ∈ I,
      Tendsto f_ref (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (b x : ℂ)) := by
    intro x hx
    have h_conj_map : Tendsto (fun z : ℂ => star z)
        (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h_lim : Tendsto (fun z : ℂ => star z) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
          simpa [Complex.conj_ofReal] using (continuous_star.continuousAt (x := (x : ℂ))).tendsto
        exact h_lim.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        simpa [Complex.conj_im] using hz
    have h_lim_x : Tendsto (fun w : ℂ => star w) (𝓝 (b x : ℂ)) (𝓝 (b x : ℂ)) := by
      simpa [Complex.conj_ofReal] using (continuous_star.continuousAt (x := (b x : ℂ))).tendsto
    exact (h_lim_x.comp (hf_lim x hx)).comp h_conj_map
  have hF_diff : DifferentiableOn ℂ F (gluedDomain I) :=
    painleve_edge_of_the_wedge hI hf hf_ref_diff hb_cont_C hf_lim hf_ref_lim
  refine ⟨hF_diff, fun z hz => glue_of_im_pos hz, fun z hz => glue_of_im_neg hz, fun z _ => ?_⟩
  rcases lt_trichotomy z.im 0 with h_neg | h_zero | h_pos
  · have hz_star : 0 < (star z).im := by simpa [Complex.conj_im] using h_neg
    dsimp only [F, f_ref]
    rw [glue_of_im_pos hz_star, glue_of_im_neg h_neg, star_star]
  · have hz_star : (star z).im = 0 := by simpa [Complex.conj_im] using h_zero
    have hz_re : (star z).re = z.re := by simp
    dsimp only [F]
    rw [glue_of_im_zero hz_star, glue_of_im_zero h_zero, hz_re, Complex.star_def,
      Complex.conj_ofReal]
  · have hz_star : (star z).im < 0 := by simpa [Complex.conj_im] using h_pos
    dsimp only [F, f_ref]
    rw [glue_of_im_neg hz_star, glue_of_im_pos h_pos, star_star]

end SchwarzReflection

section TubeDomainDiagonalSlice

/-- **Multi-dimensional Tube-Domain Diagonal-Slice Edge-of-the-Wedge Theorem**:
let `C ⊆ ℝ^n` (`Fin n → ℝ`) be an open cone (`c • y ∈ C` for `c > 0`, `y ∈ C`) and `Ω ⊆ ℝ^n`
be open. Suppose `f_pos` and `f_neg` are holomorphic on the opposite tube domains
`T_pos = {z | Im z ∈ C}` and `T_neg = {z | -Im z ∈ C}` with matching continuous boundary values
`b : (Fin n → ℝ) → ℂ` on `Ω`. Then for every `x₀ ∈ Ω` and `y ∈ C`, the complex-line slices
`ζ ↦ f_pos (x₀ + ζ y)` (for `Im ζ > 0`) and `ζ ↦ f_neg (x₀ + ζ y)` (for `Im ζ < 0`) glue to a
holomorphic function on `{ζ : ℂ | ζ.im ≠ 0 ∨ (fun i => x₀ i + ζ.re * y i) ∈ Ω}`, which contains
an open neighborhood of `ζ = 0`. -/
theorem tube_diagonal_edge_of_the_wedge {n : ℕ}
    {C Ω : Set (Fin n → ℝ)} (_hC_open : IsOpen C) (hC_cone : ∀ c : ℝ, 0 < c → ∀ y ∈ C, c • y ∈ C)
    (hΩ_open : IsOpen Ω)
    {f_pos f_neg : (Fin n → ℂ) → ℂ} {b : (Fin n → ℝ) → ℂ}
    (hf_pos : DifferentiableOn ℂ f_pos {z : Fin n → ℂ | (fun i => (z i).im) ∈ C})
    (hf_neg : DifferentiableOn ℂ f_neg {z : Fin n → ℂ | (fun i => -(z i).im) ∈ C})
    (hb_cont : ContinuousOn b Ω)
    (h_pos_lim : ∀ x ∈ Ω,
      Tendsto f_pos (𝓝[{z : Fin n → ℂ | (fun i => (z i).im) ∈ C}] (fun i => (x i : ℂ))) (𝓝 (b x)))
    (h_neg_lim : ∀ x ∈ Ω,
      Tendsto f_neg (𝓝[{z : Fin n → ℂ | (fun i => -(z i).im) ∈ C}] (fun i => (x i : ℂ))) (𝓝 (b x)))
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Ω) {y : Fin n → ℝ} (hy : y ∈ C) :
    let slice : ℂ → Fin n → ℂ := fun ζ i => (x₀ i : ℂ) + ζ * (y i : ℂ)
    let I : Set ℝ := {t : ℝ | (fun i => x₀ i + t * y i) ∈ Ω}
    let b_slice : ℝ → ℂ := fun t => b (fun i => x₀ i + t * y i)
    let F : ℂ → ℂ := glue (f_pos ∘ slice) (f_neg ∘ slice) b_slice
    IsOpen I ∧ (0 : ℝ) ∈ I ∧ DifferentiableOn ℂ F (gluedDomain I) := by
  intro slice I b_slice F
  have h_line_cont : Continuous (fun t : ℝ => (fun i => x₀ i + t * y i)) :=
    continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)
  have hI_open : IsOpen I := hΩ_open.preimage h_line_cont
  have h0_mem : (0 : ℝ) ∈ I := by simpa [I] using hx₀
  have h_slice_diff : Differentiable ℂ slice := by
    rw [differentiable_pi]
    intro i
    exact (differentiable_const _).add (differentiable_id.mul_const _)
  have h_pos_slice_mem : ∀ ζ : ℂ, 0 < ζ.im → slice ζ ∈ {z : Fin n → ℂ | (fun i => (z i).im) ∈ C} := by
    intro ζ hζ
    have h_im : (fun i => (slice ζ i).im) = ζ.im • y := by
      ext i; simp [slice, Pi.smul_apply, smul_eq_mul]
    rw [mem_ofPred_eq, h_im]
    exact hC_cone ζ.im hζ y hy
  have h_neg_slice_mem : ∀ ζ : ℂ, ζ.im < 0 → slice ζ ∈ {z : Fin n → ℂ | (fun i => -(z i).im) ∈ C} := by
    intro ζ hζ
    have h_im : (fun i => -(slice ζ i).im) = (-ζ.im) • y := by
      ext i; simp [slice, Pi.smul_apply, smul_eq_mul]
    rw [mem_ofPred_eq, h_im]
    exact hC_cone (-ζ.im) (neg_pos.mpr hζ) y hy
  have hf_pos_slice : DifferentiableOn ℂ (f_pos ∘ slice) {ζ : ℂ | 0 < ζ.im} :=
    hf_pos.comp h_slice_diff.differentiableOn h_pos_slice_mem
  have hf_neg_slice : DifferentiableOn ℂ (f_neg ∘ slice) {ζ : ℂ | ζ.im < 0} :=
    hf_neg.comp h_slice_diff.differentiableOn h_neg_slice_mem
  have hb_slice_cont : ContinuousOn b_slice I :=
    hb_cont.comp h_line_cont.continuousOn (fun t ht => ht)
  have h_pos_slice_lim : ∀ t ∈ I,
      Tendsto (f_pos ∘ slice) (𝓝[{ζ : ℂ | 0 < ζ.im}] (t : ℂ)) (𝓝 (b_slice t)) := by
    intro t ht
    have h_map : Tendsto slice (𝓝[{ζ : ℂ | 0 < ζ.im}] (t : ℂ))
        (𝓝[{z : Fin n → ℂ | (fun i => (z i).im) ∈ C}] (fun i => ((x₀ i + t * y i : ℝ) : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h_at_t : slice (t : ℂ) = fun i => ((x₀ i + t * y i : ℝ) : ℂ) := by
          ext i; simp [slice]
        rw [← h_at_t]
        exact h_slice_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ζ hζ
        exact h_pos_slice_mem ζ hζ
    exact (h_pos_lim _ ht).comp h_map
  have h_neg_slice_lim : ∀ t ∈ I,
      Tendsto (f_neg ∘ slice) (𝓝[{ζ : ℂ | ζ.im < 0}] (t : ℂ)) (𝓝 (b_slice t)) := by
    intro t ht
    have h_map : Tendsto slice (𝓝[{ζ : ℂ | ζ.im < 0}] (t : ℂ))
        (𝓝[{z : Fin n → ℂ | (fun i => -(z i).im) ∈ C}] (fun i => ((x₀ i + t * y i : ℝ) : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h_at_t : slice (t : ℂ) = fun i => ((x₀ i + t * y i : ℝ) : ℂ) := by
          ext i; simp [slice]
        rw [← h_at_t]
        exact h_slice_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ζ hζ
        exact h_neg_slice_mem ζ hζ
    exact (h_neg_lim _ ht).comp h_map
  exact ⟨hI_open, h0_mem,
    painleve_edge_of_the_wedge hI_open hf_pos_slice hf_neg_slice hb_slice_cont
      h_pos_slice_lim h_neg_slice_lim⟩

end TubeDomainDiagonalSlice

end EdgeOfTheWedge
