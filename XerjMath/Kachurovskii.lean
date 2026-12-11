module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Kachurovskii's Theorem

This file formalizes **Kachurovskii's theorem** (`Q6344729`): a Fréchet-differentiable
real-valued function `f : E → ℝ` on a convex subset `s` of a real normed space `E` is convex
on `s` if and only if its derivative `f'` is a monotone operator on `s`
(`∀ x ∈ s, ∀ y ∈ s, 0 ≤ (f' y - f' x) (y - x)`), and strictly convex on `s` if and only if
`f'` is strictly monotone on `s` (`∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < (f' y - f' x) (y - x)`).

We also include the equivalent first-order supporting-hyperplane characterization and the
inner-product-space gradient formulation (`0 ≤ ⟪∇f y - ∇f x, y - x⟫_ℝ`).

## Main Results

* `Kachurovskii.convexOn_iff_first_order`: `ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + f' x (y - x) ≤ f y`.
* `Kachurovskii.kachurovskii`: **Kachurovskii's theorem** —
  `ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ (f' y - f' x) (y - x)`.
* `Kachurovskii.strictConvexOn_iff_first_order`:
  `StrictConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x + f' x (y - x) < f y`.
* `Kachurovskii.kachurovskii_strict`: **Strict Kachurovskii's theorem** —
  `StrictConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < (f' y - f' x) (y - x)`.
* `Kachurovskii.kachurovskii_gradient` and `Kachurovskii.kachurovskii_strict_gradient`:
  inner product space gradient versions using `HasGradientAt`.
-/

public section

namespace Kachurovskii

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper: along the segment `t ↦ x + t • (y - x)` (`t ∈ [0, 1]`), the composition
`g(t) = f(x + t • (y - x))` has derivative `f'(x + t • (y - x)) (y - x)`. -/
private lemma hasDerivAt_segment {s : Set E} (hs : Convex ℝ s)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (fun τ : ℝ => f (x + τ • (y - x))) (f' (x + t • (y - x)) (y - x)) t := by
  have hmem : x + t • (y - x) ∈ s := by
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [heq]
    exact hs hx hy (by linarith) ht0 (by linarith)
  have hline : HasDerivAt (fun τ : ℝ => x + τ • (y - x)) (y - x) t := by
    simpa using (hasDerivAt_id t).smul_const (y - x) |>.const_add x
  exact (hf _ hmem).comp_hasDerivAt t hline

/-- Convexity implies the first-order supporting-hyperplane inequality. -/
private lemma first_order_of_convexOn {s : Set E} (hs : Convex ℝ s)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x)
    (hconv : ConvexOn ℝ s f) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f x + f' x (y - x) ≤ f y := by
  let g : ℝ → ℝ := fun τ => f (x + τ • (y - x))
  have hg0 : HasDerivAt g (f' x (y - x)) 0 := by
    simpa [g] using hasDerivAt_segment hs hf hx hy (le_refl 0) (by norm_num)
  have htend : Filter.Tendsto (fun τ : ℝ => τ⁻¹ * (g τ - g 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f' x (y - x))) := by
    simpa [slope_def_field, div_eq_inv_mul] using hg0.tendsto_slope_zero_right
  have hle : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0), τ⁻¹ * (g τ - g 0) ≤ f y - f x := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hIoo] with τ ⟨hτ0, hτ1⟩
    have hpt : x + τ • (y - x) = (1 - τ) • x + τ • y := by module
    have hcv : g τ ≤ (1 - τ) * f x + τ * f y := by
      dsimp only [g]
      rw [hpt]
      simpa [smul_eq_mul] using hconv.2 hx hy (by linarith) (le_of_lt hτ0) (by linarith)
    have hg0_eq : g 0 = f x := by simp [g]
    rw [hg0_eq]
    have hdiff : g τ - f x ≤ τ * (f y - f x) := by linarith
    have hinv : 0 < τ⁻¹ := inv_pos.mpr hτ0
    calc τ⁻¹ * (g τ - f x) ≤ τ⁻¹ * (τ * (f y - f x)) :=
          mul_le_mul_of_nonneg_left hdiff (le_of_lt hinv)
      _ = f y - f x := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hτ0), one_mul]
  have hlim : f' x (y - x) ≤ f y - f x := le_of_tendsto htend hle
  linarith

/-- First-order supporting-hyperplane inequality implies monotonicity of `f'`. -/
private lemma monotone_of_first_order {s : Set E}
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hfo : ∀ x ∈ s, ∀ y ∈ s, f x + f' x (y - x) ≤ f y)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    0 ≤ (f' y - f' x) (y - x) := by
  have h1 := hfo x hx y hy
  have h2 := hfo y hy x hx
  have hneg : f' y (x - y) = -f' y (y - x) := by
    rw [← neg_sub y x, map_neg]
  rw [hneg] at h2
  change 0 ≤ f' y (y - x) - f' x (y - x)
  linarith

/-- Monotonicity of `f'` implies `ConvexOn ℝ s f`. -/
private lemma convexOn_of_monotone {s : Set E} (hs : Convex ℝ s)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x)
    (hmono : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ (f' y - f' x) (y - x)) :
    ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  by_cases hb0 : b = 0
  · subst hb0; simp
  · by_cases hb1 : b = 1
    · subst hb1; simp
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hb_lt1 : b < 1 := lt_of_le_of_ne (by linarith) hb1
      let g : ℝ → ℝ := fun τ => f (x + τ • (y - x))
      let g' : ℝ → ℝ := fun τ => f' (x + τ • (y - x)) (y - x)
      have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' τ) τ := fun τ ⟨h0, h1⟩ =>
        hasDerivAt_segment hs hf hx hy h0 h1
      have hcont : ContinuousOn g (Set.Icc 0 1) := fun τ hτ =>
        (hderiv τ hτ).continuousAt.continuousWithinAt
      obtain ⟨c₁, ⟨hc₁0, hc₁b⟩, hc₁⟩ := exists_hasDerivAt_eq_slope g g' hb_pos
        (hcont.mono (Set.Icc_subset_Icc_right (le_of_lt hb_lt1)))
        (fun τ hτ => hderiv τ ⟨le_of_lt hτ.1, le_trans (le_of_lt hτ.2) (le_of_lt hb_lt1)⟩)
      obtain ⟨c₂, ⟨hc₂b, hc₂1⟩, hc₂⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : b < 1)
        (hcont.mono (Set.Icc_subset_Icc_left (le_of_lt hb_pos)))
        (fun τ hτ => hderiv τ ⟨le_trans (le_of_lt hb_pos) (le_of_lt hτ.1), le_of_lt hτ.2⟩)
      have hc12 : c₁ < c₂ := lt_trans hc₁b hc₂b
      let u := x + c₁ • (y - x)
      let v := x + c₂ • (y - x)
      have hu : u ∈ s := by
        have heq : u = (1 - c₁) • x + c₁ • y := by dsimp [u]; module
        rw [heq]; exact hs hx hy (by linarith) (le_of_lt hc₁0) (by linarith)
      have hv : v ∈ s := by
        have heq : v = (1 - c₂) • x + c₂ • y := by dsimp [v]; module
        rw [heq]; exact hs hx hy (by linarith) (by linarith) (by linarith)
      have hvu : v - u = (c₂ - c₁) • (y - x) := by dsimp [u, v]; module
      have hdiff_nn : 0 ≤ (c₂ - c₁) * (g' c₂ - g' c₁) := by
        have hm := hmono u hu v hv
        change 0 ≤ f' v (v - u) - f' u (v - u) at hm
        rw [hvu, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hm
        dsimp [g', u, v]; linarith
      have hg'le : g' c₁ ≤ g' c₂ := by nlinarith
      rw [hc₁, hc₂, sub_zero] at hg'le
      have h1mb : 0 < 1 - b := by linarith
      have hcross : (g b - g 0) * (1 - b) ≤ (g 1 - g b) * b := by
        rw [div_le_div_iff₀ hb_pos h1mb] at hg'le
        exact hg'le
      have hg0 : g 0 = f x := by simp [g]
      have hg1 : g 1 = f y := by simp [g]
      have hgb : g b = f ((1 - b) • x + b • y) := by
        dsimp [g]; congr 1; module
      rw [hg0, hg1, hgb] at hcross
      simpa [smul_eq_mul] using (by linarith : f ((1 - b) • x + b • y) ≤ (1 - b) * f x + b * f y)

/-- **First-order convexity characterization**: a Fréchet-differentiable function `f` on a
convex set `s` is convex iff `f x + f' x (y - x) ≤ f y` for all `x, y ∈ s`. -/
theorem convexOn_iff_first_order {s : Set E} (hs : Convex ℝ s)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + f' x (y - x) ≤ f y :=
  ⟨fun hconv _ hx _ hy => first_order_of_convexOn hs hf hconv hx hy,
   fun hfo => convexOn_of_monotone hs hf (fun _ hx _ hy => monotone_of_first_order hfo hx hy)⟩

/-- **Kachurovskii's Theorem**: a Fréchet-differentiable function `f : E → ℝ` on a convex set
`s ⊆ E` is convex on `s` if and only if its derivative `f'` is monotone on `s`. -/
theorem kachurovskii {s : Set E} (hs : Convex ℝ s)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ (f' y - f' x) (y - x) :=
  ⟨fun hconv _ hx _ hy =>
      monotone_of_first_order (fun _ hx' _ hy' => first_order_of_convexOn hs hf hconv hx' hy') hx hy,
   fun hmono => convexOn_of_monotone hs hf hmono⟩

/-- Strict convexity implies the strict first-order supporting-hyperplane inequality. -/
private lemma strict_first_order_of_strictConvexOn {s : Set E} (hs : Convex ℝ s)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x)
    (hconv : StrictConvexOn ℝ s f) {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    f x + f' x (y - x) < f y := by
  let m : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm : m ∈ s := hs hx hy (by norm_num) (by norm_num) (by norm_num)
  have hstrict : f m < (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y := by
    simpa [m, smul_eq_mul] using hconv.2 hx hy hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hfo := first_order_of_convexOn hs hf hconv.convexOn hx hm
  have hmx : m - x = (1 / 2 : ℝ) • (y - x) := by dsimp [m]; module
  rw [hmx, map_smul, smul_eq_mul] at hfo
  linarith

/-- Strict first-order inequality implies strict monotonicity of `f'`. -/
private lemma strictMonotone_of_strict_first_order {s : Set E}
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hfo : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x + f' x (y - x) < f y)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    0 < (f' y - f' x) (y - x) := by
  have h1 := hfo x hx y hy hne
  have h2 := hfo y hy x hx hne.symm
  have hneg : f' y (x - y) = -f' y (y - x) := by
    rw [← neg_sub y x, map_neg]
  rw [hneg] at h2
  change 0 < f' y (y - x) - f' x (y - x)
  linarith

/-- Strict monotonicity of `f'` implies `StrictConvexOn ℝ s f`. -/
private lemma strictConvexOn_of_strictMonotone {s : Set E} (hs : Convex ℝ s)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x)
    (hmono : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < (f' y - f' x) (y - x)) :
    StrictConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy hne a b ha hb hab => ?_⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hb_lt1 : b < 1 := by linarith
  let g : ℝ → ℝ := fun τ => f (x + τ • (y - x))
  let g' : ℝ → ℝ := fun τ => f' (x + τ • (y - x)) (y - x)
  have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' τ) τ := fun τ ⟨h0, h1⟩ =>
    hasDerivAt_segment hs hf hx hy h0 h1
  have hcont : ContinuousOn g (Set.Icc 0 1) := fun τ hτ =>
    (hderiv τ hτ).continuousAt.continuousWithinAt
  obtain ⟨c₁, ⟨hc₁0, hc₁b⟩, hc₁⟩ := exists_hasDerivAt_eq_slope g g' hb
    (hcont.mono (Set.Icc_subset_Icc_right (le_of_lt hb_lt1)))
    (fun τ hτ => hderiv τ ⟨le_of_lt hτ.1, le_trans (le_of_lt hτ.2) (le_of_lt hb_lt1)⟩)
  obtain ⟨c₂, ⟨hc₂b, hc₂1⟩, hc₂⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : b < 1)
    (hcont.mono (Set.Icc_subset_Icc_left (le_of_lt hb)))
    (fun τ hτ => hderiv τ ⟨le_trans (le_of_lt hb) (le_of_lt hτ.1), le_of_lt hτ.2⟩)
  have hc12 : c₁ < c₂ := lt_trans hc₁b hc₂b
  let u := x + c₁ • (y - x)
  let v := x + c₂ • (y - x)
  have hu : u ∈ s := by
    have heq : u = (1 - c₁) • x + c₁ • y := by dsimp [u]; module
    rw [heq]; exact hs hx hy (by linarith) (le_of_lt hc₁0) (by linarith)
  have hv : v ∈ s := by
    have heq : v = (1 - c₂) • x + c₂ • y := by dsimp [v]; module
    rw [heq]; exact hs hx hy (by linarith) (by linarith) (by linarith)
  have hvu : v - u = (c₂ - c₁) • (y - x) := by dsimp [u, v]; module
  have huv_ne : u ≠ v := by
    intro heq
    have h0 : (c₂ - c₁) • (y - x) = 0 := by rw [← hvu, heq, sub_self]
    rcases smul_eq_zero.mp h0 with h | h
    · linarith
    · exact hne (sub_eq_zero.mp h).symm
  have hdiff_pos : 0 < (c₂ - c₁) * (g' c₂ - g' c₁) := by
    have hm := hmono u hu v hv huv_ne
    change 0 < f' v (v - u) - f' u (v - u) at hm
    rw [hvu, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hm
    dsimp [g', u, v]; linarith
  have hg'lt : g' c₁ < g' c₂ := by nlinarith
  rw [hc₁, hc₂, sub_zero] at hg'lt
  have h1mb : 0 < 1 - b := by linarith
  have hcross : (g b - g 0) * (1 - b) < (g 1 - g b) * b := by
    rw [div_lt_div_iff₀ hb h1mb] at hg'lt
    exact hg'lt
  have hg0 : g 0 = f x := by simp [g]
  have hg1 : g 1 = f y := by simp [g]
  have hgb : g b = f ((1 - b) • x + b • y) := by
    dsimp [g]; congr 1; module
  rw [hg0, hg1, hgb] at hcross
  simpa [smul_eq_mul] using (by linarith : f ((1 - b) • x + b • y) < (1 - b) * f x + b * f y)

/-- **Strict first-order convexity characterization**: a Fréchet-differentiable function `f` on
a convex set `s` is strictly convex iff `f x + f' x (y - x) < f y` for all distinct `x, y ∈ s`. -/
theorem strictConvexOn_iff_first_order {s : Set E} (hs : Convex ℝ s)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    StrictConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x + f' x (y - x) < f y :=
  ⟨fun hconv _ hx _ hy hne => strict_first_order_of_strictConvexOn hs hf hconv hx hy hne,
   fun hfo => strictConvexOn_of_strictMonotone hs hf
     (fun _ hx _ hy hne => strictMonotone_of_strict_first_order hfo hx hy hne)⟩

/-- **Strict Kachurovskii's Theorem**: a Fréchet-differentiable function `f : E → ℝ` on a convex
set `s ⊆ E` is strictly convex on `s` if and only if its derivative `f'` is strictly monotone
on `s`. -/
theorem kachurovskii_strict {s : Set E} (hs : Convex ℝ s)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    StrictConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < (f' y - f' x) (y - x) :=
  ⟨fun hconv _ hx _ hy hne =>
      strictMonotone_of_strict_first_order
        (fun _ hx' _ hy' hne' => strict_first_order_of_strictConvexOn hs hf hconv hx' hy' hne')
        hx hy hne,
   fun hmono => strictConvexOn_of_strictMonotone hs hf hmono⟩

end NormedSpace

section InnerProductSpace

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Kachurovskii's Theorem (gradient form on a real Hilbert space)**:
If `f : H → ℝ` has gradient `∇f x` at every `x ∈ s` (`HasGradientAt f (∇f x) x`), then `f`
is convex on `s` if and only if `∇f` is monotone: `0 ≤ ⟪∇f y - ∇f x, y - x⟫_ℝ` for all
`x, y ∈ s`. -/
theorem kachurovskii_gradient {s : Set H} (hs : Convex ℝ s)
    {f : H → ℝ} {gradf : H → H} (hf : ∀ x ∈ s, HasGradientAt f (gradf x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ ⟪gradf y - gradf x, y - x⟫_ℝ := by
  have hf' : ∀ x ∈ s, HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradf x)) x := hf
  rw [kachurovskii hs hf']
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  have hsub : (InnerProductSpace.toDual ℝ H (gradf y) -
      InnerProductSpace.toDual ℝ H (gradf x)) (y - x) =
      ⟪gradf y - gradf x, y - x⟫_ℝ := by
    simp [inner_sub_left]
  rw [hsub]

/-- **Strict Kachurovskii's Theorem (gradient form on a real Hilbert space)**:
If `f : H → ℝ` has gradient `∇f x` at every `x ∈ s`, then `f` is strictly convex on `s` if
and only if `∇f` is strictly monotone: `0 < ⟪∇f y - ∇f x, y - x⟫_ℝ` for all distinct
`x, y ∈ s`. -/
theorem kachurovskii_strict_gradient {s : Set H} (hs : Convex ℝ s)
    {f : H → ℝ} {gradf : H → H} (hf : ∀ x ∈ s, HasGradientAt f (gradf x) x) :
    StrictConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < ⟪gradf y - gradf x, y - x⟫_ℝ := by
  have hf' : ∀ x ∈ s, HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradf x)) x := hf
  rw [kachurovskii_strict hs hf']
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => imp_congr_right fun _ => ?_
  have hsub : (InnerProductSpace.toDual ℝ H (gradf y) -
      InnerProductSpace.toDual ℝ H (gradf x)) (y - x) =
      ⟪gradf y - gradf x, y - x⟫_ℝ := by
    simp [inner_sub_left]
  rw [hsub]

end InnerProductSpace

end Kachurovskii
