module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Danskin's theorem

This file proves Danskin's theorem (`Q5221089` in the Xerj Math observatory / Mathlib 1000+ list)
for the supremum value function `φ(x) = sSup (Set.range (f x))` over a nonempty compact parameter
space `Y` on an open subset `U` of an arbitrary real normed space `E`:

* `Danskin.valueFun`: `φ x = sSup (Set.range (fun y : Y => f x y))`.
* `Danskin.argmaxSet`: `Y*(x) = {y : Y | f x y = valueFun f x}`.
* `Danskin.danskin_directionalDeriv`: **Danskin's directional derivative theorem** — for `x ∈ U`
  and any direction `d : E`,
  `Tendsto (fun t : ℝ => (valueFun f (x + t • d) - valueFun f x) / t) (𝓝[>] 0) (𝓝 (sSup ((fun y => D x y d) '' argmaxSet f x)))`.
* `Danskin.danskin_hasFDerivAt`: **Danskin's Fréchet differentiability theorem (unique maximizer)**
  — if `argmaxSet f x = {y₀}`, then `HasFDerivAt (valueFun f) (D x y₀) x`.
* `Danskin.danskin_fderiv`: corollary `fderiv ℝ (valueFun f) x = D x y₀` under unique maximizer.
-/

open Filter Topology Metric

public section

namespace Danskin

/-- The supremum value function `φ(x) = sSup {f x y | y : Y}`. -/
noncomputable def valueFun {E Y : Type*} (f : E → Y → ℝ) (x : E) : ℝ :=
  sSup (Set.range (fun y : Y => f x y))

/-- The set of maximizers `Y*(x) = {y : Y | f x y = valueFun f x}`. -/
def argmaxSet {E Y : Type*} (f : E → Y → ℝ) (x : E) : Set Y :=
  {y : Y | f x y = valueFun f x}

end Danskin

end

namespace Danskin

section Helpers

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]

omit [NormedSpace ℝ E] in
private lemma argmaxSet_nonempty {f : E → Y → ℝ} (hf : Continuous (fun p : E × Y => f p.1 p.2))
    (x : E) : (argmaxSet f x).Nonempty := by
  have hcont : Continuous (fun y : Y => f x y) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  refine ⟨y₀, ?_⟩
  show f x y₀ = sSup (Set.range (fun y : Y => f x y))
  have hbdd : BddAbove (Set.range (fun y : Y => f x y)) :=
    ⟨f x y₀, by rintro _ ⟨y, rfl⟩; exact hy₀ (Set.mem_univ y)⟩
  exact le_antisymm (le_csSup hbdd ⟨y₀, rfl⟩)
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hy₀ (Set.mem_univ y)))

omit [NormedSpace ℝ E] in
private lemma le_valueFun {f : E → Y → ℝ} (hf : Continuous (fun p : E × Y => f p.1 p.2))
    (x : E) (y : Y) : f x y ≤ valueFun f x := by
  have hcont : Continuous (fun y : Y => f x y) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  have hbdd : BddAbove (Set.range (fun y : Y => f x y)) :=
    ⟨f x y₀, by rintro _ ⟨y', rfl⟩; exact hy₀ (Set.mem_univ y')⟩
  exact le_csSup hbdd ⟨y, rfl⟩

omit [NormedSpace ℝ E] [Nonempty Y] in
private lemma argmaxSet_isCompact {f : E → Y → ℝ} (hf : Continuous (fun p : E × Y => f p.1 p.2))
    (x : E) : IsCompact (argmaxSet f x) := by
  have hcont : Continuous (fun y : Y => f x y) := hf.comp (continuous_const.prodMk continuous_id)
  have hclosed : IsClosed (argmaxSet f x) := isClosed_eq hcont continuous_const
  exact hclosed.isCompact

omit [NormedSpace ℝ E] in
/-- Uniform continuity in `x` near `x₀` across the compact parameter space `Y`:
for any `η > 0`, there exists `δ > 0` such that `dist z x₀ < δ → ∀ y : Y, |f z y - f x₀ y| < η`. -/
private lemma exists_ball_uniform_approx {f : E → Y → ℝ}
    (hf : Continuous (fun p : E × Y => f p.1 p.2)) (x₀ : E) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.ball x₀ δ, ∀ y : Y, |f z y - f x₀ y| < η := by
  have hloc : ∀ y : Y, ∃ (δ : ℝ) (V : Set Y),
      0 < δ ∧ IsOpen V ∧ y ∈ V ∧ ∀ z ∈ Metric.ball x₀ δ, ∀ y' ∈ V, |f z y' - f x₀ y'| < η := by
    intro y
    have hcont_at : ContinuousAt (fun p : E × Y => f p.1 p.2 - f x₀ p.2) (x₀, y) :=
      (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).continuousAt
    have hmem : {p : E × Y | |f p.1 p.2 - f x₀ p.2| < η} ∈ 𝓝 (x₀, y) := by
      have h0 : |f x₀ y - f x₀ y| < η := by simpa using hη
      exact hcont_at.abs.eventually (gt_mem_nhds h0)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨A, hA, B, hB, hAB⟩ := hmem
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hA
    obtain ⟨V, hVB, hV_open, hyV⟩ := mem_nhds_iff.mp hB
    exact ⟨δ, V, hδ, hV_open, hyV, fun z hz y' hy' => hAB (Set.mk_mem_prod (hball hz) (hVB hy'))⟩
  choose δ V hδ_pos hV_open hyV hbound using hloc
  have hcover : (Set.univ : Set Y) ⊆ ⋃ y : Y, V y := fun y _ => Set.mem_iUnion.mpr ⟨y, hyV y⟩
  obtain ⟨S, hS_cover⟩ := isCompact_univ.elim_finite_subcover V hV_open hcover
  have hSne : S.Nonempty := by
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hmem : y₀ ∈ ⋃ y ∈ S, V y := hS_cover (Set.mem_univ y₀)
    obtain ⟨y, hyS, _⟩ := Set.mem_iUnion₂.mp hmem
    exact ⟨y, hyS⟩
  let δ₀ : ℝ := S.inf' hSne δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hSne).mpr fun y _ => hδ_pos y
  refine ⟨δ₀, hδ₀_pos, fun z hz y => ?_⟩
  obtain ⟨y₁, hy₁S, hyV₁⟩ := Set.mem_iUnion₂.mp (hS_cover (Set.mem_univ y))
  have hz₁ : z ∈ Metric.ball x₀ (δ y₁) :=
    Metric.ball_subset_ball (Finset.inf'_le δ hy₁S) hz
  exact hbound y₁ z hz₁ y hyV₁

omit [NormedSpace ℝ E] in
/-- Upper hemicontinuity of `argmaxSet f`: for any open neighborhood `V` of `argmaxSet f x₀`,
there exists `δ > 0` such that `∀ z ∈ Metric.ball x₀ δ, argmaxSet f z ⊆ V`. -/
private lemma exists_ball_argmaxSet_subset {f : E → Y → ℝ}
    (hf : Continuous (fun p : E × Y => f p.1 p.2)) {x₀ : E} {V : Set Y}
    (hV_open : IsOpen V) (hV_sub : argmaxSet f x₀ ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.ball x₀ δ, argmaxSet f z ⊆ V := by
  by_cases hK : Vᶜ.Nonempty
  · have hK_comp : IsCompact Vᶜ := hV_open.isClosed_compl.isCompact
    have hcont : Continuous (fun y : Y => f x₀ y) := hf.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y_max, hy_maxK, hy_max⟩ := hK_comp.exists_isMaxOn hK hcont.continuousOn
    have hlt : f x₀ y_max < valueFun f x₀ := by
      refine lt_of_le_of_ne (le_valueFun hf x₀ y_max) fun heq => ?_
      exact hy_maxK (hV_sub heq)
    let η : ℝ := (valueFun f x₀ - f x₀ y_max) / 3
    have hη_pos : 0 < η := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_ball_uniform_approx hf x₀ hη_pos
    obtain ⟨y₀, hy₀⟩ := argmaxSet_nonempty hf x₀
    refine ⟨δ, hδ_pos, fun z hz y hy_arg => ?_⟩
    by_contra hy_notV
    have h1 : f x₀ y ≤ f x₀ y_max := hy_max hy_notV
    have h2 : |f z y - f x₀ y| < η := hδ z hz y
    have h3 : |f z y₀ - f x₀ y₀| < η := hδ z hz y₀
    have h4 : f z y₀ ≤ valueFun f z := le_valueFun hf z y₀
    have h5 : f z y = valueFun f z := hy_arg
    have h6 : f x₀ y₀ = valueFun f x₀ := hy₀
    dsimp only [η] at h2 h3
    linarith [(abs_lt.mp h2).2, (abs_lt.mp h3).1]
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hK
    exact ⟨1, zero_lt_one, fun _ _ _ _ => hK ▸ Set.mem_univ _⟩

omit [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y] in
/-- Mean value theorem along a line segment `s ↦ f (x + s • d) y` for `s ∈ [0, t]` (`0 < t`). -/
private lemma exists_slope_eq_fderiv {U : Set E} {f : E → Y → ℝ} {D : E → Y → (E →L[ℝ] ℝ)}
    (hD : ∀ x ∈ U, ∀ y : Y, HasFDerivAt (fun z => f z y) (D x y) x)
    {x d : E} {t : ℝ} (ht : 0 < t)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) t, x + s • d ∈ U) (y : Y) :
    ∃ s ∈ Set.Ioo (0 : ℝ) t, (f (x + t • d) y - f x y) / t = D (x + s • d) y d := by
  let g : ℝ → ℝ := fun s => f (x + s • d) y
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (D (x + s • d) y d) s := fun s hs => by
    have hline : HasDerivAt (fun r : ℝ => x + r • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add x
    exact (hD (x + s • d) (hseg s hs) y).comp_hasDerivAt s hline
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) t) := fun s hs =>
    (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope g (fun s => D (x + s • d) y d) ht hcont
    (fun s hs => hderiv s (Set.Ioo_subset_Icc_self hs))
  refine ⟨s, hs, ?_⟩
  simpa [g] using hslope.symm

end Helpers

end Danskin

public section

namespace Danskin

section Main

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]

/-- **Danskin's theorem (directional derivative form)**: let `Y` be a nonempty compact topological
space, `U ⊆ E` an open subset of a real normed space `E`, `f : E → Y → ℝ` jointly continuous with
jointly continuous Fréchet derivative `D : E → Y → (E →L[ℝ] ℝ)` on `U`. Then for every `x ∈ U` and
every direction `d : E`, the right directional derivative of `valueFun f` at `x` in direction `d`
exists and equals `sSup ((fun y => D x y d) '' argmaxSet f x)`. -/
theorem danskin_directionalDeriv {U : Set E} (hU : IsOpen U)
    {f : E → Y → ℝ} {D : E → Y → (E →L[ℝ] ℝ)}
    (hf_cont : Continuous (fun p : E × Y => f p.1 p.2))
    (hD_hasFDeriv : ∀ x ∈ U, ∀ y : Y, HasFDerivAt (fun z => f z y) (D x y) x)
    (hD_cont : Continuous (fun p : E × Y => D p.1 p.2))
    {x : E} (hx : x ∈ U) (d : E) :
    Tendsto (fun t : ℝ => (valueFun f (x + t • d) - valueFun f x) / t) (𝓝[>] 0)
      (𝓝 (sSup ((fun y => D x y d) '' argmaxSet f x))) := by
  set M : ℝ := sSup ((fun y => D x y d) '' argmaxSet f x)
  have harg_ne : (argmaxSet f x).Nonempty := argmaxSet_nonempty hf_cont x
  have harg_comp : IsCompact (argmaxSet f x) := argmaxSet_isCompact hf_cont x
  have hDd_cont : Continuous (fun p : E × Y => D p.1 p.2 d) :=
    (ContinuousLinearMap.apply ℝ ℝ d).continuous.comp hD_cont
  have hDd_y_cont : Continuous (fun y : Y => D x y d) :=
    hDd_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y_star, hy_star, hy_star_max⟩ := harg_comp.exists_isMaxOn harg_ne hDd_y_cont.continuousOn
  have hM_eq : M = D x y_star d := by
    dsimp only [M]
    have hbdd : BddAbove ((fun y => D x y d) '' argmaxSet f x) :=
      ⟨D x y_star d, by rintro _ ⟨y, hy, rfl⟩; exact hy_star_max hy⟩
    exact le_antisymm
      (csSup_le (harg_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hy_star_max hy))
      (le_csSup hbdd ⟨y_star, hy_star, rfl⟩)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Lower bound: `(φ (x + t • d) - φ x) / t > M - ε` for small `t > 0` using `y_star`.
  have hlo_tend : Tendsto (fun t : ℝ => (f (x + t • d) y_star - f x y_star) / t) (𝓝[>] 0) (𝓝 M) := by
    rw [hM_eq]
    have hline : HasDerivAt (fun t : ℝ => f (x + t • d) y_star) (D x y_star d) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
      have h0 : HasFDerivAt (fun z => f z y_star) (D x y_star) (x + (0 : ℝ) • d) := by
        simpa using hD_hasFDeriv x hx y_star
      exact h0.comp_hasDerivAt 0 h1
    have hslope := hline.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using hslope
  obtain ⟨δ_lo, hδ_lo_pos, hδ_lo⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlo_tend ε hε
  -- Upper bound: cover `argmaxSet f x` by neighborhoods where `D z y d < M + ε`.
  have hloc_hi : ∀ y ∈ argmaxSet f x, ∃ (δ : ℝ) (V : Set Y),
      0 < δ ∧ IsOpen V ∧ y ∈ V ∧ ∀ z ∈ Metric.ball x δ, ∀ y' ∈ V, D z y' d < M + ε := by
    intro y hy
    have hle : D x y d ≤ M := by
      rw [hM_eq]; exact hy_star_max hy
    have hmem : {p : E × Y | D p.1 p.2 d < M + ε} ∈ 𝓝 (x, y) :=
      hDd_cont.continuousAt.eventually (gt_mem_nhds (by linarith))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨A, hA, B, hB, hAB⟩ := hmem
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hA
    obtain ⟨V, hVB, hV_open, hyV⟩ := mem_nhds_iff.mp hB
    exact ⟨δ, V, hδ, hV_open, hyV, fun z hz y' hy' => hAB (Set.mk_mem_prod (hball hz) (hVB hy'))⟩
  classical
  choose δ_y V_y hδ_y_pos hV_y_open hy_in hV_y_lt using hloc_hi
  have hcover : argmaxSet f x ⊆
      ⋃ y ∈ argmaxSet f x, (if hy : y ∈ argmaxSet f x then V_y y hy else ∅) := by
    intro y hy
    refine Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩
    simp only [hy, ↓reduceDIte]
    exact hy_in y hy
  obtain ⟨S, hS_sub, hS_fin, hS_cover⟩ := harg_comp.elim_finite_subcover_image
    (fun y hy => by simp only [hy, ↓reduceDIte]; exact hV_y_open y hy) hcover
  have hS_ne : hS_fin.toFinset.Nonempty := by
    obtain ⟨y, hy⟩ := harg_ne
    obtain ⟨y₁, hy₁S, _⟩ := Set.mem_iUnion₂.mp (hS_cover hy)
    exact ⟨y₁, hS_fin.mem_toFinset.mpr hy₁S⟩
  let V : Set Y := ⋃ y ∈ S, (if hy : y ∈ argmaxSet f x then V_y y hy else ∅)
  have hV_open : IsOpen V := isOpen_biUnion fun y hyS => by
    have hy := hS_sub hyS
    simp only [hy, ↓reduceDIte]
    exact hV_y_open y hy
  let δ₁ : ℝ := hS_fin.toFinset.inf' hS_ne (fun y => if hy : y ∈ argmaxSet f x then δ_y y hy else 1)
  have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff hS_ne).mpr fun y hy => by
    have hy' : y ∈ argmaxSet f x := hS_sub (hS_fin.mem_toFinset.mp hy)
    simp only [hy', ↓reduceDIte]
    exact hδ_y_pos y hy'
  have hV_bound : ∀ z ∈ Metric.ball x δ₁, ∀ y ∈ V, D z y d < M + ε := by
    intro z hz y hyV
    obtain ⟨y₁, hy₁S, hyV₁⟩ := Set.mem_iUnion₂.mp hyV
    have hy₁ : y₁ ∈ argmaxSet f x := hS_sub hy₁S
    simp only [hy₁, ↓reduceDIte] at hyV₁
    have hδ_le : δ₁ ≤ δ_y y₁ hy₁ := by
      have h1 : δ₁ ≤ (if hy : y₁ ∈ argmaxSet f x then δ_y y₁ hy else 1) :=
        Finset.inf'_le (fun y => if hy : y ∈ argmaxSet f x then δ_y y hy else 1)
          (hS_fin.mem_toFinset.mpr hy₁S)
      simp only [hy₁, ↓reduceDIte] at h1
      exact h1
    exact hV_y_lt y₁ hy₁ z (Metric.ball_subset_ball hδ_le hz) y hyV₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_ball_argmaxSet_subset hf_cont hV_open hS_cover
  obtain ⟨δ_U, hδ_U_pos, hδ_U⟩ := Metric.isOpen_iff.mp hU x hx
  let r : ℝ := min δ₁ (min δ₂ δ_U)
  have hr_pos : 0 < r := lt_min hδ₁_pos (lt_min hδ₂_pos hδ_U_pos)
  let δ_final : ℝ := min δ_lo (r / (‖d‖ + 1))
  have hδ_final_pos : 0 < δ_final := lt_min hδ_lo_pos (by positivity)
  refine ⟨δ_final, hδ_final_pos, fun t ht_pos ht_dist => ?_⟩
  have ht_pos' : 0 < t := ht_pos
  have ht_lt_final : t < δ_final := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos'] at ht_dist
  have ht_lt_lo : t < δ_lo := lt_of_lt_of_le ht_lt_final (min_le_left _ _)
  have ht_norm_lt : t * ‖d‖ < r := by
    have h1 : t < r / (‖d‖ + 1) := lt_of_lt_of_le ht_lt_final (min_le_right _ _)
    have h2 : t * (‖d‖ + 1) < r := (lt_div_iff₀ (by positivity : 0 < ‖d‖ + 1)).mp h1
    nlinarith [norm_nonneg d]
  -- Lower bound on `(φ (x + t • d) - φ x) / t`.
  have hlo : M - ε < (valueFun f (x + t • d) - valueFun f x) / t := by
    have h1 := hδ_lo ht_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos']; exact ht_lt_lo)
    rw [Real.dist_eq] at h1
    have hle : (f (x + t • d) y_star - f x y_star) / t ≤ (valueFun f (x + t • d) - valueFun f x) / t := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt ht_pos')
      have hge := le_valueFun hf_cont (x + t • d) y_star
      have heq : f x y_star = valueFun f x := hy_star
      linarith
    linarith [(abs_lt.mp h1).1]
  -- Upper bound on `(φ (x + t • d) - φ x) / t`.
  have hhi : (valueFun f (x + t • d) - valueFun f x) / t < M + ε := by
    have hball_seg : ∀ s ∈ Set.Icc (0 : ℝ) t, x + s • d ∈ Metric.ball x r := fun s hs => by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      have h1 : s * ‖d‖ ≤ t * ‖d‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg d)
      linarith
    have hxt_r : x + t • d ∈ Metric.ball x r := hball_seg t ⟨le_of_lt ht_pos', le_refl t⟩
    obtain ⟨y_t, hy_t⟩ := argmaxSet_nonempty hf_cont (x + t • d)
    have hy_t_V : y_t ∈ V := hδ₂ (x + t • d)
      (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hxt_r) hy_t
    have hseg_U : ∀ s ∈ Set.Icc (0 : ℝ) t, x + s • d ∈ U := fun s hs =>
      hδ_U (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) (hball_seg s hs))
    obtain ⟨s, hs, hslope⟩ := exists_slope_eq_fderiv hD_hasFDeriv ht_pos' hseg_U y_t
    have hle : (valueFun f (x + t • d) - valueFun f x) / t ≤ (f (x + t • d) y_t - f x y_t) / t := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt ht_pos')
      have h1 : f (x + t • d) y_t = valueFun f (x + t • d) := hy_t
      have h2 : f x y_t ≤ valueFun f x := le_valueFun hf_cont x y_t
      linarith
    have hxs_δ₁ : x + s • d ∈ Metric.ball x δ₁ :=
      Metric.ball_subset_ball (min_le_left _ _) (hball_seg s (Set.Ioo_subset_Icc_self hs))
    have hlt := hV_bound (x + s • d) hxs_δ₁ y_t hy_t_V
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Danskin's theorem (Fréchet differentiability for unique maximizer)**: under the hypotheses of
Danskin's theorem, if `y₀ : Y` is the unique maximizer of `y ↦ f x y` (`argmaxSet f x = {y₀}`),
then `valueFun f` is Fréchet differentiable at `x` with derivative `D x y₀`. -/
theorem danskin_hasFDerivAt {U : Set E} (hU : IsOpen U)
    {f : E → Y → ℝ} {D : E → Y → (E →L[ℝ] ℝ)}
    (hf_cont : Continuous (fun p : E × Y => f p.1 p.2))
    (hD_hasFDeriv : ∀ x ∈ U, ∀ y : Y, HasFDerivAt (fun z => f z y) (D x y) x)
    (hD_cont : Continuous (fun p : E × Y => D p.1 p.2))
    {x : E} (hx : x ∈ U) {y₀ : Y} (huniq : argmaxSet f x = {y₀}) :
    HasFDerivAt (valueFun f) (D x y₀) x := by
  have hy₀ : f x y₀ = valueFun f x := by
    have : y₀ ∈ argmaxSet f x := by rw [huniq]; exact Set.mem_singleton y₀
    exact this
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hmem_D : {p : E × Y | ‖D p.1 p.2 - D x y₀‖ < c} ∈ 𝓝 (x, y₀) := by
    have hcont_sub : ContinuousAt (fun p : E × Y => ‖D p.1 p.2 - D x y₀‖) (x, y₀) :=
      (hD_cont.sub continuous_const).norm.continuousAt
    exact hcont_sub.eventually (gt_mem_nhds (by simpa using hc))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem_D
  obtain ⟨A, hA, B, hB, hAB⟩ := hmem_D
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨V, hVB, hV_open, hy₀V⟩ := mem_nhds_iff.mp hB
  have hV_sub : argmaxSet f x ⊆ V := by rw [huniq]; exact Set.singleton_subset_iff.mpr hy₀V
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_ball_argmaxSet_subset hf_cont hV_open hV_sub
  obtain ⟨δ_U, hδ_U_pos, hδ_U⟩ := Metric.isOpen_iff.mp hU x hx
  let δ : ℝ := min δ₁ (min δ₂ δ_U)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ_U_pos)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  by_cases hh0 : h = 0
  · subst hh0; simp
  · have hseg_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • h ∈ Metric.ball x δ := fun s hs => by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg h) hs.2) hh
    have hseg_U : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • h ∈ U := fun s hs =>
      hδ_U (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) (hseg_ball s hs))
    have hxh_δ₂ : x + h ∈ Metric.ball x δ₂ := by
      simpa using Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))
        (hseg_ball 1 ⟨zero_le_one, le_refl 1⟩)
    -- Lower bound via `y₀`.
    obtain ⟨s₁, hs₁, hslope₁⟩ := exists_slope_eq_fderiv hD_hasFDeriv zero_lt_one hseg_U y₀
    rw [one_smul, div_one] at hslope₁
    have hlo_diff : -c * ‖h‖ ≤ valueFun f (x + h) - valueFun f x - D x y₀ h := by
      have h1 : f (x + h) y₀ - f x y₀ ≤ valueFun f (x + h) - valueFun f x := by
        linarith [le_valueFun hf_cont (x + h) y₀]
      have h2 : (D (x + s₁ • h) y₀ - D x y₀) h = D (x + s₁ • h) y₀ h - D x y₀ h := by simp
      have hmem1 : x + s₁ • h ∈ A :=
        hball₁ (Metric.ball_subset_ball (min_le_left _ _) (hseg_ball s₁ (Set.Ioo_subset_Icc_self hs₁)))
      have hnorm_D := hAB (Set.mk_mem_prod hmem1 (hVB hy₀V))
      have h3 : |D (x + s₁ • h) y₀ h - D x y₀ h| ≤ ‖D (x + s₁ • h) y₀ - D x y₀‖ * ‖h‖ := by
        rw [← h2, ← Real.norm_eq_abs]
        exact (D (x + s₁ • h) y₀ - D x y₀).le_opNorm h
      have h4 : ‖D (x + s₁ • h) y₀ - D x y₀‖ * ‖h‖ ≤ c * ‖h‖ :=
        mul_le_mul_of_nonneg_right (le_of_lt hnorm_D) (norm_nonneg h)
      linarith [(abs_le.mp (le_trans h3 h4)).1]
    -- Upper bound via `y_h ∈ argmaxSet f (x + h) ⊆ V`.
    obtain ⟨y_h, hy_h⟩ := argmaxSet_nonempty hf_cont (x + h)
    have hy_h_V : y_h ∈ V := hδ₂ (x + h) hxh_δ₂ hy_h
    obtain ⟨s₂, hs₂, hslope₂⟩ := exists_slope_eq_fderiv hD_hasFDeriv zero_lt_one hseg_U y_h
    rw [one_smul, div_one] at hslope₂
    have hhi_diff : valueFun f (x + h) - valueFun f x - D x y₀ h ≤ c * ‖h‖ := by
      have h1 : valueFun f (x + h) - valueFun f x ≤ f (x + h) y_h - f x y_h := by
        have hy_h_eq : f (x + h) y_h = valueFun f (x + h) := hy_h
        linarith [le_valueFun hf_cont x y_h]
      have h2 : (D (x + s₂ • h) y_h - D x y₀) h = D (x + s₂ • h) y_h h - D x y₀ h := by simp
      have hmem1 : x + s₂ • h ∈ A :=
        hball₁ (Metric.ball_subset_ball (min_le_left _ _) (hseg_ball s₂ (Set.Ioo_subset_Icc_self hs₂)))
      have hnorm_D := hAB (Set.mk_mem_prod hmem1 (hVB hy_h_V))
      have h3 : |D (x + s₂ • h) y_h h - D x y₀ h| ≤ ‖D (x + s₂ • h) y_h - D x y₀‖ * ‖h‖ := by
        rw [← h2, ← Real.norm_eq_abs]
        exact (D (x + s₂ • h) y_h - D x y₀).le_opNorm h
      have h4 : ‖D (x + s₂ • h) y_h - D x y₀‖ * ‖h‖ ≤ c * ‖h‖ :=
        mul_le_mul_of_nonneg_right (le_of_lt hnorm_D) (norm_nonneg h)
      linarith [(abs_le.mp (le_trans h3 h4)).2]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, hhi_diff⟩

/-- **Danskin's theorem (`fderiv` corollary)**: when `argmaxSet f x = {y₀}`,
`fderiv ℝ (valueFun f) x = D x y₀`. -/
theorem danskin_fderiv {U : Set E} (hU : IsOpen U)
    {f : E → Y → ℝ} {D : E → Y → (E →L[ℝ] ℝ)}
    (hf_cont : Continuous (fun p : E × Y => f p.1 p.2))
    (hD_hasFDeriv : ∀ x ∈ U, ∀ y : Y, HasFDerivAt (fun z => f z y) (D x y) x)
    (hD_cont : Continuous (fun p : E × Y => D p.1 p.2))
    {x : E} (hx : x ∈ U) {y₀ : Y} (huniq : argmaxSet f x = {y₀}) :
    fderiv ℝ (valueFun f) x = D x y₀ :=
  (danskin_hasFDerivAt hU hf_cont hD_hasFDeriv hD_cont hx huniq).fderiv

end Main

end Danskin

end
