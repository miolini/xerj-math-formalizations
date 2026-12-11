module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Holmström's Theorem — Moral Hazard in Teams (Xerj Math Q3984020)

This file formalizes Holmström's (1982) impossibility theorem on moral hazard in teams
(*Bell Journal of Economics* 13(2), 324–340) together with its budget-breaker resolution:

1. **Differentiable impossibility (`holmstrom_differentiable`)**: In a team of `n ≥ 2` agents
   with differentiable team output `x(a)` (`∂x/∂a_i ≠ 0`) and differentiable effort costs
   `c_i(a_i)`, no budget-balanced (`∑ i, s i y = y`) differentiable sharing rule `s` can
   implement a Pareto-efficient effort profile `a₀` as a Nash equilibrium.
2. **General non-differentiable impossibility (`holmstrom_nondifferentiable`)**: The same
   impossibility holds for *arbitrary* (possibly discontinuous, non-differentiable)
   budget-balanced sharing rules `s`, provided `∂x/∂a_i > 0` at `a₀`.
3. **Budget-breaker resolution (`holmstrom_budget_breaker`)**: Relaxing budget balance to
   weak budget balance (`∑ i, s i y ≤ y`, with exact balance `∑ i, s i (x a₀) = x a₀` on
   equilibrium), there exists an explicit sharing rule implementing any Pareto-efficient
   profile `a₀` as a Nash equilibrium.
-/

public section

namespace Holmstrom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sharing rule `s : ι → ℝ → ℝ` is budget-balanced if the shares sum to total output `y`. -/
def IsBudgetBalanced (s : ι → ℝ → ℝ) : Prop :=
  ∀ y : ℝ, ∑ i : ι, s i y = y

/-- A sharing rule `s : ι → ℝ → ℝ` is weakly budget-balanced if the shares never exceed `y`. -/
def IsWeaklyBudgetBalanced (s : ι → ℝ → ℝ) : Prop :=
  ∀ y : ℝ, ∑ i : ι, s i y ≤ y

/-- Effort profile `a₀` is a Nash equilibrium under output `x`, costs `c`, and sharing rule `s`. -/
def IsNashEquilibrium (x : (ι → ℝ) → ℝ) (c : ι → ℝ → ℝ) (s : ι → ℝ → ℝ) (a₀ : ι → ℝ) : Prop :=
  ∀ i : ι, ∀ t : ℝ, s i (x (Function.update a₀ i t)) - c i t ≤ s i (x a₀) - c i (a₀ i)

/-- Effort profile `a₀` is Pareto-efficient (maximizes total net surplus `x(a) - ∑ i, c_i(a_i)`). -/
def IsParetoEfficient (x : (ι → ℝ) → ℝ) (c : ι → ℝ → ℝ) (a₀ : ι → ℝ) : Prop :=
  ∀ a : ι → ℝ, x a - ∑ i : ι, c i (a i) ≤ x a₀ - ∑ i : ι, c i (a₀ i)

/-- First-order condition for Pareto efficiency: marginal team product equals marginal cost. -/
lemma pareto_foc {x : (ι → ℝ) → ℝ} {c : ι → ℝ → ℝ} {a₀ : ι → ℝ} {dx dc : ι → ℝ}
    (hP : IsParetoEfficient x c a₀)
    (hx : ∀ i, HasDerivAt (fun t => x (Function.update a₀ i t)) (dx i) (a₀ i))
    (hc : ∀ i, HasDerivAt (c i) (dc i) (a₀ i)) :
    ∀ i, dx i = dc i := by
  intro i
  have hmax : IsLocalMax (fun t => x (Function.update a₀ i t) - c i t) (a₀ i) := by
    refine Filter.Eventually.of_forall fun t => ?_
    have hle := hP (Function.update a₀ i t)
    have hsum : ∑ j : ι, c j (Function.update a₀ i t j) - ∑ j : ι, c j (a₀ j) =
        c i t - c i (a₀ i) := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Function.update_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have heq : Function.update a₀ i (a₀ i) = a₀ := Function.update_eq_self i a₀
    dsimp only
    rw [heq]
    linarith
  have hderiv : HasDerivAt (fun t => x (Function.update a₀ i t) - c i t) (dx i - dc i) (a₀ i) :=
    (hx i).sub (hc i)
  have h0 := hmax.hasDerivAt_eq_zero hderiv
  linarith

omit [Fintype ι] in
/-- First-order condition for Nash equilibrium under differentiable sharing rules. -/
lemma nash_foc {x : (ι → ℝ) → ℝ} {c : ι → ℝ → ℝ} {s : ι → ℝ → ℝ} {a₀ : ι → ℝ}
    {dx dc ds : ι → ℝ}
    (hN : IsNashEquilibrium x c s a₀)
    (hx : ∀ i, HasDerivAt (fun t => x (Function.update a₀ i t)) (dx i) (a₀ i))
    (hc : ∀ i, HasDerivAt (c i) (dc i) (a₀ i))
    (hs : ∀ i, HasDerivAt (s i) (ds i) (x a₀)) :
    ∀ i, ds i * dx i = dc i := by
  intro i
  have hmax : IsLocalMax (fun t => s i (x (Function.update a₀ i t)) - c i t) (a₀ i) := by
    refine Filter.Eventually.of_forall fun t => ?_
    have heq : Function.update a₀ i (a₀ i) = a₀ := Function.update_eq_self i a₀
    dsimp only
    rw [heq]
    exact hN i t
  have hcomp : HasDerivAt (fun t => s i (x (Function.update a₀ i t))) (ds i * dx i) (a₀ i) := by
    have h1 : HasDerivAt (s i) (ds i) (x (Function.update a₀ i (a₀ i))) := by
      simpa [Function.update_eq_self] using hs i
    exact h1.comp (a₀ i) (hx i)
  have h0 := hmax.hasDerivAt_eq_zero (hcomp.sub (hc i))
  linarith

/-- **Holmström's theorem (differentiable sharing rules)**:
In a team of `n ≥ 2` agents with nonzero marginal products `dx i ≠ 0`, no budget-balanced
differentiable sharing rule can implement a Pareto-efficient effort profile as a Nash
equilibrium. -/
theorem holmstrom_differentiable {x : (ι → ℝ) → ℝ} {c : ι → ℝ → ℝ} {s : ι → ℝ → ℝ}
    {a₀ : ι → ℝ} {dx dc ds : ι → ℝ}
    (hn : 2 ≤ Fintype.card ι)
    (hBB : IsBudgetBalanced s)
    (hx : ∀ i, HasDerivAt (fun t => x (Function.update a₀ i t)) (dx i) (a₀ i))
    (hdx : ∀ i, dx i ≠ 0)
    (hc : ∀ i, HasDerivAt (c i) (dc i) (a₀ i))
    (hs : ∀ i, HasDerivAt (s i) (ds i) (x a₀))
    (hP : IsParetoEfficient x c a₀)
    (hN : IsNashEquilibrium x c s a₀) : False := by
  have hpfoc := pareto_foc hP hx hc
  have hnfoc := nash_foc hN hx hc hs
  have hds1 : ∀ i, ds i = 1 := by
    intro i
    have h1 := hpfoc i
    have h2 := hnfoc i
    have h3 : (ds i - 1) * dx i = 0 := by linarith
    have h4 := (mul_eq_zero.mp h3).resolve_right (hdx i)
    linarith
  have hsum_deriv : HasDerivAt (fun y => ∑ i : ι, s i y) (∑ i : ι, ds i) (x a₀) :=
    HasDerivAt.fun_sum fun i _ => hs i
  have hid_deriv : HasDerivAt (fun y : ℝ => y) 1 (x a₀) := hasDerivAt_id (x a₀)
  have hfun_eq : (fun y => ∑ i : ι, s i y) = (fun y => y) := funext hBB
  rw [hfun_eq] at hsum_deriv
  have hsum1 : ∑ i : ι, ds i = 1 := hsum_deriv.unique hid_deriv
  have hcard : ∑ i : ι, ds i = (Fintype.card ι : ℝ) := by
    simp [hds1]
  have hcard_ge : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  linarith

/-- **Holmström's theorem (general non-differentiable sharing rules)**:
Even without any differentiability or continuity assumption on the sharing rule `s`,
if `n ≥ 2` and each agent's unilateral output `t ↦ x (update a₀ i t)` is continuous in a
neighborhood of `a₀ i` with positive derivative `dx i > 0` at `a₀ i`, then no budget-balanced
sharing rule can implement a Pareto-efficient effort profile `a₀` as a Nash equilibrium. -/
theorem holmstrom_nondifferentiable {x : (ι → ℝ) → ℝ} {c : ι → ℝ → ℝ} {s : ι → ℝ → ℝ}
    {a₀ : ι → ℝ} {dx dc : ι → ℝ}
    (hn : 2 ≤ Fintype.card ι)
    (hBB : IsBudgetBalanced s)
    (hx_cont : ∀ i, Continuous (fun t => x (Function.update a₀ i t)))
    (hx : ∀ i, HasDerivAt (fun t => x (Function.update a₀ i t)) (dx i) (a₀ i))
    (hdx : ∀ i, 0 < dx i)
    (hc : ∀ i, HasDerivAt (c i) (dc i) (a₀ i))
    (hP : IsParetoEfficient x c a₀)
    (hN : IsNashEquilibrium x c s a₀) : False := by
  have hpfoc := pareto_foc hP hx hc
  -- For each agent `i`, there is `δ_i > 0` such that for all `δ ∈ (0, δ_i]`,
  -- `s i (x a₀) - s i (x a₀ - δ) > (3 / 4) * δ`.
  have hagent : ∀ i : ι, ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → (3 / 4 : ℝ) * δ < s i (x a₀) - s i (x a₀ - δ) := by
    intro i
    set f : ℝ → ℝ := fun t => x (Function.update a₀ i t)
    have hf_eq : f (a₀ i) = x a₀ := by simp [f, Function.update_eq_self]
    have hfx : HasDerivAt f (dx i) (a₀ i) := hx i
    have hfc : HasDerivAt (c i) (dx i) (a₀ i) := by rw [hpfoc i]; exact hc i
    -- Choose `ε > 0` so that `(dx i - ε) / (dx i + ε) > 3 / 4`, i.e., `ε = dx i / 8`.
    set ε : ℝ := dx i / 8
    have hε : 0 < ε := by dsimp [ε]; have := hdx i; positivity
    -- From `HasDerivAt f (dx i) (a₀ i)` and `HasDerivAt (c i) (dx i) (a₀ i)`:
    have hf_lim := (hasDerivAt_iff_tendsto_slope.mp hfx)
    have hc_lim := (hasDerivAt_iff_tendsto_slope.mp hfc)
    rw [Metric.tendsto_nhdsWithin_nhds] at hf_lim hc_lim
    obtain ⟨η₁, hη₁, hη₁_bound⟩ := hf_lim ε hε
    obtain ⟨η₂, hη₂, hη₂_bound⟩ := hc_lim ε hε
    set η : ℝ := min η₁ η₂ / 2
    have hη : 0 < η := by positivity
    have hη_lt₁ : η < η₁ := by
      have : min η₁ η₂ ≤ η₁ := min_le_left _ _
      dsimp only [η]; linarith
    have hη_lt₂ : η < η₂ := by
      have : min η₁ η₂ ≤ η₂ := min_le_right _ _
      dsimp only [η]; linarith
    -- For any `h ∈ (0, η]`, `f (a₀ i) - f (a₀ i - h) ∈ ((dx i - ε) * h, (dx i + ε) * h)`
    -- and `c i (a₀ i) - c i (a₀ i - h) > (dx i - ε) * h`.
    have hf_step : ∀ h : ℝ, 0 < h → h ≤ η →
        (dx i - ε) * h < f (a₀ i) - f (a₀ i - h) ∧
        f (a₀ i) - f (a₀ i - h) < (dx i + ε) * h := by
      intro h hh hle
      have hne : a₀ i - h ≠ a₀ i := by linarith
      have hdist : dist (a₀ i - h) (a₀ i) < η₁ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hh]
        linarith
      have hbd := hη₁_bound (Set.mem_compl_singleton_iff.mpr hne) hdist
      rw [Real.dist_eq, slope_def_field] at hbd
      have hslope : (f (a₀ i - h) - f (a₀ i)) / (a₀ i - h - a₀ i) =
          (f (a₀ i) - f (a₀ i - h)) / h := by
        have : a₀ i - h - a₀ i = -h := by ring
        rw [this, div_neg, neg_div', neg_sub]
      rw [hslope, abs_lt] at hbd
      constructor
      · have := (lt_div_iff₀ hh).mp (by linarith : dx i - ε < (f (a₀ i) - f (a₀ i - h)) / h)
        linarith
      · have := (div_lt_iff₀ hh).mp (by linarith : (f (a₀ i) - f (a₀ i - h)) / h < dx i + ε)
        linarith
    have hc_step : ∀ h : ℝ, 0 < h → h ≤ η →
        (dx i - ε) * h < c i (a₀ i) - c i (a₀ i - h) := by
      intro h hh hle
      have hne : a₀ i - h ≠ a₀ i := by linarith
      have hdist : dist (a₀ i - h) (a₀ i) < η₂ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hh]
        linarith
      have hbd := hη₂_bound (Set.mem_compl_singleton_iff.mpr hne) hdist
      rw [Real.dist_eq, slope_def_field] at hbd
      have hslope : (c i (a₀ i - h) - c i (a₀ i)) / (a₀ i - h - a₀ i) =
          (c i (a₀ i) - c i (a₀ i - h)) / h := by
        have : a₀ i - h - a₀ i = -h := by ring
        rw [this, div_neg, neg_div', neg_sub]
      rw [hslope, abs_lt] at hbd
      have := (lt_div_iff₀ hh).mp (by linarith : dx i - ε < (c i (a₀ i) - c i (a₀ i - h)) / h)
      linarith
    -- Set `δ₀ := (dx i - ε) * η > 0`; by IVT, for every `δ ∈ (0, δ₀]` there exists
    -- `t ∈ [a₀ i - η, a₀ i]` with `f t = x a₀ - δ`.
    refine ⟨(dx i - ε) * η, mul_pos (by dsimp [ε]; linarith [hdx i]) hη, ?_⟩
    intro δ hδ hδle
    have hlow : f (a₀ i - η) < x a₀ - δ := by
      have h1 := (hf_step η hη le_rfl).1
      rw [hf_eq] at h1
      linarith
    have hmem : x a₀ - δ ∈ Set.Icc (f (a₀ i - η)) (f (a₀ i)) := by
      rw [hf_eq]
      exact ⟨le_of_lt hlow, by linarith⟩
    have hivt := intermediate_value_Icc (by linarith : a₀ i - η ≤ a₀ i)
      (hx_cont i).continuousOn hmem
    obtain ⟨t, htIcc, hft⟩ := hivt
    change f t = x a₀ - δ at hft
    set h : ℝ := a₀ i - t
    have hh_pos : 0 < h := by
      by_contra hle0
      push Not at hle0
      have ht_eq : t = a₀ i := le_antisymm htIcc.2 (by dsimp [h] at hle0; linarith)
      rw [ht_eq, hf_eq] at hft
      linarith
    have hh_le : h ≤ η := by dsimp [h]; linarith [htIcc.1]
    have ht_eq : t = a₀ i - h := by dsimp [h]; ring
    rw [ht_eq] at hft
    have hδ_lt : δ < (dx i + ε) * h := by
      have h2 := (hf_step h hh_pos hh_le).2
      rw [hf_eq, hft] at h2
      linarith
    have hc_gt : (dx i - ε) * h < c i (a₀ i) - c i (a₀ i - h) := hc_step h hh_pos hh_le
    have hnash := hN i (a₀ i - h)
    have hfx_eq : x (Function.update a₀ i (a₀ i - h)) = x a₀ - δ := hft
    rw [hfx_eq] at hnash
    -- `s i (x a₀) - s i (x a₀ - δ) ≥ c i (a₀ i) - c i (a₀ i - h) > (dx i - ε) * h > (3/4) * δ`
    have hratio : (3 / 4 : ℝ) * ((dx i + ε) * h) ≤ (dx i - ε) * h := by
      have : (3 / 4 : ℝ) * (dx i + ε) ≤ dx i - ε := by dsimp [ε]; linarith [hdx i]
      nlinarith
    nlinarith
  -- Choose a single positive `δ` smaller than every `δ₀(i)`.
  choose δ₀ hδ₀_pos hδ₀_spec using hagent
  have huniv_ne : (Finset.univ : Finset ι).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp (by omega)
  set δ : ℝ := (Finset.univ.image δ₀).min' (huniv_ne.image δ₀)
  have hδ_pos : 0 < δ := by
    have hmem := Finset.min'_mem (Finset.univ.image δ₀) (huniv_ne.image δ₀)
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    dsimp only [δ]
    rw [← hi]
    exact hδ₀_pos i
  have hδ_le : ∀ i : ι, δ ≤ δ₀ i := fun i =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem δ₀ (Finset.mem_univ i))
  have hsum_gt : ∑ i : ι, (3 / 4 : ℝ) * δ < ∑ i : ι, (s i (x a₀) - s i (x a₀ - δ)) :=
    Finset.sum_lt_sum_of_nonempty huniv_ne fun i _ => hδ₀_spec i δ hδ_pos (hδ_le i)
  have hsum_eq : ∑ i : ι, (s i (x a₀) - s i (x a₀ - δ)) = δ := by
    rw [Finset.sum_sub_distrib, hBB (x a₀), hBB (x a₀ - δ)]
    ring
  have hsum_lhs : ∑ _i : ι, (3 / 4 : ℝ) * δ = (Fintype.card ι : ℝ) * ((3 / 4 : ℝ) * δ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq, hsum_lhs] at hsum_gt
  have hcard_ge : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  nlinarith

/-- **Holmström's budget-breaker resolution (Theorem 2 of Holmström 1982)**:
If budget balance is relaxed to weak budget balance (`∑ i, s i y ≤ y`), then for any
Pareto-efficient effort profile `a₀` and any target shares `b : ι → ℝ` with `∑ i, b i = x a₀`,
the forcing contract `s i y = b i - max 0 (x a₀ - y)` is weakly budget-balanced, achieves
exact budget balance on equilibrium (`∑ i, s i (x a₀) = x a₀`), and implements `a₀` as a
Nash equilibrium. -/
theorem holmstrom_budget_breaker {x : (ι → ℝ) → ℝ} {c : ι → ℝ → ℝ} {a₀ : ι → ℝ}
    (hn : 1 ≤ Fintype.card ι)
    (hP : IsParetoEfficient x c a₀)
    (b : ι → ℝ) (hb : ∑ i : ι, b i = x a₀) :
    let s : ι → ℝ → ℝ := fun i y => b i - max 0 (x a₀ - y)
    IsWeaklyBudgetBalanced s ∧
    (∑ i : ι, s i (x a₀) = x a₀) ∧
    IsNashEquilibrium x c s a₀ := by
  intro s
  refine ⟨?_, ?_, ?_⟩
  · intro y
    dsimp only [s]
    rw [Finset.sum_sub_distrib, hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
    have hmax_nn : 0 ≤ max 0 (x a₀ - y) := le_max_left _ _
    have hmax_ge : x a₀ - y ≤ max 0 (x a₀ - y) := le_max_right _ _
    nlinarith
  · dsimp only [s]
    simp [hb]
  · intro i t
    dsimp only [s]
    simp only [sub_self, max_self, sub_zero]
    have hle := hP (Function.update a₀ i t)
    have hsum : ∑ j : ι, c j (Function.update a₀ i t j) - ∑ j : ι, c j (a₀ j) =
        c i t - c i (a₀ i) := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Function.update_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hdiff : x (Function.update a₀ i t) - c i t ≤ x a₀ - c i (a₀ i) := by linarith
    by_cases hge : x a₀ ≤ x (Function.update a₀ i t)
    · have hmax0 : max 0 (x a₀ - x (Function.update a₀ i t)) = 0 :=
        max_eq_left (by linarith)
      rw [hmax0]
      linarith
    · push Not at hge
      have hmax1 : max 0 (x a₀ - x (Function.update a₀ i t)) =
          x a₀ - x (Function.update a₀ i t) := max_eq_right (by linarith)
      rw [hmax1]
      linarith

end Holmstrom

end
