/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib

@[expose] public section

/-!
# Carathéodory's Existence Theorem for Ordinary Differential Equations

This file formalizes Carathéodory's existence theorem for initial value problems
`x'(t) = f(t, x(t))`, `x(t₀) = x₀` on `[t₀, t₀ + a]` in a finite-dimensional normed space `E`:

* `caratheodory_aestronglyMeasurable`, `caratheodory_intervalIntegrable`: For a Carathéodory
  vector field `f : ℝ → E → E` (measurable in `t` and continuous in `x` on `[t₀, t₀ + a]`)
  dominated by an interval-integrable function `m`, and any continuous path `g : ℝ → E`,
  `s ↦ f s (g s)` is `IntervalIntegrable` on `[t₀, t₀ + a]`.
* `tonelliStage`: Delayed Tonelli integral approximations
  `x_n(t) = x₀ + ∫_{t₀}^t f(s, x_n(s - δ_n)) ds` for `δ_n = a / (n + 1)`.
* `caratheodory_ode_existence`: Under `‖f(t, x)‖ ≤ m(t)` with `m` interval-integrable on
  `[t₀, t₀ + a]`, Arzelà-Ascoli extraction and Dominated Convergence yield a continuous,
  absolutely continuous solution `x : ℝ → E` satisfying `x(t) = x₀ + ∫_{t₀}^t f(s, x(s)) ds`
  for all `t ∈ [t₀, t₀ + a]`.
-/

namespace CaratheodoryODE

open MeasureTheory Filter
open scoped Topology

/-! ### Section 1: Carathéodory Measurability and Integrability -/

/-- Step-function approximation lemma: for a Carathéodory function `f : ℝ → E → E`
(measurable in `t` for fixed `x`, continuous in `x` for `t ∈ [t₀, t₀ + a]`) and a continuous
path `g : ℝ → E`, the composition `s ↦ f s (g s)` is `AEStronglyMeasurable` on
`[t₀, t₀ + a]`. -/
lemma caratheodory_aestronglyMeasurable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E → E} {t₀ a : ℝ} (ha : 0 < a)
    (hf_meas : ∀ x : E, Measurable (fun t => f t x))
    (hf_cont : ∀ t ∈ Set.Icc t₀ (t₀ + a), Continuous (f t))
    {g : ℝ → E} (hg : Continuous g) :
    AEStronglyMeasurable (fun s => f s (g s)) (volume.restrict (Set.Icc t₀ (t₀ + a))) := by
  let kN : ℕ → ℝ → ℕ := fun N s => Nat.floor ((s - t₀) / (a / (N + 1)))
  let cN : ℕ → ℕ → E := fun N m => g (t₀ + (m : ℝ) * (a / (N + 1)))
  have hgN_meas : ∀ N : ℕ, Measurable (fun s => f s (cN N (kN N s))) := by
    intro N
    have hk_meas : Measurable (kN N) :=
      Nat.measurable_floor.comp ((measurable_id.sub_const t₀).div_const _)
    intro U hU
    have h_eq : (fun s => f s (cN N (kN N s))) ⁻¹' U =
        ⋃ m : ℕ, (kN N ⁻¹' {m}) ∩ ((fun s => f s (cN N m)) ⁻¹' U) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro hs
        exact ⟨kN N s, rfl, hs⟩
      · rintro ⟨m, rfl, hm⟩
        exact hm
    rw [h_eq]
    refine MeasurableSet.iUnion fun m => ?_
    exact (hk_meas (measurableSet_singleton m)).inter (hf_meas (cN N m) hU)
  have h_tendsto : ∀ s ∈ Set.Icc t₀ (t₀ + a),
      Tendsto (fun N : ℕ => f s (cN N (kN N s))) atTop (𝓝 (f s (g s))) := by
    intro s hs
    refine (hf_cont s hs).continuousAt.tendsto.comp (hg.continuousAt.tendsto.comp ?_)
    have h_arg_tendsto :
        Tendsto (fun N : ℕ => t₀ + (kN N s : ℝ) * (a / (N + 1))) atTop (𝓝 s) := by
      have h_dist : ∀ N : ℕ,
          |t₀ + (kN N s : ℝ) * (a / (N + 1)) - s| ≤ a / (N + 1) := by
        intro N
        have hδ_pos : 0 < a / ((N : ℝ) + 1) := div_pos ha (by positivity)
        have h_nonneg : 0 ≤ (s - t₀) / (a / ((N : ℝ) + 1)) :=
          div_nonneg (sub_nonneg.mpr hs.1) hδ_pos.le
        have h_floor_le : (kN N s : ℝ) ≤ (s - t₀) / (a / ((N : ℝ) + 1)) :=
          Nat.floor_le h_nonneg
        have h_lt_floor : (s - t₀) / (a / ((N : ℝ) + 1)) < (kN N s : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h_mul1 : (kN N s : ℝ) * (a / ((N : ℝ) + 1)) ≤ s - t₀ := by
          rwa [le_div_iff₀ hδ_pos] at h_floor_le
        have h_mul2 : s - t₀ < ((kN N s : ℝ) + 1) * (a / ((N : ℝ) + 1)) := by
          rwa [div_lt_iff₀ hδ_pos] at h_lt_floor
        rw [abs_le]
        constructor <;> linarith
      have h_tendsto_zero : Tendsto (fun N : ℕ => a / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rw [Metric.tendsto_atTop] at h_tendsto_zero ⊢
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := h_tendsto_zero ε hε
      refine ⟨N₀, fun N hN => ?_⟩
      have h_c := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos ha (by positivity))] at h_c
      rw [Real.dist_eq]
      exact (h_dist N).trans_lt h_c
    exact h_arg_tendsto
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hgN_meas N).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact h_tendsto s hs

/-- For a Carathéodory vector field `f` dominated by an interval-integrable `m`,
`s ↦ f s (g s)` is `IntervalIntegrable` on `[t₀, t]` for every `t ∈ [t₀, t₀ + a]`. -/
lemma caratheodory_intervalIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E → E} {t₀ a : ℝ} (ha : 0 < a)
    (hf_meas : ∀ x : E, Measurable (fun t => f t x))
    (hf_cont : ∀ t ∈ Set.Icc t₀ (t₀ + a), Continuous (f t))
    {m : ℝ → ℝ} (hm_int : IntervalIntegrable m volume t₀ (t₀ + a))
    (hf_bound : ∀ t ∈ Set.Icc t₀ (t₀ + a), ∀ x : E, ‖f t x‖ ≤ m t)
    {g : ℝ → E} (hg : Continuous g) {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + a)) :
    IntervalIntegrable (fun s => f s (g s)) volume t₀ t := by
  have hm_int_t : IntervalIntegrable m volume t₀ t :=
    hm_int.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (by linarith)]; exact ht))
  have h_aesm : AEStronglyMeasurable (fun s => f s (g s)) (volume.restrict (Set.Ioc t₀ t)) :=
    (caratheodory_aestronglyMeasurable ha hf_meas hf_cont hg).mono_measure
      ((Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl).trans
        (Measure.restrict_mono (Set.Icc_subset_Icc_right ht.2) le_rfl))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  refine Integrable.mono' (hm_int_t.1) h_aesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs01 : s ∈ Set.Icc t₀ (t₀ + a) := ⟨hs.1.le, hs.2.trans ht.2⟩
  exact hf_bound s hs01 (g s)

/-! ### Section 2: Delayed Tonelli Approximations -/

/-- Recursive stages of the delayed Tonelli integral approximation with step `δ > 0`,
clamped at `t₀ + a` for `t > t₀ + a` and equal to `x₀` for `t ≤ t₀`. -/
noncomputable def tonelliStage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (x₀ : E) (t₀ a δ : ℝ) : ℕ → ℝ → E
  | 0, _ => x₀
  | k + 1, t =>
      if t ≤ t₀ then x₀
      else x₀ + ∫ s in t₀..(min t (t₀ + a)), f s (tonelliStage f x₀ t₀ a δ k (s - δ))

lemma tonelliStage_le_t0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (x₀ : E) (t₀ a δ : ℝ) (k : ℕ) {t : ℝ} (ht : t ≤ t₀) :
    tonelliStage f x₀ t₀ a δ k t = x₀ := by
  cases k with
  | zero => rfl
  | succ k => simp [tonelliStage, ht]

lemma integrableOn_Icc_of_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg : IntervalIntegrable g volume a b) :
    IntegrableOn g (Set.Icc a b) volume := by
  have h_eq : Set.Icc a b = {a} ∪ Set.Ioc a b := by
    ext x
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · left; rfl
      · right; exact ⟨hlt, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hab⟩
      · exact ⟨h1.le, h2⟩
  rw [h_eq]
  exact (integrableOn_singleton (hx := by simp)).union
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg)

lemma tonelliStage_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E → E} {x₀ : E} {t₀ a : ℝ} (ha : 0 < a)
    (hf_meas : ∀ x : E, Measurable (fun t => f t x))
    (hf_cont : ∀ t ∈ Set.Icc t₀ (t₀ + a), Continuous (f t))
    {m : ℝ → ℝ} (hm_int : IntervalIntegrable m volume t₀ (t₀ + a))
    (hf_bound : ∀ t ∈ Set.Icc t₀ (t₀ + a), ∀ x : E, ‖f t x‖ ≤ m t)
    (δ : ℝ) (k : ℕ) :
    Continuous (tonelliStage f x₀ t₀ a δ k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have h_int_full : IntervalIntegrable
        (fun s => f s (tonelliStage f x₀ t₀ a δ k (s - δ))) volume t₀ (t₀ + a) :=
      caratheodory_intervalIntegrable ha hf_meas hf_cont hm_int hf_bound
        (ih.comp (continuous_id.sub continuous_const)) ⟨by linarith, le_rfl⟩
    have h_prim : Continuous fun r : ℝ =>
        x₀ + ∫ s in t₀..(min (max r t₀) (t₀ + a)),
          f s (tonelliStage f x₀ t₀ a δ k (s - δ)) := by
      have h_io : IntegrableOn (fun s => f s (tonelliStage f x₀ t₀ a δ k (s - δ)))
          (Set.uIcc t₀ (t₀ + a)) volume := by
        rw [Set.uIcc_of_le (by linarith)]
        exact integrableOn_Icc_of_intervalIntegrable (a := t₀) (b := t₀ + a)
          (by linarith) h_int_full
      have h_on : ContinuousOn (fun r : ℝ =>
          ∫ s in t₀..r, f s (tonelliStage f x₀ t₀ a δ k (s - δ))) (Set.Icc t₀ (t₀ + a)) := by
        simpa [Set.uIcc_of_le (by linarith : t₀ ≤ t₀ + a)] using
          intervalIntegral.continuousOn_primitive_interval h_io
      have h_maps : Set.MapsTo (fun r : ℝ => min (max r t₀) (t₀ + a))
          Set.univ (Set.Icc t₀ (t₀ + a)) := fun r _ =>
        ⟨le_min (le_max_right r t₀) (by linarith), min_le_right _ _⟩
      have h_comp : Continuous fun r : ℝ =>
          ∫ s in t₀..(min (max r t₀) (t₀ + a)),
            f s (tonelliStage f x₀ t₀ a δ k (s - δ)) :=
        continuousOn_univ.mp (h_on.comp
          ((continuous_id.max continuous_const).min continuous_const).continuousOn h_maps)
      exact continuous_const.add h_comp
    have h_eq : tonelliStage f x₀ t₀ a δ (k + 1) = fun t : ℝ =>
        x₀ + ∫ s in t₀..(min (max t t₀) (t₀ + a)),
          f s (tonelliStage f x₀ t₀ a δ k (s - δ)) := by
      ext t
      by_cases ht : t ≤ t₀
      · simp [tonelliStage, ht, min_eq_left (by linarith : t₀ ≤ t₀ + a)]
      · push Not at ht
        have h_max : max t t₀ = t := max_eq_left ht.le
        simp [tonelliStage, not_le.mpr ht, h_max]
    rw [h_eq]
    exact h_prim

lemma tonelliStage_agree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (x₀ : E) (t₀ : ℝ) {a δ : ℝ} (ha : 0 ≤ a) (_hδ : 0 < δ) :
    ∀ k m : ℕ, k ≤ m → ∀ t : ℝ, t ≤ t₀ + (k : ℝ) * δ →
      tonelliStage f x₀ t₀ a δ m t = tonelliStage f x₀ t₀ a δ k t := by
  intro k
  induction k with
  | zero =>
    intro m _ t ht
    simp only [Nat.cast_zero, zero_mul, add_zero] at ht
    rw [tonelliStage_le_t0 _ _ _ _ _ m ht, tonelliStage_le_t0 _ _ _ _ _ 0 ht]
  | succ k ih =>
    intro m hm t ht
    cases m with
    | zero => omega
    | succ r =>
      have hr : k ≤ r := by omega
      simp only [tonelliStage]
      split_ifs with ht0
      · rfl
      · congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hs_le : s ≤ min t (t₀ + a) := by
          rw [Set.uIcc_of_le (le_min (not_le.mp ht0).le (by linarith))] at hs
          exact hs.2
        have hs_sub : s - δ ≤ t₀ + (k : ℝ) * δ := by
          have : s ≤ t := hs_le.trans (min_le_left _ _)
          have h_cast : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
          linarith
        rw [ih r hr (s - δ) hs_sub]

/-- For `n ≥ 1` and `δ = a / n`, `x_n := tonelliStage f x₀ t₀ a δ n` satisfies the delayed
Tonelli integral equation `x_n(t) = x₀ + ∫_{t₀}^t f(s, x_n(s - δ)) ds` for all `t ∈ [t₀, t₀ + a]`. -/
lemma tonelliStage_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (x₀ : E) (t₀ : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + a)) :
    tonelliStage f x₀ t₀ a (a / n) n t =
      x₀ + ∫ s in t₀..t, f s (tonelliStage f x₀ t₀ a (a / n) n (s - a / n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ_pos : 0 < a / n := div_pos ha hn_pos
  by_cases ht0 : t ≤ t₀
  · have h_eq0 : t = t₀ := le_antisymm ht0 ht.1
    rw [h_eq0, tonelliStage_le_t0 f x₀ t₀ a (a / n) n le_rfl,
      intervalIntegral.integral_same, add_zero]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    have h_stage : tonelliStage f x₀ t₀ a (a / n) n t =
        x₀ + ∫ s in t₀..t, f s (tonelliStage f x₀ t₀ a (a / n) k (s - a / n)) := by
      conv_lhs => rw [hk, tonelliStage]
      have hk_cast : ((k : ℝ) + 1) = (n : ℝ) := by exact_mod_cast hk.symm
      simp [ht0, min_eq_left ht.2, hk_cast]
    rw [h_stage]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs_sub : s - a / n ≤ t₀ + (k : ℝ) * (a / n) := by
      have h_mul : (n : ℝ) * (a / n) = a := mul_div_cancel₀ a hn_pos.ne'
      have hk_cast : (n : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk
      nlinarith [hs.2, ht.2]
    rw [tonelliStage_agree f x₀ t₀ ha.le hδ_pos k n (by omega) (s - a / n) hs_sub]

/-! ### Section 3: Carathéodory's Existence Theorem -/

/-- **Carathéodory's Existence Theorem** for ordinary differential equations:
for `0 ≤ a`, a vector field `f : ℝ → E → E` in a finite-dimensional normed space `E` that is
measurable in `t`, continuous in `x` on `[t₀, t₀ + a]`, and dominated by an interval-integrable
function `m` (`‖f t x‖ ≤ m t`), there exists a continuous, absolutely continuous solution
`x : ℝ → E` satisfying:
1. `x t = x₀ + ∫ s in t₀..t, f s (x s)` for all `t ∈ [t₀, t₀ + a]` (in particular `x t₀ = x₀`),
2. `‖x t₂ - x t₁‖ ≤ ∫ s in t₁..t₂, m s` for all `t₀ ≤ t₁ ≤ t₂ ≤ t₀ + a`, and
3. ε-δ absolute continuity on finite collections of disjoint subintervals of `[t₀, t₀ + a]`. -/
theorem caratheodory_ode_existence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : ℝ → E → E} {x₀ : E} {t₀ a : ℝ} (ha : 0 ≤ a)
    (hf_meas : ∀ x : E, Measurable (fun t => f t x))
    (hf_cont : ∀ t ∈ Set.Icc t₀ (t₀ + a), Continuous (f t))
    {m : ℝ → ℝ} (hm_int : IntervalIntegrable m volume t₀ (t₀ + a))
    (hf_bound : ∀ t ∈ Set.Icc t₀ (t₀ + a), ∀ x : E, ‖f t x‖ ≤ m t) :
    ∃ x : ℝ → E,
      Continuous x ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + a), x t = x₀ + ∫ s in t₀..t, f s (x s)) ∧
      (∀ t₁ t₂, t₀ ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₀ + a → ‖x t₂ - x t₁‖ ≤ ∫ s in t₁..t₂, m s) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ (s : Finset (ℝ × ℝ)),
        (∀ p ∈ s, t₀ ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ t₀ + a) →
        (s : Set (ℝ × ℝ)).PairwiseDisjoint (fun p => Set.Ioo p.1 p.2) →
        (∑ p ∈ s, (p.2 - p.1)) < δ →
        (∑ p ∈ s, ‖x p.2 - x p.1‖) < ε) := by
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨fun _ => x₀, continuous_const, ?_, ?_, ?_⟩
    · intro t ht
      have ht0 : t = t₀ := le_antisymm (by linarith [ht.2]) ht.1
      subst ht0
      simp
    · intro t₁ t₂ h1 h12 h2
      have : t₁ = t₂ := by linarith
      subst this
      simp
    · intro ε hε
      refine ⟨1, one_pos, fun s _ _ _ => ?_⟩
      have h_zero : ∑ p ∈ s, ‖x₀ - x₀‖ = 0 := by simp
      linarith
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  let xN : ℕ → ℝ → E := fun n => tonelliStage f x₀ t₀ a (a / (n + 1)) (n + 1)
  have hxN_cont : ∀ n : ℕ, Continuous (xN n) := fun n =>
    tonelliStage_continuous ha_pos hf_meas hf_cont hm_int hf_bound (a / (n + 1)) (n + 1)
  have hxN_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Icc t₀ (t₀ + a) →
      xN n t = x₀ + ∫ s in t₀..t, f s (xN n (s - a / (n + 1))) := fun n {t} ht => by
    simpa [xN] using tonelliStage_eq f x₀ t₀ ha_pos (n + 1) (by omega) ht
  have hxN_inc_bound : ∀ (n : ℕ) {t₁ t₂ : ℝ}, t₀ ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₀ + a →
      ‖xN n t₂ - xN n t₁‖ ≤ ∫ s in t₁..t₂, m s := by
    intro n t₁ t₂ h1 h12 h2
    rw [hxN_eq n ⟨h1, h12.trans h2⟩, hxN_eq n ⟨h1.trans h12, h2⟩]
    have h_sub : (x₀ + ∫ s in t₀..t₂, f s (xN n (s - a / (n + 1)))) -
        (x₀ + ∫ s in t₀..t₁, f s (xN n (s - a / (n + 1)))) =
        ∫ s in t₁..t₂, f s (xN n (s - a / (n + 1))) := by
      have hi1 : IntervalIntegrable (fun s => f s (xN n (s - a / (n + 1)))) volume t₀ t₁ :=
        caratheodory_intervalIntegrable ha_pos hf_meas hf_cont hm_int hf_bound
          ((hxN_cont n).comp (continuous_id.sub continuous_const)) ⟨h1, h12.trans h2⟩
      have hi2 : IntervalIntegrable (fun s => f s (xN n (s - a / (n + 1)))) volume t₀ t₂ :=
        caratheodory_intervalIntegrable ha_pos hf_meas hf_cont hm_int hf_bound
          ((hxN_cont n).comp (continuous_id.sub continuous_const)) ⟨h1.trans h12, h2⟩
      have hi12 : IntervalIntegrable (fun s => f s (xN n (s - a / (n + 1)))) volume t₁ t₂ :=
        hi2.mono_set (by rw [Set.uIcc_of_le h12, Set.uIcc_of_le (h1.trans h12)]; exact Set.Icc_subset_Icc h1 le_rfl)
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi12]
      abel
    rw [h_sub]
    refine (intervalIntegral.norm_integral_le_integral_norm h12).trans ?_
    refine intervalIntegral.integral_mono_on h12 ?_ ?_ fun s hs => ?_
    · have hi2 : IntervalIntegrable (fun s => f s (xN n (s - a / (n + 1)))) volume t₀ t₂ :=
        caratheodory_intervalIntegrable ha_pos hf_meas hf_cont hm_int hf_bound
          ((hxN_cont n).comp (continuous_id.sub continuous_const)) ⟨h1.trans h12, h2⟩
      exact (hi2.mono_set (by rw [Set.uIcc_of_le h12, Set.uIcc_of_le (h1.trans h12)]; exact Set.Icc_subset_Icc h1 le_rfl)).norm
    · exact hm_int.mono_set (by rw [Set.uIcc_of_le h12, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc h1 h2)
    · exact hf_bound s ⟨h1.trans hs.1, hs.2.trans h2⟩ _
  -- Wrap `xN n` restricted to `Set.Icc t₀ (t₀ + a)` as `BoundedContinuousFunction`
  let I : Set ℝ := Set.Icc t₀ (t₀ + a)
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let bcfN : ℕ → BoundedContinuousFunction I E := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun t => xN n t.1, (hxN_cont n).comp continuous_subtypeVal⟩
  let R : ℝ := ∫ s in t₀..(t₀ + a), m s
  have hbcf_in_ball : ∀ n : ℕ, ∀ t : I, bcfN n t ∈ Metric.closedBall x₀ R := by
    intro n t
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h_t0 : xN n t₀ = x₀ := tonelliStage_le_t0 _ _ _ _ _ _ le_rfl
    calc ‖bcfN n t - x₀‖ = ‖xN n t.1 - xN n t₀‖ := by simp [bcfN, h_t0]
      _ ≤ ∫ s in t₀..t.1, m s := hxN_inc_bound n le_rfl t.2.1 t.2.2
      _ ≤ R := by
          refine intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2 ?_ hm_int
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact (norm_nonneg (f s x₀)).trans (hf_bound s ⟨hs.1.le, hs.2⟩ x₀)
  -- Equicontinuity via uniform continuity of `M(t) = ∫ s in t₀..t, m s`
  have h_equi : Equicontinuous (fun (p : Set.range bcfN) (t : I) => p.1 t) := by
    let M : I → ℝ := fun t => ∫ s in t₀..t.1, m s
    have h_on_M : ContinuousOn (fun r : ℝ => ∫ s in t₀..r, m s) (Set.Icc t₀ (t₀ + a)) := by
      have h_io : IntegrableOn m (Set.uIcc t₀ (t₀ + a)) volume := by
        rw [Set.uIcc_of_le (by linarith)]
        exact integrableOn_Icc_of_intervalIntegrable (a := t₀) (b := t₀ + a) (by linarith) hm_int
      simpa [Set.uIcc_of_le (by linarith : t₀ ≤ t₀ + a)] using
        intervalIntegral.continuousOn_primitive_interval h_io
    have hM_cont : Continuous M :=
      continuousOn_iff_continuous_domRestrict.mp h_on_M
    have hM_ucont : UniformContinuous M := CompactSpace.uniformContinuous_of_continuous hM_cont
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hM_ucont ε hε
    refine ⟨δ, hδ_pos, fun t' ht' p => ?_⟩
    obtain ⟨n, hn⟩ := p.2
    rw [← hn]
    rcases le_total t.1 t'.1 with h_le | h_le
    · have h_inc := hxN_inc_bound n t.2.1 h_le t'.2.2
      have h_sub_M : M t' - M t = ∫ s in t.1..t'.1, m s := by
        have hm1 : IntervalIntegrable m volume t₀ t.1 :=
          hm_int.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (by linarith)]; exact t.2))
        have hm12 : IntervalIntegrable m volume t.1 t'.1 :=
          hm_int.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact t.2)
            (by rw [Set.uIcc_of_le (by linarith)]; exact t'.2))
        dsimp [M]
        rw [← intervalIntegral.integral_add_adjacent_intervals hm1 hm12]
        ring
      have h_dist_M := hδ ht'
      rw [Real.dist_eq] at h_dist_M
      have h_d : dist (bcfN n t) (bcfN n t') = ‖xN n t'.1 - xN n t.1‖ := by
        rw [dist_eq_norm, norm_sub_rev]; rfl
      rw [h_d]
      linarith [le_abs_self (M t' - M t)]
    · have h_inc := hxN_inc_bound n t'.2.1 h_le t.2.2
      have h_sub_M : M t - M t' = ∫ s in t'.1..t.1, m s := by
        have hm1 : IntervalIntegrable m volume t₀ t'.1 :=
          hm_int.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (by linarith)]; exact t'.2))
        have hm12 : IntervalIntegrable m volume t'.1 t.1 :=
          hm_int.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact t'.2)
            (by rw [Set.uIcc_of_le (by linarith)]; exact t.2))
        dsimp [M]
        rw [← intervalIntegral.integral_add_adjacent_intervals hm1 hm12]
        ring
      have h_dist_M := hδ (by simpa [dist_comm] using ht')
      rw [Real.dist_eq] at h_dist_M
      have h_d : dist (bcfN n t) (bcfN n t') = ‖xN n t.1 - xN n t'.1‖ := by
        rw [dist_eq_norm]; rfl
      rw [h_d]
      linarith [le_abs_self (M t - M t')]
  have h_compact : IsCompact (closure (Set.range bcfN)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall x₀ R)
      (isCompact_closedBall x₀ R) (Set.range bcfN)
      (fun g t hg => by obtain ⟨n, rfl⟩ := hg; exact hbcf_in_ball n t) h_equi
  obtain ⟨x_bcf, _, φ, hφ_mono, hφ_lim⟩ :=
    h_compact.isSeqCompact (fun n => subset_closure (Set.mem_range_self n))
  let x : ℝ → E := fun t => x_bcf (Set.projIcc t₀ (t₀ + a) (by linarith) t)
  have hx_cont : Continuous x := x_bcf.continuous.comp continuous_projIcc
  have hx_eq_I : ∀ t : I, x t.1 = x_bcf t := fun t => by
    simp only [x, Set.projIcc_val]
  have h_subseq_tendsto : ∀ s ∈ Set.Icc t₀ (t₀ + a),
      Tendsto (fun k : ℕ => xN (φ k) (s - a / ((φ k : ℝ) + 1))) atTop (𝓝 (x s)) := by
    intro s hs
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h_ucont_x : UniformContinuous x_bcf :=
      CompactSpace.uniformContinuous_of_continuous x_bcf.continuous
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp h_ucont_x (ε / 2) (half_pos hε)
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hφ_lim) (ε / 2) (half_pos hε)
    have h_δ_tendsto : Tendsto (fun k : ℕ => a / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp h_δ_tendsto) δ₁ hδ₁_pos
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have hk₁ := hK₁ k (le_trans (le_max_left K₁ K₂) hk)
    have hk₂ := hK₂ k (le_trans (le_max_right K₁ K₂) hk)
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos ha_pos (by positivity))] at hk₂
    let s' : I := Set.projIcc t₀ (t₀ + a) (by linarith) (s - a / ((φ k : ℝ) + 1))
    have h_dist_xN : dist (xN (φ k) (s - a / ((φ k : ℝ) + 1))) (x_bcf s') < ε / 2 := by
      by_cases hs_le : s - a / ((φ k : ℝ) + 1) ≤ t₀
      · have h_lhs : xN (φ k) (s - a / ((φ k : ℝ) + 1)) = x₀ :=
          tonelliStage_le_t0 _ _ _ _ _ _ hs_le
        have h_s'_eq : s' = ⟨t₀, le_rfl, by linarith⟩ :=
          Set.projIcc_of_le_left (by linarith) hs_le
        have h_t0_eq : xN (φ k) t₀ = x₀ := tonelliStage_le_t0 _ _ _ _ _ _ le_rfl
        have h_eq_bcf : xN (φ k) t₀ = bcfN (φ k) ⟨t₀, le_rfl, by linarith⟩ := rfl
        rw [h_lhs, h_s'_eq, ← h_t0_eq, h_eq_bcf]
        exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hk₁
      · push Not at hs_le
        have hs_in : s - a / ((φ k : ℝ) + 1) ∈ Set.Icc t₀ (t₀ + a) :=
          ⟨hs_le.le, by linarith [hs.2, div_pos ha_pos (by positivity : (0 : ℝ) < (φ k : ℝ) + 1)]⟩
        have h_s'_val : s'.1 = s - a / ((φ k : ℝ) + 1) := by
          dsimp [s']
          rw [Set.projIcc_of_mem (by linarith) hs_in]
        have h_lhs : xN (φ k) (s - a / ((φ k : ℝ) + 1)) = bcfN (φ k) s' := by
          simp [bcfN, h_s'_val]
        rw [h_lhs]
        exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hk₁
    have h_dist_s' : dist s' ⟨s, hs⟩ < δ₁ := by
      have h_s'_dist : dist s'.1 s ≤ a / ((φ k : ℝ) + 1) := by
        rw [Real.dist_eq]
        rcases le_or_gt t₀ (s - a / ((φ k : ℝ) + 1)) with h_ge | h_lt
        · have hs_in : s - a / ((φ k : ℝ) + 1) ∈ Set.Icc t₀ (t₀ + a) :=
            ⟨h_ge, by linarith [hs.2, div_pos ha_pos (by positivity : (0 : ℝ) < (φ k : ℝ) + 1)]⟩
          dsimp [s']
          rw [Set.projIcc_of_mem (by linarith) hs_in]
          simp [abs_of_pos (div_pos ha_pos (by positivity : (0 : ℝ) < (φ k : ℝ) + 1))]
        · dsimp [s']
          rw [Set.projIcc_of_le_left (by linarith) h_lt.le]
          rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
          linarith
      exact h_s'_dist.trans_lt hk₂
    have h_dist_x : dist (x_bcf s') (x s) < ε / 2 := by
      rw [hx_eq_I ⟨s, hs⟩]
      exact hδ₁ h_dist_s'
    exact (dist_triangle _ (x_bcf s') _).trans_lt (by linarith)
  have h_eval : ∀ t : I, Tendsto (fun k : ℕ => xN (φ k) t.1) atTop (𝓝 (x_bcf t)) := by
    intro t
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hφ_lim) ε hε
    refine ⟨K, fun k hk => ?_⟩
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt (hK k hk)
  have hx_sol : ∀ t ∈ Set.Icc t₀ (t₀ + a), x t = x₀ + ∫ s in t₀..t, f s (x s) := by
    intro t ht
    have h_lhs_tendsto : Tendsto (fun k : ℕ => xN (φ k) t) atTop (𝓝 (x t)) := by
      rw [hx_eq_I ⟨t, ht⟩]
      exact h_eval ⟨t, ht⟩
    have h_rhs_tendsto :
        Tendsto (fun k : ℕ => x₀ + ∫ s in t₀..t, f s (xN (φ k) (s - a / ((φ k : ℝ) + 1))))
          atTop (𝓝 (x₀ + ∫ s in t₀..t, f s (x s))) := by
      refine tendsto_const_nhds.add ?_
      rw [intervalIntegral.integral_of_le ht.1]
      simp_rw [intervalIntegral.integral_of_le ht.1]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence m
        (fun k => (caratheodory_intervalIntegrable ha_pos hf_meas hf_cont hm_int hf_bound
          ((hxN_cont (φ k)).comp (continuous_id.sub (continuous_const (y := a / ((φ k : ℝ) + 1))))) ht).1.aestronglyMeasurable)
        (hm_int.mono_set (Set.uIcc_subset_uIcc_left
          (by rw [Set.uIcc_of_le (by linarith)]; exact ht))).1
        (fun k => by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hf_bound s ⟨hs.1.le, hs.2.trans ht.2⟩ _)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hs01 : s ∈ Set.Icc t₀ (t₀ + a) := ⟨hs.1.le, hs.2.trans ht.2⟩
          exact (hf_cont s hs01).continuousAt.tendsto.comp (h_subseq_tendsto s hs01))
    have h_eq_k : ∀ k : ℕ, xN (φ k) t =
        x₀ + ∫ s in t₀..t, f s (xN (φ k) (s - a / ((φ k : ℝ) + 1))) :=
      fun k => hxN_eq (φ k) ht
    exact tendsto_nhds_unique h_lhs_tendsto (by simpa [← h_eq_k] using h_rhs_tendsto)
  have hx_inc_bound : ∀ t₁ t₂, t₀ ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₀ + a →
      ‖x t₂ - x t₁‖ ≤ ∫ s in t₁..t₂, m s := by
    intro t₁ t₂ h1 h12 h2
    have h_lim : Tendsto (fun k : ℕ => ‖xN (φ k) t₂ - xN (φ k) t₁‖) atTop (𝓝 ‖x t₂ - x t₁‖) := by
      have h1_lim : Tendsto (fun k : ℕ => xN (φ k) t₁) atTop (𝓝 (x t₁)) := by
        rw [hx_eq_I ⟨t₁, h1, h12.trans h2⟩]
        exact h_eval ⟨t₁, h1, h12.trans h2⟩
      have h2_lim : Tendsto (fun k : ℕ => xN (φ k) t₂) atTop (𝓝 (x t₂)) := by
        rw [hx_eq_I ⟨t₂, h1.trans h12, h2⟩]
        exact h_eval ⟨t₂, h1.trans h12, h2⟩
      exact (h2_lim.sub h1_lim).norm
    exact le_of_tendsto h_lim (Eventually.of_forall fun k => hxN_inc_bound (φ k) h1 h12 h2)
  refine ⟨x, hx_cont, hx_sol, hx_inc_bound, ?_⟩
  intro ε hε
  have hm_int_Icc : IntegrableOn m I volume :=
    integrableOn_Icc_of_intervalIntegrable (by linarith) hm_int
  have h_ac : ∃ δ > 0, ∀ S : Set ℝ, MeasurableSet S → S ⊆ I →
      volume S < ENNReal.ofReal δ → ∫ s in S, m s < ε := by
    by_contra h_no
    push Not at h_no
    choose S hS_meas hS_sub hS_vol hS_int using fun k : ℕ => h_no (1 / ((k : ℝ) + 1)) (by positivity)
    have h_vol_tendsto : Tendsto (fun k : ℕ => volume.restrict I (S k)) atTop (𝓝 0) := by
      have h_ofReal_zero : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        have h_real : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_real
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_ofReal_zero
        (fun _ => bot_le) fun k => ?_
      calc volume.restrict I (S k)
          = volume (S k ∩ I) := Measure.restrict_apply (hS_meas k)
        _ = volume (S k) := by rw [Set.inter_eq_left.mpr (hS_sub k)]
        _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := (hS_vol k).le
    have h_int_tendsto := hm_int_Icc.tendsto_setIntegral_nhds_zero h_vol_tendsto
    have h_int_eq : ∀ k : ℕ, ∫ s in S k, m s ∂(volume.restrict I) = ∫ s in S k, m s := by
      intro k
      rw [Measure.restrict_restrict (hS_meas k), Set.inter_eq_left.mpr (hS_sub k)]
    simp_rw [h_int_eq] at h_int_tendsto
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp h_int_tendsto) ε hε
    have hK_le := hS_int K
    have hK_lt := hK K le_rfl
    rw [Real.dist_eq, sub_zero] at hK_lt
    have hm_nn : 0 ≤ ∫ s in S K, m s := by
      refine setIntegral_nonneg (hS_meas K) fun s hs => ?_
      exact (norm_nonneg (f s x₀)).trans (hf_bound s (hS_sub K hs) x₀)
    rw [abs_of_nonneg hm_nn] at hK_lt
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := h_ac
  refine ⟨δ, hδ_pos, fun s hs_sub hs_disj hs_len => ?_⟩
  let S : Set ℝ := ⋃ p ∈ s, Set.Ioo p.1 p.2
  have hS_meas : MeasurableSet S := s.measurableSet_biUnion fun _ _ => measurableSet_Ioo
  have hS_sub : S ⊆ I := by
    intro u hu
    simp only [S, Set.mem_iUnion, Set.mem_Ioo] at hu
    obtain ⟨p, hp, hp1, hp2⟩ := hu
    exact ⟨(hs_sub p hp).1.trans hp1.le, hp2.le.trans (hs_sub p hp).2.2⟩
  have hS_vol : volume S < ENNReal.ofReal δ := by
    rw [MeasureTheory.measure_biUnion_finset hs_disj (fun _ _ => measurableSet_Ioo)]
    have h_sum_vol : ∑ p ∈ s, volume (Set.Ioo p.1 p.2) =
        ENNReal.ofReal (∑ p ∈ s, (p.2 - p.1)) := by
      simp_rw [Real.volume_Ioo]
      rw [ENNReal.ofReal_sum_of_nonneg fun p hp => sub_nonneg.mpr (hs_sub p hp).2.1]
    rw [h_sum_vol]
    exact ENNReal.ofReal_lt_ofReal_iff hδ_pos |>.mpr hs_len
  have h_sum_le : ∑ p ∈ s, ‖x p.2 - x p.1‖ ≤ ∫ u in S, m u := by
    calc ∑ p ∈ s, ‖x p.2 - x p.1‖
        ≤ ∑ p ∈ s, ∫ u in p.1..p.2, m u :=
          Finset.sum_le_sum fun p hp =>
            hx_inc_bound p.1 p.2 (hs_sub p hp).1 (hs_sub p hp).2.1 (hs_sub p hp).2.2
      _ = ∑ p ∈ s, ∫ u in Set.Ioo p.1 p.2, m u := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [intervalIntegral.integral_of_le (hs_sub p hp).2.1, integral_Ioc_eq_integral_Ioo]
      _ = ∫ u in S, m u := by
          rw [← integral_biUnion_finset s (fun _ _ => measurableSet_Ioo) hs_disj]
          intro p hp
          exact hm_int_Icc.mono_set (fun u hu => ⟨(hs_sub p hp).1.trans hu.1.le,
            hu.2.le.trans (hs_sub p hp).2.2⟩)
  exact h_sum_le.trans_lt (hδ S hS_meas hS_sub hS_vol)

end CaratheodoryODE
