module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rauch comparison theorem

This file formalizes the Sturm-Rauch Jacobi-field comparison theorem (`Q7296106` in the Xerj
Math observatory):

1. **Scalar Sturm-Rauch comparison**: if `y₁, y₂` satisfy `y₁'' + K₁(t) y₁ = 0` and
   `y₂'' + K₂(t) y₂ = 0` on `[0, T]` with `K₁ ≤ K₂`, `y₁(0) = y₂(0) = 0`,
   `y₁'(0) = y₂'(0) > 0`, and `y₂ > 0` on `(0, T]`, then `y₁ > 0` on `(0, T]`,
   `y₁'(t) / y₁(t) ≥ y₂'(t) / y₂(t)`, and `y₁(t) ≥ y₂(t)` for all `t ∈ (0, T]`.
2. **Vector Jacobi-field Rauch comparison**: if `J : ℝ → E` is a Jacobi field along a
   geodesic in a real inner product space `E` satisfying `J''(t) + R(t)(J(t)) = 0` with
   sectional curvature bound `inner ℝ (R(t) v) v ≤ K₂(t) * ‖v‖^2`, `J(0) = 0`,
   `‖J'(0)‖ = y₂'(0) > 0`, and `J(t) ≠ 0` on `(0, T]`, then
   `inner ℝ (J'(t)) (J(t)) / ‖J(t)‖^2 ≥ y₂'(t) / y₂(t)` and `‖J(t)‖ ≥ y₂(t)` on `(0, T]`.

## Main results

* `RauchComparison.sturm_pos`: `0 < y₁ t` on `(0, T]`.
* `RauchComparison.sturm_ratio_ge`: `y₂' t / y₂ t ≤ y₁' t / y₁ t` on `(0, T]`.
* `RauchComparison.sturm_le`: `y₂ t ≤ y₁ t` on `[0, T]`.
* `RauchComparison.rauch_comparison_log_deriv`: logarithmic derivative comparison for vector
  Jacobi fields.
* `RauchComparison.rauch_comparison_norm`: `y₂ t ≤ ‖J t‖` on `[0, T]`.
-/

public section

open Filter Set Topology

namespace RauchComparison

/-- If `f` is continuous on `[0, T]`, `f' t ≥ 0` on `(0, T]`, and `f 0 = 0`, then `f t ≥ 0`
on `[0, T]`. -/
private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} {T : ℝ} (_hT : 0 < T)
    (hcont : ContinuousOn f (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t)
    (hnonneg : ∀ t ∈ Ioo 0 T, 0 ≤ f' t)
    (hf0 : f 0 = 0) : ∀ t ∈ Icc 0 T, 0 ≤ f t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact hf0.ge
  · obtain ⟨c, hc, h_eq⟩ := exists_hasDerivAt_eq_slope f f' ht0
      (hcont.mono (Icc_subset_Icc le_rfl ht.2))
      fun z hz => hderiv z ⟨hz.1, lt_of_lt_of_le hz.2 ht.2⟩
    have hc_mem : c ∈ Ioo 0 T := ⟨hc.1, lt_of_lt_of_le hc.2 ht.2⟩
    have h_slope : 0 ≤ (f t - f 0) / (t - 0) := h_eq ▸ hnonneg c hc_mem
    have h_diff : 0 ≤ f t - f 0 := (div_nonneg_iff.1 h_slope).elim
      (fun h => h.1) (fun h => by linarith)
    linarith

/-- If `f` is continuous on `(0, s]`, `HasDerivAt f (f' t) t` with `0 ≤ f' t` on `(0, s)`,
and `Tendsto f (𝓝[>] 0) (𝓝 c)`, then `c ≤ f s`. -/
private lemma le_of_tendsto_nhdsWithin_of_deriv_nonneg {f f' : ℝ → ℝ} (s : ℝ) {c : ℝ} (hs : 0 < s)
    (hcont : ContinuousOn f (Ioc 0 s))
    (hderiv : ∀ t ∈ Ioo 0 s, HasDerivAt f (f' t) t)
    (hnonneg : ∀ t ∈ Ioo 0 s, 0 ≤ f' t)
    (htend : Tendsto f (𝓝[>] 0) (𝓝 c)) : c ≤ f s := by
  have h_mono : ∀ a b, 0 < a → a ≤ b → b ≤ s → f a ≤ f b := by
    intro a b ha hab hbs
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · obtain ⟨ξ, hξ, h_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (hcont.mono fun z hz => ⟨lt_of_lt_of_le ha hz.1, le_trans hz.2 hbs⟩)
        fun z hz => hderiv z ⟨lt_trans ha hz.1, lt_of_lt_of_le hz.2 hbs⟩
      have hξ_mem : ξ ∈ Ioo 0 s := ⟨lt_trans ha hξ.1, lt_of_lt_of_le hξ.2 hbs⟩
      have h_slope : 0 ≤ (f b - f a) / (b - a) := h_eq ▸ hnonneg ξ hξ_mem
      have h_diff : 0 ≤ f b - f a := by
        by_contra hneg
        have hlt0 : f b - f a < 0 := not_le.1 hneg
        have : (f b - f a) / (b - a) < 0 := div_neg_of_neg_of_pos hlt0 (sub_pos.2 hlt)
        linarith
      linarith
  have h_ev : ∀ᶠ a in 𝓝[>] 0, f a ≤ f s := by
    filter_upwards [Ioo_mem_nhdsGT hs] with a ha
    exact h_mono a s ha.1 ha.2.le le_rfl
  exact le_of_tendsto htend h_ev

/-- Limit of `f₁ t / f₂ t` as `t → 0+` when `f₁ 0 = f₂ 0 = 0` and `f₂' 0 ≠ 0`. -/
private lemma tendsto_div_nhdsWithin_zero {f₁ f₂ : ℝ → ℝ} {d₁ d₂ : ℝ}
    (hf₁0 : f₁ 0 = 0) (hf₂0 : f₂ 0 = 0)
    (hd₁ : HasDerivAt f₁ d₁ 0) (hd₂ : HasDerivAt f₂ d₂ 0) (hd₂_ne : d₂ ≠ 0) :
    Tendsto (fun t => f₁ t / f₂ t) (𝓝[>] 0) (𝓝 (d₁ / d₂)) := by
  have h1 : Tendsto (fun t => (f₁ t - f₁ 0) / t) (𝓝[>] 0) (𝓝 d₁) :=
    ((hasDerivAt_iff_tendsto_slope.1 hd₁).mono_left
      (nhdsWithin_mono 0 fun _ hz => (Set.mem_Ioi.1 hz).ne')).congr
      fun t => by simp [slope_def_field]
  have h2 : Tendsto (fun t => (f₂ t - f₂ 0) / t) (𝓝[>] 0) (𝓝 d₂) :=
    ((hasDerivAt_iff_tendsto_slope.1 hd₂).mono_left
      (nhdsWithin_mono 0 fun _ hz => (Set.mem_Ioi.1 hz).ne')).congr
      fun t => by simp [slope_def_field]
  have hdiv : Tendsto (fun t => ((f₁ t - f₁ 0) / t) / ((f₂ t - f₂ 0) / t))
      (𝓝[>] 0) (𝓝 (d₁ / d₂)) := h1.div h2 hd₂_ne
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt (Set.mem_Ioi.1 ht)
  simp only [hf₁0, hf₂0, sub_zero]
  field_simp [ht0]

/-- On `[0, s]` where `0 ≤ y₁` and `0 ≤ y₂`, the Wronskian `W = y₁' y₂ - y₁ y₂'` is
nonnegative when `K₁ ≤ K₂`. -/
private lemma wronskian_nonneg_of_nonneg {y₁ y₁' y₁'' y₂ y₂' y₂'' K₁ K₂ : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s)
    (hy₁0 : y₁ 0 = 0) (hy₂0 : y₂ 0 = 0)
    (hy₁_deriv : ∀ t ∈ Icc 0 s, HasDerivAt y₁ (y₁' t) t)
    (hy₁'_deriv : ∀ t ∈ Icc 0 s, HasDerivAt y₁' (y₁'' t) t)
    (hy₂_deriv : ∀ t ∈ Icc 0 s, HasDerivAt y₂ (y₂' t) t)
    (hy₂'_deriv : ∀ t ∈ Icc 0 s, HasDerivAt y₂' (y₂'' t) t)
    (hode₁ : ∀ t ∈ Icc 0 s, y₁'' t + K₁ t * y₁ t = 0)
    (hode₂ : ∀ t ∈ Icc 0 s, y₂'' t + K₂ t * y₂ t = 0)
    (hK : ∀ t ∈ Icc 0 s, K₁ t ≤ K₂ t)
    (hy₁_nn : ∀ t ∈ Icc 0 s, 0 ≤ y₁ t)
    (hy₂_nn : ∀ t ∈ Icc 0 s, 0 ≤ y₂ t) :
    ∀ t ∈ Icc 0 s, 0 ≤ y₁' t * y₂ t - y₁ t * y₂' t := by
  let W : ℝ → ℝ := fun t => y₁' t * y₂ t - y₁ t * y₂' t
  let W' : ℝ → ℝ := fun t => (K₂ t - K₁ t) * y₁ t * y₂ t
  refine nonneg_of_deriv_nonneg (f' := W') hs ?_ ?_ ?_ (by simp [hy₁0, hy₂0])
  · exact ContinuousOn.sub
      (ContinuousOn.mul (fun t ht => (hy₁'_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hy₂_deriv t ht).continuousAt.continuousWithinAt))
      (ContinuousOn.mul (fun t ht => (hy₁_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hy₂'_deriv t ht).continuousAt.continuousWithinAt))
  · intro t ht
    have ht' : t ∈ Icc 0 s := Ioo_subset_Icc_self ht
    have hW : HasDerivAt W (y₁'' t * y₂ t + y₁' t * y₂' t - (y₁' t * y₂' t + y₁ t * y₂'' t)) t :=
      ((hy₁'_deriv t ht').mul (hy₂_deriv t ht')).sub ((hy₁_deriv t ht').mul (hy₂'_deriv t ht'))
    convert hW using 1
    have h1 := hode₁ t ht'
    have h2 := hode₂ t ht'
    dsimp only [W']
    rw [show y₁'' t = - (K₁ t * y₁ t) by linarith, show y₂'' t = - (K₂ t * y₂ t) by linarith]
    ring
  · intro t ht
    have ht' : t ∈ Icc 0 s := Ioo_subset_Icc_self ht
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 (hK t ht')) (hy₁_nn t ht')) (hy₂_nn t ht')

/-- **Scalar Sturm-Rauch positivity**: under `K₁ ≤ K₂`, `y₁(0) = y₂(0) = 0`,
`y₁'(0) = y₂'(0) > 0`, and `y₂ > 0` on `(0, T]`, we also have `y₁ > 0` on `(0, T]`. -/
theorem sturm_pos {y₁ y₁' y₁'' y₂ y₂' y₂'' K₁ K₂ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hy₁0 : y₁ 0 = 0) (hy₂0 : y₂ 0 = 0)
    (hd0 : y₁' 0 = y₂' 0) (hd0_pos : 0 < y₁' 0)
    (hy₁_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₁ (y₁' t) t)
    (hy₁'_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₁' (y₁'' t) t)
    (hy₂_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₂ (y₂' t) t)
    (hy₂'_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₂' (y₂'' t) t)
    (hode₁ : ∀ t ∈ Icc 0 T, y₁'' t + K₁ t * y₁ t = 0)
    (hode₂ : ∀ t ∈ Icc 0 T, y₂'' t + K₂ t * y₂ t = 0)
    (hK : ∀ t ∈ Icc 0 T, K₁ t ≤ K₂ t)
    (hy₂_pos : ∀ t ∈ Ioc 0 T, 0 < y₂ t) :
    ∀ t ∈ Ioc 0 T, 0 < y₁ t := by
  by_contra h_neg
  push Not at h_neg
  rcases h_neg with ⟨t₁, ht₁_mem, ht₁_le⟩
  let S : Set ℝ := { t ∈ Ioc 0 T | y₁ t ≤ 0 }
  have hS_ne : S.Nonempty := ⟨t₁, ht₁_mem, ht₁_le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht => ht.1.1.le⟩
  set t₀ := sInf S
  have hy₁_cont : ContinuousOn y₁ (Icc 0 T) :=
    fun t ht => (hy₁_deriv t ht).continuousAt.continuousWithinAt
  have hy₂_cont : ContinuousOn y₂ (Icc 0 T) :=
    fun t ht => (hy₂_deriv t ht).continuousAt.continuousWithinAt
  -- Near 0+, y₁ > 0 since y₁ 0 = 0 and y₁' 0 > 0
  have h_near_zero : ∃ δ > 0, δ ≤ T ∧ ∀ t ∈ Ioc 0 δ, 0 < y₁ t := by
    have htend : Tendsto (fun t => (y₁ t - y₁ 0) / t) (𝓝[>] 0) (𝓝 (y₁' 0)) :=
      ((hasDerivAt_iff_tendsto_slope.1 (hy₁_deriv 0 ⟨le_rfl, hT.le⟩)).mono_left
        (nhdsWithin_mono 0 fun _ hz => (Set.mem_Ioi.1 hz).ne')).congr
        fun t => by simp [slope_def_field]
    have h_ev : ∀ᶠ t in 𝓝[>] 0, 0 < (y₁ t - y₁ 0) / t :=
      htend.eventually (lt_mem_nhds hd0_pos)
    rcases (nhdsGT_basis 0).eventually_iff.1 h_ev with ⟨δ, hδ_pos, hδ⟩
    refine ⟨min (δ / 2) T, lt_min (half_pos hδ_pos) hT, min_le_right _ _, fun t ht => ?_⟩
    have h_pos_div : 0 < (y₁ t - y₁ 0) / t :=
      hδ ⟨ht.1, lt_of_le_of_lt (le_trans ht.2 (min_le_left _ _)) (half_lt_self hδ_pos)⟩
    rw [hy₁0, sub_zero] at h_pos_div
    exact (div_pos_iff.1 h_pos_div).elim (fun h => h.1) (fun h => by linarith [ht.1])
  rcases h_near_zero with ⟨δ, hδ_pos, hδ_le, hδ_pos_fn⟩
  have ht₀_ge : δ ≤ t₀ := le_csInf hS_ne fun t ht => by
    by_contra hlt
    have h_pos := hδ_pos_fn t ⟨ht.1.1, (not_le.1 hlt).le⟩
    linarith [ht.2]
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hδ_pos ht₀_ge
  have ht₀_le : t₀ ≤ T := (csInf_le hS_bdd ⟨ht₁_mem, ht₁_le⟩).trans ht₁_mem.2
  have hy₁_nn : ∀ t ∈ Icc 0 t₀, 0 ≤ y₁ t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hy₁0.ge
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · -- By continuity of y₁ on [0, t₀], y₁ t₀ ≥ 0
        have h_lim : ∀ s ∈ Ico 0 t₀, 0 ≤ y₁ s := fun s hs => by
          rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
          · exact hy₁0.ge
          · by_contra hneg
            have hs_mem : s ∈ S := ⟨⟨hs_pos, le_trans hs.2.le ht₀_le⟩, (not_le.1 hneg).le⟩
            exact absurd (csInf_le hS_bdd hs_mem) (not_le.2 hs.2)
        have h_ev : ∀ᶠ s in 𝓝[<] t₀, 0 ≤ y₁ s := by
          filter_upwards [Ico_mem_nhdsLT ht₀_pos] with s hs
          exact h_lim s hs
        have h_cont_t₀ : ContinuousWithinAt y₁ (Iio t₀) t₀ :=
          (hy₁_deriv t₀ ⟨ht₀_pos.le, ht₀_le⟩).continuousAt.continuousWithinAt
        exact ge_of_tendsto h_cont_t₀ h_ev
      · by_contra hneg
        have ht_mem : t ∈ S := ⟨⟨ht_pos, le_trans ht.2 ht₀_le⟩, (not_le.1 hneg).le⟩
        exact absurd (csInf_le hS_bdd ht_mem) (not_le.2 ht_lt)
  have hy₁_t₀_le : y₁ t₀ ≤ 0 := by
    -- t₀ ∈ closure S and S ⊆ {t | y₁ t ≤ 0} closed in [0, T]
    have h_ev : ∃ᶠ t in 𝓝[≥] t₀, t ∈ S := by
      rw [frequently_iff]
      intro U hU
      rcases mem_nhdsGE_iff_exists_Ico_subset.1 hU with ⟨b, htb, hsub⟩
      obtain ⟨t, htS, htb'⟩ := exists_lt_of_csInf_lt hS_ne htb
      exact ⟨t, hsub ⟨csInf_le hS_bdd htS, htb'⟩, htS⟩
    have h_cont_t₀ : ContinuousWithinAt y₁ (Ici t₀) t₀ :=
      (hy₁_deriv t₀ ⟨ht₀_pos.le, ht₀_le⟩).continuousAt.continuousWithinAt
    by_contra hneg
    have h_pos : 0 < y₁ t₀ := not_le.1 hneg
    have h_ev_pos : ∀ᶠ t in 𝓝[≥] t₀, 0 < y₁ t := h_cont_t₀.eventually (lt_mem_nhds h_pos)
    rcases (h_ev.and_eventually h_ev_pos).exists with ⟨t, htS, ht_pos⟩
    linarith [htS.2]
  have hy₂_nn : ∀ t ∈ Icc 0 t₀, 0 ≤ y₂ t := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hy₂0.ge
    · exact (hy₂_pos t ⟨ht_pos, le_trans ht.2 ht₀_le⟩).le
  have hW := wronskian_nonneg_of_nonneg ht₀_pos hy₁0 hy₂0
    (fun t ht => hy₁_deriv t ⟨ht.1, le_trans ht.2 ht₀_le⟩)
    (fun t ht => hy₁'_deriv t ⟨ht.1, le_trans ht.2 ht₀_le⟩)
    (fun t ht => hy₂_deriv t ⟨ht.1, le_trans ht.2 ht₀_le⟩)
    (fun t ht => hy₂'_deriv t ⟨ht.1, le_trans ht.2 ht₀_le⟩)
    (fun t ht => hode₁ t ⟨ht.1, le_trans ht.2 ht₀_le⟩)
    (fun t ht => hode₂ t ⟨ht.1, le_trans ht.2 ht₀_le⟩)
    (fun t ht => hK t ⟨ht.1, le_trans ht.2 ht₀_le⟩)
    hy₁_nn hy₂_nn
  -- Hence (y₁ / y₂)' = W / y₂^2 ≥ 0 on (0, t₀], and y₁/y₂ → 1 at 0+, so y₁ t₀ / y₂ t₀ ≥ 1
  have h_ratio_ge_one : 1 ≤ y₁ t₀ / y₂ t₀ := by
    refine le_of_tendsto_nhdsWithin_of_deriv_nonneg (f := fun t => y₁ t / y₂ t)
      (f' := fun t => (y₁' t * y₂ t - y₁ t * y₂' t) / y₂ t ^ 2) t₀ ht₀_pos ?_ ?_ ?_ ?_
    · exact (hy₁_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht₀_le))).div
        (hy₂_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht₀_le)))
        fun t ht => (hy₂_pos t ⟨ht.1, le_trans ht.2 ht₀_le⟩).ne'
    · intro t ht
      have ht_mem : t ∈ Icc 0 T := ⟨ht.1.le, le_trans ht.2.le ht₀_le⟩
      have hy₂_ne : y₂ t ≠ 0 := (hy₂_pos t ⟨ht.1, le_trans ht.2.le ht₀_le⟩).ne'
      exact (hy₁_deriv t ht_mem).div (hy₂_deriv t ht_mem) hy₂_ne
    · intro t ht
      have hWt := hW t ⟨ht.1.le, ht.2.le⟩
      exact div_nonneg hWt (sq_nonneg _)
    · have h1 := tendsto_div_nhdsWithin_zero hy₁0 hy₂0
        (hy₁_deriv 0 ⟨le_rfl, hT.le⟩) (hy₂_deriv 0 ⟨le_rfl, hT.le⟩) (hd0 ▸ hd0_pos.ne')
      rwa [hd0, div_self (hd0 ▸ hd0_pos.ne')] at h1
  have hy₂_t₀_pos : 0 < y₂ t₀ := hy₂_pos t₀ ⟨ht₀_pos, ht₀_le⟩
  have hy₁_t₀_ge : y₂ t₀ ≤ y₁ t₀ := (one_le_div hy₂_t₀_pos).1 h_ratio_ge_one
  linarith

/-- **Scalar Sturm-Rauch logarithmic derivative comparison**:
`y₂'(t) / y₂(t) ≤ y₁'(t) / y₁(t)` for all `t ∈ (0, T]`. -/
theorem sturm_ratio_ge {y₁ y₁' y₁'' y₂ y₂' y₂'' K₁ K₂ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hy₁0 : y₁ 0 = 0) (hy₂0 : y₂ 0 = 0)
    (hd0 : y₁' 0 = y₂' 0) (hd0_pos : 0 < y₁' 0)
    (hy₁_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₁ (y₁' t) t)
    (hy₁'_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₁' (y₁'' t) t)
    (hy₂_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₂ (y₂' t) t)
    (hy₂'_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₂' (y₂'' t) t)
    (hode₁ : ∀ t ∈ Icc 0 T, y₁'' t + K₁ t * y₁ t = 0)
    (hode₂ : ∀ t ∈ Icc 0 T, y₂'' t + K₂ t * y₂ t = 0)
    (hK : ∀ t ∈ Icc 0 T, K₁ t ≤ K₂ t)
    (hy₂_pos : ∀ t ∈ Ioc 0 T, 0 < y₂ t) :
    ∀ t ∈ Ioc 0 T, y₂' t / y₂ t ≤ y₁' t / y₁ t := by
  have hy₁_pos := sturm_pos hT hy₁0 hy₂0 hd0 hd0_pos hy₁_deriv hy₁'_deriv hy₂_deriv hy₂'_deriv
    hode₁ hode₂ hK hy₂_pos
  have hy₁_nn : ∀ t ∈ Icc 0 T, 0 ≤ y₁ t := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact hy₁0.ge
    · exact (hy₁_pos t ⟨hpos, ht.2⟩).le
  have hy₂_nn : ∀ t ∈ Icc 0 T, 0 ≤ y₂ t := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact hy₂0.ge
    · exact (hy₂_pos t ⟨hpos, ht.2⟩).le
  have hW := wronskian_nonneg_of_nonneg hT hy₁0 hy₂0 hy₁_deriv hy₁'_deriv hy₂_deriv hy₂'_deriv
    hode₁ hode₂ hK hy₁_nn hy₂_nn
  intro t ht
  have h1 := hy₁_pos t ht
  have h2 := hy₂_pos t ht
  have hWt := hW t ⟨ht.1.le, ht.2⟩
  rw [div_le_div_iff₀ h2 h1]
  linarith

/-- **Scalar Sturm-Rauch amplitude comparison**:
`y₂(t) ≤ y₁(t)` for all `t ∈ [0, T]`. -/
theorem sturm_le {y₁ y₁' y₁'' y₂ y₂' y₂'' K₁ K₂ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hy₁0 : y₁ 0 = 0) (hy₂0 : y₂ 0 = 0)
    (hd0 : y₁' 0 = y₂' 0) (hd0_pos : 0 < y₁' 0)
    (hy₁_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₁ (y₁' t) t)
    (hy₁'_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₁' (y₁'' t) t)
    (hy₂_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₂ (y₂' t) t)
    (hy₂'_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₂' (y₂'' t) t)
    (hode₁ : ∀ t ∈ Icc 0 T, y₁'' t + K₁ t * y₁ t = 0)
    (hode₂ : ∀ t ∈ Icc 0 T, y₂'' t + K₂ t * y₂ t = 0)
    (hK : ∀ t ∈ Icc 0 T, K₁ t ≤ K₂ t)
    (hy₂_pos : ∀ t ∈ Ioc 0 T, 0 < y₂ t) :
    ∀ t ∈ Icc 0 T, y₂ t ≤ y₁ t := by
  have hy₁_pos := sturm_pos hT hy₁0 hy₂0 hd0 hd0_pos hy₁_deriv hy₁'_deriv hy₂_deriv hy₂'_deriv
    hode₁ hode₂ hK hy₂_pos
  have hy₁_nn : ∀ t ∈ Icc 0 T, 0 ≤ y₁ t := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact hy₁0.ge
    · exact (hy₁_pos t ⟨hpos, ht.2⟩).le
  have hy₂_nn : ∀ t ∈ Icc 0 T, 0 ≤ y₂ t := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact hy₂0.ge
    · exact (hy₂_pos t ⟨hpos, ht.2⟩).le
  have hW := wronskian_nonneg_of_nonneg hT hy₁0 hy₂0 hy₁_deriv hy₁'_deriv hy₂_deriv hy₂'_deriv
    hode₁ hode₂ hK hy₁_nn hy₂_nn
  have hy₁_cont : ContinuousOn y₁ (Icc 0 T) :=
    fun t ht => (hy₁_deriv t ht).continuousAt.continuousWithinAt
  have hy₂_cont : ContinuousOn y₂ (Icc 0 T) :=
    fun t ht => (hy₂_deriv t ht).continuousAt.continuousWithinAt
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hy₁0, hy₂0]
  · have h_ratio : 1 ≤ y₁ t / y₂ t := by
      refine le_of_tendsto_nhdsWithin_of_deriv_nonneg (f := fun s => y₁ s / y₂ s)
        (f' := fun s => (y₁' s * y₂ s - y₁ s * y₂' s) / y₂ s ^ 2) t ht_pos ?_ ?_ ?_ ?_
      · exact (hy₁_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))).div
          (hy₂_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)))
          fun s hs => (hy₂_pos s ⟨hs.1, le_trans hs.2 ht.2⟩).ne'
      · intro s hs
        have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, le_trans hs.2.le ht.2⟩
        exact (hy₁_deriv s hs_mem).div (hy₂_deriv s hs_mem)
          (hy₂_pos s ⟨hs.1, le_trans hs.2.le ht.2⟩).ne'
      · intro s hs
        exact div_nonneg (hW s ⟨hs.1.le, le_trans hs.2.le ht.2⟩) (sq_nonneg _)
      · have h1 := tendsto_div_nhdsWithin_zero hy₁0 hy₂0
          (hy₁_deriv 0 ⟨le_rfl, hT.le⟩) (hy₂_deriv 0 ⟨le_rfl, hT.le⟩) (hd0 ▸ hd0_pos.ne')
        rwa [hd0, div_self (hd0 ▸ hd0_pos.ne')] at h1
    exact (one_le_div (hy₂_pos t ⟨ht_pos, ht.2⟩)).1 h_ratio

section VectorJacobi

/-- Derivative of `t ↦ ‖J t‖` at `t` when `J t ≠ 0` and `HasDerivAt J (J' t) t`. -/
private lemma hasDerivAt_norm_jacobi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J J' : ℝ → E} {t : ℝ} (hJ_deriv : HasDerivAt J (J' t) t) (hJ_ne : J t ≠ 0) :
    HasDerivAt (fun s => ‖J s‖) (inner ℝ (J' t) (J t) / ‖J t‖) t := by
  have h_sq : HasDerivAt (fun s => inner ℝ (J s) (J s)) (2 * inner ℝ (J' t) (J t)) t := by
    have h := hJ_deriv.inner ℝ hJ_deriv
    convert h using 1
    rw [real_inner_comm (J t) (J' t)]
    ring
  have h_pos : 0 < inner ℝ (J t) (J t) := real_inner_self_pos.2 hJ_ne
  have h_sqrt := h_sq.sqrt h_pos.ne'
  have h_eq : (fun s => √(inner ℝ (J s) (J s))) = fun s => ‖J s‖ := by
    ext s; exact (norm_eq_sqrt_real_inner (J s)).symm
  rw [h_eq] at h_sqrt
  convert h_sqrt using 1
  rw [← norm_eq_sqrt_real_inner (J t)]
  have h_norm_ne : ‖J t‖ ≠ 0 := norm_ne_zero_iff.2 hJ_ne
  field_simp

/-- Limit of `‖J t‖ / y₂ t` as `t → 0+` when `J 0 = 0`, `y₂ 0 = 0`, `y₂' 0 ≠ 0`. -/
private lemma tendsto_norm_div_nhdsWithin_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {J : ℝ → E} {y₂ : ℝ → ℝ} {v₀ : E} {d₂ : ℝ}
    (hJ0 : J 0 = 0) (hy₂0 : y₂ 0 = 0)
    (hdJ : HasDerivAt J v₀ 0) (hd₂ : HasDerivAt y₂ d₂ 0) (hd₂_ne : d₂ ≠ 0) :
    Tendsto (fun t => ‖J t‖ / y₂ t) (𝓝[>] 0) (𝓝 (‖v₀‖ / d₂)) := by
  have h1 : Tendsto (fun t => ‖(t - 0)⁻¹ • (J t - J 0)‖) (𝓝[>] 0) (𝓝 ‖v₀‖) := by
    simpa [slope] using
      ((hasDerivAt_iff_tendsto_slope.1 hdJ).mono_left
        (nhdsWithin_mono 0 fun _ hz => (Set.mem_Ioi.1 hz).ne')).norm
  have h2 : Tendsto (fun t => (y₂ t - y₂ 0) / t) (𝓝[>] 0) (𝓝 d₂) :=
    ((hasDerivAt_iff_tendsto_slope.1 hd₂).mono_left
      (nhdsWithin_mono 0 fun _ hz => (Set.mem_Ioi.1 hz).ne')).congr
      fun t => by simp [slope_def_field]
  have hdiv := h1.div h2 hd₂_ne
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := Set.mem_Ioi.1 ht
  simp only [Pi.div_apply, hJ0, hy₂0, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos ht_pos]
  field_simp [ht_pos.ne']

/-- **Vector Jacobi-field Rauch comparison (Wronskian / logarithmic derivative)**:
Let `J : ℝ → E` satisfy `J''(t) + R(t)(J(t)) = 0` on `[0, T]` with `J(0) = 0`, `‖J'(0)‖ = y₂'(0) > 0`,
and `J(t) ≠ 0` on `(0, T]`. If `inner ℝ (R t v) v ≤ K₂ t * ‖v‖^2` and `y₂` satisfies
`y₂'' + K₂(t) y₂ = 0` with `y₂(0) = 0` and `y₂ > 0` on `(0, T]`, then
`y₂'(t) / y₂(t) ≤ inner ℝ (J'(t)) (J(t)) / ‖J(t)‖^2` for all `t ∈ (0, T]`. -/
theorem rauch_comparison_log_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J J' J'' : ℝ → E} {R : ℝ → E →ₗ[ℝ] E} {y₂ y₂' y₂'' K₂ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hJ0 : J 0 = 0) (hy₂0 : y₂ 0 = 0)
    (_hd0 : ‖J' 0‖ = y₂' 0) (_hd0_pos : 0 < y₂' 0)
    (hJ_deriv : ∀ t ∈ Icc 0 T, HasDerivAt J (J' t) t)
    (hJ'_deriv : ∀ t ∈ Icc 0 T, HasDerivAt J' (J'' t) t)
    (hy₂_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₂ (y₂' t) t)
    (hy₂'_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₂' (y₂'' t) t)
    (hjac : ∀ t ∈ Icc 0 T, J'' t + R t (J t) = 0)
    (hode₂ : ∀ t ∈ Icc 0 T, y₂'' t + K₂ t * y₂ t = 0)
    (hK : ∀ t ∈ Icc 0 T, ∀ v : E, inner ℝ (R t v) v ≤ K₂ t * ‖v‖ ^ 2)
    (hJ_ne : ∀ t ∈ Ioc 0 T, J t ≠ 0)
    (hy₂_pos : ∀ t ∈ Ioc 0 T, 0 < y₂ t) :
    ∀ t ∈ Ioc 0 T, y₂' t / y₂ t ≤ inner ℝ (J' t) (J t) / ‖J t‖ ^ 2 := by
  let f₁ : ℝ → ℝ := fun t => ‖J t‖
  let f₁' : ℝ → ℝ := fun t => inner ℝ (J' t) (J t) / ‖J t‖
  let W : ℝ → ℝ := fun t => f₁' t * y₂ t - f₁ t * y₂' t
  have hf₁_deriv : ∀ t ∈ Ioc 0 T, HasDerivAt f₁ (f₁' t) t := fun t ht =>
    hasDerivAt_norm_jacobi (hJ_deriv t ⟨ht.1.le, ht.2⟩) (hJ_ne t ht)
  have hf₁'_deriv : ∀ t ∈ Ioc 0 T,
      HasDerivAt f₁'
        (((inner ℝ (J'' t) (J t) + inner ℝ (J' t) (J' t)) * ‖J t‖ -
          inner ℝ (J' t) (J t) * f₁' t) / ‖J t‖ ^ 2) t := by
    intro t ht
    have ht_mem : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have h_num : HasDerivAt (fun s => inner ℝ (J' s) (J s))
        (inner ℝ (J'' t) (J t) + inner ℝ (J' t) (J' t)) t := by
      rw [add_comm]
      exact (hJ'_deriv t ht_mem).inner ℝ (hJ_deriv t ht_mem)
    exact h_num.div (hf₁_deriv t ht) (norm_ne_zero_iff.2 (hJ_ne t ht))
  have hW_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt W
        ((((inner ℝ (J'' t) (J t) + inner ℝ (J' t) (J' t)) * ‖J t‖ -
          inner ℝ (J' t) (J t) * f₁' t) / ‖J t‖ ^ 2) * y₂ t + f₁' t * y₂' t -
          (f₁' t * y₂' t + f₁ t * y₂'' t)) t := by
    intro t ht
    have ht_oc : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
    have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    exact ((hf₁'_deriv t ht_oc).mul (hy₂_deriv t ht_cc)).sub
      ((hf₁_deriv t ht_oc).mul (hy₂'_deriv t ht_cc))
  have hW_deriv_nonneg : ∀ t ∈ Ioo 0 T,
      0 ≤ (((inner ℝ (J'' t) (J t) + inner ℝ (J' t) (J' t)) * ‖J t‖ -
          inner ℝ (J' t) (J t) * f₁' t) / ‖J t‖ ^ 2) * y₂ t + f₁' t * y₂' t -
          (f₁' t * y₂' t + f₁ t * y₂'' t) := by
    intro t ht
    have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have ht_oc : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
    have hJn : 0 < ‖J t‖ := norm_pos_iff.2 (hJ_ne t ht_oc)
    have hy2p : 0 < y₂ t := hy₂_pos t ht_oc
    have h_cs : inner ℝ (J' t) (J t) ^ 2 ≤ ‖J' t‖ ^ 2 * ‖J t‖ ^ 2 := by
      have h1 : |inner ℝ (J' t) (J t)| ≤ ‖J' t‖ * ‖J t‖ := abs_real_inner_le_norm (J' t) (J t)
      calc inner ℝ (J' t) (J t) ^ 2 = |inner ℝ (J' t) (J t)| ^ 2 := (sq_abs _).symm
        _ ≤ (‖J' t‖ * ‖J t‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ‖J' t‖ ^ 2 * ‖J t‖ ^ 2 := mul_pow _ _ _
    have h_jac_t : J'' t = - R t (J t) := by
      have := hjac t ht_cc; exact eq_neg_of_add_eq_zero_left this
    have h_curv : - (K₂ t * ‖J t‖ ^ 2) ≤ inner ℝ (J'' t) (J t) := by
      rw [h_jac_t, inner_neg_left]
      exact neg_le_neg (hK t ht_cc (J t))
    have h_ode₂_t : y₂'' t = - (K₂ t * y₂ t) := by
      have := hode₂ t ht_cc; exact eq_neg_of_add_eq_zero_left this
    have h_inner_self : inner ℝ (J' t) (J' t) = ‖J' t‖ ^ 2 := real_inner_self_eq_norm_sq (J' t)
    have h_f1''_ge : - (K₂ t * ‖J t‖) ≤
        ((inner ℝ (J'' t) (J t) + inner ℝ (J' t) (J' t)) * ‖J t‖ -
          inner ℝ (J' t) (J t) * f₁' t) / ‖J t‖ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hJn)]
      dsimp only [f₁']
      have h_id : ((inner ℝ (J'' t) (J t) + inner ℝ (J' t) (J' t)) * ‖J t‖ -
          inner ℝ (J' t) (J t) * (inner ℝ (J' t) (J t) / ‖J t‖)) * ‖J t‖ =
          inner ℝ (J'' t) (J t) * ‖J t‖ ^ 2 +
            (‖J' t‖ ^ 2 * ‖J t‖ ^ 2 - inner ℝ (J' t) (J t) ^ 2) := by
        rw [h_inner_self]; field_simp [hJn.ne']; ring
      refine le_of_mul_le_mul_right ?_ hJn
      rw [h_id]
      have h_lhs : - (K₂ t * ‖J t‖) * ‖J t‖ ^ 2 * ‖J t‖ = - (K₂ t * ‖J t‖ ^ 2) * ‖J t‖ ^ 2 := by ring
      rw [h_lhs]
      nlinarith [sq_nonneg ‖J t‖]
    have h_f1''_mul : - (K₂ t * ‖J t‖) * y₂ t ≤
        (((inner ℝ (J'' t) (J t) + inner ℝ (J' t) (J' t)) * ‖J t‖ -
          inner ℝ (J' t) (J t) * f₁' t) / ‖J t‖ ^ 2) * y₂ t :=
      mul_le_mul_of_nonneg_right h_f1''_ge hy2p.le
    dsimp only [f₁]
    rw [h_ode₂_t]
    linarith
  have hW_cont : ContinuousOn W (Ioc 0 T) := by
    refine ContinuousOn.sub (ContinuousOn.mul (ContinuousOn.div ?_ ?_ ?_) ?_) (ContinuousOn.mul ?_ ?_)
    · exact fun t ht => ((hJ'_deriv t ⟨ht.1.le, ht.2⟩).continuousAt.inner
        (hJ_deriv t ⟨ht.1.le, ht.2⟩).continuousAt).continuousWithinAt
    · exact fun t ht => (hf₁_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => norm_ne_zero_iff.2 (hJ_ne t ht)
    · exact fun t ht => (hy₂_deriv t ⟨ht.1.le, ht.2⟩).continuousAt.continuousWithinAt
    · exact fun t ht => (hf₁_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hy₂'_deriv t ⟨ht.1.le, ht.2⟩).continuousAt.continuousWithinAt
  have hW_tend : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    have h_y₂_0 : Tendsto y₂ (𝓝[>] 0) (𝓝 0) := by
      simpa [hy₂0] using (hy₂_deriv 0 ⟨le_rfl, hT.le⟩).continuousAt.continuousWithinAt.tendsto
    have h_y₂'_0 : Tendsto y₂' (𝓝[>] 0) (𝓝 (y₂' 0)) :=
      (hy₂'_deriv 0 ⟨le_rfl, hT.le⟩).continuousAt.continuousWithinAt.tendsto
    have h_f₁_0 : Tendsto f₁ (𝓝[>] 0) (𝓝 0) := by
      have hJ_cont : Tendsto J (𝓝[>] 0) (𝓝 0) := by
        simpa [hJ0] using (hJ_deriv 0 ⟨le_rfl, hT.le⟩).continuousAt.continuousWithinAt.tendsto
      simpa using hJ_cont.norm
    have h_f₁'_bdd : Tendsto (fun t => f₁' t * y₂ t) (𝓝[>] 0) (𝓝 0) := by
      have hJ'_norm : Tendsto (fun t => ‖J' t‖) (𝓝[>] 0) (𝓝 ‖J' 0‖) :=
        (hJ'_deriv 0 ⟨le_rfl, hT.le⟩).continuousAt.continuousWithinAt.tendsto.norm
      have h_prod_0 : Tendsto (fun t => ‖J' t‖ * |y₂ t|) (𝓝[>] 0) (𝓝 0) := by
        simpa using hJ'_norm.mul h_y₂_0.abs
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h_prod_0.neg) h_prod_0 ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
        have hJn : 0 < ‖J t‖ := norm_pos_iff.2 (hJ_ne t ⟨ht.1, ht.2.le⟩)
        have hf1_le : |f₁' t| ≤ ‖J' t‖ := by
          dsimp only [f₁']
          rw [abs_div, abs_of_pos hJn, div_le_iff₀ hJn]
          exact abs_real_inner_le_norm (J' t) (J t)
        have h_abs : |f₁' t * y₂ t| ≤ ‖J' t‖ * |y₂ t| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hf1_le (abs_nonneg _)
        exact neg_le_of_abs_le h_abs
      · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
        have hJn : 0 < ‖J t‖ := norm_pos_iff.2 (hJ_ne t ⟨ht.1, ht.2.le⟩)
        have hf1_le : |f₁' t| ≤ ‖J' t‖ := by
          dsimp only [f₁']
          rw [abs_div, abs_of_pos hJn, div_le_iff₀ hJn]
          exact abs_real_inner_le_norm (J' t) (J t)
        have h_abs : |f₁' t * y₂ t| ≤ ‖J' t‖ * |y₂ t| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hf1_le (abs_nonneg _)
        exact (le_abs_self _).trans h_abs
    simpa using h_f₁'_bdd.sub (h_f₁_0.mul h_y₂'_0)
  have hW_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ W t := fun t ht =>
    le_of_tendsto_nhdsWithin_of_deriv_nonneg t ht.1 (hW_cont.mono (Ioc_subset_Ioc_right ht.2))
      (fun s hs => hW_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
      (fun s hs => hW_deriv_nonneg s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
      hW_tend
  intro t ht
  have hJn : 0 < ‖J t‖ := norm_pos_iff.2 (hJ_ne t ht)
  have hy2p : 0 < y₂ t := hy₂_pos t ht
  have hWt := hW_nonneg t ht
  dsimp only [W, f₁, f₁'] at hWt
  rw [div_le_div_iff₀ hy2p (sq_pos_of_pos hJn)]
  have h_mul := mul_le_mul_of_nonneg_right (show y₂' t * ‖J t‖ ≤ (inner ℝ (J' t) (J t) / ‖J t‖) * y₂ t by linarith) hJn.le
  have h_eq : (inner ℝ (J' t) (J t) / ‖J t‖) * y₂ t * ‖J t‖ = inner ℝ (J' t) (J t) * y₂ t := by
    field_simp [hJn.ne']
  linarith

/-- **Vector Jacobi-field Rauch comparison (norm bound)**:
Under the hypotheses of `rauch_comparison_log_deriv`, `y₂(t) ≤ ‖J(t)‖` for all `t ∈ [0, T]`. -/
theorem rauch_comparison_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J J' J'' : ℝ → E} {R : ℝ → E →ₗ[ℝ] E} {y₂ y₂' y₂'' K₂ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hJ0 : J 0 = 0) (hy₂0 : y₂ 0 = 0)
    (hd0 : ‖J' 0‖ = y₂' 0) (hd0_pos : 0 < y₂' 0)
    (hJ_deriv : ∀ t ∈ Icc 0 T, HasDerivAt J (J' t) t)
    (hJ'_deriv : ∀ t ∈ Icc 0 T, HasDerivAt J' (J'' t) t)
    (hy₂_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₂ (y₂' t) t)
    (hy₂'_deriv : ∀ t ∈ Icc 0 T, HasDerivAt y₂' (y₂'' t) t)
    (hjac : ∀ t ∈ Icc 0 T, J'' t + R t (J t) = 0)
    (hode₂ : ∀ t ∈ Icc 0 T, y₂'' t + K₂ t * y₂ t = 0)
    (hK : ∀ t ∈ Icc 0 T, ∀ v : E, inner ℝ (R t v) v ≤ K₂ t * ‖v‖ ^ 2)
    (hJ_ne : ∀ t ∈ Ioc 0 T, J t ≠ 0)
    (hy₂_pos : ∀ t ∈ Ioc 0 T, 0 < y₂ t) :
    ∀ t ∈ Icc 0 T, y₂ t ≤ ‖J t‖ := by
  have h_log := rauch_comparison_log_deriv hT hJ0 hy₂0 hd0 hd0_pos hJ_deriv hJ'_deriv hy₂_deriv
    hy₂'_deriv hjac hode₂ hK hJ_ne hy₂_pos
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hJ0, hy₂0]
  · have h_ratio : 1 ≤ ‖J t‖ / y₂ t := by
      refine le_of_tendsto_nhdsWithin_of_deriv_nonneg (f := fun s => ‖J s‖ / y₂ s)
        (f' := fun s => ((inner ℝ (J' s) (J s) / ‖J s‖) * y₂ s - ‖J s‖ * y₂' s) / y₂ s ^ 2)
        t ht_pos ?_ ?_ ?_ ?_
      · refine ContinuousOn.div ?_ ?_ fun s hs => (hy₂_pos s ⟨hs.1, le_trans hs.2 ht.2⟩).ne'
        · exact fun s hs => (hasDerivAt_norm_jacobi (hJ_deriv s ⟨hs.1.le, le_trans hs.2 ht.2⟩)
            (hJ_ne s ⟨hs.1, le_trans hs.2 ht.2⟩)).continuousAt.continuousWithinAt
        · exact fun s hs => (hy₂_deriv s ⟨hs.1.le, le_trans hs.2 ht.2⟩).continuousAt.continuousWithinAt
      · intro s hs
        have hs_oc : s ∈ Ioc 0 T := ⟨hs.1, le_trans hs.2.le ht.2⟩
        have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, le_trans hs.2.le ht.2⟩
        exact (hasDerivAt_norm_jacobi (hJ_deriv s hs_cc) (hJ_ne s hs_oc)).div
          (hy₂_deriv s hs_cc) (hy₂_pos s hs_oc).ne'
      · intro s hs
        have hs_oc : s ∈ Ioc 0 T := ⟨hs.1, le_trans hs.2.le ht.2⟩
        have hJn : 0 < ‖J s‖ := norm_pos_iff.2 (hJ_ne s hs_oc)
        have hy2p : 0 < y₂ s := hy₂_pos s hs_oc
        have h_log_s := h_log s hs_oc
        rw [div_le_div_iff₀ hy2p (sq_pos_of_pos hJn)] at h_log_s
        refine div_nonneg ?_ (sq_nonneg _)
        have h_mul := mul_le_mul_of_nonneg_right h_log_s (inv_pos.2 hJn).le
        have h_lhs : y₂' s * ‖J s‖ ^ 2 * ‖J s‖⁻¹ = y₂' s * ‖J s‖ := by field_simp [hJn.ne']
        have h_rhs : inner ℝ (J' s) (J s) * y₂ s * ‖J s‖⁻¹ = (inner ℝ (J' s) (J s) / ‖J s‖) * y₂ s := by
          field_simp [hJn.ne']
        linarith
      · have h1 := tendsto_norm_div_nhdsWithin_zero hJ0 hy₂0
          (hJ_deriv 0 ⟨le_rfl, hT.le⟩) (hy₂_deriv 0 ⟨le_rfl, hT.le⟩) hd0_pos.ne'
        rwa [hd0, div_self hd0_pos.ne'] at h1
    exact (one_le_div (hy₂_pos t ⟨ht_pos, ht.2⟩)).1 h_ratio

end VectorJacobi

end RauchComparison
