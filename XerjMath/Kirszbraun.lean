module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Order.Zorn
public import Mathlib.Tactic

/-!
# Kirszbraun's Theorem

Formalizes Kirszbraun's theorem for real Hilbert spaces: any `L`-Lipschitz map `f : S → H₂`
defined on an arbitrary subset `S` of a real inner product space `H₁` into a real Hilbert space
`H₂` extends to an `L`-Lipschitz map `F : H₁ → H₂` on the whole space `H₁`.
-/

public section

namespace Kirszbraun

open Metric

/-- **Kirszbraun finite intersection lemma**: for finite families `x : ι → H₁` and `y : ι → H₂`
with `‖y i - y j‖ ≤ L * ‖x i - x j‖` and any `z : H₁`, the closed balls
`closedBall (y i) (L * ‖z - x i‖)` have a common point in `H₂`. -/
private lemma kirszbraun_finite {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (x : ι → H₁) (y : ι → H₂) (L : ℝ) (hL : 0 < L)
    (hlip : ∀ i j, ‖y i - y j‖ ≤ L * ‖x i - x j‖) (z : H₁) :
    ∃ w : H₂, ∀ i, ‖w - y i‖ ≤ L * ‖z - x i‖ := by
  by_cases hz : ∃ i, z = x i
  · obtain ⟨i₀, rfl⟩ := hz
    refine ⟨y i₀, fun i => ?_⟩
    exact hlip i₀ i
  push Not at hz
  have hd_pos : ∀ i, 0 < L * ‖z - x i‖ := fun i =>
    mul_pos hL (norm_pos_iff.mpr (sub_ne_zero.mpr (hz i)))
  let W : Submodule ℝ H₂ := Submodule.span ℝ (Set.range y)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
  have hyW : ∀ i, y i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  let g : W → ℝ := fun w => Finset.univ.sup' Finset.univ_nonempty
    (fun i => ‖(w : H₂) - y i‖ / (L * ‖z - x i‖))
  have hg_cont : Continuous g := by
    refine Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => ?_)
    exact ((continuous_subtypeVal.sub continuous_const).norm).div_const _
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let R : ℝ := ‖y i₀‖ + g 0 * (L * ‖z - x i₀‖) + 1
  have hR_pos : 0 ≤ R := by
    have hg0 : 0 ≤ g 0 := by
      calc 0 ≤ ‖((0 : W) : H₂) - y i₀‖ / (L * ‖z - x i₀‖) := by positivity
        _ ≤ g 0 := Finset.le_sup' (fun i => ‖((0 : W) : H₂) - y i‖ / (L * ‖z - x i‖)) (Finset.mem_univ i₀)
    positivity
  have hKW_ne : (Metric.closedBall (0 : W) R).Nonempty := ⟨0, mem_closedBall_self hR_pos⟩
  obtain ⟨w_min, _, hw_min⟩ :=
    (isCompact_closedBall (0 : W) R).exists_isMinOn hKW_ne hg_cont.continuousOn
  have hw_glob : ∀ w : W, g w_min ≤ g w := by
    intro w
    by_cases hw : w ∈ Metric.closedBall (0 : W) R
    · exact hw_min hw
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
      have h0 : g w_min ≤ g 0 := hw_min (mem_closedBall_self hR_pos)
      have hw_norm : R < ‖(w : H₂)‖ := hw
      have hge : g 0 < ‖(w : H₂) - y i₀‖ / (L * ‖z - x i₀‖) := by
        rw [lt_div_iff₀ (hd_pos i₀)]
        have htri : ‖(w : H₂)‖ - ‖y i₀‖ ≤ ‖(w : H₂) - y i₀‖ := norm_sub_norm_le _ _
        linarith
      have hle_g : ‖(w : H₂) - y i₀‖ / (L * ‖z - x i₀‖) ≤ g w :=
        Finset.le_sup' (fun i => ‖(w : H₂) - y i‖ / (L * ‖z - x i‖)) (Finset.mem_univ i₀)
      linarith
  set r := g w_min
  by_cases hr : r ≤ 1
  · refine ⟨(w_min : H₂), fun i => ?_⟩
    have hi : ‖(w_min : H₂) - y i‖ / (L * ‖z - x i‖) ≤ r :=
      Finset.le_sup' (fun j => ‖(w_min : H₂) - y j‖ / (L * ‖z - x j‖)) (Finset.mem_univ i)
    rw [div_le_iff₀ (hd_pos i)] at hi
    calc ‖(w_min : H₂) - y i‖ ≤ r * (L * ‖z - x i‖) := hi
      _ ≤ 1 * (L * ‖z - x i‖) := mul_le_mul_of_nonneg_right hr (le_of_lt (hd_pos i))
      _ = L * ‖z - x i‖ := one_mul _
  exfalso
  push Not at hr
  let I : Finset ι := Finset.univ.filter (fun i => ‖(w_min : H₂) - y i‖ / (L * ‖z - x i‖) = r)
  have hI_ne : I.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => ‖(w_min : H₂) - y i‖ / (L * ‖z - x i‖))
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  let K : Set H₂ := convexHull ℝ (y '' (I : Set ι))
  have hK_ne : K.Nonempty := by
    obtain ⟨i, hi⟩ := hI_ne
    exact ⟨y i, subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩
  have hK_compact : IsCompact K := (Set.Finite.image y I.finite_toSet).isCompact_convexHull ℝ
  have hK_convex : Convex ℝ K := convex_convexHull ℝ _
  have hw_in_K : (w_min : H₂) ∈ K := by
    by_contra hnot
    obtain ⟨v, hv_mem, hv_min⟩ :=
      exists_norm_eq_iInf_of_complete_convex hK_ne hK_compact.isComplete hK_convex (w_min : H₂)
    have hv_ne : v ≠ (w_min : H₂) := fun h => hnot (h ▸ hv_mem)
    have hvW : v ∈ W := by
      have hsub : convexHull ℝ (y '' (I : Set ι)) ⊆ (W : Set H₂) :=
        convexHull_min (by rintro _ ⟨i, _, rfl⟩; exact hyW i) W.convex
      exact hsub hv_mem
    let d : H₂ := v - (w_min : H₂)
    have hd_pos_norm : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne))
    have hproj : ∀ i ∈ I, ‖d‖ ^ 2 ≤ @inner ℝ H₂ _ (y i - (w_min : H₂)) d := by
      intro i hi
      have hyiK : y i ∈ K := subset_convexHull ℝ _ ⟨i, hi, rfl⟩
      have hineq : ∀ t : ℝ, 0 < t → t ≤ 1 →
          ‖(w_min : H₂) - v‖ ^ 2 ≤ ‖(w_min : H₂) - ((1 - t) • v + t • y i)‖ ^ 2 := by
        intro t ht0 ht1
        have hmem : (1 - t) • v + t • y i ∈ K := hK_convex hv_mem hyiK (by linarith) (le_of_lt ht0) (by ring)
        have hle := ciInf_le ⟨0, Set.forall_mem_range.2 fun (w : K) => norm_nonneg ((w_min : H₂) - w)⟩
          ⟨(1 - t) • v + t • y i, hmem⟩
        rw [← hv_min] at hle
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hexp : ∀ t : ℝ, ‖(w_min : H₂) - ((1 - t) • v + t • y i)‖ ^ 2 =
          ‖(w_min : H₂) - v‖ ^ 2 - 2 * t * @inner ℝ H₂ _ ((w_min : H₂) - v) (y i - v) +
          t ^ 2 * ‖y i - v‖ ^ 2 := by
        intro t
        have hvec : (w_min : H₂) - ((1 - t) • v + t • y i) = ((w_min : H₂) - v) - t • (y i - v) := by
          module
        rw [hvec, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
        ring
      have hinner_le : @inner ℝ H₂ _ ((w_min : H₂) - v) (y i - v) ≤ 0 := by
        by_contra hgt
        push Not at hgt
        let t := min 1 (@inner ℝ H₂ _ ((w_min : H₂) - v) (y i - v) / (‖y i - v‖ ^ 2 + 1))
        have ht0 : 0 < t := lt_min one_pos (div_pos hgt (by positivity))
        have ht1 : t ≤ 1 := min_le_left _ _
        have ht2 : t * (‖y i - v‖ ^ 2 + 1) ≤ @inner ℝ H₂ _ ((w_min : H₂) - v) (y i - v) := by
          rw [← le_div_iff₀ (by positivity)]
          exact min_le_right _ _
        have hquad := hineq t ht0 ht1
        rw [hexp t] at hquad
        have h1 : 2 * t * @inner ℝ H₂ _ ((w_min : H₂) - v) (y i - v) ≤ t ^ 2 * ‖y i - v‖ ^ 2 := by linarith
        have h2 : 2 * @inner ℝ H₂ _ ((w_min : H₂) - v) (y i - v) ≤ t * ‖y i - v‖ ^ 2 := by
          nlinarith
        nlinarith [sq_nonneg (‖y i - v‖)]
      have hid : y i - (w_min : H₂) = (y i - v) + d := by simp only [d]; abel
      have hd_eq : d = -((w_min : H₂) - v) := by simp only [d]; abel
      rw [hid, inner_add_left, real_inner_self_eq_norm_sq, hd_eq, inner_neg_right]
      rw [real_inner_comm]
      linarith
    -- Now move `w_min` by `t • (⟨v, hvW⟩ - w_min)` for small `t > 0`
    have hlt_nonI : ∀ i, i ∉ I → ‖(w_min : H₂) - y i‖ / (L * ‖z - x i‖) < r := by
      intro i hi
      have hle : ‖(w_min : H₂) - y i‖ / (L * ‖z - x i‖) ≤ r :=
        Finset.le_sup' (fun j => ‖(w_min : H₂) - y j‖ / (L * ‖z - x j‖)) (Finset.mem_univ i)
      exact lt_of_le_of_ne hle (fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩))
    let ε_i : ι → ℝ := fun i =>
      if hi : i ∈ I then
        if hdn : ‖d‖ = 0 then 1 else ‖d‖ ^ 2 / (‖d‖ ^ 2 + 1)
      else
        (r - ‖(w_min : H₂) - y i‖ / (L * ‖z - x i‖)) * (L * ‖z - x i‖) / (2 * (‖d‖ + 1))
    have hε_pos : ∀ i, 0 < ε_i i := by
      intro i
      dsimp only [ε_i]
      split_ifs with hi hdn
      · exact one_pos
      · have : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hdn)
        positivity
      · have h1 : 0 < r - ‖(w_min : H₂) - y i‖ / (L * ‖z - x i‖) := sub_pos.mpr (hlt_nonI i hi)
        have h2 : 0 < L * ‖z - x i‖ := hd_pos i
        positivity
    let t : ℝ := min (1 / 2) (Finset.univ.inf' Finset.univ_nonempty ε_i)
    have ht_pos : 0 < t := lt_min (by norm_num) ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hε_pos i)
    have ht_le : ∀ i, t ≤ ε_i i := fun i =>
      le_trans (min_le_right _ _) (Finset.inf'_le ε_i (Finset.mem_univ i))
    have ht_half : t ≤ 1 / 2 := min_le_left _ _
    let w' : W := w_min + t • (⟨v, hvW⟩ - w_min)
    have hw'_lt : g w' < r := by
      rw [Finset.sup'_lt_iff]
      intro i _
      have hw'_val : (w' : H₂) - y i = t • d - (y i - (w_min : H₂)) := by
        simp only [w', d, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub]
        module
      by_cases hi : i ∈ I
      · have hsq_eq : ‖(w' : H₂) - y i‖ ^ 2 =
            ‖y i - (w_min : H₂)‖ ^ 2 - 2 * t * @inner ℝ H₂ _ (y i - (w_min : H₂)) d +
            t ^ 2 * ‖d‖ ^ 2 := by
          rw [hw'_val, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            inner_smul_left, real_inner_comm]
          simp only [starRingEnd_apply, star_trivial]
          ring
        have hle_ε := ht_le i
        dsimp only [ε_i] at hle_ε
        split_ifs at hle_ε with hdn
        · exact absurd hdn (ne_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)))
        · have hlt_sq : ‖(w' : H₂) - y i‖ ^ 2 < ‖(w_min : H₂) - y i‖ ^ 2 := by
            rw [norm_sub_rev (w_min : H₂) (y i), hsq_eq]
            have h1 : t * ‖d‖ ^ 2 < 2 * @inner ℝ H₂ _ (y i - (w_min : H₂)) d := by
              have h2 := hproj i hi
              nlinarith
            nlinarith [ht_pos]
          have hlt_norm : ‖(w' : H₂) - y i‖ < ‖(w_min : H₂) - y i‖ := by
            nlinarith [norm_nonneg ((w' : H₂) - y i), norm_nonneg ((w_min : H₂) - y i)]
          have heq_r : ‖(w_min : H₂) - y i‖ / (L * ‖z - x i‖) = r := (Finset.mem_filter.mp hi).2
          rw [← heq_r]
          exact div_lt_div_of_pos_right hlt_norm (hd_pos i)
      · have htri : ‖(w' : H₂) - y i‖ ≤ ‖(w_min : H₂) - y i‖ + t * ‖d‖ := by
          have hvec : (w' : H₂) - y i = ((w_min : H₂) - y i) + t • d := by
            simp only [w', d, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub]
            module
          rw [hvec]
          calc ‖((w_min : H₂) - y i) + t • d‖ ≤ ‖(w_min : H₂) - y i‖ + ‖t • d‖ := norm_add_le _ _
            _ = ‖(w_min : H₂) - y i‖ + t * ‖d‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have hle_ε := ht_le i
        dsimp only [ε_i] at hle_ε
        split_ifs at hle_ε
        have htd : t * ‖d‖ < (r - ‖(w_min : H₂) - y i‖ / (L * ‖z - x i‖)) * (L * ‖z - x i‖) := by
          have h1 : t * (2 * (‖d‖ + 1)) ≤ (r - ‖(w_min : H₂) - y i‖ / (L * ‖z - x i‖)) * (L * ‖z - x i‖) :=
            (le_div_iff₀ (by positivity)).mp hle_ε
          nlinarith [norm_nonneg d]
        rw [div_lt_iff₀ (hd_pos i)]
        linarith [(div_mul_cancel₀ ‖(w_min : H₂) - y i‖ (ne_of_gt (hd_pos i)))]
    exact absurd (hw_glob w') (not_le_of_gt hw'_lt)
  -- Now `(w_min : H₂) ∈ convexHull ℝ (y '' I)`, so write `w_min = ∑ i ∈ I, c i • y i`
  dsimp only [K] at hw_in_K
  rw [convexHull_eq] at hw_in_K
  obtain ⟨ι', s, c, y', hc0, hc1, hy'_mem, hsum⟩ := hw_in_K
  -- Actually easier: use `Finset.mem_convexHull` or `s` directly!
  -- For any `a, b ∈ s`: `y' a ∈ y '' I`, `y' b ∈ y '' I`
  classical
  let idx : ι' → ι := fun k => if hk : k ∈ s then Classical.choose (hy'_mem k hk) else i₀
  have hidx_mem : ∀ k ∈ s, idx k ∈ I := fun k hk => by
    dsimp only [idx]; split_ifs
    exact (Classical.choose_spec (hy'_mem k hk)).1
  have hidx_eq : ∀ k ∈ s, y (idx k) = y' k := fun k hk => by
    dsimp only [idx]; split_ifs
    exact (Classical.choose_spec (hy'_mem k hk)).2
  let a_vec : ι' → H₁ := fun k => x (idx k) - z
  let b_vec : ι' → H₂ := fun k => y' k - (w_min : H₂)
  have hb_sum : ∑ k ∈ s, c k • b_vec k = 0 := by
    simp only [b_vec, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc1, one_smul]
    rw [s.centerMass_eq_of_sum_1 _ hc1] at hsum
    rw [hsum, sub_self]
  have hb_norm : ∀ k ∈ s, ‖b_vec k‖ = r * (L * ‖a_vec k‖) := by
    intro k hk
    have hkI : idx k ∈ I := hidx_mem k hk
    have heq_r : ‖(w_min : H₂) - y (idx k)‖ / (L * ‖z - x (idx k)‖) = r := (Finset.mem_filter.mp hkI).2
    rw [div_eq_iff (ne_of_gt (hd_pos (idx k)))] at heq_r
    rw [hidx_eq k hk, norm_sub_rev (w_min : H₂) (y' k)] at heq_r
    simpa [a_vec, b_vec, norm_sub_rev] using heq_r
  have ha_pos : ∀ k ∈ s, 0 < ‖a_vec k‖ := by
    intro k _
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (hz (idx k))))
  have hcross : ∀ k l, k ∈ s → l ∈ s →
      (r ^ 2 - 1) * L ^ 2 * (‖a_vec k‖ ^ 2 + ‖a_vec l‖ ^ 2) +
        2 * L ^ 2 * @inner ℝ H₁ _ (a_vec k) (a_vec l) ≤
      2 * @inner ℝ H₂ _ (b_vec k) (b_vec l) := by
    intro k l hk hl
    have hlip_kl : ‖b_vec k - b_vec l‖ ^ 2 ≤ L ^ 2 * ‖a_vec k - a_vec l‖ ^ 2 := by
      have hb_diff : b_vec k - b_vec l = y (idx k) - y (idx l) := by
        simp only [b_vec, hidx_eq k hk, hidx_eq l hl]; abel
      have ha_diff : a_vec k - a_vec l = x (idx k) - x (idx l) := by simp only [a_vec]; abel
      rw [hb_diff, ha_diff, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hlip (idx k) (idx l)) 2
    rw [norm_sub_sq_real (b_vec k) (b_vec l), norm_sub_sq_real (a_vec k) (a_vec l),
      hb_norm k hk, hb_norm l hl] at hlip_kl
    nlinarith
  have hsum_ineq :
      ∑ k ∈ s, ∑ l ∈ s, c k * c l *
        ((r ^ 2 - 1) * L ^ 2 * (‖a_vec k‖ ^ 2 + ‖a_vec l‖ ^ 2) +
          2 * L ^ 2 * @inner ℝ H₁ _ (a_vec k) (a_vec l)) ≤
      ∑ k ∈ s, ∑ l ∈ s, c k * c l * (2 * @inner ℝ H₂ _ (b_vec k) (b_vec l)) := by
    refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => ?_
    exact mul_le_mul_of_nonneg_left (hcross k l hk hl) (mul_nonneg (hc0 k hk) (hc0 l hl))
  have hrhs : ∑ k ∈ s, ∑ l ∈ s, c k * c l * (2 * @inner ℝ H₂ _ (b_vec k) (b_vec l)) = 0 := by
    have h0 : ‖∑ k ∈ s, c k • b_vec k‖ ^ 2 = 0 := by rw [hb_sum, norm_zero, sq, mul_zero]
    rw [← real_inner_self_eq_norm_sq] at h0
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, Finset.mul_sum] at h0
    have hmul2 : ∑ k ∈ s, ∑ l ∈ s, c k * c l * (2 * @inner ℝ H₂ _ (b_vec k) (b_vec l)) =
        2 * ∑ k ∈ s, ∑ l ∈ s, c k * (c l * @inner ℝ H₂ _ (b_vec l) (b_vec k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_comm (b_vec k) (b_vec l)]
      ring
    rw [hmul2, h0, mul_zero]
  have hlhs_inner : 0 ≤ ∑ k ∈ s, ∑ l ∈ s, c k * c l * (2 * L ^ 2 * @inner ℝ H₁ _ (a_vec k) (a_vec l)) := by
    have h0 : 0 ≤ ‖∑ k ∈ s, c k • a_vec k‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq] at h0
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, Finset.mul_sum] at h0
    have hmul2 : ∑ k ∈ s, ∑ l ∈ s, c k * c l * (2 * L ^ 2 * @inner ℝ H₁ _ (a_vec k) (a_vec l)) =
        2 * L ^ 2 * ∑ k ∈ s, ∑ l ∈ s, c k * (c l * @inner ℝ H₁ _ (a_vec l) (a_vec k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_comm (a_vec k) (a_vec l)]
      ring
    rw [hmul2]
    exact mul_nonneg (by positivity) h0
  have hlhs_pos : 0 < ∑ k ∈ s, ∑ l ∈ s, c k * c l *
      ((r ^ 2 - 1) * L ^ 2 * (‖a_vec k‖ ^ 2 + ‖a_vec l‖ ^ 2)) := by
    have hsplit : ∑ k ∈ s, ∑ l ∈ s, c k * c l *
        ((r ^ 2 - 1) * L ^ 2 * (‖a_vec k‖ ^ 2 + ‖a_vec l‖ ^ 2)) =
        2 * (r ^ 2 - 1) * L ^ 2 * ∑ k ∈ s, c k * ‖a_vec k‖ ^ 2 := by
      have h1 : ∀ k ∈ s, ∑ l ∈ s, c k * c l *
          ((r ^ 2 - 1) * L ^ 2 * (‖a_vec k‖ ^ 2 + ‖a_vec l‖ ^ 2)) =
          (r ^ 2 - 1) * L ^ 2 * (c k * ‖a_vec k‖ ^ 2 * (∑ l ∈ s, c l) +
            c k * ∑ l ∈ s, c l * ‖a_vec l‖ ^ 2) := by
        intro k _
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun l _ => by ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hc1]
      simp only [mul_one, Finset.sum_add_distrib, ← Finset.sum_mul, hc1, one_mul]
      ring
    rw [hsplit]
    have hsum_pos : 0 < ∑ k ∈ s, c k * ‖a_vec k‖ ^ 2 := by
      have hex : ∃ k ∈ s, 0 < c k := by
        by_contra hnone
        push Not at hnone
        have h0 : ∑ k ∈ s, c k ≤ 0 := Finset.sum_nonpos hnone
        linarith
      obtain ⟨k₀, hk₀, hck₀⟩ := hex
      calc 0 < c k₀ * ‖a_vec k₀‖ ^ 2 := mul_pos hck₀ (sq_pos_of_pos (ha_pos k₀ hk₀))
        _ ≤ ∑ k ∈ s, c k * ‖a_vec k‖ ^ 2 :=
            Finset.single_le_sum (fun k hk => mul_nonneg (hc0 k hk) (sq_nonneg ‖a_vec k‖)) hk₀
    have hr2 : 0 < r ^ 2 - 1 := by nlinarith
    positivity
  have hsplit_all : ∑ k ∈ s, ∑ l ∈ s, c k * c l *
      ((r ^ 2 - 1) * L ^ 2 * (‖a_vec k‖ ^ 2 + ‖a_vec l‖ ^ 2) +
        2 * L ^ 2 * @inner ℝ H₁ _ (a_vec k) (a_vec l)) =
      (∑ k ∈ s, ∑ l ∈ s, c k * c l *
        ((r ^ 2 - 1) * L ^ 2 * (‖a_vec k‖ ^ 2 + ‖a_vec l‖ ^ 2))) +
      (∑ k ∈ s, ∑ l ∈ s, c k * c l * (2 * L ^ 2 * @inner ℝ H₁ _ (a_vec k) (a_vec l))) := by
    simp only [mul_add, Finset.sum_add_distrib]
  linarith

/-- One-point extension for `L`-Lipschitz maps into a real Hilbert space. -/
private lemma kirszbraun_one_point {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (S : Set H₁) (f : S → H₂) (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ x y : S, ‖f x - f y‖ ≤ L * ‖(x : H₁) - y‖) (z : H₁) :
    ∃ w : H₂, ∀ x : S, ‖w - f x‖ ≤ L * ‖z - x‖ := by
  by_cases hS : S.Nonempty
  · by_cases hL0 : L = 0
    · obtain ⟨x₀, hx₀⟩ := hS
      refine ⟨f ⟨x₀, hx₀⟩, fun x => ?_⟩
      have h0 := hlip ⟨x₀, hx₀⟩ x
      rw [hL0, zero_mul] at h0 ⊢
      exact le_antisymm h0 (norm_nonneg _) ▸ le_rfl
    have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    obtain ⟨x₀, hx₀⟩ := hS
    let e := InnerProductSpace.toDual ℝ H₂
    let B : S → Set (WeakDual ℝ H₂) := fun x =>
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (e (f x)) (L * ‖z - x‖)
    have hB_closed : ∀ x : S, IsClosed (B x) := fun x => WeakDual.isClosed_closedBall _ _
    have hB_compact : IsCompact (B ⟨x₀, hx₀⟩) := WeakDual.isCompact_closedBall _ _
    have hnonempty : (⋂ x : S, B x).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcover : B ⟨x₀, hx₀⟩ ⊆ ⋃ x : S, (B x)ᶜ := by
        intro φ _
        by_contra hnot
        have hmem : φ ∈ ⋂ x : S, B x := by
          rw [Set.mem_iInter]
          intro x
          by_contra hx
          exact hnot (Set.mem_iUnion.mpr ⟨x, hx⟩)
        rw [hempty] at hmem
        exact hmem
      obtain ⟨ι, hι⟩ := hB_compact.elim_finite_subcover (fun x : S => (B x)ᶜ)
        (fun x => (hB_closed x).isOpen_compl) hcover
      classical
      let A : Finset S := insert ⟨x₀, hx₀⟩ ι
      have : Nonempty A := ⟨⟨⟨x₀, hx₀⟩, Finset.mem_insert_self _ _⟩⟩
      obtain ⟨w, hw⟩ := kirszbraun_finite (fun x : A => (x.1 : H₁)) (fun x : A => f x.1) L hL_pos
        (fun a b => hlip a.1 b.1) z
      let φ : WeakDual ℝ H₂ := (WeakDual.toStrongDual).symm (e w)
      have hφ_mem : ∀ x : A, φ ∈ B x.1 := by
        intro x
        simp only [B, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
        have heq : ‖WeakDual.toStrongDual φ - e (f x.1)‖ = ‖w - f x.1‖ := by
          simp only [φ, LinearEquiv.apply_symm_apply, ← map_sub, e.norm_map]
        rw [heq]
        exact hw x
      have hφ₀ : φ ∈ B ⟨x₀, hx₀⟩ := hφ_mem ⟨⟨x₀, hx₀⟩, Finset.mem_insert_self _ _⟩
      have hcov := hι hφ₀
      simp only [Set.mem_iUnion, Set.mem_compl_iff, exists_prop] at hcov
      obtain ⟨x, hxι, hnot⟩ := hcov
      exact hnot (hφ_mem ⟨x, Finset.mem_insert_of_mem hxι⟩)
    obtain ⟨φ, hφ⟩ := hnonempty
    rw [Set.mem_iInter] at hφ
    refine ⟨e.symm (WeakDual.toStrongDual φ), fun x => ?_⟩
    have hmem := hφ x
    simp only [B, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hmem
    have heq : ‖e.symm (WeakDual.toStrongDual φ) - f x‖ =
        ‖WeakDual.toStrongDual φ - e (f x)‖ := by
      calc ‖e.symm (WeakDual.toStrongDual φ) - f x‖
          = ‖e.symm (WeakDual.toStrongDual φ - e (f x))‖ := by
            rw [map_sub, e.symm_apply_apply]
        _ = ‖WeakDual.toStrongDual φ - e (f x)‖ := e.symm.norm_map _
    rw [heq]
    exact hmem
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    refine ⟨0, fun x => ?_⟩
    exfalso
    rw [← Set.mem_empty_iff_false (x.1), ← hS]
    exact x.2

private structure PartialExt {H₁ H₂ : Type*} [PseudoMetricSpace H₁] [PseudoMetricSpace H₂]
    (S : Set H₁) (f : S → H₂) (L : NNReal) where
  dom : Set H₁
  sub : S ⊆ dom
  fn : dom → H₂
  ext : ∀ x : S, fn ⟨x.1, sub x.2⟩ = f x
  lip : LipschitzWith L fn

private def partialExtLE {H₁ H₂ : Type*} [PseudoMetricSpace H₁] [PseudoMetricSpace H₂]
    {S : Set H₁} {f : S → H₂} {L : NNReal} :
    PartialExt S f L → PartialExt S f L → Prop :=
  fun p q => ∃ h : p.dom ⊆ q.dom, ∀ x : p.dom, q.fn ⟨x.1, h x.2⟩ = p.fn x

/-- **Kirszbraun's theorem**: any `L`-Lipschitz map `f : S → H₂` on a subset `S ⊆ H₁` of a
real inner product space `H₁` into a real Hilbert space `H₂` extends to an `L`-Lipschitz map
`F : H₁ → H₂` on all of `H₁`. -/
public theorem kirszbraun {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (S : Set H₁) (f : S → H₂) (L : NNReal) (hf : LipschitzWith L f) :
    ∃ F : H₁ → H₂, (∀ x : S, F x = f x) ∧ LipschitzWith L F := by
  let : Preorder (PartialExt S f L) :=
    { le := partialExtLE
      le_refl := fun p => ⟨Set.Subset.rfl, fun _ => rfl⟩
      le_trans := by
        rintro p q r ⟨hpq, hfpq⟩ ⟨hqr, hfqr⟩
        refine ⟨hpq.trans hqr, fun x => ?_⟩
        rw [hfqr ⟨x.1, hpq x.2⟩, hfpq x] }
  let p₀ : PartialExt S f L := ⟨S, Set.Subset.rfl, f, fun _ => rfl, hf⟩
  have hchain : ∀ c : Set (PartialExt S f L), IsChain (· ≤ ·) c →
      ∃ ub : PartialExt S f L, ∀ p ∈ c, p ≤ ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · let dom_ub : Set H₁ := ⋃ p ∈ c, p.dom
      have hsub_ub : S ⊆ dom_ub := by
        obtain ⟨p, hp⟩ := hne
        exact p.sub.trans (Set.subset_biUnion_of_mem hp)
      have hex_fn : ∀ x : dom_ub, ∃ p ∈ c, ∃ hx : x.1 ∈ p.dom, True := by
        rintro ⟨x, hx⟩
        rw [Set.mem_iUnion₂] at hx
        obtain ⟨p, hp, hxp⟩ := hx
        exact ⟨p, hp, hxp, trivial⟩
      let fn_ub : dom_ub → H₂ := fun x =>
        (Classical.choose (hex_fn x)).fn ⟨x.1, Classical.choose (Classical.choose_spec (hex_fn x)).2⟩
      have hfn_agree : ∀ (p : PartialExt S f L) (hp : p ∈ c) (x : p.dom),
          fn_ub ⟨x.1, Set.subset_biUnion_of_mem hp x.2⟩ = p.fn x := by
        intro p hp x
        dsimp only [fn_ub]
        have hq_spec := Classical.choose_spec (hex_fn ⟨x.1, Set.subset_biUnion_of_mem hp x.2⟩)
        rcases hc.total hp hq_spec.1 with ⟨hpq, hfpq⟩ | ⟨hqp, hfqp⟩
        · exact hfpq x
        · exact (hfqp ⟨x.1, Classical.choose hq_spec.2⟩).symm
      have hext_ub : ∀ x : S, fn_ub ⟨x.1, hsub_ub x.2⟩ = f x := by
        intro x
        obtain ⟨p, hp⟩ := hne
        rw [hfn_agree p hp ⟨x.1, p.sub x.2⟩, p.ext x]
      have hlip_ub : LipschitzWith L fn_ub := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        obtain ⟨p, hp, hxp, _⟩ := hex_fn x
        obtain ⟨q, hq, hyq, _⟩ := hex_fn y
        rcases hc.total hp hq with ⟨hpq, _⟩ | ⟨hqp, _⟩
        · rw [hfn_agree q hq ⟨x.1, hpq hxp⟩, hfn_agree q hq ⟨y.1, hyq⟩]
          exact q.lip.dist_le_mul ⟨x.1, hpq hxp⟩ ⟨y.1, hyq⟩
        · rw [hfn_agree p hp ⟨x.1, hxp⟩, hfn_agree p hp ⟨y.1, hqp hyq⟩]
          exact p.lip.dist_le_mul ⟨x.1, hxp⟩ ⟨y.1, hqp hyq⟩
      refine ⟨⟨dom_ub, hsub_ub, fn_ub, hext_ub, hlip_ub⟩, fun p hp => ?_⟩
      exact ⟨Set.subset_biUnion_of_mem hp, fun x => hfn_agree p hp x⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨p₀, fun _ h => h.elim⟩
  obtain ⟨m, hm⟩ := zorn_le₀ (Set.univ : Set (PartialExt S f L))
    (fun c _ hc => let ⟨ub, hub⟩ := hchain c hc; ⟨ub, Set.mem_univ _, hub⟩)
  have hm_max : ∀ p : PartialExt S f L, m ≤ p → p ≤ m := fun p hp => hm.le_of_ge (Set.mem_univ p) hp
  have hdom_univ : m.dom = Set.univ := by
    by_contra hne
    have hnot : ∃ z : H₁, z ∉ m.dom := by
      by_contra hall
      push Not at hall
      exact hne (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨z, hz⟩ := hnot
    have hlip_m : ∀ x y : m.dom, ‖m.fn x - m.fn y‖ ≤ (L : ℝ) * ‖(x : H₁) - y‖ := by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using m.lip.dist_le_mul x y
    obtain ⟨w, hw⟩ := kirszbraun_one_point m.dom m.fn L L.coe_nonneg hlip_m z
    let dom' : Set H₁ := insert z m.dom
    classical
    let fn' : dom' → H₂ := fun x =>
      if hx : x.1 ∈ m.dom then m.fn ⟨x.1, hx⟩ else w
    have hlip' : LipschitzWith L fn' := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [dist_eq_norm, fn', Subtype.dist_eq]
      split_ifs with hx hy hy
      · exact hlip_m ⟨x.1, hx⟩ ⟨y.1, hy⟩
      · have hyz : y.1 = z := (Set.mem_insert_iff.mp y.2).resolve_right hy
        rw [hyz, norm_sub_rev (m.fn ⟨x.1, hx⟩) w, norm_sub_rev (x.1) z]
        exact hw ⟨x.1, hx⟩
      · have hxz : x.1 = z := (Set.mem_insert_iff.mp x.2).resolve_right hx
        rw [hxz]
        exact hw ⟨y.1, hy⟩
      · simp; positivity
    let m' : PartialExt S f L :=
      ⟨dom', m.sub.trans (Set.subset_insert z m.dom), fn',
        fun x => by simp [fn', dite_eq_left, m.sub x.2, m.ext x], hlip'⟩
    have hm_le : m ≤ m' := ⟨Set.subset_insert z m.dom, fun x => by
      simp [m', fn', dite_eq_left, x.2]⟩
    obtain ⟨hsub', _⟩ := hm_max m' hm_le
    exact hz (hsub' (Set.mem_insert z m.dom))
  refine ⟨fun x => m.fn ⟨x, hdom_univ ▸ Set.mem_univ x⟩, ?_, ?_⟩
  · intro x
    exact m.ext x
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    exact m.lip.dist_le_mul ⟨x, hdom_univ ▸ Set.mem_univ x⟩ ⟨y, hdom_univ ▸ Set.mem_univ y⟩

end Kirszbraun
