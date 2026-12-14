/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Lindelöf's theorem (complex analysis)

This file formalizes Lindelöf's theorem for bounded holomorphic functions on the open unit disk
`Metric.ball 0 1`.

## Main results

* `LindelofComplex.lindelof_strip_to_interior`: If `F` is holomorphic and bounded on a horizontal
  strip `{ζ : ℂ | |ζ.im| < β}` (`0 < β`) and `F x → L` as `x → +∞` along `ℝ`, then `F ζ → L`
  uniformly on every narrower strip `|ζ.im| ≤ α` (`α < β`) as `ζ.re → +∞`.
* `LindelofComplex.lindelof_radial_to_stolz`: If `f` is holomorphic and bounded on `Metric.ball 0 1`
  and `f r → L` radially as `r → 1⁻`, then `f z → L` in every Stolz cone `Complex.stolzCone s`.
* `LindelofComplex.lindelof_ray_to_stolz`: If `f` is holomorphic and bounded on `Metric.ball 0 1`
  and `f (1 - r * exp (I * θ₀)) → L` along any non-tangential ray (`|θ₀| < π / 2`), then
  `f z → L` in every Stolz cone `Complex.stolzCone s`.
-/

public section

namespace LindelofComplex

open Filter Topology Complex

/-- Cayley-exponential map sending the strip `{ζ : ℂ | |ζ.im| < π / 2}` into `Metric.ball 0 1`. -/
noncomputable def stripToDisk (ζ : ℂ) : ℂ :=
  (Complex.exp ζ - 1) / (Complex.exp ζ + 1)

private lemma exp_re_pos_of_abs_im_lt {ζ : ℂ} (hζ : |ζ.im| < Real.pi / 2) :
    0 < (Complex.exp ζ).re := by
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hζ))

lemma stripToDisk_mem_ball {ζ : ℂ} (hζ : |ζ.im| < Real.pi / 2) :
    stripToDisk ζ ∈ Metric.ball 0 1 := by
  rw [Metric.mem_ball, dist_zero_right, stripToDisk]
  have hre : 0 < (Complex.exp ζ).re := exp_re_pos_of_abs_im_lt hζ
  have hne : Complex.exp ζ + 1 ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, sub_zero, add_zero]
  nlinarith

lemma differentiableOn_stripToDisk :
    DifferentiableOn ℂ stripToDisk {ζ : ℂ | |ζ.im| < Real.pi / 2} := by
  intro ζ hζ
  refine DifferentiableAt.differentiableWithinAt ?_
  have hre : 0 < (Complex.exp ζ).re := exp_re_pos_of_abs_im_lt hζ
  have hne : Complex.exp ζ + 1 ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  exact ((Complex.differentiable_exp ζ).sub (differentiable_const 1 _)).div
    ((Complex.differentiable_exp ζ).add (differentiable_const 1 _)) hne

/-- Upper half-strip bound: if `F` is holomorphic and bounded by `B` on `{ζ : ℂ | |ζ.im| < β}`,
and `‖F x‖ ≤ ε` for all `x ≥ x₀`, then for `α < β' < β` and `x₀ + R ≤ ζ.re`, `0 ≤ ζ.im ≤ α`,
we bound `‖F ζ‖` in terms of `ε`, `B`, `α`, `β'`. -/
private lemma upper_strip_bound {F : ℂ → ℂ} {γ β α β' B ε x₀ : ℝ}
    (hγ : 0 < γ) (hα : 0 ≤ α) (hαβ' : α < β') (hβ'β : β' < β) (hB : 0 < B) (hε : 0 < ε)
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | -γ < ζ.im ∧ ζ.im < β})
    (hF_bd : ∀ ζ : ℂ, -γ < ζ.im → ζ.im < β → ‖F ζ‖ ≤ B)
    (hF_real : ∀ x : ℝ, x₀ ≤ x → ‖F x‖ ≤ ε) :
    let c : ℝ := max 0 (Real.log (B / ε) / β') + 1
    let R : ℝ := B * β' / ε
    ∀ ζ : ℂ, x₀ + R ≤ ζ.re → 0 ≤ ζ.im → ζ.im ≤ α →
      ‖F ζ‖ ≤ 2 * Real.exp (c * α) * ε := by
  intro c R ζ hζ_re hζ_im0 hζ_imα
  have hβ'_pos : 0 < β' := lt_of_le_of_lt hα hαβ'
  have hR_pos : 0 < R := by positivity
  have hc_pos : 0 < c := by positivity
  have hc_exp : B * Real.exp (-c * β') ≤ ε := by
    have h1 : Real.log (B / ε) / β' ≤ c := by
      dsimp only [c]
      linarith [le_max_right (0 : ℝ) (Real.log (B / ε) / β')]
    have h2 : Real.log (B / ε) ≤ c * β' := (div_le_iff₀ hβ'_pos).mp h1
    have h3 : -c * β' ≤ -Real.log (B / ε) := by linarith
    calc B * Real.exp (-c * β')
        ≤ B * Real.exp (-Real.log (B / ε)) := by gcongr
      _ = B * (ε / B) := by rw [Real.exp_neg, Real.exp_log (div_pos hB hε), inv_div]
      _ = ε := by field_simp
  let G : ℂ → ℂ := fun w =>
    F w * Complex.exp (Complex.I * (c : ℂ) * w) *
      ((w - (x₀ : ℂ)) / (w - (x₀ : ℂ) + (R : ℂ)))
  have hG_bound_eta : ∀ η : ℝ, 0 < η → ‖G ζ‖ * Real.exp (-η * (ζ.re - x₀)) ≤ ε := by
    intro η hη
    let X : ℝ := max (ζ.re + 1) (x₀ + max 0 (Real.log (B / ε) / η) + 1)
    have hX_gt_ζ : ζ.re < X := by linarith [le_max_left (ζ.re + 1) (x₀ + max 0 (Real.log (B / ε) / η) + 1)]
    have hX_gt_x₀ : x₀ < X := by
      have h1 := le_max_right (ζ.re + 1) (x₀ + max 0 (Real.log (B / ε) / η) + 1)
      have h2 := le_max_left (0 : ℝ) (Real.log (B / ε) / η)
      linarith
    have hX_exp : B * Real.exp (-η * (X - x₀)) ≤ ε := by
      have h1 : Real.log (B / ε) / η ≤ X - x₀ := by
        have := le_max_right (ζ.re + 1) (x₀ + max 0 (Real.log (B / ε) / η) + 1)
        have := le_max_right (0 : ℝ) (Real.log (B / ε) / η)
        linarith
      have h2 : Real.log (B / ε) ≤ η * (X - x₀) := by
        linarith [(div_le_iff₀ hη).mp h1]
      calc B * Real.exp (-η * (X - x₀))
          ≤ B * Real.exp (-Real.log (B / ε)) := by gcongr; linarith
        _ = B * (ε / B) := by rw [Real.exp_neg, Real.exp_log (div_pos hB hε), inv_div]
        _ = ε := by field_simp
    let U : Set ℂ := {w : ℂ | x₀ < w.re ∧ w.re < X ∧ 0 < w.im ∧ w.im < β'}
    have hU_bdd : Bornology.IsBounded U := by
      refine (Metric.isBounded_ball (x := (0 : ℂ))
        (r := max |x₀| |X| + β' + 1)).subset fun w hw => ?_
      rw [Metric.mem_ball, dist_zero_right]
      have hre_bd : |w.re| ≤ max |x₀| |X| := abs_le.mpr
        ⟨by linarith [neg_abs_le x₀, le_max_left |x₀| |X|, hw.1],
         by linarith [le_abs_self X, le_max_right |x₀| |X|, hw.2.1]⟩
      have him_bd : |w.im| ≤ β' := abs_le.mpr ⟨by linarith [hw.2.2.1], hw.2.2.2.le⟩
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ < max |x₀| |X| + β' + 1 := by linarith
    have hU_cl : closure U ⊆ {w : ℂ | x₀ ≤ w.re ∧ w.re ≤ X ∧ 0 ≤ w.im ∧ w.im ≤ β'} := by
      refine closure_minimal (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩) ?_
      refine (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_im).inter
            (isClosed_le Complex.continuous_im continuous_const)))
    let Gη : ℂ → ℂ := fun w => G w * Complex.exp (-(η : ℂ) * (w - (x₀ : ℂ)))
    have hGη_diff : DiffContOnCl ℂ Gη U := by
      have hcl_sub : closure U ⊆ {w : ℂ | -γ < w.im ∧ w.im < β} := fun w hw => by
        have hw' := hU_cl hw
        exact ⟨by linarith [hw'.2.2.1], hw'.2.2.2.trans_lt hβ'β⟩
      have hdiff_cl : DifferentiableOn ℂ Gη (closure U) := by
        intro w hw
        refine DifferentiableAt.differentiableWithinAt ?_
        have hFw : DifferentiableAt ℂ F w :=
          (hF_diff w (hcl_sub hw)).differentiableAt
            (((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds (hcl_sub hw))
        have hden : w - (x₀ : ℂ) + (R : ℂ) ≠ 0 := by
          intro h
          have hre := congr_arg Complex.re h
          simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
          linarith [(hU_cl hw).1]
        have hrat : DifferentiableAt ℂ (fun u => (u - (x₀ : ℂ)) / (u - (x₀ : ℂ) + (R : ℂ))) w :=
          ((differentiable_id w).sub (differentiable_const _ w)).div
            (((differentiable_id w).sub (differentiable_const _ w)).add (differentiable_const _ w))
            hden
        have hexp1 : DifferentiableAt ℂ (fun u => Complex.exp (Complex.I * (c : ℂ) * u)) w :=
          ((differentiable_const _ w).mul (differentiable_id w)).cexp
        have hexp2 : DifferentiableAt ℂ (fun u => Complex.exp (-(η : ℂ) * (u - (x₀ : ℂ)))) w :=
          ((differentiable_const _ w).mul ((differentiable_id w).sub (differentiable_const _ w))).cexp
        exact ((hFw.mul hexp1).mul hrat).mul hexp2
      exact ⟨(hdiff_cl.mono subset_closure), hdiff_cl.continuousOn⟩
    have h_bd_frontier : ∀ w ∈ frontier U, ‖Gη w‖ ≤ ε := by
      intro w hw
      have hw_cl : w ∈ closure U := frontier_subset_closure hw
      have hw_le := hU_cl hw_cl
      have hw_not_open : w ∉ U := by
        intro hmem
        have hU_open : IsOpen U :=
          (isOpen_lt continuous_const Complex.continuous_re).inter
            ((isOpen_lt Complex.continuous_re continuous_const).inter
              ((isOpen_lt continuous_const Complex.continuous_im).inter
                (isOpen_lt Complex.continuous_im continuous_const)))
        rw [hU_open.frontier_eq] at hw
        exact hw.2 hmem
      have h_norm_F : ‖F w‖ ≤ B :=
        hF_bd w (by linarith [hw_le.2.2.1]) (hw_le.2.2.2.trans_lt hβ'β)
      have h_norm_exp1 : ‖Complex.exp (Complex.I * (c : ℂ) * w)‖ = Real.exp (-c * w.im) := by
        rw [Complex.norm_exp]
        congr 1
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, one_mul, zero_sub]
        ring
      have h_norm_exp1_le1 : ‖Complex.exp (Complex.I * (c : ℂ) * w)‖ ≤ 1 := by
        rw [h_norm_exp1]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hw_le.2.2.1])
      have h_norm_rat_le1 : ‖(w - (x₀ : ℂ)) / (w - (x₀ : ℂ) + (R : ℂ))‖ ≤ 1 := by
        have hden : w - (x₀ : ℂ) + (R : ℂ) ≠ 0 := by
          intro h
          have hre := congr_arg Complex.re h
          simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
          linarith [hw_le.1]
        rw [norm_div, div_le_one (norm_pos_iff.mpr hden)]
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, add_zero, sub_zero]
        nlinarith [hw_le.1]
      have h_norm_exp2 : ‖Complex.exp (-(η : ℂ) * (w - (x₀ : ℂ)))‖ =
          Real.exp (-η * (w.re - x₀)) := by
        rw [Complex.norm_exp]
        congr 1
        simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, Complex.sub_im, neg_zero, zero_mul, sub_zero]
      have h_norm_exp2_le1 : ‖Complex.exp (-(η : ℂ) * (w - (x₀ : ℂ)))‖ ≤ 1 := by
        rw [h_norm_exp2]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hw_le.1])
      have hGη_norm : ‖Gη w‖ = ‖F w‖ * ‖Complex.exp (Complex.I * (c : ℂ) * w)‖ *
          ‖(w - (x₀ : ℂ)) / (w - (x₀ : ℂ) + (R : ℂ))‖ *
          ‖Complex.exp (-(η : ℂ) * (w - (x₀ : ℂ)))‖ := by
        dsimp only [Gη, G]
        simp only [norm_mul]
      rw [hGη_norm]
      -- At least one of the 4 inequalities in `hw_le` is an equality
      have h_cases : w.re = x₀ ∨ w.re = X ∨ w.im = 0 ∨ w.im = β' := by
        by_contra hcon
        push Not at hcon
        exact hw_not_open ⟨lt_of_le_of_ne hw_le.1 (Ne.symm hcon.1),
          lt_of_le_of_ne hw_le.2.1 hcon.2.1,
          lt_of_le_of_ne hw_le.2.2.1 (Ne.symm hcon.2.2.1),
          lt_of_le_of_ne hw_le.2.2.2 hcon.2.2.2⟩
      rcases h_cases with hre_x₀ | hre_X | him_0 | him_β'
      · -- Case w.re = x₀
        have h_rat_x₀ : ‖(w - (x₀ : ℂ)) / (w - (x₀ : ℂ) + (R : ℂ))‖ ≤ β' / R := by
          have hden_pos : R ≤ ‖w - (x₀ : ℂ) + (R : ℂ)‖ := by
            calc R = |(w - (x₀ : ℂ) + (R : ℂ)).re| := by
                  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, hre_x₀,
                    sub_self, zero_add, abs_of_pos hR_pos]
              _ ≤ ‖w - (x₀ : ℂ) + (R : ℂ)‖ := Complex.abs_re_le_norm _
          have hnum_le : ‖w - (x₀ : ℂ)‖ ≤ β' := by
            have h1 : w - (x₀ : ℂ) = (w.im : ℂ) * Complex.I := by
              apply Complex.ext
              · simp [hre_x₀]
              · simp
            rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_of_nonneg hw_le.2.2.1]
            exact hw_le.2.2.2
          rw [norm_div]
          exact div_le_div₀ (by positivity) hnum_le hR_pos hden_pos
        have h_rat_eq : B * (β' / R) = ε := by
          dsimp only [R]; field_simp
        calc ‖F w‖ * ‖Complex.exp (Complex.I * (c : ℂ) * w)‖ *
              ‖(w - (x₀ : ℂ)) / (w - (x₀ : ℂ) + (R : ℂ))‖ *
              ‖Complex.exp (-(η : ℂ) * (w - (x₀ : ℂ)))‖
            ≤ B * 1 * (β' / R) * 1 := by
              gcongr
          _ = B * (β' / R) := by ring
          _ = ε := h_rat_eq
      · -- Case w.re = X
        calc ‖F w‖ * ‖Complex.exp (Complex.I * (c : ℂ) * w)‖ *
              ‖(w - (x₀ : ℂ)) / (w - (x₀ : ℂ) + (R : ℂ))‖ *
              ‖Complex.exp (-(η : ℂ) * (w - (x₀ : ℂ)))‖
            ≤ B * 1 * 1 * Real.exp (-η * (X - x₀)) := by
              gcongr
              rw [h_norm_exp2, hre_X]
          _ = B * Real.exp (-η * (X - x₀)) := by ring
          _ ≤ ε := hX_exp
      · -- Case w.im = 0
        have hw_real : w = (w.re : ℂ) := by
          apply Complex.ext <;> simp [him_0]
        have hFw_le : ‖F w‖ ≤ ε := by
          rw [hw_real]; exact hF_real w.re hw_le.1
        calc ‖F w‖ * ‖Complex.exp (Complex.I * (c : ℂ) * w)‖ *
              ‖(w - (x₀ : ℂ)) / (w - (x₀ : ℂ) + (R : ℂ))‖ *
              ‖Complex.exp (-(η : ℂ) * (w - (x₀ : ℂ)))‖
            ≤ ε * 1 * 1 * 1 := by gcongr
          _ = ε := by ring
      · -- Case w.im = β'
        calc ‖F w‖ * ‖Complex.exp (Complex.I * (c : ℂ) * w)‖ *
              ‖(w - (x₀ : ℂ)) / (w - (x₀ : ℂ) + (R : ℂ))‖ *
              ‖Complex.exp (-(η : ℂ) * (w - (x₀ : ℂ)))‖
            ≤ B * Real.exp (-c * β') * 1 * 1 := by
              gcongr
              rw [h_norm_exp1, him_β']
          _ = B * Real.exp (-c * β') := by ring
          _ ≤ ε := hc_exp
    have hζ_cl : ζ ∈ closure U := by
      have h_mem : ∀ n : ℕ, ∃ w ∈ U, dist w ζ < (n + 1 : ℝ)⁻¹ := by
        intro n
        have h_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
        let δ := min ((X - ζ.re) / 2) (min ((β' - ζ.im) / 2) ((n + 1 : ℝ)⁻¹ / 2))
        have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith [hζ_imα.trans_lt hαβ']) (by positivity))
        refine ⟨ζ + (δ : ℂ) * Complex.I, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
              Complex.ofReal_im, Complex.I_im, mul_zero]
            linarith
          · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
              Complex.ofReal_im, Complex.I_im, mul_zero]
            linarith
          · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
              Complex.ofReal_im, Complex.I_re, mul_one, zero_mul, add_zero]
            linarith
          · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
              Complex.ofReal_im, Complex.I_re, mul_one, zero_mul, add_zero]
            have h1 : δ ≤ (β' - ζ.im) / 2 := (min_le_right _ _).trans (min_le_left _ _)
            linarith [hζ_imα.trans_lt hαβ']
        · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg hδ.le]
          have h1 : δ ≤ (n + 1 : ℝ)⁻¹ / 2 := (min_le_right _ _).trans (min_le_right _ _)
          linarith
      rw [Metric.mem_closure_iff]
      intro r hr
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      obtain ⟨w, hwU, hw_dist⟩ := h_mem n
      refine ⟨w, hwU, ?_⟩
      rw [dist_comm]
      exact hw_dist.trans (by simpa using hn)
    have h_max := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hGη_diff h_bd_frontier hζ_cl
    dsimp only [Gη] at h_max
    rw [norm_mul, Complex.norm_exp] at h_max
    have h_re_eq : (-(η : ℂ) * (ζ - (x₀ : ℂ))).re = -η * (ζ.re - x₀) := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, Complex.sub_im, neg_zero, zero_mul, sub_zero]
    rwa [h_re_eq] at h_max
  -- Take η → 0⁺
  have hG_le : ‖G ζ‖ ≤ ε := by
    have ht : Tendsto (fun η : ℝ => ‖G ζ‖ * Real.exp (-η * (ζ.re - x₀))) (𝓝[>] 0) (𝓝 ‖G ζ‖) := by
      have hlim : Tendsto (fun η : ℝ => ‖G ζ‖ * Real.exp (-η * (ζ.re - x₀))) (𝓝 0)
          (𝓝 (‖G ζ‖ * Real.exp (-0 * (ζ.re - x₀)))) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_neg.mul continuous_const))).continuousAt.tendsto
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun η hη => hG_bound_eta η hη)
  -- Lower bound ‖G ζ‖ in terms of ‖F ζ‖
  have h_exp_lb : Real.exp (-c * α) ≤ ‖Complex.exp (Complex.I * (c : ℂ) * ζ)‖ := by
    rw [Complex.norm_exp]
    have hre : (Complex.I * (c : ℂ) * ζ).re = -c * ζ.im := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, one_mul, zero_sub]
      ring
    rw [hre]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h_rat_lb : (1 / 2 : ℝ) ≤ ‖(ζ - (x₀ : ℂ)) / (ζ - (x₀ : ℂ) + (R : ℂ))‖ := by
    have hden_ne : ζ - (x₀ : ℂ) + (R : ℂ) ≠ 0 := by
      intro h
      have hre := congr_arg Complex.re h
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    have h_diff_eq : (ζ - (x₀ : ℂ)) / (ζ - (x₀ : ℂ) + (R : ℂ)) =
        1 - (R : ℂ) / (ζ - (x₀ : ℂ) + (R : ℂ)) := by
      field_simp [hden_ne]; ring
    have h_small : ‖(R : ℂ) / (ζ - (x₀ : ℂ) + (R : ℂ))‖ ≤ 1 / 2 := by
      have hden_lb : 2 * R ≤ ‖ζ - (x₀ : ℂ) + (R : ℂ)‖ := by
        calc 2 * R ≤ (ζ - (x₀ : ℂ) + (R : ℂ)).re := by
              simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
              linarith
          _ ≤ ‖ζ - (x₀ : ℂ) + (R : ℂ)‖ := Complex.re_le_norm _
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (1 / 2 : ℝ) = 1 - 1 / 2 := by ring
      _ ≤ ‖(1 : ℂ)‖ - ‖(R : ℂ) / (ζ - (x₀ : ℂ) + (R : ℂ))‖ := by
          rw [norm_one]; linarith
      _ ≤ ‖1 - (R : ℂ) / (ζ - (x₀ : ℂ) + (R : ℂ))‖ := norm_sub_norm_le _ _
      _ = ‖(ζ - (x₀ : ℂ)) / (ζ - (x₀ : ℂ) + (R : ℂ))‖ := by rw [← h_diff_eq]
  have hG_lb : ‖F ζ‖ * Real.exp (-c * α) * (1 / 2) ≤ ‖G ζ‖ := by
    dsimp only [G]
    rw [norm_mul, norm_mul]
    gcongr
  have h_final : ‖F ζ‖ ≤ 2 * Real.exp (c * α) * ε := by
    have h1 : ‖F ζ‖ * (Real.exp (-c * α) * (1 / 2)) ≤ ε := by linarith
    have h2 : 0 < Real.exp (-c * α) * (1 / 2) := by positivity
    calc ‖F ζ‖ ≤ ε / (Real.exp (-c * α) * (1 / 2)) := (le_div_iff₀ h2).mpr h1
      _ = 2 * Real.exp (c * α) * ε := by
          rw [show -c * α = -(c * α) by ring, Real.exp_neg]; field_simp
  exact h_final

/-- Asymmetric upper half-strip Lindelöf bound. -/
private lemma lindelof_upper_strip_to_interior {F : ℂ → ℂ} {γ β α B : ℝ} {L : ℂ}
    (hγ : 0 < γ) (hα : 0 ≤ α) (hαβ : α < β)
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | -γ < ζ.im ∧ ζ.im < β})
    (hF_bd : ∀ ζ : ℂ, -γ < ζ.im → ζ.im < β → ‖F ζ‖ ≤ B)
    (hF_real : Tendsto (fun x : ℝ => F x) atTop (𝓝 L)) :
    ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ ζ : ℂ, X ≤ ζ.re → 0 ≤ ζ.im → ζ.im ≤ α → ‖F ζ - L‖ ≤ δ := by
  intro δ hδ
  let B₀ : ℝ := max (B + ‖L‖) 1
  have hB₀ : 0 < B₀ := by positivity
  let β' : ℝ := (α + β) / 2
  have hαβ' : α < β' := by dsimp only [β']; linarith
  have hβ'β : β' < β := by dsimp only [β']; linarith
  have hβ'_pos : 0 < β' := lt_of_le_of_lt hα hαβ'
  let θ : ℝ := 1 - α / β'
  have hθ_pos : 0 < θ := sub_pos.mpr ((div_lt_one hβ'_pos).mpr hαβ')
  have h_lim_zero : Tendsto (fun ε : ℝ => 2 * Real.exp (α) * B₀ ^ (α / β') * ε ^ θ)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ε ^ θ) (𝓝[>] 0) (𝓝 0) :=
      (Real.continuousAt_rpow_const 0 θ (Or.inr hθ_pos.le)).tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by simp [Real.zero_rpow hθ_pos.ne'])
    simpa using (tendsto_const_nhds.mul h1)
  have h_ev := h_lim_zero.eventually (gt_mem_nhds hδ)
  have h_ev2 := h_ev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < B₀ from hB₀))
  obtain ⟨ε, hε_lt, hε_pos, hε_lt_B₀⟩ := h_ev2.exists
  let F₀ : ℂ → ℂ := fun ζ => F ζ - L
  have hF₀_diff : DifferentiableOn ℂ F₀ {ζ : ℂ | -γ < ζ.im ∧ ζ.im < β} :=
    hF_diff.sub (differentiableOn_const L)
  have hF₀_bd : ∀ ζ : ℂ, -γ < ζ.im → ζ.im < β → ‖F₀ ζ‖ ≤ B₀ := fun ζ hζ1 hζ2 =>
    ((norm_sub_le (F ζ) L).trans (add_le_add (hF_bd ζ hζ1 hζ2) le_rfl)).trans (le_max_left _ _)
  have hF₀_real : Tendsto (fun x : ℝ => F₀ x) atTop (𝓝 0) := by
    simpa [F₀] using hF_real.sub (tendsto_const_nhds (x := L))
  obtain ⟨x₀, hx₀⟩ := (Metric.tendsto_atTop.mp hF₀_real) ε hε_pos
  have hF₀_real_le : ∀ x : ℝ, x₀ ≤ x → ‖F₀ x‖ ≤ ε := fun x hx => by
    simpa [dist_zero_right] using (hx₀ x hx).le
  let R : ℝ := B₀ * β' / ε
  refine ⟨x₀ + R, fun ζ hζ_re hζ_im0 hζ_imα => ?_⟩
  let c : ℝ := max 0 (Real.log (B₀ / ε) / β') + 1
  have hc_eq : c = Real.log (B₀ / ε) / β' + 1 := by
    dsimp only [c]
    rw [max_eq_right (div_nonneg (Real.log_nonneg ((one_le_div hε_pos).mpr hε_lt_B₀.le)) hβ'_pos.le)]
  have h_bound_val : 2 * Real.exp (c * α) * ε ≤ δ := by
    have h_exp_eq : Real.exp (c * α) = Real.exp α * (B₀ / ε) ^ (α / β') := by
      rw [hc_eq, add_mul, one_mul, Real.exp_add, mul_comm (Real.exp α)]
      congr 1
      rw [Real.rpow_def_of_pos (div_pos hB₀ hε_pos)]
      congr 1
      ring
    have h_pow_eq : (B₀ / ε) ^ (α / β') * ε = B₀ ^ (α / β') * ε ^ θ := by
      rw [Real.div_rpow hB₀.le hε_pos.le, div_mul_eq_mul_div, mul_div_assoc]
      congr 1
      rw [Real.rpow_sub hε_pos 1 (α / β'), Real.rpow_one]
    calc 2 * Real.exp (c * α) * ε
        = 2 * Real.exp α * ((B₀ / ε) ^ (α / β') * ε) := by rw [h_exp_eq]; ring
      _ = 2 * Real.exp α * B₀ ^ (α / β') * ε ^ θ := by rw [h_pow_eq]; ring
      _ ≤ δ := hε_lt.le
  exact (upper_strip_bound hγ hα hαβ' hβ'β hB₀ hε_pos hF₀_diff hF₀_bd hF₀_real_le
    ζ hζ_re hζ_im0 hζ_imα).trans h_bound_val

/-- **Lindelöf's theorem on a horizontal strip**: If `F` is holomorphic and bounded on the strip
`{ζ : ℂ | |ζ.im| < β}` (`0 < β`) and `F x → L` as `x → +∞` along `ℝ`, then `F ζ → L`
uniformly on every narrower strip `|ζ.im| ≤ α` (`α < β`) as `ζ.re → +∞`. -/
theorem lindelof_strip_to_interior {F : ℂ → ℂ} {β α B : ℝ} {L : ℂ}
    (hα : 0 ≤ α) (hαβ : α < β)
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < β})
    (hF_bd : ∀ ζ : ℂ, |ζ.im| < β → ‖F ζ‖ ≤ B)
    (hF_real : Tendsto (fun x : ℝ => F x) atTop (𝓝 L)) :
    ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ ζ : ℂ, X ≤ ζ.re → |ζ.im| ≤ α → ‖F ζ - L‖ ≤ δ := by
  intro δ hδ
  have hβ_pos : 0 < β := lt_of_le_of_lt hα hαβ
  have hF_diff' : DifferentiableOn ℂ F {ζ : ℂ | -β < ζ.im ∧ ζ.im < β} :=
    hF_diff.mono fun ζ hζ => abs_lt.mpr hζ
  have hF_bd' : ∀ ζ : ℂ, -β < ζ.im → ζ.im < β → ‖F ζ‖ ≤ B := fun ζ h1 h2 =>
    hF_bd ζ (abs_lt.mpr ⟨h1, h2⟩)
  obtain ⟨X₁, hX₁⟩ := lindelof_upper_strip_to_interior hβ_pos hα hαβ hF_diff' hF_bd' hF_real δ hδ
  -- Reflected function F₁(ζ) = star (F (star ζ)) for the lower half-strip
  let F₁ : ℂ → ℂ := fun ζ => star (F (star ζ))
  have hF₁_diff : DifferentiableOn ℂ F₁ {ζ : ℂ | -β < ζ.im ∧ ζ.im < β} := by
    intro ζ hζ
    have hζ_conj : |(star ζ).im| < β := by
      simp only [Complex.star_def, Complex.conj_im, abs_neg]
      exact abs_lt.mpr hζ
    have hF_at : HasDerivAt F (deriv F (star ζ)) (star ζ) :=
      ((hF_diff (star ζ) hζ_conj).differentiableAt
        ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
          hζ_conj)).hasDerivAt
    have hF₁_at : HasDerivAt F₁ (star (deriv F (star ζ))) ζ := by
      rw [hasDerivAt_iff_tendsto_slope]
      have h_eq : slope F₁ ζ = fun w => star (slope F (star ζ) (star w)) := by
        ext w
        simp only [slope, F₁, vsub_eq_sub, smul_eq_mul]
        rw [← star_sub, ← star_sub, ← star_inv₀, star_mul, star_star, mul_comm]
      have h_tend := (hasDerivAt_iff_tendsto_slope.mp hF_at)
      have h_star_cont : Continuous (star : ℂ → ℂ) := Complex.continuous_conj
      have h_comp : Tendsto (fun w : ℂ => star (slope F (star ζ) (star w))) (𝓝[≠] ζ)
          (𝓝 (star (deriv F (star ζ)))) := by
        refine (h_star_cont.tendsto _).comp (h_tend.comp ?_)
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(h_star_cont.tendsto ζ).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact fun h => hw (star_injective h)
      simpa [h_eq] using h_comp
    exact hF₁_at.differentiableAt.differentiableWithinAt
  have hF₁_bd : ∀ ζ : ℂ, -β < ζ.im → ζ.im < β → ‖F₁ ζ‖ ≤ B := fun ζ h1 h2 => by
    dsimp only [F₁]
    rw [norm_star]
    exact hF_bd (star ζ) (by simpa using abs_lt.mpr ⟨h1, h2⟩)
  have hF₁_real : Tendsto (fun x : ℝ => F₁ x) atTop (𝓝 (star L)) := by
    have h_eq : (fun x : ℝ => F₁ x) = fun x : ℝ => star (F x) := by
      ext x; dsimp only [F₁]; rw [Complex.star_def, Complex.conj_ofReal]
    rw [h_eq]
    exact Complex.continuous_conj.continuousAt.tendsto.comp hF_real
  obtain ⟨X₂, hX₂⟩ := lindelof_upper_strip_to_interior hβ_pos hα hαβ hF₁_diff hF₁_bd hF₁_real δ hδ
  refine ⟨max X₁ X₂, fun ζ hζ_re hζ_im => ?_⟩
  rcases le_total 0 ζ.im with h_im_nn | h_im_np
  · exact hX₁ ζ ((le_max_left X₁ X₂).trans hζ_re) h_im_nn (le_of_abs_le hζ_im)
  · have h_res := hX₂ (star ζ) (by simpa using (le_max_right X₁ X₂).trans hζ_re)
      (by simpa using h_im_np) (by simpa using (neg_le.mp (neg_le_of_abs_le hζ_im)))
    have h_eq : ‖F ζ - L‖ = ‖F₁ (star ζ) - star L‖ := by
      dsimp only [F₁]
      rw [star_star, ← star_sub, norm_star]
    rw [h_eq]
    exact h_res

/-- **Lindelöf's theorem (radial to Stolz)**: If `f : ℂ → ℂ` is holomorphic and bounded on
`Metric.ball 0 1` and `f r → L` radially as `r → 1⁻`, then `f z → L` along every Stolz cone
`Complex.stolzCone s` (`s > 0`). -/
theorem lindelof_radial_to_stolz {f : ℂ → ℂ} {M : ℝ} {L : ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_bd : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ M)
    (hf_rad : Tendsto (fun r : ℝ => f r) (𝓝[<] 1) (𝓝 L))
    {s : ℝ} (hs : 0 < s) :
    Tendsto f (𝓝[Complex.stolzCone s ∩ Metric.ball 0 1] 1) (𝓝 L) := by
  let F : ℂ → ℂ := f ∘ stripToDisk
  have hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < Real.pi / 2} :=
    hf_diff.comp differentiableOn_stripToDisk fun ζ hζ => stripToDisk_mem_ball hζ
  have hF_bd : ∀ ζ : ℂ, |ζ.im| < Real.pi / 2 → ‖F ζ‖ ≤ M := fun ζ hζ =>
    hf_bd (stripToDisk ζ) (stripToDisk_mem_ball hζ)
  -- `F (x : ℂ)` tends to `L` as `x → +∞`
  have hF_real_exact : Tendsto (fun x : ℝ => f ((stripToDisk (x : ℂ)).re)) atTop (𝓝 L) := by
    refine hf_rad.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h_eq : (fun x : ℝ => (stripToDisk x).re) =
          fun x : ℝ => (1 - Real.exp (-x)) / (1 + Real.exp (-x)) := by
        ext x
        dsimp only [stripToDisk]
        rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re, Real.exp_neg]
        field_simp [(Real.exp_pos x).ne']
      have h_lim : Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / (1 + Real.exp (-x))) atTop
          (𝓝 ((1 - 0) / (1 + 0))) := by
        refine Tendsto.div (tendsto_const_nhds.sub ?_) (tendsto_const_nhds.add ?_) (by norm_num)
        · exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        · exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa [h_eq] using h_lim
    · filter_upwards with x
      dsimp only [stripToDisk]
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re, Set.mem_Iio,
        div_lt_one (by positivity)]
      linarith
  have hF_real' : Tendsto (fun x : ℝ => F x) atTop (𝓝 L) := by
    refine hF_real_exact.congr fun x => ?_
    dsimp only [F, Function.comp, stripToDisk]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]
  -- Angle bound for `stolzCone s`
  let c₀ : ℝ := 1 / Real.sqrt (1 + (2 * s) ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le : c₀ ≤ 1 := by
    dsimp only [c₀]
    rw [div_le_one (by positivity)]
    exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (2 * s)])
  let α : ℝ := Real.arccos c₀
  have hα_nn : 0 ≤ α := Real.arccos_nonneg c₀
  have hα_lt : α < Real.pi / 2 := by
    dsimp only [α]
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hc₀_pos hc₀_le
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨X, hX⟩ := lindelof_strip_to_interior hα_nn hα_lt hF_diff hF_bd hF_real' (δ / 2) (half_pos hδ)
  -- Choose `r₀ > 0` small enough so `‖1 - z‖ < r₀` and `z ∈ stolzCone s ∩ ball 0 1` implies
  -- `X ≤ (log ((1 + z) / (1 - z))).re` and `|arg ((1 + z) / (1 - z))| ≤ α`.
  let r₀ : ℝ := min (1 / (1 + s ^ 2)) (2 / (Real.exp X + 1))
  have hr₀_pos : 0 < r₀ := by positivity
  refine ⟨r₀, hr₀_pos, fun z hz_mem hz_dist => ?_⟩
  rw [dist_eq_norm, norm_sub_rev] at hz_dist
  rcases hz_mem with ⟨hz_cone, hz_ball⟩
  rw [Complex.stolzCone, Set.mem_ofPred_eq] at hz_cone
  rw [Metric.mem_ball, dist_zero_right] at hz_ball
  have h1z_re_pos : 0 < (1 - z).re := by
    have : z.re ≤ ‖z‖ := Complex.re_le_norm z
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have h1z_ne : 1 - z ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp only [Complex.zero_re] at this
    linarith
  let w : ℂ := (1 + z) / (1 - z)
  have hw_eq : w = 2 / (1 - z) - 1 := by
    dsimp only [w]; field_simp [h1z_ne]; ring
  have hw_re_pos : 0 < w.re := by
    have h_mul : w = ((1 + z) * star (1 - z)) / ((Complex.normSq (1 - z) : ℝ) : ℂ) := by
      dsimp only [w]
      rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.star_def]
      push_cast; ring
    have h_ns_pos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr h1z_ne
    rw [h_mul, Complex.div_ofReal_re, div_pos_iff_of_pos_right h_ns_pos]
    have h_norm_sq : z.re ^ 2 + z.im ^ 2 < 1 := by
      calc z.re ^ 2 + z.im ^ 2 = Complex.normSq z := by rw [Complex.normSq_apply]; ring
        _ = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
        _ < 1 := by nlinarith [norm_nonneg z]
    rw [Complex.star_def]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_add, zero_sub, neg_neg]
    nlinarith [h_norm_sq]
  have hw_ne : w ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hw_re_pos; exact lt_irrefl 0 hw_re_pos
  -- Bound `‖w‖ ≥ Real.exp X`
  have hw_norm_ge : Real.exp X ≤ ‖w‖ := by
    have h1z_lt : ‖1 - z‖ < 2 / (Real.exp X + 1) :=
      hz_dist.trans_le (min_le_right _ _)
    have h2_div : Real.exp X + 1 < ‖(2 : ℂ) / (1 - z)‖ := by
      rw [norm_div, Complex.norm_ofNat]
      refine (lt_div_iff₀ (norm_pos_iff.mpr h1z_ne)).mpr ?_
      have h' : ‖1 - z‖ * (Real.exp X + 1) < 2 := (lt_div_iff₀ (by positivity)).mp h1z_lt
      linarith
    calc Real.exp X = (Real.exp X + 1) - 1 := by ring
      _ ≤ ‖(2 : ℂ) / (1 - z)‖ - ‖(1 : ℂ)‖ := by rw [norm_one]; linarith
      _ ≤ ‖(2 : ℂ) / (1 - z) - 1‖ := norm_sub_norm_le _ _
      _ = ‖w‖ := by rw [← hw_eq]
  -- Bound `|w.im| ≤ 2 * s * w.re`
  have hw_cone : |w.im| ≤ 2 * s * w.re := by
    have h1z_norm_sq : ‖1 - z‖ ^ 2 < (1 + s ^ 2) * (1 - z.re) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
      have h_im_sq : z.im ^ 2 < (s * (1 - z.re)) ^ 2 := by
        rw [← sq_abs z.im]
        exact sq_lt_sq' (by linarith [abs_nonneg z.im, hz_cone]) hz_cone
      nlinarith
    have h2_re_ge : 2 ≤ ((2 : ℂ) / (1 - z)).re := by
      have h1z_lt1 : ‖1 - z‖ < 1 / (1 + s ^ 2) :=
        hz_dist.trans_le (min_le_left _ _)
      have h1z_re_le : (1 - z).re ≤ ‖1 - z‖ := Complex.re_le_norm _
      have h_div_eq : ((2 : ℂ) / (1 - z)).re = 2 * (1 - z).re / ‖1 - z‖ ^ 2 := by
        have h_eq : (2 : ℂ) / (1 - z) = (2 * star (1 - z)) / ((‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
          rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.star_def]
          push_cast; ring
        rw [h_eq, Complex.div_ofReal_re]
        congr 1
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.star_def, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re]
      rw [h_div_eq, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h1z_ne))]
      simp only [Complex.sub_re, Complex.one_re] at h1z_re_le h1z_re_pos ⊢
      have h_ns : ‖1 - z‖ ^ 2 < (1 + s ^ 2) * (1 - z.re) ^ 2 := h1z_norm_sq
      have h_1z_re : (1 - z.re) < 1 / (1 + s ^ 2) := h1z_re_le.trans_lt h1z_lt1
      have h_prod : (1 - z.re) * (1 + s ^ 2) < 1 := (lt_div_iff₀ (by positivity)).mp h_1z_re
      nlinarith
    have h_u_cone : |((2 : ℂ) / (1 - z)).im| ≤ s * ((2 : ℂ) / (1 - z)).re := by
      have h_re_eq : ((2 : ℂ) / (1 - z)).re = 2 * (1 - z.re) / Complex.normSq (1 - z) := by
        have h_eq : (2 : ℂ) / (1 - z) = (2 * star (1 - z)) / ((Complex.normSq (1 - z) : ℝ) : ℂ) := by
          rw [div_eq_mul_inv, Complex.inv_def, Complex.star_def]; push_cast; ring
        rw [h_eq, Complex.div_ofReal_re]
        congr 1
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.star_def, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re,
          Complex.sub_re, Complex.one_re]
      have h_im_eq : ((2 : ℂ) / (1 - z)).im = 2 * z.im / Complex.normSq (1 - z) := by
        have h_eq : (2 : ℂ) / (1 - z) = (2 * star (1 - z)) / ((Complex.normSq (1 - z) : ℝ) : ℂ) := by
          rw [div_eq_mul_inv, Complex.inv_def, Complex.star_def]; push_cast; ring
        rw [h_eq, Complex.div_ofReal_im]
        congr 1
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.star_def, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.conj_im,
          Complex.sub_im, Complex.one_im, zero_sub, neg_neg]
      have h_ns_pos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr h1z_ne
      rw [h_re_eq, h_im_eq, abs_div, abs_of_pos h_ns_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [mul_div_assoc', div_le_div_iff_of_pos_right h_ns_pos]
      nlinarith [hz_cone.le]
    have hw_im_eq : w.im = ((2 : ℂ) / (1 - z)).im := by
      rw [hw_eq]; simp only [Complex.sub_im, Complex.one_im, sub_zero]
    have hw_re_eq : w.re = ((2 : ℂ) / (1 - z)).re - 1 := by
      rw [hw_eq]; simp only [Complex.sub_re, Complex.one_re]
    rw [hw_im_eq, hw_re_eq]
    nlinarith [hs, h_u_cone, h2_re_ge]
  -- Apply `hX` to `ζ = Complex.log w`
  let ζ : ℂ := Complex.log w
  have hζ_re : X ≤ ζ.re := by
    dsimp only [ζ]
    rw [Complex.log_re]
    exact Real.le_log_iff_exp_le (norm_pos_iff.mpr hw_ne) |>.mpr hw_norm_ge
  have hζ_im : |ζ.im| ≤ α := by
    dsimp only [ζ]
    rw [Complex.log_im]
    have h_cos : c₀ ≤ w.re / ‖w‖ := by
      have h_norm_le : ‖w‖ ≤ w.re * Real.sqrt (1 + (2 * s) ^ 2) := by
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hw_re_pos.le (Real.sqrt_nonneg _)),
          Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
        have him_sq : w.im ^ 2 ≤ (2 * s * w.re) ^ 2 := by
          rw [← sq_abs w.im]
          exact sq_le_sq' (by linarith [abs_nonneg w.im, hw_cone]) hw_cone
        nlinarith
      dsimp only [c₀]
      rw [div_le_div_iff₀ (by positivity) (norm_pos_iff.mpr hw_ne)]
      linarith
    rw [← Complex.cos_arg hw_ne] at h_cos
    have h_abs_arg : |Complex.arg w| ≤ Real.arccos c₀ := by
      rw [← Real.arccos_cos (abs_nonneg (Complex.arg w)) (Complex.abs_arg_le_pi w)]
      rw [Real.cos_abs]
      exact Real.arccos_le_arccos h_cos
    exact h_abs_arg
  have h_strip_eq : stripToDisk ζ = z := by
    dsimp only [stripToDisk, ζ]
    rw [Complex.exp_log hw_ne]
    dsimp only [w]
    have h_den : (1 + z) / (1 - z) + 1 ≠ 0 := by
      have : (1 + z) / (1 - z) + 1 = 2 / (1 - z) := by field_simp [h1z_ne]; ring
      rw [this]
      exact div_ne_zero (by norm_num) h1z_ne
    field_simp [h1z_ne, h_den]
    ring
  have h_res := hX ζ hζ_re hζ_im
  rw [dist_eq_norm]
  have h_fz : f z = F ζ := by dsimp only [F, Function.comp]; rw [h_strip_eq]
  rw [h_fz]
  linarith

/-- **Lindelöf's theorem (ray to Stolz)**: If `f : ℂ → ℂ` is holomorphic and bounded on
`Metric.ball 0 1` and tends to `L` along a non-tangential ray `r ↦ 1 - r * exp (I * θ₀)`
(`|θ₀| < π / 2`) as `r → 0⁺`, then `f z → L` along every Stolz cone `Complex.stolzCone s` (`s > 0`). -/
theorem lindelof_ray_to_stolz {f : ℂ → ℂ} {M θ₀ : ℝ} {L : ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_bd : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ M)
    (hθ₀ : |θ₀| < Real.pi / 2)
    (hf_ray : Tendsto (fun r : ℝ => f (1 - (r : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))))
      (𝓝[>] 0) (𝓝 L))
    {s : ℝ} (hs : 0 < s) :
    Tendsto f (𝓝[Complex.stolzCone s ∩ Metric.ball 0 1] 1) (𝓝 L) := by
  let F : ℂ → ℂ := f ∘ stripToDisk
  have hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < Real.pi / 2} :=
    hf_diff.comp differentiableOn_stripToDisk fun ζ hζ => stripToDisk_mem_ball hζ
  have hF_bd : ∀ ζ : ℂ, |ζ.im| < Real.pi / 2 → ‖F ζ‖ ≤ M := fun ζ hζ =>
    hf_bd (stripToDisk ζ) (stripToDisk_mem_ball hζ)
  -- Along `ζ = x + I * θ₀` as `x → +∞`, `stripToDisk ζ` approaches `1` along the ray `θ₀`?
  -- Actually `1 - stripToDisk (x + I * θ₀) = 2 / (exp (x + I * θ₀) + 1)`:
  -- its argument approaches `-θ₀`! Let's check:
  -- For `w = 1 - stripToDisk (x + I * θ₀) = 2 / (exp x * exp (I * θ₀) + 1)`:
  -- `w = 2 * exp (-x) * exp (-I * θ₀) + O(exp (-2x))`, so by `hf_ray`?
  -- Wait: `hf_ray` is along the EXACT straight ray `1 - r * exp(I * θ₀)`, which in strip coordinates
  -- is NOT exact horizontal `x + I * θ₀` (it differs by `O(exp(-x))`), so instead we use
  -- `M₀ = M` and `‖F(x + I * (-θ₀)) - f(1 - r(x) * exp(I * θ₀))‖ → 0` by Cauchy/Schwarz-Pick!
  -- Even simpler: let `r(x) = 2 * Real.exp (-x)`. Then `1 - r(x) * exp(I * θ₀)` is in `ball 0 1`
  -- for large `x`, and `‖stripToDisk (x - I * θ₀) - (1 - r(x) * exp(I * θ₀))‖ = O(exp(-2x))`,
  -- while `dist(stripToDisk (x - I * θ₀), sphere 0 1) ≈ 2 * cos(θ₀) * exp(-x)`, so by Cauchy's
  -- estimate `‖f'(z)‖ ≤ M / (1 - ‖z‖) = O(exp x)`, the difference is `O(exp(-x)) → 0`!
  -- Let's prove `F (x - I * θ₀) → L` as `x → +∞`, then apply `lindelof_strip_to_interior` to
  -- `ζ ↦ F (ζ - I * θ₀)` on `{|ζ.im| < π / 2 - |θ₀|}` to get `F x → L`, then `lindelof_radial_to_stolz`!
  have hF_line : Tendsto (fun x : ℝ => F ((x : ℂ) - Complex.I * (θ₀ : ℂ))) atTop (𝓝 L) := by
    have hr_tend : Tendsto (fun x : ℝ => 2 * Real.exp (-x)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
      · filter_upwards with x
        exact mul_pos (by norm_num) (Real.exp_pos _)
    have h_ray_x := hf_ray.comp hr_tend
    have h_diff_zero : Tendsto (fun x : ℝ =>
        F ((x : ℂ) - Complex.I * (θ₀ : ℂ)) -
          f (1 - ((2 * Real.exp (-x) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hcos_pos : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ₀)
      let M₀ : ℝ := max M 1
      have hM₀_pos : 0 < M₀ := by positivity
      let C₀ : ℝ := 16 * M₀ / Real.cos θ₀
      have hC₀_pos : 0 < C₀ := by positivity
      let X₀ : ℝ := max 1 (max (Real.log (8 / Real.cos θ₀)) (Real.log (2 * C₀ / ε)))
      refine ⟨X₀, fun x hx => ?_⟩
      have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
      have hexp_cos : 8 * Real.exp (-x) ≤ Real.cos θ₀ := by
        have h1 : Real.log (8 / Real.cos θ₀) ≤ x :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hx
        rw [Real.exp_neg, show (8 : ℝ) * (Real.exp x)⁻¹ ≤ Real.cos θ₀ ↔ 8 / Real.cos θ₀ ≤ Real.exp x by
          rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x), div_le_iff₀ hcos_pos, mul_comm]]
        exact (Real.log_le_iff_le_exp (div_pos (by norm_num) hcos_pos)).mp h1
      have hexp_eps : C₀ * Real.exp (-x) < ε := by
        have h1 : Real.log (2 * C₀ / ε) ≤ x :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hx
        have h2 : 2 * C₀ / ε ≤ Real.exp x :=
          (Real.log_le_iff_le_exp (div_pos (by positivity) hε)).mp h1
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x)]
        have h3 : 2 * C₀ ≤ ε * Real.exp x := (div_le_iff₀ hε).mp h2 |>.trans_eq (mul_comm _ _)
        linarith
      let u : ℂ := ((Real.exp (-x) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))
      have hu_norm : ‖u‖ = Real.exp (-x) := by
        dsimp only [u]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hu_lt_half : ‖u‖ < 1 / 2 := by
        rw [hu_norm]
        have h_cos_le1 : Real.cos θ₀ ≤ 1 := Real.cos_le_one θ₀
        linarith
      let z₁ : ℂ := stripToDisk ((x : ℂ) - Complex.I * (θ₀ : ℂ))
      let z₂ : ℂ := 1 - 2 * u
      have hexp_u : Complex.exp ((x : ℂ) - Complex.I * (θ₀ : ℂ)) = u⁻¹ := by
        dsimp only [u]
        rw [mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg, Complex.ofReal_exp,
          ← Complex.exp_neg, ← Complex.exp_add]
        congr 1
      have h1pu_ne : 1 + u ≠ 0 := by
        intro h
        have h1 : ‖u‖ = 1 := by
          have : u = -1 := eq_neg_of_add_eq_zero_right h
          rw [this, norm_neg, norm_one]
        linarith
      have h_z12_diff : z₁ - z₂ = 2 * u ^ 2 / (1 + u) := by
        have hu_ne : u ≠ 0 := by
          rw [← norm_pos_iff, hu_norm]; positivity
        have h1_uinv : u⁻¹ + 1 = (1 + u) / u := by field_simp [hu_ne]
        have h1_z1 : 1 - z₁ = 2 * u / (1 + u) := by
          dsimp only [z₁, stripToDisk]
          rw [hexp_u]
          have h_den : u⁻¹ + 1 ≠ 0 := by rw [h1_uinv]; exact div_ne_zero h1pu_ne hu_ne
          field_simp [hu_ne, h_den]
          ring
        calc z₁ - z₂ = (1 - z₂) - (1 - z₁) := by ring
          _ = 2 * u - 2 * u / (1 + u) := by
              rw [show (1 - z₂ : ℂ) = 2 * u by dsimp only [z₂]; ring, h1_z1]
          _ = 2 * u ^ 2 / (1 + u) := by field_simp [h1pu_ne]; ring
      have h_z12_norm : ‖z₁ - z₂‖ ≤ 4 * Real.exp (-2 * x) := by
        rw [h_z12_diff, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, hu_norm]
        have h1pu_lb : 1 / 2 ≤ ‖1 + u‖ := by
          calc (1 / 2 : ℝ) = 1 - 1 / 2 := by ring
            _ ≤ ‖(1 : ℂ)‖ - ‖-u‖ := by rw [norm_one, norm_neg]; linarith
            _ ≤ ‖1 - (-u)‖ := norm_sub_norm_le _ _
            _ = ‖1 + u‖ := by ring_nf
        have h_sq_eq : Real.exp (-x) ^ 2 = Real.exp (-2 * x) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
        rw [h_sq_eq, div_le_iff₀ (by positivity)]
        nlinarith [Real.exp_pos (-2 * x), h1pu_lb]
      have hz2_norm_sq : ‖z₂‖ ^ 2 ≤ 1 - 2 * Real.exp (-x) * Real.cos θ₀ := by
        dsimp only [z₂, u]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have h_exp_re : (Complex.exp (Complex.I * (θ₀ : ℂ))).re = Real.cos θ₀ := by
          rw [mul_comm, Complex.exp_ofReal_mul_I_re]
        have h_exp_im : (Complex.exp (Complex.I * (θ₀ : ℂ))).im = Real.sin θ₀ := by
          rw [mul_comm, Complex.exp_ofReal_mul_I_im]
        have h_u_re : (((Real.exp (-x) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))).re =
            Real.exp (-x) * Real.cos θ₀ := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h_exp_re]
        have h_u_im : (((Real.exp (-x) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))).im =
            Real.exp (-x) * Real.sin θ₀ := by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, h_exp_im]
        have h_z2_re : (1 - 2 * (((Real.exp (-x) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))).re =
            1 - 2 * Real.exp (-x) * Real.cos θ₀ := by
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, zero_mul, sub_zero, h_u_re]
          ring
        have h_z2_im : (1 - 2 * (((Real.exp (-x) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))).im =
            -(2 * Real.exp (-x) * Real.sin θ₀) := by
          simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, zero_mul, add_zero, h_u_im,
            zero_sub]
          ring
        rw [h_z2_re, h_z2_im]
        have h_sin_cos : Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₀
        have h_exp_sq : Real.exp (-x) ^ 2 = Real.exp (-2 * x) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
        have h_cs : 4 * Real.exp (-x) ^ 2 ≤ 2 * Real.exp (-x) * Real.cos θ₀ := by
          have h1 : 4 * Real.exp (-x) ≤ 2 * Real.cos θ₀ := by linarith
          nlinarith [Real.exp_pos (-x)]
        nlinarith [h_sin_cos]
      let r : ℝ := Real.exp (-x) * Real.cos θ₀
      have hr_pos : 0 < r := mul_pos (Real.exp_pos _) hcos_pos
      have hz2_norm_lt1 : ‖z₂‖ < 1 := by
        rw [← sq_lt_one_iff₀ (norm_nonneg z₂)]
        linarith
      have h_1_sub_z2 : r ≤ 1 - ‖z₂‖ := by
        have h_sq_diff : 2 * r ≤ (1 - ‖z₂‖) * (1 + ‖z₂‖) := by
          nlinarith [norm_nonneg z₂]
        have h_sum_le2 : 1 + ‖z₂‖ ≤ 2 := by linarith
        nlinarith
      have h_sub_ball : Metric.closedBall z₂ (r / 2) ⊆ Metric.ball 0 1 := fun w hw => by
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖w‖ = ‖(w - z₂) + z₂‖ := by ring_nf
          _ ≤ ‖w - z₂‖ + ‖z₂‖ := norm_add_le _ _
          _ ≤ r / 2 + ‖z₂‖ := by linarith
          _ < 1 := by linarith
      have hz1_mem : z₁ ∈ Metric.closedBall z₂ (r / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h_sq_le : 4 * Real.exp (-2 * x) ≤ r / 2 := by
          have h_exp_sq : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h_exp_sq]
          dsimp only [r]
          nlinarith [Real.exp_pos (-x)]
        exact h_z12_norm.trans h_sq_le
      have h_deriv_bd : ∀ w ∈ Metric.closedBall z₂ (r / 2), ‖deriv f w‖ ≤ 4 * M₀ / r := fun w hw => by
        have h_ball_sub : Metric.ball w (r / 2) ⊆ Metric.ball 0 1 := fun y hy => by
          rw [Metric.mem_ball, dist_eq_norm] at hy
          rw [Metric.mem_closedBall, dist_eq_norm] at hw
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖y‖ = ‖(y - w) + (w - z₂) + z₂‖ := by ring_nf
            _ ≤ ‖y - w‖ + ‖w - z₂‖ + ‖z₂‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            _ < r / 2 + r / 2 + ‖z₂‖ := by linarith
            _ = r + ‖z₂‖ := by ring
            _ ≤ 1 := by linarith
        have h_maps : Set.MapsTo f (Metric.ball w (r / 2)) (Metric.closedBall (f w) (2 * M₀)) :=
          fun y hy => by
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hy_M := hf_bd y (h_ball_sub hy)
            have hw_M := hf_bd w (h_sub_ball hw)
            have hM_le : M ≤ M₀ := le_max_left _ _
            calc ‖f y - f w‖ ≤ ‖f y‖ + ‖f w‖ := norm_sub_le _ _
              _ ≤ 2 * M₀ := by linarith
        have h_est := Complex.norm_deriv_le_div_of_mapsTo_ball
          (hf_diff.mono h_ball_sub) h_maps (by positivity : 0 < r / 2)
        refine h_est.trans_eq ?_
        ring
      have h_mvt := (convex_closedBall z₂ (r / 2)).norm_image_sub_le_of_norm_deriv_le
        (fun w hw => (hf_diff w (h_sub_ball hw)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (h_sub_ball hw)))
        h_deriv_bd (Metric.mem_closedBall_self (by positivity : 0 ≤ r / 2)) hz1_mem
      have hz₂_eq : z₂ = 1 - ((2 * Real.exp (-x) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) := by
        dsimp only [z₂, u]; push_cast; ring
      rw [dist_zero_right, ← hz₂_eq]
      dsimp only [F, Function.comp]
      change ‖f z₁ - f z₂‖ < ε
      calc ‖f z₁ - f z₂‖
          ≤ (4 * M₀ / r) * ‖z₁ - z₂‖ := h_mvt
        _ ≤ (4 * M₀ / r) * (4 * Real.exp (-2 * x)) := by gcongr
        _ = C₀ * Real.exp (-x) := by
            have h_exp_sq : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
              rw [← Real.exp_add]; congr 1; ring
            dsimp only [C₀, r]
            rw [h_exp_sq]
            field_simp [(Real.exp_pos (-x)).ne', hcos_pos.ne']
            ring
        _ < ε := hexp_eps
    simpa using h_diff_zero.add h_ray_x
  -- Once we have `hF_line`, shift `F` by `-I * θ₀` and apply `lindelof_upper_strip_to_interior`
  have h_real_L : Tendsto (fun x : ℝ => F (x : ℂ)) atTop (𝓝 L) := by
    let G : ℂ → ℂ := fun ζ => F (ζ - Complex.I * (θ₀ : ℂ))
    let γ₀ : ℝ := Real.pi / 2 - θ₀
    let β₀ : ℝ := Real.pi / 2 + θ₀
    have hγ₀_pos : 0 < γ₀ := by dsimp only [γ₀]; linarith [(abs_lt.mp hθ₀).2]
    have hβ₀_pos : 0 < β₀ := by dsimp only [β₀]; linarith [(abs_lt.mp hθ₀).1]
    have hG_diff : DifferentiableOn ℂ G {ζ : ℂ | -γ₀ < ζ.im ∧ ζ.im < β₀} := by
      intro ζ hζ
      have h_in : |(ζ - Complex.I * (θ₀ : ℂ)).im| < Real.pi / 2 := by
        simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul]
        rw [abs_lt]
        dsimp only [γ₀, β₀] at hζ
        exact ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
      have hf_at : DifferentiableAt ℂ f (stripToDisk (ζ - Complex.I * (θ₀ : ℂ))) :=
        (hf_diff _ (stripToDisk_mem_ball h_in)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (stripToDisk_mem_ball h_in))
      have hs_at : DifferentiableAt ℂ stripToDisk (ζ - Complex.I * (θ₀ : ℂ)) :=
        (differentiableOn_stripToDisk _ h_in).differentiableAt
          ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds h_in)
      have h_sub : DifferentiableAt ℂ (fun u : ℂ => u - Complex.I * (θ₀ : ℂ)) ζ :=
        (differentiable_id (𝕜 := ℂ) ζ).sub (differentiable_const (𝕜 := ℂ) (Complex.I * (θ₀ : ℂ)) ζ)
      have h_comp1 : DifferentiableAt ℂ (fun u => stripToDisk (u - Complex.I * (θ₀ : ℂ))) ζ :=
        show DifferentiableAt ℂ (stripToDisk ∘ fun u : ℂ => u - Complex.I * (θ₀ : ℂ)) ζ from
          hs_at.comp ζ h_sub
      have hG_at : DifferentiableAt ℂ (fun u => f (stripToDisk (u - Complex.I * (θ₀ : ℂ)))) ζ :=
        show DifferentiableAt ℂ (f ∘ fun u : ℂ => stripToDisk (u - Complex.I * (θ₀ : ℂ))) ζ from
          hf_at.comp ζ h_comp1
      exact hG_at.differentiableWithinAt
    have hG_bd : ∀ ζ : ℂ, -γ₀ < ζ.im → ζ.im < β₀ → ‖G ζ‖ ≤ M := fun ζ h1 h2 => by
      apply hF_bd
      simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul]
      dsimp only [γ₀, β₀] at h1 h2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    rcases le_total 0 θ₀ with hθ_nn | hθ_np
    · have hθ_lt_β : θ₀ < β₀ := by dsimp only [β₀]; linarith [Real.pi_pos]
      have h_lim := lindelof_upper_strip_to_interior hγ₀_pos hθ_nn hθ_lt_β hG_diff hG_bd hF_line
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨X, hX⟩ := h_lim (δ / 2) (half_pos hδ)
      refine ⟨X, fun x hx => ?_⟩
      have hx_re : X ≤ ((x : ℂ) + Complex.I * (θ₀ : ℂ)).re := by
        simpa [Complex.add_re, Complex.mul_re] using hx
      have hx_im0 : 0 ≤ ((x : ℂ) + Complex.I * (θ₀ : ℂ)).im := by
        simpa [Complex.add_im, Complex.mul_im] using hθ_nn
      have hx_imα : ((x : ℂ) + Complex.I * (θ₀ : ℂ)).im ≤ θ₀ := by
        simp [Complex.add_im, Complex.mul_im]
      have h_res := hX ((x : ℂ) + Complex.I * (θ₀ : ℂ)) hx_re hx_im0 hx_imα
      have h_eq : G ((x : ℂ) + Complex.I * (θ₀ : ℂ)) = F (x : ℂ) := by
        dsimp only [G]; ring_nf
      rw [h_eq] at h_res
      rw [dist_eq_norm]
      linarith
    · let G₁ : ℂ → ℂ := fun ζ => star (G (star ζ))
      have hG₁_diff : DifferentiableOn ℂ G₁ {ζ : ℂ | -β₀ < ζ.im ∧ ζ.im < γ₀} := by
        intro ζ hζ
        have hζ_conj : -γ₀ < (star ζ).im ∧ (star ζ).im < β₀ := by
          simp only [Complex.star_def, Complex.conj_im]
          exact ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
        have hG_at : HasDerivAt G (deriv G (star ζ)) (star ζ) :=
          ((hG_diff (star ζ) hζ_conj).differentiableAt
            (((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds hζ_conj)).hasDerivAt
        have hG₁_at : HasDerivAt G₁ (star (deriv G (star ζ))) ζ := by
          rw [hasDerivAt_iff_tendsto_slope]
          have h_eq : slope G₁ ζ = fun w => star (slope G (star ζ) (star w)) := by
            ext w
            simp only [slope, G₁, vsub_eq_sub, smul_eq_mul]
            rw [← star_sub, ← star_sub, ← star_inv₀, star_mul, star_star, mul_comm]
          have h_tend := (hasDerivAt_iff_tendsto_slope.mp hG_at)
          have h_star_cont : Continuous (star : ℂ → ℂ) := Complex.continuous_conj
          have h_comp : Tendsto (fun w : ℂ => star (slope G (star ζ) (star w))) (𝓝[≠] ζ)
              (𝓝 (star (deriv G (star ζ)))) := by
            refine (h_star_cont.tendsto _).comp (h_tend.comp ?_)
            rw [tendsto_nhdsWithin_iff]
            refine ⟨(h_star_cont.tendsto ζ).mono_left nhdsWithin_le_nhds, ?_⟩
            filter_upwards [self_mem_nhdsWithin] with w hw
            exact fun h => hw (star_injective h)
          simpa [h_eq] using h_comp
        exact hG₁_at.differentiableAt.differentiableWithinAt
      have hG₁_bd : ∀ ζ : ℂ, -β₀ < ζ.im → ζ.im < γ₀ → ‖G₁ ζ‖ ≤ M := fun ζ h1 h2 => by
        dsimp only [G₁]
        rw [norm_star]
        exact hG_bd (star ζ) (by simp only [Complex.star_def, Complex.conj_im]; linarith)
          (by simp only [Complex.star_def, Complex.conj_im]; linarith)
      have hG₁_real : Tendsto (fun x : ℝ => G₁ x) atTop (𝓝 (star L)) := by
        have h_eq : (fun x : ℝ => G₁ x) = fun x : ℝ => star (G x) := by
          ext x; dsimp only [G₁]; rw [Complex.star_def, Complex.conj_ofReal]
        rw [h_eq]
        exact Complex.continuous_conj.continuousAt.tendsto.comp hF_line
      have h_neg_θ_nn : 0 ≤ -θ₀ := neg_nonneg.mpr hθ_np
      have h_neg_θ_lt : -θ₀ < γ₀ := by dsimp only [γ₀]; linarith [Real.pi_pos]
      have h_lim := lindelof_upper_strip_to_interior hβ₀_pos h_neg_θ_nn h_neg_θ_lt
        hG₁_diff hG₁_bd hG₁_real
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨X, hX⟩ := h_lim (δ / 2) (half_pos hδ)
      refine ⟨X, fun x hx => ?_⟩
      have hx_re : X ≤ ((x : ℂ) - Complex.I * (θ₀ : ℂ)).re := by
        simpa [Complex.sub_re, Complex.mul_re] using hx
      have hx_im0 : 0 ≤ ((x : ℂ) - Complex.I * (θ₀ : ℂ)).im := by
        simpa [Complex.sub_im, Complex.mul_im] using h_neg_θ_nn
      have hx_imα : ((x : ℂ) - Complex.I * (θ₀ : ℂ)).im ≤ -θ₀ := by
        simp [Complex.sub_im, Complex.mul_im]
      have h_res := hX ((x : ℂ) - Complex.I * (θ₀ : ℂ)) hx_re hx_im0 hx_imα
      have h_eq : ‖G₁ ((x : ℂ) - Complex.I * (θ₀ : ℂ)) - star L‖ = ‖F (x : ℂ) - L‖ := by
        dsimp only [G₁, G]
        have h_star_eq : star ((x : ℂ) - Complex.I * (θ₀ : ℂ)) = (x : ℂ) + Complex.I * (θ₀ : ℂ) := by
          apply Complex.ext <;> simp
        rw [h_star_eq, show (x : ℂ) + Complex.I * (θ₀ : ℂ) - Complex.I * (θ₀ : ℂ) = (x : ℂ) by ring,
          ← star_sub, norm_star]
      rw [h_eq] at h_res
      rw [dist_eq_norm]
      linarith
  have hf_rad : Tendsto (fun r : ℝ => f (r : ℂ)) (𝓝[<] 1) (𝓝 L) := by
    have h_tend_log : Tendsto (fun r : ℝ => Real.log ((1 + r) / (1 - r))) (𝓝[<] 1) atTop := by
      refine Real.tendsto_log_atTop.comp ?_
      refine Tendsto.pos_mul_atTop (C := 2) (by norm_num) ?_ ?_
      · exact (tendsto_const_nhds.add (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)).trans
          (by norm_num)
      · refine tendsto_inv_nhdsGT_zero.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have : Tendsto (fun r : ℝ => 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
            tendsto_const_nhds.sub continuousAt_id.tendsto
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact sub_pos.mpr hr
    have h_comp := h_real_L.comp h_tend_log
    refine h_comp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    dsimp only [F, Function.comp, stripToDisk]
    have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
    have h1pr : 0 < 1 + r := by linarith [hr.1]
    rw [← Complex.ofReal_exp, Real.exp_log (div_pos h1pr h1mr)]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div]
    congr 1
    rw [show (1 + r) / (1 - r) - 1 = 2 * r / (1 - r) by field_simp [h1mr.ne']; ring,
      show (1 + r) / (1 - r) + 1 = 2 / (1 - r) by field_simp [h1mr.ne']; ring]
    field_simp [h1mr.ne']
  exact lindelof_radial_to_stolz hf_diff hf_bd hf_rad hs

end LindelofComplex
