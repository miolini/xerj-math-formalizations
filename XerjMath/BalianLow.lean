/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.Basic

/-!
# The Balian-Low Theorem

We formalize the **Balian-Low Theorem** and the **Zak transform zero theorem**:
1. `BalianLow.zak_has_zero_of_continuous`: Any continuous function `Z : ℝ × ℝ → ℂ` on `[0, 1]²`
   satisfying the Zak quasi-periodicity relations `Z (t, ω + 1) = Z (t, ω)` and
   `Z (t + 1, ω) = exp (2π i ω) * Z (t, ω)` must vanish at some point in `[0, 1]²`.
2. `BalianLow.zakTransform`, `BalianLow.zakTransform_add_one_right`,
   `BalianLow.zakTransform_add_one_left`: Definition and quasi-periodicity of the Zak transform.
3. `BalianLow.balian_low_zak_continuous`: No window `g : ℝ → ℂ` with continuous Zak transform
   can satisfy `‖Zg(t, ω)‖ = 1` on `[0, 1]²` (nor generate an orthonormal Gabor system with
   uniformly summable translates).

## Main Results
- `BalianLow.zak_has_zero_of_continuous`
- `BalianLow.balian_low_zak_continuous`
- `BalianLow.balian_low_of_orthonormal_gabor`
-/

noncomputable section

namespace BalianLow

open Complex MeasureTheory Metric Set Filter
open scoped Topology

/-! ### Part 1: Any continuous Zak-quasi-periodic function has a zero on `[0, 1]²` -/

private lemma im_log_lt_pi_div_two_of_norm_sub_one_lt_half {w : ℂ} (hw : ‖w - 1‖ < 1 / 2) :
    w ≠ 0 ∧ Complex.exp (Complex.log w) = w ∧ |(Complex.log w).im| < Real.pi / 2 := by
  have hw_re : 0 < w.re := by
    have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
      simpa using Complex.abs_re_le_norm (w - 1)
    linarith [(abs_lt.mp (lt_of_le_of_lt h1 hw)).1]
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hw_re
    exact lt_irrefl 0 hw_re
  have h_slit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw_re)
  refine ⟨hw_ne, Complex.exp_log hw_ne, ?_⟩
  rw [Complex.log_im]
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)

private lemma four_log_sum_eq_zero {z₁ z₂ z₃ z₄ : ℂ}
    (h1 : ‖z₂ / z₁ - 1‖ < 1 / 2) (h2 : ‖z₃ / z₂ - 1‖ < 1 / 2)
    (h3 : ‖z₄ / z₃ - 1‖ < 1 / 2) (h4 : ‖z₁ / z₄ - 1‖ < 1 / 2) :
    Complex.log (z₂ / z₁) + Complex.log (z₃ / z₂) + Complex.log (z₄ / z₃) + Complex.log (z₁ / z₄) = 0 := by
  obtain ⟨hz12, hexp1, him1⟩ := im_log_lt_pi_div_two_of_norm_sub_one_lt_half h1
  obtain ⟨hz23, hexp2, him2⟩ := im_log_lt_pi_div_two_of_norm_sub_one_lt_half h2
  obtain ⟨hz34, hexp3, him3⟩ := im_log_lt_pi_div_two_of_norm_sub_one_lt_half h3
  obtain ⟨hz41, hexp4, him4⟩ := im_log_lt_pi_div_two_of_norm_sub_one_lt_half h4
  have hz1 : z₁ ≠ 0 := fun h => by simp [h] at hz12
  have hz2 : z₂ ≠ 0 := fun h => by simp [h] at hz12
  have hz3 : z₃ ≠ 0 := fun h => by simp [h] at hz23
  have hz4 : z₄ ≠ 0 := fun h => by simp [h] at hz34
  let S := Complex.log (z₂ / z₁) + Complex.log (z₃ / z₂) + Complex.log (z₄ / z₃) + Complex.log (z₁ / z₄)
  have h_exp : Complex.exp S = 1 := by
    simp only [S, Complex.exp_add, hexp1, hexp2, hexp3, hexp4]
    field_simp [hz1, hz2, hz3, hz4]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h_exp
  have h_im_lt : |S.im| < 2 * Real.pi := by
    have h_tri : |S.im| ≤ |((Complex.log (z₂ / z₁)).im)| + |((Complex.log (z₃ / z₂)).im)| +
        |((Complex.log (z₄ / z₃)).im)| + |((Complex.log (z₁ / z₄)).im)| := by
      simp only [S, Complex.add_im]
      linarith [abs_add_le ((Complex.log (z₂ / z₁)).im + (Complex.log (z₃ / z₂)).im + (Complex.log (z₄ / z₃)).im)
        (Complex.log (z₁ / z₄)).im,
        abs_add_le ((Complex.log (z₂ / z₁)).im + (Complex.log (z₃ / z₂)).im) (Complex.log (z₄ / z₃)).im,
        abs_add_le (Complex.log (z₂ / z₁)).im (Complex.log (z₃ / z₂)).im]
    linarith
  have hk_im : S.im = k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] using this
  rw [hk_im, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h_im_lt
  have hk_abs : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have ⟨hk1, hk2⟩ := abs_lt.mp (by exact_mod_cast hk_abs : |k| < 1)
    omega
  change S = 0
  rw [hk, hk0]
  simp

/-- **Zak transform zero theorem**: Any continuous function `Z : ℝ × ℝ → ℂ` on `[0, 1]²`
satisfying `Z (t, 1) = Z (t, 0)` for `t ∈ [0, 1]` and
`Z (1, ω) = exp (2π i ω) * Z (0, ω)` for `ω ∈ [0, 1]` must vanish at some point in `[0, 1]²`. -/
public theorem zak_has_zero_of_continuous {Z : ℝ × ℝ → ℂ}
    (hZ_cont : ContinuousOn Z (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hZ_ω : ∀ t ∈ Icc (0 : ℝ) 1, Z (t, 1) = Z (t, 0))
    (hZ_t : ∀ ω ∈ Icc (0 : ℝ) 1,
      Z (1, ω) = Complex.exp (2 * Real.pi * Complex.I * ω) * Z (0, ω)) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ ω ∈ Icc (0 : ℝ) 1, Z (t, ω) = 0 := by
  by_contra h_nonzero
  push Not at h_nonzero
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨p_min, hp_min, h_min⟩ := hK_compact.exists_isMinOn hK_ne hZ_cont.norm
  let δ : ℝ := ‖Z p_min‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (h_nonzero p_min.1 hp_min.1 p_min.2 hp_min.2)
  have h_unif := hK_compact.uniformContinuousOn_of_continuous hZ_cont
  obtain ⟨η, hη_pos, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp h_unif (δ / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / η) 5)
  have hN_ge5 : 5 ≤ N := by
    have : (5 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
    exact_mod_cast this.le
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_inv_lt : (1 : ℝ) / N < η := by
    have h1 : 2 / η < N := lt_of_le_of_lt (le_max_left _ _) hN
    have h2 : 2 < N * η := (div_lt_iff₀ hη_pos).mp h1
    rw [div_lt_iff₀ hN_pos]
    linarith
  let pt : ℕ → ℕ → ℝ × ℝ := fun i j => ((i : ℝ) / N, (j : ℝ) / N)
  have hpt_mem : ∀ i ≤ N, ∀ j ≤ N, pt i j ∈ K := fun i hi j hj =>
    ⟨⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi) hN_pos.le⟩,
     ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hN_pos.le⟩⟩
  have h_step_bd : ∀ p q, p ∈ K → q ∈ K → dist p q < η → ‖Z q / Z p - 1‖ < 1 / 2 := by
    intro p q hp hq hpq
    have hZp_ge : δ ≤ ‖Z p‖ := h_min hp
    have hZp_ne : Z p ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hZp_ge; linarith
    have h_diff : ‖Z q - Z p‖ < δ / 2 := by
      rw [← dist_eq_norm]
      exact hη_unif q hq p hp (by rw [dist_comm]; exact hpq)
    rw [div_sub_one hZp_ne, norm_div]
    calc ‖Z q - Z p‖ / ‖Z p‖ < (δ / 2) / ‖Z p‖ := div_lt_div_of_pos_right h_diff (by positivity)
      _ ≤ (δ / 2) / δ := div_le_div_of_nonneg_left (by positivity) hδ_pos hZp_ge
      _ = 1 / 2 := by field_simp
  have h_dist_h : ∀ i < N, ∀ j ≤ N, dist (pt i j) (pt (i + 1) j) < η := by
    intro i _ j _
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · dsimp only [pt]
      rw [Real.dist_eq, show (i : ℝ) / N - ((i + 1 : ℕ) : ℝ) / N = -(1 / N) by push_cast; ring,
        abs_neg, abs_of_pos (by positivity)]
      exact hN_inv_lt
    · rw [dist_self]
      exact hη_pos
  have h_dist_v : ∀ i ≤ N, ∀ j < N, dist (pt i j) (pt i (j + 1)) < η := by
    intro i _ j _
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_self]
      exact hη_pos
    · dsimp only [pt]
      rw [Real.dist_eq, show (j : ℝ) / N - ((j + 1 : ℕ) : ℝ) / N = -(1 / N) by push_cast; ring,
        abs_neg, abs_of_pos (by positivity)]
      exact hN_inv_lt
  let Δ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ := fun p q => Complex.log (Z q / Z p)
  have h_sq_zero : ∀ i < N, ∀ j < N,
      Δ (pt i j) (pt (i + 1) j) + Δ (pt (i + 1) j) (pt (i + 1) (j + 1)) -
        Δ (pt i (j + 1)) (pt (i + 1) (j + 1)) - Δ (pt i j) (pt i (j + 1)) = 0 := by
    intro i hi j hj
    have h1 := h_step_bd _ _ (hpt_mem i hi.le j hj.le) (hpt_mem (i + 1) hi j hj.le)
      (h_dist_h i hi j hj.le)
    have h2 := h_step_bd _ _ (hpt_mem (i + 1) hi j hj.le) (hpt_mem (i + 1) hi (j + 1) hj)
      (h_dist_v (i + 1) hi j hj)
    have h3 := h_step_bd _ _ (hpt_mem (i + 1) hi (j + 1) hj) (hpt_mem i hi.le (j + 1) hj)
      (by rw [dist_comm]; exact h_dist_h i hi (j + 1) hj)
    have h4 := h_step_bd _ _ (hpt_mem i hi.le (j + 1) hj) (hpt_mem i hi.le j hj.le)
      (by rw [dist_comm]; exact h_dist_v i hi.le j hj)
    have h_sum := four_log_sum_eq_zero h1 h2 h3 h4
    -- Note log (w⁻¹) = - log w when ‖w - 1‖ < 1/2 (so Im(log w) ∈ (-π/2, π/2))
    have h_inv_log : ∀ p q, p ∈ K → q ∈ K → dist p q < η → Δ q p = - Δ p q := by
      intro p q hp hq hpq
      have hpq' := h_step_bd p q hp hq hpq
      have hqp' := h_step_bd q p hq hp (by rw [dist_comm]; exact hpq)
      obtain ⟨_, hexp1, him1⟩ := im_log_lt_pi_div_two_of_norm_sub_one_lt_half hpq'
      obtain ⟨_, hexp2, him2⟩ := im_log_lt_pi_div_two_of_norm_sub_one_lt_half hqp'
      have hZp_ne : Z p ≠ 0 := fun h => h_nonzero p.1 hp.1 p.2 hp.2 h
      have hZq_ne : Z q ≠ 0 := fun h => h_nonzero q.1 hq.1 q.2 hq.2 h
      have hexp : Complex.exp (Δ q p + Δ p q) = 1 := by
        simp only [Δ, Complex.exp_add, hexp1, hexp2]
        field_simp [hZp_ne, hZq_ne]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
      have h_im : |(Δ q p + Δ p q).im| < Real.pi := by
        have h_tri := abs_add_le (Δ q p).im (Δ p q).im
        rw [← Complex.add_im] at h_tri
        linarith
      have hk_im : (Δ q p + Δ p q).im = k * (2 * Real.pi) := by
        have := congrArg Complex.im hk
        simpa [Complex.mul_im] using this
      rw [hk_im, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h_im
      have hk0 : k = 0 := by
        have h_lt : |(k : ℝ)| < 1 / 2 := by nlinarith [Real.pi_pos]
        have ⟨hk1, hk2⟩ := abs_lt.mp (by exact_mod_cast (by linarith : |(k : ℝ)| < 1) : |k| < 1)
        omega
      have h_zero : Δ q p + Δ p q = 0 := by
        rw [hk, hk0]; simp
      exact eq_neg_of_add_eq_zero_left h_zero
    have h_3' := h_inv_log (pt i (j + 1)) (pt (i + 1) (j + 1))
      (hpt_mem i hi.le (j + 1) hj) (hpt_mem (i + 1) hi (j + 1) hj) (h_dist_h i hi (j + 1) hj)
    have h_4' := h_inv_log (pt i j) (pt i (j + 1))
      (hpt_mem i hi.le j hj.le) (hpt_mem i hi.le (j + 1) hj) (h_dist_v i hi.le j hj)
    dsimp only [Δ] at h_3' h_4' h_sum ⊢
    linear_combination h_sum - h_3' - h_4'
  -- Sum h_sq_zero over i ∈ range N, j ∈ range N
  have h_tot : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (Δ (pt i j) (pt (i + 1) j) + Δ (pt (i + 1) j) (pt (i + 1) (j + 1)) -
        Δ (pt i (j + 1)) (pt (i + 1) (j + 1)) - Δ (pt i j) (pt i (j + 1))) = 0 :=
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
      h_sq_zero i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  have h_tele_h : ∀ i ∈ Finset.range N,
      ∑ j ∈ Finset.range N, (Δ (pt i j) (pt (i + 1) j) - Δ (pt i (j + 1)) (pt (i + 1) (j + 1))) =
        Δ (pt i 0) (pt (i + 1) 0) - Δ (pt i N) (pt (i + 1) N) := by
    intro i _
    have := Finset.sum_range_sub' (fun j => Δ (pt i j) (pt (i + 1) j)) N
    exact this
  have h_tele_v : ∀ j ∈ Finset.range N,
      ∑ i ∈ Finset.range N, (Δ (pt (i + 1) j) (pt (i + 1) (j + 1)) - Δ (pt i j) (pt i (j + 1))) =
        Δ (pt N j) (pt N (j + 1)) - Δ (pt 0 j) (pt 0 (j + 1)) := by
    intro j _
    exact Finset.sum_range_sub (fun i => Δ (pt i j) (pt i (j + 1))) N
  have h_bnd : (∑ i ∈ Finset.range N, (Δ (pt i 0) (pt (i + 1) 0) - Δ (pt i N) (pt (i + 1) N))) +
      (∑ j ∈ Finset.range N, (Δ (pt N j) (pt N (j + 1)) - Δ (pt 0 j) (pt 0 (j + 1)))) = 0 := by
    have h_split : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (Δ (pt i j) (pt (i + 1) j) + Δ (pt (i + 1) j) (pt (i + 1) (j + 1)) -
          Δ (pt i (j + 1)) (pt (i + 1) (j + 1)) - Δ (pt i j) (pt i (j + 1)))) =
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (Δ (pt i j) (pt (i + 1) j) - Δ (pt i (j + 1)) (pt (i + 1) (j + 1)))) +
        (∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
          (Δ (pt (i + 1) j) (pt (i + 1) (j + 1)) - Δ (pt i j) (pt i (j + 1)))) := by
      rw [Finset.sum_comm (s := Finset.range N) (t := Finset.range N)
        (f := fun j i => Δ (pt (i + 1) j) (pt (i + 1) (j + 1)) - Δ (pt i j) (pt i (j + 1)))]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h_split] at h_tot
    rw [Finset.sum_congr rfl h_tele_h, Finset.sum_congr rfl h_tele_v] at h_tot
    exact h_tot
  -- Bottom and top cancel by hZ_ω
  have h_bot_top : ∑ i ∈ Finset.range N, (Δ (pt i 0) (pt (i + 1) 0) - Δ (pt i N) (pt (i + 1) N)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ N := (Finset.mem_range.mp hi).le
    have hi1_le : i + 1 ≤ N := Finset.mem_range.mp hi
    have h1 : Z (pt i N) = Z (pt i 0) := by
      simpa [pt, div_self hN_pos.ne'] using hZ_ω ((i : ℝ) / N) (hpt_mem i hi_le 0 (Nat.zero_le N)).1
    have h2 : Z (pt (i + 1) N) = Z (pt (i + 1) 0) := by
      simpa [pt, div_self hN_pos.ne'] using hZ_ω (((i + 1 : ℕ) : ℝ) / N) (hpt_mem (i + 1) hi1_le 0 (Nat.zero_le N)).1
    simp [Δ, h1, h2]
  -- Right minus left gives 2π i
  have h_right_left : ∀ j ∈ Finset.range N,
      Δ (pt N j) (pt N (j + 1)) - Δ (pt 0 j) (pt 0 (j + 1)) =
        (2 * Real.pi * Complex.I / N) := by
    intro j hj
    have hj_le : j ≤ N := (Finset.mem_range.mp hj).le
    have hj1_le : j + 1 ≤ N := Finset.mem_range.mp hj
    have h_bd_0 := h_step_bd _ _ (hpt_mem 0 (Nat.zero_le N) j hj_le)
      (hpt_mem 0 (Nat.zero_le N) (j + 1) hj1_le) (h_dist_v 0 (Nat.zero_le N) j (Finset.mem_range.mp hj))
    have h_bd_N := h_step_bd _ _ (hpt_mem N (le_refl N) j hj_le)
      (hpt_mem N (le_refl N) (j + 1) hj1_le) (h_dist_v N (le_refl N) j (Finset.mem_range.mp hj))
    obtain ⟨_, hexp0, him0⟩ := im_log_lt_pi_div_two_of_norm_sub_one_lt_half h_bd_0
    obtain ⟨_, hexpN, himN⟩ := im_log_lt_pi_div_two_of_norm_sub_one_lt_half h_bd_N
    have hZ0j : Z (pt 0 j) ≠ 0 := by
      have hm := hpt_mem 0 (Nat.zero_le N) j hj_le
      exact h_nonzero _ hm.1 _ hm.2
    have hZ0j1 : Z (pt 0 (j + 1)) ≠ 0 := by
      have hm := hpt_mem 0 (Nat.zero_le N) (j + 1) hj1_le
      exact h_nonzero _ hm.1 _ hm.2
    have hZN_j : Z (pt N j) = Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) / N)) * Z (pt 0 j) := by
      simpa [pt, div_self hN_pos.ne'] using hZ_t ((j : ℝ) / N) (hpt_mem 0 (Nat.zero_le N) j hj_le).2
    have hZN_j1 : Z (pt N (j + 1)) =
        Complex.exp (2 * Real.pi * Complex.I * (((j + 1 : ℕ) : ℝ) / N)) * Z (pt 0 (j + 1)) := by
      simpa [pt, div_self hN_pos.ne'] using hZ_t (((j + 1 : ℕ) : ℝ) / N) (hpt_mem 0 (Nat.zero_le N) (j + 1) hj1_le).2
    have h_exp_eq : Complex.exp (Δ (pt N j) (pt N (j + 1)) - Δ (pt 0 j) (pt 0 (j + 1))) =
        Complex.exp (2 * Real.pi * Complex.I / N) := by
      rw [Complex.exp_sub, hexpN, hexp0, hZN_j, hZN_j1]
      have h_diff_exp : Complex.exp (2 * Real.pi * Complex.I * (((j + 1 : ℕ) : ℝ) / N)) /
          Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) / N)) =
          Complex.exp (2 * Real.pi * Complex.I / N) := by
        rw [← Complex.exp_sub]
        congr 1
        push_cast
        ring
      calc (Complex.exp (2 * Real.pi * Complex.I * (((j + 1 : ℕ) : ℝ) / N)) * Z (pt 0 (j + 1))) /
            (Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) / N)) * Z (pt 0 j)) /
            (Z (pt 0 (j + 1)) / Z (pt 0 j))
          = (Complex.exp (2 * Real.pi * Complex.I * (((j + 1 : ℕ) : ℝ) / N)) /
              Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) / N))) := by
            field_simp [hZ0j, hZ0j1, Complex.exp_ne_zero]
        _ = Complex.exp (2 * Real.pi * Complex.I / N) := h_diff_exp
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h_exp_eq
    have h_im_diff : |(Δ (pt N j) (pt N (j + 1)) - Δ (pt 0 j) (pt 0 (j + 1)) -
        2 * Real.pi * Complex.I / N).im| < 2 * Real.pi := by
      have h_step_im : |(2 * Real.pi * Complex.I / N : ℂ).im| = 2 * Real.pi / N := by
        simp [abs_of_pos (by positivity : 0 < 2 * Real.pi / N)]
      have h_N_le : 2 * Real.pi / N ≤ 2 * Real.pi / 5 := by
        gcongr; exact_mod_cast hN_ge5
      have h1 := norm_sub_le (Δ (pt N j) (pt N (j + 1)) - Δ (pt 0 j) (pt 0 (j + 1))).im
        (2 * Real.pi * Complex.I / N : ℂ).im
      have h2 := norm_sub_le (Δ (pt N j) (pt N (j + 1))).im (Δ (pt 0 j) (pt 0 (j + 1))).im
      simp only [Real.norm_eq_abs, Complex.sub_im] at h1 h2 ⊢
      change |(Δ (pt 0 j) (pt 0 (j + 1))).im| < Real.pi / 2 at him0
      change |(Δ (pt N j) (pt N (j + 1))).im| < Real.pi / 2 at himN
      linarith only [h1, h2, him0, himN, h_step_im, h_N_le, Real.pi_pos]
    have hk_im : (Δ (pt N j) (pt N (j + 1)) - Δ (pt 0 j) (pt 0 (j + 1)) -
        2 * Real.pi * Complex.I / N).im = k * (2 * Real.pi) := by
      have := congrArg Complex.im (sub_eq_of_eq_add' hk)
      simpa [Complex.mul_im] using this
    rw [hk_im, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h_im_diff
    have hk0 : k = 0 := by
      have h_lt : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have ⟨hk1, hk2⟩ := abs_lt.mp (by exact_mod_cast h_lt : |k| < 1)
      omega
    rw [hk, hk0, Int.cast_zero, zero_mul, add_zero]
  rw [h_bot_top, zero_add, Finset.sum_congr rfl h_right_left, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)] at h_bnd
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact this h_bnd

/-! ### Part 2: The Zak transform and Balian-Low theorem -/

/-- The **Zak transform** of a function `g : ℝ → ℂ`:
`Zg(t, ω) = ∑' k : ℤ, g (t - k) * exp (2π i k ω)`. -/
public def zakTransform (g : ℝ → ℂ) (t ω : ℝ) : ℂ :=
  ∑' k : ℤ, g (t - k) * Complex.exp (2 * Real.pi * Complex.I * k * ω)

/-- Periodicity of the Zak transform in the frequency variable `ω`. -/
public lemma zakTransform_add_one_right (g : ℝ → ℂ) (t ω : ℝ) :
    zakTransform g t (ω + 1) = zakTransform g t ω := by
  simp only [zakTransform]
  congr 1
  ext k
  congr 1
  have h_eq : 2 * ↑Real.pi * Complex.I * ↑k * ↑(ω + 1) =
      2 * ↑Real.pi * Complex.I * ↑k * ↑ω + ↑k * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Quasi-periodicity of the Zak transform in the time variable `t`. -/
public lemma zakTransform_add_one_left {g : ℝ → ℂ} {t ω : ℝ}
    (_hs : Summable fun k : ℤ => g (t - k) * Complex.exp (2 * Real.pi * Complex.I * k * ω)) :
    zakTransform g (t + 1) ω =
      Complex.exp (2 * Real.pi * Complex.I * ω) * zakTransform g t ω := by
  simp only [zakTransform]
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  have h_eq : (fun k : ℤ =>
      g (t + 1 - ↑(k + 1)) * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(k + 1) * ↑ω)) =
      fun k : ℤ =>
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑ω) *
          (g (t - ↑k) * Complex.exp (2 * ↑Real.pi * Complex.I * ↑k * ↑ω)) := by
    ext k
    push_cast
    have h1 : t + 1 - (↑k + 1) = t - ↑k := by ring
    have h2 : 2 * ↑Real.pi * Complex.I * (↑k + 1) * ↑ω =
        2 * ↑Real.pi * Complex.I * ↑ω + 2 * ↑Real.pi * Complex.I * ↑k * ↑ω := by ring
    rw [h1, h2, Complex.exp_add]
    ring
  change ∑' k : ℤ,
      g (t + 1 - ↑(k + 1)) * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(k + 1) * ↑ω) = _
  rw [h_eq, tsum_mul_left]

/-- **Balian-Low theorem (continuous Zak transform form)**: No window `g : ℝ → ℂ` with
summable, continuous Zak transform on `[0, 1]²` can satisfy `‖zakTransform g t ω‖ = 1`
everywhere on `[0, 1]²`. -/
public theorem balian_low_zak_continuous {g : ℝ → ℂ}
    (h_cont : ContinuousOn (fun p : ℝ × ℝ => zakTransform g p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h_sum : ∀ ω ∈ Icc (0 : ℝ) 1,
      Summable fun k : ℤ => g (0 - k) * Complex.exp (2 * Real.pi * Complex.I * k * ω))
    (h_norm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω ∈ Icc (0 : ℝ) 1, ‖zakTransform g t ω‖ = 1) :
    False := by
  obtain ⟨t, ht, ω, hω, h0⟩ := zak_has_zero_of_continuous h_cont
    (fun t _ => by simpa using zakTransform_add_one_right g t 0)
    (fun ω hω => by simpa using zakTransform_add_one_left (h_sum ω hω))
  have h1 := h_norm t ht ω hω
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

private lemma integral_Ioc_exp_two_pi_I (k : ℤ) :
    ∫ ω in Ioc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * k * ω) =
      if k = 0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hc : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hderiv : ∀ ω ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun ω : ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * k * ω) / (2 * Real.pi * Complex.I * k))
          (Complex.exp (2 * Real.pi * Complex.I * k * ω)) ω := by
      intro ω _
      have h1 : HasDerivAt (fun ω : ℝ => 2 * Real.pi * Complex.I * k * (ω : ℂ))
          (2 * Real.pi * Complex.I * k) ω := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul (2 * Real.pi * Complex.I * k : ℂ)
      have h2 := h1.cexp.div_const (2 * Real.pi * Complex.I * k : ℂ)
      simpa [mul_div_cancel_right₀ _ hc] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * k) = 1 := by
      simpa [mul_comm] using Complex.exp_int_mul_two_pi_mul_I k
    simp [h1]

/-- **Balian-Low theorem (Wiener amalgam / orthonormal Gabor system)**: No continuous window
`g : ℝ → ℂ` with uniformly summable translates on `[0, 1]` can generate an orthonormal Gabor
system `{x ↦ exp (2π i m x) g(x - n)}_{m, n ∈ ℤ}` in `L²(ℝ)`. -/
public theorem balian_low_of_orthonormal_gabor {g : ℝ → ℂ}
    (hg_cont : Continuous g)
    (hg_bound : ∃ c : ℤ → ℝ, Summable c ∧ ∀ k : ℤ, ∀ t ∈ Icc (0 : ℝ) 1, ‖g (t - k)‖ ≤ c k)
    (hg_ortho : ∀ m n : ℤ,
      ∫ x : ℝ, starRingEnd ℂ (g (x - n)) * (Complex.exp (2 * Real.pi * Complex.I * m * x) * g x) =
        if m = 0 ∧ n = 0 then 1 else 0) :
    False := by
  obtain ⟨c, hc_sum, hc_bd⟩ := hg_bound
  have hc_nn : ∀ k : ℤ, 0 ≤ c k := fun k =>
    le_trans (norm_nonneg _) (hc_bd k 0 ⟨le_refl 0, zero_le_one⟩)
  have h_cont : ContinuousOn (fun p : ℝ × ℝ => zakTransform g p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    refine continuousOn_tsum (u := c) (fun k => ?_) hc_sum (fun k p hp => ?_)
    · exact ((hg_cont.comp (continuous_fst.sub continuous_const)).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).continuousOn
    · have h_exp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * k * p.2)‖ = 1 := by
        rw [show (2 * Real.pi * Complex.I * k * p.2 : ℂ) = ↑(2 * Real.pi * k * p.2) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, h_exp_norm, mul_one]
      exact hc_bd k p.1 hp.1
  have h_sum : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω ∈ Icc (0 : ℝ) 1,
      Summable fun k : ℤ => g (t - k) * Complex.exp (2 * Real.pi * Complex.I * k * ω) := by
    intro t ht ω _
    refine Summable.of_norm_bounded hc_sum fun k => ?_
    have h_exp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * k * ω)‖ = 1 := by
      rw [show (2 * Real.pi * Complex.I * k * ω : ℂ) = ↑(2 * Real.pi * k * ω) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, h_exp_norm, mul_one]
    exact hc_bd k t ht
  -- Define F(t, ω) = ‖Zg(t, ω)‖^2 - 1 on [0, 1]² and compute its Fourier coefficients
  let F : ℝ × ℝ → ℂ := fun p => (‖zakTransform g p.1 p.2‖ ^ 2 : ℂ) - 1
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    ((Complex.continuous_ofReal.comp continuous_norm).pow 2).comp_continuousOn h_cont |>.sub
      continuousOn_const
  have hF_per_ω : ∀ t ∈ Icc (0 : ℝ) 1, F (t, 1) = F (t, 0) := fun t _ => by
    dsimp only [F]
    rw [show (1 : ℝ) = 0 + 1 by norm_num, zakTransform_add_one_right]
  have hF_per_t : ∀ ω ∈ Icc (0 : ℝ) 1, F (1, ω) = F (0, ω) := fun ω hω => by
    have h1 : zakTransform g (0 + 1) ω =
        Complex.exp (2 * Real.pi * Complex.I * ω) * zakTransform g 0 ω :=
      zakTransform_add_one_left (h_sum 0 ⟨le_refl 0, zero_le_one⟩ ω hω)
    have h_exp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * ω)‖ = 1 := by
      rw [show (2 * Real.pi * Complex.I * ω : ℂ) = ↑(2 * Real.pi * ω) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    dsimp only [F]
    rw [show (1 : ℝ) = 0 + 1 by norm_num, h1, norm_mul, h_exp_norm, one_mul]
  -- Fourier coefficients of F vanish for all (m, n) ∈ ℤ × ℤ
  have hF_fourier : ∀ m n : ℤ,
      ∫ t in Ioc (0 : ℝ) 1, ∫ ω in Ioc (0 : ℝ) 1,
        F (t, ω) * Complex.exp (-2 * Real.pi * Complex.I * (m * t + n * ω)) = 0 := by
    intro m n
    have h_inner : ∀ t ∈ Icc (0 : ℝ) 1,
        ∫ ω in Ioc (0 : ℝ) 1,
          (‖zakTransform g t ω‖ ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * ω) =
          ∑' k : ℤ, g (t - k) * starRingEnd ℂ (g (t - (k - n))) := by
      intro t ht
      have h_prod_sum : ∀ ω ∈ Ioc (0 : ℝ) 1,
          (‖zakTransform g t ω‖ ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * ω) =
            ∑' p : ℤ × ℤ, g (t - p.1) * starRingEnd ℂ (g (t - p.2)) *
              Complex.exp (2 * Real.pi * Complex.I * (p.1 - p.2 - n : ℤ) * ω) := by
        intro ω hω
        have hω' : ω ∈ Icc (0 : ℝ) 1 := ⟨hω.1.le, hω.2⟩
        have hs_ω := h_sum t ht ω hω'
        have hs_conj : Summable fun l : ℤ =>
            starRingEnd ℂ (g (t - l) * Complex.exp (2 * Real.pi * Complex.I * l * ω)) :=
          hs_ω.map (starRingEnd ℂ) Complex.continuous_conj
        have hs_prod : Summable fun p : ℤ × ℤ =>
            (g (t - p.1) * Complex.exp (2 * Real.pi * Complex.I * p.1 * ω)) *
              starRingEnd ℂ (g (t - p.2) * Complex.exp (2 * Real.pi * Complex.I * p.2 * ω)) := by
          refine Summable.of_norm_bounded
            (hs_ω.norm.mul_of_nonneg hs_conj.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
            fun p => ?_
          rw [norm_mul]
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, zakTransform,
          Complex.conj_tsum, hs_ω.tsum_mul_tsum hs_conj hs_prod, ← tsum_mul_right]
        congr 1; ext p
        rw [map_mul, ← Complex.exp_conj]
        have h_conj_exp : starRingEnd ℂ (2 * Real.pi * Complex.I * p.2 * ω) =
            -2 * Real.pi * Complex.I * p.2 * ω := by
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
          ring
        rw [h_conj_exp]
        have h_exp_sum : Complex.exp (2 * Real.pi * Complex.I * p.1 * ω) *
            Complex.exp (-2 * Real.pi * Complex.I * p.2 * ω) *
            Complex.exp (-2 * Real.pi * Complex.I * n * ω) =
            Complex.exp (2 * Real.pi * Complex.I * (p.1 - p.2 - n : ℤ) * ω) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        calc (g (t - p.1) * Complex.exp (2 * Real.pi * Complex.I * p.1 * ω)) *
              (starRingEnd ℂ (g (t - p.2)) * Complex.exp (-2 * Real.pi * Complex.I * p.2 * ω)) *
              Complex.exp (-2 * Real.pi * Complex.I * n * ω)
            = g (t - p.1) * starRingEnd ℂ (g (t - p.2)) *
                (Complex.exp (2 * Real.pi * Complex.I * p.1 * ω) *
                  Complex.exp (-2 * Real.pi * Complex.I * p.2 * ω) *
                  Complex.exp (-2 * Real.pi * Complex.I * n * ω)) := by ring
          _ = g (t - p.1) * starRingEnd ℂ (g (t - p.2)) *
                Complex.exp (2 * Real.pi * Complex.I * (p.1 - p.2 - n : ℤ) * ω) := by
              rw [h_exp_sum]
      have h_int_congr :
          ∫ ω in Ioc (0 : ℝ) 1,
            (‖zakTransform g t ω‖ ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * ω) =
          ∫ ω in Ioc (0 : ℝ) 1,
            ∑' p : ℤ × ℤ, g (t - p.1) * starRingEnd ℂ (g (t - p.2)) *
              Complex.exp (2 * Real.pi * Complex.I * (p.1 - p.2 - n : ℤ) * ω) :=
        setIntegral_congr_fun measurableSet_Ioc h_prod_sum
      rw [h_int_congr]
      have hc_prod : Summable fun p : ℤ × ℤ => c p.1 * c p.2 :=
        hc_sum.mul_of_nonneg hc_sum hc_nn hc_nn
      have h_swap :
          ∫ ω in Ioc (0 : ℝ) 1,
            ∑' p : ℤ × ℤ, g (t - p.1) * starRingEnd ℂ (g (t - p.2)) *
              Complex.exp (2 * Real.pi * Complex.I * (p.1 - p.2 - n : ℤ) * ω) =
          ∑' p : ℤ × ℤ,
            ∫ ω in Ioc (0 : ℝ) 1, g (t - p.1) * starRingEnd ℂ (g (t - p.2)) *
              Complex.exp (2 * Real.pi * Complex.I * (p.1 - p.2 - n : ℤ) * ω) := by
        refine MeasureTheory.integral_tsum (fun p => Continuous.aestronglyMeasurable (by fun_prop)) ?_
        have h_le : ∀ p : ℤ × ℤ,
            ∫⁻ ω in Ioc (0 : ℝ) 1,
              ‖g (t - p.1) * starRingEnd ℂ (g (t - p.2)) *
                Complex.exp (2 * Real.pi * Complex.I * (p.1 - p.2 - n : ℤ) * ω)‖ₑ ∂volume ≤
              ENNReal.ofReal (c p.1 * c p.2) := by
          intro p
          have h_pt : ∀ ω : ℝ,
              ‖g (t - p.1) * starRingEnd ℂ (g (t - p.2)) *
                Complex.exp (2 * Real.pi * Complex.I * (p.1 - p.2 - n : ℤ) * ω)‖ ≤
                c p.1 * c p.2 := by
            intro ω
            have h_en : ‖Complex.exp (2 * Real.pi * Complex.I * (p.1 - p.2 - n : ℤ) * ω)‖ = 1 := by
              rw [show (2 * Real.pi * Complex.I * (p.1 - p.2 - n : ℤ) * ω : ℂ) =
                  ↑(2 * Real.pi * (p.1 - p.2 - n : ℤ) * ω) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [norm_mul, norm_mul, h_en, mul_one, Complex.norm_conj]
            exact mul_le_mul (hc_bd p.1 t ht) (hc_bd p.2 t ht) (norm_nonneg _) (hc_nn p.1)
          calc ∫⁻ ω in Ioc (0 : ℝ) 1,
                ‖g (t - p.1) * starRingEnd ℂ (g (t - p.2)) *
                  Complex.exp (2 * Real.pi * Complex.I * (p.1 - p.2 - n : ℤ) * ω)‖ₑ ∂volume
              ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (c p.1 * c p.2) ∂volume :=
                setLIntegral_mono' measurableSet_Ioc fun ω _ => by
                  rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
                  exact ENNReal.ofReal_le_ofReal (h_pt ω)
            _ = ENNReal.ofReal (c p.1 * c p.2) := by
                simp [Real.volume_Ioc]
        have h_sum_top : (∑' p : ℤ × ℤ, ENNReal.ofReal (c p.1 * c p.2)) ≠ ⊤ := by
          have h_eq := (ENNReal.ofReal_tsum_of_nonneg
            (fun p : ℤ × ℤ => mul_nonneg (hc_nn p.1) (hc_nn p.2)) hc_prod).symm
          rw [h_eq]
          exact ENNReal.ofReal_ne_top
        exact ne_top_of_le_ne_top h_sum_top (tsum_le_tsum h_le)
      rw [h_swap]
      have h_term : ∀ p : ℤ × ℤ,
          (∫ ω in Ioc (0 : ℝ) 1, g (t - p.1) * starRingEnd ℂ (g (t - p.2)) *
            Complex.exp (2 * Real.pi * Complex.I * (p.1 - p.2 - n : ℤ) * ω)) =
          if p.2 = p.1 - n then g (t - p.1) * starRingEnd ℂ (g (t - (p.1 - n))) else 0 := by
        intro p
        rw [integral_const_mul, integral_Ioc_exp_two_pi_I]
        by_cases hp : p.2 = p.1 - n
        · have hp0 : p.1 - p.2 - n = 0 := by omega
          simp [hp]
        · have hp0 : p.1 - p.2 - n ≠ 0 := by omega
          simp [hp, hp0]
      simp_rw [h_term]
      have h_summ : Summable fun p : ℤ × ℤ =>
          if p.2 = p.1 - n then g (t - p.1) * starRingEnd ℂ (g (t - (p.1 - n))) else 0 := by
        refine Summable.of_norm_bounded hc_prod fun p => ?_
        split_ifs with hp
        · rw [hp, norm_mul, Complex.norm_conj]
          exact mul_le_mul (hc_bd p.1 t ht) (by simpa [Int.cast_sub] using hc_bd (p.1 - n) t ht)
            (norm_nonneg _) (hc_nn p.1)
        · simp; exact mul_nonneg (hc_nn p.1) (hc_nn p.2)
      rw [h_summ.tsum_prod]
      congr 1; ext k
      simp only [tsum_ite_eq]
    have h_c_shift : Summable fun k : ℤ => c k * c (k - n) := by
      have hc_shift : Summable (c ∘ (Equiv.subRight n)) :=
        (Equiv.subRight n).summable_iff.mpr hc_sum
      have h_prod : Summable fun p : ℤ × ℤ => c p.1 * (c ∘ Equiv.subRight n) p.2 :=
        hc_sum.mul_of_nonneg hc_shift hc_nn (fun k => hc_nn (k - n))
      have h_inj : Function.Injective (fun k : ℤ => (k, k)) := fun a b h => congrArg Prod.fst h
      exact h_prod.comp_injective h_inj
    have h_split :
        ∫ t in Ioc (0 : ℝ) 1, ∫ ω in Ioc (0 : ℝ) 1,
          F (t, ω) * Complex.exp (-2 * Real.pi * Complex.I * (m * t + n * ω)) =
        (∫ t in Ioc (0 : ℝ) 1,
          (∑' k : ℤ, g (t - k) * starRingEnd ℂ (g (t - (k - n)))) *
            Complex.exp (-2 * Real.pi * Complex.I * m * t)) -
        (∫ t in Ioc (0 : ℝ) 1,
          Complex.exp (-2 * Real.pi * Complex.I * m * t) *
            ∫ ω in Ioc (0 : ℝ) 1, Complex.exp (-2 * Real.pi * Complex.I * n * ω)) := by
      have h_sub_fn : ∀ t ∈ Ioc (0 : ℝ) 1,
          (∫ ω in Ioc (0 : ℝ) 1,
            F (t, ω) * Complex.exp (-2 * Real.pi * Complex.I * (m * t + n * ω))) =
          (∑' k : ℤ, g (t - k) * starRingEnd ℂ (g (t - (k - n)))) *
            Complex.exp (-2 * Real.pi * Complex.I * m * t) -
          Complex.exp (-2 * Real.pi * Complex.I * m * t) *
            ∫ ω in Ioc (0 : ℝ) 1, Complex.exp (-2 * Real.pi * Complex.I * n * ω) := by
        intro t ht
        have h_eq1 : (fun ω : ℝ => F (t, ω) * Complex.exp (-2 * Real.pi * Complex.I * (m * t + n * ω))) =
            fun ω => Complex.exp (-2 * Real.pi * Complex.I * m * t) *
              ((‖zakTransform g t ω‖ ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * ω) -
                Complex.exp (-2 * Real.pi * Complex.I * n * ω)) := by
          ext ω
          have h_e : Complex.exp (-2 * Real.pi * Complex.I * (m * t + n * ω)) =
              Complex.exp (-2 * Real.pi * Complex.I * m * t) *
                Complex.exp (-2 * Real.pi * Complex.I * n * ω) := by
            rw [← Complex.exp_add]; congr 1; ring
          rw [h_e]; dsimp only [F]; ring
        rw [h_eq1, integral_const_mul, integral_sub]
        · rw [h_inner t ⟨ht.1.le, ht.2⟩]; ring
        · exact (ContinuousOn.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2 |>.comp_continuousOn
            (h_cont.comp (continuousOn_const.prodMk continuousOn_id) fun ω hω => ⟨⟨ht.1.le, ht.2⟩, hω⟩))
            (Continuous.continuousOn (by fun_prop))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [setIntegral_congr_fun measurableSet_Ioc h_sub_fn, integral_sub]
      · refine IntegrableOn.mul_continuousOn ?_ (Continuous.continuousOn (by fun_prop)) isCompact_Icc |>.mono_set Ioc_subset_Icc_self
        have h_tsum_cont : ContinuousOn (fun t => ∑' k : ℤ, g (t - k) * starRingEnd ℂ (g (t - (k - n)))) (Icc 0 1) := by
          refine continuousOn_tsum (u := fun k => c k * c (k - n)) (fun k => ?_) h_c_shift (fun k t ht => ?_)
          · exact ((hg_cont.comp (continuous_id.sub continuous_const)).mul
              (Complex.continuous_conj.comp (hg_cont.comp (continuous_id.sub continuous_const)))).continuousOn
          · rw [norm_mul, Complex.norm_conj]
            exact mul_le_mul (hc_bd k t ht) (by simpa [Int.cast_sub] using hc_bd (k - n) t ht)
              (norm_nonneg _) (hc_nn k)
        exact h_tsum_cont.integrableOn_Icc
      · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h_rhs2 : (∫ t in Ioc (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * Complex.I * m * t) *
          ∫ ω in Ioc (0 : ℝ) 1, Complex.exp (-2 * Real.pi * Complex.I * n * ω)) =
        if m = 0 ∧ n = 0 then 1 else 0 := by
      rw [integral_mul_const]
      have hm : (∫ t in Ioc (0 : ℝ) 1, Complex.exp (-2 * Real.pi * Complex.I * m * t)) =
          if m = 0 then 1 else 0 := by
        simpa [neg_mul, Int.cast_neg] using integral_Ioc_exp_two_pi_I (-m)
      have hn : (∫ ω in Ioc (0 : ℝ) 1, Complex.exp (-2 * Real.pi * Complex.I * n * ω)) =
          if n = 0 then 1 else 0 := by
        simpa [neg_mul, Int.cast_neg] using integral_Ioc_exp_two_pi_I (-n)
      rw [hm, hn]
      split_ifs <;> simp_all
    have h_rhs1 : (∫ t in Ioc (0 : ℝ) 1,
        (∑' k : ℤ, g (t - k) * starRingEnd ℂ (g (t - (k - n)))) *
          Complex.exp (-2 * Real.pi * Complex.I * m * t)) =
        if m = 0 ∧ n = 0 then 1 else 0 := by
      have h_eq_sum : (fun t : ℝ => (∑' k : ℤ, g (t - k) * starRingEnd ℂ (g (t - (k - n)))) *
          Complex.exp (-2 * Real.pi * Complex.I * m * t)) =
          fun t => ∑' k : ℤ, g (t - k) * starRingEnd ℂ (g (t - (k - n))) *
            Complex.exp (-2 * Real.pi * Complex.I * m * t) := by
        ext t; exact tsum_mul_right.symm
      rw [h_eq_sum]
      have h_swap_t : (∫ t in Ioc (0 : ℝ) 1, ∑' k : ℤ,
          g (t - k) * starRingEnd ℂ (g (t - (k - n))) * Complex.exp (-2 * Real.pi * Complex.I * m * t)) =
          ∑' k : ℤ, ∫ t in Ioc (0 : ℝ) 1,
            g (t - k) * starRingEnd ℂ (g (t - (k - n))) * Complex.exp (-2 * Real.pi * Complex.I * m * t) := by
        refine MeasureTheory.integral_tsum (fun k => Continuous.aestronglyMeasurable (by fun_prop)) ?_
        have h_le : ∀ k : ℤ,
            ∫⁻ t in Ioc (0 : ℝ) 1,
              ‖g (t - k) * starRingEnd ℂ (g (t - (k - n))) *
                Complex.exp (-2 * Real.pi * Complex.I * m * t)‖ₑ ∂volume ≤
              ENNReal.ofReal (c k * c (k - n)) := by
          intro k
          calc ∫⁻ t in Ioc (0 : ℝ) 1,
                ‖g (t - k) * starRingEnd ℂ (g (t - (k - n))) *
                  Complex.exp (-2 * Real.pi * Complex.I * m * t)‖ₑ ∂volume
              ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (c k * c (k - n)) ∂volume := by
                refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
                rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
                apply ENNReal.ofReal_le_ofReal
                have h_em : ‖Complex.exp (-2 * Real.pi * Complex.I * m * t)‖ = 1 := by
                  rw [show (-2 * Real.pi * Complex.I * m * t : ℂ) =
                      ↑(-2 * Real.pi * m * t) * Complex.I by push_cast; ring]
                  exact Complex.norm_exp_ofReal_mul_I _
                rw [norm_mul, norm_mul, h_em, mul_one, Complex.norm_conj]
                exact mul_le_mul (hc_bd k t ⟨ht.1.le, ht.2⟩)
                  (by simpa [Int.cast_sub] using hc_bd (k - n) t ⟨ht.1.le, ht.2⟩)
                  (norm_nonneg _) (hc_nn k)
            _ = ENNReal.ofReal (c k * c (k - n)) := by simp [Real.volume_Ioc]
        have h_sum_top : (∑' k : ℤ, ENNReal.ofReal (c k * c (k - n))) ≠ ⊤ := by
          have h_eq := (ENNReal.ofReal_tsum_of_nonneg
            (fun k => mul_nonneg (hc_nn k) (hc_nn (k - n))) h_c_shift).symm
          rw [h_eq]
          exact ENNReal.ofReal_ne_top
        exact ne_top_of_le_ne_top h_sum_top (tsum_le_tsum h_le)
      rw [h_swap_t]
      let h_int : ℝ → ℂ := fun x =>
        starRingEnd ℂ (g (x - ((-n : ℤ) : ℝ))) * (Complex.exp (2 * Real.pi * Complex.I * ((-m : ℤ) : ℝ) * x) * g x)
      have h_term_eq : ∀ k : ℤ,
          (∫ t in Ioc (0 : ℝ) 1,
            g (t - k) * starRingEnd ℂ (g (t - (k - n))) * Complex.exp (-2 * Real.pi * Complex.I * m * t)) =
          ∫ x in Ioc (-k : ℝ) (1 - k), h_int x := by
        intro k
        have h_fn : (fun t : ℝ => g (t - k) * starRingEnd ℂ (g (t - (k - n))) *
            Complex.exp (-2 * Real.pi * Complex.I * m * t)) = fun t => h_int (t - k) := by
          ext t
          dsimp only [h_int]
          have h_e : Complex.exp (-2 * Real.pi * Complex.I * m * t) =
              Complex.exp (2 * Real.pi * Complex.I * ((-m : ℤ) : ℝ) * (t - k)) := by
            have h_diff : (-2 * Real.pi * Complex.I * m * t : ℂ) =
                2 * Real.pi * Complex.I * ((-m : ℤ) : ℝ) * (t - k) +
                  ((-m * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
              simp only [Complex.ofReal_intCast]
              push_cast; ring
            rw [h_diff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          have h_sub : t - (k - n : ℝ) = t - k - ((-n : ℤ) : ℝ) := by push_cast; ring
          rw [h_e, h_sub]; simp only [Complex.ofReal_sub, Complex.ofReal_intCast]; ring
        rw [h_fn, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        have h_ind : (fun t : ℝ => (Ioc (0 : ℝ) 1).indicator (fun t => h_int (t - k)) t) =
            fun t => (Ioc (-k : ℝ) (1 - k)).indicator h_int (t - k) := by
          ext t
          simp only [Set.indicator_apply, Set.mem_Ioc]
          split_ifs with h1 h2 h3 <;> try rfl
          · exfalso; exact h2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
          · exfalso; exact h1 ⟨by linarith [h3.1], by linarith [h3.2]⟩
        rw [h_ind, MeasureTheory.integral_sub_right_eq_self]
      simp_rw [h_term_eq]
      have h_disj : Pairwise fun i j : ℤ => Disjoint (Ioc (-i : ℝ) (1 - i)) (Ioc (-j : ℝ) (1 - j)) := by
        intro i j hij
        rw [Set.disjoint_left]
        intro x hi hj
        have h_int_eq : ∀ a : ℤ, x ∈ Ioc (-a : ℝ) (1 - a) → ⌊-x⌋ + 1 = a := by
          intro a ha
          have hfl : ⌊-x⌋ = a - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [ha.2], by push_cast; linarith [ha.1]⟩
          omega
        exact hij ((h_int_eq i hi).symm.trans (h_int_eq j hj))
      have h_union : (⋃ k : ℤ, Ioc (-k : ℝ) (1 - k)) = univ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
        refine ⟨⌊-x⌋ + 1, ?_⟩
        constructor <;> (push_cast; linarith [Int.floor_le (-x), Int.lt_floor_add_one (-x)])
      have h_int_univ : Integrable h_int volume := by
        have h_sum_norm : Summable fun k : ℤ => ∫ x in Ioc (-k : ℝ) (1 - k), ‖h_int x‖ := by
          refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) h_c_shift
          have h_bd : ∀ x ∈ Ioc (-k : ℝ) (1 - k), ‖h_int x‖ ≤ c k * c (k - n) := by
            intro x hx
            have ht : x + k ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
            have hx_sub : x = (x + k) - k := by ring
            have h_em : ‖Complex.exp (2 * Real.pi * Complex.I * ((-m : ℤ) : ℝ) * x)‖ = 1 := by
              rw [show (2 * Real.pi * Complex.I * ((-m : ℤ) : ℝ) * x : ℂ) =
                  ↑(2 * Real.pi * ((-m : ℤ) : ℝ) * x) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            dsimp only [h_int]
            rw [norm_mul, norm_mul, h_em, one_mul, Complex.norm_conj, mul_comm]
            have h_xn : x - ((-n : ℤ) : ℝ) = (x + k) - (k - n : ℤ) := by push_cast; ring
            rw [h_xn, hx_sub]
            exact mul_le_mul (hc_bd k (x + k) ht)
              (by simpa [Int.cast_sub] using hc_bd (k - n) (x + k) ht) (norm_nonneg _) (hc_nn k)
          calc ∫ x in Ioc (-k : ℝ) (1 - k), ‖h_int x‖
              ≤ ∫ _ in Ioc (-k : ℝ) (1 - k), c k * c (k - n) :=
                setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop) |>.mono_set Ioc_subset_Icc_self)
                  integrableOn_const measurableSet_Ioc h_bd
            _ = c k * c (k - n) := by simp
        have h_iUnion := MeasureTheory.integrableOn_iUnion_of_summable_integral_norm
          (fun k => (Continuous.integrableOn_Icc (by fun_prop) |>.mono_set Ioc_subset_Icc_self))
          h_sum_norm
        rw [← integrableOn_univ, ← h_union]
        exact h_iUnion
      rw [← MeasureTheory.integral_iUnion (fun _ => measurableSet_Ioc) h_disj h_int_univ.integrableOn,
        h_union, MeasureTheory.setIntegral_univ]
      simpa [h_int] using hg_ortho (-m) (-n)
    rw [h_split, h_rhs1, h_rhs2, sub_self]
  -- Deduce F = 0 on [0, 1]² via Stone-Weierstrass on AddCircle 1 × AddCircle 1
  have hF_zero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω ∈ Icc (0 : ℝ) 1, F (t, ω) = 0 := by
    let F_per : ℝ × ℝ → ℂ := fun p => F (Int.fract p.1, Int.fract p.2)
    have hF_per_tile : ∀ m n : ℤ, ∀ p ∈ Icc (m : ℝ) (m + 1) ×ˢ Icc (n : ℝ) (n + 1),
        F_per p = F (p.1 - m, p.2 - n) := by
      intro m n ⟨t, ω⟩ ⟨ht, hω⟩
      have h_t : F (Int.fract t, Int.fract ω) = F (t - m, Int.fract ω) := by
        rcases eq_or_lt_of_le ht.2 with ht1 | ht1
        · rw [show t = (m : ℝ) + 1 from ht1]
          have hfr : Int.fract ((m : ℝ) + 1) = 0 := by
            rw [← Int.cast_one, ← Int.cast_add, Int.fract_intCast]
          have hω_mem : Int.fract ω ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
          rw [hfr, show (m : ℝ) + 1 - m = 1 by ring, hF_per_t _ hω_mem]
        · have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨ht.1, ht1⟩
          rw [Int.fract, hfl]
      have h_ω : F (t - m, Int.fract ω) = F (t - m, ω - n) := by
        rcases eq_or_lt_of_le hω.2 with hω1 | hω1
        · rw [show ω = (n : ℝ) + 1 from hω1]
          have hfr : Int.fract ((n : ℝ) + 1) = 0 := by
            rw [← Int.cast_one, ← Int.cast_add, Int.fract_intCast]
          have ht_mem : t - m ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [hfr, show (n : ℝ) + 1 - n = 1 by ring, hF_per_ω _ ht_mem]
        · have hfl : ⌊ω⌋ = n := Int.floor_eq_iff.mpr ⟨hω.1, hω1⟩
          rw [Int.fract, hfl]
      exact h_t.trans h_ω
    have hF_per_cont : Continuous F_per := by
      rw [continuous_iff_continuousAt]
      intro ⟨t₀, ω₀⟩
      let m₀ := ⌊t₀⌋
      let n₀ := ⌊ω₀⌋
      let S_tile : Finset (ℤ × ℤ) :=
        ({m₀ - 1, m₀, m₀ + 1} : Finset ℤ) ×ˢ ({n₀ - 1, n₀, n₀ + 1} : Finset ℤ)
      let U_nbhd : Set (ℝ × ℝ) := Ioo (m₀ - 1 : ℝ) (m₀ + 2) ×ˢ Ioo (n₀ - 1 : ℝ) (n₀ + 2)
      have hU_open : IsOpen U_nbhd := isOpen_Ioo.prod isOpen_Ioo
      have hU_mem : (t₀, ω₀) ∈ U_nbhd := ⟨⟨by linarith [Int.floor_le t₀], by linarith [Int.lt_floor_add_one t₀]⟩,
        ⟨by linarith [Int.floor_le ω₀], by linarith [Int.lt_floor_add_one ω₀]⟩⟩
      let T : (ℤ × ℤ) → Set (ℝ × ℝ) := fun mn => Icc (mn.1 : ℝ) (mn.1 + 1) ×ˢ Icc (mn.2 : ℝ) (mn.2 + 1)
      have h_cover : U_nbhd ⊆ ⋃ mn ∈ S_tile, T mn := by
        intro ⟨t, ω⟩ ⟨ht, hω⟩
        simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, T, S_tile]
        have hm : ⌊t⌋ ∈ ({m₀ - 1, m₀, m₀ + 1} : Finset ℤ) := by
          have hfl1 : m₀ - 1 ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast; linarith [ht.1])
          have hfl2 : ⌊t⌋ ≤ m₀ + 1 := by
            have : (⌊t⌋ : ℝ) < (m₀ + 2 : ℝ) := lt_of_le_of_lt (Int.floor_le t) ht.2
            have : ⌊t⌋ < m₀ + 2 := by exact_mod_cast this
            omega
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have hn : ⌊ω⌋ ∈ ({n₀ - 1, n₀, n₀ + 1} : Finset ℤ) := by
          have hfl1 : n₀ - 1 ≤ ⌊ω⌋ := Int.le_floor.mpr (by push_cast; linarith [hω.1])
          have hfl2 : ⌊ω⌋ ≤ n₀ + 1 := by
            have : (⌊ω⌋ : ℝ) < (n₀ + 2 : ℝ) := lt_of_le_of_lt (Int.floor_le ω) hω.2
            have : ⌊ω⌋ < n₀ + 2 := by exact_mod_cast this
            omega
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        refine ⟨(⌊t⌋, ⌊ω⌋), ⟨by simpa using hm, by simpa using hn⟩,
          ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩,
          ⟨Int.floor_le ω, (Int.lt_floor_add_one ω).le⟩⟩
      have h_cont_union : ContinuousOn F_per (⋃ mn ∈ S_tile, T mn) := by
        have h_each : ∀ mn : ℤ × ℤ, ContinuousOn F_per (T mn) := fun mn =>
          (hF_cont.comp (Continuous.continuousOn (by fun_prop)) fun p hp =>
            ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
             ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩).congr
            (fun p hp => hF_per_tile mn.1 mn.2 p hp)
        clear h_cover
        induction S_tile using Finset.induction_on with
        | empty => simp [continuousOn_empty]
        | @insert mn S hmn ih =>
          rw [Finset.set_biUnion_insert]
          refine ContinuousOn.union_of_isClosed (h_each mn) ih
            (isClosed_Icc.prod isClosed_Icc)
            (isClosed_biUnion_finset fun k _ => isClosed_Icc.prod isClosed_Icc)
      exact (h_cont_union.mono h_cover).continuousAt (hU_open.mem_nhds hU_mem)
    let π : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
    have hF_per_periodic : ∀ p q : ℝ × ℝ, π p.1 = π q.1 → π p.2 = π q.2 → F_per p = F_per q := by
      intro p q hp hq
      rw [QuotientAddGroup.eq, neg_add_eq_sub, AddSubgroup.mem_zmultiples_iff] at hp hq
      obtain ⟨k₁, hk₁⟩ := hp
      obtain ⟨k₂, hk₂⟩ := hq
      have hk₁' : q.1 = p.1 + k₁ := by linarith [show (k₁ : ℝ) = q.1 - p.1 by simpa using hk₁]
      have hk₂' : q.2 = p.2 + k₂ := by linarith [show (k₂ : ℝ) = q.2 - p.2 by simpa using hk₂]
      have h1 : Int.fract q.1 = Int.fract p.1 := by
        rw [hk₁', Int.fract_add_intCast]
      have h2 : Int.fract q.2 = Int.fract p.2 := by
        rw [hk₂', Int.fract_add_intCast]
      simp [F_per, h1, h2]
    let F_circ_fn : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℂ := fun xy =>
      Quotient.liftOn₂ xy.1 xy.2 (fun t ω => F_per (t, ω)) (fun t₁ ω₁ t₂ ω₂ ht hω =>
        hF_per_periodic (t₁, ω₁) (t₂, ω₂) (Quotient.sound ht) (Quotient.sound hω))
    have hF_circ_cont : Continuous F_circ_fn := by
      have hq : IsOpenQuotientMap (Prod.map π π) :=
        QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk
      rw [hq.isQuotientMap.continuous_iff]
      exact hF_per_cont
    let F_circ : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), ℂ) := ⟨F_circ_fn, hF_circ_cont⟩
    let A_circ : StarSubalgebra ℂ C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), ℂ) :=
      StarAlgebra.adjoin ℂ (Set.range fun mn : ℤ × ℤ =>
        (⟨fun xy => AddCircle.fourier mn.1 xy.1 * AddCircle.fourier mn.2 xy.2,
          (AddCircle.fourier mn.1).continuous.comp continuous_fst |>.mul
            ((AddCircle.fourier mn.2).continuous.comp continuous_snd)⟩ :
          C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), ℂ)))
    have h_fourier_inj : ∀ x y : AddCircle (1 : ℝ), x ≠ y →
        AddCircle.fourier (T := (1 : ℝ)) 1 x ≠ AddCircle.fourier 1 y := by
      intro x y hne heq
      obtain ⟨t₁, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨t₂, rfl⟩ := QuotientAddGroup.mk_surjective y
      simp only [AddCircle.fourier_coe_apply, Int.cast_one, mul_one] at heq
      rw [Complex.exp_eq_exp_iff_exists_int] at heq
      obtain ⟨k, hk⟩ := heq
      have h_sub : (t₁ : ℂ) - (t₂ : ℂ) = (k : ℂ) := by
        have h_nz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        apply mul_left_cancel₀ h_nz
        simp only [Complex.ofReal_one, div_one] at hk
        calc 2 * Real.pi * Complex.I * ((t₁ : ℂ) - (t₂ : ℂ))
            = 2 * Real.pi * Complex.I * t₁ - 2 * Real.pi * Complex.I * t₂ := by ring
          _ = k * (2 * Real.pi * Complex.I) := by rw [hk]; ring
          _ = 2 * Real.pi * Complex.I * k := by ring
      have h_sub_r : t₁ - t₂ = (k : ℝ) := by exact_mod_cast h_sub
      apply hne
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨-k, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg, mul_one]
      linarith
    have hA_sep : A_circ.SeparatesPoints := by
      intro xy₁ xy₂ hne
      by_cases h1 : xy₁.1 ≠ xy₂.1
      · have h_f1 := h_fourier_inj xy₁.1 xy₂.1 h1
        let g₁ : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), ℂ) :=
          ⟨fun xy => AddCircle.fourier 1 xy.1 * AddCircle.fourier 0 xy.2,
            (AddCircle.fourier 1).continuous.comp continuous_fst |>.mul
              ((AddCircle.fourier 0).continuous.comp continuous_snd)⟩
        refine ⟨g₁, ⟨g₁, StarAlgebra.subset_adjoin ℂ _ (Set.mem_range.mpr ⟨(1, 0), rfl⟩), rfl⟩, ?_⟩
        simpa [g₁, AddCircle.fourier_zero] using h_f1
      · push Not at h1
        have h2 : xy₁.2 ≠ xy₂.2 := fun h2' => hne (Prod.ext h1 h2')
        have h_f2 := h_fourier_inj xy₁.2 xy₂.2 h2
        let g₂ : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), ℂ) :=
          ⟨fun xy => AddCircle.fourier 0 xy.1 * AddCircle.fourier 1 xy.2,
            (AddCircle.fourier 0).continuous.comp continuous_fst |>.mul
              ((AddCircle.fourier 1).continuous.comp continuous_snd)⟩
        refine ⟨g₂, ⟨g₂, StarAlgebra.subset_adjoin ℂ _ (Set.mem_range.mpr ⟨(0, 1), rfl⟩), rfl⟩, ?_⟩
        simpa [g₂, AddCircle.fourier_zero] using h_f2
    have h_dense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A_circ hA_sep
    have h_prod_int : ∀ h : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), ℂ),
        ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, F p * h (π p.1, π p.2) =
          ∫ t in Ioc (0 : ℝ) 1, ∫ ω in Ioc (0 : ℝ) 1, F (t, ω) * h (π t, π ω) := by
      intro h
      have h_int_p : IntegrableOn (fun p : ℝ × ℝ => F p * h (π p.1, π p.2))
          (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
        have h_cont_p : ContinuousOn (fun p : ℝ × ℝ => F p * h (π p.1, π p.2))
            (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
          hF_cont.mul ((h.continuous.comp ((QuotientAddGroup.continuous_mk).prodMap
            QuotientAddGroup.continuous_mk)).continuousOn)
        exact (h_cont_p.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [Measure.volume_eq_prod]
      exact MeasureTheory.setIntegral_prod _ h_int_p
    let gen : ℤ × ℤ → C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), ℂ) := fun mn =>
      ⟨fun xy => AddCircle.fourier mn.1 xy.1 * AddCircle.fourier mn.2 xy.2,
        (AddCircle.fourier mn.1).continuous.comp continuous_fst |>.mul
          ((AddCircle.fourier mn.2).continuous.comp continuous_snd)⟩
    let S_span : Submodule ℂ C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), ℂ) :=
      Submodule.span ℂ (Set.range gen)
    have h_int_f : ∀ f : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), ℂ),
        IntegrableOn (fun p : ℝ × ℝ => F p * f (π p.1, π p.2))
          (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := fun f =>
      ((hF_cont.mul ((f.continuous.comp ((QuotientAddGroup.continuous_mk).prodMap
        QuotientAddGroup.continuous_mk)).continuousOn)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have h_int_span : ∀ h ∈ S_span,
        ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, F p * h (π p.1, π p.2) = 0 := by
      intro h hh
      induction hh using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨⟨m, n⟩, rfl⟩ := hf
        rw [h_prod_int]
        have h_eq := hF_fourier (-m) (-n)
        refine Eq.trans ?_ h_eq
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ =>
          setIntegral_congr_fun measurableSet_Ioc fun ω _ => ?_
        simp only [gen, ContinuousMap.coe_mk, π, AddCircle.fourier_coe_apply]
        congr 1
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      | zero => simp
      | add f₁ f₂ _ _ ih₁ ih₂ =>
        have h_eq : (fun p : ℝ × ℝ => F p * (f₁ + f₂) (π p.1, π p.2)) =
            (fun p => F p * f₁ (π p.1, π p.2)) + (fun p => F p * f₂ (π p.1, π p.2)) := by
          ext p; simp [mul_add]
        rw [h_eq]; erw [integral_add (h_int_f f₁) (h_int_f f₂)]; rw [ih₁, ih₂, add_zero]
      | smul c f _ ih =>
        have h_eq : (fun p : ℝ × ℝ => F p * (c • f) (π p.1, π p.2)) =
            fun p => c • (F p * f (π p.1, π p.2)) := by
          ext p; simp [smul_eq_mul]; ring
        rw [h_eq, integral_smul, ih, smul_zero]
    have h_A_sub_span : ∀ h ∈ A_circ, h ∈ S_span := by
      let S_star : StarSubalgebra ℂ C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), ℂ) :=
        { S_span with
          one_mem' := Submodule.subset_span ⟨(0, 0), by ext xy; simp [gen]⟩
          algebraMap_mem' := fun r => by
            rw [Algebra.algebraMap_eq_smul_one]
            exact S_span.smul_mem r (Submodule.subset_span ⟨(0, 0), by ext xy; simp [gen]⟩)
          mul_mem' := fun {f₁ f₂} hf₁ hf₂ => by
            induction hf₁ using Submodule.span_induction generalizing f₂ with
            | mem g₁ hg₁ =>
              obtain ⟨⟨m₁, n₁⟩, rfl⟩ := hg₁
              induction hf₂ using Submodule.span_induction with
              | mem g₂ hg₂ =>
                obtain ⟨⟨m₂, n₂⟩, rfl⟩ := hg₂
                refine Submodule.subset_span ⟨(m₁ + m₂, n₁ + n₂), ?_⟩
                ext xy
                simp only [gen, ContinuousMap.coe_mk, mul_apply, AddCircle.fourier_add]
                ring
              | zero => simp
              | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact S_span.add_mem ih₁ ih₂
              | smul c _ _ ih => rw [mul_smul_comm]; exact S_span.smul_mem c ih
            | zero => simp
            | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact S_span.add_mem (ih₁ hf₂) (ih₂ hf₂)
            | smul c _ _ ih => rw [smul_mul_assoc]; exact S_span.smul_mem c (ih hf₂)
          star_mem' := fun {f} hf => by
            induction hf using Submodule.span_induction with
            | mem g hg =>
              obtain ⟨⟨m, n⟩, rfl⟩ := hg
              refine Submodule.subset_span ⟨(-m, -n), ?_⟩
              ext xy
              simp [gen]
            | zero => simp
            | add _ _ _ _ ih₁ ih₂ => rw [star_add]; exact S_span.add_mem ih₁ ih₂
            | smul c _ _ ih => rw [star_smul]; exact S_span.smul_mem (star c) ih }
      have h_le : A_circ ≤ S_star := StarAlgebra.adjoin_le fun f hf => by
        obtain ⟨mn, rfl⟩ := hf
        exact Submodule.subset_span ⟨mn, rfl⟩
      exact fun h hh => h_le hh
    have h_int_A : ∀ h ∈ A_circ,
        ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, F p * h (π p.1, π p.2) = 0 :=
      fun h hh => h_int_span h (h_A_sub_span h hh)
    have h_star_mem : star F_circ ∈ A_circ.topologicalClosure := by
      rw [h_dense]; exact StarSubalgebra.mem_top
    have h_int_FF : ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, F p * (star F_circ) (π p.1, π p.2) = 0 := by
      rw [← norm_eq_zero]
      apply le_antisymm _ (norm_nonneg _)
      apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      obtain ⟨M_F, hM_F⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF_cont
      let δ₀ : ℝ := ε / (max M_F 1 + 1)
      have hδ₀_pos : 0 < δ₀ := div_pos hε (by positivity)
      obtain ⟨h_approx, hh_mem, hh_dist⟩ := Metric.mem_closure_iff.mp h_star_mem δ₀ hδ₀_pos
      have h_approx0 : ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, F p * h_approx (π p.1, π p.2) = 0 :=
        h_int_A h_approx hh_mem
      rw [← sub_zero (∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, F p * (star F_circ) (π p.1, π p.2)),
        ← h_approx0, ← integral_sub (h_int_f (star F_circ)) (h_int_f h_approx)]
      have h_sub_fn : (fun p : ℝ × ℝ => F p * (star F_circ) (π p.1, π p.2) - F p * h_approx (π p.1, π p.2)) =
          fun p => F p * (star F_circ - h_approx) (π p.1, π p.2) := by
        ext p; simp [mul_sub]
      rw [h_sub_fn]
      calc ‖∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, F p * (star F_circ - h_approx) (π p.1, π p.2)‖
          ≤ ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, ‖F p * (star F_circ - h_approx) (π p.1, π p.2)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, M_F * δ₀ := by
            refine setIntegral_mono_on (h_int_f (star F_circ - h_approx)).norm
              (integrableOn_const (hs := by simp [Measure.volume_eq_prod]))
              (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp => ?_
            rw [norm_mul]
            have hFp : ‖F p‖ ≤ M_F := hM_F p ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩
            have hhp : ‖(star F_circ - h_approx) (π p.1, π p.2)‖ < δ₀ :=
              lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm _ _) (by simpa [dist_eq_norm] using hh_dist)
            exact mul_le_mul hFp hhp.le (norm_nonneg _) (le_trans (norm_nonneg _) hFp)
        _ = M_F * δ₀ := by
            simp [Measure.volume_eq_prod]
        _ ≤ ε := by
            dsimp only [δ₀]
            rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < max M_F 1 + 1)]
            nlinarith [le_max_left M_F 1, le_max_right M_F 1]
    have h_norm_sq_int : ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, ‖F p‖ ^ 2 = 0 := by
      have h_eq : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
          (‖F p‖ ^ 2 : ℂ) = F p * (star F_circ) (π p.1, π p.2) := by
        intro p hp
        have hp_icc : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
          ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩
        have h_tile : F_circ (π p.1, π p.2) = F p := by
          have h00 := hF_per_tile 0 0 p (by simpa using hp_icc)
          simpa [F_circ, F_circ_fn, π] using h00
        simp only [ContinuousMap.coe_star, Pi.star_apply, h_tile, RCLike.star_def,
          ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      have h_int_c : ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, (‖F p‖ ^ 2 : ℂ) = 0 := by
        rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) h_eq, h_int_FF]
      have h_re := congrArg Complex.re h_int_c
      have h_comm : Complex.re (∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, (‖F p‖ ^ 2 : ℂ)) =
          ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, ‖F p‖ ^ 2 := by
        have h_int_r : IntegrableOn (fun p : ℝ × ℝ => (‖F p‖ ^ 2 : ℂ))
            (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
          rw [integrableOn_congr_fun h_eq (measurableSet_Ioc.prod measurableSet_Ioc)]
          exact h_int_f (star F_circ)
        have h_re_eq : (fun p : ℝ × ℝ => (‖F p‖ ^ 2 : ℂ).re) = fun p => ‖F p‖ ^ 2 := by
          ext p; simp [← Complex.ofReal_pow]
        rw [← h_re_eq]
        exact (Complex.reCLM.integral_comp_comm h_int_r).symm
      rw [h_comm, Complex.zero_re] at h_re
      exact h_re
    intro t ht ω hω
    by_contra hF0
    have h_pos : 0 < ‖F (t, ω)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hF0)
    have h_cont_sq : ContinuousOn (fun p : ℝ × ℝ => ‖F p‖ ^ 2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_norm.pow 2).comp_continuousOn hF_cont
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousOn_iff.mp h_cont_sq (t, ω) ⟨ht, hω⟩
      (‖F (t, ω)‖ ^ 2 / 2) (by positivity)
    let B : Set (ℝ × ℝ) := ball (t, ω) r ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    have hB_open : IsOpen B := isOpen_ball.inter (isOpen_Ioo.prod isOpen_Ioo)
    have hB_ne : B.Nonempty := by
      have h_cl : (t, ω) ∈ closure (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
        rw [closure_prod_eq, closure_Ioo zero_ne_one]
        exact ⟨ht, hω⟩
      exact Metric.mem_closure_iff.mp h_cl r hr_pos |> fun ⟨q, hq_i, hq_d⟩ =>
        ⟨q, by rwa [mem_ball, dist_comm], hq_i⟩
    have hB_pos : 0 < volume B := hB_open.measure_pos volume hB_ne
    have hB_sub : B ⊆ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 :=
      inter_subset_right.trans (prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self)
    have hB_lt_top : volume B < ⊤ :=
      lt_of_le_of_lt (measure_mono hB_sub) (by simp [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc])
    have h_int_ge : (‖F (t, ω)‖ ^ 2 / 2) * (volume B).toReal ≤
        ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, ‖F p‖ ^ 2 := by
      have h_int_B : IntegrableOn (fun p : ℝ × ℝ => ‖F p‖ ^ 2) (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :=
        (h_cont_sq.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      have h_mono : ∫ p in B, ‖F p‖ ^ 2 ≤ ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, ‖F p‖ ^ 2 :=
        setIntegral_mono_set h_int_B (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall fun p hp => hB_sub hp)
      have h_low : (‖F (t, ω)‖ ^ 2 / 2) * (volume B).toReal ≤ ∫ p in B, ‖F p‖ ^ 2 := by
        have h_c : (‖F (t, ω)‖ ^ 2 / 2) * volume.real B = ∫ _ in B, (‖F (t, ω)‖ ^ 2 / 2) := by
          simp [smul_eq_mul, mul_comm]
        rw [Measure.real_def] at h_c
        rw [h_c]
        have h_fin : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB_lt_top⟩
        refine setIntegral_mono_on integrableOn_const
          (h_int_B.mono_set hB_sub) hB_open.measurableSet fun p hp => ?_
        have hp_icc : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
          ⟨⟨hp.2.1.1.le, hp.2.1.2.le⟩, ⟨hp.2.2.1.le, hp.2.2.2.le⟩⟩
        have hd := hr_ball p hp_icc (mem_ball.mp hp.1)
        rw [Real.dist_eq, abs_sub_lt_iff] at hd
        linarith
      exact le_trans h_low h_mono
    have h_lhs_pos : 0 < (‖F (t, ω)‖ ^ 2 / 2) * (volume B).toReal :=
      mul_pos (by positivity) (ENNReal.toReal_pos hB_pos.ne' hB_lt_top.ne)
    linarith [h_norm_sq_int, h_int_ge, h_lhs_pos]
  have h_norm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω ∈ Icc (0 : ℝ) 1, ‖zakTransform g t ω‖ = 1 := by
    intro t ht ω hω
    have h0 := hF_zero t ht ω hω
    dsimp only [F] at h0
    rw [sub_eq_zero, ← Complex.ofReal_pow, ← Complex.ofReal_one] at h0
    have h_sq : ‖zakTransform g t ω‖ ^ 2 = 1 := Complex.ofReal_injective h0
    nlinarith [norm_nonneg (zakTransform g t ω)]
  exact balian_low_zak_continuous h_cont (h_sum 0 ⟨le_refl 0, zero_le_one⟩) h_norm

end BalianLow
