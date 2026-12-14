/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Nachbin's Theorem (1D C¹ Stone-Weierstrass Theorem)

This file formalizes Nachbin's theorem on a compact interval `[a, b] ⊂ ℝ`:
if `A` is a unital subalgebra of `ℝ → ℝ` consisting of `C¹` functions on `[a, b]` that:
1. separates points of `[a, b]` (`∀ x y ∈ [a, b], x ≠ y → ∃ g ∈ A, g x ≠ g y`), and
2. has nonvanishing derivatives at every point (`∀ x ∈ [a, b], ∃ g ∈ A, deriv g x ≠ 0`),

then `A` is dense in `C¹([a, b], ℝ)` in the `C¹`-norm `sup |f - g| + sup |f' - g'|`.
-/

public section

namespace NachbinTheorem

open Filter Topology

section Smoothstep

/-- Cubic Hermite smoothstep function on `ℝ`: `0` on `(-∞, 0]`, `1` on `[1, ∞)`, and
`3 t^2 - 2 t^3` on `[0, 1]`. -/
noncomputable def smoothstep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3

/-- Derivative of `smoothstep`. -/
noncomputable def smoothstepDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 ∨ 1 ≤ t then 0 else 6 * t * (1 - t)

lemma smoothstep_nonneg (t : ℝ) : 0 ≤ smoothstep t := by
  unfold smoothstep
  split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_one
  · push Not at h1 h2
    have : 3 * t ^ 2 - 2 * t ^ 3 = t ^ 2 * (3 - 2 * t) := by ring
    rw [this]
    exact mul_nonneg (sq_nonneg _) (by linarith)

lemma smoothstep_le_one (t : ℝ) : smoothstep t ≤ 1 := by
  unfold smoothstep
  split_ifs with h1 h2
  · exact zero_le_one
  · exact le_rfl
  · push Not at h1 h2
    have : 1 - (3 * t ^ 2 - 2 * t ^ 3) = (1 - t) ^ 2 * (1 + 2 * t) := by ring
    have h_pos : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith

lemma smoothstep_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothstep t = 0 := by
  simp [smoothstep, ht]

lemma smoothstep_eq_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothstep t = 1 := by
  unfold smoothstep
  split_ifs with h1
  · linarith
  · rfl

lemma hasDerivAt_smoothstep (t : ℝ) : HasDerivAt smoothstep (smoothstepDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have h_ev : smoothstep =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      exact smoothstep_eq_zero_of_nonpos hs.le
    have hd : smoothstepDeriv t = 0 := by simp [smoothstepDeriv, ht0.le]
    rw [hd]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_ev
  · have h_left : HasDerivWithinAt smoothstep 0 (Set.Iic 0) 0 := by
      have h_eq : Set.EqOn smoothstep (fun _ => (0 : ℝ)) (Set.Iic 0) :=
        fun s hs => smoothstep_eq_zero_of_nonpos hs
      exact (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr h_eq (by simp [smoothstep])
    have h_right : HasDerivWithinAt smoothstep 0 (Set.Ici 0) 0 := by
      have h_ev : smoothstep =ᶠ[nhdsWithin 0 (Set.Ici 0)] fun s => 3 * s ^ 2 - 2 * s ^ 3 := by
        rw [EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds one_pos] with s hs_lt hs_ge
        rcases eq_or_lt_of_le hs_ge with rfl | hs_pos
        · simp [smoothstep]
        · unfold smoothstep
          split_ifs with h1 h2
          · linarith
          · linarith [Set.mem_Iio.mp hs_lt]
          · rfl
      have h_poly : HasDerivAt (fun s : ℝ => 3 * s ^ 2 - 2 * s ^ 3) 0 0 := by
        have h1 := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).sub
          ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 2)
        exact h1.congr_deriv (by norm_num)
      exact h_poly.hasDerivWithinAt.congr_of_eventuallyEq h_ev (by simp [smoothstep])
    have hd : smoothstepDeriv 0 = 0 := by simp [smoothstepDeriv]
    rw [hd]
    exact h_left.union h_right |> fun h => by
      simpa [Set.Iic_union_Ici, hasDerivWithinAt_univ] using h
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have h_ev : smoothstep =ᶠ[nhds t] fun s => 3 * s ^ 2 - 2 * s ^ 3 := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        unfold smoothstep
        split_ifs with h1 h2
        · linarith [hs.1]
        · linarith [hs.2]
        · rfl
      have hd : smoothstepDeriv t = 6 * t * (1 - t) := by
        simp [smoothstepDeriv, not_le.mpr ht0, not_le.mpr ht1]
      rw [hd]
      have h_poly : HasDerivAt (fun s : ℝ => 3 * s ^ 2 - 2 * s ^ 3) (6 * t * (1 - t)) t := by
        have h1 := ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)
        refine h1.congr_deriv ?_
        ring
      exact h_poly.congr_of_eventuallyEq h_ev
    · have h_left : HasDerivWithinAt smoothstep 0 (Set.Iic 1) 1 := by
        have h_ev : smoothstep =ᶠ[nhdsWithin 1 (Set.Iic 1)] fun s => 3 * s ^ 2 - 2 * s ^ 3 := by
          rw [EventuallyEq, eventually_nhdsWithin_iff]
          filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs_gt hs_le
          rcases eq_or_lt_of_le hs_le with rfl | hs_lt
          · unfold smoothstep; norm_num
          · unfold smoothstep
            split_ifs with h1 h2
            · linarith [Set.mem_Ioi.mp hs_gt]
            · linarith
            · rfl
        have h_poly : HasDerivAt (fun s : ℝ => 3 * s ^ 2 - 2 * s ^ 3) 0 1 := by
          have h1 := ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 3).sub
            ((hasDerivAt_pow 3 (1 : ℝ)).const_mul 2)
          refine h1.congr_deriv ?_
          ring
        exact h_poly.hasDerivWithinAt.congr_of_eventuallyEq h_ev
          (by unfold smoothstep; norm_num)
      have h_right : HasDerivWithinAt smoothstep 0 (Set.Ici 1) 1 := by
        have h_eq : Set.EqOn smoothstep (fun _ => (1 : ℝ)) (Set.Ici 1) :=
          fun s hs => smoothstep_eq_one_of_one_le hs
        exact (hasDerivWithinAt_const 1 (Set.Ici 1) (1 : ℝ)).congr h_eq
          (by unfold smoothstep; norm_num)
      have hd : smoothstepDeriv 1 = 0 := by simp [smoothstepDeriv]
      rw [hd]
      exact h_left.union h_right |> fun h => by
        simpa [Set.Iic_union_Ici, hasDerivWithinAt_univ] using h
    · have h_ev : smoothstep =ᶠ[nhds t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        exact smoothstep_eq_one_of_one_le hs.le
      have hd : smoothstepDeriv t = 0 := by simp [smoothstepDeriv, ht1.le]
      rw [hd]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq h_ev

lemma continuous_smoothstepDeriv : Continuous smoothstepDeriv := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have h_ev : smoothstepDeriv =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      simp [smoothstepDeriv, hs.le]
    exact continuousAt_const.congr h_ev.symm
  · refine ContinuousAt.congr ?_ (EventuallyEq.rfl)
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / 12), lt_min (by norm_num) (by linarith), fun s hs => ?_⟩
    have h0 : smoothstepDeriv 0 = 0 := by simp [smoothstepDeriv]
    rw [Real.dist_eq, sub_zero] at hs
    rw [Real.dist_eq, h0, sub_zero]
    have hs1 : s < 1 := by linarith [(abs_lt.mp hs).2, min_le_left (1 / 2 : ℝ) (ε / 12)]
    have hs_abs : |s| < ε / 12 := lt_of_lt_of_le hs (min_le_right _ _)
    unfold smoothstepDeriv
    split_ifs with h
    · simpa using hε
    · push Not at h
      have h1 : |6 * s * (1 - s)| ≤ 6 * |s| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_of_pos (by linarith : 0 < 1 - s)]
        nlinarith [abs_nonneg s]
      linarith
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have h_ev : smoothstepDeriv =ᶠ[nhds t] fun s => 6 * s * (1 - s) := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        simp [smoothstepDeriv, not_le.mpr hs.1, not_le.mpr hs.2]
      exact ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)).continuousAt.congr
        h_ev.symm
    · refine ContinuousAt.congr ?_ (EventuallyEq.rfl)
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (ε / 12), lt_min (by norm_num) (by linarith), fun s hs => ?_⟩
      have h1_val : smoothstepDeriv 1 = 0 := by simp [smoothstepDeriv]
      rw [Real.dist_eq] at hs
      rw [Real.dist_eq, h1_val, sub_zero]
      have hs0 : 0 < s := by linarith [(abs_lt.mp hs).1, min_le_left (1 / 2 : ℝ) (ε / 12)]
      have hs_abs : |s - 1| < ε / 12 := lt_of_lt_of_le hs (min_le_right _ _)
      unfold smoothstepDeriv
      split_ifs with h
      · simpa using hε
      · push Not at h
        have h1 : |6 * s * (1 - s)| ≤ 6 * |s - 1| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
            abs_of_pos h.1, abs_sub_comm 1 s]
          nlinarith [abs_nonneg (s - 1)]
        linarith
    · have h_ev : smoothstepDeriv =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        simp [smoothstepDeriv, hs.le]
      exact continuousAt_const.congr h_ev.symm

end Smoothstep

section Bernstein

/-- 1D Bernstein basis polynomial `C(n, ν) t^ν (1 - t)^{n - ν}`. -/
def bernsteinBasis (n ν : ℕ) (t : ℝ) : ℝ :=
  (Nat.choose n ν : ℝ) * t ^ ν * (1 - t) ^ (n - ν)

lemma bernsteinBasis_nonneg {n ν : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bernsteinBasis n ν t := by
  unfold bernsteinBasis
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _))
    (pow_nonneg (sub_nonneg.mpr ht1) _)

lemma bernsteinBasis_sum (n : ℕ) (t : ℝ) :
    ∑ ν ∈ Finset.range (n + 1), bernsteinBasis n ν t = 1 := by
  have h := (add_pow t (1 - t) n).symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun ν _ => ?_
  unfold bernsteinBasis
  ring

lemma bernsteinBasis_sum_fin (n : ℕ) (t : ℝ) :
    ∑ ν : Fin (n + 1), bernsteinBasis n ν t = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun ν => bernsteinBasis n ν t)]
  exact bernsteinBasis_sum n t

lemma bernsteinBasis_mean (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ∑ ν ∈ Finset.range (n + 1), (ν : ℝ) * bernsteinBasis n ν t = (n : ℝ) * t := by
  cases n with
  | zero => omega
  | succ m =>
    have h_split : ∑ ν ∈ Finset.range (m + 2), (ν : ℝ) * bernsteinBasis (m + 1) ν t =
        ∑ ν ∈ Finset.range (m + 1), ((ν + 1 : ℕ) : ℝ) * bernsteinBasis (m + 1) (ν + 1) t := by
      rw [Finset.sum_range_succ']
      simp
    rw [h_split]
    have h_term : ∀ ν ∈ Finset.range (m + 1),
        ((ν + 1 : ℕ) : ℝ) * bernsteinBasis (m + 1) (ν + 1) t =
          ((m + 1 : ℕ) : ℝ) * t * bernsteinBasis m ν t := by
      intro ν hν
      have hν_le : ν ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
      unfold bernsteinBasis
      have h_choose : ((ν + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (ν + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m ν : ℝ) := by
        have h := Nat.add_one_mul_choose_eq m ν
        have h' : (ν + 1) * Nat.choose (m + 1) (ν + 1) = (m + 1) * Nat.choose m ν := by linarith
        exact_mod_cast h'
      rw [mul_assoc, ← mul_assoc ((ν + 1 : ℕ) : ℝ), h_choose]
      have h_sub : m + 1 - (ν + 1) = m - ν := by omega
      rw [h_sub, pow_succ]
      ring
    rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum, bernsteinBasis_sum m t, mul_one]

lemma bernsteinBasis_second_moment (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    ∑ ν ∈ Finset.range (n + 1), (ν : ℝ) * ((ν : ℝ) - 1) * bernsteinBasis n ν t =
      (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h_split : ∑ ν ∈ Finset.range (m + 3), (ν : ℝ) * ((ν : ℝ) - 1) * bernsteinBasis (m + 2) ν t =
      ∑ ν ∈ Finset.range (m + 1),
        ((ν + 2 : ℕ) : ℝ) * (((ν + 2 : ℕ) : ℝ) - 1) * bernsteinBasis (m + 2) (ν + 2) t := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [zero_add]
    simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero]
  rw [h_split]
  have h_term : ∀ ν ∈ Finset.range (m + 1),
      ((ν + 2 : ℕ) : ℝ) * (((ν + 2 : ℕ) : ℝ) - 1) * bernsteinBasis (m + 2) (ν + 2) t =
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * t ^ 2 * bernsteinBasis m ν t := by
    intro ν hν
    unfold bernsteinBasis
    have h1 : ((ν + 2 : ℕ) : ℝ) * (Nat.choose (m + 2) (ν + 2) : ℝ) =
        ((m + 2 : ℕ) : ℝ) * (Nat.choose (m + 1) (ν + 1) : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (m + 1) (ν + 1)
      have h' : (ν + 2) * Nat.choose (m + 2) (ν + 2) = (m + 2) * Nat.choose (m + 1) (ν + 1) := by
        linarith
      exact_mod_cast h'
    have h2 : ((ν + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (ν + 1) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (Nat.choose m ν : ℝ) := by
      have h := Nat.add_one_mul_choose_eq m ν
      have h' : (ν + 1) * Nat.choose (m + 1) (ν + 1) = (m + 1) * Nat.choose m ν := by linarith
      exact_mod_cast h'
    have h_sub : m + 2 - (ν + 2) = m - ν := by omega
    have h_n1 : (((ν + 2 : ℕ) : ℝ) - 1) = ((ν + 1 : ℕ) : ℝ) := by push_cast; ring
    have h_m1 : (((m + 2 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h_sub, h_n1, h_m1]
    calc
      ((ν + 2 : ℕ) : ℝ) * ((ν + 1 : ℕ) : ℝ) *
          ((Nat.choose (m + 2) (ν + 2) : ℝ) * t ^ (ν + 2) * (1 - t) ^ (m - ν))
          = ((ν + 1 : ℕ) : ℝ) * (((ν + 2 : ℕ) : ℝ) * (Nat.choose (m + 2) (ν + 2) : ℝ)) *
              t ^ (ν + 2) * (1 - t) ^ (m - ν) := by ring
      _ = ((m + 2 : ℕ) : ℝ) * (((ν + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (ν + 1) : ℝ)) *
              t ^ (ν + 2) * (1 - t) ^ (m - ν) := by rw [h1]; ring
      _ = ((m + 2 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (Nat.choose m ν : ℝ)) *
              (t ^ ν * t ^ 2) * (1 - t) ^ (m - ν) := by rw [h2, pow_add]
      _ = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * t ^ 2 *
              ((Nat.choose m ν : ℝ) * t ^ ν * (1 - t) ^ (m - ν)) := by ring
  rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum, bernsteinBasis_sum m t, mul_one]

lemma bernsteinBasis_variance {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    ∑ ν : Fin (n + 1), ((ν : ℝ) / (n : ℝ) - t) ^ 2 * bernsteinBasis n ν t ≤
      1 / (4 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h_sum_var :
      ∑ ν ∈ Finset.range (n + 1), ((ν : ℝ) / (n : ℝ) - t) ^ 2 * bernsteinBasis n ν t =
        t * (1 - t) / (n : ℝ) := by
    have h_exp : ∀ ν : ℕ, ((ν : ℝ) / (n : ℝ) - t) ^ 2 * bernsteinBasis n ν t =
        (1 / (n : ℝ) ^ 2) * ((ν : ℝ) * ((ν : ℝ) - 1) * bernsteinBasis n ν t) +
        (1 / (n : ℝ) ^ 2 - 2 * t / (n : ℝ)) * ((ν : ℝ) * bernsteinBasis n ν t) +
        t ^ 2 * bernsteinBasis n ν t := by
      intro ν; ring
    simp_rw [h_exp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [bernsteinBasis_sum n t, bernsteinBasis_mean n hn t]
    by_cases hn2 : 2 ≤ n
    · rw [bernsteinBasis_second_moment n hn2 t]
      field_simp [hn_pos.ne']
      ring
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [Finset.sum_range_succ, bernsteinBasis]
      ring
  rw [Fin.sum_univ_eq_sum_range (fun ν => ((ν : ℝ) / (n : ℝ) - t) ^ 2 * bernsteinBasis n ν t),
    h_sum_var]
  have h_quad : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have h_div := div_le_div_of_nonneg_right h_quad hn_pos.le
  linarith [show (1 : ℝ) / 4 / (n : ℝ) = 1 / (4 * (n : ℝ)) from by ring]

lemma hasDerivAt_bernsteinBasis {n : ℕ} (hn : 1 ≤ n) {ν : ℕ} (hν : ν ≤ n) (t : ℝ) :
    HasDerivAt (fun s => bernsteinBasis n ν s)
      ((n : ℝ) * ((if ν = 0 then 0 else bernsteinBasis (n - 1) (ν - 1) t) -
        (if ν = n then 0 else bernsteinBasis (n - 1) ν t))) t := by
  unfold bernsteinBasis
  have h1 : HasDerivAt (fun s : ℝ => s ^ ν) ((ν : ℝ) * t ^ (ν - 1)) t := by
    cases ν with
    | zero => simpa using hasDerivAt_const t (1 : ℝ)
    | succ k => simpa using hasDerivAt_pow (k + 1) t
  have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (n - ν))
      (-((n - ν : ℕ) : ℝ) * (1 - t) ^ (n - ν - 1)) t := by
    cases h_diff : n - ν with
    | zero => simpa using hasDerivAt_const t (1 : ℝ)
    | succ k =>
      have h_sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      have h_p := h_sub.pow (k + 1)
      refine h_p.congr_deriv ?_
      push_cast
      ring
  refine ((h1.const_mul (Nat.choose n ν : ℝ)).mul h2).congr_deriv ?_
  cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one]
      have h_t1 : (Nat.choose (m + 1) ν : ℝ) * ((ν : ℝ) * t ^ (ν - 1)) * (1 - t) ^ (m + 1 - ν) =
          ((m + 1 : ℕ) : ℝ) * (if ν = 0 then 0 else bernsteinBasis m (ν - 1) t) := by
        cases ν with
        | zero => simp
        | succ k =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          unfold bernsteinBasis
          have h_ch : ((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) =
              ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by
            have h := Nat.add_one_mul_choose_eq m k
            have h' : (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by linarith
            exact_mod_cast h'
          have h_sub : m + 1 - (k + 1) = m - k := by omega
          rw [h_sub]
          calc
            (Nat.choose (m + 1) (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * t ^ k) * (1 - t) ^ (m - k)
                = (((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ)) * t ^ k *
                    (1 - t) ^ (m - k) := by ring
            _ = ((m + 1 : ℕ) : ℝ) * ((Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k)) := by
              rw [h_ch]; ring
      have h_t2 : (Nat.choose (m + 1) ν : ℝ) * t ^ ν *
          (-((m + 1 - ν : ℕ) : ℝ) * (1 - t) ^ (m + 1 - ν - 1)) =
          -((m + 1 : ℕ) : ℝ) * (if ν = m + 1 then 0 else bernsteinBasis m ν t) := by
        by_cases hνm : ν = m + 1
        · subst hνm; simp
        · rw [ite_eq_right hνm]
          unfold bernsteinBasis
          have hν_le_m : ν ≤ m := by omega
          have h_sub1 : m + 1 - ν - 1 = m - ν := by omega
          have h_ch : (Nat.choose (m + 1) ν : ℝ) * ((m + 1 - ν : ℕ) : ℝ) =
              ((m + 1 : ℕ) : ℝ) * (Nat.choose m ν : ℝ) := by
            have h_eq := Nat.add_one_mul_choose_eq m (m - ν)
            rw [show m - ν + 1 = m + 1 - ν by omega] at h_eq
            have hs1 : (m + 1).choose (m + 1 - ν) = (m + 1).choose ν := Nat.choose_symm (by omega)
            have hs2 : m.choose (m - ν) = m.choose ν := Nat.choose_symm hν_le_m
            rw [hs1, hs2] at h_eq
            exact_mod_cast h_eq.symm
          rw [h_sub1]
          calc
            (Nat.choose (m + 1) ν : ℝ) * t ^ ν * (-((m + 1 - ν : ℕ) : ℝ) * (1 - t) ^ (m - ν))
                = -(((Nat.choose (m + 1) ν : ℝ) * ((m + 1 - ν : ℕ) : ℝ)) * t ^ ν *
                    (1 - t) ^ (m - ν)) := by ring
            _ = -((m + 1 : ℕ) : ℝ) * ((Nat.choose m ν : ℝ) * t ^ ν * (1 - t) ^ (m - ν)) := by
              rw [h_ch]; ring
      rw [h_t1, h_t2]
      simp only [bernsteinBasis]
      ring

/-- Multivariate Bernstein polynomial of degree `n` in each variable on `[0, 1]^k`. -/
noncomputable def bernsteinPoly (k n : ℕ) (F : (Fin k → ℝ) → ℝ) (y : Fin k → ℝ) : ℝ :=
  ∑ α : Fin k → Fin (n + 1),
    F (fun i => (α i : ℝ) / (n : ℝ)) * ∏ i : Fin k, bernsteinBasis n (α i) (y i)

/-- `j`-th partial derivative of `bernsteinPoly k n F` at `y`. -/
noncomputable def partialBernstein (k n : ℕ) (F : (Fin k → ℝ) → ℝ) (j : Fin k)
    (y : Fin k → ℝ) : ℝ :=
  ∑ α : Fin k → Fin (n + 1),
    F (fun i => (α i : ℝ) / (n : ℝ)) *
      (∏ i ∈ Finset.univ.erase j, bernsteinBasis n (α i) (y i)) *
      ((n : ℝ) * ((if (α j : ℕ) = 0 then 0 else bernsteinBasis (n - 1) ((α j : ℕ) - 1) (y j)) -
        (if (α j : ℕ) = n then 0 else bernsteinBasis (n - 1) (α j : ℕ) (y j))))

lemma bernsteinPoly_mem_subalgebra (A : Subalgebra ℝ (ℝ → ℝ)) (k n : ℕ)
    (F : (Fin k → ℝ) → ℝ) (g : Fin k → ℝ → ℝ) (hg : ∀ i : Fin k, g i ∈ A) :
    (fun x => bernsteinPoly k n F (fun i => g i x)) ∈ A := by
  classical
  have h_sum : (fun x => bernsteinPoly k n F (fun i => g i x)) =
      ∑ α : Fin k → Fin (n + 1),
        (F (fun i => (α i : ℝ) / (n : ℝ))) •
          ∏ i : Fin k, ((Nat.choose n (α i) : ℝ) •
            (g i ^ (α i : ℕ) * (1 - g i) ^ (n - (α i : ℕ)))) := by
    ext x
    simp only [bernsteinPoly, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.prod_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply,
      bernsteinBasis, mul_assoc]
  rw [h_sum]
  refine A.sum_mem fun α _ => A.smul_mem (A.prod_mem fun i _ => A.smul_mem ?_ _) _
  exact A.mul_mem (A.pow_mem (hg i) _) (A.pow_mem (A.sub_mem A.one_mem (hg i)) _)

lemma hasDerivAt_bernsteinPoly_comp {k n : ℕ} (hn : 1 ≤ n) (F : (Fin k → ℝ) → ℝ)
    {g : Fin k → ℝ → ℝ} {g' : Fin k → ℝ} {x : ℝ}
    (hg : ∀ i : Fin k, HasDerivAt (g i) (g' i) x) :
    HasDerivAt (fun s => bernsteinPoly k n F (fun i => g i s))
      (∑ j : Fin k, partialBernstein k n F j (fun i => g i x) * g' j) x := by
  classical
  have h_term : ∀ α : Fin k → Fin (n + 1),
      HasDerivAt (fun s => F (fun i => (α i : ℝ) / (n : ℝ)) *
          ∏ i : Fin k, bernsteinBasis n (α i) (g i s))
        (F (fun i => (α i : ℝ) / (n : ℝ)) *
          ∑ j : Fin k,
            (∏ i ∈ Finset.univ.erase j, bernsteinBasis n (α i) (g i x)) *
            ((n : ℝ) * ((if (α j : ℕ) = 0 then 0 else bernsteinBasis (n - 1) ((α j : ℕ) - 1) (g j x)) -
              (if (α j : ℕ) = n then 0 else bernsteinBasis (n - 1) (α j : ℕ) (g j x)))) * g' j) x := by
    intro α
    have h_each : ∀ i : Fin k,
        HasDerivAt (fun s => bernsteinBasis n (α i) (g i s))
          (((n : ℝ) * ((if (α i : ℕ) = 0 then 0 else bernsteinBasis (n - 1) ((α i : ℕ) - 1) (g i x)) -
            (if (α i : ℕ) = n then 0 else bernsteinBasis (n - 1) (α i : ℕ) (g i x)))) * g' i) x :=
      fun i =>
        (((hasDerivAt_bernsteinBasis hn (Nat.lt_succ_iff.mp (α i).2)
          (g i x)).hasFDerivAt.comp x (hg i).hasFDerivAt).hasDerivAt).congr_deriv
          (by simp [mul_comm])
    have h_prod : HasDerivAt (fun s => ∏ i : Fin k, bernsteinBasis n (α i) (g i s))
        (∑ j : Fin k,
          (∏ i ∈ Finset.univ.erase j, bernsteinBasis n (α i) (g i x)) *
          ((n : ℝ) * ((if (α j : ℕ) = 0 then 0 else bernsteinBasis (n - 1) ((α j : ℕ) - 1) (g j x)) -
            (if (α j : ℕ) = n then 0 else bernsteinBasis (n - 1) (α j : ℕ) (g j x)))) * g' j) x := by
      have h_ind : ∀ (s : Finset (Fin k)),
          HasDerivAt (fun t => ∏ i ∈ s, bernsteinBasis n (α i) (g i t))
            (∑ j ∈ s,
              (∏ i ∈ s.erase j, bernsteinBasis n (α i) (g i x)) *
              ((n : ℝ) * ((if (α j : ℕ) = 0 then 0 else bernsteinBasis (n - 1) ((α j : ℕ) - 1) (g j x)) -
                (if (α j : ℕ) = n then 0 else bernsteinBasis (n - 1) (α j : ℕ) (g j x)))) * g' j) x := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using hasDerivAt_const x (1 : ℝ)
        | @insert a s ha ih =>
          simp_rw [Finset.prod_insert ha, Finset.sum_insert ha]
          refine ((h_each a).mul ih).congr_deriv ?_
          rw [Finset.erase_insert ha]
          have h_sum_er :
              (∏ i ∈ s, bernsteinBasis n (α i) (g i x)) *
                (((n : ℝ) * ((if (α a : ℕ) = 0 then 0 else bernsteinBasis (n - 1) ((α a : ℕ) - 1) (g a x)) -
                  (if (α a : ℕ) = n then 0 else bernsteinBasis (n - 1) (α a : ℕ) (g a x)))) * g' a) +
              bernsteinBasis n (α a) (g a x) *
                ∑ j ∈ s, (∏ i ∈ s.erase j, bernsteinBasis n (α i) (g i x)) *
                  ((n : ℝ) * ((if (α j : ℕ) = 0 then 0 else bernsteinBasis (n - 1) ((α j : ℕ) - 1) (g j x)) -
                    (if (α j : ℕ) = n then 0 else bernsteinBasis (n - 1) (α j : ℕ) (g j x)))) * g' j =
              (∏ i ∈ s, bernsteinBasis n (α i) (g i x)) *
                ((n : ℝ) * ((if (α a : ℕ) = 0 then 0 else bernsteinBasis (n - 1) ((α a : ℕ) - 1) (g a x)) -
                  (if (α a : ℕ) = n then 0 else bernsteinBasis (n - 1) (α a : ℕ) (g a x)))) * g' a +
              ∑ j ∈ s, (∏ i ∈ (insert a s).erase j, bernsteinBasis n (α i) (g i x)) *
                ((n : ℝ) * ((if (α j : ℕ) = 0 then 0 else bernsteinBasis (n - 1) ((α j : ℕ) - 1) (g j x)) -
                  (if (α j : ℕ) = n then 0 else bernsteinBasis (n - 1) (α j : ℕ) (g j x)))) * g' j := by
            rw [Finset.mul_sum]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun j hj => ?_
              have hja : j ≠ a := fun h => ha (h ▸ hj)
              rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (fun h => ha (Finset.erase_subset _ _ h))]
              ring
          linarith
      exact h_ind Finset.univ
    refine (h_prod.const_mul _).congr_deriv ?_
    congr 1
  have h_sum := HasDerivAt.sum (u := Finset.univ) (fun α _ => h_term α)
  have h_sum' : HasDerivAt (fun s => bernsteinPoly k n F (fun i => g i s))
      (∑ α : Fin k → Fin (n + 1),
        F (fun i => (α i : ℝ) / (n : ℝ)) *
          ∑ j : Fin k,
            (∏ i ∈ Finset.univ.erase j, bernsteinBasis n (α i) (g i x)) *
            ((n : ℝ) * ((if (α j : ℕ) = 0 then 0 else bernsteinBasis (n - 1) ((α j : ℕ) - 1) (g j x)) -
              (if (α j : ℕ) = n then 0 else bernsteinBasis (n - 1) (α j : ℕ) (g j x)))) * g' j) x := by
    convert h_sum using 1
    ext s
    simp [bernsteinPoly]
  refine h_sum'.congr_deriv ?_
  simp only [partialBernstein, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

/-- Uniform `C⁰` and `C¹` approximation of a `C¹` function `F : (Fin k → ℝ) → ℝ` on the unit
cube `[0, 1]^k` by multivariate Bernstein polynomials. -/
theorem bernsteinPoly_C1_approx {k : ℕ} (F : (Fin k → ℝ) → ℝ)
    (F' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ)
    (hF : ∀ y : Fin k → ℝ, HasFDerivAt F (F' y) y) (hF' : Continuous F')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ y ∈ Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) 1),
        |bernsteinPoly k n F y - F y| < ε ∧
        ∀ j : Fin k, |partialBernstein k n F j y - F' y (Pi.single j 1)| < ε := by
  classical
  let cube : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hcube_compact : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    exact fun y => (hF y).continuousAt
  -- Uniform continuity of `F` and each partial derivative `y ↦ F' y (Pi.single j 1)` on `cube`.
  have hF_unif : UniformContinuousOn F cube := hcube_compact.uniformContinuousOn_of_continuous hF_cont.continuousOn
  have hF'_unif : ∀ j : Fin k, UniformContinuousOn (fun y => F' y (Pi.single j 1)) cube := fun j =>
    hcube_compact.uniformContinuousOn_of_continuous
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.comp hF').continuousOn
  have hF_bdd : ∃ M : ℝ, 0 < M ∧ ∀ y ∈ cube, |F y| ≤ M := by
    obtain ⟨M, hM⟩ := (hcube_compact.image hF_cont).isBounded.subset_closedBall 0
    refine ⟨max M 1, by positivity, fun y hy => ?_⟩
    have h1 := hM (Set.mem_image_of_mem F hy)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
    exact le_trans h1 (le_max_left _ _)
  obtain ⟨M, hM_pos, hM⟩ := hF_bdd
  have hF'_bdd : ∃ M' : ℝ, 0 < M' ∧ ∀ j : Fin k, ∀ y ∈ cube, |F' y (Pi.single j 1)| ≤ M' := by
    by_cases hk : k = 0
    · refine ⟨1, one_pos, fun j => by subst hk; exact j.elim0⟩
    · have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
      have h_each : ∀ j : Fin k, ∃ Mj : ℝ, ∀ y ∈ cube, |F' y (Pi.single j 1)| ≤ Mj := by
        intro j
        have hc : Continuous (fun y => F' y (Pi.single j 1)) :=
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.comp hF'
        obtain ⟨Mj, hMj⟩ := (hcube_compact.image hc).isBounded.subset_closedBall 0
        refine ⟨Mj, fun y hy => ?_⟩
        have h1 := hMj (Set.mem_image_of_mem _ hy)
        rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      choose Mj hMj using h_each
      refine ⟨max (Finset.univ.sup' Finset.univ_nonempty Mj) 1, by positivity, fun j y hy => ?_⟩
      exact le_trans (hMj j y hy) (le_trans (Finset.le_sup' Mj (Finset.mem_univ j)) (le_max_left _ _))
  obtain ⟨M', hM'_pos, hM'⟩ := hF'_bdd
  -- Choose `δ > 0` from uniform continuity for `ε / 4`
  rw [Metric.uniformContinuousOn_iff] at hF_unif
  obtain ⟨δ₀, hδ₀, hF_δ⟩ := hF_unif (ε / 4) (by linarith)
  have h_unif_all : ∃ δ > 0, δ ≤ δ₀ ∧
      ∀ j : Fin k, ∀ y ∈ cube, ∀ z ∈ cube, dist y z < δ →
        |F' y (Pi.single j 1) - F' z (Pi.single j 1)| < ε / 4 := by
    by_cases hk : k = 0
    · refine ⟨δ₀, hδ₀, le_rfl, fun j => by subst hk; exact j.elim0⟩
    · have h_each : ∀ j : Fin k, ∃ δj > 0, ∀ y ∈ cube, ∀ z ∈ cube, dist y z < δj →
          |F' y (Pi.single j 1) - F' z (Pi.single j 1)| < ε / 4 := by
        intro j
        obtain ⟨δj, hδj, h_unif_j⟩ := (Metric.uniformContinuousOn_iff.mp (hF'_unif j)) (ε / 4) (by linarith)
        exact ⟨δj, hδj, fun y hy z hz hyz => by simpa [Real.dist_eq] using h_unif_j y hy z hz hyz⟩
      choose δj hδj_pos hδj_unif using h_each
      have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
      let δ := min δ₀ (Finset.univ.inf' Finset.univ_nonempty δj)
      have hδ_pos : 0 < δ := lt_min hδ₀ ((Finset.lt_inf'_iff _).mpr fun j _ => hδj_pos j)
      refine ⟨δ, hδ_pos, min_le_left _ _, fun j y hy z hz hyz => hδj_unif j y hy z hz ?_⟩
      exact lt_of_lt_of_le hyz (le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ j)))
  obtain ⟨δ, hδ, hδ_le, hF'_δ⟩ := h_unif_all
  -- Choose `n ≥ 2` large enough so `2 / (n - 1) < δ / 2` and Chebyshev tail `≤ ε / 4`.
  have h_n_exists : ∃ n : ℕ, 2 ≤ n ∧ 2 / ((n : ℝ) - 1) < δ / 2 ∧
      (k : ℝ) * (2 * M) / (4 * (n : ℝ) * (δ / 2) ^ 2) < ε / 4 ∧
      (k : ℝ) * (2 * M') / (4 * ((n : ℝ) - 1) * (δ / 2) ^ 2) < ε / 4 := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (by positivity : 0 < δ / 4)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt
      (by positivity : 0 < (ε / 4) * (4 * (δ / 2) ^ 2) / ((k : ℝ) * (2 * M) + 1))
    obtain ⟨N₃, hN₃⟩ := exists_nat_one_div_lt
      (by positivity : 0 < (ε / 4) * (4 * (δ / 2) ^ 2) / ((k : ℝ) * (2 * M') + 1))
    let M_n := max N₁ (max N₂ N₃)
    let n := max 2 (M_n + 2)
    have hn_ge : M_n + 2 ≤ n := le_max_right _ _
    have hN1_le : N₁ ≤ M_n := le_max_left _ _
    have hN2_le : N₂ ≤ M_n := le_trans (le_max_left _ _) (le_max_right _ _)
    have hN3_le : N₃ ≤ M_n := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨n, le_max_left _ _, ?_, ?_, ?_⟩
    · have hn1 : N₁ + 1 ≤ n - 1 := by omega
      have h_le : (1 : ℝ) / ((n : ℝ) - 1) ≤ 1 / ((N₁ : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : ((N₁ : ℝ) + 1) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
        rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
      have h_lt : 1 / ((n : ℝ) - 1) < δ / 4 := lt_of_le_of_lt h_le (by simpa [one_div] using hN₁)
      have h_two : 2 / ((n : ℝ) - 1) = 2 * (1 / ((n : ℝ) - 1)) := by ring
      linarith
    · have hn2 : N₂ + 1 ≤ n := by omega
      have h_le : (1 : ℝ) / (n : ℝ) ≤ 1 / ((N₂ : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast hn2
      have h_lt : 1 / (n : ℝ) < (ε / 4) * (4 * (δ / 2) ^ 2) / ((k : ℝ) * (2 * M) + 1) :=
        lt_of_le_of_lt h_le (by simpa [one_div] using hN₂)
      have h_den_pos : 0 < 4 * (n : ℝ) * (δ / 2) ^ 2 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast le_max_left 2 _
        positivity
      rw [div_lt_iff₀ h_den_pos]
      have h1 : (k : ℝ) * (2 * M) < (k : ℝ) * (2 * M) + 1 := by linarith
      have h2 : ((k : ℝ) * (2 * M) + 1) * (1 / (n : ℝ)) < (ε / 4) * (4 * (δ / 2) ^ 2) := by
        rwa [lt_div_iff₀ (by positivity), mul_comm] at h_lt
      calc
        (k : ℝ) * (2 * M) ≤ ((k : ℝ) * (2 * M) + 1) * (n : ℝ) * (1 / (n : ℝ)) := by
          have hn0 : (n : ℝ) ≠ 0 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast le_max_left 2 _
            linarith
          rw [mul_assoc, mul_one_div_cancel hn0, mul_one]
          linarith
        _ = ((k : ℝ) * (2 * M) + 1) * (1 / (n : ℝ)) * (n : ℝ) := by ring
        _ < (ε / 4) * (4 * (δ / 2) ^ 2) * (n : ℝ) := by
          have hn_pos : (0 : ℝ) < n := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast le_max_left 2 _
            linarith
          exact mul_lt_mul_of_pos_right h2 hn_pos
        _ = (ε / 4) * (4 * (n : ℝ) * (δ / 2) ^ 2) := by ring
    · have hn3 : N₃ + 1 ≤ n - 1 := by omega
      have h_le : (1 : ℝ) / ((n : ℝ) - 1) ≤ 1 / ((N₃ : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : ((N₃ : ℝ) + 1) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn3
        rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
      have h_lt : 1 / ((n : ℝ) - 1) < (ε / 4) * (4 * (δ / 2) ^ 2) / ((k : ℝ) * (2 * M') + 1) :=
        lt_of_le_of_lt h_le (by simpa [one_div] using hN₃)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast le_max_left 2 _
        linarith
      have h_den_pos : 0 < 4 * ((n : ℝ) - 1) * (δ / 2) ^ 2 := by positivity
      rw [div_lt_iff₀ h_den_pos]
      have h2 : ((k : ℝ) * (2 * M') + 1) * (1 / ((n : ℝ) - 1)) < (ε / 4) * (4 * (δ / 2) ^ 2) := by
        rwa [lt_div_iff₀ (by positivity), mul_comm] at h_lt
      calc
        (k : ℝ) * (2 * M') ≤ ((k : ℝ) * (2 * M') + 1) * ((n : ℝ) - 1) * (1 / ((n : ℝ) - 1)) := by
          rw [mul_assoc, mul_one_div_cancel hn1_pos.ne', mul_one]
          linarith
        _ = ((k : ℝ) * (2 * M') + 1) * (1 / ((n : ℝ) - 1)) * ((n : ℝ) - 1) := by ring
        _ < (ε / 4) * (4 * (δ / 2) ^ 2) * ((n : ℝ) - 1) :=
          mul_lt_mul_of_pos_right h2 hn1_pos
        _ = (ε / 4) * (4 * ((n : ℝ) - 1) * (δ / 2) ^ 2) := by ring
  obtain ⟨n, hn2, h_inv_n, h_cheb_0, h_cheb_1⟩ := h_n_exists
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  refine ⟨n, hn1, fun y hy => ?_⟩
  have hy_mem : ∀ i : Fin k, 0 ≤ y i ∧ y i ≤ 1 := fun i => hy i (Set.mem_univ i)
  have h_prod_sum : (∑ α : Fin k → Fin (n + 1), ∏ i : Fin k, bernsteinBasis n (α i) (y i)) = 1 := by
    rw [← Fintype.prod_sum (fun i (ν : Fin (n + 1)) => bernsteinBasis n ν (y i))]
    simp [bernsteinBasis_sum_fin]
  have h_prod_nonneg : ∀ α : Fin k → Fin (n + 1),
      0 ≤ ∏ i : Fin k, bernsteinBasis n (α i) (y i) := fun α =>
    Finset.prod_nonneg fun i _ => bernsteinBasis_nonneg (hy_mem i).1 (hy_mem i).2
  have h_pt_cube : ∀ α : Fin k → Fin (n + 1),
      (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) ∈ cube := by
    intro α i _
    refine ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, div_le_one_of_le₀ ?_ hn_pos.le⟩
    exact_mod_cast Nat.lt_succ_iff.mp (α i).2
  have h_cheb_coord : ∀ j : Fin k,
      ∑ α : Fin k → Fin (n + 1),
        (((α j : ℕ) : ℝ) / (n : ℝ) - y j) ^ 2 * ∏ i : Fin k, bernsteinBasis n (α i) (y i) ≤
          1 / (4 * (n : ℝ)) := by
    intro j
    let f_var : Fin k → Fin (n + 1) → ℝ := fun i ν =>
      if i = j then (((ν : ℕ) : ℝ) / (n : ℝ) - y j) ^ 2 * bernsteinBasis n ν (y j)
      else bernsteinBasis n ν (y i)
    have h_eq : (∑ α : Fin k → Fin (n + 1),
          (((α j : ℕ) : ℝ) / (n : ℝ) - y j) ^ 2 * ∏ i : Fin k, bernsteinBasis n (α i) (y i)) =
        ∑ α : Fin k → Fin (n + 1), ∏ i : Fin k, f_var i (α i) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => f_var i (α i)) (Finset.mem_univ j)]
      have h_fj : f_var j (α j) =
          (((α j : ℕ) : ℝ) / (n : ℝ) - y j) ^ 2 * bernsteinBasis n (α j) (y j) := by
        simp [f_var]
      rw [h_fj, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [f_var, hij]
    rw [h_eq, ← Fintype.prod_sum f_var]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have h_j_sum : (∑ ν : Fin (n + 1), f_var j ν) ≤ 1 / (4 * (n : ℝ)) := by
      simpa [f_var] using bernsteinBasis_variance hn1 (hy_mem j).1 (hy_mem j).2
    have h_other : (∏ i ∈ Finset.univ.erase j, ∑ ν : Fin (n + 1), f_var i ν) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [f_var, hij, bernsteinBasis_sum_fin]
    rw [h_other, mul_one]
    exact h_j_sum
  constructor
  · -- `C⁰` bound
    have h_diff : bernsteinPoly k n F y - F y =
        ∑ α : Fin k → Fin (n + 1),
          (F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y) *
            ∏ i : Fin k, bernsteinBasis n (α i) (y i) := by
      calc
        bernsteinPoly k n F y - F y
            = (∑ α : Fin k → Fin (n + 1),
                F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) * ∏ i : Fin k, bernsteinBasis n (α i) (y i)) -
              F y * ∑ α : Fin k → Fin (n + 1), ∏ i : Fin k, bernsteinBasis n (α i) (y i) := by
          rw [bernsteinPoly, h_prod_sum, mul_one]
        _ = ∑ α : Fin k → Fin (n + 1),
              (F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y) *
                ∏ i : Fin k, bernsteinBasis n (α i) (y i) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          ring
    rw [h_diff]
    have h_abs : |∑ α : Fin k → Fin (n + 1),
          (F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y) *
            ∏ i : Fin k, bernsteinBasis n (α i) (y i)| ≤
        ∑ α : Fin k → Fin (n + 1),
          |F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y| *
            ∏ i : Fin k, bernsteinBasis n (α i) (y i) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [abs_mul, abs_of_nonneg (h_prod_nonneg α)]
    let good : Finset (Fin k → Fin (n + 1)) :=
      Finset.univ.filter fun α => ∀ i : Fin k, |((α i : ℕ) : ℝ) / (n : ℝ) - y i| < δ / 2
    have h_split : (∑ α : Fin k → Fin (n + 1),
          |F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y| *
            ∏ i : Fin k, bernsteinBasis n (α i) (y i)) =
        (∑ α ∈ good, |F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y| *
            ∏ i : Fin k, bernsteinBasis n (α i) (y i)) +
        (∑ α ∈ Finset.univ \ good, |F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y| *
            ∏ i : Fin k, bernsteinBasis n (α i) (y i)) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ good), add_comm]
    have h_good_bd : (∑ α ∈ good, |F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y| *
          ∏ i : Fin k, bernsteinBasis n (α i) (y i)) ≤ ε / 4 := by
      have h_each : ∀ α ∈ good, |F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y| ≤ ε / 4 := by
        intro α hα
        have h_dist : dist (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) y < δ₀ := by
          rw [dist_pi_lt_iff hδ₀]
          intro i
          rw [Real.dist_eq]
          have h_lt := (Finset.mem_filter.mp hα).2 i
          linarith [hδ_le]
        exact le_of_lt (by simpa [Real.dist_eq] using hF_δ _ (h_pt_cube α) y hy h_dist)
      calc
        ∑ α ∈ good, |F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y| *
              ∏ i : Fin k, bernsteinBasis n (α i) (y i)
            ≤ ∑ α ∈ good, (ε / 4) * ∏ i : Fin k, bernsteinBasis n (α i) (y i) :=
          Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_right (h_each α hα) (h_prod_nonneg α)
        _ ≤ ∑ α : Fin k → Fin (n + 1), (ε / 4) * ∏ i : Fin k, bernsteinBasis n (α i) (y i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun α _ _ =>
            mul_nonneg (by linarith) (h_prod_nonneg α)
        _ = ε / 4 := by rw [← Finset.mul_sum, h_prod_sum, mul_one]
    have h_bad_bd : (∑ α ∈ Finset.univ \ good, |F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y| *
          ∏ i : Fin k, bernsteinBasis n (α i) (y i)) < ε / 4 := by
      have h_each : ∀ α ∈ Finset.univ \ good,
          |F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y| *
            ∏ i : Fin k, bernsteinBasis n (α i) (y i) ≤
          (2 * M) * ∑ j : Fin k,
            ((((α j : ℕ) : ℝ) / (n : ℝ) - y j) ^ 2 / (δ / 2) ^ 2) *
              ∏ i : Fin k, bernsteinBasis n (α i) (y i) := by
        intro α hα
        have h_not_good : ¬(∀ i : Fin k, |((α i : ℕ) : ℝ) / (n : ℝ) - y i| < δ / 2) :=
          fun h => (Finset.mem_sdiff.mp hα).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        push Not at h_not_good
        obtain ⟨j₀, hj₀⟩ := h_not_good
        have h_one_le : (1 : ℝ) ≤ ∑ j : Fin k, (((α j : ℕ) : ℝ) / (n : ℝ) - y j) ^ 2 / (δ / 2) ^ 2 := by
          have h_j0 : 1 ≤ (((α j₀ : ℕ) : ℝ) / (n : ℝ) - y j₀) ^ 2 / (δ / 2) ^ 2 := by
            rw [one_le_div (by positivity)]
            have h_sq : (δ / 2) ^ 2 ≤ (((α j₀ : ℕ) : ℝ) / (n : ℝ) - y j₀) ^ 2 := by
              nlinarith [hj₀, abs_nonneg (((α j₀ : ℕ) : ℝ) / (n : ℝ) - y j₀),
                sq_abs (((α j₀ : ℕ) : ℝ) / (n : ℝ) - y j₀)]
            exact h_sq
          exact le_trans h_j0 (Finset.single_le_sum
            (f := fun j => (((α j : ℕ) : ℝ) / (n : ℝ) - y j) ^ 2 / (δ / 2) ^ 2)
            (fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j₀))
        have h_F_diff : |F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y| ≤ 2 * M := by
          have h1 := hM _ (h_pt_cube α)
          have h2 := hM y hy
          exact le_trans (abs_sub _ _) (by linarith)
        calc
          |F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y| *
                ∏ i : Fin k, bernsteinBasis n (α i) (y i)
              ≤ (2 * M) * ∏ i : Fin k, bernsteinBasis n (α i) (y i) :=
            mul_le_mul_of_nonneg_right h_F_diff (h_prod_nonneg α)
          _ ≤ (2 * M) * (∑ j : Fin k, ((((α j : ℕ) : ℝ) / (n : ℝ) - y j) ^ 2 / (δ / 2) ^ 2)) *
                ∏ i : Fin k, bernsteinBasis n (α i) (y i) := by
            rw [mul_assoc (2 * M) _ (∏ i : Fin k, _)]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (h_prod_nonneg α) h_one_le)
              (by linarith [hM_pos] : 0 ≤ 2 * M)
          _ = (2 * M) * ∑ j : Fin k,
                ((((α j : ℕ) : ℝ) / (n : ℝ) - y j) ^ 2 / (δ / 2) ^ 2) *
                  ∏ i : Fin k, bernsteinBasis n (α i) (y i) := by
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ α ∈ Finset.univ \ good, |F (fun i => ((α i : ℕ) : ℝ) / (n : ℝ)) - F y| *
              ∏ i : Fin k, bernsteinBasis n (α i) (y i)
            ≤ ∑ α ∈ Finset.univ \ good, (2 * M) * ∑ j : Fin k,
                ((((α j : ℕ) : ℝ) / (n : ℝ) - y j) ^ 2 / (δ / 2) ^ 2) *
                  ∏ i : Fin k, bernsteinBasis n (α i) (y i) := Finset.sum_le_sum h_each
        _ ≤ ∑ α : Fin k → Fin (n + 1), (2 * M) * ∑ j : Fin k,
                ((((α j : ℕ) : ℝ) / (n : ℝ) - y j) ^ 2 / (δ / 2) ^ 2) *
                  ∏ i : Fin k, bernsteinBasis n (α i) (y i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun α _ _ => by
            refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
              mul_nonneg (by positivity) (h_prod_nonneg α))
        _ = (2 * M) * ∑ j : Fin k, (∑ α : Fin k → Fin (n + 1),
                (((α j : ℕ) : ℝ) / (n : ℝ) - y j) ^ 2 *
                  ∏ i : Fin k, bernsteinBasis n (α i) (y i)) / (δ / 2) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [div_eq_mul_inv]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            ring
        _ ≤ (2 * M) * ∑ j : Fin k, (1 / (4 * (n : ℝ))) / (δ / 2) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
            exact div_le_div_of_nonneg_right (h_cheb_coord j) (by positivity)
        _ = (k : ℝ) * (2 * M) / (4 * (n : ℝ) * (δ / 2) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ < ε / 4 := h_cheb_0
    linarith
  · -- `C¹` partial derivative bound
    intro j
    let e_split : (Fin k → Fin (n + 1)) ≃ Fin (n + 1) × ({i : Fin k // i ≠ j} → Fin (n + 1)) :=
      { toFun := fun α => (α j, fun i => α i.1)
        invFun := fun p i => if h : i = j then p.1 else p.2 ⟨i, h⟩
        left_inv := fun α => by ext i; dsimp only; split_ifs with h <;> simp [h]
        right_inv := fun p => by
          ext x
          · simp
          · simp [x.2] }
    have h_partial_eq : partialBernstein k n F j y =
        ∑ β : {i : Fin k // i ≠ j} → Fin (n + 1),
          (∏ i : {i : Fin k // i ≠ j}, bernsteinBasis n (β i) (y i.1)) *
            ∑ ν : Fin (n + 1),
              F (fun i => if h : i = j then ((ν : ℕ) : ℝ) / (n : ℝ)
                else ((β ⟨i, h⟩ : ℕ) : ℝ) / (n : ℝ)) *
                ((n : ℝ) * ((if (ν : ℕ) = 0 then 0 else bernsteinBasis (n - 1) ((ν : ℕ) - 1) (y j)) -
                  (if (ν : ℕ) = n then 0 else bernsteinBasis (n - 1) (ν : ℕ) (y j)))) := by
      rw [partialBernstein]
      trans ∑ p : Fin (n + 1) × ({i : Fin k // i ≠ j} → Fin (n + 1)),
          F (fun i => if h : i = j then ((p.1 : ℕ) : ℝ) / (n : ℝ)
              else ((p.2 ⟨i, h⟩ : ℕ) : ℝ) / (n : ℝ)) *
            (∏ i : {i : Fin k // i ≠ j}, bernsteinBasis n (p.2 i) (y i.1)) *
            ((n : ℝ) * ((if (p.1 : ℕ) = 0 then 0 else bernsteinBasis (n - 1) ((p.1 : ℕ) - 1) (y j)) -
              (if (p.1 : ℕ) = n then 0 else bernsteinBasis (n - 1) (p.1 : ℕ) (y j))))
      · refine Fintype.sum_equiv e_split _ _ fun α => ?_
        simp only [e_split, Equiv.coe_fn_mk]
        congr 2
        · congr 1; ext i; split_ifs with h <;> simp [h]
        · rw [← Finset.prod_subtype (Finset.univ.erase j) (fun _ => by simp)
            (fun i => bernsteinBasis n (α i) (y i))]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        ring
    have h_telescope : ∀ (G : ℝ → ℝ),
        (∑ ν : Fin (n + 1),
          G (((ν : ℕ) : ℝ) / (n : ℝ)) *
            ((n : ℝ) * ((if (ν : ℕ) = 0 then 0 else bernsteinBasis (n - 1) ((ν : ℕ) - 1) (y j)) -
              (if (ν : ℕ) = n then 0 else bernsteinBasis (n - 1) (ν : ℕ) (y j))))) =
        ∑ ν : Fin n,
          ((n : ℝ) * (G ((((ν : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)) - G (((ν : ℕ) : ℝ) / (n : ℝ)))) *
            bernsteinBasis (n - 1) ν (y j) := by
      intro G
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h_s1 :
          (∑ ν : Fin (n + 1), G (((ν : ℕ) : ℝ) / (n : ℝ)) *
              ((n : ℝ) * if (ν : ℕ) = 0 then 0 else bernsteinBasis (n - 1) ((ν : ℕ) - 1) (y j))) =
          ∑ ν : Fin n, (n : ℝ) * G ((((ν : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)) *
              bernsteinBasis (n - 1) ν (y j) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, mul_zero, zero_add, Fin.val_succ,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun ν _ => ?_
        ring
      have h_s2 :
          (∑ ν : Fin (n + 1), G (((ν : ℕ) : ℝ) / (n : ℝ)) *
              ((n : ℝ) * if (ν : ℕ) = n then 0 else bernsteinBasis (n - 1) (ν : ℕ) (y j))) =
          ∑ ν : Fin n, (n : ℝ) * G (((ν : ℕ) : ℝ) / (n : ℝ)) *
              bernsteinBasis (n - 1) ν (y j) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, ↓reduceIte, mul_zero, add_zero, Fin.val_castSucc]
        refine Finset.sum_congr rfl fun ν _ => ?_
        simp only [ν.isLt.ne, ↓reduceIte]
        ring
      rw [h_s1, h_s2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      ring
    -- Apply MVT on each `(β, ν)` to replace the finite difference with `F' z (Pi.single j 1)`.
    have h_mvt : ∀ (β : {i : Fin k // i ≠ j} → Fin (n + 1)) (ν : Fin n),
        ∃ z ∈ cube, dist z (fun i => if h : i = j then ((ν : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
            else ((β ⟨i, h⟩ : ℕ) : ℝ) / (n : ℝ)) ≤ 2 / ((n : ℝ) - 1) ∧
          (n : ℝ) *
            (F (fun i => if h : i = j then (((ν : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)
              else ((β ⟨i, h⟩ : ℕ) : ℝ) / (n : ℝ)) -
             F (fun i => if h : i = j then ((ν : ℕ) : ℝ) / (n : ℝ)
              else ((β ⟨i, h⟩ : ℕ) : ℝ) / (n : ℝ))) =
          F' z (Pi.single j 1) := by
      intro β ν
      let base : Fin k → ℝ := fun i => if h : i = j then 0 else ((β ⟨i, h⟩ : ℕ) : ℝ) / (n : ℝ)
      let G : ℝ → ℝ := fun t => F (Function.update base j t)
      have hG_deriv : ∀ t : ℝ, HasDerivAt G (F' (Function.update base j t) (Pi.single j 1)) t := by
        intro t
        have h_upd : HasDerivAt (fun s => Function.update base j s) (Pi.single j 1) t := by
          have h1 : HasDerivAt (fun s : ℝ => base + s • (Pi.single j 1 : Fin k → ℝ))
              (0 + (1 : ℝ) • (Pi.single j 1 : Fin k → ℝ)) t :=
            (hasDerivAt_const t base).add ((hasDerivAt_id' t).smul_const (Pi.single j 1 : Fin k → ℝ))
          refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv (by simp)
          ext i; by_cases hij : i = j <;> simp [Function.update, base, hij]
        exact ((hF (Function.update base j t)).comp t h_upd.hasFDerivAt).hasDerivAt.congr_deriv
          (by simp)
      let t₀ : ℝ := ((ν : ℕ) : ℝ) / (n : ℝ)
      let t₁ : ℝ := (((ν : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)
      have ht01 : t₀ < t₁ := by
        apply div_lt_div_of_pos_right _ hn_pos
        exact_mod_cast Nat.lt_succ_self (ν : ℕ)
      obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_hasDerivAt_eq_slope G (fun t => F' (Function.update base j t) (Pi.single j 1))
        ht01 (fun t _ => (hG_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => hG_deriv t)
      have h_slope : (G t₁ - G t₀) / (t₁ - t₀) = (n : ℝ) * (G t₁ - G t₀) := by
        have h_diff_t : t₁ - t₀ = 1 / (n : ℝ) := by
          dsimp only [t₀, t₁]
          push_cast
          field_simp [hn_pos.ne']
          ring
        rw [h_diff_t, one_div, div_inv_eq_mul, mul_comm]
      have h_G_val : ∀ s : ℝ, Function.update base j s =
          fun i => if h : i = j then s else ((β ⟨i, h⟩ : ℕ) : ℝ) / (n : ℝ) := by
        intro s; ext i; by_cases hij : i = j <;> simp [Function.update, base, hij]
      refine ⟨Function.update base j θ, ?_, ?_, ?_⟩
      · intro i _
        rw [h_G_val θ]
        dsimp only
        split_ifs with hij
        · exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hn_pos.le) hθ_mem.1.le,
            le_trans hθ_mem.2.le (div_le_one_of_le₀ (by exact_mod_cast ν.isLt) hn_pos.le)⟩
        · exact ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
            div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp (β ⟨i, hij⟩).2) hn_pos.le⟩
      · rw [dist_pi_le_iff (by positivity)]
        intro i
        rw [h_G_val θ, Real.dist_eq]
        dsimp only
        split_ifs with hij
        · have h_n_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub hn1, Nat.cast_one]
          rw [h_n_sub]
          have h_ν_le : ((ν : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
            have : (ν : ℕ) ≤ n - 1 := Nat.le_pred_of_lt ν.2
            exact_mod_cast this
          have h_gap : |((ν : ℕ) : ℝ) / (n : ℝ) - ((ν : ℕ) : ℝ) / ((n : ℝ) - 1)| ≤ 1 / ((n : ℝ) - 1) := by
            have h_eq : ((ν : ℕ) : ℝ) / (n : ℝ) - ((ν : ℕ) : ℝ) / ((n : ℝ) - 1) =
                -((ν : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
              field_simp [hn_pos.ne', hn_sub_pos.ne']
              ring
            rw [h_eq, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_pos (mul_pos hn_pos hn_sub_pos)]
            have h1 : ((ν : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
              apply div_le_div_of_nonneg_right (by exact_mod_cast ν.2.le) (mul_pos hn_pos hn_sub_pos).le
            have h2 : (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 / ((n : ℝ) - 1) := by
              field_simp [hn_pos.ne', hn_sub_pos.ne']
            linarith
          have h_θ_ν : |θ - ((ν : ℕ) : ℝ) / (n : ℝ)| ≤ 1 / ((n : ℝ) - 1) := by
            have h1 : 0 ≤ θ - t₀ := sub_nonneg.mpr hθ_mem.1.le
            have h2 : θ - t₀ ≤ 1 / (n : ℝ) := by
              have : t₁ - t₀ = 1 / (n : ℝ) := by
                dsimp only [t₀, t₁]; push_cast; field_simp [hn_pos.ne']; ring
              linarith [hθ_mem.2]
            rw [abs_of_nonneg h1]
            exact le_trans h2 (one_div_le_one_div_of_le hn_sub_pos (by linarith))
          have h_tri := abs_add_le (θ - ((ν : ℕ) : ℝ) / (n : ℝ))
            (((ν : ℕ) : ℝ) / (n : ℝ) - ((ν : ℕ) : ℝ) / ((n : ℝ) - 1))
          have h_eq_sub : θ - ((ν : ℕ) : ℝ) / ((n : ℝ) - 1) =
              (θ - ((ν : ℕ) : ℝ) / (n : ℝ)) +
                (((ν : ℕ) : ℝ) / (n : ℝ) - ((ν : ℕ) : ℝ) / ((n : ℝ) - 1)) := by ring
          have h_two : (1 : ℝ) / ((n : ℝ) - 1) + 1 / ((n : ℝ) - 1) = 2 / ((n : ℝ) - 1) := by ring
          rw [h_eq_sub]
          linarith [h_two]
        · simp only [sub_self, abs_zero]
          positivity
      · rw [← h_G_val t₁, ← h_G_val t₀]
        change (n : ℝ) * (G t₁ - G t₀) = _
        rw [← h_slope]
        exact hθ_eq.symm
    choose z_mvt hz_cube hz_dist hz_eq using h_mvt
    have h_partial_mvt : partialBernstein k n F j y =
        ∑ β : {i : Fin k // i ≠ j} → Fin (n + 1), ∑ ν : Fin n,
          F' (z_mvt β ν) (Pi.single j 1) *
            ((∏ i : {i : Fin k // i ≠ j}, bernsteinBasis n (β i) (y i.1)) *
              bernsteinBasis (n - 1) ν (y j)) := by
      rw [h_partial_eq]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [h_telescope (fun t => F fun i => if h : i = j then t else ((β ⟨i, h⟩ : ℕ) : ℝ) / (n : ℝ)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [← hz_eq β ν]
      ring
    let wt : ({i : Fin k // i ≠ j} → Fin (n + 1)) × Fin n → ℝ := fun p =>
      (∏ i : {i : Fin k // i ≠ j}, bernsteinBasis n (p.1 i) (y i.1)) *
        bernsteinBasis (n - 1) p.2 (y j)
    have hwt_nonneg : ∀ p, 0 ≤ wt p := fun p =>
      mul_nonneg (Finset.prod_nonneg fun i _ => bernsteinBasis_nonneg (hy_mem i.1).1 (hy_mem i.1).2)
        (bernsteinBasis_nonneg (hy_mem j).1 (hy_mem j).2)
    have hwt_sum : ∑ p, wt p = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [wt]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have h1 : (∑ β : {i : Fin k // i ≠ j} → Fin (n + 1),
          ∏ i : {i : Fin k // i ≠ j}, bernsteinBasis n (β i) (y i.1)) = 1 := by
        rw [← Fintype.prod_sum (fun (i : {i : Fin k // i ≠ j}) (ν : Fin (n + 1)) =>
          bernsteinBasis n ν (y i.1))]
        simp [bernsteinBasis_sum_fin]
      have h2 : (∑ ν : Fin n, bernsteinBasis (n - 1) ν (y j)) = 1 := by
        have h_cast : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
        have h_sum := bernsteinBasis_sum (n - 1) (y j)
        rw [h_cast, ← Fin.sum_univ_eq_sum_range] at h_sum
        exact h_sum
      rw [h1, h2, mul_one]
    have h_diff_p : partialBernstein k n F j y - F' y (Pi.single j 1) =
        ∑ p, (F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)) * wt p := by
      calc
        partialBernstein k n F j y - F' y (Pi.single j 1)
            = (∑ p, F' (z_mvt p.1 p.2) (Pi.single j 1) * wt p) -
                F' y (Pi.single j 1) * ∑ p, wt p := by
          rw [h_partial_mvt, hwt_sum, mul_one, Fintype.sum_prod_type]
        _ = ∑ p, (F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)) * wt p := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
    rw [h_diff_p]
    have h_abs_p : |∑ p, (F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)) * wt p| ≤
        ∑ p, |F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)| * wt p := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [abs_mul, abs_of_nonneg (hwt_nonneg p)]
    let good_p : Finset (({i : Fin k // i ≠ j} → Fin (n + 1)) × Fin n) :=
      Finset.univ.filter fun p =>
        (∀ i : {i : Fin k // i ≠ j}, |((p.1 i : ℕ) : ℝ) / (n : ℝ) - y i.1| < δ / 2) ∧
        |((p.2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) - y j| < δ / 2
    have h_split_p : (∑ p, |F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)| * wt p) =
        (∑ p ∈ good_p, |F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)| * wt p) +
        (∑ p ∈ Finset.univ \ good_p,
          |F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)| * wt p) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ good_p), add_comm]
    have h_good_p : (∑ p ∈ good_p,
          |F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)| * wt p) ≤ ε / 4 := by
      have h_each : ∀ p ∈ good_p,
          |F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)| ≤ ε / 4 := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        let mid : Fin k → ℝ := fun i =>
          if h : i = j then ((p.2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
          else ((p.1 ⟨i, h⟩ : ℕ) : ℝ) / (n : ℝ)
        have h_dist_mid : dist mid y < δ / 2 := by
          rw [dist_pi_lt_iff (by positivity)]
          intro i
          rw [Real.dist_eq]
          dsimp only [mid]
          split_ifs with hij
          · subst hij; exact hp'.2.2
          · exact hp'.2.1 ⟨i, hij⟩
        have h_dist_z : dist (z_mvt p.1 p.2) y < δ := by
          have h_tri := dist_triangle (z_mvt p.1 p.2) mid y
          have h1 := hz_dist p.1 p.2
          linarith
        exact (hF'_δ j (z_mvt p.1 p.2) (hz_cube p.1 p.2) y hy h_dist_z).le
      calc
        ∑ p ∈ good_p, |F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)| * wt p
            ≤ ∑ p ∈ good_p, (ε / 4) * wt p :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (h_each p hp) (hwt_nonneg p)
        _ ≤ ∑ p, (ε / 4) * wt p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
            mul_nonneg (by linarith) (hwt_nonneg p)
        _ = ε / 4 := by rw [← Finset.mul_sum, hwt_sum, mul_one]
    have h_bad_p : (∑ p ∈ Finset.univ \ good_p,
          |F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)| * wt p) < ε / 4 := by
      let errSq : ({i : Fin k // i ≠ j} → Fin (n + 1)) × Fin n → Fin k → ℝ := fun p i =>
        if h : i = j then (((p.2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) - y j) ^ 2
        else (((p.1 ⟨i, h⟩ : ℕ) : ℝ) / (n : ℝ) - y i) ^ 2
      have h_each : ∀ p ∈ Finset.univ \ good_p,
          |F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)| * wt p ≤
          (2 * M') * (∑ i : Fin k, (errSq p i / (δ / 2) ^ 2)) * wt p := by
        intro p hp
        have h_not : ¬((∀ i : {i : Fin k // i ≠ j}, |((p.1 i : ℕ) : ℝ) / (n : ℝ) - y i.1| < δ / 2) ∧
            |((p.2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) - y j| < δ / 2) :=
          fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h_one_le : (1 : ℝ) ≤ ∑ i : Fin k, (errSq p i / (δ / 2) ^ 2) := by
          by_cases hj_bad : δ / 2 ≤ |((p.2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) - y j|
          · have h_j : 1 ≤ errSq p j / (δ / 2) ^ 2 := by
              rw [one_le_div (by positivity)]
              simp only [errSq, ↓reduceDIte]
              nlinarith [hj_bad, abs_nonneg (((p.2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) - y j),
                sq_abs (((p.2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) - y j)]
            exact le_trans h_j (Finset.single_le_sum
              (f := fun i => errSq p i / (δ / 2) ^ 2)
              (fun i _ => div_nonneg (by dsimp only [errSq]; split_ifs <;> positivity) (sq_nonneg _))
              (Finset.mem_univ j))
          · push Not at hj_bad
            have h_not_i : ¬(∀ i : {i : Fin k // i ≠ j},
                |((p.1 i : ℕ) : ℝ) / (n : ℝ) - y i.1| < δ / 2) :=
              fun h => h_not ⟨h, hj_bad⟩
            push Not at h_not_i
            obtain ⟨i₀, hi₀⟩ := h_not_i
            have h_i0 : 1 ≤ errSq p i₀.1 / (δ / 2) ^ 2 := by
              rw [one_le_div (by positivity)]
              simp only [errSq, i₀.2, ↓reduceDIte]
              nlinarith [hi₀, abs_nonneg (((p.1 i₀ : ℕ) : ℝ) / (n : ℝ) - y i₀.1),
                sq_abs (((p.1 i₀ : ℕ) : ℝ) / (n : ℝ) - y i₀.1)]
            exact le_trans h_i0 (Finset.single_le_sum
              (f := fun i => errSq p i / (δ / 2) ^ 2)
              (fun i _ => div_nonneg (by dsimp only [errSq]; split_ifs <;> positivity) (sq_nonneg _))
              (Finset.mem_univ i₀.1))
        have h_diff_bd : |F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)| ≤ 2 * M' := by
          have h1 := hM' j (z_mvt p.1 p.2) (hz_cube p.1 p.2)
          have h2 := hM' j y hy
          exact le_trans (abs_sub _ _) (by linarith)
        calc
          |F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)| * wt p
              ≤ (2 * M') * wt p := mul_le_mul_of_nonneg_right h_diff_bd (hwt_nonneg p)
          _ ≤ (2 * M') * (∑ i : Fin k, (errSq p i / (δ / 2) ^ 2)) * wt p := by
            rw [mul_assoc (2 * M') _ (wt p)]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hwt_nonneg p) h_one_le)
              (by linarith [hM'_pos] : 0 ≤ 2 * M')
      have h_cheb_err : ∀ i : Fin k, ∑ p, errSq p i * wt p ≤ 1 / (4 * ((n : ℝ) - 1)) := by
        intro i
        by_cases hij : i = j
        · subst hij
          rw [Fintype.sum_prod_type]
          have h_eq : (∑ β : {x : Fin k // x ≠ i} → Fin (n + 1), ∑ ν : Fin n,
                errSq (β, ν) i * wt (β, ν)) =
              (∑ β : {x : Fin k // x ≠ i} → Fin (n + 1),
                ∏ x : {x : Fin k // x ≠ i}, bernsteinBasis n (β x) (y x.1)) *
              (∑ ν : Fin n, (((ν : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) - y i) ^ 2 *
                bernsteinBasis (n - 1) ν (y i)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ν _ => ?_
            simp only [errSq, ↓reduceDIte, wt]
            ring
          rw [h_eq]
          have h1 : (∑ β : {x : Fin k // x ≠ i} → Fin (n + 1),
              ∏ x : {x : Fin k // x ≠ i}, bernsteinBasis n (β x) (y x.1)) = 1 := by
            rw [← Fintype.prod_sum (fun (x : {x : Fin k // x ≠ i}) (ν : Fin (n + 1)) =>
              bernsteinBasis n ν (y x.1))]
            simp [bernsteinBasis_sum_fin]
          have h2 : (∑ ν : Fin n, (((ν : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) - y i) ^ 2 *
              bernsteinBasis (n - 1) ν (y i)) ≤ 1 / (4 * ((n : ℝ) - 1)) := by
            have h_var := bernsteinBasis_variance (n := n - 1) (by omega) (hy_mem i).1 (hy_mem i).2
            have h_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Nat.cast_sub hn1, Nat.cast_one]
            rw [h_cast] at h_var
            have h_fin_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
            let e_fin : Fin n ≃ Fin ((n - 1) + 1) := finCongr h_fin_eq.symm
            rw [← Fintype.sum_equiv e_fin _ (fun ν => (((ν : ℕ) : ℝ) / ((n : ℝ) - 1) - y i) ^ 2 *
                bernsteinBasis (n - 1) ν (y i))] at h_var
            · simpa [h_cast] using h_var
            · intro ν; simp [e_fin]
          rw [h1, one_mul]
          exact h2
        · rw [Fintype.sum_prod_type]
          have h_eq : (∑ β : {x : Fin k // x ≠ j} → Fin (n + 1), ∑ ν : Fin n,
                errSq (β, ν) i * wt (β, ν)) =
              (∑ β : {x : Fin k // x ≠ j} → Fin (n + 1),
                (((β ⟨i, hij⟩ : ℕ) : ℝ) / (n : ℝ) - y i) ^ 2 *
                  ∏ x : {x : Fin k // x ≠ j}, bernsteinBasis n (β x) (y x.1)) *
              (∑ ν : Fin n, bernsteinBasis (n - 1) ν (y j)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ν _ => ?_
            simp only [errSq, hij, ↓reduceDIte, wt]
            ring
          rw [h_eq]
          have h2 : (∑ ν : Fin n, bernsteinBasis (n - 1) ν (y j)) = 1 := by
            have h_cast : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
            have h_sum := bernsteinBasis_sum (n - 1) (y j)
            rw [h_cast, ← Fin.sum_univ_eq_sum_range] at h_sum
            exact h_sum
          rw [h2, mul_one]
          let f_var : {x : Fin k // x ≠ j} → Fin (n + 1) → ℝ := fun x ν =>
            if x = ⟨i, hij⟩ then (((ν : ℕ) : ℝ) / (n : ℝ) - y i) ^ 2 * bernsteinBasis n ν (y i)
            else bernsteinBasis n ν (y x.1)
          have h_eq2 : (∑ β : {x : Fin k // x ≠ j} → Fin (n + 1),
                (((β ⟨i, hij⟩ : ℕ) : ℝ) / (n : ℝ) - y i) ^ 2 *
                  ∏ x : {x : Fin k // x ≠ j}, bernsteinBasis n (β x) (y x.1)) =
              ∑ β : {x : Fin k // x ≠ j} → Fin (n + 1), ∏ x : {x : Fin k // x ≠ j}, f_var x (β x) := by
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨i, hij⟩)]
            rw [← Finset.mul_prod_erase Finset.univ (fun x => f_var x (β x)) (Finset.mem_univ ⟨i, hij⟩)]
            have h_fi : f_var ⟨i, hij⟩ (β ⟨i, hij⟩) =
                (((β ⟨i, hij⟩ : ℕ) : ℝ) / (n : ℝ) - y i) ^ 2 * bernsteinBasis n (β ⟨i, hij⟩) (y i) := by
              simp [f_var]
            rw [h_fi, mul_assoc]
            congr 2
            refine Finset.prod_congr rfl fun x hx => ?_
            have hxi : x ≠ ⟨i, hij⟩ := (Finset.mem_erase.mp hx).1
            simp [f_var, hxi]
          rw [h_eq2, ← Fintype.prod_sum f_var]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨i, hij⟩)]
          have h_i_sum : (∑ ν : Fin (n + 1), f_var ⟨i, hij⟩ ν) ≤ 1 / (4 * (n : ℝ)) := by
            simpa [f_var] using bernsteinBasis_variance hn1 (hy_mem i).1 (hy_mem i).2
          have h_other : (∏ x ∈ Finset.univ.erase ⟨i, hij⟩, ∑ ν : Fin (n + 1), f_var x ν) = 1 := by
            refine Finset.prod_eq_one fun x hx => ?_
            have hxi : x ≠ ⟨i, hij⟩ := (Finset.mem_erase.mp hx).1
            simp [f_var, hxi, bernsteinBasis_sum_fin]
          rw [h_other, mul_one]
          have h_n_le : 1 / (4 * (n : ℝ)) ≤ 1 / (4 * ((n : ℝ) - 1)) := by
            apply one_div_le_one_div_of_le (by positivity)
            linarith
          exact le_trans h_i_sum h_n_le
      calc
        ∑ p ∈ Finset.univ \ good_p,
              |F' (z_mvt p.1 p.2) (Pi.single j 1) - F' y (Pi.single j 1)| * wt p
            ≤ ∑ p ∈ Finset.univ \ good_p, (2 * M') * (∑ i : Fin k, (errSq p i / (δ / 2) ^ 2)) * wt p :=
          Finset.sum_le_sum h_each
        _ ≤ ∑ p, (2 * M') * (∑ i : Fin k, (errSq p i / (δ / 2) ^ 2)) * wt p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
            mul_nonneg (mul_nonneg (by linarith [hM'_pos]) (Finset.sum_nonneg fun i _ =>
              div_nonneg (by dsimp only [errSq]; split_ifs <;> positivity) (sq_nonneg _))) (hwt_nonneg p)
        _ = (2 * M') * ∑ i : Fin k, (∑ p, errSq p i * wt p) / (δ / 2) ^ 2 := by
            simp_rw [mul_assoc (2 * M'), ← Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [div_eq_mul_inv]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (2 * M') * ∑ i : Fin k, (1 / (4 * ((n : ℝ) - 1))) / (δ / 2) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by linarith [hM'_pos])
            exact div_le_div_of_nonneg_right (h_cheb_err i) (sq_nonneg _)
        _ = (k : ℝ) * (2 * M') / (4 * ((n : ℝ) - 1) * (δ / 2) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
        _ < ε / 4 := h_cheb_1
    linarith

end Bernstein

section C1Embedding

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    {β : Type*} [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hf_a : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    convert hf_a.add hf_s using 1
    ext x
    exact Finset.sum_insert ha

private lemma continuous_finset_prod' {α ι : Type*} [TopologicalSpace α]
    {β : Type*} [CommMonoid β] [TopologicalSpace β] [ContinuousMul β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hf_a : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : Continuous (fun x => ∏ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    convert hf_a.mul hf_s using 1
    ext x
    exact Finset.prod_insert ha

/-- Local `C¹` inverse of a `C¹` function `g : ℝ → ℝ` near a point `x₀` with `deriv g x₀ ≠ 0`. -/
private lemma exists_local_c1_inverse {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {x₀ : ℝ}
    (hx₀ : deriv g x₀ ≠ 0) :
    ∃ (φ φ' : ℝ → ℝ) (r R : ℝ), 0 < r ∧ 0 < R ∧
      (∀ w ∈ Metric.ball (g x₀) R, HasDerivAt φ (φ' w) w) ∧
      ContinuousOn φ' (Metric.ball (g x₀) R) ∧
      (∀ x ∈ Metric.ball x₀ r, φ (g x) = x) := by
  have h_strict : HasStrictDerivAt g (deriv g x₀) x₀ := ContDiff.hasStrictDerivAt hg (by norm_num)
  let φ : ℝ → ℝ := h_strict.localInverse g (deriv g x₀) x₀ hx₀
  let φ' : ℝ → ℝ := fun w => (deriv g (φ w))⁻¹
  have h_left := h_strict.eventually_left_inverse hx₀
  have h_right := h_strict.eventually_right_inverse hx₀
  have h_phi_cont : ContinuousAt φ (g x₀) :=
    HasDerivAt.continuousAt (h_strict.to_localInverse hx₀).hasDerivAt
  have h_deriv_cont : Continuous (deriv g) := ContDiff.continuous_deriv hg (by norm_num)
  have h_nz : ∀ᶠ x in 𝓝 x₀, deriv g x ≠ 0 :=
    h_deriv_cont.continuousAt.eventually_ne hx₀
  -- Pick `r₁ > 0` such that on `ball x₀ r₁`, `φ (g x) = x` and `deriv g x ≠ 0`.
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp (h_left.and h_nz)
  -- Pick `R > 0` such that on `ball (g x₀) R`, `g (φ w) = w` and `φ w ∈ ball x₀ r₁`.
  have h_phi0 : φ (g x₀) = x₀ := h_left.self_of_nhds
  have h_phi_ball : ∀ᶠ w in 𝓝 (g x₀), φ w ∈ Metric.ball x₀ r₁ :=
    h_phi_cont.eventually (by rw [h_phi0]; exact Metric.ball_mem_nhds x₀ hr₁_pos)
  obtain ⟨R, hR_pos, hR⟩ := Metric.eventually_nhds_iff.mp (h_right.and h_phi_ball)
  -- Pick `r > 0` such that `r ≤ r₁` and `x ∈ ball x₀ r → φ (g x) = x`.
  have h_deriv : ∀ w ∈ Metric.ball (g x₀) R, HasDerivAt φ (φ' w) w := by
    intro w hw
    obtain ⟨h_rw, h_mem⟩ := hR hw
    have h_nz_w : deriv g (φ w) ≠ 0 := (hr₁ h_mem).2
    have h_strict_g : HasStrictDerivAt g (deriv g (φ w)) (φ w) :=
      ContDiff.hasStrictDerivAt hg (by norm_num)
    have h_left_w : ∀ᶠ z in 𝓝 (φ w), φ (g z) = z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h_mem] with z hz
      exact (hr₁ hz).1
    have h_strict_phi : HasStrictDerivAt φ (deriv g (φ w))⁻¹ (g (φ w)) :=
      h_strict_g.to_local_left_inverse h_nz_w h_left_w
    rw [h_rw] at h_strict_phi
    exact h_strict_phi.hasDerivAt
  refine ⟨φ, φ', r₁, R, hr₁_pos, hR_pos, h_deriv, ?_, ?_⟩
  · refine ContinuousOn.inv₀ (h_deriv_cont.comp_continuousOn fun w hw =>
      (h_deriv w hw).continuousAt.continuousWithinAt) fun w hw => (hr₁ (hR hw).2).2
  · intro x hx
    exact (hr₁ hx).1

/-- Smoothly localized `C¹` bump-times-inverse term on `Fin k → ℝ`. -/
private noncomputable def bumpTerm {k : ℕ} (c : Fin k → ℝ) (j : Fin k) (φ : ℝ → ℝ)
    (ρ : ℝ) (y : Fin k → ℝ) : ℝ :=
  smoothstep (1 - (∑ i : Fin k, (y i - c i) ^ 2) / ρ ^ 2) * φ (y j)

private noncomputable def bumpWeight {k : ℕ} (c : Fin k → ℝ) (ρ : ℝ) (y : Fin k → ℝ) : ℝ :=
  smoothstep (1 - (∑ i : Fin k, (y i - c i) ^ 2) / ρ ^ 2)

private lemma bumpWeight_nonneg {k : ℕ} {c : Fin k → ℝ} {ρ : ℝ} {y : Fin k → ℝ} :
    0 ≤ bumpWeight c ρ y := by
  dsimp only [bumpWeight, smoothstep]
  split_ifs with h0 h1
  · exact le_rfl
  · exact le_refl 1 |>.trans' zero_le_one
  · have : 0 ≤ 1 - (∑ i : Fin k, (y i - c i) ^ 2) / ρ ^ 2 := not_le.mp h0 |>.le
    nlinarith [sq_nonneg (1 - (∑ i : Fin k, (y i - c i) ^ 2) / ρ ^ 2)]

private lemma bumpWeight_eq_zero_of_outside {k : ℕ} {c : Fin k → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {y : Fin k → ℝ} (hy : ρ ≤ dist y c) :
    bumpWeight c ρ y = 0 := by
  dsimp only [bumpWeight, smoothstep]
  have h_sq : ρ ^ 2 ≤ ∑ i : Fin k, (y i - c i) ^ 2 := by
    by_cases hk : k = 0
    · subst hk
      have hdist : dist y c = 0 := by simp [Subsingleton.elim y c]
      linarith
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
      have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |y i - c i|)
        ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      have h_dist_le : dist y c ≤ |y i₀ - c i₀| := by
        rw [dist_pi_le_iff (abs_nonneg _)]
        intro i
        rw [Real.dist_eq]
        exact hi₀ i (Finset.mem_univ i)
      have h_sq_i0 : ρ ^ 2 ≤ (y i₀ - c i₀) ^ 2 := by
        have : ρ ≤ |y i₀ - c i₀| := le_trans hy h_dist_le
        nlinarith [sq_abs (y i₀ - c i₀)]
      exact le_trans h_sq_i0 (Finset.single_le_sum (fun i _ => sq_nonneg (y i - c i))
        (Finset.mem_univ i₀))
  have h_le : 1 - (∑ i : Fin k, (y i - c i) ^ 2) / ρ ^ 2 ≤ 0 := by
    rw [sub_nonpos, one_le_div (sq_pos_of_pos hρ)]
    exact h_sq
  simp [h_le]

private lemma bumpWeight_c1 {k : ℕ} (c : Fin k → ℝ) {ρ : ℝ} (_hρ : 0 < ρ) :
    ∃ W' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ,
      (∀ y, HasFDerivAt (bumpWeight c ρ) (W' y) y) ∧ Continuous W' := by
  let q : (Fin k → ℝ) → ℝ := fun y => 1 - (∑ i : Fin k, (y i - c i) ^ 2) / ρ ^ 2
  let q' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ := fun y =>
    (-(2 / ρ ^ 2)) • ∑ i : Fin k, (y i - c i) • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)
  have hq : ∀ y, HasFDerivAt q (q' y) y := by
    intro y
    have h_term : ∀ i : Fin k, HasFDerivAt (fun y : Fin k → ℝ => (y i - c i) ^ 2)
        ((2 * (y i - c i)) • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)) y := by
      intro i
      have h_proj : HasFDerivAt (fun y : Fin k → ℝ => y i - c i)
          (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ) y :=
        (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).hasFDerivAt.sub_const (c i)
      refine ((hasDerivAt_pow 2 (y i - c i)).hasFDerivAt.comp y h_proj).congr_fderiv ?_
      ext v
      have h21 : (2 : ℕ) - 1 = 1 := rfl
      simp [h21, smul_eq_mul]
      ring
    have h_sum : HasFDerivAt (fun y : Fin k → ℝ => ∑ i : Fin k, (y i - c i) ^ 2)
        (∑ i : Fin k, (2 * (y i - c i)) • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)) y :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h_term i
    have h_div : HasFDerivAt (fun y : Fin k → ℝ => (∑ i : Fin k, (y i - c i) ^ 2) / ρ ^ 2)
        ((1 / ρ ^ 2) • ∑ i : Fin k, (2 * (y i - c i)) •
          (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)) y := by
      simpa [div_eq_mul_inv, one_div] using h_sum.mul_const (ρ ^ 2)⁻¹
    refine ((hasFDerivAt_const (1 : ℝ) y).sub h_div).congr_fderiv ?_
    ext v
    simp [q', smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hq'_cont : Continuous q' := by
    refine Continuous.const_smul
      (continuous_finset_sum' Finset.univ
        (f := fun i (y : Fin k → ℝ) => (y i - c i) • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ))
        fun i _ => Continuous.smul ((continuous_apply i).sub continuous_const) continuous_const)
      (-(2 / ρ ^ 2))
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun y => (hq y).continuousAt
  refine ⟨fun y => smoothstepDeriv (q y) • q' y, fun y => ?_, ?_⟩
  · exact ((hasDerivAt_smoothstep (q y)).hasFDerivAt.comp y (hq y)).congr_fderiv (by
      ext v; simp [smul_eq_mul, mul_comm])
  · exact (continuous_smoothstepDeriv.comp hq_cont).smul hq'_cont

private lemma bumpTerm_c1 {k : ℕ} (c : Fin k → ℝ) (j : Fin k) (φ φ' : ℝ → ℝ)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hφ : ∀ w ∈ Metric.ball (c j) R, HasDerivAt φ (φ' w) w)
    (hφ' : ContinuousOn φ' (Metric.ball (c j) R)) :
    ∃ T' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ,
      (∀ y, HasFDerivAt (bumpTerm c j φ ρ) (T' y) y) ∧ Continuous T' := by
  obtain ⟨W', hW', hW'_cont⟩ := bumpWeight_c1 c hρ
  have hW_cont : Continuous (bumpWeight c ρ) :=
    continuous_iff_continuousAt.mpr fun y => (hW' y).continuousAt
  classical
  let T₀' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ := fun y =>
    φ (y j) • W' y + bumpWeight c ρ y • (φ' (y j) • ContinuousLinearMap.proj (R := ℝ) j)
  let T' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ := fun y =>
    if y ∈ Metric.ball c R then T₀' y else 0
  have h_proj_ball : ∀ y ∈ Metric.ball c R, y j ∈ Metric.ball (c j) R := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_le_of_lt (dist_le_pi_dist y c j) (Metric.mem_ball.mp hy)
  have h_deriv_ball : ∀ y ∈ Metric.ball c R, HasFDerivAt (bumpTerm c j φ ρ) (T₀' y) y := by
    intro y hy
    have h_phi_y : HasFDerivAt (fun z : Fin k → ℝ => φ (z j))
        (φ' (y j) • ContinuousLinearMap.proj (R := ℝ) j) y := by
      have h1 := (hφ (y j) (h_proj_ball y hy)).hasFDerivAt
      have h2 := (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt (x := y)
      exact (h1.comp y h2).congr_fderiv (by ext v; simp [smul_eq_mul, mul_comm])
    exact ((hW' y).mul h_phi_y).congr_fderiv (by
      ext v
      simp [T₀', smul_eq_mul]
      ring)
  have h_deriv_compl : ∀ y ∉ Metric.closedBall c ρ,
      HasFDerivAt (bumpTerm c j φ ρ) (0 : (Fin k → ℝ) →L[ℝ] ℝ) y := by
    intro y hy
    have h_ev : bumpTerm c j φ ρ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      have hz_ge : ρ ≤ dist z c := (lt_of_not_ge (mt Metric.mem_closedBall.mpr hz)).le
      change bumpWeight c ρ z * φ (z j) = 0
      rw [bumpWeight_eq_zero_of_outside hρ hz_ge, zero_mul]
    exact (hasFDerivAt_const (0 : ℝ) y :
      HasFDerivAt (fun _ : Fin k → ℝ => (0 : ℝ)) (0 : (Fin k → ℝ) →L[ℝ] ℝ) y).congr_of_eventuallyEq h_ev
  have h_T₀'_zero : ∀ y ∈ Metric.ball c R, y ∉ Metric.closedBall c ρ → T₀' y = 0 := by
    intro y hy_ball hy_compl
    exact (h_deriv_ball y hy_ball).unique (h_deriv_compl y hy_compl)
  refine ⟨T', fun y => ?_, ?_⟩
  · by_cases hy : y ∈ Metric.ball c R
    · dsimp only [T']; simp only [hy, ↓reduceIte]; exact h_deriv_ball y hy
    · have hy_compl : y ∉ Metric.closedBall c ρ := fun h =>
        hy (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp h) hρR))
      dsimp only [T']; simp only [hy, ↓reduceIte]; exact h_deriv_compl y hy_compl
  · rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ Metric.ball c R
    · have h_ev : T' =ᶠ[𝓝 y] T₀' := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        simp only [T', hz, ↓reduceIte]
      refine ContinuousAt.congr ?_ h_ev.symm
      have h_phi_cont : ContinuousAt (fun z : Fin k → ℝ => φ (z j)) y :=
        ContinuousAt.comp (g := φ) (f := fun z : Fin k → ℝ => z j)
          (hφ (y j) (h_proj_ball y hy)).continuousAt (continuous_apply j).continuousAt
      have h_phi'_cont : ContinuousAt (fun z : Fin k → ℝ => φ' (z j)) y := by
        have h1 : ContinuousAt φ' (y j) :=
          hφ'.continuousAt (Metric.isOpen_ball.mem_nhds (h_proj_ball y hy))
        exact ContinuousAt.comp (g := φ') (f := fun z : Fin k → ℝ => z j)
          h1 (continuous_apply j).continuousAt
      exact (h_phi_cont.smul hW'_cont.continuousAt).add
        (hW_cont.continuousAt.smul (h_phi'_cont.smul continuousAt_const))
    · have hy_compl : y ∉ Metric.closedBall c ρ := fun h =>
        hy (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp h) hρR))
      have h_ev : T' =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy_compl] with z hz
        dsimp only [T']
        split_ifs with hz_ball
        · exact h_T₀'_zero z hz_ball hz
        · rfl
      exact continuousAt_const.congr h_ev.symm

/-- From point separation and nonvanishing derivatives on `[a, b]`, extract a finite tuple
`g : Fin k → ℝ → ℝ` (`1 ≤ k`) in `A` that is both an immersion and injective on `[a, b]`. -/
private lemma c1_embedding {a b : ℝ} (hab : a ≤ b)
    (A : Subalgebra ℝ (ℝ → ℝ))
    (hA_c1 : ∀ g ∈ A, ContDiff ℝ 1 g)
    (hA_sep : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≠ y → ∃ g ∈ A, g x ≠ g y)
    (hA_deriv : ∀ x ∈ Set.Icc a b, ∃ g ∈ A, deriv g x ≠ 0) :
    ∃ (k : ℕ), 1 ≤ k ∧ ∃ (g : Fin k → ℝ → ℝ),
      (∀ i : Fin k, g i ∈ A) ∧
      (∀ x ∈ Set.Icc a b, ∃ i : Fin k, deriv (g i) x ≠ 0) ∧
      Set.InjOn (fun x i => g i x) (Set.Icc a b) := by
  -- Step 1: Cover `[a, b]` by finitely many open balls on each of which some `g ∈ A` has
  -- `deriv g ≠ 0` and is injective.
  have h_loc_imm : ∀ x ∈ Set.Icc a b, ∃ (g : ℝ → ℝ) (r : ℝ),
      g ∈ A ∧ 0 < r ∧ (∀ z ∈ Metric.ball x r, deriv g z ≠ 0) ∧
      Set.InjOn g (Metric.ball x r) := by
    intro x hx
    obtain ⟨g, hgA, hgx⟩ := hA_deriv x hx
    obtain ⟨φ, _, r, _, hr_pos, _, _, _, h_inj⟩ := exists_local_c1_inverse (hA_c1 g hgA) hgx
    have h_nz : ∀ᶠ z in 𝓝 x, deriv g z ≠ 0 :=
      (ContDiff.continuous_deriv (hA_c1 g hgA) (by norm_num)).continuousAt.eventually_ne hgx
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp h_nz
    refine ⟨g, min r r₂, hgA, lt_min hr_pos hr₂_pos, ?_, ?_⟩
    · intro z hz
      exact hr₂ (lt_of_lt_of_le hz (min_le_right _ _))
    · intro u hu v hv huv
      have hu' : u ∈ Metric.ball x r := lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_left _ _)
      have hv' : v ∈ Metric.ball x r := lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_left _ _)
      rw [← h_inj u hu', ← h_inj v hv', huv]
  choose g_loc r_loc hg_loc hr_loc_pos h_loc_nz h_loc_inj using h_loc_imm
  let r_ball : ℝ → ℝ := fun x => if hx : x ∈ Set.Icc a b then r_loc x hx else 1
  have hr_ball_open : ∀ x ∈ Set.Icc a b, IsOpen (Metric.ball x (r_ball x)) :=
    fun _ _ => Metric.isOpen_ball
  have h_cover : Set.Icc a b ⊆ ⋃ x ∈ Set.Icc a b, Metric.ball x (r_ball x) := by
    intro x hx
    refine Set.mem_biUnion hx ?_
    rw [Metric.mem_ball, dist_self]
    dsimp only [r_ball]
    simp [hx, hr_loc_pos x hx]
  obtain ⟨s_imm', hs_imm_sub', hs_imm_fin, hs_imm_cover⟩ := isCompact_Icc.elim_finite_subcover_image
    hr_ball_open h_cover
  let s_imm : Finset ℝ := hs_imm_fin.toFinset
  have hs_imm_sub : ∀ {x}, x ∈ s_imm → x ∈ Set.Icc a b := fun hx =>
    hs_imm_sub' (hs_imm_fin.mem_toFinset.mp hx)
  -- Step 2: Cover the compact off-diagonal `(Icc a b ×ˢ Icc a b) \ ⋃ x ∈ s_imm, (B x ×ˢ B x)`.
  let U_diag : Set (ℝ × ℝ) := ⋃ x ∈ s_imm, Metric.ball x (r_ball x) ×ˢ Metric.ball x (r_ball x)
  have hU_diag_open : IsOpen U_diag :=
    isOpen_biUnion fun x _ => Metric.isOpen_ball.prod Metric.isOpen_ball
  let K_off : Set (ℝ × ℝ) := (Set.Icc a b ×ˢ Set.Icc a b) \ U_diag
  have hK_off_compact : IsCompact K_off :=
    (isCompact_Icc.prod isCompact_Icc).diff hU_diag_open
  have h_off_sep : ∀ p ∈ K_off, ∃ (h : ℝ → ℝ) (V W : Set ℝ),
      h ∈ A ∧ IsOpen V ∧ IsOpen W ∧ p.1 ∈ V ∧ p.2 ∈ W ∧
      ∀ u ∈ V, ∀ v ∈ W, h u ≠ h v := by
    intro p hp
    have hp_prod : p ∈ Set.Icc a b ×ˢ Set.Icc a b := hp.1
    have hp_not : p ∉ U_diag := hp.2
    have hne : p.1 ≠ p.2 := by
      intro heq
      have hp1_cov := hs_imm_cover hp_prod.1
      rw [Set.mem_iUnion₂] at hp1_cov
      obtain ⟨x, hx_s, hx_ball⟩ := hp1_cov
      apply hp_not
      refine Set.mem_biUnion (hs_imm_fin.mem_toFinset.mpr hx_s) ?_
      exact ⟨hx_ball, heq ▸ hx_ball⟩
    obtain ⟨h, hhA, hne_val⟩ := hA_sep p.1 hp_prod.1 p.2 hp_prod.2 hne
    have hh_cont : Continuous h := (hA_c1 h hhA).continuous
    have h_open_ne : IsOpen {q : ℝ × ℝ | h q.1 ≠ h q.2} :=
      isOpen_compl_iff.mpr (isClosed_eq (hh_cont.comp continuous_fst) (hh_cont.comp continuous_snd))
    have h_nhds := h_open_ne.mem_nhds hne_val
    rw [nhds_prod_eq, Filter.mem_prod_iff] at h_nhds
    obtain ⟨V₀, hV₀, W₀, hW₀, hVW₀⟩ := h_nhds
    obtain ⟨V, hV_sub, hV_open, hp1_V⟩ := mem_nhds_iff.mp hV₀
    obtain ⟨W, hW_sub, hW_open, hp2_W⟩ := mem_nhds_iff.mp hW₀
    exact ⟨h, V, W, hhA, hV_open, hW_open, hp1_V, hp2_W, fun u hu v hv =>
      hVW₀ (Set.mk_mem_prod (hV_sub hu) (hW_sub hv))⟩
  choose h_off V_off W_off hh_off hV_open hW_open hp1_V hp2_W hVW_sep using h_off_sep
  classical
  let U_off : ℝ × ℝ → Set (ℝ × ℝ) := fun p =>
    if hp : p ∈ K_off then V_off p hp ×ˢ W_off p hp else ∅
  have hU_off_open : ∀ p ∈ K_off, IsOpen (U_off p) := by
    intro p hp
    simpa [U_off, hp] using (hV_open p hp).prod (hW_open p hp)
  have hK_cover : K_off ⊆ ⋃ p ∈ K_off, U_off p := by
    intro p hp
    exact Set.mem_biUnion hp (by simpa [U_off, hp] using ⟨hp1_V p hp, hp2_W p hp⟩)
  obtain ⟨s_off', hs_off_sub', hs_off_fin, hs_off_cover⟩ := hK_off_compact.elim_finite_subcover_image
    hU_off_open hK_cover
  let s_off : Finset (ℝ × ℝ) := hs_off_fin.toFinset
  have hs_off_sub : ∀ {p}, p ∈ s_off → p ∈ K_off := fun hp =>
    hs_off_sub' (hs_off_fin.mem_toFinset.mp hp)
  -- Combine `s_imm` and `s_off` into a `List (ℝ → ℝ)` of functions in `A`.
  let L_imm : List (ℝ → ℝ) := s_imm.attach.toList.map fun x =>
    g_loc x.1 (hs_imm_sub x.2)
  let L_off : List (ℝ → ℝ) := s_off.attach.toList.map fun p =>
    h_off p.1 (hs_off_sub p.2)
  let L : List (ℝ → ℝ) := L_imm ++ L_off
  have hL_nonempty : 1 ≤ L.length := by
    have ha_cov := hs_imm_cover (Set.left_mem_Icc.mpr hab)
    rw [Set.mem_iUnion₂] at ha_cov
    obtain ⟨x₀, hx₀, _⟩ := ha_cov
    have h_pos_imm : 0 < s_imm.attach.toList.length := by
      rw [Finset.length_toList, Finset.card_attach]
      exact Finset.card_pos.mpr ⟨x₀, hs_imm_fin.mem_toFinset.mpr hx₀⟩
    simp only [L, List.length_append, L_imm, List.length_map]
    omega
  refine ⟨L.length, hL_nonempty, fun i => L[i], ?_, ?_, ?_⟩
  · intro i
    have hi_mem : L[i] ∈ L := List.getElem_mem i.2
    simp only [L, List.mem_append, L_imm, L_off, List.mem_map, Finset.mem_toList,
      Finset.mem_attach, true_and, Subtype.exists] at hi_mem
    rcases hi_mem with ⟨x, hx, h_eq⟩ | ⟨p, hp, h_eq⟩
    · convert hg_loc x (hs_imm_sub hx); exact h_eq.symm
    · convert hh_off p (hs_off_sub hp); exact h_eq.symm
  · intro x hx
    have hx_cov := hs_imm_cover hx
    rw [Set.mem_iUnion₂] at hx_cov
    obtain ⟨x₀, hx₀_s', hx_ball⟩ := hx_cov
    have hx₀_s : x₀ ∈ s_imm := hs_imm_fin.mem_toFinset.mpr hx₀_s'
    have h_in_imm : g_loc x₀ (hs_imm_sub hx₀_s) ∈ L := by
      apply List.mem_append_left
      dsimp only [L_imm]
      rw [List.mem_map]
      exact ⟨⟨x₀, hx₀_s⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp h_in_imm
    have hx_ball' : x ∈ Metric.ball x₀ (r_loc x₀ (hs_imm_sub hx₀_s)) := by
      dsimp only [r_ball] at hx_ball
      simp only [hs_imm_sub hx₀_s, ↓reduceDIte] at hx_ball
      exact hx_ball
    exact ⟨⟨i, hi_lt⟩, by
      have h_nz_i : deriv (L[i]) x ≠ 0 := by
        rw [hi_eq]; exact h_loc_nz x₀ (hs_imm_sub hx₀_s) x hx_ball'
      exact h_nz_i⟩
  · intro u hu v hv heq
    by_cases huv_diag : (u, v) ∈ U_diag
    · simp only [U_diag, Set.mem_iUnion, Set.mem_prod] at huv_diag
      obtain ⟨x₀, hx₀_s, hu_ball, hv_ball⟩ := huv_diag
      have hu_ball' : u ∈ Metric.ball x₀ (r_loc x₀ (hs_imm_sub hx₀_s)) := by
        dsimp only [r_ball] at hu_ball
        simp only [hs_imm_sub hx₀_s, ↓reduceDIte] at hu_ball
        exact hu_ball
      have hv_ball' : v ∈ Metric.ball x₀ (r_loc x₀ (hs_imm_sub hx₀_s)) := by
        dsimp only [r_ball] at hv_ball
        simp only [hs_imm_sub hx₀_s, ↓reduceDIte] at hv_ball
        exact hv_ball
      have h_in_imm : g_loc x₀ (hs_imm_sub hx₀_s) ∈ L := by
        apply List.mem_append_left
        dsimp only [L_imm]
        rw [List.mem_map]
        exact ⟨⟨x₀, hx₀_s⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp h_in_imm
      have h_val : g_loc x₀ (hs_imm_sub hx₀_s) u = g_loc x₀ (hs_imm_sub hx₀_s) v := by
        have := congr_fun heq ⟨i, hi_lt⟩
        simpa [hi_eq] using this
      exact h_loc_inj x₀ (hs_imm_sub hx₀_s) hu_ball' hv_ball' h_val
    · have huv_K : (u, v) ∈ K_off := ⟨⟨hu, hv⟩, huv_diag⟩
      have huv_cov := hs_off_cover huv_K
      rw [Set.mem_iUnion₂] at huv_cov
      obtain ⟨p, hp_s', hp_mem⟩ := huv_cov
      have hp_s : p ∈ s_off := hs_off_fin.mem_toFinset.mpr hp_s'
      have hp_mem' : (u, v) ∈ V_off p (hs_off_sub hp_s) ×ˢ W_off p (hs_off_sub hp_s) := by
        simpa [U_off, hs_off_sub hp_s] using hp_mem
      have h_in_off : h_off p (hs_off_sub hp_s) ∈ L := by
        apply List.mem_append_right
        dsimp only [L_off]
        rw [List.mem_map]
        exact ⟨⟨p, hp_s⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp h_in_off
      have h_val : h_off p (hs_off_sub hp_s) u = h_off p (hs_off_sub hp_s) v := by
        have := congr_fun heq ⟨i, hi_lt⟩
        simpa [hi_eq] using this
      exact absurd h_val (hVW_sep p (hs_off_sub hp_s) u hp_mem'.1 v hp_mem'.2)

/-- Approximating the identity function `x ↦ x` in `C¹([a, b])` by elements of `A`. -/
private lemma approx_id_C1 {a b : ℝ} (hab : a ≤ b)
    (A : Subalgebra ℝ (ℝ → ℝ))
    (hA_c1 : ∀ g ∈ A, ContDiff ℝ 1 g)
    (hA_sep : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≠ y → ∃ g ∈ A, g x ≠ g y)
    (hA_deriv : ∀ x ∈ Set.Icc a b, ∃ g ∈ A, deriv g x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ A, ∀ x ∈ Set.Icc a b, |u x - x| < ε ∧ |deriv u x - 1| < ε := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · obtain ⟨g₀, hg₀A, hg₀_deriv⟩ := hA_deriv a (Set.left_mem_Icc.mpr le_rfl)
    let c : ℝ := (deriv g₀ a)⁻¹
    let u : ℝ → ℝ := algebraMap ℝ (ℝ → ℝ) a + c • (g₀ - algebraMap ℝ (ℝ → ℝ) (g₀ a))
    have huA : u ∈ A :=
      A.add_mem (A.algebraMap_mem a) (A.smul_mem (A.sub_mem hg₀A (A.algebraMap_mem (g₀ a))) c)
    refine ⟨u, huA, ?_⟩
    intro x hx
    rw [Set.Icc_self, Set.mem_singleton_iff] at hx
    subst hx
    have hu_val : u x = x := by simp [u]
    have hu_deriv : deriv u x = 1 := by
      have h_hd : HasDerivAt u (0 + c * (deriv g₀ x - 0)) x := by
        have h1 : HasDerivAt (fun _ : ℝ => x) 0 x := hasDerivAt_const x x
        have h2 : HasDerivAt g₀ (deriv g₀ x) x :=
          ((hA_c1 g₀ hg₀A).differentiable (by norm_num) x).hasDerivAt
        have h3 : HasDerivAt (fun _ : ℝ => g₀ x) 0 x := hasDerivAt_const x (g₀ x)
        exact h1.add ((h2.sub h3).const_mul c)
      rw [h_hd.deriv]
      simp [c, hg₀_deriv]
    rw [hu_val, hu_deriv, sub_self, sub_self, abs_zero]
    exact ⟨hε, hε⟩
  · -- Nondegenerate case `a < b`
    obtain ⟨k, hk1, g, hgA, hg_imm, hγ_inj⟩ :=
      c1_embedding hab A hA_c1 hA_sep hA_deriv
    let γ : ℝ → Fin k → ℝ := fun x i => g i x
    have hγ_cont : Continuous γ :=
      continuous_pi fun i => (hA_c1 (g i) (hgA i)).continuous
    have hγ_deriv : ∀ x : ℝ, HasDerivAt γ (fun i => deriv (g i) x) x := by
      intro x
      exact hasDerivAt_pi.mpr fun i =>
        ((hA_c1 (g i) (hgA i)).differentiable (by norm_num) x).hasDerivAt
    -- For each `x ∈ [a, b]`, build a local `C¹` inverse `φ_x` of `g i_x` and a radius `ρ_x`
    -- such that `dist (γ z) (γ x) < ρ_x` with `z ∈ [a, b]` implies `φ_x (g i_x z) = z`.
    have h_loc_data : ∀ x ∈ Set.Icc a b, ∃ (ix : Fin k) (φx φx' : ℝ → ℝ) (ρx Rx : ℝ),
        0 < ρx ∧ ρx < Rx ∧
        (∀ w ∈ Metric.ball (g ix x) Rx, HasDerivAt φx (φx' w) w) ∧
        ContinuousOn φx' (Metric.ball (g ix x) Rx) ∧
        (∀ z ∈ Set.Icc a b, dist (γ z) (γ x) < ρx → φx (g ix z) = z) := by
      intro x hx
      obtain ⟨ix, hix_nz⟩ := hg_imm x hx
      obtain ⟨φx, φx', rx, Rx, hrx_pos, hRx_pos, hφx, hφx', h_inv⟩ :=
        exists_local_c1_inverse (hA_c1 (g ix) (hgA ix)) hix_nz
      let Kx : Set ℝ := Set.Icc a b \ Metric.ball x rx
      have hKx_compact : IsCompact Kx := isCompact_Icc.diff Metric.isOpen_ball
      by_cases hKx_empty : Kx = ∅
      · refine ⟨ix, φx, φx', Rx / 2, Rx, by linarith, by linarith, hφx, hφx', ?_⟩
        intro z hz _
        have hz_ball : z ∈ Metric.ball x rx := by
          by_contra h_not
          have : z ∈ Kx := ⟨hz, h_not⟩
          rw [hKx_empty] at this
          exact this
        exact h_inv z hz_ball
      · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hKx_compact.exists_isMinOn
          (Set.ne_empty_iff_nonempty.mp hKx_empty)
          ((hγ_cont.dist continuous_const).continuousOn)
        have h_dist_pos : 0 < dist (γ z₀) (γ x) := by
          rw [dist_pos]
          intro heq
          have hz₀_eq_x : z₀ = x := hγ_inj hz₀_mem.1 hx heq
          exact hz₀_mem.2 (hz₀_eq_x ▸ Metric.mem_ball_self hrx_pos)
        let ρx := min (Rx / 2) (dist (γ z₀) (γ x) / 2)
        have hρx_pos : 0 < ρx := lt_min (by linarith) (by linarith)
        have hρx_lt : ρx < Rx := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        refine ⟨ix, φx, φx', ρx, Rx, hρx_pos, hρx_lt, hφx, hφx', ?_⟩
        intro z hz hz_dist
        have hz_ball : z ∈ Metric.ball x rx := by
          by_contra h_not
          have hz_le : dist (γ z₀) (γ x) ≤ dist (γ z) (γ x) := hz₀_min ⟨hz, h_not⟩
          have hz_lt : dist (γ z) (γ x) < dist (γ z₀) (γ x) / 2 :=
            lt_of_lt_of_le hz_dist (min_le_right _ _)
          linarith
        exact h_inv z hz_ball
    choose ix_of φ_of φ'_of ρ_of R_of hρ_pos hρ_lt hφ_deriv hφ'_cont hφ_inv using h_loc_data
    -- Cover `[a, b]` by finitely many `γ ⁻¹' ball (γ x) (ρ_x / (2 * k))`.
    let rad_of : ℝ → ℝ := fun x =>
      if hx : x ∈ Set.Icc a b then ρ_of x hx / (2 * (k : ℝ)) else 1
    have h_cov_icc : Set.Icc a b ⊆ ⋃ x ∈ Set.Icc a b, γ ⁻¹' Metric.ball (γ x) (rad_of x) := by
      intro x hx
      refine Set.mem_biUnion hx ?_
      rw [Set.mem_preimage, Metric.mem_ball, dist_self]
      dsimp only [rad_of]
      simp only [hx, ↓reduceDIte]
      exact div_pos (hρ_pos x hx) (mul_pos two_pos (Nat.cast_pos.mpr hk1))
    obtain ⟨s_cov', hs_sub', hs_fin, hs_cover⟩ := isCompact_Icc.elim_finite_subcover_image
      (fun x _ => Metric.isOpen_ball.preimage hγ_cont) h_cov_icc
    let s_cov : Finset ℝ := hs_fin.toFinset
    have hs_sub : ∀ {x}, x ∈ s_cov → x ∈ Set.Icc a b := fun hx =>
      hs_sub' (hs_fin.mem_toFinset.mp hx)
    -- Define `Θ` and `Num` on `Fin k → ℝ` using `s_cov.attach`.
    obtain ⟨Θ, hΘ_def⟩ : ∃ Θ : (Fin k → ℝ) → ℝ,
        Θ = fun y => ∑ x ∈ s_cov.attach, bumpWeight (γ x.1) (ρ_of x.1 (hs_sub x.2)) y := ⟨_, rfl⟩
    obtain ⟨Num, hNum_def⟩ : ∃ Num : (Fin k → ℝ) → ℝ,
        Num = fun y => ∑ x ∈ s_cov.attach, bumpTerm (γ x.1) (ix_of x.1 (hs_sub x.2))
          (φ_of x.1 (hs_sub x.2)) (ρ_of x.1 (hs_sub x.2)) y := ⟨_, rfl⟩
    have hΘ_c1 : ∃ Θ' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ,
        (∀ y, HasFDerivAt Θ (Θ' y) y) ∧ Continuous Θ' := by
      have h_each : ∀ x : {x // x ∈ s_cov}, ∃ W' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ,
          (∀ y, HasFDerivAt (bumpWeight (γ x.1) (ρ_of x.1 (hs_sub x.2))) (W' y) y) ∧
          Continuous W' :=
        fun x => bumpWeight_c1 (γ x.1) (hρ_pos x.1 (hs_sub x.2))
      choose W' hW' hW'_cont using h_each
      refine ⟨fun y => ∑ x ∈ s_cov.attach, W' x y, fun y => ?_, ?_⟩
      · rw [hΘ_def]; exact HasFDerivAt.fun_sum (u := s_cov.attach) fun x _ => hW' x y
      · exact continuous_finset_sum' s_cov.attach fun x _ => hW'_cont x
    have hNum_c1 : ∃ Num' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ,
        (∀ y, HasFDerivAt Num (Num' y) y) ∧ Continuous Num' := by
      have h_each : ∀ x : {x // x ∈ s_cov}, ∃ T' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ,
          (∀ y, HasFDerivAt (bumpTerm (γ x.1) (ix_of x.1 (hs_sub x.2))
            (φ_of x.1 (hs_sub x.2)) (ρ_of x.1 (hs_sub x.2))) (T' y) y) ∧ Continuous T' :=
        fun x => bumpTerm_c1 (γ x.1) (ix_of x.1 (hs_sub x.2)) (φ_of x.1 (hs_sub x.2))
          (φ'_of x.1 (hs_sub x.2)) (hρ_pos x.1 (hs_sub x.2)) (hρ_lt x.1 (hs_sub x.2))
          (hφ_deriv x.1 (hs_sub x.2)) (hφ'_cont x.1 (hs_sub x.2))
      choose T' hT' hT'_cont using h_each
      refine ⟨fun y => ∑ x ∈ s_cov.attach, T' x y, fun y => ?_, ?_⟩
      · rw [hNum_def]; exact HasFDerivAt.fun_sum (u := s_cov.attach) fun x _ => hT' x y
      · exact continuous_finset_sum' s_cov.attach fun x _ => hT'_cont x
    obtain ⟨Θ', hΘ', hΘ'_cont⟩ := hΘ_c1
    obtain ⟨Num', hNum', hNum'_cont⟩ := hNum_c1
    have hΘ_cont : Continuous Θ := continuous_iff_continuousAt.mpr fun y => (hΘ' y).continuousAt
    have hNum_cont : Continuous Num := continuous_iff_continuousAt.mpr fun y => (hNum' y).continuousAt
    -- Show `Θ(γ z) > 0` for all `z ∈ [a, b]`.
    have hΘ_pos_on_icc : ∀ z ∈ Set.Icc a b, 0 < Θ (γ z) := by
      intro z hz
      have hz_cov := hs_cover hz
      rw [Set.mem_iUnion₂] at hz_cov
      obtain ⟨x₀, hx₀_s', hx₀_ball⟩ := hz_cov
      let x_sub : {x // x ∈ s_cov} := ⟨x₀, hs_fin.mem_toFinset.mpr hx₀_s'⟩
      have hx₀_ball' : dist (γ z) (γ x_sub.1) < ρ_of x_sub.1 (hs_sub x_sub.2) / (2 * (k : ℝ)) := by
        rw [Set.mem_preimage, Metric.mem_ball] at hx₀_ball
        dsimp only [rad_of] at hx₀_ball
        have hx_mem : x₀ ∈ Set.Icc a b := hs_sub x_sub.2
        simp [hx_mem] at hx₀_ball
        exact hx₀_ball
      have h_term_pos : 0 < bumpWeight (γ x_sub.1) (ρ_of x_sub.1 (hs_sub x_sub.2)) (γ z) := by
        dsimp only [bumpWeight]
        have h_sum_lt : (∑ i : Fin k, (γ z i - γ x_sub.1 i) ^ 2) / (ρ_of x_sub.1 (hs_sub x_sub.2)) ^ 2 ≤
            1 / 4 := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
          have hρ_x0 : 0 < ρ_of x_sub.1 (hs_sub x_sub.2) := hρ_pos x_sub.1 (hs_sub x_sub.2)
          have h_each_sq : ∀ i : Fin k, (γ z i - γ x_sub.1 i) ^ 2 ≤
              (ρ_of x_sub.1 (hs_sub x_sub.2) / (2 * (k : ℝ))) ^ 2 := by
            intro i
            have h1 : |γ z i - γ x_sub.1 i| ≤ dist (γ z) (γ x_sub.1) := by
              rw [← Real.dist_eq]; exact dist_le_pi_dist (γ z) (γ x_sub.1) i
            have h2 : |γ z i - γ x_sub.1 i| ≤ ρ_of x_sub.1 (hs_sub x_sub.2) / (2 * (k : ℝ)) :=
              le_trans h1 hx₀_ball'.le
            have h_nn : 0 ≤ ρ_of x_sub.1 (hs_sub x_sub.2) / (2 * (k : ℝ)) := by positivity
            exact sq_le_sq.mpr (by rwa [abs_of_nonneg h_nn])
          have h_sum_le : ∑ i : Fin k, (γ z i - γ x_sub.1 i) ^ 2 ≤
              (k : ℝ) * (ρ_of x_sub.1 (hs_sub x_sub.2) / (2 * (k : ℝ))) ^ 2 := by
            calc
              ∑ i : Fin k, (γ z i - γ x_sub.1 i) ^ 2
                  ≤ ∑ _i : Fin k, (ρ_of x_sub.1 (hs_sub x_sub.2) / (2 * (k : ℝ))) ^ 2 :=
                Finset.sum_le_sum fun i _ => h_each_sq i
              _ = (k : ℝ) * (ρ_of x_sub.1 (hs_sub x_sub.2) / (2 * (k : ℝ))) ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul]
          rw [div_le_iff₀ (sq_pos_of_pos hρ_x0)]
          calc
            ∑ i : Fin k, (γ z i - γ x_sub.1 i) ^ 2
                ≤ (k : ℝ) * (ρ_of x_sub.1 (hs_sub x_sub.2) / (2 * (k : ℝ))) ^ 2 := h_sum_le
            _ = (1 / 4 / (k : ℝ)) * (ρ_of x_sub.1 (hs_sub x_sub.2)) ^ 2 := by
              field_simp [hk_pos.ne']; ring
            _ ≤ (1 / 4) * (ρ_of x_sub.1 (hs_sub x_sub.2)) ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              exact div_le_self (by norm_num) (by exact_mod_cast hk1)
        have h_arg_pos : 0 < 1 - (∑ i : Fin k, (γ z i - γ x_sub.1 i) ^ 2) /
            (ρ_of x_sub.1 (hs_sub x_sub.2)) ^ 2 := by linarith
        dsimp only [smoothstep]
        split_ifs with h0 h1
        · linarith
        · exact one_pos
        · have h_fac : 3 * (1 - (∑ i : Fin k, (γ z i - γ x_sub.1 i) ^ 2) /
                (ρ_of x_sub.1 (hs_sub x_sub.2)) ^ 2) ^ 2 -
              2 * (1 - (∑ i : Fin k, (γ z i - γ x_sub.1 i) ^ 2) /
                (ρ_of x_sub.1 (hs_sub x_sub.2)) ^ 2) ^ 3 =
              (1 - (∑ i : Fin k, (γ z i - γ x_sub.1 i) ^ 2) /
                (ρ_of x_sub.1 (hs_sub x_sub.2)) ^ 2) ^ 2 *
              (3 - 2 * (1 - (∑ i : Fin k, (γ z i - γ x_sub.1 i) ^ 2) /
                (ρ_of x_sub.1 (hs_sub x_sub.2)) ^ 2)) := by ring
          rw [h_fac]
          exact mul_pos (sq_pos_of_pos h_arg_pos) (by linarith)
      have h_mem_attach : x_sub ∈ s_cov.attach := Finset.mem_attach _ _
      rw [hΘ_def]
      have h_single : bumpWeight (γ x_sub.1) (ρ_of x_sub.1 (hs_sub x_sub.2)) (γ z) ≤
          ∑ x ∈ s_cov.attach, bumpWeight (γ x.1) (ρ_of x.1 (hs_sub x.2)) (γ z) :=
        Finset.single_le_sum
          (f := fun x : {x // x ∈ s_cov} => bumpWeight (γ x.1) (ρ_of x.1 (hs_sub x.2)) (γ z))
          (fun x _ => bumpWeight_nonneg) h_mem_attach
      exact lt_of_lt_of_le h_term_pos h_single
    -- Minimum `m₀ > 0` of `Θ(γ z)` on `[a, b]`.
    let f_Θ : ℝ → ℝ := fun z => Θ (γ z)
    have hf_Θ_cont : ContinuousOn f_Θ (Set.Icc a b) := (hΘ_cont.comp hγ_cont).continuousOn
    obtain ⟨z_min, hz_min_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨a, Set.left_mem_Icc.mpr hab⟩ hf_Θ_cont
    let m₀ : ℝ := Θ (γ z_min)
    have hm₀_pos : 0 < m₀ := hΘ_pos_on_icc z_min hz_min_mem
    -- Global `C¹` function `Φ : (Fin k → ℝ) → ℝ`.
    let Φ : (Fin k → ℝ) → ℝ := fun y =>
      if Θ y ≤ m₀ / 3 then 0 else smoothstep (2 * Θ y / m₀ - 1) * Num y / Θ y
    have hΦ_c1 : ∃ Φ' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ,
        (∀ y, HasFDerivAt Φ (Φ' y) y) ∧ Continuous Φ' := by
      let ψ₀ : (Fin k → ℝ) → ℝ := fun y => smoothstep (2 * Θ y / m₀ - 1)
      let ψ₀' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ := fun y =>
        (smoothstepDeriv (2 * Θ y / m₀ - 1) * (2 / m₀)) • Θ' y
      have hψ₀ : ∀ y, HasFDerivAt ψ₀ (ψ₀' y) y := by
        intro y
        have h_lin : HasFDerivAt (fun z => 2 * Θ z / m₀ - 1) ((2 / m₀) • Θ' y) y := by
          have h1 : HasFDerivAt (fun z => (2 / m₀) * Θ z) ((2 / m₀) • Θ' y) y :=
            ((hΘ' y).const_mul (2 / m₀)).congr_fderiv (by ext v; simp [smul_eq_mul])
          have h2 := h1.sub_const 1
          exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by ring)
        refine ((hasDerivAt_smoothstep (2 * Θ y / m₀ - 1)).hasFDerivAt.comp y h_lin).congr_fderiv ?_
        ext v; simp [ψ₀', smul_eq_mul]; ring
      have hψ₀_cont : Continuous ψ₀ := continuous_iff_continuousAt.mpr fun y => (hψ₀ y).continuousAt
      have hψ₀'_cont : Continuous ψ₀' := by
        have h_arg_cont : Continuous (fun y => 2 * Θ y / m₀ - 1) :=
          ((continuous_const.mul hΘ_cont).div_const m₀).sub continuous_const
        exact ((continuous_smoothstepDeriv.comp h_arg_cont).mul continuous_const).smul hΘ'_cont
      let Q : (Fin k → ℝ) → ℝ := fun y => ψ₀ y * Num y / Θ y
      let Q' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ := fun y =>
        ((Θ y)⁻¹ • (ψ₀ y • Num' y + Num y • ψ₀' y)) -
          ((ψ₀ y * Num y / (Θ y) ^ 2) • Θ' y)
      have hQ_deriv : ∀ y, Θ y > m₀ / 3 → HasFDerivAt Φ (Q' y) y := by
        intro y hy
        have hΘ_ne : Θ y ≠ 0 := by linarith
        have h_num : HasFDerivAt (fun z => ψ₀ z * Num z) (ψ₀ y • Num' y + Num y • ψ₀' y) y :=
          (hψ₀ y).mul (hNum' y)
        have h_div : HasFDerivAt Q (Q' y) y := by
          have h_inv : HasFDerivAt (fun z => (Θ z)⁻¹) (-(Θ y ^ 2)⁻¹ • Θ' y) y :=
            ((hasDerivAt_inv hΘ_ne).hasFDerivAt.comp y (hΘ' y)).congr_fderiv
              (by ext v; simp [smul_eq_mul, mul_comm])
          have h := (h_num.mul h_inv).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z => (div_eq_mul_inv (ψ₀ z * Num z) (Θ z)).symm)
          refine h.congr_fderiv ?_
          ext v
          simp [Q', smul_eq_mul]
          field_simp [hΘ_ne]
          ring
        have h_ev : Φ =ᶠ[𝓝 y] Q := by
          have h_open : IsOpen {z | m₀ / 3 < Θ z} := isOpen_lt continuous_const hΘ_cont
          filter_upwards [h_open.mem_nhds hy] with z hz
          have h_not : ¬(Θ z ≤ m₀ / 3) := not_le.mpr hz
          dsimp only [Φ, Q, ψ₀]
          simp [h_not]
        exact h_div.congr_of_eventuallyEq h_ev
      have hΦ_zero : ∀ y, Θ y < m₀ / 2 → HasFDerivAt Φ (0 : (Fin k → ℝ) →L[ℝ] ℝ) y := by
        intro y hy
        have h_open : IsOpen {z | Θ z < m₀ / 2} := isOpen_lt hΘ_cont continuous_const
        have h_ev : Φ =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [h_open.mem_nhds hy] with z hz
          dsimp only [Φ]
          split_ifs with hz_le
          · rfl
          · have h_arg : 2 * Θ z / m₀ - 1 ≤ 0 := by
              rw [sub_nonpos, div_le_one hm₀_pos]
              linarith
            have h_ss : smoothstep (2 * Θ z / m₀ - 1) = 0 := by
              dsimp only [smoothstep]; simp [h_arg]
            simp [h_ss]
        exact (hasFDerivAt_const (0 : ℝ) y :
      HasFDerivAt (fun _ : Fin k → ℝ => (0 : ℝ)) (0 : (Fin k → ℝ) →L[ℝ] ℝ) y).congr_of_eventuallyEq h_ev
      let Φ' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ := fun y =>
        if Θ y ≤ m₀ / 3 then 0 else Q' y
      refine ⟨Φ', fun y => ?_, ?_⟩
      · by_cases hy : Θ y ≤ m₀ / 3
        · have hy_lt : Θ y < m₀ / 2 := by linarith
          simpa [Φ', hy] using hΦ_zero y hy_lt
        · have hy_gt : m₀ / 3 < Θ y := lt_of_not_ge hy
          simpa [Φ', hy] using hQ_deriv y hy_gt
      · rw [continuous_iff_continuousAt]
        intro y
        by_cases hy : Θ y < m₀ / 2
        · have h_open : IsOpen {z | Θ z < m₀ / 2} := isOpen_lt hΘ_cont continuous_const
          have h_ev : Φ' =ᶠ[𝓝 y] fun _ => 0 := by
            filter_upwards [h_open.mem_nhds hy] with z hz
            dsimp only [Φ']
            split_ifs with hz_le
            · rfl
            · have hz_gt : m₀ / 3 < Θ z := lt_of_not_ge hz_le
              exact (hQ_deriv z hz_gt).unique (hΦ_zero z hz)
          exact continuousAt_const.congr h_ev.symm
        · have hy_gt : m₀ / 3 < Θ y := by linarith [not_lt.mp hy]
          have h_open : IsOpen {z | m₀ / 3 < Θ z} := isOpen_lt continuous_const hΘ_cont
          have h_ev : Φ' =ᶠ[𝓝 y] Q' := by
            filter_upwards [h_open.mem_nhds hy_gt] with z hz
            simp [Φ', not_le.mpr hz]
          refine ContinuousAt.congr ?_ h_ev.symm
          have hΘ_ne : Θ y ≠ 0 := by linarith
          have h_inv_cont : ContinuousAt (fun z => (Θ z)⁻¹) y :=
            hΘ_cont.continuousAt.inv₀ hΘ_ne
          have h_sq_inv_cont : ContinuousAt (fun z => ψ₀ z * Num z / (Θ z) ^ 2) y :=
            (hψ₀_cont.continuousAt.mul hNum_cont.continuousAt).div
              (hΘ_cont.continuousAt.pow 2) (pow_ne_zero 2 hΘ_ne)
          exact (h_inv_cont.smul ((hψ₀_cont.continuousAt.smul hNum'_cont.continuousAt).add
            (hNum_cont.continuousAt.smul hψ₀'_cont.continuousAt))).sub
            (h_sq_inv_cont.smul hΘ'_cont.continuousAt)
    obtain ⟨Φ', hΦ', hΦ'_cont⟩ := hΦ_c1
    -- Show `Φ(γ z) = z` for all `z ∈ [a, b]`.
    have hΦ_id : ∀ z ∈ Set.Icc a b, Φ (γ z) = z := by
      intro z hz
      have hz_ge : m₀ ≤ Θ (γ z) := hz_min hz
      have h_not_le : ¬(Θ (γ z) ≤ m₀ / 3) := by linarith
      have h_ss : smoothstep (2 * Θ (γ z) / m₀ - 1) = 1 := by
        have h_arg : 1 ≤ 2 * Θ (γ z) / m₀ - 1 := by
          rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hm₀_pos]
          linarith
        dsimp only [smoothstep]
        split_ifs with h0
        · linarith
        · simp
      have h_Num_eq : Num (γ z) = Θ (γ z) * z := by
        rw [hNum_def, hΘ_def]
        dsimp only
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hw : bumpWeight (γ x.1) (ρ_of x.1 (hs_sub x.2)) (γ z) = 0
        · dsimp only [bumpTerm]
          change bumpWeight (γ x.1) (ρ_of x.1 (hs_sub x.2)) (γ z) *
              φ_of x.1 (hs_sub x.2) (g (ix_of x.1 (hs_sub x.2)) z) =
            bumpWeight (γ x.1) (ρ_of x.1 (hs_sub x.2)) (γ z) * z
          rw [hw, zero_mul, zero_mul]
        · have hz_dist : dist (γ z) (γ x.1) < ρ_of x.1 (hs_sub x.2) := by
            by_contra h_ge
            exact hw (bumpWeight_eq_zero_of_outside (hρ_pos x.1 (hs_sub x.2)) (not_lt.mp h_ge))
          have h_inv_eq := hφ_inv x.1 (hs_sub x.2) z hz hz_dist
          dsimp only [bumpTerm]
          change bumpWeight (γ x.1) (ρ_of x.1 (hs_sub x.2)) (γ z) *
              φ_of x.1 (hs_sub x.2) (g (ix_of x.1 (hs_sub x.2)) z) =
            bumpWeight (γ x.1) (ρ_of x.1 (hs_sub x.2)) (γ z) * z
          rw [h_inv_eq]
      have h_ne : Θ (γ z) ≠ 0 := by linarith
      dsimp only [Φ]
      simp only [h_not_le, ↓reduceIte, h_ss, one_mul, h_Num_eq,
        mul_div_cancel_left₀ z h_ne]
    -- By `uniqueDiffOn_Icc hab_lt`, `Φ'(γ z) (γ' z) = 1` on `[a, b]`.
    have hΦ_deriv_id : ∀ z ∈ Set.Icc a b, Φ' (γ z) (fun i => deriv (g i) z) = 1 := by
      intro z hz
      have h_comp : HasDerivAt (fun s => Φ (γ s)) (Φ' (γ z) (fun i => deriv (g i) z)) z :=
        ((hΦ' (γ z)).comp z (hγ_deriv z).hasFDerivAt).hasDerivAt.congr_deriv (by simp)
      have h_within : HasDerivWithinAt (fun s => Φ (γ s)) 1 (Set.Icc a b) z :=
        (hasDerivAt_id' z).hasDerivWithinAt.congr (fun s hs => hΦ_id s hs) (hΦ_id z hz)
      rw [← h_comp.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab_lt z hz),
        h_within.derivWithin (uniqueDiffOn_Icc hab_lt z hz)]
    -- Rescale each coordinate `g i` on `[a, b]` into `[0, 1]`.
    have h_bounds : ∀ i : Fin k, ∃ m L : ℝ, 0 < L ∧
        ∀ z ∈ Set.Icc a b, m ≤ g i z ∧ g i z ≤ m + L := by
      intro i
      have hi_cont : ContinuousOn (g i) (Set.Icc a b) := (hA_c1 (g i) (hgA i)).continuous.continuousOn
      obtain ⟨z_min_i, _, hz_min_i⟩ := isCompact_Icc.exists_isMinOn
        ⟨a, Set.left_mem_Icc.mpr hab⟩ hi_cont
      obtain ⟨z_max_i, _, hz_max_i⟩ := isCompact_Icc.exists_isMaxOn
        ⟨a, Set.left_mem_Icc.mpr hab⟩ hi_cont
      let m := g i z_min_i
      let L := max (g i z_max_i - m) 1
      refine ⟨m, L, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz => ?_⟩
      refine ⟨hz_min_i hz, ?_⟩
      have : g i z - m ≤ L := le_trans (sub_le_sub_right (hz_max_i hz) m) (le_max_left _ _)
      linarith
    choose m_of L_of hL_pos hmL_bound using h_bounds
    let h : Fin k → ℝ → ℝ := fun i => (L_of i)⁻¹ • (g i - algebraMap ℝ (ℝ → ℝ) (m_of i))
    have hhA : ∀ i : Fin k, h i ∈ A := fun i =>
      A.smul_mem (A.sub_mem (hgA i) (A.algebraMap_mem (m_of i))) (L_of i)⁻¹
    have hh_val : ∀ i : Fin k, ∀ z : ℝ, h i z = (g i z - m_of i) / L_of i := by
      intro i z
      simp [h, div_eq_mul_inv, mul_comm]
    have hh_01 : ∀ i : Fin k, ∀ z ∈ Set.Icc a b, h i z ∈ Set.Icc (0 : ℝ) 1 := by
      intro i z hz
      rw [hh_val]
      have hb := hmL_bound i z hz
      have hL := hL_pos i
      exact ⟨div_nonneg (sub_nonneg.mpr hb.1) hL.le,
        div_le_one_of_le₀ (by linarith [hb.2]) hL.le⟩
    have hh_deriv : ∀ i : Fin k, ∀ z : ℝ, HasDerivAt (h i) (deriv (g i) z / L_of i) z := by
      intro i z
      have hg_hd : HasDerivAt (g i) (deriv (g i) z) z :=
        ((hA_c1 (g i) (hgA i)).differentiable (by norm_num) z).hasDerivAt
      have h_eq : h i = fun s => (g i s - m_of i) / L_of i := funext (hh_val i)
      rw [h_eq]
      exact (hg_hd.sub_const (m_of i)).div_const (L_of i)
    -- Bound `∑ i, |deriv (g i) z / L_of i|` on `[a, b]`.
    have h_deriv_sum_cont : Continuous (fun z => ∑ i : Fin k, |deriv (g i) z / L_of i|) :=
      continuous_finset_sum' Finset.univ fun i _ =>
        ((ContDiff.continuous_deriv (hA_c1 (g i) (hgA i)) (by norm_num)).div_const (L_of i)).abs
    obtain ⟨z_dmax, hz_dmax_mem, hz_dmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨a, Set.left_mem_Icc.mpr hab⟩ h_deriv_sum_cont.continuousOn
    let D : ℝ := max (∑ i : Fin k, |deriv (g i) z_dmax / L_of i|) 1
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hD_bound : ∀ z ∈ Set.Icc a b, (∑ i : Fin k, |deriv (g i) z / L_of i|) ≤ D :=
      fun z hz => le_trans (hz_dmax hz) (le_max_left _ _)
    -- Apply `bernsteinPoly_C1_approx` to `F y := Φ (fun i => m_of i + L_of i * y i)`.
    let σ : (Fin k → ℝ) → (Fin k → ℝ) := fun y i => m_of i + L_of i * y i
    let σ_lin : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
      ContinuousLinearMap.pi fun i => L_of i • ContinuousLinearMap.proj (R := ℝ) i
    have hσ_deriv : ∀ y : Fin k → ℝ, HasFDerivAt σ σ_lin y := by
      intro y
      rw [hasFDerivAt_pi]
      intro i
      have h1 : HasDerivAt (fun t : ℝ => m_of i + L_of i * t) (L_of i) (y i) :=
        ((hasDerivAt_const (y i) (m_of i)).add
          ((hasDerivAt_id' (y i)).const_mul (L_of i))).congr_deriv (by ring)
      have h2 := h1.hasFDerivAt.comp y (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt
      exact h2.congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
    let F : (Fin k → ℝ) → ℝ := fun y => Φ (σ y)
    let F' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ := fun y => (Φ' (σ y)).comp σ_lin
    have hF_deriv : ∀ y : Fin k → ℝ, HasFDerivAt F (F' y) y :=
      fun y => (hΦ' (σ y)).comp y (hσ_deriv y)
    have hF'_cont : Continuous F' := by
      have hσ_cont : Continuous σ :=
        continuous_pi fun i => continuous_const.add (continuous_const.mul (continuous_apply i))
      exact (ContinuousLinearMap.compL ℝ (Fin k → ℝ) (Fin k → ℝ) ℝ).continuous₂.comp₂
        (hΦ'_cont.comp hσ_cont) continuous_const
    let δ' : ℝ := min ε (ε / (2 * D))
    have hδ'_pos : 0 < δ' := lt_min hε (div_pos hε (by positivity))
    obtain ⟨n, hn1, h_approx⟩ := bernsteinPoly_C1_approx F F' hF_deriv hF'_cont hδ'_pos
    let u : ℝ → ℝ := fun z => bernsteinPoly k n F (fun i => h i z)
    have huA : u ∈ A := bernsteinPoly_mem_subalgebra A k n F h hhA
    refine ⟨u, huA, fun z hz => ?_⟩
    have hz_cube : (fun i => h i z) ∈ Set.univ.pi (fun _ : Fin k => Set.Icc (0 : ℝ) 1) :=
      fun i _ => hh_01 i z hz
    have h_app := h_approx (fun i => h i z) hz_cube
    have h_σ_h : σ (fun i => h i z) = γ z := by
      ext i
      dsimp only [σ, γ]
      rw [hh_val]
      field_simp [(hL_pos i).ne']
      ring
    have hF_val : F (fun i => h i z) = z := by
      dsimp only [F]
      rw [h_σ_h, hΦ_id z hz]
    have hu_deriv : HasDerivAt u
        (∑ j : Fin k, partialBernstein k n F j (fun i => h i z) * (deriv (g j) z / L_of j)) z :=
      hasDerivAt_bernsteinPoly_comp hn1 F (fun i => hh_deriv i z)
    have h_sum_F' : ∑ j : Fin k, F' (fun i => h i z) (Pi.single j 1) * (deriv (g j) z / L_of j) =
        1 := by
      have h_lin : ∑ j : Fin k, (deriv (g j) z / L_of j) • (σ_lin (Pi.single j 1)) =
          fun i => deriv (g i) z := by
        ext i
        simp [σ_lin, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, mul_one]
          field_simp [(hL_pos i).ne']
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      calc
        ∑ j : Fin k, F' (fun i => h i z) (Pi.single j 1) * (deriv (g j) z / L_of j)
            = ∑ j : Fin k, Φ' (γ z) ((deriv (g j) z / L_of j) • σ_lin (Pi.single j 1)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [F']
          rw [h_σ_h, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul, mul_comm]
        _ = Φ' (γ z) (∑ j : Fin k, (deriv (g j) z / L_of j) • σ_lin (Pi.single j 1)) := by
          rw [← map_sum]
        _ = Φ' (γ z) (fun i => deriv (g i) z) := by rw [h_lin]
        _ = 1 := hΦ_deriv_id z hz
    refine ⟨?_, ?_⟩
    · dsimp only [u]
      nth_rw 2 [← hF_val]
      exact lt_of_lt_of_le h_app.1 (min_le_left _ _)
    · rw [hu_deriv.deriv, ← h_sum_F', ← Finset.sum_sub_distrib]
      have h_abs : |∑ j : Fin k, (partialBernstein k n F j (fun i => h i z) *
            (deriv (g j) z / L_of j) -
            F' (fun i => h i z) (Pi.single j 1) * (deriv (g j) z / L_of j))| ≤
          ∑ j : Fin k, |partialBernstein k n F j (fun i => h i z) -
            F' (fun i => h i z) (Pi.single j 1)| * |deriv (g j) z / L_of j| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← sub_mul, abs_mul]
      have h_sum_strict : ∑ j : Fin k, |partialBernstein k n F j (fun i => h i z) -
            F' (fun i => h i z) (Pi.single j 1)| * |deriv (g j) z / L_of j| < ε := by
        calc
          ∑ j : Fin k, |partialBernstein k n F j (fun i => h i z) -
                F' (fun i => h i z) (Pi.single j 1)| * |deriv (g j) z / L_of j|
              ≤ ∑ j : Fin k, δ' * |deriv (g j) z / L_of j| :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (h_app.2 j).le (abs_nonneg _)
          _ = δ' * ∑ j : Fin k, |deriv (g j) z / L_of j| := by rw [← Finset.mul_sum]
          _ ≤ (ε / (2 * D)) * D :=
            mul_le_mul (min_le_right _ _) (hD_bound z hz)
              (Finset.sum_nonneg fun j _ => abs_nonneg _) (div_pos hε (by positivity)).le
          _ = ε / 2 := by field_simp [hD_pos.ne']
          _ < ε := by linarith
      exact lt_of_le_of_lt h_abs h_sum_strict

end C1Embedding

section MainTheorem

/-- **Nachbin's theorem** (1D `C¹` Stone-Weierstrass theorem):
Let `a ≤ b` and let `A` be a unital subalgebra of `ℝ → ℝ` consisting of `C¹` functions that
separates points of `[a, b]` and has a nonvanishing derivative at every point of `[a, b]`.
Then every `C¹` function `f : ℝ → ℝ` can be approximated arbitrarily closely on `[a, b]` in the
`C¹`-norm (`|g x - f x| < ε` and `|deriv g x - deriv f x| < ε`) by elements `g ∈ A`. -/
theorem nachbin_theorem {a b : ℝ} (hab : a ≤ b)
    (A : Subalgebra ℝ (ℝ → ℝ))
    (hA_c1 : ∀ g ∈ A, ContDiff ℝ 1 g)
    (hA_sep : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≠ y → ∃ g ∈ A, g x ≠ g y)
    (hA_deriv : ∀ x ∈ Set.Icc a b, ∃ g ∈ A, deriv g x ≠ 0)
    (f : ℝ → ℝ) (hf_c1 : ContDiff ℝ 1 f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ A, ∀ x ∈ Set.Icc a b, |g x - f x| < ε ∧ |deriv g x - deriv f x| < ε := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · obtain ⟨h₀, hh₀A, hh₀_deriv⟩ := hA_deriv a (Set.left_mem_Icc.mpr le_rfl)
    let c : ℝ := deriv f a / deriv h₀ a
    let g : ℝ → ℝ := algebraMap ℝ (ℝ → ℝ) (f a) + c • (h₀ - algebraMap ℝ (ℝ → ℝ) (h₀ a))
    have hgA : g ∈ A :=
      A.add_mem (A.algebraMap_mem (f a))
        (A.smul_mem (A.sub_mem hh₀A (A.algebraMap_mem (h₀ a))) c)
    refine ⟨g, hgA, ?_⟩
    intro x hx
    rw [Set.Icc_self, Set.mem_singleton_iff] at hx
    subst hx
    have hg_val : g x = f x := by simp [g]
    have hg_deriv : deriv g x = deriv f x := by
      have h_hd : HasDerivAt g (0 + c * (deriv h₀ x - 0)) x := by
        have h1 : HasDerivAt (fun _ : ℝ => f x) 0 x := hasDerivAt_const x (f x)
        have h2 : HasDerivAt h₀ (deriv h₀ x) x :=
          ((hA_c1 h₀ hh₀A).differentiable (by norm_num) x).hasDerivAt
        have h3 : HasDerivAt (fun _ : ℝ => h₀ x) 0 x := hasDerivAt_const x (h₀ x)
        exact h1.add ((h2.sub h3).const_mul c)
      rw [h_hd.deriv]
      simp [c, hh₀_deriv]
    rw [hg_val, hg_deriv, sub_self, sub_self, abs_zero]
    exact ⟨hε, hε⟩
  · -- Nondegenerate case `a < b`: approximate `f` in `C¹([a, b])` by a 1D Bernstein polynomial `P`
    -- and compose `P` with `u ∈ A` close to `id` in `C¹([a, b])`.
    let L : ℝ := b - a
    have hL_pos : 0 < L := sub_pos.mpr hab_lt
    let F : (Fin 1 → ℝ) → ℝ := fun y => f (a + L * y 0)
    let F' : (Fin 1 → ℝ) → (Fin 1 → ℝ) →L[ℝ] ℝ := fun y =>
      (L * deriv f (a + L * y 0)) • ContinuousLinearMap.proj (R := ℝ) 0
    have hF_deriv : ∀ y : Fin 1 → ℝ, HasFDerivAt F (F' y) y := by
      intro y
      have hf_hd : HasDerivAt f (deriv f (a + L * y 0)) (a + L * y 0) :=
        (hf_c1.differentiable (by norm_num) _).hasDerivAt
      have h_lin : HasFDerivAt (fun z : Fin 1 → ℝ => a + L * z 0)
          (L • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)) y := by
        have h1 : HasDerivAt (fun t : ℝ => a + L * t) L (y 0) := by
          exact ((hasDerivAt_const (y 0) a).add
            ((hasDerivAt_id' (y 0)).const_mul L)).congr_deriv (by ring)
        refine (h1.hasFDerivAt.comp y
          (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_
        ext v; simp [smul_eq_mul]; ring
      exact (hf_hd.hasFDerivAt.comp y h_lin).congr_fderiv (by
        ext v; simp [F', smul_eq_mul]; ring)
    have hF'_cont : Continuous F' := by
      have hf'_cont : Continuous (deriv f) := ContDiff.continuous_deriv hf_c1 (by norm_num)
      have h_arg : Continuous (fun y : Fin 1 → ℝ => a + L * y 0) :=
        continuous_const.add (continuous_const.mul (continuous_apply 0))
      exact (continuous_const.mul (hf'_cont.comp h_arg)).smul continuous_const
    obtain ⟨n, hn1, hP_approx⟩ := bernsteinPoly_C1_approx F F' hF_deriv hF'_cont
      (lt_min (by linarith : 0 < ε / 2) (mul_pos (by linarith : 0 < ε / 2) hL_pos))
    let P : ℝ → ℝ := fun t => bernsteinPoly 1 n F (fun _ => (t - a) / L)
    let P' : ℝ → ℝ := fun t => partialBernstein 1 n F 0 (fun _ => (t - a) / L) / L
    have hP_deriv : ∀ t : ℝ, HasDerivAt P (P' t) t := by
      intro t
      have h_lin : ∀ _ : Fin 1, HasDerivAt (fun s : ℝ => (s - a) / L) (1 / L) t :=
        fun _ => ((hasDerivAt_id' t).sub_const a).div_const L
      have h_comp := hasDerivAt_bernsteinPoly_comp hn1 F h_lin
      exact h_comp.congr_deriv (by simp [P', div_eq_mul_inv])
    -- Bound `P'` and its uniform continuity on `[a - 1, b + 1]`.
    have hP'_cont : Continuous P' := by
      have h_cont_partial : Continuous fun t =>
          partialBernstein 1 n F 0 (fun _ => (t - a) / L) := by
        dsimp only [partialBernstein]
        refine continuous_finset_sum' Finset.univ fun α _ => ?_
        have h_arg : Continuous (fun t : ℝ => (t - a) / L) :=
          (continuous_id.sub continuous_const).div_const L
        have h_bb : ∀ m k : ℕ, Continuous (fun s : ℝ => bernsteinBasis m k s) := by
          intro m k
          dsimp only [bernsteinBasis]
          exact (continuous_const.mul (continuous_pow _)).mul
            ((continuous_const.sub continuous_id).pow _)
        refine (continuous_const.mul (continuous_finset_prod' (Finset.univ.erase (0 : Fin 1))
          (f := fun j t => bernsteinBasis n (α j) ((t - a) / L)) fun j _ =>
            (h_bb _ _).comp h_arg)).mul ?_
        refine continuous_const.mul ?_
        have h_if1 : Continuous fun t =>
            if (α 0 : ℕ) = 0 then (0 : ℝ) else bernsteinBasis (n - 1) ((α 0 : ℕ) - 1) ((t - a) / L) := by
          by_cases h0 : (α 0 : ℕ) = 0 <;> simp [h0, continuous_const]
          exact (h_bb (n - 1) ((α 0 : ℕ) - 1)).comp h_arg
        have h_if2 : Continuous fun t =>
            if (α 0 : ℕ) = n then (0 : ℝ) else bernsteinBasis (n - 1) (α 0 : ℕ) ((t - a) / L) := by
          by_cases hn0 : (α 0 : ℕ) = n <;> simp [hn0, continuous_const]
          exact (h_bb (n - 1) (α 0 : ℕ)).comp h_arg
        exact h_if1.sub h_if2
      exact h_cont_partial.div_const L
    obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨a, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩ hP'_cont.abs.continuousOn
      (s := Set.Icc (a - 1) (b + 1))
    let M_P : ℝ := max |P' t_max| 1
    have hMP_pos : 0 < M_P := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hMP_bound : ∀ t ∈ Set.Icc (a - 1) (b + 1), |P' t| ≤ M_P :=
      fun t ht => le_trans (ht_max ht) (le_max_left _ _)
    have hP'_unif : UniformContinuousOn P' (Set.Icc (a - 1) (b + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hP'_cont.continuousOn
    obtain ⟨δ₀, hδ₀_pos, hP'_δ⟩ := Metric.uniformContinuousOn_iff.mp hP'_unif (ε / 4) (by linarith)
    let δ : ℝ := min 1 (min δ₀ (min (ε / (4 * M_P)) (ε / (4 * M_P))))
    have hδ_pos : 0 < δ := lt_min one_pos (lt_min hδ₀_pos (lt_min (div_pos hε (by positivity))
      (div_pos hε (by positivity))))
    obtain ⟨u, huA, hu_approx⟩ := approx_id_C1 hab A hA_c1 hA_sep hA_deriv hδ_pos
    let g : ℝ → ℝ := fun x => P (u x)
    have hgA : g ∈ A := by
      let h₁ : Fin 1 → ℝ → ℝ := fun _ => L⁻¹ • (u - algebraMap ℝ (ℝ → ℝ) a)
      have hh₁A : ∀ i : Fin 1, h₁ i ∈ A := fun _ =>
        A.smul_mem (A.sub_mem huA (A.algebraMap_mem a)) L⁻¹
      have h_eq : g = fun x => bernsteinPoly 1 n F (fun i => h₁ i x) := by
        ext x
        simp [g, P, h₁, div_eq_mul_inv, mul_comm]
      rw [h_eq]
      exact bernsteinPoly_mem_subalgebra A 1 n F h₁ hh₁A
    refine ⟨g, hgA, fun x hx => ?_⟩
    have hx_big : x ∈ Set.Icc (a - 1) (b + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hu_close := hu_approx x hx
    have hux_lt1 : |u x - x| < 1 := lt_of_lt_of_le hu_close.1 (min_le_left _ _)
    have hux_big : u x ∈ Set.Icc (a - 1) (b + 1) := by
      have := abs_lt.mp hux_lt1
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_cube : (fun _ : Fin 1 => (x - a) / L) ∈
        Set.univ.pi (fun _ : Fin 1 => Set.Icc (0 : ℝ) 1) := by
      intro _ _
      exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hL_pos.le,
        div_le_one_of_le₀ (by linarith [hx.2]) hL_pos.le⟩
    have hPx_app := hP_approx (fun _ => (x - a) / L) hx_cube
    have hFx_val : F (fun _ => (x - a) / L) = f x := by
      dsimp only [F]
      congr 1
      field_simp [hL_pos.ne']
      ring
    have hF'x_val : F' (fun _ => (x - a) / L) (Pi.single 0 1) / L = deriv f x := by
      dsimp only [F']
      simp [ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      have h_arg : a + L * ((x - a) / L) = x := by field_simp [hL_pos.ne']; ring
      rw [h_arg]
      field_simp [hL_pos.ne']
    -- `C⁰` bound: `|P(u x) - f x| ≤ |P(u x) - P x| + |P x - f x| < ε`
    have h_c0_P : |P (u x) - P x| < ε / 2 := by
      by_cases hux_eq : u x = x
      · simp [hux_eq]; linarith
      · let lo := min (u x) x
        let hi := max (u x) x
        have h_lohi : lo < hi := by
          rcases lt_or_gt_of_ne hux_eq with hlt | hgt
          · simp [lo, hi, hlt]
          · simp [lo, hi, hgt]
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope P P' h_lohi
          (fun t _ => (hP_deriv t).continuousAt.continuousWithinAt) (fun t _ => hP_deriv t)
        have hξ_big : ξ ∈ Set.Icc (a - 1) (b + 1) := by
          have h1 : a - 1 ≤ lo := le_min hux_big.1 hx_big.1
          have h2 : hi ≤ b + 1 := max_le hux_big.2 hx_big.2
          exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
        have h_diff_eq : |P (u x) - P x| = |P' ξ| * |u x - x| := by
          have h_slope_eq : P hi - P lo = P' ξ * (hi - lo) := by
            rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr h_lohi.ne')]
          rcases le_total (u x) x with hle | hle
          · have hlo : lo = u x := min_eq_left hle
            have hhi : hi = x := max_eq_right hle
            rw [hlo, hhi] at h_slope_eq
            have h_neg : P (u x) - P x = -(P' ξ * (x - u x)) := by linarith
            rw [h_neg, abs_neg, abs_mul, abs_sub_comm]
          · have hlo : lo = x := min_eq_right hle
            have hhi : hi = u x := max_eq_left hle
            rw [hlo, hhi] at h_slope_eq
            rw [h_slope_eq, abs_mul]
        rw [h_diff_eq]
        have h_bd : |P' ξ| * |u x - x| ≤ M_P * (ε / (4 * M_P)) :=
          mul_le_mul (hMP_bound ξ hξ_big)
            (le_trans hu_close.1.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
              (min_le_left _ _)))) (abs_nonneg _) hMP_pos.le
        have h_q : M_P * (ε / (4 * M_P)) = ε / 4 := by field_simp [hMP_pos.ne']
        linarith
    -- `C¹` bound
    have h_c1_g : |deriv g x - deriv f x| < ε := by
      have hu_hd : HasDerivAt u (deriv u x) x :=
        ((hA_c1 u huA).differentiable (by norm_num) x).hasDerivAt
      have hg_hd : HasDerivAt g (P' (u x) * deriv u x) x :=
        ((hP_deriv (u x)).hasFDerivAt.comp x hu_hd.hasFDerivAt).hasDerivAt.congr_deriv
          (by simp [mul_comm])
      rw [hg_hd.deriv]
      have h_split : P' (u x) * deriv u x - deriv f x =
          P' (u x) * (deriv u x - 1) + (P' (u x) - P' x) + (P' x - deriv f x) := by ring
      rw [h_split]
      have h1 : |P' (u x) * (deriv u x - 1)| ≤ ε / 4 := by
        rw [abs_mul]
        have h_le : |P' (u x)| * |deriv u x - 1| ≤ M_P * (ε / (4 * M_P)) :=
          mul_le_mul (hMP_bound (u x) hux_big)
            (le_trans hu_close.2.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
              (min_le_right _ _)))) (abs_nonneg _) hMP_pos.le
        have h_q : M_P * (ε / (4 * M_P)) = ε / 4 := by field_simp [hMP_pos.ne']
        linarith
      have h2 : |P' (u x) - P' x| < ε / 4 := by
        rw [← Real.dist_eq]
        refine hP'_δ (u x) hux_big x hx_big ?_
        rw [Real.dist_eq]
        exact lt_of_lt_of_le hu_close.1 (le_trans (min_le_right _ _) (min_le_left _ _))
      have h3 : |P' x - deriv f x| < ε / 2 := by
        rw [← hF'x_val, ← sub_div, abs_div, abs_of_pos hL_pos]
        rw [div_lt_iff₀ hL_pos]
        exact lt_of_lt_of_le (hPx_app.2 0) (min_le_right _ _)
      have h_tri := abs_add_three (P' (u x) * (deriv u x - 1)) (P' (u x) - P' x) (P' x - deriv f x)
      linarith
    exact ⟨lt_of_le_of_lt (abs_sub_le (P (u x)) (P x) (f x)) (by
      have hPx0 : |P x - f x| < ε / 2 := by
        rw [← hFx_val]
        exact lt_of_lt_of_le hPx_app.1 (min_le_left _ _)
      linarith), h_c1_g⟩

end MainTheorem

end NachbinTheorem
