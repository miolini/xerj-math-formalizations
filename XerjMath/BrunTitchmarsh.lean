module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Arithmetic Large Sieve and the Brun–Titchmarsh Theorem

This file formalizes Gallagher's Sobolev inequality, the analytic and arithmetic Large Sieve
inequalities, the Large Sieve sifting inequality for sets avoiding residue classes modulo primes,
and the Brun–Titchmarsh upper bound for primes in arithmetic progressions.

## Main declarations

* `BrunTitchmarsh.e`: the additive character `x ↦ exp(2π i x)`.
* `BrunTitchmarsh.gallagher_sobolev`: Gallagher's Sobolev inequality on an interval `[x - δ/2, x + δ/2]`.
* `BrunTitchmarsh.analytic_large_sieve`: the analytic Large Sieve for `δ`-spaced points mod `1`.
* `BrunTitchmarsh.arithmetic_large_sieve`: the arithmetic Large Sieve over Farey fractions `b / r` with `r ≤ Q`.
* `BrunTitchmarsh.sifting_large_sieve`: the Large Sieve sifting bound for sets avoiding `ω(p)` classes mod `p`.
* `BrunTitchmarsh.brun_titchmarsh_large_sieve`: Brun–Titchmarsh upper bound for primes in `[x, x + y]`
  congruent to `a (mod q)` deduced from the arithmetic Large Sieve.
-/

@[expose] public section

open Complex MeasureTheory Finset
open scoped BigOperators

namespace BrunTitchmarsh

/-- The standard additive character `e(x) = exp(2π i x)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

@[fun_prop]
lemma continuous_e : Continuous e := by
  unfold e
  fun_prop

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_sub (x y : ℝ) : e (x - y) = e x * star (e y) := by
  simp only [e, Complex.ofReal_sub, mul_sub, Complex.exp_sub, Complex.star_def,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat,
    mul_neg, neg_mul]
  rw [Complex.exp_neg, div_eq_mul_inv]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp only [e]
  rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = ↑(2 * Real.pi * x) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma e_int_eq_one (k : ℤ) : e (k : ℝ) = 1 := by
  simp only [e]
  rw [show (2 * Real.pi * Complex.I * (k : ℝ) : ℂ) = k * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_periodic (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add, e_int_eq_one, mul_one]

lemma hasDerivAt_e_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ => e (c * t)) ((2 * Real.pi * Complex.I * c) * e (c * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * c) * (t : ℂ))
      (2 * Real.pi * Complex.I * c) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * Real.pi * Complex.I * c)
  have h2 := (Complex.hasDerivAt_exp (2 * Real.pi * Complex.I * c * x)).comp x h1
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
  · simp only [e, Function.comp_apply]
    congr 1
    push_cast
    ring
  · simp only [e]
    rw [mul_comm]
    congr 2
    push_cast
    ring

lemma integral_e_int_eq (k : ℤ) :
    ∫ t in (0 : ℝ)..1, e ((k : ℝ) * t) = if k = 0 then (1 : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [e]
  · have hk0 : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hk
    have h_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => e ((k : ℝ) * s) / (2 * Real.pi * Complex.I * k))
          (e ((k : ℝ) * t)) t := by
      intro t _
      exact ((hasDerivAt_e_mul k t).div_const _).congr_deriv (by
        field_simp [hk0]; exact mul_comm _ _)
    have h_cont : Continuous (fun t : ℝ => e ((k : ℝ) * t)) :=
      Complex.continuous_exp.comp (by fun_prop)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (h_cont.intervalIntegrable 0 1)]
    simp only [mul_one, mul_zero, e_int_eq_one, show e 0 = 1 by simp [e], sub_self]

section GallagherSobolev

/-- **Gallagher's Sobolev lemma**: for a `C¹` function `f : ℝ → ℂ` on `[x - δ/2, x + δ/2]` (`0 < δ`),
`‖f x‖ ≤ (1 / δ) * ∫_{x - δ/2}^{x + δ/2} ‖f t‖ dt + (1 / 2) * ∫_{x - δ/2}^{x + δ/2} ‖f' t‖ dt`. -/
theorem gallagher_sobolev {f f' : ℝ → ℂ} {x δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ t ∈ Set.Icc (x - δ / 2) (x + δ / 2), HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (x - δ / 2) (x + δ / 2))) :
    ‖f x‖ ≤ (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) +
      (1 / 2) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖f' t‖) := by
  have ha : x - δ / 2 ≤ x := by linarith
  have hb : x ≤ x + δ / 2 := by linarith
  have hf_cont : ContinuousOn f (Set.Icc (x - δ / 2) (x + δ / 2)) := fun t ht =>
    (hf t ht).continuousAt.continuousWithinAt
  have h_int_f' : IntervalIntegrable (fun t => ‖f' t‖) volume (x - δ / 2) (x + δ / 2) :=
    (hf'.norm).intervalIntegrable_of_Icc (by linarith)
  have h_int_f : IntervalIntegrable (fun t => ‖f t‖) volume (x - δ / 2) (x + δ / 2) :=
    (hf_cont.norm).intervalIntegrable_of_Icc (by linarith)
  have h_left : ∀ t ∈ Set.Icc (x - δ / 2) x,
      ‖f x‖ ≤ ‖f t‖ + ∫ u in (x - δ / 2)..x, ‖f' u‖ := by
    intro t ht
    have h_ftc : ∫ u in t..x, f' u = f x - f t := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
      · intro u hu
        rw [Set.uIcc_of_le ht.2] at hu
        exact hf u ⟨le_trans ht.1 hu.1, le_trans hu.2 hb⟩
      · exact (hf'.mono (Set.Icc_subset_Icc ht.1 hb)).intervalIntegrable_of_Icc ht.2
    have h_eq : f x = f t + ∫ u in t..x, f' u := by rw [h_ftc]; abel
    calc ‖f x‖ ≤ ‖f t‖ + ‖∫ u in t..x, f' u‖ := by rw [h_eq]; exact norm_add_le _ _
      _ ≤ ‖f t‖ + ∫ u in t..x, ‖f' u‖ := by
          gcongr
          exact intervalIntegral.norm_integral_le_integral_norm ht.2
      _ ≤ ‖f t‖ + ∫ u in (x - δ / 2)..x, ‖f' u‖ := by
          gcongr
          exact intervalIntegral.integral_mono_interval ht.1 ht.2 (le_refl x)
            (Filter.Eventually.of_forall fun u => norm_nonneg _)
            (h_int_f'.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
              (Set.mem_uIcc.mpr (Or.inl ⟨ha, hb⟩))))
  have h_right : ∀ t ∈ Set.Icc x (x + δ / 2),
      ‖f x‖ ≤ ‖f t‖ + ∫ u in x..(x + δ / 2), ‖f' u‖ := by
    intro t ht
    have h_ftc : ∫ u in x..t, f' u = f t - f x := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
      · intro u hu
        rw [Set.uIcc_of_le ht.1] at hu
        exact hf u ⟨le_trans ha hu.1, le_trans hu.2 ht.2⟩
      · exact (hf'.mono (Set.Icc_subset_Icc ha ht.2)).intervalIntegrable_of_Icc ht.1
    have h_eq : f x = f t - ∫ u in x..t, f' u := by rw [h_ftc]; abel
    calc ‖f x‖ ≤ ‖f t‖ + ‖∫ u in x..t, f' u‖ := by rw [h_eq]; exact norm_sub_le _ _
      _ ≤ ‖f t‖ + ∫ u in x..t, ‖f' u‖ := by
          gcongr
          exact intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ‖f t‖ + ∫ u in x..(x + δ / 2), ‖f' u‖ := by
          gcongr
          exact intervalIntegral.integral_mono_interval (le_refl x) ht.1 ht.2
            (Filter.Eventually.of_forall fun u => norm_nonneg _)
            (h_int_f'.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨ha, hb⟩))
              Set.right_mem_uIcc))
  have h_int_left : (δ / 2) * ‖f x‖ ≤
      (∫ t in (x - δ / 2)..x, ‖f t‖) + (δ / 2) * ∫ u in (x - δ / 2)..x, ‖f' u‖ := by
    have h_sub_l : Set.uIcc (x - δ / 2) x ⊆ Set.uIcc (x - δ / 2) (x + δ / 2) :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨ha, hb⟩))
    have h1 := intervalIntegral.integral_mono_on ha
      intervalIntegrable_const ((h_int_f.mono_set h_sub_l).add intervalIntegrable_const) h_left
    simp only [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add (h_int_f.mono_set h_sub_l) intervalIntegrable_const] at h1
    linarith
  have h_int_right : (δ / 2) * ‖f x‖ ≤
      (∫ t in x..(x + δ / 2), ‖f t‖) + (δ / 2) * ∫ u in x..(x + δ / 2), ‖f' u‖ := by
    have h_sub_r : Set.uIcc x (x + δ / 2) ⊆ Set.uIcc (x - δ / 2) (x + δ / 2) :=
      Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨ha, hb⟩)) Set.right_mem_uIcc
    have h1 := intervalIntegral.integral_mono_on hb
      intervalIntegrable_const ((h_int_f.mono_set h_sub_r).add intervalIntegrable_const) h_right
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
      intervalIntegral.integral_add (h_int_f.mono_set h_sub_r) intervalIntegrable_const] at h1
    linarith
  have h_sum : δ * ‖f x‖ ≤
      (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) + (δ / 2) * ∫ u in (x - δ / 2)..(x + δ / 2), ‖f' u‖ := by
    have h_sub_l : Set.uIcc (x - δ / 2) x ⊆ Set.uIcc (x - δ / 2) (x + δ / 2) :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨ha, hb⟩))
    have h_sub_r : Set.uIcc x (x + δ / 2) ⊆ Set.uIcc (x - δ / 2) (x + δ / 2) :=
      Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨ha, hb⟩)) Set.right_mem_uIcc
    have h_f_split := intervalIntegral.integral_add_adjacent_intervals
      (h_int_f.mono_set h_sub_l) (h_int_f.mono_set h_sub_r)
    have h_f'_split := intervalIntegral.integral_add_adjacent_intervals
      (h_int_f'.mono_set h_sub_l) (h_int_f'.mono_set h_sub_r)
    rw [← h_f_split, ← h_f'_split, mul_add]
    linarith
  have h_div : ‖f x‖ ≤ (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) +
      (1 / 2) * ∫ u in (x - δ / 2)..(x + δ / 2), ‖f' u‖ := by
    calc ‖f x‖ = (δ * ‖f x‖) / δ := by field_simp [hδ.ne']
      _ ≤ ((∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) +
            (δ / 2) * ∫ u in (x - δ / 2)..(x + δ / 2), ‖f' u‖) / δ :=
          div_le_div_of_nonneg_right h_sum hδ.le
      _ = (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) +
            (1 / 2) * ∫ u in (x - δ / 2)..(x + δ / 2), ‖f' u‖ := by
          field_simp [hδ.ne']
  exact h_div

end GallagherSobolev

section LargeSieve

/-- Distance to the nearest integer `‖x‖_{ℝ/ℤ}`. -/
noncomputable def distToInt (x : ℝ) : ℝ := ⨅ k : ℤ, |x - k|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x :=
  Real.iInf_nonneg fun _ => abs_nonneg _

lemma distToInt_le_abs_sub (x : ℝ) (k : ℤ) : distToInt x ≤ |x - k| :=
  ciInf_le ⟨0, fun _ ⟨_, h⟩ => h ▸ abs_nonneg _⟩ k

/-- If a finite set `S ⊆ ℝ` is `δ`-spaced modulo `1` (`0 < δ ≤ 1`), then the intervals
`[x - δ/2, x + δ/2]` for `x ∈ S` are disjoint modulo `1`, so summing the integral of a
`1`-periodic nonnegative continuous function over `[x - δ/2, x + δ/2]` is at most its
integral over `[0, 1]`. -/
lemma sum_integral_le_of_spaced {S : Finset ℝ} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (h_spaced : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ distToInt (x - y))
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_per : ∀ t, g (t + 1) = g t) :
    ∑ x ∈ S, ∫ t in (x - δ / 2)..(x + δ / 2), g t ≤ ∫ t in (0 : ℝ)..1, g t := by
  -- Use `AddCircle 1` or indicator on `[0, 1)` via `t ↦ Int.fract t`.
  -- For each `x ∈ S`, `t ↦ ∫_{x - δ/2}^{x + δ/2} g t` equals `∫_{[0,1)} (1_{proj(I_x)} (fract t)) * g t dt`
  -- by `1`-periodicity of `g`, and the sets `proj(I_x)` in `[0, 1)` are pairwise disjoint!
  have hg_per_int : ∀ (t : ℝ) (k : ℤ), g (t + k) = g t := by
    intro t k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [← add_assoc, hg_per]
      exact ih
    | pred n ih =>
      push_cast at ih ⊢
      have h1 := hg_per (t - n - 1)
      rw [show t - n - 1 + 1 = t - n by ring] at h1
      rw [show t + (-(n : ℝ) - 1) = t - n - 1 by ring, ← h1]
      rw [← sub_eq_add_neg] at ih
      exact ih
  let I : ℝ → Set ℝ := fun x => {t ∈ Set.Ico (0 : ℝ) 1 | ∃ k : ℤ, t + k ∈ Set.Ico (x - δ / 2) (x + δ / 2)}
  have hI_meas : ∀ x, MeasurableSet (I x) := by
    intro x
    have h_eq : I x = Set.Ico 0 1 ∩ ⋃ k : ℤ, (fun t : ℝ => t + k) ⁻¹' Set.Ico (x - δ / 2) (x + δ / 2) := by
      ext t
      simp only [I, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage]
    rw [h_eq]
    exact measurableSet_Ico.inter (MeasurableSet.iUnion fun k =>
      measurableSet_Ico.preimage (measurable_id.add_const _))
  have hI_disj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (I x) (I y) := by
    intro x hx y hy hxy
    rw [Set.disjoint_left]
    intro t htx hty
    obtain ⟨_, kx, hkx⟩ := htx
    obtain ⟨_, ky, hky⟩ := hty
    have h_lt : |(x - y) - (kx - ky : ℤ)| < δ := by
      have h1 : x - δ / 2 ≤ t + kx := hkx.1
      have h2 : t + kx < x + δ / 2 := hkx.2
      have h3 : y - δ / 2 ≤ t + ky := hky.1
      have h4 : t + ky < y + δ / 2 := hky.2
      rw [abs_lt]
      push_cast
      constructor <;> linarith
    have h_le : δ ≤ |(x - y) - (kx - ky : ℤ)| :=
      le_trans (h_spaced x hx y hy hxy) (distToInt_le_abs_sub (x - y) (kx - ky))
    linarith
  have h_int_eq : ∀ x : ℝ, ∫ t in (x - δ / 2)..(x + δ / 2), g t =
      ∫ t in Set.Ico (0 : ℝ) 1, (I x).indicator g t := by
    intro x
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [← integral_Ico_eq_integral_Ioc]
    -- Partition `[x - δ/2, x + δ/2)` by `floor(t)`? Or use `AddCircle 1` / `fract`!
    -- Even simpler: `I x` is the union of `(Set.Ico (x - δ/2 - k) (x + δ/2 - k)) ∩ Set.Ico 0 1` over `k : ℤ`!
    -- Actually, `[x - δ/2, x + δ/2)` has length `δ ≤ 1`, so `m = ⌊x - δ/2⌋` satisfies either
    -- `x + δ/2 ≤ m + 1` (1 piece) or `m + 1 < x + δ/2 ≤ m + 2` (2 pieces)!
    set m : ℤ := ⌊x - δ / 2⌋
    have hm1 : (m : ℝ) ≤ x - δ / 2 := Int.floor_le _
    have hm2 : x - δ / 2 < m + 1 := Int.lt_floor_add_one _
    have hm3 : x + δ / 2 < m + 2 := by linarith
    by_cases h_one : x + δ / 2 ≤ m + 1
    · -- Single piece `[x - δ/2 - m, x + δ/2 - m) ⊆ [0, 1)`
      have h_sub : Set.Ico (x - δ / 2 - m) (x + δ / 2 - m) ⊆ Set.Ico 0 1 := by
        intro t ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h_I_eq : I x = Set.Ico (x - δ / 2 - m) (x + δ / 2 - m) := by
        ext t
        simp only [I, Set.mem_ofPred_eq, Set.mem_Ico]
        constructor
        · rintro ⟨⟨ht0, ht1⟩, k, hk1, hk2⟩
          have hk_eq : k = m := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (k : ℝ) ≤ m - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
              linarith
            · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
              linarith
          subst hk_eq
          exact ⟨by linarith, by linarith⟩
        · intro ht
          exact ⟨h_sub ht, m, by linarith [ht.1], by linarith [ht.2]⟩
      rw [h_I_eq, setIntegral_indicator (measurableSet_Ico), Set.inter_eq_right.mpr h_sub]
      have h_pre : (fun t => t + (m : ℝ)) ⁻¹' Set.Ico (x - δ / 2) (x + δ / 2) =
          Set.Ico (x - δ / 2 - m) (x + δ / 2 - m) := by
        ext t; simp [Set.mem_Ico]
      have h_mp := measurePreserving_add_right volume (m : ℝ)
      have h_emb := measurableEmbedding_addRight (m : ℝ)
      rw [← h_mp.setIntegral_preimage_emb h_emb g (Set.Ico (x - δ / 2) (x + δ / 2)), h_pre]
      refine setIntegral_congr_fun measurableSet_Ico fun t _ => ?_
      exact hg_per_int t m
    · -- Two pieces: `[x - δ/2 - m, 1)` and `[0, x + δ/2 - (m + 1))`
      have h_gt : m + 1 < x + δ / 2 := not_le.mp h_one
      have h_I_eq : I x = Set.Ico (x - δ / 2 - m) 1 ∪ Set.Ico 0 (x + δ / 2 - (m + 1)) := by
        ext t
        simp only [I, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico]
        constructor
        · rintro ⟨⟨ht0, ht1⟩, k, hk1, hk2⟩
          have hk_cases : k = m ∨ k = m + 1 := by
            by_contra h_neither
            push Not at h_neither
            rcases lt_or_gt_of_ne h_neither.1 with hlt | hgt
            · have : (k : ℝ) ≤ m - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
              linarith
            · have h1 : m + 1 ≤ k := Int.add_one_le_of_lt hgt
              have h2 : m + 1 < k := lt_of_le_of_ne h1 (Ne.symm h_neither.2)
              have h3 : m + 2 ≤ k := by omega
              have : (m : ℝ) + 2 ≤ k := by exact_mod_cast h3
              linarith
          rcases hk_cases with rfl | rfl
          · left; exact ⟨by linarith, ht1⟩
          · right; push_cast at hk2; exact ⟨ht0, by linarith⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨⟨by linarith, h2⟩, m, by linarith, by linarith⟩
          · exact ⟨⟨h1, by linarith⟩, m + 1, by push_cast; linarith, by push_cast; linarith⟩
      have h_disj_2 : Disjoint (Set.Ico (x - δ / 2 - m) 1) (Set.Ico 0 (x + δ / 2 - (m + 1))) := by
        rw [Set.disjoint_left]
        intro t ht1 ht2
        linarith [ht1.1, ht2.2]
      have h_sub1 : Set.Ico (x - δ / 2 - m) 1 ⊆ Set.Ico 0 1 :=
        Set.Ico_subset_Ico_left (by linarith)
      have h_sub2 : Set.Ico 0 (x + δ / 2 - (m + 1)) ⊆ Set.Ico 0 1 :=
        Set.Ico_subset_Ico_right (by linarith)
      rw [h_I_eq, setIntegral_indicator (measurableSet_Ico.union measurableSet_Ico),
        Set.inter_eq_right.mpr (Set.union_subset h_sub1 h_sub2),
        setIntegral_union h_disj_2 measurableSet_Ico
          (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
          (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)]
      -- Split `[x - δ/2, x + δ/2)` at `m + 1`
      have h_split : ∫ t in Set.Ico (x - δ / 2) (x + δ / 2), g t =
          (∫ t in Set.Ico (x - δ / 2) (m + 1), g t) +
          (∫ t in Set.Ico ((m : ℝ) + 1) (x + δ / 2), g t) := by
        have h_disj_split : Disjoint (Set.Ico (x - δ / 2) ((m : ℝ) + 1)) (Set.Ico ((m : ℝ) + 1) (x + δ / 2)) :=
          Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [ht1.2, ht2.1]
        rw [← setIntegral_union h_disj_split measurableSet_Ico
          (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
          (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self),
          Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
      rw [h_split]
      congr 1
      · have h_mp := measurePreserving_add_right volume (m : ℝ)
        have h_emb := measurableEmbedding_addRight (m : ℝ)
        have h_pre : (fun t => t + (m : ℝ)) ⁻¹' Set.Ico (x - δ / 2) (m + 1) =
            Set.Ico (x - δ / 2 - m) 1 := by
          ext t; simp only [Set.mem_preimage, Set.mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [← h_mp.setIntegral_preimage_emb h_emb g (Set.Ico (x - δ / 2) (m + 1)), h_pre]
        refine setIntegral_congr_fun measurableSet_Ico fun t _ => hg_per_int t m
      · have h_mp := measurePreserving_add_right volume ((m + 1 : ℤ) : ℝ)
        have h_emb := measurableEmbedding_addRight ((m + 1 : ℤ) : ℝ)
        have h_pre : (fun t => t + ((m + 1 : ℤ) : ℝ)) ⁻¹' Set.Ico ((m : ℝ) + 1) (x + δ / 2) =
            Set.Ico 0 (x + δ / 2 - (m + 1)) := by
          ext t; simp only [Set.mem_preimage, Set.mem_Ico, Int.cast_add, Int.cast_one]
          constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [← h_mp.setIntegral_preimage_emb h_emb g (Set.Ico ((m : ℝ) + 1) (x + δ / 2)), h_pre]
        refine setIntegral_congr_fun measurableSet_Ico fun t _ => hg_per_int t (m + 1)
  simp_rw [h_int_eq]
  have h_sum_ind : ∑ x ∈ S, ∫ t in Set.Ico (0 : ℝ) 1, (I x).indicator g t =
      ∫ t in Set.Ico (0 : ℝ) 1, ∑ x ∈ S, (I x).indicator g t := by
    rw [← integral_finsetSum]
    intro x _
    exact (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).indicator (hI_meas x)
  rw [h_sum_ind, intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
  refine setIntegral_mono_on ?_ (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    measurableSet_Ico fun t _ => ?_
  · exact integrable_finsetSum S fun x _ =>
      (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).indicator (hI_meas x)
  · by_cases h_ex : ∃ x ∈ S, t ∈ I x
    · obtain ⟨x₀, hx₀, ht₀⟩ := h_ex
      have h_eq : ∑ x ∈ S, (I x).indicator g t = g t := by
        rw [Finset.sum_eq_single x₀]
        · exact Set.indicator_of_mem ht₀ g
        · intro y hy hyx₀
          exact Set.indicator_of_notMem (Set.disjoint_left.mp (hI_disj x₀ hx₀ y hy hyx₀.symm) ht₀) g
        · intro h_abs; exact (h_abs hx₀).elim
      rw [h_eq]
    · push Not at h_ex
      have h_zero : ∑ x ∈ S, (I x).indicator g t = 0 :=
        Finset.sum_eq_zero fun x hx => Set.indicator_of_notMem (h_ex x hx) g
      rw [h_zero]
      exact hg_nonneg t

/-- **Analytic Large Sieve Inequality**: for any `δ`-spaced finite set `S ⊆ ℝ` (`0 < δ ≤ 1`),
`M : ℤ`, `N : ℕ`, and `a : ℤ → ℂ`,
`∑ x ∈ S, ‖∑ n ∈ Finset.Ioc M (M + N), a n * e (n * x)‖ ^ 2 ≤ (1 / δ + Real.pi * N) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2`. -/
theorem analytic_large_sieve {S : Finset ℝ} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (h_spaced : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ distToInt (x - y))
    (M : ℤ) (N : ℕ) (a : ℤ → ℂ) :
    ∑ x ∈ S, ‖∑ n ∈ Finset.Ioc M (M + N), a n * e ((n : ℝ) * x)‖ ^ 2 ≤
      (1 / δ + Real.pi * N) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  let I : Finset ℤ := Finset.Ioc M (M + N)
  let c : ℝ := (M : ℝ) + ((N : ℝ) + 1) / 2
  let T : ℝ → ℂ := fun t => ∑ n ∈ I, a n * e (((n : ℝ) - c) * t)
  let T' : ℝ → ℂ := fun t => ∑ n ∈ I, (2 * Real.pi * Complex.I * ((n : ℝ) - c)) * a n * e (((n : ℝ) - c) * t)
  have h_norm_T : ∀ x : ℝ, ‖∑ n ∈ I, a n * e ((n : ℝ) * x)‖ = ‖T x‖ := by
    intro x
    have h_eq : T x = e (-c * x) * ∑ n ∈ I, a n * e ((n : ℝ) * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_left_comm, ← e_add]
      congr 2
      ring
    rw [h_eq, norm_mul, norm_e, one_mul]
  have hT_deriv : ∀ t : ℝ, HasDerivAt T (T' t) t := by
    intro t
    have h_sum := HasDerivAt.fun_sum fun n (_ : n ∈ I) =>
      (hasDerivAt_e_mul ((n : ℝ) - c) t).const_mul (a n)
    refine h_sum.congr_deriv ?_
    refine Finset.sum_congr rfl fun n _ => by push_cast; ring
  have hT_cont : Continuous T := by fun_prop
  have hT'_cont : Continuous T' := by fun_prop
  -- Apply `gallagher_sobolev` to `T^2`
  have h_pt : ∀ x : ℝ, ‖T x‖ ^ 2 ≤ (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ ^ 2) +
      ∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ * ‖T' t‖ := by
    intro x
    have h_sq_deriv : ∀ t ∈ Set.Icc (x - δ / 2) (x + δ / 2),
        HasDerivAt (fun s => (T s) ^ 2) (2 * T t * T' t) t := by
      intro t _
      exact ((hT_deriv t).fun_pow 2).congr_deriv (by ring)
    have h_gs := gallagher_sobolev hδ_pos h_sq_deriv ((continuous_const.mul hT_cont).mul hT'_cont).continuousOn
    simp only [norm_pow, norm_mul, Complex.norm_ofNat] at h_gs
    have h_pull : ∫ t in (x - δ / 2)..(x + δ / 2), 2 * ‖T t‖ * ‖T' t‖ =
        2 * ∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ * ‖T' t‖ := by
      simp_rw [mul_assoc]
      exact intervalIntegral.integral_const_mul 2 _
    rw [h_pull] at h_gs
    linarith
  have h_per_T : ∀ t : ℝ, ‖T (t + 1)‖ ^ 2 = ‖T t‖ ^ 2 := by
    intro t
    have h_eq : T (t + 1) = e (-c) * T t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have : ((n : ℝ) - c) * (t + 1) = -c + ((n : ℝ) - c) * t + (n : ℝ) := by ring
      rw [this, e_periodic, e_add]
      ring
    rw [h_eq, norm_mul, norm_e, one_mul]
  have h_per_T' : ∀ t : ℝ, ‖T' (t + 1)‖ ^ 2 = ‖T' t‖ ^ 2 := by
    intro t
    have h_eq : T' (t + 1) = e (-c) * T' t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have : ((n : ℝ) - c) * (t + 1) = -c + ((n : ℝ) - c) * t + (n : ℝ) := by ring
      rw [this, e_periodic, e_add]
      ring
    rw [h_eq, norm_mul, norm_e, one_mul]
  have h_per_prod : ∀ t : ℝ, ‖T (t + 1)‖ * ‖T' (t + 1)‖ = ‖T t‖ * ‖T' t‖ := by
    intro t
    have h1 : ‖T (t + 1)‖ = ‖T t‖ := by
      have := h_per_T t
      nlinarith [norm_nonneg (T (t + 1)), norm_nonneg (T t)]
    have h2 : ‖T' (t + 1)‖ = ‖T' t‖ := by
      have := h_per_T' t
      nlinarith [norm_nonneg (T' (t + 1)), norm_nonneg (T' t)]
    rw [h1, h2]
  have h_sum_le : ∑ x ∈ S, ‖T x‖ ^ 2 ≤
      (1 / δ) * (∫ t in (0 : ℝ)..1, ‖T t‖ ^ 2) + ∫ t in (0 : ℝ)..1, ‖T t‖ * ‖T' t‖ := by
    calc ∑ x ∈ S, ‖T x‖ ^ 2
        ≤ ∑ x ∈ S, ((1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ ^ 2) +
            ∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ * ‖T' t‖) :=
          Finset.sum_le_sum fun x _ => h_pt x
      _ = (1 / δ) * (∑ x ∈ S, ∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ ^ 2) +
            (∑ x ∈ S, ∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ * ‖T' t‖) := by
          have h_add : ∑ x ∈ S, ((1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ ^ 2) +
              ∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ * ‖T' t‖) =
              (∑ x ∈ S, (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ ^ 2)) +
              (∑ x ∈ S, ∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ * ‖T' t‖) :=
            Finset.sum_add_distrib
          rw [h_add, ← Finset.mul_sum]
      _ ≤ (1 / δ) * (∫ t in (0 : ℝ)..1, ‖T t‖ ^ 2) + ∫ t in (0 : ℝ)..1, ‖T t‖ * ‖T' t‖ := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 1 / δ)) ?_
          · exact sum_integral_le_of_spaced hδ_pos hδ_le h_spaced (hT_cont.norm.pow 2)
              (fun _ => sq_nonneg _) h_per_T
          · exact sum_integral_le_of_spaced hδ_pos hδ_le h_spaced (hT_cont.norm.mul hT'_cont.norm)
              (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) h_per_prod
  -- Parseval on `[0, 1]`
  have h_parseval : ∀ (b : ℤ → ℂ),
      ∫ t in (0 : ℝ)..1, ‖∑ n ∈ I, b n * e (((n : ℝ) - c) * t)‖ ^ 2 = ∑ n ∈ I, ‖b n‖ ^ 2 := by
    intro b
    have h_eq_re : ∀ t : ℝ, (‖∑ n ∈ I, b n * e (((n : ℝ) - c) * t)‖ ^ 2 : ℂ) =
        ∑ n ∈ I, ∑ m ∈ I, b n * star (b m) * e (((n - m : ℤ) : ℝ) * t) := by
      intro t
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      rw [← Complex.star_def, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      rw [star_mul, mul_comm (star (e (((m : ℝ) - c) * t))) (star (b m)),
        show star (b m) * star (e (((m : ℝ) - c) * t)) * (b n * e (((n : ℝ) - c) * t)) =
          b n * star (b m) * (e (((n : ℝ) - c) * t) * star (e (((m : ℝ) - c) * t))) by ring]
      rw [← e_sub]
      congr 2
      push_cast
      ring
    have h_int_re : ((∫ t in (0 : ℝ)..1, ‖∑ n ∈ I, b n * e (((n : ℝ) - c) * t)‖ ^ 2 : ℝ) : ℂ) =
        ((∑ n ∈ I, ‖b n‖ ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [Complex.ofReal_pow, h_eq_re]
      rw [intervalIntegral.integral_finsetSum]
      · simp only [Complex.ofReal_sum, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [intervalIntegral.integral_finsetSum]
        · rw [Finset.sum_eq_single n]
          · simp only [sub_self, Int.cast_zero, zero_mul, show e 0 = 1 by simp [e],
              intervalIntegral.integral_const, sub_zero, mul_one]
            rw [one_smul, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
              Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
            ring
          · intro m hm hmn
            rw [intervalIntegral.integral_const_mul, integral_e_int_eq (n - m)]
            simp [sub_ne_zero.mpr hmn.symm]
          · intro h_abs; exact (h_abs hn).elim
        · intro m _
          exact (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable 0 1
      · intro n _
        exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
    exact Complex.ofReal_injective h_int_re
  have h_L2_T : ∫ t in (0 : ℝ)..1, ‖T t‖ ^ 2 = ∑ n ∈ I, ‖a n‖ ^ 2 := h_parseval a
  have h_L2_T' : ∫ t in (0 : ℝ)..1, ‖T' t‖ ^ 2 ≤ (Real.pi * N) ^ 2 * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    have h1 := h_parseval (fun n => (2 * Real.pi * Complex.I * ((n : ℝ) - c)) * a n)
    have h2 : (fun t => ‖∑ n ∈ I, (2 * Real.pi * Complex.I * ((n : ℝ) - c)) * a n *
        e (((n : ℝ) - c) * t)‖ ^ 2) = fun t => ‖T' t‖ ^ 2 := rfl
    rw [h2] at h1
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [norm_mul, mul_pow]
    have h_coeff : ‖(2 * Real.pi * Complex.I * ((n : ℝ) - c) : ℂ)‖ ≤ Real.pi * N := by
      have hn1 : (M : ℝ) + 1 ≤ n := by
        have : M + 1 ≤ n := (Finset.mem_Ioc.mp hn).1
        exact_mod_cast this
      have hn2 : (n : ℝ) ≤ M + N := by
        have : n ≤ M + N := (Finset.mem_Ioc.mp hn).2
        exact_mod_cast this
      have h_abs : |(n : ℝ) - c| ≤ (N : ℝ) / 2 := by
        rw [abs_le]
        dsimp [c]
        constructor <;> linarith
      rw [show (2 * Real.pi * Complex.I * ((n : ℝ) - c) : ℂ) =
        ↑(2 * Real.pi * ((n : ℝ) - c)) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity)]
      calc 2 * Real.pi * |(n : ℝ) - c| ≤ 2 * Real.pi * ((N : ℝ) / 2) := by gcongr
        _ = Real.pi * N := by ring
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h_coeff 2) (sq_nonneg _)
  -- Cauchy-Schwarz for `∫ ‖T‖ * ‖T'‖`
  have h_cs : ∫ t in (0 : ℝ)..1, ‖T t‖ * ‖T' t‖ ≤ Real.pi * N * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    have h_cs_int : (∫ t in (0 : ℝ)..1, ‖T t‖ * ‖T' t‖) ^ 2 ≤
        (∫ t in (0 : ℝ)..1, ‖T t‖ ^ 2) * (∫ t in (0 : ℝ)..1, ‖T' t‖ ^ 2) := by
      set A := ∫ t in (0 : ℝ)..1, ‖T t‖ ^ 2
      set B := ∫ t in (0 : ℝ)..1, ‖T t‖ * ‖T' t‖
      set C := ∫ t in (0 : ℝ)..1, ‖T' t‖ ^ 2
      have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
      have h_quad : ∀ c : ℝ, 0 ≤ c ^ 2 * A - 2 * c * B + C := by
        intro c
        have h_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (c * ‖T t‖ - ‖T' t‖) ^ 2 :=
          intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
        have h_eq : ∫ t in (0 : ℝ)..1, (c * ‖T t‖ - ‖T' t‖) ^ 2 = c ^ 2 * A - 2 * c * B + C := by
          have h1 : IntervalIntegrable (fun t => c ^ 2 * ‖T t‖ ^ 2) volume 0 1 :=
            (continuous_const.mul (hT_cont.norm.pow 2)).intervalIntegrable 0 1
          have h2 : IntervalIntegrable (fun t => 2 * c * (‖T t‖ * ‖T' t‖)) volume 0 1 :=
            (continuous_const.mul (hT_cont.norm.mul hT'_cont.norm)).intervalIntegrable 0 1
          have h3 : IntervalIntegrable (fun t => ‖T' t‖ ^ 2) volume 0 1 :=
            (hT'_cont.norm.pow 2).intervalIntegrable 0 1
          have h_sub : (fun t => (c * ‖T t‖ - ‖T' t‖) ^ 2) =
              (fun t => c ^ 2 * ‖T t‖ ^ 2 - 2 * c * (‖T t‖ * ‖T' t‖) + ‖T' t‖ ^ 2) := by
            ext t; ring
          rw [h_sub, intervalIntegral.integral_add (h1.sub h2) h3,
            intervalIntegral.integral_sub h1 h2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        linarith
      by_cases hA0 : A = 0
      · have h_lin : ∀ c : ℝ, 0 ≤ -2 * c * B + C := fun c => by simpa [hA0] using h_quad c
        have hB0 : B = 0 := by
          by_contra hBne
          have h1 := h_lin ((C + 1) / (2 * B))
          rw [show -2 * ((C + 1) / (2 * B)) * B + C = -1 by field_simp [hBne]; ring] at h1
          linarith
        simp [hA0, hB0]
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have h_min := h_quad (B / A)
        have h_simp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
          field_simp [hA_pos.ne']; ring
        rw [h_simp] at h_min
        have h_le : B ^ 2 / A ≤ C := by linarith
        exact (div_le_iff₀ hA_pos).mp h_le |>.trans_eq (mul_comm C A)
    have h_rhs_le : (∫ t in (0 : ℝ)..1, ‖T t‖ ^ 2) * (∫ t in (0 : ℝ)..1, ‖T' t‖ ^ 2) ≤
        (Real.pi * N * ∑ n ∈ I, ‖a n‖ ^ 2) ^ 2 := by
      rw [h_L2_T]
      calc (∑ n ∈ I, ‖a n‖ ^ 2) * (∫ t in (0 : ℝ)..1, ‖T' t‖ ^ 2)
          ≤ (∑ n ∈ I, ‖a n‖ ^ 2) * ((Real.pi * N) ^ 2 * ∑ n ∈ I, ‖a n‖ ^ 2) := by
            gcongr
        _ = (Real.pi * N * ∑ n ∈ I, ‖a n‖ ^ 2) ^ 2 := by ring
    exact le_of_sq_le_sq (h_cs_int.trans h_rhs_le) (by positivity)
  calc ∑ x ∈ S, ‖∑ n ∈ I, a n * e ((n : ℝ) * x)‖ ^ 2
      = ∑ x ∈ S, ‖T x‖ ^ 2 := Finset.sum_congr rfl fun x _ => by rw [h_norm_T x]
    _ ≤ (1 / δ) * (∫ t in (0 : ℝ)..1, ‖T t‖ ^ 2) + ∫ t in (0 : ℝ)..1, ‖T t‖ * ‖T' t‖ := h_sum_le
    _ ≤ (1 / δ) * (∑ n ∈ I, ‖a n‖ ^ 2) + Real.pi * N * ∑ n ∈ I, ‖a n‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left h_L2_T.le (by positivity : 0 ≤ 1 / δ)) h_cs
    _ = (1 / δ + Real.pi * N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by ring

/-- **Arithmetic Large Sieve Inequality**: for any `Q ≥ 1`, `M : ℤ`, `N : ℕ`, and `a : ℤ → ℂ`,
`∑ r ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range r).filter (Nat.Coprime · r), ‖∑ n ∈ Finset.Ioc M (M + N), a n * e (n * b / r)‖ ^ 2 ≤ (Q ^ 2 + Real.pi * N) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2`. -/
theorem arithmetic_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ) (a : ℤ → ℂ) :
    ∑ r ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range r).filter (fun b => Nat.Coprime b r),
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * e ((n : ℝ) * (b : ℝ) / r)‖ ^ 2 ≤
      ((Q : ℝ) ^ 2 + Real.pi * N) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  let pts : Finset (Σ r : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma fun r => (Finset.range r).filter (fun b => Nat.Coprime b r)
  let f : (Σ r : ℕ, ℕ) → ℝ := fun ⟨r, b⟩ => (b : ℝ) / r
  have hf_inj : ∀ p₁ ∈ pts, ∀ p₂ ∈ pts, f p₁ = f p₂ → p₁ = p₂ := by
    rintro ⟨r₁, b₁⟩ hp₁ ⟨r₂, b₂⟩ hp₂ h_eq
    have hr₁ : 1 ≤ r₁ := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₁).1).1
    have hr₂ : 1 ≤ r₂ := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₂).1).1
    have h_cop₁ : Nat.Coprime b₁ r₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
    have h_cop₂ : Nat.Coprime b₂ r₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
    have hq : (b₁ : ℚ) / r₁ = (b₂ : ℚ) / r₂ := by
      rw [← Rat.cast_inj (α := ℝ)]
      push_cast
      exact h_eq
    have hr_eq : r₁ = r₂ := by
      have h_cross : b₁ * r₂ = b₂ * r₁ := by
        have hr1_q : (r₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hr2_q : (r₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1 : (b₁ : ℚ) * r₂ = (b₂ : ℚ) * r₁ := by
          field_simp [hr1_q, hr2_q] at hq
          linarith
        exact_mod_cast h1
      have h_dvd1 : r₁ ∣ r₂ := h_cop₁.symm.dvd_of_dvd_mul_left ⟨b₂, by linarith⟩
      have h_dvd2 : r₂ ∣ r₁ := h_cop₂.symm.dvd_of_dvd_mul_left ⟨b₁, by linarith⟩
      exact Nat.dvd_antisymm h_dvd1 h_dvd2
    subst hr_eq
    have hb_eq : b₁ = b₂ := by
      have hr_ne : (r₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (b₁ : ℝ) = (b₂ : ℝ) := by
        dsimp [f] at h_eq
        field_simp [hr_ne] at h_eq
        exact h_eq
      exact_mod_cast h1
    subst hb_eq
    rfl
  let S : Finset ℝ := pts.image f
  have hS_sum : ∑ r ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range r).filter (fun b => Nat.Coprime b r),
      ‖∑ n ∈ Finset.Ioc M (M + N), a n * e ((n : ℝ) * (b : ℝ) / r)‖ ^ 2 =
      ∑ x ∈ S, ‖∑ n ∈ Finset.Ioc M (M + N), a n * e ((n : ℝ) * x)‖ ^ 2 := by
    symm
    rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h_eq => hf_inj p₁ hp₁ p₂ hp₂ h_eq)]
    dsimp only [pts]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp [f]
    simp only [mul_div_assoc']
  have hδ_pos : 0 < (1 : ℝ) / (Q : ℝ) ^ 2 := by positivity
  have hδ_le : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith
  have h_spaced : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 : ℝ) / (Q : ℝ) ^ 2 ≤ distToInt (x - y) := by
    intro x hx y hy hxy
    obtain ⟨⟨r₁, b₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨r₂, b₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp hy
    have hr₁ : 1 ≤ r₁ ∧ r₁ ≤ Q := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₁).1
    have hr₂ : 1 ≤ r₂ ∧ r₂ ≤ Q := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₂).1
    have hb₁_lt : b₁ < r₁ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).1
    have hb₂_lt : b₂ < r₂ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).1
    refine le_ciInf fun k => ?_
    have h_nz : (b₁ : ℤ) * r₂ - (b₂ : ℤ) * r₁ - k * (r₁ * r₂) ≠ 0 := by
      intro h_zero
      have h_eq_rat : f ⟨r₁, b₁⟩ - f ⟨r₂, b₂⟩ = k := by
        dsimp [f]
        have hr1_ne : (r₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hr2_ne : (r₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h_real : ((b₁ : ℝ) * r₂ - (b₂ : ℝ) * r₁ - (k : ℝ) * (r₁ * r₂)) = 0 := by
          exact_mod_cast h_zero
        field_simp [hr1_ne, hr2_ne]
        linarith
      have hr1_pos : (0 : ℝ) < r₁ := Nat.cast_pos.mpr (by omega)
      have hr2_pos : (0 : ℝ) < r₂ := Nat.cast_pos.mpr (by omega)
      have hf1_nn : 0 ≤ f ⟨r₁, b₁⟩ := by dsimp [f]; positivity
      have hf1_lt : f ⟨r₁, b₁⟩ < 1 := by
        dsimp [f]
        rw [div_lt_one hr1_pos]
        exact_mod_cast hb₁_lt
      have hf2_nn : 0 ≤ f ⟨r₂, b₂⟩ := by dsimp [f]; positivity
      have hf2_lt : f ⟨r₂, b₂⟩ < 1 := by
        dsimp [f]
        rw [div_lt_one hr2_pos]
        exact_mod_cast hb₂_lt
      have hk0 : k = 0 := by
        have hk_gt : (-1 : ℝ) < k := by linarith
        have hk_lt : (k : ℝ) < 1 := by linarith
        have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast hk_gt, by exact_mod_cast hk_lt⟩
        omega
      subst hk0
      simp only [Int.cast_zero, sub_eq_zero] at h_eq_rat
      exact hxy h_eq_rat
    have h_abs_ge_one : (1 : ℝ) ≤ |((b₁ : ℤ) * r₂ - (b₂ : ℤ) * r₁ - k * (r₁ * r₂) : ℝ)| := by
      have : (1 : ℤ) ≤ |(b₁ : ℤ) * r₂ - (b₂ : ℤ) * r₁ - k * (r₁ * r₂)| :=
        Int.one_le_abs h_nz
      exact_mod_cast this
    have hr1_pos : (0 : ℝ) < r₁ := Nat.cast_pos.mpr (by omega)
    have hr2_pos : (0 : ℝ) < r₂ := Nat.cast_pos.mpr (by omega)
    have h_prod_pos : (0 : ℝ) < (r₁ : ℝ) * r₂ := mul_pos hr1_pos hr2_pos
    have h_prod_le : (r₁ : ℝ) * r₂ ≤ (Q : ℝ) ^ 2 := by
      have h1 : (r₁ : ℝ) ≤ Q := by exact_mod_cast hr₁.2
      have h2 : (r₂ : ℝ) ≤ Q := by exact_mod_cast hr₂.2
      nlinarith
    have h_diff_eq : f ⟨r₁, b₁⟩ - f ⟨r₂, b₂⟩ - k =
        ((b₁ : ℤ) * r₂ - (b₂ : ℤ) * r₁ - k * (r₁ * r₂) : ℝ) / ((r₁ : ℝ) * r₂) := by
      dsimp [f]
      have hr1_ne : (r₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr2_ne : (r₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hr1_ne, hr2_ne]
      push_cast
      ring
    rw [h_diff_eq, abs_div, abs_of_pos h_prod_pos]
    calc (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 / ((r₁ : ℝ) * r₂) := one_div_le_one_div_of_le h_prod_pos h_prod_le
      _ ≤ |((b₁ : ℤ) * r₂ - (b₂ : ℤ) * r₁ - k * (r₁ * r₂) : ℝ)| / ((r₁ : ℝ) * r₂) :=
          div_le_div_of_nonneg_right h_abs_ge_one h_prod_pos.le
  rw [hS_sum]
  have h_als := analytic_large_sieve hδ_pos hδ_le h_spaced M N a
  simpa [one_div_one_div] using h_als

end LargeSieve

section Sifting

/-- Orthogonality of additive characters mod `p`:
`∑ b ∈ Finset.range p, e ((n - m) * b / p) = if (n : ZMod p) = (m : ZMod p) then p else 0`. -/
lemma sum_e_zmod_eq {p : ℕ} (hp : 0 < p) (n m : ℤ) :
    ∑ b ∈ Finset.range p, e (((n - m : ℤ) : ℝ) * (b : ℝ) / p) =
      if (n : ZMod p) = (m : ZMod p) then (p : ℂ) else 0 := by
  have h_pow : ∀ b : ℕ, e (((n - m : ℤ) : ℝ) * (b : ℝ) / p) =
      (e (((n - m : ℤ) : ℝ) / p)) ^ b := by
    intro b
    induction b with
    | zero => simp [e]
    | succ b ih =>
      rw [pow_succ, ← ih, ← e_add]
      congr 1
      push_cast
      ring
  simp_rw [h_pow]
  by_cases h_eq : (n : ZMod p) = (m : ZMod p)
  · simp only [h_eq, ↓reduceIte]
    have h_dvd : (p : ℤ) ∣ (n - m) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h_eq, sub_self]
    obtain ⟨k, hk⟩ := h_dvd
    have h_e1 : e (((n - m : ℤ) : ℝ) / p) = 1 := by
      rw [hk, Int.cast_mul, Int.cast_natCast]
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      rw [mul_div_cancel_left₀ _ hp0]
      exact e_int_eq_one k
    rw [h_e1]
    simp
  · simp only [h_eq, ↓reduceIte]
    have h_ndvd : ¬ ((p : ℤ) ∣ (n - m)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      exact h_eq
    have h_ne1 : e (((n - m : ℤ) : ℝ) / p) ≠ 1 := by
      intro h1
      simp only [e] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h_mul : (2 * Real.pi * Complex.I : ℂ) * (((((n - m : ℤ) : ℝ) / p : ℝ) : ℂ)) =
          k * (2 * Real.pi * Complex.I) := hk
      have h_pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h_eq_c : (((n - m : ℤ) : ℝ) / p : ℂ) = (k : ℂ) := by
        refine mul_left_cancel₀ h_pi ?_
        push_cast at h_mul ⊢
        rw [mul_comm (k : ℂ)] at h_mul
        exact h_mul
      have h_eq_r : ((n - m : ℤ) : ℝ) / p = k := by exact_mod_cast h_eq_c
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have h_int : (n - m : ℤ) = k * p := by
        have h1 : ((n - m : ℤ) : ℝ) = (k : ℝ) * p := (div_eq_iff hp0).mp h_eq_r
        exact_mod_cast h1
      exact h_ndvd ⟨k, by linarith⟩
    rw [geom_sum_eq h_ne1]
    have h_p_one : (e (((n - m : ℤ) : ℝ) / p)) ^ p = 1 := by
      rw [← h_pow p]
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      rw [mul_div_cancel_right₀ _ hp0]
      exact e_int_eq_one (n - m)
    rw [h_p_one, sub_self, zero_div]

/-- One-prime Large Sieve sifting step: if `p` is prime, `A : Finset ℤ`, `ω < p`,
and `A.image (fun n => (n : ZMod p)) ⊆ R` with `R.card ≤ p - ω`, then for any `w : ℤ → ℂ`,
`(ω / (p - ω)) * ‖∑ n ∈ A, w n‖ ^ 2 ≤ ∑ b ∈ (Finset.range p).filter (Nat.Coprime · p), ‖∑ n ∈ A, w n * e (n * b / p)‖ ^ 2`. -/
lemma one_prime_sifting {p ω : ℕ} (hp : p.Prime) (hω : ω < p)
    {A : Finset ℤ} {R : Finset (ZMod p)}
    (h_sub : A.image (fun n : ℤ => (n : ZMod p)) ⊆ R) (hR_card : R.card ≤ p - ω)
    (w : ℤ → ℂ) :
    ((ω : ℝ) / ((p : ℝ) - ω)) * ‖∑ n ∈ A, w n‖ ^ 2 ≤
      ∑ b ∈ (Finset.range p).filter (fun b => Nat.Coprime b p),
        ‖∑ n ∈ A, w n * e ((n : ℝ) * (b : ℝ) / p)‖ ^ 2 := by
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp.ne_zero⟩
  have h_sum_all : ∑ b ∈ Finset.range p, ‖∑ n ∈ A, w n * e ((n : ℝ) * (b : ℝ) / p)‖ ^ 2 =
      (p : ℝ) * ∑ r ∈ R, ‖∑ n ∈ A with ((n : ℤ) : ZMod p) = r, w n‖ ^ 2 := by
    have h_eq_c : ((∑ b ∈ Finset.range p, ‖∑ n ∈ A, w n * e ((n : ℝ) * (b : ℝ) / p)‖ ^ 2 : ℝ) : ℂ) =
        ((p : ℝ) * ∑ r ∈ R, ‖∑ n ∈ A with ((n : ℤ) : ZMod p) = r, w n‖ ^ 2 : ℝ) := by
      push_cast
      have h_lhs : ∑ b ∈ Finset.range p, (‖∑ n ∈ A, w n * e ((n : ℝ) * (b : ℝ) / p)‖ ^ 2 : ℂ) =
          ∑ n ∈ A, ∑ m ∈ A, w n * star (w m) *
            ∑ b ∈ Finset.range p, e (((n - m : ℤ) : ℝ) * (b : ℝ) / p) := by
        have h_term : ∀ b : ℕ, (‖∑ n ∈ A, w n * e ((n : ℝ) * (b : ℝ) / p)‖ ^ 2 : ℂ) =
            ∑ n ∈ A, ∑ m ∈ A, w n * star (w m) * e (((n - m : ℤ) : ℝ) * (b : ℝ) / p) := by
          intro b
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
            ← Complex.star_def, star_sum, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
          rw [star_mul, mul_comm (star (e _)) (star (w m)),
            show star (w m) * star (e ((m : ℝ) * (b : ℝ) / p)) * (w n * e ((n : ℝ) * (b : ℝ) / p)) =
              w n * star (w m) * (e ((n : ℝ) * (b : ℝ) / p) * star (e ((m : ℝ) * (b : ℝ) / p))) by ring,
            ← e_sub]
          congr 2
          push_cast
          ring
        simp_rw [h_term]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum]
      rw [h_lhs]
      simp_rw [sum_e_zmod_eq hp_pos]
      have h_rhs : (p : ℂ) * ∑ r ∈ R, (‖∑ n ∈ A with ((n : ℤ) : ZMod p) = r, w n‖ ^ 2 : ℂ) =
          ∑ r ∈ R, (p : ℂ) * ∑ n ∈ A with ((n : ℤ) : ZMod p) = r,
            ∑ m ∈ A with ((m : ℤ) : ZMod p) = r, w n * star (w m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          ← Complex.star_def, star_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
      rw [h_rhs]
      -- Swap sums to match `(n, m)` with `(n : ZMod p) = (m : ZMod p)`
      have h_split_nm : ∑ n ∈ A, ∑ m ∈ A, w n * star (w m) *
          (if (n : ZMod p) = (m : ZMod p) then (p : ℂ) else 0) =
          (p : ℂ) * ∑ n ∈ A, ∑ m ∈ A with ((m : ℤ) : ZMod p) = (n : ZMod p), w n * star (w m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hnm : (n : ZMod p) = (m : ZMod p)
        · simp [hnm, mul_comm]
        · simp [hnm, eq_comm]
      rw [h_split_nm, ← Finset.mul_sum]
      congr 1
      -- Partition `A` by `(n : ZMod p) ∈ R`
      have h_part : ∑ n ∈ A, ∑ m ∈ A with ((m : ℤ) : ZMod p) = (n : ZMod p), w n * star (w m) =
          ∑ r ∈ R, ∑ n ∈ A with ((n : ℤ) : ZMod p) = r,
            ∑ m ∈ A with ((m : ℤ) : ZMod p) = r, w n * star (w m) := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun n hn => h_sub (Finset.mem_image_of_mem _ hn))
          (fun n => ∑ m ∈ A with ((m : ℤ) : ZMod p) = (n : ZMod p), w n * star (w m))]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n hn => ?_
        have hnr : (n : ZMod p) = r := (Finset.mem_filter.mp hn).2
        simp [hnr]
      exact h_part
    exact_mod_cast h_eq_c
  have h_sum_A : ∑ n ∈ A, w n = ∑ r ∈ R, ∑ n ∈ A with ((n : ℤ) : ZMod p) = r, w n := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun n hn => h_sub (Finset.mem_image_of_mem _ hn)) w
  have h_cs : ‖∑ n ∈ A, w n‖ ^ 2 ≤ (R.card : ℝ) * ∑ r ∈ R, ‖∑ n ∈ A with ((n : ℤ) : ZMod p) = r, w n‖ ^ 2 := by
    rw [h_sum_A]
    calc ‖∑ r ∈ R, ∑ n ∈ A with ((n : ℤ) : ZMod p) = r, w n‖ ^ 2
        ≤ (∑ r ∈ R, ‖∑ n ∈ A with ((n : ℤ) : ZMod p) = r, w n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (R.card : ℝ) * ∑ r ∈ R, ‖∑ n ∈ A with ((n : ℤ) : ZMod p) = r, w n‖ ^ 2 := by
          have h_cs_sum := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ))
            (fun r => ‖∑ n ∈ A with ((n : ℤ) : ZMod p) = r, w n‖)
          simpa using h_cs_sum
  have h_p_minus_pos : (0 : ℝ) < (p : ℝ) - ω := by
    have : (ω : ℝ) < p := by exact_mod_cast hω
    linarith
  have h_R_le : (R.card : ℝ) ≤ (p : ℝ) - ω := by
    have : (R.card : ℝ) ≤ ((p - ω : ℕ) : ℝ) := by exact_mod_cast hR_card
    rwa [Nat.cast_sub hω.le] at this
  have h_all_ge : (p : ℝ) * ‖∑ n ∈ A, w n‖ ^ 2 ≤
      ((p : ℝ) - ω) * ∑ b ∈ Finset.range p, ‖∑ n ∈ A, w n * e ((n : ℝ) * (b : ℝ) / p)‖ ^ 2 := by
    rw [h_sum_all]
    calc (p : ℝ) * ‖∑ n ∈ A, w n‖ ^ 2
        ≤ (p : ℝ) * ((R.card : ℝ) * ∑ r ∈ R, ‖∑ n ∈ A with ((n : ℤ) : ZMod p) = r, w n‖ ^ 2) := by
          gcongr
      _ ≤ (p : ℝ) * (((p : ℝ) - ω) * ∑ r ∈ R, ‖∑ n ∈ A with ((n : ℤ) : ZMod p) = r, w n‖ ^ 2) := by
          gcongr
      _ = ((p : ℝ) - ω) * ((p : ℝ) * ∑ r ∈ R, ‖∑ n ∈ A with ((n : ℤ) : ZMod p) = r, w n‖ ^ 2) := by ring
  have h_split_range : ∑ b ∈ Finset.range p, ‖∑ n ∈ A, w n * e ((n : ℝ) * (b : ℝ) / p)‖ ^ 2 =
      ‖∑ n ∈ A, w n‖ ^ 2 +
      ∑ b ∈ (Finset.range p).filter (fun b => Nat.Coprime b p),
        ‖∑ n ∈ A, w n * e ((n : ℝ) * (b : ℝ) / p)‖ ^ 2 := by
    have h_filt : (Finset.range p).filter (fun b => Nat.Coprime b p) = (Finset.range p).erase 0 := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨hb, hcop⟩
        refine ⟨?_, hb⟩
        intro hb0; subst hb0
        simp [hp.ne_one] at hcop
      · rintro ⟨hb0, hb⟩
        exact ⟨hb, (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb0) hb)).symm⟩
    rw [h_filt, ← Finset.add_sum_erase (Finset.range p) _ (Finset.mem_range.mpr hp_pos)]
    simp [e]
  rw [h_split_range] at h_all_ge
  have h_mul : (ω : ℝ) * ‖∑ n ∈ A, w n‖ ^ 2 ≤
      ((p : ℝ) - ω) * ∑ b ∈ (Finset.range p).filter (fun b => Nat.Coprime b p),
        ‖∑ n ∈ A, w n * e ((n : ℝ) * (b : ℝ) / p)‖ ^ 2 := by
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h_p_minus_pos]
  linarith

/-- Squarefree CRT sifting inequality: for any squarefree `d ≥ 1`, `A : Finset ℤ`,
and `ω : ℕ → ℕ` such that for every prime `p ∣ d`, `ω p < p` and `(A.image (fun n => (n : ZMod p))).card ≤ p - ω p`,
`(A.card : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p) ≤ ∑ b ∈ (Finset.range d).filter (Nat.Coprime · d), ‖∑ n ∈ A, e (n * b / d)‖ ^ 2`. -/
theorem squarefree_sifting {d : ℕ} (hd : 1 ≤ d) (hd_sq : Squarefree d)
    (A : Finset ℤ) (ω : ℕ → ℕ)
    (hω : ∀ p ∈ d.primeFactors, ω p < p ∧ (A.image (fun n : ℤ => (n : ZMod p))).card ≤ p - ω p) :
    (A.card : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p)) ≤
      ∑ b ∈ (Finset.range d).filter (fun b => Nat.Coprime b d),
        ‖∑ n ∈ A, e ((n : ℝ) * (b : ℝ) / d)‖ ^ 2 := by
  induction d using Nat.strong_induction_on generalizing A with
  | ind d ih =>
    rcases eq_or_lt_of_le hd with rfl | hd_gt
    · simp [e]
    · set p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd_gt.ne'
      have hp_dvd : p ∣ d := Nat.minFac_dvd d
      set d' := d / p
      have hd_eq : d = p * d' := (Nat.mul_div_cancel' hp_dvd).symm
      have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_gt.le hp_dvd) hp.pos
      have hd'_lt : d' < d := Nat.div_lt_self (Nat.zero_lt_of_lt hd_gt) hp.one_lt
      have hd'_sq : Squarefree d' := hd_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hp_dvd)
      have h_cop : Nat.Coprime p d' := by
        rw [hp.coprime_iff_not_dvd]
        intro h_dvd
        have h_p2 : p * p ∣ d := by
          rw [hd_eq]
          exact mul_dvd_mul_left p h_dvd
        exact hp.not_isUnit (hd_sq p h_p2)
      have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, (by omega : d ≠ 0)⟩
      have h_pf_eq : d.primeFactors = insert p d'.primeFactors := by
        rw [hd_eq, Nat.primeFactors_mul hp.ne_zero (by omega : d' ≠ 0), hp.primeFactors, Finset.singleton_union]
      have hp_not_mem : p ∉ d'.primeFactors := by
        intro h
        exact (hp.coprime_iff_not_dvd.mp h_cop) (Nat.dvd_of_mem_primeFactors h)
      have hω_d' : ∀ q ∈ d'.primeFactors, ω q < q ∧ (A.image (fun n : ℤ => (n : ZMod q))).card ≤ q - ω q := by
        intro q hq
        exact hω q (h_pf_eq ▸ Finset.mem_insert_of_mem hq)
      have h_ih := ih d' hd'_lt hd'_pos hd'_sq A hω_d'
      -- CRT bijection between `(range p).filter (Coprime · p) ×ˢ (range d').filter (Coprime · d')`
      -- and `(range d).filter (Coprime · d)`
      let S_p := (Finset.range p).filter (fun b => Nat.Coprime b p)
      let S_d' := (Finset.range d').filter (fun b => Nat.Coprime b d')
      let S_d := (Finset.range d).filter (fun b => Nat.Coprime b d)
      let crt : ℕ × ℕ → ℕ := fun ⟨b₁, b₂⟩ => (b₁ * d' + b₂ * p) % d
      have h_cop_mod : ∀ x m k : ℕ, k ∣ m → Nat.Coprime x k → Nat.Coprime (x % m) k := by
        intro x m k hkm hxk
        set g := Nat.gcd (x % m) k
        have hg1 : g ∣ x % m := Nat.gcd_dvd_left _ _
        have hg2 : g ∣ k := Nat.gcd_dvd_right _ _
        have hgx : g ∣ x := by
          rw [← Nat.div_add_mod' x m]
          exact dvd_add (dvd_mul_of_dvd_right (dvd_trans hg2 hkm) _) hg1
        exact Nat.dvd_one.mp (hxk ▸ Nat.dvd_gcd hgx hg2)
      have h_crt_mem : ∀ x ∈ S_p ×ˢ S_d', crt x ∈ S_d := by
        rintro ⟨b₁, b₂⟩ hx
        obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hx
        have hc₁ : Nat.Coprime b₁ p := (Finset.mem_filter.mp hb₁).2
        have hc₂ : Nat.Coprime b₂ d' := (Finset.mem_filter.mp hb₂).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
        rw [hd_eq, Nat.coprime_mul_iff_right]
        constructor
        · refine h_cop_mod _ d p (hd_eq ▸ dvd_mul_right p d') ?_
          rw [Nat.coprime_add_mul_right_left]
          exact hc₁.mul_left h_cop.symm
        · refine h_cop_mod _ d d' (hd_eq ▸ dvd_mul_left d' p) ?_
          rw [add_comm, Nat.coprime_add_mul_right_left]
          exact hc₂.mul_left h_cop
      have h_crt_inj : ∀ x ∈ S_p ×ˢ S_d', ∀ y ∈ S_p ×ˢ S_d', crt x = crt y → x = y := by
        rintro ⟨b₁, b₂⟩ hx ⟨b₁', b₂'⟩ hy h_eq
        obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hx
        obtain ⟨hb₁', hb₂'⟩ := Finset.mem_product.mp hy
        have hb₁_lt : b₁ < p := Finset.mem_range.mp (Finset.mem_filter.mp hb₁).1
        have hb₁'_lt : b₁' < p := Finset.mem_range.mp (Finset.mem_filter.mp hb₁').1
        have hb₂_lt : b₂ < d' := Finset.mem_range.mp (Finset.mem_filter.mp hb₂).1
        have hb₂'_lt : b₂' < d' := Finset.mem_range.mp (Finset.mem_filter.mp hb₂').1
        have h_mod_p : (b₁ * d' + b₂ * p) % p = (b₁' * d' + b₂' * p) % p := by
          have h1 := congrArg (· % p) h_eq
          dsimp [crt] at h1
          rwa [Nat.mod_mod_of_dvd _ (hd_eq ▸ dvd_mul_right p d'),
            Nat.mod_mod_of_dvd _ (hd_eq ▸ dvd_mul_right p d')] at h1
        have hb1_eq : b₁ = b₁' := by
          simp only [Nat.add_mul_mod_self_right] at h_mod_p
          have hz : ((b₁ : ZMod p) * d') = (b₁' : ZMod p) * d' := by
            have := congrArg (Nat.cast (R := ZMod p)) h_mod_p
            simpa [ZMod.natCast_mod] using this
          have h_unit : IsUnit (d' : ZMod p) := (ZMod.isUnit_iff_coprime d' p).mpr h_cop.symm
          have hz' : (b₁ : ZMod p) = (b₁' : ZMod p) := h_unit.mul_right_cancel hz
          have := congrArg ZMod.val hz'
          rwa [ZMod.val_natCast_of_lt hb₁_lt, ZMod.val_natCast_of_lt hb₁'_lt] at this
        have h_mod_d' : (b₁ * d' + b₂ * p) % d' = (b₁' * d' + b₂' * p) % d' := by
          have h1 := congrArg (· % d') h_eq
          dsimp [crt] at h1
          rwa [Nat.mod_mod_of_dvd _ (hd_eq ▸ dvd_mul_left d' p),
            Nat.mod_mod_of_dvd _ (hd_eq ▸ dvd_mul_left d' p)] at h1
        have hb2_eq : b₂ = b₂' := by
          simp only [Nat.mul_add_mod_self_right] at h_mod_d'
          have : NeZero d' := ⟨by omega⟩
          have hz : ((b₂ : ZMod d') * p) = (b₂' : ZMod d') * p := by
            have := congrArg (Nat.cast (R := ZMod d')) h_mod_d'
            simpa [ZMod.natCast_mod] using this
          have h_unit : IsUnit (p : ZMod d') := (ZMod.isUnit_iff_coprime p d').mpr h_cop
          have hz' : (b₂ : ZMod d') = (b₂' : ZMod d') := h_unit.mul_right_cancel hz
          have := congrArg ZMod.val hz'
          rwa [ZMod.val_natCast_of_lt hb₂_lt, ZMod.val_natCast_of_lt hb₂'_lt] at this
        ext <;> simp [hb1_eq, hb2_eq]
      have h_card_eq : (S_p ×ˢ S_d').card = S_d.card := by
        rw [Finset.card_product]
        have hp_c : S_p.card = p.totient := by
          rw [Nat.totient_eq_card_coprime]
          congr 1; ext b; simp [S_p, Nat.coprime_comm]
        have hd'_c : S_d'.card = d'.totient := by
          rw [Nat.totient_eq_card_coprime]
          congr 1; ext b; simp [S_d', Nat.coprime_comm]
        have hd_c : S_d.card = d.totient := by
          rw [Nat.totient_eq_card_coprime]
          congr 1; ext b; simp [S_d, Nat.coprime_comm]
        rw [hp_c, hd'_c, hd_c, hd_eq, Nat.totient_mul h_cop]
      have h_img_eq : (S_p ×ˢ S_d').image crt = S_d := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact h_crt_mem x hx
        · rw [Finset.card_image_of_injOn (fun x hx y hy h => h_crt_inj x hx y hy h), h_card_eq]
      have h_sum_crt : ∑ b ∈ S_d, ‖∑ n ∈ A, e ((n : ℝ) * (b : ℝ) / d)‖ ^ 2 =
          ∑ b₂ ∈ S_d', ∑ b₁ ∈ S_p,
            ‖∑ n ∈ A, (e ((n : ℝ) * (b₂ : ℝ) / d')) * e ((n : ℝ) * (b₁ : ℝ) / p)‖ ^ 2 := by
        rw [← h_img_eq, Finset.sum_image (fun x hx y hy h => h_crt_inj x hx y hy h),
          Finset.sum_product_right]
        refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₁ _ => ?_
        have h_eq_sum : ∑ n ∈ A, e ((n : ℝ) * (crt (b₁, b₂) : ℝ) / d) =
            ∑ n ∈ A, (e ((n : ℝ) * (b₂ : ℝ) / d')) * e ((n : ℝ) * (b₁ : ℝ) / p) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← e_add]
          dsimp [crt]
          let k : ℤ := ((b₁ * d' + b₂ * p) / d : ℕ)
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have hd'_ne : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : d' ≠ 0)
          have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hk_r : (((b₁ * d' + b₂ * p) % d : ℕ) : ℝ) = (b₁ : ℝ) * d' + (b₂ : ℝ) * p - (k : ℝ) * d := by
            have hdiv := Nat.div_add_mod (b₁ * d' + b₂ * p) d
            have hdiv_r : ((d * ((b₁ * d' + b₂ * p) / d) + (b₁ * d' + b₂ * p) % d : ℕ) : ℝ) =
                ((b₁ * d' + b₂ * p : ℕ) : ℝ) := congrArg Nat.cast hdiv
            push_cast at hdiv_r
            have hk_cast : (k : ℝ) = (((b₁ * d' + b₂ * p) / d : ℕ) : ℝ) := by push_cast [k]; rfl
            rw [← hk_cast, mul_comm (d : ℝ)] at hdiv_r
            linarith
          have h_add_r : (n : ℝ) * (((b₁ * d' + b₂ * p) % d : ℕ) : ℝ) / d =
              (n : ℝ) * (b₂ : ℝ) / d' + (n : ℝ) * (b₁ : ℝ) / p + (- (n * k : ℤ) : ℝ) := by
            rw [hk_r]
            have hd_r : (d : ℝ) = (p : ℝ) * d' := by exact_mod_cast hd_eq
            rw [hd_r]
            push_cast
            field_simp [hp_ne, hd'_ne]
            ring
          have h_add_r' : (n : ℝ) * ((crt (b₁, b₂) : ℕ) : ℝ) / d =
              (n : ℝ) * (b₂ : ℝ) / d' + (n : ℝ) * (b₁ : ℝ) / p + (- (n * k : ℤ) : ℝ) := h_add_r
          rw [h_add_r', e_add, e_add, show (- ((n * k : ℤ) : ℝ)) = ((-(n * k) : ℤ) : ℝ) by push_cast; ring,
            e_int_eq_one (-(n * k)), mul_one]
        rw [h_eq_sum]
      rw [h_sum_crt]
      have h_1p := fun b₂ : ℕ => one_prime_sifting hp (hω p hp_mem).1
        (Finset.Subset.refl _) (hω p hp_mem).2 (fun n => e ((n : ℝ) * (b₂ : ℝ) / d'))
      have h_step : ∑ b₂ ∈ S_d', ((ω p : ℝ) / ((p : ℝ) - ω p)) *
          ‖∑ n ∈ A, e ((n : ℝ) * (b₂ : ℝ) / d')‖ ^ 2 ≤
          ∑ b₂ ∈ S_d', ∑ b₁ ∈ S_p,
            ‖∑ n ∈ A, (e ((n : ℝ) * (b₂ : ℝ) / d')) * e ((n : ℝ) * (b₁ : ℝ) / p)‖ ^ 2 :=
        Finset.sum_le_sum fun b₂ _ => h_1p b₂
      rw [← Finset.mul_sum] at h_step
      have hω_nn : 0 ≤ (ω p : ℝ) / ((p : ℝ) - ω p) := by
        have : (ω p : ℝ) < p := by exact_mod_cast (hω p hp_mem).1
        exact div_nonneg (Nat.cast_nonneg _) (by linarith)
      rw [h_pf_eq, Finset.prod_insert hp_not_mem]
      calc (A.card : ℝ) ^ 2 * (((ω p : ℝ) / ((p : ℝ) - ω p)) *
              ∏ q ∈ d'.primeFactors, (ω q : ℝ) / ((q : ℝ) - ω q))
          = ((ω p : ℝ) / ((p : ℝ) - ω p)) *
              ((A.card : ℝ) ^ 2 * ∏ q ∈ d'.primeFactors, (ω q : ℝ) / ((q : ℝ) - ω q)) := by ring
        _ ≤ ((ω p : ℝ) / ((p : ℝ) - ω p)) *
              ∑ b₂ ∈ S_d', ‖∑ n ∈ A, e ((n : ℝ) * (b₂ : ℝ) / d')‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h_ih hω_nn
        _ ≤ _ := h_step

/-- **Large Sieve Sifting Inequality**: if `Q ≥ 1`, `A ⊆ Finset.Ioc M (M + N)`, and `ω : ℕ → ℕ`
satisfies `ω p < p` and `(A.image (fun n => (n : ZMod p))).card ≤ p - ω p` for every prime `p ≤ Q`, then
`(A.card : ℝ) * ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree, ∏ p ∈ d.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p) ≤ (Q : ℝ) ^ 2 + Real.pi * N`. -/
theorem sifting_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) {M : ℤ} {N : ℕ}
    {A : Finset ℤ} (hA : A ⊆ Finset.Ioc M (M + N)) (ω : ℕ → ℕ)
    (hω : ∀ p, p.Prime → p ≤ Q → ω p < p ∧ (A.image (fun n : ℤ => (n : ZMod p))).card ≤ p - ω p) :
    (A.card : ℝ) * ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ d.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p) ≤
      (Q : ℝ) ^ 2 + Real.pi * N := by
  by_cases hA_empty : A.card = 0
  · simp only [hA_empty, Nat.cast_zero, zero_mul]
    positivity
  have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA_empty)
  let a : ℤ → ℂ := fun n => if n ∈ A then 1 else 0
  have ha_sum : ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 = (A.card : ℝ) := by
    have h_eq : ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 = ∑ n ∈ A, (1 : ℝ) := by
      have h_filt : (Finset.Ioc M (M + N)).filter (fun n => n ∈ A) = A := by
        ext n; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hn => hA hn
      have h1 : ∀ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 = if n ∈ A then (1 : ℝ) else 0 := by
        intro n _
        by_cases hn : n ∈ A <;> simp [a, hn]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, h_filt]
    rw [h_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have ha_exp : ∀ (d b : ℕ),
      ∑ n ∈ Finset.Ioc M (M + N), a n * e ((n : ℝ) * (b : ℝ) / d) =
      ∑ n ∈ A, e ((n : ℝ) * (b : ℝ) / d) := by
    intro d b
    have h1 : ∀ n ∈ Finset.Ioc M (M + N), a n * e ((n : ℝ) * (b : ℝ) / d) =
        if n ∈ A then e ((n : ℝ) * (b : ℝ) / d) else 0 := by
      intro n _
      by_cases hn : n ∈ A <;> simp [a, hn]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have h_filt : (Finset.Ioc M (M + N)).filter (fun n => n ∈ A) = A := by
      ext n; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hn => hA hn
    rw [h_filt]
  have h_als := arithmetic_large_sieve hQ M N a
  simp_rw [ha_exp] at h_als
  rw [ha_sum] at h_als
  have h_sub_sum : ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
      ∑ b ∈ (Finset.range d).filter (fun b => Nat.Coprime b d),
        ‖∑ n ∈ A, e ((n : ℝ) * (b : ℝ) / d)‖ ^ 2 ≤
      ∑ d ∈ Finset.Icc 1 Q,
      ∑ b ∈ (Finset.range d).filter (fun b => Nat.Coprime b d),
        ‖∑ n ∈ A, e ((n : ℝ) * (b : ℝ) / d)‖ ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro _ _ _
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_sift_sum : (A.card : ℝ) ^ 2 * ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
      ∏ p ∈ d.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p) ≤
      ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∑ b ∈ (Finset.range d).filter (fun b => Nat.Coprime b d),
          ‖∑ n ∈ A, e ((n : ℝ) * (b : ℝ) / d)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨hd_Icc, hd_sq⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdQ⟩ := Finset.mem_Icc.mp hd_Icc
    refine squarefree_sifting hd1 hd_sq A ω fun p hp_mem => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_le : p ≤ Q := le_trans (Nat.le_of_dvd (by omega) hp_dvd) hdQ
    exact hω p hp_prime hp_le
  have h_sq_le : (A.card : ℝ) * ((A.card : ℝ) * ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
      ∏ p ∈ d.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p)) ≤
      (A.card : ℝ) * ((Q : ℝ) ^ 2 + Real.pi * N) := by
    calc (A.card : ℝ) * ((A.card : ℝ) * ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
            ∏ p ∈ d.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p))
        = (A.card : ℝ) ^ 2 * ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
            ∏ p ∈ d.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p) := by ring
      _ ≤ _ := h_sift_sum
      _ ≤ _ := h_sub_sum
      _ ≤ ((Q : ℝ) ^ 2 + Real.pi * N) * (A.card : ℝ) := h_als
      _ = (A.card : ℝ) * ((Q : ℝ) ^ 2 + Real.pi * N) := by ring
  exact le_of_mul_le_mul_left h_sq_le hA_pos

end Sifting

section SumSqfreeInvTotient

/-- Harmonic sum lower bound: `Real.log (Q + 1) ≤ ∑ k ∈ Finset.Icc 1 Q, (1 : ℝ) / k`. -/
lemma log_add_one_le_harmonic (Q : ℕ) :
    Real.log ((Q : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 Q, (1 : ℝ) / k := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h_step : Real.log ((Q : ℝ) + 1 + 1) - Real.log ((Q : ℝ) + 1) ≤ 1 / ((Q : ℝ) + 1) := by
      have h_pos1 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
      have h_pos2 : (0 : ℝ) < ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) := by positivity
      rw [← Real.log_div (by positivity) h_pos1.ne']
      have h_le := Real.log_le_sub_one_of_pos h_pos2
      have h_eq : ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) - 1 = 1 / ((Q : ℝ) + 1) := by
        field_simp [h_pos1.ne']
        ring
      linarith
    push_cast
    linarith

/-- Lower bound on the Selberg-type sum over squarefree moduli coprime to `q`:
`Real.log (Q + 1) * (q.totient : ℝ) / q ≤ ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Squarefree d ∧ Nat.Coprime d q), (1 : ℝ) / d.totient`. -/
lemma sum_sqfree_inv_totient_lower {q : ℕ} (hq : 1 ≤ q) (Q : ℕ) :
    Real.log ((Q : ℝ) + 1) * (q.totient : ℝ) / q ≤
      ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Squarefree d ∧ Nat.Coprime d q),
        (1 : ℝ) / d.totient := by
  -- For any finite set `P` of primes, `∑_{k ∈ Icc 1 Q, k.primeFactors ⊆ P} 1/k ≤ ∏_{p ∈ P} p / (p - 1)`.
  have h_prod_bound : ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      ∑ k ∈ (Finset.Icc 1 Q).filter (fun k => k.primeFactors ⊆ P), (1 : ℝ) / k ≤
        ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) := by
    intro P hP
    induction P using Finset.induction with
    | empty =>
      have h_sub : (Finset.Icc 1 Q).filter (fun k => k.primeFactors ⊆ ∅) ⊆ {1} := by
        intro k hk
        obtain ⟨hk_Icc, hk_sub⟩ := Finset.mem_filter.mp hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_Icc).1
        have hk_pf : k.primeFactors = ∅ := Finset.subset_empty.mp hk_sub
        rw [Finset.mem_singleton]
        by_contra hk_ne
        obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hk_ne
        have hp_mem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, by omega⟩
        rw [hk_pf] at hp_mem
        exact Finset.notMem_empty p hp_mem
      calc ∑ k ∈ (Finset.Icc 1 Q).filter (fun k => k.primeFactors ⊆ ∅), (1 : ℝ) / k
          ≤ ∑ k ∈ ({1} : Finset ℕ), (1 : ℝ) / k :=
            Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => by positivity)
        _ = 1 := by simp
        _ = ∏ p ∈ (∅ : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1) := by simp
    | @insert p P hp_not_mem ih =>
      have hp_prime : p.Prime := hP p (Finset.mem_insert_self p P)
      have hP' : ∀ r ∈ P, r.Prime := fun r hr => hP r (Finset.mem_insert_of_mem hr)
      have ih' := ih hP'
      -- Split each `k` with `k.primeFactors ⊆ insert p P` as `p ^ j * k'` with `j ≤ Q` and `k'.primeFactors ⊆ P`.
      let S_all := (Finset.Icc 1 Q).filter (fun k => k.primeFactors ⊆ insert p P)
      let S_P := (Finset.Icc 1 Q).filter (fun k => k.primeFactors ⊆ P)
      let f_split : ℕ × ℕ → ℕ := fun ⟨j, k'⟩ => p ^ j * k'
      have h_cov : S_all ⊆ (Finset.range (Q + 1) ×ˢ S_P).image f_split := by
        intro k hk
        obtain ⟨hk_Icc, hk_sub⟩ := Finset.mem_filter.mp hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_Icc).1
        have hkQ : k ≤ Q := (Finset.mem_Icc.mp hk_Icc).2
        set j := k.factorization p
        set k' := k / p ^ j
        have hpj_dvd : p ^ j ∣ k := Nat.ordProj_dvd k p
        have hk_eq : p ^ j * k' = k := Nat.mul_div_cancel' hpj_dvd
        have hj_le : j < Q + 1 := by
          have hpj_le : p ^ j ≤ k := Nat.le_of_dvd (by omega) hpj_dvd
          have h_j_lt : j < p ^ j := Nat.lt_pow_self hp_prime.one_lt
          omega
        have hk'_pos : 1 ≤ k' :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hpj_dvd) (pow_pos hp_prime.pos _)
        have hk'_le : k' ≤ Q := le_trans (Nat.div_le_self k _) hkQ
        have hk'_pf : k'.primeFactors ⊆ P := by
          intro r hr
          have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
          have hr_dvd : r ∣ k' := Nat.dvd_of_mem_primeFactors hr
          have hr_dvd_k : r ∣ k := dvd_trans hr_dvd ⟨p ^ j, by rw [← hk_eq, mul_comm]⟩
          have hr_mem_k : r ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_k, by omega⟩
          rcases Finset.mem_insert.mp (hk_sub hr_mem_k) with rfl | hrP
          · exact (Nat.not_dvd_ordCompl hp_prime (by omega : k ≠ 0) hr_dvd).elim
          · exact hrP
        refine Finset.mem_image.mpr ⟨⟨j, k'⟩, Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hj_le, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk'_pos, hk'_le⟩, hk'_pf⟩⟩,
          hk_eq⟩
      have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
      have h_geom : ∑ j ∈ Finset.range (Q + 1), (1 : ℝ) / (p : ℝ) ^ j ≤ (p : ℝ) / ((p : ℝ) - 1) := by
        have hp_inv_lt1 : (1 : ℝ) / p < 1 := div_lt_one (by positivity) |>.mpr hp_gt1
        have hp_sub_ne : (1 : ℝ) - (1 : ℝ) / p ≠ 0 := by linarith
        have h_eq : ∑ j ∈ Finset.range (Q + 1), ((1 : ℝ) / p) ^ j =
            (1 - ((1 : ℝ) / p) ^ (Q + 1)) / (1 - (1 : ℝ) / p) := by
          rw [geom_sum_eq hp_inv_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        simp_rw [one_div_pow] at h_eq
        rw [h_eq]
        have h_num : 1 - (1 : ℝ) / (p : ℝ) ^ (Q + 1) ≤ 1 := sub_le_self _ (by positivity)
        have h_den_pos : 0 < 1 - (1 : ℝ) / p := sub_pos.mpr hp_inv_lt1
        calc (1 - (1 : ℝ) / (p : ℝ) ^ (Q + 1)) / (1 - (1 : ℝ) / p)
            ≤ 1 / (1 - (1 : ℝ) / p) := div_le_div_of_nonneg_right h_num h_den_pos.le
          _ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp [hp_gt1.ne']
      have h_sum_im : ∀ (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (g : ℕ → ℝ),
          (∀ y, 0 ≤ g y) → ∑ y ∈ S.image f, g y ≤ ∑ x ∈ S, g (f x) := by
        intro S f g hg
        induction S using Finset.induction with
        | empty => simp
        | @insert a s has ih_s =>
          rw [Finset.image_insert, Finset.sum_insert has]
          by_cases hmem : f a ∈ s.image f
          · rw [Finset.insert_eq_of_mem hmem]
            linarith [hg (f a)]
          · rw [Finset.sum_insert hmem]
            linarith
      rw [Finset.prod_insert hp_not_mem]
      calc ∑ k ∈ S_all, (1 : ℝ) / k
          ≤ ∑ k ∈ (Finset.range (Q + 1) ×ˢ S_P).image f_split, (1 : ℝ) / k :=
            Finset.sum_le_sum_of_subset_of_nonneg h_cov (fun _ _ _ => by positivity)
        _ ≤ ∑ x ∈ Finset.range (Q + 1) ×ˢ S_P, (1 : ℝ) / (f_split x) :=
            h_sum_im (Finset.range (Q + 1) ×ˢ S_P) f_split (fun k : ℕ => (1 : ℝ) / k)
              (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
        _ = (∑ j ∈ Finset.range (Q + 1), (1 : ℝ) / (p : ℝ) ^ j) * ∑ k' ∈ S_P, (1 : ℝ) / k' := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k' _ => ?_
            dsimp [f_split]
            push_cast
            ring
        _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ∏ r ∈ P, (r : ℝ) / ((r : ℝ) - 1) :=
            mul_le_mul h_geom ih' (Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
              (div_nonneg (Nat.cast_nonneg _) (by linarith [hp_gt1]))
  -- Express `∏ p ∈ q.primeFactors, p / (p - 1) = q / q.totient`
  have h_tot_prod : ∀ m : ℕ, 1 ≤ m →
      ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) = (m : ℝ) / m.totient := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    have h_eq := Nat.totient_eq_mul_prod_factors m
    -- `m.totient * ∏ p ∈ m.primeFactors, p = m * ∏ p ∈ m.primeFactors, (p - 1)`?
    -- Actually `Nat.totient_eq_div_primeFactors_mul` or `Nat.totient_eq_mul_prod_factors`
    have h_tot_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have h_prod_pos : 0 < ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
      refine Finset.prod_pos fun p hp => ?_
      have hp1 : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
      have : (1 : ℝ) < p := by exact_mod_cast hp1
      linarith
    have h_nat : (m.totient : ℚ) = m * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) := by
      rw [Nat.totient_eq_mul_prod_factors m]
    have h_real : (m.totient : ℝ) = m * ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
      simpa using congrArg (Rat.cast (K := ℝ)) h_nat
    have h_inv : ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) =
        (∏ p ∈ m.primeFactors, ((p : ℝ) - 1) / p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp [hp0]
    rw [h_inv] at h_real
    have h_prod_inv : ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
        (∏ p ∈ m.primeFactors, ((p : ℝ) - 1) / p)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => inv_div _ _ |>.symm
    rw [h_prod_inv]
    have h_m_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have h_prod_ne : ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) / p ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have hp1 : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
      have hp_pos : (0 : ℝ) < p := by positivity
      have : (1 : ℝ) < p := by exact_mod_cast hp1
      exact div_ne_zero (by linarith) hp_pos.ne'
    field_simp [h_tot_pos.ne', h_m_ne, h_prod_ne] at h_real ⊢
    linarith
  -- Partition `k ∈ Icc 1 Q` by `d = ∏ p ∈ (k.primeFactors \ q.primeFactors), p`
  let D_set := (Finset.Icc 1 Q).filter (fun d => Squarefree d ∧ Nat.Coprime d q)
  let rad_cop : ℕ → ℕ := fun k => ∏ p ∈ k.primeFactors \ q.primeFactors, p
  have h_prod_dvd : ∀ (S : Finset ℕ) (f : ℕ → ℕ) (k : ℕ),
      (∀ p ∈ S, ∀ r ∈ S, p ≠ r → Nat.Coprime (f p) (f r)) →
      (∀ p ∈ S, f p ∣ k) → (∏ p ∈ S, f p) ∣ k := by
    intro S f k hcop hdvd
    induction S using Finset.induction with
    | empty => simp
    | @insert p s hps ih_s =>
      rw [Finset.prod_insert hps]
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_
        (hdvd p (Finset.mem_insert_self p s))
        (ih_s (fun a ha b hb hab => hcop a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)
          (fun a ha => hdvd a (Finset.mem_insert_of_mem ha)))
      exact Nat.coprime_prod_right_iff.mpr fun r hr =>
        hcop p (Finset.mem_insert_self p s) r (Finset.mem_insert_of_mem hr) (fun h => hps (h ▸ hr))
  have h_rad_dvd : ∀ k : ℕ, 1 ≤ k → rad_cop k ∣ k := by
    intro k hk
    dsimp [rad_cop]
    refine h_prod_dvd _ id k ?_ ?_
    · intro p hp r hr hpr
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).coprime_iff_not_dvd.mpr fun h =>
        hpr ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
          (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1)).mp h)
    · intro p hp
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  have h_rad_mem : ∀ k ∈ Finset.Icc 1 Q, rad_cop k ∈ D_set := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkQ : k ≤ Q := (Finset.mem_Icc.mp hk).2
    have hd_pos : 1 ≤ rad_cop k := by
      dsimp [rad_cop]
      exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
    have hd_le : rad_cop k ≤ Q := le_trans (Nat.le_of_dvd (by omega) (h_rad_dvd k hk1)) hkQ
    have hd_sq : Squarefree (rad_cop k) := by
      have h_sq_prod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
        intro S hS
        induction S using Finset.induction with
        | empty => simp
        | @insert p s hps ih =>
          rw [Finset.prod_insert hps, Nat.squarefree_mul ?_]
          · exact ⟨(hS p (Finset.mem_insert_self p s)).squarefree,
              ih (fun r hr => hS r (Finset.mem_insert_of_mem hr))⟩
          · refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
            have hp_p := hS p (Finset.mem_insert_self p s)
            have hr_p := hS r (Finset.mem_insert_of_mem hr)
            exact (hp_p.coprime_iff_not_dvd).mpr fun h =>
              hps ((Nat.prime_dvd_prime_iff_eq hp_p hr_p).mp h ▸ hr)
      exact h_sq_prod _ fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    have hd_cop : Nat.Coprime (rad_cop k) q := by
      dsimp [rad_cop]
      refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
      have hp_sdiff := Finset.mem_sdiff.mp hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp_sdiff.1
      refine hp_prime.coprime_iff_not_dvd.mpr fun hdvd => ?_
      exact hp_sdiff.2 (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, by omega⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_sq, hd_cop⟩
  -- For each `d ∈ D_set`, every `k ∈ Icc 1 Q` with `rad_cop k = d` factors as `k_q * (d * s)`
  have h_fiber : ∀ d ∈ D_set,
      ∑ k ∈ (Finset.Icc 1 Q).filter (fun k => rad_cop k = d), (1 : ℝ) / k ≤
        ((q : ℝ) / q.totient) * ((1 : ℝ) / d.totient) := by
    intro d hd
    obtain ⟨hd_Icc, hd_sq, hd_cop⟩ := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_Icc).1
    let S_q := (Finset.Icc 1 Q).filter (fun k => k.primeFactors ⊆ q.primeFactors)
    let S_d := (Finset.Icc 1 Q).filter (fun k => k.primeFactors ⊆ d.primeFactors)
    let g_mul : ℕ × ℕ → ℕ := fun ⟨kq, s⟩ => kq * (d * s)
    have h_cov : (Finset.Icc 1 Q).filter (fun k => rad_cop k = d) ⊆ (S_q ×ˢ S_d).image g_mul := by
      intro k hk
      obtain ⟨hk_Icc, hk_rad⟩ := Finset.mem_filter.mp hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_Icc).1
      have hkQ : k ≤ Q := (Finset.mem_Icc.mp hk_Icc).2
      let kq := ∏ p ∈ k.primeFactors ∩ q.primeFactors, p ^ (k.factorization p)
      have hkq_dvd : kq ∣ k := by
        dsimp [kq]
        refine h_prod_dvd _ (fun p => p ^ k.factorization p) k ?_ ?_
        · intro p hp r hr hpr
          have hp_p := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
          have hr_p := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hr).1
          exact (hp_p.coprime_iff_not_dvd.mpr fun h =>
            hpr ((Nat.prime_dvd_prime_iff_eq hp_p hr_p).mp h)).pow _ _
        · intro p _
          exact Nat.ordProj_dvd k p
      have hkq_pos : 1 ≤ kq := by
        dsimp [kq]
        exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos _
      have hkq_le : kq ≤ Q := le_trans (Nat.le_of_dvd (by omega) hkq_dvd) hkQ
      have hkq_pf : kq.primeFactors ⊆ q.primeFactors := by
        intro p hp
        have hp_p := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ kq := Nat.dvd_of_mem_primeFactors hp
        have h_not_cop : ¬ Nat.Coprime p kq := by
          rw [hp_p.coprime_iff_not_dvd]; exact not_not.mpr hp_dvd
        have h_ex : ∃ r ∈ k.primeFactors ∩ q.primeFactors, ¬ Nat.Coprime p (r ^ k.factorization r) := by
          by_contra h_all
          push Not at h_all
          exact h_not_cop (Nat.coprime_prod_right_iff.mpr h_all)
        obtain ⟨r, hr, hr_ncop⟩ := h_ex
        have hr_p := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hr).1
        have h_dvd_pow : p ∣ r ^ k.factorization r := by
          rw [← not_not (a := p ∣ _), ← hp_p.coprime_iff_not_dvd]
          exact hr_ncop
        have hp_dvd_r : p ∣ r := hp_p.dvd_of_dvd_pow h_dvd_pow
        have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp_p hr_p).mp hp_dvd_r
        exact hpr ▸ (Finset.mem_inter.mp hr).2
      let k' := k / kq
      have hk_eq1 : kq * k' = k := Nat.mul_div_cancel' hkq_dvd
      have hk'_pos : 1 ≤ k' := Nat.div_pos (Nat.le_of_dvd hk1 hkq_dvd) hkq_pos
      have hd_dvd_k' : d ∣ k' := by
        have h_rad_dvd_k : d ∣ k := hk_rad ▸ h_rad_dvd k hk1
        have h_cop_dkq : Nat.Coprime d kq := by
          refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
          have hp_q := (Finset.mem_inter.mp hp).2
          have hp_p := Nat.prime_of_mem_primeFactors hp_q
          have hp_dvd_q := Nat.dvd_of_mem_primeFactors hp_q
          exact (hd_cop.symm.coprime_dvd_left hp_dvd_q).symm.pow_right _
        exact h_cop_dkq.dvd_of_dvd_mul_left (hk_eq1.symm ▸ h_rad_dvd_k)
      let s := k' / d
      have hk'_eq : d * s = k' := Nat.mul_div_cancel' hd_dvd_k'
      have hs_pos : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd hk'_pos hd_dvd_k') hd1
      have hs_le : s ≤ Q := le_trans (Nat.le_of_dvd (by omega) (show s ∣ k' from ⟨d, by rw [← hk'_eq, mul_comm]⟩))
        (le_trans (Nat.div_le_self k kq) hkQ)
      have hs_pf : s.primeFactors ⊆ d.primeFactors := by
        intro p hp
        have hp_p := Nat.prime_of_mem_primeFactors hp
        have hp_dvd_s : p ∣ s := Nat.dvd_of_mem_primeFactors hp
        have hp_dvd_k' : p ∣ k' := dvd_trans hp_dvd_s ⟨d, by rw [← hk'_eq, mul_comm]⟩
        have hp_dvd_k : p ∣ k := dvd_trans hp_dvd_k' ⟨kq, by rw [← hk_eq1, mul_comm]⟩
        have hp_mem_k : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_p, hp_dvd_k, by omega⟩
        have hp_not_q : p ∉ q.primeFactors := by
          intro hp_q
          have h_pow_dvd : p ^ k.factorization p ∣ kq := by
            dsimp [kq]
            exact Finset.dvd_prod_of_mem _ (Finset.mem_inter.mpr ⟨hp_mem_k, hp_q⟩)
          have h_p_dvd_kq : p ∣ kq := dvd_trans (dvd_pow_self p (Nat.Prime.factorization_pos_of_dvd hp_p (by omega) hp_dvd_k).ne') h_pow_dvd
          -- Wait: `k = kq * k'` and `v_p(kq) = v_p(k)` so `¬ p ∣ k'`!
          have h_ord_dvd : kq * k' = k := hk_eq1
          have h_v : k.factorization p = kq.factorization p + k'.factorization p := by
            rw [← h_ord_dvd, Nat.factorization_mul (by omega) (by omega), Finsupp.coe_add, Pi.add_apply]
          have h_v_kq : k.factorization p ≤ kq.factorization p := by
            have h1 := Nat.factorization_le_iff_dvd (pow_ne_zero _ hp_p.ne_zero) (by omega) |>.mpr h_pow_dvd
            have h2 := h1 p
            rwa [hp_p.factorization_pow, Finsupp.single_eq_same] at h2
          have h_v_k' : k'.factorization p = 0 := by omega
          have h1 := (Nat.Prime.dvd_iff_one_le_factorization hp_p (by omega : k' ≠ 0)).mp hp_dvd_k'
          omega
        have hp_dvd_d : p ∣ d := hk_rad ▸ Finset.dvd_prod_of_mem (fun x : ℕ => x)
          (Finset.mem_sdiff.mpr ⟨hp_mem_k, hp_not_q⟩)
        rw [← hk_rad]
        exact Nat.mem_primeFactors.mpr ⟨hp_p, hk_rad.symm ▸ hp_dvd_d, by omega⟩
      refine Finset.mem_image.mpr ⟨⟨kq, s⟩, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkq_pos, hkq_le⟩, hkq_pf⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩, hs_pf⟩⟩, ?_⟩
      dsimp [g_mul]
      rw [hk'_eq, hk_eq1]
    have h_bq := h_prod_bound q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    have h_bd := h_prod_bound d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [h_tot_prod q hq] at h_bq
    rw [h_tot_prod d hd1] at h_bd
    have h_sum_im' : ∀ (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (g : ℕ → ℝ),
        (∀ y, 0 ≤ g y) → ∑ y ∈ S.image f, g y ≤ ∑ x ∈ S, g (f x) := by
      intro S f g hg
      induction S using Finset.induction with
      | empty => simp
      | @insert a s has ih_s =>
        rw [Finset.image_insert, Finset.sum_insert has]
        by_cases hmem : f a ∈ s.image f
        · rw [Finset.insert_eq_of_mem hmem]
          linarith [hg (f a)]
        · rw [Finset.sum_insert hmem]
          linarith
    calc ∑ k ∈ (Finset.Icc 1 Q).filter (fun k => rad_cop k = d), (1 : ℝ) / k
        ≤ ∑ k ∈ (S_q ×ˢ S_d).image g_mul, (1 : ℝ) / k :=
          Finset.sum_le_sum_of_subset_of_nonneg h_cov (fun _ _ _ => by positivity)
      _ ≤ ∑ x ∈ S_q ×ˢ S_d, (1 : ℝ) / (g_mul x) :=
          h_sum_im' (S_q ×ˢ S_d) g_mul (fun k : ℕ => (1 : ℝ) / k)
            (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
      _ = (∑ kq ∈ S_q, (1 : ℝ) / kq) * ((1 : ℝ) / d) * (∑ s ∈ S_d, (1 : ℝ) / s) := by
          rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun kq _ => ?_
          have h_term : ∀ s ∈ S_d, (1 : ℝ) / g_mul (kq, s) = (1 : ℝ) / kq * ((1 : ℝ) / d) * ((1 : ℝ) / s) := by
            intro s _
            dsimp [g_mul]
            push_cast
            ring
          rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum]
      _ ≤ ((q : ℝ) / q.totient) * ((1 : ℝ) / d) * ((d : ℝ) / d.totient) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right h_bq (div_nonneg zero_le_one (Nat.cast_nonneg _))) h_bd
            (Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (div_nonneg zero_le_one (Nat.cast_nonneg _)))
      _ = ((q : ℝ) / q.totient) * ((1 : ℝ) / d.totient) := by
          have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hd_ne]
  have h_harm : ∑ k ∈ Finset.Icc 1 Q, (1 : ℝ) / k ≤
      ((q : ℝ) / q.totient) * ∑ d ∈ D_set, (1 : ℝ) / d.totient := by
    rw [← Finset.sum_fiberwise_of_maps_to h_rad_mem (fun k => (1 : ℝ) / k), Finset.mul_sum]
    exact Finset.sum_le_sum h_fiber
  have h_log := (log_add_one_le_harmonic Q).trans h_harm
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h_tot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  rw [div_le_iff₀ hq_pos]
  calc Real.log ((Q : ℝ) + 1) * q.totient
      ≤ (((q : ℝ) / q.totient) * ∑ d ∈ D_set, (1 : ℝ) / d.totient) * q.totient :=
        mul_le_mul_of_nonneg_right h_log h_tot_pos.le
    _ = (∑ d ∈ D_set, (1 : ℝ) / d.totient) * q := by
        field_simp [h_tot_pos.ne']

end SumSqfreeInvTotient

section BrunTitchmarsh

/-- **Brun–Titchmarsh inequality via the Arithmetic Large Sieve**:
for any `x : ℝ` with `0 ≤ x`, `y : ℝ`, `q : ℕ`, `a : ℕ` with `1 ≤ q`, `(q : ℝ) < y`,
and `Nat.Coprime a q`, the number of primes `p` in `(x, x + y]` with `p ≡ a [MOD q]` satisfies
`#((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])) ≤ (4 * Real.pi + 4) * y / (q.totient * Real.log (y / q))`. -/
theorem brun_titchmarsh_large_sieve {x y : ℝ} (hx : 0 ≤ x) {q a : ℕ} (hq : 1 ≤ q)
    (hyq : (q : ℝ) < y) (_hcop : Nat.Coprime a q) :
    (((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℝ) ≤
      (4 * Real.pi + 4) * y / (q.totient * Real.log (y / q)) := by
  let P := (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hy_pos : 0 < y := lt_trans hq_pos hyq
  have h_yq_gt1 : 1 < y / q := (one_lt_div hq_pos).mpr hyq
  have h_log_pos : 0 < Real.log (y / q) := Real.log_pos h_yq_gt1
  have h_tot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  -- Map each `p ∈ P` to `m = (p - (a % q)) / q : ℤ` in `Ioc M (M + N)`
  let a0 := a % q
  have ha0_lt : a0 < q := Nat.mod_lt a (by omega)
  have hp_mod : ∀ p ∈ P, p % q = a0 := fun p hp => (Finset.mem_filter.mp hp).2.2
  -- Trivial bound on `P.card`: `P.card ≤ ⌊y / q⌋₊ + 1`
  -- Wait: for `p ∈ P`, `(x < p ≤ x + y`? No, `⌊x⌋₊ < p ≤ ⌊x + y⌋₊`, so `p - (⌊x⌋₊ + 1) ≤ y`!)
  let M : ℤ := ⌊(x - a0) / q⌋
  let N : ℕ := ⌊y / q⌋₊ + 2
  let toM : ℕ → ℤ := fun p => ((p : ℤ) - a0) / q
  have h_toM_inj : ∀ p₁ ∈ P, ∀ p₂ ∈ P, toM p₁ = toM p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ h_eq
    have h1 : (p₁ : ℤ) = toM p₁ * q + a0 := by
      have hm : (p₁ : ℤ) % q = a0 := by exact_mod_cast hp_mod p₁ hp₁
      have ha0_mod : (a0 : ℤ) % q = a0 := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha0_lt)
      have hmod0 : ((p₁ : ℤ) - a0) % q = 0 := by rw [Int.sub_emod, hm, ha0_mod, sub_self, Int.zero_emod]
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod0
      have h_toM : toM p₁ = k := by
        dsimp [toM]
        rw [hk, Int.mul_ediv_cancel_left _ (by exact_mod_cast hq_pos.ne')]
      rw [h_toM]
      linarith
    have h2 : (p₂ : ℤ) = toM p₂ * q + a0 := by
      have hm : (p₂ : ℤ) % q = a0 := by exact_mod_cast hp_mod p₂ hp₂
      have ha0_mod : (a0 : ℤ) % q = a0 := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha0_lt)
      have hmod0 : ((p₂ : ℤ) - a0) % q = 0 := by rw [Int.sub_emod, hm, ha0_mod, sub_self, Int.zero_emod]
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod0
      have h_toM : toM p₂ = k := by
        dsimp [toM]
        rw [hk, Int.mul_ediv_cancel_left _ (by exact_mod_cast hq_pos.ne')]
      rw [h_toM]
      linarith
    have : (p₁ : ℤ) = p₂ := by rw [h1, h2, h_eq]
    exact_mod_cast this
  have h_toM_mem : ∀ p ∈ P, toM p ∈ Finset.Ioc M (M + N) := by
    intro p hp
    have hp_Ioc := (Finset.mem_filter.mp hp).1
    have hp1 : ⌊x⌋₊ < p := (Finset.mem_Ioc.mp hp_Ioc).1
    have hp2 : p ≤ ⌊x + y⌋₊ := (Finset.mem_Ioc.mp hp_Ioc).2
    have hx_lt_p : x < p := by
      by_contra h_le
      push Not at h_le
      have : p ≤ ⌊x⌋₊ := Nat.le_floor h_le
      omega
    have hp_le_xy : (p : ℝ) ≤ x + y :=
      le_trans (Nat.cast_le.mpr hp2) (Nat.floor_le (by positivity))
    have hm_dvd : ((q : ℤ) ∣ (p : ℤ) - a0) := by
      have hm : (p : ℤ) % q = a0 := by exact_mod_cast hp_mod p hp
      have ha0_mod : (a0 : ℤ) % q = a0 := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha0_lt)
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hm, ha0_mod, sub_self, Int.zero_emod])
    have h_toM_r : (toM p : ℝ) = ((p : ℝ) - a0) / q := by
      obtain ⟨k, hk⟩ := hm_dvd
      have hk_eq : toM p = k := by
        dsimp [toM]
        rw [hk, Int.mul_ediv_cancel_left _ (by exact_mod_cast hq_pos.ne')]
      rw [hk_eq]
      have hk_r : (p : ℝ) - a0 = q * k := by exact_mod_cast hk
      rw [hk_r, mul_div_cancel_left₀ _ hq_pos.ne']
    rw [Finset.mem_Ioc]
    constructor
    · have h_lt : (x - a0) / q < toM p := by
        rw [h_toM_r]
        exact div_lt_div_of_pos_right (by linarith) hq_pos
      have hM_le : (M : ℝ) ≤ (x - a0) / q := Int.floor_le _
      have : (M : ℝ) < toM p := lt_of_le_of_lt hM_le h_lt
      exact_mod_cast this
    · have h_le : (toM p : ℝ) ≤ (x + y - a0) / q := by
        rw [h_toM_r]
        exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
      have hM_gt : (x - a0) / q - 1 < M := Int.sub_one_lt_floor _
      have hN_gt : y / q < ⌊y / q⌋₊ + 1 := Nat.lt_floor_add_one _
      have h_sum : (x + y - a0) / q < (M : ℝ) + N := by
        have hN_r : (N : ℝ) = ⌊y / q⌋₊ + 2 := by push_cast [N]; ring
        rw [hN_r]
        have : (x + y - a0) / q = (x - a0) / q + y / q := by ring
        linarith
      have : (toM p : ℝ) < (M + N : ℤ) := by push_cast; linarith
      have : toM p < M + N := by exact_mod_cast this
      exact this.le
  let A : Finset ℤ := P.image toM
  have hA_card : A.card = P.card := Finset.card_image_of_injOn h_toM_inj
  have hA_sub : A ⊆ Finset.Ioc M (M + N) := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact h_toM_mem p hp
  -- Case 1: `y / q < 4`, use `P.card ≤ N = ⌊y/q⌋₊ + 2 ≤ 5` and `2*(π+2)*(y/q)/(log(y/q))`
  by_cases h_small : y / q < 4
  · have hP_le_N : (P.card : ℝ) ≤ N := by
      rw [← hA_card]
      have h_sub_card : A.card ≤ (Finset.Ioc M (M + N)).card := Finset.card_le_card hA_sub
      have h_ioc_card : (Finset.Ioc M (M + N)).card = N := by
        rw [Int.card_Ioc]
        omega
      rw [h_ioc_card] at h_sub_card
      exact_mod_cast h_sub_card
    have hN_le : (N : ℝ) ≤ 5 := by
      have : ⌊y / q⌋₊ ≤ 3 := by
        by_contra h4
        have h4' : 4 ≤ ⌊y / q⌋₊ := by omega
        have : (4 : ℝ) ≤ y / q := le_trans (by exact_mod_cast h4') (Nat.floor_le (by positivity))
        linarith
      have h1 : N ≤ 5 := by omega
      exact_mod_cast h1
    have h_e_bound : (4 * Real.pi + 4) * (y / q) / Real.log (y / q) ≥ (4 * Real.pi + 4) * Real.exp 1 := by
      have h_log_le : Real.log (y / q) ≤ (y / q) / Real.exp 1 := by
        have h_yq_pos : 0 < y / q := div_pos hy_pos hq_pos
        have h1 := Real.log_le_sub_one_of_pos (div_pos h_yq_pos (Real.exp_pos 1))
        rw [Real.log_div h_yq_pos.ne' (Real.exp_ne_zero 1), Real.log_exp] at h1
        linarith
      have h_exp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have h_div : Real.exp 1 ≤ (y / q) / Real.log (y / q) := by
        rw [le_div_iff₀ h_log_pos]
        rw [le_div_iff₀ h_exp_pos] at h_log_le
        linarith
      calc (4 * Real.pi + 4) * Real.exp 1 ≤ (4 * Real.pi + 4) * ((y / q) / Real.log (y / q)) :=
            mul_le_mul_of_nonneg_left h_div (by positivity)
        _ = (4 * Real.pi + 4) * y / (q * Real.log (y / q)) := by ring
        _ ≤ (4 * Real.pi + 4) * (y / q) / Real.log (y / q) := by ring_nf; rfl
    have h_tot_le_q : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have h_exp1_gt : 2 < Real.exp 1 := by
      have := Real.add_one_lt_exp one_ne_zero
      linarith
    have h_pi_nonneg : 0 ≤ Real.pi := Real.pi_pos.le
    calc (P.card : ℝ) ≤ 5 := le_trans hP_le_N hN_le
      _ ≤ (4 * Real.pi + 4) * Real.exp 1 := by nlinarith
      _ ≤ (4 * Real.pi + 4) * (y / q) / Real.log (y / q) := h_e_bound
      _ = (4 * Real.pi + 4) * y / (q * Real.log (y / q)) := by ring
      _ ≤ (4 * Real.pi + 4) * y / (q.totient * Real.log (y / q)) := by
          gcongr
  -- Case 2: `4 ≤ y / q`, apply `sifting_large_sieve` with `Q = ⌊√(y / q)⌋₊`!
  · have h_yq_ge4 : 4 ≤ y / q := not_lt.mp h_small
    set Q : ℕ := ⌊Real.sqrt (y / q)⌋₊
    have hQ_ge2 : 2 ≤ Q := by
      have h_sqrt_ge2 : 2 ≤ Real.sqrt (y / q) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      exact Nat.le_floor h_sqrt_ge2
    have hQ1 : 1 ≤ Q := by omega
    let P' := P.filter (fun p => Q < p)
    let P_small := P.filter (fun p => p ≤ Q)
    have hP_split : P.card ≤ P'.card + P_small.card := by
      calc P.card = (P' ∪ P_small).card := by
            congr 1; ext p
            by_cases h : Q < p
            · simp [P', P_small, h]
            · simp [P', P_small, h]; omega
        _ ≤ P'.card + P_small.card := Finset.card_union_le _ _
    have hP_small_le : (P_small.card : ℝ) ≤ Q := by
      have h_sub : P_small ⊆ Finset.Icc 1 Q := by
        intro p hp
        have hp_f := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp_f.1).2.1.pos, hp_f.2⟩
      have h_le : P_small.card ≤ Q := by
        simpa using (Finset.card_le_card h_sub)
      exact_mod_cast h_le
    let A' : Finset ℤ := P'.image toM
    have hA'_card : A'.card = P'.card :=
      Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ h =>
        h_toM_inj p₁ (Finset.mem_filter.mp hp₁).1 p₂ (Finset.mem_filter.mp hp₂).1 h)
    have hA'_sub : A' ⊆ Finset.Ioc M (M + N) := by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      exact h_toM_mem p (Finset.mem_filter.mp hp).1
    let ω : ℕ → ℕ := fun p => if ¬ p ∣ q ∧ p ≤ Q ∧ p.Prime then 1 else 0
    have hω_cond : ∀ p, p.Prime → p ≤ Q → ω p < p ∧ (A'.image (fun n : ℤ => (n : ZMod p))).card ≤ p - ω p := by
      intro p hp hpQ
      have : NeZero p := ⟨hp.ne_zero⟩
      by_cases hpq : p ∣ q
      · simp only [ω, hpq, not_true_eq_false, false_and, ↓reduceIte, Nat.sub_zero]
        refine ⟨hp.pos, ?_⟩
        calc (A'.image (fun n : ℤ => (n : ZMod p))).card ≤ (Finset.univ : Finset (ZMod p)).card :=
              Finset.card_le_univ _
          _ = p := ZMod.card p
      · have hω1 : ω p = 1 := by simp [ω, hpq, hpQ, hp]
        rw [hω1]
        refine ⟨hp.one_lt, ?_⟩
        have h_cop_qp : Nat.Coprime (q : ℕ) p := (hp.coprime_iff_not_dvd.mpr hpq).symm
        have h_unit_q : IsUnit (q : ZMod p) := (ZMod.isUnit_iff_coprime q p).mpr h_cop_qp
        let r_forbid : ZMod p := -((a0 : ZMod p) * (h_unit_q.unit⁻¹ : (ZMod p)ˣ))
        have h_sub_erase : A'.image (fun n : ℤ => (n : ZMod p)) ⊆ (Finset.univ : Finset (ZMod p)).erase r_forbid := by
          intro r hr
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
          obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hm
          have hp₀_P := (Finset.mem_filter.mp hp₀).1
          have hp₀_gt : Q < p₀ := (Finset.mem_filter.mp hp₀).2
          have hp₀_prime : p₀.Prime := (Finset.mem_filter.mp hp₀_P).2.1
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro h_eq
          have hm_zmod : (q : ZMod p) * (toM p₀ : ZMod p) + a0 = 0 := by
            rw [h_eq]
            dsimp [r_forbid]
            have hq_inv : (q : ZMod p) * (h_unit_q.unit⁻¹ : (ZMod p)ˣ) = 1 := by
              calc (q : ZMod p) * ↑h_unit_q.unit⁻¹
                  = ↑h_unit_q.unit * ↑h_unit_q.unit⁻¹ := rfl
                _ = 1 := Units.mul_inv _
            calc (q : ZMod p) * -((a0 : ZMod p) * ↑h_unit_q.unit⁻¹) + a0
                = -(a0 * ((q : ZMod p) * ↑h_unit_q.unit⁻¹)) + a0 := by ring
              _ = -(a0 * 1) + a0 := by rw [hq_inv]
              _ = 0 := by ring
          have hp_dvd_p₀ : (p : ℤ) ∣ (p₀ : ℤ) := by
            have h_p₀_eq : (p₀ : ℤ) = q * toM p₀ + a0 := by
              have hm : (p₀ : ℤ) % q = a0 := by exact_mod_cast hp_mod p₀ hp₀_P
              have ha0_mod : (a0 : ℤ) % q = a0 := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha0_lt)
              have hmod0 : ((p₀ : ℤ) - a0) % q = 0 := by rw [Int.sub_emod, hm, ha0_mod, sub_self, Int.zero_emod]
              obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod0
              have h_toM : toM p₀ = k := by
                dsimp [toM]
                rw [hk, Int.mul_ediv_cancel_left _ (by exact_mod_cast hq_pos.ne')]
              rw [h_toM]
              linarith
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, h_p₀_eq]
            push_cast
            exact hm_zmod
          have hp_dvd_nat : p ∣ p₀ := by exact_mod_cast hp_dvd_p₀
          have hp_eq_p₀ : p = p₀ := by
            rcases (Nat.dvd_prime hp₀_prime).mp hp_dvd_nat with h1 | h2
            · exact (hp.ne_one h1).elim
            · exact h2
          omega
        calc (A'.image (fun n : ℤ => (n : ZMod p))).card
            ≤ ((Finset.univ : Finset (ZMod p)).erase r_forbid).card := Finset.card_le_card h_sub_erase
          _ = p - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
    have h_sift := sifting_large_sieve hQ1 hA'_sub ω hω_cond
    -- Lower bound the sifting sum by `sum_sqfree_inv_totient_lower`
    have h_sift_sum_eq : ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ d.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p) ≥
        ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Squarefree d ∧ Nat.Coprime d q),
          (1 : ℝ) / d.totient := by
      refine le_trans (Finset.sum_le_sum fun d hd => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
      swap
      · intro d hd
        obtain ⟨hd_Icc, hd_sq, _⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨hd_Icc, hd_sq⟩
      swap
      · intro d _ _
        exact Finset.prod_nonneg fun p _ => by
          by_cases hp : ¬ p ∣ q ∧ p ≤ Q ∧ p.Prime
          · have hω_p : ω p = 1 := by simp [ω, hp]
            rw [hω_p]
            exact div_nonneg (Nat.cast_nonneg 1) (sub_nonneg.mpr (by exact_mod_cast hp.2.2.one_lt.le))
          · simp [ω, hp]
      · obtain ⟨hd_Icc, hd_sq, hd_cop⟩ := Finset.mem_filter.mp hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_Icc).1
        have hdQ : d ≤ Q := (Finset.mem_Icc.mp hd_Icc).2
        have h_tot_d : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
          have h_nat := Nat.totient_eq_prod_factorization (by omega : d ≠ 0)
          -- For squarefree `d`, `d.factorization p = 1` for `p ∈ d.primeFactors`!
          have h_fac : ∀ p ∈ d.primeFactors, d.factorization p = 1 := by
            intro p hp
            have hp_p := Nat.prime_of_mem_primeFactors hp
            have hp_dvd := Nat.dvd_of_mem_primeFactors hp
            have hp2 : ¬ p * p ∣ d := fun h => hp_p.not_isUnit (hd_sq p h)
            have h_le : d.factorization p ≤ 1 := by
              by_contra h_gt
              have h2 : 2 ≤ d.factorization p := by omega
              have h_dvd2 : p ^ 2 ∣ d := dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd d p)
              rw [sq] at h_dvd2
              exact hp2 h_dvd2
            have h1 : 1 ≤ d.factorization p := hp_p.factorization_pos_of_dvd (by omega) hp_dvd
            omega
          have h_prod_nat : d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
            rw [h_nat, Finsupp.prod, Nat.support_factorization]
            refine Finset.prod_congr rfl fun p hp => ?_
            simp [h_fac p hp]
          rw [h_prod_nat]
          push_cast
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).pos
          rw [Nat.cast_sub hp1, Nat.cast_one]
        rw [h_tot_d, one_div, ← Finset.prod_inv_distrib]
        refine le_of_eq (Finset.prod_congr rfl fun p hp => ?_)
        have hp_p := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hp_le : p ≤ Q := le_trans (Nat.le_of_dvd (by omega) hp_dvd) hdQ
        have hp_ndvd : ¬ p ∣ q := fun h => hp_p.not_dvd_one (hd_cop.symm ▸ Nat.dvd_gcd h hp_dvd)
        simp [ω, hp_ndvd, hp_le, hp_p]
    have h_low := (sum_sqfree_inv_totient_lower hq Q).trans h_sift_sum_eq
    have h_log_sqrt : (1 / 2 : ℝ) * Real.log (y / q) ≤ Real.log ((Q : ℝ) + 1) := by
      have h_sqrt_lt : Real.sqrt (y / q) < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
      have h_sqrt_pos : 0 < Real.sqrt (y / q) := Real.sqrt_pos.mpr (by positivity)
      rw [one_div_mul_eq_div, ← Real.log_sqrt (by positivity)]
      exact Real.log_le_log h_sqrt_pos h_sqrt_lt.le
    have h_low2 : ((1 / 2 : ℝ) * Real.log (y / q) * q.totient / q) ≤
        ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree, ∏ p ∈ d.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p) := by
      refine le_trans ?_ h_low
      gcongr
    have h_low_pos : 0 < (1 / 2 : ℝ) * Real.log (y / q) * q.totient / q := by positivity
    have hP'_bound : (P'.card : ℝ) * ((1 / 2 : ℝ) * Real.log (y / q) * q.totient / q) ≤
        (Q : ℝ) ^ 2 + Real.pi * N := by
      rw [← hA'_card]
      calc (A'.card : ℝ) * ((1 / 2 : ℝ) * Real.log (y / q) * q.totient / q)
          ≤ (A'.card : ℝ) * ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
              ∏ p ∈ d.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p) :=
            mul_le_mul_of_nonneg_left h_low2 (Nat.cast_nonneg _)
        _ ≤ (Q : ℝ) ^ 2 + Real.pi * N := h_sift
    have hQ_sq : (Q : ℝ) ^ 2 ≤ y / q := by
      have hQ_le : (Q : ℝ) ≤ Real.sqrt (y / q) := Nat.floor_le (Real.sqrt_nonneg _)
      calc (Q : ℝ) ^ 2 ≤ (Real.sqrt (y / q)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
        _ = y / q := Real.sq_sqrt (by positivity)
    have hN_le : (N : ℝ) ≤ (7 / 4 : ℝ) * (y / q) := by
      have h_fl : (⌊y / q⌋₊ : ℝ) ≤ y / q := Nat.floor_le (by positivity)
      have hN_r : (N : ℝ) = (⌊y / q⌋₊ : ℝ) + 2 := by push_cast [N]; ring
      linarith
    have h_rhs_le : (Q : ℝ) ^ 2 + Real.pi * N ≤ (1 + (7 / 4 : ℝ) * Real.pi) * (y / q) := by
      have hpi_pos : 0 ≤ Real.pi := Real.pi_pos.le
      nlinarith
    have hP'_div : (P'.card : ℝ) ≤ 2 * (1 + (7 / 4 : ℝ) * Real.pi) * y / (q.totient * Real.log (y / q)) := by
      have h1 : (P'.card : ℝ) * ((1 / 2 : ℝ) * Real.log (y / q) * q.totient / q) ≤
          (1 + (7 / 4 : ℝ) * Real.pi) * (y / q) := hP'_bound.trans h_rhs_le
      rw [le_div_iff₀ (mul_pos h_tot_pos h_log_pos)]
      have h2 : (P'.card : ℝ) * (Real.log (y / q) * q.totient) ≤
          2 * (1 + (7 / 4 : ℝ) * Real.pi) * y := by
        have h3 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * q by positivity)
        have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
        calc (P'.card : ℝ) * (Real.log (y / q) * q.totient)
            = (P'.card : ℝ) * ((1 / 2 : ℝ) * Real.log (y / q) * q.totient / q) * (2 * q) := by
              field_simp [hq_ne]
          _ ≤ (1 + (7 / 4 : ℝ) * Real.pi) * (y / q) * (2 * q) := h3
          _ = 2 * (1 + (7 / 4 : ℝ) * Real.pi) * y := by field_simp [hq_ne]
      linarith
    -- Finally bound `Q ≤ y / (q.totient * Real.log (y / q))` using `Real.log t ≤ √t` for `t ≥ 4`
    have hQ_small : (Q : ℝ) ≤ y / (q.totient * Real.log (y / q)) := by
      have h_log_le_sqrt : Real.log (y / q) ≤ Real.sqrt (y / q) := by
        set u := Real.sqrt (Real.sqrt (y / q))
        have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
        have h1 := Real.log_le_sub_one_of_pos hu_pos
        rw [show u = Real.sqrt (Real.sqrt (y / q)) from rfl,
          Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by positivity)] at h1
        have hu_sq : u ^ 2 = Real.sqrt (y / q) := Real.sq_sqrt (Real.sqrt_nonneg _)
        nlinarith [sq_nonneg (u - 2)]
      have hQ_le_s : (Q : ℝ) ≤ Real.sqrt (y / q) := Nat.floor_le (Real.sqrt_nonneg _)
      have h_prod_le : (Q : ℝ) * Real.log (y / q) ≤ y / q := by
        calc (Q : ℝ) * Real.log (y / q) ≤ Real.sqrt (y / q) * Real.sqrt (y / q) :=
              mul_le_mul hQ_le_s h_log_le_sqrt h_log_pos.le (Real.sqrt_nonneg _)
          _ = y / q := Real.mul_self_sqrt (by positivity)
      have h_tot_le_q : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
      rw [le_div_iff₀ (mul_pos h_tot_pos h_log_pos)]
      calc (Q : ℝ) * (q.totient * Real.log (y / q))
          ≤ (Q : ℝ) * (q * Real.log (y / q)) := by
            gcongr
        _ = q * ((Q : ℝ) * Real.log (y / q)) := by ring
        _ ≤ q * (y / q) := mul_le_mul_of_nonneg_left h_prod_le hq_pos.le
        _ = y := mul_div_cancel₀ y hq_pos.ne'
    calc (P.card : ℝ) ≤ (P'.card : ℝ) + (P_small.card : ℝ) := by exact_mod_cast hP_split
      _ ≤ (P'.card : ℝ) + Q := add_le_add (le_refl _) hP_small_le
      _ ≤ 2 * (1 + (7 / 4 : ℝ) * Real.pi) * y / (q.totient * Real.log (y / q)) +
            y / (q.totient * Real.log (y / q)) := add_le_add hP'_div hQ_small
      _ = (3 + (7 / 2 : ℝ) * Real.pi) * y / (q.totient * Real.log (y / q)) := by ring
      _ ≤ (4 * Real.pi + 4) * y / (q.totient * Real.log (y / q)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) hy_pos.le)
            (by positivity)

end BrunTitchmarsh

end BrunTitchmarsh
