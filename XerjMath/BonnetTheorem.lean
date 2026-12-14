/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Bonnet's Theorem and Bonnet-Myers Diameter Bound

This file formalizes Bonnet's theorem and the Bonnet-Myers diameter bound via
the second variation of energy (index form) along a unit-speed geodesic.

## Main declarations

- `BonnetTheorem.indexForm`: The index form
  `I(f) = ∫ t in 0..L, ((deriv f t)^2 - K t * (f t)^2)` along a geodesic segment
  of length `L`.
- `BonnetTheorem.indexForm_sin_le`: For `f t = Real.sin (π * t / L)` and
  `K t ≥ κ` on `[0, L]`, `I(f) ≤ (π^2 / L^2 - κ) * (L / 2)`.
- `BonnetTheorem.indexForm_sin_neg`: If `κ > 0` and `L > π / √κ`, then
  `I(f) < 0`, so the geodesic cannot be length-minimizing.
- `BonnetTheorem.bonnet_diameter_bound`: If every minimizing geodesic between
  points `p, q` has nonnegative index form for smooth variations vanishing at
  the endpoints with curvature `K ≥ κ > 0`, then `dist p q ≤ π / √κ`.
- `BonnetTheorem.bonnet_myers_sum_indexForm_le`: Averaging over `n - 1`
  orthogonal parallel directions when Ricci curvature satisfies
  `∑ i, K i t ≥ (n - 1) * κ` gives
  `∑ i, indexForm (K i) L f ≤ (n - 1) * (π^2 / L^2 - κ) * (L / 2)`.
- `BonnetTheorem.bonnet_myers_diameter`: The Bonnet-Myers diameter bound
  `dist p q ≤ π / √κ` under the Ricci curvature lower bound `Ric ≥ (n - 1) * κ`.
-/

public section

open MeasureTheory intervalIntegral

namespace BonnetTheorem

/-- The second-variation index form `I(f) = ∫ t in 0..L, ((deriv f t)^2 - K t * (f t)^2)`
associated with a normal variation field `V(t) = f(t) E(t)` along a unit-speed
geodesic of length `L`. -/
noncomputable def indexForm (K : ℝ → ℝ) (L : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..L, ((deriv f t) ^ 2 - K t * (f t) ^ 2)

private lemma integral_sin_sq_pi_div (L : ℝ) (hL : 0 < L) :
    ∫ t in (0 : ℝ)..L, (Real.sin (Real.pi * t / L)) ^ 2 = L / 2 := by
  let F : ℝ → ℝ := fun t => t / 2 - (L / (4 * Real.pi)) * Real.sin (2 * Real.pi * t / L)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt F ((Real.sin (Real.pi * t / L)) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) t :=
      (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => 2 * Real.pi * x / L) (2 * Real.pi / L) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const L
    have h3 : HasDerivAt (fun x : ℝ => (L / (4 * Real.pi)) * Real.sin (2 * Real.pi * x / L))
        ((L / (4 * Real.pi)) * (Real.cos (2 * Real.pi * t / L) * (2 * Real.pi / L))) t :=
      (h2.sin).const_mul (L / (4 * Real.pi))
    have hsub := h1.sub h3
    convert hsub using 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hL0 : L ≠ 0 := hL.ne'
    have hcos : Real.cos (2 * Real.pi * t / L) = 1 - 2 * (Real.sin (Real.pi * t / L)) ^ 2 := by
      have harg : 2 * Real.pi * t / L = 2 * (Real.pi * t / L) := by ring
      rw [harg, Real.cos_two_mul']
      have := Real.sin_sq_add_cos_sq (Real.pi * t / L)
      linarith
    rw [hcos]
    field_simp
    ring
  have hint : IntervalIntegrable (fun t => (Real.sin (Real.pi * t / L)) ^ 2) volume 0 L :=
    (by fun_prop : Continuous fun t => (Real.sin (Real.pi * t / L)) ^ 2).intervalIntegrable 0 L
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsinL : Real.sin (2 * Real.pi * L / L) = 0 := by
    have : 2 * Real.pi * L / L = 2 * Real.pi := by field_simp [hL.ne']
    rw [this, Real.sin_two_pi]
  simp [F, hsinL]

private lemma integral_cos_sq_pi_div (L : ℝ) (hL : 0 < L) :
    ∫ t in (0 : ℝ)..L, (Real.cos (Real.pi * t / L)) ^ 2 = L / 2 := by
  have hsum : ∫ t in (0 : ℝ)..L,
      ((Real.sin (Real.pi * t / L)) ^ 2 + (Real.cos (Real.pi * t / L)) ^ 2) = L := by
    have h1 : ∀ t, (Real.sin (Real.pi * t / L)) ^ 2 + (Real.cos (Real.pi * t / L)) ^ 2 = 1 :=
      fun t => Real.sin_sq_add_cos_sq (Real.pi * t / L)
    simp_rw [h1]
    simp
  have hsin_int : IntervalIntegrable (fun t => (Real.sin (Real.pi * t / L)) ^ 2) volume 0 L :=
    (by fun_prop : Continuous fun t => (Real.sin (Real.pi * t / L)) ^ 2).intervalIntegrable 0 L
  have hcos_int : IntervalIntegrable (fun t => (Real.cos (Real.pi * t / L)) ^ 2) volume 0 L :=
    (by fun_prop : Continuous fun t => (Real.cos (Real.pi * t / L)) ^ 2).intervalIntegrable 0 L
  rw [integral_add hsin_int hcos_int, integral_sin_sq_pi_div L hL] at hsum
  linarith

/-- **Index form upper bound** for the sine test function `f(t) = sin(π t / L)`:
if `K t ≥ κ` on `[0, L]`, then `I(f) ≤ (π^2 / L^2 - κ) * (L / 2)`. -/
theorem indexForm_sin_le {L κ : ℝ} (hL : 0 < L) {K : ℝ → ℝ}
    (hK_int : IntervalIntegrable K volume 0 L)
    (hK_ge : ∀ t ∈ Set.Icc (0 : ℝ) L, κ ≤ K t) :
    indexForm K L (fun t => Real.sin (Real.pi * t / L)) ≤
      (Real.pi ^ 2 / L ^ 2 - κ) * (L / 2) := by
  let f : ℝ → ℝ := fun t => Real.sin (Real.pi * t / L)
  have hf_deriv : ∀ t, deriv f t = (Real.pi / L) * Real.cos (Real.pi * t / L) := by
    intro t
    have h_lin : HasDerivAt (fun x : ℝ => Real.pi * x / L) (Real.pi / L) t := by
      simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const L
    exact (h_lin.sin).deriv.trans (by ring)
  have h_deriv_sq : ∀ t, (deriv f t) ^ 2 = (Real.pi ^ 2 / L ^ 2) * (Real.cos (Real.pi * t / L)) ^ 2 := by
    intro t
    rw [hf_deriv t]
    ring
  have h_int_deriv : IntervalIntegrable (fun t => (deriv f t) ^ 2) volume 0 L := by
    simp_rw [h_deriv_sq]
    exact (by fun_prop : Continuous fun t => (Real.pi ^ 2 / L ^ 2) *
      (Real.cos (Real.pi * t / L)) ^ 2).intervalIntegrable 0 L
  have h_sin_sq_cont : Continuous (fun t => (f t) ^ 2) := by
    dsimp [f]
    fun_prop
  have h_int_Kf : IntervalIntegrable (fun t => K t * (f t) ^ 2) volume 0 L :=
    hK_int.mul_continuousOn h_sin_sq_cont.continuousOn
  have h_int_kf : IntervalIntegrable (fun t => κ * (f t) ^ 2) volume 0 L :=
    (h_sin_sq_cont.const_mul κ).intervalIntegrable 0 L
  have h_le_int : ∫ t in (0 : ℝ)..L, κ * (f t) ^ 2 ≤ ∫ t in (0 : ℝ)..L, K t * (f t) ^ 2 := by
    refine integral_mono_on hL.le h_int_kf h_int_Kf ?_
    intro t ht
    exact mul_le_mul_of_nonneg_right (hK_ge t ht) (sq_nonneg (f t))
  unfold indexForm
  change ∫ t in (0 : ℝ)..L, ((deriv f t) ^ 2 - K t * (f t) ^ 2) ≤ _
  rw [integral_sub h_int_deriv h_int_Kf]
  have h1 : ∫ t in (0 : ℝ)..L, (deriv f t) ^ 2 = (Real.pi ^ 2 / L ^ 2) * (L / 2) := by
    simp_rw [h_deriv_sq, intervalIntegral.integral_const_mul, integral_cos_sq_pi_div L hL]
  have h2 : ∫ t in (0 : ℝ)..L, κ * (f t) ^ 2 = κ * (L / 2) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact integral_sin_sq_pi_div L hL
  linarith

/-- **Bonnet's instability lemma**: if `K t ≥ κ > 0` on `[0, L]` and `L > π / √κ`,
then the sine test variation `f(t) = sin(π t / L)` has strictly negative index form
`I(f) < 0`. -/
theorem indexForm_sin_neg {L κ : ℝ} (hκ : 0 < κ) (hL_gt : Real.pi / Real.sqrt κ < L)
    {K : ℝ → ℝ} (hK_int : IntervalIntegrable K volume 0 L)
    (hK_ge : ∀ t ∈ Set.Icc (0 : ℝ) L, κ ≤ K t) :
    indexForm K L (fun t => Real.sin (Real.pi * t / L)) < 0 := by
  have h_sqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hL : 0 < L := lt_trans (div_pos Real.pi_pos h_sqrt_pos) hL_gt
  have h_le := indexForm_sin_le hL hK_int hK_ge
  have h_pi_lt : Real.pi < L * Real.sqrt κ := (div_lt_iff₀ h_sqrt_pos).mp hL_gt
  have h_div_lt : Real.pi / L < Real.sqrt κ := (div_lt_iff₀ hL).mpr (by linarith)
  have h_sq_lt : (Real.pi / L) ^ 2 < (Real.sqrt κ) ^ 2 := by
    nlinarith [div_pos Real.pi_pos hL]
  rw [Real.sq_sqrt hκ.le] at h_sq_lt
  have h_coeff : Real.pi ^ 2 / L ^ 2 - κ < 0 := by
    have : (Real.pi / L) ^ 2 = Real.pi ^ 2 / L ^ 2 := div_pow Real.pi L 2
    linarith
  have h_prod : (Real.pi ^ 2 / L ^ 2 - κ) * (L / 2) < 0 :=
    mul_neg_of_neg_of_pos h_coeff (by linarith)
  exact lt_of_le_of_lt h_le h_prod

/-- **Bonnet's diameter theorem**: in a metric space where every pair of distinct
points `p ≠ q` can be joined by a minimizing unit-speed geodesic of length
`L = dist p q` with curvature `K ≥ κ > 0` and nonnegative index form `I(f) ≥ 0`
for all smooth variations `f` vanishing at `0` and `L`, the distance between any
two points satisfies `dist p q ≤ π / √κ`. -/
theorem bonnet_diameter_bound {X : Type*} [PseudoMetricSpace X] {κ : ℝ} (hκ : 0 < κ)
    (h_min : ∀ p q : X, p ≠ q →
      ∃ K : ℝ → ℝ, IntervalIntegrable K volume 0 (dist p q) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (dist p q), κ ≤ K t) ∧
        (∀ f : ℝ → ℝ, ContDiff ℝ ⊤ f → f 0 = 0 → f (dist p q) = 0 →
          0 ≤ indexForm K (dist p q) f)) :
    ∀ p q : X, dist p q ≤ Real.pi / Real.sqrt κ := by
  intro p q
  by_cases hpq : p = q
  · subst hpq
    rw [dist_self]
    exact div_nonneg Real.pi_pos.le (Real.sqrt_nonneg κ)
  · obtain ⟨K, hK_int, hK_ge, h_nonneg⟩ := h_min p q hpq
    by_contra h_gt
    push Not at h_gt
    have hL_pos : 0 < dist p q :=
      lt_trans (div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ)) h_gt
    let f : ℝ → ℝ := fun t => Real.sin (Real.pi * t / dist p q)
    have hf_smooth : ContDiff ℝ ⊤ f :=
      ContDiff.sin (((contDiff_const.mul contDiff_id).div_const (dist p q)))
    have hf0 : f 0 = 0 := by simp [f]
    have hfL : f (dist p q) = 0 := by
      have : Real.pi * dist p q / dist p q = Real.pi := by field_simp [hL_pos.ne']
      simp [f, this]
    have h_pos := h_nonneg f hf_smooth hf0 hfL
    have h_neg := indexForm_sin_neg hκ h_gt hK_int hK_ge
    linarith

/-- **Bonnet-Myers Ricci index form bound**: for `n - 1` orthonormal parallel
variation directions along a unit-speed geodesic of length `L > 0`, if the
Ricci curvature satisfies `∑ i, K i t ≥ (n - 1) * κ` on `[0, L]`, then for
`f(t) = sin(π t / L)`,
`∑ i, indexForm (K i) L f ≤ (n - 1) * (π^2 / L^2 - κ) * (L / 2)`. -/
theorem bonnet_myers_sum_indexForm_le {n : ℕ} {L κ : ℝ} (hL : 0 < L)
    {K : Fin (n - 1) → ℝ → ℝ}
    (hK_int : ∀ i, IntervalIntegrable (K i) volume 0 L)
    (hRic : ∀ t ∈ Set.Icc (0 : ℝ) L, ((n - 1 : ℕ) : ℝ) * κ ≤ ∑ i : Fin (n - 1), K i t) :
    ∑ i : Fin (n - 1), indexForm (K i) L (fun t => Real.sin (Real.pi * t / L)) ≤
      ((n - 1 : ℕ) : ℝ) * (Real.pi ^ 2 / L ^ 2 - κ) * (L / 2) := by
  let f : ℝ → ℝ := fun t => Real.sin (Real.pi * t / L)
  let Ksum : ℝ → ℝ := ∑ i : Fin (n - 1), K i
  have hKsum_int : IntervalIntegrable Ksum volume 0 L :=
    IntervalIntegrable.sum Finset.univ (fun i _ => hK_int i)
  have hf_deriv : ∀ t, deriv f t = (Real.pi / L) * Real.cos (Real.pi * t / L) := by
    intro t
    have h_lin : HasDerivAt (fun x : ℝ => Real.pi * x / L) (Real.pi / L) t := by
      simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const L
    exact (h_lin.sin).deriv.trans (by ring)
  have h_deriv_sq : ∀ t, (deriv f t) ^ 2 = (Real.pi ^ 2 / L ^ 2) * (Real.cos (Real.pi * t / L)) ^ 2 := by
    intro t
    rw [hf_deriv t]
    ring
  have h_int_deriv : IntervalIntegrable (fun t => (deriv f t) ^ 2) volume 0 L := by
    simp_rw [h_deriv_sq]
    exact (by fun_prop : Continuous fun t => (Real.pi ^ 2 / L ^ 2) *
      (Real.cos (Real.pi * t / L)) ^ 2).intervalIntegrable 0 L
  have h_sin_sq_cont : Continuous (fun t => (f t) ^ 2) := by
    dsimp [f]
    fun_prop
  have h_int_Kf : ∀ i, IntervalIntegrable (fun t => K i t * (f t) ^ 2) volume 0 L :=
    fun i => (hK_int i).mul_continuousOn h_sin_sq_cont.continuousOn
  have h_int_Ksumf : IntervalIntegrable (fun t => Ksum t * (f t) ^ 2) volume 0 L :=
    hKsum_int.mul_continuousOn h_sin_sq_cont.continuousOn
  have h_int_ricf : IntervalIntegrable (fun t => ((n - 1 : ℕ) : ℝ) * κ * (f t) ^ 2) volume 0 L :=
    (h_sin_sq_cont.const_mul _).intervalIntegrable 0 L
  have h_sum_eq : ∑ i : Fin (n - 1), indexForm (K i) L f =
      ((n - 1 : ℕ) : ℝ) * (∫ t in (0 : ℝ)..L, (deriv f t) ^ 2) -
        ∫ t in (0 : ℝ)..L, Ksum t * (f t) ^ 2 := by
    have h_each : ∀ i : Fin (n - 1), indexForm (K i) L f =
        (∫ t in (0 : ℝ)..L, (deriv f t) ^ 2) - ∫ t in (0 : ℝ)..L, K i t * (f t) ^ 2 := by
      intro i
      unfold indexForm
      exact intervalIntegral.integral_sub h_int_deriv (h_int_Kf i)
    simp_rw [h_each, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1
    have h_sum_fn : (fun t => Ksum t * (f t) ^ 2) = fun t => ∑ i : Fin (n - 1), K i t * (f t) ^ 2 := by
      ext t
      simp [Ksum, Finset.sum_mul]
    have h_int_sum : ∀ s : Finset (Fin (n - 1)),
        ∫ t in (0 : ℝ)..L, ∑ i ∈ s, K i t * (f t) ^ 2 =
          ∑ i ∈ s, ∫ t in (0 : ℝ)..L, K i t * (f t) ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have h_add := intervalIntegral.integral_add (h_int_Kf a)
          (IntervalIntegrable.sum s (fun i _ => h_int_Kf i))
        simpa [Finset.sum_apply, ih] using h_add
    rw [h_sum_fn, h_int_sum Finset.univ]
  have h_le_int : ∫ t in (0 : ℝ)..L, ((n - 1 : ℕ) : ℝ) * κ * (f t) ^ 2 ≤
      ∫ t in (0 : ℝ)..L, Ksum t * (f t) ^ 2 := by
    refine integral_mono_on hL.le h_int_ricf h_int_Ksumf ?_
    intro t ht
    simpa [Ksum] using mul_le_mul_of_nonneg_right (hRic t ht) (sq_nonneg (f t))
  have h1 : ∫ t in (0 : ℝ)..L, (deriv f t) ^ 2 = (Real.pi ^ 2 / L ^ 2) * (L / 2) := by
    simp_rw [h_deriv_sq, intervalIntegral.integral_const_mul, integral_cos_sq_pi_div L hL]
  have h2 : ∫ t in (0 : ℝ)..L, ((n - 1 : ℕ) : ℝ) * κ * (f t) ^ 2 =
      ((n - 1 : ℕ) : ℝ) * κ * (L / 2) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact integral_sin_sq_pi_div L hL
  rw [h_sum_eq, h1]
  linarith

/-- **Bonnet-Myers diameter theorem**: in dimension `n ≥ 2`, if every pair of
distinct points `p ≠ q` is joined by a minimizing unit-speed geodesic of length
`dist p q` with `n - 1` orthogonal parallel variation directions whose Ricci
curvature satisfies `∑ i, K i t ≥ (n - 1) * κ` (`κ > 0`) and nonnegative total
second variation `0 ≤ ∑ i, indexForm (K i) (dist p q) f`, then
`dist p q ≤ π / √κ`. -/
theorem bonnet_myers_diameter {X : Type*} [PseudoMetricSpace X] {n : ℕ} (hn : 1 < n)
    {κ : ℝ} (hκ : 0 < κ)
    (h_min : ∀ p q : X, p ≠ q →
      ∃ K : Fin (n - 1) → ℝ → ℝ, (∀ i, IntervalIntegrable (K i) volume 0 (dist p q)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (dist p q), ((n - 1 : ℕ) : ℝ) * κ ≤ ∑ i : Fin (n - 1), K i t) ∧
        (∀ f : ℝ → ℝ, ContDiff ℝ ⊤ f → f 0 = 0 → f (dist p q) = 0 →
          0 ≤ ∑ i : Fin (n - 1), indexForm (K i) (dist p q) f)) :
    ∀ p q : X, dist p q ≤ Real.pi / Real.sqrt κ := by
  intro p q
  by_cases hpq : p = q
  · subst hpq
    rw [dist_self]
    exact div_nonneg Real.pi_pos.le (Real.sqrt_nonneg κ)
  · obtain ⟨K, hK_int, hRic, h_nonneg⟩ := h_min p q hpq
    by_contra h_gt
    push Not at h_gt
    have h_sqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    have hL_pos : 0 < dist p q := lt_trans (div_pos Real.pi_pos h_sqrt_pos) h_gt
    let f : ℝ → ℝ := fun t => Real.sin (Real.pi * t / dist p q)
    have hf_smooth : ContDiff ℝ ⊤ f :=
      ContDiff.sin (((contDiff_const.mul contDiff_id).div_const (dist p q)))
    have hf0 : f 0 = 0 := by simp [f]
    have hfL : f (dist p q) = 0 := by
      have : Real.pi * dist p q / dist p q = Real.pi := by field_simp [hL_pos.ne']
      simp [f, this]
    have h_pos := h_nonneg f hf_smooth hf0 hfL
    have h_sum_le := bonnet_myers_sum_indexForm_le hL_pos hK_int hRic
    have h_div_lt : Real.pi / dist p q < Real.sqrt κ :=
      (div_lt_iff₀ hL_pos).mpr (by linarith [(div_lt_iff₀ h_sqrt_pos).mp h_gt])
    have h_sq_lt : (Real.pi / dist p q) ^ 2 < (Real.sqrt κ) ^ 2 := by
      nlinarith [div_pos Real.pi_pos hL_pos]
    rw [Real.sq_sqrt hκ.le] at h_sq_lt
    have h_coeff : Real.pi ^ 2 / (dist p q) ^ 2 - κ < 0 := by
      have : (Real.pi / dist p q) ^ 2 = Real.pi ^ 2 / (dist p q) ^ 2 := div_pow Real.pi (dist p q) 2
      linarith
    have hn_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
    have h_neg : ((n - 1 : ℕ) : ℝ) * (Real.pi ^ 2 / (dist p q) ^ 2 - κ) * (dist p q / 2) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn_pos h_coeff) (by linarith)
    linarith

end BonnetTheorem

end
