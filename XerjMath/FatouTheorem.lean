/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Fatou's Theorem

This file formalizes Fatou's theorem on the radial and non-tangential (Stolz angle)
boundary limits of Poisson integrals of `2π`-periodic `L¹` functions on the unit disk.

## Main Definitions

* `FatouTheorem.poissonKernel`: the Poisson kernel
  `P(r, θ) = (1 - r^2) / (1 - 2 * r * cos θ + r^2)`.
* `FatouTheorem.poissonIntegral`: the Poisson integral
  `u(r, θ) = (2 * π)⁻¹ * ∫ φ in 0..2*π, P(r, θ - φ) * f φ`.
* `FatouTheorem.IsLebesguePoint`: `θ₀` is a Lebesgue point of `f` if
  `(2 * h)⁻¹ * ∫ t in (-h)..h, |f (θ₀ + t) - f θ₀| → 0` as `h → 0⁺`.

## Main Results

* `FatouTheorem.poissonKernel_nonneg`: `P(r, θ) ≥ 0` for `0 ≤ r < 1`.
* `FatouTheorem.poissonKernel_integral_eq_one`: `(2 * π)⁻¹ * ∫ φ in 0..2*π, P(r, φ) = 1`.
* `FatouTheorem.poissonKernel_concentrate`: `∫ φ in δ..(2*π - δ), P(r, φ) → 0` as `r → 1⁻`.
* `FatouTheorem.fatou_nontangential`: at every Lebesgue point `θ₀` of a `2π`-periodic
  `IntervalIntegrable` function `f`, `poissonIntegral f r θ → f θ₀` as `r → 1⁻`
  uniformly inside any Stolz angle `|θ - θ₀| ≤ M * (1 - r)`.
* `FatouTheorem.fatou_radial`: radial convergence `poissonIntegral f r θ₀ → f θ₀`
  as `r → 1⁻` at every Lebesgue point `θ₀`.
* `FatouTheorem.fatou_ae`: for any `2π`-periodic `IntervalIntegrable` function `f`,
  non-tangential (and radial) convergence holds for Lebesgue-almost every `θ₀`.
* `FatouTheorem.fatou_continuous`: if `f` is continuous and `2π`-periodic,
  non-tangential convergence holds at every `θ₀`.
-/

namespace FatouTheorem

open MeasureTheory Filter Real
open scoped Topology Interval

/-- The Poisson kernel on the unit disk:
`P(r, θ) = (1 - r^2) / (1 - 2 * r * cos θ + r^2)`. -/
noncomputable def poissonKernel (r θ : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)

/-- The Poisson integral of `f : ℝ → ℝ`:
`u(r, θ) = (2 * π)⁻¹ * ∫ φ in 0..2*π, P(r, θ - φ) * f φ`. -/
noncomputable def poissonIntegral (f : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel r (θ - φ) * f φ

/-- `θ₀` is a Lebesgue point of `f` if the symmetric averages of `|f (θ₀ + t) - f θ₀|`
tend to `0` as `h → 0⁺`. -/
def IsLebesguePoint (f : ℝ → ℝ) (θ₀ : ℝ) : Prop :=
  Tendsto (fun h : ℝ => (2 * h)⁻¹ * ∫ t in (-h)..h, |f (θ₀ + t) - f θ₀|) (𝓝[>] 0) (𝓝 0)

lemma poissonKernel_periodic (r : ℝ) : Function.Periodic (poissonKernel r) (2 * Real.pi) := by
  intro θ
  simp [poissonKernel, Real.cos_add_two_pi]

lemma poissonKernel_even (r θ : ℝ) : poissonKernel r (-θ) = poissonKernel r θ := by
  simp [poissonKernel, Real.cos_neg]

lemma poissonKernel_denom_ge_sq (r θ : ℝ) (hr₀ : 0 ≤ r) :
    (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos θ + r ^ 2 := by
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith

lemma poissonKernel_denom_pos {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (θ : ℝ) :
    0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
  have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr₁)
  linarith [poissonKernel_denom_ge_sq r θ hr₀]

lemma poissonKernel_nonneg {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (θ : ℝ) :
    0 ≤ poissonKernel r θ := by
  unfold poissonKernel
  have hnum : 0 ≤ 1 - r ^ 2 := by nlinarith
  exact div_nonneg hnum (poissonKernel_denom_pos hr₀ hr₁ θ).le

lemma poissonKernel_continuous {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Continuous (poissonKernel r) := by
  unfold poissonKernel
  refine continuous_const.div ?_ (fun θ => (poissonKernel_denom_pos hr₀ hr₁ θ).ne')
  fun_prop

lemma poissonKernel_le_two_div {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (θ : ℝ) :
    poissonKernel r θ ≤ 2 / (1 - r) := by
  unfold poissonKernel
  have h1 : 0 < 1 - r := sub_pos.mpr hr₁
  have h2 : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1
  have hnum : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
  have hden : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos θ + r ^ 2 :=
    poissonKernel_denom_ge_sq r θ hr₀
  calc (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)
      ≤ (2 * (1 - r)) / (1 - r) ^ 2 :=
        div_le_div₀ (by positivity) hnum h2 hden
    _ = 2 / (1 - r) := by field_simp

lemma poissonKernel_le_upper {r u : ℝ} (hr₀ : 1 / 2 ≤ r) (hr₁ : r < 1)
    (hu : |u| ≤ Real.pi) :
    poissonKernel r u ≤ Real.pi ^ 2 * (1 - r) / ((1 - r) ^ 2 + u ^ 2) := by
  unfold poissonKernel
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 < 1 - r := sub_pos.mpr hr₁
  have hcos : Real.cos u ≤ 1 - 2 / Real.pi ^ 2 * u ^ 2 :=
    Real.cos_le_one_sub_mul_cos_sq hu
  have h2r : 1 ≤ 2 * r := by linarith
  have hcos_sub : 2 / Real.pi ^ 2 * u ^ 2 ≤ 1 - Real.cos u := by linarith
  have hden1 : (1 - r) ^ 2 + 2 / Real.pi ^ 2 * u ^ 2 ≤ 1 - 2 * r * Real.cos u + r ^ 2 := by
    have : 2 / Real.pi ^ 2 * u ^ 2 ≤ 2 * r * (1 - Real.cos u) := by
      calc 2 / Real.pi ^ 2 * u ^ 2
          = 1 * (2 / Real.pi ^ 2 * u ^ 2) := (one_mul _).symm
        _ ≤ (2 * r) * (1 - Real.cos u) :=
            mul_le_mul h2r hcos_sub (by positivity) (by positivity)
    linarith
  have hpi2 : 2 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hpi)]
    have : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hden2 : 2 / Real.pi ^ 2 * ((1 - r) ^ 2 + u ^ 2) ≤ 1 - 2 * r * Real.cos u + r ^ 2 := by
    have : 2 / Real.pi ^ 2 * (1 - r) ^ 2 ≤ (1 - r) ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hpi2
    linarith
  have hpos_rhs : 0 < 2 / Real.pi ^ 2 * ((1 - r) ^ 2 + u ^ 2) := by positivity
  have hnum : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
  calc (1 - r ^ 2) / (1 - 2 * r * Real.cos u + r ^ 2)
      ≤ (2 * (1 - r)) / (2 / Real.pi ^ 2 * ((1 - r) ^ 2 + u ^ 2)) :=
        div_le_div₀ (by positivity) hnum hpos_rhs hden2
    _ = Real.pi ^ 2 * (1 - r) / ((1 - r) ^ 2 + u ^ 2) := by field_simp

/-- The integral of the Poisson kernel over `[0, 2π]` normalized by `(2π)⁻¹` is `1`. -/
theorem poissonKernel_integral_eq_one {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel r φ = 1 := by
  have hf : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (Metric.ball 0 1) :=
    diffContOnCl_const
  have hw : (r : ℂ) ∈ Metric.ball 0 1 := by
    simp [Metric.mem_ball, Complex.norm_real, abs_of_nonneg hr₀, hr₁]
  have hP := hf.circleAverage_poissonKernel_smul' hw
  simp only [sub_zero] at hP
  have h_eq : ∀ φ : ℝ,
      (‖circleMap (0 : ℂ) 1 φ‖ ^ 2 - ‖(r : ℂ)‖ ^ 2) / ‖circleMap (0 : ℂ) 1 φ - (r : ℂ)‖ ^ 2 =
        poissonKernel r φ := by
    intro φ
    have hnorm1 : ‖circleMap (0 : ℂ) 1 φ‖ = 1 := by
      simp [circleMap, Complex.norm_exp_ofReal_mul_I]
    have hnormr : ‖(r : ℂ)‖ = r := by
      simp [Complex.norm_real, abs_of_nonneg hr₀]
    have hnorm_sub : ‖circleMap (0 : ℂ) 1 φ - (r : ℂ)‖ ^ 2 =
        1 - 2 * r * Real.cos φ + r ^ 2 := by
      rw [circleMap_zero, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      nlinarith
    rw [hnorm1, hnormr, hnorm_sub, one_pow]
    rfl
  rw [Real.circleAverage_def] at hP
  simp only [Complex.real_smul, mul_one] at hP
  simp_rw [h_eq] at hP
  rw [intervalIntegral.integral_ofReal] at hP
  exact_mod_cast hP

/-- Concentration of the Poisson kernel away from `0` as `r → 1⁻`. -/
theorem poissonKernel_concentrate {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    Tendsto (fun r => ∫ φ in δ..(2 * Real.pi - δ), poissonKernel r φ) (𝓝[<] 1) (𝓝 0) := by
  have h_le : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      0 ≤ ∫ φ in δ..(2 * Real.pi - δ), poissonKernel r φ ∧
        ∫ φ in δ..(2 * Real.pi - δ), poissonKernel r φ ≤
          (2 * Real.pi) * (Real.pi ^ 2 * (1 - r) / δ ^ 2) := by
    have hmem : Set.Ico (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      Ico_mem_nhdsLT (by norm_num)
    filter_upwards [hmem] with r ⟨hr₀, hr₁⟩
    have hr_nonneg : 0 ≤ r := by linarith
    have hab : δ ≤ 2 * Real.pi - δ := by linarith
    constructor
    · refine intervalIntegral.integral_nonneg hab (fun φ _ => poissonKernel_nonneg hr_nonneg hr₁ φ)
    · have hcont : Continuous (poissonKernel r) := poissonKernel_continuous hr_nonneg hr₁
      have hbound : ∀ φ ∈ Set.Icc δ (2 * Real.pi - δ),
          poissonKernel r φ ≤ Real.pi ^ 2 * (1 - r) / δ ^ 2 := by
        intro φ ⟨hφ1, hφ2⟩
        by_cases hφπ : φ ≤ Real.pi
        · have h1 := poissonKernel_le_upper hr₀ hr₁ (u := φ) (by rw [abs_of_nonneg (by linarith)]; exact hφπ)
          have h2 : δ ^ 2 ≤ (1 - r) ^ 2 + φ ^ 2 := by nlinarith [sq_nonneg (1 - r)]
          exact h1.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ₀) h2)
        · push Not at hφπ
          have hper : poissonKernel r φ = poissonKernel r (2 * Real.pi - φ) := by
            rw [← poissonKernel_even r φ]
            have hp := poissonKernel_periodic r (-φ)
            rw [sub_eq_neg_add]
            exact hp.symm
          rw [hper]
          have h1 := poissonKernel_le_upper hr₀ hr₁ (u := 2 * Real.pi - φ)
            (by rw [abs_of_nonneg (by linarith)]; linarith)
          have h2 : δ ^ 2 ≤ (1 - r) ^ 2 + (2 * Real.pi - φ) ^ 2 := by
            have : δ ≤ 2 * Real.pi - φ := by linarith
            nlinarith [sq_nonneg (1 - r)]
          exact h1.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ₀) h2)
      have hint1 : IntervalIntegrable (poissonKernel r) volume δ (2 * Real.pi - δ) :=
        hcont.intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun _ => Real.pi ^ 2 * (1 - r) / δ ^ 2) volume δ (2 * Real.pi - δ) :=
        intervalIntegrable_const
      calc ∫ φ in δ..(2 * Real.pi - δ), poissonKernel r φ
          ≤ ∫ _ in δ..(2 * Real.pi - δ), (Real.pi ^ 2 * (1 - r) / δ ^ 2) := by
            refine intervalIntegral.integral_mono_on hab hint1 hint2 hbound
        _ = (2 * Real.pi - δ - δ) * (Real.pi ^ 2 * (1 - r) / δ ^ 2) := by
            simp [intervalIntegral.integral_const]; ring
        _ ≤ (2 * Real.pi) * (Real.pi ^ 2 * (1 - r) / δ ^ 2) := by
            refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (h_le.mono fun _ h => h.1) (h_le.mono fun _ h => h.2)
  have hlim : Tendsto (fun r : ℝ => (2 * Real.pi) * (Real.pi ^ 2 * (1 - r) / δ ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝 (1 - 1)) :=
      (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
    rw [sub_self] at h1
    have h2 : Tendsto (fun r : ℝ => (2 * Real.pi) * (Real.pi ^ 2 * (1 - r) / δ ^ 2)) (𝓝[<] 1)
        (𝓝 ((2 * Real.pi) * (Real.pi ^ 2 * 0 / δ ^ 2))) :=
      (tendsto_const_nhds.mul ((tendsto_const_nhds.mul h1).div_const _))
    simpa using h2
  exact hlim

private lemma poissonKernel_le_away {r u δ : ℝ} (hr₀ : 1 / 2 ≤ r) (hr₁ : r < 1)
    (hδ₀ : 0 < δ) (hu₁ : δ ≤ |u|) (hu₂ : |u| ≤ 2 * Real.pi - δ) :
    poissonKernel r u ≤ Real.pi ^ 2 * (1 - r) / δ ^ 2 := by
  have hev : poissonKernel r u = poissonKernel r |u| := by
    rcases abs_choice u with h | h <;> simp [h, poissonKernel_even]
  rw [hev]
  by_cases hpi : |u| ≤ Real.pi
  · have h1 := poissonKernel_le_upper hr₀ hr₁ (u := |u|) (by rw [abs_abs]; exact hpi)
    have h2 : δ ^ 2 ≤ (1 - r) ^ 2 + |u| ^ 2 := by nlinarith [sq_nonneg (1 - r)]
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ₀) h2)
  · push Not at hpi
    have hper : poissonKernel r |u| = poissonKernel r (2 * Real.pi - |u|) := by
      rw [← poissonKernel_even r |u|]
      have hp := poissonKernel_periodic r (-|u|)
      rw [sub_eq_neg_add]
      exact hp.symm
    rw [hper]
    have h1 := poissonKernel_le_upper hr₀ hr₁ (u := 2 * Real.pi - |u|)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
    have h2 : δ ^ 2 ≤ (1 - r) ^ 2 + (2 * Real.pi - |u|) ^ 2 := by
      have : δ ≤ 2 * Real.pi - |u| := by linarith
      nlinarith [sq_nonneg (1 - r)]
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ₀) h2)

private lemma dyadic_shell_exists {R₀ x : ℝ} (hR₀ : 0 < R₀) :
    ∀ N : ℕ, R₀ < x → x ≤ R₀ * 2 ^ N →
      ∃ k < N, R₀ * 2 ^ k ≤ x ∧ x ≤ R₀ * 2 ^ (k + 1)
  | 0, h1, h2 => by rw [pow_zero, mul_one] at h2; linarith
  | N + 1, h1, h2 => by
      by_cases hx : x ≤ R₀ * 2 ^ N
      · obtain ⟨k, hkN, hkx⟩ := dyadic_shell_exists hR₀ N h1 hx
        exact ⟨k, Nat.lt_succ_of_lt hkN, hkx⟩
      · push Not at hx
        exact ⟨N, Nat.lt_succ_self N, hx.le, h2⟩

private lemma sum_half_pow_le_two (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have hgeom := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) N
  rw [hgeom]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  have hval : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
  linarith

private lemma integrableOn_range_iUnion {F : ℝ → ℝ} {S : ℕ → Set ℝ} :
    ∀ N : ℕ, (∀ k < N, IntegrableOn F (S k) volume) →
      IntegrableOn F (⋃ k ∈ Finset.range N, S k) volume
  | 0, _ => by simp
  | N + 1, h => by
      have h1 : (⋃ k ∈ Finset.range (N + 1), S k) =
          (⋃ k ∈ Finset.range N, S k) ∪ S N := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
        constructor
        · rintro ⟨k, hk, hxk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkN | rfl
          · exact Or.inl ⟨k, hkN, hxk⟩
          · exact Or.inr hxk
        · rintro (⟨k, hk, hxk⟩ | hxN)
          · exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
          · exact ⟨N, Nat.lt_succ_self N, hxN⟩
      rw [h1]
      exact (integrableOn_range_iUnion N fun k hk => h k (Nat.lt_succ_of_lt hk)).union
        (h N (Nat.lt_succ_self N))

private lemma setIntegral_biUnion_range_le {F : ℝ → ℝ} {S : ℕ → Set ℝ}
    (hF_nonneg : ∀ t, 0 ≤ F t) (hS_meas : ∀ k, MeasurableSet (S k)) :
    ∀ N : ℕ, (∀ k < N, IntegrableOn F (S k) volume) →
      ∫ t in (⋃ k ∈ Finset.range N, S k), F t ≤ ∑ k ∈ Finset.range N, ∫ t in S k, F t
  | 0, _ => by simp
  | N + 1, h => by
      have hU_eq : (⋃ k ∈ Finset.range (N + 1), S k) =
          (⋃ k ∈ Finset.range N, S k) ∪ S N := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
        constructor
        · rintro ⟨k, hk, hxk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkN | rfl
          · exact Or.inl ⟨k, hkN, hxk⟩
          · exact Or.inr hxk
        · rintro (⟨k, hk, hxk⟩ | hxN)
          · exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
          · exact ⟨N, Nat.lt_succ_self N, hxN⟩
      have hU_int : IntegrableOn F (⋃ k ∈ Finset.range N, S k) volume :=
        integrableOn_range_iUnion N fun k hk => h k (Nat.lt_succ_of_lt hk)
      have hN_int : IntegrableOn F (S N) volume := h N (Nat.lt_succ_self N)
      have hU_meas : MeasurableSet (⋃ k ∈ Finset.range N, S k) :=
        Finset.measurableSet_biUnion _ fun k _ => hS_meas k
      have h_step : ∫ t in ((⋃ k ∈ Finset.range N, S k) ∪ S N), F t ≤
          (∫ t in (⋃ k ∈ Finset.range N, S k), F t) + ∫ t in S N, F t := by
        rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right
          ((hS_meas N).diff hU_meas) hU_int (hN_int.mono_set Set.sdiff_subset)]
        have hmono : ∫ x in S N \ (⋃ k ∈ Finset.range N, S k), F x ≤ ∫ x in S N, F x :=
          setIntegral_mono_set hN_int (ae_of_all _ hF_nonneg) (Eventually.of_forall Set.sdiff_subset)
        linarith
      have hih := setIntegral_biUnion_range_le hF_nonneg hS_meas N fun k hk =>
        h k (Nat.lt_succ_of_lt hk)
      rw [hU_eq, Finset.sum_range_succ]
      linarith

/-- Dyadic annular bound for the Poisson kernel against a function with bounded symmetric averages. -/
private lemma poissonIntegral_dyadic_bound {g : ℝ → ℝ} {δ η M r α : ℝ}
    (hδ₀ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) (hη : 0 ≤ η)
    (hr₀ : 1 / 2 ≤ r) (hr₁ : r < 1) (hα : |α| ≤ M * (1 - r)) (hαπ : M * (1 - r) ≤ Real.pi / 2)
    (hg_nonneg : ∀ t, 0 ≤ g t) (hg_int : IntervalIntegrable g volume (-δ) δ)
    (hg_avg : ∀ s, 0 < s → s ≤ δ → ∫ t in (-s)..s, g t ≤ η * (2 * s)) :
    ∫ t in (-δ)..δ, poissonKernel r (α - t) * g t ≤
      (4 + 32 * Real.pi ^ 2) * max 1 (2 * M) * η := by
  set h : ℝ := 1 - r
  have hh : 0 < h := sub_pos.mpr hr₁
  set R₀ : ℝ := max h (2 * M * h)
  have hR₀_ge_h : h ≤ R₀ := le_max_left _ _
  have hR₀_ge_2Mh : 2 * M * h ≤ R₀ := le_max_right _ _
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le hh hR₀_ge_h
  have hR₀_eq : R₀ = max 1 (2 * M) * h := by
    by_cases hM1 : 1 ≤ 2 * M
    · have h1 : h ≤ 2 * M * h := by nlinarith
      simp [R₀, max_eq_right h1, max_eq_right hM1]
    · push Not at hM1
      have h1 : 2 * M * h ≤ h := by nlinarith
      simp [R₀, max_eq_left h1, max_eq_left hM1.le]
  have hr_nonneg : 0 ≤ r := by linarith
  let F : ℝ → ℝ := fun t => poissonKernel r (α - t) * g t
  have hF_nonneg : ∀ t, 0 ≤ F t := fun t =>
    mul_nonneg (poissonKernel_nonneg hr_nonneg hr₁ _) (hg_nonneg t)
  have hF_int : IntervalIntegrable F volume (-δ) δ := by
    have hcont : ContinuousOn (fun t => poissonKernel r (α - t)) (Set.uIcc (-δ) δ) :=
      ((poissonKernel_continuous hr_nonneg hr₁).comp (continuous_const.sub continuous_id)).continuousOn
    exact hg_int.continuousOn_mul hcont
  by_cases hδR : δ ≤ R₀
  · have hbound : ∀ t ∈ Set.Icc (-δ) δ, F t ≤ (2 / h) * g t := fun t _ =>
      mul_le_mul_of_nonneg_right (poissonKernel_le_two_div hr_nonneg hr₁ _) (hg_nonneg t)
    have hF_le : ∫ t in (-δ)..δ, F t ≤ (2 / h) * ∫ t in (-δ)..δ, g t := by
      calc ∫ t in (-δ)..δ, F t
          ≤ ∫ t in (-δ)..δ, (2 / h) * g t :=
            intervalIntegral.integral_mono_on (by linarith) hF_int (hg_int.const_mul _) hbound
        _ = (2 / h) * ∫ t in (-δ)..δ, g t := intervalIntegral.integral_const_mul _ _
    have hg_le : ∫ t in (-δ)..δ, g t ≤ η * (2 * R₀) :=
      (hg_avg δ hδ₀ le_rfl).trans (by nlinarith)
    calc ∫ t in (-δ)..δ, F t
        ≤ (2 / h) * (η * (2 * R₀)) :=
          hF_le.trans (mul_le_mul_of_nonneg_left hg_le (by positivity))
      _ = 4 * max 1 (2 * M) * η := by
          rw [hR₀_eq]
          field_simp [hh.ne']
          ring
      _ ≤ (4 + 32 * Real.pi ^ 2) * max 1 (2 * M) * η := by
          have : 0 ≤ max 1 (2 * M) * η := by positivity
          nlinarith [sq_nonneg Real.pi]
  · push Not at hδR
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (δ / R₀) one_lt_two
    have hδN : δ ≤ R₀ * 2 ^ N := by
      have := (div_lt_iff₀ hR₀_pos).mp hN
      linarith
    let S₀ : Set ℝ := Set.Icc (-R₀) R₀
    let S : ℕ → Set ℝ := fun k =>
      Set.Icc (-δ) δ ∩ (Set.Icc (R₀ * 2 ^ k) (R₀ * 2 ^ (k + 1)) ∪
        Set.Icc (-(R₀ * 2 ^ (k + 1))) (-(R₀ * 2 ^ k)))
    have hcover : Set.Icc (-δ) δ ⊆ S₀ ∪ ⋃ k ∈ Finset.range N, S k := by
      intro t ht
      by_cases htR : |t| ≤ R₀
      · left
        exact abs_le.mp htR
      · right
        push Not at htR
        have htd : |t| ≤ δ := abs_le.mpr ht
        obtain ⟨k, hkN, hk1, hk2⟩ := dyadic_shell_exists hR₀_pos N htR (htd.trans hδN)
        refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkN, ht, ?_⟩
        rcases le_or_gt 0 t with ht0 | ht0
        · left
          rw [abs_of_nonneg ht0] at hk1 hk2
          exact ⟨hk1, hk2⟩
        · right
          rw [abs_of_neg ht0] at hk1 hk2
          exact ⟨by linarith, by linarith⟩
    have hF_Icc_int : IntegrableOn F (Set.Icc (-δ) δ) volume := by
      have := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -δ ≤ δ)).mp hF_int
      exact this.congr_set_ae Ioc_ae_eq_Icc.symm
    have hg_Icc_int : IntegrableOn g (Set.Icc (-δ) δ) volume := by
      have := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -δ ≤ δ)).mp hg_int
      exact this.congr_set_ae Ioc_ae_eq_Icc.symm
    have hS₀_sub : S₀ ⊆ Set.Icc (-δ) δ := Set.Icc_subset_Icc (by linarith) (by linarith)
    have hS_sub : ∀ k, S k ⊆ Set.Icc (-δ) δ := fun _ => Set.inter_subset_left
    have hS₀_int : IntegrableOn F S₀ volume := hF_Icc_int.mono_set hS₀_sub
    have hS_int : ∀ k, IntegrableOn F (S k) volume := fun k => hF_Icc_int.mono_set (hS_sub k)
    have hU_int : IntegrableOn F (⋃ k ∈ Finset.range N, S k) volume :=
      integrableOn_range_iUnion N fun k _ => hS_int k
    have h_int_cover : ∫ t in Set.Icc (-δ) δ, F t ≤
        (∫ t in S₀, F t) + ∑ k ∈ Finset.range N, ∫ t in S k, F t := by
      have h1 : ∫ t in Set.Icc (-δ) δ, F t ≤
          ∫ t in (S₀ ∪ ⋃ k ∈ Finset.range N, S k), F t :=
        setIntegral_mono_set (hS₀_int.union hU_int)
          (ae_of_all _ fun t => hF_nonneg t) (Eventually.of_forall fun _ h => hcover h)
      have h2 : ∫ t in (S₀ ∪ ⋃ k ∈ Finset.range N, S k), F t ≤
          (∫ t in S₀, F t) + ∫ t in (⋃ k ∈ Finset.range N, S k), F t := by
        have hdisj : S₀ ∪ ⋃ k ∈ Finset.range N, S k =
            S₀ ∪ ((⋃ k ∈ Finset.range N, S k) \ S₀) := Set.union_sdiff_self.symm
        have hU_meas : MeasurableSet (⋃ k ∈ Finset.range N, S k) :=
          Finset.measurableSet_biUnion _ fun _ _ =>
            measurableSet_Icc.inter (measurableSet_Icc.union measurableSet_Icc)
        have hS₀_meas : MeasurableSet S₀ := measurableSet_Icc
        rw [hdisj, setIntegral_union disjoint_sdiff_self_right (hU_meas.diff hS₀_meas)
          hS₀_int (hU_int.mono_set Set.sdiff_subset)]
        have hmono : ∫ x in (⋃ k ∈ Finset.range N, S k) \ S₀, F x ≤
            ∫ x in (⋃ k ∈ Finset.range N, S k), F x :=
          setIntegral_mono_set hU_int (ae_of_all _ hF_nonneg) (Eventually.of_forall Set.sdiff_subset)
        linarith
      have h3 : ∫ t in (⋃ k ∈ Finset.range N, S k), F t ≤
          ∑ k ∈ Finset.range N, ∫ t in S k, F t :=
        setIntegral_biUnion_range_le hF_nonneg
          (fun _ => measurableSet_Icc.inter (measurableSet_Icc.union measurableSet_Icc))
          N fun k _ => hS_int k
      linarith
    have hS₀_bound : ∫ t in S₀, F t ≤ 4 * max 1 (2 * M) * η := by
      have hg_S₀ : IntegrableOn g S₀ volume := hg_Icc_int.mono_set hS₀_sub
      have hle : ∫ t in S₀, F t ≤ ∫ t in S₀, (2 / h) * g t := by
        refine setIntegral_mono_on hS₀_int (hg_S₀.const_mul _) measurableSet_Icc fun t _ => ?_
        exact mul_le_mul_of_nonneg_right (poissonKernel_le_two_div hr_nonneg hr₁ _) (hg_nonneg t)
      have heq_g : ∫ t in S₀, g t = ∫ t in (-R₀)..R₀, g t := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
      rw [integral_const_mul, heq_g] at hle
      have hg_le : ∫ t in (-R₀)..R₀, g t ≤ η * (2 * R₀) := hg_avg R₀ hR₀_pos hδR.le
      calc ∫ t in S₀, F t
          ≤ (2 / h) * (η * (2 * R₀)) :=
            hle.trans (mul_le_mul_of_nonneg_left hg_le (by positivity))
        _ = 4 * max 1 (2 * M) * η := by
            rw [hR₀_eq]
            field_simp [hh.ne']
            ring
    have hS_bound : ∀ k ∈ Finset.range N,
        ∫ t in S k, F t ≤ 16 * Real.pi ^ 2 * max 1 (2 * M) * η * (1 / 2 : ℝ) ^ k := by
      intro k _
      set s_k : ℝ := min δ (R₀ * 2 ^ (k + 1))
      have hs_k_pos : 0 < s_k := lt_min hδ₀ (by positivity)
      have hs_k_le : s_k ≤ δ := min_le_left _ _
      have hSk_sub : S k ⊆ Set.Icc (-s_k) s_k := by
        intro t ⟨⟨ht1, ht2⟩, ht3⟩
        have htabs : |t| ≤ R₀ * 2 ^ (k + 1) := by
          have hRk : 0 ≤ R₀ * 2 ^ k := by positivity
          have hRk1 : 0 ≤ R₀ * 2 ^ (k + 1) := by positivity
          rcases ht3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact abs_le.mpr ⟨by linarith, h2⟩
          · exact abs_le.mpr ⟨h1, by linarith⟩
        have ht_le : |t| ≤ s_k := le_min (abs_le.mpr ⟨ht1, ht2⟩) htabs
        exact abs_le.mp ht_le
      have hSk_meas : MeasurableSet (S k) :=
        measurableSet_Icc.inter (measurableSet_Icc.union measurableSet_Icc)
      have hSk_kernel : ∀ t ∈ S k,
          poissonKernel r (α - t) ≤ 4 * Real.pi ^ 2 / (h * 4 ^ k) := by
        intro t ⟨⟨ht1, ht2⟩, ht3⟩
        have htabs_ge : R₀ * 2 ^ k ≤ |t| := by
          rcases ht3 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1.trans (le_abs_self t)
          · exact (by linarith : R₀ * 2 ^ k ≤ -t).trans (neg_le_abs t)
        have htabs_le : |t| ≤ Real.pi / 2 := (abs_le.mpr ⟨ht1, ht2⟩).trans hδπ
        have hα_half : |α| ≤ |t| / 2 := by
          have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          calc |α| ≤ M * h := hα
            _ ≤ R₀ / 2 := by linarith
            _ ≤ (R₀ * 2 ^ k) / 2 := by nlinarith
            _ ≤ |t| / 2 := by linarith
        have h_lower : (h / 2) * 2 ^ k ≤ |α - t| := by
          have hrev : |t| - |α| ≤ |α - t| := by
            have := abs_sub_abs_le_abs_sub t α
            rwa [abs_sub_comm] at this
          have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
          calc (h / 2) * 2 ^ k ≤ (R₀ / 2) * 2 ^ k := by nlinarith
            _ ≤ |t| / 2 := by linarith
            _ ≤ |t| - |α| := by linarith
            _ ≤ |α - t| := hrev
        have h_upper : |α - t| ≤ Real.pi := by
          calc |α - t| ≤ |α| + |t| := abs_sub _ _
            _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add (hα.trans hαπ) htabs_le
            _ = Real.pi := add_halves _
        have hpk := poissonKernel_le_upper hr₀ hr₁ h_upper
        have hsq : (h ^ 2 / 4) * 4 ^ k ≤ (1 - r) ^ 2 + (α - t) ^ 2 := by
          have h4k : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have hsq1 : ((h / 2) * 2 ^ k) ^ 2 ≤ (α - t) ^ 2 := by
            refine sq_le_sq.mpr ?_
            rw [abs_of_nonneg (by positivity)]
            exact h_lower
          have hsq2 : ((h / 2) * 2 ^ k) ^ 2 = (h ^ 2 / 4) * 4 ^ k := by rw [h4k]; ring
          nlinarith [sq_nonneg (1 - r)]
        have hpos_den : 0 < (h ^ 2 / 4) * 4 ^ k := by positivity
        calc poissonKernel r (α - t)
            ≤ Real.pi ^ 2 * h / ((1 - r) ^ 2 + (α - t) ^ 2) := hpk
          _ ≤ Real.pi ^ 2 * h / ((h ^ 2 / 4) * 4 ^ k) :=
              div_le_div_of_nonneg_left (by positivity) hpos_den hsq
          _ = 4 * Real.pi ^ 2 / (h * 4 ^ k) := by field_simp [hh.ne']
      have hg_Sk_int : IntegrableOn g (S k) volume := hg_Icc_int.mono_set (hS_sub k)
      have hg_sk_int : IntegrableOn g (Set.Icc (-s_k) s_k) volume :=
        hg_Icc_int.mono_set (Set.Icc_subset_Icc (by linarith) (by linarith))
      have hle_F : ∫ t in S k, F t ≤ (4 * Real.pi ^ 2 / (h * 4 ^ k)) * ∫ t in S k, g t := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hS_int k) (hg_Sk_int.const_mul _) hSk_meas fun t ht => ?_
        exact mul_le_mul_of_nonneg_right (hSk_kernel t ht) (hg_nonneg t)
      have hle_g : ∫ t in S k, g t ≤ ∫ t in Set.Icc (-s_k) s_k, g t :=
        setIntegral_mono_set hg_sk_int (ae_of_all _ hg_nonneg)
          (Eventually.of_forall fun _ h => hSk_sub h)
      have heq_g : ∫ t in Set.Icc (-s_k) s_k, g t = ∫ t in (-s_k)..s_k, g t := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
      have h_avg : ∫ t in (-s_k)..s_k, g t ≤ 4 * η * R₀ * 2 ^ k := by
        calc ∫ t in (-s_k)..s_k, g t
            ≤ η * (2 * s_k) := hg_avg s_k hs_k_pos hs_k_le
          _ ≤ η * (2 * (R₀ * 2 ^ (k + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hη
          _ = 4 * η * R₀ * 2 ^ k := by rw [pow_succ]; ring
      calc ∫ t in S k, F t
          ≤ (4 * Real.pi ^ 2 / (h * 4 ^ k)) * (4 * η * R₀ * 2 ^ k) :=
            hle_F.trans (mul_le_mul_of_nonneg_left (hle_g.trans (heq_g ▸ h_avg)) (by positivity))
        _ = 16 * Real.pi ^ 2 * max 1 (2 * M) * η * (1 / 2 : ℝ) ^ k := by
            have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
              rw [← mul_pow]; norm_num
            have h12k : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
            rw [hR₀_eq, h4k, h12k]
            field_simp [hh.ne']
            ring
    have h_sum_le : ∑ k ∈ Finset.range N, ∫ t in S k, F t ≤
        32 * Real.pi ^ 2 * max 1 (2 * M) * η := by
      calc ∑ k ∈ Finset.range N, ∫ t in S k, F t
          ≤ ∑ k ∈ Finset.range N, 16 * Real.pi ^ 2 * max 1 (2 * M) * η * (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum hS_bound
        _ = 16 * Real.pi ^ 2 * max 1 (2 * M) * η * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]
        _ ≤ 16 * Real.pi ^ 2 * max 1 (2 * M) * η * 2 :=
            mul_le_mul_of_nonneg_left (sum_half_pow_le_two N) (by positivity)
        _ = 32 * Real.pi ^ 2 * max 1 (2 * M) * η := by ring
    have heq_F : ∫ t in (-δ)..δ, F t = ∫ t in Set.Icc (-δ) δ, F t := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_congr_set Ioc_ae_eq_Icc
    rw [heq_F]
    linarith

/-- **Fatou's theorem (non-tangential convergence at Lebesgue points)**:
For any `2π`-periodic `IntervalIntegrable` function `f : ℝ → ℝ`, at every Lebesgue point `θ₀`
and for any Stolz aperture `M ≥ 0`, `poissonIntegral f r θ → f θ₀` as `r → 1⁻`
uniformly for `|θ - θ₀| ≤ M * (1 - r)`. -/
theorem fatou_nontangential {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_int : IntervalIntegrable f volume 0 (2 * Real.pi))
    {θ₀ : ℝ} (hθ₀ : IsLebesguePoint f θ₀) (M : ℝ) (hM : 0 ≤ M) :
    ∀ ε > 0, ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ θ : ℝ,
      |θ - θ₀| ≤ M * (1 - r) → |poissonIntegral f r θ - f θ₀| < ε := by
  intro ε hε
  have _ := hM
  set C : ℝ := (4 + 32 * Real.pi ^ 2) * max 1 (2 * M)
  have hC_pos : 0 < C := by positivity
  set η : ℝ := Real.pi * ε / (2 * C)
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hθ₀ η hη_pos
  set δ : ℝ := min (δ₀ / 2) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos Real.pi_pos)
  have hδ_pi : δ ≤ Real.pi / 2 := min_le_right _ _
  have hg_avg : ∀ s, 0 < s → s ≤ δ →
      ∫ t in (-s)..s, |f (θ₀ + t) - f θ₀| ≤ η * (2 * s) := by
    intro s hs₀ hsδ
    have hs_mem : s ∈ Set.Ioi (0 : ℝ) := hs₀
    have hs_dist : dist s 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs₀]
      have : s ≤ δ₀ / 2 := hsδ.trans (min_le_left _ _)
      linarith
    have hlt := hδ₀_bound hs_mem hs_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hlt
    · have hmul : (2 * s)⁻¹ * ∫ t in (-s)..s, |f (θ₀ + t) - f θ₀| ≤ η := hlt.le
      rw [inv_mul_le_iff₀ (by positivity)] at hmul
      linarith
    · exact mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _)
  have hf_int_all : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    hf_per.intervalIntegrable₀ Real.two_pi_pos.ne' hf_int
  have hg_int_pi : IntervalIntegrable (fun t => |f (θ₀ + t) - f θ₀|) volume (-Real.pi) Real.pi := by
    have h1 : IntervalIntegrable (fun t => f (θ₀ + t)) volume (-Real.pi) Real.pi := by
      simpa using (hf_int_all (θ₀ - Real.pi) (θ₀ + Real.pi)).comp_add_left θ₀
    exact (h1.sub intervalIntegrable_const).abs
  have hg_int_δ : IntervalIntegrable (fun t => |f (θ₀ + t) - f θ₀|) volume (-δ) δ :=
    hg_int_pi.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  set K : ℝ := ∫ t in (-Real.pi)..Real.pi, |f (θ₀ + t) - f θ₀|
  have hK_nonneg : 0 ≤ K :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => abs_nonneg _
  have h_tail_lim : Tendsto (fun r : ℝ =>
      (2 * Real.pi)⁻¹ * (Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2 * K)) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝 (1 - 1)) :=
      (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
    rw [sub_self] at h1
    have h2 : Tendsto (fun r : ℝ => (2 * Real.pi)⁻¹ * (Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2 * K))
        (𝓝[<] 1) (𝓝 ((2 * Real.pi)⁻¹ * (Real.pi ^ 2 * 0 / (δ / 2) ^ 2 * K))) :=
      tendsto_const_nhds.mul (((tendsto_const_nhds.mul h1).div_const _).mul_const _)
    simpa using h2
  have h_r_cond : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      1 / 2 ≤ r ∧ M * (1 - r) ≤ Real.pi / 2 ∧ M * (1 - r) ≤ δ / 2 ∧
        (2 * Real.pi)⁻¹ * (Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2 * K) < ε / 2 := by
    have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), 1 / 2 ≤ r :=
      Filter.Eventually.mono (Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)) fun _ h => h.1
    have h_lim_M : Tendsto (fun r : ℝ => M * (1 - r)) (𝓝[<] 1) (𝓝 0) := by
      have ht : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝 (1 - 1)) :=
        (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      rw [sub_self] at ht
      simpa using tendsto_const_nhds.mul ht
    have h2 : ∀ᶠ r in 𝓝[<] (1 : ℝ), M * (1 - r) ≤ Real.pi / 2 :=
      h_lim_M (Iic_mem_nhds (by positivity))
    have h3 : ∀ᶠ r in 𝓝[<] (1 : ℝ), M * (1 - r) ≤ δ / 2 :=
      h_lim_M (Iic_mem_nhds (by positivity))
    have h4 : ∀ᶠ r in 𝓝[<] (1 : ℝ),
        (2 * Real.pi)⁻¹ * (Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2 * K) < ε / 2 :=
      h_tail_lim (Iio_mem_nhds (half_pos hε))
    exact h1.and (h2.and (h3.and h4))
  filter_upwards [h_r_cond, self_mem_nhdsWithin] with r ⟨hr₀, hMpi, hMδ, htail⟩ hr₁ θ hθ
  change r < 1 at hr₁
  have hr_nonneg : 0 ≤ r := by linarith
  have hP_one : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel r (θ - φ) = 1 := by
    have hshift : ∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel r (θ - φ) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel r φ := by
      rw [intervalIntegral.integral_comp_sub_left (poissonKernel r) θ]
      have hper : Function.Periodic (poissonKernel r) (2 * Real.pi) := poissonKernel_periodic r
      have h1 := (hper.intervalIntegral_add_eq (θ - 2 * Real.pi) 0).symm
      simp only [sub_add_cancel, zero_add] at h1
      rw [sub_zero]
      exact h1.symm
    rw [hshift]
    exact poissonKernel_integral_eq_one hr_nonneg hr₁
  have hP_int_all : ∀ a b : ℝ, IntervalIntegrable (fun φ => poissonKernel r (θ - φ) * f φ) volume a b := by
    intro a b
    have hcont : ContinuousOn (fun φ => poissonKernel r (θ - φ)) (Set.uIcc a b) :=
      ((poissonKernel_continuous hr_nonneg hr₁).comp (continuous_const.sub continuous_id)).continuousOn
    exact (hf_int_all a b).continuousOn_mul hcont
  have hP_const_int : IntervalIntegrable (fun φ => poissonKernel r (θ - φ) * f θ₀) volume 0 (2 * Real.pi) := by
    exact ((poissonKernel_continuous hr_nonneg hr₁).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _ |>.mul_const _
  have h_diff_eq : poissonIntegral f r θ - f θ₀ =
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel r (θ - φ) * (f φ - f θ₀) := by
    unfold poissonIntegral
    calc ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel r (θ - φ) * f φ) - f θ₀
        = (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel r (θ - φ) * f φ) -
            ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel r (θ - φ)) * f θ₀ := by
          rw [hP_one, one_mul]
      _ = (2 * Real.pi)⁻¹ * ((∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel r (θ - φ) * f φ) -
            (∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel r (θ - φ) * f θ₀)) := by
          rw [mul_assoc, ← intervalIntegral.integral_mul_const]
          exact (mul_sub (2 * Real.pi)⁻¹ _ _).symm
      _ = (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (poissonKernel r (θ - φ) * f φ - poissonKernel r (θ - φ) * f θ₀) := by
          rw [intervalIntegral.integral_sub (hP_int_all 0 (2 * Real.pi)) hP_const_int]
      _ = (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            poissonKernel r (θ - φ) * (f φ - f θ₀) := by
          congr 1; refine intervalIntegral.integral_congr fun φ _ => by ring
  have h_per_integrand : Function.Periodic (fun t => poissonKernel r (θ - (θ₀ + t)) * (f (θ₀ + t) - f θ₀)) (2 * Real.pi) := by
    intro t
    dsimp only
    have h1' : θ - (θ₀ + (t + 2 * Real.pi)) = θ - (θ₀ + t) - 2 * Real.pi := by ring
    have h2' : θ₀ + (t + 2 * Real.pi) = (θ₀ + t) + 2 * Real.pi := by ring
    have hp := poissonKernel_periodic r (θ - (θ₀ + t) - 2 * Real.pi)
    rw [sub_add_cancel] at hp
    rw [h1', h2', hf_per (θ₀ + t), hp]
  have h_shift_int : ∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel r (θ - φ) * (f φ - f θ₀) =
      ∫ t in (-Real.pi)..Real.pi, poissonKernel r ((θ - θ₀) - t) * (f (θ₀ + t) - f θ₀) := by
    have h1 : ∫ t in (-Real.pi)..Real.pi, poissonKernel r ((θ - θ₀) - t) * (f (θ₀ + t) - f θ₀) =
        ∫ t in (-Real.pi)..Real.pi, poissonKernel r (θ - (θ₀ + t)) * (f (θ₀ + t) - f θ₀) := by
      refine intervalIntegral.integral_congr fun t _ => by ring_nf
    rw [h1]
    have h2 := h_per_integrand.intervalIntegral_add_eq (-Real.pi) 0
    have h2' : ∫ t in (-Real.pi)..(-Real.pi + 2 * Real.pi),
        poissonKernel r (θ - (θ₀ + t)) * (f (θ₀ + t) - f θ₀) =
        ∫ t in (-Real.pi)..Real.pi,
        poissonKernel r (θ - (θ₀ + t)) * (f (θ₀ + t) - f θ₀) := by
      congr 1; ring
    rw [← h2', h2]
    have h3 : ∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel r (θ - φ) * (f φ - f θ₀) =
        ∫ t in (0 - θ₀)..(2 * Real.pi - θ₀),
          poissonKernel r (θ - (θ₀ + t)) * (f (θ₀ + t) - f θ₀) := by
      rw [intervalIntegral.integral_comp_add_left (fun φ => poissonKernel r (θ - φ) * (f φ - f θ₀)) θ₀]
      simp only [add_sub_cancel]
    rw [h3]
    have h4 := (h_per_integrand.intervalIntegral_add_eq (0 - θ₀) 0).symm
    simp only [zero_add] at h4
    rw [show 0 - θ₀ + 2 * Real.pi = 2 * Real.pi - θ₀ by ring] at h4
    simpa only [zero_add] using h4.symm
  rw [h_diff_eq, h_shift_int]
  set α : ℝ := θ - θ₀
  let G : ℝ → ℝ := fun t => poissonKernel r (α - t) * |f (θ₀ + t) - f θ₀|
  have hG_int_all : ∀ a b : ℝ, IntervalIntegrable G volume a b := by
    intro a b
    have hcont : ContinuousOn (fun t => poissonKernel r (α - t)) (Set.uIcc a b) :=
      ((poissonKernel_continuous hr_nonneg hr₁).comp (continuous_const.sub continuous_id)).continuousOn
    have hg : IntervalIntegrable (fun t => |f (θ₀ + t) - f θ₀|) volume a b := by
      have h1 : IntervalIntegrable (fun t => f (θ₀ + t)) volume a b := by
        simpa using (hf_int_all (θ₀ + a) (θ₀ + b)).comp_add_left θ₀
      exact (h1.sub intervalIntegrable_const).abs
    exact hg.continuousOn_mul hcont
  have h_abs_le : |(2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
      poissonKernel r (α - t) * (f (θ₀ + t) - f θ₀)| ≤
      (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, G t := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans_eq ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [abs_mul, abs_of_nonneg (poissonKernel_nonneg hr_nonneg hr₁ _)]
  have h_split : ∫ t in (-Real.pi)..Real.pi, G t =
      (∫ t in (-Real.pi)..(-δ), G t) + (∫ t in (-δ)..δ, G t) + (∫ t in δ..Real.pi, G t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hG_int_all (-Real.pi) (-δ)) (hG_int_all (-δ) δ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hG_int_all (-Real.pi) δ) (hG_int_all δ Real.pi)
    linarith
  have h_center : (2 * Real.pi)⁻¹ * ∫ t in (-δ)..δ, G t < ε / 2 := by
    have hdyad := poissonIntegral_dyadic_bound hδ_pos hδ_pi hη_pos.le hr₀ hr₁ hθ hMpi
      (fun _ => abs_nonneg _) hg_int_δ hg_avg
    have hmul : (2 * Real.pi)⁻¹ * ∫ t in (-δ)..δ, G t ≤ (2 * Real.pi)⁻¹ * (C * η) :=
      mul_le_mul_of_nonneg_left hdyad (by positivity)
    have hval : (2 * Real.pi)⁻¹ * (C * η) = ε / 4 := by
      dsimp [η]
      field_simp [Real.pi_pos.ne', hC_pos.ne']
      ring
    linarith
  have h_tail_bound : ∀ t, δ ≤ |t| → |t| ≤ Real.pi →
      poissonKernel r (α - t) ≤ Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2 := by
    intro t ht1 ht2
    have hα_le : |α| ≤ δ / 2 := hθ.trans hMδ
    have hu1 : δ / 2 ≤ |α - t| := by
      have hsub : |t| - |α| ≤ |α - t| := by
        simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub t α
      linarith
    have hu2 : |α - t| ≤ 2 * Real.pi - δ / 2 := by
      have : |α - t| ≤ |α| + |t| := abs_sub _ _
      linarith
    exact poissonKernel_le_away hr₀ hr₁ (half_pos hδ_pos) hu1 hu2
  have h_left_tail : ∫ t in (-Real.pi)..(-δ), G t ≤
      (Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2) * ∫ t in (-Real.pi)..(-δ), |f (θ₀ + t) - f θ₀| := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsub_l : Set.uIcc (-Real.pi) (-δ) ⊆ Set.uIcc (-Real.pi) Real.pi := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc le_rfl (by linarith)
    have hg_l := hg_int_pi.mono_set hsub_l
    calc ∫ t in (-Real.pi)..(-δ), G t
        ≤ ∫ t in (-Real.pi)..(-δ), (Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2) * |f (θ₀ + t) - f θ₀| := by
          refine intervalIntegral.integral_mono_on (by linarith) (hG_int_all _ _) (hg_l.const_mul _) fun t ht => ?_
          refine mul_le_mul_of_nonneg_right (h_tail_bound t ?_ ?_) (abs_nonneg _)
          · exact (by linarith [ht.2] : δ ≤ -t).trans (neg_le_abs t)
          · exact abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩
      _ = (Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2) * ∫ t in (-Real.pi)..(-δ), |f (θ₀ + t) - f θ₀| :=
          intervalIntegral.integral_const_mul _ _
  have h_right_tail : ∫ t in δ..Real.pi, G t ≤
      (Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2) * ∫ t in δ..Real.pi, |f (θ₀ + t) - f θ₀| := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsub_r : Set.uIcc δ Real.pi ⊆ Set.uIcc (-Real.pi) Real.pi := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith) le_rfl
    have hg_r := hg_int_pi.mono_set hsub_r
    calc ∫ t in δ..Real.pi, G t
        ≤ ∫ t in δ..Real.pi, (Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2) * |f (θ₀ + t) - f θ₀| := by
          refine intervalIntegral.integral_mono_on (by linarith) (hG_int_all _ _) (hg_r.const_mul _) fun t ht => ?_
          refine mul_le_mul_of_nonneg_right (h_tail_bound t ?_ ?_) (abs_nonneg _)
          · exact ht.1.trans (le_abs_self t)
          · exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      _ = (Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2) * ∫ t in δ..Real.pi, |f (θ₀ + t) - f θ₀| :=
          intervalIntegral.integral_const_mul _ _
  have h_tails_sum : (∫ t in (-Real.pi)..(-δ), G t) + (∫ t in δ..Real.pi, G t) ≤
      (Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2) * K := by
    have h_split_g : (∫ t in (-Real.pi)..(-δ), |f (θ₀ + t) - f θ₀|) +
        (∫ t in δ..Real.pi, |f (θ₀ + t) - f θ₀|) ≤ K := by
      have hg_all : ∀ a b : ℝ, IntervalIntegrable (fun t => |f (θ₀ + t) - f θ₀|) volume a b := by
        intro a b
        have h1 : IntervalIntegrable (fun t => f (θ₀ + t)) volume a b := by
          simpa using (hf_int_all (θ₀ + a) (θ₀ + b)).comp_add_left θ₀
        exact (h1.sub intervalIntegrable_const).abs
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hg_all (-Real.pi) (-δ)) (hg_all (-δ) δ)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hg_all (-Real.pi) δ) (hg_all δ Real.pi)
      have hc : 0 ≤ ∫ t in (-δ)..δ, |f (θ₀ + t) - f θ₀| :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
      linarith
    calc (∫ t in (-Real.pi)..(-δ), G t) + (∫ t in δ..Real.pi, G t)
        ≤ (Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2) *
            ((∫ t in (-Real.pi)..(-δ), |f (θ₀ + t) - f θ₀|) +
              (∫ t in δ..Real.pi, |f (θ₀ + t) - f θ₀|)) := by linarith
      _ ≤ (Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2) * K :=
          mul_le_mul_of_nonneg_left h_split_g (by positivity)
  have h_tails_eps : (2 * Real.pi)⁻¹ * ((∫ t in (-Real.pi)..(-δ), G t) + (∫ t in δ..Real.pi, G t)) < ε / 2 := by
    calc (2 * Real.pi)⁻¹ * ((∫ t in (-Real.pi)..(-δ), G t) + (∫ t in δ..Real.pi, G t))
        ≤ (2 * Real.pi)⁻¹ * ((Real.pi ^ 2 * (1 - r) / (δ / 2) ^ 2) * K) :=
          mul_le_mul_of_nonneg_left h_tails_sum (by positivity)
      _ < ε / 2 := htail
  calc |(2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
          poissonKernel r (α - t) * (f (θ₀ + t) - f θ₀)|
      ≤ (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, G t := h_abs_le
    _ = ((2 * Real.pi)⁻¹ * ∫ t in (-δ)..δ, G t) +
          (2 * Real.pi)⁻¹ * ((∫ t in (-Real.pi)..(-δ), G t) + (∫ t in δ..Real.pi, G t)) := by
        rw [h_split]
        ring
    _ < ε / 2 + ε / 2 := add_lt_add h_center h_tails_eps
    _ = ε := add_halves ε

/-- **Fatou's theorem (radial convergence at Lebesgue points)**:
At every Lebesgue point `θ₀` of a `2π`-periodic `IntervalIntegrable` function `f`,
`poissonIntegral f r θ₀ → f θ₀` as `r → 1⁻`. -/
theorem fatou_radial {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_int : IntervalIntegrable f volume 0 (2 * Real.pi))
    {θ₀ : ℝ} (hθ₀ : IsLebesguePoint f θ₀) :
    Tendsto (fun r => poissonIntegral f r θ₀) (𝓝[<] 1) (𝓝 (f θ₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnt := fatou_nontangential hf_per hf_int hθ₀ 0 le_rfl ε hε
  filter_upwards [hnt] with r hr
  simpa [Real.dist_eq] using hr θ₀ (by simp)

/-- Almost every point is a Lebesgue point of a `2π`-periodic `IntervalIntegrable` function. -/
theorem ae_isLebesguePoint {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_int : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    ∀ᵐ θ₀ ∂volume, IsLebesguePoint f θ₀ := by
  have hf_loc : LocallyIntegrable f volume := by
    intro x
    have hint : IntervalIntegrable f volume (x - 1) (x + 1) :=
      hf_per.intervalIntegrable₀ Real.two_pi_pos.ne' hf_int (x - 1) (x + 1)
    refine ⟨Set.Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint).congr_set_ae
      Ioc_ae_eq_Icc.symm
  have LDT := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average_norm_sub hf_loc
  filter_upwards [LDT] with θ₀ hx
  have hR : Tendsto (fun h : ℝ => h⁻¹ * ∫ t in (0 : ℝ)..h, |f (θ₀ + t) - f θ₀|) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun h : ℝ => θ₀ + h) (𝓝[>] 0) (𝓝[>] θ₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : θ₀ + (0 : ℝ) = θ₀ := add_zero θ₀
        nth_rw 2 [← h0]
        exact ((tendsto_const_nhds (x := θ₀)).add
          ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds))
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact lt_add_of_pos_right θ₀ hh
    have hcomp := (hx.comp (tendsto_Icc_vitaliFamily_right θ₀)).comp hc
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hvol : (volume (Set.Icc θ₀ (θ₀ + h))).toReal = h := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    dsimp only [Function.comp_apply]
    rw [setAverage_eq, Measure.real_def, hvol, smul_eq_mul]
    congr 1
    simp_rw [Real.norm_eq_abs]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left (fun t => |f t - f θ₀|) θ₀, add_zero]
  have hL : Tendsto (fun h : ℝ => h⁻¹ * ∫ t in (-h)..(0 : ℝ), |f (θ₀ + t) - f θ₀|) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun h : ℝ => θ₀ - h) (𝓝[>] 0) (𝓝[<] θ₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : θ₀ - (0 : ℝ) = θ₀ := sub_zero θ₀
        nth_rw 2 [← h0]
        exact ((tendsto_const_nhds (x := θ₀)).sub tendsto_id).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact sub_lt_self θ₀ hh
    have hcomp := (hx.comp (tendsto_Icc_vitaliFamily_left θ₀)).comp hc
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hvol : (volume (Set.Icc (θ₀ - h) θ₀)).toReal = h := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    dsimp only [Function.comp_apply]
    rw [setAverage_eq, Measure.real_def, hvol, smul_eq_mul]
    congr 1
    simp_rw [Real.norm_eq_abs]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left (fun t => |f t - f θ₀|) θ₀, add_zero,
      sub_eq_add_neg]
  have havg : Tendsto (fun h : ℝ => (2 * h)⁻¹ * ∫ t in (-h)..h, |f (θ₀ + t) - f θ₀|) (𝓝[>] 0) (𝓝 0) := by
    have hsum0 : Tendsto (fun h : ℝ =>
        (2 : ℝ)⁻¹ * ((h⁻¹ * ∫ t in (-h)..(0 : ℝ), |f (θ₀ + t) - f θ₀|) +
          (h⁻¹ * ∫ t in (0 : ℝ)..h, |f (θ₀ + t) - f θ₀|))) (𝓝[>] 0) (𝓝 ((2 : ℝ)⁻¹ * (0 + 0))) :=
      (tendsto_const_nhds (x := (2 : ℝ)⁻¹)).mul (hL.add hR)
    have hsum : Tendsto (fun h : ℝ =>
        (2 : ℝ)⁻¹ * ((h⁻¹ * ∫ t in (-h)..(0 : ℝ), |f (θ₀ + t) - f θ₀|) +
          (h⁻¹ * ∫ t in (0 : ℝ)..h, |f (θ₀ + t) - f θ₀|))) (𝓝[>] 0) (𝓝 0) := by
      rw [add_zero, mul_zero] at hsum0
      exact hsum0
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hf_all := hf_per.intervalIntegrable₀ Real.two_pi_pos.ne' hf_int
    have hint1 : IntervalIntegrable (fun t => |f (θ₀ + t) - f θ₀|) volume (-h) 0 := by
      have h1 : IntervalIntegrable (fun t => f (θ₀ + t)) volume (-h) 0 := by
        simpa [sub_eq_add_neg] using (hf_all (θ₀ - h) θ₀).comp_add_left θ₀
      exact (h1.sub intervalIntegrable_const).abs
    have hint2 : IntervalIntegrable (fun t => |f (θ₀ + t) - f θ₀|) volume 0 h := by
      have h1 : IntervalIntegrable (fun t => f (θ₀ + t)) volume 0 h := by
        simpa using (hf_all θ₀ (θ₀ + h)).comp_add_left θ₀
      exact (h1.sub intervalIntegrable_const).abs
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    rw [← mul_add h⁻¹, hadj, mul_inv_rev]
    ring
  exact havg

/-- **Fatou's theorem (almost everywhere)**:
For any `2π`-periodic `IntervalIntegrable` function `f`, non-tangential convergence
holds for Lebesgue-almost every `θ₀`. -/
theorem fatou_ae {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_int : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    ∀ᵐ θ₀ ∂volume, ∀ (M : ℝ), 0 ≤ M → ∀ ε > 0, ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ θ : ℝ,
      |θ - θ₀| ≤ M * (1 - r) → |poissonIntegral f r θ - f θ₀| < ε := by
  filter_upwards [ae_isLebesguePoint hf_per hf_int] with θ₀ hθ₀ M hM ε hε
  exact fatou_nontangential hf_per hf_int hθ₀ M hM ε hε

/-- **Fatou's theorem for continuous functions**:
If `f` is continuous and `2π`-periodic, non-tangential convergence holds at every `θ₀`. -/
theorem fatou_continuous {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_cont : Continuous f) (θ₀ : ℝ) (M : ℝ) (hM : 0 ≤ M) :
    ∀ ε > 0, ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ θ : ℝ,
      |θ - θ₀| ≤ M * (1 - r) → |poissonIntegral f r θ - f θ₀| < ε := by
  refine fatou_nontangential hf_per (hf_cont.intervalIntegrable 0 (2 * Real.pi)) ?_ M hM
  unfold IsLebesguePoint
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont : ContinuousAt f θ₀ := hf_cont.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {h} hh hdist => ?_⟩
  change 0 < h at hh
  rw [Real.dist_eq, sub_zero, abs_of_pos hh] at hdist
  have hint1 : IntervalIntegrable (fun t => |f (θ₀ + t) - f θ₀|) volume (-h) h :=
    ((hf_cont.comp (continuous_const.add continuous_id)).sub continuous_const).abs.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun _ : ℝ => ε / 2) volume (-h) h := intervalIntegrable_const
  have h_int : ∫ t in (-h)..h, |f (θ₀ + t) - f θ₀| ≤ (2 * h) * (ε / 2) := by
    calc ∫ t in (-h)..h, |f (θ₀ + t) - f θ₀|
        ≤ ∫ _ in (-h)..h, (ε / 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) hint1 hint2 fun t ht => ?_
          have hdt : dist (θ₀ + t) θ₀ < δ := by
            rw [Real.dist_eq, add_sub_cancel_left]
            exact (abs_le.mpr ht).trans_lt hdist
          exact (hball hdt).le
      _ = (2 * h) * (ε / 2) := by simp [intervalIntegral.integral_const]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _))]
  calc (2 * h)⁻¹ * ∫ t in (-h)..h, |f (θ₀ + t) - f θ₀|
      ≤ (2 * h)⁻¹ * ((2 * h) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left h_int (by positivity)
    _ = ε / 2 := by field_simp [(by positivity : 0 < 2 * h).ne']
    _ < ε := half_lt_self hε

end FatouTheorem
