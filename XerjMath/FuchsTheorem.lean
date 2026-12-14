/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fuchs's Theorem (Frobenius Method for Regular Singular Points)

For a second-order linear homogeneous ODE with a regular singular point at `0`,
`z^2 y'' + z p(z) y' + q(z) y = 0`, where `p, q` are analytic on `Metric.ball 0 R` (`0 < R`),
this file constructs:

* `FuchsTheorem.indicialPoly`: the indicial polynomial `r (r - 1) + p₀ r + q₀`.
* `FuchsTheorem.exists_max_indicial_root`: existence of an indicial root `r₁` with
  `r₁.re ≥ r₂.re` (so `‖indicialPoly p₀ q₀ (r₁ + n)‖ ≥ n ^ 2` for all `n : ℕ`).
* `FuchsTheorem.frobCoeff`: the recursive Frobenius power series coefficients `a_n` (`a_0 = 1`).
* `FuchsTheorem.frobSeries_summable`: convergence of `∑' n, a_n z^n` on `Metric.ball 0 R`.
* `FuchsTheorem.fuchs_analytic_factor_ode` and `FuchsTheorem.fuchs_theorem`:
  `u(z) = ∑' n, a_n z^n` is analytic on `Metric.ball 0 R` with `u 0 = 1`, and
  `y(z) = z ^ r₁ * u(z)` satisfies `z^2 y''(z) + z p(z) y'(z) + q(z) y(z) = 0` on
  `Metric.ball 0 R ∩ Complex.slitPlane`.
-/

@[expose] public section

namespace FuchsTheorem

open Complex Filter Topology Finset

section Indicial

/-- Indicial polynomial `r (r - 1) + p₀ r + q₀` of `z^2 y'' + z p(z) y' + q(z) y = 0`. -/
def indicialPoly (p₀ q₀ r : ℂ) : ℂ :=
  r * (r - 1) + p₀ * r + q₀

/-- Every pair `(p₀, q₀) : ℂ × ℂ` admits an indicial root `r₁` whose real part is at least as
large as the other root `r₂`, so `indicialPoly p₀ q₀ r = (r - r₁) * (r - r₂)` and `r₂.re ≤ r₁.re`. -/
theorem exists_max_indicial_root (p₀ q₀ : ℂ) :
    ∃ r₁ r₂ : ℂ, r₂.re ≤ r₁.re ∧
      ∀ r : ℂ, indicialPoly p₀ q₀ r = (r - r₁) * (r - r₂) := by
  let b : ℂ := p₀ - 1
  let d : ℂ := (b ^ 2 - 4 * q₀) ^ ((1 : ℂ) / 2)
  let s₁ : ℂ := (-b + d) / 2
  let s₂ : ℂ := (-b - d) / 2
  have hfac : ∀ r : ℂ, indicialPoly p₀ q₀ r = (r - s₁) * (r - s₂) := by
    intro r
    have hd2 : d ^ 2 = b ^ 2 - 4 * q₀ := by
      by_cases hw : b ^ 2 - 4 * q₀ = 0
      · simp [d, hw]
      · dsimp only [d]
        rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_natCast_mul,
          show (2 : ℕ) * (Complex.log (b ^ 2 - 4 * q₀) * ((1 : ℂ) / 2)) =
            Complex.log (b ^ 2 - 4 * q₀) by push_cast; ring, Complex.exp_log hw]
    dsimp only [indicialPoly, s₁, s₂, b]
    calc r * (r - 1) + p₀ * r + q₀
        = (r + (p₀ - 1) / 2) ^ 2 - ((p₀ - 1) ^ 2 - 4 * q₀) / 4 := by ring
      _ = (r + (p₀ - 1) / 2) ^ 2 - d ^ 2 / 4 := by rw [hd2]
      _ = (r - (-(p₀ - 1) + d) / 2) * (r - (-(p₀ - 1) - d) / 2) := by ring
  rcases le_total s₂.re s₁.re with h | h
  · exact ⟨s₁, s₂, h, hfac⟩
  · refine ⟨s₂, s₁, h, fun r => ?_⟩
    rw [hfac r, mul_comm]

/-- Lower bound `‖indicialPoly p₀ q₀ (r₁ + n)‖ ≥ n ^ 2` for the maximal-real-part indicial root
`r₁` and any `n : ℕ`. -/
lemma norm_indicialPoly_add_nat_ge {p₀ q₀ r₁ r₂ : ℂ} (hre : r₂.re ≤ r₁.re)
    (hfac : ∀ r, indicialPoly p₀ q₀ r = (r - r₁) * (r - r₂)) (n : ℕ) :
    (n : ℝ) ^ 2 ≤ ‖indicialPoly p₀ q₀ (r₁ + n)‖ := by
  rw [hfac (r₁ + n), add_sub_cancel_left, norm_mul, Complex.norm_natCast]
  have h1 : (n : ℝ) ≤ ‖(n : ℂ) + (r₁ - r₂)‖ := by
    calc (n : ℝ) ≤ (n : ℝ) + (r₁.re - r₂.re) := le_add_of_nonneg_right (sub_nonneg.2 hre)
      _ = ((n : ℂ) + (r₁ - r₂)).re := by simp
      _ ≤ ‖(n : ℂ) + (r₁ - r₂)‖ := Complex.re_le_norm _
  have h2 : (r₁ + n - r₂ : ℂ) = (n : ℂ) + (r₁ - r₂) := by ring
  rw [h2, sq]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)

lemma indicialPoly_add_nat_ne_zero {p₀ q₀ r₁ r₂ : ℂ} (hre : r₂.re ≤ r₁.re)
    (hfac : ∀ r, indicialPoly p₀ q₀ r = (r - r₁) * (r - r₂)) {n : ℕ} (hn : 0 < n) :
    indicialPoly p₀ q₀ (r₁ + n) ≠ 0 := by
  intro h0
  have hge := norm_indicialPoly_add_nat_ge hre hfac n
  rw [h0, norm_zero] at hge
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  linarith

end Indicial

section FrobeniusCoeff

/-- Recursive Frobenius series coefficients `a_n` for `z^2 y'' + z p(z) y' + q(z) y = 0`
at exponent `r`, normalized by `a_0 = 1`. -/
noncomputable def frobCoeff (pCoeff qCoeff : ℕ → ℂ) (r : ℂ) (n : ℕ) : ℂ :=
  match n with
  | 0 => 1
  | n + 1 =>
      -(indicialPoly (pCoeff 0) (qCoeff 0) (r + (n + 1 : ℕ)))⁻¹ *
        ∑ k ∈ (Finset.range (n + 1)).attach,
          ((r + k.1) * pCoeff (n + 1 - k.1) + qCoeff (n + 1 - k.1)) *
            frobCoeff pCoeff qCoeff r k.1
termination_by n
decreasing_by exact Finset.mem_range.1 k.2

@[simp] lemma frobCoeff_zero (pCoeff qCoeff : ℕ → ℂ) (r : ℂ) :
    frobCoeff pCoeff qCoeff r 0 = 1 := by
  rw [frobCoeff]

lemma frobCoeff_succ (pCoeff qCoeff : ℕ → ℂ) (r : ℂ) (n : ℕ) :
    frobCoeff pCoeff qCoeff r (n + 1) =
      -(indicialPoly (pCoeff 0) (qCoeff 0) (r + (n + 1 : ℕ)))⁻¹ *
        ∑ k ∈ Finset.range (n + 1),
          ((r + k) * pCoeff (n + 1 - k) + qCoeff (n + 1 - k)) * frobCoeff pCoeff qCoeff r k := by
  rw [frobCoeff]
  congr 1
  exact Finset.sum_attach (Finset.range (n + 1)) fun k =>
    ((r + k) * pCoeff (n + 1 - k) + qCoeff (n + 1 - k)) * frobCoeff pCoeff qCoeff r k

/-- Fundamental recurrence identity satisfied by `frobCoeff`:
`indicialPoly (pCoeff 0) (qCoeff 0) (r + n) * a_n + ∑_{k < n} ((r + k) p_{n-k} + q_{n-k}) a_k = 0`
for all `n ≥ 1` (and `∑_{k ≤ n} ((r + k) p_{n-k} + q_{n-k}) a_k + (r + n)(r + n - 1) a_n = 0`
for all `n ≥ 0`, when `indicialPoly ... (r + n) ≠ 0` for `n ≥ 1`). -/
lemma frobCoeff_rec_eq_zero {pCoeff qCoeff : ℕ → ℂ} {r₁ r₂ : ℂ} (hre : r₂.re ≤ r₁.re)
    (hfac : ∀ r, indicialPoly (pCoeff 0) (qCoeff 0) r = (r - r₁) * (r - r₂))
    (hr₁ : indicialPoly (pCoeff 0) (qCoeff 0) r₁ = 0) (n : ℕ) :
    (r₁ + n) * (r₁ + n - 1) * frobCoeff pCoeff qCoeff r₁ n +
      ∑ k ∈ Finset.range (n + 1),
        ((r₁ + k) * pCoeff (n - k) + qCoeff (n - k)) * frobCoeff pCoeff qCoeff r₁ k = 0 := by
  cases n with
  | zero =>
    rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, add_zero, tsub_zero, frobCoeff_zero, mul_one]
    dsimp only [indicialPoly] at hr₁ ⊢
    linear_combination hr₁
  | succ n =>
    rw [Finset.sum_range_succ, Nat.sub_self, frobCoeff_succ]
    have hne : indicialPoly (pCoeff 0) (qCoeff 0) (r₁ + (n + 1 : ℕ)) ≠ 0 :=
      indicialPoly_add_nat_ne_zero hre hfac (Nat.succ_pos n)
    have h_ind : (r₁ + ↑(n + 1)) * (r₁ + ↑(n + 1) - 1) +
        ((r₁ + ↑(n + 1)) * pCoeff 0 + qCoeff 0) =
        indicialPoly (pCoeff 0) (qCoeff 0) (r₁ + (n + 1 : ℕ)) := by
      simp [indicialPoly]; ring
    set S := ∑ k ∈ Finset.range (n + 1),
      ((r₁ + k) * pCoeff (n + 1 - k) + qCoeff (n + 1 - k)) * frobCoeff pCoeff qCoeff r₁ k
    calc (r₁ + ↑(n + 1)) * (r₁ + ↑(n + 1) - 1) *
          (-(indicialPoly (pCoeff 0) (qCoeff 0) (r₁ + ↑(n + 1)))⁻¹ * S) +
          (S + ((r₁ + ↑(n + 1)) * pCoeff 0 + qCoeff 0) *
            (-(indicialPoly (pCoeff 0) (qCoeff 0) (r₁ + ↑(n + 1)))⁻¹ * S))
        = ((r₁ + ↑(n + 1)) * (r₁ + ↑(n + 1) - 1) +
            ((r₁ + ↑(n + 1)) * pCoeff 0 + qCoeff 0)) *
            (-(indicialPoly (pCoeff 0) (qCoeff 0) (r₁ + ↑(n + 1)))⁻¹ * S) + S := by ring
      _ = indicialPoly (pCoeff 0) (qCoeff 0) (r₁ + ↑(n + 1)) *
            (-(indicialPoly (pCoeff 0) (qCoeff 0) (r₁ + ↑(n + 1)))⁻¹ * S) + S := by rw [h_ind]
      _ = 0 := by field_simp [hne]; ring

end FrobeniusCoeff

section Convergence

/-- Coefficient bound: if `‖pCoeff k‖ ≤ M / r'^k` and `‖qCoeff k‖ ≤ M / r'^k` (`0 < r'`, `0 ≤ M`),
then `∑' n, ‖frobCoeff pCoeff qCoeff r₁ n‖ * r^n` is summable for all `0 ≤ r < r'`. -/
theorem frobSeries_summable_of_bound {pCoeff qCoeff : ℕ → ℂ} {r₁ r₂ : ℂ}
    (hre : r₂.re ≤ r₁.re)
    (hfac : ∀ r, indicialPoly (pCoeff 0) (qCoeff 0) r = (r - r₁) * (r - r₂))
    {M r' : ℝ} (hM : 0 ≤ M) (hr' : 0 < r')
    (hp : ∀ k, ‖pCoeff k‖ ≤ M / r' ^ k) (hq : ∀ k, ‖qCoeff k‖ ≤ M / r' ^ k)
    {r : ℝ} (hr0 : 0 ≤ r) (hrr' : r < r') :
    Summable (fun n => ‖frobCoeff pCoeff qCoeff r₁ n‖ * r ^ n) := by
  obtain ⟨r'', hrr'', hr''r'⟩ := exists_between hrr'
  have hr''_pos : 0 < r'' := hr0.trans_lt hrr''
  let ρ : ℝ := r'' / r'
  have hρ_pos : 0 < ρ := div_pos hr''_pos hr'
  have hρ_lt : ρ < 1 := (div_lt_one hr').2 hr''r'
  let C : ℝ := M * (‖r₁‖ + 1)
  have hC_nonneg : 0 ≤ C := mul_nonneg hM (by positivity)
  let N₀ : ℕ := Nat.ceil (C * ρ / (1 - ρ))
  let c : ℕ → ℝ := fun n => ‖frobCoeff pCoeff qCoeff r₁ n‖ * r'' ^ n
  let M₀ : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N₀)⟩ c
  have hc_le : ∀ n, c n ≤ M₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n ≤ N₀
      · exact Finset.le_sup' c (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hm_ge : N₀ ≤ m := by omega
        have hc_ind : ((m + 1 : ℕ) : ℝ) ^ 2 ≤
            ‖indicialPoly (pCoeff 0) (qCoeff 0) (r₁ + (m + 1 : ℕ))‖ :=
          norm_indicialPoly_add_nat_ge hre hfac (m + 1)
        have h_inv_le : ‖(indicialPoly (pCoeff 0) (qCoeff 0) (r₁ + (m + 1 : ℕ)))⁻¹‖ ≤
            ((m + 1 : ℕ) : ℝ) ^ (-2 : ℤ) := by
          rw [norm_inv, zpow_neg, zpow_two, ← sq]
          exact inv_anti₀ (by positivity) hc_ind
        have h_rec_bnd : c (m + 1) ≤ (C / (m + 1 : ℕ)) * ∑ k ∈ Finset.range (m + 1), c k * ρ ^ (m + 1 - k) := by
          have h_term : ∀ k ∈ Finset.range (m + 1),
              ‖((r₁ + k) * pCoeff (m + 1 - k) + qCoeff (m + 1 - k)) *
                frobCoeff pCoeff qCoeff r₁ k‖ * r'' ^ (m + 1) ≤
                C * (m + 1 : ℕ) * (c k * ρ ^ (m + 1 - k)) := by
            intro k hk
            rw [Finset.mem_range] at hk
            have h1 : ‖(r₁ + k) * pCoeff (m + 1 - k) + qCoeff (m + 1 - k)‖ ≤
                (‖r₁‖ + k + 1) * (M / r' ^ (m + 1 - k)) := by
              calc ‖(r₁ + k) * pCoeff (m + 1 - k) + qCoeff (m + 1 - k)‖
                  ≤ ‖r₁ + k‖ * ‖pCoeff (m + 1 - k)‖ + ‖qCoeff (m + 1 - k)‖ :=
                    (norm_add_le _ _).trans (by rw [norm_mul])
                _ ≤ (‖r₁‖ + k) * (M / r' ^ (m + 1 - k)) + M / r' ^ (m + 1 - k) := by
                    refine add_le_add ?_ (hq _)
                    refine mul_le_mul ((norm_add_le _ _).trans ?_) (hp _) (norm_nonneg _) (by positivity)
                    rw [Complex.norm_natCast]
                _ = (‖r₁‖ + k + 1) * (M / r' ^ (m + 1 - k)) := by ring
            have h2 : ‖r₁‖ + k + 1 ≤ (‖r₁‖ + 1) * (m + 1 : ℕ) := by
              have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hk
              have h_r1 : ‖r₁‖ ≤ ‖r₁‖ * ((m : ℝ) + 1) :=
                le_mul_of_one_le_right (norm_nonneg _) (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
              push_cast
              linarith
            have h3 : (M / r' ^ (m + 1 - k)) * r'' ^ (m + 1) =
                M * r'' ^ k * ρ ^ (m + 1 - k) := by
              have hpow : r'' ^ (m + 1) = r'' ^ k * r'' ^ (m + 1 - k) := by
                rw [← pow_add, Nat.add_sub_of_le (by omega)]
              rw [hpow]
              dsimp only [ρ]
              rw [div_pow]
              field_simp [hr'.ne']
            calc ‖((r₁ + k) * pCoeff (m + 1 - k) + qCoeff (m + 1 - k)) *
                    frobCoeff pCoeff qCoeff r₁ k‖ * r'' ^ (m + 1)
                = ‖(r₁ + k) * pCoeff (m + 1 - k) + qCoeff (m + 1 - k)‖ *
                    ‖frobCoeff pCoeff qCoeff r₁ k‖ * r'' ^ (m + 1) := by rw [norm_mul]
              _ ≤ (‖r₁‖ + k + 1) * (M / r' ^ (m + 1 - k)) *
                    ‖frobCoeff pCoeff qCoeff r₁ k‖ * r'' ^ (m + 1) := by
                    refine mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (pow_nonneg hr''_pos.le _)
              _ ≤ (‖r₁‖ + 1) * (m + 1 : ℕ) * (M / r' ^ (m + 1 - k)) *
                    ‖frobCoeff pCoeff qCoeff r₁ k‖ * r'' ^ (m + 1) := by
                    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right h2 (div_nonneg hM (pow_nonneg hr'.le _)))
                      (norm_nonneg _)) (pow_nonneg hr''_pos.le _)
              _ = (‖r₁‖ + 1) * (m + 1 : ℕ) * ((M / r' ^ (m + 1 - k)) * r'' ^ (m + 1)) *
                    ‖frobCoeff pCoeff qCoeff r₁ k‖ := by ring
              _ = C * (m + 1 : ℕ) * (c k * ρ ^ (m + 1 - k)) := by
                    rw [h3]
                    dsimp only [C, c]
                    ring
          calc c (m + 1)
              = ‖-(indicialPoly (pCoeff 0) (qCoeff 0) (r₁ + (m + 1 : ℕ)))⁻¹ *
                  ∑ k ∈ Finset.range (m + 1),
                    ((r₁ + k) * pCoeff (m + 1 - k) + qCoeff (m + 1 - k)) *
                      frobCoeff pCoeff qCoeff r₁ k‖ * r'' ^ (m + 1) := by
                  simp only [c, frobCoeff_succ]
            _ ≤ ((m + 1 : ℕ) : ℝ) ^ (-2 : ℤ) *
                  ∑ k ∈ Finset.range (m + 1),
                    ‖((r₁ + k) * pCoeff (m + 1 - k) + qCoeff (m + 1 - k)) *
                      frobCoeff pCoeff qCoeff r₁ k‖ * r'' ^ (m + 1) := by
                  rw [norm_mul, norm_neg, mul_assoc]
                  refine mul_le_mul h_inv_le ?_ (by positivity) (by positivity)
                  rw [← Finset.sum_mul]
                  exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr''_pos.le _)
            _ ≤ ((m + 1 : ℕ) : ℝ) ^ (-2 : ℤ) *
                  ∑ k ∈ Finset.range (m + 1), C * (m + 1 : ℕ) * (c k * ρ ^ (m + 1 - k)) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_term) (by positivity)
            _ = (C / (m + 1 : ℕ)) * ∑ k ∈ Finset.range (m + 1), c k * ρ ^ (m + 1 - k) := by
                  rw [← Finset.mul_sum]
                  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
                  rw [zpow_neg, zpow_two]
                  field_simp [hm1_ne]
        have hM₀_nonneg : 0 ≤ M₀ := by
          have hc0 : c 0 ≤ M₀ :=
            Finset.le_sup' c (Finset.mem_range.2 (Nat.succ_pos N₀))
          have hc0_nonneg : 0 ≤ c 0 := mul_nonneg (norm_nonneg _) (pow_nonneg hr''_pos.le _)
          exact hc0_nonneg.trans hc0
        have h_sum_rho : ∑ k ∈ Finset.range (m + 1), c k * ρ ^ (m + 1 - k) ≤
            M₀ * (ρ / (1 - ρ)) := by
          have h1 : ∑ k ∈ Finset.range (m + 1), c k * ρ ^ (m + 1 - k) ≤
              ∑ k ∈ Finset.range (m + 1), M₀ * ρ ^ (m + 1 - k) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_lt : k < m + 1 := Finset.mem_range.1 hk
            exact mul_le_mul_of_nonneg_right (ih k hk_lt) (pow_nonneg hρ_pos.le _)
          refine h1.trans ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hM₀_nonneg
          have h_rev : ∑ k ∈ Finset.range (m + 1), ρ ^ (m + 1 - k) =
              ∑ j ∈ Finset.range (m + 1), ρ * ρ ^ j := by
            refine Finset.sum_bij (fun k hk => m - k) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
            · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
            · intro j hj; rw [Finset.mem_range] at hj
              refine ⟨m - j, Finset.mem_range.2 (by omega), by omega⟩
            · intro k hk
              rw [Finset.mem_range] at hk
              rw [← pow_succ', show m - k + 1 = m + 1 - k by omega]
          rw [h_rev, ← Finset.mul_sum, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ hρ_pos.le
          have hgeom := geom_sum_eq (ne_of_lt hρ_lt) (m + 1)
          have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ_lt
          calc ∑ j ∈ Finset.range (m + 1), ρ ^ j
              = (1 - ρ ^ (m + 1)) / (1 - ρ) := by
                  rw [← neg_div_neg_eq, neg_sub, neg_sub]
                  exact hgeom
            _ ≤ 1 / (1 - ρ) := by
                  refine div_le_div_of_nonneg_right ?_ h1ρ.le
                  linarith [pow_nonneg hρ_pos.le (m + 1)]
            _ = (1 - ρ)⁻¹ := one_div _
        have h_ceil : C * ρ / (1 - ρ) ≤ (m + 1 : ℕ) := by
          have hN₀ : C * ρ / (1 - ρ) ≤ N₀ := Nat.le_ceil _
          have hmN : (N₀ : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (by omega : N₀ ≤ m + 1)
          exact hN₀.trans hmN
        calc c (m + 1)
            ≤ (C / (m + 1 : ℕ)) * (M₀ * (ρ / (1 - ρ))) :=
                h_rec_bnd.trans (mul_le_mul_of_nonneg_left h_sum_rho (div_nonneg hC_nonneg (by positivity)))
          _ = ((C * ρ / (1 - ρ)) / (m + 1 : ℕ)) * M₀ := by ring
          _ ≤ 1 * M₀ := by
                refine mul_le_mul_of_nonneg_right ?_ hM₀_nonneg
                exact (div_le_one (by positivity : (0 : ℝ) < (m + 1 : ℕ))).2 h_ceil
          _ = M₀ := one_mul M₀
  have hM₀_nonneg : 0 ≤ M₀ := by
    have hc0 : c 0 ≤ M₀ := Finset.le_sup' c (Finset.mem_range.2 (Nat.succ_pos N₀))
    exact (mul_nonneg (norm_nonneg _) (pow_nonneg hr''_pos.le _)).trans hc0
  have hgeom_r : Summable (fun n : ℕ => M₀ * (r / r'') ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr0 hr''_pos.le) ((div_lt_one hr''_pos).2 hrr'')).mul_left M₀
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)) (fun n => ?_) hgeom_r
  have hcn := hc_le n
  dsimp only [c] at hcn
  calc ‖frobCoeff pCoeff qCoeff r₁ n‖ * r ^ n
      = (‖frobCoeff pCoeff qCoeff r₁ n‖ * r'' ^ n) * (r / r'') ^ n := by
          rw [div_pow]
          field_simp [hr''_pos.ne']
    _ ≤ M₀ * (r / r'') ^ n := mul_le_mul_of_nonneg_right hcn (pow_nonneg (div_nonneg hr0 hr''_pos.le) _)

private lemma summable_norm_mul_pow_of_ball {f : ℕ → ℂ} {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n => f n * z ^ n) (∑' n, f n * z ^ n)) :
    Summable (fun n => ‖f n‖ * s ^ n) := by
  obtain ⟨t, hst, htr⟩ := exists_between hsr
  have ht_pos : 0 < t := hs.trans_lt hst
  have ht_mem : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg ht_pos.le]
    exact htr
  obtain ⟨B, hB⟩ := (hf (t : ℂ) ht_mem).summable.tendsto_atTop_zero.norm.bddAbove_range
  have hB_nonneg : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, rfl⟩)
  have hgeom : Summable (fun n : ℕ => B * (s / t) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hs ht_pos.le) ((div_lt_one ht_pos).2 hst)).mul_left B
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs _)) (fun n => ?_) hgeom
  have hn_le : ‖f n‖ * t ^ n ≤ B := by
    have h1 := hB ⟨n, rfl⟩
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le] using h1
  calc ‖f n‖ * s ^ n
      = (‖f n‖ * t ^ n) * (s / t) ^ n := by rw [div_pow]; field_simp [ht_pos.ne']
    _ ≤ B * (s / t) ^ n := mul_le_mul_of_nonneg_right hn_le (pow_nonneg (div_nonneg hs ht_pos.le) _)

/-- Taylor coefficients of a holomorphic function `f` at `0`. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n f 0

/-- For `p, q` analytic on `Metric.ball 0 R` (`0 < R`), the Frobenius series with coefficients
`frobCoeff (taylorCoeff p) (taylorCoeff q) r₁` converges absolutely on `Metric.ball 0 R`. -/
theorem frobSeries_summable {p q : ℂ → ℂ} {R : ℝ} (_hR : 0 < R)
    (hp_an : AnalyticOnNhd ℂ p (Metric.ball 0 R))
    (hq_an : AnalyticOnNhd ℂ q (Metric.ball 0 R))
    {r₁ r₂ : ℂ} (hre : r₂.re ≤ r₁.re)
    (hfac : ∀ r, indicialPoly (p 0) (q 0) r = (r - r₁) * (r - r₂))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    Summable (fun n => ‖frobCoeff (taylorCoeff p) (taylorCoeff q) r₁ n‖ * ‖z‖ ^ n) := by
  have hz_norm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
  obtain ⟨r', hzr', hr'R⟩ := exists_between hz_norm
  have hr'_pos : 0 < r' := (norm_nonneg z).trans_lt hzr'
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 R) := hp_an.differentiableOn
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 R) := hq_an.differentiableOn
  have hp_taylor : ∀ w ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun n => taylorCoeff p n * w ^ n) (∑' n, taylorCoeff p n * w ^ n) := by
    intro w hw
    have H := Complex.hasSum_taylorSeries_on_ball hp_diff hw
    have H' : HasSum (fun n => taylorCoeff p n * w ^ n) (p w) := by
      convert H using 1
      ext n
      simp only [sub_zero, smul_eq_mul, taylorCoeff]
      ring
    rw [H'.tsum_eq]
    exact H'
  have hq_taylor : ∀ w ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun n => taylorCoeff q n * w ^ n) (∑' n, taylorCoeff q n * w ^ n) := by
    intro w hw
    have H := Complex.hasSum_taylorSeries_on_ball hq_diff hw
    have H' : HasSum (fun n => taylorCoeff q n * w ^ n) (q w) := by
      convert H using 1
      ext n
      simp only [sub_zero, smul_eq_mul, taylorCoeff]
      ring
    rw [H'.tsum_eq]
    exact H'
  have hp_summ := summable_norm_mul_pow_of_ball hr'_pos.le hr'R hp_taylor
  have hq_summ := summable_norm_mul_pow_of_ball hr'_pos.le hr'R hq_taylor
  obtain ⟨M₁, hM₁⟩ := hp_summ.tendsto_atTop_zero.bddAbove_range
  obtain ⟨M₂, hM₂⟩ := hq_summ.tendsto_atTop_zero.bddAbove_range
  let M : ℝ := max M₁ M₂
  have hM : 0 ≤ M := le_trans (mul_nonneg (norm_nonneg _) (pow_nonneg hr'_pos.le _))
    (le_trans (hM₁ ⟨0, rfl⟩) (le_max_left _ _))
  have hp_bnd : ∀ k, ‖taylorCoeff p k‖ ≤ M / r' ^ k := by
    intro k
    rw [le_div_iff₀ (pow_pos hr'_pos k)]
    exact (hM₁ ⟨k, rfl⟩).trans (le_max_left _ _)
  have hq_bnd : ∀ k, ‖taylorCoeff q k‖ ≤ M / r' ^ k := by
    intro k
    rw [le_div_iff₀ (pow_pos hr'_pos k)]
    exact (hM₂ ⟨k, rfl⟩).trans (le_max_right _ _)
  have hfac' : ∀ r, indicialPoly (taylorCoeff p 0) (taylorCoeff q 0) r = (r - r₁) * (r - r₂) := by
    simpa [taylorCoeff] using hfac
  exact frobSeries_summable_of_bound hre hfac' hM hr'_pos hp_bnd hq_bnd (norm_nonneg z) hzr'

end Convergence

section FuchsODE

/-- Analytic factor `u(z) = ∑' n, frobCoeff (taylorCoeff p) (taylorCoeff q) r₁ n * z^n`
of the Frobenius solution `y(z) = z ^ r₁ * u(z)`. -/
noncomputable def frobAnalyticFactor (p q : ℂ → ℂ) (r₁ : ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, frobCoeff (taylorCoeff p) (taylorCoeff q) r₁ n * z ^ n

@[simp] lemma frobAnalyticFactor_zero (p q : ℂ → ℂ) (r₁ : ℂ) :
    frobAnalyticFactor p q r₁ 0 = 1 := by
  rw [frobAnalyticFactor, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- Helper: differentiate a convergent power series `∑' n, a n * z ^ n` term-by-term on
`Metric.ball 0 R`. -/
private lemma hasDerivAt_powerSeries {a : ℕ → ℂ} {R : ℝ} (_hR : 0 < R)
    (hsumm : ∀ z ∈ Metric.ball (0 : ℂ) R, Summable (fun n => ‖a n‖ * ‖z‖ ^ n))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HasDerivAt (fun w => ∑' n : ℕ, a n * w ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * a (n + 1) * z ^ n) z := by
  have hz_norm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
  obtain ⟨s, hzs, hsR⟩ := exists_between hz_norm
  have hs_pos : 0 < s := (norm_nonneg z).trans_lt hzs
  obtain ⟨s', hss', hs'R⟩ := exists_between hsR
  have hs'_pos : 0 < s' := hs_pos.trans hss'
  have hs'_mem : (s' : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hs'_pos.le]
    exact hs'R
  have ha_s' := hsumm (s' : ℂ) hs'_mem
  rw [Complex.norm_of_nonneg hs'_pos.le] at ha_s'
  obtain ⟨B, hB⟩ := ha_s'.tendsto_atTop_zero.bddAbove_range
  have hB_nonneg : 0 ≤ B := (mul_nonneg (norm_nonneg _) (pow_nonneg hs'_pos.le _)).trans (hB ⟨0, rfl⟩)
  let r₀ : ℝ := s / s'
  have hr₀_pos : 0 < r₀ := div_pos hs_pos hs'_pos
  have hr₀_lt : r₀ < 1 := (div_lt_one hs'_pos).2 hss'
  let u_bnd : ℕ → ℝ := fun n => (B / s') * ((n + 1 : ℕ) : ℝ) * r₀ ^ n
  have hu_summ : Summable u_bnd := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) * r₀ ^ n) := by
      have h_id := summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_of_nonneg hr₀_pos.le]; exact hr₀_lt)
      have h0 := summable_geometric_of_lt_one hr₀_pos.le hr₀_lt
      simpa [pow_one, add_mul] using h_id.add h0
    simpa [u_bnd, mul_assoc] using h1.mul_left (B / s')
  have hderiv_ball : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) s,
      HasDerivAt (fun x => a n * x ^ n) (n * a n * w ^ (n - 1)) w := by
    intro n w _
    have h := (hasDerivAt_pow n w).const_mul (a n)
    convert h using 1
    ring
  have hbound : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) s,
      ‖(n : ℂ) * a n * w ^ (n - 1)‖ ≤ (if n = 0 then 0 else u_bnd (n - 1)) := by
    intro n w hw
    cases n with
    | zero => simp
    | succ m =>
      rw [Metric.mem_ball, dist_zero_right] at hw
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, u_bnd]
      have ha_m : ‖a (m + 1)‖ * s' ^ (m + 1) ≤ B := hB ⟨m + 1, rfl⟩
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      calc ((m + 1 : ℕ) : ℝ) * ‖a (m + 1)‖ * ‖w‖ ^ m
          ≤ ((m + 1 : ℕ) : ℝ) * ‖a (m + 1)‖ * s ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.le _) (by positivity)
        _ = (‖a (m + 1)‖ * s' ^ (m + 1)) * ((m + 1 : ℕ) : ℝ) * (s / s') ^ m / s' := by
              rw [div_pow, pow_succ]
              field_simp [hs'_pos.ne']
        _ ≤ B * ((m + 1 : ℕ) : ℝ) * r₀ ^ m / s' := by
              refine div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_m (by positivity))
                  (pow_nonneg hr₀_pos.le _)) hs'_pos.le
        _ = (B / s') * ((m + 1 : ℕ) : ℝ) * r₀ ^ m := by ring
  have h_summ_bound : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else u_bnd (n - 1)) := by
    rw [← summable_nat_add_iff 1]
    simpa using hu_summ
  have hderiv_raw := hasDerivAt_tsum_of_isPreconnected
    h_summ_bound Metric.isOpen_ball (convex_ball (0 : ℂ) s).isPreconnected
    hderiv_ball hbound (Metric.mem_ball_self hs_pos)
    (Summable.of_norm ((hsumm 0 (Metric.mem_ball_self _hR)).congr fun n => by
      cases n <;> simp))
    (Metric.mem_ball.2 (by simpa [dist_zero_right] using hzs) : z ∈ Metric.ball (0 : ℂ) s)
  have hderiv_shift : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * a (n + 1) * z ^ n) =
      ∑' n : ℕ, (n : ℂ) * a n * z ^ (n - 1) := by
    have hsumm_d : Summable (fun n : ℕ => (n : ℂ) * a n * z ^ (n - 1)) :=
      Summable.of_norm_bounded h_summ_bound
        fun n => hbound n z (Metric.mem_ball.2 (by simpa [dist_zero_right] using hzs))
    rw [hsumm_d.tsum_eq_zero_add]
    simp
  rw [hderiv_shift]
  exact hderiv_raw

/-- **Fuchs's regular factor ODE**: for `p, q` analytic on `Metric.ball 0 R` (`0 < R`) and `r₁`
the maximal-real-part indicial root, `u = frobAnalyticFactor p q r₁` is analytic on
`Metric.ball 0 R`, satisfies `u 0 = 1`, and solves the transformed ODE
`z^2 u''(z) + z (2 r₁ + p z) u'(z) + (r₁ (r₁ - 1) + r₁ p z + q z) u(z) = 0` on `Metric.ball 0 R`. -/
theorem fuchs_analytic_factor_ode {p q : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hp_an : AnalyticOnNhd ℂ p (Metric.ball 0 R))
    (hq_an : AnalyticOnNhd ℂ q (Metric.ball 0 R))
    {r₁ r₂ : ℂ} (hre : r₂.re ≤ r₁.re)
    (hfac : ∀ r, indicialPoly (p 0) (q 0) r = (r - r₁) * (r - r₂)) :
    let u := frobAnalyticFactor p q r₁
    AnalyticOnNhd ℂ u (Metric.ball 0 R) ∧
      u 0 = 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R,
        z ^ 2 * deriv (deriv u) z + z * (2 * r₁ + p z) * deriv u z +
          (r₁ * (r₁ - 1) + r₁ * p z + q z) * u z = 0 := by
  intro u
  have ha_summ : ∀ z ∈ Metric.ball (0 : ℂ) R,
      Summable (fun n => ‖frobCoeff (taylorCoeff p) (taylorCoeff q) r₁ n‖ * ‖z‖ ^ n) :=
    fun z hz => frobSeries_summable hR hp_an hq_an hre hfac hz
  have hu_deriv : ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasDerivAt u (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) *
        frobCoeff (taylorCoeff p) (taylorCoeff q) r₁ (n + 1) * z ^ n) z :=
    fun z hz => hasDerivAt_powerSeries hR ha_summ hz
  have hu_an : AnalyticOnNhd ℂ u (Metric.ball 0 R) :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (hu_deriv z hz).differentiableAt.differentiableWithinAt) Metric.isOpen_ball
  refine ⟨hu_an, frobAnalyticFactor_zero p q r₁, fun z hz => ?_⟩
  have hdu_summ : ∀ w ∈ Metric.ball (0 : ℂ) R,
      Summable (fun n => ‖((n + 1 : ℕ) : ℂ) *
        frobCoeff (taylorCoeff p) (taylorCoeff q) r₁ (n + 1)‖ * ‖w‖ ^ n) := by
    intro w hw
    have hw_norm : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    obtain ⟨s, hws, hsR⟩ := exists_between hw_norm
    have hs_pos : 0 < s := (norm_nonneg w).trans_lt hws
    have hs_mem : (s : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hs_pos.le]
      exact hsR
    have ha_s := ha_summ (s : ℂ) hs_mem
    rw [Complex.norm_of_nonneg hs_pos.le] at ha_s
    obtain ⟨B, hB⟩ := ha_s.tendsto_atTop_zero.bddAbove_range
    let ρ : ℝ := ‖w‖ / s
    have hρ_lt : ρ < 1 := (div_lt_one hs_pos).2 hws
    have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) * ρ ^ n) := by
      have h_id := summable_pow_mul_geometric_of_norm_lt_one (r := ρ) 1
        (by rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg w) hs_pos.le)]; exact hρ_lt)
      have h0 := summable_geometric_of_lt_one (div_nonneg (norm_nonneg w) hs_pos.le) hρ_lt
      simpa [pow_one, add_mul] using h_id.add h0
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h1.mul_left (B / s))
    have hn_le : ‖frobCoeff (taylorCoeff p) (taylorCoeff q) r₁ (n + 1)‖ * s ^ (n + 1) ≤ B :=
      hB ⟨n + 1, rfl⟩
    rw [norm_mul, Complex.norm_natCast]
    calc ((n + 1 : ℕ) : ℝ) * ‖frobCoeff (taylorCoeff p) (taylorCoeff q) r₁ (n + 1)‖ * ‖w‖ ^ n
        = (‖frobCoeff (taylorCoeff p) (taylorCoeff q) r₁ (n + 1)‖ * s ^ (n + 1)) *
            ((n : ℝ) + 1) * ρ ^ n / s := by
            rw [div_pow, pow_succ]
            push_cast
            field_simp [hs_pos.ne']
      _ ≤ B * ((n : ℝ) + 1) * ρ ^ n / s := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn_le (by positivity))
                (pow_nonneg (div_nonneg (norm_nonneg w) hs_pos.le) _)) hs_pos.le
      _ = (B / s) * (((n : ℝ) + 1) * ρ ^ n) := by ring
  have hdu_eq : Set.EqOn (deriv u) (fun w => ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) *
      frobCoeff (taylorCoeff p) (taylorCoeff q) r₁ (n + 1) * w ^ n) (Metric.ball 0 R) :=
    fun w hw => (hu_deriv w hw).deriv
  have hd2u_has := (hasDerivAt_powerSeries hR hdu_summ hz).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hdu_eq)
  have hdu_val : deriv u z = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) *
      frobCoeff (taylorCoeff p) (taylorCoeff q) r₁ (n + 1) * z ^ n := hdu_eq hz
  have hd2u_val : deriv (deriv u) z = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (((n + 1 + 1 : ℕ) : ℂ) *
      frobCoeff (taylorCoeff p) (taylorCoeff q) r₁ (n + 1 + 1)) * z ^ n := hd2u_has.deriv
  let a := frobCoeff (taylorCoeff p) (taylorCoeff q) r₁
  have hz_norm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hp_taylor : HasSum (fun n => taylorCoeff p n * z ^ n) (p z) := by
    convert Complex.hasSum_taylorSeries_on_ball hp_an.differentiableOn hz using 1
    ext n; simp only [sub_zero, smul_eq_mul, taylorCoeff]; ring
  have hq_taylor : HasSum (fun n => taylorCoeff q n * z ^ n) (q z) := by
    convert Complex.hasSum_taylorSeries_on_ball hq_an.differentiableOn hz using 1
    ext n; simp only [sub_zero, smul_eq_mul, taylorCoeff]; ring
  have hp_norm_summ : Summable (fun n => ‖taylorCoeff p n * z ^ n‖) := by
    simpa [norm_mul, norm_pow] using summable_norm_mul_pow_of_ball (norm_nonneg z) hz_norm
      fun w hw => by
        have H := Complex.hasSum_taylorSeries_on_ball hp_an.differentiableOn hw
        have H' : HasSum (fun n => taylorCoeff p n * w ^ n) (p w) := by
          convert H using 1; ext n; simp only [sub_zero, smul_eq_mul, taylorCoeff]; ring
        rw [H'.tsum_eq]; exact H'
  have hq_norm_summ : Summable (fun n => ‖taylorCoeff q n * z ^ n‖) := by
    simpa [norm_mul, norm_pow] using summable_norm_mul_pow_of_ball (norm_nonneg z) hz_norm
      fun w hw => by
        have H := Complex.hasSum_taylorSeries_on_ball hq_an.differentiableOn hw
        have H' : HasSum (fun n => taylorCoeff q n * w ^ n) (q w) := by
          convert H using 1; ext n; simp only [sub_zero, smul_eq_mul, taylorCoeff]; ring
        rw [H'.tsum_eq]; exact H'
  have ha_has : HasSum (fun n : ℕ => a n * z ^ n) (u z) :=
    (Summable.of_norm (by simpa [norm_mul, norm_pow] using ha_summ z hz)).hasSum
  have ha_norm_summ : Summable (fun n : ℕ => ‖a n * z ^ n‖) := by
    simpa [norm_mul, norm_pow] using ha_summ z hz
  have hda_has : HasSum (fun n : ℕ => (n : ℂ) * a n * z ^ n) (z * deriv u z) := by
    have h1 : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * a (n + 1) * z ^ (n + 1)) (z * deriv u z) := by
      have h_raw : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * a (n + 1) * z ^ n) (deriv u z) := by
        rw [hdu_val]
        exact (Summable.of_norm (by simpa [norm_mul, norm_pow] using hdu_summ z hz)).hasSum
      simpa [pow_succ', mul_assoc, mul_left_comm] using h_raw.mul_left z
    rw [← hasSum_nat_add_iff' 1]
    simpa using h1
  have hda_norm_summ : Summable (fun n : ℕ => ‖(n : ℂ) * a n * z ^ n‖) := by
    rw [← summable_nat_add_iff 1]
    have h1 := (hdu_summ z hz).mul_right ‖z‖
    refine h1.congr fun n => ?_
    simp only [norm_mul, Complex.norm_natCast, norm_pow, pow_succ']
    ring
  have hd2a_has : HasSum (fun n : ℕ => (n : ℂ) * ((n : ℂ) - 1) * a n * z ^ n) (z ^ 2 * deriv (deriv u) z) := by
    have h_raw : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * (((n + 1 + 1 : ℕ) : ℂ) * a (n + 1 + 1)) * z ^ n)
        (deriv (deriv u) z) := by
      rw [hd2u_val]
      have hd2_summ : Summable (fun n => ‖((n + 1 : ℕ) : ℂ) * (((n + 1 + 1 : ℕ) : ℂ) * a (n + 1 + 1))‖ * ‖z‖ ^ n) := by
        have hz_norm' : ‖z‖ < R := hz_norm
        obtain ⟨s, hzs, hsR⟩ := exists_between hz_norm'
        have hs_pos : 0 < s := (norm_nonneg z).trans_lt hzs
        have hs_mem : (s : ℂ) ∈ Metric.ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hs_pos.le]
          exact hsR
        have ha_s := ha_summ (s : ℂ) hs_mem
        rw [Complex.norm_of_nonneg hs_pos.le] at ha_s
        obtain ⟨B, hB⟩ := ha_s.tendsto_atTop_zero.bddAbove_range
        let ρ : ℝ := ‖z‖ / s
        have hρ_lt : ρ < 1 := (div_lt_one hs_pos).2 hzs
        have h1 : Summable (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * ρ ^ n) := by
          have h_id2 := summable_pow_mul_geometric_of_norm_lt_one (r := ρ) 2
            (by rw [Real.norm_of_nonneg (by positivity)]; exact hρ_lt)
          have h_id1 := summable_pow_mul_geometric_of_norm_lt_one (r := ρ) 1
            (by rw [Real.norm_of_nonneg (by positivity)]; exact hρ_lt)
          have h0 := summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hs_pos.le) hρ_lt
          have hcomb := (h_id2.add (h_id1.mul_left 3)).add (h0.mul_left 2)
          refine hcomb.congr fun n => ?_
          dsimp only [ρ]
          ring
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h1.mul_left (B / s ^ 2))
        have hn_le : ‖a (n + 2)‖ * s ^ (n + 2) ≤ B := hB ⟨n + 2, rfl⟩
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        calc ((n + 1 : ℕ) : ℝ) * (((n + 1 + 1 : ℕ) : ℝ) * ‖a (n + 1 + 1)‖) * ‖z‖ ^ n
            = (‖a (n + 2)‖ * s ^ (n + 2)) * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * ρ ^ n / s ^ 2 := by
                rw [div_pow, show n + 1 + 1 = n + 2 by rfl, pow_add]
                push_cast
                field_simp [hs_pos.ne']
          _ ≤ B * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * ρ ^ n / s ^ 2 := by
                refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hn_le (by positivity)) (pow_nonneg (div_nonneg (norm_nonneg z) hs_pos.le) _))
                  (by positivity)
          _ = (B / s ^ 2) * (((n : ℝ) + 2) * ((n : ℝ) + 1) * ρ ^ n) := by ring
      exact (Summable.of_norm (by simpa [norm_mul, norm_pow] using hd2_summ)).hasSum
    have h1 : HasSum (fun n : ℕ => ((n + 2 : ℕ) : ℂ) * (((n + 2 : ℕ) : ℂ) - 1) * a (n + 2) * z ^ (n + 2))
        (z ^ 2 * deriv (deriv u) z) := by
      have h_mul := h_raw.mul_left (z ^ 2)
      refine h_mul.congr_fun fun n => ?_
      push_cast
      rw [pow_add]
      ring
    rw [← hasSum_nat_add_iff' 2,
      show ∑ i ∈ Finset.range 2, (i : ℂ) * ((i : ℂ) - 1) * a i * z ^ i = 0 by
        simp [Finset.sum_range_succ], sub_zero]
    refine h1.congr_fun fun n => ?_
    ring
  -- Cauchy products for `p(z) * (z u'(z))`, `p(z) * u(z)`, `q(z) * u(z)`
  have hp_du : HasSum (fun n => ∑ kl ∈ Finset.antidiagonal n,
      (taylorCoeff p kl.1 * z ^ kl.1) * ((kl.2 : ℂ) * a kl.2 * z ^ kl.2)) (p z * (z * deriv u z)) := by
    have hs := (summable_sum_mul_antidiagonal_of_summable_norm'
      hp_norm_summ hp_taylor.summable hda_norm_summ hda_has.summable).hasSum
    rwa [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp_norm_summ hda_norm_summ,
      hp_taylor.tsum_eq, hda_has.tsum_eq] at hs
  have hp_u : HasSum (fun n => ∑ kl ∈ Finset.antidiagonal n,
      (taylorCoeff p kl.1 * z ^ kl.1) * (a kl.2 * z ^ kl.2)) (p z * u z) := by
    have hs := (summable_sum_mul_antidiagonal_of_summable_norm'
      hp_norm_summ hp_taylor.summable ha_norm_summ ha_has.summable).hasSum
    rwa [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp_norm_summ ha_norm_summ,
      hp_taylor.tsum_eq, ha_has.tsum_eq] at hs
  have hq_u : HasSum (fun n => ∑ kl ∈ Finset.antidiagonal n,
      (taylorCoeff q kl.1 * z ^ kl.1) * (a kl.2 * z ^ kl.2)) (q z * u z) := by
    have hs := (summable_sum_mul_antidiagonal_of_summable_norm'
      hq_norm_summ hq_taylor.summable ha_norm_summ ha_has.summable).hasSum
    rwa [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hq_norm_summ ha_norm_summ,
      hq_taylor.tsum_eq, ha_has.tsum_eq] at hs
  have h_total : HasSum (fun n : ℕ =>
      ((r₁ + n) * (r₁ + n - 1) * a n +
        ∑ k ∈ Finset.range (n + 1),
          ((r₁ + k) * taylorCoeff p (n - k) + taylorCoeff q (n - k)) * a k) * z ^ n)
      (z ^ 2 * deriv (deriv u) z + z * (2 * r₁ + p z) * deriv u z +
        (r₁ * (r₁ - 1) + r₁ * p z + q z) * u z) := by
    have h_lhs := (((hd2a_has.add ((hda_has.mul_left (2 * r₁)))).add
      (ha_has.mul_left (r₁ * (r₁ - 1)))).add (hp_du.add (hp_u.mul_left r₁))).add hq_u
    have h_sum_eq : (z ^ 2 * deriv (deriv u) z + 2 * r₁ * (z * deriv u z) + r₁ * (r₁ - 1) * u z +
        (p z * (z * deriv u z) + r₁ * (p z * u z))) + q z * u z =
        z ^ 2 * deriv (deriv u) z + z * (2 * r₁ + p z) * deriv u z +
          (r₁ * (r₁ - 1) + r₁ * p z + q z) * u z := by ring
    rw [h_sum_eq] at h_lhs
    refine h_lhs.congr_fun fun n => ?_
    have h_ant (g₁ g₂ : ℕ → ℂ) :
        ∑ x ∈ Finset.range (n + 1), g₁ x * z ^ x * (g₂ (n - x) * z ^ (n - x)) =
        (∑ k ∈ Finset.range (n + 1), g₁ (n - k) * g₂ k) * z ^ n := by
      rw [← Finset.sum_range_reflect (fun k => g₁ (n - k) * g₂ k) (n + 1)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      simp only [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.le_of_lt_succ hx)]
      rw [mul_assoc, mul_left_comm (z ^ x), ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hx)]
      ring
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    rw [h_ant (taylorCoeff p) (fun k => (k : ℂ) * a k),
        h_ant (taylorCoeff p) a,
        h_ant (taylorCoeff q) a]
    have h_fac_z : (n : ℂ) * ((n : ℂ) - 1) * a n * z ^ n + 2 * r₁ * ((n : ℂ) * a n * z ^ n) +
        r₁ * (r₁ - 1) * (a n * z ^ n) +
        ((∑ k ∈ Finset.range (n + 1), taylorCoeff p (n - k) * ((k : ℂ) * a k)) * z ^ n +
          r₁ * ((∑ k ∈ Finset.range (n + 1), taylorCoeff p (n - k) * a k) * z ^ n)) +
        (∑ k ∈ Finset.range (n + 1), taylorCoeff q (n - k) * a k) * z ^ n =
        ((r₁ + n) * (r₁ + n - 1) * a n +
          ∑ k ∈ Finset.range (n + 1),
            ((r₁ + k) * taylorCoeff p (n - k) + taylorCoeff q (n - k)) * a k) * z ^ n := by
      have h_sum_eq' : ∑ k ∈ Finset.range (n + 1),
            ((r₁ + k) * taylorCoeff p (n - k) + taylorCoeff q (n - k)) * a k =
          (∑ k ∈ Finset.range (n + 1), taylorCoeff p (n - k) * ((k : ℂ) * a k)) +
            r₁ * (∑ k ∈ Finset.range (n + 1), taylorCoeff p (n - k) * a k) +
            ∑ k ∈ Finset.range (n + 1), taylorCoeff q (n - k) * a k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [h_sum_eq']
      ring
    exact h_fac_z.symm
  have h_zero : HasSum (fun _ : ℕ => (0 : ℂ))
      (z ^ 2 * deriv (deriv u) z + z * (2 * r₁ + p z) * deriv u z +
        (r₁ * (r₁ - 1) + r₁ * p z + q z) * u z) := by
    refine h_total.congr_fun fun n => ?_
    have hr₁ : indicialPoly (taylorCoeff p 0) (taylorCoeff q 0) r₁ = 0 := by
      have hp0 : taylorCoeff p 0 = p 0 := by simp [taylorCoeff]
      have hq0 : taylorCoeff q 0 = q 0 := by simp [taylorCoeff]
      rw [hp0, hq0, hfac r₁, sub_self, zero_mul]
    have hfac' : ∀ r, indicialPoly (taylorCoeff p 0) (taylorCoeff q 0) r = (r - r₁) * (r - r₂) := by
      have hp0 : taylorCoeff p 0 = p 0 := by simp [taylorCoeff]
      have hq0 : taylorCoeff q 0 = q 0 := by simp [taylorCoeff]
      rw [hp0, hq0]
      exact hfac
    rw [frobCoeff_rec_eq_zero hre hfac' hr₁ n, zero_mul]
  exact h_zero.unique hasSum_zero

/-- **Fuchs's theorem**: for any functions `p, q : ℂ → ℂ` analytic on `Metric.ball 0 R` (`0 < R`),
there exist indicial roots `r₁, r₂` with `r₂.re ≤ r₁.re` and an analytic function
`u = frobAnalyticFactor p q r₁` on `Metric.ball 0 R` with `u 0 = 1` such that
`y z := z ^ r₁ * u z` is analytic on `Metric.ball 0 R ∩ Complex.slitPlane` and satisfies the
second-order Fuchsian ODE `z^2 * y''(z) + z * p(z) * y'(z) + q(z) * y(z) = 0`. -/
theorem fuchs_theorem {p q : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hp_an : AnalyticOnNhd ℂ p (Metric.ball 0 R))
    (hq_an : AnalyticOnNhd ℂ q (Metric.ball 0 R)) :
    ∃ r₁ : ℂ, ∃ u : ℂ → ℂ,
      indicialPoly (p 0) (q 0) r₁ = 0 ∧
      AnalyticOnNhd ℂ u (Metric.ball 0 R) ∧
      u 0 = 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R ∩ Complex.slitPlane,
        let y : ℂ → ℂ := fun w => w ^ r₁ * u w
        z ^ 2 * deriv (deriv y) z + z * p z * deriv y z + q z * y z = 0) := by
  obtain ⟨r₁, r₂, hre, hfac⟩ := exists_max_indicial_root (p 0) (q 0)
  obtain ⟨hu_an, hu0, hu_ode⟩ := fuchs_analytic_factor_ode hR hp_an hq_an hre hfac
  refine ⟨r₁, frobAnalyticFactor p q r₁, ?_, hu_an, hu0, fun z ⟨hz_ball, hz_slit⟩ => ?_⟩
  · rw [hfac r₁, sub_self, zero_mul]
  · let u := frobAnalyticFactor p q r₁
    intro y
    have h_open : IsOpen (Metric.ball (0 : ℂ) R ∩ Complex.slitPlane) :=
      Metric.isOpen_ball.inter Complex.isOpen_slitPlane
    have hz_mem : z ∈ Metric.ball (0 : ℂ) R ∩ Complex.slitPlane := ⟨hz_ball, hz_slit⟩
    have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
    have hy_deriv : ∀ w ∈ Metric.ball (0 : ℂ) R ∩ Complex.slitPlane,
        HasDerivAt y (r₁ * w ^ (r₁ - 1) * u w + w ^ r₁ * deriv u w) w := by
      intro w ⟨hw_ball, hw_slit⟩
      have hw_cpow : HasDerivAt (fun x : ℂ => x ^ r₁) (r₁ * w ^ (r₁ - 1)) w :=
        (Complex.hasStrictDerivAt_cpow_const hw_slit).hasDerivAt
      have hw_u : HasDerivAt u (deriv u w) w := (hu_an w hw_ball).differentiableAt.hasDerivAt
      convert hw_cpow.mul hw_u using 1
    have hy_deriv_eq : Set.EqOn (deriv y)
        (fun w => r₁ * w ^ (r₁ - 1) * u w + w ^ r₁ * deriv u w)
        (Metric.ball (0 : ℂ) R ∩ Complex.slitPlane) :=
      fun w hw => (hy_deriv w hw).deriv
    have h_cpow2 : HasDerivAt (fun w : ℂ => w ^ (r₁ - 1)) ((r₁ - 1) * z ^ (r₁ - 1 - 1)) z :=
      (Complex.hasStrictDerivAt_cpow_const hz_slit).hasDerivAt
    have h_cpow1 : HasDerivAt (fun w : ℂ => w ^ r₁) (r₁ * z ^ (r₁ - 1)) z :=
      (Complex.hasStrictDerivAt_cpow_const hz_slit).hasDerivAt
    have h_u1 : HasDerivAt u (deriv u z) z := (hu_an z hz_ball).differentiableAt.hasDerivAt
    have h_u2 : HasDerivAt (deriv u) (deriv (deriv u) z) z := by
      have hdu_an : AnalyticOnNhd ℂ (deriv u) (Metric.ball 0 R) := hu_an.deriv
      exact (hdu_an z hz_ball).differentiableAt.hasDerivAt
    have hy2_has : HasDerivAt (fun w => r₁ * w ^ (r₁ - 1) * u w + w ^ r₁ * deriv u w)
        ((r₁ * ((r₁ - 1) * z ^ (r₁ - 1 - 1)) * u z + r₁ * z ^ (r₁ - 1) * deriv u z) +
          (r₁ * z ^ (r₁ - 1) * deriv u z + z ^ r₁ * deriv (deriv u) z)) z :=
      ((h_cpow2.const_mul r₁).mul h_u1).add (h_cpow1.mul h_u2)
    have hy2_val : deriv (deriv y) z =
        (r₁ * ((r₁ - 1) * z ^ (r₁ - 1 - 1)) * u z + r₁ * z ^ (r₁ - 1) * deriv u z) +
          (r₁ * z ^ (r₁ - 1) * deriv u z + z ^ r₁ * deriv (deriv u) z) :=
      (hy2_has.congr_of_eventuallyEq (Filter.eventually_of_mem (h_open.mem_nhds hz_mem) hy_deriv_eq)).deriv
    have hy1_val : deriv y z = r₁ * z ^ (r₁ - 1) * u z + z ^ r₁ * deriv u z := hy_deriv_eq hz_mem
    have hpow1 : z * z ^ (r₁ - 1) = z ^ r₁ := by
      calc z * z ^ (r₁ - 1) = z ^ (1 : ℂ) * z ^ (r₁ - 1) := by rw [Complex.cpow_one]
        _ = z ^ (1 + (r₁ - 1)) := (Complex.cpow_add _ _ hz_ne).symm
        _ = z ^ r₁ := by ring_nf
    have hpow2 : z ^ 2 * z ^ (r₁ - 1 - 1) = z ^ r₁ := by
      calc z ^ 2 * z ^ (r₁ - 1 - 1) = z ^ (2 : ℂ) * z ^ (r₁ - 2) := by
            rw [Complex.cpow_ofNat]; ring_nf
        _ = z ^ (2 + (r₁ - 2)) := (Complex.cpow_add _ _ hz_ne).symm
        _ = z ^ r₁ := by ring_nf
    rw [hy2_val, hy1_val]
    have h_alg : z ^ 2 * ((r₁ * ((r₁ - 1) * z ^ (r₁ - 1 - 1)) * u z + r₁ * z ^ (r₁ - 1) * deriv u z) +
          (r₁ * z ^ (r₁ - 1) * deriv u z + z ^ r₁ * deriv (deriv u) z)) +
        z * p z * (r₁ * z ^ (r₁ - 1) * u z + z ^ r₁ * deriv u z) +
        q z * (z ^ r₁ * u z) =
        z ^ r₁ * (z ^ 2 * deriv (deriv u) z + z * (2 * r₁ + p z) * deriv u z +
          (r₁ * (r₁ - 1) + r₁ * p z + q z) * u z) := by
      calc z ^ 2 * ((r₁ * ((r₁ - 1) * z ^ (r₁ - 1 - 1)) * u z + r₁ * z ^ (r₁ - 1) * deriv u z) +
              (r₁ * z ^ (r₁ - 1) * deriv u z + z ^ r₁ * deriv (deriv u) z)) +
            z * p z * (r₁ * z ^ (r₁ - 1) * u z + z ^ r₁ * deriv u z) +
            q z * (z ^ r₁ * u z)
          = r₁ * (r₁ - 1) * (z ^ 2 * z ^ (r₁ - 1 - 1)) * u z +
              2 * r₁ * z * (z * z ^ (r₁ - 1)) * deriv u z +
              z ^ r₁ * z ^ 2 * deriv (deriv u) z +
              r₁ * p z * (z * z ^ (r₁ - 1)) * u z +
              z ^ r₁ * z * p z * deriv u z +
              z ^ r₁ * q z * u z := by ring
        _ = r₁ * (r₁ - 1) * z ^ r₁ * u z + 2 * r₁ * z * z ^ r₁ * deriv u z +
              z ^ r₁ * z ^ 2 * deriv (deriv u) z + r₁ * p z * z ^ r₁ * u z +
              z ^ r₁ * z * p z * deriv u z + z ^ r₁ * q z * u z := by
            rw [hpow1, hpow2]
        _ = z ^ r₁ * (z ^ 2 * deriv (deriv u) z + z * (2 * r₁ + p z) * deriv u z +
              (r₁ * (r₁ - 1) + r₁ * p z + q z) * u z) := by ring
    rw [h_alg, hu_ode z hz_ball, mul_zero]

end FuchsODE

end FuchsTheorem
