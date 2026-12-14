module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Grunsky's Theorem and Gronwall's Area Theorem

This file formalizes **Gronwall's Area Theorem** and **Grunsky's Inequality** in complex analysis:

1. **Fourier orthogonality & signed area** (`integral_exp_int_mul_I`, `signedArea`):
   for a `C¹` closed curve `γ : ℝ → ℂ` on `[0, 2π]`, `signedArea γ = (1 / 2) ∫_0^{2π} Im(conj(γ(θ)) γ'(θ)) dθ`.
2. **Laurent area identity & area principle** (`laurent_signedArea_eq`, `area_principle_tsum_le`):
   for a Laurent series `F(z) = ∑_{m=1}^N a_m z^m + ∑_{k=1}^∞ b_k z^{-k}` converging on `|z| > 1`,
   the signed area enclosed by `θ ↦ F(r e^{iθ})` (`r > 1`) equals
   `π (∑_{m=1}^N m |a_m|^2 r^{2m} - ∑_{k=1}^∞ k |b_k|^2 r^{-2k})`.
   Whenever the enclosed signed area is nonnegative for all `r > 1`, taking `r → 1⁺` yields
   `∑_{k=1}^∞ k |b_k|^2 ≤ ∑_{m=1}^N m |a_m|^2`.
3. **Gronwall's Area Theorem** (`gronwall_area_identity`, `gronwall_area_theorem`):
   specializing `N = 1, a_1 = 1` for `g(z) = z + ∑_{k=1}^∞ b_k z^{-k}` gives
   `∑_{k=1}^∞ k |b_k|^2 ≤ 1`.
4. **Grunsky's Inequality** (`grunsky_area_identity`, `grunsky_inequality`,
   `grunsky_bilinear_inequality`, `gronwall_from_grunsky`):
   specializing `a_m = λ_m / m` and `b_k = ∑_{m=1}^N c_{km} λ_m` (from Faber polynomial
   expansions) gives `∑_{k=1}^∞ k |∑_{m=1}^N c_{km} λ_m|^2 ≤ ∑_{m=1}^N (1 / m) |λ_m|^2`
   and its Cauchy-Schwarz bilinear form.
-/

public section

namespace GrunskyTheorem

open Complex Real MeasureTheory Filter Topology

section FourierArea

/-- For any integer `n : ℤ`, `∫ θ in 0..2π, exp (I * n * θ) = if n = 0 then 2π else 0`. -/
lemma integral_exp_int_mul_I (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn
    simp [intervalIntegral.integral_const]
  · have h_coeff : Complex.I * (n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) / (Complex.I * (n : ℂ))
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h_lin : HasDerivAt (fun t : ℝ => Complex.I * (n : ℂ) * (t : ℂ))
          (Complex.I * (n : ℂ)) θ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * (n : ℂ)))
      have h_exp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))
          (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (Complex.I * (n : ℂ))) θ :=
        (Complex.hasDerivAt_exp _).comp θ h_lin
      simpa [F, mul_div_cancel_right₀ _ h_coeff] using h_exp.div_const (Complex.I * (n : ℂ))
    have h_cont : Continuous (fun θ : ℝ => Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) := by
      continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (h_cont.intervalIntegrable 0 (2 * Real.pi))]
    have h2pi : Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have h_eq : Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h_eq, Complex.exp_int_mul_two_pi_mul_I]
    dsimp only [F]
    rw [h2pi]
    simp

lemma conj_exp_int_mul_I (n : ℤ) (θ : ℝ) :
    star (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) =
      Complex.exp (Complex.I * (-n : ℤ) * (θ : ℂ)) := by
  change starRingEnd ℂ (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal, Int.cast_neg]
  ring

lemma integral_exp_int_mul_conj_exp_int (n m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        star (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
      if n = m then (2 * Real.pi : ℂ) else 0 := by
  have h_eq : ∀ θ : ℝ,
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        star (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
      Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    rw [conj_exp_int_mul_I m θ, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h_eq, integral_exp_int_mul_I, sub_eq_zero]

/-- The signed area enclosed by a curve `γ : ℝ → ℂ` parameterized on `[0, 2π]`, defined by
Green's theorem as `(1 / 2) ∫_0^{2π} Im(conj(γ(θ)) γ'(θ)) dθ`. -/
@[expose]
noncomputable def signedArea (γ : ℝ → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (star (γ θ) * deriv γ θ).im

end FourierArea

section LaurentArea

private lemma deriv_exp_int_mul_I (n : ℤ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))
      (Complex.I * (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) θ := by
  have h_lin : HasDerivAt (fun t : ℝ => Complex.I * (n : ℂ) * (t : ℂ))
      (Complex.I * (n : ℂ)) θ := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (n : ℂ))
    simpa [Complex.ofRealCLM_apply] using h1
  exact ((Complex.hasDerivAt_exp _).comp θ h_lin).congr_deriv (mul_comm _ _)

private lemma norm_exp_int_mul_I (n : ℤ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
  have h_eq : Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h_eq, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_int_succ_mul_I (k : ℕ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * -((k + 1 : ℤ) : ℂ) * (θ : ℂ))‖ = 1 := by
  have h : Complex.I * -((k + 1 : ℤ) : ℂ) * (θ : ℂ) =
      (((-(k + 1 : ℝ) * θ : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_neg_int_succ_cast (k : ℕ) :
    ‖-((k + 1 : ℤ) : ℂ)‖ = (k + 1 : ℝ) := by
  rw [norm_neg, Complex.norm_intCast]
  push_cast
  rw [abs_of_pos (by positivity)]

private lemma intervalIntegral_tsum_of_continuous_norm_le {f : ℕ → ℝ → ℂ} {u : ℕ → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hu : Summable u)
    (hf_le : ∀ k θ, ‖f k θ‖ ≤ u k) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, f k θ =
      ∑' k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), f k θ := by
  let fc : ℕ → C(ℝ, ℂ) := fun k => ⟨f k, hf_cont k⟩
  have h_sum : Summable fun k : ℕ =>
      ‖(fc k).restrict (⟨Set.uIcc (0 : ℝ) (2 * Real.pi), isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hu
    rw [ContinuousMap.norm_le _ (le_trans (norm_nonneg _) (hf_le k 0))]
    intro ⟨θ, _⟩
    exact hf_le k θ
  exact (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm h_sum).symm

private lemma laurent_piece11 (N : ℕ) (a : ℕ → ℂ) (r : ℝ) :
    let A : ℕ → ℂ := fun m => a (m + 1) * (r : ℂ) ^ (m + 1)
    let g_pos : ℝ → ℂ := fun θ =>
      ∑ m ∈ Finset.range N, A m * Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ))
    let d_pos : ℝ → ℂ := fun θ =>
      ∑ m ∈ Finset.range N,
        (Complex.I * ((m + 1 : ℤ) : ℂ) * A m) *
          Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ))
    ∫ θ in (0 : ℝ)..(2 * Real.pi), star (g_pos θ) * d_pos θ =
      (2 * Real.pi : ℂ) * Complex.I *
        ∑ m ∈ Finset.range N, ((m + 1 : ℂ) * (‖a (m + 1)‖ ^ 2 : ℂ) * (r ^ (2 * (m + 1)) : ℂ)) := by
  intro A g_pos d_pos
  have h_eq11 : ∀ θ : ℝ, star (g_pos θ) * d_pos θ =
      ∑ m₁ ∈ Finset.range N, ∑ m₂ ∈ Finset.range N,
        (star (A m₁) * (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * A m₂)) *
          (Complex.exp (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * (θ : ℂ)) *
            star (Complex.exp (Complex.I * ((m₁ + 1 : ℤ) : ℂ) * (θ : ℂ)))) := by
    intro θ
    dsimp only [g_pos, d_pos]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [star_mul']
    ring
  have h_eq11_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), star (g_pos θ) * d_pos θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ m₁ ∈ Finset.range N, ∑ m₂ ∈ Finset.range N,
          (star (A m₁) * (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * A m₂)) *
            (Complex.exp (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * (θ : ℂ)) *
              star (Complex.exp (Complex.I * ((m₁ + 1 : ℤ) : ℂ) * (θ : ℂ)))) :=
    intervalIntegral.integral_congr fun θ _ => h_eq11 θ
  rw [h_eq11_int, intervalIntegral.integral_finsetSum fun m₁ _ =>
    (Continuous.intervalIntegrable (by continuity) _ _)]
  have h_swap : ∀ m₁ ∈ Finset.range N,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ m₂ ∈ Finset.range N,
        (star (A m₁) * (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * A m₂)) *
          (Complex.exp (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * (θ : ℂ)) *
            star (Complex.exp (Complex.I * ((m₁ + 1 : ℤ) : ℂ) * (θ : ℂ))))) =
      ∑ m₂ ∈ Finset.range N, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (star (A m₁) * (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * A m₂)) *
          (Complex.exp (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * (θ : ℂ)) *
            star (Complex.exp (Complex.I * ((m₁ + 1 : ℤ) : ℂ) * (θ : ℂ)))) := fun m₁ _ =>
    intervalIntegral.integral_finsetSum fun m₂ _ =>
      (Continuous.intervalIntegrable (by continuity) _ _)
  rw [Finset.sum_congr rfl h_swap]
  have h_term_sum : ∀ m₁ ∈ Finset.range N,
      (∑ m₂ ∈ Finset.range N,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (star (A m₁) * (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * A m₂)) *
            (Complex.exp (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * (θ : ℂ)) *
              star (Complex.exp (Complex.I * ((m₁ + 1 : ℤ) : ℂ) * (θ : ℂ))))) =
      (2 * Real.pi : ℂ) * Complex.I *
        ((m₁ + 1 : ℂ) * (‖a (m₁ + 1)‖ ^ 2 : ℂ) * (r ^ (2 * (m₁ + 1)) : ℂ)) := by
    intro m₁ hm₁
    have h_term : ∀ m₂ ∈ Finset.range N,
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (star (A m₁) * (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * A m₂)) *
            (Complex.exp (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * (θ : ℂ)) *
              star (Complex.exp (Complex.I * ((m₁ + 1 : ℤ) : ℂ) * (θ : ℂ))))) =
        star (A m₁) * (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * A m₂) *
          (if (m₂ + 1 : ℤ) = (m₁ + 1 : ℤ) then (2 * Real.pi : ℂ) else 0) := by
      intro m₂ _
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_conj_exp_int]
    rw [Finset.sum_congr rfl h_term]
    have h_if : ∀ m₂ : ℕ, ((m₂ + 1 : ℤ) = (m₁ + 1 : ℤ)) ↔ m₂ = m₁ := by omega
    have h_sum_ite :
        (∑ m₂ ∈ Finset.range N,
          star (A m₁) * (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * A m₂) *
            (if (m₂ + 1 : ℤ) = (m₁ + 1 : ℤ) then (2 * Real.pi : ℂ) else 0)) =
        ∑ m₂ ∈ Finset.range N,
          if m₂ = m₁ then star (A m₁) * (Complex.I * ((m₂ + 1 : ℤ) : ℂ) * A m₂) * (2 * Real.pi : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      simp only [h_if m₂]
      split_ifs <;> ring
    rw [h_sum_ite, Finset.sum_ite_eq' (Finset.range N) m₁]
    simp [hm₁]
    dsimp only [A]
    rw [map_mul, map_pow, Complex.conj_ofReal]
    have hr_sq : (r : ℂ) ^ (m₁ + 1) * (r : ℂ) ^ (m₁ + 1) = (r : ℂ) ^ (2 * (m₁ + 1)) := by
      rw [← pow_add, two_mul]
    calc (starRingEnd ℂ) (a (m₁ + 1)) * (r : ℂ) ^ (m₁ + 1) *
          (Complex.I * ((m₁ + 1 : ℂ)) * (a (m₁ + 1) * (r : ℂ) ^ (m₁ + 1))) * (2 * Real.pi : ℂ)
        = (2 * Real.pi : ℂ) * Complex.I * ((m₁ + 1 : ℂ) * (a (m₁ + 1) * (starRingEnd ℂ) (a (m₁ + 1))) *
            ((r : ℂ) ^ (m₁ + 1) * (r : ℂ) ^ (m₁ + 1))) := by ring
      _ = (2 * Real.pi : ℂ) * Complex.I *
            ((m₁ + 1 : ℂ) * (‖a (m₁ + 1)‖ ^ 2 : ℂ) * (r ^ (2 * (m₁ + 1)) : ℂ)) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hr_sq]
          push_cast; ring
  rw [Finset.sum_congr rfl h_term_sum, ← Finset.mul_sum]

set_option maxHeartbeats 400000 in
private lemma laurent_piece12 (N : ℕ) (A B : ℕ → ℂ)
    (h_summ_kB : Summable (fun k : ℕ => (k + 1 : ℝ) * ‖B k‖)) :
    let g_pos : ℝ → ℂ := fun θ =>
      ∑ m ∈ Finset.range N, A m * Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ))
    let d_neg : ℝ → ℂ := fun θ =>
      ∑' k : ℕ,
        (Complex.I * (-(k + 1 : ℤ) : ℂ) * B k) *
          Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))
    ∫ θ in (0 : ℝ)..(2 * Real.pi), star (g_pos θ) * d_neg θ = 0 := by
  intro g_pos d_neg
  have h_eq12 : ∀ θ : ℝ, star (g_pos θ) * d_neg θ =
      ∑' k : ℕ, star (g_pos θ) *
        ((Complex.I * (-(k + 1 : ℤ) : ℂ) * B k) *
          Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))) := by
    intro θ
    dsimp only [d_neg]
    rw [← tsum_mul_left]
  let Mg : ℝ := ∑ m ∈ Finset.range N, ‖A m‖
  have h_Mg : ∀ θ : ℝ, ‖star (g_pos θ)‖ ≤ Mg := fun θ => by
    rw [norm_star]; dsimp only [g_pos]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, norm_exp_int_mul_I, mul_one]
  have hg_pos_cont : Continuous g_pos := by dsimp only [g_pos]; continuity
  have h_lhs_eq :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), star (g_pos θ) * d_neg θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, star (g_pos θ) *
          ((Complex.I * (-(k + 1 : ℤ) : ℂ) * B k) *
            Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))) :=
    intervalIntegral.integral_congr fun θ _ => h_eq12 θ
  have h_tsum12 :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, star (g_pos θ) *
        ((Complex.I * (-(k + 1 : ℤ) : ℂ) * B k) *
          Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ)))) =
      ∑' k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), star (g_pos θ) *
        ((Complex.I * (-(k + 1 : ℤ) : ℂ) * B k) *
          Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))) := by
    refine intervalIntegral_tsum_of_continuous_norm_le
      (fun k => (continuous_star.comp hg_pos_cont).mul (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
      (h_summ_kB.mul_left Mg) fun k θ => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      norm_neg_int_succ_cast, norm_exp_neg_int_succ_mul_I, mul_one]
    exact mul_le_mul_of_nonneg_right (h_Mg θ) (by positivity)
  rw [h_lhs_eq, h_tsum12]
  have h_zero : (fun k : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi), star (g_pos θ) *
      ((Complex.I * (-(k + 1 : ℤ) : ℂ) * B k) *
        Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ)))) = 0 := by
    ext k
    have h_term : ∀ θ : ℝ,
        star (g_pos θ) * ((Complex.I * (-(k + 1 : ℤ) : ℂ) * B k) *
          Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))) =
        ∑ m ∈ Finset.range N,
          (star (A m) * (Complex.I * (-(k + 1 : ℤ) : ℂ) * B k)) *
            (Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ)) *
              star (Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ)))) := by
      intro θ
      dsimp only [g_pos]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [star_mul']
      ring
    simp_rw [h_term]
    rw [intervalIntegral.integral_finsetSum fun m _ =>
      (Continuous.intervalIntegrable (by continuity) _ _)]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [intervalIntegral.integral_const_mul,
      show (-((k + 1 : ℤ) : ℂ)) = ((-(k + 1 : ℤ) : ℤ) : ℂ) by push_cast; rfl,
      integral_exp_int_mul_conj_exp_int, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), mul_zero]
  rw [h_zero]
  exact tsum_zero

set_option maxHeartbeats 400000 in
private lemma laurent_piece21 (N : ℕ) (A B : ℕ → ℂ)
    (h_summ_B : Summable (fun k : ℕ => ‖B k‖)) :
    let g_neg : ℝ → ℂ := fun θ =>
      ∑' k : ℕ, B k * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))
    let d_pos : ℝ → ℂ := fun θ =>
      ∑ m ∈ Finset.range N,
        (Complex.I * ((m + 1 : ℤ) : ℂ) * A m) *
          Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ))
    ∫ θ in (0 : ℝ)..(2 * Real.pi), star (g_neg θ) * d_pos θ = 0 := by
  intro g_neg d_pos
  have h_eq21 : ∀ θ : ℝ, star (g_neg θ) * d_pos θ =
      ∑' k : ℕ, (star (B k) * star (Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ)))) *
        d_pos θ := by
    intro θ
    dsimp only [g_neg]
    have hs : Summable (fun k : ℕ => B k * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))) :=
      Summable.of_norm_bounded h_summ_B fun k => by
        rw [norm_mul, norm_exp_neg_int_succ_mul_I, mul_one]
    have h_conj_tsum :
        star (∑' k : ℕ, B k * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))) =
          ∑' k : ℕ, star (B k * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))) :=
      Complex.conjCLE.toContinuousLinearMap.map_tsum hs
    rw [h_conj_tsum, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    change star (B k * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))) * _ = _
    rw [star_mul']
  let Md : ℝ := ∑ m ∈ Finset.range N, ((m + 1 : ℝ) * ‖A m‖)
  have h_Md : ∀ θ : ℝ, ‖d_pos θ‖ ≤ Md := fun θ => by
    dsimp only [d_pos]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_exp_int_mul_I, mul_one]
    have h_abs : ‖((m + 1 : ℤ) : ℂ)‖ = (m + 1 : ℝ) := by
      rw [Complex.norm_intCast]
      push_cast
      rw [abs_of_pos (by positivity)]
    rw [h_abs]
  have hd_pos_cont : Continuous d_pos := by dsimp only [d_pos]; continuity
  have h_lhs_eq :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), star (g_neg θ) * d_pos θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ,
          (star (B k) * star (Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ)))) * d_pos θ :=
    intervalIntegral.integral_congr fun θ _ => h_eq21 θ
  have h_tsum21 :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ,
        (star (B k) * star (Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ)))) * d_pos θ) =
      ∑' k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (star (B k) * star (Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ)))) * d_pos θ := by
    refine intervalIntegral_tsum_of_continuous_norm_le
      (fun k => (continuous_const.mul (continuous_star.comp (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)))).mul hd_pos_cont)
      (h_summ_B.mul_right Md) fun k θ => ?_
    rw [norm_mul, norm_mul, norm_star, norm_star, norm_exp_neg_int_succ_mul_I, mul_one]
    exact mul_le_mul_of_nonneg_left (h_Md θ) (norm_nonneg _)
  rw [h_lhs_eq, h_tsum21]
  have h_zero : (fun k : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (star (B k) * star (Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ)))) * d_pos θ) = 0 := by
    ext k
    have h_term : ∀ θ : ℝ,
        (star (B k) * star (Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ)))) * d_pos θ =
        ∑ m ∈ Finset.range N,
          (star (B k) * (Complex.I * ((m + 1 : ℤ) : ℂ) * A m)) *
            (Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ)) *
              star (Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ)))) := by
      intro θ
      dsimp only [d_pos]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    simp_rw [h_term]
    rw [intervalIntegral.integral_finsetSum fun m _ =>
      (Continuous.intervalIntegrable (by continuity) _ _)]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [intervalIntegral.integral_const_mul,
      show (-((k + 1 : ℤ) : ℂ)) = ((-(k + 1 : ℤ) : ℤ) : ℂ) by push_cast; rfl,
      integral_exp_int_mul_conj_exp_int, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), mul_zero]
  rw [h_zero]
  exact tsum_zero

set_option maxHeartbeats 400000 in
private lemma laurent_piece22_inner (b : ℕ → ℂ) {r : ℝ} (hr : 0 < r)
    (h_summ_B : Summable (fun k : ℕ => ‖b (k + 1) * ((r ^ (-(k + 1 : ℤ)) : ℝ) : ℂ)‖))
    (k₂ : ℕ) :
    let B : ℕ → ℂ := fun k => b (k + 1) * ((r ^ (-(k + 1 : ℤ)) : ℝ) : ℂ)
    let g_neg : ℝ → ℂ := fun θ =>
      ∑' k : ℕ, B k * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      star (g_neg θ) * ((Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * B k₂) *
        Complex.exp (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * (θ : ℂ))) =
    -(2 * Real.pi : ℂ) * Complex.I *
      ((k₂ + 1 : ℂ) * (‖b (k₂ + 1)‖ ^ 2 : ℂ) * ((r ^ (-2 * (k₂ + 1 : ℤ)) : ℝ) : ℂ)) := by
  intro B g_neg
  have h_eq_in : ∀ θ : ℝ,
      star (g_neg θ) * ((Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * B k₂) *
        Complex.exp (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * (θ : ℂ))) =
      ∑' k₁ : ℕ, (star (B k₁) * (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * B k₂)) *
        (Complex.exp (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * (θ : ℂ)) *
          star (Complex.exp (Complex.I * (-(k₁ + 1 : ℤ) : ℂ) * (θ : ℂ)))) := by
    intro θ
    dsimp only [g_neg]
    have hs : Summable (fun k₁ : ℕ => B k₁ * Complex.exp (Complex.I * (-(k₁ + 1 : ℤ) : ℂ) * (θ : ℂ))) :=
      Summable.of_norm_bounded h_summ_B fun k₁ => by
        dsimp only [B]; rw [norm_mul, norm_exp_neg_int_succ_mul_I, mul_one]
    have h_conj_tsum :
        star (∑' k₁ : ℕ, B k₁ * Complex.exp (Complex.I * (-(k₁ + 1 : ℤ) : ℂ) * (θ : ℂ))) =
          ∑' k₁ : ℕ, star (B k₁ * Complex.exp (Complex.I * (-(k₁ + 1 : ℤ) : ℂ) * (θ : ℂ))) :=
      Complex.conjCLE.toContinuousLinearMap.map_tsum hs
    rw [h_conj_tsum, ← tsum_mul_right]
    refine tsum_congr fun k₁ => ?_
    change star (B k₁ * Complex.exp (Complex.I * (-(k₁ + 1 : ℤ) : ℂ) * (θ : ℂ))) * _ = _
    rw [star_mul']
    ring
  have h_lhs_in :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        star (g_neg θ) * ((Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * B k₂) *
          Complex.exp (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * (θ : ℂ))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k₁ : ℕ,
          (star (B k₁) * (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * B k₂)) *
            (Complex.exp (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * (θ : ℂ)) *
              star (Complex.exp (Complex.I * (-(k₁ + 1 : ℤ) : ℂ) * (θ : ℂ)))) :=
    intervalIntegral.integral_congr fun θ _ => h_eq_in θ
  have h_tsum_in :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k₁ : ℕ,
        (star (B k₁) * (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * B k₂)) *
          (Complex.exp (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * (θ : ℂ)) *
            star (Complex.exp (Complex.I * (-(k₁ + 1 : ℤ) : ℂ) * (θ : ℂ))))) =
      ∑' k₁ : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (star (B k₁) * (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * B k₂)) *
          (Complex.exp (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * (θ : ℂ)) *
            star (Complex.exp (Complex.I * (-(k₁ + 1 : ℤ) : ℂ) * (θ : ℂ)))) := by
    refine intervalIntegral_tsum_of_continuous_norm_le
      (fun k₁ => continuous_const.mul
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (continuous_star.comp (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)))))
      (h_summ_B.mul_right ((k₂ + 1 : ℝ) * ‖B k₂‖)) fun k₁ θ => ?_
    dsimp only [B]
    simp only [norm_mul, norm_star, Complex.norm_I, one_mul, mul_one,
      norm_neg_int_succ_cast, norm_exp_neg_int_succ_mul_I]
    exact le_rfl
  rw [h_lhs_in, h_tsum_in]
  have h_eval_in : ∀ k₁ : ℕ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (star (B k₁) * (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * B k₂)) *
          (Complex.exp (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * (θ : ℂ)) *
            star (Complex.exp (Complex.I * (-(k₁ + 1 : ℤ) : ℂ) * (θ : ℂ))))) =
      if k₁ = k₂ then
        (star (B k₁) * (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * B k₂)) * (2 * Real.pi : ℂ)
      else 0 := by
    intro k₁
    rw [intervalIntegral.integral_const_mul,
      show (-((k₂ + 1 : ℤ) : ℂ)) = ((-(k₂ + 1 : ℤ) : ℤ) : ℂ) by push_cast; rfl,
      show (-((k₁ + 1 : ℤ) : ℂ)) = ((-(k₁ + 1 : ℤ) : ℤ) : ℂ) by push_cast; rfl,
      integral_exp_int_mul_conj_exp_int]
    have h_if : (-(k₂ + 1 : ℤ) = -(k₁ + 1 : ℤ)) ↔ k₁ = k₂ := by omega
    simp only [h_if]
    split_ifs <;> ring
  rw [tsum_congr h_eval_in, tsum_eq_single k₂ (fun k₁ hk₁ => by simp [hk₁])]
  simp only [ite_true]
  dsimp only [B]
  have hr_sq : ((r ^ (-(k₂ + 1 : ℤ)) : ℝ) : ℂ) * ((r ^ (-(k₂ + 1 : ℤ)) : ℝ) : ℂ) =
      ((r ^ (-2 * (k₂ + 1 : ℤ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← zpow_add₀ hr.ne']
    congr 2; omega
  calc star (b (k₂ + 1) * ((r ^ (-(k₂ + 1 : ℤ)) : ℝ) : ℂ)) *
        (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * (b (k₂ + 1) * ((r ^ (-(k₂ + 1 : ℤ)) : ℝ) : ℂ))) *
        (2 * Real.pi : ℂ)
      = -(2 * Real.pi : ℂ) * Complex.I * ((k₂ + 1 : ℂ) * (b (k₂ + 1) * star (b (k₂ + 1))) *
          (((r ^ (-(k₂ + 1 : ℤ)) : ℝ) : ℂ) * ((r ^ (-(k₂ + 1 : ℤ)) : ℝ) : ℂ))) := by
        rw [star_mul']
        simp only [Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
    _ = -(2 * Real.pi : ℂ) * Complex.I *
          ((k₂ + 1 : ℂ) * (‖b (k₂ + 1)‖ ^ 2 : ℂ) * ((r ^ (-2 * (k₂ + 1 : ℤ)) : ℝ) : ℂ)) := by
        simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hr_sq]
        push_cast; ring

set_option maxHeartbeats 400000 in
private lemma laurent_piece22 (b : ℕ → ℂ) {r : ℝ} (hr : 0 < r)
    (h_summ_B : Summable (fun k : ℕ => ‖b (k + 1) * ((r ^ (-(k + 1 : ℤ)) : ℝ) : ℂ)‖))
    (h_summ_kB : Summable (fun k : ℕ => (k + 1 : ℝ) * ‖b (k + 1) * ((r ^ (-(k + 1 : ℤ)) : ℝ) : ℂ)‖)) :
    let B : ℕ → ℂ := fun k => b (k + 1) * ((r ^ (-(k + 1 : ℤ)) : ℝ) : ℂ)
    let g_neg : ℝ → ℂ := fun θ =>
      ∑' k : ℕ, B k * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))
    let d_neg : ℝ → ℂ := fun θ =>
      ∑' k : ℕ,
        (Complex.I * (-(k + 1 : ℤ) : ℂ) * B k) *
          Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))
    ∫ θ in (0 : ℝ)..(2 * Real.pi), star (g_neg θ) * d_neg θ =
      -(2 * Real.pi : ℂ) * Complex.I *
        ∑' k : ℕ, ((k + 1 : ℂ) * (‖b (k + 1)‖ ^ 2 : ℂ) * ((r ^ (-2 * (k + 1 : ℤ)) : ℝ) : ℂ)) := by
  intro B g_neg d_neg
  let Mg_neg : ℝ := ∑' k : ℕ, ‖B k‖
  have h_Mg_neg : ∀ θ : ℝ, ‖star (g_neg θ)‖ ≤ Mg_neg := fun θ => by
    rw [norm_star]
    dsimp only [g_neg]
    have h_s : Summable (fun k : ℕ => ‖B k * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by dsimp only [B]; rw [norm_mul, norm_exp_neg_int_succ_mul_I, mul_one]) h_summ_B
    calc ‖∑' k : ℕ, B k * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))‖
        ≤ ∑' k : ℕ, ‖B k * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))‖ :=
          norm_tsum_le_tsum_norm h_s
      _ = ∑' k : ℕ, ‖B k‖ := tsum_congr fun k => by rw [norm_mul, norm_exp_neg_int_succ_mul_I, mul_one]
  have h_eq22 : ∀ θ : ℝ, star (g_neg θ) * d_neg θ =
      ∑' k₂ : ℕ, star (g_neg θ) *
        ((Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * B k₂) *
          Complex.exp (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * (θ : ℂ))) := by
    intro θ
    dsimp only [d_neg]
    rw [← tsum_mul_left]
  have hg_neg_cont : Continuous g_neg := by
    refine continuous_tsum (fun k => continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))) h_summ_B fun k θ => ?_
    dsimp only [B]; rw [norm_mul, norm_exp_neg_int_succ_mul_I, mul_one]
  have h_lhs_eq :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), star (g_neg θ) * d_neg θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k₂ : ℕ, star (g_neg θ) *
          ((Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * B k₂) *
            Complex.exp (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * (θ : ℂ))) :=
    intervalIntegral.integral_congr fun θ _ => h_eq22 θ
  have h_tsum22 :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k₂ : ℕ, star (g_neg θ) *
        ((Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * B k₂) *
          Complex.exp (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * (θ : ℂ)))) =
      ∑' k₂ : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), star (g_neg θ) *
        ((Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * B k₂) *
          Complex.exp (Complex.I * (-(k₂ + 1 : ℤ) : ℂ) * (θ : ℂ))) := by
    refine intervalIntegral_tsum_of_continuous_norm_le
      (fun k₂ => (continuous_star.comp hg_neg_cont).mul (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
      (h_summ_kB.mul_left Mg_neg) fun k₂ θ => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      norm_neg_int_succ_cast, norm_exp_neg_int_succ_mul_I, mul_one]
    exact mul_le_mul_of_nonneg_right (h_Mg_neg θ) (by positivity)
  rw [h_lhs_eq, h_tsum22]
  rw [tsum_congr (fun k₂ => laurent_piece22_inner b hr h_summ_B k₂)]
  rw [tsum_mul_left]

private lemma laurent_circle_integral_eq
    (N : ℕ) (a : ℕ → ℂ) (b : ℕ → ℂ) {r : ℝ} (hr : 0 < r)
    (h_summ : Summable (fun k : ℕ => (k + 1 : ℝ) * ‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ)))) :
    let γ : ℝ → ℂ := fun θ =>
      (∑ m ∈ Finset.range N, a (m + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (m + 1)) +
      ∑' k : ℕ, b (k + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(k + 1 : ℤ))
    IntervalIntegrable (fun θ => star (γ θ) * deriv γ θ) volume 0 (2 * Real.pi) ∧
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (star (γ θ) * deriv γ θ) =
      (2 * Real.pi : ℂ) * Complex.I *
        ((∑ m ∈ Finset.range N, ((m + 1 : ℂ) * (‖a (m + 1)‖ ^ 2 : ℂ) * (r ^ (2 * (m + 1)) : ℂ))) -
          ∑' k : ℕ, ((k + 1 : ℂ) * (‖b (k + 1)‖ ^ 2 : ℂ) * ((r ^ (-2 * (k + 1 : ℤ)) : ℝ) : ℂ))) := by
  intro γ
  let A : ℕ → ℂ := fun m => a (m + 1) * (r : ℂ) ^ (m + 1)
  let B : ℕ → ℂ := fun k => b (k + 1) * ((r ^ (-(k + 1 : ℤ)) : ℝ) : ℂ)
  have h_summ_B : Summable (fun k : ℕ => ‖B k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) h_summ
    dsimp only [B]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hr.le _)]
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
    calc ‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ))
        = 1 * (‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ))) := (one_mul _).symm
      _ ≤ (k + 1 : ℝ) * (‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ))) :=
          mul_le_mul_of_nonneg_right hk1 (mul_nonneg (norm_nonneg _) (zpow_nonneg hr.le _))
      _ = (k + 1 : ℝ) * ‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ)) := by ring
  have h_summ_kB : Summable (fun k : ℕ => (k + 1 : ℝ) * ‖B k‖) := by
    refine h_summ.congr fun k => ?_
    dsimp only [B]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hr.le _)]
    ring
  have hγ_eq : ∀ θ : ℝ, γ θ =
      (∑ m ∈ Finset.range N, A m * Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ))) +
      ∑' k : ℕ, B k * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    dsimp only [γ, A, B]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, ← Complex.exp_natCast_mul]
      have h_exp : Complex.exp ((m + 1 : ℕ) * (Complex.I * (θ : ℂ))) =
          Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ)) := by
        congr 1; push_cast; ring
      rw [h_exp]
      ring
    · refine tsum_congr fun k => ?_
      rw [mul_zpow]
      have hr_cast : ((r : ℂ) ^ (-(k + 1 : ℤ))) = ((r ^ (-(k + 1 : ℤ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hr_cast]
      have h_exp : ((Complex.exp (Complex.I * (θ : ℂ))) ^ (-(k + 1 : ℤ))) =
          Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_intCast_mul]
        congr 1; push_cast; ring
      rw [h_exp]; ring
  let g_pos : ℝ → ℂ := fun θ =>
    ∑ m ∈ Finset.range N, A m * Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ))
  let g_neg : ℝ → ℂ := fun θ =>
    ∑' k : ℕ, B k * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))
  let d_pos : ℝ → ℂ := fun θ =>
    ∑ m ∈ Finset.range N,
      (Complex.I * ((m + 1 : ℤ) : ℂ) * A m) *
        Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ))
  let d_neg : ℝ → ℂ := fun θ =>
    ∑' k : ℕ,
      (Complex.I * (-(k + 1 : ℤ) : ℂ) * B k) *
        Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (θ : ℂ))
  have hg_pos_deriv : ∀ θ : ℝ, HasDerivAt g_pos (d_pos θ) θ := fun θ => by
    dsimp only [g_pos, d_pos]
    have h_sum := HasDerivAt.fun_sum (u := Finset.range N)
      (fun m _ => (deriv_exp_int_mul_I (m + 1 : ℤ) θ).const_mul (A m))
    convert h_sum using 1
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hg_neg_deriv : ∀ θ : ℝ, HasDerivAt g_neg (d_neg θ) θ := by
    intro θ
    refine hasDerivAt_tsum (𝕜 := ℝ)
      (g := fun k t => B k * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (t : ℂ)))
      (g' := fun k t => (Complex.I * (-(k + 1 : ℤ) : ℂ) * B k) *
        Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (t : ℂ)))
      h_summ_kB (y₀ := (0 : ℝ)) (fun k t => ?_) (fun k t => ?_) ?_ θ
    · have h1 := (deriv_exp_int_mul_I (-(k + 1 : ℤ)) t).const_mul (B k)
      have h1_fn : (fun y : ℝ => B k * Complex.exp (Complex.I * ((-(k + 1 : ℤ) : ℤ) : ℂ) * (y : ℂ))) =
          fun y : ℝ => B k * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * (y : ℂ)) := by
        ext y; congr 3; push_cast; rfl
      rw [h1_fn] at h1
      refine h1.congr_deriv ?_
      push_cast; ring
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
        norm_neg_int_succ_cast, norm_exp_neg_int_succ_mul_I, mul_one]
    · refine Summable.of_norm_bounded h_summ_B fun k => ?_
      rw [norm_mul, norm_exp_neg_int_succ_mul_I, mul_one]
  have hγ_deriv : ∀ θ : ℝ, deriv γ θ = d_pos θ + d_neg θ := fun θ => by
    have h_fn : γ = fun t => g_pos t + g_neg t := by ext t; exact hγ_eq t
    rw [h_fn]
    exact ((hg_pos_deriv θ).add (hg_neg_deriv θ)).deriv
  have hg_pos_cont : Continuous g_pos := by dsimp only [g_pos]; continuity
  have hg_neg_cont : Continuous g_neg := by
    refine continuous_tsum (fun k => by continuity) h_summ_B fun k θ => ?_
    rw [norm_mul, norm_exp_neg_int_succ_mul_I, mul_one]
  have hd_pos_cont : Continuous d_pos := by dsimp only [d_pos]; continuity
  have hd_neg_cont : Continuous d_neg := by
    refine continuous_tsum (fun k => by continuity) h_summ_kB fun k θ => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      norm_neg_int_succ_cast, norm_exp_neg_int_succ_mul_I, mul_one]
  have h_int11 : IntervalIntegrable (fun θ => star (g_pos θ) * d_pos θ) volume 0 (2 * Real.pi) :=
    ((continuous_star.comp hg_pos_cont).mul hd_pos_cont).intervalIntegrable _ _
  have h_int12 : IntervalIntegrable (fun θ => star (g_pos θ) * d_neg θ) volume 0 (2 * Real.pi) :=
    ((continuous_star.comp hg_pos_cont).mul hd_neg_cont).intervalIntegrable _ _
  have h_int21 : IntervalIntegrable (fun θ => star (g_neg θ) * d_pos θ) volume 0 (2 * Real.pi) :=
    ((continuous_star.comp hg_neg_cont).mul hd_pos_cont).intervalIntegrable _ _
  have h_int22 : IntervalIntegrable (fun θ => star (g_neg θ) * d_neg θ) volume 0 (2 * Real.pi) :=
    ((continuous_star.comp hg_neg_cont).mul hd_neg_cont).intervalIntegrable _ _
  have h_integrand : ∀ θ : ℝ, star (γ θ) * deriv γ θ =
      star (g_pos θ) * d_pos θ + star (g_pos θ) * d_neg θ +
      (star (g_neg θ) * d_pos θ + star (g_neg θ) * d_neg θ) := by
    intro θ
    rw [hγ_eq θ, hγ_deriv θ]
    change star (g_pos θ + g_neg θ) * (d_pos θ + d_neg θ) = _
    rw [star_add]
    ring
  have h_full_int : IntervalIntegrable (fun θ => star (γ θ) * deriv γ θ) volume 0 (2 * Real.pi) := by
    simp_rw [h_integrand]
    exact (h_int11.add h_int12).add (h_int21.add h_int22)
  refine ⟨h_full_int, ?_⟩
  simp_rw [h_integrand]
  rw [intervalIntegral.integral_add (h_int11.add h_int12) (h_int21.add h_int22),
    intervalIntegral.integral_add h_int11 h_int12,
    intervalIntegral.integral_add h_int21 h_int22]
  rw [laurent_piece11 N a r, laurent_piece12 N A B h_summ_kB, laurent_piece21 N A B h_summ_B,
    laurent_piece22 b hr h_summ_B h_summ_kB, add_zero, zero_add]
  ring

/-- **Laurent area identity**: for `F(z) = ∑_{m=1}^N a_m z^m + ∑_{k=1}^∞ b_k z^{-k}` converging on
`|z| = r > 0`, the signed area enclosed by `θ ↦ F(r e^{iθ})` is
`π (∑_{m=1}^N m |a_m|^2 r^{2m} - ∑_{k=1}^∞ k |b_k|^2 r^{-2k})`. -/
theorem laurent_signedArea_eq
    (N : ℕ) (a : ℕ → ℂ) (b : ℕ → ℂ) {r : ℝ} (hr : 0 < r)
    (h_summ : Summable (fun k : ℕ => (k + 1 : ℝ) * ‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ)))) :
    let γ : ℝ → ℂ := fun θ =>
      (∑ m ∈ Finset.range N, a (m + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (m + 1)) +
      ∑' k : ℕ, b (k + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(k + 1 : ℤ))
    signedArea γ =
      Real.pi *
        ((∑ m ∈ Finset.range N, (m + 1 : ℝ) * ‖a (m + 1)‖ ^ 2 * r ^ (2 * (m + 1))) -
          ∑' k : ℕ, (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (-2 * (k + 1 : ℤ))) := by
  intro γ
  obtain ⟨h_int, h_circ⟩ := laurent_circle_integral_eq N a b hr h_summ
  have h_im_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), (star (γ θ) * deriv γ θ).im) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), star (γ θ) * deriv γ θ).im := by
    have h_int' : IntervalIntegrable (fun θ => star (γ θ) * deriv γ θ) volume 0 (2 * Real.pi) := h_int
    exact Complex.imCLM.intervalIntegral_comp_comm h_int'
  have h_summ_sq : Summable (fun k : ℕ =>
      (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (-2 * (k + 1 : ℤ))) := by
    let S : ℝ := ∑' j : ℕ, (j + 1 : ℝ) * ‖b (j + 1)‖ * r ^ (-(j + 1 : ℤ))
    have h_bd : Summable (fun k : ℕ => ((k + 1 : ℝ) * ‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ))) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) (h_summ.mul_left S)
      have hk_le : (k + 1 : ℝ) * ‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ)) ≤ S :=
        h_summ.le_tsum k fun _ _ => by positivity
      rw [sq]
      exact mul_le_mul_of_nonneg_right hk_le (by positivity)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) h_bd
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hr_sq : r ^ (-2 * (k + 1 : ℤ)) = (r ^ (-(k + 1 : ℤ))) ^ 2 := by
      rw [show (-2 * (k + 1 : ℤ)) = (-(k + 1 : ℤ)) * 2 by ring, zpow_mul, zpow_two, sq]
    rw [hr_sq]
    nlinarith [sq_nonneg (‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ)))]
  have h_tsum_im :
      (∑' k : ℕ, ((k + 1 : ℂ) * (‖b (k + 1)‖ ^ 2 : ℂ) * ((r ^ (-2 * (k + 1 : ℤ)) : ℝ) : ℂ))).re =
        ∑' k : ℕ, (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (-2 * (k + 1 : ℤ)) := by
    have h_re : (fun k : ℕ =>
        ((k + 1 : ℂ) * (‖b (k + 1)‖ ^ 2 : ℂ) * ((r ^ (-2 * (k + 1 : ℤ)) : ℝ) : ℂ))) =
        fun k : ℕ => (((k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (-2 * (k + 1 : ℤ)) : ℝ) : ℂ) := by
      ext k; push_cast; rfl
    have h_map := (Complex.ofRealCLM.map_tsum h_summ_sq).symm
    simp only [Complex.ofRealCLM_apply] at h_map
    rw [h_re, h_map]
    simp
  have h_sum_re :
      (∑ m ∈ Finset.range N, ((m + 1 : ℂ) * (‖a (m + 1)‖ ^ 2 : ℂ) * (r ^ (2 * (m + 1)) : ℂ))).re =
        ∑ m ∈ Finset.range N, (m + 1 : ℝ) * ‖a (m + 1)‖ ^ 2 * r ^ (2 * (m + 1)) := by
    have h_re : (fun m : ℕ =>
        ((m + 1 : ℂ) * (‖a (m + 1)‖ ^ 2 : ℂ) * (r ^ (2 * (m + 1)) : ℂ))) =
        fun m : ℕ => (((m + 1 : ℝ) * ‖a (m + 1)‖ ^ 2 * r ^ (2 * (m + 1)) : ℝ) : ℂ) := by
      ext m; push_cast; rfl
    simp_rw [h_re, ← Complex.ofReal_sum, Complex.ofReal_re]
  have h_sum_im :
      (∑ m ∈ Finset.range N, ((m + 1 : ℂ) * (‖a (m + 1)‖ ^ 2 : ℂ) * (r ^ (2 * (m + 1)) : ℂ))).im = 0 := by
    have h_re : (fun m : ℕ =>
        ((m + 1 : ℂ) * (‖a (m + 1)‖ ^ 2 : ℂ) * (r ^ (2 * (m + 1)) : ℂ))) =
        fun m : ℕ => (((m + 1 : ℝ) * ‖a (m + 1)‖ ^ 2 * r ^ (2 * (m + 1)) : ℝ) : ℂ) := by
      ext m; push_cast; rfl
    simp_rw [h_re, ← Complex.ofReal_sum, Complex.ofReal_im]
  have h_tsum_im0 :
      (∑' k : ℕ, ((k + 1 : ℂ) * (‖b (k + 1)‖ ^ 2 : ℂ) * ((r ^ (-2 * (k + 1 : ℤ)) : ℝ) : ℂ))).im = 0 := by
    have h_re : (fun k : ℕ =>
        ((k + 1 : ℂ) * (‖b (k + 1)‖ ^ 2 : ℂ) * ((r ^ (-2 * (k + 1 : ℤ)) : ℝ) : ℂ))) =
        fun k : ℕ => (((k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (-2 * (k + 1 : ℤ)) : ℝ) : ℂ) := by
      ext k; push_cast; rfl
    have h_map := (Complex.ofRealCLM.map_tsum h_summ_sq).symm
    simp only [Complex.ofRealCLM_apply] at h_map
    rw [h_re, h_map]
    simp
  dsimp only [signedArea]
  rw [h_im_int, h_circ]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
    h_sum_re, h_sum_im, h_tsum_im, h_tsum_im0, sub_zero, mul_zero, zero_add]
  have h_re_2pi : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by norm_cast
  rw [h_re_2pi]
  ring

end LaurentArea

section AreaPrincipleAndGrunsky

/-- **Area Principle**: if `F(z) = ∑_{m=1}^N a_m z^m + ∑_{k=1}^∞ b_k z^{-k}` satisfies
`signedArea (θ ↦ F(r e^{iθ})) ≥ 0` for all `r > 1`, then
`∑_{k=1}^∞ k |b_k|^2 ≤ ∑_{m=1}^N m |a_m|^2`. -/
theorem area_principle_tsum_le
    (N : ℕ) (a : ℕ → ℂ) (b : ℕ → ℂ)
    (h_summ : ∀ r : ℝ, 1 < r →
      Summable (fun k : ℕ => (k + 1 : ℝ) * ‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ))))
    (h_area : ∀ r : ℝ, 1 < r →
      0 ≤ signedArea (fun θ : ℝ =>
        (∑ m ∈ Finset.range N, a (m + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (m + 1)) +
        ∑' k : ℕ, b (k + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(k + 1 : ℤ)))) :
    Summable (fun k : ℕ => (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2) ∧
      ∑' k : ℕ, (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2 ≤
        ∑ m ∈ Finset.range N, (m + 1 : ℝ) * ‖a (m + 1)‖ ^ 2 := by
  have h_fin_r : ∀ (M : ℕ) (r : ℝ), 1 < r →
      ∑ k ∈ Finset.range M, (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (-2 * (k + 1 : ℤ)) ≤
        ∑ m ∈ Finset.range N, (m + 1 : ℝ) * ‖a (m + 1)‖ ^ 2 * r ^ (2 * (m + 1)) := by
    intro M r hr
    have h0 := h_area r hr
    rw [laurent_signedArea_eq N a b (zero_lt_one.trans hr) (h_summ r hr)] at h0
    have h_sub : ∑' k : ℕ, (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (-2 * (k + 1 : ℤ)) ≤
        ∑ m ∈ Finset.range N, (m + 1 : ℝ) * ‖a (m + 1)‖ ^ 2 * r ^ (2 * (m + 1)) := by
      nlinarith [Real.pi_pos]
    have h_summ_sq : Summable (fun k : ℕ =>
        (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (-2 * (k + 1 : ℤ))) := by
      let S : ℝ := ∑' j : ℕ, (j + 1 : ℝ) * ‖b (j + 1)‖ * r ^ (-(j + 1 : ℤ))
      have h_bd : Summable (fun k : ℕ => ((k + 1 : ℝ) * ‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ))) ^ 2) := by
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) ((h_summ r hr).mul_left S)
        have hk_le : (k + 1 : ℝ) * ‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ)) ≤ S :=
          (h_summ r hr).le_tsum k fun _ _ => by positivity
        rw [sq]
        exact mul_le_mul_of_nonneg_right hk_le (by positivity)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) h_bd
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hr_sq : r ^ (-2 * (k + 1 : ℤ)) = (r ^ (-(k + 1 : ℤ))) ^ 2 := by
        rw [show (-2 * (k + 1 : ℤ)) = (-(k + 1 : ℤ)) * 2 by ring, zpow_mul, zpow_two]
        rw [sq]
      rw [hr_sq]
      nlinarith [sq_nonneg (‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ)))]
    exact (h_summ_sq.sum_le_tsum (Finset.range M) (fun _ _ => by positivity)).trans h_sub
  have h_fin_one : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2 ≤
        ∑ m ∈ Finset.range N, (m + 1 : ℝ) * ‖a (m + 1)‖ ^ 2 := by
    intro M
    have h_lhs_tend : Tendsto (fun r : ℝ =>
        ∑ k ∈ Finset.range M, (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (-2 * (k + 1 : ℤ)))
        (𝓝[>] (1 : ℝ))
        (𝓝 (∑ k ∈ Finset.range M, (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2)) := by
      induction M with
      | zero => simp
      | succ M' ih =>
        simp_rw [Finset.sum_range_succ]
        refine ih.add ?_
        have h_lim : Tendsto (fun r : ℝ => (M' + 1 : ℝ) * ‖b (M' + 1)‖ ^ 2 * r ^ (-2 * (M' + 1 : ℤ)))
            (𝓝[>] (1 : ℝ)) (𝓝 ((M' + 1 : ℝ) * ‖b (M' + 1)‖ ^ 2 * (1 : ℝ) ^ (-2 * (M' + 1 : ℤ)))) :=
          Tendsto.mul tendsto_const_nhds
            ((continuousAt_id.zpow₀ _ (Or.inl one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds)
        simpa using h_lim
    have h_rhs_tend : Tendsto (fun r : ℝ =>
        ∑ m ∈ Finset.range N, (m + 1 : ℝ) * ‖a (m + 1)‖ ^ 2 * r ^ (2 * (m + 1)))
        (𝓝[>] (1 : ℝ))
        (𝓝 (∑ m ∈ Finset.range N, (m + 1 : ℝ) * ‖a (m + 1)‖ ^ 2)) := by
      have h_gen : ∀ K : ℕ, Tendsto (fun r : ℝ =>
          ∑ m ∈ Finset.range K, (m + 1 : ℝ) * ‖a (m + 1)‖ ^ 2 * r ^ (2 * (m + 1)))
          (𝓝[>] (1 : ℝ))
          (𝓝 (∑ m ∈ Finset.range K, (m + 1 : ℝ) * ‖a (m + 1)‖ ^ 2)) := by
        intro K
        induction K with
        | zero => simp
        | succ K' ih =>
          simp_rw [Finset.sum_range_succ]
          refine ih.add ?_
          have h_lim : Tendsto (fun r : ℝ => (K' + 1 : ℝ) * ‖a (K' + 1)‖ ^ 2 * r ^ (2 * (K' + 1)))
              (𝓝[>] (1 : ℝ)) (𝓝 ((K' + 1 : ℝ) * ‖a (K' + 1)‖ ^ 2 * (1 : ℝ) ^ (2 * (K' + 1)))) :=
            Tendsto.mul tendsto_const_nhds
              ((continuousAt_id.pow _).tendsto.mono_left nhdsWithin_le_nhds)
          simpa using h_lim
      exact h_gen N
    refine le_of_tendsto_of_tendsto h_lhs_tend h_rhs_tend ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact h_fin_r M r hr
  have h_summ_one : Summable (fun k : ℕ => (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2) :=
    summable_of_sum_range_le (fun _ => by positivity) h_fin_one
  refine ⟨h_summ_one, ?_⟩
  exact h_summ_one.tsum_le_of_sum_range_le h_fin_one

/-- **Gronwall's Area Identity**: for `g(z) = z + ∑_{k=1}^∞ b_k z^{-k}` converging on `|z| = r > 0`,
the signed area enclosed by `θ ↦ g(r e^{iθ})` equals
`π (r^2 - ∑_{k=1}^∞ k |b_k|^2 r^{-2k})`. -/
theorem gronwall_area_identity
    (b : ℕ → ℂ) {r : ℝ} (hr : 0 < r)
    (h_summ : Summable (fun k : ℕ => (k + 1 : ℝ) * ‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ)))) :
    let γ : ℝ → ℂ := fun θ =>
      (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
      ∑' k : ℕ, b (k + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(k + 1 : ℤ))
    signedArea γ =
      Real.pi * (r ^ 2 - ∑' k : ℕ, (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (-2 * (k + 1 : ℤ))) := by
  have h := laurent_signedArea_eq 1 (fun _ => 1) b hr h_summ
  simpa using h

/-- **Gronwall's Area Theorem**: for `g(z) = z + ∑_{k=1}^∞ b_k z^{-k}` on `|z| > 1` whose image
curves `θ ↦ g(r e^{iθ})` enclose nonnegative signed area for `r > 1`,
`∑_{k=1}^∞ k |b_k|^2 ≤ 1`. -/
theorem gronwall_area_theorem
    (b : ℕ → ℂ)
    (h_summ : ∀ r : ℝ, 1 < r →
      Summable (fun k : ℕ => (k + 1 : ℝ) * ‖b (k + 1)‖ * r ^ (-(k + 1 : ℤ))))
    (h_area : ∀ r : ℝ, 1 < r →
      0 ≤ signedArea (fun θ : ℝ =>
        (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
        ∑' k : ℕ, b (k + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(k + 1 : ℤ)))) :
    Summable (fun k : ℕ => (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2) ∧
      ∑' k : ℕ, (k + 1 : ℝ) * ‖b (k + 1)‖ ^ 2 ≤ 1 := by
  have h := area_principle_tsum_le 1 (fun _ => 1) b h_summ
  have h_area' : ∀ r : ℝ, 1 < r →
      0 ≤ signedArea (fun θ : ℝ =>
        (∑ m ∈ Finset.range 1, (1 : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (m + 1)) +
        ∑' k : ℕ, b (k + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(k + 1 : ℤ))) := by
    intro r hr
    simpa using h_area r hr
  simpa using h h_area'

/-- **Grunsky Area Identity**: for Faber-type expansions
`F_λ(z) = ∑_{m=1}^N (λ_m / m) z^m + ∑_{k=1}^∞ (∑_{m=1}^N c_{km} λ_m) z^{-k}`,
the signed area enclosed by `θ ↦ F_λ(r e^{iθ})` equals
`π (∑_{m=1}^N (1 / m) |λ_m|^2 r^{2m} - ∑_{k=1}^∞ k |∑_{m=1}^N c_{km} λ_m|^2 r^{-2k})`. -/
theorem grunsky_area_identity
    (N : ℕ) (c : ℕ → ℕ → ℂ) (lam : ℕ → ℂ) {r : ℝ} (hr : 0 < r)
    (h_summ : Summable (fun k : ℕ =>
      (k + 1 : ℝ) * ‖∑ m ∈ Finset.range N, c (k + 1) (m + 1) * lam (m + 1)‖ * r ^ (-(k + 1 : ℤ)))) :
    let γ : ℝ → ℂ := fun θ =>
      (∑ m ∈ Finset.range N,
        (lam (m + 1) / (m + 1 : ℂ)) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (m + 1)) +
      ∑' k : ℕ,
        (∑ m ∈ Finset.range N, c (k + 1) (m + 1) * lam (m + 1)) *
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(k + 1 : ℤ))
    signedArea γ =
      Real.pi *
        ((∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ)) * ‖lam (m + 1)‖ ^ 2 * r ^ (2 * (m + 1))) -
          ∑' k : ℕ, (k + 1 : ℝ) * ‖∑ m ∈ Finset.range N, c (k + 1) (m + 1) * lam (m + 1)‖ ^ 2 *
            r ^ (-2 * (k + 1 : ℤ))) := by
  have h := laurent_signedArea_eq N
    (fun m => lam m / (m : ℂ))
    (fun k => ∑ m ∈ Finset.range N, c k (m + 1) * lam (m + 1)) hr h_summ
  have h_sum_eq :
      ∑ m ∈ Finset.range N, (m + 1 : ℝ) * ‖lam (m + 1) / ((m + 1 : ℕ) : ℂ)‖ ^ 2 * r ^ (2 * (m + 1)) =
      ∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ)) * ‖lam (m + 1)‖ ^ 2 * r ^ (2 * (m + 1)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [norm_div, div_pow]
    have hm_pos : (0 : ℝ) < m + 1 := by positivity
    have h_norm : ‖((m + 1 : ℕ) : ℂ)‖ = (m + 1 : ℝ) := by
      rw [Complex.norm_natCast]; push_cast; rfl
    rw [h_norm]
    field_simp [hm_pos.ne']
  push_cast at h h_sum_eq
  rw [h_sum_eq] at h
  exact h

/-- **Grunsky's Inequality**: for Grunsky coefficients `c_{km}` and any finite weight vector
`lam : ℕ → ℂ` for which `θ ↦ F_λ(r e^{iθ})` encloses nonnegative signed area for `r > 1`,
`∑_{k=1}^∞ k |∑_{m=1}^N c_{km} λ_m|^2 ≤ ∑_{m=1}^N (1 / m) |λ_m|^2`. -/
theorem grunsky_inequality
    (N : ℕ) (c : ℕ → ℕ → ℂ) (lam : ℕ → ℂ)
    (h_summ : ∀ r : ℝ, 1 < r →
      Summable (fun k : ℕ =>
        (k + 1 : ℝ) * ‖∑ m ∈ Finset.range N, c (k + 1) (m + 1) * lam (m + 1)‖ * r ^ (-(k + 1 : ℤ))))
    (h_area : ∀ r : ℝ, 1 < r →
      0 ≤ signedArea (fun θ : ℝ =>
        (∑ m ∈ Finset.range N,
          (lam (m + 1) / (m + 1 : ℂ)) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (m + 1)) +
        ∑' k : ℕ,
          (∑ m ∈ Finset.range N, c (k + 1) (m + 1) * lam (m + 1)) *
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(k + 1 : ℤ)))) :
    Summable (fun k : ℕ => (k + 1 : ℝ) * ‖∑ m ∈ Finset.range N, c (k + 1) (m + 1) * lam (m + 1)‖ ^ 2) ∧
      ∑' k : ℕ, (k + 1 : ℝ) * ‖∑ m ∈ Finset.range N, c (k + 1) (m + 1) * lam (m + 1)‖ ^ 2 ≤
        ∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ)) * ‖lam (m + 1)‖ ^ 2 := by
  have h := area_principle_tsum_le N
    (fun m => lam m / (m : ℂ))
    (fun k => ∑ m ∈ Finset.range N, c k (m + 1) * lam (m + 1)) h_summ
  have h_area' : ∀ r : ℝ, 1 < r →
      0 ≤ signedArea (fun θ : ℝ =>
        (∑ m ∈ Finset.range N,
          (lam (m + 1) / ((m + 1 : ℕ) : ℂ)) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (m + 1)) +
        ∑' k : ℕ,
          (∑ m ∈ Finset.range N, c (k + 1) (m + 1) * lam (m + 1)) *
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(k + 1 : ℤ))) := by
    intro r hr; simpa using h_area r hr
  obtain ⟨hs, hle⟩ := h (by simpa using h_area')
  have h_sum_eq :
      ∑ m ∈ Finset.range N, (m + 1 : ℝ) * ‖lam (m + 1) / ((m + 1 : ℕ) : ℂ)‖ ^ 2 =
      ∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ)) * ‖lam (m + 1)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [norm_div, div_pow]
    have hm_pos : (0 : ℝ) < m + 1 := by positivity
    have h_norm : ‖((m + 1 : ℕ) : ℂ)‖ = (m + 1 : ℝ) := by
      rw [Complex.norm_natCast]; push_cast; rfl
    rw [h_norm]
    field_simp [hm_pos.ne']
  rw [h_sum_eq] at hle
  exact ⟨hs, hle⟩

/-- **Grunsky Bilinear Inequality**: from Grunsky's quadratic inequality, Cauchy-Schwarz yields
`|∑_{k=1}^M ∑_{m=1}^N c_{km} μ_k λ_m|^2 ≤ (∑_{k=1}^M (1/k) |μ_k|^2) (∑_{m=1}^N (1/m) |λ_m|^2)`. -/
theorem grunsky_bilinear_inequality
    (M N : ℕ) (c : ℕ → ℕ → ℂ) (mu lam : ℕ → ℂ)
    (h_grunsky : Summable (fun k : ℕ =>
        (k + 1 : ℝ) * ‖∑ m ∈ Finset.range N, c (k + 1) (m + 1) * lam (m + 1)‖ ^ 2) ∧
      ∑' k : ℕ, (k + 1 : ℝ) * ‖∑ m ∈ Finset.range N, c (k + 1) (m + 1) * lam (m + 1)‖ ^ 2 ≤
        ∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ)) * ‖lam (m + 1)‖ ^ 2) :
    ‖∑ k ∈ Finset.range M, ∑ m ∈ Finset.range N, c (k + 1) (m + 1) * mu (k + 1) * lam (m + 1)‖ ^ 2 ≤
      (∑ k ∈ Finset.range M, (1 / (k + 1 : ℝ)) * ‖mu (k + 1)‖ ^ 2) *
        (∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ)) * ‖lam (m + 1)‖ ^ 2) := by
  let S : ℕ → ℂ := fun k => ∑ m ∈ Finset.range N, c (k + 1) (m + 1) * lam (m + 1)
  have h_rearr :
      ∑ k ∈ Finset.range M, ∑ m ∈ Finset.range N, c (k + 1) (m + 1) * mu (k + 1) * lam (m + 1) =
        ∑ k ∈ Finset.range M, mu (k + 1) * S k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [h_rearr]
  have h_tri :
      ‖∑ k ∈ Finset.range M, mu (k + 1) * S k‖ ≤
        ∑ k ∈ Finset.range M,
          (Real.sqrt (1 / (k + 1 : ℝ)) * ‖mu (k + 1)‖) *
            (Real.sqrt (k + 1 : ℝ) * ‖S k‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    have hk_pos : (0 : ℝ) < k + 1 := by positivity
    have h_sqrt : Real.sqrt (1 / (k + 1 : ℝ)) * Real.sqrt (k + 1 : ℝ) = 1 := by
      rw [← Real.sqrt_mul (by positivity), one_div_mul_cancel hk_pos.ne', Real.sqrt_one]
    calc ‖mu (k + 1)‖ * ‖S k‖
        = (Real.sqrt (1 / (k + 1 : ℝ)) * Real.sqrt (k + 1 : ℝ)) * (‖mu (k + 1)‖ * ‖S k‖) := by
          rw [h_sqrt, one_mul]
      _ ≤ (Real.sqrt (1 / (k + 1 : ℝ)) * ‖mu (k + 1)‖) * (Real.sqrt (k + 1 : ℝ) * ‖S k‖) :=
          le_of_eq (by ring)
  have h_sq1 : ‖∑ k ∈ Finset.range M, mu (k + 1) * S k‖ ^ 2 ≤
      (∑ k ∈ Finset.range M,
        (Real.sqrt (1 / (k + 1 : ℝ)) * ‖mu (k + 1)‖) *
          (Real.sqrt (k + 1 : ℝ) * ‖S k‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h_tri 2
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
    (fun k => Real.sqrt (1 / (k + 1 : ℝ)) * ‖mu (k + 1)‖)
    (fun k => Real.sqrt (k + 1 : ℝ) * ‖S k‖)
  have h_left_eq :
      ∑ k ∈ Finset.range M, (Real.sqrt (1 / (k + 1 : ℝ)) * ‖mu (k + 1)‖) ^ 2 =
        ∑ k ∈ Finset.range M, (1 / (k + 1 : ℝ)) * ‖mu (k + 1)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h_right_le :
      ∑ k ∈ Finset.range M, (Real.sqrt (k + 1 : ℝ) * ‖S k‖) ^ 2 ≤
        ∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ)) * ‖lam (m + 1)‖ ^ 2 := by
    have h_eq : ∑ k ∈ Finset.range M, (Real.sqrt (k + 1 : ℝ) * ‖S k‖) ^ 2 =
        ∑ k ∈ Finset.range M, (k + 1 : ℝ) * ‖S k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [h_eq]
    exact (h_grunsky.1.sum_le_tsum (Finset.range M) (fun _ _ => by positivity)).trans h_grunsky.2
  calc ‖∑ k ∈ Finset.range M, mu (k + 1) * S k‖ ^ 2
      ≤ (∑ k ∈ Finset.range M,
          (Real.sqrt (1 / (k + 1 : ℝ)) * ‖mu (k + 1)‖) *
            (Real.sqrt (k + 1 : ℝ) * ‖S k‖)) ^ 2 := h_sq1
    _ ≤ (∑ k ∈ Finset.range M, (Real.sqrt (1 / (k + 1 : ℝ)) * ‖mu (k + 1)‖) ^ 2) *
          (∑ k ∈ Finset.range M, (Real.sqrt (k + 1 : ℝ) * ‖S k‖) ^ 2) := h_cs
    _ ≤ (∑ k ∈ Finset.range M, (1 / (k + 1 : ℝ)) * ‖mu (k + 1)‖ ^ 2) *
          (∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ)) * ‖lam (m + 1)‖ ^ 2) := by
        rw [h_left_eq]
        exact mul_le_mul_of_nonneg_left h_right_le
          (Finset.sum_nonneg fun k _ => by positivity)

/-- **Gronwall's Area Theorem as the `N = 1` specialization of Grunsky's inequality**. -/
theorem gronwall_from_grunsky
    (c : ℕ → ℕ → ℂ)
    (h_summ : ∀ r : ℝ, 1 < r →
      Summable (fun k : ℕ => (k + 1 : ℝ) * ‖c (k + 1) 1‖ * r ^ (-(k + 1 : ℤ))))
    (h_area : ∀ r : ℝ, 1 < r →
      0 ≤ signedArea (fun θ : ℝ =>
        (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
        ∑' k : ℕ, c (k + 1) 1 * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(k + 1 : ℤ)))) :
    Summable (fun k : ℕ => (k + 1 : ℝ) * ‖c (k + 1) 1‖ ^ 2) ∧
      ∑' k : ℕ, (k + 1 : ℝ) * ‖c (k + 1) 1‖ ^ 2 ≤ 1 := by
  have h := grunsky_inequality 1 c (fun _ => 1)
  have h_summ' : ∀ r : ℝ, 1 < r →
      Summable (fun k : ℕ =>
        (k + 1 : ℝ) * ‖∑ m ∈ Finset.range 1, c (k + 1) (m + 1) * (1 : ℂ)‖ * r ^ (-(k + 1 : ℤ))) := by
    intro r hr; simpa using h_summ r hr
  have h_area' : ∀ r : ℝ, 1 < r →
      0 ≤ signedArea (fun θ : ℝ =>
        (∑ m ∈ Finset.range 1,
          ((1 : ℂ) / (m + 1 : ℂ)) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (m + 1)) +
        ∑' k : ℕ,
          (∑ m ∈ Finset.range 1, c (k + 1) (m + 1) * (1 : ℂ)) *
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(k + 1 : ℤ))) := by
    intro r hr; simpa using h_area r hr
  simpa using h h_summ' h_area'

end AreaPrincipleAndGrunsky

end GrunskyTheorem
