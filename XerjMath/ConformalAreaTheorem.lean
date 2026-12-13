module

public import Mathlib

public section

/-!
# Gronwall's Area Theorem

This file proves **Gronwall's Area Theorem** (`Q4788680`) for univalent (injective holomorphic)
functions on the exterior of the closed unit disk `{z : ℂ | 1 < ‖z‖}`:

* `ConformalAreaTheorem.gronwall_area_theorem`: if `g : ℂ → ℂ` is injective on
  `{z : ℂ | 1 < ‖z‖}` and has Laurent expansion
  `g z = z + ∑' n : ℕ, b (n + 1) * z ^ (-(n + 1 : ℤ))` on `{z : ℂ | 1 < ‖z‖}`, then
  `Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2)` and
  `∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 ≤ 1`.
-/

namespace ConformalAreaTheorem

open Complex Real MeasureTheory Filter Topology

noncomputable section

/-- From pointwise convergence of `∑ b (n + 1) z ^ (-(n + 1 : ℤ))` on `{1 < ‖z‖}`,
deduce a geometric bound `‖b (n + 1)‖ ≤ M * r₀ ^ (n + 1)` for any `r₀ > 1`. -/
lemma coeff_bound_of_hasSum {b : ℕ → ℂ} {g : ℂ → ℂ}
    (hg_sum : ∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n : ℕ => b (n + 1) * z ^ (-(n + 1 : ℤ))) (g z - z))
    {r₀ : ℝ} (hr₀ : 1 < r₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖b (n + 1)‖ ≤ M * r₀ ^ (n + 1) := by
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  have hsum := (hg_sum (r₀ : ℂ) (by simpa [Complex.norm_real, abs_of_pos hr₀_pos] using hr₀)).summable
  have htend : Tendsto (fun n : ℕ => ‖b (n + 1) * (r₀ : ℂ) ^ (-(n + 1 : ℤ))‖) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  have hev : ∀ᶠ n in atTop, ‖b (n + 1) * (r₀ : ℂ) ^ (-(n + 1 : ℤ))‖ ≤ 1 :=
    htend.eventually (Iic_mem_nhds zero_lt_one)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let M : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun n => ‖b (n + 1) * (r₀ : ℂ) ^ (-(n + 1 : ℤ))‖)
  refine ⟨M, le_trans zero_le_one (le_max_left _ _), fun n => ?_⟩
  have hterm : ‖b (n + 1) * (r₀ : ℂ) ^ (-(n + 1 : ℤ))‖ ≤ M := by
    by_cases hn : n ≤ N
    · exact le_trans (Finset.le_sup' (fun k => ‖b (k + 1) * (r₀ : ℂ) ^ (-(k + 1 : ℤ))‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_right _ _)
    · exact le_trans (hN n (Nat.le_of_not_ge hn)) (le_max_left _ _)
  rw [norm_mul, Complex.norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos,
    zpow_neg, show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast,
    mul_inv_le_iff₀ (pow_pos hr₀_pos (n + 1))] at hterm
  exact hterm

/-- `{z : ℂ | r < ‖z‖}` is preconnected for any `r : ℝ`. -/
lemma isPreconnected_norm_gt (r : ℝ) : IsPreconnected {z : ℂ | r < ‖z‖} := by
  by_cases hr : r < 0
  · have huniv : {z : ℂ | r < ‖z‖} = Set.univ := by
      ext z
      simp only [Set.mem_univ, iff_true]
      exact hr.trans_le (norm_nonneg z)
    rw [huniv]
    exact isPreconnected_univ
  · push Not at hr
    refine IsPathConnected.isConnected ?_ |>.isPreconnected
    refine ⟨((r + 1 : ℝ) : ℂ), ?_, fun z hz => ?_⟩
    · show r < ‖((r + 1 : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · -- Connect `((r + 1 : ℝ) : ℂ)` to `((‖z‖ : ℝ) : ℂ)` along the positive real ray,
      -- then `((‖z‖ : ℝ) : ℂ)` to `z` along the circle `‖z‖ * exp (I * t * arg z)`.
      have hz_pos : 0 < ‖z‖ := hr.trans_lt hz
      have h1 : JoinedIn {w : ℂ | r < ‖w‖} ((r + 1 : ℝ) : ℂ) ((‖z‖ : ℝ) : ℂ) := by
        refine ⟨⟨⟨fun t => (((1 - (t : ℝ)) * (r + 1) + (t : ℝ) * ‖z‖ : ℝ) : ℂ), by continuity⟩,
          by simp, by simp⟩, fun t => ?_⟩
        show r < ‖(((1 - (t : ℝ)) * (r + 1) + (t : ℝ) * ‖z‖ : ℝ) : ℂ)‖
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hz' : r < ‖z‖ := hz
        have hpos : 0 < (1 - (t : ℝ)) * 1 + (t : ℝ) * (‖z‖ - r) := by
          by_cases ht : (t : ℝ) = 0
          · simp [ht]
          · have : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
            nlinarith
        have hval : r < (1 - (t : ℝ)) * (r + 1) + (t : ℝ) * ‖z‖ := by linarith
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.trans_lt hval)]
        exact hval
      have h2 : JoinedIn {w : ℂ | r < ‖w‖} ((‖z‖ : ℝ) : ℂ) z := by
        refine ⟨⟨⟨fun t => (‖z‖ : ℂ) * Complex.exp (Complex.I * ((t : ℝ) * Complex.arg z)),
          by continuity⟩, by simp, ?_⟩, fun t => ?_⟩
        · simp [mul_comm Complex.I]
        · show r < ‖(‖z‖ : ℂ) * Complex.exp (Complex.I * ((t : ℝ) * Complex.arg z))‖
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz_pos]
          have hnorm_exp : ‖Complex.exp (Complex.I * ((t : ℝ) * Complex.arg z))‖ = 1 := by
            have : Complex.I * ((t : ℝ) * Complex.arg z) =
                (((t : ℝ) * Complex.arg z : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hnorm_exp, mul_one]
          exact hz
      exact h1.trans h2

/-- Term-by-term differentiation of `g z = z + ∑' n, b (n + 1) * z ^ (-(n + 1 : ℤ))`
on `{z : ℂ | 1 < ‖z‖}`. -/
lemma hasDerivAt_laurent {b : ℕ → ℂ} {g : ℂ → ℂ}
    (hg_sum : ∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n : ℕ => b (n + 1) * z ^ (-(n + 1 : ℤ))) (g z - z))
    {z : ℂ} (hz : 1 < ‖z‖) :
    HasDerivAt g
      (1 - ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * b (n + 1) * z ^ (-(n + 2 : ℤ))) z := by
  obtain ⟨r₀, hr₀_gt, hr₀_lt⟩ := exists_between hz
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hr₀_lt
  obtain ⟨M, hM_nonneg, hM⟩ := coeff_bound_of_hasSum hg_sum hr₀_gt
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt
  have hr_pos : 0 < r := hr₀_pos.trans hr_gt
  let u : ℕ → ℝ := fun n => M * r⁻¹ * (((n + 1 : ℕ) : ℝ) * (r₀ / r) ^ (n + 1))
  have hu : Summable u := by
    have hq_norm : ‖r₀ / r‖ < 1 := by
      rw [Real.norm_of_nonneg (div_pos hr₀_pos hr_pos).le]
      exact (div_lt_one hr_pos).mpr hr_gt
    have hgeom := summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
    have hgeom_shift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (r₀ / r) ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr (by simpa [pow_one] using hgeom)
    exact hgeom_shift.mul_left (M * r⁻¹)
  let t : Set ℂ := {w : ℂ | r < ‖w‖}
  have ht_open : IsOpen t := isOpen_lt continuous_const continuous_norm
  have ht_conn : IsPreconnected t := isPreconnected_norm_gt r
  let fn : ℕ → ℂ → ℂ := fun n w => b (n + 1) * w ^ (-(n + 1 : ℤ))
  let fn' : ℕ → ℂ → ℂ := fun n w => -(((n + 1 : ℕ) : ℂ) * b (n + 1) * w ^ (-(n + 2 : ℤ)))
  have hfn_deriv : ∀ n w, w ∈ t → HasDerivAt (fn n) (fn' n w) w := by
    intro n w hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (hr_pos.trans hw)
    have hzp := hasDerivAt_zpow (-(n + 1 : ℤ)) w (Or.inl hw_ne)
    convert hzp.const_mul (b (n + 1)) using 1
    simp only [fn', Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
    have hexp : -(n + 1 : ℤ) - 1 = -(n + 2 : ℤ) := by omega
    rw [hexp]
    push_cast
    ring_nf
  have hfn_bd : ∀ n w, w ∈ t → ‖fn' n w‖ ≤ u n := by
    intro n w hw
    have hw_pos : 0 < ‖w‖ := hr_pos.trans hw
    simp only [fn', norm_neg, norm_mul, Complex.norm_natCast, norm_zpow]
    rw [zpow_neg, show (↑n + 2 : ℤ) = ((n + 2 : ℕ) : ℤ) by omega, zpow_natCast]
    have hpow_le : (‖w‖ ^ (n + 2))⁻¹ ≤ (r ^ (n + 2))⁻¹ :=
      inv_anti₀ (pow_pos hr_pos (n + 2)) (pow_le_pow_left₀ hr_pos.le (le_of_lt hw) (n + 2))
    calc ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ * (‖w‖ ^ (n + 2))⁻¹
        ≤ ((n + 1 : ℕ) : ℝ) * (M * r₀ ^ (n + 1)) * (r ^ (n + 2))⁻¹ := by
          gcongr
          exact hM n
      _ = u n := by
          simp only [u, pow_succ, div_eq_mul_inv, mul_inv]
          ring
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu ht_open ht_conn hfn_deriv hfn_bd
    hr_lt (hg_sum z hz).summable hr_lt
  have hev : (fun w => w + ∑' n : ℕ, fn n w) =ᶠ[𝓝 z] g := by
    filter_upwards [ht_open.mem_nhds hr_lt] with w hw
    have hw_gt : 1 < ‖w‖ := (hr₀_gt.trans hr_gt).trans hw
    rw [(hg_sum w hw_gt).tsum_eq]
    ring
  have hsum_deriv : HasDerivAt (fun w => w + ∑' n : ℕ, fn n w)
      (1 + ∑' n : ℕ, fn' n z) z := (hasDerivAt_id z).add htsum_deriv
  have hfinal := hsum_deriv.congr_of_eventuallyEq hev.symm
  convert hfinal using 1
  have hsummable_fn' : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * b (n + 1) * z ^ (-(n + 2 : ℤ))) := by
    refine Summable.of_norm_bounded hu fun n => ?_
    simpa [fn', norm_neg] using hfn_bd n z hr_lt
  simp only [fn', tsum_neg, sub_eq_add_neg]

/-- Orthogonality of `θ ↦ exp (I * (k : ℤ) * θ)` on `(-π, π)` and `(0, 2 * π)`. -/
lemma integral_exp_I_int_mul_Ioo {a b : ℝ} (hab : b - a = 2 * π) (k : ℤ) :
    ∫ θ in a..b, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [hab]
  · have hne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    simp [hk]
    have hint := integral_exp_mul_complex (a := a) (b := b) hne
    have hsimp : (∫ x in a..b, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
        (Complex.exp (Complex.I * (k : ℂ) * (b : ℂ)) -
         Complex.exp (Complex.I * (k : ℂ) * (a : ℂ))) / (Complex.I * (k : ℂ)) := by
      simpa [mul_assoc] using hint
    rw [hsimp, sub_eq_zero.mpr ?_, zero_div]
    have hb_eq : (b : ℂ) = (a : ℂ) + 2 * π := by
      have : b = a + 2 * π := by linarith
      rw [this]; push_cast; ring
    rw [hb_eq, mul_add, Complex.exp_add]
    have hper : Complex.exp (Complex.I * (k : ℂ) * (2 * π)) = 1 := by
      have harg : Complex.I * (k : ℂ) * (2 * π) = (k : ℂ) * (2 * π * Complex.I) := by ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hper, mul_one]

/-- Orthogonality / Parseval inner product for finite trigonometric polynomials on `(a, b)`
with `b - a = 2 * π`. -/
lemma integral_trig_sum_mul_conj {a₀ b₀ : ℝ} (hab : b₀ - a₀ = 2 * π)
    (S : Finset ℤ) (c d : ℤ → ℂ) :
    ∫ θ in a₀..b₀,
      (∑ k ∈ S, c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) *
      star (∑ k ∈ S, d k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      (2 * π : ℂ) * ∑ k ∈ S, c k * star (d k) := by
  have hexp : ∀ θ : ℝ,
      (∑ k ∈ S, c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) *
      star (∑ k ∈ S, d k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      ∑ k ∈ S, ∑ k' ∈ S, c k * star (d k') *
        Complex.exp (Complex.I * ((k - k' : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    have hconj : star (Complex.exp (Complex.I * (k' : ℂ) * (θ : ℂ))) =
        Complex.exp (-Complex.I * (k' : ℂ) * (θ : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]
    rw [star_mul, hconj]
    calc (c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) *
          (Complex.exp (-Complex.I * (k' : ℂ) * (θ : ℂ)) * star (d k'))
        = (c k * star (d k')) *
          (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
           Complex.exp (-Complex.I * (k' : ℂ) * (θ : ℂ))) := by ring
      _ = (c k * star (d k')) * Complex.exp (Complex.I * ((k - k' : ℤ) : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
  simp_rw [hexp]
  have hint_sum_fin : ∀ (A : Finset ℤ) (F : ℤ → ℝ → ℂ),
      (∀ x ∈ A, IntervalIntegrable (F x) volume a₀ b₀) →
      (∫ θ in a₀..b₀, ∑ x ∈ A, F x θ) = ∑ x ∈ A, ∫ θ in a₀..b₀, F x θ := by
    intro A F hF
    classical
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih =>
      simp only [Finset.sum_insert hx]
      have hadd := intervalIntegral.integral_add (hF x (Finset.mem_insert_self _ _))
        (IntervalIntegrable.sum A fun y hy => hF y (Finset.mem_insert_of_mem hy))
      simp only [Finset.sum_apply] at hadd
      rw [hadd, ih fun y hy => hF y (Finset.mem_insert_of_mem hy)]
  rw [hint_sum_fin S (fun k θ => ∑ k' ∈ S, c k * star (d k') *
      Complex.exp (Complex.I * ((k - k' : ℤ) : ℂ) * (θ : ℂ)))
    fun k _ => Continuous.intervalIntegrable (by continuity) a₀ b₀]
  have hinner : ∀ k ∈ S,
      (∫ θ in a₀..b₀, ∑ k' ∈ S, c k * star (d k') *
        Complex.exp (Complex.I * ((k - k' : ℤ) : ℂ) * (θ : ℂ))) =
      (2 * π : ℂ) * (c k * star (d k)) := by
    intro k hk
    rw [hint_sum_fin S _ fun _ _ => Continuous.intervalIntegrable (by continuity) a₀ b₀]
    have hdiag : ∀ k' ∈ S,
        (∫ θ in a₀..b₀, c k * star (d k') *
          Complex.exp (Complex.I * ((k - k' : ℤ) : ℂ) * (θ : ℂ))) =
        if k = k' then (2 * π : ℂ) * (c k * star (d k)) else 0 := by
      intro k' _
      rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul_Ioo hab (k - k')]
      by_cases hkk' : k = k'
      · subst hkk'
        simp [mul_comm]
      · have hsub : k - k' ≠ 0 := sub_ne_zero.mpr hkk'
        simp [hkk', hsub]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq]
    simp [hk]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- Uniform bound on partial sums of the derivative series on `{w : ℂ | ρ = ‖w‖}` for `1 < ρ`. -/
lemma deriv_laurent_uniform {b : ℕ → ℂ} {g : ℂ → ℂ}
    (hg_sum : ∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n : ℕ => b (n + 1) * z ^ (-(n + 1 : ℤ))) (g z - z))
    {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ (u : ℕ → ℝ), Summable u ∧
      ∀ (n : ℕ) (θ : ℝ),
        ‖((n + 1 : ℕ) : ℂ) * b (n + 1) *
          ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(n + 2 : ℤ))‖ ≤ u n := by
  obtain ⟨r₀, hr₀_gt, hr₀_lt⟩ := exists_between hρ
  obtain ⟨M, hM_nonneg, hM⟩ := coeff_bound_of_hasSum hg_sum hr₀_gt
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt
  have hρ_pos : 0 < ρ := hr₀_pos.trans hr₀_lt
  refine ⟨fun n => M * ρ⁻¹ * (((n + 1 : ℕ) : ℝ) * (r₀ / ρ) ^ (n + 1)), ?_, fun n θ => ?_⟩
  · have hq_norm : ‖r₀ / ρ‖ < 1 := by
      rw [Real.norm_of_nonneg (div_pos hr₀_pos hρ_pos).le]
      exact (div_lt_one hρ_pos).mpr hr₀_lt
    have hgeom := summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
    have hgeom_shift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (r₀ / ρ) ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr (by simpa [pow_one] using hgeom)
    exact hgeom_shift.mul_left (M * ρ⁻¹)
  · have hnorm_z : ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
        show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_zpow, hnorm_z,
      zpow_neg, show (↑n + 2 : ℤ) = ((n + 2 : ℕ) : ℤ) by omega, zpow_natCast]
    calc ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ * (ρ ^ (n + 2))⁻¹
        ≤ ((n + 1 : ℕ) : ℝ) * (M * r₀ ^ (n + 1)) * (ρ ^ (n + 2))⁻¹ := by
          gcongr; exact hM n
      _ = M * ρ⁻¹ * (((n + 1 : ℕ) : ℝ) * (r₀ / ρ) ^ (n + 1)) := by
          simp only [pow_succ, div_eq_mul_inv, mul_inv]
          ring

/-- Parseval identity on the circle `‖z‖ = ρ` (`1 < ρ`) for `‖deriv g z‖ ^ 2`:
`∫ θ in (-π)..π, ‖deriv g (ρ * exp (I * θ))‖ ^ 2 =
  2 * π * (1 + ∑' n, (n + 1)^2 * ‖b (n + 1)‖^2 * ρ^(-(2*(n+1)+2)))`. -/
lemma circle_integral_norm_deriv_sq {b : ℕ → ℂ} {g : ℂ → ℂ}
    (hg_sum : ∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n : ℕ => b (n + 1) * z ^ (-(n + 1 : ℤ))) (g z - z))
    {ρ : ℝ} (hρ : 1 < ρ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * ρ ^ (-(2 * (n + 1) + 2 : ℤ))) ∧
    ∫ θ in (-π)..π, ‖deriv g ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 =
      2 * π * (1 + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * ρ ^ (-(2 * (n + 1) + 2 : ℤ))) := by
  obtain ⟨u, hu, hu_bd⟩ := deriv_laurent_uniform hg_sum hρ
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  -- First prove summability of the square series from `hu`
  have hsq_summable : Summable (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * ρ ^ (-(2 * (n + 1) + 2 : ℤ))) := by
    have hu_nonneg : ∀ n, 0 ≤ u n := fun n => le_trans (norm_nonneg _) (hu_bd n 0)
    have hle_sq : Summable (fun n => u n * u n) := by
      have hev : ∀ᶠ n in atTop, u n ≤ 1 := hu.tendsto_atTop_zero.eventually (Iic_mem_nhds zero_lt_one)
      rw [eventually_atTop] at hev
      obtain ⟨N₀, hN₀⟩ := hev
      let C : ℝ := max 1 ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩ u)
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hu_nonneg n) (hu_nonneg n))
        (fun n => ?_) (hu.mul_left C)
      have hu_le_C : u n ≤ C := by
        by_cases hn : n ≤ N₀
        · exact le_trans (Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
            (le_max_right _ _)
        · exact le_trans (hN₀ n (Nat.le_of_not_ge hn)) (le_max_left _ _)
      rw [mul_comm C (u n)]
      exact mul_le_mul_of_nonneg_left hu_le_C (hu_nonneg n)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hle_sq
    have hbd0 := hu_bd n 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, norm_mul,
      Complex.norm_natCast, Complex.norm_zpow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ_pos] at hbd0
    have hsq_bd := mul_self_le_mul_self (by positivity) hbd0
    convert hsq_bd using 1
    rw [zpow_neg, zpow_neg, show (↑n + 2 : ℤ) = ((n + 2 : ℕ) : ℤ) by omega,
      show (2 * (↑n + 1) + 2 : ℤ) = ((2 * (n + 1) + 2 : ℕ) : ℤ) by omega,
      zpow_natCast, zpow_natCast]
    have hpow : ρ ^ (2 * (n + 1) + 2) = (ρ ^ (n + 2)) ^ 2 := by
      rw [← pow_mul]; ring_nf
    rw [hpow]
    ring
  refine ⟨hsq_summable, ?_⟩
  -- Define partial sums `S N θ`
  let z : ℝ → ℂ := fun θ => (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hz_norm : ∀ θ, ‖z θ‖ = ρ := fun θ => by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
      show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  let term : ℕ → ℝ → ℂ := fun n θ =>
    ((n + 1 : ℕ) : ℂ) * b (n + 1) * (z θ) ^ (-(n + 2 : ℤ))
  let S : ℕ → ℝ → ℂ := fun N θ => 1 - ∑ n ∈ Finset.range N, term n θ
  have hS_tend : ∀ θ, Tendsto (fun N => ‖S N θ‖ ^ 2) atTop (𝓝 (‖deriv g (z θ)‖ ^ 2)) := by
    intro θ
    have hd := (hasDerivAt_laurent hg_sum (by rw [hz_norm θ]; exact hρ)).deriv
    have hterm_sum : Summable (fun n => term n θ) :=
      Summable.of_norm_bounded hu fun n => hu_bd n θ
    have hS_lim : Tendsto (fun N => S N θ) atTop (𝓝 (deriv g (z θ))) := by
      rw [hd]
      exact tendsto_const_nhds.sub hterm_sum.hasSum.tendsto_sum_nat
    exact (hS_lim.norm).pow 2
  -- Uniform bound `‖S N θ‖ ^ 2 ≤ (1 + ∑' n, u n) ^ 2`
  have hS_bd : ∀ N θ, ‖‖S N θ‖ ^ 2‖ ≤ (1 + ∑' n, u n) ^ 2 := by
    intro N θ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖S N θ‖ ≤ 1 + ‖∑ n ∈ Finset.range N, term n θ‖ := by
          simpa [S, sub_eq_add_neg] using norm_add_le (1 : ℂ) (-∑ n ∈ Finset.range N, term n θ)
      _ ≤ 1 + ∑ n ∈ Finset.range N, ‖term n θ‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ 1 + ∑ n ∈ Finset.range N, u n := by
          gcongr with n _; exact hu_bd n θ
      _ ≤ 1 + ∑' n, u n := by
          gcongr; exact hu.sum_le_tsum (Finset.range N) (fun n _ => le_trans (norm_nonneg _) (hu_bd n 0))
  have hS_cont_c : ∀ N, Continuous (S N) := by
    intro N
    refine continuous_const.sub ?_
    induction N with
    | zero => simp [continuous_const]
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      refine ih.add (continuous_const.mul (Continuous.zpow₀ (by continuity) _ fun θ =>
        Or.inl (norm_pos_iff.mp (by rw [hz_norm θ]; exact hρ_pos))))
  have hS_cont : ∀ N, Continuous (fun θ => ‖S N θ‖ ^ 2) :=
    fun N => ((hS_cont_c N).norm).pow 2
  have hint_tend : Tendsto (fun N => ∫ θ in (-π)..π, ‖S N θ‖ ^ 2) atTop
      (𝓝 (∫ θ in (-π)..π, ‖deriv g (z θ)‖ ^ 2)) := by
    have hle_pi : -π ≤ π := by linarith [Real.pi_pos]
    simp_rw [intervalIntegral.integral_of_le hle_pi]
    refine tendsto_integral_of_dominated_convergence
      (fun _ => (1 + ∑' n, u n) ^ 2)
      (fun N => (hS_cont N).aestronglyMeasurable)
      integrableOn_const
      (fun N => Filter.Eventually.of_forall fun θ => hS_bd N θ)
      (Filter.Eventually.of_forall fun θ => hS_tend θ)
  -- Compute `∫ θ in (-π)..π, ‖S N θ‖ ^ 2` for each `N`
  have hint_N : ∀ N : ℕ, ∫ θ in (-π)..π, ‖S N θ‖ ^ 2 =
      2 * π * (1 + ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * ρ ^ (-(2 * (n + 1) + 2 : ℤ))) := by
    intro N
    -- Write `‖S N θ‖ ^ 2 = (S N θ * star (S N θ)).re`
    have heq_re : ∀ θ, (‖S N θ‖ ^ 2 : ℝ) = (S N θ * star (S N θ)).re := fun θ => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [heq_re]
    have hcont_c : Continuous (fun θ => S N θ * star (S N θ)) :=
      (hS_cont_c N).mul (continuous_star.comp (hS_cont_c N))
    simp_rw [← Complex.reCLM_apply]
    rw [Complex.reCLM.intervalIntegral_comp_comm (hcont_c.intervalIntegrable (-π) π),
      Complex.reCLM_apply]
    let K : Finset ℤ := insert 0 ((Finset.range N).image fun n : ℕ => -(n + 2 : ℤ))
    let coeff : ℤ → ℂ := fun k =>
      if k = 0 then 1
      else -(((-(k + 2)).toNat + 1 : ℕ) : ℂ) * b (((-(k + 2)).toNat + 1)) *
        (ρ : ℂ) ^ k
    have hSN_eq : ∀ θ : ℝ, S N θ =
        ∑ k ∈ K, coeff k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
      intro θ
      have hdisj : (0 : ℤ) ∉ (Finset.range N).image (fun n : ℕ => -(n + 2 : ℤ)) := by
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
        intro n _ hn; omega
      rw [Finset.sum_insert hdisj]
      have h0 : coeff 0 * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ)) = 1 := by
        simp [coeff]
      dsimp only [S]
      rw [h0, sub_eq_add_neg, add_right_inj]
      have hinj : Set.InjOn (fun n : ℕ => -(n + 2 : ℤ)) (Finset.range N) := by
        intro n₁ _ n₂ _ h; dsimp at h; omega
      rw [Finset.sum_image hinj, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hne0 : -(n + 2 : ℤ) ≠ 0 := by omega
      have hnat : ((-( -(n + 2 : ℤ) + 2)).toNat) = n := by omega
      simp only [coeff, hne0, ↓reduceIte, hnat, term, z]
      rw [mul_zpow, ← Complex.exp_intCast_mul]
      push_cast; ring_nf
    simp_rw [hSN_eq]
    have hpi : π - (-π) = 2 * π := by ring
    rw [integral_trig_sum_mul_conj hpi K coeff coeff]
    have hdisj : (0 : ℤ) ∉ (Finset.range N).image (fun n : ℕ => -(n + 2 : ℤ)) := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro n _ hn; omega
    rw [Finset.sum_insert hdisj]
    have hc0 : coeff 0 * star (coeff 0) = 1 := by simp [coeff]
    rw [hc0]
    have hinj : Set.InjOn (fun n : ℕ => -(n + 2 : ℤ)) (Finset.range N) := by
      intro n₁ _ n₂ _ h; dsimp at h; omega
    rw [Finset.sum_image hinj]
    have hterm_re : ∀ n ∈ Finset.range N,
        coeff (-(n + 2 : ℤ)) * star (coeff (-(n + 2 : ℤ))) =
        (((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * ρ ^ (-(2 * (n + 1) + 2 : ℤ)) : ℂ) := by
      intro n _
      have hne0 : -(n + 2 : ℤ) ≠ 0 := by omega
      have hnat : ((-( -(n + 2 : ℤ) + 2)).toNat) = n := by omega
      simp only [coeff, hne0, ↓reduceIte, hnat]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_zpow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hρ_pos]
      push_cast
      have hpow_z : ((ρ : ℂ) ^ (-(n + 2 : ℤ))) ^ 2 =
          ((ρ ^ (-(2 * (n + 1) + 2 : ℤ)) : ℝ) : ℂ) := by
        rw [← zpow_natCast, ← zpow_mul]
        rw [show (-(n + 2 : ℤ)) * ((2 : ℕ) : ℤ) = -(2 * (n + 1) + 2 : ℤ) by omega]
        push_cast
        rfl
      rw [mul_pow, mul_pow, hpow_z]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm_re]
    have hsum_re : ((2 * π : ℂ) * (1 + ∑ n ∈ Finset.range N,
        (((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * ρ ^ (-(2 * (n + 1) + 2 : ℤ)) : ℂ))).re =
        2 * π * (1 + ∑ n ∈ Finset.range N,
          ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * ρ ^ (-(2 * (n + 1) + 2 : ℤ))) := by
      norm_cast
    exact hsum_re
  have hrhs_tend : Tendsto (fun N => 2 * π * (1 + ∑ n ∈ Finset.range N,
      ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * ρ ^ (-(2 * (n + 1) + 2 : ℤ)))) atTop
      (𝓝 (2 * π * (1 + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * ρ ^ (-(2 * (n + 1) + 2 : ℤ))))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add hsq_summable.hasSum.tendsto_sum_nat)
  exact tendsto_nhds_unique hint_tend (hrhs_tend.congr fun N => (hint_N N).symm)

/-- Determinant of a `ℂ`-linear multiplication `z ↦ c * z` viewed as an `ℝ`-linear map on `ℂ`. -/
lemma det_mul_restrictScalars (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  have h1 : (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ) = ((c • LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) := by
    ext x; simp [mul_comm]
  rw [ContinuousLinearMap.det, h1, LinearMap.det_restrictScalars, LinearMap.det_smul,
    Module.finrank_self, pow_one, LinearMap.det_id, mul_one, Algebra.norm_complex_eq]
  exact Complex.normSq_eq_norm_sq c

/-- Area of the image of the open annulus `A = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}` under `g`:
`volume (g '' A) = ENNReal.ofReal (π * (R^2 - r^2)) + ∑' n, ENNReal.ofReal (π * (n + 1) * ‖b (n + 1)‖^2 * (r^(-2*(n+1)) - R^(-2*(n+1))))`. -/
lemma annulus_area {b : ℕ → ℂ} {g : ℂ → ℂ}
    (hg_sum : ∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n : ℕ => b (n + 1) * z ^ (-(n + 1 : ℤ))) (g z - z))
    (hg_inj : Set.InjOn g {z : ℂ | 1 < ‖z‖})
    {r R : ℝ} (hr : 1 < r) (hrR : r < R) :
    volume (g '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}) =
      ENNReal.ofReal (π * (R ^ 2 - r ^ 2)) +
        ∑' n : ℕ, ENNReal.ofReal (π * ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
          (r ^ (-(2 * (n + 1) : ℤ)) - R ^ (-(2 * (n + 1) : ℤ)))) := by
  let A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_sub : A ⊆ {z : ℂ | 1 < ‖z‖} := fun z hz => hr.trans hz.1
  have h_vol : volume (g '' A) = ∫⁻ z in A, ENNReal.ofReal (‖deriv g z‖ ^ 2) := by
    have hf' : ∀ z ∈ A, HasFDerivWithinAt g
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ) A z := by
      intro z hz
      exact (hasDerivAt_laurent hg_sum (hA_sub hz)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ |>.hasFDerivWithinAt
    have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA_open.measurableSet
      hf' (hg_inj.mono hA_sub) (fun _ => 1)
    simp only [setLIntegral_one, mul_one] at hcov
    rw [hcov]
    refine setLIntegral_congr_fun hA_open.measurableSet (fun z _ => ?_)
    rw [det_mul_restrictScalars, abs_of_nonneg (sq_nonneg _)]
  rw [h_vol]
  -- Apply polar coordinates `Complex.lintegral_comp_polarCoord_symm`
  rw [← lintegral_indicator hA_open.measurableSet]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π := rfl
  rw [htarget]
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hprod_eq :
      (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
        ENNReal.ofReal p.1 • A.indicator (fun w => ENNReal.ofReal (‖deriv g w‖ ^ 2))
          (Complex.polarCoord.symm p)) =
      ∫⁻ p in Set.Ioo r R ×ˢ Set.Ioo (-π) π,
        ENNReal.ofReal p.1 *
          ENNReal.ofReal (‖deriv g ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))‖ ^ 2) := by
    have hs1 : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π) :=
      measurableSet_Ioi.prod measurableSet_Ioo
    have hs2 : MeasurableSet (Set.Ioo r R ×ˢ Set.Ioo (-π) π) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    rw [← lintegral_indicator hs1, ← lintegral_indicator hs2]
    congr 1
    ext ⟨ρ, θ⟩
    by_cases hθ : θ ∈ Set.Ioo (-π) π
    · by_cases hρ_pos : 0 < ρ
      · by_cases hρ_mem : ρ ∈ Set.Ioo r R
        · have hsymm_eq : Complex.polarCoord.symm (ρ, θ) =
              (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
            rw [Complex.polarCoord_symm_apply, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
            push_cast
            rfl
          have hsymm_in : Complex.polarCoord.symm (ρ, θ) ∈ A := by
            show r < ‖Complex.polarCoord.symm (ρ, θ)‖ ∧ ‖Complex.polarCoord.symm (ρ, θ)‖ < R
            rw [Complex.norm_polarCoord_symm, abs_of_pos hρ_pos]
            exact hρ_mem
          rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hρ_pos, hθ⟩), Set.indicator_of_mem hsymm_in,
            Set.indicator_of_mem (Set.mem_prod.mpr ⟨hρ_mem, hθ⟩), hsymm_eq, smul_eq_mul]
        · have hsymm_not : Complex.polarCoord.symm (ρ, θ) ∉ A := by
            show ¬ (r < ‖Complex.polarCoord.symm (ρ, θ)‖ ∧ ‖Complex.polarCoord.symm (ρ, θ)‖ < R)
            rw [Complex.norm_polarCoord_symm, abs_of_pos hρ_pos]
            exact hρ_mem
          rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hρ_pos, hθ⟩), Set.indicator_of_notMem hsymm_not,
            smul_zero, Set.indicator_of_notMem (fun h => hρ_mem (Set.mem_prod.mp h).1)]
      · have hρ_not : ¬ (ρ ∈ Set.Ioo r R) := fun h => hρ_pos (hr_pos.trans h.1)
        simp [Set.mem_prod, hθ, hρ_pos, hρ_not]
    · simp [Set.mem_prod, hθ]
  rw [hprod_eq]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  rw [← Measure.prod_restrict, lintegral_prod]
  swap
  · refine ((ENNReal.measurable_ofReal.comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp ((Measurable.norm ?_).pow_const 2))).aemeasurable
    exact (measurable_deriv g).comp (by fun_prop)
  -- Now evaluate the inner integral over `θ ∈ Set.Ioo (-π) π` for each `ρ ∈ Set.Ioo r R`
  have hinner : ∀ ρ ∈ Set.Ioo r R,
      (∫⁻ θ in Set.Ioo (-π) π,
        ENNReal.ofReal ρ *
          ENNReal.ofReal (‖deriv g ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)) =
      ENNReal.ofReal (2 * π * ρ) +
        ∑' n : ℕ, ENNReal.ofReal (2 * π * ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 *
          ρ ^ (-(2 * (n + 1) + 1 : ℤ))) := by
    intro ρ hρ_mem
    have hρ : 1 < ρ := hr.trans hρ_mem.1
    have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
    have hm1 : Measurable (fun θ : ℝ =>
        ENNReal.ofReal (‖deriv g ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        ((Measurable.norm ((measurable_deriv g).comp (by fun_prop))).pow_const 2)
    rw [lintegral_const_mul (ENNReal.ofReal ρ) hm1]
    obtain ⟨hsq_sum, hcirc⟩ := circle_integral_norm_deriv_sq hg_sum hρ
    have hint_on : IntegrableOn (fun θ : ℝ =>
        ‖deriv g ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) (Set.Ioo (-π) π) := by
      obtain ⟨u, hu, hu_bd⟩ := deriv_laurent_uniform hg_sum hρ
      have hmeas : Measurable (fun θ : ℝ =>
          ‖deriv g ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) :=
        (Measurable.norm ((measurable_deriv g).comp (by fun_prop))).pow_const 2
      have hbd : ∀ θ : ℝ, ‖‖deriv g ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2‖ ≤
          (1 + ∑' n, u n) ^ 2 := by
        intro θ
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        have hz_gt : 1 < ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
            show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hρ
        rw [(hasDerivAt_laurent hg_sum hz_gt).deriv]
        have hsum_term : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * b (n + 1) *
            ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(n + 2 : ℤ))) :=
          Summable.of_norm_bounded hu fun n => hu_bd n θ
        have hu_nonneg : ∀ n, 0 ≤ u n := fun n => le_trans (norm_nonneg _) (hu_bd n 0)
        calc ‖1 - ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * b (n + 1) *
              ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(n + 2 : ℤ))‖
            ≤ ‖(1 : ℂ)‖ + ‖∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * b (n + 1) *
              ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(n + 2 : ℤ))‖ := norm_sub_le _ _
          _ = 1 + ‖∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * b (n + 1) *
              ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(n + 2 : ℤ))‖ := by simp
          _ ≤ 1 + ∑' n : ℕ, ‖((n + 1 : ℕ) : ℂ) * b (n + 1) *
              ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(n + 2 : ℤ))‖ := by
              gcongr; exact norm_tsum_le_tsum_norm hsum_term.norm
          _ ≤ 1 + ∑' n : ℕ, u n := by
              linarith [hsum_term.norm.tsum_le_tsum (fun n => hu_bd n θ) hu]
      exact (Measure.integrableOn_of_bounded (measure_Ioo_lt_top.ne) hmeas.aestronglyMeasurable
        (M := (1 + ∑' n, u n) ^ 2) (Filter.Eventually.of_forall hbd))
    have hlint_eq : (∫⁻ θ in Set.Ioo (-π) π,
        ENNReal.ofReal (‖deriv g ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)) =
        ENNReal.ofReal (∫ θ in (-π)..π,
          ‖deriv g ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [integral_Ioc_eq_integral_Ioo]
      exact (ofReal_integral_eq_lintegral_ofReal hint_on
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
    rw [hlint_eq, hcirc, ← ENNReal.ofReal_mul hρ_pos.le]
    have hmul_eq : ρ * (2 * π * (1 + ∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * ρ ^ (-(2 * (n + 1) + 2 : ℤ)))) =
        2 * π * ρ + ∑' n : ℕ, 2 * π * ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 *
          ρ ^ (-(2 * (n + 1) + 1 : ℤ)) := by
      rw [mul_add, mul_one, mul_add, ← mul_assoc ρ (2 * π), mul_comm ρ (2 * π),
        mul_assoc (2 * π) ρ, ← tsum_mul_left, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun n => ?_
      have hpow : ρ * ρ ^ (-(2 * (n + 1) + 2 : ℤ)) = ρ ^ (-(2 * (n + 1) + 1 : ℤ)) := by
        rw [← zpow_one_add₀ hρ_pos.ne']
        rw [show 1 + -(2 * (n + 1) + 2 : ℤ) = -(2 * (n + 1) + 1 : ℤ) by omega]
      calc 2 * π * (ρ * (((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * ρ ^ (-(2 * (n + 1) + 2 : ℤ))))
          = 2 * π * ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * (ρ * ρ ^ (-(2 * (n + 1) + 2 : ℤ))) := by
            ring
        _ = 2 * π * ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * ρ ^ (-(2 * (n + 1) + 1 : ℤ)) := by
            rw [hpow]
    rw [hmul_eq, ENNReal.ofReal_add (by positivity) (tsum_nonneg fun n => by positivity),
      ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
    exact (hsq_sum.mul_left (2 * π * ρ)).congr fun n => by
      have hpow : ρ * ρ ^ (-(2 * (n + 1) + 2 : ℤ)) = ρ ^ (-(2 * (n + 1) + 1 : ℤ)) := by
        rw [← zpow_one_add₀ hρ_pos.ne']
        rw [show 1 + -(2 * (n + 1) + 2 : ℤ) = -(2 * (n + 1) + 1 : ℤ) by omega]
      calc 2 * π * ρ * (((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * ρ ^ (-(2 * (n + 1) + 2 : ℤ)))
          = 2 * π * ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * (ρ * ρ ^ (-(2 * (n + 1) + 2 : ℤ))) := by
            ring
        _ = 2 * π * ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 * ρ ^ (-(2 * (n + 1) + 1 : ℤ)) := by
            rw [hpow]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  have hm2 : Measurable (fun ρ : ℝ => ENNReal.ofReal (2 * π * ρ)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)
  rw [lintegral_add_left hm2]
  rw [lintegral_tsum (fun n => (by fun_prop : Measurable fun ρ : ℝ =>
    ENNReal.ofReal (2 * π * ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 *
      ρ ^ (-(2 * (n + 1) + 1 : ℤ)))).aemeasurable)]
  congr 1
  · -- `∫⁻ ρ in Set.Ioo r R, ENNReal.ofReal (2 * π * ρ) = ENNReal.ofReal (π * (R ^ 2 - r ^ 2))`
    have hint_r : IntegrableOn (fun ρ : ℝ => 2 * π * ρ) (Set.Ioo r R) :=
      (Continuous.continuousOn (by continuity)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r ?_]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrR.le]
      have hval : ∫ ρ in r..R, 2 * π * ρ = π * (R ^ 2 - r ^ 2) := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      rw [hval]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      exact mul_nonneg (by positivity) (hr_pos.trans hρ.1).le
  · refine tsum_congr fun n => ?_
    have hint_n : IntegrableOn (fun ρ : ℝ => 2 * π * ((n + 1 : ℕ) : ℝ) ^ 2 * ‖b (n + 1)‖ ^ 2 *
        ρ ^ (-(2 * (n + 1) + 1 : ℤ))) (Set.Ioo r R) := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioo_subset_Icc_self
      refine continuousOn_const.mul (ContinuousOn.zpow₀ continuousOn_id _ fun ρ hρ => Or.inl ?_)
      exact (hr_pos.trans_le hρ.1).ne'
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n ?_]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrR.le]
      rw [intervalIntegral.integral_const_mul]
      have hne_neg1 : (-(2 * (n + 1) + 1 : ℤ)) ≠ -1 := by omega
      have hnot0 : (0 : ℝ) ∉ Set.uIcc r R := by
        rw [Set.uIcc_of_le hrR.le]
        exact fun h => hr_pos.not_ge h.1
      rw [integral_zpow (Or.inr ⟨hne_neg1, hnot0⟩)]
      have hexp1 : -(2 * (n + 1) + 1 : ℤ) + 1 = -(2 * (n + 1) : ℤ) := by omega
      rw [hexp1]
      congr 1
      have hcast : ((-(2 * (n + 1) + 1 : ℤ) : ℤ) : ℝ) + 1 = -2 * ((n + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]
      have hne0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hne0]
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hρ_pos : 0 < ρ := hr_pos.trans hρ.1
      positivity

private lemma real_zpow_sq (R : ℝ) (k : ℤ) : (R ^ k) ^ 2 = R ^ (2 * k) := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm]; rfl

private lemma signed_area_term_n (R : ℝ) (b : ℂ) (n : ℕ) :
    (-Complex.I * ((n + 1 : ℕ) : ℂ) * b * (R : ℂ) ^ (-(n + 1 : ℤ))) *
      star (b * (R : ℂ) ^ (-(n + 1 : ℤ))) =
      -Complex.I * ((((n + 1 : ℕ) : ℝ) * ‖b‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ)) : ℝ) : ℂ) := by
  have hconj_R : star ((R : ℂ) ^ (-(n + 1 : ℤ))) = (R : ℂ) ^ (-(n + 1 : ℤ)) := by
    rw [Complex.star_def, map_zpow₀, Complex.conj_ofReal]
  rw [star_mul, hconj_R]
  have hpow_z : ((R : ℂ) ^ (-(n + 1 : ℤ))) ^ 2 = ((R ^ (-(2 * (n + 1) : ℤ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_pow, real_zpow_sq, mul_neg]
  calc (-Complex.I * ((n + 1 : ℕ) : ℂ) * b * (R : ℂ) ^ (-(n + 1 : ℤ))) *
        ((R : ℂ) ^ (-(n + 1 : ℤ)) * star b)
      = -Complex.I * ((n + 1 : ℕ) : ℂ) * (b * star b) *
        ((R : ℂ) ^ (-(n + 1 : ℤ))) ^ 2 := by ring
    _ = -Complex.I * ((((n + 1 : ℕ) : ℝ) * ‖b‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ)) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hpow_z]
        push_cast; ring

private lemma continuous_range_sum {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (f : ℕ → α → β) (hf : ∀ n, Continuous (f n)) (N : ℕ) :
    Continuous (fun x => ∑ n ∈ Finset.range N, f n x) := by
  induction N with
  | zero => simp [continuous_const]
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact Continuous.add ih (hf N)

private lemma circle_integral_signed_area_partial (R : ℝ) (hR_pos : 0 < R) (b : ℕ → ℂ) (N : ℕ) :
    let z : ℝ → ℂ := fun θ => (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let γ : ℝ → ℂ := fun θ => z θ + ∑ n ∈ Finset.range N, b (n + 1) * (z θ) ^ (-(n + 1 : ℤ))
    let δ : ℝ → ℂ := fun θ =>
      Complex.I * (z θ - ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * b (n + 1) * (z θ) ^ (-(n + 1 : ℤ)))
    ∫ θ in (0 : ℝ)..(2 * π), (star (γ θ) * δ θ).im =
      2 * π * (R ^ 2 - ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ))) := by
  intro z γ δ
  have hz_norm : ∀ θ, ‖z θ‖ = R := fun θ => by
    simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
      show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  have hz_cont : Continuous z :=
    continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hγc : Continuous γ := hz_cont.add
    (continuous_range_sum (fun n θ => b (n + 1) * (z θ) ^ (-(n + 1 : ℤ)))
      (fun n => continuous_const.mul (Continuous.zpow₀ hz_cont _ fun θ =>
        Or.inl (norm_pos_iff.mp (by rw [hz_norm θ]; exact hR_pos)))) N)
  have hδc : Continuous δ := continuous_const.mul (hz_cont.sub
    (continuous_range_sum (fun n θ => ((n + 1 : ℕ) : ℂ) * b (n + 1) * (z θ) ^ (-(n + 1 : ℤ)))
      (fun n => continuous_const.mul (Continuous.zpow₀ hz_cont _ fun θ =>
        Or.inl (norm_pos_iff.mp (by rw [hz_norm θ]; exact hR_pos)))) N))
  have hcont_c : Continuous (fun θ => δ θ * star (γ θ)) := hδc.mul (continuous_star.comp hγc)
  have him_comm : (∫ θ in (0 : ℝ)..(2 * π), (star (γ θ) * δ θ).im) =
      (∫ θ in (0 : ℝ)..(2 * π), δ θ * star (γ θ)).im := by
    simp_rw [mul_comm (star (γ _)) (δ _)]
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm
      (hcont_c.intervalIntegrable 0 (2 * π))]
    rfl
  rw [him_comm]
  let K : Finset ℤ := insert 1 ((Finset.range N).image fun n : ℕ => -(n + 1 : ℤ))
  let c₁ : ℤ → ℂ := fun k =>
    if k = 1 then Complex.I * (R : ℂ)
    else -Complex.I * (((-k - 1).toNat + 1 : ℕ) : ℂ) * b ((-k - 1).toNat + 1) * (R : ℂ) ^ k
  let c₂ : ℤ → ℂ := fun k =>
    if k = 1 then (R : ℂ)
    else b ((-k - 1).toNat + 1) * (R : ℂ) ^ k
  have hdisj : (1 : ℤ) ∉ (Finset.range N).image (fun n : ℕ => -(n + 1 : ℤ)) := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro n _ hn; omega
  have hinj : Set.InjOn (fun n : ℕ => -(n + 1 : ℤ)) (Finset.range N) := by
    intro n₁ _ n₂ _ h; dsimp at h; omega
  have hδ_eq : ∀ θ : ℝ, δ θ = ∑ k ∈ K, c₁ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
    intro θ
    rw [Finset.sum_insert hdisj, Finset.sum_image hinj]
    have h1 : c₁ 1 * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) = Complex.I * z θ := by
      simp [c₁, z, mul_assoc]
    dsimp only [δ]
    rw [mul_sub, h1, sub_eq_add_neg, add_right_inj, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hne1 : -(n + 1 : ℤ) ≠ 1 := by omega
    have hnat : (-(-(n + 1 : ℤ)) - 1).toNat = n := by omega
    simp only [c₁, hne1, ↓reduceIte, hnat, z]
    rw [mul_zpow, ← Complex.exp_intCast_mul]
    push_cast; ring_nf
  have hγ_eq : ∀ θ : ℝ, γ θ = ∑ k ∈ K, c₂ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
    intro θ
    rw [Finset.sum_insert hdisj, Finset.sum_image hinj]
    have h1 : c₂ 1 * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) = z θ := by
      simp [c₂, z]
    dsimp only [γ]
    rw [h1, add_right_inj]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hne1 : -(n + 1 : ℤ) ≠ 1 := by omega
    have hnat : (-(-(n + 1 : ℤ)) - 1).toNat = n := by omega
    simp only [c₂, hne1, ↓reduceIte, hnat, z]
    rw [mul_zpow, ← Complex.exp_intCast_mul]
    push_cast; ring_nf
  simp_rw [hδ_eq, hγ_eq]
  rw [integral_trig_sum_mul_conj (by ring : 2 * π - 0 = 2 * π) K c₁ c₂]
  rw [Finset.sum_insert hdisj, Finset.sum_image hinj]
  have hterm1 : c₁ 1 * star (c₂ 1) = Complex.I * ((R ^ 2 : ℝ) : ℂ) := by
    dsimp only [c₁, c₂]
    simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  have hterm_n : ∀ n ∈ Finset.range N,
      c₁ (-(n + 1 : ℤ)) * star (c₂ (-(n + 1 : ℤ))) =
      -Complex.I * ((((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ)) : ℝ) : ℂ) := by
    intro n _
    have hne1 : -(n + 1 : ℤ) ≠ 1 := by omega
    have hnat : (-(-(n + 1 : ℤ)) - 1).toNat = n := by omega
    simp only [c₁, c₂, hne1, ↓reduceIte, hnat]
    exact signed_area_term_n R (b (n + 1)) n
  rw [hterm1, Finset.sum_congr rfl hterm_n, ← Finset.mul_sum]
  have hsum_cast : (∑ n ∈ Finset.range N,
      ((((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ)) : ℝ) : ℂ)) =
      ((∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
        R ^ (-(2 * (n + 1) : ℤ)) : ℝ) : ℂ) :=
    (Complex.ofReal_sum (Finset.range N)
      (fun n => ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ)))).symm
  rw [hsum_cast]
  have him_gen : ∀ (S_N : ℝ),
      ((2 * (π : ℂ)) * (Complex.I * ((R ^ 2 : ℝ) : ℂ) + -Complex.I * (S_N : ℂ))).im =
      2 * π * (R ^ 2 - S_N) := by
    intro S_N
    have : (2 * (π : ℂ)) * (Complex.I * ((R ^ 2 : ℝ) : ℂ) + -Complex.I * (S_N : ℂ)) =
        ((2 * π * (R ^ 2 - S_N) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  exact him_gen _

/-- Parseval identity for the signed area integral `(1 / 2) ∫ θ in 0..2*π, Im(conj(γ θ) * γ' θ)`:
`= π * (R ^ 2 - ∑' n, (n + 1) * ‖b (n + 1)‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ)))`. -/
lemma circle_integral_signed_area {b : ℕ → ℂ} {g : ℂ → ℂ}
    (hg_sum : ∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n : ℕ => b (n + 1) * z ^ (-(n + 1 : ℤ))) (g z - z))
    {R : ℝ} (hR : 1 < R) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ))) ∧
    (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * π),
        (star (g ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
          (Complex.I * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            deriv g ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))).im =
      π * (R ^ 2 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ))) := by
  obtain ⟨r₀, hr₀_gt, hr₀_lt⟩ := exists_between hR
  obtain ⟨M, hM_nonneg, hM⟩ := coeff_bound_of_hasSum hg_sum hr₀_gt
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt
  have hR_pos : 0 < R := hr₀_pos.trans hr₀_lt
  have hq_norm : ‖r₀ / R‖ < 1 := by
    rw [Real.norm_of_nonneg (div_pos hr₀_pos hR_pos).le]
    exact (div_lt_one hR_pos).mpr hr₀_lt
  let u₀ : ℕ → ℝ := fun n => M * (r₀ / R) ^ (n + 1)
  have hu₀ : Summable u₀ := by
    have hgeom := summable_geometric_of_lt_one (div_pos hr₀_pos hR_pos).le
      ((div_lt_one hR_pos).mpr hr₀_lt)
    exact ((summable_nat_add_iff 1).mpr hgeom).mul_left M
  let u₁ : ℕ → ℝ := fun n => M * (((n + 1 : ℕ) : ℝ) * (r₀ / R) ^ (n + 1))
  have hu₁ : Summable u₁ := by
    have hgeom := summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
    have hgeom_shift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (r₀ / R) ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr (by simpa [pow_one] using hgeom)
    exact hgeom_shift.mul_left M
  -- Summability of `(n + 1) * ‖b (n + 1)‖ ^ 2 * R ^ (-(2 * (n + 1)))`
  have hsum_area : Summable (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ))) := by
    have hu₀_le : ∀ n, ‖b (n + 1)‖ * R ^ (-(n + 1 : ℤ)) ≤ u₀ n := fun n => by
      rw [zpow_neg, show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
      calc ‖b (n + 1)‖ * (R ^ (n + 1))⁻¹
          ≤ (M * r₀ ^ (n + 1)) * (R ^ (n + 1))⁻¹ := by gcongr; exact hM n
        _ = u₀ n := by simp [u₀, div_eq_mul_inv]; ring
    have hu₀_ev : ∀ᶠ n in atTop, u₀ n ≤ 1 :=
      hu₀.tendsto_atTop_zero.eventually (Iic_mem_nhds zero_lt_one)
    rw [eventually_atTop] at hu₀_ev
    obtain ⟨N₀, hN₀⟩ := hu₀_ev
    let C : ℝ := max 1 ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩ u₀)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hu₁.mul_left C)
    have h1 : ‖b (n + 1)‖ * R ^ (-(n + 1 : ℤ)) ≤ C := by
      refine (hu₀_le n).trans ?_
      by_cases hn : n ≤ N₀
      · exact le_trans (Finset.le_sup' u₀ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
          (le_max_right _ _)
      · exact le_trans (hN₀ n (Nat.le_of_not_ge hn)) (le_max_left _ _)
    have h2 : ((n + 1 : ℕ) : ℝ) * (‖b (n + 1)‖ * R ^ (-(n + 1 : ℤ))) ≤ u₁ n := by
      rw [zpow_neg, show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
      calc ((n + 1 : ℕ) : ℝ) * (‖b (n + 1)‖ * (R ^ (n + 1))⁻¹)
          ≤ ((n + 1 : ℕ) : ℝ) * (M * r₀ ^ (n + 1) * (R ^ (n + 1))⁻¹) := by
            gcongr; exact hM n
        _ = u₁ n := by simp [u₁, div_eq_mul_inv]; ring
    have hmul := mul_le_mul h1 h2 (by positivity) (le_trans zero_le_one (le_max_left _ _))
    convert hmul using 1
    rw [zpow_neg, zpow_neg, show (2 * (↑n + 1) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) by omega,
      show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast]
    have hpow : R ^ (2 * (n + 1)) = (R ^ (n + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
    rw [hpow]
    ring
  refine ⟨hsum_area, ?_⟩
  let z : ℝ → ℂ := fun θ => (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hz_norm : ∀ θ, ‖z θ‖ = R := fun θ => by
    simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
      show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  let γ : ℕ → ℝ → ℂ := fun N θ => z θ + ∑ n ∈ Finset.range N, b (n + 1) * (z θ) ^ (-(n + 1 : ℤ))
  let δ : ℕ → ℝ → ℂ := fun N θ =>
    Complex.I * (z θ - ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * b (n + 1) * (z θ) ^ (-(n + 1 : ℤ)))
  let γ_lim : ℝ → ℂ := fun θ => g (z θ)
  let δ_lim : ℝ → ℂ := fun θ => Complex.I * z θ * deriv g (z θ)
  have hγ_bd : ∀ N θ, ‖γ N θ‖ ≤ R + ∑' n, u₀ n := by
    intro N θ
    calc ‖γ N θ‖ ≤ ‖z θ‖ + ∑ n ∈ Finset.range N, ‖b (n + 1) * (z θ) ^ (-(n + 1 : ℤ))‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
      _ ≤ R + ∑ n ∈ Finset.range N, u₀ n := by
          gcongr with n _
          · rw [hz_norm θ]
          · rw [norm_mul, Complex.norm_zpow, hz_norm θ, zpow_neg,
              show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
            calc ‖b (n + 1)‖ * (R ^ (n + 1))⁻¹
                ≤ (M * r₀ ^ (n + 1)) * (R ^ (n + 1))⁻¹ := by gcongr; exact hM n
              _ = u₀ n := by simp [u₀, div_eq_mul_inv]; ring
      _ ≤ R + ∑' n, u₀ n := by
          gcongr; exact hu₀.sum_le_tsum (Finset.range N) (fun n _ => by simp [u₀]; positivity)
  have hδ_bd : ∀ N θ, ‖δ N θ‖ ≤ R + ∑' n, u₁ n := by
    intro N θ
    calc ‖δ N θ‖ = ‖z θ - ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * b (n + 1) * (z θ) ^ (-(n + 1 : ℤ))‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ ‖z θ‖ + ∑ n ∈ Finset.range N, ‖((n + 1 : ℕ) : ℂ) * b (n + 1) * (z θ) ^ (-(n + 1 : ℤ))‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_sum_le _ _)
      _ ≤ R + ∑ n ∈ Finset.range N, u₁ n := by
          gcongr with n _
          · rw [hz_norm θ]
          · rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_zpow, hz_norm θ, zpow_neg,
              show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
            calc ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ * (R ^ (n + 1))⁻¹
                ≤ ((n + 1 : ℕ) : ℝ) * (M * r₀ ^ (n + 1)) * (R ^ (n + 1))⁻¹ := by
                  gcongr; exact hM n
              _ = u₁ n := by simp [u₁, div_eq_mul_inv]; ring
      _ ≤ R + ∑' n, u₁ n := by
          gcongr; exact hu₁.sum_le_tsum (Finset.range N) (fun n _ => by simp [u₁]; positivity)
  have hγ_tend : ∀ θ, Tendsto (fun N => γ N θ) atTop (𝓝 (γ_lim θ)) := by
    intro θ
    have hs := (hg_sum (z θ) (by rw [hz_norm θ]; exact hR)).tendsto_sum_nat
    have hs' := (tendsto_const_nhds (x := z θ)).add hs
    rw [add_sub_cancel] at hs'
    exact hs'
  have hδ_tend : ∀ θ, Tendsto (fun N => δ N θ) atTop (𝓝 (δ_lim θ)) := by
    intro θ
    have hd := (hasDerivAt_laurent hg_sum (by rw [hz_norm θ]; exact hR)).deriv
    have hsum_w : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * b (n + 1) * (z θ) ^ (-(n + 2 : ℤ))) := by
      refine Summable.of_norm_bounded (hu₁.mul_left R⁻¹) fun n => ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_zpow, hz_norm θ, zpow_neg,
        show (↑n + 2 : ℤ) = ((n + 2 : ℕ) : ℤ) by omega, zpow_natCast]
      calc ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ * (R ^ (n + 2))⁻¹
          ≤ ((n + 1 : ℕ) : ℝ) * (M * r₀ ^ (n + 1)) * (R ^ (n + 2))⁻¹ := by gcongr; exact hM n
        _ = R⁻¹ * u₁ n := by simp only [u₁, pow_succ, div_eq_mul_inv, mul_inv]; ring
    have hmul_eq : δ_lim θ = Complex.I * (z θ - ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * b (n + 1) * (z θ) ^ (-(n + 1 : ℤ))) := by
      dsimp only [δ_lim]
      rw [hd, mul_assoc, mul_sub, mul_one]
      congr 2
      rw [← hsum_w.tsum_mul_left (z θ)]
      refine tsum_congr fun n => ?_
      have hz_ne : z θ ≠ 0 := norm_pos_iff.mp (by rw [hz_norm θ]; exact hR_pos)
      rw [mul_left_comm (z θ) (((n + 1 : ℕ) : ℂ) * b (n + 1)),
        ← zpow_one_add₀ hz_ne, show (1 : ℤ) + -(n + 2 : ℤ) = -(n + 1 : ℤ) by omega]
    rw [hmul_eq]
    have hsum_z : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * b (n + 1) * (z θ) ^ (-(n + 1 : ℤ))) := by
      refine Summable.of_norm_bounded hu₁ fun n => ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_zpow, hz_norm θ, zpow_neg,
        show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
      calc ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ * (R ^ (n + 1))⁻¹
          ≤ ((n + 1 : ℕ) : ℝ) * (M * r₀ ^ (n + 1)) * (R ^ (n + 1))⁻¹ := by gcongr; exact hM n
        _ = u₁ n := by simp [u₁, div_eq_mul_inv]; ring
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hsum_z.hasSum.tendsto_sum_nat)
  have hz_cont : Continuous z :=
    continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hγc_all : ∀ N, Continuous (γ N) := fun N =>
    hz_cont.add
      (continuous_range_sum (fun n θ => b (n + 1) * (z θ) ^ (-(n + 1 : ℤ)))
        (fun n => continuous_const.mul (Continuous.zpow₀ hz_cont _ fun θ =>
          Or.inl (norm_pos_iff.mp (by rw [hz_norm θ]; exact hR_pos)))) N)
  have hδc_all : ∀ N, Continuous (δ N) := fun N =>
    continuous_const.mul (hz_cont.sub
      (continuous_range_sum (fun n θ => ((n + 1 : ℕ) : ℂ) * b (n + 1) * (z θ) ^ (-(n + 1 : ℤ)))
        (fun n => continuous_const.mul (Continuous.zpow₀ hz_cont _ fun θ =>
          Or.inl (norm_pos_iff.mp (by rw [hz_norm θ]; exact hR_pos)))) N))
  have hint_tend : Tendsto (fun N => ∫ θ in (0 : ℝ)..(2 * π), (star (γ N θ) * δ N θ).im) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2 * π), (star (γ_lim θ) * δ_lim θ).im)) := by
    have hle_2pi : (0 : ℝ) ≤ 2 * π := by positivity
    have h1 : (fun N => ∫ θ in (0 : ℝ)..(2 * π), (star (γ N θ) * δ N θ).im) =
        (fun N => ∫ θ in Set.Ioc (0 : ℝ) (2 * π), (star (γ N θ) * δ N θ).im) := by
      ext N; exact intervalIntegral.integral_of_le hle_2pi
    rw [h1, intervalIntegral.integral_of_le hle_2pi]
    refine tendsto_integral_of_dominated_convergence
      (fun _ => (R + ∑' n, u₀ n) * (R + ∑' n, u₁ n))
      (fun N => (Complex.continuous_im.comp ((continuous_star.comp (hγc_all N)).mul (hδc_all N))).aestronglyMeasurable)
      integrableOn_const
      (fun N => Filter.Eventually.of_forall fun θ => ?_)
      (Filter.Eventually.of_forall fun θ => ((hγ_tend θ).star.mul (hδ_tend θ)).im)
    rw [Real.norm_eq_abs]
    calc |(star (γ N θ) * δ N θ).im| ≤ ‖star (γ N θ) * δ N θ‖ := Complex.abs_im_le_norm _
      _ = ‖γ N θ‖ * ‖δ N θ‖ := by rw [norm_mul, norm_star]
      _ ≤ (R + ∑' n, u₀ n) * (R + ∑' n, u₁ n) :=
          mul_le_mul (hγ_bd N θ) (hδ_bd N θ) (norm_nonneg _) (by positivity)
  have hint_N : ∀ N : ℕ, ∫ θ in (0 : ℝ)..(2 * π), (star (γ N θ) * δ N θ).im =
      2 * π * (R ^ 2 - ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ))) :=
    fun N => circle_integral_signed_area_partial R hR_pos b N
  have hrhs_tend : Tendsto (fun N => 2 * π * (R ^ 2 - ∑ n ∈ Finset.range N,
      ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ)))) atTop
      (𝓝 (2 * π * (R ^ 2 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ))))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hsum_area.hasSum.tendsto_sum_nat)
  have hint_eq := tendsto_nhds_unique hint_tend (hrhs_tend.congr fun N => (hint_N N).symm)
  dsimp only [γ_lim, δ_lim] at hint_eq
  rw [hint_eq]
  ring

/-- The open annulus `{z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}` is preconnected for `0 ≤ r < R`. -/
lemma isPreconnected_annulus {r R : ℝ} (hr : 0 ≤ r) (_hrR : r < R) :
    IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
  let f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp continuous_fst |>.mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  have him : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} = f '' (Set.Ioo r R ×ˢ Set.univ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_univ,
      and_true, f]
    constructor
    · rintro ⟨hz1, hz2⟩
      refine ⟨(‖z‖, Complex.arg z), ⟨hz1, hz2⟩, ?_⟩
      rw [mul_comm Complex.I (Complex.arg z : ℂ), Complex.norm_mul_exp_arg_mul_I z]
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ1, hρ2⟩, rfl⟩
      have hρ_pos : 0 ≤ ρ := hr.trans hρ1.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos,
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨hρ1, hρ2⟩
  rw [him]
  exact (convex_Ioo r R |>.prod convex_univ).isPreconnected.image f hf_cont.continuousOn

/-- Determinant of the `ℝ`-linear map `(u, v) ↦ Complex.equivRealProd (u * a + v * b)` on `ℝ × ℝ`. -/
lemma det_realProd_linear (a b : ℂ) :
    (LinearMap.det
      ((Complex.equivRealProdCLM.toLinearMap).comp
        (((LinearMap.fst ℝ ℝ ℝ).smulRight a) + ((LinearMap.snd ℝ ℝ ℝ).smulRight b)))) =
      (star a * b).im := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p => ![p.1, p.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (Complex.equivRealProdCLM.toLinearMap).comp
      (((LinearMap.fst ℝ ℝ ℝ).smulRight a) + ((LinearMap.snd ℝ ℝ ℝ).smulRight b))
  have hconj : LinearMap.det T = LinearMap.det (e.symm.conj T) :=
    (LinearMap.det_conj T e.symm).symm
  rw [hconj]
  have hmat := LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)) (e.symm.conj T)
  rw [← hmat, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, LinearEquiv.conj_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e, T,
    LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- For any `r > 1`, the weighted coefficient sum `∑' n, (n + 1) * ‖b (n + 1)‖^2 * r^(-2*(n+1))`
is bounded above by `r^2`, obtained by enclosing `g(A(r, R))` inside the star-like region bounded
by `g(|z| = R)` for large `R`. -/
lemma area_bound_at_radius {b : ℕ → ℂ} {g : ℂ → ℂ}
    (hg_sum : ∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n : ℕ => b (n + 1) * z ^ (-(n + 1 : ℤ))) (g z - z))
    (hg_inj : Set.InjOn g {z : ℂ | 1 < ‖z‖})
    {r : ℝ} (hr : 1 < r) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * r ^ (-(2 * (n + 1) : ℤ)) ≤ r ^ 2 := by
  obtain ⟨r₀, hr₀_gt, hr₀_lt⟩ := exists_between hr
  obtain ⟨M, hM_nonneg, hM⟩ := coeff_bound_of_hasSum hg_sum hr₀_gt
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt
  have hS_sum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) := by
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).add
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
    refine h1.congr fun n => ?_
    push_cast; ring
  set S : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun n => by positivity
  set R : ℝ := max (2 * r + 2) (max (4 * r₀) (max (16 * M * r₀ + 2) (8 * M * r₀ * S + 2)))
  have hR_gt_2r : 2 * r < R := by
    have : 2 * r < 2 * r + 2 := by linarith
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hR_ge_2 : 2 ≤ R := by
    have : 2 ≤ 2 * r + 2 := by linarith
    exact le_trans this (le_max_left _ _)
  have hR_pos : 0 < R := by linarith
  have hR_gt_1 : 1 < R := by linarith
  have hR_ge_4r0 : 4 * r₀ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR_ge_2r0 : 2 * r₀ ≤ R := by linarith
  have hR_ge_16M : 16 * M * r₀ + 2 ≤ R :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hR_ge_8MS : 8 * M * r₀ * S + 2 ≤ R :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let z : ℝ → ℂ := fun θ => (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  let γ : ℝ → ℂ := fun θ => g (z θ)
  have hz_norm : ∀ θ, ‖z θ‖ = R := fun θ => by
    simp [z, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hz_gt_1 : ∀ θ, 1 < ‖z θ‖ := fun θ => by rw [hz_norm θ]; exact hR_gt_1
  have hz_ne : ∀ θ, z θ ≠ 0 := fun θ => norm_pos_iff.mp (by rw [hz_norm θ]; exact hR_pos)
  have hqR_le : r₀ / R ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hqR_nonneg : 0 ≤ r₀ / R := div_nonneg hr₀_pos.le hR_pos.le
  have hqR_lt_1 : r₀ / R < 1 := lt_of_le_of_lt hqR_le (by norm_num)
  -- Bound `‖γ θ - z θ‖ ≤ 1/4`
  have hγ_diff : ∀ θ, ‖γ θ - z θ‖ ≤ 1 / 4 := fun θ => by
    have hsum := hg_sum (z θ) (hz_gt_1 θ)
    have hbd : ∀ n : ℕ, ‖b (n + 1) * (z θ) ^ (-(n + 1 : ℤ))‖ ≤ M * (r₀ / R) ^ (n + 1) := fun n => by
      rw [norm_mul, Complex.norm_zpow, hz_norm θ, zpow_neg,
        show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
      calc ‖b (n + 1)‖ * (R ^ (n + 1))⁻¹
          ≤ (M * r₀ ^ (n + 1)) * (R ^ (n + 1))⁻¹ := by gcongr; exact hM n
        _ = M * (r₀ / R) ^ (n + 1) := by rw [div_pow, div_eq_mul_inv]; ring
    have hsum_maj : Summable (fun n : ℕ => M * (r₀ / R) ^ (n + 1)) :=
      ((summable_geometric_of_lt_one hqR_nonneg hqR_lt_1).mul_left (r₀ / R) |>.congr
        fun n => by rw [pow_succ']).mul_left M
    calc ‖γ θ - z θ‖ = ‖∑' n : ℕ, b (n + 1) * (z θ) ^ (-(n + 1 : ℤ))‖ := by rw [← hsum.tsum_eq]
      _ ≤ ∑' n : ℕ, ‖b (n + 1) * (z θ) ^ (-(n + 1 : ℤ))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum_maj hbd).norm
      _ ≤ ∑' n : ℕ, M * (r₀ / R) ^ (n + 1) :=
          (Summable.of_norm_bounded hsum_maj hbd).norm.tsum_le_tsum hbd hsum_maj
      _ = M * ((r₀ / R) * ∑' n : ℕ, (r₀ / R) ^ n) := by
          rw [← tsum_mul_left, ← tsum_mul_left]
          congr 1; ext n; rw [pow_succ']
      _ = M * ((r₀ / R) * (1 - r₀ / R)⁻¹) := by
          rw [tsum_geometric_of_lt_one hqR_nonneg hqR_lt_1]
      _ ≤ M * ((r₀ / R) * 2) := by
          gcongr
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          linarith
      _ = 2 * M * r₀ / R := by ring
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
  have hγ_norm_gt : ∀ θ, 3 * R / 4 < ‖γ θ‖ := fun θ => by
    have h1 : R - 1 / 4 ≤ ‖γ θ‖ := by
      have := norm_sub_norm_le (z θ) (γ θ)
      rw [norm_sub_rev] at this
      rw [hz_norm θ] at this
      linarith [hγ_diff θ]
    linarith
  -- Bound `‖deriv g (z θ) - 1‖ < 1 / 4`
  have hderiv_diff : ∀ θ, ‖deriv g (z θ) - 1‖ ≤ 1 / 4 := fun θ => by
    have hd := hasDerivAt_laurent hg_sum (hz_gt_1 θ)
    rw [hd.deriv]
    have hbd : ∀ n : ℕ, ‖((n + 1 : ℕ) : ℂ) * b (n + 1) * (z θ) ^ (-(n + 2 : ℤ))‖ ≤
        (M * r₀ / R ^ 2) * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) := fun n => by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_zpow, hz_norm θ, zpow_neg,
        show (↑n + 2 : ℤ) = ((n + 2 : ℕ) : ℤ) by omega, zpow_natCast]
      calc ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ * (R ^ (n + 2))⁻¹
          ≤ ((n + 1 : ℕ) : ℝ) * (M * r₀ ^ (n + 1)) * (R ^ (n + 2))⁻¹ := by gcongr; exact hM n
        _ = (M * r₀ / R ^ 2) * (((n + 1 : ℕ) : ℝ) * (r₀ / R) ^ n) := by
            rw [pow_succ, pow_add, pow_two, div_pow, div_eq_mul_inv]; ring
        _ ≤ (M * r₀ / R ^ 2) * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) := by
            gcongr
    have hsum_maj : Summable (fun n : ℕ => (M * r₀ / R ^ 2) * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n)) :=
      hS_sum.mul_left _
    calc ‖1 - ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * b (n + 1) * (z θ) ^ (-(n + 2 : ℤ)) - 1‖
        = ‖∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * b (n + 1) * (z θ) ^ (-(n + 2 : ℤ))‖ := by
          rw [sub_sub_cancel_left, norm_neg]
      _ ≤ ∑' n : ℕ, ‖((n + 1 : ℕ) : ℂ) * b (n + 1) * (z θ) ^ (-(n + 2 : ℤ))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum_maj hbd).norm
      _ ≤ ∑' n : ℕ, (M * r₀ / R ^ 2) * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) :=
          (Summable.of_norm_bounded hsum_maj hbd).norm.tsum_le_tsum hbd hsum_maj
      _ = (M * r₀ / R ^ 2) * S := tsum_mul_left
      _ ≤ (M * r₀ / R) * S := by
          gcongr
          nlinarith
      _ ≤ 1 / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
  -- Derivative of `γ`
  let γ' : ℝ → ℂ := fun θ => Complex.I * z θ * deriv g (z θ)
  have hγ_deriv : ∀ θ, HasDerivAt γ (γ' θ) θ := fun θ => by
    have hz_d : HasDerivAt z (Complex.I * z θ) θ := by
      have h1 : HasDerivAt (fun t : ℝ => (R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
          ((R : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I * 1))) θ :=
        ((Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).cexp).const_mul (R : ℂ)
      refine h1.congr_deriv ?_
      simp [z]; ring
    exact ((hasDerivAt_laurent hg_sum (hz_gt_1 θ)).scomp θ hz_d).congr_deriv (by
      dsimp only [γ']
      rw [(hasDerivAt_laurent hg_sum (hz_gt_1 θ)).deriv, smul_eq_mul])
  -- Wait: check `comp` syntax above; let's be cleaner:
  -- Actually `HasDerivAt.comp` works directly with `(hasDerivAt_laurent hg_sum (hz_gt_1 θ)).hasDerivAt`!
  -- Let's check `HasDerivAt` for `h θ := γ θ / z θ` and `v θ := θ + (Complex.log (h θ)).im`.
  let h : ℝ → ℂ := fun θ => γ θ / z θ
  have hh_diff : ∀ θ, ‖h θ - 1‖ < 1 / 4 := fun θ => by
    have h1 : h θ - 1 = (γ θ - z θ) / z θ := by
      simp only [h]; rw [div_sub_one (hz_ne θ)]
    rw [h1, norm_div, hz_norm θ, div_lt_iff₀ hR_pos]
    linarith [hγ_diff θ]
  have hh_re : ∀ θ, 0 < (h θ).re := fun θ => by
    have := Complex.abs_re_le_norm (h θ - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    linarith [abs_le.mp (this.trans (hh_diff θ).le), hh_diff θ]
  have hh_slit : ∀ θ, h θ ∈ Complex.slitPlane := fun θ => Or.inl (hh_re θ)
  have him_pos : ∀ θ, 0 < (star (γ θ) * γ' θ).im := fun θ => by
    have hγ_eq : γ θ = z θ * h θ := by simp [h, mul_div_cancel₀ _ (hz_ne θ)]
    set d := deriv g (z θ)
    have hprod : star (γ θ) * γ' θ = ((R ^ 2 : ℝ) : ℂ) * Complex.I * (star (h θ) * d) := by
      calc star (γ θ) * γ' θ
          = star (z θ * h θ) * (Complex.I * z θ * d) := by rw [hγ_eq]
        _ = star (h θ) * (star (z θ) * z θ) * Complex.I * d := by rw [star_mul]; ring
        _ = ((R ^ 2 : ℝ) : ℂ) * Complex.I * (star (h θ) * d) := by
            rw [Complex.star_def, Complex.conj_mul', hz_norm θ, Complex.ofReal_pow]; ring
    have hhd : ‖star (h θ) * d - 1‖ < 5 / 8 := by
      have hsub : star (h θ) * d - 1 = star (h θ) * (d - 1) + (star (h θ) - 1) := by ring
      rw [hsub]
      have hh_norm : ‖h θ‖ < 5 / 4 := by
        calc ‖h θ‖ = ‖(h θ - 1) + 1‖ := by ring_nf
          _ ≤ ‖h θ - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ < 1 / 4 + 1 := by rw [norm_one]; linarith [hh_diff θ]
          _ = 5 / 4 := by norm_num
      have hsh_sub : ‖star (h θ) - 1‖ < 1 / 4 := by
        rw [← star_one ℂ, ← star_sub, norm_star]
        exact hh_diff θ
      calc ‖star (h θ) * (d - 1) + (star (h θ) - 1)‖
          ≤ ‖star (h θ) * (d - 1)‖ + ‖star (h θ) - 1‖ := norm_add_le _ _
        _ = ‖h θ‖ * ‖d - 1‖ + ‖star (h θ) - 1‖ := by rw [norm_mul, norm_star]
        _ < (5 / 4) * (1 / 4) + 1 / 4 := by
            nlinarith [hderiv_diff θ, norm_nonneg (d - 1)]
        _ = 9 / 16 := by norm_num
        _ < 5 / 8 := by norm_num
    have hre_pos : 0 < (star (h θ) * d).re := by
      have := (Complex.abs_re_le_norm (star (h θ) * d - 1)).trans hhd.le
      rw [Complex.sub_re, Complex.one_re] at this
      linarith [(abs_le.mp this).1]
    have him_eq : (((R ^ 2 : ℝ) : ℂ) * Complex.I * (star (h θ) * d)).im =
        R ^ 2 * (star (h θ) * d).re := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, zero_mul, add_zero, zero_add]
    rw [hprod, him_eq]
    exact mul_pos (sq_pos_of_pos hR_pos) hre_pos
  -- Smooth angle function `v θ = θ + (log (h θ)).im`
  let v : ℝ → ℝ := fun θ => θ + (Complex.log (h θ)).im
  have hv_exp : ∀ θ, γ θ = ((‖γ θ‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (v θ : ℂ)) := fun θ => by
    have hlog := Complex.exp_log (Complex.slitPlane_ne_zero (hh_slit θ))
    have hh_polar : h θ = ((‖h θ‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((Complex.log (h θ)).im : ℂ)) := by
      have hnorm : ‖h θ‖ = Real.exp (Complex.log (h θ)).re := by
        conv_lhs => rw [← hlog, ← Complex.re_add_im (Complex.log (h θ)), Complex.exp_add,
          ← Complex.ofReal_exp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc h θ = Complex.exp (Complex.log (h θ)) := hlog.symm
        _ = Complex.exp (((Complex.log (h θ)).re : ℂ) +
              ((Complex.log (h θ)).im : ℂ) * Complex.I) := by
            rw [Complex.re_add_im]
        _ = ((Real.exp (Complex.log (h θ)).re : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((Complex.log (h θ)).im : ℂ)) := by
            rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm ((Complex.log (h θ)).im : ℂ) Complex.I]
        _ = ((‖h θ‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((Complex.log (h θ)).im : ℂ)) := by
            rw [hnorm]
    have hγ_eq : γ θ = z θ * h θ := by simp [h, mul_div_cancel₀ _ (hz_ne θ)]
    have hnorm_γ : ‖γ θ‖ = R * ‖h θ‖ := by
      rw [hγ_eq, norm_mul, hz_norm θ]
    conv_lhs => rw [hγ_eq, hh_polar]
    conv_rhs => rw [hnorm_γ]
    simp only [z, v, Complex.ofReal_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  have hv_per : ∀ θ, v (θ + 2 * π) = v θ + 2 * π := fun θ => by
    have hz_per : z (θ + 2 * π) = z θ := by
      simp [z, Complex.ofReal_add, mul_add, Complex.exp_add,
        show Complex.I * ((2 : ℂ) * ↑π) = 2 * π * Complex.I by ring, Complex.exp_two_pi_mul_I]
    have hγ_per : γ (θ + 2 * π) = γ θ := by simp [γ, hz_per]
    have hh_per : h (θ + 2 * π) = h θ := by simp [h, hγ_per, hz_per]
    simp only [v, hh_per]
    ring
  have hv_deriv : ∀ θ, HasDerivAt v ((star (γ θ) * γ' θ).im / ‖γ θ‖ ^ 2) θ := fun θ => by
    have hh_d : HasDerivAt h ((γ' θ * z θ - γ θ * (Complex.I * z θ)) / z θ ^ 2) θ := by
      have hz_d : HasDerivAt z (Complex.I * z θ) θ := by
        have h1 : HasDerivAt (fun t : ℝ => (R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
            ((R : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I * 1))) θ :=
          ((Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).cexp).const_mul (R : ℂ)
        exact h1.congr_deriv (by simp [z]; ring)
      exact (hγ_deriv θ).div hz_d (hz_ne θ)
    have hlog_d : HasDerivAt (fun t => Complex.log (h t))
        (((γ' θ * z θ - γ θ * (Complex.I * z θ)) / z θ ^ 2) / h θ) θ :=
      ((Complex.hasDerivAt_log (hh_slit θ)).scomp θ hh_d).congr_deriv
        (by rw [smul_eq_mul, mul_comm, inv_mul_eq_div])
    have him_d : HasDerivAt (fun t => (Complex.log (h t)).im)
        ((((γ' θ * z θ - γ θ * (Complex.I * z θ)) / z θ ^ 2) / h θ).im) θ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hlog_d
    have hv_d := (hasDerivAt_id θ).add him_d
    refine hv_d.congr_deriv ?_
    have hγ_ne : γ θ ≠ 0 := norm_pos_iff.mp (by linarith [hγ_norm_gt θ])
    have hquot : ((γ' θ * z θ - γ θ * (Complex.I * z θ)) / z θ ^ 2) / h θ =
        γ' θ / γ θ - Complex.I := by
      simp only [h]
      field_simp [hz_ne θ, hγ_ne]
    rw [hquot]
    have him_eq : (γ' θ / γ θ - Complex.I).im = (star (γ θ) * γ' θ).im / ‖γ θ‖ ^ 2 - 1 := by
      simp only [Complex.sub_im, Complex.I_im, div_eq_mul_inv, Complex.inv_def,
        Complex.normSq_eq_norm_sq, Complex.star_def,
        Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    linarith
  have hv_strictMono : StrictMono v :=
    strictMono_of_deriv_pos fun θ => by
      rw [(hv_deriv θ).deriv]
      exact div_pos (him_pos θ) (sq_pos_of_pos (by linarith [hγ_norm_gt θ]))
  have hv_cont : Continuous v :=
    continuous_iff_continuousAt.mpr fun θ => (hv_deriv θ).continuousAt
  have hv_surj : Function.Surjective v := fun y => by
    have hv_tend_top : Filter.Tendsto v Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun M' => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ((M' - v 0) / (2 * π))
      refine ⟨(N : ℝ) * (2 * π), fun θ hθ => ?_⟩
      have hvN_all : ∀ k : ℕ, v ((k : ℝ) * (2 * π)) = v 0 + (k : ℝ) * (2 * π) := fun k => by
        induction k with
        | zero => simp
        | succ n ih =>
          have heq : ((n + 1 : ℕ) : ℝ) * (2 * π) = (n : ℝ) * (2 * π) + 2 * π := by
            push_cast; ring
          rw [heq, hv_per, ih]
          ring
      have hle : v ((N : ℝ) * (2 * π)) ≤ v θ := hv_strictMono.monotone hθ
      have hvN := hvN_all N
      have hN' : M' - v 0 < (N : ℝ) * (2 * π) := (div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hN
      linarith
    have hv_tend_bot : Filter.Tendsto v Filter.atBot Filter.atBot := by
      refine Filter.tendsto_atBot_atBot.mpr fun M' => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ((v 0 - M') / (2 * π))
      refine ⟨-((N : ℝ) * (2 * π)), fun θ hθ => ?_⟩
      have hvN_all : ∀ k : ℕ, v (-((k : ℝ) * (2 * π))) = v 0 - (k : ℝ) * (2 * π) := fun k => by
        induction k with
        | zero => simp
        | succ n ih =>
          have heq : -(((n + 1 : ℕ) : ℝ) * (2 * π)) + 2 * π = -((n : ℝ) * (2 * π)) := by
            push_cast; ring
          have h1 := hv_per (-(((n + 1 : ℕ) : ℝ) * (2 * π)))
          rw [heq, ih] at h1
          linarith
      have hle : v θ ≤ v (-((N : ℝ) * (2 * π))) := hv_strictMono.monotone hθ
      have hvN := hvN_all N
      have hN' : v 0 - M' < (N : ℝ) * (2 * π) := (div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hN
      linarith
    exact hv_cont.surjective hv_tend_top hv_tend_bot y
  -- Define `Ψ` and `U_R`
  let Ψ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * γ p.2
  let U_R : Set ℂ := {0} ∪ Ψ '' (Set.Ioo 0 1 ×ˢ Set.univ)
  have hball_sub : Metric.ball (0 : ℂ) (3 * R / 4) ⊆ U_R := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    · obtain ⟨θ, hθ⟩ := hv_surj (Complex.arg w)
      refine Or.inr ⟨(‖w‖ / ‖γ θ‖, θ), ⟨⟨div_pos (norm_pos_iff.mpr hw0) (by linarith [hγ_norm_gt θ]),
        (div_lt_one (by linarith [hγ_norm_gt θ])).mpr (hw.trans (hγ_norm_gt θ))⟩, Set.mem_univ _⟩, ?_⟩
      simp only [Ψ]
      conv_lhs => arg 2; rw [hv_exp θ, hθ]
      have hγ_pos : ‖γ θ‖ ≠ 0 := ne_of_gt (by linarith [hγ_norm_gt θ])
      have h1_w : ((‖w‖ / ‖γ θ‖ : ℝ) : ℂ) * ((‖γ θ‖ : ℝ) : ℂ) = ((‖w‖ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hγ_pos]
      rw [← mul_assoc, h1_w, mul_comm Complex.I _, Complex.norm_mul_exp_arg_mul_I w]
  have hΨ_contDiff : ContDiff ℝ 1 Ψ := by
    have hγ_contDiff : ContDiff ℝ 1 γ := by
      have hz_c1 : ContDiff ℝ 1 z :=
        contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
      have hg_diff : DifferentiableOn ℂ g {w : ℂ | 1 < ‖w‖} := fun w hw =>
        (hasDerivAt_laurent hg_sum hw).differentiableAt.differentiableWithinAt
      have hg_an : AnalyticOnNhd ℂ g {w : ℂ | 1 < ‖w‖} :=
        DifferentiableOn.analyticOnNhd hg_diff (isOpen_lt continuous_const continuous_norm)
      have hg_c1 : ∀ θ, ContDiffAt ℝ 1 g (z θ) := fun θ =>
        ((hg_an (z θ) (hz_gt_1 θ)).contDiffAt.restrict_scalars ℝ).of_le le_top
      exact contDiff_iff_contDiffAt.mpr fun θ => (hg_c1 θ).comp θ (hz_c1.contDiffAt)
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hγ_contDiff.comp contDiff_snd)
  have hU_open : IsOpen U_R := by
    have h_im_open : IsOpen (Ψ '' (Set.Ioo 0 1 ×ˢ Set.univ)) := by
      rw [isOpen_iff_mem_nhds]
      rintro w ⟨⟨s, θ⟩, ⟨⟨hs0, hs1⟩, _⟩, rfl⟩
      let F : ℝ × ℝ → ℝ × ℝ := fun p => Complex.equivRealProdCLM (Ψ p)
      have hF_c1 : ContDiffAt ℝ 1 F (s, θ) :=
        Complex.equivRealProdCLM.contDiff.contDiffAt.comp (s, θ) hΨ_contDiff.contDiffAt
      have hF_deriv : HasFDerivAt F
          ((Complex.equivRealProdCLM.toContinuousLinearMap).comp
            (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (γ θ)) +
             ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((s : ℂ) * γ' θ)))) (s, θ) := by
        have hΨ_d : HasFDerivAt Ψ
            (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (γ θ)) +
             ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((s : ℂ) * γ' θ))) (s, θ) := by
          have h1 : HasFDerivAt (fun p : ℝ × ℝ => (p.1 : ℂ))
              (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, θ) :=
            Complex.ofRealCLM.hasFDerivAt.comp (s, θ) (hasFDerivAt_fst)
          have h2 := (hγ_deriv θ).hasFDerivAt.comp (s, θ) hasFDerivAt_snd
          refine (h1.mul h2).congr_fderiv ?_
          apply ContinuousLinearMap.ext; intro ⟨u, v⟩
          simp [Complex.real_smul, smul_eq_mul]; ring
        exact Complex.equivRealProdCLM.hasFDerivAt.comp (s, θ) hΨ_d
      have hstrict : HasStrictFDerivAt F (fderiv ℝ F (s, θ)) (s, θ) := by
        rw [hF_deriv.fderiv]
        exact hF_c1.hasStrictFDerivAt hF_deriv one_ne_zero
      have hinj_f : Function.Injective (fderiv ℝ F (s, θ)) := by
        rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ huv
        have hsub : fderiv ℝ F (s, θ) (u₁ - u₂, v₁ - v₂) = 0 := by
          have hlin := (fderiv ℝ F (s, θ)).map_sub (u₁, v₁) (u₂, v₂)
          rw [huv, sub_self] at hlin
          exact hlin
        rw [hF_deriv.fderiv] at hsub
        have hsub_c : ((u₁ - u₂ : ℝ) : ℂ) * γ θ + ((v₁ - v₂ : ℝ) : ℂ) * ((s : ℂ) * γ' θ) = 0 := by
          have h1 : Complex.equivRealProdCLM
              (((u₁ - u₂ : ℝ) : ℂ) * γ θ + ((v₁ - v₂ : ℝ) : ℂ) * ((s : ℂ) * γ' θ)) = 0 := by
            simpa [smul_eq_mul] using hsub
          exact Complex.equivRealProdCLM.injective (h1.trans (map_zero _).symm)
        have hmul_c : ((u₁ - u₂ : ℝ) : ℂ) * ((‖γ θ‖ ^ 2 : ℝ) : ℂ) +
            ((v₁ - v₂ : ℝ) : ℂ) * ((s : ℂ) * (star (γ θ) * γ' θ)) = 0 := by
          have h1 := congrArg (fun z : ℂ => star (γ θ) * z) hsub_c
          simp only [mul_zero] at h1
          calc ((u₁ - u₂ : ℝ) : ℂ) * ((‖γ θ‖ ^ 2 : ℝ) : ℂ) +
                ((v₁ - v₂ : ℝ) : ℂ) * ((s : ℂ) * (star (γ θ) * γ' θ))
              = (starRingEnd ℂ) (γ θ) * (((u₁ - u₂ : ℝ) : ℂ) * γ θ + ((v₁ - v₂ : ℝ) : ℂ) * ((s : ℂ) * γ' θ)) := by
                  have hconj_eq : (starRingEnd ℂ) (γ θ) * γ θ = ((‖γ θ‖ ^ 2 : ℝ) : ℂ) := by
                    rw [Complex.conj_mul', Complex.ofReal_pow]
                  simp only [Complex.star_def]
                  rw [mul_add, mul_left_comm ((starRingEnd ℂ) (γ θ)) _ (γ θ), hconj_eq]
                  ring
            _ = 0 := by rwa [Complex.star_def] at h1
        have hv0 : v₁ - v₂ = 0 := by
          have him := congrArg Complex.im hmul_c
          simp only [Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero] at him
          have him' : (v₁ - v₂) * (s * (star (γ θ) * γ' θ).im) = 0 := by
            rw [Complex.mul_im]
            linear_combination him
          have hpos : 0 < s * (star (γ θ) * γ' θ).im := mul_pos hs0 (him_pos θ)
          exact (mul_eq_zero.mp him').resolve_right hpos.ne'
        have hu0 : u₁ - u₂ = 0 := by
          rw [hv0, Complex.ofReal_zero, zero_mul, add_zero] at hmul_c
          have hre := congrArg Complex.re hmul_c
          simp only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero] at hre
          have hγ_pos : 0 < ‖γ θ‖ ^ 2 := sq_pos_of_pos (by linarith [hγ_norm_gt θ])
          exact (mul_eq_zero.mp hre).resolve_right hγ_pos.ne'
        ext <;> linarith
      let hequiv_lin : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
        LinearEquiv.ofBijective (fderiv ℝ F (s, θ))
          ⟨hinj_f, LinearMap.injective_iff_surjective.mp hinj_f⟩
      let hequiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
        { toLinearEquiv := hequiv_lin
          continuous_toFun := (fderiv ℝ F (s, θ)).continuous
          continuous_invFun := show Continuous (hequiv_lin.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) from
            LinearMap.continuous_of_finiteDimensional _ }
      have hstrict' : HasStrictFDerivAt F (hequiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (s, θ) := hstrict
      have hnbhd : (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) ∈ 𝓝 (s, θ) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hs0, hs1⟩, trivial⟩
      have him_nbhd : F '' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) ∈ 𝓝 (F (s, θ)) := by
        rw [← hstrict'.map_nhds_eq_of_equiv]
        exact Filter.image_mem_map hnbhd
      have him_eq : Complex.equivRealProdCLM.symm '' (F '' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ)) ∈
          𝓝 (Ψ (s, θ)) := by
        have hopen := Complex.equivRealProdCLM.symm.toHomeomorph.isOpenMap.image_mem_nhds him_nbhd
        simpa [F, ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_symm_apply] using hopen
      refine Filter.mem_of_superset him_eq ?_
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, Complex.equivRealProdCLM.symm_apply_apply _⟩
    have hU_eq : U_R = Metric.ball (0 : ℂ) (3 * R / 4) ∪ Ψ '' (Set.Ioo 0 1 ×ˢ Set.univ) := by
      ext w
      constructor
      · rintro (rfl | hw)
        · exact Or.inl (by simp; positivity)
        · exact Or.inr hw
      · rintro (hw | hw)
        · exact hball_sub hw
        · exact Or.inr hw
    rw [hU_eq]
    exact Metric.isOpen_ball.union h_im_open
  -- Frontier of `U_R`
  have hfront : frontier U_R ⊆ γ '' Set.Icc 0 (2 * π) := by
    intro w hw
    have hw_cl : w ∈ closure U_R := hw.1
    have hw_not : w ∉ U_R := by
      rw [← hU_open.interior_eq]
      exact hw.2
    have hw_not_ball : w ∉ Metric.ball (0 : ℂ) (3 * R / 4) := fun h => hw_not (hball_sub h)
    have hw_norm_ge : 3 * R / 4 ≤ ‖w‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using hw_not_ball
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [mem_closure_iff_seq_limit] at hw_cl
    obtain ⟨u, hu_mem, hu_tend⟩ := hw_cl
    have hu_ne : ∀ᶠ n in Filter.atTop, u n ≠ 0 :=
      hu_tend.eventually_ne hw_ne
    have hex_seq : ∀ᶠ n in Filter.atTop, ∃ p : ℝ × ℝ, p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 (2 * π) ∧
        Ψ p = u n := by
      refine hu_ne.mono fun n hn => ?_
      rcases hu_mem n with h0 | ⟨⟨s, θ⟩, ⟨hs, _⟩, hΨ_eq⟩
      · exact absurd h0 hn
      · obtain ⟨k, hk⟩ : ∃ k : ℤ, θ - (k : ℝ) * (2 * π) ∈ Set.Icc 0 (2 * π) := by
          refine ⟨⌊θ / (2 * π)⌋, ?_⟩
          have h2pi : 0 < 2 * π := by positivity
          have h1 := Int.floor_le (θ / (2 * π))
          have h2 := Int.lt_floor_add_one (θ / (2 * π))
          rw [le_div_iff₀ h2pi] at h1
          rw [div_lt_iff₀ h2pi] at h2
          exact ⟨by linarith, by linarith⟩
        refine ⟨(s, θ - (k : ℝ) * (2 * π)), ⟨⟨hs.1.le, hs.2.le⟩, hk⟩, ?_⟩
        rw [← hΨ_eq]
        dsimp only [Ψ, γ, z]
        congr 3
        have hexp : Complex.exp (Complex.I * ((θ - (k : ℝ) * (2 * π) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (θ : ℂ)) := by
          rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub]
          have hper : Complex.exp (Complex.I * ((k : ℝ) * (2 * π) : ℝ)) = 1 := by
            push_cast
            rw [show Complex.I * ((k : ℂ) * (2 * ↑π)) = (k : ℂ) * (2 * π * Complex.I) by ring]
            exact Complex.exp_int_mul_two_pi_mul_I k
          rw [hper, div_one]
        rw [hexp]
    have hK_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 (2 * π)) :=
      isCompact_Icc.prod isCompact_Icc
    -- Extract a sequence in `K` for large `n`
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hex_seq
    choose p_seq hp_mem hp_eq using fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    obtain ⟨p, hp_K, φ, hφ_mono, hφ_tend⟩ := hK_comp.tendsto_subseq hp_mem
    have hΨ_tend : Filter.Tendsto (fun k => Ψ (p_seq (φ k))) Filter.atTop (𝓝 (Ψ p)) :=
      hΨ_contDiff.continuous.continuousAt.tendsto.comp hφ_tend
    have hu_sub_tend : Filter.Tendsto (fun k => u (φ k + N₀)) Filter.atTop (𝓝 w) :=
      hu_tend.comp ((Filter.tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop)
    have hΨ_sub_eq : (fun k => Ψ (p_seq (φ k))) = (fun k => u (φ k + N₀)) := by
      ext k; exact hp_eq (φ k)
    rw [hΨ_sub_eq] at hΨ_tend
    have hw_eq : Ψ p = w := tendsto_nhds_unique hΨ_tend hu_sub_tend
    rcases p with ⟨s, θ⟩
    rcases hp_K with ⟨⟨hs0, hs1⟩, hθ⟩
    by_cases hs_eq1 : s = 1
    · refine ⟨θ, hθ, ?_⟩
      simpa [Ψ, hs_eq1] using hw_eq
    · exfalso
      have hs_lt1 : s < 1 := lt_of_le_of_ne hs1 hs_eq1
      by_cases hs_eq0 : s = 0
      · apply hw_ne
        simpa [Ψ, hs_eq0] using hw_eq.symm
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_eq0)
        apply hw_not
        exact Or.inr ⟨(s, θ), ⟨⟨hs_pos, hs_lt1⟩, Set.mem_univ _⟩, hw_eq⟩
  -- Annulus image `g '' A ⊆ U_R`
  let A : Set ℂ := {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R}
  have hA_sub : g '' A ⊆ U_R := by
    have hA_conn : IsPreconnected (g '' A) := by
      have hg_cont : ContinuousOn g A := fun w hw =>
        (hasDerivAt_laurent hg_sum (hr.trans hw.1)).continuousAt.continuousWithinAt
      exact (isPreconnected_annulus (zero_le_one.trans hr.le) (by linarith)).image g hg_cont
    have h_disj : Disjoint (g '' A) (frontier U_R) := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, hwA, rfl⟩ hfront_w
      obtain ⟨θ, _, hθ_eq⟩ := hfront hfront_w
      have hw_gt1 : 1 < ‖w‖ := hr.trans hwA.1
      have h_eq := hg_inj hw_gt1 (hz_gt_1 θ) hθ_eq.symm
      have hw_norm : ‖w‖ = R := by rw [h_eq, hz_norm θ]
      linarith [hwA.2]
    have h_sub_union : g '' A ⊆ U_R ∪ (closure U_R)ᶜ := by
      intro w hw
      by_cases hwU : w ∈ U_R
      · exact Or.inl hwU
      · refine Or.inr fun hw_cl => ?_
        apply Set.disjoint_left.mp h_disj hw
        exact ⟨hw_cl, by rwa [hU_open.interior_eq]⟩
    have h_nonempty : (g '' A ∩ U_R).Nonempty := by
      let w₀ : ℂ := ((R / 2 : ℝ) : ℂ)
      have hw₀_norm : ‖w₀‖ = R / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hw₀_A : w₀ ∈ A := ⟨by rw [hw₀_norm]; linarith, by rw [hw₀_norm]; linarith⟩
      have hw₀_gt1 : 1 < ‖w₀‖ := hr.trans hw₀_A.1
      have hw₀_bd : ‖g w₀‖ < 3 * R / 4 := by
        have hsum := hg_sum w₀ hw₀_gt1
        have hq2_le : r₀ / (R / 2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hq2_nonneg : 0 ≤ r₀ / (R / 2) := div_nonneg hr₀_pos.le (by positivity)
        have hq2_lt1 : r₀ / (R / 2) < 1 := lt_of_le_of_lt hq2_le (by norm_num)
        have hbd : ∀ n : ℕ, ‖b (n + 1) * w₀ ^ (-(n + 1 : ℤ))‖ ≤ M * (r₀ / (R / 2)) ^ (n + 1) :=
          fun n => by
            rw [norm_mul, Complex.norm_zpow, hw₀_norm, zpow_neg,
              show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
            calc ‖b (n + 1)‖ * ((R / 2) ^ (n + 1))⁻¹
                ≤ (M * r₀ ^ (n + 1)) * ((R / 2) ^ (n + 1))⁻¹ := by gcongr; exact hM n
              _ = M * (r₀ ^ (n + 1) / (R / 2) ^ (n + 1)) := by
                  rw [div_pow, div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv, mul_inv, inv_inv]; ring
              _ = M * (r₀ / (R / 2)) ^ (n + 1) := by rw [← div_pow]
        have hsum_maj : Summable (fun n : ℕ => M * (r₀ / (R / 2)) ^ (n + 1)) :=
          ((summable_geometric_of_lt_one hq2_nonneg hq2_lt1).mul_left (r₀ / (R / 2)) |>.congr
            fun n => by rw [pow_succ']).mul_left M
        have htail : ‖g w₀ - w₀‖ ≤ 1 / 2 := calc
          ‖g w₀ - w₀‖ = ‖∑' n : ℕ, b (n + 1) * w₀ ^ (-(n + 1 : ℤ))‖ := by rw [← hsum.tsum_eq]
          _ ≤ ∑' n : ℕ, ‖b (n + 1) * w₀ ^ (-(n + 1 : ℤ))‖ :=
              norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum_maj hbd).norm
          _ ≤ ∑' n : ℕ, M * (r₀ / (R / 2)) ^ (n + 1) :=
              (Summable.of_norm_bounded hsum_maj hbd).norm.tsum_le_tsum hbd hsum_maj
          _ = M * ((r₀ / (R / 2)) * ∑' n : ℕ, (r₀ / (R / 2)) ^ n) := by
              rw [← tsum_mul_left, ← tsum_mul_left]; congr 1; ext n; rw [pow_succ']
          _ = M * ((r₀ / (R / 2)) * (1 - r₀ / (R / 2))⁻¹) := by
              rw [tsum_geometric_of_lt_one hq2_nonneg hq2_lt1]
          _ ≤ M * ((r₀ / (R / 2)) * 2) := by
              gcongr; rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
          _ = 4 * M * r₀ / R := by ring
          _ ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
        calc ‖g w₀‖ = ‖(g w₀ - w₀) + w₀‖ := by ring_nf
          _ ≤ ‖g w₀ - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ ≤ 1 / 2 + R / 2 := by rw [hw₀_norm]; linarith
          _ < 3 * R / 4 := by linarith
      exact ⟨g w₀, Set.mem_image_of_mem g hw₀_A, hball_sub (by simpa [Metric.mem_ball, dist_zero_right] using hw₀_bd)⟩
    have h_disj_uv : Disjoint U_R (closure U_R)ᶜ :=
      Set.disjoint_left.mpr fun w hw1 hw2 => hw2 (subset_closure hw1)
    rcases hA_conn.subset_or_subset hU_open isClosed_closure.isOpen_compl h_disj_uv h_sub_union with
      hsub | hsub
    · exact hsub
    · exfalso
      obtain ⟨w, hwA, hwU⟩ := h_nonempty
      exact absurd (subset_closure hwU) (hsub hwA)
  -- Compute `volume U_R`
  have hΨ_inj : Set.InjOn Ψ (Set.Ioo 0 1 ×ˢ Set.Ioo 0 (2 * π)) := by
    rintro ⟨s₁, θ₁⟩ ⟨hs₁, hθ₁⟩ ⟨s₂, θ₂⟩ ⟨hs₂, hθ₂⟩ heq
    simp only [Ψ] at heq
    have hnorm : s₁ * ‖γ θ₁‖ = s₂ * ‖γ θ₂‖ := by
      have := congrArg norm heq
      simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₁.1.le,
        Real.norm_of_nonneg hs₂.1.le] using this
    have hγ₁_pos : 0 < ‖γ θ₁‖ := by linarith [hγ_norm_gt θ₁]
    have hγ₂_pos : 0 < ‖γ θ₂‖ := by linarith [hγ_norm_gt θ₂]
    have hexp : Complex.exp (Complex.I * (v θ₁ : ℂ)) = Complex.exp (Complex.I * (v θ₂ : ℂ)) := by
      have heq' := heq
      rw [hv_exp θ₁, hv_exp θ₂] at heq'
      have hsγ_ne : ((s₁ * ‖γ θ₁‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos hs₁.1 hγ₁_pos).ne'
      have h_eq' : ((s₁ * ‖γ θ₁‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (v θ₁ : ℂ)) =
          ((s₂ * ‖γ θ₂‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (v θ₂ : ℂ)) := by
        push_cast at heq' ⊢; linear_combination heq'
      rw [hnorm] at h_eq'
      have hsγ₂_ne : ((s₂ * ‖γ θ₂‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos hs₂.1 hγ₂_pos).ne'
      exact mul_left_cancel₀ hsγ₂_ne h_eq'
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hk_real : v θ₁ = v θ₂ + (k : ℝ) * (2 * π) := by
      have := congrArg Complex.im hk
      simp [Complex.mul_im] at this
      linarith
    have hv_lo : v θ₂ - 2 * π < v θ₁ := by
      have hlt : θ₂ - 2 * π < θ₁ := by linarith [hθ₁.1, hθ₂.2]
      have h1 := hv_strictMono hlt
      have h2 := hv_per (θ₂ - 2 * π)
      rw [sub_add_cancel] at h2
      linarith
    have hv_hi : v θ₁ < v θ₂ + 2 * π := by
      have hlt : θ₁ < θ₂ + 2 * π := by linarith [hθ₁.2, hθ₂.1]
      have h1 := hv_strictMono hlt
      rw [hv_per θ₂] at h1
      exact h1
    have hk_lt1 : (k : ℝ) < 1 := by
      nlinarith [Real.pi_pos]
    have hk_gt_neg1 : (-1 : ℝ) < (k : ℝ) := by
      nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by
      have hk1 : k < 1 := by exact_mod_cast hk_lt1
      have hk2 : -1 < k := by exact_mod_cast hk_gt_neg1
      omega
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk_real
    have hθ_eq : θ₁ = θ₂ := hv_strictMono.injective hk_real
    subst hθ_eq
    have hs_eq : s₁ = s₂ := mul_right_cancel₀ hγ₁_pos.ne' hnorm
    subst hs_eq
    rfl
  have hU_vol : MeasureTheory.volume U_R =
      ENNReal.ofReal (π * (R ^ 2 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
        R ^ (-(2 * (n + 1) : ℤ)))) := by
    let Q : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 (2 * π)
    have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
    let L : Set ℂ := (fun s : ℝ => (s : ℂ) * γ (2 * π)) '' Set.Ioo 0 1
    have hU_sub : U_R ⊆ Ψ '' Q ∪ ({0} ∪ L) := by
      rintro w (rfl | ⟨⟨s, θ⟩, ⟨hs, _⟩, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · obtain ⟨k, hk⟩ : ∃ k : ℤ, θ - (k : ℝ) * (2 * π) ∈ Set.Ioc 0 (2 * π) := by
          refine ⟨⌈θ / (2 * π)⌉ - 1, ?_⟩
          have h2pi : 0 < 2 * π := by positivity
          have h1 := Int.le_ceil (θ / (2 * π))
          have h2 := Int.ceil_lt_add_one (θ / (2 * π))
          have h1' : θ ≤ (⌈θ / (2 * π)⌉ : ℝ) * (2 * π) := (div_le_iff₀ h2pi).mp h1
          have h2' : ((⌈θ / (2 * π)⌉ : ℝ) - 1) * (2 * π) < θ := by
            have h2_div : (⌈θ / (2 * π)⌉ : ℝ) - 1 < θ / (2 * π) := by linarith
            exact (lt_div_iff₀ h2pi).mp h2_div
          push_cast
          exact ⟨by linarith, by linarith⟩
        have hγ_per : γ (θ - (k : ℝ) * (2 * π)) = γ θ := by
          simp only [γ, z]
          congr 2
          rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub]
          have hper : Complex.exp (Complex.I * ((k : ℝ) * (2 * π) : ℝ)) = 1 := by
            push_cast
            rw [show Complex.I * ((k : ℂ) * (2 * ↑π)) = (k : ℂ) * (2 * π * Complex.I) by ring]
            exact Complex.exp_int_mul_two_pi_mul_I k
          rw [hper, div_one]
        rcases lt_or_eq_of_le hk.2 with hlt | heq
        · exact Or.inl ⟨(s, θ - (k : ℝ) * (2 * π)), ⟨hs, hk.1, hlt⟩, by simp [Ψ, hγ_per]⟩
        · exact Or.inr (Or.inr ⟨s, hs, by simp [Ψ, ← hγ_per, heq]⟩)
    have hL_zero : MeasureTheory.volume L = 0 := by
      have hsub_span : L ⊆ (Submodule.span ℝ {γ (2 * π)} : Set ℂ) := by
        rintro _ ⟨s, _, rfl⟩
        exact Submodule.smul_mem _ s (Submodule.subset_span (Set.mem_singleton _))
      have hprop : Submodule.span ℝ {γ (2 * π)} ≠ ⊤ := by
        intro htop
        have hrank := congrArg (fun V : Submodule ℝ ℂ => Module.finrank ℝ V) htop
        rw [finrank_top, Complex.finrank_real_complex] at hrank
        have hle : Module.finrank ℝ (Submodule.span ℝ {γ (2 * π)}) ≤ 1 :=
          finrank_span_le_card _ |>.trans (by simp)
        omega
      exact MeasureTheory.measure_mono_null hsub_span
        (MeasureTheory.Measure.addHaar_submodule _ _ hprop)
    have hnull_union : MeasureTheory.volume ({0} ∪ L : Set ℂ) = 0 :=
      MeasureTheory.measure_union_null (MeasureTheory.measure_singleton (0 : ℂ)) hL_zero
    have hU_vol_eq : MeasureTheory.volume U_R = MeasureTheory.volume (Ψ '' Q) := by
      refine le_antisymm ?_ (MeasureTheory.measure_mono ?_)
      · calc MeasureTheory.volume U_R
            ≤ MeasureTheory.volume (Ψ '' Q ∪ ({0} ∪ L)) := MeasureTheory.measure_mono hU_sub
          _ ≤ MeasureTheory.volume (Ψ '' Q) + MeasureTheory.volume ({0} ∪ L) :=
              MeasureTheory.measure_union_le _ _
          _ = MeasureTheory.volume (Ψ '' Q) := by rw [hnull_union, add_zero]
      · rintro _ ⟨⟨s, θ⟩, ⟨hs, _⟩, rfl⟩
        exact Or.inr ⟨(s, θ), ⟨hs, Set.mem_univ _⟩, rfl⟩
    rw [hU_vol_eq]
    let F : ℝ × ℝ → ℝ × ℝ := fun p => Complex.equivRealProdCLM (Ψ p)
    have hF_im : F '' Q = Complex.equivRealProdCLM '' (Ψ '' Q) := by
      ext x; simp [F, Set.mem_image]
    have hvp : MeasureTheory.MeasurePreserving Complex.measurableEquivRealProd
        MeasureTheory.volume MeasureTheory.volume :=
      Complex.volume_preserving_equiv_real_prod
    rw [← Set.preimage_image_eq (Ψ '' Q) Complex.measurableEquivRealProd.injective,
      hvp.measure_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding]
    have hF_im' : Complex.measurableEquivRealProd '' (Ψ '' Q) = F '' Q := by
      ext x; simp [F, Set.mem_image]
    rw [hF_im']
    -- Apply change of variables on `F '' Q`
    have hF_deriv : ∀ p ∈ Q, HasFDerivWithinAt F
        ((Complex.equivRealProdCLM.toContinuousLinearMap).comp
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (γ p.2)) +
           ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((p.1 : ℂ) * γ' p.2)))) Q p := by
      intro ⟨s, θ⟩ _
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => (p.1 : ℂ))
          (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, θ) :=
        Complex.ofRealCLM.hasFDerivAt.comp (s, θ) hasFDerivAt_fst
      have h2 := (hγ_deriv θ).hasFDerivAt.comp (s, θ) hasFDerivAt_snd
      have hΨ_d : HasFDerivAt Ψ
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (γ θ)) +
           ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((s : ℂ) * γ' θ))) (s, θ) := by
        refine (h1.mul h2).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro ⟨u, v⟩
        simp [Complex.real_smul, smul_eq_mul]; ring
      exact (Complex.equivRealProdCLM.hasFDerivAt.comp (s, θ) hΨ_d).hasFDerivWithinAt
    have hF_inj : Set.InjOn F Q :=
      (Complex.equivRealProdCLM.injective.comp_injOn hΨ_inj)
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      MeasureTheory.volume hQ_open.measurableSet hF_deriv hF_inj (fun _ => 1)
    simp only [MeasureTheory.setLIntegral_one, mul_one] at hcov
    rw [hcov]
    have hdet_congr : (∫⁻ p in Q, ENNReal.ofReal |((Complex.equivRealProdCLM.toContinuousLinearMap).comp
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (γ p.2)) +
         ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((p.1 : ℂ) * γ' p.2)))).det|) =
        ∫⁻ p in Q, ENNReal.ofReal (p.1 * (star (γ p.2) * γ' p.2).im) := by
      refine MeasureTheory.setLIntegral_congr_fun hQ_open.measurableSet fun ⟨s, θ⟩ hp => ?_
      have hdet_eq := det_realProd_linear (γ θ) ((s : ℂ) * γ' θ)
      have hlin_eq : ((Complex.equivRealProdCLM.toContinuousLinearMap).comp
            (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (γ θ)) +
             ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((s : ℂ) * γ' θ))) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
            (Complex.equivRealProdCLM.toLinearMap).comp
              (((LinearMap.fst ℝ ℝ ℝ).smulRight (γ θ)) + ((LinearMap.snd ℝ ℝ ℝ).smulRight ((s : ℂ) * γ' θ))) := by
        apply LinearMap.ext; intro ⟨u, v⟩
        apply Prod.ext <;> simp [Complex.equivRealProdCLM_apply, Complex.real_smul]
      rw [ContinuousLinearMap.det, hlin_eq, hdet_eq]
      have him_s : (star (γ θ) * ((s : ℂ) * γ' θ)).im = s * (star (γ θ) * γ' θ).im := by
        have : star (γ θ) * ((s : ℂ) * γ' θ) = (s : ℂ) * (star (γ θ) * γ' θ) := by ring
        rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [him_s, abs_of_pos (mul_pos hp.1.1 (him_pos θ))]
    rw [hdet_congr]
    have hγ_c1 : ContDiff ℝ 1 γ := by
      have hz_c1 : ContDiff ℝ 1 z :=
        contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
      have hg_diff : DifferentiableOn ℂ g {w : ℂ | 1 < ‖w‖} := fun w hw =>
        (hasDerivAt_laurent hg_sum hw).differentiableAt.differentiableWithinAt
      have hg_an : AnalyticOnNhd ℂ g {w : ℂ | 1 < ‖w‖} :=
        DifferentiableOn.analyticOnNhd hg_diff (isOpen_lt continuous_const continuous_norm)
      have hg_c1 : ∀ θ, ContDiffAt ℝ 1 g (z θ) := fun θ =>
        ((hg_an (z θ) (hz_gt_1 θ)).contDiffAt.restrict_scalars ℝ).of_le le_top
      exact contDiff_iff_contDiffAt.mpr fun θ => (hg_c1 θ).comp θ (hz_c1.contDiffAt)
    have hγ_cont : Continuous γ := hγ_c1.continuous
    have hγ'_cont : Continuous γ' := by
      have hderiv_eq : γ' = deriv γ := funext fun θ => (hγ_deriv θ).deriv.symm
      rw [hderiv_eq]
      exact hγ_c1.continuous_deriv le_rfl
    have hprod : (∫⁻ p in Q, ENNReal.ofReal (p.1 * (star (γ p.2) * γ' p.2).im)) =
        (∫⁻ s in Set.Ioo 0 1, ENNReal.ofReal s) *
          (∫⁻ θ in Set.Ioo 0 (2 * π), ENNReal.ofReal ((star (γ θ) * γ' θ).im)) := by
      have hm1 : Measurable (fun s : ℝ => ENNReal.ofReal s) :=
        ENNReal.measurable_ofReal.comp measurable_id
      have him_cont : Continuous (fun θ : ℝ => (star (γ θ) * γ' θ).im) :=
        Complex.continuous_im.comp ((continuous_star.comp hγ_cont).mul hγ'_cont)
      have hm2 : Measurable (fun θ : ℝ => ENNReal.ofReal ((star (γ θ) * γ' θ).im)) :=
        ENNReal.measurable_ofReal.comp him_cont.measurable
      have h_eq : (∫⁻ p in Q, ENNReal.ofReal (p.1 * (star (γ p.2) * γ' p.2).im)) =
          ∫⁻ p in Q, ENNReal.ofReal p.1 * ENNReal.ofReal ((star (γ p.2) * γ' p.2).im) := by
        refine MeasureTheory.setLIntegral_congr_fun hQ_open.measurableSet fun ⟨s, θ⟩ hp => ?_
        rw [ENNReal.ofReal_mul hp.1.1.le]
      rw [h_eq]
      dsimp only [Q]
      rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
        MeasureTheory.setLIntegral_prod
          (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * ENNReal.ofReal ((star (γ p.2) * γ' p.2).im))
          ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).aemeasurable]
      simp_rw [MeasureTheory.lintegral_const_mul _ hm2]
      rw [MeasureTheory.lintegral_mul_const _ hm1]
    rw [hprod]
    have hs_int : (∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal s) = ENNReal.ofReal (1 / 2) := by
      have hint_on : MeasureTheory.IntegrableOn (fun s : ℝ => s) (Set.Ioo 0 1) :=
        continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have h_ae : (0 : ℝ → ℝ) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] (fun s => s) :=
        (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
          (Filter.Eventually.of_forall fun s hs => hs.1.le)
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on h_ae,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), integral_id]
      norm_num
    have hθ_int : (∫⁻ θ in Set.Ioo (0 : ℝ) (2 * π), ENNReal.ofReal ((star (γ θ) * γ' θ).im)) =
        ENNReal.ofReal (2 * π * (R ^ 2 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
          R ^ (-(2 * (n + 1) : ℤ)))) := by
      have him_cont : Continuous (fun θ : ℝ => (star (γ θ) * γ' θ).im) :=
        Complex.continuous_im.comp ((continuous_star.comp hγ_cont).mul hγ'_cont)
      have hint_on : MeasureTheory.IntegrableOn (fun θ : ℝ => (star (γ θ) * γ' θ).im)
          (Set.Ioo 0 (2 * π)) :=
        him_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have h_ae : (0 : ℝ → ℝ) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) (2 * π))]
          (fun θ => (star (γ θ) * γ' θ).im) :=
        (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
          (Filter.Eventually.of_forall fun θ _ => (him_pos θ).le)
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on h_ae,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      have hcirc := (circle_integral_signed_area hg_sum hR_gt_1).2
      have h_eq : (∫ θ in (0 : ℝ)..(2 * π), (star (γ θ) * γ' θ).im) =
          2 * π * (R ^ 2 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
            R ^ (-(2 * (n + 1) : ℤ))) := by
        have hcirc' : (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * π), (star (γ θ) * γ' θ).im =
            π * (R ^ 2 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
              R ^ (-(2 * (n + 1) : ℤ))) := hcirc
        linarith
      rw [h_eq]
    rw [hs_int, hθ_int, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1; ring
  -- Compare `volume (g '' A) ≤ volume U_R`
  have hvol_le : MeasureTheory.volume (g '' A) ≤ MeasureTheory.volume U_R :=
    MeasureTheory.measure_mono hA_sub
  rw [annulus_area hg_sum hg_inj hr (by linarith : r < R), hU_vol] at hvol_le
  have hsum_R := (circle_integral_signed_area hg_sum hR_gt_1).1
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ π * ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
      (r ^ (-(2 * (n + 1) : ℤ)) - R ^ (-(2 * (n + 1) : ℤ))) := fun n => by
    have hpow : R ^ (-(2 * (n + 1) : ℤ)) ≤ r ^ (-(2 * (n + 1) : ℤ)) := by
      rw [zpow_neg, zpow_neg, inv_le_inv₀ (zpow_pos hR_pos _) (zpow_pos (zero_lt_one.trans hr) _)]
      rw [show (2 * (n + 1) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast]
      exact pow_le_pow_left₀ (zero_le_one.trans hr.le) (by linarith) _
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hpow)
  have hpartial_r : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * r ^ (-(2 * (n + 1) : ℤ)) ≤
        r ^ 2 := fun N => by
    have h1 : ENNReal.ofReal (π * (R ^ 2 - r ^ 2)) +
        ∑ n ∈ Finset.range N, ENNReal.ofReal (π * ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
          (r ^ (-(2 * (n + 1) : ℤ)) - R ^ (-(2 * (n + 1) : ℤ)))) ≤
        ENNReal.ofReal (π * (R ^ 2 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
          R ^ (-(2 * (n + 1) : ℤ)))) :=
      le_trans (add_le_add le_rfl (sum_le_tsum (Finset.range N))) hvol_le
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hterm_nonneg n),
      ← ENNReal.ofReal_add (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (by nlinarith [hr, hR_gt_2r])))
        (Finset.sum_nonneg fun n _ => hterm_nonneg n)] at h1
    have hrhs_nonneg : 0 ≤ π * (R ^ 2 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
        R ^ (-(2 * (n + 1) : ℤ))) := by
      have hcirc : π * (R ^ 2 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
          R ^ (-(2 * (n + 1) : ℤ))) =
          (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * π), (star (γ θ) * γ' θ).im :=
        (circle_integral_signed_area hg_sum hR_gt_1).2.symm
      rw [hcirc]
      refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_)
      exact (him_pos θ).le
    have h2 : π * (R ^ 2 - r ^ 2) +
        ∑ n ∈ Finset.range N, π * ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
          (r ^ (-(2 * (n + 1) : ℤ)) - R ^ (-(2 * (n + 1) : ℤ))) ≤
        π * (R ^ 2 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
          R ^ (-(2 * (n + 1) : ℤ))) :=
      (ENNReal.ofReal_le_ofReal_iff hrhs_nonneg).mp h1
    have hsum_N_le : ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
        R ^ (-(2 * (n + 1) : ℤ)) ≤
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ)) :=
      hsum_R.sum_le_tsum (Finset.range N) (fun n _ => by positivity)
    have hsplit : ∑ n ∈ Finset.range N, π * ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
        (r ^ (-(2 * (n + 1) : ℤ)) - R ^ (-(2 * (n + 1) : ℤ))) =
        π * (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
          r ^ (-(2 * (n + 1) : ℤ)) -
          ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
          R ^ (-(2 * (n + 1) : ℤ))) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hsplit] at h2
    have h3 : π * (R ^ 2 - r ^ 2 +
        (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * r ^ (-(2 * (n + 1) : ℤ)) -
         ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * R ^ (-(2 * (n + 1) : ℤ)))) ≤
        π * (R ^ 2 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
          R ^ (-(2 * (n + 1) : ℤ))) := by
      linarith
    have h4 := (mul_le_mul_iff_right₀ Real.pi_pos).mp h3
    linarith
  exact Real.tsum_le_of_sum_range_le (fun n => by positivity) hpartial_r

/-- **Gronwall's Area Theorem (1914)**: If `g(z) = z + ∑' n, b(n+1) * z^(-(n+1))` is
holomorphic and injective on `{z : ℂ | 1 < ‖z‖}`, then
`∑' n : ℕ, (n + 1) * ‖b (n + 1)‖ ^ 2 ≤ 1` (and the series is summable). -/
public theorem gronwall_area_theorem {b : ℕ → ℂ} {g : ℂ → ℂ}
    (hg_sum : ∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n : ℕ => b (n + 1) * z ^ (-(n + 1 : ℤ))) (g z - z))
    (hg_inj : Set.InjOn g {z : ℂ | 1 < ‖z‖}) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2) ∧
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 ≤ 1 := by
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 ≤ 1 := by
    intro N
    have hle : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Ioi 1),
        ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * r ^ (-(2 * (n + 1) : ℤ)) ≤
          r ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr_pos : 0 < r := zero_lt_one.trans hr
      have hbd := area_bound_at_radius hg_sum hg_inj hr
      have hsum_r : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 *
          r ^ (-(2 * (n + 1) : ℤ))) := by
        obtain ⟨r₀, hr₀_gt, hr₀_lt⟩ := exists_between hr
        obtain ⟨M, _, hM⟩ := coeff_bound_of_hasSum hg_sum hr₀_gt
        have hr_pos : 0 < r := zero_lt_one.trans hr
        have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt
        have hq : ‖(r₀ / r) ^ 2‖ < 1 := by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : r₀ / r < 1 := (div_lt_one hr_pos).mpr hr₀_lt
          nlinarith [div_nonneg hr₀_pos.le hr_pos.le]
        have hu : Summable (fun n : ℕ => M ^ 2 * ((n + 1 : ℕ) : ℝ) * ((r₀ / r) ^ 2) ^ (n + 1)) := by
          have h1 := summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) * ((r₀ / r) ^ 2) ^ n) 1 |>.mpr
            (by simpa [mul_comm] using summable_pow_mul_geometric_of_norm_lt_one 1 hq)
          refine (h1.mul_left (M ^ 2)).congr fun n => ?_
          push_cast; ring
        have hM_nn : 0 ≤ M := by
          have := (norm_nonneg (b 1)).trans (hM 0)
          nlinarith [pow_pos hr₀_pos 1]
        have hr_pos : 0 < r := zero_lt_one.trans hr
        refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hu
        rw [zpow_neg, show (2 * (n + 1) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) by omega, zpow_natCast,
          pow_mul]
        calc ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * ((r ^ 2) ^ (n + 1))⁻¹
            ≤ ((n + 1 : ℕ) : ℝ) * (M * r₀ ^ (n + 1)) ^ 2 * ((r ^ 2) ^ (n + 1))⁻¹ := by
              gcongr; exact hM n
          _ = M ^ 2 * ((n + 1 : ℕ) : ℝ) * ((r₀ / r) ^ 2) ^ (n + 1) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (n + 1), pow_mul, pow_mul, div_pow,
                div_eq_mul_inv]
              ring
      exact (hsum_r.sum_le_tsum (Finset.range N) (fun n _ => by positivity)).trans hbd
    have hlhs : Filter.Tendsto (fun r : ℝ =>
        ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * r ^ (-(2 * (n + 1) : ℤ)))
        (nhdsWithin (1 : ℝ) (Set.Ioi 1))
        (𝓝 (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2)) := by
      have hterm : ∀ n : ℕ, Filter.Tendsto (fun r : ℝ =>
          ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * r ^ (-(2 * (n + 1) : ℤ)))
          (nhdsWithin (1 : ℝ) (Set.Ioi 1))
          (𝓝 (((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2)) := fun n => by
        have hpow : Filter.Tendsto (fun r : ℝ => r ^ (-(2 * (n + 1) : ℤ)))
            (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (𝓝 ((1 : ℝ) ^ (-(2 * (n + 1) : ℤ)))) :=
          (continuousAt_zpow₀ (1 : ℝ) (-(2 * (n + 1) : ℤ)) (Or.inl one_ne_zero)).tendsto.mono_left
            nhdsWithin_le_nhds
        rw [one_zpow] at hpow
        simpa using tendsto_const_nhds.mul hpow
      clear hle
      induction N with
      | zero => simp
      | succ n ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (hterm n)
    have hrhs : Filter.Tendsto (fun r : ℝ => r ^ 2) (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (𝓝 ((1 : ℝ) ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [one_pow] at hrhs
    exact le_of_tendsto_of_tendsto hlhs hrhs hle
  exact ⟨summable_of_sum_range_le (fun n => by positivity) hpartial,
    Real.tsum_le_of_sum_range_le (fun n => by positivity) hpartial⟩


end

end ConformalAreaTheorem
