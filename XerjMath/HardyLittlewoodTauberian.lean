module

public import Mathlib

public section

/-!
# Hardy-Littlewood Tauberian Theorem (Q5656673)

We formalize Karamata's lemma and the Hardy-Littlewood Tauberian theorem for power series with
nonnegative (or bounded-below) coefficients:

1. `karamata_lemma`: If `a : ℕ → ℝ` satisfies `0 ≤ a n`, `∑' n, a n * x ^ n` converges for
   `x ∈ [0, 1)`, and `(1 - x) * ∑' n, a n * x ^ n → L` as `x → 1⁻`, then for every function
   `g : ℝ → ℝ` continuous on `[0, 1]`,
   `(1 - x) * ∑' n, a n * x ^ n * g (x ^ n) → L * ∫ t in (0 : ℝ)..1, g t` as `x → 1⁻`.
2. `hardy_littlewood_tauberian`: Under the same hypotheses, the Cesàro means converge:
   `(∑ n ∈ Finset.range N, a n) / (N : ℝ) → L` as `N → ∞`.
3. `hardy_littlewood_tauberian_bdd_below`: Extension to `∀ n, -C ≤ a n`.
-/

namespace HardyLittlewoodTauberian

open Filter Topology

private lemma pow_mem_Icc_unit {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    x ^ n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg hx.1 n, pow_le_one₀ hx.1 hx.2.le⟩

private lemma summable_mul_bounded {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hsum : Summable (fun n => a n * x ^ n))
    {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M) :
    Summable (fun n => a n * x ^ n * f (x ^ n)) := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf 0 ⟨le_rfl, zero_le_one⟩)
  refine Summable.of_norm_bounded (hsum.mul_left M) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (ha n) (pow_nonneg hx.1 n))]
  calc a n * x ^ n * |f (x ^ n)| ≤ a n * x ^ n * M := by
        gcongr
        · exact mul_nonneg (ha n) (pow_nonneg hx.1 n)
        · exact hf (x ^ n) (pow_mem_Icc_unit hx n)
    _ = M * (a n * x ^ n) := mul_comm _ _

private lemma tendsto_nhdsWithin_Iio_one_eventually_Ico :
    ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Set.Ico (0 : ℝ) 1 := by
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  exact hx

private lemma karamata_monomial {a : ℕ → ℝ}
    {L : ℝ} (hlim : Tendsto (fun x : ℝ => (1 - x) * ∑' n : ℕ, a n * x ^ n) (𝓝[<] 1) (𝓝 L))
    (k : ℕ) :
    Tendsto (fun x : ℝ => (1 - x) * ∑' n : ℕ, a n * x ^ n * (x ^ n) ^ k)
      (𝓝[<] 1) (𝓝 (L * ∫ t in (0 : ℝ)..1, t ^ k)) := by
  have hint : ∫ t in (0 : ℝ)..1, t ^ k = 1 / ((k : ℝ) + 1) := by
    rw [integral_pow]
    simp
  rw [hint]
  have hpow_tendsto : Tendsto (fun x : ℝ => x ^ (k + 1)) (𝓝[<] 1) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun x : ℝ => x ^ (k + 1)) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) ^ (k + 1))) :=
        (continuous_pow (k + 1)).tendsto 1
      rw [one_pow] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      exact pow_lt_one₀ hx.1 hx.2 (Nat.succ_ne_zero k)
  have hcomp := hlim.comp hpow_tendsto
  have hden : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range (k + 1), x ^ j) (𝓝[<] 1)
      (𝓝 ((k : ℝ) + 1)) := by
    have hcont : Continuous (fun x : ℝ => ∑ j ∈ Finset.range (k + 1), x ^ j) := by fun_prop
    have h1 := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h1
  have hinv : Tendsto (fun x : ℝ => 1 / ∑ j ∈ Finset.range (k + 1), x ^ j) (𝓝[<] 1)
      (𝓝 (1 / ((k : ℝ) + 1))) := by
    refine tendsto_const_nhds.div hden ?_
    positivity
  have hprod := hcomp.mul hinv
  refine hprod.congr' ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  have hxk_lt : x ^ (k + 1) < 1 := pow_lt_one₀ hx.1 hx.2 (Nat.succ_ne_zero k)
  have hsum_eq : ∑' n : ℕ, a n * (x ^ (k + 1)) ^ n = ∑' n : ℕ, a n * x ^ n * (x ^ n) ^ k := by
    refine tsum_congr fun n => ?_
    rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    congr 2
    ring
  have hgeom : 1 - x ^ (k + 1) = (1 - x) * ∑ j ∈ Finset.range (k + 1), x ^ j := by
    have h1 := geom_sum_mul x (k + 1)
    linarith
  have hsum_ne : ∑ j ∈ Finset.range (k + 1), x ^ j ≠ 0 := by
    have h0 : 1 ≤ ∑ j ∈ Finset.range (k + 1), x ^ j := by
      have hmem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
      calc (1 : ℝ) = x ^ 0 := (pow_zero x).symm
        _ ≤ ∑ j ∈ Finset.range (k + 1), x ^ j :=
            Finset.single_le_sum (fun j _ => pow_nonneg hx.1 j) hmem
    linarith
  dsimp only [Function.comp_def]
  rw [hsum_eq, hgeom]
  field_simp [hsum_ne]

private lemma karamata_poly {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun n => a n * x ^ n))
    {L : ℝ} (hlim : Tendsto (fun x : ℝ => (1 - x) * ∑' n : ℕ, a n * x ^ n) (𝓝[<] 1) (𝓝 L))
    (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ => (1 - x) * ∑' n : ℕ, a n * x ^ n * p.eval (x ^ n))
      (𝓝[<] 1) (𝓝 (L * ∫ t in (0 : ℝ)..1, p.eval t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hp_int : IntervalIntegrable (fun t => p.eval t) MeasureTheory.volume 0 1 :=
      p.continuous.intervalIntegrable 0 1
    have hq_int : IntervalIntegrable (fun t => q.eval t) MeasureTheory.volume 0 1 :=
      q.continuous.intervalIntegrable 0 1
    have hlim_add := hp.add hq
    have h_eq : L * ∫ t in (0 : ℝ)..1, (p + q).eval t =
        (L * ∫ t in (0 : ℝ)..1, p.eval t) + (L * ∫ t in (0 : ℝ)..1, q.eval t) := by
      simp_rw [Polynomial.eval_add]
      rw [intervalIntegral.integral_add hp_int hq_int, mul_add]
    rw [h_eq]
    refine hlim_add.congr' ?_
    filter_upwards [tendsto_nhdsWithin_Iio_one_eventually_Ico] with x hx
    obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous.continuousOn
    obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn q.continuous.continuousOn
    have hsp := summable_mul_bounded ha hx (hsum x hx) (f := fun t => p.eval t) (M := Mp)
      fun t ht => by simpa [Real.norm_eq_abs] using hMp t ht
    have hsq := summable_mul_bounded ha hx (hsum x hx) (f := fun t => q.eval t) (M := Mq)
      fun t ht => by simpa [Real.norm_eq_abs] using hMq t ht
    have h_eq2 : ∑' n : ℕ, a n * x ^ n * (p + q).eval (x ^ n) =
        ∑' n : ℕ, a n * x ^ n * p.eval (x ^ n) + ∑' n : ℕ, a n * x ^ n * q.eval (x ^ n) := by
      simp_rw [Polynomial.eval_add, mul_add]
      exact hsp.tsum_add hsq
    rw [h_eq2, mul_add]
  | monomial k c =>
    have hk_int : IntervalIntegrable (fun t : ℝ => t ^ k) MeasureTheory.volume 0 1 :=
      (continuous_pow k).intervalIntegrable 0 1
    have h_eq : L * ∫ t in (0 : ℝ)..1, (Polynomial.monomial k c).eval t =
        c * (L * ∫ t in (0 : ℝ)..1, t ^ k) := by
      simp_rw [Polynomial.eval_monomial]
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [h_eq]
    refine ((karamata_monomial hlim k).const_mul c).congr' ?_
    filter_upwards [tendsto_nhdsWithin_Iio_one_eventually_Ico] with x hx
    simp_rw [Polynomial.eval_monomial]
    have h_sum_eq : ∑' n : ℕ, a n * x ^ n * (c * (x ^ n) ^ k) =
        c * ∑' n : ℕ, a n * x ^ n * (x ^ n) ^ k := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => by ring
    rw [h_sum_eq]
    ring

open scoped unitInterval in
private noncomputable def bernsteinPoly (n : ℕ) (f : C(unitInterval, ℝ)) : Polynomial ℝ :=
  ∑ k : Fin (n + 1), Polynomial.C (f (bernstein.z k)) * bernsteinPolynomial ℝ n k

open scoped unitInterval in
private lemma bernsteinPoly_eval (n : ℕ) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    (bernsteinPoly n f).eval (x : ℝ) = bernsteinApproximation n f x := by
  simp only [bernsteinPoly, ← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow, map_sub,
    map_one, map_natCast, bernsteinApproximation.apply, bernstein_apply, smul_eq_mul,
    bernsteinPolynomial]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- **Karamata's lemma**: If `a : ℕ → ℝ` has nonnegative terms, `∑' n, a n * x ^ n` converges
for all `x ∈ [0, 1)`, and `(1 - x) * ∑' n, a n * x ^ n → L` as `x → 1⁻`, then for every
function `g : ℝ → ℝ` continuous on `[0, 1]`,
`(1 - x) * ∑' n, a n * x ^ n * g (x ^ n) → L * ∫ t in (0 : ℝ)..1, g t` as `x → 1⁻`. -/
theorem karamata_lemma {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun n => a n * x ^ n))
    {L : ℝ} (hlim : Tendsto (fun x : ℝ => (1 - x) * ∑' n : ℕ, a n * x ^ n) (𝓝[<] 1) (𝓝 L))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    Tendsto (fun x : ℝ => (1 - x) * ∑' n : ℕ, a n * x ^ n * g (x ^ n))
      (𝓝[<] 1) (𝓝 (L * ∫ t in (0 : ℝ)..1, g t)) := by
  have hL_nonneg : 0 ≤ L := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [tendsto_nhdsWithin_Iio_one_eventually_Ico] with x hx
    exact mul_nonneg (sub_nonneg.mpr hx.2.le) (tsum_nonneg fun n => mul_nonneg (ha n) (pow_nonneg hx.1 n))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let G : C(unitInterval, ℝ) := ⟨fun t => g t, hg.domRestrict⟩
  have hG_unif := bernsteinApproximation_uniform G
  rw [Metric.tendsto_atTop] at hG_unif
  let η : ℝ := ε / (4 * (L + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨m, hm⟩ := hG_unif η hη
  have hG_close : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(bernsteinPoly m G).eval t - g t| < η := by
    intro t ht
    have hm_t := hm m le_rfl
    rw [ContinuousMap.dist_lt_iff_of_nonempty] at hm_t
    have h1 := hm_t ⟨t, ht⟩
    rw [Real.dist_eq, ← bernsteinPoly_eval m G ⟨t, ht⟩] at h1
    exact h1
  let p := bernsteinPoly m G
  have hkar_p := karamata_poly ha hsum hlim p
  rw [Metric.tendsto_nhds] at hkar_p
  have hkar_p_ev := hkar_p (ε / 4) (by linarith)
  have hsum_ev : ∀ᶠ x : ℝ in 𝓝[<] 1, |(1 - x) * ∑' n : ℕ, a n * x ^ n - L| < 1 := by
    rw [Metric.tendsto_nhds] at hlim
    exact hlim 1 zero_lt_one
  filter_upwards [tendsto_nhdsWithin_Iio_one_eventually_Ico, hkar_p_ev, hsum_ev] with x hx hp_x hs_x
  have hx1_nonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous.continuousOn
  have hsg := summable_mul_bounded ha hx (hsum x hx) (f := g) (M := Mg)
    fun t ht => by simpa [Real.norm_eq_abs] using hMg t ht
  have hsp := summable_mul_bounded ha hx (hsum x hx) (f := fun t => p.eval t) (M := Mp)
    fun t ht => by simpa [Real.norm_eq_abs] using hMp t ht
  have h_diff_sum : |(1 - x) * ∑' n : ℕ, a n * x ^ n * g (x ^ n) -
      (1 - x) * ∑' n : ℕ, a n * x ^ n * p.eval (x ^ n)| ≤
      η * ((1 - x) * ∑' n : ℕ, a n * x ^ n) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hx1_nonneg, ← hsg.tsum_sub hsp]
    have h_abs_tsum : |∑' n : ℕ, (a n * x ^ n * g (x ^ n) - a n * x ^ n * p.eval (x ^ n))| ≤
        ∑' n : ℕ, |a n * x ^ n * g (x ^ n) - a n * x ^ n * p.eval (x ^ n)| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsg.sub hsp).norm
    have h_sum_le : ∑' n : ℕ, |a n * x ^ n * g (x ^ n) - a n * x ^ n * p.eval (x ^ n)| ≤
        ∑' n : ℕ, (η * (a n * x ^ n)) := by
      refine Summable.tsum_le_tsum (fun n => ?_) (hsg.sub hsp).abs ((hsum x hx).mul_left η)
      have hax : 0 ≤ a n * x ^ n := mul_nonneg (ha n) (pow_nonneg hx.1 n)
      rw [← mul_sub, abs_mul, abs_of_nonneg hax, abs_sub_comm]
      calc a n * x ^ n * |p.eval (x ^ n) - g (x ^ n)| ≤ a n * x ^ n * η := by
            gcongr
            exact (hG_close (x ^ n) (pow_mem_Icc_unit hx n)).le
        _ = η * (a n * x ^ n) := mul_comm _ _
    calc (1 - x) * |∑' n : ℕ, (a n * x ^ n * g (x ^ n) - a n * x ^ n * p.eval (x ^ n))|
        ≤ (1 - x) * ∑' n : ℕ, |a n * x ^ n * g (x ^ n) - a n * x ^ n * p.eval (x ^ n)| :=
          mul_le_mul_of_nonneg_left h_abs_tsum hx1_nonneg
      _ ≤ (1 - x) * ∑' n : ℕ, (η * (a n * x ^ n)) :=
          mul_le_mul_of_nonneg_left h_sum_le hx1_nonneg
      _ = η * ((1 - x) * ∑' n : ℕ, a n * x ^ n) := by
          rw [tsum_mul_left]
          ring
  have hs_bound : (1 - x) * ∑' n : ℕ, a n * x ^ n ≤ L + 1 := by
    linarith [(abs_lt.mp hs_x).2]
  have h_diff_int : |(L * ∫ t in (0 : ℝ)..1, g t) - (L * ∫ t in (0 : ℝ)..1, p.eval t)| ≤ L * η := by
    rw [← mul_sub L, abs_mul, abs_of_nonneg hL_nonneg]
    have hg_int : IntervalIntegrable g MeasureTheory.volume 0 1 :=
      hg.intervalIntegrable_of_Icc zero_le_one
    have hp_int : IntervalIntegrable (fun t => p.eval t) MeasureTheory.volume 0 1 :=
      p.continuous.intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hg_int hp_int]
    have h_int_abs : |∫ t in (0 : ℝ)..1, (g t - p.eval t)| ≤ ∫ _t in (0 : ℝ)..1, η := by
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      refine intervalIntegral.integral_mono_on zero_le_one (hg_int.sub hp_int).abs
        intervalIntegrable_const fun t ht => ?_
      rw [abs_sub_comm]
      exact (hG_close t ht).le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h_int_abs
    exact mul_le_mul_of_nonneg_left h_int_abs hL_nonneg
  have h1 : η * ((1 - x) * ∑' n : ℕ, a n * x ^ n) ≤ η * (L + 1) := by
    gcongr
  have h2 : η * (L + 1) = ε / 4 := by
    dsimp only [η]
    field_simp [(by positivity : L + 1 ≠ 0)]
  have h3 : L * η ≤ ε / 4 := by
    calc L * η ≤ (L + 1) * η := by gcongr; linarith
      _ = η * (L + 1) := mul_comm _ _
      _ = ε / 4 := h2
  have h_diff_int' : |(L * ∫ t in (0 : ℝ)..1, p.eval t) - (L * ∫ t in (0 : ℝ)..1, g t)| ≤ ε / 4 := by
    rw [abs_sub_comm]
    exact h_diff_int.trans h3
  rw [Real.dist_eq] at hp_x ⊢
  calc |(1 - x) * ∑' n : ℕ, a n * x ^ n * g (x ^ n) - L * ∫ t in (0 : ℝ)..1, g t|
      ≤ |(1 - x) * ∑' n : ℕ, a n * x ^ n * g (x ^ n) -
            (1 - x) * ∑' n : ℕ, a n * x ^ n * p.eval (x ^ n)| +
          |(1 - x) * ∑' n : ℕ, a n * x ^ n * p.eval (x ^ n) - L * ∫ t in (0 : ℝ)..1, p.eval t| +
          |(L * ∫ t in (0 : ℝ)..1, p.eval t) - (L * ∫ t in (0 : ℝ)..1, g t)| := by
        have htri1 := abs_sub_le
          ((1 - x) * ∑' n : ℕ, a n * x ^ n * g (x ^ n))
          ((1 - x) * ∑' n : ℕ, a n * x ^ n * p.eval (x ^ n))
          (L * ∫ t in (0 : ℝ)..1, p.eval t)
        have htri2 := abs_sub_le
          ((1 - x) * ∑' n : ℕ, a n * x ^ n * g (x ^ n))
          (L * ∫ t in (0 : ℝ)..1, p.eval t)
          (L * ∫ t in (0 : ℝ)..1, g t)
        linarith
    _ < ε / 4 + ε / 4 + ε / 4 := by
        linarith [h_diff_sum.trans (h1.trans_eq h2), hp_x, h_diff_int']
    _ < ε := by linarith

private noncomputable def gHi (c δ t : ℝ) : ℝ :=
  max 0 (min ((t - (c - δ)) / (δ * c)) (1 / max t (c - δ)))

private noncomputable def gLo (c δ t : ℝ) : ℝ :=
  max 0 (min ((t - c) / (δ * (c + δ))) (1 / max t c))

private lemma continuous_gHi {c δ : ℝ} (hcd : 0 < c - δ) : Continuous (gHi c δ) := by
  refine continuous_const.max (Continuous.min (by fun_prop) ?_)
  refine continuous_const.div (continuous_id.max continuous_const) fun t => ?_
  have : c - δ ≤ max t (c - δ) := le_max_right _ _
  linarith

private lemma continuous_gLo {c δ : ℝ} (hc : 0 < c) : Continuous (gLo c δ) := by
  refine continuous_const.max (Continuous.min (by fun_prop) ?_)
  refine continuous_const.div (continuous_id.max continuous_const) fun t => ?_
  have : c ≤ max t c := le_max_right _ _
  linarith

private lemma gHi_ge_inv {c δ t : ℝ} (hδ : 0 < δ) (hcd : 0 < c - δ) (ht : c ≤ t) :
    1 / t ≤ gHi c δ t := by
  have ht_pos : 0 < t := by linarith
  have h1 : max t (c - δ) = t := max_eq_left (by linarith)
  have h2 : 1 / t ≤ (t - (c - δ)) / (δ * c) := by
    have h_c : 1 / t ≤ 1 / c := one_div_le_one_div_of_le (by linarith) ht
    have h_lin : 1 / c ≤ (t - (c - δ)) / (δ * c) := by
      rw [div_le_div_iff₀ (by linarith) (mul_pos hδ (by linarith))]
      nlinarith
    exact h_c.trans h_lin
  dsimp only [gHi]
  rw [h1, min_eq_right h2]
  exact le_max_right _ _

private lemma gHi_nonneg (c δ t : ℝ) : 0 ≤ gHi c δ t := le_max_left _ _

private lemma gHi_zero_of_le {c δ t : ℝ} (hδ : 0 < δ) (hc : 0 < c) (ht : t ≤ c - δ) :
    gHi c δ t = 0 := by
  have h1 : (t - (c - δ)) / (δ * c) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (mul_pos hδ hc).le
  exact max_eq_left ((min_le_left _ _).trans h1)

private lemma gHi_le_inv_c {c δ t : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    gHi c δ t ≤ 1 / c := by
  by_cases ht : c ≤ t
  · have h1 : max t (c - δ) = t := max_eq_left (by linarith)
    have h2 : 1 / max t (c - δ) ≤ 1 / c := by
      rw [h1]
      exact one_div_le_one_div_of_le hc ht
    exact max_le (by positivity) ((min_le_right _ _).trans h2)
  · push Not at ht
    have h1 : (t - (c - δ)) / (δ * c) ≤ 1 / c := by
      rw [div_le_div_iff₀ (mul_pos hδ hc) hc]
      nlinarith
    exact max_le (by positivity) ((min_le_left _ _).trans h1)

private lemma gLo_zero_of_le {c δ t : ℝ} (hδ : 0 < δ) (hc : 0 < c) (ht : t ≤ c) :
    gLo c δ t = 0 := by
  have h1 : (t - c) / (δ * (c + δ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (mul_pos hδ (by linarith)).le
  exact max_eq_left ((min_le_left _ _).trans h1)

private lemma gLo_le_inv {c δ t : ℝ} (hc : 0 < c) (ht : c ≤ t) :
    gLo c δ t ≤ 1 / t := by
  have h1 : max t c = t := max_eq_left ht
  have h2 : 1 / max t c = 1 / t := by rw [h1]
  refine max_le (div_nonneg zero_le_one (by linarith)) ((min_le_right _ _).trans_eq h2)

private lemma gLo_eq_inv {c δ t : ℝ} (hδ : 0 < δ) (hc : 0 < c) (ht : c + δ ≤ t) :
    gLo c δ t = 1 / t := by
  have ht_pos : 0 < t := by linarith
  have h1 : max t c = t := max_eq_left (by linarith)
  have h2 : 1 / t ≤ (t - c) / (δ * (c + δ)) := by
    have h_c : 1 / t ≤ 1 / (c + δ) := one_div_le_one_div_of_le (by linarith) ht
    have h_lin : 1 / (c + δ) ≤ (t - c) / (δ * (c + δ)) := by
      rw [div_le_div_iff₀ (by linarith) (mul_pos hδ (by linarith))]
      nlinarith
    exact h_c.trans h_lin
  dsimp only [gLo]
  rw [h1, min_eq_right h2]
  exact max_eq_right (by positivity)

private lemma gLo_nonneg (c δ t : ℝ) : 0 ≤ gLo c δ t := le_max_left _ _

private lemma integral_gHi_le {c δ : ℝ} (hc : c = Real.exp (-1)) (hδ : 0 < δ) (hcd : 0 < c - δ) :
    ∫ t in (0 : ℝ)..1, gHi c δ t ≤ 1 + δ / c := by
  have hc_pos : 0 < c := hc ▸ Real.exp_pos (-1)
  have hc_lt1 : c < 1 := by rw [hc]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hcont : Continuous (gHi c δ) := continuous_gHi hcd
  have hint_0_cd : ∫ t in (0 : ℝ)..(c - δ), gHi c δ t = 0 := by
    rw [intervalIntegral.integral_of_le hcd.le]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    exact gHi_zero_of_le hδ hc_pos ht.2
  have hint_cd_c : ∫ t in (c - δ)..c, gHi c δ t ≤ δ / c := by
    have hle : c - δ ≤ c := by linarith
    calc ∫ t in (c - δ)..c, gHi c δ t ≤ ∫ _t in (c - δ)..c, (1 / c) := by
          refine intervalIntegral.integral_mono_on hle (hcont.intervalIntegrable _ _)
            intervalIntegrable_const fun t _ => gHi_le_inv_c hc_pos hδ
      _ = δ / c := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hint_c_1 : ∫ t in c..1, gHi c δ t = 1 := by
    have h_eq : ∫ t in c..1, gHi c δ t = ∫ t in c..1, (1 / t : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hc_lt1.le] at ht
      have h1 : max t (c - δ) = t := max_eq_left (by linarith [ht.1])
      have h2 : 1 / t ≤ (t - (c - δ)) / (δ * c) := by
        have h_c : 1 / t ≤ 1 / c := one_div_le_one_div_of_le hc_pos ht.1
        have h_lin : 1 / c ≤ (t - (c - δ)) / (δ * c) := by
          rw [div_le_div_iff₀ hc_pos (mul_pos hδ hc_pos)]
          nlinarith [ht.1]
        exact h_c.trans h_lin
      dsimp only [gHi]
      rw [h1, min_eq_right h2, max_eq_right (div_nonneg zero_le_one (by linarith [ht.1]))]
    rw [h_eq]
    simp_rw [one_div]
    have h_inv : ∫ t in c..1, t⁻¹ = Real.log (1 / c) :=
      integral_inv (by rw [Set.uIcc_of_le hc_lt1.le]; rintro ⟨h0, _⟩; linarith)
    rw [h_inv, one_div, Real.log_inv, hc, Real.log_exp]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (c - δ))
      (hcont.intervalIntegrable (c - δ) 1),
    hint_0_cd, zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (c - δ) c)
      (hcont.intervalIntegrable c 1),
    hint_c_1]
  linarith

private lemma integral_gLo_ge {c δ : ℝ} (hc : c = Real.exp (-1)) (hδ : 0 < δ) (hcd1 : c + δ < 1) :
    1 - Real.log ((c + δ) / c) ≤ ∫ t in (0 : ℝ)..1, gLo c δ t := by
  have hc_pos : 0 < c := hc ▸ Real.exp_pos (-1)
  have hcont : Continuous (gLo c δ) := continuous_gLo hc_pos
  have hint_0_cd : 0 ≤ ∫ t in (0 : ℝ)..(c + δ), gLo c δ t := by
    refine intervalIntegral.integral_nonneg (by linarith) fun t _ => gLo_nonneg c δ t
  have hint_cd_1 : ∫ t in (c + δ)..1, gLo c δ t = 1 - Real.log ((c + δ) / c) := by
    have h_eq : ∫ t in (c + δ)..1, gLo c δ t = ∫ t in (c + δ)..1, (1 / t : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hcd1.le] at ht
      exact gLo_eq_inv hδ hc_pos ht.1
    rw [h_eq]
    simp_rw [one_div]
    have h_inv : ∫ t in (c + δ)..1, t⁻¹ = Real.log (1 / (c + δ)) :=
      integral_inv (by rw [Set.uIcc_of_le hcd1.le]; rintro ⟨h0, _⟩; linarith)
    rw [h_inv, one_div, Real.log_inv, Real.log_div (by linarith) hc_pos.ne', hc, Real.log_exp]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (c + δ))
      (hcont.intervalIntegrable (c + δ) 1),
    hint_cd_1]
  linarith

/-- **Hardy-Littlewood Tauberian theorem**: If `a : ℕ → ℝ` has nonnegative terms,
`∑' n, a n * x ^ n` converges for all `x ∈ [0, 1)`, and
`(1 - x) * ∑' n, a n * x ^ n → L` as `x → 1⁻`, then the Cesàro means converge:
`(∑ n ∈ Finset.range N, a n) / (N : ℝ) → L` as `N → ∞`. -/
theorem hardy_littlewood_tauberian {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun n => a n * x ^ n))
    {L : ℝ} (hlim : Tendsto (fun x : ℝ => (1 - x) * ∑' n : ℕ, a n * x ^ n) (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, a n) / (N : ℝ)) atTop (𝓝 L) := by
  have hL_nonneg : 0 ≤ L := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [tendsto_nhdsWithin_Iio_one_eventually_Ico] with x hx
    exact mul_nonneg (sub_nonneg.mpr hx.2.le) (tsum_nonneg fun n => mul_nonneg (ha n) (pow_nonneg hx.1 n))
  let c : ℝ := Real.exp (-1)
  have hc_pos : 0 < c := Real.exp_pos (-1)
  have hc_lt1 : c < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let xN : ℕ → ℝ := fun N => Real.exp (-1 / (N : ℝ))
  have hxN_mem : ∀ N : ℕ, 1 ≤ N → xN N ∈ Set.Ico (0 : ℝ) 1 := fun N hN => by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN_pos)⟩
  have hxN_tendsto : Tendsto xN atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun N : ℕ => (-1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hexp := (Real.continuous_exp.tendsto 0).comp h0
      rw [Real.exp_zero] at hexp
      exact hexp.congr fun _ => rfl
    · filter_upwards [eventually_ge_atTop 1] with N hN
      exact (hxN_mem N hN).2
  have hN_mul_one_sub : Tendsto (fun N : ℕ => (N : ℝ) * (1 - xN N)) atTop (𝓝 1) := by
    have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    simp only [zero_add, Real.exp_zero] at hd
    have h_neg : Tendsto (fun N : ℕ => (-1 : ℝ) / (N : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      exact div_ne_zero (by norm_num) hN_pos.ne'
    have hcomp := hd.comp h_neg
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    dsimp only [Function.comp_def, xN]
    rw [smul_eq_mul]
    field_simp [hN_pos.ne']
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [← eventually_atTop]
  have hlog_tendsto : Tendsto (fun δ : ℝ => Real.log ((c + δ) / c)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun δ : ℝ => Real.log ((c + δ) / c)) 0 := by
      refine (Real.continuousAt_log (by positivity)).comp ?_
      exact ((continuous_const.add continuous_id).div_const c).continuousAt
    simpa [add_zero, div_self hc_pos.ne', Real.log_one] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hδ_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      δ < c ∧ c + δ < 1 ∧ L * (δ / c) < ε / 2 ∧ L * Real.log ((c + δ) / c) < ε / 2 := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < c := nhdsWithin_le_nhds (Iio_mem_nhds hc_pos)
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 - c :=
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hc_lt1))
    have h3 : ∀ᶠ δ : ℝ in 𝓝[>] 0, L * (δ / c) < ε / 2 :=
      ((tendsto_const_nhds.mul (tendsto_id.div_const c)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).eventually (gt_mem_nhds (by simp; linarith))
    have h4 : ∀ᶠ δ : ℝ in 𝓝[>] 0, L * Real.log ((c + δ) / c) < ε / 2 := by
      have hLlog : Tendsto (fun δ : ℝ => L * Real.log ((c + δ) / c)) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hlog_tendsto
      exact hLlog.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1, h2, h3, h4] with δ hδ1 hδ2 hδ3 hδ4
    exact ⟨hδ1, by linarith, hδ3, hδ4⟩
  obtain ⟨δ, ⟨hδ_lt_c, hcd1, h_hi_eps, h_lo_eps⟩, hδ_pos⟩ := (hδ_ev.and self_mem_nhdsWithin).exists
  have hcd : 0 < c - δ := sub_pos.mpr hδ_lt_c
  have hkar_hi := (karamata_lemma ha hsum hlim (continuous_gHi hcd).continuousOn).comp hxN_tendsto
  have hkar_lo := (karamata_lemma ha hsum hlim (continuous_gLo (δ := δ) hc_pos).continuousOn).comp hxN_tendsto
  have h_inv_tendsto : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * (1 - xN N))) atTop (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).div hN_mul_one_sub one_ne_zero)
    rw [div_one] at h1
    exact h1.congr fun N => by simp [one_div]
  have h_hi_lim := h_inv_tendsto.mul hkar_hi
  have h_lo_lim := h_inv_tendsto.mul hkar_lo
  rw [one_mul] at h_hi_lim h_lo_lim
  have h_hi_ev := h_hi_lim.eventually (gt_mem_nhds (by
    calc L * ∫ t in (0 : ℝ)..1, gHi c δ t ≤ L * (1 + δ / c) :=
          mul_le_mul_of_nonneg_left (integral_gHi_le rfl hδ_pos hcd) hL_nonneg
      _ = L + L * (δ / c) := by ring
      _ < L + ε := by linarith))
  have h_lo_ev := h_lo_lim.eventually (lt_mem_nhds (by
    calc L - ε < L - L * Real.log ((c + δ) / c) := by linarith
      _ = L * (1 - Real.log ((c + δ) / c)) := by ring
      _ ≤ L * ∫ t in (0 : ℝ)..1, gLo c δ t :=
          mul_le_mul_of_nonneg_left (integral_gLo_ge rfl hδ_pos hcd1) hL_nonneg))
  filter_upwards [eventually_ge_atTop 1, h_hi_ev, h_lo_ev] with N hN h_hi_N h_lo_N
  have hxN_mem_N := hxN_mem N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1x_pos : 0 < 1 - xN N := sub_pos.mpr hxN_mem_N.2
  have hN1x_ne : (N : ℝ) * (1 - xN N) ≠ 0 := (mul_pos hN_pos h1x_pos).ne'
  obtain ⟨Mhi, hMhi⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_gHi hcd).continuousOn
  obtain ⟨Mlo, hMlo⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_gLo (δ := δ) hc_pos).continuousOn
  have hs_hi := summable_mul_bounded ha hxN_mem_N (hsum (xN N) hxN_mem_N)
    (f := gHi c δ) (M := Mhi) fun t ht => by simpa [Real.norm_eq_abs] using hMhi t ht
  have hs_lo := summable_mul_bounded ha hxN_mem_N (hsum (xN N) hxN_mem_N)
    (f := gLo c δ) (M := Mlo) fun t ht => by simpa [Real.norm_eq_abs] using hMlo t ht
  have hxN_pow_N : xN N ^ N = c := by
    dsimp only [xN, c]
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp [hN_pos.ne']
  have h_sum_le_hi : ∑ n ∈ Finset.range N, a n ≤ ∑' n : ℕ, a n * xN N ^ n * gHi c δ (xN N ^ n) := by
    calc ∑ n ∈ Finset.range N, a n
        ≤ ∑ n ∈ Finset.range N, a n * xN N ^ n * gHi c δ (xN N ^ n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_lt : n < N := Finset.mem_range.mp hn
          have hxn_ge : c ≤ xN N ^ n := by
            rw [← hxN_pow_N]
            exact pow_le_pow_of_le_one hxN_mem_N.1 hxN_mem_N.2.le hn_lt.le
          have hxn_pos : 0 < xN N ^ n := pow_pos (Real.exp_pos _) n
          have h_inv : 1 ≤ xN N ^ n * gHi c δ (xN N ^ n) := by
            have := mul_le_mul_of_nonneg_left (gHi_ge_inv hδ_pos hcd hxn_ge) hxn_pos.le
            rwa [mul_one_div, div_self hxn_pos.ne'] at this
          calc a n = a n * 1 := (mul_one _).symm
            _ ≤ a n * (xN N ^ n * gHi c δ (xN N ^ n)) := mul_le_mul_of_nonneg_left h_inv (ha n)
            _ = a n * xN N ^ n * gHi c δ (xN N ^ n) := (mul_assoc _ _ _).symm
      _ ≤ ∑' n : ℕ, a n * xN N ^ n * gHi c δ (xN N ^ n) := by
          refine hs_hi.sum_le_tsum (Finset.range N) fun n _ => ?_
          exact mul_nonneg (mul_nonneg (ha n) (pow_nonneg hxN_mem_N.1 n)) (gHi_nonneg c δ _)
  have h_lo_le_sum : ∑' n : ℕ, a n * xN N ^ n * gLo c δ (xN N ^ n) ≤ ∑ n ∈ Finset.range N, a n := by
    have h_tsum_eq : ∑' n : ℕ, a n * xN N ^ n * gLo c δ (xN N ^ n) =
        ∑ n ∈ Finset.range N, a n * xN N ^ n * gLo c δ (xN N ^ n) := by
      refine tsum_eq_sum fun n hn => ?_
      have hn_ge : N ≤ n := by
        simpa [Finset.mem_range, not_lt] using hn
      have hxn_le : xN N ^ n ≤ c := by
        rw [← hxN_pow_N]
        exact pow_le_pow_of_le_one hxN_mem_N.1 hxN_mem_N.2.le hn_ge
      rw [gLo_zero_of_le hδ_pos hc_pos hxn_le, mul_zero]
    rw [h_tsum_eq]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_lt : n < N := Finset.mem_range.mp hn
    have hxn_ge : c ≤ xN N ^ n := by
      rw [← hxN_pow_N]
      exact pow_le_pow_of_le_one hxN_mem_N.1 hxN_mem_N.2.le hn_lt.le
    have hxn_pos : 0 < xN N ^ n := pow_pos (Real.exp_pos _) n
    have h_inv : xN N ^ n * gLo c δ (xN N ^ n) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (gLo_le_inv (δ := δ) hc_pos hxn_ge) hxn_pos.le
      rwa [mul_one_div, div_self hxn_pos.ne'] at this
    calc a n * xN N ^ n * gLo c δ (xN N ^ n) = a n * (xN N ^ n * gLo c δ (xN N ^ n)) := mul_assoc _ _ _
      _ ≤ a n * 1 := mul_le_mul_of_nonneg_left h_inv (ha n)
      _ = a n := mul_one _
  have h_upper : (∑ n ∈ Finset.range N, a n) / (N : ℝ) ≤
      1 / ((N : ℝ) * (1 - xN N)) * ((1 - xN N) * ∑' n : ℕ, a n * xN N ^ n * gHi c δ (xN N ^ n)) := by
    have h_eq : (∑ n ∈ Finset.range N, a n) / (N : ℝ) =
        1 / ((N : ℝ) * (1 - xN N)) * ((1 - xN N) * ∑ n ∈ Finset.range N, a n) := by
      field_simp [hN_pos.ne', h1x_pos.ne']
    rw [h_eq]
    gcongr
  have h_lower : 1 / ((N : ℝ) * (1 - xN N)) * ((1 - xN N) * ∑' n : ℕ, a n * xN N ^ n * gLo c δ (xN N ^ n)) ≤
      (∑ n ∈ Finset.range N, a n) / (N : ℝ) := by
    have h_eq : (∑ n ∈ Finset.range N, a n) / (N : ℝ) =
        1 / ((N : ℝ) * (1 - xN N)) * ((1 - xN N) * ∑ n ∈ Finset.range N, a n) := by
      field_simp [hN_pos.ne', h1x_pos.ne']
    rw [h_eq]
    gcongr
  rw [Real.dist_eq, abs_lt]
  dsimp only [Function.comp_def] at h_hi_N h_lo_N
  constructor <;> linarith

/-- **Hardy-Littlewood Tauberian theorem (bounded below)**: Extension to sequences `a : ℕ → ℝ`
bounded below (`∀ n, -C ≤ a n`). -/
theorem hardy_littlewood_tauberian_bdd_below {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, -C ≤ a n)
    (hsum : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun n => a n * x ^ n))
    {L : ℝ} (hlim : Tendsto (fun x : ℝ => (1 - x) * ∑' n : ℕ, a n * x ^ n) (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, a n) / (N : ℝ)) atTop (𝓝 L) := by
  let b : ℕ → ℝ := fun n => a n + C
  have hb_nonneg : ∀ n, 0 ≤ b n := fun n => by linarith [ha n]
  have hb_sum : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun n => b n * x ^ n) := fun x hx => by
    have hgeom : Summable (fun n => C * x ^ n) := (summable_geometric_of_lt_one hx.1 hx.2).mul_left C
    simpa [b, add_mul] using (hsum x hx).add hgeom
  have hb_lim : Tendsto (fun x : ℝ => (1 - x) * ∑' n : ℕ, b n * x ^ n) (𝓝[<] 1) (𝓝 (L + C)) := by
    have h_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        (1 - x) * ∑' n : ℕ, b n * x ^ n = (1 - x) * ∑' n : ℕ, a n * x ^ n + C := fun x hx => by
      have hgeom : Summable (fun n => C * x ^ n) := (summable_geometric_of_lt_one hx.1 hx.2).mul_left C
      simp_rw [b, add_mul]
      rw [(hsum x hx).tsum_add hgeom, tsum_mul_left, tsum_geometric_of_lt_one hx.1 hx.2]
      have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
      field_simp [h1x]
    refine (hlim.add tendsto_const_nhds).congr' ?_
    filter_upwards [tendsto_nhdsWithin_Iio_one_eventually_Ico] with x hx
    exact (h_eq x hx).symm
  have h_b_cesaro := hardy_littlewood_tauberian hb_nonneg hb_sum hb_lim
  have h_res : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, b n) / (N : ℝ) - C) atTop (𝓝 ((L + C) - C)) :=
    h_b_cesaro.sub tendsto_const_nhds
  rw [add_sub_cancel_right] at h_res
  refine h_res.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [b, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hN_pos.ne']
  ring

end HardyLittlewoodTauberian
