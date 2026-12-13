module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Mittag-Leffler's Theorem

This file formalizes Mittag-Leffler's theorem in complex analysis:
given an injective sequence `a : ℕ → ℂ` with `‖a n‖ → ∞` and prescribed principal parts
`principalPart (m n) (c n) (a n) z = ∑ k ∈ Finset.Icc 1 (m n), c n k / (z - a n) ^ k`,
there exist Taylor-truncation polynomials `Q n : Polynomial ℂ` such that the series
`f z = ∑' n, (principalPart (m n) (c n) (a n) z - (Q n).eval z)`
1. converges locally uniformly on `ℂ \ Set.range a`,
2. defines a complex differentiable (holomorphic) function on `ℂ \ Set.range a`, and
3. for every `k : ℕ`, `f z - principalPart (m k) (c k) (a k) z` extends holomorphically
   to an open ball around `a k`.

## Main declarations

* `MittagLeffler.principalPart`: the principal part `∑ k ∈ Finset.Icc 1 m, c k / (z - a) ^ k`.
* `MittagLeffler.isOpen_compl_range`: `ℂ \ Set.range a` is open when `‖a n‖ → ∞`.
* `MittagLeffler.mittag_leffler_theorem`: existence of `Q : ℕ → Polynomial ℂ` and
  `f z = ∑' n, (principalPart (m n) (c n) (a n) z - (Q n).eval z)` with locally uniform
  convergence, holomorphicity on `ℂ \ Set.range a`, and prescribed poles at `a k`.
-/

open Complex Metric Filter Topology

namespace MittagLeffler

public section

/-- The principal part of order `m` at `a` with coefficients `c 1, ..., c m`. -/
noncomputable def principalPart (m : ℕ) (c : ℕ → ℂ) (a z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 m, c k / (z - a) ^ k

lemma differentiableAt_principalPart {m : ℕ} {c : ℕ → ℂ} {a z : ℂ} (hz : z ≠ a) :
    DifferentiableAt ℂ (principalPart m c a) z := by
  unfold principalPart
  refine DifferentiableAt.fun_sum fun k _ => ?_
  refine (differentiableAt_const _).div ?_ (pow_ne_zero _ (sub_ne_zero.mpr hz))
  exact by fun_prop

/-- If `‖a n‖ → ∞`, then `Set.range a` is closed, so `(Set.range a)ᶜ` is open. -/
theorem isOpen_compl_range {a : ℕ → ℂ} (ha : Tendsto (fun n => ‖a n‖) atTop atTop) :
    IsOpen (Set.range a)ᶜ := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  rw [tendsto_atTop_atTop] at ha
  obtain ⟨N, hN⟩ := ha (‖z‖ + 1)
  have hfin : (Finset.image a (Finset.range N) : Set ℂ).Finite := Finset.finite_toSet _
  have hopen_fin : IsOpen ((Finset.image a (Finset.range N) : Set ℂ)ᶜ) :=
    hfin.isClosed.isOpen_compl
  refine ⟨ball z 1 ∩ ((Finset.image a (Finset.range N) : Set ℂ)ᶜ), ?_,
    isOpen_ball.inter hopen_fin, ?_⟩
  · rintro w ⟨hw_ball, hw_fin⟩ hw_range
    obtain ⟨n, rfl⟩ := hw_range
    by_cases hn : n < N
    · apply hw_fin
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.mem_range.mpr hn))
    · have hle : N ≤ n := not_lt.mp hn
      have hnorm : ‖z‖ + 1 ≤ ‖a n‖ := hN n hle
      rw [mem_ball, dist_eq_norm] at hw_ball
      have := norm_le_norm_sub_add (a n) z
      linarith
  · refine ⟨mem_ball_self zero_lt_one, ?_⟩
    intro hz_fin
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz_fin)
    exact hz (Set.mem_range_self n)

private lemma inv_sub_geom_error (a z : ℂ) (ha : a ≠ 0) (haz : z ≠ a) (M : ℕ) :
    (1 : ℂ) / (z - a) - (-(a⁻¹)) * ∑ j ∈ Finset.range M, (z / a) ^ j =
      (z / a) ^ M / (z - a) := by
  have hza : z - a ≠ 0 := sub_ne_zero.mpr haz
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ← sub_sub, ih, pow_succ]
    field_simp [ha, hza]
    ring

private lemma pow_sub_pow_norm_le {x y : ℂ} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (k : ℕ) :
    ‖x ^ k - y ^ k‖ ≤ k * B ^ (k - 1) * ‖x - y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hB : 0 ≤ B := le_trans (norm_nonneg _) hx
    have h_alg : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by
      ring
    rw [h_alg]
    calc
      ‖(x - y) * x ^ k + y * (x ^ k - y ^ k)‖
          ≤ ‖(x - y) * x ^ k‖ + ‖y * (x ^ k - y ^ k)‖ := norm_add_le _ _
      _ = ‖x - y‖ * ‖x‖ ^ k + ‖y‖ * ‖x ^ k - y ^ k‖ := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ‖x - y‖ * B ^ k + B * (k * B ^ (k - 1) * ‖x - y‖) := by
            gcongr
      _ = (↑(k + 1) * B ^ k) * ‖x - y‖ := by
            cases k with
            | zero => simp
            | succ k' =>
              simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
              rw [pow_succ']
              ring

private lemma exists_poly_approx {a : ℂ} (ha : a ≠ 0) (m : ℕ) (c : ℕ → ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : Polynomial ℂ, ∀ z ∈ closedBall (0 : ℂ) (‖a‖ / 2),
      ‖principalPart m c a z - Q.eval z‖ ≤ ε := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let B : ℝ := 2 / ‖a‖
  have hB_pos : 0 < B := by positivity
  let C : ℝ := ∑ k ∈ Finset.Icc 1 m, ‖c k‖ * k * B ^ (k - 1) * B
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun k _ => by positivity
  have htend : Tendsto (fun M : ℕ => C * (1 / 2 : ℝ) ^ M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M, hM⟩ := htend ε hε
  have hM_bound : C * (1 / 2 : ℝ) ^ M < ε := by
    have h := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nonneg (by positivity))] at h
    exact h
  let S : Polynomial ℂ :=
    Polynomial.C (-(a⁻¹)) * ∑ j ∈ Finset.range M, (Polynomial.C (a⁻¹) * Polynomial.X) ^ j
  let Q : Polynomial ℂ := ∑ k ∈ Finset.Icc 1 m, Polynomial.C (c k) * S ^ k
  refine ⟨Q, fun z hz => ?_⟩
  rw [mem_closedBall, dist_eq_norm, sub_zero] at hz
  have hz_ne_a : z ≠ a := fun h => by
    rw [h] at hz
    linarith
  have hza_norm : ‖z / a‖ ≤ 1 / 2 := by
    rw [norm_div]
    exact (div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  have h_inv_bound : ‖(1 : ℂ) / (z - a)‖ ≤ B := by
    rw [norm_div, norm_one]
    have h_low : ‖a‖ / 2 ≤ ‖z - a‖ := by
      have := norm_sub_norm_le a z
      rw [norm_sub_rev] at this
      linarith
    have h_div := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 < ‖a‖ / 2) h_low
    simpa [B, div_div_eq_mul_div] using h_div
  have hS_eval : S.eval z = (-(a⁻¹)) * ∑ j ∈ Finset.range M, (z / a) ^ j := by
    simp only [S, Polynomial.eval_mul, Polynomial.eval_C]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp [div_eq_inv_mul]
  have hS_bound : ‖S.eval z‖ ≤ B := by
    rw [hS_eval, norm_mul, norm_neg, norm_inv]
    have hsum : ‖∑ j ∈ Finset.range M, (z / a) ^ j‖ ≤ ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hza_norm j
    have hgeom : ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j ≤ 2 := by
      have h_eq : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          ring
      rw [h_eq M]
      have : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
      linarith
    calc
      ‖a‖⁻¹ * ‖∑ j ∈ Finset.range M, (z / a) ^ j‖ ≤ ‖a‖⁻¹ * 2 := by
        gcongr
        exact le_trans hsum hgeom
      _ = B := by simp [B]; ring
  have h_err : ‖(1 : ℂ) / (z - a) - S.eval z‖ ≤ (1 / 2 : ℝ) ^ M * B := by
    rw [hS_eval, inv_sub_geom_error a z ha hz_ne_a M, norm_div, norm_pow, div_eq_mul_inv]
    have h1 : ‖z / a‖ ^ M ≤ (1 / 2 : ℝ) ^ M := pow_le_pow_left₀ (norm_nonneg _) hza_norm M
    have h2 : ‖z - a‖⁻¹ ≤ B := by simpa [one_div] using h_inv_bound
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hQ_eval : Q.eval z = ∑ k ∈ Finset.Icc 1 m, c k * (S.eval z) ^ k := by
    change (Polynomial.evalRingHom z) Q = _
    simp [Q, map_sum]
  rw [principalPart, hQ_eval, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  have h_term : ∀ k ∈ Finset.Icc 1 m,
      ‖c k / (z - a) ^ k - c k * (S.eval z) ^ k‖ ≤
        ‖c k‖ * k * B ^ (k - 1) * B * (1 / 2 : ℝ) ^ M := fun k _ => by
    have h_eq : c k / (z - a) ^ k - c k * (S.eval z) ^ k =
        c k * (((1 : ℂ) / (z - a)) ^ k - (S.eval z) ^ k) := by
      rw [one_div, inv_pow, div_eq_mul_inv, mul_sub]
    rw [h_eq, norm_mul]
    have h_pow := pow_sub_pow_norm_le h_inv_bound hS_bound k
    calc
      ‖c k‖ * ‖((1 : ℂ) / (z - a)) ^ k - (S.eval z) ^ k‖
          ≤ ‖c k‖ * (k * B ^ (k - 1) * ‖(1 : ℂ) / (z - a) - S.eval z‖) := by gcongr
      _ ≤ ‖c k‖ * (k * B ^ (k - 1) * ((1 / 2 : ℝ) ^ M * B)) := by gcongr
      _ = ‖c k‖ * k * B ^ (k - 1) * B * (1 / 2 : ℝ) ^ M := by ring
  refine le_trans (Finset.sum_le_sum h_term) ?_
  rw [← Finset.sum_mul]
  exact hM_bound.le

private lemma polynomial_differentiable (p : Polynomial ℂ) :
    Differentiable ℂ (fun z => p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.fun_add hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using (by fun_prop : Differentiable ℂ (fun z => a * z ^ n))

/-- **Mittag-Leffler's theorem**: given an injective sequence `a : ℕ → ℂ` with `‖a n‖ → ∞`,
orders `m : ℕ → ℕ`, and coefficients `c : ℕ → ℕ → ℂ`, there exist polynomials `Q : ℕ → Polynomial ℂ`
such that `f z = ∑' n, (principalPart (m n) (c n) (a n) z - (Q n).eval z)` satisfies:
1. for every `z ∉ Set.range a`, the series is `Summable`;
2. the partial sums converge locally uniformly to `f` on `(Set.range a)ᶜ`;
3. `f` is complex differentiable on `(Set.range a)ᶜ`;
4. for every `k : ℕ`, `f z - principalPart (m k) (c k) (a k) z` extends holomorphically to an
   open ball around `a k`. -/
theorem mittag_leffler_theorem {a : ℕ → ℂ} (ha_inj : Function.Injective a)
    (ha_tend : Tendsto (fun n => ‖a n‖) atTop atTop)
    (m : ℕ → ℕ) (c : ℕ → ℕ → ℂ) :
    ∃ (Q : ℕ → Polynomial ℂ) (f : ℂ → ℂ),
      (∀ z, f z = ∑' n : ℕ, (principalPart (m n) (c n) (a n) z - (Q n).eval z)) ∧
      (∀ z ∉ Set.range a, Summable (fun n : ℕ => principalPart (m n) (c n) (a n) z - (Q n).eval z)) ∧
      TendstoLocallyUniformlyOn
        (fun N z => ∑ n ∈ Finset.range N, (principalPart (m n) (c n) (a n) z - (Q n).eval z))
        f atTop (Set.range a)ᶜ ∧
      DifferentiableOn ℂ f (Set.range a)ᶜ ∧
      (∀ k : ℕ, ∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (a k) r) ∧
        ∀ z ∈ ball (a k) r \ {a k}, f z - principalPart (m k) (c k) (a k) z = g z) := by
  have h_choose : ∀ n : ℕ, ∃ Qn : Polynomial ℂ,
      a n ≠ 0 → ∀ z ∈ closedBall (0 : ℂ) (‖a n‖ / 2),
        ‖principalPart (m n) (c n) (a n) z - Qn.eval z‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    by_cases hn : a n = 0
    · exact ⟨0, fun h => absurd hn h⟩
    · obtain ⟨Qn, hQn⟩ := exists_poly_approx hn (m n) (c n) ((1 / 2 : ℝ) ^ n) (by positivity)
      exact ⟨Qn, fun _ => hQn⟩
  choose Q hQ using h_choose
  let term : ℕ → ℂ → ℂ := fun n z => principalPart (m n) (c n) (a n) z - (Q n).eval z
  let f : ℂ → ℂ := fun z => ∑' n : ℕ, term n z
  have h_ball_tail : ∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ n ≥ N,
      a n ≠ 0 ∧ 2 * R ≤ ‖a n‖ ∧ ∀ z ∈ ball (0 : ℂ) R, ‖term n z‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro R hR
    rw [tendsto_atTop_atTop] at ha_tend
    obtain ⟨N, hN⟩ := ha_tend (2 * R)
    refine ⟨N, fun n hn => ?_⟩
    have hnorm : 2 * R ≤ ‖a n‖ := hN n hn
    have hne : a n ≠ 0 := fun h0 => by rw [h0, norm_zero] at hnorm; linarith
    refine ⟨hne, hnorm, fun z hz => hQ n hne z ?_⟩
    rw [mem_ball, dist_eq_norm, sub_zero] at hz
    rw [mem_closedBall, dist_eq_norm, sub_zero]
    linarith
  have h_summable : ∀ z ∉ Set.range a, Summable (fun n => term n z) := by
    intro z _
    obtain ⟨N, hN⟩ := h_ball_tail (‖z‖ + 1) (by positivity)
    rw [← summable_nat_add_iff N]
    refine Summable.of_norm_bounded (g := fun k => (1 / 2 : ℝ) ^ (k + N)) ?_ fun k => ?_
    · exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective N))
    · exact (hN (k + N) (Nat.le_add_left N k)).2.2 z (by simp [mem_ball, dist_eq_norm])
  have h_term_diff : ∀ n : ℕ, DifferentiableOn ℂ (term n) (Set.range a)ᶜ := fun n z hz => by
    have hz_ne : z ≠ a n := fun h => hz (h ▸ Set.mem_range_self n)
    exact ((differentiableAt_principalPart hz_ne).sub
      ((polynomial_differentiable (Q n)) z)).differentiableWithinAt
  have h_unif : TendstoLocallyUniformlyOn
      (fun N z => ∑ n ∈ Finset.range N, term n z) f atTop (Set.range a)ᶜ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_compl_range ha_tend)]
    intro K hKU hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
    have hR' : 0 < max R 1 := by positivity
    have hK_ball : K ⊆ ball 0 (max R 1) := hR.trans (ball_subset_ball (le_max_left R 1))
    obtain ⟨N₀, hN₀⟩ := h_ball_tail (max R 1) hR'
    have h_geom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + N₀)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective N₀)
    have h_tail_unif := tendstoUniformlyOn_tsum h_geom fun k z hz =>
      (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2.2 z (hK_ball hz)
    rw [Metric.tendstoUniformlyOn_iff] at h_tail_unif ⊢
    intro ε hε
    obtain ⟨s, hs⟩ := eventually_atTop.mp (h_tail_unif ε hε)
    obtain ⟨M₀, hM₀⟩ := Finset.exists_nat_subset_range s
    rw [eventually_atTop]
    refine ⟨N₀ + M₀, fun N hN z hz => ?_⟩
    have h_sum_split : ∑ n ∈ Finset.range N, term n z =
        (∑ n ∈ Finset.range N₀, term n z) +
        ∑ k ∈ Finset.range (N - N₀), term (k + N₀) z := by
      have hle : N₀ ≤ N := le_trans (Nat.le_add_right N₀ M₀) hN
      conv_lhs => rw [← Nat.add_sub_cancel' hle, Finset.sum_range_add]
      simp_rw [Nat.add_comm N₀]
    have h_tsum_split : f z = (∑ n ∈ Finset.range N₀, term n z) +
        ∑' k : ℕ, term (k + N₀) z := by
      have hs := h_summable z (hKU hz)
      exact (hs.sum_add_tsum_nat_add N₀).symm
    rw [h_tsum_split, h_sum_split, dist_add_left]
    exact hs (Finset.range (N - N₀)) (hM₀.trans (Finset.range_mono (Nat.le_sub_of_add_le' hN))) z hz
  have h_diff : DifferentiableOn ℂ f (Set.range a)ᶜ := by
    refine h_unif.differentiableOn (Eventually.of_forall fun N => ?_) (isOpen_compl_range ha_tend)
    exact DifferentiableOn.fun_sum fun n _ => h_term_diff n
  refine ⟨Q, f, fun _ => rfl, h_summable, h_unif, h_diff, fun k => ?_⟩
  let R : ℝ := ‖a k‖ + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨N₀, hN₀⟩ := h_ball_tail R hR_pos
  let N := max N₀ (k + 1)
  have hN_ge : N₀ ≤ N := le_max_left _ _
  have hk_lt : k < N := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)
  let S_bad : Finset ℂ := ((Finset.range N).erase k).image a
  have ha_k_not_mem : a k ∉ S_bad := by
    intro hmem
    obtain ⟨n, hn, han⟩ := Finset.mem_image.mp hmem
    exact (Finset.ne_of_mem_erase hn) (ha_inj han)
  have hopen_good : IsOpen (ball (0 : ℂ) R ∩ (S_bad : Set ℂ)ᶜ) :=
    isOpen_ball.inter (Finset.finite_toSet S_bad).isClosed.isOpen_compl
  have hak_mem : a k ∈ ball (0 : ℂ) R ∩ (S_bad : Set ℂ)ᶜ := by
    refine ⟨?_, ha_k_not_mem⟩
    simp [mem_ball, dist_eq_norm, R]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_good (a k) hak_mem
  let tail : ℂ → ℂ := fun z => ∑' j : ℕ, term (j + N) z
  let g : ℂ → ℂ := fun z =>
    (∑ n ∈ (Finset.range N).erase k, term n z) - (Q k).eval z + tail z
  have h_tail_diff : DifferentiableOn ℂ tail (ball (a k) r) := by
    have h_geom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + N)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective N)
    refine differentiableOn_tsum_of_summable_norm h_geom (fun j z hz => ?_) isOpen_ball
      fun j z hz => ?_
    · have hz_ball : z ∈ ball (0 : ℂ) R := (hr_sub hz).1
      have h_pack := hN₀ (j + N) (le_trans hN_ge (Nat.le_add_left N j))
      have hne : z ≠ a (j + N) := fun h => by
        rw [mem_ball, dist_eq_norm, sub_zero, h] at hz_ball
        linarith [h_pack.2.1]
      exact ((differentiableAt_principalPart hne).sub
        ((polynomial_differentiable (Q (j + N))) z)).differentiableWithinAt
    · exact (hN₀ (j + N) (le_trans hN_ge (Nat.le_add_left N j))).2.2 z (hr_sub hz).1
  refine ⟨r, hr_pos, g, ?_, fun z hz => ?_⟩
  · refine ((DifferentiableOn.fun_sum fun n hn => ?_).sub
      (polynomial_differentiable (Q k)).differentiableOn).add h_tail_diff
    intro z hz_r
    have hz_not_bad : z ∉ S_bad := (hr_sub hz_r).2
    have hne : z ≠ a n := fun h => hz_not_bad (Finset.mem_coe.mpr (h ▸ Finset.mem_image_of_mem a hn))
    exact ((differentiableAt_principalPart hne).sub
      ((polynomial_differentiable (Q n)) z)).differentiableWithinAt
  · have hz_ball : z ∈ ball (0 : ℂ) R := (hr_sub hz.1).1
    have hz_not_bad : z ∉ S_bad := (hr_sub hz.1).2
    have hz_not_range : z ∉ Set.range a := by
      rintro ⟨n, rfl⟩
      by_cases hn : n < N
      · by_cases hnk : n = k
        · exact hz.2 (by simp [hnk])
        · exact hz_not_bad (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem a (Finset.mem_erase.mpr ⟨hnk, Finset.mem_range.mpr hn⟩)))
      · have hle : N ≤ n := not_lt.mp hn
        have h_pack := hN₀ n (le_trans hN_ge hle)
        rw [mem_ball, dist_eq_norm, sub_zero] at hz_ball
        linarith [h_pack.2.1]
    have hs := h_summable z hz_not_range
    have h_split : f z = (∑ n ∈ Finset.range N, term n z) + tail z := (hs.sum_add_tsum_nat_add N).symm
    rw [h_split, ← Finset.add_sum_erase (Finset.range N) (fun n => term n z)
      (Finset.mem_range.mpr hk_lt)]
    simp only [g, term]
    ring

end

end MittagLeffler
