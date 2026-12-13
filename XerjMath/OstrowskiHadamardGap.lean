module

public import Mathlib

/-!
# Ostrowski-Hadamard Gap Theorem

We formalize the **Ostrowski-Hadamard gap theorem** (1921 / 1892):
If a power series `f(z) = ∑' k : ℕ, a k * z ^ (p k)` has radius of convergence `1`
(converges on `{z : ℂ | ‖z‖ < 1}` and `¬ Summable (fun k => ‖a k‖ * R ^ (p k))` for every `R > 1`)
and satisfies Hadamard's lacunarity condition `p (k + 1) ≥ (1 + δ) * p k` for some `δ > 0`
(with `0 < p 0`), then `f` cannot be analytically continued across any point `z₀` on the unit
circle `‖z₀‖ = 1` (the unit circle is a natural boundary for `f`).

The proof follows Mordell's (1927) elementary substitution `z = (w^m + w^(m+1)) / 2`:
choosing `m` with `1 / m < δ` makes the degree blocks `[m * p k, (m + 1) * p k]` pairwise
disjoint, and analyticity at `z₀ = 1` (after rotating by `z₀`) extends `w ↦ f(φ(w))`
holomorphically to a disk `B(0, 1 + 2η)` strictly larger than the unit disk, forcing
`∑' k, ‖a k‖ * ((1 + η)^m * (1 + η/2))^(p k) < ∞`, contradicting radius of convergence `1`.
-/

namespace OstrowskiHadamardGap

open Complex Filter Topology

public section

/-- If `0 < p 0` and `(1 + δ) * p k ≤ p (k + 1)` with `δ > 0`, then `p k > 0`,
`StrictMono p`, and `k + 1 ≤ p k` for all `k`. -/
lemma hadamard_pos_strictMono {p : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ) (hp0 : 0 < p 0)
    (hgap : ∀ k : ℕ, (1 + δ) * (p k : ℝ) ≤ (p (k + 1) : ℝ)) :
    (∀ k : ℕ, 0 < p k) ∧ StrictMono p ∧ (∀ k : ℕ, k + 1 ≤ p k) := by
  have hpos : ∀ k : ℕ, 0 < p k := by
    intro k
    induction k with
    | zero => exact hp0
    | succ k ih =>
      have hk_pos : (0 : ℝ) < (p k : ℝ) := Nat.cast_pos.mpr ih
      have h1 : (p k : ℝ) < (p (k + 1) : ℝ) := by nlinarith [hgap k]
      have h2 : p k < p (k + 1) := by exact_mod_cast h1
      omega
  have hlt : ∀ k : ℕ, p k < p (k + 1) := fun k => by
    have hk_pos : (0 : ℝ) < (p k : ℝ) := Nat.cast_pos.mpr (hpos k)
    have h1 : (p k : ℝ) < (p (k + 1) : ℝ) := by nlinarith [hgap k]
    exact_mod_cast h1
  have hsm : StrictMono p := strictMono_nat_of_lt_succ hlt
  have hge : ∀ k : ℕ, k + 1 ≤ p k := by
    intro k
    induction k with
    | zero => exact hp0
    | succ k ih =>
      have := hlt k
      omega
  exact ⟨hpos, hsm, hge⟩

/-- For `‖w‖ ≤ 1` and `w ≠ 1`, we have `‖1 + w‖ < 2`. -/
lemma norm_one_add_lt_two {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) : ‖1 + w‖ < 2 := by
  have hsq : ‖1 + w‖ ^ 2 < 2 ^ 2 := by
    have hnorm : ‖1 + w‖ ^ 2 = 1 + 2 * w.re + ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      ring
    have hw_sq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    have hre_lt : w.re < 1 := by
      by_contra hle
      push Not at hle
      have hre_sq : 1 ≤ w.re ^ 2 := by nlinarith
      have hns : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have him0 : w.im = 0 := by nlinarith [sq_nonneg w.im]
      have hre1 : w.re = 1 := by nlinarith
      apply hw1
      exact Complex.ext hre1 him0
    linarith
  nlinarith [norm_nonneg (1 + w)]

/-- Expansion of `((w^m + w^(m+1)) / 2)^q` as a finite sum over degrees `m*q .. (m+1)*q`. -/
lemma mordell_poly_expansion (m q : ℕ) (w : ℂ) :
    ((w ^ m + w ^ (m + 1)) / 2) ^ q =
      ((1 / 2 : ℂ) ^ q) *
        ∑ j ∈ Finset.range (q + 1), (Nat.choose q j : ℂ) * w ^ (m * q + j) := by
  have hfac : (w ^ m + w ^ (m + 1)) / 2 = (1 / 2 : ℂ) * w ^ m * (1 + w) := by
    rw [pow_succ]; ring
  rw [hfac, mul_pow, mul_pow, ← pow_mul, add_comm 1 w, add_pow, mul_assoc ((1 / 2 : ℂ) ^ q)]
  simp only [one_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

/-- If `f(z) = ∑' n, c n * z ^ n` on `Metric.ball 0 r` (`r > 0`) and `‖f z‖ ≤ C * ‖z‖ ^ (N + 1)`
near `0`, then `c n = 0` for all `n ≤ N`. -/
lemma coeff_eq_zero_of_bound_pow {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n => c n * z ^ n) (f z))
    {N : ℕ} (hbd : ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z‖ ≤ C * ‖z‖ ^ (N + 1)) :
    ∀ n ≤ N, c n = 0 := by
  obtain ⟨C, hC⟩ := hbd
  have hsum_half : Summable (fun m => c m * ((r / 2 : ℝ) : ℂ) ^ m) :=
    (hf ((r / 2 : ℝ) : ℂ) (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
      linarith)).summable
  obtain ⟨M, hM_pos, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ, ‖c m‖ ≤ M * (2 / r) ^ m := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsum_half.tendsto_atTop_zero 1 zero_lt_one
    let M : ℝ := 1 + ∑ m ∈ Finset.range N₀, ‖c m * ((r / 2 : ℝ) : ℂ) ^ m‖
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ m ∈ Finset.range N₀, ‖c m * ((r / 2 : ℝ) : ℂ) ^ m‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    refine ⟨M, hM_pos, fun m => ?_⟩
    have hterm_le : ‖c m * ((r / 2 : ℝ) : ℂ) ^ m‖ ≤ M := by
      by_cases hm : m < N₀
      · have h1 : ‖c m * ((r / 2 : ℝ) : ℂ) ^ m‖ ≤
            ∑ i ∈ Finset.range N₀, ‖c i * ((r / 2 : ℝ) : ℂ) ^ i‖ :=
          Finset.single_le_sum (fun i _ => norm_nonneg (c i * ((r / 2 : ℝ) : ℂ) ^ i))
            (Finset.mem_range.mpr hm)
        linarith
      · have h1 := (hN₀ m (Nat.le_of_not_lt hm)).le
        rw [dist_zero_right] at h1
        have : 0 ≤ ∑ i ∈ Finset.range N₀, ‖c i * ((r / 2 : ℝ) : ℂ) ^ i‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
    rw [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hterm_le
    have hr2_pos : 0 < (r / 2) ^ m := pow_pos (by positivity) m
    calc ‖c m‖ = (‖c m‖ * (r / 2) ^ m) * ((r / 2) ^ m)⁻¹ := by
          rw [mul_inv_cancel_right₀ hr2_pos.ne']
      _ ≤ M * ((r / 2) ^ m)⁻¹ := by gcongr
      _ = M * (2 / r) ^ m := by rw [← inv_pow, inv_div]
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h_ev : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        ‖c n‖ ≤ C * ‖z‖ ^ (N + 1 - n) + 2 * M * (2 / r) ^ (n + 1) * ‖z‖ := by
      have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖f z‖ ≤ C * ‖z‖ ^ (N + 1) :=
        hC.filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) (min (r / 4) r) :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (lt_min (by positivity) hr))
      have h3 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := eventually_mem_nhdsWithin
      filter_upwards [h1, h2, h3] with z hzC hz_ball hz_ne
      rw [Metric.mem_ball, dist_zero_right] at hz_ball
      have hz_r : z ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hz_ball.trans_le (min_le_right _ _)
      have hz_r4 : ‖z‖ < r / 4 := hz_ball.trans_le (min_le_left _ _)
      have hsum_z := hf z hz_r
      have hsplit : f z = ∑ m ∈ Finset.range (n + 1), c m * z ^ m +
          ∑' k : ℕ, c (n + 1 + k) * z ^ (n + 1 + k) := by
        rw [← hsum_z.tsum_eq]
        simp_rw [add_comm (n + 1) _]
        exact (hsum_z.summable.sum_add_tsum_nat_add (n + 1)).symm
      have hfin : ∑ m ∈ Finset.range (n + 1), c m * z ^ m = c n * z ^ n := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
        intro m hm
        have hm_lt : m < n := Finset.mem_range.mp hm
        rw [ih m hm_lt (by omega), zero_mul]
      rw [hfin] at hsplit
      have hz_pow_ne : z ^ n ≠ 0 := pow_ne_zero n hz_ne
      have hcn_eq : c n = f z / z ^ n - ∑' k : ℕ, c (n + 1 + k) * z ^ (k + 1) := by
        have htail_eq : ∑' k : ℕ, c (n + 1 + k) * z ^ (n + 1 + k) =
            z ^ n * ∑' k : ℕ, c (n + 1 + k) * z ^ (k + 1) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun k => ?_
          rw [show n + 1 + k = n + (k + 1) by omega, pow_add]
          ring
        rw [htail_eq] at hsplit
        field_simp [hz_pow_ne]
        linear_combination -hsplit
      have hq_nonneg : 0 ≤ (2 / r) * ‖z‖ := by positivity
      have hq_le : (2 / r) * ‖z‖ ≤ 1 / 2 := by
        have : (2 / r) * ‖z‖ < (2 / r) * (r / 4) := mul_lt_mul_of_pos_left hz_r4 (by positivity)
        have h_eq : (2 / r) * (r / 4) = 1 / 2 := by field_simp [hr.ne']; norm_num
        linarith
      have hq_lt1 : (2 / r) * ‖z‖ < 1 := lt_of_le_of_lt hq_le (by norm_num)
      have htail_bd : ‖∑' k : ℕ, c (n + 1 + k) * z ^ (k + 1)‖ ≤
          2 * M * (2 / r) ^ (n + 1) * ‖z‖ := by
        have hmaj : Summable (fun k : ℕ => M * (2 / r) ^ (n + 1) * ‖z‖ * ((2 / r) * ‖z‖) ^ k) :=
          (summable_geometric_of_lt_one hq_nonneg hq_lt1).mul_left _
        have hterm : ∀ k : ℕ, ‖c (n + 1 + k) * z ^ (k + 1)‖ ≤
            M * (2 / r) ^ (n + 1) * ‖z‖ * ((2 / r) * ‖z‖) ^ k := fun k => by
          rw [norm_mul, norm_pow]
          calc ‖c (n + 1 + k)‖ * ‖z‖ ^ (k + 1)
              ≤ (M * (2 / r) ^ (n + 1 + k)) * ‖z‖ ^ (k + 1) := by gcongr; exact hM _
            _ = M * (2 / r) ^ (n + 1) * ‖z‖ * ((2 / r) * ‖z‖) ^ k := by
                rw [pow_add, pow_succ', mul_pow]; ring
        calc ‖∑' k : ℕ, c (n + 1 + k) * z ^ (k + 1)‖
            ≤ ∑' k : ℕ, ‖c (n + 1 + k) * z ^ (k + 1)‖ :=
              norm_tsum_le_tsum_norm (Summable.of_norm_bounded hmaj hterm).norm
          _ ≤ ∑' k : ℕ, M * (2 / r) ^ (n + 1) * ‖z‖ * ((2 / r) * ‖z‖) ^ k :=
              (Summable.of_norm_bounded hmaj hterm).norm.tsum_le_tsum hterm hmaj
          _ = M * (2 / r) ^ (n + 1) * ‖z‖ * (1 - (2 / r) * ‖z‖)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt1]
          _ ≤ M * (2 / r) ^ (n + 1) * ‖z‖ * 2 := by
              gcongr
              rw [inv_le_iff_one_le_mul₀ (by linarith)]
              linarith
          _ = 2 * M * (2 / r) ^ (n + 1) * ‖z‖ := by ring
      have hf_bd : ‖f z / z ^ n‖ ≤ C * ‖z‖ ^ (N + 1 - n) := by
        rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz_ne) n)]
        calc ‖f z‖ ≤ C * ‖z‖ ^ (N + 1) := hzC
          _ = C * ‖z‖ ^ (N + 1 - n) * ‖z‖ ^ n := by
              rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      calc ‖c n‖ = ‖f z / z ^ n - ∑' k : ℕ, c (n + 1 + k) * z ^ (k + 1)‖ := by rw [hcn_eq]
        _ ≤ ‖f z / z ^ n‖ + ‖∑' k : ℕ, c (n + 1 + k) * z ^ (k + 1)‖ := norm_sub_le _ _
        _ ≤ C * ‖z‖ ^ (N + 1 - n) + 2 * M * (2 / r) ^ (n + 1) * ‖z‖ := add_le_add hf_bd htail_bd
    have htend_zero : Filter.Tendsto (fun z : ℂ =>
        C * ‖z‖ ^ (N + 1 - n) + 2 * M * (2 / r) ^ (n + 1) * ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hnorm_t : Filter.Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
        (continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
      have hpow_t : Filter.Tendsto (fun z : ℂ => C * ‖z‖ ^ (N + 1 - n)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        have h1 : N + 1 - n ≠ 0 := by omega
        simpa [zero_pow h1] using tendsto_const_nhds.mul (hnorm_t.pow (N + 1 - n))
      have hlin_t : Filter.Tendsto (fun z : ℂ => 2 * M * (2 / r) ^ (n + 1) * ‖z‖)
          (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hnorm_t
      simpa using hpow_t.add hlin_t
    have hle0 : ‖c n‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend_zero h_ev
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-- If `f(z) = ∑' k, b k * z ^ (p k)` converges on `Metric.ball 0 1` with `StrictMono p`,
then `f` is complex-differentiable on `Metric.ball 0 1`. -/
lemma differentiableOn_lacunary {b : ℕ → ℂ} {p : ℕ → ℕ} (hp : StrictMono p)
    (hconv : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun k : ℕ => b k * z ^ (p k))) :
    DifferentiableOn ℂ (fun z => ∑' k : ℕ, b k * z ^ (p k)) (Metric.ball 0 1) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hzr_pos : 0 < r := (norm_nonneg z).trans_lt hzr
  have hsum_r : Summable (fun k : ℕ => b k * (r : ℂ) ^ (p k)) := by
    refine hconv (r : ℂ) ?_
    rwa [Complex.norm_real, Real.norm_of_nonneg hzr_pos.le]
  obtain ⟨M, _, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖b k‖ * r ^ (p k) ≤ M := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsum_r.tendsto_atTop_zero 1 zero_lt_one
    refine ⟨1 + ∑ k ∈ Finset.range N₀, ‖b k * (r : ℂ) ^ (p k)‖, ?_, fun k => ?_⟩
    · have : 0 ≤ ∑ k ∈ Finset.range N₀, ‖b k * (r : ℂ) ^ (p k)‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    · have h1 : ‖b k * (r : ℂ) ^ (p k)‖ ≤ 1 + ∑ i ∈ Finset.range N₀, ‖b i * (r : ℂ) ^ (p i)‖ := by
        by_cases hk : k < N₀
        · have := Finset.single_le_sum (fun i _ => norm_nonneg (b i * (r : ℂ) ^ (p i)))
            (Finset.mem_range.mpr hk)
          linarith
        · have := (hN₀ k (Nat.le_of_not_lt hk)).le
          rw [dist_zero_right] at this
          have hs : 0 ≤ ∑ i ∈ Finset.range N₀, ‖b i * (r : ℂ) ^ (p i)‖ :=
            Finset.sum_nonneg fun _ _ => norm_nonneg _
          linarith
      rwa [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hzr_pos.le] at h1
  -- Apply `tendstoUniformlyOn_tsum` on `Metric.closedBall 0 r₀` where `‖z‖ < r₀ < r`
  obtain ⟨r₀, hzr₀, hr₀r⟩ := exists_between hzr
  have hr₀_pos : 0 < r₀ := (norm_nonneg z).trans_lt hzr₀
  have hq_nn : 0 ≤ r₀ / r := div_nonneg hr₀_pos.le hzr_pos.le
  have hq_lt1 : r₀ / r < 1 := (div_lt_one hzr_pos).mpr hr₀r
  have hu_sum : Summable (fun k : ℕ => M * (r₀ / r) ^ k) :=
    (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left M
  have h_unif : TendstoLocallyUniformlyOn
      (fun s : Finset ℕ => fun w : ℂ => ∑ k ∈ s, b k * w ^ (p k))
      (fun w : ℂ => ∑' k : ℕ, b k * w ^ (p k))
      Filter.atTop (Metric.ball 0 r₀) := by
    refine (tendstoUniformlyOn_tsum hu_sum fun k w hw => ?_).tendstoLocallyUniformlyOn
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_pow]
    calc ‖b k‖ * ‖w‖ ^ (p k)
        ≤ ‖b k‖ * r₀ ^ (p k) := by gcongr
      _ = (‖b k‖ * r ^ (p k)) * (r₀ / r) ^ (p k) := by
          rw [div_pow, div_eq_mul_inv, mul_comm (‖b k‖), mul_assoc,
            mul_left_comm (r ^ (p k)), mul_inv_cancel₀ (pow_pos hzr_pos (p k)).ne']; ring
      _ ≤ M * (r₀ / r) ^ (p k) := by gcongr; exact hM k
      _ ≤ M * (r₀ / r) ^ k := by
          have hM_nn : 0 ≤ M :=
            (mul_nonneg (norm_nonneg (b 0)) (by positivity)).trans (hM 0)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hq_nn hq_lt1.le (hp.id_le k)) hM_nn
  have h_diff_fin : ∀ s : Finset ℕ, DifferentiableOn ℂ
      (fun w : ℂ => ∑ k ∈ s, b k * w ^ (p k)) (Metric.ball 0 r₀) := fun s =>
    (Differentiable.fun_sum fun k _ => (differentiable_const _).mul (differentiable_pow _)).differentiableOn
  exact ((h_unif.differentiableOn (Filter.Eventually.of_forall h_diff_fin)
    Metric.isOpen_ball).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]))).differentiableWithinAt

/-- Identifying the power series coefficient `c (m * p k + j)` of `H(w) = ∑' k, b k * φ(w)^(p k)`
on the block `[m * p k, (m + 1) * p k]`. -/
lemma mordell_block_coeff {b : ℕ → ℂ} {p : ℕ → ℕ} {m : ℕ}
    (hp_mono : StrictMono p)
    (hm_gap_lt : ∀ {k l : ℕ}, k < l → (m + 1) * p k < m * p l)
    (hg_conv : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun k : ℕ => b k * z ^ (p k)))
    {H : ℂ → ℂ} {c : ℕ → ℂ} {R₁ : ℝ} (hR₁_pos : 0 < R₁)
    (hH_sum : ∀ w ∈ Metric.ball (0 : ℂ) R₁, HasSum (fun n => c n * w ^ n) (H w))
    (hH_eq_g : ∀ w : ℂ, ‖w‖ < 1 / 2 →
      H w = ∑' k : ℕ, b k * (((w ^ m + w ^ (m + 1)) / 2) ^ (p k)))
    (k j : ℕ) (hj : j ∈ Finset.range (p k + 1)) :
    c (m * p k + j) = b k * ((1 / 2 : ℂ) ^ (p k)) * (Nat.choose (p k) j : ℂ) := by
  let φ : ℂ → ℂ := fun w => (w ^ m + w ^ (m + 1)) / 2
  have hj_le : j ≤ p k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let N : ℕ := (m + 1) * p k
  let P : ℂ → ℂ := fun w => ∑ i ∈ Finset.range (k + 1), b i * (φ w) ^ (p i)
  let d : ℕ → ℂ := fun n =>
    ∑ i ∈ Finset.range (k + 1),
      if m * p i ≤ n ∧ n ≤ (m + 1) * p i then
        b i * ((1 / 2 : ℂ) ^ (p i)) * (Nat.choose (p i) (n - m * p i) : ℂ)
      else 0
  have hP_eq : ∀ w : ℂ, P w = ∑ n ∈ Finset.range (N + 1), d n * w ^ n := fun w => by
    have h1 : P w = ∑ i ∈ Finset.range (k + 1),
        ∑ j' ∈ Finset.range (p i + 1),
          (b i * ((1 / 2 : ℂ) ^ (p i)) * (Nat.choose (p i) j' : ℂ)) * w ^ (m * p i + j') := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [φ, mordell_poly_expansion, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      ring
    rw [h1]
    let S_P : Finset ℕ := (Finset.range (k + 1)).biUnion (fun i =>
      (Finset.range (p i + 1)).image (fun j' => m * p i + j'))
    have hdisj_P : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint
        (fun i => (Finset.range (p i + 1)).image (fun j' => m * p i + j')) := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro n hn₁ hn₂
      rw [Finset.mem_image] at hn₁ hn₂
      obtain ⟨j₁, hj₁, rfl⟩ := hn₁
      obtain ⟨j₂, hj₂, heq⟩ := hn₂
      have hj₁_le : j₁ ≤ p i₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
      have hj₂_le : j₂ ≤ p i₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hm_gap_lt hlt; nlinarith
      · have := hm_gap_lt hgt; nlinarith
    have h_eq_d : ∀ i ∈ Finset.range (k + 1), ∀ j' ∈ Finset.range (p i + 1),
        b i * ((1 / 2 : ℂ) ^ (p i)) * (Nat.choose (p i) j' : ℂ) = d (m * p i + j') := by
      intro i hi j' hj'
      have hj'_le : j' ≤ p i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
      dsimp only [d]
      rw [Finset.sum_eq_single_of_mem i hi]
      · have h_in : m * p i ≤ m * p i + j' ∧ m * p i + j' ≤ (m + 1) * p i :=
          ⟨Nat.le_add_right _ _, by nlinarith⟩
        simp only [h_in, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      · intro i' _ hne
        have h_not : ¬ (m * p i' ≤ m * p i + j' ∧ m * p i + j' ≤ (m + 1) * p i') := by
          intro h_in
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hm_gap_lt hlt; nlinarith
          · have := hm_gap_lt hgt; nlinarith
        simp only [h_not, ↓reduceIte]
    have h_bi : ∑ i ∈ Finset.range (k + 1), ∑ j' ∈ Finset.range (p i + 1),
          (b i * ((1 / 2 : ℂ) ^ (p i)) * (Nat.choose (p i) j' : ℂ)) * w ^ (m * p i + j') =
        ∑ n ∈ S_P, d n * w ^ n := by
      rw [Finset.sum_biUnion hdisj_P]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      rw [h_eq_d i hi j' hj']
    rw [h_bi]
    have hS_sub : S_P ⊆ Finset.range (N + 1) := by
      intro n hn
      rw [Finset.mem_biUnion] at hn
      obtain ⟨i, hi, hn'⟩ := hn
      rw [Finset.mem_image] at hn'
      obtain ⟨j', hj', rfl⟩ := hn'
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj'_le : j' ≤ p i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
      have hpi_le : p i ≤ p k := hp_mono.monotone hi_le
      rw [Finset.mem_range]
      have : m * p i + j' ≤ N := by dsimp [N]; nlinarith
      exact Nat.lt_succ_of_le this
    refine Finset.sum_subset hS_sub fun n _ hn_not => ?_
    have hd0 : d n = 0 := by
      dsimp only [d]
      refine Finset.sum_eq_zero fun i hi => ?_
      have h_not : ¬ (m * p i ≤ n ∧ n ≤ (m + 1) * p i) := by
        intro h_in
        apply hn_not
        rw [Finset.mem_biUnion]
        refine ⟨i, hi, Finset.mem_image.mpr ⟨n - m * p i, ?_, ?_⟩⟩
        · have : (m + 1) * p i = m * p i + p i := by ring
          rw [Finset.mem_range]; omega
        · omega
      simp only [h_not, ↓reduceIte]
    rw [hd0, zero_mul]
  have hd_block : d (m * p k + j) = b k * ((1 / 2 : ℂ) ^ (p k)) * (Nat.choose (p k) j : ℂ) := by
    dsimp only [d]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp only [zero_add]
      have h_in : m * p k ≤ m * p k + j ∧ m * p k + j ≤ (m + 1) * p k :=
        ⟨Nat.le_add_right _ _, by nlinarith⟩
      simp only [h_in, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    · intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hlt := hm_gap_lt hik
      have h_not : ¬ (m * p i ≤ m * p k + j ∧ m * p k + j ≤ (m + 1) * p i) := by
        intro h_in; nlinarith [h_in.1, h_in.2]
      simp only [h_not, ↓reduceIte]
  have hT_bd : ∃ C : ℝ, ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w - P w‖ ≤ C * ‖w‖ ^ (N + 1) := by
    have hconv_34 : Summable (fun i : ℕ => ‖b i‖ * (3 / 4 : ℝ) ^ (p i)) := by
      have h78 : Summable (fun i : ℕ => b i * ((7 / 8 : ℝ) : ℂ) ^ (p i)) :=
        hg_conv ((7 / 8 : ℝ) : ℂ) (by
          rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
          norm_num)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp h78.tendsto_atTop_zero 1 zero_lt_one
      let M₂ : ℝ := 1 + ∑ i ∈ Finset.range N₀, ‖b i * ((7 / 8 : ℝ) : ℂ) ^ (p i)‖
      have hM₂ : ∀ i : ℕ, ‖b i‖ * (7 / 8 : ℝ) ^ (p i) ≤ M₂ := fun i => by
        have h1 : ‖b i * ((7 / 8 : ℝ) : ℂ) ^ (p i)‖ ≤ M₂ := by
          by_cases hi : i < N₀
          · have := Finset.single_le_sum (fun j' _ => norm_nonneg (b j' * ((7 / 8 : ℝ) : ℂ) ^ (p j')))
              (Finset.mem_range.mpr hi)
            linarith
          · have := (hN₀ i (Nat.le_of_not_lt hi)).le
            rw [dist_zero_right] at this
            have hs : 0 ≤ ∑ j' ∈ Finset.range N₀, ‖b j' * ((7 / 8 : ℝ) : ℂ) ^ (p j')‖ :=
              Finset.sum_nonneg fun _ _ => norm_nonneg _
            linarith
        rwa [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at h1
      have hq67 : Summable (fun i : ℕ => M₂ * (6 / 7 : ℝ) ^ i) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M₂
      refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hq67
      have hM₂_nn : 0 ≤ M₂ := (mul_nonneg (norm_nonneg (b 0)) (by positivity)).trans (hM₂ 0)
      calc ‖b i‖ * (3 / 4 : ℝ) ^ (p i)
          = (‖b i‖ * (7 / 8 : ℝ) ^ (p i)) * (6 / 7 : ℝ) ^ (p i) := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ M₂ * (6 / 7 : ℝ) ^ (p i) := by gcongr; exact hM₂ i
        _ ≤ M₂ * (6 / 7 : ℝ) ^ i := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hp_mono.id_le i)) hM₂_nn
    let C : ℝ := ∑' i : ℕ, ‖b (k + 1 + i)‖ * (3 / 4 : ℝ) ^ (p (k + 1 + i))
    refine ⟨C, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw1 : ‖w‖ ≤ 1 := by linarith
    have hφ_bd : ‖φ w‖ ≤ ‖w‖ ^ m * (3 / 4) := by
      have hfac : φ w = w ^ m * ((1 + w) / 2) := by
        simp only [φ, pow_succ]; ring
      rw [hfac, norm_mul, norm_pow, norm_div, Complex.norm_ofNat]
      have h1w : ‖1 + w‖ ≤ 3 / 2 := calc
        ‖1 + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 2 := by simp; linarith
        _ = 3 / 2 := by norm_num
      nlinarith [pow_nonneg (norm_nonneg w) m]
    have hφ_lt1 : ‖φ w‖ < 1 := by
      have hwm : ‖w‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg w) hw1
      nlinarith [pow_nonneg (norm_nonneg w) m]
    have hg_sum := hg_conv (φ w) hφ_lt1
    have hsplit : H w - P w = ∑' i : ℕ, b (k + 1 + i) * (φ w) ^ (p (k + 1 + i)) := by
      rw [hH_eq_g w hw]
      dsimp only [P, φ]
      rw [← hg_sum.sum_add_tsum_nat_add (k + 1)]
      simp_rw [add_comm _ (k + 1)]
      rw [add_sub_cancel_left]
    rw [hsplit]
    have hmaj : Summable (fun i : ℕ => ‖w‖ ^ (N + 1) * (‖b (k + 1 + i)‖ * (3 / 4 : ℝ) ^ (p (k + 1 + i)))) :=
      (((summable_nat_add_iff (k + 1)).mpr hconv_34).congr (fun i => by rw [add_comm])).mul_left _
    have hterm : ∀ i : ℕ, ‖b (k + 1 + i) * (φ w) ^ (p (k + 1 + i))‖ ≤
        ‖w‖ ^ (N + 1) * (‖b (k + 1 + i)‖ * (3 / 4 : ℝ) ^ (p (k + 1 + i))) := fun i => by
      rw [norm_mul, norm_pow]
      have hexp : N + 1 ≤ m * p (k + 1 + i) := hm_gap_lt (by omega)
      calc ‖b (k + 1 + i)‖ * ‖φ w‖ ^ (p (k + 1 + i))
          ≤ ‖b (k + 1 + i)‖ * (‖w‖ ^ m * (3 / 4)) ^ (p (k + 1 + i)) := by gcongr
        _ = ‖w‖ ^ (m * p (k + 1 + i)) * (‖b (k + 1 + i)‖ * (3 / 4 : ℝ) ^ (p (k + 1 + i))) := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ ‖w‖ ^ (N + 1) * (‖b (k + 1 + i)‖ * (3 / 4 : ℝ) ^ (p (k + 1 + i))) := by
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (norm_nonneg w) hw1 hexp)
              (mul_nonneg (norm_nonneg _) (by positivity))
    calc ‖∑' i : ℕ, b (k + 1 + i) * (φ w) ^ (p (k + 1 + i))‖
        ≤ ∑' i : ℕ, ‖b (k + 1 + i) * (φ w) ^ (p (k + 1 + i))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_norm_bounded hmaj hterm).norm
      _ ≤ ∑' i : ℕ, ‖w‖ ^ (N + 1) * (‖b (k + 1 + i)‖ * (3 / 4 : ℝ) ^ (p (k + 1 + i))) :=
          (Summable.of_norm_bounded hmaj hterm).norm.tsum_le_tsum hterm hmaj
      _ = C * ‖w‖ ^ (N + 1) := by rw [tsum_mul_left, mul_comm]
  have hcoeff_eq := coeff_eq_zero_of_bound_pow hR₁_pos (f := fun w => H w - P w)
    (c := fun n => c n - if n ≤ N then d n else 0) (fun w hw => ?_) hT_bd (m * p k + j)
    (by dsimp [N]; nlinarith)
  · have hle_N : m * p k + j ≤ N := by dsimp [N]; nlinarith
    simp only [hle_N, ↓reduceIte, sub_eq_zero] at hcoeff_eq
    exact hcoeff_eq.trans hd_block
  · have hP_sum : HasSum (fun n : ℕ => (if n ≤ N then d n else 0) * w ^ n) (P w) := by
      have hP_ite : P w = ∑ n ∈ Finset.range (N + 1), (if n ≤ N then d n else 0) * w ^ n := by
        rw [hP_eq w]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        simp only [hn_le, ↓reduceIte]
      rw [hP_ite]
      refine hasSum_sum_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn => ?_
      rw [Finset.mem_range, not_lt] at hn
      have h_not : ¬ (n ≤ N) := by omega
      simp only [h_not, ↓reduceIte, zero_mul]
    have h_sub := (hH_sum w hw).sub hP_sum
    refine h_sub.congr_fun fun n => ?_
    ring

/-- **Ostrowski-Hadamard Gap Theorem**:
If `f(z) = ∑' k : ℕ, a k * z ^ (p k)` has radius of convergence `1` (`Summable` on `‖z‖ < 1`
and `¬ Summable (fun k => ‖a k‖ * R ^ (p k))` for all `R > 1`) and satisfies Hadamard's
lacunarity condition `p (k + 1) ≥ (1 + δ) * p k` (`δ > 0`, `p 0 > 0`), then `f` cannot be
analytically continued across any point `z₀` with `‖z₀‖ = 1`. -/
public theorem ostrowski_hadamard_gap
    {a : ℕ → ℂ} {p : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ) (hp0 : 0 < p 0)
    (hgap : ∀ k : ℕ, (1 + δ) * (p k : ℝ) ≤ (p (k + 1) : ℝ))
    (hconv : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun k : ℕ => a k * z ^ (p k)))
    (hdiv : ∀ R : ℝ, 1 < R → ¬ Summable (fun k : ℕ => ‖a k‖ * R ^ (p k)))
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1)
    {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball z₀ r))
    (hF_eq : ∀ z : ℂ, ‖z‖ < 1 → z ∈ Metric.ball z₀ r →
      F z = ∑' k : ℕ, a k * z ^ (p k)) : False := by
  obtain ⟨hp_pos, hp_mono, hp_ge⟩ := hadamard_pos_strictMono hδ hp0 hgap
  -- Step 1: Rotate to `z₀ = 1`
  let b : ℕ → ℂ := fun k => a k * z₀ ^ (p k)
  let g : ℂ → ℂ := fun z => ∑' k : ℕ, b k * z ^ (p k)
  let G : ℂ → ℂ := fun z => F (z₀ * z)
  have hb_norm : ∀ k, ‖b k‖ = ‖a k‖ := fun k => by
    simp [b, norm_pow, hz₀]
  have hg_conv : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun k => b k * z ^ (p k)) := fun z hz => by
    have h1 : (fun k => b k * z ^ (p k)) = (fun k => a k * (z₀ * z) ^ (p k)) := by
      ext k; simp [b, mul_pow, mul_assoc]
    rw [h1]
    exact hconv (z₀ * z) (by simpa [norm_mul, hz₀] using hz)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 1 r) := by
    have hmap : Set.MapsTo (fun z : ℂ => z₀ * z) (Metric.ball 1 r) (Metric.ball z₀ r) := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      calc ‖z₀ * z - z₀‖ = ‖z₀ * (z - 1)‖ := by ring_nf
        _ = ‖z₀‖ * ‖z - 1‖ := norm_mul _ _
        _ < r := by simpa [hz₀] using hz
    exact hF_diff.comp ((differentiable_const z₀).mul differentiable_id).differentiableOn hmap
  have hG_eq : ∀ z : ℂ, ‖z‖ < 1 → z ∈ Metric.ball 1 r → G z = g z := by
    intro z hz1 hzr
    have hz₀z_norm : ‖z₀ * z‖ < 1 := by simpa [norm_mul, hz₀] using hz1
    have hz₀z_ball : z₀ * z ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hzr ⊢
      calc ‖z₀ * z - z₀‖ = ‖z₀‖ * ‖z - 1‖ := by rw [← mul_sub_one, norm_mul]
        _ < r := by simpa [hz₀] using hzr
    rw [show G z = F (z₀ * z) from rfl, hF_eq (z₀ * z) hz₀z_norm hz₀z_ball]
    refine tsum_congr fun k => ?_
    simp [b, mul_pow, mul_assoc]
  -- Step 2: Choose `m ≥ 1` with `1 / δ < m`, so `(m + 1) * p k < m * p (k + 1)`
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (1 / δ) 1)
  have hm_ge1 : 1 ≤ m := by
    have : (1 : ℝ) < m := (le_max_right _ _).trans_lt hm_gt
    exact_mod_cast this.le
  have hm_pos : 0 < m := hm_ge1
  have hm_gap : ∀ k : ℕ, (m + 1) * p k < m * p (k + 1) := fun k => by
    have hm_delta : 1 < (m : ℝ) * δ := by
      have : 1 / δ < m := (le_max_left _ _).trans_lt hm_gt
      exact (div_lt_iff₀ hδ).mp this
    have hk_pos : (0 : ℝ) < (p k : ℝ) := Nat.cast_pos.mpr (hp_pos k)
    have h1 : ((m + 1 : ℕ) : ℝ) * (p k : ℝ) < (m : ℝ) * ((1 + δ) * (p k : ℝ)) := by
      push_cast; nlinarith
    have h2 : ((m + 1 : ℕ) : ℝ) * (p k : ℝ) < (m : ℝ) * (p (k + 1) : ℝ) :=
      lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left (hgap k) (Nat.cast_nonneg m))
    exact_mod_cast h2
  have hm_gap_lt : ∀ {k l : ℕ}, k < l → (m + 1) * p k < m * p l := by
    intro k l hkl
    have h1 : (m + 1) * p k < m * p (k + 1) := hm_gap k
    have h2 : m * p (k + 1) ≤ m * p l := Nat.mul_le_mul_left m (hp_mono.monotone hkl)
    exact lt_of_lt_of_le h1 h2
  -- Step 3: Mordell's substitution `φ w = (w ^ m + w ^ (m + 1)) / 2`
  let φ : ℂ → ℂ := fun w => (w ^ m + w ^ (m + 1)) / 2
  have hφ_cont : Continuous φ :=
    ((continuous_pow m).add (continuous_pow (m + 1))).div_const 2
  have hφ_one : φ 1 = 1 := by simp [φ]
  have hφ_ball : ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ Metric.ball (1 : ℂ) ε, φ w ∈ Metric.ball (1 : ℂ) r := by
    obtain ⟨ε, hε, hε_map⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt r hr
    refine ⟨ε, hε, fun w hw => ?_⟩
    rw [Metric.mem_ball] at hw ⊢
    simpa [hφ_one] using hε_map hw
  obtain ⟨ε, hε_pos, hε_map⟩ := hφ_ball
  let U : Set ℂ := Metric.ball 1 ε ∪ {w : ℂ | ‖φ w‖ < 1}
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.union (isOpen_lt (continuous_norm.comp hφ_cont) continuous_const)
  have h_closed_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    by_cases hw1 : w = 1
    · left; rw [hw1]; exact Metric.mem_ball_self hε_pos
    · right
      change ‖φ w‖ < 1
      have h1w := norm_one_add_lt_two hw hw1
      have hfac : φ w = (w ^ m * (1 + w)) / 2 := by
        simp only [φ, pow_succ]; ring
      rw [hfac, norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
      have hwm : ‖w‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
      nlinarith [norm_nonneg (1 + w)]
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hU_open h_closed_sub
  let η : ℝ := min (δ₁ / 3) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have h_ball_sub : Metric.ball (0 : ℂ) (1 + 2 * η) ⊆ U := by
    intro w hw
    apply hδ₁_sub
    rw [Metric.mem_ball, dist_zero_right] at hw
    by_cases hw1 : ‖w‖ ≤ 1
    · exact Metric.self_subset_cthickening (Metric.closedBall (0 : ℂ) 1)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hw1)
    · push Not at hw1
      let u : ℂ := (‖w‖⁻¹ : ℝ) • w
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith : 0 < ‖w‖)),
          inv_mul_cancel₀ (by linarith : ‖w‖ ≠ 0)]
      have hu_mem : u ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, hu_norm]
      have hdist : dist w u ≤ δ₁ := by
        rw [dist_eq_norm]
        have hwu : w - u = ((1 - ‖w‖⁻¹ : ℝ) : ℂ) * w := by
          simp only [u, Complex.real_smul]; push_cast; ring
        rw [hwu, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hw1.le))]
        have h_eq : (1 - ‖w‖⁻¹) * ‖w‖ = ‖w‖ - 1 := by
          rw [sub_mul, one_mul, inv_mul_cancel₀ (by linarith : ‖w‖ ≠ 0)]
        rw [h_eq]
        have : 2 * η < δ₁ := by linarith [min_le_left (δ₁ / 3) (1 / 2)]
        linarith
      exact Metric.mem_cthickening_of_dist_le w u δ₁ (Metric.closedBall 0 1) hu_mem hdist
  -- Step 4: Define `H` holomorphic on `Metric.ball 0 (1 + 2 * η)`
  let H : ℂ → ℂ := fun w => if ‖φ w‖ < 1 then g (φ w) else G (φ w)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_lacunary hp_mono hg_conv
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 (1 + 2 * η)) := by
    intro w hw
    have hwU := h_ball_sub hw
    rcases hwU with hw_eps | hw_phi
    · have h_agree : ∀ y ∈ Metric.ball (1 : ℂ) ε, H y = G (φ y) := fun y hy => by
        simp only [H]
        split_ifs with hφy
        · exact (hG_eq (φ y) hφy (hε_map y hy)).symm
        · rfl
      have hGφ_diff : DifferentiableAt ℂ (fun y => G (φ y)) w := by
        have hφ_d : DifferentiableAt ℂ φ w :=
          ((differentiable_pow m).add (differentiable_pow (m + 1))).div_const 2 w
        have hG_d : DifferentiableAt ℂ G (φ w) :=
          hG_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hε_map w hw_eps))
        exact hG_d.comp w hφ_d
      have hH_at : DifferentiableAt ℂ H w :=
        hGφ_diff.congr_of_eventuallyEq
          (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hw_eps) h_agree)
      exact hH_at.differentiableWithinAt
    · have h_agree : ∀ y ∈ {y : ℂ | ‖φ y‖ < 1}, H y = g (φ y) := fun y hy => by
        simp only [H, Set.mem_ofPred_eq] at hy ⊢
        simp only [hy, ↓reduceIte]
      have hgφ_diff : DifferentiableAt ℂ (fun y => g (φ y)) w := by
        have hφ_d : DifferentiableAt ℂ φ w :=
          ((differentiable_pow m).add (differentiable_pow (m + 1))).div_const 2 w
        have hg_d : DifferentiableAt ℂ g (φ w) :=
          hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hw_phi))
        exact hg_d.comp w hφ_d
      have hopen_phi : IsOpen {y : ℂ | ‖φ y‖ < 1} :=
        isOpen_lt (continuous_norm.comp hφ_cont) continuous_const
      have hH_at : DifferentiableAt ℂ H w :=
        hgφ_diff.congr_of_eventuallyEq
          (Filter.Eventually.mono (hopen_phi.mem_nhds hw_phi) h_agree)
      exact hH_at.differentiableWithinAt
  -- Step 5: Power series of `H` at `0` converges absolutely at `1 + η`
  let R₁_val : ℝ := 1 + 3 / 2 * η
  let R₁ : NNReal := ⟨R₁_val, by positivity⟩
  have hR₁_pos : 0 < R₁ := by
    change 0 < R₁_val
    dsimp [R₁_val]; linarith
  have hR₁_lt : (R₁ : ℝ) < 1 + 2 * η := by
    change R₁_val < 1 + 2 * η
    dsimp [R₁_val]; linarith
  have hH_cl : DifferentiableOn ℂ H (Metric.closedBall 0 (R₁ : ℝ)) :=
    hH_diff.mono (Metric.closedBall_subset_ball hR₁_lt)
  have hp_H : HasFPowerSeriesOnBall H (cauchyPowerSeries H 0 R₁) 0 R₁ :=
    hH_cl.hasFPowerSeriesOnBall hR₁_pos
  let c : ℕ → ℂ := fun n => (cauchyPowerSeries H 0 R₁).coeff n
  have hH_sum : ∀ w ∈ Metric.ball (0 : ℂ) (R₁ : ℝ), HasSum (fun n => c n * w ^ n) (H w) := by
    intro w hw
    have hw_em : w ∈ Metric.eball (0 : ℂ) R₁ := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hR₁_pos)).mpr hw
    have hs := hp_H.hasSum hw_em
    simp only [zero_add] at hs
    refine hs.congr_fun fun n => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  have hc_summable : Summable (fun n : ℕ => ‖c n‖ * (1 + η) ^ n) := by
    let R₂ : ℝ := 1 + 5 / 4 * η
    have hR₂_pos : 0 < R₂ := by dsimp only [R₂]; linarith
    have hR₂_lt : R₂ < (R₁ : ℝ) := by
      dsimp only [R₂]
      change 1 + 5 / 4 * η < 1 + 3 / 2 * η
      linarith
    have hsum_R₂ : Summable (fun n : ℕ => c n * (R₂ : ℂ) ^ n) :=
      (hH_sum (R₂ : ℂ) (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR₂_pos.le]
        exact hR₂_lt)).summable
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsum_R₂.tendsto_atTop_zero 1 zero_lt_one
    let M₁ : ℝ := 1 + ∑ n ∈ Finset.range N₀, ‖c n * (R₂ : ℂ) ^ n‖
    have hM₁_bd : ∀ n : ℕ, ‖c n‖ * R₂ ^ n ≤ M₁ := fun n => by
      have h1 : ‖c n * (R₂ : ℂ) ^ n‖ ≤ M₁ := by
        by_cases hn : n < N₀
        · have := Finset.single_le_sum (fun i _ => norm_nonneg (c i * (R₂ : ℂ) ^ i))
            (Finset.mem_range.mpr hn)
          linarith
        · have := (hN₀ n (Nat.le_of_not_lt hn)).le
          rw [dist_zero_right] at this
          have hs : 0 ≤ ∑ i ∈ Finset.range N₀, ‖c i * (R₂ : ℂ) ^ i‖ :=
            Finset.sum_nonneg fun _ _ => norm_nonneg _
          linarith
      rwa [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hR₂_pos.le] at h1
    have hq_nn : 0 ≤ (1 + η) / R₂ := div_nonneg (by linarith) hR₂_pos.le
    have hq_lt1 : (1 + η) / R₂ < 1 := (div_lt_one hR₂_pos).mpr (by change 1 + η < 1 + 5 / 4 * η; linarith)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left M₁)
    calc ‖c n‖ * (1 + η) ^ n = (‖c n‖ * R₂ ^ n) * ((1 + η) / R₂) ^ n := by
          rw [div_pow, mul_assoc]; congr 1; field_simp [(pow_pos hR₂_pos n).ne']
      _ ≤ M₁ * ((1 + η) / R₂) ^ n := by gcongr; exact hM₁_bd n
  -- Step 6: Identify `c n` on each block `[m * p k, (m + 1) * p k]`
  have hc_block : ∀ k : ℕ, ∀ j ∈ Finset.range (p k + 1),
      c (m * p k + j) = b k * ((1 / 2 : ℂ) ^ (p k)) * (Nat.choose (p k) j : ℂ) := by
    refine fun k j hj => mordell_block_coeff hp_mono hm_gap_lt hg_conv (NNReal.coe_pos.mpr hR₁_pos)
      hH_sum (fun w hw => ?_) k j hj
    have hφ_lt1 : ‖φ w‖ < 1 := by
      have h1w : ‖1 + w‖ ≤ 3 / 2 := calc
        ‖1 + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 2 := by simp; linarith
        _ = 3 / 2 := by norm_num
      have hfac : φ w = w ^ m * ((1 + w) / 2) := by
        simp only [φ, pow_succ]; ring
      rw [hfac, norm_mul, norm_pow, norm_div, Complex.norm_ofNat]
      have hwm : ‖w‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg w) (by linarith)
      nlinarith [pow_nonneg (norm_nonneg w) m]
    simp only [H, g, φ, hφ_lt1, ↓reduceIte]

  -- Step 7: Sum over blocks `k ∈ Finset.range K` to contradict `hdiv`
  let R_eff : ℝ := (1 + η) ^ m * (1 + η / 2)
  have hR_eff_gt : 1 < R_eff := by
    have h1 : 1 < (1 + η) ^ m := one_lt_pow₀ (by linarith) hm_pos.ne'
    have h2 : 1 < 1 + η / 2 := by linarith
    dsimp only [R_eff]; nlinarith
  apply hdiv R_eff hR_eff_gt
  have h_partial : ∀ K : ℕ, ∑ k ∈ Finset.range K, ‖a k‖ * R_eff ^ (p k) ≤
      ∑' n : ℕ, ‖c n‖ * (1 + η) ^ n := by
    intro K
    have hblock_val : ∀ k : ℕ, ‖a k‖ * R_eff ^ (p k) =
        ∑ j ∈ Finset.range (p k + 1), ‖c (m * p k + j)‖ * (1 + η) ^ (m * p k + j) := fun k => by
      have h_sum : ∑ j ∈ Finset.range (p k + 1), ‖c (m * p k + j)‖ * (1 + η) ^ (m * p k + j) =
          ‖b k‖ * (1 / 2 : ℝ) ^ (p k) * (1 + η) ^ (m * p k) *
            ∑ j ∈ Finset.range (p k + 1), (Nat.choose (p k) j : ℝ) * (1 + η) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hc_block k j hj, norm_mul, norm_mul, norm_pow, Complex.norm_div,
          norm_one, Complex.norm_ofNat, Complex.norm_natCast, pow_add]
        ring
      rw [h_sum, hb_norm k]
      have hbin : ∑ j ∈ Finset.range (p k + 1), (Nat.choose (p k) j : ℝ) * (1 + η) ^ j =
          (2 + η) ^ (p k) := by
        have h1 := add_pow (1 + η) (1 : ℝ) (p k)
        simp only [one_pow, mul_one] at h1
        simp_rw [mul_comm ((1 + η) ^ _)] at h1
        rw [← h1]
        ring_nf
      rw [hbin]
      calc ‖a k‖ * R_eff ^ (p k)
          = ‖a k‖ * ((1 + η) ^ (m * p k) * (1 + η / 2) ^ (p k)) := by
            simp only [R_eff, mul_pow, ← pow_mul]
        _ = ‖a k‖ * ((1 + η) ^ (m * p k) * ((1 / 2 : ℝ) * (2 + η)) ^ (p k)) := by
            congr 3; ring
        _ = ‖a k‖ * (1 / 2 : ℝ) ^ (p k) * (1 + η) ^ (m * p k) * (2 + η) ^ (p k) := by
            rw [mul_pow]; ring
    rw [Finset.sum_congr rfl fun k _ => hblock_val k]
    let S_K : Finset ℕ := (Finset.range K).biUnion (fun k =>
      (Finset.range (p k + 1)).image (fun j => m * p k + j))
    have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint
        (fun k => (Finset.range (p k + 1)).image (fun j => m * p k + j)) := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro n hn₁ hn₂
      rw [Finset.mem_image] at hn₁ hn₂
      obtain ⟨j₁, hj₁, rfl⟩ := hn₁
      obtain ⟨j₂, hj₂, heq⟩ := hn₂
      have hj₁_le : j₁ ≤ p k₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
      have hj₂_le : j₂ ≤ p k₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hm_gap_lt hlt; nlinarith
      · have := hm_gap_lt hgt; nlinarith
    have hinj : ∀ k ∈ Finset.range K, Set.InjOn (fun j => m * p k + j) (Finset.range (p k + 1)) :=
      fun _ _ _ _ _ _ h => Nat.add_left_cancel h
    have hbi_eq : ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range (p k + 1),
          ‖c (m * p k + j)‖ * (1 + η) ^ (m * p k + j) =
        ∑ n ∈ S_K, ‖c n‖ * (1 + η) ^ n := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k hk => ?_
      exact (Finset.sum_image (f := fun i => ‖c i‖ * (1 + η) ^ i) (hinj k hk)).symm
    rw [hbi_eq]
    exact hc_summable.sum_le_tsum S_K (fun n _ => by positivity)
  exact summable_of_sum_range_le (fun k => by positivity) h_partial

end

end OstrowskiHadamardGap
