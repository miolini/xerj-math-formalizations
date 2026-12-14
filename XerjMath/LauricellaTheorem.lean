module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# Lauricella's Theorem (Euler Integral Representation for `F_D^{(n)}`)

This file formalizes **Lauricella's theorem** for the fourth Lauricella multivariable
hypergeometric function `F_D^{(n)}`:
1. **Pochhammer symbol** (`pochhammer`): `(z)_k = ∏ j ∈ range k, (z + j)`, together with its
   recurrence and Gamma-ratio identity `(z)_k = Γ(z + k) / Γ(z)` for `0 < Re z`.
2. **Lauricella `F_D^{(n)}` series** (`lauricellaFD`):
   `F_D^{(n)}(a; b; c; x) = ∑' m : Fin n → ℕ, ((a)_{|m|} ∏ (b_i)_{m_i} / ((c)_{|m|} ∏ m_i!)) ∏ x_i^{m_i}`,
   proved to be absolutely summable whenever `‖x_i‖ < 1` for all `i` and `c + k ≠ 0` for all `k : ℕ`.
3. **Negative binomial series** (`hasSum_one_sub_cpow_neg`):
   `(1 - z)^{-b} = ∑' k : ℕ, ((b)_k / k!) z^k` for `‖z‖ < 1`.
4. **Lauricella's Euler integral representation** (`lauricellaFD_euler_integral` and
   `lauricellaFD_euler_integral_real`):
   For `0 < Re a < Re c` and `‖x_i‖ < 1`,
   `F_D^{(n)}(a; b; c; x) = (Γ(c) / (Γ(a) Γ(c - a))) ∫_0^1 u^{a - 1} (1 - u)^{c - a - 1} ∏_i (1 - u x_i)^{-b_i} du`,
   proved via term-by-term product binomial expansion, `integral_tsum_of_summable_integral_norm`,
   and the Beta-Gamma identity (`Complex.Gamma_mul_Gamma_eq_betaIntegral`).
-/

public section

open scoped BigOperators ENNReal Topology
open Complex MeasureTheory Set

namespace LauricellaTheorem

/-! ## Section 1: Pochhammer Symbol and Gamma Ratio -/

/-- The rising Pochhammer symbol `(z)_k = z (z + 1) ⋯ (z + k - 1)`. -/
noncomputable def pochhammer (z : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, (z + j)

@[simp]
lemma pochhammer_zero (z : ℂ) : pochhammer z 0 = 1 := by
  simp [pochhammer]

lemma pochhammer_succ_right (z : ℂ) (k : ℕ) :
    pochhammer z (k + 1) = pochhammer z k * (z + k) := by
  simp [pochhammer, Finset.prod_range_succ]

lemma pochhammer_one (k : ℕ) : pochhammer 1 k = (k.factorial : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pochhammer_succ_right, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]
    congr 1
    push_cast
    ring

lemma pochhammer_ne_zero {z : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) (k : ℕ) :
    pochhammer z k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pochhammer_succ_right]
    exact mul_ne_zero ih (hz k)

lemma pochhammer_eq_Gamma_div {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    pochhammer z k = Complex.Gamma (z + k) / Complex.Gamma z := by
  have hGz : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz
  induction k with
  | zero => simp [hGz]
  | succ k ih =>
    have hzk_pos : 0 < (z + k).re := by simp; linarith
    have hzk_ne : z + k ≠ 0 := fun h => by
      have : (z + k).re = 0 := by rw [h]; simp
      linarith
    rw [pochhammer_succ_right, ih, Nat.cast_succ, ← add_assoc,
      Complex.Gamma_add_one (z + k) hzk_ne, div_mul_eq_mul_div, mul_comm (z + k)]

/-- Polynomial-growth ratio bound for `‖pochhammer z k / pochhammer w k‖`:
for any `η > 1`, there exists `C ≥ 0` such that `‖pochhammer z k / pochhammer w k‖ ≤ C * η ^ k`
for all `k : ℕ`. -/
lemma norm_pochhammer_div_le (z w : ℂ) (_hw : ∀ k : ℕ, w + k ≠ 0) {η : ℝ} (hη : 1 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖pochhammer z k / pochhammer w k‖ ≤ C * η ^ k := by
  have h_tend : Filter.Tendsto (fun k : ℕ => ‖z + k‖ / ‖w + k‖) Filter.atTop (𝓝 1) := by
    have h_eq : ∀ᶠ k : ℕ in Filter.atTop,
        ‖z + k‖ / ‖w + k‖ = ‖z / k + 1‖ / ‖w / k + 1‖ := by
      filter_upwards [Filter.eventually_gt_atTop 0] with k hk
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have h1 : ‖z + k‖ = ‖(k : ℂ)‖ * ‖z / k + 1‖ := by
        rw [← norm_mul]; congr 1; field_simp [hk_ne]
      have h2 : ‖w + k‖ = ‖(k : ℂ)‖ * ‖w / k + 1‖ := by
        rw [← norm_mul]; congr 1; field_simp [hk_ne]
      rw [h1, h2, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hk_ne)]
    refine Filter.Tendsto.congr' (by filter_upwards [h_eq] with k hk; exact hk.symm) ?_
    have h_div_zero : ∀ w₀ : ℂ, Filter.Tendsto (fun k : ℕ => w₀ / k) Filter.atTop (𝓝 0) := by
      intro w₀
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h_norm_div : (fun k : ℕ => ‖w₀ / k‖) = fun k : ℕ => ‖w₀‖ / k := by
        ext k; simp
      rw [h_norm_div]
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hz0 : Filter.Tendsto (fun k : ℕ => z / k + 1) Filter.atTop (𝓝 (0 + 1)) :=
      (h_div_zero z).add tendsto_const_nhds
    have hw0 : Filter.Tendsto (fun k : ℕ => w / k + 1) Filter.atTop (𝓝 (0 + 1)) :=
      (h_div_zero w).add tendsto_const_nhds
    simpa [Pi.div_def] using (hz0.norm.div hw0.norm (by simp))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (h_tend.eventually (gt_mem_nhds hη))
  let C : ℝ := ((Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
    (fun k => ‖pochhammer z k / pochhammer w k‖ / η ^ k))
  have hC0 : 0 ≤ C := le_trans (by positivity) (Finset.le_sup'
    (fun k => ‖pochhammer z k / pochhammer w k‖ / η ^ k) (Finset.mem_range.mpr (Nat.zero_lt_succ K)))
  refine ⟨C, hC0, fun k => ?_⟩
  have hη_pos : 0 < η := by linarith
  suffices h_div : ‖pochhammer z k / pochhammer w k‖ / η ^ k ≤ C by
    exact (div_le_iff₀ (pow_pos hη_pos k)).mp h_div
  induction k with
  | zero =>
    exact Finset.le_sup' (fun j => ‖pochhammer z j / pochhammer w j‖ / η ^ j)
      (Finset.mem_range.mpr (Nat.zero_lt_succ K))
  | succ k ih =>
    by_cases hkK : k < K
    · exact Finset.le_sup' (fun j => ‖pochhammer z j / pochhammer w j‖ / η ^ j)
        (Finset.mem_range.mpr (by omega))
    · push Not at hkK
      have h_step : ‖pochhammer z (k + 1) / pochhammer w (k + 1)‖ / η ^ (k + 1) =
          (‖pochhammer z k / pochhammer w k‖ / η ^ k) * (‖z + k‖ / ‖w + k‖ / η) := by
        simp only [pochhammer_succ_right, mul_div_mul_comm, norm_mul, norm_div, pow_succ]
      rw [h_step]
      have h_le1 : ‖z + k‖ / ‖w + k‖ / η ≤ 1 :=
        (div_le_one hη_pos).mpr (hK k hkK).le
      calc (‖pochhammer z k / pochhammer w k‖ / η ^ k) * (‖z + k‖ / ‖w + k‖ / η)
          ≤ (‖pochhammer z k / pochhammer w k‖ / η ^ k) * 1 :=
            mul_le_mul_of_nonneg_left h_le1 (div_nonneg (norm_nonneg _) (pow_nonneg hη_pos.le _))
        _ ≤ C := by simpa using ih

/-! ## Section 2: Lauricella `F_D^{(n)}` Series and Summability -/

/-- A single term of the Lauricella `F_D^{(n)}` multivariable hypergeometric series. -/
noncomputable def lauricellaTerm {n : ℕ} (a : ℂ) (b : Fin n → ℂ) (c : ℂ) (x : Fin n → ℂ)
    (m : Fin n → ℕ) : ℂ :=
  (pochhammer a (∑ i, m i) * ∏ i, pochhammer (b i) (m i)) /
    (pochhammer c (∑ i, m i) * ∏ i, ((m i).factorial : ℂ)) * ∏ i, x i ^ (m i)

/-- The fourth Lauricella hypergeometric function `F_D^{(n)}(a; b; c; x)`. -/
noncomputable def lauricellaFD {n : ℕ} (a : ℂ) (b : Fin n → ℂ) (c : ℂ) (x : Fin n → ℂ) : ℂ :=
  ∑' m : Fin n → ℕ, lauricellaTerm a b c x m

private def finConsEquiv (n : ℕ) : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by ext <;> simp
  right_inv f := by ext i; refine Fin.cases (by simp) (fun j => rfl) i

/-- Helper: finite-product geometric series `m ↦ ∏ i, θ ^ (m i)` is summable for `0 ≤ θ < 1`. -/
lemma summable_pi_geom {n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Summable (fun m : Fin n → ℕ => ∏ i : Fin n, θ ^ (m i)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    rw [← (finConsEquiv n).summable_iff]
    have h_eq : (fun p : ℕ × (Fin n → ℕ) => ∏ i : Fin (n + 1), θ ^ (finConsEquiv n p i)) =
        fun p : ℕ × (Fin n → ℕ) => θ ^ p.1 * ∏ j : Fin n, θ ^ (p.2 j) := by
      ext ⟨k, m⟩
      rw [Fin.prod_univ_succ]
      simp [finConsEquiv]
    change Summable (fun p : ℕ × (Fin n → ℕ) => ∏ i : Fin (n + 1), θ ^ (finConsEquiv n p i))
    rw [h_eq]
    exact (summable_geometric_of_lt_one hθ0 hθ1).mul_of_nonneg ih
      (fun _ => pow_nonneg hθ0 _) (fun _ => Finset.prod_nonneg fun _ _ => pow_nonneg hθ0 _)

/-- Norm-summability of `lauricellaTerm a b c x` whenever `‖x i‖ < 1` for all `i` and `c ∉ ℤ_{≤ 0}`. -/
theorem summable_norm_lauricellaTerm {n : ℕ} (a : ℂ) (b : Fin n → ℂ) (c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ < 1) :
    Summable (fun m => ‖lauricellaTerm a b c x m‖) := by
  by_cases hn : n = 0
  · subst hn; exact (hasSum_fintype _).summable
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let ρ : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun i => ‖x i‖)
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) (Finset.le_sup' (fun i => ‖x i‖) (Finset.mem_univ i₀))
  have hρ1 : ρ < 1 := (Finset.sup'_lt_iff (H := ⟨i₀, Finset.mem_univ i₀⟩)).mpr fun i _ => hx i
  have hx_le : ∀ i, ‖x i‖ ≤ ρ := fun i => Finset.le_sup' (fun j => ‖x j‖) (Finset.mem_univ i)
  let ρ' : ℝ := max ρ (1 / 2)
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ'_lt : ρ' < 1 := max_lt hρ1 (by norm_num)
  let θ' : ℝ := (1 + ρ') / 2
  have hθ'_lt : θ' < 1 := by dsimp only [θ']; linarith
  let η : ℝ := (θ' / ρ') ^ (1 / 2 : ℝ)
  have h_ratio : 1 < θ' / ρ' := (one_lt_div hρ'_pos).mpr (by dsimp only [θ']; linarith)
  have hη : 1 < η := Real.one_lt_rpow h_ratio (by norm_num)
  have hη_sq : η * η * ρ' = θ' := by
    dsimp only [η]
    rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, Real.rpow_one]
    field_simp [hρ'_pos.ne']
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_pochhammer_div_le a c hc hη
  have h_one_ne : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 :=
    fun k h => by have := congr_arg Complex.re h; simp at this; linarith
  have h_each : ∀ i : Fin n, ∃ Cᵢ : ℝ, 0 ≤ Cᵢ ∧
      ∀ k : ℕ, ‖pochhammer (b i) k / (k.factorial : ℂ)‖ ≤ Cᵢ * η ^ k := by
    intro i
    obtain ⟨Cᵢ, hCᵢ0, hCᵢ⟩ := norm_pochhammer_div_le (b i) 1 h_one_ne hη
    refine ⟨Cᵢ, hCᵢ0, fun k => ?_⟩
    simpa [pochhammer_one] using hCᵢ k
  choose C_fn hC_pos hC_bd using h_each
  let C : ℝ := C₀ * ∏ i : Fin n, C_fn i
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((summable_pi_geom (by positivity : 0 ≤ θ') hθ'_lt).mul_left C)
  have h_norm : ‖lauricellaTerm a b c x m‖ =
      ‖pochhammer a (∑ i, m i) / pochhammer c (∑ i, m i)‖ *
        ∏ i : Fin n, (‖pochhammer (b i) (m i) / ((m i).factorial : ℂ)‖ * ‖x i‖ ^ (m i)) := by
    dsimp only [lauricellaTerm]
    rw [show (pochhammer a (∑ i, m i) * ∏ i, pochhammer (b i) (m i)) /
          (pochhammer c (∑ i, m i) * ∏ i, ((m i).factorial : ℂ)) * ∏ i, x i ^ (m i) =
        (pochhammer a (∑ i, m i) / pochhammer c (∑ i, m i)) *
          ∏ i : Fin n, ((pochhammer (b i) (m i) / ((m i).factorial : ℂ)) * x i ^ (m i)) by
      rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]; ring]
    simp [norm_prod, norm_pow]
  rw [h_norm]
  have h_prod_bd : (∏ i : Fin n, (‖pochhammer (b i) (m i) / ((m i).factorial : ℂ)‖ * ‖x i‖ ^ (m i))) ≤
      (∏ i : Fin n, C_fn i) * ∏ i : Fin n, (η * ρ') ^ (m i) := by
    rw [← Finset.prod_mul_distrib]
    have h_term : ∀ i : Fin n,
        ‖pochhammer (b i) (m i) / ((m i).factorial : ℂ)‖ * ‖x i‖ ^ (m i) ≤
          C_fn i * (η * ρ') ^ (m i) := by
      intro i
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul (hC_bd i (m i))
        (pow_le_pow_left₀ (norm_nonneg _) ((hx_le i).trans (le_max_left _ _)) _)
        (pow_nonneg (norm_nonneg _) _) (mul_nonneg (hC_pos i) (pow_nonneg (by positivity) _))
    have h_prod_s : ∀ s : Finset (Fin n),
        ∏ i ∈ s, (‖pochhammer (b i) (m i) / ((m i).factorial : ℂ)‖ * ‖x i‖ ^ (m i)) ≤
          ∏ i ∈ s, (C_fn i * (η * ρ') ^ (m i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s his ih =>
        rw [Finset.prod_insert his, Finset.prod_insert his]
        exact mul_le_mul (h_term i) ih (Finset.prod_nonneg fun _ _ => by positivity)
          (mul_nonneg (hC_pos i) (pow_nonneg (by positivity) _))
    exact h_prod_s Finset.univ
  calc ‖pochhammer a (∑ i, m i) / pochhammer c (∑ i, m i)‖ *
        ∏ i : Fin n, (‖pochhammer (b i) (m i) / ((m i).factorial : ℂ)‖ * ‖x i‖ ^ (m i))
      ≤ (C₀ * η ^ (∑ i, m i)) * ((∏ i : Fin n, C_fn i) * ∏ i : Fin n, (η * ρ') ^ (m i)) := by
        refine mul_le_mul (hC₀ _) h_prod_bd (Finset.prod_nonneg fun _ _ => by positivity)
          (mul_nonneg hC₀_pos (pow_nonneg (by positivity) _))
    _ = C * ((∏ i : Fin n, η ^ (m i)) * ∏ i : Fin n, (η * ρ') ^ (m i)) := by
        dsimp only [C]
        simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        ring
    _ = C * ∏ i : Fin n, θ' ^ (m i) := by
        rw [← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← mul_pow, ← mul_assoc, hη_sq]

/-- Summability of `lauricellaTerm a b c x` whenever `‖x i‖ < 1` for all `i` and `c ∉ ℤ_{≤ 0}`. -/
theorem summable_lauricellaTerm {n : ℕ} (a : ℂ) (b : Fin n → ℂ) (c : ℂ)
    (hc : ∀ k : ℕ, c + k ≠ 0) (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ < 1) :
    Summable (lauricellaTerm a b c x) :=
  (summable_norm_lauricellaTerm a b c hc x hx).of_norm

/-! ## Section 3: Negative Binomial Series and Product Expansion -/

lemma choose_neg_mul_neg_one_pow (b : ℂ) (k : ℕ) :
    Ring.choose (-b) k * (-1 : ℂ) ^ k = pochhammer b k / (k.factorial : ℂ) := by
  have h_lhs : (descPochhammer ℤ k).smeval (-b) = (-1 : ℂ) ^ k * pochhammer b k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, pochhammer_succ_right, pow_succ]
      simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
      ring
  have h_desc : (descPochhammer ℤ k).smeval (-b) = (k.factorial : ℂ) * Ring.choose (-b) k := by
    rw [Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h_eq : (k.factorial : ℂ) * (Ring.choose (-b) k * (-1 : ℂ) ^ k) =
      ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * pochhammer b k := by
    calc (k.factorial : ℂ) * (Ring.choose (-b) k * (-1 : ℂ) ^ k)
        = ((k.factorial : ℂ) * Ring.choose (-b) k) * (-1 : ℂ) ^ k := by ring
      _ = (descPochhammer ℤ k).smeval (-b) * (-1 : ℂ) ^ k := by rw [h_desc]
      _ = ((-1 : ℂ) ^ k * pochhammer b k) * (-1 : ℂ) ^ k := by rw [h_lhs]
      _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * pochhammer b k := by ring
  have h_neg1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  rw [h_neg1, one_mul] at h_eq
  exact eq_div_of_mul_eq hk_ne (by rw [mul_comm]; exact h_eq)

/-- Negative binomial series: for `‖z‖ < 1`, `(1 - z)^{-b} = ∑' k, (b)_k / k! * z^k`. -/
theorem hasSum_one_sub_cpow_neg (b z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => pochhammer b k / (k.factorial : ℂ) * z ^ k) ((1 - z) ^ (-b)) := by
  have h_pow := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -b)
  have h_mem : (-z) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_neg]
    exact ENNReal.coe_lt_one_iff.mpr (show ‖z‖₊ < 1 from hz)
  have h_has := h_pow.hasSum h_mem
  simp only [zero_add, sub_eq_add_neg] at h_has ⊢
  refine h_has.congr_fun fun k => ?_
  rw [binomialSeries_apply, smul_eq_mul]
  have h_prod : (List.ofFn (fun _ : Fin k => -z)).prod = (-z) ^ k := by
    simp
  rw [h_prod, show (-z : ℂ) = (-1 : ℂ) * z by ring, mul_pow, ← mul_assoc,
    choose_neg_mul_neg_one_pow]

private lemma summable_pi_norm_prod {n : ℕ} (h : Fin n → ℕ → ℝ)
    (hh_nn : ∀ i k, 0 ≤ h i k) (hh : ∀ i, Summable (h i)) :
    Summable (fun m : Fin n → ℕ => ∏ i : Fin n, h i (m i)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    rw [← (finConsEquiv n).summable_iff]
    have h_eq : (fun p : ℕ × (Fin n → ℕ) => ∏ i : Fin (n + 1), h i (finConsEquiv n p i)) =
        fun p : ℕ × (Fin n → ℕ) => h 0 p.1 * ∏ j : Fin n, h j.succ (p.2 j) := by
      ext ⟨k, m⟩; rw [Fin.prod_univ_succ]; simp [finConsEquiv]
    change Summable (fun p : ℕ × (Fin n → ℕ) => ∏ i : Fin (n + 1), h i (finConsEquiv n p i))
    rw [h_eq]
    exact (hh 0).mul_of_nonneg (ih (fun j => h j.succ) (fun j => hh_nn j.succ) (fun j => hh j.succ))
      (hh_nn 0) (fun _ => Finset.prod_nonneg fun j _ => hh_nn j.succ _)

/-- Finite product of absolutely summable `ℕ`-indexed series equals the multi-index sum. -/
lemma prod_tsum_eq_tsum_prod {n : ℕ} (g : Fin n → ℕ → ℂ)
    (hg : ∀ i, Summable (fun k => ‖g i k‖)) :
    (∏ i : Fin n, ∑' k : ℕ, g i k) = ∑' m : Fin n → ℕ, ∏ i : Fin n, g i (m i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun j => g j.succ) (fun j => hg j.succ)]
    have h_summ0 : Summable (g 0) := (hg 0).of_norm
    have h_norm_tail : Summable (fun m : Fin n → ℕ => ‖∏ j : Fin n, g j.succ (m j)‖) := by
      simp_rw [norm_prod]
      exact summable_pi_norm_prod (fun j k => ‖g j.succ k‖) (fun _ _ => norm_nonneg _)
        (fun j => hg j.succ)
    have h_summ_tail : Summable (fun m : Fin n → ℕ => ∏ j : Fin n, g j.succ (m j)) :=
      h_norm_tail.of_norm
    have h_summ_prod : Summable (fun p : ℕ × (Fin n → ℕ) => g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j)) := by
      refine Summable.of_norm_bounded ((hg 0).mul_of_nonneg h_norm_tail
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) fun ⟨k, m⟩ => ?_
      rw [norm_mul]
    rw [Summable.tsum_mul_tsum h_summ0 h_summ_tail h_summ_prod, ← (finConsEquiv n).tsum_eq]
    refine tsum_congr fun ⟨k, m⟩ => ?_
    rw [Fin.prod_univ_succ]
    simp [finConsEquiv]

/-! ## Section 4: Lauricella's Euler Integral Representation -/

/-- **Lauricella's Theorem (Euler Integral Representation for `F_D^{(n)}`)**:
For `0 < Re a < Re c` and `‖x_i‖ < 1` for all `i : Fin n`,
`F_D^{(n)}(a; b; c; x) = (Γ(c) / (Γ(a) Γ(c - a))) ∫_0^1 u^{a - 1} (1 - u)^{c - a - 1} ∏_i (1 - u x_i)^{-b_i} du`. -/
theorem lauricellaFD_euler_integral {n : ℕ} {a c : ℂ} (ha : 0 < a.re) (hc : a.re < c.re)
    (b x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ < 1) :
    lauricellaFD a b c x =
      (Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a))) *
        ∫ u in (0 : ℝ)..1,
          (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1) *
            ∏ i : Fin n, (1 - (u : ℂ) * x i) ^ (-b i) := by
  have hc_pos : 0 < c.re := lt_trans ha hc
  have hca_pos : 0 < (c - a).re := by simp; linarith
  have hGa : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha
  have hGca : Complex.Gamma (c - a) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hca_pos
  have hGc : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hc_pos
  let coeff : (Fin n → ℕ) → ℂ := fun m =>
    (∏ i : Fin n, pochhammer (b i) (m i) / ((m i).factorial : ℂ)) * ∏ i : Fin n, x i ^ (m i)
  let termFn : (Fin n → ℕ) → ℝ → ℂ := fun m u =>
    coeff m * ((u : ℂ) ^ (a + (∑ i, m i : ℕ) - 1) * (1 - (u : ℂ)) ^ (c - a - 1))
  -- Step 1: Pointwise expansion on `u ∈ (0, 1)`.
  have h_ptwise : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1) *
          ∏ i : Fin n, (1 - (u : ℂ) * x i) ^ (-b i) =
        ∑' m : Fin n → ℕ, termFn m u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have h_ux_lt : ∀ i : Fin n, ‖(u : ℂ) * x i‖ < 1 := fun i => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le]
      calc u * ‖x i‖ ≤ 1 * ‖x i‖ := mul_le_mul_of_nonneg_right hu1.le (norm_nonneg _)
        _ = ‖x i‖ := one_mul _
        _ < 1 := hx i
    have h_prod_sum : (∏ i : Fin n, (1 - (u : ℂ) * x i) ^ (-b i)) =
        ∑' m : Fin n → ℕ, coeff m * (u : ℂ) ^ (∑ i, m i) := by
      have h_each : ∀ i : Fin n,
          (1 - (u : ℂ) * x i) ^ (-b i) =
            ∑' k : ℕ, pochhammer (b i) k / (k.factorial : ℂ) * ((u : ℂ) * x i) ^ k :=
        fun i => (hasSum_one_sub_cpow_neg (b i) ((u : ℂ) * x i) (h_ux_lt i)).tsum_eq.symm
      simp_rw [h_each]
      have h_summ_each : ∀ i : Fin n,
          Summable (fun k : ℕ => ‖pochhammer (b i) k / (k.factorial : ℂ) * ((u : ℂ) * x i) ^ k‖) := by
        intro i
        have h_one_ne : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 :=
          fun k h => by have := congr_arg Complex.re h; simp at this; linarith
        let r := ‖(u : ℂ) * x i‖
        have hr1 : r < 1 := h_ux_lt i
        let η : ℝ := (1 + r) / (2 * max r (1 / 2))
        -- Simpler: use `η = (1 + ‖x i‖) / (2 * max ‖x i‖ (1 / 2))` or `(1 / ((1 + r) / 2))`?
        -- Even simpler: `let r₀ := max r (1 / 2); let η := (1 + r₀) / (2 * r₀)`!
        let r₀ : ℝ := max r (1 / 2)
        have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
        have hr₀_lt : r₀ < 1 := max_lt hr1 (by norm_num)
        let η : ℝ := (1 + r₀) / (2 * r₀)
        have hη : 1 < η := (one_lt_div (by positivity)).mpr (by linarith)
        obtain ⟨C, hC0, hC⟩ := norm_pochhammer_div_le (b i) 1 h_one_ne hη
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
          ((summable_geometric_of_lt_one (by positivity : 0 ≤ (1 + r₀) / 2) (by linarith)).mul_left C)
        calc ‖pochhammer (b i) k / (k.factorial : ℂ) * ((u : ℂ) * x i) ^ k‖
            = ‖pochhammer (b i) k / pochhammer 1 k‖ * r ^ k := by
              rw [norm_mul, norm_pow, pochhammer_one]
          _ ≤ (C * η ^ k) * r₀ ^ k :=
              mul_le_mul (hC k) (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) k)
                (pow_nonneg (norm_nonneg _) _) (mul_nonneg hC0 (pow_nonneg (by positivity) _))
          _ = C * ((1 + r₀) / 2) ^ k := by
              rw [mul_assoc, ← mul_pow]
              congr 2; dsimp only [η]; field_simp [hr₀_pos.ne']
      rw [prod_tsum_eq_tsum_prod _ h_summ_each]
      refine tsum_congr fun m => ?_
      dsimp only [coeff]
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    rw [h_prod_sum, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    dsimp only [termFn]
    have h_u_pow : (u : ℂ) ^ (a - 1) * (u : ℂ) ^ (∑ i, m i) =
        (u : ℂ) ^ (a + (∑ i, m i : ℕ) - 1) := by
      rw [← Complex.cpow_natCast (u : ℂ) (∑ i, m i),
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu0.ne')]
      congr 1; ring
    calc (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1) * (coeff m * (u : ℂ) ^ (∑ i, m i))
        = coeff m * (((u : ℂ) ^ (a - 1) * (u : ℂ) ^ (∑ i, m i)) * (1 - (u : ℂ)) ^ (c - a - 1)) := by ring
      _ = coeff m * ((u : ℂ) ^ (a + (∑ i, m i : ℕ) - 1) * (1 - (u : ℂ)) ^ (c - a - 1)) := by
          rw [h_u_pow]
  -- Step 2: Integrability and summability of `∫ ‖termFn m u‖` on `Ioc 0 1`.
  have h_base_int : IntervalIntegrable
      (fun u : ℝ => (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent ha hca_pos
  have h_term_int : ∀ m : Fin n → ℕ,
      Integrable (termFn m) (volume.restrict (Set.Ioc 0 1)) := by
    intro m
    have hm_pos : 0 < (a + (∑ i, m i : ℕ)).re := by
      simp; linarith [show (0 : ℝ) ≤ ∑ i, (m i : ℝ) from Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _]
    have hm_int : IntervalIntegrable
        (fun u : ℝ => (u : ℂ) ^ (a + (∑ i, m i : ℕ) - 1) * (1 - (u : ℂ)) ^ (c - a - 1))
        volume 0 1 := Complex.betaIntegral_convergent hm_pos hca_pos
    exact (hm_int.1.const_mul (coeff m))
  -- Bound `∫ ‖termFn m u‖` by `‖coeff m‖ * ∫ ‖base u‖` on `Ioc 0 1`.
  have h_norm_coeff_summ : Summable (fun m : Fin n → ℕ => ‖coeff m‖) := by
    have h_eq : (fun m : Fin n → ℕ => ‖coeff m‖) =
        fun m => ‖lauricellaTerm 1 b 1 x m‖ := by
      ext m; dsimp only [coeff, lauricellaTerm]
      simp only [pochhammer_one, Finset.prod_div_distrib, norm_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    rw [h_eq]
    exact summable_norm_lauricellaTerm 1 b 1
      (fun k h => by have := congr_arg Complex.re h; simp at this; linarith) x hx
  have h_int_norm_le : ∀ m : Fin n → ℕ,
      (∫ u in Set.Ioc (0 : ℝ) 1, ‖termFn m u‖) ≤
        ‖coeff m‖ * ∫ u in Set.Ioc (0 : ℝ) 1,
          ‖(u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1)‖ := by
    intro m
    have h_ae : ∀ᵐ u ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
        ‖termFn m u‖ ≤ ‖coeff m‖ * ‖(u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1)‖ := by
      have h_ioo : Set.Ioo (0 : ℝ) 1 ∈ ae (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
        rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioo.compl]
        have h_diff : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Ioc 0 1 ⊆ {(1 : ℝ)} := by
          intro u hu
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioo, Set.mem_Ioc,
            not_and, not_lt, Set.mem_singleton_iff] at hu ⊢
          linarith [hu.1 hu.2.1, hu.2.2]
        exact measure_mono_null h_diff (measure_singleton 1)
      filter_upwards [h_ioo] with u hu
      dsimp only [termFn]
      rw [norm_mul, norm_mul, norm_mul]
      gcongr
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu.1, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hu.1]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      apply Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2.le
      simp; exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    calc ∫ u in Set.Ioc (0 : ℝ) 1, ‖termFn m u‖
        ≤ ∫ u in Set.Ioc (0 : ℝ) 1,
            ‖coeff m‖ * ‖(u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1)‖ :=
          integral_mono_ae (h_term_int m).norm (h_base_int.1.norm.const_mul _) h_ae
      _ = ‖coeff m‖ * ∫ u in Set.Ioc (0 : ℝ) 1,
            ‖(u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1)‖ :=
          integral_const_mul _ _
  have h_sum_int_norm : Summable (fun m : Fin n → ℕ => ∫ u in Set.Ioc (0 : ℝ) 1, ‖termFn m u‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) h_int_norm_le
      (h_norm_coeff_summ.mul_right _)
  -- Step 3: Swap `∫` and `∑'`, evaluate Beta-Gamma, and cancel `Γ(c) / (Γ(a) Γ(c - a))`.
  have h_swap := integral_tsum_of_summable_integral_norm h_term_int h_sum_int_norm
  have h_int_eq : (∫ u in (0 : ℝ)..1,
        (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1) *
          ∏ i : Fin n, (1 - (u : ℂ) * x i) ^ (-b i)) =
      ∫ u in Set.Ioc (0 : ℝ) 1, ∑' m : Fin n → ℕ, termFn m u := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have h_ae_ne1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [h_ae_ne1] with u hu_ne hu_ioc
    exact h_ptwise u ⟨hu_ioc.1, lt_of_le_of_ne hu_ioc.2 hu_ne⟩
  rw [h_int_eq, ← h_swap, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have h_beta_m : (∫ u in Set.Ioc (0 : ℝ) 1, termFn m u) =
      coeff m * Complex.betaIntegral (a + (∑ i, m i : ℕ)) (c - a) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [termFn, Complex.betaIntegral]
    rw [intervalIntegral.integral_const_mul]
  have hm_sum_nn : (0 : ℝ) ≤ ∑ i, (m i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_bg := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := a + (∑ i, m i : ℕ)) (t := c - a)
    (by simp; linarith) hca_pos
  have h_add_eq : a + (∑ i, m i : ℕ) + (c - a) = c + (∑ i, m i : ℕ) := by ring
  rw [h_add_eq] at h_bg
  have hGc_m : Complex.Gamma (c + (∑ i, m i : ℕ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h_beta_val : Complex.betaIntegral (a + (∑ i, m i : ℕ)) (c - a) =
      (Complex.Gamma a * Complex.Gamma (c - a) / Complex.Gamma c) *
        (pochhammer a (∑ i, m i) / pochhammer c (∑ i, m i)) := by
    have h_bg_eq : Complex.betaIntegral (a + (∑ i, m i : ℕ)) (c - a) =
        Complex.Gamma (a + (∑ i, m i : ℕ)) * Complex.Gamma (c - a) /
          Complex.Gamma (c + (∑ i, m i : ℕ)) :=
      eq_div_of_mul_eq hGc_m (by rw [mul_comm, ← h_bg])
    rw [h_bg_eq, pochhammer_eq_Gamma_div ha, pochhammer_eq_Gamma_div hc_pos]
    field_simp [hGa, hGca, hGc]
  rw [h_beta_m, h_beta_val]
  dsimp only [lauricellaTerm, coeff]
  rw [Finset.prod_div_distrib]
  field_simp [hGa, hGca, hGc]

/-- Real-parameter specialization of Lauricella's Euler integral representation (`0 < a < c`). -/
theorem lauricellaFD_euler_integral_real {n : ℕ} {a c : ℝ} (ha : 0 < a) (hc : a < c)
    (b x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ < 1) :
    lauricellaFD (a : ℂ) b (c : ℂ) x =
      (Complex.Gamma (c : ℂ) / (Complex.Gamma (a : ℂ) * Complex.Gamma ((c - a : ℝ) : ℂ))) *
        ∫ u in (0 : ℝ)..1,
          (u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ (((c - a : ℝ) : ℂ) - 1) *
            ∏ i : Fin n, (1 - (u : ℂ) * x i) ^ (-b i) := by
  simpa using lauricellaFD_euler_integral (a := (a : ℂ)) (c := (c : ℂ))
    (by simpa using ha) (by simpa using hc) b x hx

end LauricellaTheorem
