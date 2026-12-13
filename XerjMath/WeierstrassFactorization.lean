module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Weierstrass Factorization Theorem

This file formalizes the Weierstrass factorization theorem for entire functions on `ℂ`:
1. The Weierstrass elementary factors
   `elementaryFactor p z = (1 - z) * Complex.exp (∑ k ∈ Finset.Icc 1 p, z ^ k / k)`
   satisfy the fundamental bound `‖1 - elementaryFactor p z‖ ≤ ‖z‖ ^ (p + 1)` for `‖z‖ ≤ 1`.
2. For any sequence `a : ℕ → ℂ` with `∀ n, a n ≠ 0` and `‖a n‖ → ∞`, and multiplicity `m : ℕ` at `0`,
   the Weierstrass product `weierstrassProduct m a z = z ^ m * ∏' n, elementaryFactor n (z / a n)`
   converges locally uniformly on `ℂ`, defines an entire function (`Differentiable ℂ`), and
   vanishes precisely on `(if 0 < m then {0} else ∅) ∪ Set.range a`.
3. Every nowhere-vanishing entire function `q : ℂ → ℂ` has the form `q z = Complex.exp (h z)` for
   an entire `h`, yielding the Weierstrass factorization `g z = Complex.exp (h z) * f z`.

## Main declarations

* `WeierstrassFactorization.elementaryFactor`: the Weierstrass elementary factor `E_p(z)`.
* `WeierstrassFactorization.norm_one_sub_elementaryFactor_le`: `‖1 - E_p(z)‖ ≤ ‖z‖ ^ (p + 1)` for `‖z‖ ≤ 1`.
* `WeierstrassFactorization.weierstrassProduct`: the canonical product `z^m * ∏' n, E_n(z / a_n)`.
* `WeierstrassFactorization.weierstrass_existence`: locally uniform convergence, entirety, and exact
  zero set of `weierstrassProduct m a`.
* `WeierstrassFactorization.entire_nonvanishing_eq_exp`: `q z = exp (h z)` for nowhere-vanishing entire `q`.
* `WeierstrassFactorization.weierstrass_factorization`: factorization `g z = exp (h z) * f z`.
-/

open Complex Metric Filter Topology

namespace WeierstrassFactorization

public section

/-- The `p`-th Weierstrass elementary factor `E_p(z) = (1 - z) * exp (∑_{k=1}^p z^k / k)`. -/
noncomputable def elementaryFactor (p : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * Complex.exp (∑ k ∈ Finset.Icc 1 p, z ^ k / k)

lemma elementaryFactor_zero (p : ℕ) : elementaryFactor p 0 = 1 := by
  unfold elementaryFactor
  have hsum : (∑ k ∈ Finset.Icc 1 p, (0 : ℂ) ^ k / k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_pos : k ≠ 0 := by
      rw [Finset.mem_Icc] at hk
      omega
    simp [zero_pow hk_pos]
  rw [hsum, Complex.exp_zero, sub_zero, mul_one]

lemma elementaryFactor_one (p : ℕ) : elementaryFactor p 1 = 0 := by
  simp [elementaryFactor]

lemma elementaryFactor_eq_zero_iff (p : ℕ) (z : ℂ) :
    elementaryFactor p z = 0 ↔ z = 1 := by
  unfold elementaryFactor
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h (Complex.exp_ne_zero _)
  · intro h
    left
    rw [h, sub_self]

lemma differentiable_elementaryFactor (p : ℕ) : Differentiable ℂ (elementaryFactor p) := by
  unfold elementaryFactor
  refine (differentiable_const 1 |>.sub differentiable_id).mul ?_
  refine Complex.differentiable_exp.comp ?_
  refine Differentiable.fun_sum fun k _ => ?_
  exact (differentiable_id.pow k).div_const _

lemma hasDerivAt_elementaryFactor (p : ℕ) (z : ℂ) :
    HasDerivAt (elementaryFactor p)
      (-(z ^ p * Complex.exp (∑ k ∈ Finset.Icc 1 p, z ^ k / k))) z := by
  let S : ℂ → ℂ := fun w => ∑ k ∈ Finset.Icc 1 p, w ^ k / k
  have hS : HasDerivAt S (∑ j ∈ Finset.range p, z ^ j) z := by
    have h_sum : HasDerivAt S (∑ k ∈ Finset.Icc 1 p, (k : ℂ) * z ^ (k - 1) / k) z := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      exact (hasDerivAt_pow k z).div_const _
    have h_eq : ∑ k ∈ Finset.Icc 1 p, (k : ℂ) * z ^ (k - 1) / k = ∑ j ∈ Finset.range p, z ^ j := by
      have h_simp : ∑ k ∈ Finset.Icc 1 p, (k : ℂ) * z ^ (k - 1) / k =
          ∑ k ∈ Finset.Icc 1 p, z ^ (k - 1) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_pos : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hk; omega)
        field_simp [hk_pos]
      rw [h_simp]
      refine Finset.sum_nbij' (fun k => k - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; omega
      · intro j _; omega
      · intro _ _; rfl
    rw [h_eq] at h_sum
    exact h_sum
  have h_exp : HasDerivAt (fun w => Complex.exp (S w))
      (Complex.exp (S z) * ∑ j ∈ Finset.range p, z ^ j) z :=
    (Complex.hasDerivAt_exp (S z)).comp z hS
  have h_lin : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)
  have h_prod := h_lin.fun_mul h_exp
  have h_geom : (1 - z) * ∑ j ∈ Finset.range p, z ^ j = 1 - z ^ p := by
    have := mul_geom_sum z p
    linear_combination -this
  have h_deriv_eq : (-1) * Complex.exp (S z) + (1 - z) * (Complex.exp (S z) * ∑ j ∈ Finset.range p, z ^ j) =
      -(z ^ p * Complex.exp (S z)) := by
    calc
      (-1) * Complex.exp (S z) + (1 - z) * (Complex.exp (S z) * ∑ j ∈ Finset.range p, z ^ j)
          = Complex.exp (S z) * (-1 + (1 - z) * ∑ j ∈ Finset.range p, z ^ j) := by ring
      _ = Complex.exp (S z) * (-1 + (1 - z ^ p)) := by rw [h_geom]
      _ = -(z ^ p * Complex.exp (S z)) := by ring
  rw [← h_deriv_eq]
  exact h_prod

private lemma poly_nonneg_coeff_add {p q : Polynomial ℝ}
    (hp : ∀ j, 0 ≤ p.coeff j) (hq : ∀ j, 0 ≤ q.coeff j) :
    ∀ j, 0 ≤ (p + q).coeff j := fun j => by
  rw [Polynomial.coeff_add]
  exact add_nonneg (hp j) (hq j)

private lemma poly_nonneg_coeff_mul {p q : Polynomial ℝ}
    (hp : ∀ j, 0 ≤ p.coeff j) (hq : ∀ j, 0 ≤ q.coeff j) :
    ∀ j, 0 ≤ (p * q).coeff j := fun j => by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

private lemma poly_nonneg_coeff_pow {p : Polynomial ℝ} (hp : ∀ j, 0 ≤ p.coeff j) (n : ℕ) :
    ∀ j, 0 ≤ (p ^ n).coeff j := by
  induction n with
  | zero =>
    intro j
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ]
    exact poly_nonneg_coeff_mul ih hp

private lemma poly_nonneg_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (hf : ∀ i ∈ s, ∀ j, 0 ≤ (f i).coeff j) :
    ∀ j, 0 ≤ (∑ i ∈ s, f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro j
    rw [Finset.sum_insert ha, Polynomial.coeff_add]
    exact add_nonneg (hf a (Finset.mem_insert_self a s) j)
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) j)

private lemma polynomial_differentiable (p : Polynomial ℂ) :
    Differentiable ℂ (fun z => p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.fun_add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact (differentiable_const a).mul (differentiable_id.pow n)

/-- Fundamental Weierstrass bound: `‖1 - elementaryFactor p z‖ ≤ ‖z‖ ^ (p + 1)` for `‖z‖ ≤ 1`. -/
theorem norm_one_sub_elementaryFactor_le (p : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖1 - elementaryFactor p z‖ ≤ ‖z‖ ^ (p + 1) := by
  let S : ℂ → ℂ := fun w => ∑ k ∈ Finset.Icc 1 p, w ^ k / k
  let g : ℂ → ℂ := fun w => 1 - elementaryFactor p w
  have hg0 : g 0 = 0 := by simp [g, elementaryFactor_zero]
  have hg1 : g 1 = 1 := by simp [g, elementaryFactor_one]
  have hg_deriv : ∀ w : ℂ, HasDerivAt g (w ^ p * Complex.exp (S w)) w := fun w => by
    have h := (hasDerivAt_const w (1 : ℂ)).fun_sub (hasDerivAt_elementaryFactor p w)
    simpa [g, S] using h
  have hg_int : ∀ w : ℂ,
      g w = ∫ t in (0 : ℝ)..1, w * ((t : ℂ) * w) ^ p * Complex.exp (S ((t : ℂ) * w)) := by
    intro w
    have h_comp : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => g ((s : ℂ) * w))
          (w * ((t : ℂ) * w) ^ p * Complex.exp (S ((t : ℂ) * w))) t := fun t => by
      have h_lin : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const w
      have h_c := (hg_deriv ((t : ℂ) * w)).scomp t h_lin
      simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using h_c
    have h_cont : Continuous (fun t : ℝ => w * ((t : ℂ) * w) ^ p * Complex.exp (S ((t : ℂ) * w))) := by
      fun_prop
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => h_comp t) (h_cont.intervalIntegrable 0 1)
    simpa [hg0] using h_ftc.symm
  let S_poly : Polynomial ℝ :=
    ∑ k ∈ Finset.Icc 1 p, Polynomial.C (1 / (k : ℝ)) * Polynomial.X ^ k
  have hS_poly_nonneg : ∀ j, 0 ≤ S_poly.coeff j :=
    poly_nonneg_coeff_sum (Finset.Icc 1 p) _ fun k _ j => by
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> positivity
  let P : ℕ → Polynomial ℝ := fun N =>
    ∑ n ∈ Finset.range N, Polynomial.C (1 / (n.factorial : ℝ)) * S_poly ^ n
  have hP_nonneg : ∀ N j, 0 ≤ (P N).coeff j := fun N =>
    poly_nonneg_coeff_sum (Finset.range N) _ fun n _ j => by
      rw [Polynomial.coeff_C_mul]
      exact mul_nonneg (by positivity) (poly_nonneg_coeff_pow hS_poly_nonneg n j)
  let Pℂ : ℕ → Polynomial ℂ := fun N => (P N).map Complex.ofRealHom
  have hPℂ_eval : ∀ N (w : ℂ), (Pℂ N).eval w = ∑ n ∈ Finset.range N, (S w) ^ n / n.factorial := by
    intro N w
    have hS_eval : (S_poly.map Complex.ofRealHom).eval w = S w := by
      simp only [S_poly, S]
      rw [← Polynomial.coe_evalRingHom, ← Polynomial.coe_mapRingHom]
      simp only [map_sum, map_mul, map_pow, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
        one_div]
      refine Finset.sum_congr rfl fun k _ => by
        simp [div_eq_mul_inv, mul_comm]
    simp only [Pℂ, P]
    rw [← Polynomial.coe_evalRingHom, ← Polynomial.coe_mapRingHom]
    simp only [map_sum, map_mul, map_pow, Polynomial.coe_mapRingHom, Polynomial.map_C,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, one_div, hS_eval]
    refine Finset.sum_congr rfl fun n _ => by
      simp [div_eq_mul_inv, mul_comm]
  let H : ℕ → ℂ → ℂ := fun N w =>
    ∫ t in (0 : ℝ)..1, w * ((t : ℂ) * w) ^ p * (Pℂ N).eval ((t : ℂ) * w)
  have hH_formula : ∀ N (w : ℂ),
      H N w = ∑ j ∈ (P N).support,
        (((P N).coeff j / ((j + p + 1 : ℕ) : ℝ) : ℝ) : ℂ) * w ^ (j + p + 1) := by
    intro N w
    have hP_sum : (Pℂ N) = ∑ j ∈ (P N).support, Polynomial.C (((P N).coeff j : ℝ) : ℂ) * Polynomial.X ^ j := by
      conv_lhs => dsimp only [Pℂ]; rw [(P N).as_sum_support_C_mul_X_pow]
      rw [← Polynomial.coe_mapRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ => by
        simp [Polynomial.map_C, Polynomial.map_X]
    have h_integrand : ∀ t : ℝ,
        w * ((t : ℂ) * w) ^ p * (Pℂ N).eval ((t : ℂ) * w) =
          ∑ j ∈ (P N).support,
            (((P N).coeff j : ℝ) : ℂ) * w ^ (j + p + 1) * ((t : ℝ) ^ (j + p) : ℂ) := by
      intro t
      rw [hP_sum]
      have heval : (∑ j ∈ (P N).support, Polynomial.C (((P N).coeff j : ℝ) : ℂ) * Polynomial.X ^ j).eval
          ((t : ℂ) * w) =
          ∑ j ∈ (P N).support, (((P N).coeff j : ℝ) : ℂ) * ((t : ℂ) * w) ^ j := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp
      rw [heval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, mul_pow]
      ring
    simp_rw [H, h_integrand]
    rw [intervalIntegral.integral_finsetSum fun j _ => ?_]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
      have h_int_t : (∫ t in (0 : ℝ)..1, ((t : ℝ) ^ (j + p) : ℂ)) =
          ((1 / ((j + p + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        have h_real : (∫ t in (0 : ℝ)..1, t ^ (j + p)) = 1 / ((j + p + 1 : ℕ) : ℝ) := by
          simp [integral_pow]
        have h_coe : (∫ t in (0 : ℝ)..1, ((t ^ (j + p) : ℝ) : ℂ)) =
            ((∫ t in (0 : ℝ)..1, t ^ (j + p) : ℝ) : ℂ) :=
          intervalIntegral.integral_ofReal
        simpa [h_real] using h_coe
      rw [h_int_t, mul_assoc, mul_comm (w ^ (j + p + 1)), ← mul_assoc, ← ofReal_mul]
      simp [div_eq_mul_inv]
    · exact (continuous_const.mul (Complex.continuous_ofReal.pow (j + p))).intervalIntegrable 0 1
  have hH_bound : ∀ N, ‖H N z‖ ≤ (H N 1).re * ‖z‖ ^ (p + 1) := fun N => by
    rw [hH_formula N z, hH_formula N 1]
    have h1_re : (∑ j ∈ (P N).support,
        (((P N).coeff j / ((j + p + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (1 : ℂ) ^ (j + p + 1)).re =
        ∑ j ∈ (P N).support, (P N).coeff j / ((j + p + 1 : ℕ) : ℝ) := by
      simp only [one_pow, mul_one, Complex.re_sum, Complex.ofReal_re]
    rw [h1_re, Finset.sum_mul]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (hP_nonneg N j) (by positivity))]
    have h_pow_le : ‖z‖ ^ (j + p + 1) ≤ ‖z‖ ^ (p + 1) := by
      rw [add_assoc]
      exact pow_le_pow_of_le_one (norm_nonneg _) hz (Nat.le_add_left (p + 1) j)
    exact mul_le_mul_of_nonneg_left h_pow_le (div_nonneg (hP_nonneg N j) (by positivity))
  have hH_tend : ∀ w : ℂ, Tendsto (fun N => H N w) atTop (𝓝 (g w)) := by
    intro w
    rw [hg_int w, Metric.tendsto_atTop]
    intro ε hε
    let B : ℝ := ∑ k ∈ Finset.Icc 1 p, ‖w‖ ^ k / k
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun k _ => by positivity
    have hS_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖S ((t : ℂ) * w)‖ ≤ B := fun t ht => by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
        Complex.norm_natCast]
      have ht1 : t ^ k ≤ 1 := pow_le_one₀ ht.1 ht.2
      rw [mul_pow]
      gcongr
      simpa using mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k) ht1
    have h_summ : Summable (fun n : ℕ => B ^ n / n.factorial) := Real.summable_pow_div_factorial B
    have htend0 : Tendsto (fun N : ℕ =>
        ‖w‖ ^ (p + 1) * ∑' n : ℕ, B ^ (n + N) / (n + N).factorial) atTop (𝓝 0) := by
      have h_tail : Tendsto (fun N : ℕ =>
          (∑' n : ℕ, B ^ n / n.factorial) - ∑ n ∈ Finset.range N, B ^ n / n.factorial)
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := ∑' n : ℕ, B ^ n / n.factorial)).sub
          h_summ.hasSum.tendsto_sum_nat
      have h_eq_tail : ∀ N : ℕ, ∑' n : ℕ, B ^ (n + N) / (n + N).factorial =
          (∑' n : ℕ, B ^ n / n.factorial) - ∑ n ∈ Finset.range N, B ^ n / n.factorial := by
        intro N
        rw [← h_summ.sum_add_tsum_nat_add N, add_sub_cancel_left]
      simp_rw [h_eq_tail]
      simpa using h_tail.const_mul (‖w‖ ^ (p + 1))
    rw [Metric.tendsto_atTop] at htend0
    obtain ⟨N₀, hN₀⟩ := htend0 ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_comm, Complex.dist_eq]
    dsimp only [H]
    have h_int1 : IntervalIntegrable
        (fun t : ℝ => w * ((t : ℂ) * w) ^ p * Complex.exp (S ((t : ℂ) * w)))
        MeasureTheory.volume 0 1 := by
      refine Continuous.intervalIntegrable (by fun_prop) 0 1
    have h_int2 : IntervalIntegrable
        (fun t : ℝ => w * ((t : ℂ) * w) ^ p * (Pℂ N).eval ((t : ℂ) * w))
        MeasureTheory.volume 0 1 := by
      have hc : Continuous (fun t : ℝ => w * ((t : ℂ) * w) ^ p * (Pℂ N).eval ((t : ℂ) * w)) := by
        refine (continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).pow p)).mul ?_
        exact (polynomial_differentiable (Pℂ N)).continuous.comp
          (Complex.continuous_ofReal.mul continuous_const)
      exact hc.intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub h_int1 h_int2]
    have h_bound_t : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖w * ((t : ℂ) * w) ^ p * Complex.exp (S ((t : ℂ) * w)) -
          w * ((t : ℂ) * w) ^ p * (Pℂ N).eval ((t : ℂ) * w)‖ ≤
          ‖w‖ ^ (p + 1) * ∑' n : ℕ, B ^ (n + N) / (n + N).factorial := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      rw [← mul_sub, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht_icc.1]
      have ht_le1 : t ^ p ≤ 1 := pow_le_one₀ ht_icc.1 ht_icc.2
      have h_pre : ‖w‖ * (t ^ p * ‖w‖ ^ p) ≤ ‖w‖ ^ (p + 1) := by
        rw [pow_succ']
        have : t ^ p * ‖w‖ ^ p ≤ 1 * ‖w‖ ^ p := mul_le_mul_of_nonneg_right ht_le1 (by positivity)
        linarith [mul_le_mul_of_nonneg_left this (norm_nonneg w)]
      have h_exp_err : ‖Complex.exp (S ((t : ℂ) * w)) - (Pℂ N).eval ((t : ℂ) * w)‖ ≤
          ∑' n : ℕ, B ^ (n + N) / (n + N).factorial := by
        rw [hPℂ_eval N ((t : ℂ) * w), Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
        dsimp only
        have hs : Summable (fun n : ℕ => S ((t : ℂ) * w) ^ n / n.factorial) := by
          refine Summable.of_norm_bounded h_summ fun n => ?_
          rw [norm_div, norm_pow, Complex.norm_natCast]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hS_bound t ht_icc) _)
            (by positivity)
        rw [← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
        have hs_tail : Summable (fun n : ℕ => S ((t : ℂ) * w) ^ (n + N) / (n + N).factorial) :=
          hs.comp_injective (add_left_injective N)
        have h_geom : Summable (fun n : ℕ => B ^ (n + N) / (n + N).factorial) :=
          h_summ.comp_injective (add_left_injective N)
        refine le_trans (norm_tsum_le_tsum_norm hs_tail.norm) (hs_tail.norm.tsum_le_tsum (fun n => ?_) h_geom)
        rw [norm_div, norm_pow, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hS_bound t ht_icc) _) (by positivity)
      rw [← mul_pow] at h_pre
      exact mul_le_mul h_pre h_exp_err (norm_nonneg _) (by positivity)
    have h_int_le := intervalIntegral.norm_integral_le_of_norm_le_const h_bound_t
    rw [sub_zero, abs_of_pos zero_lt_one, mul_one] at h_int_le
    have h_lt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))] at h_lt
    exact lt_of_le_of_lt h_int_le h_lt
  have h_lhs : Tendsto (fun N => ‖H N z‖) atTop (𝓝 ‖g z‖) := (hH_tend z).norm
  have h_rhs : Tendsto (fun N => (H N 1).re * ‖z‖ ^ (p + 1)) atTop (𝓝 ((1 : ℝ) * ‖z‖ ^ (p + 1))) := by
    have h1 : Tendsto (fun N => (H N 1).re) atTop (𝓝 (g 1).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hH_tend 1)
    rw [hg1, Complex.one_re] at h1
    exact h1.mul_const (‖z‖ ^ (p + 1))
  simpa [g] using le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall hH_bound)

/-- The canonical Weierstrass product `z^m * ∏' n, E_n(z / a_n)`. -/
noncomputable def weierstrassProduct (m : ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  z ^ m * ∏' n : ℕ, elementaryFactor n (z / a n)

/-- **Weierstrass existence theorem**: for any sequence `a : ℕ → ℂ` with `∀ n, a n ≠ 0` and
`‖a n‖ → ∞`, and multiplicity `m : ℕ` at `0`, the Weierstrass product `weierstrassProduct m a`
converges locally uniformly on `ℂ`, defines an entire function (`Differentiable ℂ`), and vanishes
precisely at `0` (if `0 < m`) and at `Set.range a`. -/
theorem weierstrass_existence {a : ℕ → ℂ} (ha_ne : ∀ n, a n ≠ 0)
    (ha_tend : Tendsto (fun n => ‖a n‖) atTop atTop) (m : ℕ) :
    HasProdLocallyUniformlyOn (fun n z => elementaryFactor n (z / a n))
      (fun z => ∏' n : ℕ, elementaryFactor n (z / a n)) Set.univ ∧
    Differentiable ℂ (weierstrassProduct m a) ∧
    (∀ z, weierstrassProduct m a z = 0 ↔ (0 < m ∧ z = 0) ∨ z ∈ Set.range a) := by
  have h_unif_ball : ∀ R : ℝ, 0 < R →
      HasProdLocallyUniformlyOn (fun n z => elementaryFactor n (z / a n))
        (fun z => ∏' n : ℕ, elementaryFactor n (z / a n)) (ball 0 R) := by
    intro R hR
    rw [tendsto_atTop_atTop] at ha_tend
    obtain ⟨N, hN⟩ := ha_tend (2 * R)
    have h_eq : (fun n z => elementaryFactor n (z / a n)) =
        (fun n z => 1 + (elementaryFactor n (z / a n) - 1)) := by
      ext n z; ring
    have h_summ : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        Nat.succ_injective
    have h_ev : ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R,
        ‖elementaryFactor n (z / a n) - 1‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      rw [eventually_atTop]
      refine ⟨N, fun n hn z hz => ?_⟩
      rw [mem_ball, dist_eq_norm, sub_zero] at hz
      have ha_norm : 2 * R ≤ ‖a n‖ := hN n hn
      have ha_pos : 0 < ‖a n‖ := by linarith
      have h_div_le : ‖z / a n‖ ≤ 1 / 2 := by
        rw [norm_div]
        exact (div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
      have h_div_le1 : ‖z / a n‖ ≤ 1 := le_trans h_div_le (by norm_num)
      rw [norm_sub_rev]
      exact le_trans (norm_one_sub_elementaryFactor_le n h_div_le1)
        (pow_le_pow_left₀ (norm_nonneg _) h_div_le (n + 1))
    have h_cts : ∀ n : ℕ, ContinuousOn (fun z => elementaryFactor n (z / a n) - 1) (ball 0 R) :=
      fun n => ((differentiable_elementaryFactor n).continuous.comp
        (continuous_id.div_const _)).sub continuous_const |>.continuousOn
    simpa [h_eq] using Summable.hasProdLocallyUniformlyOn_nat_one_add isOpen_ball h_summ h_ev h_cts
  have h_unif_univ : HasProdLocallyUniformlyOn (fun n z => elementaryFactor n (z / a n))
      (fun z => ∏' n : ℕ, elementaryFactor n (z / a n)) Set.univ := by
    rw [HasProdLocallyUniformlyOn, tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
    have hR' : 0 < max R 1 := by positivity
    have h_ball := h_unif_ball (max R 1) hR'
    rw [HasProdLocallyUniformlyOn, tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at h_ball
    exact h_ball K (hR.trans (ball_subset_ball (le_max_left R 1))) hK
  have h_prod_diff : Differentiable ℂ (fun z => ∏' n : ℕ, elementaryFactor n (z / a n)) := by
    rw [← differentiableOn_univ]
    refine TendstoLocallyUniformlyOn.differentiableOn h_unif_univ (Eventually.of_forall fun s => ?_)
      isOpen_univ
    classical
    induction s using Finset.induction_on with
    | empty => simp [differentiableOn_const]
    | insert n s hn ih =>
      simp only [Finset.prod_insert hn]
      exact (((differentiable_elementaryFactor n).comp (differentiable_id.div_const _)).differentiableOn).fun_mul ih
  have h_diff : Differentiable ℂ (weierstrassProduct m a) :=
    (differentiable_id.pow m).mul h_prod_diff
  refine ⟨h_unif_univ, h_diff, fun z => ?_⟩
  have h_multipliable : Multipliable (fun n : ℕ => elementaryFactor n (z / a n)) :=
    (h_unif_univ.multipliableLocallyUniformlyOn.multipliable (Set.mem_univ z))
  have h_prod_zero : (∏' n : ℕ, elementaryFactor n (z / a n)) = 0 ↔ z ∈ Set.range a := by
    constructor
    · intro h0
      by_contra hz_not
      rw [tendsto_atTop_atTop] at ha_tend
      obtain ⟨N, hN⟩ := ha_tend (2 * (‖z‖ + 1))
      have h_tail_log_summ : Summable (fun j : ℕ =>
          Complex.log (elementaryFactor (j + N) (z / a (j + N)))) := by
        have h_geom : Summable (fun j : ℕ => 2 * (1 / 2 : ℝ) ^ (j + N + 1)) :=
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
            (fun _ _ h => Nat.succ.inj (by omega))).mul_left 2
        refine Summable.of_norm_bounded h_geom fun j => ?_
        have ha_norm : 2 * (‖z‖ + 1) ≤ ‖a (j + N)‖ := hN (j + N) (Nat.le_add_left N j)
        have ha_pos : 0 < ‖a (j + N)‖ := by linarith [norm_nonneg z]
        have h_div_le : ‖z / a (j + N)‖ ≤ 1 / 2 := by
          rw [norm_div]
          exact (div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
        have h_u_le : ‖elementaryFactor (j + N) (z / a (j + N)) - 1‖ ≤ (1 / 2 : ℝ) ^ (j + N + 1) := by
          rw [norm_sub_rev]
          exact le_trans (norm_one_sub_elementaryFactor_le (j + N) (le_trans h_div_le (by norm_num)))
            (pow_le_pow_left₀ (norm_nonneg _) h_div_le (j + N + 1))
        have h_u_half : ‖elementaryFactor (j + N) (z / a (j + N)) - 1‖ ≤ 1 / 2 := by
          have h12 : (1 / 2 : ℝ) ^ (j + N + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          simpa using le_trans h_u_le h12
        have h_log_le := Complex.norm_log_one_add_half_le_self h_u_half
        calc
          ‖Complex.log (elementaryFactor (j + N) (z / a (j + N)))‖
              = ‖Complex.log (1 + (elementaryFactor (j + N) (z / a (j + N)) - 1))‖ := by ring_nf
          _ ≤ (3 / 2 : ℝ) * ‖elementaryFactor (j + N) (z / a (j + N)) - 1‖ := h_log_le
          _ ≤ 2 * (1 / 2 : ℝ) ^ (j + N + 1) := by
            linarith [norm_nonneg (elementaryFactor (j + N) (z / a (j + N)) - 1)]
      have h_tail_prod : HasProd (fun j : ℕ => elementaryFactor (j + N) (z / a (j + N)))
          (Complex.exp (∑' j : ℕ, Complex.log (elementaryFactor (j + N) (z / a (j + N))))) := by
        have h_sum_exp : Tendsto (fun s : Finset ℕ =>
            Complex.exp (∑ j ∈ s, Complex.log (elementaryFactor (j + N) (z / a (j + N)))))
            atTop (𝓝 (Complex.exp (∑' j : ℕ, Complex.log (elementaryFactor (j + N) (z / a (j + N)))))) :=
          Complex.continuous_exp.continuousAt.tendsto.comp h_tail_log_summ.hasSum
        refine h_sum_exp.congr fun s => ?_
        rw [Complex.exp_sum]
        refine Finset.prod_congr rfl fun j _ => Complex.exp_log ?_
        intro h_ef0
        rw [elementaryFactor_eq_zero_iff, div_eq_one_iff_eq (ha_ne (j + N))] at h_ef0
        exact hz_not ⟨j + N, h_ef0.symm⟩
      have h_prefix_ne : (∏ n ∈ Finset.range N, elementaryFactor n (z / a n)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro n _ h_ef0
        rw [elementaryFactor_eq_zero_iff, div_eq_one_iff_eq (ha_ne n)] at h_ef0
        exact hz_not ⟨n, h_ef0.symm⟩
      have h_range_tend : Tendsto Finset.range atTop atTop :=
        tendsto_atTop_atTop.mpr fun s =>
          let ⟨n, hn⟩ := Finset.exists_nat_subset_range s
          ⟨n, fun _ h => hn.trans (Finset.range_mono h)⟩
      have h_eq_prod : (∏' n : ℕ, elementaryFactor n (z / a n)) =
          (∏ n ∈ Finset.range N, elementaryFactor n (z / a n)) *
            Complex.exp (∑' j : ℕ, Complex.log (elementaryFactor (j + N) (z / a (j + N)))) := by
        have h1 : Tendsto (fun M : ℕ => ∏ n ∈ Finset.range (N + M), elementaryFactor n (z / a n))
            atTop (𝓝 (∏' n : ℕ, elementaryFactor n (z / a n))) :=
          (h_multipliable.hasProd.comp h_range_tend).comp
            ((tendsto_add_atTop_nat N).congr (fun M => Nat.add_comm M N))
        have h2 : Tendsto (fun M : ℕ =>
            (∏ n ∈ Finset.range N, elementaryFactor n (z / a n)) *
              ∏ j ∈ Finset.range M, elementaryFactor (j + N) (z / a (j + N)))
            atTop (𝓝 ((∏ n ∈ Finset.range N, elementaryFactor n (z / a n)) *
              Complex.exp (∑' j : ℕ, Complex.log (elementaryFactor (j + N) (z / a (j + N)))))) :=
          (h_tail_prod.comp h_range_tend).const_mul _
        have h_eq_fn : (fun M : ℕ => ∏ n ∈ Finset.range (N + M), elementaryFactor n (z / a n)) =
            (fun M : ℕ => (∏ n ∈ Finset.range N, elementaryFactor n (z / a n)) *
              ∏ j ∈ Finset.range M, elementaryFactor (j + N) (z / a (j + N))) := by
          ext M
          rw [Finset.prod_range_add]
          simp_rw [Nat.add_comm N]
        rw [h_eq_fn] at h1
        exact tendsto_nhds_unique h1 h2
      rw [h_eq_prod, mul_eq_zero] at h0
      rcases h0 with h1 | h2
      · exact h_prefix_ne h1
      · exact Complex.exp_ne_zero _ h2
    · rintro ⟨k, rfl⟩
      have h_range_tend : Tendsto Finset.range atTop atTop :=
        tendsto_atTop_atTop.mpr fun s =>
          let ⟨n, hn⟩ := Finset.exists_nat_subset_range s
          ⟨n, fun _ h => hn.trans (Finset.range_mono h)⟩
      have h_tend := h_multipliable.hasProd.comp h_range_tend
      have h_ev0 : ∀ᶠ N in atTop, (∏ n ∈ Finset.range N, elementaryFactor n (a k / a n)) = 0 := by
        rw [eventually_atTop]
        refine ⟨k + 1, fun N hN => Finset.prod_eq_zero (Finset.mem_range.mpr hN) ?_⟩
        rw [div_self (ha_ne k), elementaryFactor_one]
      exact tendsto_nhds_unique h_tend (tendsto_const_nhds.congr' (h_ev0.mono fun _ h => h.symm))
  unfold weierstrassProduct
  rw [mul_eq_zero, pow_eq_zero_iff', h_prod_zero]
  constructor
  · rintro (⟨rfl, hm⟩ | h)
    · exact Or.inl ⟨Nat.pos_of_ne_zero hm, rfl⟩
    · exact Or.inr h
  · rintro (⟨hm, rfl⟩ | h)
    · exact Or.inl ⟨rfl, hm.ne'⟩
    · exact Or.inr h

/-- Every nowhere-vanishing entire function `q : ℂ → ℂ` has the form `q z = Complex.exp (h z)`
for an entire function `h : ℂ → ℂ`. -/
theorem entire_nonvanishing_eq_exp {q : ℂ → ℂ} (hq : Differentiable ℂ q) (hq0 : ∀ z, q z ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, q z = Complex.exp (h z) := by
  have h_log_diff : Differentiable ℂ (fun z => deriv q z / q z) := by
    have hq_anal : AnalyticOnNhd ℂ q Set.univ := hq.differentiableOn.analyticOnNhd isOpen_univ
    have hderiv_diff : Differentiable ℂ (deriv q) :=
      differentiableOn_univ.mp hq_anal.deriv.differentiableOn
    exact hderiv_diff.div hq hq0
  obtain ⟨F, hF⟩ := h_log_diff.isExactOn_univ
  let h : ℂ → ℂ := fun z => Complex.log (q 0) + (F z - F 0)
  have hh_deriv : ∀ z, HasDerivAt h (deriv q z / q z) z := fun z => by
    simpa [h] using (hasDerivAt_const z (Complex.log (q 0))).fun_add
      ((hF z (Set.mem_univ z)).sub_const (F 0))
  have hh_diff : Differentiable ℂ h := fun z => (hh_deriv z).differentiableAt
  let u : ℂ → ℂ := fun z => q z * Complex.exp (-h z)
  have hu_deriv : ∀ z, HasDerivAt u 0 z := fun z => by
    have h_exp : HasDerivAt (fun w => Complex.exp (-h w))
        (Complex.exp (-h z) * (-(deriv q z / q z))) z :=
      (Complex.hasDerivAt_exp (-h z)).comp z (hh_deriv z).neg
    have h_prod := (hq z).hasDerivAt.fun_mul h_exp
    have h_zero : deriv q z * Complex.exp (-h z) +
        q z * (Complex.exp (-h z) * -(deriv q z / q z)) = 0 := by
      have hqz := hq0 z
      field_simp [hqz]
      ring
    exact h_zero ▸ h_prod
  have hu_const : ∀ z, u z = u 0 := fun z =>
    is_const_of_deriv_eq_zero (fun w => (hu_deriv w).differentiableAt)
      (fun w => (hu_deriv w).deriv) z 0
  have hu0 : u 0 = 1 := by
    have hh0 : h 0 = Complex.log (q 0) := by simp [h]
    simp only [u, hh0, Complex.exp_neg, Complex.exp_log (hq0 0)]
    exact mul_inv_cancel₀ (hq0 0)
  refine ⟨h, hh_diff, fun z => ?_⟩
  have huz : q z * Complex.exp (-h z) = 1 := by simpa [u, hu0] using hu_const z
  calc
    q z = (q z * Complex.exp (-h z)) * Complex.exp (h z) := by
          rw [Complex.exp_neg, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
    _ = Complex.exp (h z) := by rw [huz, one_mul]

/-- **Weierstrass factorization theorem**: if `g : ℂ → ℂ` is entire and `g = q * weierstrassProduct m a`
for a nowhere-vanishing entire function `q` (where `a n ≠ 0` and `‖a n‖ → ∞`), then
`g z = Complex.exp (h z) * weierstrassProduct m a z` for an entire function `h : ℂ → ℂ`. -/
theorem weierstrass_factorization {g q : ℂ → ℂ} {a : ℕ → ℂ} (m : ℕ)
    (hq : Differentiable ℂ q) (hq0 : ∀ z, q z ≠ 0)
    (hg : ∀ z, g z = q z * weierstrassProduct m a z) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, g z = Complex.exp (h z) * weierstrassProduct m a z := by
  obtain ⟨h, hh, hq_exp⟩ := entire_nonvanishing_eq_exp hq hq0
  refine ⟨h, hh, fun z => ?_⟩
  rw [hg z, hq_exp z]

end

end WeierstrassFactorization
