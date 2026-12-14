/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Cartan's Closed Subgroup Theorem (for Matrix Lie Groups)

We formalize Cartan's closed subgroup theorem for closed subgroups `H` of `GL_n(ℝ)`:
1. The **Trotter product formula**: `(exp (X / k) * exp (Y / k)) ^ k → exp (X + Y)`.
2. The **commutator formula**:
   `(exp (X / k) * exp (Y / k) * exp (-X / k) * exp (-Y / k)) ^ (k^2) → exp (X * Y - Y * X)`.
3. `lieAlg H = {X | ∀ t : ℝ, exp (t • X) ∈ H}` is a real Lie subalgebra of `M_n(ℝ)`.
4. **Cartan's closed subgroup theorem**: `exp` maps an open neighborhood of `0` in `lieAlg H`
   homeomorphically onto an open neighborhood of `1` in `H`.
-/

@[expose] public section

open Filter Topology Metric

namespace ClosedSubgroupTheorem

section NormedAlgebraEstimates

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [NormedAlgebra ℚ E]
  [NormOneClass E] [CompleteSpace E]

omit [NormedAlgebra ℝ E] [NormedAlgebra ℚ E] [CompleteSpace E] in
/-- Telescoping norm bound for powers in a normed ring:
if `‖A‖ ≤ M` and `‖B‖ ≤ M`, then `‖A ^ k - B ^ k‖ ≤ k * M ^ (k - 1) * ‖A - B‖`. -/
private lemma norm_pow_sub_pow_le {A B : E} {M : ℝ} (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) :
    ∀ k : ℕ, ‖A ^ k - B ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖A - B‖
  | 0 => by simp
  | k + 1 => by
    have hM : 0 ≤ M := le_trans (norm_nonneg A) hA
    have ih := norm_pow_sub_pow_le hA hB k
    have h_id : A ^ (k + 1) - B ^ (k + 1) = (A - B) * A ^ k + B * (A ^ k - B ^ k) := by
      rw [pow_succ', pow_succ']
      noncomm_ring
    rw [h_id]
    have h_Ak : ‖A ^ k‖ ≤ M ^ k := by
      cases k with
      | zero => simp
      | succ m => exact le_trans (norm_pow_le' A m.succ_pos) (pow_le_pow_left₀ (norm_nonneg A) hA _)
    have h_tri : ‖(A - B) * A ^ k + B * (A ^ k - B ^ k)‖ ≤
        ‖A - B‖ * ‖A ^ k‖ + ‖B‖ * ‖A ^ k - B ^ k‖ :=
      le_trans (norm_add_le _ _) (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have h_mul : ‖A - B‖ * ‖A ^ k‖ + ‖B‖ * ‖A ^ k - B ^ k‖ ≤
        ‖A - B‖ * M ^ k + M * ((k : ℝ) * M ^ (k - 1) * ‖A - B‖) :=
      add_le_add
        (mul_le_mul_of_nonneg_left h_Ak (norm_nonneg _))
        (mul_le_mul hB ih (norm_nonneg _) hM)
    refine le_trans h_tri (le_trans h_mul ?_)
    cases k with
    | zero => simp
    | succ m =>
      have h_pow : M * M ^ m = M ^ (m + 1) := (pow_succ' M m).symm
      refine le_of_eq ?_
      calc ‖A - B‖ * M ^ (m + 1) + M * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖A - B‖)
          = ‖A - B‖ * M ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * (M * M ^ m) * ‖A - B‖ := by ring
        _ = ((m + 1 + 1 : ℕ) : ℝ) * M ^ (m + 1 + 1 - 1) * ‖A - B‖ := by
          rw [h_pow]
          simp only [Nat.add_sub_cancel]
          push_cast
          ring

private lemma real_exp_eq_tsum (t : ℝ) : Real.exp t = ∑' n : ℕ, (Nat.factorial n : ℝ)⁻¹ * t ^ n := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  simp [smul_eq_mul]

omit [NormedAlgebra ℚ E] in
/-- Taylor remainder bound for `NormedSpace.exp`:
`‖exp x - ∑ n ∈ Finset.range N, (Nat.factorial n : ℝ)⁻¹ • x ^ n‖ ≤ ‖x‖ ^ N * Real.exp ‖x‖`. -/
private lemma norm_exp_sub_taylor_le (x : E) (N : ℕ) :
    ‖NormedSpace.exp x - ∑ n ∈ Finset.range N, (Nat.factorial n : ℝ)⁻¹ • x ^ n‖ ≤
      ‖x‖ ^ N * Real.exp ‖x‖ := by
  have h_sum : Summable fun n : ℕ => (Nat.factorial n : ℝ)⁻¹ • x ^ n :=
    (NormedSpace.norm_expSeries_summable' x).of_norm
  have h_split := h_sum.sum_add_tsum_nat_add N
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [← h_split, add_sub_cancel_left]
  have h_shift : Summable fun m : ℕ => ‖(Nat.factorial (m + N) : ℝ)⁻¹ • x ^ (m + N)‖ :=
    (NormedSpace.norm_expSeries_summable' x).comp_injective (add_left_injective N)
  have h_rhs : Summable fun m : ℕ => (Nat.factorial m : ℝ)⁻¹ * ‖x‖ ^ m * ‖x‖ ^ N := by
    have hr : Summable fun m : ℕ => (Nat.factorial m : ℝ)⁻¹ * ‖x‖ ^ m := by
      simpa [smul_eq_mul, Real.norm_of_nonneg (norm_nonneg x)] using
        (NormedSpace.norm_expSeries_summable' ‖x‖ :
          Summable fun m : ℕ => ‖(Nat.factorial m : ℝ)⁻¹ • ‖x‖ ^ m‖)
    exact hr.mul_right (‖x‖ ^ N)
  refine le_trans (norm_tsum_le_tsum_norm h_shift) ?_
  calc ∑' m : ℕ, ‖(Nat.factorial (m + N) : ℝ)⁻¹ • x ^ (m + N)‖
      ≤ ∑' m : ℕ, (Nat.factorial m : ℝ)⁻¹ * ‖x‖ ^ m * ‖x‖ ^ N := by
        refine h_shift.tsum_le_tsum (fun m => ?_) h_rhs
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h_pow : ‖x ^ (m + N)‖ ≤ ‖x‖ ^ (m + N) := by
          cases m + N with
          | zero => simp
          | succ k => exact norm_pow_le' x k.succ_pos
        have h_fac : (Nat.factorial (m + N) : ℝ)⁻¹ ≤ (Nat.factorial m : ℝ)⁻¹ := by
          exact inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right m N)))
        calc (Nat.factorial (m + N) : ℝ)⁻¹ * ‖x ^ (m + N)‖
            ≤ (Nat.factorial m : ℝ)⁻¹ * ‖x‖ ^ (m + N) :=
              mul_le_mul h_fac h_pow (norm_nonneg _) (by positivity)
          _ = (Nat.factorial m : ℝ)⁻¹ * ‖x‖ ^ m * ‖x‖ ^ N := by rw [pow_add]; ring
    _ = ‖x‖ ^ N * Real.exp ‖x‖ := by
        rw [tsum_mul_right, ← real_exp_eq_tsum, mul_comm]

omit [NormedAlgebra ℚ E] in
private lemma norm_exp_le (x : E) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  simpa using norm_exp_sub_taylor_le x 0

omit [NormedAlgebra ℚ E] in
private lemma norm_exp_sub_one_sub_le (x : E) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  simpa [Finset.sum_range_succ] using norm_exp_sub_taylor_le x 2

omit [NormedAlgebra ℚ E] in
private lemma norm_exp_sub_quad_le (x : E) :
    ‖NormedSpace.exp x - (1 + x + (1 / 2 : ℝ) • x ^ 2)‖ ≤ ‖x‖ ^ 3 * Real.exp ‖x‖ := by
  have h := norm_exp_sub_taylor_le x 3
  simpa [Finset.sum_range_succ, Nat.factorial, one_div, add_assoc, Nat.cast_ofNat] using h

/-- **Trotter product formula** in any complete normed `ℝ`-algebra with `‖1‖ = 1`:
`(exp (X / k) * exp (Y / k)) ^ k → exp (X + Y)` as `k → ∞`. -/
private theorem trotter_product_normed (X Y : E) :
    Tendsto (fun k : ℕ =>
      (NormedSpace.exp ((k : ℝ)⁻¹ • X) * NormedSpace.exp ((k : ℝ)⁻¹ • Y)) ^ k)
      atTop (𝓝 (NormedSpace.exp (X + Y))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set L : ℝ := ‖X‖ + ‖Y‖
  have hL : 0 ≤ L := add_nonneg (norm_nonneg X) (norm_nonneg Y)
  set C : ℝ := ‖X‖ * ‖Y‖ + (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp L) +
    (‖X‖ ^ 2 * Real.exp L) * (1 + ‖Y‖ + ‖Y‖ ^ 2 * Real.exp L) + (L ^ 2 * Real.exp L)
  have hC : 0 ≤ C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp L * C / ε)
  refine ⟨max N 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr (le_trans (le_max_left N 1) hk)
  set Xk : E := (k : ℝ)⁻¹ • X
  set Yk : E := (k : ℝ)⁻¹ • Y
  set Ak : E := NormedSpace.exp Xk * NormedSpace.exp Yk
  set Bk : E := NormedSpace.exp ((k : ℝ)⁻¹ • (X + Y))
  have hBk_pow : Bk ^ k = NormedSpace.exp (X + Y) := by
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hk_pos.ne', one_smul]
  set M : ℝ := Real.exp (L / k)
  have hM_ge : 1 ≤ M := Real.one_le_exp (by positivity)
  have hXk_norm : ‖Xk‖ = ‖X‖ / k := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hYk_norm : ‖Yk‖ = ‖Y‖ / k := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hAk_le : ‖Ak‖ ≤ M := by
    calc ‖Ak‖ ≤ ‖NormedSpace.exp Xk‖ * ‖NormedSpace.exp Yk‖ := norm_mul_le _ _
      _ ≤ Real.exp ‖Xk‖ * Real.exp ‖Yk‖ :=
          mul_le_mul (norm_exp_le Xk) (norm_exp_le Yk) (norm_nonneg _) (Real.exp_pos _).le
      _ = M := by rw [← Real.exp_add, hXk_norm, hYk_norm, ← add_div]
  have hBk_le : ‖Bk‖ ≤ M := by
    refine le_trans (norm_exp_le _) (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_add_le X Y) hk_pos.le
  set Rx := NormedSpace.exp Xk - (1 + Xk)
  set Ry := NormedSpace.exp Yk - (1 + Yk)
  set Rxy := NormedSpace.exp (Xk + Yk) - (1 + (Xk + Yk))
  have hRx_le : ‖Rx‖ ≤ ‖X‖ ^ 2 * Real.exp L / (k : ℝ) ^ 2 := by
    refine le_trans (norm_exp_sub_one_sub_le Xk) ?_
    rw [hXk_norm, div_pow]
    have h_exp : Real.exp (‖X‖ / k) ≤ Real.exp L := by
      refine Real.exp_le_exp.mpr ?_
      calc ‖X‖ / k ≤ ‖X‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg X) one_pos (by exact_mod_cast hk1)
        _ ≤ L := by simp [L, norm_nonneg Y]
    calc (‖X‖ ^ 2 / (k : ℝ) ^ 2) * Real.exp (‖X‖ / k)
        ≤ (‖X‖ ^ 2 / (k : ℝ) ^ 2) * Real.exp L :=
          mul_le_mul_of_nonneg_left h_exp (by positivity)
      _ = ‖X‖ ^ 2 * Real.exp L / (k : ℝ) ^ 2 := by ring
  have hRy_le : ‖Ry‖ ≤ ‖Y‖ ^ 2 * Real.exp L / (k : ℝ) ^ 2 := by
    refine le_trans (norm_exp_sub_one_sub_le Yk) ?_
    rw [hYk_norm, div_pow]
    have h_exp : Real.exp (‖Y‖ / k) ≤ Real.exp L := by
      refine Real.exp_le_exp.mpr ?_
      calc ‖Y‖ / k ≤ ‖Y‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg Y) one_pos (by exact_mod_cast hk1)
        _ ≤ L := by simp [L, norm_nonneg X]
    calc (‖Y‖ ^ 2 / (k : ℝ) ^ 2) * Real.exp (‖Y‖ / k)
        ≤ (‖Y‖ ^ 2 / (k : ℝ) ^ 2) * Real.exp L :=
          mul_le_mul_of_nonneg_left h_exp (by positivity)
      _ = ‖Y‖ ^ 2 * Real.exp L / (k : ℝ) ^ 2 := by ring
  have hRxy_le : ‖Rxy‖ ≤ L ^ 2 * Real.exp L / (k : ℝ) ^ 2 := by
    refine le_trans (norm_exp_sub_one_sub_le (Xk + Yk)) ?_
    have h_norm : ‖Xk + Yk‖ ≤ L / k := by
      calc ‖Xk + Yk‖ ≤ ‖Xk‖ + ‖Yk‖ := norm_add_le _ _
        _ = L / k := by rw [hXk_norm, hYk_norm, add_div]
    have h_exp : Real.exp ‖Xk + Yk‖ ≤ Real.exp L := by
      refine Real.exp_le_exp.mpr (le_trans h_norm ?_)
      exact div_le_self hL (by exact_mod_cast hk1)
    calc ‖Xk + Yk‖ ^ 2 * Real.exp ‖Xk + Yk‖
        ≤ (L / k) ^ 2 * Real.exp L :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h_norm 2) h_exp (Real.exp_pos _).le (by positivity)
      _ = L ^ 2 * Real.exp L / (k : ℝ) ^ 2 := by rw [div_pow]; ring
  have h_diff_id : Ak - Bk = Xk * Yk + (1 + Xk) * Ry + Rx * (1 + Yk + Ry) - Rxy := by
    have h1 : NormedSpace.exp Xk = 1 + Xk + Rx := by simp [Rx]
    have h2 : NormedSpace.exp Yk = 1 + Yk + Ry := by simp [Ry]
    have h3 : Bk = 1 + (Xk + Yk) + Rxy := by simp [Bk, Rxy, Xk, Yk, smul_add]
    rw [show Ak = NormedSpace.exp Xk * NormedSpace.exp Yk from rfl, h1, h2, h3]
    noncomm_ring
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h_1Xk : ‖(1 : E) + Xk‖ ≤ 1 + ‖X‖ := by
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_one, hXk_norm]
    have := div_le_self (norm_nonneg X) hk1'
    linarith
  have h_1YkRy : ‖(1 : E) + Yk + Ry‖ ≤ 1 + ‖Y‖ + ‖Y‖ ^ 2 * Real.exp L := by
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (norm_add_le _ _) ?_
      rw [norm_one, hYk_norm]
      have := div_le_self (norm_nonneg Y) hk1'
      linarith
    · exact le_trans hRy_le (div_le_self (by positivity) (by exact_mod_cast Nat.one_le_pow 2 k hk1))
  have h_diff_le : ‖Ak - Bk‖ ≤ C / (k : ℝ) ^ 2 := by
    rw [h_diff_id]
    have h_t1 : ‖Xk * Yk‖ ≤ ‖X‖ * ‖Y‖ / (k : ℝ) ^ 2 := by
      refine le_trans (norm_mul_le _ _) ?_
      rw [hXk_norm, hYk_norm]
      exact le_of_eq (by ring)
    have h_t2 : ‖(1 + Xk) * Ry‖ ≤ (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp L) / (k : ℝ) ^ 2 := by
      refine le_trans (norm_mul_le _ _) ?_
      calc ‖(1 : E) + Xk‖ * ‖Ry‖
          ≤ (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp L / (k : ℝ) ^ 2) :=
            mul_le_mul h_1Xk hRy_le (norm_nonneg _) (by positivity)
        _ = (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp L) / (k : ℝ) ^ 2 := by ring
    have h_t3 : ‖Rx * (1 + Yk + Ry)‖ ≤
        (‖X‖ ^ 2 * Real.exp L) * (1 + ‖Y‖ + ‖Y‖ ^ 2 * Real.exp L) / (k : ℝ) ^ 2 := by
      refine le_trans (norm_mul_le _ _) ?_
      calc ‖Rx‖ * ‖(1 : E) + Yk + Ry‖
          ≤ (‖X‖ ^ 2 * Real.exp L / (k : ℝ) ^ 2) * (1 + ‖Y‖ + ‖Y‖ ^ 2 * Real.exp L) :=
            mul_le_mul hRx_le h_1YkRy (norm_nonneg _) (by positivity)
        _ = (‖X‖ ^ 2 * Real.exp L) * (1 + ‖Y‖ + ‖Y‖ ^ 2 * Real.exp L) / (k : ℝ) ^ 2 := by ring
    calc ‖Xk * Yk + (1 + Xk) * Ry + Rx * (1 + Yk + Ry) - Rxy‖
        ≤ ‖Xk * Yk + (1 + Xk) * Ry + Rx * (1 + Yk + Ry)‖ + ‖Rxy‖ := norm_sub_le _ _
      _ ≤ ‖Xk * Yk‖ + ‖(1 + Xk) * Ry‖ + ‖Rx * (1 + Yk + Ry)‖ + ‖Rxy‖ := by
          gcongr
          exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖X‖ * ‖Y‖ / (k : ℝ) ^ 2 + (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp L) / (k : ℝ) ^ 2 +
            (‖X‖ ^ 2 * Real.exp L) * (1 + ‖Y‖ + ‖Y‖ ^ 2 * Real.exp L) / (k : ℝ) ^ 2 +
            L ^ 2 * Real.exp L / (k : ℝ) ^ 2 := by gcongr
      _ = C / (k : ℝ) ^ 2 := by simp only [C]; ring
  have hM_pow : M ^ (k - 1) ≤ Real.exp L := by
    have h1 : M ^ (k - 1) ≤ M ^ k := pow_le_pow_right₀ hM_ge (Nat.sub_le k 1)
    have h2 : M ^ k = Real.exp L := by
      rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hk_pos.ne']
    exact h2 ▸ h1
  rw [dist_eq_norm, ← hBk_pow]
  calc ‖Ak ^ k - Bk ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖Ak - Bk‖ := norm_pow_sub_pow_le hAk_le hBk_le k
    _ ≤ (k : ℝ) * Real.exp L * (C / (k : ℝ) ^ 2) := by
        gcongr
    _ = Real.exp L * C / k := by
        field_simp [hk_pos.ne']
    _ < ε := by
        rw [div_lt_iff₀ hk_pos]
        have hlt : Real.exp L * C / ε < k := lt_of_lt_of_le hN hkN
        rw [div_lt_iff₀ hε] at hlt
        linarith

/-- **Commutator product formula** in any complete normed `ℝ`-algebra with `‖1‖ = 1`:
`(exp (X / k) * exp (Y / k) * exp (-X / k) * exp (-Y / k)) ^ (k^2) → exp (X * Y - Y * X)`
as `k → ∞`. -/
private theorem commutator_product_normed (X Y : E) :
    Tendsto (fun k : ℕ =>
      (NormedSpace.exp ((k : ℝ)⁻¹ • X) * NormedSpace.exp ((k : ℝ)⁻¹ • Y) *
       NormedSpace.exp (-(k : ℝ)⁻¹ • X) * NormedSpace.exp (-(k : ℝ)⁻¹ • Y)) ^ (k ^ 2))
      atTop (𝓝 (NormedSpace.exp (X * Y - Y * X))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Use O(1/k^3) expansion of exp(X/k)*exp(Y/k)*exp(-X/k)*exp(-Y/k) = 1 + [X,Y]/k^2 + O(1/k^3).
  set L : ℝ := ‖X‖ + ‖Y‖
  have hL : 0 ≤ L := add_nonneg (norm_nonneg X) (norm_nonneg Y)
  set K : E := X * Y - Y * X
  -- Bound for ‖exp(Z) - (1 + Z + 1/2 • Z^2)‖ ≤ ‖Z‖^3 * exp(‖Z‖)
  -- For k ≥ 1, let P_k = exp(X/k)*exp(Y/k) = 1 + (X+Y)/k + (X^2/2 + X*Y + Y^2/2)/k^2 + E_{+,k}
  -- and Q_k = exp(-X/k)*exp(-Y/k) = 1 - (X+Y)/k + (X^2/2 + X*Y + Y^2/2)/k^2 + E_{-,k}.
  -- We bound all O(1/k^3) terms uniformly by a single constant C₁ / k^3!
  set A₁ : ℝ := ‖X‖ ^ 3 * Real.exp L + ‖Y‖ ^ 3 * Real.exp L +
    (‖X‖ * (‖Y‖ ^ 2 / 2) + (‖X‖ ^ 2 / 2) * ‖Y‖) +
    (1 + ‖X‖ + ‖X‖ ^ 2 / 2) * (‖Y‖ ^ 3 * Real.exp L) +
    (‖X‖ ^ 3 * Real.exp L) * (1 + ‖Y‖ + ‖Y‖ ^ 2 / 2 + ‖Y‖ ^ 3 * Real.exp L) +
    (‖X‖ ^ 2 / 2) * (‖Y‖ ^ 2 / 2)
  have hA₁ : 0 ≤ A₁ := by positivity
  set S_norm : ℝ := ‖X‖ + ‖Y‖ + (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) + A₁
  have hS_norm : 0 ≤ S_norm := by positivity
  set C_err : ℝ := (‖X‖ + ‖Y‖) * (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * 2 +
    (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) ^ 2 +
    (1 + S_norm) * A₁ + A₁ * (1 + S_norm) + ‖K‖ ^ 2 * Real.exp ‖K‖
  have hC_err : 0 ≤ C_err := by positivity
  set M_exp : ℝ := ‖K‖ + C_err
  have hM_exp : 0 ≤ M_exp := add_nonneg (norm_nonneg K) hC_err
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp M_exp * C_err / ε)
  refine ⟨max N 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr (le_trans (le_max_left N 1) hk)
  set invk : ℝ := (k : ℝ)⁻¹
  have hinvk_pos : 0 < invk := inv_pos.mpr hk_pos
  have hinvk_le : invk ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk1)
  set Xk : E := invk • X
  set Yk : E := invk • Y
  set Ak : E := NormedSpace.exp Xk * NormedSpace.exp Yk *
    NormedSpace.exp (-Xk) * NormedSpace.exp (-Yk)
  set Bk : E := NormedSpace.exp ((invk ^ 2) • K)
  have hBk_pow : Bk ^ (k ^ 2) = NormedSpace.exp K := by
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have h_inv : ((k ^ 2 : ℕ) : ℝ) * invk ^ 2 = 1 := by
      push_cast
      simp [invk, hk_pos.ne']
    rw [h_inv, one_smul]
  -- Helper to bound exp(±Xk) * exp(±Yk)
  have h_prod_bound : ∀ (s : ℝ), |s| = 1 →
      ∃ E_rem : E, ‖E_rem‖ ≤ A₁ * invk ^ 3 ∧
        NormedSpace.exp (s • Xk) * NormedSpace.exp (s • Yk) =
          1 + s • (Xk + Yk) + ((1 / 2 : ℝ) • Xk ^ 2 + Xk * Yk + (1 / 2 : ℝ) • Yk ^ 2) + E_rem := by
    intro s hs_abs
    set sx := s • Xk
    set sy := s • Yk
    set Rx := NormedSpace.exp sx - (1 + sx + (1 / 2 : ℝ) • sx ^ 2)
    set Ry := NormedSpace.exp sy - (1 + sy + (1 / 2 : ℝ) • sy ^ 2)
    have hsx_norm : ‖sx‖ = ‖X‖ * invk := by
      rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul, norm_smul, Real.norm_of_nonneg hinvk_pos.le,
        mul_comm]
    have hsy_norm : ‖sy‖ = ‖Y‖ * invk := by
      rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul, norm_smul, Real.norm_of_nonneg hinvk_pos.le,
        mul_comm]
    have hs_sq : s * s = 1 := by
      rcases abs_eq zero_le_one |>.mp hs_abs with h | h <;> simp [h]
    have hsx_sq : sx ^ 2 = Xk ^ 2 := by
      simp only [sx, sq, smul_mul_smul_comm, hs_sq, one_smul]
    have hsy_sq : sy ^ 2 = Yk ^ 2 := by
      simp only [sy, sq, smul_mul_smul_comm, hs_sq, one_smul]
    have hsxy : sx * sy = Xk * Yk := by
      simp only [sx, sy, smul_mul_smul_comm, hs_sq, one_smul]
    refine ⟨sx * ((1 / 2 : ℝ) • sy ^ 2) + ((1 / 2 : ℝ) • sx ^ 2) * sy +
        ((1 / 2 : ℝ) • sx ^ 2) * ((1 / 2 : ℝ) • sy ^ 2) +
        (1 + sx + (1 / 2 : ℝ) • sx ^ 2) * Ry + Rx * (1 + sy + (1 / 2 : ℝ) • sy ^ 2 + Ry), ?_, ?_⟩
    · have hRx_le : ‖Rx‖ ≤ ‖X‖ ^ 3 * Real.exp L * invk ^ 3 := by
        refine le_trans (norm_exp_sub_quad_le sx) ?_
        rw [hsx_norm, mul_pow]
        have h_e : Real.exp (‖X‖ * invk) ≤ Real.exp L := by
          refine Real.exp_le_exp.mpr ?_
          calc ‖X‖ * invk ≤ ‖X‖ * 1 := mul_le_mul_of_nonneg_left hinvk_le (norm_nonneg X)
            _ ≤ L := by simp [L, norm_nonneg Y]
        calc ‖X‖ ^ 3 * invk ^ 3 * Real.exp (‖X‖ * invk)
            ≤ ‖X‖ ^ 3 * invk ^ 3 * Real.exp L := mul_le_mul_of_nonneg_left h_e (by positivity)
          _ = ‖X‖ ^ 3 * Real.exp L * invk ^ 3 := by ring
      have hRy_le : ‖Ry‖ ≤ ‖Y‖ ^ 3 * Real.exp L * invk ^ 3 := by
        refine le_trans (norm_exp_sub_quad_le sy) ?_
        rw [hsy_norm, mul_pow]
        have h_e : Real.exp (‖Y‖ * invk) ≤ Real.exp L := by
          refine Real.exp_le_exp.mpr ?_
          calc ‖Y‖ * invk ≤ ‖Y‖ * 1 := mul_le_mul_of_nonneg_left hinvk_le (norm_nonneg Y)
            _ ≤ L := by simp [L, norm_nonneg X]
        calc ‖Y‖ ^ 3 * invk ^ 3 * Real.exp (‖Y‖ * invk)
            ≤ ‖Y‖ ^ 3 * invk ^ 3 * Real.exp L := mul_le_mul_of_nonneg_left h_e (by positivity)
          _ = ‖Y‖ ^ 3 * Real.exp L * invk ^ 3 := by ring
      have h_s1 : ‖(1 : E) + sx + (1 / 2 : ℝ) • sx ^ 2‖ ≤ 1 + ‖X‖ + ‖X‖ ^ 2 / 2 := by
        refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
        · refine le_trans (norm_add_le _ _) ?_
          rw [norm_one, hsx_norm]
          have := mul_le_of_le_one_right (norm_nonneg X) hinvk_le
          linarith
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          refine le_trans (mul_le_mul_of_nonneg_left (norm_pow_le' sx zero_lt_two) (by positivity)) ?_
          rw [hsx_norm, mul_pow]
          have : invk ^ 2 ≤ 1 := pow_le_one₀ hinvk_pos.le hinvk_le
          calc (1 / 2 : ℝ) * (‖X‖ ^ 2 * invk ^ 2) ≤ (1 / 2 : ℝ) * (‖X‖ ^ 2 * 1) := by gcongr
            _ = ‖X‖ ^ 2 / 2 := by ring
      have h_s2 : ‖(1 : E) + sy + (1 / 2 : ℝ) • sy ^ 2 + Ry‖ ≤
          1 + ‖Y‖ + ‖Y‖ ^ 2 / 2 + ‖Y‖ ^ 3 * Real.exp L := by
        refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
        · refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
          · refine le_trans (norm_add_le _ _) ?_
            rw [norm_one, hsy_norm]
            have := mul_le_of_le_one_right (norm_nonneg Y) hinvk_le
            linarith
          · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            refine le_trans (mul_le_mul_of_nonneg_left (norm_pow_le' sy zero_lt_two) (by positivity)) ?_
            rw [hsy_norm, mul_pow]
            have : invk ^ 2 ≤ 1 := pow_le_one₀ hinvk_pos.le hinvk_le
            calc (1 / 2 : ℝ) * (‖Y‖ ^ 2 * invk ^ 2) ≤ (1 / 2 : ℝ) * (‖Y‖ ^ 2 * 1) := by gcongr
              _ = ‖Y‖ ^ 2 / 2 := by ring
        · exact le_trans hRy_le (mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ hinvk_pos.le hinvk_le))
      have h_t1 : ‖sx * ((1 / 2 : ℝ) • sy ^ 2)‖ ≤ ‖X‖ * (‖Y‖ ^ 2 / 2) * invk ^ 3 := by
        refine le_trans (norm_mul_le _ _) ?_
        rw [hsx_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
        refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_pow_le' sy zero_lt_two)
          (by positivity)) (by positivity)) ?_
        rw [hsy_norm]; exact le_of_eq (by ring)
      have h_t2 : ‖((1 / 2 : ℝ) • sx ^ 2) * sy‖ ≤ (‖X‖ ^ 2 / 2) * ‖Y‖ * invk ^ 3 := by
        refine le_trans (norm_mul_le _ _) ?_
        rw [hsy_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
        refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_pow_le' sx zero_lt_two)
          (by positivity)) (by positivity)) ?_
        rw [hsx_norm]; exact le_of_eq (by ring)
      have h_t3 : ‖((1 / 2 : ℝ) • sx ^ 2) * ((1 / 2 : ℝ) • sy ^ 2)‖ ≤
          (‖X‖ ^ 2 / 2) * (‖Y‖ ^ 2 / 2) * invk ^ 3 := by
        refine le_trans (norm_mul_le _ _) ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hx2 : ‖sx ^ 2‖ ≤ ‖X‖ ^ 2 * invk ^ 2 := by
          refine le_trans (norm_pow_le' sx zero_lt_two) ?_; rw [hsx_norm, mul_pow]
        have hy2 : ‖sy ^ 2‖ ≤ ‖Y‖ ^ 2 * invk ^ 2 := by
          refine le_trans (norm_pow_le' sy zero_lt_two) ?_; rw [hsy_norm, mul_pow]
        calc (1 / 2 : ℝ) * ‖sx ^ 2‖ * ((1 / 2 : ℝ) * ‖sy ^ 2‖)
            ≤ (1 / 2 : ℝ) * (‖X‖ ^ 2 * invk ^ 2) * ((1 / 2 : ℝ) * (‖Y‖ ^ 2 * invk ^ 2)) := by gcongr
          _ = (‖X‖ ^ 2 / 2) * (‖Y‖ ^ 2 / 2) * invk ^ 4 := by ring
          _ ≤ (‖X‖ ^ 2 / 2) * (‖Y‖ ^ 2 / 2) * invk ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hinvk_pos.le hinvk_le (by norm_num))
                (by positivity)
      have h_all : ‖sx * ((1 / 2 : ℝ) • sy ^ 2) + ((1 / 2 : ℝ) • sx ^ 2) * sy +
            ((1 / 2 : ℝ) • sx ^ 2) * ((1 / 2 : ℝ) • sy ^ 2) +
            (1 + sx + (1 / 2 : ℝ) • sx ^ 2) * Ry + Rx * (1 + sy + (1 / 2 : ℝ) • sy ^ 2 + Ry)‖
          ≤ ‖sx * ((1 / 2 : ℝ) • sy ^ 2)‖ + ‖((1 / 2 : ℝ) • sx ^ 2) * sy‖ +
            ‖((1 / 2 : ℝ) • sx ^ 2) * ((1 / 2 : ℝ) • sy ^ 2)‖ +
            ‖(1 + sx + (1 / 2 : ℝ) • sx ^ 2) * Ry‖ +
            ‖Rx * (1 + sy + (1 / 2 : ℝ) • sy ^ 2 + Ry)‖ := by
        refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
        refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
        refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
      refine le_trans h_all ?_
      have h_t4 : ‖(1 + sx + (1 / 2 : ℝ) • sx ^ 2) * Ry‖ ≤
          (1 + ‖X‖ + ‖X‖ ^ 2 / 2) * (‖Y‖ ^ 3 * Real.exp L * invk ^ 3) :=
        le_trans (norm_mul_le _ _) (mul_le_mul h_s1 hRy_le (norm_nonneg _) (by positivity))
      have h_t5 : ‖Rx * (1 + sy + (1 / 2 : ℝ) • sy ^ 2 + Ry)‖ ≤
          (‖X‖ ^ 3 * Real.exp L * invk ^ 3) * (1 + ‖Y‖ + ‖Y‖ ^ 2 / 2 + ‖Y‖ ^ 3 * Real.exp L) :=
        le_trans (norm_mul_le _ _) (mul_le_mul hRx_le h_s2 (norm_nonneg _) (by positivity))
      calc ‖sx * ((1 / 2 : ℝ) • sy ^ 2)‖ + ‖((1 / 2 : ℝ) • sx ^ 2) * sy‖ +
            ‖((1 / 2 : ℝ) • sx ^ 2) * ((1 / 2 : ℝ) • sy ^ 2)‖ +
            ‖(1 + sx + (1 / 2 : ℝ) • sx ^ 2) * Ry‖ +
            ‖Rx * (1 + sy + (1 / 2 : ℝ) • sy ^ 2 + Ry)‖
          ≤ ‖X‖ * (‖Y‖ ^ 2 / 2) * invk ^ 3 + (‖X‖ ^ 2 / 2) * ‖Y‖ * invk ^ 3 +
            (‖X‖ ^ 2 / 2) * (‖Y‖ ^ 2 / 2) * invk ^ 3 +
            (1 + ‖X‖ + ‖X‖ ^ 2 / 2) * (‖Y‖ ^ 3 * Real.exp L * invk ^ 3) +
            (‖X‖ ^ 3 * Real.exp L * invk ^ 3) * (1 + ‖Y‖ + ‖Y‖ ^ 2 / 2 + ‖Y‖ ^ 3 * Real.exp L) := by
            gcongr
        _ ≤ A₁ * invk ^ 3 := by
          have h_extra : 0 ≤ (‖X‖ ^ 3 * Real.exp L + ‖Y‖ ^ 3 * Real.exp L) * invk ^ 3 := by positivity
          simp only [A₁]
          linarith [show (‖X‖ ^ 3 * Real.exp L + ‖Y‖ ^ 3 * Real.exp L +
              (‖X‖ * (‖Y‖ ^ 2 / 2) + ‖X‖ ^ 2 / 2 * ‖Y‖) +
              (1 + ‖X‖ + ‖X‖ ^ 2 / 2) * (‖Y‖ ^ 3 * Real.exp L) +
              ‖X‖ ^ 3 * Real.exp L * (1 + ‖Y‖ + ‖Y‖ ^ 2 / 2 + ‖Y‖ ^ 3 * Real.exp L) +
              ‖X‖ ^ 2 / 2 * (‖Y‖ ^ 2 / 2)) * invk ^ 3 =
            (‖X‖ ^ 3 * Real.exp L + ‖Y‖ ^ 3 * Real.exp L) * invk ^ 3 +
            (‖X‖ * (‖Y‖ ^ 2 / 2) * invk ^ 3 + ‖X‖ ^ 2 / 2 * ‖Y‖ * invk ^ 3 +
              ‖X‖ ^ 2 / 2 * (‖Y‖ ^ 2 / 2) * invk ^ 3 +
              (1 + ‖X‖ + ‖X‖ ^ 2 / 2) * (‖Y‖ ^ 3 * Real.exp L * invk ^ 3) +
              ‖X‖ ^ 3 * Real.exp L * invk ^ 3 * (1 + ‖Y‖ + ‖Y‖ ^ 2 / 2 + ‖Y‖ ^ 3 * Real.exp L)) by ring]
    · have h1 : NormedSpace.exp sx = 1 + sx + (1 / 2 : ℝ) • sx ^ 2 + Rx := by simp [Rx]
      have h2 : NormedSpace.exp sy = 1 + sy + (1 / 2 : ℝ) • sy ^ 2 + Ry := by simp [Ry]
      have h_lin : s • (Xk + Yk) = sx + sy := smul_add s Xk Yk
      rw [h1, h2, h_lin, ← hsx_sq, ← hsy_sq, ← hsxy]
      noncomm_ring
      simp only [smul_add]
      abel
  obtain ⟨Ep, hEp_norm, hEp_eq⟩ := h_prod_bound 1 (by norm_num)
  obtain ⟨Em, hEm_norm, hEm_eq⟩ := h_prod_bound (-1) (by norm_num)
  simp only [one_smul] at hEp_eq hEm_eq
  set P1 : E := Xk + Yk
  set P2 : E := (1 / 2 : ℝ) • Xk ^ 2 + Xk * Yk + (1 / 2 : ℝ) • Yk ^ 2
  have hP1_norm : ‖P1‖ ≤ (‖X‖ + ‖Y‖) * invk := by
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hinvk_pos.le]
    exact le_of_eq (by ring)
  have hP2_norm : ‖P2‖ ≤ (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * invk ^ 2 := by
    have hXk : ‖Xk‖ = ‖X‖ * invk := by rw [norm_smul, Real.norm_of_nonneg hinvk_pos.le, mul_comm]
    have hYk : ‖Yk‖ = ‖Y‖ * invk := by rw [norm_smul, Real.norm_of_nonneg hinvk_pos.le, mul_comm]
    have ht1 : ‖(1 / 2 : ℝ) • Xk ^ 2‖ ≤ ‖X‖ ^ 2 / 2 * invk ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left (norm_pow_le' Xk zero_lt_two) (by positivity)) ?_
      rw [hXk, mul_pow]; exact le_of_eq (by ring)
    have ht2 : ‖Xk * Yk‖ ≤ ‖X‖ * ‖Y‖ * invk ^ 2 := by
      refine le_trans (norm_mul_le _ _) ?_
      rw [hXk, hYk]; exact le_of_eq (by ring)
    have ht3 : ‖(1 / 2 : ℝ) • Yk ^ 2‖ ≤ ‖Y‖ ^ 2 / 2 * invk ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left (norm_pow_le' Yk zero_lt_two) (by positivity)) ?_
      rw [hYk, mul_pow]; exact le_of_eq (by ring)
    calc ‖P2‖ ≤ ‖(1 / 2 : ℝ) • Xk ^ 2 + Xk * Yk‖ + ‖(1 / 2 : ℝ) • Yk ^ 2‖ := norm_add_le _ _
      _ ≤ ‖(1 / 2 : ℝ) • Xk ^ 2‖ + ‖Xk * Yk‖ + ‖(1 / 2 : ℝ) • Yk ^ 2‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖X‖ ^ 2 / 2 * invk ^ 2 + ‖X‖ * ‖Y‖ * invk ^ 2 + ‖Y‖ ^ 2 / 2 * invk ^ 2 := by gcongr
      _ = (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * invk ^ 2 := by ring
  have hAk_eq : Ak = (NormedSpace.exp Xk * NormedSpace.exp Yk) *
      (NormedSpace.exp ((-1 : ℝ) • Xk) * NormedSpace.exp ((-1 : ℝ) • Yk)) := by
    simp only [Ak, neg_one_smul, mul_assoc]
  have h_id_comm : (2 : ℝ) • P2 - P1 * P1 = (invk ^ 2) • K := by
    have h2x : (2 : ℝ) • ((1 / 2 : ℝ) • Xk ^ 2) = Xk ^ 2 := by rw [smul_smul]; norm_num
    have h2y : (2 : ℝ) • ((1 / 2 : ℝ) • Yk ^ 2) = Yk ^ 2 := by rw [smul_smul]; norm_num
    have hP2_2 : (2 : ℝ) • P2 = Xk ^ 2 + (2 : ℝ) • (Xk * Yk) + Yk ^ 2 := by
      simp only [P2, smul_add, h2x, h2y]
    have hP1_sq : P1 * P1 = Xk ^ 2 + Xk * Yk + Yk * Xk + Yk ^ 2 := by
      simp only [P1, sq]; noncomm_ring
    rw [hP2_2, hP1_sq, show (2 : ℝ) • (Xk * Yk) = Xk * Yk + Xk * Yk from two_smul ℝ _]
    have h_sub : (Xk ^ 2 + (Xk * Yk + Xk * Yk) + Yk ^ 2) - (Xk ^ 2 + Xk * Yk + Yk * Xk + Yk ^ 2) =
        Xk * Yk - Yk * Xk := by noncomm_ring
    rw [h_sub]
    simp only [Xk, Yk, K, smul_mul_smul_comm, smul_sub, sq]
  have hAk_exp : Ak = 1 + (invk ^ 2) • K +
      (P1 * P2 - P2 * P1 + P2 * P2 + (1 + P1 + P2) * Em + Ep * (1 - P1 + P2 + Em)) := by
    rw [hAk_eq, hEp_eq, hEm_eq]
    have h_mul : (1 + P1 + P2 + Ep) * (1 - P1 + P2 + Em) =
        1 + ((2 : ℝ) • P2 - P1 * P1) +
        (P1 * P2 - P2 * P1 + P2 * P2 + (1 + P1 + P2) * Em + Ep * (1 - P1 + P2 + Em)) := by
      rw [two_smul]
      noncomm_ring
    rw [show (1 : E) + (-1 : ℝ) • (Xk + Yk) + P2 + Em = 1 - P1 + P2 + Em by
      simp only [P1, neg_one_smul]; abel]
    rw [show (1 : E) + (Xk + Yk) + P2 + Ep = 1 + P1 + P2 + Ep by rfl]
    rw [h_mul, h_id_comm]
  set E_comm : E := P1 * P2 - P2 * P1 + P2 * P2 + (1 + P1 + P2) * Em + Ep * (1 - P1 + P2 + Em)
  set RK : E := Bk - (1 + (invk ^ 2) • K)
  have hRK_norm : ‖RK‖ ≤ ‖K‖ ^ 2 * Real.exp ‖K‖ * invk ^ 3 := by
    refine le_trans (norm_exp_sub_one_sub_le ((invk ^ 2) • K)) ?_
    have h_norm : ‖(invk ^ 2) • K‖ = ‖K‖ * invk ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    rw [h_norm, mul_pow]
    have h_e : Real.exp (‖K‖ * invk ^ 2) ≤ Real.exp ‖K‖ := by
      refine Real.exp_le_exp.mpr ?_
      exact mul_le_of_le_one_right (norm_nonneg K) (pow_le_one₀ hinvk_pos.le hinvk_le)
    have h_pow4 : invk ^ 4 ≤ invk ^ 3 := pow_le_pow_of_le_one hinvk_pos.le hinvk_le (by norm_num)
    calc (‖K‖ ^ 2 * (invk ^ 2) ^ 2) * Real.exp (‖K‖ * invk ^ 2)
        ≤ (‖K‖ ^ 2 * invk ^ 4) * Real.exp ‖K‖ := by
          gcongr; exact le_of_eq (by ring)
      _ ≤ (‖K‖ ^ 2 * invk ^ 3) * Real.exp ‖K‖ := by gcongr
      _ = ‖K‖ ^ 2 * Real.exp ‖K‖ * invk ^ 3 := by ring
  have h1Pm_norm : ‖(1 : E) - P1 + P2 + Em‖ ≤ 1 + S_norm := by
    have h_inv1 : invk ≤ 1 := hinvk_le
    have h_inv2 : invk ^ 2 ≤ 1 := pow_le_one₀ hinvk_pos.le hinvk_le
    have h_inv3 : invk ^ 3 ≤ 1 := pow_le_one₀ hinvk_pos.le hinvk_le
    calc ‖(1 : E) - P1 + P2 + Em‖
        ≤ ‖(1 : E)‖ + ‖P1‖ + ‖P2‖ + ‖Em‖ := by
          refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
          refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
          exact norm_sub_le _ _
      _ ≤ 1 + (‖X‖ + ‖Y‖) + (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) + A₁ := by
          rw [norm_one]
          have hP1' : ‖P1‖ ≤ ‖X‖ + ‖Y‖ := by
            simpa using le_trans hP1_norm (mul_le_of_le_one_right (add_nonneg (norm_nonneg X) (norm_nonneg Y)) h_inv1)
          have hP2' : ‖P2‖ ≤ ‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2 := by
            simpa using le_trans hP2_norm (mul_le_of_le_one_right (by positivity) h_inv2)
          have hEm' : ‖Em‖ ≤ A₁ := by
            simpa using le_trans hEm_norm (mul_le_of_le_one_right hA₁ h_inv3)
          linarith
      _ = 1 + S_norm := by simp only [S_norm]; ring
  have h1Pp_norm : ‖(1 : E) + P1 + P2‖ ≤ 1 + S_norm := by
    have h_inv1 : invk ≤ 1 := hinvk_le
    have h_inv2 : invk ^ 2 ≤ 1 := pow_le_one₀ hinvk_pos.le hinvk_le
    calc ‖(1 : E) + P1 + P2‖
        ≤ ‖(1 : E)‖ + ‖P1‖ + ‖P2‖ := le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 + (‖X‖ + ‖Y‖) + (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) := by
          rw [norm_one]
          have hP1' : ‖P1‖ ≤ ‖X‖ + ‖Y‖ := by
            simpa using le_trans hP1_norm (mul_le_of_le_one_right (add_nonneg (norm_nonneg X) (norm_nonneg Y)) h_inv1)
          have hP2' : ‖P2‖ ≤ ‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2 := by
            simpa using le_trans hP2_norm (mul_le_of_le_one_right (by positivity) h_inv2)
          linarith
      _ ≤ 1 + S_norm := by simp only [S_norm]; linarith [hA₁]
  have hE_comm_norm : ‖E_comm‖ ≤
      ((‖X‖ + ‖Y‖) * (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * 2 +
       (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) ^ 2 +
       (1 + S_norm) * A₁ + A₁ * (1 + S_norm)) * invk ^ 3 := by
    have h_inv4 : invk ^ 4 ≤ invk ^ 3 := pow_le_pow_of_le_one hinvk_pos.le hinvk_le (by norm_num)
    have hP1P2 : ‖P1 * P2‖ ≤ (‖X‖ + ‖Y‖) * (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * invk ^ 3 := by
      refine le_trans (norm_mul_le _ _) ?_
      calc ‖P1‖ * ‖P2‖ ≤ ((‖X‖ + ‖Y‖) * invk) * ((‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * invk ^ 2) :=
            mul_le_mul hP1_norm hP2_norm (norm_nonneg _) (by positivity)
        _ = (‖X‖ + ‖Y‖) * (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * invk ^ 3 := by ring
    have hP2P1 : ‖P2 * P1‖ ≤ (‖X‖ + ‖Y‖) * (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * invk ^ 3 := by
      refine le_trans (norm_mul_le _ _) ?_
      calc ‖P2‖ * ‖P1‖ ≤ ((‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * invk ^ 2) * ((‖X‖ + ‖Y‖) * invk) :=
            mul_le_mul hP2_norm hP1_norm (norm_nonneg _) (by positivity)
        _ = (‖X‖ + ‖Y‖) * (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * invk ^ 3 := by ring
    have hP2P2 : ‖P2 * P2‖ ≤ (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) ^ 2 * invk ^ 3 := by
      refine le_trans (norm_mul_le _ _) ?_
      calc ‖P2‖ * ‖P2‖ ≤ ((‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * invk ^ 2) *
            ((‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * invk ^ 2) :=
            mul_le_mul hP2_norm hP2_norm (norm_nonneg _) (by positivity)
        _ = (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) ^ 2 * invk ^ 4 := by ring
        _ ≤ (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) ^ 2 * invk ^ 3 := by gcongr
    calc ‖E_comm‖
        ≤ ‖P1 * P2 - P2 * P1‖ + ‖P2 * P2‖ + ‖(1 + P1 + P2) * Em‖ + ‖Ep * (1 - P1 + P2 + Em)‖ := by
          simp only [E_comm]
          refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
          refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
          exact norm_add_le _ _
      _ ≤ (‖P1 * P2‖ + ‖P2 * P1‖) + ‖P2 * P2‖ + ‖1 + P1 + P2‖ * ‖Em‖ +
            ‖Ep‖ * ‖1 - P1 + P2 + Em‖ := by
          gcongr
          · exact norm_sub_le _ _
          · exact norm_mul_le _ _
          · exact norm_mul_le _ _
      _ ≤ ((‖X‖ + ‖Y‖) * (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * invk ^ 3 +
            (‖X‖ + ‖Y‖) * (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * invk ^ 3) +
            (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) ^ 2 * invk ^ 3 +
            (1 + S_norm) * (A₁ * invk ^ 3) + (A₁ * invk ^ 3) * (1 + S_norm) := by
          gcongr
      _ = ((‖X‖ + ‖Y‖) * (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * 2 +
            (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) ^ 2 +
            (1 + S_norm) * A₁ + A₁ * (1 + S_norm)) * invk ^ 3 := by ring
  have h_diff_le : ‖Ak - Bk‖ ≤ C_err * invk ^ 3 := by
    have h_eq : Ak - Bk = E_comm - RK := by
      rw [hAk_exp]; simp only [RK]; abel
    rw [h_eq]
    refine le_trans (norm_sub_le _ _) ?_
    refine le_trans (add_le_add hE_comm_norm hRK_norm) ?_
    simp only [C_err]; exact le_of_eq (by ring)
  set M : ℝ := Real.exp (M_exp * invk ^ 2)
  have hM_ge : 1 ≤ M := Real.one_le_exp (by positivity)
  have hAk_norm : ‖Ak‖ ≤ M := by
    rw [hAk_exp]
    have h1 : ‖(1 : E) + (invk ^ 2) • K + E_comm‖ ≤ 1 + (‖K‖ + C_err) * invk ^ 2 := by
      have h_inv3 : invk ^ 3 ≤ invk ^ 2 := by
        calc invk ^ 3 = invk ^ 2 * invk := by ring
          _ ≤ invk ^ 2 * 1 := mul_le_mul_of_nonneg_left hinvk_le (by positivity)
          _ = invk ^ 2 := mul_one _
      calc ‖(1 : E) + (invk ^ 2) • K + E_comm‖
          ≤ ‖(1 : E)‖ + ‖(invk ^ 2) • K‖ + ‖E_comm‖ :=
            le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 1 + ‖K‖ * invk ^ 2 + C_err * invk ^ 2 := by
            rw [norm_one, norm_smul, Real.norm_of_nonneg (by positivity)]
            have hK1 : invk ^ 2 * ‖K‖ ≤ ‖K‖ * invk ^ 2 := le_of_eq (mul_comm _ _)
            have h_ce : ((‖X‖ + ‖Y‖) * (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) * 2 +
                  (‖X‖ ^ 2 / 2 + ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 / 2) ^ 2 +
                  (1 + S_norm) * A₁ + A₁ * (1 + S_norm)) ≤ C_err := by
              simp only [C_err]
              linarith [mul_nonneg (sq_nonneg ‖K‖) (Real.exp_pos ‖K‖).le]
            have hE1 : ‖E_comm‖ ≤ C_err * invk ^ 2 := by
              refine le_trans hE_comm_norm ?_
              calc _ ≤ C_err * invk ^ 3 := mul_le_mul_of_nonneg_right h_ce (by positivity)
                _ ≤ C_err * invk ^ 2 := mul_le_mul_of_nonneg_left h_inv3 hC_err
            linarith
        _ = 1 + (‖K‖ + C_err) * invk ^ 2 := by ring
    rw [add_comm 1 ((‖K‖ + C_err) * invk ^ 2)] at h1
    exact le_trans h1 (Real.add_one_le_exp _)
  have hBk_norm : ‖Bk‖ ≤ M := by
    refine le_trans (norm_exp_le _) (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc invk ^ 2 * ‖K‖ ≤ invk ^ 2 * M_exp := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simp only [M_exp]; linarith
      _ = M_exp * invk ^ 2 := by ring
  have hM_pow : M ^ (k ^ 2 - 1) ≤ Real.exp M_exp := by
    have h1 : M ^ (k ^ 2 - 1) ≤ M ^ (k ^ 2) := pow_le_pow_right₀ hM_ge (Nat.sub_le (k ^ 2) 1)
    have h2 : M ^ (k ^ 2) = Real.exp M_exp := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      simp only [invk]
      field_simp [hk_pos.ne']
    exact h2 ▸ h1
  have h_ak_eq : NormedSpace.exp Xk * NormedSpace.exp Yk *
      NormedSpace.exp (-invk • X) * NormedSpace.exp (-invk • Y) = Ak := by
    simp only [Ak, Xk, Yk, neg_smul]
  rw [dist_eq_norm, ← hBk_pow, h_ak_eq]
  calc ‖Ak ^ (k ^ 2) - Bk ^ (k ^ 2)‖
      ≤ ((k ^ 2 : ℕ) : ℝ) * M ^ (k ^ 2 - 1) * ‖Ak - Bk‖ :=
        norm_pow_sub_pow_le hAk_norm hBk_norm (k ^ 2)
    _ ≤ ((k : ℝ) ^ 2) * Real.exp M_exp * (C_err * invk ^ 3) := by
        rw [Nat.cast_pow]
        gcongr
    _ = Real.exp M_exp * C_err / k := by
        simp only [invk]
        field_simp [hk_pos.ne']
    _ < ε := by
        rw [div_lt_iff₀ hk_pos]
        have hlt : Real.exp M_exp * C_err / ε < k := lt_of_lt_of_le hN hkN
        rw [div_lt_iff₀ hε] at hlt
        linarith

end NormedAlgebraEstimates

section MatrixLieGroup

attribute [local instance] LieRing.ofAssociativeRing

/-- The matrix exponential `NormedSpace.exp X` as a unit in `GL_n(ℝ) = (Matrix (Fin n) (Fin n) ℝ)ˣ`. -/
noncomputable def expUnit {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix (Fin n) (Fin n) ℝ)ˣ :=
  (Matrix.isUnit_exp X).unit

@[simp]
lemma expUnit_coe {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    ((expUnit X : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp X :=
  rfl

@[simp]
lemma expUnit_coe_inv {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (((expUnit X)⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (-X) := by
  have h1 : (((expUnit X)⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) *
      NormedSpace.exp X = 1 := by
    simpa [expUnit_coe] using (expUnit X).inv_mul
  have h2 : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← Matrix.exp_add_of_commute X (-X) (Commute.neg_right rfl), add_neg_cancel,
      NormedSpace.exp_zero]
  calc (((expUnit X)⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ)
      = (((expUnit X)⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) *
          (NormedSpace.exp X * NormedSpace.exp (-X)) := by rw [h2, mul_one]
    _ = ((((expUnit X)⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) *
          NormedSpace.exp X) * NormedSpace.exp (-X) := (mul_assoc _ _ _).symm
    _ = NormedSpace.exp (-X) := by rw [h1, one_mul]

lemma expUnit_zero {n : ℕ} : (expUnit (0 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
  ext1; simp [NormedSpace.exp_zero]

lemma expUnit_zsmul {n : ℕ} (m : ℤ) (X : Matrix (Fin n) (Fin n) ℝ) :
    expUnit (m • X) = (expUnit X) ^ m := by
  induction m using Int.induction_on with
  | zero => simp [expUnit_zero]
  | succ k ih =>
    ext1
    rw [add_smul, one_smul, zpow_add, zpow_one, Units.val_mul, expUnit_coe,
      ← congrArg Units.val ih, expUnit_coe]
    exact Matrix.exp_add_of_commute _ _ ((Commute.refl X).smul_left (k : ℤ))
  | pred k ih =>
    ext1
    rw [sub_smul, one_smul, zpow_sub, zpow_one, Units.val_mul, expUnit_coe,
      ← congrArg Units.val ih, expUnit_coe, expUnit_coe_inv]
    exact Matrix.exp_add_of_commute _ _ ((Commute.neg_right (Commute.refl X)).smul_left (-k : ℤ))

private lemma linfty_id_continuous (m : ℕ) :
    @Continuous (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      instTopologicalSpaceMatrix
      (Matrix.linftyOpNormedRing (α := ℝ) (n := Fin (m + 1))).toUniformSpace.toTopologicalSpace
      id := by
  let : NormedRing (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := Matrix.linftyOpNormedRing
  rw [continuous_iff_continuousAt]
  intro X₀
  change Tendsto id (@nhds _ instTopologicalSpaceMatrix X₀)
    (@nhds _ (Matrix.linftyOpNormedRing (α := ℝ) (n := Fin (m + 1))).toUniformSpace.toTopologicalSpace X₀)
  rw [Metric.tendsto_nhds (α := Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (β := Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)]
  intro ε hε
  have hm1 : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have h_ev : ∀ᶠ X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ in
      @nhds (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) instTopologicalSpaceMatrix X₀,
      ∀ i j : Fin (m + 1), |X i j - X₀ i j| < ε / (m + 1 : ℕ) := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    have h_ij : Tendsto (fun X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => X i j)
        (@nhds _ instTopologicalSpaceMatrix X₀) (𝓝 (X₀ i j)) :=
      ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto
    exact (Metric.tendsto_nhds.mp h_ij) (ε / (m + 1 : ℕ)) (div_pos hε hm1)
  filter_upwards [h_ev] with X hX
  change dist X X₀ < ε
  rw [dist_eq_norm, Matrix.linfty_opNorm_def]
  have h_sup_lt : (Finset.univ.sup fun i : Fin (m + 1) => ∑ j : Fin (m + 1), ‖(X - X₀) i j‖₊) <
      ⟨ε, hε.le⟩ := by
    rw [Finset.sup_lt_iff (show (⊥ : NNReal) < ⟨ε, hε.le⟩ from hε)]
    intro i _
    have h_sum : (∑ j : Fin (m + 1), ‖(X - X₀) i j‖₊ : ℝ) < ε := by
      push_cast
      calc ∑ j : Fin (m + 1), |(X - X₀) i j|
          < ∑ _j : Fin (m + 1), (ε / (m + 1 : ℕ)) := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
            simpa [Matrix.sub_apply] using hX i j
        _ = ε := by simp [Finset.sum_const, nsmul_eq_mul]; exact mul_div_cancel₀ ε (by positivity)
    exact_mod_cast h_sum
  exact_mod_cast h_sup_lt

lemma continuous_expUnit {n : ℕ} :
    Continuous (expUnit : Matrix (Fin n) (Fin n) ℝ → (Matrix (Fin n) (Fin n) ℝ)ˣ) := by
  rw [Units.continuous_iff]
  simp only [expUnit_coe_inv]
  cases n with
  | zero =>
    exact ⟨continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  | succ m =>
    have h_exp : Continuous (NormedSpace.exp : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ →
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
      let : NormedRing (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := Matrix.linftyOpNormedRing
      let : NormedAlgebra ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := Matrix.linftyOpNormedAlgebra
      let : NormedAlgebra ℚ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := Matrix.linftyOpNormedAlgebra
      let τ := (Matrix.linftyOpNormedRing (α := ℝ) (n := Fin (m + 1))).toUniformSpace.toTopologicalSpace
      have h1 : @Continuous (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) τ instTopologicalSpaceMatrix id :=
        LinearMap.continuous_of_finiteDimensional
          (LinearMap.id : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ →ₗ[ℝ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      have h2 : @Continuous (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) τ τ NormedSpace.exp :=
        NormedSpace.exp_continuous
      exact h1.comp (h2.comp (linfty_id_continuous m))
    exact ⟨h_exp, h_exp.comp continuous_neg⟩

/-- **Trotter product formula** for `n × n` real matrices:
`(exp (X / k) * exp (Y / k)) ^ k → exp (X + Y)` as `k → ∞`. -/
theorem trotter_product {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun k : ℕ =>
      (NormedSpace.exp ((k : ℝ)⁻¹ • X) * NormedSpace.exp ((k : ℝ)⁻¹ • Y)) ^ k)
      atTop (𝓝 (NormedSpace.exp (X + Y))) := by
  cases n with
  | zero =>
    have h_eq : (fun k : ℕ =>
        (NormedSpace.exp ((k : ℝ)⁻¹ • X) * NormedSpace.exp ((k : ℝ)⁻¹ • Y)) ^ k) =
        fun _ => NormedSpace.exp (X + Y) :=
      funext fun _ => Subsingleton.elim _ _
    rw [h_eq]
    exact tendsto_const_nhds
  | succ m =>
    have h_trot :=
      let : NormedRing (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := Matrix.linftyOpNormedRing
      let : NormedAlgebra ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := Matrix.linftyOpNormedAlgebra
      let : NormedAlgebra ℚ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := Matrix.linftyOpNormedAlgebra
      trotter_product_normed X Y
    have h_cont : Continuous (@id (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) := by
      let : NormedRing (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := Matrix.linftyOpNormedRing
      let : NormedAlgebra ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := Matrix.linftyOpNormedAlgebra
      exact LinearMap.continuous_of_finiteDimensional (LinearMap.id : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ →ₗ[ℝ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    exact h_cont.continuousAt.tendsto.comp h_trot

/-- **Commutator formula** for `n × n` real matrices:
`(exp (X / k) * exp (Y / k) * exp (-X / k) * exp (-Y / k)) ^ (k^2) → exp (X * Y - Y * X)`
as `k → ∞`. -/
theorem commutator_product {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun k : ℕ =>
      (NormedSpace.exp ((k : ℝ)⁻¹ • X) * NormedSpace.exp ((k : ℝ)⁻¹ • Y) *
       NormedSpace.exp (-(k : ℝ)⁻¹ • X) * NormedSpace.exp (-(k : ℝ)⁻¹ • Y)) ^ (k ^ 2))
      atTop (𝓝 (NormedSpace.exp (X * Y - Y * X))) := by
  cases n with
  | zero =>
    have h_eq : (fun k : ℕ =>
        (NormedSpace.exp ((k : ℝ)⁻¹ • X) * NormedSpace.exp ((k : ℝ)⁻¹ • Y) *
         NormedSpace.exp (-(k : ℝ)⁻¹ • X) * NormedSpace.exp (-(k : ℝ)⁻¹ • Y)) ^ (k ^ 2)) =
        fun _ => NormedSpace.exp (X * Y - Y * X) :=
      funext fun _ => Subsingleton.elim _ _
    rw [h_eq]
    exact tendsto_const_nhds
  | succ m =>
    have h_comm :=
      let : NormedRing (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := Matrix.linftyOpNormedRing
      let : NormedAlgebra ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := Matrix.linftyOpNormedAlgebra
      let : NormedAlgebra ℚ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := Matrix.linftyOpNormedAlgebra
      commutator_product_normed X Y
    have h_cont : Continuous (@id (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) := by
      let : NormedRing (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := Matrix.linftyOpNormedRing
      let : NormedAlgebra ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := Matrix.linftyOpNormedAlgebra
      exact LinearMap.continuous_of_finiteDimensional (LinearMap.id : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ →ₗ[ℝ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    exact h_cont.continuousAt.tendsto.comp h_comm

/-- The Lie algebra of a subgroup `H` of `GL_n(ℝ)`:
`lieAlg H = {X ∈ M_n(ℝ) | ∀ t : ℝ, exp (t • X) ∈ H}`. -/
def lieAlg {n : ℕ} (H : Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∀ t : ℝ, expUnit (t • X) ∈ H}

private lemma expUnit_tendsto_of_tendsto {n : ℕ} {α : Type*} {l : Filter α}
    {f : α → Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hf : Tendsto f l (𝓝 X)) :
    Tendsto (fun a => expUnit (f a)) l (𝓝 (expUnit X)) :=
  continuous_expUnit.continuousAt.tendsto.comp hf

private lemma units_tendsto_iff {R : Type*} [Monoid R] [TopologicalSpace R]
    {α : Type*} {l : Filter α} {f : α → Rˣ} {u : Rˣ} :
    Tendsto f l (𝓝 u) ↔
      Tendsto (fun a => (f a : R)) l (𝓝 (u : R)) ∧
        Tendsto (fun a => (((f a)⁻¹ : Rˣ) : R)) l (𝓝 ((u⁻¹ : Rˣ) : R)) := by
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff, Prod.tendsto_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, MulOpposite.continuous_unop.continuousAt.tendsto.comp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, MulOpposite.continuous_op.continuousAt.tendsto.comp h2⟩

/-- If `H` is a closed subgroup of `GL_n(ℝ)`, then `lieAlg H` is a real Lie subalgebra
of `M_n(ℝ)`. -/
noncomputable def lieSubalgebra {n : ℕ} (H : Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hH : IsClosed (H : Set (Matrix (Fin n) (Fin n) ℝ)ˣ)) :
    LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := lieAlg H
  zero_mem' := fun t => by simp [expUnit_zero, H.one_mem]
  add_mem' := by
    intro X Y hX hY t
    have h_trot := trotter_product (t • X) (t • Y)
    have h_inv_trot := trotter_product (-(t • Y)) (-(t • X))
    have h_tendsto : Tendsto (fun k : ℕ =>
        (expUnit (((k : ℝ)⁻¹ * t) • X) * expUnit (((k : ℝ)⁻¹ * t) • Y)) ^ k)
        atTop (𝓝 (expUnit (t • (X + Y)))) := by
      rw [units_tendsto_iff]
      constructor
      · simp only [Units.val_pow_eq_pow_val, Units.val_mul, expUnit_coe, smul_add]
        simpa [smul_smul] using h_trot
      · simp only [← inv_pow, mul_inv_rev, Units.val_pow_eq_pow_val, Units.val_mul,
          expUnit_coe_inv, smul_add, neg_add]
        rw [add_comm (-(t • X)) (-(t • Y))]
        simpa [smul_smul, neg_smul] using h_inv_trot
    refine hH.mem_of_tendsto h_tendsto (Eventually.of_forall fun k => ?_)
    exact H.pow_mem (H.mul_mem (hX _) (hY _)) k
  smul_mem' := by
    intro c X hX t
    simpa [smul_smul] using hX (t * c)
  lie_mem' := by
    intro X Y hX hY t
    change expUnit (t • (X * Y - Y * X)) ∈ H
    have h_comm : ∀ (A B : Matrix (Fin n) (Fin n) ℝ),
        (∀ r : ℝ, expUnit (r • A) ∈ H) → (∀ r : ℝ, expUnit (r • B) ∈ H) →
        ∀ s : ℝ, 0 ≤ s → expUnit (s • (A * B - B * A)) ∈ H := by
      intro A B hA hB s hs
      set r : ℝ := Real.sqrt s
      have hr : r * r = s := Real.mul_self_sqrt hs
      have h_pos := commutator_product (r • A) (r • B)
      have h_neg := commutator_product (r • B) (r • A)
      have h_tendsto : Tendsto (fun k : ℕ =>
          (expUnit (((k : ℝ)⁻¹ * r) • A) * expUnit (((k : ℝ)⁻¹ * r) • B) *
           expUnit (-((k : ℝ)⁻¹ * r) • A) * expUnit (-((k : ℝ)⁻¹ * r) • B)) ^ (k ^ 2))
          atTop (𝓝 (expUnit (s • (A * B - B * A)))) := by
        rw [units_tendsto_iff]
        constructor
        · simp only [Units.val_pow_eq_pow_val, Units.val_mul, expUnit_coe]
          have h_lhs : (r • A) * (r • B) - (r • B) * (r • A) = s • (A * B - B * A) := by
            rw [smul_mul_smul_comm r A r B, smul_mul_smul_comm r B r A, hr, ← smul_sub]
          rw [← h_lhs]
          simpa [smul_smul, neg_smul] using h_pos
        · simp only [← inv_pow, mul_inv_rev, Units.val_pow_eq_pow_val, Units.val_mul,
            expUnit_coe_inv]
          have h_lhs : -(s • (A * B - B * A)) = (r • B) * (r • A) - (r • A) * (r • B) := by
            simp only [smul_mul_smul_comm, hr, smul_sub]; abel
          rw [h_lhs]
          simpa [smul_smul, neg_smul, mul_assoc] using h_neg
      refine hH.mem_of_tendsto h_tendsto (Eventually.of_forall fun k => ?_)
      exact H.pow_mem (H.mul_mem (H.mul_mem (H.mul_mem (hA _) (hB _)) (hA _)) (hB _)) (k ^ 2)
    by_cases ht : 0 ≤ t
    · exact h_comm X Y hX hY t ht
    · have ht' : 0 ≤ -t := by linarith
      have h_eq : t • (X * Y - Y * X) = (-t) • (Y * X - X * Y) := by
        simp only [neg_smul, smul_sub]; abel
      rw [h_eq]
      exact h_comm Y X hY hX (-t) ht'

/-- **Cartan's closed subgroup theorem**: for any closed subgroup `H` of `GL_n(ℝ)`,
the exponential map `expUnit` maps an open neighborhood `U` of `0` in `lieSubalgebra H hH`
homeomorphically onto an open neighborhood `V` of `1` in `H`. -/
theorem closed_subgroup_theorem {n : ℕ} (H : Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hH : IsClosed (H : Set (Matrix (Fin n) (Fin n) ℝ)ˣ)) :
    ∃ (U : Set (lieSubalgebra H hH)) (V : Set H),
      IsOpen U ∧ (0 : lieSubalgebra H hH) ∈ U ∧ IsOpen V ∧ (1 : H) ∈ V ∧
      ∃ e : U ≃ₜ V, ∀ X : U,
        ((e X : H) : (Matrix (Fin n) (Fin n) ℝ)ˣ) =
          expUnit ((X : lieSubalgebra H hH) : Matrix (Fin n) (Fin n) ℝ) := by
  cases n with
  | zero =>
    refine ⟨Set.univ, Set.univ, isOpen_univ, Set.mem_univ _, isOpen_univ, Set.mem_univ _,
      ⟨⟨fun _ => ⟨1, Set.mem_univ _⟩, fun _ => ⟨0, Set.mem_univ _⟩,
        fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
       continuous_of_discreteTopology, continuous_of_discreteTopology⟩,
      fun _ => Subsingleton.elim _ _⟩
  | succ m =>
    let E := Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
    let : NormedRing E := Matrix.linftyOpNormedRing
    let : NormedAlgebra ℝ E := Matrix.linftyOpNormedAlgebra
    let : NormedAlgebra ℚ E := Matrix.linftyOpNormedAlgebra
    -- Bridge between linftyOp topology and the standard Pi topology on E
    have h_id_to_pi : @Continuous E E
        (Matrix.linftyOpNormedRing (α := ℝ) (n := Fin (m + 1))).toUniformSpace.toTopologicalSpace
        instTopologicalSpaceMatrix id :=
      LinearMap.continuous_of_finiteDimensional (LinearMap.id : E →ₗ[ℝ] E)
    have h_pi_to_id : @Continuous E E instTopologicalSpaceMatrix
        (Matrix.linftyOpNormedRing (α := ℝ) (n := Fin (m + 1))).toUniformSpace.toTopologicalSpace id :=
      linfty_id_continuous m
    -- Use linftyOp topology uniformly for the Inverse Function Theorem block
    let : TopologicalSpace E :=
      (Matrix.linftyOpNormedRing (α := ℝ) (n := Fin (m + 1))).toUniformSpace.toTopologicalSpace
    -- Choose complement 𝔭 of 𝔤 = lieSubalgebra H hH in E
    let 𝔤 : Submodule ℝ E := (lieSubalgebra H hH).toSubmodule
    obtain ⟨𝔭, h_compl⟩ := Submodule.exists_isCompl 𝔤
    let ψ₀ := Submodule.prodEquivOfIsCompl 𝔤 𝔭 h_compl
    let ψ : (↥𝔤 × ↥𝔭) ≃L[ℝ] E :=
      ContinuousLinearEquiv.mk ψ₀
        (LinearMap.continuous_of_finiteDimensional ψ₀.toLinearMap)
        (LinearMap.continuous_of_finiteDimensional ψ₀.symm.toLinearMap)
    let Φ : 𝔤 × 𝔭 → E := fun p => NormedSpace.exp (p.1 : E) * NormedSpace.exp (p.2 : E)
    have hΦ_deriv : HasStrictFDerivAt Φ ψ.toContinuousLinearMap (0, 0) := by
      have h1 : HasStrictFDerivAt (fun p : 𝔤 × 𝔭 => NormedSpace.exp (p.1 : E))
          ((1 : E →L[ℝ] E).comp (𝔤.subtypeL.comp (ContinuousLinearMap.fst ℝ 𝔤 𝔭))) (0, 0) :=
        (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := E)).comp (0, 0)
          (𝔤.subtypeL.comp (ContinuousLinearMap.fst ℝ 𝔤 𝔭)).hasStrictFDerivAt
      have h2 : HasStrictFDerivAt (fun p : 𝔤 × 𝔭 => NormedSpace.exp (p.2 : E))
          ((1 : E →L[ℝ] E).comp (𝔭.subtypeL.comp (ContinuousLinearMap.snd ℝ 𝔤 𝔭))) (0, 0) :=
        (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := E)).comp (0, 0)
          (𝔭.subtypeL.comp (ContinuousLinearMap.snd ℝ 𝔤 𝔭)).hasStrictFDerivAt
      have h_mul := HasStrictFDerivAt.mul' h1 h2
      have h_eq_d :
          (NormedSpace.exp (((0, 0) : 𝔤 × 𝔭).1 : E) •
            ((1 : E →L[ℝ] E).comp (𝔭.subtypeL.comp (ContinuousLinearMap.snd ℝ 𝔤 𝔭))) +
           MulOpposite.op (NormedSpace.exp (((0, 0) : 𝔤 × 𝔭).2 : E)) •
            ((1 : E →L[ℝ] E).comp (𝔤.subtypeL.comp (ContinuousLinearMap.fst ℝ 𝔤 𝔭)))) =
          ψ.toContinuousLinearMap := by
        apply ContinuousLinearMap.ext
        intro p
        simp [ψ, ψ₀, NormedSpace.exp_zero]
        exact add_comm _ _
      exact h_eq_d ▸ h_mul
    let e₀ := hΦ_deriv.toOpenPartialHomeomorph Φ
    have h1_target : (1 : E) ∈ e₀.target := by
      simpa [e₀, Φ, NormedSpace.exp_zero] using hΦ_deriv.image_mem_toOpenPartialHomeomorph_target
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp e₀.open_target 1 h1_target
    -- Key Cartan lemma: no sequence h_k ∈ H with h_k → 1 has nontrivial 𝔭-component Y_k ≠ 0
    have h_cartan_ball : ∃ r : ℝ, 0 < r ∧ ball (1 : E) r ⊆ e₀.target ∧
        ∀ h ∈ H, ((h : E) ∈ ball (1 : E) r) → (e₀.symm (h : E)).2 = 0 := by
      by_contra h_neg
      push Not at h_neg
      have h_seq : ∀ k : ℕ, ∃ h : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ,
          h ∈ H ∧ ((h : E) ∈ ball (1 : E) (min r₀ (1 / (k + 1 : ℝ)))) ∧
          (e₀.symm (h : E)).2 ≠ 0 := by
        intro k
        have hk_pos : 0 < min r₀ (1 / (k + 1 : ℝ)) := lt_min hr₀_pos (by positivity)
        have h_sub : ball (1 : E) (min r₀ (1 / (k + 1 : ℝ))) ⊆ e₀.target :=
          (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub
        exact h_neg (min r₀ (1 / (k + 1 : ℝ))) hk_pos h_sub
      choose h_seq hh_mem hh_ball hY_ne using h_seq
      let X_seq : ℕ → 𝔤 := fun k => (e₀.symm (h_seq k : E)).1
      let Y_seq : ℕ → 𝔭 := fun k => (e₀.symm (h_seq k : E)).2
      have hh_tendsto : Tendsto (fun k => (h_seq k : E)) atTop
          (@nhds E (Matrix.linftyOpNormedRing (α := ℝ) (n := Fin (m + 1))).toUniformSpace.toTopologicalSpace 1) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun k hk => ?_⟩
        have h1 : dist (h_seq k : E) 1 < min r₀ (1 / (k + 1 : ℝ)) := hh_ball k
        have h2 : (1 / (k + 1 : ℝ)) ≤ 1 / (N + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
        exact lt_of_lt_of_le (lt_of_lt_of_le h1 (min_le_right _ _)) (le_trans h2 hN.le)
      have h_symm_tendsto : Tendsto (fun k => e₀.symm (h_seq k : E)) atTop (𝓝 (0, 0)) := by
        have h_at := (e₀.continuousAt_symm h1_target).tendsto
        have h_e0 : e₀ (0, 0) = (1 : E) := by
          rw [show (e₀ : 𝔤 × 𝔭 → E) = Φ from hΦ_deriv.toOpenPartialHomeomorph_coe]
          simp [Φ, NormedSpace.exp_zero]
        have h_eq : e₀.symm (1 : E) = (0, 0) := by
          rw [← h_e0]
          exact e₀.left_inv hΦ_deriv.mem_toOpenPartialHomeomorph_source
        rw [← h_eq]
        exact h_at.comp hh_tendsto
      have hY_tendsto : Tendsto Y_seq atTop (𝓝 (0 : 𝔭)) :=
        continuous_snd.continuousAt.tendsto.comp h_symm_tendsto
      -- expUnit (Y_seq k) ∈ H for all k
      have h_expY_mem : ∀ k : ℕ, expUnit ((Y_seq k : 𝔭) : E) ∈ H := by
        intro k
        have hk_target : (h_seq k : E) ∈ e₀.target :=
          hr₀_sub (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp (hh_ball k)) (min_le_left _ _)))
        have h_right : Φ (e₀.symm (h_seq k : E)) = (h_seq k : E) := e₀.right_inv hk_target
        have h_X_mem : expUnit (-((X_seq k : 𝔤) : E)) ∈ H := by
          have := (X_seq k).2 (-1)
          simpa using this
        have h_eq_unit : expUnit ((Y_seq k : 𝔭) : E) =
            expUnit (-((X_seq k : 𝔤) : E)) * h_seq k := by
          ext1
          simp only [Units.val_mul, expUnit_coe]
          have h_inv_x : NormedSpace.exp (-((X_seq k : 𝔤) : E)) * NormedSpace.exp ((X_seq k : 𝔤) : E) = 1 := by
            rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
              NormedSpace.exp_zero]
          calc NormedSpace.exp ((Y_seq k : 𝔭) : E)
              = 1 * NormedSpace.exp ((Y_seq k : 𝔭) : E) := (one_mul _).symm
            _ = (NormedSpace.exp (-((X_seq k : 𝔤) : E)) * NormedSpace.exp ((X_seq k : 𝔤) : E)) *
                  NormedSpace.exp ((Y_seq k : 𝔭) : E) := by rw [h_inv_x]
            _ = NormedSpace.exp (-((X_seq k : 𝔤) : E)) *
                  (NormedSpace.exp ((X_seq k : 𝔤) : E) * NormedSpace.exp ((Y_seq k : 𝔭) : E)) :=
                mul_assoc _ _ _
            _ = NormedSpace.exp (-((X_seq k : 𝔤) : E)) * (h_seq k : E) := by
                rw [← h_right]
        rw [h_eq_unit]
        exact H.mul_mem h_X_mem (hh_mem k)
      -- Normalize Y_seq k to the unit sphere in 𝔭
      let Z_seq : ℕ → 𝔭 := fun k => (‖Y_seq k‖⁻¹ : ℝ) • Y_seq k
      have hZ_sphere : ∀ k : ℕ, Z_seq k ∈ Metric.sphere (0 : 𝔭) 1 := by
        intro k
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hY_ne k))]
      have h_comp : IsCompact (Metric.sphere (0 : 𝔭) 1) := isCompact_sphere 0 1
      let : FirstCountableTopology ↥𝔭 := UniformSpace.firstCountableTopology _
      obtain ⟨Z, hZ_mem, φ, hφ_mono, hZ_tendsto⟩ := h_comp.tendsto_subseq hZ_sphere
      -- Show (Z : E) ∈ 𝔤
      have hZ_in_g : (Z : E) ∈ 𝔤 := by
        intro t
        let m_seq : ℕ → ℤ := fun k => ⌊t / ‖Y_seq (φ k)‖⌋
        have hY_sub_tendsto : Tendsto (fun k => ‖Y_seq (φ k)‖) atTop (𝓝 0) := by
          rw [← norm_zero (E := ↥𝔭)]
          exact (continuous_norm.continuousAt.tendsto.comp hY_tendsto).comp hφ_mono.tendsto_atTop
        have h_coeff : Tendsto (fun k => (m_seq k : ℝ) * ‖Y_seq (φ k)‖) atTop (𝓝 t) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hY_sub_tendsto ε hε
          refine ⟨K, fun k hk => ?_⟩
          have hY_pos : 0 < ‖Y_seq (φ k)‖ := norm_pos_iff.mpr (hY_ne (φ k))
          have h_dist : ‖Y_seq (φ k)‖ < ε := by simpa [Real.dist_eq, abs_of_nonneg hY_pos.le] using hK k hk
          have h_fl1 : (m_seq k : ℝ) ≤ t / ‖Y_seq (φ k)‖ := Int.floor_le _
          have h_fl2 : t / ‖Y_seq (φ k)‖ < (m_seq k : ℝ) + 1 := Int.lt_floor_add_one _
          have h_le1 : (m_seq k : ℝ) * ‖Y_seq (φ k)‖ ≤ t := (le_div_iff₀ hY_pos).mp h_fl1
          have h_lt2 : t < (m_seq k : ℝ) * ‖Y_seq (φ k)‖ + ‖Y_seq (φ k)‖ := by
            have := (div_lt_iff₀ hY_pos).mp h_fl2
            linarith
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h_le1), neg_sub]
          linarith
        have h_smul_tendsto : Tendsto (fun k => (m_seq k : ℤ) • (Y_seq (φ k) : E)) atTop
            (𝓝 (t • (Z : E))) := by
          have h_eq : (fun k => (m_seq k : ℤ) • ((Y_seq (φ k) : 𝔭) : E)) =
              fun k => ((m_seq k : ℝ) * ‖Y_seq (φ k)‖) • ((Z_seq (φ k) : 𝔭) : E) := by
            ext k i j
            have hY_ne0 : ‖Y_seq (φ k)‖ ≠ 0 := norm_ne_zero_iff.mpr (hY_ne (φ k))
            simp only [Z_seq, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_assoc, mul_inv_cancel₀ hY_ne0,
              mul_one, Submodule.coe_smul]
          rw [h_eq]
          have hZ_E : Tendsto (fun k => ((Z_seq (φ k) : 𝔭) : E)) atTop (𝓝 ((Z : 𝔭) : E)) :=
            (𝔭.subtypeL.continuous.continuousAt.tendsto.comp hZ_tendsto)
          have h_pi := h_id_to_pi.continuousAt.tendsto.comp (h_coeff.smul hZ_E)
          exact h_pi
        have h_unit_tendsto : Tendsto (fun k => expUnit ((m_seq k : ℤ) • ((Y_seq (φ k) : 𝔭) : E)))
            atTop (𝓝 (expUnit (t • (Z : E)))) :=
          expUnit_tendsto_of_tendsto h_smul_tendsto
        refine hH.mem_of_tendsto h_unit_tendsto (Eventually.of_forall fun k => ?_)
        rw [expUnit_zsmul]
        exact H.zpow_mem (h_expY_mem (φ k)) (m_seq k)
      -- Contradiction: Z ∈ 𝔤 ∩ 𝔭 = ⊥, yet ‖Z‖ = 1
      have hZ_zero : (Z : E) = 0 := by
        have h_mem : (Z : E) ∈ 𝔤 ⊓ 𝔭 := ⟨hZ_in_g, Z.2⟩
        rwa [h_compl.inf_eq_bot, Submodule.mem_bot] at h_mem
      have hZ_norm : ‖Z‖ = 1 := mem_sphere_zero_iff_norm.mp hZ_mem
      have hZ_eq0 : Z = 0 := Subtype.ext hZ_zero
      rw [hZ_eq0, norm_zero] at hZ_norm
      norm_num at hZ_norm
    -- Build the homeomorphism e : U ≃ₜ V using h_cartan_ball
    obtain ⟨r, hr_pos, hr_sub, hr_cartan⟩ := h_cartan_ball
    let W : Set E := ball (1 : E) r
    have hW_open_pi : @IsOpen E instTopologicalSpaceMatrix W :=
      isOpen_ball.preimage h_pi_to_id
    let V : Set H := {h : H | ((h : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E) ∈ W}
    have hV_open : IsOpen V :=
      hW_open_pi.preimage (Units.continuous_val.comp continuous_subtypeVal)
    have h1_mem_V : (1 : H) ∈ V := by simp [V, W]; exact hr_pos
    let U_g : Set 𝔤 := {X : 𝔤 | (X, (0 : 𝔭)) ∈ e₀.source ∧ NormedSpace.exp (X : E) ∈ W}
    have hU_g_open : IsOpen U_g := by
      have h_pair : Continuous (fun X : 𝔤 => (X, (0 : 𝔭))) :=
        continuous_id.prodMk continuous_const
      have h_exp_c : @Continuous 𝔤 E _ instTopologicalSpaceMatrix (fun X : 𝔤 => NormedSpace.exp (X : E)) :=
        h_id_to_pi.comp (NormedSpace.exp_continuous.comp 𝔤.subtypeL.continuous)
      exact (e₀.open_source.preimage h_pair).inter (hW_open_pi.preimage h_exp_c)
    -- Transfer U_g to Set (lieSubalgebra H hH) (note lieSubalgebra H hH and 𝔤 have the same carrier & topology)
    let U : Set (lieSubalgebra H hH) := {X : lieSubalgebra H hH | (⟨X.1, X.2⟩ : 𝔤) ∈ U_g}
    have hU_open : IsOpen U := by
      -- Continuous inclusion lieSubalgebra H hH → 𝔤 (both have subtype topology from instTopologicalSpaceMatrix, and h_pi_to_id)
      have h_incl : Continuous (fun X : lieSubalgebra H hH => (⟨X.1, X.2⟩ : 𝔤)) :=
        Continuous.subtype_mk (h_pi_to_id.comp continuous_subtypeVal) _
      exact hU_g_open.preimage h_incl
    have h0_mem_U : (0 : lieSubalgebra H hH) ∈ U := by
      refine ⟨hΦ_deriv.mem_toOpenPartialHomeomorph_source, ?_⟩
      simp [W, NormedSpace.exp_zero]; exact hr_pos
    -- Define forward and backward maps U ↔ V
    let toV : U → V := fun X =>
      ⟨⟨expUnit (X.1 : E), by simpa using X.1.2 1⟩,
       by change NormedSpace.exp (X.1 : E) ∈ W; exact X.2.2⟩
    let toU : V → U := fun h =>
      ⟨⟨((e₀.symm ((h.1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E)).1 : 𝔤),
        (e₀.symm ((h.1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E)).1.2⟩,
       by
         have h_mem_W : ((h.1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E) ∈ W := h.2
         have h_mem_tgt : ((h.1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E) ∈ e₀.target := hr_sub h_mem_W
         have h_Y0 : (e₀.symm ((h.1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E)).2 = 0 :=
           hr_cartan h.1.1 h.1.2 h_mem_W
         have h_src : e₀.symm ((h.1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E) ∈ e₀.source :=
           e₀.map_target h_mem_tgt
         have h_pair_src : ((e₀.symm ((h.1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E)).1, (0 : 𝔭)) ∈
             e₀.source := by
           simpa [← h_Y0] using h_src
         have h_exp_eq : NormedSpace.exp
             (((e₀.symm ((h.1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E)).1 : 𝔤) : E) =
             ((h.1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E) := by
           have h_rt := e₀.right_inv h_mem_tgt
           change Φ (e₀.symm _) = _ at h_rt
           conv_rhs => rw [← h_rt]
           simp [Φ, h_Y0, NormedSpace.exp_zero]
         refine ⟨h_pair_src, ?_⟩
         rw [h_exp_eq]
         exact h_mem_W⟩
    have h_toV_cont : Continuous toV := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact continuous_expUnit.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    have h_toU_cont : Continuous toU := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have h_val_cont : @Continuous V E _
          (Matrix.linftyOpNormedRing (α := ℝ) (n := Fin (m + 1))).toUniformSpace.toTopologicalSpace
          (fun h : V => ((h.1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E)) :=
        h_pi_to_id.comp (Units.continuous_val.comp (continuous_subtypeVal.comp continuous_subtypeVal))
      have h_symm_cont : Continuous (fun h : V =>
          e₀.symm ((h.1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E)) := by
        rw [continuous_iff_continuousAt]
        intro h
        exact ContinuousAt.comp (g := e₀.symm)
          (f := fun h : V => ((h.1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E))
          (e₀.continuousAt_symm (hr_sub h.2)) (h_val_cont.continuousAt (x := h))
      exact h_id_to_pi.comp (𝔤.subtypeL.continuous.comp (continuous_fst.comp h_symm_cont))
    refine ⟨U, V, hU_open, h0_mem_U, hV_open, h1_mem_V, ⟨⟨toV, toU, ?_, ?_⟩, h_toV_cont, h_toU_cont⟩, ?_⟩
    · intro X
      ext1; ext1
      have h_lt := e₀.left_inv X.2.1
      change e₀.symm (Φ ((⟨X.1.1, X.1.2⟩ : 𝔤), (0 : 𝔭))) = _ at h_lt
      have h_eq : Φ ((⟨X.1.1, X.1.2⟩ : 𝔤), (0 : 𝔭)) = NormedSpace.exp (X.1 : E) := by
        simp [Φ, NormedSpace.exp_zero]
      rw [h_eq] at h_lt
      exact congrArg (fun p : 𝔤 × 𝔭 => (p.1 : E)) h_lt
    · intro h
      ext1; ext1; ext1
      have h_mem_tgt : ((h.1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E) ∈ e₀.target := hr_sub h.2
      have h_Y0 : (e₀.symm ((h.1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ˣ) : E)).2 = 0 :=
        hr_cartan h.1.1 h.1.2 h.2
      have h_rt := e₀.right_inv h_mem_tgt
      change Φ (e₀.symm _) = _ at h_rt
      simp only [toV, toU, expUnit_coe]
      conv_rhs => rw [← h_rt]
      simp [Φ, h_Y0, NormedSpace.exp_zero]
      rfl
    · intro X
      rfl

end MatrixLieGroup

end ClosedSubgroupTheorem

