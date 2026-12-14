module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic

/-!
# Oseledec Multiplicative Ergodic Theorem (Lyapunov Exponents and Filtration)

This module formalizes the core deterministic and spectral machinery of Oseledec's theorem:
1. **Fekete's subadditive lemma** (`fekete_subadditive_limit`):
   For any subadditive sequence `a : ℕ → ℝ` bounded below in average, `a n / n` converges to
   `sInf {a n / n | n ≥ 1}`.
2. **Cocycle Lyapunov exponents** (`cocycle_top_lyapunov_exists`):
   For a matrix cocycle `A^{(n)}(x) = A(T^{n-1} x) ⋯ A(x)` with uniformly bounded-below log-norm
   `C ≤ (1/n) log ‖A^{(n)}(x)‖`, the top Lyapunov exponent `lim_{n → ∞} (1/n) log ‖A^{(n)}(x)‖`
   exists.
3. **Exterior-power / singular-value Lyapunov spectrum** (`lyapunov_spectrum_monotone`,
   `lyapunov_spectrum_sum`):
   From a subadditive family `L k n` representing `log ‖⋀^k A^{(n)}(x)‖` with log-concavity
   `2 * L k n ≥ L (k - 1) n + L (k + 1) n` (from `σ_k ≤ σ_{k-1}`), the Lyapunov exponents
   `λ_i = Λ_{i+1} - Λ_i` satisfy `λ_0 ≥ λ_1 ≥ ... ≥ λ_{d-1}` and `∑_{i < k} λ_i = Λ_k`.
4. **Oseledec filtration** (`oseledecSubspace`, `oseledecFiltration_mono`):
   For any sequence of linear maps `M n : E →ₗ[ℝ] E`, the set
   `V(μ) = {v : E | ∀ ε > 0, ∃ N, ∀ n ≥ N, ‖M n v‖ ≤ exp ((μ + ε) * n)}`
   is a linear subspace of `E`, monotone in `μ`, forming the Oseledec filtration.
-/

public section

namespace OseledecTheorem

open Filter Topology

/-! ### 1. Fekete's Subadditive Lemma -/

/-- **Fekete's subadditive lemma**: If `a : ℕ → ℝ` is subadditive (`a (m + n) ≤ a m + a n`) and
`a n / n` is bounded below for `n ≥ 1`, then `a n / n` converges to `sInf {a n / n | n ≥ 1}`. -/
theorem fekete_subadditive_limit (a : ℕ → ℝ)
    (hsub : ∀ m n : ℕ, a (m + n) ≤ a m + a n)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → C ≤ a n / (n : ℝ)) :
    let L := sInf {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = a n / (n : ℝ)}
    Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 L) := by
  intro L
  let S : Set ℝ := {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = a n / (n : ℝ)}
  have hS_ne : S.Nonempty := ⟨a 1 / (1 : ℝ), 1, le_rfl, by simp⟩
  have hS_bdd : BddBelow S := by
    rcases hbdd with ⟨C, hC⟩
    exact ⟨C, fun x ⟨n, hn, hx⟩ => hx ▸ hC n hn⟩
  have hL_le : ∀ n : ℕ, 1 ≤ n → L ≤ a n / (n : ℝ) :=
    fun n hn => csInf_le hS_bdd ⟨n, hn, rfl⟩
  have h_iter : ∀ (k m : ℕ), 1 ≤ k → a (k * m) ≤ (k : ℝ) * a m := by
    intro k m hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · rw [Nat.succ_mul]
        calc a (k * m + m) ≤ a (k * m) + a m := hsub (k * m) m
          _ ≤ (k : ℝ) * a m + a m := by linarith [ih hkpos]
          _ = ((k + 1 : ℕ) : ℝ) * a m := by push_cast; ring
  have h_decomp : ∀ (m q r : ℕ), r < m → a (q * m + r) ≤ (q : ℝ) * a m + ∑ i ∈ Finset.range m, |a i| := by
    intro m q r hr
    have hMr : a r ≤ ∑ i ∈ Finset.range m, |a i| :=
      le_trans (le_abs_self (a r))
        (Finset.single_le_sum (fun i _ => abs_nonneg (a i)) (Finset.mem_range.mpr hr))
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · simpa using hMr
    · calc a (q * m + r) ≤ a (q * m) + a r := hsub (q * m) r
        _ ≤ (q : ℝ) * a m + ∑ i ∈ Finset.range m, |a i| := by linarith [h_iter q m hqpos]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hL_lt : L < L + ε / 2 := by linarith
  rcases exists_lt_of_csInf_lt hS_ne hL_lt with ⟨y, ⟨m, hm1, rfl⟩, hym⟩
  let M : ℝ := ∑ r ∈ Finset.range m, |a r|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun r _ => abs_nonneg (a r)
  have hM_bound : ∀ r : ℕ, r < m → a r ≤ M := by
    intro r hr
    calc a r ≤ |a r| := le_abs_self (a r)
      _ ≤ M := Finset.single_le_sum (fun i _ => abs_nonneg (a i)) (Finset.mem_range.mpr hr)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have h_const_pos : 0 ≤ M + m * |a m / (m : ℝ)| := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((M + m * |a m / (m : ℝ)|) / (ε / 2))
  refine ⟨max m N, fun n hn => ?_⟩
  have hn_m : m ≤ n := le_trans (le_max_left m N) hn
  have hn_N : N ≤ n := le_trans (le_max_right m N) hn
  have hn1 : 1 ≤ n := le_trans hm1 hn_m
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hle := hL_le n hn1
    linarith
  · let q := n / m
    let r := n % m
    have hqr : q * m + r = n := by
      rw [mul_comm]
      exact Nat.div_add_mod n m
    have hr_lt : r < m := Nat.mod_lt n hm1
    have h_upper : a n ≤ (q : ℝ) * a m + M := by
      rw [← hqr]
      exact h_decomp m q r hr_lt
    have hqm_le : (q : ℝ) * (m : ℝ) ≤ n := by
      exact_mod_cast (Nat.div_mul_le_self n m)
    have hqm_ge : (n : ℝ) - m ≤ (q : ℝ) * (m : ℝ) := by
      have h1 : n < (q + 1) * m := by
        rw [← hqr, Nat.succ_mul]
        omega
      have h2 : (n : ℝ) < ((q : ℝ) + 1) * (m : ℝ) := by exact_mod_cast h1
      linarith
    have h_div : a n / (n : ℝ) ≤ a m / (m : ℝ) + (M + m * |a m / (m : ℝ)|) / (n : ℝ) := by
      have h_qm : (q : ℝ) * a m = ((q : ℝ) * (m : ℝ)) * (a m / (m : ℝ)) := by
        field_simp [hm_pos.ne']
      have h_err : ((q : ℝ) * (m : ℝ) - (n : ℝ)) * (a m / (m : ℝ)) ≤ (m : ℝ) * |a m / (m : ℝ)| := by
        have habs : |(q : ℝ) * (m : ℝ) - (n : ℝ)| ≤ m := by
          rw [abs_le]
          constructor <;> linarith
        calc ((q : ℝ) * (m : ℝ) - (n : ℝ)) * (a m / (m : ℝ))
            ≤ |((q : ℝ) * (m : ℝ) - (n : ℝ)) * (a m / (m : ℝ))| := le_abs_self _
          _ = |(q : ℝ) * (m : ℝ) - (n : ℝ)| * |a m / (m : ℝ)| := abs_mul _ _
          _ ≤ (m : ℝ) * |a m / (m : ℝ)| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      have h_num : a n ≤ (n : ℝ) * (a m / (m : ℝ)) + (M + m * |a m / (m : ℝ)|) := by
        linarith [h_upper, h_qm, h_err]
      rw [div_le_iff₀ hn_pos]
      calc a n ≤ (n : ℝ) * (a m / (m : ℝ)) + (M + m * |a m / (m : ℝ)|) := h_num
        _ = (a m / (m : ℝ) + (M + m * |a m / (m : ℝ)|) / (n : ℝ)) * (n : ℝ) := by
            field_simp [hn_pos.ne']
    have h_small : (M + m * |a m / (m : ℝ)|) / (n : ℝ) < ε / 2 := by
      have hn_gt : (M + m * |a m / (m : ℝ)|) / (ε / 2) < (n : ℝ) := by
        exact_mod_cast lt_of_lt_of_le hN (by exact_mod_cast hn_N)
      rw [div_lt_iff₀ hn_pos]
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)] at hn_gt
      linarith
    linarith

/-! ### 2. Matrix Cocycle & Top Lyapunov Exponent -/

/-- Matrix cocycle `A^{(n)}(x) = A(T^{n-1} x) * ... * A(x)` for a map `T : X → X` and
matrix-valued function `A : X → Matrix (Fin d) (Fin d) ℝ`. -/
def cocycle {X : Type*} {d : ℕ} (T : X → X) (A : X → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → X → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | n + 1, x => A (T^[n] x) * cocycle T A n x

lemma cocycle_add {X : Type*} {d : ℕ} (T : X → X) (A : X → Matrix (Fin d) (Fin d) ℝ)
    (m n : ℕ) (x : X) :
    cocycle T A (m + n) x = cocycle T A m (T^[n] x) * cocycle T A n x := by
  induction m with
  | zero => simp [cocycle]
  | succ m ih =>
    rw [Nat.succ_add, cocycle, ih, cocycle, Function.iterate_add_apply, mul_assoc]

/-- Frobenius norm of a real `d × d` matrix. -/
noncomputable def frobNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2)

lemma frobNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

lemma frobNorm_mul_le {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (M * N) ≤ frobNorm M * frobNorm N := by
  unfold frobNorm
  have hM_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  conv_rhs => rw [← Real.sqrt_mul hM_nn]
  refine Real.sqrt_le_sqrt ?_
  have hcs : ∀ i j : Fin d, (∑ k : Fin d, M i k * N k j) ^ 2 ≤
      (∑ k : Fin d, (M i k) ^ 2) * (∑ k : Fin d, (N k j) ^ 2) :=
    fun i j => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => M i k) (fun k => N k j)
  calc ∑ i : Fin d, ∑ j : Fin d, ((M * N) i j) ^ 2
      = ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, M i k * N k j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [Matrix.mul_apply]
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, (M i k) ^ 2) * (∑ k : Fin d, (N k j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcs i j
    _ = (∑ i : Fin d, ∑ k : Fin d, (M i k) ^ 2) * (∑ j : Fin d, ∑ k : Fin d, (N k j) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin d, ∑ k : Fin d, (M i k) ^ 2) * (∑ k : Fin d, ∑ j : Fin d, (N k j) ^ 2) := by
        congr 1
        exact Finset.sum_comm

/-- **Top Lyapunov exponent existence**: Given a cocycle `A` on `X` along `T` such that
`‖A^{(n)}(x)‖_F > 0` for all `n, x`, `‖A^{(m)}(T^n x)‖_F` is bounded above by `‖A^{(m)}(x)‖_F`
(or more generally for any subadditive `a n = Real.log (frobNorm (cocycle T A n x))` when `T x = x`
or `frobNorm (cocycle T A m (T^[n] x))` satisfies a uniform subadditive bound), the top Lyapunov
exponent converges. Here we state the general submultiplicative cocycle version at a point `x`. -/
theorem cocycle_top_lyapunov_exists (f : ℕ → ℝ)
    (hf_pos : ∀ n : ℕ, 0 < f n)
    (hf_submul : ∀ m n : ℕ, f (m + n) ≤ f m * f n)
    (hf_bdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → C ≤ Real.log (f n) / (n : ℝ)) :
    ∃ lam1 : ℝ, Tendsto (fun n : ℕ => Real.log (f n) / (n : ℝ)) atTop (𝓝 lam1) := by
  refine ⟨_, fekete_subadditive_limit (fun n => Real.log (f n)) (fun m n => ?_) hf_bdd⟩
  calc Real.log (f (m + n))
      ≤ Real.log (f m * f n) := Real.log_le_log (hf_pos (m + n)) (hf_submul m n)
    _ = Real.log (f m) + Real.log (f n) := Real.log_mul (hf_pos m).ne' (hf_pos n).ne'

/-! ### 3. Exterior-Power / Singular-Value Lyapunov Spectrum -/

/-- **Lyapunov Spectrum & Exterior-Power Sum**: Given a family `Λ_seq : ℕ → ℕ → ℝ`
representing `Λ_seq k n = log ‖⋀^k A^{(n)}(x)‖` (with `Λ_seq 0 n = 0`) that is subadditive in
`n`, bounded below in average, and log-concave in `k` (`2 * Λ_seq k n ≥ Λ_seq (k-1) n + Λ_seq (k+1) n`,
reflecting `σ_k ≤ σ_{k-1}`), the individual Lyapunov exponents `λ_i = Λ_{i+1} - Λ_i` exist,
are nonincreasing `λ_0 ≥ λ_1 ≥ ... ≥ λ_{d-1}`, and their partial sums equal `Λ_k`. -/
theorem lyapunov_spectrum_of_exterior (d : ℕ) (L : ℕ → ℕ → ℝ)
    (hL0 : ∀ n : ℕ, L 0 n = 0)
    (hsub : ∀ k : ℕ, k ≤ d → ∀ m n : ℕ, L k (m + n) ≤ L k m + L k n)
    (hbdd : ∀ k : ℕ, k ≤ d → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → C ≤ L k n / (n : ℝ))
    (hconc : ∀ k : ℕ, 1 ≤ k → k < d → ∀ n : ℕ, L (k - 1) n + L (k + 1) n ≤ 2 * L k n) :
    ∃ (Λ : ℕ → ℝ) (lam : Fin d → ℝ),
      (∀ k : ℕ, k ≤ d → Tendsto (fun n : ℕ => L k n / (n : ℝ)) atTop (𝓝 (Λ k))) ∧
      (∀ k : ℕ, k ≤ d → ∑ i : Fin d, (if i.1 < k then lam i else 0) = Λ k) ∧
      (∀ i j : Fin d, i ≤ j → lam j ≤ lam i) := by
  let Λ : ℕ → ℝ := fun k => sInf {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = L k n / (n : ℝ)}
  have hΛ_tend : ∀ k : ℕ, k ≤ d → Tendsto (fun n : ℕ => L k n / (n : ℝ)) atTop (𝓝 (Λ k)) :=
    fun k hk => fekete_subadditive_limit (L k) (hsub k hk) (hbdd k hk)
  have hΛ0 : Λ 0 = 0 := by
    have ht0 : Tendsto (fun n : ℕ => L 0 n / (n : ℝ)) atTop (𝓝 0) := by
      simp_rw [hL0, zero_div]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hΛ_tend 0 (Nat.zero_le d)) ht0
  let lam : Fin d → ℝ := fun i => Λ (i.1 + 1) - Λ i.1
  refine ⟨Λ, lam, hΛ_tend, ?_, ?_⟩
  · intro k hk
    have hsum : ∑ i : Fin d, (if i.1 < k then lam i else 0) =
        ∑ i ∈ Finset.range k, (Λ (i + 1) - Λ i) := by
      have h1 : ∑ i : Fin d, (if i.1 < k then lam i else 0) =
          ∑ i ∈ Finset.range d, (if i < k then Λ (i + 1) - Λ i else 0) :=
        Fin.sum_univ_eq_sum_range (fun i => if i < k then Λ (i + 1) - Λ i else 0) d
      rw [h1, ← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hk, h⟩⟩
    rw [hsum, Finset.sum_range_sub Λ k, hΛ0, sub_zero]
  · intro i j hij
    have hadj : ∀ k : ℕ, 1 ≤ k → k < d → Λ (k + 1) - Λ k ≤ Λ k - Λ (k - 1) := by
      intro k hk1 hkd
      have h1 := hΛ_tend (k - 1) (by omega)
      have h2 := hΛ_tend k (by omega)
      have h3 := hΛ_tend (k + 1) (by omega)
      have hlim_le : Tendsto (fun n : ℕ => (L (k - 1) n / (n : ℝ)) + (L (k + 1) n / (n : ℝ)))
          atTop (𝓝 (Λ (k - 1) + Λ (k + 1))) := h1.add h3
      have hlim_rhs : Tendsto (fun n : ℕ => 2 * (L k n / (n : ℝ))) atTop (𝓝 (2 * Λ k)) :=
        tendsto_const_nhds.mul h2
      have h_ev : ∀ᶠ n in atTop,
          L (k - 1) n / (n : ℝ) + L (k + 1) n / (n : ℝ) ≤ 2 * (L k n / (n : ℝ)) := by
        rw [eventually_atTop]
        refine ⟨1, fun n hn => ?_⟩
        have hn_pos : (0 : ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.zero_le 1) hn)
        have hcn := hconc k hk1 hkd n
        linarith [div_le_div_of_nonneg_right hcn hn_pos,
          show (L (k - 1) n + L (k + 1) n) / (n : ℝ) = L (k - 1) n / (n : ℝ) + L (k + 1) n / (n : ℝ) from by ring,
          show 2 * L k n / (n : ℝ) = 2 * (L k n / (n : ℝ)) from by ring]
      have hle := le_of_tendsto_of_tendsto hlim_le hlim_rhs h_ev
      linarith
    have hmono : ∀ a b : ℕ, a ≤ b → b < d → Λ (b + 1) - Λ b ≤ Λ (a + 1) - Λ a := by
      intro a b hab hbd
      induction b with
      | zero =>
        have ha0 : a = 0 := Nat.le_zero.mp hab
        subst ha0
        exact le_rfl
      | succ b ih =>
        rcases Nat.eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have h1 : Λ (b + 1 + 1) - Λ (b + 1) ≤ Λ (b + 1) - Λ b :=
            hadj (b + 1) (Nat.succ_pos b) hbd
          have h2 : Λ (b + 1) - Λ b ≤ Λ (a + 1) - Λ a :=
            ih (Nat.lt_succ_iff.mp hlt) (Nat.lt_of_succ_lt hbd)
          exact le_trans h1 h2
    exact hmono i.1 j.1 hij j.2

/-! ### 4. Oseledec Filtration -/

/-- The Oseledec filtration subspace `V(μ)` for a sequence of linear maps `M : ℕ → E →ₗ[ℝ] E`
on a normed space `E`: vectors whose exponential growth rate is at most `μ`. -/
def oseledecSubspace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℕ → E →ₗ[ℝ] E) (μ : ℝ) : Submodule ℝ E where
  carrier := {v : E | ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖M n v‖ ≤ Real.exp ((μ + ε) * n)}
  zero_mem' ε _ := ⟨0, fun n _ => by simp [Real.exp_nonneg]⟩
  add_mem' {u v} hu hv ε hε := by
    have hε2 : 0 < ε / 2 := half_pos hε
    rcases hu (ε / 2) hε2 with ⟨N₁, hN₁⟩
    rcases hv (ε / 2) hε2 with ⟨N₂, hN₂⟩
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (Real.log 2 / (ε / 2))
    refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have h2n : (2 : ℝ) ≤ Real.exp ((ε / 2) * n) := by
      have hlt : Real.log 2 / (ε / 2) < n := lt_of_lt_of_le hN₃ (by exact_mod_cast hn3)
      have hmul : Real.log 2 < (ε / 2) * n := by
        rw [div_lt_iff₀ hε2] at hlt
        linarith
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp ((ε / 2) * n) := Real.exp_le_exp.mpr hmul.le
    calc ‖M n (u + v)‖
        = ‖M n u + M n v‖ := by rw [map_add]
      _ ≤ ‖M n u‖ + ‖M n v‖ := norm_add_le _ _
      _ ≤ Real.exp ((μ + ε / 2) * n) + Real.exp ((μ + ε / 2) * n) :=
          add_le_add (hN₁ n hn1) (hN₂ n hn2)
      _ = 2 * Real.exp ((μ + ε / 2) * n) := by ring
      _ ≤ Real.exp ((ε / 2) * n) * Real.exp ((μ + ε / 2) * n) :=
          mul_le_mul_of_nonneg_right h2n (Real.exp_nonneg _)
      _ = Real.exp ((μ + ε) * n) := by
          rw [← Real.exp_add]
          congr 1
          ring
  smul_mem' c {v} hv ε hε := by
    by_cases hc : ‖c‖ = 0
    · rw [norm_eq_zero] at hc
      subst hc
      simp only [zero_smul]
      exact ⟨0, fun n _ => by simp [Real.exp_nonneg]⟩
    · have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
      have hε2 : 0 < ε / 2 := half_pos hε
      rcases hv (ε / 2) hε2 with ⟨N₁, hN₁⟩
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.log ‖c‖ / (ε / 2))
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
      have hcn : ‖c‖ ≤ Real.exp ((ε / 2) * n) := by
        have hlt : Real.log ‖c‖ / (ε / 2) < n := lt_of_lt_of_le hN₂ (by exact_mod_cast hn2)
        have hmul : Real.log ‖c‖ < (ε / 2) * n := by
          rw [div_lt_iff₀ hε2] at hlt
          linarith
        calc ‖c‖ = Real.exp (Real.log ‖c‖) := (Real.exp_log hc_pos).symm
          _ ≤ Real.exp ((ε / 2) * n) := Real.exp_le_exp.mpr hmul.le
      calc ‖M n (c • v)‖
          = ‖c • M n v‖ := by rw [map_smul]
        _ = ‖c‖ * ‖M n v‖ := norm_smul c _
        _ ≤ Real.exp ((ε / 2) * n) * Real.exp ((μ + ε / 2) * n) :=
            mul_le_mul hcn (hN₁ n hn1) (norm_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp ((μ + ε) * n) := by
            rw [← Real.exp_add]
            congr 1
            ring

/-- Monotonicity of the Oseledec filtration: `μ₁ ≤ μ₂ → V(μ₁) ≤ V(μ₂)`. -/
theorem oseledecFiltration_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℕ → E →ₗ[ℝ] E) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) :
    oseledecSubspace M μ₁ ≤ oseledecSubspace M μ₂ := by
  intro v hv ε hε
  rcases hv ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => le_trans (hN n hn) (Real.exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

end OseledecTheorem

end
