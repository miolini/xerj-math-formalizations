module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log

/-!
# Quantum (fault-tolerant) threshold theorem: concatenation recursion

For concatenated codes whose logical error rates satisfy the fault-tolerant recursion
`p_{k+1} ≤ c · p_k ^ t` (`t ≥ 2`):

* `concatenation_decay`: `c · p_k ^ (t-1) ≤ (c · p₀ ^ (t-1)) ^ (t ^ k)`;
* `threshold_decay` (`t = 2`): below threshold `c · p₀ < 1`,
  `p_k ≤ c⁻¹ · (c · p₀) ^ (2 ^ k)`, doubly exponential decay;
* `failure_prob_bound`: a circuit of `N` gates fails with probability at most `ε` once
  `2 ^ k ≥ max 1 (log (c ε / N) / log (c p₀))`;
* `exists_levels_polylog`: such a `k` exists with `2 ^ k ≤ 4 · max 1 (log (c ε / N) / log (c p₀))`,
  so `k = O (log log (N / ε))` and a per-level gate blow-up `G ≤ 2 ^ s` costs at most
  `(4 · max 1 (log (c ε / N) / log (c p₀))) ^ s` per logical gate, polylogarithmic in `N / ε`.
-/

@[expose] public section

namespace QuantumThreshold

/-- General concatenation decay for `p_{k+1} ≤ c p_k ^ t`, `t ≥ 2`. -/
theorem concatenation_decay {t : ℕ} (ht : 2 ≤ t) {c : ℝ} (hc : 0 < c) {p : ℕ → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hrec : ∀ k, p (k + 1) ≤ c * p k ^ t) (k : ℕ) :
    c * p k ^ (t - 1) ≤ (c * p 0 ^ (t - 1)) ^ (t ^ k) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : p (k + 1) ^ s ≤ (c * p k ^ (s + 1)) ^ s :=
      pow_le_pow_left₀ (hp _) (hrec k) _
    have hnn : 0 ≤ c * p k ^ s := mul_nonneg hc.le (pow_nonneg (hp k) _)
    calc c * p (k + 1) ^ s ≤ c * (c * p k ^ (s + 1)) ^ s := mul_le_mul_of_nonneg_left h1 hc.le
      _ = (c * p k ^ s) ^ (s + 1) := by
          rw [mul_pow, ← pow_mul, pow_succ, mul_pow, ← pow_mul]
          ring
      _ ≤ ((c * p 0 ^ s) ^ ((s + 1) ^ k)) ^ (s + 1) := pow_le_pow_left₀ hnn ih _
      _ = (c * p 0 ^ s) ^ ((s + 1) ^ (k + 1)) := by rw [← pow_mul, pow_succ]

/-- Doubly exponential decay below threshold. -/
theorem threshold_decay {c : ℝ} (hc : 0 < c) {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hrec : ∀ k, p (k + 1) ≤ c * p k ^ 2) (k : ℕ) :
    p k ≤ c⁻¹ * (c * p 0) ^ (2 ^ k) := by
  have h := concatenation_decay (t := 2) le_rfl hc hp hrec k
  simp only [Nat.add_one_sub_one, pow_one] at h
  rw [le_inv_mul_iff₀ hc]
  simpa [mul_comm] using h

/-- Below threshold, `c * p k` tends to zero doubly exponentially; in particular it is
bounded by `c * p 0 < 1` to a power that grows without bound. -/
theorem threshold_decay_lt_one {c : ℝ} (hc : 0 < c) {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hrec : ∀ k, p (k + 1) ≤ c * p k ^ 2) (k : ℕ) :
    c * p k ≤ (c * p 0) ^ (2 ^ k) := by
  have h := concatenation_decay (t := 2) le_rfl hc hp hrec k
  simpa using h

lemma pow_le_of_log_le {a δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (hM : Real.log δ / Real.log a ≤ n) : a ^ n ≤ δ := by
  rcases eq_or_lt_of_le ha0 with h | h
  · subst h
    rw [zero_pow (by omega)]
    exact hδ.le
  · have hlog : Real.log a < 0 := Real.log_neg h ha1
    have h1 : (n : ℝ) * Real.log a ≤ Real.log δ := by
      rw [div_le_iff_of_neg hlog] at hM
      linarith
    calc a ^ n = Real.exp ((n : ℝ) * Real.log a) := by
          rw [Real.exp_natCast_mul, Real.exp_log h]
      _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr h1
      _ = δ := Real.exp_log hδ

/-- **Threshold theorem, circuit form**: if `c * p₀ < 1`, a circuit with `N ≥ 1` gates fails
with total probability at most `ε` after `k` levels of concatenation whenever
`2 ^ k ≥ max 1 (log (c ε / N) / log (c p₀))`. -/
theorem failure_prob_bound {c : ℝ} (hc : 0 < c) {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hrec : ∀ k, p (k + 1) ≤ c * p k ^ 2) (h0 : c * p 0 < 1)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (hk : max 1 (Real.log (c * ε / N) / Real.log (c * p 0)) ≤ (2 : ℝ) ^ k) :
    (N : ℝ) * p k ≤ ε := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 < c * ε / N := by positivity
  have hn : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hM : Real.log (c * ε / N) / Real.log (c * p 0) ≤ ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    exact (le_max_right _ _).trans hk
  have hpow := pow_le_of_log_le (mul_nonneg hc.le (hp 0)) h0 hδ hn hM
  have hdec := threshold_decay hc hp hrec k
  have h2 : p k ≤ c⁻¹ * (c * ε / N) := hdec.trans (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hc.le))
  have h3 : c⁻¹ * (c * ε / N) = ε / N := by field_simp
  rw [h3] at h2
  calc (N : ℝ) * p k ≤ N * (ε / N) := mul_le_mul_of_nonneg_left h2 hNpos.le
    _ = ε := by field_simp

/-- A level count `k` with `2 ^ k` within a factor `4` of any real `M ≥ 1`. -/
lemma exists_two_pow_between {M : ℝ} (hM : 1 ≤ M) :
    ∃ k : ℕ, M ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 4 * M := by
  set m : ℕ := ⌈M⌉₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [hm, Nat.ceil_eq_zero] at h; linarith)
  refine ⟨Nat.log 2 m + 1, ?_, ?_⟩
  · have h1 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have h2 : M ≤ (m : ℝ) := Nat.le_ceil M
    have h3 : (m : ℝ) < (2 : ℝ) ^ (Nat.log 2 m + 1) := by exact_mod_cast h1
    linarith
  · have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
    have h2 : (m : ℝ) < M + 1 := Nat.ceil_lt_add_one (by linarith)
    have h3 : (2 : ℝ) ^ Nat.log 2 m ≤ m := by exact_mod_cast h1
    rw [pow_succ]
    linarith

/-- **Polylogarithmic overhead**: there is a level `k` that achieves failure probability `ε` on
`N` gates, with `2 ^ k ≤ 4 * Mx` where `Mx = max 1 (log (c ε / N) / log (c p₀))`, hence a
per-level gate blow-up `G ≤ 2 ^ s` yields total overhead `G ^ k ≤ (4 * Mx) ^ s`. -/
theorem exists_levels_polylog {c : ℝ} (hc : 0 < c) {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hrec : ∀ k, p (k + 1) ≤ c * p k ^ 2) (h0 : c * p 0 < 1)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) (G s : ℕ) (hG : G ≤ 2 ^ s) :
    ∃ k : ℕ, (N : ℝ) * p k ≤ ε ∧
      (2 : ℝ) ^ k ≤ 4 * max 1 (Real.log (c * ε / N) / Real.log (c * p 0)) ∧
      (G : ℝ) ^ k ≤ (4 * max 1 (Real.log (c * ε / N) / Real.log (c * p 0))) ^ s := by
  obtain ⟨k, hk1, hk2⟩ := exists_two_pow_between
    (le_max_left 1 (Real.log (c * ε / N) / Real.log (c * p 0)))
  refine ⟨k, failure_prob_bound hc hp hrec h0 hε hN k hk1, hk2, ?_⟩
  have hG' : (G : ℝ) ≤ 2 ^ s := by exact_mod_cast hG
  calc (G : ℝ) ^ k ≤ ((2 : ℝ) ^ s) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hG' k
    _ = ((2 : ℝ) ^ k) ^ s := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hk2 s

end QuantumThreshold

end
