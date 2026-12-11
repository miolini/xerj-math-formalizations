module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turán–Kubilius Inequality

This file formalizes the **Turán–Kubilius inequality** (`Q7856599`) for strongly additive
arithmetic functions `f : ℕ → ℝ`, together with the **Hardy–Ramanujan normal order**
corollary for `ω(n)` (the number of distinct prime factors of `n`).

## Main Definitions

* `TuranKubilius.IsStronglyAdditive f`: `f 1 = 0`, `f (a * b) = f a + f b` for coprime
  `a, b ≥ 1`, and `f (p ^ k) = f p` for every prime `p` and `k ≥ 1`.
* `TuranKubilius.primesUpTo N`: the finset of primes `p ≤ N`.
* `TuranKubilius.meanProxy f N`: `A(N) = ∑_{p ≤ N, p prime} f(p) / p`.
* `TuranKubilius.varProxySq f N`: `B(N)^2 = ∑_{p ≤ N, p prime} f(p)^2 / p`.
* `TuranKubilius.omega n`: the number of distinct prime factors of `n`.

## Main Results

* `TuranKubilius.sum_inv_prime_Ioc_le`: elementary dyadic-binomial bound
  `∑_{p ∈ (Ioc M N).filter Prime} (1 / p : ℝ) ≤ 15` whenever `N ≤ (M + 1) ^ 2`.
* `TuranKubilius.turan_kubilius`: **Turán–Kubilius inequality** —
  `(1 / N) * ∑_{n=1}^N (f n - A(N))^2 ≤ 68 * B(N)^2` for every `N ≥ 1` and every strongly
  additive `f : ℕ → ℝ`.
* `TuranKubilius.turan_kubilius_omega`: specialization to `ω(n)`.
* `TuranKubilius.hardy_ramanujan_normal_order`: for every `ε > 0`, the proportion of
  `n ∈ {1, ..., N}` with `|ω(n) - A_ω(N)| ≥ ε * A_ω(N)` is bounded by `68 / (ε^2 * A_ω(N))`.
-/

public section

namespace TuranKubilius

/-- A function `f : ℕ → ℝ` is **strongly additive** if `f 1 = 0`, `f (a * b) = f a + f b`
for coprime positive integers `a, b`, and `f (p ^ k) = f p` for every prime `p` and `k ≥ 1`. -/
structure IsStronglyAdditive (f : ℕ → ℝ) : Prop where
  map_one : f 1 = 0
  map_mul_coprime : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → f (a * b) = f a + f b
  map_prime_pow : ∀ {p k : ℕ}, p.Prime → 1 ≤ k → f (p ^ k) = f p

/-- The finset of all primes `p ≤ N`. -/
def primesUpTo (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter Nat.Prime

/-- The Turán–Kubilius mean proxy `A(N) = ∑_{p ≤ N, p prime} f(p) / p`. -/
noncomputable def meanProxy (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, f p / (p : ℝ)

/-- The Turán–Kubilius variance proxy `B(N)^2 = ∑_{p ≤ N, p prime} f(p)^2 / p`. -/
noncomputable def varProxySq (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, (f p) ^ 2 / (p : ℝ)

/-- The number of distinct prime factors `ω(n)`. -/
def omega (n : ℕ) : ℕ :=
  n.primeFactors.card

lemma omega_isStronglyAdditive : IsStronglyAdditive (fun n => (omega n : ℝ)) := by
  refine ⟨by simp [omega], fun {a b} ha hb hcop => ?_, fun {p k} hp hk => ?_⟩
  · unfold omega
    rw [Nat.Coprime.primeFactors_mul hcop, Finset.card_union_of_disjoint
      (Nat.Coprime.disjoint_primeFactors hcop), Nat.cast_add]
  · unfold omega
    rw [Nat.primeFactors_pow p (by omega : k ≠ 0), hp.primeFactors]

/-- For any strongly additive function `f` and `n ≥ 1`,
`f n = ∑ p ∈ n.primeFactors, f p`. -/
lemma stronglyAdditive_eq_sum_primeFactors {f : ℕ → ℝ} (hf : IsStronglyAdditive f) :
    ∀ n : ℕ, 1 ≤ n → f n = ∑ p ∈ n.primeFactors, f p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp [hf.map_one]
    · have hgt : 1 < n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      let k := n.factorization p
      have hk : 1 ≤ k := (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hpdvd)
      have hpk_dvd : p ^ k ∣ n := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (le_refl k)
      let m := n / p ^ k
      have hm_eq : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
        simp [hm0] at hm_eq
        omega
      have hnot_dvd : ¬ p ∣ m := by
        intro hdvd
        have hpk1 : p ^ (k + 1) ∣ n := by
          rw [← hm_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ k) hdvd
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpk1
        omega
      have hcop : Nat.Coprime (p ^ k) m :=
        (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
      have hm_lt : m < n := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := mul_lt_mul_of_pos_right hpk_gt1 (by omega)
          _ = n := hm_eq
      rw [← hm_eq, hf.map_mul_coprime (Nat.one_le_pow k p hp.pos) hm_pos hcop,
        hf.map_prime_pow hp hk, ih m hm_lt hm_pos]
      rw [hcop.primeFactors_mul, Finset.sum_union hcop.disjoint_primeFactors,
        Nat.primeFactors_pow p (by omega : k ≠ 0), hp.primeFactors, Finset.sum_singleton]

/-! ### Elementary dyadic-binomial bound on `∑_{M < p ≤ N} 1/p` -/

private lemma prod_primes_dvd_central_choose (b : ℕ) (hb : 2 ≤ b) :
    (∏ p ∈ (Finset.Ioc (b / 2) b).filter Nat.Prime, p) ∣
      (b - b / 2) * Nat.choose b (b / 2) := by
  have h1 : ∀ p ∈ (Finset.Ioc (b / 2) b).filter Nat.Prime,
      p ∣ (b - b / 2) * Nat.choose b (b / 2) := by
    intro p hp_mem
    obtain ⟨hp_int, hp⟩ := Finset.mem_filter.mp hp_mem
    obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Ioc.mp hp_int
    have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self b 2)
    have hpb : p ∣ Nat.factorial b := (Nat.Prime.dvd_factorial hp).mpr hp_hi
    rw [← hfac] at hpb
    have hnot1 : ¬ p ∣ Nat.factorial (b / 2) := by
      rw [Nat.Prime.dvd_factorial hp]; omega
    rcases hp.dvd_mul.mp hpb with h12 | h3
    · rcases hp.dvd_mul.mp h12 with h1 | h2
      · exact dvd_mul_of_dvd_right h1 _
      · exact absurd h2 hnot1
    · have hbm_pos : b - b / 2 ≠ 0 := by omega
      have hfac_eq : Nat.factorial (b - b / 2) = (b - b / 2) * Nat.factorial (b - b / 2 - 1) :=
        (Nat.mul_factorial_pred hbm_pos).symm
      rw [hfac_eq] at h3
      rcases hp.dvd_mul.mp h3 with h3a | h3b
      · exact dvd_mul_of_dvd_left h3a _
      · have hnot2 : ¬ p ∣ Nat.factorial (b - b / 2 - 1) := by
          rw [Nat.Prime.dvd_factorial hp]; omega
        exact absurd h3b hnot2
  have hdisj : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∀ p ∈ s, p ∣ (b - b / 2) * Nat.choose b (b / 2)) →
      (∏ p ∈ s, p) ∣ (b - b / 2) * Nat.choose b (b / 2) := by
    intro s hs hdvd
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps]
      have hp : p.Prime := hs p (Finset.mem_insert_self p s)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        have hcop_aux : ∀ t : Finset ℕ, (∀ q ∈ t, q.Prime) → (∀ q ∈ t, q ≠ p) →
            Nat.Coprime p (∏ q ∈ t, q) := by
          intro t ht hne_t
          induction t using Finset.induction_on with
          | empty => simp
          | @insert q s' hqs ihs =>
            rw [Finset.prod_insert hqs]
            have hq' : q.Prime := ht q (Finset.mem_insert_self q s')
            have hne : p ≠ q := (hne_t q (Finset.mem_insert_self q s')).symm
            have hpq : Nat.Coprime p q :=
              (hp.coprime_iff_not_dvd).mpr fun h => hne (hq'.dvd_iff_eq hp.ne_one |>.mp h).symm
            exact hpq.mul_right (ihs (fun r hr => ht r (Finset.mem_insert_of_mem hr))
              (fun r hr => hne_t r (Finset.mem_insert_of_mem hr)))
        exact hcop_aux s (fun q hq => hs q (Finset.mem_insert_of_mem hq))
          (fun q hq h => hps (h ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd
        (hdvd p (Finset.mem_insert_self p s))
        (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
          (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))
  exact hdisj _ (fun p hp => (Finset.mem_filter.mp hp).2) h1

private lemma sum_inv_prime_dyadic_step {b : ℕ} (hb : 4 ≤ b) :
    ∑ p ∈ (Finset.Ioc (b / 2) b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
    6 * Real.log 2 / Real.log (b / 2 : ℕ) := by
  let S := (Finset.Ioc (b / 2) b).filter Nat.Prime
  let m := b / 2
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hprod_ge : m ^ S.card ≤ ∏ p ∈ S, p := by
    calc m ^ S.card = ∏ _p ∈ S, m := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod fun p hp => by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          omega
  have hchoose_le : Nat.choose b (b / 2) ≤ 2 ^ b := by
    calc Nat.choose b (b / 2)
        ≤ ∑ k ∈ Finset.range (b + 1), Nat.choose b k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
      _ = 2 ^ b := Nat.sum_range_choose b
  have hb_le_pow : b - b / 2 ≤ 2 ^ b := by
    have hpow : ∀ k : ℕ, k ≤ 2 ^ k := fun k => Nat.lt_two_pow_self.le
    exact le_trans (Nat.sub_le b (b / 2)) (hpow b)
  have h4_le : (b - b / 2) * Nat.choose b (b / 2) ≤ 4 ^ b := by
    calc (b - b / 2) * Nat.choose b (b / 2)
        ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hb_le_pow hchoose_le
      _ = 4 ^ b := by rw [← mul_pow]; norm_num
  have hdvd : (∏ p ∈ S, p) ∣ (b - b / 2) * Nat.choose b (b / 2) :=
    prod_primes_dvd_central_choose b (by omega)
  have hprod_pos : 0 < (b - b / 2) * Nat.choose b (b / 2) :=
    Nat.mul_pos (by omega) (Nat.choose_pos (Nat.div_le_self b 2))
  have hprod_le : m ^ S.card ≤ 4 ^ b :=
    le_trans hprod_ge (le_trans (Nat.le_of_dvd hprod_pos hdvd) h4_le)
  have hreal_le : (m : ℝ) ^ S.card ≤ (4 : ℝ) ^ b := by exact_mod_cast hprod_le
  have hlog_le : (S.card : ℝ) * Real.log (m : ℝ) ≤ (b : ℝ) * Real.log 4 := by
    have h1 := Real.log_le_log (pow_pos hm_pos S.card) hreal_le
    rwa [Real.log_pow, Real.log_pow] at h1
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hsum_le : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (S.card : ℝ) / (m : ℝ) := by
    calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ S, (1 : ℝ) / (m : ℝ) := Finset.sum_le_sum fun p hp => by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          gcongr
      _ = (S.card : ℝ) / (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hcard_le : (S.card : ℝ) / (m : ℝ) ≤ ((b : ℝ) / (m : ℝ)) * (Real.log 4 / Real.log (m : ℝ)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ hm_pos (mul_pos hm_pos hlogm_pos)]
    have h1 : (S.card : ℝ) * Real.log (m : ℝ) * (m : ℝ) ≤ (b : ℝ) * Real.log 4 * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hlog_le (le_of_lt hm_pos)
    linarith
  have hbm : (b : ℝ) / (m : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hm_pos]
    have : b ≤ 3 * m := by omega
    exact_mod_cast this
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      ≤ (S.card : ℝ) / (m : ℝ) := hsum_le
    _ ≤ ((b : ℝ) / (m : ℝ)) * (Real.log 4 / Real.log (m : ℝ)) := hcard_le
    _ ≤ 3 * (Real.log 4 / Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hbm (div_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt hlogm_pos))
    _ = 6 * Real.log 2 / Real.log (m : ℝ) := by rw [hlog4]; ring

/-- **Elementary Mertens-type tail bound**: for any `M, N : ℕ` with `N ≤ (M + 1) ^ 2`,
`∑_{M < p ≤ N, p prime} (1 / p : ℝ) ≤ 15`. -/
lemma sum_inv_prime_Ioc_le {M N : ℕ} (hMN : N ≤ (M + 1) ^ 2) :
    ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 15 := by
  by_cases hN16 : N ≤ 15
  · have hsub : (Finset.Ioc M N).filter Nat.Prime ⊆ {2, 3, 5, 7, 11, 13} := by
      intro p hp
      obtain ⟨hp_int, hp_pr⟩ := Finset.mem_filter.mp hp
      have hp_le : p ≤ 15 := le_trans (Finset.mem_Ioc.mp hp_int).2 hN16
      have h15 : ∀ p ∈ Finset.Icc 1 15, Nat.Prime p → p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by decide
      exact h15 p (Finset.mem_Icc.mpr ⟨hp_pr.one_lt.le, hp_le⟩) hp_pr
    calc ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 15 := by norm_num
  · have hN16' : 16 ≤ N := by omega
    have hM3 : 3 ≤ M := by
      by_contra hlt
      have : M ≤ 2 := by omega
      nlinarith
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hstrong : ∀ b : ℕ, b ≤ N →
        ∑ p ∈ (Finset.Ioc M b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        6 * (Real.log (max M b : ℝ) - Real.log (M : ℝ)) / Real.log (M : ℝ) + 1 := by
      intro b
      induction b using Nat.strong_induction_on with
      | ind b ih =>
        intro hbN
        by_cases hMb : b ≤ M
        · have hempty : (Finset.Ioc M b).filter Nat.Prime = ∅ := by
            ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false,
              not_and]
            intro h1 _; omega
          rw [hempty, Finset.sum_empty, max_eq_left (by exact_mod_cast hMb : (b : ℝ) ≤ (M : ℝ)),
            sub_self, mul_zero, zero_div, zero_add]
          norm_num
        · have hMb' : M < b := by omega
          have hb4 : 4 ≤ b := by omega
          let m := b / 2
          have hm_lt : m < b := by omega
          by_cases hmM : m ≤ M
          · have hcard : ((Finset.Ioc M b).filter Nat.Prime).card ≤ M + 1 := by
              calc ((Finset.Ioc M b).filter Nat.Prime).card
                  ≤ (Finset.Ioc M b).card := Finset.card_filter_le _ _
                _ = b - M := Nat.card_Ioc M b
                _ ≤ M + 1 := by omega
            have hdirect : ∑ p ∈ (Finset.Ioc M b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
                ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by
              calc ∑ p ∈ (Finset.Ioc M b).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
                  ≤ ∑ _p ∈ (Finset.Ioc M b).filter Nat.Prime, (1 : ℝ) / ((M + 1 : ℕ) : ℝ) :=
                    Finset.sum_le_sum fun p hp => by
                      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
                      gcongr
                      exact_mod_cast (by omega : M + 1 ≤ p)
                _ = (((Finset.Ioc M b).filter Nat.Prime).card : ℝ) / ((M + 1 : ℕ) : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
                _ ≤ ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by gcongr
            rw [div_self (by positivity)] at hdirect
            have hmax : Real.log (M : ℝ) ≤ Real.log (max M b : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast le_max_left M b)
            have hnn : 0 ≤ 6 * (Real.log (max M b : ℝ) - Real.log (M : ℝ)) / Real.log (M : ℝ) :=
              div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hmax)) (le_of_lt hlogM_pos)
            linarith
          · have hMm : M < m := by omega
            have hIoc_split : (Finset.Ioc M b).filter Nat.Prime ⊆
                (Finset.Ioc M m).filter Nat.Prime ∪ (Finset.Ioc m b).filter Nat.Prime := by
              intro p hp
              obtain ⟨hp_int, hp_pr⟩ := Finset.mem_filter.mp hp
              obtain ⟨hp1, hp2⟩ := Finset.mem_Ioc.mp hp_int
              by_cases hpm : p ≤ m
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp1, hpm⟩, hp_pr⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨not_le.mp hpm, hp2⟩, hp_pr⟩)
            have hdisj_Ioc : Disjoint ((Finset.Ioc M m).filter Nat.Prime)
                ((Finset.Ioc m b).filter Nat.Prime) := by
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
              have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
              omega
            have hsum_le : ∑ p ∈ (Finset.Ioc M b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
                (∑ p ∈ (Finset.Ioc M m).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
                (∑ p ∈ (Finset.Ioc m b).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
              rw [← Finset.sum_union hdisj_Ioc]
              exact Finset.sum_le_sum_of_subset_of_nonneg hIoc_split fun _ _ _ => by positivity
            have hih := ih m hm_lt (le_trans (le_of_lt hm_lt) hbN)
            have hstep := sum_inv_prime_dyadic_step hb4
            have hlog_m : Real.log (M : ℝ) ≤ Real.log (m : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast le_of_lt hMm)
            have hstep' : 6 * Real.log 2 / Real.log (m : ℝ) ≤ 6 * Real.log 2 / Real.log (M : ℝ) := by
              gcongr
            have hmax_m : max (M : ℝ) (m : ℝ) = (m : ℝ) := max_eq_right (by exact_mod_cast le_of_lt hMm)
            have hmax_b : max (M : ℝ) (b : ℝ) = (b : ℝ) := max_eq_right (by exact_mod_cast le_of_lt hMb')
            rw [hmax_m] at hih
            rw [hmax_b]
            have hlog_bm : Real.log (m : ℝ) + Real.log 2 ≤ Real.log (b : ℝ) := by
              have hm_pos' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
              have hbm : 2 * (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ b)
              have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 2 * (m : ℝ)) hbm
              rw [Real.log_mul (by norm_num) hm_pos'.ne'] at h1
              linarith
            have hdiv : 6 * (Real.log (m : ℝ) - Real.log (M : ℝ)) / Real.log (M : ℝ) +
                6 * Real.log 2 / Real.log (M : ℝ) ≤
                6 * (Real.log (b : ℝ) - Real.log (M : ℝ)) / Real.log (M : ℝ) := by
              rw [← add_div, div_le_div_iff_of_pos_right hlogM_pos]
              linarith
            linarith
    by_cases hMN' : M ≤ N
    · have hN_bound := hstrong N (le_refl N)
      have hmaxN : max (M : ℝ) (N : ℝ) = (N : ℝ) := max_eq_right (by exact_mod_cast hMN')
      rw [hmaxN] at hN_bound
      have hlogN : Real.log (N : ℝ) ≤ 2 * Real.log ((M + 1 : ℕ) : ℝ) := by
        have h1 : (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hMN
        have h2 := Real.log_le_log (by positivity : (0 : ℝ) < N) h1
        rwa [Real.log_pow] at h2
      have hlogM1 : Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log (M : ℝ) + Real.log 2 := by
        have h1 : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ 2 * M)
        have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (M + 1 : ℕ)) h1
        rw [Real.log_mul (by norm_num) (by positivity)] at h2
        linarith
      have hlog23 : 3 * Real.log 2 ≤ 2 * Real.log (M : ℝ) := by
        have h89 : (2 : ℝ) ^ 3 ≤ (M : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 2 ^ 3 ≤ M ^ 2)
        have h2 := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 3) h89
        rwa [Real.log_pow, Real.log_pow] at h2
      have hfrac : 6 * (Real.log (N : ℝ) - Real.log (M : ℝ)) / Real.log (M : ℝ) ≤ 14 := by
        rw [div_le_iff₀ hlogM_pos]
        linarith
      linarith
    · have hempty : (Finset.Ioc M N).filter Nat.Prime = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and]
        intro h1 _; omega
      rw [hempty, Finset.sum_empty]
      norm_num

/-- **Turán–Kubilius Inequality**:
For any strongly additive arithmetic function `f : ℕ → ℝ` and any `N ≥ 1`,
`(1 / N) * ∑_{n=1}^N (f n - A(N))^2 ≤ 68 * B(N)^2`. -/
theorem turan_kubilius {f : ℕ → ℝ} (hf : IsStronglyAdditive f) {N : ℕ} (hN : 1 ≤ N) :
    (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (f n - meanProxy f N) ^ 2 ≤
    68 * varProxySq f N := by
  have hNpos : (0 : ℝ) < N := by positivity
  let M : ℕ := Nat.sqrt N
  let P₁ : Finset ℕ := (primesUpTo N).filter (fun p => p ≤ M)
  let P₂ : Finset ℕ := (primesUpTo N).filter (fun p => M < p)
  have hP_union : primesUpTo N = P₁ ∪ P₂ := by
    ext p; simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter]
    by_cases hp : p ≤ M <;> simp [hp]
    intro _; omega
  have hP_disj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  let f₁ : ℕ → ℝ := fun n => ∑ p ∈ P₁.filter (fun p => p ∣ n), f p
  let f₂ : ℕ → ℝ := fun n => ∑ p ∈ P₂.filter (fun p => p ∣ n), f p
  let A₁ : ℝ := ∑ p ∈ P₁, f p / (p : ℝ)
  let A₂ : ℝ := ∑ p ∈ P₂, f p / (p : ℝ)
  have hf_split : ∀ n ∈ Finset.Icc 1 N, f n = f₁ n + f₂ n := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [stronglyAdditive_eq_sum_primeFactors hf n hn1]
    have hpf_sub : n.primeFactors ⊆ primesUpTo N := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ N := le_trans (Nat.le_of_dvd (by omega) hp_dvd) hnN
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_lt.le, hp_le⟩, hp_pr⟩
    have hpf_eq : n.primeFactors =
        P₁.filter (fun p => p ∣ n) ∪ P₂.filter (fun p => p ∣ n) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, P₁, P₂, primesUpTo, Finset.mem_Icc]
      constructor
      · intro hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hp_le : p ≤ N := le_trans (Nat.le_of_dvd (by omega) hp_dvd) hnN
        by_cases hpM : p ≤ M
        · left; exact ⟨⟨⟨⟨hp_pr.one_lt.le, hp_le⟩, hp_pr⟩, hpM⟩, hp_dvd⟩
        · right; exact ⟨⟨⟨⟨hp_pr.one_lt.le, hp_le⟩, hp_pr⟩, not_le.mp hpM⟩, hp_dvd⟩
      · rintro (⟨⟨⟨⟨_, _⟩, hp_pr⟩, _⟩, hp_dvd⟩ | ⟨⟨⟨⟨_, _⟩, hp_pr⟩, _⟩, hp_dvd⟩) <;>
          exact Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩
    have hdisj' : Disjoint (P₁.filter (fun p => p ∣ n)) (P₂.filter (fun p => p ∣ n)) :=
      Finset.disjoint_filter_filter hP_disj
    rw [hpf_eq, Finset.sum_union hdisj']
  have hA_split : meanProxy f N = A₁ + A₂ := by
    unfold meanProxy
    rw [hP_union, Finset.sum_union hP_disj]
  -- Bound 1: `∑_{n=1}^N (f₁ n - A₁)^2 ≤ 2 * N * B(N)^2`.
  have hbound1 : ∑ n ∈ Finset.Icc 1 N, (f₁ n - A₁) ^ 2 ≤ 2 * (N : ℝ) * varProxySq f N := by
    -- Write `f₁ n - A₁ = ∑ p ∈ P₁, f p * (δ p n - 1 / p)`.
    let δ : ℕ → ℕ → ℝ := fun p n => if p ∣ n then 1 else 0
    have hdiff_eq : ∀ n, f₁ n - A₁ = ∑ p ∈ P₁, f p * (δ p n - 1 / (p : ℝ)) := by
      intro n
      have hf1_eq : f₁ n = ∑ p ∈ P₁, f p * δ p n := by
        dsimp only [f₁, δ]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs <;> ring
      have hA1_eq : A₁ = ∑ p ∈ P₁, f p * (1 / (p : ℝ)) := by
        apply Finset.sum_congr rfl; intro p _; ring
      rw [hf1_eq, hA1_eq, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro p _; ring
    -- Expand `∑_{n=1}^N (∑_{p ∈ P₁} f p * (δ p n - 1 / p))^2`.
    have hexpand : ∑ n ∈ Finset.Icc 1 N, (f₁ n - A₁) ^ 2 =
        ∑ p ∈ P₁, ∑ q ∈ P₁, f p * f q *
          ∑ n ∈ Finset.Icc 1 N, (δ p n - 1 / (p : ℝ)) * (δ q n - 1 / (q : ℝ)) := by
      calc ∑ n ∈ Finset.Icc 1 N, (f₁ n - A₁) ^ 2
          = ∑ n ∈ Finset.Icc 1 N,
              (∑ p ∈ P₁, f p * (δ p n - 1 / (p : ℝ))) *
              (∑ q ∈ P₁, f q * (δ q n - 1 / (q : ℝ))) := by
              apply Finset.sum_congr rfl; intro n _; rw [hdiff_eq n, sq]
        _ = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ P₁, ∑ q ∈ P₁,
              f p * f q * ((δ p n - 1 / (p : ℝ)) * (δ q n - 1 / (q : ℝ))) := by
              apply Finset.sum_congr rfl; intro n _
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro p _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro q _; ring
        _ = ∑ p ∈ P₁, ∑ q ∈ P₁, f p * f q *
              ∑ n ∈ Finset.Icc 1 N, (δ p n - 1 / (p : ℝ)) * (δ q n - 1 / (q : ℝ)) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro p _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro q _
              rw [Finset.mul_sum]
    -- Helper: `∑ n ∈ Icc 1 N, δ d n = (N / d : ℕ)`.
    have hsum_delta : ∀ d : ℕ, 1 ≤ d → ∑ n ∈ Finset.Icc 1 N, δ d n = ((N / d : ℕ) : ℝ) := by
      intro d hd
      dsimp only [δ]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hcard : ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
        have himg : (Finset.Icc 1 N).filter (fun n => d ∣ n) =
            (Finset.Icc 1 (N / d)).image (fun k => d * k) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨⟨hn1, hnN⟩, k, rfl⟩
            refine ⟨k, ⟨?_, ?_⟩, rfl⟩
            · by_contra h0
              have : k = 0 := by omega
              subst this
              omega
            · exact Nat.le_div_iff_mul_le hd |>.mpr (by linarith)
          · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
            refine ⟨⟨by nlinarith, ?_⟩, k, rfl⟩
            calc d * k ≤ d * (N / d) := Nat.mul_le_mul_left d hkN
              _ ≤ N := Nat.mul_div_le N d
        rw [himg, Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ (by omega) h),
          Nat.card_Icc, Nat.add_sub_cancel]
      exact hcard
    -- Diagonal terms `p = q`: `∑ n, (δ p n - 1/p)^2 ≤ N / p + 1` (actually `≤ N / p`!).
    have hdiag : ∀ p ∈ P₁,
        ∑ n ∈ Finset.Icc 1 N, (δ p n - 1 / (p : ℝ)) * (δ p n - 1 / (p : ℝ)) ≤
        (N : ℝ) / (p : ℝ) + 1 := by
      intro p hp
      have hp_pr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hp1 : 1 ≤ p := hp_pr.one_lt.le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hexp : ∀ n, (δ p n - 1 / (p : ℝ)) * (δ p n - 1 / (p : ℝ)) =
          (1 - 2 / (p : ℝ)) * δ p n + 1 / ((p : ℝ) ^ 2) := by
        intro n
        dsimp only [δ]
        split_ifs <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_delta p hp1,
        Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hdiv_le : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        exact_mod_cast Nat.div_mul_le_self N p
      have hdiv_gt : (N : ℝ) / (p : ℝ) - 1 < ((N / p : ℕ) : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hp_pos]
        have hlt := Nat.lt_div_mul_add hp1 (a := N)
        have : (N : ℝ) < ((N / p : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) := by
          exact_mod_cast (by linarith : N < (N / p) * p + p)
        linarith
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have h1m2 : 0 ≤ 1 - 2 / (p : ℝ) := by
        rw [sub_nonneg, div_le_one hp_pos]; exact hp2
      calc (1 - 2 / (p : ℝ)) * ((N / p : ℕ) : ℝ) + (N : ℝ) * (1 / (p : ℝ) ^ 2)
          ≤ (1 - 2 / (p : ℝ)) * ((N : ℝ) / (p : ℝ)) + (N : ℝ) * (1 / (p : ℝ) ^ 2) := by
            linarith [mul_le_mul_of_nonneg_left hdiv_le h1m2]
        _ = (N : ℝ) / (p : ℝ) - (N : ℝ) / (p : ℝ) ^ 2 := by field_simp; ring
        _ ≤ (N : ℝ) / (p : ℝ) + 1 := by
            have : 0 ≤ (N : ℝ) / (p : ℝ) ^ 2 := by positivity
            linarith
    -- Off-diagonal terms `p ≠ q`: `|∑ n, (δ p n - 1/p)(δ q n - 1/q)| ≤ 1`.
    have hoff : ∀ p ∈ P₁, ∀ q ∈ P₁, p ≠ q →
        |∑ n ∈ Finset.Icc 1 N, (δ p n - 1 / (p : ℝ)) * (δ q n - 1 / (q : ℝ))| ≤ 1 := by
      intro p hp q hq hpq
      have hp_pr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hq_pr : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have hp1 : 1 ≤ p := hp_pr.one_lt.le
      have hq1 : 1 ≤ q := hq_pr.one_lt.le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hcop : Nat.Coprime p q :=
        (hp_pr.coprime_iff_not_dvd).mpr fun h => hpq (hq_pr.dvd_iff_eq hp_pr.ne_one |>.mp h).symm
      have hprod_delta : ∀ n, δ p n * δ q n = δ (p * q) n := by
        intro n; dsimp only [δ]
        by_cases h1 : p ∣ n <;> by_cases h2 : q ∣ n
        · have h12 : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd h1 h2
          simp [h1, h2, h12]
        · have h12 : ¬ p * q ∣ n := fun h => h2 (dvd_trans (dvd_mul_left q p) h)
          simp [h1, h2, h12]
        · have h12 : ¬ p * q ∣ n := fun h => h1 (dvd_trans (dvd_mul_right p q) h)
          simp [h1, h2, h12]
        · have h12 : ¬ p * q ∣ n := fun h => h1 (dvd_trans (dvd_mul_right p q) h)
          simp [h1, h2, h12]
      have hexp : ∀ n, (δ p n - 1 / (p : ℝ)) * (δ q n - 1 / (q : ℝ)) =
          δ (p * q) n - (1 / (q : ℝ)) * δ p n - (1 / (p : ℝ)) * δ q n +
            1 / ((p : ℝ) * (q : ℝ)) := by
        intro n; rw [← hprod_delta n]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum_delta (p * q) (by nlinarith), hsum_delta p hp1, hsum_delta q hq1,
        Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have h_pq_le : ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((p : ℝ) * (q : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hp_pos hq_pos)]
        exact_mod_cast Nat.div_mul_le_self N (p * q)
      have h_pq_gt : (N : ℝ) / ((p : ℝ) * (q : ℝ)) - 1 < ((N / (p * q) : ℕ) : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (mul_pos hp_pos hq_pos)]
        have hlt : N < (N / (p * q) + 1) * (p * q) := by
          linarith [Nat.lt_div_mul_add (by nlinarith : 0 < p * q) (a := N)]
        exact_mod_cast hlt
      have h_p_le : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self N p
      have h_p_gt : (N : ℝ) / (p : ℝ) - 1 < ((N / p : ℕ) : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hp_pos]
        have hlt : N < (N / p + 1) * p := by
          linarith [Nat.lt_div_mul_add (by omega : 0 < p) (a := N)]
        exact_mod_cast hlt
      have h_q_le : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos]; exact_mod_cast Nat.div_mul_le_self N q
      have h_q_gt : (N : ℝ) / (q : ℝ) - 1 < ((N / q : ℕ) : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hq_pos]
        have hlt : N < (N / q + 1) * q := by
          linarith [Nat.lt_div_mul_add (by omega : 0 < q) (a := N)]
        exact_mod_cast hlt
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
      have h1p : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
      have h1q : 1 / (q : ℝ) ≤ 1 / 2 := by gcongr
      have hcancel : (N : ℝ) / ((p : ℝ) * (q : ℝ)) - 1 / (q : ℝ) * ((N : ℝ) / (p : ℝ)) -
          1 / (p : ℝ) * ((N : ℝ) / (q : ℝ)) + (N : ℝ) * (1 / ((p : ℝ) * (q : ℝ))) = 0 := by
        field_simp; ring
      have h1 : 0 ≤ (1 / (q : ℝ)) * ((N : ℝ) / (p : ℝ) - ((N / p : ℕ) : ℝ)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr h_p_le)
      have h2 : 0 ≤ (1 / (p : ℝ)) * ((N : ℝ) / (q : ℝ) - ((N / q : ℕ) : ℝ)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr h_q_le)
      have h3 : (1 / (q : ℝ)) * ((N : ℝ) / (p : ℝ) - ((N / p : ℕ) : ℝ)) ≤ 1 / 2 := by
        have hlt : (N : ℝ) / (p : ℝ) - ((N / p : ℕ) : ℝ) ≤ 1 := by linarith
        calc (1 / (q : ℝ)) * ((N : ℝ) / (p : ℝ) - ((N / p : ℕ) : ℝ))
            ≤ (1 / 2) * 1 := mul_le_mul h1q hlt (sub_nonneg.mpr h_p_le) (by norm_num)
          _ = 1 / 2 := mul_one _
      have h4 : (1 / (p : ℝ)) * ((N : ℝ) / (q : ℝ) - ((N / q : ℕ) : ℝ)) ≤ 1 / 2 := by
        have hlt : (N : ℝ) / (q : ℝ) - ((N / q : ℕ) : ℝ) ≤ 1 := by linarith
        calc (1 / (p : ℝ)) * ((N : ℝ) / (q : ℝ) - ((N / q : ℕ) : ℝ))
            ≤ (1 / 2) * 1 := mul_le_mul h1p hlt (sub_nonneg.mpr h_q_le) (by norm_num)
          _ = 1 / 2 := mul_one _
      rw [abs_le]
      constructor
      · linarith
      · linarith
    -- Combine diagonal and off-diagonal bounds:
    have hcomb : ∑ n ∈ Finset.Icc 1 N, (f₁ n - A₁) ^ 2 ≤
        (N : ℝ) * (∑ p ∈ P₁, (f p) ^ 2 / (p : ℝ)) + (∑ p ∈ P₁, |f p|) ^ 2 := by
      rw [hexpand]
      calc ∑ p ∈ P₁, ∑ q ∈ P₁, f p * f q *
              ∑ n ∈ Finset.Icc 1 N, (δ p n - 1 / (p : ℝ)) * (δ q n - 1 / (q : ℝ))
          ≤ ∑ p ∈ P₁, ∑ q ∈ P₁,
              (if p = q then (f p) ^ 2 * ((N : ℝ) / (p : ℝ) + 1)
               else |f p| * |f q|) := by
            refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
            split_ifs with heq
            · subst heq
              have hsq : f p * f p = (f p) ^ 2 := by ring
              rw [hsq]
              exact mul_le_mul_of_nonneg_left (hdiag p hp) (sq_nonneg _)
            · have h1 := hoff p hp q hq heq
              have h2 : f p * f q *
                  ∑ n ∈ Finset.Icc 1 N, (δ p n - 1 / (p : ℝ)) * (δ q n - 1 / (q : ℝ)) ≤
                  |f p * f q *
                  ∑ n ∈ Finset.Icc 1 N, (δ p n - 1 / (p : ℝ)) * (δ q n - 1 / (q : ℝ))| :=
                le_abs_self _
              rw [abs_mul, abs_mul] at h2
              have h3 : |f p| * |f q| *
                  |∑ n ∈ Finset.Icc 1 N, (δ p n - 1 / (p : ℝ)) * (δ q n - 1 / (q : ℝ))| ≤
                  |f p| * |f q| * 1 :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              linarith
        _ = (N : ℝ) * (∑ p ∈ P₁, (f p) ^ 2 / (p : ℝ)) + (∑ p ∈ P₁, |f p|) ^ 2 := by
            have hsplit_if : ∀ p ∈ P₁, ∑ q ∈ P₁,
                (if p = q then (f p) ^ 2 * ((N : ℝ) / (p : ℝ) + 1) else |f p| * |f q|) =
                (f p) ^ 2 * ((N : ℝ) / (p : ℝ)) + ∑ q ∈ P₁, |f p| * |f q| := by
              intro p hp
              have h1 : ∀ q ∈ P₁,
                  (if p = q then (f p) ^ 2 * ((N : ℝ) / (p : ℝ) + 1) else |f p| * |f q|) =
                  |f p| * |f q| + (if p = q then (f p) ^ 2 * ((N : ℝ) / (p : ℝ)) else 0) := by
                intro q _
                split_ifs with h
                · subst h; rw [← sq_abs (f p)]; ring
                · ring
              rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
              simp [hp]
              ring
            rw [Finset.sum_congr rfl hsplit_if, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · apply Finset.sum_congr rfl; intro p _; ring
            · rw [sq, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro p _
              rw [Finset.mul_sum]
    -- Now bound `(∑ p ∈ P₁, |f p|) ^ 2 ≤ (N : ℝ) * varProxySq f N` via Cauchy-Schwarz!
    have hcs1 : (∑ p ∈ P₁, |f p|) ^ 2 ≤ (∑ p ∈ P₁, (f p) ^ 2 / (p : ℝ)) * (∑ p ∈ P₁, (p : ℝ)) := by
      have hsq : ∑ p ∈ P₁, |f p| = ∑ p ∈ P₁, (|f p| / Real.sqrt (p : ℝ)) * Real.sqrt (p : ℝ) := by
        apply Finset.sum_congr rfl; intro p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          have hp_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          exact Nat.cast_pos.mpr hp_pr.pos
        rw [div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hp_pos)]
      rw [hsq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq P₁
        (fun p => |f p| / Real.sqrt (p : ℝ)) (fun p => Real.sqrt (p : ℝ))
      have hL : ∑ p ∈ P₁, (|f p| / Real.sqrt (p : ℝ)) ^ 2 = ∑ p ∈ P₁, (f p) ^ 2 / (p : ℝ) := by
        apply Finset.sum_congr rfl; intro p hp
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by positivity
        rw [div_pow, sq_abs, Real.sq_sqrt hp_nn]
      have hR : ∑ p ∈ P₁, (Real.sqrt (p : ℝ)) ^ 2 = ∑ p ∈ P₁, (p : ℝ) := by
        apply Finset.sum_congr rfl; intro p _
        exact Real.sq_sqrt (by positivity)
      rwa [hL, hR] at hcs
    have hsum_p_le : ∑ p ∈ P₁, (p : ℝ) ≤ (N : ℝ) := by
      have hsub : P₁ ⊆ Finset.Icc 1 M := fun p hp => by
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        have h2 := (Finset.mem_filter.mp hp).2
        exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      have hle1 : ∑ p ∈ P₁, p ≤ ∑ k ∈ Finset.Icc 1 M, k :=
        Finset.sum_le_sum_of_subset hsub
      have hsum_Icc : 2 * ∑ k ∈ Finset.Icc 1 M, k = M * (M + 1) := by
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]
          ring
      have hM2 : M * M ≤ N := Nat.sqrt_le N
      have hle2 : ∑ k ∈ Finset.Icc 1 M, k ≤ N := by
        -- Wait: `M * (M + 1) / 2 ≤ M^2 ≤ N` when `M ≥ 1`! For `M = 0`, `sum = 0 ≤ N`.
        by_cases hM0 : M = 0
        · rw [hM0]; simp
        · have : M + 1 ≤ 2 * M := by omega
          nlinarith
      simpa using Nat.cast_le (α := ℝ).mpr (le_trans hle1 hle2)
    have hvar1_le : ∑ p ∈ P₁, (f p) ^ 2 / (p : ℝ) ≤ varProxySq f N := by
      unfold varProxySq
      rw [hP_union, Finset.sum_union hP_disj]
      have hnn : 0 ≤ ∑ p ∈ P₂, (f p) ^ 2 / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcs1' : (∑ p ∈ P₁, |f p|) ^ 2 ≤ (N : ℝ) * varProxySq f N := by
      calc (∑ p ∈ P₁, |f p|) ^ 2
          ≤ (∑ p ∈ P₁, (f p) ^ 2 / (p : ℝ)) * (∑ p ∈ P₁, (p : ℝ)) := hcs1
        _ ≤ varProxySq f N * (N : ℝ) :=
            mul_le_mul hvar1_le hsum_p_le (Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.sum_nonneg fun _ _ => by positivity)
        _ = (N : ℝ) * varProxySq f N := by ring
    linarith [mul_le_mul_of_nonneg_left hvar1_le (by positivity : (0 : ℝ) ≤ N)]
  -- Bound 2: `∑_{n=1}^N (f₂ n - A₂)^2 ≤ 32 * N * B(N)^2`.
  have hbound2 : ∑ n ∈ Finset.Icc 1 N, (f₂ n - A₂) ^ 2 ≤ 32 * (N : ℝ) * varProxySq f N := by
    -- Each `n ∈ Icc 1 N` has at most ONE prime factor in `P₂`!
    have hf2_sq : ∀ n ∈ Finset.Icc 1 N, (f₂ n) ^ 2 = ∑ p ∈ P₂.filter (fun p => p ∣ n), (f p) ^ 2 := by
      intro n hn
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hcard_le : (P₂.filter (fun p => p ∣ n)).card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
        obtain ⟨hpP, hpn⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqP, hqn⟩ := Finset.mem_filter.mp hq
        have hp_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hpP).1).2
        have hq_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hqP).1).2
        have hpM : M < p := (Finset.mem_filter.mp hpP).2
        have hqM : M < q := (Finset.mem_filter.mp hqP).2
        have hcop : Nat.Coprime p q :=
          (hp_pr.coprime_iff_not_dvd).mpr fun h => hpq (hq_pr.dvd_iff_eq hp_pr.ne_one |>.mp h).symm
        have hmul_dvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpn hqn
        have hmul_le : p * q ≤ N := le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 hmul_dvd) hnN
        have hN_lt : N < (M + 1) * (M + 1) := by simpa [sq, M] using Nat.lt_succ_sqrt' N
        have : (M + 1) * (M + 1) ≤ p * q := Nat.mul_le_mul hpM hqM
        omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with h0 | h1
      · dsimp only [f₂]; rw [Finset.card_eq_zero.mp h0]; simp
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
        simp [f₂, hp]
    have hsum_f2_sq : ∑ n ∈ Finset.Icc 1 N, (f₂ n) ^ 2 ≤ (N : ℝ) * varProxySq f N := by
      calc ∑ n ∈ Finset.Icc 1 N, (f₂ n) ^ 2
          = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ P₂.filter (fun p => p ∣ n), (f p) ^ 2 :=
            Finset.sum_congr rfl hf2_sq
        _ = ∑ p ∈ P₂, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), (f p) ^ 2 := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
        _ ≤ ∑ p ∈ P₂, ((N : ℝ) / (p : ℝ)) * (f p) ^ 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hp1 : 1 ≤ p := hp_pr.one_lt.le
            have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.Icc 1 N).filter (fun n => p ∣ n)).card ≤ N / p := by
              have himg : (Finset.Icc 1 N).filter (fun n => p ∣ n) =
                  (Finset.Icc 1 (N / p)).image (fun k => p * k) := by
                ext n
                simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
                constructor
                · rintro ⟨⟨hn1, hnN⟩, k, rfl⟩
                  refine ⟨k, ⟨?_, ?_⟩, rfl⟩
                  · by_contra h0
                    have : k = 0 := by omega
                    subst this
                    omega
                  · exact Nat.le_div_iff_mul_le hp1 |>.mpr (by linarith)
                · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
                  refine ⟨⟨by nlinarith, ?_⟩, k, rfl⟩
                  calc p * k ≤ p * (N / p) := Nat.mul_le_mul_left p hkN
                    _ ≤ N := Nat.mul_div_le N p
              rw [himg, Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ (by omega) h),
                Nat.card_Icc, Nat.add_sub_cancel]
            have hle : (((Finset.Icc 1 N).filter (fun n => p ∣ n)).card : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
              rw [le_div_iff₀ hp_pos]
              exact_mod_cast le_trans (Nat.mul_le_mul_right p hcard) (Nat.div_mul_le_self N p)
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = (N : ℝ) * ∑ p ∈ P₂, (f p) ^ 2 / (p : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ (N : ℝ) * varProxySq f N := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            unfold varProxySq
            rw [hP_union, Finset.sum_union hP_disj]
            have hnn : 0 ≤ ∑ p ∈ P₁, (f p) ^ 2 / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
            linarith
    -- Now bound `A₂ ^ 2 ≤ 15 * varProxySq f N` using `sum_inv_prime_Ioc_le`!
    have hA2_sq : A₂ ^ 2 ≤ 15 * varProxySq f N := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq P₂
        (fun p => f p / Real.sqrt (p : ℝ)) (fun p => 1 / Real.sqrt (p : ℝ))
      have hA2_eq : ∑ p ∈ P₂, (f p / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) = A₂ := by
        apply Finset.sum_congr rfl; intro p hp
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by positivity
        rw [div_mul_div_comm, mul_one, ← sq, Real.sq_sqrt hp_nn]
      have hL : ∑ p ∈ P₂, (f p / Real.sqrt (p : ℝ)) ^ 2 = ∑ p ∈ P₂, (f p) ^ 2 / (p : ℝ) := by
        apply Finset.sum_congr rfl; intro p hp
        rw [div_pow, Real.sq_sqrt (by positivity)]
      have hR : ∑ p ∈ P₂, (1 / Real.sqrt (p : ℝ)) ^ 2 = ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) := by
        apply Finset.sum_congr rfl; intro p hp
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      rw [hA2_eq, hL, hR] at hcs
      have hinv_le : ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) ≤ 15 := by
        have hP2_sub : P₂ ⊆ (Finset.Ioc M N).filter Nat.Prime := by
          intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp2, (Finset.mem_Icc.mp hpI).2⟩, hpP⟩
        have h1 : ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) ≤
            ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hP2_sub fun _ _ _ => by positivity
        have hNM2 : N ≤ (M + 1) ^ 2 := by
          have := Nat.lt_succ_sqrt' N
          nlinarith
        exact le_trans h1 (sum_inv_prime_Ioc_le hNM2)
      have hvar2_le : ∑ p ∈ P₂, (f p) ^ 2 / (p : ℝ) ≤ varProxySq f N := by
        unfold varProxySq
        rw [hP_union, Finset.sum_union hP_disj]
        have hnn : 0 ≤ ∑ p ∈ P₁, (f p) ^ 2 / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      calc A₂ ^ 2
          ≤ (∑ p ∈ P₂, (f p) ^ 2 / (p : ℝ)) * (∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) := hcs
        _ ≤ varProxySq f N * 15 :=
            mul_le_mul hvar2_le hinv_le (Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.sum_nonneg fun _ _ => by positivity)
        _ = 15 * varProxySq f N := by ring
    calc ∑ n ∈ Finset.Icc 1 N, (f₂ n - A₂) ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N, (2 * (f₂ n) ^ 2 + 2 * A₂ ^ 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          nlinarith [sq_nonneg (f₂ n + A₂)]
      _ = 2 * (∑ n ∈ Finset.Icc 1 N, (f₂ n) ^ 2) + 2 * (N : ℝ) * A₂ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul]
          ring
      _ ≤ 2 * ((N : ℝ) * varProxySq f N) + 2 * (N : ℝ) * (15 * varProxySq f N) := by
          gcongr
      _ = 32 * (N : ℝ) * varProxySq f N := by ring
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have htot : ∑ n ∈ Finset.Icc 1 N, (f n - meanProxy f N) ^ 2 ≤ 68 * (N : ℝ) * varProxySq f N := by
    calc ∑ n ∈ Finset.Icc 1 N, (f n - meanProxy f N) ^ 2
        = ∑ n ∈ Finset.Icc 1 N, ((f₁ n - A₁) + (f₂ n - A₂)) ^ 2 := by
          apply Finset.sum_congr rfl; intro n hn
          rw [hf_split n hn, hA_split]; ring_nf
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (2 * (f₁ n - A₁) ^ 2 + 2 * (f₂ n - A₂) ^ 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          nlinarith [sq_nonneg ((f₁ n - A₁) - (f₂ n - A₂))]
      _ = 2 * (∑ n ∈ Finset.Icc 1 N, (f₁ n - A₁) ^ 2) +
          2 * (∑ n ∈ Finset.Icc 1 N, (f₂ n - A₂) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (2 * (N : ℝ) * varProxySq f N) + 2 * (32 * (N : ℝ) * varProxySq f N) := by
          gcongr
      _ = 68 * (N : ℝ) * varProxySq f N := by ring
  rw [one_div_mul_eq_div, div_le_iff₀ hNpos]
  linarith

/-- **Turán–Kubilius Inequality for `ω(n)`**:
For every `N ≥ 1`, `(1 / N) * ∑_{n=1}^N (ω(n) - A_ω(N))^2 ≤ 68 * A_ω(N)`
(since `B_ω(N)^2 = A_ω(N)`). -/
theorem turan_kubilius_omega {N : ℕ} (hN : 1 ≤ N) :
    (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ((omega n : ℝ) - meanProxy (fun _ => 1) N) ^ 2 ≤
    68 * meanProxy (fun _ => 1) N := by
  have h1 := turan_kubilius omega_isStronglyAdditive hN
  have hA : meanProxy (fun n => (omega n : ℝ)) N = meanProxy (fun _ => 1) N := by
    unfold meanProxy
    apply Finset.sum_congr rfl; intro p hp
    have hp_pr := (Finset.mem_filter.mp hp).2
    have homega : omega p = 1 := by
      unfold omega; rw [hp_pr.primeFactors]; simp
    dsimp only; rw [homega]; simp
  have hB : varProxySq (fun n => (omega n : ℝ)) N = meanProxy (fun _ => 1) N := by
    unfold varProxySq meanProxy
    apply Finset.sum_congr rfl; intro p hp
    have hp_pr := (Finset.mem_filter.mp hp).2
    have homega : omega p = 1 := by
      unfold omega; rw [hp_pr.primeFactors]; simp
    dsimp only; rw [homega]; simp
  rwa [hA, hB] at h1

/-- **Hardy–Ramanujan Normal Order Corollary**:
For every `N ≥ 1` and `ε > 0`, the proportion of integers `n ∈ {1, ..., N}` with
`|ω(n) - A_ω(N)| ≥ ε * A_ω(N)` is at most `68 / (ε^2 * A_ω(N))` (whenever `A_ω(N) > 0`). -/
theorem hardy_ramanujan_normal_order {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε)
    (hA_pos : 0 < meanProxy (fun _ => 1) N) :
    (((Finset.Icc 1 N).filter (fun n =>
      ε * meanProxy (fun _ => 1) N ≤ |(omega n : ℝ) - meanProxy (fun _ => 1) N|)).card : ℝ) /
      (N : ℝ) ≤
    68 / (ε ^ 2 * meanProxy (fun _ => 1) N) := by
  let A := meanProxy (fun _ => 1) N
  let S := (Finset.Icc 1 N).filter (fun n => ε * A ≤ |(omega n : ℝ) - A|)
  have htk := turan_kubilius_omega hN
  have hsum_ge : (S.card : ℝ) * (ε * A) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, ((omega n : ℝ) - A) ^ 2 := by
    calc (S.card : ℝ) * (ε * A) ^ 2
        = ∑ _n ∈ S, (ε * A) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S, ((omega n : ℝ) - A) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have h := (Finset.mem_filter.mp hn).2
          rw [← sq_abs ((omega n : ℝ) - A)]
          exact pow_le_pow_left₀ (mul_nonneg (le_of_lt hε) (le_of_lt hA_pos)) h 2
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ((omega n : ℝ) - A) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1 : ((S.card : ℝ) / (N : ℝ)) * (ε * A) ^ 2 ≤ 68 * A := by
    calc ((S.card : ℝ) / (N : ℝ)) * (ε * A) ^ 2
        = (1 / (N : ℝ)) * ((S.card : ℝ) * (ε * A) ^ 2) := by ring
      _ ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ((omega n : ℝ) - A) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      _ ≤ 68 * A := htk
  have hden : 0 < (ε * A) ^ 2 := pow_pos (mul_pos hε hA_pos) 2
  rw [le_div_iff₀ (mul_pos (pow_pos hε 2) hA_pos)]
  have h2 : ((S.card : ℝ) / (N : ℝ)) * (ε ^ 2 * A) * A ≤ (68 * A) := by
    calc ((S.card : ℝ) / (N : ℝ)) * (ε ^ 2 * A) * A
        = ((S.card : ℝ) / (N : ℝ)) * (ε * A) ^ 2 := by ring
      _ ≤ 68 * A := h1
  exact le_of_mul_le_mul_right h2 hA_pos

end TuranKubilius
