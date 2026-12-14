module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Zeilberger-Bressoud q-Dyson Theorem

This file formalizes the Zeilberger-Bressoud q-Dyson constant term identity:
for any `n : ℕ`, `a : Fin n → ℕ`, commutative ring `R`, and `q : R`,
the constant term of the Laurent polynomial
`∏ i < j, (x_i / x_j; q)_{a_i} * (q * x_j / x_i; q)_{a_j}`
equals the q-multinomial coefficient `[∑ i, a i; a]_q`, and satisfies
`(∏ i, (q; q)_{a_i}) * CT = (q; q)_{∑ i, a i}`.

We follow the polynomial / Lagrange-interpolation proof of Karolyi and Nagy (2014),
and deduce Dyson's constant term theorem at `q = 1` as a corollary.
-/

namespace ZeilbergerBressoud

@[expose] public section

section qAnalogues

variable {R : Type*} [CommRing R]

/-- The finite q-Pochhammer symbol `(z; q)_k = ∏_{r=0}^{k-1} (1 - z * q^r)`. -/
def qPochhammer (z q : R) (k : ℕ) : R :=
  ∏ r ∈ Finset.range k, (1 - z * q ^ r)

@[simp]
theorem qPochhammer_zero (z q : R) : qPochhammer z q 0 = 1 := by
  simp [qPochhammer]

theorem qPochhammer_succ (z q : R) (k : ℕ) :
    qPochhammer z q (k + 1) = qPochhammer z q k * (1 - z * q ^ k) := by
  simp [qPochhammer, Finset.prod_range_succ]

theorem qPochhammer_self_succ (q : R) (k : ℕ) :
    qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q ^ (k + 1)) := by
  rw [qPochhammer_succ, pow_succ']

theorem qPochhammer_map {S : Type*} [CommRing S] (f : R →+* S) (z q : R) (k : ℕ) :
    f (qPochhammer z q k) = qPochhammer (f z) (f q) k := by
  simp [qPochhammer, map_prod]

/-- The q-integer `[k]_q = ∑_{j=0}^{k-1} q^j`. -/
def qBracket (q : R) (k : ℕ) : R :=
  ∑ j ∈ Finset.range k, q ^ j

@[simp]
theorem qBracket_zero (q : R) : qBracket q 0 = 0 := by
  simp [qBracket]

@[simp]
theorem qBracket_one_eval (k : ℕ) : qBracket (1 : R) k = k := by
  simp [qBracket]

theorem qBracket_map {S : Type*} [CommRing S] (f : R →+* S) (q : R) (k : ℕ) :
    f (qBracket q k) = qBracket (f q) k := by
  simp [qBracket, map_sum]

theorem one_sub_mul_qBracket (q : R) (k : ℕ) :
    (1 - q) * qBracket q k = 1 - q ^ k := by
  induction k with
  | zero => simp [qBracket]
  | succ k ih =>
    rw [qBracket, Finset.sum_range_succ, mul_add, ← qBracket, ih, pow_succ]
    ring

/-- The q-factorial `[k]_q! = ∏_{j=0}^{k-1} [j + 1]_q`. -/
def qFactorial (q : R) (k : ℕ) : R :=
  ∏ j ∈ Finset.range k, qBracket q (j + 1)

@[simp]
theorem qFactorial_zero (q : R) : qFactorial q 0 = 1 := by
  simp [qFactorial]

theorem qFactorial_succ (q : R) (k : ℕ) :
    qFactorial q (k + 1) = qFactorial q k * qBracket q (k + 1) := by
  simp [qFactorial, Finset.prod_range_succ]

theorem qFactorial_map {S : Type*} [CommRing S] (f : R →+* S) (q : R) (k : ℕ) :
    f (qFactorial q k) = qFactorial (f q) k := by
  simp [qFactorial, map_prod, qBracket_map]

@[simp]
theorem qFactorial_one_eval (k : ℕ) : qFactorial (1 : R) k = (k.factorial : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qFactorial_succ, ih, qBracket_one_eval, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

theorem one_sub_pow_mul_qFactorial (q : R) (k : ℕ) :
    (1 - q) ^ k * qFactorial q k = qPochhammer q q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, qFactorial_succ, qPochhammer_self_succ]
    calc ((1 - q) ^ k * (1 - q)) * (qFactorial q k * qBracket q (k + 1))
        = ((1 - q) ^ k * qFactorial q k) * ((1 - q) * qBracket q (k + 1)) := by ring
      _ = qPochhammer q q k * (1 - q ^ (k + 1)) := by rw [ih, one_sub_mul_qBracket]

/-- The q-binomial coefficient defined via the q-Pascal recurrence. -/
def qBinomial (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => q ^ (k + 1) * qBinomial q n (k + 1) + qBinomial q n k

@[simp]
theorem qBinomial_zero_right (q : R) (n : ℕ) : qBinomial q n 0 = 1 := by
  cases n <;> simp [qBinomial]

@[simp]
theorem qBinomial_zero_succ (q : R) (k : ℕ) : qBinomial q 0 (k + 1) = 0 := by
  simp [qBinomial]

theorem qBinomial_succ_succ (q : R) (n k : ℕ) :
    qBinomial q (n + 1) (k + 1) = q ^ (k + 1) * qBinomial q n (k + 1) + qBinomial q n k :=
  rfl

theorem qBinomial_map {S : Type*} [CommRing S] (f : R →+* S) (q : R) (n k : ℕ) :
    f (qBinomial q n k) = qBinomial (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [qBinomial_succ_succ, ih]

theorem qBinomial_eq_zero_of_lt (q : R) {n k : ℕ} (h : n < k) : qBinomial q n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [qBinomial_succ_succ, ih (by omega), ih (by omega)]
      simp

@[simp]
theorem qBinomial_self (q : R) (n : ℕ) : qBinomial q n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qBinomial_succ_succ, qBinomial_eq_zero_of_lt q (Nat.lt_succ_self n), ih]
    simp

theorem qBinomial_one_eval (n k : ℕ) : qBinomial (1 : R) n k = (Nat.choose n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinomial_succ_succ, one_pow, one_mul, ih (k + 1), ih k, Nat.choose_succ_succ,
        Nat.cast_add, add_comm]

theorem qBracket_add_mul_qPow (q : R) (a b : ℕ) :
    q ^ a * qBracket q b + qBracket q a = qBracket q (a + b) := by
  simp only [qBracket, Finset.mul_sum, ← pow_add]
  rw [add_comm, ← Finset.sum_range_add]

private theorem qBracket_X_ne_zero {m : ℕ} (hm : 0 < m) :
    qBracket (Polynomial.X : Polynomial ℤ) m ≠ 0 := by
  intro h
  have hev := congrArg (Polynomial.eval 1) h
  have h1 : Polynomial.eval (1 : ℤ) (qBracket Polynomial.X m) = (m : ℤ) := by
    rw [← Polynomial.coe_evalRingHom, qBracket_map]
    simp
  rw [hev, Polynomial.eval_zero] at h1
  omega

private theorem qBinomial_mul_qFactorial_X {n k : ℕ} (hk : k ≤ n) :
    qBinomial (Polynomial.X : Polynomial ℤ) n k * qFactorial Polynomial.X k *
      qFactorial Polynomial.X (n - k) = qFactorial Polynomial.X n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinomial_succ_succ, Nat.succ_sub_succ]
      by_cases hkn : k + 1 ≤ n
      · let qX : Polynomial ℤ := Polynomial.X
        have h1 : qBinomial qX n (k + 1) * qFactorial qX (k + 1) *
            qFactorial qX (n - (k + 1)) = qFactorial qX n := ih hkn
        have h2 : qBinomial qX n k * qFactorial qX k *
            qFactorial qX (n - k) = qFactorial qX n := ih (Nat.le_of_succ_le hkn)
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hnz : qBracket qX (n - k) ≠ 0 := qBracket_X_ne_zero (by omega)
        apply mul_right_cancel₀ hnz
        have hfac : qFactorial qX (n - k) =
            qFactorial qX (n - (k + 1)) * qBracket qX (n - k) := by
          rw [hsub, qFactorial_succ, ← hsub]
        have hmul2 : qBinomial qX n k * qFactorial qX (k + 1) * qFactorial qX (n - k) =
            qFactorial qX n * qBracket qX (k + 1) := by
          rw [qFactorial_succ]
          calc qBinomial qX n k * (qFactorial qX k * qBracket qX (k + 1)) * qFactorial qX (n - k)
              = (qBinomial qX n k * qFactorial qX k * qFactorial qX (n - k)) *
                  qBracket qX (k + 1) := by ring
            _ = qFactorial qX n * qBracket qX (k + 1) := by rw [h2]
        calc (qX ^ (k + 1) * qBinomial qX n (k + 1) + qBinomial qX n k) *
              qFactorial qX (k + 1) * qFactorial qX (n - k) * qBracket qX (n - k)
            = qX ^ (k + 1) * (qBinomial qX n (k + 1) * qFactorial qX (k + 1) *
                qFactorial qX (n - (k + 1))) * qBracket qX (n - k) * qBracket qX (n - k) +
              (qBinomial qX n k * qFactorial qX (k + 1) * qFactorial qX (n - k)) *
                qBracket qX (n - k) := by
                rw [hfac]
                ring
          _ = (qX ^ (k + 1) * qFactorial qX n * qBracket qX (n - k) +
                qFactorial qX n * qBracket qX (k + 1)) * qBracket qX (n - k) := by
                rw [h1, hmul2]; ring
          _ = qFactorial qX n * (qX ^ (k + 1) * qBracket qX (n - k) +
                qBracket qX (k + 1)) * qBracket qX (n - k) := by ring
          _ = qFactorial qX n * qBracket qX (n + 1) * qBracket qX (n - k) := by
                rw [qBracket_add_mul_qPow qX (k + 1) (n - k),
                  show k + 1 + (n - k) = n + 1 by omega]
          _ = qFactorial qX (n + 1) * qBracket qX (n - k) := by
                rw [qFactorial_succ]
      · obtain rfl : k = n := by omega
        rw [qBinomial_eq_zero_of_lt _ (Nat.lt_succ_self k)]
        simp

theorem qBinomial_mul_qFactorial (q : R) {n k : ℕ} (hk : k ≤ n) :
    qBinomial q n k * qFactorial q k * qFactorial q (n - k) = qFactorial q n := by
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q)
    (qBinomial_mul_qFactorial_X hk)
  simpa only [map_mul, qBinomial_map, qFactorial_map, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X] using h

theorem qBinomial_mul_qPochhammer (q : R) {n k : ℕ} (hk : k ≤ n) :
    qBinomial q n k * qPochhammer q q k * qPochhammer q q (n - k) = qPochhammer q q n := by
  rw [← one_sub_pow_mul_qFactorial q k, ← one_sub_pow_mul_qFactorial q (n - k),
    ← one_sub_pow_mul_qFactorial q n]
  calc qBinomial q n k * ((1 - q) ^ k * qFactorial q k) *
        ((1 - q) ^ (n - k) * qFactorial q (n - k))
      = ((1 - q) ^ k * (1 - q) ^ (n - k)) *
          (qBinomial q n k * qFactorial q k * qFactorial q (n - k)) := by ring
    _ = (1 - q) ^ n * qFactorial q n := by
        rw [← pow_add, Nat.add_sub_of_le hk, qBinomial_mul_qFactorial q hk]

/-- Partial sum of `a` strictly before index `i`. -/
def partialSum {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), a j

/-- The q-multinomial coefficient `[∑ i, a i; a]_q`, defined as a telescoping
product of q-binomial coefficients. -/
def qMultinomial {n : ℕ} (q : R) (a : Fin n → ℕ) : R :=
  ∏ i : Fin n, qBinomial q (∑ j, a j - partialSum a i) (a i)

theorem qMultinomial_map {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ} (q : R)
    (a : Fin n → ℕ) : f (qMultinomial q a) = qMultinomial (f q) a := by
  simp [qMultinomial, map_prod, qBinomial_map]

private theorem partialSum_add_le {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    partialSum a i + a i ≤ ∑ j, a j := by
  rw [partialSum, add_comm, ← Finset.sum_insert (s := Finset.univ.filter (· < i)) (a := i) (by simp)]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

private theorem qFactorial_ne_zero_X (k : ℕ) :
    qFactorial (Polynomial.X : Polynomial ℤ) k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qFactorial_succ]
    exact mul_ne_zero ih (qBracket_X_ne_zero (Nat.succ_pos k))

private theorem qMultinomial_mul_qFactorial_X {n : ℕ} (a : Fin n → ℕ) :
    qMultinomial (Polynomial.X : Polynomial ℤ) a * ∏ i, qFactorial Polynomial.X (a i) =
      qFactorial Polynomial.X (∑ i, a i) := by
  let qX : Polynomial ℤ := Polynomial.X
  let tail : Fin (n + 1) → ℕ := fun k => ∑ i : Fin n, if k.1 ≤ i.1 then a i else 0
  have htail_zero : tail 0 = ∑ i, a i := by simp [tail]
  have htail_last : tail (Fin.last n) = 0 := by
    simp only [tail, Fin.val_last, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
    intro i
    simp [Nat.not_le_of_lt i.isLt]
  have htail_eq : ∀ i : Fin n, tail i.castSucc = ∑ j, a j - partialSum a i := by
    intro i
    have hsplit : ∑ j : Fin n, a j =
        partialSum a i + tail i.castSucc := by
      rw [partialSum]
      simp only [tail, Fin.val_castSucc, ← Finset.sum_filter (p := fun j : Fin n => i.1 ≤ j.1)]
      rw [← Finset.sum_union]
      · congr 1
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (iff_true_intro (lt_or_ge j i)).symm
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        exact absurd hj1 (not_lt.mpr hj2)
    omega
  have htail_succ : ∀ i : Fin n, tail i.castSucc - a i = tail i.succ := by
    intro i
    have : tail i.castSucc = a i + tail i.succ := by
      simp only [tail, Fin.val_castSucc, Fin.val_succ]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      conv_rhs =>
        rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n))
          (fun j : Fin n => if i.1 + 1 ≤ j.1 then a j else 0) (Finset.mem_univ i)]
      simp only [le_refl, ↓reduceIte, show ¬(i.1 + 1 ≤ i.1) by omega, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hne' : j.1 ≠ i.1 := fun h => hne (Fin.ext h)
      split_ifs <;> omega
    omega
  have hprod : ∀ i : Fin n,
      qBinomial qX (tail i.castSucc) (a i) * qFactorial qX (a i) * qFactorial qX (tail i.succ) =
        qFactorial qX (tail i.castSucc) := by
    intro i
    rw [← htail_succ i]
    refine qBinomial_mul_qFactorial qX ?_
    rw [htail_eq i]
    have := partialSum_add_le a i
    omega
  have hmul : (∏ i : Fin n, qBinomial qX (tail i.castSucc) (a i)) *
      (∏ i : Fin n, qFactorial qX (a i)) * (∏ i : Fin n, qFactorial qX (tail i.succ)) =
      ∏ i : Fin n, qFactorial qX (tail i.castSucc) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hprod i
  have htele : (∏ i : Fin n, qFactorial qX (tail i.castSucc)) * qFactorial qX (tail (Fin.last n)) =
      qFactorial qX (tail 0) * ∏ i : Fin n, qFactorial qX (tail i.succ) := by
    exact (Fin.prod_univ_castSucc (fun k : Fin (n + 1) => qFactorial qX (tail k))).symm.trans
      (Fin.prod_univ_succ (fun k : Fin (n + 1) => qFactorial qX (tail k)))
  rw [htail_last, htail_zero, qFactorial_zero, mul_one] at htele
  have hnz : (∏ i : Fin n, qFactorial qX (tail i.succ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => qFactorial_ne_zero_X _
  apply mul_right_cancel₀ hnz
  calc qMultinomial qX a * (∏ i : Fin n, qFactorial qX (a i)) *
        (∏ i : Fin n, qFactorial qX (tail i.succ))
      = (∏ i : Fin n, qBinomial qX (tail i.castSucc) (a i)) *
          (∏ i : Fin n, qFactorial qX (a i)) * (∏ i : Fin n, qFactorial qX (tail i.succ)) := by
        simp only [qMultinomial, htail_eq, qX]
    _ = ∏ i : Fin n, qFactorial qX (tail i.castSucc) := hmul
    _ = qFactorial qX (∑ i, a i) * ∏ i : Fin n, qFactorial qX (tail i.succ) := htele

theorem qMultinomial_mul_qFactorial {n : ℕ} (q : R) (a : Fin n → ℕ) :
    qMultinomial q a * ∏ i, qFactorial q (a i) = qFactorial q (∑ i, a i) := by
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q)
    (qMultinomial_mul_qFactorial_X a)
  simpa only [map_mul, map_prod, qMultinomial_map, qFactorial_map, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X] using h

theorem qMultinomial_mul_qPochhammer {n : ℕ} (q : R) (a : Fin n → ℕ) :
    qMultinomial q a * ∏ i, qPochhammer q q (a i) = qPochhammer q q (∑ i, a i) := by
  simp only [← one_sub_pow_mul_qFactorial]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc qMultinomial q a * ((1 - q) ^ (∑ i, a i) * ∏ i, qFactorial q (a i))
      = (1 - q) ^ (∑ i, a i) * (qMultinomial q a * ∏ i, qFactorial q (a i)) := by ring
    _ = (1 - q) ^ (∑ i, a i) * qFactorial q (∑ i, a i) := by
        rw [qMultinomial_mul_qFactorial]

theorem qMultinomial_one_eval {n : ℕ} (a : Fin n → ℕ) :
    qMultinomial (1 : R) a = (Nat.multinomial Finset.univ a : R) := by
  have hZ : qMultinomial (1 : ℤ) a = (Nat.multinomial Finset.univ a : ℤ) := by
    have h1 := qMultinomial_mul_qFactorial (1 : ℤ) a
    simp only [qFactorial_one_eval] at h1
    have h2 : ((∏ i, (a i).factorial : ℕ) : ℤ) * (Nat.multinomial Finset.univ a : ℤ) =
        ((∑ i, a i).factorial : ℤ) := by
      exact_mod_cast Nat.multinomial_spec Finset.univ a
    have hnz : (∏ i : Fin n, ((a i).factorial : ℤ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Nat.factorial_ne_zero (a i)
    apply mul_right_cancel₀ hnz
    rw [Nat.cast_prod] at h2
    linarith
  have h := congrArg (Int.castRingHom R) hZ
  simpa only [qMultinomial_map, map_one, Int.coe_castRingHom, Int.cast_natCast] using h

end qAnalogues

section LagrangeNullstellensatz

variable {K : Type*} [Field K] [DecidableEq K]

/-- Univariate Lagrange interpolation coefficient extraction: if `p.natDegree ≤ d` and
`S.card = d + 1`, then the coefficient of `X^d` in `p` is the Lagrange interpolation sum. -/
theorem coeff_eq_lagrange_sum (p : Polynomial K) (S : Finset K) (d : ℕ)
    (hdeg : p.natDegree ≤ d) (hcard : S.card = d + 1) :
    p.coeff d = ∑ s ∈ S, p.eval s / ∏ t ∈ S.erase s, (s - t) := by
  let L : Polynomial K := ∑ s ∈ S,
    Polynomial.C (p.eval s / ∏ t ∈ S.erase s, (s - t)) *
      ∏ t ∈ S.erase s, (Polynomial.X - Polynomial.C t)
  have hLdeg : L.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le S _ fun s hs => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hle : (∑ t ∈ S.erase s, (Polynomial.X - Polynomial.C t).natDegree) ≤
        ∑ _t ∈ S.erase s, 1 :=
      Finset.sum_le_sum fun t _ => Polynomial.natDegree_X_sub_C_le t
    calc ∑ t ∈ S.erase s, (Polynomial.X - Polynomial.C t).natDegree
        ≤ ∑ _t ∈ S.erase s, 1 := hle
      _ = (S.erase s).card := by simp
      _ = d := by rw [Finset.card_erase_of_mem hs, hcard]; omega
  have hdiff_deg : (p - L).natDegree < S.card := by
    rw [hcard]
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le p L) (max_lt_iff.mpr ⟨by omega, by omega⟩)
  have hdiff_eval : ∀ s ∈ S, (p - L).eval s = 0 := by
    intro s hs
    rw [Polynomial.eval_sub, sub_eq_zero]
    have hev : L.eval s = ∑ u ∈ S,
        (p.eval u / ∏ t ∈ S.erase u, (u - t)) * ∏ t ∈ S.erase u, (s - t) := by
      simp only [L, ← Polynomial.coe_evalRingHom, map_sum, map_mul, map_prod, map_sub]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    rw [hev, Finset.sum_eq_single s]
    · have hnz : ∏ t ∈ S.erase s, (s - t) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun t ht => sub_ne_zero.mpr (Finset.ne_of_mem_erase ht).symm
      rw [div_mul_cancel₀ _ hnz]
    · intro u hu hus
      have hmem : s ∈ S.erase u := Finset.mem_erase.mpr ⟨hus.symm, hs⟩
      rw [Finset.prod_eq_zero hmem (sub_self s), mul_zero]
    · intro hns; exact absurd hs hns
  have hpL : p = L :=
    sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (p - L) S
      hdiff_eval hdiff_deg)
  conv_lhs => rw [hpL]
  dsimp only [L]
  rw [← Polynomial.lcoeff_apply (R := K) d, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hmonic : (∏ t ∈ S.erase s, (Polynomial.X - Polynomial.C t)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C t
  have hdeg_s : (∏ t ∈ S.erase s, (Polynomial.X - Polynomial.C t)).natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C t]
    simp [Finset.card_erase_of_mem hs, hcard]
  rw [← hdeg_s]
  have hc : (∏ t ∈ S.erase s, (Polynomial.X - Polynomial.C t)).coeff
      (∏ t ∈ S.erase s, (Polynomial.X - Polynomial.C t)).natDegree = 1 :=
    hmonic.coeff_natDegree
  rw [hc, mul_one]

/-- Multivariate Combinatorial Nullstellensatz coefficient extraction:
if `P.totalDegree ≤ ∑ i, d i` and `(S i).card = d i + 1` for all `i : Fin n`, then the
coefficient of `∏ i, X_i^(d i)` in `P` equals the grid Lagrange interpolation sum. -/
theorem mvCoeff_eq_lagrange_sum {n : ℕ} (P : MvPolynomial (Fin n) K)
    (d : Fin n → ℕ) (S : Fin n → Finset K)
    (hdeg : P.totalDegree ≤ ∑ i, d i) (hcard : ∀ i, (S i).card = d i + 1) :
    P.coeff (Finsupp.equivFunOnFinite.symm d) =
      ∑ c ∈ Fintype.piFinset S,
        MvPolynomial.eval c P / ∏ i : Fin n, ∏ t ∈ (S i).erase (c i), (c i - t) := by
  have hmono : ∀ e ∈ P.support,
      (MvPolynomial.monomial e (1 : K)).coeff (Finsupp.equivFunOnFinite.symm d) =
        ∑ c ∈ Fintype.piFinset S,
          MvPolynomial.eval c (MvPolynomial.monomial e (1 : K)) /
            ∏ i : Fin n, ∏ t ∈ (S i).erase (c i), (c i - t) := by
    intro e he
    have hedeg : ∑ i, e i ≤ ∑ i, d i := by
      have h1 := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
      exact h1.trans hdeg
    have hsum_eq :
        (∑ c ∈ Fintype.piFinset S,
          MvPolynomial.eval c (MvPolynomial.monomial e (1 : K)) /
            ∏ i : Fin n, ∏ t ∈ (S i).erase (c i), (c i - t)) =
          ∏ i : Fin n, ∑ s ∈ S i, s ^ e i / ∏ t ∈ (S i).erase s, (s - t) := by
      simp only [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have hdiv : ∀ c : Fin n → K,
          (∏ i, c i ^ e i) / ∏ i, ∏ t ∈ (S i).erase (c i), (c i - t) =
            ∏ i, (c i ^ e i / ∏ t ∈ (S i).erase (c i), (c i - t)) :=
        fun c => (Finset.prod_div_distrib _ _).symm
      simp_rw [hdiv]
      exact (Finset.prod_univ_sum S (fun i s => s ^ e i / ∏ t ∈ (S i).erase s, (s - t))).symm
    rw [hsum_eq, MvPolynomial.coeff_monomial]
    by_cases hed : e = Finsupp.equivFunOnFinite.symm d
    · subst hed
      simp only [↓reduceIte]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      have hi := coeff_eq_lagrange_sum (Polynomial.X ^ d i) (S i) (d i)
        (Polynomial.natDegree_X_pow_le (d i)) (hcard i)
      simpa using hi.symm
    · simp only [hed, ↓reduceIte]
      have hlt : ∃ i, e i < d i := by
        by_contra h
        push Not at h
        have heq : ∀ i, e i = d i := by
          intro i
          by_contra hne
          have hlt' : d i < e i := lt_of_le_of_ne (h i) (Ne.symm hne)
          have := Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, hlt'⟩
          omega
        exact hed (Finsupp.ext fun i => by simp [heq i])
      obtain ⟨i, hi⟩ := hlt
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have h1 := coeff_eq_lagrange_sum (Polynomial.X ^ e i) (S i) (d i)
        ((Polynomial.natDegree_X_pow_le (e i)).trans (le_of_lt hi)) (hcard i)
      simpa [Polynomial.coeff_X_pow, ne_of_gt hi] using h1.symm
  calc P.coeff (Finsupp.equivFunOnFinite.symm d)
      = ∑ e ∈ P.support, P.coeff e *
          (MvPolynomial.monomial e (1 : K)).coeff (Finsupp.equivFunOnFinite.symm d) := by
        conv_lhs => rw [P.as_sum]
        rw [← MvPolynomial.coeffAddMonoidHom_apply, map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp [MvPolynomial.coeff_monomial, mul_ite]
    _ = ∑ e ∈ P.support, P.coeff e *
          (∑ c ∈ Fintype.piFinset S,
            MvPolynomial.eval c (MvPolynomial.monomial e (1 : K)) /
              ∏ i : Fin n, ∏ t ∈ (S i).erase (c i), (c i - t)) := by
        refine Finset.sum_congr rfl fun e he => by rw [hmono e he]
    _ = ∑ c ∈ Fintype.piFinset S,
          (∑ e ∈ P.support, P.coeff e *
            MvPolynomial.eval c (MvPolynomial.monomial e (1 : K))) /
            ∏ i : Fin n, ∏ t ∈ (S i).erase (c i), (c i - t) := by
        simp only [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
    _ = ∑ c ∈ Fintype.piFinset S,
          MvPolynomial.eval c P / ∏ i : Fin n, ∏ t ∈ (S i).erase (c i), (c i - t) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        conv_rhs => rw [P.as_sum, map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp [MvPolynomial.eval_monomial, mul_comm]

end LagrangeNullstellensatz

section LaurentClearing

variable {R : Type*} [CommRing R]

/-- The Laurent monomial `x_i / x_j` in `AddMonoidAlgebra R (Fin n → ℤ)`. -/
noncomputable def laurentRatio {n : ℕ} (R : Type*) [CommRing R] (i j : Fin n) :
    AddMonoidAlgebra R (Fin n → ℤ) :=
  AddMonoidAlgebra.single (Pi.single i 1 - Pi.single j 1) 1

/-- The Dyson Laurent polynomial
`∏_{i < j} (x_i / x_j; q)_{a_i} (q * x_j / x_i; q)_{a_j}`
in `AddMonoidAlgebra R (Fin n → ℤ)`. -/
noncomputable def dysonLaurent {n : ℕ} (q : R) (a : Fin n → ℕ) :
    AddMonoidAlgebra R (Fin n → ℤ) :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
    qPochhammer (laurentRatio R i j) (AddMonoidAlgebra.single 0 q) (a i) *
      qPochhammer (AddMonoidAlgebra.single 0 q * laurentRatio R j i)
        (AddMonoidAlgebra.single 0 q) (a j)

/-- The constant term of `dysonLaurent q a`. -/
noncomputable def dysonConstTerm {n : ℕ} (q : R) (a : Fin n → ℕ) : R :=
  (dysonLaurent q a).coeff 0

theorem dysonConstTerm_map {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ} (q : R)
    (a : Fin n → ℕ) : f (dysonConstTerm q a) = dysonConstTerm (f q) a := by
  let F : AddMonoidAlgebra R (Fin n → ℤ) →+* AddMonoidAlgebra S (Fin n → ℤ) :=
    AddMonoidAlgebra.mapRingHom (Fin n → ℤ) f
  have hF : F (dysonLaurent q a) = dysonLaurent (f q) a := by
    simp only [dysonLaurent, map_prod, map_mul, qPochhammer_map, laurentRatio]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp [F, AddMonoidAlgebra.mapRingHom_single]
  rw [dysonConstTerm, dysonConstTerm, ← hF]
  simp [F]

/-- The cleared-denominator polynomial
`P(x_1, ..., x_n) = ∏_{i < j} (∏_{r=0}^{a_i-1} (x_j - q^r x_i)) (∏_{s=0}^{a_j-1} (x_i - q^{s+1} x_j))`. -/
noncomputable def dysonPoly {n : ℕ} (q : R) (a : Fin n → ℕ) : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
    (∏ r ∈ Finset.range (a i), (MvPolynomial.X j - MvPolynomial.C (q ^ r) * MvPolynomial.X i)) *
      (∏ s ∈ Finset.range (a j),
        (MvPolynomial.X i - MvPolynomial.C (q ^ (s + 1)) * MvPolynomial.X j))

private theorem mvTotalDegree_finset_prod {ι : Type*} [DecidableEq ι] {n : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add_right ih _)

theorem dysonPoly_totalDegree_le {n : ℕ} (q : R) (a : Fin n → ℕ) :
    (dysonPoly q a).totalDegree ≤ ∑ i : Fin n, (∑ l, a l - a i) := by
  refine (mvTotalDegree_finset_prod _ _).trans ?_
  calc ∑ i : Fin n, (∏ j ∈ Finset.univ.filter (i < ·),
        (∏ r ∈ Finset.range (a i), (MvPolynomial.X j - MvPolynomial.C (q ^ r) * MvPolynomial.X i)) *
          (∏ s ∈ Finset.range (a j),
            (MvPolynomial.X i - MvPolynomial.C (q ^ (s + 1)) * MvPolynomial.X j))).totalDegree
      ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
          ((∏ r ∈ Finset.range (a i),
              (MvPolynomial.X j - MvPolynomial.C (q ^ r) * MvPolynomial.X i)).totalDegree +
            (∏ s ∈ Finset.range (a j),
              (MvPolynomial.X i - MvPolynomial.C (q ^ (s + 1)) * MvPolynomial.X j)).totalDegree) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (mvTotalDegree_finset_prod _ _).trans ?_
        exact Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_mul _ _
    _ ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (a i + a j) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine add_le_add ?_ ?_
        · refine (mvTotalDegree_finset_prod _ _).trans ?_
          calc ∑ r ∈ Finset.range (a i),
                (MvPolynomial.X j - MvPolynomial.C (q ^ r) * MvPolynomial.X i).totalDegree
              ≤ ∑ _r ∈ Finset.range (a i), 1 := by
                refine Finset.sum_le_sum fun r _ => ?_
                refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
                · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
                · calc (MvPolynomial.C (q ^ r) * MvPolynomial.X i).totalDegree
                      ≤ (MvPolynomial.C (q ^ r)).totalDegree + (MvPolynomial.X i).totalDegree :=
                        MvPolynomial.totalDegree_mul _ _
                    _ ≤ 0 + 1 := add_le_add (MvPolynomial.totalDegree_C _).le
                        ((MvPolynomial.totalDegree_monomial_le _ _).trans (by simp))
                    _ = 1 := zero_add 1
            _ = a i := by simp
        · refine (mvTotalDegree_finset_prod _ _).trans ?_
          calc ∑ s ∈ Finset.range (a j),
                (MvPolynomial.X i - MvPolynomial.C (q ^ (s + 1)) * MvPolynomial.X j).totalDegree
              ≤ ∑ _s ∈ Finset.range (a j), 1 := by
                refine Finset.sum_le_sum fun s _ => ?_
                refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
                · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
                · calc (MvPolynomial.C (q ^ (s + 1)) * MvPolynomial.X j).totalDegree
                      ≤ (MvPolynomial.C (q ^ (s + 1))).totalDegree +
                          (MvPolynomial.X j).totalDegree :=
                        MvPolynomial.totalDegree_mul _ _
                    _ ≤ 0 + 1 := add_le_add (MvPolynomial.totalDegree_C _).le
                        ((MvPolynomial.totalDegree_monomial_le _ _).trans (by simp))
                    _ = 1 := zero_add 1
            _ = a j := by simp
    _ = ∑ k : Fin n, (∑ l, a l - a k) := by
        have h1 : ∀ k : Fin n, ∑ l, a l - a k =
            (∑ i ∈ Finset.univ.filter (· < k), a i) +
              (∑ j ∈ Finset.univ.filter (k < ·), a j) := by
          intro k
          have hsub : a k ≤ ∑ l, a l :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          have hsplit : ∑ l : Fin n, a l =
              a k + ((∑ i ∈ Finset.univ.filter (· < k), a i) +
                (∑ j ∈ Finset.univ.filter (k < ·), a j)) := by
            rw [← Finset.sum_union]
            · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
              congr 1
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext l
              simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
                Finset.mem_filter, true_and]
              exact ne_iff_lt_or_gt
            · rw [Finset.disjoint_left]
              intro l hl1 hl2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
              exact absurd (hl1.trans hl2) (lt_irrefl l)
          omega
        simp_rw [Finset.sum_add_distrib, h1]
        rw [Finset.sum_add_distrib]
        congr 1
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]

/-- Embedding `MvPolynomial (Fin n) R` into `AddMonoidAlgebra R (Fin n → ℤ)`. -/
noncomputable def mvToLaurent {n : ℕ} (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R →+* AddMonoidAlgebra R (Fin n → ℤ) :=
  MvPolynomial.eval₂Hom (algebraMap R (AddMonoidAlgebra R (Fin n → ℤ)))
    (fun i => AddMonoidAlgebra.single (Pi.single i 1) 1)

theorem mvToLaurent_monomial {n : ℕ} (R : Type*) [CommRing R] (e : Fin n →₀ ℕ) (c : R) :
    mvToLaurent R (MvPolynomial.monomial e c) =
      AddMonoidAlgebra.single (fun i => (e i : ℤ)) c := by
  rw [mvToLaurent, MvPolynomial.eval₂Hom_monomial]
  have hprod : (e.prod fun i k => (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : R)) ^ k) =
      AddMonoidAlgebra.single (fun i => (e i : ℤ)) (1 : R) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hpow : ∀ (i : Fin n) (k : ℕ),
        (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : R)) ^ k =
          AddMonoidAlgebra.single (Pi.single i (k : ℤ) : Fin n → ℤ) (1 : R) := by
      intro i k
      induction k with
      | zero => simp [AddMonoidAlgebra.one_def]
      | succ k ih =>
        rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
        simp [Nat.cast_add]
    simp_rw [hpow]
    have hprod_single : ∀ (s : Finset (Fin n)) (g : Fin n → ℤ),
        (∏ i ∈ s, AddMonoidAlgebra.single (Pi.single i (g i) : Fin n → ℤ) (1 : R)) =
          AddMonoidAlgebra.single (∑ i ∈ s, (Pi.single i (g i) : Fin n → ℤ)) 1 := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [AddMonoidAlgebra.one_def]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single,
          one_mul]
    rw [hprod_single]
    congr 1
    ext i
    simp
  rw [hprod]
  change AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single (fun i => (e i : ℤ)) 1 =
    AddMonoidAlgebra.single (fun i => (e i : ℤ)) c
  rw [AddMonoidAlgebra.single_mul_single, mul_one, zero_add]

theorem mvToLaurent_coeff {n : ℕ} (R : Type*) [CommRing R] (P : MvPolynomial (Fin n) R)
    (d : Fin n → ℕ) :
    (mvToLaurent R P).coeff (fun i => (d i : ℤ)) =
      P.coeff (Finsupp.equivFunOnFinite.symm d) := by
  conv_lhs => rw [P.as_sum, map_sum]
  have hcoeff_sum : ∀ (s : Finset (Fin n →₀ ℕ))
      (f : (Fin n →₀ ℕ) → AddMonoidAlgebra R (Fin n → ℤ)) (x : Fin n → ℤ),
      (∑ e ∈ s, f e).coeff x = ∑ e ∈ s, (f e).coeff x := by
    intro s f x
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  rw [hcoeff_sum]
  simp only [mvToLaurent_monomial, AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_eq_single (Finsupp.equivFunOnFinite.symm d)]
  · simp
  · intro e _ he
    have hne : (fun i => (e i : ℤ)) ≠ (fun i => (d i : ℤ)) := by
      intro h
      apply he
      ext i
      have hi := congrFun h i
      have : e i = d i := by omega
      simp [this]
    simp [hne]
  · intro hns
    simp [MvPolynomial.notMem_support_iff.mp hns]

theorem dysonLaurent_mul_eq_mvToLaurent {n : ℕ} (q : R) (a : Fin n → ℕ) :
    AddMonoidAlgebra.single (fun k : Fin n => ((∑ l, a l - a k : ℕ) : ℤ)) 1 *
      dysonLaurent q a = mvToLaurent R (dysonPoly q a) := by
  have hshift : (fun k : Fin n => ((∑ l, a l - a k : ℕ) : ℤ)) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (Pi.single j (a i : ℤ) + Pi.single i (a j : ℤ)) := by
    ext k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.single_apply]
    have hsplit : ∑ l : Fin n, a l - a k =
        (∑ i ∈ Finset.univ.filter (· < k), a i) +
          (∑ j ∈ Finset.univ.filter (k < ·), a j) := by
      have hsub : a k ≤ ∑ l, a l :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have hs : ∑ l : Fin n, a l =
          a k + ((∑ i ∈ Finset.univ.filter (· < k), a i) +
            (∑ j ∈ Finset.univ.filter (k < ·), a j)) := by
        rw [← Finset.sum_union]
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext l
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_filter, true_and]
          exact ne_iff_lt_or_gt
        · rw [Finset.disjoint_left]
          intro l hl1 hl2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
          exact absurd (hl1.trans hl2) (lt_irrefl l)
      omega
    rw [hsplit]
    push_cast
    simp only [Finset.sum_add_distrib, Finset.sum_filter]
    congr 1
    · rw [Finset.sum_comm]
      symm
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk.symm]
      · intro hnk; exact absurd (Finset.mem_univ k) hnk
    · symm
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [hik.symm]
      · intro hnk; exact absurd (Finset.mem_univ k) hnk
  have hsingle_prod : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → Fin n → ℤ),
      AddMonoidAlgebra.single (∑ x ∈ s, g x) (1 : R) =
        ∏ x ∈ s, AddMonoidAlgebra.single (g x) 1 := by
    intro ι _ s g
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.prod_insert hx, ← ih, AddMonoidAlgebra.single_mul_single,
        one_mul]
  have hs1 := hsingle_prod Finset.univ
    (fun i : Fin n => ∑ j ∈ Finset.univ.filter (i < ·),
      ((Pi.single j (a i : ℤ) : Fin n → ℤ) + (Pi.single i (a j : ℤ) : Fin n → ℤ)))
  rw [hshift, hs1]
  simp_rw [hsingle_prod (Finset.univ.filter _)]
  rw [dysonLaurent, dysonPoly, map_prod]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hpow_single : ∀ (k : Fin n) (m : ℕ),
      AddMonoidAlgebra.single (Pi.single k (m : ℤ) : Fin n → ℤ) (1 : R) =
        ∏ _r ∈ Finset.range m, AddMonoidAlgebra.single (Pi.single k (1 : ℤ) : Fin n → ℤ) (1 : R) := by
    intro k m
    induction m with
    | zero => simp [AddMonoidAlgebra.one_def]
    | succ m ih =>
      rw [Finset.prod_range_succ, ← ih, AddMonoidAlgebra.single_mul_single, one_mul,
        ← Pi.single_add]
      simp [Nat.cast_add]
  have hsingle_add : AddMonoidAlgebra.single
      ((Pi.single j (a i : ℤ) : Fin n → ℤ) + (Pi.single i (a j : ℤ) : Fin n → ℤ)) (1 : R) =
      AddMonoidAlgebra.single (Pi.single j (a i : ℤ) : Fin n → ℤ) 1 *
        AddMonoidAlgebra.single (Pi.single i (a j : ℤ) : Fin n → ℤ) 1 := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rw [hsingle_add, map_mul]
  have halg : ∀ c : R, algebraMap R (AddMonoidAlgebra R (Fin n → ℤ)) c =
      AddMonoidAlgebra.single 0 c := fun _ => rfl
  calc (AddMonoidAlgebra.single (Pi.single j (a i : ℤ) : Fin n → ℤ) 1 *
          AddMonoidAlgebra.single (Pi.single i (a j : ℤ) : Fin n → ℤ) 1) *
        (qPochhammer (laurentRatio R i j) (AddMonoidAlgebra.single 0 q) (a i) *
          qPochhammer (AddMonoidAlgebra.single 0 q * laurentRatio R j i)
            (AddMonoidAlgebra.single 0 q) (a j))
      = (AddMonoidAlgebra.single (Pi.single j (a i : ℤ) : Fin n → ℤ) 1 *
            qPochhammer (laurentRatio R i j) (AddMonoidAlgebra.single 0 q) (a i)) *
          (AddMonoidAlgebra.single (Pi.single i (a j : ℤ) : Fin n → ℤ) 1 *
            qPochhammer (AddMonoidAlgebra.single 0 q * laurentRatio R j i)
              (AddMonoidAlgebra.single 0 q) (a j)) := by ring
    _ = mvToLaurent R (∏ r ∈ Finset.range (a i),
            (MvPolynomial.X j - MvPolynomial.C (q ^ r) * MvPolynomial.X i)) *
          mvToLaurent R (∏ s ∈ Finset.range (a j),
            (MvPolynomial.X i - MvPolynomial.C (q ^ (s + 1)) * MvPolynomial.X j)) := by
        congr 1
        · rw [hpow_single j (a i), qPochhammer, ← Finset.prod_mul_distrib, map_prod]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [map_sub, map_mul, mvToLaurent]
          simp only [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, halg]
          have hqpow : ∀ m : ℕ, (AddMonoidAlgebra.single (0 : Fin n → ℤ) q) ^ m =
              AddMonoidAlgebra.single 0 (q ^ m) := by
            intro m
            induction m with
            | zero => simp [AddMonoidAlgebra.one_def]
            | succ m ihm =>
              rw [pow_succ, ihm, AddMonoidAlgebra.single_mul_single, zero_add, pow_succ]
          rw [hqpow r, laurentRatio, mul_sub, mul_one, ← mul_assoc,
            AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.single_mul_single,
            one_mul, AddMonoidAlgebra.single_mul_single, mul_one]
          congr 2; ext k; simp
        · rw [hpow_single i (a j), qPochhammer, ← Finset.prod_mul_distrib, map_prod]
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [map_sub, map_mul, mvToLaurent]
          simp only [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, halg]
          have hqpow : ∀ m : ℕ, (AddMonoidAlgebra.single (0 : Fin n → ℤ) q) ^ m =
              AddMonoidAlgebra.single 0 (q ^ m) := by
            intro m
            induction m with
            | zero => simp [AddMonoidAlgebra.one_def]
            | succ m ihm =>
              rw [pow_succ, ihm, AddMonoidAlgebra.single_mul_single, zero_add, pow_succ]
          rw [hqpow s, laurentRatio, mul_sub, mul_one, mul_assoc (AddMonoidAlgebra.single 0 q),
            ← mul_assoc (AddMonoidAlgebra.single (Pi.single i 1) 1),
            AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
          simp only [one_mul, mul_one, pow_succ']
          congr 2; ext k; simp

theorem dysonConstTerm_eq_dysonPoly_coeff {n : ℕ} (q : R) (a : Fin n → ℕ) :
    dysonConstTerm q a =
      (dysonPoly q a).coeff (Finsupp.equivFunOnFinite.symm (fun i => ∑ l, a l - a i)) := by
  rw [← mvToLaurent_coeff R (dysonPoly q a), ← dysonLaurent_mul_eq_mvToLaurent q a]
  rw [dysonConstTerm]
  let d : Fin n → ℤ := fun k => ((∑ l, a l - a k : ℕ) : ℤ)
  symm
  change (AddMonoidAlgebra.single d (1 : R) * dysonLaurent q a).coeff d =
    (dysonLaurent q a).coeff 0
  rw [AddMonoidAlgebra.coeff_mul]
  change (Finsupp.single d (1 : R)).sum (fun m₁ r₁ =>
    (dysonLaurent q a).coeff.sum fun m₂ r₂ => if m₁ + m₂ = d then r₁ * r₂ else 0) =
    (dysonLaurent q a).coeff 0
  rw [Finsupp.sum_single_index (by simp)]
  simp only [one_mul]
  rw [Finsupp.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [add_eq_left.not.mpr hb]
  · intro _
    simp

end LaurentClearing

section MainTheorem

private theorem ratFunc_X_pow_injective :
    Function.Injective (fun m : ℕ => (RatFunc.X : RatFunc ℚ) ^ m) := by
  intro m₁ m₂ h
  have h1 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ m₁) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ m₂) := by
    simpa [RatFunc.algebraMap_X] using h
  have h2 : (Polynomial.X : Polynomial ℚ) ^ m₁ = Polynomial.X ^ m₂ :=
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) h1
  simpa using congrArg Polynomial.natDegree h2

private theorem qPochhammer_ratFunc_ne_zero (k : ℕ) :
    qPochhammer (RatFunc.X : RatFunc ℚ) (RatFunc.X : RatFunc ℚ) k ≠ 0 := by
  rw [qPochhammer]
  refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
  rw [sub_ne_zero, ← pow_succ']
  intro h
  have := ratFunc_X_pow_injective (show (RatFunc.X : RatFunc ℚ) ^ 0 = RatFunc.X ^ (r + 1) by simpa using h)
  omega

private theorem karolyi_nagy_unique {n : ℕ} (a : Fin n → ℕ) (m : Fin n → ℕ)
    (hle : ∀ i, m i ≤ ∑ l, a l - a i)
    (hne1 : ∀ i j : Fin n, i < j → ∀ r < a i, m j ≠ r + m i)
    (hne2 : ∀ i j : Fin n, i < j → ∀ s < a j, m i ≠ s + 1 + m j) :
    m = partialSum a := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ n' =>
    let f : Fin (n' + 1) → ℕ ×ₗ Fin (n' + 1) := fun i => toLex (m i, i)
    have hf_inj : Function.Injective f := fun i j hij =>
      congrArg Prod.snd (toLex.injective hij)
    let σ : Equiv.Perm (Fin (n' + 1)) := Tuple.sort f
    have hσ_mono : StrictMono (f ∘ σ) :=
      (Tuple.monotone_sort f).strictMono_of_injective (hf_inj.comp σ.injective)
    have hstep : ∀ t : Fin n', m (σ t.castSucc) + a (σ t.castSucc) ≤ m (σ t.succ) ∧
        (σ t.succ < σ t.castSucc →
          m (σ t.castSucc) + a (σ t.castSucc) + 1 ≤ m (σ t.succ)) := by
      intro t
      have huv_lt : f (σ t.castSucc) < f (σ t.succ) := hσ_mono Fin.castSucc_lt_succ
      have huv_le : m (σ t.castSucc) ≤ m (σ t.succ) :=
        (Prod.Lex.lt_iff.mp huv_lt).elim le_of_lt (fun h => h.1.le)
      by_cases huv : σ t.castSucc < σ t.succ
      · constructor
        · by_contra hlt
          push Not at hlt
          have hr : m (σ t.succ) - m (σ t.castSucc) < a (σ t.castSucc) := by omega
          exact hne1 (σ t.castSucc) (σ t.succ) huv
            (m (σ t.succ) - m (σ t.castSucc)) hr (by omega)
        · intro hvu
          exact absurd (huv.trans hvu) (lt_irrefl _)
      · have hvu : σ t.succ < σ t.castSucc := lt_of_le_of_ne (not_lt.mp huv) (fun h => by
          have : t.castSucc = t.succ := σ.injective h.symm
          exact absurd this Fin.castSucc_lt_succ.ne)
        have hmuv : m (σ t.castSucc) < m (σ t.succ) := by
          rcases Prod.Lex.lt_iff.mp huv_lt with h | ⟨_, h⟩
          · exact h
          · exact absurd (h.trans hvu) (lt_irrefl _)
        have hge : m (σ t.castSucc) + a (σ t.castSucc) + 1 ≤ m (σ t.succ) := by
          by_contra hlt
          push Not at hlt
          have hs : m (σ t.succ) - m (σ t.castSucc) - 1 < a (σ t.castSucc) := by omega
          exact hne2 (σ t.succ) (σ t.castSucc) hvu
            (m (σ t.succ) - m (σ t.castSucc) - 1) hs (by omega)
        exact ⟨by omega, fun _ => hge⟩
    have htele : ∀ k : ℕ, (hk : k ≤ n') →
        m (σ 0) + ∑ t ∈ Finset.univ.filter (fun t : Fin n' => t.1 < k), a (σ t.castSucc) ≤
          m (σ ⟨k, Nat.lt_succ_of_le hk⟩) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k ≤ n' := Nat.le_of_succ_le hk
        have ih' := ih hk'
        have hsplit : Finset.univ.filter (fun t : Fin n' => t.1 < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun t : Fin n' => t.1 < k)) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hst := (hstep ⟨k, hk⟩).1
        change m (σ ⟨k, Nat.lt_succ_of_le hk'⟩) + a (σ (⟨k, hk⟩ : Fin n').castSucc) ≤
          m (σ ⟨k + 1, Nat.lt_succ_of_le hk⟩) at hst
        omega
    have hsum_all : (∑ t : Fin n', a (σ t.castSucc)) =
        ∑ l, a l - a (σ (Fin.last n')) := by
      have h1 : (∑ i : Fin (n' + 1), a (σ i)) =
          (∑ t : Fin n', a (σ t.castSucc)) + a (σ (Fin.last n')) :=
        Fin.sum_univ_castSucc (fun i => a (σ i))
      have h2 : (∑ i : Fin (n' + 1), a (σ i)) = ∑ l, a l :=
        Equiv.sum_comp σ a
      omega
    have hlast := htele n' le_rfl
    have hfilt : Finset.univ.filter (fun t : Fin n' => t.1 < n') = Finset.univ := by
      ext t; simp
    have hlast_fin : (⟨n', Nat.lt_succ_of_le le_rfl⟩ : Fin (n' + 1)) = Fin.last n' := rfl
    rw [hfilt, hsum_all, hlast_fin] at hlast
    have hle_last := hle (σ (Fin.last n'))
    have hm0 : m (σ 0) = 0 := by omega
    have hno_inv : ∀ t : Fin n', σ t.castSucc < σ t.succ := by
      intro t
      by_contra hnot
      have hvu : σ t.succ < σ t.castSucc :=
        lt_of_le_of_ne (not_lt.mp hnot) (fun h => Fin.castSucc_lt_succ.ne (σ.injective h.symm))
      have hlt2 := (hstep t).2 hvu
      have h1 : m (σ 0) + ∑ s ∈ Finset.univ.filter (fun s : Fin n' => s.1 < t.1), a (σ s.castSucc) ≤
          m (σ t.castSucc) := htele t.1 (Nat.le_of_lt t.isLt)
      have h2 : m (σ t.succ) +
          ∑ s ∈ Finset.univ.filter (fun s : Fin n' => t.1 + 1 ≤ s.1), a (σ s.castSucc) ≤
          m (σ (Fin.last n')) := by
        have hind : ∀ k : ℕ, (hk : k ≤ n') → t.1 + 1 ≤ k →
            m (σ t.succ) +
              ∑ s ∈ Finset.univ.filter (fun s : Fin n' => t.1 + 1 ≤ s.1 ∧ s.1 < k),
                a (σ s.castSucc) ≤ m (σ ⟨k, Nat.lt_succ_of_le hk⟩) := by
          intro k hk htk
          induction k with
          | zero => omega
          | succ k ihk =>
            by_cases htk' : t.1 + 1 ≤ k
            · have ihk' := ihk (Nat.le_of_succ_le hk) htk'
              have hs : Finset.univ.filter (fun s : Fin n' => t.1 + 1 ≤ s.1 ∧ s.1 < k + 1) =
                  insert ⟨k, hk⟩
                    (Finset.univ.filter (fun s : Fin n' => t.1 + 1 ≤ s.1 ∧ s.1 < k)) := by
                ext s
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]
                omega
              rw [hs, Finset.sum_insert (by simp)]
              have hst := (hstep ⟨k, hk⟩).1
              change m (σ ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) +
                  a (σ (⟨k, hk⟩ : Fin n').castSucc) ≤
                m (σ ⟨k + 1, Nat.lt_succ_of_le hk⟩) at hst
              omega
            · obtain rfl : k = t.1 := by omega
              have hemp : Finset.univ.filter (fun s : Fin n' => t.1 + 1 ≤ s.1 ∧ s.1 < t.1 + 1) =
                  ∅ := by ext s; simp
              rw [hemp, Finset.sum_empty, add_zero]
              have hfin : (⟨t.1 + 1, Nat.lt_succ_of_le hk⟩ : Fin (n' + 1)) = t.succ := rfl
              rw [hfin]
        have h3 := hind n' le_rfl t.isLt
        have hfilt2 : Finset.univ.filter (fun s : Fin n' => t.1 + 1 ≤ s.1 ∧ s.1 < n') =
            Finset.univ.filter (fun s : Fin n' => t.1 + 1 ≤ s.1) := by
          ext s; simp
        rw [hfilt2, hlast_fin] at h3
        exact h3
      have hpart : (∑ s : Fin n', a (σ s.castSucc)) =
          (∑ s ∈ Finset.univ.filter (fun s : Fin n' => s.1 < t.1), a (σ s.castSucc)) +
            a (σ t.castSucc) +
            (∑ s ∈ Finset.univ.filter (fun s : Fin n' => t.1 + 1 ≤ s.1), a (σ s.castSucc)) := by
        have hdisj1 : Disjoint (Finset.univ.filter (fun s : Fin n' => s.1 < t.1))
            (Finset.univ.filter (fun s : Fin n' => t.1 + 1 ≤ s.1)) := by
          rw [Finset.disjoint_left]; intro s hs1 hs2; simp at hs1 hs2; omega
        rw [add_assoc, add_comm (a (σ t.castSucc)), ← add_assoc]
        have hnotin : t ∉ Finset.univ.filter (fun s : Fin n' => s.1 < t.1) ∪
            Finset.univ.filter (fun s : Fin n' => t.1 + 1 ≤ s.1) := by simp
        rw [← Finset.sum_union hdisj1, add_comm _ (a (σ t.castSucc)),
          ← Finset.sum_insert (f := fun s : Fin n' => a (σ s.castSucc)) hnotin]
        congr 1; ext s; simp [Fin.ext_iff]; omega
      have hlast_val : (Fin.last n').1 = n' := rfl
      omega
    have hσ_id : σ = Equiv.refl _ := by
      have hσ_strict : StrictMono σ := by
        intro i j hij
        have hij' : i.1 < j.1 := hij
        have hj : j.1 ≤ n' := Nat.lt_succ_iff.mp j.isLt
        have hi : i.1 ≤ n' := Nat.lt_succ_iff.mp i.isLt
        have hnat : ∀ (d : ℕ) (x : Fin (n' + 1)) (hxd : x.1 + d ≤ n'),
            σ x ≤ σ ⟨x.1 + d, Nat.lt_succ_of_le hxd⟩ := by
          intro d
          induction d with
          | zero => intro x _; exact le_rfl
          | succ d ihd =>
            intro x hxd
            have h1 := ihd x (by omega)
            have h2 := hno_inv ⟨x.1 + d, by omega⟩
            have hfin : (⟨x.1 + d, by omega⟩ : Fin n').castSucc =
                ⟨x.1 + d, Nat.lt_succ_of_le (by omega)⟩ := rfl
            have hfin2 : (⟨x.1 + d, by omega⟩ : Fin n').succ =
                ⟨x.1 + (d + 1), Nat.lt_succ_of_le hxd⟩ := rfl
            rw [hfin, hfin2] at h2
            exact h1.trans h2.le
        have hle1 : σ i < σ j := by
          let i1 : Fin (n' + 1) := ⟨i.1 + 1, by omega⟩
          have hi1 : i1.1 = i.1 + 1 := rfl
          have := hnat (j.1 - i.1 - 1) i1 (by omega)
          have hfin : (⟨i1.1 + (j.1 - i.1 - 1), by omega⟩ : Fin (n' + 1)) = j := by
            ext; dsimp; omega
          rw [hfin] at this
          have hstep0 := hno_inv ⟨i.1, by omega⟩
          exact lt_of_lt_of_le hstep0 this
        exact hle1
      have hle_self : ∀ i : Fin (n' + 1), i.1 ≤ (σ i).1 := by
        intro i
        rcases i with ⟨k, hk⟩
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have ih' := ih (Nat.lt_of_succ_lt hk)
          have hlt : σ ⟨k, Nat.lt_of_succ_lt hk⟩ < σ ⟨k + 1, hk⟩ :=
            hσ_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
          exact Nat.succ_le_of_lt (lt_of_le_of_lt ih' hlt)
      have hinv_strict : StrictMono σ.symm := fun i j hij => by
        by_contra h
        exact absurd (hσ_strict.monotone (not_lt.mp h)) (by simpa using not_le_of_gt hij)
      have hle_inv : ∀ i : Fin (n' + 1), i.1 ≤ (σ.symm i).1 := by
        intro i
        rcases i with ⟨k, hk⟩
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have ih' := ih (Nat.lt_of_succ_lt hk)
          have hlt : σ.symm ⟨k, Nat.lt_of_succ_lt hk⟩ < σ.symm ⟨k + 1, hk⟩ :=
            hinv_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
          exact Nat.succ_le_of_lt (lt_of_le_of_lt ih' hlt)
      ext i
      exact le_antisymm (by simpa using hle_inv (σ i)) (hle_self i)
    have hstep_id : ∀ t : Fin n', m t.castSucc + a t.castSucc ≤ m t.succ := by
      intro t
      simpa [hσ_id] using (hstep t).1
    have hm_eq : ∀ k : ℕ, (hk : k ≤ n') →
        m ⟨k, Nat.lt_succ_of_le hk⟩ = partialSum a ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k hk
      have h1 := htele k hk
      rw [hσ_id] at h1
      simp only [Equiv.refl_apply] at h1
      rw [show m 0 = 0 by simpa [hσ_id] using hm0, zero_add] at h1
      have h2 : m ⟨k, Nat.lt_succ_of_le hk⟩ +
          ∑ s ∈ Finset.univ.filter (fun s : Fin n' => k ≤ s.1), a s.castSucc ≤
          m (Fin.last n') := by
        have hind : ∀ r : ℕ, (hr : r ≤ n') → k ≤ r →
            m ⟨k, Nat.lt_succ_of_le hk⟩ +
              ∑ s ∈ Finset.univ.filter (fun s : Fin n' => k ≤ s.1 ∧ s.1 < r), a s.castSucc ≤
              m ⟨r, Nat.lt_succ_of_le hr⟩ := by
          intro r hr hkr
          induction r with
          | zero =>
            obtain rfl : k = 0 := by omega
            simp
          | succ r ihr =>
            by_cases hkr' : k ≤ r
            · have ihr' := ihr (Nat.le_of_succ_le hr) hkr'
              have hs : Finset.univ.filter (fun s : Fin n' => k ≤ s.1 ∧ s.1 < r + 1) =
                  insert ⟨r, hr⟩
                    (Finset.univ.filter (fun s : Fin n' => k ≤ s.1 ∧ s.1 < r)) := by
                ext s
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]
                omega
              rw [hs, Finset.sum_insert (by simp)]
              have hst := hstep_id ⟨r, hr⟩
              change m ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ +
                  a (⟨r, hr⟩ : Fin n').castSucc ≤
                m ⟨r + 1, Nat.lt_succ_of_le hr⟩ at hst
              omega
            · obtain rfl : k = r + 1 := by omega
              have hemp : Finset.univ.filter (fun s : Fin n' => r + 1 ≤ s.1 ∧ s.1 < r + 1) = ∅ := by
                ext s; simp
              rw [hemp, Finset.sum_empty, add_zero]
        have h3 := hind n' le_rfl hk
        have hfilt2 : Finset.univ.filter (fun s : Fin n' => k ≤ s.1 ∧ s.1 < n') =
            Finset.univ.filter (fun s : Fin n' => k ≤ s.1) := by
          ext s; simp
        rw [hfilt2] at h3
        exact h3
      have hpart : (∑ s : Fin n', a s.castSucc) =
          (∑ s ∈ Finset.univ.filter (fun s : Fin n' => s.1 < k), a s.castSucc) +
            (∑ s ∈ Finset.univ.filter (fun s : Fin n' => k ≤ s.1), a s.castSucc) := by
        rw [← Finset.sum_union]
        · congr 1; ext s; simp [lt_or_ge]
        · rw [Finset.disjoint_left]; intro s hs1 hs2; simp at hs1 hs2; omega
      have hsum_last : (∑ s : Fin n', a s.castSucc) = ∑ l, a l - a (Fin.last n') := by
        simpa [hσ_id] using hsum_all
      have hle_last' : m (Fin.last n') ≤ ∑ l, a l - a (Fin.last n') := by
        simpa [hσ_id] using hle_last
      have hm_val : m ⟨k, Nat.lt_succ_of_le hk⟩ =
          ∑ t ∈ Finset.univ.filter (fun t : Fin n' => t.1 < k), a t.castSucc := by omega
      rw [hm_val, partialSum]
      have hbij : (Finset.univ.filter (fun t : Fin n' => t.1 < k)).image Fin.castSucc =
          Finset.univ.filter (· < (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n' + 1))) := by
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro hi
          refine ⟨⟨i.1, by omega⟩, hi, rfl⟩
      rw [← hbij, Finset.sum_image]
      intro x _ y _ hxy; exact Fin.castSucc_injective _ hxy
    ext i
    exact hm_eq i.1 (Nat.lt_succ_iff.mp i.isLt)

private theorem dysonConstTerm_ratFunc {n : ℕ} (a : Fin n → ℕ) :
    dysonConstTerm (RatFunc.X : RatFunc ℚ) a = qMultinomial (RatFunc.X : RatFunc ℚ) a := by
  classical
  let q : RatFunc ℚ := RatFunc.X
  let d : Fin n → ℕ := fun i => ∑ l, a l - a i
  let S : Fin n → Finset (RatFunc ℚ) := fun i => (Finset.range (d i + 1)).image (q ^ ·)
  have hcard : ∀ i, (S i).card = d i + 1 := fun i => by
    rw [Finset.card_image_of_injective _ ratFunc_X_pow_injective, Finset.card_range]
  rw [dysonConstTerm_eq_dysonPoly_coeff]
  rw [mvCoeff_eq_lagrange_sum (dysonPoly q a) d S (dysonPoly_totalDegree_le q a) hcard]
  let c₀ : Fin n → RatFunc ℚ := fun i => q ^ partialSum a i
  have hc₀_mem : c₀ ∈ Fintype.piFinset S := by
    rw [Fintype.mem_piFinset]
    intro i
    simp only [S, Finset.mem_image, Finset.mem_range]
    refine ⟨partialSum a i, ?_, rfl⟩
    have := partialSum_add_le a i
    dsimp only [d]; omega
  rw [Finset.sum_eq_single c₀]
  · have hmain : MvPolynomial.eval c₀ (dysonPoly q a) =
        qMultinomial q a * ∏ i : Fin n, ∏ t ∈ (S i).erase (c₀ i), (c₀ i - t) := by
      have hdenom_split : ∀ i : Fin n,
          (∏ t ∈ (S i).erase (c₀ i), (c₀ i - t)) =
            (∏ u ∈ Finset.range (partialSum a i), (q ^ partialSum a i - q ^ u)) *
              (∏ u ∈ Finset.Ico (partialSum a i + 1) (d i + 1),
                (q ^ partialSum a i - q ^ u)) := by
        intro i
        have him : (S i).erase (c₀ i) =
            ((Finset.range (partialSum a i)).image (q ^ ·)) ∪
              ((Finset.Ico (partialSum a i + 1) (d i + 1)).image (q ^ ·)) := by
          ext t
          simp only [Finset.mem_erase, S, Finset.mem_image, Finset.mem_range, Finset.mem_union,
            Finset.mem_Ico, c₀]
          constructor
          · rintro ⟨htne, u, hu, rfl⟩
            by_cases hlt : u < partialSum a i
            · exact Or.inl ⟨u, hlt, rfl⟩
            · refine Or.inr ⟨u, ⟨?_, hu⟩, rfl⟩
              have hne' : u ≠ partialSum a i := fun h => htne (by rw [h])
              omega
          · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
            · refine ⟨fun h => ?_, u, ?_, rfl⟩
              · have := ratFunc_X_pow_injective h; omega
              · have := partialSum_add_le a i; dsimp only [d]; omega
            · refine ⟨fun h => ?_, u, hu.2, rfl⟩
              have := ratFunc_X_pow_injective h; omega
        have hdisj : Disjoint ((Finset.range (partialSum a i)).image (q ^ ·))
            ((Finset.Ico (partialSum a i + 1) (d i + 1)).image (q ^ ·)) := by
          rw [Finset.disjoint_left]
          intro t h1 h2
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico] at h1 h2
          obtain ⟨u, hu, rfl⟩ := h1
          obtain ⟨v, hv, hv_eq⟩ := h2
          have := ratFunc_X_pow_injective hv_eq
          omega
        rw [him, Finset.prod_union hdisj,
          Finset.prod_image (fun x _ y _ h => ratFunc_X_pow_injective h),
          Finset.prod_image (fun x _ y _ h => ratFunc_X_pow_injective h)]
      simp_rw [hdenom_split, Finset.prod_mul_distrib]
      simp only [dysonPoly, map_prod, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        c₀]
      simp_rw [Finset.prod_mul_distrib]
      have hpart1 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
            ∏ r ∈ Finset.range (a i), (q ^ partialSum a j - q ^ r * q ^ partialSum a i)) =
          ∏ j : Fin n, ∏ u ∈ Finset.range (partialSum a j), (q ^ partialSum a j - q ^ u) := by
        simp only [Finset.prod_filter]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hind : ∀ (k : ℕ) (hk : k ≤ n),
            (∏ i : Fin n, if i.1 < k ∧ i < j then
              ∏ r ∈ Finset.range (a i), (q ^ partialSum a j - q ^ r * q ^ partialSum a i) else 1) =
            ∏ u ∈ Finset.range (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k ∧ i < j), a i),
              (q ^ partialSum a j - q ^ u) := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ihk =>
            have hk' : k ≤ n := Nat.le_of_succ_le hk
            have ihk' := ihk hk'
            let idx : Fin n := ⟨k, hk⟩
            by_cases hij : idx < j
            · have hs1 : (∏ i : Fin n, if i.1 < k + 1 ∧ i < j then
                  ∏ r ∈ Finset.range (a i), (q ^ partialSum a j - q ^ r * q ^ partialSum a i) else 1) =
                  (∏ i : Fin n, if i.1 < k ∧ i < j then
                    ∏ r ∈ Finset.range (a i), (q ^ partialSum a j - q ^ r * q ^ partialSum a i) else 1) *
                  (∏ r ∈ Finset.range (a idx), (q ^ partialSum a j - q ^ r * q ^ partialSum a idx)) := by
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
                conv_rhs =>
                  lhs
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
                have h1 : (if idx.1 < k + 1 ∧ idx < j then
                    ∏ r ∈ Finset.range (a idx), (q ^ partialSum a j - q ^ r * q ^ partialSum a idx) else 1) =
                    ∏ r ∈ Finset.range (a idx), (q ^ partialSum a j - q ^ r * q ^ partialSum a idx) := by
                  simp [idx, hij]
                have h2 : (if idx.1 < k ∧ idx < j then
                    ∏ r ∈ Finset.range (a idx), (q ^ partialSum a j - q ^ r * q ^ partialSum a idx) else 1) = 1 := by
                  simp [idx]
                rw [h1, h2, one_mul, mul_comm]
                congr 1
                refine Finset.prod_congr rfl fun i hi => ?_
                have hne : i.1 ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
                simp [show i.1 < k + 1 ↔ i.1 < k by omega]
              have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k + 1 ∧ i < j), a i =
                  (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k ∧ i < j), a i) + a idx := by
                have hij_val : k < j.1 := hij
                have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < k + 1 ∧ i < j) =
                    insert idx (Finset.univ.filter (fun i : Fin n => i.1 < k ∧ i < j)) := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Fin.ext_iff, Fin.lt_def, idx]
                  omega
                rw [hfilt, Finset.sum_insert (by simp [idx]), add_comm]
              have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k ∧ i < j), a i =
                  partialSum a idx := by
                rw [partialSum]
                congr 1; ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, idx]
                have hij_val : k < j.1 := hij
                constructor
                · rintro ⟨h1, _⟩; exact h1
                · intro h1; exact ⟨h1, by omega⟩
              rw [hs1, ihk', hs2, Finset.prod_range_add]
              congr 1
              refine Finset.prod_congr rfl fun r _ => ?_
              rw [hsum_eq, ← pow_add, add_comm]
            · rw [Finset.prod_congr rfl fun i _ => ?_, ihk']
              · congr 3; ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
                have hij_val : j.1 ≤ k := not_lt.mp hij
                constructor <;> intro ⟨h1, h2⟩
                · exact ⟨by omega, h2⟩
                · exact ⟨by omega, h2⟩
              · by_cases hik : i = idx
                · subst hik; simp [hij]
                · have hne : i.1 ≠ k := fun h => hik (Fin.ext h)
                  simp [show i.1 < k + 1 ↔ i.1 < k by omega]
        have hfull := hind n le_rfl
        have hf1 : ∀ i : Fin n, (i.1 < n ∧ i < j) ↔ i < j := fun i => ⟨fun h => h.2, fun h => ⟨i.isLt, h⟩⟩
        simp only [hf1] at hfull
        rw [← partialSum] at hfull
        simpa [Finset.prod_ite, Finset.prod_const_one, mul_one] using hfull
      have hpart2 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
            ∏ s ∈ Finset.range (a j), (q ^ partialSum a i - q ^ (s + 1) * q ^ partialSum a j)) =
          qMultinomial q a * ∏ i : Fin n,
            ∏ u ∈ Finset.Ico (partialSum a i + 1) (d i + 1), (q ^ partialSum a i - q ^ u) := by
        rw [qMultinomial, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        let A := ∑ l, a l
        let m₀ := partialSum a i
        let N := A - m₀
        have hm₀_le : m₀ + a i ≤ A := partialSum_add_le a i
        have hL : (∏ j ∈ Finset.univ.filter (i < ·),
              ∏ s ∈ Finset.range (a j), (q ^ m₀ - q ^ (s + 1) * q ^ partialSum a j)) =
            ∏ u ∈ Finset.Ico (a i + 1) (N + 1), (q ^ m₀ - q ^ (m₀ + u)) := by
          have hind : ∀ (k : ℕ) (hk : k ≤ n), i.1 + 1 ≤ k →
              (∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j ∧ j.1 < k),
                ∏ s ∈ Finset.range (a j), (q ^ m₀ - q ^ (s + 1) * q ^ partialSum a j)) =
              ∏ u ∈ Finset.Ico (a i + 1)
                  (a i + ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j ∧ j.1 < k), a j + 1),
                (q ^ m₀ - q ^ (m₀ + u)) := by
            intro k hk hik
            induction k with
            | zero => omega
            | succ k ihk =>
              by_cases hik' : i.1 + 1 ≤ k
              · have ihk' := ihk (Nat.le_of_succ_le hk) hik'
                let idx : Fin n := ⟨k, hk⟩
                have hlt : i < idx := hik'
                have hfilt : Finset.univ.filter (fun j : Fin n => i < j ∧ j.1 < k + 1) =
                    insert idx (Finset.univ.filter (fun j : Fin n => i < j ∧ j.1 < k)) := by
                  ext j; simp [idx, Fin.ext_iff]; omega
                rw [hfilt, Finset.prod_insert (by simp [idx]), Finset.sum_insert (by simp [idx])]
                rw [mul_comm, ihk']
                have hsum_idx : a i + ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j ∧ j.1 < k), a j + m₀ =
                    partialSum a idx := by
                  rw [partialSum]
                  have hsplit : Finset.univ.filter (· < idx) =
                      insert i (Finset.univ.filter (· < i)) ∪
                        Finset.univ.filter (fun j : Fin n => i < j ∧ j.1 < k) := by
                    ext j
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                      Finset.mem_insert, Fin.ext_iff, Fin.lt_def, idx]
                    omega
                  have hdisj : Disjoint (insert i (Finset.univ.filter (· < i)))
                      (Finset.univ.filter (fun j : Fin n => i < j ∧ j.1 < k)) := by
                    rw [Finset.disjoint_left]; intro j hj1 hj2; simp at hj1 hj2; omega
                  rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
                  dsimp only [m₀]
                  rw [partialSum]
                  omega
                let B := a i + ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j ∧ j.1 < k), a j
                have hdisj_ico : Disjoint (Finset.Ico (a i + 1) (B + 1))
                    (Finset.Ico (B + 1) (B + a idx + 1)) := by
                  rw [Finset.disjoint_left]; intro u hu1 hu2; simp at hu1 hu2; omega
                rw [show a i + (a idx + ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j ∧ j.1 < k), a j) + 1 =
                    B + a idx + 1 by omega]
                rw [show Finset.Ico (a i + 1) (B + a idx + 1) =
                    Finset.Ico (a i + 1) (B + 1) ∪ Finset.Ico (B + 1) (B + a idx + 1) by
                  exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm]
                rw [Finset.prod_union hdisj_ico]
                congr 1
                have hbij : Finset.Ico (B + 1) (B + a idx + 1) =
                    (Finset.range (a idx)).image (fun s => B + 1 + s) := by
                  ext u
                  simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
                  constructor
                  · intro hu; exact ⟨u - (B + 1), by omega, by omega⟩
                  · rintro ⟨s, hs, rfl⟩; omega
                rw [hbij, Finset.prod_image (fun x _ y _ h => by omega)]
                refine Finset.prod_congr rfl fun s _ => ?_
                rw [← pow_add, show m₀ + (B + 1 + s) = s + 1 + partialSum a idx by omega]
              · obtain rfl : k = i.1 := by omega
                have hemp : Finset.univ.filter (fun j : Fin n => i < j ∧ j.1 < i.1 + 1) = ∅ := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
                    Finset.notMem_empty, iff_false]
                  omega
                rw [hemp, Finset.prod_empty, Finset.sum_empty, add_zero]
                simp
          by_cases hin : i.1 + 1 ≤ n
          · have hfull := hind n le_rfl hin
            have hf1 : Finset.univ.filter (fun j : Fin n => i < j ∧ j.1 < n) =
                Finset.univ.filter (i < ·) := by ext j; simp
            rw [hf1] at hfull
            have hsum_tail : a i + ∑ j ∈ Finset.univ.filter (i < ·), a j = N := by
              have hsplit : A = m₀ + (a i + ∑ j ∈ Finset.univ.filter (i < ·), a j) := by
                dsimp only [A, m₀]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                have hfilt_eq : Finset.univ.erase i =
                    Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
                  ext j
                  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
                    Finset.mem_filter, true_and]
                  exact ne_iff_lt_or_gt
                have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
                  rw [Finset.disjoint_left]; intro j hj1 hj2; simp at hj1 hj2; exact (hj1.trans hj2).false
                rw [hfilt_eq, Finset.sum_union hdisj, ← partialSum]
                omega
              omega
            rw [hsum_tail] at hfull
            exact hfull
          · omega
        have hR : (∏ u ∈ Finset.Ico (m₀ + 1) (d i + 1), (q ^ m₀ - q ^ u)) =
            q ^ (m₀ * (N - a i)) * qPochhammer q q (N - a i) := by
          have hbij : Finset.Ico (m₀ + 1) (d i + 1) =
              (Finset.range (N - a i)).image (fun u => m₀ + 1 + u) := by
            ext u
            simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range, d, N, A, m₀]
            constructor
            · intro hu; exact ⟨u - (m₀ + 1), by omega, by omega⟩
            · rintro ⟨s, hs, rfl⟩; omega
          rw [hbij, Finset.prod_image (fun x _ y _ h => by omega)]
          have hfac : ∀ u : ℕ, q ^ m₀ - q ^ (m₀ + 1 + u) = q ^ m₀ * (1 - q * q ^ u) := by
            intro u
            rw [show m₀ + 1 + u = m₀ + (1 + u) by omega, pow_add, pow_add, pow_one]
            ring
          simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
          rfl
        have hL2 : (∏ u ∈ Finset.Ico (a i + 1) (N + 1), (q ^ m₀ - q ^ (m₀ + u))) =
            q ^ (m₀ * (N - a i)) * ∏ u ∈ Finset.Ico (a i + 1) (N + 1), (1 - q ^ u) := by
          have hfac : ∀ u : ℕ, q ^ m₀ - q ^ (m₀ + u) = q ^ m₀ * (1 - q ^ u) := by
            intro u; rw [pow_add]; ring
          simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, ← pow_mul]
          rw [show N + 1 - (a i + 1) = N - a i by omega]
        rw [hL, hL2, hR]
        have hpoch_split : qPochhammer q q (a i) *
            (∏ u ∈ Finset.Ico (a i + 1) (N + 1), (1 - q ^ u)) = qPochhammer q q N := by
          have hbij : Finset.Ico (a i + 1) (N + 1) =
              (Finset.range (N - a i)).image (fun u => a i + u + 1) := by
            ext u
            simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
            constructor
            · intro hu; exact ⟨u - (a i + 1), by omega, by omega⟩
            · rintro ⟨s, hs, rfl⟩; omega
          rw [hbij, Finset.prod_image (fun x _ y _ h => by omega)]
          simp only [qPochhammer, pow_succ']
          have hadd : N = a i + (N - a i) := by omega
          conv_rhs => rw [hadd, Finset.prod_range_add]
        have hbin := qBinomial_mul_qPochhammer q (n := N) (k := a i) (by omega)
        have hnz : qPochhammer q q (a i) ≠ 0 := qPochhammer_ratFunc_ne_zero (a i)
        have hmid : (∏ u ∈ Finset.Ico (a i + 1) (N + 1), (1 - q ^ u)) =
            qBinomial q N (a i) * qPochhammer q q (N - a i) := by
          apply mul_left_cancel₀ hnz
          rw [hpoch_split, ← hbin]
          ring
        rw [hmid]
        ring
      rw [hpart1, hpart2]
      ring
    rw [hmain, mul_div_cancel_right₀]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    refine Finset.prod_ne_zero_iff.mpr fun t ht => ?_
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase ht).symm
  · intro c hc hcne
    have hmem : ∀ i, ∃ m ≤ d i, c i = q ^ m := by
      intro i
      have hi := (Fintype.mem_piFinset.mp hc) i
      simp only [S, Finset.mem_image, Finset.mem_range] at hi
      obtain ⟨m, hm, hcm⟩ := hi
      exact ⟨m, Nat.lt_succ_iff.mp hm, hcm.symm⟩
    choose m hm_le hm_eq using hmem
    have heval : MvPolynomial.eval c (dysonPoly q a) = 0 := by
      by_contra hnz
      have hne1 : ∀ i j : Fin n, i < j → ∀ r < a i, m j ≠ r + m i := by
        intro i j hij r hr heq
        apply hnz
        simp only [dysonPoly, map_prod, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩) ?_
        rw [mul_eq_zero]
        left
        refine Finset.prod_eq_zero (Finset.mem_range.mpr hr) ?_
        rw [hm_eq j, hm_eq i, heq, pow_add, sub_self]
      have hne2 : ∀ i j : Fin n, i < j → ∀ s < a j, m i ≠ s + 1 + m j := by
        intro i j hij s hs heq
        apply hnz
        simp only [dysonPoly, map_prod, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩) ?_
        rw [mul_eq_zero]
        right
        refine Finset.prod_eq_zero (Finset.mem_range.mpr hs) ?_
        rw [hm_eq i, hm_eq j, heq, pow_add, sub_self]
      have hm_eq_m₀ := karolyi_nagy_unique a m hm_le hne1 hne2
      apply hcne
      ext i
      rw [hm_eq i, hm_eq_m₀]
    rw [heval, zero_div]
  · intro hnc₀
    exact absurd hc₀_mem hnc₀

private theorem dysonConstTerm_polyZ {n : ℕ} (a : Fin n → ℕ) :
    dysonConstTerm (Polynomial.X : Polynomial ℤ) a = qMultinomial (Polynomial.X : Polynomial ℤ) a := by
  have hQ : dysonConstTerm (Polynomial.X : Polynomial ℚ) a =
      qMultinomial (Polynomial.X : Polynomial ℚ) a := by
    apply IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
    have h1 := dysonConstTerm_map (algebraMap (Polynomial ℚ) (RatFunc ℚ))
      (Polynomial.X : Polynomial ℚ) a
    have h2 := qMultinomial_map (algebraMap (Polynomial ℚ) (RatFunc ℚ))
      (Polynomial.X : Polynomial ℚ) a
    rw [RatFunc.algebraMap_X] at h1 h2
    rw [h1, h2]
    exact dysonConstTerm_ratFunc a
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have h1 := dysonConstTerm_map (Polynomial.mapRingHom (Int.castRingHom ℚ))
    (Polynomial.X : Polynomial ℤ) a
  have h2 := qMultinomial_map (Polynomial.mapRingHom (Int.castRingHom ℚ))
    (Polynomial.X : Polynomial ℤ) a
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_X] at h1 h2
  rw [h1, h2]
  exact hQ

/-- **Zeilberger-Bressoud q-Dyson theorem** (polynomial / q-multinomial form):
in any commutative ring `R` and for any `q : R` and `a : Fin n → ℕ`,
the constant term of `∏_{i < j} (x_i / x_j; q)_{a_i} (q x_j / x_i; q)_{a_j}`
equals the q-multinomial coefficient `[∑ i, a i; a]_q`. -/
theorem zeilberger_bressoud {n : ℕ} {R : Type*} [CommRing R] (q : R) (a : Fin n → ℕ) :
    dysonConstTerm q a = qMultinomial q a := by
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q) (dysonConstTerm_polyZ a)
  simpa only [dysonConstTerm_map, qMultinomial_map, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X] using h

/-- **Zeilberger-Bressoud q-Dyson theorem** (cleared q-Pochhammer form):
`CT * ∏ i, (q; q)_{a_i} = (q; q)_{∑ i, a i}` in any commutative ring `R`. -/
theorem zeilberger_bressoud_pochhammer {n : ℕ} {R : Type*} [CommRing R]
    (q : R) (a : Fin n → ℕ) :
    dysonConstTerm q a * ∏ i, qPochhammer q q (a i) = qPochhammer q q (∑ i, a i) := by
  rw [zeilberger_bressoud q a, qMultinomial_mul_qPochhammer]

/-- **Zeilberger-Bressoud q-Dyson theorem** (field / fraction form):
over a field `K` with `∏ i, (q; q)_{a_i} ≠ 0`,
`CT = (q; q)_{∑ i, a i} / ∏ i, (q; q)_{a_i}`. -/
theorem zeilberger_bressoud_div {n : ℕ} {K : Type*} [Field K]
    (q : K) (a : Fin n → ℕ) (h : ∏ i, qPochhammer q q (a i) ≠ 0) :
    dysonConstTerm q a = qPochhammer q q (∑ i, a i) / ∏ i, qPochhammer q q (a i) := by
  rw [eq_div_iff h, zeilberger_bressoud_pochhammer]

/-- **Dyson's constant term theorem** (1962), obtained by specializing `q = 1`:
the constant term of `∏_{i ≠ j} (1 - x_i / x_j)^{a_i}` equals the multinomial
coefficient `(∑ i, a i)! / ∏ i, (a i)!`. -/
theorem dyson_theorem {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → ℕ) :
    dysonConstTerm (1 : R) a = (Nat.multinomial Finset.univ a : R) := by
  rw [zeilberger_bressoud (1 : R) a, qMultinomial_one_eval]

end MainTheorem

end

end ZeilbergerBressoud
