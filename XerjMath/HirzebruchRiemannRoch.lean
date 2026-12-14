module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Hirzebruch-Riemann-Roch Theorem (Chern Character and Todd Class)

We formalize the formal algebraic framework of the Hirzebruch-Riemann-Roch
theorem over a commutative `ℚ`-algebra `A` (representing the cohomology ring):
1. **Chern character** `chernChar x` of a bundle with Chern roots `x : Fin r → A`
   via `expSeries a = ∑_{n ≥ 0} (a^n / n!) t^n`:
   - `chernChar_sum`: `ch(E ⊕ F) = ch(E) + ch(F)`
   - `chernChar_tensor`: `ch(E ⊗ F) = ch(E) * ch(F)`
2. **Todd class** `toddClass x` via `toddSeries1 a = t a / (1 - exp(-t a))`:
   - `toddSeries1_mul_one_sub_exp`: `Td₁(a) * (1 - exp(-t a)) = t a`
   - `toddClass_sum`: `Td(E ⊕ F) = Td(E) * Td(F)`
   - Explicit formulas in terms of elementary symmetric Chern classes `c₁, c₂`:
     `Td₁ = c₁ / 2`, `Td₂ = (c₁² + c₂) / 12`, `Td₃ = c₁ * c₂ / 24`.
3. **Hirzebruch-Riemann-Roch evaluations**:
   - Dimension 1 (curves): `coeff 1 (ch(E) * Td(T)) = r_E * (c₁(T) / 2) + c₁(E)`
     (recovering `r_E * (1 - g) + deg E` when `c₁(T) = 2(1 - g)` and `c₁(E) = deg E`).
   - Dimension 2 (surfaces): `coeff 2 (ch(E) * Td(T)) = r_E * (c₁(T)² + c₂(T)) / 12 + c₁(E) * c₁(T) / 2 + (c₁(E)² - 2 c₂(E)) / 2`,
     and Noether's formula `coeff 2 (Td(T)) = (c₁(T)² + c₂(T)) / 12`.
-/

@[expose] public section

namespace HirzebruchRiemannRoch

open PowerSeries

section FormalSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The formal exponential power series `exp(a t) = ∑_{n ≥ 0} (n!⁻¹ • a^n) t^n`. -/
noncomputable def expSeries (a : A) : PowerSeries A :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹ : ℚ) • a ^ n

@[simp]
theorem coeff_expSeries (a : A) (n : ℕ) :
    PowerSeries.coeff n (expSeries a) = ((n.factorial : ℚ)⁻¹ : ℚ) • a ^ n := by
  simp [expSeries]

theorem expSeries_zero : expSeries (0 : A) = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [zero_pow (Nat.succ_ne_zero n)]

theorem expSeries_add (a b : A) : expSeries (a + b) = expSeries a * expSeries b := by
  ext n
  rw [coeff_expSeries, PowerSeries.coeff_mul]
  have h1 : ∀ ij ∈ Finset.antidiagonal n,
      PowerSeries.coeff ij.1 (expSeries a) * PowerSeries.coeff ij.2 (expSeries b) =
        ((n.factorial : ℚ)⁻¹ : ℚ) • ((n.choose ij.1 : ℚ) • (a ^ ij.1 * b ^ ij.2)) := by
    intro ij hij
    rw [Finset.mem_antidiagonal] at hij
    rw [coeff_expSeries, coeff_expSeries]
    simp only [Algebra.smul_def]
    have hfac : (n.choose ij.1 : ℚ) * (ij.1.factorial : ℚ) * (ij.2.factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast (by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : ij.1 ≤ n)
        rwa [show n - ij.1 = ij.2 from by omega] at h)
    have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h1ne : (ij.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ij.1)
    have h2ne : (ij.2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ij.2)
    have hq : ((ij.1.factorial : ℚ)⁻¹ * (ij.2.factorial : ℚ)⁻¹ : ℚ) =
        (n.factorial : ℚ)⁻¹ * (n.choose ij.1 : ℚ) := by
      field_simp
      linarith [hfac]
    calc (algebraMap ℚ A) (ij.1.factorial : ℚ)⁻¹ * a ^ ij.1 *
          ((algebraMap ℚ A) (ij.2.factorial : ℚ)⁻¹ * b ^ ij.2)
        = ((algebraMap ℚ A) ((ij.1.factorial : ℚ)⁻¹ * (ij.2.factorial : ℚ)⁻¹)) *
            (a ^ ij.1 * b ^ ij.2) := by rw [map_mul]; ring
      _ = (algebraMap ℚ A) (n.factorial : ℚ)⁻¹ *
            ((algebraMap ℚ A) (n.choose ij.1 : ℚ) * (a ^ ij.1 * b ^ ij.2)) := by
          rw [hq, map_mul]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.smul_sum]
  congr 1
  rw [add_pow]
  have hanti : ∑ ij ∈ Finset.antidiagonal n, (n.choose ij.1 : ℚ) • (a ^ ij.1 * b ^ ij.2) =
      ∑ m ∈ Finset.range (n + 1), a ^ m * b ^ (n - m) * ↑(n.choose m) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (n.choose i : ℚ) • (a ^ i * b ^ j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_natCast]
    ring
  exact hanti.symm

/-- The quotient power series `(1 - exp(-a t)) / (a t) = ∑_{n ≥ 0} ((-1)^n / (n+1)!) a^n t^n`. -/
noncomputable def toddDenomSeries (a : A) : PowerSeries A :=
  PowerSeries.mk fun n => ((-1 : ℚ) ^ n / ((n + 1).factorial : ℚ)) • a ^ n

@[simp]
theorem coeff_toddDenomSeries (a : A) (n : ℕ) :
    PowerSeries.coeff n (toddDenomSeries a) =
      ((-1 : ℚ) ^ n / ((n + 1).factorial : ℚ)) • a ^ n := by
  simp [toddDenomSeries]

theorem toddDenomSeries_isUnit (a : A) : IsUnit (toddDenomSeries a) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

/-- The Todd power series of a single Chern root `a`:
`toddSeries1 a = (toddDenomSeries a)⁻¹ = (a t) / (1 - exp(-a t))`. -/
noncomputable def toddSeries1 (a : A) : PowerSeries A :=
  ((toddDenomSeries_isUnit a).unit⁻¹ : (PowerSeries A)ˣ)

theorem toddSeries1_mul_toddDenomSeries (a : A) :
    toddSeries1 a * toddDenomSeries a = 1 :=
  (toddDenomSeries_isUnit a).unit.inv_mul

theorem toddDenomSeries_mul_X_smul (a : A) :
    toddDenomSeries a * (PowerSeries.X * PowerSeries.C a) = 1 - expSeries (-a) := by
  ext n
  cases n with
  | zero =>
    simp [expSeries]
  | succ n =>
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => PowerSeries.coeff k (toddDenomSeries a) * PowerSeries.coeff l (PowerSeries.X * PowerSeries.C a))]
    simp only [map_sub, coeff_one, Nat.succ_ne_zero, ↓reduceIte, coeff_expSeries, zero_sub]
    have hterm : ∀ k ∈ Finset.range (n + 2),
        PowerSeries.coeff k (toddDenomSeries a) *
          PowerSeries.coeff (n + 1 - k) (PowerSeries.X * PowerSeries.C a) =
        if k = n then ((-1 : ℚ) ^ n / ((n + 1).factorial : ℚ)) • a ^ (n + 1) else 0 := by
      intro k _
      by_cases hk : k = n
      · subst hk
        simp only [Nat.add_sub_cancel_left, ↓reduceIte, coeff_toddDenomSeries]
        have hXC : PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C a) = a := by
          simp
        rw [hXC, Algebra.smul_def, Algebra.smul_def, mul_assoc, pow_succ]
      · have hne : n + 1 - k ≠ 1 := by omega
        have hXC : PowerSeries.coeff (n + 1 - k) (PowerSeries.X * PowerSeries.C a) = 0 := by
          rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
          intro ij hij
          rw [Finset.mem_antidiagonal] at hij
          by_cases h1 : ij.1 = 1
          · have h2 : ij.2 ≠ 0 := by omega
            simp [PowerSeries.coeff_C, h2]
          · rw [PowerSeries.coeff_X]; simp [h1]
        simp [hk, hXC]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.lt_add_one_iff, Nat.le_add_right, ↓reduceIte]
    rw [neg_eq_neg_one_mul a, mul_pow, Algebra.smul_def, Algebra.smul_def]
    have h1 : (-1 : A) ^ (n + 1) = (algebraMap ℚ A) ((-1 : ℚ) ^ (n + 1)) := by
      simp only [map_pow, map_neg, map_one]
    rw [h1, ← mul_assoc, ← map_mul]
    have hq : (-1 : ℚ) ^ n / ↑(n + 1).factorial = -((↑(n + 1).factorial)⁻¹ * (-1 : ℚ) ^ (n + 1)) := by
      have hp : (-1 : ℚ) ^ (n + 1) = -((-1 : ℚ) ^ n) := by ring
      rw [hp]
      ring
    rw [hq, map_neg]
    ring

theorem toddSeries1_mul_one_sub_exp (a : A) :
    toddSeries1 a * (1 - expSeries (-a)) = PowerSeries.X * PowerSeries.C a := by
  rw [← toddDenomSeries_mul_X_smul a, ← mul_assoc, toddSeries1_mul_toddDenomSeries, one_mul]

@[simp]
theorem coeff_zero_toddSeries1 (a : A) :
    PowerSeries.coeff 0 (toddSeries1 a) = 1 := by
  have h := congrArg (PowerSeries.coeff 0) (toddSeries1_mul_toddDenomSeries a)
  simpa [PowerSeries.coeff_mul] using h

@[simp]
theorem coeff_one_toddSeries1 (a : A) :
    PowerSeries.coeff 1 (toddSeries1 a) = (1 / 2 : ℚ) • a := by
  have h := congrArg (PowerSeries.coeff 1) (toddSeries1_mul_toddDenomSeries a)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => PowerSeries.coeff k (toddSeries1 a) * PowerSeries.coeff l (toddDenomSeries a))] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    coeff_zero_toddSeries1, coeff_toddDenomSeries, coeff_one, Nat.one_ne_zero, ↓reduceIte] at h
  norm_num [Algebra.smul_def] at h ⊢
  linear_combination h

@[simp]
theorem coeff_two_toddSeries1 (a : A) :
    PowerSeries.coeff 2 (toddSeries1 a) = (1 / 12 : ℚ) • a ^ 2 := by
  have h := congrArg (PowerSeries.coeff 2) (toddSeries1_mul_toddDenomSeries a)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => PowerSeries.coeff k (toddSeries1 a) * PowerSeries.coeff l (toddDenomSeries a))] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    coeff_zero_toddSeries1, coeff_one_toddSeries1, coeff_toddDenomSeries, coeff_one,
    OfNat.ofNat_ne_zero, ↓reduceIte, Nat.factorial_succ, Nat.factorial_zero] at h
  norm_num [Algebra.smul_def] at h ⊢
  have h14 : (algebraMap ℚ A) (1 / 2) * a * ((algebraMap ℚ A) (1 / 2) * a) =
      (algebraMap ℚ A) (1 / 4) * a ^ 2 := by
    calc (algebraMap ℚ A) (1 / 2) * a * ((algebraMap ℚ A) (1 / 2) * a)
        = (algebraMap ℚ A) (1 / 2 * (1 / 2)) * a ^ 2 := by rw [map_mul]; ring
      _ = (algebraMap ℚ A) (1 / 4) * a ^ 2 := by norm_num
  rw [h14] at h
  have hgoal : (algebraMap ℚ A) (1 / 12) = (algebraMap ℚ A) (1 / 4) - (algebraMap ℚ A) (1 / 6) := by
    rw [← map_sub]; congr 1; norm_num
  rw [hgoal]
  linear_combination h

@[simp]
theorem coeff_three_toddSeries1 (a : A) :
    PowerSeries.coeff 3 (toddSeries1 a) = 0 := by
  have h := congrArg (PowerSeries.coeff 3) (toddSeries1_mul_toddDenomSeries a)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => PowerSeries.coeff k (toddSeries1 a) * PowerSeries.coeff l (toddDenomSeries a))] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    coeff_zero_toddSeries1, coeff_one_toddSeries1, coeff_two_toddSeries1,
    coeff_toddDenomSeries, coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte,
    Nat.factorial_succ, Nat.factorial_zero] at h
  norm_num [Algebra.smul_def] at h
  have h1 : (algebraMap ℚ A) (1 / 2) * a * ((algebraMap ℚ A) (1 / 6) * a ^ 2) =
      (algebraMap ℚ A) (1 / 12) * a ^ 3 := by
    calc (algebraMap ℚ A) (1 / 2) * a * ((algebraMap ℚ A) (1 / 6) * a ^ 2)
        = (algebraMap ℚ A) (1 / 2 * (1 / 6)) * a ^ 3 := by rw [map_mul]; ring
      _ = (algebraMap ℚ A) (1 / 12) * a ^ 3 := by norm_num
  have h2 : (algebraMap ℚ A) (1 / 12) * a ^ 2 * ((algebraMap ℚ A) (1 / 2) * a) =
      (algebraMap ℚ A) (1 / 24) * a ^ 3 := by
    calc (algebraMap ℚ A) (1 / 12) * a ^ 2 * ((algebraMap ℚ A) (1 / 2) * a)
        = (algebraMap ℚ A) (1 / 12 * (1 / 2)) * a ^ 3 := by rw [map_mul]; ring
      _ = (algebraMap ℚ A) (1 / 24) * a ^ 3 := by norm_num
  rw [h1, h2] at h
  have h3 : -((algebraMap ℚ A) (1 / 24) * a ^ 3) + (algebraMap ℚ A) (1 / 12) * a ^ 3 +
      -((algebraMap ℚ A) (1 / 24) * a ^ 3) = 0 := by
    have hq : (algebraMap ℚ A) (1 / 12) = (algebraMap ℚ A) (1 / 24 + 1 / 24) := by
      congr 1; norm_num
    rw [hq, map_add]; ring
  rw [h3, zero_add] at h
  exact h

end FormalSeries

section ChernAndTodd

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The Chern character `ch(E) = ∑ i, exp(x_i t)` for Chern roots `x : ι → A`. -/
noncomputable def chernChar {ι : Type*} [Fintype ι] (x : ι → A) : PowerSeries A :=
  ∑ i : ι, expSeries (x i)

/-- The Todd class `Td(E) = ∏ i, toddSeries1 (x_i)` for Chern roots `x : ι → A`. -/
noncomputable def toddClass {ι : Type*} [Fintype ι] (x : ι → A) : PowerSeries A :=
  ∏ i : ι, toddSeries1 (x i)

/-- The `k`-th elementary symmetric Chern class `c_k(E)` of Chern roots `x : ι → A`. -/
noncomputable def chernClass {ι : Type*} [Fintype ι] (k : ℕ) (x : ι → A) : A :=
  ∑ s ∈ Finset.univ.powersetCard k, ∏ i ∈ s, x i

theorem chernChar_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x : ι₁ → A) (y : ι₂ → A) :
    chernChar (Sum.elim x y) = chernChar x + chernChar y := by
  simp [chernChar, Fintype.sum_sum_type]

theorem chernChar_tensor {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x : ι₁ → A) (y : ι₂ → A) :
    chernChar (fun p : ι₁ × ι₂ => x p.1 + y p.2) = chernChar x * chernChar y := by
  simp only [chernChar, expSeries_add, Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem toddClass_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x : ι₁ → A) (y : ι₂ → A) :
    toddClass (Sum.elim x y) = toddClass x * toddClass y := by
  simp [toddClass, Fintype.prod_sum_type]

omit [Algebra ℚ A] in
theorem chernClass_zero {ι : Type*} [Fintype ι] (x : ι → A) :
    chernClass 0 x = 1 := by
  simp [chernClass]

omit [Algebra ℚ A] in
theorem chernClass_one {ι : Type*} [Fintype ι] (x : ι → A) :
    chernClass 1 x = ∑ i : ι, x i := by
  simp [chernClass, Finset.powersetCard_one]

private theorem toddClass_finset_coeffs {ι : Type*} [DecidableEq ι] (x : ι → A) (s : Finset ι) :
    let Td := ∏ i ∈ s, toddSeries1 (x i)
    let c₁ := ∑ i ∈ s, x i
    let c₂ := ∑ t ∈ s.powersetCard 2, ∏ i ∈ t, x i
    PowerSeries.coeff 0 Td = 1 ∧
    PowerSeries.coeff 1 Td = (1 / 2 : ℚ) • c₁ ∧
    PowerSeries.coeff 2 Td = (1 / 12 : ℚ) • (c₁ ^ 2 + c₂) ∧
    PowerSeries.coeff 3 Td = (1 / 24 : ℚ) • (c₁ * c₂) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : (∅ : Finset ι).powersetCard 2 = ∅ := by
      ext t; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp
    simp [Algebra.smul_def, he]
  | @insert a s has ih =>
    rcases ih with ⟨ih0, ih1, ih2, ih3⟩
    have hc1 : ∑ i ∈ insert a s, x i = x a + ∑ i ∈ s, x i := Finset.sum_insert has
    have hc2 : ∑ t ∈ (insert a s).powersetCard 2, ∏ i ∈ t, x i =
        x a * (∑ i ∈ s, x i) + ∑ t ∈ s.powersetCard 2, ∏ i ∈ t, x i := by
      rw [Finset.powersetCard_succ_insert has, Finset.sum_union]
      · rw [Finset.sum_image]
        · simp only [Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk]
          have hprod : ∀ b ∈ s, ∏ i ∈ insert a {b}, x i = x a * x b := fun b hb => by
            rw [Finset.prod_insert (by simp [(ne_of_mem_of_not_mem hb has).symm]),
              Finset.prod_singleton]
          rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum, add_comm]
        · intro t₁ ht₁ t₂ ht₂ heq
          have ha1 : a ∉ t₁ := fun ha => has ((Finset.mem_powersetCard.mp ht₁).1 ha)
          have ha2 : a ∉ t₂ := fun ha => has ((Finset.mem_powersetCard.mp ht₂).1 ha)
          have := congrArg (fun t => Finset.erase t a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_powersetCard] at ht1
        rw [Finset.mem_image] at ht2
        obtain ⟨u, _, rfl⟩ := ht2
        exact has (ht1.1 (Finset.mem_insert_self a u))
    have hprod_split : ∏ i ∈ insert a s, toddSeries1 (x i) =
        toddSeries1 (x a) * ∏ i ∈ s, toddSeries1 (x i) := Finset.prod_insert has
    rw [hprod_split, hc1, hc2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [PowerSeries.coeff_mul, ih0]
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k l => PowerSeries.coeff k (toddSeries1 (x a)) *
          PowerSeries.coeff l (∏ i ∈ s, toddSeries1 (x i)))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        coeff_zero_toddSeries1, coeff_one_toddSeries1, ih0, ih1, Algebra.smul_def]
      ring
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k l => PowerSeries.coeff k (toddSeries1 (x a)) *
          PowerSeries.coeff l (∏ i ∈ s, toddSeries1 (x i)))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.reduceSub, coeff_zero_toddSeries1, coeff_one_toddSeries1, coeff_two_toddSeries1,
        ih0, ih1, ih2, Algebra.smul_def]
      have h14 : (algebraMap ℚ A) (1 / 2) * (algebraMap ℚ A) (1 / 2) = (algebraMap ℚ A) (1 / 4) := by
        rw [← map_mul]; norm_num
      have h3 : (algebraMap ℚ A) (1 / 4) = (algebraMap ℚ A) (1 / 12) * 3 := by
        rw [← map_ofNat (algebraMap ℚ A) 3, ← map_mul]; norm_num
      calc 1 * ((algebraMap ℚ A) (1 / 12) * ((∑ i ∈ s, x i) ^ 2 + ∑ t ∈ s.powersetCard 2, ∏ i ∈ t, x i)) +
            (algebraMap ℚ A) (1 / 2) * x a * ((algebraMap ℚ A) (1 / 2) * ∑ i ∈ s, x i) +
            (algebraMap ℚ A) (1 / 12) * x a ^ 2 * 1
          = (algebraMap ℚ A) (1 / 12) * ((∑ i ∈ s, x i) ^ 2 + ∑ t ∈ s.powersetCard 2, ∏ i ∈ t, x i + x a ^ 2) +
              ((algebraMap ℚ A) (1 / 2) * (algebraMap ℚ A) (1 / 2)) * (x a * ∑ i ∈ s, x i) := by ring
        _ = (algebraMap ℚ A) (1 / 12) * ((x a + ∑ i ∈ s, x i) ^ 2 + (x a * ∑ i ∈ s, x i + ∑ t ∈ s.powersetCard 2, ∏ i ∈ t, x i)) := by
            rw [h14, h3]; ring
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k l => PowerSeries.coeff k (toddSeries1 (x a)) *
          PowerSeries.coeff l (∏ i ∈ s, toddSeries1 (x i)))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.reduceSub, coeff_zero_toddSeries1, coeff_one_toddSeries1, coeff_two_toddSeries1,
        coeff_three_toddSeries1, ih0, ih1, ih2, ih3, Algebra.smul_def]
      have h12 : (algebraMap ℚ A) (1 / 2) * (algebraMap ℚ A) (1 / 12) = (algebraMap ℚ A) (1 / 24) := by
        rw [← map_mul]; norm_num
      have h21 : (algebraMap ℚ A) (1 / 12) * (algebraMap ℚ A) (1 / 2) = (algebraMap ℚ A) (1 / 24) := by
        rw [← map_mul]; norm_num
      have hmid1 : (algebraMap ℚ A) (1 / 2) * x a *
            ((algebraMap ℚ A) (1 / 12) * ((∑ i ∈ s, x i) ^ 2 + ∑ t ∈ s.powersetCard 2, ∏ i ∈ t, x i)) =
          (algebraMap ℚ A) (1 / 24) * (x a * ((∑ i ∈ s, x i) ^ 2 + ∑ t ∈ s.powersetCard 2, ∏ i ∈ t, x i)) := by
        rw [← h12]; ring
      have hmid2 : (algebraMap ℚ A) (1 / 12) * x a ^ 2 * ((algebraMap ℚ A) (1 / 2) * ∑ i ∈ s, x i) =
          (algebraMap ℚ A) (1 / 24) * (x a ^ 2 * ∑ i ∈ s, x i) := by
        rw [← h21]; ring
      rw [hmid1, hmid2]
      ring

theorem toddClass_coeff_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → A) :
    PowerSeries.coeff 0 (toddClass x) = 1 :=
  (toddClass_finset_coeffs x Finset.univ).1

theorem toddClass_coeff_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → A) :
    PowerSeries.coeff 1 (toddClass x) = (1 / 2 : ℚ) • chernClass 1 x := by
  simpa [toddClass, chernClass_one] using (toddClass_finset_coeffs x Finset.univ).2.1

theorem toddClass_coeff_two {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → A) :
    PowerSeries.coeff 2 (toddClass x) =
      (1 / 12 : ℚ) • (chernClass 1 x ^ 2 + chernClass 2 x) := by
  rw [toddClass, chernClass_one, chernClass]
  exact (toddClass_finset_coeffs x Finset.univ).2.2.1

theorem toddClass_coeff_three {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → A) :
    PowerSeries.coeff 3 (toddClass x) =
      (1 / 24 : ℚ) • (chernClass 1 x * chernClass 2 x) := by
  rw [toddClass, chernClass_one, chernClass]
  exact (toddClass_finset_coeffs x Finset.univ).2.2.2

theorem chernChar_coeff_zero {ι : Type*} [Fintype ι] (x : ι → A) :
    PowerSeries.coeff 0 (chernChar x) = (Fintype.card ι : ℚ) • (1 : A) := by
  simp [chernChar, Algebra.smul_def]

theorem chernChar_coeff_one {ι : Type*} [Fintype ι] (x : ι → A) :
    PowerSeries.coeff 1 (chernChar x) = chernClass 1 x := by
  simp [chernChar, chernClass_one]

theorem chernChar_coeff_two {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → A) :
    PowerSeries.coeff 2 (chernChar x) =
      (1 / 2 : ℚ) • (chernClass 1 x ^ 2 - 2 • chernClass 2 x) := by
  simp only [chernChar, map_sum, coeff_expSeries, Nat.factorial_two, Nat.cast_ofNat]
  rw [chernClass_one, chernClass]
  have hsq : (∑ i : ι, x i) ^ 2 =
      ∑ i : ι, x i ^ 2 + 2 • ∑ t ∈ (Finset.univ : Finset ι).powersetCard 2, ∏ i ∈ t, x i := by
    have hpow : (∑ i : ι, x i) ^ 2 = ∑ i : ι, ∑ j : ι, x i * x j := by
      rw [sq, Finset.sum_mul_sum]
    have hsplit : ∑ i : ι, ∑ j : ι, x i * x j =
        ∑ i : ι, x i ^ 2 + 2 * ∑ t ∈ (Finset.univ : Finset ι).powersetCard 2, ∏ i ∈ t, x i := by
      have hdiag : ∀ i : ι, ∑ j : ι, x i * x j =
          x i ^ 2 + ∑ j ∈ Finset.univ.erase i, x i * x j := fun i => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      simp_rw [hdiag, Finset.sum_add_distrib]
      congr 1
      have hpair : ∑ t ∈ (Finset.univ : Finset ι).powersetCard 2, (2 : A) * ∏ i ∈ t, x i =
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x i * x j := by
        have hsum_off : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x i * x j =
            ∑ p ∈ (Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2), x p.1 * x p.2 := by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext j
          simp [Finset.mem_erase, ne_comm]
        rw [hsum_off]
        have hfib : (∑ p ∈ (Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2), x p.1 * x p.2) =
            ∑ t ∈ (Finset.univ : Finset ι).powersetCard 2,
              ∑ p ∈ ((Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2)).filter
                (fun p => ({p.1, p.2} : Finset ι) = t), x p.1 * x p.2 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ι × ι => ({p.1, p.2} : Finset ι))]
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_powersetCard]
          exact ⟨fun z hz => Finset.mem_univ z, Finset.card_pair hp.2⟩
        rw [hfib]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_powersetCard] at ht
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht.2
        have hfilt : ((Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2)).filter
            (fun p => ({p.1, p.2} : Finset ι) = {a, b}) = {(a, b), (b, a)} := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨huv, heq⟩
            have hu : u = a ∨ u = b := by
              have : u ∈ ({a, b} : Finset ι) := heq ▸ Finset.mem_insert_self u {v}
              simpa using this
            have hv : v = a ∨ v = b := by
              have : v ∈ ({a, b} : Finset ι) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
              simpa using this
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact absurd rfl huv
            · left; exact ⟨rfl, rfl⟩
            · right; exact ⟨rfl, rfl⟩
            · exact absurd rfl huv
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hab, rfl⟩
            · exact ⟨hab.symm, Finset.pair_comm u v⟩
        rw [hfilt, Finset.sum_pair (by simp [hab]), Finset.prod_pair hab]
        ring
      rw [← hpair, ← Finset.mul_sum]
    rw [hpow, hsplit, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hsq]
  simp only [Algebra.smul_def, ← Finset.mul_sum]
  have h12 : (algebraMap ℚ A) (1 / 2) * (2 : A) = 1 := by
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]; norm_num
  have hinv : (2 : ℚ)⁻¹ = 1 / 2 := by norm_num
  rw [hinv]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, map_ofNat] at hsq ⊢
  calc (algebraMap ℚ A) (1 / 2) * ∑ i : ι, x i ^ 2
      = (algebraMap ℚ A) (1 / 2) * (∑ i : ι, x i ^ 2 + 2 * ∑ t ∈ Finset.univ.powersetCard 2, ∏ i ∈ t, x i) -
          ((algebraMap ℚ A) (1 / 2) * 2) * ∑ t ∈ Finset.univ.powersetCard 2, ∏ i ∈ t, x i := by ring
    _ = (algebraMap ℚ A) (1 / 2) * (∑ i : ι, x i) ^ 2 -
          1 * ∑ t ∈ Finset.univ.powersetCard 2, ∏ i ∈ t, x i := by rw [← hsq, h12]
    _ = (algebraMap ℚ A) (1 / 2) * ((∑ i : ι, x i) ^ 2 - 2 * ∑ t ∈ Finset.univ.powersetCard 2, ∏ i ∈ t, x i) := by
        calc (algebraMap ℚ A) (1 / 2) * (∑ i : ι, x i) ^ 2 - 1 * ∑ t ∈ Finset.univ.powersetCard 2, ∏ i ∈ t, x i
            = (algebraMap ℚ A) (1 / 2) * (∑ i : ι, x i) ^ 2 -
                ((algebraMap ℚ A) (1 / 2) * 2) * ∑ t ∈ Finset.univ.powersetCard 2, ∏ i ∈ t, x i := by rw [h12]
          _ = (algebraMap ℚ A) (1 / 2) * ((∑ i : ι, x i) ^ 2 - 2 * ∑ t ∈ Finset.univ.powersetCard 2, ∏ i ∈ t, x i) := by ring
    _ = (algebraMap ℚ A) (1 / 2) * (∑ i : ι, x i ^ 2 + 2 * ∑ t ∈ Finset.univ.powersetCard 2, ∏ i ∈ t, x i -
          2 * ∑ t ∈ Finset.univ.powersetCard 2, ∏ i ∈ t, x i) := by rw [← hsq]

/-- **Dimension-1 Hirzebruch-Riemann-Roch** (curves):
For a bundle `E` of rank `r = Fintype.card ι_E` and tangent bundle `T` on a curve,
`coeff 1 (ch(E) * Td(T)) = r • (c₁(T) / 2) + c₁(E)`.
In particular, if `c₁(T) = (2 - 2 g) • pt` and `c₁(E) = degE • pt`,
then `coeff 1 (ch(E) * Td(T)) = (r * (1 - g) + degE) • pt`. -/
theorem hrr_dim_one {ι_E ι_T : Type*} [Fintype ι_E] [Fintype ι_T] [DecidableEq ι_T]
    (E : ι_E → A) (T : ι_T → A) :
    PowerSeries.coeff 1 (chernChar E * toddClass T) =
      (Fintype.card ι_E : ℚ) • ((1 / 2 : ℚ) • chernClass 1 T) + chernClass 1 E := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => PowerSeries.coeff k (chernChar E) * PowerSeries.coeff l (toddClass T))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSub, chernChar_coeff_zero, chernChar_coeff_one, toddClass_coeff_zero,
    toddClass_coeff_one]
  simp only [Algebra.smul_def]
  ring

theorem hrr_dim_one_curve {ι_E ι_T : Type*} [Fintype ι_E] [Fintype ι_T] [DecidableEq ι_T]
    (E : ι_E → A) (T : ι_T → A) (pt : A) (g degE : ℚ)
    (hT : chernClass 1 T = (2 * (1 - g)) • pt)
    (hE : chernClass 1 E = degE • pt) :
    PowerSeries.coeff 1 (chernChar E * toddClass T) =
      ((Fintype.card ι_E : ℚ) * (1 - g) + degE) • pt := by
  rw [hrr_dim_one, hT, hE]
  simp only [Algebra.smul_def]
  have h12 : (algebraMap ℚ A) (1 / 2) * (algebraMap ℚ A) (2 * (1 - g)) =
      (algebraMap ℚ A) (1 - g) := by
    rw [← map_mul]; congr 1; ring
  calc (algebraMap ℚ A) ↑(Fintype.card ι_E) * ((algebraMap ℚ A) (1 / 2) * ((algebraMap ℚ A) (2 * (1 - g)) * pt)) +
        (algebraMap ℚ A) degE * pt
      = (algebraMap ℚ A) ↑(Fintype.card ι_E) * ((algebraMap ℚ A) (1 / 2) * (algebraMap ℚ A) (2 * (1 - g))) * pt +
          (algebraMap ℚ A) degE * pt := by ring
    _ = (algebraMap ℚ A) (↑(Fintype.card ι_E) * (1 - g) + degE) * pt := by
        rw [h12, map_add, map_mul]; ring

/-- **Dimension-2 Hirzebruch-Riemann-Roch** (surfaces):
`coeff 2 (ch(E) * Td(T)) = r • ((c₁(T)² + c₂(T)) / 12) + c₁(E) * (c₁(T) / 2) + (c₁(E)² - 2 c₂(E)) / 2`. -/
theorem hrr_dim_two {ι_E ι_T : Type*} [Fintype ι_E] [DecidableEq ι_E]
    [Fintype ι_T] [DecidableEq ι_T]
    (E : ι_E → A) (T : ι_T → A) :
    PowerSeries.coeff 2 (chernChar E * toddClass T) =
      (Fintype.card ι_E : ℚ) • ((1 / 12 : ℚ) • (chernClass 1 T ^ 2 + chernClass 2 T)) +
        chernClass 1 E * ((1 / 2 : ℚ) • chernClass 1 T) +
        (1 / 2 : ℚ) • (chernClass 1 E ^ 2 - 2 • chernClass 2 E) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => PowerSeries.coeff k (chernChar E) * PowerSeries.coeff l (toddClass T))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSub, chernChar_coeff_zero, chernChar_coeff_one, chernChar_coeff_two,
    toddClass_coeff_zero, toddClass_coeff_one, toddClass_coeff_two]
  simp only [Algebra.smul_def]
  ring

/-- **Noether's formula** (HRR for the trivial line bundle `𝒪_S` on a surface):
`coeff 2 (Td(T)) = (c₁(T)² + c₂(T)) / 12`. -/
theorem noether_formula {ι_T : Type*} [Fintype ι_T] [DecidableEq ι_T] (T : ι_T → A) :
    PowerSeries.coeff 2 (toddClass T) =
      (1 / 12 : ℚ) • (chernClass 1 T ^ 2 + chernClass 2 T) :=
  toddClass_coeff_two T

end ChernAndTodd

end HirzebruchRiemannRoch
