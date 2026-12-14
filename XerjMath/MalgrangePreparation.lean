module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Malgrange Preparation Theorem (Formal Weierstrass Division and Preparation)

We formalize the formal Weierstrass division theorem and Weierstrass-Malgrange
preparation theorem over a complete local ring `(A, 𝔪)`:
1. A formal power series `g : PowerSeries A` is `y`-general of order `d : ℕ` if
   `PowerSeries.coeff i g ∈ 𝔪` for all `i < d` and `IsUnit (PowerSeries.coeff d g)`.
2. **Weierstrass Division (`weierstrass_division`)**:
   For any `f : PowerSeries A`, there exists a unique pair `(q, r) : PowerSeries A × Polynomial A`
   such that `f = q * g + (r : PowerSeries A)` and `r.degree < d`.
3. **Weierstrass-Malgrange Preparation (`weierstrass_preparation`)**:
   There exists a unique pair `(u, P) : PowerSeries A × Polynomial A` such that
   `IsUnit u`, `P` is a monic Weierstrass polynomial of degree `d`
   (`P.Monic ∧ P.natDegree = d ∧ ∀ i < d, P.coeff i ∈ 𝔪`), and
   `g = u * (P : PowerSeries A)`.
-/

@[expose] public section

namespace MalgrangePreparation

open PowerSeries

section Helpers

variable {A : Type*} [CommRing A]

/-- Truncation of a formal power series to a polynomial of degree `< d`. -/
noncomputable def trunc (d : ℕ) (f : PowerSeries A) : Polynomial A :=
  ∑ i ∈ Finset.range d, Polynomial.C (PowerSeries.coeff i f) * Polynomial.X ^ i

/-- Tail shift of a formal power series starting at index `d`:
`coeff n (shift d f) = coeff (n + d) f`. -/
noncomputable def shift (d : ℕ) (f : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + d) f

@[simp]
theorem coeff_trunc (d : ℕ) (f : PowerSeries A) (i : ℕ) :
    (trunc d f).coeff i = if i < d then PowerSeries.coeff i f else 0 := by
  dsimp only [trunc]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · exact fun hni => absurd (Finset.mem_range.mpr h) hni
  · rw [Finset.sum_eq_zero]
    intro j hj
    have hji : j ≠ i := fun heq => h (heq ▸ Finset.mem_range.mp hj)
    simp [hji.symm]

theorem degree_trunc_lt (d : ℕ) (f : PowerSeries A) :
    (trunc d f).degree < d := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_trunc]
  simp [not_lt.mpr hi]

@[simp]
theorem coeff_shift (d : ℕ) (f : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (shift d f) = PowerSeries.coeff (n + d) f := by
  simp [shift]

theorem trunc_add_X_pow_mul_shift (d : ℕ) (f : PowerSeries A) :
    (trunc d f : PowerSeries A) + PowerSeries.X ^ d * shift d f = f := by
  ext n
  simp only [map_add, Polynomial.coeff_coe, coeff_trunc, coeff_X_pow_mul']
  by_cases hn : n < d
  · have hnd : ¬ d ≤ n := not_le.mpr hn
    simp [hn, hnd]
  · have hdn : d ≤ n := not_lt.mp hn
    simp [hn, hdn, Nat.sub_add_cancel hdn]

theorem shift_add (d : ℕ) (f₁ f₂ : PowerSeries A) :
    shift d (f₁ + f₂) = shift d f₁ + shift d f₂ := by
  ext n; simp

theorem shift_neg (d : ℕ) (f : PowerSeries A) :
    shift d (-f) = -shift d f := by
  ext n; simp

theorem shift_sub (d : ℕ) (f₁ f₂ : PowerSeries A) :
    shift d (f₁ - f₂) = shift d f₁ - shift d f₂ := by
  ext n; simp

theorem shift_smul (d : ℕ) (a : A) (f : PowerSeries A) :
    shift d (a • f) = a • shift d f := by
  ext n; simp

theorem shift_poly_of_degree_lt (d : ℕ) {r : Polynomial A} (hr : r.degree < d) :
    shift d (r : PowerSeries A) = 0 := by
  ext n
  simp only [coeff_shift, Polynomial.coeff_coe, map_zero]
  exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr (by exact_mod_cast Nat.le_add_left d n))

theorem shift_X_pow_mul (d : ℕ) (f : PowerSeries A) :
    shift d (PowerSeries.X ^ d * f) = f := by
  ext n
  simp [coeff_X_pow_mul']

theorem eq_trunc_of_shift_eq_zero {d : ℕ} {f : PowerSeries A} (hf : shift d f = 0) :
    f = (trunc d f : PowerSeries A) := by
  have h := trunc_add_X_pow_mul_shift d f
  rw [hf, mul_zero, add_zero] at h
  exact h.symm

end Helpers

section DivisionAndPreparation

variable {A : Type*} [CommRing A]

/-- A formal power series `g : PowerSeries A` is `y`-general of order `d` over a local ring `A`
if its coefficients below `d` lie in the maximal ideal `𝔪` and its `d`-th coefficient is a unit. -/
def IsYGeneral [IsLocalRing A] (d : ℕ) (g : PowerSeries A) : Prop :=
  (∀ i < d, PowerSeries.coeff i g ∈ IsLocalRing.maximalIdeal A) ∧
    IsUnit (PowerSeries.coeff d g)

/-- A polynomial `P : Polynomial A` is a monic Weierstrass polynomial of degree `d`
if it is monic of `natDegree = d` and all lower coefficients lie in the maximal ideal `𝔪`. -/
def IsWeierstrassPoly [IsLocalRing A] (d : ℕ) (P : Polynomial A) : Prop :=
  P.Monic ∧ P.natDegree = d ∧ ∀ i < d, P.coeff i ∈ IsLocalRing.maximalIdeal A

private theorem coeff_mul_mem_ideal_pow {I : Ideal A} {k : ℕ}
    {f h : PowerSeries A} (hf : ∀ n, PowerSeries.coeff n f ∈ I ^ k) (n : ℕ) :
    PowerSeries.coeff n (f * h) ∈ I ^ k := by
  rw [PowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun ij _ => Ideal.mul_mem_right _ _ (hf ij.1)

private theorem coeff_mul_mem_ideal_pow_succ {I : Ideal A} {k : ℕ}
    {f g₀ : PowerSeries A} (hf : ∀ n, PowerSeries.coeff n f ∈ I ^ k)
    (hg₀ : ∀ n, PowerSeries.coeff n g₀ ∈ I) (n : ℕ) :
    PowerSeries.coeff n (f * g₀) ∈ I ^ (k + 1) := by
  rw [PowerSeries.coeff_mul, pow_succ]
  refine Submodule.sum_mem _ fun ij _ => Ideal.mul_mem_mul (hf ij.1) (hg₀ ij.2)

private theorem coeff_shift_mem_ideal_pow {I : Ideal A} {k : ℕ}
    {d : ℕ} {f : PowerSeries A} (hf : ∀ n, PowerSeries.coeff n f ∈ I ^ k) (n : ℕ) :
    PowerSeries.coeff n (shift d f) ∈ I ^ k := by
  rw [coeff_shift]
  exact hf (n + d)

private theorem isUnit_shift_of_isYGeneral [IsLocalRing A] {d : ℕ} {g : PowerSeries A}
    (hg : IsYGeneral d g) : IsUnit (shift d g) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simpa [← PowerSeries.coeff_zero_eq_constantCoeff_apply] using hg.2

/-- **Weierstrass Division Theorem** over a complete local ring `(A, 𝔪)`:
for any `y`-general power series `g` of order `d` and any `f : PowerSeries A`,
there exists a unique pair `(q, r) : PowerSeries A × Polynomial A` such that
`f = q * g + (r : PowerSeries A)` and `r.degree < d`. -/
theorem weierstrass_division [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {d : ℕ} {g : PowerSeries A} (hg : IsYGeneral d g) (f : PowerSeries A) :
    ∃! qr : PowerSeries A × Polynomial A,
      f = qr.1 * g + (qr.2 : PowerSeries A) ∧ qr.2.degree < d := by
  let 𝔪 := IsLocalRing.maximalIdeal A
  let g₀ : PowerSeries A := (trunc d g : PowerSeries A)
  have hg₀_mem : ∀ n, PowerSeries.coeff n g₀ ∈ 𝔪 := by
    intro n
    simp only [g₀, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with h
    · exact hg.1 n h
    · exact 𝔪.zero_mem
  have hu_unit : IsUnit (shift d g) := isUnit_shift_of_isYGeneral hg
  let u := hu_unit.unit
  let v : PowerSeries A := (u⁻¹ : (PowerSeries A)ˣ)
  have hvu : v * shift d g = 1 := hu_unit.unit.inv_mul
  have huv : shift d g * v = 1 := hu_unit.unit.mul_inv
  have hg_split : g = g₀ + PowerSeries.X ^ d * shift d g :=
    (trunc_add_X_pow_mul_shift d g).symm
  let T : PowerSeries A →ₗ[A] PowerSeries A :=
    { toFun := fun q => -(v * shift d (q * g₀))
      map_add' := fun q₁ q₂ => by
        simp only [add_mul, shift_add, mul_add, neg_add]
      map_smul' := fun a q => by
        simp only [smul_mul_assoc, shift_smul, mul_smul_comm, smul_neg, RingHom.id_apply] }
  have hT_pow : ∀ (n : ℕ) (p : PowerSeries A) (i : ℕ),
      PowerSeries.coeff i ((T ^ n) p) ∈ 𝔪 ^ n := by
    intro n
    induction n with
    | zero =>
      intro p i
      simp
    | succ n ih =>
      intro p i
      rw [pow_succ' T n, mul_apply_eq_comp]
      dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_neg]
      refine (𝔪 ^ (n + 1)).neg_mem ?_
      rw [mul_comm]
      refine coeff_mul_mem_ideal_pow (fun j => ?_) i
      refine coeff_shift_mem_ideal_pow (fun m => ?_) j
      exact coeff_mul_mem_ideal_pow_succ (ih p) hg₀_mem m
  have hfixed_iff : ∀ q : PowerSeries A,
      (∃ r : Polynomial A, f = q * g + (r : PowerSeries A) ∧ r.degree < d) ↔
        q = v * shift d f + T q := by
    intro q
    constructor
    · rintro ⟨r, hfr, hr⟩
      have hsf : shift d f = shift d (q * g) := by
        rw [hfr, shift_add, shift_poly_of_degree_lt d hr, add_zero]
      have hsqg : shift d (q * g) = shift d (q * g₀) + q * shift d g := by
        conv_lhs => rw [hg_split, mul_add]
        rw [shift_add, mul_left_comm, shift_X_pow_mul]
      rw [hsf, hsqg]
      calc q = q * (shift d g * v) := by rw [huv, mul_one]
        _ = v * (shift d (q * g₀) + q * shift d g) - v * shift d (q * g₀) := by ring
        _ = v * (shift d (q * g₀) + q * shift d g) + T q := by
            simp [T, sub_eq_add_neg]
    · intro hq
      let diff := f - q * g
      have hshift0 : shift d diff = 0 := by
        have hsqg : shift d (q * g) = shift d (q * g₀) + q * shift d g := by
          conv_lhs => rw [hg_split, mul_add]
          rw [shift_add, mul_left_comm, shift_X_pow_mul]
        have hmul : shift d g * (v * shift d f + T q) = shift d f - shift d (q * g₀) := by
          dsimp only [T]
          calc shift d g * (v * shift d f + -(v * shift d (q * g₀)))
              = (shift d g * v) * shift d f - (shift d g * v) * shift d (q * g₀) := by ring
            _ = shift d f - shift d (q * g₀) := by rw [huv, one_mul, one_mul]
        rw [← hq] at hmul
        dsimp only [diff]
        rw [shift_sub, hsqg, mul_comm q (shift d g), hmul]
        ring
      refine ⟨trunc d diff, ?_, degree_trunc_lt d diff⟩
      have htrunc := eq_trunc_of_shift_eq_zero hshift0
      dsimp only [diff] at htrunc ⊢
      linear_combination htrunc
  -- Uniqueness: if `q₁, q₂` are fixed points, `q₁ - q₂ = T^n (q₁ - q₂)`.
  have huniq : ∀ q₁ q₂ : PowerSeries A,
      q₁ = v * shift d f + T q₁ → q₂ = v * shift d f + T q₂ → q₁ = q₂ := by
    intro q₁ q₂ h1 h2
    have hdiff : q₁ - q₂ = T (q₁ - q₂) := by
      rw [map_sub]
      linear_combination h1 - h2
    have hiter : ∀ n : ℕ, q₁ - q₂ = (T ^ n) (q₁ - q₂) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ' T n, mul_apply_eq_comp, ← ih, ← hdiff]
    have hzero : q₁ - q₂ = 0 := by
      ext i
      rw [map_zero]
      rw [IsHausdorff.eq_iff_smodEq (I := 𝔪)]
      intro n
      have hmem : PowerSeries.coeff i (q₁ - q₂) ∈ 𝔪 ^ n := by
        rw [hiter n]
        exact hT_pow n (q₁ - q₂) i
      rw [SModEq.zero]
      simpa using hmem
    exact sub_eq_zero.mp hzero
  -- Existence: build `q` as the `𝔪`-adic limit of partial sums `∑_{n<N} T^n (v * shift d f)`.
  let q₀ : PowerSeries A := v * shift d f
  let S : ℕ → PowerSeries A := fun N => ∑ n ∈ Finset.range N, (T ^ n) q₀
  have hS_cauchy : ∀ i : ℕ, ∀ {m n : ℕ}, m ≤ n →
      PowerSeries.coeff i (S m) ≡ PowerSeries.coeff i (S n) [SMOD (𝔪 ^ m • ⊤ : Submodule A A)] := by
    intro i m n hmn
    rw [SModEq.sub_mem]
    have hdiff : S m - S n = - ∑ k ∈ Finset.Ico m n, (T ^ k) q₀ := by
      dsimp only [S]
      rw [← Finset.sum_range_add_sum_Ico _ hmn]
      ring
    rw [← map_sub, hdiff, map_neg, map_sum]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk => ?_)
    have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
    have hmem : PowerSeries.coeff i ((T ^ k) q₀) ∈ 𝔪 ^ k := hT_pow k q₀ i
    have hle : 𝔪 ^ k ≤ 𝔪 ^ m := Ideal.pow_le_pow_right hmk
    simpa using hle hmem
  have hex_coeff : ∀ i : ℕ, ∃ c : A, ∀ m : ℕ,
      PowerSeries.coeff i (S m) ≡ c [SMOD (𝔪 ^ m • ⊤ : Submodule A A)] :=
    fun i => IsPrecomplete.prec (inferInstance : IsPrecomplete 𝔪 A) (hS_cauchy i)
  choose c hc using hex_coeff
  let q : PowerSeries A := PowerSeries.mk c
  have hq_fixed : q = q₀ + T q := by
    ext i
    rw [IsHausdorff.eq_iff_smodEq (I := 𝔪)]
    intro m
    have h1 : PowerSeries.coeff i q ≡ PowerSeries.coeff i (S (m + 1))
        [SMOD (𝔪 ^ (m + 1) • ⊤ : Submodule A A)] := by
      simpa [q] using (hc i (m + 1)).symm
    have hS_succ : S (m + 1) = q₀ + T (S m) := by
      dsimp only [S]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_apply_eq_self, add_comm]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ' T k, mul_apply_eq_comp]
    have hT_congr : PowerSeries.coeff i (T (S m)) ≡ PowerSeries.coeff i (T q)
        [SMOD (𝔪 ^ (m + 1) • ⊤ : Submodule A A)] := by
      rw [SModEq.sub_mem, ← map_sub, ← map_sub]
      have hSmq : ∀ j, PowerSeries.coeff j (S m - q) ∈ 𝔪 ^ m := by
        intro j
        rw [map_sub]
        have hcj := hc j m
        rw [SModEq.sub_mem] at hcj
        simpa [q] using hcj
      have hTSmq : PowerSeries.coeff i (T (S m - q)) ∈ 𝔪 ^ (m + 1) := by
        dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_neg]
        refine (𝔪 ^ (m + 1)).neg_mem ?_
        rw [mul_comm]
        refine coeff_mul_mem_ideal_pow (fun j => ?_) i
        refine coeff_shift_mem_ideal_pow (fun r => ?_) j
        exact coeff_mul_mem_ideal_pow_succ hSmq hg₀_mem r
      simpa using hTSmq
    have h2 : PowerSeries.coeff i (S (m + 1)) ≡ PowerSeries.coeff i (q₀ + T q)
        [SMOD (𝔪 ^ (m + 1) • ⊤ : Submodule A A)] := by
      rw [hS_succ, map_add, map_add]
      exact SModEq.add SModEq.rfl hT_congr
    exact (h1.trans h2).mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ m)))
  obtain ⟨r, hfr, hr⟩ := (hfixed_iff q).mpr hq_fixed
  refine ⟨(q, r), ⟨hfr, hr⟩, ?_⟩
  rintro ⟨q', r'⟩ ⟨hfr', hr'⟩
  have hq'_fixed : q' = v * shift d f + T q' := (hfixed_iff q').mp ⟨r', hfr', hr'⟩
  have hqq' : q' = q := huniq q' q hq'_fixed hq_fixed
  have hrr' : (r' : PowerSeries A) = (r : PowerSeries A) := by
    dsimp only at hfr'
    rw [hqq', hfr] at hfr'
    exact add_left_cancel hfr'.symm
  have hr_eq : r' = r := by
    ext i
    have := congrArg (PowerSeries.coeff i) hrr'
    simpa using this
  exact Prod.ext hqq' hr_eq

/-- **Weierstrass-Malgrange Preparation Theorem** over a complete local ring `(A, 𝔪)`:
for any `y`-general power series `g` of order `d`, there exists a unique pair
`(u, P) : PowerSeries A × Polynomial A` such that `IsUnit u`,
`IsWeierstrassPoly d P`, and `g = u * (P : PowerSeries A)`. -/
theorem weierstrass_preparation [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {d : ℕ} {g : PowerSeries A} (hg : IsYGeneral d g) :
    ∃! uP : PowerSeries A × Polynomial A,
      IsUnit uP.1 ∧ IsWeierstrassPoly d uP.2 ∧ g = uP.1 * (uP.2 : PowerSeries A) := by
  let 𝔪 := IsLocalRing.maximalIdeal A
  obtain ⟨⟨q, r⟩, ⟨hdiv, hr_deg⟩, huniq⟩ := weierstrass_division hg (PowerSeries.X ^ d)
  let P : Polynomial A := Polynomial.X ^ d - r
  have hP_monic : P.Monic := by
    dsimp only [P]
    exact Polynomial.monic_X_pow_sub hr_deg
  have hP_deg : P.natDegree = d := by
    dsimp only [P]
    have hdeg_X : (Polynomial.X ^ d : Polynomial A).degree = d := Polynomial.degree_X_pow d
    have hr_lt_X : r.degree < (Polynomial.X ^ d : Polynomial A).degree := by
      rw [hdeg_X]; exact hr_deg
    have hdeg_P : (Polynomial.X ^ d - r).degree = (d : WithBot ℕ) := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hr_lt_X, hdeg_X]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_P
  have hP_eq : (P : PowerSeries A) = q * g := by
    dsimp only [P]
    dsimp only at hdiv
    push_cast
    rw [hdiv]
    ring
  have hr_mem : ∀ i : ℕ, r.coeff i ∈ 𝔪 := by
    intro i
    by_cases hi : i < d
    · have hcoeff := congrArg (PowerSeries.coeff i) hdiv
      simp only [coeff_X_pow, map_add, Polynomial.coeff_coe, hi.ne, ↓reduceIte] at hcoeff
      have hqg_mem : PowerSeries.coeff i (q * g) ∈ 𝔪 := by
        rw [PowerSeries.coeff_mul]
        refine Submodule.sum_mem _ fun ij hij => ?_
        have hj : ij.2 < d := by
          have := Finset.mem_antidiagonal.mp hij
          omega
        exact Ideal.mul_mem_left _ _ (hg.1 ij.2 hj)
      have hsum0 : PowerSeries.coeff i (q * g) + r.coeff i = 0 := hcoeff.symm
      have hreq : r.coeff i = -PowerSeries.coeff i (q * g) := eq_neg_of_add_eq_zero_right hsum0
      rw [hreq]
      exact 𝔪.neg_mem hqg_mem
    · rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr_deg (by exact_mod_cast not_lt.mp hi))]
      exact 𝔪.zero_mem
  have hP_mem : ∀ i < d, P.coeff i ∈ 𝔪 := by
    intro i hi
    dsimp only [P]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hi.ne, ↓reduceIte, zero_sub]
    exact 𝔪.neg_mem (hr_mem i)
  have hq_unit : IsUnit q := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hcoeff := congrArg (PowerSeries.coeff d) hdiv
    simp only [coeff_X_pow, ↓reduceIte, map_add, Polynomial.coeff_coe] at hcoeff
    have hr_d : r.coeff d = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr_deg le_rfl)
    rw [hr_d, add_zero] at hcoeff
    have hsplit : PowerSeries.coeff d (q * g) =
        PowerSeries.coeff 0 q * PowerSeries.coeff d g +
        ∑ ij ∈ Finset.antidiagonal d with ij ≠ (0, d),
          PowerSeries.coeff ij.1 q * PowerSeries.coeff ij.2 g := by
      rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _
        (Finset.mem_antidiagonal.mpr (zero_add d) : (0, d) ∈ Finset.antidiagonal d)]
      congr 1
      refine Finset.sum_congr (by ext ij; simp [Finset.mem_erase, and_comm]) fun _ _ => rfl
    have htail_mem : ∑ ij ∈ Finset.antidiagonal d with ij ≠ (0, d),
        PowerSeries.coeff ij.1 q * PowerSeries.coeff ij.2 g ∈ 𝔪 := by
      refine Submodule.sum_mem _ fun ij hij => ?_
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij
      have hj : ij.2 < d := by
        by_contra hge
        have hle : d ≤ ij.2 := not_lt.mp hge
        have heq : ij = (0, d) := Prod.ext (by omega) (by omega)
        exact hij.2 heq
      exact Ideal.mul_mem_left _ _ (hg.1 ij.2 hj)
    rw [hsplit] at hcoeff
    have h0_unit : IsUnit (PowerSeries.coeff 0 q * PowerSeries.coeff d g) := by
      have h1 : PowerSeries.coeff 0 q * PowerSeries.coeff d g = 1 -
          ∑ ij ∈ Finset.antidiagonal d with ij ≠ (0, d),
            PowerSeries.coeff ij.1 q * PowerSeries.coeff ij.2 g :=
        eq_sub_of_add_eq hcoeff.symm
      rw [h1]
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have h1_mem : (1 : A) ∈ 𝔪 := by
        have h := 𝔪.add_mem hmem htail_mem
        simpa using h
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one 𝔪).mpr h1_mem)
    exact isUnit_of_mul_isUnit_left h0_unit
  obtain ⟨u_q, hu_q⟩ := hq_unit
  let u : PowerSeries A := (u_q⁻¹ : (PowerSeries A)ˣ)
  have hu_unit : IsUnit u := (u_q⁻¹).isUnit
  have hg_eq : g = u * (P : PowerSeries A) := by
    calc g = (u_q⁻¹ : (PowerSeries A)ˣ) * (u_q * g) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = u * (P : PowerSeries A) := by rw [hu_q, hP_eq]
  refine ⟨(u, P), ⟨hu_unit, ⟨hP_monic, hP_deg, hP_mem⟩, hg_eq⟩, ?_⟩
  rintro ⟨u', P'⟩ ⟨hu'_unit, ⟨hP'_monic, hP'_deg, _⟩, hg'_eq⟩
  obtain ⟨u'_, hu'_⟩ := hu'_unit
  let q' : PowerSeries A := (u'_⁻¹ : (PowerSeries A)ˣ)
  let r' : Polynomial A := Polynomial.X ^ d - P'
  have hr'_deg : r'.degree < d := by
    dsimp only [r']
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro i hi
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · simp only [↓reduceIte]
      rw [← hP'_deg]
      exact sub_eq_zero.mpr hP'_monic.leadingCoeff.symm
    · simp [hlt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hP'_deg ▸ hlt)]
  have hdiv' : PowerSeries.X ^ d = q' * g + (r' : PowerSeries A) := by
    have hq'P' : q' * g = (P' : PowerSeries A) := by
      dsimp only at hu'_ hg'_eq
      rw [hg'_eq, ← hu'_, ← mul_assoc, Units.inv_mul, one_mul]
    dsimp only [r']
    push_cast
    rw [hq'P']
    ring
  have heq := huniq (q', r') ⟨hdiv', hr'_deg⟩
  have hqq' : q' = q := congrArg Prod.fst heq
  have hrr' : r' = r := congrArg Prod.snd heq
  have hu_eq : u' = u := by
    dsimp only at hu'_
    rw [← hu'_]
    dsimp only [u]
    have h2 : ((u'_⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) = (u_q : PowerSeries A) := by
      simpa [← hu_q] using hqq'
    calc (u'_ : PowerSeries A) = (u'_ : PowerSeries A) * 1 := (mul_one _).symm
      _ = u'_ * ((u_q : PowerSeries A) * ((u_q⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) := by
          rw [Units.mul_inv]
      _ = u'_ * (((u'_⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
            ((u_q⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) := by rw [← h2]
      _ = ((u_q⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) := by
          rw [← mul_assoc, Units.mul_inv, one_mul]
  have hP_eq' : P' = P := by
    dsimp only [r', P] at hrr' ⊢
    calc P' = Polynomial.X ^ d - (Polynomial.X ^ d - P') := (sub_sub_cancel _ _).symm
      _ = Polynomial.X ^ d - r := by rw [hrr']
  exact Prod.ext hu_eq hP_eq'

end DivisionAndPreparation

end MalgrangePreparation
