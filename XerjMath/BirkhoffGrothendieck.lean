module

public import Mathlib.Tactic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Birkhoff-Grothendieck Theorem (Q4916483)

This file formalizes the **Birkhoff-Grothendieck theorem** via Laurent matrix factorization
over a field `K`: every invertible `r × r` matrix `M` over the Laurent polynomial ring
`K[T;T⁻¹]` factors as
`M = A(T) * diag(T^{a_0}, ..., T^{a_{r-1}}) * B(T⁻¹)`
with `A ∈ GL_r(K[X])`, `B ∈ GL_r(K[X])` (evaluated at `T⁻¹`), and `a : Fin r → ℤ`
monotone (`a 0 ≤ a 1 ≤ ... ≤ a (r - 1)`). Moreover, the sorted tuple `a` is unique.

## Main Results

- `BirkhoffGrothendieck.negRingHom`: The ring homomorphism `K[X] →+* K[T;T⁻¹]` sending
  `X ↦ T⁻¹`, embedding `K[T⁻¹]` into `K[T;T⁻¹]`.
- `BirkhoffGrothendieck.birkhoff_grothendieck_factorization`: Existence of the factorization
  `M.val = A.val.map Polynomial.toLaurent * diagonal (fun i => T (a i)) * B.val.map negRingHom`
  with `Monotone a`.
- `BirkhoffGrothendieck.birkhoff_grothendieck_unique`: Uniqueness of the monotone
  Grothendieck splitting exponents `a : Fin r → ℤ`.
-/

@[expose] public section

namespace BirkhoffGrothendieck

open Polynomial LaurentPolynomial Matrix

section RingHoms

variable {K : Type*} [Field K]

/-- The ring homomorphism `K[X] →+* K[T;T⁻¹]` sending `X ↦ T (-1)` (i.e. `T⁻¹`). -/
noncomputable def negRingHom : K[X] →+* K[T;T⁻¹] :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

@[simp]
lemma negRingHom_C (c : K) : negRingHom (Polynomial.C c) = LaurentPolynomial.C c :=
  Polynomial.eval₂_C _ _

@[simp]
lemma negRingHom_X : negRingHom (Polynomial.X : K[X]) = LaurentPolynomial.T (-1) :=
  Polynomial.eval₂_X _ _

@[simp]
lemma negRingHom_X_pow (n : ℕ) :
    negRingHom ((Polynomial.X : K[X]) ^ n) = LaurentPolynomial.T (-(n : ℤ)) := by
  rw [map_pow, negRingHom_X, LaurentPolynomial.T_pow]
  congr 1
  omega

@[simp]
lemma toLaurent_X_pow (n : ℕ) :
    Polynomial.toLaurent ((Polynomial.X : K[X]) ^ n) = LaurentPolynomial.T (n : ℤ) := by
  rw [map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow]
  congr 1
  omega

private lemma coeff_C_mul_T (c : K) (n m : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T n).coeff m = if n = m then c else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_apply

private lemma coeff_sub_laurent (p q : K[T;T⁻¹]) (d : ℤ) :
    (p - q).coeff d = p.coeff d - q.coeff d := rfl

lemma negRingHom_coeff_pos (p : K[X]) {d : ℤ} (hd : 0 < d) :
    (negRingHom p).coeff d = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    have hadd : (negRingHom p + negRingHom q).coeff d =
        (negRingHom p).coeff d + (negRingHom q).coeff d := rfl
    rw [hadd, hp, hq, add_zero]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, negRingHom_C, negRingHom_X_pow,
      coeff_C_mul_T]
    split_ifs with h
    · omega
    · rfl

lemma toLaurent_coeff_neg (p : K[X]) {d : ℤ} (hd : d < 0) :
    (Polynomial.toLaurent p).coeff d = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    have hadd : (Polynomial.toLaurent p + Polynomial.toLaurent q).coeff d =
        (Polynomial.toLaurent p).coeff d + (Polynomial.toLaurent q).coeff d := rfl
    rw [hadd, hp, hq, add_zero]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, coeff_C_mul_T]
    split_ifs with h
    · omega
    · rfl

private lemma coeff_mul_T (p : K[T;T⁻¹]) (a d : ℤ) :
    (p * LaurentPolynomial.T a).coeff d = p.coeff (d - a) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [add_mul]
    have hadd : (p₁ * LaurentPolynomial.T a + p₂ * LaurentPolynomial.T a).coeff d =
        (p₁ * LaurentPolynomial.T a).coeff d + (p₂ * LaurentPolynomial.T a).coeff d := rfl
    rw [hadd, hp₁, hp₂]; rfl
  | C_mul_T n c =>
    rw [mul_assoc, ← LaurentPolynomial.T_add, coeff_C_mul_T, coeff_C_mul_T]
    split_ifs with h1 h2 h2 <;> first | rfl | omega

private lemma coeff_T_mul (a : ℤ) (p : K[T;T⁻¹]) (d : ℤ) :
    (LaurentPolynomial.T a * p).coeff d = p.coeff (d - a) := by
  rw [mul_comm, coeff_mul_T]

private lemma coeff_finset_sum {K ι : Type*} [Field K] [DecidableEq ι] (s : Finset ι)
    (f : ι → K[T;T⁻¹]) (d : ℤ) :
    (∑ m ∈ s, f m).coeff d = ∑ m ∈ s, (f m).coeff d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact Finsupp.add_apply _ _ d

end RingHoms

section ElementaryMatrices

variable {R : Type*} [CommRing R]

private lemma gl_det_ne_zero [Nontrivial R] {r : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin r) R) : U.val.det ≠ 0 := by
  intro h0
  have h1 : U.val.det * U.inv.det = 1 := by
    rw [← Matrix.det_mul, U.val_inv, Matrix.det_one]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

def elemMat {r : ℕ} (i j : Fin r) (c : R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun a b => if a = i ∧ b = j then c else 0

private lemma elemMat_mul_elemMat {r : ℕ} {i j : Fin r} (hij : i ≠ j) (c₁ c₂ : R) :
    elemMat i j c₁ * elemMat i j c₂ = 0 := by
  ext a b
  simp only [Matrix.mul_apply, elemMat, Matrix.of_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = j <;> by_cases hk' : k = i
  · exact absurd (hk'.symm.trans hk) hij
  · simp [hk']
  · simp [hk]
  · simp [hk, hk']

/-- Elementary transvection matrix `I + c * E_{i, j}` (`i ≠ j`) in `GL_r(R)`. -/
noncomputable def transvection {r : ℕ} (i j : Fin r) (hij : i ≠ j) (c : R) :
    Matrix.GeneralLinearGroup (Fin r) R where
  val := 1 + elemMat i j c
  inv := 1 - elemMat i j c
  val_inv := by
    calc (1 + elemMat i j c) * (1 - elemMat i j c)
        = 1 - elemMat i j c * elemMat i j c := by noncomm_ring
      _ = 1 := by rw [elemMat_mul_elemMat hij, sub_zero]
  inv_val := by
    calc (1 - elemMat i j c) * (1 + elemMat i j c)
        = 1 - elemMat i j c * elemMat i j c := by noncomm_ring
      _ = 1 := by rw [elemMat_mul_elemMat hij, sub_zero]

private lemma transvection_mul_apply {r : ℕ} {i j : Fin r} (hij : i ≠ j) (c : R)
    (Q : Matrix (Fin r) (Fin r) R) (a b : Fin r) :
    ((transvection i j hij c).val * Q) a b =
      if a = i then Q i b + c * Q j b else Q a b := by
  dsimp only [transvection]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  by_cases ha : a = i
  · simp only [ha, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp [elemMat]
    · intro k _ hkj; simp [elemMat, hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · simp only [ha, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    · simp
    · intro k _; simp [elemMat, ha]

private lemma mul_transvection_apply {r : ℕ} {i j : Fin r} (hij : i ≠ j) (c : R)
    (Q : Matrix (Fin r) (Fin r) R) (a b : Fin r) :
    (Q * (transvection i j hij c).val) a b =
      if b = j then Q a j + Q a i * c else Q a b := by
  dsimp only [transvection]
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  by_cases hb : b = j
  · simp only [hb, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp [elemMat]
    · intro k _ hki; simp [elemMat, hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [hb, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    · simp
    · intro k _; simp [elemMat, hb]

/-- Permutation matrix for `σ : Equiv.Perm (Fin r)` in `GL_r(R)`. -/
noncomputable def permGL {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    Matrix.GeneralLinearGroup (Fin r) R where
  val := Matrix.of fun a b => if σ a = b then 1 else 0
  inv := Matrix.of fun a b => if σ.symm a = b then 1 else 0
  val_inv := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a)]
    · simp [Equiv.symm_apply_apply]
    · intro k _ hk; simp [hk.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  inv_val := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm a)]
    · simp [Equiv.apply_symm_apply]
    · intro k _ hk; simp [hk.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Permutation matrix swapping `i` and `j` in `GL_r(R)`. -/
noncomputable def swapGL {r : ℕ} (i j : Fin r) : Matrix.GeneralLinearGroup (Fin r) R :=
  permGL (Equiv.swap i j)

private lemma swapGL_mul_apply {r : ℕ} (i j : Fin r) (Q : Matrix (Fin r) (Fin r) R)
    (a b : Fin r) :
    ((swapGL (R := R) i j).val * Q) a b = Q (Equiv.swap i j a) b := by
  rw [Matrix.mul_apply]
  have hterm : ∀ x : Fin r, (swapGL (R := R) i j).val a x * Q x b =
      if Equiv.swap i j a = x then Q x b else 0 := fun x => by
    simp only [swapGL, permGL, Matrix.of_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  simp [eq_comm]

/-- Diagonal scaling matrix in `GL_r(R)` given `u : Fin r → Rˣ`. -/
noncomputable def diagGL {r : ℕ} (u : Fin r → Rˣ) : Matrix.GeneralLinearGroup (Fin r) R where
  val := Matrix.diagonal (fun i => (u i : R))
  inv := Matrix.diagonal (fun i => (((u i)⁻¹ : Rˣ) : R))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- Embedding `GL_r(R)` into `GL_{r+1}(R)` in the bottom-right `r × r` block. -/
noncomputable def liftSucc {r : ℕ} (U : Matrix.GeneralLinearGroup (Fin r) R) :
    Matrix.GeneralLinearGroup (Fin (r + 1)) R := by
  let toMat (M : Matrix (Fin r) (Fin r) R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
    Matrix.of fun a b =>
      Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun a' => Fin.cases 0 (fun b' => M a' b') b) a
  have hmul : ∀ M N : Matrix (Fin r) (Fin r) R, toMat M * toMat N = toMat (M * N) := by
    intro M N
    ext a b
    simp only [Matrix.mul_apply, toMat, Matrix.of_apply]
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
    · simp
    · intro b'; simp
    · intro a'; simp
    · intro a' b'; simp
  have hone : toMat 1 = 1 := by
    ext a b
    refine Fin.cases ?_ ?_ a
    · refine Fin.cases ?_ ?_ b
      · simp [toMat]
      · intro b'; simp [toMat, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]
    · intro a'
      refine Fin.cases ?_ ?_ b
      · simp [toMat, Matrix.one_apply, Fin.succ_ne_zero]
      · intro b'; simp [toMat, Matrix.one_apply, Fin.succ_inj]
  exact ⟨toMat U.val, toMat U.inv,
    by rw [hmul, U.val_inv, hone],
    by rw [hmul, U.inv_val, hone]⟩

/-- Lifting a `2 × 2` matrix in `GL_2(R)` to `GL_r(R)` at distinct indices `i ≠ j`. -/
noncomputable def embed2 {r : ℕ} (i j : Fin r) (hij : i ≠ j)
    (G : Matrix.GeneralLinearGroup (Fin 2) R) :
    Matrix.GeneralLinearGroup (Fin r) R := by
  let toMat (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin r) (Fin r) R :=
    fun a b =>
      if a = i ∧ b = i then M 0 0
      else if a = i ∧ b = j then M 0 1
      else if a = j ∧ b = i then M 1 0
      else if a = j ∧ b = j then M 1 1
      else if a = b then 1
      else 0
  have hsum2 : ∀ f : Fin r → R, (∀ c, c ≠ i → c ≠ j → f c = 0) →
      ∑ c : Fin r, f c = f i + f j := fun f hf => by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    rw [Finset.sum_eq_zero (fun c hc => hf c
      (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1 (Finset.mem_erase.mp hc).1), add_zero]
  have hmul : ∀ M N : Matrix (Fin 2) (Fin 2) R, toMat M * toMat N = toMat (M * N) := by
    intro M N
    ext a b
    simp only [Matrix.mul_apply, toMat]
    by_cases ha_i : a = i <;> by_cases ha_j : a = j <;>
    by_cases hb_i : b = i <;> by_cases hb_j : b = j
    · exact absurd (ha_i.symm.trans ha_j) hij
    · exact absurd (ha_i.symm.trans ha_j) hij
    · exact absurd (ha_i.symm.trans ha_j) hij
    · exact absurd (ha_i.symm.trans ha_j) hij
    · exact absurd (hb_i.symm.trans hb_j) hij
    · rw [ha_i, hb_i]
      refine Eq.trans (hsum2 _ (fun c hci hcj => by simp [hci, hcj])) ?_
      simp [hij, hij.symm, Fin.sum_univ_two]
    · rw [ha_i, hb_j]
      refine Eq.trans (hsum2 _ (fun c hci hcj => by simp [hci, hcj])) ?_
      simp [hij.symm, Fin.sum_univ_two]
    · trans (0 : R)
      · erw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro c _
        by_cases hci : c = i <;> by_cases hcj : c = j <;>
          simp [hci, hcj, ha_i, hb_i, hb_j, Ne.symm hb_i, Ne.symm hb_j];
          (rintro rfl rfl; exact False.elim (hci rfl))
      · simp [ha_i, hb_i, hb_j, Ne.symm hb_i]
    · exact absurd (hb_i.symm.trans hb_j) hij
    · rw [ha_j, hb_i]
      refine Eq.trans (hsum2 _ (fun c hci hcj => by
        simp [hci, hcj, hcj.symm, hij, hij.symm])) ?_
      simp [hij, hij.symm, Fin.sum_univ_two]
    · rw [ha_j, hb_j]
      refine Eq.trans (hsum2 _ (fun c hci hcj => by
        simp [hci, hcj])) ?_
      simp [hij, hij.symm, Fin.sum_univ_two]
    · trans (0 : R)
      · erw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro c _
        by_cases hci : c = i <;> by_cases hcj : c = j <;>
          simp [hci, hcj, ha_j, hb_i, hb_j, hij.symm, Ne.symm hb_i, Ne.symm hb_j];
          (rintro rfl rfl; exact False.elim (hcj rfl))
      · simp [ha_j, hb_i, hb_j, hij.symm, Ne.symm hb_j]
    · exact absurd (hb_i.symm.trans hb_j) hij
    · trans (0 : R)
      · erw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro c _
        rw [hb_i]
        by_cases hci : c = i <;> by_cases hcj : c = j <;>
          simp [hci, hcj, ha_i, ha_j]
      · rw [hb_i]; simp [ha_i, ha_j]
    · trans (0 : R)
      · erw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro c _
        rw [hb_j]
        by_cases hci : c = i <;> by_cases hcj : c = j <;>
          simp [hci, hcj, ha_i, ha_j, hij.symm]
      · rw [hb_j]; simp [ha_i, ha_j, hij.symm]
    · erw [Matrix.mul_apply]
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b <;> simp [ha_i, ha_j, hb_i, hb_j, hab]
      · intro c _ hca
        by_cases hci : c = i <;> by_cases hcj : c = j <;>
          simp [hci, hcj, ha_i, ha_j, hca.symm]
      · intro ha_mem; exact absurd (Finset.mem_univ a) ha_mem
  have hone : toMat 1 = 1 := by
    ext a b
    by_cases ha_i : a = i <;> by_cases ha_j : a = j <;>
    by_cases hb_i : b = i <;> by_cases hb_j : b = j <;>
      simp [toMat, ha_i, ha_j, hb_i, hb_j, hij, hij.symm, Matrix.one_apply]
  exact ⟨toMat G.val, toMat G.inv,
    by rw [hmul, G.val_inv, hone],
    by rw [hmul, G.inv_val, hone]⟩

private lemma map_GL_mul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {r : ℕ}
    (U V : Matrix.GeneralLinearGroup (Fin r) R) :
    ((U * V).val.map f) = U.val.map f * V.val.map f :=
  f.mapMatrix.map_mul U.val V.val

end ElementaryMatrices

section PolynomialReduction

open Classical in
private lemma natDegree_mod_lt_of_ne_zero {K : Type*} [Field K] {a b : K[X]} (hb : b ≠ 0)
    (_hle : b.natDegree ≤ a.natDegree) :
    (if a % b = 0 then 0 else (a % b).natDegree + 1) < a.natDegree + 1 := by
  by_cases h0 : a % b = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hdeg : b.natDegree = 0
    · exfalso; apply h0
      have hb_unit : IsUnit b := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
        exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (by
          intro hc; apply hb; rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc, map_zero]))
      exact EuclideanDomain.mod_eq_zero.mpr (hb_unit.dvd)
    · have := Polynomial.natDegree_mod_lt a hdeg
      omega

open Classical in
/-- Every matrix `P` over `K[X]` with `det P ≠ 0` can be upper-triangularized by left
multiplication by `U ∈ GL_r(K[X])`. -/
private lemma exists_upperTriangular_of_det_ne_zero {K : Type*} [Field K] :
    ∀ {r : ℕ} (P : Matrix (Fin r) (Fin r) K[X]), P.det ≠ 0 →
      ∃ U : Matrix.GeneralLinearGroup (Fin r) K[X],
        ∀ i j : Fin r, j < i → (U.val * P) i j = 0
  | 0, _, _ => ⟨1, fun i => i.elim0⟩
  | r + 1, P, hdet => by
    have hcol0 : ∃ U₁ : Matrix.GeneralLinearGroup (Fin (r + 1)) K[X],
        (U₁.val * P) 0 0 ≠ 0 ∧ ∀ i : Fin (r + 1), 0 < i → (U₁.val * P) i 0 = 0 := by
      suffices h : ∀ (n : ℕ) (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) K[X]),
          Q.det ≠ 0 →
          (∑ i : Fin (r + 1), if Q i 0 = 0 then 0 else (Q i 0).natDegree + 1) ≤ n →
          ∃ U₁ : Matrix.GeneralLinearGroup (Fin (r + 1)) K[X],
            (U₁.val * Q) 0 0 ≠ 0 ∧ ∀ i : Fin (r + 1), 0 < i → (U₁.val * Q) i 0 = 0 by
        exact h _ P hdet le_rfl
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro Q hQdet hdeg
        by_cases hdone : ∀ i : Fin (r + 1), 0 < i → Q i 0 = 0
        · refine ⟨1, ?_, fun i hi => by simpa using hdone i hi⟩
          intro h00
          rw [Units.val_one, one_mul] at h00
          have hcol_zero : ∀ i : Fin (r + 1), Q i 0 = 0 := fun i => by
            rcases eq_or_lt_of_le (Fin.zero_le i) with heq | hi
            · rw [← heq]; exact h00
            · exact hdone i hi
          exact hQdet (Matrix.det_eq_zero_of_column_eq_zero 0 hcol_zero)
        · push Not at hdone
          rcases hdone with ⟨i₀, hi₀_pos, hi₀_ne⟩
          by_cases h00 : Q 0 0 = 0
          · let S : Matrix.GeneralLinearGroup (Fin (r + 1)) K[X] := swapGL 0 i₀
            have hSdet : (S.val * Q).det ≠ 0 := by
              rw [Matrix.det_mul]; exact mul_ne_zero (gl_det_ne_zero S) hQdet
            let Q' := S.val * Q
            have hQ'00 : Q' 0 0 ≠ 0 := by
              simp only [Q', S, swapGL_mul_apply, Equiv.swap_apply_left]; exact hi₀_ne
            have hdeg' : (∑ i : Fin (r + 1), if Q' i 0 = 0 then 0 else (Q' i 0).natDegree + 1) ≤ n := by
              have hsum_eq : (∑ i : Fin (r + 1), if Q' i 0 = 0 then 0 else (Q' i 0).natDegree + 1) =
                  (∑ i : Fin (r + 1), if Q i 0 = 0 then 0 else (Q i 0).natDegree + 1) := by
                refine Finset.sum_equiv (Equiv.swap 0 i₀) (by simp) fun i _ => ?_
                have hQi : Q' i 0 = Q (Equiv.swap 0 i₀ i) 0 := by
                  simp only [Q', S, swapGL_mul_apply]
                rw [hQi]
              linarith
            by_cases hdone' : ∀ i : Fin (r + 1), 0 < i → Q' i 0 = 0
            · exact ⟨S, hQ'00, hdone'⟩
            · push Not at hdone'
              rcases hdone' with ⟨i₁, hi₁_pos, hi₁_ne⟩
              by_cases hle : (Q' 0 0).natDegree ≤ (Q' i₁ 0).natDegree
              · let q := Q' i₁ 0 / Q' 0 0
                let E := transvection i₁ 0 hi₁_pos.ne' (-q)
                have hEdet : (E.val * Q').det ≠ 0 := by
                  rw [Matrix.det_mul]; exact mul_ne_zero (gl_det_ne_zero E) hSdet
                have hlt : (∑ i : Fin (r + 1), if (E.val * Q') i 0 = 0 then 0 else ((E.val * Q') i 0).natDegree + 1) < n := by
                  have hrem : (E.val * Q') i₁ 0 = Q' i₁ 0 % Q' 0 0 := by
                    rw [transvection_mul_apply]
                    simp only [↓reduceIte, neg_mul, q]
                    rw [EuclideanDomain.mod_eq_sub_mul_div, mul_comm (Q' i₁ 0 / Q' 0 0) (Q' 0 0)]
                    ring
                  have hother : ∀ i : Fin (r + 1), i ≠ i₁ → (E.val * Q') i 0 = Q' i 0 := fun i hi => by
                    rw [transvection_mul_apply]; simp [hi]
                  have hdrop : (if (E.val * Q') i₁ 0 = 0 then 0 else ((E.val * Q') i₁ 0).natDegree + 1) <
                      (Q' i₁ 0).natDegree + 1 := by
                    rw [hrem]
                    exact natDegree_mod_lt_of_ne_zero hQ'00 hle
                  have hle_sum : (∑ i : Fin (r + 1), if (E.val * Q') i 0 = 0 then 0 else ((E.val * Q') i 0).natDegree + 1) <
                      ∑ i : Fin (r + 1), if Q' i 0 = 0 then 0 else (Q' i 0).natDegree + 1 := by
                    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₁, Finset.mem_univ _, ?_⟩
                    · by_cases hi : i = i₁
                      · subst hi; simp [hi₁_ne]; omega
                      · rw [hother i hi]
                    · simp [hi₁_ne]; simpa [hi₁_ne] using hdrop
                  omega
                obtain ⟨U', hU'0, hU'i⟩ := ih _ hlt (E.val * Q') hEdet le_rfl
                refine ⟨U' * E * S, ?_, ?_⟩
                · simpa [mul_assoc, Q'] using hU'0
                · simpa [mul_assoc, Q'] using hU'i
              · let S₂ := swapGL (R := K[X]) 0 i₁
                let Q'' := S₂.val * Q'
                have hQ''det : Q''.det ≠ 0 := by
                  rw [Matrix.det_mul]; exact mul_ne_zero (gl_det_ne_zero S₂) hSdet
                have hQ''0 : Q'' 0 0 = Q' i₁ 0 := by
                  dsimp only [Q'', S₂]; rw [swapGL_mul_apply, Equiv.swap_apply_left]
                have hQ''i : Q'' i₁ 0 = Q' 0 0 := by
                  dsimp only [Q'', S₂]; rw [swapGL_mul_apply, Equiv.swap_apply_right]
                let q := Q'' i₁ 0 / Q'' 0 0
                let E := transvection i₁ 0 hi₁_pos.ne' (-q)
                have hEdet : (E.val * Q'').det ≠ 0 := by
                  rw [Matrix.det_mul]; exact mul_ne_zero (gl_det_ne_zero E) hQ''det
                have hlt : (∑ i : Fin (r + 1), if (E.val * Q'') i 0 = 0 then 0 else ((E.val * Q'') i 0).natDegree + 1) < n := by
                  have hrem : (E.val * Q'') i₁ 0 = Q'' i₁ 0 % Q'' 0 0 := by
                    rw [transvection_mul_apply]
                    simp only [↓reduceIte, neg_mul, q]
                    rw [EuclideanDomain.mod_eq_sub_mul_div, mul_comm (Q'' i₁ 0 / Q'' 0 0) (Q'' 0 0)]
                    ring
                  have hother : ∀ i : Fin (r + 1), i ≠ i₁ → (E.val * Q'') i 0 = Q'' i 0 := fun i hi => by
                    rw [transvection_mul_apply]; simp [hi]
                  have hdrop : (if (E.val * Q'') i₁ 0 = 0 then 0 else ((E.val * Q'') i₁ 0).natDegree + 1) <
                      (Q'' i₁ 0).natDegree + 1 := by
                    rw [hrem]
                    exact natDegree_mod_lt_of_ne_zero (hQ''0 ▸ hi₁_ne) (by rw [hQ''0, hQ''i]; omega)
                  have hsum_Q'' : (∑ i : Fin (r + 1), if Q'' i 0 = 0 then 0 else (Q'' i 0).natDegree + 1) =
                      ∑ i : Fin (r + 1), if Q' i 0 = 0 then 0 else (Q' i 0).natDegree + 1 := by
                    refine Finset.sum_equiv (Equiv.swap 0 i₁) (by simp) fun i _ => ?_
                    have hQi : Q'' i 0 = Q' (Equiv.swap 0 i₁ i) 0 := by
                      simp only [Q'', S₂, swapGL_mul_apply]
                    rw [hQi]
                  have hle_sum : (∑ i : Fin (r + 1), if (E.val * Q'') i 0 = 0 then 0 else ((E.val * Q'') i 0).natDegree + 1) <
                      ∑ i : Fin (r + 1), if Q'' i 0 = 0 then 0 else (Q'' i 0).natDegree + 1 := by
                    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₁, Finset.mem_univ _, ?_⟩
                    · by_cases hi : i = i₁
                      · subst hi; rw [hQ''i]; simp [hQ'00]; rw [← hQ''i]; omega
                      · rw [hother i hi]
                    · rw [hQ''i]; simp [hQ'00]; rw [← hQ''i]; simpa [hQ'00] using hdrop
                  omega
                obtain ⟨U', hU'0, hU'i⟩ := ih _ hlt (E.val * Q'') hEdet le_rfl
                refine ⟨U' * E * S₂ * S, ?_, ?_⟩
                · simpa [mul_assoc, Q'', Q'] using hU'0
                · simpa [mul_assoc, Q'', Q'] using hU'i
          · by_cases hle : (Q 0 0).natDegree ≤ (Q i₀ 0).natDegree
            · let q := Q i₀ 0 / Q 0 0
              let E := transvection i₀ 0 hi₀_pos.ne' (-q)
              have hEdet : (E.val * Q).det ≠ 0 := by
                rw [Matrix.det_mul]; exact mul_ne_zero (gl_det_ne_zero E) hQdet
              have hlt : (∑ i : Fin (r + 1), if (E.val * Q) i 0 = 0 then 0 else ((E.val * Q) i 0).natDegree + 1) < n := by
                have hrem : (E.val * Q) i₀ 0 = Q i₀ 0 % Q 0 0 := by
                  rw [transvection_mul_apply]
                  simp only [↓reduceIte, neg_mul, q]
                  rw [EuclideanDomain.mod_eq_sub_mul_div, mul_comm (Q i₀ 0 / Q 0 0) (Q 0 0)]
                  ring
                have hother : ∀ i : Fin (r + 1), i ≠ i₀ → (E.val * Q) i 0 = Q i 0 := fun i hi => by
                  rw [transvection_mul_apply]; simp [hi]
                have hdrop : (if (E.val * Q) i₀ 0 = 0 then 0 else ((E.val * Q) i₀ 0).natDegree + 1) <
                    (Q i₀ 0).natDegree + 1 := by
                  rw [hrem]
                  exact natDegree_mod_lt_of_ne_zero h00 hle
                have hle_sum : (∑ i : Fin (r + 1), if (E.val * Q) i 0 = 0 then 0 else ((E.val * Q) i 0).natDegree + 1) <
                    ∑ i : Fin (r + 1), if Q i 0 = 0 then 0 else (Q i 0).natDegree + 1 := by
                  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
                  · by_cases hi : i = i₀
                    · subst hi; simp [hi₀_ne]; omega
                    · rw [hother i hi]
                  · simp [hi₀_ne]; simpa [hi₀_ne] using hdrop
                omega
              obtain ⟨U', hU'0, hU'i⟩ := ih _ hlt (E.val * Q) hEdet le_rfl
              refine ⟨U' * E, ?_, ?_⟩
              · simpa [mul_assoc] using hU'0
              · simpa [mul_assoc] using hU'i
            · let S := swapGL (R := K[X]) 0 i₀
              let Q' := S.val * Q
              have hQ'det : Q'.det ≠ 0 := by
                rw [Matrix.det_mul]; exact mul_ne_zero (gl_det_ne_zero S) hQdet
              have hQ'0 : Q' 0 0 = Q i₀ 0 := by
                simp only [Q', S, swapGL_mul_apply, Equiv.swap_apply_left]
              have hQ'i : Q' i₀ 0 = Q 0 0 := by
                simp only [Q', S, swapGL_mul_apply, Equiv.swap_apply_right]
              let q := Q' i₀ 0 / Q' 0 0
              let E := transvection i₀ 0 hi₀_pos.ne' (-q)
              have hEdet : (E.val * Q').det ≠ 0 := by
                rw [Matrix.det_mul]; exact mul_ne_zero (gl_det_ne_zero E) hQ'det
              have hlt : (∑ i : Fin (r + 1), if (E.val * Q') i 0 = 0 then 0 else ((E.val * Q') i 0).natDegree + 1) < n := by
                have hrem : (E.val * Q') i₀ 0 = Q' i₀ 0 % Q' 0 0 := by
                  rw [transvection_mul_apply]
                  simp only [↓reduceIte, neg_mul, q]
                  rw [EuclideanDomain.mod_eq_sub_mul_div, mul_comm (Q' i₀ 0 / Q' 0 0) (Q' 0 0)]
                  ring
                have hother : ∀ i : Fin (r + 1), i ≠ i₀ → (E.val * Q') i 0 = Q' i 0 := fun i hi => by
                  rw [transvection_mul_apply]; simp [hi]
                have hdrop : (if (E.val * Q') i₀ 0 = 0 then 0 else ((E.val * Q') i₀ 0).natDegree + 1) <
                    (Q' i₀ 0).natDegree + 1 := by
                  rw [hrem]
                  exact natDegree_mod_lt_of_ne_zero (hQ'0 ▸ hi₀_ne) (by rw [hQ'0, hQ'i]; omega)
                have hsum_Q' : (∑ i : Fin (r + 1), if Q' i 0 = 0 then 0 else (Q' i 0).natDegree + 1) =
                    ∑ i : Fin (r + 1), if Q i 0 = 0 then 0 else (Q i 0).natDegree + 1 := by
                  refine Finset.sum_equiv (Equiv.swap 0 i₀) (by simp) fun i _ => ?_
                  have hQi : Q' i 0 = Q (Equiv.swap 0 i₀ i) 0 := by
                    simp only [Q', S, swapGL_mul_apply]
                  rw [hQi]
                have hle_sum : (∑ i : Fin (r + 1), if (E.val * Q') i 0 = 0 then 0 else ((E.val * Q') i 0).natDegree + 1) <
                    ∑ i : Fin (r + 1), if Q' i 0 = 0 then 0 else (Q' i 0).natDegree + 1 := by
                  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
                  · by_cases hi : i = i₀
                    · subst hi; rw [hQ'i]; simp [h00]; rw [← hQ'i]; omega
                    · rw [hother i hi]
                  · rw [hQ'i]; simp [h00]; rw [← hQ'i]; simpa [h00] using hdrop
                omega
              obtain ⟨U', hU'0, hU'i⟩ := ih _ hlt (E.val * Q') hEdet le_rfl
              refine ⟨U' * E * S, ?_, ?_⟩
              · simpa [mul_assoc, Q'] using hU'0
              · simpa [mul_assoc, Q'] using hU'i
    rcases hcol0 with ⟨U₁, hU1_00, hU1_col⟩
    let Q := U₁.val * P
    have hQdet : Q.det ≠ 0 := by
      rw [Matrix.det_mul]; exact mul_ne_zero (gl_det_ne_zero U₁) hdet
    let P' : Matrix (Fin r) (Fin r) K[X] := Matrix.of fun i j => Q i.succ j.succ
    have hQdet_eq : Q.det = Q 0 0 * P'.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hrest : ∑ i : Fin r, (-1 : K[X]) ^ (i.succ : ℕ) * Q i.succ 0 *
          (Q.submatrix i.succ.succAbove Fin.succ).det = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hQi0 : Q i.succ 0 = 0 := hU1_col i.succ (Fin.succ_pos i)
        rw [hQi0, mul_zero, zero_mul]
      rw [hrest, add_zero]
      simp [P', Matrix.submatrix]
    have hP'det : P'.det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQdet_eq
      exact hQdet hQdet_eq
    obtain ⟨U₂, hU₂⟩ := exists_upperTriangular_of_det_ne_zero P' hP'det
    refine ⟨liftSucc U₂ * U₁, fun i j hji => ?_⟩
    rw [Units.val_mul, mul_assoc]
    change ((liftSucc U₂).val * Q) i j = 0
    simp only [liftSucc, Matrix.mul_apply, Matrix.of_apply]
    have hQ_col : ∀ k : Fin (r + 1), 0 < k → Q k 0 = 0 := hU1_col
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · exact absurd hji (not_lt_of_ge (Fin.zero_le j))
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, zero_mul]
        have hsum0 : ∑ x : Fin r, U₂.val i' x * Q x.succ 0 = 0 :=
          Finset.sum_eq_zero fun x _ => by rw [hQ_col x.succ (Fin.succ_pos x), mul_zero]
        rw [zero_add, hsum0]
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
        have hij' : j' < i' := Fin.succ_lt_succ_iff.mp hji
        have := hU₂ i' j' hij'
        simpa [Matrix.mul_apply, P'] using this

/-- If `d ∣ C c * X ^ m` in `K[X]` with `c ≠ 0`, then `d = C u * X ^ a` for some `u ≠ 0` and `a : ℕ`. -/
private lemma eq_C_mul_X_pow_of_dvd_C_mul_X_pow {K : Type*} [Field K] :
    ∀ (m : ℕ) {d : K[X]} {c : K}, c ≠ 0 → d ∣ Polynomial.C c * Polynomial.X ^ m →
      ∃ (u : K), u ≠ 0 ∧ ∃ a : ℕ, d = Polynomial.C u * Polynomial.X ^ a
  | 0, d, c, hc, hdvd => by
    simp only [pow_zero, mul_one] at hdvd
    have hc_ne : Polynomial.C c ≠ 0 := Polynomial.C_ne_zero.mpr hc
    have hd_ne : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdvd; exact hc_ne hdvd
    have hdeg : d.natDegree ≤ 0 := by
      have := Polynomial.natDegree_le_of_dvd hdvd hc_ne
      simpa using this
    have hdeg0 : d.natDegree = 0 := Nat.le_zero.mp hdeg
    refine ⟨d.coeff 0, ?_, 0, ?_⟩
    · intro h0
      apply hd_ne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero]
    · simp [← Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
  | m + 1, d, c, hc, hdvd => by
    by_cases hX : Polynomial.X ∣ d
    · rcases hX with ⟨d', rfl⟩
      have hdvd' : d' ∣ Polynomial.C c * Polynomial.X ^ m := by
        have h1 : Polynomial.X * d' ∣ Polynomial.X * (Polynomial.C c * Polynomial.X ^ m) := by
          calc Polynomial.X * d' ∣ Polynomial.C c * Polynomial.X ^ (m + 1) := hdvd
            _ = Polynomial.X * (Polynomial.C c * Polynomial.X ^ m) := by rw [pow_succ']; ring
        exact (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp h1
      obtain ⟨u, hu, a, rfl⟩ := eq_C_mul_X_pow_of_dvd_C_mul_X_pow m hc hdvd'
      refine ⟨u, hu, a + 1, ?_⟩
      rw [pow_succ']; ring
    · have hcop : IsCoprime d Polynomial.X :=
        (Polynomial.irreducible_X.coprime_iff_not_dvd).mpr hX |>.symm
      have hdvd0 : d ∣ Polynomial.C c :=
        (hcop.pow_right).dvd_of_dvd_mul_right hdvd
      exact eq_C_mul_X_pow_of_dvd_C_mul_X_pow 0 hc (by simpa using hdvd0)

open Classical in
/-- Every Laurent polynomial matrix can be cleared of negative powers of `T` by multiplying by `T^k`. -/
private lemma exists_nat_shift_toLaurent {K : Type*} [Field K] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) K[T;T⁻¹]) :
    ∃ (k : ℕ) (P : Matrix (Fin r) (Fin r) K[X]),
      (LaurentPolynomial.T (k : ℤ) : K[T;T⁻¹]) • M = P.map Polynomial.toLaurent := by
  let S : Finset ℤ := Finset.univ.biUnion fun ij : Fin r × Fin r => (M ij.1 ij.2).coeff.support
  let m : ℤ := S.fold min 0 id
  let k : ℕ := (-m).toNat
  have hk : ∀ (i j : Fin r) (d : ℤ), d ∈ (M i j).coeff.support → -(k : ℤ) ≤ d := by
    intro i j d hd
    have hmem : d ∈ S := Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hd⟩
    have hm_le : m ≤ d := (Finset.fold_min_le (s := S) (b := 0) (f := id) (c := d)).mpr (Or.inr ⟨d, hmem, le_rfl⟩)
    omega
  -- Construct polynomial P i j from (T k * M i j)
  let P : Matrix (Fin r) (Fin r) K[X] := Matrix.of fun i j =>
    ∑ d ∈ (M i j).coeff.support, Polynomial.C ((M i j).coeff d) * Polynomial.X ^ (k + d).toNat
  refine ⟨k, P, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, P, Matrix.of_apply,
    map_sum, map_mul, Polynomial.toLaurent_C, toLaurent_X_pow]
  have hsum : ∑ d ∈ (M i j).coeff.support,
      LaurentPolynomial.C ((M i j).coeff d) * LaurentPolynomial.T (((k + d).toNat : ℕ) : ℤ) =
      LaurentPolynomial.T (k : ℤ) *
        ∑ d ∈ (M i j).coeff.support, LaurentPolynomial.C ((M i j).coeff d) * LaurentPolynomial.T d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hkd : (((k + d).toNat : ℕ) : ℤ) = k + d := by
      have := hk i j d hd; omega
    calc LaurentPolynomial.C ((M i j).coeff d) * LaurentPolynomial.T (((k + d).toNat : ℕ) : ℤ)
        = LaurentPolynomial.C ((M i j).coeff d) * LaurentPolynomial.T (k + d) := by rw [hkd]
      _ = LaurentPolynomial.C ((M i j).coeff d) * (LaurentPolynomial.T (k : ℤ) * LaurentPolynomial.T d) := by
          rw [LaurentPolynomial.T_add]
      _ = LaurentPolynomial.T (k : ℤ) * (LaurentPolynomial.C ((M i j).coeff d) * LaurentPolynomial.T d) := by
          ring
  rw [hsum]
  suffices h : M i j = ∑ d ∈ (M i j).coeff.support,
      LaurentPolynomial.C ((M i j).coeff d) * LaurentPolynomial.T d by nth_rw 1 [h]
  ext e'
  rw [coeff_finset_sum]
  by_cases he : e' ∈ (M i j).coeff.support
  · rw [Finset.sum_eq_single e']
    · rw [coeff_C_mul_T]; simp
    · intro d _ hde; rw [coeff_C_mul_T]; split_ifs with h; exact absurd h hde; rfl
    · intro habs; exact absurd he habs
  · have h0 : (M i j).coeff e' = 0 := Finsupp.notMem_support_iff.mp he
    rw [h0]
    symm
    apply Finset.sum_eq_zero
    intro d _
    rw [coeff_C_mul_T]
    split_ifs with hde
    · subst hde; exact h0
    · rfl

end PolynomialReduction

section Factorization

open Classical

/-- Splitting a Laurent polynomial `p` at exponent `b`: `p - toLaurent q * T b` has no
coefficients at degrees `≥ b`. -/
private lemma split_above {K : Type*} [Field K] (p : K[T;T⁻¹]) (b : ℤ) :
    ∃ q : K[X], ∀ d : ℤ, b ≤ d → (p - Polynomial.toLaurent q * LaurentPolynomial.T b).coeff d = 0 := by
  let S : Finset ℕ := (p.coeff.support.filter (fun d => b ≤ d)).image (fun d => (d - b).toNat)
  let q : K[X] := ∑ m ∈ S, Polynomial.C (p.coeff (b + m)) * Polynomial.X ^ m
  refine ⟨q, fun d hd => ?_⟩
  have hq : Polynomial.toLaurent q * LaurentPolynomial.T b =
      ∑ m ∈ S, LaurentPolynomial.C (p.coeff (b + m)) * LaurentPolynomial.T (b + m) := by
    simp only [q, map_sum, map_mul, Polynomial.toLaurent_C, toLaurent_X_pow, Finset.sum_mul,
      mul_assoc]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← LaurentPolynomial.T_add]
    congr 2; ring
  rw [coeff_sub_laurent, hq, coeff_finset_sum]
  by_cases hmem : d ∈ p.coeff.support
  · have hm_mem : (d - b).toNat ∈ S :=
      Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hmem, hd⟩, rfl⟩
    rw [Finset.sum_eq_single (d - b).toNat]
    · have hbm : b + ((d - b).toNat : ℤ) = d := by omega
      rw [hbm, coeff_C_mul_T]; simp
    · intro m _ hm_ne
      rw [coeff_C_mul_T]
      split_ifs with heq
      · exfalso; omega
      · rfl
    · intro habs; exact absurd hm_mem habs
  · have hp0 : p.coeff d = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hp0, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro m _
    rw [coeff_C_mul_T]
    split_ifs with heq
    · subst heq; exact Finsupp.notMem_support_iff.mp hmem
    · rfl

/-- Splitting a Laurent polynomial `p` at exponent `a`: `p - negRingHom s * T a` has no
coefficients at degrees `≤ a`. -/
private lemma split_below {K : Type*} [Field K] (p : K[T;T⁻¹]) (a : ℤ) :
    ∃ s : K[X], ∀ d : ℤ, d ≤ a → (p - negRingHom s * LaurentPolynomial.T a).coeff d = 0 := by
  let S : Finset ℕ := (p.coeff.support.filter (fun d => d ≤ a)).image (fun d => (a - d).toNat)
  let s : K[X] := ∑ m ∈ S, Polynomial.C (p.coeff (a - m)) * Polynomial.X ^ m
  refine ⟨s, fun d hd => ?_⟩
  have hs : negRingHom s * LaurentPolynomial.T a =
      ∑ m ∈ S, LaurentPolynomial.C (p.coeff (a - m)) * LaurentPolynomial.T (a - m) := by
    simp only [s, map_sum, map_mul, negRingHom_C, negRingHom_X_pow, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← LaurentPolynomial.T_add]
    congr 2; ring
  rw [coeff_sub_laurent, hs, coeff_finset_sum]
  by_cases hmem : d ∈ p.coeff.support
  · have hm_mem : (a - d).toNat ∈ S :=
      Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hmem, hd⟩, rfl⟩
    rw [Finset.sum_eq_single (a - d).toNat]
    · have ham : a - ((a - d).toNat : ℤ) = d := by omega
      rw [ham, coeff_C_mul_T]; simp
    · intro m _ hm_ne
      rw [coeff_C_mul_T]
      split_ifs with heq
      · exfalso; omega
      · rfl
    · intro habs; exact absurd hm_mem habs
  · have hp0 : p.coeff d = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hp0, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro m _
    rw [coeff_C_mul_T]
    split_ifs with heq
    · subst heq; exact Finsupp.notMem_support_iff.mp hmem
    · rfl

/-- If `r : K[T;T⁻¹]` is nonzero and supported strictly between `a` and `b` (`a < d < b`),
then `a < b`, and `r = T k * toLaurent u` with `a < k < b` and `u.coeff 0 ≠ 0`. -/
private lemma extract_pivot {K : Type*} [Field K] {r : K[T;T⁻¹]} (hr : r ≠ 0) {a b : ℤ}
    (hlo : ∀ d : ℤ, d ≤ a → r.coeff d = 0)
    (hhi : ∀ d : ℤ, b ≤ d → r.coeff d = 0) :
    a < b ∧ ∃ (k : ℤ) (u : K[X]), a < k ∧ k < b ∧ u.coeff 0 ≠ 0 ∧
      r = LaurentPolynomial.T k * Polynomial.toLaurent u := by
  have hne : r.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    apply hr
    ext d
    have : r.coeff d = 0 := by
      have : r.coeff = 0 := h0
      rw [this]; rfl
    exact this
  let k := r.coeff.support.min' hne
  have hk_mem : k ∈ r.coeff.support := Finset.min'_mem r.coeff.support hne
  have hk_ne : r.coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk_mem
  have hak : a < k := by
    by_contra hle
    exact hk_ne (hlo k (not_lt.mp hle))
  have hkb : k < b := by
    by_contra hle
    exact hk_ne (hhi k (not_lt.mp hle))
  have hab : a < b := hak.trans hkb
  let S : Finset ℕ := r.coeff.support.image (fun d => (d - k).toNat)
  let u : K[X] := ∑ m ∈ S, Polynomial.C (r.coeff (k + m)) * Polynomial.X ^ m
  have hu0 : u.coeff 0 ≠ 0 := by
    have hsum_coeff : ∀ (T : Finset ℕ) (g : ℕ → K[X]),
        (∑ m ∈ T, g m).coeff 0 = ∑ m ∈ T, (g m).coeff 0 := fun T g => by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    dsimp only [u]
    rw [hsum_coeff]
    have h0_mem : 0 ∈ S := Finset.mem_image.mpr ⟨k, hk_mem, by simp⟩
    rw [Finset.sum_eq_single 0]
    · simpa using hk_ne
    · intro m _ hm0
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with heq
      · exact absurd heq.symm hm0
      · rfl
    · intro habs; exact absurd h0_mem habs
  have hru : r = LaurentPolynomial.T k * Polynomial.toLaurent u := by
    ext d
    have hTu : LaurentPolynomial.T k * Polynomial.toLaurent u =
        ∑ m ∈ S, LaurentPolynomial.C (r.coeff (k + m)) * LaurentPolynomial.T (k + m) := by
      simp only [u, map_sum, map_mul, Polynomial.toLaurent_C, toLaurent_X_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, mul_comm (LaurentPolynomial.T k) (LaurentPolynomial.C _),
        mul_assoc, ← LaurentPolynomial.T_add]
    rw [hTu, coeff_finset_sum]
    by_cases hd : d ∈ r.coeff.support
    · have hkd : k ≤ d := Finset.min'_le r.coeff.support d hd
      have hm_mem : (d - k).toNat ∈ S := Finset.mem_image.mpr ⟨d, hd, rfl⟩
      rw [Finset.sum_eq_single (d - k).toNat]
      · have hkm : k + ((d - k).toNat : ℤ) = d := by omega
        rw [hkm, coeff_C_mul_T]; simp
      · intro m _ hm_ne
        rw [coeff_C_mul_T]
        split_ifs with heq
        · exfalso; omega
        · rfl
      · intro habs; exact absurd hm_mem habs
    · have hr0 : r.coeff d = 0 := Finsupp.notMem_support_iff.mp hd
      rw [hr0]
      symm
      apply Finset.sum_eq_zero
      intro m _
      rw [coeff_C_mul_T]
      split_ifs with heq
      · subst heq; exact Finsupp.notMem_support_iff.mp hd
      · rfl
  exact ⟨hab, k, u, hak, hkb, hu0, hru⟩

private lemma embed2_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {r : ℕ} (i j : Fin r) (hij : i ≠ j) (G : Matrix.GeneralLinearGroup (Fin 2) R) :
    (embed2 i j hij G).val.map f =
      (embed2 i j hij ⟨G.val.map f, G.inv.map f,
        by rw [← Matrix.map_mul, G.val_inv]; refine Matrix.ext fun a b => ?_; simp [Matrix.one_apply],
        by rw [← Matrix.map_mul, G.inv_val]; refine Matrix.ext fun a b => ?_; simp [Matrix.one_apply]⟩).val := by
  refine Matrix.ext fun p q => ?_
  dsimp only [embed2, Matrix.map]
  by_cases h1 : p = i <;> by_cases h2 : p = j <;> by_cases h3 : q = i <;>
    by_cases h4 : q = j <;> by_cases h5 : p = q <;>
    simp [h1, h2, h3, h4, h5, hij, hij.symm]

private lemma embed2_mul_apply_row {R : Type*} [CommRing R] {r : ℕ} (i j : Fin r) (hij : i ≠ j)
    (G : Matrix.GeneralLinearGroup (Fin 2) R) (Q : Matrix (Fin r) (Fin r) R) (a b : Fin r) :
    ((embed2 i j hij G).val * Q) a b =
      if a = i then G.val 0 0 * Q i b + G.val 0 1 * Q j b
      else if a = j then G.val 1 0 * Q i b + G.val 1 1 * Q j b
      else Q a b := by
  rw [Matrix.mul_apply]
  simp only [embed2]
  by_cases ha_i : a = i
  · rw [ha_i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
        (if i = i ∧ x = i then G.val 0 0 else if i = i ∧ x = j then G.val 0 1
          else if i = j ∧ x = i then G.val 1 0 else if i = j ∧ x = j then G.val 1 1
          else if i = x then 1 else 0) * Q x b = 0 := by
      apply Finset.sum_eq_zero; intro c hc
      have hci : c ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
      simp [hci, hcj, Ne.symm hci]
    rw [hrest]; simp [hij.symm]
  · by_cases ha_j : a = j
    · rw [ha_j, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
          (if j = i ∧ x = i then G.val 0 0 else if j = i ∧ x = j then G.val 0 1
            else if j = j ∧ x = i then G.val 1 0 else if j = j ∧ x = j then G.val 1 1
            else if j = x then 1 else 0) * Q x b = 0 := by
        apply Finset.sum_eq_zero; intro c hc
        have hci : c ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
        simp [hci, hcj, Ne.symm hcj]
      rw [hrest]; simp [hij, hij.symm]
    · rw [Finset.sum_eq_single a]
      · simp [ha_i, ha_j]
      · intro c _ hca; simp [ha_i, ha_j, hca.symm]
      · intro habs; exact absurd (Finset.mem_univ a) habs

private lemma mul_embed2_apply_col {R : Type*} [CommRing R] {r : ℕ} (i j : Fin r) (hij : i ≠ j)
    (G : Matrix.GeneralLinearGroup (Fin 2) R) (Q : Matrix (Fin r) (Fin r) R) (a b : Fin r) :
    (Q * (embed2 i j hij G).val) a b =
      if b = i then Q a i * G.val 0 0 + Q a j * G.val 1 0
      else if b = j then Q a i * G.val 0 1 + Q a j * G.val 1 1
      else Q a b := by
  rw [Matrix.mul_apply]
  simp only [embed2]
  by_cases hb_i : b = i
  · rw [hb_i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
        Q a x * (if x = i ∧ i = i then G.val 0 0 else if x = i ∧ i = j then G.val 0 1
          else if x = j ∧ i = i then G.val 1 0 else if x = j ∧ i = j then G.val 1 1
          else if x = i then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro c hc
      have hci : c ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
      simp [hci, hcj]
    rw [hrest]; simp [hij, hij.symm]
  · by_cases hb_j : b = j
    · rw [hb_j, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
          Q a x * (if x = i ∧ j = i then G.val 0 0 else if x = i ∧ j = j then G.val 0 1
            else if x = j ∧ j = i then G.val 1 0 else if x = j ∧ j = j then G.val 1 1
            else if x = j then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro c hc
        have hci : c ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
        simp [hci, hcj]
      rw [hrest]; simp [hij.symm]
    · rw [Finset.sum_eq_single b]
      · simp [hb_i, hb_j]
      · intro c _ hcb; simp [hb_i, hb_j, hcb]
      · intro habs; exact absurd (Finset.mem_univ b) habs

set_option maxHeartbeats 400000 in
/-- Core upper-triangular Laurent reduction: any upper-triangular matrix over `K[T;T⁻¹]` with
diagonal `T^{a_i}` factors as `A(T) * diag(T^{b_i}) * B(T⁻¹)`. -/
private lemma factor_upperTriangular_T_pow {K : Type*} [Field K] {r : ℕ} :
    ∀ (M : Matrix (Fin r) (Fin r) K[T;T⁻¹]) (a : Fin r → ℤ),
      (∀ i j : Fin r, j < i → M i j = 0) →
      (∀ i : Fin r, M i i = LaurentPolynomial.T (a i)) →
      ∃ (A B : Matrix.GeneralLinearGroup (Fin r) K[X]) (b : Fin r → ℤ),
        M = (A.val.map Polynomial.toLaurent) * Matrix.diagonal (fun i => LaurentPolynomial.T (b i)) *
          (B.val.map negRingHom) := by
  let measure (M : Matrix (Fin r) (Fin r) K[T;T⁻¹]) (a : Fin r → ℤ) : ℕ × ℕ × ℕ :=
    let phi := ∑ i : Fin r, (a i).natAbs ^ 2
    let badRows := Finset.univ.filter (fun i : Fin r => ∃ j : Fin r, i < j ∧ M i j ≠ 0)
    if hne : badRows.Nonempty then
      let imax := badRows.max' hne
      let badCols := Finset.univ.filter (fun j : Fin r => imax < j ∧ M imax j ≠ 0)
      let jmin := badCols.min' (by
        obtain ⟨j, hj1, hj2⟩ := (Finset.mem_filter.mp (Finset.max'_mem badRows hne)).2
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, hj2⟩⟩)
      (phi, (imax : ℕ) + 1, r - (jmin : ℕ))
    else
      (phi, 0, 0)
  have hwf : WellFounded (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  suffices h : ∀ (w : ℕ × ℕ × ℕ) (M : Matrix (Fin r) (Fin r) K[T;T⁻¹]) (a : Fin r → ℤ),
      measure M a = w →
      (∀ i j : Fin r, j < i → M i j = 0) →
      (∀ i : Fin r, M i i = LaurentPolynomial.T (a i)) →
      ∃ (A B : Matrix.GeneralLinearGroup (Fin r) K[X]) (b : Fin r → ℤ),
        M = (A.val.map Polynomial.toLaurent) * Matrix.diagonal (fun i => LaurentPolynomial.T (b i)) *
          (B.val.map negRingHom) by
    intro M a htri hdiag
    exact h (measure M a) M a rfl htri hdiag
  intro w
  induction w using hwf.induction with
  | h w ih =>
    intro M a hw htri hdiag
    let badRows := Finset.univ.filter (fun i : Fin r => ∃ j : Fin r, i < j ∧ M i j ≠ 0)
    by_cases hne : badRows.Nonempty
    · let i₀ := badRows.max' hne
      have hi₀_mem : i₀ ∈ badRows := Finset.max'_mem badRows hne
      let badCols := Finset.univ.filter (fun j : Fin r => i₀ < j ∧ M i₀ j ≠ 0)
      have hbadCols_ne : badCols.Nonempty := by
        obtain ⟨j, hj1, hj2⟩ := (Finset.mem_filter.mp hi₀_mem).2
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, hj2⟩⟩
      let j₀ := badCols.min' hbadCols_ne
      have hj₀_mem : j₀ ∈ badCols := Finset.min'_mem badCols hbadCols_ne
      have hij : i₀ < j₀ := (Finset.mem_filter.mp hj₀_mem).2.1
      have hij_ne : i₀ ≠ j₀ := hij.ne
      have hrow_zero : ∀ c : Fin r, i₀ < c → c < j₀ → M i₀ c = 0 := by
        intro c h1 h2
        by_contra hc
        have hc_mem : c ∈ badCols := Finset.mem_filter.mpr ⟨Finset.mem_univ c, h1, hc⟩
        exact absurd (Finset.min'_le badCols c hc_mem) (not_le_of_gt h2)
      have hcol_zero : ∀ r' : Fin r, i₀ < r' → r' < j₀ → M r' j₀ = 0 := by
        intro r' h1 h2
        by_contra hr'
        have hr'_mem : r' ∈ badRows := Finset.mem_filter.mpr ⟨Finset.mem_univ r', ⟨j₀, h2, hr'⟩⟩
        exact absurd (Finset.le_max' badRows r' hr'_mem) (not_le_of_gt h1)
      have hrows_after : ∀ r' c : Fin r, i₀ < r' → r' < c → M r' c = 0 := by
        intro r' c h1 h2
        by_contra hrc
        have hr'_mem : r' ∈ badRows := Finset.mem_filter.mpr ⟨Finset.mem_univ r', ⟨c, h2, hrc⟩⟩
        exact absurd (Finset.le_max' badRows r' hr'_mem) (not_le_of_gt h1)
      -- Step 1: reduce M i₀ j₀ modulo T^(a j₀) using transvection on left
      obtain ⟨q, hq⟩ := split_above (M i₀ j₀) (a j₀)
      let E_L := transvection i₀ j₀ hij_ne (-q)
      have hE_L : E_L.val.map Polynomial.toLaurent =
          (transvection i₀ j₀ hij_ne (Polynomial.toLaurent (-q))).val := by
        refine Matrix.ext fun p q' => ?_
        simp only [E_L, transvection, elemMat, Matrix.add_apply, Matrix.one_apply,
          Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp_all
      let M₁ := (E_L.val.map Polynomial.toLaurent) * M
      have hM₁_tri : ∀ x y : Fin r, y < x → M₁ x y = 0 := by
        intro x y hyx
        dsimp only [M₁]; rw [hE_L, transvection_mul_apply]
        split_ifs with hx
        · subst hx
          rw [htri i₀ y hyx, htri j₀ y (hyx.trans hij), mul_zero, add_zero]
        · exact htri x y hyx
      have hM₁_diag : ∀ x : Fin r, M₁ x x = LaurentPolynomial.T (a x) := by
        intro x
        dsimp only [M₁]; rw [hE_L, transvection_mul_apply]
        by_cases hx : x = i₀
        · subst hx; simp only [↓reduceIte, htri j₀ i₀ hij, mul_zero, add_zero, hdiag i₀]
        · simp only [hx, ↓reduceIte]; exact hdiag x
      -- Step 2: reduce M₁ i₀ j₀ below T^(a i₀) using transvection on right
      obtain ⟨s, hs⟩ := split_below (M₁ i₀ j₀) (a i₀)
      let E_R := transvection i₀ j₀ hij_ne (-s)
      have hE_R : E_R.val.map negRingHom =
          (transvection i₀ j₀ hij_ne (negRingHom (-s))).val := by
        refine Matrix.ext fun p q' => ?_
        simp only [E_R, transvection, elemMat, Matrix.add_apply, Matrix.one_apply,
          Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp_all
      let M₂ := M₁ * (E_R.val.map negRingHom)
      have hM₂_tri : ∀ x y : Fin r, y < x → M₂ x y = 0 := by
        intro x y hyx
        dsimp only [M₂]; rw [hE_R, mul_transvection_apply]
        split_ifs with hy
        · subst hy
          rw [hM₁_tri x j₀ hyx, hM₁_tri x i₀ (hij.trans hyx), zero_mul, add_zero]
        · exact hM₁_tri x y hyx
      have hM₂_diag : ∀ x : Fin r, M₂ x x = LaurentPolynomial.T (a x) := by
        intro x
        dsimp only [M₂]; rw [hE_R, mul_transvection_apply]
        by_cases hy : x = j₀
        · subst hy; simp only [↓reduceIte, hM₁_tri j₀ i₀ hij, zero_mul, add_zero, hM₁_diag j₀]
        · simp only [hy, ↓reduceIte]; exact hM₁_diag x
      have hM₂_ij : M₂ i₀ j₀ = M₁ i₀ j₀ - negRingHom s * LaurentPolynomial.T (a i₀) := by
        dsimp only [M₂]; rw [hE_R, mul_transvection_apply]; simp only [↓reduceIte, hM₁_diag i₀, map_neg]
        ring
      have hM₂_hi : ∀ d : ℤ, a j₀ ≤ d → (M₂ i₀ j₀).coeff d = 0 := by
        intro d hd
        have hM₁_ij : M₁ i₀ j₀ = M i₀ j₀ - Polynomial.toLaurent q * LaurentPolynomial.T (a j₀) := by
          dsimp only [M₁]; rw [hE_L, transvection_mul_apply]; simp only [↓reduceIte, hdiag j₀, map_neg]
          ring
        by_cases ha_le : a i₀ < d
        · rw [hM₂_ij, coeff_sub_laurent, hM₁_ij, hq d hd, zero_sub, neg_eq_zero]
          rw [coeff_mul_T, negRingHom_coeff_pos s (by omega)]
        · rw [hM₂_ij]
          exact hs d (not_lt.mp ha_le)
      have hM₂_lo : ∀ d : ℤ, d ≤ a i₀ → (M₂ i₀ j₀).coeff d = 0 := by
        intro d hd; rw [hM₂_ij]; exact hs d hd
      have hM₂_rows_after : ∀ r' c : Fin r, i₀ < r' → r' < c → M₂ r' c = 0 := by
        intro r' c h1 h2
        dsimp only [M₂]; rw [hE_R, mul_transvection_apply]
        have hM₁_rc : M₁ r' c = M r' c := by
          dsimp only [M₁]; rw [hE_L, transvection_mul_apply]; simp only [h1.ne', ↓reduceIte]
        split_ifs with hc
        · subst hc
          rw [hM₁_rc, hrows_after r' j₀ h1 h2, hM₁_tri r' i₀ h1, zero_mul, add_zero]
        · rw [hM₁_rc, hrows_after r' c h1 h2]
      have hM₂_row_i₀ : ∀ c : Fin r, i₀ < c → c < j₀ → M₂ i₀ c = 0 := by
        intro c h1 h2
        dsimp only [M₂]; rw [hE_R, mul_transvection_apply]; simp only [h2.ne, ↓reduceIte]
        dsimp only [M₁]; rw [hE_L, transvection_mul_apply]; simp only [↓reduceIte, hrow_zero c h1 h2,
          htri j₀ c h2, mul_zero, add_zero]
      have hM₂_col_j₀ : ∀ r' : Fin r, i₀ < r' → r' < j₀ → M₂ r' j₀ = 0 := by
        intro r' h1 h2
        dsimp only [M₂]; rw [hE_R, mul_transvection_apply]; simp only [↓reduceIte, hM₁_tri r' i₀ h1,
          zero_mul, add_zero]
        dsimp only [M₁]; rw [hE_L, transvection_mul_apply]; simp only [h1.ne', ↓reduceIte, hcol_zero r' h1 h2]
      by_cases hzero : M₂ i₀ j₀ = 0
      · have hlt_meas : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (measure M₂ a) w := by
          have hmeas1 : measure M a =
              (∑ i : Fin r, (a i).natAbs ^ 2,
                ((Finset.univ.filter (fun i : Fin r => ∃ j : Fin r, i < j ∧ M i j ≠ 0)).max' hne : ℕ) + 1,
                r - ((Finset.univ.filter (fun j : Fin r =>
                  (Finset.univ.filter (fun i : Fin r => ∃ j : Fin r, i < j ∧ M i j ≠ 0)).max' hne < j ∧
                    M ((Finset.univ.filter (fun i : Fin r => ∃ j : Fin r, i < j ∧ M i j ≠ 0)).max' hne) j ≠ 0)).min'
                  (by obtain ⟨j, hj1, hj2⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
                      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, hj2⟩⟩) : ℕ)) := by
            dsimp only [measure]; split_ifs with h; rfl; exact absurd hne h
          rw [← hw, hmeas1]
          by_cases hne2 : (Finset.univ.filter (fun i : Fin r => ∃ j : Fin r, i < j ∧ M₂ i j ≠ 0)).Nonempty
          · have hmeas2 : measure M₂ a =
                (∑ i : Fin r, (a i).natAbs ^ 2,
                  ((Finset.univ.filter (fun i : Fin r => ∃ j : Fin r, i < j ∧ M₂ i j ≠ 0)).max' hne2 : ℕ) + 1,
                  r - ((Finset.univ.filter (fun j : Fin r =>
                    (Finset.univ.filter (fun i : Fin r => ∃ j : Fin r, i < j ∧ M₂ i j ≠ 0)).max' hne2 < j ∧
                      M₂ ((Finset.univ.filter (fun i : Fin r => ∃ j : Fin r, i < j ∧ M₂ i j ≠ 0)).max' hne2) j ≠ 0)).min'
                    (by obtain ⟨j, hj1, hj2⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ hne2)).2
                        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, hj2⟩⟩) : ℕ)) := by
              dsimp only [measure]; split_ifs with h; convert rfl; exact absurd hne2 (by convert h)
            rw [hmeas2]
            refine Prod.Lex.right _ ?_
            let badRows2 := Finset.univ.filter (fun i : Fin r => ∃ j : Fin r, i < j ∧ M₂ i j ≠ 0)
            let i₂ := badRows2.max' hne2
            have hi₂_le : i₂ ≤ i₀ := by
              by_contra hgt
              have hgt' : i₀ < i₂ := not_le.mp hgt
              obtain ⟨c, hc1, hc2⟩ := (Finset.mem_filter.mp (Finset.max'_mem badRows2 hne2)).2
              exact hc2 (hM₂_rows_after i₂ c hgt' hc1)
            rcases eq_or_lt_of_le hi₂_le with hi₂_eq | hi₂_lt
            · have hi₂_eq' : (i₂ : ℕ) + 1 = (i₀ : ℕ) + 1 := by rw [hi₂_eq]
              let badCols2 := Finset.univ.filter (fun j : Fin r => i₂ < j ∧ M₂ i₂ j ≠ 0)
              let j₂ := badCols2.min' (by
                obtain ⟨j, hj1, hj2⟩ := (Finset.mem_filter.mp (Finset.max'_mem badRows2 hne2)).2
                exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, hj2⟩⟩)
              have hj₂_gt : j₀ < j₂ := by
                have hj₂_mem := Finset.min'_mem badCols2 (by
                  obtain ⟨j, hj1, hj2⟩ := (Finset.mem_filter.mp (Finset.max'_mem badRows2 hne2)).2
                  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, hj2⟩⟩)
                obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj₂_mem).2
                have h1' : i₀ < j₂ := hi₂_eq ▸ h1
                have h2' : M₂ i₀ j₂ ≠ 0 := hi₂_eq ▸ h2
                by_contra hle
                rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
                · rw [heq] at h2'; exact h2' hzero
                · exact h2' (hM₂_row_i₀ _ h1' hlt)
              have hj₂_lt_r : (j₂ : ℕ) < r := j₂.isLt
              have hcol_lt : r - (j₂ : ℕ) < r - (j₀ : ℕ) := by
                have : (j₀ : ℕ) < (j₂ : ℕ) := hj₂_gt
                omega
              change Prod.Lex (· < ·) (· < ·) ((i₂ : ℕ) + 1, r - (j₂ : ℕ)) ((i₀ : ℕ) + 1, r - (j₀ : ℕ))
              rw [hi₂_eq']
              exact Prod.Lex.right _ hcol_lt
            · exact Prod.Lex.left _ _ (Nat.add_lt_add_right hi₂_lt 1)
          · have hmeas2 : measure M₂ a = (∑ i : Fin r, (a i).natAbs ^ 2, 0, 0) := by
              dsimp only [measure]; split_ifs with h; exact (hne2 (by convert h)).elim; rfl
            rw [hmeas2]
            exact Prod.Lex.right _ (Prod.Lex.left _ _ (Nat.zero_lt_succ _))
        obtain ⟨A, B, b, hM₂_fac⟩ := ih (measure M₂ a) hlt_meas M₂ a rfl hM₂_tri hM₂_diag
        refine ⟨E_L⁻¹ * A, B * E_R⁻¹, b, ?_⟩
        rw [map_GL_mul, map_GL_mul]
        have hM_eq : M = (E_L⁻¹.val.map Polynomial.toLaurent) * M₂ * (E_R⁻¹.val.map negRingHom) := by
          have hL : E_L⁻¹.val.map Polynomial.toLaurent * E_L.val.map Polynomial.toLaurent = 1 := by
            rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp
          have hR : E_R.val.map negRingHom * E_R⁻¹.val.map negRingHom = 1 := by
            rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; simp
          calc M = 1 * M * 1 := by simp
            _ = (E_L⁻¹.val.map Polynomial.toLaurent * E_L.val.map Polynomial.toLaurent) * M *
                (E_R.val.map negRingHom * E_R⁻¹.val.map negRingHom) := by rw [hL, hR]
            _ = E_L⁻¹.val.map Polynomial.toLaurent * M₂ * E_R⁻¹.val.map negRingHom := by
                simp only [M₂, M₁, mul_assoc]
        rw [hM_eq, hM₂_fac]
        simp only [mul_assoc]
      · -- Case 2: M₂ i₀ j₀ ≠ 0, so a i₀ < a j₀ and M₂ i₀ j₀ = T k * toLaurent u
        obtain ⟨hab, k, u, hak, hkb, hu0, hru⟩ := extract_pivot hzero hM₂_lo hM₂_hi
        let d_exp : ℕ := (a j₀ - k).toNat
        have hd_exp : (d_exp : ℤ) = a j₀ - k := by omega
        have hcop : IsCoprime u (Polynomial.X ^ d_exp) := by
          have hX : ¬ Polynomial.X ∣ u := by
            intro ⟨v, hv⟩
            apply hu0
            rw [hv, Polynomial.coeff_X_mul_zero]
          exact ((Polynomial.irreducible_X.coprime_iff_not_dvd).mpr hX).symm.pow_right
        obtain ⟨α, β, hbez⟩ := hcop
        let G_L : Matrix.GeneralLinearGroup (Fin 2) K[X] :=
          { val := !![α, β; -Polynomial.X ^ d_exp, u]
            inv := !![u, -β; Polynomial.X ^ d_exp, α]
            val_inv := by
              refine Matrix.ext fun x y => ?_
              fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
              · linear_combination hbez
              · ring
              · ring
              · linear_combination hbez
            inv_val := by
              refine Matrix.ext fun x y => ?_
              fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
              · linear_combination hbez
              · ring
              · ring
              · linear_combination hbez }
        let S_R : Matrix.GeneralLinearGroup (Fin 2) K[X] := swapGL 0 1
        have hS00 : (S_R.val.map negRingHom) 0 0 = 0 := by simp [S_R, swapGL, permGL]
        have hS01 : (S_R.val.map negRingHom) 0 1 = 1 := by simp [S_R, swapGL, permGL]
        have hS10 : (S_R.val.map negRingHom) 1 0 = 1 := by simp [S_R, swapGL, permGL]
        have hS11 : (S_R.val.map negRingHom) 1 1 = 0 := by simp [S_R, swapGL, permGL]
        let Neg_2 : Matrix.GeneralLinearGroup (Fin 2) K[X] :=
          diagGL (fun t : Fin 2 => if t = 0 then (1 : (K[X])ˣ) else (-1 : (K[X])ˣ))
        let L_total : Matrix.GeneralLinearGroup (Fin r) K[X] :=
          embed2 i₀ j₀ hij_ne (Neg_2 * G_L)
        let R_total : Matrix.GeneralLinearGroup (Fin r) K[X] :=
          embed2 i₀ j₀ hij_ne S_R
        let M₃ := (L_total.val.map Polynomial.toLaurent) * M₂ * (R_total.val.map negRingHom)
        let a' : Fin r → ℤ := fun t =>
          if t = i₀ then k else if t = j₀ then a i₀ + a j₀ - k else a t
        -- Verify M₃ is upper triangular with diagonal T (a' x)
        have hM₃_tri : ∀ x y : Fin r, y < x → M₃ x y = 0 := by
          intro x y hyx
          have hL_eq : L_total.val.map Polynomial.toLaurent =
              (embed2 i₀ j₀ hij_ne
                ⟨(Neg_2 * G_L).val.map Polynomial.toLaurent,
                 (Neg_2 * G_L).inv.map Polynomial.toLaurent,
                 by rw [← Matrix.map_mul, (Neg_2 * G_L).val_inv]; simp,
                 by rw [← Matrix.map_mul, (Neg_2 * G_L).inv_val]; simp⟩).val :=
            embed2_map Polynomial.toLaurent i₀ j₀ hij_ne (Neg_2 * G_L)
          have hR_eq : R_total.val.map negRingHom =
              (embed2 i₀ j₀ hij_ne
                ⟨S_R.val.map negRingHom, S_R.inv.map negRingHom,
                 by rw [← Matrix.map_mul, S_R.val_inv]; simp,
                 by rw [← Matrix.map_mul, S_R.inv_val]; simp⟩).val :=
            embed2_map negRingHom i₀ j₀ hij_ne S_R
          dsimp only [M₃]
          rw [hL_eq, hR_eq, mul_embed2_apply_col]
          -- Helper for left-multiplication on column z
          have hleft : ∀ z : Fin r,
              ((embed2 i₀ j₀ hij_ne ⟨(Neg_2 * G_L).val.map Polynomial.toLaurent,
                 (Neg_2 * G_L).inv.map Polynomial.toLaurent,
                 by rw [← Matrix.map_mul, (Neg_2 * G_L).val_inv]; simp,
                 by rw [← Matrix.map_mul, (Neg_2 * G_L).inv_val]; simp⟩).val * M₂) x z =
              if x = i₀ then Polynomial.toLaurent α * M₂ i₀ z + Polynomial.toLaurent β * M₂ j₀ z
              else if x = j₀ then Polynomial.toLaurent (Polynomial.X ^ d_exp) * M₂ i₀ z - Polynomial.toLaurent u * M₂ j₀ z
              else M₂ x z := by
            intro z
            rw [embed2_mul_apply_row]
            simp only [Units.val_mul, diagGL, G_L, Neg_2]
            split_ifs with hx1 hx2
            · simp [Fin.isValue]
            · simp [Fin.isValue]; ring
            · rfl
          split_ifs with hy1 hy2
          · subst hy1
            rw [hleft i₀, hleft j₀]
            dsimp only
            simp only [hS00, hS10, mul_zero, mul_one, zero_add]
            split_ifs with hx1 hx2
            · exact absurd (hx1 ▸ hyx) (lt_irrefl i₀)
            · subst hx2
              rw [hM₂_diag j₀, hru]
              simp only [toLaurent_X_pow, hd_exp]
              calc LaurentPolynomial.T (a j₀ - k) * (LaurentPolynomial.T k * Polynomial.toLaurent u) -
                    Polynomial.toLaurent u * LaurentPolynomial.T (a j₀)
                  = (LaurentPolynomial.T (a j₀ - k) * LaurentPolynomial.T k) * Polynomial.toLaurent u -
                    Polynomial.toLaurent u * LaurentPolynomial.T (a j₀) := by ring
                _ = LaurentPolynomial.T (a j₀) * Polynomial.toLaurent u -
                    Polynomial.toLaurent u * LaurentPolynomial.T (a j₀) := by
                    rw [← LaurentPolynomial.T_add, sub_add_cancel]
                _ = 0 := by ring
            · have hxj : M₂ x j₀ = 0 := by
                rcases lt_trichotomy x j₀ with hlt | rfl | hgt
                · exact hM₂_col_j₀ x hyx hlt
                · exact absurd rfl hx2
                · exact hM₂_tri x j₀ hgt
              rw [hxj]
          · subst hy2
            rw [hleft i₀, hleft j₀]
            dsimp only
            simp only [hS01, hS11, mul_one, mul_zero, add_zero]
            split_ifs with hx1 hx2
            · subst hx1; exact absurd hyx (not_lt_of_gt hij)
            · subst hx2; exact absurd hyx (lt_irrefl j₀)
            · exact hM₂_tri x i₀ (hij.trans hyx)
          · rw [hleft y]
            split_ifs with hx1 hx2
            · subst hx1; rw [hM₂_tri i₀ y hyx, hM₂_tri j₀ y (hyx.trans hij), mul_zero, mul_zero, add_zero]
            · subst hx2
              by_cases hyi : y < i₀
              · rw [hM₂_tri i₀ y hyi, hM₂_tri j₀ y hyx, mul_zero, mul_zero, sub_zero]
              · have hiy : i₀ ≤ y := not_lt.mp hyi
                rcases eq_or_lt_of_le hiy with rfl | hiy_lt
                · exact absurd rfl hy1
                · rw [hM₂_row_i₀ y hiy_lt hyx, hM₂_tri j₀ y hyx, mul_zero, mul_zero, sub_zero]
            · exact hM₂_tri x y hyx
        have hM₃_diag : ∀ x : Fin r, M₃ x x = LaurentPolynomial.T (a' x) := by
          intro x
          have hL_eq : L_total.val.map Polynomial.toLaurent =
              (embed2 i₀ j₀ hij_ne
                ⟨(Neg_2 * G_L).val.map Polynomial.toLaurent,
                 (Neg_2 * G_L).inv.map Polynomial.toLaurent,
                 by rw [← Matrix.map_mul, (Neg_2 * G_L).val_inv]; simp,
                 by rw [← Matrix.map_mul, (Neg_2 * G_L).inv_val]; simp⟩).val :=
            embed2_map Polynomial.toLaurent i₀ j₀ hij_ne (Neg_2 * G_L)
          have hR_eq : R_total.val.map negRingHom =
              (embed2 i₀ j₀ hij_ne
                ⟨S_R.val.map negRingHom, S_R.inv.map negRingHom,
                 by rw [← Matrix.map_mul, S_R.val_inv]; simp,
                 by rw [← Matrix.map_mul, S_R.inv_val]; simp⟩).val :=
            embed2_map negRingHom i₀ j₀ hij_ne S_R
          dsimp only [M₃]
          rw [hL_eq, hR_eq, mul_embed2_apply_col]
          have hleft : ∀ z : Fin r,
              ((embed2 i₀ j₀ hij_ne ⟨(Neg_2 * G_L).val.map Polynomial.toLaurent,
                 (Neg_2 * G_L).inv.map Polynomial.toLaurent,
                 by rw [← Matrix.map_mul, (Neg_2 * G_L).val_inv]; simp,
                 by rw [← Matrix.map_mul, (Neg_2 * G_L).inv_val]; simp⟩).val * M₂) x z =
              if x = i₀ then Polynomial.toLaurent α * M₂ i₀ z + Polynomial.toLaurent β * M₂ j₀ z
              else if x = j₀ then Polynomial.toLaurent (Polynomial.X ^ d_exp) * M₂ i₀ z - Polynomial.toLaurent u * M₂ j₀ z
              else M₂ x z := by
            intro z
            rw [embed2_mul_apply_row]
            simp only [Units.val_mul, diagGL, G_L, Neg_2]
            split_ifs with hx1 hx2
            · simp [Fin.isValue]
            · simp [Fin.isValue]; ring
            · rfl
          split_ifs with hx1 hx2
          · subst hx1
            rw [hleft j₀]
            dsimp only
            simp only [hS00, hS10, mul_zero, mul_one, zero_add]
            rw [hru, hM₂_diag j₀]
            have hbez' : Polynomial.toLaurent α * Polynomial.toLaurent u +
                Polynomial.toLaurent β * LaurentPolynomial.T (a j₀ - k) = 1 := by
              have := congr_arg Polynomial.toLaurent hbez
              simpa [map_add, map_mul, map_one, toLaurent_X_pow, hd_exp] using this
            calc Polynomial.toLaurent α * (LaurentPolynomial.T k * Polynomial.toLaurent u) +
                  Polynomial.toLaurent β * LaurentPolynomial.T (a j₀)
                = LaurentPolynomial.T k * (Polynomial.toLaurent α * Polynomial.toLaurent u +
                    Polynomial.toLaurent β * LaurentPolynomial.T (a j₀ - k)) := by
                  rw [mul_add]
                  congr 1
                  · ring
                  · rw [← mul_assoc, mul_comm (LaurentPolynomial.T k) (Polynomial.toLaurent β),
                      mul_assoc, ← LaurentPolynomial.T_add]
                    congr 2; omega
              _ = LaurentPolynomial.T k := by rw [hbez', mul_one]
              _ = LaurentPolynomial.T (a' i₀) := by simp [a']
          · subst hx2
            rw [hleft i₀]
            dsimp only
            simp only [hij_ne.symm, ↓reduceIte, hS01, hS11, mul_one, mul_zero, add_zero]
            rw [hM₂_diag i₀, hM₂_tri j₀ i₀ hij, mul_zero, sub_zero, toLaurent_X_pow, hd_exp,
              ← LaurentPolynomial.T_add]
            simp only [a', hij_ne.symm, ↓reduceIte]
            congr 1; omega
          · simp only [hleft x, hx1, hx2, ↓reduceIte, hM₂_diag x, a']
        have hphi_lt : (∑ t : Fin r, (a' t).natAbs ^ 2) < ∑ t : Fin r, (a t).natAbs ^ 2 := by
          have hpair : k.natAbs ^ 2 + (a i₀ + a j₀ - k).natAbs ^ 2 <
              (a i₀).natAbs ^ 2 + (a j₀).natAbs ^ 2 := by
            zify
            have h1 : (k : ℤ) ^ 2 + (a i₀ + a j₀ - k) ^ 2 < (a i₀) ^ 2 + (a j₀) ^ 2 := by
              nlinarith
            simpa [Int.natAbs_sq] using h1
          have hsum_split : ∀ f : Fin r → ℕ,
              ∑ t : Fin r, f t = f i₀ + f j₀ + ∑ t ∈ (Finset.univ.erase i₀).erase j₀, f t := by
            intro f
            rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
            rw [← Finset.add_sum_erase (Finset.univ.erase i₀) f
              (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j₀⟩)]
            ring
          rw [hsum_split (fun t => (a' t).natAbs ^ 2), hsum_split (fun t => (a t).natAbs ^ 2)]
          have hrest : ∑ t ∈ (Finset.univ.erase i₀).erase j₀, (a' t).natAbs ^ 2 =
              ∑ t ∈ (Finset.univ.erase i₀).erase j₀, (a t).natAbs ^ 2 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht1 : t ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            have ht2 : t ≠ j₀ := (Finset.mem_erase.mp ht).1
            simp [a', ht1, ht2]
          have ha'i : (a' i₀).natAbs ^ 2 = k.natAbs ^ 2 := by simp [a']
          have ha'j : (a' j₀).natAbs ^ 2 = (a i₀ + a j₀ - k).natAbs ^ 2 := by
            simp [a', hij_ne.symm]
          rw [hrest, ha'i, ha'j]
          omega
        have hlt_meas : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (measure M₃ a') w := by
          rw [← hw]
          have h_lex_fst : ∀ {x y : ℕ × ℕ × ℕ}, x.1 < y.1 →
              Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) x y :=
            fun h => Prod.Lex.left _ _ h
          refine h_lex_fst ?_
          dsimp only [measure]
          split_ifs <;> exact hphi_lt
        obtain ⟨A, B, b, hM₃_fac⟩ := ih (measure M₃ a') hlt_meas M₃ a' rfl hM₃_tri hM₃_diag
        refine ⟨E_L⁻¹ * L_total⁻¹ * A, B * R_total⁻¹ * E_R⁻¹, b, ?_⟩
        rw [map_GL_mul, map_GL_mul, map_GL_mul, map_GL_mul]
        have hM_eq : M = (E_L⁻¹.val.map Polynomial.toLaurent) * (L_total⁻¹.val.map Polynomial.toLaurent) *
            M₃ * (R_total⁻¹.val.map negRingHom) * (E_R⁻¹.val.map negRingHom) := by
          have hL1 : E_L⁻¹.val.map Polynomial.toLaurent * E_L.val.map Polynomial.toLaurent = 1 := by
            rw [← map_GL_mul, inv_mul_cancel, Units.val_one]; ext i j; simp [Matrix.one_apply]
          have hL2 : L_total⁻¹.val.map Polynomial.toLaurent * L_total.val.map Polynomial.toLaurent = 1 := by
            rw [← map_GL_mul, inv_mul_cancel, Units.val_one]; ext i j; simp [Matrix.one_apply]
          have hR1 : R_total.val.map negRingHom * R_total⁻¹.val.map negRingHom = 1 := by
            rw [← map_GL_mul, mul_inv_cancel, Units.val_one]; ext i j; simp [Matrix.one_apply]
          have hR2 : E_R.val.map negRingHom * E_R⁻¹.val.map negRingHom = 1 := by
            rw [← map_GL_mul, mul_inv_cancel, Units.val_one]; ext i j; simp [Matrix.one_apply]
          calc M = 1 * M * 1 := by simp
            _ = (E_L⁻¹.val.map Polynomial.toLaurent * E_L.val.map Polynomial.toLaurent) * M *
                (E_R.val.map negRingHom * E_R⁻¹.val.map negRingHom) := by rw [hL1, hR2]
            _ = (E_L⁻¹.val.map Polynomial.toLaurent) * (1 * M₂ * 1) * (E_R⁻¹.val.map negRingHom) := by
                simp only [M₂, M₁, mul_assoc, one_mul, mul_one]
            _ = (E_L⁻¹.val.map Polynomial.toLaurent) *
                ((L_total⁻¹.val.map Polynomial.toLaurent * L_total.val.map Polynomial.toLaurent) * M₂ *
                (R_total.val.map negRingHom * R_total⁻¹.val.map negRingHom)) *
                (E_R⁻¹.val.map negRingHom) := by rw [hL2, hR1]
            _ = _ := by simp only [M₃, mul_assoc]
        rw [hM_eq, hM₃_fac]
        simp only [mul_assoc]
    · have hdiag_only : M = Matrix.diagonal (fun i => LaurentPolynomial.T (a i)) := by
        refine Matrix.ext fun i j => ?_
        rcases lt_trichotomy i j with hij | rfl | hij
        · simp only [Matrix.diagonal_apply_ne _ hij.ne]
          by_contra hne_ij
          exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hij, hne_ij⟩⟩
        · simp [hdiag i]
        · simp only [Matrix.diagonal_apply_ne _ hij.ne']
          exact htri i j hij
      exact ⟨1, 1, a, by simp [hdiag_only]⟩

/-- **Birkhoff-Grothendieck theorem (existence)**:
Every invertible `r × r` matrix `M ∈ GL_r(K[T;T⁻¹])` over a field `K` factors as
`M = A(T) * diag(T^{a_0}, ..., T^{a_{r-1}}) * B(T⁻¹)`
where `A, B ∈ GL_r(K[X])` and `a : Fin r → ℤ` is monotone (`a 0 ≤ ... ≤ a (r - 1)`). -/
theorem birkhoff_grothendieck_factorization {K : Type*} [Field K] {r : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin r) K[T;T⁻¹]) :
    ∃ (A B : Matrix.GeneralLinearGroup (Fin r) K[X]) (a : Fin r → ℤ),
      Monotone a ∧
      M.val = (A.val.map Polynomial.toLaurent) *
        Matrix.diagonal (fun i => LaurentPolynomial.T (a i)) *
        (B.val.map negRingHom) := by
  obtain ⟨k, P, hP⟩ := exists_nat_shift_toLaurent M.val
  obtain ⟨m, Q, hQ⟩ := exists_nat_shift_toLaurent M.inv
  -- Show P.det ∣ X ^ (r * k + r * m)
  have hPQ : (P.det * Q.det : K[X]) = Polynomial.X ^ (r * k + r * m) := by
    apply Polynomial.toLaurent_injective
    have hdet_map : ∀ X : Matrix (Fin r) (Fin r) K[X],
        (X.map Polynomial.toLaurent).det = Polynomial.toLaurent X.det :=
      fun X => by simpa using (RingHom.map_det Polynomial.toLaurent X).symm
    rw [map_mul, ← hdet_map P, ← hdet_map Q, ← hP, ← hQ, Matrix.det_smul, Matrix.det_smul,
      Fintype.card_fin]
    have hdetM : M.val.det * M.inv.det = 1 := by
      rw [← Matrix.det_mul, M.val_inv, Matrix.det_one]
    calc (LaurentPolynomial.T (k : ℤ) ^ r * M.val.det) *
          (LaurentPolynomial.T (m : ℤ) ^ r * M.inv.det)
        = (LaurentPolynomial.T (k : ℤ) ^ r * LaurentPolynomial.T (m : ℤ) ^ r) *
          (M.val.det * M.inv.det) := by ring
      _ = LaurentPolynomial.T ((r * k : ℕ) : ℤ) * LaurentPolynomial.T ((r * m : ℕ) : ℤ) * 1 := by
          rw [hdetM, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
          push_cast; rfl
      _ = LaurentPolynomial.T ((r * k + r * m : ℕ) : ℤ) := by
          rw [mul_one, ← LaurentPolynomial.T_add]; push_cast; rfl
      _ = Polynomial.toLaurent (Polynomial.X ^ (r * k + r * m)) := by
          rw [toLaurent_X_pow]
  have hPdet_ne : P.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hPQ
    exact pow_ne_zero _ Polynomial.X_ne_zero hPQ.symm
  obtain ⟨U, hU_tri⟩ := exists_upperTriangular_of_det_ne_zero P hPdet_ne
  let UP := U.val * P
  have hUP_det : UP.det ∣ Polynomial.C (1 : K) * Polynomial.X ^ (r * k + r * m) := by
    refine ⟨U.inv.det * Q.det, ?_⟩
    have hUdet : U.val.det * U.inv.det = 1 := by
      rw [← Matrix.det_mul, U.val_inv, Matrix.det_one]
    calc Polynomial.C (1 : K) * Polynomial.X ^ (r * k + r * m)
        = (U.val.det * U.inv.det) * (P.det * Q.det) := by rw [hUdet, hPQ, map_one, one_mul]
      _ = (U.val.det * P.det) * (U.inv.det * Q.det) := by ring
      _ = UP.det * (U.inv.det * Q.det) := by rw [Matrix.det_mul]
  have hUP_det_prod : UP.det = ∏ i : Fin r, UP i i :=
    Matrix.det_of_isUpperTriangular hU_tri
  have hdiag_pow : ∀ i : Fin r, ∃ (u : K) (a : ℕ), u ≠ 0 ∧ UP i i = Polynomial.C u * Polynomial.X ^ a := by
    intro i
    have hdvd : UP i i ∣ Polynomial.C (1 : K) * Polynomial.X ^ (r * k + r * m) :=
      (Finset.dvd_prod_of_mem (fun j => UP j j) (Finset.mem_univ i)).trans
        (by rw [← hUP_det_prod]; exact hUP_det)
    obtain ⟨u, hu, a, ha⟩ := eq_C_mul_X_pow_of_dvd_C_mul_X_pow (r * k + r * m) one_ne_zero hdvd
    exact ⟨u, a, hu, ha⟩
  choose u a hu ha using hdiag_pow
  let D_u : Matrix.GeneralLinearGroup (Fin r) K[X] :=
    diagGL (fun i => Units.map (Polynomial.C : K →+* K[X]).toMonoidHom (Units.mk0 (u i)⁻¹ (inv_ne_zero (hu i))))
  let N : Matrix (Fin r) (Fin r) K[T;T⁻¹] :=
    (UP.map Polynomial.toLaurent) * (D_u.val.map negRingHom)
  have hD_u : D_u.val.map negRingHom = Matrix.diagonal (fun t => LaurentPolynomial.C (u t)⁻¹) := by
    ext p q
    by_cases hpq : p = q <;> simp [D_u, diagGL, hpq]
  have hN_tri : ∀ i j : Fin r, j < i → N i j = 0 := by
    intro i j hji
    dsimp only [N, UP]
    rw [hD_u, Matrix.mul_diagonal]
    simp only [Matrix.map_apply]
    rw [hU_tri i j hji, map_zero, zero_mul]
  have hN_diag : ∀ i : Fin r, N i i = LaurentPolynomial.T (a i : ℤ) := by
    intro i
    dsimp only [N]
    rw [hD_u, Matrix.mul_diagonal]
    simp only [Matrix.map_apply, ha i, map_mul, Polynomial.toLaurent_C, toLaurent_X_pow]
    rw [mul_assoc, mul_comm (LaurentPolynomial.T (a i : ℤ)) (LaurentPolynomial.C (u i)⁻¹),
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hu i), map_one, one_mul]
  obtain ⟨A₀, B₀, b, hN_fac⟩ := factor_upperTriangular_T_pow N (fun i => (a i : ℤ)) hN_tri hN_diag
  -- Now M.val = T(-k) • (U⁻¹ * A₀)(T) * diag(T^(b i)) * (B₀ * D_u⁻¹)(T⁻¹)
  --           = (U⁻¹ * A₀)(T) * diag(T^(b i - k)) * (B₀ * D_u⁻¹)(T⁻¹)
  -- Sort b' := fun i => b i - k using Tuple.sort!
  let b' : Fin r → ℤ := fun i => b i - k
  let σ : Equiv.Perm (Fin r) := Tuple.sort b'
  let Pσ : Matrix.GeneralLinearGroup (Fin r) K[X] := permGL σ
  refine ⟨U⁻¹ * A₀ * Pσ⁻¹, Pσ * B₀ * D_u⁻¹, b' ∘ σ, Tuple.monotone_sort b', ?_⟩
  have hM_eq : M.val = (U⁻¹.val.map Polynomial.toLaurent) * N * (D_u⁻¹.val.map negRingHom) *
      Matrix.diagonal (fun _ => LaurentPolynomial.T (-(k : ℤ))) := by
    have hUinv : U⁻¹.val.map Polynomial.toLaurent * U.val.map Polynomial.toLaurent = 1 := by
      rw [← map_GL_mul, inv_mul_cancel, Units.val_one]
      refine Matrix.ext fun p q => ?_; simp [Matrix.one_apply]
    have hDinv : D_u.val.map negRingHom * D_u⁻¹.val.map negRingHom = 1 := by
      rw [← map_GL_mul, mul_inv_cancel, Units.val_one]
      refine Matrix.ext fun p q => ?_; simp [Matrix.one_apply]
    have hT : (LaurentPolynomial.T (-(k : ℤ)) : K[T;T⁻¹]) •
        ((LaurentPolynomial.T (k : ℤ) : K[T;T⁻¹]) • M.val) = M.val := by
      rw [smul_smul, ← LaurentPolynomial.T_add]
      have : -(k : ℤ) + (k : ℤ) = 0 := by omega
      rw [this, LaurentPolynomial.T_zero, one_smul]
    have hsmul_diag : ∀ X : Matrix (Fin r) (Fin r) K[T;T⁻¹],
        (LaurentPolynomial.T (-(k : ℤ)) : K[T;T⁻¹]) • X =
        X * Matrix.diagonal (fun _ => LaurentPolynomial.T (-(k : ℤ))) := by
      intro X; refine Matrix.ext fun p q => ?_; simp [Matrix.mul_diagonal, mul_comm]
    calc M.val = (LaurentPolynomial.T (-(k : ℤ))) • (P.map Polynomial.toLaurent) := by
          rw [← hP, hT]
      _ = (LaurentPolynomial.T (-(k : ℤ))) •
          ((U⁻¹.val.map Polynomial.toLaurent * U.val.map Polynomial.toLaurent) * P.map Polynomial.toLaurent *
          (D_u.val.map negRingHom * D_u⁻¹.val.map negRingHom)) := by rw [hUinv, hDinv, one_mul, mul_one]
      _ = (LaurentPolynomial.T (-(k : ℤ))) •
          ((U⁻¹.val.map Polynomial.toLaurent) * N * (D_u⁻¹.val.map negRingHom)) := by
          simp only [N, UP, Matrix.map_mul, mul_assoc]
      _ = _ := hsmul_diag _
  have hdiag_comm : ∀ (Y : Matrix (Fin r) (Fin r) K[T;T⁻¹]),
      Y * Matrix.diagonal (fun _ => LaurentPolynomial.T (-(k : ℤ))) =
      Matrix.diagonal (fun _ => LaurentPolynomial.T (-(k : ℤ))) * Y := by
    intro Y; ext p q; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  have hperm_diag : Matrix.diagonal (fun i => LaurentPolynomial.T (b' i)) =
      (Pσ⁻¹.val.map Polynomial.toLaurent) *
      Matrix.diagonal (fun i => LaurentPolynomial.T ((b' ∘ σ) i)) *
      (Pσ.val.map negRingHom) := by
    have hPinv : Pσ⁻¹.val.map Polynomial.toLaurent =
        Matrix.of fun a b => if σ.symm a = b then (1 : K[T;T⁻¹]) else 0 := by
      refine Matrix.ext fun x y => ?_
      change Polynomial.toLaurent (if σ.symm x = y then (1 : K[X]) else 0) = _
      by_cases h : σ.symm x = y <;> simp [h]
    have hPval : Pσ.val.map negRingHom =
        Matrix.of fun a b => if σ a = b then (1 : K[T;T⁻¹]) else 0 := by
      refine Matrix.ext fun x y => ?_
      change negRingHom (if σ x = y then (1 : K[X]) else 0) = _
      by_cases h : σ x = y <;> simp [h]
    rw [hPinv, hPval]
    refine Matrix.ext fun p q => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (σ.symm p)]
    · rw [Finset.sum_eq_single (σ.symm p)]
      · simp [Equiv.apply_symm_apply]
      · intro y _ hy; simp [hy.symm]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro x _ hx; simp [hx.symm]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hdiag_add : Matrix.diagonal (fun i => LaurentPolynomial.T (b i)) *
      Matrix.diagonal (fun _ => (LaurentPolynomial.T (-(k : ℤ)) : K[T;T⁻¹])) =
      Matrix.diagonal (fun i => LaurentPolynomial.T (b' i)) := by
    rw [Matrix.diagonal_mul_diagonal]
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, b', ← LaurentPolynomial.T_add, sub_eq_add_neg]
    · simp only [Matrix.diagonal_apply_ne _ h]
  calc M.val
      = (U⁻¹.val.map Polynomial.toLaurent) * N * (D_u⁻¹.val.map negRingHom) *
          Matrix.diagonal (fun _ => LaurentPolynomial.T (-(k : ℤ))) := hM_eq
    _ = (U⁻¹.val.map Polynomial.toLaurent) *
          ((A₀.val.map Polynomial.toLaurent) * Matrix.diagonal (fun i => LaurentPolynomial.T (b i)) *
            (B₀.val.map negRingHom)) * (D_u⁻¹.val.map negRingHom) *
          Matrix.diagonal (fun _ => LaurentPolynomial.T (-(k : ℤ))) := by rw [hN_fac]
    _ = (U⁻¹.val.map Polynomial.toLaurent) * (A₀.val.map Polynomial.toLaurent) *
          Matrix.diagonal (fun i => LaurentPolynomial.T (b i)) *
          ((B₀.val.map negRingHom * D_u⁻¹.val.map negRingHom) *
            Matrix.diagonal (fun _ => LaurentPolynomial.T (-(k : ℤ)))) := by simp only [mul_assoc]
    _ = (U⁻¹.val.map Polynomial.toLaurent) * (A₀.val.map Polynomial.toLaurent) *
          Matrix.diagonal (fun i => LaurentPolynomial.T (b i)) *
          (Matrix.diagonal (fun _ => LaurentPolynomial.T (-(k : ℤ))) *
            (B₀.val.map negRingHom * D_u⁻¹.val.map negRingHom)) := by rw [hdiag_comm]
    _ = (U⁻¹.val.map Polynomial.toLaurent) * (A₀.val.map Polynomial.toLaurent) *
          (Matrix.diagonal (fun i => LaurentPolynomial.T (b i)) *
            Matrix.diagonal (fun _ => LaurentPolynomial.T (-(k : ℤ)))) *
          (B₀.val.map negRingHom * D_u⁻¹.val.map negRingHom) := by simp only [mul_assoc]
    _ = (U⁻¹.val.map Polynomial.toLaurent) * (A₀.val.map Polynomial.toLaurent) *
          Matrix.diagonal (fun i => LaurentPolynomial.T (b' i)) *
          (B₀.val.map negRingHom * D_u⁻¹.val.map negRingHom) := by rw [hdiag_add]
    _ = (U⁻¹.val.map Polynomial.toLaurent) * (A₀.val.map Polynomial.toLaurent) *
          ((Pσ⁻¹.val.map Polynomial.toLaurent) *
            Matrix.diagonal (fun i => LaurentPolynomial.T ((b' ∘ σ) i)) *
            (Pσ.val.map negRingHom)) *
          (B₀.val.map negRingHom * D_u⁻¹.val.map negRingHom) := by rw [hperm_diag]
    _ = ((U⁻¹ * A₀ * Pσ⁻¹).val.map Polynomial.toLaurent) *
          Matrix.diagonal (fun i => LaurentPolynomial.T ((b' ∘ σ) i)) *
          ((Pσ * B₀ * D_u⁻¹).val.map negRingHom) := by simp only [map_GL_mul, mul_assoc]

/-- Helper for uniqueness: if a matrix `A` over a commutative ring has a zero bottom-left
block `∀ i j, k ≤ i → j ≤ k → A i j = 0`, then `det A = 0`. -/
private lemma det_eq_zero_of_block_zero {R : Type*} [CommRing R] {r : ℕ} (k : Fin r)
    (A : Matrix (Fin r) (Fin r) R) (hzero : ∀ i j : Fin r, k ≤ i → j ≤ k → A i j = 0) :
    A.det = 0 := by
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  -- By pigeonhole, some j ≤ k must have k ≤ σ j
  have hex : ∃ j : Fin r, j ≤ k ∧ k ≤ σ j := by
    by_contra h
    push Not at h
    -- σ maps {j | j ≤ k} injectively into {i | i < k}, impossible by cardinality!
    let S := Finset.univ.filter (fun j : Fin r => j ≤ k)
    let T := Finset.univ.filter (fun i : Fin r => i < k)
    have hmap : ∀ j ∈ S, σ j ∈ T := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h j (Finset.mem_filter.mp hj).2⟩
    have hcard : S.card ≤ T.card :=
      Finset.card_le_card_of_injOn σ (fun j hj => hmap j hj) (fun _ _ _ _ h => σ.injective h)
    have hS : S.card = (k : ℕ) + 1 := by
      have : S = Finset.Iic k := by ext j; simp [S]
      rw [this, Fin.card_Iic]
    have hT : T.card = (k : ℕ) := by
      have : T = Finset.Iio k := by ext i; simp [T]
      rw [this, Fin.card_Iio]
    omega
  rcases hex with ⟨j, hj, hσj⟩
  have hprod : (∏ x : Fin r, A (σ x) x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (hzero (σ j) j hσj hj)
  rw [hprod, smul_zero]

/-- **Birkhoff-Grothendieck theorem (uniqueness)**:
If `A₁(T) * diag(T^{a_i}) * B₁(T⁻¹) = A₂(T) * diag(T^{b_i}) * B₂(T⁻¹)` with
`A₁, A₂, B₁, B₂ ∈ GL_r(K[X])` and `Monotone a`, `Monotone b`, then `a = b`. -/
theorem birkhoff_grothendieck_unique {K : Type*} [Field K] {r : ℕ}
    {A₁ A₂ B₁ B₂ : Matrix.GeneralLinearGroup (Fin r) K[X]} {a b : Fin r → ℤ}
    (ha : Monotone a) (hb : Monotone b)
    (heq : (A₁.val.map Polynomial.toLaurent) * Matrix.diagonal (fun i => LaurentPolynomial.T (a i)) *
        (B₁.val.map negRingHom) =
      (A₂.val.map Polynomial.toLaurent) * Matrix.diagonal (fun i => LaurentPolynomial.T (b i)) *
        (B₂.val.map negRingHom)) :
    a = b := by
  have hle : ∀ (A₁ A₂ B₁ B₂ : Matrix.GeneralLinearGroup (Fin r) K[X]) (a b : Fin r → ℤ),
      Monotone a → Monotone b →
      (A₁.val.map Polynomial.toLaurent) * Matrix.diagonal (fun i => LaurentPolynomial.T (a i)) *
        (B₁.val.map negRingHom) =
      (A₂.val.map Polynomial.toLaurent) * Matrix.diagonal (fun i => LaurentPolynomial.T (b i)) *
        (B₂.val.map negRingHom) →
      ∀ i : Fin r, a i ≤ b i := by
    intro A₁ A₂ B₁ B₂ a b ha hb heq
    let A := A₂⁻¹ * A₁
    let B := B₂ * B₁⁻¹
    have hAB : (A.val.map Polynomial.toLaurent) * Matrix.diagonal (fun i => LaurentPolynomial.T (a i)) =
        Matrix.diagonal (fun i => LaurentPolynomial.T (b i)) * (B.val.map negRingHom) := by
      have hA : A₂⁻¹.val.map Polynomial.toLaurent * A₂.val.map Polynomial.toLaurent = 1 := by
        rw [← map_GL_mul, inv_mul_cancel, Units.val_one]
        ext i j; simp [Matrix.one_apply]
      have hB : B₁.val.map negRingHom * B₁⁻¹.val.map negRingHom = 1 := by
        rw [← map_GL_mul, mul_inv_cancel, Units.val_one]
        ext i j; simp [Matrix.one_apply]
      calc (A.val.map Polynomial.toLaurent) * Matrix.diagonal (fun i => LaurentPolynomial.T (a i))
          = (A₂⁻¹.val.map Polynomial.toLaurent) *
            ((A₁.val.map Polynomial.toLaurent) * Matrix.diagonal (fun i => LaurentPolynomial.T (a i)) *
              (B₁.val.map negRingHom)) * (B₁⁻¹.val.map negRingHom) := by
            simp only [A, map_GL_mul, mul_assoc, hB, mul_one]
        _ = (A₂⁻¹.val.map Polynomial.toLaurent) *
            ((A₂.val.map Polynomial.toLaurent) * Matrix.diagonal (fun i => LaurentPolynomial.T (b i)) *
              (B₂.val.map negRingHom)) * (B₁⁻¹.val.map negRingHom) := by rw [heq]
        _ = Matrix.diagonal (fun i => LaurentPolynomial.T (b i)) * (B.val.map negRingHom) := by
            simp only [B, map_GL_mul, mul_assoc]
            rw [← mul_assoc (A₂⁻¹.val.map Polynomial.toLaurent), hA, one_mul]
    have hzero_entry : ∀ i j : Fin r, b i < a j → A.val i j = 0 := by
      intro i j hlt
      have hij := congr_fun (congr_fun hAB i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply] at hij
      have h0 : Polynomial.toLaurent (A.val i j) * LaurentPolynomial.T (a j) = 0 := by
        ext d
        rcases lt_or_ge d (a j) with hd | hd
        · rw [coeff_mul_T, toLaurent_coeff_neg (A.val i j) (by omega)]; rfl
        · rw [hij, coeff_T_mul, negRingHom_coeff_pos (B.val i j) (by omega)]; rfl
      have h0' : Polynomial.toLaurent (A.val i j) = 0 := by
        calc Polynomial.toLaurent (A.val i j)
            = (Polynomial.toLaurent (A.val i j) * LaurentPolynomial.T (a j)) *
              LaurentPolynomial.T (-(a j)) := by
              rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
          _ = 0 := by rw [h0, zero_mul]
      exact Polynomial.toLaurent_injective h0'
    intro k
    by_contra hlt
    have hk_lt : b k < a k := not_le.mp hlt
    have hblock : ∀ i j : Fin r, k ≤ i → j ≤ k → A.valᵀ i j = 0 := fun i j hi hj =>
      hzero_entry j i ((hb hj).trans_lt (hk_lt.trans_le (ha hi)))
    have hdet0 : A.val.det = 0 := by
      rw [← Matrix.det_transpose]
      exact det_eq_zero_of_block_zero k A.valᵀ hblock
    exact gl_det_ne_zero A hdet0
  ext i
  exact le_antisymm (hle A₁ A₂ B₁ B₂ a b ha hb heq i) (hle A₂ A₁ B₂ B₁ b a hb ha heq.symm i)

end Factorization

end BirkhoffGrothendieck
