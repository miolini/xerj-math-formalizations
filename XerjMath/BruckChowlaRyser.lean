module

public import Mathlib

public section

/-!
# The Bruck-Chowla-Ryser Theorem

This file formalizes the **Bruck-Chowla-Ryser theorem** (1949/1950) on necessary
conditions for the existence of a symmetric `(v, k, λ)`-design (equivalently, a `v × v`
incidence matrix `A` satisfying `A * Aᵀ = (k - λ) I + λ J` and `λ(v - 1) = k(k - 1)`):

1. **Even `v` (`bruck_chowla_ryser_even`)**: If `v` is even, then `k - λ` is a perfect square.
2. **Odd `v` (`bruck_chowla_ryser_odd`)**: If `v` is odd, then the Diophantine equation
   `z² = (k - λ) x² + (-1)^((v - 1) / 2) λ y²` has a nontrivial integer solution `(x, y, z) ≠ (0, 0, 0)`.

The even case uses the determinant of `(k - λ) I + λ J`; the odd case uses Lagrange's
four-square theorem (`Nat.sum_four_squares`), the quaternion orthogonal transformation on
4-blocks, and rational linear-form elimination.
-/

namespace BruckChowlaRyser

open scoped Matrix

/-- A symmetric `(v, k, lam)`-design represented by its `v × v` integer incidence matrix `A`,
satisfying `A * Aᵀ = (k - lam) • I + lam • J` and `lam * (v - 1) = k * (k - 1)`. -/
structure SymmetricDesign (v k lam : ℕ) where
  /-- The `v × v` incidence matrix of the symmetric design. -/
  A : Matrix (Fin v) (Fin v) ℤ
  /-- The number of points/blocks `v` is positive. -/
  hv : 0 < v
  /-- Non-degeneracy: `lam < k` (so `n = k - lam > 0`). -/
  hn : lam < k
  /-- Non-triviality: `k < v`. -/
  hk : k < v
  /-- Incidence matrix identity `A * Aᵀ = (k - lam) I + lam J`. -/
  incidence_mul_transpose :
    A * Aᵀ = ((k : ℤ) - lam) • (1 : Matrix (Fin v) (Fin v) ℤ) +
      (lam : ℤ) • Matrix.of (fun _ _ => (1 : ℤ))
  /-- Parameter identity `lam * (v - 1) = k * (k - 1)`. -/
  param_eq : lam * (v - 1) = k * (k - 1)

/-! ### 1. Determinant of `n • I + lam • J` and the Even Case -/

/-- Adding a linear combination of other rows to row `0` preserves the determinant. -/
private theorem det_updateRow_add_sum {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (s : Finset (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∉ s) :
    (M.updateRow 0 (M 0 + ∑ i ∈ s, M i)).det = M.det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty (f := fun i => M i), add_zero]
    exact congrArg Matrix.det (by
      ext i j
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi])
  | @insert a s ha ih =>
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ Finset.mem_insert_self a s)
    have h0s : (0 : Fin (m + 1)) ∉ s := fun h => h0 (Finset.mem_insert_of_mem h)
    have hdet : (M.updateRow 0 (M 0 + ∑ i ∈ insert a s, M i)).det =
        (M.updateRow 0 ((M 0 + ∑ i ∈ s, M i) + M a)).det :=
      congrArg (fun r => (M.updateRow 0 r).det)
        (by rw [Finset.sum_insert (f := fun i => M i) ha]; abel)
    rw [hdet, Matrix.det_updateRow_add, ih h0s]
    have hzero : (M.updateRow 0 (M a)).det = 0 := by
      apply Matrix.det_zero_of_row_eq ha0.symm
      funext j
      simp [Matrix.updateRow_self, Matrix.updateRow_ne ha0]
    rw [hzero, add_zero]

/-- Subtracting column `0` from any subset of nonzero columns preserves the determinant. -/
private theorem det_sub_col_zero {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (s : Finset (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∉ s) :
    (Matrix.of fun i j => if j ∈ s then M i j - M i 0 else M i j).det = M.det := by
  induction s using Finset.induction_on with
  | empty =>
    exact congrArg Matrix.det (by ext i j; simp)
  | @insert a s ha ih =>
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ Finset.mem_insert_self a s)
    have h0s : (0 : Fin (m + 1)) ∉ s := fun h => h0 (Finset.mem_insert_of_mem h)
    let N : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun i j => if j ∈ s then M i j - M i 0 else M i j
    have hN_eq : (Matrix.of fun i j => if j ∈ insert a s then M i j - M i 0 else M i j) =
        N.updateCol a (fun i => N i a - N i 0) := by
      ext i j
      by_cases hj : j = a
      · subst hj
        simp [N, ha, h0s]
      · simp [N, hj, Finset.mem_insert]
    rw [hN_eq]
    have hsub : (fun i => N i a - N i 0) = (fun i => N i a) + (fun i => -N i 0) := by
      funext i; simp [sub_eq_add_neg]
    rw [hsub, Matrix.det_updateCol_add]
    have hN_update : N.updateCol a (fun i => N i a) = N := by
      ext i j; by_cases hj : j = a <;> simp [hj]
    have hzero : (N.updateCol a (fun i => -N i 0)).det = 0 := by
      rw [show (fun i => -N i 0) = (-1 : R) • (fun i => N i 0) by funext i; simp]
      rw [Matrix.det_updateCol_smul]
      have hcol : (N.updateCol a (fun i => N i 0)).det = 0 := by
        apply Matrix.det_zero_of_column_eq ha0.symm
        intro i
        simp [Matrix.updateCol_self, Matrix.updateCol_ne ha0.symm]
      rw [hcol, mul_zero]
    rw [hN_update, hzero, add_zero]
    exact ih h0s

/-- Determinant of `n • I + lam • J` on `Fin (m + 1)` equals `(n + (m + 1) * lam) * n ^ m`. -/
private theorem det_smul_one_add_const {m : ℕ} {R : Type*} [CommRing R] (n lam : R) :
    (n • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) +
      lam • Matrix.of (fun _ _ => (1 : R))).det =
      (n + ((m : R) + 1) * lam) * n ^ m := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    n • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) + lam • Matrix.of (fun _ _ => (1 : R))
  let s : Finset (Fin (m + 1)) := Finset.univ.erase 0
  have h0s : (0 : Fin (m + 1)) ∉ s := Finset.notMem_erase 0 Finset.univ
  have h1 : (M.updateRow 0 (M 0 + ∑ i ∈ s, M i)).det = M.det :=
    det_updateRow_add_sum M s h0s
  let M' := M.updateRow 0 (M 0 + ∑ i ∈ s, M i)
  have hM'_row0 : ∀ j : Fin (m + 1), M' 0 j = n + ((m : R) + 1) * lam := by
    intro j
    have hM'0 : M' 0 j = ∑ i : Fin (m + 1), M i j := by
      dsimp only [M', s]
      rw [Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply (g := fun i => M i)]
      exact Finset.add_sum_erase Finset.univ (fun i => M i j) (Finset.mem_univ 0)
    rw [hM'0]
    simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have h2 : (Matrix.of fun i j => if j ∈ s then M' i j - M' i 0 else M' i j).det = M'.det :=
    det_sub_col_zero M' s h0s
  let M'' : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j => if j ∈ s then M' i j - M' i 0 else M' i j
  have hM''_row0 : ∀ j : Fin (m + 1), M'' 0 j = if j = 0 then n + ((m : R) + 1) * lam else 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      simp [M'', h0s, hM'_row0 0]
    · have hjs : j ∈ s := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      simp [M'', hjs, hj, hM'_row0 j, hM'_row0 0]
  have hM''_sub : M''.submatrix Fin.succ Fin.succ = n • (1 : Matrix (Fin m) (Fin m) R) := by
    ext i j
    have hj0 : j.succ ≠ 0 := Fin.succ_ne_zero j
    have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
    have hjs : j.succ ∈ s := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩
    simp only [Matrix.submatrix_apply, M'', Matrix.of_apply, hjs, ↓reduceIte, M',
      Matrix.updateRow_ne hi0, M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_one, Fin.succ_inj]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have h3 : M''.det = (n + ((m : R) + 1) * lam) * n ^ m := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, hM''_row0 0, ↓reduceIte]
      have hsub0 : M''.submatrix Fin.succ (Fin.succAbove 0) = M''.submatrix Fin.succ Fin.succ := by
        ext i j; simp [Fin.succAbove_zero]
      rw [hsub0, hM''_sub, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    · intro j _ hj0
      simp [hM''_row0 j, hj0]
    · intro hmem
      exact absurd (Finset.mem_univ 0) hmem
  rw [← h1, ← h2]
  exact h3

/-- Helper: if a rational number `q` satisfies `q ^ 2 = (n : ℚ)` for `n : ℕ`, then `n` is a
perfect square in `ℕ`. -/
private theorem isSquare_nat_of_rat_sq {n : ℕ} (q : ℚ) (hq : q ^ 2 = n) : IsSquare n := by
  have hq_eq : (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hnum : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hnum, div_pow] at hq
    exact (div_eq_iff (pow_ne_zero 2 hden)).mp hq
  have hZ : q.num ^ 2 = (n : ℤ) * (q.den : ℤ) ^ 2 := by
    exact_mod_cast hq_eq
  have hN : q.num.natAbs ^ 2 = n * q.den ^ 2 := by
    have h := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hcop : Nat.Coprime (q.num.natAbs ^ 2) (q.den ^ 2) := q.reduced.pow 2 2
  have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨n, by rw [hN, mul_comm]⟩
  have hden1 : q.den ^ 2 = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd (dvd_refl _)
  have hden : q.den = 1 := by nlinarith
  rw [hden, one_pow, mul_one] at hN
  exact ⟨q.num.natAbs, by rw [← hN, sq]⟩

/-- **Bruck-Chowla-Ryser Theorem (Even `v` case / Schützenberger's theorem)**:
For a symmetric `(v, k, lam)`-design with `v` even, `k - lam` is a perfect square. -/
theorem bruck_chowla_ryser_even {v k lam : ℕ} (D : SymmetricDesign v k lam) (hv_even : Even v) :
    IsSquare (k - lam) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero D.hv.ne'
  have hdet_sq : (D.A.det : ℤ) ^ 2 =
      (((k : ℤ) - lam) + ((m : ℤ) + 1) * lam) * ((k : ℤ) - lam) ^ m := by
    have h1 : (D.A * D.Aᵀ).det = D.A.det ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    rw [← h1, D.incidence_mul_transpose]
    have hdet := det_smul_one_add_const (m := m) ((k : ℤ) - lam) (lam : ℤ)
    have hcast : ∀ M N : Matrix (Fin v) (Fin v) ℤ, M = N → M.det = N.det := fun _ _ h => by rw [h]
    subst hm
    exact hdet
  have hk_param : ((k : ℤ) - lam) + (v : ℤ) * lam = (k : ℤ) ^ 2 := by
    have h1 : (v : ℤ) = (v - 1 : ℕ) + 1 := by omega
    have h2 : (lam : ℤ) * (v - 1 : ℕ) = (k : ℤ) * ((k : ℤ) - 1) := by
      have hk1 : 1 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le lam) D.hn)
      have hp : (lam : ℤ) * ((v - 1 : ℕ) : ℤ) = (k : ℤ) * ((k - 1 : ℕ) : ℤ) := by
        exact_mod_cast D.param_eq
      rw [hp, Nat.cast_sub hk1, Nat.cast_one]
    calc ((k : ℤ) - lam) + (v : ℤ) * lam
        = (k : ℤ) - lam + ((v - 1 : ℕ) + 1) * lam := by rw [h1]
      _ = (k : ℤ) + (lam : ℤ) * (v - 1 : ℕ) := by ring
      _ = (k : ℤ) + (k : ℤ) * ((k : ℤ) - 1) := by rw [h2]
      _ = (k : ℤ) ^ 2 := by ring
  have hdet_sq' : (D.A.det : ℤ) ^ 2 = (k : ℤ) ^ 2 * ((k : ℤ) - lam) ^ m := by
    have hmv : ((m : ℤ) + 1) = (v : ℤ) := by omega
    rw [hmv, hk_param] at hdet_sq
    exact hdet_sq
  have hm_odd : Odd m := by
    rcases hv_even with ⟨r, hr⟩
    have hr' : 2 * r = m + 1 := by omega
    have hm1 : m = 2 * (r - 1) + 1 := by omega
    exact ⟨r - 1, hm1⟩
  obtain ⟨t, ht⟩ := hm_odd
  have hn_pos : (0 : ℚ) < ((k - lam : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt D.hn
  have hk_pos : (0 : ℚ) < (k : ℚ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le lam) D.hn
  have hQ : ((D.A.det : ℚ) / ((k : ℚ) * ((k - lam : ℕ) : ℚ) ^ t)) ^ 2 =
      ((k - lam : ℕ) : ℚ) := by
    have hdetQ : (D.A.det : ℚ) ^ 2 =
        (k : ℚ) ^ 2 * ((k - lam : ℕ) : ℚ) ^ (2 * t + 1) := by
      have hsub : ((k : ℤ) - lam) = ((k - lam : ℕ) : ℤ) := by
        have := D.hn
        omega
      rw [hsub, ht] at hdet_sq'
      exact_mod_cast hdet_sq'
    have hdenom : (k : ℚ) * ((k - lam : ℕ) : ℚ) ^ t ≠ 0 :=
      mul_ne_zero hk_pos.ne' (pow_ne_zero t hn_pos.ne')
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hdenom), hdetQ, pow_succ, mul_pow, ← pow_mul]
    ring
  exact isSquare_nat_of_rat_sq _ hQ

/-! ### 2. Rational Linear-Form Elimination and Four-Square Block Orthogonal Map -/

/-- **Rational Linear-Form Elimination**:
Given `m` linear forms `L : Fin m → (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ` in `m + 1` variables,
there exists `y : Fin (m + 1) → ℚ` with `y (Fin.last m) = 1` such that
`(L i y) ^ 2 = (y (Fin.castSucc i)) ^ 2` for all `i : Fin m`. -/
private theorem linear_form_elimination :
    ∀ (m : ℕ) (L : Fin m → (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ),
      ∃ y : Fin (m + 1) → ℚ, y (Fin.last m) = 1 ∧
        ∀ i : Fin m, (L i y) ^ 2 = (y (Fin.castSucc i)) ^ 2
  | 0, _ => ⟨fun _ => 1, rfl, fun i => Fin.elim0 i⟩
  | m + 1, L => by
    let a : ℚ := L 0 (Pi.single 0 1)
    let L₀' : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun y' => L 0 (Fin.cons 0 y')
        map_add' := fun u v => by
          have h : Fin.cons (α := fun _ => ℚ) 0 (u + v) =
              Fin.cons (α := fun _ => ℚ) 0 u + Fin.cons (α := fun _ => ℚ) 0 v := by
            ext i; induction i using Fin.cases <;> simp
          rw [h, map_add]
        map_smul' := fun r u => by
          have h : Fin.cons (α := fun _ => ℚ) 0 (r • u) =
              r • Fin.cons (α := fun _ => ℚ) 0 u := by
            ext i; induction i using Fin.cases <;> simp
          rw [h, map_smul, RingHom.id_apply] }
    let s : ℚ := if a = 1 then -1 else 1
    have hs_sq : s ^ 2 = 1 := by by_cases ha : a = 1 <;> simp [s, ha]
    have hdenom : 1 - s * a ≠ 0 := by
      by_cases ha : a = 1
      · simp [s, ha]
      · simp [s, ha]
        exact sub_ne_zero.mpr (Ne.symm ha)
    let c : ℚ := s / (1 - s * a)
    let Φ : (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin (m + 2) → ℚ) :=
      { toFun := fun y' => Fin.cons (c * L₀' y') y'
        map_add' := fun u v => by
          ext i
          induction i using Fin.cases with
          | zero => exact (congrArg (fun t => c * t) (L₀'.map_add u v)).trans (mul_add _ _ _)
          | succ j => rfl
        map_smul' := fun r u => by
          ext i
          induction i using Fin.cases with
          | zero =>
            change c * L₀' (r • u) = r * (c * L₀' u)
            rw [L₀'.map_smul, smul_eq_mul]
            ring
          | succ j => rfl }
    let L' : Fin m → (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ :=
      fun i => (L i.succ).comp Φ
    obtain ⟨y', hy'_last, hy'_sq⟩ := linear_form_elimination m L'
    refine ⟨Φ y', ?_, ?_⟩
    · simpa [Φ, Fin.cons_succ] using hy'_last
    · intro i
      induction i using Fin.cases with
      | zero =>
        have hdecomp : Φ y' = (c * L₀' y') • Pi.single 0 1 + Fin.cons 0 y' := by
          ext j
          induction j using Fin.cases <;> simp [Φ]
        have hL0 : L 0 (Φ y') = (c * L₀' y') * a + L₀' y' := by
          conv_lhs => rw [hdecomp]
          rw [map_add, map_smul, smul_eq_mul]
          rfl
        have hrel : Φ y' 0 = s * L 0 (Φ y') := by
          have h0 : Φ y' 0 = c * L₀' y' := by simp [Φ]
          rw [h0, hL0]
          dsimp [c]
          field_simp [hdenom]
          ring
        have h00 : Fin.castSucc (0 : Fin (m + 1)) = 0 := rfl
        rw [h00, hrel, mul_pow, hs_sq, one_mul]
      | succ j =>
        simpa [L', Φ] using hy'_sq j

/-- Quaternion `4 × 4` matrix over `ℚ` for `(a₁, a₂, a₃, a₄)`. -/
private def quatMat (a₁ a₂ a₃ a₄ : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![a₁,  a₂,  a₃,  a₄;
    -a₂,  a₁, -a₄,  a₃;
    -a₃,  a₄,  a₁, -a₂;
    -a₄, -a₃,  a₂,  a₁]

private theorem quatMat_mul_transpose (a₁ a₂ a₃ a₄ : ℚ) :
    quatMat a₁ a₂ a₃ a₄ * (quatMat a₁ a₂ a₃ a₄)ᵀ =
      (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem quatMat_transpose_mul (a₁ a₂ a₃ a₄ : ℚ) :
    (quatMat a₁ a₂ a₃ a₄)ᵀ * quatMat a₁ a₂ a₃ a₄ =
      (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Block-diagonal linear map `toX : (Fin (4 * m) → ℚ) →ₗ[ℚ] (Fin (4 * m) → ℚ)` built from
`(n⁻¹) • Hᵀ` on each block of size `4`, satisfying `n * ∑ i, (toX y i) ^ 2 = ∑ i, (y i) ^ 2`. -/
private def blockToX (m : ℕ) (a₁ a₂ a₃ a₄ n : ℚ) :
    (Fin (4 * m) → ℚ) →ₗ[ℚ] (Fin (4 * m) → ℚ) :=
  let H := quatMat a₁ a₂ a₃ a₄
  let invH : Matrix (Fin 4) (Fin 4) ℚ := n⁻¹ • Hᵀ
  { toFun := fun y i =>
      invH.mulVec (fun r' => y (Fin.cast (mul_comm m 4)
        (finProdFinEquiv ((finProdFinEquiv.symm (Fin.cast (mul_comm 4 m) i)).1, r'))))
        (finProdFinEquiv.symm (Fin.cast (mul_comm 4 m) i)).2
    map_add' := fun u v => by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c u => by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        RingHom.id_apply]
      refine Finset.sum_congr rfl fun _ _ => by ring }

private theorem blockToX_sum_sq (m : ℕ) (a₁ a₂ a₃ a₄ n : ℚ)
    (hn : n ≠ 0) (hsq : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 = n) (y : Fin (4 * m) → ℚ) :
    n * ∑ i : Fin (4 * m), (blockToX m a₁ a₂ a₃ a₄ n y i) ^ 2 =
      ∑ i : Fin (4 * m), (y i) ^ 2 := by
  let H := quatMat a₁ a₂ a₃ a₄
  have hmul : H * Hᵀ = n • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    rw [quatMat_mul_transpose, hsq]
  have h_block : ∀ b : Fin m,
      n * ∑ r : Fin 4, ((n⁻¹ • Hᵀ).mulVec
        (fun r' => y (Fin.cast (mul_comm m 4) (finProdFinEquiv (b, r')))) r) ^ 2 =
        ∑ r : Fin 4, (y (Fin.cast (mul_comm m 4) (finProdFinEquiv (b, r)))) ^ 2 := by
    intro b
    let u : Fin 4 → ℚ := fun r' => y (Fin.cast (mul_comm m 4) (finProdFinEquiv (b, r')))
    have hdot : (n⁻¹ • Hᵀ).mulVec u ⬝ᵥ (n⁻¹ • Hᵀ).mulVec u = n⁻¹ * (u ⬝ᵥ u) := by
      calc (n⁻¹ • Hᵀ).mulVec u ⬝ᵥ (n⁻¹ • Hᵀ).mulVec u
          = (u ᵥ* (n⁻¹ • Hᵀ)ᵀ) ⬝ᵥ (n⁻¹ • Hᵀ).mulVec u := by
              rw [← Matrix.vecMul_transpose]
        _ = u ⬝ᵥ ((n⁻¹ • Hᵀ)ᵀ * (n⁻¹ • Hᵀ)).mulVec u := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = u ⬝ᵥ ((n⁻¹ * n⁻¹) • (H * Hᵀ)).mulVec u := by
              rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
                Matrix.mul_smul, smul_smul]
        _ = u ⬝ᵥ ((n⁻¹ * n⁻¹ * n) • (1 : Matrix (Fin 4) (Fin 4) ℚ)).mulVec u := by
              rw [hmul, smul_smul]
        _ = (n⁻¹ * n⁻¹ * n) * (u ⬝ᵥ u) := by
              simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        _ = n⁻¹ * (u ⬝ᵥ u) := by
              field_simp [hn]
    have hsum_eq : ∑ r : Fin 4, ((n⁻¹ • Hᵀ).mulVec u r) ^ 2 =
        (n⁻¹ • Hᵀ).mulVec u ⬝ᵥ (n⁻¹ • Hᵀ).mulVec u := by
      simp [dotProduct, sq]
    have hsum_u : ∑ r : Fin 4, (u r) ^ 2 = u ⬝ᵥ u := by
      simp [dotProduct, sq]
    rw [hsum_eq, hdot, ← hsum_u, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  let e : Fin m × Fin 4 ≃ Fin (4 * m) := finProdFinEquiv.trans (Fin.castOrderIso (mul_comm m 4)).toEquiv
  have hL : ∑ i : Fin (4 * m), (blockToX m a₁ a₂ a₃ a₄ n y i) ^ 2 =
      ∑ b : Fin m, ∑ r : Fin 4, ((n⁻¹ • Hᵀ).mulVec
        (fun r' => y (Fin.cast (mul_comm m 4) (finProdFinEquiv (b, r')))) r) ^ 2 := by
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv e _ _ fun ⟨b, r⟩ => ?_).symm
    simp only [e, Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
      blockToX, LinearMap.coe_mk, AddHom.coe_mk]
    have hcast : Fin.cast (mul_comm 4 m) (Fin.cast (mul_comm m 4) (finProdFinEquiv (b, r))) =
        finProdFinEquiv (b, r) := by
      ext; simp
    rw [hcast, Equiv.symm_apply_apply]
  have hR : ∑ i : Fin (4 * m), (y i) ^ 2 =
      ∑ b : Fin m, ∑ r : Fin 4, (y (Fin.cast (mul_comm m 4) (finProdFinEquiv (b, r)))) ^ 2 := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv e _ _ fun ⟨b, r⟩ => rfl).symm
  rw [hL, hR, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => h_block b

/-- Fundamental quadratic form identity for `A * Aᵀ = n • 1 + lam • J`. -/
private theorem sum_sq_incidence_form {v : ℕ} (A : Matrix (Fin v) (Fin v) ℚ) (n lam : ℚ)
    (hAA : A * Aᵀ = n • (1 : Matrix (Fin v) (Fin v) ℚ) + lam • Matrix.of (fun _ _ => (1 : ℚ)))
    (x : Fin v → ℚ) :
    ∑ j : Fin v, (∑ i : Fin v, (A i j : ℚ) * x i) ^ 2 =
      n * ∑ i : Fin v, (x i) ^ 2 + lam * (∑ i : Fin v, x i) ^ 2 := by
  have hdot : (Aᵀ.mulVec x) ⬝ᵥ (Aᵀ.mulVec x) = x ⬝ᵥ ((A * Aᵀ).mulVec x) := by
    calc (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x)
        = (x ᵥ* A) ⬝ᵥ (Aᵀ *ᵥ x) := by rw [Matrix.mulVec_transpose]
      _ = x ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ x)) := by rw [← Matrix.dotProduct_mulVec]
      _ = x ⬝ᵥ ((A * Aᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
  have hL : ∑ j : Fin v, (∑ i : Fin v, (A i j : ℚ) * x i) ^ 2 =
      (Aᵀ.mulVec x) ⬝ᵥ (Aᵀ.mulVec x) := by
    simp [dotProduct, Matrix.mulVec, sq]
  have hR : x ⬝ᵥ ((A * Aᵀ).mulVec x) =
      n * ∑ i : Fin v, (x i) ^ 2 + lam * (∑ i : Fin v, x i) ^ 2 := by
    rw [hAA]
    simp only [Matrix.add_mulVec, dotProduct_add]
    have h1 : x ⬝ᵥ (n • (1 : Matrix (Fin v) (Fin v) ℚ)).mulVec x =
        n * ∑ i : Fin v, (x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, sq]
      ring
    have h2 : x ⬝ᵥ (lam • Matrix.of (fun _ _ => (1 : ℚ))).mulVec x =
        lam * (∑ i : Fin v, x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        mul_one, sq, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2]
  rw [hL, hdot, hR]

/-! ### 3. The Odd Case and Combined Bruck-Chowla-Ryser Theorem -/

/-- **Bruck-Chowla-Ryser Theorem (Odd `v` case)**:
For a symmetric `(v, k, lam)`-design with `v` odd, there exist integers `x, y, z` not all zero
such that `z ^ 2 = (k - lam) * x ^ 2 + (-1) ^ ((v - 1) / 2) * lam * y ^ 2`. -/
theorem bruck_chowla_ryser_odd {v k lam : ℕ} (D : SymmetricDesign v k lam) (hv_odd : Odd v) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      z ^ 2 = ((k : ℤ) - lam) * x ^ 2 + (-1 : ℤ) ^ ((v - 1) / 2) * (lam : ℤ) * y ^ 2 := by
  obtain ⟨a₁, a₂, a₃, a₄, hfour⟩ := Nat.sum_four_squares (k - lam)
  let n : ℚ := ((k - lam : ℕ) : ℚ)
  have hn_pos : (0 : ℚ) < n := by dsimp [n]; exact_mod_cast Nat.sub_pos_of_lt D.hn
  have hfourQ : (a₁ : ℚ) ^ 2 + (a₂ : ℚ) ^ 2 + (a₃ : ℚ) ^ 2 + (a₄ : ℚ) ^ 2 = n := by
    dsimp [n]; exact_mod_cast hfour
  let AQ : Matrix (Fin v) (Fin v) ℚ := D.A.map (Int.cast : ℤ → ℚ)
  have hAAQ : AQ * AQᵀ = n • (1 : Matrix (Fin v) (Fin v) ℚ) +
      (lam : ℚ) • Matrix.of (fun _ _ => (1 : ℚ)) := by
    have hmap : AQ * AQᵀ = (D.A * D.Aᵀ).map (Int.cast : ℤ → ℚ) := by
      ext i j
      simp [AQ, Matrix.mul_apply]
    rw [hmap, D.incidence_mul_transpose]
    ext i j
    have hsub : ((k : ℤ) - lam) = ((k - lam : ℕ) : ℤ) := by
      have := D.hn
      omega
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.map_apply, Int.cast_add, Int.cast_ite, Int.cast_zero,
      smul_eq_mul, n, hsub, Int.cast_natCast, mul_ite, mul_one, mul_zero]
  rcases Nat.even_or_odd ((v - 1) / 2) with hhalf_even | hhalf_odd
  · -- Case `v = 4 * m + 1`
    obtain ⟨m, hm⟩ := hhalf_even
    have hv_eq : v = 4 * m + 1 := by
      obtain ⟨r, hr⟩ := hv_odd
      omega
    subst hv_eq
    have hsign : (-1 : ℤ) ^ (((4 * m + 1) - 1) / 2) = 1 := by
      rw [show (4 * m + 1 - 1) / 2 = 2 * m by omega, pow_mul]
      norm_num
    let toX_full : (Fin (4 * m + 1) → ℚ) →ₗ[ℚ] (Fin (4 * m + 1) → ℚ) :=
      { toFun := fun y => Fin.snoc (α := fun _ => ℚ)
          (blockToX m a₁ a₂ a₃ a₄ n (fun i => y (Fin.castSucc i)))
          (y (Fin.last (4 * m)))
        map_add' := fun u v => by
          ext i
          induction i using Fin.lastCases with
          | last => simp only [Fin.snoc_last, Pi.add_apply]
          | cast j =>
            simp only [Fin.snoc_castSucc, Pi.add_apply]
            change (blockToX m a₁ a₂ a₃ a₄ n ((fun i => u i.castSucc) + (fun i => v i.castSucc))) j = _
            rw [map_add]
            rfl
        map_smul' := fun r u => by
          ext i
          induction i using Fin.lastCases with
          | last => simp only [Fin.snoc_last, Pi.smul_apply, RingHom.id_apply]
          | cast j =>
            simp only [Fin.snoc_castSucc, Pi.smul_apply, RingHom.id_apply]
            change (blockToX m a₁ a₂ a₃ a₄ n (r • fun i => u i.castSucc)) j = _
            rw [map_smul]
            rfl }
    let L : Fin (4 * m) → (Fin (4 * m + 1) → ℚ) →ₗ[ℚ] ℚ := fun j =>
      { toFun := fun y => ∑ i : Fin (4 * m + 1), AQ i (Fin.castSucc j) * toX_full y i
        map_add' := fun u v => by
          simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r u => by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
          refine Finset.sum_congr rfl fun i _ => by ring }
    obtain ⟨y, hy_last, hy_sq⟩ := linear_form_elimination (4 * m) L
    let xvec := toX_full y
    have hquad := sum_sq_incidence_form AQ n (lam : ℚ) hAAQ xvec
    have hx_sum_sq : n * ∑ i : Fin (4 * m + 1), (xvec i) ^ 2 =
        ∑ j : Fin (4 * m), (y (Fin.castSucc j)) ^ 2 + n * (y (Fin.last (4 * m))) ^ 2 := by
      rw [Fin.sum_univ_castSucc, mul_add]
      have hhead : n * ∑ i : Fin (4 * m), (xvec (Fin.castSucc i)) ^ 2 =
          ∑ j : Fin (4 * m), (y (Fin.castSucc j)) ^ 2 := by
        have hxhead : ∀ i : Fin (4 * m), xvec (Fin.castSucc i) =
            blockToX m a₁ a₂ a₃ a₄ n (fun i => y (Fin.castSucc i)) i :=
          fun i => Fin.snoc_castSucc (α := fun _ => ℚ) _ _ i
        simp_rw [hxhead]
        exact blockToX_sum_sq m a₁ a₂ a₃ a₄ n hn_pos.ne' hfourQ (fun i => y (Fin.castSucc i))
      have htail : xvec (Fin.last (4 * m)) = y (Fin.last (4 * m)) :=
        Fin.snoc_last (α := fun _ => ℚ) _ _
      rw [hhead, htail]
    have hL_sum_sq : ∑ j : Fin (4 * m + 1), (∑ i : Fin (4 * m + 1), AQ i j * xvec i) ^ 2 =
        ∑ j : Fin (4 * m), (y (Fin.castSucc j)) ^ 2 +
          (∑ i : Fin (4 * m + 1), AQ i (Fin.last (4 * m)) * xvec i) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hy_sq j
    rw [hL_sum_sq, hx_sum_sq] at hquad
    let zQ : ℚ := ∑ i : Fin (4 * m + 1), AQ i (Fin.last (4 * m)) * xvec i
    let yQ : ℚ := ∑ i : Fin (4 * m + 1), xvec i
    have hfinalQ : zQ ^ 2 = n * (1 : ℚ) ^ 2 + (lam : ℚ) * yQ ^ 2 := by
      rw [hy_last] at hquad
      linarith
    let D_den : ℤ := (zQ.den : ℤ) * (yQ.den : ℤ)
    have hD_ne : D_den ≠ 0 := by
      exact mul_ne_zero (Int.ofNat_ne_zero.mpr zQ.den_nz) (Int.ofNat_ne_zero.mpr yQ.den_nz)
    let Z : ℤ := zQ.num * (yQ.den : ℤ)
    let Y : ℤ := yQ.num * (zQ.den : ℤ)
    have hZQ : (Z : ℚ) = (D_den : ℚ) * zQ := by
      have hzd : (zQ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr zQ.den_nz
      have hnum : zQ = (zQ.num : ℚ) / (zQ.den : ℚ) := (Rat.num_div_den zQ).symm
      have hmul : zQ * (zQ.den : ℚ) = (zQ.num : ℚ) := by
        nth_rw 1 [hnum]
        exact div_mul_cancel₀ _ hzd
      dsimp [Z, D_den]
      push_cast
      rw [← hmul]
      ring
    have hYQ : (Y : ℚ) = (D_den : ℚ) * yQ := by
      have hyd : (yQ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr yQ.den_nz
      have hnum : yQ = (yQ.num : ℚ) / (yQ.den : ℚ) := (Rat.num_div_den yQ).symm
      have hmul : yQ * (yQ.den : ℚ) = (yQ.num : ℚ) := by
        nth_rw 1 [hnum]
        exact div_mul_cancel₀ _ hyd
      dsimp [Y, D_den]
      push_cast
      rw [← hmul]
      ring
    refine ⟨D_den, Y, Z, Or.inl hD_ne, ?_⟩
    rw [hsign, one_mul]
    have hQeq : (Z : ℚ) ^ 2 = n * (D_den : ℚ) ^ 2 + (lam : ℚ) * (Y : ℚ) ^ 2 := by
      rw [hZQ, hYQ, mul_pow, mul_pow, hfinalQ]
      ring
    have hsub : ((k : ℤ) - lam) = ((k - lam : ℕ) : ℤ) := by
      have := D.hn
      omega
    rw [hsub]
    dsimp only [n] at hQeq
    exact_mod_cast hQeq
  · -- Case `v = 4 * m + 3`
    obtain ⟨m, hm⟩ := hhalf_odd
    have hv_eq : v = 4 * m + 3 := by
      obtain ⟨r, hr⟩ := hv_odd
      omega
    subst hv_eq
    have hsign : (-1 : ℤ) ^ (((4 * m + 3) - 1) / 2) = -1 := by
      rw [show (4 * m + 3 - 1) / 2 = 2 * m + 1 by omega, pow_succ, pow_mul]
      norm_num
    have hlen : 4 * (m + 1) = (4 * m + 3) + 1 := by ring
    let toX4 : (Fin ((4 * m + 3) + 1) → ℚ) →ₗ[ℚ] (Fin ((4 * m + 3) + 1) → ℚ) :=
      { toFun := fun y =>
          fun i => blockToX (m + 1) a₁ a₂ a₃ a₄ n (fun j => y (Fin.cast hlen j)) (Fin.cast hlen.symm i)
        map_add' := fun u v => by
          ext i
          change blockToX (m + 1) a₁ a₂ a₃ a₄ n
            ((fun j => u (Fin.cast hlen j)) + (fun j => v (Fin.cast hlen j)))
            (Fin.cast hlen.symm i) = _
          rw [map_add]
          rfl
        map_smul' := fun r u => by
          ext i
          change blockToX (m + 1) a₁ a₂ a₃ a₄ n
            (r • fun j => u (Fin.cast hlen j))
            (Fin.cast hlen.symm i) = _
          rw [map_smul]
          rfl }
    let L : Fin (4 * m + 3) → (Fin ((4 * m + 3) + 1) → ℚ) →ₗ[ℚ] ℚ := fun j =>
      { toFun := fun y => ∑ i : Fin (4 * m + 3), AQ i j * toX4 y (Fin.castSucc i)
        map_add' := fun u v => by
          simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r u => by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
          refine Finset.sum_congr rfl fun i _ => by ring }
    obtain ⟨y, hy_last, hy_sq⟩ := linear_form_elimination (4 * m + 3) L
    let xfull := toX4 y
    let xsub : Fin (4 * m + 3) → ℚ := fun i => xfull (Fin.castSucc i)
    have hquad := sum_sq_incidence_form AQ n (lam : ℚ) hAAQ xsub
    have hx_sum_sq : n * ∑ i : Fin (4 * m + 3), (xsub i) ^ 2 + n * (xfull (Fin.last (4 * m + 3))) ^ 2 =
        ∑ j : Fin (4 * m + 3), (y (Fin.castSucc j)) ^ 2 + (y (Fin.last (4 * m + 3))) ^ 2 := by
      have h1 : n * ∑ i : Fin ((4 * m + 3) + 1), (xfull i) ^ 2 =
          ∑ j : Fin ((4 * m + 3) + 1), (y j) ^ 2 := by
        let e1 : Fin (4 * (m + 1)) ≃ Fin ((4 * m + 3) + 1) := (Fin.castOrderIso hlen).toEquiv
        have hsumL : ∑ i : Fin ((4 * m + 3) + 1), (xfull i) ^ 2 =
            ∑ j : Fin (4 * (m + 1)), (blockToX (m + 1) a₁ a₂ a₃ a₄ n (fun j => y (Fin.cast hlen j)) j) ^ 2 := by
          refine (Fintype.sum_equiv e1 _ _ fun j => ?_).symm
          dsimp [e1, xfull, toX4]
          rfl
        have hsumR : ∑ i : Fin ((4 * m + 3) + 1), (y i) ^ 2 =
            ∑ j : Fin (4 * (m + 1)), (y (Fin.cast hlen j)) ^ 2 := by
          exact (Fintype.sum_equiv e1 _ _ fun j => rfl).symm
        rw [hsumL, hsumR]
        exact blockToX_sum_sq (m + 1) a₁ a₂ a₃ a₄ n hn_pos.ne' hfourQ (fun j => y (Fin.cast hlen j))
      conv_lhs at h1 => rw [Fin.sum_univ_castSucc, mul_add]
      conv_rhs at h1 => rw [Fin.sum_univ_castSucc]
      exact h1
    have hL_sum_sq : ∑ j : Fin (4 * m + 3), (∑ i : Fin (4 * m + 3), AQ i j * xsub i) ^ 2 =
        ∑ j : Fin (4 * m + 3), (y (Fin.castSucc j)) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hy_sq j
    rw [hL_sum_sq] at hquad
    let xQ : ℚ := xfull (Fin.last (4 * m + 3))
    let yQ : ℚ := ∑ i : Fin (4 * m + 3), xsub i
    have hfinalQ : (1 : ℚ) ^ 2 = n * xQ ^ 2 - (lam : ℚ) * yQ ^ 2 := by
      rw [hy_last] at hx_sum_sq
      linarith
    let D_den : ℤ := (xQ.den : ℤ) * (yQ.den : ℤ)
    have hD_ne : D_den ≠ 0 :=
      mul_ne_zero (Int.ofNat_ne_zero.mpr xQ.den_nz) (Int.ofNat_ne_zero.mpr yQ.den_nz)
    let X : ℤ := xQ.num * (yQ.den : ℤ)
    let Y : ℤ := yQ.num * (xQ.den : ℤ)
    have hXQ : (X : ℚ) = (D_den : ℚ) * xQ := by
      have hxd : (xQ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr xQ.den_nz
      have hnum : xQ = (xQ.num : ℚ) / (xQ.den : ℚ) := (Rat.num_div_den xQ).symm
      have hmul : xQ * (xQ.den : ℚ) = (xQ.num : ℚ) := by
        nth_rw 1 [hnum]
        exact div_mul_cancel₀ _ hxd
      dsimp [X, D_den]
      push_cast
      rw [← hmul]
      ring
    have hYQ : (Y : ℚ) = (D_den : ℚ) * yQ := by
      have hyd : (yQ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr yQ.den_nz
      have hnum : yQ = (yQ.num : ℚ) / (yQ.den : ℚ) := (Rat.num_div_den yQ).symm
      have hmul : yQ * (yQ.den : ℚ) = (yQ.num : ℚ) := by
        nth_rw 1 [hnum]
        exact div_mul_cancel₀ _ hyd
      dsimp [Y, D_den]
      push_cast
      rw [← hmul]
      ring
    refine ⟨X, Y, D_den, Or.inr (Or.inr hD_ne), ?_⟩
    rw [hsign]
    have hQeq : (D_den : ℚ) ^ 2 = n * (X : ℚ) ^ 2 + (-1 : ℚ) * (lam : ℚ) * (Y : ℚ) ^ 2 := by
      rw [hXQ, hYQ, mul_pow, mul_pow]
      linear_combination (D_den : ℚ) ^ 2 * hfinalQ
    have hsub : ((k : ℤ) - lam) = ((k - lam : ℕ) : ℤ) := by
      have := D.hn
      omega
    rw [hsub]
    dsimp only [n] at hQeq
    exact_mod_cast hQeq

/-- **Bruck-Chowla-Ryser Theorem**:
For any symmetric `(v, k, lam)`-design:
- if `v` is even, `k - lam` is a perfect square;
- if `v` is odd, `z ^ 2 = (k - lam) * x ^ 2 + (-1) ^ ((v - 1) / 2) * lam * y ^ 2` has a
  nontrivial integer solution `(x, y, z) ≠ (0, 0, 0)`. -/
theorem bruck_chowla_ryser {v k lam : ℕ} (D : SymmetricDesign v k lam) :
    (Even v → IsSquare (k - lam)) ∧
      (Odd v → ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        z ^ 2 = ((k : ℤ) - lam) * x ^ 2 + (-1 : ℤ) ^ ((v - 1) / 2) * (lam : ℤ) * y ^ 2) :=
  ⟨bruck_chowla_ryser_even D, bruck_chowla_ryser_odd D⟩

end BruckChowlaRyser
