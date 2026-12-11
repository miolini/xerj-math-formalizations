module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Basic.Complex.Basic

/-!
# MacMahon's Master Theorem

This file formalizes **MacMahon's Master Theorem** over an arbitrary commutative ring `R`
(and in particular over any field `K` and `ℂ`):

* `MacMahonMaster.masterCoeff`: the coefficient of `x^k` in `∏ i, (∑ j, A i j * x j) ^ k i`.
* `MacMahonMaster.masterSeries`: the formal power series `∑ k, masterCoeff A k * x^k`.
* `MacMahonMaster.det_charDetMatrix_expansion`: determinant expansion of
  `det (1 - diagonal X * A.map C)` in `MvPowerSeries (Fin n) R`.
* `MacMahonMaster.masterCoeff_recurrence`: determinant-expansion recurrence for `masterCoeff`.
* `MacMahonMaster.det_mul_masterSeries`:
  `det (1 - diagonal X * A.map C) * masterSeries A = 1` over any `CommRing R`.
* `MacMahonMaster.isUnit_det_charDetMatrix`: `IsUnit (det (1 - diagonal X * A.map C))`.
* `MacMahonMaster.macmahon_master`: over any `Field K`,
  `coeff k (det (1 - diagonal X * A.map C))⁻¹ = MvPolynomial.coeff k (∏ i, (∑ j, C (A i j) * X j) ^ k i)`.
* `MacMahonMaster.macmahon_master_complex`: specialization to `ℂ`.
-/

namespace MacMahonMaster

private lemma det_diagonal_add {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (d : α → R) (M : Matrix α α R) :
    (Matrix.diagonal d + M).det =
      ∑ J : Finset α, (∏ i ∈ Jᶜ, d i) *
        (M.submatrix (fun j : J => (j : α)) (fun j : J => (j : α))).det := by
  classical
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm α,
      (Equiv.Perm.sign σ : ℤ) • ∏ i : α, (Matrix.diagonal d + M) (σ i) i =
        ∑ K : Finset α, ((Equiv.Perm.sign σ : ℤ) : R) *
          ((∏ i ∈ K, if σ i = i then d i else 0) * (∏ i ∈ Kᶜ, M (σ i) i)) := by
    intro σ
    rw [zsmul_eq_mul]
    have hprod : (∏ i : α, (Matrix.diagonal d + M) (σ i) i) =
        ∑ K : Finset α, (∏ i ∈ K, if σ i = i then d i else 0) * (∏ i ∈ Kᶜ, M (σ i) i) := by
      have hfun : (fun i : α => (Matrix.diagonal d + M) (σ i) i) =
          fun i : α => (if σ i = i then d i else 0) + M (σ i) i := by
        ext i
        simp only [Matrix.add_apply, Matrix.diagonal_apply]
        split_ifs with h <;> simp [h]
      rw [hfun]
      exact Fintype.prod_add (fun i => if σ i = i then d i else 0) (fun i => M (σ i) i)
    rw [hprod, Finset.mul_sum]
  simp_rw [Units.smul_def, hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_bij (fun K _ => Kᶜ)
    (fun K _ => Finset.mem_univ Kᶜ)
    (fun K₁ _ K₂ _ h => compl_inj_iff.mp h)
    (fun J _ => ⟨Jᶜ, Finset.mem_univ Jᶜ, compl_compl J⟩) ?_
  intro K _
  have hzero : ∀ σ : Equiv.Perm α, (¬ ∀ i ∈ K, σ i = i) →
      ((Equiv.Perm.sign σ : ℤ) : R) *
        ((∏ i ∈ K, if σ i = i then d i else 0) * (∏ i ∈ Kᶜ, M (σ i) i)) = 0 := by
    intro σ hσ
    push Not at hσ
    obtain ⟨i, hiK, hne⟩ := hσ
    have hprod0 : (∏ j ∈ K, if σ j = j then d j else 0) = 0 :=
      Finset.prod_eq_zero hiK (by simp [hne])
    simp [hprod0]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm α => ∀ i ∈ K, σ i = i),
    Finset.sum_eq_zero (fun σ hσ => hzero σ (Finset.mem_filter.mp hσ).2), add_zero]
  have hsub : ∀ τ : Equiv.Perm ↥Kᶜ, ∀ i ∈ K, Equiv.Perm.ofSubtype τ i = i := by
    intro τ i hi
    exact Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa using hi)
  have hdet_rhs : (∏ i ∈ Kᶜᶜ, d i) *
      (M.submatrix (fun j : ↥Kᶜ => (j : α)) (fun j : ↥Kᶜ => (j : α))).det =
      ∑ τ : Equiv.Perm ↥Kᶜ, ((Equiv.Perm.sign τ : ℤ) : R) *
        ((∏ i ∈ K, d i) * ∏ i : ↥Kᶜ, M (τ i : α) (i : α)) := by
    rw [compl_compl, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply]
    ring
  rw [hdet_rhs]
  refine (Finset.sum_bij (fun τ _ => Equiv.Perm.ofSubtype τ)
    (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub τ⟩)
    (fun τ₁ _ τ₂ _ h => Equiv.Perm.ofSubtype_injective h)
    ?_ ?_).symm
  · intro σ hσ
    have hfix : ∀ i, σ i ≠ i → i ∈ (Kᶜ : Finset α) := by
      intro i hi
      simp only [Finset.mem_compl]
      intro hiK
      exact hi ((Finset.mem_filter.mp hσ).2 i hiK)
    have hmem : ∀ i, i ∈ (Kᶜ : Finset α) ↔ σ i ∈ (Kᶜ : Finset α) := by
      intro i
      simp only [Finset.mem_compl]
      constructor
      · intro hi hmemK
        have hfix_i : σ (σ i) = σ i := (Finset.mem_filter.mp hσ).2 (σ i) hmemK
        have h1 : σ i = i := σ.injective hfix_i
        rw [h1] at hmemK
        exact hi hmemK
      · intro hσi hmemK
        have h1 : σ i = i := (Finset.mem_filter.mp hσ).2 i hmemK
        rw [h1] at hσi
        exact hσi hmemK
    refine ⟨σ.subtypePerm (fun i => (hmem i).symm), Finset.mem_univ _, ?_⟩
    exact Equiv.Perm.ofSubtype_subtypePerm (p := fun i => i ∈ (Kᶜ : Finset α)) _ (fun i hi => hfix i hi)
  · intro τ _
    rw [Equiv.Perm.sign_ofSubtype]
    have hK : (∏ i ∈ K, if Equiv.Perm.ofSubtype τ i = i then d i else 0) = ∏ i ∈ K, d i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [hsub τ i hi]
    have hKc : (∏ i ∈ Kᶜ, M (Equiv.Perm.ofSubtype τ i) i) =
        ∏ i : ↥Kᶜ, M (τ i : α) (i : α) := by
      rw [← Finset.prod_coe_sort Kᶜ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Equiv.Perm.ofSubtype_apply_of_mem τ i.2]
    rw [hK, hKc]

private lemma det_one_sub_diagonal_mul {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (x : α → R) (A : Matrix α α R) :
    (1 - Matrix.diagonal x * A).det =
      ∑ J : Finset α, (-1 : R) ^ J.card * (∏ j ∈ J, x j) *
        (A.submatrix (fun j : J => (j : α)) (fun j : J => (j : α))).det := by
  have hmat : (1 - Matrix.diagonal x * A : Matrix α α R) =
      Matrix.diagonal (fun _ => (1 : R)) + (-(Matrix.diagonal x * A)) := by
    rw [Matrix.diagonal_one, sub_eq_add_neg]
  rw [hmat, det_diagonal_add]
  refine Finset.sum_congr rfl fun J _ => ?_
  have h1 : (∏ _i ∈ Jᶜ, (1 : R)) = 1 := Finset.prod_const_one
  rw [h1, one_mul]
  have hsub : (-(Matrix.diagonal x * A)).submatrix (fun j : J => (j : α)) (fun j : J => (j : α)) =
      Matrix.diagonal (fun j : J => -x j.1) *
        A.submatrix (fun j : J => (j : α)) (fun j : J => (j : α)) := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ j : J, -x j.1) = (-1 : R) ^ J.card * ∏ j ∈ J, x j := by
    rw [Finset.prod_coe_sort J (fun j => -x j), Finset.prod_neg]
  rw [hprod]

private lemma det_diag_L_sub_diag_X_A_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) (hS : S.Nonempty) :
    let L' : Fin n → MvPolynomial (Fin n) R := fun i => ∑ j ∈ S, MvPolynomial.C (A i j) * MvPolynomial.X j
    let B : Matrix S S (MvPolynomial (Fin n) R) :=
      Matrix.diagonal (fun i : S => L' i.1) -
        Matrix.diagonal (fun i : S => MvPolynomial.X i.1) *
          (A.map MvPolynomial.C).submatrix (fun i : S => i.1) (fun j : S => j.1)
    B.det = 0 := by
  intro L' B
  let v : S → MvPolynomial (Fin n) R := fun j => MvPolynomial.X j.1
  have hmul : B.mulVec v = 0 := by
    ext i
    simp only [B, L', v, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, Pi.zero_apply]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_sub_distrib, sub_mul, mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_coe_sort S (fun k => MvPolynomial.C (A i.1 k) * MvPolynomial.X k),
      mul_comm, sub_self]
  have hadj : B.det • v = 0 := by
    have h1 : (B.adjugate * B).mulVec v = B.adjugate.mulVec (B.mulVec v) := by
      rw [Matrix.mulVec_mulVec]
    rw [hmul, Matrix.mulVec_zero, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    exact h1
  obtain ⟨i₀, hi₀⟩ := hS
  have h0 : B.det * MvPolynomial.X i₀ = 0 := by
    have := congrFun hadj ⟨i₀, hi₀⟩
    simpa [v, smul_eq_mul] using this
  ext m
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff (m + Finsupp.single i₀ 1)) h0
  simpa [MvPolynomial.coeff_mul_X] using hcoeff

private lemma restrict_coeff_eq {R : Type*} [CommRing R] {n : ℕ}
    (S : Finset (Fin n)) (k : Fin n →₀ ℕ) (hk : ∀ i, i ∉ S → k i = 0)
    (p : MvPolynomial (Fin n) R) :
    (MvPolynomial.aeval (fun j => if j ∈ S then MvPolynomial.X j else (0 : MvPolynomial (Fin n) R)) p).coeff k =
      p.coeff k := by
  let φ := MvPolynomial.aeval (R := R)
    (fun j : Fin n => if j ∈ S then MvPolynomial.X j else (0 : MvPolynomial (Fin n) R))
  change (φ p).coeff k = p.coeff k
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    change (φ p).coeff k + (φ q).coeff k = p.coeff k + q.coeff k
    rw [hp, hq]
  | monomial d c =>
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    dsimp only [Finsupp.prod]
    simp only [map_prod, map_pow, MvPolynomial.aeval_X, φ]
    by_cases hsub : ∀ j ∈ d.support, j ∈ S
    · have hprod : (∏ j ∈ d.support, (if j ∈ S then MvPolynomial.X j else (0 : MvPolynomial (Fin n) R)) ^ d j) =
          ∏ j ∈ d.support, MvPolynomial.X j ^ d j := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [hsub j hj]
      rw [hprod]
    · push Not at hsub
      obtain ⟨j₀, hj₀_supp, hj₀_nmem⟩ := hsub
      have hj₀_ne : d j₀ ≠ 0 := Finsupp.mem_support_iff.mp hj₀_supp
      have hprod0 : (∏ j ∈ d.support, (if j ∈ S then MvPolynomial.X j else (0 : MvPolynomial (Fin n) R)) ^ d j) = 0 := by
        refine Finset.prod_eq_zero hj₀_supp ?_
        simp [hj₀_nmem, zero_pow hj₀_ne]
      rw [hprod0, mul_zero]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      have hne : d ≠ k := by
        intro heq
        rw [heq] at hj₀_ne
        exact hj₀_ne (hk j₀ hj₀_nmem)
      change 0 = (MvPolynomial.C c * d.prod fun a e => MvPolynomial.X a ^ e).coeff k
      rw [← MvPolynomial.monomial_eq, MvPolynomial.coeff_monomial]
      split_ifs with h
      · exact absurd h hne
      · rfl

private lemma coeff_prod_X_mul_mvPoly {R : Type*} [CommRing R] {n : ℕ}
    (J : Finset (Fin n)) (k : Fin n →₀ ℕ) (hJ : J ⊆ k.support) (p : MvPolynomial (Fin n) R) :
    ((∏ j ∈ J, MvPolynomial.X j) * p).coeff k =
      p.coeff (k - ∑ j ∈ J, Finsupp.single j 1) := by
  induction J using Finset.induction_on generalizing k with
  | empty => simp
  | insert a J ha ih =>
    have ha_supp : a ∈ k.support := hJ (Finset.mem_insert_self a J)
    have hJ_sub : J ⊆ k.support := fun j hj => hJ (Finset.mem_insert_of_mem hj)
    have ha_pos : 1 ≤ k a := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha_supp))
    let k' := k - Finsupp.single a 1
    have hk_eq : k = k' + Finsupp.single a 1 := by
      ext i
      by_cases hi : i = a
      · subst hi; simp [k', Nat.sub_add_cancel ha_pos]
      · simp [k', hi]
    have hJ_sub' : J ⊆ k'.support := by
      intro j hj
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      have hj_supp : j ∈ k.support := hJ_sub hj
      simp only [k', Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply,
        Ne.symm hja, ↓reduceIte, tsub_zero]
      exact Finsupp.mem_support_iff.mp hj_supp
    have hrew : (∏ j ∈ insert a J, MvPolynomial.X j) * p =
        ((∏ j ∈ J, MvPolynomial.X j) * p) * MvPolynomial.X a := by
      rw [Finset.prod_insert ha]
      ring
    rw [hrew, hk_eq, MvPolynomial.coeff_mul_X, ih k' hJ_sub']
    rw [Finset.sum_insert ha, add_comm (Finsupp.single a 1), ← tsub_tsub, tsub_right_comm, ← hk_eq]

private lemma coeff_prod_X_mul_mvPS {R : Type*} [CommRing R] {n : ℕ}
    (J : Finset (Fin n)) (k : Fin n →₀ ℕ) (φ : MvPowerSeries (Fin n) R) :
    MvPowerSeries.coeff k ((∏ j ∈ J, MvPowerSeries.X j) * φ) =
      if J ⊆ k.support then MvPowerSeries.coeff (k - ∑ j ∈ J, Finsupp.single j 1) φ else 0 := by
  induction J using Finset.induction_on generalizing k with
  | empty => simp
  | insert a J ha ih =>
    by_cases ha_supp : a ∈ k.support
    · have ha_pos : 1 ≤ k a := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha_supp))
      let k' := k - Finsupp.single a 1
      have hk_eq : k = k' + Finsupp.single a 1 := by
        ext i
        by_cases hi : i = a
        · subst hi; simp [k', Nat.sub_add_cancel ha_pos]
        · simp [k', hi]
      have hrew : (∏ j ∈ insert a J, MvPowerSeries.X j) * φ =
          ((∏ j ∈ J, MvPowerSeries.X j) * φ) * MvPowerSeries.X a := by
        rw [Finset.prod_insert ha]
        ring
      have hcoeff : MvPowerSeries.coeff (k' + Finsupp.single a 1)
          ((∏ j ∈ J, MvPowerSeries.X j) * φ * MvPowerSeries.X a) =
          MvPowerSeries.coeff k' ((∏ j ∈ J, MvPowerSeries.X j) * φ) := by
        rw [MvPowerSeries.coeff_mul]
        have hsingle : ∀ p ∈ Finset.antidiagonal (k' + Finsupp.single a 1),
            MvPowerSeries.coeff p.1 ((∏ j ∈ J, MvPowerSeries.X j) * φ) *
              MvPowerSeries.coeff p.2 (MvPowerSeries.X a) =
              if p = (k', Finsupp.single a 1) then
                MvPowerSeries.coeff k' ((∏ j ∈ J, MvPowerSeries.X j) * φ) else 0 := by
          intro p hp
          by_cases hp1 : p = (k', Finsupp.single a 1)
          · subst hp1
            simp [MvPowerSeries.coeff_X]
          · simp [hp1]
            have hp2 : p.2 ≠ Finsupp.single a 1 := by
              intro h2
              apply hp1
              rw [Finset.mem_antidiagonal, h2, add_left_inj] at hp
              exact Prod.ext hp h2
            simp [MvPowerSeries.coeff_X, hp2]
        rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
        simp
      rw [hrew, hk_eq, hcoeff, ih k']
      have hsub_iff : insert a J ⊆ k.support ↔ J ⊆ k'.support := by
        constructor
        · intro h j hj
          have hja : j ≠ a := fun heq => ha (heq ▸ hj)
          have hj_supp := h (Finset.mem_insert_of_mem hj)
          simp only [k', Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply,
            Ne.symm hja, ↓reduceIte, tsub_zero]
          exact Finsupp.mem_support_iff.mp hj_supp
        · intro h j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact ha_supp
          · have hja : j ≠ a := fun heq => ha (heq ▸ hj)
            have hj' := h hj
            simp only [k', Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply,
              Ne.symm hja, ↓reduceIte, tsub_zero] at hj'
            exact Finsupp.mem_support_iff.mpr hj'
      by_cases hJ : J ⊆ k'.support
      · rw [← hk_eq]
        simp [hJ, hsub_iff.mpr hJ, Finset.sum_insert ha, add_comm (Finsupp.single a 1),
          ← tsub_tsub, tsub_right_comm]
        rfl
      · rw [← hk_eq]
        simp only [hJ, ↓reduceIte]
        symm
        rw [ite_eq_right_iff]
        intro h
        exact absurd (hsub_iff.mp h) hJ
    · have hk_a : k a = 0 := Finsupp.notMem_support_iff.mp ha_supp
      have hnot_sub : ¬ insert a J ⊆ k.support := fun h => ha_supp (h (Finset.mem_insert_self a J))
      simp only [hnot_sub, ↓reduceIte]
      have hrew : (∏ j ∈ insert a J, MvPowerSeries.X j) * φ =
          ((∏ j ∈ J, MvPowerSeries.X j) * φ) * MvPowerSeries.X a := by
        rw [Finset.prod_insert ha]
        ring
      rw [hrew, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      by_cases hp2 : p.2 = Finsupp.single a 1
      · exfalso
        have hsum := congrFun (congrArg DFunLike.coe (Finset.mem_antidiagonal.mp hp)) a
        rw [hp2, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hk_a] at hsum
        omega
      · simp [MvPowerSeries.coeff_X, hp2]

public section

/-- The `k`-th coefficient in MacMahon's Master Theorem:
`[x^k] ∏ i, (∑ j, A i j * x j) ^ k i`. -/
noncomputable def masterCoeff {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (k : Fin n →₀ ℕ) : R :=
  (∏ i : Fin n, (∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ k i).coeff k

/-- The MacMahon Master generating series `∑ k, masterCoeff A k * x^k` in
`MvPowerSeries (Fin n) R`. -/
noncomputable def masterSeries {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    MvPowerSeries (Fin n) R :=
  fun k => masterCoeff A k

/-- Determinant expansion of `1 - diagonal X * A.map C` in `MvPowerSeries (Fin n) R`:
`det (1 - diagonal X * A.map C) = ∑ J : Finset (Fin n), (-1)^|J| * (∏ j ∈ J, X j) * C (det A_{J,J})`. -/
theorem det_charDetMatrix_expansion {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    (1 - Matrix.diagonal (MvPowerSeries.X (R := R)) *
        A.map (MvPowerSeries.C (σ := Fin n) (R := R))).det =
      ∑ J : Finset (Fin n), (-1 : MvPowerSeries (Fin n) R) ^ J.card *
        (∏ j ∈ J, MvPowerSeries.X j) *
        MvPowerSeries.C (A.submatrix (fun j : J => (j : Fin n)) (fun j : J => (j : Fin n))).det := by
  rw [det_one_sub_diagonal_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hsub : (A.map (MvPowerSeries.C (σ := Fin n) (R := R))).submatrix
      (fun j : J => (j : Fin n)) (fun j : J => (j : Fin n)) =
      (MvPowerSeries.C (σ := Fin n) (R := R)).mapMatrix
        (A.submatrix (fun j : J => (j : Fin n)) (fun j : J => (j : Fin n))) := rfl
  rw [hsub, ← RingHom.map_det]

/-- **MacMahon's Master Theorem (determinant-expansion recurrence)**:
for every exponent `k : Fin n →₀ ℕ`,
`∑ J ⊆ supp(k), (-1)^|J| * det(A_{J,J}) * masterCoeff A (k - 1_J) = δ_{k, 0}`. -/
theorem masterCoeff_recurrence {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : Fin n →₀ ℕ) :
    ∑ J ∈ k.support.powerset, (-1 : R) ^ J.card *
        (A.submatrix (fun j : J => (j : Fin n)) (fun j : J => (j : Fin n))).det *
        masterCoeff A (k - ∑ j ∈ J, Finsupp.single j 1) =
      if k = 0 then 1 else 0 := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    simp [masterCoeff]
  · simp [hk0]
    let S : Finset (Fin n) := k.support
    have hS : S.Nonempty := Finsupp.support_nonempty_iff.mpr hk0
    let L : Fin n → MvPolynomial (Fin n) R :=
      fun i => ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j
    let L' : Fin n → MvPolynomial (Fin n) R :=
      fun i => ∑ j ∈ S, MvPolynomial.C (A i j) * MvPolynomial.X j
    let φ := MvPolynomial.aeval (R := R)
      (fun j : Fin n => if j ∈ S then MvPolynomial.X j else (0 : MvPolynomial (Fin n) R))
    have hφL : ∀ i, φ (L i) = L' i := by
      intro i
      simp only [φ, L, L', map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp [hj]
      · intro j _ hjS
        simp [hjS]
    have hterm : ∀ J ∈ S.powerset,
        (-1 : R) ^ J.card *
          (A.submatrix (fun j : J => (j : Fin n)) (fun j : J => (j : Fin n))).det *
          masterCoeff A (k - ∑ j ∈ J, Finsupp.single j 1) =
          ((MvPolynomial.C ((-1 : R) ^ J.card *
              (A.submatrix (fun j : J => (j : Fin n)) (fun j : J => (j : Fin n))).det) *
            (∏ j ∈ J, MvPolynomial.X j) * (∏ i ∈ S \ J, L' i)) *
            (∏ i ∈ S, L' i ^ (k i - 1))).coeff k := by
      intro J hJ
      have hJS : J ⊆ S := Finset.mem_powerset.mp hJ
      let kJ := k - ∑ j ∈ J, Finsupp.single j 1
      have hkJ_supp : ∀ i, i ∉ S → kJ i = 0 := by
        intro i hiS
        have hik : k i = 0 := Finsupp.notMem_support_iff.mp hiS
        simp [kJ, hik]
      have hprod_S : (∏ i : Fin n, L i ^ kJ i) = ∏ i ∈ S, L i ^ kJ i := by
        rw [← Finset.prod_subset (Finset.subset_univ S)]
        intro i _ hiS
        rw [hkJ_supp i hiS, pow_zero]
      have hcoeff_J : masterCoeff A kJ =
          ((∏ j ∈ J, MvPolynomial.X j) *
            ((∏ i ∈ S \ J, L' i) * (∏ i ∈ S, L' i ^ (k i - 1)))).coeff k := by
        unfold masterCoeff
        rw [hprod_S, ← coeff_prod_X_mul_mvPoly J k hJS]
        have hsupp_prod : ∀ i, i ∉ S → k i = 0 := fun i hi => Finsupp.notMem_support_iff.mp hi
        rw [← restrict_coeff_eq S k hsupp_prod]
        simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X]
        have hX_J : (∏ j ∈ J, if j ∈ S then MvPolynomial.X j else (0 : MvPolynomial (Fin n) R)) =
            ∏ j ∈ J, MvPolynomial.X j := by
          refine Finset.prod_congr rfl fun j hj => by simp [hJS hj]
        have hL_prod : (∏ i ∈ S, φ (L i) ^ kJ i) =
            (∏ i ∈ S \ J, L' i) * (∏ i ∈ S, L' i ^ (k i - 1)) := by
          simp_rw [hφL]
          have hsplit : ∀ i ∈ S, L' i ^ kJ i =
              (if i ∈ J then 1 else L' i) * L' i ^ (k i - 1) := by
            intro i hiS
            have hki : 1 ≤ k i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hiS))
            by_cases hiJ : i ∈ J
            · have hkJi : kJ i = k i - 1 := by
                have hsum : (∑ j ∈ J, Finsupp.single j 1) i = 1 := by
                  rw [Finset.sum_apply']
                  simp [Finsupp.single_apply, hiJ]
                simp [kJ, ← Finset.sum_apply', hsum]
              simp [hiJ, hkJi]
            · have hkJi : kJ i = k i := by
                have hsum : (∑ j ∈ J, Finsupp.single j 1) i = 0 := by
                  rw [Finset.sum_apply']
                  exact Finset.sum_eq_zero fun j hj => by
                    have hji : j ≠ i := fun h => hiJ (h ▸ hj)
                    simp [hji]
                simp [kJ, ← Finset.sum_apply', hsum]
              simp [hiJ, hkJi, ← pow_succ', Nat.sub_add_cancel hki]
          rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
          congr 1
          rw [← Finset.prod_sdiff hJS, mul_comm,
            Finset.prod_eq_one (fun i hi => by simp [hi]), one_mul]
          refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
        rw [hX_J, hL_prod]
      rw [hcoeff_J]
      simp only [mul_assoc, MvPolynomial.coeff_C_mul]
    rw [Finset.sum_congr rfl hterm, ← MvPolynomial.coeff_sum]
    have hsum_factor :
        (∑ J ∈ S.powerset,
          MvPolynomial.C ((-1 : R) ^ J.card *
            (A.submatrix (fun j : J => (j : Fin n)) (fun j : J => (j : Fin n))).det) *
            (∏ j ∈ J, MvPolynomial.X j) * (∏ i ∈ S \ J, L' i) * ∏ i ∈ S, L' i ^ (k i - 1)) =
        (∑ J : Finset S,
          (-1 : MvPolynomial (Fin n) R) ^ J.card * (∏ j ∈ J, MvPolynomial.X j.1) *
            ((A.map MvPolynomial.C).submatrix (fun j : S => j.1) (fun j : S => j.1) |>.submatrix
              (fun j : J => (j : S)) (fun j : J => (j : S))).det *
            (∏ i ∈ Jᶜ, L' i.1)) *
          ∏ i ∈ S, L' i ^ (k i - 1) := by
      rw [← Finset.sum_mul]
      congr 1
      let e : Finset S ≃ S.powerset :=
        { toFun := fun J => ⟨J.map ⟨Subtype.val, Subtype.val_injective⟩,
            Finset.mem_powerset.mpr (fun x hx => by
              obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
              exact y.2)⟩
          invFun := fun J => Finset.univ.filter (fun x : S => x.1 ∈ J.1)
          left_inv := fun J => by
            ext x
            simp
          right_inv := fun J => by
            ext x
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
            exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp J.2 h, h⟩⟩ }
      refine (Finset.sum_bij (fun J _ => (e J).1)
        (fun J _ => (e J).2)
        (fun J₁ _ J₂ _ h => e.injective (Subtype.ext h))
        (fun J hJ => ⟨e.symm ⟨J, hJ⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨J, hJ⟩)⟩)
        ?_).symm
      intro J _
      have hcard : (e J).1.card = J.card := Finset.card_map _
      have hX : (∏ j ∈ (e J).1, (MvPolynomial.X j : MvPolynomial (Fin n) R)) =
          ∏ j ∈ J, MvPolynomial.X j.1 := by
        simp [e, Finset.prod_map]
      have hL : (∏ i ∈ S \ (e J).1, L' i) = ∏ i ∈ Jᶜ, L' i.1 := by
        have hsdiff : S \ (e J).1 = Jᶜ.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext x
          rw [Finset.mem_sdiff, Finset.mem_map]
          constructor
          · rintro ⟨hxS, hxnJ⟩
            refine ⟨⟨x, hxS⟩, Finset.mem_compl.mpr fun h => hxnJ ?_, rfl⟩
            exact Finset.mem_map.mpr ⟨⟨x, hxS⟩, h, rfl⟩
          · rintro ⟨y, hyJ, rfl⟩
            refine ⟨y.2, fun h => ?_⟩
            obtain ⟨z, hzJ, hz⟩ := Finset.mem_map.mp h
            exact (Finset.mem_compl.mp hyJ) (Subtype.ext hz ▸ hzJ)
        rw [hsdiff, Finset.prod_map]
        rfl
      have hdet :
          (MvPolynomial.C (σ := Fin n)
            (A.submatrix (fun j : ↥(e J).1 => (j : Fin n))
              (fun j : ↥(e J).1 => (j : Fin n))).det) =
          ((A.map (MvPolynomial.C (σ := Fin n))).submatrix (fun j : S => j.1) (fun j : S => j.1) |>.submatrix
            (fun j : J => (j : S)) (fun j : J => (j : S))).det := by
        rw [RingHom.map_det]
        let τ : J ≃ ↥(e J).1 :=
          { toFun := fun j => ⟨j.1.1, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
            invFun := fun j => ⟨⟨j.1, Finset.mem_powerset.mp (e J).2 j.2⟩, by
              obtain ⟨y, hy, hy'⟩ := Finset.mem_map.mp j.2
              have : (⟨j.1, Finset.mem_powerset.mp (e J).2 j.2⟩ : S) = y := Subtype.ext hy'.symm
              simpa [this] using hy⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Matrix.det_submatrix_equiv_self τ]
        rfl
      rw [map_mul, hcard, hX, hL, hdet]
      simp only [map_pow, map_neg, map_one]
      ring
    rw [hsum_factor]
    have hdet_eq :
        (∑ J : Finset S,
          (-1 : MvPolynomial (Fin n) R) ^ J.card * (∏ j ∈ J, MvPolynomial.X j.1) *
            ((A.map MvPolynomial.C).submatrix (fun j : S => j.1) (fun j : S => j.1) |>.submatrix
              (fun j : J => (j : S)) (fun j : J => (j : S))).det *
            (∏ i ∈ Jᶜ, L' i.1)) =
        (Matrix.diagonal (fun i : S => L' i.1) -
          Matrix.diagonal (fun i : S => MvPolynomial.X i.1) *
            (A.map MvPolynomial.C).submatrix (fun i : S => i.1) (fun j : S => j.1)).det := by
      rw [sub_eq_add_neg, det_diagonal_add]
      refine Finset.sum_congr rfl fun J _ => ?_
      have hsub : (-(Matrix.diagonal (fun i : S => MvPolynomial.X i.1) *
          (A.map MvPolynomial.C).submatrix (fun i : S => i.1) (fun j : S => j.1))).submatrix
          (fun j : J => (j : S)) (fun j : J => (j : S)) =
          Matrix.diagonal (fun j : J => -MvPolynomial.X j.1.1) *
            ((A.map MvPolynomial.C).submatrix (fun i : S => i.1) (fun j : S => j.1) |>.submatrix
              (fun j : J => (j : S)) (fun j : J => (j : S))) := by
        ext i j
        simp [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
      have hprod : (∏ j : J, -MvPolynomial.X j.1.1) =
          (-1 : MvPolynomial (Fin n) R) ^ J.card * ∏ j ∈ J, MvPolynomial.X j.1 := by
        rw [Finset.prod_coe_sort J (fun j => -MvPolynomial.X j.1), Finset.prod_neg]
      rw [hprod]
      ring
    rw [hdet_eq, det_diag_L_sub_diag_X_A_eq_zero A S hS, zero_mul]
    simp

/-- **MacMahon's Master Theorem (commutative ring form)**:
`det (1 - diagonal X * A.map C) * masterSeries A = 1` in `MvPowerSeries (Fin n) R`. -/
theorem det_mul_masterSeries {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    (1 - Matrix.diagonal (MvPowerSeries.X (R := R)) *
        A.map (MvPowerSeries.C (σ := Fin n) (R := R))).det * masterSeries A = 1 := by
  classical
  ext k
  rw [det_charDetMatrix_expansion, Finset.sum_mul, map_sum]
  have hterm : ∀ J : Finset (Fin n),
      MvPowerSeries.coeff k
        ((-1 : MvPowerSeries (Fin n) R) ^ J.card * (∏ j ∈ J, MvPowerSeries.X j) *
          MvPowerSeries.C (A.submatrix (fun j : J => (j : Fin n)) (fun j : J => (j : Fin n))).det *
          masterSeries A) =
      if J ⊆ k.support then
        (-1 : R) ^ J.card *
          (A.submatrix (fun j : J => (j : Fin n)) (fun j : J => (j : Fin n))).det *
          masterCoeff A (k - ∑ j ∈ J, Finsupp.single j 1)
      else 0 := by
    intro J
    have hrew : (-1 : MvPowerSeries (Fin n) R) ^ J.card * (∏ j ∈ J, MvPowerSeries.X j) *
        MvPowerSeries.C (A.submatrix (fun j : J => (j : Fin n)) (fun j : J => (j : Fin n))).det *
        masterSeries A =
        MvPowerSeries.C ((-1 : R) ^ J.card *
          (A.submatrix (fun j : J => (j : Fin n)) (fun j : J => (j : Fin n))).det) *
          ((∏ j ∈ J, MvPowerSeries.X j) * masterSeries A) := by
      simp only [map_mul, map_pow, map_neg, map_one]
      ring
    rw [hrew, MvPowerSeries.coeff_C_mul, coeff_prod_X_mul_mvPS]
    split_ifs
    · rfl
    · rw [mul_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun J : Finset (Fin n) => J ⊆ k.support)]
  have hzero_not : (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => ¬ J ⊆ k.support),
      if J ⊆ k.support then
        (-1 : R) ^ J.card *
          (A.submatrix (fun j : J => (j : Fin n)) (fun j : J => (j : Fin n))).det *
          masterCoeff A (k - ∑ j ∈ J, Finsupp.single j 1)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun J hJ => ?_
    simp [(Finset.mem_filter.mp hJ).2]
  rw [hzero_not, add_zero]
  have hfilt : Finset.univ.filter (fun J : Finset (Fin n) => J ⊆ k.support) = k.support.powerset := by
    ext J
    simp
  rw [hfilt]
  have hpos : (∑ J ∈ k.support.powerset,
      if J ⊆ k.support then
        (-1 : R) ^ J.card *
          (A.submatrix (fun j : J => (j : Fin n)) (fun j : J => (j : Fin n))).det *
          masterCoeff A (k - ∑ j ∈ J, Finsupp.single j 1)
      else 0) =
      ∑ J ∈ k.support.powerset,
        (-1 : R) ^ J.card *
          (A.submatrix (fun j : J => (j : Fin n)) (fun j : J => (j : Fin n))).det *
          masterCoeff A (k - ∑ j ∈ J, Finsupp.single j 1) := by
    refine Finset.sum_congr rfl fun J hJ => ?_
    simp [Finset.mem_powerset.mp hJ]
  rw [hpos, masterCoeff_recurrence, MvPowerSeries.coeff_one]

/-- `det (1 - diagonal X * A.map C)` is a unit in `MvPowerSeries (Fin n) R` for any `CommRing R`. -/
theorem isUnit_det_charDetMatrix {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    IsUnit (1 - Matrix.diagonal (MvPowerSeries.X (R := R)) *
      A.map (MvPowerSeries.C (σ := Fin n) (R := R))).det :=
  isUnit_iff_exists_inv.mpr ⟨masterSeries A, det_mul_masterSeries A⟩

/-- Over any `CommRing R`, `Ring.inverse (det (1 - diagonal X * A.map C)) = masterSeries A`. -/
theorem ringInverse_det_eq_masterSeries {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    Ring.inverse (1 - Matrix.diagonal (MvPowerSeries.X (R := R)) *
      A.map (MvPowerSeries.C (σ := Fin n) (R := R))).det = masterSeries A := by
  have hu := isUnit_det_charDetMatrix A
  calc Ring.inverse (1 - Matrix.diagonal (MvPowerSeries.X (R := R)) *
          A.map (MvPowerSeries.C (σ := Fin n) (R := R))).det
      = Ring.inverse _ * 1 := (mul_one _).symm
    _ = Ring.inverse _ * (_ * masterSeries A) := by rw [det_mul_masterSeries A]
    _ = (Ring.inverse _ * _) * masterSeries A := (mul_assoc _ _ _).symm
    _ = 1 * masterSeries A := by rw [Ring.inverse_mul_cancel _ hu]
    _ = masterSeries A := one_mul _

/-- **MacMahon's Master Theorem (power series equality over a field)**:
`(det (1 - diagonal X * A.map C))⁻¹ = masterSeries A`. -/
theorem macmahon_master_inv_eq {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    (1 - Matrix.diagonal (MvPowerSeries.X (R := K)) *
      A.map (MvPowerSeries.C (σ := Fin n) (R := K))).det⁻¹ = masterSeries A := by
  have hconst : MvPowerSeries.constantCoeff
      (1 - Matrix.diagonal (MvPowerSeries.X (R := K)) *
        A.map (MvPowerSeries.C (σ := Fin n) (R := K))).det ≠ 0 := by
    have hmap : MvPowerSeries.constantCoeff
        (1 - Matrix.diagonal (MvPowerSeries.X (R := K)) *
          A.map (MvPowerSeries.C (σ := Fin n) (R := K))).det = 1 := by
      rw [RingHom.map_det]
      have hmat : (MvPowerSeries.constantCoeff (σ := Fin n) (R := K)).mapMatrix
          (1 - Matrix.diagonal (MvPowerSeries.X (R := K)) *
            A.map (MvPowerSeries.C (σ := Fin n) (R := K))) = 1 := by
        ext i j
        simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply,
          apply_ite (MvPowerSeries.constantCoeff (σ := Fin n) (R := K))]
      rw [hmat, Matrix.det_one]
    rw [hmap]
    exact one_ne_zero
  exact (MvPowerSeries.inv_eq_iff_mul_eq_one hconst).mpr
    (by rw [mul_comm, det_mul_masterSeries A])

/-- **MacMahon's Master Theorem**:
Over any field `K`, for any matrix `A : Matrix (Fin n) (Fin n) K` and exponent `k : Fin n →₀ ℕ`,
the coefficient of `x^k` in `1 / det (1 - diagonal x * A)` equals the coefficient of `x^k` in
`∏ i, (∑ j, A i j * x j) ^ k i`. -/
theorem macmahon_master {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (k : Fin n →₀ ℕ) :
    MvPowerSeries.coeff k
      (1 - Matrix.diagonal (MvPowerSeries.X (R := K)) *
        A.map (MvPowerSeries.C (σ := Fin n) (R := K))).det⁻¹ =
      (∏ i : Fin n, (∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ k i).coeff k := by
  rw [macmahon_master_inv_eq A]
  rfl

/-- **MacMahon's Master Theorem (over `ℂ`)**:
For any complex matrix `A : Matrix (Fin n) (Fin n) ℂ` and exponent `k : Fin n →₀ ℕ`,
the coefficient of `x^k` in `1 / det (1 - diagonal x * A)` equals the coefficient of `x^k` in
`∏ i, (∑ j, A i j * x j) ^ k i`. -/
theorem macmahon_master_complex {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n →₀ ℕ) :
    MvPowerSeries.coeff k
      (1 - Matrix.diagonal (MvPowerSeries.X (R := ℂ)) *
        A.map (MvPowerSeries.C (σ := Fin n) (R := ℂ))).det⁻¹ =
      (∏ i : Fin n, (∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ k i).coeff k :=
  macmahon_master A k

end

end MacMahonMaster
