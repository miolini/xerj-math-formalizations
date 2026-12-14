/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib

@[expose] public section

/-!
# Bott Periodicity for Clifford Algebras (Atiyah-Bott-Shapiro)

This file formalizes algebraic Bott periodicity for real and complex Clifford algebras:

* `sigForm`: The standard diagonal quadratic form of signature `(p, q)` on
  `(Fin p ⊕ Fin q) → R`: `Q(x) = ∑ i, x (inl i)^2 - ∑ j, x (inr j)^2`.
* `cliffordAddOneOne`: The fundamental `(1, 1)`-periodicity
  `Cl(R, p + 1, q + 1) ≃ₐ[R] Matrix (Fin 2) (Fin 2) (Cl(R, p, q))`
  for any commutative ring `R` in which `2` is invertible.
* `cliffordSwapFour`: The fundamental `(4, 0) ↔ (0, 4)` periodicity
  `Cl(R, p, q + 4) ≃ₐ[R] Cl(R, p + 4, q)` via the volume element `ω = e₀ e₁ e₂ e₃`.
* `complexBottPeriodicity`: Complex mod-2 Bott periodicity
  `Cl(ℂ, n + 2, 0) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) (Cl(ℂ, n, 0))`.
* `realBottPeriodicity`: Real mod-8 Bott periodicity
  `Cl(ℝ, n + 8, 0) ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) (Cl(ℝ, n, 0))`.
-/

namespace BottPeriodicityClifford

open Matrix

section SigForm

variable (R : Type*) [CommRing R]

/-- The standard diagonal quadratic form of signature `(p, q)` on `(Fin p ⊕ Fin q) → R`. -/
noncomputable def sigForm (p q : ℕ) : QuadraticForm R ((Fin p ⊕ Fin q) → R) :=
  QuadraticMap.weightedSumSquares R
    (Sum.elim (fun _ : Fin p => (1 : R)) (fun _ : Fin q => (-1 : R)))

@[simp]
lemma sigForm_apply (p q : ℕ) (x : (Fin p ⊕ Fin q) → R) :
    sigForm R p q x =
      ∑ i : Fin p, x (Sum.inl i) * x (Sum.inl i) -
      ∑ j : Fin q, x (Sum.inr j) * x (Sum.inr j) := by
  simp [sigForm, QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type,
    sub_eq_add_neg, Finset.sum_neg_distrib]

lemma sigForm_single_inl (p q : ℕ) (i : Fin p) :
    sigForm R p q (Pi.single (Sum.inl i) 1) = 1 := by
  simp [sigForm_apply, Pi.single_apply]

lemma sigForm_single_inr (p q : ℕ) (j : Fin q) :
    sigForm R p q (Pi.single (Sum.inr j) 1) = -1 := by
  simp [sigForm_apply, Pi.single_apply]

/-- Abbreviation for the Clifford algebra of signature `(p, q)` over `R`. -/
abbrev Cl (p q : ℕ) := CliffordAlgebra (sigForm R p q)

end SigForm

section ParityInvolution

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M}

/-- The canonical parity involution `α : CliffordAlgebra Q →ₐ[R] CliffordAlgebra Q` sending
`ι Q v ↦ - ι Q v`. -/
noncomputable def parityInvolution (Q : QuadraticForm R M) :
    CliffordAlgebra Q →ₐ[R] CliffordAlgebra Q :=
  CliffordAlgebra.lift Q ⟨-CliffordAlgebra.ι Q, fun m => by
    simp [CliffordAlgebra.ι_sq_scalar]⟩

@[simp]
lemma parityInvolution_ι (Q : QuadraticForm R M) (m : M) :
    parityInvolution Q (CliffordAlgebra.ι Q m) = -CliffordAlgebra.ι Q m := by
  simp [parityInvolution]

@[simp]
lemma parityInvolution_comp_parityInvolution (Q : QuadraticForm R M) (x : CliffordAlgebra Q) :
    parityInvolution Q (parityInvolution Q x) = x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

end ParityInvolution

section FundamentalOneOne

variable (R : Type*) [CommRing R]

def extVec (p q : ℕ) : ((Fin p ⊕ Fin q) → R) →ₗ[R]
    ((Fin (p + 1) ⊕ Fin (q + 1)) → R) where
  toFun v := Sum.elim (Fin.snoc (fun i => v (Sum.inl i)) 0)
    (Fin.snoc (fun j => v (Sum.inr j)) 0)
  map_add' u v := by
    ext a
    rcases a with i | j
    · refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  map_smul' c v := by
    ext a
    rcases a with i | j
    · refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp

@[simp]
private lemma extVec_inl_castSucc (p q : ℕ) (v : (Fin p ⊕ Fin q) → R) (i : Fin p) :
    extVec R p q v (Sum.inl i.castSucc) = v (Sum.inl i) := by
  simp [extVec]

@[simp]
private lemma extVec_inl_last (p q : ℕ) (v : (Fin p ⊕ Fin q) → R) :
    extVec R p q v (Sum.inl (Fin.last p)) = 0 := by
  simp [extVec]

@[simp]
private lemma extVec_inr_castSucc (p q : ℕ) (v : (Fin p ⊕ Fin q) → R) (j : Fin q) :
    extVec R p q v (Sum.inr j.castSucc) = v (Sum.inr j) := by
  simp [extVec]

@[simp]
private lemma extVec_inr_last (p q : ℕ) (v : (Fin p ⊕ Fin q) → R) :
    extVec R p q v (Sum.inr (Fin.last q)) = 0 := by
  simp [extVec]

private lemma sigForm_extVec (p q : ℕ) (v : (Fin p ⊕ Fin q) → R) :
    sigForm R (p + 1) (q + 1) (extVec R p q v) = sigForm R p q v := by
  simp [sigForm_apply, Fin.sum_univ_castSucc]

def projVec (p q : ℕ) : ((Fin (p + 1) ⊕ Fin (q + 1)) → R) →ₗ[R]
    ((Fin p ⊕ Fin q) → R) where
  toFun x := Sum.elim (fun i => x (Sum.inl i.castSucc)) (fun j => x (Sum.inr j.castSucc))
  map_add' _ _ := by ext a; rcases a with i | j <;> rfl
  map_smul' _ _ := by ext a; rcases a with i | j <;> rfl

private lemma sigForm_split (p q : ℕ) (x : (Fin (p + 1) ⊕ Fin (q + 1)) → R) :
    sigForm R (p + 1) (q + 1) x =
      sigForm R p q (projVec R p q x) +
        x (Sum.inl (Fin.last p)) * x (Sum.inl (Fin.last p)) -
        x (Sum.inr (Fin.last q)) * x (Sum.inr (Fin.last q)) := by
  simp [sigForm_apply, projVec, Fin.sum_univ_castSucc]
  ring

noncomputable def cliffordAddOneOneTo (p q : ℕ) :
    Cl R (p + 1) (q + 1) →ₐ[R] Matrix (Fin 2) (Fin 2) (Cl R p q) :=
  CliffordAlgebra.lift (sigForm R (p + 1) (q + 1))
    ⟨{ toFun := fun x =>
        !![CliffordAlgebra.ι (sigForm R p q) (projVec R p q x),
           algebraMap R (Cl R p q) (x (Sum.inl (Fin.last p)) - x (Sum.inr (Fin.last q)));
           algebraMap R (Cl R p q) (x (Sum.inl (Fin.last p)) + x (Sum.inr (Fin.last q))),
           -CliffordAlgebra.ι (sigForm R p q) (projVec R p q x)]
       map_add' := fun x y => by
         ext i j
         fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply, map_add] <;> abel
       map_smul' := fun c x => by
         have hc : ∀ a : R, c • algebraMap R (Cl R p q) a = algebraMap R (Cl R p q) (c * a) :=
           fun a => by rw [Algebra.smul_def, ← map_mul]
         ext i j
         fin_cases i <;> fin_cases j <;>
           simp [Matrix.of_apply, map_smul, smul_sub, smul_add, smul_neg, hc] },
     fun x => by
       ext i j
       simp only [LinearMap.coe_mk, AddHom.coe_mk]
       have h_sq := CliffordAlgebra.ι_sq_scalar (sigForm R p q) (projVec R p q x)
       have h_split := sigForm_split R p q x
       fin_cases i <;> fin_cases j <;>
         simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.algebraMap_matrix_apply,
           Fin.zero_eta, Fin.mk_one]
       · rw [h_sq, ← map_mul, ← map_add]
         congr 1
         rw [h_split]
         ring
       · rw [← Algebra.commutes]
         simp [mul_neg]
       · rw [← Algebra.commutes]
         simp [mul_neg]
       · rw [mul_neg, neg_mul, neg_neg, h_sq, ← map_mul, ← map_add]
         congr 1
         rw [h_split]
         ring⟩

noncomputable def embedCl (p q : ℕ) : Cl R p q →ₐ[R] Cl R (p + 1) (q + 1) :=
  CliffordAlgebra.lift (sigForm R p q)
    ⟨(CliffordAlgebra.ι (sigForm R (p + 1) (q + 1))).comp (extVec R p q),
     fun v => by
       simp only [LinearMap.coe_comp, Function.comp_apply, CliffordAlgebra.ι_sq_scalar,
         sigForm_extVec]⟩

private lemma cliffordAddOneOneTo_embedCl (p q : ℕ) (x : Cl R p q) :
    cliffordAddOneOneTo R p q (embedCl R p q x) =
      !![x, 0; 0, parityInvolution (sigForm R p q) x] := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.algebraMap_matrix_apply, AlgHom.commutes]
  | ι v =>
    ext i j
    have hproj : projVec R p q (extVec R p q v) = v := by
      ext a; rcases a with k | k <;> simp [projVec, extVec]
    fin_cases i <;> fin_cases j <;>
      simp [embedCl, cliffordAddOneOneTo, hproj, parityInvolution_ι]
  | mul a b ha hb =>
    rw [map_mul, map_mul, ha, hb]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private lemma clifford_anticomm {M : Type*} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (u v : M) (h : Q (u + v) = Q u + Q v) :
    CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v +
      CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u = 0 := by
  have h1 := CliffordAlgebra.ι_sq_scalar Q (u + v)
  rw [map_add, add_mul, mul_add, mul_add, h, map_add] at h1
  have h2 : CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v +
      CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u =
      ((CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q u +
        CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v) +
       (CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u +
        CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q v)) -
      (algebraMap R (CliffordAlgebra Q) (Q u) +
        algebraMap R (CliffordAlgebra Q) (Q v)) := by
    rw [CliffordAlgebra.ι_sq_scalar, CliffordAlgebra.ι_sq_scalar]
    abel
  rw [h2, h1, sub_self]

private lemma neg_swap {A : Type*} [AddGroup A] {a b : A} (h : a = -b) : b = -a := by
  rw [← neg_neg b, ← h]

section InvertibleTwo

variable [Invertible (2 : R)]

noncomputable def ePlus (p q : ℕ) : Cl R (p + 1) (q + 1) :=
  CliffordAlgebra.ι (sigForm R (p + 1) (q + 1)) (Pi.single (Sum.inl (Fin.last p)) 1)

noncomputable def eMinus (p q : ℕ) : Cl R (p + 1) (q + 1) :=
  CliffordAlgebra.ι (sigForm R (p + 1) (q + 1)) (Pi.single (Sum.inr (Fin.last q)) 1)

omit [Invertible (2 : R)] in
private lemma ePlus_sq (p q : ℕ) : ePlus R p q * ePlus R p q = 1 := by
  rw [ePlus, CliffordAlgebra.ι_sq_scalar, sigForm_single_inl, map_one]

omit [Invertible (2 : R)] in
private lemma eMinus_sq (p q : ℕ) : eMinus R p q * eMinus R p q = -1 := by
  rw [eMinus, CliffordAlgebra.ι_sq_scalar, sigForm_single_inr, map_neg, map_one]

omit [Invertible (2 : R)] in
private lemma ePlus_eMinus_anticomm (p q : ℕ) :
    ePlus R p q * eMinus R p q + eMinus R p q * ePlus R p q = 0 := by
  apply clifford_anticomm
  simp [sigForm_apply, Pi.single_apply]

omit [Invertible (2 : R)] in
private lemma ePlus_anticomm_extVec (p q : ℕ) (v : (Fin p ⊕ Fin q) → R) :
    ePlus R p q * CliffordAlgebra.ι (sigForm R (p + 1) (q + 1)) (extVec R p q v) +
      CliffordAlgebra.ι (sigForm R (p + 1) (q + 1)) (extVec R p q v) * ePlus R p q = 0 := by
  apply clifford_anticomm
  simp [sigForm_apply, Pi.single_apply, Fin.sum_univ_castSucc]
  ring

omit [Invertible (2 : R)] in
private lemma eMinus_anticomm_extVec (p q : ℕ) (v : (Fin p ⊕ Fin q) → R) :
    eMinus R p q * CliffordAlgebra.ι (sigForm R (p + 1) (q + 1)) (extVec R p q v) +
      CliffordAlgebra.ι (sigForm R (p + 1) (q + 1)) (extVec R p q v) * eMinus R p q = 0 := by
  apply clifford_anticomm
  simp [sigForm_apply, Pi.single_apply, Fin.sum_univ_castSucc]
  ring

omit [Invertible (2 : R)] in
private lemma ePlus_mul_embedCl (p q : ℕ) (x : Cl R p q) :
    ePlus R p q * embedCl R p q x = embedCl R p q (parityInvolution (sigForm R p q) x) * ePlus R p q := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι v =>
    simp only [embedCl, CliffordAlgebra.lift_ι_apply, LinearMap.coe_comp, Function.comp_apply,
      parityInvolution_ι, map_neg, neg_mul]
    exact eq_neg_of_add_eq_zero_left (ePlus_anticomm_extVec R p q v)
  | mul a b ha hb =>
    simp only [map_mul, ← mul_assoc, ha]
    simp only [mul_assoc, hb]
  | add a b ha hb =>
    simp only [map_add, mul_add, add_mul, ha, hb]

omit [Invertible (2 : R)] in
private lemma eMinus_mul_embedCl (p q : ℕ) (x : Cl R p q) :
    eMinus R p q * embedCl R p q x = embedCl R p q (parityInvolution (sigForm R p q) x) * eMinus R p q := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι v =>
    simp only [embedCl, CliffordAlgebra.lift_ι_apply, LinearMap.coe_comp, Function.comp_apply,
      parityInvolution_ι, map_neg, neg_mul]
    exact eq_neg_of_add_eq_zero_left (eMinus_anticomm_extVec R p q v)
  | mul a b ha hb =>
    simp only [map_mul, ← mul_assoc, ha]
    simp only [mul_assoc, hb]
  | add a b ha hb =>
    simp only [map_add, mul_add, add_mul, ha, hb]

noncomputable def pPlus (p q : ℕ) : Cl R (p + 1) (q + 1) :=
  ⅟(2 : R) • (1 + ePlus R p q * eMinus R p q)

noncomputable def pMinus (p q : ℕ) : Cl R (p + 1) (q + 1) :=
  ⅟(2 : R) • (1 - ePlus R p q * eMinus R p q)

omit [Invertible (2 : R)] in
private lemma ePlus_eMinus_sq (p q : ℕ) :
    (ePlus R p q * eMinus R p q) * (ePlus R p q * eMinus R p q) = 1 := by
  have h_anti := eq_neg_of_add_eq_zero_right (ePlus_eMinus_anticomm R p q)
  calc (ePlus R p q * eMinus R p q) * (ePlus R p q * eMinus R p q)
      = ePlus R p q * (eMinus R p q * ePlus R p q) * eMinus R p q := by simp only [mul_assoc]
    _ = ePlus R p q * (- (ePlus R p q * eMinus R p q)) * eMinus R p q := by rw [← h_anti]
    _ = - ((ePlus R p q * ePlus R p q) * (eMinus R p q * eMinus R p q)) := by
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = 1 := by rw [ePlus_sq, eMinus_sq]; simp

private lemma pPlus_comm_embedCl (p q : ℕ) (x : Cl R p q) :
    pPlus R p q * embedCl R p q x = embedCl R p q x * pPlus R p q := by
  simp only [pPlus, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, add_mul, mul_add]
  congr 2
  rw [mul_assoc, eMinus_mul_embedCl, ← mul_assoc, ePlus_mul_embedCl,
    parityInvolution_comp_parityInvolution, mul_assoc]

private lemma pMinus_comm_embedCl (p q : ℕ) (x : Cl R p q) :
    pMinus R p q * embedCl R p q x = embedCl R p q x * pMinus R p q := by
  simp only [pMinus, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_mul, mul_sub]
  congr 2
  rw [mul_assoc, eMinus_mul_embedCl, ← mul_assoc, ePlus_mul_embedCl,
    parityInvolution_comp_parityInvolution, mul_assoc]

private lemma pPlus_mul_pPlus (p q : ℕ) : pPlus R p q * pPlus R p q = pPlus R p q := by
  simp only [pPlus, smul_mul_assoc, mul_smul_comm]
  have h1 : (1 + ePlus R p q * eMinus R p q) * (1 + ePlus R p q * eMinus R p q) =
      (2 : R) • (1 + ePlus R p q * eMinus R p q) := by
    simp only [add_mul, mul_add, one_mul, mul_one, ePlus_eMinus_sq,
      ← one_add_one_eq_two, add_smul, one_smul]
    abel
  rw [h1, smul_smul, smul_smul, mul_assoc, invOf_mul_self, mul_one]

private lemma pMinus_mul_pMinus (p q : ℕ) : pMinus R p q * pMinus R p q = pMinus R p q := by
  simp only [pMinus, smul_mul_assoc, mul_smul_comm]
  have h1 : (1 - ePlus R p q * eMinus R p q) * (1 - ePlus R p q * eMinus R p q) =
      (2 : R) • (1 - ePlus R p q * eMinus R p q) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, ePlus_eMinus_sq,
      ← one_add_one_eq_two, add_smul, one_smul]
    abel
  rw [h1, smul_smul, smul_smul, mul_assoc, invOf_mul_self, mul_one]

private lemma pPlus_mul_pMinus (p q : ℕ) : pPlus R p q * pMinus R p q = 0 := by
  simp only [pPlus, pMinus, smul_mul_assoc, mul_smul_comm]
  have h1 : (1 + ePlus R p q * eMinus R p q) * (1 - ePlus R p q * eMinus R p q) = 0 := by
    simp only [add_mul, mul_sub, one_mul, mul_one, ePlus_eMinus_sq]
    abel
  rw [h1, smul_zero, smul_zero]

private lemma pMinus_mul_pPlus (p q : ℕ) : pMinus R p q * pPlus R p q = 0 := by
  simp only [pPlus, pMinus, smul_mul_assoc, mul_smul_comm]
  have h1 : (1 - ePlus R p q * eMinus R p q) * (1 + ePlus R p q * eMinus R p q) = 0 := by
    simp only [sub_mul, mul_add, one_mul, mul_one, ePlus_eMinus_sq]
    abel
  rw [h1, smul_zero, smul_zero]

private lemma pPlus_add_pMinus (p q : ℕ) : pPlus R p q + pMinus R p q = 1 := by
  simp only [pPlus, pMinus, ← smul_add]
  have h1 : (1 + ePlus R p q * eMinus R p q) + (1 - ePlus R p q * eMinus R p q) = (2 : R) • 1 := by
    rw [← one_add_one_eq_two, add_smul, one_smul]
    abel
  rw [h1, smul_smul, invOf_mul_self, one_smul]

private lemma pPlus_mul_ePlus (p q : ℕ) : pPlus R p q * ePlus R p q = ePlus R p q * pMinus R p q := by
  simp only [pPlus, pMinus, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, one_mul, mul_one]
  congr 2
  have h_anti := eq_neg_of_add_eq_zero_right (ePlus_eMinus_anticomm R p q)
  rw [mul_assoc, h_anti, mul_neg, ← sub_eq_add_neg]

private lemma pMinus_mul_ePlus (p q : ℕ) : pMinus R p q * ePlus R p q = ePlus R p q * pPlus R p q := by
  simp only [pPlus, pMinus, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, one_mul, mul_one]
  congr 2
  have h_anti := eq_neg_of_add_eq_zero_right (ePlus_eMinus_anticomm R p q)
  rw [mul_assoc, h_anti, mul_neg, sub_neg_eq_add]

noncomputable def cliffordAddOneOneInv (p q : ℕ) :
    Matrix (Fin 2) (Fin 2) (Cl R p q) →ₐ[R] Cl R (p + 1) (q + 1) where
  toFun M :=
    embedCl R p q (M 0 0) * pPlus R p q +
    embedCl R p q (M 0 1) * (pPlus R p q * ePlus R p q) +
    embedCl R p q (parityInvolution (sigForm R p q) (M 1 0)) * (pMinus R p q * ePlus R p q) +
    embedCl R p q (parityInvolution (sigForm R p q) (M 1 1)) * pMinus R p q
  map_one' := by
    simp [pPlus_add_pMinus]
  map_mul' M N := by
    have h01_sq : (pPlus R p q * ePlus R p q) * (pPlus R p q * ePlus R p q) = 0 := by
      calc (pPlus R p q * ePlus R p q) * (pPlus R p q * ePlus R p q)
          = (pPlus R p q * ePlus R p q) * (ePlus R p q * pMinus R p q) := by rw [pPlus_mul_ePlus]
        _ = (pPlus R p q * (ePlus R p q * ePlus R p q)) * pMinus R p q := by simp only [mul_assoc]
        _ = 0 := by rw [ePlus_sq, mul_one, pPlus_mul_pMinus]
    have h10_sq : (pMinus R p q * ePlus R p q) * (pMinus R p q * ePlus R p q) = 0 := by
      calc (pMinus R p q * ePlus R p q) * (pMinus R p q * ePlus R p q)
          = (pMinus R p q * ePlus R p q) * (ePlus R p q * pPlus R p q) := by rw [pMinus_mul_ePlus]
        _ = (pMinus R p q * (ePlus R p q * ePlus R p q)) * pPlus R p q := by simp only [mul_assoc]
        _ = 0 := by rw [ePlus_sq, mul_one, pMinus_mul_pPlus]
    have h01_10 : (pPlus R p q * ePlus R p q) * (pMinus R p q * ePlus R p q) = pPlus R p q := by
      rw [← mul_assoc (pPlus R p q * ePlus R p q), mul_assoc (pPlus R p q) (ePlus R p q),
        ← pPlus_mul_ePlus, ← mul_assoc (pPlus R p q), pPlus_mul_pPlus, mul_assoc, ePlus_sq, mul_one]
    have h10_01 : (pMinus R p q * ePlus R p q) * (pPlus R p q * ePlus R p q) = pMinus R p q := by
      rw [← mul_assoc (pMinus R p q * ePlus R p q), mul_assoc (pMinus R p q) (ePlus R p q),
        ← pMinus_mul_ePlus, ← mul_assoc (pMinus R p q), pMinus_mul_pMinus, mul_assoc, ePlus_sq, mul_one]
    have h_α : ∀ b : Cl R p q,
        (pPlus R p q * ePlus R p q) * embedCl R p q (parityInvolution (sigForm R p q) b) =
        embedCl R p q b * (pPlus R p q * ePlus R p q) := by
      intro b
      rw [mul_assoc, ePlus_mul_embedCl, parityInvolution_comp_parityInvolution, ← mul_assoc,
        pPlus_comm_embedCl, mul_assoc]
    have h_α' : ∀ b : Cl R p q,
        (pMinus R p q * ePlus R p q) * embedCl R p q b =
        embedCl R p q (parityInvolution (sigForm R p q) b) * (pMinus R p q * ePlus R p q) := by
      intro b
      rw [mul_assoc, ePlus_mul_embedCl, ← mul_assoc, pMinus_comm_embedCl, mul_assoc]
    have h_e01_pPlus : (pPlus R p q * ePlus R p q) * pPlus R p q = 0 := by
      rw [mul_assoc (pPlus R p q) (ePlus R p q) (pPlus R p q), ← pMinus_mul_ePlus,
        ← mul_assoc, pPlus_mul_pMinus, zero_mul]
    have h_e10_pMinus : (pMinus R p q * ePlus R p q) * pMinus R p q = 0 := by
      rw [mul_assoc (pMinus R p q) (ePlus R p q) (pMinus R p q), ← pPlus_mul_ePlus,
        ← mul_assoc, pMinus_mul_pPlus, zero_mul]
    have h_pPlus_e10 : pPlus R p q * (pMinus R p q * ePlus R p q) = 0 := by
      rw [← mul_assoc, pPlus_mul_pMinus, zero_mul]
    have h_pMinus_e01 : pMinus R p q * (pPlus R p q * ePlus R p q) = 0 := by
      rw [← mul_assoc, pMinus_mul_pPlus, zero_mul]
    have h_e01_pMinus : (pPlus R p q * ePlus R p q) * pMinus R p q = pPlus R p q * ePlus R p q := by
      rw [mul_assoc (pPlus R p q) (ePlus R p q) (pMinus R p q), ← pPlus_mul_ePlus,
        ← mul_assoc, pPlus_mul_pPlus]
    have h_e10_pPlus : (pMinus R p q * ePlus R p q) * pPlus R p q = pMinus R p q * ePlus R p q := by
      rw [mul_assoc (pMinus R p q) (ePlus R p q) (pPlus R p q), ← pMinus_mul_ePlus,
        ← mul_assoc, pMinus_mul_pMinus]
    have h_pPlus_e01 : pPlus R p q * (pPlus R p q * ePlus R p q) = pPlus R p q * ePlus R p q := by
      rw [← mul_assoc, pPlus_mul_pPlus]
    have h_pMinus_e10 : pMinus R p q * (pMinus R p q * ePlus R p q) = pMinus R p q * ePlus R p q := by
      rw [← mul_assoc, pMinus_mul_pMinus]
    have h_e01_comm : ∀ b : Cl R p q,
        (pPlus R p q * ePlus R p q) * embedCl R p q b =
        embedCl R p q (parityInvolution (sigForm R p q) b) * (pPlus R p q * ePlus R p q) := by
      intro b
      rw [mul_assoc, ePlus_mul_embedCl, ← mul_assoc, pPlus_comm_embedCl, mul_assoc]
    have h_e10_comm : ∀ b : Cl R p q,
        (pMinus R p q * ePlus R p q) * embedCl R p q (parityInvolution (sigForm R p q) b) =
        embedCl R p q b * (pMinus R p q * ePlus R p q) := by
      intro b
      rw [mul_assoc, ePlus_mul_embedCl, parityInvolution_comp_parityInvolution, ← mul_assoc,
        pMinus_comm_embedCl, mul_assoc]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, map_add, map_mul, add_mul,
      mul_add]
    have move_pPlus : ∀ x y : Cl R p q,
        (embedCl R p q x * pPlus R p q) * (embedCl R p q y * pPlus R p q) =
        embedCl R p q (x * y) * pPlus R p q := fun x y => by
      rw [mul_assoc, ← mul_assoc (pPlus R p q), pPlus_comm_embedCl, mul_assoc,
        pPlus_mul_pPlus, ← mul_assoc, map_mul]
    have move_00_01 : ∀ x y : Cl R p q,
        (embedCl R p q x * pPlus R p q) * (embedCl R p q y * (pPlus R p q * ePlus R p q)) =
        embedCl R p q (x * y) * (pPlus R p q * ePlus R p q) := fun x y => by
      rw [mul_assoc, ← mul_assoc (pPlus R p q), pPlus_comm_embedCl, mul_assoc,
        h_pPlus_e01, ← mul_assoc, map_mul]
    have move_00_10 : ∀ x y : Cl R p q,
        (embedCl R p q x * pPlus R p q) * (embedCl R p q y * (pMinus R p q * ePlus R p q)) = 0 := fun x y => by
      rw [mul_assoc, ← mul_assoc (pPlus R p q), pPlus_comm_embedCl, mul_assoc,
        h_pPlus_e10, mul_zero, mul_zero]
    have move_00_11 : ∀ x y : Cl R p q,
        (embedCl R p q x * pPlus R p q) * (embedCl R p q y * pMinus R p q) = 0 := fun x y => by
      rw [mul_assoc, ← mul_assoc (pPlus R p q), pPlus_comm_embedCl, mul_assoc,
        pPlus_mul_pMinus, mul_zero, mul_zero]
    have move_01_00 : ∀ x y : Cl R p q,
        (embedCl R p q x * (pPlus R p q * ePlus R p q)) * (embedCl R p q y * pPlus R p q) = 0 := fun x y => by
      rw [mul_assoc, ← mul_assoc (pPlus R p q * ePlus R p q), h_e01_comm, mul_assoc,
        h_e01_pPlus, mul_zero, mul_zero]
    have move_01_01 : ∀ x y : Cl R p q,
        (embedCl R p q x * (pPlus R p q * ePlus R p q)) * (embedCl R p q y * (pPlus R p q * ePlus R p q)) = 0 := fun x y => by
      rw [mul_assoc, ← mul_assoc (pPlus R p q * ePlus R p q), h_e01_comm, mul_assoc,
        h01_sq, mul_zero, mul_zero]
    have move_01_10 : ∀ x y : Cl R p q,
        (embedCl R p q x * (pPlus R p q * ePlus R p q)) *
          (embedCl R p q (parityInvolution (sigForm R p q) y) * (pMinus R p q * ePlus R p q)) =
        embedCl R p q (x * y) * pPlus R p q := fun x y => by
      rw [mul_assoc, ← mul_assoc (pPlus R p q * ePlus R p q), h_α, mul_assoc,
        h01_10, ← mul_assoc, map_mul]
    have move_01_11 : ∀ x y : Cl R p q,
        (embedCl R p q x * (pPlus R p q * ePlus R p q)) *
          (embedCl R p q (parityInvolution (sigForm R p q) y) * pMinus R p q) =
        embedCl R p q (x * y) * (pPlus R p q * ePlus R p q) := fun x y => by
      rw [mul_assoc, ← mul_assoc (pPlus R p q * ePlus R p q), h_α, mul_assoc,
        h_e01_pMinus, ← mul_assoc, map_mul]
    have move_10_00 : ∀ x y : Cl R p q,
        (embedCl R p q (parityInvolution (sigForm R p q) x) * (pMinus R p q * ePlus R p q)) *
          (embedCl R p q y * pPlus R p q) =
        embedCl R p q (parityInvolution (sigForm R p q) (x * y)) * (pMinus R p q * ePlus R p q) := fun x y => by
      rw [mul_assoc, ← mul_assoc (pMinus R p q * ePlus R p q), h_α', mul_assoc,
        h_e10_pPlus, ← mul_assoc, map_mul, map_mul]
    have move_10_01 : ∀ x y : Cl R p q,
        (embedCl R p q (parityInvolution (sigForm R p q) x) * (pMinus R p q * ePlus R p q)) *
          (embedCl R p q y * (pPlus R p q * ePlus R p q)) =
        embedCl R p q (parityInvolution (sigForm R p q) (x * y)) * pMinus R p q := fun x y => by
      rw [mul_assoc, ← mul_assoc (pMinus R p q * ePlus R p q), h_α', mul_assoc,
        h10_01, ← mul_assoc, map_mul, map_mul]
    have move_10_10 : ∀ x y : Cl R p q,
        (embedCl R p q x * (pMinus R p q * ePlus R p q)) * (embedCl R p q y * (pMinus R p q * ePlus R p q)) = 0 := fun x y => by
      rw [mul_assoc, ← mul_assoc (pMinus R p q * ePlus R p q), h_α', mul_assoc,
        h10_sq, mul_zero, mul_zero]
    have move_10_11 : ∀ x y : Cl R p q,
        (embedCl R p q x * (pMinus R p q * ePlus R p q)) * (embedCl R p q y * pMinus R p q) = 0 := fun x y => by
      rw [mul_assoc, ← mul_assoc (pMinus R p q * ePlus R p q), h_α', mul_assoc,
        h_e10_pMinus, mul_zero, mul_zero]
    have move_11_00 : ∀ x y : Cl R p q,
        (embedCl R p q x * pMinus R p q) * (embedCl R p q y * pPlus R p q) = 0 := fun x y => by
      rw [mul_assoc, ← mul_assoc (pMinus R p q), pMinus_comm_embedCl, mul_assoc,
        pMinus_mul_pPlus, mul_zero, mul_zero]
    have move_11_01 : ∀ x y : Cl R p q,
        (embedCl R p q x * pMinus R p q) * (embedCl R p q y * (pPlus R p q * ePlus R p q)) = 0 := fun x y => by
      rw [mul_assoc, ← mul_assoc (pMinus R p q), pMinus_comm_embedCl, mul_assoc,
        h_pMinus_e01, mul_zero, mul_zero]
    have move_11_10 : ∀ x y : Cl R p q,
        (embedCl R p q (parityInvolution (sigForm R p q) x) * pMinus R p q) *
          (embedCl R p q (parityInvolution (sigForm R p q) y) * (pMinus R p q * ePlus R p q)) =
        embedCl R p q (parityInvolution (sigForm R p q) (x * y)) * (pMinus R p q * ePlus R p q) := fun x y => by
      rw [mul_assoc, ← mul_assoc (pMinus R p q), pMinus_comm_embedCl, mul_assoc,
        h_pMinus_e10, ← mul_assoc, map_mul, map_mul]
    have move_11_11 : ∀ x y : Cl R p q,
        (embedCl R p q (parityInvolution (sigForm R p q) x) * pMinus R p q) *
          (embedCl R p q (parityInvolution (sigForm R p q) y) * pMinus R p q) =
        embedCl R p q (parityInvolution (sigForm R p q) (x * y)) * pMinus R p q := fun x y => by
      rw [mul_assoc, ← mul_assoc (pMinus R p q), pMinus_comm_embedCl, mul_assoc,
        pMinus_mul_pMinus, ← mul_assoc, map_mul, map_mul]
    simp only [move_pPlus, move_00_01, move_00_10, move_00_11,
        move_01_00, move_01_01, move_01_10, move_01_11,
        move_10_00, move_10_01, move_10_10, move_10_11,
        move_11_00, move_11_01, move_11_10, move_11_11,
        map_mul, add_zero, zero_add]
    abel
  map_zero' := by simp
  map_add' M N := by
    simp only [Matrix.add_apply, map_add, add_mul]
    abel
  commutes' r := by
    simp [Matrix.algebraMap_matrix_apply, AlgHom.commutes]
    rw [← mul_add, pPlus_add_pMinus, mul_one]

/-- **Fundamental `(1, 1)`-periodicity of Clifford algebras**:
`Cl(R, p + 1, q + 1) ≃ₐ[R] Matrix (Fin 2) (Fin 2) (Cl(R, p, q))` whenever `2` is invertible in `R`. -/
noncomputable def cliffordAddOneOne (p q : ℕ) :
    Cl R (p + 1) (q + 1) ≃ₐ[R] Matrix (Fin 2) (Fin 2) (Cl R p q) :=
  AlgEquiv.ofAlgHom (cliffordAddOneOneTo R p q) (cliffordAddOneOneInv R p q)
    (by
      ext M i j
      have h_eP : cliffordAddOneOneTo R p q (ePlus R p q) = !![0, 1; 1, 0] := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [ePlus, cliffordAddOneOneTo, projVec,
            show (fun _ : Fin p ⊕ Fin q => (0 : R)) = 0 from rfl]
      have h_eM : cliffordAddOneOneTo R p q (eMinus R p q) = !![0, -1; 1, 0] := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [eMinus, cliffordAddOneOneTo, projVec,
            show (fun _ : Fin p ⊕ Fin q => (0 : R)) = 0 from rfl]
      have h_pP : cliffordAddOneOneTo R p q (pPlus R p q) = !![1, 0; 0, 0] := by
        simp only [pPlus, map_smul, map_add, map_one, map_mul, h_eP, h_eM]
        ext a b; fin_cases a <;> fin_cases b <;> simp
      have h_pM : cliffordAddOneOneTo R p q (pMinus R p q) = !![0, 0; 0, 1] := by
        simp only [pMinus, map_smul, map_sub, map_one, map_mul, h_eP, h_eM]
        ext a b; fin_cases a <;> fin_cases b <;> simp
      simp only [AlgHom.coe_comp, Function.comp_apply, cliffordAddOneOneInv, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.id_apply, map_add, map_mul,
        cliffordAddOneOneTo_embedCl, h_pP, h_pM, h_eP, parityInvolution_comp_parityInvolution]
      fin_cases i <;> fin_cases j <;> simp
    )
    (by
      apply CliffordAlgebra.hom_ext
      refine LinearMap.ext fun x => ?_
      have hx : x = extVec R p q (projVec R p q x) +
          x (Sum.inl (Fin.last p)) • Pi.single (Sum.inl (Fin.last p)) 1 +
          x (Sum.inr (Fin.last q)) • Pi.single (Sum.inr (Fin.last q)) 1 := by
        ext a
        rcases a with i | j
        · refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [extVec, projVec]
        · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [extVec, projVec]
      have h_ep_add : (pPlus R p q * ePlus R p q) + (pMinus R p q * ePlus R p q) = ePlus R p q := by
        rw [← add_mul, pPlus_add_pMinus, one_mul]
      have h_em_sub : (pMinus R p q * ePlus R p q) - (pPlus R p q * ePlus R p q) = eMinus R p q := by
        have h_e01 : pPlus R p q * ePlus R p q =
            ⅟(2 : R) • (ePlus R p q - eMinus R p q) := by
          simp only [pPlus, smul_mul_assoc, add_mul, one_mul]
          have h_anti := eq_neg_of_add_eq_zero_right (ePlus_eMinus_anticomm R p q)
          rw [mul_assoc, h_anti, mul_neg, ← mul_assoc, ePlus_sq, one_mul, sub_eq_add_neg]
        have h_e10 : pMinus R p q * ePlus R p q =
            ⅟(2 : R) • (ePlus R p q + eMinus R p q) := by
          simp only [pMinus, smul_mul_assoc, sub_mul, one_mul]
          have h_anti := eq_neg_of_add_eq_zero_right (ePlus_eMinus_anticomm R p q)
          rw [mul_assoc, h_anti, mul_neg, ← mul_assoc, ePlus_sq, one_mul, sub_neg_eq_add]
        rw [h_e10, h_e01, ← smul_sub]
        have h1 : (ePlus R p q + eMinus R p q) - (ePlus R p q - eMinus R p q) =
            (2 : R) • eMinus R p q := by
          rw [two_smul]; abel
        rw [h1, ← smul_assoc, smul_eq_mul, invOf_mul_self, one_smul]
      have h_proj : projVec R p q (extVec R p q (projVec R p q x)) = projVec R p q x := by
        ext a; rcases a with k | k <;> simp [projVec, extVec]
      have h_proj_ep : projVec R p q (Pi.single (Sum.inl (Fin.last p)) (1 : R)) = 0 := by
        ext a; rcases a with k | k <;> simp [projVec, Fin.castSucc_ne_last]
      have h_proj_em : projVec R p q (Pi.single (Sum.inr (Fin.last q)) (1 : R)) = 0 := by
        ext a; rcases a with k | k <;> simp [projVec, Fin.castSucc_ne_last]
      have h_ext_inv : cliffordAddOneOneInv R p q (cliffordAddOneOneTo R p q
          (CliffordAlgebra.ι (sigForm R (p + 1) (q + 1)) (extVec R p q (projVec R p q x)))) =
          CliffordAlgebra.ι (sigForm R (p + 1) (q + 1)) (extVec R p q (projVec R p q x)) := by
        simp only [cliffordAddOneOneTo, cliffordAddOneOneInv, CliffordAlgebra.lift_ι_apply,
          LinearMap.coe_mk, AddHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          h_proj, extVec_inl_last, extVec_inr_last, sub_self, add_zero, map_zero,
          zero_mul, parityInvolution_ι, neg_neg, map_neg]
        rw [← mul_add, pPlus_add_pMinus, mul_one]
        simp [embedCl]
      have h_ep_inv : cliffordAddOneOneInv R p q (cliffordAddOneOneTo R p q
          (CliffordAlgebra.ι (sigForm R (p + 1) (q + 1)) (Pi.single (Sum.inl (Fin.last p)) 1))) =
          ePlus R p q := by
        simp only [cliffordAddOneOneTo, cliffordAddOneOneInv, CliffordAlgebra.lift_ι_apply,
          LinearMap.coe_mk, AddHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          h_proj_ep, map_zero, zero_mul, neg_zero, zero_add, add_zero,
          Pi.single_apply, ↓reduceIte, reduceCtorEq, sub_zero, map_one, one_mul]
        exact h_ep_add
      have h_em_inv : cliffordAddOneOneInv R p q (cliffordAddOneOneTo R p q
          (CliffordAlgebra.ι (sigForm R (p + 1) (q + 1)) (Pi.single (Sum.inr (Fin.last q)) 1))) =
          eMinus R p q := by
        simp only [cliffordAddOneOneTo, cliffordAddOneOneInv, CliffordAlgebra.lift_ι_apply,
          LinearMap.coe_mk, AddHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          h_proj_em, map_zero, zero_mul, neg_zero, zero_add, add_zero,
          Pi.single_apply, ↓reduceIte, reduceCtorEq, zero_sub, map_neg, map_one, neg_mul,
          one_mul]
        rw [neg_add_eq_sub]
        exact h_em_sub
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      simp only [AlgHom.coe_toLinearMap, AlgHom.coe_comp, Function.comp_apply, LinearMap.coe_comp,
        map_add, map_smul, AlgHom.coe_id, id_eq]
      rw [h_ext_inv, h_ep_inv, h_em_inv]
      rfl)

end InvertibleTwo

end FundamentalOneOne

section SwapFour

variable (R : Type*) [CommRing R]

noncomputable def swapFourVolPos (p q : ℕ) : Cl R (p + 4) q :=
  CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p 0)) 1) *
  CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p 1)) 1) *
  CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p 2)) 1) *
  CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p 3)) 1)

noncomputable def swapFourVolNeg (p q : ℕ) : Cl R p (q + 4) :=
  CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q 0)) 1) *
  CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q 1)) 1) *
  CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q 2)) 1) *
  CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q 3)) 1)

private lemma single_inl_sq (p q : ℕ) (i : Fin p) :
    CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inl i) 1) *
      CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inl i) 1) = 1 := by
  rw [CliffordAlgebra.ι_sq_scalar, sigForm_single_inl, map_one]

private lemma single_inr_sq (p q : ℕ) (j : Fin q) :
    CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inr j) 1) *
      CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inr j) 1) = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar, sigForm_single_inr, map_neg, map_one]

private lemma single_inl_anticomm (p q : ℕ) {i₁ i₂ : Fin p} (h : i₁ ≠ i₂) :
    CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inl i₁) 1) *
      CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inl i₂) 1) =
    -(CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inl i₂) 1) *
      CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inl i₁) 1)) := by
  apply eq_neg_of_add_eq_zero_left
  apply clifford_anticomm
  simp [sigForm_apply, Pi.single_apply]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  simp [h, h.symm]

private lemma single_inr_anticomm (p q : ℕ) {j₁ j₂ : Fin q} (h : j₁ ≠ j₂) :
    CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inr j₁) 1) *
      CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inr j₂) 1) =
    -(CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inr j₂) 1) *
      CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inr j₁) 1)) := by
  apply eq_neg_of_add_eq_zero_left
  apply clifford_anticomm
  simp [sigForm_apply, Pi.single_apply]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  simp [h, h.symm]

private lemma single_inl_inr_anticomm (p q : ℕ) (i : Fin p) (j : Fin q) :
    CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inl i) 1) *
      CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inr j) 1) =
    -(CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inr j) 1) *
      CliffordAlgebra.ι (sigForm R p q) (Pi.single (Sum.inl i) 1)) := by
  apply eq_neg_of_add_eq_zero_left
  apply clifford_anticomm
  simp [sigForm_apply, Pi.single_apply]

private lemma anticomm_four_sq {A : Type*} [Ring A] (e₀ e₁ e₂ e₃ s : A)
    (hs : s * s = 1)
    (_hs0 : e₀ * s = s * e₀) (_hs1 : e₁ * s = s * e₁) (_hs2 : e₂ * s = s * e₂)
    (h00 : e₀ * e₀ = s) (h11 : e₁ * e₁ = s) (h22 : e₂ * e₂ = s) (h33 : e₃ * e₃ = s)
    (h01 : e₀ * e₁ = -(e₁ * e₀)) (h02 : e₀ * e₂ = -(e₂ * e₀)) (h03 : e₀ * e₃ = -(e₃ * e₀))
    (h12 : e₁ * e₂ = -(e₂ * e₁)) (h13 : e₁ * e₃ = -(e₃ * e₁)) (h23 : e₂ * e₃ = -(e₃ * e₂)) :
    (e₀ * e₁ * e₂ * e₃) * (e₀ * e₁ * e₂ * e₃) = 1 := by
  have step0 : (e₀ * e₁ * e₂ * e₃) * e₀ = -(s * (e₁ * e₂ * e₃)) := by
    calc (e₀ * e₁ * e₂ * e₃) * e₀
        = e₀ * e₁ * e₂ * (e₃ * e₀) := by simp only [mul_assoc]
      _ = -(e₀ * e₁ * (e₂ * e₀) * e₃) := by
          rw [neg_swap h03]; simp only [mul_neg, mul_assoc]
      _ = e₀ * (e₁ * e₀) * e₂ * e₃ := by
          rw [neg_swap h02]; simp only [mul_neg, neg_mul, mul_assoc, neg_neg]
      _ = -((e₀ * e₀) * (e₁ * e₂ * e₃)) := by
          rw [neg_swap h01]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(s * (e₁ * e₂ * e₃)) := by rw [h00]
  have step1 : (e₁ * e₂ * e₃) * e₁ = s * (e₂ * e₃) := by
    calc (e₁ * e₂ * e₃) * e₁
        = e₁ * e₂ * (e₃ * e₁) := by simp only [mul_assoc]
      _ = -(e₁ * (e₂ * e₁) * e₃) := by
          rw [neg_swap h13]; simp only [mul_neg, mul_assoc]
      _ = (e₁ * e₁) * (e₂ * e₃) := by
          rw [neg_swap h12]; simp only [mul_neg, neg_mul, mul_assoc, neg_neg]
      _ = s * (e₂ * e₃) := by rw [h11]
  have step2 : (e₂ * e₃) * e₂ = -(s * e₃) := by
    calc (e₂ * e₃) * e₂
        = e₂ * (e₃ * e₂) := by simp only [mul_assoc]
      _ = -((e₂ * e₂) * e₃) := by
          rw [neg_swap h23]; simp only [mul_neg, mul_assoc]
      _ = -(s * e₃) := by rw [h22]
  calc (e₀ * e₁ * e₂ * e₃) * (e₀ * e₁ * e₂ * e₃)
      = (((e₀ * e₁ * e₂ * e₃) * e₀) * e₁ * e₂ * e₃) := by simp only [mul_assoc]
    _ = -((s * ((e₁ * e₂ * e₃) * e₁)) * e₂ * e₃) := by
        rw [step0]; simp only [neg_mul, mul_assoc]
    _ = -((s * s * ((e₂ * e₃) * e₂)) * e₃) := by
        rw [step1]; simp only [mul_assoc]
    _ = (s * s) * (s * (e₃ * e₃)) := by
        rw [step2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = 1 := by rw [h33, hs, mul_one]

private lemma anticomm_four_anticomm {A : Type*} [Ring A] (e₀ e₁ e₂ e₃ s : A)
    (hs0 : e₀ * s = s * e₀) (hs1 : e₁ * s = s * e₁) (hs2 : e₂ * s = s * e₂)
    (_h00 : e₀ * e₀ = s) (h11 : e₁ * e₁ = s) (h22 : e₂ * e₂ = s) (h33 : e₃ * e₃ = s)
    (h01 : e₀ * e₁ = -(e₁ * e₀)) (h02 : e₀ * e₂ = -(e₂ * e₀)) (h03 : e₀ * e₃ = -(e₃ * e₀))
    (h12 : e₁ * e₂ = -(e₂ * e₁)) (h13 : e₁ * e₃ = -(e₃ * e₁)) (h23 : e₂ * e₃ = -(e₃ * e₂)) :
    (e₀ * e₁ * e₂ * e₃) * e₀ = -(e₀ * (e₀ * e₁ * e₂ * e₃)) ∧
    (e₀ * e₁ * e₂ * e₃) * e₁ = -(e₁ * (e₀ * e₁ * e₂ * e₃)) ∧
    (e₀ * e₁ * e₂ * e₃) * e₂ = -(e₂ * (e₀ * e₁ * e₂ * e₃)) ∧
    (e₀ * e₁ * e₂ * e₃) * e₃ = -(e₃ * (e₀ * e₁ * e₂ * e₃)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (e₀ * e₁ * e₂ * e₃) * e₀
        = e₀ * e₁ * e₂ * (e₃ * e₀) := by simp only [mul_assoc]
      _ = -(e₀ * e₁ * (e₂ * e₀) * e₃) := by
          rw [neg_swap h03]; simp only [mul_neg, mul_assoc]
      _ = e₀ * (e₁ * e₀) * e₂ * e₃ := by
          rw [neg_swap h02]; simp only [mul_neg, neg_mul, mul_assoc, neg_neg]
      _ = -(e₀ * (e₀ * e₁ * e₂ * e₃)) := by
          rw [neg_swap h01]; simp only [mul_neg, neg_mul, mul_assoc]
  · calc (e₀ * e₁ * e₂ * e₃) * e₁
        = e₀ * e₁ * e₂ * (e₃ * e₁) := by simp only [mul_assoc]
      _ = -(e₀ * e₁ * (e₂ * e₁) * e₃) := by
          rw [neg_swap h13]; simp only [mul_neg, mul_assoc]
      _ = e₀ * (e₁ * e₁) * e₂ * e₃ := by
          rw [neg_swap h12]; simp only [mul_neg, neg_mul, mul_assoc, neg_neg]
      _ = (s * e₀) * e₂ * e₃ := by
          rw [h11, hs0]
      _ = -(e₁ * (e₀ * e₁ * e₂ * e₃)) := by
          rw [← h11, mul_assoc e₁ e₁ e₀, neg_swap h01]; simp only [neg_mul, mul_neg, mul_assoc]
  · calc (e₀ * e₁ * e₂ * e₃) * e₂
        = e₀ * e₁ * e₂ * (e₃ * e₂) := by simp only [mul_assoc]
      _ = -(e₀ * e₁ * (e₂ * e₂) * e₃) := by
          rw [neg_swap h23]; simp only [mul_neg, mul_assoc]
      _ = -(e₀ * (s * e₁) * e₃) := by rw [h22, mul_assoc e₀ e₁ s, hs1]
      _ = -(e₂ * e₂ * e₀ * e₁ * e₃) := by
          rw [← mul_assoc e₀ s e₁, hs0, ← h22]
      _ = e₂ * (e₀ * e₂) * e₁ * e₃ := by
          rw [mul_assoc e₂ e₂ e₀, neg_swap h02]; simp only [mul_neg, neg_mul, mul_assoc, neg_neg]
      _ = -(e₂ * (e₀ * e₁ * e₂ * e₃)) := by
          rw [← mul_assoc e₂ e₀ e₂, mul_assoc (e₂ * e₀) e₂ e₁, neg_swap h12]
          simp only [mul_neg, neg_mul, mul_assoc]
  · calc (e₀ * e₁ * e₂ * e₃) * e₃
        = e₀ * e₁ * (e₂ * s) := by simp only [mul_assoc, h33]
      _ = s * e₀ * e₁ * e₂ := by
          rw [hs2, ← mul_assoc (e₀ * e₁) s e₂, mul_assoc e₀ e₁ s, hs1, ← mul_assoc e₀ s e₁, hs0]
      _ = e₃ * e₃ * e₀ * e₁ * e₂ := by rw [← h33]
      _ = -(e₃ * (e₀ * e₃) * e₁ * e₂) := by
          rw [mul_assoc e₃ e₃ e₀, neg_swap h03]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = e₃ * e₀ * (e₁ * e₃) * e₂ := by
          rw [← mul_assoc e₃ e₀ e₃, mul_assoc (e₃ * e₀) e₃ e₁, neg_swap h13]
          simp only [mul_neg, neg_mul, mul_assoc, neg_neg]
      _ = -(e₃ * (e₀ * e₁ * e₂ * e₃)) := by
          rw [mul_assoc (e₃ * e₀) (e₁ * e₃) e₂, mul_assoc e₁ e₃ e₂, neg_swap h23]
          simp only [mul_neg, mul_assoc]

private lemma anticomm_four_comm {A : Type*} [Ring A] (e₀ e₁ e₂ e₃ u : A)
    (hu0 : u * e₀ = -(e₀ * u)) (hu1 : u * e₁ = -(e₁ * u))
    (hu2 : u * e₂ = -(e₂ * u)) (hu3 : u * e₃ = -(e₃ * u)) :
    (e₀ * e₁ * e₂ * e₃) * u = u * (e₀ * e₁ * e₂ * e₃) := by
  calc (e₀ * e₁ * e₂ * e₃) * u
      = e₀ * e₁ * e₂ * (e₃ * u) := by simp only [mul_assoc]
    _ = -(e₀ * e₁ * (e₂ * u) * e₃) := by
        rw [neg_swap hu3]; simp only [mul_neg, mul_assoc]
    _ = e₀ * (e₁ * u) * e₂ * e₃ := by
        rw [neg_swap hu2]; simp only [mul_neg, neg_mul, mul_assoc, neg_neg]
    _ = -(e₀ * u * e₁ * e₂ * e₃) := by
        rw [neg_swap hu1]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = u * (e₀ * e₁ * e₂ * e₃) := by
        rw [neg_swap hu0]; simp only [neg_mul, neg_neg, mul_assoc]

private lemma anticomm_four_prod_self {A : Type*} [Ring A] (e₀ e₁ e₂ e₃ : A)
    (hω_sq : (e₀ * e₁ * e₂ * e₃) * (e₀ * e₁ * e₂ * e₃) = 1)
    (hω0 : (e₀ * e₁ * e₂ * e₃) * e₀ = -(e₀ * (e₀ * e₁ * e₂ * e₃)))
    (_hω1 : (e₀ * e₁ * e₂ * e₃) * e₁ = -(e₁ * (e₀ * e₁ * e₂ * e₃)))
    (_hω2 : (e₀ * e₁ * e₂ * e₃) * e₂ = -(e₂ * (e₀ * e₁ * e₂ * e₃)))
    (_hω3 : (e₀ * e₁ * e₂ * e₃) * e₃ = -(e₃ * (e₀ * e₁ * e₂ * e₃))) :
    ((e₀ * e₁ * e₂ * e₃) * e₀) * ((e₀ * e₁ * e₂ * e₃) * e₁) *
    ((e₀ * e₁ * e₂ * e₃) * e₂) * ((e₀ * e₁ * e₂ * e₃) * e₃) = e₀ * e₁ * e₂ * e₃ := by
  let ω := e₀ * e₁ * e₂ * e₃
  have hω0' : ω * e₀ = -(e₀ * ω) := hω0
  have hω2' : ω * e₂ = -(e₂ * ω) := _hω2
  have h01 : (ω * e₀) * (ω * e₁) = -(e₀ * e₁) := by
    calc (ω * e₀) * (ω * e₁)
        = ω * (e₀ * ω) * e₁ := by simp only [mul_assoc]
      _ = -((ω * ω) * (e₀ * e₁)) := by
          rw [neg_swap hω0']; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(e₀ * e₁) := by rw [hω_sq, one_mul]
  have h23 : (ω * e₂) * (ω * e₃) = -(e₂ * e₃) := by
    calc (ω * e₂) * (ω * e₃)
        = ω * (e₂ * ω) * e₃ := by simp only [mul_assoc]
      _ = -((ω * ω) * (e₂ * e₃)) := by
          rw [neg_swap hω2']; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(e₂ * e₃) := by rw [hω_sq, one_mul]
  change (ω * e₀) * (ω * e₁) * (ω * e₂) * (ω * e₃) = ω
  rw [mul_assoc (ω * e₀ * (ω * e₁)), h01, h23]
  simp only [mul_neg, neg_mul, neg_neg, mul_assoc, ω]

private lemma swapFourVolPos_sq (p q : ℕ) :
    swapFourVolPos R p q * swapFourVolPos R p q = 1 := by
  apply anticomm_four_sq _ _ _ _ 1 (mul_one 1) (by simp) (by simp) (by simp)
    (single_inl_sq R (p + 4) q _) (single_inl_sq R (p + 4) q _)
    (single_inl_sq R (p + 4) q _) (single_inl_sq R (p + 4) q _)
  all_goals exact single_inl_anticomm R (p + 4) q (by intro h; have := congrArg Fin.val h; simp at this)

private lemma swapFourVolNeg_sq (p q : ℕ) :
    swapFourVolNeg R p q * swapFourVolNeg R p q = 1 := by
  apply anticomm_four_sq _ _ _ _ (-1) (by norm_num) (by simp) (by simp) (by simp)
    (single_inr_sq R p (q + 4) _) (single_inr_sq R p (q + 4) _)
    (single_inr_sq R p (q + 4) _) (single_inr_sq R p (q + 4) _)
  all_goals exact single_inr_anticomm R p (q + 4) (by intro h; have := congrArg Fin.val h; simp at this)

noncomputable def swapFourToFun (p q : ℕ) :
    ((Fin p ⊕ Fin (q + 4)) → R) →ₗ[R] Cl R (p + 4) q where
  toFun x :=
    ∑ i : Fin p, x (Sum.inl i) •
      CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.castAdd 4 i)) 1) +
    ∑ j : Fin q, x (Sum.inr (Fin.castAdd 4 j)) •
      CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inr j) 1) +
    ∑ k : Fin 4, x (Sum.inr (Fin.natAdd q k)) •
      (swapFourVolPos R p q *
        CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p k)) 1))
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, ← smul_assoc, Finset.smul_sum, smul_add]
    rfl

noncomputable def swapFourInvFun (p q : ℕ) :
    ((Fin (p + 4) ⊕ Fin q) → R) →ₗ[R] Cl R p (q + 4) where
  toFun y :=
    ∑ i : Fin p, y (Sum.inl (Fin.castAdd 4 i)) •
      CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inl i) 1) +
    ∑ j : Fin q, y (Sum.inr j) •
      CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.castAdd 4 j)) 1) +
    ∑ k : Fin 4, y (Sum.inl (Fin.natAdd p k)) •
      (swapFourVolNeg R p q *
        CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q k)) 1))
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, ← smul_assoc, Finset.smul_sum, smul_add]
    rfl

private lemma sum_anticomm_sq {A : Type*} [Ring A] [Algebra R A] {ι : Type*}
    (S : Finset ι) (u : ι → A) (c : ι → R) (s : ι → R)
    (hsq : ∀ i ∈ S, u i * u i = algebraMap R A (s i))
    (hanti : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → u i * u j + u j * u i = 0) :
    (∑ i ∈ S, c i • u i) * (∑ i ∈ S, c i • u i) =
      algebraMap R A (∑ i ∈ S, s i * (c i * c i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mul, mul_add, mul_add]
    have h1 : (c a • u a) * (c a • u a) = algebraMap R A (s a * (c a * c a)) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsq a (Finset.mem_insert_self a S),
        Algebra.smul_def, ← map_mul, mul_comm (s a)]
    have h2 : (∑ i ∈ S, c i • u i) * (∑ i ∈ S, c i • u i) =
        algebraMap R A (∑ i ∈ S, s i * (c i * c i)) :=
      ih (fun i hi => hsq i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hanti i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    have h3 : (c a • u a) * (∑ i ∈ S, c i • u i) + (∑ i ∈ S, c i • u i) * (c a • u a) = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_comm (c i) (c a), ← smul_add,
        hanti a (Finset.mem_insert_self a S) i (Finset.mem_insert_of_mem hi) hne, smul_zero]
    rw [map_add, ← h1, ← h2]
    calc (c a • u a) * (c a • u a) + (c a • u a) * ∑ i ∈ S, c i • u i +
          ((∑ i ∈ S, c i • u i) * (c a • u a) + (∑ i ∈ S, c i • u i) * ∑ i ∈ S, c i • u i)
        = (c a • u a) * (c a • u a) +
            ((c a • u a) * ∑ i ∈ S, c i • u i + (∑ i ∈ S, c i • u i) * (c a • u a)) +
            (∑ i ∈ S, c i • u i) * ∑ i ∈ S, c i • u i := by abel
      _ = (c a • u a) * (c a • u a) + (∑ i ∈ S, c i • u i) * ∑ i ∈ S, c i • u i := by
          rw [h3, add_zero]

private lemma swapFourVolPos_anticomm (p q : ℕ) :
    (swapFourVolPos R p q *
      CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p 0)) 1) =
      -(CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p 0)) 1) *
        swapFourVolPos R p q)) ∧
    (swapFourVolPos R p q *
      CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p 1)) 1) =
      -(CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p 1)) 1) *
        swapFourVolPos R p q)) ∧
    (swapFourVolPos R p q *
      CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p 2)) 1) =
      -(CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p 2)) 1) *
        swapFourVolPos R p q)) ∧
    (swapFourVolPos R p q *
      CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p 3)) 1) =
      -(CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p 3)) 1) *
        swapFourVolPos R p q)) := by
  apply anticomm_four_anticomm _ _ _ _ 1 (by simp) (by simp) (by simp)
    (single_inl_sq R (p + 4) q _) (single_inl_sq R (p + 4) q _)
    (single_inl_sq R (p + 4) q _) (single_inl_sq R (p + 4) q _)
  all_goals exact single_inl_anticomm R (p + 4) q (by intro h; have := congrArg Fin.val h; simp at this)

private lemma swapFourVolNeg_anticomm (p q : ℕ) :
    (swapFourVolNeg R p q *
      CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q 0)) 1) =
      -(CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q 0)) 1) *
        swapFourVolNeg R p q)) ∧
    (swapFourVolNeg R p q *
      CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q 1)) 1) =
      -(CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q 1)) 1) *
        swapFourVolNeg R p q)) ∧
    (swapFourVolNeg R p q *
      CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q 2)) 1) =
      -(CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q 2)) 1) *
        swapFourVolNeg R p q)) ∧
    (swapFourVolNeg R p q *
      CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q 3)) 1) =
      -(CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q 3)) 1) *
        swapFourVolNeg R p q)) := by
  apply anticomm_four_anticomm _ _ _ _ (-1) (by simp) (by simp) (by simp)
    (single_inr_sq R p (q + 4) _) (single_inr_sq R p (q + 4) _)
    (single_inr_sq R p (q + 4) _) (single_inr_sq R p (q + 4) _)
  all_goals exact single_inr_anticomm R p (q + 4) (by intro h; have := congrArg Fin.val h; simp at this)

private lemma swapFourVolPos_comm_castAdd (p q : ℕ) (i : Fin p) :
    swapFourVolPos R p q *
      CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.castAdd 4 i)) 1) =
    CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.castAdd 4 i)) 1) *
      swapFourVolPos R p q := by
  apply anticomm_four_comm
  all_goals
    exact single_inl_anticomm R (p + 4) q (by
      intro h; have := congrArg Fin.val h; simp at this; omega)

private lemma swapFourVolPos_comm_inr (p q : ℕ) (j : Fin q) :
    swapFourVolPos R p q *
      CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inr j) 1) =
    CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inr j) 1) *
      swapFourVolPos R p q := by
  apply anticomm_four_comm
  all_goals
    exact neg_swap (single_inl_inr_anticomm R (p + 4) q _ j)

private lemma swapFourVolNeg_comm_inl (p q : ℕ) (i : Fin p) :
    swapFourVolNeg R p q *
      CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inl i) 1) =
    CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inl i) 1) *
      swapFourVolNeg R p q := by
  apply anticomm_four_comm
  all_goals
    exact single_inl_inr_anticomm R p (q + 4) i _

private lemma swapFourVolNeg_comm_castAdd (p q : ℕ) (j : Fin q) :
    swapFourVolNeg R p q *
      CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.castAdd 4 j)) 1) =
    CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.castAdd 4 j)) 1) *
      swapFourVolNeg R p q := by
  apply anticomm_four_comm
  all_goals
    exact single_inr_anticomm R p (q + 4) (by
      intro h; have := congrArg Fin.val h; simp at this; omega)

lemma swapFourToFun_sq (p q : ℕ) (x : (Fin p ⊕ Fin (q + 4)) → R) :
    swapFourToFun R p q x * swapFourToFun R p q x =
      algebraMap R (Cl R (p + 4) q) (sigForm R p (q + 4) x) := by
  let ι_pos := CliffordAlgebra.ι (sigForm R (p + 4) q)
  let u : (Fin p ⊕ Fin q ⊕ Fin 4) → Cl R (p + 4) q :=
    Sum.elim (fun i => ι_pos (Pi.single (Sum.inl (Fin.castAdd 4 i)) 1))
      (Sum.elim (fun j => ι_pos (Pi.single (Sum.inr j) 1))
        (fun k => swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k)) 1)))
  let c : (Fin p ⊕ Fin q ⊕ Fin 4) → R :=
    Sum.elim (fun i => x (Sum.inl i))
      (Sum.elim (fun j => x (Sum.inr (Fin.castAdd 4 j)))
        (fun k => x (Sum.inr (Fin.natAdd q k))))
  let s : (Fin p ⊕ Fin q ⊕ Fin 4) → R :=
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) (fun _ => -1))
  have h_eq : swapFourToFun R p q x = ∑ idx, c idx • u idx := by
    simp [swapFourToFun, u, c, Fintype.sum_sum_type, add_assoc]
    rfl
  have h_sq : ∀ idx, u idx * u idx = algebraMap R _ (s idx) := by
    rintro (i | j | k)
    · dsimp [u, s, ι_pos]; rw [single_inl_sq, map_one]
    · dsimp [u, s, ι_pos]; rw [single_inr_sq, map_neg, map_one]
    · dsimp [u, s, ι_pos]
      have hω := swapFourVolPos_anticomm R p q
      have hωk : swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k)) 1) =
          -(ι_pos (Pi.single (Sum.inl (Fin.natAdd p k)) 1) * swapFourVolPos R p q) := by
        fin_cases k <;> [exact hω.1; exact hω.2.1; exact hω.2.2.1; exact hω.2.2.2]
      calc (swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k)) 1)) *
            (swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k)) 1))
          = swapFourVolPos R p q * (ι_pos (Pi.single (Sum.inl (Fin.natAdd p k)) 1) *
              swapFourVolPos R p q) * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k)) 1) := by
              simp only [mul_assoc]
        _ = -((swapFourVolPos R p q * swapFourVolPos R p q) *
              (ι_pos (Pi.single (Sum.inl (Fin.natAdd p k)) 1) *
                ι_pos (Pi.single (Sum.inl (Fin.natAdd p k)) 1))) := by
              rw [neg_swap hωk]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = -1 := by rw [swapFourVolPos_sq, single_inl_sq, one_mul]
        _ = algebraMap R _ (-1) := by simp
  have h_anti : ∀ a b, a ≠ b → u a * u b + u b * u a = 0 := by
    rintro (i₁ | j₁ | k₁) (i₂ | j₂ | k₂) hne
    · dsimp [u, ι_pos]
      have hij : Fin.castAdd 4 i₁ ≠ Fin.castAdd 4 i₂ := by
        intro h; apply hne; congr 1; exact Fin.ext (by simpa using congrArg Fin.val h)
      rw [single_inl_anticomm R (p + 4) q hij, neg_add_cancel]
    · dsimp [u, ι_pos]
      rw [single_inl_inr_anticomm, neg_add_cancel]
    · dsimp [u, ι_pos]
      have hcomm := swapFourVolPos_comm_castAdd R p q i₁
      have hanti_ij : Fin.castAdd 4 i₁ ≠ Fin.natAdd p k₂ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have h_in := single_inl_anticomm R (p + 4) q hanti_ij
      calc ι_pos (Pi.single (Sum.inl (Fin.castAdd 4 i₁)) 1) *
            (swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₂)) 1)) +
          (swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₂)) 1)) *
            ι_pos (Pi.single (Sum.inl (Fin.castAdd 4 i₁)) 1)
          = swapFourVolPos R p q * (ι_pos (Pi.single (Sum.inl (Fin.castAdd 4 i₁)) 1) *
              ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₂)) 1) +
            ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₂)) 1) *
              ι_pos (Pi.single (Sum.inl (Fin.castAdd 4 i₁)) 1)) := by
              rw [← mul_assoc (ι_pos _) (swapFourVolPos R p q), ← hcomm,
                mul_assoc (swapFourVolPos R p q), mul_assoc (swapFourVolPos R p q), ← mul_add]
        _ = 0 := by rw [h_in, neg_add_cancel, mul_zero]
    · dsimp [u, ι_pos]
      rw [single_inl_inr_anticomm, add_neg_cancel]
    · dsimp [u, ι_pos]
      have hij : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      rw [single_inr_anticomm R (p + 4) q hij, neg_add_cancel]
    · dsimp [u, ι_pos]
      have hcomm := swapFourVolPos_comm_inr R p q j₁
      have h_in := single_inl_inr_anticomm R (p + 4) q (Fin.natAdd p k₂) j₁
      calc ι_pos (Pi.single (Sum.inr j₁) 1) *
            (swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₂)) 1)) +
          (swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₂)) 1)) *
            ι_pos (Pi.single (Sum.inr j₁) 1)
          = swapFourVolPos R p q * (ι_pos (Pi.single (Sum.inr j₁) 1) *
              ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₂)) 1) +
            ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₂)) 1) *
              ι_pos (Pi.single (Sum.inr j₁) 1)) := by
              rw [← mul_assoc (ι_pos _) (swapFourVolPos R p q), ← hcomm,
                mul_assoc (swapFourVolPos R p q), mul_assoc (swapFourVolPos R p q), ← mul_add]
        _ = 0 := by rw [h_in, add_neg_cancel, mul_zero]
    · dsimp [u, ι_pos]
      have hcomm := swapFourVolPos_comm_castAdd R p q i₂
      have hanti_ij : Fin.natAdd p k₁ ≠ Fin.castAdd 4 i₂ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have h_in := single_inl_anticomm R (p + 4) q hanti_ij
      calc (swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₁)) 1)) *
            ι_pos (Pi.single (Sum.inl (Fin.castAdd 4 i₂)) 1) +
          ι_pos (Pi.single (Sum.inl (Fin.castAdd 4 i₂)) 1) *
            (swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₁)) 1))
          = swapFourVolPos R p q * (ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₁)) 1) *
              ι_pos (Pi.single (Sum.inl (Fin.castAdd 4 i₂)) 1) +
            ι_pos (Pi.single (Sum.inl (Fin.castAdd 4 i₂)) 1) *
              ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₁)) 1)) := by
              rw [← mul_assoc (ι_pos _) (swapFourVolPos R p q), ← hcomm,
                mul_assoc (swapFourVolPos R p q), mul_assoc (swapFourVolPos R p q), ← mul_add]
        _ = 0 := by rw [h_in, neg_add_cancel, mul_zero]
    · dsimp [u, ι_pos]
      have hcomm := swapFourVolPos_comm_inr R p q j₂
      have h_in := single_inl_inr_anticomm R (p + 4) q (Fin.natAdd p k₁) j₂
      calc (swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₁)) 1)) *
            ι_pos (Pi.single (Sum.inr j₂) 1) +
          ι_pos (Pi.single (Sum.inr j₂) 1) *
            (swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₁)) 1))
          = swapFourVolPos R p q * (ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₁)) 1) *
              ι_pos (Pi.single (Sum.inr j₂) 1) +
            ι_pos (Pi.single (Sum.inr j₂) 1) *
              ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₁)) 1)) := by
              rw [← mul_assoc (ι_pos _) (swapFourVolPos R p q), ← hcomm,
                mul_assoc (swapFourVolPos R p q), mul_assoc (swapFourVolPos R p q), ← mul_add]
        _ = 0 := by rw [h_in, neg_add_cancel, mul_zero]
    · dsimp [u, ι_pos]
      have hk : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
      have hnat : Fin.natAdd p k₁ ≠ Fin.natAdd p k₂ := by
        intro h; apply hk; exact Fin.ext (by simpa using congrArg Fin.val h)
      have hω := swapFourVolPos_anticomm R p q
      have hω1 : swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₁)) 1) =
          -(ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₁)) 1) * swapFourVolPos R p q) := by
        fin_cases k₁ <;> [exact hω.1; exact hω.2.1; exact hω.2.2.1; exact hω.2.2.2]
      have hω2 : swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₂)) 1) =
          -(ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₂)) 1) * swapFourVolPos R p q) := by
        fin_cases k₂ <;> [exact hω.1; exact hω.2.1; exact hω.2.2.1; exact hω.2.2.2]
      have h12 := single_inl_anticomm R (p + 4) q hnat
      calc (swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₁)) 1)) *
            (swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₂)) 1)) +
          (swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₂)) 1)) *
            (swapFourVolPos R p q * ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₁)) 1))
          = -((swapFourVolPos R p q * swapFourVolPos R p q) *
              (ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₁)) 1) *
                ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₂)) 1) +
              ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₂)) 1) *
                ι_pos (Pi.single (Sum.inl (Fin.natAdd p k₁)) 1))) := by
              rw [mul_assoc (swapFourVolPos R p q), ← mul_assoc (ι_pos _), neg_swap hω1,
                mul_assoc (swapFourVolPos R p q), ← mul_assoc (ι_pos _), neg_swap hω2]
              simp only [mul_neg, neg_mul, mul_assoc, mul_add]
              abel
        _ = 0 := by rw [h12, neg_add_cancel, mul_zero, neg_zero]
  rw [h_eq, sum_anticomm_sq R Finset.univ u c s (fun idx _ => h_sq idx) (fun a _ b _ hab => h_anti a b hab)]
  congr 1
  simp only [s, c, sigForm_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    one_mul, neg_mul, Finset.sum_neg_distrib]
  have h_split : (∑ j : Fin (q + 4), x (Sum.inr j) * x (Sum.inr j)) =
      (∑ j : Fin q, x (Sum.inr (Fin.castAdd 4 j)) * x (Sum.inr (Fin.castAdd 4 j))) +
      (∑ k : Fin 4, x (Sum.inr (Fin.natAdd q k)) * x (Sum.inr (Fin.natAdd q k))) := by
    have := Fin.sum_univ_add (fun j : Fin (q + 4) => x (Sum.inr j) * x (Sum.inr j)) (a := q) (b := 4)
    exact this
  rw [h_split]
  ring

lemma swapFourInvFun_sq (p q : ℕ) (y : (Fin (p + 4) ⊕ Fin q) → R) :
    swapFourInvFun R p q y * swapFourInvFun R p q y =
      algebraMap R (Cl R p (q + 4)) (sigForm R (p + 4) q y) := by
  let ι_neg := CliffordAlgebra.ι (sigForm R p (q + 4))
  let u : (Fin p ⊕ Fin q ⊕ Fin 4) → Cl R p (q + 4) :=
    Sum.elim (fun i => ι_neg (Pi.single (Sum.inl i) 1))
      (Sum.elim (fun j => ι_neg (Pi.single (Sum.inr (Fin.castAdd 4 j)) 1))
        (fun k => swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k)) 1)))
  let c : (Fin p ⊕ Fin q ⊕ Fin 4) → R :=
    Sum.elim (fun i => y (Sum.inl (Fin.castAdd 4 i)))
      (Sum.elim (fun j => y (Sum.inr j))
        (fun k => y (Sum.inl (Fin.natAdd p k))))
  let s : (Fin p ⊕ Fin q ⊕ Fin 4) → R :=
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) (fun _ => 1))
  have h_eq : swapFourInvFun R p q y = ∑ idx, c idx • u idx := by
    simp [swapFourInvFun, u, c, Fintype.sum_sum_type, add_assoc]
    rfl
  have h_sq : ∀ idx, u idx * u idx = algebraMap R _ (s idx) := by
    rintro (i | j | k)
    · dsimp [u, s, ι_neg]; rw [single_inl_sq, map_one]
    · dsimp [u, s, ι_neg]; rw [single_inr_sq, map_neg, map_one]
    · dsimp [u, s, ι_neg]
      have hω := swapFourVolNeg_anticomm R p q
      have hωk : swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k)) 1) =
          -(ι_neg (Pi.single (Sum.inr (Fin.natAdd q k)) 1) * swapFourVolNeg R p q) := by
        fin_cases k <;> [exact hω.1; exact hω.2.1; exact hω.2.2.1; exact hω.2.2.2]
      calc (swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k)) 1)) *
            (swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k)) 1))
          = swapFourVolNeg R p q * (ι_neg (Pi.single (Sum.inr (Fin.natAdd q k)) 1) *
              swapFourVolNeg R p q) * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k)) 1) := by
              simp only [mul_assoc]
        _ = -((swapFourVolNeg R p q * swapFourVolNeg R p q) *
              (ι_neg (Pi.single (Sum.inr (Fin.natAdd q k)) 1) *
                ι_neg (Pi.single (Sum.inr (Fin.natAdd q k)) 1))) := by
              rw [neg_swap hωk]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = 1 := by rw [swapFourVolNeg_sq, single_inr_sq, one_mul, neg_neg]
        _ = algebraMap R _ 1 := by simp
  have h_anti : ∀ a b, a ≠ b → u a * u b + u b * u a = 0 := by
    rintro (i₁ | j₁ | k₁) (i₂ | j₂ | k₂) hne
    · dsimp [u, ι_neg]
      have hij : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      rw [single_inl_anticomm R p (q + 4) hij, neg_add_cancel]
    · dsimp [u, ι_neg]
      rw [single_inl_inr_anticomm, neg_add_cancel]
    · dsimp [u, ι_neg]
      have hcomm := swapFourVolNeg_comm_inl R p q i₁
      have h_in := single_inl_inr_anticomm R p (q + 4) i₁ (Fin.natAdd q k₂)
      calc ι_neg (Pi.single (Sum.inl i₁) 1) *
            (swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₂)) 1)) +
          (swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₂)) 1)) *
            ι_neg (Pi.single (Sum.inl i₁) 1)
          = swapFourVolNeg R p q * (ι_neg (Pi.single (Sum.inl i₁) 1) *
              ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₂)) 1) +
            ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₂)) 1) *
              ι_neg (Pi.single (Sum.inl i₁) 1)) := by
              rw [← mul_assoc (ι_neg _) (swapFourVolNeg R p q), ← hcomm,
                mul_assoc (swapFourVolNeg R p q), mul_assoc (swapFourVolNeg R p q), ← mul_add]
        _ = 0 := by rw [h_in, neg_add_cancel, mul_zero]
    · dsimp [u, ι_neg]
      rw [single_inl_inr_anticomm, add_neg_cancel]
    · dsimp [u, ι_neg]
      have hij : Fin.castAdd 4 j₁ ≠ Fin.castAdd 4 j₂ := by
        intro h; apply hne; congr 2; exact Fin.ext (by simpa using congrArg Fin.val h)
      rw [single_inr_anticomm R p (q + 4) hij, neg_add_cancel]
    · dsimp [u, ι_neg]
      have hcomm := swapFourVolNeg_comm_castAdd R p q j₁
      have hanti_jk : Fin.castAdd 4 j₁ ≠ Fin.natAdd q k₂ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have h_in := single_inr_anticomm R p (q + 4) hanti_jk
      calc ι_neg (Pi.single (Sum.inr (Fin.castAdd 4 j₁)) 1) *
            (swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₂)) 1)) +
          (swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₂)) 1)) *
            ι_neg (Pi.single (Sum.inr (Fin.castAdd 4 j₁)) 1)
          = swapFourVolNeg R p q * (ι_neg (Pi.single (Sum.inr (Fin.castAdd 4 j₁)) 1) *
              ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₂)) 1) +
            ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₂)) 1) *
              ι_neg (Pi.single (Sum.inr (Fin.castAdd 4 j₁)) 1)) := by
              rw [← mul_assoc (ι_neg _) (swapFourVolNeg R p q), ← hcomm,
                mul_assoc (swapFourVolNeg R p q), mul_assoc (swapFourVolNeg R p q), ← mul_add]
        _ = 0 := by rw [h_in, neg_add_cancel, mul_zero]
    · dsimp [u, ι_neg]
      have hcomm := swapFourVolNeg_comm_inl R p q i₂
      have h_in := single_inl_inr_anticomm R p (q + 4) i₂ (Fin.natAdd q k₁)
      calc (swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₁)) 1)) *
            ι_neg (Pi.single (Sum.inl i₂) 1) +
          ι_neg (Pi.single (Sum.inl i₂) 1) *
            (swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₁)) 1))
          = swapFourVolNeg R p q * (ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₁)) 1) *
              ι_neg (Pi.single (Sum.inl i₂) 1) +
            ι_neg (Pi.single (Sum.inl i₂) 1) *
              ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₁)) 1)) := by
              rw [← mul_assoc (ι_neg _) (swapFourVolNeg R p q), ← hcomm,
                mul_assoc (swapFourVolNeg R p q), mul_assoc (swapFourVolNeg R p q), ← mul_add]
        _ = 0 := by rw [h_in, add_neg_cancel, mul_zero]
    · dsimp [u, ι_neg]
      have hcomm := swapFourVolNeg_comm_castAdd R p q j₂
      have hanti_jk : Fin.natAdd q k₁ ≠ Fin.castAdd 4 j₂ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have h_in := single_inr_anticomm R p (q + 4) hanti_jk
      calc (swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₁)) 1)) *
            ι_neg (Pi.single (Sum.inr (Fin.castAdd 4 j₂)) 1) +
          ι_neg (Pi.single (Sum.inr (Fin.castAdd 4 j₂)) 1) *
            (swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₁)) 1))
          = swapFourVolNeg R p q * (ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₁)) 1) *
              ι_neg (Pi.single (Sum.inr (Fin.castAdd 4 j₂)) 1) +
            ι_neg (Pi.single (Sum.inr (Fin.castAdd 4 j₂)) 1) *
              ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₁)) 1)) := by
              rw [← mul_assoc (ι_neg _) (swapFourVolNeg R p q), ← hcomm,
                mul_assoc (swapFourVolNeg R p q), mul_assoc (swapFourVolNeg R p q), ← mul_add]
        _ = 0 := by rw [h_in, neg_add_cancel, mul_zero]
    · dsimp [u, ι_neg]
      have hk : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
      have hnat : Fin.natAdd q k₁ ≠ Fin.natAdd q k₂ := by
        intro h; apply hk; exact Fin.ext (by simpa using congrArg Fin.val h)
      have hω := swapFourVolNeg_anticomm R p q
      have hω1 : swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₁)) 1) =
          -(ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₁)) 1) * swapFourVolNeg R p q) := by
        fin_cases k₁ <;> [exact hω.1; exact hω.2.1; exact hω.2.2.1; exact hω.2.2.2]
      have hω2 : swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₂)) 1) =
          -(ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₂)) 1) * swapFourVolNeg R p q) := by
        fin_cases k₂ <;> [exact hω.1; exact hω.2.1; exact hω.2.2.1; exact hω.2.2.2]
      have h12 := single_inr_anticomm R p (q + 4) hnat
      calc (swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₁)) 1)) *
            (swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₂)) 1)) +
          (swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₂)) 1)) *
            (swapFourVolNeg R p q * ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₁)) 1))
          = -((swapFourVolNeg R p q * swapFourVolNeg R p q) *
              (ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₁)) 1) *
                ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₂)) 1) +
              ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₂)) 1) *
                ι_neg (Pi.single (Sum.inr (Fin.natAdd q k₁)) 1))) := by
              rw [mul_assoc (swapFourVolNeg R p q), ← mul_assoc (ι_neg _), neg_swap hω1,
                mul_assoc (swapFourVolNeg R p q), ← mul_assoc (ι_neg _), neg_swap hω2]
              simp only [mul_neg, neg_mul, mul_assoc, mul_add]
              abel
        _ = 0 := by rw [h12, neg_add_cancel, mul_zero, neg_zero]
  rw [h_eq, sum_anticomm_sq R Finset.univ u c s (fun idx _ => h_sq idx) (fun a _ b _ hab => h_anti a b hab)]
  congr 1
  simp only [s, c, sigForm_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    one_mul, neg_mul, Finset.sum_neg_distrib]
  have h_split : (∑ i : Fin (p + 4), y (Sum.inl i) * y (Sum.inl i)) =
      (∑ i : Fin p, y (Sum.inl (Fin.castAdd 4 i)) * y (Sum.inl (Fin.castAdd 4 i))) +
      (∑ k : Fin 4, y (Sum.inl (Fin.natAdd p k)) * y (Sum.inl (Fin.natAdd p k))) := by
    have := Fin.sum_univ_add (fun i : Fin (p + 4) => y (Sum.inl i) * y (Sum.inl i)) (a := p) (b := 4)
    exact this
  rw [h_split]
  ring

private lemma fin_castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (k : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m k := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- **Fundamental `(4, 0) ↔ (0, 4)` periodicity**: `Cl(R, p, q + 4) ≃ₐ[R] Cl(R, p + 4, q)`
over any commutative ring `R`. -/
noncomputable def cliffordSwapFour (p q : ℕ) : Cl R p (q + 4) ≃ₐ[R] Cl R (p + 4) q :=
  let F := CliffordAlgebra.lift (sigForm R p (q + 4)) ⟨swapFourToFun R p q, swapFourToFun_sq R p q⟩
  let G := CliffordAlgebra.lift (sigForm R (p + 4) q) ⟨swapFourInvFun R p q, swapFourInvFun_sq R p q⟩
  AlgEquiv.ofAlgHom F G
    (by
      apply CliffordAlgebra.hom_ext
      refine LinearMap.ext fun y => ?_
      have hy : y =
          (∑ i : Fin p, y (Sum.inl (Fin.castAdd 4 i)) • Pi.single (Sum.inl (Fin.castAdd 4 i)) (1 : R)) +
          (∑ j : Fin q, y (Sum.inr j) • Pi.single (Sum.inr j) (1 : R)) +
          (∑ k : Fin 4, y (Sum.inl (Fin.natAdd p k)) • Pi.single (Sum.inl (Fin.natAdd p k)) (1 : R)) := by
        ext a
        rcases a with i | j
        · refine Fin.addCases (fun i₁ => ?_) (fun k => ?_) i
          · simp [Finset.sum_apply, Pi.single_apply, fin_castAdd_ne_natAdd]
          · simp [Finset.sum_apply, Pi.single_apply, (fin_castAdd_ne_natAdd _ _).symm]
        · simp [Finset.sum_apply, Pi.single_apply]
      have h_vol : F (swapFourVolNeg R p q) = swapFourVolPos R p q := by
        simp only [swapFourVolNeg, map_mul, F, CliffordAlgebra.lift_ι_apply]
        have hk : ∀ k : Fin 4, swapFourToFun R p q (Pi.single (Sum.inr (Fin.natAdd q k)) 1) =
            swapFourVolPos R p q *
              CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p k)) 1) := by
          intro k
          simp [swapFourToFun, Pi.single_apply, (fin_castAdd_ne_natAdd _ _).symm]
        rw [hk 0, hk 1, hk 2, hk 3]
        have hω := swapFourVolPos_anticomm R p q
        exact anticomm_four_prod_self _ _ _ _ (swapFourVolPos_sq R p q) hω.1 hω.2.1 hω.2.2.1 hω.2.2.2
      conv_lhs => rw [hy]
      conv_rhs => rw [hy]
      simp only [AlgHom.coe_toLinearMap, AlgHom.coe_comp, Function.comp_apply, LinearMap.coe_comp,
        map_add, map_sum, map_smul, AlgHom.coe_id, id_eq, G, F, CliffordAlgebra.lift_ι_apply]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp [swapFourInvFun, swapFourToFun, Pi.single_apply, fin_castAdd_ne_natAdd]
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp [swapFourInvFun, swapFourToFun, Pi.single_apply, fin_castAdd_ne_natAdd]
      · refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        simp only [swapFourInvFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
          Sum.inl.injEq, reduceCtorEq, ↓reduceIte, zero_smul,
          Finset.sum_const_zero, add_zero, zero_add, fin_castAdd_ne_natAdd]
        have h_sum_k : (∑ k' : Fin 4, (if Fin.natAdd p k' = Fin.natAdd p k then (1 : R) else 0) •
            (swapFourVolNeg R p q *
              CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q k')) 1))) =
            swapFourVolNeg R p q *
              CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q k)) 1) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro k' _ hk'; simp [hk']
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [h_sum_k, map_mul, h_vol, CliffordAlgebra.lift_ι_apply]
        have hk : swapFourToFun R p q (Pi.single (Sum.inr (Fin.natAdd q k)) 1) =
            swapFourVolPos R p q *
              CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p k)) 1) := by
          simp [swapFourToFun, Pi.single_apply, (fin_castAdd_ne_natAdd _ _).symm]
        rw [hk, ← mul_assoc, swapFourVolPos_sq, one_mul])
    (by
      apply CliffordAlgebra.hom_ext
      refine LinearMap.ext fun x => ?_
      have hx : x =
          (∑ i : Fin p, x (Sum.inl i) • Pi.single (Sum.inl i) (1 : R)) +
          (∑ j : Fin q, x (Sum.inr (Fin.castAdd 4 j)) • Pi.single (Sum.inr (Fin.castAdd 4 j)) (1 : R)) +
          (∑ k : Fin 4, x (Sum.inr (Fin.natAdd q k)) • Pi.single (Sum.inr (Fin.natAdd q k)) (1 : R)) := by
        ext a
        rcases a with i | j
        · simp [Finset.sum_apply, Pi.single_apply]
        · refine Fin.addCases (fun j₁ => ?_) (fun k => ?_) j
          · simp [Finset.sum_apply, Pi.single_apply, fin_castAdd_ne_natAdd]
          · simp [Finset.sum_apply, Pi.single_apply, (fin_castAdd_ne_natAdd _ _).symm]
      have h_vol : G (swapFourVolPos R p q) = swapFourVolNeg R p q := by
        simp only [swapFourVolPos, map_mul, G, CliffordAlgebra.lift_ι_apply]
        have hk : ∀ k : Fin 4, swapFourInvFun R p q (Pi.single (Sum.inl (Fin.natAdd p k)) 1) =
            swapFourVolNeg R p q *
              CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q k)) 1) := by
          intro k
          simp [swapFourInvFun, Pi.single_apply, (fin_castAdd_ne_natAdd _ _).symm]
        rw [hk 0, hk 1, hk 2, hk 3]
        have hω := swapFourVolNeg_anticomm R p q
        exact anticomm_four_prod_self _ _ _ _ (swapFourVolNeg_sq R p q) hω.1 hω.2.1 hω.2.2.1 hω.2.2.2
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      simp only [AlgHom.coe_toLinearMap, AlgHom.coe_comp, Function.comp_apply, LinearMap.coe_comp,
        map_add, map_sum, map_smul, AlgHom.coe_id, id_eq, G, F, CliffordAlgebra.lift_ι_apply]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp [swapFourToFun, swapFourInvFun, Pi.single_apply, fin_castAdd_ne_natAdd]
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp [swapFourToFun, swapFourInvFun, Pi.single_apply, fin_castAdd_ne_natAdd]
      · refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        simp only [swapFourToFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
          Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_smul,
          Finset.sum_const_zero, zero_add, fin_castAdd_ne_natAdd]
        have h_sum_k : (∑ k' : Fin 4, (if Fin.natAdd q k' = Fin.natAdd q k then (1 : R) else 0) •
            (swapFourVolPos R p q *
              CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p k')) 1))) =
            swapFourVolPos R p q *
              CliffordAlgebra.ι (sigForm R (p + 4) q) (Pi.single (Sum.inl (Fin.natAdd p k)) 1) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro k' _ hk'; simp [hk']
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [h_sum_k, map_mul, h_vol, CliffordAlgebra.lift_ι_apply]
        have hk : swapFourInvFun R p q (Pi.single (Sum.inl (Fin.natAdd p k)) 1) =
            swapFourVolNeg R p q *
              CliffordAlgebra.ι (sigForm R p (q + 4)) (Pi.single (Sum.inr (Fin.natAdd q k)) 1) := by
          simp [swapFourInvFun, Pi.single_apply, (fin_castAdd_ne_natAdd _ _).symm]
        rw [hk, ← mul_assoc, swapFourVolNeg_sq, one_mul])

end SwapFour

section BottPeriodicity

/-- **Complex Bott periodicity (mod 2)**: `Cl(ℂ, n + 2, 0) ≃ₐ[ℂ] M₂(Cl(ℂ, n, 0))`. -/
noncomputable def complexBottPeriodicity (n : ℕ) :
    Cl ℂ (n + 2) 0 ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) (Cl ℂ n 0) := by
  have h_iso : Cl ℂ (n + 2) 0 ≃ₐ[ℂ] Cl ℂ (n + 1) 1 := by
    let e : ((Fin (n + 2) ⊕ Fin 0) → ℂ) ≃ₗ[ℂ] ((Fin (n + 1) ⊕ Fin 1) → ℂ) :=
      { toFun := fun x => Sum.elim (fun i => x (Sum.inl i.castSucc))
          (fun _ => Complex.I * x (Sum.inl (Fin.last (n + 1))))
        invFun := fun y => Sum.elim (Fin.snoc (fun i => y (Sum.inl i)) (-Complex.I * y (Sum.inr 0)))
          (fun j => Fin.elim0 j)
        map_add' := fun x y => by
          ext a
          rcases a with i | j
          · simp
          · simp [mul_add]
        map_smul' := fun c x => by
          ext a
          rcases a with i | j
          · simp
          · simp [smul_eq_mul]; ring
        left_inv := fun x => by
          ext a
          rcases a with i | j
          · refine Fin.lastCases ?_ (fun k => ?_) i
            · simp [← mul_assoc]
            · simp
          · exact Fin.elim0 j
        right_inv := fun y => by
          ext a
          rcases a with i | j
          · simp
          · fin_cases j
            simp [← mul_assoc] }
    have hQ : ∀ x, sigForm ℂ (n + 1) 1 (e x) = sigForm ℂ (n + 2) 0 x := by
      intro x
      simp only [sigForm_apply, e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      calc (∑ x_1 : Fin (n + 1), x (Sum.inl x_1.castSucc) * x (Sum.inl x_1.castSucc)) -
            (Complex.I * x (Sum.inl (Fin.last (n + 1)))) *
              (Complex.I * x (Sum.inl (Fin.last (n + 1))))
          = (∑ x_1 : Fin (n + 1), x (Sum.inl x_1.castSucc) * x (Sum.inl x_1.castSucc)) -
              (Complex.I * Complex.I) * (x (Sum.inl (Fin.last (n + 1))) *
                x (Sum.inl (Fin.last (n + 1)))) := by ring
        _ = (∑ x_1 : Fin (n + 1), x (Sum.inl x_1.castSucc) * x (Sum.inl x_1.castSucc)) +
              x (Sum.inl (Fin.last (n + 1))) * x (Sum.inl (Fin.last (n + 1))) - 0 := by
            rw [Complex.I_mul_I]; ring
        _ = _ := by simp
    exact CliffordAlgebra.equivOfIsometry
      { toLinearEquiv := e
        map_app' := hQ }
  exact h_iso.trans (cliffordAddOneOne ℂ n 0)

noncomputable def matrixNestAlgEquiv (R A α β : Type*) [CommRing R] [Ring A]
    [Algebra R A] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    Matrix α α (Matrix β β A) ≃ₐ[R] Matrix (α × β) (α × β) A where
  toFun M := Matrix.of fun p q => M p.1 q.1 p.2 q.2
  invFun N := Matrix.of fun i j => Matrix.of fun k l => N (i, k) (j, l)
  left_inv M := by ext i j k l; rfl
  right_inv N := by ext ⟨i, k⟩ ⟨j, l⟩; rfl
  map_mul' M N := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply]
  map_add' M N := by ext ⟨i, k⟩ ⟨j, l⟩; rfl
  map_smul' r M := by ext ⟨i, k⟩ ⟨j, l⟩; rfl

/-- **Real Bott periodicity (mod 8)**: `Cl(ℝ, n + 8, 0) ≃ₐ[ℝ] M₁₆(Cl(ℝ, n, 0))`. -/
noncomputable def realBottPeriodicity (n : ℕ) :
    Cl ℝ (n + 8) 0 ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) (Cl ℝ n 0) := by
  have e0 : Cl ℝ (n + 8) 0 ≃ₐ[ℝ] Cl ℝ (n + 4) 4 := (cliffordSwapFour ℝ (n + 4) 0).symm
  have e1 : Cl ℝ (n + 4) 4 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) (Cl ℝ (n + 3) 3) :=
    cliffordAddOneOne ℝ (n + 3) 3
  have e2 : Matrix (Fin 2) (Fin 2) (Cl ℝ (n + 3) 3) ≃ₐ[ℝ]
      Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (Cl ℝ (n + 2) 2)) :=
    (cliffordAddOneOne ℝ (n + 2) 2).mapMatrix
  have e3 : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (Cl ℝ (n + 2) 2)) ≃ₐ[ℝ]
      Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (Cl ℝ (n + 1) 1))) :=
    (cliffordAddOneOne ℝ (n + 1) 1).mapMatrix.mapMatrix
  have e4 : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2)
        (Matrix (Fin 2) (Fin 2) (Cl ℝ (n + 1) 1))) ≃ₐ[ℝ]
      Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2)
        (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (Cl ℝ n 0)))) :=
    (cliffordAddOneOne ℝ n 0).mapMatrix.mapMatrix.mapMatrix
  have m1 : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2)
        (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (Cl ℝ n 0)))) ≃ₐ[ℝ]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2)
        (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (Cl ℝ n 0))) :=
    matrixNestAlgEquiv ℝ _ (Fin 2) (Fin 2)
  have m2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2)
        (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (Cl ℝ n 0))) ≃ₐ[ℝ]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Cl ℝ n 0)) :=
    (matrixNestAlgEquiv ℝ (Cl ℝ n 0) (Fin 2) (Fin 2)).mapMatrix
  have m3 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2)
        (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Cl ℝ n 0)) ≃ₐ[ℝ]
      Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Cl ℝ n 0) :=
    matrixNestAlgEquiv ℝ (Cl ℝ n 0) (Fin 2 × Fin 2) (Fin 2 × Fin 2)
  have eqv : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ≃ Fin 16 :=
    (finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv
  have m4 : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
        (Cl ℝ n 0) ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) (Cl ℝ n 0) :=
    Matrix.reindexAlgEquiv ℝ (Cl ℝ n 0) eqv
  exact e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (m1.trans (m2.trans (m3.trans m4)))))))

end BottPeriodicity

end BottPeriodicityClifford


