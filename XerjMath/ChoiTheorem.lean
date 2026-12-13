/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Choi's Theorem on Completely Positive Maps

This file formalizes Choi's theorem on completely positive linear maps between matrix
algebras `M_n(ℂ) → M_m(ℂ)`.

## Main Definitions

* `ChoiTheorem.idTensorMap`: the amplified map `(id_k ⊗ Φ)` acting on `M_{k × n}(ℂ)`.
* `ChoiTheorem.IsCompletelyPositive`: `Φ` is completely positive if `id_k ⊗ Φ` preserves
  positive semidefiniteness for every `k : ℕ`.
* `ChoiTheorem.choiMatrix`: the Choi matrix `C_Φ` with `(i, a), (j, b)` entry `Φ(Matrix.single i j 1)_{ab}`.
* `ChoiTheorem.HasKrausRep`: `Φ` admits a finite Kraus operator-sum representation
  `Φ(X) = ∑ l, V_l X V_lᴴ`.

## Main Results

* `ChoiTheorem.choi_posSemidef_of_cp`: complete positivity implies `C_Φ.PosSemidef`.
* `ChoiTheorem.kraus_of_choi_posSemidef`: `C_Φ.PosSemidef` implies `HasKrausRep Φ`.
* `ChoiTheorem.cp_of_kraus`: `HasKrausRep Φ` implies `IsCompletelyPositive Φ`.
* `ChoiTheorem.choi_theorem`: `IsCompletelyPositive Φ ↔ (choiMatrix Φ).PosSemidef ↔ HasKrausRep Φ`.
-/

@[expose] public section

namespace ChoiTheorem

open scoped Matrix ComplexOrder

/-- The amplified map `(id_k ⊗ Φ)` acting on `Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ`. -/
noncomputable def idTensorMap {n m : ℕ} (k : ℕ)
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ →ₗ[ℂ]
      Matrix (Fin k × Fin m) (Fin k × Fin m) ℂ where
  toFun M := Matrix.of fun (p, a) (q, b) => Φ (Matrix.of fun i j => M (p, i) (q, j)) a b
  map_add' M N := by
    ext ⟨p, a⟩ ⟨q, b⟩
    have hadd : (Matrix.of fun i j => (M + N) (p, i) (q, j)) =
        (Matrix.of fun i j => M (p, i) (q, j)) +
          (Matrix.of fun i j => N (p, i) (q, j)) := rfl
    change Φ (Matrix.of fun i j => (M + N) (p, i) (q, j)) a b = _
    rw [hadd, map_add]; rfl
  map_smul' c M := by
    ext ⟨p, a⟩ ⟨q, b⟩
    have hsmul : (Matrix.of fun i j => (c • M) (p, i) (q, j)) =
        c • (Matrix.of fun i j => M (p, i) (q, j)) := rfl
    change Φ (Matrix.of fun i j => (c • M) (p, i) (q, j)) a b = _
    rw [hsmul, map_smul]; rfl

/-- A linear map `Φ : M_n(ℂ) → M_m(ℂ)` is completely positive if `id_k ⊗ Φ` preserves
positive semidefiniteness for every `k : ℕ`. -/
def IsCompletelyPositive {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ),
    M.PosSemidef → (idTensorMap k Φ M).PosSemidef

/-- The Choi matrix of a linear map `Φ : M_n(ℂ) → M_m(ℂ)`, indexed by `Fin n × Fin m`. -/
noncomputable def choiMatrix {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  Matrix.of fun (i, a) (j, b) => Φ (Matrix.single i j 1) a b

/-- A linear map `Φ : M_n(ℂ) → M_m(ℂ)` admits a Kraus representation if there exist finitely
many matrices `V l : Matrix (Fin m) (Fin n) ℂ` such that `Φ X = ∑ l, V l * X * (V l)ᴴ`. -/
def HasKrausRep {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ (r : ℕ) (V : Fin r → Matrix (Fin m) (Fin n) ℂ),
    ∀ X : Matrix (Fin n) (Fin n) ℂ, Φ X = ∑ l : Fin r, V l * X * (V l)ᴴ

/-- If `Φ` is completely positive, then its Choi matrix is positive semidefinite. -/
public theorem choi_posSemidef_of_cp {n m : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hcp : IsCompletelyPositive Φ) : (choiMatrix Φ).PosSemidef := by
  let v : Fin n × Fin n → ℂ := fun (p, i) => if p = i then 1 else 0
  let E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := Matrix.vecMulVec v (star v)
  have hE_psd : E.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · ext ⟨p, i⟩ ⟨q, j⟩
      simp only [E, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        star_mul', star_star, mul_comm]
    · have h1 : star w ⬝ᵥ v = ∑ p : Fin n, star (w (p, p)) := by
        simp [dotProduct, Fintype.sum_prod_type, v]
      have h2 : star v ⬝ᵥ w = ∑ q : Fin n, w (q, q) := by
        simp [dotProduct, Fintype.sum_prod_type, v]
      have hdot : star w ⬝ᵥ E *ᵥ w = (star w ⬝ᵥ v) * (star v ⬝ᵥ w) := by
        simp only [E, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, mul_assoc,
          ← Finset.mul_sum]
        simp only [← mul_assoc, ← Finset.sum_mul]
      rw [hdot, h1, h2]
      have hconj : ∑ p : Fin n, star (w (p, p)) = star (∑ p : Fin n, w (p, p)) := by
        simp [star_sum]
      rw [hconj]
      exact star_mul_self_nonneg _
  have h_eq : idTensorMap n Φ E = choiMatrix Φ := by
    ext ⟨p, a⟩ ⟨q, b⟩
    simp only [idTensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, choiMatrix]
    refine congrArg (fun M => Φ M a b) ?_
    ext i j
    simp only [E, Matrix.vecMulVec_apply, Pi.star_apply, v, Matrix.single_apply]
    by_cases hpi : p = i <;> by_cases hqj : q = j <;> simp [hpi, hqj]
  rw [← h_eq]
  exact hcp n E hE_psd

/-- Every `X : Matrix (Fin n) (Fin n) ℂ` expands in the standard basis `Matrix.single i j 1`. -/
private lemma matrix_eq_sum_single {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    X = ∑ i : Fin n, ∑ j : Fin n, X i j • Matrix.single i j 1 := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Spectral reconstruction of a Hermitian matrix via its `eigenvectorBasis`. -/
private lemma hermitian_entry_spectral {α : Type*} [Fintype α] [DecidableEq α]
    {C : Matrix α α ℂ} (hC : C.IsHermitian) (x y : α) :
    C x y = ∑ l : α, (hC.eigenvalues l : ℂ) *
      hC.eigenvectorBasis l x * star (hC.eigenvectorBasis l y) := by
  have hspec := hC.spectral_theorem
  have hxy := congrFun (congrFun hspec x) y
  rw [hxy]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    hC.eigenvectorUnitary_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single l]
  · simp [mul_assoc]; ring
  · intro k _ hkl; simp [hkl]
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- If the Choi matrix of `Φ` is positive semidefinite, then `Φ` admits a Kraus representation. -/
public theorem kraus_of_choi_posSemidef {n m : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hC : (choiMatrix Φ).PosSemidef) : HasKrausRep Φ := by
  let hH := hC.isHermitian
  let r := Fintype.card (Fin n × Fin m)
  let e : Fin r ≃ Fin n × Fin m := (Fintype.equivFin (Fin n × Fin m)).symm
  let V : Fin r → Matrix (Fin m) (Fin n) ℂ := fun k =>
    Matrix.of fun a i =>
      (Real.sqrt (hH.eigenvalues (e k)) : ℂ) * hH.eigenvectorBasis (e k) (i, a)
  refine ⟨r, V, fun X => ?_⟩
  ext a b
  have hX : Φ X a b = ∑ i : Fin n, ∑ j : Fin n, X i j * choiMatrix Φ (i, a) (j, b) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, choiMatrix,
      Matrix.of_apply]
  rw [hX]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
    star_mul']
  have hspec : ∀ i j : Fin n,
      choiMatrix Φ (i, a) (j, b) = ∑ k : Fin r,
        ((Real.sqrt (hH.eigenvalues (e k)) : ℂ) * hH.eigenvectorBasis (e k) (i, a)) *
          (star (hH.eigenvectorBasis (e k) (j, b)) * (Real.sqrt (hH.eigenvalues (e k)) : ℂ)) := by
    intro i j
    rw [hermitian_entry_spectral hH (i, a) (j, b)]
    refine (Fintype.sum_equiv e _ _ fun k => ?_).symm
    have hnn : 0 ≤ hH.eigenvalues (e k) := hC.eigenvalues_nonneg (e k)
    have hsq : (Real.sqrt (hH.eigenvalues (e k)) : ℂ) * (Real.sqrt (hH.eigenvalues (e k)) : ℂ) =
        (hH.eigenvalues (e k) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
    calc ((Real.sqrt (hH.eigenvalues (e k)) : ℂ) * hH.eigenvectorBasis (e k) (i, a)) *
          (star (hH.eigenvectorBasis (e k) (j, b)) * (Real.sqrt (hH.eigenvalues (e k)) : ℂ))
        = ((Real.sqrt (hH.eigenvalues (e k)) : ℂ) * (Real.sqrt (hH.eigenvalues (e k)) : ℂ)) *
            hH.eigenvectorBasis (e k) (i, a) * star (hH.eigenvectorBasis (e k) (j, b)) := by ring
      _ = (hH.eigenvalues (e k) : ℂ) * hH.eigenvectorBasis (e k) (i, a) *
            star (hH.eigenvectorBasis (e k) (j, b)) := by rw [hsq]
  simp_rw [hspec]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.star_def, Complex.conj_ofReal]
  ring

/-- If `Φ` admits a Kraus representation, then `Φ` is completely positive. -/
public theorem cp_of_kraus {n m : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hkraus : HasKrausRep Φ) : IsCompletelyPositive Φ := by
  obtain ⟨r, V, hV⟩ := hkraus
  intro k M hM
  let B : Fin r → Matrix (Fin k × Fin m) (Fin k × Fin n) ℂ := fun l =>
    Matrix.of fun (p, a) (q, i) => if p = q then V l a i else 0
  have hid : idTensorMap k Φ M = ∑ l : Fin r, B l * M * (B l)ᴴ := by
    ext ⟨p, a⟩ ⟨q, b⟩
    simp only [idTensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hV,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, B]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q]
    · simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single p]
      · simp
      · intro p' _ hp'; simp [Ne.symm hp']
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro q' _ hq'
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hq'.symm]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  rw [hid]
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert l s hls ih =>
    rw [Finset.sum_insert hls]
    exact (hM.mul_mul_conjTranspose_same (B l)).add ih

/-- **Choi's theorem on completely positive maps** (Q5103861): a linear map
`Φ : M_n(ℂ) → M_m(ℂ)` is completely positive if and only if its Choi matrix is positive
semidefinite, if and only if it admits a finite Kraus operator-sum representation. -/
public theorem choi_theorem {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    (IsCompletelyPositive Φ ↔ (choiMatrix Φ).PosSemidef) ∧
      ((choiMatrix Φ).PosSemidef ↔ HasKrausRep Φ) :=
  ⟨⟨choi_posSemidef_of_cp, fun hC => cp_of_kraus (kraus_of_choi_posSemidef hC)⟩,
   ⟨kraus_of_choi_posSemidef, fun hK => choi_posSemidef_of_cp (cp_of_kraus hK)⟩⟩

end ChoiTheorem
