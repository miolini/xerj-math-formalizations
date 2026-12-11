module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hellmann–Feynman Theorem

This file proves the Hellmann–Feynman theorem (`Q906809` in the Xerj Math observatory / Mathlib
1000+ list) in complex and real Hilbert spaces as well as for Hermitian and real symmetric
matrices:

## Main results

* `HellmannFeynman.complex_of_isSymmetric`: complex inner product space form assuming
  `∀ x y, inner ℂ (H t₀ x) y = inner ℂ x (H t₀ y)`.
* `HellmannFeynman.complex`: complex Hilbert space form assuming `IsSelfAdjoint (H t₀)`.
* `HellmannFeynman.complex_re`: real-part form `E' = (inner ℂ (ψ t₀) (H' (ψ t₀))).re`.
* `HellmannFeynman.real_of_isSymmetric` and `HellmannFeynman.real`: real Hilbert space forms.
* `HellmannFeynman.hermitian_matrix`: Hermitian matrix form on `EuclideanSpace ℂ (Fin n)`.
* `HellmannFeynman.symm_matrix`: real symmetric matrix form on `EuclideanSpace ℝ (Fin n)`.
-/

namespace HellmannFeynman

/-- Derivative of `t ↦ inner ℂ (f t) (g t)` as a function `ℝ → ℂ`. -/
private lemma hasDerivAt_inner_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f g : ℝ → E} {f' g' : E} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t => inner ℂ (f t) (g t)) (inner ℂ f' (g t₀) + inner ℂ (f t₀) g') t₀ := by
  let B : E →L[ℝ] E →L[ℝ] ℂ :=
    LinearMap.mkContinuous₂
      { toFun := fun x =>
          { toFun := fun y => inner ℂ x y
            map_add' := fun y₁ y₂ => inner_add_right x y₁ y₂
            map_smul' := fun r y => by
              change inner ℂ x ((r : ℂ) • y) = r • inner ℂ x y
              rw [inner_smul_right, Complex.real_smul] }
        map_add' := fun x₁ x₂ => by ext y; exact inner_add_left x₁ x₂ y
        map_smul' := fun r x => by
          ext y
          change inner ℂ ((r : ℂ) • x) y = r • inner ℂ x y
          rw [inner_smul_left, Complex.conj_ofReal, Complex.real_smul] }
      1
      (fun x y => by simpa using norm_inner_le_norm x y)
  have hB : ∀ x y : E, B x y = inner ℂ x y := fun _ _ => rfl
  have hd : HasDerivAt (fun t => B (f t) (g t)) (B f' (g t₀) + B (f t₀) g') t₀ := by
    have h1 := ((B.hasFDerivAt.comp t₀ hf.hasFDerivAt).clm_apply hg.hasFDerivAt).hasDerivAt
    simpa [add_comm] using h1
  simpa only [hB] using hd

/-- Derivative of `t ↦ (H t) (ψ t)` for `H : ℝ → (E →L[ℝ] E)` and `ψ : ℝ → E`. -/
private lemma hasDerivAt_clm_apply_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ → (E →L[ℝ] E)} {H' : E →L[ℝ] E} {ψ : ℝ → E} {ψ' : E} {t₀ : ℝ}
    (hH : HasDerivAt H H' t₀) (hψ : HasDerivAt ψ ψ' t₀) :
    HasDerivAt (fun t => H t (ψ t)) (H' (ψ t₀) + H t₀ ψ') t₀ := by
  have h1 := (hH.hasFDerivAt.clm_apply hψ.hasFDerivAt).hasDerivAt
  simpa [add_comm] using h1

/-- Derivative of `t ↦ (H t) (ψ t)` for `H : ℝ → (E →L[ℂ] E)` and `ψ : ℝ → E`. -/
private lemma hasDerivAt_clm_apply_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {H : ℝ → (E →L[ℂ] E)} {H' : E →L[ℂ] E} {ψ : ℝ → E} {ψ' : E} {t₀ : ℝ}
    (hH : HasDerivAt H H' t₀) (hψ : HasDerivAt ψ ψ' t₀) :
    HasDerivAt (fun t => H t (ψ t)) (H' (ψ t₀) + H t₀ ψ') t₀ := by
  let R : (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
    LinearMap.mkContinuous
      { toFun := ContinuousLinearMap.restrictScalars ℝ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun T => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => T.le_opNorm x)
  have hH' : HasDerivAt (fun t => (H t).restrictScalars ℝ) (H'.restrictScalars ℝ) t₀ :=
    R.hasFDerivAt.comp_hasDerivAt t₀ hH
  simpa using hasDerivAt_clm_apply_real hH' hψ

/-- Core complex Hellmann–Feynman algebra given a symmetric map `H₀ : E → E` and a path `v`
with `v t = (E_val t : ℂ) • ψ t` and derivative `v_H' + H₀ ψ'` at `t₀`. -/
private lemma complex_core {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H₀ : E → E} {v ψ : ℝ → E} {v_H' ψ' : E} {E_val : ℝ → ℝ} {E' t₀ : ℝ}
    (hH_symm : ∀ x y : E, inner ℂ (H₀ x) y = inner ℂ x (H₀ y))
    (hv₀ : v t₀ = H₀ (ψ t₀))
    (hnorm : ∀ t, ‖ψ t‖ = 1)
    (heig : ∀ t, v t = (E_val t : ℂ) • ψ t)
    (hv : HasDerivAt v (v_H' + H₀ ψ') t₀)
    (hψ : HasDerivAt ψ ψ' t₀)
    (hE : HasDerivAt E_val E' t₀) :
    (E' : ℂ) = inner ℂ (ψ t₀) v_H' := by
  have hinner_one : ∀ t, inner ℂ (ψ t) (ψ t) = (1 : ℂ) := fun t => by
    rw [inner_self_eq_norm_sq_to_K, hnorm t]
    simp
  have hnorm_deriv : inner ℂ ψ' (ψ t₀) + inner ℂ (ψ t₀) ψ' = 0 := by
    have hd1 := hasDerivAt_inner_complex hψ hψ
    have hd2 : HasDerivAt (fun t => inner ℂ (ψ t) (ψ t)) (0 : ℂ) t₀ := by
      simp_rw [hinner_one]
      exact hasDerivAt_const t₀ (1 : ℂ)
    exact hd1.unique hd2
  have hE_eq : (fun t => (E_val t : ℂ)) = fun t => inner ℂ (ψ t) (v t) := by
    ext t
    rw [heig t, inner_smul_right, hinner_one t, mul_one]
  have hd_lhs : HasDerivAt (fun t => (E_val t : ℂ)) (E' : ℂ) t₀ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t₀ hE
  have hd_rhs : HasDerivAt (fun t => inner ℂ (ψ t) (v t))
      (inner ℂ ψ' (v t₀) + inner ℂ (ψ t₀) (v_H' + H₀ ψ')) t₀ :=
    hasDerivAt_inner_complex hψ hv
  rw [← hE_eq] at hd_rhs
  have huniq := hd_lhs.unique hd_rhs
  have hH₀ψ : H₀ (ψ t₀) = (E_val t₀ : ℂ) • ψ t₀ := hv₀.symm.trans (heig t₀)
  rw [inner_add_right, heig t₀, inner_smul_right, ← hH_symm (ψ t₀) ψ', hH₀ψ,
    inner_smul_left, Complex.conj_ofReal] at huniq
  calc
    (E' : ℂ)
      = (E_val t₀ : ℂ) * inner ℂ ψ' (ψ t₀) +
          (inner ℂ (ψ t₀) v_H' + (E_val t₀ : ℂ) * inner ℂ (ψ t₀) ψ') := huniq
    _ = inner ℂ (ψ t₀) v_H' +
          (E_val t₀ : ℂ) * (inner ℂ ψ' (ψ t₀) + inner ℂ (ψ t₀) ψ') := by ring
    _ = inner ℂ (ψ t₀) v_H' := by rw [hnorm_deriv, mul_zero, add_zero]

/-- Core real Hellmann–Feynman algebra. -/
private lemma real_core {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H₀ : E → E} {v ψ : ℝ → E} {v_H' ψ' : E} {E_val : ℝ → ℝ} {E' t₀ : ℝ}
    (hH_symm : ∀ x y : E, inner ℝ (H₀ x) y = inner ℝ x (H₀ y))
    (hv₀ : v t₀ = H₀ (ψ t₀))
    (hnorm : ∀ t, ‖ψ t‖ = 1)
    (heig : ∀ t, v t = E_val t • ψ t)
    (hv : HasDerivAt v (v_H' + H₀ ψ') t₀)
    (hψ : HasDerivAt ψ ψ' t₀)
    (hE : HasDerivAt E_val E' t₀) :
    E' = inner ℝ (ψ t₀) v_H' := by
  have hinner_one : ∀ t, inner ℝ (ψ t) (ψ t) = 1 := fun t => by
    rw [real_inner_self_eq_norm_sq, hnorm t, one_pow]
  have hnorm_deriv : inner ℝ (ψ t₀) ψ' + inner ℝ ψ' (ψ t₀) = 0 := by
    have hd1 := hψ.inner ℝ hψ
    have hd2 : HasDerivAt (fun t => inner ℝ (ψ t) (ψ t)) (0 : ℝ) t₀ := by
      simp_rw [hinner_one]
      exact hasDerivAt_const t₀ (1 : ℝ)
    exact hd1.unique hd2
  have hE_eq : E_val = fun t => inner ℝ (ψ t) (v t) := by
    ext t
    rw [heig t, inner_smul_right, hinner_one t, mul_one]
  have hd_rhs := hψ.inner ℝ hv
  rw [← hE_eq] at hd_rhs
  have huniq := hE.unique hd_rhs
  have hH₀ψ : H₀ (ψ t₀) = E_val t₀ • ψ t₀ := hv₀.symm.trans (heig t₀)
  rw [inner_add_right, heig t₀, inner_smul_right, ← hH_symm (ψ t₀) ψ', hH₀ψ,
    inner_smul_left] at huniq
  simp only [starRingEnd_apply, star_trivial] at huniq
  calc
    E' = inner ℝ (ψ t₀) v_H' + E_val t₀ * (inner ℝ (ψ t₀) ψ' + inner ℝ ψ' (ψ t₀)) := by
          rw [huniq]; ring
    _ = inner ℝ (ψ t₀) v_H' := by rw [hnorm_deriv, mul_zero, add_zero]

end HellmannFeynman

public section

namespace HellmannFeynman

/-- **Hellmann–Feynman theorem** (complex inner product space, symmetric operator form):
if `H t₀` is symmetric, `‖ψ t‖ = 1`, `H t (ψ t) = (E_val t : ℂ) • ψ t`, and `H`, `ψ`, `E_val`
are differentiable at `t₀`, then `(E' : ℂ) = inner ℂ (ψ t₀) (H' (ψ t₀))`. -/
theorem complex_of_isSymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : ℝ → (E →L[ℂ] E)} {H' : E →L[ℂ] E} {ψ : ℝ → E} {ψ' : E}
    {E_val : ℝ → ℝ} {E' t₀ : ℝ}
    (hH_symm : ∀ x y : E, inner ℂ (H t₀ x) y = inner ℂ x (H t₀ y))
    (hnorm : ∀ t, ‖ψ t‖ = 1)
    (heig : ∀ t, H t (ψ t) = (E_val t : ℂ) • ψ t)
    (hH : HasDerivAt H H' t₀)
    (hψ : HasDerivAt ψ ψ' t₀)
    (hE : HasDerivAt E_val E' t₀) :
    (E' : ℂ) = inner ℂ (ψ t₀) (H' (ψ t₀)) :=
  complex_core hH_symm rfl hnorm heig (hasDerivAt_clm_apply_complex hH hψ) hψ hE

/-- **Hellmann–Feynman theorem** (complex Hilbert space, `IsSelfAdjoint` form):
`(E' : ℂ) = inner ℂ (ψ t₀) (H' (ψ t₀))`. -/
theorem complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {H : ℝ → (E →L[ℂ] E)} {H' : E →L[ℂ] E} {ψ : ℝ → E} {ψ' : E}
    {E_val : ℝ → ℝ} {E' t₀ : ℝ}
    (hH_sa : IsSelfAdjoint (H t₀))
    (hnorm : ∀ t, ‖ψ t‖ = 1)
    (heig : ∀ t, H t (ψ t) = (E_val t : ℂ) • ψ t)
    (hH : HasDerivAt H H' t₀)
    (hψ : HasDerivAt ψ ψ' t₀)
    (hE : HasDerivAt E_val E' t₀) :
    (E' : ℂ) = inner ℂ (ψ t₀) (H' (ψ t₀)) :=
  complex_of_isSymmetric
    (fun x y => (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH_sa) x y)
    hnorm heig hH hψ hE

/-- **Hellmann–Feynman theorem** (complex Hilbert space, real-part form):
`E' = (inner ℂ (ψ t₀) (H' (ψ t₀))).re`. -/
theorem complex_re {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {H : ℝ → (E →L[ℂ] E)} {H' : E →L[ℂ] E} {ψ : ℝ → E} {ψ' : E}
    {E_val : ℝ → ℝ} {E' t₀ : ℝ}
    (hH_sa : IsSelfAdjoint (H t₀))
    (hnorm : ∀ t, ‖ψ t‖ = 1)
    (heig : ∀ t, H t (ψ t) = (E_val t : ℂ) • ψ t)
    (hH : HasDerivAt H H' t₀)
    (hψ : HasDerivAt ψ ψ' t₀)
    (hE : HasDerivAt E_val E' t₀) :
    E' = (inner ℂ (ψ t₀) (H' (ψ t₀))).re := by
  have h := complex hH_sa hnorm heig hH hψ hE
  simpa using congrArg Complex.re h

/-- **Hellmann–Feynman theorem** (real inner product space, symmetric operator form):
`E' = inner ℝ (ψ t₀) (H' (ψ t₀))`. -/
theorem real_of_isSymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : ℝ → (E →L[ℝ] E)} {H' : E →L[ℝ] E} {ψ : ℝ → E} {ψ' : E}
    {E_val : ℝ → ℝ} {E' t₀ : ℝ}
    (hH_symm : ∀ x y : E, inner ℝ (H t₀ x) y = inner ℝ x (H t₀ y))
    (hnorm : ∀ t, ‖ψ t‖ = 1)
    (heig : ∀ t, H t (ψ t) = E_val t • ψ t)
    (hH : HasDerivAt H H' t₀)
    (hψ : HasDerivAt ψ ψ' t₀)
    (hE : HasDerivAt E_val E' t₀) :
    E' = inner ℝ (ψ t₀) (H' (ψ t₀)) :=
  real_core hH_symm rfl hnorm heig (hasDerivAt_clm_apply_real hH hψ) hψ hE

/-- **Hellmann–Feynman theorem** (real Hilbert space, `IsSelfAdjoint` form):
`E' = inner ℝ (ψ t₀) (H' (ψ t₀))`. -/
theorem real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : ℝ → (E →L[ℝ] E)} {H' : E →L[ℝ] E} {ψ : ℝ → E} {ψ' : E}
    {E_val : ℝ → ℝ} {E' t₀ : ℝ}
    (hH_sa : IsSelfAdjoint (H t₀))
    (hnorm : ∀ t, ‖ψ t‖ = 1)
    (heig : ∀ t, H t (ψ t) = E_val t • ψ t)
    (hH : HasDerivAt H H' t₀)
    (hψ : HasDerivAt ψ ψ' t₀)
    (hE : HasDerivAt E_val E' t₀) :
    E' = inner ℝ (ψ t₀) (H' (ψ t₀)) :=
  real_of_isSymmetric
    (fun x y => (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH_sa) x y)
    hnorm heig hH hψ hE

/-- **Hellmann–Feynman theorem** (Hermitian matrix form):
for a differentiable family of Hermitian matrices `H : ℝ → Matrix (Fin n) (Fin n) ℂ` with
normalized eigenvectors `ψ : ℝ → EuclideanSpace ℂ (Fin n)` and eigenvalues `E_val : ℝ → ℝ`,
`(E' : ℂ) = inner ℂ (ψ t₀) (WithLp.toLp 2 (H'.mulVec (ψ t₀)))`. -/
theorem hermitian_matrix {n : ℕ}
    {H : ℝ → Matrix (Fin n) (Fin n) ℂ} {H' : Matrix (Fin n) (Fin n) ℂ}
    {ψ : ℝ → EuclideanSpace ℂ (Fin n)} {ψ' : EuclideanSpace ℂ (Fin n)}
    {E_val : ℝ → ℝ} {E' t₀ : ℝ}
    (hH_herm : (H t₀).IsHermitian)
    (hnorm : ∀ t, ‖ψ t‖ = 1)
    (heig : ∀ t, WithLp.toLp 2 ((H t).mulVec (ψ t)) = (E_val t : ℂ) • ψ t)
    (hH : ∀ i j, HasDerivAt (fun t => H t i j) (H' i j) t₀)
    (hψ : HasDerivAt ψ ψ' t₀)
    (hE : HasDerivAt E_val E' t₀) :
    (E' : ℂ) = inner ℂ (ψ t₀) (WithLp.toLp 2 (H'.mulVec (ψ t₀))) := by
  have hsymm : ∀ x y : EuclideanSpace ℂ (Fin n),
      inner ℂ (WithLp.toLp 2 ((H t₀).mulVec x) : EuclideanSpace ℂ (Fin n)) y =
        inner ℂ x (WithLp.toLp 2 ((H t₀).mulVec y) : EuclideanSpace ℂ (Fin n)) := by
    intro x y
    simp only [PiLp.inner_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, Finset.mul_sum, Finset.sum_mul, map_sum, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (H t₀ j i) = H t₀ i j := by
      have := congrFun (congrFun hH_herm.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [← hij]
    simp only [starRingEnd_apply]
    ring
  have hψ_coord : ∀ j : Fin n, HasDerivAt (fun t => ψ t j) (ψ' j) t₀ := fun j =>
    ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t₀ hψ
  have hv_pi : HasDerivAt (fun t => (H t).mulVec (ψ t))
      (H'.mulVec (ψ t₀) + (H t₀).mulVec ψ') t₀ := by
    rw [hasDerivAt_pi]
    intro i
    have hsum : HasDerivAt (fun t => ∑ j : Fin n, H t i j * ψ t j)
        (∑ j : Fin n, (H' i j * ψ t₀ j + H t₀ i j * ψ' j)) t₀ := by
      convert HasDerivAt.sum (u := Finset.univ) fun j _ => (hH i j).mul (hψ_coord j) using 1
      ext t
      simp
    simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using hsum
  have hv : HasDerivAt (fun t => (WithLp.toLp 2 ((H t).mulVec (ψ t)) : EuclideanSpace ℂ (Fin n)))
      ((WithLp.toLp 2 (H'.mulVec (ψ t₀)) : EuclideanSpace ℂ (Fin n)) +
        (WithLp.toLp 2 ((H t₀).mulVec ψ') : EuclideanSpace ℂ (Fin n))) t₀ := by
    let e : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)).symm.toContinuousLinearMap
    exact e.hasFDerivAt.comp_hasDerivAt t₀ hv_pi
  exact complex_core hsymm rfl hnorm heig hv hψ hE

/-- **Hellmann–Feynman theorem** (real symmetric matrix form):
for a differentiable family of real symmetric matrices `H : ℝ → Matrix (Fin n) (Fin n) ℝ` with
normalized eigenvectors `ψ : ℝ → EuclideanSpace ℝ (Fin n)` and eigenvalues `E_val : ℝ → ℝ`,
`E' = inner ℝ (ψ t₀) (WithLp.toLp 2 (H'.mulVec (ψ t₀)))`. -/
theorem symm_matrix {n : ℕ}
    {H : ℝ → Matrix (Fin n) (Fin n) ℝ} {H' : Matrix (Fin n) (Fin n) ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} {ψ' : EuclideanSpace ℝ (Fin n)}
    {E_val : ℝ → ℝ} {E' t₀ : ℝ}
    (hH_symm : (H t₀).IsSymm)
    (hnorm : ∀ t, ‖ψ t‖ = 1)
    (heig : ∀ t, WithLp.toLp 2 ((H t).mulVec (ψ t)) = E_val t • ψ t)
    (hH : ∀ i j, HasDerivAt (fun t => H t i j) (H' i j) t₀)
    (hψ : HasDerivAt ψ ψ' t₀)
    (hE : HasDerivAt E_val E' t₀) :
    E' = inner ℝ (ψ t₀) (WithLp.toLp 2 (H'.mulVec (ψ t₀))) := by
  have hsymm : ∀ x y : EuclideanSpace ℝ (Fin n),
      inner ℝ (WithLp.toLp 2 ((H t₀).mulVec x) : EuclideanSpace ℝ (Fin n)) y =
        inner ℝ x (WithLp.toLp 2 ((H t₀).mulVec y) : EuclideanSpace ℝ (Fin n)) := by
    intro x y
    simp only [PiLp.inner_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : H t₀ j i = H t₀ i j := congrFun (congrFun hH_symm.eq i) j
    rw [hij]
    ring
  have hψ_coord : ∀ j : Fin n, HasDerivAt (fun t => ψ t j) (ψ' j) t₀ := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t₀ hψ
  have hv_pi : HasDerivAt (fun t => (H t).mulVec (ψ t))
      (H'.mulVec (ψ t₀) + (H t₀).mulVec ψ') t₀ := by
    rw [hasDerivAt_pi]
    intro i
    have hsum : HasDerivAt (fun t => ∑ j : Fin n, H t i j * ψ t j)
        (∑ j : Fin n, (H' i j * ψ t₀ j + H t₀ i j * ψ' j)) t₀ := by
      convert HasDerivAt.sum (u := Finset.univ) fun j _ => (hH i j).mul (hψ_coord j) using 1
      ext t
      simp
    simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using hsum
  have hv : HasDerivAt (fun t => (WithLp.toLp 2 ((H t).mulVec (ψ t)) : EuclideanSpace ℝ (Fin n)))
      ((WithLp.toLp 2 (H'.mulVec (ψ t₀)) : EuclideanSpace ℝ (Fin n)) +
        (WithLp.toLp 2 ((H t₀).mulVec ψ') : EuclideanSpace ℝ (Fin n))) t₀ := by
    let e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
    exact e.hasFDerivAt.comp_hasDerivAt t₀ hv_pi
  exact real_core hsymm rfl hnorm heig hv hψ hE

end HellmannFeynman

end
