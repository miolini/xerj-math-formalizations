module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.FreeAlgebra
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Specht's Theorem

This file formalizes **Specht's theorem** (`Q7574438`) for complex `n × n` matrices:
two matrices `A, B : Matrix (Fin n) (Fin n) ℂ` are unitarily equivalent if and only if
`trace (evalWord w A) = trace (evalWord w B)` for every finite word `w : List Bool` in `A`
and `A*` (`star A`).

## Main declarations

- `SpechtTheorem.evalWord`: evaluates a word `w : List Bool` on `A` and `star A`.
- `SpechtTheorem.UnitarilyEquivalent`: unitary equivalence `U * A * star U = B`.
- `SpechtTheorem.specht_forward`: unitarily equivalent matrices have equal word traces.
- `SpechtTheorem.trace_preserving_star_alg_unitary`: every trace-preserving `*-algebra`
  homomorphism from a `*-subalgebra` of `Matrix (Fin n) (Fin n) ℂ` into
  `Matrix (Fin n) (Fin n) ℂ` is implemented by conjugation with a unitary matrix.
- `SpechtTheorem.specht_backward`: equality of all word traces implies unitary equivalence.
- `SpechtTheorem.specht_theorem`: the full iff characterization.
-/

public section

namespace SpechtTheorem

open Matrix

/-- Evaluate a word `w : List Bool` in `A` (`true`) and `star A` (`false`). -/
def evalWord {n : ℕ} (w : List Bool) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (w.map (fun b => if b then A else star A)).prod

/-- Two `n × n` complex matrices are unitarily equivalent if `B = U * A * star U` for some
`U ∈ Matrix.unitaryGroup (Fin n) ℂ`. -/
def UnitarilyEquivalent {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
    (U : Matrix (Fin n) (Fin n) ℂ) * A * star (U : Matrix (Fin n) (Fin n) ℂ) = B

private lemma evalWord_unitary_conj {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (w : List Bool) :
    evalWord w ((U : Matrix (Fin n) (Fin n) ℂ) * A * star (U : Matrix (Fin n) (Fin n) ℂ)) =
      (U : Matrix (Fin n) (Fin n) ℂ) * evalWord w A * star (U : Matrix (Fin n) (Fin n) ℂ) := by
  have hU1 : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp U.2
  have hU2 : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  induction w with
  | nil =>
    simp [evalWord, hU1]
  | cons b ws ih =>
    simp only [evalWord, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    cases b
    · have hstar : star ((U : Matrix (Fin n) (Fin n) ℂ) * A *
          star (U : Matrix (Fin n) (Fin n) ℂ)) =
          (U : Matrix (Fin n) (Fin n) ℂ) * star A * star (U : Matrix (Fin n) (Fin n) ℂ) := by
        simp [mul_assoc]
      simp only [Bool.false_eq_true, ↓reduceIte, hstar]
      calc
        ((U : Matrix (Fin n) (Fin n) ℂ) * star A * star (U : Matrix (Fin n) (Fin n) ℂ)) *
            ((U : Matrix (Fin n) (Fin n) ℂ) * (ws.map (fun b => if b then A else star A)).prod *
              star (U : Matrix (Fin n) (Fin n) ℂ))
          = (U : Matrix (Fin n) (Fin n) ℂ) * star A *
              (star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)) *
              (ws.map (fun b => if b then A else star A)).prod *
              star (U : Matrix (Fin n) (Fin n) ℂ) := by simp only [mul_assoc]
        _ = (U : Matrix (Fin n) (Fin n) ℂ) * (star A *
              (ws.map (fun b => if b then A else star A)).prod) *
              star (U : Matrix (Fin n) (Fin n) ℂ) := by
            rw [hU2, mul_one]; simp only [mul_assoc]
    · simp only [↓reduceIte]
      calc
        ((U : Matrix (Fin n) (Fin n) ℂ) * A * star (U : Matrix (Fin n) (Fin n) ℂ)) *
            ((U : Matrix (Fin n) (Fin n) ℂ) * (ws.map (fun b => if b then A else star A)).prod *
              star (U : Matrix (Fin n) (Fin n) ℂ))
          = (U : Matrix (Fin n) (Fin n) ℂ) * A *
              (star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)) *
              (ws.map (fun b => if b then A else star A)).prod *
              star (U : Matrix (Fin n) (Fin n) ℂ) := by simp only [mul_assoc]
        _ = (U : Matrix (Fin n) (Fin n) ℂ) * (A *
              (ws.map (fun b => if b then A else star A)).prod) *
              star (U : Matrix (Fin n) (Fin n) ℂ) := by
            rw [hU2, mul_one]; simp only [mul_assoc]

/-- Forward direction of Specht's theorem: unitarily equivalent matrices have equal traces
on all words in `A` and `star A`. -/
theorem specht_forward {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : UnitarilyEquivalent A B) (w : List Bool) :
    (evalWord w A).trace = (evalWord w B).trace := by
  rcases h with ⟨U, rfl⟩
  rw [evalWord_unitary_conj]
  have hU2 : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  rw [Matrix.trace_mul_comm ((U : Matrix (Fin n) (Fin n) ℂ) * evalWord w A)
      (star (U : Matrix (Fin n) (Fin n) ℂ)),
    ← mul_assoc, hU2, one_mul]

section BackwardHelpers

private lemma trace_star_mul_self_re {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (star M * M).trace.re = ∑ i : Fin n, ∑ j : Fin n, ‖M j i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, RCLike.star_def,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma eq_zero_of_trace_star_mul_self_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (h : (star M * M).trace = 0) : M = 0 := by
  have hre : (∑ i : Fin n, ∑ j : Fin n, ‖M j i‖ ^ 2) = 0 := by
    rw [← trace_star_mul_self_re, h, Complex.zero_re]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (∑ j : Fin n, ‖M j i‖ ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _).mp hre
  ext j i
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖M j i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp (h1 i (Finset.mem_univ i))
  have h3 := h2 j (Finset.mem_univ j)
  have hnorm : ‖M j i‖ = 0 := sq_eq_zero_iff.mp h3
  exact norm_eq_zero.mp hnorm

private lemma trace_star_mul_self_pos_of_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M ≠ 0) : 0 < (star M * M).trace.re := by
  have hnonneg : 0 ≤ (star M * M).trace.re := by
    rw [trace_star_mul_self_re]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  refine lt_of_le_of_ne hnonneg ?_
  intro heq
  apply hM
  have hzero : (∑ i : Fin n, ∑ j : Fin n, ‖M j i‖ ^ 2) = 0 := by
    rw [← trace_star_mul_self_re, ← heq]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (∑ j : Fin n, ‖M j i‖ ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _).mp hzero
  ext j i
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖M j i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp (h1 i (Finset.mem_univ i))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j)))

private lemma toEuclideanLin_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    (M * N).toEuclideanLin = M.toEuclideanLin ∘ₗ N.toEuclideanLin := by
  ext v i
  simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin = LinearMap.id := by
  ext v i
  simp [Matrix.toEuclideanLin]

private lemma inner_toEuclideanLin_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (M.toEuclideanLin x) y = inner ℂ x ((star M).toEuclideanLin y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.star_eq_conjTranspose, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
    Pi.star_apply, RCLike.star_def, map_sum, map_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma star_mul_toEuclideanLin_inner {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    ‖M.toEuclideanLin v‖ ^ 2 = (inner ℂ v ((star M * M).toEuclideanLin v)).re := by
  rw [toEuclideanLin_mul, LinearMap.comp_apply, ← inner_toEuclideanLin_left,
    inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Matrix representation of the orthogonal projection onto `W : Submodule ℂ (EuclideanSpace ℂ (Fin n))`. -/
private noncomputable def projMatrix {n : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
    (W.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))

private lemma projMatrix_toEuclideanLin {n : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    (projMatrix W).toEuclideanLin =
      (W.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) := by
  apply (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.ext
  intro j
  ext i
  simp only [projMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have h1 : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
      (W.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) i j =
      (W.starProjection (EuclideanSpace.single j 1)).ofLp i := by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact EuclideanSpace.basisFun_repr (Fin n) ℂ (W.starProjection (EuclideanSpace.single j 1)) i
  have hsingle : ∀ k : Fin n, (EuclideanSpace.single j (1 : ℂ)).ofLp k = if k = j then 1 else 0 := by
    intro k
    simp [EuclideanSpace.single]
  simp_rw [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact h1

private lemma projMatrix_mul_self {n : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    projMatrix W * projMatrix W = projMatrix W := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_mul, projMatrix_toEuclideanLin]
  ext v i
  have h := ContinuousLinearMap.ext_iff.mp (Submodule.isIdempotentElem_starProjection W).eq v
  exact congr_arg (fun x : EuclideanSpace ℂ (Fin n) => x.ofLp i) h

private lemma projMatrix_star {n : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    star (projMatrix W) = projMatrix W := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [← inner_toEuclideanLin_left, projMatrix_toEuclideanLin]
  exact Submodule.inner_starProjection_left_eq_right W y x

private lemma projMatrix_comm_of_invariant {n : ℕ}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ v ∈ W, M.toEuclideanLin v ∈ W)
    (hMs : ∀ v ∈ W, (star M).toEuclideanLin v ∈ W) :
    M * projMatrix W = projMatrix W * M := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_mul, toEuclideanLin_mul, projMatrix_toEuclideanLin]
  ext v i
  have h1 : M.toEuclideanLin (W.starProjection v) ∈ W :=
    hM _ (Submodule.starProjection_apply_mem W v)
  have h2 : W.starProjection (M.toEuclideanLin (W.starProjection v)) =
      M.toEuclideanLin (W.starProjection v) :=
    Submodule.starProjection_eq_self_iff.mpr h1
  have h3 : W.starProjection (M.toEuclideanLin (v - W.starProjection v)) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    intro w hw
    rw [inner_eq_zero_symm, inner_toEuclideanLin_left]
    have h4 : (star M).toEuclideanLin w ∈ W := hMs w hw
    have horth : v - W.starProjection v ∈ Wᗮ := by
      have hs := Submodule.starProjection_add_starProjection_orthogonal (K := W) v
      have hsub : v - W.starProjection v = Wᗮ.starProjection v := (eq_sub_of_add_eq' hs).symm
      rw [hsub]
      exact Submodule.starProjection_apply_mem Wᗮ v
    rw [inner_eq_zero_symm]
    exact (Submodule.mem_orthogonal W (v - W.starProjection v)).mp horth _ h4
  have h5 : W.starProjection (M.toEuclideanLin v) =
      W.starProjection (M.toEuclideanLin (W.starProjection v)) := by
    have hsplit : M.toEuclideanLin v =
        M.toEuclideanLin (W.starProjection v) +
          M.toEuclideanLin (v - W.starProjection v) := by
      rw [← map_add, add_sub_cancel]
    rw [hsplit, map_add, h3, add_zero]
  change (M.toEuclideanLin (W.starProjection v)).ofLp i =
    (W.starProjection (M.toEuclideanLin v)).ofLp i
  rw [h5, h2]

private lemma matrix_trace_eq_toEuclideanLin_trace {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    X.trace = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n)) X.toEuclideanLin := by
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  have hmat : LinearMap.toMatrix b b X.toEuclideanLin = X := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hrepr : b.repr (X.toEuclideanLin (b j)) i =
        (X.toEuclideanLin (EuclideanSpace.single j 1)).ofLp i := by
      simp [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [hrepr]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hsingle : ∀ k : Fin n, (EuclideanSpace.single j (1 : ℂ)).ofLp k = if k = j then 1 else 0 :=
      fun k => by simp [EuclideanSpace.single]
    simp_rw [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [LinearMap.trace_eq_matrix_trace ℂ b X.toEuclideanLin, hmat]

private lemma submodule_isCompl_orthogonal {n : ℕ}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin n))) : IsCompl W Wᗮ := by
  refine ⟨disjoint_iff.mpr (Submodule.inf_orthogonal_eq_bot W), codisjoint_iff.mpr ?_⟩
  rw [eq_top_iff]
  intro v _
  have hs := Submodule.starProjection_add_starProjection_orthogonal (K := W) v
  rw [← hs]
  exact Submodule.add_mem_sup (Submodule.starProjection_apply_mem W v)
    (Submodule.starProjection_apply_mem Wᗮ v)

private lemma projMatrix_mul_trace_eq_restrict {n : ℕ}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ v ∈ W, M.toEuclideanLin v ∈ W)
    (hMs : ∀ v ∈ W, (star M).toEuclideanLin v ∈ W) :
    (projMatrix W * M).trace =
      LinearMap.trace ℂ W (LinearMap.restrict M.toEuclideanLin hM) := by
  rw [matrix_trace_eq_toEuclideanLin_trace]
  let e : (W × Wᗮ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    Submodule.prodEquivOfIsCompl W Wᗮ (submodule_isCompl_orthogonal W)
  let fW : W →ₗ[ℂ] W := LinearMap.restrict M.toEuclideanLin hM
  have hconj : e.conj (LinearMap.prodMap fW (0 : Wᗮ →ₗ[ℂ] Wᗮ)) =
      (projMatrix W * M).toEuclideanLin := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨w, u⟩, rfl⟩ := e.surjective x
    have hewu : e (w, u) = (w : EuclideanSpace ℂ (Fin n)) + (u : EuclideanSpace ℂ (Fin n)) := rfl
    have hcomm := projMatrix_comm_of_invariant W M hM hMs
    have hPw : (projMatrix W).toEuclideanLin (M.toEuclideanLin w) = M.toEuclideanLin w := by
      rw [projMatrix_toEuclideanLin]
      exact Submodule.starProjection_eq_self_iff.mpr (hM w.1 w.2)
    have hPu : (projMatrix W).toEuclideanLin u = 0 := by
      rw [projMatrix_toEuclideanLin]
      change W.starProjection u = 0
      rw [Submodule.starProjection_apply_eq_zero_iff]
      exact u.2
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.zero_apply,
      toEuclideanLin_mul]
    have hlhs : e (fW w, 0) = M.toEuclideanLin w := by
      change (fW w : EuclideanSpace ℂ (Fin n)) + 0 = M.toEuclideanLin w
      simp [fW]
    rw [hlhs, hewu, map_add, map_add, hPw]
    have hMu : (projMatrix W).toEuclideanLin (M.toEuclideanLin u) = 0 := by
      have h1 := congr_arg Matrix.toEuclideanLin hcomm
      have h2 := LinearMap.ext_iff.mp h1 u
      simp only [toEuclideanLin_mul, LinearMap.comp_apply] at h2
      rw [← h2, hPu, map_zero]
    rw [hMu, add_zero]
  rw [← hconj, LinearMap.trace_conj']
  change (LinearMap.trace ℂ (↥W × ↥Wᗮ))
      (LinearMap.prodMapLinear ℂ W Wᗮ W Wᗮ ℂ (fW, (0 : Wᗮ →ₗ[ℂ] Wᗮ))) =
    LinearMap.trace ℂ W fW
  have htp := LinearMap.ext_iff.mp (LinearMap.trace_prodMap ℂ W Wᗮ) (fW, (0 : Wᗮ →ₗ[ℂ] Wᗮ))
  simpa using htp

private lemma projMatrix_mul_trace_eq {n : ℕ}
    {W_A W_B : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (T : W_A ≃ₗᵢ[ℂ] W_B)
    {M N : Matrix (Fin n) (Fin n) ℂ}
    (hMA : ∀ v ∈ W_A, M.toEuclideanLin v ∈ W_A)
    (hMAs : ∀ v ∈ W_A, (star M).toEuclideanLin v ∈ W_A)
    (hNB : ∀ v ∈ W_B, N.toEuclideanLin v ∈ W_B)
    (hNBs : ∀ v ∈ W_B, (star N).toEuclideanLin v ∈ W_B)
    (hT : ∀ v : W_A, (T ⟨M.toEuclideanLin v, hMA v.1 v.2⟩ : EuclideanSpace ℂ (Fin n)) =
      N.toEuclideanLin (T v)) :
    (projMatrix W_A * M).trace = (projMatrix W_B * N).trace := by
  rw [projMatrix_mul_trace_eq_restrict W_A M hMA hMAs,
    projMatrix_mul_trace_eq_restrict W_B N hNB hNBs]
  have hconj : T.toLinearEquiv.conj (LinearMap.restrict M.toEuclideanLin hMA) =
      LinearMap.restrict N.toEuclideanLin hNB := by
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := T.surjective w
    apply Subtype.ext
    simpa [LinearEquiv.conj_apply, LinearMap.restrict_apply] using hT v
  rw [← hconj, LinearMap.trace_conj']

private lemma projMatrix_orthogonal_add {n : ℕ}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    projMatrix Wᗮ = 1 - projMatrix W := by
  apply Matrix.toEuclideanLin.injective
  rw [map_sub, toEuclideanLin_one, projMatrix_toEuclideanLin, projMatrix_toEuclideanLin]
  ext v i
  have hs := Submodule.starProjection_add_starProjection_orthogonal (K := W) v
  have hsub : Wᗮ.starProjection v = v - W.starProjection v := eq_sub_of_add_eq' hs
  change (Wᗮ.starProjection v).ofLp i = (v - W.starProjection v).ofLp i
  rw [hsub]

private noncomputable def lagrangeFactor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (μ ν : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ((μ - ν : ℂ)⁻¹) • (M - (ν : ℂ) • 1)

private noncomputable def lagrangeProjList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (μ : ℝ) (L : List ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (L.map (lagrangeFactor M μ)).prod

private lemma lagrangeProjList_conj_diagonal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (μ : ℝ) (L : List ℝ) :
    lagrangeProjList M μ L =
      (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i =>
          (L.map (fun ν : ℝ => ((μ - ν : ℂ)⁻¹) * ((hM.eigenvalues i : ℂ) - ν))).prod) *
        star (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
  let U : Matrix (Fin n) (Fin n) ℂ := hM.eigenvectorUnitary
  have hU1 : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hM.eigenvectorUnitary.2
  have hU2 : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hM.eigenvectorUnitary.2
  have hspec : M = U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  induction L with
  | nil =>
    simp [lagrangeProjList]
  | cons ν L ih =>
    simp only [lagrangeProjList, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    have hfac : lagrangeFactor M μ ν =
        U * Matrix.diagonal (fun i => ((μ - ν : ℂ)⁻¹) * ((hM.eigenvalues i : ℂ) - ν)) *
          star U := by
      conv_lhs => rw [lagrangeFactor, hspec]
      have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) =
          U * Matrix.diagonal (fun _ => (1 : ℂ)) * star U := by
        simp [hU1]
      rw [h1]
      have hsub : U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U -
          (ν : ℂ) • (U * Matrix.diagonal (fun _ => (1 : ℂ)) * star U) =
          U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ) - ν) * star U := by
        have hsm : (ν : ℂ) • (U * Matrix.diagonal (fun _ => (1 : ℂ)) * star U) =
            U * Matrix.diagonal (fun _ => (ν : ℂ)) * star U := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [hij]
        rw [hsm, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hsub, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hfac]
    let d₁ : Fin n → ℂ := fun i => ((μ - ν : ℂ)⁻¹) * ((hM.eigenvalues i : ℂ) - ν)
    let d₂ : Fin n → ℂ := fun i =>
      (L.map (fun ν : ℝ => ((μ - ν : ℂ)⁻¹) * ((hM.eigenvalues i : ℂ) - ν))).prod
    change (U * Matrix.diagonal d₁ * star U) * (U * Matrix.diagonal d₂ * star U) =
      U * Matrix.diagonal (fun i => d₁ i * d₂ i) * star U
    calc
      (U * Matrix.diagonal d₁ * star U) * (U * Matrix.diagonal d₂ * star U)
        = U * Matrix.diagonal d₁ * (star U * U) * Matrix.diagonal d₂ * star U := by
          simp only [mul_assoc]
      _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * star U := by
          rw [hU2, mul_one]; simp only [mul_assoc]
      _ = U * Matrix.diagonal (fun i => d₁ i * d₂ i) * star U := by
          rw [Matrix.diagonal_mul_diagonal]

private lemma e_mul_lagrangeProjList_mem {n : ℕ}
    (𝒜 : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    {e M : Matrix (Fin n) (Fin n) ℂ} (he : e ∈ 𝒜) (he2 : e * e = e)
    (hM : M ∈ 𝒜) (heM : e * M = M) (hMe : M * e = M)
    (μ : ℝ) (L : List ℝ) :
    e * lagrangeProjList M μ L ∈ 𝒜 ∧
      e * lagrangeProjList M μ L = lagrangeProjList M μ L * e := by
  induction L with
  | nil =>
    exact ⟨by simpa [lagrangeProjList] using he, by simp [lagrangeProjList]⟩
  | cons ν L ih =>
    rcases ih with ⟨ihmem, ihcomm⟩
    have hfac_mem : e * lagrangeFactor M μ ν ∈ 𝒜 := by
      rw [lagrangeFactor, Matrix.mul_smul, mul_sub, heM, Matrix.mul_smul, mul_one]
      exact 𝒜.smul_mem (𝒜.sub_mem hM (𝒜.smul_mem he _)) _
    have hfac_comm : e * lagrangeFactor M μ ν = lagrangeFactor M μ ν * e := by
      rw [lagrangeFactor, Matrix.mul_smul, mul_sub, heM, Matrix.mul_smul, mul_one,
        Matrix.smul_mul, sub_mul, hMe, Matrix.smul_mul, one_mul]
    simp only [lagrangeProjList, List.map_cons, List.prod_cons]
    constructor
    · have hmul : e * (lagrangeFactor M μ ν * lagrangeProjList M μ L) =
          (e * lagrangeFactor M μ ν) * (e * lagrangeProjList M μ L) := by
        calc
          e * (lagrangeFactor M μ ν * lagrangeProjList M μ L)
            = (e * lagrangeFactor M μ ν) * lagrangeProjList M μ L := by rw [mul_assoc]
          _ = (lagrangeFactor M μ ν * e) * lagrangeProjList M μ L := by rw [hfac_comm]
          _ = lagrangeFactor M μ ν * (e * lagrangeProjList M μ L) := by rw [mul_assoc]
          _ = lagrangeFactor M μ ν * ((e * e) * lagrangeProjList M μ L) := by rw [he2]
          _ = (lagrangeFactor M μ ν * e) * (e * lagrangeProjList M μ L) := by
              simp only [mul_assoc]
          _ = (e * lagrangeFactor M μ ν) * (e * lagrangeProjList M μ L) := by rw [hfac_comm]
      change e * (lagrangeFactor M μ ν * lagrangeProjList M μ L) ∈ 𝒜
      rw [hmul]
      exact 𝒜.mul_mem hfac_mem ihmem
    · calc
        e * (lagrangeFactor M μ ν * lagrangeProjList M μ L)
          = (e * lagrangeFactor M μ ν) * lagrangeProjList M μ L := by rw [mul_assoc]
        _ = (lagrangeFactor M μ ν * e) * lagrangeProjList M μ L := by rw [hfac_comm]
        _ = lagrangeFactor M μ ν * (e * lagrangeProjList M μ L) := by rw [mul_assoc]
        _ = lagrangeFactor M μ ν * (lagrangeProjList M μ L * e) := by rw [ihcomm]
        _ = (lagrangeFactor M μ ν * lagrangeProjList M μ L) * e := by rw [mul_assoc]

private lemma lagrange_minimal_proj_hermitian {n : ℕ}
    (𝒜 : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (P_A e : Matrix (Fin n) (Fin n) ℂ)
    (he : e ∈ 𝒜) (he2 : e * e = e) (hestar : star e = e) (hPAe : P_A * e ≠ 0)
    (hmin : ∀ f ∈ 𝒜, f * f = f → star f = f → P_A * f ≠ 0 →
      Module.finrank ℂ (LinearMap.range e.toEuclideanLin) ≤
        Module.finrank ℂ (LinearMap.range f.toEuclideanLin))
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ 𝒜) (hMstar : star M = M)
    (heM : e * M = M) (hMe : M * e = M) :
    ∃ c : ℂ, M = c • e := by
  have hn : Nonempty (Fin n) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    apply hPAe
    ext i j
    exact hemp.elim i
  have hMherm : M.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.star_eq_conjTranspose] using hMstar
  let S : Finset ℝ := Finset.image hMherm.eigenvalues Finset.univ
  let proj : ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun μ => lagrangeProjList M μ (S.erase μ).toList
  have hproj_diag : ∀ μ ∈ S, proj μ =
      (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i => if hMherm.eigenvalues i = μ then 1 else 0) *
        star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
    intro μ _
    dsimp only [proj]
    rw [lagrangeProjList_conj_diagonal hMherm μ (S.erase μ).toList]
    congr 1
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      by_cases hi : hMherm.eigenvalues i = μ
      · simp only [hi, ↓reduceIte]
        apply List.prod_eq_one
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨ν, hν, rfl⟩
        have hne : ν ≠ μ := by
          simp only [Finset.mem_toList, Finset.mem_erase] at hν
          exact hν.1
        have hsub : (μ : ℂ) - ν ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hne.symm)
        rw [inv_mul_cancel₀ hsub]
      · simp only [hi, ↓reduceIte]
        apply List.prod_eq_zero
        rw [List.mem_map]
        refine ⟨hMherm.eigenvalues i, ?_, ?_⟩
        · simp only [Finset.mem_toList, Finset.mem_erase]
          exact ⟨hi, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        · simp
    · simp [hij]
  have hU1 : (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp hMherm.eigenvectorUnitary.2
  have hU2 : star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp hMherm.eigenvectorUnitary.2
  have hsum : ∑ μ ∈ S, proj μ = 1 := by
    calc
      ∑ μ ∈ S, proj μ
        = ∑ μ ∈ S, (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.diagonal (fun i => if hMherm.eigenvalues i = μ then 1 else 0) *
            star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) :=
          Finset.sum_congr rfl fun μ hμ => hproj_diag μ hμ
      _ = (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            (∑ μ ∈ S, Matrix.diagonal (fun i => if hMherm.eigenvalues i = μ then 1 else 0)) *
            star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
      _ = (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * 1 *
            star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
          congr 1
          congr 1
          ext i j
          simp only [Matrix.sum_apply, Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, Matrix.one_apply_eq]
            have hiS : hMherm.eigenvalues i ∈ S :=
              Finset.mem_image_of_mem _ (Finset.mem_univ i)
            simp [hiS]
          · simp [hij]
      _ = 1 := by rw [mul_one]; exact hU1
  have hPAe_sum : P_A * e = ∑ μ ∈ S, P_A * (e * proj μ) := by
    calc
      P_A * e = P_A * (e * ∑ μ ∈ S, proj μ) := by rw [hsum, mul_one]
      _ = ∑ μ ∈ S, P_A * (e * proj μ) := by simp_rw [Finset.mul_sum]
  have hex : ∃ μ ∈ S, P_A * (e * proj μ) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hPAe
    rw [hPAe_sum, Finset.sum_eq_zero]
    intro μ hμ
    exact hnone μ hμ
  rcases hex with ⟨μ, hμS, hμnz⟩
  have hproj_idem : proj μ * proj μ = proj μ := by
    rw [hproj_diag μ hμS]
    calc
      ((hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal (fun i => if hMherm.eigenvalues i = μ then 1 else 0) *
          star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) *
          ((hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.diagonal (fun i => if hMherm.eigenvalues i = μ then 1 else 0) *
            star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ))
        = (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.diagonal (fun i => if hMherm.eigenvalues i = μ then 1 else 0) *
            (star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
              (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) *
            Matrix.diagonal (fun i => if hMherm.eigenvalues i = μ then 1 else 0) *
            star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
          simp only [mul_assoc]
      _ = (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            (Matrix.diagonal (fun i => if hMherm.eigenvalues i = μ then 1 else 0) *
              Matrix.diagonal (fun i => if hMherm.eigenvalues i = μ then 1 else 0)) *
            star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
          rw [hU2, mul_one]; simp only [mul_assoc]
      _ = (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.diagonal (fun i => if hMherm.eigenvalues i = μ then 1 else 0) *
            star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [hij]
  have hproj_star : star (proj μ) = proj μ := by
    rw [hproj_diag μ hμS]
    simp only [star_mul, star_star, mul_assoc]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : hMherm.eigenvalues i = μ <;> simp [hi]
    · simp [Matrix.star_apply, hij, Ne.symm hij]
  have heproj := e_mul_lagrangeProjList_mem 𝒜 he he2 hM heM hMe μ (S.erase μ).toList
  have heproj_mem : e * proj μ ∈ 𝒜 := heproj.1
  have heproj_comm : e * proj μ = proj μ * e := heproj.2
  have heproj_idem : (e * proj μ) * (e * proj μ) = e * proj μ := by
    calc
      (e * proj μ) * (e * proj μ)
        = e * (proj μ * e) * proj μ := by simp only [mul_assoc]
      _ = (e * e) * (proj μ * proj μ) := by rw [← heproj_comm]; simp only [mul_assoc]
      _ = e * proj μ := by rw [he2, hproj_idem]
  have heproj_star : star (e * proj μ) = e * proj μ := by
    rw [star_mul, hproj_star, hestar, ← heproj_comm]
  have hle_range : LinearMap.range (e * proj μ).toEuclideanLin ≤
      LinearMap.range e.toEuclideanLin := by
    rintro _ ⟨v, rfl⟩
    rw [toEuclideanLin_mul, LinearMap.comp_apply]
    exact ⟨(proj μ).toEuclideanLin v, rfl⟩
  have hfin_le : Module.finrank ℂ (LinearMap.range e.toEuclideanLin) ≤
      Module.finrank ℂ (LinearMap.range (e * proj μ).toEuclideanLin) :=
    hmin (e * proj μ) heproj_mem heproj_idem heproj_star hμnz
  have hrange_eq : LinearMap.range (e * proj μ).toEuclideanLin =
      LinearMap.range e.toEuclideanLin :=
    Submodule.eq_of_le_of_finrank_le hle_range hfin_le
  have he_eq : e * proj μ = e := by
    have hmul_e : (e * proj μ) * e = e := by
      apply Matrix.toEuclideanLin.injective
      rw [toEuclideanLin_mul]
      ext v i
      have hv : e.toEuclideanLin v ∈ LinearMap.range e.toEuclideanLin := ⟨v, rfl⟩
      rw [← hrange_eq] at hv
      rcases hv with ⟨w, hw⟩
      have hid : (e * proj μ).toEuclideanLin (e.toEuclideanLin v) = e.toEuclideanLin v := by
        rw [← hw, ← LinearMap.comp_apply, ← toEuclideanLin_mul, heproj_idem]
      exact congr_arg (fun x : EuclideanSpace ℂ (Fin n) => x.ofLp i) hid
    calc
      e * proj μ = (e * proj μ) * e := by
        calc
          e * proj μ = e * (proj μ * e) := by rw [← heproj_comm, ← mul_assoc, he2]
          _ = (e * proj μ) * e := by rw [mul_assoc]
      _ = e := hmul_e
  have hMproj : (M - (μ : ℂ) • 1) * proj μ = 0 := by
    have hspec : M = (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hMherm.eigenvalues) *
        star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
      simpa [Unitary.conjStarAlgAut_apply] using hMherm.spectral_theorem
    rw [hproj_diag μ hμS]
    conv_lhs => arg 1; arg 1; rw [hspec]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) =
        (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal 1 *
          star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
      simp [hU1]
    rw [h1]
    have hsub : (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hMherm.eigenvalues) *
          star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) -
        (μ : ℂ) • ((hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal 1 *
          star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) =
        (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal (fun i => (hMherm.eigenvalues i : ℂ) - μ) *
          star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
      have hsm : (μ : ℂ) • ((hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.diagonal 1 * star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) =
          (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.diagonal (fun _ => (μ : ℂ)) *
            star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hsm, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hsub]
    calc
      ((hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal (fun i => (hMherm.eigenvalues i : ℂ) - μ) *
          star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) *
          ((hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.diagonal (fun i => if hMherm.eigenvalues i = μ then 1 else 0) *
            star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ))
        = (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            (Matrix.diagonal (fun i => (hMherm.eigenvalues i : ℂ) - μ) *
              Matrix.diagonal (fun i => if hMherm.eigenvalues i = μ then 1 else 0)) *
            star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
          have hmul : (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
              Matrix.diagonal (fun i => (hMherm.eigenvalues i : ℂ) - μ) *
              (star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
                (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) *
              Matrix.diagonal (fun i => if hMherm.eigenvalues i = μ then 1 else 0) *
              star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) =
              (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
                (Matrix.diagonal (fun i => (hMherm.eigenvalues i : ℂ) - μ) *
                  Matrix.diagonal (fun i => if hMherm.eigenvalues i = μ then 1 else 0)) *
                star (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
            rw [hU2, mul_one]; simp only [mul_assoc]
          simpa only [mul_assoc] using hmul
      _ = 0 := by
          rw [Matrix.diagonal_mul_diagonal]
          have hz : Matrix.diagonal (fun i => ((hMherm.eigenvalues i : ℂ) - μ) *
              if hMherm.eigenvalues i = μ then (1 : ℂ) else 0) = 0 := by
            ext i j
            by_cases hij : i = j
            · subst hij
              by_cases hi : hMherm.eigenvalues i = μ <;> simp [hi]
            · simp [hij]
          rw [hz, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨(μ : ℂ), ?_⟩
  have hsub0 : M - (μ : ℂ) • e = 0 := by
    calc
      M - (μ : ℂ) • e = (M - (μ : ℂ) • 1) * e := by
        rw [sub_mul, hMe, Matrix.smul_mul, one_mul]
      _ = (M - (μ : ℂ) • 1) * (e * proj μ) := by rw [he_eq]
      _ = (M - (μ : ℂ) • 1) * (proj μ * e) := by rw [heproj_comm]
      _ = ((M - (μ : ℂ) • 1) * proj μ) * e := by rw [mul_assoc]
      _ = 0 := by rw [hMproj, Matrix.zero_mul]
  exact sub_eq_zero.mp hsub0

private lemma lagrange_minimal_proj {n : ℕ}
    (𝒜 : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (h𝒜 : ∀ M ∈ 𝒜, star M ∈ 𝒜)
    (P_A e : Matrix (Fin n) (Fin n) ℂ)
    (he : e ∈ 𝒜) (he2 : e * e = e) (hestar : star e = e) (hPAe : P_A * e ≠ 0)
    (hmin : ∀ f ∈ 𝒜, f * f = f → star f = f → P_A * f ≠ 0 →
      Module.finrank ℂ (LinearMap.range e.toEuclideanLin) ≤
        Module.finrank ℂ (LinearMap.range f.toEuclideanLin))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M ∈ 𝒜) :
    ∃ c : ℂ, e * M * e = c • e := by
  let X := e * M * e
  let H₁ : Matrix (Fin n) (Fin n) ℂ := (2 : ℂ)⁻¹ • (X + star X)
  let H₂ : Matrix (Fin n) (Fin n) ℂ := (2 * Complex.I)⁻¹ • (X - star X)
  have hXmem : X ∈ 𝒜 := 𝒜.mul_mem (𝒜.mul_mem he hM) he
  have hXs_mem : star X ∈ 𝒜 := h𝒜 X hXmem
  have hH₁_mem : H₁ ∈ 𝒜 := 𝒜.smul_mem (𝒜.add_mem hXmem hXs_mem) _
  have hH₂_mem : H₂ ∈ 𝒜 := 𝒜.smul_mem (𝒜.sub_mem hXmem hXs_mem) _
  have hH₁_star : star H₁ = H₁ := by
    simp only [H₁, star_smul, star_add, star_star, add_comm]
    congr 1
    norm_num
  have hH₂_star : star H₂ = H₂ := by
    simp only [H₂, star_smul, star_sub, star_star]
    have hsc : star ((2 * Complex.I)⁻¹ : ℂ) = - (2 * Complex.I)⁻¹ := by
      simp [Complex.conj_I]
    rw [hsc, neg_smul, ← smul_neg, neg_sub]
  have heX : e * X = X := by simp [X, ← mul_assoc, he2]
  have hXe : X * e = X := by simp [X, mul_assoc, he2]
  have heXs : e * star X = star X := by
    have := congr_arg star hXe
    simpa [star_mul, hestar] using this
  have hXse : star X * e = star X := by
    have := congr_arg star heX
    simpa [star_mul, hestar] using this
  have heH₁ : e * H₁ = H₁ := by simp [H₁, mul_add, heX, heXs]
  have hH₁e : H₁ * e = H₁ := by simp [H₁, add_mul, hXe, hXse]
  have heH₂ : e * H₂ = H₂ := by simp [H₂, mul_sub, heX, heXs]
  have hH₂e : H₂ * e = H₂ := by simp [H₂, sub_mul, hXe, hXse]
  rcases lagrange_minimal_proj_hermitian 𝒜 P_A e he he2 hestar hPAe hmin hH₁_mem hH₁_star
    heH₁ hH₁e with ⟨c₁, hc₁⟩
  rcases lagrange_minimal_proj_hermitian 𝒜 P_A e he he2 hestar hPAe hmin hH₂_mem hH₂_star
    heH₂ hH₂e with ⟨c₂, hc₂⟩
  refine ⟨c₁ + Complex.I * c₂, ?_⟩
  have hXeq : X = H₁ + Complex.I • H₂ := by
    simp only [H₁, H₂, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
      field_simp
    rw [hI]
    ring
  rw [show e * M * e = X from rfl, hXeq, hc₁, hc₂, smul_smul, ← add_smul]

private lemma projMatrix_orthogonal_mem {n : ℕ}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (v : EuclideanSpace ℂ (Fin n)) :
    (projMatrix W).toEuclideanLin v ∈ W := by
  rw [projMatrix_toEuclideanLin]
  exact Submodule.starProjection_apply_mem W v

private noncomputable def combineOrthoEquiv {n : ℕ}
    {W_A W_B S_A S_B : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (T : W_A ≃ₗᵢ[ℂ] W_B) (T_S : S_A ≃ₗᵢ[ℂ] S_B)
    (hSA_orth : S_A ≤ W_Aᗮ) (hSB_orth : S_B ≤ W_Bᗮ) :
    (W_A ⊔ S_A : Submodule ℂ (EuclideanSpace ℂ (Fin n))) ≃ₗᵢ[ℂ]
      (W_B ⊔ S_B : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :=
  have hsplitA : ∀ x ∈ W_A ⊔ S_A, x - W_A.starProjection x ∈ S_A := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, s, hs, rfl⟩
    have ha' : W_A.starProjection a = a := Submodule.starProjection_eq_self_iff.mpr ha
    have hs' : W_A.starProjection s = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff W_A).mpr (hSA_orth hs)
    rw [map_add, ha', hs', add_zero]
    simpa using hs
  have hsplitB : ∀ y ∈ W_B ⊔ S_B, y - W_B.starProjection y ∈ S_B := by
    intro y hy
    rcases Submodule.mem_sup.mp hy with ⟨b, hb, s, hs, rfl⟩
    have hb' : W_B.starProjection b = b := Submodule.starProjection_eq_self_iff.mpr hb
    have hs' : W_B.starProjection s = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff W_B).mpr (hSB_orth hs)
    rw [map_add, hb', hs', add_zero]
    simpa using hs
  { toFun := fun x =>
      ⟨(T ⟨W_A.starProjection x.1, Submodule.starProjection_apply_mem W_A x.1⟩ :
          EuclideanSpace ℂ (Fin n)) +
        (T_S ⟨x.1 - W_A.starProjection x.1, hsplitA x.1 x.2⟩ :
          EuclideanSpace ℂ (Fin n)),
        Submodule.add_mem_sup
          (T ⟨W_A.starProjection x.1, Submodule.starProjection_apply_mem W_A x.1⟩).2
          (T_S ⟨x.1 - W_A.starProjection x.1, hsplitA x.1 x.2⟩).2⟩
    invFun := fun y =>
      ⟨(T.symm ⟨W_B.starProjection y.1, Submodule.starProjection_apply_mem W_B y.1⟩ :
          EuclideanSpace ℂ (Fin n)) +
        (T_S.symm ⟨y.1 - W_B.starProjection y.1, hsplitB y.1 y.2⟩ :
          EuclideanSpace ℂ (Fin n)),
        Submodule.add_mem_sup
          (T.symm ⟨W_B.starProjection y.1, Submodule.starProjection_apply_mem W_B y.1⟩).2
          (T_S.symm ⟨y.1 - W_B.starProjection y.1, hsplitB y.1 y.2⟩).2⟩
    left_inv := fun ⟨x, hx⟩ => by
      dsimp only
      apply Subtype.ext
      have hx1 : (T ⟨W_A.starProjection x, Submodule.starProjection_apply_mem W_A x⟩ :
          EuclideanSpace ℂ (Fin n)) ∈ W_B := (T _).2
      have hx2 : (T_S ⟨x - W_A.starProjection x, hsplitA x hx⟩ :
          EuclideanSpace ℂ (Fin n)) ∈ S_B := (T_S _).2
      have hp1 : W_B.starProjection
          ((T ⟨W_A.starProjection x, Submodule.starProjection_apply_mem W_A x⟩ :
            EuclideanSpace ℂ (Fin n)) +
          (T_S ⟨x - W_A.starProjection x, hsplitA x hx⟩ :
            EuclideanSpace ℂ (Fin n))) =
          (T ⟨W_A.starProjection x, Submodule.starProjection_apply_mem W_A x⟩ :
            EuclideanSpace ℂ (Fin n)) := by
        rw [map_add, Submodule.starProjection_eq_self_iff.mpr hx1,
          (Submodule.starProjection_apply_eq_zero_iff W_B).mpr (hSB_orth hx2), add_zero]
      have hp2 : ((T ⟨W_A.starProjection x, Submodule.starProjection_apply_mem W_A x⟩ :
            EuclideanSpace ℂ (Fin n)) +
          (T_S ⟨x - W_A.starProjection x, hsplitA x hx⟩ :
            EuclideanSpace ℂ (Fin n))) -
          W_B.starProjection
          ((T ⟨W_A.starProjection x, Submodule.starProjection_apply_mem W_A x⟩ :
            EuclideanSpace ℂ (Fin n)) +
          (T_S ⟨x - W_A.starProjection x, hsplitA x hx⟩ :
            EuclideanSpace ℂ (Fin n))) =
          (T_S ⟨x - W_A.starProjection x, hsplitA x hx⟩ :
            EuclideanSpace ℂ (Fin n)) := by
        rw [hp1, add_sub_cancel_left]
      have hsym1 : (T.symm ⟨W_B.starProjection
          ((T ⟨W_A.starProjection x, Submodule.starProjection_apply_mem W_A x⟩ :
            EuclideanSpace ℂ (Fin n)) +
          (T_S ⟨x - W_A.starProjection x, hsplitA x hx⟩ :
            EuclideanSpace ℂ (Fin n))),
          Submodule.starProjection_apply_mem W_B _⟩ : EuclideanSpace ℂ (Fin n)) =
          W_A.starProjection x := by
        have heq : (⟨W_B.starProjection _, Submodule.starProjection_apply_mem W_B _⟩ : W_B) =
            T ⟨W_A.starProjection x, Submodule.starProjection_apply_mem W_A x⟩ :=
          Subtype.ext hp1
        rw [heq, T.symm_apply_apply]
      have hsym2 : (T_S.symm ⟨((T ⟨W_A.starProjection x,
            Submodule.starProjection_apply_mem W_A x⟩ : EuclideanSpace ℂ (Fin n)) +
          (T_S ⟨x - W_A.starProjection x, hsplitA x hx⟩ :
            EuclideanSpace ℂ (Fin n))) - W_B.starProjection
          ((T ⟨W_A.starProjection x,
            Submodule.starProjection_apply_mem W_A x⟩ : EuclideanSpace ℂ (Fin n)) +
          (T_S ⟨x - W_A.starProjection x, hsplitA x hx⟩ :
            EuclideanSpace ℂ (Fin n))),
          hsplitB _ (Submodule.add_mem_sup hx1 hx2)⟩ : EuclideanSpace ℂ (Fin n)) =
          x - W_A.starProjection x := by
        have heq : (⟨_ - W_B.starProjection _, hsplitB _ (Submodule.add_mem_sup hx1 hx2)⟩ : S_B) =
            T_S ⟨x - W_A.starProjection x, hsplitA x hx⟩ :=
          Subtype.ext hp2
        rw [heq, T_S.symm_apply_apply]
      change (T.symm ⟨W_B.starProjection _, Submodule.starProjection_apply_mem W_B _⟩ :
          EuclideanSpace ℂ (Fin n)) +
        (T_S.symm ⟨_ - W_B.starProjection _, hsplitB _ (Submodule.add_mem_sup hx1 hx2)⟩ :
          EuclideanSpace ℂ (Fin n)) = x
      rw [hsym1, hsym2, add_sub_cancel]
    right_inv := fun ⟨y, hy⟩ => by
      dsimp only
      apply Subtype.ext
      have hy1 : (T.symm ⟨W_B.starProjection y, Submodule.starProjection_apply_mem W_B y⟩ :
          EuclideanSpace ℂ (Fin n)) ∈ W_A := (T.symm _).2
      have hy2 : (T_S.symm ⟨y - W_B.starProjection y, hsplitB y hy⟩ :
          EuclideanSpace ℂ (Fin n)) ∈ S_A := (T_S.symm _).2
      have hp1 : W_A.starProjection
          ((T.symm ⟨W_B.starProjection y, Submodule.starProjection_apply_mem W_B y⟩ :
            EuclideanSpace ℂ (Fin n)) +
          (T_S.symm ⟨y - W_B.starProjection y, hsplitB y hy⟩ :
            EuclideanSpace ℂ (Fin n))) =
          (T.symm ⟨W_B.starProjection y, Submodule.starProjection_apply_mem W_B y⟩ :
            EuclideanSpace ℂ (Fin n)) := by
        rw [map_add, Submodule.starProjection_eq_self_iff.mpr hy1,
          (Submodule.starProjection_apply_eq_zero_iff W_A).mpr (hSA_orth hy2), add_zero]
      have hp2 : ((T.symm ⟨W_B.starProjection y, Submodule.starProjection_apply_mem W_B y⟩ :
            EuclideanSpace ℂ (Fin n)) +
          (T_S.symm ⟨y - W_B.starProjection y, hsplitB y hy⟩ :
            EuclideanSpace ℂ (Fin n))) -
          W_A.starProjection
          ((T.symm ⟨W_B.starProjection y, Submodule.starProjection_apply_mem W_B y⟩ :
            EuclideanSpace ℂ (Fin n)) +
          (T_S.symm ⟨y - W_B.starProjection y, hsplitB y hy⟩ :
            EuclideanSpace ℂ (Fin n))) =
          (T_S.symm ⟨y - W_B.starProjection y, hsplitB y hy⟩ :
            EuclideanSpace ℂ (Fin n)) := by
        rw [hp1, add_sub_cancel_left]
      have hsym1 : (T ⟨W_A.starProjection
          ((T.symm ⟨W_B.starProjection y, Submodule.starProjection_apply_mem W_B y⟩ :
            EuclideanSpace ℂ (Fin n)) +
          (T_S.symm ⟨y - W_B.starProjection y, hsplitB y hy⟩ :
            EuclideanSpace ℂ (Fin n))),
          Submodule.starProjection_apply_mem W_A _⟩ : EuclideanSpace ℂ (Fin n)) =
          W_B.starProjection y := by
        have heq : (⟨W_A.starProjection _, Submodule.starProjection_apply_mem W_A _⟩ : W_A) =
            T.symm ⟨W_B.starProjection y, Submodule.starProjection_apply_mem W_B y⟩ :=
          Subtype.ext hp1
        rw [heq, T.apply_symm_apply]
      have hsym2 : (T_S ⟨((T.symm ⟨W_B.starProjection y,
            Submodule.starProjection_apply_mem W_B y⟩ : EuclideanSpace ℂ (Fin n)) +
          (T_S.symm ⟨y - W_B.starProjection y, hsplitB y hy⟩ :
            EuclideanSpace ℂ (Fin n))) - W_A.starProjection
          ((T.symm ⟨W_B.starProjection y,
            Submodule.starProjection_apply_mem W_B y⟩ : EuclideanSpace ℂ (Fin n)) +
          (T_S.symm ⟨y - W_B.starProjection y, hsplitB y hy⟩ :
            EuclideanSpace ℂ (Fin n))),
          hsplitA _ (Submodule.add_mem_sup hy1 hy2)⟩ : EuclideanSpace ℂ (Fin n)) =
          y - W_B.starProjection y := by
        have heq : (⟨_ - W_A.starProjection _, hsplitA _ (Submodule.add_mem_sup hy1 hy2)⟩ : S_A) =
            T_S.symm ⟨y - W_B.starProjection y, hsplitB y hy⟩ :=
          Subtype.ext hp2
        rw [heq, T_S.apply_symm_apply]
      change (T ⟨W_A.starProjection _, Submodule.starProjection_apply_mem W_A _⟩ :
          EuclideanSpace ℂ (Fin n)) +
        (T_S ⟨_ - W_A.starProjection _, hsplitA _ (Submodule.add_mem_sup hy1 hy2)⟩ :
          EuclideanSpace ℂ (Fin n)) = y
      rw [hsym1, hsym2, add_sub_cancel]
    map_add' := fun x y => by
      apply Subtype.ext
      have h1 : (⟨W_A.starProjection (x.1 + y.1),
          Submodule.starProjection_apply_mem W_A (x.1 + y.1)⟩ : W_A) =
          ⟨W_A.starProjection x.1, Submodule.starProjection_apply_mem W_A x.1⟩ +
          ⟨W_A.starProjection y.1, Submodule.starProjection_apply_mem W_A y.1⟩ := by
        apply Subtype.ext; exact map_add W_A.starProjection x.1 y.1
      have h2 : (⟨(x.1 + y.1) - W_A.starProjection (x.1 + y.1),
          hsplitA (x.1 + y.1) ((W_A ⊔ S_A).add_mem x.2 y.2)⟩ : S_A) =
          ⟨x.1 - W_A.starProjection x.1, hsplitA x.1 x.2⟩ +
          ⟨y.1 - W_A.starProjection y.1, hsplitA y.1 y.2⟩ := by
        apply Subtype.ext
        change (x.1 + y.1) - W_A.starProjection (x.1 + y.1) =
          (x.1 - W_A.starProjection x.1) + (y.1 - W_A.starProjection y.1)
        rw [map_add]; abel
      change (T ⟨W_A.starProjection (x.1 + y.1), _⟩ : EuclideanSpace ℂ (Fin n)) +
        (T_S ⟨(x.1 + y.1) - W_A.starProjection (x.1 + y.1), _⟩ : EuclideanSpace ℂ (Fin n)) =
        ((T ⟨W_A.starProjection x.1, _⟩ : EuclideanSpace ℂ (Fin n)) +
          (T_S ⟨x.1 - W_A.starProjection x.1, _⟩ : EuclideanSpace ℂ (Fin n))) +
        ((T ⟨W_A.starProjection y.1, _⟩ : EuclideanSpace ℂ (Fin n)) +
          (T_S ⟨y.1 - W_A.starProjection y.1, _⟩ : EuclideanSpace ℂ (Fin n)))
      rw [h1, h2, T.map_add, T_S.map_add]
      simp only [Submodule.coe_add]
      abel
    map_smul' := fun c x => by
      apply Subtype.ext
      have h1 : (⟨W_A.starProjection (c • x.1),
          Submodule.starProjection_apply_mem W_A (c • x.1)⟩ : W_A) =
          c • ⟨W_A.starProjection x.1, Submodule.starProjection_apply_mem W_A x.1⟩ := by
        apply Subtype.ext; exact map_smul W_A.starProjection c x.1
      have h2 : (⟨(c • x.1) - W_A.starProjection (c • x.1),
          hsplitA (c • x.1) ((W_A ⊔ S_A).smul_mem c x.2)⟩ : S_A) =
          c • ⟨x.1 - W_A.starProjection x.1, hsplitA x.1 x.2⟩ := by
        apply Subtype.ext
        change (c • x.1) - W_A.starProjection (c • x.1) = c • (x.1 - W_A.starProjection x.1)
        rw [map_smul, smul_sub]
      change (T ⟨W_A.starProjection (c • x.1), _⟩ : EuclideanSpace ℂ (Fin n)) +
        (T_S ⟨(c • x.1) - W_A.starProjection (c • x.1), _⟩ : EuclideanSpace ℂ (Fin n)) =
        c • ((T ⟨W_A.starProjection x.1, _⟩ : EuclideanSpace ℂ (Fin n)) +
          (T_S ⟨x.1 - W_A.starProjection x.1, _⟩ : EuclideanSpace ℂ (Fin n)))
      rw [h1, h2, T.map_smul, T_S.map_smul]
      simp only [SetLike.val_smul, smul_add]
    norm_map' := fun x => by
      have hLorth : inner ℂ (W_A.starProjection x.1) (x.1 - W_A.starProjection x.1) = 0 := by
        have hs := Submodule.starProjection_add_starProjection_orthogonal (K := W_A) x.1
        have hsub : x.1 - W_A.starProjection x.1 = W_Aᗮ.starProjection x.1 :=
          (eq_sub_of_add_eq' hs).symm
        rw [hsub]
        exact (Submodule.mem_orthogonal W_A _).mp
          (Submodule.starProjection_apply_mem W_Aᗮ x.1) _
          (Submodule.starProjection_apply_mem W_A x.1)
      have hRorth : inner ℂ
          (T ⟨W_A.starProjection x.1, Submodule.starProjection_apply_mem W_A x.1⟩ :
            EuclideanSpace ℂ (Fin n))
          (T_S ⟨x.1 - W_A.starProjection x.1, hsplitA x.1 x.2⟩ :
            EuclideanSpace ℂ (Fin n)) = 0 :=
        (Submodule.mem_orthogonal W_B _).mp (hSB_orth (T_S _).2) _ (T _).2
      have hsqR : ‖(T ⟨W_A.starProjection x.1, Submodule.starProjection_apply_mem W_A x.1⟩ :
            EuclideanSpace ℂ (Fin n)) +
          (T_S ⟨x.1 - W_A.starProjection x.1, hsplitA x.1 x.2⟩ :
            EuclideanSpace ℂ (Fin n))‖ ^ 2 =
          ‖(T ⟨W_A.starProjection x.1, Submodule.starProjection_apply_mem W_A x.1⟩ :
            EuclideanSpace ℂ (Fin n))‖ ^ 2 +
          ‖(T_S ⟨x.1 - W_A.starProjection x.1, hsplitA x.1 x.2⟩ :
            EuclideanSpace ℂ (Fin n))‖ ^ 2 := by
        simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hRorth
      have hsqL : ‖x.1‖ ^ 2 =
          ‖W_A.starProjection x.1‖ ^ 2 + ‖x.1 - W_A.starProjection x.1‖ ^ 2 := by
        have hsum : W_A.starProjection x.1 + (x.1 - W_A.starProjection x.1) = x.1 :=
          add_sub_cancel _ _
        conv_lhs => rw [← hsum]
        simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hLorth
      have hn1 : ‖(T ⟨W_A.starProjection x.1, Submodule.starProjection_apply_mem W_A x.1⟩ :
          EuclideanSpace ℂ (Fin n))‖ = ‖W_A.starProjection x.1‖ :=
        T.norm_map ⟨W_A.starProjection x.1, Submodule.starProjection_apply_mem W_A x.1⟩
      have hn2 : ‖(T_S ⟨x.1 - W_A.starProjection x.1, hsplitA x.1 x.2⟩ :
          EuclideanSpace ℂ (Fin n))‖ = ‖x.1 - W_A.starProjection x.1‖ :=
        T_S.norm_map ⟨x.1 - W_A.starProjection x.1, hsplitA x.1 x.2⟩
      have hsq_eq : ‖(T ⟨W_A.starProjection x.1, Submodule.starProjection_apply_mem W_A x.1⟩ :
            EuclideanSpace ℂ (Fin n)) +
          (T_S ⟨x.1 - W_A.starProjection x.1, hsplitA x.1 x.2⟩ :
            EuclideanSpace ℂ (Fin n))‖ ^ 2 = ‖x.1‖ ^ 2 := by
        rw [hsqR, hn1, hn2, ← hsqL]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq }

end BackwardHelpers

set_option maxHeartbeats 800000 in
/-- Every trace-preserving `*-algebra` homomorphism from a `*-subalgebra` of
`Matrix (Fin n) (Fin n) ℂ` into `Matrix (Fin n) (Fin n) ℂ` is implemented by conjugation
with a unitary matrix. -/
theorem trace_preserving_star_alg_unitary {n : ℕ}
    (𝒜 : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (h𝒜 : ∀ M ∈ 𝒜, star M ∈ 𝒜)
    (θ : 𝒜 →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (hstar : ∀ M : 𝒜, θ ⟨star (M : Matrix (Fin n) (Fin n) ℂ), h𝒜 M M.2⟩ = star (θ M))
    (htr : ∀ M : 𝒜, (θ M).trace = (M : Matrix (Fin n) (Fin n) ℂ).trace) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, ∀ M : 𝒜,
      (U : Matrix (Fin n) (Fin n) ℂ) * (M : Matrix (Fin n) (Fin n) ℂ) *
        star (U : Matrix (Fin n) (Fin n) ℂ) = θ M := by
  have hex : ∀ k : ℕ, ∀ (W_A W_B : Submodule ℂ (EuclideanSpace ℂ (Fin n))),
      n - Module.finrank ℂ W_A ≤ k →
      (T : W_A ≃ₗᵢ[ℂ] W_B) →
      (hWA : ∀ M : 𝒜, ∀ v ∈ W_A, (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v ∈ W_A) →
      (hWB : ∀ M : 𝒜, ∀ v ∈ W_B, (θ M).toEuclideanLin v ∈ W_B) →
      (hT : ∀ M : 𝒜, ∀ v : W_A,
        (T ⟨(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v, hWA M v.1 v.2⟩ :
          EuclideanSpace ℂ (Fin n)) = (θ M).toEuclideanLin (T v)) →
      ∃ U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
        ∀ M : 𝒜, U.toLinearMap ∘ₗ (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin =
          (θ M).toEuclideanLin ∘ₗ U.toLinearMap := by
    intro k
    induction k with
    | zero =>
      intro W_A W_B hk T hWA hWB hT
      have hdim_fin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
      have hle : Module.finrank ℂ W_A ≤ n := by
        simpa [hdim_fin] using Submodule.finrank_le W_A
      have hfinA : Module.finrank ℂ W_A = n := by omega
      have htopA : W_A = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa [hdim_fin] using hfinA)
      have hfinB : Module.finrank ℂ W_B = n := by
        rw [← T.toLinearEquiv.finrank_eq, hfinA]
      have htopB : W_B = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa [hdim_fin] using hfinB)
      let U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
        { toFun := fun x => (T ⟨x, htopA ▸ Submodule.mem_top⟩ : EuclideanSpace ℂ (Fin n))
          invFun := fun y => (T.symm ⟨y, htopB ▸ Submodule.mem_top⟩ : EuclideanSpace ℂ (Fin n))
          left_inv := fun x => by
            have h := congr_arg Subtype.val (T.symm_apply_apply ⟨x, htopA ▸ Submodule.mem_top⟩)
            exact h
          right_inv := fun y => by
            have h := congr_arg Subtype.val (T.apply_symm_apply ⟨y, htopB ▸ Submodule.mem_top⟩)
            exact h
          map_add' := fun x y => by
            have h := T.map_add ⟨x, htopA ▸ Submodule.mem_top⟩ ⟨y, htopA ▸ Submodule.mem_top⟩
            exact congr_arg Subtype.val h
          map_smul' := fun c x => by
            have h := T.map_smul c ⟨x, htopA ▸ Submodule.mem_top⟩
            exact congr_arg Subtype.val h
          norm_map' := fun x => T.norm_map ⟨x, htopA ▸ Submodule.mem_top⟩ }
      refine ⟨U, fun M => ?_⟩
      apply LinearMap.ext
      intro x
      exact hT M ⟨x, htopA ▸ Submodule.mem_top⟩
    | succ k ih =>
      intro W_A W_B hk T hWA hWB hT
      by_cases htopA : W_A = ⊤
      · have hdim_fin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
        have hfinA : Module.finrank ℂ W_A = n := by rw [htopA]; simp [hdim_fin]
        exact ih W_A W_B (by omega) T hWA hWB hT
      · have hAp_ne : W_Aᗮ ≠ ⊥ := by
          intro hbot
          apply htopA
          have hcomp := submodule_isCompl_orthogonal W_A
          have hsup := hcomp.sup_eq_top
          rw [hbot, sup_bot_eq] at hsup
          exact hsup
        let P_A := projMatrix W_Aᗮ
        let P_B := projMatrix W_Bᗮ
        have hPA_ne : P_A ≠ 0 := by
          intro hzero
          apply hAp_ne
          rw [eq_bot_iff]
          intro v hv
          have hv1 : W_Aᗮ.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv
          have hv2 : (projMatrix W_Aᗮ).toEuclideanLin v = v := by
            rw [projMatrix_toEuclideanLin]
            exact hv1
          change P_A.toEuclideanLin v = v at hv2
          rw [hzero, map_zero] at hv2
          exact hv2.symm
        have h1_mem : ∃ r : ℕ, ∃ e ∈ 𝒜, e * e = e ∧ star e = e ∧ P_A * e ≠ 0 ∧
            Module.finrank ℂ (LinearMap.range e.toEuclideanLin) = r :=
          ⟨Module.finrank ℂ (LinearMap.range (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin),
            1, 𝒜.one_mem, mul_one 1, star_one _, by rw [mul_one]; exact hPA_ne, rfl⟩
        classical
        let r_min := Nat.find h1_mem
        rcases Nat.find_spec h1_mem with ⟨e, he_mem, he2, hestar, hPAe, her⟩
        have hmin : ∀ f ∈ 𝒜, f * f = f → star f = f → P_A * f ≠ 0 →
            Module.finrank ℂ (LinearMap.range e.toEuclideanLin) ≤
              Module.finrank ℂ (LinearMap.range f.toEuclideanLin) := by
          intro f hf hf2 hfstar hPAf
          rw [her]
          exact Nat.find_min' h1_mem ⟨f, hf, hf2, hfstar, hPAf, rfl⟩
        have hWAs : ∀ M : 𝒜, ∀ v ∈ W_A,
            (star (M : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin v ∈ W_A := by
          intro M v hv
          exact hWA ⟨star (M : Matrix (Fin n) (Fin n) ℂ), h𝒜 M M.2⟩ v hv
        have hWBs : ∀ M : 𝒜, ∀ v ∈ W_B,
            (star (θ M)).toEuclideanLin v ∈ W_B := by
          intro M v hv
          rw [← hstar M]
          exact hWB ⟨star (M : Matrix (Fin n) (Fin n) ℂ), h𝒜 M M.2⟩ v hv
        have hPA_comm : e * P_A = P_A * e := by
          have hc := projMatrix_comm_of_invariant W_A e (hWA ⟨e, he_mem⟩) (hWAs ⟨e, he_mem⟩)
          simp only [P_A, projMatrix_orthogonal_add, mul_sub, sub_mul, mul_one, one_mul, hc]
        have hPAe_idem : (P_A * e) * (P_A * e) = P_A * e := by
          calc
            (P_A * e) * (P_A * e) = P_A * (e * P_A) * e := by simp only [mul_assoc]
            _ = (P_A * P_A) * (e * e) := by rw [hPA_comm]; simp only [mul_assoc]
            _ = P_A * e := by rw [projMatrix_mul_self, he2]
        have hPAe_star : star (P_A * e) = P_A * e := by
          rw [star_mul, hestar, projMatrix_star, hPA_comm]
        have htr_proj : (P_A * e).trace = (P_B * θ ⟨e, he_mem⟩).trace := by
          have h1 : P_A * e = e - projMatrix W_A * e := by
            simp only [P_A, projMatrix_orthogonal_add, sub_mul, one_mul]
          have h2 : P_B * θ ⟨e, he_mem⟩ = θ ⟨e, he_mem⟩ - projMatrix W_B * θ ⟨e, he_mem⟩ := by
            simp only [P_B, projMatrix_orthogonal_add, sub_mul, one_mul]
          rw [h1, h2, Matrix.trace_sub, Matrix.trace_sub, htr ⟨e, he_mem⟩]
          congr 1
          exact projMatrix_mul_trace_eq T (hWA ⟨e, he_mem⟩) (hWAs ⟨e, he_mem⟩)
            (hWB ⟨e, he_mem⟩) (hWBs ⟨e, he_mem⟩) (hT ⟨e, he_mem⟩)
        have hPAe_pos : 0 < (P_A * e).trace.re := by
          calc
            0 < (star (P_A * e) * (P_A * e)).trace.re :=
              trace_star_mul_self_pos_of_ne_zero hPAe
            _ = (P_A * e).trace.re := by rw [hPAe_star, hPAe_idem]
        have hPB_ne : P_B * θ ⟨e, he_mem⟩ ≠ 0 := by
          intro hzero
          rw [hzero, Matrix.trace_zero] at htr_proj
          have h0 : (P_A * e).trace.re = 0 := by rw [htr_proj, Complex.zero_re]
          linarith
        have hv0 : ∃ v₀ : EuclideanSpace ℂ (Fin n), (P_A * e).toEuclideanLin v₀ ≠ 0 := by
          by_contra hnone
          push Not at hnone
          apply hPAe
          apply Matrix.toEuclideanLin.injective
          apply LinearMap.ext
          intro x
          rw [hnone x, map_zero, LinearMap.zero_apply]
        rcases hv0 with ⟨v₀, hv₀⟩
        let v : EuclideanSpace ℂ (Fin n) :=
          ((‖(P_A * e).toEuclideanLin v₀‖⁻¹ : ℝ) : ℂ) • (P_A * e).toEuclideanLin v₀
        have hv_norm : ‖v‖ = 1 := by
          simp only [v, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)
        have hv_orth : v ∈ W_Aᗮ := by
          refine W_Aᗮ.smul_mem _ ?_
          rw [toEuclideanLin_mul, LinearMap.comp_apply]
          exact projMatrix_orthogonal_mem W_Aᗮ (e.toEuclideanLin v₀)
        have hv_e : e.toEuclideanLin v = v := by
          have hePA : e * (P_A * e) = P_A * e := by
            rw [← mul_assoc, hPA_comm, mul_assoc, he2]
          dsimp only [v]
          rw [map_smul, ← LinearMap.comp_apply, ← toEuclideanLin_mul, hePA]
        have hw0 : ∃ w₀ : EuclideanSpace ℂ (Fin n), (P_B * θ ⟨e, he_mem⟩).toEuclideanLin w₀ ≠ 0 := by
          by_contra hnone
          push Not at hnone
          apply hPB_ne
          apply Matrix.toEuclideanLin.injective
          apply LinearMap.ext
          intro x
          rw [hnone x, map_zero, LinearMap.zero_apply]
        rcases hw0 with ⟨w₀, hw₀⟩
        let w : EuclideanSpace ℂ (Fin n) :=
          ((‖(P_B * θ ⟨e, he_mem⟩).toEuclideanLin w₀‖⁻¹ : ℝ) : ℂ) •
            (P_B * θ ⟨e, he_mem⟩).toEuclideanLin w₀
        have hw_norm : ‖w‖ = 1 := by
          simp only [w, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)
        have hw_orth : w ∈ W_Bᗮ := by
          refine W_Bᗮ.smul_mem _ ?_
          rw [toEuclideanLin_mul, LinearMap.comp_apply]
          exact projMatrix_orthogonal_mem W_Bᗮ ((θ ⟨e, he_mem⟩).toEuclideanLin w₀)
        have hw_e : (θ ⟨e, he_mem⟩).toEuclideanLin w = w := by
          have hPB_comm : θ ⟨e, he_mem⟩ * P_B = P_B * θ ⟨e, he_mem⟩ := by
            have hc := projMatrix_comm_of_invariant W_B (θ ⟨e, he_mem⟩)
              (hWB ⟨e, he_mem⟩) (hWBs ⟨e, he_mem⟩)
            simp only [P_B, projMatrix_orthogonal_add, mul_sub, sub_mul, mul_one, one_mul, hc]
          have hePB : θ ⟨e, he_mem⟩ * (P_B * θ ⟨e, he_mem⟩) = P_B * θ ⟨e, he_mem⟩ := by
            have he2B : θ ⟨e, he_mem⟩ * θ ⟨e, he_mem⟩ = θ ⟨e, he_mem⟩ := by
              rw [← map_mul]; congr 1; exact Subtype.ext he2
            rw [← mul_assoc, hPB_comm, mul_assoc, he2B]
          simp only [w, map_smul, ← LinearMap.comp_apply, ← toEuclideanLin_mul, hePB]
        have hnorm_eq : ∀ M : 𝒜,
            ‖(θ M).toEuclideanLin w‖ = ‖(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v‖ := by
          intro M
          have hMss : star (M : Matrix (Fin n) (Fin n) ℂ) * (M : Matrix (Fin n) (Fin n) ℂ) ∈ 𝒜 :=
            𝒜.mul_mem (h𝒜 M M.2) M.2
          rcases lagrange_minimal_proj 𝒜 h𝒜 P_A e he_mem he2 hestar hPAe hmin
            (star (M : Matrix (Fin n) (Fin n) ℂ) * M) hMss with ⟨c, hc⟩
          have hcB : θ ⟨e, he_mem⟩ * (star (θ M) * θ M) * θ ⟨e, he_mem⟩ =
              c • θ ⟨e, he_mem⟩ := by
            have h1 : θ (⟨e, he_mem⟩ * (⟨star (M : Matrix (Fin n) (Fin n) ℂ), h𝒜 M M.2⟩ * M) *
                ⟨e, he_mem⟩) = c • θ ⟨e, he_mem⟩ := by
              rw [← map_smul]; congr 1; exact Subtype.ext hc
            rw [map_mul, map_mul, map_mul, hstar M] at h1
            exact h1
          have hsqA : ‖(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v‖ ^ 2 = c.re := by
            rw [star_mul_toEuclideanLin_inner]
            calc
              (inner ℂ v ((star (M : Matrix (Fin n) (Fin n) ℂ) * M).toEuclideanLin v)).re
                = (inner ℂ (e.toEuclideanLin v)
                    ((star (M : Matrix (Fin n) (Fin n) ℂ) * M).toEuclideanLin
                      (e.toEuclideanLin v))).re := by rw [hv_e]
              _ = (inner ℂ v ((star e * ((star (M : Matrix (Fin n) (Fin n) ℂ) * M) * e)).toEuclideanLin v)).re := by
                  rw [inner_toEuclideanLin_left, ← LinearMap.comp_apply, ← toEuclideanLin_mul,
                    ← LinearMap.comp_apply, ← toEuclideanLin_mul, mul_assoc]
              _ = (inner ℂ v ((c • e).toEuclideanLin v)).re := by
                  rw [hestar, ← mul_assoc, hc]
              _ = (inner ℂ v (c • v)).re := by
                  rw [Matrix.toEuclideanLin.map_smul, LinearMap.smul_apply, hv_e]
              _ = c.re := by
                  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
                  simp
          have hsqB : ‖(θ M).toEuclideanLin w‖ ^ 2 = c.re := by
            rw [star_mul_toEuclideanLin_inner]
            have hwstar : star (θ ⟨e, he_mem⟩) = θ ⟨e, he_mem⟩ := by
              rw [← hstar ⟨e, he_mem⟩]; congr 1; exact Subtype.ext hestar
            calc
              (inner ℂ w ((star (θ M) * θ M).toEuclideanLin w)).re
                = (inner ℂ ((θ ⟨e, he_mem⟩).toEuclideanLin w)
                    ((star (θ M) * θ M).toEuclideanLin ((θ ⟨e, he_mem⟩).toEuclideanLin w))).re := by
                  rw [hw_e]
              _ = (inner ℂ w ((star (θ ⟨e, he_mem⟩) * ((star (θ M) * θ M) * θ ⟨e, he_mem⟩)).toEuclideanLin w)).re := by
                  rw [inner_toEuclideanLin_left, ← LinearMap.comp_apply, ← toEuclideanLin_mul,
                    ← LinearMap.comp_apply, ← toEuclideanLin_mul, mul_assoc]
              _ = (inner ℂ w ((c • θ ⟨e, he_mem⟩).toEuclideanLin w)).re := by
                  rw [hwstar, ← mul_assoc, hcB]
              _ = (inner ℂ w (c • w)).re := by
                  rw [Matrix.toEuclideanLin.map_smul, LinearMap.smul_apply, hw_e]
              _ = c.re := by
                  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hw_norm]
                  simp
          have hsq : ‖(θ M).toEuclideanLin w‖ ^ 2 =
              ‖(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v‖ ^ 2 := by
            rw [hsqA, hsqB]
          nlinarith [norm_nonneg ((θ M).toEuclideanLin w),
            norm_nonneg ((M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v)]
        let S_A : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
          { carrier := {u | ∃ M : 𝒜, (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v = u}
            add_mem' := fun ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩ =>
              ⟨M₁ + M₂, by simp [← hM₁, ← hM₂, map_add]⟩
            zero_mem' := ⟨0, by simp⟩
            smul_mem' := fun c _ ⟨M, hM⟩ => ⟨c • M, by simp [← hM]⟩ }
        let S_B : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
          { carrier := {u | ∃ M : 𝒜, (θ M).toEuclideanLin w = u}
            add_mem' := fun ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩ =>
              ⟨M₁ + M₂, by simp [← hM₁, ← hM₂, map_add]⟩
            zero_mem' := ⟨0, by simp⟩
            smul_mem' := fun c _ ⟨M, hM⟩ => ⟨c • M, by simp [← hM]⟩ }
        have hSA_orth : S_A ≤ W_Aᗮ := by
          rintro _ ⟨M, rfl⟩
          intro x hx
          rw [inner_eq_zero_symm, inner_toEuclideanLin_left, inner_eq_zero_symm]
          exact (Submodule.mem_orthogonal W_A v).mp hv_orth _ (hWAs M x hx)
        have hSB_orth : S_B ≤ W_Bᗮ := by
          rintro _ ⟨M, rfl⟩
          intro y hy
          rw [inner_eq_zero_symm, inner_toEuclideanLin_left, inner_eq_zero_symm]
          exact (Submodule.mem_orthogonal W_B w).mp hw_orth _ (hWBs M y hy)
        have hSA_inv : ∀ M : 𝒜, ∀ u ∈ S_A,
            (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin u ∈ S_A := by
          rintro M _ ⟨N, rfl⟩
          exact ⟨M * N, by simp⟩
        have hSB_inv : ∀ M : 𝒜, ∀ u ∈ S_B, (θ M).toEuclideanLin u ∈ S_B := by
          rintro M _ ⟨N, rfl⟩
          exact ⟨M * N, by simp [map_mul]⟩
        have hTS_wd : ∀ M₁ M₂ : 𝒜,
            (M₁ : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v =
              (M₂ : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v →
            (θ M₁).toEuclideanLin w = (θ M₂).toEuclideanLin w := by
          intro M₁ M₂ h12
          have h0 : ((M₁ - M₂ : 𝒜) : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v = 0 := by
            simp [map_sub, h12]
          have hn0 : ‖(θ (M₁ - M₂)).toEuclideanLin w‖ = 0 := by
            rw [hnorm_eq (M₁ - M₂), h0, norm_zero]
          have hsub0 : (θ (M₁ - M₂)).toEuclideanLin w = 0 := norm_eq_zero.mp hn0
          simpa [map_sub, sub_eq_zero] using hsub0
        have hTS_wd_symm : ∀ M₁ M₂ : 𝒜,
            (θ M₁).toEuclideanLin w = (θ M₂).toEuclideanLin w →
            (M₁ : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v =
              (M₂ : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v := by
          intro M₁ M₂ h12
          have h0 : (θ (M₁ - M₂)).toEuclideanLin w = 0 := by
            simp [map_sub, h12]
          have hn0 : ‖((M₁ - M₂ : 𝒜) : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v‖ = 0 := by
            rw [← hnorm_eq (M₁ - M₂), h0, norm_zero]
          have hsub0 : ((M₁ - M₂ : 𝒜) : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v = 0 :=
            norm_eq_zero.mp hn0
          simpa [map_sub, sub_eq_zero] using hsub0
        let T_S_fun : S_A → S_B := fun u =>
          ⟨(θ u.2.choose).toEuclideanLin w, ⟨u.2.choose, rfl⟩⟩
        have hTS_app : ∀ M : 𝒜,
            (T_S_fun ⟨(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v, ⟨M, rfl⟩⟩ :
              EuclideanSpace ℂ (Fin n)) = (θ M).toEuclideanLin w := by
          intro M
          exact hTS_wd _ M (⟨M, rfl⟩ :
            ∃ N : 𝒜, (N : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v =
              (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v).choose_spec
        let T_S_inv : S_B → S_A := fun u =>
          ⟨((u.2.choose : 𝒜) : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v, ⟨u.2.choose, rfl⟩⟩
        have hTS_inv_app : ∀ M : 𝒜,
            (T_S_inv ⟨(θ M).toEuclideanLin w, ⟨M, rfl⟩⟩ : EuclideanSpace ℂ (Fin n)) =
              (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v := by
          intro M
          exact hTS_wd_symm _ M (⟨M, rfl⟩ :
            ∃ N : 𝒜, (θ N).toEuclideanLin w = (θ M).toEuclideanLin w).choose_spec
        let T_S : S_A ≃ₗᵢ[ℂ] S_B :=
          { toFun := T_S_fun
            invFun := T_S_inv
            left_inv := fun ⟨u, M, hM⟩ => by
              apply Subtype.ext
              subst hM
              have h1 := hTS_app M
              have h2 : T_S_fun ⟨(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v, ⟨M, rfl⟩⟩ =
                  ⟨(θ M).toEuclideanLin w, ⟨M, rfl⟩⟩ := Subtype.ext h1
              rw [h2]
              exact hTS_inv_app M
            right_inv := fun ⟨u, M, hM⟩ => by
              apply Subtype.ext
              subst hM
              have h1 := hTS_inv_app M
              have h2 : T_S_inv ⟨(θ M).toEuclideanLin w, ⟨M, rfl⟩⟩ =
                  ⟨(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v, ⟨M, rfl⟩⟩ := Subtype.ext h1
              rw [h2]
              exact hTS_app M
            map_add' := fun ⟨u₁, M₁, hM₁⟩ ⟨u₂, M₂, hM₂⟩ => by
              apply Subtype.ext
              subst hM₁ hM₂
              have hsum : (M₁ : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v +
                  (M₂ : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v =
                  ((M₁ + M₂ : 𝒜) : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v := by
                simp [map_add]
              have hL := hTS_app (M₁ + M₂)
              have hL' : (T_S_fun ⟨(M₁ : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v +
                  (M₂ : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v,
                  S_A.add_mem ⟨M₁, rfl⟩ ⟨M₂, rfl⟩⟩ : EuclideanSpace ℂ (Fin n)) =
                  (θ (M₁ + M₂)).toEuclideanLin w := by
                simpa only [hsum] using hL
              change (T_S_fun ⟨(M₁ : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v +
                  (M₂ : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v, _⟩ : EuclideanSpace ℂ (Fin n)) =
                (T_S_fun ⟨(M₁ : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v, ⟨M₁, rfl⟩⟩ :
                  EuclideanSpace ℂ (Fin n)) +
                (T_S_fun ⟨(M₂ : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v, ⟨M₂, rfl⟩⟩ :
                  EuclideanSpace ℂ (Fin n))
              rw [hL', hTS_app M₁, hTS_app M₂, map_add, Matrix.toEuclideanLin.map_add,
                LinearMap.add_apply]
            map_smul' := fun c ⟨u, M, hM⟩ => by
              apply Subtype.ext
              subst hM
              have hsm : c • (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v =
                  ((c • M : 𝒜) : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v := by
                simp
              have hL := hTS_app (c • M)
              have hL' : (T_S_fun ⟨c • (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v,
                  S_A.smul_mem c ⟨M, rfl⟩⟩ : EuclideanSpace ℂ (Fin n)) =
                  (θ (c • M)).toEuclideanLin w := by
                simpa only [hsm] using hL
              change (T_S_fun ⟨c • (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v, _⟩ :
                  EuclideanSpace ℂ (Fin n)) =
                c • (T_S_fun ⟨(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v, ⟨M, rfl⟩⟩ :
                  EuclideanSpace ℂ (Fin n))
              rw [hL', hTS_app M, map_smul θ c M, map_smul Matrix.toEuclideanLin c (θ M),
                LinearMap.smul_apply]
            norm_map' := fun ⟨u, M, hM⟩ => by
              subst hM
              change ‖(T_S_fun ⟨(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v, ⟨M, rfl⟩⟩ :
                  EuclideanSpace ℂ (Fin n))‖ =
                ‖(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v‖
              rw [hTS_app M, hnorm_eq M] }
        let W_A' := W_A ⊔ S_A
        let W_B' := W_B ⊔ S_B
        have hWA' : ∀ M : 𝒜, ∀ x ∈ W_A',
            (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x ∈ W_A' := by
          intro M x hx
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, s, hs, rfl⟩
          rw [map_add]
          exact Submodule.add_mem_sup (hWA M a ha) (hSA_inv M s hs)
        have hWB' : ∀ M : 𝒜, ∀ y ∈ W_B', (θ M).toEuclideanLin y ∈ W_B' := by
          intro M y hy
          rcases Submodule.mem_sup.mp hy with ⟨b, hb, s, hs, rfl⟩
          rw [map_add]
          exact Submodule.add_mem_sup (hWB M b hb) (hSB_inv M s hs)
        have hsplitA : ∀ x ∈ W_A', x - W_A.starProjection x ∈ S_A := by
          intro x hx
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, s, hs, rfl⟩
          have ha' : W_A.starProjection a = a := Submodule.starProjection_eq_self_iff.mpr ha
          have hs' : W_A.starProjection s = 0 :=
            (Submodule.starProjection_apply_eq_zero_iff W_A).mpr (hSA_orth hs)
          rw [map_add, ha', hs', add_zero]
          simpa using hs
        have hsplitB : ∀ y ∈ W_B', y - W_B.starProjection y ∈ S_B := by
          intro y hy
          rcases Submodule.mem_sup.mp hy with ⟨b, hb, s, hs, rfl⟩
          have hb' : W_B.starProjection b = b := Submodule.starProjection_eq_self_iff.mpr hb
          have hs' : W_B.starProjection s = 0 :=
            (Submodule.starProjection_apply_eq_zero_iff W_B).mpr (hSB_orth hs)
          rw [map_add, hb', hs', add_zero]
          simpa using hs
        let T' : W_A' ≃ₗᵢ[ℂ] W_B' := combineOrthoEquiv T T_S hSA_orth hSB_orth
        have hT' : ∀ M : 𝒜, ∀ x : W_A',
            (T' ⟨(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x, hWA' M x.1 x.2⟩ :
              EuclideanSpace ℂ (Fin n)) = (θ M).toEuclideanLin (T' x) := by
          intro M ⟨x, hx⟩
          have hMx1 : (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin (W_A.starProjection x) ∈ W_A :=
            hWA M _ (Submodule.starProjection_apply_mem W_A x)
          have hMx2 : (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin (x - W_A.starProjection x) ∈ S_A :=
            hSA_inv M _ (hsplitA x hx)
          have hp1 : W_A.starProjection ((M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x) =
              (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin (W_A.starProjection x) := by
            have hsplit : x = W_A.starProjection x + (x - W_A.starProjection x) :=
              (add_sub_cancel _ _).symm
            conv_lhs => rw [hsplit, map_add, map_add]
            rw [Submodule.starProjection_eq_self_iff.mpr hMx1,
              (Submodule.starProjection_apply_eq_zero_iff W_A).mpr (hSA_orth hMx2), add_zero]
          have hp2 : (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x -
              W_A.starProjection ((M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x) =
              (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin (x - W_A.starProjection x) := by
            rw [hp1, ← map_sub]
          have hL1 : (T ⟨W_A.starProjection ((M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x),
              Submodule.starProjection_apply_mem W_A _⟩ : EuclideanSpace ℂ (Fin n)) =
              (θ M).toEuclideanLin
                (T ⟨W_A.starProjection x, Submodule.starProjection_apply_mem W_A x⟩) := by
            have heq : (⟨W_A.starProjection ((M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x),
                Submodule.starProjection_apply_mem W_A _⟩ : W_A) =
                ⟨(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin (W_A.starProjection x), hMx1⟩ :=
              Subtype.ext hp1
            rw [heq]
            exact hT M ⟨W_A.starProjection x, Submodule.starProjection_apply_mem W_A x⟩
          have hL2 : (T_S ⟨(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x -
              W_A.starProjection ((M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x),
              hsplitA _ (hWA' M x hx)⟩ : EuclideanSpace ℂ (Fin n)) =
              (θ M).toEuclideanLin (T_S ⟨x - W_A.starProjection x, hsplitA x hx⟩) := by
            rcases hsplitA x hx with ⟨N, hN⟩
            have h1 : (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin (x - W_A.starProjection x) =
                ((M * N : 𝒜) : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v := by
              rw [← hN]
              simp only [Subalgebra.coe_mul, toEuclideanLin_mul, LinearMap.comp_apply]
            have heq : (⟨(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x -
                W_A.starProjection ((M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x),
                hsplitA _ (hWA' M x hx)⟩ : S_A) =
                ⟨((M * N : 𝒜) : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v, ⟨M * N, rfl⟩⟩ :=
              Subtype.ext (hp2.trans h1)
            have heq2 : (⟨x - W_A.starProjection x, hsplitA x hx⟩ : S_A) =
                ⟨(N : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v, ⟨N, rfl⟩⟩ :=
              Subtype.ext hN.symm
            rw [heq, heq2]
            change (T_S_fun ⟨((M * N : 𝒜) : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v,
                ⟨M * N, rfl⟩⟩ : EuclideanSpace ℂ (Fin n)) =
              (θ M).toEuclideanLin
                (T_S_fun ⟨(N : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v, ⟨N, rfl⟩⟩)
            rw [hTS_app (M * N), hTS_app N, map_mul, toEuclideanLin_mul, LinearMap.comp_apply]
          change (T ⟨W_A.starProjection ((M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x), _⟩ :
              EuclideanSpace ℂ (Fin n)) +
            (T_S ⟨(M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x -
              W_A.starProjection ((M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x), _⟩ :
              EuclideanSpace ℂ (Fin n)) =
            (θ M).toEuclideanLin
              ((T ⟨W_A.starProjection x, _⟩ : EuclideanSpace ℂ (Fin n)) +
                (T_S ⟨x - W_A.starProjection x, _⟩ : EuclideanSpace ℂ (Fin n)))
          rw [hL1, hL2, map_add]
        have hdisj : Disjoint W_A S_A :=
          (submodule_isCompl_orthogonal W_A).disjoint.mono_right hSA_orth
        have hfin_eq : Module.finrank ℂ W_A' = Module.finrank ℂ W_A + Module.finrank ℂ S_A := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq W_A S_A
          rw [hdisj.eq_bot, finrank_bot, add_zero] at h
          exact h
        have hv_mem : v ∈ S_A := ⟨1, by simp⟩
        have hv_ne : v ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hv_norm
          norm_num at hv_norm
        have hSA_pos : 0 < Module.finrank ℂ S_A :=
          Module.finrank_pos_iff.mpr ⟨⟨⟨v, hv_mem⟩, 0, by simp [hv_ne]⟩⟩
        have hk' : n - Module.finrank ℂ W_A' ≤ k := by omega
        exact ih W_A' W_B' hk' T' hWA' hWB' hT'
  have h0 : ∃ U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      ∀ M : 𝒜, U.toLinearMap ∘ₗ (M : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin =
        (θ M).toEuclideanLin ∘ₗ U.toLinearMap :=
    hex n ⊥ ⊥ (by simp)
      { toFun := fun ⟨x, hx⟩ => ⟨0, Submodule.zero_mem _⟩
        invFun := fun ⟨y, hy⟩ => ⟨0, Submodule.zero_mem _⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext (Eq.symm (by simpa using hx))
        right_inv := fun ⟨y, hy⟩ => Subtype.ext (Eq.symm (by simpa using hy))
        map_add' := fun _ _ => Subtype.ext (add_zero 0).symm
        map_smul' := fun _ _ => Subtype.ext (smul_zero _).symm
        norm_map' := fun ⟨x, hx⟩ => by
          have hx0 : x = 0 := by simpa using hx
          change ‖(0 : EuclideanSpace ℂ (Fin n))‖ = ‖x‖
          rw [hx0, norm_zero] }
      (fun _ x hx => by
        have hx0 : x = 0 := by simpa using hx
        rw [hx0, map_zero]
        exact Submodule.zero_mem _)
      (fun _ y hy => by
        have hy0 : y = 0 := by simpa using hy
        rw [hy0, map_zero]
        exact Submodule.zero_mem _)
      (fun _ ⟨x, hx⟩ => by
        have hx0 : x = 0 := by simpa using hx
        change (0 : EuclideanSpace ℂ (Fin n)) = (θ _).toEuclideanLin 0
        rw [map_zero])
  rcases h0 with ⟨U, hU⟩
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  let U_mat : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b U.toLinearMap
  have hU_mem : U_mat ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    U.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin n) ℂ)
      (EuclideanSpace.basisFun (Fin n) ℂ)
  refine ⟨⟨U_mat, hU_mem⟩, fun M => ?_⟩
  have hU_inv : U_mat * star U_mat = 1 := (Matrix.mem_unitaryGroup_iff).mp hU_mem
  have hmat : ∀ X : Matrix (Fin n) (Fin n) ℂ, LinearMap.toMatrix b b X.toEuclideanLin = X := by
    intro X
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hrepr : b.repr (X.toEuclideanLin (b j)) i =
        (X.toEuclideanLin (EuclideanSpace.single j 1)).ofLp i := by
      simp [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [hrepr]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hsingle : ∀ k : Fin n, (EuclideanSpace.single j (1 : ℂ)).ofLp k = if k = j then 1 else 0 :=
      fun k => by simp [EuclideanSpace.single]
    simp_rw [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcomm : U_mat * (M : Matrix (Fin n) (Fin n) ℂ) = θ M * U_mat := by
    have h1 := congr_arg (LinearMap.toMatrix b b) (hU M)
    rw [LinearMap.toMatrix_comp (v₁ := b) (v₂ := b) (v₃ := b),
      LinearMap.toMatrix_comp (v₁ := b) (v₂ := b) (v₃ := b),
      hmat (M : Matrix (Fin n) (Fin n) ℂ), hmat (θ M)] at h1
    exact h1
  calc
    U_mat * (M : Matrix (Fin n) (Fin n) ℂ) * star U_mat
      = (θ M * U_mat) * star U_mat := by rw [hcomm]
    _ = θ M * (U_mat * star U_mat) := by rw [mul_assoc]
    _ = θ M := by rw [hU_inv, mul_one]

/-- Backward direction of Specht's theorem: if two `n × n` complex matrices have equal traces
on every word `w : List Bool` in `A, star A` and `B, star B`, they are unitarily equivalent. -/
theorem specht_backward {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (htr : ∀ w : List Bool, (evalWord w A).trace = (evalWord w B).trace) :
    UnitarilyEquivalent A B := by
  let Φ : FreeAlgebra ℂ Bool →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    FreeAlgebra.lift ℂ (fun b => if b then A else star A)
  let Ψ : FreeAlgebra ℂ Bool →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    FreeAlgebra.lift ℂ (fun b => if b then B else star B)
  let wordMon : List Bool → FreeAlgebra ℂ Bool := fun w => (w.map (FreeAlgebra.ι ℂ)).prod
  have hΦ_word : ∀ w : List Bool, Φ (wordMon w) = evalWord w A := by
    intro w
    induction w with
    | nil => simp [wordMon, evalWord]
    | cons b ws ih =>
      simp only [wordMon, evalWord, List.map_cons, List.prod_cons, map_mul] at ih ⊢
      rw [ih]
      simp [Φ]
  have hΨ_word : ∀ w : List Bool, Ψ (wordMon w) = evalWord w B := by
    intro w
    induction w with
    | nil => simp [wordMon, evalWord]
    | cons b ws ih =>
      simp only [wordMon, evalWord, List.map_cons, List.prod_cons, map_mul] at ih ⊢
      rw [ih]
      simp [Ψ]
  have hspan : ∀ p : FreeAlgebra ℂ Bool, p ∈ Submodule.span ℂ (Set.range wordMon) := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 r =>
      have h1 : (algebraMap ℂ (FreeAlgebra ℂ Bool) r) = r • wordMon [] := by
        simp [wordMon, Algebra.algebraMap_eq_smul_one]
      rw [h1]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], rfl⟩)
    | grade1 b =>
      have h1 : FreeAlgebra.ι ℂ b = wordMon [b] := by simp [wordMon]
      rw [h1]
      exact Submodule.subset_span ⟨[b], rfl⟩
    | add p q hp hq => exact Submodule.add_mem _ hp hq
    | mul p q hp hq =>
      refine Submodule.span_induction (p := fun x _ => x * q ∈ Submodule.span ℂ (Set.range wordMon))
        ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨w₁, rfl⟩
        refine Submodule.span_induction
          (p := fun y _ => wordMon w₁ * y ∈ Submodule.span ℂ (Set.range wordMon))
          ?_ ?_ ?_ ?_ hq
        · rintro _ ⟨w₂, rfl⟩
          have hmul : wordMon w₁ * wordMon w₂ = wordMon (w₁ ++ w₂) := by
            simp [wordMon, List.map_append, List.prod_append]
          rw [hmul]
          exact Submodule.subset_span ⟨w₁ ++ w₂, rfl⟩
        · simp
        · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
      · simp
      · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  have htr_all : ∀ p : FreeAlgebra ℂ Bool, (Φ p).trace = (Ψ p).trace := by
    intro p
    refine Submodule.span_induction (p := fun x _ => (Φ x).trace = (Ψ x).trace)
      ?_ ?_ ?_ ?_ (hspan p)
    · rintro _ ⟨w, rfl⟩
      rw [hΦ_word w, hΨ_word w, htr w]
    · simp
    · intro x y _ _ hx hy
      simp only [map_add, Matrix.trace_add, hx, hy]
    · intro c x _ hx
      simp only [map_smul, Matrix.trace_smul, hx]
  have hstar_pair : ∀ p : FreeAlgebra ℂ Bool,
      ∃ p' : FreeAlgebra ℂ Bool, Φ p' = star (Φ p) ∧ Ψ p' = star (Ψ p) := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 r =>
      refine ⟨algebraMap ℂ (FreeAlgebra ℂ Bool) (star r), ?_, ?_⟩
      · simp [Algebra.algebraMap_eq_smul_one]
      · simp [Algebra.algebraMap_eq_smul_one]
    | grade1 b =>
      refine ⟨FreeAlgebra.ι ℂ (!b), ?_, ?_⟩
      · cases b <;> simp [Φ]
      · cases b <;> simp [Ψ]
    | add p q hp hq =>
      rcases hp with ⟨p', hp1, hp2⟩
      rcases hq with ⟨q', hq1, hq2⟩
      exact ⟨p' + q', by simp [hp1, hq1], by simp [hp2, hq2]⟩
    | mul p q hp hq =>
      rcases hp with ⟨p', hp1, hp2⟩
      rcases hq with ⟨q', hq1, hq2⟩
      exact ⟨q' * p', by simp [hp1, hq1], by simp [hp2, hq2]⟩
  have hker : ∀ p : FreeAlgebra ℂ Bool, Φ p = 0 → Ψ p = 0 := by
    intro p hp
    rcases hstar_pair p with ⟨p', hp1, hp2⟩
    have htr0 : (star (Ψ p) * Ψ p).trace = 0 := by
      rw [← hp2, ← map_mul, ← htr_all (p' * p), map_mul, hp1, hp, mul_zero, Matrix.trace_zero]
    exact eq_zero_of_trace_star_mul_self_eq_zero htr0
  let 𝒜 : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Φ.range
  have h𝒜_star : ∀ M ∈ 𝒜, star M ∈ 𝒜 := by
    rintro _ ⟨p, rfl⟩
    rcases hstar_pair p with ⟨p', hp1, _⟩
    exact ⟨p', hp1⟩
  let θ : 𝒜 →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M => Ψ M.2.choose
      map_one' := by
        have hch : Φ (1 : 𝒜).2.choose = 1 := (1 : 𝒜).2.choose_spec
        have hdiff : Φ ((1 : 𝒜).2.choose - 1) = 0 := by
          rw [map_sub, hch, map_one, sub_self]
        have h2 := hker _ hdiff
        simp only [map_sub, sub_eq_zero, map_one] at h2
        exact h2
      map_mul' := fun M₁ M₂ => by
        have hch : Φ (M₁ * M₂).2.choose = M₁.1 * M₂.1 := (M₁ * M₂).2.choose_spec
        have h1 : Φ M₁.2.choose = M₁.1 := M₁.2.choose_spec
        have h2' : Φ M₂.2.choose = M₂.1 := M₂.2.choose_spec
        have hdiff : Φ ((M₁ * M₂).2.choose - M₁.2.choose * M₂.2.choose) = 0 := by
          rw [map_sub, map_mul, hch, h1, h2', sub_self]
        have h2 := hker _ hdiff
        simp only [map_sub, map_mul, sub_eq_zero] at h2
        exact h2
      map_zero' := by
        have hdiff : Φ ((0 : 𝒜).2.choose) = 0 := (0 : 𝒜).2.choose_spec
        exact hker _ hdiff
      map_add' := fun M₁ M₂ => by
        have hch : Φ (M₁ + M₂).2.choose = M₁.1 + M₂.1 := (M₁ + M₂).2.choose_spec
        have h1 : Φ M₁.2.choose = M₁.1 := M₁.2.choose_spec
        have h2' : Φ M₂.2.choose = M₂.1 := M₂.2.choose_spec
        have hdiff : Φ ((M₁ + M₂).2.choose - (M₁.2.choose + M₂.2.choose)) = 0 := by
          rw [map_sub, map_add, hch, h1, h2', sub_self]
        have h2 := hker _ hdiff
        simp only [map_sub, map_add, sub_eq_zero] at h2
        exact h2
      commutes' := fun r => by
        have hch : Φ (algebraMap ℂ 𝒜 r).2.choose = algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) r :=
          (algebraMap ℂ 𝒜 r).2.choose_spec
        have hdiff : Φ ((algebraMap ℂ 𝒜 r).2.choose - algebraMap ℂ (FreeAlgebra ℂ Bool) r) = 0 := by
          rw [map_sub, hch, AlgHom.commutes, sub_self]
        have h2 := hker _ hdiff
        simp only [map_sub, AlgHom.commutes, sub_eq_zero] at h2
        exact h2 }
  have hθ_app : ∀ p : FreeAlgebra ℂ Bool, θ ⟨Φ p, ⟨p, rfl⟩⟩ = Ψ p := by
    intro p
    have hch : Φ (⟨Φ p, ⟨p, rfl⟩⟩ : 𝒜).2.choose = Φ p := (⟨Φ p, ⟨p, rfl⟩⟩ : 𝒜).2.choose_spec
    have hdiff : Φ ((⟨Φ p, ⟨p, rfl⟩⟩ : 𝒜).2.choose - p) = 0 := by
      rw [map_sub, hch, sub_self]
    have h2 := hker _ hdiff
    simp only [map_sub, sub_eq_zero] at h2
    exact h2
  have hθ_star : ∀ M : 𝒜, θ ⟨star (M : Matrix (Fin n) (Fin n) ℂ), h𝒜_star M M.2⟩ = star (θ M) := by
    intro M
    rcases M with ⟨M, p, rfl⟩
    change θ ⟨star (Φ p), h𝒜_star (Φ p) ⟨p, rfl⟩⟩ = star (θ ⟨Φ p, ⟨p, rfl⟩⟩)
    rcases hstar_pair p with ⟨p', hp1, hp2⟩
    have heq : (⟨star (Φ p), h𝒜_star (Φ p) ⟨p, rfl⟩⟩ : 𝒜) = ⟨Φ p', ⟨p', rfl⟩⟩ :=
      Subtype.ext hp1.symm
    rw [heq, hθ_app p', hθ_app p, hp2]
  have hθ_tr : ∀ M : 𝒜, (θ M).trace = (M : Matrix (Fin n) (Fin n) ℂ).trace := by
    intro M
    rcases M with ⟨M, p, rfl⟩
    change (θ ⟨Φ p, ⟨p, rfl⟩⟩).trace = (Φ p).trace
    rw [hθ_app p, htr_all p]
  rcases trace_preserving_star_alg_unitary 𝒜 h𝒜_star θ hθ_star hθ_tr with ⟨U, hU⟩
  refine ⟨U, ?_⟩
  have hA : Φ (FreeAlgebra.ι ℂ true) = A := by simp [Φ]
  have hB : Ψ (FreeAlgebra.ι ℂ true) = B := by simp [Ψ]
  have hUA := hU ⟨Φ (FreeAlgebra.ι ℂ true), ⟨FreeAlgebra.ι ℂ true, rfl⟩⟩
  rw [hθ_app (FreeAlgebra.ι ℂ true)] at hUA
  simpa [hA, hB] using hUA

/-- **Specht's theorem**: two `n × n` complex matrices `A` and `B` are unitarily equivalent
if and only if `trace (evalWord w A) = trace (evalWord w B)` for every finite word
`w : List Bool` in `A` and `star A`. -/
theorem specht_theorem {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    UnitarilyEquivalent A B ↔ ∀ w : List Bool, (evalWord w A).trace = (evalWord w B).trace :=
  ⟨specht_forward, specht_backward⟩

end SpechtTheorem

end
