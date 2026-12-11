module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.RowCol

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Rouché–Capelli theorem

This file proves the **Rouché–Capelli theorem** (also known as the **Kronecker–Capelli theorem**,
`Q2071632` in the Xerj Math observatory) for systems of linear equations over a field `K`:

* `Matrix.exists_mul_eq_iff_rank_fromCols_eq`: a matrix equation `A * X = B` has a solution `X` if
  and only if `A.rank = (A.fromCols B).rank`.
* `Matrix.exists_mulVec_eq_iff_rank_fromCols_replicateCol_eq`: for any nonempty finite index type
  `ι`, a linear system `A.mulVec x = b` has a solution `x` if and only if
  `A.rank = (A.fromCols (Matrix.replicateCol ι b)).rank`.
* `Matrix.rouche_capelli`: the classical Rouché–Capelli criterion for `A.mulVec x = b` using the
  augmented matrix `A.fromCols (Matrix.replicateCol Unit b)`.
* `Matrix.existsUnique_mulVec_eq_iff_rank_eq`: a linear system `A.mulVec x = b` has a unique
  solution if and only if the coefficient and augmented matrices have the same rank and that rank
  equals the number of unknowns `Fintype.card n`.
* `Matrix.finrank_ker_mulVecLin_eq_card_sub_rank`: the solution space of the homogeneous system
  `A.mulVec x = 0` has dimension `Fintype.card n - A.rank`.
-/

namespace Matrix

section Private

private lemma range_col_fromCols {m n k R : Type*} (A : Matrix m n R) (B : Matrix m k R) :
    Set.range (A.fromCols B).col = Set.range A.col ∪ Set.range B.col := by
  ext v
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨j | j, rfl⟩
    · left
      exact ⟨j, by ext i; rfl⟩
    · right
      exact ⟨j, by ext i; rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Sum.inl j, by ext i; rfl⟩
    · exact ⟨Sum.inr j, by ext i; rfl⟩

private lemma span_range_col_fromCols {m n k R : Type*} [Semiring R]
    (A : Matrix m n R) (B : Matrix m k R) :
    Submodule.span R (Set.range (A.fromCols B).col) =
      Submodule.span R (Set.range A.col) ⊔ Submodule.span R (Set.range B.col) := by
  rw [range_col_fromCols, Submodule.span_union]

private lemma mulVec_injective_iff_rank_eq_card {m n K : Type*} [Field K] [Fintype n]
    (A : Matrix m n K) :
    Function.Injective A.mulVec ↔ A.rank = Fintype.card n := by
  have hcard : Module.finrank K (n → K) = Fintype.card n := Module.finrank_pi K
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, hcard] at hrn
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot]
  constructor
  · intro hker
    rw [hker, finrank_bot, add_zero] at hrn
    exact hrn
  · intro hrank
    have hker0 : Module.finrank K (LinearMap.ker A.mulVecLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hker0

end Private

public section

/-- **Rouché–Capelli theorem** (matrix equation form): for matrices `A : Matrix m n K` and
`B : Matrix m k K` over a field `K` with `n` and `k` finite, there exists `X : Matrix n k K` with
`A * X = B` if and only if `A` and the horizontally augmented matrix `A.fromCols B` have the same
rank. -/
theorem exists_mul_eq_iff_rank_fromCols_eq {m n k K : Type*} [Field K] [Fintype n] [Finite k]
    (A : Matrix m n K) (B : Matrix m k K) :
    (∃ X : Matrix n k K, A * X = B) ↔ A.rank = (A.fromCols B).rank := by
  have hle : Submodule.span K (Set.range A.col) ≤
      Submodule.span K (Set.range (A.fromCols B).col) := by
    rw [span_range_col_fromCols]
    exact le_sup_left
  have hfin : Module.Finite K (Submodule.span K (Set.range (A.fromCols B).col)) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  constructor
  · rintro ⟨X, hX⟩
    have hB_le : Submodule.span K (Set.range B.col) ≤ Submodule.span K (Set.range A.col) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [← Matrix.range_mulVecLin, SetLike.mem_coe, LinearMap.mem_range]
      refine ⟨X.col j, ?_⟩
      ext i
      have hij := congrFun (congrFun hX i) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij
    have hspan_eq : Submodule.span K (Set.range (A.fromCols B).col) =
        Submodule.span K (Set.range A.col) := by
      rw [span_range_col_fromCols, sup_eq_left.mpr hB_le]
    rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col, hspan_eq]
  · intro hrank
    have hfinrank_eq :
        Module.finrank K (Submodule.span K (Set.range A.col)) =
          Module.finrank K (Submodule.span K (Set.range (A.fromCols B).col)) := by
      simpa [Matrix.finrank_span_range_col] using hrank
    have hspan_eq :
        Submodule.span K (Set.range A.col) =
          Submodule.span K (Set.range (A.fromCols B).col) :=
      Submodule.eq_of_le_of_finrank_eq hle hfinrank_eq
    have hcol : ∀ j : k, ∃ x : n → K, A.mulVec x = B.col j := by
      intro j
      have hmem : B.col j ∈ Submodule.span K (Set.range A.col) := by
        rw [hspan_eq, span_range_col_fromCols]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
      rw [← Matrix.range_mulVecLin, LinearMap.mem_range] at hmem
      exact hmem
    choose f hf using hcol
    refine ⟨Matrix.of fun i j => f j i, ?_⟩
    ext i j
    have hj := congrFun (hf j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hj

/-- **Rouché–Capelli theorem** (arbitrary nonempty finite column index for the RHS): for a matrix
`A : Matrix m n K` and vector `b : m → K` over a field `K` with `n` finite, the linear system
`A.mulVec x = b` has a solution if and only if `A` and the augmented matrix
`A.fromCols (Matrix.replicateCol ι b)` have the same rank. -/
theorem exists_mulVec_eq_iff_rank_fromCols_replicateCol_eq {m n ι K : Type*}
    [Field K] [Fintype n] [Nonempty ι] [Finite ι]
    (A : Matrix m n K) (b : m → K) :
    (∃ x : n → K, A.mulVec x = b) ↔
      A.rank = (A.fromCols (Matrix.replicateCol ι b)).rank := by
  rw [← exists_mul_eq_iff_rank_fromCols_eq A (Matrix.replicateCol ι b)]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨Matrix.replicateCol ι x, ?_⟩
    ext i j
    have hi := congrFun hx i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
  · rintro ⟨X, hX⟩
    let j₀ : ι := Classical.arbitrary ι
    refine ⟨X.col j₀, ?_⟩
    ext i
    have hij := congrFun (congrFun hX i) j₀
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij

/-- **Rouché–Capelli theorem**: a system of linear equations `A.mulVec x = b` over a field `K`
has a solution `x : n → K` if and only if the rank of the coefficient matrix `A` equals the rank
of the augmented matrix `A.fromCols (Matrix.replicateCol Unit b)`. -/
theorem rouche_capelli {m n K : Type*} [Field K] [Fintype n]
    (A : Matrix m n K) (b : m → K) :
    (∃ x : n → K, A.mulVec x = b) ↔
      A.rank = (A.fromCols (Matrix.replicateCol Unit b)).rank :=
  exists_mulVec_eq_iff_rank_fromCols_replicateCol_eq (ι := Unit) A b

/-- **Rouché–Capelli theorem** (uniqueness criterion): a system of linear equations
`A.mulVec x = b` over a field `K` has a unique solution if and only if the coefficient matrix `A`
and the augmented matrix `A.fromCols (Matrix.replicateCol Unit b)` have the same rank, and that
rank equals the number of unknowns `Fintype.card n`. -/
theorem existsUnique_mulVec_eq_iff_rank_eq {m n K : Type*} [Field K] [Fintype n]
    (A : Matrix m n K) (b : m → K) :
    (∃! x : n → K, A.mulVec x = b) ↔
      A.rank = (A.fromCols (Matrix.replicateCol Unit b)).rank ∧ A.rank = Fintype.card n := by
  constructor
  · rintro ⟨x, hx, huniq⟩
    refine ⟨(rouche_capelli A b).mp ⟨x, hx⟩, (mulVec_injective_iff_rank_eq_card A).mp ?_⟩
    intro u v huv
    have hu : A.mulVec (x + (u - v)) = b := by
      rw [Matrix.mulVec_add, Matrix.mulVec_sub, huv, sub_self, add_zero, hx]
    have hdiff : x + (u - v) = x := huniq _ hu
    have huv0 : u - v = 0 := by simpa using congrArg (· - x) hdiff
    exact sub_eq_zero.mp huv0
  · rintro ⟨hrank, hcard⟩
    obtain ⟨x, hx⟩ := (rouche_capelli A b).mpr hrank
    have hinj := (mulVec_injective_iff_rank_eq_card A).mpr hcard
    exact ⟨x, hx, fun y hy => hinj (hy.trans hx.symm)⟩

/-- **Rouché–Capelli theorem** (dimension of the homogeneous solution space): the kernel of
`A.mulVecLin` has dimension `Fintype.card n - A.rank`. -/
theorem finrank_ker_mulVecLin_eq_card_sub_rank {m n K : Type*} [Field K] [Fintype n]
    (A : Matrix m n K) :
    Module.finrank K (LinearMap.ker A.mulVecLin) = Fintype.card n - A.rank := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi K] at hrn
  omega

end

end Matrix
