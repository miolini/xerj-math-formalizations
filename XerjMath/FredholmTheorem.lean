module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Fredholm's Theorem and the Fredholm Alternative

This file formalizes **Fredholm's theorem** (`Q3984069`) on the four fundamental subspaces,
solvability of linear systems, and the Fredholm alternative in three settings:

1. **Finite-dimensional inner product spaces** (`E, F` over `ℝ` or `ℂ`):
   * `FredholmTheorem.ker_adjoint_eq_orthogonal_range`: `ker(T*) = (range T)ᗮ`
   * `FredholmTheorem.range_eq_orthogonal_ker_adjoint`: `range(T) = (ker T*)ᗮ`
   * `FredholmTheorem.ker_eq_orthogonal_range_adjoint`: `ker(T) = (range T*)ᗮ`
   * `FredholmTheorem.range_adjoint_eq_orthogonal_ker`: `range(T*) = (ker T)ᗮ`
   * `FredholmTheorem.fredholm_theorem_inner`: `T x = b` has a solution iff `b ⊥ ker(T*)`
   * `FredholmTheorem.fredholm_alternative_inner`: `Xor' (∃ x, T x = b) (∃ y, T* y = 0 ∧ ⟪y, b⟫ ≠ 0)`
   * `FredholmTheorem.fredholm_alternative_square` and `FredholmTheorem.finrank_ker_eq_finrank_ker_adjoint`

2. **Real matrices** `A : Matrix (Fin m) (Fin n) ℝ`:
   * `FredholmTheorem.matrix_ker_transpose_iff`: `Aᵀ y = 0 ↔ ∀ x, y ⬝ᵥ (A *ᵥ x) = 0`
   * `FredholmTheorem.matrix_fredholm_theorem`: `(∃ x, A *ᵥ x = b) ↔ ∀ y, Aᵀ *ᵥ y = 0 → y ⬝ᵥ b = 0`
   * `FredholmTheorem.matrix_fredholm_alternative`: `Xor' (∃ x, A *ᵥ x = b) (∃ y, Aᵀ *ᵥ y = 0 ∧ y ⬝ᵥ b ≠ 0)`
   * `FredholmTheorem.matrix_fredholm_alternative_square`: for square `A`, `Xor' (∀ b, ∃! x, A *ᵥ x = b) (∃ x ≠ 0, A *ᵥ x = 0)`

3. **Hilbert space operators `I - K` with finite-rank `K : H →L[𝕜] H`** (arbitrary, possibly
   infinite-dimensional Hilbert space `H`):
   * `FredholmTheorem.fredholm_finiteRank_range`: `range(1 - K) = (ker(1 - K*))ᗮ`
   * `FredholmTheorem.fredholm_finiteRank_solvable_iff`: `(∃ x, (1 - K) x = b) ↔ ∀ y, (1 - K*) y = 0 → ⟪y, b⟫ = 0`
   * `FredholmTheorem.fredholm_finiteRank_alternative`: `Xor' (∀ b, ∃! x, (1 - K) x = b) (∃ x ≠ 0, (1 - K) x = 0)`
   * `FredholmTheorem.fredholm_finiteRank_finrank_ker`: `finrank (ker (1 - K)) = finrank (ker (1 - K*))`
-/

public section

namespace FredholmTheorem

open scoped InnerProductSpace

section FiniteDimInner

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- First fundamental subspace identity: `ker(T*) = (range T)ᗮ`. -/
theorem ker_adjoint_eq_orthogonal_range (T : E →ₗ[𝕜] F) :
    LinearMap.ker (LinearMap.adjoint T) = (LinearMap.range T)ᗮ := by
  ext y
  rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
  constructor
  · intro hy u hu
    obtain ⟨x, rfl⟩ := hu
    rw [← LinearMap.adjoint_inner_right, hy, inner_zero_right]
  · intro h
    apply ext_inner_right 𝕜
    intro x
    rw [inner_zero_left, LinearMap.adjoint_inner_left]
    have h1 := h (T x) ⟨x, rfl⟩
    rw [← inner_conj_symm, h1, map_zero]

/-- Second fundamental subspace identity: `range(T) = (ker T*)ᗮ`. -/
theorem range_eq_orthogonal_ker_adjoint (T : E →ₗ[𝕜] F) :
    LinearMap.range T = (LinearMap.ker (LinearMap.adjoint T))ᗮ := by
  rw [ker_adjoint_eq_orthogonal_range, Submodule.orthogonal_orthogonal]

/-- Third fundamental subspace identity: `ker(T) = (range T*)ᗮ`. -/
theorem ker_eq_orthogonal_range_adjoint (T : E →ₗ[𝕜] F) :
    LinearMap.ker T = (LinearMap.range (LinearMap.adjoint T))ᗮ := by
  have h := ker_adjoint_eq_orthogonal_range (LinearMap.adjoint T)
  simpa using h

/-- Fourth fundamental subspace identity: `range(T*) = (ker T)ᗮ`. -/
theorem range_adjoint_eq_orthogonal_ker (T : E →ₗ[𝕜] F) :
    LinearMap.range (LinearMap.adjoint T) = (LinearMap.ker T)ᗮ := by
  rw [ker_eq_orthogonal_range_adjoint, Submodule.orthogonal_orthogonal]

/-- **Fredholm's theorem** on finite-dimensional inner product spaces: `T x = b` has a solution
if and only if `b` is orthogonal to `ker(T*)`. -/
theorem fredholm_theorem_inner (T : E →ₗ[𝕜] F) (b : F) :
    (∃ x : E, T x = b) ↔ ∀ y : F, LinearMap.adjoint T y = 0 → ⟪y, b⟫_𝕜 = 0 := by
  have hmem : (∃ x : E, T x = b) ↔ b ∈ LinearMap.range T := Iff.rfl
  rw [hmem, range_eq_orthogonal_ker_adjoint, Submodule.mem_orthogonal]
  simp only [LinearMap.mem_ker]

/-- **Fredholm's alternative** on finite-dimensional inner product spaces: either `T x = b` has
a solution or there exists `y ∈ ker(T*)` with `⟪y, b⟫ ≠ 0`, and not both. -/
theorem fredholm_alternative_inner (T : E →ₗ[𝕜] F) (b : F) :
    ((∃ x : E, T x = b) ∧ ¬(∃ y : F, LinearMap.adjoint T y = 0 ∧ ⟪y, b⟫_𝕜 ≠ 0)) ∨
    ((∃ y : F, LinearMap.adjoint T y = 0 ∧ ⟪y, b⟫_𝕜 ≠ 0) ∧ ¬(∃ x : E, T x = b)) := by
  rw [fredholm_theorem_inner]
  by_cases h : ∀ y : F, LinearMap.adjoint T y = 0 → ⟪y, b⟫_𝕜 = 0
  · exact Or.inl ⟨h, fun ⟨y, hy0, hyne⟩ => hyne (h y hy0)⟩
  · push Not at h
    exact Or.inr ⟨h, fun hall => by obtain ⟨y, hy0, hyne⟩ := h; exact hyne (hall y hy0)⟩

/-- For any linear endomorphism `T` on a finite-dimensional inner product space,
`dim(ker T) = dim(ker T*)`. -/
theorem finrank_ker_eq_finrank_ker_adjoint (T : E →ₗ[𝕜] E) :
    Module.finrank 𝕜 (LinearMap.ker T) = Module.finrank 𝕜 (LinearMap.ker (LinearMap.adjoint T)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range T)
  rw [← ker_adjoint_eq_orthogonal_range T] at h2
  omega

/-- **Square Fredholm alternative** on a finite-dimensional inner product space: either
`T x = b` has a unique solution for every `b`, or `T x = 0` has a nonzero solution, and not
both. -/
theorem fredholm_alternative_square (T : E →ₗ[𝕜] E) :
    ((∀ b : E, ∃! x : E, T x = b) ∧ ¬(∃ x : E, x ≠ 0 ∧ T x = 0)) ∨
    ((∃ x : E, x ≠ 0 ∧ T x = 0) ∧ ¬(∀ b : E, ∃! x : E, T x = b)) := by
  by_cases hinj : Function.Injective T
  · left
    have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
    refine ⟨fun b => ?_, fun ⟨x, hx0, hTx⟩ => hx0 (hinj (by rw [hTx, map_zero]))⟩
    obtain ⟨x, hx⟩ := hsurj b
    exact ⟨x, hx, fun y hy => hinj (hy.trans hx.symm)⟩
  · right
    have hker : LinearMap.ker T ≠ ⊥ := by
      intro hbot
      exact hinj (LinearMap.ker_eq_bot.mp hbot)
    obtain ⟨x, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    refine ⟨⟨x, hx0, LinearMap.mem_ker.mp hxker⟩, fun hall => ?_⟩
    obtain ⟨_, _, huniq⟩ := hall 0
    have h1 := huniq x (LinearMap.mem_ker.mp hxker)
    have h2 := huniq 0 (map_zero T)
    exact hx0 (h1.trans h2.symm)

end FiniteDimInner

section RealMatrix

open Matrix

variable {m n : ℕ}

private def matrixToEuclidean (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
    (A.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)

private lemma matrixToEuclidean_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (matrixToEuclidean A x).ofLp = A *ᵥ x.ofLp := rfl

private lemma inner_euclidean_eq_dotProduct {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪u, v⟫_ℝ = dotProduct u.ofLp v.ofLp := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private lemma adjoint_matrixToEuclidean (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.adjoint (matrixToEuclidean A) = matrixToEuclidean Aᵀ := by
  apply LinearMap.ext
  intro y
  apply ext_inner_right ℝ
  intro x
  rw [LinearMap.adjoint_inner_left, inner_euclidean_eq_dotProduct, inner_euclidean_eq_dotProduct,
    matrixToEuclidean_apply, matrixToEuclidean_apply, dotProduct_mulVec, mulVec_transpose]

/-- `Aᵀ y = 0` if and only if `y` is orthogonal to every vector `A x`. -/
theorem matrix_ker_transpose_iff (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    Aᵀ *ᵥ y = 0 ↔ ∀ x : Fin n → ℝ, dotProduct y (A *ᵥ x) = 0 := by
  have h1 : Aᵀ *ᵥ y = 0 ↔
      LinearMap.adjoint (matrixToEuclidean A) (WithLp.toLp 2 y) = 0 := by
    rw [adjoint_matrixToEuclidean]
    constructor
    · intro h; ext i; exact congr_fun h i
    · intro h; ext i; exact congr_fun (congr_arg WithLp.ofLp h) i
  rw [h1, ← LinearMap.mem_ker, ker_adjoint_eq_orthogonal_range, Submodule.mem_orthogonal]
  constructor
  · intro h x
    have := h (matrixToEuclidean A (WithLp.toLp 2 x)) ⟨WithLp.toLp 2 x, rfl⟩
    rw [inner_euclidean_eq_dotProduct, matrixToEuclidean_apply] at this
    rw [dotProduct_comm]; exact this
  · intro h u hu
    obtain ⟨x, rfl⟩ := hu
    rw [inner_euclidean_eq_dotProduct, matrixToEuclidean_apply, dotProduct_comm]
    exact h x.ofLp

/-- **Fredholm's theorem for real matrices**: `A x = b` has a solution if and only if `b` is
orthogonal to `ker(Aᵀ)` (i.e. `y ⬝ᵥ b = 0` whenever `Aᵀ y = 0`). -/
theorem matrix_fredholm_theorem (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (∃ x : Fin n → ℝ, A *ᵥ x = b) ↔ ∀ y : Fin m → ℝ, Aᵀ *ᵥ y = 0 → dotProduct y b = 0 := by
  have hsol : (∃ x : Fin n → ℝ, A *ᵥ x = b) ↔
      ∃ x : EuclideanSpace ℝ (Fin n), matrixToEuclidean A x = WithLp.toLp 2 b := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨WithLp.toLp 2 x, ?_⟩
      ext i; exact congr_fun hx i
    · rintro ⟨x, hx⟩
      refine ⟨x.ofLp, ?_⟩
      ext i; exact congr_fun (congr_arg WithLp.ofLp hx) i
  rw [hsol, fredholm_theorem_inner]
  constructor
  · intro h y hy
    have hy' : LinearMap.adjoint (matrixToEuclidean A) (WithLp.toLp 2 y) = 0 := by
      rw [adjoint_matrixToEuclidean]; ext i; exact congr_fun hy i
    have := h (WithLp.toLp 2 y) hy'
    rwa [inner_euclidean_eq_dotProduct] at this
  · intro h y hy
    rw [adjoint_matrixToEuclidean] at hy
    have hy' : Aᵀ *ᵥ y.ofLp = 0 := by
      ext i; exact congr_fun (congr_arg WithLp.ofLp hy) i
    rw [inner_euclidean_eq_dotProduct]
    exact h y.ofLp hy'

/-- **Fredholm's alternative for real matrices**: for any `A : Matrix (Fin m) (Fin n) ℝ` and
`b : Fin m → ℝ`, either `A x = b` has a solution or there exists `y` with `Aᵀ y = 0` and
`y ⬝ᵥ b ≠ 0`, and not both. -/
theorem matrix_fredholm_alternative (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ((∃ x : Fin n → ℝ, A *ᵥ x = b) ∧ ¬(∃ y : Fin m → ℝ, Aᵀ *ᵥ y = 0 ∧ dotProduct y b ≠ 0)) ∨
    ((∃ y : Fin m → ℝ, Aᵀ *ᵥ y = 0 ∧ dotProduct y b ≠ 0) ∧ ¬(∃ x : Fin n → ℝ, A *ᵥ x = b)) := by
  rw [matrix_fredholm_theorem]
  by_cases h : ∀ y : Fin m → ℝ, Aᵀ *ᵥ y = 0 → dotProduct y b = 0
  · exact Or.inl ⟨h, fun ⟨y, hy0, hyne⟩ => hyne (h y hy0)⟩
  · push Not at h
    exact Or.inr ⟨h, fun hall => by obtain ⟨y, hy0, hyne⟩ := h; exact hyne (hall y hy0)⟩

/-- **Square Fredholm alternative for real matrices**: for any `n × n` real matrix `A`, either
`A x = b` has a unique solution for every `b`, or `A x = 0` has a nonzero solution, and not
both. -/
theorem matrix_fredholm_alternative_square (A : Matrix (Fin n) (Fin n) ℝ) :
    ((∀ b : Fin n → ℝ, ∃! x : Fin n → ℝ, A *ᵥ x = b) ∧ ¬(∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = 0)) ∨
    ((∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = 0) ∧ ¬(∀ b : Fin n → ℝ, ∃! x : Fin n → ℝ, A *ᵥ x = b)) := by
  have h1 := fredholm_alternative_square (matrixToEuclidean A)
  have heq1 : (∀ b : Fin n → ℝ, ∃! x : Fin n → ℝ, A *ᵥ x = b) ↔
      (∀ b : EuclideanSpace ℝ (Fin n), ∃! x : EuclideanSpace ℝ (Fin n),
        matrixToEuclidean A x = b) := by
    constructor
    · intro h b
      obtain ⟨x, hx, huniq⟩ := h b.ofLp
      refine ⟨WithLp.toLp 2 x, by ext i; exact congr_fun hx i, fun y hy => ?_⟩
      have hy' : y.ofLp = x := huniq y.ofLp (by ext i; exact congr_fun (congr_arg WithLp.ofLp hy) i)
      ext i; exact congr_fun hy' i
    · intro h b
      obtain ⟨x, hx, huniq⟩ := h (WithLp.toLp 2 b)
      refine ⟨x.ofLp, by ext i; exact congr_fun (congr_arg WithLp.ofLp hx) i, fun y hy => ?_⟩
      have hy' : WithLp.toLp 2 y = x := huniq (WithLp.toLp 2 y) (by ext i; exact congr_fun hy i)
      ext i; exact congr_fun (congr_arg WithLp.ofLp hy') i
  have heq2 : (∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = 0) ↔
      (∃ x : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧ matrixToEuclidean A x = 0) := by
    constructor
    · rintro ⟨x, hx0, hAx⟩
      refine ⟨WithLp.toLp 2 x, fun h => hx0 (by ext i; exact congr_fun (congr_arg WithLp.ofLp h) i),
        by ext i; exact congr_fun hAx i⟩
    · rintro ⟨x, hx0, hAx⟩
      refine ⟨x.ofLp, fun h => hx0 (by ext i; exact congr_fun h i),
        by ext i; exact congr_fun (congr_arg WithLp.ofLp hAx) i⟩
  rw [heq1, heq2]
  exact h1

end RealMatrix

section HilbertFiniteRank

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The adjoint of a finite-rank bounded operator on a Hilbert space has finite rank. -/
private lemma finiteDimensional_range_adjoint (K : H →L[𝕜] H)
    [hK : FiniteDimensional 𝕜 (LinearMap.range K.toLinearMap)] :
    FiniteDimensional 𝕜 (LinearMap.range (ContinuousLinearMap.adjoint K).toLinearMap) := by
  let R : Submodule 𝕜 H := LinearMap.range K.toLinearMap
  have : CompleteSpace R := (R.isComplete_of_finiteDimensional).completeSpace_coe
  have hsub : LinearMap.range (ContinuousLinearMap.adjoint K).toLinearMap ≤
      LinearMap.range ((ContinuousLinearMap.adjoint K).toLinearMap.comp R.subtype) := by
    rintro _ ⟨z, rfl⟩
    have hdec := Submodule.starProjection_add_starProjection_orthogonal (K := R) z
    have horth : (ContinuousLinearMap.adjoint K) (Rᗮ.starProjection z) = 0 := by
      apply ext_inner_right 𝕜
      intro x
      rw [inner_zero_left, ContinuousLinearMap.adjoint_inner_left]
      have hmem : Rᗮ.starProjection z ∈ Rᗮ := Submodule.starProjection_apply_mem Rᗮ z
      have h1 := (Submodule.mem_orthogonal R _).mp hmem (K x) ⟨x, rfl⟩
      rw [← inner_conj_symm, h1, map_zero]
    refine ⟨⟨R.starProjection z, Submodule.starProjection_apply_mem R z⟩, ?_⟩
    change (ContinuousLinearMap.adjoint K) (R.starProjection z) =
      (ContinuousLinearMap.adjoint K) z
    have hsum : (ContinuousLinearMap.adjoint K) (R.starProjection z + Rᗮ.starProjection z) =
        (ContinuousLinearMap.adjoint K) z := by
      rw [hdec]
    rw [map_add, horth, add_zero] at hsum
    exact hsum
  exact Submodule.finiteDimensional_of_le hsub

/-- On `W = range K ⊔ range K*`, the restriction of `1 - K` is a finite-dimensional endomorphism
whose adjoint is the restriction of `1 - K*`, while both act as the identity on `Wᗮ`. -/
private lemma finiteRank_decomp (K : H →L[𝕜] H)
    [hK : FiniteDimensional 𝕜 (LinearMap.range K.toLinearMap)] :
    let W : Submodule 𝕜 H :=
      LinearMap.range K.toLinearMap ⊔
        LinearMap.range (ContinuousLinearMap.adjoint K).toLinearMap
    FiniteDimensional 𝕜 W ∧
    (∀ w ∈ W, (1 - K) w ∈ W) ∧
    (∀ w ∈ W, (1 - ContinuousLinearMap.adjoint K) w ∈ W) ∧
    (∀ z ∈ Wᗮ, (1 - K) z = z) ∧
    (∀ z ∈ Wᗮ, (1 - ContinuousLinearMap.adjoint K) z = z) := by
  have : FiniteDimensional 𝕜 (LinearMap.range (ContinuousLinearMap.adjoint K).toLinearMap) :=
    finiteDimensional_range_adjoint K
  intro W
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hKw : K w ∈ W := Submodule.mem_sup_left ⟨w, rfl⟩
    exact W.sub_mem hw hKw
  · intro w hw
    have hKw : ContinuousLinearMap.adjoint K w ∈ W := Submodule.mem_sup_right ⟨w, rfl⟩
    exact W.sub_mem hw hKw
  · intro z hz
    have hKz : K z = 0 := by
      apply ext_inner_left 𝕜
      intro x
      rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
      have hmem : ContinuousLinearMap.adjoint K x ∈ W := Submodule.mem_sup_right ⟨x, rfl⟩
      exact (Submodule.mem_orthogonal W z).mp hz _ hmem
    simp [hKz]
  · intro z hz
    have hKz : ContinuousLinearMap.adjoint K z = 0 := by
      apply ext_inner_left 𝕜
      intro x
      rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right]
      have hmem : K x ∈ W := Submodule.mem_sup_left ⟨x, rfl⟩
      exact (Submodule.mem_orthogonal W z).mp hz _ hmem
    simp [hKz]

/-- **Fredholm's theorem for `I - K` (finite-rank `K` on any Hilbert space `H`)**:
`range(1 - K) = (ker(1 - K*))ᗮ`. -/
theorem fredholm_finiteRank_range (K : H →L[𝕜] H)
    [hK : FiniteDimensional 𝕜 (LinearMap.range K.toLinearMap)] :
    LinearMap.range (1 - K).toLinearMap =
      (LinearMap.ker (1 - ContinuousLinearMap.adjoint K).toLinearMap)ᗮ := by
  obtain ⟨hWfin, hTW, hTadjW, hTorth, hTadjOrth⟩ := finiteRank_decomp K
  set W : Submodule 𝕜 H :=
    LinearMap.range K.toLinearMap ⊔
      LinearMap.range (ContinuousLinearMap.adjoint K).toLinearMap
  have : FiniteDimensional 𝕜 W := hWfin
  have : CompleteSpace W := (W.isComplete_of_finiteDimensional).completeSpace_coe
  let Tw : W →ₗ[𝕜] W := (1 - K).toLinearMap.restrict hTW
  have hTw_adj : LinearMap.adjoint Tw =
      (1 - ContinuousLinearMap.adjoint K).toLinearMap.restrict hTadjW := by
    apply LinearMap.ext
    intro y
    apply ext_inner_right 𝕜
    intro x
    rw [LinearMap.adjoint_inner_left]
    change ⟪(y : H), (1 - K) (x : H)⟫_𝕜 = ⟪(1 - ContinuousLinearMap.adjoint K) (y : H), (x : H)⟫_𝕜
    rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, ContinuousLinearMap.adjoint_one]
  ext b
  constructor
  · rintro ⟨x, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    have hy' : (1 - ContinuousLinearMap.adjoint K) y = 0 := hy
    change ⟪y, (1 - K) x⟫_𝕜 = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, ContinuousLinearMap.adjoint_one]
    change ⟪(1 - ContinuousLinearMap.adjoint K) y, x⟫_𝕜 = 0
    rw [hy', inner_zero_left]
  · intro hb
    rw [Submodule.mem_orthogonal] at hb
    let bw : W := ⟨W.starProjection b, Submodule.starProjection_apply_mem W b⟩
    let borth : H := Wᗮ.starProjection b
    have hb_dec : (bw : H) + borth = b :=
      Submodule.starProjection_add_starProjection_orthogonal (K := W) b
    have hbw_orth : bw ∈ (LinearMap.ker (LinearMap.adjoint Tw))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [LinearMap.mem_ker, hTw_adj] at hy
      have hy0 : (1 - ContinuousLinearMap.adjoint K) (y : H) = 0 :=
        congr_arg Subtype.val hy
      have hyb : ⟪(y : H), b⟫_𝕜 = 0 := hb (y : H) hy0
      have hyborth : ⟪(y : H), borth⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal W borth).mp (Submodule.starProjection_apply_mem Wᗮ b) (y : H) y.2
      change ⟪(y : H), (bw : H)⟫_𝕜 = 0
      have hadd : ⟪(y : H), (bw : H) + borth⟫_𝕜 = 0 := by rw [hb_dec]; exact hyb
      rw [inner_add_right, hyborth, add_zero] at hadd
      exact hadd
    rw [← range_eq_orthogonal_ker_adjoint Tw] at hbw_orth
    obtain ⟨xw, hxw⟩ := hbw_orth
    refine ⟨(xw : H) + borth, ?_⟩
    change (1 - K) ((xw : H) + borth) = b
    rw [map_add, hTorth borth (Submodule.starProjection_apply_mem Wᗮ b)]
    have hxw' : (1 - K) (xw : H) = (bw : H) := congr_arg Subtype.val hxw
    rw [hxw', hb_dec]

/-- **Fredholm solvability criterion for `I - K`** (finite-rank `K` on any Hilbert space `H`):
`(1 - K) x = b` has a solution if and only if `b` is orthogonal to `ker(1 - K*)`. -/
theorem fredholm_finiteRank_solvable_iff (K : H →L[𝕜] H)
    [hK : FiniteDimensional 𝕜 (LinearMap.range K.toLinearMap)] (b : H) :
    (∃ x : H, (1 - K) x = b) ↔
      ∀ y : H, (1 - ContinuousLinearMap.adjoint K) y = 0 → ⟪y, b⟫_𝕜 = 0 := by
  have hmem : (∃ x : H, (1 - K) x = b) ↔ b ∈ LinearMap.range (1 - K).toLinearMap := Iff.rfl
  rw [hmem, fredholm_finiteRank_range K, Submodule.mem_orthogonal]
  simp only [LinearMap.mem_ker]
  rfl

/-- **Dimension equality for `I - K`** (finite-rank `K` on any Hilbert space `H`):
`dim(ker(1 - K)) = dim(ker(1 - K*))`. -/
theorem fredholm_finiteRank_finrank_ker (K : H →L[𝕜] H)
    [hK : FiniteDimensional 𝕜 (LinearMap.range K.toLinearMap)] :
    Module.finrank 𝕜 (LinearMap.ker (1 - K).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.ker (1 - ContinuousLinearMap.adjoint K).toLinearMap) := by
  obtain ⟨hWfin, hTW, hTadjW, hTorth, hTadjOrth⟩ := finiteRank_decomp K
  set W : Submodule 𝕜 H :=
    LinearMap.range K.toLinearMap ⊔
      LinearMap.range (ContinuousLinearMap.adjoint K).toLinearMap
  have : FiniteDimensional 𝕜 W := hWfin
  have : CompleteSpace W := (W.isComplete_of_finiteDimensional).completeSpace_coe
  let Tw : W →ₗ[𝕜] W := (1 - K).toLinearMap.restrict hTW
  let TadjW : W →ₗ[𝕜] W := (1 - ContinuousLinearMap.adjoint K).toLinearMap.restrict hTadjW
  have hTw_adj : LinearMap.adjoint Tw = TadjW := by
    apply LinearMap.ext; intro y; apply ext_inner_right 𝕜; intro x
    rw [LinearMap.adjoint_inner_left]
    change ⟪(y : H), (1 - K) (x : H)⟫_𝕜 = ⟪(1 - ContinuousLinearMap.adjoint K) (y : H), (x : H)⟫_𝕜
    rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, ContinuousLinearMap.adjoint_one]
  -- `ker(1 - K)` is linearly equivalent to `ker(Tw)` since `1 - K` is `id` on `Wᗮ`.
  have hker_sub : ∀ x : H, (1 - K) x = 0 → x ∈ W := by
    intro x hx
    have hdec := Submodule.starProjection_add_starProjection_orthogonal (K := W) x
    have h0 : (1 - K) (W.starProjection x) + Wᗮ.starProjection x = 0 := by
      have : (1 - K) (W.starProjection x + Wᗮ.starProjection x) = 0 := by
        rw [hdec]; exact hx
      rwa [map_add, hTorth _ (Submodule.starProjection_apply_mem Wᗮ x)] at this
    have horth0 : Wᗮ.starProjection x = 0 := by
      have hmemW : (1 - K) (W.starProjection x) ∈ W :=
        hTW _ (Submodule.starProjection_apply_mem W x)
      have hinner := (Submodule.mem_orthogonal W _).mp
        (Submodule.starProjection_apply_mem Wᗮ x) _ hmemW
      have hself : ⟪Wᗮ.starProjection x, Wᗮ.starProjection x⟫_𝕜 = 0 := by
        have h1 : ⟪(1 - K) (W.starProjection x) + Wᗮ.starProjection x,
            Wᗮ.starProjection x⟫_𝕜 = 0 := by rw [h0, inner_zero_left]
        rw [inner_add_left, hinner, zero_add] at h1
        exact h1
      exact inner_self_eq_zero.mp hself
    rw [← hdec, horth0, add_zero]
    exact Submodule.starProjection_apply_mem W x
  have hkerAdj_sub : ∀ x : H, (1 - ContinuousLinearMap.adjoint K) x = 0 → x ∈ W := by
    intro x hx
    have hdec := Submodule.starProjection_add_starProjection_orthogonal (K := W) x
    have h0 : (1 - ContinuousLinearMap.adjoint K) (W.starProjection x) +
        Wᗮ.starProjection x = 0 := by
      have : (1 - ContinuousLinearMap.adjoint K)
          (W.starProjection x + Wᗮ.starProjection x) = 0 := by
        rw [hdec]; exact hx
      rwa [map_add, hTadjOrth _ (Submodule.starProjection_apply_mem Wᗮ x)] at this
    have horth0 : Wᗮ.starProjection x = 0 := by
      have hmemW : (1 - ContinuousLinearMap.adjoint K) (W.starProjection x) ∈ W :=
        hTadjW _ (Submodule.starProjection_apply_mem W x)
      have hinner := (Submodule.mem_orthogonal W _).mp
        (Submodule.starProjection_apply_mem Wᗮ x) _ hmemW
      have hself : ⟪Wᗮ.starProjection x, Wᗮ.starProjection x⟫_𝕜 = 0 := by
        have h1 : ⟪(1 - ContinuousLinearMap.adjoint K) (W.starProjection x) +
            Wᗮ.starProjection x, Wᗮ.starProjection x⟫_𝕜 = 0 := by
          rw [h0, inner_zero_left]
        rw [inner_add_left, hinner, zero_add] at h1
        exact h1
      exact inner_self_eq_zero.mp hself
    rw [← hdec, horth0, add_zero]
    exact Submodule.starProjection_apply_mem W x
  let e₁ : LinearMap.ker Tw ≃ₗ[𝕜] LinearMap.ker (1 - K).toLinearMap :=
    { toFun := fun x => ⟨(x.1 : H), by
        change (1 - K) (x.1 : H) = 0
        exact congr_arg Subtype.val (LinearMap.mem_ker.mp x.2)⟩
      invFun := fun x => ⟨⟨x.1, hker_sub x.1 (LinearMap.mem_ker.mp x.2)⟩, by
        rw [LinearMap.mem_ker]; apply Subtype.ext; exact LinearMap.mem_ker.mp x.2⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  let e₂ : LinearMap.ker TadjW ≃ₗ[𝕜]
      LinearMap.ker (1 - ContinuousLinearMap.adjoint K).toLinearMap :=
    { toFun := fun x => ⟨(x.1 : H), by
        change (1 - ContinuousLinearMap.adjoint K) (x.1 : H) = 0
        exact congr_arg Subtype.val (LinearMap.mem_ker.mp x.2)⟩
      invFun := fun x => ⟨⟨x.1, hkerAdj_sub x.1 (LinearMap.mem_ker.mp x.2)⟩, by
        rw [LinearMap.mem_ker]; apply Subtype.ext; exact LinearMap.mem_ker.mp x.2⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  rw [← e₁.finrank_eq, ← e₂.finrank_eq, ← hTw_adj]
  exact finrank_ker_eq_finrank_ker_adjoint Tw

/-- **Fredholm alternative for `I - K` (finite-rank `K` on any Hilbert space `H`)**:
either `(1 - K) x = b` has a unique solution for every `b : H`, or `(1 - K) x = 0` has a
nonzero solution, and not both. -/
theorem fredholm_finiteRank_alternative (K : H →L[𝕜] H)
    [hK : FiniteDimensional 𝕜 (LinearMap.range K.toLinearMap)] :
    ((∀ b : H, ∃! x : H, (1 - K) x = b) ∧ ¬(∃ x : H, x ≠ 0 ∧ (1 - K) x = 0)) ∨
    ((∃ x : H, x ≠ 0 ∧ (1 - K) x = 0) ∧ ¬(∀ b : H, ∃! x : H, (1 - K) x = b)) := by
  by_cases hker : ∀ x : H, (1 - K) x = 0 → x = 0
  · left
    have hinj : Function.Injective ((1 : H →L[𝕜] H) - K) := by
      intro x₁ x₂ heq
      have h0 : (1 - K) (x₁ - x₂) = 0 := by rw [map_sub, heq, sub_self]
      exact sub_eq_zero.mp (hker (x₁ - x₂) h0)
    have hker_bot : LinearMap.ker (1 - K).toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    have hfin0 : Module.finrank 𝕜 (LinearMap.ker (1 - ContinuousLinearMap.adjoint K).toLinearMap) = 0 := by
      rw [← fredholm_finiteRank_finrank_ker K, hker_bot, finrank_bot]
    have hkerAdj_bot : LinearMap.ker (1 - ContinuousLinearMap.adjoint K).toLinearMap = ⊥ := by
      obtain ⟨hWfin, _, hTadjW, _, hTadjOrth⟩ := finiteRank_decomp K
      set W : Submodule 𝕜 H :=
        LinearMap.range K.toLinearMap ⊔
          LinearMap.range (ContinuousLinearMap.adjoint K).toLinearMap
      have : FiniteDimensional 𝕜 W := hWfin
      have : CompleteSpace W := (W.isComplete_of_finiteDimensional).completeSpace_coe
      have hsub : LinearMap.ker (1 - ContinuousLinearMap.adjoint K).toLinearMap ≤ W := by
        intro x hx
        have hdec := Submodule.starProjection_add_starProjection_orthogonal (K := W) x
        have h0 : (1 - ContinuousLinearMap.adjoint K) (W.starProjection x) +
            Wᗮ.starProjection x = 0 := by
          have : (1 - ContinuousLinearMap.adjoint K)
              (W.starProjection x + Wᗮ.starProjection x) = 0 := by
            rw [hdec]; exact LinearMap.mem_ker.mp hx
          rwa [map_add, hTadjOrth _ (Submodule.starProjection_apply_mem Wᗮ x)] at this
        have horth0 : Wᗮ.starProjection x = 0 := by
          have hmemW : (1 - ContinuousLinearMap.adjoint K) (W.starProjection x) ∈ W :=
            hTadjW _ (Submodule.starProjection_apply_mem W x)
          have hinner := (Submodule.mem_orthogonal W _).mp
            (Submodule.starProjection_apply_mem Wᗮ x) _ hmemW
          have hself : ⟪Wᗮ.starProjection x, Wᗮ.starProjection x⟫_𝕜 = 0 := by
            have h1 : ⟪(1 - ContinuousLinearMap.adjoint K) (W.starProjection x) +
                Wᗮ.starProjection x, Wᗮ.starProjection x⟫_𝕜 = 0 := by
              rw [h0, inner_zero_left]
            rw [inner_add_left, hinner, zero_add] at h1
            exact h1
          exact inner_self_eq_zero.mp hself
        rw [← hdec, horth0, add_zero]
        exact Submodule.starProjection_apply_mem W x
      have : FiniteDimensional 𝕜
          (LinearMap.ker (1 - ContinuousLinearMap.adjoint K).toLinearMap) :=
        Submodule.finiteDimensional_of_le hsub
      exact Submodule.finrank_eq_zero.mp hfin0
    refine ⟨fun b => ?_, fun ⟨x, hx0, hKx⟩ => hx0 (hker x hKx)⟩
    have hex : ∃ x : H, (1 - K) x = b := by
      rw [fredholm_finiteRank_solvable_iff K]
      intro y hy
      have hy0 : y = 0 := by
        have : y ∈ (⊥ : Submodule 𝕜 H) := hkerAdj_bot ▸ (LinearMap.mem_ker.mpr hy)
        simpa using this
      rw [hy0, inner_zero_left]
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, hx, fun y hy => hinj (hy.trans hx.symm)⟩
  · right
    push Not at hker
    obtain ⟨x, hKx, hx0⟩ := hker
    refine ⟨⟨x, hx0, hKx⟩, fun hall => ?_⟩
    obtain ⟨_, _, huniq⟩ := hall 0
    have h1 := huniq x hKx
    have h2 := huniq 0 (map_zero (1 - K))
    exact hx0 (h1.trans h2.symm)

end HilbertFiniteRank

end FredholmTheorem
