module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Basic

/-!
# Kinoshita-Lee-Nauenberg (KLN) Theorem (Unitary Inclusive Cancellation)

Formalization of the finite-dimensional unitary/algebraic core of the
Kinoshita-Lee-Nauenberg theorem:
1. **Inclusive unitarity sum rule**: For any unitary matrix `S ∈ U(n)` and any
   degenerate subspace `D : Finset n`, `∑ a ∈ D, ∑ b, ‖S b a‖² = |D|`.
2. **Trace formula & basis invariance**: The degenerate-block inclusive rate
   `∑ a ∈ D, ∑ b ∈ D, ‖S b a‖²` equals `Re(Tr(P_D Sᴴ P_D S))`, and is invariant
   under arbitrary unitary rotations `S ↦ U S V` preserving `D` (`U P_D = P_D U`,
   `V P_D = P_D V`).
3. **Lee-Nauenberg second-order cancellation**: In the perturbative expansion
   `S = I + g T₁ + g² T₂` satisfying unitarity to `O(g²)` (`T₁ᴴ + T₁ = 0` and
   `T₂ᴴ + T₂ + T₁ᴴ T₁ = 0`), the `O(g²)` coefficient of the inclusive degenerate
   rate `∑ a ∈ D, ∑ b ∈ D, ‖S b a‖²` cancels all degenerate intermediate/final-state
   terms `b ∈ D` (which carry singular `1 / ΔE` energy denominators), leaving
   only the non-degenerate sum `- ∑ a ∈ D, ∑ k ∉ D, ‖T₁ k a‖²`.
-/

@[expose] public section

namespace KLNTheorem

open Matrix

section UnitarySumRule

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_sq_eq_star_mul_self (z : ℂ) : (‖z‖ : ℂ) ^ 2 = star z * z := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj]

/-- For any unitary matrix `S ∈ unitaryGroup n ℂ`, each column `a` satisfies
`∑ b, ‖S b a‖² = 1`. -/
lemma unitary_col_norm_sq_sum (S : unitaryGroup n ℂ) (a : n) :
    ∑ b : n, ‖(S : Matrix n n ℂ) b a‖ ^ 2 = 1 := by
  have hU : (S : Matrix n n ℂ)ᴴ * (S : Matrix n n ℂ) = 1 :=
    mem_unitaryGroup_iff'.mp S.2
  have h_diag : ((S : Matrix n n ℂ)ᴴ * (S : Matrix n n ℂ)) a a = 1 := by
    rw [hU, one_apply_eq]
  have h_complex : (∑ b : n, (‖(S : Matrix n n ℂ) b a‖ ^ 2 : ℂ)) = 1 := by
    calc (∑ b : n, (‖(S : Matrix n n ℂ) b a‖ ^ 2 : ℂ))
        = ∑ b : n, star ((S : Matrix n n ℂ) b a) * (S : Matrix n n ℂ) b a := by
          refine Finset.sum_congr rfl fun b _ => norm_sq_eq_star_mul_self _
      _ = ((S : Matrix n n ℂ)ᴴ * (S : Matrix n n ℂ)) a a := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = 1 := h_diag
  exact_mod_cast h_complex

/-- **KLN Inclusive Unitarity Sum Rule**: For any unitary matrix `S ∈ unitaryGroup n ℂ`
and any subset `D : Finset n` of degenerate states,
`∑ a ∈ D, ∑ b, ‖S b a‖² = |D|`. -/
theorem inclusive_unitarity_sum_rule (S : unitaryGroup n ℂ) (D : Finset n) :
    ∑ a ∈ D, ∑ b : n, ‖(S : Matrix n n ℂ) b a‖ ^ 2 = (D.card : ℝ) := by
  simp [unitary_col_norm_sq_sum S]

end UnitarySumRule

section BasisInvariance

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Orthogonal projector onto the degenerate subspace `D : Finset n`. -/
def degProj (D : Finset n) : Matrix n n ℂ :=
  Matrix.diagonal fun i => if i ∈ D then 1 else 0

omit [Fintype n] in
lemma degProj_conjTranspose (D : Finset n) : (degProj D)ᴴ = degProj D := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ D <;> simp [degProj, hi]
  · simp [degProj, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]

/-- The degenerate-block inclusive rate `∑ a ∈ D, ∑ b ∈ D, ‖S b a‖²`. -/
noncomputable def inclusiveDegenerateRate (S : Matrix n n ℂ) (D : Finset n) : ℝ :=
  ∑ a ∈ D, ∑ b ∈ D, ‖S b a‖ ^ 2

/-- **Trace Formula**: `(inclusiveDegenerateRate S D : ℂ) = Tr(P_D Sᴴ P_D S)`. -/
theorem inclusiveDegenerateRate_eq_trace (S : Matrix n n ℂ) (D : Finset n) :
    (inclusiveDegenerateRate S D : ℂ) =
      Matrix.trace (degProj D * Sᴴ * degProj D * S) := by
  have h_LHS : (inclusiveDegenerateRate S D : ℂ) =
      ∑ a ∈ D, ∑ b ∈ D, star (S b a) * S b a := by
    simp only [inclusiveDegenerateRate, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact norm_sq_eq_star_mul_self (S b a)
  rw [h_LHS]
  symm
  simp only [Matrix.trace, Matrix.diag, degProj]
  have h_entry : ∀ a : n,
      ((diagonal (fun i => if i ∈ D then (1 : ℂ) else 0) * Sᴴ *
        diagonal (fun i => if i ∈ D then (1 : ℂ) else 0)) * S) a a =
        if a ∈ D then ∑ b ∈ D, star (S b a) * S b a else 0 := by
    intro a
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
    by_cases ha : a ∈ D
    · simp only [ha, ↓reduceIte, one_mul]
      trans ∑ b : n, if b ∈ D then star (S b a) * S b a else 0
      · refine Finset.sum_congr rfl fun b _ => by by_cases hb : b ∈ D <;> simp [hb]
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · simp [ha]
  simp_rw [h_entry]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Basis-Invariance of the Degenerate-Block Inclusive Rate**:
Under arbitrary unitary rotations `S ↦ U * S * V` within `D` (i.e., `U, V ∈ unitaryGroup n ℂ`
commuting with `degProj D`), `inclusiveDegenerateRate (U * S * V) D = inclusiveDegenerateRate S D`. -/
theorem inclusiveDegenerateRate_unitary_invariant
    (S : Matrix n n ℂ) (D : Finset n)
    (U V : unitaryGroup n ℂ)
    (hU : (U : Matrix n n ℂ) * degProj D = degProj D * (U : Matrix n n ℂ))
    (hV : (V : Matrix n n ℂ) * degProj D = degProj D * (V : Matrix n n ℂ)) :
    inclusiveDegenerateRate ((U : Matrix n n ℂ) * S * (V : Matrix n n ℂ)) D =
      inclusiveDegenerateRate S D := by
  rw [← Complex.ofReal_inj]
  rw [inclusiveDegenerateRate_eq_trace, inclusiveDegenerateRate_eq_trace]
  have hU_unit : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
    mem_unitaryGroup_iff'.mp U.2
  have hV_unit : (V : Matrix n n ℂ) * (V : Matrix n n ℂ)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp V.2
  have hV_conj : degProj D * (V : Matrix n n ℂ)ᴴ = (V : Matrix n n ℂ)ᴴ * degProj D := by
    have h := congrArg Matrix.conjTranspose hV
    simpa [Matrix.conjTranspose_mul, degProj_conjTranspose] using h
  calc Matrix.trace (degProj D * ((U : Matrix n n ℂ) * S * (V : Matrix n n ℂ))ᴴ *
          degProj D * ((U : Matrix n n ℂ) * S * (V : Matrix n n ℂ)))
      = Matrix.trace ((degProj D * (V : Matrix n n ℂ)ᴴ) * Sᴴ *
          ((U : Matrix n n ℂ)ᴴ * degProj D * (U : Matrix n n ℂ)) * S * (V : Matrix n n ℂ)) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Matrix.trace (((V : Matrix n n ℂ)ᴴ * degProj D) * Sᴴ *
          (((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * degProj D) * S * (V : Matrix n n ℂ)) := by
        rw [hV_conj]
        have hU' : (U : Matrix n n ℂ)ᴴ * degProj D * (U : Matrix n n ℂ) =
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * degProj D := by
          rw [Matrix.mul_assoc, ← hU, ← Matrix.mul_assoc]
        rw [hU']
    _ = Matrix.trace ((V : Matrix n n ℂ)ᴴ * (degProj D * Sᴴ * degProj D * S) * (V : Matrix n n ℂ)) := by
        rw [hU_unit, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((V : Matrix n n ℂ) * (V : Matrix n n ℂ)ᴴ * (degProj D * Sᴴ * degProj D * S)) := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace (degProj D * Sᴴ * degProj D * S) := by
        rw [hV_unit, Matrix.one_mul]

end BasisInvariance

section LeeNauenbergCancellation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lee-Nauenberg Perturbative Cancellation**:
Consider a perturbative `S`-matrix `S(g) = I + g T₁ + g² T₂` satisfying unitarity
to second order: `T₁ᴴ + T₁ = 0` and `T₂ᴴ + T₂ + T₁ᴴ * T₁ = 0`.
Expanding `∑ a ∈ D, ∑ b ∈ D, ‖(I + g T₁ + g² T₂) b a‖²` in powers of `g : ℝ`:
- the `O(g⁰)` term is `|D|`,
- the `O(g¹)` term vanishes identically (`0`),
- the `O(g²)` term is `∑ a ∈ D, ∑ b ∈ D, ‖T₁ b a‖² + ∑ a ∈ D, (T₂ a a + star (T₂ a a))`,
  where the degenerate-state `b ∈ D` terms (carrying singular `1 / ΔE` denominators)
  cancel identically against `T₂ + T₂ᴴ = -T₁ᴴ T₁`, leaving only the finite
  non-degenerate sum `- ∑ a ∈ D, ∑ k ∉ D, ‖T₁ k a‖²`. -/
theorem lee_nauenberg_second_order_cancellation
    (T₁ T₂ : Matrix n n ℂ) (D : Finset n)
    (h1 : T₁ᴴ + T₁ = 0)
    (h2 : T₂ᴴ + T₂ + T₁ᴴ * T₁ = 0) :
    (∑ a ∈ D, (T₁ a a + star (T₁ a a)) = 0) ∧
    (∑ a ∈ D, ∑ b ∈ D, ‖T₁ b a‖ ^ 2 +
      ∑ a ∈ D, (T₂ a a + star (T₂ a a)).re =
      - ∑ a ∈ D, ∑ k ∈ Finset.univ.filter (· ∉ D), ‖T₁ k a‖ ^ 2) := by
  constructor
  · apply Finset.sum_eq_zero
    intro a _
    have h_entry := congrFun (congrFun h1 a) a
    simpa [Matrix.add_apply, Matrix.conjTranspose_apply, add_comm] using h_entry
  · have h_diag : ∀ a : n, (T₂ a a + star (T₂ a a)) = - ∑ k : n, star (T₁ k a) * T₁ k a := by
      intro a
      have h_entry := congrFun (congrFun h2 a) a
      simp only [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.mul_apply,
        Matrix.zero_apply] at h_entry
      rw [add_comm (star (T₂ a a)) (T₂ a a)] at h_entry
      exact eq_neg_of_add_eq_zero_left h_entry
    have h_sum_re : ∑ a ∈ D, (T₂ a a + star (T₂ a a)).re =
        - ∑ a ∈ D, ∑ k : n, ‖T₁ k a‖ ^ 2 := by
      have h_c : (∑ a ∈ D, (T₂ a a + star (T₂ a a))) =
          - ∑ a ∈ D, ∑ k : n, (‖T₁ k a‖ ^ 2 : ℂ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [h_diag a]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (norm_sq_eq_star_mul_self (T₁ k a)).symm
      have h_re := congrArg Complex.re h_c
      simpa [← Complex.ofReal_pow] using h_re
    rw [h_sum_re]
    have h_split : ∀ a : n, ∑ k : n, ‖T₁ k a‖ ^ 2 =
        ∑ b ∈ D, ‖T₁ b a‖ ^ 2 + ∑ k ∈ Finset.univ.filter (· ∉ D), ‖T₁ k a‖ ^ 2 := by
      intro a
      have := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := (· ∈ D)) (f := fun k => ‖T₁ k a‖ ^ 2)
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at this
      exact this.symm
    have h_sum_split : ∑ a ∈ D, ∑ k : n, ‖T₁ k a‖ ^ 2 =
        ∑ a ∈ D, ∑ b ∈ D, ‖T₁ b a‖ ^ 2 +
          ∑ a ∈ D, ∑ k ∈ Finset.univ.filter (· ∉ D), ‖T₁ k a‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => h_split a
    linarith

end LeeNauenbergCancellation

end KLNTheorem

end
