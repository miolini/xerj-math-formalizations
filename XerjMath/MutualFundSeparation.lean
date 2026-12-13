/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mutual Fund Separation Theorem (Two-Fund Separation)

This file formalizes Merton's Two-Fund Separation Theorem (Q17082552) in mean-variance
portfolio theory.

## Main Definitions & Results

* `MutualFundSeparation.IsPosDefSymm`: predicate on `S : Matrix (Fin n) (Fin n) ℝ`
  asserting symmetry (`Sᵀ = S`) and positive definiteness (`x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)`).
* `MutualFundSeparation.ones`: the all-ones vector `fun _ : Fin n => (1 : ℝ)`.
* `MutualFundSeparation.frontierPortfolio`: the unique minimum-variance frontier
  portfolio `w*(r)` for target expected return `r`.
* `MutualFundSeparation.frontier_lagrange`: `S *ᵥ w*(r) = α • 1 + β • μ`.
* `MutualFundSeparation.frontier_optimal`: `w*(r)` attains the unique global minimum
  of `w ⬝ᵥ (S *ᵥ w)` subject to `1 ⬝ᵥ w = 1` and `μ ⬝ᵥ w = r`.
* `MutualFundSeparation.two_fund_separation`: for `r₁ ≠ r₂`, every frontier portfolio
  `w*(r)` is the affine combination `(1 - λ) • w*(r₁) + λ • w*(r₂)` with
  `λ = (r - r₁) / (r₂ - r₁)`.
-/

public section

namespace MutualFundSeparation

open scoped Matrix

/-- Symmetric positive-definite covariance matrix on `Fin n → ℝ`. -/
structure IsPosDefSymm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Prop where
  symm : Sᵀ = S
  pos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)

/-- The all-ones vector in `Fin n → ℝ`. -/
def ones (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- Predicate that `w` is a feasible portfolio with target expected return `r`. -/
def IsFeasible {n : ℕ} (μ : Fin n → ℝ) (r : ℝ) (w : Fin n → ℝ) : Prop :=
  ones n ⬝ᵥ w = 1 ∧ μ ⬝ᵥ w = r

/-- Predicate that `w` is a minimum-variance frontier portfolio for target return `r`. -/
def IsMinVar {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (r : ℝ) (w : Fin n → ℝ) : Prop :=
  IsFeasible μ r w ∧ ∀ v : Fin n → ℝ, IsFeasible μ r v → w ⬝ᵥ (S *ᵥ w) ≤ v ⬝ᵥ (S *ᵥ v)

section Helpers

private lemma posDef_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsPosDefSymm S)
    (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact le_of_lt (hS.pos x hx)

private lemma posDef_eq_zero_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsPosDefSymm S)
    (x : Fin n → ℝ) : x ⬝ᵥ (S *ᵥ x) = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact absurd h (ne_of_gt (hS.pos x hx))
  · rintro rfl; simp

private lemma dotProduct_mulVec_symm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsPosDefSymm S) (x y : Fin n → ℝ) :
    x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec]
  conv_lhs => lhs; rw [← hS.symm]
  rw [Matrix.vecMul_transpose, dotProduct_comm]

private lemma mulVec_surjective {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsPosDefSymm S) :
    Function.Surjective (S *ᵥ ·) := by
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := (S *ᵥ ·)
      map_add' := Matrix.mulVec_add S
      map_smul' := fun c x => Matrix.mulVec_smul S c x }
  change Function.Surjective f
  apply LinearMap.surjective_of_injective
  intro x y hxy
  have hsub : S *ᵥ (x - y) = 0 := by
    change f (x - y) = 0
    rw [map_sub, sub_eq_zero]
    exact hxy
  have h0 : (x - y) ⬝ᵥ (S *ᵥ (x - y)) = 0 := by rw [hsub, dotProduct_zero]
  exact sub_eq_zero.mp ((posDef_eq_zero_iff hS (x - y)).1 h0)

private lemma exists_mulVec_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsPosDefSymm S)
    (b : Fin n → ℝ) : ∃ u : Fin n → ℝ, S *ᵥ u = b :=
  mulVec_surjective hS b

noncomputable def invMulVec {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsPosDefSymm S) (b : Fin n → ℝ) : Fin n → ℝ :=
  Classical.choose (exists_mulVec_eq hS b)

lemma mulVec_invMulVec {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsPosDefSymm S) (b : Fin n → ℝ) : S *ᵥ invMulVec hS b = b :=
  Classical.choose_spec (exists_mulVec_eq hS b)

private lemma gram_constants {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsPosDefSymm S)
    {μ : Fin n → ℝ} (hind : ∀ a b : ℝ, a • ones n + b • μ = 0 → a = 0 ∧ b = 0) :
    let u₁ := invMulVec hS (ones n)
    let u₂ := invMulVec hS μ
    let A := ones n ⬝ᵥ u₁
    let B := ones n ⬝ᵥ u₂
    let C := μ ⬝ᵥ u₂
    0 < A ∧ 0 < A * C - B ^ 2 ∧ μ ⬝ᵥ u₁ = B := by
  intro u₁ u₂ A B C
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    dsimp only [u₁] at h0
    have h1 : ones n = 0 := by rw [← mulVec_invMulVec hS (ones n), h0, Matrix.mulVec_zero]
    have := hind 1 0 (by simpa using h1)
    linarith [this.1]
  have hA_pos : 0 < A := by
    have h1 : A = u₁ ⬝ᵥ (S *ᵥ u₁) := by
      rw [dotProduct_comm, mulVec_invMulVec]
    rw [h1]
    exact hS.pos u₁ hu₁_ne
  have hBu : μ ⬝ᵥ u₁ = B := by
    change μ ⬝ᵥ u₁ = ones n ⬝ᵥ u₂
    rw [← mulVec_invMulVec hS μ, ← mulVec_invMulVec hS (ones n)]
    rw [dotProduct_comm (S *ᵥ u₂) u₁, dotProduct_comm (S *ᵥ u₁) u₂]
    exact dotProduct_mulVec_symm hS u₁ u₂
  have hdiff_ne : u₂ - (B / A) • u₁ ≠ 0 := by
    intro h0
    have hmul : S *ᵥ (u₂ - (B / A) • u₁) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, mulVec_invMulVec, mulVec_invMulVec] at hmul
    have hlin : (-(B / A)) • ones n + (1 : ℝ) • μ = 0 := by
      rw [neg_smul, one_smul, add_comm, ← sub_eq_add_neg]
      exact hmul
    have := hind (-(B / A)) 1 hlin
    linarith [this.2]
  have hquad_pos : 0 < (u₂ - (B / A) • u₁) ⬝ᵥ (S *ᵥ (u₂ - (B / A) • u₁)) :=
    hS.pos _ hdiff_ne
  have hquad_eq : (u₂ - (B / A) • u₁) ⬝ᵥ (S *ᵥ (u₂ - (B / A) • u₁)) =
      (A * C - B ^ 2) / A := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, mulVec_invMulVec, mulVec_invMulVec]
    simp only [sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h1 : u₂ ⬝ᵥ μ = C := by rw [dotProduct_comm]
    have h2 : u₁ ⬝ᵥ μ = B := by rw [dotProduct_comm]; exact hBu
    have h3 : u₂ ⬝ᵥ ones n = B := by rw [dotProduct_comm]
    have h4 : u₁ ⬝ᵥ ones n = A := by rw [dotProduct_comm]
    rw [h1, h2, h3, h4]
    field_simp [ne_of_gt hA_pos]
    ring
  have hAC_pos : 0 < A * C - B ^ 2 := by
    rw [hquad_eq, lt_div_iff₀ hA_pos, zero_mul] at hquad_pos
    exact hquad_pos
  exact ⟨hA_pos, hAC_pos, hBu⟩

end Helpers

/-- The unique minimum-variance frontier portfolio `w*(r)` for target expected return `r`,
constructed via the inverse covariance matrix and Lagrange multipliers. -/
noncomputable def frontierPortfolio {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsPosDefSymm S) (μ : Fin n → ℝ) (r : ℝ) : Fin n → ℝ :=
  let u₁ := invMulVec hS (ones n)
  let u₂ := invMulVec hS μ
  let A := ones n ⬝ᵥ u₁
  let B := ones n ⬝ᵥ u₂
  let C := μ ⬝ᵥ u₂
  let Δ := A * C - B ^ 2
  ((C - B * r) / Δ) • u₁ + ((A * r - B) / Δ) • u₂

/-- Lagrange multiplier equation for the frontier portfolio:
`S *ᵥ w*(r) = α • 1 + β • μ`. -/
theorem frontier_lagrange {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsPosDefSymm S) (μ : Fin n → ℝ) (r : ℝ) :
    let u₁ := invMulVec hS (ones n)
    let u₂ := invMulVec hS μ
    let A := ones n ⬝ᵥ u₁
    let B := ones n ⬝ᵥ u₂
    let C := μ ⬝ᵥ u₂
    let Δ := A * C - B ^ 2
    S *ᵥ frontierPortfolio hS μ r =
      ((C - B * r) / Δ) • ones n + ((A * r - B) / Δ) • μ := by
  intro u₁ u₂ A B C Δ
  simp only [frontierPortfolio, Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_invMulVec,
    u₁, u₂, A, B, C, Δ]

/-- Feasibility of the frontier portfolio `w*(r)`: `1 ⬝ᵥ w*(r) = 1` and `μ ⬝ᵥ w*(r) = r`. -/
theorem frontier_feasible {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsPosDefSymm S) {μ : Fin n → ℝ}
    (hind : ∀ a b : ℝ, a • ones n + b • μ = 0 → a = 0 ∧ b = 0) (r : ℝ) :
    IsFeasible μ r (frontierPortfolio hS μ r) := by
  have ⟨_, hΔ_pos, hBu⟩ := gram_constants hS hind
  set u₁ := invMulVec hS (ones n)
  set u₂ := invMulVec hS μ
  set A := ones n ⬝ᵥ u₁
  set B := ones n ⬝ᵥ u₂
  set C := μ ⬝ᵥ u₂
  set Δ := A * C - B ^ 2
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
  constructor
  · change ones n ⬝ᵥ (((C - B * r) / Δ) • u₁ + ((A * r - B) / Δ) • u₂) = 1
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    change ((C - B * r) / Δ) * A + ((A * r - B) / Δ) * B = 1
    field_simp [hΔ_ne]
    ring
  · change μ ⬝ᵥ (((C - B * r) / Δ) • u₁ + ((A * r - B) / Δ) • u₂) = r
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 : μ ⬝ᵥ u₁ = B := hBu
    have h2 : μ ⬝ᵥ u₂ = C := rfl
    rw [h1, h2]
    field_simp [hΔ_ne]
    ring

/-- **Global Optimality and Uniqueness of the Frontier Portfolio** (Q17082552):
`w*(r)` is the unique portfolio minimizing `w ⬝ᵥ (S *ᵥ w)` subject to `1 ⬝ᵥ w = 1` and
`μ ⬝ᵥ w = r`. -/
theorem frontier_optimal {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsPosDefSymm S) {μ : Fin n → ℝ}
    (hind : ∀ a b : ℝ, a • ones n + b • μ = 0 → a = 0 ∧ b = 0) (r : ℝ) :
    IsMinVar S μ r (frontierPortfolio hS μ r) ∧
      ∀ v : Fin n → ℝ, IsMinVar S μ r v → v = frontierPortfolio hS μ r := by
  have hfeas := frontier_feasible hS hind r
  let w := frontierPortfolio hS μ r
  have hdiff_orth : ∀ v : Fin n → ℝ, IsFeasible μ r v →
      (v - w) ⬝ᵥ (S *ᵥ w) = 0 := by
    intro v hv
    rw [frontier_lagrange]
    simp only [sub_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm v (ones n), dotProduct_comm w (ones n),
      dotProduct_comm v μ, dotProduct_comm w μ]
    rw [hv.1, hfeas.1, hv.2, hfeas.2]
    ring
  have hquad : ∀ v : Fin n → ℝ, IsFeasible μ r v →
      v ⬝ᵥ (S *ᵥ v) = w ⬝ᵥ (S *ᵥ w) + (v - w) ⬝ᵥ (S *ᵥ (v - w)) := by
    intro v hv
    have hv_eq : v = w + (v - w) := by ext i; simp
    conv_lhs => rw [hv_eq]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    have h1 : (v - w) ⬝ᵥ (S *ᵥ w) = 0 := hdiff_orth v hv
    have h2 : w ⬝ᵥ (S *ᵥ (v - w)) = 0 := by
      rw [dotProduct_mulVec_symm hS]
      exact h1
    rw [h1, h2]
    ring
  have hmin : IsMinVar S μ r w := by
    refine ⟨hfeas, fun v hv => ?_⟩
    rw [hquad v hv]
    linarith [posDef_nonneg hS (v - w)]
  refine ⟨hmin, fun v hv => ?_⟩
  have hle1 : v ⬝ᵥ (S *ᵥ v) ≤ w ⬝ᵥ (S *ᵥ w) := hv.2 w hfeas
  have hle2 : w ⬝ᵥ (S *ᵥ w) ≤ v ⬝ᵥ (S *ᵥ v) := hmin.2 v hv.1
  have heq : v ⬝ᵥ (S *ᵥ v) = w ⬝ᵥ (S *ᵥ w) := le_antisymm hle1 hle2
  rw [hquad v hv.1] at heq
  have h0 : (v - w) ⬝ᵥ (S *ᵥ (v - w)) = 0 := by linarith
  exact sub_eq_zero.mp ((posDef_eq_zero_iff hS (v - w)).1 h0)

/-- **Merton's Two-Fund Separation Theorem** (Q17082552): for any two distinct target
returns `r₁ ≠ r₂`, every frontier portfolio `w*(r)` is the affine combination
`(1 - λ) • w*(r₁) + λ • w*(r₂)` with `λ = (r - r₁) / (r₂ - r₁)`. -/
theorem two_fund_separation {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsPosDefSymm S) {μ : Fin n → ℝ}
    (hind : ∀ a b : ℝ, a • ones n + b • μ = 0 → a = 0 ∧ b = 0)
    {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) (r : ℝ) :
    let lam := (r - r₁) / (r₂ - r₁)
    frontierPortfolio hS μ r =
      (1 - lam) • frontierPortfolio hS μ r₁ + lam • frontierPortfolio hS μ r₂ := by
  intro lam
  have ⟨_, hΔ_pos, _⟩ := gram_constants hS hind
  have hΔ_ne : ones n ⬝ᵥ invMulVec hS (ones n) * (μ ⬝ᵥ invMulVec hS μ) -
      (ones n ⬝ᵥ invMulVec hS μ) ^ 2 ≠ 0 := ne_of_gt hΔ_pos
  have hsub_ne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.symm
  ext i
  simp only [frontierPortfolio, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam]
  field_simp [hΔ_ne, hsub_ne]
  ring

/-- **Two-Fund Separation for Arbitrary Minimum-Variance Portfolios** (Q17082552):
if `w₁, w₂, w` are any minimum-variance portfolios for target returns `r₁, r₂, r`
with `r₁ ≠ r₂`, then `w = (1 - λ) • w₁ + λ • w₂` with `λ = (r - r₁) / (r₂ - r₁)`. -/
theorem two_fund_separation_of_isMinVar {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsPosDefSymm S) {μ : Fin n → ℝ}
    (hind : ∀ a b : ℝ, a • ones n + b • μ = 0 → a = 0 ∧ b = 0)
    {r₁ r₂ r : ℝ} (hr : r₁ ≠ r₂) {w₁ w₂ w : Fin n → ℝ}
    (hw₁ : IsMinVar S μ r₁ w₁) (hw₂ : IsMinVar S μ r₂ w₂) (hw : IsMinVar S μ r w) :
    let lam := (r - r₁) / (r₂ - r₁)
    w = (1 - lam) • w₁ + lam • w₂ := by
  rw [(frontier_optimal hS hind r₁).2 w₁ hw₁]
  rw [(frontier_optimal hS hind r₂).2 w₂ hw₂]
  rw [(frontier_optimal hS hind r).2 w hw]
  exact two_fund_separation hS hind hr r

end MutualFundSeparation
