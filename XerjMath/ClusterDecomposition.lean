module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Tactic

/-!
# Cluster Decomposition Theorem

This module formalizes the cluster decomposition theorem in Hilbert-space quantum field theory
and statistical mechanics:
1. **Vacuum orthogonal decomposition** (`vacuum_decomp`, `vacuum_proj_norm_le`):
   Any vector `ψ` in a complex Hilbert space `H` with unit vacuum vector `Ω` decomposes
   orthogonally as `ψ = ⟪Ω, ψ⟫_ℂ • Ω + ψ_perp` with `⟪Ω, ψ_perp⟫_ℂ = 0` and `‖ψ_perp‖ ≤ ‖ψ‖`.
2. **Factorization identity** (`cluster_factorization_identity`):
   For any bounded operators `A, B : H →L[ℂ] H` and any linear map `T : H →L[ℂ] H` fixing `Ω`
   and preserving `Ω⊥`,
   `⟪Ω, A (T (B Ω))⟫_ℂ - ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ = ⟪(A.adjoint Ω)_perp, T ((B Ω)_perp)⟫_ℂ`.
3. **Asymptotic cluster decomposition** (`cluster_decomposition_asymptotic`):
   Given a unitary translation representation `U : X → (H ≃ₗᵢ[ℂ] H)` fixing `Ω` whose matrix
   elements `⟪u, U x v⟫_ℂ` on `Ω⊥` decay to `0` along a filter `F` (e.g., Riemann-Lebesgue decay
   from an absolutely continuous spectral measure as `‖x‖ → ∞`), vacuum expectation values
   factorize asymptotically:
   `⟪Ω, A (U x (B ((U x).symm Ω)))⟫_ℂ → ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ`.
4. **Exponential clustering under a mass gap** (`exponential_clustering_mass_gap`):
   If a contraction semigroup `S : ℝ → (H →L[ℂ] H)` fixes `Ω` and satisfies the mass gap
   bound `‖S t v‖ ≤ exp (-m * t) * ‖v‖` on `Ω⊥` for `m > 0`, then
   `|⟪Ω, A (S t (B Ω))⟫_ℂ - ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ| ≤ ‖A‖ * ‖B‖ * Real.exp (-m * t)`.
-/

public section

namespace ClusterDecomposition

open Filter Topology
open scoped InnerProductSpace

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Orthogonal projection of `ψ` onto `Ω⊥`: `ψ - ⟪Ω, ψ⟫_ℂ • Ω`. -/
noncomputable def perpPart (Ω ψ : H) : H :=
  ψ - ⟪Ω, ψ⟫_ℂ • Ω

omit [CompleteSpace H] in
lemma inner_vacuum_perpPart {Ω : H} (hΩ : ‖Ω‖ = 1) (ψ : H) :
    ⟪Ω, perpPart Ω ψ⟫_ℂ = 0 := by
  unfold perpPart
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) Ω, hΩ]
  simp

omit [CompleteSpace H] in
lemma vacuum_decomp (Ω ψ : H) :
    ψ = ⟪Ω, ψ⟫_ℂ • Ω + perpPart Ω ψ := by
  unfold perpPart
  abel

omit [CompleteSpace H] in
lemma perpPart_norm_sq {Ω : H} (hΩ : ‖Ω‖ = 1) (ψ : H) :
    ‖ψ‖ ^ 2 = ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 + ‖perpPart Ω ψ‖ ^ 2 := by
  have horth : ⟪⟪Ω, ψ⟫_ℂ • Ω, perpPart Ω ψ⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_vacuum_perpPart hΩ ψ, mul_zero]
  have h_inner_sq : ∀ x : H, (‖x‖ : ℂ) ^ 2 = ⟪x, x⟫_ℂ := fun x =>
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
  have hsq : (‖ψ‖ ^ 2 : ℂ) = (‖⟪Ω, ψ⟫_ℂ • Ω‖ ^ 2 : ℂ) + (‖perpPart Ω ψ‖ ^ 2 : ℂ) := by
    conv_lhs => rw [vacuum_decomp Ω ψ]
    rw [h_inner_sq (⟪Ω, ψ⟫_ℂ • Ω + perpPart Ω ψ)]
    rw [inner_add_left, inner_add_right, inner_add_right, horth]
    have horth' : ⟪perpPart Ω ψ, ⟪Ω, ψ⟫_ℂ • Ω⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    rw [horth', add_zero, zero_add, ← h_inner_sq, ← h_inner_sq]
  have hsq' : ‖ψ‖ ^ 2 = ‖⟪Ω, ψ⟫_ℂ • Ω‖ ^ 2 + ‖perpPart Ω ψ‖ ^ 2 := by
    exact_mod_cast hsq
  rw [norm_smul, hΩ, mul_one] at hsq'
  exact hsq'

omit [CompleteSpace H] in
lemma perpPart_norm_le {Ω : H} (hΩ : ‖Ω‖ = 1) (ψ : H) :
    ‖perpPart Ω ψ‖ ≤ ‖ψ‖ := by
  have h := perpPart_norm_sq hΩ ψ
  have hle : ‖perpPart Ω ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by linarith [sq_nonneg ‖⟪Ω, ψ⟫_ℂ‖]
  exact le_of_sq_le_sq hle (norm_nonneg ψ)

/-- Core factorization identity for any operator `T : H →L[ℂ] H` fixing `Ω` and preserving `Ω⊥`. -/
theorem cluster_factorization_identity {Ω : H} (hΩ : ‖Ω‖ = 1)
    (A B T : H →L[ℂ] H) (hT : T Ω = Ω)
    (hT_perp : ∀ v : H, ⟪Ω, v⟫_ℂ = 0 → ⟪Ω, T v⟫_ℂ = 0) :
    ⟪Ω, A (T (B Ω))⟫_ℂ - ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ =
      ⟪perpPart Ω (A.adjoint Ω), T (perpPart Ω (B Ω))⟫_ℂ := by
  have hAadj : ⟪Ω, A (T (B Ω))⟫_ℂ = ⟪A.adjoint Ω, T (B Ω)⟫_ℂ := by
    calc ⟪Ω, A (T (B Ω))⟫_ℂ
        = starRingEnd ℂ ⟪A (T (B Ω)), Ω⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪T (B Ω), A.adjoint Ω⟫_ℂ := by
          rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪A.adjoint Ω, T (B Ω)⟫_ℂ := inner_conj_symm _ _
  have hAΩ : ⟪Ω, A Ω⟫_ℂ = starRingEnd ℂ ⟪Ω, A.adjoint Ω⟫_ℂ := by
    calc ⟪Ω, A Ω⟫_ℂ
        = starRingEnd ℂ ⟪A Ω, Ω⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪Ω, A.adjoint Ω⟫_ℂ := by
          rw [ContinuousLinearMap.adjoint_inner_right]
  have h_orth_T : ⟪perpPart Ω (A.adjoint Ω), Ω⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_vacuum_perpPart hΩ _, map_zero]
  have h_orth_right : ⟪⟪Ω, A.adjoint Ω⟫_ℂ • Ω, T (perpPart Ω (B Ω))⟫_ℂ = 0 := by
    rw [inner_smul_left, hT_perp _ (inner_vacuum_perpPart hΩ _), mul_zero]
  rw [hAadj]
  conv_lhs =>
    arg 1
    rw [vacuum_decomp Ω (A.adjoint Ω), vacuum_decomp Ω (B Ω)]
  rw [map_add, map_smul, hT, inner_add_left, inner_add_right, inner_add_right]
  rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) Ω, hΩ]
  rw [inner_smul_right, h_orth_T, mul_zero, h_orth_right, add_zero, zero_add, hAΩ]
  simp

/-- **Cluster Decomposition Theorem (Asymptotic Factorization)**:
Given a unitary translation representation `U : X → (H ≃ₗᵢ[ℂ] H)` fixing the unit vacuum
vector `Ω`, if matrix elements `⟪u, U x v⟫_ℂ` on `Ω⊥` vanish along the filter `F` (e.g., via
Riemann-Lebesgue decay of an absolutely continuous spectral measure as `‖x‖ → ∞`), then for all
bounded observables `A, B : H →L[ℂ] H`,
`⟪Ω, A (U x (B ((U x).symm Ω)))⟫_ℂ → ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ` along `F`. -/
theorem cluster_decomposition_asymptotic {X : Type*} {F : Filter X}
    {Ω : H} (hΩ : ‖Ω‖ = 1)
    (U : X → (H ≃ₗᵢ[ℂ] H))
    (hU_vac : ∀ x : X, U x Ω = Ω)
    (h_decay : ∀ u v : H, ⟪Ω, u⟫_ℂ = 0 → ⟪Ω, v⟫_ℂ = 0 →
      Tendsto (fun x : X => ⟪u, U x v⟫_ℂ) F (𝓝 0))
    (A B : H →L[ℂ] H) :
    Tendsto (fun x : X => ⟪Ω, A (U x (B ((U x).symm Ω)))⟫_ℂ) F
      (𝓝 (⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ)) := by
  have hU_symm_vac : ∀ x : X, (U x).symm Ω = Ω := fun x => by
    apply (U x).injective
    rw [(U x).apply_symm_apply, hU_vac x]
  have h_eq : ∀ x : X, ⟪Ω, A (U x (B ((U x).symm Ω)))⟫_ℂ =
      ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ +
        ⟪perpPart Ω (A.adjoint Ω), U x (perpPart Ω (B Ω))⟫_ℂ := by
    intro x
    rw [hU_symm_vac x]
    have hfac := cluster_factorization_identity hΩ A B (U x).toLinearIsometry.toContinuousLinearMap
      (hU_vac x) (fun v hv => by
        change ⟪Ω, U x v⟫_ℂ = 0
        calc ⟪Ω, U x v⟫_ℂ = ⟪U x Ω, U x v⟫_ℂ := by rw [hU_vac x]
          _ = ⟪Ω, v⟫_ℂ := (U x).inner_map_map Ω v
          _ = 0 := hv)
    change ⟪Ω, A (U x (B Ω))⟫_ℂ - ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ =
      ⟪perpPart Ω (A.adjoint Ω), U x (perpPart Ω (B Ω))⟫_ℂ at hfac
    exact eq_add_of_sub_eq' hfac
  simp_rw [h_eq]
  have h_lim : Tendsto (fun x : X => ⟪perpPart Ω (A.adjoint Ω), U x (perpPart Ω (B Ω))⟫_ℂ) F (𝓝 0) :=
    h_decay _ _ (inner_vacuum_perpPart hΩ _) (inner_vacuum_perpPart hΩ _)
  simpa using tendsto_const_nhds.add h_lim

/-- **Exponential Clustering under a Mass Gap**:
If a contraction semigroup `S : ℝ → (H →L[ℂ] H)` fixes `Ω`, preserves `Ω⊥`, and satisfies the
mass gap bound `‖S t v‖ ≤ Real.exp (-m * t) * ‖v‖` on `Ω⊥` for `m > 0` and `t ≥ 0`, then for all
bounded observables `A, B : H →L[ℂ] H` and all `t ≥ 0`,
`‖⟪Ω, A (S t (B Ω))⟫_ℂ - ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ‖ ≤ ‖A‖ * ‖B‖ * Real.exp (-m * t)`. -/
theorem exponential_clustering_mass_gap {Ω : H} (hΩ : ‖Ω‖ = 1)
    (S : ℝ → (H →L[ℂ] H)) (m : ℝ)
    (hS_vac : ∀ t : ℝ, 0 ≤ t → S t Ω = Ω)
    (hS_perp : ∀ t : ℝ, 0 ≤ t → ∀ v : H, ⟪Ω, v⟫_ℂ = 0 → ⟪Ω, S t v⟫_ℂ = 0)
    (h_gap : ∀ t : ℝ, 0 ≤ t → ∀ v : H, ⟪Ω, v⟫_ℂ = 0 → ‖S t v‖ ≤ Real.exp (-m * t) * ‖v‖)
    (A B : H →L[ℂ] H) (t : ℝ) (ht : 0 ≤ t) :
    ‖⟪Ω, A (S t (B Ω))⟫_ℂ - ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ‖ ≤
      ‖A‖ * ‖B‖ * Real.exp (-m * t) := by
  rw [cluster_factorization_identity hΩ A B (S t) (hS_vac t ht) (hS_perp t ht)]
  have hCS : ‖⟪perpPart Ω (A.adjoint Ω), S t (perpPart Ω (B Ω))⟫_ℂ‖ ≤
      ‖perpPart Ω (A.adjoint Ω)‖ * ‖S t (perpPart Ω (B Ω))‖ :=
    norm_inner_le_norm _ _
  have hu : ‖perpPart Ω (A.adjoint Ω)‖ ≤ ‖A‖ := by
    calc ‖perpPart Ω (A.adjoint Ω)‖
        ≤ ‖A.adjoint Ω‖ := perpPart_norm_le hΩ _
      _ ≤ ‖A.adjoint‖ * ‖Ω‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖A‖ := by rw [hΩ, mul_one, LinearIsometryEquiv.norm_map]
  have hv : ‖perpPart Ω (B Ω)‖ ≤ ‖B‖ := by
    calc ‖perpPart Ω (B Ω)‖
        ≤ ‖B Ω‖ := perpPart_norm_le hΩ _
      _ ≤ ‖B‖ * ‖Ω‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖B‖ := by rw [hΩ, mul_one]
  have hSt : ‖S t (perpPart Ω (B Ω))‖ ≤ Real.exp (-m * t) * ‖B‖ := by
    calc ‖S t (perpPart Ω (B Ω))‖
        ≤ Real.exp (-m * t) * ‖perpPart Ω (B Ω)‖ :=
          h_gap t ht _ (inner_vacuum_perpPart hΩ _)
      _ ≤ Real.exp (-m * t) * ‖B‖ :=
          mul_le_mul_of_nonneg_left hv (Real.exp_nonneg _)
  calc ‖⟪perpPart Ω (A.adjoint Ω), S t (perpPart Ω (B Ω))⟫_ℂ‖
      ≤ ‖perpPart Ω (A.adjoint Ω)‖ * ‖S t (perpPart Ω (B Ω))‖ := hCS
    _ ≤ ‖A‖ * (Real.exp (-m * t) * ‖B‖) :=
        mul_le_mul hu hSt (norm_nonneg _) (norm_nonneg A)
    _ = ‖A‖ * ‖B‖ * Real.exp (-m * t) := by ring

end HilbertSpace

end ClusterDecomposition

end
