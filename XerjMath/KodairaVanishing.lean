module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-!
# Kodaira Vanishing Theorem via the Bochner-Kodaira-Nakano Identity

This file formalizes the Hilbert-space Hodge theory argument for the Kodaira
vanishing theorem:

- `DolbeaultBKN`: a Dolbeault complex `E₀ --dbarPrev--> E₁ --dbar--> E₂` of
  complex inner product spaces with formal adjoints `dbarPrevAdj`, `dbarAdj`,
  connection `nabla`, and curvature operator `K` satisfying the
  Bochner-Kodaira-Nakano identity
  `‖dbar α‖² + ‖dbarPrevAdj α‖² = ‖nabla α‖² + Re ⟨K α, α⟩`
  and strict positivity `Re ⟨K α, α⟩ ≥ c ‖α‖²` (`c > 0`).
- `laplacian_coercive`: `c ‖α‖² ≤ Re ⟨Δ α, α⟩`.
- `harmonic_eq_zero`: every harmonic form (`Δ α = 0`, or `dbar α = 0 ∧ dbarPrevAdj α = 0`) vanishes.
- `laplacian_surjective`: when `E₁` is complete, `Δ` is surjective (Hodge decomposition).
- `dolbeault_cohomology_vanishing` and `dolbeault_cohomology_subsingleton`:
  `ker dbar = range dbarPrev`, so the Dolbeault cohomology vanishes.
-/

namespace KodairaVanishing

/-- Data of a Dolbeault complex satisfying the Bochner-Kodaira-Nakano identity
with strictly positive curvature lower bound `c > 0`. -/
structure DolbeaultBKN (E₀ E₁ E₂ Ecov : Type*)
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup Ecov] [InnerProductSpace ℂ Ecov] where
  /-- Previous Dolbeault differential `∂̄ : E₀ → E₁`. -/
  dbarPrev : E₀ →L[ℂ] E₁
  /-- Formal adjoint `∂̄* : E₁ → E₀` of `dbarPrev`. -/
  dbarPrevAdj : E₁ →L[ℂ] E₀
  /-- Dolbeault differential `∂̄ : E₁ → E₂`. -/
  dbar : E₁ →L[ℂ] E₂
  /-- Formal adjoint `∂̄* : E₂ → E₁` of `dbar`. -/
  dbarAdj : E₂ →L[ℂ] E₁
  /-- Covariant derivative `∇ : E₁ → Ecov`. -/
  nabla : E₁ →L[ℂ] Ecov
  /-- Curvature operator `K : E₁ → E₁`. -/
  K : E₁ →L[ℂ] E₁
  /-- Adjoint relation for `dbarPrev` and `dbarPrevAdj`. -/
  dbarPrev_adj : ∀ (γ : E₀) (α : E₁), inner ℂ (dbarPrev γ) α = inner ℂ γ (dbarPrevAdj α)
  /-- Adjoint relation for `dbar` and `dbarAdj`. -/
  dbar_adj : ∀ (α : E₁) (β : E₂), inner ℂ (dbar α) β = inner ℂ α (dbarAdj β)
  /-- Complex condition `∂̄ ∘ ∂̄ = 0`. -/
  dbar_comp_dbarPrev : dbar.comp dbarPrev = 0
  /-- Bochner-Kodaira-Nakano identity:
  `‖∂̄ α‖² + ‖∂̄* α‖² = ‖∇ α‖² + Re ⟨K α, α⟩`. -/
  bkn_identity : ∀ α : E₁,
    ‖dbar α‖ ^ 2 + ‖dbarPrevAdj α‖ ^ 2 = ‖nabla α‖ ^ 2 + RCLike.re (inner ℂ (K α) α)
  /-- Strict positivity constant `c > 0` for the curvature term. -/
  c : ℝ
  c_pos : 0 < c
  /-- Curvature lower bound `c ‖α‖² ≤ Re ⟨K α, α⟩`. -/
  curvature_pos : ∀ α : E₁, c * ‖α‖ ^ 2 ≤ RCLike.re (inner ℂ (K α) α)

namespace DolbeaultBKN

variable {E₀ E₁ E₂ Ecov : Type*}
  [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
  [NormedAddCommGroup Ecov] [InnerProductSpace ℂ Ecov]

/-- The Dolbeault Laplacian `Δ = ∂̄* ∂̄ + ∂̄ ∂̄*` on `E₁`. -/
def laplacian (D : DolbeaultBKN E₀ E₁ E₂ Ecov) : E₁ →L[ℂ] E₁ :=
  D.dbarAdj.comp D.dbar + D.dbarPrev.comp D.dbarPrevAdj

theorem laplacian_apply (D : DolbeaultBKN E₀ E₁ E₂ Ecov) (α : E₁) :
    D.laplacian α = D.dbarAdj (D.dbar α) + D.dbarPrev (D.dbarPrevAdj α) :=
  rfl

theorem laplacian_inner_eq (D : DolbeaultBKN E₀ E₁ E₂ Ecov) (α β : E₁) :
    inner ℂ (D.laplacian α) β =
      inner ℂ (D.dbar α) (D.dbar β) + inner ℂ (D.dbarPrevAdj α) (D.dbarPrevAdj β) := by
  rw [laplacian_apply, inner_add_left]
  congr 1
  · rw [← inner_conj_symm (D.dbarAdj (D.dbar α)) β, ← D.dbar_adj β (D.dbar α), inner_conj_symm]
  · exact D.dbarPrev_adj (D.dbarPrevAdj α) β

theorem laplacian_selfAdjoint (D : DolbeaultBKN E₀ E₁ E₂ Ecov) (α β : E₁) :
    inner ℂ (D.laplacian α) β = inner ℂ α (D.laplacian β) := by
  rw [D.laplacian_inner_eq, ← inner_conj_symm α (D.laplacian β), D.laplacian_inner_eq,
    map_add, inner_conj_symm, inner_conj_symm]

theorem laplacian_inner_self (D : DolbeaultBKN E₀ E₁ E₂ Ecov) (α : E₁) :
    RCLike.re (inner ℂ (D.laplacian α) α) = ‖D.dbar α‖ ^ 2 + ‖D.dbarPrevAdj α‖ ^ 2 := by
  rw [D.laplacian_inner_eq, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq]

theorem laplacian_eq_zero_iff (D : DolbeaultBKN E₀ E₁ E₂ Ecov) (α : E₁) :
    D.laplacian α = 0 ↔ D.dbar α = 0 ∧ D.dbarPrevAdj α = 0 := by
  constructor
  · intro h
    have h0 : RCLike.re (inner ℂ (D.laplacian α) α) = 0 := by
      rw [h, inner_zero_left, map_zero]
    rw [D.laplacian_inner_self] at h0
    have h1 : ‖D.dbar α‖ ^ 2 = 0 := by
      have : 0 ≤ ‖D.dbar α‖ ^ 2 := sq_nonneg _
      have : 0 ≤ ‖D.dbarPrevAdj α‖ ^ 2 := sq_nonneg _
      linarith
    have h2 : ‖D.dbarPrevAdj α‖ ^ 2 = 0 := by
      have : 0 ≤ ‖D.dbar α‖ ^ 2 := sq_nonneg _
      have : 0 ≤ ‖D.dbarPrevAdj α‖ ^ 2 := sq_nonneg _
      linarith
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  · rintro ⟨h1, h2⟩
    rw [laplacian_apply, h1, h2, map_zero, map_zero, add_zero]

/-- **Coercivity of the Dolbeault Laplacian**: `c ‖α‖² ≤ Re ⟨Δ α, α⟩`. -/
theorem laplacian_coercive (D : DolbeaultBKN E₀ E₁ E₂ Ecov) (α : E₁) :
    D.c * ‖α‖ ^ 2 ≤ RCLike.re (inner ℂ (D.laplacian α) α) := by
  rw [D.laplacian_inner_self, D.bkn_identity]
  have hnabla : 0 ≤ ‖D.nabla α‖ ^ 2 := sq_nonneg _
  linarith [D.curvature_pos α]

/-- **A priori elliptic estimate**: `c ‖α‖ ≤ ‖Δ α‖`. -/
theorem norm_le_laplacian (D : DolbeaultBKN E₀ E₁ E₂ Ecov) (α : E₁) :
    D.c * ‖α‖ ≤ ‖D.laplacian α‖ := by
  by_cases hα : α = 0
  · subst hα; simp
  have hnorm_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have h1 : D.c * ‖α‖ ^ 2 ≤ ‖D.laplacian α‖ * ‖α‖ := by
    calc
      D.c * ‖α‖ ^ 2 ≤ RCLike.re (inner ℂ (D.laplacian α) α) := D.laplacian_coercive α
      _ ≤ ‖inner ℂ (D.laplacian α) α‖ := RCLike.re_le_norm _
      _ ≤ ‖D.laplacian α‖ * ‖α‖ := norm_inner_le_norm _ _
  have h2 : (D.c * ‖α‖) * ‖α‖ ≤ ‖D.laplacian α‖ * ‖α‖ := by
    simpa [sq, mul_assoc] using h1
  exact le_of_mul_le_mul_right h2 hnorm_pos

/-- **Harmonic vanishing**: every harmonic form (`Δ α = 0`) is zero. -/
theorem harmonic_eq_zero (D : DolbeaultBKN E₀ E₁ E₂ Ecov) {α : E₁}
    (h : D.laplacian α = 0) : α = 0 := by
  have hle : D.c * ‖α‖ ≤ 0 := by
    calc
      D.c * ‖α‖ ≤ ‖D.laplacian α‖ := D.norm_le_laplacian α
      _ = 0 := by rw [h, norm_zero]
  have hnorm : ‖α‖ ≤ 0 := nonpos_of_mul_nonpos_right hle D.c_pos
  exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg α))

theorem dbar_dbarPrevAdj_eq_zero (D : DolbeaultBKN E₀ E₁ E₂ Ecov) {α : E₁}
    (h1 : D.dbar α = 0) (h2 : D.dbarPrevAdj α = 0) : α = 0 :=
  D.harmonic_eq_zero ((D.laplacian_eq_zero_iff α).mpr ⟨h1, h2⟩)

theorem laplacian_injective (D : DolbeaultBKN E₀ E₁ E₂ Ecov) :
    Function.Injective D.laplacian := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  exact D.harmonic_eq_zero hα

section CompleteHodge

variable [CompleteSpace E₁]

theorem isClosed_range_laplacian (D : DolbeaultBKN E₀ E₁ E₂ Ecov) :
    IsClosed (LinearMap.range D.laplacian.toLinearMap : Set E₁) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hy
  choose x hx using hu
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc_pos := D.c_pos
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (D.c * ε) (mul_pos hc_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdiff : D.c * ‖x m - x n‖ ≤ ‖u m - u n‖ := by
      have := D.norm_le_laplacian (x m - x n)
      rwa [map_sub, show D.laplacian (x m) = u m from hx m,
        show D.laplacian (x n) = u n from hx n] at this
    have hlt : ‖u m - u n‖ < D.c * ε := by
      simpa [dist_eq_norm] using hN m hm n hn
    have hmul : D.c * dist (x m) (x n) < D.c * ε := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt hdiff hlt
    exact lt_of_mul_lt_mul_left hmul hc_pos.le
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : Filter.Tendsto u Filter.atTop (nhds (D.laplacian x₀)) := by
    have hcont := D.laplacian.continuous.tendsto x₀
    have heq : (fun n => D.laplacian (x n)) = u := funext hx
    exact heq ▸ hcont.comp hx₀
  have hy_eq : D.laplacian x₀ = y := tendsto_nhds_unique hlim hy
  exact ⟨x₀, hy_eq⟩

/-- **Hodge surjectivity**: on a complete space, `Δ` is surjective. -/
theorem laplacian_surjective (D : DolbeaultBKN E₀ E₁ E₂ Ecov) :
    Function.Surjective D.laplacian := by
  intro y
  let R : Submodule ℂ E₁ := LinearMap.range D.laplacian.toLinearMap
  have hclosed : IsClosed (R : Set E₁) := D.isClosed_range_laplacian
  have horth_bot : Rᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_orthogonal] at hz
    have hinner : inner ℂ (D.laplacian z) z = 0 := hz (D.laplacian z) ⟨z, rfl⟩
    have hc : D.c * ‖z‖ ^ 2 ≤ 0 := by
      calc
        D.c * ‖z‖ ^ 2 ≤ RCLike.re (inner ℂ (D.laplacian z) z) := D.laplacian_coercive z
        _ = 0 := by rw [hinner, map_zero]
    have hnorm : ‖z‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hc D.c_pos
    have hz0 : z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _)))
    simp [hz0]
  have : CompleteSpace R := hclosed.completeSpace_coe
  have htop : R = ⊤ := by
    calc
      R = Rᗮᗮ := R.orthogonal_orthogonal.symm
      _ = (⊥ : Submodule ℂ E₁)ᗮ := by rw [horth_bot]
      _ = ⊤ := Submodule.bot_orthogonal_eq_top
  have hy_mem : y ∈ R := htop ▸ Submodule.mem_top
  exact hy_mem

/-- **Kodaira vanishing theorem**: `ker ∂̄ = range ∂̄Prev`. -/
theorem dolbeault_cohomology_vanishing (D : DolbeaultBKN E₀ E₁ E₂ Ecov) :
    LinearMap.ker D.dbar.toLinearMap = LinearMap.range D.dbarPrev.toLinearMap := by
  apply le_antisymm
  · intro α hα
    rw [LinearMap.mem_ker] at hα
    obtain ⟨u, hu⟩ := D.laplacian_surjective α
    have hdbar_u : D.dbar (D.dbarAdj (D.dbar u)) = 0 := by
      have hcomp : D.dbar (D.dbarPrev (D.dbarPrevAdj u)) = 0 :=
        congrArg (fun f : E₀ →L[ℂ] E₂ => f (D.dbarPrevAdj u)) D.dbar_comp_dbarPrev
      have h0 : D.dbar (D.laplacian u) = 0 := by simpa [hu] using hα
      rw [laplacian_apply, map_add, hcomp, add_zero] at h0
      exact h0
    have hadj_u : D.dbarAdj (D.dbar u) = 0 := by
      have hinner : inner ℂ (D.dbarAdj (D.dbar u)) (D.dbarAdj (D.dbar u)) = 0 := by
        rw [← D.dbar_adj (D.dbarAdj (D.dbar u)) (D.dbar u), hdbar_u, inner_zero_left]
      exact inner_self_eq_zero.mp hinner
    refine ⟨D.dbarPrevAdj u, ?_⟩
    calc
      D.dbarPrev (D.dbarPrevAdj u) =
          D.dbarAdj (D.dbar u) + D.dbarPrev (D.dbarPrevAdj u) := by rw [hadj_u, zero_add]
      _ = D.laplacian u := rfl
      _ = α := hu
  · rintro _ ⟨γ, rfl⟩
    rw [LinearMap.mem_ker]
    exact congrArg (fun f : E₀ →L[ℂ] E₂ => f γ) D.dbar_comp_dbarPrev

/-- **Dolbeault cohomology vanishing (quotient form)**:
`ker ∂̄ / (range ∂̄Prev ∩ ker ∂̄)` is a subsingleton. -/
theorem dolbeault_cohomology_subsingleton (D : DolbeaultBKN E₀ E₁ E₂ Ecov) :
    Subsingleton (↥(LinearMap.ker D.dbar.toLinearMap) ⧸
      (LinearMap.range D.dbarPrev.toLinearMap).comap
        (LinearMap.ker D.dbar.toLinearMap).subtype) := by
  have htop : (LinearMap.range D.dbarPrev.toLinearMap).comap
      (LinearMap.ker D.dbar.toLinearMap).subtype = ⊤ := by
    rw [eq_top_iff]
    intro ⟨α, hα⟩ _
    rw [Submodule.mem_comap, Submodule.coe_subtype, ← D.dolbeault_cohomology_vanishing]
    exact hα
  rw [htop]
  exact Submodule.Quotient.subsingleton_iff.mpr rfl

end CompleteHodge

end DolbeaultBKN

end KodairaVanishing
