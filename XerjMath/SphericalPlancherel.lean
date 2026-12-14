/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Plancherel Theorem for Spherical Functions on Finite Gelfand Pairs

This file formalizes the spherical Fourier analysis and Plancherel theorem for a finite Gelfand
pair `(G, H)`:

1. **Zonal spherical functions** (`zonalSpherical`): Given a finite-dimensional unitary
   representation `ρ : G →* (V →ₗᵢ[ℂ] V)` and an `H`-invariant unit vector `v ∈ V^H`,
   `ω(g) = ⟪ρ g v, v⟫_ℂ`.
2. **Orthogonality of zonal spherical functions** (`zonalSpherical_orthogonality`): For
   inequivalent `H`-spherical irreducibles `Vᵢ, Vⱼ`, `∑ g, ωᵢ(g) * star (ωⱼ(g)) = 0`, and
   `∑ g, ωᵢ(g) * star (ωᵢ(g)) = |G| / dim(Vᵢ)`.
3. **Spherical Fourier inversion** (`spherical_fourier_inversion`): For any `H`-bi-invariant
   function `f : G → ℂ`,
   `f(g) = (1 / |G|) * ∑ i, dᵢ * f̂(i) * ωᵢ(g)`, where `f̂(i) = ∑ g, f(g) * star (ωᵢ(g))`.
4. **Spherical Plancherel identity** (`spherical_plancherel`):
   `∑ g, ‖f(g)‖² = (1 / |G|) * ∑ i, dᵢ * ‖f̂(i)‖²`.
-/

public section

namespace SphericalPlancherel

open scoped InnerProductSpace BigOperators

section Representations

variable {G : Type*} [Group G] [Fintype G]

/-- A finite-dimensional unitary representation of `G` on `V` is a group homomorphism into
linear isometries `V →ₗᵢ[ℂ] V`. -/
abbrev UnitaryRep (G V : Type*) [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] :=
  G →* (V →ₗᵢ[ℂ] V)

/-- A subspace `W ≤ V` is `G`-invariant under `ρ` if `ρ g w ∈ W` for all `g : G` and `w ∈ W`. -/
def IsInvariant {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : UnitaryRep G V) (W : Submodule ℂ V) : Prop :=
  ∀ g : G, ∀ w ∈ W, ρ g w ∈ W

/-- A unitary representation `(V, ρ)` is irreducible if `V` is nontrivial and has no proper
nonzero `G`-invariant subspaces. -/
structure IsIrreducible {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : UnitaryRep G V) : Prop where
  nontrivial : Nontrivial V
  minimal : ∀ W : Submodule ℂ V, IsInvariant ρ W → W = ⊥ ∨ W = ⊤

/-- Two unitary representations are unitarily equivalent if there is a `G`-equivariant
linear isometry equivalence between them. -/
def IsEquiv {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (ρ₁ : UnitaryRep G V₁) (ρ₂ : UnitaryRep G V₂) : Prop :=
  ∃ e : V₁ ≃ₗᵢ[ℂ] V₂, ∀ g : G, ∀ v : V₁, e (ρ₁ g v) = ρ₂ g (e v)

/-- The subspace `V^H` of `H`-fixed vectors in `V`. -/
def fixedSubspace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : UnitaryRep G V) (H : Subgroup G) : Submodule ℂ V where
  carrier := {v : V | ∀ h ∈ H, ρ h v = v}
  add_mem' ha hb h hh := by simp [map_add, ha h hh, hb h hh]
  zero_mem' h _ := by simp
  smul_mem' c _ ha h hh := by simp [map_smul, ha h hh]

/-- A finite Gelfand pair `(G, H)`: every irreducible finite-dimensional unitary representation of
`G` has at most a 1-dimensional subspace of `H`-fixed vectors. -/
def IsGelfandPair.{u} (G : Type u) [Group G] [Fintype G] (H : Subgroup G) : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : UnitaryRep G V), IsIrreducible ρ → Module.finrank ℂ (fixedSubspace ρ H) ≤ 1

/-- Zonal spherical function `ω(g) = ⟪ρ g v, v⟫_ℂ` associated to a unitary representation `ρ`
and an `H`-invariant unit vector `v`. -/
noncomputable def zonalSpherical {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : UnitaryRep G V) (v : V) (g : G) : ℂ :=
  ⟪ρ g v, v⟫_ℂ

omit [Fintype G] in
lemma zonalSpherical_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : UnitaryRep G V) {v : V} (hv : ‖v‖ = 1) :
    zonalSpherical ρ v 1 = 1 := by
  simp [zonalSpherical, inner_self_eq_norm_sq_to_K, hv]

omit [Fintype G] in
private lemma rep_mul_inv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : UnitaryRep G V) (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  change (ρ g * ρ g⁻¹) v = v
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

omit [Fintype G] in
private lemma rep_inv_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : UnitaryRep G V) (g : G) (v : V) : ρ g⁻¹ (ρ g v) = v := by
  change (ρ g⁻¹ * ρ g) v = v
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

omit [Fintype G] in
lemma zonalSpherical_biinvariant {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : UnitaryRep G V) {H : Subgroup G} {v : V} (hv : v ∈ fixedSubspace ρ H)
    {h₁ h₂ : G} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) (g : G) :
    zonalSpherical ρ v (h₁ * g * h₂) = zonalSpherical ρ v g := by
  unfold zonalSpherical
  have h1 : ρ h₁⁻¹ v = v := hv h₁⁻¹ (H.inv_mem hh₁)
  have h2 : ρ h₂ v = v := hv h₂ hh₂
  calc ⟪ρ (h₁ * g * h₂) v, v⟫_ℂ
      = ⟪ρ h₁ (ρ g (ρ h₂ v)), v⟫_ℂ := by simp [map_mul]
    _ = ⟪ρ h₁ (ρ g v), v⟫_ℂ := by rw [h2]
    _ = ⟪ρ h₁⁻¹ (ρ h₁ (ρ g v)), ρ h₁⁻¹ v⟫_ℂ := ((ρ h₁⁻¹).inner_map_map _ _).symm
    _ = ⟪ρ g v, v⟫_ℂ := by rw [h1, rep_inv_mul]

omit [Fintype G] in
lemma zonalSpherical_inv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : UnitaryRep G V) (v : V) (g : G) :
    zonalSpherical ρ v g⁻¹ = star (zonalSpherical ρ v g) := by
  unfold zonalSpherical
  calc ⟪ρ g⁻¹ v, v⟫_ℂ
      = ⟪ρ g (ρ g⁻¹ v), ρ g v⟫_ℂ := ((ρ g).inner_map_map _ _).symm
    _ = ⟪v, ρ g v⟫_ℂ := by rw [rep_mul_inv]
    _ = star ⟪ρ g v, v⟫_ℂ := by simp [inner_conj_symm]

omit [Fintype G] in
/-- Orthogonal complement of a `G`-invariant subspace is `G`-invariant. -/
lemma orthogonalComplement_invariant {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : UnitaryRep G V) (W : Submodule ℂ V) (hW : IsInvariant ρ W) :
    IsInvariant ρ Wᗮ := by
  intro g x hx w hw
  have hginv : ρ g⁻¹ w ∈ W := hW g⁻¹ w hw
  calc ⟪w, ρ g x⟫_ℂ
      = ⟪ρ g⁻¹ w, ρ g⁻¹ (ρ g x)⟫_ℂ := ((ρ g⁻¹).inner_map_map _ _).symm
    _ = ⟪ρ g⁻¹ w, x⟫_ℂ := by rw [rep_inv_mul]
    _ = 0 := hx (ρ g⁻¹ w) hginv

end Representations

section SchurOrthogonality

variable {G : Type*} [Group G] [Fintype G]

/-- Averaged intertwiner `T_avg A = ∑ g : G, ρ₂ g ∘ₗ A ∘ₗ ρ₁ g⁻¹`. -/
private noncomputable def avgIntertwiner {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (ρ₁ : UnitaryRep G V₁) (ρ₂ : UnitaryRep G V₂) (A : V₁ →ₗ[ℂ] V₂) : V₁ →ₗ[ℂ] V₂ :=
  ∑ g : G, (ρ₂ g).toLinearMap ∘ₗ A ∘ₗ (ρ₁ g⁻¹).toLinearMap

private lemma avgIntertwiner_comm {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (ρ₁ : UnitaryRep G V₁) (ρ₂ : UnitaryRep G V₂) (A : V₁ →ₗ[ℂ] V₂) (h : G) :
    (ρ₂ h).toLinearMap ∘ₗ avgIntertwiner ρ₁ ρ₂ A =
      avgIntertwiner ρ₁ ρ₂ A ∘ₗ (ρ₁ h).toLinearMap := by
  unfold avgIntertwiner
  ext v
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearIsometry.coe_toLinearMap, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  simp only [Equiv.coe_mulLeft]
  have h1 : ρ₂ h (ρ₂ g (A (ρ₁ g⁻¹ v))) = (ρ₂ h * ρ₂ g) (A (ρ₁ g⁻¹ v)) := rfl
  have h2 : ρ₂ (h * g) (A (ρ₁ (h * g)⁻¹ (ρ₁ h v))) = (ρ₂ h * ρ₂ g) (A (ρ₁ g⁻¹ v)) := by
    rw [map_mul]
    congr 2
    have hr : ρ₁ (h * g)⁻¹ (ρ₁ h v) = (ρ₁ (h * g)⁻¹ * ρ₁ h) v := rfl
    rw [hr, ← map_mul]
    congr 2
    group
  exact h1.trans h2.symm

omit [Fintype G] in
private lemma intertwiner_ker_invariant {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (ρ₁ : UnitaryRep G V₁) (ρ₂ : UnitaryRep G V₂) (T : V₁ →ₗ[ℂ] V₂)
    (hT : ∀ g : G, (ρ₂ g).toLinearMap ∘ₗ T = T ∘ₗ (ρ₁ g).toLinearMap) :
    IsInvariant ρ₁ (LinearMap.ker T) := by
  intro g v hv
  rw [LinearMap.mem_ker] at hv ⊢
  have h := congr_arg (fun f : V₁ →ₗ[ℂ] V₂ => f v) (hT g)
  simpa [hv] using h.symm

omit [Fintype G] in
private lemma intertwiner_range_invariant {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (ρ₁ : UnitaryRep G V₁) (ρ₂ : UnitaryRep G V₂) (T : V₁ →ₗ[ℂ] V₂)
    (hT : ∀ g : G, (ρ₂ g).toLinearMap ∘ₗ T = T ∘ₗ (ρ₁ g).toLinearMap) :
    IsInvariant ρ₂ (LinearMap.range T) := by
  intro g y hy
  rcases hy with ⟨v, rfl⟩
  refine ⟨ρ₁ g v, ?_⟩
  have h := congr_arg (fun f : V₁ →ₗ[ℂ] V₂ => f v) (hT g)
  simpa using h.symm

omit [Fintype G] in
/-- **Schur's lemma (self-intertwiner)**: Any `G`-equivariant linear endomorphism of a
finite-dimensional irreducible unitary representation over `ℂ` is a scalar multiple of `id`. -/
lemma schur_scalar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : UnitaryRep G V) (hρ : IsIrreducible ρ)
    (T : V →ₗ[ℂ] V) (hT : ∀ g : G, (ρ g).toLinearMap ∘ₗ T = T ∘ₗ (ρ g).toLinearMap) :
    ∃ c : ℂ, T = c • LinearMap.id := by
  have : Nontrivial V := hρ.nontrivial
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  refine ⟨c, ?_⟩
  have hcomm : ∀ g : G, (ρ g).toLinearMap ∘ₗ (T - c • LinearMap.id) =
      (T - c • LinearMap.id) ∘ₗ (ρ g).toLinearMap := by
    intro g
    ext v
    have hg := congr_arg (fun f : V →ₗ[ℂ] V => f v) (hT g)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_smul] at hg ⊢
    rw [hg]
  have hker_ne : LinearMap.ker (T - c • LinearMap.id) ≠ ⊥ := by
    rw [ne_eq, Submodule.eq_bot_iff]
    push Not
    obtain ⟨v, hv, hv0⟩ := hc.exists_hasEigenvector
    refine ⟨v, ?_, hv0⟩
    rw [Module.End.mem_genEigenspace_one] at hv
    simp [LinearMap.mem_ker, hv]
  have hker_top : LinearMap.ker (T - c • LinearMap.id) = ⊤ :=
    (hρ.minimal _ (intertwiner_ker_invariant ρ ρ _ hcomm)).resolve_left hker_ne
  ext v
  have hv : (T - c • (LinearMap.id : V →ₗ[ℂ] V)) v = 0 :=
    LinearMap.mem_ker.mp (hker_top ▸ Submodule.mem_top)
  simpa [sub_eq_zero] using hv

omit [Fintype G] in
/-- **Schur's lemma (inequivalent irreducibles)**: Any `G`-equivariant linear map between
unitarily inequivalent finite-dimensional irreducible unitary representations is zero. -/
lemma schur_zero_of_non_equiv {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂]
    (ρ₁ : UnitaryRep G V₁) (ρ₂ : UnitaryRep G V₂)
    (h₁ : IsIrreducible ρ₁) (h₂ : IsIrreducible ρ₂)
    (hne : ¬ IsEquiv ρ₁ ρ₂)
    (T : V₁ →ₗ[ℂ] V₂) (hT : ∀ g : G, (ρ₂ g).toLinearMap ∘ₗ T = T ∘ₗ (ρ₁ g).toLinearMap) :
    T = 0 := by
  by_contra hT0
  have hker : LinearMap.ker T = ⊥ := by
    rcases h₁.minimal (LinearMap.ker T) (intertwiner_ker_invariant ρ₁ ρ₂ T hT) with h | h
    · exact h
    · exfalso; apply hT0; ext v; exact LinearMap.mem_ker.mp (h ▸ Submodule.mem_top)
  have hrange : LinearMap.range T = ⊤ := by
    rcases h₂.minimal (LinearMap.range T) (intertwiner_range_invariant ρ₁ ρ₂ T hT) with h | h
    · exfalso; apply hT0; ext v
      have : T v ∈ (⊥ : Submodule ℂ V₂) := h ▸ LinearMap.mem_range_self T v
      simpa using this
    · exact h
  -- `T.adjoint ∘ₗ T` commutes with `ρ₁`, hence is a positive scalar multiple of `id`
  let Tadj : V₂ →ₗ[ℂ] V₁ := LinearMap.adjoint T
  have hTadj_comm : ∀ g : G, (ρ₁ g).toLinearMap ∘ₗ Tadj = Tadj ∘ₗ (ρ₂ g).toLinearMap := by
    intro g
    ext y
    apply ext_inner_right ℂ
    intro x
    have hg := congr_arg (fun f : V₁ →ₗ[ℂ] V₂ => f (ρ₁ g⁻¹ x)) (hT g)
    have hg' : ρ₂ g (T (ρ₁ g⁻¹ x)) = T x := by
      simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap] at hg
      rw [hg, rep_mul_inv]
    calc ⟪ρ₁ g (Tadj y), x⟫_ℂ
        = ⟪ρ₁ g⁻¹ (ρ₁ g (Tadj y)), ρ₁ g⁻¹ x⟫_ℂ := ((ρ₁ g⁻¹).inner_map_map _ _).symm
      _ = ⟪Tadj y, ρ₁ g⁻¹ x⟫_ℂ := by rw [rep_inv_mul]
      _ = ⟪y, T (ρ₁ g⁻¹ x)⟫_ℂ := by
            dsimp only [Tadj]
            rw [← inner_conj_symm, LinearMap.adjoint_inner_right T (ρ₁ g⁻¹ x) y,
              inner_conj_symm]
      _ = ⟪ρ₂ g y, ρ₂ g (T (ρ₁ g⁻¹ x))⟫_ℂ := ((ρ₂ g).inner_map_map _ _).symm
      _ = ⟪ρ₂ g y, T x⟫_ℂ := by rw [hg']
      _ = ⟪Tadj (ρ₂ g y), x⟫_ℂ := by
            dsimp only [Tadj]
            rw [← inner_conj_symm, ← LinearMap.adjoint_inner_right T x (ρ₂ g y),
              inner_conj_symm]
  obtain ⟨c, hc⟩ := schur_scalar ρ₁ h₁ (Tadj ∘ₗ T) fun g => by
    rw [← LinearMap.comp_assoc, hTadj_comm g, LinearMap.comp_assoc, hT g, ← LinearMap.comp_assoc]
  have : Nontrivial V₁ := h₁.nontrivial
  have hv_ex : ∃ v : V₁, v ≠ 0 := exists_ne 0
  rcases hv_ex with ⟨v, hv0⟩
  have hTv0 : T v ≠ 0 := by
    intro h0
    have : v ∈ LinearMap.ker T := h0
    rw [hker, Submodule.mem_bot] at this
    exact hv0 this
  have hnorm_eq : ‖T v‖ ^ 2 = c.re * ‖v‖ ^ 2 := by
    have h1 : (⟪(Tadj ∘ₗ T) v, v⟫_ℂ : ℂ) = ((‖T v‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [Tadj]
      rw [LinearMap.comp_apply, ← inner_conj_symm, LinearMap.adjoint_inner_right T v (T v),
        inner_conj_symm, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have h2 : (⟪(Tadj ∘ₗ T) v, v⟫_ℂ : ℂ) = star c * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      simp only [hc, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left,
        inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have hre := congr_arg Complex.re (h1.symm.trans h2)
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hre
    exact hre
  have hc_pos : 0 < c.re := by
    have h1 : 0 < ‖T v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hTv0)
    have h2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
    nlinarith
  let α : ℝ := Real.sqrt c.re
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hc_pos
  have h_iso : ∀ x : V₁, ‖((α⁻¹ : ℝ) : ℂ) • T x‖ = ‖x‖ := by
    intro x
    have h1 : ‖T x‖ ^ 2 = c.re * ‖x‖ ^ 2 := by
      have h1' : (⟪(Tadj ∘ₗ T) x, x⟫_ℂ : ℂ) = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [Tadj]
        rw [LinearMap.comp_apply, ← inner_conj_symm, LinearMap.adjoint_inner_right T x (T x),
          inner_conj_symm, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      have h2' : (⟪(Tadj ∘ₗ T) x, x⟫_ℂ : ℂ) = star c * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        simp only [hc, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left,
          inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      have hre := congr_arg Complex.re (h1'.symm.trans h2')
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        mul_zero, sub_zero] at hre
      exact hre
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
    have hsq : (α⁻¹ * ‖T x‖) ^ 2 = ‖x‖ ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hc_pos.le, h1]
      field_simp [hc_pos.ne']
    exact (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  let e_lin : V₁ ≃ₗ[ℂ] V₂ := LinearEquiv.ofBijective (((α⁻¹ : ℝ) : ℂ) • T)
    ⟨LinearMap.ker_eq_bot.mp (by
      rw [LinearMap.ker_smul _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hα_pos.ne'))]
      exact hker),
     LinearMap.range_eq_top.mp (by
      rw [LinearMap.range_smul _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hα_pos.ne'))]
      exact hrange)⟩
  let e : V₁ ≃ₗᵢ[ℂ] V₂ :=
    { e_lin with norm_map' := fun x => h_iso x }
  apply hne
  refine ⟨e, fun g x => ?_⟩
  have hg := congr_arg (fun f : V₁ →ₗ[ℂ] V₂ => f x) (hT g)
  change ((α⁻¹ : ℝ) : ℂ) • T (ρ₁ g x) = ρ₂ g (((α⁻¹ : ℝ) : ℂ) • T x)
  simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap] at hg
  rw [← hg, map_smul]

/-- **Orthogonality of zonal spherical functions**: For inequivalent finite-dimensional
irreducible unitary representations `(V₁, ρ₁)` and `(V₂, ρ₂)`,
`∑ g : G, ω₁(g) * star (ω₂(g)) = 0`. -/
theorem zonalSpherical_orthogonality_of_non_equiv {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂]
    (ρ₁ : UnitaryRep G V₁) (ρ₂ : UnitaryRep G V₂)
    (h₁ : IsIrreducible ρ₁) (h₂ : IsIrreducible ρ₂)
    (hne : ¬ IsEquiv ρ₁ ρ₂) (v₁ : V₁) (v₂ : V₂) :
    (∑ g : G, zonalSpherical ρ₁ v₁ g * star (zonalSpherical ρ₂ v₂ g)) = 0 := by
  let A : V₁ →ₗ[ℂ] V₂ :=
    { toFun := fun x => ⟪v₁, x⟫_ℂ • v₂
      map_add' := fun x y => by simp [inner_add_right, add_smul]
      map_smul' := fun c x => by simp [inner_smul_right, smul_smul] }
  let T := avgIntertwiner ρ₁ ρ₂ A
  have hT0 : T = 0 := schur_zero_of_non_equiv ρ₁ ρ₂ h₁ h₂ hne T (avgIntertwiner_comm ρ₁ ρ₂ A)
  have hv : ⟪v₂, T v₁⟫_ℂ = 0 := by simp [hT0]
  rw [← hv]
  simp only [T, avgIntertwiner, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, A, LinearMap.coe_mk,
    AddHom.coe_mk, map_smul, inner_smul_right, zonalSpherical]
  have h1 : ⟪v₁, ρ₁ g⁻¹ v₁⟫_ℂ = ⟪ρ₁ g v₁, v₁⟫_ℂ := by
    calc ⟪v₁, ρ₁ g⁻¹ v₁⟫_ℂ
        = ⟪ρ₁ g v₁, ρ₁ g (ρ₁ g⁻¹ v₁)⟫_ℂ := ((ρ₁ g).inner_map_map _ _).symm
      _ = ⟪ρ₁ g v₁, v₁⟫_ℂ := by rw [rep_mul_inv]
  have h2 : ⟪v₂, ρ₂ g v₂⟫_ℂ = star ⟪ρ₂ g v₂, v₂⟫_ℂ := by simp [inner_conj_symm]
  rw [h1, h2, mul_comm]

/-- **Schur orthogonality for zonal spherical functions** on the same irreducible representation:
`∑ g : G, ω(g) * star (ω(g)) = |G| / dim(V)`. -/
theorem zonalSpherical_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : UnitaryRep G V) (hρ : IsIrreducible ρ)
    {v : V} (hv : ‖v‖ = 1) :
    (∑ g : G, zonalSpherical ρ v g * star (zonalSpherical ρ v g)) =
      (Fintype.card G : ℂ) / (Module.finrank ℂ V : ℂ) := by
  have : Nontrivial V := hρ.nontrivial
  have hdim_pos : (Module.finrank ℂ V : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  let A : V →ₗ[ℂ] V :=
    { toFun := fun x => ⟪v, x⟫_ℂ • v
      map_add' := fun x y => by simp [inner_add_right, add_smul]
      map_smul' := fun c x => by simp [inner_smul_right, smul_smul] }
  let T := avgIntertwiner ρ ρ A
  obtain ⟨c, hc⟩ := schur_scalar ρ hρ T (avgIntertwiner_comm ρ ρ A)
  have htrace : c * (Module.finrank ℂ V : ℂ) = (Fintype.card G : ℂ) := by
    let b := stdOrthonormalBasis ℂ V
    have htr_T : ∑ i, ⟪b i, T (b i)⟫_ℂ = (Fintype.card G : ℂ) := by
      have hterm : ∀ g : G, ∑ i, ⟪b i, ρ g (A (ρ g⁻¹ (b i)))⟫_ℂ = 1 := by
        intro g
        have hinner : ∀ i, ⟪b i, ρ g (A (ρ g⁻¹ (b i)))⟫_ℂ =
            ⟪b i, ρ g v⟫_ℂ * ⟪ρ g v, b i⟫_ℂ := by
          intro i
          simp only [A, LinearMap.coe_mk, AddHom.coe_mk, map_smul, inner_smul_right]
          have hinv : ⟪v, ρ g⁻¹ (b i)⟫_ℂ = ⟪ρ g v, b i⟫_ℂ := by
            calc ⟪v, ρ g⁻¹ (b i)⟫_ℂ
                = ⟪ρ g v, ρ g (ρ g⁻¹ (b i))⟫_ℂ := ((ρ g).inner_map_map _ _).symm
              _ = ⟪ρ g v, b i⟫_ℂ := by rw [rep_mul_inv]
          rw [hinv, mul_comm]
        simp_rw [hinner]
        have hparseval : ∑ i, ⟪b i, ρ g v⟫_ℂ * ⟪ρ g v, b i⟫_ℂ = (‖ρ g v‖ ^ 2 : ℂ) := by
          have := b.sum_inner_mul_inner (ρ g v) (ρ g v)
          simpa [inner_self_eq_norm_sq_to_K, mul_comm] using this
        rw [hparseval, (ρ g).norm_map, hv]
        simp
      simp only [T, avgIntertwiner, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearIsometry.coe_toLinearMap, inner_sum]
      rw [Finset.sum_comm]
      simp_rw [hterm]
      simp
    have htr_c : ∑ i, ⟪b i, T (b i)⟫_ℂ = c * (Module.finrank ℂ V : ℂ) := by
      simp only [hc, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right,
        b.inner_eq_ite, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [htr_T] at htr_c
    exact htr_c.symm
  have hc_val : c = (Fintype.card G : ℂ) / (Module.finrank ℂ V : ℂ) :=
    (eq_div_iff hdim_pos).mpr htrace
  have hv_T : ⟪v, T v⟫_ℂ = ∑ g : G, zonalSpherical ρ v g * star (zonalSpherical ρ v g) := by
    simp only [T, avgIntertwiner, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, A, LinearMap.coe_mk,
      AddHom.coe_mk, map_smul, inner_smul_right, zonalSpherical]
    have h1 : ⟪v, ρ g⁻¹ v⟫_ℂ = ⟪ρ g v, v⟫_ℂ := by
      calc ⟪v, ρ g⁻¹ v⟫_ℂ
          = ⟪ρ g v, ρ g (ρ g⁻¹ v)⟫_ℂ := ((ρ g).inner_map_map _ _).symm
        _ = ⟪ρ g v, v⟫_ℂ := by rw [rep_mul_inv]
    have h2 : ⟪v, ρ g v⟫_ℂ = star ⟪ρ g v, v⟫_ℂ := by simp [inner_conj_symm]
    rw [h1, h2, mul_comm]
  have hv_c : ⟪v, T v⟫_ℂ = c := by
    simp [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
  rw [← hv_T, hv_c, hc_val]

end SchurOrthogonality

/-! ## Spherical Fourier inversion and Plancherel theorem for finite Gelfand pairs -/

section Plancherel

variable {G : Type*} [Group G] [Fintype G]

/-- A function `f : G → ℂ` is `H`-bi-invariant if `f (h₁ * g * h₂) = f g` for all `h₁, h₂ ∈ H`. -/
def IsBiInvariant (H : Subgroup G) (f : G → ℂ) : Prop :=
  ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ g : G, f (h₁ * g * h₂) = f g

/-- Spherical Fourier transform `f̂(ω) = ∑ g : G, f g * star (ω g)`. -/
def sphericalTransform (ω f : G → ℂ) : ℂ :=
  ∑ g : G, f g * star (ω g)

/-- Subspace of right-`H`-invariant functions in `EuclideanSpace ℂ G`. -/
def rightInvariantSubspace (G : Type*) [Group G] [Fintype G] (H : Subgroup G) :
    Submodule ℂ (EuclideanSpace ℂ G) where
  carrier := {f | ∀ g : G, ∀ h ∈ H, f (g * h) = f g}
  add_mem' ha hb g h hh := by simp [ha g h hh, hb g h hh]
  zero_mem' g h _ := by simp
  smul_mem' c _ ha g h hh := by simp [ha g h hh]

/-- Left regular representation of `G` on `rightInvariantSubspace G H`. -/
noncomputable def leftReg (G : Type*) [Group G] [Fintype G] (H : Subgroup G) :
    UnitaryRep G (rightInvariantSubspace G H) where
  toFun g :=
    { toFun := fun f =>
        ⟨WithLp.toLp 2 (fun x => f.1 (g⁻¹ * x)), fun x h hh => by
          simpa [mul_assoc] using f.2 (g⁻¹ * x) h hh⟩
      map_add' := fun f₁ f₂ => by ext x; rfl
      map_smul' := fun c f => by ext x; rfl
      norm_map' := fun f => by
        have hsq : ‖(⟨WithLp.toLp 2 (fun x => f.1 (g⁻¹ * x)), fun x h hh => by
            simpa [mul_assoc] using f.2 (g⁻¹ * x) h hh⟩ : rightInvariantSubspace G H)‖ ^ 2 =
            ‖f‖ ^ 2 := by
          change ‖WithLp.toLp 2 (fun x => f.1 (g⁻¹ * x))‖ ^ 2 = ‖f.1‖ ^ 2
          simp only [EuclideanSpace.norm_sq_eq]
          refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun x => ?_
          simp [Equiv.coe_mulLeft]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  map_one' := by ext f x; simp
  map_mul' := fun g₁ g₂ => by
    ext f x
    change f.1 ((g₁ * g₂)⁻¹ * x) = f.1 (g₂⁻¹ * (g₁⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

/-- Restriction of a unitary representation `ρ` to a `G`-invariant subspace `W`. -/
noncomputable def restrictRep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : UnitaryRep G V) (W : Submodule ℂ V) (hW : IsInvariant ρ W) : UnitaryRep G W where
  toFun g :=
    { toFun := fun w => ⟨ρ g w.1, hW g w.1 w.2⟩
      map_add' := fun w₁ w₂ => by ext; simp [map_add]
      map_smul' := fun c w => by ext; simp [map_smul]
      norm_map' := fun w => by simp [(ρ g).norm_map] }
  map_one' := by ext w; simp
  map_mul' := fun g₁ g₂ => by
    ext w
    change ρ (g₁ * g₂) w.1 = ρ g₁ (ρ g₂ w.1)
    rw [map_mul]
    rfl

omit [Fintype G] in
private lemma invariant_decomp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : UnitaryRep G V) :
    ∀ n : ℕ, ∀ W : Submodule ℂ V, Module.finrank ℂ W ≤ n → IsInvariant ρ W →
      ∃ (k : ℕ) (W_sub : Fin k → Submodule ℂ V),
        (∀ i, W_sub i ≤ W) ∧
        (∀ i, IsInvariant ρ (W_sub i)) ∧
        (∀ i, (hinv : IsInvariant ρ (W_sub i)) → IsIrreducible (restrictRep ρ (W_sub i) hinv)) ∧
        (∀ i j, i ≠ j → ∀ x ∈ W_sub i, ∀ y ∈ W_sub j, ⟪x, y⟫_ℂ = 0) ∧
        (∀ w ∈ W, ∃ c : Fin k → V, (∀ i, c i ∈ W_sub i) ∧ w = ∑ i, c i) := by
  intro n
  induction n with
  | zero =>
    intro W hn _
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hn)
    refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun w hw => ?_⟩
    rw [hbot, Submodule.mem_bot] at hw
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [hw]⟩
  | succ n ih =>
    intro W hn hW
    by_cases hbot : W = ⊥
    · refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun w hw => ?_⟩
      rw [hbot, Submodule.mem_bot] at hw
      exact ⟨Fin.elim0, fun i => i.elim0, by simp [hw]⟩
    · by_cases hirr : ∀ U : Submodule ℂ V, U ≤ W → IsInvariant ρ U → U = ⊥ ∨ U = W
      · refine ⟨1, fun _ => W, fun _ => le_rfl, fun _ => hW, fun _ hinv => ?_,
          fun i j hij => (hij (Subsingleton.elim i j)).elim, ?_⟩
        · refine ⟨?_, ?_⟩
          · exact Submodule.nontrivial_iff_ne_bot.mpr hbot
          · intro U hU
            let U' : Submodule ℂ V := U.map W.subtype
            have hU'_le : U' ≤ W := Submodule.map_subtype_le W U
            have hU'_inv : IsInvariant ρ U' := by
              intro g x hx
              rcases hx with ⟨⟨u, hu⟩, hmem, rfl⟩
              exact ⟨⟨ρ g u, hW g u hu⟩, hU g ⟨u, hu⟩ hmem, rfl⟩
            rcases hirr U' hU'_le hU'_inv with h0 | htop
            · left
              ext ⟨x, hx⟩
              have hx' : x ∈ U' → x = 0 := fun h => by
                have := h0 ▸ h
                simpa using this
              simp only [Submodule.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
              exact ⟨fun h => hx' ⟨⟨x, hx⟩, h, rfl⟩, fun h => by
                have h0' : (⟨x, hx⟩ : W) = 0 := Subtype.ext h
                rw [h0']
                exact U.zero_mem⟩
            · right
              ext ⟨x, hx⟩
              simp only [Submodule.mem_top, iff_true]
              have : x ∈ U' := htop ▸ hx
              rcases this with ⟨⟨y, hy⟩, hyU, hyx⟩
              have heq : (⟨x, hx⟩ : W) = ⟨y, hy⟩ := Subtype.ext hyx.symm
              rwa [heq]
        · intro w hw
          exact ⟨fun _ => w, fun _ => hw, by simp⟩
      · push Not at hirr
        rcases hirr with ⟨U, hUW, hUinv, hUbot, hUneW⟩
        let U' : Submodule ℂ V := W ⊓ Uᗮ
        have hU'_le : U' ≤ W := inf_le_left
        have hU'_inv : IsInvariant ρ U' := fun g x hx =>
          ⟨hW g x hx.1, orthogonalComplement_invariant ρ U hUinv g x hx.2⟩
        have hU_lt : Module.finrank ℂ U < Module.finrank ℂ W := by
          have hle := Submodule.finrank_mono hUW
          rcases hle.lt_or_eq with hlt | heq
          · exact hlt
          · exfalso; exact hUneW (Submodule.eq_of_le_of_finrank_eq hUW heq)
        have hU'_ne : U' ≠ W := by
          intro heq
          have hWU : W ≤ Uᗮ := heq ▸ inf_le_right
          have hUU : U ≤ Uᗮ := hUW.trans hWU
          apply hUbot
          rw [Submodule.eq_bot_iff]
          intro x hx
          have : ⟪x, x⟫_ℂ = 0 := hUU hx x hx
          exact inner_self_eq_zero.mp this
        have hU'_lt : Module.finrank ℂ U' < Module.finrank ℂ W := by
          have hle := Submodule.finrank_mono hU'_le
          rcases hle.lt_or_eq with hlt | heq
          · exact hlt
          · exfalso; exact hU'_ne (Submodule.eq_of_le_of_finrank_eq hU'_le heq)
        obtain ⟨k₁, W₁, hW₁_le, hW₁_inv, hW₁_irr, hW₁_orth, hW₁_span⟩ :=
          ih U (Nat.lt_succ_iff.mp (lt_of_lt_of_le hU_lt hn)) hUinv
        obtain ⟨k₂, W₂, hW₂_le, hW₂_inv, hW₂_irr, hW₂_orth, hW₂_span⟩ :=
          ih U' (Nat.lt_succ_iff.mp (lt_of_lt_of_le hU'_lt hn)) hU'_inv
        let W_comb : Fin (k₁ + k₂) → Submodule ℂ V := Fin.append W₁ W₂
        refine ⟨k₁ + k₂, W_comb, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
          · simpa [W_comb] using (hW₁_le i₁).trans hUW
          · simpa [W_comb] using (hW₂_le i₂).trans hU'_le
        · intro i
          refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
          · simpa [W_comb] using hW₁_inv i₁
          · simpa [W_comb] using hW₂_inv i₂
        · intro i
          refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
          · intro hinv_i
            suffices ∀ W' (hW' : IsInvariant ρ W'), W' = W₁ i₁ → IsIrreducible (restrictRep ρ W' hW') from
              this _ hinv_i (Fin.append_left W₁ W₂ i₁)
            rintro W' hW' rfl
            exact hW₁_irr i₁ hW'
          · intro hinv_i
            suffices ∀ W' (hW' : IsInvariant ρ W'), W' = W₂ i₂ → IsIrreducible (restrictRep ρ W' hW') from
              this _ hinv_i (Fin.append_right W₁ W₂ i₂)
            rintro W' hW' rfl
            exact hW₂_irr i₂ hW'
        · intro i j
          refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
          · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
            · intro hij x hx y hy
              have hne : i₁ ≠ j₁ := fun h => hij (by rw [h])
              dsimp only [W_comb] at hx hy
              rw [Fin.append_left] at hx hy
              exact hW₁_orth i₁ j₁ hne x hx y hy
            · intro _ x hx y hy
              dsimp only [W_comb] at hx hy
              rw [Fin.append_left] at hx
              rw [Fin.append_right] at hy
              have hxU : x ∈ U := (hW₁_le i₁) hx
              have hyU' : y ∈ Uᗮ := ((hW₂_le j₂) hy).2
              exact hyU' x hxU
          · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
            · intro _ x hx y hy
              dsimp only [W_comb] at hx hy
              rw [Fin.append_right] at hx
              rw [Fin.append_left] at hy
              have hxU' : x ∈ Uᗮ := ((hW₂_le i₂) hx).2
              have hyU : y ∈ U := (hW₁_le j₁) hy
              rw [← inner_conj_symm, hxU' y hyU, map_zero]
            · intro hij x hx y hy
              have hne : i₂ ≠ j₂ := fun h => hij (by rw [h])
              dsimp only [W_comb] at hx hy
              rw [Fin.append_right] at hx hy
              exact hW₂_orth i₂ j₂ hne x hx y hy
        · intro w hw
          have hsup : U ⊔ Uᗮ = ⊤ := U.sup_orthogonal_of_hasOrthogonalProjection
          have hw_mem : w ∈ U ⊔ Uᗮ := hsup ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hw_mem with ⟨u, hu, v, hv_orth, huv⟩
          have hv_mem : v ∈ U' := by
            refine ⟨?_, hv_orth⟩
            have hvu : v = w - u := eq_sub_of_add_eq' huv
            rw [hvu]
            exact W.sub_mem hw (hUW hu)
          obtain ⟨c₁, hc₁_mem, hc₁_sum⟩ := hW₁_span u hu
          obtain ⟨c₂, hc₂_mem, hc₂_sum⟩ := hW₂_span v hv_mem
          refine ⟨Fin.append c₁ c₂, ?_, ?_⟩
          · intro i
            refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
            · simpa [W_comb] using hc₁_mem i₁
            · simpa [W_comb] using hc₂_mem i₂
          · rw [← huv, hc₁_sum, hc₂_sum, Fin.sum_univ_add]
            simp [Fin.append_left, Fin.append_right]

/-- **Plancherel Theorem for Spherical Functions on Finite Gelfand Pairs**:
For any finite Gelfand pair `(G, H)`, there exists a finite family of `H`-spherical irreducible
unitary representations `(Vᵢ, ρᵢ)` of dimensions `dᵢ ≥ 1` with `H`-invariant unit vectors `vᵢ`
and zonal spherical functions `ωᵢ(g) = ⟪ρᵢ g vᵢ, vᵢ⟫_ℂ` such that:
1. **Orthogonality**: `∑ g : G, ωᵢ(g) * star (ωⱼ(g)) = if i = j then |G| / dᵢ else 0`.
2. **Spherical Fourier inversion**: for every `H`-bi-invariant `f : G → ℂ`,
   `f(g) = (1 / |G|) * ∑ i, dᵢ * f̂(ωᵢ) * ωᵢ(g)`.
3. **Spherical Plancherel identity**: for every `H`-bi-invariant `f : G → ℂ`,
   `∑ g : G, ‖f(g)‖² = (1 / |G|) * ∑ i, dᵢ * ‖f̂(ωᵢ)‖²`. -/
theorem spherical_plancherel_theorem (H : Subgroup G) (hGH : IsGelfandPair G H) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (ω : Fin k → G → ℂ),
      (∀ i, 0 < d i) ∧
      (∀ i, IsBiInvariant H (ω i)) ∧
      (∀ i j, (∑ g : G, ω i g * star (ω j g)) =
        if i = j then (Fintype.card G : ℂ) / (d i : ℂ) else 0) ∧
      (∀ f : G → ℂ, IsBiInvariant H f → ∀ g : G,
        f g = ((Fintype.card G : ℂ))⁻¹ * ∑ i : Fin k, (d i : ℂ) * sphericalTransform (ω i) f * ω i g) ∧
      (∀ f : G → ℂ, IsBiInvariant H f →
        (∑ g : G, ‖f g‖ ^ 2 : ℝ) =
          ((Fintype.card G : ℝ))⁻¹ * ∑ i : Fin k, (d i : ℝ) * ‖sphericalTransform (ω i) f‖ ^ 2) := by
  let V := rightInvariantSubspace G H
  let ρ := leftReg G H
  obtain ⟨k₀, W_sub, _, hinv, hirr, horth, hspan⟩ :=
    invariant_decomp ρ (Module.finrank ℂ V) ⊤ (finrank_top ℂ V).le fun _ _ _ => Submodule.mem_top
  let u : ∀ a : Fin k₀, W_sub a := fun a =>
    ∑ j, star ((stdOrthonormalBasis ℂ (W_sub a) j : V).1 1) • stdOrthonormalBasis ℂ (W_sub a) j
  have hu_eval : ∀ (a : Fin k₀) (ψ : W_sub a), (ψ : V).1 1 = ⟪u a, ψ⟫_ℂ := by
    intro a ψ
    let b := stdOrthonormalBasis ℂ (W_sub a)
    have hrepr : ψ = ∑ j, ⟪b j, ψ⟫_ℂ • b j := (b.sum_repr' ψ).symm
    have heval : (ψ : V).1 1 = ∑ j, ⟪b j, ψ⟫_ℂ * (b j : V).1 1 := by
      conv_lhs => rw [hrepr]
      simp [Finset.sum_apply, smul_eq_mul]
    rw [heval]
    have hu_e : ((u a : V) : EuclideanSpace ℂ G) =
        ∑ j, star ((stdOrthonormalBasis ℂ (W_sub a) j : V).1 1) •
          ((stdOrthonormalBasis ℂ (W_sub a) j : V) : EuclideanSpace ℂ G) := by
      simp [u]
    change _ = ⟪((u a : V) : EuclideanSpace ℂ G), ((ψ : V) : EuclideanSpace ℂ G)⟫_ℂ
    rw [hu_e, sum_inner]
    symm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, ← Complex.star_def, star_star, mul_comm]
    rfl
  have hu_H : ∀ a : Fin k₀, u a ∈ fixedSubspace (restrictRep ρ (W_sub a) (hinv a)) H := by
    intro a h hh
    apply ext_inner_right ℂ
    intro ψ
    have h1 : ⟪restrictRep ρ (W_sub a) (hinv a) h (u a), ψ⟫_ℂ =
        ⟪u a, restrictRep ρ (W_sub a) (hinv a) h⁻¹ ψ⟫_ℂ := by
      calc ⟪restrictRep ρ (W_sub a) (hinv a) h (u a), ψ⟫_ℂ
          = ⟪restrictRep ρ (W_sub a) (hinv a) h⁻¹ (restrictRep ρ (W_sub a) (hinv a) h (u a)),
              restrictRep ρ (W_sub a) (hinv a) h⁻¹ ψ⟫_ℂ :=
            ((restrictRep ρ (W_sub a) (hinv a) h⁻¹).inner_map_map _ _).symm
        _ = ⟪u a, restrictRep ρ (W_sub a) (hinv a) h⁻¹ ψ⟫_ℂ := by rw [rep_inv_mul]
    rw [h1, ← hu_eval a, ← hu_eval a]
    change (ψ : V).1 ((h⁻¹)⁻¹ * 1) = (ψ : V).1 1
    rw [inv_inv, mul_one]
    simpa using (ψ : V).2 1 h hh
  -- Filter to spherical components `u a ≠ 0`
  classical
  let S : Finset (Fin k₀) := Finset.univ.filter fun a => u a ≠ 0
  let k : ℕ := S.card
  let eS : Fin k ≃ S := (Finset.equivFin S).symm
  let idx : Fin k → Fin k₀ := fun i => (eS i).1
  have hidx_inj : Function.Injective idx := fun i j hij =>
    eS.injective (Subtype.ext hij)
  have hu_ne : ∀ i : Fin k, u (idx i) ≠ 0 := fun i => (Finset.mem_filter.mp (eS i).2).2
  let d : Fin k → ℕ := fun i => Module.finrank ℂ (W_sub (idx i))
  let φ : ∀ i : Fin k, W_sub (idx i) := fun i => ((‖u (idx i)‖⁻¹ : ℝ) : ℂ) • u (idx i)
  have hφ_norm : ∀ i : Fin k, ‖φ i‖ = 1 := fun i => by
    change ‖((φ i : V) : EuclideanSpace ℂ G)‖ = 1
    rw [show ((φ i : V) : EuclideanSpace ℂ G) = ((‖u (idx i)‖⁻¹ : ℝ) : ℂ) • ((u (idx i) : V) : EuclideanSpace ℂ G) from rfl]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg (u (idx i))))]
    rw [show ‖((u (idx i) : V) : EuclideanSpace ℂ G)‖ = ‖u (idx i)‖ from rfl]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne i))
  have hφ_H : ∀ i : Fin k, φ i ∈ fixedSubspace (restrictRep ρ (W_sub (idx i)) (hinv (idx i))) H :=
    fun i => (fixedSubspace _ H).smul_mem _ (hu_H (idx i))
  let ω : Fin k → G → ℂ := fun i =>
    zonalSpherical (restrictRep ρ (W_sub (idx i)) (hinv (idx i))) (φ i)
  have hφ_eq_ω : ∀ (i : Fin k) (g : G), ((φ i : V).1 g) = (‖u (idx i)‖ : ℂ) * ω i g := by
    intro i g
    have h1 : ((φ i : V).1 g) = ((restrictRep ρ (W_sub (idx i)) (hinv (idx i)) g⁻¹ (φ i) : V).1 1) := by
      change (φ i : V).1 g = (φ i : V).1 ((g⁻¹)⁻¹ * 1)
      simp
    rw [h1, hu_eval]
    have h2 : ⟪u (idx i), restrictRep ρ (W_sub (idx i)) (hinv (idx i)) g⁻¹ (φ i)⟫_ℂ =
        ⟪restrictRep ρ (W_sub (idx i)) (hinv (idx i)) g (u (idx i)), φ i⟫_ℂ := by
      calc ⟪u (idx i), restrictRep ρ (W_sub (idx i)) (hinv (idx i)) g⁻¹ (φ i)⟫_ℂ
          = ⟪restrictRep ρ (W_sub (idx i)) (hinv (idx i)) g (u (idx i)),
              restrictRep ρ (W_sub (idx i)) (hinv (idx i)) g
                (restrictRep ρ (W_sub (idx i)) (hinv (idx i)) g⁻¹ (φ i))⟫_ℂ :=
            ((restrictRep ρ (W_sub (idx i)) (hinv (idx i)) g).inner_map_map _ _).symm
        _ = ⟪restrictRep ρ (W_sub (idx i)) (hinv (idx i)) g (u (idx i)), φ i⟫_ℂ := by
            rw [rep_mul_inv]
    rw [h2]
    have hu_smul : u (idx i) = (‖u (idx i)‖ : ℂ) • φ i := by
      simp only [φ, smul_smul]
      have hne : ‖u (idx i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hu_ne i)
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one, one_smul]
    have hu_smul_v : (u (idx i) : V) = (‖u (idx i)‖ : ℂ) • (φ i : V) :=
      congrArg Subtype.val hu_smul
    have h_act : ((ρ g (u (idx i) : V) : V) : EuclideanSpace ℂ G) =
        (‖u (idx i)‖ : ℂ) • ((ρ g (φ i : V) : V) : EuclideanSpace ℂ G) := by
      rw [hu_smul_v, map_smul]
      rfl
    change ⟪((ρ g (u (idx i) : V) : V) : EuclideanSpace ℂ G),
      ((φ i : V) : EuclideanSpace ℂ G)⟫_ℂ = (‖u (idx i)‖ : ℂ) * ω i g
    rw [h_act, inner_smul_left, Complex.conj_ofReal]
    rfl
  have hd_pos : ∀ i : Fin k, 0 < d i := fun i => by
    have : Nontrivial (W_sub (idx i)) := (hirr (idx i) (hinv (idx i))).nontrivial
    exact Module.finrank_pos
  have hu_norm_sq : ∀ i : Fin k, ‖u (idx i)‖ ^ 2 = (d i : ℝ) / (Fintype.card G : ℝ) := by
    intro i
    have h_norm_φ : (1 : ℂ) = ((∑ g : G, ‖((φ i : V).1 g)‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : (‖(φ i : V)‖ ^ 2 : ℝ) = 1 := by
        change ‖φ i‖ ^ 2 = 1
        rw [hφ_norm i, one_pow]
      have h2 : (‖(φ i : V)‖ ^ 2 : ℝ) = ∑ g : G, ‖((φ i : V).1 g)‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq]
      exact_mod_cast (h1.symm.trans h2)
    have h_rhs : ((∑ g : G, ‖((φ i : V).1 g)‖ ^ 2 : ℝ) : ℂ) =
        ((‖u (idx i)‖ ^ 2 : ℝ) : ℂ) * ((Fintype.card G : ℂ) / (d i : ℂ)) := by
      have hsum : ((∑ g : G, ‖((φ i : V).1 g)‖ ^ 2 : ℝ) : ℂ) =
          ((‖u (idx i)‖ ^ 2 : ℝ) : ℂ) * ∑ g : G, ω i g * star (ω i g) := by
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hφ_eq_ω i g, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_norm (u (idx i)), Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow (‖ω i g‖) 2,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
        ring
      rw [hsum, zonalSpherical_norm_sq _ (hirr (idx i) (hinv (idx i))) (hφ_norm i)]
    have h_eq : (1 : ℂ) = ((‖u (idx i)‖ ^ 2 : ℝ) : ℂ) * ((Fintype.card G : ℂ) / (d i : ℂ)) :=
      h_norm_φ.trans h_rhs
    have h_re := congr_arg Complex.re h_eq
    have hd_ne : (d i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd_pos i).ne'
    have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at h_re
    have h_div_re : ((Fintype.card G : ℂ) / (d i : ℂ)).re = (Fintype.card G : ℝ) / (d i : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.ofReal_re]
    rw [h_div_re] at h_re
    field_simp [hd_ne, hG_ne] at h_re ⊢
    linarith
  -- Orthogonality of `ω`
  have hω_orth : ∀ i j : Fin k, (∑ g : G, ω i g * star (ω j g)) =
      if i = j then (Fintype.card G : ℂ) / (d i : ℂ) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact zonalSpherical_norm_sq _ (hirr (idx i) (hinv (idx i))) (hφ_norm i)
    · simp only [hij, ↓reduceIte]
      have hne : idx i ≠ idx j := fun h => hij (hidx_inj h)
      have h_inner : ⟪(φ j : V), (φ i : V)⟫_ℂ = 0 :=
        horth (idx j) (idx i) hne.symm (φ j : V) (φ j).2 (φ i : V) (φ i).2
      have h_expand : ⟪(φ j : V), (φ i : V)⟫_ℂ =
          ((‖u (idx i)‖ * ‖u (idx j)‖ : ℝ) : ℂ) * ∑ g : G, ω i g * star (ω j g) := by
        have hpi : ⟪(φ j : V), (φ i : V)⟫_ℂ = ∑ g : G, star ((φ j : V).1 g) * (φ i : V).1 g := by
          simp [Submodule.coe_inner, PiLp.inner_apply, mul_comm]
        rw [hpi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hφ_eq_ω i g, hφ_eq_ω j g]
        simp only [map_mul, Complex.star_def, Complex.conj_ofReal]
        push_cast
        ring
      rw [h_inner] at h_expand
      have hprod_ne : ((‖u (idx i)‖ * ‖u (idx j)‖ : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        exact mul_ne_zero (norm_ne_zero_iff.mpr (hu_ne i)) (norm_ne_zero_iff.mpr (hu_ne j))
      exact (mul_eq_zero.mp h_expand.symm).resolve_left hprod_ne
  -- Helper: decompose any bi-invariant `f` into its spherical components
  have h_decomp_biinv : ∀ (f : G → ℂ) (hf : IsBiInvariant H f),
      let f_vec : V := ⟨WithLp.toLp 2 f, fun x h hh => by simpa using hf 1 H.one_mem h hh x⟩
      ∃ c : Fin k → V, (∀ i, c i ∈ W_sub (idx i)) ∧
        f_vec = ∑ i : Fin k, c i ∧
        ∀ i : Fin k, c i = ((‖u (idx i)‖ : ℂ) * sphericalTransform (ω i) f) • (φ i : V) := by
    intro f hf
    let f_vec : V := ⟨WithLp.toLp 2 f, fun x h hh => by simpa using hf 1 H.one_mem h hh x⟩
    obtain ⟨c₀, hc_mem, hc_sum⟩ := hspan f_vec Submodule.mem_top
    have hc_H : ∀ a : Fin k₀, c₀ a ∈ fixedSubspace ρ H := by
      intro a h hh
      have hsum_eq : ∑ a' : Fin k₀, ρ h (c₀ a') = ∑ a' : Fin k₀, c₀ a' := by
        rw [← map_sum, ← hc_sum]
        ext x
        change f (h⁻¹ * x) = f x
        simpa using hf h⁻¹ (H.inv_mem hh) 1 H.one_mem x
      have hdiff_orth : ∀ a' : Fin k₀, ⟪ρ h (c₀ a') - c₀ a', ρ h (c₀ a') - c₀ a'⟫_ℂ = 0 := by
        intro a'
        have ha'_mem : ρ h (c₀ a') - c₀ a' ∈ W_sub a' :=
          (W_sub a').sub_mem (hinv a' h (c₀ a') (hc_mem a')) (hc_mem a')
        have hsum_zero : ∑ b : Fin k₀, (ρ h (c₀ b) - c₀ b) = 0 := by
          rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
        calc ⟪ρ h (c₀ a') - c₀ a', ρ h (c₀ a') - c₀ a'⟫_ℂ
            = ⟪ρ h (c₀ a') - c₀ a', ∑ b : Fin k₀, (ρ h (c₀ b) - c₀ b)⟫_ℂ := by
                rw [inner_sum]
                rw [Finset.sum_eq_single_of_mem a' (Finset.mem_univ a')]
                intro b _ hba
                exact horth a' b hba.symm _ ha'_mem _
                  ((W_sub b).sub_mem (hinv b h (c₀ b) (hc_mem b)) (hc_mem b))
          _ = 0 := by rw [hsum_zero, inner_zero_right]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff_orth a))
    have hc_zero : ∀ a : Fin k₀, u a = 0 → c₀ a = 0 := by
      intro a hua
      ext x
      have h1 : (c₀ a).1 x = (ρ x⁻¹ (c₀ a)).1 1 := by
        change (c₀ a).1 x = (c₀ a).1 ((x⁻¹)⁻¹ * 1)
        simp
      have hx_mem : ρ x⁻¹ (c₀ a) ∈ W_sub a := hinv a x⁻¹ (c₀ a) (hc_mem a)
      rw [h1, hu_eval a ⟨ρ x⁻¹ (c₀ a), hx_mem⟩]
      simp [hua]
    have hc_coeff : ∀ i : Fin k, c₀ (idx i) =
        ((‖u (idx i)‖ : ℂ) * sphericalTransform (ω i) f) • (φ i : V) := by
      intro i
      let c_sub : W_sub (idx i) := ⟨c₀ (idx i), hc_mem (idx i)⟩
      have hc_sub_H : c_sub ∈ fixedSubspace (restrictRep ρ (W_sub (idx i)) (hinv (idx i))) H := by
        intro h hh
        ext x
        exact congr_arg (fun v : V => v.1 x) (hc_H (idx i) h hh)
      have hdim_le : Module.finrank ℂ (fixedSubspace (restrictRep ρ (W_sub (idx i)) (hinv (idx i))) H) ≤ 1 :=
        hGH _ _ (hirr (idx i) (hinv (idx i)))
      have hspan_φ : fixedSubspace (restrictRep ρ (W_sub (idx i)) (hinv (idx i))) H =
          Submodule.span ℂ {φ i} := by
        symm
        apply Submodule.eq_of_le_of_finrank_eq
        · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hφ_H i))
        · have hφ_ne : φ i ≠ 0 := by
            intro h
            have hnorm := hφ_norm i
            rw [h] at hnorm
            erw [norm_zero] at hnorm
            exact one_ne_zero hnorm.symm
          have h1 : Module.finrank ℂ (Submodule.span ℂ ({φ i} : Set (W_sub (idx i)))) = 1 :=
            finrank_span_singleton hφ_ne
          have hle : Submodule.span ℂ ({φ i} : Set (W_sub (idx i))) ≤
              fixedSubspace (restrictRep ρ (W_sub (idx i)) (hinv (idx i))) H :=
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hφ_H i))
          have h3 := Submodule.finrank_mono hle
          omega
      have hc_in_span : c_sub ∈ Submodule.span ℂ ({φ i} : Set (W_sub (idx i))) :=
        hspan_φ ▸ hc_sub_H
      rcases Submodule.mem_span_singleton.mp hc_in_span with ⟨α, hα⟩
      have hα_val : α = ⟪φ i, c_sub⟫_ℂ := by
        have hα_v : (c_sub : V) = α • (φ i : V) := congrArg Subtype.val hα.symm
        have hα_e : ((c_sub : V) : EuclideanSpace ℂ G) =
            α • ((φ i : V) : EuclideanSpace ℂ G) := congrArg Subtype.val hα_v
        change α = ⟪((φ i : V) : EuclideanSpace ℂ G), ((c_sub : V) : EuclideanSpace ℂ G)⟫_ℂ
        rw [hα_e, inner_smul_right,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((φ i : V) : EuclideanSpace ℂ G)]
        rw [show ‖((φ i : V) : EuclideanSpace ℂ G)‖ = 1 from hφ_norm i]
        simp
      have h_inner_eq : ⟪φ i, c_sub⟫_ℂ = ⟪(φ i : V), f_vec⟫_ℂ := by
        change ⟪(φ i : V), c₀ (idx i)⟫_ℂ = ⟪(φ i : V), f_vec⟫_ℂ
        rw [hc_sum, inner_sum, Finset.sum_eq_single_of_mem (idx i) (Finset.mem_univ (idx i))]
        intro b _ hbi
        exact horth (idx i) b hbi.symm (φ i : V) (φ i).2 (c₀ b) (hc_mem b)
      have h_inner_f : ⟪(φ i : V), f_vec⟫_ℂ = (‖u (idx i)‖ : ℂ) * sphericalTransform (ω i) f := by
        have hpi : ⟪(φ i : V), f_vec⟫_ℂ = ∑ x : G, star ((φ i : V).1 x) * f x := by
          simp [Submodule.coe_inner, PiLp.inner_apply, mul_comm]
          rfl
        rw [hpi, sphericalTransform, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hφ_eq_ω i x]
        simp only [map_mul, Complex.star_def, Complex.conj_ofReal]
        ring
      have h_eq : c₀ (idx i) = α • (φ i : V) := congr_arg Subtype.val hα.symm
      rw [h_eq, hα_val, h_inner_eq, h_inner_f]
    have hf_sum : f_vec = ∑ i : Fin k, c₀ (idx i) := by
      rw [hc_sum]
      have h_split : ∑ a : Fin k₀, c₀ a = ∑ a ∈ S, c₀ a := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS => ?_
        have hua : u a = 0 := by
          by_contra hne
          exact haS (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
        exact hc_zero a hua
      rw [h_split]
      exact (Finset.sum_coe_sort S (fun a => c₀ a)).symm.trans
        (Fintype.sum_equiv eS (fun i => c₀ (idx i)) (fun s => c₀ s.1) (fun _ => rfl)).symm
    exact ⟨fun i => c₀ (idx i), fun i => hc_mem (idx i), hf_sum, hc_coeff⟩
  -- Assemble the theorem
  refine ⟨k, d, ω, hd_pos, fun i h₁ hh₁ h₂ hh₂ g => zonalSpherical_biinvariant _ (hφ_H i) hh₁ hh₂ g,
    hω_orth, ?_, ?_⟩
  · -- Spherical Fourier inversion
    intro f hf g
    obtain ⟨c, _, hf_sum, hc_coeff⟩ := h_decomp_biinv f hf
    have hfg := congr_arg (fun v : V => v.1 g) hf_sum
    have hfg' : f g = ∑ i : Fin k, (c i).1 g := by simpa [Finset.sum_apply] using hfg
    rw [hfg', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc_coeff i]
    change ((‖u (idx i)‖ : ℂ) * sphericalTransform (ω i) f) * (φ i : V).1 g =
      ((Fintype.card G : ℂ))⁻¹ * ((d i : ℂ) * sphericalTransform (ω i) f * ω i g)
    rw [hφ_eq_ω i g]
    have hu_sq_c : ((‖u (idx i)‖ : ℂ) * (‖u (idx i)‖ : ℂ)) = (d i : ℂ) / (Fintype.card G : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hu_norm_sq i]
      push_cast
      rfl
    calc ((‖u (idx i)‖ : ℂ) * sphericalTransform (ω i) f) * ((‖u (idx i)‖ : ℂ) * ω i g)
        = ((‖u (idx i)‖ : ℂ) * (‖u (idx i)‖ : ℂ)) * (sphericalTransform (ω i) f * ω i g) := by ring
      _ = ((d i : ℂ) / (Fintype.card G : ℂ)) * (sphericalTransform (ω i) f * ω i g) := by
          rw [hu_sq_c]
      _ = ((Fintype.card G : ℂ))⁻¹ * ((d i : ℂ) * sphericalTransform (ω i) f * ω i g) := by ring
  · -- Spherical Plancherel identity
    intro f hf
    let f_vec : V := ⟨WithLp.toLp 2 f, fun x h hh => by simpa using hf 1 H.one_mem h hh x⟩
    obtain ⟨c, hc_mem, hf_sum, hc_coeff⟩ := h_decomp_biinv f hf
    have h_norm_sq : ‖f_vec‖ ^ 2 = ∑ i : Fin k, ‖c i‖ ^ 2 := by
      have h_inner_sq : ∀ x : V, (‖x‖ : ℂ) ^ 2 = ⟪x, x⟫_ℂ := fun x =>
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
      have hf_sum' : f_vec = ∑ i : Fin k, c i := hf_sum
      have h_inner : (‖f_vec‖ ^ 2 : ℂ) = ∑ i : Fin k, (‖c i‖ ^ 2 : ℂ) := by
        rw [h_inner_sq f_vec]
        conv_lhs => rw [hf_sum', sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        refine (Finset.sum_eq_single i (fun j _ hji => ?_) (fun hi => (hi (Finset.mem_univ i)).elim)).trans ?_
        · exact horth (idx i) (idx j) (fun h => hji (hidx_inj h).symm) (c i)
            (hc_mem i) (c j) (hc_mem j)
        · exact (h_inner_sq (c i)).symm
      exact_mod_cast h_inner
    have h_lhs : ‖f_vec‖ ^ 2 = ∑ g : G, ‖f g‖ ^ 2 := by
      change ‖f_vec.1‖ ^ 2 = ∑ g : G, ‖f g‖ ^ 2
      simp [f_vec, EuclideanSpace.norm_sq_eq]
    rw [← h_lhs, h_norm_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc_coeff i, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_norm (u (idx i)), show ‖(φ i : V)‖ = 1 from hφ_norm i, mul_one, mul_pow,
      hu_norm_sq i]
    ring

end Plancherel

end SphericalPlancherel

end
