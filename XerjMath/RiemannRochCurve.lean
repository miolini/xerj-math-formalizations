module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Linarith

/-!
# Riemann-Roch Theorem for Curves (Weil Repartitions)

We formalize the Chevalley-Weil adele/repartition proof of the Riemann-Roch theorem
for algebraic curves:
- `k` is a field, `Div` is a directed ordered abelian group of divisors with
  degree homomorphism `deg : Div →+ ℤ`.
- `𝔸` is the `k`-vector space of repartitions, `K : Submodule k 𝔸` is the subspace
  of global functions, and `A : Div → Submodule k 𝔸` is the monotone family of
  divisor subspaces satisfying `dim (A D' / A D) = deg D' - deg D` for `D ≤ D'`.
- `L(D) = K ⊓ A D` has dimension `ℓ(D) = finrank k (K ⊓ A D)`.
- `Ω(D) = Module.Dual k (𝔸 ⧸ (K ⊔ A D))` is the space of Weil differentials.
- We prove:
  1. `riemann_roch_step`: for `D₁ ≤ D₂`,
     `(ℓ(D₂) : ℤ) - dim Ω(D₂) - ((ℓ(D₁) : ℤ) - dim Ω(D₁)) = deg D₂ - deg D₁`.
  2. `riemann_roch_curve`: for every divisor `D`,
     `(ℓ(D) : ℤ) - dim Ω(D) = deg D + 1 - g` (where `g = dim Ω(0)` and `ℓ(0) = 1`).
  3. `riemann_inequality`: `(ℓ(D) : ℤ) ≥ deg D + 1 - g` for every divisor `D`.
-/

@[expose] public section

namespace RiemannRochCurve

section

variable {k Div 𝔸 : Type*} [Field k] [AddCommGroup Div] [PartialOrder Div]
  [AddCommGroup 𝔸] [Module k 𝔸]

/-- Dimension of the space of global functions `L(D) = K ⊓ A D`. -/
noncomputable def ell (K : Submodule k 𝔸) (A : Div → Submodule k 𝔸) (D : Div) : ℕ :=
  Module.finrank k ↥(K ⊓ A D)

/-- Space of Weil differentials `Ω(D) = (𝔸 ⧸ (K ⊔ A D))*`. -/
abbrev WeilDiff (k : Type*) {𝔸 : Type*} [Field k] [AddCommGroup 𝔸] [Module k 𝔸]
    (K A_D : Submodule k 𝔸) : Type _ :=
  Module.Dual k (𝔸 ⧸ (K ⊔ A_D))

/-- Dimension `dim Ω(D)` of the space of Weil differentials. -/
noncomputable def omegaDim (K : Submodule k 𝔸) (A : Div → Submodule k 𝔸) (D : Div) : ℕ :=
  Module.finrank k (WeilDiff k K (A D))

/-- Fundamental Chevalley-Weil Euler characteristic step for `D₁ ≤ D₂`:
`(ℓ(D₂) : ℤ) - omegaDim K A D₂ - ((ℓ(D₁) : ℤ) - omegaDim K A D₁) = deg D₂ - deg D₁`. -/
theorem riemann_roch_step
    (deg : Div →+ ℤ)
    (K : Submodule k 𝔸) (A : Div → Submodule k 𝔸)
    (hA_mono : Monotone A)
    (hA_fin : ∀ {D₁ D₂ : Div}, D₁ ≤ D₂ →
      Module.Finite k (↥(A D₂) ⧸ (A D₁).comap (A D₂).subtype))
    (hA_dim : ∀ {D₁ D₂ : Div}, D₁ ≤ D₂ →
      (Module.finrank k (↥(A D₂) ⧸ (A D₁).comap (A D₂).subtype) : ℤ) = deg D₂ - deg D₁)
    (h_fin_L : ∀ D : Div, Module.Finite k ↥(K ⊓ A D))
    (h_fin_Omega : ∀ D : Div, Module.Finite k (𝔸 ⧸ (K ⊔ A D)))
    {D₁ D₂ : Div} (hD : D₁ ≤ D₂) :
    (ell K A D₂ : ℤ) - (omegaDim K A D₂ : ℤ) -
      ((ell K A D₁ : ℤ) - (omegaDim K A D₁ : ℤ)) = deg D₂ - deg D₁ := by
  have hA12 : A D₁ ≤ A D₂ := hA_mono hD
  have hKA12 : K ⊔ A D₁ ≤ K ⊔ A D₂ := sup_le_sup_left hA12 K
  have : Module.Finite k ↥(K ⊓ A D₁) := h_fin_L D₁
  have : Module.Finite k ↥(K ⊓ A D₂) := h_fin_L D₂
  have : Module.Finite k (𝔸 ⧸ (K ⊔ A D₁)) := h_fin_Omega D₁
  have : Module.Finite k (𝔸 ⧸ (K ⊔ A D₂)) := h_fin_Omega D₂
  have : Module.Finite k (↥(A D₂) ⧸ (A D₁).comap (A D₂).subtype) := hA_fin hD
  -- Step 1: `A D₂ ⧸ A D₁` surjects onto `(K ⊔ A D₂) ⧸ (K ⊔ A D₁)` with kernel `(K ⊓ A D₂ ⊔ A D₁) ⧸ A D₁`.
  let φ : ↥(A D₂) →ₗ[k] ↥(K ⊔ A D₂) ⧸ (K ⊔ A D₁).comap (K ⊔ A D₂).subtype :=
    (Submodule.mkQ _).comp (Submodule.inclusion le_sup_right)
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    refine ⟨⟨y, hy⟩, ?_⟩
    dsimp only [φ, LinearMap.comp_apply, Submodule.coe_inclusion, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    simp only [Submodule.coe_subtype, AddSubgroupClass.coe_sub, Submodule.coe_inclusion]
    have heq : y - (x + y) = -x := by rw [add_comm x y, sub_add_eq_sub_sub, sub_self, zero_sub]
    rw [heq]
    exact Submodule.neg_mem _ (Submodule.mem_sup_left hx)
  have hφ_ker : LinearMap.ker φ = ((K ⊓ A D₂) ⊔ A D₁).comap (A D₂).subtype := by
    ext ⟨y, hy⟩
    simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_inclusion,
      Submodule.coe_subtype, Submodule.mem_sup]
    constructor
    · intro hmem
      obtain ⟨x, hx, a₁, ha₁, hya⟩ := hmem
      refine ⟨y - a₁, ⟨?_, Submodule.sub_mem _ hy (hA12 ha₁)⟩, a₁, ha₁, sub_add_cancel y a₁⟩
      have : y - a₁ = x := sub_eq_of_eq_add hya.symm
      rwa [this]
    · rintro ⟨x, ⟨hxK, _⟩, a₁, ha₁, hxy⟩
      rw [← hxy]
      exact ⟨x, hxK, a₁, ha₁, rfl⟩
  have heq1 : Module.finrank k (↥(A D₂) ⧸ LinearMap.ker φ) =
      Module.finrank k (↥(K ⊔ A D₂) ⧸ (K ⊔ A D₁).comap (K ⊔ A D₂).subtype) :=
    (LinearMap.quotKerEquivOfSurjective φ hφ_surj).finrank_eq
  let A₁' := (A D₁).comap (A D₂).subtype
  let KA₁' := (K ⊔ A D₁).comap (K ⊔ A D₂).subtype
  have hle : A₁' ≤ LinearMap.ker φ := by
    rw [hφ_ker]
    exact Submodule.comap_mono le_sup_right
  let ψ : (↥(A D₂) ⧸ A₁') →ₗ[k] ↥(K ⊔ A D₂) ⧸ KA₁' :=
    Submodule.liftQ A₁' φ hle
  have hψ_surj : Function.Surjective ψ := by
    rintro z
    obtain ⟨y, hy⟩ := hφ_surj z
    exact ⟨Submodule.Quotient.mk y, hy⟩
  have hψ_dim := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top] at hψ_dim
  -- Kernel of `ψ` is isomorphic to `↥(K ⊓ A D₂) ⧸ (K ⊓ A D₁).comap (K ⊓ A D₂).subtype`.
  let L₁' := (K ⊓ A D₁).comap (K ⊓ A D₂).subtype
  let ι : ↥(K ⊓ A D₂) →ₗ[k] LinearMap.ker ψ :=
    { toFun := fun x => ⟨Submodule.Quotient.mk ⟨x.1, x.2.2⟩, by
        simp only [LinearMap.mem_ker, ψ, Submodule.liftQ_apply, φ, LinearMap.comp_apply,
          Submodule.coe_inclusion, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_comap, Submodule.coe_subtype]
        exact Submodule.mem_sup_left x.2.1⟩
      map_add' := fun x y => by ext; rfl
      map_smul' := fun c x => by ext; rfl }
  have hι_surj : Function.Surjective ι := by
    rintro ⟨q, hq⟩
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hy_ker : ⟨y, hy⟩ ∈ LinearMap.ker φ := by
      simpa [ψ, LinearMap.mem_ker] using hq
    rw [hφ_ker, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_sup] at hy_ker
    obtain ⟨x, hx, a₁, ha₁, hxy⟩ := hy_ker
    refine ⟨⟨x, hx⟩, ?_⟩
    ext1
    change Submodule.Quotient.mk (⟨x, hx.2⟩ : ↥(A D₂)) =
      Submodule.Quotient.mk (⟨y, hy⟩ : ↥(A D₂))
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    simp only [Submodule.coe_subtype, AddSubgroupClass.coe_sub]
    have hsub : x - y = -a₁ := by
      change x + a₁ = y at hxy
      rw [← hxy, sub_add_eq_sub_sub, sub_self, zero_sub]
    rw [hsub]
    exact Submodule.neg_mem _ ha₁
  have hι_ker : LinearMap.ker ι = L₁' := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, ι, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff,
      Submodule.coe_zero, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, L₁', Submodule.mem_inf]
    exact ⟨fun h => ⟨hx.1, h⟩, fun h => h.2⟩
  have hkerψ_iso : (↥(K ⊓ A D₂) ⧸ L₁') ≃ₗ[k] LinearMap.ker ψ :=
    (Submodule.quotEquivOfEq _ _ hι_ker.symm).trans (LinearMap.quotKerEquivOfSurjective ι hι_surj)
  have hkerψ_dim : Module.finrank k (LinearMap.ker ψ) =
      Module.finrank k (↥(K ⊓ A D₂) ⧸ L₁') := hkerψ_iso.symm.finrank_eq
  have hL_dim : Module.finrank k (↥(K ⊓ A D₂) ⧸ L₁') + ell K A D₁ = ell K A D₂ := by
    have h1 := Submodule.finrank_quotient_add_finrank L₁'
    have hleL : K ⊓ A D₁ ≤ K ⊓ A D₂ := inf_le_inf_left K hA12
    have h2 : Module.finrank k ↥L₁' = ell K A D₁ := by
      let e : ↥L₁' ≃ₗ[k] ↥(K ⊓ A D₁) :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hleL x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    rw [h2] at h1
    exact h1
  -- Step 2: `(𝔸 ⧸ (K ⊔ A D₁))` surjects onto `(𝔸 ⧸ (K ⊔ A D₂))` with kernel `(K ⊔ A D₂) ⧸ (K ⊔ A D₁)`.
  let π : (𝔸 ⧸ (K ⊔ A D₁)) →ₗ[k] (𝔸 ⧸ (K ⊔ A D₂)) :=
    Submodule.mapQ (K ⊔ A D₁) (K ⊔ A D₂) LinearMap.id (by simpa using hKA12)
  have hπ_surj : Function.Surjective π := by
    intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk z, rfl⟩
  have hπ_dim := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top] at hπ_dim
  let j : ↥(K ⊔ A D₂) →ₗ[k] LinearMap.ker π :=
    { toFun := fun z => ⟨Submodule.Quotient.mk z.1, by
        simp only [LinearMap.mem_ker, π, Submodule.mapQ_apply, LinearMap.id_coe, id_eq,
          Submodule.Quotient.mk_eq_zero]
        exact z.2⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  have hj_surj : Function.Surjective j := by
    rintro ⟨q, hq⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hz : z ∈ K ⊔ A D₂ := by
      simpa [π, LinearMap.mem_ker] using hq
    exact ⟨⟨z, hz⟩, rfl⟩
  have hj_ker : LinearMap.ker j = KA₁' := by
    ext ⟨z, hz⟩
    simp only [LinearMap.mem_ker, j, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff,
      Submodule.coe_zero, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, KA₁']
  have hkerπ_iso : (↥(K ⊔ A D₂) ⧸ KA₁') ≃ₗ[k] LinearMap.ker π :=
    (Submodule.quotEquivOfEq _ _ hj_ker.symm).trans (LinearMap.quotKerEquivOfSurjective j hj_surj)
  have hkerπ_dim : Module.finrank k (LinearMap.ker π) =
      Module.finrank k (↥(K ⊔ A D₂) ⧸ KA₁') := hkerπ_iso.symm.finrank_eq
  have hOmega1 : omegaDim K A D₁ = Module.finrank k (𝔸 ⧸ (K ⊔ A D₁)) :=
    Subspace.dual_finrank_eq
  have hOmega2 : omegaDim K A D₂ = Module.finrank k (𝔸 ⧸ (K ⊔ A D₂)) :=
    Subspace.dual_finrank_eq
  have hA_eq : (Module.finrank k (↥(A D₂) ⧸ A₁') : ℤ) = deg D₂ - deg D₁ := hA_dim hD
  rw [hkerψ_dim] at hψ_dim
  rw [hkerπ_dim] at hπ_dim
  omega

/-- **Riemann-Roch theorem for algebraic curves** (Chevalley-Weil repartition proof):
For every divisor `D : Div`,
`(ℓ(D) : ℤ) - omegaDim K A D = deg D + 1 - g`,
where `g = omegaDim K A 0` is the genus and `ℓ(0) = 1`. -/
theorem riemann_roch_curve [IsDirectedOrder Div]
    (deg : Div →+ ℤ)
    (K : Submodule k 𝔸) (A : Div → Submodule k 𝔸)
    (hA_mono : Monotone A)
    (hA_fin : ∀ {D₁ D₂ : Div}, D₁ ≤ D₂ →
      Module.Finite k (↥(A D₂) ⧸ (A D₁).comap (A D₂).subtype))
    (hA_dim : ∀ {D₁ D₂ : Div}, D₁ ≤ D₂ →
      (Module.finrank k (↥(A D₂) ⧸ (A D₁).comap (A D₂).subtype) : ℤ) = deg D₂ - deg D₁)
    (h_fin_L : ∀ D : Div, Module.Finite k ↥(K ⊓ A D))
    (h_fin_Omega : ∀ D : Div, Module.Finite k (𝔸 ⧸ (K ⊔ A D)))
    (hL0 : ell K A 0 = 1)
    (D : Div) :
    (ell K A D : ℤ) - (omegaDim K A D : ℤ) =
      deg D + 1 - (omegaDim K A 0 : ℤ) := by
  obtain ⟨D', h0D', hDD'⟩ := directed_of (· ≤ ·) 0 D
  have hstep1 := riemann_roch_step deg K A hA_mono hA_fin hA_dim h_fin_L h_fin_Omega h0D'
  have hstep2 := riemann_roch_step deg K A hA_mono hA_fin hA_dim h_fin_L h_fin_Omega hDD'
  have hdeg0 : deg 0 = 0 := map_zero deg
  omega

/-- **Riemann's inequality**:
For every divisor `D : Div`, `(ℓ(D) : ℤ) ≥ deg D + 1 - g`. -/
theorem riemann_inequality [IsDirectedOrder Div]
    (deg : Div →+ ℤ)
    (K : Submodule k 𝔸) (A : Div → Submodule k 𝔸)
    (hA_mono : Monotone A)
    (hA_fin : ∀ {D₁ D₂ : Div}, D₁ ≤ D₂ →
      Module.Finite k (↥(A D₂) ⧸ (A D₁).comap (A D₂).subtype))
    (hA_dim : ∀ {D₁ D₂ : Div}, D₁ ≤ D₂ →
      (Module.finrank k (↥(A D₂) ⧸ (A D₁).comap (A D₂).subtype) : ℤ) = deg D₂ - deg D₁)
    (h_fin_L : ∀ D : Div, Module.Finite k ↥(K ⊓ A D))
    (h_fin_Omega : ∀ D : Div, Module.Finite k (𝔸 ⧸ (K ⊔ A D)))
    (hL0 : ell K A 0 = 1)
    (D : Div) :
    deg D + 1 - (omegaDim K A 0 : ℤ) ≤ (ell K A D : ℤ) := by
  have hrr := riemann_roch_curve deg K A hA_mono hA_fin hA_dim h_fin_L h_fin_Omega hL0 D
  omega

end

end RiemannRochCurve
