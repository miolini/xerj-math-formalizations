module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace WignerEckart

open TensorProduct

/-- A representation `ρ : Representation ℂ G V` is irreducible if `V` is nontrivial and
the only `G`-invariant subspaces of `V` are `⊥` and `⊤`. -/
def IsIrreducible {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- **Schur's lemma** for finite-dimensional complex irreducible representations:
every `G`-equivariant endomorphism of `V` is a scalar multiple of the identity. -/
theorem schur_lemma {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} (hirr : IsIrreducible ρ)
    (f : V →ₗ[ℂ] V) (hf : ∀ g : G, f ∘ₗ ρ g = ρ g ∘ₗ f) :
    ∃ c : ℂ, f = c • LinearMap.id := by
  have : Nontrivial V := hirr.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  let K : Submodule ℂ V := LinearMap.ker (f - c • LinearMap.id)
  have hK_inv : ∀ g : G, ∀ v ∈ K, ρ g v ∈ K := by
    intro g v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv ⊢
    have hfg : f (ρ g v) = ρ g (f v) := LinearMap.congr_fun (hf g) v
    have hfv : f v = c • v := sub_eq_zero.mp hv
    rw [hfg, hfv, map_smul, sub_self]
  have hK_ne_bot : K ≠ ⊥ := by
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    intro hbot
    apply hv.2
    have hvK : v ∈ K := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        hv.apply_eq_smul, sub_self]
    rwa [hbot, Submodule.mem_bot] at hvK
  have hK_top : K = ⊤ := (hirr.2 K hK_inv).resolve_left hK_ne_bot
  refine ⟨c, ?_⟩
  ext v
  have hv : v ∈ K := hK_top ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv
  exact sub_eq_zero.mp hv

/-- Any nonzero `G`-equivariant map from an irreducible representation `V₁` to an
irreducible representation `V₂` is a linear isomorphism. -/
lemma isIso_of_ne_zero {G V₁ V₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    (h1 : IsIrreducible ρ₁) (h2 : IsIrreducible ρ₂)
    (f : V₁ →ₗ[ℂ] V₂) (hf : ∀ g : G, f ∘ₗ ρ₁ g = ρ₂ g ∘ₗ f) (hne : f ≠ 0) :
    Function.Bijective f := by
  have hker_inv : ∀ g : G, ∀ v ∈ LinearMap.ker f, ρ₁ g v ∈ LinearMap.ker f := by
    intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hfg : f (ρ₁ g v) = ρ₂ g (f v) := by simpa using LinearMap.congr_fun (hf g) v
    rw [hfg, hv, map_zero]
  have hker_ne_top : LinearMap.ker f ≠ ⊤ := by
    intro htop
    apply hne
    ext v
    have hv : v ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
    simpa using hv
  have hker_bot : LinearMap.ker f = ⊥ := (h1.2 _ hker_inv).resolve_right hker_ne_top
  have hrange_inv : ∀ g : G, ∀ w ∈ LinearMap.range f, ρ₂ g w ∈ LinearMap.range f := by
    intro g w hw
    rcases hw with ⟨v, rfl⟩
    have hfg : f (ρ₁ g v) = ρ₂ g (f v) := by simpa using LinearMap.congr_fun (hf g) v
    exact ⟨ρ₁ g v, hfg⟩
  have hrange_ne_bot : LinearMap.range f ≠ ⊥ := by
    intro hbot
    apply hne
    ext v
    have hv : f v ∈ LinearMap.range f := ⟨v, rfl⟩
    rw [hbot] at hv
    simpa using hv
  have hrange_top : LinearMap.range f = ⊤ := (h2.2 _ hrange_inv).resolve_left hrange_ne_bot
  exact ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hrange_top⟩

/-- A representation `ρ : Representation ℂ G V` has multiplicity at most 1 for `ρ₃ : Representation ℂ G V₃`
if `V` decomposes as a `G`-invariant direct sum `U ⊕ W` where `U ≅ V₃` (equivariantly) and
every `G`-equivariant map `W → V₃` is zero. -/
structure HasMultiplicityOne {G V V₃ : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V₃] [Module ℂ V₃]
    (ρ : Representation ℂ G V) (ρ₃ : Representation ℂ G V₃) : Type _ where
  U : Submodule ℂ V
  W : Submodule ℂ V
  hsup : U ⊔ W = ⊤
  hinf : U ⊓ W = ⊥
  hU_inv : ∀ g : G, ∀ u ∈ U, ρ g u ∈ U
  hW_inv : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W
  iso : U ≃ₗ[ℂ] V₃
  hiso_equiv : ∀ g : G, ∀ u : U, iso ⟨ρ g u.1, hU_inv g u.1 u.2⟩ = ρ₃ g (iso u)
  hW_hom_zero : ∀ T : W →ₗ[ℂ] V₃,
    (∀ g : G, ∀ w : W, T ⟨ρ g w.1, hW_inv g w.1 w.2⟩ = ρ₃ g (T w)) → T = 0

/-- **Abstract Wigner-Eckart theorem** (multiplicity-1 proportionality):
If `ρ` has multiplicity at most 1 for a finite-dimensional complex irreducible
representation `ρ₃`, and `S, T : V →ₗ[ℂ] V₃` are `G`-equivariant maps with `S ≠ 0`,
then there exists a scalar `c : ℂ` (the reduced matrix element) such that `T = c • S`. -/
theorem wigner_eckart_of_multiplicity_one {G V V₃ : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V₃] [Module ℂ V₃]
    [FiniteDimensional ℂ V₃]
    {ρ : Representation ℂ G V} {ρ₃ : Representation ℂ G V₃}
    (hirr : IsIrreducible ρ₃) (hmul : HasMultiplicityOne ρ ρ₃)
    (T S : V →ₗ[ℂ] V₃)
    (hT : ∀ g : G, T ∘ₗ ρ g = ρ₃ g ∘ₗ T)
    (hS : ∀ g : G, S ∘ₗ ρ g = ρ₃ g ∘ₗ S)
    (hS_ne : S ≠ 0) :
    ∃ c : ℂ, ∀ v : V, T v = c • S v := by
  let S_W : hmul.W →ₗ[ℂ] V₃ := S.comp hmul.W.subtype
  have hSW_zero : S_W = 0 := hmul.hW_hom_zero S_W fun g w => by
    simp only [S_W, LinearMap.comp_apply, Submodule.coe_subtype]
    exact LinearMap.congr_fun (hS g) w.1
  let T_W : hmul.W →ₗ[ℂ] V₃ := T.comp hmul.W.subtype
  have hTW_zero : T_W = 0 := hmul.hW_hom_zero T_W fun g w => by
    simp only [T_W, LinearMap.comp_apply, Submodule.coe_subtype]
    exact LinearMap.congr_fun (hT g) w.1
  let S_U : V₃ →ₗ[ℂ] V₃ := (S.comp hmul.U.subtype).comp hmul.iso.symm.toLinearMap
  have hSU_equiv : ∀ g : G, S_U ∘ₗ ρ₃ g = ρ₃ g ∘ₗ S_U := by
    intro g
    ext x
    simp only [S_U, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]
    have hiso_symm : ∀ y : V₃,
        hmul.iso.symm (ρ₃ g y) = ⟨ρ g (hmul.iso.symm y).1, hmul.hU_inv g _ (hmul.iso.symm y).2⟩ := by
      intro y
      apply hmul.iso.injective
      rw [LinearEquiv.apply_symm_apply, hmul.hiso_equiv, LinearEquiv.apply_symm_apply]
    rw [hiso_symm]
    exact LinearMap.congr_fun (hS g) (hmul.iso.symm x).1
  obtain ⟨cS, hcS⟩ := schur_lemma hirr S_U hSU_equiv
  have hcS_ne : cS ≠ 0 := by
    intro hc0
    apply hS_ne
    ext v
    have hv_mem : v ∈ hmul.U ⊔ hmul.W := hmul.hsup ▸ Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv_mem
    have hSu : S u = 0 := by
      have h1 := LinearMap.congr_fun hcS (hmul.iso ⟨u, hu⟩)
      simp only [S_U, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, Submodule.coe_subtype, hc0, zero_smul,
        LinearMap.zero_apply] at h1
      exact h1
    have hSw : S w = 0 := by
      have h1 := LinearMap.congr_fun hSW_zero ⟨w, hw⟩
      simpa [S_W] using h1
    simp [map_add, hSu, hSw]
  let T_U : V₃ →ₗ[ℂ] V₃ := (T.comp hmul.U.subtype).comp hmul.iso.symm.toLinearMap
  have hTU_equiv : ∀ g : G, T_U ∘ₗ ρ₃ g = ρ₃ g ∘ₗ T_U := by
    intro g
    ext x
    simp only [T_U, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]
    have hiso_symm : ∀ y : V₃,
        hmul.iso.symm (ρ₃ g y) = ⟨ρ g (hmul.iso.symm y).1, hmul.hU_inv g _ (hmul.iso.symm y).2⟩ := by
      intro y
      apply hmul.iso.injective
      rw [LinearEquiv.apply_symm_apply, hmul.hiso_equiv, LinearEquiv.apply_symm_apply]
    rw [hiso_symm]
    exact LinearMap.congr_fun (hT g) (hmul.iso.symm x).1
  obtain ⟨cT, hcT⟩ := schur_lemma hirr T_U hTU_equiv
  refine ⟨cT / cS, fun v => ?_⟩
  have hv_mem : v ∈ hmul.U ⊔ hmul.W := hmul.hsup ▸ Submodule.mem_top
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv_mem
  have hSu : S u = cS • hmul.iso ⟨u, hu⟩ := by
    have h1 := LinearMap.congr_fun hcS (hmul.iso ⟨u, hu⟩)
    simpa [S_U] using h1
  have hTu : T u = cT • hmul.iso ⟨u, hu⟩ := by
    have h1 := LinearMap.congr_fun hcT (hmul.iso ⟨u, hu⟩)
    simpa [T_U] using h1
  have hSw : S w = 0 := by
    have h1 := LinearMap.congr_fun hSW_zero ⟨w, hw⟩
    simpa [S_W] using h1
  have hTw : T w = 0 := by
    have h1 := LinearMap.congr_fun hTW_zero ⟨w, hw⟩
    simpa [T_W] using h1
  simp only [map_add, hTu, hTw, hSu, hSw, add_zero, smul_smul]
  rw [div_mul_cancel₀ _ hcS_ne]

/-- **Wigner-Eckart theorem (spherical tensor operator & Clebsch-Gordan factorization)**:
For `G`-representations `ρ₁, ρ₂, ρ₃` where `ρ₃` is finite-dimensional irreducible and
`ρ₁.tprod ρ₂` has multiplicity at most 1 for `ρ₃`, any `G`-equivariant spherical tensor
operator `T : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] V₃` is a scalar multiple `r • CG` of any fixed nonzero
`G`-equivariant Clebsch-Gordan coupling `CG : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] V₃`. -/
theorem wigner_eckart_tensor {G V₁ V₂ V₃ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup V₃] [Module ℂ V₃]
    [FiniteDimensional ℂ V₃]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ₃ : Representation ℂ G V₃}
    (hirr : IsIrreducible ρ₃)
    (hmul : HasMultiplicityOne (ρ₁.tprod ρ₂) ρ₃)
    (T CG : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] V₃)
    (hT : ∀ g : G, ∀ v : V₁, ∀ w : V₂, T (ρ₁ g v) (ρ₂ g w) = ρ₃ g (T v w))
    (hCG : ∀ g : G, ∀ v : V₁, ∀ w : V₂, CG (ρ₁ g v) (ρ₂ g w) = ρ₃ g (CG v w))
    (hCG_ne : CG ≠ 0) :
    ∃ r : ℂ, ∀ v : V₁, ∀ w : V₂, T v w = r • CG v w := by
  let T_tens : V₁ ⊗[ℂ] V₂ →ₗ[ℂ] V₃ := TensorProduct.lift T
  let CG_tens : V₁ ⊗[ℂ] V₂ →ₗ[ℂ] V₃ := TensorProduct.lift CG
  have hT_equiv : ∀ g : G, T_tens ∘ₗ (ρ₁.tprod ρ₂) g = ρ₃ g ∘ₗ T_tens := by
    intro g
    apply TensorProduct.ext'
    intro v w
    simp [T_tens, Representation.tprod_apply, hT g v w]
  have hCG_equiv : ∀ g : G, CG_tens ∘ₗ (ρ₁.tprod ρ₂) g = ρ₃ g ∘ₗ CG_tens := by
    intro g
    apply TensorProduct.ext'
    intro v w
    simp [CG_tens, Representation.tprod_apply, hCG g v w]
  have hCG_tens_ne : CG_tens ≠ 0 := by
    intro h0
    apply hCG_ne
    ext v w
    have h1 := LinearMap.congr_fun h0 (v ⊗ₜ[ℂ] w)
    simpa [CG_tens] using h1
  obtain ⟨r, hr⟩ := wigner_eckart_of_multiplicity_one hirr hmul T_tens CG_tens
    hT_equiv hCG_equiv hCG_tens_ne
  refine ⟨r, fun v w => ?_⟩
  have h1 := hr (v ⊗ₜ[ℂ] w)
  simpa [T_tens, CG_tens] using h1

/-- **Wigner-Eckart theorem (matrix element factorization)**:
In an inner-product space `V₃`, every matrix element `⟨ψ, T v w⟩` of a `G`-equivariant
spherical tensor operator `T` factorizes as a reduced matrix element `r` (independent of
`v`, `w`, and `ψ`) times the universal Clebsch-Gordan coefficient `⟨ψ, CG v w⟩`. -/
theorem wigner_eckart_matrix_element {G V₁ V₂ V₃ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    [NormedAddCommGroup V₃] [InnerProductSpace ℂ V₃]
    [FiniteDimensional ℂ V₃]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ₃ : Representation ℂ G V₃}
    (hirr : IsIrreducible ρ₃)
    (hmul : HasMultiplicityOne (ρ₁.tprod ρ₂) ρ₃)
    (T CG : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] V₃)
    (hT : ∀ g : G, ∀ v : V₁, ∀ w : V₂, T (ρ₁ g v) (ρ₂ g w) = ρ₃ g (T v w))
    (hCG : ∀ g : G, ∀ v : V₁, ∀ w : V₂, CG (ρ₁ g v) (ρ₂ g w) = ρ₃ g (CG v w))
    (hCG_ne : CG ≠ 0) :
    ∃ r : ℂ, ∀ (ψ : V₃) (v : V₁) (w : V₂),
      @inner ℂ V₃ _ ψ (T v w) = r * @inner ℂ V₃ _ ψ (CG v w) := by
  obtain ⟨r, hr⟩ := wigner_eckart_tensor hirr hmul T CG hT hCG hCG_ne
  refine ⟨r, fun ψ v w => ?_⟩
  rw [hr v w, inner_smul_right]

end WignerEckart
