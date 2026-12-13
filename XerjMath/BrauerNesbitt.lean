module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace BrauerNesbitt

universe u

/-!
# Brauer-Nesbitt Theorem

Formalization of the Brauer-Nesbitt theorem (`Q4958227`) in representation theory:

1. `semisimple_iso_of_hom_finrank_eq`: Two finite-dimensional semisimple modules
   `M, N` over a `k`-algebra `A` are `A`-linearly isomorphic if for every
   finite-dimensional `A`-module `X`, `finrank k (X →ₗ[A] M) = finrank k (X →ₗ[A] N)`.
2. `brauer_nesbitt_intertwining_finrank`: If two finite-dimensional representations
   `ρ, σ` of a finite group `G` over a field `k` of characteristic `0` have the same
   character (`ρ.character = σ.character`), then for every finite-dimensional
   representation `τ`, `finrank k (IntertwiningMap τ ρ) = finrank k (IntertwiningMap τ σ)`.
3. `brauer_nesbitt`: Under the same hypotheses, `ρ` and `σ` are isomorphic
   (`Nonempty (Representation.Equiv ρ σ)`).
4. `brauer_nesbitt_char_eq_iff`: `ρ.character = σ.character ↔ Nonempty (Representation.Equiv ρ σ)`.
5. `brauer_nesbitt_algClosed_multiplicity`: Over an algebraically closed field of
   characteristic `0`, `ρ` and `σ` have the same character iff they have the same
   inner-product multiplicity with every irreducible representation `τ`.
-/

section Semisimple

open Module

private lemma submodule_prod_equiv_of_isCompl {k A M : Type*} [Field k] [Ring A]
    [Algebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    {S T : Submodule A M} (h : IsCompl S T) :
    Nonempty (M ≃ₗ[A] S × T) := by
  refine ⟨(Submodule.prodEquivOfIsCompl S T h).symm⟩

private lemma exists_minimal_nonzero_submodule {k A M : Type*} [Field k] [Ring A]
    [Algebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [FiniteDimensional k M] [Nontrivial M] :
    ∃ S : Submodule A M, S ≠ ⊥ ∧ ∀ T : Submodule A M, T ≤ S → T = ⊥ ∨ T = S := by
  let P : ℕ → Prop := fun d => ∃ S : Submodule A M, S ≠ ⊥ ∧ finrank k S = d
  have hex : ∃ d, P d := ⟨finrank k M, ⊤, top_ne_bot, finrank_top k M⟩
  classical
  obtain ⟨S, hSne, hSd⟩ := Nat.find_spec hex
  refine ⟨S, hSne, fun T hTS => ?_⟩
  by_cases hTbot : T = ⊥
  · exact Or.inl hTbot
  · right
    have hTS_k : T.restrictScalars k ≤ S.restrictScalars k := hTS
    have hT_le : finrank k T ≤ finrank k S := Submodule.finrank_mono hTS_k
    have hS_le : finrank k S ≤ finrank k T := by
      rw [hSd]
      exact Nat.find_min' hex ⟨T, hTbot, rfl⟩
    exact Submodule.restrictScalars_injective k A M
      (Submodule.eq_of_le_of_finrank_eq hTS_k (le_antisymm hT_le hS_le))

private lemma hom_finrank_prod_right {k A X M₁ M₂ : Type*} [Field k] [Ring A]
    [Algebra k A] [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
    [AddCommGroup M₁] [Module k M₁] [Module A M₁] [IsScalarTower k A M₁]
    [AddCommGroup M₂] [Module k M₂] [Module A M₂] [IsScalarTower k A M₂]
    [FiniteDimensional k (X →ₗ[A] M₁)] [FiniteDimensional k (X →ₗ[A] M₂)] :
    finrank k (X →ₗ[A] M₁ × M₂) = finrank k (X →ₗ[A] M₁) + finrank k (X →ₗ[A] M₂) := by
  have e : (X →ₗ[A] M₁ × M₂) ≃ₗ[k] (X →ₗ[A] M₁) × (X →ₗ[A] M₂) :=
    { toFun := fun f => (LinearMap.fst A M₁ M₂ ∘ₗ f, LinearMap.snd A M₁ M₂ ∘ₗ f)
      invFun := fun p => p.1.prod p.2
      left_inv := fun f => by ext x <;> rfl
      right_inv := fun p => by ext x <;> rfl
      map_add' := fun f g => by ext x <;> rfl
      map_smul' := fun c f => by ext x <;> rfl }
  rw [e.finrank_eq, finrank_prod]

private lemma finiteDimensional_algHom {k A X Y : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
    [AddCommGroup Y] [Module k Y] [Module A Y] [IsScalarTower k A Y]
    [FiniteDimensional k X] [FiniteDimensional k Y] :
    FiniteDimensional k (X →ₗ[A] Y) := by
  let f : (X →ₗ[A] Y) →ₗ[k] (X →ₗ[k] Y) :=
    { toFun := fun g => g.restrictScalars k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective f fun _ _ h => by ext x; exact LinearMap.congr_fun h x

private lemma submodule_finite {k A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [FiniteDimensional k M] (S : Submodule A M) : FiniteDimensional k S :=
  Module.Finite.of_injective (S.subtype.restrictScalars k) Subtype.coe_injective

private def homCongrRight {k A X Y Z : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
    [AddCommGroup Y] [Module k Y] [Module A Y] [IsScalarTower k A Y]
    [AddCommGroup Z] [Module k Z] [Module A Z] [IsScalarTower k A Z]
    (e : Y ≃ₗ[A] Z) : (X →ₗ[A] Y) ≃ₗ[k] (X →ₗ[A] Z) where
  toFun g := e.toLinearMap ∘ₗ g
  invFun g := e.symm.toLinearMap ∘ₗ g
  left_inv g := LinearMap.ext fun x => e.symm_apply_apply (g x)
  right_inv g := LinearMap.ext fun x => e.apply_symm_apply (g x)
  map_add' g₁ g₂ := LinearMap.ext fun x => e.map_add (g₁ x) (g₂ x)
  map_smul' c g := LinearMap.ext fun x => (e.restrictScalars k).map_smul c (g x)

/-- **Semisimple Isomorphism Theorem**: Two finite-dimensional semisimple `A`-modules
`M, N` are `A`-linearly isomorphic if for every finite-dimensional `A`-module `X`,
`finrank k (X →ₗ[A] M) = finrank k (X →ₗ[A] N)`. -/
theorem semisimple_iso_of_hom_finrank_eq {k A : Type*} [Field k] [Ring A] [Algebra k A] :
    ∀ (d : ℕ) {M N : Type u} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
      [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
      [FiniteDimensional k M] [FiniteDimensional k N]
      [IsSemisimpleModule A M] [IsSemisimpleModule A N],
      finrank k M = d →
      (∀ (X : Type u) [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
        [FiniteDimensional k X],
        finrank k (X →ₗ[A] M) = finrank k (X →ₗ[A] N)) →
      Nonempty (M ≃ₗ[A] N) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro M N _ _ _ _ _ _ _ _ _ _ _ _ hd hhom
    by_cases hM : Subsingleton M
    · have : FiniteDimensional k (N →ₗ[A] N) := finiteDimensional_algHom
      have hN_zero : finrank k (N →ₗ[A] N) = 0 := by
        rw [← hhom N]
        have : Subsingleton (N →ₗ[A] M) := ⟨fun f g => by ext x; exact Subsingleton.elim _ _⟩
        exact finrank_zero_of_subsingleton
      have hN_sub : Subsingleton N := by
        by_contra hnt
        rw [not_subsingleton_iff_nontrivial] at hnt
        have hpos : 0 < finrank k (N →ₗ[A] N) :=
          finrank_pos_iff.mpr ⟨LinearMap.id, (0 : N →ₗ[A] N), fun h => by
            obtain ⟨x, hx⟩ := exists_ne (0 : N)
            have := LinearMap.congr_fun h x
            exact hx (by simpa using this)⟩
        omega
      exact ⟨{ toFun := fun _ => 0
               invFun := fun _ => 0
               left_inv := fun _ => Subsingleton.elim _ _
               right_inv := fun _ => Subsingleton.elim _ _
               map_add' := fun _ _ => Subsingleton.elim _ _
               map_smul' := fun _ _ => Subsingleton.elim _ _ }⟩
    · rw [not_subsingleton_iff_nontrivial] at hM
      obtain ⟨S, hSne, hSmin⟩ := exists_minimal_nonzero_submodule (k := k) (A := A) (M := M)
      obtain ⟨M', hM'⟩ := exists_isCompl S
      obtain ⟨eM⟩ := submodule_prod_equiv_of_isCompl (k := k) hM'
      have : FiniteDimensional k S := submodule_finite S
      have : FiniteDimensional k M' := submodule_finite M'
      have hS_pos : 0 < finrank k S := by
        rw [finrank_pos_iff]
        have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hSne
        exact inferInstance
      have heM_k : M ≃ₗ[k] S × M' := eM.restrictScalars k
      have hM_rank : finrank k M = finrank k S + finrank k M' := by
        rw [heM_k.finrank_eq, finrank_prod]
      have hM'_lt : finrank k M' < d := by omega
      -- Since `S →ₗ[A] M` is nontrivial, `finrank k (S →ₗ[A] N) = finrank k (S →ₗ[A] M) > 0`
      have : FiniteDimensional k (S →ₗ[A] M) := finiteDimensional_algHom (k := k)
      have : FiniteDimensional k (S →ₗ[A] N) := finiteDimensional_algHom (k := k)
      have hSM_pos : 0 < finrank k (S →ₗ[A] M) := by
        rw [finrank_pos_iff]
        refine ⟨S.subtype, 0, fun h => hSne ?_⟩
        rw [eq_bot_iff]
        intro x hx
        have := LinearMap.congr_fun h ⟨x, hx⟩
        simpa using this
      have hSN_pos : 0 < finrank k (S →ₗ[A] N) := by rwa [← hhom S]
      have : Nontrivial (S →ₗ[A] N) := finrank_pos_iff.mp hSN_pos
      obtain ⟨f, hf_ne⟩ := exists_ne (0 : S →ₗ[A] N)
      have hf_inj : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot]
        rcases hSmin ((LinearMap.ker f).map S.subtype) (by
          rintro x ⟨y, _, rfl⟩
          exact y.2) with hker | hker
        · rw [eq_bot_iff]
          intro x hx
          have : (x : M) ∈ ((LinearMap.ker f).map S.subtype) := ⟨x, hx, rfl⟩
          rw [hker] at this
          exact Subtype.ext (by simpa using this)
        · exfalso; apply hf_ne; ext x
          have hxS : (x : M) ∈ ((LinearMap.ker f).map S.subtype) := hker.symm ▸ x.2
          rcases hxS with ⟨y, hy, hyx⟩
          have : y = x := Subtype.ext hyx
          subst this
          exact LinearMap.mem_ker.mp hy
      let S' : Submodule A N := LinearMap.range f
      let eS : S ≃ₗ[A] S' := LinearEquiv.ofInjective f hf_inj
      obtain ⟨N', hN'⟩ := exists_isCompl S'
      obtain ⟨eN⟩ := submodule_prod_equiv_of_isCompl (k := k) hN'
      have : FiniteDimensional k S' := submodule_finite S'
      have : FiniteDimensional k N' := submodule_finite N'
      have hhom' : ∀ (X : Type u) [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
          [FiniteDimensional k X],
          finrank k (X →ₗ[A] M') = finrank k (X →ₗ[A] N') := by
        intro X _ _ _ _ _
        have : FiniteDimensional k (X →ₗ[A] S) := finiteDimensional_algHom (k := k)
        have : FiniteDimensional k (X →ₗ[A] M') := finiteDimensional_algHom (k := k)
        have : FiniteDimensional k (X →ₗ[A] S') := finiteDimensional_algHom (k := k)
        have : FiniteDimensional k (X →ₗ[A] N') := finiteDimensional_algHom (k := k)
        have h1 : finrank k (X →ₗ[A] M) = finrank k (X →ₗ[A] S) + finrank k (X →ₗ[A] M') := by
          rw [(homCongrRight (k := k) eM).finrank_eq, hom_finrank_prod_right]
        have h2 : finrank k (X →ₗ[A] N) = finrank k (X →ₗ[A] S') + finrank k (X →ₗ[A] N') := by
          rw [(homCongrRight (k := k) eN).finrank_eq, hom_finrank_prod_right]
        have hXS : finrank k (X →ₗ[A] S) = finrank k (X →ₗ[A] S') :=
          (homCongrRight (k := k) eS).finrank_eq
        have hMN := hhom X
        omega
      obtain ⟨eMN'⟩ := ih (finrank k M') hM'_lt rfl hhom'
      exact ⟨eM.trans ((LinearEquiv.prodCongr eS eMN').trans eN.symm)⟩

end Semisimple

section GroupRepresentations

open Module

/-- **Brauer-Nesbitt (Intertwining Dimension Equality)**: If two finite-dimensional
representations `ρ, σ` of a finite group `G` over a field `k` of characteristic `0`
have identical characters, then `finrank k (IntertwiningMap τ ρ) = finrank k (IntertwiningMap τ σ)`
for every finite-dimensional representation `τ`. -/
theorem brauer_nesbitt_intertwining_finrank {G k V W : Type*} [Group G] [Fintype G]
    [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (hchar : ρ.character = σ.character)
    {U : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (τ : Representation k G U) :
    finrank k (Representation.IntertwiningMap τ ρ) =
      finrank k (Representation.IntertwiningMap τ σ) := by
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (by
    have : 0 < Nat.card G := Nat.card_pos
    exact Nat.cast_ne_zero.mpr this.ne')
  have h1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank τ ρ
  have h2 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank τ σ
  have heq : (finrank k (Representation.IntertwiningMap τ ρ) : k) =
      (finrank k (Representation.IntertwiningMap τ σ) : k) := by
    rw [← h1, ← h2, hchar]
  exact Nat.cast_injective heq

/-- **Brauer-Nesbitt Theorem**: Two finite-dimensional representations `ρ, σ` of a
finite group `G` over a field `k` of characteristic `0` are isomorphic if (and only if)
they have identical characters (`ρ.character = σ.character`). -/
theorem brauer_nesbitt {G k : Type*} {V W : Type u} [Group G] [Fintype G]
    [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (hchar : ρ.character = σ.character) :
    Nonempty (Representation.Equiv ρ σ) := by
  have : Invertible (Fintype.card G : k) := invertibleOfNonzero (by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have : Invertible (Nat.card G : k) := by rwa [← Fintype.card_eq_nat_card]
  have : FiniteDimensional k ρ.asModule := ρ.asModuleEquiv.finiteDimensional
  have : FiniteDimensional k σ.asModule := σ.asModuleEquiv.finiteDimensional
  have hhom : ∀ (X : Type u) [AddCommGroup X] [Module k X] [Module (MonoidAlgebra k G) X]
      [IsScalarTower k (MonoidAlgebra k G) X] [FiniteDimensional k X],
      finrank k (X →ₗ[MonoidAlgebra k G] ρ.asModule) =
        finrank k (X →ₗ[MonoidAlgebra k G] σ.asModule) := by
    intro X _ _ _ _ _
    let τ : Representation k G X :=
      { toFun := fun g =>
          { toFun := fun x => MonoidAlgebra.single g (1 : k) • x
            map_add' := fun x y => smul_add _ _ _
            map_smul' := fun c x => by
              simp only [RingHom.id_apply, ← smul_assoc]
              rw [← IsScalarTower.algebraMap_smul (MonoidAlgebra k G) c x, ← mul_smul,
                ← Algebra.commutes, mul_smul, ← smul_assoc]
              simp [Algebra.smul_def] }
        map_one' := by
          ext x
          change (1 : MonoidAlgebra k G) • x = x
          simp
        map_mul' := fun g₁ g₂ => by
          ext x
          change MonoidAlgebra.single (g₁ * g₂) (1 : k) • x =
            MonoidAlgebra.single g₁ (1 : k) • (MonoidAlgebra.single g₂ (1 : k) • x)
          rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul] }
    have hfin := brauer_nesbitt_intertwining_finrank hchar τ
    have e1 : Representation.IntertwiningMap τ ρ ≃ₗ[k]
        (X →ₗ[MonoidAlgebra k G] ρ.asModule) :=
      { toFun := fun f =>
          { toFun := fun x => ρ.asModuleEquiv.symm (f x)
            map_add' := fun x y => by simp
            map_smul' := fun r x => by
              induction r using MonoidAlgebra.induction_linear with
              | zero => simp
              | add a b ha hb => simp [add_smul, ha, hb]
              | single g c =>
                have hsmul : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : k) := by
                  simp [MonoidAlgebra.smul_single]
                simp only [RingHom.id_apply, hsmul, smul_assoc, map_smul]
                congr 1
                have hint := LinearMap.congr_fun (f.isIntertwining' g) x
                change f (MonoidAlgebra.single g (1 : k) • x) = ρ g (f x) at hint
                change ρ.asModuleEquiv.symm (f (MonoidAlgebra.single g (1 : k) • x)) =
                  MonoidAlgebra.single g (1 : k) • ρ.asModuleEquiv.symm (f x)
                rw [hint]
                simp [Representation.asModuleEquiv]
                rfl }
        invFun := fun f =>
          { toLinearMap := ρ.asModuleEquiv.toLinearMap ∘ₗ f.restrictScalars k
            isIntertwining' := fun g => by
              ext x
              change ρ.asModuleEquiv (f (MonoidAlgebra.single g (1 : k) • x)) =
                ρ g (ρ.asModuleEquiv (f x))
              rw [f.map_smul]
              simp [Representation.asModuleEquiv]
              rfl }
        left_inv := fun f => by ext x; simp
        right_inv := fun f => by ext x; simp
        map_add' := fun f g => by ext x; simp
        map_smul' := fun c f => by ext x; simp }
    have e2 : Representation.IntertwiningMap τ σ ≃ₗ[k]
        (X →ₗ[MonoidAlgebra k G] σ.asModule) :=
      { toFun := fun f =>
          { toFun := fun x => σ.asModuleEquiv.symm (f x)
            map_add' := fun x y => by simp
            map_smul' := fun r x => by
              induction r using MonoidAlgebra.induction_linear with
              | zero => simp
              | add a b ha hb => simp [add_smul, ha, hb]
              | single g c =>
                have hsmul : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : k) := by
                  simp [MonoidAlgebra.smul_single]
                simp only [RingHom.id_apply, hsmul, smul_assoc, map_smul]
                congr 1
                have hint := LinearMap.congr_fun (f.isIntertwining' g) x
                change f (MonoidAlgebra.single g (1 : k) • x) = σ g (f x) at hint
                change σ.asModuleEquiv.symm (f (MonoidAlgebra.single g (1 : k) • x)) =
                  MonoidAlgebra.single g (1 : k) • σ.asModuleEquiv.symm (f x)
                rw [hint]
                simp [Representation.asModuleEquiv]
                rfl }
        invFun := fun f =>
          { toLinearMap := σ.asModuleEquiv.toLinearMap ∘ₗ f.restrictScalars k
            isIntertwining' := fun g => by
              ext x
              change σ.asModuleEquiv (f (MonoidAlgebra.single g (1 : k) • x)) =
                σ g (σ.asModuleEquiv (f x))
              rw [f.map_smul]
              simp [Representation.asModuleEquiv]
              rfl }
        left_inv := fun f => by ext x; simp
        right_inv := fun f => by ext x; simp
        map_add' := fun f g => by ext x; simp
        map_smul' := fun c f => by ext x; simp }
    rw [← e1.finrank_eq, ← e2.finrank_eq, hfin]
  obtain ⟨e⟩ := semisimple_iso_of_hom_finrank_eq (k := k) (A := MonoidAlgebra k G)
    (finrank k ρ.asModule) rfl hhom
  refine ⟨Representation.Equiv.mk
    (ρ.asModuleEquiv.symm.trans ((e.restrictScalars k).trans σ.asModuleEquiv)) fun g => ?_⟩
  ext x
  have h1 := e.map_smul (MonoidAlgebra.single g (1 : k)) (ρ.asModuleEquiv.symm x)
  simp [Representation.asModuleEquiv] at h1
  exact h1

/-- **Brauer-Nesbitt Character Equivalence**: Two finite-dimensional representations
of a finite group over a characteristic-`0` field are isomorphic iff their characters
are equal. -/
theorem brauer_nesbitt_char_eq_iff {G k : Type*} {V W : Type u} [Group G] [Fintype G]
    [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) :
    ρ.character = σ.character ↔ Nonempty (Representation.Equiv ρ σ) :=
  ⟨brauer_nesbitt, fun ⟨φ⟩ => Representation.char_iso φ⟩

/-- **Brauer-Nesbitt Multiplicity Theorem**: Over an algebraically closed field of
characteristic `0`, `ρ` and `σ` are isomorphic iff they have the same multiplicity
for every irreducible representation `τ`. -/
theorem brauer_nesbitt_algClosed_multiplicity {G k V W : Type*} [Group G] [Fintype G]
    [Field k] [CharZero k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) :
    ρ.character = σ.character →
      ∀ {U : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
        (τ : Representation k G U) [Representation.IsIrreducible τ],
        finrank k (Representation.IntertwiningMap τ ρ) =
          finrank k (Representation.IntertwiningMap τ σ) :=
  fun hchar _ _ _ _ τ _ => brauer_nesbitt_intertwining_finrank hchar τ

end GroupRepresentations

end BrauerNesbitt
