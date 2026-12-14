/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.RingTheory.Flat.Basic

/-!
# Flat Base Change Theorems

This file formalizes flat base change for homology and `Hom`:

* `FlatBaseChange.extendScalars_preservesHomology`: for a flat `R`-algebra `S`, the base change
  functor `ModuleCat.extendScalars (algebraMap R S)` preserves exactness and homology.
* `FlatBaseChange.flat_base_change_homology_iso` and `FlatBaseChange.flat_base_change_homology`:
  for any homological complex `C` of `R`-modules (in particular, any chain or cochain complex),
  `H_n(C ⊗_R S) ≃ₗ[S] S ⊗_R H_n(C)`.
* `FlatBaseChange.flat_base_change_hom`: for any flat `R`-algebra `S`, finitely presented
  `R`-module `M`, and `R`-module `N`, `(S ⊗[R] (M →ₗ[R] N)) ≃ₗ[S] (S ⊗[R] M →ₗ[S] S ⊗[R] N)`.
-/

@[expose] public section

namespace FlatBaseChange

open CategoryTheory TensorProduct

universe u v

section Homology

variable {R : Type u} {S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- For a flat `R`-algebra `S`, `ModuleCat.extendScalars (algebraMap R S)` preserves exactness
of short complexes of `R`-modules. -/
theorem extendScalars_preserves_exact (SC : ShortComplex (ModuleCat.{u} R)) (hSC : SC.Exact) :
    (SC.map (ModuleCat.extendScalars (algebraMap R S))).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hSC ⊢
  let S' := (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)
  let e : S' ≃ₗ[R] S :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r s => by
        let sS : S := s
        exact (Algebra.smul_def r sS).symm }
  have hflat : Module.Flat R S' := Module.Flat.of_linearEquiv e
  exact @Module.Flat.lTensor_exact R S' _ _ _ hflat _ _ _ _ _ _ _ _ _ SC.f.hom SC.g.hom hSC

/-- For a flat `R`-algebra `S`, the extension-of-scalars functor
`ModuleCat.extendScalars (algebraMap R S)` preserves homology. -/
noncomputable instance extendScalars_preservesHomology :
    (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ extendScalars_preserves_exact

/-- **Flat base change for homology (categorical)**: for any homological complex `C` of
`R`-modules and any flat `R`-algebra `S`, the homology of `C ⊗_R S` in degree `i` is
isomorphic in `ModuleCat S` to `S ⊗_R H_i(C)`. -/
noncomputable def flat_base_change_homology_iso
    {ι : Type v} {c : ComplexShape ι} (C : HomologicalComplex (ModuleCat.{u} R) c) (i : ι) :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c |>.obj C).homology i ≅
      (ModuleCat.extendScalars (algebraMap R S)).obj (C.homology i) :=
  (C.sc i).mapHomologyIso (ModuleCat.extendScalars (algebraMap R S))

/-- **Flat base change for homology**: for any homological complex `C` of `R`-modules (in
particular any chain complex) and any flat `R`-algebra `S`, there is an `S`-linear isomorphism
`H_i(C ⊗_R S) ≃ₗ[S] S ⊗_R H_i(C)`. -/
noncomputable def flat_base_change_homology
    {ι : Type v} {c : ComplexShape ι} (C : HomologicalComplex (ModuleCat.{u} R) c) (i : ι) :
    (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c |>.obj C).homology i) ≃ₗ[S]
      ((ModuleCat.extendScalars (algebraMap R S)).obj (C.homology i)) :=
  (flat_base_change_homology_iso (S := S) C i).toLinearEquiv

end Homology

section Hom

variable {R : Type u} {S : Type*} {M N : Type*}
  [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
  [AddCommGroup N] [Module R N]

/-- **Flat base change for `Hom`**: for a flat `R`-algebra `S`, a finitely presented `R`-module
`M`, and any `R`-module `N`, there is a canonical `S`-linear isomorphism
`(S ⊗[R] (M →ₗ[R] N)) ≃ₗ[S] (S ⊗[R] M →ₗ[S] S ⊗[R] N)`. -/
noncomputable def flat_base_change_hom :
    (S ⊗[R] (M →ₗ[R] N)) ≃ₗ[S] (S ⊗[R] M →ₗ[S] S ⊗[R] N) :=
  (Module.FinitePresentation.isBaseChange_map R M N S).equiv

@[simp]
theorem flat_base_change_hom_tmul (s : S) (f : M →ₗ[R] N) :
    flat_base_change_hom (R := R) (S := S) (M := M) (N := N) (s ⊗ₜ[R] f) =
      s • f.baseChange S :=
  IsBaseChange.equiv_tmul _ s f

end Hom

end FlatBaseChange
