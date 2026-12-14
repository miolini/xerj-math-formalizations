/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.VectorBundle.Basic

/-!
# Swan's Theorem (Serre-Swan Theorem)

For a compact Hausdorff space `X`, this file formalizes both directions of Swan's theorem:

1. **Vector bundle → finitely generated projective `C(X, ℝ)`-module** (`Part A`):
   * `SwanTheorem.BundleSection`: the `C(X, ℝ)`-module of continuous global sections of a real
     vector bundle `E` over `X` with finite-dimensional fiber `F`.
   * Using a finite trivializing cover and a subordinate `PartitionOfUnity` (with `√(ρ i)` weights),
     we construct `C(X, ℝ)`-linear maps `sectionEmbed` and `sectionRetract` into/from a free
     finite-rank `C(X, ℝ)`-module `Fin m × Fin r → C(X, ℝ)` with `sectionRetract ∘ sectionEmbed = id`.
   * `SwanTheorem.swan_sections_projective` and `SwanTheorem.swan_sections_finite`:
     `BundleSection X F E` is a finitely generated projective `C(X, ℝ)`-module, and
     `sectionEmbed ∘ sectionRetract` is an idempotent endomorphism (`P^2 = P`) onto a summand
     isomorphic to `BundleSection X F E`.

2. **Idempotent matrix over `C(X, ℝ)` → locally trivial vector bundle** (`Part B`):
   * `SwanTheorem.IdempotentSubbundle`: for `P : Matrix (Fin N) (Fin N) C(X, ℝ)` with `P * P = P`,
     the subspace `{ p : X × (Fin N → ℝ) // (P_x) *ᵥ p.2 = p.2 }`.
   * `SwanTheorem.idempotentSubbundle_locally_trivial`: at every `x₀ : X`, there exist an open
     neighborhood `U` of `x₀`, a rank `r`, and a fiberwise `ℝ`-linear homeomorphism
     `{ p : IdempotentSubbundle P // p.1 ∈ U } ≃ₜ U × (Fin r → ℝ)`.
   * `SwanTheorem.idempotentSubbundle_sections_equiv`: the `C(X, ℝ)`-module of continuous
     sections of `IdempotentSubbundle P` is `C(X, ℝ)`-linearly isomorphic to the projective
     module `{ v : Fin N → C(X, ℝ) | P_lin v = v }`.
-/

@[expose] public section

namespace SwanTheorem

open Bundle TopologicalSpace Set Finset

section SectionsModule

variable {X : Type*} [TopologicalSpace X]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : X → Type*} [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
variable [FiberBundle F E] [VectorBundle ℝ F E]

/-- A continuous global section of a real vector bundle `E` over `X`. -/
structure BundleSection (X : Type*) [TopologicalSpace X]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : X → Type*) [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] where
  toFun : (x : X) → E x
  continuous_toFun : Continuous (fun x => TotalSpace.mk x (toFun x) : X → TotalSpace F E)

instance : CoeFun (BundleSection X F E) (fun _ => (x : X) → E x) :=
  ⟨BundleSection.toFun⟩

omit [FiberBundle F E] [VectorBundle ℝ F E] in
@[ext]
lemma BundleSection.ext {s₁ s₂ : BundleSection X F E} (h : ∀ x, s₁ x = s₂ x) : s₁ = s₂ := by
  cases s₁; cases s₂; congr; exact funext h

omit [NormedSpace ℝ F] [(x : X) → Module ℝ (E x)] [VectorBundle ℝ F E] in
/-- Local continuity criterion for a section `s : (x : X) → E x` via `trivializationAt`. -/
lemma continuous_totalSpace_mk_iff (s : (x : X) → E x) :
    Continuous (fun x => TotalSpace.mk x (s x) : X → TotalSpace F E) ↔
      ∀ x₀ : X, ContinuousAt
        (fun x => (trivializationAt F E x₀ (TotalSpace.mk x (s x))).2) x₀ := by
  constructor
  · intro hs x₀
    let e := trivializationAt F E x₀
    have hmem : TotalSpace.mk x₀ (s x₀) ∈ e.source := by
      rw [e.mem_source]
      exact mem_baseSet_trivializationAt F E x₀
    have he : ContinuousAt (fun p : TotalSpace F E => e p) (TotalSpace.mk x₀ (s x₀)) :=
      e.continuousOn.continuousAt (e.open_source.mem_nhds hmem)
    have hcont : ContinuousAt (fun x => e (TotalSpace.mk x (s x))) x₀ :=
      he.comp (x := x₀) hs.continuousAt
    exact continuousAt_snd.comp hcont
  · intro hloc
    rw [continuous_iff_continuousAt]
    intro x₀
    let e := trivializationAt F E x₀
    have hmem : TotalSpace.mk x₀ (s x₀) ∈ e.source := by
      rw [e.mem_source]
      exact mem_baseSet_trivializationAt F E x₀
    have hbase : e.baseSet ∈ nhds x₀ := e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀)
    have h_ev : (fun x => (TotalSpace.mk x (s x) : TotalSpace F E)) =ᶠ[nhds x₀]
        (fun x => e.symm x (e (TotalSpace.mk x (s x))).2) := by
      filter_upwards [hbase] with x hx
      have hsrc : TotalSpace.mk x (s x) ∈ e.source := by rwa [e.mem_source]
      exact TotalSpace.ext rfl (heq_of_eq (e.symm_apply_apply_mk hx (s x)).symm)
    refine ContinuousAt.congr ?_ h_ev.symm
    have h_pair : ContinuousAt (fun x => (x, (e (TotalSpace.mk x (s x))).2)) x₀ :=
      continuousAt_id.prodMk (hloc x₀)
    have h_target : (x₀, (e (TotalSpace.mk x₀ (s x₀))).2) ∈ e.baseSet ×ˢ Set.univ :=
      ⟨mem_baseSet_trivializationAt F E x₀, Set.mem_univ _⟩
    exact (e.continuousOn_symm.continuousAt
      ((e.open_baseSet.prod isOpen_univ).mem_nhds h_target)).comp (x := x₀) h_pair

private lemma trivialization_snd_zero (x₀ x : X) (hx : x ∈ (trivializationAt F E x₀).baseSet) :
    (trivializationAt F E x₀ (TotalSpace.mk x (0 : E x))).2 = 0 :=
  (trivializationAt F E x₀).linear ℝ hx |>.map_zero

private lemma trivialization_snd_add (x₀ x : X) (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (u v : E x) :
    (trivializationAt F E x₀ (TotalSpace.mk x (u + v))).2 =
      (trivializationAt F E x₀ (TotalSpace.mk x u)).2 +
        (trivializationAt F E x₀ (TotalSpace.mk x v)).2 :=
  (trivializationAt F E x₀).linear ℝ hx |>.map_add u v

private lemma trivialization_snd_smul (x₀ x : X) (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (c : ℝ) (u : E x) :
    (trivializationAt F E x₀ (TotalSpace.mk x (c • u))).2 =
      c • (trivializationAt F E x₀ (TotalSpace.mk x u)).2 :=
  (trivializationAt F E x₀).linear ℝ hx |>.map_smul c u

noncomputable instance : Zero (BundleSection X F E) where
  zero :=
    { toFun := fun _ => 0
      continuous_toFun := by
        rw [continuous_totalSpace_mk_iff]
        intro x₀
        have h_ev : (fun x => (trivializationAt F E x₀ (TotalSpace.mk x 0)).2) =ᶠ[nhds x₀] 0 := by
          filter_upwards [(trivializationAt F E x₀).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt F E x₀)] with x hx
          exact trivialization_snd_zero x₀ x hx
        exact continuousAt_const.congr h_ev.symm }

noncomputable instance : Add (BundleSection X F E) where
  add s₁ s₂ :=
    { toFun := fun x => s₁ x + s₂ x
      continuous_toFun := by
        rw [continuous_totalSpace_mk_iff]
        intro x₀
        have h1 := (continuous_totalSpace_mk_iff s₁.toFun).1 s₁.continuous_toFun x₀
        have h2 := (continuous_totalSpace_mk_iff s₂.toFun).1 s₂.continuous_toFun x₀
        have h_ev : (fun x => (trivializationAt F E x₀ (TotalSpace.mk x (s₁ x + s₂ x))).2) =ᶠ[nhds x₀]
            (fun x => (trivializationAt F E x₀ (TotalSpace.mk x (s₁ x))).2 +
              (trivializationAt F E x₀ (TotalSpace.mk x (s₂ x))).2) := by
          filter_upwards [(trivializationAt F E x₀).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt F E x₀)] with x hx
          exact trivialization_snd_add x₀ x hx (s₁ x) (s₂ x)
        exact (h1.add h2).congr h_ev.symm }

noncomputable instance : Neg (BundleSection X F E) where
  neg s :=
    { toFun := fun x => -s x
      continuous_toFun := by
        rw [continuous_totalSpace_mk_iff]
        intro x₀
        have h1 := (continuous_totalSpace_mk_iff s.toFun).1 s.continuous_toFun x₀
        have h_ev : (fun x => (trivializationAt F E x₀ (TotalSpace.mk x (-s x))).2) =ᶠ[nhds x₀]
            (fun x => -(trivializationAt F E x₀ (TotalSpace.mk x (s x))).2) := by
          filter_upwards [(trivializationAt F E x₀).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt F E x₀)] with x hx
          simpa using trivialization_snd_smul x₀ x hx (-1) (s x)
        exact h1.neg.congr h_ev.symm }

noncomputable instance : Sub (BundleSection X F E) where
  sub s₁ s₂ := s₁ + -s₂

noncomputable instance : SMul C(X, ℝ) (BundleSection X F E) where
  smul f s :=
    { toFun := fun x => f x • s x
      continuous_toFun := by
        rw [continuous_totalSpace_mk_iff]
        intro x₀
        have h1 := (continuous_totalSpace_mk_iff s.toFun).1 s.continuous_toFun x₀
        have hf := f.continuous.continuousAt (x := x₀)
        have h_ev : (fun x => (trivializationAt F E x₀ (TotalSpace.mk x (f x • s x))).2) =ᶠ[nhds x₀]
            (fun x => f x • (trivializationAt F E x₀ (TotalSpace.mk x (s x))).2) := by
          filter_upwards [(trivializationAt F E x₀).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt F E x₀)] with x hx
          exact trivialization_snd_smul x₀ x hx (f x) (s x)
        exact (hf.smul h1).congr h_ev.symm }

noncomputable instance : AddCommGroup (BundleSection X F E) where
  add_assoc a b c := by ext x; exact add_assoc (a x) (b x) (c x)
  zero_add a := by ext x; exact zero_add (a x)
  add_zero a := by ext x; exact add_zero (a x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel (a x)
  add_comm a b := by ext x; exact add_comm (a x) (b x)

noncomputable instance : Module C(X, ℝ) (BundleSection X F E) where
  one_smul s := by ext x; exact one_smul ℝ (s x)
  mul_smul f g s := by ext x; exact mul_smul (f x) (g x) (s x)
  smul_zero f := by ext x; exact smul_zero (f x)
  smul_add f s₁ s₂ := by ext x; exact smul_add (f x) (s₁ x) (s₂ x)
  add_smul f g s := by ext x; exact add_smul (f x) (g x) (s x)
  zero_smul s := by ext x; exact zero_smul ℝ (s x)

end SectionsModule

section SwanForward

open Classical

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {E : X → Type*} [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
variable [FiberBundle F E] [VectorBundle ℝ F E]

-- Helper: if `U` is open, `f : C(X, ℝ)` has `tsupport f ⊆ U`, and `g : X → F` is continuous
-- on `U`, then `x ↦ if x ∈ U then √(f x) • g x else 0` is continuous on all of `X`.
omit [CompactSpace X] [T2Space X] [FiniteDimensional ℝ F] in
private lemma continuous_sqrt_mul_local {f : C(X, ℝ)} (_hf_nonneg : ∀ x, 0 ≤ f x)
    {U : Set X} (hU : IsOpen U) (hsupp : tsupport f ⊆ U)
    {g : X → F} (hg : ContinuousOn g U) :
    Continuous (fun x => if x ∈ U then Real.sqrt (f x) • g x else 0) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : x₀ ∈ U
  · have h_ev : (fun x => if x ∈ U then Real.sqrt (f x) • g x else 0) =ᶠ[nhds x₀]
        (fun x => Real.sqrt (f x) • g x) := by
      filter_upwards [hU.mem_nhds hx₀] with x hx
      simp only [hx, ↓reduceIte]
    refine ContinuousAt.congr ?_ h_ev.symm
    exact (Real.continuous_sqrt.continuousAt.comp f.continuous.continuousAt).smul
      (hg.continuousAt (hU.mem_nhds hx₀))
  · have hx₀_supp : x₀ ∈ (tsupport f)ᶜ := fun h => hx₀ (hsupp h)
    have h_open_c : IsOpen (tsupport f)ᶜ := (isClosed_tsupport _).isOpen_compl
    have h_ev : (fun x => if x ∈ U then Real.sqrt (f x) • g x else 0) =ᶠ[nhds x₀] 0 := by
      filter_upwards [h_open_c.mem_nhds hx₀_supp] with x hx
      have hfx0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      split_ifs <;> simp [hfx0]
    exact continuousAt_const.congr h_ev.symm

/-- Helper: if `U = (trivializationAt F E x_i).baseSet`, `tsupport f ⊆ U`, and `g : C(X, F)`,
then `x ↦ if hx : x ∈ U then √(f x) • (e_i.symm x (g x)) else 0` is a continuous section. -/
noncomputable def localSectionFromMap (x_i : X) (f : C(X, ℝ)) (_hf_nonneg : ∀ x, 0 ≤ f x)
    (hsupp : tsupport f ⊆ (trivializationAt F E x_i).baseSet) (g : C(X, F)) :
    BundleSection X F E where
  toFun x := if hx : x ∈ (trivializationAt F E x_i).baseSet then
    Real.sqrt (f x) • ((trivializationAt F E x_i).symm x (g x)) else 0
  continuous_toFun := by
    rw [continuous_totalSpace_mk_iff]
    intro x₀
    let e := trivializationAt F E x_i
    let e₀ := trivializationAt F E x₀
    by_cases hx₀ : x₀ ∈ e.baseSet
    · have hU : e.baseSet ∩ e₀.baseSet ∈ nhds x₀ :=
        (e.open_baseSet.inter e₀.open_baseSet).mem_nhds
          ⟨hx₀, mem_baseSet_trivializationAt F E x₀⟩
      have h_ev : (fun x => (e₀ (TotalSpace.mk x (if hx : x ∈ e.baseSet then
            Real.sqrt (f x) • (e.symm x (g x)) else 0))).2) =ᶠ[nhds x₀]
          (fun x => Real.sqrt (f x) • (e₀ (TotalSpace.mk x (e.symm x (g x)))).2) := by
        filter_upwards [hU] with x ⟨hxe, hxe₀⟩
        simp only [hxe, ↓reduceDIte]
        exact trivialization_snd_smul x₀ x hxe₀ (Real.sqrt (f x)) (e.symm x (g x))
      refine ContinuousAt.congr ?_ h_ev.symm
      refine (Real.continuous_sqrt.continuousAt.comp f.continuous.continuousAt).smul ?_
      have h_symm : ContinuousOn (fun x => (TotalSpace.mk x (e.symm x (g x)) : TotalSpace F E)) e.baseSet :=
        e.continuousOn_symm.comp (continuous_id.prodMk g.continuous).continuousOn
          fun x hx => ⟨hx, Set.mem_univ _⟩
      have h_target : TotalSpace.mk x₀ (e.symm x₀ (g x₀)) ∈ e₀.source := by
        rw [e₀.mem_source]
        exact mem_baseSet_trivializationAt F E x₀
      have he₀ : ContinuousAt (fun p : TotalSpace F E => e₀ p) (TotalSpace.mk x₀ (e.symm x₀ (g x₀))) :=
        e₀.continuousOn.continuousAt (e₀.open_source.mem_nhds h_target)
      exact (continuousAt_snd.comp (he₀.comp (x := x₀)
        (h_symm.continuousAt (e.open_baseSet.mem_nhds hx₀))))
    · have hx₀_supp : x₀ ∈ (tsupport f)ᶜ := fun h => hx₀ (hsupp h)
      have hU : (tsupport f)ᶜ ∩ e₀.baseSet ∈ nhds x₀ :=
        ((isClosed_tsupport _).isOpen_compl.inter e₀.open_baseSet).mem_nhds
          ⟨hx₀_supp, mem_baseSet_trivializationAt F E x₀⟩
      have h_ev : (fun x => (e₀ (TotalSpace.mk x (if hx : x ∈ e.baseSet then
            Real.sqrt (f x) • (e.symm x (g x)) else 0))).2) =ᶠ[nhds x₀] 0 := by
        filter_upwards [hU] with x ⟨hx_c, hxe₀⟩
        have hfx0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx_c
        by_cases hxe : x ∈ e.baseSet
        · simp only [hxe, ↓reduceDIte, hfx0, Real.sqrt_zero, zero_smul]
          exact trivialization_snd_zero x₀ x hxe₀
        · simp only [hxe, ↓reduceDIte]
          exact trivialization_snd_zero x₀ x hxe₀
      exact continuousAt_const.congr h_ev.symm

/-- Given a finite trivializing cover `x_i : Fin m → X` and a subordinate `PartitionOfUnity`,
construct the `C(X, ℝ)`-linear embedding `BundleSection X F E →ₗ[C(X, ℝ)] (Fin m → C(X, F))`. -/
noncomputable def sectionEmbed {m : ℕ} (x_i : Fin m → X)
    (ρ : PartitionOfUnity (Fin m) X Set.univ)
    (hsub : ρ.IsSubordinate fun i => (trivializationAt F E (x_i i)).baseSet) :
    BundleSection X F E →ₗ[C(X, ℝ)] (Fin m → C(X, F)) where
  toFun s i :=
    ⟨fun x => if x ∈ (trivializationAt F E (x_i i)).baseSet then
        Real.sqrt (ρ i x) • ((trivializationAt F E (x_i i)) (TotalSpace.mk x (s x))).2
      else 0,
      by
        refine continuous_sqrt_mul_local (fun x => ρ.nonneg i x)
          (trivializationAt F E (x_i i)).open_baseSet (hsub i) ?_
        intro x hx
        have hmem : TotalSpace.mk x (s x) ∈ (trivializationAt F E (x_i i)).source := by
          rw [(trivializationAt F E (x_i i)).mem_source]
          exact hx
        have he : ContinuousWithinAt
            (fun p : TotalSpace F E => (trivializationAt F E (x_i i)) p)
            (trivializationAt F E (x_i i)).source (TotalSpace.mk x (s x)) :=
          (trivializationAt F E (x_i i)).continuousOn.continuousWithinAt hmem
        have hcont : ContinuousWithinAt
            (fun y => (trivializationAt F E (x_i i)) (TotalSpace.mk y (s y)))
            (trivializationAt F E (x_i i)).baseSet x :=
          he.comp (x := x) s.continuous_toFun.continuousWithinAt fun y hy => by
            rw [(trivializationAt F E (x_i i)).mem_source]; exact hy
        exact continuousAt_snd.comp_continuousWithinAt hcont⟩
  map_add' s₁ s₂ := by
    ext i x
    simp only [Pi.add_apply, FunLike.coe_add]
    change (if x ∈ (trivializationAt F E (x_i i)).baseSet then
        Real.sqrt (ρ i x) • ((trivializationAt F E (x_i i)) (TotalSpace.mk x (s₁ x + s₂ x))).2 else 0) =
      (if x ∈ (trivializationAt F E (x_i i)).baseSet then
        Real.sqrt (ρ i x) • ((trivializationAt F E (x_i i)) (TotalSpace.mk x (s₁ x))).2 else 0) +
      (if x ∈ (trivializationAt F E (x_i i)).baseSet then
        Real.sqrt (ρ i x) • ((trivializationAt F E (x_i i)) (TotalSpace.mk x (s₂ x))).2 else 0)
    by_cases hx : x ∈ (trivializationAt F E (x_i i)).baseSet
    · simp only [hx, ↓reduceIte]
      rw [trivialization_snd_add _ x hx, smul_add]
    · simp only [hx, ↓reduceIte, add_zero]
  map_smul' f s := by
    ext i x
    simp only [RingHom.id_apply, Pi.smul_apply]
    change (if x ∈ (trivializationAt F E (x_i i)).baseSet then
        Real.sqrt (ρ i x) • ((trivializationAt F E (x_i i)) (TotalSpace.mk x (f x • s x))).2 else 0) =
      f x • (if x ∈ (trivializationAt F E (x_i i)).baseSet then
        Real.sqrt (ρ i x) • ((trivializationAt F E (x_i i)) (TotalSpace.mk x (s x))).2 else 0)
    by_cases hx : x ∈ (trivializationAt F E (x_i i)).baseSet
    · simp only [hx, ↓reduceIte]
      rw [trivialization_snd_smul _ x hx, smul_comm]
    · simp only [hx, ↓reduceIte, smul_zero]

omit [CompactSpace X] [T2Space X] [FiniteDimensional ℝ F] in
private lemma bundleSection_sum_apply {m : ℕ} (h : Fin m → BundleSection X F E) (x : X) :
    (∑ i : Fin m, h i) x = ∑ i : Fin m, h i x := by
  have h_gen : ∀ (S : Finset (Fin m)), (∑ i ∈ S, h i) x = ∑ i ∈ S, h i x := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (h a) x + (∑ i ∈ S, h i) x = h a x + ∑ i ∈ S, h i x
      rw [ih]
  exact h_gen Finset.univ

/-- Given a finite trivializing cover `x_i : Fin m → X` and a subordinate `PartitionOfUnity`,
construct the `C(X, ℝ)`-linear retraction `(Fin m → C(X, F)) →ₗ[C(X, ℝ)] BundleSection X F E`. -/
noncomputable def sectionRetract {m : ℕ} (x_i : Fin m → X)
    (ρ : PartitionOfUnity (Fin m) X Set.univ)
    (hsub : ρ.IsSubordinate fun i => (trivializationAt F E (x_i i)).baseSet) :
    (Fin m → C(X, F)) →ₗ[C(X, ℝ)] BundleSection X F E where
  toFun g := ∑ i : Fin m, localSectionFromMap (x_i i) (ρ i) (fun x => ρ.nonneg i x) (hsub i) (g i)
  map_add' g₁ g₂ := by
    ext x
    rw [bundleSection_sum_apply]
    change _ = (∑ i : Fin m, localSectionFromMap (x_i i) (ρ i) (fun x => ρ.nonneg i x) (hsub i) (g₁ i)) x +
      (∑ i : Fin m, localSectionFromMap (x_i i) (ρ i) (fun x => ρ.nonneg i x) (hsub i) (g₂ i)) x
    rw [bundleSection_sum_apply, bundleSection_sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [localSectionFromMap]
    by_cases hx : x ∈ (trivializationAt F E (x_i i)).baseSet
    · simp only [hx, ↓reduceDIte, Pi.add_apply, FunLike.coe_add]
      rw [← (trivializationAt F E (x_i i)).symmₗ_apply (R := ℝ) hx, map_add,
        (trivializationAt F E (x_i i)).symmₗ_apply (R := ℝ) hx,
        (trivializationAt F E (x_i i)).symmₗ_apply (R := ℝ) hx, smul_add]
    · simp only [hx, ↓reduceDIte, add_zero]
  map_smul' f g := by
    ext x
    rw [bundleSection_sum_apply]
    change _ = f x • (∑ i : Fin m, localSectionFromMap (x_i i) (ρ i) (fun x => ρ.nonneg i x) (hsub i) (g i)) x
    rw [bundleSection_sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [localSectionFromMap]
    by_cases hx : x ∈ (trivializationAt F E (x_i i)).baseSet
    · simp only [hx, ↓reduceDIte, Pi.smul_apply]
      change Real.sqrt (ρ i x) • (trivializationAt F E (x_i i)).symm x (f x • (g i) x) =
        f x • (Real.sqrt (ρ i x) • (trivializationAt F E (x_i i)).symm x ((g i) x))
      rw [← (trivializationAt F E (x_i i)).symmₗ_apply (R := ℝ) hx, map_smul,
        (trivializationAt F E (x_i i)).symmₗ_apply (R := ℝ) hx, smul_comm]
    · simp only [hx, ↓reduceDIte, smul_zero]

omit [CompactSpace X] [T2Space X] [FiniteDimensional ℝ F] in
/-- `sectionRetract ∘ₗ sectionEmbed = LinearMap.id`. -/
theorem sectionRetract_comp_sectionEmbed {m : ℕ} (x_i : Fin m → X)
    (ρ : PartitionOfUnity (Fin m) X Set.univ)
    (hsub : ρ.IsSubordinate fun i => (trivializationAt F E (x_i i)).baseSet) :
    (sectionRetract x_i ρ hsub).comp (sectionEmbed x_i ρ hsub) = LinearMap.id := by
  ext s x
  change (∑ i : Fin m, localSectionFromMap (x_i i) (ρ i) (fun x => ρ.nonneg i x) (hsub i)
    (sectionEmbed x_i ρ hsub s i)) x = s x
  rw [bundleSection_sum_apply]
  have h_term : ∀ i : Fin m,
      localSectionFromMap (x_i i) (ρ i) (fun x => ρ.nonneg i x) (hsub i)
        (sectionEmbed x_i ρ hsub s i) x = ρ i x • s x := by
    intro i
    dsimp only [localSectionFromMap, sectionEmbed]
    by_cases hx : x ∈ (trivializationAt F E (x_i i)).baseSet
    · simp only [hx, ↓reduceDIte]
      change Real.sqrt (ρ i x) • (trivializationAt F E (x_i i)).symm x
        (if x ∈ (trivializationAt F E (x_i i)).baseSet then
          Real.sqrt (ρ i x) • ((trivializationAt F E (x_i i)) (TotalSpace.mk x (s x))).2
        else 0) = ρ i x • s x
      simp only [hx, ↓reduceIte]
      rw [← (trivializationAt F E (x_i i)).symmₗ_apply (R := ℝ) hx, map_smul,
        (trivializationAt F E (x_i i)).symmₗ_apply (R := ℝ) hx]
      rw [(trivializationAt F E (x_i i)).symm_apply_apply_mk hx (s x)]
      rw [smul_smul, Real.mul_self_sqrt (ρ.nonneg i x)]
    · simp only [hx, ↓reduceDIte]
      have hx_c : x ∈ (tsupport (ρ i))ᶜ := fun h => hx (hsub i h)
      have hρ0 : ρ i x = 0 := image_eq_zero_of_notMem_tsupport hx_c
      simp [hρ0]
  simp only [h_term, ← Finset.sum_smul]
  rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one (Set.mem_univ x), one_smul]

omit [(x : X) → AddCommGroup (E x)] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [(x : X) → Module ℝ (E x)] [VectorBundle ℝ F E] in
/-- Existence of a finite trivializing cover and subordinate partition of unity on a compact
Hausdorff space `X`. -/
lemma exists_finite_trivialization_partition :
    ∃ (m : ℕ) (x_i : Fin m → X) (ρ : PartitionOfUnity (Fin m) X Set.univ),
      ρ.IsSubordinate fun i => (trivializationAt F E (x_i i)).baseSet := by
  have h_cov : (Set.univ : Set X) ⊆ ⋃ x : X, (trivializationAt F E x).baseSet := by
    intro x _
    exact Set.mem_iUnion.2 ⟨x, mem_baseSet_trivializationAt F E x⟩
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (trivializationAt F E x).baseSet)
    (fun x => (trivializationAt F E x).open_baseSet) h_cov
  let m := t.card
  let e : Fin m ≃ t := t.equivFin.symm
  let x_i : Fin m → X := fun i => (e i).1
  have hU_open : ∀ i : Fin m, IsOpen (trivializationAt F E (x_i i)).baseSet :=
    fun i => (trivializationAt F E (x_i i)).open_baseSet
  have hU_cov : (Set.univ : Set X) ⊆ ⋃ i : Fin m, (trivializationAt F E (x_i i)).baseSet := by
    intro x _
    have hx := ht_cov (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨y, hy_t, hy_base⟩
    refine Set.mem_iUnion.2 ⟨e.symm ⟨y, hy_t⟩, ?_⟩
    simpa [x_i] using hy_base
  obtain ⟨ρ, hsub⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ (fun i => (trivializationAt F E (x_i i)).baseSet)
    hU_open (locallyFinite_of_finite _) hU_cov
  exact ⟨m, x_i, ρ, hsub⟩

/-- `C(X, F)` is `C(X, ℝ)`-linearly isomorphic to `Fin r → C(X, ℝ)` via a finite basis of `F`. -/
noncomputable def continuousMapBasisEquiv {r : ℕ} (b : Module.Basis (Fin r) ℝ F) :
    C(X, F) ≃ₗ[C(X, ℝ)] (Fin r → C(X, ℝ)) where
  toFun g j := ⟨fun x => b.equivFun (g x) j,
    ((LinearMap.proj j).comp b.equivFun.toLinearMap).continuous_of_finiteDimensional.comp g.continuous⟩
  invFun h := ⟨fun x => b.equivFun.symm (fun j => h j x),
    b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_pi fun j => (h j).continuous)⟩
  map_add' g₁ g₂ := by ext j x; simp
  map_smul' f g := by ext j x; simp
  left_inv g := by ext x; exact b.equivFun.symm_apply_apply (g x)
  right_inv h := by ext j x; exact congrFun (b.equivFun.apply_symm_apply (fun k => h k x)) j

/-- **Swan's theorem (projective & finite generation)**: for a compact Hausdorff space `X` and a
real vector bundle `E` over `X` with finite-dimensional fiber `F`, the global-sections module
`BundleSection X F E` is a finitely generated projective `C(X, ℝ)`-module, and admits a
`C(X, ℝ)`-linear splitting into a free finite-rank `C(X, ℝ)`-module `Fin N → C(X, ℝ)`. -/
theorem swan_sections_finite_projective :
    Module.Finite C(X, ℝ) (BundleSection X F E) ∧
      Module.Projective C(X, ℝ) (BundleSection X F E) ∧
      ∃ (N : ℕ) (ι : BundleSection X F E →ₗ[C(X, ℝ)] (Fin N → C(X, ℝ)))
        (p_ret : (Fin N → C(X, ℝ)) →ₗ[C(X, ℝ)] BundleSection X F E),
        p_ret.comp ι = LinearMap.id := by
  obtain ⟨m, x_i, ρ, hsub⟩ := exists_finite_trivialization_partition (X := X) (F := F) (E := E)
  let r := Module.finrank ℝ F
  let b : Module.Basis (Fin r) ℝ F := Module.finBasis ℝ F
  let e_free : (Fin m → C(X, F)) ≃ₗ[C(X, ℝ)] (Fin m × Fin r → C(X, ℝ)) :=
    (LinearEquiv.piCongrRight fun _ => continuousMapBasisEquiv b).trans
      { toFun := fun g p => g p.1 p.2
        invFun := fun h i j => h (i, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let e_fin : (Fin m × Fin r → C(X, ℝ)) ≃ₗ[C(X, ℝ)] (Fin (m * r) → C(X, ℝ)) :=
    LinearEquiv.piCongrLeft C(X, ℝ) (fun _ => C(X, ℝ)) finProdFinEquiv
  let ι : BundleSection X F E →ₗ[C(X, ℝ)] (Fin (m * r) → C(X, ℝ)) :=
    (e_fin.toLinearMap.comp e_free.toLinearMap).comp (sectionEmbed x_i ρ hsub)
  let p_ret : (Fin (m * r) → C(X, ℝ)) →ₗ[C(X, ℝ)] BundleSection X F E :=
    (sectionRetract x_i ρ hsub).comp (e_free.symm.toLinearMap.comp e_fin.symm.toLinearMap)
  have hsplit : p_ret.comp ι = LinearMap.id := by
    ext1 s
    simp only [ι, p_ret, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (sectionRetract_comp_sectionEmbed x_i ρ hsub) s
  have hsurj : Function.Surjective p_ret :=
    Function.RightInverse.surjective (fun s => LinearMap.congr_fun hsplit s)
  have hfin : Module.Finite C(X, ℝ) (BundleSection X F E) :=
    Module.Finite.of_surjective p_ret hsurj
  have hproj : Module.Projective C(X, ℝ) (BundleSection X F E) :=
    Module.Projective.of_split ι p_ret hsplit
  exact ⟨hfin, hproj, m * r, ι, p_ret, hsplit⟩

end SwanForward

section SwanBackward

open scoped Matrix

variable {X : Type*} [TopologicalSpace X]

/-- Total space of the subbundle `im(P)` associated to an idempotent matrix
`P : Matrix (Fin N) (Fin N) C(X, ℝ)` (`P * P = P`), equipped with the subspace topology. -/
abbrev IdempotentSubbundle {N : ℕ} (P : Matrix (Fin N) (Fin N) C(X, ℝ)) : Type _ :=
  { p : X × (Fin N → ℝ) // (P.map (fun f : C(X, ℝ) => f p.1)).mulVec p.2 = p.2 }

/-- The `C(X, ℝ)`-submodule of continuous sections `s : C(X, Fin N → ℝ)` satisfying
`(P_x) *ᵥ s x = s x` for all `x : X`. -/
def idempotentSectionsSubmodule {N : ℕ} (P : Matrix (Fin N) (Fin N) C(X, ℝ)) :
    Submodule C(X, ℝ) C(X, Fin N → ℝ) where
  carrier := { s | ∀ x, (P.map (fun f : C(X, ℝ) => f x)).mulVec (s x) = s x }
  add_mem' hs₁ hs₂ x := by
    rw [FunLike.coe_add, Pi.add_apply, Matrix.mulVec_add, hs₁ x, hs₂ x]
  zero_mem' x := by simp
  smul_mem' f s hs x := by
    change (P.map (fun g : C(X, ℝ) => g x)).mulVec (f x • s x) = f x • s x
    rw [Matrix.mulVec_smul, hs x]

/-- The `C(X, ℝ)`-submodule `{ v : Fin N → C(X, ℝ) | P.mulVec v = v }`. -/
def idempotentRangeSubmodule {N : ℕ} (P : Matrix (Fin N) (Fin N) C(X, ℝ)) :
    Submodule C(X, ℝ) (Fin N → C(X, ℝ)) where
  carrier := { v | P.mulVec v = v }
  add_mem' hv₁ hv₂ := by
    change P.mulVec (_ + _) = _ + _
    rw [Matrix.mulVec_add, hv₁, hv₂]
  zero_mem' := Matrix.mulVec_zero P
  smul_mem' f v hv := by
    change P.mulVec (f • _) = f • _
    rw [Matrix.mulVec_smul, hv]

/-- Continuous sections of `IdempotentSubbundle P` are `C(X, ℝ)`-linearly isomorphic to
the projective module `idempotentRangeSubmodule P`. -/
noncomputable def idempotentSubbundle_sections_equiv {N : ℕ}
    (P : Matrix (Fin N) (Fin N) C(X, ℝ)) :
    idempotentSectionsSubmodule P ≃ₗ[C(X, ℝ)] idempotentRangeSubmodule P where
  toFun s :=
    ⟨fun i => ⟨fun x => s.1 x i, (continuous_apply i).comp s.1.continuous⟩, by
      ext i x
      have hx := congrFun (s.2 x) i
      simpa [Matrix.mulVec, dotProduct] using hx⟩
  invFun v :=
    ⟨⟨fun x i => v.1 i x, continuous_pi fun i => (v.1 i).continuous⟩, fun x => by
      ext i
      have hx := congrArg (fun f : C(X, ℝ) => f x) (congrFun v.2 i)
      simpa [Matrix.mulVec, dotProduct] using hx⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma continuous_sum_fin {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i : ι, f i x) := by
  classical
  have h : ∀ S : Finset ι, Continuous (fun x => ∑ i ∈ S, f i x) := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

private lemma continuousAt_sum_fin {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    (f : ι → α → ℝ) (x₀ : α) (hf : ∀ i, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x => ∑ i : ι, f i x) x₀ := by
  classical
  have h : ∀ S : Finset ι, ContinuousAt (fun x => ∑ i ∈ S, f i x) x₀ := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

/-- **Swan's theorem (local triviality of `im P`)**: for any idempotent matrix
`P : Matrix (Fin N) (Fin N) C(X, ℝ)` (`P * P = P`) and any `x₀ : X`, there exist an open
neighborhood `U` of `x₀`, a rank `r : ℕ`, and a fiberwise `ℝ`-linear homeomorphism
`{ p : IdempotentSubbundle P // p.1.1 ∈ U } ≃ₜ U × (Fin r → ℝ)`. -/
theorem idempotentSubbundle_locally_trivial {N : ℕ}
    (P : Matrix (Fin N) (Fin N) C(X, ℝ)) (hP : P * P = P) (x₀ : X) :
    ∃ (U : Set X) (_ : IsOpen U) (_ : x₀ ∈ U) (r : ℕ)
      (φ : { p : IdempotentSubbundle P // p.1.1 ∈ U } ≃ₜ U × (Fin r → ℝ)),
      (∀ p, (φ p).1.1 = p.1.1.1) ∧
      (∀ (x : U) (c : ℝ) (u v : Fin r → ℝ),
        (φ.symm (x, c • u + v)).1.1.2 =
          c • (φ.symm (x, u)).1.1.2 + (φ.symm (x, v)).1.1.2) := by
  classical
  let P_at : X → Matrix (Fin N) (Fin N) ℝ := fun x => P.map (fun f : C(X, ℝ) => f x)
  have hP_at : ∀ x, P_at x * P_at x = P_at x := fun x => by
    ext i j
    have h := congrArg (fun f : C(X, ℝ) => f x) (congrFun (congrFun hP i) j)
    simpa [P_at, Matrix.mul_apply] using h
  let P₀ := P_at x₀
  let L₀ : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) := Matrix.mulVecLin P₀
  have hL₀_idem : L₀.comp L₀ = L₀ := by
    rw [← Matrix.mulVecLin_mul, hP_at x₀]
  have hcompl : IsCompl (LinearMap.range L₀) (LinearMap.ker L₀) := by
    rw [isCompl_iff]
    refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · rw [Submodule.eq_bot_iff]
      rintro v ⟨⟨w, rfl⟩, hw⟩
      have h1 : L₀ (L₀ w) = L₀ w := LinearMap.congr_fun hL₀_idem w
      rw [LinearMap.mem_ker.1 hw] at h1
      exact h1.symm
    · rw [Submodule.eq_top_iff']
      intro v
      rw [Submodule.mem_sup]
      refine ⟨L₀ v, ⟨v, rfl⟩, v - L₀ v, ?_, by simp⟩
      rw [LinearMap.mem_ker, map_sub]
      have h1 : L₀ (L₀ v) = L₀ v := LinearMap.congr_fun hL₀_idem v
      rw [h1, sub_self]
  let r := Module.finrank ℝ (LinearMap.range L₀)
  let s := Module.finrank ℝ (LinearMap.ker L₀)
  let b₁ : Module.Basis (Fin r) ℝ (LinearMap.range L₀) := Module.finBasis ℝ _
  let b₂ : Module.Basis (Fin s) ℝ (LinearMap.ker L₀) := Module.finBasis ℝ _
  have hrs : r + s = N := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    simpa [r, s, Module.finrank_fin_fun] using h1
  let e_rs : Fin r ⊕ Fin s ≃ Fin N := finSumFinEquiv.trans (finCongr hrs)
  let v₀ : Fin r ⊕ Fin s → (Fin N → ℝ) := Sum.elim (fun i => (b₁ i : Fin N → ℝ)) (fun j => (b₂ j : Fin N → ℝ))
  let B : X → Matrix (Fin N) (Fin N) ℝ := fun x =>
    Matrix.of fun i j =>
      Sum.elim (fun k => (P_at x).mulVec (b₁ k : Fin N → ℝ))
        (fun l => (1 - P_at x).mulVec (b₂ l : Fin N → ℝ)) (e_rs.symm j) i
  have hB_cont : Continuous B := by
    refine continuous_matrix fun i j => ?_
    induction hj : e_rs.symm j with
    | inl k =>
      simp only [B, Matrix.of_apply, hj]
      exact continuous_sum_fin (fun t x => P i t x * (b₁ k : Fin N → ℝ) t) fun t =>
        ((P i t).continuous).mul continuous_const
    | inr l =>
      simp only [B, Matrix.of_apply, hj]
      have h_eq : (fun a => Sum.elim (fun k => (P_at a).mulVec (b₁ k : Fin N → ℝ))
          (fun l => (1 - P_at a).mulVec (b₂ l : Fin N → ℝ)) (Sum.inr l) i) =
          fun a => ∑ t : Fin N, ((if i = t then (1 : ℝ) else 0) - P i t a) * (b₂ l : Fin N → ℝ) t := by
        ext a
        simp [P_at, Matrix.mulVec, dotProduct, Matrix.one_apply]
      rw [h_eq]
      exact continuous_sum_fin _ fun t =>
        (continuous_const.sub (P i t).continuous).mul continuous_const
  have hB₀_cols : ∀ k : Fin r, (B x₀).col (e_rs (Sum.inl k)) = (b₁ k : Fin N → ℝ) := by
    intro k
    ext i
    simp only [Matrix.col_apply, B, Matrix.of_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    obtain ⟨w, hw⟩ := (b₁ k).2
    have hP_b1 : P_at x₀ *ᵥ (b₁ k : Fin N → ℝ) = (b₁ k : Fin N → ℝ) := by
      change L₀ (b₁ k : Fin N → ℝ) = (b₁ k : Fin N → ℝ)
      rw [← hw]
      exact LinearMap.congr_fun hL₀_idem w
    rw [hP_b1]
  have hB₀_cols_r : ∀ l : Fin s, (B x₀).col (e_rs (Sum.inr l)) = (b₂ l : Fin N → ℝ) := by
    intro l
    ext i
    simp only [Matrix.col_apply, B, Matrix.of_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    have hP_b2 : P_at x₀ *ᵥ (b₂ l : Fin N → ℝ) = 0 := (b₂ l).2
    have h1P : (1 - P_at x₀) *ᵥ (b₂ l : Fin N → ℝ) = (b₂ l : Fin N → ℝ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hP_b2, sub_zero]
    rw [h1P]
  have hB_mulVec_eq : ∀ x (v : Fin N → ℝ),
      B x *ᵥ v = P_at x *ᵥ (∑ k : Fin r, v (e_rs (Sum.inl k)) • (b₁ k : Fin N → ℝ)) +
        (1 - P_at x) *ᵥ (∑ l : Fin s, v (e_rs (Sum.inr l)) • (b₂ l : Fin N → ℝ)) := by
    intro x v
    ext i
    simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [← e_rs.sum_comp, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    congr 1
    · simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun _ _ => by ring
  have hB₀_det : (B x₀).det ≠ 0 := by
    have hinj : Function.Injective (Matrix.mulVecLin (B x₀)) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hB_mulVec_eq] at hv
      have h_in1 : P_at x₀ *ᵥ (∑ k : Fin r, v (e_rs (Sum.inl k)) • (b₁ k : Fin N → ℝ)) =
          ∑ k : Fin r, v (e_rs (Sum.inl k)) • (b₁ k : Fin N → ℝ) := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mulVec_smul]
        congr 1
        obtain ⟨w, hw⟩ := (b₁ k).2
        change L₀ (b₁ k : Fin N → ℝ) = (b₁ k : Fin N → ℝ)
        rw [← hw]
        exact LinearMap.congr_fun hL₀_idem w
      have h_in2 : (1 - P_at x₀) *ᵥ (∑ l : Fin s, v (e_rs (Sum.inr l)) • (b₂ l : Fin N → ℝ)) =
          ∑ l : Fin s, v (e_rs (Sum.inr l)) • (b₂ l : Fin N → ℝ) := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec]
        have h0 : P_at x₀ *ᵥ (b₂ l : Fin N → ℝ) = 0 := (b₂ l).2
        rw [h0, sub_zero]
      rw [h_in1, h_in2] at hv
      have h_mem1 : (∑ k : Fin r, v (e_rs (Sum.inl k)) • (b₁ k : Fin N → ℝ)) ∈ LinearMap.range L₀ :=
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (b₁ k).2
      have h_mem2 : (∑ l : Fin s, v (e_rs (Sum.inr l)) • (b₂ l : Fin N → ℝ)) ∈ LinearMap.ker L₀ :=
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (b₂ l).2
      have h_neg : (∑ k : Fin r, v (e_rs (Sum.inl k)) • (b₁ k : Fin N → ℝ)) =
          -(∑ l : Fin s, v (e_rs (Sum.inr l)) • (b₂ l : Fin N → ℝ)) := eq_neg_of_add_eq_zero_left hv
      have h_bot1 : (∑ k : Fin r, v (e_rs (Sum.inl k)) • (b₁ k : Fin N → ℝ)) = 0 := by
        have h_inf : (∑ k : Fin r, v (e_rs (Sum.inl k)) • (b₁ k : Fin N → ℝ)) ∈
            LinearMap.range L₀ ⊓ LinearMap.ker L₀ :=
          ⟨h_mem1, by rw [h_neg]; exact Submodule.neg_mem _ h_mem2⟩
        rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at h_inf
        exact h_inf
      have h_bot2 : (∑ l : Fin s, v (e_rs (Sum.inr l)) • (b₂ l : Fin N → ℝ)) = 0 := by
        rw [h_bot1] at hv
        simpa using hv
      have hv1 : ∀ k : Fin r, v (e_rs (Sum.inl k)) = 0 := by
        have h_sum0 : (∑ k : Fin r, v (e_rs (Sum.inl k)) • b₁ k) = 0 := by
          ext i
          simpa using congrFun h_bot1 i
        exact fun k => Fintype.linearIndependent_iff.1 b₁.linearIndependent _ h_sum0 k
      have hv2 : ∀ l : Fin s, v (e_rs (Sum.inr l)) = 0 := by
        have h_sum0 : (∑ l : Fin s, v (e_rs (Sum.inr l)) • b₂ l) = 0 := by
          ext i
          simpa using congrFun h_bot2 i
        exact fun l => Fintype.linearIndependent_iff.1 b₂.linearIndependent _ h_sum0 l
      ext j
      obtain ⟨kl, rfl⟩ := e_rs.surjective j
      cases kl with
      | inl k => exact hv1 k
      | inr l => exact hv2 l
    have hbij : Function.Bijective (Matrix.mulVecLin (B x₀)) :=
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    let eqv := LinearEquiv.ofBijective (Matrix.mulVecLin (B x₀)) hbij
    have hmul : eqv.symm.toLinearMap.comp eqv.toLinearMap = LinearMap.id := by
      ext1 v; simp
    have hdet_eq : LinearMap.det eqv.symm.toLinearMap * LinearMap.det eqv.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, hmul, LinearMap.det_id]
    have hdet : LinearMap.det (Matrix.mulVecLin (B x₀)) ≠ 0 :=
      right_ne_zero_of_mul_eq_one hdet_eq
    rwa [Matrix.det_mulVecLin] at hdet
  let U : Set X := { x : X | (B x).det ≠ 0 }
  have hU_open : IsOpen U := isOpen_ne.preimage hB_cont.matrix_det
  have hx₀U : x₀ ∈ U := hB₀_det
  have hB_inv_cont : ContinuousOn (fun x => (B x)⁻¹) U := by
    intro x hx
    have h_eq : EqOn (fun y => (B y)⁻¹) (fun y => (B y).det⁻¹ • (B y).adjugate) U :=
      fun y _ => by simpa [Ring.inverse_eq_inv] using Matrix.inv_def (B y)
    refine ContinuousWithinAt.congr ?_ h_eq (h_eq hx)
    exact ((hB_cont.matrix_det.continuousAt.inv₀ hx).continuousWithinAt).smul
      hB_cont.matrix_adjugate.continuousWithinAt
  let toFun : { p : IdempotentSubbundle P // p.1.1 ∈ U } → U × (Fin r → ℝ) :=
    fun p => (⟨p.1.1.1, p.2⟩, fun k => ((B p.1.1.1)⁻¹ *ᵥ p.1.1.2) (e_rs (Sum.inl k)))
  let invFun : U × (Fin r → ℝ) → { p : IdempotentSubbundle P // p.1.1 ∈ U } :=
    fun ⟨x, u⟩ =>
      ⟨⟨(x.1, B x.1 *ᵥ (fun j => (e_rs.symm j).elim u (fun _ => 0))), by
        rw [hB_mulVec_eq]
        simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, zero_smul,
          Finset.sum_const_zero, Matrix.mulVec_zero, add_zero]
        change P_at x.1 *ᵥ (P_at x.1 *ᵥ _) = _
        rw [Matrix.mulVec_mulVec, hP_at x.1]⟩, x.2⟩
  have h_toCont : Continuous toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.subtype_mk
        (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)) _
    · refine continuous_pi fun k => ?_
      have h_mul : Continuous (fun p : { p : IdempotentSubbundle P // p.1.1 ∈ U } =>
          (B p.1.1.1)⁻¹ *ᵥ p.1.1.2) := by
        rw [continuous_iff_continuousAt]
        intro p
        have hp_cont : ContinuousAt (fun q : { p : IdempotentSubbundle P // p.1.1 ∈ U } => (B q.1.1.1)⁻¹) p := by
          have h1 := hB_inv_cont.continuousAt (hU_open.mem_nhds p.2)
          exact ContinuousAt.comp (g := fun x => (B x)⁻¹)
            (f := fun q : { p : IdempotentSubbundle P // p.1.1 ∈ U } => q.1.1.1) h1
            (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).continuousAt
        have hw_cont : ContinuousAt (fun q : { p : IdempotentSubbundle P // p.1.1 ∈ U } => q.1.1.2) p :=
          (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)).continuousAt
        exact continuousAt_pi.2 fun i =>
          continuousAt_sum_fin
            (fun j (q : { p : IdempotentSubbundle P // p.1.1 ∈ U }) => (B q.1.1.1)⁻¹ i j * q.1.1.2 j) p
            fun j => ((continuousAt_pi.1 (continuousAt_pi.1 hp_cont i) j)).mul (continuousAt_pi.1 hw_cont j)
      exact (continuous_apply _).comp h_mul
  have h_invCont : Continuous invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact continuous_subtypeVal.comp continuous_fst
    · have hB1 : Continuous (fun q : U × (Fin r → ℝ) => B q.1.1) :=
        hB_cont.comp (continuous_subtypeVal.comp continuous_fst)
      have hv1 : Continuous (fun q : U × (Fin r → ℝ) =>
          fun j => (e_rs.symm j).elim q.2 (fun _ => (0 : ℝ))) := by
        refine continuous_pi fun j => ?_
        cases e_rs.symm j with
        | inl k => exact (continuous_apply k).comp continuous_snd
        | inr _ => exact continuous_const
      exact continuous_pi fun i =>
        continuous_sum_fin
          (fun j (q : U × (Fin r → ℝ)) => B q.1.1 i j * (e_rs.symm j).elim q.2 (fun _ => (0 : ℝ)))
          fun j => ((continuous_apply j).comp ((continuous_apply i).comp hB1)).mul ((continuous_apply j).comp hv1)
  have h_left : Function.LeftInverse invFun toFun := by
    intro ⟨⟨⟨x, w⟩, hw⟩, hxU⟩
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    dsimp only [toFun, invFun]
    have hdet : IsUnit (B x).det := isUnit_iff_ne_zero.2 hxU
    have hBw : B x *ᵥ ((B x)⁻¹ *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hP_inl : P_at x *ᵥ (∑ k : Fin r, ((B x)⁻¹ *ᵥ w) (e_rs (Sum.inl k)) • (b₁ k : Fin N → ℝ)) = w := by
      calc P_at x *ᵥ (∑ k : Fin r, ((B x)⁻¹ *ᵥ w) (e_rs (Sum.inl k)) • (b₁ k : Fin N → ℝ))
          = P_at x *ᵥ (P_at x *ᵥ (∑ k : Fin r, ((B x)⁻¹ *ᵥ w) (e_rs (Sum.inl k)) • (b₁ k : Fin N → ℝ)) +
              (1 - P_at x) *ᵥ (∑ l : Fin s, ((B x)⁻¹ *ᵥ w) (e_rs (Sum.inr l)) • (b₂ l : Fin N → ℝ))) := by
              have h1 : P_at x *ᵥ (P_at x *ᵥ (∑ k : Fin r, ((B x)⁻¹ *ᵥ w) (e_rs (Sum.inl k)) • (b₁ k : Fin N → ℝ))) =
                  P_at x *ᵥ (∑ k : Fin r, ((B x)⁻¹ *ᵥ w) (e_rs (Sum.inl k)) • (b₁ k : Fin N → ℝ)) := by
                rw [Matrix.mulVec_mulVec, hP_at x]
              have h2 : P_at x *ᵥ ((1 - P_at x) *ᵥ (∑ l : Fin s, ((B x)⁻¹ *ᵥ w) (e_rs (Sum.inr l)) • (b₂ l : Fin N → ℝ))) = 0 := by
                rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hP_at x, sub_self, Matrix.zero_mulVec]
              rw [Matrix.mulVec_add, h1, h2, add_zero]
        _ = P_at x *ᵥ (B x *ᵥ ((B x)⁻¹ *ᵥ w)) := by rw [← hB_mulVec_eq]
        _ = P_at x *ᵥ w := by rw [hBw]
        _ = w := hw
    rw [hB_mulVec_eq]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, zero_smul,
      Finset.sum_const_zero, Matrix.mulVec_zero, add_zero]
    exact hP_inl
  have h_right : Function.RightInverse invFun toFun := by
    intro ⟨⟨x, hxU⟩, u⟩
    ext1
    · rfl
    · ext k
      dsimp only [toFun, invFun]
      have hdet : IsUnit (B x).det := isUnit_iff_ne_zero.2 hxU
      have h_cancel : (B x)⁻¹ *ᵥ (B x *ᵥ fun j => (e_rs.symm j).elim u (fun _ => 0)) =
          fun j => (e_rs.symm j).elim u (fun _ => 0) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      rw [h_cancel]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl]
  refine ⟨U, hU_open, hx₀U, r, ⟨⟨toFun, invFun, h_left, h_right⟩, h_toCont, h_invCont⟩, ?_, ?_⟩
  · intro p; rfl
  · intro x c u v
    change (invFun (x, c • u + v)).1.1.2 = c • (invFun (x, u)).1.1.2 + (invFun (x, v)).1.1.2
    dsimp only [invFun]
    rw [hB_mulVec_eq, hB_mulVec_eq, hB_mulVec_eq]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, zero_smul,
      Finset.sum_const_zero, Matrix.mulVec_zero, add_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_smul, Finset.sum_add_distrib, Matrix.mulVec_add]
    congr 1
    have h_smul : (∑ k : Fin r, (c * u k) • (b₁ k : Fin N → ℝ)) =
        c • ∑ k : Fin r, u k • (b₁ k : Fin N → ℝ) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => (smul_smul c (u k) _).symm
    rw [h_smul, Matrix.mulVec_smul]

end SwanBackward

end SwanTheorem

