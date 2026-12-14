/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Excision Theorem in Singular Homology

This file formalizes the Homological Excision Theorem: for a topological space `X` and
subsets `U ⊆ A ⊆ X` with `closure U ⊆ interior A`, the inclusion of pairs
`(X \ U, A \ U) ↪ (X, A)` induces an isomorphism on singular homology in every degree `n`:
`H_n(X \ U, A \ U) ≃+ H_n(X, A)`.

## Structure
1. **Homological Algebra** (`ChainComplex`, `Subcomplex`, `quotientComplex`, `ChainMap`,
   `ChainHomotopy`, `Homology`, `mapHomology_eq_of_chainHomotopy`).
2. **Abstract Excision & Small Chains** (`excision_iso_small_chains`,
   `small_chains_homology_iso`): the second isomorphism theorem for chain complexes
   `B / (A ⊓ B) ≃ (A ⊔ B) / A` combined with a subdivision operator `sd` chain-homotopic
   to the identity.
3. **Singular Chain Complex** (`Simplex`, `faceMap`, `singularBoundary`,
   `singularBoundary_comp_singularBoundary`, `singularChainComplex`, `subcomplexOfSet`).
4. **Excision Theorem** (`excision_theorem`): proving `interior A ∪ interior Uᶜ = Set.univ`
   from `closure U ⊆ interior A` and applying barycentric subdivision + small chains.
-/

public section

namespace ExcisionTheorem

section HomologicalAlgebra

/-- A nonnegatively graded chain complex of abelian groups. -/
structure ChainComplex where
  obj : ℕ → Type*
  [grp : ∀ n, AddCommGroup (obj n)]
  d : ∀ n, obj (n + 1) →+ obj n
  d_comp_d : ∀ n, (d n).comp (d (n + 1)) = 0

attribute [instance] ChainComplex.grp

/-- The `n`-th boundary map `obj n →+ obj (n - 1)` (zero at `n = 0`). -/
@[expose] def ChainComplex.boundary (C : ChainComplex) : (n : ℕ) → C.obj n →+ C.obj (n - 1)
  | 0 => 0
  | n + 1 => C.d n

/-- Group of `n`-cycles `Z_n(C)`. -/
abbrev cycles (C : ChainComplex) (n : ℕ) : AddSubgroup (C.obj n) :=
  (C.boundary n).ker

/-- Group of `n`-boundaries `B_n(C) ≤ Z_n(C)`. -/
abbrev boundaries (C : ChainComplex) (n : ℕ) : AddSubgroup (cycles C n) :=
  (C.d n).range.comap (cycles C n).subtype

/-- `n`-th homology group `H_n(C) = Z_n(C) / B_n(C)`. -/
abbrev Homology (C : ChainComplex) (n : ℕ) : Type _ :=
  cycles C n ⧸ boundaries C n

/-- A subcomplex of a chain complex `C`. -/
@[ext] structure Subcomplex (C : ChainComplex) where
  sub : ∀ n, AddSubgroup (C.obj n)
  d_mem : ∀ n {x}, x ∈ sub (n + 1) → C.d n x ∈ sub n

instance (C : ChainComplex) : Lattice (Subcomplex C) where
  le A B := ∀ n, A.sub n ≤ B.sub n
  le_refl A n := le_rfl
  le_trans _ _ _ hab hbc n := (hab n).trans (hbc n)
  le_antisymm _ _ hab hba := by
    cases ‹Subcomplex C›; cases ‹Subcomplex C›
    congr; funext n; exact le_antisymm (hab n) (hba n)
  sup A B :=
    { sub := fun n => A.sub n ⊔ B.sub n
      d_mem := fun n {x} hx => by
        rw [AddSubgroup.mem_sup] at hx ⊢
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        exact ⟨C.d n a, A.d_mem n ha, C.d n b, B.d_mem n hb, (map_add _ _ _).symm⟩ }
  le_sup_left A B n := le_sup_left
  le_sup_right A B n := le_sup_right
  sup_le _ _ _ hac hbc n := sup_le (hac n) (hbc n)
  inf A B :=
    { sub := fun n => A.sub n ⊓ B.sub n
      d_mem := fun n {x} hx => ⟨A.d_mem n hx.1, B.d_mem n hx.2⟩ }
  inf_le_left A B n := inf_le_left
  inf_le_right A B n := inf_le_right
  le_inf _ _ _ hca hcb n := le_inf (hca n) (hcb n)

/-- Chain complex induced on a subcomplex `A ≤ C`. -/
abbrev subcomplexChainComplex {C : ChainComplex} (A : Subcomplex C) : ChainComplex where
  obj n := A.sub n
  d n := AddMonoidHom.codRestrict ((C.d n).comp (A.sub (n + 1)).subtype) (A.sub n)
    (fun x => A.d_mem n x.2)
  d_comp_d n := by
    ext x
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.codRestrict_apply,
      AddSubgroup.coe_subtype, AddMonoidHom.zero_apply, ZeroMemClass.coe_zero]
    exact DFunLike.congr_fun (C.d_comp_d n) x.1

/-- Quotient chain complex `C / A` for a subcomplex `A ≤ C`. -/
abbrev quotientComplex (C : ChainComplex) (A : Subcomplex C) : ChainComplex where
  obj n := C.obj n ⧸ A.sub n
  d n := QuotientAddGroup.lift (A.sub (n + 1))
    ((QuotientAddGroup.mk' (A.sub n)).comp (C.d n))
    (fun x hx => by
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff]
      exact A.d_mem n hx)
  d_comp_d n := by
    apply AddMonoidHom.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      simp only [AddMonoidHom.comp_apply, QuotientAddGroup.lift_mk,
        QuotientAddGroup.mk'_apply, AddMonoidHom.zero_apply]
      have h0 : C.d n (C.d (n + 1) x) = 0 := DFunLike.congr_fun (C.d_comp_d n) x
      rw [h0, QuotientAddGroup.mk_zero]

/-- A chain map `f : C → D` between chain complexes. -/
@[ext] structure ChainMap (C D : ChainComplex) where
  toFun : ∀ n, C.obj n →+ D.obj n
  comm : ∀ n, (D.d n).comp (toFun (n + 1)) = (toFun n).comp (C.d n)

@[expose] def ChainMap.id (C : ChainComplex) : ChainMap C C where
  toFun _ := AddMonoidHom.id _
  comm _ := rfl

@[expose] def ChainMap.comp {C D E : ChainComplex} (g : ChainMap D E) (f : ChainMap C D) :
    ChainMap C E where
  toFun n := (g.toFun n).comp (f.toFun n)
  comm n := by
    rw [← AddMonoidHom.comp_assoc, g.comm, AddMonoidHom.comp_assoc, f.comm,
      ← AddMonoidHom.comp_assoc]

/-- Iterate a chain endomorphism `k` times. -/
@[expose] def ChainMap.iterate {C : ChainComplex} (f : ChainMap C C) : ℕ → ChainMap C C
  | 0 => ChainMap.id C
  | k + 1 => f.comp (f.iterate k)

/-- Induced map on homology `H_n(C) →+ H_n(D)`. -/
@[expose] def mapHomology {C D : ChainComplex} (f : ChainMap C D) (n : ℕ) :
    Homology C n →+ Homology D n :=
  QuotientAddGroup.lift (boundaries C n)
    ((QuotientAddGroup.mk' (boundaries D n)).comp
      (AddMonoidHom.codRestrict ((f.toFun n).comp (cycles C n).subtype) (cycles D n)
        (fun z => by
          cases n with
          | zero => simp [cycles, ChainComplex.boundary]
          | succ m =>
            have hz : C.d m z.1 = 0 := z.2
            have hc := DFunLike.congr_fun (f.comm m) z.1
            simp only [AddMonoidHom.comp_apply] at hc
            change D.d m (f.toFun (m + 1) z.1) = 0
            rw [hc, hz, map_zero])))
    (fun z hz => by
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
        AddMonoidHom.codRestrict_apply, AddMonoidHom.mem_range]
      rw [AddSubgroup.mem_comap, AddSubgroup.coe_subtype, AddMonoidHom.mem_range] at hz
      obtain ⟨c, hc⟩ := hz
      refine ⟨f.toFun (n + 1) c, ?_⟩
      have hcomm := DFunLike.congr_fun (f.comm n) c
      simp only [AddMonoidHom.comp_apply] at hcomm
      rw [hcomm, hc])

@[simp]
theorem mapHomology_mk {C D : ChainComplex} (f : ChainMap C D) (n : ℕ) (z : cycles C n) :
    mapHomology f n (QuotientAddGroup.mk z) = QuotientAddGroup.mk ⟨f.toFun n z.1, by
      cases n with
      | zero => simp [cycles, ChainComplex.boundary]
      | succ m =>
        have hz : C.d m z.1 = 0 := z.2
        have hc := DFunLike.congr_fun (f.comm m) z.1
        simp only [AddMonoidHom.comp_apply] at hc
        simp only [cycles, ChainComplex.boundary, AddMonoidHom.mem_ker]
        rw [hc, hz, map_zero]⟩ := rfl

/-- A chain homotopy between `f, g : ChainMap C D`. -/
structure ChainHomotopy {C D : ChainComplex} (f g : ChainMap C D) where
  h : ∀ n, C.obj n →+ D.obj (n + 1)
  homotopy_zero : (D.d 0).comp (h 0) = f.toFun 0 - g.toFun 0
  homotopy_succ : ∀ n, (D.d (n + 1)).comp (h (n + 1)) + (h n).comp (C.d n) =
    f.toFun (n + 1) - g.toFun (n + 1)

theorem mapHomology_eq_of_chainHomotopy {C D : ChainComplex} {f g : ChainMap C D}
    (H : ChainHomotopy f g) (n : ℕ) : mapHomology f n = mapHomology g n := by
  apply AddMonoidHom.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [mapHomology_mk, mapHomology_mk, QuotientAddGroup.eq]
    simp only [boundaries, AddSubgroup.mem_comap, AddSubgroup.coe_add, AddSubgroup.coe_neg,
      AddSubgroup.coe_subtype, AddMonoidHom.mem_range]
    refine ⟨-(H.h n z.1), ?_⟩
    cases n with
    | zero =>
      have h0 := DFunLike.congr_fun H.homotopy_zero z.1
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply] at h0
      rw [map_neg, h0]
      abel
    | succ m =>
      have hs := DFunLike.congr_fun (H.homotopy_succ m) z.1
      have hz : C.d m z.1 = 0 := z.2
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply,
        hz, map_zero, add_zero] at hs
      rw [map_neg, hs]
      abel

theorem mapHomology_id (C : ChainComplex) (n : ℕ) :
    mapHomology (ChainMap.id C) n = AddMonoidHom.id (Homology C n) := by
  apply AddMonoidHom.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [mapHomology_mk]
    rfl

theorem mapHomology_comp {C D E : ChainComplex} (g : ChainMap D E) (f : ChainMap C D) (n : ℕ) :
    mapHomology (g.comp f) n = (mapHomology g n).comp (mapHomology f n) := by
  apply AddMonoidHom.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [AddMonoidHom.comp_apply, mapHomology_mk, mapHomology_mk, mapHomology_mk]
    rfl

/-- Chain isomorphism induces an isomorphism on homology. -/
@[expose] def homologyEquivOfChainIso {C D : ChainComplex}
    (f : ChainMap C D) (g : ChainMap D C)
    (hgf : g.comp f = ChainMap.id C) (hfg : f.comp g = ChainMap.id D) (n : ℕ) :
    Homology C n ≃+ Homology D n where
  toFun := mapHomology f n
  invFun := mapHomology g n
  left_inv x := by
    change ((mapHomology g n).comp (mapHomology f n)) x = x
    rw [← mapHomology_comp, hgf, mapHomology_id]
    rfl
  right_inv y := by
    change ((mapHomology f n).comp (mapHomology g n)) y = y
    rw [← mapHomology_comp, hfg, mapHomology_id]
    rfl
  map_add' := map_add _

end HomologicalAlgebra

section AbstractExcision

/-- **Second Isomorphism Theorem for Chain Complexes**:
For any subcomplexes `A, B ≤ C`, the inclusion `B ↪ A ⊔ B` induces an isomorphism of
quotient chain complexes `B / (A ⊓ B) ≃ (A ⊔ B) / A`, and hence on homology:
`H_n(B / (A ⊓ B)) ≃+ H_n((A ⊔ B) / A)`. -/
@[expose] noncomputable def excisionIsoSmallChains {C : ChainComplex} (A B : Subcomplex C) (n : ℕ) :
    Homology (quotientComplex (subcomplexChainComplex B)
      { sub := fun k => (A.sub k).comap (B.sub k).subtype
        d_mem := fun k {_x} hx => A.d_mem k hx }) n ≃+
    Homology (quotientComplex (subcomplexChainComplex (A ⊔ B))
      { sub := fun k => (A.sub k).comap ((A ⊔ B).sub k).subtype
        d_mem := fun k {_x} hx => A.d_mem k hx }) n := by
  let A_B : Subcomplex (subcomplexChainComplex B) :=
    { sub := fun k => (A.sub k).comap (B.sub k).subtype
      d_mem := fun k {_x} hx => A.d_mem k hx }
  let A_AB : Subcomplex (subcomplexChainComplex (A ⊔ B)) :=
    { sub := fun k => (A.sub k).comap ((A ⊔ B).sub k).subtype
      d_mem := fun k {_x} hx => A.d_mem k hx }
  let f : ChainMap (quotientComplex (subcomplexChainComplex B) A_B)
      (quotientComplex (subcomplexChainComplex (A ⊔ B)) A_AB) :=
    { toFun := fun k => QuotientAddGroup.lift (A_B.sub k)
        ((QuotientAddGroup.mk' (A_AB.sub k)).comp (AddSubgroup.inclusion (le_sup_right : B.sub k ≤ (A ⊔ B).sub k)))
        (fun x hx => by
          simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq_zero_iff]
          exact hx)
      comm := fun k => by
        apply AddMonoidHom.ext
        intro x
        induction x using QuotientAddGroup.induction_on with
        | H x => rfl }
  -- Inverse map: `(A ⊔ B) / A → B / (A ⊓ B)` via `a + b ↦ [b]`
  have h_inv_exists : ∀ k (x : (A ⊔ B).sub k), ∃ b ∈ B.sub k, x.1 - b ∈ A.sub k := by
    intro k x
    have hx := x.2
    change x.1 ∈ A.sub k ⊔ B.sub k at hx
    rw [AddSubgroup.mem_sup] at hx
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    refine ⟨b, hb, ?_⟩
    rw [← hab, add_sub_cancel_right]
    exact ha
  let g_raw : ∀ k, (A ⊔ B).sub k →+ (B.sub k ⧸ A_B.sub k) := fun k =>
    { toFun := fun x =>
        let b := Classical.choose (h_inv_exists k x)
        let hb := (Classical.choose_spec (h_inv_exists k x)).1
        QuotientAddGroup.mk ⟨b, hb⟩
      map_zero' := by
        have h0 := (Classical.choose_spec (h_inv_exists k 0)).2
        simp only [ZeroMemClass.coe_zero, zero_sub, AddSubgroup.neg_mem_iff] at h0
        change QuotientAddGroup.mk _ = (0 : B.sub k ⧸ A_B.sub k)
        rw [QuotientAddGroup.eq_zero_iff]
        change Classical.choose (h_inv_exists k 0) ∈ A.sub k
        simpa using h0
      map_add' := fun x y => by
        let bx := Classical.choose (h_inv_exists k x)
        let by_ := Classical.choose (h_inv_exists k y)
        let bxy := Classical.choose (h_inv_exists k (x + y))
        have hbx := (Classical.choose_spec (h_inv_exists k x)).2
        have hby := (Classical.choose_spec (h_inv_exists k y)).2
        have hbxy := (Classical.choose_spec (h_inv_exists k (x + y))).2
        rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
        change -(bxy) + (bx + by_) ∈ A.sub k
        have h_diff : -(bxy) + (bx + by_) =
            ((x.1 + y.1) - bxy) - (x.1 - bx) - (y.1 - by_) := by abel
        rw [h_diff]
        exact (A.sub k).sub_mem ((A.sub k).sub_mem hbxy hbx) hby }
  let g : ChainMap (quotientComplex (subcomplexChainComplex (A ⊔ B)) A_AB)
      (quotientComplex (subcomplexChainComplex B) A_B) :=
    { toFun := fun k => QuotientAddGroup.lift (A_AB.sub k) (g_raw k) (fun x hx => by
        simp only [AddMonoidHom.mem_ker, g_raw, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          QuotientAddGroup.eq_zero_iff]
        have h_sub := (Classical.choose_spec (h_inv_exists k x)).2
        have h_eq : Classical.choose (h_inv_exists k x) = x.1 - (x.1 - Classical.choose (h_inv_exists k x)) := by abel
        change Classical.choose (h_inv_exists k x) ∈ A.sub k
        rw [h_eq]
        exact (A.sub k).sub_mem hx h_sub)
      comm := fun k => by
        apply AddMonoidHom.ext
        intro x
        induction x using QuotientAddGroup.induction_on with
        | H x =>
          dsimp only [AddMonoidHom.comp_apply, quotientComplex, QuotientAddGroup.lift_mk,
            QuotientAddGroup.mk'_apply, g_raw, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [QuotientAddGroup.eq]
          let bx := Classical.choose (h_inv_exists (k + 1) x)
          let bdx := Classical.choose (h_inv_exists k ((subcomplexChainComplex (A ⊔ B)).d k x))
          have hbx := (Classical.choose_spec (h_inv_exists (k + 1) x)).2
          have hbdx := (Classical.choose_spec (h_inv_exists k ((subcomplexChainComplex (A ⊔ B)).d k x))).2
          change -(C.d k bx) + bdx ∈ A.sub k
          have h_eq : -(C.d k bx) + bdx =
              C.d k (x.1 - bx) - (C.d k x.1 - bdx) := by
            rw [map_sub]; abel
          rw [h_eq]
          exact (A.sub k).sub_mem (A.d_mem k hbx) hbdx }
  refine homologyEquivOfChainIso f g ?_ ?_ n
  · ext k x
    dsimp only [ChainMap.comp, AddMonoidHom.comp_apply, ChainMap.id, AddMonoidHom.id_apply,
      f, g, g_raw]
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk, AddMonoidHom.comp_apply,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk]
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [QuotientAddGroup.eq]
    have h_sub := (Classical.choose_spec (h_inv_exists k ⟨x.1, (le_sup_right : B.sub k ≤ (A ⊔ B).sub k) x.2⟩)).2
    change -(Classical.choose (h_inv_exists k ⟨x.1, (le_sup_right : B.sub k ≤ (A ⊔ B).sub k) x.2⟩)) + x.1 ∈ A.sub _
    convert h_sub using 1
    abel
  · ext k x
    dsimp only [ChainMap.comp, AddMonoidHom.comp_apply, ChainMap.id, AddMonoidHom.id_apply,
      f, g, g_raw]
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk]
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [QuotientAddGroup.lift_mk, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq]
    have h_sub := (Classical.choose_spec (h_inv_exists _ x)).2
    change -(Classical.choose (h_inv_exists _ x)) + x.1 ∈ A.sub _
    convert h_sub using 1
    abel

/-- **Small Chains Homology Isomorphism**:
If `sd : ChainMap C C` is a subdivision operator chain-homotopic to `id` via `H`, both
preserving `A` and `A ⊔ B`, such that every chain `c : C.obj n` is mapped into `A ⊔ B`
by some iterate `sd^[k]`, then the inclusion `(A ⊔ B) / A ↪ C / A` induces an isomorphism
on homology in every degree `n`. -/
theorem small_chains_bijective {C : ChainComplex} (A B : Subcomplex C)
    (sd : ChainMap C C) (H : ChainHomotopy (ChainMap.id C) sd)
    (h_sd_A : ∀ k {x}, x ∈ A.sub k → sd.toFun k x ∈ A.sub k)
    (h_sd_AB : ∀ k {x}, x ∈ (A ⊔ B).sub k → sd.toFun k x ∈ (A ⊔ B).sub k)
    (h_H_A : ∀ k {x}, x ∈ A.sub k → H.h k x ∈ A.sub (k + 1))
    (h_H_AB : ∀ k {x}, x ∈ (A ⊔ B).sub k → H.h k x ∈ (A ⊔ B).sub (k + 1))
    (h_small : ∀ k (x : C.obj k), ∃ m : ℕ, (sd.iterate m).toFun k x ∈ (A ⊔ B).sub k)
    (n : ℕ) :
    let A_AB : Subcomplex (subcomplexChainComplex (A ⊔ B)) :=
      { sub := fun k => (A.sub k).comap ((A ⊔ B).sub k).subtype
        d_mem := fun k {x} hx => A.d_mem k hx }
    let ι : ChainMap (quotientComplex (subcomplexChainComplex (A ⊔ B)) A_AB)
        (quotientComplex C A) :=
      { toFun := fun k => QuotientAddGroup.lift (A_AB.sub k)
          ((QuotientAddGroup.mk' (A.sub k)).comp ((A ⊔ B).sub k).subtype)
          (fun x hx => by
            simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
              AddSubgroup.coe_subtype, QuotientAddGroup.eq_zero_iff]
            exact hx)
        comm := fun k => by
          apply AddMonoidHom.ext
          intro x
          induction x using QuotientAddGroup.induction_on with
          | H x => rfl }
    Function.Bijective (mapHomology ι n) := by
  intro A_AB ι
  -- Helper: `sd.iterate m` is chain homotopic to `id` via `H_m` preserving `A` and `A ⊔ B`
  have h_iter_homotopy : ∀ m : ℕ, ∃ Hm : ChainHomotopy (ChainMap.id C) (sd.iterate m),
      (∀ k {x}, x ∈ A.sub k → Hm.h k x ∈ A.sub (k + 1)) ∧
      (∀ k {x}, x ∈ (A ⊔ B).sub k → Hm.h k x ∈ (A ⊔ B).sub (k + 1)) ∧
      (∀ k {x}, x ∈ A.sub k → (sd.iterate m).toFun k x ∈ A.sub k) ∧
      (∀ k {x}, x ∈ (A ⊔ B).sub k → (sd.iterate m).toFun k x ∈ (A ⊔ B).sub k) := by
    intro m
    induction m with
    | zero =>
      refine ⟨{
        h := fun _ => 0
        homotopy_zero := by simp [ChainMap.iterate, ChainMap.id]
        homotopy_succ := fun _ => by simp [ChainMap.iterate, ChainMap.id] },
        fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _, fun _ _ hx => hx, fun _ _ hx => hx⟩
    | succ m ih =>
      obtain ⟨Hm, hHm_A, hHm_AB, hsd_A, hsd_AB⟩ := ih
      refine ⟨{
        h := fun k => (H.h k).comp ((sd.iterate m).toFun k) + Hm.h k
        homotopy_zero := by
          ext x
          have h1 := DFunLike.congr_fun H.homotopy_zero ((sd.iterate m).toFun 0 x)
          have h2 := DFunLike.congr_fun Hm.homotopy_zero x
          simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, map_add,
            AddMonoidHom.sub_apply, ChainMap.id, AddMonoidHom.id_apply] at h1 h2 ⊢
          rw [h1, h2]
          change (sd.iterate m).toFun 0 x - sd.toFun 0 ((sd.iterate m).toFun 0 x) +
            (x - (sd.iterate m).toFun 0 x) = x - (sd.comp (sd.iterate m)).toFun 0 x
          simp [ChainMap.comp]
        homotopy_succ := fun k => by
          ext x
          have h1 := DFunLike.congr_fun (H.homotopy_succ k) ((sd.iterate m).toFun (k + 1) x)
          have h2 := DFunLike.congr_fun (Hm.homotopy_succ k) x
          have hcomm := DFunLike.congr_fun ((sd.iterate m).comm k) x
          simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add,
            AddMonoidHom.sub_apply, ChainMap.id, AddMonoidHom.id_apply] at h1 h2 hcomm ⊢
          rw [hcomm] at h1
          rw [show x - (sd.iterate (m + 1)).toFun (k + 1) x =
              ((sd.iterate m).toFun (k + 1) x - sd.toFun (k + 1) ((sd.iterate m).toFun (k + 1) x)) +
              (x - (sd.iterate m).toFun (k + 1) x) from by simp [ChainMap.iterate, ChainMap.comp],
            ← h1, ← h2]
          abel },
        fun k _ hx => (A.sub (k + 1)).add_mem (h_H_A k (hsd_A k hx)) (hHm_A k hx),
        fun k _ hx => ((A ⊔ B).sub (k + 1)).add_mem (h_H_AB k (hsd_AB k hx)) (hHm_AB k hx),
        fun k _ hx => h_sd_A k (hsd_A k hx),
        fun k _ hx => h_sd_AB k (hsd_AB k hx)⟩
  constructor
  · -- Injectivity
    rw [injective_iff_map_eq_zero]
    intro w hw
    induction w using QuotientAddGroup.induction_on with
    | H z =>
      obtain ⟨w₀, hw₀⟩ := z
      induction w₀ using QuotientAddGroup.induction_on with
      | H w₁ =>
        rw [mapHomology_mk, QuotientAddGroup.eq_zero_iff] at hw
        simp only [boundaries, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
          AddMonoidHom.mem_range] at hw
        obtain ⟨b', hb'⟩ := hw
        induction b' using QuotientAddGroup.induction_on with
        | H b =>
          obtain ⟨m, hm⟩ := h_small (n + 1) b
          obtain ⟨Hm, hHm_A, hHm_AB, hsd_A, hsd_AB⟩ := h_iter_homotopy m
          have h_bd_w₁ : C.boundary n w₁.1 ∈ A.sub (n - 1) := by
            cases n with
            | zero => simp [ChainComplex.boundary]
            | succ k =>
              have hw₁_cyc : (quotientComplex (subcomplexChainComplex (A ⊔ B)) A_AB).d k
                  (QuotientAddGroup.mk w₁) = 0 := hw₀
              simp only [quotientComplex, QuotientAddGroup.lift_mk, AddMonoidHom.comp_apply,
                QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hw₁_cyc
              exact hw₁_cyc
          have h_w₁_diff : w₁.1 - C.d n b ∈ A.sub n := by
            have hb'_eq : (quotientComplex C A).d n (QuotientAddGroup.mk b) =
                QuotientAddGroup.mk w₁.1 := by
              simpa [ι] using hb'
            simp only [quotientComplex, QuotientAddGroup.lift_mk, AddMonoidHom.comp_apply,
              QuotientAddGroup.mk'_apply] at hb'_eq
            rw [QuotientAddGroup.eq] at hb'_eq
            rw [sub_eq_add_neg, add_comm]
            exact hb'_eq
          -- `w₁ - sd^m w₁ = ∂(Hm w₁) + Hm(∂ w₁)` and `sd^m w₁ = ∂(sd^m b) + sd^m(w₁ - ∂b)`
          rw [QuotientAddGroup.eq_zero_iff]
          simp only [boundaries, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
            AddMonoidHom.mem_range]
          let c_AB : (A ⊔ B).sub (n + 1) :=
            ⟨Hm.h n w₁.1 + (sd.iterate m).toFun (n + 1) b,
              ((A ⊔ B).sub (n + 1)).add_mem (hHm_AB n w₁.2) hm⟩
          refine ⟨QuotientAddGroup.mk c_AB, ?_⟩
          simp only [QuotientAddGroup.lift_mk, AddMonoidHom.comp_apply,
            QuotientAddGroup.mk'_apply, AddMonoidHom.codRestrict_apply, AddSubgroup.coe_subtype]
          rw [QuotientAddGroup.eq]
          change -(C.d n (Hm.h n w₁.1 + (sd.iterate m).toFun (n + 1) b)) + w₁.1 ∈ A.sub n
          cases n with
          | zero =>
            have h0 := DFunLike.congr_fun Hm.homotopy_zero w₁.1
            have hcomm := DFunLike.congr_fun ((sd.iterate m).comm 0) b
            simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, ChainMap.id,
              AddMonoidHom.id_apply] at h0 hcomm
            have h_eq : -(C.d 0 (Hm.h 0 w₁.1 + (sd.iterate m).toFun 1 b)) + w₁.1 =
                (sd.iterate m).toFun 0 (w₁.1 - C.d 0 b) := by
              rw [map_add, h0, hcomm, map_sub]
              abel
            rw [h_eq]
            exact hsd_A 0 h_w₁_diff
          | succ k =>
            have hs := DFunLike.congr_fun (Hm.homotopy_succ k) w₁.1
            have hcomm := DFunLike.congr_fun ((sd.iterate m).comm (k + 1)) b
            simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply,
              ChainMap.id, AddMonoidHom.id_apply] at hs hcomm
            have h_eq : -(C.d (k + 1) (Hm.h (k + 1) w₁.1 + (sd.iterate m).toFun (k + 2) b)) + w₁.1 =
                Hm.h k (C.d k w₁.1) + (sd.iterate m).toFun (k + 1) (w₁.1 - C.d (k + 1) b) := by
              rw [map_add, hcomm, map_sub]
              have h_sub : C.d (k + 1) (Hm.h (k + 1) w₁.1) =
                  w₁.1 - (sd.iterate m).toFun (k + 1) w₁.1 - Hm.h k (C.d k w₁.1) := by
                rw [← hs]; abel
              rw [h_sub]
              abel
            rw [h_eq]
            exact (A.sub (k + 1)).add_mem (hHm_A k h_bd_w₁) (hsd_A (k + 1) h_w₁_diff)
  · -- Surjectivity
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H z =>
      obtain ⟨z₀, hz₀⟩ := z
      induction z₀ using QuotientAddGroup.induction_on with
      | H z₁ =>
        obtain ⟨m, hm⟩ := h_small n z₁
        obtain ⟨Hm, hHm_A, _, hsd_A, _⟩ := h_iter_homotopy m
        have h_bd_z₁ : C.boundary n z₁ ∈ A.sub (n - 1) := by
          cases n with
          | zero => simp [ChainComplex.boundary]
          | succ k =>
            have hz₁_cyc : (quotientComplex C A).d k (QuotientAddGroup.mk z₁) = 0 := hz₀
            simp only [quotientComplex, QuotientAddGroup.lift_mk, AddMonoidHom.comp_apply,
              QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hz₁_cyc
            exact hz₁_cyc
        let w₁ : (A ⊔ B).sub n := ⟨(sd.iterate m).toFun n z₁, hm⟩
        have hw₁_cyc : QuotientAddGroup.mk w₁ ∈ cycles (quotientComplex (subcomplexChainComplex (A ⊔ B)) A_AB) n := by
          cases n with
          | zero => simp [cycles, ChainComplex.boundary]
          | succ k =>
            simp only [cycles, ChainComplex.boundary, AddMonoidHom.mem_ker, quotientComplex,
              QuotientAddGroup.lift_mk, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
              QuotientAddGroup.eq_zero_iff]
            have hcomm := DFunLike.congr_fun ((sd.iterate m).comm k) z₁
            simp only [AddMonoidHom.comp_apply] at hcomm
            change C.d k ((sd.iterate m).toFun (k + 1) z₁) ∈ A.sub k
            rw [hcomm]
            exact hsd_A k h_bd_z₁
        refine ⟨QuotientAddGroup.mk ⟨QuotientAddGroup.mk w₁, hw₁_cyc⟩, ?_⟩
        rw [mapHomology_mk, QuotientAddGroup.eq]
        simp only [boundaries, AddSubgroup.mem_comap, AddSubgroup.coe_add, AddSubgroup.coe_neg,
          AddSubgroup.coe_subtype, AddMonoidHom.mem_range]
        refine ⟨QuotientAddGroup.mk (Hm.h n z₁), ?_⟩
        simp only [quotientComplex, QuotientAddGroup.lift_mk, AddMonoidHom.comp_apply,
          QuotientAddGroup.mk'_apply, ι, AddSubgroup.coe_subtype]
        rw [← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
        change -(C.d n (Hm.h n z₁)) + (-(sd.iterate m).toFun n z₁ + z₁) ∈ A.sub n
        cases n with
        | zero =>
          have h0 := DFunLike.congr_fun Hm.homotopy_zero z₁
          simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, ChainMap.id,
            AddMonoidHom.id_apply] at h0
          rw [h0]
          have h_zero : -(z₁ - (sd.iterate m).toFun 0 z₁) + (-(sd.iterate m).toFun 0 z₁ + z₁) = 0 := by
            abel
          rw [h_zero]
          exact (A.sub 0).zero_mem
        | succ k =>
          have hs := DFunLike.congr_fun (Hm.homotopy_succ k) z₁
          simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply,
            ChainMap.id, AddMonoidHom.id_apply] at hs
          have h_sub : -(C.d (k + 1) (Hm.h (k + 1) z₁)) + (-(sd.iterate m).toFun (k + 1) z₁ + z₁) =
              Hm.h k (C.d k z₁) := by
            rw [show -(C.d (k + 1) (Hm.h (k + 1) z₁)) + (-(sd.iterate m).toFun (k + 1) z₁ + z₁) =
                -(C.d (k + 1) (Hm.h (k + 1) z₁)) + (z₁ - (sd.iterate m).toFun (k + 1) z₁) from by abel,
              ← hs]
            abel
          rw [h_sub]
          exact hHm_A k h_bd_z₁

end AbstractExcision

section SingularHomology

open scoped Classical

/-- Homomorphism `ℤ →+ M` sending `1` to `a`. -/
@[expose] def intMulHom {M : Type*} [AddCommGroup M] (a : M) : ℤ →+ M where
  toFun n := n • a
  map_zero' := zero_zsmul a
  map_add' m n := add_zsmul a m n

@[simp]
theorem intMulHom_one {M : Type*} [AddCommGroup M] (a : M) : intMulHom a 1 = a :=
  one_zsmul a

/-- The standard `n`-simplex `Δ^n ⊆ ℝ^{n+1}`. -/
abbrev Simplex (n : ℕ) : Type :=
  {t : Fin (n + 1) → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}

/-- The `i`-th face inclusion `Δ^n → Δ^{n+1}` inserting `0` at coordinate `i`. -/
@[expose] def faceMap (n : ℕ) (i : Fin (n + 2)) : C(Simplex n, Simplex (n + 1)) where
  toFun t := ⟨i.insertNth (0 : ℝ) t.1, by
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.succAboveCases i (by simp) (fun k => ?_) j
      rw [Fin.insertNth_apply_succAbove]
      exact t.2.1 k
    · rw [Fin.sum_insertNth]; simp [t.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · simp only [Fin.insertNth_apply_same]; exact continuous_const
    · simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply k).comp continuous_subtypeVal

theorem insertNth_zero_comm {n : ℕ} (i j : Fin (n + 2)) (hij : i ≤ j) (v : Fin (n + 1) → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) j.succ (0 : ℝ) (i.insertNth (0 : ℝ) v) =
      Fin.insertNth (α := fun _ => ℝ) i.castSucc (0 : ℝ) (j.insertNth (0 : ℝ) v) := by
  ext k
  refine Fin.succAboveCases j.succ (by
    rw [Fin.insertNth_apply_same]
    have hlt : i.castSucc < j.succ := Fin.castSucc_lt_succ_iff.mpr hij
    rw [Fin.insertNth_apply_above hlt]
    simp [Fin.insertNth_apply_same]) (fun m => ?_) k
  · refine Fin.succAboveCases i (by
      have h_eq : j.succ.succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hij)
      rw [h_eq, Fin.insertNth_apply_same, Fin.insertNth_apply_below (Fin.castSucc_lt_succ_iff.mpr hij)]
      simp only [Fin.castPred_castSucc, Fin.insertNth_apply_same]
      exact eq_rec_constant _ _) (fun q => ?_) m
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    have h_comm : j.succ.succAbove (i.succAbove q) = i.castSucc.succAbove (j.succAbove q) := by
      by_cases hqi : q.castSucc < i
      · have hqj : q.castSucc < j := lt_of_lt_of_le hqi hij
        have h1 : i.succAbove q = q.castSucc := Fin.succAbove_of_castSucc_lt _ _ hqi
        have h2 : j.succAbove q = q.castSucc := Fin.succAbove_of_castSucc_lt _ _ hqj
        rw [h1, h2, Fin.succAbove_of_castSucc_lt _ _ (lt_of_lt_of_le (Fin.castSucc_lt_castSucc_iff.mpr hqj)
          (by simp [Fin.le_iff_val_le_val])),
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hqi)]
      · have hiq : i ≤ q.castSucc := le_of_not_gt hqi
        have h1 : i.succAbove q = q.succ := Fin.succAbove_of_le_castSucc _ _ hiq
        rw [h1]
        by_cases hqj : q.castSucc < j
        · have h2 : j.succAbove q = q.castSucc := Fin.succAbove_of_castSucc_lt _ _ hqj
          have h3 : q.succ.castSucc < j.succ := Fin.lt_def.mpr (Nat.succ_lt_succ hqj)
          rw [h2, Fin.succAbove_of_castSucc_lt _ _ h3,
            Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hiq)]
          rfl
        · have hjq : j ≤ q.castSucc := le_of_not_gt hqj
          have h2 : j.succAbove q = q.succ := Fin.succAbove_of_le_castSucc _ _ hjq
          have h3 : j.succ ≤ q.succ.castSucc := by
            simpa [Fin.le_iff_val_le_val] using hjq
          rw [h2, Fin.succAbove_of_le_castSucc _ _ h3,
            Fin.succAbove_of_le_castSucc _ _ (le_trans (Fin.castSucc_le_castSucc_iff.mpr hiq)
              (Fin.castSucc_le_succ _))]
    rw [h_comm, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

theorem faceMap_comp (n : ℕ) (i j : Fin (n + 2)) (hij : i ≤ j) :
    (faceMap (n + 1) j.succ).comp (faceMap n i) =
      (faceMap (n + 1) i.castSucc).comp (faceMap n j) := by
  ext t k
  simp only [ContinuousMap.comp_apply, faceMap, ContinuousMap.coe_mk]
  exact congrFun (insertNth_zero_comm i j hij t.1) k

/-- Singular `n`-chains `C_n(X; ℤ)`. -/
abbrev SingularChain (X : Type*) [TopologicalSpace X] (n : ℕ) : Type _ :=
  C(Simplex n, X) →₀ ℤ

/-- Singular boundary map `∂_n : C_{n+1}(X; ℤ) →+ C_n(X; ℤ)`. -/
@[expose] noncomputable def singularBoundary (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SingularChain X (n + 1) →+ SingularChain X n :=
  Finsupp.liftAddHom fun σ =>
    intMulHom (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.comp (faceMap n i)) 1)

theorem singularBoundary_comp_singularBoundary (X : Type*) [TopologicalSpace X] (n : ℕ) :
    (singularBoundary X n).comp (singularBoundary X (n + 1)) = 0 := by
  refine Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int ?_
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, Finsupp.singleAddHom_apply,
    singularBoundary, Finsupp.liftAddHom_apply_single, intMulHom_one, map_sum, map_zsmul]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_sigma', Finset.univ_sigma_univ]
  let S₁ : Finset (Σ _ : Fin (n + 3), Fin (n + 2)) :=
    Finset.univ.filter (fun p => p.1.1 ≤ p.2.1)
  let S₂ : Finset (Σ _ : Fin (n + 3), Fin (n + 2)) :=
    Finset.univ.filter (fun p => p.2.1 < p.1.1)
  have h_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    have h1 : p.1.1 ≤ p.2.1 := hp1.2
    have h2 : p.2.1 < p.1.1 := hp2.2
    omega
  have h_union : S₁ ∪ S₂ = Finset.univ := by
    ext p
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (le_or_gt p.1.1 p.2.1)
  rw [← h_union, Finset.sum_union h_disj]
  let f : (Σ _ : Fin (n + 3), Fin (n + 2)) → SingularChain X n := fun p =>
    ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
      Finsupp.single (σ.comp ((faceMap (n + 1) p.1).comp (faceMap n p.2))) 1
  change (∑ p ∈ S₁, f p) + (∑ p ∈ S₂, f p) = 0
  have h_bij : ∑ p ∈ S₂, f p = ∑ p ∈ S₁, -(f p) := by
    refine Finset.sum_bij (fun p hp => ⟨⟨p.2.1, by
        rw [Finset.mem_filter] at hp; omega⟩, ⟨p.1.1 - 1, by
        rw [Finset.mem_filter] at hp; omega⟩⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro p hp q hq heq
      rw [Finset.mem_filter] at hp hq
      have h1 : p.2.1 = q.2.1 := by simpa using congrArg (fun x => x.1.1) heq
      have h2 : p.1.1 - 1 = q.1.1 - 1 := by simpa using congrArg (fun x => x.2.1) heq
      have hp1 : 0 < p.1.1 := by omega
      have hq1 : 0 < q.1.1 := by omega
      have h1' : p.1 = q.1 := Fin.ext (by omega)
      have h2' : p.2 = q.2 := Fin.ext h1
      cases p; cases q; simp only at h1' h2'; subst h1'; subst h2'; rfl
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨⟨p.2.succ, ⟨p.1.1, by omega⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp; omega⟩, ?_⟩
      ext <;> simp
    · intro p hp
      rw [Finset.mem_filter] at hp
      dsimp only [f]
      have h_le : (⟨p.2.1, by omega⟩ : Fin (n + 2)) ≤ ⟨p.1.1 - 1, by omega⟩ := by
        simp [Fin.le_iff_val_le_val]; omega
      have h_face := faceMap_comp n ⟨p.2.1, by omega⟩ ⟨p.1.1 - 1, by omega⟩ h_le
      have hp1_eq : (⟨p.1.1 - 1, by omega⟩ : Fin (n + 2)).succ = p.1 := by
        ext; simp; omega
      have hp2_eq : (⟨p.2.1, by omega⟩ : Fin (n + 2)).castSucc = ⟨p.2.1, by omega⟩ := rfl
      rw [hp1_eq] at h_face
      rw [← neg_smul]
      congr 1
      · have h_pow : (-1 : ℤ) ^ p.1.1 = -((-1 : ℤ) ^ (p.1.1 - 1)) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.1.1 ≠ 0)
          rw [hk, pow_succ]
          simp [mul_comm]
        rw [h_pow]
        ring
      · congr 2
  rw [h_bij, Finset.sum_neg_distrib, add_neg_cancel]

/-- The singular chain complex `C_*(X; ℤ)`. -/
noncomputable abbrev singularChainComplex (X : Type*) [TopologicalSpace X] : ChainComplex where
  obj n := SingularChain X n
  d n := singularBoundary X n
  d_comp_d n := singularBoundary_comp_singularBoundary X n

/-- Subcomplex of singular chains supported in `S ⊆ X`. -/
@[expose] noncomputable def subcomplexOfSet (X : Type*) [TopologicalSpace X] (S : Set X) :
    Subcomplex (singularChainComplex X) where
  sub n :=
    { carrier := {c | ∀ σ ∈ c.support, Set.range σ ⊆ S}
      add_mem' := fun ha hb σ hσ => by
        rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
        · exact ha σ h
        · exact hb σ h
      zero_mem' := fun σ hσ => by
        change σ ∈ (0 : SingularChain X n).support at hσ
        rw [Finsupp.support_zero] at hσ
        exact absurd hσ (Finset.notMem_empty _)
      neg_mem' := fun {a} ha σ hσ => ha σ (Finsupp.support_neg a ▸ hσ) }
  d_mem n {c} hc := by
    let subS : AddSubgroup (SingularChain X n) :=
      { carrier := {c' | ∀ σ ∈ c'.support, Set.range σ ⊆ S}
        add_mem' := fun ha hb σ hσ => by
          rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
          · exact ha σ h
          · exact hb σ h
        zero_mem' := fun σ hσ => by
          rw [Finsupp.support_zero] at hσ
          exact absurd hσ (Finset.notMem_empty _)
        neg_mem' := fun {a} ha σ hσ => ha σ (Finsupp.support_neg a ▸ hσ) }
    let c' : SingularChain X (n + 1) := c
    change singularBoundary X n c' ∈ subS
    rw [show c' = ∑ τ ∈ c'.support, Finsupp.single τ (c' τ) from (Finsupp.sum_single c').symm]
    rw [map_sum]
    refine subS.sum_mem fun τ hτ => ?_
    have h_smul : (Finsupp.single τ (c' τ) : SingularChain X (n + 1)) =
        c' τ • Finsupp.single τ (1 : ℤ) := by
      ext x; simp
    rw [h_smul, map_zsmul]
    refine subS.zsmul_mem ?_ (c' τ)
    simp only [singularBoundary, Finsupp.liftAddHom_apply_single, intMulHom_one]
    refine subS.sum_mem fun i _ => subS.zsmul_mem (fun σ hσ => ?_) _
    rw [Finsupp.mem_support_single] at hσ
    rcases hσ with ⟨rfl, _⟩
    rintro x ⟨t, rfl⟩
    exact hc τ hτ ⟨faceMap n i t, rfl⟩

theorem subcomplexOfSet_inf (X : Type*) [TopologicalSpace X] (A B : Set X) :
    subcomplexOfSet X A ⊓ subcomplexOfSet X B = subcomplexOfSet X (A ∩ B) := by
  ext n c
  change c ∈ (subcomplexOfSet X A).sub n ⊓ (subcomplexOfSet X B).sub n ↔
    c ∈ (subcomplexOfSet X (A ∩ B)).sub n
  rw [AddSubgroup.mem_inf]
  change (∀ σ ∈ c.support, Set.range σ ⊆ A) ∧ (∀ σ ∈ c.support, Set.range σ ⊆ B) ↔
    ∀ σ ∈ c.support, Set.range σ ⊆ A ∩ B
  exact ⟨fun ⟨hA, hB⟩ σ hσ => Set.subset_inter (hA σ hσ) (hB σ hσ),
    fun h => ⟨fun σ hσ => (Set.subset_inter_iff.mp (h σ hσ)).1,
      fun σ hσ => (Set.subset_inter_iff.mp (h σ hσ)).2⟩⟩

/-! ### Pushforward and Affine Chains for Barycentric Subdivision -/

/-- Pushforward of singular `k`-chains along a continuous map `f : C(Y, Z)`. -/
@[expose] noncomputable def pushforward {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (k : ℕ) : SingularChain Y k →+ SingularChain Z k :=
  Finsupp.liftAddHom (fun σ => intMulHom (Finsupp.single (f.comp σ) (1 : ℤ)))

theorem pushforward_single {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (k : ℕ) (σ : C(Simplex k, Y)) (a : ℤ) :
    pushforward f k (Finsupp.single σ a) = Finsupp.single (f.comp σ) a := by
  simp [pushforward, intMulHom, Finsupp.smul_single]

theorem pushforward_id {Y : Type*} [TopologicalSpace Y] (k : ℕ) :
    pushforward (ContinuousMap.id Y) k = AddMonoidHom.id (SingularChain Y k) := by
  ext σ a
  simp [pushforward_single]

theorem pushforward_comp {W Y Z : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) (g : C(W, Y)) (k : ℕ) :
    (pushforward f k).comp (pushforward g k) = pushforward (f.comp g) k := by
  ext σ a
  simp [pushforward_single, ContinuousMap.comp_assoc]

theorem single_eq_zsmul {α : Type*} (x : α) (a : ℤ) :
    Finsupp.single x a = a • Finsupp.single x (1 : ℤ) := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem pushforward_comm {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (k : ℕ) :
    (singularBoundary Z k).comp (pushforward f (k + 1)) =
      (pushforward f k).comp (singularBoundary Y k) := by
  refine Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int ?_
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, pushforward_single,
    singularBoundary, Finsupp.liftAddHom_apply_single, intMulHom_one, map_sum, map_zsmul,
    ContinuousMap.comp_assoc]

theorem pushforward_mem_subcomplex {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) {S : Set Z} (k : ℕ) (c : SingularChain Y k)
    (hc : ∀ σ ∈ c.support, Set.range (f.comp σ) ⊆ S) :
    pushforward f k c ∈ (subcomplexOfSet Z S).sub k := by
  let subS := (subcomplexOfSet Z S).sub k
  change pushforward f k c ∈ subS
  rw [show c = ∑ σ ∈ c.support, Finsupp.single σ (c σ) from (Finsupp.sum_single c).symm]
  rw [map_sum]
  refine subS.sum_mem fun σ hσ => ?_
  rw [pushforward_single]
  intro τ hτ
  rw [Finsupp.mem_support_single] at hτ
  rcases hτ with ⟨rfl, _⟩
  exact hc σ hσ

/-- The `i`-th standard vertex of `Simplex n`. -/
@[expose] def Simplex.vertex (n : ℕ) (i : Fin (n + 1)) : Simplex n :=
  ⟨fun j => if j = i then 1 else 0,
    fun j => by by_cases h : j = i <;> simp [h],
    by simp⟩

theorem continuous_fin_sum {k : ℕ} {α : Type*} [TopologicalSpace α]
    (f : Fin k → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a => ∑ i : Fin k, f i a) := by
  induction k with
  | zero => simp [continuous_const]
  | succ k ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih (fun i => f i.succ) (fun i => hf i.succ))

/-- The affine `k`-simplex in `Simplex m` determined by `k + 1` vertices `v`. -/
@[expose] def affineSimplex {m k : ℕ} (v : Fin (k + 1) → Simplex m) : C(Simplex k, Simplex m) where
  toFun t := ⟨fun j => ∑ i : Fin (k + 1), t.1 i * (v i).1 j,
    fun j => Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) ((v i).2.1 j),
    by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (v _).2.2, mul_one, t.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    exact continuous_fin_sum _ fun i =>
      ((continuous_apply i).comp continuous_subtypeVal).mul continuous_const

theorem affineSimplex_comp_faceMap {m k : ℕ} (v : Fin (k + 2) → Simplex m) (i : Fin (k + 2)) :
    (affineSimplex v).comp (faceMap k i) = affineSimplex (v ∘ i.succAbove) := by
  ext t j
  simp only [ContinuousMap.comp_apply, affineSimplex, faceMap, ContinuousMap.coe_mk]
  rw [Fin.sum_univ_succAbove _ i]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem affineSimplex_id (m : ℕ) :
    affineSimplex (Simplex.vertex m) = ContinuousMap.id (Simplex m) := by
  ext t j
  simp [affineSimplex, Simplex.vertex]

theorem affineSimplex_comp {m k r : ℕ} (v : Fin (k + 1) → Simplex m)
    (w : Fin (r + 1) → Simplex k) :
    (affineSimplex v).comp (affineSimplex w) = affineSimplex (fun i => affineSimplex v (w i)) := by
  ext t s
  simp only [ContinuousMap.comp_apply, affineSimplex, ContinuousMap.coe_mk]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The barycenter of `k + 1` vertices in `Simplex m`. -/
@[expose] noncomputable def barycenter {m k : ℕ} (v : Fin (k + 1) → Simplex m) : Simplex m :=
  ⟨fun j => (1 / ((k + 1 : ℕ) : ℝ)) * ∑ i : Fin (k + 1), (v i).1 j,
    fun j => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (v i).2.1 j),
    by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [(v _).2.2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]⟩

theorem affineSimplex_barycenter {m k r : ℕ} (v : Fin (k + 1) → Simplex m)
    (w : Fin (r + 1) → Simplex k) :
    affineSimplex v (barycenter w) = barycenter (fun i => affineSimplex v (w i)) := by
  ext s
  simp only [affineSimplex, barycenter, ContinuousMap.coe_mk]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem barycenter_eq_affineSimplex {m k : ℕ} (v : Fin (k + 1) → Simplex m) :
    barycenter v = affineSimplex v (barycenter (Simplex.vertex k)) := by
  rw [affineSimplex_barycenter]
  congr 1
  ext i j
  simp [affineSimplex, Simplex.vertex]

/-- Formal `ℤ`-linear combinations of affine `k`-simplices in `Simplex m`. -/
abbrev AffineChain (m k : ℕ) : Type :=
  (Fin (k + 1) → Simplex m) →₀ ℤ

/-- Boundary map on `AffineChain`. -/
@[expose] noncomputable def affineBoundary (m k : ℕ) :
    AffineChain m (k + 1) →+ AffineChain m k :=
  Finsupp.liftAddHom (fun v => intMulHom
    (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (v ∘ i.succAbove) (1 : ℤ)))

theorem affineBoundary_single (m k : ℕ) (v : Fin (k + 2) → Simplex m) :
    affineBoundary m k (Finsupp.single v 1) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (v ∘ i.succAbove) 1 := by
  simp [affineBoundary, intMulHom]

/-- Evaluation of an `AffineChain` into `SingularChain (Simplex m) k`. -/
@[expose] noncomputable def evalAffine (m k : ℕ) :
    AffineChain m k →+ SingularChain (Simplex m) k :=
  Finsupp.liftAddHom (fun v => intMulHom (Finsupp.single (affineSimplex v) (1 : ℤ)))

theorem evalAffine_single (m k : ℕ) (v : Fin (k + 1) → Simplex m) (a : ℤ) :
    evalAffine m k (Finsupp.single v a) = Finsupp.single (affineSimplex v) a := by
  simp [evalAffine, intMulHom, Finsupp.smul_single]

theorem evalAffine_comm (m k : ℕ) :
    (singularBoundary (Simplex m) k).comp (evalAffine m (k + 1)) =
      (evalAffine m k).comp (affineBoundary m k) := by
  refine Finsupp.addHom_ext' fun v => AddMonoidHom.ext_int ?_
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, evalAffine_single,
    singularBoundary, Finsupp.liftAddHom_apply_single, intMulHom_one, affineBoundary_single,
    map_sum, map_zsmul, affineSimplex_comp_faceMap]

/-- `∂ ∘ ∂ = 0` on `AffineChain`. -/
theorem affineBoundary_comp_affineBoundary (m k : ℕ) :
    (affineBoundary m k).comp (affineBoundary m (k + 1)) = 0 := by
  refine Finsupp.addHom_ext' fun v => AddMonoidHom.ext_int ?_
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, Finsupp.singleAddHom_apply]
  rw [affineBoundary_single, map_sum]
  simp_rw [map_zsmul, affineBoundary_single, Finset.smul_sum, smul_smul]
  let f : (Σ _ : Fin (k + 3), Fin (k + 2)) → AffineChain m k := fun p =>
    ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
      Finsupp.single ((v ∘ p.1.succAbove) ∘ p.2.succAbove) 1
  change ∑ x : Fin (k + 3), ∑ y : Fin (k + 2), f ⟨x, y⟩ = 0
  rw [← Fintype.sum_sigma (f := fun p : (Σ _ : Fin (k + 3), Fin (k + 2)) => f p)]
  let S₁ : Finset (Σ _ : Fin (k + 3), Fin (k + 2)) :=
    Finset.univ.filter (fun p => p.1.1 ≤ p.2.1)
  let S₂ : Finset (Σ _ : Fin (k + 3), Fin (k + 2)) :=
    Finset.univ.filter (fun p => p.2.1 < p.1.1)
  have h_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    omega
  have h_union : S₁ ∪ S₂ = Finset.univ := by
    ext p
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (le_or_gt p.1.1 p.2.1)
  rw [← h_union, Finset.sum_union h_disj]
  let g : (Σ _ : Fin (k + 3), Fin (k + 2)) → AffineChain m k := fun p =>
    ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
      Finsupp.single ((v ∘ p.1.succAbove) ∘ p.2.succAbove) 1
  change (∑ p ∈ S₁, g p) + (∑ p ∈ S₂, g p) = 0
  have h_bij : ∑ p ∈ S₂, g p = ∑ p ∈ S₁, -(g p) := by
    refine Finset.sum_bij (fun p hp => ⟨⟨p.2.1, by
        rw [Finset.mem_filter] at hp; omega⟩, ⟨p.1.1 - 1, by
        rw [Finset.mem_filter] at hp; omega⟩⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro p hp q hq heq
      rw [Finset.mem_filter] at hp hq
      have h1 : p.2.1 = q.2.1 := by simpa using congrArg (fun x => x.1.1) heq
      have h2 : p.1.1 - 1 = q.1.1 - 1 := by simpa using congrArg (fun x => x.2.1) heq
      have h1' : p.1 = q.1 := Fin.ext (by omega)
      have h2' : p.2 = q.2 := Fin.ext h1
      cases p; cases q; simp only at h1' h2'; subst h1'; subst h2'; rfl
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨⟨p.2.succ, ⟨p.1.1, by omega⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp; omega⟩, ?_⟩
      ext <;> simp
    · intro p hp
      rw [Finset.mem_filter] at hp
      dsimp only [g]
      have h_le : (⟨p.2.1, by omega⟩ : Fin (k + 2)) ≤ ⟨p.1.1 - 1, by omega⟩ := by
        simp [Fin.le_iff_val_le_val]; omega
      have h_succAbove : ∀ (i j : Fin (k + 2)), i ≤ j →
          j.succ.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ j.succAbove := by
        intro i j hij
        ext q
        dsimp [Fin.succAbove]
        split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
          Fin.le_iff_val_le_val] at * <;> omega
      have h_sa := h_succAbove p.2 ⟨p.1.1 - 1, by omega⟩ h_le
      have hp1_eq : (⟨p.1.1 - 1, by omega⟩ : Fin (k + 2)).succ = p.1 := by
        ext; simp; omega
      rw [hp1_eq] at h_sa
      rw [← neg_smul]
      congr 1
      · have h_pow : (-1 : ℤ) ^ p.1.1 = -((-1 : ℤ) ^ (p.1.1 - 1)) := by
          obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.1.1 ≠ 0)
          rw [hr, pow_succ]
          simp [mul_comm]
        rw [h_pow]
        ring
      · congr 1
        rw [Function.comp_assoc, Function.comp_assoc, h_sa]
        rfl
  rw [h_bij, Finset.sum_neg_distrib, add_neg_cancel]

/-- Affine cone operator `b * -` on `AffineChain m k`. -/
@[expose] noncomputable def affineCone {m : ℕ} (b : Simplex m) (k : ℕ) :
    AffineChain m k →+ AffineChain m (k + 1) :=
  Finsupp.liftAddHom (fun v => intMulHom (Finsupp.single (Fin.cons b v) (1 : ℤ)))

theorem affineCone_single {m : ℕ} (b : Simplex m) (k : ℕ)
    (v : Fin (k + 1) → Simplex m) (a : ℤ) :
    affineCone b k (Finsupp.single v a) = Finsupp.single (Fin.cons b v) a := by
  simp [affineCone, intMulHom, Finsupp.smul_single]

/-- Augmentation map `ε : AffineChain m 0 →+ ℤ`. -/
@[expose] noncomputable def affineAug (m : ℕ) : AffineChain m 0 →+ ℤ :=
  Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ)

theorem affineAug_single (m : ℕ) (v : Fin 1 → Simplex m) (a : ℤ) :
    affineAug m (Finsupp.single v a) = a := by
  simp [affineAug]

theorem affineAug_boundary_zero (m : ℕ) (c : AffineChain m 1) :
    affineAug m (affineBoundary m 0 c) = 0 := by
  rw [show c = ∑ v ∈ c.support, Finsupp.single v (c v) from (Finsupp.sum_single c).symm]
  simp_rw [map_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [single_eq_zsmul v (c v), map_zsmul, map_zsmul, affineBoundary_single, Fin.sum_univ_two,
    map_add]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul, Nat.one_mod, pow_one,
    neg_smul, map_neg, affineAug_single]
  ring

theorem affineBoundary_affineCone_zero {m : ℕ} (b : Simplex m) (c : AffineChain m 0)
    (hc : affineAug m c = 0) :
    affineBoundary m 0 (affineCone b 0 c) = c := by
  have h_eq : affineBoundary m 0 (affineCone b 0 c) =
      c - affineAug m c • Finsupp.single (fun _ => b) 1 := by
    rw [show c = ∑ v ∈ c.support, Finsupp.single v (c v) from (Finsupp.sum_single c).symm]
    simp_rw [map_sum]
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [single_eq_zsmul (α := Fin 1 → Simplex m) v (c v), map_zsmul, affineCone_single, map_zsmul,
      map_zsmul, affineBoundary_single, Fin.sum_univ_two]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul, Nat.one_mod, pow_one,
      neg_smul, affineAug_single, smul_eq_mul, mul_one]
    have h0 : Fin.cons b v ∘ (0 : Fin 2).succAbove = v := by
      ext i; fin_cases i; rfl
    have h1 : Fin.cons b v ∘ (1 : Fin 2).succAbove = fun _ => b := by
      ext i; fin_cases i; rfl
    rw [h0, h1, ← sub_eq_add_neg, smul_sub]
  rw [h_eq, hc, zero_smul, sub_zero]

theorem affineBoundary_affineCone_succ {m : ℕ} (b : Simplex m) (k : ℕ)
    (c : AffineChain m (k + 1)) :
    affineBoundary m (k + 1) (affineCone b (k + 1) c) =
      c - affineCone b k (affineBoundary m k c) := by
  rw [show c = ∑ v ∈ c.support, Finsupp.single v (c v) from (Finsupp.sum_single c).symm]
  simp_rw [map_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [single_eq_zsmul (α := Fin (k + 2) → Simplex m) v (c v), map_zsmul, affineCone_single,
    map_zsmul, map_zsmul, map_zsmul, affineBoundary_single, Fin.sum_univ_succ]
  have h0 : Fin.cons b v ∘ (0 : Fin (k + 3)).succAbove = v := by
    ext i; simp [Fin.succAbove_zero]
  have h_succ : ∀ j : Fin (k + 2),
      Fin.cons b v ∘ j.succ.succAbove = Fin.cons b (v ∘ j.succAbove) := by
    intro j; ext i
    refine Fin.cases rfl (fun r => by
      simp only [Function.comp_apply, Fin.cons_succ]
      dsimp [Fin.succAbove]
      simp only [Fin.succ_lt_succ_iff]
      split_ifs <;> rfl) i
  simp only [Fin.val_zero, pow_zero, one_smul, h0, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib]
  rw [affineBoundary_single, map_sum]
  simp_rw [map_zsmul, affineCone_single, h_succ]
  rw [← sub_eq_add_neg, ← smul_sub]

/-- Barycentric subdivision on `AffineChain m n`. -/
@[expose] noncomputable def sdAffine (m : ℕ) : (n : ℕ) → AffineChain m n →+ AffineChain m n
  | 0 => AddMonoidHom.id (AffineChain m 0)
  | n + 1 =>
    Finsupp.liftAddHom (fun v =>
      intMulHom (affineCone (barycenter v) n (sdAffine m n (affineBoundary m n (Finsupp.single v 1)))))

theorem sdAffine_zero (m : ℕ) : sdAffine m 0 = AddMonoidHom.id (AffineChain m 0) := rfl

theorem sdAffine_succ_single (m n : ℕ) (v : Fin (n + 2) → Simplex m) :
    sdAffine m (n + 1) (Finsupp.single v 1) =
      affineCone (barycenter v) n (sdAffine m n (affineBoundary m n (Finsupp.single v 1))) := by
  simp [sdAffine, intMulHom]

theorem sdAffine_comm (m n : ℕ) :
    (affineBoundary m n).comp (sdAffine m (n + 1)) = (sdAffine m n).comp (affineBoundary m n) := by
  induction n with
  | zero =>
    refine Finsupp.addHom_ext' fun v => AddMonoidHom.ext_int ?_
    simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, sdAffine_zero,
      AddMonoidHom.id_apply, sdAffine_succ_single]
    exact affineBoundary_affineCone_zero (barycenter v) _ (affineAug_boundary_zero m _)
  | succ k ih =>
    refine Finsupp.addHom_ext' fun v => AddMonoidHom.ext_int ?_
    simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, sdAffine_succ_single]
    rw [affineBoundary_affineCone_succ]
    have h_zero : affineBoundary m k (sdAffine m (k + 1) (affineBoundary m (k + 1) (Finsupp.single v 1))) = 0 := by
      have h1 := DFunLike.congr_fun ih (affineBoundary m (k + 1) (Finsupp.single v 1))
      simp only [AddMonoidHom.comp_apply] at h1
      rw [h1]
      have h2 := DFunLike.congr_fun (affineBoundary_comp_affineBoundary m k) (Finsupp.single v 1)
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] at h2
      rw [h2, map_zero]
    rw [h_zero, map_zero, sub_zero]

/-- Chain homotopy `H` between `id` and `sdAffine` on `AffineChain`. -/
@[expose] noncomputable def HAffine (m : ℕ) : (n : ℕ) → AffineChain m n →+ AffineChain m (n + 1)
  | 0 => 0
  | n + 1 =>
    Finsupp.liftAddHom (fun v =>
      intMulHom (affineCone (barycenter v) (n + 1) (Finsupp.single v 1 -
        sdAffine m (n + 1) (Finsupp.single v 1) -
        HAffine m n (affineBoundary m n (Finsupp.single v 1)))))

theorem HAffine_succ_single (m n : ℕ) (v : Fin (n + 2) → Simplex m) :
    HAffine m (n + 1) (Finsupp.single v 1) =
      affineCone (barycenter v) (n + 1) (Finsupp.single v 1 -
        sdAffine m (n + 1) (Finsupp.single v 1) -
        HAffine m n (affineBoundary m n (Finsupp.single v 1))) := by
  simp [HAffine, intMulHom]

theorem HAffine_homotopy_zero (m : ℕ) :
    (affineBoundary m 0).comp (HAffine m 0) =
      AddMonoidHom.id (AffineChain m 0) - sdAffine m 0 := by
  ext v a
  simp [HAffine, sdAffine]

theorem HAffine_homotopy_succ (m n : ℕ) :
    (affineBoundary m (n + 1)).comp (HAffine m (n + 1)) +
      (HAffine m n).comp (affineBoundary m n) =
      AddMonoidHom.id (AffineChain m (n + 1)) - sdAffine m (n + 1) := by
  induction n with
  | zero =>
    refine Finsupp.addHom_ext' fun v => AddMonoidHom.ext_int ?_
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply, Finsupp.singleAddHom_apply, HAffine_succ_single,
      affineBoundary_affineCone_succ]
    have h_bd : affineBoundary m 0 (Finsupp.single v 1 - sdAffine m 1 (Finsupp.single v 1) -
        HAffine m 0 (affineBoundary m 0 (Finsupp.single v 1))) = 0 := by
      rw [map_sub, map_sub]
      have h1 := DFunLike.congr_fun (sdAffine_comm m 0) (Finsupp.single v 1)
      have h2 := DFunLike.congr_fun (HAffine_homotopy_zero m) (affineBoundary m 0 (Finsupp.single v 1))
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply] at h1 h2
      rw [h1, h2]
      abel
    rw [h_bd, map_zero, sub_zero]
    abel
  | succ k ih =>
    refine Finsupp.addHom_ext' fun v => AddMonoidHom.ext_int ?_
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply, Finsupp.singleAddHom_apply, HAffine_succ_single,
      affineBoundary_affineCone_succ]
    have h_bd : affineBoundary m (k + 1) (Finsupp.single v 1 - sdAffine m (k + 2) (Finsupp.single v 1) -
        HAffine m (k + 1) (affineBoundary m (k + 1) (Finsupp.single v 1))) = 0 := by
      rw [map_sub, map_sub]
      have h1 := DFunLike.congr_fun (sdAffine_comm m (k + 1)) (Finsupp.single v 1)
      have h2 := DFunLike.congr_fun ih (affineBoundary m (k + 1) (Finsupp.single v 1))
      have h3 := DFunLike.congr_fun (affineBoundary_comp_affineBoundary m k) (Finsupp.single v 1)
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply,
        AddMonoidHom.id_apply, AddMonoidHom.zero_apply] at h1 h2 h3
      have h_ha : affineBoundary m (k + 1) (HAffine m (k + 1) (affineBoundary m (k + 1) (Finsupp.single v 1))) =
          affineBoundary m (k + 1) (Finsupp.single v 1) -
            sdAffine m (k + 1) (affineBoundary m (k + 1) (Finsupp.single v 1)) := by
        rw [h3, map_zero, add_zero] at h2
        exact h2
      rw [h1, h_ha]
      abel
    rw [h_bd, map_zero, sub_zero]
    abel

/-! ### Barycentric Subdivision and Chain Homotopy on Singular Chains -/

/-- Universal barycentric subdivision `n`-chain on `Simplex n`. -/
@[expose] noncomputable def sdStd (n : ℕ) : SingularChain (Simplex n) n :=
  evalAffine n n (sdAffine n n (Finsupp.single (Simplex.vertex n) 1))

/-- Universal chain homotopy `(n + 1)`-chain on `Simplex n`. -/
@[expose] noncomputable def HStd (n : ℕ) : SingularChain (Simplex n) (n + 1) :=
  evalAffine n (n + 1) (HAffine n n (Finsupp.single (Simplex.vertex n) 1))

/-- Pushforward of `AffineChain` along `affineSimplex v`. -/
@[expose] noncomputable def liftAffine {m n : ℕ} (v : Fin (n + 1) → Simplex m) (k : ℕ) :
    AffineChain n k →+ AffineChain m k :=
  Finsupp.liftAddHom (fun u => intMulHom (Finsupp.single (fun i => affineSimplex v (u i)) (1 : ℤ)))

theorem liftAffine_single {m n : ℕ} (v : Fin (n + 1) → Simplex m) (k : ℕ)
    (u : Fin (k + 1) → Simplex n) (a : ℤ) :
    liftAffine v k (Finsupp.single u a) = Finsupp.single (fun i => affineSimplex v (u i)) a := by
  simp [liftAffine, intMulHom, Finsupp.smul_single]

theorem liftAffine_boundary {m n : ℕ} (v : Fin (n + 1) → Simplex m) (k : ℕ) :
    (liftAffine v k).comp (affineBoundary n k) =
      (affineBoundary m k).comp (liftAffine v (k + 1)) := by
  refine Finsupp.addHom_ext' fun u => AddMonoidHom.ext_int ?_
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, affineBoundary_single,
    map_sum, liftAffine_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, liftAffine_single]
  rfl

theorem liftAffine_cone {m n : ℕ} (v : Fin (n + 1) → Simplex m) (b : Simplex n) (k : ℕ)
    (c : AffineChain n k) :
    liftAffine v (k + 1) (affineCone b k c) =
      affineCone (affineSimplex v b) k (liftAffine v k c) := by
  rw [show c = ∑ u ∈ c.support, Finsupp.single u (c u) from (Finsupp.sum_single c).symm]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [single_eq_zsmul u (c u), map_zsmul, map_zsmul, map_zsmul, map_zsmul, affineCone_single,
    liftAffine_single, liftAffine_single, affineCone_single]
  congr 2
  ext i
  refine Fin.cases rfl (fun j => rfl) i

theorem sdAffine_naturality {m n : ℕ} (v : Fin (n + 1) → Simplex m) (k : ℕ) :
    (sdAffine m k).comp (liftAffine v k) = (liftAffine v k).comp (sdAffine n k) := by
  induction k with
  | zero =>
    ext u a
    simp [sdAffine_zero]
  | succ r ih =>
    refine Finsupp.addHom_ext' fun u => AddMonoidHom.ext_int ?_
    simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, liftAffine_single,
      sdAffine_succ_single, ← affineSimplex_barycenter v u]
    rw [liftAffine_cone]
    congr 1
    have h_bd := DFunLike.congr_fun (liftAffine_boundary v r) (Finsupp.single u 1)
    simp only [AddMonoidHom.comp_apply, liftAffine_single] at h_bd
    rw [← h_bd]
    have h_ih := DFunLike.congr_fun ih (affineBoundary n r (Finsupp.single u 1))
    simp only [AddMonoidHom.comp_apply] at h_ih
    exact h_ih

theorem HAffine_naturality {m n : ℕ} (v : Fin (n + 1) → Simplex m) (k : ℕ) :
    (HAffine m k).comp (liftAffine v k) = (liftAffine v (k + 1)).comp (HAffine n k) := by
  induction k with
  | zero =>
    ext u a
    simp [HAffine]
  | succ r ih =>
    refine Finsupp.addHom_ext' fun u => AddMonoidHom.ext_int ?_
    simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, liftAffine_single,
      HAffine_succ_single, ← affineSimplex_barycenter v u]
    rw [liftAffine_cone]
    congr 1
    rw [map_sub, map_sub]
    congr 1
    · congr 1
      · exact (liftAffine_single v (r + 1) u 1).symm
      · have h_sd := DFunLike.congr_fun (sdAffine_naturality v (r + 1)) (Finsupp.single u 1)
        simp only [AddMonoidHom.comp_apply, liftAffine_single] at h_sd
        exact h_sd
    · have h_bd := DFunLike.congr_fun (liftAffine_boundary v r) (Finsupp.single u 1)
      simp only [AddMonoidHom.comp_apply, liftAffine_single] at h_bd
      rw [← h_bd]
      exact DFunLike.congr_fun ih (affineBoundary n r (Finsupp.single u 1))

theorem evalAffine_liftAffine {m n : ℕ} (v : Fin (n + 1) → Simplex m) (k : ℕ) :
    (evalAffine m k).comp (liftAffine v k) =
      (pushforward (affineSimplex v) k).comp (evalAffine n k) := by
  ext u a
  simp [liftAffine_single, evalAffine_single, pushforward_single, affineSimplex_comp]

theorem pushforward_evalAffine_sdAffine {m n : ℕ} (v : Fin (n + 1) → Simplex m) :
    pushforward (affineSimplex v) n (sdStd n) =
      evalAffine m n (sdAffine m n (Finsupp.single v 1)) := by
  have h1 := DFunLike.congr_fun (evalAffine_liftAffine v n)
    (sdAffine n n (Finsupp.single (Simplex.vertex n) 1))
  have h2 := DFunLike.congr_fun (sdAffine_naturality v n) (Finsupp.single (Simplex.vertex n) 1)
  simp only [AddMonoidHom.comp_apply, liftAffine_single] at h1 h2
  rw [show (fun i => affineSimplex v (Simplex.vertex n i)) = v from by
    ext i j; simp [affineSimplex, Simplex.vertex]] at h2
  rw [← h2] at h1
  exact h1.symm

theorem pushforward_evalAffine_HAffine {m n : ℕ} (v : Fin (n + 1) → Simplex m) :
    pushforward (affineSimplex v) (n + 1) (HStd n) =
      evalAffine m (n + 1) (HAffine m n (Finsupp.single v 1)) := by
  have h1 := DFunLike.congr_fun (evalAffine_liftAffine v (n + 1))
    (HAffine n n (Finsupp.single (Simplex.vertex n) 1))
  have h2 := DFunLike.congr_fun (HAffine_naturality v n) (Finsupp.single (Simplex.vertex n) 1)
  simp only [AddMonoidHom.comp_apply, liftAffine_single] at h1 h2
  rw [show (fun i => affineSimplex v (Simplex.vertex n i)) = v from by
    ext i j; simp [affineSimplex, Simplex.vertex]] at h2
  rw [← h2] at h1
  exact h1.symm

/-- Barycentric subdivision chain map `sd : C_*(X) → C_*(X)`. -/
@[expose] noncomputable def barycentricSubdivision (X : Type*) [TopologicalSpace X] :
    ChainMap (singularChainComplex X) (singularChainComplex X) where
  toFun k := Finsupp.liftAddHom (fun σ => intMulHom (pushforward σ k (sdStd k)))
  comm k := by
    dsimp only [singularChainComplex]
    refine Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int ?_
    erw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, Finsupp.liftAddHom_apply_single,
      intMulHom_one]
    have h_comm := DFunLike.congr_fun (pushforward_comm σ k) (sdStd (k + 1))
    simp only [AddMonoidHom.comp_apply] at h_comm
    rw [h_comm]
    have h_sd_comm : singularBoundary (Simplex (k + 1)) k (sdStd (k + 1)) =
        ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • pushforward (faceMap k i) k (sdStd k) := by
      simp only [sdStd]
      have h_ev := DFunLike.congr_fun (evalAffine_comm (k + 1) k)
        (sdAffine (k + 1) (k + 1) (Finsupp.single (Simplex.vertex (k + 1)) 1))
      have h_sd := DFunLike.congr_fun (sdAffine_comm (k + 1) k)
        (Finsupp.single (Simplex.vertex (k + 1)) 1)
      simp only [AddMonoidHom.comp_apply] at h_ev h_sd
      rw [h_ev, h_sd, affineBoundary_single, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, map_zsmul]
      congr 1
      have h_pf := pushforward_evalAffine_sdAffine (Simplex.vertex (k + 1) ∘ i.succAbove)
      have h_fm : affineSimplex (Simplex.vertex (k + 1) ∘ i.succAbove) = faceMap k i := by
        rw [← affineSimplex_comp_faceMap, affineSimplex_id, ContinuousMap.id_comp]
      rw [h_fm] at h_pf
      exact h_pf.symm
    rw [h_sd_comm, map_sum]
    simp_rw [map_zsmul, ← AddMonoidHom.comp_apply (pushforward σ k) (pushforward _ k),
      pushforward_comp]
    have h_bd : singularBoundary X k (Finsupp.single σ 1) =
        ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.comp (faceMap k i)) 1 := by
      simp [singularBoundary, intMulHom]
    rw [h_bd, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Finsupp.liftAddHom_apply_single, intMulHom_one]

/-- Chain homotopy `H : id ≃ sd` for barycentric subdivision. -/
@[expose] noncomputable def barycentricHomotopy (X : Type*) [TopologicalSpace X] :
    ChainHomotopy (ChainMap.id (singularChainComplex X)) (barycentricSubdivision X) where
  h k := Finsupp.liftAddHom (fun σ => intMulHom (pushforward σ (k + 1) (HStd k)))
  homotopy_zero := by
    dsimp only [singularChainComplex]
    refine Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int ?_
    change (singularBoundary X 0)
        ((Finsupp.liftAddHom (fun τ => intMulHom (pushforward τ 1 (HStd 0)))) (Finsupp.single σ 1)) =
      Finsupp.single σ 1 - (barycentricSubdivision X).toFun 0 (Finsupp.single σ 1)
    erw [Finsupp.liftAddHom_apply_single, intMulHom_one]
    dsimp only [barycentricSubdivision]
    erw [Finsupp.liftAddHom_apply_single, intMulHom_one]
    simp [HStd, HAffine, sdStd, sdAffine_zero, evalAffine_single,
      affineSimplex_id, pushforward_single]
  homotopy_succ k := by
    let sdk : SingularChain X (k + 1) →+ SingularChain X (k + 1) :=
      (barycentricSubdivision X).toFun (k + 1)
    change (singularBoundary X (k + 1)).comp (Finsupp.liftAddHom (fun σ => intMulHom (pushforward σ (k + 2) (HStd (k + 1))))) +
        (Finsupp.liftAddHom (fun σ => intMulHom (pushforward σ (k + 1) (HStd k)))).comp (singularBoundary X k) =
      AddMonoidHom.id (SingularChain X (k + 1)) - sdk
    refine Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int ?_
    simp only [sdk, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply,
      Finsupp.liftAddHom_apply_single, intMulHom_one]
    erw [AddMonoidHom.sub_apply, AddMonoidHom.id_apply]
    have h_comm := DFunLike.congr_fun (pushforward_comm σ (k + 1)) (HStd (k + 1))
    simp only [AddMonoidHom.comp_apply] at h_comm
    change (singularBoundary X (k + 1)) ((pushforward σ (k + 2)) (HStd (k + 1))) +
        (Finsupp.liftAddHom (fun σ => intMulHom (pushforward σ (k + 1) (HStd k))))
          ((singularBoundary X k) (Finsupp.single σ 1)) =
      Finsupp.single σ 1 - sdk (Finsupp.single σ 1)
    rw [h_comm]
    have h_bd : singularBoundary X k (Finsupp.single σ 1) =
        ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.comp (faceMap k i)) 1 := by
      simp [singularBoundary, intMulHom]
    rw [h_bd, map_sum]
    simp_rw [map_zsmul, Finsupp.liftAddHom_apply_single, intMulHom_one,
      ← pushforward_comp, AddMonoidHom.comp_apply]
    have h_hom : singularBoundary (Simplex (k + 1)) (k + 1) (HStd (k + 1)) +
        ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • pushforward (faceMap k i) (k + 1) (HStd k) =
        Finsupp.single (ContinuousMap.id (Simplex (k + 1))) 1 - sdStd (k + 1) := by
      have h_ev := DFunLike.congr_fun (evalAffine_comm (k + 1) (k + 1))
        (HAffine (k + 1) (k + 1) (Finsupp.single (Simplex.vertex (k + 1)) 1))
      have h_ha := DFunLike.congr_fun (HAffine_homotopy_succ (k + 1) k)
        (Finsupp.single (Simplex.vertex (k + 1)) 1)
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply,
        AddMonoidHom.id_apply] at h_ev h_ha
      have h_sum_eq : ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
          pushforward (faceMap k i) (k + 1) (HStd k) =
          evalAffine (k + 1) (k + 1) (HAffine (k + 1) k
            (affineBoundary (k + 1) k (Finsupp.single (Simplex.vertex (k + 1)) 1))) := by
        rw [affineBoundary_single, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, map_zsmul]
        congr 1
        have h_pf := pushforward_evalAffine_HAffine (Simplex.vertex (k + 1) ∘ i.succAbove)
        have h_fm : affineSimplex (Simplex.vertex (k + 1) ∘ i.succAbove) = faceMap k i := by
          rw [← affineSimplex_comp_faceMap, affineSimplex_id, ContinuousMap.id_comp]
        rw [h_fm] at h_pf
        exact h_pf
      rw [h_sum_eq]
      simp only [HStd, sdStd]
      rw [h_ev, ← map_add, h_ha, map_sub, evalAffine_single, affineSimplex_id]
    simp_rw [← map_zsmul (pushforward σ (k + 1))]
    rw [← map_sum, ← map_add, h_hom, map_sub, pushforward_single, ContinuousMap.comp_id]
    simp [sdk, barycentricSubdivision, intMulHom]

theorem barycentricSubdivision_mem_subcomplex {X : Type*} [TopologicalSpace X] (S : Set X)
    (k : ℕ) {x : SingularChain X k} (hx : x ∈ (subcomplexOfSet X S).sub k) :
    (barycentricSubdivision X).toFun k x ∈ (subcomplexOfSet X S).sub k := by
  let subS := (subcomplexOfSet X S).sub k
  let f : SingularChain X k →+ SingularChain X k := (barycentricSubdivision X).toFun k
  change f x ∈ subS
  rw [show x = ∑ σ ∈ x.support, Finsupp.single σ (x σ) from (Finsupp.sum_single x).symm, map_sum]
  refine subS.sum_mem fun σ hσ => ?_
  rw [single_eq_zsmul σ (x σ), map_zsmul]
  refine subS.zsmul_mem ?_ (x σ)
  dsimp only [f, barycentricSubdivision]
  erw [Finsupp.liftAddHom_apply_single, intMulHom_one]
  refine pushforward_mem_subcomplex σ k (sdStd k) fun τ _ => ?_
  rintro y ⟨t, rfl⟩
  exact hx σ hσ ⟨τ t, rfl⟩

theorem barycentricHomotopy_mem_subcomplex {X : Type*} [TopologicalSpace X] (S : Set X)
    (k : ℕ) {x : SingularChain X k} (hx : x ∈ (subcomplexOfSet X S).sub k) :
    (barycentricHomotopy X).h k x ∈ (subcomplexOfSet X S).sub (k + 1) := by
  let subS := (subcomplexOfSet X S).sub (k + 1)
  let f : SingularChain X k →+ SingularChain X (k + 1) := (barycentricHomotopy X).h k
  change f x ∈ subS
  rw [show x = ∑ σ ∈ x.support, Finsupp.single σ (x σ) from (Finsupp.sum_single x).symm, map_sum]
  refine subS.sum_mem fun σ hσ => ?_
  rw [single_eq_zsmul σ (x σ), map_zsmul]
  refine subS.zsmul_mem ?_ (x σ)
  dsimp only [f, barycentricHomotopy]
  erw [Finsupp.liftAddHom_apply_single, intMulHom_one]
  refine pushforward_mem_subcomplex σ (k + 1) (HStd k) fun τ _ => ?_
  rintro y ⟨t, rfl⟩
  exact hx σ hσ ⟨τ t, rfl⟩

theorem barycentricSubdivision_mem_sup {X : Type*} [TopologicalSpace X] (A B : Set X)
    (k : ℕ) {x : SingularChain X k} (hx : x ∈ (subcomplexOfSet X A ⊔ subcomplexOfSet X B).sub k) :
    (barycentricSubdivision X).toFun k x ∈ (subcomplexOfSet X A ⊔ subcomplexOfSet X B).sub k := by
  let x' : (singularChainComplex X).obj k := x
  have hx' : x' ∈ (subcomplexOfSet X A).sub k ⊔ (subcomplexOfSet X B).sub k := hx
  rw [AddSubgroup.mem_sup] at hx'
  rcases hx' with ⟨a, ha, b, hb, hab⟩
  have hx_eq : x' = a + b := hab.symm
  change (barycentricSubdivision X).toFun k x' ∈
    (subcomplexOfSet X A).sub k ⊔ (subcomplexOfSet X B).sub k
  rw [hx_eq, map_add]
  exact ((subcomplexOfSet X A).sub k ⊔ (subcomplexOfSet X B).sub k).add_mem
    ((le_sup_left : (subcomplexOfSet X A).sub k ≤ _) (barycentricSubdivision_mem_subcomplex A k ha))
    ((le_sup_right : (subcomplexOfSet X B).sub k ≤ _) (barycentricSubdivision_mem_subcomplex B k hb))

theorem barycentricHomotopy_mem_sup {X : Type*} [TopologicalSpace X] (A B : Set X)
    (k : ℕ) {x : SingularChain X k} (hx : x ∈ (subcomplexOfSet X A ⊔ subcomplexOfSet X B).sub k) :
    (barycentricHomotopy X).h k x ∈ (subcomplexOfSet X A ⊔ subcomplexOfSet X B).sub (k + 1) := by
  let x' : (singularChainComplex X).obj k := x
  have hx' : x' ∈ (subcomplexOfSet X A).sub k ⊔ (subcomplexOfSet X B).sub k := hx
  rw [AddSubgroup.mem_sup] at hx'
  rcases hx' with ⟨a, ha, b, hb, hab⟩
  have hx_eq : x' = a + b := hab.symm
  change (barycentricHomotopy X).h k x' ∈
    (subcomplexOfSet X A).sub (k + 1) ⊔ (subcomplexOfSet X B).sub (k + 1)
  rw [hx_eq, map_add]
  exact ((subcomplexOfSet X A).sub (k + 1) ⊔ (subcomplexOfSet X B).sub (k + 1)).add_mem
    ((le_sup_left : (subcomplexOfSet X A).sub (k + 1) ≤ _) (barycentricHomotopy_mem_subcomplex A k ha))
    ((le_sup_right : (subcomplexOfSet X B).sub (k + 1) ≤ _) (barycentricHomotopy_mem_subcomplex B k hb))

/-! ### Mesh Diameter Shrinking and Lebesgue Number Lemma -/

/-- Diameter of the vertex set of an affine `k`-simplex in `Simplex m`. -/
@[expose] noncomputable def simplexDiam {m k : ℕ} (v : Fin (k + 1) → Simplex m) : ℝ :=
  Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ (fun p : Fin (k + 1) × Fin (k + 1) => dist (v p.1) (v p.2))

theorem dist_le_simplexDiam {m k : ℕ} (v : Fin (k + 1) → Simplex m) (i j : Fin (k + 1)) :
    dist (v i) (v j) ≤ simplexDiam v :=
  Finset.le_sup' (fun p : Fin (k + 1) × Fin (k + 1) => dist (v p.1) (v p.2))
    (Finset.mem_univ (i, j))

theorem simplexDiam_nonneg {m k : ℕ} (v : Fin (k + 1) → Simplex m) :
    0 ≤ simplexDiam v :=
  (dist_self (v 0)).symm.le.trans (dist_le_simplexDiam v 0 0)

theorem dist_affineSimplex_vertex_le {m k : ℕ} (v : Fin (k + 1) → Simplex m)
    (t : Simplex k) (i₀ : Fin (k + 1)) :
    dist (affineSimplex v t) (v i₀) ≤ simplexDiam v := by
  change dist (fun j => ∑ i : Fin (k + 1), t.1 i * (v i).1 j) (v i₀).1 ≤ simplexDiam v
  rw [dist_pi_le_iff (simplexDiam_nonneg v)]
  intro j
  rw [Real.dist_eq, show (v i₀).1 j = ∑ i : Fin (k + 1), t.1 i * (v i₀).1 j by
    rw [← Finset.sum_mul, t.2.2, one_mul]]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin (k + 1), (t.1 i * (v i).1 j - t.1 i * (v i₀).1 j)|
      ≤ ∑ i : Fin (k + 1), |t.1 i * (v i).1 j - t.1 i * (v i₀).1 j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (k + 1), t.1 i * |(v i).1 j - (v i₀).1 j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (t.2.1 i)]
    _ ≤ ∑ i : Fin (k + 1), t.1 i * simplexDiam v := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (t.2.1 i)
        calc
          |(v i).1 j - (v i₀).1 j| = dist ((v i).1 j) ((v i₀).1 j) := (Real.dist_eq _ _).symm
          _ ≤ dist (v i) (v i₀) := dist_le_pi_dist (v i).1 (v i₀).1 j
          _ ≤ simplexDiam v := dist_le_simplexDiam v i i₀
    _ = simplexDiam v := by rw [← Finset.sum_mul, t.2.2, one_mul]

theorem dist_affineSimplex_le {m k : ℕ} (v : Fin (k + 1) → Simplex m) (t s : Simplex k) :
    dist (affineSimplex v t) (affineSimplex v s) ≤ simplexDiam v := by
  change dist (affineSimplex v t).1 (fun j => ∑ i : Fin (k + 1), s.1 i * (v i).1 j) ≤ simplexDiam v
  rw [dist_pi_le_iff (simplexDiam_nonneg v)]
  intro j
  rw [Real.dist_eq, show (affineSimplex v t).1 j = ∑ i : Fin (k + 1), s.1 i * (affineSimplex v t).1 j by
    rw [← Finset.sum_mul, s.2.2, one_mul]]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin (k + 1), (s.1 i * (affineSimplex v t).1 j - s.1 i * (v i).1 j)|
      ≤ ∑ i : Fin (k + 1), |s.1 i * (affineSimplex v t).1 j - s.1 i * (v i).1 j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (k + 1), s.1 i * |(affineSimplex v t).1 j - (v i).1 j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (s.2.1 i)]
    _ ≤ ∑ i : Fin (k + 1), s.1 i * simplexDiam v := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (s.2.1 i)
        calc
          |(affineSimplex v t).1 j - (v i).1 j| =
              dist ((affineSimplex v t).1 j) ((v i).1 j) := (Real.dist_eq _ _).symm
          _ ≤ dist (affineSimplex v t) (v i) := dist_le_pi_dist (affineSimplex v t).1 (v i).1 j
          _ ≤ simplexDiam v := dist_affineSimplex_vertex_le v t i
    _ = simplexDiam v := by rw [← Finset.sum_mul, s.2.2, one_mul]

theorem dist_barycenter_vertex_le {m k : ℕ} (v : Fin (k + 1) → Simplex m) (i₀ : Fin (k + 1)) :
    dist (barycenter v) (v i₀) ≤ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * simplexDiam v := by
  have h_nonneg : 0 ≤ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * simplexDiam v :=
    mul_nonneg (by positivity) (simplexDiam_nonneg v)
  change dist (fun j => (1 / ((k + 1 : ℕ) : ℝ)) * ∑ i : Fin (k + 1), (v i).1 j) (v i₀).1 ≤ _
  rw [dist_pi_le_iff h_nonneg]
  intro j
  rw [Real.dist_eq]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h_eq : (1 / ((k + 1 : ℕ) : ℝ)) * ∑ i : Fin (k + 1), (v i).1 j - (v i₀).1 j =
      (1 / ((k + 1 : ℕ) : ℝ)) * ∑ i : Fin (k + 1), ((v i).1 j - (v i₀).1 j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub]
    field_simp [hk1]
  rw [h_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ))]
  have h_sum_le : |∑ i : Fin (k + 1), ((v i).1 j - (v i₀).1 j)| ≤ (k : ℝ) * simplexDiam v := by
    calc
      |∑ i : Fin (k + 1), ((v i).1 j - (v i₀).1 j)|
        ≤ ∑ i : Fin (k + 1), |(v i).1 j - (v i₀).1 j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.univ.erase i₀, |(v i).1 j - (v i₀).1 j| := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), sub_self, abs_zero, zero_add]
      _ ≤ ∑ _i ∈ Finset.univ.erase i₀, simplexDiam v := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc
            |(v i).1 j - (v i₀).1 j| = dist ((v i).1 j) ((v i₀).1 j) := (Real.dist_eq _ _).symm
            _ ≤ dist (v i) (v i₀) := dist_le_pi_dist (v i).1 (v i₀).1 j
            _ ≤ simplexDiam v := dist_le_simplexDiam v i i₀
      _ = (k : ℝ) * simplexDiam v := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
            Nat.add_sub_cancel, nsmul_eq_mul]
  calc
    (1 / ((k + 1 : ℕ) : ℝ)) * |∑ i : Fin (k + 1), ((v i).1 j - (v i₀).1 j)|
      ≤ (1 / ((k + 1 : ℕ) : ℝ)) * ((k : ℝ) * simplexDiam v) :=
        mul_le_mul_of_nonneg_left h_sum_le (by positivity)
    _ = ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * simplexDiam v := by ring

theorem dist_barycenter_affineSimplex_le {m k : ℕ} (v : Fin (k + 1) → Simplex m) (t : Simplex k) :
    dist (barycenter v) (affineSimplex v t) ≤ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * simplexDiam v := by
  have h_nonneg : 0 ≤ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * simplexDiam v :=
    mul_nonneg (by positivity) (simplexDiam_nonneg v)
  change dist (barycenter v).1 (fun j => ∑ i : Fin (k + 1), t.1 i * (v i).1 j) ≤ _
  rw [dist_pi_le_iff h_nonneg]
  intro j
  rw [Real.dist_eq, show (barycenter v).1 j = ∑ i : Fin (k + 1), t.1 i * (barycenter v).1 j by
    rw [← Finset.sum_mul, t.2.2, one_mul]]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin (k + 1), (t.1 i * (barycenter v).1 j - t.1 i * (v i).1 j)|
      ≤ ∑ i : Fin (k + 1), |t.1 i * (barycenter v).1 j - t.1 i * (v i).1 j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (k + 1), t.1 i * |(barycenter v).1 j - (v i).1 j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (t.2.1 i)]
    _ ≤ ∑ i : Fin (k + 1), t.1 i * (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * simplexDiam v) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (t.2.1 i)
        calc
          |(barycenter v).1 j - (v i).1 j| =
              dist ((barycenter v).1 j) ((v i).1 j) := (Real.dist_eq _ _).symm
          _ ≤ dist (barycenter v) (v i) := dist_le_pi_dist (barycenter v).1 (v i).1 j
          _ ≤ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * simplexDiam v := dist_barycenter_vertex_le v i
    _ = ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * simplexDiam v := by rw [← Finset.sum_mul, t.2.2, one_mul]

theorem mem_support_finset_sum {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) {a : α}
    (ha : a ∈ (∑ i ∈ s, f i).support) : ∃ i ∈ s, a ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs] at ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with h | h
    · exact ⟨x, Finset.mem_insert_self x s, h⟩
    · obtain ⟨i, hi, hai⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, hai⟩

theorem sdAffine_support_prop (m n : ℕ) (v : Fin (n + 1) → Simplex m) :
    ∀ w ∈ (sdAffine m n (Finsupp.single v 1)).support,
      (∀ j : Fin (n + 1), ∃ t : Simplex n, w j = affineSimplex v t) ∧
        simplexDiam w ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * simplexDiam v := by
  induction n with
  | zero =>
    intro w hw
    simp only [sdAffine_zero, AddMonoidHom.id_apply, Finsupp.mem_support_single] at hw
    rcases hw with ⟨rfl, _⟩
    refine ⟨fun j => ⟨Simplex.vertex 0 0, ?_⟩, ?_⟩
    · fin_cases j; simp [affineSimplex, Simplex.vertex]
    · simp only [Nat.cast_zero, zero_div, zero_mul]
      have h0 : simplexDiam w = 0 := by
        simp only [simplexDiam]
        refine le_antisymm ?_ (simplexDiam_nonneg w)
        refine Finset.sup'_le _ _ fun p _ => ?_
        rcases p with ⟨i, j⟩; fin_cases i; fin_cases j; simp
      linarith [simplexDiam_nonneg w]
  | succ k ih =>
    intro w hw
    rw [sdAffine_succ_single, affineBoundary_single, map_sum, map_sum] at hw
    obtain ⟨i, _, hi⟩ := mem_support_finset_sum _ _ hw
    rw [map_zsmul, map_zsmul] at hi
    have hi' : w ∈ (affineCone (barycenter v) k (sdAffine m k (Finsupp.single (v ∘ i.succAbove) 1))).support :=
      Finsupp.support_smul hi
    rw [show affineCone (barycenter v) k (sdAffine m k (Finsupp.single (v ∘ i.succAbove) 1)) =
        ∑ u ∈ (sdAffine m k (Finsupp.single (v ∘ i.succAbove) 1)).support,
          (sdAffine m k (Finsupp.single (v ∘ i.succAbove) 1) u) •
            Finsupp.single (Fin.cons (barycenter v) u) 1 by
      conv_lhs =>
        arg 2
        rw [← Finsupp.sum_single (sdAffine m k (Finsupp.single (v ∘ i.succAbove) 1))]
      dsimp only [Finsupp.sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [single_eq_zsmul u (sdAffine m k (Finsupp.single (v ∘ i.succAbove) 1) u),
        map_zsmul, affineCone_single]] at hi'
    obtain ⟨u, hu, hwu⟩ := mem_support_finset_sum _ _ hi'
    have hwu' := Finsupp.support_smul hwu
    rw [Finsupp.mem_support_single] at hwu'
    rcases hwu' with ⟨rfl, _⟩
    obtain ⟨hu_conv, hu_diam⟩ := ih (v ∘ i.succAbove) u hu
    have h_conv : ∀ j : Fin (k + 2), ∃ t : Simplex (k + 1),
        Fin.cons (α := fun _ => Simplex m) (barycenter v) u j = affineSimplex v t := by
      intro j
      refine Fin.cases ?_ (fun r => ?_) j
      · exact ⟨barycenter (Simplex.vertex (k + 1)), by
          simp [← barycenter_eq_affineSimplex v]⟩
      · obtain ⟨t', ht'⟩ := hu_conv r
        refine ⟨faceMap k i t', ?_⟩
        rw [Fin.cons_succ, ht', ← affineSimplex_comp_faceMap]
        rfl
    refine ⟨h_conv, ?_⟩
    simp only [simplexDiam]
    refine Finset.sup'_le _ _ fun p _ => ?_
    have h_ratio : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      rw [div_le_div_iff₀ hk1 hk2]
      push_cast
      nlinarith
    have h_sub_diam : simplexDiam (v ∘ i.succAbove) ≤ simplexDiam v := by
      simp only [simplexDiam]
      refine Finset.sup'_le _ _ fun q _ => dist_le_simplexDiam v (i.succAbove q.1) (i.succAbove q.2)
    rcases p with ⟨p1, p2⟩
    rcases Fin.eq_zero_or_eq_succ p1 with rfl | ⟨r₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ p2 with rfl | ⟨r₂, rfl⟩
    · simp only [Fin.cons_zero, dist_self]
      exact mul_nonneg (by positivity) (simplexDiam_nonneg v)
    · simp only [Fin.cons_zero, Fin.cons_succ]
      obtain ⟨t, ht⟩ := hu_conv r₂
      rw [ht, ← affineSimplex_comp_faceMap]
      exact dist_barycenter_affineSimplex_le v (faceMap k i t)
    · simp only [Fin.cons_zero, Fin.cons_succ]
      obtain ⟨t, ht⟩ := hu_conv r₁
      rw [ht, ← affineSimplex_comp_faceMap, dist_comm]
      exact dist_barycenter_affineSimplex_le v (faceMap k i t)
    · simp only [Fin.cons_succ]
      calc
        dist (u r₁) (u r₂) ≤ simplexDiam u := dist_le_simplexDiam u r₁ r₂
        _ ≤ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * simplexDiam (v ∘ i.succAbove) := hu_diam
        _ ≤ (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) * simplexDiam v :=
          mul_le_mul h_ratio h_sub_diam (simplexDiam_nonneg _) (by positivity)

/-- Iterated `sd` on `Simplex n` stays in `AffineChain n n` with exponentially shrinking vertex diameters. -/
@[expose] noncomputable def sdAffineIter (n : ℕ) : ℕ → AffineChain n n
  | 0 => Finsupp.single (Simplex.vertex n) 1
  | m + 1 => sdAffine n n (sdAffineIter n m)

theorem evalAffine_sdAffineIter (n m : ℕ) :
    evalAffine n n (sdAffineIter n m) =
      ((barycentricSubdivision (Simplex n)).iterate m).toFun n
        (Finsupp.single (ContinuousMap.id (Simplex n)) 1) := by
  induction m with
  | zero =>
    dsimp only [ChainMap.iterate, ChainMap.id]
    simp [sdAffineIter, evalAffine_single, affineSimplex_id]
  | succ k ih =>
    rw [sdAffineIter, ChainMap.iterate, ChainMap.comp]
    dsimp only [AddMonoidHom.comp_apply]
    change _ = (barycentricSubdivision (Simplex n)).toFun n
      (((barycentricSubdivision (Simplex n)).iterate k).toFun n
        (Finsupp.single (ContinuousMap.id (Simplex n)) 1))
    rw [← ih]
    have h_sd_eval : ∀ c : AffineChain n n,
        (barycentricSubdivision (Simplex n)).toFun n (evalAffine n n c) =
          evalAffine n n (sdAffine n n c) := by
      intro c
      let f_sd : SingularChain (Simplex n) n →+ SingularChain (Simplex n) n :=
        (barycentricSubdivision (Simplex n)).toFun n
      change f_sd (evalAffine n n c) = evalAffine n n (sdAffine n n c)
      rw [show c = ∑ v ∈ c.support, Finsupp.single v (c v) from (Finsupp.sum_single c).symm]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [single_eq_zsmul v (c v), map_zsmul, map_zsmul, map_zsmul, map_zsmul, evalAffine_single]
      congr 1
      dsimp only [f_sd, barycentricSubdivision]
      erw [Finsupp.liftAddHom_apply_single, intMulHom_one]
      exact pushforward_evalAffine_sdAffine v
    exact (h_sd_eval (sdAffineIter n k)).symm

theorem sdAffineIter_diam_le (n m : ℕ) :
    ∀ w ∈ (sdAffineIter n m).support,
      simplexDiam w ≤ (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ m) * simplexDiam (Simplex.vertex n) := by
  induction m with
  | zero =>
    intro w hw
    simp only [sdAffineIter, Finsupp.mem_support_single] at hw
    rcases hw with ⟨rfl, _⟩
    simp
  | succ k ih =>
    intro w hw
    rw [sdAffineIter] at hw
    rw [show sdAffineIter n k = ∑ u ∈ (sdAffineIter n k).support, Finsupp.single u (sdAffineIter n k u) from
      (Finsupp.sum_single (sdAffineIter n k)).symm, map_sum] at hw
    obtain ⟨u, hu, hwu⟩ := mem_support_finset_sum _ _ hw
    rw [single_eq_zsmul u (sdAffineIter n k u), map_zsmul] at hwu
    have hwu' := Finsupp.support_smul hwu
    have hw_diam := (sdAffine_support_prop n n u w hwu').2
    have hu_diam := ih u hu
    calc
      simplexDiam w ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * simplexDiam u := hw_diam
      _ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          ((((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ k) * simplexDiam (Simplex.vertex n)) :=
        mul_le_mul_of_nonneg_left hu_diam (by positivity)
      _ = (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (k + 1)) * simplexDiam (Simplex.vertex n) := by
        rw [pow_succ']; ring

instance instCompactSpaceSimplex (n : ℕ) : CompactSpace (Simplex n) := by
  have h_eq : (Set.univ : Set (Simplex n)) =
      Subtype.val ⁻¹' {t : Fin (n + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} := by
    ext ⟨t, ht⟩; simp [ht]
  have h_pi : IsCompact (Set.Icc (fun _ : Fin (n + 1) => (0 : ℝ)) (fun _ => 1)) := isCompact_Icc
  have h_closed : IsClosed {t : Fin (n + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} := by
    rw [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)) ?_
    exact isClosed_eq (continuous_fin_sum _ fun i => continuous_apply i) continuous_const
  have h_compact : IsCompact {t : Fin (n + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} := by
    refine IsCompact.of_isClosed_subset h_pi h_closed ?_
    intro t ⟨h_nonneg, h_sum⟩
    refine ⟨h_nonneg, fun i => ?_⟩
    calc
      t i ≤ ∑ j : Fin (n + 1), t j :=
        Finset.single_le_sum (fun j _ => h_nonneg j) (Finset.mem_univ i)
      _ = 1 := h_sum
  have h_univ : IsCompact (Set.univ : Set (Simplex n)) := by
    rw [h_eq]
    exact (Topology.IsClosedEmbedding.subtypeVal h_closed).isCompact_preimage h_compact
  exact isCompact_univ_iff.mp h_univ

/-- **Excision Open Cover Lemma**: if `closure U ⊆ interior A`, then `interior A ∪ interior Uᶜ = Set.univ`. -/
theorem excision_cover {X : Type*} [TopologicalSpace X] {U A : Set X}
    (hUA : closure U ⊆ interior A) :
    interior A ∪ interior Uᶜ = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  by_cases hx : x ∈ interior A
  · exact Or.inl hx
  · right
    have hx' : x ∈ (closure U)ᶜ := fun h => hx (hUA h)
    have h_sub : (closure U)ᶜ ⊆ Uᶜ := Set.compl_subset_compl.mpr subset_closure
    exact interior_maximal h_sub isClosed_closure.isOpen_compl hx'

theorem barycentricSubdivision_iterate_comm_pushforward {X : Type*} [TopologicalSpace X]
    {n : ℕ} (σ : C(Simplex n, X)) (m : ℕ) :
    ((barycentricSubdivision X).iterate m).toFun n (Finsupp.single σ 1) =
      pushforward σ n (((barycentricSubdivision (Simplex n)).iterate m).toFun n
        (Finsupp.single (ContinuousMap.id (Simplex n)) 1)) := by
  induction m with
  | zero =>
    change Finsupp.single σ 1 = pushforward σ n (Finsupp.single (ContinuousMap.id (Simplex n)) 1)
    simp only [pushforward_single, ContinuousMap.comp_id]
  | succ k ih =>
    rw [ChainMap.iterate, ChainMap.comp]
    dsimp only [AddMonoidHom.comp_apply]
    change (barycentricSubdivision X).toFun n (((barycentricSubdivision X).iterate k).toFun n
        (Finsupp.single σ 1)) =
      pushforward σ n ((barycentricSubdivision (Simplex n)).toFun n
        (((barycentricSubdivision (Simplex n)).iterate k).toFun n
          (Finsupp.single (ContinuousMap.id (Simplex n)) 1)))
    rw [ih]
    have h_nat : ∀ c : SingularChain (Simplex n) n,
        (barycentricSubdivision X).toFun n (pushforward σ n c) =
          pushforward σ n ((barycentricSubdivision (Simplex n)).toFun n c) := by
      intro c
      let fX : SingularChain X n →+ SingularChain X n := (barycentricSubdivision X).toFun n
      let fS : SingularChain (Simplex n) n →+ SingularChain (Simplex n) n :=
        (barycentricSubdivision (Simplex n)).toFun n
      change fX (pushforward σ n c) = pushforward σ n (fS c)
      rw [show c = ∑ τ ∈ c.support, Finsupp.single τ (c τ) from (Finsupp.sum_single c).symm]
      simp_rw [map_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [single_eq_zsmul τ (c τ), map_zsmul, map_zsmul, map_zsmul, map_zsmul, pushforward_single]
      congr 1
      dsimp only [fX, fS, barycentricSubdivision]
      erw [Finsupp.liftAddHom_apply_single, intMulHom_one, Finsupp.liftAddHom_apply_single,
        intMulHom_one]
      rw [← AddMonoidHom.comp_apply (pushforward σ n) (pushforward τ n), pushforward_comp]
    exact h_nat _

theorem barycentricSubdivision_small {X : Type*} [TopologicalSpace X]
    {U A : Set X} (hUA : closure U ⊆ interior A) (k : ℕ) (x : SingularChain X k) :
    ∃ m : ℕ, ((barycentricSubdivision X).iterate m).toFun k x ∈
      (subcomplexOfSet X A ⊔ subcomplexOfSet X Uᶜ).sub k := by
  have h_single : ∀ σ : C(Simplex k, X),
      ∃ m : ℕ, ((barycentricSubdivision X).iterate m).toFun k (Finsupp.single σ 1) ∈
        (subcomplexOfSet X A ⊔ subcomplexOfSet X Uᶜ).sub k := by
    intro σ
    let cover : Fin 2 → Set (Simplex k) := ![σ ⁻¹' interior A, σ ⁻¹' interior Uᶜ]
    have h_open : ∀ i, IsOpen (cover i) := fun i => by
      fin_cases i
      · exact isOpen_interior.preimage σ.continuous
      · exact isOpen_interior.preimage σ.continuous
    have h_cov : (⋃ i, cover i) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro t
      have ht : σ t ∈ interior A ∪ interior Uᶜ := by
        rw [excision_cover hUA]; trivial
      rcases ht with hA | hU
      · exact Set.mem_iUnion.mpr ⟨0, hA⟩
      · exact Set.mem_iUnion.mpr ⟨1, hU⟩
    obtain ⟨δ, hδ, h_leb⟩ := CompactSpace.lebesgue_number_lemma cover h_open h_cov
    have h_lim : ∃ m : ℕ, (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ m) *
        simplexDiam (Simplex.vertex k) < δ := by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact ⟨1, by simp [hδ]⟩
      · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        obtain ⟨m, hm⟩ := exists_nat_gt (simplexDiam (Simplex.vertex k) * (k : ℝ) / δ)
        have h_nonneg_rhs : 0 ≤ simplexDiam (Simplex.vertex k) * (k : ℝ) / δ :=
          div_nonneg (mul_nonneg (simplexDiam_nonneg _) hk_pos.le) hδ.le
        have hm_pos : (0 : ℝ) < m := lt_of_le_of_lt h_nonneg_rhs hm
        refine ⟨m, ?_⟩
        have h_inv : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = (1 + 1 / (k : ℝ))⁻¹ := by
          push_cast
          field_simp [hk_pos.ne']
        have h_bern : 1 + (m : ℝ) * (1 / (k : ℝ)) ≤ (1 + 1 / (k : ℝ)) ^ m := by
          clear hm hm_pos
          induction m with
          | zero => simp
          | succ r ihr =>
            rw [pow_succ]
            have h1 : (1 + (r : ℝ) * (1 / (k : ℝ))) * (1 + 1 / (k : ℝ)) ≤
                (1 + 1 / (k : ℝ)) ^ r * (1 + 1 / (k : ℝ)) :=
              mul_le_mul_of_nonneg_right ihr (by positivity)
            have h2 : 1 + ((r + 1 : ℕ) : ℝ) * (1 / (k : ℝ)) ≤
                (1 + (r : ℝ) * (1 / (k : ℝ))) * (1 + 1 / (k : ℝ)) := by
              have h_sq : 0 ≤ (r : ℝ) * (1 / (k : ℝ)) * (1 / (k : ℝ)) := by positivity
              push_cast
              linarith
            exact h2.trans h1
        have h_pow_le : (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ m) ≤ (k : ℝ) / (m : ℝ) := by
          rw [h_inv, inv_pow]
          calc
            ((1 + 1 / (k : ℝ)) ^ m)⁻¹ ≤ (1 + (m : ℝ) * (1 / (k : ℝ)))⁻¹ :=
              inv_anti₀ (by positivity) h_bern
            _ ≤ ((m : ℝ) * (1 / (k : ℝ)))⁻¹ := by
              refine inv_anti₀ (by positivity) ?_
              linarith
            _ = (k : ℝ) / (m : ℝ) := by field_simp [hk_pos.ne', hm_pos.ne']
        calc
          (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ m) * simplexDiam (Simplex.vertex k)
            ≤ ((k : ℝ) / (m : ℝ)) * simplexDiam (Simplex.vertex k) :=
              mul_le_mul_of_nonneg_right h_pow_le (simplexDiam_nonneg _)
          _ < δ := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ hm_pos]
              have := (div_lt_iff₀ hδ).mp hm
              linarith
    obtain ⟨m, hm⟩ := h_lim
    refine ⟨m, ?_⟩
    rw [barycentricSubdivision_iterate_comm_pushforward σ m, ← evalAffine_sdAffineIter]
    rw [show sdAffineIter k m =
        ∑ w ∈ (sdAffineIter k m).support, Finsupp.single w (sdAffineIter k m w) from
      (Finsupp.sum_single (sdAffineIter k m)).symm, map_sum, map_sum]
    refine ((subcomplexOfSet X A).sub k ⊔ (subcomplexOfSet X Uᶜ).sub k).sum_mem fun w hw => ?_
    have hw' : Finsupp.single w (sdAffineIter k m w) =
        sdAffineIter k m w • Finsupp.single w (1 : ℤ) := by ext y; simp
    rw [hw', map_zsmul, map_zsmul]
    refine ((subcomplexOfSet X A).sub k ⊔ (subcomplexOfSet X Uᶜ).sub k).zsmul_mem ?_ _
    rw [evalAffine_single, pushforward_single]
    have hw_diam : simplexDiam w < δ := lt_of_le_of_lt (sdAffineIter_diam_le k m w hw) hm
    have h_ne : (Set.range (affineSimplex w)).Nonempty :=
      ⟨affineSimplex w (Simplex.vertex k 0), Set.mem_range_self _⟩
    have h_diam : Metric.diam (Set.range (affineSimplex w)) ≤ δ := by
      refine Metric.diam_le_of_forall_dist_le hδ.le ?_
      rintro y₁ ⟨t, rfl⟩ y₂ ⟨s, rfl⟩
      exact (dist_affineSimplex_le w t s).trans hw_diam.le
    obtain ⟨i, hi⟩ := h_leb (Set.range (affineSimplex w)) h_ne h_diam
    have h_range_sub : Set.range (affineSimplex w) ⊆ cover i := hi
    fin_cases i
    · refine (le_sup_left : (subcomplexOfSet X A).sub k ≤ _) ?_
      intro τ hτ
      rw [Finsupp.mem_support_single] at hτ
      rcases hτ with ⟨rfl, _⟩
      rintro y ⟨t, rfl⟩
      exact interior_subset (h_range_sub ⟨t, rfl⟩)
    · refine (le_sup_right : (subcomplexOfSet X Uᶜ).sub k ≤ _) ?_
      intro τ hτ
      rw [Finsupp.mem_support_single] at hτ
      rcases hτ with ⟨rfl, _⟩
      rintro y ⟨t, rfl⟩
      exact interior_subset (h_range_sub ⟨t, rfl⟩)
  have h_mono : ∀ (m₁ m₂ : ℕ) (c : SingularChain X k), m₁ ≤ m₂ →
      ((barycentricSubdivision X).iterate m₁).toFun k c ∈
        (subcomplexOfSet X A ⊔ subcomplexOfSet X Uᶜ).sub k →
      ((barycentricSubdivision X).iterate m₂).toFun k c ∈
        (subcomplexOfSet X A ⊔ subcomplexOfSet X Uᶜ).sub k := by
    intro m₁ m₂ c hle hc
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => simpa using hc
    | succ d ih =>
      rw [← add_assoc, ChainMap.iterate]
      change (barycentricSubdivision X).toFun k
        (((barycentricSubdivision X).iterate (m₁ + d)).toFun k c) ∈
        (subcomplexOfSet X A ⊔ subcomplexOfSet X Uᶜ).sub k
      exact barycentricSubdivision_mem_sup A Uᶜ k ih
  choose m_of hm_of using h_single
  let M : ℕ := x.support.sup m_of
  refine ⟨M, ?_⟩
  let f_iter : SingularChain X k →+ SingularChain X k := ((barycentricSubdivision X).iterate M).toFun k
  change f_iter x ∈ (subcomplexOfSet X A ⊔ subcomplexOfSet X Uᶜ).sub k
  rw [show x = ∑ σ ∈ x.support, Finsupp.single σ (x σ) from (Finsupp.sum_single x).symm, map_sum]
  refine ((subcomplexOfSet X A).sub k ⊔ (subcomplexOfSet X Uᶜ).sub k).sum_mem fun σ hσ => ?_
  have hσ' : Finsupp.single σ (x σ) = x σ • Finsupp.single σ (1 : ℤ) := by ext y; simp
  rw [hσ', map_zsmul]
  refine ((subcomplexOfSet X A).sub k ⊔ (subcomplexOfSet X Uᶜ).sub k).zsmul_mem ?_ _
  exact h_mono (m_of σ) M (Finsupp.single σ 1) (Finset.le_sup hσ) (hm_of σ)

/-- **Excision Theorem in Singular Homology**:
For any topological space `X` and subsets `U ⊆ A ⊆ X` with `closure U ⊆ interior A`,
the inclusion `(X \ U, A \ U) ↪ (X, A)` induces an isomorphism on singular homology
in every degree `n`: `H_n(X \ U, A \ U) ≃+ H_n(X, A)`. -/
@[expose] noncomputable def excision_theorem {X : Type*} [TopologicalSpace X]
    (U A : Set X) (hUA : closure U ⊆ interior A) (n : ℕ) :
    Homology (quotientComplex (subcomplexChainComplex (subcomplexOfSet X Uᶜ))
      { sub := fun k => ((subcomplexOfSet X A).sub k).comap ((subcomplexOfSet X Uᶜ).sub k).subtype
        d_mem := fun k {_x} hx => (subcomplexOfSet X A).d_mem k hx }) n ≃+
    Homology (quotientComplex (singularChainComplex X) (subcomplexOfSet X A)) n :=
  (excisionIsoSmallChains (subcomplexOfSet X A) (subcomplexOfSet X Uᶜ) n).trans
    (AddEquiv.ofBijective _ (small_chains_bijective (subcomplexOfSet X A) (subcomplexOfSet X Uᶜ)
      (barycentricSubdivision X) (barycentricHomotopy X)
      (fun k {_x} hx => barycentricSubdivision_mem_subcomplex A k hx)
      (fun k {_x} hx => barycentricSubdivision_mem_sup A Uᶜ k hx)
      (fun k {_x} hx => barycentricHomotopy_mem_subcomplex A k hx)
      (fun k {_x} hx => barycentricHomotopy_mem_sup A Uᶜ k hx)
      (barycentricSubdivision_small hUA) n))

end SingularHomology

end ExcisionTheorem
