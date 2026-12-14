/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib

@[expose] public section

/-!
# Nielsen Fixed-Point Theorem and Reidemeister Twisted Conjugacy

This file formalizes the core structures and theorems of Nielsen fixed-point theory:

* `NielsenRel`, `nielsenSetoid`, `NielsenClass`: The Nielsen equivalence relation on
  `Function.fixedPoints f` (`x ~ y` iff there exists a path `γ` from `x` to `y` homotopic
  rel endpoints to `f ∘ γ`), proof that it is an equivalence relation, and the quotient
  type of Nielsen fixed-point classes.
* `ReidemeisterRel`, `reidemeisterSetoid`, `ReidemeisterClass`: Reidemeister twisted
  conjugacy classes in a group `G` with respect to an endomorphism `φ : G →* G`.
* `nielsenToReidemeister` and `nielsenRel_iff_reidemeisterRel`: The canonical bijection/injection
  between Nielsen fixed-point classes of `f : C(X, X)` and Reidemeister twisted conjugacy
  classes of `(FundamentalGroup X x₀, φ)`.
* `nielsen_le_card_fixedPoints`: The Nielsen lower bound `N(f) ≤ #Fix(f)`.
* `reidemeisterEndo_eq_of_homotopy`: Homotopy invariance of the Reidemeister endomorphism
  and twisted conjugacy classes.
* `nielsenRel_of_lift_fixedPoints`: Universal cover lifting characterization of Nielsen classes.
* `nielsenClass_subsingleton_of_simplyConnected`: For simply connected spaces, all fixed points
  form at most one Nielsen class.
-/

namespace NielsenFixedPoint

open ContinuousMap

section NielsenRelation

variable {X : Type*} [TopologicalSpace X]

private lemma path_map_refl {x : X} (f : C(X, X)) :
    (Path.Homotopic.Quotient.refl x).map f = Path.Homotopic.Quotient.refl (f x) := by
  change Path.Homotopic.Quotient.mk ((Path.refl x).map f.continuous) =
    Path.Homotopic.Quotient.mk (Path.refl (f x))
  congr 1

private lemma path_map_symm {x y : X} (p : Path.Homotopic.Quotient x y) (f : C(X, X)) :
    p.symm.map f = (p.map f).symm := by
  rcases p
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  congr 1

private lemma path_map_trans {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) (f : C(X, X)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  rcases p; rcases q
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  congr 1; ext t
  change f ((_ : Path x z) t) = (_ : Path (f x) (f z)) t
  simp only [Path.trans_apply]
  split_ifs <;> rfl

private lemma path_symm_trans {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  have h : (p.trans q).trans (q.symm.trans p.symm) = Path.Homotopic.Quotient.refl x := by
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc q,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_symm]
  have h2 := congrArg (fun r => (p.trans q).symm.trans r) h
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl] at h2
  exact h2.symm

private lemma path_trans_cast_right {a b c c' : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) (hc : c' = c) :
    (p.trans q).cast rfl hc = p.trans (q.cast rfl hc) := by
  rcases p; rcases q; rfl

/-- Two fixed points `x, y ∈ Function.fixedPoints f` are Nielsen-equivalent if there is a path
`γ` from `x` to `y` such that `f ∘ γ` is homotopic to `γ` relative to endpoints. -/
def NielsenRel (f : C(X, X)) (x y : Function.fixedPoints f) : Prop :=
  ∃ γ : Path.Homotopic.Quotient x.1 y.1, (γ.map f).cast x.2.symm y.2.symm = γ

lemma nielsenRel_refl (f : C(X, X)) (x : Function.fixedPoints f) :
    NielsenRel f x x := by
  refine ⟨Path.Homotopic.Quotient.refl x.1, ?_⟩
  rw [path_map_refl]
  change Path.Homotopic.Quotient.mk ((Path.refl (f x.1)).cast x.2.symm x.2.symm) =
    Path.Homotopic.Quotient.mk (Path.refl x.1)
  congr 1; ext t; exact x.2

lemma nielsenRel_symm {f : C(X, X)} {x y : Function.fixedPoints f}
    (h : NielsenRel f x y) : NielsenRel f y x := by
  rcases h with ⟨γ, hγ⟩
  refine ⟨γ.symm, ?_⟩
  have h1 : ((γ.symm).map f).cast y.2.symm x.2.symm = ((γ.map f).cast x.2.symm y.2.symm).symm := by
    rw [path_map_symm]
    rcases γ
    rfl
  rw [h1, hγ]

lemma nielsenRel_trans {f : C(X, X)} {x y z : Function.fixedPoints f}
    (hxy : NielsenRel f x y) (hyz : NielsenRel f y z) : NielsenRel f x z := by
  rcases hxy with ⟨γ₁, hγ₁⟩
  rcases hyz with ⟨γ₂, hγ₂⟩
  refine ⟨γ₁.trans γ₂, ?_⟩
  have h1 : ((γ₁.trans γ₂).map f).cast x.2.symm z.2.symm =
      ((γ₁.map f).cast x.2.symm y.2.symm).trans ((γ₂.map f).cast y.2.symm z.2.symm) := by
    rw [path_map_trans]
    rcases γ₁; rcases γ₂
    rfl
  rw [h1, hγ₁, hγ₂]

/-- Equivalence relation proof for `NielsenRel`. -/
theorem nielsenRel_equivalence (f : C(X, X)) : Equivalence (NielsenRel f) where
  refl := nielsenRel_refl f
  symm := nielsenRel_symm
  trans := nielsenRel_trans

/-- Setoid of Nielsen equivalence on `Function.fixedPoints f`. -/
def nielsenSetoid (f : C(X, X)) : Setoid (Function.fixedPoints f) where
  r := NielsenRel f
  iseqv := nielsenRel_equivalence f

/-- The type of Nielsen fixed-point classes of `f : C(X, X)`. -/
abbrev NielsenClass (f : C(X, X)) : Type _ := Quotient (nielsenSetoid f)

/-- The Nielsen lower bound: the number of Nielsen fixed-point classes is at most the number
of fixed points of `f`. -/
theorem nielsen_le_card_fixedPoints (f : C(X, X)) [Finite (Function.fixedPoints f)] :
    Nat.card (NielsenClass f) ≤ Nat.card (Function.fixedPoints f) :=
  Nat.card_le_card_of_surjective (Quotient.mk (nielsenSetoid f)) Quotient.mk_surjective

/-- If `f` has at least one Nielsen class, then `f` has a fixed point. -/
theorem nonempty_fixedPoints_of_nonempty_nielsenClass (f : C(X, X))
    (h : Nonempty (NielsenClass f)) : (Function.fixedPoints f).Nonempty := by
  rcases h with ⟨c⟩
  induction c using Quotient.ind with
  | _ x => exact ⟨x.1, x.2⟩

end NielsenRelation

section Reidemeister

/-- Reidemeister twisted conjugacy relation on a group `G` with respect to an endomorphism
`φ : G →* G`: `a ~_φ b` iff `∃ g : G, a = g⁻¹ * b * φ g`. -/
def ReidemeisterRel {G : Type*} [Group G] (φ : G →* G) (a b : G) : Prop :=
  ∃ g : G, a = g⁻¹ * b * φ g

lemma reidemeisterRel_refl {G : Type*} [Group G] (φ : G →* G) (a : G) :
    ReidemeisterRel φ a a :=
  ⟨1, by simp⟩

lemma reidemeisterRel_symm {G : Type*} [Group G] {φ : G →* G} {a b : G}
    (h : ReidemeisterRel φ a b) : ReidemeisterRel φ b a := by
  rcases h with ⟨g, rfl⟩
  refine ⟨g⁻¹, ?_⟩
  simp [mul_assoc]

lemma reidemeisterRel_trans {G : Type*} [Group G] {φ : G →* G} {a b c : G}
    (hab : ReidemeisterRel φ a b) (hbc : ReidemeisterRel φ b c) :
    ReidemeisterRel φ a c := by
  rcases hab with ⟨g₁, rfl⟩
  rcases hbc with ⟨g₂, rfl⟩
  refine ⟨g₂ * g₁, ?_⟩
  simp [mul_assoc]

/-- Equivalence relation proof for `ReidemeisterRel`. -/
theorem reidemeisterRel_equivalence {G : Type*} [Group G] (φ : G →* G) :
    Equivalence (ReidemeisterRel φ) where
  refl := reidemeisterRel_refl φ
  symm := reidemeisterRel_symm
  trans := reidemeisterRel_trans

/-- Setoid of Reidemeister twisted conjugacy classes for `(G, φ)`. -/
def reidemeisterSetoid {G : Type*} [Group G] (φ : G →* G) : Setoid G where
  r := ReidemeisterRel φ
  iseqv := reidemeisterRel_equivalence φ

/-- The type of Reidemeister twisted conjugacy classes of `(G, φ)`. -/
abbrev ReidemeisterClass {G : Type*} [Group G] (φ : G →* G) : Type _ :=
  Quotient (reidemeisterSetoid φ)

end Reidemeister

section Correspondence

variable {X : Type*} [TopologicalSpace X]

/-- The endomorphism `φ : π₁(X, x₀) →* π₁(X, x₀)` induced by `f : C(X, X)` and a basepath
`w₀` from `x₀` to `f x₀`. -/
noncomputable def reidemeisterEndo (f : C(X, X)) {x₀ : X} (w₀ : Path.Homotopic.Quotient x₀ (f x₀)) :
    FundamentalGroup X x₀ →* FundamentalGroup X x₀ where
  toFun α := FundamentalGroup.fromPath (w₀.trans ((α.toPath.map f).trans w₀.symm))
  map_one' := by
    change FundamentalGroup.fromPath
      (w₀.trans (((Path.Homotopic.Quotient.refl x₀).map f).trans w₀.symm)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl x₀)
    rw [path_map_refl, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
  map_mul' α β := by
    simp only [FundamentalGroup.mul_def, FundamentalGroup.toPath, FundamentalGroup.toArrow,
      FundamentalGroup.fromPath, FundamentalGroup.fromArrow]
    congr 1
    rw [path_map_trans]
    calc w₀.trans (((β.asHom.map f).trans (α.asHom.map f)).trans w₀.symm)
        = w₀.trans ((β.asHom.map f).trans ((α.asHom.map f).trans w₀.symm)) := by
          rw [Path.Homotopic.Quotient.trans_assoc]
      _ = w₀.trans ((β.asHom.map f).trans ((w₀.symm.trans w₀).trans
            ((α.asHom.map f).trans w₀.symm))) := by
          rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      _ = w₀.trans (((β.asHom.map f).trans w₀.symm).trans
            (w₀.trans ((α.asHom.map f).trans w₀.symm))) := by
          simp only [Path.Homotopic.Quotient.trans_assoc]
      _ = (w₀.trans ((β.asHom.map f).trans w₀.symm)).trans
            (w₀.trans ((α.asHom.map f).trans w₀.symm)) := by
          rw [← Path.Homotopic.Quotient.trans_assoc]

/-- The fundamental-group loop associated to a fixed point `x ∈ Fix(f)` and a connecting path
`c` from `x₀` to `x`. -/
noncomputable def fixedPointLoop (f : C(X, X)) {x₀ : X} (w₀ : Path.Homotopic.Quotient x₀ (f x₀))
    (x : Function.fixedPoints f) (c : Path.Homotopic.Quotient x₀ x.1) :
    FundamentalGroup X x₀ :=
  FundamentalGroup.fromPath (w₀.trans (((c.map f).cast rfl x.2.symm).trans c.symm))

lemma fixedPointLoop_change_path (f : C(X, X)) {x₀ : X}
    (w₀ : Path.Homotopic.Quotient x₀ (f x₀)) (x : Function.fixedPoints f)
    (c₁ c₂ : Path.Homotopic.Quotient x₀ x.1) :
    ReidemeisterRel (reidemeisterEndo f w₀)
      (fixedPointLoop f w₀ x c₁) (fixedPointLoop f w₀ x c₂) := by
  let g : FundamentalGroup X x₀ := FundamentalGroup.fromPath (c₁.trans c₂.symm)
  refine ⟨g, ?_⟩
  simp only [g, fixedPointLoop, reidemeisterEndo, FundamentalGroup.mul_def,
    FundamentalGroup.inv_def, FundamentalGroup.toPath, FundamentalGroup.toArrow,
    FundamentalGroup.fromPath, FundamentalGroup.fromArrow, MonoidHom.coe_mk, OneHom.coe_mk]
  congr 1
  have hc₁ : c₁ = (c₁.trans c₂.symm).trans c₂ := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  let d : Path.Homotopic.Quotient x₀ x₀ := c₁.trans c₂.symm
  have hc₁' : c₁ = d.trans c₂ := hc₁
  have h_map : ((d.trans c₂).map f).cast rfl x.2.symm =
      (d.map f).trans ((c₂.map f).cast rfl x.2.symm) := by
    rw [path_map_trans, path_trans_cast_right]
  have h_symm : (d.trans c₂).symm = c₂.symm.trans d.symm := path_symm_trans d c₂
  rw [hc₁', h_map, h_symm]
  have h_calc : ∀ e : Path.Homotopic.Quotient x₀ x₀,
      w₀.trans (((e.map f).trans ((c₂.map f).cast rfl x.2.symm)).trans (c₂.symm.trans e.symm)) =
      (w₀.trans ((e.map f).trans w₀.symm)).trans
        ((w₀.trans (((c₂.map f).cast rfl x.2.symm).trans c₂.symm)).trans e.symm) := by
    intro e
    calc w₀.trans (((e.map f).trans ((c₂.map f).cast rfl x.2.symm)).trans (c₂.symm.trans e.symm))
        = w₀.trans ((e.map f).trans (((c₂.map f).cast rfl x.2.symm).trans (c₂.symm.trans e.symm))) := by
          rw [Path.Homotopic.Quotient.trans_assoc]
      _ = w₀.trans ((e.map f).trans ((w₀.symm.trans w₀).trans
            ((((c₂.map f).cast rfl x.2.symm).trans c₂.symm).trans e.symm))) := by
          simp only [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
            Path.Homotopic.Quotient.trans_assoc]
      _ = (w₀.trans ((e.map f).trans w₀.symm)).trans
            ((w₀.trans (((c₂.map f).cast rfl x.2.symm).trans c₂.symm)).trans e.symm) := by
          simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [Path.Homotopic.Quotient.trans_assoc d c₂ c₂.symm, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]
  exact h_calc d

/-- Fundamental theorem of the Nielsen-Reidemeister correspondence: two fixed points `x, y`
are Nielsen-equivalent if and only if their associated loops in `π₁(X, x₀)` lie in the same
Reidemeister twisted conjugacy class. -/
theorem nielsenRel_iff_reidemeisterRel (f : C(X, X)) {x₀ : X}
    (w₀ : Path.Homotopic.Quotient x₀ (f x₀))
    {x y : Function.fixedPoints f}
    (cₓ : Path.Homotopic.Quotient x₀ x.1)
    (c_y : Path.Homotopic.Quotient x₀ y.1) :
    NielsenRel f x y ↔
      ReidemeisterRel (reidemeisterEndo f w₀)
        (fixedPointLoop f w₀ x cₓ) (fixedPointLoop f w₀ y c_y) := by
  constructor
  · rintro ⟨γ, hγ⟩
    have h_rel := fixedPointLoop_change_path f w₀ y (cₓ.trans γ) c_y
    have h_eq : fixedPointLoop f w₀ y (cₓ.trans γ) = fixedPointLoop f w₀ x cₓ := by
      simp only [fixedPointLoop]
      congr 1
      have h_map : ((cₓ.trans γ).map f).cast rfl y.2.symm =
          ((cₓ.map f).cast rfl x.2.symm).trans ((γ.map f).cast x.2.symm y.2.symm) := by
        rw [path_map_trans]
        rcases cₓ; rcases γ
        rfl
      have h_symm : (cₓ.trans γ).symm = γ.symm.trans cₓ.symm := path_symm_trans cₓ γ
      rw [h_map, hγ, h_symm, Path.Homotopic.Quotient.trans_assoc ((cₓ.map f).cast rfl x.2.symm),
        ← Path.Homotopic.Quotient.trans_assoc γ,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    rwa [h_eq] at h_rel
  · rintro ⟨g, hg⟩
    simp only [fixedPointLoop, reidemeisterEndo, FundamentalGroup.mul_def,
      FundamentalGroup.inv_def, FundamentalGroup.toPath, FundamentalGroup.toArrow,
      FundamentalGroup.fromPath, FundamentalGroup.fromArrow, MonoidHom.coe_mk,
      OneHom.coe_mk] at hg
    have hg' : w₀.trans (((cₓ.map f).cast rfl x.2.symm).trans cₓ.symm) =
        (w₀.trans ((g.asHom.map f).trans w₀.symm)).trans
          ((w₀.trans (((c_y.map f).cast rfl y.2.symm).trans c_y.symm)).trans g.asHom.symm) :=
      congrArg FundamentalGroup.toPath hg
    have h_cancel_w : ((cₓ.map f).cast rfl x.2.symm).trans cₓ.symm =
        (g.asHom.map f).trans (((c_y.map f).cast rfl y.2.symm).trans (c_y.symm.trans g.asHom.symm)) := by
      have h1 := congrArg (fun p => w₀.symm.trans p) hg'
      dsimp only at h1
      simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans] at h1
      simp only [Path.Homotopic.Quotient.trans_assoc] at h1
      rw [← Path.Homotopic.Quotient.trans_assoc w₀.symm w₀,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at h1
      exact h1
    let γ : Path.Homotopic.Quotient x.1 y.1 := cₓ.symm.trans (g.asHom.trans c_y)
    refine ⟨γ, ?_⟩
    have h_γ_map : (γ.map f).cast x.2.symm y.2.symm =
        ((cₓ.map f).cast rfl x.2.symm).symm.trans ((g.asHom.map f).trans ((c_y.map f).cast rfl y.2.symm)) := by
      dsimp [γ]
      rw [path_map_trans, path_map_trans, path_map_symm]
      rcases cₓ; rcases g.asHom; rcases c_y
      rfl
    rw [h_γ_map]
    have h2 := congrArg (fun p => ((cₓ.map f).cast rfl x.2.symm).symm.trans (p.trans (g.asHom.trans c_y)))
      h_cancel_w
    dsimp only at h2
    have h_lhs : ((cₓ.map f).cast rfl x.2.symm).symm.trans
        ((((cₓ.map f).cast rfl x.2.symm).trans cₓ.symm).trans (g.asHom.trans c_y)) = γ := by
      simp only [γ, ← Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    have h_rhs : ((cₓ.map f).cast rfl x.2.symm).symm.trans
        (((g.asHom.map f).trans (((c_y.map f).cast rfl y.2.symm).trans
          (c_y.symm.trans g.asHom.symm))).trans (g.asHom.trans c_y)) =
        ((cₓ.map f).cast rfl x.2.symm).symm.trans ((g.asHom.map f).trans ((c_y.map f).cast rfl y.2.symm)) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc g.asHom.symm g.asHom c_y,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    rw [h_lhs, h_rhs] at h2
    exact h2.symm

/-- Canonical map from Nielsen fixed-point classes to Reidemeister twisted conjugacy classes
in `π₁(X, x₀)`, for any path-connected space `X`. -/
noncomputable def nielsenToReidemeister [PathConnectedSpace X] (f : C(X, X)) {x₀ : X}
    (w₀ : Path.Homotopic.Quotient x₀ (f x₀)) :
    NielsenClass f → ReidemeisterClass (reidemeisterEndo f w₀) :=
  Quotient.lift
    (fun x => Quotient.mk (reidemeisterSetoid (reidemeisterEndo f w₀))
      (fixedPointLoop f w₀ x ⟦PathConnectedSpace.somePath x₀ x.1⟧))
    (fun x y hxy => Quotient.sound
      ((nielsenRel_iff_reidemeisterRel f w₀
        ⟦PathConnectedSpace.somePath x₀ x.1⟧
        ⟦PathConnectedSpace.somePath x₀ y.1⟧).mp hxy))

/-- The Reidemeister correspondence map `nielsenToReidemeister` is injective: distinct
Nielsen classes map to distinct Reidemeister twisted conjugacy classes. -/
theorem nielsenToReidemeister_injective [PathConnectedSpace X] (f : C(X, X)) {x₀ : X}
    (w₀ : Path.Homotopic.Quotient x₀ (f x₀)) :
    Function.Injective (nielsenToReidemeister f w₀) := by
  intro c₁ c₂ h
  induction c₁, c₂ using Quotient.inductionOn₂ with
  | _ x y =>
    apply Quotient.sound
    exact (nielsenRel_iff_reidemeisterRel f w₀
      ⟦PathConnectedSpace.somePath x₀ x.1⟧
      ⟦PathConnectedSpace.somePath x₀ y.1⟧).mpr (Quotient.exact h)

/-- The Nielsen number is bounded above by the Reidemeister number `R(f) = #ReidemeisterClass φ`. -/
theorem nielsen_le_reidemeister [PathConnectedSpace X] (f : C(X, X)) {x₀ : X}
    (w₀ : Path.Homotopic.Quotient x₀ (f x₀))
    [Finite (ReidemeisterClass (reidemeisterEndo f w₀))] :
    Nat.card (NielsenClass f) ≤ Nat.card (ReidemeisterClass (reidemeisterEndo f w₀)) :=
  Nat.card_le_card_of_injective _ (nielsenToReidemeister_injective f w₀)

end Correspondence

section HomotopyInvariance

variable {X : Type*} [TopologicalSpace X]

/-- **Homotopy invariance of the Reidemeister endomorphism**: if `H` is a homotopy from `f₀`
to `f₁`, then the Reidemeister endomorphisms of `f₀` (with basepath `w₀`) and `f₁` (with
shifted basepath `w₀.trans ⟦H.evalAt x₀⟧`) are equal, so their Reidemeister classes coincide. -/
theorem reidemeisterEndo_eq_of_homotopy {f₀ f₁ : C(X, X)} (H : ContinuousMap.Homotopy f₀ f₁)
    {x₀ : X} (w₀ : Path.Homotopic.Quotient x₀ (f₀ x₀)) :
    reidemeisterEndo f₁ (w₀.trans (Path.Homotopic.Quotient.mk (H.evalAt x₀))) =
      reidemeisterEndo f₀ w₀ := by
  ext α
  simp only [reidemeisterEndo, FundamentalGroup.toPath, FundamentalGroup.toArrow,
    FundamentalGroup.fromPath, FundamentalGroup.fromArrow, MonoidHom.coe_mk, OneHom.coe_mk]
  have h_nat : (Path.Homotopic.Quotient.mk (H.evalAt x₀)).trans
      ((α.asHom.map f₁).trans (Path.Homotopic.Quotient.mk (H.evalAt x₀)).symm) =
      α.asHom.map f₀ := by
    induction α.asHom using Path.Homotopic.Quotient.ind with
    | _ p =>
      have h_sq : Path.Homotopic ((p.map f₀.continuous).trans (H.evalAt x₀))
          ((H.evalAt x₀).trans (p.map f₁.continuous)) :=
        Path.Homotopic.map_trans_evalAt H p
      have h_q : ((Path.Homotopic.Quotient.mk (p.map f₀.continuous)).trans
          (Path.Homotopic.Quotient.mk (H.evalAt x₀))) =
          (Path.Homotopic.Quotient.mk (H.evalAt x₀)).trans
            (Path.Homotopic.Quotient.mk (p.map f₁.continuous)) :=
        Path.Homotopic.Quotient.eq.mpr h_sq
      have h_q' := congrArg (fun q => q.trans (Path.Homotopic.Quotient.mk (H.evalAt x₀)).symm) h_q
      dsimp only at h_q'
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl] at h_q'
      rw [Path.Homotopic.Quotient.trans_assoc] at h_q'
      exact h_q'.symm
  have h_symm : (w₀.trans (Path.Homotopic.Quotient.mk (H.evalAt x₀))).symm =
      (Path.Homotopic.Quotient.mk (H.evalAt x₀)).symm.trans w₀.symm :=
    path_symm_trans w₀ (Path.Homotopic.Quotient.mk (H.evalAt x₀))
  rw [h_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (α.asHom.map f₁),
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (H.evalAt x₀)), h_nat]

/-- Consequently, homotopic maps have identical Reidemeister twisted conjugacy classes. -/
theorem reidemeisterClass_eq_of_homotopy {f₀ f₁ : C(X, X)} (H : ContinuousMap.Homotopy f₀ f₁)
    {x₀ : X} (w₀ : Path.Homotopic.Quotient x₀ (f₀ x₀)) :
    ReidemeisterClass (reidemeisterEndo f₁ (w₀.trans (Path.Homotopic.Quotient.mk (H.evalAt x₀)))) =
      ReidemeisterClass (reidemeisterEndo f₀ w₀) := by
  rw [reidemeisterEndo_eq_of_homotopy H w₀]

end HomotopyInvariance

section UniversalCoverAndSimplyConnected

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- **Universal cover lifting characterization**: if `p : C(E, X)` is a map from a
simply connected space `E` and `f_tilde : C(E, E)` is a lift of `f : C(X, X)` (`p ∘ f_tilde = f ∘ p`),
then any two fixed points of `f` lying in the image `p '' Function.fixedPoints f_tilde`
belong to the same Nielsen class. -/
theorem nielsenRel_of_lift_fixedPoints [SimplyConnectedSpace E]
    (p : C(E, X)) (f : C(X, X)) (f_tilde : C(E, E))
    (h_lift : p.comp f_tilde = f.comp p)
    {e₁ e₂ : E} (he₁ : f_tilde e₁ = e₁) (he₂ : f_tilde e₂ = e₂) :
    NielsenRel f
      ⟨p e₁, by change f (p e₁) = p e₁; have := congrArg (fun g => g e₁) h_lift; simpa [he₁] using this.symm⟩
      ⟨p e₂, by change f (p e₂) = p e₂; have := congrArg (fun g => g e₂) h_lift; simpa [he₂] using this.symm⟩ := by
  let γ_tilde : Path e₁ e₂ := PathConnectedSpace.somePath e₁ e₂
  let γ_tilde' : Path e₁ e₂ := (γ_tilde.map f_tilde.continuous).cast he₁.symm he₂.symm
  have h_hom : Path.Homotopic γ_tilde' γ_tilde :=
    SimplyConnectedSpace.paths_homotopic γ_tilde' γ_tilde
  refine ⟨⟦γ_tilde.map p.continuous⟧, ?_⟩
  have h_proj : Path.Homotopic ((γ_tilde.map p.continuous).map f.continuous |>.cast
      (by have := congrArg (fun g => g e₁) h_lift; simpa [he₁] using this)
      (by have := congrArg (fun g => g e₂) h_lift; simpa [he₂] using this))
      (γ_tilde.map p.continuous) := by
    have h_eq : ((γ_tilde.map p.continuous).map f.continuous).cast
        (by have := congrArg (fun g => g e₁) h_lift; simpa [he₁] using this)
        (by have := congrArg (fun g => g e₂) h_lift; simpa [he₂] using this) =
        γ_tilde'.map p.continuous := by
      ext t
      exact (congrArg (fun g => g (γ_tilde t)) h_lift).symm
    rw [h_eq]
    exact Path.Homotopic.map h_hom p
  exact Path.Homotopic.Quotient.eq.mpr h_proj

/-- If `X` is simply connected, then all fixed points of `f : C(X, X)` lie in a single
Nielsen class (`Subsingleton (NielsenClass f)`), and `Nat.card (NielsenClass f) ≤ 1`. -/
theorem nielsenClass_subsingleton_of_simplyConnected [SimplyConnectedSpace X] (f : C(X, X)) :
    Subsingleton (NielsenClass f) := by
  refine ⟨fun c₁ c₂ => ?_⟩
  induction c₁, c₂ using Quotient.inductionOn₂ with
  | _ x y =>
    apply Quotient.sound
    let γ : Path x.1 y.1 := PathConnectedSpace.somePath x.1 y.1
    refine ⟨⟦γ⟧, ?_⟩
    exact Path.Homotopic.Quotient.eq.mpr (SimplyConnectedSpace.paths_homotopic _ γ)

theorem nielsen_le_one_of_simplyConnected [SimplyConnectedSpace X] (f : C(X, X)) :
    Nat.card (NielsenClass f) ≤ 1 := by
  have := nielsenClass_subsingleton_of_simplyConnected f
  by_cases h : Nonempty (NielsenClass f)
  · obtain ⟨x⟩ := h
    have : Unique (NielsenClass f) := ⟨⟨x⟩, fun y => Subsingleton.elim y x⟩
    simp
  · have : IsEmpty (NielsenClass f) := not_nonempty_iff.mp h
    simp

end UniversalCoverAndSimplyConnected

end NielsenFixedPoint
