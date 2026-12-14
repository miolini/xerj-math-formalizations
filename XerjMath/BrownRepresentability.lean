/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Brown's Representability Theorem

This file formalizes Brown's representability theorem for contravariant functors `H : Cᵒᵖ ⥤ Type v`
on a category `C` with `v`-small coproducts, weak pushouts, sequential weak colimits (telescopes),
and a `v`-small detecting/generating family of compact objects `G : I_G → C`.

If `H` satisfies the Wedge Axiom, the Mayer-Vietoris Axiom, and the sequential weak colimit
(Milnor) axiom, then `H` is representable (`H.IsRepresentable`), via Brown's sequential
universal-element construction.
-/

@[expose] public section

namespace BrownRepresentability

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

section Axioms

variable {C : Type u} [Category.{v} C]

/-- A weak pushout of a span `f : A ⟶ B`, `g : A ⟶ D` in `C`. -/
structure WeakPushout {A B D : C} (f : A ⟶ B) (g : A ⟶ D) where
  /-- The weak pushout object. -/
  pt : C
  /-- Inclusion from the left leg. -/
  inl : B ⟶ pt
  /-- Inclusion from the right leg. -/
  inr : D ⟶ pt
  /-- Commutativity of the weak pushout square. -/
  condition : f ≫ inl = g ≫ inr

/-- A category has weak pushouts if every span admits a `WeakPushout`. -/
class HasWeakPushouts (C : Type u) [Category.{v} C] where
  /-- Choose a weak pushout for any span `f : A ⟶ B`, `g : A ⟶ D`. -/
  weakPushout : ∀ {A B D : C} (f : A ⟶ B) (g : A ⟶ D), WeakPushout f g

/-- A sequential cocone (mapping telescope) for a sequence `X : ℕ → C` with transition maps
`f : ∀ n, X n ⟶ X (n + 1)`. -/
structure Telescope (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) where
  /-- The telescope object. -/
  pt : C
  /-- Canonical maps from each stage `X n` to the telescope. -/
  ι : ∀ n, X n ⟶ pt
  /-- Compatibility with the transition maps. -/
  w : ∀ n, f n ≫ ι (n + 1) = ι n

/-- A category has telescopes if every `ℕ`-indexed sequence admits a `Telescope`. -/
class HasTelescopes (C : Type u) [Category.{v} C] where
  /-- Choose a telescope for any sequence `X` and transition maps `f`. -/
  telescope : ∀ (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)), Telescope X f

/-- **Wedge Axiom** for `H : Cᵒᵖ ⥤ Type v`: `H` sends `v`-small coproducts in `C` to products
in `Type v`. -/
def SatisfiesWedgeAxiom [HasCoproducts.{v} C] (H : Cᵒᵖ ⥤ Type v) : Prop :=
  ∀ (I : Type v) (X : I → C),
    Function.Bijective (fun (u : H.obj (op (∐ X))) (i : I) => H.map (Sigma.ι X i).op u)

/-- **Mayer-Vietoris Axiom** for `H : Cᵒᵖ ⥤ Type v` with respect to weak pushouts: any pair of
elements agreeing on the span lifts to the weak pushout. -/
def SatisfiesMayerVietoris [HasWeakPushouts C] (H : Cᵒᵖ ⥤ Type v) : Prop :=
  ∀ {A B D : C} (f : A ⟶ B) (g : A ⟶ D)
    (uB : H.obj (op B)) (uD : H.obj (op D)),
    H.map f.op uB = H.map g.op uD →
    let P := HasWeakPushouts.weakPushout f g
    ∃ uP : H.obj (op P.pt), H.map P.inl.op uP = uB ∧ H.map P.inr.op uP = uD

/-- **Milnor / Weak Sequential Colimit Axiom** for `H : Cᵒᵖ ⥤ Type v`: any compatible sequence
of elements along a telescope lifts to the telescope object. -/
def SatisfiesSequentialWeakColimit [HasTelescopes C] (H : Cᵒᵖ ⥤ Type v) : Prop :=
  ∀ (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1))
    (u : ∀ n, H.obj (op (X n))),
    (∀ n, H.map (f n).op (u (n + 1)) = u n) →
    let T := HasTelescopes.telescope X f
    ∃ uT : H.obj (op T.pt), ∀ n, H.map (T.ι n).op uT = u n

/-- Compactness of an object `S : C` with respect to telescopes: every morphism `S ⟶ T.pt`
factors through some finite stage `X n`. -/
def IsCompactForTelescopes [HasTelescopes C] (S : C) : Prop :=
  ∀ (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)),
    let T := HasTelescopes.telescope X f
    ∀ (g : S ⟶ T.pt), ∃ (n : ℕ) (g' : S ⟶ X n), g' ≫ T.ι n = g

/-- A family `G : I_G → C` is detecting (generating) if a morphism `φ : Y ⟶ Z` that induces a
bijection `(G i ⟶ Y) → (G i ⟶ Z)` for every `i : I_G` is an isomorphism. -/
def IsDetectingFamily {I_G : Type v} (G : I_G → C) : Prop :=
  ∀ {Y Z : C} (φ : Y ⟶ Z),
    (∀ i : I_G, Function.Bijective (fun (g : G i ⟶ Y) => g ≫ φ)) → IsIso φ

end Axioms

section Construction

variable {C : Type u} [Category.{v} C]
variable [HasCoproducts.{v} C] [HasWeakPushouts C] [HasTelescopes C]
variable (H : Cᵒᵖ ⥤ Type v)

omit [HasCoproducts.{v} C] [HasWeakPushouts C] [HasTelescopes C] in
private lemma telescope_factor_max (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1))
    (T : Telescope X f)
    {S : C} (g : S ⟶ T.pt) (n : ℕ) (g' : S ⟶ X n) (hg' : g' ≫ T.ι n = g) :
    ∀ m : ℕ, n ≤ m → ∃ g'' : S ⟶ X m, g'' ≫ T.ι m = g := by
  intro m hnm
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp hnm
    exact ⟨g', hg'⟩
  | succ m ihm =>
    by_cases hle : n ≤ m
    · obtain ⟨g'', hg''⟩ := ihm hle
      refine ⟨g'' ≫ f m, ?_⟩
      rw [Category.assoc, T.w m, hg'']
    · have hmn : n = m + 1 := by omega
      subst hmn
      exact ⟨g', hg'⟩

/-- Weak coequalizer of two parallel morphisms `α β : A ⟶ B` constructed from a weak pushout of
`[α, β] : A ∐ A ⟶ B` and `[𝟙 A, 𝟙 A] : A ∐ A ⟶ A`. -/
private noncomputable def weakCoequalizer {A B : C} (α β : A ⟶ B) :
    Σ' (Q : C) (q : B ⟶ Q), α ≫ q = β ≫ q ∧
      ∀ (uB : H.obj (op B)), H.map α.op uB = H.map β.op uB →
        SatisfiesWedgeAxiom H → SatisfiesMayerVietoris H →
        ∃ uQ : H.obj (op Q), H.map q.op uQ = uB := by
  let X_AA : ULift.{v} Bool → C := fun _ => A
  let f : (∐ X_AA) ⟶ B := Sigma.desc (fun b => if b.down then α else β)
  let g : (∐ X_AA) ⟶ A := Sigma.desc (fun _ => 𝟙 A)
  let P := HasWeakPushouts.weakPushout f g
  refine ⟨P.pt, P.inl, ?_, ?_⟩
  · have htrue : α ≫ P.inl = P.inr := by
      have h := congrArg (fun k => Sigma.ι X_AA ⟨true⟩ ≫ k) P.condition
      simp only [← Category.assoc, f, g, Sigma.ι_comp_desc] at h
      change α ≫ P.inl = 𝟙 A ≫ P.inr at h
      rwa [Category.id_comp] at h
    have hfalse : β ≫ P.inl = P.inr := by
      have h := congrArg (fun k => Sigma.ι X_AA ⟨false⟩ ≫ k) P.condition
      simp only [← Category.assoc, f, g, Sigma.ι_comp_desc] at h
      change β ≫ P.inl = 𝟙 A ≫ P.inr at h
      rwa [Category.id_comp] at h
    exact htrue.trans hfalse.symm
  · intro uB hu hWedge hMV
    have hfg : H.map f.op uB = H.map g.op (H.map α.op uB) := by
      apply (hWedge (ULift.{v} Bool) X_AA).1
      funext b
      dsimp only
      have hL : H.map (Sigma.ι X_AA b).op (H.map f.op uB) = H.map (Sigma.ι X_AA b ≫ f).op uB := by
        rw [op_comp, Functor.map_comp]; rfl
      have hR : H.map (Sigma.ι X_AA b).op (H.map g.op (H.map α.op uB)) =
          H.map (Sigma.ι X_AA b ≫ g).op (H.map α.op uB) := by
        rw [op_comp, Functor.map_comp]; rfl
      rw [hL, hR]
      cases hb : b.down
      · have h1 : Sigma.ι X_AA b ≫ f = β := by simp [f, hb]
        have h2 : Sigma.ι X_AA b ≫ g = 𝟙 A := by simp [g]
        rw [h1, h2, op_id, Functor.map_id]
        exact hu.symm
      · have h1 : Sigma.ι X_AA b ≫ f = α := by simp [f, hb]
        have h2 : Sigma.ι X_AA b ≫ g = 𝟙 A := by simp [g]
        rw [h1, h2, op_id, Functor.map_id]
        rfl
    obtain ⟨uP, huP, _⟩ := hMV f g uB (H.map α.op uB) hfg
    exact ⟨uP, huP⟩

/-- Single step in Brown's universal-element construction: kill all relations on generators. -/
private noncomputable def brownStep {I_G : Type v} (G : I_G → C)
    (hWedge : SatisfiesWedgeAxiom H) (hMV : SatisfiesMayerVietoris H)
    (B : C) (uB : H.obj (op B)) :
    Σ' (B' : C) (f : B ⟶ B') (uB' : H.obj (op B')),
      H.map f.op uB' = uB ∧
      (∀ (i : I_G) (g₁ g₂ : G i ⟶ B),
        H.map g₁.op uB = H.map g₂.op uB → g₁ ≫ f = g₂ ≫ f) := by
  let K : Type v := { p : Σ i : I_G, (G i ⟶ B) × (G i ⟶ B) // H.map p.2.1.op uB = H.map p.2.2.op uB }
  let famK : K → C := fun k => G k.1.1
  let A := ∐ famK
  let α : A ⟶ B := Sigma.desc (fun k => k.1.2.1)
  let β : A ⟶ B := Sigma.desc (fun k => k.1.2.2)
  have hαβ : H.map α.op uB = H.map β.op uB := by
    apply (hWedge K famK).1
    funext k
    dsimp only
    have h1 : H.map (Sigma.ι famK k).op (H.map α.op uB) = H.map (Sigma.ι famK k ≫ α).op uB := by
      rw [op_comp, Functor.map_comp]; rfl
    have h2 : H.map (Sigma.ι famK k).op (H.map β.op uB) = H.map (Sigma.ι famK k ≫ β).op uB := by
      rw [op_comp, Functor.map_comp]; rfl
    rw [h1, h2]
    simp only [α, β, Sigma.ι_comp_desc]
    exact k.2
  obtain ⟨B', f, hf_eq, hf_ex⟩ := weakCoequalizer H α β
  have huB'_ex := hf_ex uB hαβ hWedge hMV
  let uB' : H.obj (op B') := Classical.choose huB'_ex
  have huB' : H.map f.op uB' = uB := Classical.choose_spec huB'_ex
  refine ⟨B', f, uB', huB', fun i g₁ g₂ hg => ?_⟩
  let k : K := ⟨⟨i, (g₁, g₂)⟩, hg⟩
  have h := congrArg (fun m => Sigma.ι famK k ≫ m) hf_eq
  simpa [α, β] using h

/-- Recursive sequence of objects and elements in Brown's construction. -/
private noncomputable def brownBuild {I_G : Type v} (G : I_G → C)
    (hWedge : SatisfiesWedgeAxiom H) (hMV : SatisfiesMayerVietoris H)
    (X_zero : C) (u_zero : H.obj (op X_zero)) : ℕ → Σ' (B : C), H.obj (op B)
  | 0 => ⟨X_zero, u_zero⟩
  | n + 1 =>
    let prev := brownBuild G hWedge hMV X_zero u_zero n
    let st := brownStep H G hWedge hMV prev.1 prev.2
    ⟨st.1, st.2.2.1⟩

/-- Stagewise data for Brown's universal-element construction starting from `(X₀, u₀)`. -/
private noncomputable def brownSeq {I_G : Type v} (G : I_G → C)
    (hWedge : SatisfiesWedgeAxiom H) (hMV : SatisfiesMayerVietoris H)
    (X₀ : C) (u₀ : H.obj (op X₀)) :
    Σ' (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) (u : ∀ n, H.obj (op (X n)))
      (j₀ : X₀ ⟶ X 0),
      (∀ (i : I_G) (v : H.obj (op (G i))), ∃ g : G i ⟶ X 0, H.map g.op (u 0) = v) ∧
      H.map j₀.op (u 0) = u₀ ∧
      (∀ n, H.map (f n).op (u (n + 1)) = u n) ∧
      (∀ n (i : I_G) (g₁ g₂ : G i ⟶ X n),
        H.map g₁.op (u n) = H.map g₂.op (u n) → g₁ ≫ f n = g₂ ≫ f n) := by
  let I₀ := Σ i : I_G, H.obj (op (G i))
  let idx₀ := Sum (ULift.{v} PUnit) I₀
  let fam₀ : idx₀ → C := fun s => match s with
    | .inl _ => X₀
    | .inr p => G p.1
  let X_zero : C := ∐ fam₀
  let target₀ : ∀ s : idx₀, H.obj (op (fam₀ s)) := fun s => match s with
    | .inl _ => u₀
    | .inr p => p.2
  have hu₀_ex := (hWedge idx₀ fam₀).2 target₀
  let u_zero : H.obj (op X_zero) := Classical.choose hu₀_ex
  have hu_zero : ∀ s : idx₀, H.map (Sigma.ι fam₀ s).op u_zero = target₀ s :=
    fun s => congrFun (Classical.choose_spec hu₀_ex) s
  let build := brownBuild H G hWedge hMV X_zero u_zero
  let X : ℕ → C := fun n => (build n).1
  let u : ∀ n, H.obj (op (X n)) := fun n => (build n).2
  let f : ∀ n, X n ⟶ X (n + 1) := fun n =>
    (brownStep H G hWedge hMV (build n).1 (build n).2).2.1
  have hf_u : ∀ n, H.map (f n).op (u (n + 1)) = u n := fun n =>
    (brownStep H G hWedge hMV (build n).1 (build n).2).2.2.2.1
  have hf_eq : ∀ n (i : I_G) (g₁ g₂ : G i ⟶ X n),
      H.map g₁.op (u n) = H.map g₂.op (u n) → g₁ ≫ f n = g₂ ≫ f n := fun n =>
    (brownStep H G hWedge hMV (build n).1 (build n).2).2.2.2.2
  refine ⟨X, f, u, Sigma.ι fam₀ (.inl ⟨PUnit.unit⟩),
    ⟨fun i v => ⟨Sigma.ι fam₀ (.inr ⟨i, v⟩), hu_zero (.inr ⟨i, v⟩)⟩,
    hu_zero (.inl ⟨PUnit.unit⟩), hf_u, hf_eq⟩⟩

/-- Given any `(X₀, u₀)`, construct `(Y, j : X₀ ⟶ Y, w : H.obj (op Y))` such that
`H.map j.op w = u₀` and `g ↦ H.map g.op w` is bijective on `(G i ⟶ Y) → H.obj (op (G i))`
for every `i : I_G`. -/
private noncomputable def extendToUniversal {I_G : Type v} (G : I_G → C)
    (hWedge : SatisfiesWedgeAxiom H) (hMV : SatisfiesMayerVietoris H)
    (hSeq : SatisfiesSequentialWeakColimit H)
    (hCompact : ∀ i : I_G, IsCompactForTelescopes (G i))
    (X₀ : C) (u₀ : H.obj (op X₀)) :
    Σ' (Y : C) (j : X₀ ⟶ Y) (w : H.obj (op Y)),
      H.map j.op w = u₀ ∧
      (∀ i : I_G, Function.Bijective (fun (g : G i ⟶ Y) => H.map g.op w)) := by
  obtain ⟨X, f, u, j₀, hsurj₀, hj₀, hfu, hfeq⟩ := brownSeq H G hWedge hMV X₀ u₀
  let T := HasTelescopes.telescope X f
  have hw_ex := hSeq X f u hfu
  let w : H.obj (op T.pt) := Classical.choose hw_ex
  have hw : ∀ n, H.map (T.ι n).op w = u n := Classical.choose_spec hw_ex
  let j : X₀ ⟶ T.pt := j₀ ≫ T.ι 0
  refine ⟨T.pt, j, w, ?_, fun i => ⟨?_, ?_⟩⟩
  · change H.map (j₀ ≫ T.ι 0).op w = u₀
    rw [op_comp, Functor.map_comp]
    change H.map j₀.op (H.map (T.ι 0).op w) = u₀
    rw [hw 0, hj₀]
  · intro g₁ g₂ hg
    obtain ⟨n₁, g₁', hg₁'⟩ := hCompact i X f g₁
    obtain ⟨n₂, g₂', hg₂'⟩ := hCompact i X f g₂
    let n := max n₁ n₂
    obtain ⟨g₁'', hg₁''⟩ := telescope_factor_max X f T g₁ n₁ g₁' hg₁' n (le_max_left _ _)
    obtain ⟨g₂'', hg₂''⟩ := telescope_factor_max X f T g₂ n₂ g₂' hg₂' n (le_max_right _ _)
    have hcomp : H.map g₁''.op (u n) = H.map g₂''.op (u n) := by
      rw [← hw n]
      have h1 : H.map g₁''.op (H.map (T.ι n).op w) = H.map (g₁'' ≫ T.ι n).op w := by
        rw [op_comp, Functor.map_comp]; rfl
      have h2 : H.map g₂''.op (H.map (T.ι n).op w) = H.map (g₂'' ≫ T.ι n).op w := by
        rw [op_comp, Functor.map_comp]; rfl
      rw [h1, h2, hg₁'', hg₂'']
      exact hg
    have heq_n := hfeq n i g₁'' g₂'' hcomp
    calc g₁ = g₁'' ≫ T.ι n := hg₁''.symm
      _ = g₁'' ≫ f n ≫ T.ι (n + 1) := by rw [T.w n]
      _ = (g₁'' ≫ f n) ≫ T.ι (n + 1) := by rw [Category.assoc]
      _ = (g₂'' ≫ f n) ≫ T.ι (n + 1) := by rw [heq_n]
      _ = g₂'' ≫ f n ≫ T.ι (n + 1) := by rw [Category.assoc]
      _ = g₂'' ≫ T.ι n := by rw [T.w n]
      _ = g₂ := hg₂''
  · intro v
    obtain ⟨g₀, hg₀⟩ := hsurj₀ i v
    refine ⟨g₀ ≫ T.ι 0, ?_⟩
    dsimp only
    rw [op_comp, Functor.map_comp]
    change H.map g₀.op (H.map (T.ι 0).op w) = v
    rw [hw 0, hg₀]

/-- **Brown's Representability Theorem**: Let `C` be a category with `v`-small coproducts,
weak pushouts, and sequential mapping telescopes, and let `G : I_G → C` be a `v`-small
detecting family of compact objects. If `H : Cᵒᵖ ⥤ Type v` satisfies the Wedge Axiom,
the Mayer-Vietoris Axiom, and the sequential weak colimit axiom, then `H` is representable. -/
theorem brown_representability
    {I_G : Type v} (G : I_G → C)
    (hCompact : ∀ i : I_G, IsCompactForTelescopes (G i))
    (hDetect : IsDetectingFamily G)
    (hWedge : SatisfiesWedgeAxiom H)
    (hMV : SatisfiesMayerVietoris H)
    (hSeq : SatisfiesSequentialWeakColimit H) :
    H.IsRepresentable := by
  let X_init : C := ∐ (PEmpty.elim : PEmpty.{v + 1} → C)
  have hu_init_ex := (hWedge PEmpty.{v + 1} PEmpty.elim).2 (fun e => e.elim)
  let u_init : H.obj (op X_init) := Classical.choose hu_init_ex
  obtain ⟨Y, _, y, _, hy_bij⟩ := extendToUniversal H G hWedge hMV hSeq hCompact X_init u_init
  have hbij : ∀ X : C, Function.Bijective (fun (g : X ⟶ Y) => H.map g.op y) := by
    intro X
    constructor
    · intro g₁ g₂ hg
      let X_XX : ULift.{v} Bool → C := fun _ => X
      let f : (∐ X_XX) ⟶ Y := Sigma.desc (fun b => if b.down then g₁ else g₂)
      let g : (∐ X_XX) ⟶ X := Sigma.desc (fun _ => 𝟙 X)
      let P := HasWeakPushouts.weakPushout f g
      have hg_eq : g₁ ≫ P.inl = g₂ ≫ P.inl := by
        have ht : g₁ ≫ P.inl = P.inr := by
          have h := congrArg (fun k => Sigma.ι X_XX ⟨true⟩ ≫ k) P.condition
          simp only [← Category.assoc, f, g, Sigma.ι_comp_desc] at h
          change g₁ ≫ P.inl = 𝟙 X ≫ P.inr at h
          rwa [Category.id_comp] at h
        have hf : g₂ ≫ P.inl = P.inr := by
          have h := congrArg (fun k => Sigma.ι X_XX ⟨false⟩ ≫ k) P.condition
          simp only [← Category.assoc, f, g, Sigma.ι_comp_desc] at h
          change g₂ ≫ P.inl = 𝟙 X ≫ P.inr at h
          rwa [Category.id_comp] at h
        exact ht.trans hf.symm
      have hfg : H.map f.op y = H.map g.op (H.map g₁.op y) := by
        apply (hWedge (ULift.{v} Bool) X_XX).1
        funext b
        dsimp only
        have hL : H.map (Sigma.ι X_XX b).op (H.map f.op y) = H.map (Sigma.ι X_XX b ≫ f).op y := by
          rw [op_comp, Functor.map_comp]; rfl
        have hR : H.map (Sigma.ι X_XX b).op (H.map g.op (H.map g₁.op y)) =
            H.map (Sigma.ι X_XX b ≫ g).op (H.map g₁.op y) := by
          rw [op_comp, Functor.map_comp]; rfl
        rw [hL, hR]
        cases hb : b.down
        · have h1 : Sigma.ι X_XX b ≫ f = g₂ := by simp [f, hb]
          have h2 : Sigma.ι X_XX b ≫ g = 𝟙 X := by simp [g]
          rw [h1, h2, op_id, Functor.map_id]
          exact hg.symm
        · have h1 : Sigma.ι X_XX b ≫ f = g₁ := by simp [f, hb]
          have h2 : Sigma.ι X_XX b ≫ g = 𝟙 X := by simp [g]
          rw [h1, h2, op_id, Functor.map_id]
          rfl
      obtain ⟨z, hz, _⟩ := hMV f g y (H.map g₁.op y) hfg
      obtain ⟨Z, p, w, hwp, hw_bij⟩ := extendToUniversal H G hWedge hMV hSeq hCompact P.pt z
      let φ : Y ⟶ Z := P.inl ≫ p
      have hφ_w : H.map φ.op w = y := by
        change H.map (P.inl ≫ p).op w = y
        rw [op_comp, Functor.map_comp]
        change H.map P.inl.op (H.map p.op w) = y
        rw [hwp, hz]
      have hφ_iso : IsIso φ := by
        apply hDetect φ
        intro i
        have hcomp : (fun k : G i ⟶ Y => H.map (k ≫ φ).op w) =
            (fun k : G i ⟶ Y => H.map k.op y) := by
          funext k
          rw [op_comp, Functor.map_comp]
          change H.map k.op (H.map φ.op w) = H.map k.op y
          rw [hφ_w]
        have hcomp' : Function.Bijective
            ((fun k : G i ⟶ Z => H.map k.op w) ∘ (fun k : G i ⟶ Y => k ≫ φ)) := by
          change Function.Bijective (fun k : G i ⟶ Y => H.map (k ≫ φ).op w)
          rw [hcomp]
          exact hy_bij i
        exact (Function.Bijective.of_comp_iff' (hw_bij i) (fun k : G i ⟶ Y => k ≫ φ)).mp hcomp'
      have _ : Mono φ := inferInstance
      rw [← cancel_mono φ]
      calc g₁ ≫ φ = (g₁ ≫ P.inl) ≫ p := by simp [φ]
        _ = (g₂ ≫ P.inl) ≫ p := by rw [hg_eq]
        _ = g₂ ≫ φ := by simp [φ]
    · intro u
      let fam : ULift.{v} Bool → C := fun b => if b.down then Y else X
      let X₀ := ∐ fam
      let target : ∀ b : ULift.{v} Bool, H.obj (op (fam b)) := fun b =>
        match b with
        | ⟨true⟩ => y
        | ⟨false⟩ => u
      have hu₀_ex := (hWedge (ULift.{v} Bool) fam).2 target
      let u₀ : H.obj (op X₀) := Classical.choose hu₀_ex
      have hu₀ : ∀ b : ULift.{v} Bool, H.map (Sigma.ι fam b).op u₀ = target b :=
        fun b => congrFun (Classical.choose_spec hu₀_ex) b
      obtain ⟨Z, j, w, hwj, hw_bij⟩ := extendToUniversal H G hWedge hMV hSeq hCompact X₀ u₀
      let iY : Y ⟶ Z := Sigma.ι fam ⟨true⟩ ≫ j
      let iX : X ⟶ Z := Sigma.ι fam ⟨false⟩ ≫ j
      have hiY_w : H.map iY.op w = y := by
        change H.map (Sigma.ι fam ⟨true⟩ ≫ j).op w = y
        rw [op_comp, Functor.map_comp]
        change H.map (Sigma.ι fam ⟨true⟩).op (H.map j.op w) = y
        rw [hwj]
        exact hu₀ ⟨true⟩
      have hiX_w : H.map iX.op w = u := by
        change H.map (Sigma.ι fam ⟨false⟩ ≫ j).op w = u
        rw [op_comp, Functor.map_comp]
        change H.map (Sigma.ι fam ⟨false⟩).op (H.map j.op w) = u
        rw [hwj]
        exact hu₀ ⟨false⟩
      have hiY_iso : IsIso iY := by
        apply hDetect iY
        intro i
        have hcomp : (fun k : G i ⟶ Y => H.map (k ≫ iY).op w) =
            (fun k : G i ⟶ Y => H.map k.op y) := by
          funext k
          rw [op_comp, Functor.map_comp]
          change H.map k.op (H.map iY.op w) = H.map k.op y
          rw [hiY_w]
        have hcomp' : Function.Bijective
            ((fun k : G i ⟶ Z => H.map k.op w) ∘ (fun k : G i ⟶ Y => k ≫ iY)) := by
          change Function.Bijective (fun k : G i ⟶ Y => H.map (k ≫ iY).op w)
          rw [hcomp]
          exact hy_bij i
        exact (Function.Bijective.of_comp_iff' (hw_bij i) (fun k : G i ⟶ Y => k ≫ iY)).mp hcomp'
      refine ⟨iX ≫ inv iY, ?_⟩
      rw [← hiY_w]
      change (H.map iY.op ≫ H.map (iX ≫ inv iY).op) w = u
      rw [← Functor.map_comp, ← op_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact hiX_w
  exact ⟨Y, ⟨{
    homEquiv := fun {X} => Equiv.ofBijective (fun g => H.map g.op y) (hbij X)
    homEquiv_comp := fun {X₁ X₂} f g => by
      simp only [Equiv.ofBijective_apply, op_comp, Functor.map_comp]
      rfl }⟩⟩

end Construction

end BrownRepresentability
