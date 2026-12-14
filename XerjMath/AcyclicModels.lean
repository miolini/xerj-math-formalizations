module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic

public section

namespace AcyclicModels

open CategoryTheory

/-- A nonnegatively graded chain-complex functor from a category `C` to abelian groups. -/
structure ChainFunctor.{u₁, u₂, u₃} (C : Type u₁) [Category.{u₂, u₁} C] where
  /-- The `n`-th chain group functor on objects. -/
  obj : ℕ → C → Type u₃
  /-- Abelian group structure on each `obj n X`. -/
  addCommGroup : ∀ n X, AddCommGroup (obj n X)
  /-- Action on morphisms. -/
  map : ∀ {n : ℕ} {X Y : C}, (X ⟶ Y) → (obj n X →+ obj n Y)
  /-- Functoriality on identity morphisms. -/
  map_id : ∀ n (X : C) (x : obj n X), map (𝟙 X) x = x
  /-- Functoriality on composition of morphisms. -/
  map_comp : ∀ n {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : obj n X),
    map (f ≫ g) x = map g (map f x)
  /-- Boundary differential `d_n : obj (n + 1) X →+ obj n X`. -/
  d : ∀ (n : ℕ) (X : C), obj (n + 1) X →+ obj n X
  /-- `d ∘ d = 0`. -/
  d_comp_d : ∀ (n : ℕ) (X : C) (x : obj (n + 1 + 1) X), d n X (d (n + 1) X x) = 0
  /-- Naturality of the boundary differential. -/
  map_d : ∀ (n : ℕ) {X Y : C} (f : X ⟶ Y) (x : obj (n + 1) X),
    d n Y (map f x) = map f (d n X x)

attribute [instance] ChainFunctor.addCommGroup

/-- A natural chain transformation between two `ChainFunctor`s. -/
structure ChainNatTrans {C : Type*} [Category C] (F G : ChainFunctor C) where
  /-- Component at degree `n` and object `X`. -/
  app : ∀ (n : ℕ) (X : C), F.obj n X →+ G.obj n X
  /-- Naturality in `X`. -/
  naturality : ∀ (n : ℕ) {X Y : C} (f : X ⟶ Y) (x : F.obj n X),
    app n Y (F.map f x) = G.map f (app n X x)
  /-- Commutativity with the boundary maps. -/
  comm_d : ∀ (n : ℕ) (X : C) (x : F.obj (n + 1) X),
    app n X (F.d n X x) = G.d n X (app (n + 1) X x)

/-- A natural chain homotopy between two natural chain transformations `η₁, η₂ : F ⟶ G`. -/
structure ChainHomotopy {C : Type*} [Category C] {F G : ChainFunctor C}
    (η₁ η₂ : ChainNatTrans F G) where
  /-- Homotopy operator `h_n : F_n(X) →+ G_{n+1}(X)`. -/
  homotopy : ∀ (n : ℕ) (X : C), F.obj n X →+ G.obj (n + 1) X
  /-- Naturality in `X`. -/
  naturality : ∀ (n : ℕ) {X Y : C} (f : X ⟶ Y) (x : F.obj n X),
    homotopy n Y (F.map f x) = G.map f (homotopy n X x)
  /-- Degree-0 homotopy equation: `η₁₀ - η₂₀ = d₀ ∘ h₀`. -/
  homotopy_zero : ∀ (X : C) (x : F.obj 0 X),
    η₁.app 0 X x - η₂.app 0 X x = G.d 0 X (homotopy 0 X x)
  /-- Higher-degree homotopy equation: `η₁_{n+1} - η₂_{n+1} = d_{n+1} ∘ h_{n+1} + h_n ∘ d_n`. -/
  homotopy_succ : ∀ (n : ℕ) (X : C) (x : F.obj (n + 1) X),
    η₁.app (n + 1) X x - η₂.app (n + 1) X x =
      G.d (n + 1) X (homotopy (n + 1) X x) + homotopy n X (F.d n X x)

/-- `F` has a free basis in degree `n` on a class of models `ℳ : Set C` if there is a
family of generators `e i ∈ F_n(M_i)` (`M_i ∈ ℳ`) such that `{ F.map f (e i) }` freely
generates `F_n(X)` for every `X : C`. -/
structure FreeOnModels.{w, u₁, u₂, u₃, u₄} {C : Type u₁} [Category.{u₂, u₁} C]
    (F : ChainFunctor.{u₁, u₂, u₃} C) (ℳ : Set C) (n : ℕ) where
  /-- Index type of model generators in degree `n`. -/
  Idx : Type u₄
  /-- Model object for each index. -/
  model : Idx → C
  /-- Each model belongs to `ℳ`. -/
  model_mem : ∀ i, model i ∈ ℳ
  /-- Universal generator in `F_n(M_i)`. -/
  gen : ∀ i, F.obj n (model i)
  /-- Universal extension property of a free basis. -/
  extend : ∀ {A : Type w} [AddCommGroup A] (X : C),
    ((i : Idx) → (model i ⟶ X) → A) → (F.obj n X →+ A)
  /-- Value of `extend` on basis elements `F.map f (gen i)`. -/
  extend_spec : ∀ {A : Type w} [AddCommGroup A] (X : C)
    (g : (i : Idx) → (model i ⟶ X) → A) (i : Idx) (f : model i ⟶ X),
    extend X g (F.map f (gen i)) = g i f
  /-- Uniqueness of group homomorphisms determined on basis elements. -/
  hom_ext : ∀ {A : Type w} [AddCommGroup A] (X : C) (φ ψ : F.obj n X →+ A),
    (∀ (i : Idx) (f : model i ⟶ X), φ (F.map f (gen i)) = ψ (F.map f (gen i))) → φ = ψ

/-- `G` is acyclic on models `ℳ` in positive degrees if `H_{n+1}(G(M)) = 0` for all
`M ∈ ℳ` and `n : ℕ`. -/
def IsAcyclicOn {C : Type*} [Category C] (G : ChainFunctor C) (ℳ : Set C) : Prop :=
  ∀ (n : ℕ) (M : C), M ∈ ℳ → ∀ y : G.obj (n + 1) M,
    G.d n M y = 0 → ∃ z : G.obj (n + 2) M, G.d (n + 1) M z = y

/-- **Acyclic models theorem (existence)**: if `F_n` is free on models `ℳ` for all
`n ≥ 1`, `G` is acyclic on `ℳ` in positive degrees, and `η₀ : F₀ ⟶ G₀` is a natural
transformation whose image on boundaries `F.d 0 M x` lies in `im(G.d 0 M)` for all
`M ∈ ℳ`, then `η₀` extends to a natural chain transformation `η : F ⟶ G`. -/
theorem acyclic_models_existence.{u₁, u₂, u₃, u₄, u₅}
    {C : Type u₁} [Category.{u₂, u₁} C]
    {F : ChainFunctor.{u₁, u₂, u₃} C} {G : ChainFunctor.{u₁, u₂, u₄} C} {ℳ : Set C}
    (hfree : ∀ n : ℕ, FreeOnModels.{u₄, u₁, u₂, u₃, u₅} F ℳ (n + 1))
    (hacyc : IsAcyclicOn G ℳ)
    (η₀ : ∀ X : C, F.obj 0 X →+ G.obj 0 X)
    (hnat₀ : ∀ {X Y : C} (f : X ⟶ Y) (x : F.obj 0 X),
      η₀ Y (F.map f x) = G.map f (η₀ X x))
    (haug : ∀ M : C, M ∈ ℳ → ∀ x : F.obj 1 M,
      ∃ y : G.obj 1 M, G.d 0 M y = η₀ M (F.d 0 M x)) :
    ∃ η : ChainNatTrans F G, η.app 0 = η₀ := by
  let Step (n : ℕ) :=
    { f : ∀ X : C, F.obj n X →+ G.obj n X //
      ∀ {X Y : C} (g : X ⟶ Y) (x : F.obj n X), f Y (F.map g x) = G.map g (f X x) }
  have stepBuild : ∀ (n : ℕ) (fn : Step n)
      (hcompat : ∀ (M : C), M ∈ ℳ → ∀ x : F.obj (n + 1) M,
        ∃ y : G.obj (n + 1) M, G.d n M y = fn.1 M (F.d n M x)),
      { fn1 : Step (n + 1) //
        ∀ (X : C) (x : F.obj (n + 1) X),
          fn.1 X (F.d n X x) = G.d n X (fn1.1 X x) } := by
    intro n fn hcompat
    let B := hfree n
    have hchoose : ∀ i : B.Idx,
        ∃ y : G.obj (n + 1) (B.model i),
          G.d n (B.model i) y = fn.1 (B.model i) (F.d n (B.model i) (B.gen i)) :=
      fun i => hcompat (B.model i) (B.model_mem i) (B.gen i)
    choose y hy using hchoose
    let fn1Fun : ∀ X : C, F.obj (n + 1) X →+ G.obj (n + 1) X :=
      fun X => B.extend X (fun i f => G.map f (y i))
    have fn1Nat : ∀ {X Y : C} (g : X ⟶ Y) (x : F.obj (n + 1) X),
        fn1Fun Y (F.map g x) = G.map g (fn1Fun X x) := by
      intro X Y g x
      have heq : (fn1Fun Y).comp (F.map g) = (G.map g).comp (fn1Fun X) := by
        apply B.hom_ext X
        intro i f
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, fn1Fun]
        rw [← F.map_comp, B.extend_spec, B.extend_spec, G.map_comp]
      exact congr_fun (congr_arg DFunLike.coe heq) x
    have fn1Comm : ∀ (X : C) (x : F.obj (n + 1) X),
        fn.1 X (F.d n X x) = G.d n X (fn1Fun X x) := by
      intro X x
      have heq : (fn.1 X).comp (F.d n X) = (G.d n X).comp (fn1Fun X) := by
        apply B.hom_ext X
        intro i f
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, fn1Fun]
        rw [B.extend_spec, F.map_d, fn.2, G.map_d, hy i]
      exact congr_fun (congr_arg DFunLike.coe heq) x
    exact ⟨⟨fn1Fun, fn1Nat⟩, fn1Comm⟩
  let TowerTy (n : ℕ) :=
    { f : Step n // ∀ M : C, M ∈ ℳ → ∀ x : F.obj (n + 1) M,
        ∃ y : G.obj (n + 1) M, G.d n M y = f.1 M (F.d n M x) }
  let tower : ∀ n : ℕ, TowerTy n :=
    Nat.rec ⟨⟨η₀, hnat₀⟩, haug⟩ (fun n prev =>
      let built := stepBuild n prev.1 prev.2
      have hcompat_next : ∀ M : C, M ∈ ℳ → ∀ x : F.obj (n + 2) M,
          ∃ y : G.obj (n + 2) M, G.d (n + 1) M y = built.1.1 M (F.d (n + 1) M x) := by
        intro M hM x
        apply hacyc n M hM
        rw [← built.2 M (F.d (n + 1) M x), F.d_comp_d, map_zero]
      ⟨built.1, hcompat_next⟩)
  have tower_comm : ∀ n (X : C) (x : F.obj (n + 1) X),
      (tower n).1.1 X (F.d n X x) = G.d n X ((tower (n + 1)).1.1 X x) := by
    intro n X x
    exact (stepBuild n (tower n).1 (tower n).2).2 X x
  refine ⟨{
    app := fun n => (tower n).1.1
    naturality := fun n {_ _} f x => (tower n).1.2 f x
    comm_d := tower_comm
  }, ?_⟩
  rfl

/-- **Acyclic models theorem (uniqueness up to chain homotopy)**: if `F_n` is free on
models `ℳ` for all `n : ℕ`, `G` is acyclic on `ℳ` in positive degrees, and `η₁, η₂ : F ⟶ G`
are natural chain transformations that are chain-homotopic in degree `0` via a natural
map `h₀`, then `h₀` extends to a natural chain homotopy between `η₁` and `η₂`. -/
theorem acyclic_models_uniqueness.{u₁, u₂, u₃, u₄, u₅}
    {C : Type u₁} [Category.{u₂, u₁} C]
    {F : ChainFunctor.{u₁, u₂, u₃} C} {G : ChainFunctor.{u₁, u₂, u₄} C} {ℳ : Set C}
    (hfree : ∀ n : ℕ, FreeOnModels.{u₄, u₁, u₂, u₃, u₅} F ℳ n)
    (hacyc : IsAcyclicOn G ℳ)
    (η₁ η₂ : ChainNatTrans F G)
    (h₀ : ∀ X : C, F.obj 0 X →+ G.obj 1 X)
    (hnat₀ : ∀ {X Y : C} (f : X ⟶ Y) (x : F.obj 0 X),
      h₀ Y (F.map f x) = G.map f (h₀ X x))
    (hhom₀ : ∀ (X : C) (x : F.obj 0 X),
      η₁.app 0 X x - η₂.app 0 X x = G.d 0 X (h₀ X x)) :
    ∃ h : ChainHomotopy η₁ η₂, h.homotopy 0 = h₀ := by
  let HStep (n : ℕ) :=
    { f : ∀ X : C, F.obj n X →+ G.obj (n + 1) X //
      ∀ {X Y : C} (g : X ⟶ Y) (x : F.obj n X), f Y (F.map g x) = G.map g (f X x) }
  have hStepBuild : ∀ (n : ℕ) (hn : HStep n)
      (hprev : ∀ (X : C) (x : F.obj (n + 1) X),
        G.d n X (η₁.app (n + 1) X x - η₂.app (n + 1) X x - hn.1 X (F.d n X x)) = 0),
      { hn1 : HStep (n + 1) //
        ∀ (X : C) (x : F.obj (n + 1) X),
          η₁.app (n + 1) X x - η₂.app (n + 1) X x =
            G.d (n + 1) X (hn1.1 X x) + hn.1 X (F.d n X x) } := by
    intro n hn hprev
    let B := hfree (n + 1)
    have hchoose : ∀ i : B.Idx,
        ∃ s : G.obj (n + 2) (B.model i),
          G.d (n + 1) (B.model i) s =
            η₁.app (n + 1) (B.model i) (B.gen i) -
              η₂.app (n + 1) (B.model i) (B.gen i) -
              hn.1 (B.model i) (F.d n (B.model i) (B.gen i)) :=
      fun i => hacyc n (B.model i) (B.model_mem i) _ (hprev (B.model i) (B.gen i))
    choose s hs using hchoose
    let hn1Fun : ∀ X : C, F.obj (n + 1) X →+ G.obj (n + 2) X :=
      fun X => B.extend X (fun i f => G.map f (s i))
    have hn1Nat : ∀ {X Y : C} (g : X ⟶ Y) (x : F.obj (n + 1) X),
        hn1Fun Y (F.map g x) = G.map g (hn1Fun X x) := by
      intro X Y g x
      have heq : (hn1Fun Y).comp (F.map g) = (G.map g).comp (hn1Fun X) := by
        apply B.hom_ext X
        intro i f
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, hn1Fun]
        rw [← F.map_comp, B.extend_spec, B.extend_spec, G.map_comp]
      exact congr_fun (congr_arg DFunLike.coe heq) x
    have hn1Eq : ∀ (X : C) (x : F.obj (n + 1) X),
        η₁.app (n + 1) X x - η₂.app (n + 1) X x =
          G.d (n + 1) X (hn1Fun X x) + hn.1 X (F.d n X x) := by
      intro X x
      let lhs : F.obj (n + 1) X →+ G.obj (n + 1) X := η₁.app (n + 1) X - η₂.app (n + 1) X
      let rhs : F.obj (n + 1) X →+ G.obj (n + 1) X :=
        (G.d (n + 1) X).comp (hn1Fun X) + (hn.1 X).comp (F.d n X)
      have heq : lhs = rhs := by
        apply B.hom_ext X
        intro i f
        simp only [lhs, rhs, AddMonoidHom.sub_apply, AddMonoidHom.add_apply,
          AddMonoidHom.coe_comp, Function.comp_apply, hn1Fun]
        rw [B.extend_spec, η₁.naturality, η₂.naturality, G.map_d, F.map_d, hn.2, hs i]
        simp only [map_sub]
        abel
      exact congr_fun (congr_arg DFunLike.coe heq) x
    exact ⟨⟨hn1Fun, hn1Nat⟩, hn1Eq⟩
  have hprev_zero : ∀ (X : C) (x : F.obj 1 X),
      G.d 0 X (η₁.app 1 X x - η₂.app 1 X x - h₀ X (F.d 0 X x)) = 0 := by
    intro X x
    rw [map_sub, map_sub, ← η₁.comm_d, ← η₂.comm_d, ← hhom₀ X (F.d 0 X x)]
    abel
  let HTowerTy (n : ℕ) :=
    { f : HStep n // ∀ (X : C) (x : F.obj (n + 1) X),
        G.d n X (η₁.app (n + 1) X x - η₂.app (n + 1) X x - f.1 X (F.d n X x)) = 0 }
  let hTower : ∀ n : ℕ, HTowerTy n :=
    Nat.rec ⟨⟨h₀, hnat₀⟩, hprev_zero⟩ (fun n prev =>
      let built := hStepBuild n prev.1 prev.2
      have hprev_next : ∀ (X : C) (x : F.obj (n + 2) X),
          G.d (n + 1) X (η₁.app (n + 2) X x - η₂.app (n + 2) X x -
            built.1.1 X (F.d (n + 1) X x)) = 0 := by
        intro X x
        rw [map_sub, map_sub, ← η₁.comm_d, ← η₂.comm_d, ← sub_eq_zero]
        have hstep := built.2 X (F.d (n + 1) X x)
        rw [F.d_comp_d, map_zero, add_zero] at hstep
        rw [← hstep]
        abel
      ⟨built.1, hprev_next⟩)
  refine ⟨{
    homotopy := fun n => (hTower n).1.1
    naturality := fun n {_ _} f x => (hTower n).1.2 f x
    homotopy_zero := hhom₀
    homotopy_succ := fun n X x => (hStepBuild n (hTower n).1 (hTower n).2).2 X x
  }, rfl⟩

end AcyclicModels

end
