module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Stanley's Reciprocity Theorem

This file formalizes **Stanley's reciprocity theorem** for finite posets:

* `StanleyReciprocity.weakOrderCount P m`: the number `Ω(P, m)` of order-preserving maps
  `f : P → Fin m` (`Monotone f`).
* `StanleyReciprocity.strictOrderCount P m`: the number `Ω°(P, m)` of strictly order-preserving
  maps `f : P → Fin m` (`StrictMono f`).
* `StanleyReciprocity.orderPoly P`: the unique polynomial `Ω(P, X) ∈ ℚ[X]` such that
  `(orderPoly P).eval (m : ℚ) = (weakOrderCount P m : ℚ)` for all `m : ℕ`.
* `StanleyReciprocity.orderPoly_eval`: `(orderPoly P).eval (m : ℚ) = (weakOrderCount P m : ℚ)`.
* `StanleyReciprocity.stanley_reciprocity`: **Stanley's reciprocity theorem**:
  `(orderPoly P).eval (-(m : ℚ)) = (-1 : ℚ) ^ Fintype.card P * (strictOrderCount P m : ℚ)`
  for all `m : ℕ`.
* `StanleyReciprocity.orderPoly_unique`: uniqueness of `orderPoly P`.
-/

namespace StanleyReciprocity

open Polynomial

private noncomputable def incompCount (P : Type*) [Fintype P] [PartialOrder P] : ℕ :=
  letI := Classical.decRel (α := P) (· ≤ ·)
  (Finset.univ.filter fun p : P × P => ¬ (p.1 ≤ p.2) ∧ ¬ (p.2 ≤ p.1)).card

private noncomputable def posetMeasure (P : Type*) [Fintype P] [PartialOrder P] : ℕ :=
  Fintype.card P * (Fintype.card P * Fintype.card P + 1) + incompCount P

private lemma incompCount_le_card_sq (P : Type*) [Fintype P] [PartialOrder P] :
    incompCount P ≤ Fintype.card P * Fintype.card P := by
  classical
  unfold incompCount
  calc (Finset.univ.filter fun p : P × P => ¬ (p.1 ≤ p.2) ∧ ¬ (p.2 ≤ p.1)).card
      ≤ (Finset.univ : Finset (P × P)).card := Finset.card_filter_le _ _
    _ = Fintype.card P * Fintype.card P := by simp

@[instance_reducible]
private def extOrder {P : Type*} [PartialOrder P] (u v : P) (_huv : ¬ u ≤ v) (hvu : ¬ v ≤ u) :
    PartialOrder P where
  le x y := x ≤ y ∨ (x ≤ u ∧ v ≤ y)
  lt x y := (x ≤ y ∨ (x ≤ u ∧ v ≤ y)) ∧ ¬ (y ≤ x ∨ (y ≤ u ∧ v ≤ x))
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := Or.inl (le_refl x)
  le_trans x y z hxy hyz := by
    rcases hxy with hxy | ⟨hxu, hvy⟩
    · rcases hyz with hyz | ⟨hyu, hvz⟩
      · exact Or.inl (le_trans hxy hyz)
      · exact Or.inr ⟨le_trans hxy hyu, hvz⟩
    · rcases hyz with hyz | ⟨hyu, hvz⟩
      · exact Or.inr ⟨hxu, le_trans hvy hyz⟩
      · exact absurd (le_trans hvy hyu) hvu
  le_antisymm x y hxy hyx := by
    rcases hxy with hxy | ⟨hxu, hvy⟩
    · rcases hyx with hyx | ⟨hyu, hvx⟩
      · exact le_antisymm hxy hyx
      · exact absurd (le_trans hvx (le_trans hxy hyu)) hvu
    · rcases hyx with hyx | ⟨hyu, hvx⟩
      · exact absurd (le_trans hvy (le_trans hyx hxu)) hvu
      · exact absurd (le_trans hvy hyu) hvu

private lemma incompCount_extOrder_lt {P : Type*} [Fintype P] [PartialOrder P]
    (u v : P) (huv : ¬ u ≤ v) (hvu : ¬ v ≤ u) :
    @incompCount P _ (extOrder u v huv hvu) < incompCount P := by
  classical
  unfold incompCount
  let s₁ := @Finset.univ (P × P) _ |>.filter
    (fun p : P × P => ¬ (@LE.le P (extOrder u v huv hvu).toLE p.1 p.2) ∧
      ¬ (@LE.le P (extOrder u v huv hvu).toLE p.2 p.1))
  let s₂ := Finset.univ.filter fun p : P × P => ¬ (p.1 ≤ p.2) ∧ ¬ (p.2 ≤ p.1)
  change s₁.card < s₂.card
  refine Finset.card_lt_card ⟨fun p hp => ?_, ?_⟩
  · simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨fun h => hp.1 (Or.inl h), fun h => hp.2 (Or.inl h)⟩
  · intro hsub
    have huv_mem : (u, v) ∈ s₂ := by
      simp [s₂, huv, hvu]
    have huv_not : (u, v) ∉ s₁ := by
      simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
      intro h
      exfalso
      apply h
      exact Or.inr ⟨le_refl u, le_refl v⟩
    exact huv_not (hsub huv_mem)

private abbrev quotType {P : Type*} (v : P) := {x : P // x ≠ v}

@[instance_reducible]
private def quotOrder {P : Type*} [PartialOrder P] [DecidableEq P]
    (u v : P) (huv : ¬ u ≤ v) (hvu : ¬ v ≤ u) :
    PartialOrder (quotType v) where
  le x y :=
    if x.1 = u ∧ y.1 = u then True
    else if x.1 = u then u ≤ y.1 ∨ v ≤ y.1
    else if y.1 = u then x.1 ≤ u ∨ x.1 ≤ v
    else x.1 ≤ y.1 ∨ (x.1 ≤ u ∧ v ≤ y.1) ∨ (x.1 ≤ v ∧ u ≤ y.1)
  lt x y :=
    (if x.1 = u ∧ y.1 = u then True
     else if x.1 = u then u ≤ y.1 ∨ v ≤ y.1
     else if y.1 = u then x.1 ≤ u ∨ x.1 ≤ v
     else x.1 ≤ y.1 ∨ (x.1 ≤ u ∧ v ≤ y.1) ∨ (x.1 ≤ v ∧ u ≤ y.1)) ∧
    ¬ (if y.1 = u ∧ x.1 = u then True
       else if y.1 = u then u ≤ x.1 ∨ v ≤ x.1
       else if x.1 = u then y.1 ≤ u ∨ y.1 ≤ v
       else y.1 ≤ x.1 ∨ (y.1 ≤ u ∧ v ≤ x.1) ∨ (y.1 ≤ v ∧ u ≤ x.1))
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := by
    by_cases hxu : x.1 = u <;> simp [hxu]
  le_trans x y z hxy hyz := by
    by_cases hxu : x.1 = u
    · by_cases hyu : y.1 = u
      · by_cases hzu : z.1 = u
        · simp [hxu, hzu]
        · simp only [hxu, hyu, hzu, ↓reduceIte, and_false] at hyz ⊢
          exact hyz
      · by_cases hzu : z.1 = u
        · simp [hxu, hzu]
        · simp only [hxu, hyu, hzu, and_false, ↓reduceIte] at hxy hyz ⊢
          rcases hxy with huy | hvy <;>
            rcases hyz with hyz | ⟨_, hvz⟩ | ⟨_, huz⟩
          · exact Or.inl (le_trans huy hyz)
          · exact Or.inr hvz
          · exact Or.inl huz
          · exact Or.inr (le_trans hvy hyz)
          · exact Or.inr hvz
          · exact Or.inl huz
    · by_cases hyu : y.1 = u
      · by_cases hzu : z.1 = u
        · simp only [hxu, hyu, hzu, and_true, ↓reduceIte] at hxy ⊢
          exact hxy
        · simp only [hxu, hyu, hzu, and_true, ↓reduceIte] at hxy hyz ⊢
          rcases hxy with hxu' | hxv <;> rcases hyz with huz | hvz
          · exact Or.inl (le_trans hxu' huz)
          · exact Or.inr (Or.inl ⟨hxu', hvz⟩)
          · exact Or.inr (Or.inr ⟨hxv, huz⟩)
          · exact Or.inl (le_trans hxv hvz)
      · by_cases hzu : z.1 = u
        · simp only [hxu, hyu, hzu, and_false, ↓reduceIte, false_and] at hxy hyz ⊢
          rcases hxy with hxy | ⟨hxu', hvy⟩ | ⟨hxv, huy⟩ <;> rcases hyz with hyu' | hyv
          · exact Or.inl (le_trans hxy hyu')
          · exact Or.inr (le_trans hxy hyv)
          · exact Or.inl hxu'
          · exact absurd (le_antisymm hyv hvy) y.2
          · exact absurd (le_trans huy hyu') (fun h => hyu (le_antisymm hyu' huy))
          · exact Or.inr hxv
        · simp only [hxu, hyu, hzu, and_false, ↓reduceIte] at hxy hyz ⊢
          rcases hxy with hxy | ⟨hxu', hvy⟩ | ⟨hxv, huy⟩ <;>
            rcases hyz with hyz | ⟨hyu', hvz⟩ | ⟨hyv, huz⟩
          · exact Or.inl (le_trans hxy hyz)
          · exact Or.inr (Or.inl ⟨le_trans hxy hyu', hvz⟩)
          · exact Or.inr (Or.inr ⟨le_trans hxy hyv, huz⟩)
          · exact Or.inr (Or.inl ⟨hxu', le_trans hvy hyz⟩)
          · exact absurd (le_trans hvy hyu') hvu
          · exact Or.inl (le_trans hxu' huz)
          · exact Or.inr (Or.inr ⟨hxv, le_trans huy hyz⟩)
          · exact Or.inl (le_trans hxv hvz)
          · exact absurd (le_trans huy hyv) huv
  le_antisymm x y hxy hyx := by
    by_cases hxu : x.1 = u <;> by_cases hyu : y.1 = u
    · exact Subtype.ext (hxu.trans hyu.symm)
    · simp only [hxu, hyu, and_false, ↓reduceIte, false_and] at hxy hyx
      rcases hxy with huy | hvy <;> rcases hyx with hyu' | hyv
      · exact absurd (le_antisymm huy hyu') (fun h => hyu h.symm)
      · exact absurd (le_trans huy hyv) huv
      · exact absurd (le_trans hvy hyu') hvu
      · exact absurd (le_antisymm hvy hyv) (fun h => y.2 h.symm)
    · simp only [hxu, hyu, and_false, ↓reduceIte, false_and] at hxy hyx
      rcases hxy with hxu' | hxv <;> rcases hyx with hux | hvx
      · exact absurd (le_antisymm hxu' hux) hxu
      · exact absurd (le_trans hvx hxu') hvu
      · exact absurd (le_trans hux hxv) huv
      · exact absurd (le_antisymm hxv hvx) x.2
    · simp only [hxu, hyu, and_false, ↓reduceIte] at hxy hyx
      rcases hxy with hxy | ⟨hxu', hvy⟩ | ⟨hxv, huy⟩ <;>
        rcases hyx with hyx | ⟨hyu', hvx⟩ | ⟨hyv, hux⟩
      · exact Subtype.ext (le_antisymm hxy hyx)
      · exact absurd (le_trans hvx (le_trans hxy hyu')) hvu
      · exact absurd (le_trans hux (le_trans hxy hyv)) huv
      · exact absurd (le_trans hvy (le_trans hyx hxu')) hvu
      · exact absurd (le_trans hvy hyu') hvu
      · exact absurd (le_antisymm hvy hyv) (fun h => y.2 h.symm)
      · exact absurd (le_trans huy (le_trans hyx hxv)) huv
      · exact absurd (le_antisymm huy hyu') (fun h => hyu h.symm)
      · exact absurd (le_trans huy hyv) huv

private lemma card_quotType {P : Type*} [Fintype P] [DecidableEq P] (v : P) :
    Fintype.card (quotType v) = Fintype.card P - 1 := by
  unfold quotType
  rw [Fintype.card_subtype_compl]
  have h1 : Fintype.card {x : P // x = v} = 1 := Fintype.card_unique
  omega

private lemma monotone_extOrder_iff {P : Type*} [PartialOrder P] {u v : P}
    (huv : ¬ u ≤ v) (hvu : ¬ v ≤ u) {m : ℕ} (f : P → Fin m) :
    @Monotone P (Fin m) (extOrder u v huv hvu).toPreorder _ f ↔ Monotone f ∧ f u ≤ f v := by
  constructor
  · intro hf
    refine ⟨fun x y hxy => hf (Or.inl hxy), hf (Or.inr ⟨le_refl u, le_refl v⟩)⟩
  · rintro ⟨hf, huv_le⟩ x y (hxy | ⟨hxu, hvy⟩)
    · exact hf hxy
    · exact le_trans (hf hxu) (le_trans huv_le (hf hvy))

private lemma strictMono_extOrder_iff {P : Type*} [PartialOrder P] {u v : P}
    (huv : ¬ u ≤ v) (hvu : ¬ v ≤ u) {m : ℕ} (f : P → Fin m) :
    @StrictMono P (Fin m) (extOrder u v huv hvu).toPreorder _ f ↔ StrictMono f ∧ f u < f v := by
  constructor
  · intro hf
    have hlt_uv : @LT.lt P (extOrder u v huv hvu).toLT u v := by
      refine ⟨Or.inr ⟨le_refl u, le_refl v⟩, ?_⟩
      rintro (h | ⟨h1, _⟩)
      · exact hvu h
      · exact hvu h1
    refine ⟨fun x y hxy => hf ⟨Or.inl (le_of_lt hxy), ?_⟩, hf hlt_uv⟩
    rintro (h | ⟨h1, h2⟩)
    · exact not_lt_of_ge h hxy
    · exact hvu (le_trans h2 (le_trans (le_of_lt hxy) h1))
  · rintro ⟨hf, huv_lt⟩ x y ⟨hxy | ⟨hxu, hvy⟩, hyx⟩
    · have hne : x ≠ y := by
        intro h
        subst h
        exact hyx (Or.inl (le_refl x))
      exact hf (lt_of_le_of_ne hxy hne)
    · have hfx : f x ≤ f u := hf.monotone hxu
      have hfy : f v ≤ f y := hf.monotone hvy
      exact lt_of_le_of_lt hfx (lt_of_lt_of_le huv_lt hfy)

private lemma quotOrder_le_iff {P : Type*} [PartialOrder P] [DecidableEq P] {u v : P}
    (huv : ¬ u ≤ v) (hvu : ¬ v ≤ u) (x y : quotType v) :
    @LE.le (quotType v) (quotOrder u v huv hvu).toLE x y ↔
      if x.1 = u ∧ y.1 = u then True
      else if x.1 = u then u ≤ y.1 ∨ v ≤ y.1
      else if y.1 = u then x.1 ≤ u ∨ x.1 ≤ v
      else x.1 ≤ y.1 ∨ (x.1 ≤ u ∧ v ≤ y.1) ∨ (x.1 ≤ v ∧ u ≤ y.1) := Iff.rfl

private lemma monotone_quotOrder_iff {P : Type*} [PartialOrder P] [DecidableEq P] {u v : P}
    (huv : ¬ u ≤ v) (hvu : ¬ v ≤ u) {m : ℕ} (f : quotType v → Fin m) :
    @Monotone (quotType v) (Fin m) (quotOrder u v huv hvu).toPreorder _ f ↔
      Monotone (fun x : P =>
        if hx : x = v then f ⟨u, fun h => huv (h ▸ le_refl v)⟩ else f ⟨x, hx⟩) := by
  let g : P → Fin m := fun x =>
    if hx : x = v then f ⟨u, fun h => huv (h ▸ le_refl v)⟩ else f ⟨x, hx⟩
  have hgu : g u = f ⟨u, fun h => huv (h ▸ le_refl v)⟩ := by
    have huv_ne : u ≠ v := fun h => huv (h ▸ le_refl v)
    simp [g, huv_ne]
  have hgv : g v = f ⟨u, fun h => huv (h ▸ le_refl v)⟩ := by simp [g]
  have hg_coe : ∀ x : quotType v, g x.1 = f x := fun x => by simp [g, x.2]
  constructor
  · intro hf x y hxy
    change g x ≤ g y
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · simp [g, hxv, hyv]
    · have hy' : g y = f ⟨y, hyv⟩ := hg_coe ⟨y, hyv⟩
      rw [hxv, hgv, hy']
      apply hf
      by_cases hyu : y = u
      · rw [hxv, hyu] at hxy; exact absurd hxy hvu
      · rw [quotOrder_le_iff]
        simp only [hyu, and_false, ↓reduceIte]
        exact Or.inr (hxv ▸ hxy)
    · have hx' : g x = f ⟨x, hxv⟩ := hg_coe ⟨x, hxv⟩
      rw [hyv, hgv, hx']
      apply hf
      by_cases hxu : x = u
      · rw [hyv, hxu] at hxy; exact absurd hxy huv
      · rw [quotOrder_le_iff]
        simp only [hxu, ↓reduceIte]
        exact Or.inr (hyv ▸ hxy)
    · have hx' : g x = f ⟨x, hxv⟩ := hg_coe ⟨x, hxv⟩
      have hy' : g y = f ⟨y, hyv⟩ := hg_coe ⟨y, hyv⟩
      rw [hx', hy']
      apply hf
      rw [quotOrder_le_iff]
      by_cases hxu : x = u <;> by_cases hyu : y = u
      · simp [hxu, hyu]
      · simp [hxu, hyu]; exact Or.inl (hxu ▸ hxy)
      · simp [hxu, hyu]; exact Or.inl (hyu ▸ hxy)
      · simp [hxu, hyu]; exact Or.inl hxy
  · intro hg x y hxy
    rw [← hg_coe x, ← hg_coe y]
    by_cases hxu : x.1 = u <;> by_cases hyu : y.1 = u
    · simp [g, hxu, hyu]
    · rw [quotOrder_le_iff] at hxy
      simp only [hxu, hyu, ↓reduceIte] at hxy
      rcases hxy with huy | hvy
      · have : g x.1 = g u := by simp [g, hxu, hgu]
        rw [this]
        exact hg huy
      · have : g x.1 = g v := by simp [g, hxu, hgv]
        rw [this]
        exact hg hvy
    · rw [quotOrder_le_iff] at hxy
      simp only [hxu, hyu, ↓reduceIte] at hxy
      rcases hxy with hxu' | hxv
      · have : g y.1 = g u := by simp [g, hyu, hgu]
        rw [this]
        exact hg hxu'
      · have : g y.1 = g v := by simp [g, hyu, hgv]
        rw [this]
        exact hg hxv
    · rw [quotOrder_le_iff] at hxy
      simp only [hxu, hyu, ↓reduceIte] at hxy
      rcases hxy with hxy | ⟨hxu', hvy⟩ | ⟨hxv, huy⟩
      · exact hg hxy
      · have huv_eq : g u = g v := by rw [hgu, hgv]
        exact le_trans (hg hxu') (by change g u ≤ g y.1; rw [huv_eq]; exact hg hvy)
      · have huv_eq : g u = g v := by rw [hgu, hgv]
        exact le_trans (hg hxv) (by change g v ≤ g y.1; rw [← huv_eq]; exact hg huy)

private lemma strictMono_quotOrder_iff {P : Type*} [PartialOrder P] [DecidableEq P] {u v : P}
    (huv : ¬ u ≤ v) (hvu : ¬ v ≤ u) {m : ℕ} (f : quotType v → Fin m) :
    @StrictMono (quotType v) (Fin m) (quotOrder u v huv hvu).toPreorder _ f ↔
      StrictMono (fun x : P =>
        if hx : x = v then f ⟨u, fun h => huv (h ▸ le_refl v)⟩ else f ⟨x, hx⟩) := by
  let g : P → Fin m := fun x =>
    if hx : x = v then f ⟨u, fun h => huv (h ▸ le_refl v)⟩ else f ⟨x, hx⟩
  have hgu : g u = f ⟨u, fun h => huv (h ▸ le_refl v)⟩ := by
    have huv_ne : u ≠ v := fun h => huv (h ▸ le_refl v)
    simp [g, huv_ne]
  have hgv : g v = f ⟨u, fun h => huv (h ▸ le_refl v)⟩ := by simp [g]
  have hg_coe : ∀ x : quotType v, g x.1 = f x := fun x => by simp [g, x.2]
  constructor
  · intro hf x y hxy
    change g x < g y
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · subst hxv; subst hyv; exact absurd hxy (lt_irrefl _)
    · have hy' : g y = f ⟨y, hyv⟩ := hg_coe ⟨y, hyv⟩
      rw [hxv, hgv, hy']
      apply hf
      have hyu : y ≠ u := fun h => hvu (hxv ▸ h ▸ le_of_lt hxy)
      refine ⟨by simp [hyu, hxv ▸ le_of_lt hxy], ?_⟩
      simp only [hyu]
      rintro (h | h)
      · exact hvu (le_trans (hxv ▸ le_of_lt hxy) h)
      · exact not_lt_of_ge h (hxv ▸ hxy)
    · have hx' : g x = f ⟨x, hxv⟩ := hg_coe ⟨x, hxv⟩
      rw [hyv, hgv, hx']
      apply hf
      have hxu : x ≠ u := fun h => huv (hyv ▸ h ▸ le_of_lt hxy)
      refine ⟨by simp [hxu, hyv ▸ le_of_lt hxy], ?_⟩
      simp only [hxu]
      rintro (h | h)
      · exact huv (le_trans h (hyv ▸ le_of_lt hxy))
      · exact not_lt_of_ge h (hyv ▸ hxy)
    · have hx' : g x = f ⟨x, hxv⟩ := hg_coe ⟨x, hxv⟩
      have hy' : g y = f ⟨y, hyv⟩ := hg_coe ⟨y, hyv⟩
      rw [hx', hy']
      apply hf
      by_cases hxu : x = u <;> by_cases hyu : y = u
      · subst hxu; subst hyu; exact absurd hxy (lt_irrefl _)
      · refine ⟨by simp [hxu, hyu]; exact Or.inl (hxu ▸ le_of_lt hxy), ?_⟩
        simp only [hxu, hyu]
        rintro (h | h)
        · exact not_lt_of_ge h (hxu ▸ hxy)
        · exact huv (le_trans (hxu ▸ le_of_lt hxy) h)
      · refine ⟨by simp [hxu, hyu]; exact Or.inl (hyu ▸ le_of_lt hxy), ?_⟩
        simp only [hxu, hyu]
        rintro (h | h)
        · exact not_lt_of_ge h (hyu ▸ hxy)
        · exact hvu (le_trans h (hyu ▸ le_of_lt hxy))
      · refine ⟨by simp [hxu, hyu, le_of_lt hxy], ?_⟩
        simp only [hxu, hyu, and_false, ↓reduceIte, not_or]
        refine ⟨fun h => not_lt_of_ge h hxy, ?_, ?_⟩
        · rintro ⟨hyu', hvx⟩
          exact hvu (le_trans hvx (le_trans (le_of_lt hxy) hyu'))
        · rintro ⟨hyv', hux⟩
          exact huv (le_trans hux (le_trans (le_of_lt hxy) hyv'))
  · intro hg x y ⟨hxy, hyx⟩
    rw [← hg_coe x, ← hg_coe y]
    by_cases hxu : x.1 = u <;> by_cases hyu : y.1 = u
    · exfalso; apply hyx; simp [hxu, hyu]
    · simp only [hxu, hyu, and_false, ↓reduceIte] at hxy
      rcases hxy with huy | hvy
      · have hyu_lt : u < y.1 := lt_of_le_of_ne huy (Ne.symm hyu)
        have : g x.1 = g u := by simp [g, hxu, hgu]
        rw [this]
        exact hg hyu_lt
      · have hyv_lt : v < y.1 := lt_of_le_of_ne hvy (Ne.symm y.2)
        have : g x.1 = g v := by simp [g, hxu, hgv]
        rw [this]
        exact hg hyv_lt
    · simp only [hxu, hyu, ↓reduceIte] at hxy
      rcases hxy with hxu' | hxv
      · have hxu_lt : x.1 < u := lt_of_le_of_ne hxu' hxu
        have : g y.1 = g u := by simp [g, hyu, hgu]
        rw [this]
        exact hg hxu_lt
      · have hxv_lt : x.1 < v := lt_of_le_of_ne hxv x.2
        have : g y.1 = g v := by simp [g, hyu, hgv]
        rw [this]
        exact hg hxv_lt
    · simp only [hxu, hyu, and_false, ↓reduceIte] at hxy
      rcases hxy with hxy | ⟨hxu', hvy⟩ | ⟨hxv, huy⟩
      · have hne : x.1 ≠ y.1 := by
          intro h
          apply hyx
          simp only [hxu, hyu, ↓reduceIte]
          exact Or.inl (le_of_eq h.symm)
        exact hg (lt_of_le_of_ne hxy hne)
      · have hxu_lt : x.1 < u := lt_of_le_of_ne hxu' hxu
        have hvy_lt : v < y.1 := lt_of_le_of_ne hvy (Ne.symm y.2)
        have huv_eq : g u = g v := by rw [hgu, hgv]
        exact lt_trans (hg hxu_lt) (by change g u < g y.1; rw [huv_eq]; exact hg hvy_lt)
      · have hxv_lt : x.1 < v := lt_of_le_of_ne hxv x.2
        have huy_lt : u < y.1 := lt_of_le_of_ne huy (Ne.symm hyu)
        have huv_eq : g u = g v := by rw [hgu, hgv]
        exact lt_trans (hg hxv_lt) (by change g v < g y.1; rw [← huv_eq]; exact hg huy_lt)

public section

/-- The weak order polynomial count `Ω(P, m) = #{f : P → Fin m | Monotone f}`. -/
noncomputable def weakOrderCount (P : Type*) [Fintype P] [PartialOrder P] (m : ℕ) : ℕ :=
  letI := Classical.decEq P
  letI := Classical.decPred (fun f : P → Fin m => Monotone f)
  (Finset.univ.filter fun f : P → Fin m => Monotone f).card

/-- The strict order polynomial count `Ω°(P, m) = #{f : P → Fin m | StrictMono f}`. -/
noncomputable def strictOrderCount (P : Type*) [Fintype P] [PartialOrder P] (m : ℕ) : ℕ :=
  letI := Classical.decEq P
  letI := Classical.decPred (fun f : P → Fin m => StrictMono f)
  (Finset.univ.filter fun f : P → Fin m => StrictMono f).card

end

private lemma weakOrderCount_eq_card_filter {P : Type*} [Fintype P] [PartialOrder P]
    {m : ℕ} [Fintype (P → Fin m)] (p : DecidablePred (fun f : P → Fin m => Monotone f)) :
    (Finset.univ.filter fun f : P → Fin m => Monotone f).card = weakOrderCount P m := by
  unfold weakOrderCount
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma strictOrderCount_eq_card_filter {P : Type*} [Fintype P] [PartialOrder P]
    {m : ℕ} [Fintype (P → Fin m)] (p : DecidablePred (fun f : P → Fin m => StrictMono f)) :
    (Finset.univ.filter fun f : P → Fin m => StrictMono f).card = strictOrderCount P m := by
  unfold strictOrderCount
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma weakOrderCount_congr {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (e : P ≃o Q) (m : ℕ) :
    weakOrderCount P m = weakOrderCount Q m := by
  classical
  rw [← weakOrderCount_eq_card_filter (P := P) _, ← weakOrderCount_eq_card_filter (P := Q) _]
  refine Finset.card_bij (fun f _ => f ∘ e.symm)
    (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hf).2.comp e.symm.monotone⟩)
    (fun f₁ _ f₂ _ h => by funext x; simpa using congrFun h (e x))
    (fun g hg => ⟨g ∘ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hg).2.comp e.monotone⟩, by ext x; simp⟩)

private lemma strictOrderCount_congr {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (e : P ≃o Q) (m : ℕ) :
    strictOrderCount P m = strictOrderCount Q m := by
  classical
  rw [← strictOrderCount_eq_card_filter (P := P) _, ← strictOrderCount_eq_card_filter (P := Q) _]
  refine Finset.card_bij (fun f _ => f ∘ e.symm)
    (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hf).2.comp e.symm.strictMono⟩)
    (fun f₁ _ f₂ _ h => by funext x; simpa using congrFun h (e x))
    (fun g hg => ⟨g ∘ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hg).2.comp e.strictMono⟩, by ext x; simp⟩)

private lemma strictOrderCount_fin (N m : ℕ) :
    strictOrderCount (Fin N) m = Nat.choose m N := by
  classical
  rw [← strictOrderCount_eq_card_filter (P := Fin N) _]
  let s1 := Finset.univ.filter (fun f : Fin N → Fin m => StrictMono f)
  let s2 := (Finset.univ : Finset (Fin m)).powersetCard N
  change s1.card = Nat.choose m N
  have hs2 : s2.card = Nat.choose m N := by simp [s2]
  rw [← hs2]
  refine Finset.card_bij (fun f _ => Finset.univ.image f)
    (fun f hf => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2.injective, Finset.card_fin]⟩)
    (fun f₁ hf₁ f₂ hf₂ himg => ?_)
    (fun S hS => ?_)
  · have h1 := (Finset.mem_filter.mp hf₁).2
    have h2 := (Finset.mem_filter.mp hf₂).2
    let emb₁ : Fin N ↪o Fin m := OrderEmbedding.ofStrictMono f₁ h1
    let emb₂ : Fin N ↪o Fin m := OrderEmbedding.ofStrictMono f₂ h2
    have hc₁ : (Finset.univ.image f₁).card = N := by
      rw [Finset.card_image_of_injective _ h1.injective, Finset.card_fin]
    have hc₂ : (Finset.univ.image f₂).card = N := by
      rw [Finset.card_image_of_injective _ h2.injective, Finset.card_fin]
    have he₁ : emb₁ = (Finset.univ.image f₁).orderEmbOfFin hc₁ :=
      Finset.orderEmbOfFin_unique' hc₁ (fun x => Finset.mem_image_of_mem f₁ (Finset.mem_univ x))
    have he₂ : emb₂ = (Finset.univ.image f₂).orderEmbOfFin hc₂ :=
      Finset.orderEmbOfFin_unique' hc₂ (fun x => Finset.mem_image_of_mem f₂ (Finset.mem_univ x))
    ext i
    have h_eq : (emb₁ i : Fin m) = (emb₂ i : Fin m) := by
      rw [he₁, he₂]
      congr 2
    exact congrArg Fin.val h_eq
  · have hS_card : S.card = N := (Finset.mem_powersetCard.mp hS).2
    refine ⟨fun i => (S.orderEmbOfFin hS_card) i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.orderEmbOfFin hS_card).strictMono⟩, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem S hS_card i
    · intro hx
      have hx_range : x ∈ Set.range (S.orderEmbOfFin hS_card) := by
        rw [Finset.range_orderEmbOfFin S hS_card]
        exact hx
      exact Set.mem_range.mp hx_range

private lemma strictMono_fin_add_le {N M : ℕ} (g : Fin N → Fin M) (hg : StrictMono g)
    {i j : Fin N} (hij : i ≤ j) : (g i).1 + (j.1 - i.1) ≤ (g j).1 := by
  have hstep : ∀ d : ℕ, (hd : i.1 + d < N) → (g i).1 + d ≤ (g ⟨i.1 + d, hd⟩).1 := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hlt : g ⟨i.1 + d, by omega⟩ < g ⟨i.1 + d + 1, hd⟩ := hg (by simp [Fin.lt_def])
      have heq : (⟨i.1 + (d + 1), hd⟩ : Fin N) = ⟨i.1 + d + 1, hd⟩ := Fin.ext (by simp; omega)
      have := ih (by omega)
      rw [heq]
      omega
  have hij' : i.1 ≤ j.1 := hij
  have hj_lt : j.1 < N := j.isLt
  have hj_eq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin N) = j := Fin.ext (by simp; omega)
  have h := hstep (j.1 - i.1) (by omega)
  rwa [hj_eq] at h

private lemma strictMono_fin_le_add {N M : ℕ} (g : Fin N → Fin M) (hg : StrictMono g)
    (i : Fin N) : i.1 ≤ (g i).1 ∧ (g i).1 + (N - 1 - i.1) ≤ M - 1 := by
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have h1 := strictMono_fin_add_le g hg (Fin.zero_le i)
  have h2 := strictMono_fin_add_le g hg (Fin.le_last i)
  have htop_lt : (g (Fin.last _)).1 < M := (g _).isLt
  simp only [Fin.val_zero, tsub_zero, Fin.val_last] at h1 h2
  omega

private lemma weakOrderCount_fin_succ (N m : ℕ) :
    weakOrderCount (Fin N) (m + 1) = Nat.choose (m + N) N := by
  classical
  rw [← strictOrderCount_fin N (m + N),
    ← weakOrderCount_eq_card_filter (P := Fin N) _,
    ← strictOrderCount_eq_card_filter (P := Fin N) _]
  refine Finset.card_bij
    (fun f _ i => ⟨(f i).1 + i.1, by omega⟩)
    (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => by
      have hf' := (Finset.mem_filter.mp hf).2
      have hle : f i ≤ f j := hf' (le_of_lt hij)
      simp only [Fin.lt_def] at hij ⊢
      have hle' : (f i).1 ≤ (f j).1 := hle
      omega⟩)
    (fun f₁ _ f₂ _ h => by
      ext i
      have hi := congrFun h i
      simp only [Fin.ext_iff] at hi ⊢
      omega)
    (fun g hg => by
      have hg' := (Finset.mem_filter.mp hg).2
      refine ⟨fun i => ⟨(g i).1 - i.1, by
        have hb := strictMono_fin_le_add g hg' i
        omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => by
        have hstep := strictMono_fin_add_le g hg' hij
        have hij' : i.1 ≤ j.1 := hij
        have hi1 := (strictMono_fin_le_add g hg' i).1
        have hj1 := (strictMono_fin_le_add g hg' j).1
        simp only [Fin.le_def]
        omega⟩, ?_⟩
      ext i
      have hi1 := (strictMono_fin_le_add g hg' i).1
      dsimp only
      omega)

private lemma weakOrderCount_fin_zero (N : ℕ) :
    weakOrderCount (Fin N) 0 = if N = 0 then 1 else 0 := by
  classical
  rw [← weakOrderCount_eq_card_filter (P := Fin N) _]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : Finset.univ.filter (fun f : Fin 0 → Fin 0 => Monotone f) = {finZeroElim} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.monotone _⟩
    rw [h1, Finset.card_singleton]
    simp
  · simp only [Nat.ne_of_gt hN, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _
    exact Fin.elim0 (f ⟨0, hN⟩)

private noncomputable def totalOrderPoly (N : ℕ) : ℚ[X] :=
  Polynomial.C ((Nat.factorial N : ℚ)⁻¹) * ∏ i ∈ Finset.range N, (Polynomial.X + Polynomial.C (i : ℚ))

private lemma totalOrderPoly_eval_nat (N m : ℕ) :
    (totalOrderPoly N).eval (m : ℚ) = (weakOrderCount (Fin N) m : ℚ) := by
  unfold totalOrderPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_X]
  rcases m with _ | m
  · rw [weakOrderCount_fin_zero]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · simp only [Nat.ne_of_gt hN, ↓reduceIte, Nat.cast_zero]
      have h0 : (∏ i ∈ Finset.range N, ((0 : ℚ) + (i : ℚ))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_range.mpr hN) ?_
        simp
      rw [h0, mul_zero]
  · rw [weakOrderCount_fin_succ]
    have hprod : (∏ i ∈ Finset.range N, (((m + 1 : ℕ) : ℚ) + (i : ℚ))) =
        ((Nat.factorial N * Nat.choose (m + 1 + N - 1) N : ℕ) : ℚ) := by
      have hnat : (∏ i ∈ Finset.range N, (m + 1 + i)) =
          Nat.factorial N * Nat.choose (m + 1 + N - 1) N := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
          ← Finset.prod_range_reflect (fun i => m + 1 + i) N]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi' : i < N := Finset.mem_range.mp hi
        omega
      have hcast : ((∏ i ∈ Finset.range N, (m + 1 + i) : ℕ) : ℚ) =
          ∏ i ∈ Finset.range N, (((m + 1 : ℕ) : ℚ) + (i : ℚ)) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [← hcast, hnat]
    rw [hprod]
    have hfac : (Nat.factorial N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    simp only [Nat.cast_mul, show m + 1 + N - 1 = m + N by omega]
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

private lemma totalOrderPoly_eval_neg_nat (N m : ℕ) :
    (totalOrderPoly N).eval (-(m : ℚ)) = (-1 : ℚ) ^ N * (strictOrderCount (Fin N) m : ℚ) := by
  unfold totalOrderPoly
  rw [strictOrderCount_fin]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_X]
  have hprod : (∏ i ∈ Finset.range N, (-(m : ℚ) + (i : ℚ))) =
      (-1 : ℚ) ^ N * ∏ i ∈ Finset.range N, ((m : ℚ) - (i : ℚ)) := by
    calc (∏ i ∈ Finset.range N, (-(m : ℚ) + (i : ℚ)))
        = ∏ i ∈ Finset.range N, (-1 : ℚ) * ((m : ℚ) - (i : ℚ)) := by
            refine Finset.prod_congr rfl fun i _ => by ring
      _ = (-1 : ℚ) ^ N * ∏ i ∈ Finset.range N, ((m : ℚ) - (i : ℚ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod]
  have hdesc : (∏ i ∈ Finset.range N, ((m : ℚ) - (i : ℚ))) =
      ((Nat.factorial N * Nat.choose m N : ℕ) : ℚ) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    by_cases hNm : N ≤ m
    · rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i < N := Finset.mem_range.mp hi
      rw [Nat.cast_sub (by omega)]
    · have hmN : m < N := by omega
      have h0_nat : (∏ i ∈ Finset.range N, (m - i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hmN) (by simp)
      have h0_rat : (∏ i ∈ Finset.range N, ((m : ℚ) - (i : ℚ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hmN) (by simp)
      rw [h0_nat, h0_rat, Nat.cast_zero]
  rw [hdesc, Nat.cast_mul]
  have hfac : (Nat.factorial N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  field_simp

private lemma weakOrderCount_split {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (u v : P) (huv : ¬ u ≤ v) (hvu : ¬ v ≤ u) (m : ℕ) :
    weakOrderCount P m + @weakOrderCount (quotType v) _ (quotOrder u v huv hvu) m =
      @weakOrderCount P _ (extOrder u v huv hvu) m +
        @weakOrderCount P _ (extOrder v u hvu huv) m := by
  classical
  let S := Finset.univ.filter fun f : P → Fin m => Monotone f
  let S₁ := Finset.univ.filter fun f : P → Fin m =>
    @Monotone P (Fin m) (extOrder u v huv hvu).toPreorder _ f
  let S₂ := Finset.univ.filter fun f : P → Fin m =>
    @Monotone P (Fin m) (extOrder v u hvu huv).toPreorder _ f
  have hunion : S₁ ∪ S₂ = S := by
    ext f
    simp only [S₁, S₂, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      monotone_extOrder_iff]
    constructor
    · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
    · intro hf
      rcases le_total (f u) (f v) with h | h
      · exact Or.inl ⟨hf, h⟩
      · exact Or.inr ⟨hf, h⟩
  have hinter : (S₁ ∩ S₂).card =
      @weakOrderCount (quotType v) _ (quotOrder u v huv hvu) m := by
    rw [← @weakOrderCount_eq_card_filter (quotType v) _ (quotOrder u v huv hvu) m _ _]
    refine (Finset.card_bij
      (t := S₁ ∩ S₂)
      (fun g _ x => if hx : x = v then g ⟨u, fun h => huv (h ▸ le_refl v)⟩ else g ⟨x, hx⟩)
      (fun g hg => by
        simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          monotone_extOrder_iff]
        have hg' := (monotone_quotOrder_iff huv hvu g).mp (Finset.mem_filter.mp hg).2
        have huv_ne : u ≠ v := fun h => huv (h ▸ le_refl v)
        refine ⟨⟨hg', by simp [huv_ne]⟩, ⟨hg', by simp [huv_ne]⟩⟩)
      (fun g₁ _ g₂ _ h => by
        ext x
        have hx := congrFun h x.1
        simp only [x.2, ↓reduceDIte] at hx
        exact congrArg Fin.val hx)
      (fun f hf => by
        simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          monotone_extOrder_iff] at hf
        have hfeq : f u = f v := le_antisymm hf.1.2 hf.2.2
        refine ⟨fun x => f x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (monotone_quotOrder_iff huv hvu (fun x => f x.1)).mpr ?_⟩, ?_⟩
        · have heq : (fun x : P => if hx : x = v then f u else f x) = f := by
            ext x
            by_cases hxv : x = v <;> simp [hxv, hfeq]
          rw [heq]
          exact hf.1.1
        · ext x
          by_cases hxv : x = v <;> simp [hxv, hfeq])).symm
  have hcard := Finset.card_union_add_card_inter S₁ S₂
  rw [hunion, hinter] at hcard
  have hS : S.card = weakOrderCount P m := by
    exact weakOrderCount_eq_card_filter (P := P) _
  have hS1 : S₁.card = @weakOrderCount P _ (extOrder u v huv hvu) m := by
    exact @weakOrderCount_eq_card_filter P _ (extOrder u v huv hvu) m _ _
  have hS2 : S₂.card = @weakOrderCount P _ (extOrder v u hvu huv) m := by
    exact @weakOrderCount_eq_card_filter P _ (extOrder v u hvu huv) m _ _
  rw [← hS, ← hS1, ← hS2]
  exact hcard

private lemma strictOrderCount_split {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (u v : P) (huv : ¬ u ≤ v) (hvu : ¬ v ≤ u) (m : ℕ) :
    strictOrderCount P m =
      @strictOrderCount P _ (extOrder u v huv hvu) m +
        @strictOrderCount P _ (extOrder v u hvu huv) m +
        @strictOrderCount (quotType v) _ (quotOrder u v huv hvu) m := by
  classical
  let S := Finset.univ.filter fun f : P → Fin m => StrictMono f
  let S₁ := Finset.univ.filter fun f : P → Fin m =>
    @StrictMono P (Fin m) (extOrder u v huv hvu).toPreorder _ f
  let S₂ := Finset.univ.filter fun f : P → Fin m =>
    @StrictMono P (Fin m) (extOrder v u hvu huv).toPreorder _ f
  let S₀ := S.filter fun f => f u = f v
  have hS₁_eq : S₁ = S.filter fun f => f u < f v := by
    ext f; simp [S₁, S, strictMono_extOrder_iff]
  have hS₂_eq : S₂ = S.filter fun f => f v < f u := by
    ext f; simp [S₂, S, strictMono_extOrder_iff]
  have hunion : S = (S₁ ∪ S₂) ∪ S₀ := by
    ext f
    simp only [hS₁_eq, hS₂_eq, S₀, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hf
      rcases lt_trichotomy (f u) (f v) with h | h | h
      · exact Or.inl (Or.inl ⟨hf, h⟩)
      · exact Or.inr ⟨hf, h⟩
      · exact Or.inl (Or.inr ⟨hf, h⟩)
    · rintro ((⟨hf, _⟩ | ⟨hf, _⟩) | ⟨hf, _⟩) <;> exact hf
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    rw [hS₁_eq, Finset.mem_filter] at h1
    rw [hS₂_eq, Finset.mem_filter] at h2
    exact lt_asymm h1.2 h2.2
  have hdisj120 : Disjoint (S₁ ∪ S₂) S₀ := by
    rw [Finset.disjoint_left]
    intro f h12 h0
    rw [Finset.mem_union] at h12
    rw [Finset.mem_filter] at h0
    rcases h12 with h1 | h2
    · rw [hS₁_eq, Finset.mem_filter] at h1
      exact ne_of_lt h1.2 h0.2
    · rw [hS₂_eq, Finset.mem_filter] at h2
      exact ne_of_gt h2.2 h0.2
  have hS₀_card : S₀.card = @strictOrderCount (quotType v) _ (quotOrder u v huv hvu) m := by
    rw [← @strictOrderCount_eq_card_filter (quotType v) _ (quotOrder u v huv hvu) m _ _]
    refine (Finset.card_bij
      (t := S₀)
      (fun g _ x => if hx : x = v then g ⟨u, fun h => huv (h ▸ le_refl v)⟩ else g ⟨x, hx⟩)
      (fun g hg => by
        simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and]
        have hg' := (strictMono_quotOrder_iff huv hvu g).mp (Finset.mem_filter.mp hg).2
        have huv_ne : u ≠ v := fun h => huv (h ▸ le_refl v)
        exact ⟨hg', by simp [huv_ne]⟩)
      (fun g₁ _ g₂ _ h => by
        ext x
        have hx := congrFun h x.1
        simp only [x.2, ↓reduceDIte] at hx
        exact congrArg Fin.val hx)
      (fun f hf => by
        simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        refine ⟨fun x => f x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (strictMono_quotOrder_iff huv hvu (fun x => f x.1)).mpr ?_⟩, ?_⟩
        · have heq : (fun x : P => if hx : x = v then f u else f x) = f := by
            ext x
            by_cases hxv : x = v <;> simp [hxv, hf.2]
          rw [heq]
          exact hf.1
        · ext x
          by_cases hxv : x = v <;> simp [hxv, hf.2])).symm
  have hres : S.card = S₁.card + S₂.card + @strictOrderCount (quotType v) _ (quotOrder u v huv hvu) m := by
    rw [hunion, Finset.card_union_of_disjoint hdisj120, Finset.card_union_of_disjoint hdisj12, hS₀_card]
  have hS : S.card = strictOrderCount P m := by
    exact strictOrderCount_eq_card_filter (P := P) _
  have hS1 : S₁.card = @strictOrderCount P _ (extOrder u v huv hvu) m := by
    exact @strictOrderCount_eq_card_filter P _ (extOrder u v huv hvu) m _ _
  have hS2 : S₂.card = @strictOrderCount P _ (extOrder v u hvu huv) m := by
    exact @strictOrderCount_eq_card_filter P _ (extOrder v u hvu huv) m _ _
  rw [← hS, ← hS1, ← hS2]
  exact hres

private lemma exists_orderPoly_aux :
    ∀ (k : ℕ) (P : Type*) [Fintype P] [PartialOrder P],
      posetMeasure P = k →
      ∃ p : ℚ[X],
        (∀ m : ℕ, p.eval (m : ℚ) = (weakOrderCount P m : ℚ)) ∧
        (∀ m : ℕ, p.eval (-(m : ℚ)) = (-1 : ℚ) ^ Fintype.card P * (strictOrderCount P m : ℚ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro P _ _ hk
    classical
    by_cases htot : ∀ x y : P, x ≤ y ∨ y ≤ x
    · let _ : LinearOrder P :=
        { toPartialOrder := inferInstance
          le_total := htot
          toDecidableLE := Classical.decRel _ }
      let e0 : P ≃o ↥(Finset.univ : Finset P) :=
        ⟨⟨fun x => ⟨x, Finset.mem_univ x⟩, fun x => x.1, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
      let e : P ≃o Fin (Fintype.card P) :=
        e0.trans (Finset.orderIsoOfFin Finset.univ rfl).symm
      refine ⟨totalOrderPoly (Fintype.card P), fun m => ?_, fun m => ?_⟩
      · rw [totalOrderPoly_eval_nat, weakOrderCount_congr e m]
      · rw [totalOrderPoly_eval_neg_nat, strictOrderCount_congr e m]
    · push Not at htot
      obtain ⟨u, v, huv, hvu⟩ := htot
      have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨u⟩
      have hm1 : @posetMeasure P _ (extOrder u v huv hvu) < k := by
        rw [← hk]
        unfold posetMeasure
        exact Nat.add_lt_add_left (incompCount_extOrder_lt u v huv hvu) _
      have hm2 : @posetMeasure P _ (extOrder v u hvu huv) < k := by
        rw [← hk]
        unfold posetMeasure
        exact Nat.add_lt_add_left (incompCount_extOrder_lt v u hvu huv) _
      have hm0 : @posetMeasure (quotType v) _ (quotOrder u v huv hvu) < k := by
        rw [← hk]
        unfold posetMeasure
        rw [card_quotType]
        have hic := @incompCount_le_card_sq (quotType v) _ (quotOrder u v huv hvu)
        rw [card_quotType] at hic
        set N := Fintype.card P
        have hN : 1 ≤ N := hpos
        have hle1 : (N - 1) * ((N - 1) * (N - 1) + 1) +
            @incompCount (quotType v) _ (quotOrder u v huv hvu) ≤
            (N - 1) * ((N - 1) * (N - 1) + 1) + (N - 1) * (N - 1) :=
          Nat.add_le_add_left hic _
        have hlt2 : (N - 1) * ((N - 1) * (N - 1) + 1) + (N - 1) * (N - 1) <
            N * (N * N + 1) := by
          cases hN_eq : Fintype.card P with
          | zero => omega
          | succ m =>
            simp only [N, hN_eq, Nat.add_sub_cancel]
            nlinarith
        exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hlt2 (Nat.le_add_right _ _))
      obtain ⟨p₁, hp₁_w, hp₁_s⟩ :=
        @ih (@posetMeasure P _ (extOrder u v huv hvu)) hm1 P _ (extOrder u v huv hvu) rfl
      obtain ⟨p₂, hp₂_w, hp₂_s⟩ :=
        @ih (@posetMeasure P _ (extOrder v u hvu huv)) hm2 P _ (extOrder v u hvu huv) rfl
      obtain ⟨p₀, hp₀_w, hp₀_s⟩ :=
        @ih (@posetMeasure (quotType v) _ (quotOrder u v huv hvu)) hm0
          (quotType v) _ (quotOrder u v huv hvu) rfl
      refine ⟨p₁ + p₂ - p₀, fun m => ?_, fun m => ?_⟩
      · simp only [Polynomial.eval_sub, Polynomial.eval_add, hp₁_w, hp₂_w, hp₀_w]
        have hsplit := weakOrderCount_split u v huv hvu m
        have hcast : ((weakOrderCount P m +
            @weakOrderCount (quotType v) _ (quotOrder u v huv hvu) m : ℕ) : ℚ) =
            ((@weakOrderCount P _ (extOrder u v huv hvu) m +
            @weakOrderCount P _ (extOrder v u hvu huv) m : ℕ) : ℚ) := by
          exact_mod_cast hsplit
        push_cast at hcast
        linarith
      · simp only [Polynomial.eval_sub, Polynomial.eval_add, hp₁_s, hp₂_s, hp₀_s]
        have hsplit := strictOrderCount_split u v huv hvu m
        have hcast : (strictOrderCount P m : ℚ) =
            (@strictOrderCount P _ (extOrder u v huv hvu) m : ℚ) +
            (@strictOrderCount P _ (extOrder v u hvu huv) m : ℚ) +
            (@strictOrderCount (quotType v) _ (quotOrder u v huv hvu) m : ℚ) := by
          exact_mod_cast hsplit
        rw [card_quotType]
        have hpow : (-1 : ℚ) ^ (Fintype.card P - 1) = -((-1 : ℚ) ^ Fintype.card P) := by
          obtain ⟨N, hN⟩ : ∃ N, Fintype.card P = N + 1 := ⟨Fintype.card P - 1, by omega⟩
          rw [hN, Nat.add_sub_cancel, pow_succ]
          ring
        rw [hpow, hcast]
        ring

public section

/-- The **order polynomial** `Ω(P, X) ∈ ℚ[X]` of a finite poset `P`, satisfying
`(orderPoly P).eval (m : ℚ) = (weakOrderCount P m : ℚ)` for all `m : ℕ`. -/
noncomputable def orderPoly (P : Type*) [Fintype P] [PartialOrder P] : ℚ[X] :=
  (exists_orderPoly_aux (posetMeasure P) P rfl).choose

/-- Evaluation of `orderPoly P` at any natural number `m : ℕ` equals `weakOrderCount P m`. -/
theorem orderPoly_eval (P : Type*) [Fintype P] [PartialOrder P] (m : ℕ) :
    (orderPoly P).eval (m : ℚ) = (weakOrderCount P m : ℚ) :=
  (exists_orderPoly_aux (posetMeasure P) P rfl).choose_spec.1 m

/-- **Stanley's reciprocity theorem**:
for any finite poset `P` and `m : ℕ`,
`Ω(P, -m) = (-1) ^ |P| * Ω°(P, m)`. -/
theorem stanley_reciprocity (P : Type*) [Fintype P] [PartialOrder P] (m : ℕ) :
    (orderPoly P).eval (-(m : ℚ)) =
      (-1 : ℚ) ^ Fintype.card P * (strictOrderCount P m : ℚ) :=
  (exists_orderPoly_aux (posetMeasure P) P rfl).choose_spec.2 m

/-- Uniqueness of the order polynomial: any polynomial `q : ℚ[X]` evaluating to
`weakOrderCount P m` at all `m : ℕ` equals `orderPoly P`. -/
theorem orderPoly_unique (P : Type*) [Fintype P] [PartialOrder P] (q : ℚ[X])
    (hq : ∀ m : ℕ, q.eval (m : ℚ) = (weakOrderCount P m : ℚ)) :
    q = orderPoly P := by
  by_contra hne
  have hdiff : q - orderPoly P ≠ 0 := sub_ne_zero.mpr hne
  have hroots : ∀ m : ℕ, (m : ℚ) ∈ (q - orderPoly P).roots := by
    intro m
    rw [Polynomial.mem_roots hdiff, Polynomial.IsRoot, Polynomial.eval_sub, hq m, orderPoly_eval,
      sub_self]
  let N := (q - orderPoly P).roots.card + 1
  have hsub : (Finset.range N).image (Nat.cast : ℕ → ℚ) ⊆ (q - orderPoly P).roots.toFinset := by
    intro x hx
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr (hroots m)
  have hcard : N ≤ (q - orderPoly P).roots.card := by
    calc N = (Finset.range N).card := (Finset.card_range N).symm
      _ = ((Finset.range N).image (Nat.cast : ℕ → ℚ)).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ (q - orderPoly P).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (q - orderPoly P).roots.card := Multiset.toFinset_card_le _
  omega

end

end StanleyReciprocity
