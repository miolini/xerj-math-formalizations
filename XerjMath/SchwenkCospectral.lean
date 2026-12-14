module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Card

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Schwenk's Theorem (Cospectral Limb Exchange)

This file formalizes **Schwenk's theorem** (`Q12524`) on cospectral trees and graphs:

1. `SchwenkCospectral.delVertex` and `SchwenkCospectral.coalesce`: vertex deletion `G - u` and
   vertex coalescence `G · H` (identifying `u ∈ V(G)` with `v ∈ V(H)`).
2. `SchwenkCospectral.charPoly_coalesce`: Schwenk's coalescence formula for the characteristic
   polynomial `charPoly G = (G.adjMatrix ℤ).charpoly`:
   `charPoly (coalesce G u H v) = charPoly G * charPoly (delVertex H v) + charPoly (delVertex G u) * charPoly H - X * charPoly (delVertex G u) * charPoly (delVertex H v)`.
3. `SchwenkCospectral.schwenk_limb_exchange`: replacing a rooted limb `(H₁, v₁)` by a cospectral
   limb `(H₂, v₂)` with cospectral deletions `(H₁ - v₁, H₂ - v₂)` preserves `charPoly`.
4. `SchwenkCospectral.cospectral_nonisomorphic_trees_8`: explicit pair of non-isomorphic
   cospectral trees on `8` vertices (`K_{1,4}` coalesced with `P₄` vs. the double-star `S(3,3)`),
   whose cospectrality is proved directly from `charPoly_coalesce`.
-/

public section

namespace SchwenkCospectral

open SimpleGraph Matrix Polynomial

/-- Integer adjacency matrix of a finite simple graph. -/
noncomputable def adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℤ :=
  G.adjMatrix ℤ

/-- Characteristic polynomial of a finite simple graph (of its integer adjacency matrix). -/
noncomputable def charPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Polynomial ℤ :=
  (adjMatrix G).charpoly

/-- Vertex-deleted subgraph `G - u`. -/
def delVertex {V : Type*} (G : SimpleGraph V) (u : V) :
    SimpleGraph {x : V // x ≠ u} where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩

instance delVertexDecidableRel {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    DecidableRel (delVertex G u).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1))

/-- Vertex type of the coalescence of `G` (at `u`) and `H` (at `v`):
`none` represents the glued vertex `u ∼ v`, `some (inl x)` represents `x ∈ V \ {u}`,
and `some (inr y)` represents `y ∈ W \ {v}`. -/
abbrev CoalesceVertex (V W : Type*) (u : V) (v : W) : Type _ :=
  Option ({x : V // x ≠ u} ⊕ {y : W // y ≠ v})

instance coalesceVertexDecidableEq {V W : Type*} [DecidableEq V] [DecidableEq W] (u : V) (v : W) :
    DecidableEq (CoalesceVertex V W u v) :=
  inferInstanceAs (DecidableEq (Option ({x : V // x ≠ u} ⊕ {y : W // y ≠ v})))

instance coalesceVertexFintype {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (u : V) (v : W) : Fintype (CoalesceVertex V W u v) :=
  inferInstanceAs (Fintype (Option ({x : V // x ≠ u} ⊕ {y : W // y ≠ v})))

/-- Coalescence (vertex gluing) of `G` at `u` and `H` at `v`. -/
def coalesce {V W : Type*} (G : SimpleGraph V) (u : V) (H : SimpleGraph W) (v : W) :
    SimpleGraph (CoalesceVertex V W u v) where
  Adj a b := match a, b with
    | none, none => False
    | none, some (Sum.inl x) => G.Adj u x.1
    | none, some (Sum.inr y) => H.Adj v y.1
    | some (Sum.inl x), none => G.Adj x.1 u
    | some (Sum.inr y), none => H.Adj y.1 v
    | some (Sum.inl x₁), some (Sum.inl x₂) => G.Adj x₁.1 x₂.1
    | some (Sum.inr y₁), some (Sum.inr y₂) => H.Adj y₁.1 y₂.1
    | some (Sum.inl _), some (Sum.inr _) => False
    | some (Sum.inr _), some (Sum.inl _) => False
  symm := by
    refine ⟨fun a b h => ?_⟩
    cases a with
    | none =>
      cases b with
      | none => exact h
      | some b => cases b <;> exact h.symm
    | some a =>
      cases a with
      | inl x =>
        cases b with
        | none => exact h.symm
        | some b => cases b with
          | inl x' => exact h.symm
          | inr _ => exact h
      | inr y =>
        cases b with
        | none => exact h.symm
        | some b => cases b with
          | inl _ => exact h
          | inr y' => exact h.symm
  loopless := by
    refine ⟨fun a h => ?_⟩
    cases a with
    | none => exact h
    | some a => cases a with
      | inl x => exact G.loopless.irrefl x.1 h
      | inr y => exact H.loopless.irrefl y.1 h

instance coalesceDecidableRel {V W : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) :
    DecidableRel (coalesce G u H v).Adj := by
  intro a b
  cases a with
  | none =>
    cases b with
    | none => exact inferInstanceAs (Decidable False)
    | some b => cases b with
      | inl x => exact inferInstanceAs (Decidable (G.Adj u x.1))
      | inr y => exact inferInstanceAs (Decidable (H.Adj v y.1))
  | some a =>
    cases a with
    | inl x =>
      cases b with
      | none => exact inferInstanceAs (Decidable (G.Adj x.1 u))
      | some b => cases b with
        | inl x' => exact inferInstanceAs (Decidable (G.Adj x.1 x'.1))
        | inr _ => exact inferInstanceAs (Decidable False)
    | inr y =>
      cases b with
      | none => exact inferInstanceAs (Decidable (H.Adj y.1 v))
      | some b => cases b with
        | inl _ => exact inferInstanceAs (Decidable False)
        | inr y' => exact inferInstanceAs (Decidable (H.Adj y.1 y'.1))

section CharpolyCoalesce

/-- Equivalence `V ≃ Option {x : V // x ≠ u}` sending `u` to `none`. -/
private def equivOptionSubtype {V : Type*} [DecidableEq V] (u : V) :
    V ≃ Option {x : V // x ≠ u} where
  toFun x := if h : x = u then none else some ⟨x, h⟩
  invFun
    | none => u
    | some x => x.1
  left_inv x := by
    by_cases h : x = u
    · simp [h]
    · simp [h]
  right_inv y := by
    cases y with
    | none => simp
    | some x => simp [x.2]

private def optionSumToSumOption {α β : Type*} :
    Option (α ⊕ β) ≃ Option α ⊕ β where
  toFun
    | none => Sum.inl none
    | some (Sum.inl a) => Sum.inl (some a)
    | some (Sum.inr b) => Sum.inr b
  invFun
    | Sum.inl none => none
    | Sum.inl (some a) => some (Sum.inl a)
    | Sum.inr b => some (Sum.inr b)
  left_inv x := by
    cases x with
    | none => rfl
    | some x => cases x <;> rfl
  right_inv x := by
    cases x with
    | inl x => cases x <;> rfl
    | inr _ => rfl

private def optionSumToSumOptionRight {α β : Type*} :
    Option (α ⊕ β) ≃ α ⊕ Option β where
  toFun
    | none => Sum.inr none
    | some (Sum.inl a) => Sum.inl a
    | some (Sum.inr b) => Sum.inr (some b)
  invFun
    | Sum.inr none => none
    | Sum.inl a => some (Sum.inl a)
    | Sum.inr (some b) => some (Sum.inr b)
  left_inv x := by
    cases x with
    | none => rfl
    | some x => cases x <;> rfl
  right_inv x := by
    cases x with
    | inl _ => rfl
    | inr x => cases x <;> rfl

private def optionToUnitSum {γ : Type*} :
    Option γ ≃ Unit ⊕ γ where
  toFun
    | none => Sum.inl ()
    | some c => Sum.inr c
  invFun
    | Sum.inl () => none
    | Sum.inr c => some c
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x with | inl u => cases u; rfl | inr _ => rfl

/-- Splitting the determinant of a matrix on `Option α` along row `none`:
`det M = M none none * det (M.submatrix some some) + det (M.updateRow none (fun j => if j = none then 0 else M none j))`. -/
private lemma det_option_split_diag {α : Type*} [Fintype α] [DecidableEq α]
    {R : Type*} [CommRing R] (M : Matrix (Option α) (Option α) R) :
    M.det = M none none * (M.submatrix some some).det +
      (M.updateRow none (fun j => if j = none then 0 else M none j)).det := by
  let r0 : Option α → R := fun j => if j = none then M none none else 0
  let r1 : Option α → R := fun j => if j = none then 0 else M none j
  have hr : M none = r0 + r1 := by
    ext j
    cases j <;> simp [r0, r1]
  have hM : M = M.updateRow none (r0 + r1) := by
    ext i j
    by_cases hi : i = none
    · subst hi; simp [Matrix.updateRow_self, hr]
    · simp [Matrix.updateRow_ne hi]
  calc
    M.det = (M.updateRow none (r0 + r1)).det := by conv_lhs => rw [hM]
    _ = (M.updateRow none r0).det + (M.updateRow none r1).det :=
      Matrix.det_updateRow_add M none r0 r1
    _ = M none none * (M.submatrix some some).det + (M.updateRow none r1).det := by
      congr 1
      rw [← Matrix.det_reindex_self optionToUnitSum (M.updateRow none r0)]
      have hblk : Matrix.reindex optionToUnitSum optionToUnitSum (M.updateRow none r0) =
          Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => M none none) 0
            (Matrix.of fun (i : α) (_ : Unit) => M (some i) none)
            (M.submatrix some some) := by
        ext i j
        cases i with
        | inl u =>
          cases u
          cases j with
          | inl v => cases v; simp [optionToUnitSum, r0]
          | inr a => simp [optionToUnitSum, r0]
        | inr a =>
          cases j with
          | inl v => cases v; simp [optionToUnitSum]
          | inr b => simp [optionToUnitSum]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂]
      simp [Matrix.det_unique]

/-- Block-diagonal reduction for `coalesce`: the determinant of `charmatrix (adjMatrix (coalesce G u H v))`
splits into `X * charPoly (G - u) * charPoly (H - v)` plus the two off-diagonal row contributions. -/
theorem charPoly_coalesce {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) :
    charPoly (coalesce G u H v) =
      charPoly G * charPoly (delVertex H v) +
      charPoly (delVertex G u) * charPoly H -
      Polynomial.X * charPoly (delVertex G u) * charPoly (delVertex H v) := by
  let α := {x : V // x ≠ u}
  let β := {y : W // y ≠ v}
  let MG : Matrix (Option α) (Option α) (Polynomial ℤ) :=
    (Matrix.reindex (equivOptionSubtype u) (equivOptionSubtype u) (adjMatrix G)).charmatrix
  let MH : Matrix (Option β) (Option β) (Polynomial ℤ) :=
    (Matrix.reindex (equivOptionSubtype v) (equivOptionSubtype v) (adjMatrix H)).charmatrix
  let M : Matrix (Option (α ⊕ β)) (Option (α ⊕ β)) (Polynomial ℤ) :=
    (adjMatrix (coalesce G u H v)).charmatrix
  have hcharG : charPoly G = MG.det := by
    dsimp only [charPoly, MG]
    rw [← Matrix.charpoly_reindex (equivOptionSubtype u)]
    rfl
  have hcharH : charPoly H = MH.det := by
    dsimp only [charPoly, MH]
    rw [← Matrix.charpoly_reindex (equivOptionSubtype v)]
    rfl
  have hcharGu : charPoly (delVertex G u) = (MG.submatrix some some).det := by
    dsimp only [charPoly, adjMatrix, delVertex]
    rw [Matrix.charpoly]
    congr 1
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;>
      simp [MG, adjMatrix, equivOptionSubtype, hij, Matrix.charmatrix, SimpleGraph.adjMatrix,
        SimpleGraph.irrefl]
    · by_cases hadj : G.Adj i.1 j.1 <;> simp [hadj]
  have hcharHv : charPoly (delVertex H v) = (MH.submatrix some some).det := by
    dsimp only [charPoly, adjMatrix, delVertex]
    rw [Matrix.charpoly]
    congr 1
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;>
      simp [MH, adjMatrix, equivOptionSubtype, hij, Matrix.charmatrix, SimpleGraph.adjMatrix,
        SimpleGraph.irrefl]
    · by_cases hadj : H.Adj i.1 j.1 <;> simp [hadj]
  have hcharC : charPoly (coalesce G u H v) = M.det := rfl
  -- Decompose row `none` of `M` into `r0 + rα + rβ`.
  let r0 : Option (α ⊕ β) → Polynomial ℤ :=
    fun j => if j = none then M none none else 0
  let rα : Option (α ⊕ β) → Polynomial ℤ :=
    fun j => match j with | some (Sum.inl a) => M none (some (Sum.inl a)) | _ => 0
  let rβ : Option (α ⊕ β) → Polynomial ℤ :=
    fun j => match j with | some (Sum.inr b) => M none (some (Sum.inr b)) | _ => 0
  have hr : M none = r0 + (rα + rβ) := by
    ext j
    cases j with
    | none => simp [r0, rα, rβ]
    | some j => cases j <;> simp [r0, rα, rβ]
  have hM : M = M.updateRow none (r0 + (rα + rβ)) := by
    ext i j
    by_cases hi : i = none
    · subst hi; simp [Matrix.updateRow_self, hr]
    · simp [Matrix.updateRow_ne hi]
  have hsplit : M.det =
      (M.updateRow none r0).det + (M.updateRow none rα).det + (M.updateRow none rβ).det := by
    calc
      M.det = (M.updateRow none (r0 + (rα + rβ))).det := by conv_lhs => rw [hM]
      _ = (M.updateRow none r0).det + (M.updateRow none (rα + rβ)).det :=
        Matrix.det_updateRow_add M none r0 (rα + rβ)
      _ = (M.updateRow none r0).det + (M.updateRow none rα).det + (M.updateRow none rβ).det := by
        rw [Matrix.det_updateRow_add M none rα rβ]; ring
  -- Term 1: `(M.updateRow none r0).det = Polynomial.X * charPoly (delVertex G u) * charPoly (delVertex H v)`
  have hterm0 : (M.updateRow none r0).det =
      Polynomial.X * (MG.submatrix some some).det * (MH.submatrix some some).det := by
    rw [← Matrix.det_reindex_self optionToUnitSum (M.updateRow none r0)]
    have hMnn : M none none = Polynomial.X := by
      simp [M, adjMatrix, Matrix.charmatrix, SimpleGraph.adjMatrix]
    have hblk1 : Matrix.reindex optionToUnitSum optionToUnitSum (M.updateRow none r0) =
        Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => Polynomial.X) 0
          (Matrix.of fun (i : α ⊕ β) (_ : Unit) => M (some i) none)
          (M.submatrix some some) := by
      ext i j
      cases i with
      | inl u =>
        cases u
        cases j with
        | inl v => cases v; simp [optionToUnitSum, r0, hMnn]
        | inr ab => cases ab <;> simp [optionToUnitSum, r0]
      | inr ab =>
        cases j with
        | inl v => cases v; simp [optionToUnitSum]
        | inr cd => simp [optionToUnitSum]
    rw [hblk1, Matrix.det_fromBlocks_zero₁₂]
    have hsub : M.submatrix some some =
        Matrix.fromBlocks (MG.submatrix some some) 0 0 (MH.submatrix some some) := by
      apply Matrix.ext
      intro i j
      cases i with
      | inl a =>
        cases j with
        | inl a' =>
          by_cases h : a = a' <;>
            simp [M, MG, adjMatrix, Matrix.charmatrix, SimpleGraph.adjMatrix, SimpleGraph.irrefl,
              equivOptionSubtype, coalesce, h]
          · by_cases hadj : G.Adj a.1 a'.1 <;> simp [hadj]
        | inr b' =>
          simp [M, adjMatrix, Matrix.charmatrix, SimpleGraph.adjMatrix, coalesce]
      | inr b =>
        cases j with
        | inl a' =>
          simp [M, adjMatrix, Matrix.charmatrix, SimpleGraph.adjMatrix, coalesce]
        | inr b' =>
          by_cases h : b = b' <;>
            simp [M, MH, adjMatrix, Matrix.charmatrix, SimpleGraph.adjMatrix, SimpleGraph.irrefl,
              equivOptionSubtype, coalesce, h]
          · by_cases hadj : H.Adj b.1 b'.1 <;> simp [hadj]
    rw [hsub, Matrix.det_fromBlocks_zero₁₂]
    simp [Matrix.det_unique, mul_assoc]
  -- Term 2: `(M.updateRow none rα).det = (MG.det - MG none none * (MG.submatrix some some).det) * (MH.submatrix some some).det`
  let MG0 := MG.updateRow none (fun j => if j = none then 0 else MG none j)
  have hMG_split : MG.det = Polynomial.X * (MG.submatrix some some).det + MG0.det := by
    have h := det_option_split_diag MG
    have hMGnn : MG none none = Polynomial.X := by
      simp [MG, adjMatrix, Matrix.charmatrix, SimpleGraph.adjMatrix, equivOptionSubtype]
    rwa [hMGnn] at h
  have htermα : (M.updateRow none rα).det = MG0.det * (MH.submatrix some some).det := by
    rw [← Matrix.det_reindex_self optionSumToSumOption (M.updateRow none rα)]
    have hblk2 : Matrix.reindex optionSumToSumOption optionSumToSumOption (M.updateRow none rα) =
        Matrix.fromBlocks MG0 0 (Matrix.of fun (i : β) (j : Option α) =>
          match j with
          | none => M (some (Sum.inr i)) none
          | some _ => 0) (MH.submatrix some some) := by
      apply Matrix.ext
      intro i j
      cases i with
      | inl a =>
        cases a with
        | none =>
          cases j with
          | inl b =>
            cases b with
            | none => simp [optionSumToSumOption, rα, MG0, M, adjMatrix, Matrix.charmatrix,
                SimpleGraph.adjMatrix, coalesce]
            | some a' =>
              simp [optionSumToSumOption, rα, MG0, M, MG, adjMatrix, Matrix.charmatrix,
                SimpleGraph.adjMatrix, equivOptionSubtype, coalesce]
              by_cases hadj : G.Adj u a'.1 <;> simp [hadj]
          | inr _ => simp [optionSumToSumOption, rα]
        | some a =>
          cases j with
          | inl b =>
            cases b with
            | none =>
              simp [optionSumToSumOption, MG0, M, MG, adjMatrix, Matrix.charmatrix,
                SimpleGraph.adjMatrix, equivOptionSubtype, coalesce]
              by_cases hadj : G.Adj a.1 u <;> simp [hadj]
            | some a' =>
              by_cases h : a = a' <;>
                simp [optionSumToSumOption, MG0, M, MG, adjMatrix, Matrix.charmatrix,
                  SimpleGraph.adjMatrix, SimpleGraph.irrefl, equivOptionSubtype, coalesce, h]
              · by_cases hadj : G.Adj a.1 a'.1 <;> simp [hadj]
          | inr _ =>
            simp [optionSumToSumOption, M, adjMatrix, Matrix.charmatrix, SimpleGraph.adjMatrix,
              coalesce]
      | inr b =>
        cases j with
        | inl a =>
          cases a with
          | none => simp [optionSumToSumOption]
          | some _ =>
            simp [optionSumToSumOption, M, adjMatrix, Matrix.charmatrix, SimpleGraph.adjMatrix,
              coalesce]
        | inr b' =>
          by_cases h : b = b' <;>
            simp [optionSumToSumOption, M, MH, adjMatrix, Matrix.charmatrix, SimpleGraph.adjMatrix,
              SimpleGraph.irrefl, equivOptionSubtype, coalesce, h]
          · by_cases hadj : H.Adj b.1 b'.1 <;> simp [hadj]
    rw [hblk2, Matrix.det_fromBlocks_zero₁₂]
  -- Term 3: `(M.updateRow none rβ).det = (MG.submatrix some some).det * MH0.det`
  let MH0 := MH.updateRow none (fun j => if j = none then 0 else MH none j)
  have hMH_split : MH.det = Polynomial.X * (MH.submatrix some some).det + MH0.det := by
    have h := det_option_split_diag MH
    have hMHnn : MH none none = Polynomial.X := by
      simp [MH, adjMatrix, Matrix.charmatrix, SimpleGraph.adjMatrix, equivOptionSubtype]
    rwa [hMHnn] at h
  have htermβ : (M.updateRow none rβ).det = (MG.submatrix some some).det * MH0.det := by
    rw [← Matrix.det_reindex_self optionSumToSumOptionRight (M.updateRow none rβ)]
    have hblk3 : Matrix.reindex optionSumToSumOptionRight optionSumToSumOptionRight (M.updateRow none rβ) =
        Matrix.fromBlocks (MG.submatrix some some) (Matrix.of fun (i : α) (j : Option β) =>
          match j with
          | none => M (some (Sum.inl i)) none
          | some _ => 0) 0 MH0 := by
      apply Matrix.ext
      intro i j
      cases i with
      | inl a =>
        cases j with
        | inl a' =>
          by_cases h : a = a' <;>
            simp [optionSumToSumOptionRight, M, MG, adjMatrix, Matrix.charmatrix,
              SimpleGraph.adjMatrix, SimpleGraph.irrefl, equivOptionSubtype, coalesce, h]
          · by_cases hadj : G.Adj a.1 a'.1 <;> simp [hadj]
        | inr b =>
          cases b with
          | none => simp [optionSumToSumOptionRight]
          | some _ =>
            simp [optionSumToSumOptionRight, M, adjMatrix, Matrix.charmatrix, SimpleGraph.adjMatrix,
              coalesce]
      | inr b =>
        cases b with
        | none =>
          cases j with
          | inl _ => simp [optionSumToSumOptionRight, rβ]
          | inr b' =>
            cases b' with
            | none => simp [optionSumToSumOptionRight, rβ, MH0, M, adjMatrix, Matrix.charmatrix,
                SimpleGraph.adjMatrix, coalesce]
            | some b' =>
              simp [optionSumToSumOptionRight, rβ, MH0, M, MH, adjMatrix, Matrix.charmatrix,
                SimpleGraph.adjMatrix, equivOptionSubtype, coalesce]
              by_cases hadj : H.Adj v b'.1 <;> simp [hadj]
        | some b =>
          cases j with
          | inl _ =>
            simp [optionSumToSumOptionRight, M, adjMatrix, Matrix.charmatrix, SimpleGraph.adjMatrix,
              coalesce]
          | inr b' =>
            cases b' with
            | none =>
              simp [optionSumToSumOptionRight, MH0, M, MH, adjMatrix, Matrix.charmatrix,
                SimpleGraph.adjMatrix, equivOptionSubtype, coalesce]
              by_cases hadj : H.Adj b.1 v <;> simp [hadj]
            | some b' =>
              by_cases h : b = b' <;>
                simp [optionSumToSumOptionRight, MH0, M, MH, adjMatrix, Matrix.charmatrix,
                  SimpleGraph.adjMatrix, SimpleGraph.irrefl, equivOptionSubtype, coalesce, h]
              · by_cases hadj : H.Adj b.1 b'.1 <;> simp [hadj]
    rw [hblk3, Matrix.det_fromBlocks_zero₂₁]
  rw [hcharC, hsplit, hterm0, htermα, htermβ, hcharG, hcharH, hcharGu, hcharHv]
  have hMG0 : MG0.det = MG.det - Polynomial.X * (MG.submatrix some some).det :=
    (eq_sub_of_add_eq' hMG_split.symm)
  have hMH0 : MH0.det = MH.det - Polynomial.X * (MH.submatrix some some).det :=
    (eq_sub_of_add_eq' hMH_split.symm)
  rw [hMG0, hMH0]
  ring

/-- **Schwenk's limb-exchange theorem**: if two rooted graphs `(H₁, v₁)` and `(H₂, v₂)` are
cospectral (`charPoly H₁ = charPoly H₂`) and their vertex deletions at the roots are also
cospectral (`charPoly (delVertex H₁ v₁) = charPoly (delVertex H₂ v₂)`), then coalescing
either limb onto any rooted graph `(G, u)` produces cospectral graphs. -/
theorem schwenk_limb_exchange
    {V W₁ W₂ : Type*} [Fintype V] [DecidableEq V] [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (H₁ : SimpleGraph W₁) [DecidableRel H₁.Adj] (v₁ : W₁)
    (H₂ : SimpleGraph W₂) [DecidableRel H₂.Adj] (v₂ : W₂)
    (hH : charPoly H₁ = charPoly H₂)
    (hHv : charPoly (delVertex H₁ v₁) = charPoly (delVertex H₂ v₂)) :
    charPoly (coalesce G u H₁ v₁) = charPoly (coalesce G u H₂ v₂) := by
  rw [charPoly_coalesce, charPoly_coalesce, hH, hHv]

end CharpolyCoalesce

section Explicit8VertexPair

/-- `K₁`: the 1-vertex tree on `Unit`. -/
abbrev K1 : SimpleGraph Unit := ⊥

/-- `K₂`: the 2-vertex tree on `Fin 2`. -/
abbrev K2 : SimpleGraph (Fin 2) := ⊤

/-- `P₃`: the 3-vertex path, constructed as `coalesce K2 1 K2 0`. -/
abbrev P3 := coalesce K2 1 K2 0

/-- `P₄`: the 4-vertex path, constructed as `coalesce P3 (some (Sum.inr ⟨1, by decide⟩)) K2 0`. -/
abbrev P4 := coalesce P3 (some (Sum.inr ⟨1, by decide⟩)) K2 0

/-- `S₃` (`K_{1,3}`): the 4-vertex star, constructed as `coalesce P3 none K2 0`. -/
abbrev S3 := coalesce P3 none K2 0

/-- `S₄` (`K_{1,4}`): the 5-vertex star, constructed as `coalesce S3 none K2 0`. -/
abbrev S4 := coalesce S3 none K2 0

/-- First 8-vertex tree `T₁`: `K_{1,4}` coalesced at its center with `P₄` at an endpoint. -/
abbrev T1 := coalesce S4 none P4 (some (Sum.inr ⟨1, by decide⟩))

instance : DecidableRel T1.Adj := coalesceDecidableRel S4 none P4 (some (Sum.inr ⟨1, by decide⟩))

/-- Second 8-vertex tree `T₂`: `K_{1,3}` coalesced at its center with `K_{1,4}` at a leaf. -/
abbrev T2 := coalesce S3 none S4 (some (Sum.inr ⟨1, by decide⟩))

private lemma card_delVertex {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    Fintype.card {x : V // x ≠ u} = Fintype.card V - 1 := by
  have h := Fintype.card_subtype_compl (fun x : V => x = u)
  simp [Fintype.card_unique] at h ⊢

private lemma card_coalesce {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (u : V) (v : W) :
    Fintype.card (CoalesceVertex V W u v) = Fintype.card V + Fintype.card W - 1 := by
  dsimp only [CoalesceVertex]
  rw [Fintype.card_option, Fintype.card_sum, card_delVertex u, card_delVertex v]
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have h2 : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- Vertex type of `P₃`. -/
abbrev V_P3 := CoalesceVertex (Fin 2) (Fin 2) 1 0

/-- Vertex type of `P₄`. -/
abbrev V_P4 := CoalesceVertex V_P3 (Fin 2) (some (Sum.inr ⟨1, by decide⟩)) 0

/-- Vertex type of `S₃`. -/
abbrev V_S3 := CoalesceVertex V_P3 (Fin 2) none 0

/-- Vertex type of `S₄`. -/
abbrev V_S4 := CoalesceVertex V_S3 (Fin 2) none 0

/-- Vertex type of `T₁`. -/
abbrev V_T1 := CoalesceVertex V_S4 V_P4 none (some (Sum.inr ⟨1, by decide⟩))

/-- Vertex type of `T₂`. -/
abbrev V_T2 := CoalesceVertex V_S3 V_S4 none (some (Sum.inr ⟨1, by decide⟩))

/-- `T₁` has `8` vertices. -/
theorem card_T1 : Fintype.card V_T1 = 8 := by
  repeat rw [card_coalesce]
  simp [Fintype.card_fin]

/-- `T₂` has `8` vertices. -/
theorem card_T2 : Fintype.card V_T2 = 8 := by
  repeat rw [card_coalesce]
  simp [Fintype.card_fin]

private lemma charPoly_K1 : charPoly K1 = Polynomial.X := by
  dsimp only [charPoly, adjMatrix, K1]
  rw [Matrix.charpoly]
  have h : (SimpleGraph.adjMatrix ℤ (⊥ : SimpleGraph Unit)).charmatrix =
      Matrix.of fun (_ _ : Unit) => Polynomial.X := by
    ext i j
    cases i; cases j
    simp [Matrix.charmatrix, SimpleGraph.adjMatrix]
  rw [h, Matrix.det_unique]
  simp

private lemma charPoly_K2 : charPoly K2 = Polynomial.X ^ 2 - 1 := by
  dsimp only [charPoly, adjMatrix, K2]
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.charmatrix, SimpleGraph.adjMatrix]
  ring

private lemma charPoly_del_K2 (u : Fin 2) : charPoly (delVertex K2 u) = Polynomial.X := by
  let e : {x : Fin 2 // x ≠ u} ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨if u = 0 then 1 else 0, by fin_cases u <;> decide⟩,
      fun ⟨x, hx⟩ => by fin_cases u <;> fin_cases x <;> [exact absurd rfl hx; rfl; rfl; exact absurd rfl hx],
      fun _ => rfl⟩
  dsimp only [charPoly, adjMatrix]
  rw [← Matrix.charpoly_reindex e]
  have h : (Matrix.reindex e e (SimpleGraph.adjMatrix ℤ (delVertex K2 u))) = adjMatrix K1 := by
    ext i j
    cases i; cases j
    simp [SimpleGraph.adjMatrix, K1, delVertex, K2, adjMatrix, e]
  rw [h]
  exact charPoly_K1

private lemma charPoly_P3 : charPoly P3 = Polynomial.X ^ 3 - 2 * Polynomial.X := by
  have hc := charPoly_coalesce K2 1 K2 0
  rw [hc, charPoly_K2, charPoly_del_K2 0, charPoly_del_K2 1]
  ring

private lemma charPoly_del_coalesce_K2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    charPoly (delVertex (coalesce G u K2 0) (some (Sum.inr ⟨1, by decide⟩))) = charPoly G := by
  let e : {x : CoalesceVertex V (Fin 2) u 0 // x ≠ some (Sum.inr ⟨1, by decide⟩)} ≃ V :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | none => u
        | some (Sum.inl a) => a.1
        | some (Sum.inr b) => False.elim (by
          apply hx
          rcases b with ⟨b, hb⟩
          fin_cases b
          · exact absurd rfl hb
          · rfl)
      invFun := fun y =>
        if h : y = u then ⟨none, by simp⟩ else ⟨some (Sum.inl ⟨y, h⟩), by simp⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with _ | ⟨a | b⟩
        · simp
        · simp [a.2]
        · exfalso; apply hx; rcases b with ⟨b, hb⟩; fin_cases b <;> [exact absurd rfl hb; rfl]
      right_inv := fun y => by
        by_cases h : y = u
        · dsimp only; rw [dite_eq_left_of_eq_true (eq_true h)]; exact h.symm
        · dsimp only; rw [dite_eq_right_of_eq_false (eq_false h)] }
  dsimp only [charPoly, adjMatrix]
  rw [← Matrix.charpoly_reindex e]
  have h : Matrix.reindex e e
      ((delVertex (coalesce G u K2 0) (some (Sum.inr ⟨1, by decide⟩))).adjMatrix ℤ) =
      G.adjMatrix ℤ := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
    by_cases hx : x = u <;> by_cases hy : y = u
    · subst hx hy; simp [e, delVertex, coalesce]
    · subst hx; simp [e, delVertex, coalesce, hy]
    · subst hy; simp [e, delVertex, coalesce, hx]
    · simp [e, delVertex, coalesce, hx, hy]
  rw [h]

private lemma charPoly_del_P3_right :
    charPoly (delVertex P3 (some (Sum.inr ⟨1, by decide⟩))) = Polynomial.X ^ 2 - 1 := by
  rw [charPoly_del_coalesce_K2, charPoly_K2]

private lemma charPoly_del_P3_center :
    charPoly (delVertex P3 none) = Polynomial.X ^ 2 := by
  dsimp only [charPoly, adjMatrix]
  rw [Matrix.charpoly]
  have hzero : ((delVertex P3 none).adjMatrix ℤ) = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rcases i with _ | ⟨a | b⟩ <;> rcases j with _ | ⟨a' | b'⟩ <;>
      simp [SimpleGraph.adjMatrix, delVertex, P3, coalesce, K2] at hi hj ⊢
    · fin_cases a; fin_cases a'; simp
    · fin_cases b; fin_cases b'; simp
  rw [hzero]
  simp [Matrix.charmatrix, Matrix.det_diagonal]

private lemma charPoly_P4 : charPoly P4 = Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
  have hc := charPoly_coalesce P3 (some (Sum.inr ⟨1, by decide⟩)) K2 0
  rw [hc, charPoly_P3, charPoly_del_P3_right, charPoly_K2, charPoly_del_K2]
  ring

private lemma charPoly_del_P4 :
    charPoly (delVertex P4 (some (Sum.inr ⟨1, by decide⟩))) = Polynomial.X ^ 3 - 2 * Polynomial.X := by
  rw [charPoly_del_coalesce_K2, charPoly_P3]

private lemma charPoly_S3 : charPoly S3 = Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 := by
  have hc := charPoly_coalesce P3 none K2 0
  have hdel : charPoly (delVertex P3 none) = Polynomial.X ^ 2 := by
    rw [charPoly_del_P3_center]
  rw [hc, charPoly_P3, hdel, charPoly_K2, charPoly_del_K2]
  ring

private lemma charPoly_del_S3_none : charPoly (delVertex S3 none) = Polynomial.X ^ 3 := by
  dsimp only [charPoly, adjMatrix]
  rw [Matrix.charpoly]
  have hzero : ((delVertex S3 none).adjMatrix ℤ) = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rcases i with _ | ⟨a | b⟩ <;> rcases j with _ | ⟨a' | b'⟩ <;>
      simp [SimpleGraph.adjMatrix, delVertex, S3, coalesce, P3, K2] at hi hj ⊢
    · rcases a with ⟨a, ha⟩; rcases a' with ⟨a', ha'⟩
      rcases a with _ | ⟨x | y⟩ <;> rcases a' with _ | ⟨x' | y'⟩ <;>
        simp at ha ha' ⊢
      · fin_cases x; fin_cases x'; simp
      · fin_cases y; fin_cases y'; simp
    · fin_cases b; fin_cases b'; simp
  rw [hzero]
  have hcard : Fintype.card {x : V_S3 // x ≠ none} = 3 := by
    rw [card_delVertex, card_coalesce, card_coalesce]
    simp [Fintype.card_fin]
  simp [Matrix.charmatrix, Matrix.det_diagonal, hcard]

private lemma charPoly_S4 : charPoly S4 = Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 := by
  have hc := charPoly_coalesce S3 none K2 0
  rw [hc, charPoly_S3, charPoly_del_S3_none, charPoly_K2, charPoly_del_K2]
  ring

private lemma charPoly_del_S4_none : charPoly (delVertex S4 none) = Polynomial.X ^ 4 := by
  dsimp only [charPoly, adjMatrix]
  rw [Matrix.charpoly]
  have hzero : ((delVertex S4 none).adjMatrix ℤ) = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rcases i with _ | ⟨a | b⟩ <;> rcases j with _ | ⟨a' | b'⟩ <;>
      simp [SimpleGraph.adjMatrix, delVertex, S4, coalesce, S3, P3, K2] at hi hj ⊢
    · rcases a with ⟨a, ha⟩; rcases a' with ⟨a', ha'⟩
      rcases a with _ | ⟨x | y⟩ <;> rcases a' with _ | ⟨x' | y'⟩ <;>
        simp at ha ha' ⊢
      · rcases x with ⟨x, hx⟩; rcases x' with ⟨x', hx'⟩
        rcases x with _ | ⟨p | q⟩ <;> rcases x' with _ | ⟨p' | q'⟩ <;>
          simp at hx hx' ⊢
        · fin_cases p; fin_cases p'; simp
        · fin_cases q; fin_cases q'; simp
      · fin_cases y; fin_cases y'; simp
    · fin_cases b; fin_cases b'; simp
  rw [hzero]
  have hcard : Fintype.card {x : V_S4 // x ≠ none} = 4 := by
    rw [card_delVertex, card_coalesce, card_coalesce, card_coalesce]
    simp [Fintype.card_fin]
  simp [Matrix.charmatrix, Matrix.det_diagonal, hcard]

private lemma charPoly_del_S4_leaf :
    charPoly (delVertex S4 (some (Sum.inr ⟨1, by decide⟩))) = Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 := by
  rw [charPoly_del_coalesce_K2, charPoly_S3]

/-- `T₁` and `T₂` are cospectral: both have characteristic polynomial `X^8 - 7 X^6 + 9 X^4`. -/
theorem charPoly_T1 :
    charPoly T1 = Polynomial.X ^ 8 - 7 * Polynomial.X ^ 6 + 9 * Polynomial.X ^ 4 := by
  have hc := charPoly_coalesce S4 none P4 (some (Sum.inr ⟨1, by decide⟩))
  rw [hc, charPoly_S4, charPoly_del_S4_none, charPoly_P4, charPoly_del_P4]
  ring

theorem charPoly_T2 :
    charPoly T2 = Polynomial.X ^ 8 - 7 * Polynomial.X ^ 6 + 9 * Polynomial.X ^ 4 := by
  have hc := charPoly_coalesce S3 none S4 (some (Sum.inr ⟨1, by decide⟩))
  rw [hc, charPoly_S3, charPoly_del_S3_none, charPoly_S4, charPoly_del_S4_leaf]
  ring

theorem charPoly_T1_eq_T2 : charPoly T1 = charPoly T2 := by
  rw [charPoly_T1, charPoly_T2]

/-- Coalescing two finite trees yields a tree. -/
theorem isTree_coalesce {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (u : V) (v : W)
    (hG : G.IsTree) (hH : H.IsTree) : (coalesce G u H v).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : (coalesce G u H v).Connected := by
    refine ⟨fun a b => ?_⟩
    have hnone : ∀ x : CoalesceVertex V W u v, (coalesce G u H v).Reachable none x := by
      intro x
      cases x with
      | none => exact Reachable.refl none
      | some x =>
        cases x with
        | inl x =>
          obtain ⟨w⟩ := hG.connected u x.1
          let f : V → CoalesceVertex V W u v :=
            fun y => if h : y = u then none else some (Sum.inl ⟨y, h⟩)
          have hf : ∀ {y₁ y₂ : V}, G.Adj y₁ y₂ →
              (coalesce G u H v).Adj (f y₁) (f y₂) := by
            intro y₁ y₂ hadj
            by_cases h₁ : y₁ = u <;> by_cases h₂ : y₂ = u
            · subst h₁ h₂; exact absurd hadj (G.loopless.irrefl _)
            · subst h₁; simp [f, h₂, coalesce, hadj]
            · subst h₂; simp [f, h₁, coalesce, hadj]
            · simp [f, h₁, h₂, coalesce, hadj]
          have hreach : (coalesce G u H v).Reachable (f u) (f x.1) := ⟨w.map ⟨f, hf⟩⟩
          simpa [f, x.2] using hreach
        | inr y =>
          obtain ⟨w⟩ := hH.connected v y.1
          let f : W → CoalesceVertex V W u v :=
            fun z => if h : z = v then none else some (Sum.inr ⟨z, h⟩)
          have hf : ∀ {z₁ z₂ : W}, H.Adj z₁ z₂ →
              (coalesce G u H v).Adj (f z₁) (f z₂) := by
            intro z₁ z₂ hadj
            by_cases h₁ : z₁ = v <;> by_cases h₂ : z₂ = v
            · subst h₁ h₂; exact absurd hadj (H.loopless.irrefl _)
            · subst h₁; simp [f, h₂, coalesce, hadj]
            · subst h₂; simp [f, h₁, coalesce, hadj]
            · simp [f, h₁, h₂, coalesce, hadj]
          have hreach : (coalesce G u H v).Reachable (f v) (f y.1) := ⟨w.map ⟨f, hf⟩⟩
          simpa [f, y.2] using hreach
    exact (hnone a).symm.trans (hnone b)
  refine ⟨hconn, ?_⟩
  let fV : V → CoalesceVertex V W u v := fun y => if h : y = u then none else some (Sum.inl ⟨y, h⟩)
  let fW : W → CoalesceVertex V W u v := fun z => if h : z = v then none else some (Sum.inr ⟨z, h⟩)
  have hfV_inj : Function.Injective fV := by
    intro y₁ y₂ h
    by_cases h₁ : y₁ = u <;> by_cases h₂ : y₂ = u <;> simp [fV, h₁, h₂] at h
    · rw [h₁, h₂]
    · exact h
  have hfW_inj : Function.Injective fW := by
    intro z₁ z₂ h
    by_cases h₁ : z₁ = v <;> by_cases h₂ : z₂ = v <;> simp [fW, h₁, h₂] at h
    · rw [h₁, h₂]
    · exact h
  let invEdge : G.edgeSet ⊕ H.edgeSet → (coalesce G u H v).edgeSet := fun
    | Sum.inl ⟨e, he⟩ =>
      ⟨e.map fV, by
        induction e using Sym2.ind with
        | _ y₁ y₂ =>
          simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet] at he ⊢
          by_cases h₁ : y₁ = u <;> by_cases h₂ : y₂ = u
          · subst h₁ h₂; exact absurd he (G.loopless.irrefl _)
          · subst h₁; simp [fV, h₂, coalesce, he]
          · subst h₂; simp [fV, h₁, coalesce, he]
          · simp [fV, h₁, h₂, coalesce, he]⟩
    | Sum.inr ⟨e, he⟩ =>
      ⟨e.map fW, by
        induction e using Sym2.ind with
        | _ z₁ z₂ =>
          simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet] at he ⊢
          by_cases h₁ : z₁ = v <;> by_cases h₂ : z₂ = v
          · subst h₁ h₂; exact absurd he (H.loopless.irrefl _)
          · subst h₁; simp [fW, h₂, coalesce, he]
          · subst h₂; simp [fW, h₁, coalesce, he]
          · simp [fW, h₁, h₂, coalesce, he]⟩
  have hbij : Function.Bijective invEdge := by
    constructor
    · intro s₁ s₂ hEq
      simp only [Subtype.ext_iff] at hEq
      rcases s₁ with ⟨e₁, he₁⟩ | ⟨e₁, he₁⟩ <;> rcases s₂ with ⟨e₂, he₂⟩ | ⟨e₂, he₂⟩
      · congr 1; apply Subtype.ext
        exact Sym2.map.injective hfV_inj hEq
      · exfalso
        induction e₁ using Sym2.ind with
        | _ y₁ y₂ =>
          induction e₂ using Sym2.ind with
          | _ z₁ z₂ =>
            simp only [invEdge, Sym2.map_mk, Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · by_cases hy1 : y₁ = u <;> by_cases hy2 : y₂ = u <;>
                by_cases hz1 : z₁ = v <;> by_cases hz2 : z₂ = v <;>
                simp_all [fV, fW, G.ne_of_adj, H.ne_of_adj]
            · by_cases hy1 : y₁ = u <;> by_cases hy2 : y₂ = u <;>
                by_cases hz1 : z₁ = v <;> by_cases hz2 : z₂ = v <;>
                simp_all [fV, fW, G.ne_of_adj, H.ne_of_adj]
      · exfalso
        induction e₁ using Sym2.ind with
        | _ z₁ z₂ =>
          induction e₂ using Sym2.ind with
          | _ y₁ y₂ =>
            simp only [invEdge, Sym2.map_mk, Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            · by_cases hz1 : z₁ = v <;> by_cases hz2 : z₂ = v <;>
                by_cases hy1 : y₁ = u <;> by_cases hy2 : y₂ = u <;>
                simp_all [fV, fW, G.ne_of_adj, H.ne_of_adj]
      · congr 1; apply Subtype.ext
        exact Sym2.map.injective hfW_inj hEq
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet] at he
        cases a with
        | none =>
          cases b with
          | none => exact False.elim (by simp [coalesce] at he)
          | some b => cases b with
            | inl x =>
              refine ⟨Sum.inl ⟨s(u, x.1), he⟩, ?_⟩
              simp [invEdge, fV, x.2]
            | inr y =>
              refine ⟨Sum.inr ⟨s(v, y.1), he⟩, ?_⟩
              simp [invEdge, fW, y.2]
        | some a =>
          cases a with
          | inl x =>
            cases b with
            | none =>
              refine ⟨Sum.inl ⟨s(x.1, u), he⟩, ?_⟩
              simp [invEdge, fV, x.2]
            | some b => cases b with
              | inl x' =>
                refine ⟨Sum.inl ⟨s(x.1, x'.1), he⟩, ?_⟩
                simp [invEdge, fV, x.2, x'.2]
              | inr _ => exact False.elim (by simp [coalesce] at he)
          | inr y =>
            cases b with
            | none =>
              refine ⟨Sum.inr ⟨s(y.1, v), he⟩, ?_⟩
              simp [invEdge, fW, y.2]
            | some b => cases b with
              | inl _ => exact False.elim (by simp [coalesce] at he)
              | inr y' =>
                refine ⟨Sum.inr ⟨s(y.1, y'.1), he⟩, ?_⟩
                simp [invEdge, fW, y.2, y'.2]
  have hedge : (coalesce G u H v).edgeSet ≃ G.edgeSet ⊕ H.edgeSet :=
    (Equiv.ofBijective invEdge hbij).symm
  have hGe : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card]
  have hHe : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card]
  rw [Nat.card_congr hedge, Nat.card_sum, hGe, hHe, Nat.card_eq_fintype_card, card_coalesce]
  have hGc := hG.card_edgeFinset
  have hHc := hH.card_edgeFinset
  have h1 : 1 ≤ Nat.card V := Nat.card_pos_iff.mpr ⟨⟨u⟩, Finite.of_fintype V⟩
  have h2 : 1 ≤ Nat.card W := Nat.card_pos_iff.mpr ⟨⟨v⟩, Finite.of_fintype W⟩
  omega

private lemma isTree_K2 : K2.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · refine ⟨fun a b => ?_⟩
    fin_cases a <;> fin_cases b
    · exact Reachable.refl 0
    · exact Adj.reachable (by simp [K2])
    · exact Adj.reachable (by simp [K2])
    · exact Reachable.refl 1
  · have he : K2.edgeSet ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨s(0, 1), by simp [K2]⟩
        left_inv := fun ⟨e, he⟩ => by
          induction e using Sym2.ind with
          | _ a b =>
            fin_cases a <;> fin_cases b
            · exact False.elim (by simp [K2] at he)
            · rfl
            · simp [Sym2.eq_swap]
            · exact False.elim (by simp [K2] at he)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr he, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide

theorem isTree_T1 : T1.IsTree :=
  isTree_coalesce _ _
    (isTree_coalesce _ _ (isTree_coalesce _ _ (isTree_coalesce _ _ isTree_K2 isTree_K2) isTree_K2) isTree_K2)
    (isTree_coalesce _ _ (isTree_coalesce _ _ isTree_K2 isTree_K2) isTree_K2)

theorem isTree_T2 : T2.IsTree :=
  isTree_coalesce _ _
    (isTree_coalesce _ _ (isTree_coalesce _ _ isTree_K2 isTree_K2) isTree_K2)
    (isTree_coalesce _ _ (isTree_coalesce _ _ (isTree_coalesce _ _ isTree_K2 isTree_K2) isTree_K2) isTree_K2)

private def DegBound {V : Type*} (G : SimpleGraph V) (v : V) (k : ℕ) : Prop :=
  ∃ s : Finset V, s.card ≤ k ∧ ∀ x, G.Adj v x → x ∈ s

private lemma degBound_mono {V : Type*} {G : SimpleGraph V} {v : V} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : DegBound G v k₁) : DegBound G v k₂ :=
  let ⟨s, hs, hmem⟩ := h
  ⟨s, le_trans hs hk, hmem⟩

private lemma degBound_coalesce_none {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {v : W} {k₁ k₂ : ℕ}
    (hG : DegBound G u k₁) (hH : DegBound H v k₂) :
    DegBound (coalesce G u H v) none (k₁ + k₂) := by
  classical
  rcases hG with ⟨s, hs, hmG⟩
  rcases hH with ⟨t, ht, hmH⟩
  let fV : V → CoalesceVertex V W u v := fun y => if h : y = u then none else some (Sum.inl ⟨y, h⟩)
  let fW : W → CoalesceVertex V W u v := fun z => if h : z = v then none else some (Sum.inr ⟨z, h⟩)
  refine ⟨s.image fV ∪ t.image fW, ?_, fun x hx => ?_⟩
  · exact le_trans (Finset.card_union_le _ _)
      (add_le_add (le_trans Finset.card_image_le hs) (le_trans Finset.card_image_le ht))
  · rcases x with _ | ⟨x | y⟩
    · simp [coalesce] at hx
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x.1, hmG x.1 hx, ?_⟩)
      simp [fV, x.2]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y.1, hmH y.1 hx, ?_⟩)
      simp [fW, y.2]

private lemma degBound_coalesce_inl {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {v : W} (x : {x : V // x ≠ u}) {k : ℕ}
    (hG : DegBound G x.1 k) : DegBound (coalesce G u H v) (some (Sum.inl x)) k := by
  classical
  rcases hG with ⟨s, hs, hmG⟩
  let fV : V → CoalesceVertex V W u v := fun y => if h : y = u then none else some (Sum.inl ⟨y, h⟩)
  refine ⟨s.image fV, le_trans Finset.card_image_le hs, fun z hz => ?_⟩
  rcases z with _ | ⟨x' | y'⟩
  · refine Finset.mem_image.mpr ⟨u, hmG u hz, ?_⟩
    simp [fV]
  · refine Finset.mem_image.mpr ⟨x'.1, hmG x'.1 hz, ?_⟩
    simp [fV, x'.2]
  · simp [coalesce] at hz

private lemma degBound_coalesce_inr {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {v : W} (y : {y : W // y ≠ v}) {k : ℕ}
    (hH : DegBound H y.1 k) : DegBound (coalesce G u H v) (some (Sum.inr y)) k := by
  classical
  rcases hH with ⟨t, ht, hmH⟩
  let fW : W → CoalesceVertex V W u v := fun z => if h : z = v then none else some (Sum.inr ⟨z, h⟩)
  refine ⟨t.image fW, le_trans Finset.card_image_le ht, fun z hz => ?_⟩
  rcases z with _ | ⟨x' | y'⟩
  · refine Finset.mem_image.mpr ⟨v, hmH v hz, ?_⟩
    simp [fW]
  · simp [coalesce] at hz
  · refine Finset.mem_image.mpr ⟨y'.1, hmH y'.1 hz, ?_⟩
    simp [fW, y'.2]

private lemma degBound_K2 (u : Fin 2) : DegBound K2 u 1 := by
  refine ⟨{if u = 0 then 1 else 0}, by simp, fun x hx => ?_⟩
  fin_cases u <;> fin_cases x <;> simp_all [K2]

private lemma degBound_P3_none : DegBound P3 none 2 :=
  degBound_coalesce_none (degBound_K2 1) (degBound_K2 0)

private lemma degBound_P3_some (x : {x : CoalesceVertex (Fin 2) (Fin 2) 1 0 // x ≠ none}) :
    DegBound P3 x.1 1 := by
  rcases x with ⟨_ | ⟨a | b⟩, hx⟩
  · exact absurd rfl hx
  · exact degBound_coalesce_inl a (degBound_K2 a.1)
  · exact degBound_coalesce_inr b (degBound_K2 b.1)

private lemma degBound_S3_none : DegBound S3 none 3 :=
  degBound_coalesce_none degBound_P3_none (degBound_K2 0)

private lemma degBound_S3_some (x : {x : V_S3 // x ≠ none}) : DegBound S3 x.1 1 := by
  rcases x with ⟨_ | ⟨a | b⟩, hx⟩
  · exact absurd rfl hx
  · exact degBound_coalesce_inl a (degBound_P3_some a)
  · exact degBound_coalesce_inr b (degBound_K2 b.1)

private lemma degBound_S4_all (w : V_S4) : DegBound S4 w 4 := by
  rcases w with _ | ⟨a | b⟩
  · exact degBound_coalesce_none degBound_S3_none (degBound_K2 0)
  · exact degBound_mono (by omega) (degBound_coalesce_inl a (degBound_S3_some a))
  · exact degBound_mono (by omega) (degBound_coalesce_inr b (degBound_K2 b.1))

private lemma degBound_S4_leaf : DegBound S4 (some (Sum.inr ⟨1, by decide⟩)) 1 :=
  degBound_coalesce_inr ⟨1, by decide⟩ (degBound_K2 1)

private lemma degBound_T2_all (w : V_T2) : DegBound T2 w 4 := by
  rcases w with _ | ⟨a | b⟩
  · exact degBound_coalesce_none degBound_S3_none degBound_S4_leaf
  · exact degBound_mono (by omega) (degBound_coalesce_inl a (degBound_S3_some a))
  · exact degBound_coalesce_inr b (degBound_S4_all b.1)

/-- `T₁` and `T₂` are not isomorphic (`T₁` has a vertex of degree `5`, while every vertex of
`T₂` has degree at most `4`). -/
theorem not_iso_T1_T2 : ¬ Nonempty (T1 ≃g T2) := by
  classical
  rintro ⟨e⟩
  let v₁ : V_T1 := some (Sum.inl ⟨some (Sum.inr ⟨1, by decide⟩), by simp⟩)
  let v₂ : V_T1 := some (Sum.inl ⟨some (Sum.inl ⟨some (Sum.inr ⟨1, by decide⟩), by simp⟩), by simp⟩)
  let v₃ : V_T1 := some (Sum.inl ⟨some (Sum.inl ⟨some (Sum.inl ⟨some (Sum.inr ⟨1, by decide⟩), by simp⟩), by simp⟩), by simp⟩)
  let v₄ : V_T1 := some (Sum.inl ⟨some (Sum.inl ⟨some (Sum.inl ⟨some (Sum.inl ⟨0, by decide⟩), by simp⟩), by simp⟩), by simp⟩)
  let v₅ : V_T1 := some (Sum.inr ⟨none, by simp⟩)
  have hadj5 : ∀ x ∈ ({v₁, v₂, v₃, v₄, v₅} : Finset V_T1), T1.Adj none x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      simp [v₁, v₂, v₃, v₄, v₅, T1, S4, S3, P4, P3, K2, coalesce]
  have hcard5 : ({e v₁, e v₂, e v₃, e v₄, e v₅} : Finset V_T2).card = 5 := by
    have hcard1 : ({v₁, v₂, v₃, v₄, v₅} : Finset V_T1).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [v₁, v₂, v₃, v₄, v₅]
    have hmap : ({e v₁, e v₂, e v₃, e v₄, e v₅} : Finset V_T2) =
        ({v₁, v₂, v₃, v₄, v₅} : Finset V_T1).map e.toEquiv.toEmbedding := by
      ext y; simp
    rw [hmap, Finset.card_map, hcard1]
  rcases degBound_T2_all (e none) with ⟨s, hs, hmem⟩
  have hinc : ({e v₁, e v₂, e v₃, e v₄, e v₅} : Finset V_T2) ⊆ s := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact hmem _ (e.map_rel_iff.mpr (hadj5 v₁ (by simp)))
    · exact hmem _ (e.map_rel_iff.mpr (hadj5 v₂ (by simp)))
    · exact hmem _ (e.map_rel_iff.mpr (hadj5 v₃ (by simp)))
    · exact hmem _ (e.map_rel_iff.mpr (hadj5 v₄ (by simp)))
    · exact hmem _ (e.map_rel_iff.mpr (hadj5 v₅ (by simp)))
  have hle := Finset.card_le_card hinc
  omega

/-- **Explicit smallest non-isomorphic cospectral trees (`8` vertices)**:
`T₁` and `T₂` are `8`-vertex trees with `charPoly T₁ = charPoly T₂` and `¬ Nonempty (T₁ ≃g T₂)`. -/
theorem cospectral_nonisomorphic_trees_8 :
    T1.IsTree ∧ T2.IsTree ∧
      Fintype.card V_T1 = 8 ∧ Fintype.card V_T2 = 8 ∧
      charPoly T1 = charPoly T2 ∧ ¬ Nonempty (T1 ≃g T2) :=
  ⟨isTree_T1, isTree_T2, card_T1, card_T2, charPoly_T1_eq_T2, not_iso_T1_T2⟩

end Explicit8VertexPair

end SchwenkCospectral

end