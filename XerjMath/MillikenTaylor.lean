/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.PNat.Basic

import Mathlib.Topology.Algebra.Semigroup

/-!
# Milliken-Taylor Theorem

We formalize the Milliken-Taylor theorem (1975/1976), a joint generalization of Ramsey's
theorem and Hindman's finite sums theorem: for any `k : ℕ` and any finite coloring of
`k`-tuples of block-ordered finite sums, there exists a strictly increasing sequence
`x : ℕ → ℕ` of positive integers such that all `k`-tuples of block-ordered finite sums
from `x` receive the same color.

The proof uses an Ellis-Numakura idempotent ultrafilter `U` on `(M, +)` (`U + U = U`)
from `Mathlib.Combinatorics.Hindman`, defining `LargeTuple U k` inductively on `k` and
constructing the sequence `x` by maintaining the `LargeTuple` invariant across all
block-ordered prefixes.

## Main Results

* `MillikenTaylor.BlockOrdered`: `k` nonempty finite index sets with `max (F i) < min (F j)`
  for `i < j`.
* `MillikenTaylor.BlockSumTuple`: `k`-tuples arising as block-ordered finite sums of `a`.
* `MillikenTaylor.milliken_taylor_semigroup`: Milliken-Taylor theorem for any nonempty
  additive semigroup `M`.
* `MillikenTaylor.milliken_taylor`: Milliken-Taylor theorem for positive integers with a
  strictly increasing sequence `x : ℕ → ℕ`.
* `MillikenTaylor.hindman_of_milliken_taylor`: Hindman's theorem as the `k = 1` case.
-/

@[expose] public section

namespace MillikenTaylor

open Filter Finset

/-- A `k`-tuple of finite index sets `F : Fin k → Finset ℕ` is block-ordered if each `F i`
is nonempty and every element of `F i` is strictly less than every element of `F j` whenever
`i < j`. -/
def BlockOrdered {k : ℕ} (F : Fin k → Finset ℕ) : Prop :=
  (∀ i, (F i).Nonempty) ∧ ∀ i j : Fin k, i < j → ∀ a ∈ F i, ∀ b ∈ F j, a < b

def listSumAux {M : Type*} [AddSemigroup M] (acc : M) : List M → M
  | [] => acc
  | x :: xs => listSumAux (acc + x) xs

private lemma listSumAux_append_singleton {M : Type*} [AddSemigroup M]
    (acc : M) (xs : List M) (z : M) :
    listSumAux acc (xs ++ [z]) = listSumAux acc xs + z := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, listSumAux, ih]

def listSum {M : Type*} [AddSemigroup M] : (l : List M) → l ≠ [] → M
  | x :: xs, _ => listSumAux x xs

private lemma listSum_append_singleton {M : Type*} [AddSemigroup M]
    (l : List M) (hl : l ≠ []) (z : M) :
    listSum (l ++ [z]) (by simp [hl]) = listSum l hl + z := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => exact listSumAux_append_singleton x xs z

private lemma listSumAux_add_eq {M : Type*} [AddCommMonoid M] (acc : M) (xs : List M) :
    listSumAux acc xs = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp [listSumAux]
  | cons x xs ih => simp only [listSumAux, ih, List.sum_cons, add_assoc]

private lemma sort_ne_nil_of_nonempty {F : Finset ℕ} (hF : F.Nonempty) :
    F.sort (· ≤ ·) ≠ [] := by
  intro h_nil
  obtain ⟨m, hm⟩ := hF
  have hmem := (Finset.mem_sort (· ≤ ·)).mpr hm
  rw [h_nil] at hmem
  exact List.not_mem_nil hmem

private lemma listSum_eq_sum {M : Type*} [AddCommMonoid M]
    (l : List M) (hl : l ≠ []) : listSum l hl = l.sum := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => simp [listSum, listSumAux_add_eq]

private lemma listSum_eq_finset_sum {M : Type*} [AddCommMonoid M]
    (a : ℕ → M) (F : Finset ℕ) (hF : F.Nonempty) :
    listSum ((F.sort (· ≤ ·)).map a)
        (by simp [sort_ne_nil_of_nonempty hF]) =
      ∑ n ∈ F, a n := by
  rw [listSum_eq_sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

private lemma listSumAux_map {M N : Type*} [AddSemigroup M] [AddSemigroup N]
    (f : AddHom M N) (x : M) (xs : List M) :
    f (listSumAux x xs) = listSumAux (f x) (xs.map f) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, listSumAux, ih, map_add]

private lemma listSum_map {M N : Type*} [AddSemigroup M] [AddSemigroup N]
    (f : AddHom M N) (l : List M) (hl : l ≠ []) :
    f (listSum l hl) = listSum (l.map f) (by simp [hl]) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => exact listSumAux_map f x xs

/-- Sum of `a n` over `n ∈ F` in an arbitrary `AddSemigroup M`, ordered by `≤` on `ℕ`. -/
def blockSum {M : Type*} [AddSemigroup M] (a : ℕ → M) (F : Finset ℕ) (hF : F.Nonempty) : M :=
  listSum ((F.sort (· ≤ ·)).map a) (by simp [sort_ne_nil_of_nonempty hF])

lemma blockSum_eq_sum {M : Type*} [AddCommMonoid M] (a : ℕ → M) (F : Finset ℕ) (hF : F.Nonempty) :
    blockSum a F hF = ∑ n ∈ F, a n :=
  listSum_eq_finset_sum a F hF

/-- A `k`-tuple `t : Fin k → M` is a block-sum tuple from `a : ℕ → M` if there exists a
block-ordered `k`-tuple `F : Fin k → Finset ℕ` such that `t i = blockSum a (F i) _` for
each `i : Fin k`. -/
def BlockSumTuple {M : Type*} [AddSemigroup M] (a : ℕ → M) (k : ℕ) (t : Fin k → M) : Prop :=
  ∃ F : Fin k → Finset ℕ, ∃ hF : BlockOrdered F, ∀ i, t i = blockSum a (F i) (hF.1 i)

lemma blockSumTuple_iff_sum {M : Type*} [AddCommMonoid M] (a : ℕ → M) (k : ℕ)
    (t : Fin k → M) :
    BlockSumTuple a k t ↔
      ∃ F : Fin k → Finset ℕ, BlockOrdered F ∧ ∀ i, t i = ∑ n ∈ F i, a n := by
  constructor
  · rintro ⟨F, hF, ht⟩
    refine ⟨F, hF, fun i => ?_⟩
    rw [ht i, blockSum_eq_sum]
  · rintro ⟨F, hF, ht⟩
    refine ⟨F, hF, fun i => ?_⟩
    rw [ht i, blockSum_eq_sum]

section UltrafilterLarge

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

private def LargeTuple {M : Type*} (U : Ultrafilter M) : ℕ → Set (List M) → Prop
  | 0, S => ([] : List M) ∈ S
  | k + 1, S => ∀ᶠ x in U, LargeTuple U k { t | (x :: t) ∈ S }

private lemma largeTuple_mono {M : Type*} (U : Ultrafilter M) :
    ∀ k {S₁ S₂ : Set (List M)}, S₁ ⊆ S₂ → LargeTuple U k S₁ → LargeTuple U k S₂
  | 0, _, _, hsub, h => hsub h
  | k + 1, _, _, hsub, h =>
    h.mono fun _ hx => largeTuple_mono U k (fun _ ht => hsub ht) hx

private lemma largeTuple_exists_of_coloring {M C : Type*} (U : Ultrafilter M)
    [Finite C] [Nonempty C] :
    ∀ k (c : List M → C), ∃ c₀ : C, LargeTuple U k { l | c l = c₀ }
  | 0, c => ⟨c [], rfl⟩
  | k + 1, c => by
    have ih : ∀ x : M, ∃ c₀ : C, LargeTuple U k { t | c (x :: t) = c₀ } :=
      fun x => largeTuple_exists_of_coloring U k (fun t => c (x :: t))
    let f : M → C := fun x => Classical.choose (ih x)
    have hf : ∀ x : M, LargeTuple U k { t | c (x :: t) = f x } :=
      fun x => Classical.choose_spec (ih x)
    have hcov : (Set.univ : Set M) ⊆ ⋃ c₀ : C, f ⁻¹' {c₀} := fun x _ =>
      Set.mem_iUnion.mpr ⟨f x, rfl⟩
    have h_range : (Set.range (fun c₀ : C => f ⁻¹' {c₀})).Finite := Set.finite_range _
    have h_mem : (⋃₀ Set.range (fun c₀ : C => f ⁻¹' {c₀})) ∈ U := by
      rw [Set.sUnion_range]
      exact mem_of_superset univ_mem hcov
    obtain ⟨s, ⟨c₀, rfl⟩, hc₀⟩ := (Ultrafilter.finite_sUnion_mem_iff h_range).mp h_mem
    refine ⟨c₀, ?_⟩
    filter_upwards [hc₀] with x hx
    change f x = c₀ at hx
    rw [← hx]
    exact hf x

private def addLast {M : Type*} [AddSemigroup M] : List M → M → List M
  | [], _ => []
  | [y], x => [y + x]
  | y :: z :: zs, x => y :: addLast (z :: zs) x

private lemma addLast_ne_nil {M : Type*} [AddSemigroup M] {l : List M} (hl : l ≠ []) (x : M) :
    addLast l x ≠ [] := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    cases t with
    | nil => simp [addLast]
    | cons b bs => simp [addLast]

private lemma addLast_append_add {M : Type*} [AddSemigroup M] (l : List M) (x y : M) :
    addLast (addLast l x) y = addLast l (x + y) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => simp [addLast, add_assoc]
    | cons b bs =>
      have hne : addLast (b :: bs) x ≠ [] := addLast_ne_nil (by simp) x
      cases h : addLast (b :: bs) x with
      | nil => exact absurd h hne
      | cons c cs =>
        simp only [addLast]
        rw [h, addLast, ← h, ih]

private lemma addLast_snoc {M : Type*} [AddSemigroup M] (l : List M) (x y : M) :
    addLast (l ++ [x]) y = l ++ [x + y] := by
  induction l with
  | nil => simp [addLast]
  | cons a t ih =>
    cases t with
    | nil => simp [addLast]
    | cons b bs =>
      simp only [List.cons_append, addLast]
      rw [← List.cons_append, ih, List.cons_append]

private def blockList {M : Type*} [AddSemigroup M] (a : ℕ → M) {k : ℕ}
    (F : Fin k → Finset ℕ) (hF : BlockOrdered F) : List M :=
  List.ofFn fun i : Fin k => blockSum a (F i) (hF.1 i)

private lemma blockList_congr {M : Type*} [AddSemigroup M] {a b : ℕ → M} {k : ℕ}
    {F : Fin k → Finset ℕ} (hF : BlockOrdered F) (n : ℕ)
    (h_lt : ∀ i, ∀ m ∈ F i, m < n) (h_eq : ∀ m < n, a m = b m) :
    blockList a F hF = blockList b F hF := by
  simp only [blockList, List.ofFn_inj]
  ext i
  simp only [blockSum]
  congr 1
  apply List.map_congr_left
  intro m hm
  rw [Finset.mem_sort] at hm
  exact h_eq m (h_lt i m hm)

private lemma blockSum_congr {M : Type*} [AddSemigroup M] (a : ℕ → M)
    {F₁ F₂ : Finset ℕ} (hF₁ : F₁.Nonempty) (hF₂ : F₂.Nonempty) (h_eq : F₁ = F₂) :
    blockSum a F₁ hF₁ = blockSum a F₂ hF₂ := by
  subst h_eq; rfl

private lemma blockSum_map {M N : Type*} [AddSemigroup M] [AddSemigroup N]
    (f : AddHom M N) (a : ℕ → M) (F : Finset ℕ) (hF : F.Nonempty) :
    f (blockSum a F hF) = blockSum (fun n => f (a n)) F hF := by
  simp only [blockSum, listSum_map, List.map_map]
  rfl

private lemma blockSum_singleton {M : Type*} [AddSemigroup M] (a : ℕ → M) (n : ℕ) :
    blockSum a {n} (Finset.singleton_nonempty n) = a n := by
  simp only [blockSum, Finset.sort_singleton]
  rfl

private lemma blockSum_insert_max {M : Type*} [AddSemigroup M] (a : ℕ → M)
    (F : Finset ℕ) (hF : F.Nonempty) (n : ℕ) (hn : ∀ m ∈ F, m < n) :
    blockSum a (insert n F) (insert_nonempty n F) = blockSum a F hF + a n := by
  have h_not : n ∉ F := fun h => Nat.lt_irrefl n (hn n h)
  have h_sort : (insert n F).sort (· ≤ ·) = F.sort (· ≤ ·) ++ [n] := by
    have h_nd1 : ((insert n F).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have h_nd2 : (F.sort (· ≤ ·) ++ [n]).Nodup := by
      rw [List.nodup_append]
      refine ⟨Finset.sort_nodup _ _, List.nodup_singleton n, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      rw [Finset.mem_sort] at ha
      exact fun h_eq => h_not (h_eq ▸ ha)
    have h_perm : List.Perm ((insert n F).sort (· ≤ ·)) (F.sort (· ≤ ·) ++ [n]) := by
      rw [List.perm_ext_iff_of_nodup h_nd1 h_nd2]
      intro x
      simp only [Finset.mem_sort, Finset.mem_insert, List.mem_append, List.mem_singleton, or_comm]
    have h_pw1 : ((insert n F).sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have h_pw2 : (F.sort (· ≤ ·) ++ [n]).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, ?_⟩
      intro m hm b hb
      rw [List.mem_singleton] at hb
      subst hb
      rw [Finset.mem_sort] at hm
      exact le_of_lt (hn m hm)
    exact List.Perm.eq_of_pairwise' h_pw1 h_pw2 h_perm
  simp only [blockSum, h_sort, List.map_append, List.map_cons, List.map_nil]
  exact listSum_append_singleton ((F.sort (· ≤ ·)).map a)
    (by simp [sort_ne_nil_of_nonempty hF]) (a n)

private lemma blockList_snoc_singleton {M : Type*} [AddSemigroup M] (a : ℕ → M) {j : ℕ}
    (hj : 0 < j) (F : Fin j → Finset ℕ) (hF : BlockOrdered F) (n : ℕ)
    (h_last : F ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ = {n}) :
    blockList a F hF =
      blockList a (fun i : Fin (j - 1) => F ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le j 1)⟩)
        ⟨fun _ => hF.1 _, fun _ _ hi _ ha₁ _ ha₂ => hF.2 _ _ hi _ ha₁ _ ha₂⟩ ++ [a n] := by
  cases j with
  | zero => exact absurd hj (Nat.lt_irrefl 0)
  | succ j' =>
    simp only [blockList, List.ofFn_succ_last]
    congr 1
    simp only [List.cons.injEq, and_true]
    exact (blockSum_congr a (hF.1 (Fin.last j')) (Finset.singleton_nonempty n) h_last).trans
      (blockSum_singleton a n)

private lemma blockList_addLast {M : Type*} [AddSemigroup M] (a : ℕ → M) {j : ℕ}
    (hj : 0 < j) (F : Fin j → Finset ℕ) (hF : BlockOrdered F) (n : ℕ)
    (h_mem : n ∈ F ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩)
    (h_ne : F ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ ≠ {n})
    (h_max : ∀ m ∈ F ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩, m ≤ n)
    (F' : Fin j → Finset ℕ) (hF' : BlockOrdered F')
    (hF'_eq : F' = fun i => if i.1 = j - 1 then (F ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩).erase n else F i) :
    blockList a F hF = addLast (blockList a F' hF') (a n) := by
  subst hF'_eq
  cases j with
  | zero => exact absurd hj (Nat.lt_irrefl 0)
  | succ j' =>
    simp only [blockList, List.ofFn_succ_last]
    have h_head : (List.ofFn fun i : Fin j' =>
        blockSum a (if i.castSucc.1 = (j' + 1) - 1 then
          (F ⟨(j' + 1) - 1, Nat.sub_lt hj Nat.one_pos⟩).erase n else F i.castSucc)
          (hF'.1 i.castSucc)) =
        (List.ofFn fun i : Fin j' => blockSum a (F i.castSucc) (hF.1 i.castSucc)) := by
      congr 1; ext i
      have hi : (i : ℕ) ≠ j' := Nat.ne_of_lt i.2
      exact blockSum_congr a (hF'.1 i.castSucc) (hF.1 i.castSucc) (by simp [hi])
    rw [← h_head, addLast_snoc]
    congr 1
    simp only [List.cons.injEq, and_true]
    let F_last := (F ⟨(j' + 1) - 1, Nat.sub_lt hj Nat.one_pos⟩).erase n
    have h_ne_last : F_last.Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      apply h_ne
      ext m; simp only [mem_singleton]
      constructor
      · intro hm; by_contra hmn
        have : m ∈ F_last := Finset.mem_erase.mpr ⟨hmn, hm⟩
        rw [h_empty] at this; exact Finset.notMem_empty m this
      · rintro rfl; exact h_mem
    have h_last_F : F (Fin.last j') = insert n F_last := (Finset.insert_erase h_mem).symm
    have h_lt_last : ∀ m ∈ F_last, m < n := fun m hm =>
      lt_of_le_of_ne (h_max m (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm)
    have h_F'_last : (if (Fin.last j').1 = (j' + 1) - 1 then F_last else F (Fin.last j')) = F_last := by
      simp
    calc
      blockSum a (F (Fin.last j')) (hF.1 (Fin.last j')) =
          blockSum a (insert n F_last) (insert_nonempty n F_last) :=
        blockSum_congr a _ _ h_last_F
      _ = blockSum a F_last h_ne_last + a n :=
        blockSum_insert_max a F_last h_ne_last n h_lt_last
      _ = blockSum a (if (Fin.last j').1 = (j' + 1) - 1 then F_last else F (Fin.last j'))
            (hF'.1 (Fin.last j')) + a n := by
        rw [blockSum_congr a h_ne_last (hF'.1 (Fin.last j')) h_F'_last.symm]

private structure MTState {M : Type*} [AddSemigroup M]
    (U : Ultrafilter M) (k : ℕ) (S : Set (List M)) where
  len : ℕ
  seq : ℕ → M
  inv₁ : ∀ j ≤ k, ∀ F : Fin j → Finset ℕ, ∀ hF : BlockOrdered F,
    (∀ i, ∀ m ∈ F i, m < len) →
    LargeTuple U (k - j) { t | (blockList seq F hF ++ t) ∈ S }
  inv₂ : ∀ j ≤ k, 0 < j → ∀ F : Fin j → Finset ℕ, ∀ hF : BlockOrdered F,
    (∀ i, ∀ m ∈ F i, m < len) →
    ∀ᶠ x in U, LargeTuple U (k - j) { t | (addLast (blockList seq F hF) x ++ t) ∈ S }

open Classical in
private noncomputable def mtStep {M : Type*} [AddSemigroup M]
    (U : Ultrafilter M) (U_idem : U + U = U) (k : ℕ) (S : Set (List M))
    (P : (ℕ → M) → ℕ → Set M) (hP : ∀ seq len, P seq len ∈ U)
    (st : MTState U k S) : MTState U k S :=
  let n := st.len
  let fam := (Finset.range (k + 1)).sigma fun j =>
    Fintype.piFinset fun _ : Fin j => (Finset.range n).powerset
  let goodSet : (p : Σ j : ℕ, Fin j → Finset ℕ) → Set M := fun ⟨j, F⟩ =>
    if hj : j ≤ k then
      if hF : BlockOrdered F then
        if hlt : ∀ i, ∀ m ∈ F i, m < n then
          (if hj_lt : j < k then
            let A : Set M := { x | LargeTuple U (k - j - 1)
              { t | (blockList st.seq F hF ++ [x] ++ t) ∈ S } }
            A ∩ { x | ∀ᶠ y in U, x + y ∈ A }
          else Set.univ) ∩
          (if hj_pos : 0 < j then
            let C : Set M := { x | LargeTuple U (k - j)
              { t | (addLast (blockList st.seq F hF) x ++ t) ∈ S } }
            C ∩ { x | ∀ᶠ y in U, x + y ∈ C }
          else Set.univ)
        else Set.univ
      else Set.univ
    else Set.univ
  have h_good_mem : ∀ p ∈ fam, goodSet p ∈ U := by
    rintro ⟨j, F⟩ _
    dsimp only [goodSet]
    split_ifs with hj hF hlt hj_lt hj_pos₁ hj_pos₂
    · have h1 := st.inv₁ j hj F hF hlt
      have h_sub_eq : k - j = (k - j - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.sub_pos_of_lt hj_lt)).symm
      have hA : { x | LargeTuple U (k - j - 1)
          { t | (blockList st.seq F hF ++ [x] ++ t) ∈ S } } ∈ U := by
        rw [h_sub_eq] at h1
        change ∀ᶠ x in U, LargeTuple U (k - j - 1)
          { t | (blockList st.seq F hF ++ x :: t) ∈ S } at h1
        have h1' : ∀ᶠ x in U, LargeTuple U (k - j - 1)
            { t | (blockList st.seq F hF ++ [x] ++ t) ∈ S } := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1
        exact h1'
      have hB : { x | ∀ᶠ y in U, x + y ∈
          { x | LargeTuple U (k - j - 1)
            { t | (blockList st.seq F hF ++ [x] ++ t) ∈ S } } } ∈ U := by
        have h_add : ∀ᶠ m in ↑(U + U), m ∈
            { x | LargeTuple U (k - j - 1)
              { t | (blockList st.seq F hF ++ [x] ++ t) ∈ S } } := by
          rwa [U_idem]
        rwa [Ultrafilter.eventually_add] at h_add
      have hC := st.inv₂ j hj hj_pos₁ F hF hlt
      have hD : { x | ∀ᶠ y in U, x + y ∈
          { x | LargeTuple U (k - j)
            { t | (addLast (blockList st.seq F hF) x ++ t) ∈ S } } } ∈ U := by
        have h_add : ∀ᶠ m in ↑(U + U), m ∈
            { x | LargeTuple U (k - j)
              { t | (addLast (blockList st.seq F hF) x ++ t) ∈ S } } := by
          rwa [U_idem]
        rwa [Ultrafilter.eventually_add] at h_add
      exact inter_mem (inter_mem hA hB) (inter_mem hC hD)
    · have h1 := st.inv₁ j hj F hF hlt
      have h_sub_eq : k - j = (k - j - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.sub_pos_of_lt hj_lt)).symm
      have hA : { x | LargeTuple U (k - j - 1)
          { t | (blockList st.seq F hF ++ [x] ++ t) ∈ S } } ∈ U := by
        rw [h_sub_eq] at h1
        change ∀ᶠ x in U, LargeTuple U (k - j - 1)
          { t | (blockList st.seq F hF ++ x :: t) ∈ S } at h1
        have h1' : ∀ᶠ x in U, LargeTuple U (k - j - 1)
            { t | (blockList st.seq F hF ++ [x] ++ t) ∈ S } := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1
        exact h1'
      have hB : { x | ∀ᶠ y in U, x + y ∈
          { x | LargeTuple U (k - j - 1)
            { t | (blockList st.seq F hF ++ [x] ++ t) ∈ S } } } ∈ U := by
        have h_add : ∀ᶠ m in ↑(U + U), m ∈
            { x | LargeTuple U (k - j - 1)
              { t | (blockList st.seq F hF ++ [x] ++ t) ∈ S } } := by
          rwa [U_idem]
        rwa [Ultrafilter.eventually_add] at h_add
      exact inter_mem (inter_mem hA hB) univ_mem
    · have hC := st.inv₂ j hj hj_pos₂ F hF hlt
      have hD : { x | ∀ᶠ y in U, x + y ∈
          { x | LargeTuple U (k - j)
            { t | (addLast (blockList st.seq F hF) x ++ t) ∈ S } } } ∈ U := by
        have h_add : ∀ᶠ m in ↑(U + U), m ∈
            { x | LargeTuple U (k - j)
              { t | (addLast (blockList st.seq F hF) x ++ t) ∈ S } } := by
          rwa [U_idem]
        rwa [Ultrafilter.eventually_add] at h_add
      exact inter_mem univ_mem (inter_mem hC hD)
    · exact inter_mem univ_mem univ_mem
    · exact univ_mem
    · exact univ_mem
    · exact univ_mem
  have h_inter_mem : (P st.seq n ∩ ⋂ p ∈ fam, goodSet p) ∈ U :=
    inter_mem (hP st.seq n) ((Filter.biInter_finset_mem fam).mpr h_good_mem)
  have h_ne : (P st.seq n ∩ ⋂ p ∈ fam, goodSet p).Nonempty :=
    Ultrafilter.nonempty_of_mem h_inter_mem
  let a_next := h_ne.some
  have ha_mem : a_next ∈ P st.seq n ∩ ⋂ p ∈ fam, goodSet p := h_ne.some_mem
  let seq' := Function.update st.seq n a_next
  have h_seq'_lt : ∀ m < n, seq' m = st.seq m := fun m hm =>
    Function.update_of_ne (Nat.ne_of_lt hm) a_next st.seq
  have h_seq'_n : seq' n = a_next := Function.update_self n a_next st.seq
  have h_mem_fam : ∀ (j : ℕ) (hj : j ≤ k) (F : Fin j → Finset ℕ),
      (∀ i, ∀ m ∈ F i, m < n) → (⟨j, F⟩ : Σ j, Fin j → Finset ℕ) ∈ fam := by
    intro j hj F hlt
    rw [Finset.mem_sigma, Finset.mem_range, Fintype.mem_piFinset]
    exact ⟨Nat.lt_succ_of_le hj, fun i => Finset.mem_powerset.mpr fun m hm =>
      Finset.mem_range.mpr (hlt i m hm)⟩
  have ha_good : ∀ j ≤ k, ∀ F : Fin j → Finset ℕ, BlockOrdered F →
      (∀ i, ∀ m ∈ F i, m < n) → a_next ∈ goodSet ⟨j, F⟩ := by
    intro j hj F hF hlt
    exact Set.mem_iInter₂.mp ha_mem.2 ⟨j, F⟩ (h_mem_fam j hj F hlt)
  { len := n + 1
    seq := seq'
    inv₁ := (by
    intro j hj F hF hlt
    by_cases h_no_n : ∀ i, n ∉ F i
    · have hlt' : ∀ i, ∀ m ∈ F i, m < n := fun i m hm =>
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (hlt i m hm)) (fun hmn => h_no_n i (hmn ▸ hm))
      rw [blockList_congr hF n hlt' h_seq'_lt]
      exact st.inv₁ j hj F hF hlt'
    · push Not at h_no_n
      obtain ⟨i₀, hi₀⟩ := h_no_n
      have hj_pos : 0 < j := Fin.pos i₀
      have hi₀_last : i₀.1 = j - 1 := by
        by_contra h_ne
        have hi₀_lt : i₀ < ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ :=
          Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt i₀.2) h_ne
        obtain ⟨b, hb⟩ := hF.1 ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩
        have h_n_lt_b : n < b := hF.2 i₀ ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ hi₀_lt n hi₀ b hb
        have h_b_lt : b < n + 1 := hlt _ b hb
        omega
      have hn_last : n ∈ F ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ := by
        convert hi₀ using 2; exact Fin.ext hi₀_last.symm
      have h_max_last : ∀ m ∈ F ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩, m ≤ n := fun m hm =>
        Nat.lt_succ_iff.mp (hlt _ m hm)
      by_cases h_sing : F ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ = {n}
      · let F' : Fin (j - 1) → Finset ℕ := fun i => F ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le j 1)⟩
        have hF' : BlockOrdered F' :=
          ⟨fun i => hF.1 _, fun i₁ i₂ hi a₁ ha₁ a₂ ha₂ => hF.2 _ _ hi a₁ ha₁ a₂ ha₂⟩
        have hlt' : ∀ i, ∀ m ∈ F' i, m < n := fun i m hm =>
          hF.2 ⟨i.1, _⟩ ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ i.2 m hm n hn_last
        have h_bl := blockList_snoc_singleton seq' hj_pos F hF n h_sing
        have h_bl' : blockList seq' F' hF' = blockList st.seq F' hF' :=
          blockList_congr hF' n hlt' h_seq'_lt
        change blockList seq' F hF = blockList seq' F' hF' ++ [seq' n] at h_bl
        rw [h_seq'_n, h_bl'] at h_bl
        have h_good := ha_good (j - 1) (Nat.sub_le j 1 |>.trans hj) F' hF' hlt'
        dsimp only [goodSet] at h_good
        have hj1_lt : j - 1 < k := by omega
        split_ifs at h_good <;> try omega
        · have h_sub_eq : k - j = k - (j - 1) - 1 := by omega
          rw [h_bl, h_sub_eq]
          simpa only [List.append_assoc] using (show LargeTuple U (k - (j - 1) - 1)
            { t | (blockList st.seq F' hF' ++ [a_next] ++ t) ∈ S } from h_good.1.1)
        · have h_sub_eq : k - j = k - (j - 1) - 1 := by omega
          rw [h_bl, h_sub_eq]
          simpa only [List.append_assoc] using (show LargeTuple U (k - (j - 1) - 1)
            { t | (blockList st.seq F' hF' ++ [a_next] ++ t) ∈ S } from h_good.1.1)
      · let F_last := (F ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩).erase n
        have h_ne_last : F_last.Nonempty := by
          by_contra h_empty
          rw [Finset.not_nonempty_iff_eq_empty] at h_empty
          apply h_sing
          ext m; simp only [mem_singleton]
          constructor
          · intro hm; by_contra hmn
            have : m ∈ F_last := Finset.mem_erase.mpr ⟨hmn, hm⟩
            rw [h_empty] at this; exact Finset.notMem_empty m this
          · rintro rfl; exact hn_last
        let F' : Fin j → Finset ℕ := fun i => if i.1 = j - 1 then F_last else F i
        have hF' : BlockOrdered F' := by
          refine ⟨fun i => ?_, fun i₁ i₂ hi a₁ ha₁ a₂ ha₂ => ?_⟩
          · dsimp only [F']; split_ifs; exact h_ne_last; exact hF.1 i
          · dsimp only [F'] at ha₁ ha₂
            split_ifs at ha₁ ha₂ with h1 h2
            · exfalso; omega
            · exfalso; omega
            · dsimp only [F_last] at ha₂
              have hi' : i₁ < ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ :=
                Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt i₁.2) h1
              exact hF.2 i₁ ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ hi' a₁ ha₁ a₂
                (Finset.mem_of_mem_erase ha₂)
            · exact hF.2 i₁ i₂ hi a₁ ha₁ a₂ ha₂
        have hlt' : ∀ i, ∀ m ∈ F' i, m < n := by
          intro i m hm
          dsimp only [F'] at hm
          split_ifs at hm with hi
          · exact lt_of_le_of_ne (h_max_last m (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm)
          · have hi_lt : i < ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ :=
              Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt i.2) hi
            exact hF.2 i ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ hi_lt m hm n hn_last
        have h_bl := blockList_addLast seq' hj_pos F hF n hn_last h_sing h_max_last F' hF' rfl
        rw [h_seq'_n, blockList_congr hF' n hlt' h_seq'_lt] at h_bl
        have h_good := ha_good j hj F' hF' hlt'
        dsimp only [goodSet] at h_good
        split_ifs at h_good
        · rw [h_bl]; exact h_good.2.1
        · rw [h_bl]; exact h_good.2.1)
    inv₂ := (by
    intro j hj hj_pos F hF hlt
    by_cases h_no_n : ∀ i, n ∉ F i
    · have hlt' : ∀ i, ∀ m ∈ F i, m < n := fun i m hm =>
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (hlt i m hm)) (fun hmn => h_no_n i (hmn ▸ hm))
      rw [blockList_congr hF n hlt' h_seq'_lt]
      exact st.inv₂ j hj hj_pos F hF hlt'
    · push Not at h_no_n
      obtain ⟨i₀, hi₀⟩ := h_no_n
      have hi₀_last : i₀.1 = j - 1 := by
        by_contra h_ne
        have hi₀_lt : i₀ < ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ :=
          Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt i₀.2) h_ne
        obtain ⟨b, hb⟩ := hF.1 ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩
        have h_n_lt_b : n < b := hF.2 i₀ ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ hi₀_lt n hi₀ b hb
        have h_b_lt : b < n + 1 := hlt _ b hb
        omega
      have hn_last : n ∈ F ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ := by
        convert hi₀ using 2; exact Fin.ext hi₀_last.symm
      have h_max_last : ∀ m ∈ F ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩, m ≤ n := fun m hm =>
        Nat.lt_succ_iff.mp (hlt _ m hm)
      by_cases h_sing : F ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ = {n}
      · let F' : Fin (j - 1) → Finset ℕ := fun i => F ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le j 1)⟩
        have hF' : BlockOrdered F' :=
          ⟨fun i => hF.1 _, fun i₁ i₂ hi a₁ ha₁ a₂ ha₂ => hF.2 _ _ hi a₁ ha₁ a₂ ha₂⟩
        have hlt' : ∀ i, ∀ m ∈ F' i, m < n := fun i m hm =>
          hF.2 ⟨i.1, _⟩ ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ i.2 m hm n hn_last
        have h_bl := blockList_snoc_singleton seq' hj_pos F hF n h_sing
        have h_bl' : blockList seq' F' hF' = blockList st.seq F' hF' :=
          blockList_congr hF' n hlt' h_seq'_lt
        change blockList seq' F hF = blockList seq' F' hF' ++ [seq' n] at h_bl
        rw [h_seq'_n, h_bl'] at h_bl
        have h_good := ha_good (j - 1) (Nat.sub_le j 1 |>.trans hj) F' hF' hlt'
        dsimp only [goodSet] at h_good
        have hj1_lt : j - 1 < k := by omega
        split_ifs at h_good <;> try omega
        · have h_sub_eq : k - j = k - (j - 1) - 1 := by omega
          rw [h_bl, h_sub_eq]
          filter_upwards [h_good.1.2] with y hy
          simpa only [addLast_snoc, List.append_assoc] using hy
        · have h_sub_eq : k - j = k - (j - 1) - 1 := by omega
          rw [h_bl, h_sub_eq]
          filter_upwards [h_good.1.2] with y hy
          simpa only [addLast_snoc, List.append_assoc] using hy
      · let F_last := (F ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩).erase n
        have h_ne_last : F_last.Nonempty := by
          by_contra h_empty
          rw [Finset.not_nonempty_iff_eq_empty] at h_empty
          apply h_sing
          ext m; simp only [mem_singleton]
          constructor
          · intro hm; by_contra hmn
            have : m ∈ F_last := Finset.mem_erase.mpr ⟨hmn, hm⟩
            rw [h_empty] at this; exact Finset.notMem_empty m this
          · rintro rfl; exact hn_last
        let F' : Fin j → Finset ℕ := fun i => if i.1 = j - 1 then F_last else F i
        have hF' : BlockOrdered F' := by
          refine ⟨fun i => ?_, fun i₁ i₂ hi a₁ ha₁ a₂ ha₂ => ?_⟩
          · dsimp only [F']; split_ifs; exact h_ne_last; exact hF.1 i
          · dsimp only [F'] at ha₁ ha₂
            split_ifs at ha₁ ha₂ with h1 h2
            · exfalso; omega
            · exfalso; omega
            · dsimp only [F_last] at ha₂
              have hi' : i₁ < ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ :=
                Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt i₁.2) h1
              exact hF.2 i₁ ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ hi' a₁ ha₁ a₂
                (Finset.mem_of_mem_erase ha₂)
            · exact hF.2 i₁ i₂ hi a₁ ha₁ a₂ ha₂
        have hlt' : ∀ i, ∀ m ∈ F' i, m < n := by
          intro i m hm
          dsimp only [F'] at hm
          split_ifs at hm with hi
          · exact lt_of_le_of_ne (h_max_last m (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm)
          · have hi_lt : i < ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ :=
              Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt i.2) hi
            exact hF.2 i ⟨j - 1, Nat.sub_lt hj_pos Nat.one_pos⟩ hi_lt m hm n hn_last
        have h_bl := blockList_addLast seq' hj_pos F hF n hn_last h_sing h_max_last F' hF' rfl
        rw [h_seq'_n, blockList_congr hF' n hlt' h_seq'_lt] at h_bl
        have h_good := ha_good j hj F' hF' hlt'
        dsimp only [goodSet] at h_good
        split_ifs at h_good
        · rw [h_bl]
          filter_upwards [h_good.2.2] with y hy
          simpa only [addLast_append_add] using hy
        · rw [h_bl]
          filter_upwards [h_good.2.2] with y hy
          simpa only [addLast_append_add] using hy) }

private lemma mtStep_len {M : Type*} [AddSemigroup M]
    (U : Ultrafilter M) (U_idem : U + U = U) (k : ℕ) (S : Set (List M))
    (P : (ℕ → M) → ℕ → Set M) (hP : ∀ seq len, P seq len ∈ U)
    (st : MTState U k S) :
    (mtStep U U_idem k S P hP st).len = st.len + 1 := rfl

private lemma mtStep_seq_lt {M : Type*} [AddSemigroup M]
    (U : Ultrafilter M) (U_idem : U + U = U) (k : ℕ) (S : Set (List M))
    (P : (ℕ → M) → ℕ → Set M) (hP : ∀ seq len, P seq len ∈ U)
    (st : MTState U k S) {m : ℕ} (hm : m < st.len) :
    (mtStep U U_idem k S P hP st).seq m = st.seq m :=
  Function.update_of_ne (Nat.ne_of_lt hm) _ st.seq

private lemma mtStep_seq_mem_P {M : Type*} [AddSemigroup M]
    (U : Ultrafilter M) (U_idem : U + U = U) (k : ℕ) (S : Set (List M))
    (P : (ℕ → M) → ℕ → Set M) (hP : ∀ seq len, P seq len ∈ U)
    (st : MTState U k S) :
    (mtStep U U_idem k S P hP st).seq st.len ∈ P st.seq st.len := by
  change Function.update st.seq st.len _ st.len ∈ P st.seq st.len
  rw [Function.update_self]
  exact Set.mem_of_mem_inter_left (Classical.choose_spec _ : _ ∈ P st.seq st.len ∩ _)

private lemma exists_seq_of_largeTuple {M : Type*} [AddSemigroup M] [Nonempty M]
    (U : Ultrafilter M) (U_idem : U + U = U) (k : ℕ) (S : Set (List M))
    (hS : LargeTuple U k S) (P : (ℕ → M) → ℕ → Set M) (hP : ∀ seq len, P seq len ∈ U)
    (hP_congr : ∀ s₁ s₂ len, (∀ i < len, s₁ i = s₂ i) → P s₁ len = P s₂ len) :
    ∃ a : ℕ → M, (∀ n, a n ∈ P a n) ∧
      ∀ (F : Fin k → Finset ℕ) (hF : BlockOrdered F), blockList a F hF ∈ S := by
  let m0 : M := Classical.arbitrary M
  let init : MTState U k S :=
    { len := 0
      seq := fun _ => m0
      inv₁ := fun j hj F hF hlt => by
        cases j with
        | zero =>
          simpa [blockList, LargeTuple] using hS
        | succ j' =>
          obtain ⟨m, hm⟩ := hF.1 0
          exact absurd (hlt 0 m hm) (Nat.not_lt_zero m)
      inv₂ := fun j _ hj_pos F hF hlt => by
        cases j with
        | zero => exact absurd hj_pos (Nat.lt_irrefl 0)
        | succ j' =>
          obtain ⟨m, hm⟩ := hF.1 0
          exact absurd (hlt 0 m hm) (Nat.not_lt_zero m) }
  let step := mtStep U U_idem k S P hP
  let states : ℕ → MTState U k S := fun n => Nat.iterate step n init
  have h_len : ∀ n, (states n).len = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [show states (n + 1) = step (states n) from Function.iterate_succ_apply' step n init]
      rw [mtStep_len, ih]
  have h_stable : ∀ n m, n ≤ m → ∀ i < n, (states m).seq i = (states n).seq i := by
    intro n m hnm i hi
    induction hnm with
    | refl => rfl
    | @step m' hm' ih =>
      have hi' : i < (states m').len := by rw [h_len]; exact lt_of_lt_of_le hi hm'
      rw [show states (m' + 1) = step (states m') from Function.iterate_succ_apply' step m' init,
        mtStep_seq_lt U U_idem k S P hP (states m') hi']
      exact ih
  let a : ℕ → M := fun n => (states (n + 1)).seq n
  have ha_eq : ∀ n m, m < n → a m = (states n).seq m := by
    intro n m hm
    exact (h_stable (m + 1) n hm m (Nat.lt_succ_self m)).symm
  refine ⟨a, fun n => ?_, fun F hF => ?_⟩
  · have h_mem := mtStep_seq_mem_P U U_idem k S P hP (states n)
    rw [h_len n] at h_mem
    have h_a_eq : a n = (step (states n)).seq n :=
      (Function.iterate_succ_apply' step n init) ▸ rfl
    rw [h_a_eq, ← hP_congr (states n).seq a n (fun i hi => (ha_eq n i hi).symm)]
    exact h_mem
  · let N : ℕ := (Finset.univ.biUnion F).sup id + 1
    have hlt : ∀ i, ∀ m ∈ F i, m < (states N).len := by
      intro i m hm
      rw [h_len N]
      have hm_le : m ≤ (Finset.univ.biUnion F).sup id :=
        Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩)
      exact Nat.lt_succ_of_le hm_le
    have h_inv := (states N).inv₁ k (le_refl k) F hF hlt
    rw [Nat.sub_self] at h_inv
    simp only [LargeTuple, Set.mem_ofPred_eq, List.append_nil] at h_inv
    have h_bl : blockList a F hF = blockList (states N).seq F hF :=
      blockList_congr hF (states N).len hlt (fun m hm => ha_eq N m (h_len N ▸ hm))
    rwa [h_bl]

/-- **Milliken-Taylor Theorem (Additive Semigroup Form)**:
For any nonempty additive semigroup `M`, any `k : ℕ`, any finite nonempty color type `C`,
and any coloring `c : (Fin k → M) → C`, there exists a sequence `a : ℕ → M` and a color
`c₀ : C` such that every `k`-tuple of block-ordered finite sums from `a` has color `c₀`. -/
theorem milliken_taylor_semigroup {M C : Type*} [AddSemigroup M] [Nonempty M]
    [Finite C] [Nonempty C] (k : ℕ) (c : (Fin k → M) → C) :
    ∃ a : ℕ → M, ∃ c₀ : C, ∀ t : Fin k → M, BlockSumTuple a k t → c t = c₀ := by
  obtain ⟨U, U_idem⟩ :=
    exists_idempotent_of_compact_t2_of_continuous_add_left (@Ultrafilter.continuous_add_left M _)
  let cList : List M → C := fun l =>
    if h : l.length = k then c (fun i => l[i.1]'(h.symm ▸ i.2)) else Classical.arbitrary C
  obtain ⟨c₀, hc₀⟩ := largeTuple_exists_of_coloring U k cList
  obtain ⟨a, _, ha_mem⟩ := exists_seq_of_largeTuple U U_idem k { l | cList l = c₀ } hc₀
    (fun _ _ => Set.univ) (fun _ _ => univ_mem) (fun _ _ _ _ => rfl)
  refine ⟨a, c₀, fun t ht => ?_⟩
  rcases ht with ⟨F, hF, ht⟩
  have h_in := ha_mem F hF
  simp only [Set.mem_ofPred_eq] at h_in
  have h_len : (blockList a F hF).length = k := by simp [blockList]
  dsimp only [cList] at h_in
  simp only [h_len, ↓reduceDIte] at h_in
  have h_fn : (fun i : Fin k => (blockList a F hF)[i.1]'(h_len.symm ▸ i.2)) = t := by
    ext i
    simp only [blockList, List.getElem_ofFn]
    exact (ht i).symm
  rw [h_fn] at h_in
  exact h_in

end UltrafilterLarge

section NaturalNumbers

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-- **Milliken-Taylor Theorem**:
For any `k : ℕ`, any finite nonempty color type `C`, and any coloring `c : (Fin k → ℕ) → C`,
there exists a strictly increasing sequence `x : ℕ → ℕ` of positive integers and a color
`c₀ : C` such that every `k`-tuple of block-ordered finite sums `t i = ∑ n ∈ F i, x n`
has color `c₀`. -/
theorem milliken_taylor {C : Type*} [Finite C] [Nonempty C] (k : ℕ) (c : (Fin k → ℕ) → C) :
    ∃ x : ℕ → ℕ, (∀ n, 0 < x n) ∧ StrictMono x ∧ ∃ c₀ : C,
      ∀ t : Fin k → ℕ, BlockSumTuple x k t → c t = c₀ := by
  obtain ⟨U, U_idem⟩ :=
    exists_idempotent_of_compact_t2_of_continuous_add_left (@Ultrafilter.continuous_add_left ℕ+ _)
  have hU_nonprin : ∀ m : ℕ+, { y : ℕ+ | m < y } ∈ U := by
    intro m
    by_contra h_not
    have h_le : { y : ℕ+ | y ≤ m } ∈ U := by
      have h_compl : ({ y : ℕ+ | m < y })ᶜ = { y : ℕ+ | y ≤ m } := by
        ext y; simp [not_lt]
      rw [← h_compl]
      exact Ultrafilter.compl_mem_iff_notMem.mpr h_not
    have h_fin : { y : ℕ+ | y ≤ m }.Finite :=
      (Set.finite_le_nat m.1).preimage (fun x _ y _ h => PNat.coe_injective h) |>.subset
        fun y hy => hy
    have h_ex : ∃ z : ℕ+, U = pure z := by
      have h_sUnion : ⋃₀ (({ z : ℕ+ | z ≤ m }).image fun z => ({z} : Set ℕ+)) =
          { y : ℕ+ | y ≤ m } := by
        ext y; simp
      have h_fin_im : (({ z : ℕ+ | z ≤ m }).image fun z => ({z} : Set ℕ+)).Finite :=
        h_fin.image _
      rw [← h_sUnion] at h_le
      obtain ⟨s, hs, hsU⟩ := (Ultrafilter.finite_sUnion_mem_iff h_fin_im).mp h_le
      rcases hs with ⟨z, _, rfl⟩
      exact ⟨z, Ultrafilter.eq_of_le (le_pure_iff.mpr (by simpa using hsU))⟩
    rcases h_ex with ⟨z, rfl⟩
    have h_eq : (pure z + pure z : Ultrafilter ℕ+) = pure (z + z) := by
      ext s
      exact (Ultrafilter.eventually_add (pure z) (pure z) (· ∈ s)).trans (by simp)
    rw [h_eq] at U_idem
    have hz : z + z = z := Ultrafilter.pure_injective U_idem
    have hz1 : z.1 + z.1 = z.1 := congrArg PNat.val hz
    have hz_pos : 0 < z.1 := z.2
    omega
  let cList : List ℕ+ → C := fun l =>
    if h : l.length = k then c (fun i => (l[i.1]'(h.symm ▸ i.2) : ℕ)) else Classical.arbitrary C
  obtain ⟨c₀, hc₀⟩ := largeTuple_exists_of_coloring U k cList
  let P : (ℕ → ℕ+) → ℕ → Set ℕ+ := fun seq len =>
    { y | ∀ i < len, seq i < y }
  have hP : ∀ seq len, P seq len ∈ U := by
    intro seq len
    have h_eq : P seq len = ⋂ i ∈ Finset.range len, { y : ℕ+ | seq i < y } := by
      ext y; simp [P, Finset.mem_range]
    rw [h_eq]
    exact (Filter.biInter_finset_mem (Finset.range len)).mpr fun i _ => hU_nonprin (seq i)
  have hP_congr : ∀ s₁ s₂ len, (∀ i < len, s₁ i = s₂ i) → P s₁ len = P s₂ len := by
    intro s₁ s₂ len h_eq
    ext y; simp only [P, Set.mem_ofPred_eq]
    constructor <;> intro h i hi
    · rw [← h_eq i hi]; exact h i hi
    · rw [h_eq i hi]; exact h i hi
  obtain ⟨a, ha_P, ha_mem⟩ := exists_seq_of_largeTuple U U_idem k { l | cList l = c₀ } hc₀
    P hP hP_congr
  let x : ℕ → ℕ := fun n => (a n).1
  refine ⟨x, fun n => (a n).2, ?_, c₀, fun t ht => ?_⟩
  · exact strictMono_nat_of_lt_succ fun n => ha_P (n + 1) n (Nat.lt_succ_self n)
  · rcases ht with ⟨F, hF, ht⟩
    have h_in := ha_mem F hF
    simp only [Set.mem_ofPred_eq] at h_in
    have h_len : (blockList a F hF).length = k := by simp [blockList]
    dsimp only [cList] at h_in
    simp only [h_len, ↓reduceDIte] at h_in
    have h_fn : (fun i : Fin k => ((blockList a F hF)[i.1]'(h_len.symm ▸ i.2) : ℕ)) = t := by
      ext i
      simp only [blockList, List.getElem_ofFn]
      rw [ht i]
      let f : AddHom ℕ+ ℕ := ⟨fun z => z.1, fun _ _ => rfl⟩
      exact blockSum_map f a (F i) (hF.1 i)
    rw [h_fn] at h_in
    exact h_in

/-- **Hindman's Theorem** as the `k = 1` specialization of the Milliken-Taylor theorem:
for any finite coloring of `ℕ`, there exists a strictly increasing sequence `x : ℕ → ℕ` of
positive integers whose nonempty finite sums are monochromatic. -/
theorem hindman_of_milliken_taylor {C : Type*} [Finite C] [Nonempty C] (c : ℕ → C) :
    ∃ x : ℕ → ℕ, (∀ n, 0 < x n) ∧ StrictMono x ∧ ∃ c₀ : C,
      ∀ F : Finset ℕ, F.Nonempty → c (∑ n ∈ F, x n) = c₀ := by
  obtain ⟨x, hx_pos, hx_mono, c₀, hc⟩ := milliken_taylor 1 (fun t => c (t 0))
  refine ⟨x, hx_pos, hx_mono, c₀, fun F hF => ?_⟩
  have h_bt : BlockSumTuple x 1 (fun _ => ∑ n ∈ F, x n) := by
    rw [blockSumTuple_iff_sum]
    exact ⟨fun _ => F, ⟨fun _ => hF, fun i j hij => absurd hij (by omega)⟩, fun _ => rfl⟩
  exact hc (fun _ => ∑ n ∈ F, x n) h_bt

end NaturalNumbers

end MillikenTaylor
