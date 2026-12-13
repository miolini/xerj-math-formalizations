module

public import Mathlib

public section

/-!
# Kruskal's Tree Theorem

This file formalizes **Kruskal's tree theorem** (1960) via Nash-Williams' minimal bad
sequence method (using `Set.PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq` and
Higman's lemma `Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂` from
Mathlib):

1. **Finite rooted labeled trees (`Tree α`)** and **homeomorphic tree embedding (`TreeEmbed r`)**.
2. **Higman's lemma (`higman_lemma`)**: if `r` is a well-quasi-order on `α`, then
   `List.SublistForall₂ r` is a well-quasi-order on `List α`.
3. **Kruskal's tree theorem (`kruskal_tree_theorem`)**: if `r` is a well-quasi-order on `α`,
   then `TreeEmbed r` is a well-quasi-order on `Tree α` (every infinite sequence `f : ℕ → Tree α`
   admits indices `i < j` with `TreeEmbed r (f i) (f j)`).
4. **Unlabeled Kruskal's tree theorem (`kruskal_tree_unlabeled`)**: special case `α = Unit`.
-/

namespace KruskalTree

/-- Finite rooted tree with node labels in `α`. -/
inductive Tree (α : Type*) : Type _
  | node : α → List (Tree α) → Tree α

/-- The label at the root of a tree. -/
def Tree.label {α : Type*} : Tree α → α
  | .node a _ => a

/-- The list of immediate subtrees (children) of the root. -/
def Tree.children {α : Type*} : Tree α → List (Tree α)
  | .node _ cs => cs

/-- Total number of nodes in a tree (used as the rank in Nash-Williams' minimal bad sequence
argument). -/
def Tree.size {α : Type*} : Tree α → ℕ
  | .node _ cs => 1 + (cs.map Tree.size).sum

theorem Tree.size_child_lt {α : Type*} {a : α} {cs : List (Tree α)} {c : Tree α}
    (hc : c ∈ cs) : c.size < (Tree.node a cs).size := by
  have hle : c.size ≤ (cs.map Tree.size).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
  simp only [Tree.size]
  omega

/-- Homeomorphic tree embedding `TreeEmbed r t₁ t₂` (with respect to label relation `r`):
either `t₁` embeds into a proper child of `t₂`, or `r t₁.label t₂.label` and the children
of `t₁` embed monotonically into a sublist of the children of `t₂`. -/
inductive TreeEmbed {α : Type*} (r : α → α → Prop) : Tree α → Tree α → Prop
  | sub {a : α} {cs : List (Tree α)} {b : α} {ds : List (Tree α)} {d : Tree α} :
      d ∈ ds → TreeEmbed r (.node a cs) d → TreeEmbed r (.node a cs) (.node b ds)
  | root {a : α} {cs : List (Tree α)} {b : α} {ds : List (Tree α)} :
      r a b → List.SublistForall₂ (TreeEmbed r) cs ds → TreeEmbed r (.node a cs) (.node b ds)

private theorem sublistForall₂_refl_mem {β : Type*} {s : β → β → Prop} :
    ∀ {l : List β}, (∀ x ∈ l, s x x) → List.SublistForall₂ s l l
  | [], _ => .nil
  | x :: _xs, hx =>
    .cons (hx x List.mem_cons_self)
      (sublistForall₂_refl_mem fun y hy => hx y (List.mem_cons_of_mem x hy))

private theorem sublistForall₂_nil_left {β : Type*} {s : β → β → Prop} :
    ∀ l : List β, List.SublistForall₂ s [] l
  | [] => .nil
  | _ :: bs => .cons_right (sublistForall₂_nil_left bs)

private theorem sublistForall₂_exists_mem {β : Type*} {s : β → β → Prop}
    {l₁ l₂ : List β} (h : List.SublistForall₂ s l₁ l₂) :
    ∀ x ∈ l₁, ∃ y ∈ l₂, s x y := by
  induction h with
  | nil => intro x hx; cases hx
  | cons_right _ ih =>
    intro x hx
    obtain ⟨y, hy, hxy⟩ := ih x hx
    exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨y, hy, hxy⟩ := ih x hx'
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

private theorem sublistForall₂_trans_mem {β : Type*} {s : β → β → Prop}
    {l₁ l₂ l₃ : List β} (h₁₂ : List.SublistForall₂ s l₁ l₂) (h₂₃ : List.SublistForall₂ s l₂ l₃)
    (htrans : ∀ x y z, x ∈ l₁ → y ∈ l₂ → z ∈ l₃ → s x y → s y z → s x z) :
    List.SublistForall₂ s l₁ l₃ := by
  induction h₂₃ generalizing l₁ with
  | nil =>
    cases h₁₂
    exact .nil
  | @cons_right b l₂ l₃ _ ih =>
    exact .cons_right (ih h₁₂ fun x y z hx hy hz =>
      htrans x y z hx hy (List.mem_cons_of_mem b hz))
  | @cons a b l₂ l₃ hab _ ih =>
    cases h₁₂ with
    | nil => exact sublistForall₂_nil_left _
    | @cons_right _ l₁ _ h₁₂' =>
      exact .cons_right (ih h₁₂' fun x y z hx hy hz =>
        htrans x y z hx (List.mem_cons_of_mem a hy) (List.mem_cons_of_mem b hz))
    | @cons x _ l₁ _ hxa h₁₂' =>
      refine .cons (htrans x a b List.mem_cons_self List.mem_cons_self
        List.mem_cons_self hxa hab) ?_
      exact ih h₁₂' fun u v w hu hv hw =>
        htrans u v w (List.mem_cons_of_mem x hu) (List.mem_cons_of_mem a hv)
          (List.mem_cons_of_mem b hw)

/-- Reflexivity of `TreeEmbed r` when `r` is reflexive. -/
theorem treeEmbed_refl {α : Type*} {r : α → α → Prop} (hr : ∀ x, r x x) :
    ∀ t : Tree α, TreeEmbed r t t
  | .node a cs =>
    .root (hr a) (sublistForall₂_refl_mem fun c _ => treeEmbed_refl hr c)
termination_by t => t.size
decreasing_by
  exact Tree.size_child_lt ‹_›

/-- Transitivity of `TreeEmbed r` when `r` is transitive. -/
theorem treeEmbed_trans {α : Type*} {r : α → α → Prop}
    (hr : ∀ x y z, r x y → r y z → r x z) :
    ∀ {t₁ t₂ t₃ : Tree α}, TreeEmbed r t₁ t₂ → TreeEmbed r t₂ t₃ → TreeEmbed r t₁ t₃
  | .node a₁ cs₁, t₂, t₃, h₁₂, h₂₃ => by
    cases h₂₃ with
    | @sub a₂ cs₂ b₃ ds₃ d hd hd₃ =>
      have h_le : (Tree.node a₁ cs₁).size + (Tree.node a₂ cs₂).size + d.size <
          (Tree.node a₁ cs₁).size + (Tree.node a₂ cs₂).size + (Tree.node b₃ ds₃).size := by
        have := Tree.size_child_lt (a := b₃) hd
        omega
      exact .sub hd (treeEmbed_trans hr h₁₂ hd₃)
    | @root a₂ cs₂ b₃ ds₃ hab₂₃ hcs₂₃ =>
      cases h₁₂ with
      | @sub _ _ _ _ d hd₁₂ hd_emb =>
        obtain ⟨d₃, hd₃_mem, hd₃_emb⟩ := sublistForall₂_exists_mem hcs₂₃ d hd₁₂
        have h_le : (Tree.node a₁ cs₁).size + d.size + d₃.size <
            (Tree.node a₁ cs₁).size + (Tree.node a₂ cs₂).size + (Tree.node b₃ ds₃).size := by
          have h1 := Tree.size_child_lt (a := a₂) hd₁₂
          have h2 := Tree.size_child_lt (a := b₃) hd₃_mem
          omega
        exact .sub hd₃_mem (treeEmbed_trans hr hd_emb hd₃_emb)
      | @root _ _ _ _ hab₁₂ hcs₁₂ =>
        refine .root (hr a₁ a₂ b₃ hab₁₂ hab₂₃) ?_
        exact sublistForall₂_trans_mem hcs₁₂ hcs₂₃ fun c₁ c₂ c₃ hc₁ hc₂ hc₃ =>
          have h_le : c₁.size + c₂.size + c₃.size <
              (Tree.node a₁ cs₁).size + (Tree.node a₂ cs₂).size + (Tree.node b₃ ds₃).size := by
            have h1 := Tree.size_child_lt (a := a₁) hc₁
            have h2 := Tree.size_child_lt (a := a₂) hc₂
            have h3 := Tree.size_child_lt (a := b₃) hc₃
            omega
          treeEmbed_trans hr
termination_by t₁ t₂ t₃ => t₁.size + t₂.size + t₃.size

/-- **Higman's Lemma**: if `r` is a well-quasi-order on `α` (reflexive, transitive, and
`WellQuasiOrdered r`), then `List.SublistForall₂ r` is a well-quasi-order on `List α`. -/
theorem higman_lemma {α : Type*} {r : α → α → Prop}
    (hr_refl : ∀ x, r x x) (hr_trans : ∀ x y z, r x y → r y z → r x z)
    (hwqo : WellQuasiOrdered r) : WellQuasiOrdered (List.SublistForall₂ r) := by
  have _ : Std.Refl r := ⟨hr_refl⟩
  have _ : IsTrans α r := ⟨hr_trans⟩
  have _ : IsPreorder α r := {}
  rw [← Set.partiallyWellOrderedOn_univ_iff]
  have hu : (Set.univ : Set α).PartiallyWellOrderedOn r :=
    Set.partiallyWellOrderedOn_univ_iff.mpr hwqo
  have hl := hu.partiallyWellOrderedOn_sublistForall₂ r
  convert hl
  simp [Set.mem_univ]

/-- **Kruskal's Tree Theorem**: if `r` is a well-quasi-order on `α` (reflexive, transitive,
and `WellQuasiOrdered r`), then `TreeEmbed r` is a well-quasi-order on `Tree α`:
for every sequence `f : ℕ → Tree α`, there exist `i < j` with `TreeEmbed r (f i) (f j)`. -/
theorem kruskal_tree_theorem {α : Type*} {r : α → α → Prop}
    (hr_refl : ∀ x, r x x) (hr_trans : ∀ x y z, r x y → r y z → r x z)
    (hwqo : WellQuasiOrdered r) : WellQuasiOrdered (TreeEmbed r) := by
  classical
  by_contra hnot
  rw [← Set.partiallyWellOrderedOn_univ_iff,
    Set.PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq Tree.size] at hnot
  push Not at hnot
  obtain ⟨f, hf_bad, hf_min⟩ := hnot
  let S : Set (Tree α) := { c | ∃ n : ℕ, c ∈ (f n).children }
  have hS_pwo : S.PartiallyWellOrderedOn (TreeEmbed r) := by
    rw [Set.PartiallyWellOrderedOn.iff_forall_not_isBadSeq]
    rintro c ⟨hc_mem, hc_bad⟩
    choose n hn_mem using hc_mem
    have hex : ∃ m : ℕ, ∃ k : ℕ, n k = m := ⟨n 0, 0, rfl⟩
    let m₀ := Nat.find hex
    obtain ⟨k₀, hk₀⟩ := Nat.find_spec hex
    have hm₀_le : ∀ k : ℕ, n k₀ ≤ n k := by
      intro k
      rw [hk₀]
      exact Nat.find_min' hex ⟨k, rfl⟩
    let g : ℕ → Tree α := fun i => if i < n k₀ then f i else c (k₀ + (i - n k₀))
    have hg_agree : ∀ i < n k₀, f i = g i := fun i hi => (ite_eq_left hi).symm
    have hg_lt : (g (n k₀)).size < (f (n k₀)).size := by
      simp only [g, lt_irrefl, ↓reduceIte, Nat.sub_self, add_zero]
      have hc₀ := hn_mem k₀
      cases hfn : f (n k₀) with
      | node a cs =>
        rw [hfn, Tree.children] at hc₀
        exact Tree.size_child_lt hc₀
    have hg_bad : Set.PartiallyWellOrderedOn.IsBadSeq (TreeEmbed r) Set.univ g := by
      refine ⟨fun _ => Set.mem_univ _, fun i j hij hemb => ?_⟩
      by_cases hj : j < n k₀
      · have hi : i < n k₀ := hij.trans hj
        simp only [g, hi, ↓reduceIte, hj] at hemb
        exact hf_bad.2 i j hij hemb
      · by_cases hi : i < n k₀
        · simp only [g, hi, ↓reduceIte, hj] at hemb
          let k := k₀ + (j - n k₀)
          have hck := hn_mem k
          have hik : i < n k := lt_of_lt_of_le hi (hm₀_le k)
          have hemb' : TreeEmbed r (f i) (f (n k)) := by
            cases hfi : f i with
            | node ai csi =>
              cases hfk : f (n k) with
              | node ak csk =>
                rw [hfi] at hemb
                rw [hfk, Tree.children] at hck
                exact .sub hck hemb
          exact hf_bad.2 i (n k) hik hemb'
        · simp only [g, hi, ↓reduceIte, hj] at hemb
          have hk_lt : k₀ + (i - n k₀) < k₀ + (j - n k₀) := by omega
          exact hc_bad _ _ hk_lt hemb
    exact hf_min (n k₀) g hg_agree hg_lt hg_bad
  have _ : Std.Refl (TreeEmbed r) := ⟨treeEmbed_refl hr_refl⟩
  have _ : IsTrans (Tree α) (TreeEmbed r) := ⟨fun _ _ _ => treeEmbed_trans hr_trans⟩
  have _ : IsPreorder (Tree α) (TreeEmbed r) := {}
  have hL_pwo : { l : List (Tree α) | ∀ x ∈ l, x ∈ S }.PartiallyWellOrderedOn
      (List.SublistForall₂ (TreeEmbed r)) :=
    hS_pwo.partiallyWellOrderedOn_sublistForall₂ (TreeEmbed r)
  have hL_wqo : WellQuasiOrdered (fun l₁ l₂ : { l : List (Tree α) // ∀ x ∈ l, x ∈ S } =>
      List.SublistForall₂ (TreeEmbed r) l₁.1 l₂.1) := by
    intro lseq
    obtain ⟨i, j, hij, hsub⟩ := hL_pwo fun n => ⟨(lseq n).1, (lseq n).2⟩
    exact ⟨i, j, hij, hsub⟩
  have _ : Std.Refl r := ⟨hr_refl⟩
  have _ : IsTrans α r := ⟨hr_trans⟩
  have _ : IsPreorder α r := {}
  have hprod : WellQuasiOrdered (fun p₁ p₂ : α × { l : List (Tree α) // ∀ x ∈ l, x ∈ S } =>
      r p₁.1 p₂.1 ∧ List.SublistForall₂ (TreeEmbed r) p₁.2.1 p₂.2.1) :=
    hwqo.prod hL_wqo
  let seq : ℕ → α × { l : List (Tree α) // ∀ x ∈ l, x ∈ S } :=
    fun n => ((f n).label, ⟨(f n).children, fun c hc => ⟨n, hc⟩⟩)
  obtain ⟨i, j, hij, hlab, hch⟩ := hprod seq
  have hemb : TreeEmbed r (f i) (f j) := by
    cases hfi : f i with
    | node ai csi =>
      cases hfj : f j with
      | node aj csj =>
        simp only [seq, hfi, hfj, Tree.label, Tree.children] at hlab hch
        exact .root hlab hch
  exact hf_bad.2 i j hij hemb

/-- **Unlabeled Kruskal's Tree Theorem**: finite rooted unlabeled trees (`Tree Unit`) are
well-quasi-ordered under homeomorphic tree embedding. -/
theorem kruskal_tree_unlabeled : WellQuasiOrdered (TreeEmbed (fun (_ _ : Unit) => True)) :=
  kruskal_tree_theorem (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ => ⟨0, 1, zero_lt_one, trivial⟩)

end KruskalTree
