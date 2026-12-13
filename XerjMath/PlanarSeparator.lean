module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# Lipton-Tarjan Planar Separator Theorem

This file formalizes the Lipton-Tarjan planar separator theorem (`Q7200963`), including:
1. The two-bin greedy partition lemma (`two_bin_partition`) for nonnegative weights `≤ W / 2`.
2. The weighted tree centroid and separator theorems (`weighted_tree_centroid`,
   `weighted_tree_separator`) for rooted trees.
3. The fundamental-cycle separator lemma (`fundamental_cycle_separator`) for planar graphs with a
   spanning tree of radius `r ≥ 1` and dual face-tree of maximum degree `≤ 3`, yielding a separator
   `C` of size `≤ 2 * r + 1`.
4. The `O(√n)` BFS-layering planar separator theorem (`lipton_tarjan_planar_separator`),
   proving `|C| ≤ 2 * √(2 * n)` and `|A|, |B| ≤ (2 / 3) * n` with no edges between `A` and `B`.
-/

namespace PlanarSeparator

public section

open scoped BigOperators

section TwoBinPartition

/-- Given finitely many nonnegative weights `f i ≤ W / 2` with total sum `≤ W`, there exists a
subset `I` such that both `∑ i ∈ I, f i ≤ (2 / 3) * W` and `∑ i ∈ univ \ I, f i ≤ (2 / 3) * W`. -/
theorem two_bin_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (W : ℝ) (hW : 0 ≤ W) (_hf_nonneg : ∀ i, 0 ≤ f i)
    (hf_half : ∀ i, f i ≤ W / 2) (hf_sum : ∑ i, f i ≤ W) :
    ∃ I : Finset ι,
      (∑ i ∈ I, f i ≤ 2 / 3 * W) ∧
      (∑ i ∈ Finset.univ \ I, f i ≤ 2 / 3 * W) := by
  by_cases h_big : ∃ i₀ : ι, W / 3 < f i₀
  · rcases h_big with ⟨i₀, hi₀⟩
    refine ⟨{i₀}, ?_, ?_⟩
    · rw [Finset.sum_singleton]
      linarith [hf_half i₀]
    · have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
      have h_eq : Finset.univ \ {i₀} = Finset.univ.erase i₀ := by
        ext x; simp [Finset.mem_erase, and_comm]
      rw [h_eq]
      linarith
  · push Not at h_big
    have h_exists : ∃ I : Finset ι, ∑ i ∈ I, f i ≤ 2 / 3 * W ∧
        ∀ J : Finset ι, I ⊆ J → ∑ i ∈ J, f i ≤ 2 / 3 * W → J = I := by
      let P : Finset ι → Prop := fun I => ∑ i ∈ I, f i ≤ 2 / 3 * W
      have h0 : P ∅ := by simp [P]; linarith
      obtain ⟨I, hI_P, hI_max⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
      have hI_mem := Finset.mem_filter.mp hI_P
      refine ⟨I, hI_mem.2, fun J hIJ hJP => ?_⟩
      by_contra hne
      have hlt : I.card < J.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hIJ, Ne.symm hne⟩)
      have hle := hI_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJP⟩)
      omega
    rcases h_exists with ⟨I, hI_le, hI_max⟩
    refine ⟨I, hI_le, ?_⟩
    by_cases h_rem : Finset.univ \ I = ∅
    · rw [h_rem, Finset.sum_empty]
      linarith
    · obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp h_rem
      have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
      have h_gt : 2 / 3 * W < ∑ i ∈ insert j I, f i := by
        by_contra hle
        push Not at hle
        have heq := hI_max (insert j I) (Finset.subset_insert j I) hle
        have : j ∈ I := heq ▸ Finset.mem_insert_self j I
        exact hjI this
      rw [Finset.sum_insert hjI] at h_gt
      have h_I_gt : W / 3 < ∑ i ∈ I, f i := by linarith [h_big j]
      have h_sum_split : ∑ i ∈ I, f i + ∑ i ∈ Finset.univ \ I, f i = ∑ i, f i := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ I)]
      linarith

end TwoBinPartition

section RootedTree

/-- A finite rooted tree on `V`, represented by a parent map and depth function. -/
structure RootedTree (V : Type*) [Fintype V] [DecidableEq V] where
  root : V
  parent : V → V
  depth : V → ℕ
  parent_root : parent root = root
  depth_root : depth root = 0
  depth_parent_lt : ∀ v, v ≠ root → depth (parent v) < depth v
  depth_pos_of_ne : ∀ v, v ≠ root → 0 < depth v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `IsAncestor T u v` holds when `u` is an ancestor of `v` in `T` (including `u = v`). -/
def IsAncestor (T : RootedTree V) (u v : V) : Prop :=
  ∃ k : ℕ, T.parent^[k] v = u

lemma isAncestor_self (T : RootedTree V) (v : V) : IsAncestor T v v :=
  ⟨0, rfl⟩

lemma isAncestor_parent_of_ne (T : RootedTree V) {u v : V} (h : IsAncestor T u v)
    (huv : u ≠ v) : IsAncestor T u (T.parent v) := by
  rcases h with ⟨k, hk⟩
  rcases k with _ | k
  · exact absurd hk.symm huv
  · exact ⟨k, by simpa [Function.iterate_succ_apply] using hk⟩

lemma isAncestor_of_isAncestor_parent (T : RootedTree V) {u v : V}
    (h : IsAncestor T u (T.parent v)) : IsAncestor T u v := by
  rcases h with ⟨k, hk⟩
  exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩

lemma depth_le_of_isAncestor (T : RootedTree V) {u v : V} (h : IsAncestor T u v) :
    T.depth u ≤ T.depth v := by
  have h_iter : ∀ k v, T.depth (T.parent^[k] v) ≤ T.depth v := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply]
      by_cases hv : v = T.root
      · subst hv; rw [T.parent_root]; exact ih T.root
      · exact le_trans (ih (T.parent v)) (le_of_lt (T.depth_parent_lt v hv))
  rcases h with ⟨k, hk⟩
  subst hk
  exact h_iter k v

lemma isAncestor_root (T : RootedTree V) (v : V) : IsAncestor T T.root v := by
  have h : ∀ n : ℕ, ∀ v : V, T.depth v ≤ n → IsAncestor T T.root v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have h0 : v = T.root := by
        by_contra hne
        have := T.depth_pos_of_ne v hne
        omega
      subst h0
      exact isAncestor_self T T.root
    | succ n ih =>
      intro v hv
      by_cases hne : v = T.root
      · subst hne; exact isAncestor_self T T.root
      · have hlt := T.depth_parent_lt v hne
        exact isAncestor_of_isAncestor_parent T (ih (T.parent v) (by omega))
  exact h (T.depth v) v le_rfl

lemma isAncestor_trans (T : RootedTree V) {u v w : V}
    (huv : IsAncestor T u v) (hvw : IsAncestor T v w) : IsAncestor T u w := by
  rcases huv with ⟨k1, hk1⟩
  rcases hvw with ⟨k2, hk2⟩
  refine ⟨k1 + k2, ?_⟩
  rw [Function.iterate_add_apply, hk2, hk1]

lemma isAncestor_total (T : RootedTree V) {a b u : V}
    (ha : IsAncestor T a u) (hb : IsAncestor T b u) :
    IsAncestor T a b ∨ IsAncestor T b a := by
  rcases ha with ⟨k1, hk1⟩
  rcases hb with ⟨k2, hk2⟩
  by_cases h : k1 ≤ k2
  · right
    refine ⟨k2 - k1, ?_⟩
    rw [← hk1, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hk2]
  · left
    refine ⟨k1 - k2, ?_⟩
    rw [← hk2, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_not_ge h), hk1]

noncomputable instance instDecidableIsAncestor (T : RootedTree V) (u v : V) :
    Decidable (IsAncestor T u v) :=
  Classical.propDecidable _

/-- The subtree of `T` rooted at `v`. -/
noncomputable def subtree (T : RootedTree V) (v : V) : Finset V :=
  Finset.univ.filter (fun u => IsAncestor T v u)

/-- The set of direct children of `v` in `T`. -/
noncomputable def children (T : RootedTree V) (v : V) : Finset V :=
  Finset.univ.filter (fun c => c ≠ v ∧ T.parent c = v)

lemma mem_subtree_self (T : RootedTree V) (v : V) : v ∈ subtree T v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAncestor_self T v⟩

lemma subtree_root (T : RootedTree V) : subtree T T.root = Finset.univ := by
  ext v
  simp [subtree, isAncestor_root T v]

lemma depth_lt_of_mem_children (T : RootedTree V) {v c : V} (hc : c ∈ children T v) :
    T.depth v < T.depth c := by
  have hc' := (Finset.mem_filter.mp hc).2
  rw [← hc'.2]
  apply T.depth_parent_lt c
  intro hroot
  subst hroot
  rw [T.parent_root] at hc'
  exact hc'.1 hc'.2

lemma subtree_children_disjoint (T : RootedTree V) (v : V) {c₁ c₂ : V}
    (hc₁ : c₁ ∈ children T v) (hc₂ : c₂ ∈ children T v) (hne : c₁ ≠ c₂) :
    Disjoint (subtree T c₁) (subtree T c₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  have ha₁ := (Finset.mem_filter.mp hu₁).2
  have ha₂ := (Finset.mem_filter.mp hu₂).2
  have hc₁_p := (Finset.mem_filter.mp hc₁).2
  have hc₂_p := (Finset.mem_filter.mp hc₂).2
  rcases isAncestor_total T ha₁ ha₂ with h12 | h21
  · have h_anc := isAncestor_parent_of_ne T h12 hne
    rw [hc₂_p.2] at h_anc
    have h_le := depth_le_of_isAncestor T h_anc
    have h_lt := depth_lt_of_mem_children T hc₁
    omega
  · have h_anc := isAncestor_parent_of_ne T h21 hne.symm
    rw [hc₁_p.2] at h_anc
    have h_le := depth_le_of_isAncestor T h_anc
    have h_lt := depth_lt_of_mem_children T hc₂
    omega

lemma subtree_eq_insert_biUnion_children (T : RootedTree V) (v : V) :
    subtree T v = insert v ((children T v).biUnion (subtree T)) := by
  ext u
  simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_biUnion, children]
  constructor
  · rintro ⟨k, hk⟩
    by_cases huv : u = v
    · left; exact huv
    · right
      induction k generalizing u with
      | zero => exact absurd hk.symm (Ne.symm huv)
      | succ k ih =>
        by_cases hpu : T.parent u = v
        · exact ⟨u, ⟨huv, hpu⟩, isAncestor_self T u⟩
        · rw [Function.iterate_succ_apply] at hk
          obtain ⟨c, hc, hcu⟩ := ih (T.parent u) hk hpu
          exact ⟨c, hc, isAncestor_of_isAncestor_parent T hcu⟩
  · rintro (rfl | ⟨c, ⟨_, hpc⟩, hcu⟩)
    · exact isAncestor_self T u
    · exact isAncestor_trans T ⟨1, hpc⟩ hcu

lemma not_mem_biUnion_children_self (T : RootedTree V) (v : V) :
    v ∉ (children T v).biUnion (subtree T) := by
  simp only [Finset.mem_biUnion, subtree, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨c, hc, hcv⟩
  have h1 := depth_lt_of_mem_children T hc
  have h2 := depth_le_of_isAncestor T hcv
  omega

lemma sum_subtree_eq (T : RootedTree V) (w : V → ℝ) (v : V) :
    ∑ u ∈ subtree T v, w u = w v + ∑ c ∈ children T v, ∑ u ∈ subtree T c, w u := by
  rw [subtree_eq_insert_biUnion_children T v,
    Finset.sum_insert (not_mem_biUnion_children_self T v)]
  congr 1
  rw [Finset.sum_biUnion]
  intro c₁ hc₁ c₂ hc₂ hne
  exact subtree_children_disjoint T v hc₁ hc₂ hne

/-- The underlying undirected `SimpleGraph` of a `RootedTree`. -/
def toSimpleGraph (T : RootedTree V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (T.parent u = v ∨ T.parent v = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma not_adj_children_or_outside (T : RootedTree V) (v : V) :
    (∀ c₁ ∈ children T v, ∀ c₂ ∈ children T v, c₁ ≠ c₂ →
      ∀ x ∈ subtree T c₁, ∀ y ∈ subtree T c₂, ¬ (toSimpleGraph T).Adj x y) ∧
    (∀ c ∈ children T v, ∀ x ∈ subtree T c, ∀ y ∈ Finset.univ \ subtree T v,
      ¬ (toSimpleGraph T).Adj x y) := by
  have no_adj_diff : ∀ {a b : V}, IsAncestor T a b → a ≠ b →
      ∀ y : V, (toSimpleGraph T).Adj b y → IsAncestor T a y := by
    intro a b hab hne y hadj
    rcases hadj with ⟨hby, hpar | hpar⟩
    · rw [← hpar]
      exact isAncestor_parent_of_ne T hab hne
    · exact isAncestor_trans T hab ⟨1, hpar⟩
  constructor
  · intro c₁ hc₁ c₂ hc₂ hne x hx y hy hadj
    have hx_anc := (Finset.mem_filter.mp hx).2
    have hy_anc := (Finset.mem_filter.mp hy).2
    by_cases hxc : x = c₁
    · subst x
      rcases hadj with ⟨hxy, hpar | hpar⟩
      · have hc₁_p := (Finset.mem_filter.mp hc₁).2.2
        rw [hc₁_p] at hpar
        subst hpar
        have h1 := depth_lt_of_mem_children T hc₂
        have h2 := depth_le_of_isAncestor T hy_anc
        omega
      · have : IsAncestor T c₁ y := ⟨1, hpar⟩
        have hdisj := subtree_children_disjoint T v hc₁ hc₂ hne
        exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩) hy
    · have := no_adj_diff hx_anc (Ne.symm hxc) y hadj
      have hdisj := subtree_children_disjoint T v hc₁ hc₂ hne
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩) hy
  · intro c hc x hx y hy hadj
    have hx_anc := (Finset.mem_filter.mp hx).2
    have hy_not := (Finset.mem_sdiff.mp hy).2
    have hx_v : IsAncestor T v x := isAncestor_trans T ⟨1, (Finset.mem_filter.mp hc).2.2⟩ hx_anc
    have hxv : x ≠ v := by
      intro heq; subst heq
      have h1 := depth_lt_of_mem_children T hc
      have h2 := depth_le_of_isAncestor T hx_anc
      omega
    have hy_v : IsAncestor T v y := no_adj_diff hx_v hxv.symm y hadj
    exact hy_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_v⟩)

/-- **Weighted Tree Centroid Theorem**: For any rooted tree `T` on `V` and nonnegative vertex
weights `w : V → ℝ` summing to `W`, there exists a centroid vertex `v : V` such that every
connected component of `V \ {v}` (the child subtrees and the complement of `subtree T v`) has
weight `≤ W / 2`. -/
theorem weighted_tree_centroid (T : RootedTree V) (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) :
    ∃ v : V,
      (∀ c ∈ children T v, ∑ u ∈ subtree T c, w u ≤ (∑ u, w u) / 2) ∧
      (∑ u ∈ Finset.univ \ subtree T v, w u ≤ (∑ u, w u) / 2) := by
  let W := ∑ u, w u
  let S := Finset.univ.filter (fun v : V => W / 2 ≤ ∑ u ∈ subtree T v, w u)
  have hS_ne : S.Nonempty := by
    refine ⟨T.root, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [subtree_root]
    have hW_nonneg : 0 ≤ W := Finset.sum_nonneg (fun u _ => hw u)
    linarith
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image S T.depth hS_ne
  have hv_ge : W / 2 ≤ ∑ u ∈ subtree T v, w u := (Finset.mem_filter.mp hv_mem).2
  refine ⟨v, ?_, ?_⟩
  · intro c hc
    by_contra hlt
    push Not at hlt
    have hc_mem : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hlt⟩
    have hle := hv_max c hc_mem
    have hlt_depth := depth_lt_of_mem_children T hc
    omega
  · have h_split : ∑ u ∈ subtree T v, w u + ∑ u ∈ Finset.univ \ subtree T v, w u = W := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    linarith

/-- **Weighted Tree Separator Theorem**: For any rooted tree `T` on `V` and nonnegative vertex
weights `w : V → ℝ` summing to `W`, there exists a single vertex `v : V` and a partition `A, B` of
`V \ {v}` with no tree edges between `A` and `B` such that `w(A) ≤ (2/3) * W` and
`w(B) ≤ (2/3) * W`. -/
theorem weighted_tree_separator (T : RootedTree V) (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) :
    ∃ (v : V) (A B : Finset V),
      Disjoint A B ∧ v ∉ A ∧ v ∉ B ∧
      insert v (A ∪ B) = Finset.univ ∧
      (∀ x ∈ A, ∀ y ∈ B, ¬ (toSimpleGraph T).Adj x y) ∧
      (∑ u ∈ A, w u ≤ 2 / 3 * ∑ u, w u) ∧
      (∑ u ∈ B, w u ≤ 2 / 3 * ∑ u, w u) := by
  obtain ⟨v, hv_child, hv_out⟩ := weighted_tree_centroid T w hw
  let W := ∑ u, w u
  have hW : 0 ≤ W := Finset.sum_nonneg (fun u _ => hw u)
  let ι := Option (children T v)
  let comp : ι → Finset V := fun
    | none => Finset.univ \ subtree T v
    | some c => subtree T c.1
  let f : ι → ℝ := fun i => ∑ u ∈ comp i, w u
  have hf_nonneg : ∀ i, 0 ≤ f i := fun i => Finset.sum_nonneg (fun u _ => hw u)
  have hf_half : ∀ i, f i ≤ W / 2 := by
    rintro (_ | ⟨c, hc⟩)
    · exact hv_out
    · exact hv_child c hc
  have h_comp_disj : ∀ i j : ι, i ≠ j → Disjoint (comp i) (comp j) := by
    rintro (_ | ⟨c₁, hc₁⟩) (_ | ⟨c₂, hc₂⟩) hne
    · exact absurd rfl hne
    · rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      have hu_sub : u ∈ subtree T v := by
        have := (Finset.mem_filter.mp hu₂).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          isAncestor_trans T ⟨1, (Finset.mem_filter.mp hc₂).2.2⟩ this⟩
      exact (Finset.mem_sdiff.mp hu₁).2 hu_sub
    · rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      have hu_sub : u ∈ subtree T v := by
        have := (Finset.mem_filter.mp hu₁).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          isAncestor_trans T ⟨1, (Finset.mem_filter.mp hc₁).2.2⟩ this⟩
      exact (Finset.mem_sdiff.mp hu₂).2 hu_sub
    · exact subtree_children_disjoint T v hc₁ hc₂ (fun h => hne (by subst h; rfl))
  have h_comp_union : Finset.univ.biUnion comp = Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨_ | c, hu⟩
      · refine ⟨fun huv => ?_, trivial⟩
        subst huv
        exact (Finset.mem_sdiff.mp hu).2 (mem_subtree_self T u)
      · refine ⟨fun huv => ?_, trivial⟩
        subst huv
        have h1 := depth_lt_of_mem_children T c.2
        have h2 := depth_le_of_isAncestor T (Finset.mem_filter.mp hu).2
        omega
    · rintro ⟨huv, _⟩
      by_cases hu_sub : u ∈ subtree T v
      · have hu_mem := subtree_eq_insert_biUnion_children T v ▸ hu_sub
        rcases Finset.mem_insert.mp hu_mem with rfl | h_bi
        · exact absurd rfl huv
        · obtain ⟨c, hc, huc⟩ := Finset.mem_biUnion.mp h_bi
          exact ⟨some ⟨c, hc⟩, huc⟩
      · exact ⟨none, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_sub⟩⟩
  have hf_sum : ∑ i, f i ≤ W := by
    have h_eq : ∑ i : ι, f i = ∑ u ∈ Finset.univ.erase v, w u := by
      rw [← h_comp_union, Finset.sum_biUnion]
      intro i _ j _ hne
      exact h_comp_disj i j hne
    rw [h_eq]
    have h_le : Finset.univ.erase v ⊆ Finset.univ := Finset.erase_subset v Finset.univ
    exact Finset.sum_le_sum_of_subset_of_nonneg h_le (fun u _ _ => hw u)
  obtain ⟨I, hI_le, hI_rem⟩ := two_bin_partition f W hW hf_nonneg hf_half hf_sum
  let A := I.biUnion comp
  let B := (Finset.univ \ I).biUnion comp
  refine ⟨v, A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro u huA huB
    obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp huA
    obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp huB
    have hne : i ≠ j := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    exact Finset.disjoint_left.mp (h_comp_disj i j hne) hui huj
  · intro hvA
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvA
    have hv_mem : v ∈ Finset.univ.erase v := h_comp_union ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩
    exact (Finset.mem_erase.mp hv_mem).1 rfl
  · intro hvB
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvB
    have hv_mem : v ∈ Finset.univ.erase v := h_comp_union ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩
    exact (Finset.mem_erase.mp hv_mem).1 rfl
  · ext u
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases huv : u = v
    · left; exact huv
    · right
      have hu_er : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩
      rw [← h_comp_union] at hu_er
      obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu_er
      by_cases hi : i ∈ I
      · left; exact Finset.mem_biUnion.mpr ⟨i, hi, hui⟩
      · right; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, hui⟩
  · intro x hx y hy hadj
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
    have hne : i ≠ j := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    have hno := not_adj_children_or_outside T v
    rcases i with _ | ⟨c₁, hc₁⟩ <;> rcases j with _ | ⟨c₂, hc₂⟩
    · exact absurd rfl hne
    · exact hno.2 c₂ hc₂ y hyj x hxi hadj.symm
    · exact hno.2 c₁ hc₁ x hxi y hyj hadj
    · exact hno.1 c₁ hc₁ c₂ hc₂ (fun h => hne (by subst h; rfl)) x hxi y hyj hadj
  · have h_sumA : ∑ u ∈ A, w u = ∑ i ∈ I, f i := by
      rw [Finset.sum_biUnion]
      intro i _ j _ hne; exact h_comp_disj i j hne
    rw [h_sumA]; exact hI_le
  · have h_sumB : ∑ u ∈ B, w u = ∑ i ∈ Finset.univ \ I, f i := by
      rw [Finset.sum_biUnion]
      intro i _ j _ hne; exact h_comp_disj i j hne
    rw [h_sumB]; exact hI_rem

end RootedTree

section FundamentalCycle

universe u

/-- A planar graph `G` equipped with a spanning tree of radius `r` and its dual face-tree `T*`
(of maximum degree `≤ 3`), where each dual face `f` has `≤ 3` boundary vertices and a
fundamental cycle `cycle f` of size `≤ 2 * r + 1` separating `side f` from the exterior. -/
structure PlanarDualSystem {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) where
  F : Type u
  [instFintypeF : Fintype F]
  [instDecidableEqF : DecidableEq F]
  dualTree : RootedTree F
  faceVerts : F → Finset V
  faceVerts_card : ∀ f, (faceVerts f).card ≤ 3
  cycle : F → Finset V
  cycle_card : ∀ f, (cycle f).card ≤ 2 * r + 1
  side : F → Finset V
  side_root : side dualTree.root = Finset.univ
  side_disjoint_cycle : ∀ f, Disjoint (side f) (cycle f)
  side_child_subset : ∀ f c, c ∈ children dualTree f → side c ⊆ side f
  side_children_disjoint : ∀ f c₁ c₂,
    c₁ ∈ children dualTree f → c₂ ∈ children dualTree f → c₁ ≠ c₂ →
    Disjoint (side c₁) (side c₂)
  side_cover_at_face : ∀ f,
    side f ⊆ faceVerts f ∪ (children dualTree f).biUnion side
  sep_at_face : ∀ f, ∀ u ∈ side f, ∀ v ∈ Finset.univ \ (side f ∪ cycle f), ¬ G.Adj u v
  sep_between_children : ∀ f c₁ c₂,
    c₁ ∈ children dualTree f → c₂ ∈ children dualTree f → c₁ ≠ c₂ →
    ∀ u ∈ side c₁, ∀ v ∈ side c₂, ¬ G.Adj u v
  sep_child_outside : ∀ f c, c ∈ children dualTree f →
    ∀ u ∈ side c, ∀ v ∈ Finset.univ \ side f, ¬ G.Adj u v

attribute [instance] PlanarDualSystem.instFintypeF PlanarDualSystem.instDecidableEqF

/-- **Lipton-Tarjan Fundamental-Cycle Separator Lemma**: Given a planar graph `G` with a
`PlanarDualSystem G r` (`r ≥ 1`) and nonnegative vertex weights `w : V → ℝ` summing to `W`, there
exists a separator `C` of size `≤ 2 * r + 1` partitioning `V \ C` into `A` and `B` with no edges
between `A` and `B` and `w(A), w(B) ≤ (2 / 3) * W`. -/
theorem fundamental_cycle_separator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (hr : 1 ≤ r) (P : PlanarDualSystem G r)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ (A B C : Finset V),
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A ∪ B ∪ C = Finset.univ ∧
      C.card ≤ 2 * r + 1 ∧
      (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) ∧
      (∑ u ∈ A, w u ≤ 2 / 3 * ∑ u, w u) ∧
      (∑ u ∈ B, w u ≤ 2 / 3 * ∑ u, w u) := by
  let W := ∑ u, w u
  have hW : 0 ≤ W := Finset.sum_nonneg (fun u _ => hw u)
  by_cases hW0 : W = 0
  · refine ⟨Finset.univ, ∅, ∅, by simp, by simp, by simp, by simp, by simp, ?_, ?_, ?_⟩
    · intro _ _ _ h; simp at h
    · change W ≤ 2 / 3 * W; linarith
    · simp; linarith
  · have hW_pos : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
    let S := Finset.univ.filter (fun f : P.F => 2 / 3 * W < ∑ u ∈ P.side f, w u)
    have hS_ne : S.Nonempty := by
      refine ⟨P.dualTree.root, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [P.side_root]
      change 2 / 3 * W < W
      linarith
    obtain ⟨f, hf_mem, hf_max⟩ := Finset.exists_max_image S P.dualTree.depth hS_ne
    have hf_gt : 2 / 3 * W < ∑ u ∈ P.side f, w u := (Finset.mem_filter.mp hf_mem).2
    have hchild_le : ∀ c ∈ children P.dualTree f, ∑ u ∈ P.side c, w u ≤ 2 / 3 * W := by
      intro c hc
      by_contra hgt
      push Not at hgt
      have hc_mem : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hle := hf_max c hc_mem
      have hlt := depth_lt_of_mem_children P.dualTree hc
      omega
    by_cases h_big_child : ∃ c ∈ children P.dualTree f, 1 / 3 * W ≤ ∑ u ∈ P.side c, w u
    · rcases h_big_child with ⟨c, hc, hc_ge⟩
      let A := P.side c
      let C := P.cycle c
      let B := Finset.univ \ (A ∪ C)
      refine ⟨A, B, C, disjoint_sdiff_self_right.mono_left Finset.subset_union_left,
        P.side_disjoint_cycle c, disjoint_sdiff_self_left.mono_right Finset.subset_union_right,
        ?_, P.cycle_card c, P.sep_at_face c, hchild_le c hc, ?_⟩
      · ext u
        simp only [A, B, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
        tauto
      · have h_sub : B ⊆ Finset.univ \ A := by
          intro u hu
          have := Finset.mem_sdiff.mp hu
          exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_union_left C h)⟩
        have h_sum_le : ∑ u ∈ B, w u ≤ ∑ u ∈ Finset.univ \ A, w u :=
          Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun u _ _ => hw u)
        have h_split : ∑ u ∈ A, w u + ∑ u ∈ Finset.univ \ A, w u = W := by
          rw [← Finset.sum_union disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset (Finset.subset_univ A)]
        linarith
    · push Not at h_big_child
      let C := P.faceVerts f
      let ι := Option (children P.dualTree f)
      let comp : ι → Finset V := fun
        | none => (Finset.univ \ P.side f) \ C
        | some c => P.side c.1 \ C
      let g : ι → ℝ := fun i => ∑ u ∈ comp i, w u
      have hg_nonneg : ∀ i, 0 ≤ g i := fun i => Finset.sum_nonneg (fun u _ => hw u)
      have hg_half : ∀ i, g i ≤ W / 2 := by
        rintro (_ | ⟨c, hc⟩)
        · have h1 : ∑ u ∈ (Finset.univ \ P.side f) \ C, w u ≤ ∑ u ∈ Finset.univ \ P.side f, w u :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun u _ _ => hw u)
          have h_split : ∑ u ∈ P.side f, w u + ∑ u ∈ Finset.univ \ P.side f, w u = W := by
            rw [← Finset.sum_union disjoint_sdiff_self_right,
              Finset.union_sdiff_of_subset (Finset.subset_univ _)]
          linarith
        · have h1 : ∑ u ∈ P.side c \ C, w u ≤ ∑ u ∈ P.side c, w u :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun u _ _ => hw u)
          linarith [h_big_child c hc]
      have h_comp_disj : ∀ i j : ι, i ≠ j → Disjoint (comp i) (comp j) := by
        rintro (_ | ⟨c₁, hc₁⟩) (_ | ⟨c₂, hc₂⟩) hne
        · exact absurd rfl hne
        · rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          have h2 := P.side_child_subset f c₂ hc₂ (Finset.mem_sdiff.mp hu₂).1
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₁).1).2 h2
        · rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          have h1 := P.side_child_subset f c₁ hc₁ (Finset.mem_sdiff.mp hu₁).1
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₂).1).2 h1
        · exact (P.side_children_disjoint f c₁ c₂ hc₁ hc₂ (fun h => hne (by subst h; rfl))).mono
            Finset.sdiff_subset Finset.sdiff_subset
      have h_comp_union : Finset.univ.biUnion comp = Finset.univ \ C := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_ | ⟨c, _⟩, hu⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hu).2⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hu).2⟩
        · intro hu
          have huC := (Finset.mem_sdiff.mp hu).2
          by_cases hu_side : u ∈ P.side f
          · have hcov := P.side_cover_at_face f hu_side
            rcases Finset.mem_union.mp hcov with huF | hbi
            · exact absurd huF huC
            · obtain ⟨c, hc, huc⟩ := Finset.mem_biUnion.mp hbi
              exact ⟨some ⟨c, hc⟩, Finset.mem_sdiff.mpr ⟨huc, huC⟩⟩
          · exact ⟨none, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_side⟩, huC⟩⟩
      have hg_sum : ∑ i, g i ≤ W := by
        have h_eq : ∑ i : ι, g i = ∑ u ∈ Finset.univ \ C, w u := by
          rw [← h_comp_union, Finset.sum_biUnion]
          intro i _ j _ hne; exact h_comp_disj i j hne
        rw [h_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun u _ _ => hw u)
      obtain ⟨I, hI_le, hI_rem⟩ := two_bin_partition g W hW hg_nonneg hg_half hg_sum
      let A := I.biUnion comp
      let B := (Finset.univ \ I).biUnion comp
      refine ⟨A, B, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro u huA huB
        obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp huA
        obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp huB
        have hne : i ≠ j := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
        exact Finset.disjoint_left.mp (h_comp_disj i j hne) hui huj
      · rw [Finset.disjoint_left]
        intro u huA huC
        obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huA
        have hu_sdiff : u ∈ Finset.univ \ C := h_comp_union ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hui⟩
        exact (Finset.mem_sdiff.mp hu_sdiff).2 huC
      · rw [Finset.disjoint_left]
        intro u huB huC
        obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huB
        have hu_sdiff : u ∈ Finset.univ \ C := h_comp_union ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hui⟩
        exact (Finset.mem_sdiff.mp hu_sdiff).2 huC
      · ext u
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases huC : u ∈ C
        · right; exact huC
        · left
          have hu_sdiff : u ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huC⟩
          rw [← h_comp_union] at hu_sdiff
          obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu_sdiff
          by_cases hi : i ∈ I
          · left; exact Finset.mem_biUnion.mpr ⟨i, hi, hui⟩
          · right; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, hui⟩
      · have := P.faceVerts_card f; change (P.faceVerts f).card ≤ 2 * r + 1; omega
      · intro x hx y hy hadj
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
        have hne : i ≠ j := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
        rcases i with _ | ⟨c₁, hc₁⟩ <;> rcases j with _ | ⟨c₂, hc₂⟩
        · exact absurd rfl hne
        · exact P.sep_child_outside f c₂ hc₂
            y (Finset.mem_sdiff.mp hyj).1 x (Finset.mem_sdiff.mp hxi).1 hadj.symm
        · exact P.sep_child_outside f c₁ hc₁
            x (Finset.mem_sdiff.mp hxi).1 y (Finset.mem_sdiff.mp hyj).1 hadj
        · exact P.sep_between_children f c₁ c₂ hc₁ hc₂ (fun h => hne (by subst h; rfl))
            x (Finset.mem_sdiff.mp hxi).1 y (Finset.mem_sdiff.mp hyj).1 hadj
      · have h_sumA : ∑ u ∈ A, w u = ∑ i ∈ I, g i := by
          rw [Finset.sum_biUnion]
          intro i _ j _ hne; exact h_comp_disj i j hne
        rw [h_sumA]; exact hI_le
      · have h_sumB : ∑ u ∈ B, w u = ∑ i ∈ Finset.univ \ I, g i := by
          rw [Finset.sum_biUnion]
          intro i _ j _ hne; exact h_comp_disj i j hne
        rw [h_sumB]; exact hI_rem

end FundamentalCycle

section BFSLayering

/-- The induced subgraph of `G` on `{v : V // P v}`. -/
def inducePred {V : Type*} (G : SimpleGraph V) (P : V → Prop) : SimpleGraph {v : V // P v} where
  Adj u v := G.Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

open Classical in
/-- A BFS layering of a planar graph `G` with level function `level : V → ℕ` such that edges
only connect adjacent levels, and every contiguous level-slice (with earlier levels contracted to
a root) admits a `PlanarDualSystem` of radius `r` equal to the slice depth. -/
structure BFSLayering {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  level : V → ℕ
  root_level_card : (Finset.univ.filter (fun v => level v = 0)).card ≤ 1
  adj_level_diff : ∀ u v, G.Adj u v → level u ≤ level v + 1 ∧ level v ≤ level u + 1
  slice_planar : ∀ (lo : Option ℕ) (hi : ℕ),
    let r := Option.elim lo (hi - 1) (fun l₀ => hi - l₀ - 1)
    let P := fun v : V => Option.elim lo True (fun l₀ => l₀ < level v) ∧ level v < hi
    (Finset.univ.filter P).Nonempty →
    PlanarDualSystem (inducePred G P) r

private lemma ceil_sqrt_bound (m : ℕ) (hm : 1 ≤ m) :
    let d := Nat.ceil (Real.sqrt m)
    (m : ℝ) / d + d - 1 ≤ 2 * Real.sqrt m - 1 / 2 := by
  intro d
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hd_ge : Real.sqrt m ≤ d := Nat.le_ceil _
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le hsqrt_pos hd_ge
  have hsq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (le_of_lt hm_pos)
  have h_diff_sq : 2 * ((d : ℝ) - Real.sqrt m) ^ 2 ≤ d := by
    rcases Nat.lt_or_ge d 2 with hd_lt | hd_ge2
    · have hd_eq1 : d = 1 := by
        have : 1 ≤ d := Nat.ceil_pos.mpr hsqrt_pos
        omega
      have hm_le1 : m ≤ 1 := by
        have : Real.sqrt m ≤ 1 := by simpa [hd_eq1] using hd_ge
        have : (Real.sqrt m) ^ 2 ≤ 1 ^ 2 := by nlinarith
        rw [hsq] at this
        exact_mod_cast this
      have hm_eq1 : m = 1 := by omega
      simp [hd_eq1, hm_eq1]
    · have h_lt1 : (d : ℝ) - Real.sqrt m < 1 := by
        have := Nat.ceil_lt_add_one (Real.sqrt_nonneg m)
        change (d : ℝ) < Real.sqrt m + 1 at this
        linarith
      have h_nonneg : 0 ≤ (d : ℝ) - Real.sqrt m := sub_nonneg.mpr hd_ge
      have h_sq_lt1 : ((d : ℝ) - Real.sqrt m) ^ 2 < 1 := by nlinarith
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd_ge2
      linarith
  have h_alg : (m : ℝ) / d + d - 1 - (2 * Real.sqrt m - 1 / 2) =
      (((d : ℝ) - Real.sqrt m) ^ 2 - d / 2) / d := by
    nth_rw 1 [← hsq]
    field_simp
    ring
  have h_num_le : ((d : ℝ) - Real.sqrt m) ^ 2 - (d : ℝ) / 2 ≤ 0 := by linarith
  have h_div_le : (((d : ℝ) - Real.sqrt m) ^ 2 - (d : ℝ) / 2) / d ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h_num_le (le_of_lt hd_pos)
  linarith

private lemma sqrt_sum_le {a b n : ℕ} (hab : a + b = n) :
    Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * n) := by
  have ha : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hb : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have h_sq : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 2 * (n : ℝ) := by
    have h1 : (Real.sqrt a - Real.sqrt b) ^ 2 ≥ 0 := sq_nonneg _
    have ha2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt (Nat.cast_nonneg a)
    have hb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt (Nat.cast_nonneg b)
    have h_ab : (a : ℝ) + b = n := by exact_mod_cast hab
    nlinarith
  rw [← Real.sqrt_sq (add_nonneg ha hb)]
  apply Real.sqrt_le_sqrt
  exact_mod_cast h_sq

private lemma four_part_build_ok {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (part : Fin 4 → Finset V) (C : Finset V)
    (h_part_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (part i) (part j))
    (h_part_disj_C : ∀ i : Fin 4, Disjoint (part i) C)
    (h_no_edge_part : ∀ i j : Fin 4, i ≠ j → ∀ u ∈ part i, ∀ v ∈ part j, ¬ G.Adj u v)
    (h_cover_all : (Finset.univ : Finset (Fin 4)).biUnion part ∪ C = Finset.univ)
    (I : Finset (Fin 4)) :
    Disjoint (I.biUnion part) ((Finset.univ \ I).biUnion part) ∧
    Disjoint (I.biUnion part) C ∧
    Disjoint ((Finset.univ \ I).biUnion part) C ∧
    I.biUnion part ∪ (Finset.univ \ I).biUnion part ∪ C = Finset.univ ∧
    (∀ u ∈ I.biUnion part, ∀ v ∈ (Finset.univ \ I).biUnion part, ¬ G.Adj u v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro u huA huB
    obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp huA
    obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp huB
    have hij : i ≠ j := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    exact Finset.disjoint_left.mp (h_part_disj i j hij) hui huj
  · rw [Finset.disjoint_left]
    intro u huA huC
    obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huA
    exact Finset.disjoint_left.mp (h_part_disj_C i) hui huC
  · rw [Finset.disjoint_left]
    intro u huB huC
    obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huB
    exact Finset.disjoint_left.mp (h_part_disj_C i) hui huC
  · rw [← h_cover_all]
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ((⟨i, _, hi⟩ | ⟨i, _, hi⟩) | hC)
      · left; exact ⟨i, hi⟩
      · left; exact ⟨i, hi⟩
      · right; exact hC
    · rintro (⟨i, hi⟩ | hC)
      · by_cases hiI : i ∈ I
        · left; left; exact ⟨i, hiI, hi⟩
        · left; right; exact ⟨i, hiI, hi⟩
      · right; exact hC
  · intro u hu v hv
    obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv
    have hij : i ≠ j := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    exact h_no_edge_part i j hij u hui v hvj

open Classical in
/-- **Lipton-Tarjan Planar Separator Theorem**: For any planar graph `G` on `n = Fintype.card V ≥ 1`
vertices admitting a `BFSLayering G`, there exists a partition `(A, B, C)` of `V` with no edges
between `A` and `B`, `|A|, |B| ≤ (2 / 3) * n`, and `|C| ≤ 2 * √(2 * n)`. -/
theorem lipton_tarjan_planar_separator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : BFSLayering G) (hn : 1 ≤ Fintype.card V) :
    ∃ (A B C : Finset V),
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A ∪ B ∪ C = Finset.univ ∧
      (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) ∧
      (A.card : ℝ) ≤ 2 / 3 * Fintype.card V ∧
      (B.card : ℝ) ≤ 2 / 3 * Fintype.card V ∧
      (C.card : ℝ) ≤ 2 * Real.sqrt (2 * Fintype.card V) := by
  let n := Fintype.card V
  by_cases hn2 : n ≤ 2
  · refine ⟨∅, ∅, Finset.univ, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
    · intro _ h; simp at h
    · simp
    · simp
    · rw [Finset.card_univ]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn2r : (n : ℝ) ≤ 2 := by exact_mod_cast hn2
      have hsq : (n : ℝ) ^ 2 ≤ 8 * n := by nlinarith
      have hsq2 : (n : ℝ) ≤ 2 * Real.sqrt (2 * n) := by
        conv_lhs => rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ n)]
        have : 2 * Real.sqrt (2 * n) = Real.sqrt (8 * n) := by
          conv_rhs => rw [show (8 * (n : ℝ)) = 2 ^ 2 * (2 * n) by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [this]
        exact Real.sqrt_le_sqrt hsq
      exact hsq2
  · have hn3 : 3 ≤ n := by omega
    let lv : ℕ → Finset V := fun k => Finset.univ.filter (fun v => L.level v = k)
    let h_max : ℕ := Finset.univ.sup L.level
    have h_le_max : ∀ v : V, L.level v ≤ h_max := fun v => Finset.le_sup (Finset.mem_univ v)
    let pref : ℕ → ℕ := fun k => ∑ i ∈ Finset.range (k + 1), (lv i).card
    have h_pref_max : pref h_max = n := by
      have h_eq : Finset.univ = (Finset.range (h_max + 1)).biUnion lv := by
        ext v
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, lv, Finset.mem_filter,
          true_and, true_iff]
        exact ⟨L.level v, Nat.lt_succ_of_le (h_le_max v), rfl⟩
      rw [show n = (Finset.univ : Finset V).card from rfl, h_eq, Finset.card_biUnion]
      intro i _ j _ hij
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hvi hvj
      exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
    let S_mid := (Finset.range (h_max + 1)).filter (fun k => n < 2 * pref k)
    have hS_mid_ne : S_mid.Nonempty := ⟨h_max, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩
    obtain ⟨l₁, hl₁_mem, hl₁_min⟩ := Finset.exists_min_image S_mid id hS_mid_ne
    have hl₁_gt : n < 2 * pref l₁ := (Finset.mem_filter.mp hl₁_mem).2
    have hl₁_range : l₁ ≤ h_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl₁_mem).1)
    have hl₁_pos : 1 ≤ l₁ := by
      by_contra h0
      have hl0 : l₁ = 0 := by omega
      rw [hl0] at hl₁_gt
      have hp0 : pref 0 = (lv 0).card := by simp [pref]
      have hlv0 := L.root_level_card
      change (lv 0).card ≤ 1 at hlv0
      omega
    have h_below_le : 2 * pref (l₁ - 1) ≤ n := by
      by_contra hgt
      have h_mem : l₁ - 1 ∈ S_mid := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega⟩
      have := hl₁_min (l₁ - 1) h_mem
      dsimp only [id] at this
      omega
    have h_pref_split : pref l₁ = pref (l₁ - 1) + (lv l₁).card := by
      simp only [pref]
      rw [show l₁ + 1 = (l₁ - 1 + 1) + 1 by omega, Finset.sum_range_succ,
        show l₁ - 1 + 1 = l₁ by omega]
    by_cases h_mid_small : ((lv l₁).card : ℝ) ≤ 2 * Real.sqrt (2 * n)
    · -- Case 1: The middle level `lv l₁` itself is small enough to be the separator!
      let A := (Finset.range l₁).biUnion lv
      let C := lv l₁
      let B := Finset.univ \ (A ∪ C)
      refine ⟨A, B, C, disjoint_sdiff_self_right.mono_left Finset.subset_union_left,
        ?_, disjoint_sdiff_self_left.mono_right Finset.subset_union_right, ?_, ?_, ?_, ?_, h_mid_small⟩
      · rw [Finset.disjoint_left]
        intro u huA huC
        obtain ⟨k, hk, huk⟩ := Finset.mem_biUnion.mp huA
        have h1 := (Finset.mem_filter.mp huk).2
        have h2 := (Finset.mem_filter.mp huC).2
        rw [Finset.mem_range] at hk
        omega
      · ext u
        simp only [A, B, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
        tauto
      · intro u hu v hv hadj
        obtain ⟨k, hk, huk⟩ := Finset.mem_biUnion.mp hu
        have hu_lv : L.level u = k := (Finset.mem_filter.mp huk).2
        have hk_lt : k < l₁ := Finset.mem_range.mp hk
        have hv_not := (Finset.mem_sdiff.mp hv).2
        have hv_gt : l₁ < L.level v := by
          by_contra hle
          push Not at hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact hv_not (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨L.level v, Finset.mem_range.mpr hlt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩))
          · exact hv_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
        have hdiff := (L.adj_level_diff u v hadj).2
        omega
      · have hA_card : A.card = pref (l₁ - 1) := by
          rw [Finset.card_biUnion]
          · simp only [pref]; conv_lhs => rw [show l₁ = l₁ - 1 + 1 by omega]
          · intro i _ j _ hij
            dsimp [Function.onFun]
            rw [Finset.disjoint_left]
            intro u hui huj
            exact hij ((Finset.mem_filter.mp hui).2.symm.trans (Finset.mem_filter.mp huj).2)
        rw [hA_card]
        have : (pref (l₁ - 1) : ℝ) ≤ n / 2 := by
          have : (2 * pref (l₁ - 1) : ℝ) ≤ n := by exact_mod_cast h_below_le
          linarith
        linarith
      · have hAC_card : (A ∪ C).card = pref l₁ := by
          have hdisj : Disjoint A C := by
            rw [Finset.disjoint_left]
            intro u huA huC
            obtain ⟨k, hk, huk⟩ := Finset.mem_biUnion.mp huA
            have h1 := (Finset.mem_filter.mp huk).2
            have h2 := (Finset.mem_filter.mp huC).2
            rw [Finset.mem_range] at hk
            omega
          rw [Finset.card_union_of_disjoint hdisj]
          have hA_card : A.card = pref (l₁ - 1) := by
            rw [Finset.card_biUnion]
            · simp only [pref]; conv_lhs => rw [show l₁ = l₁ - 1 + 1 by omega]
            · intro i _ j _ hij
              dsimp [Function.onFun]
              rw [Finset.disjoint_left]
              intro u hui huj
              exact hij ((Finset.mem_filter.mp hui).2.symm.trans (Finset.mem_filter.mp huj).2)
          have hC_eq : C.card = (lv l₁).card := rfl
          omega
        have hB_card : B.card = n - pref l₁ := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hAC_card]
        rw [hB_card]
        have h1 : pref l₁ ≤ n := by
          calc pref l₁ ≤ pref h_max := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
            _ = n := h_pref_max
        have h2 : ((n - pref l₁ : ℕ) : ℝ) = (n : ℝ) - pref l₁ := by rw [Nat.cast_sub h1]
        have h3 : (n : ℝ) < 2 * pref l₁ := by exact_mod_cast hl₁_gt
        rw [h2]
        linarith
    · -- Case 2: `(lv l₁).card > 2 * √(2 * n)`
      push Not at h_mid_small
      let n₁' := pref (l₁ - 1)
      let n₂ := n - pref l₁
      have h_pref_le : pref l₁ ≤ n := by
        calc pref l₁ ≤ pref h_max := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          _ = n := h_pref_max
      have hn_split : n₁' + (lv l₁).card + n₂ = n := by omega
      have h_n'_lt : (n₁' : ℝ) + n₂ < n - 2 * Real.sqrt (2 * n) := by
        have h1 : (n₁' : ℝ) + (lv l₁).card + n₂ = n := by exact_mod_cast hn_split
        linarith
      have h_sqrt_slack : 2 * Real.sqrt n₁' + 2 * Real.sqrt n₂ < 2 * Real.sqrt (2 * n) - 4 := by
        have h_sum_le := sqrt_sum_le (a := n₁') (b := n₂) (n := n₁' + n₂) rfl
        have h_sq_lt : 2 * ((n₁' : ℝ) + n₂) < (Real.sqrt (2 * n) - 2) ^ 2 := by
          have hsq : Real.sqrt (2 * n) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
          nlinarith
        have h_sqrt_ge2 : 2 ≤ Real.sqrt (2 * n) := by
          conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          apply Real.sqrt_le_sqrt
          have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
          linarith
        have h_lt_sqrt : Real.sqrt (2 * (n₁' + n₂ : ℕ)) < Real.sqrt (2 * n) - 2 := by
          rw [← Real.sqrt_sq (by linarith : 0 ≤ Real.sqrt (2 * n) - 2)]
          have h_cast : (2 * ((n₁' + n₂ : ℕ) : ℝ)) = 2 * ((n₁' : ℝ) + n₂) := by push_cast; ring
          rw [h_cast]
          exact Real.sqrt_lt_sqrt (by positivity) h_sq_lt
        linarith
      -- Lower cut: `lo : Option ℕ`, `cut₁ : Finset V`, `cost₁ = cut₁.card + 2 * (l₁ - lo_val)`
      let d₁ := Nat.ceil (Real.sqrt n₁')
      have h_lower : ∃ (lo : Option ℕ) (cut₁ : Finset V) (cost₁ : ℕ),
          (match lo with
            | none => cut₁ = ∅ ∧ cost₁ = 2 * l₁
            | some l₀ => l₀ < l₁ ∧ cut₁ = lv l₀ ∧ cost₁ = cut₁.card + 2 * (l₁ - l₀)) ∧
          (cost₁ : ℝ) ≤ 2 * Real.sqrt n₁' + 2 := by
        by_cases hl₁_le : l₁ ≤ d₁
        · refine ⟨none, ∅, 2 * l₁, ⟨rfl, rfl⟩, ?_⟩
          have hd_lt : (d₁ : ℝ) < Real.sqrt n₁' + 1 := by
            by_cases hn10 : n₁' = 0
            · simp [d₁, hn10]
            · exact Nat.ceil_lt_add_one (Real.sqrt_nonneg n₁')
          have h1 : (l₁ : ℝ) ≤ d₁ := by exact_mod_cast hl₁_le
          have h2 : ((2 * l₁ : ℕ) : ℝ) = 2 * (l₁ : ℝ) := by push_cast; ring
          linarith
        · have hl₁_gt_d : d₁ < l₁ := by omega
          by_cases hn10 : n₁' = 0
          · have hd0 : d₁ = 0 := by simp [d₁, hn10]
            have h_lv_0 : (lv (l₁ - 1)).card = 0 := by
              have h_in : l₁ - 1 ∈ Finset.range (l₁ - 1 + 1) := Finset.mem_range.mpr (by omega)
              have := Finset.single_le_sum (fun i _ => Nat.zero_le (lv i).card) h_in
              change (lv (l₁ - 1)).card ≤ n₁' at this
              omega
            refine ⟨some (l₁ - 1), lv (l₁ - 1), 2, ⟨by omega, rfl, by omega⟩, ?_⟩
            simp [hn10]
          · have hn1_pos : 1 ≤ n₁' := Nat.pos_of_ne_zero hn10
            have hd₁_pos : 1 ≤ d₁ := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1_pos))
            let f₁ : ℕ → ℕ := fun i => (lv (l₁ - (i + 1))).card + 2 * (i + 1)
            have h_sum_f₁ : ∑ i ∈ Finset.range d₁, f₁ i ≤ n₁' + d₁ * (d₁ + 1) := by
              rw [Finset.sum_add_distrib]
              have h_lv_le : ∑ i ∈ Finset.range d₁, (lv (l₁ - (i + 1))).card ≤ n₁' := by
                have h_inj : ∀ i ∈ Finset.range d₁, ∀ j ∈ Finset.range d₁,
                    l₁ - (i + 1) = l₁ - (j + 1) → i = j := by
                  intro i hi j hj heq
                  rw [Finset.mem_range] at hi hj
                  omega
                have h_map := Finset.sum_image (f := fun k => (lv k).card)
                  (s := Finset.range d₁) (g := fun i => l₁ - (i + 1)) h_inj
                have h_sub : (Finset.range d₁).image (fun i => l₁ - (i + 1)) ⊆ Finset.range (l₁ - 1 + 1) := by
                  intro k hk
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
                  rw [Finset.mem_range] at hi ⊢
                  omega
                have h_le1 : ∑ k ∈ (Finset.range d₁).image (fun i => l₁ - (i + 1)), (lv k).card ≤ n₁' :=
                  Finset.sum_le_sum_of_subset h_sub
                omega
              have h_2i : ∑ i ∈ Finset.range d₁, 2 * (i + 1) = d₁ * (d₁ + 1) := by
                have : ∑ i ∈ Finset.range d₁, 2 * (i + 1) = 2 * ∑ i ∈ Finset.range d₁, (i + 1) := by
                  rw [← Finset.mul_sum]
                have h1 : ∑ i ∈ Finset.range d₁, (i + 1) = ∑ i ∈ Finset.range d₁, i + d₁ := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
                rw [this, h1, Finset.sum_range_id]
                have : d₁ * (d₁ + 1) = d₁ * (d₁ - 1) + 2 * d₁ := by
                  zify [hd₁_pos]; ring
                have h_even := Nat.even_mul_succ_self d₁
                rcases h_even with ⟨k, hk⟩
                omega
              omega
            obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image (Finset.range d₁) f₁
              ⟨0, Finset.mem_range.mpr hd₁_pos⟩
            have h_mul_le : d₁ * f₁ i₀ ≤ ∑ i ∈ Finset.range d₁, f₁ i := by
              calc d₁ * f₁ i₀ = ∑ _ ∈ Finset.range d₁, f₁ i₀ := by simp [Finset.sum_const, mul_comm]
                _ ≤ ∑ i ∈ Finset.range d₁, f₁ i := Finset.sum_le_sum (fun i hi => hi₀_min i hi)
            have h_bound : (f₁ i₀ : ℝ) ≤ 2 * Real.sqrt n₁' + 2 := by
              have hd_pos_r : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁_pos
              have h1 : (f₁ i₀ : ℝ) * d₁ ≤ n₁' + d₁ * (d₁ + 1) := by
                have h_nat : f₁ i₀ * d₁ ≤ n₁' + d₁ * (d₁ + 1) := by
                  rw [mul_comm] at h_mul_le
                  exact le_trans h_mul_le h_sum_f₁
                exact_mod_cast h_nat
              have h2 : (f₁ i₀ : ℝ) ≤ (n₁' : ℝ) / d₁ + d₁ + 1 := by
                have := (le_div_iff₀ hd_pos_r).mpr h1
                have h_alg : ((n₁' : ℝ) + d₁ * (d₁ + 1)) / d₁ = (n₁' : ℝ) / d₁ + d₁ + 1 := by
                  field_simp; ring
                linarith
              have h3 := ceil_sqrt_bound n₁' hn1_pos
              linarith
            have hi₀_lt : i₀ < d₁ := Finset.mem_range.mp hi₀_mem
            refine ⟨some (l₁ - (i₀ + 1)), lv (l₁ - (i₀ + 1)), f₁ i₀,
              ⟨by omega, rfl, by dsimp [f₁]; omega⟩, h_bound⟩
      -- Upper cut: `hi : ℕ` with `l₁ < hi`
      let d₂ := Nat.ceil (Real.sqrt n₂)
      have h_upper : ∃ (hi : ℕ) (cut₂ : Finset V) (cost₂ : ℕ),
          l₁ < hi ∧
          (∀ v ∈ cut₂, L.level v = hi) ∧
          (hi ≤ h_max → cut₂ = lv hi) ∧
          (h_max < hi → cut₂ = ∅) ∧
          cost₂ = cut₂.card + 2 * (hi - l₁ - 1) ∧
          (cost₂ : ℝ) < 2 * Real.sqrt n₂ + 1 := by
        by_cases h_hi_lt : h_max < l₁ + d₂
        · have hn2_pos : 1 ≤ n₂ := by
            by_contra h0
            have hn20 : n₂ = 0 := by omega
            have hd20 : d₂ = 0 := by simp [d₂, hn20]
            omega
          have hd₂_pos : 1 ≤ d₂ := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn2_pos))
          refine ⟨h_max + 1, ∅, 2 * (h_max - l₁), by omega, by simp, fun h => by omega,
            fun _ => rfl, by simp; omega, ?_⟩
          have hd_lt : (d₂ : ℝ) < Real.sqrt n₂ + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg n₂)
          have h1 : ((h_max - l₁ : ℕ) : ℝ) ≤ (d₂ : ℝ) - 1 := by
            have h_nat : h_max - l₁ ≤ d₂ - 1 := by omega
            have hd_sub : ((d₂ - 1 : ℕ) : ℝ) = (d₂ : ℝ) - 1 := by
              rw [Nat.cast_sub hd₂_pos, Nat.cast_one]
            rw [← hd_sub]
            exact_mod_cast h_nat
          have h2 : (d₂ : ℝ) - 1 < Real.sqrt n₂ := by linarith
          have h3 : ((2 * (h_max - l₁) : ℕ) : ℝ) = 2 * ((h_max - l₁ : ℕ) : ℝ) := by push_cast; ring
          linarith
        · by_cases hn20 : n₂ = 0
          · have h_all_le : h_max ≤ l₁ := by
              by_contra hgt
              have h_in : h_max ∈ Finset.Ico (l₁ + 1) (h_max + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              have h_ne : (lv h_max).Nonempty := by
                have h_ne_V : (Finset.univ : Finset V).Nonempty := by
                  rw [← Finset.card_pos, Finset.card_univ]; exact hn
                obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ h_ne_V L.level
                exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm⟩⟩
              have := Finset.single_le_sum (fun i _ => Nat.zero_le (lv i).card) h_in
              have := Finset.card_pos.mpr h_ne
              have h_split_pref : pref h_max = pref l₁ + ∑ i ∈ Finset.Ico (l₁ + 1) (h_max + 1), (lv i).card := by
                simp only [pref]
                rw [← Finset.sum_range_add_sum_Ico _ (by omega : l₁ + 1 ≤ h_max + 1)]
              omega
            refine ⟨h_max + 1, ∅, 0, by omega, by simp, fun h => by omega,
              fun _ => rfl, by simp; omega, by simp [hn20]⟩
          · have hn2_pos : 1 ≤ n₂ := Nat.pos_of_ne_zero hn20
            have hd₂_pos : 1 ≤ d₂ := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn2_pos))
            have h_ge : l₁ + d₂ ≤ h_max := by omega
            let f₂ : ℕ → ℕ := fun i => (lv (l₁ + i + 1)).card + 2 * i
            have h_sum_f₂ : ∑ i ∈ Finset.range d₂, f₂ i ≤ n₂ + d₂ * (d₂ - 1) := by
              rw [Finset.sum_add_distrib]
              have h_lv_le : ∑ i ∈ Finset.range d₂, (lv (l₁ + i + 1)).card ≤ n₂ := by
                have h_inj : ∀ i ∈ Finset.range d₂, ∀ j ∈ Finset.range d₂,
                    l₁ + i + 1 = l₁ + j + 1 → i = j := by
                  intro i _ j _ heq; omega
                have h_map := Finset.sum_image (f := fun k => (lv k).card)
                  (s := Finset.range d₂) (g := fun i => l₁ + i + 1) h_inj
                have h_sub : (Finset.range d₂).image (fun i => l₁ + i + 1) ⊆ Finset.Ico (l₁ + 1) (h_max + 1) := by
                  intro k hk
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
                  rw [Finset.mem_range] at hi
                  rw [Finset.mem_Ico]
                  omega
                have h_le1 : ∑ k ∈ (Finset.range d₂).image (fun i => l₁ + i + 1), (lv k).card ≤
                    ∑ k ∈ Finset.Ico (l₁ + 1) (h_max + 1), (lv k).card :=
                  Finset.sum_le_sum_of_subset h_sub
                have h_split_pref : pref h_max = pref l₁ + ∑ i ∈ Finset.Ico (l₁ + 1) (h_max + 1), (lv i).card := by
                  simp only [pref]
                  rw [← Finset.sum_range_add_sum_Ico _ (by omega : l₁ + 1 ≤ h_max + 1)]
                omega
              have h_2i : ∑ i ∈ Finset.range d₂, 2 * i = d₂ * (d₂ - 1) := by
                rw [← Finset.mul_sum, Finset.sum_range_id]
                have h_even := Nat.even_mul_pred_self d₂
                rcases h_even with ⟨k, hk⟩
                omega
              omega
            obtain ⟨i₂, hi₂_mem, hi₂_min⟩ := Finset.exists_min_image (Finset.range d₂) f₂
              ⟨0, Finset.mem_range.mpr hd₂_pos⟩
            have h_mul_le : d₂ * f₂ i₂ ≤ ∑ i ∈ Finset.range d₂, f₂ i := by
              calc d₂ * f₂ i₂ = ∑ _ ∈ Finset.range d₂, f₂ i₂ := by simp [Finset.sum_const, mul_comm]
                _ ≤ ∑ i ∈ Finset.range d₂, f₂ i := Finset.sum_le_sum (fun i hi => hi₂_min i hi)
            have h_bound : (f₂ i₂ : ℝ) < 2 * Real.sqrt n₂ + 1 := by
              have hd_pos_r : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hd₂_pos
              have h1 : (f₂ i₂ : ℝ) * d₂ ≤ n₂ + d₂ * (d₂ - 1) := by
                have hd_sub : ((d₂ - 1 : ℕ) : ℝ) = (d₂ : ℝ) - 1 := by
                  rw [Nat.cast_sub hd₂_pos, Nat.cast_one]
                have h_nat : f₂ i₂ * d₂ ≤ n₂ + d₂ * (d₂ - 1) := by
                  rw [mul_comm] at h_mul_le
                  exact le_trans h_mul_le h_sum_f₂
                exact_mod_cast h_nat
              have h2 : (f₂ i₂ : ℝ) ≤ (n₂ : ℝ) / d₂ + d₂ - 1 := by
                have := (le_div_iff₀ hd_pos_r).mpr h1
                have h_alg : ((n₂ : ℝ) + d₂ * (d₂ - 1)) / d₂ = (n₂ : ℝ) / d₂ + d₂ - 1 := by
                  field_simp; ring
                linarith
              have h3 := ceil_sqrt_bound n₂ hn2_pos
              linarith
            have hi₂_lt : i₂ < d₂ := Finset.mem_range.mp hi₂_mem
            refine ⟨l₁ + i₂ + 1, lv (l₁ + i₂ + 1), f₂ i₂, by omega,
              fun v hv => (Finset.mem_filter.mp hv).2, fun _ => rfl, fun h => by omega,
              by dsimp [f₂]; omega, h_bound⟩
      rcases h_lower with ⟨lo, cut₁, cost₁, h_lo_spec, h_cost₁⟩
      rcases h_upper with ⟨hi, cut₂, cost₂, h_hi_gt, h_cut₂_lv, h_cut₂_le, h_cut₂_gt, h_cost₂_eq, h_cost₂⟩
      let P_pred : V → Prop := fun v =>
        Option.elim lo True (fun l₀ => l₀ < L.level v) ∧ L.level v < hi
      have h_P_ne : (Finset.univ.filter P_pred).Nonempty := by
        have h_lv_ne : (lv l₁).Nonempty := by
          rw [← Finset.card_pos]
          have : (0 : ℝ) < (lv l₁).card := by
            have : (0 : ℝ) ≤ 2 * Real.sqrt (2 * n) := by positivity
            linarith
          exact_mod_cast this
        obtain ⟨v₀, hv₀⟩ := h_lv_ne
        have hv₀_lv : L.level v₀ = l₁ := (Finset.mem_filter.mp hv₀).2
        refine ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by omega⟩⟩
        cases lo with
        | none => trivial
        | some l₀ => simp only [Option.elim_some, hv₀_lv]; exact h_lo_spec.1
      let r := Option.elim lo (hi - 1) (fun l₀ => hi - l₀ - 1)
      have hr : 1 ≤ r := by
        cases lo with
        | none => dsimp [r]; omega
        | some l₀ => dsimp [r]; have := h_lo_spec.1; omega
      let PDS := L.slice_planar lo hi h_P_ne
      let w_sub : {v // P_pred v} → ℝ := fun _ => 1
      obtain ⟨A_sub, B_sub, C_sub, hAB_sub, hAC_sub, hBC_sub, h_univ_sub, hC_sub_card,
        h_no_edge_sub, hA_sub_w, hB_sub_w⟩ :=
        fundamental_cycle_separator (inducePred G P_pred) r hr PDS w_sub (fun _ => zero_le_one)
      let M := Finset.univ.filter P_pred
      let A_M : Finset V := A_sub.map ⟨Subtype.val, Subtype.val_injective⟩
      let B_M : Finset V := B_sub.map ⟨Subtype.val, Subtype.val_injective⟩
      let C_M : Finset V := C_sub.map ⟨Subtype.val, Subtype.val_injective⟩
      let L_bot : Finset V := match lo with
        | none => ∅
        | some l₀ => Finset.univ.filter (fun v => L.level v < l₀)
      let L_top : Finset V := Finset.univ.filter (fun v => hi < L.level v)
      -- Partition of `V \ (cut₁ ∪ cut₂ ∪ C_M)` into `L_bot`, `A_M`, `B_M`, `L_top`,
      -- each of size ≤ n/2 (actually: L_bot ≤ n₁' ≤ n/2, L_top ≤ n₂ ≤ n/2, A_M ≤ 2/3 |M| ≤ 2/3 n, B_M ≤ 2/3 |M| ≤ 2/3 n)!
      -- Wait: L_bot + L_top + A_M + B_M: each piece has size ≤ 2/3 n? No, L_bot ≤ n/2, L_top ≤ n/2, A_M ≤ 2/3 |M|, B_M ≤ 2/3 |M|.
      -- Actually, A_M, B_M, L_bot, L_top are all ≤ 2/3 n, wait: if A_M ≈ 2/3 |M| and L_bot ≈ 1/3 n, their sum could be > 2/3 n,
      -- UNLESS we pack the 4 pieces `{L_bot, L_top, A_M, B_M}` using `two_bin_partition`!
      -- Check: EVERY one of `L_bot, L_top, A_M, B_M` has size `≤ n / 2`?
      -- Wait: `A_M` has size `≤ 2/3 |M|`, which could be `> n / 2`!
      -- Ah! If `A_M.card > n / 2`, then `B_M.card + L_bot.card + L_top.card < n / 2 ≤ 2/3 n`,
      -- so we just take `A = A_M` and `B = B_M ∪ L_bot ∪ L_top`!
      -- And if `A_M.card ≤ n / 2` and `B_M.card ≤ n / 2`, then ALL 4 pieces have size `≤ n / 2`, so `two_bin_partition` packs them into `≤ 2/3 n`!
      -- Wait: let's check that!
      -- Either `A_M.card > n / 2` (so `A_M ≤ 2/3 n` and `n - A_M < n / 2 ≤ 2/3 n`),
      -- OR `B_M.card > n / 2` (so `B_M ≤ 2/3 n` and `n - B_M < n / 2 ≤ 2/3 n`),
      -- OR ALL FOUR of `A_M, B_M, L_bot, L_top` have size `≤ n / 2`, so `two_bin_partition` packs them!
      have h_L_bot_le : (L_bot.card : ℝ) ≤ n / 2 := by
        cases lo with
        | none => simp [L_bot]; positivity
        | some l₀ =>
          dsimp [L_bot]
          have h_sub : Finset.univ.filter (fun v => L.level v < l₀) ⊆
              (Finset.range l₁).biUnion lv := by
            intro v hv
            have hv' := (Finset.mem_filter.mp hv).2
            have := h_lo_spec.1
            exact Finset.mem_biUnion.mpr ⟨L.level v, Finset.mem_range.mpr (by omega),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          have h_le1 : (Finset.univ.filter (fun v => L.level v < l₀)).card ≤ pref (l₁ - 1) := by
            calc (Finset.univ.filter (fun v => L.level v < l₀)).card
                ≤ ((Finset.range l₁).biUnion lv).card := Finset.card_le_card h_sub
              _ = pref (l₁ - 1) := by
                rw [Finset.card_biUnion]
                · simp only [pref]; conv_lhs => rw [show l₁ = l₁ - 1 + 1 by omega]
                · intro i _ j _ hij
                  dsimp [Function.onFun]
                  rw [Finset.disjoint_left]
                  intro u hui huj
                  exact hij ((Finset.mem_filter.mp hui).2.symm.trans (Finset.mem_filter.mp huj).2)
          have : (2 * pref (l₁ - 1) : ℝ) ≤ n := by exact_mod_cast h_below_le
          have : (Finset.univ.filter (fun v => L.level v < l₀)).card ≤ n / 2 := by omega
          have h1 : ((Finset.univ.filter (fun v => L.level v < l₀)).card : ℝ) ≤ pref (l₁ - 1) := by
            exact_mod_cast h_le1
          linarith
      have h_L_top_le : (L_top.card : ℝ) ≤ n / 2 := by
        have h_sub : L_top ⊆ Finset.univ \ (Finset.range (l₁ + 1)).biUnion lv := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, ?_⟩
          intro hbi
          obtain ⟨k, hk, huk⟩ := Finset.mem_biUnion.mp hbi
          have hk' := Finset.mem_range.mp hk
          have hvk := (Finset.mem_filter.mp huk).2
          omega
        have h_bi_card : ((Finset.range (l₁ + 1)).biUnion lv).card = pref l₁ := by
          rw [Finset.card_biUnion (fun i _ j _ hij => by
            dsimp [Function.onFun]
            rw [Finset.disjoint_left]
            intro u hui huj
            exact hij ((Finset.mem_filter.mp hui).2.symm.trans (Finset.mem_filter.mp huj).2))]
        have h_le1 : L_top.card ≤ n₂ := by
          calc L_top.card ≤ (Finset.univ \ (Finset.range (l₁ + 1)).biUnion lv).card := Finset.card_le_card h_sub
            _ = n - pref l₁ := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h_bi_card]
        have h_n₂_half : 2 * n₂ < n := by omega
        have : (n₂ : ℝ) ≤ n / 2 := by
          have : (2 * n₂ : ℝ) < n := by exact_mod_cast h_n₂_half
          linarith
        have : (L_top.card : ℝ) ≤ n₂ := by exact_mod_cast h_le1
        linarith
      have h_AM_le : (A_M.card : ℝ) ≤ 2 / 3 * n := by
        have h1 : (A_M.card : ℝ) = ∑ u ∈ A_sub, w_sub u := by
          simp [A_M, w_sub]
        have h2 : ∑ u : {v // P_pred v}, w_sub u ≤ n := by
          simp only [w_sub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            Fintype.card_subtype]
          exact_mod_cast Finset.card_filter_le Finset.univ P_pred
        linarith
      have h_BM_le : (B_M.card : ℝ) ≤ 2 / 3 * n := by
        have h1 : (B_M.card : ℝ) = ∑ u ∈ B_sub, w_sub u := by
          simp [B_M, w_sub]
        have h2 : ∑ u : {v // P_pred v}, w_sub u ≤ n := by
          simp only [w_sub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            Fintype.card_subtype]
          exact_mod_cast Finset.card_filter_le Finset.univ P_pred
        linarith
      let C := cut₁ ∪ cut₂ ∪ C_M
      have hC_bound : (C.card : ℝ) ≤ 2 * Real.sqrt (2 * n) := by
        have h_card_le : C.card ≤ cut₁.card + cut₂.card + C_M.card := by
          calc C.card ≤ (cut₁ ∪ cut₂).card + C_M.card := Finset.card_union_le _ _
            _ ≤ cut₁.card + cut₂.card + C_M.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        have h_CM : C_M.card ≤ 2 * r + 1 := by
          simpa [C_M] using hC_sub_card
        have h_sum_cost : cut₁.card + cut₂.card + C_M.card ≤ cost₁ + cost₂ + 1 := by
          cases lo with
          | none =>
            have h1 := h_lo_spec.1
            have hc1 : cut₁.card = 0 := by rw [h1]; rfl
            have h2 := h_lo_spec.2
            dsimp [r] at h_CM
            omega
          | some l₀ =>
            have h1 := h_lo_spec.1
            have h2 := h_lo_spec.2.2
            dsimp [r] at h_CM
            omega
        have h_real : (C.card : ℝ) ≤ cost₁ + cost₂ + 1 := by exact_mod_cast le_trans h_card_le h_sum_cost
        linarith
      -- Disjointness & cover of the 4 parts `L_bot, A_M, B_M, L_top` and `C`
      let part : Fin 4 → Finset V := fun
        | 0 => L_bot
        | 1 => A_M
        | 2 => B_M
        | 3 => L_top
      have h_part_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (part i) (part j) := by
        have h_bot_P : ∀ v ∈ L_bot, ¬ P_pred v := by
          intro v hv1 hp
          cases lo with
          | none => simp [L_bot] at hv1
          | some l₀ =>
            have h1 := (Finset.mem_filter.mp hv1).2
            have h2 : l₀ < L.level v := by simpa [P_pred] using hp.1
            omega
        have h_top_P : ∀ v ∈ L_top, ¬ P_pred v := by
          intro v hv1 hp
          have h1 := (Finset.mem_filter.mp hv1).2
          have h2 := hp.2
          omega
        have h_bot_top : Disjoint L_bot L_top := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          cases lo with
          | none => simp [L_bot] at hv1
          | some l₀ =>
            have h1 := (Finset.mem_filter.mp hv1).2
            have h2 := (Finset.mem_filter.mp hv2).2
            have := h_lo_spec.1
            omega
        have h_bot_AM : Disjoint L_bot A_M := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          obtain ⟨⟨u, hu⟩, _, h_eq⟩ := Finset.mem_map.mp hv2
          dsimp only [Function.Embedding.coeFn_mk] at h_eq
          subst h_eq
          exact h_bot_P u hv1 hu
        have h_bot_BM : Disjoint L_bot B_M := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          obtain ⟨⟨u, hu⟩, _, h_eq⟩ := Finset.mem_map.mp hv2
          dsimp only [Function.Embedding.coeFn_mk] at h_eq
          subst h_eq
          exact h_bot_P u hv1 hu
        have h_top_AM : Disjoint L_top A_M := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          obtain ⟨⟨u, hu⟩, _, h_eq⟩ := Finset.mem_map.mp hv2
          dsimp only [Function.Embedding.coeFn_mk] at h_eq
          subst h_eq
          exact h_top_P u hv1 hu
        have h_top_BM : Disjoint L_top B_M := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          obtain ⟨⟨u, hu⟩, _, h_eq⟩ := Finset.mem_map.mp hv2
          dsimp only [Function.Embedding.coeFn_mk] at h_eq
          subst h_eq
          exact h_top_P u hv1 hu
        have h_AM_BM : Disjoint A_M B_M := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          obtain ⟨⟨u1, hu1⟩, hu1_mem, rfl⟩ := Finset.mem_map.mp hv1
          obtain ⟨⟨u2, hu2⟩, hu2_mem, heq⟩ := Finset.mem_map.mp hv2
          have : (⟨u1, hu1⟩ : {v // P_pred v}) = ⟨u2, hu2⟩ := Subtype.ext heq.symm
          rw [← this] at hu2_mem
          exact Finset.disjoint_left.mp hAB_sub hu1_mem hu2_mem
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [part] at *
        all_goals first
          | exact absurd rfl hij
          | exact h_bot_AM
          | exact h_bot_BM
          | exact h_bot_top
          | exact h_bot_AM.symm
          | exact h_AM_BM
          | exact h_top_AM.symm
          | exact h_bot_BM.symm
          | exact h_AM_BM.symm
          | exact h_top_BM.symm
          | exact h_bot_top.symm
          | exact h_top_AM
          | exact h_top_BM
      have h_part_disj_C : ∀ i : Fin 4, Disjoint (part i) C := by
        have h_bot_C : Disjoint L_bot C := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          cases lo with
          | none => simp [L_bot] at hv1
          | some l₀ =>
            have h1 := (Finset.mem_filter.mp hv1).2
            rcases Finset.mem_union.mp hv2 with h12 | hCM
            · rcases Finset.mem_union.mp h12 with hc1 | hc2
              · rw [h_lo_spec.2.1] at hc1
                have := (Finset.mem_filter.mp hc1).2
                omega
              · have := h_cut₂_lv v hc2
                have := h_lo_spec.1
                omega
            · obtain ⟨⟨u, hu⟩, _, h_eq⟩ := Finset.mem_map.mp hCM
              dsimp only [Function.Embedding.coeFn_mk] at h_eq
              subst h_eq
              have := hu.1
              dsimp only [P_pred, Option.elim_some] at this
              omega
        have h_top_C : Disjoint L_top C := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have h1 := (Finset.mem_filter.mp hv1).2
          rcases Finset.mem_union.mp hv2 with h12 | hCM
          · rcases Finset.mem_union.mp h12 with hc1 | hc2
            · cases lo with
              | none => rw [h_lo_spec.1] at hc1; simp at hc1
              | some l₀ =>
                rw [h_lo_spec.2.1] at hc1
                have := (Finset.mem_filter.mp hc1).2
                have := h_lo_spec.1
                omega
            · have := h_cut₂_lv v hc2; omega
          · obtain ⟨⟨u, hu⟩, _, h_eq⟩ := Finset.mem_map.mp hCM
            dsimp only [Function.Embedding.coeFn_mk] at h_eq
            subst h_eq
            have := hu.2
            omega
        have h_AM_C : Disjoint A_M C := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          obtain ⟨⟨u, hu⟩, hu_mem, h_eq⟩ := Finset.mem_map.mp hv1
          dsimp only [Function.Embedding.coeFn_mk] at h_eq
          subst h_eq
          rcases Finset.mem_union.mp hv2 with h12 | hCM
          · rcases Finset.mem_union.mp h12 with hc1 | hc2
            · cases lo with
              | none => rw [h_lo_spec.1] at hc1; simp at hc1
              | some l₀ =>
                rw [h_lo_spec.2.1] at hc1
                have := (Finset.mem_filter.mp hc1).2
                have := hu.1
                dsimp only [P_pred, Option.elim_some] at this
                omega
            · have := h_cut₂_lv u hc2; have := hu.2; omega
          · obtain ⟨⟨u', hu'⟩, hu'_mem, heq⟩ := Finset.mem_map.mp hCM
            dsimp only [Function.Embedding.coeFn_mk] at heq
            have : (⟨u, hu⟩ : {v // P_pred v}) = ⟨u', hu'⟩ := Subtype.ext heq.symm
            rw [← this] at hu'_mem
            exact Finset.disjoint_left.mp hAC_sub hu_mem hu'_mem
        have h_BM_C : Disjoint B_M C := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          obtain ⟨⟨u, hu⟩, hu_mem, h_eq⟩ := Finset.mem_map.mp hv1
          dsimp only [Function.Embedding.coeFn_mk] at h_eq
          subst h_eq
          rcases Finset.mem_union.mp hv2 with h12 | hCM
          · rcases Finset.mem_union.mp h12 with hc1 | hc2
            · cases lo with
              | none => rw [h_lo_spec.1] at hc1; simp at hc1
              | some l₀ =>
                rw [h_lo_spec.2.1] at hc1
                have := (Finset.mem_filter.mp hc1).2
                have := hu.1
                dsimp only [P_pred, Option.elim_some] at this
                omega
            · have := h_cut₂_lv u hc2; have := hu.2; omega
          · obtain ⟨⟨u', hu'⟩, hu'_mem, heq⟩ := Finset.mem_map.mp hCM
            dsimp only [Function.Embedding.coeFn_mk] at heq
            have : (⟨u, hu⟩ : {v // P_pred v}) = ⟨u', hu'⟩ := Subtype.ext heq.symm
            rw [← this] at hu'_mem
            exact Finset.disjoint_left.mp hBC_sub hu_mem hu'_mem
        intro i; fin_cases i
        · exact h_bot_C
        · exact h_AM_C
        · exact h_BM_C
        · exact h_top_C
      have h_no_edge_part : ∀ i j : Fin 4, i ≠ j →
          ∀ u ∈ part i, ∀ v ∈ part j, ¬ G.Adj u v := by
        have h_bot_not_P : ∀ u ∈ L_bot, ∀ v, P_pred v → ¬ G.Adj u v := by
          intro u hu v hv hadj
          cases lo with
          | none => simp [L_bot] at hu
          | some l₀ =>
            have h1 := (Finset.mem_filter.mp hu).2
            have h2 := hv.1
            dsimp only [P_pred, Option.elim_some] at h2
            have := (L.adj_level_diff u v hadj).2
            omega
        have h_top_not_P : ∀ u ∈ L_top, ∀ v, P_pred v → ¬ G.Adj u v := by
          intro u hu v hv hadj
          have h1 := (Finset.mem_filter.mp hu).2
          have h2 := hv.2
          have := (L.adj_level_diff u v hadj).1
          omega
        have h_bot_not_top : ∀ u ∈ L_bot, ∀ v ∈ L_top, ¬ G.Adj u v := by
          intro u hu v hv hadj
          cases lo with
          | none => simp [L_bot] at hu
          | some l₀ =>
            have h1 := (Finset.mem_filter.mp hu).2
            have h2 := (Finset.mem_filter.mp hv).2
            have := h_lo_spec.1
            have := (L.adj_level_diff u v hadj).2
            omega
        have h_AM_P : ∀ v ∈ A_M, P_pred v := fun v hv => by
          obtain ⟨⟨u, hu⟩, _, h_eq⟩ := Finset.mem_map.mp hv
          dsimp only [Function.Embedding.coeFn_mk] at h_eq
          subst h_eq; exact hu
        have h_BM_P : ∀ v ∈ B_M, P_pred v := fun v hv => by
          obtain ⟨⟨u, hu⟩, _, h_eq⟩ := Finset.mem_map.mp hv
          dsimp only [Function.Embedding.coeFn_mk] at h_eq
          subst h_eq; exact hu
        have h_AM_not_BM : ∀ u ∈ A_M, ∀ v ∈ B_M, ¬ G.Adj u v := by
          intro u hu v hv hadj
          obtain ⟨⟨u', hu'⟩, hu'_mem, rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨⟨v', hv'⟩, hv'_mem, rfl⟩ := Finset.mem_map.mp hv
          exact h_no_edge_sub ⟨u', hu'⟩ hu'_mem ⟨v', hv'⟩ hv'_mem hadj
        intro i j hij u hu v hv
        fin_cases i <;> fin_cases j <;> simp only [part] at hu hv ⊢
        all_goals first
          | exact absurd rfl hij
          | exact h_bot_not_P u hu v (h_AM_P v hv)
          | exact h_bot_not_P u hu v (h_BM_P v hv)
          | exact h_bot_not_top u hu v hv
          | exact fun h => h_bot_not_P v hv u (h_AM_P u hu) h.symm
          | exact h_AM_not_BM u hu v hv
          | exact fun h => h_top_not_P v hv u (h_AM_P u hu) h.symm
          | exact fun h => h_bot_not_P v hv u (h_BM_P u hu) h.symm
          | exact fun h => h_AM_not_BM v hv u hu h.symm
          | exact fun h => h_top_not_P v hv u (h_BM_P u hu) h.symm
          | exact fun h => h_bot_not_top v hv u hu h.symm
          | exact h_top_not_P u hu v (h_AM_P v hv)
          | exact h_top_not_P u hu v (h_BM_P v hv)
      have h_cover_all : (Finset.univ : Finset (Fin 4)).biUnion part ∪ C = Finset.univ := by
        ext v
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_univ, iff_true]
        by_cases hvC : v ∈ C
        · right; exact hvC
        · left
          by_cases hv_bot : v ∈ L_bot
          · exact ⟨0, hv_bot⟩
          · by_cases hv_top : v ∈ L_top
            · exact ⟨3, hv_top⟩
            · have hvP : P_pred v := by
                refine ⟨?_, ?_⟩
                · cases lo with
                  | none => trivial
                  | some l₀ =>
                    have h_n1 : ¬ L.level v < l₀ := fun h => hv_bot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                    have h_n2 : L.level v ≠ l₀ := fun h => hvC (Finset.mem_union_left _
                      (Finset.mem_union_left _ (h_lo_spec.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
                    simp only [Option.elim_some]
                    omega
                · have h_n1 : ¬ hi < L.level v := fun h => hv_top (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                  have h_n2 : L.level v ≠ hi := by
                    intro heq
                    by_cases hhi : hi ≤ h_max
                    · exact hvC (Finset.mem_union_left _ (Finset.mem_union_right _
                        (h_cut₂_le hhi ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)))
                    · have := h_le_max v; omega
                  omega
              have hv_in : (⟨v, hvP⟩ : {u // P_pred u}) ∈ A_sub ∪ B_sub ∪ C_sub := by
                rw [h_univ_sub]; exact Finset.mem_univ _
              rcases Finset.mem_union.mp hv_in with hAB | hCs
              · rcases Finset.mem_union.mp hAB with hA | hB
                · exact ⟨1, Finset.mem_map.mpr ⟨⟨v, hvP⟩, hA, rfl⟩⟩
                · exact ⟨2, Finset.mem_map.mpr ⟨⟨v, hvP⟩, hB, rfl⟩⟩
              · exfalso; exact hvC (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨v, hvP⟩, hCs, rfl⟩))
      have h_build_ok : ∀ I : Finset (Fin 4),
          Disjoint (I.biUnion part) ((Finset.univ \ I).biUnion part) ∧
          Disjoint (I.biUnion part) C ∧
          Disjoint ((Finset.univ \ I).biUnion part) C ∧
          I.biUnion part ∪ (Finset.univ \ I).biUnion part ∪ C = Finset.univ ∧
          (∀ u ∈ I.biUnion part, ∀ v ∈ (Finset.univ \ I).biUnion part, ¬ G.Adj u v) :=
        four_part_build_ok G part C h_part_disj h_part_disj_C h_no_edge_part h_cover_all
      by_cases hA_half : (n : ℝ) / 2 < A_M.card
      · obtain ⟨hAB, hAC, hBC, huniv, hno⟩ := h_build_ok {1}
        refine ⟨({1} : Finset (Fin 4)).biUnion part, (Finset.univ \ {1}).biUnion part, C,
          hAB, hAC, hBC, huniv, hno, ?_, ?_, hC_bound⟩
        · have h1 : (({1} : Finset (Fin 4)).biUnion part).card = A_M.card := by
            simp [part]
          rw [h1]; exact h_AM_le
        · have h_card_sum : (({1} : Finset (Fin 4)).biUnion part).card +
              ((Finset.univ \ {1} : Finset (Fin 4)).biUnion part).card ≤ n := by
            rw [← Finset.card_union_of_disjoint hAB]
            exact Finset.card_le_univ _
          have h1 : (({1} : Finset (Fin 4)).biUnion part).card = A_M.card := by
            simp [part]
          have h2 : ((({1} : Finset (Fin 4)).biUnion part).card : ℝ) +
              (((Finset.univ \ {1} : Finset (Fin 4)).biUnion part).card : ℝ) ≤ n := by
            exact_mod_cast h_card_sum
          have h3 : (A_M.card : ℝ) = (({1} : Finset (Fin 4)).biUnion part).card := by
            rw [h1]
          linarith
      · by_cases hB_half : (n : ℝ) / 2 < B_M.card
        · obtain ⟨hAB, hAC, hBC, huniv, hno⟩ := h_build_ok {2}
          refine ⟨({2} : Finset (Fin 4)).biUnion part, (Finset.univ \ {2}).biUnion part, C,
            hAB, hAC, hBC, huniv, hno, ?_, ?_, hC_bound⟩
          · have h1 : (({2} : Finset (Fin 4)).biUnion part).card = B_M.card := by
              simp [part]
            rw [h1]; exact h_BM_le
          · have h_card_sum : (({2} : Finset (Fin 4)).biUnion part).card +
                ((Finset.univ \ {2} : Finset (Fin 4)).biUnion part).card ≤ n := by
              rw [← Finset.card_union_of_disjoint hAB]
              exact Finset.card_le_univ _
            have h1 : (({2} : Finset (Fin 4)).biUnion part).card = B_M.card := by
              simp [part]
            have h2 : ((({2} : Finset (Fin 4)).biUnion part).card : ℝ) +
                (((Finset.univ \ {2} : Finset (Fin 4)).biUnion part).card : ℝ) ≤ n := by
              exact_mod_cast h_card_sum
            have h3 : (B_M.card : ℝ) = (({2} : Finset (Fin 4)).biUnion part).card := by
              rw [h1]
            linarith
        · push Not at hA_half hB_half
          let f_part : Fin 4 → ℝ := fun i => (part i).card
          have hf_half : ∀ i : Fin 4, f_part i ≤ (n : ℝ) / 2 := by
            intro i; fin_cases i
            · exact h_L_bot_le
            · exact hA_half
            · exact hB_half
            · exact h_L_top_le
          have hf_sum : ∑ i : Fin 4, f_part i ≤ n := by
            have h_eq : ∑ i : Fin 4, (part i).card = ((Finset.univ : Finset (Fin 4)).biUnion part).card := by
              symm
              exact Finset.card_biUnion (fun i _ j _ hij => h_part_disj i j hij)
            have h_le : ∑ i : Fin 4, (part i).card ≤ n := by
              rw [h_eq]; exact Finset.card_le_univ _
            dsimp [f_part]; exact_mod_cast h_le
          obtain ⟨I, hI_le, hI_rem⟩ := two_bin_partition f_part n (by positivity)
            (fun i => Nat.cast_nonneg _) hf_half hf_sum
          obtain ⟨hAB, hAC, hBC, huniv, hno⟩ := h_build_ok I
          refine ⟨I.biUnion part, (Finset.univ \ I).biUnion part, C, hAB, hAC, hBC, huniv, hno,
            ?_, ?_, hC_bound⟩
          · have h_eq : ((I.biUnion part).card : ℝ) = ∑ i ∈ I, f_part i := by
              dsimp [f_part]
              rw [Finset.card_biUnion (fun i _ j _ hij => h_part_disj i j hij)]
              push_cast; rfl
            rw [h_eq]; exact hI_le
          · have h_eq : (((Finset.univ \ I).biUnion part).card : ℝ) = ∑ i ∈ Finset.univ \ I, f_part i := by
              dsimp [f_part]
              rw [Finset.card_biUnion (fun i _ j _ hij => h_part_disj i j hij)]
              push_cast; rfl
            rw [h_eq]; exact hI_rem

end BFSLayering

end

end PlanarSeparator
