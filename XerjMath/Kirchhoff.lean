module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Kirchhoff's Matrix-Tree Theorem

This file proves Kirchhoff's matrix-tree theorem (`Q2226691` in the Xerj Math observatory /
Mathlib 1000+ list): for any finite simple graph `G` on a vertex type `V` and any vertex `v₀ : V`,
the principal minor of the graph Laplacian `G.lapMatrix ℤ` obtained by deleting row and column `v₀`
equals the number of spanning trees of `G`.

## Main results

* `SimpleGraph.kirchhoff_matrix_tree`:
  `((G.lapMatrix ℤ).submatrix (Subtype.val : {v : V // v ≠ v₀} → V) Subtype.val).det =`
  `  (Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree} : ℤ)`
* `SimpleGraph.kirchhoff_matrix_tree_subgraph`:
  `((G.lapMatrix ℤ).submatrix (Subtype.val : {v : V // v ≠ v₀} → V) Subtype.val).det =`
  `  (Nat.card {T : G.Subgraph // T.IsSpanning ∧ T.coe.IsTree} : ℤ)`
* `SimpleGraph.kirchhoff_matrix_tree_finset`:
  `((G.lapMatrix ℤ).submatrix (Subtype.val : {v : V // v ≠ v₀} → V) Subtype.val).det =`
  `  ((Finset.univ.filter (fun T : G.Subgraph => T.IsSpanning ∧ T.coe.IsTree)).card : ℤ)`
-/

open Finset Matrix SimpleGraph

namespace Kirchhoff

/-! ### Helper lemmas -/

private lemma card_ne_add_one {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) :
    Fintype.card {v : V // v ≠ v₀} + 1 = Fintype.card V := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hcomp := Fintype.card_subtype_compl (fun v : V => v = v₀)
  simp only [Fintype.card_unique] at hcomp
  change Fintype.card {v : V // ¬ v = v₀} + 1 = Fintype.card V
  omega

private lemma edgeSet_fromEdgeSet_of_edgeFinset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (S : Finset {e : Sym2 V // e ∈ G.edgeFinset}) :
    (SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset}))).edgeSet =
      Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset}) := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, and_iff_left_iff_imp]
  rintro ⟨e', _, rfl⟩
  exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp e'.2)

/-! ### Section 1: Cauchy–Binet formula for `det (A * Aᵀ)` -/

private lemma det_mul_transpose_eq_sum_powersetCard {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix m n R) :
    (A * Aᵀ).det =
      ∑ S ∈ (Finset.univ : Finset n).powersetCard (Fintype.card m),
        if h : S.card = Fintype.card m then
          (A.submatrix id (fun i => ((Fintype.equivOfCardEq (by simp [h]) : m ≃ S) i : n))).det ^ 2
        else 0 := by
  -- Step 1: Expand `det (A * Aᵀ)` as a sum over all functions `f : m → n`.
  have hexpand :
      (A * Aᵀ).det =
        ∑ f : m → n, (∏ i : m, A i (f i)) * (A.submatrix id f).det := by
    rw [Matrix.det_apply]
    have hmul : ∀ σ : Equiv.Perm m,
        ∏ i : m, (A * Aᵀ) (σ i) i =
          ∑ f : m → n, ∏ i : m, A (σ i) (f i) * A i (f i) := by
      intro σ
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      exact Fintype.prod_sum (fun i k => A (σ i) k * A i k)
    simp_rw [hmul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.submatrix_apply, id_eq, Finset.prod_mul_distrib, Units.smul_def, zsmul_eq_mul]
    ring
  rw [hexpand]
  -- Step 2: Restrict to injective functions `f : m → n`.
  have hinj_only :
      ∑ f : m → n, (∏ i : m, A i (f i)) * (A.submatrix id f).det =
        ∑ f ∈ Finset.univ.filter Function.Injective,
          (∏ i : m, A i (f i)) * (A.submatrix id f).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    rw [Finset.mem_filter] at hf
    push Not at hf
    have hnotinj : ¬ Function.Injective f := hf (Finset.mem_univ f)
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨i₁, i₂, hfeq, hne⟩ := hnotinj
    have hdet0 : (A.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun i => by simp [hfeq])
    rw [hdet0, mul_zero]
  rw [hinj_only]
  -- Step 3: Fiber by `S = Finset.univ.image f`.
  have hfiber :
      ∑ f ∈ Finset.univ.filter Function.Injective,
          (∏ i : m, A i (f i)) * (A.submatrix id f).det =
        ∑ S ∈ (Finset.univ : Finset n).powersetCard (Fintype.card m),
          ∑ f ∈ (Finset.univ.filter Function.Injective).filter (fun f => Finset.univ.image f = S),
            (∏ i : m, A i (f i)) * (A.submatrix id f).det := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : m → n => Finset.univ.image f)]
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hf.2, Finset.card_univ]⟩
  rw [hfiber]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hScard : S.card = Fintype.card m := (Finset.mem_powersetCard.mp hS).2
  simp only [hScard, ↓reduceDIte]
  set e : m ≃ S := Fintype.equivOfCardEq (by simp [hScard])
  -- Bijection between `Equiv.Perm m` and injective functions with image `S`.
  have hsum_perm :
      ∑ f ∈ (Finset.univ.filter Function.Injective).filter (fun f => Finset.univ.image f = S),
          (∏ i : m, A i (f i)) * (A.submatrix id f).det =
        ∑ τ : Equiv.Perm m,
          (∏ i : m, A i (e (τ i) : n)) * (A.submatrix id (fun i => (e (τ i) : n))).det := by
    symm
    refine Finset.sum_bij (fun τ _ => fun i => (e (τ i) : n)) ?_ ?_ ?_ ?_
    · intro τ _
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, Subtype.val_injective.comp (e.injective.comp τ.injective)⟩, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e (τ i)).2
      · intro hx
        refine ⟨τ.symm (e.symm ⟨x, hx⟩), ?_⟩
        simp
    · intro τ₁ _ τ₂ _ h
      ext i
      have hi := congrFun h i
      exact e.injective (Subtype.ext hi)
    · intro f hf
      rw [Finset.mem_filter, Finset.mem_filter] at hf
      obtain ⟨⟨_, hfinj⟩, hfimg⟩ := hf
      have hfmem : ∀ i : m, f i ∈ S := fun i => by
        rw [← hfimg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
      let g : m → m := fun i => e.symm ⟨f i, hfmem i⟩
      have hginj : Function.Injective g := fun i j hij => by
        have h1 : (⟨f i, hfmem i⟩ : S) = ⟨f j, hfmem j⟩ := e.symm.injective hij
        exact hfinj (congrArg Subtype.val h1)
      let τ : Equiv.Perm m := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      refine ⟨τ, Finset.mem_univ _, ?_⟩
      ext i
      simp [τ, g]
    · intro _ _; rfl
  rw [hsum_perm]
  -- Factor out `det (A.submatrix id (Subtype.val ∘ e))`.
  have hperm_det : ∀ τ : Equiv.Perm m,
      (A.submatrix id (fun i => (e (τ i) : n))).det =
        (Equiv.Perm.sign τ : ℤ) * (A.submatrix id (fun i => (e i : n))).det := by
    intro τ
    have hsub : A.submatrix id (fun i => (e (τ i) : n)) =
        (A.submatrix id (fun i => (e i : n))).submatrix id τ := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute']
  simp_rw [hperm_det]
  have hfactor :
      ∑ τ : Equiv.Perm m,
          (∏ i : m, A i (e (τ i) : n)) *
            ((Equiv.Perm.sign τ : ℤ) * (A.submatrix id (fun i => (e i : n))).det) =
        (∑ τ : Equiv.Perm m,
          (Equiv.Perm.sign τ : ℤ) * ∏ i : m, A i (e (τ i) : n)) *
          (A.submatrix id (fun i => (e i : n))).det := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => by ring
  rw [hfactor]
  have hdet_eq :
      ∑ τ : Equiv.Perm m, (Equiv.Perm.sign τ : ℤ) * ∏ i : m, A i (e (τ i) : n) =
        (A.submatrix id (fun i => (e i : n))).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq, sq]

/-! ### Section 2: Oriented incidence matrix and `B * Bᵀ = G.lapMatrix ℤ` -/

private noncomputable def orientEdge {V : Type*} (e : Sym2 V) : V × V :=
  e.out

private lemma s_orientEdge {V : Type*} (e : Sym2 V) :
    s((orientEdge e).1, (orientEdge e).2) = e :=
  Quot.out_eq e

private lemma mem_iff_orientEdge {V : Type*} (v : V) (e : Sym2 V) :
    v ∈ e ↔ v = (orientEdge e).1 ∨ v = (orientEdge e).2 := by
  conv_lhs => rw [← s_orientEdge e]
  exact Sym2.mem_iff

private noncomputable def orientedIncMatrix {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    Matrix V {e : Sym2 V // e ∈ G.edgeFinset} ℤ :=
  Matrix.of fun v e =>
    if v = (orientEdge e.1).1 then 1
    else if v = (orientEdge e.1).2 then -1
    else 0

private lemma orientEdge_ne {V : Type*} {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (orientEdge e).1 ≠ (orientEdge e).2 := by
  have hadj : G.Adj (orientEdge e).1 (orientEdge e).2 := by
    rw [← SimpleGraph.mem_edgeSet, s_orientEdge]
    exact he
  exact hadj.ne

private lemma orientedIncMatrix_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    orientedIncMatrix G * (orientedIncMatrix G)ᵀ = G.lapMatrix ℤ := by
  ext u v
  rw [Matrix.mul_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  simp only [Matrix.transpose_apply, orientedIncMatrix, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, G.loopless.irrefl u, sub_zero]
    have hterm : ∀ e : {e : Sym2 V // e ∈ G.edgeFinset},
        (if u = (orientEdge e.1).1 then (1 : ℤ) else if u = (orientEdge e.1).2 then -1 else 0) *
        (if u = (orientEdge e.1).1 then 1 else if u = (orientEdge e.1).2 then -1 else 0) =
        if u ∈ e.1 then 1 else 0 := by
      intro e
      have hmem := mem_iff_orientEdge u e.1
      by_cases h1 : u = (orientEdge e.1).1
      · have hu : u ∈ e.1 := hmem.mpr (Or.inl h1)
        simp only [hu, ↓reduceIte]
        simp only [h1, ↓reduceIte, mul_one]
      · by_cases h2 : u = (orientEdge e.1).2
        · have hu : u ∈ e.1 := hmem.mpr (Or.inr h2)
          simp only [hu, h1, ↓reduceIte]
          simp only [h2, ↓reduceIte, neg_mul, one_mul, neg_neg]
        · have hu : u ∉ e.1 := fun h => (hmem.mp h).elim h1 h2
          simp only [hu, ↓reduceIte]
          simp only [h1, h2, ↓reduceIte, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have hcard :
        (Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} => u ∈ e.1).card =
          G.degree u := by
      rw [← G.card_incidenceFinset_eq_degree u]
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨SimpleGraph.mem_edgeFinset.mp e.2, he.2⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        rw [SimpleGraph.mem_incidenceFinset] at he
        exact ⟨⟨e, SimpleGraph.mem_edgeFinset.mpr he.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩
    rw [hcard]
  · simp only [huv, ↓reduceIte, zero_sub]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      let e₀ : {e : Sym2 V // e ∈ G.edgeFinset} :=
        ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩
      rw [Finset.sum_eq_single e₀]
      · have hpair : s((orientEdge s(u, v)).1, (orientEdge s(u, v)).2) = s(u, v) :=
          s_orientEdge s(u, v)
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [e₀, h1, h2, Ne.symm huv]
        · simp [e₀, h1, h2, huv]
      · intro e _ hene
        have hnotboth : ¬(u ∈ e.1 ∧ v ∈ e.1) := by
          rintro ⟨hu, hv⟩
          have heeq : e.1 = s(u, v) := (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩
          exact hene (Subtype.ext heeq)
        have hmem_u := mem_iff_orientEdge u e.1
        have hmem_v := mem_iff_orientEdge v e.1
        by_cases hu : u ∈ e.1
        · have hv : v ∉ e.1 := fun hv => hnotboth ⟨hu, hv⟩
          have hv1 : v ≠ (orientEdge e.1).1 := fun h => hv (hmem_v.mpr (Or.inl h))
          have hv2 : v ≠ (orientEdge e.1).2 := fun h => hv (hmem_v.mpr (Or.inr h))
          simp [hv1, hv2]
        · have hu1 : u ≠ (orientEdge e.1).1 := fun h => hu (hmem_u.mpr (Or.inl h))
          have hu2 : u ≠ (orientEdge e.1).2 := fun h => hu (hmem_u.mpr (Or.inr h))
          simp [hu1, hu2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hadj, ↓reduceIte, neg_zero]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hnotboth : ¬(u ∈ e.1 ∧ v ∈ e.1) := by
        rintro ⟨hu, hv⟩
        have heeq : e.1 = s(u, v) := (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩
        have hmem : s(u, v) ∈ G.edgeSet := heeq ▸ SimpleGraph.mem_edgeFinset.mp e.2
        exact hadj hmem
      have hmem_u := mem_iff_orientEdge u e.1
      have hmem_v := mem_iff_orientEdge v e.1
      by_cases hu : u ∈ e.1
      · have hv : v ∉ e.1 := fun hv => hnotboth ⟨hu, hv⟩
        have hv1 : v ≠ (orientEdge e.1).1 := fun h => hv (hmem_v.mpr (Or.inl h))
        have hv2 : v ≠ (orientEdge e.1).2 := fun h => hv (hmem_v.mpr (Or.inr h))
        simp [hv1, hv2]
      · have hu1 : u ≠ (orientEdge e.1).1 := fun h => hu (hmem_u.mpr (Or.inl h))
        have hu2 : u ≠ (orientEdge e.1).2 := fun h => hu (hmem_u.mpr (Or.inr h))
        simp [hu1, hu2]

/-! ### Section 3: Determinant of square submatrices of the reduced incidence matrix -/

/-- Expanding `det M ^ 2` along a row `i₀` that has at most one nonzero entry at `(i₀, j₀)`. -/
private lemma det_sq_eq_of_row_unique {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α]
    (M : Matrix ι ι ℤ) (i₀ j₀ : ι) (h0 : ∀ j, j ≠ j₀ → M i₀ j = 0)
    (e_r : α ≃ {i : ι // i ≠ i₀}) (e_c : α ≃ {j : ι // j ≠ j₀}) :
    M.det ^ 2 = (M i₀ j₀) ^ 2 *
      (M.submatrix (fun a => (e_r a).1) (fun b => (e_c b).1)).det ^ 2 := by
  set n := Fintype.card α
  let eα : Fin n ≃ α := (Fintype.equivFin α).symm
  let e_row : Fin (n + 1) ≃ ι :=
    (finSuccEquiv n).trans ((Equiv.optionCongr (eα.trans e_r)).trans (Equiv.optionSubtypeNe i₀))
  let e_col : Fin (n + 1) ≃ ι :=
    (finSuccEquiv n).trans ((Equiv.optionCongr (eα.trans e_c)).trans (Equiv.optionSubtypeNe j₀))
  have hrow0 : e_row 0 = i₀ := by simp [e_row]
  have hcol0 : e_col 0 = j₀ := by simp [e_col]
  have hrow_succ : ∀ k : Fin n, e_row k.succ = (e_r (eα k)).1 := fun k => by simp [e_row]
  have hcol_succ : ∀ k : Fin n, e_col k.succ = (e_c (eα k)).1 := fun k => by simp [e_col]
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := M.submatrix e_row e_col
  have hN_det_sq : N.det ^ 2 = M.det ^ 2 := by
    have habs : |N.det| = |M.det| := Matrix.abs_det_submatrix_equiv_equiv e_row e_col M
    rw [← sq_abs N.det, habs, sq_abs]
  rw [← hN_det_sq, Matrix.det_succ_row_zero N]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, N, Matrix.submatrix_apply, hrow0, hcol0,
      Fin.succAbove_zero]
    rw [mul_pow]
    congr 1
    have hsub : (M.submatrix e_row e_col).submatrix Fin.succ Fin.succ =
        (M.submatrix (fun a => (e_r a).1) (fun b => (e_c b).1)).submatrix eα eα := by
      ext a b
      simp [hrow_succ, hcol_succ]
    rw [hsub]
    have habs := Matrix.abs_det_submatrix_equiv_equiv eα eα
      (M.submatrix (fun a => (e_r a).1) (fun b => (e_c b).1))
    rw [← sq_abs, habs, sq_abs]
  · intro j _ hj0
    have hjne : e_col j ≠ j₀ := by
      rw [← hcol0]
      exact fun h => hj0 (e_col.injective h)
    simp [N, hrow0, h0 (e_col j) hjne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- If `T` is a tree on `V`, then its reduced oriented incidence matrix (deleting row `v₀`)
has determinant `±1` (so its square is `1`). -/
private lemma det_sq_eq_one_of_isTree.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
      (T : SimpleGraph V) [DecidableRel T.Adj] (_hT : T.IsTree)
      (v₀ : V) (_hn : Fintype.card {v : V // v ≠ v₀} = n)
      (orient : {e : Sym2 V // e ∈ T.edgeFinset} → V × V)
      (_horient : ∀ e, s((orient e).1, (orient e).2) = e.1)
      (col : {v : V // v ≠ v₀} ≃ {e : Sym2 V // e ∈ T.edgeFinset}),
      (Matrix.of fun (v : {v : V // v ≠ v₀}) (j : {v : V // v ≠ v₀}) =>
        if v.1 = (orient (col j)).1 then (1 : ℤ)
        else if v.1 = (orient (col j)).2 then -1 else 0).det ^ 2 = 1 := by
  intro n
  induction n with
  | zero =>
    intro V _ _ T _ _ v₀ hn orient _ col
    have : IsEmpty {v : V // v ≠ v₀} := Fintype.card_eq_zero_iff.mp hn
    rw [Matrix.det_isEmpty, one_pow]
  | succ k ih =>
    intro V _ _ T _ hT v₀ hn orient horient col
    -- `V` has at least 2 vertices, so `T` has at least two leaves, hence one leaf `ℓ ≠ v₀`.
    have : Nontrivial V := by
      have hcardV : 1 < Fintype.card V := by
        have := card_ne_add_one v₀
        omega
      exact Fintype.one_lt_card_iff_nontrivial.mp hcardV
    obtain ⟨u₁, u₂, hu_ne, hu₁_deg, hu₂_deg⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨ℓ, hℓ_ne, hℓ_deg⟩ : ∃ ℓ : V, ℓ ≠ v₀ ∧ T.degree ℓ = 1 := by
      by_cases h : u₁ = v₀
      · exact ⟨u₂, fun h2 => hu_ne (h.trans h2.symm), hu₂_deg⟩
      · exact ⟨u₁, h, hu₁_deg⟩
    -- Let `p` be the unique neighbor of `ℓ` in `T`, and `e_ℓ = s(ℓ, p)` the unique incident edge.
    obtain ⟨p, hℓp, hℓ_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hℓ_deg
    let e_ℓ : {e : Sym2 V // e ∈ T.edgeFinset} :=
      ⟨s(ℓ, p), SimpleGraph.mem_edgeFinset.mpr hℓp⟩
    let i₀ : {v : V // v ≠ v₀} := ⟨ℓ, hℓ_ne⟩
    let j₀ : {v : V // v ≠ v₀} := col.symm e_ℓ
    set M : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} ℤ :=
      Matrix.of fun v j =>
        if v.1 = (orient (col j)).1 then (1 : ℤ)
        else if v.1 = (orient (col j)).2 then -1 else 0
    -- Row `i₀` has zeros everywhere except at `j₀`.
    have hrow0 : ∀ j : {v : V // v ≠ v₀}, j ≠ j₀ → M i₀ j = 0 := by
      intro j hj
      have hcol_ne : col j ≠ e_ℓ := fun h => hj (col.injective (by simpa [j₀] using h))
      have hnotmem : ℓ ∉ (col j).1 := by
        intro hmem
        have hedge : (col j).1 ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp (col j).2
        obtain ⟨q, hq⟩ := Sym2.mem_iff_exists.mp hmem
        have hadj : T.Adj ℓ q := by
          rw [← SimpleGraph.mem_edgeSet, ← hq]
          exact hedge
        have hqp : q = p := hℓ_uniq q hadj
        exact hcol_ne (Subtype.ext (by rw [hq, hqp]))
      have hmem_iff : ℓ ∈ (col j).1 ↔ ℓ = (orient (col j)).1 ∨ ℓ = (orient (col j)).2 := by
        conv_lhs => rw [← horient (col j)]
        exact Sym2.mem_iff
      have h1 : ℓ ≠ (orient (col j)).1 := fun h => hnotmem (hmem_iff.mpr (Or.inl h))
      have h2 : ℓ ≠ (orient (col j)).2 := fun h => hnotmem (hmem_iff.mpr (Or.inr h))
      simp [M, i₀, h1, h2]
    -- The `(i₀, j₀)` entry is `±1`.
    have hdiag_sq : (M i₀ j₀) ^ 2 = 1 := by
      have hpair : s((orient e_ℓ).1, (orient e_ℓ).2) = s(ℓ, p) := horient e_ℓ
      rw [Sym2.eq_iff] at hpair
      have hℓp_ne : ℓ ≠ p := hℓp.ne
      simp only [M, Matrix.of_apply, i₀, j₀, Equiv.apply_symm_apply]
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1]
      · simp [h1, h2, hℓp_ne]
    -- Now pass to the induced tree `T'` on `V' = {v : V // v ≠ ℓ}`.
    let V' := {v : V // v ≠ ℓ}
    let T' : SimpleGraph V' := T.induce {v : V | v ≠ ℓ}
    let v₀' : V' := ⟨v₀, hℓ_ne.symm⟩
    -- `T'` is acyclic because every cycle in `T'` lifts to a cycle in `T`.
    have hT'_acyc : T'.IsAcyclic := by
      intro a c hc
      let emb : T' ↪g T := SimpleGraph.Embedding.induce {v : V | v ≠ ℓ}
      exact hT.isAcyclic (c.map emb.toHom) (hc.map emb.injective)
    -- Edges of `T'` correspond bijectively to edges of `T` other than `e_ℓ`.
    let f_edge : {e : Sym2 V' // e ∈ T'.edgeFinset} → {j : {v : V // v ≠ v₀} // j ≠ j₀} := fun e' =>
      let eV : Sym2 V := e'.1.map Subtype.val
      have heV : eV ∈ T.edgeFinset := by
        rcases e' with ⟨e_val, he_mem⟩
        rw [SimpleGraph.mem_edgeFinset] at he_mem ⊢
        induction e_val using Sym2.ind with
        | _ a b => exact he_mem
      have hne : (⟨eV, heV⟩ : {e : Sym2 V // e ∈ T.edgeFinset}) ≠ e_ℓ := by
        intro heq
        have hmem : ℓ ∈ eV := by
          have h1 := congrArg Subtype.val heq
          change eV = s(ℓ, p) at h1
          rw [h1]; exact Sym2.mem_mk_left ℓ p
        rw [Sym2.mem_map] at hmem
        obtain ⟨a, _, ha⟩ := hmem
        exact a.2 ha
      ⟨col.symm ⟨eV, heV⟩, fun h => hne (by simpa [j₀] using congrArg col h)⟩
    have hf_edge_bij : Function.Bijective f_edge := by
      refine ⟨?_, ?_⟩
      · intro e₁ e₂ h
        have h1 : (col (f_edge e₁).1).1 = (col (f_edge e₂).1).1 :=
          congrArg (fun x => (col x.1).1) h
        simp only [f_edge, Equiv.apply_symm_apply] at h1
        exact Subtype.ext (Sym2.map.injective Subtype.val_injective h1)
      · intro j
        have hcol_ne : col j.1 ≠ e_ℓ := fun h => j.2 (col.injective (by simpa [j₀] using h))
        have hnotmem : ℓ ∉ (col j.1).1 := by
          intro hmem
          have hedge : (col j.1).1 ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp (col j.1).2
          obtain ⟨q, hq⟩ := Sym2.mem_iff_exists.mp hmem
          have hadj : T.Adj ℓ q := by
            rw [← SimpleGraph.mem_edgeSet, ← hq]; exact hedge
          exact hcol_ne (Subtype.ext (by rw [hq, hℓ_uniq q hadj]))
        have hadj_o : T.Adj (orient (col j.1)).1 (orient (col j.1)).2 := by
          rw [← SimpleGraph.mem_edgeSet, horient]
          exact SimpleGraph.mem_edgeFinset.mp (col j.1).2
        have h1ne : (orient (col j.1)).1 ≠ ℓ := fun h =>
          hnotmem (by rw [← horient, h]; exact Sym2.mem_mk_left _ _)
        have h2ne : (orient (col j.1)).2 ≠ ℓ := fun h =>
          hnotmem (by rw [← horient, h]; exact Sym2.mem_mk_right _ _)
        let e' : Sym2 V' := s(⟨(orient (col j.1)).1, h1ne⟩, ⟨(orient (col j.1)).2, h2ne⟩)
        have he' : e' ∈ T'.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj_o
        refine ⟨⟨e', he'⟩, ?_⟩
        apply Subtype.ext
        apply col.injective
        apply Subtype.ext
        simp only [f_edge, Equiv.apply_symm_apply, e']
        exact horient (col j.1)
    let hT'_edge_equiv : {e : Sym2 V' // e ∈ T'.edgeFinset} ≃ {j : {v : V // v ≠ v₀} // j ≠ j₀} :=
      Equiv.ofBijective f_edge hf_edge_bij
    -- Vertices `{v : V' // v ≠ v₀'}` correspond bijectively to `{i : {v : V // v ≠ v₀} // i ≠ i₀}`.
    let hV'_vert_equiv : {v : V' // v ≠ v₀'} ≃ {i : {v : V // v ≠ v₀} // i ≠ i₀} :=
      { toFun := fun v =>
          ⟨⟨v.1.1, fun h => v.2 (Subtype.ext h)⟩, fun h => v.1.2 (congrArg Subtype.val h)⟩
        invFun := fun i =>
          ⟨⟨i.1.1, fun h => i.2 (Subtype.ext h)⟩, fun h => i.1.2 (congrArg Subtype.val h)⟩
        left_inv := fun v => by cases v; rfl
        right_inv := fun i => by cases i; rfl }
    have hn' : Fintype.card {v : V' // v ≠ v₀'} = k := by
      rw [Fintype.card_congr hV'_vert_equiv]
      have := card_ne_add_one i₀
      omega
    -- `T'` is a tree because it is acyclic and has `card V' - 1` edges.
    have hT'_tree : T'.IsTree := by
      rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
      refine ⟨hT'_acyc, ?_⟩
      have hcard_e : T'.edgeSet.ncard = k := by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card,
          ← SimpleGraph.edgeFinset_card, ← Fintype.card_coe]
        rw [Fintype.card_congr hT'_edge_equiv]
        have := card_ne_add_one j₀
        omega
      have hcard_v : Nat.card V' = k + 1 := by
        rw [Nat.card_eq_fintype_card]
        have := card_ne_add_one v₀'
        omega
      omega
    -- Lift the orientation of `T` to `T'`.
    let orient' : {e : Sym2 V' // e ∈ T'.edgeFinset} → V' × V' := fun e' =>
      let j := hT'_edge_equiv e'
      have hcol_ne : col j.1 ≠ e_ℓ := fun h => j.2 (col.injective (by simpa [j₀] using h))
      have hnotmem : ℓ ∉ (col j.1).1 := by
        intro hmem
        have hedge : (col j.1).1 ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp (col j.1).2
        obtain ⟨q, hq⟩ := Sym2.mem_iff_exists.mp hmem
        have hadj : T.Adj ℓ q := by
          rw [← SimpleGraph.mem_edgeSet, ← hq]; exact hedge
        exact hcol_ne (Subtype.ext (by rw [hq, hℓ_uniq q hadj]))
      (⟨(orient (col j.1)).1, fun h => hnotmem (by rw [← horient, h]; exact Sym2.mem_mk_left _ _)⟩,
       ⟨(orient (col j.1)).2, fun h => hnotmem (by rw [← horient, h]; exact Sym2.mem_mk_right _ _)⟩)
    have horient' : ∀ e', s((orient' e').1, (orient' e').2) = e'.1 := by
      intro e'
      apply Sym2.map.injective Subtype.val_injective
      change s((orient (col (hT'_edge_equiv e').1)).1, (orient (col (hT'_edge_equiv e').1)).2) =
        e'.1.map Subtype.val
      have hmap : (col (hT'_edge_equiv e').1).1 = e'.1.map Subtype.val := by
        simp [hT'_edge_equiv, f_edge]
      rw [← hmap]
      exact horient (col (hT'_edge_equiv e').1)
    let e_col' : {v : V' // v ≠ v₀'} ≃ {j : {v : V // v ≠ v₀} // j ≠ j₀} :=
      Fintype.equivOfCardEq (by
        have := card_ne_add_one j₀
        omega)
    let col' : {v : V' // v ≠ v₀'} ≃ {e : Sym2 V' // e ∈ T'.edgeFinset} :=
      e_col'.trans hT'_edge_equiv.symm
    -- Expand `M.det ^ 2` along row `i₀`, column `j₀` using `hV'_vert_equiv` and `e_col'`.
    rw [det_sq_eq_of_row_unique M i₀ j₀ hrow0 hV'_vert_equiv e_col', hdiag_sq, one_mul]
    have hIH := ih T' hT'_tree v₀' hn' orient' horient' col'
    have hsub_eq :
        M.submatrix (fun a => (hV'_vert_equiv a).1) (fun b => (e_col' b).1) =
          Matrix.of fun (v : {v : V' // v ≠ v₀'}) (j : {v : V' // v ≠ v₀'}) =>
            if v.1 = (orient' (col' j)).1 then (1 : ℤ)
            else if v.1 = (orient' (col' j)).2 then -1 else 0 := by
      ext v j
      have hsub_iff : ∀ (a : V') (b : V) (hb : b ≠ ℓ), a = ⟨b, hb⟩ ↔ a.1 = b :=
        fun _ _ _ => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      simp only [Matrix.submatrix_apply, M, Matrix.of_apply, orient', col',
        Equiv.trans_apply, Equiv.apply_symm_apply, hV'_vert_equiv, Equiv.coe_fn_mk, hsub_iff]
    rw [hsub_eq]
    exact hIH

/-- If a subset `S` of `|V| - 1` edges of `G` does not form a spanning tree,
then the corresponding square submatrix of the reduced incidence matrix has determinant `0`. -/
private lemma det_eq_zero_of_not_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V)
    (S : Finset {e : Sym2 V // e ∈ G.edgeFinset})
    (hScard : S.card = Fintype.card {v : V // v ≠ v₀})
    (eS : {v : V // v ≠ v₀} ≃ S)
    (hnotTree : ¬ (SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset}))).IsTree) :
    ((orientedIncMatrix G).submatrix (Subtype.val : {v : V // v ≠ v₀} → V)
      (fun j => (eS j : {e : Sym2 V // e ∈ G.edgeFinset}))).det = 0 := by
  let H : SimpleGraph V :=
    SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset}))
  -- The edge set of `H` is `Subtype.val '' S`, so `Nat.card H.edgeSet + 1 = Nat.card V`.
  have hH_edges : H.edgeSet = Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset}) :=
    edgeSet_fromEdgeSet_of_edgeFinset G S
  have hH_card : Nat.card H.edgeSet + 1 = Nat.card V := by
    rw [hH_edges, Nat.card_image_of_injective Subtype.val_injective, Nat.card_coe_set_eq,
      Set.ncard_coe_finset, hScard, Nat.card_eq_fintype_card]
    exact card_ne_add_one v₀
  -- Since `H` has `|V| - 1` edges and is not a tree, `H` is not connected.
  have hnotConn : ¬ H.Connected := fun hconn =>
    hnotTree ((SimpleGraph.isTree_iff_connected_and_card (G := H)).mpr ⟨hconn, hH_card⟩)
  have : Nonempty V := ⟨v₀⟩
  have hnotPre : ¬ H.Preconnected := fun hpre => hnotConn ⟨hpre⟩
  unfold SimpleGraph.Preconnected at hnotPre
  push Not at hnotPre
  obtain ⟨a, b, hab⟩ := hnotPre
  -- At least one of `a, b` is not reachable from `v₀` in `H`.
  obtain ⟨w, hw⟩ : ∃ w : V, ¬ H.Reachable v₀ w := by
    by_cases ha : H.Reachable v₀ a
    · exact ⟨b, fun hb => hab (ha.symm.trans hb)⟩
    · exact ⟨a, ha⟩
  have hw_ne : w ≠ v₀ := fun h => hw (by rw [h])
  -- Define `x : {v : V // v ≠ v₀} → ℤ` as the indicator of the connected component of `w` in `H`.
  classical
  let x : {v : V // v ≠ v₀} → ℤ := fun v => if H.Reachable w v.1 then 1 else 0
  set M := (orientedIncMatrix G).submatrix (Subtype.val : {v : V // v ≠ v₀} → V)
    (fun j => (eS j : {e : Sym2 V // e ∈ G.edgeFinset}))
  -- Show `Mᵀ *ᵥ x = 0`.
  have hMx : Mᵀ *ᵥ x = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.transpose_apply, M,
      Matrix.submatrix_apply, orientedIncMatrix, Matrix.of_apply, x]
    set e : {e : Sym2 V // e ∈ G.edgeFinset} := (eS j).1
    have heS : e ∈ S := (eS j).2
    have hsrc_ne_dst : (orientEdge e.1).1 ≠ (orientEdge e.1).2 :=
      orientEdge_ne (SimpleGraph.mem_edgeFinset.mp e.2)
    have hHadj : H.Adj (orientEdge e.1).1 (orientEdge e.1).2 := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨e, heS, (s_orientEdge e.1).symm⟩, hsrc_ne_dst⟩
    have hreach_iff : H.Reachable w (orientEdge e.1).1 ↔ H.Reachable w (orientEdge e.1).2 :=
      ⟨fun h => h.trans hHadj.reachable, fun h => h.trans hHadj.symm.reachable⟩
    by_cases hreach : H.Reachable w (orientEdge e.1).1
    · have hreach2 : H.Reachable w (orientEdge e.1).2 := hreach_iff.mp hreach
      have h1ne : (orientEdge e.1).1 ≠ v₀ := fun h => hw ((h ▸ hreach).symm)
      have h2ne : (orientEdge e.1).2 ≠ v₀ := fun h => hw ((h ▸ hreach2).symm)
      let v₁ : {v : V // v ≠ v₀} := ⟨(orientEdge e.1).1, h1ne⟩
      let v₂ : {v : V // v ≠ v₀} := ⟨(orientEdge e.1).2, h2ne⟩
      have hv12 : v₁ ≠ v₂ := fun h => hsrc_ne_dst (congrArg Subtype.val h)
      have hsum :
          ∑ v : {v : V // v ≠ v₀},
            (if v.1 = (orientEdge e.1).1 then (1 : ℤ)
              else if v.1 = (orientEdge e.1).2 then -1 else 0) *
            (if H.Reachable w v.1 then 1 else 0) =
          ∑ v ∈ ({v₁, v₂} : Finset {v : V // v ≠ v₀}),
            (if v.1 = (orientEdge e.1).1 then (1 : ℤ)
              else if v.1 = (orientEdge e.1).2 then -1 else 0) *
            (if H.Reachable w v.1 then 1 else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        have h1 : v.1 ≠ (orientEdge e.1).1 := fun h => hv.1 (Subtype.ext h)
        have h2 : v.1 ≠ (orientEdge e.1).2 := fun h => hv.2 (Subtype.ext h)
        simp [h1, h2]
      rw [hsum, Finset.sum_pair hv12]
      simp [v₁, v₂, hsrc_ne_dst.symm, hreach, hreach2]
    · have hnotreach2 : ¬ H.Reachable w (orientEdge e.1).2 := mt hreach_iff.mpr hreach
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases h1 : v.1 = (orientEdge e.1).1
      · simp [h1, hreach]
      · by_cases h2 : v.1 = (orientEdge e.1).2
        · simp [h2, hnotreach2]
        · simp [h1, h2]
  have hdetT : Mᵀ.det = 0 :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (i := ⟨w, hw_ne⟩) hMx (by
      simp [x])
  rwa [Matrix.det_transpose] at hdetT

end Kirchhoff

public section

namespace SimpleGraph

/-- **Kirchhoff's matrix-tree theorem** (`SimpleGraph` form): for any finite simple graph `G` on `V`
and any vertex `v₀ : V`, the principal minor of `G.lapMatrix ℤ` obtained by deleting row and column
`v₀` equals the number of spanning trees of `G`. -/
theorem kirchhoff_matrix_tree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    ((G.lapMatrix ℤ).submatrix (Subtype.val : {v : V // v ≠ v₀} → V) Subtype.val).det =
      (Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree} : ℤ) := by
  classical
  -- Express the minor as `det (B₀ * B₀ᵀ)` where `B₀` is the reduced oriented incidence matrix.
  let B₀ : Matrix {v : V // v ≠ v₀} {e : Sym2 V // e ∈ G.edgeFinset} ℤ :=
    (Kirchhoff.orientedIncMatrix G).submatrix (Subtype.val : {v : V // v ≠ v₀} → V) id
  have hB₀_mul :
      B₀ * B₀ᵀ = (G.lapMatrix ℤ).submatrix (Subtype.val : {v : V // v ≠ v₀} → V) Subtype.val := by
    rw [← Kirchhoff.orientedIncMatrix_mul_transpose G]
    ext u v
    simp [B₀, Matrix.mul_apply]
  rw [← hB₀_mul, Kirchhoff.det_mul_transpose_eq_sum_powersetCard B₀]
  -- Evaluate each term: `1` if the edge subset `S` forms a spanning tree, `0` otherwise.
  have hterm :
      ∀ S ∈ (Finset.univ : Finset {e : Sym2 V // e ∈ G.edgeFinset}).powersetCard
          (Fintype.card {v : V // v ≠ v₀}),
        (if h : S.card = Fintype.card {v : V // v ≠ v₀} then
          (B₀.submatrix id (fun i =>
            ((Fintype.equivOfCardEq (by simp [h]) : {v : V // v ≠ v₀} ≃ S) i :
              {e : Sym2 V // e ∈ G.edgeFinset}))).det ^ 2
        else 0) =
        if (SimpleGraph.fromEdgeSet
          (Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset}))).IsTree
        then (1 : ℤ) else 0 := by
    intro S hS
    have hScard : S.card = Fintype.card {v : V // v ≠ v₀} := (Finset.mem_powersetCard.mp hS).2
    simp only [hScard, ↓reduceDIte]
    set eS : {v : V // v ≠ v₀} ≃ S := Fintype.equivOfCardEq (by simp [hScard])
    let H : SimpleGraph V :=
      SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset}))
    by_cases htree : H.IsTree
    · have htree' : (SimpleGraph.fromEdgeSet
          (Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset}))).IsTree := htree
      simp only [htree', ↓reduceIte]
      -- Identify `S` with `H.edgeFinset` and apply `det_sq_eq_one_of_isTree`.
      have hH_edges : H.edgeSet = Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset}) :=
        Kirchhoff.edgeSet_fromEdgeSet_of_edgeFinset G S
      -- Abstract `H` so `H.edgeFinset` uses the canonical `H.fintypeEdgeSet` instance uniformly.
      suffices ∀ (T : SimpleGraph V) (_hT : T.IsTree)
          (_hTe : T.edgeSet = Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset})),
          (B₀.submatrix id (fun i => (eS i : {e : Sym2 V // e ∈ G.edgeFinset}))).det ^ 2 = 1 from
        this H htree hH_edges
      intro T hT hTe
      let eSH : S ≃ {e : Sym2 V // e ∈ T.edgeFinset} :=
        { toFun := fun e => ⟨e.1.1, by
            rw [SimpleGraph.mem_edgeFinset, hTe]
            exact ⟨e.1, e.2, rfl⟩⟩
          invFun := fun e => by
            have hmem : e.1 ∈ Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset}) := by
              rw [← hTe]; exact SimpleGraph.mem_edgeFinset.mp e.2
            have heG : e.1 ∈ G.edgeFinset := by
              obtain ⟨e', _, heq⟩ := hmem
              exact heq ▸ e'.2
            have heS : ⟨e.1, heG⟩ ∈ S := by
              obtain ⟨e', he', heq⟩ := hmem
              have hsub : e' = ⟨e.1, heG⟩ := Subtype.ext heq
              exact hsub ▸ he'
            exact ⟨⟨e.1, heG⟩, heS⟩
          left_inv := fun e => by ext; rfl
          right_inv := fun e => by ext; rfl }
      have hdet := Kirchhoff.det_sq_eq_one_of_isTree (Fintype.card {v : V // v ≠ v₀})
        T hT v₀ rfl (fun e => Kirchhoff.orientEdge e.1)
        (fun e => Kirchhoff.s_orientEdge e.1) (eS.trans eSH)
      have hmat :
          B₀.submatrix id (fun i => (eS i : {e : Sym2 V // e ∈ G.edgeFinset})) =
            Matrix.of fun (v : {v : V // v ≠ v₀}) (j : {v : V // v ≠ v₀}) =>
              if v.1 = (Kirchhoff.orientEdge ((eS.trans eSH) j).1).1 then (1 : ℤ)
              else if v.1 = (Kirchhoff.orientEdge ((eS.trans eSH) j).1).2 then -1 else 0 := by
        ext v j
        rfl
      rw [hmat]
      exact hdet
    · have htree' : ¬ (SimpleGraph.fromEdgeSet
          (Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset}))).IsTree := htree
      simp only [htree', ↓reduceIte]
      have hdet0 := Kirchhoff.det_eq_zero_of_not_isTree G v₀ S hScard eS htree
      change ((Kirchhoff.orientedIncMatrix G).submatrix (Subtype.val : {v : V // v ≠ v₀} → V)
        (fun i => (eS i : {e : Sym2 V // e ∈ G.edgeFinset}))).det ^ 2 = 0
      rw [hdet0, zero_pow two_ne_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  -- Biject the filtered edge subsets `S` with `{T : SimpleGraph V // T ≤ G ∧ T.IsTree}`.
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  norm_cast
  refine Finset.card_bij
    (fun S hS =>
      let H := SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset}))
      have hH_le : H ≤ G := fun u v huv => by
        rw [SimpleGraph.fromEdgeSet_adj] at huv
        obtain ⟨⟨e, _, heeq⟩, _⟩ := huv
        have hmem : s(u, v) ∈ G.edgeSet := heeq ▸ SimpleGraph.mem_edgeFinset.mp e.2
        exact hmem
      have hH_tree : H.IsTree := by
        have hmem := (Finset.mem_filter.mp hS).2
        simpa [H, Finset.coe_image] using hmem
      ⟨H, hH_le, hH_tree⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro S₁ _ S₂ _ h
    have hH : SimpleGraph.fromEdgeSet (Subtype.val '' (S₁ : Set {e : Sym2 V // e ∈ G.edgeFinset})) =
        SimpleGraph.fromEdgeSet (Subtype.val '' (S₂ : Set {e : Sym2 V // e ∈ G.edgeFinset})) :=
      congrArg Subtype.val h
    have hE := congrArg SimpleGraph.edgeSet hH
    rw [Kirchhoff.edgeSet_fromEdgeSet_of_edgeFinset G S₁,
      Kirchhoff.edgeSet_fromEdgeSet_of_edgeFinset G S₂] at hE
    ext e
    constructor <;> intro he
    · have : e.1 ∈ Subtype.val '' (S₂ : Set {e : Sym2 V // e ∈ G.edgeFinset}) :=
        hE ▸ ⟨e, he, rfl⟩
      obtain ⟨e', he', heq⟩ := this
      exact (Subtype.ext heq) ▸ he'
    · have : e.1 ∈ Subtype.val '' (S₁ : Set {e : Sym2 V // e ∈ G.edgeFinset}) :=
        hE.symm ▸ ⟨e, he, rfl⟩
      obtain ⟨e', he', heq⟩ := this
      exact (Subtype.ext heq) ▸ he'
  · rintro ⟨T, hTle, hTtree⟩ _
    let S : Finset {e : Sym2 V // e ∈ G.edgeFinset} :=
      Finset.univ.filter fun e => e.1 ∈ T.edgeFinset
    have hS_img : Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset}) = T.edgeSet := by
      ext e
      simp only [Set.mem_image, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨e', he', rfl⟩; exact he'
      · intro he
        exact ⟨⟨e, SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hTle he)⟩, he, rfl⟩
    have hS_from : SimpleGraph.fromEdgeSet
        (Subtype.val '' (S : Set {e : Sym2 V // e ∈ G.edgeFinset})) = T := by
      rw [hS_img, SimpleGraph.fromEdgeSet_edgeSet]
    have hS_card : S.card = Fintype.card {v : V // v ≠ v₀} := by
      have h1 : S.card = T.edgeFinset.card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he; exact (Finset.mem_filter.mp he).2
        · intro e₁ _ e₂ _ h; exact Subtype.ext h
        · intro e he
          exact ⟨⟨e, SimpleGraph.mem_edgeFinset.mpr
            (SimpleGraph.edgeSet_mono hTle (SimpleGraph.mem_edgeFinset.mp he))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
      have h2 := hTtree.card_edgeFinset
      have h3 := Kirchhoff.card_ne_add_one v₀
      omega
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩,
      by simpa [Finset.coe_image, hS_from] using hTtree⟩, ?_⟩
    exact Subtype.ext hS_from

/-- **Kirchhoff's matrix-tree theorem** (`Subgraph` form): the principal minor of `G.lapMatrix ℤ`
at `v₀` equals the number of spanning tree subgraphs of `G`. -/
theorem kirchhoff_matrix_tree_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    ((G.lapMatrix ℤ).submatrix (Subtype.val : {v : V // v ≠ v₀} → V) Subtype.val).det =
      (Nat.card {T : G.Subgraph // T.IsSpanning ∧ T.coe.IsTree} : ℤ) := by
  rw [G.kirchhoff_matrix_tree v₀]
  congr 1
  refine Nat.card_congr
    { toFun := fun T =>
        ⟨SimpleGraph.toSubgraph T.1 T.2.1,
          SimpleGraph.toSubgraph.isSpanning T.1 T.2.1,
          (SimpleGraph.Subgraph.spanningCoeEquivCoeOfSpanning _
            (SimpleGraph.toSubgraph.isSpanning T.1 T.2.1)).isTree_iff.mp T.2.2⟩
      invFun := fun T =>
        ⟨T.1.spanningCoe, T.1.spanningCoe_le,
          (SimpleGraph.Subgraph.spanningCoeEquivCoeOfSpanning T.1 T.2.1).isTree_iff.mpr T.2.2⟩
      left_inv := fun T => by
        apply Subtype.ext
        ext u v
        rfl
      right_inv := fun T => by
        apply Subtype.ext
        ext u v
        · simp [T.2.1.verts_eq_univ]
        · rfl }

/-- **Kirchhoff's matrix-tree theorem** (`Finset.card` form): the principal minor of `G.lapMatrix ℤ`
at `v₀` equals `(Finset.univ.filter (fun T : G.Subgraph => T.IsSpanning ∧ T.coe.IsTree)).card`. -/
theorem kirchhoff_matrix_tree_finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V)
    [DecidablePred (fun T : G.Subgraph => T.IsSpanning ∧ T.coe.IsTree)] :
    ((G.lapMatrix ℤ).submatrix (Subtype.val : {v : V // v ≠ v₀} → V) Subtype.val).det =
      ((Finset.univ.filter (fun T : G.Subgraph => T.IsSpanning ∧ T.coe.IsTree)).card : ℤ) := by
  rw [G.kirchhoff_matrix_tree_subgraph v₀, Nat.card_eq_fintype_card, Fintype.card_subtype]

end SimpleGraph

end
