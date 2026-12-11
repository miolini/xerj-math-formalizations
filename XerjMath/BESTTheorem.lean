module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# BEST theorem (de Bruijn–van Aardenne-Ehrenfest–Smith–Tutte theorem)

This file proves the BEST theorem (`Q3527004` in the Xerj Math observatory / Mathlib 1000+ list)
counting Eulerian circuits in a finite balanced directed multigraph:

* `BESTTheorem.Digraph`: finite directed multigraph with vertex type `V`, edge type `E`,
  source `src : E → V`, and target `tgt : E → V`.
* `BESTTheorem.Digraph.outEdges`, `inEdges`, `outDeg`, `inDeg`, `IsBalanced`: outgoing/incoming
  edge sets, degrees, and the Eulerian balance condition `∀ v, outDeg v = inDeg v`.
* `BESTTheorem.EulerianCircuit`: rooted Eulerian circuits starting at a fixed edge `e₀`
  (equivalently, Eulerian circuits up to cyclic shift).
* `BESTTheorem.InArborescence`: spanning arborescences directed towards a root vertex `w`.
* `BESTTheorem.best_theorem`: for any finite balanced directed multigraph `G` with positive
  out-degrees `∀ v, 0 < G.outDeg v` and any fixed starting edge `e₀` with `G.src e₀ = w`,
  `Fintype.card (EulerianCircuit G e₀) = Fintype.card (InArborescence G w) * ∏ v : V, (G.outDeg v - 1)!`.
-/

open Finset
open scoped Nat

namespace BESTTheorem

public section

/-- A directed multigraph with vertex type `V` and edge type `E`. -/
structure Digraph (V E : Type*) where
  src : E → V
  tgt : E → V

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Outgoing edges of vertex `v` in `G`. -/
def Digraph.outEdges (G : Digraph V E) (v : V) : Finset E :=
  Finset.univ.filter fun e => G.src e = v

/-- Incoming edges of vertex `v` in `G`. -/
def Digraph.inEdges (G : Digraph V E) (v : V) : Finset E :=
  Finset.univ.filter fun e => G.tgt e = v

/-- Out-degree of vertex `v` in `G`. -/
def Digraph.outDeg (G : Digraph V E) (v : V) : ℕ :=
  (G.outEdges v).card

/-- In-degree of vertex `v` in `G`. -/
def Digraph.inDeg (G : Digraph V E) (v : V) : ℕ :=
  (G.inEdges v).card

/-- A directed multigraph is balanced (Eulerian degree condition) if every vertex has equal
out-degree and in-degree. -/
def Digraph.IsBalanced (G : Digraph V E) : Prop :=
  ∀ v : V, G.outDeg v = G.inDeg v

/-- A rooted Eulerian circuit of `G` starting at a fixed edge `e₀ : E` (canonically representing
an Eulerian circuit up to cyclic shift): a bijection `Fin (Fintype.card E) ≃ E` starting at `e₀`
such that the target of each edge equals the source of the next (cyclically). -/
structure EulerianCircuit (G : Digraph V E) (e₀ : E) where
  toEquiv : Fin (Fintype.card E) ≃ E
  start_eq : toEquiv ⟨0, Fintype.card_pos_iff.mpr ⟨e₀⟩⟩ = e₀
  step_eq : ∀ i : Fin (Fintype.card E),
    G.tgt (toEquiv i) = G.src (toEquiv ⟨(i.val + 1) % Fintype.card E,
      Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨e₀⟩)⟩)

/-- Next vertex along a parent-edge assignment rooted at `w`. -/
def parentNext (G : Digraph V E) (w : V) (edge : {v : V // v ≠ w} → E) (v : V) : V :=
  if h : v = w then w else G.tgt (edge ⟨v, h⟩)

/-- A spanning in-arborescence of `G` rooted at `w`: a choice of one outgoing edge from every
vertex `v ≠ w` such that following these edges from any vertex reaches `w`. -/
structure InArborescence (G : Digraph V E) (w : V) where
  edge : {v : V // v ≠ w} → E
  src_eq : ∀ v : {v : V // v ≠ w}, G.src (edge v) = v.val
  reaches : ∀ v : V, ∃ k : ℕ, (parentNext G w edge)^[k] v = w

end

/-! ### Fintype instances and extensionality -/

section Instances

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma eulerianCircuit_ext {G : Digraph V E} {e₀ : E}
    {c₁ c₂ : EulerianCircuit G e₀} (h : c₁.toEquiv = c₂.toEquiv) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [EulerianCircuit.mk.injEq]; exact h

omit [Fintype V] [Fintype E] [DecidableEq E] in
private lemma inArborescence_ext {G : Digraph V E} {w : V}
    {T₁ T₂ : InArborescence G w} (h : T₁.edge = T₂.edge) : T₁ = T₂ := by
  cases T₁; cases T₂; simp only [InArborescence.mk.injEq]; exact h

public section

noncomputable instance instFintypeEulerianCircuit (G : Digraph V E) (e₀ : E) :
    Fintype (EulerianCircuit G e₀) :=
  letI := Classical.decEq (EulerianCircuit G e₀)
  Fintype.ofInjective (fun c : EulerianCircuit G e₀ => c.toEquiv)
    (fun c₁ c₂ h => by cases c₁; cases c₂; simp only [EulerianCircuit.mk.injEq]; exact h)

noncomputable instance instFintypeInArborescence (G : Digraph V E) (w : V) :
    Fintype (InArborescence G w) :=
  letI := Classical.decEq (InArborescence G w)
  Fintype.ofInjective (fun T : InArborescence G w => T.edge)
    (fun T₁ T₂ h => by cases T₁; cases T₂; simp only [InArborescence.mk.injEq]; exact h)

end

end Instances

/-! ### Local orderings and fiber cardinality -/

section LocalOrder

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A local ordering of the outgoing edges at every vertex `v`, compatible with starting edge
`e₀` at `w` (placed first) and in-arborescence `T` (whose edge is placed last at every `v ≠ w`). -/
private structure LocalOrder (G : Digraph V E) (w : V) (e₀ : E) (he₀ : G.src e₀ = w)
    (hpos : ∀ v : V, 0 < G.outDeg v) (T : InArborescence G w) where
  ord : ∀ v : V, Fin (G.outDeg v) ≃ {e : E // G.src e = v}
  first_root : ord w ⟨0, hpos w⟩ = ⟨e₀, he₀⟩
  last_nonroot : ∀ (v : V) (hv : v ≠ w),
    ord v ⟨G.outDeg v - 1, Nat.sub_lt (hpos v) Nat.one_pos⟩ =
      ⟨T.edge ⟨v, hv⟩, T.src_eq ⟨v, hv⟩⟩

omit [Fintype V] [DecidableEq E] in
private lemma localOrder_ext {G : Digraph V E} {w : V} {e₀ : E} {he₀ : G.src e₀ = w}
    {hpos : ∀ v : V, 0 < G.outDeg v} {T : InArborescence G w}
    {L₁ L₂ : LocalOrder G w e₀ he₀ hpos T} (h : L₁.ord = L₂.ord) : L₁ = L₂ := by
  cases L₁; cases L₂; simp only [LocalOrder.mk.injEq]; exact h

private noncomputable instance instFintypeLocalOrder (G : Digraph V E) (w : V) (e₀ : E)
    (he₀ : G.src e₀ = w) (hpos : ∀ v : V, 0 < G.outDeg v) (T : InArborescence G w) :
    Fintype (LocalOrder G w e₀ he₀ hpos T) :=
  letI := Classical.decEq (LocalOrder G w e₀ he₀ hpos T)
  Fintype.ofInjective (fun L : LocalOrder G w e₀ he₀ hpos T => L.ord)
    (fun _ _ h => localOrder_ext h)

private lemma card_equiv_fixing_point {α : Type*} [Fintype α] [DecidableEq α]
    {d : ℕ} (hcard : Fintype.card α = d) (i₀ : Fin d) (a₀ : α) :
    Fintype.card {f : Fin d ≃ α // f i₀ = a₀} = (d - 1)! := by
  classical
  let e : {f : Fin d ≃ α // f i₀ = a₀} ≃ ({i : Fin d // i ≠ i₀} ≃ {a : α // a ≠ a₀}) :=
    { toFun := fun ⟨f, hf⟩ =>
        { toFun := fun ⟨i, hi⟩ => ⟨f i, fun h => hi (f.injective (h.trans hf.symm))⟩
          invFun := fun ⟨a, ha⟩ => ⟨f.symm a, fun h => ha (by rw [← hf, ← h, f.apply_symm_apply])⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (f.symm_apply_apply i)
          right_inv := fun ⟨a, _⟩ => Subtype.ext (f.apply_symm_apply a) }
      invFun := fun g =>
        ⟨{ toFun := fun i => if h : i = i₀ then a₀ else (g ⟨i, h⟩).val
           invFun := fun a => if h : a = a₀ then i₀ else (g.symm ⟨a, h⟩).val
           left_inv := fun i => by
             by_cases h : i = i₀
             · simp [h]
             · simp only [h, ↓reduceDIte]
               have hne : (g ⟨i, h⟩).val ≠ a₀ := (g ⟨i, h⟩).property
               simp only [hne, ↓reduceDIte]
               exact congr_arg Subtype.val (g.symm_apply_apply ⟨i, h⟩)
           right_inv := fun a => by
             by_cases h : a = a₀
             · simp [h]
             · simp only [h, ↓reduceDIte]
               have hne : (g.symm ⟨a, h⟩).val ≠ i₀ := (g.symm ⟨a, h⟩).property
               simp only [hne, ↓reduceDIte]
               exact congr_arg Subtype.val (g.apply_symm_apply ⟨a, h⟩) },
          by simp⟩
      left_inv := fun ⟨f, hf⟩ => by
        ext i
        by_cases h : i = i₀
        · simp [h, hf]
        · simp [h]
      right_inv := fun g => by
        ext ⟨i, hi⟩
        simp [hi] }
  rw [Fintype.card_congr e]
  have hc1 : Fintype.card {i : Fin d // i ≠ i₀} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hc2 : Fintype.card {a : α // a ≠ a₀} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
  have heq : {i : Fin d // i ≠ i₀} ≃ {a : α // a ≠ a₀} :=
    Fintype.equivOfCardEq (hc1.trans hc2.symm)
  rw [Fintype.card_congr (Equiv.equivCongr heq (Equiv.refl _)), Fintype.card_perm, hc2]

private lemma card_localOrder (G : Digraph V E) (w : V) (e₀ : E) (he₀ : G.src e₀ = w)
    (hpos : ∀ v : V, 0 < G.outDeg v) (T : InArborescence G w) :
    Fintype.card (LocalOrder G w e₀ he₀ hpos T) = ∏ v : V, (G.outDeg v - 1)! := by
  classical
  let idx : ∀ v : V, Fin (G.outDeg v) := fun v =>
    if v = w then ⟨0, hpos v⟩ else ⟨G.outDeg v - 1, Nat.sub_lt (hpos v) Nat.one_pos⟩
  let tgtEdge : ∀ v : V, {e : E // G.src e = v} := fun v =>
    if h : v = w then ⟨e₀, h.symm ▸ he₀⟩ else ⟨T.edge ⟨v, h⟩, T.src_eq ⟨v, h⟩⟩
  let e : LocalOrder G w e₀ he₀ hpos T ≃
      (∀ v : V, {f : Fin (G.outDeg v) ≃ {e : E // G.src e = v} // f (idx v) = tgtEdge v}) :=
    { toFun := fun L v => ⟨L.ord v, by
        by_cases h : v = w
        · subst h; simp only [idx, tgtEdge, ↓reduceIte, ↓reduceDIte]; exact L.first_root
        · simp only [idx, tgtEdge, h, ↓reduceIte, ↓reduceDIte]; exact L.last_nonroot v h⟩
      invFun := fun F =>
        ⟨fun v => (F v).val,
          by have h := (F w).property; simpa [idx, tgtEdge] using h,
          fun v hv => by have h := (F v).property; simpa [idx, tgtEdge, hv] using h⟩
      left_inv := fun _ => localOrder_ext rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun v _ => ?_
  apply card_equiv_fixing_point
  simp [Digraph.outDeg, Digraph.outEdges, Fintype.card_subtype]

end LocalOrder

/-! ### Forward map: from a rooted Eulerian circuit to `(InArborescence, LocalOrder)` -/

section ForwardMap

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
private lemma card_src_eq (G : Digraph V E) (v : V) :
    Fintype.card {e : E // G.src e = v} = G.outDeg v := by
  simp [Digraph.outDeg, Digraph.outEdges, Fintype.card_subtype]

/-- Sorted list of circuit indices at which `c` leaves vertex `v`. -/
private def exitPositions (G : Digraph V E) {e₀ : E} (c : EulerianCircuit G e₀) (v : V) :
    Finset (Fin (Fintype.card E)) :=
  Finset.univ.filter fun i => G.src (c.toEquiv i) = v

omit [Fintype V] [DecidableEq E] in
private lemma exitPositions_card (G : Digraph V E) {e₀ : E} (c : EulerianCircuit G e₀) (v : V) :
    (exitPositions G c v).card = G.outDeg v := by
  unfold exitPositions Digraph.outDeg Digraph.outEdges
  refine Finset.card_bij (fun i _ => c.toEquiv i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact c.toEquiv.injective h
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact ⟨c.toEquiv.symm e, by simp [he], c.toEquiv.apply_symm_apply e⟩

/-- The `Fin (outDeg v)`-indexed increasing enumeration of `exitPositions G c v`. -/
private noncomputable def exitOrderIso (G : Digraph V E) {e₀ : E}
    (c : EulerianCircuit G e₀) (v : V) :
    Fin (G.outDeg v) ≃o exitPositions G c v :=
  (Finset.orderIsoOfFin (exitPositions G c v) (exitPositions_card G c v))

/-- Local ordering induced by an Eulerian circuit `c` at vertex `v`: outgoing edges ordered by
their appearance along `c`. -/
private noncomputable def circuitOrd (G : Digraph V E) {e₀ : E}
    (c : EulerianCircuit G e₀) (v : V) :
    Fin (G.outDeg v) ≃ {e : E // G.src e = v} :=
  let iso := exitOrderIso G c v
  { toFun := fun k =>
      ⟨c.toEquiv (iso k).val, by
        have hm := (iso k).property
        simp only [exitPositions, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm⟩
    invFun := fun ⟨e, he⟩ =>
      iso.symm ⟨c.toEquiv.symm e, by
        simp only [exitPositions, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.apply_symm_apply]
        exact he⟩
    left_inv := fun k => by
      simp only [Equiv.symm_apply_apply, Subtype.coe_eta, OrderIso.symm_apply_apply]
    right_inv := fun ⟨e, he⟩ => by
      simp only [OrderIso.apply_symm_apply, Equiv.apply_symm_apply] }

omit [Fintype V] [DecidableEq E] in
private lemma circuitOrd_strictMono (G : Digraph V E) {e₀ : E}
    (c : EulerianCircuit G e₀) (v : V) :
    StrictMono (fun k : Fin (G.outDeg v) => c.toEquiv.symm (circuitOrd G c v k).val) := by
  intro k₁ k₂ hlt
  simp only [circuitOrd, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  exact (exitOrderIso G c v).strictMono hlt

omit [Fintype V] [DecidableEq E] in
private lemma circuitOrd_first_root (G : Digraph V E) {w : V} {e₀ : E} (he₀ : G.src e₀ = w)
    (hpos : ∀ v : V, 0 < G.outDeg v) (c : EulerianCircuit G e₀) :
    circuitOrd G c w ⟨0, hpos w⟩ = ⟨e₀, he₀⟩ := by
  have hm : (⟨0, Fintype.card_pos_iff.mpr ⟨e₀⟩⟩ : Fin (Fintype.card E)) ∈ exitPositions G c w := by
    simp [exitPositions, c.start_eq, he₀]
  have hle : ((exitOrderIso G c w ⟨0, hpos w⟩).val : Fin (Fintype.card E)) ≤
      ⟨0, Fintype.card_pos_iff.mpr ⟨e₀⟩⟩ := by
    let k := (exitOrderIso G c w).symm ⟨⟨0, Fintype.card_pos_iff.mpr ⟨e₀⟩⟩, hm⟩
    have h0k : (⟨0, hpos w⟩ : Fin (G.outDeg w)) ≤ k := Nat.zero_le k.val
    have hsub : exitOrderIso G c w ⟨0, hpos w⟩ ≤ ⟨⟨0, Fintype.card_pos_iff.mpr ⟨e₀⟩⟩, hm⟩ := by
      have := (exitOrderIso G c w).monotone h0k
      simpa [k] using this
    exact hsub
  have h0 : (exitOrderIso G c w ⟨0, hpos w⟩).val = ⟨0, Fintype.card_pos_iff.mpr ⟨e₀⟩⟩ :=
    Fin.ext (Nat.eq_zero_of_le_zero hle)
  ext
  simp [circuitOrd, h0, c.start_eq]

omit [Fintype V] [DecidableEq E] in
private lemma lastExit_lt_next (G : Digraph V E) {w : V} {e₀ : E} (he₀ : G.src e₀ = w)
    (hpos : ∀ v : V, 0 < G.outDeg v) (c : EulerianCircuit G e₀)
    {v : V} (_hv : v ≠ w) :
    let e := (circuitOrd G c v ⟨G.outDeg v - 1, Nat.sub_lt (hpos v) Nat.one_pos⟩).val
    let u := G.tgt e
    u = w ∨ (c.toEquiv.symm e).val <
      (c.toEquiv.symm (circuitOrd G c u ⟨G.outDeg u - 1, Nat.sub_lt (hpos u) Nat.one_pos⟩).val).val := by
  intro e u
  by_cases hu : u = w
  · exact Or.inl hu
  · right
    set i := c.toEquiv.symm e
    have hi_ne : i.val + 1 < Fintype.card E := by
      by_contra hge
      have hlast : i.val + 1 = Fintype.card E := by omega
      have hstep := c.step_eq i
      rw [Equiv.apply_symm_apply] at hstep
      have hmod : (i.val + 1) % Fintype.card E = 0 := by rw [hlast, Nat.mod_self]
      have hsrc : G.src (c.toEquiv ⟨(i.val + 1) % Fintype.card E,
          Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨e₀⟩)⟩) = w := by
        have : (⟨(i.val + 1) % Fintype.card E,
            Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨e₀⟩)⟩ : Fin (Fintype.card E)) =
            ⟨0, Fintype.card_pos_iff.mpr ⟨e₀⟩⟩ := Fin.ext hmod
        rw [this, c.start_eq, he₀]
      exact hu (hstep.trans hsrc)
    set j : Fin (Fintype.card E) := ⟨i.val + 1, hi_ne⟩
    have hj_mem : j ∈ exitPositions G c u := by
      simp only [exitPositions, Finset.mem_filter, Finset.mem_univ, true_and]
      have hstep := c.step_eq i
      rw [Equiv.apply_symm_apply] at hstep
      have hj_eq : (⟨(i.val + 1) % Fintype.card E,
          Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨e₀⟩)⟩ : Fin (Fintype.card E)) = j :=
        Fin.ext (Nat.mod_eq_of_lt hi_ne)
      rw [hj_eq] at hstep
      exact hstep.symm
    let k := (exitOrderIso G c u).symm ⟨j, hj_mem⟩
    have hk_le : k ≤ ⟨G.outDeg u - 1, Nat.sub_lt (hpos u) Nat.one_pos⟩ := by
      exact Nat.le_sub_one_of_lt k.isLt
    have hj_le : j ≤ (exitOrderIso G c u ⟨G.outDeg u - 1, Nat.sub_lt (hpos u) Nat.one_pos⟩).val := by
      have hsub : (⟨j, hj_mem⟩ : exitPositions G c u) ≤
          exitOrderIso G c u ⟨G.outDeg u - 1, Nat.sub_lt (hpos u) Nat.one_pos⟩ := by
        have := (exitOrderIso G c u).monotone hk_le
        simpa [k] using this
      exact hsub
    have he_eq : (c.toEquiv.symm
        (circuitOrd G c u ⟨G.outDeg u - 1, Nat.sub_lt (hpos u) Nat.one_pos⟩).val).val =
        ((exitOrderIso G c u ⟨G.outDeg u - 1, Nat.sub_lt (hpos u) Nat.one_pos⟩).val).val := by
      simp [circuitOrd]
    rw [he_eq]
    have hlt : i.val < j.val := Nat.lt_succ_self i.val
    exact lt_of_lt_of_le hlt hj_le

/-- The spanning in-arborescence rooted at `w` formed by the last-exit edges of circuit `c`. -/
private noncomputable def circuitArborescence (G : Digraph V E) {w : V} {e₀ : E}
    (he₀ : G.src e₀ = w) (hpos : ∀ v : V, 0 < G.outDeg v) (c : EulerianCircuit G e₀) :
    InArborescence G w where
  edge := fun v =>
    (circuitOrd G c v.val ⟨G.outDeg v.val - 1, Nat.sub_lt (hpos v.val) Nat.one_pos⟩).val
  src_eq := fun v =>
    (circuitOrd G c v.val ⟨G.outDeg v.val - 1, Nat.sub_lt (hpos v.val) Nat.one_pos⟩).property
  reaches := by
    let idx : V → ℕ := fun v =>
      (c.toEquiv.symm (circuitOrd G c v ⟨G.outDeg v - 1, Nat.sub_lt (hpos v) Nat.one_pos⟩).val).val
    have haux : ∀ n : ℕ, ∀ v : V, Fintype.card E - idx v ≤ n →
        ∃ k : ℕ, (parentNext G w fun u =>
          (circuitOrd G c u.val ⟨G.outDeg u.val - 1, Nat.sub_lt (hpos u.val) Nat.one_pos⟩).val)^[k] v = w := by
      intro n
      induction n with
      | zero =>
        intro v hv
        have hlt : idx v < Fintype.card E :=
          (c.toEquiv.symm _).isLt
        omega
      | succ n ih =>
        intro v hv
        by_cases hvw : v = w
        · exact ⟨0, hvw⟩
        · have hnext := lastExit_lt_next G he₀ hpos c hvw
          have hstep_eq : parentNext G w (fun u =>
              (circuitOrd G c u.val ⟨G.outDeg u.val - 1, Nat.sub_lt (hpos u.val) Nat.one_pos⟩).val) v =
              G.tgt (circuitOrd G c v ⟨G.outDeg v - 1, Nat.sub_lt (hpos v) Nat.one_pos⟩).val := by
            simp [parentNext, hvw]
          rcases hnext with huw | hlt
          · exact ⟨1, by simpa [hstep_eq] using huw⟩
          · set u := G.tgt (circuitOrd G c v ⟨G.outDeg v - 1, Nat.sub_lt (hpos v) Nat.one_pos⟩).val
            have hbound : Fintype.card E - idx u ≤ n := by
              have hlt' : idx v < idx u := hlt
              have hle : idx v < Fintype.card E := (c.toEquiv.symm _).isLt
              omega
            obtain ⟨k, hk⟩ := ih u hbound
            exact ⟨k + 1, by rw [Function.iterate_succ_apply, hstep_eq]; exact hk⟩
    intro v
    exact haux (Fintype.card E) v (Nat.sub_le _ _)

/-- Forward map of the BEST bijection: from an Eulerian circuit `c` to its last-exit
in-arborescence and compatible local ordering. -/
private noncomputable def toArbAndOrder (G : Digraph V E) {w : V} {e₀ : E}
    (he₀ : G.src e₀ = w) (hpos : ∀ v : V, 0 < G.outDeg v) (c : EulerianCircuit G e₀) :
    Σ T : InArborescence G w, LocalOrder G w e₀ he₀ hpos T :=
  ⟨circuitArborescence G he₀ hpos c,
    ⟨circuitOrd G c, circuitOrd_first_root G he₀ hpos c, fun _ _ => rfl⟩⟩

end ForwardMap

/-! ### Backward map: greedy walk from `(InArborescence, LocalOrder)` to an Eulerian circuit -/

section BackwardMap

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- State of the greedy walk after `t` steps: current vertex and per-vertex out-edge usage count. -/
private def walkState (G : Digraph V E) (w : V)
    (ord : ∀ v : V, Fin (G.outDeg v) ≃ {e : E // G.src e = v}) : ℕ → V × (V → ℕ)
  | 0 => (w, fun _ => 0)
  | t + 1 =>
    let st := walkState G w ord t
    let v := st.1
    let cnt := st.2
    if h : cnt v < G.outDeg v then
      let e := (ord v ⟨cnt v, h⟩).val
      (G.tgt e, Function.update cnt v (cnt v + 1))
    else st

/-- The edge traversed at step `t` of the greedy walk, if not yet stuck. -/
private def walkEdgeOpt (G : Digraph V E) (w : V)
    (ord : ∀ v : V, Fin (G.outDeg v) ≃ {e : E // G.src e = v}) (t : ℕ) : Option E :=
  let st := walkState G w ord t
  if h : st.2 st.1 < G.outDeg st.1 then some (ord st.1 ⟨st.2 st.1, h⟩).val else none

omit [Fintype V] [DecidableEq E] in
private lemma walkState_cnt_le (G : Digraph V E) (w : V)
    (ord : ∀ v : V, Fin (G.outDeg v) ≃ {e : E // G.src e = v}) (t : ℕ) (u : V) :
    (walkState G w ord t).2 u ≤ G.outDeg u := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    simp only [walkState]
    split_ifs with h
    · by_cases hu : u = (walkState G w ord t).1
      · subst hu; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hu]; exact ih
    · exact ih

omit [Fintype V] [DecidableEq E] in
private lemma walkState_cnt_mono (G : Digraph V E) (w : V)
    (ord : ∀ v : V, Fin (G.outDeg v) ≃ {e : E // G.src e = v}) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (u : V) :
    (walkState G w ord t₁).2 u ≤ (walkState G w ord t₂).2 u := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    simp only [walkState]
    split_ifs with hlt
    · by_cases hu : u = (walkState G w ord m).1
      · subst hu; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hu]; exact ih
    · exact ih

/-- Number of steps `s < t` that traversed an edge entering `u`. -/
private def inUsed (G : Digraph V E) (w : V)
    (ord : ∀ v : V, Fin (G.outDeg v) ≃ {e : E // G.src e = v}) (t : ℕ) (u : V) : ℕ :=
  ((Finset.range t).filter fun s => (walkEdgeOpt G w ord s).map G.tgt == some u).card

omit [Fintype V] [DecidableEq E] in
/-- Fundamental degree-conservation invariant of the greedy walk. -/
private lemma walkState_conservation (G : Digraph V E) (w : V)
    (ord : ∀ v : V, Fin (G.outDeg v) ≃ {e : E // G.src e = v}) (t : ℕ) (u : V) :
    (walkState G w ord t).2 u + (if u = (walkState G w ord t).1 then 1 else 0) =
      inUsed G w ord t u + (if u = w then 1 else 0) := by
  induction t with
  | zero =>
    simp [walkState, inUsed]
    rfl
  | succ t ih =>
    set v := (walkState G w ord t).1
    set cnt := (walkState G w ord t).2
    have hstep_in : inUsed G w ord (t + 1) u = inUsed G w ord t u +
        (if h : cnt v < G.outDeg v then if G.tgt (ord v ⟨cnt v, h⟩).val = u then 1 else 0 else 0) := by
      unfold inUsed
      rw [Finset.range_add_one, Finset.filter_insert]
      have hnotmem : t ∉ (Finset.range t).filter (fun s =>
          (walkEdgeOpt G w ord s).map G.tgt == some u) := by simp
      by_cases h : cnt v < G.outDeg v
      · have hopt : walkEdgeOpt G w ord t = some (ord v ⟨cnt v, h⟩).val := by
          simp [walkEdgeOpt, v, cnt, h]
        rw [hopt]
        by_cases htgt : G.tgt (ord v ⟨cnt v, h⟩).val = u
        · simp [h, htgt]
        · simp [h, htgt]
      · have hopt : walkEdgeOpt G w ord t = none := by
          simp [walkEdgeOpt, v, cnt, h]
        rw [hopt]
        simp [h]
    rw [hstep_in]
    simp only [walkState]
    change (if h : cnt v < G.outDeg v then (G.tgt (ord v ⟨cnt v, h⟩).val, Function.update cnt v (cnt v + 1)) else (v, cnt)).2 u +
      (if u = (if h : cnt v < G.outDeg v then (G.tgt (ord v ⟨cnt v, h⟩).val, Function.update cnt v (cnt v + 1)) else (v, cnt)).1 then 1 else 0) = _
    by_cases h : cnt v < G.outDeg v
    · simp only [h, ↓reduceDIte]
      set e := (ord v ⟨cnt v, h⟩).val
      have ih' : cnt u + (if u = v then 1 else 0) = inUsed G w ord t u + (if u = w then 1 else 0) := ih
      by_cases huv : u = v <;> by_cases hut : G.tgt e = u
      · have h1 : Function.update cnt v (cnt v + 1) u = cnt u + 1 := by rw [huv, Function.update_self]
        have h2 : (if u = G.tgt e then (1 : ℕ) else 0) = 1 := by simp [hut]
        have h3 : (if G.tgt e = u then (1 : ℕ) else 0) = 1 := by simp [hut]
        have h4 : (if u = v then (1 : ℕ) else 0) = 1 := by simp [huv]
        rw [h1, h2, h3]; rw [h4] at ih'; omega
      · have h1 : Function.update cnt v (cnt v + 1) u = cnt u + 1 := by rw [huv, Function.update_self]
        have h2 : (if u = G.tgt e then (1 : ℕ) else 0) = 0 := by simp [Ne.symm hut]
        have h3 : (if G.tgt e = u then (1 : ℕ) else 0) = 0 := by simp [hut]
        have h4 : (if u = v then (1 : ℕ) else 0) = 1 := by simp [huv]
        rw [h1, h2, h3]; rw [h4] at ih'; omega
      · have h1 : Function.update cnt v (cnt v + 1) u = cnt u := Function.update_of_ne huv _ _
        have h2 : (if u = G.tgt e then (1 : ℕ) else 0) = 1 := by simp [hut]
        have h3 : (if G.tgt e = u then (1 : ℕ) else 0) = 1 := by simp [hut]
        have h4 : (if u = v then (1 : ℕ) else 0) = 0 := by simp [huv]
        rw [h1, h2, h3]; rw [h4] at ih'; omega
      · have h1 : Function.update cnt v (cnt v + 1) u = cnt u := Function.update_of_ne huv _ _
        have h2 : (if u = G.tgt e then (1 : ℕ) else 0) = 0 := by simp [Ne.symm hut]
        have h3 : (if G.tgt e = u then (1 : ℕ) else 0) = 0 := by simp [hut]
        have h4 : (if u = v then (1 : ℕ) else 0) = 0 := by simp [huv]
        rw [h1, h2, h3]; rw [h4] at ih'; omega
    · simp only [h, ↓reduceDIte, add_zero]
      exact ih

omit [Fintype V] [DecidableEq E] in
private lemma ord_val_eq_imp_idx_eq (G : Digraph V E)
    (ord : ∀ v : V, Fin (G.outDeg v) ≃ {e : E // G.src e = v})
    {v₁ v₂ : V} {k₁ : Fin (G.outDeg v₁)} {k₂ : Fin (G.outDeg v₂)}
    (h : (ord v₁ k₁).val = (ord v₂ k₂).val) :
    v₁ = v₂ ∧ k₁.val = k₂.val := by
  have hv : v₁ = v₂ := by
    have h1 := (ord v₁ k₁).property
    have h2 := (ord v₂ k₂).property
    rw [h] at h1
    exact h1.symm.trans h2
  subst hv
  refine ⟨rfl, ?_⟩
  have hsub : ord v₁ k₁ = ord v₁ k₂ := Subtype.ext h
  exact congr_arg Fin.val ((ord v₁).injective hsub)

omit [Fintype V] [DecidableEq E] in
private lemma walkEdgeOpt_injective (G : Digraph V E) (w : V)
    (ord : ∀ v : V, Fin (G.outDeg v) ≃ {e : E // G.src e = v})
    {s₁ s₂ : ℕ} {e : E}
    (h1 : walkEdgeOpt G w ord s₁ = some e) (h2 : walkEdgeOpt G w ord s₂ = some e) :
    s₁ = s₂ := by
  wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
  · exact (this h2 h1 (Nat.le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exfalso
    unfold walkEdgeOpt at h1 h2
    dsimp only at h1 h2
    split_ifs at h1 with hc1
    split_ifs at h2 with hc2
    have he : (ord (walkState G w ord s₁).1 ⟨_, hc1⟩).val =
        (ord (walkState G w ord s₂).1 ⟨_, hc2⟩).val :=
      (Option.some.inj h1).trans (Option.some.inj h2).symm
    obtain ⟨hv, hcnt_eq⟩ := ord_val_eq_imp_idx_eq G ord he
    have hcnt_step : (walkState G w ord s₁).2 (walkState G w ord s₁).1 + 1 ≤
        (walkState G w ord (s₁ + 1)).2 (walkState G w ord s₁).1 := by
      simp [walkState, hc1]
    have hle1 : s₁ + 1 ≤ s₂ := Nat.succ_le_of_lt hlt
    have hcnt_mono := walkState_cnt_mono G w ord hle1 (walkState G w ord s₁).1
    have hcnt_s2 : (walkState G w ord s₂).2 (walkState G w ord s₁).1 =
        (walkState G w ord s₂).2 (walkState G w ord s₂).1 :=
      congr_arg (walkState G w ord s₂).2 hv
    have hcnt_eq' : (walkState G w ord s₁).2 (walkState G w ord s₁).1 =
        (walkState G w ord s₂).2 (walkState G w ord s₂).1 := hcnt_eq
    omega

omit [Fintype V] [DecidableEq E] in
private lemma inUsed_le_inDeg (G : Digraph V E) (w : V) (e₀ : E)
    (ord : ∀ v : V, Fin (G.outDeg v) ≃ {e : E // G.src e = v}) (t : ℕ) (u : V) :
    inUsed G w ord t u ≤ G.inDeg u := by
  unfold inUsed Digraph.inDeg Digraph.inEdges
  refine Finset.card_le_card_of_injOn (fun s => (walkEdgeOpt G w ord s).getD e₀) ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
      true_and] at hs ⊢
    cases hopt : walkEdgeOpt G w ord s with
    | none => simp [hopt] at hs
    | some e =>
      simp only [hopt, Option.map_some, Option.getD_some, beq_iff_eq, Option.some.injEq] at hs ⊢
      exact hs.2
  · intro s₁ hs₁ s₂ hs₂ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
    cases h1 : walkEdgeOpt G w ord s₁ with
    | none => simp [h1] at hs₁
    | some e₁ =>
      cases h2 : walkEdgeOpt G w ord s₂ with
      | none => simp [h2] at hs₂
      | some e₂ =>
        simp only [h1, h2, Option.getD_some] at h
        subst h
        exact walkEdgeOpt_injective G w ord h1 h2

omit [Fintype V] in
private lemma inUsed_lt_inDeg_of_unused (G : Digraph V E) (w : V) (e₀ : E)
    (ord : ∀ v : V, Fin (G.outDeg v) ≃ {e : E // G.src e = v}) (t : ℕ)
    {e_miss : E} (hmiss : ∀ s < t, walkEdgeOpt G w ord s ≠ some e_miss) :
    inUsed G w ord t (G.tgt e_miss) < G.inDeg (G.tgt e_miss) := by
  unfold inUsed Digraph.inDeg Digraph.inEdges
  have hmem : e_miss ∈ Finset.univ.filter (fun e => G.tgt e = G.tgt e_miss) := by simp
  have hle : ((Finset.range t).filter fun s =>
      (walkEdgeOpt G w ord s).map G.tgt == some (G.tgt e_miss)).card ≤
      ((Finset.univ.filter fun e => G.tgt e = G.tgt e_miss).erase e_miss).card := by
    refine Finset.card_le_card_of_injOn (fun s => (walkEdgeOpt G w ord s).getD e₀) ?_ ?_
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_erase,
        Finset.mem_univ, true_and] at hs ⊢
      cases hopt : walkEdgeOpt G w ord s with
      | none => simp [hopt] at hs
      | some e =>
        simp only [hopt, Option.map_some, Option.getD_some, beq_iff_eq, Option.some.injEq] at hs ⊢
        exact ⟨fun heq => hmiss s hs.1 (by rw [hopt, heq]), hs.2⟩
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
      cases h1 : walkEdgeOpt G w ord s₁ with
      | none => simp [h1] at hs₁
      | some e₁ =>
        cases h2 : walkEdgeOpt G w ord s₂ with
        | none => simp [h2] at hs₂
        | some e₂ =>
          simp only [h1, h2, Option.getD_some] at h
          subst h
          exact walkEdgeOpt_injective G w ord h1 h2
  have hlt := Finset.card_erase_lt_of_mem hmem
  omega

omit [Fintype V] [DecidableEq E] in
private lemma walkEdgeOpt_ne_of_cnt_le (G : Digraph V E) (w : V)
    (ord : ∀ v : V, Fin (G.outDeg v) ≃ {e : E // G.src e = v})
    {t : ℕ} {v : V} {k : Fin (G.outDeg v)}
    (hcnt : (walkState G w ord t).2 v ≤ k.val) :
    ∀ s < t, walkEdgeOpt G w ord s ≠ some (ord v k).val := by
  intro s hs heq
  unfold walkEdgeOpt at heq
  dsimp only at heq
  split_ifs at heq with hlt
  have he : (ord (walkState G w ord s).1 ⟨_, hlt⟩).val = (ord v k).val := Option.some.inj heq
  obtain ⟨hv, hk_eq⟩ := ord_val_eq_imp_idx_eq G ord he
  have hstep : (walkState G w ord s).2 (walkState G w ord s).1 + 1 ≤
      (walkState G w ord (s + 1)).2 (walkState G w ord s).1 := by
    simp [walkState, hlt]
  have hle1 : s + 1 ≤ t := Nat.succ_le_of_lt hs
  have hmono := walkState_cnt_mono G w ord hle1 (walkState G w ord s).1
  have hcnt_v : (walkState G w ord t).2 (walkState G w ord s).1 = (walkState G w ord t).2 v :=
    congr_arg (walkState G w ord t).2 hv
  have hk_eq' : (walkState G w ord s).2 (walkState G w ord s).1 = k.val := hk_eq
  omega

omit [DecidableEq E] in
private lemma sum_outDeg_eq_card (G : Digraph V E) :
    ∑ v : V, G.outDeg v = Fintype.card E := by
  unfold Digraph.outDeg Digraph.outEdges
  have h := Finset.card_eq_sum_card_fiberwise (f := G.src) (s := (Finset.univ : Finset E))
    (t := (Finset.univ : Finset V)) (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

omit [DecidableEq E] in
private lemma walkState_sum_cnt (G : Digraph V E) (w : V)
    (ord : ∀ v : V, Fin (G.outDeg v) ≃ {e : E // G.src e = v}) {t : ℕ}
    (hnotstuck : ∀ s < t, (walkState G w ord s).2 (walkState G w ord s).1 <
      G.outDeg (walkState G w ord s).1) :
    ∑ u : V, (walkState G w ord t).2 u = t := by
  induction t with
  | zero => simp [walkState]
  | succ t ih =>
    have ht := hnotstuck t (Nat.lt_succ_self t)
    have hprev := ih (fun s hs => hnotstuck s (Nat.lt_succ_of_lt hs))
    simp only [walkState, ht, ↓reduceDIte]
    have hsum : ∑ u : V, Function.update (walkState G w ord t).2 (walkState G w ord t).1
        ((walkState G w ord t).2 (walkState G w ord t).1 + 1) u =
        (∑ u : V, (walkState G w ord t).2 u) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (walkState G w ord t).1),
        ← Finset.add_sum_erase _ (walkState G w ord t).2 (Finset.mem_univ (walkState G w ord t).1)]
      simp only [Function.update_self]
      have hcongr : ∑ x ∈ Finset.univ.erase (walkState G w ord t).1,
          Function.update (walkState G w ord t).2 (walkState G w ord t).1
            ((walkState G w ord t).2 (walkState G w ord t).1 + 1) x =
          ∑ x ∈ Finset.univ.erase (walkState G w ord t).1, (walkState G w ord t).2 x :=
        Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
      rw [hcongr]
      omega
    rw [hsum, hprev]

private lemma walkState_not_stuck (G : Digraph V E) (hbal : G.IsBalanced)
    {w : V} {e₀ : E} (he₀ : G.src e₀ = w) (hpos : ∀ v : V, 0 < G.outDeg v)
    (T : InArborescence G w) (L : LocalOrder G w e₀ he₀ hpos T) :
    ∀ t < Fintype.card E,
      (walkState G w L.ord t).2 (walkState G w L.ord t).1 <
        G.outDeg (walkState G w L.ord t).1 := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    by_contra hstuck
    have hge : G.outDeg (walkState G w L.ord t).1 ≤ (walkState G w L.ord t).2 (walkState G w L.ord t).1 :=
      Nat.le_of_not_lt hstuck
    have heq_cnt : (walkState G w L.ord t).2 (walkState G w L.ord t).1 =
        G.outDeg (walkState G w L.ord t).1 :=
      le_antisymm (walkState_cnt_le G w L.ord t _) hge
    -- First show `(walkState G w L.ord t).1 = w`.
    have hv_eq_w : (walkState G w L.ord t).1 = w := by
      by_contra hne
      have hcons := walkState_conservation G w L.ord t (walkState G w L.ord t).1
      simp only [↓reduceIte, hne] at hcons
      have hin_le := inUsed_le_inDeg G w e₀ L.ord t (walkState G w L.ord t).1
      have hbal_v := hbal (walkState G w L.ord t).1
      omega
    -- Hence `cnt u = inUsed t u` for every `u : V`.
    have hcnt_eq_in : ∀ u : V, (walkState G w L.ord t).2 u = inUsed G w L.ord t u := by
      intro u
      have hcons := walkState_conservation G w L.ord t u
      rw [hv_eq_w] at hcons
      omega
    -- Since `t < Fintype.card E = ∑ u, outDeg u` and `∑ u, cnt u = t`, some `u` has `cnt u < outDeg u`.
    have hsum_t : ∑ u : V, (walkState G w L.ord t).2 u = t :=
      walkState_sum_cnt G w L.ord fun s hs => ih s hs (lt_trans hs ht)
    have hexists : ∃ u : V, (walkState G w L.ord t).2 u < G.outDeg u := by
      by_contra hall
      push Not at hall
      have hle_sum : ∑ u : V, G.outDeg u ≤ ∑ u : V, (walkState G w L.ord t).2 u :=
        Finset.sum_le_sum fun u _ => hall u
      rw [sum_outDeg_eq_card, hsum_t] at hle_sum
      omega
    obtain ⟨u, hu⟩ := hexists
    -- Propagate `cnt u < outDeg u` along `parentNext G w T.edge` to reach `w`!
    have hprop : ∀ k : ℕ, ∀ x : V,
        (walkState G w L.ord t).2 x < G.outDeg x →
        (walkState G w L.ord t).2 ((parentNext G w T.edge)^[k] x) <
          G.outDeg ((parentNext G w T.edge)^[k] x) := by
      intro k
      induction k with
      | zero => intro x hx; exact hx
      | succ k ihk =>
        intro x hx
        rw [Function.iterate_succ_apply]
        by_cases hxw : x = w
        · rw [hxw] at hx ⊢
          simp only [parentNext, ↓reduceDIte]
          exact ihk w hx
        · apply ihk
          have hlast_idx : (walkState G w L.ord t).2 x ≤ G.outDeg x - 1 := by omega
          have hmiss : ∀ s < t, walkEdgeOpt G w L.ord s ≠
              some (L.ord x ⟨G.outDeg x - 1, Nat.sub_lt (hpos x) Nat.one_pos⟩).val :=
            walkEdgeOpt_ne_of_cnt_le G w L.ord hlast_idx
          have hlast_eq : (L.ord x ⟨G.outDeg x - 1, Nat.sub_lt (hpos x) Nat.one_pos⟩).val =
              T.edge ⟨x, hxw⟩ := congr_arg Subtype.val (L.last_nonroot x hxw)
          rw [hlast_eq] at hmiss
          have hin_lt := inUsed_lt_inDeg_of_unused G w e₀ L.ord t hmiss
          have hnext : parentNext G w T.edge x = G.tgt (T.edge ⟨x, hxw⟩) := by
            simp [parentNext, hxw]
          rw [hnext, hcnt_eq_in, hbal]
          exact hin_lt
    obtain ⟨k, hk⟩ := T.reaches u
    have hw_lt : (walkState G w L.ord t).2 w < G.outDeg w := by
      have := hprop k u hu
      rwa [hk] at this
    rw [hv_eq_w] at heq_cnt
    omega

/-- Backward map of the BEST bijection: the greedy walk produces a rooted Eulerian circuit. -/
private noncomputable def fromArbAndOrder (G : Digraph V E) (hbal : G.IsBalanced)
    {w : V} {e₀ : E} (he₀ : G.src e₀ = w) (hpos : ∀ v : V, 0 < G.outDeg v)
    (T : InArborescence G w) (L : LocalOrder G w e₀ he₀ hpos T) :
    EulerianCircuit G e₀ := by
  have hns := walkState_not_stuck G hbal he₀ hpos T L
  let f : Fin (Fintype.card E) → E := fun i =>
    (L.ord (walkState G w L.ord i.val).1 ⟨(walkState G w L.ord i.val).2 _, hns i.val i.isLt⟩).val
  have hf_opt : ∀ i : Fin (Fintype.card E), walkEdgeOpt G w L.ord i.val = some (f i) := fun i => by
    simp [walkEdgeOpt, hns i.val i.isLt, f]
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact walkEdgeOpt_injective G w L.ord (hf_opt i) (by rw [hij]; exact hf_opt j)
  let eqv : Fin (Fintype.card E) ≃ E :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, Fintype.card_fin _⟩)
  have hstart : eqv ⟨0, Fintype.card_pos_iff.mpr ⟨e₀⟩⟩ = e₀ := by
    change f ⟨0, _⟩ = e₀
    simp only [f, walkState]
    exact congr_arg Subtype.val L.first_root
  have hsrc : ∀ i : Fin (Fintype.card E), G.src (f i) = (walkState G w L.ord i.val).1 := fun i =>
    (L.ord (walkState G w L.ord i.val).1 ⟨_, hns i.val i.isLt⟩).property
  have htgt : ∀ i : Fin (Fintype.card E), G.tgt (f i) = (walkState G w L.ord (i.val + 1)).1 :=
    fun i => by simp [walkState, hns i.val i.isLt, f]
  have hend : (walkState G w L.ord (Fintype.card E)).1 = w := by
    have hsum := walkState_sum_cnt G w L.ord hns
    have hall : ∀ u : V, (walkState G w L.ord (Fintype.card E)).2 u = G.outDeg u := by
      intro u
      by_contra hne
      have hlt : (walkState G w L.ord (Fintype.card E)).2 u < G.outDeg u :=
        lt_of_le_of_ne (walkState_cnt_le G w L.ord _ u) hne
      have hsum_lt : ∑ x : V, (walkState G w L.ord (Fintype.card E)).2 x <
          ∑ x : V, G.outDeg x :=
        Finset.sum_lt_sum (fun x _ => walkState_cnt_le G w L.ord _ x)
          ⟨u, Finset.mem_univ u, hlt⟩
      rw [hsum, sum_outDeg_eq_card] at hsum_lt
      exact lt_irrefl _ hsum_lt
    by_contra hne
    have hcons := walkState_conservation G w L.ord (Fintype.card E)
      (walkState G w L.ord (Fintype.card E)).1
    simp only [↓reduceIte, hne, hall] at hcons
    have hin_le := inUsed_le_inDeg G w e₀ L.ord (Fintype.card E)
      (walkState G w L.ord (Fintype.card E)).1
    have hbal_v := hbal (walkState G w L.ord (Fintype.card E)).1
    omega
  refine ⟨eqv, hstart, fun i => ?_⟩
  change G.tgt (f i) = G.src (f ⟨(i.val + 1) % Fintype.card E, _⟩)
  rw [htgt i, hsrc]
  by_cases hlast : i.val + 1 < Fintype.card E
  · simp [Nat.mod_eq_of_lt hlast]
  · have heq : i.val + 1 = Fintype.card E := by omega
    rw [heq, hend]
    simp [Nat.mod_self, walkState]

/-! ### Round-trip identities for the BEST bijection -/

private lemma from_to_inv (G : Digraph V E) (hbal : G.IsBalanced)
    {w : V} {e₀ : E} (he₀ : G.src e₀ = w) (hpos : ∀ v : V, 0 < G.outDeg v)
    (c : EulerianCircuit G e₀) :
    fromArbAndOrder G hbal he₀ hpos
      (toArbAndOrder G he₀ hpos c).1 (toArbAndOrder G he₀ hpos c).2 = c := by
  let ord := circuitOrd G c
  have hns : ∀ t < Fintype.card E,
      (walkState G w ord t).2 (walkState G w ord t).1 < G.outDeg (walkState G w ord t).1 :=
    walkState_not_stuck G hbal he₀ hpos
      (toArbAndOrder G he₀ hpos c).1 (toArbAndOrder G he₀ hpos c).2
  have hstate : ∀ t ≤ Fintype.card E,
      (∀ u : V, (walkState G w ord t).2 u =
        ((exitPositions G c u).filter fun i => i.val < t).card) ∧
      (∀ ht : t < Fintype.card E,
        (walkState G w ord t).1 = G.src (c.toEquiv ⟨t, ht⟩)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun u => by simp [walkState], fun ht => ?_⟩
      simp only [walkState, c.start_eq, he₀]
    | succ t ih =>
      intro ht_le
      have ht_lt : t < Fintype.card E := Nat.lt_of_succ_le ht_le
      obtain ⟨hcnt, hv⟩ := ih (Nat.le_of_lt ht_lt)
      set i : Fin (Fintype.card E) := ⟨t, ht_lt⟩
      set v := G.src (c.toEquiv i)
      have hv_eq : (walkState G w ord t).1 = v := hv ht_lt
      have hcnt_lt : (walkState G w ord t).2 v < G.outDeg v := by
        rw [← hv_eq]; exact hns t ht_lt
      -- Show `(ord v ⟨cnt v, _⟩).val = c.toEquiv i`.
      have hi_mem : i ∈ exitPositions G c v := by simp [exitPositions, v]
      let k := (exitOrderIso G c v).symm ⟨i, hi_mem⟩
      have hk_val : k.val = ((exitPositions G c v).filter fun j => j.val < t).card := by
        have hbij : ((exitPositions G c v).filter fun j => j.val < t).card =
            ((Finset.univ : Finset (Fin (G.outDeg v))).filter fun m => m.val < k.val).card := by
          refine Finset.card_bij (fun j _ => (exitOrderIso G c v).symm ⟨j, ?_⟩) ?_ ?_ ?_
          · exact (Finset.mem_filter.mp (by assumption)).1
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have hlt : (⟨j, hj.1⟩ : exitPositions G c v) < ⟨i, hi_mem⟩ := hj.2
            exact (exitOrderIso G c v).symm.strictMono hlt
          · intro j₁ hj₁ j₂ hj₂ h
            have := congr_arg (fun m => (exitOrderIso G c v m).val) h
            simpa using this
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            refine ⟨(exitOrderIso G c v m).val, ?_, by simp⟩
            simp only [Finset.mem_filter]
            refine ⟨(exitOrderIso G c v m).property, ?_⟩
            have hlt : (exitOrderIso G c v m) < (exitOrderIso G c v k) :=
              (exitOrderIso G c v).strictMono hm
            have hk_eq : (exitOrderIso G c v k).val = i :=
              congr_arg Subtype.val ((exitOrderIso G c v).apply_symm_apply ⟨i, hi_mem⟩)
            have hlt' : (exitOrderIso G c v m).val < (exitOrderIso G c v k).val := hlt
            rw [hk_eq] at hlt'
            exact hlt'
        rw [hbij]
        have hcard_lt : ((Finset.univ : Finset (Fin (G.outDeg v))).filter fun m =>
            m.val < k.val).card = k.val := by
          have : ((Finset.univ : Finset (Fin (G.outDeg v))).filter fun m =>
              m.val < k.val) = (Finset.range k.val).attach.map
                ⟨fun x => ⟨x.val, lt_trans (Finset.mem_range.mp x.property) k.isLt⟩,
                  fun x y h => Subtype.ext (congr_arg Fin.val h)⟩ := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hm; exact ⟨m.val, hm, rfl⟩
            · rintro ⟨a, ha, rfl⟩; exact ha
          rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
        exact hcard_lt.symm
      have hedge : (ord v ⟨(walkState G w ord t).2 v, hcnt_lt⟩).val = c.toEquiv i := by
        have hidx : (⟨(walkState G w ord t).2 v, hcnt_lt⟩ : Fin (G.outDeg v)) = k :=
          Fin.ext ((hcnt v).trans hk_val.symm)
        rw [hidx]
        simp [ord, circuitOrd, k]
      have hord_step : (ord (walkState G w ord t).1 ⟨_, hns t ht_lt⟩).val = c.toEquiv i := by
        have hidx_eq : ∀ (v₁ v₂ : V) (hv : v₁ = v₂) (h1 : (walkState G w ord t).2 v₁ < G.outDeg v₁)
            (h2 : (walkState G w ord t).2 v₂ < G.outDeg v₂),
            (ord v₁ ⟨(walkState G w ord t).2 v₁, h1⟩).val =
            (ord v₂ ⟨(walkState G w ord t).2 v₂, h2⟩).val := by
          rintro _ _ rfl _ _; rfl
        rw [hidx_eq _ v hv_eq (hns t ht_lt) hcnt_lt]
        exact hedge
      constructor
      · intro u
        have hstep_cnt : (walkState G w ord (t + 1)).2 u =
            Function.update (walkState G w ord t).2 v ((walkState G w ord t).2 v + 1) u := by
          have hst : (walkState G w ord (t + 1)).2 =
              Function.update (walkState G w ord t).2 (walkState G w ord t).1
                ((walkState G w ord t).2 (walkState G w ord t).1 + 1) := by
            simp [walkState, hns t ht_lt]
          rw [hst, hv_eq]
        rw [hstep_cnt]
        by_cases huv : u = v
        · rw [huv, Function.update_self, hcnt v]
          have hfilt : (exitPositions G c v).filter (fun j => j.val < t + 1) =
              insert i ((exitPositions G c v).filter (fun j => j.val < t)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff, i]
            constructor
            · rintro ⟨hj, hlt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
              · exact Or.inr ⟨hj, h1⟩
              · exact Or.inl h2
            · rintro (hje | ⟨hj, h1⟩)
              · have hji : j = i := Fin.ext hje
                rw [hji]
                exact ⟨hi_mem, Nat.lt_succ_self _⟩
              · exact ⟨hj, Nat.lt_succ_of_lt h1⟩
          rw [hfilt, Finset.card_insert_of_notMem (by simp [i])]
        · rw [Function.update_of_ne huv, hcnt u]
          congr 1
          ext j
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hj, h1⟩
            exact ⟨hj, Nat.lt_succ_of_lt h1⟩
          · rintro ⟨hj, hlt⟩
            refine ⟨hj, ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact h1
            · exfalso
              have hji : j = i := Fin.ext h2
              rw [hji] at hj
              simp only [exitPositions, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact huv hj.symm
      · intro ht1
        have hstep_v : (walkState G w ord (t + 1)).1 =
            G.tgt (ord (walkState G w ord t).1 ⟨_, hns t ht_lt⟩).val := by
          simp [walkState, hns t ht_lt]
        rw [hstep_v, hord_step]
        have hstep := c.step_eq i
        have hmod : (⟨(i.val + 1) % Fintype.card E,
            Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨e₀⟩)⟩ : Fin (Fintype.card E)) =
            ⟨t + 1, ht1⟩ := Fin.ext (Nat.mod_eq_of_lt ht1)
        rw [hmod] at hstep
        exact hstep
  apply eulerianCircuit_ext
  ext i
  obtain ⟨hcnt, hv⟩ := hstate i.val (Nat.le_of_lt i.isLt)
  set v := G.src (c.toEquiv i)
  have hv_eq : (walkState G w ord i.val).1 = v := hv i.isLt
  have hi_mem : i ∈ exitPositions G c v := by simp [exitPositions, v]
  let k := (exitOrderIso G c v).symm ⟨i, hi_mem⟩
  have hk_val : k.val = ((exitPositions G c v).filter fun j => j.val < i.val).card := by
    have hbij : ((exitPositions G c v).filter fun j => j.val < i.val).card =
        ((Finset.univ : Finset (Fin (G.outDeg v))).filter fun m => m.val < k.val).card := by
      refine Finset.card_bij (fun j _ => (exitOrderIso G c v).symm ⟨j, ?_⟩) ?_ ?_ ?_
      · exact (Finset.mem_filter.mp (by assumption)).1
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (exitOrderIso G c v).symm.strictMono (show (⟨j, hj.1⟩ : exitPositions G c v) < ⟨i, hi_mem⟩ from hj.2)
      · intro j₁ hj₁ j₂ hj₂ h
        have := congr_arg (fun m => (exitOrderIso G c v m).val) h
        simpa using this
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        refine ⟨(exitOrderIso G c v m).val, ?_, by simp⟩
        simp only [Finset.mem_filter]
        refine ⟨(exitOrderIso G c v m).property, ?_⟩
        have hlt : (exitOrderIso G c v m) < (exitOrderIso G c v k) :=
          (exitOrderIso G c v).strictMono hm
        have hk_eq : (exitOrderIso G c v k).val = i :=
          congr_arg Subtype.val ((exitOrderIso G c v).apply_symm_apply ⟨i, hi_mem⟩)
        have hlt' : (exitOrderIso G c v m).val < (exitOrderIso G c v k).val := hlt
        rw [hk_eq] at hlt'
        exact hlt'
    rw [hbij]
    have : ((Finset.univ : Finset (Fin (G.outDeg v))).filter fun m => m.val < k.val) =
        (Finset.range k.val).attach.map
          ⟨fun x => ⟨x.val, lt_trans (Finset.mem_range.mp x.property) k.isLt⟩,
            fun x y h => Subtype.ext (congr_arg Fin.val h)⟩ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hm; exact ⟨m.val, hm, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hcnt_v : (walkState G w ord i.val).2 v = k.val := (hcnt v).trans hk_val.symm
  have hcnt_lt : (walkState G w ord i.val).2 v < G.outDeg v := by rw [← hv_eq]; exact hns i.val i.isLt
  have hidx_eq : ∀ (v₁ v₂ : V) (hv : v₁ = v₂) (h1 : (walkState G w ord i.val).2 v₁ < G.outDeg v₁)
      (h2 : (walkState G w ord i.val).2 v₂ < G.outDeg v₂),
      (ord v₁ ⟨(walkState G w ord i.val).2 v₁, h1⟩).val =
      (ord v₂ ⟨(walkState G w ord i.val).2 v₂, h2⟩).val := by
    rintro _ _ rfl _ _; rfl
  change (ord (walkState G w ord i.val).1 ⟨_, hns i.val i.isLt⟩).val = c.toEquiv i
  rw [hidx_eq _ v hv_eq (hns i.val i.isLt) hcnt_lt]
  have hidx : (⟨(walkState G w ord i.val).2 v, hcnt_lt⟩ : Fin (G.outDeg v)) = k := Fin.ext hcnt_v
  rw [hidx]
  simp [ord, circuitOrd, k]

private lemma to_from_inv (G : Digraph V E) (hbal : G.IsBalanced)
    {w : V} {e₀ : E} (he₀ : G.src e₀ = w) (hpos : ∀ v : V, 0 < G.outDeg v)
    (T : InArborescence G w) (L : LocalOrder G w e₀ he₀ hpos T) :
    toArbAndOrder G he₀ hpos (fromArbAndOrder G hbal he₀ hpos T L) = ⟨T, L⟩ := by
  set c := fromArbAndOrder G hbal he₀ hpos T L
  have hns := walkState_not_stuck G hbal he₀ hpos T L
  have hord_eq : ∀ v : V, circuitOrd G c v = L.ord v := by
    intro v
    have hmonoL : StrictMono (fun k : Fin (G.outDeg v) => c.toEquiv.symm (L.ord v k).val) := by
      intro k₁ k₂ hlt
      by_contra hge
      have hle : c.toEquiv.symm (L.ord v k₂).val ≤ c.toEquiv.symm (L.ord v k₁).val :=
        le_of_not_gt hge
      set i₁ := c.toEquiv.symm (L.ord v k₁).val
      set i₂ := c.toEquiv.symm (L.ord v k₂).val
      have h1 : (L.ord (walkState G w L.ord i₁.val).1 ⟨_, hns i₁.val i₁.isLt⟩).val = (L.ord v k₁).val :=
        c.toEquiv.apply_symm_apply _
      have h2 : (L.ord (walkState G w L.ord i₂.val).1 ⟨_, hns i₂.val i₂.isLt⟩).val = (L.ord v k₂).val :=
        c.toEquiv.apply_symm_apply _
      obtain ⟨hv₁, hk₁⟩ := ord_val_eq_imp_idx_eq G L.ord h1
      obtain ⟨hv₂, hk₂⟩ := ord_val_eq_imp_idx_eq G L.ord h2
      have hk₁' : (walkState G w L.ord i₁.val).2 v = k₁.val :=
        (congr_arg (walkState G w L.ord i₁.val).2 hv₁).symm.trans hk₁
      have hk₂' : (walkState G w L.ord i₂.val).2 v = k₂.val :=
        (congr_arg (walkState G w L.ord i₂.val).2 hv₂).symm.trans hk₂
      have hmono_cnt := walkState_cnt_mono G w L.ord hle v
      omega
    let f₁ : Fin (G.outDeg v) → Fin (Fintype.card E) := fun k => c.toEquiv.symm (circuitOrd G c v k).val
    let f₂ : Fin (G.outDeg v) → Fin (Fintype.card E) := fun k => c.toEquiv.symm (L.ord v k).val
    have hm1 : StrictMono f₁ := circuitOrd_strictMono G c v
    have hm2 : StrictMono f₂ := hmonoL
    have hfeq : f₁ = f₂ := by
      let perm : Equiv.Perm (Fin (G.outDeg v)) :=
        Equiv.ofBijective (fun k => (circuitOrd G c v).symm (L.ord v k))
          ((circuitOrd G c v).symm.bijective.comp (L.ord v).bijective)
      have hperm_mono : StrictMono perm := by
        intro a b hab
        have hlt : f₂ a < f₂ b := hm2 hab
        have hf : ∀ k, f₁ (perm k) = f₂ k := fun k => by
          simp [f₁, f₂, perm]
        rw [← hf a, ← hf b] at hlt
        exact hm1.lt_iff_lt.mp hlt
      have hperm_id : ∀ k : Fin (G.outDeg v), perm k = k := by
        intro k
        have hle : ∀ n : ℕ, ∀ j : Fin (G.outDeg v), j.val = n → j ≤ perm j := by
          intro n
          induction n with
          | zero =>
            intro j hj
            change j.val ≤ (perm j).val
            rw [hj]
            exact Nat.zero_le _
          | succ n ihn =>
            intro j hj
            have hpred : (⟨n, by omega⟩ : Fin (G.outDeg v)) < j := by
              change n < j.val; omega
            have h1 := ihn ⟨n, by omega⟩ rfl
            have h2 := hperm_mono hpred
            change j.val ≤ (perm j).val
            have : n < (perm j).val := lt_of_le_of_lt h1 h2
            omega
        have hge : ∀ n : ℕ, ∀ j : Fin (G.outDeg v), G.outDeg v - 1 - j.val = n → perm j ≤ j := by
          intro n
          induction n with
          | zero =>
            intro j hj
            have : j.val = G.outDeg v - 1 := by omega
            change (perm j).val ≤ j.val
            omega
          | succ n ihn =>
            intro j hj
            have hlt_j : j.val + 1 < G.outDeg v := by omega
            have hsucc : j < ⟨j.val + 1, hlt_j⟩ := Nat.lt_succ_self _
            have hsub_eq : G.outDeg v - 1 - (⟨j.val + 1, hlt_j⟩ : Fin (G.outDeg v)).val = n := by
              change G.outDeg v - 1 - (j.val + 1) = n
              omega
            have h1 := ihn ⟨j.val + 1, hlt_j⟩ hsub_eq
            have h2 := hperm_mono hsucc
            change (perm j).val ≤ j.val
            have : (perm j).val < j.val + 1 := lt_of_lt_of_le h2 h1
            omega
        exact le_antisymm (hge _ k rfl) (hle _ k rfl)
      ext k
      have : f₁ (perm k) = f₂ k := by simp [f₁, f₂, perm]
      rw [hperm_id k] at this
      exact congr_arg Fin.val this
    ext k
    have hk := congr_fun hfeq k
    exact c.toEquiv.symm.injective hk
  have hT_eq : (toArbAndOrder G he₀ hpos c).1 = T := by
    apply inArborescence_ext
    funext v
    change (circuitOrd G c v.val ⟨G.outDeg v.val - 1, _⟩).val = T.edge v
    rw [hord_eq v.val]
    exact congr_arg Subtype.val (L.last_nonroot v.val v.property)
  have hsigma : ∀ (T₁ T₂ : InArborescence G w)
      (L₁ : LocalOrder G w e₀ he₀ hpos T₁) (L₂ : LocalOrder G w e₀ he₀ hpos T₂),
      T₁ = T₂ → (∀ v : V, L₁.ord v = L₂.ord v) →
      (⟨T₁, L₁⟩ : Σ T : InArborescence G w, LocalOrder G w e₀ he₀ hpos T) = ⟨T₂, L₂⟩ := by
    intro T₁ T₂ L₁ L₂ hT hL
    subst hT
    congr 1
    exact localOrder_ext (funext hL)
  exact hsigma _ T _ L hT_eq hord_eq

end BackwardMap

public section

/-- **BEST theorem (de Bruijn–van Aardenne-Ehrenfest–Smith–Tutte)**: for any finite balanced
directed multigraph `G` with positive out-degrees `0 < G.outDeg v` at every vertex and any fixed
starting edge `e₀` with `G.src e₀ = w`, the number of rooted Eulerian circuits starting at `e₀`
(equivalently, Eulerian circuits up to cyclic shift) equals the number of spanning
in-arborescences rooted at `w` multiplied by `∏ v, (G.outDeg v - 1)!`. -/
theorem best_theorem {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Digraph V E) (hbal : G.IsBalanced) {w : V} {e₀ : E} (he₀ : G.src e₀ = w)
    (hpos : ∀ v : V, 0 < G.outDeg v) :
    Fintype.card (EulerianCircuit G e₀) =
      Fintype.card (InArborescence G w) * ∏ v : V, (G.outDeg v - 1)! := by
  let e : EulerianCircuit G e₀ ≃ Σ T : InArborescence G w, LocalOrder G w e₀ he₀ hpos T :=
    { toFun := toArbAndOrder G he₀ hpos
      invFun := fun ⟨T, L⟩ => fromArbAndOrder G hbal he₀ hpos T L
      left_inv := from_to_inv G hbal he₀ hpos
      right_inv := fun ⟨T, L⟩ => to_from_inv G hbal he₀ hpos T L }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfiber : ∀ T : InArborescence G w,
      Fintype.card (LocalOrder G w e₀ he₀ hpos T) = ∏ v : V, (G.outDeg v - 1)! :=
    card_localOrder G w e₀ he₀ hpos
  simp_rw [hfiber]
  simp [Finset.sum_const, Finset.card_univ]

end

end BESTTheorem

