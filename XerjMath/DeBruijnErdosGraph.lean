module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Tactic

/-!
# De Bruijn-Erdos Theorem (Graph Coloring)

Formalizes the de Bruijn-Erdos theorem for graph coloring: an arbitrary (possibly infinite)
simple graph `G` is `k`-colorable if and only if every finite induced subgraph of `G` is
`k`-colorable, proved via Tychonoff's compactness theorem on `(V → Fin k)`.
-/

public section

namespace DeBruijnErdosGraph

/-- **De Bruijn-Erdos theorem (graph coloring)**: an arbitrary simple graph `G` admits a proper
`k`-coloring if and only if every finite induced subgraph of `G` admits a proper `k`-coloring. -/
public theorem de_bruijn_erdos_graph {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Nonempty (G.Coloring (Fin k)) ↔
      ∀ S : Finset V, Nonempty ((G.induce (S : Set V)).Coloring (Fin k)) := by
  constructor
  · rintro ⟨c⟩ S
    exact ⟨⟨fun v => c v.1, fun {u v} huv => c.valid huv⟩⟩
  · intro hfin
    by_cases hV : IsEmpty V
    · exact ⟨⟨fun v => (hV.false v).elim, fun {u _} _ => (hV.false u).elim⟩⟩
    rw [not_isEmpty_iff] at hV
    obtain ⟨v₀⟩ := hV
    have hk_ne : Nonempty (Fin k) := by
      obtain ⟨c₀⟩ := hfin {v₀}
      exact ⟨c₀ ⟨v₀, Finset.mem_singleton_self v₀⟩⟩
    obtain ⟨d₀⟩ := hk_ne
    let : TopologicalSpace (Fin k) := ⊥
    have : DiscreteTopology (Fin k) := ⟨rfl⟩
    let F : V × V → Set (V → Fin k) := fun p => {f | G.Adj p.1 p.2 → f p.1 ≠ f p.2}
    have hF_closed : ∀ p : V × V, IsClosed (F p) := by
      intro p
      by_cases hadj : G.Adj p.1 p.2
      · have hF_eq : F p = (fun f : V → Fin k => (f p.1, f p.2)) ⁻¹' {q | q.1 ≠ q.2} := by
          ext f; simp [F, hadj]
        rw [hF_eq]
        exact (isClosed_discrete _).preimage
          ((continuous_apply p.1).prodMk (continuous_apply p.2))
      · have hF_eq : F p = Set.univ := by ext f; simp [F, hadj]
        rw [hF_eq]
        exact isClosed_univ
    have hnonempty : (⋂ p : V × V, F p).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcover : Set.univ ⊆ ⋃ p : V × V, (F p)ᶜ := by
        intro f _
        by_contra hnot
        have hf : f ∈ ⋂ p : V × V, F p := by
          rw [Set.mem_iInter]
          intro p
          by_contra hp
          exact hnot (Set.mem_iUnion.mpr ⟨p, hp⟩)
        rw [hempty] at hf
        exact hf
      obtain ⟨ι, hι⟩ := isCompact_univ.elim_finite_subcover (fun p => (F p)ᶜ)
        (fun p => (hF_closed p).isOpen_compl) hcover
      classical
      let S : Finset V := ι.image Prod.fst ∪ ι.image Prod.snd
      obtain ⟨c⟩ := hfin S
      let f : V → Fin k := fun v => if hv : v ∈ S then c ⟨v, hv⟩ else d₀
      have hf_mem := hι (Set.mem_univ f)
      simp only [Set.mem_iUnion, Set.mem_compl_iff, F, Set.mem_ofPred_eq, not_forall,
        not_not, exists_prop] at hf_mem
      rcases hf_mem with ⟨⟨u, v⟩, huv_mem, hadj, heq⟩
      have hu : u ∈ S := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v), huv_mem, rfl⟩)
      have hv : v ∈ S := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, v), huv_mem, rfl⟩)
      have hvalid := c.valid (show (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)
      dsimp only [f] at heq
      split_ifs at heq
      exact hvalid heq
    obtain ⟨f, hf⟩ := hnonempty
    rw [Set.mem_iInter] at hf
    exact ⟨⟨f, fun {u v} huv => hf (u, v) huv⟩⟩

end DeBruijnErdosGraph
