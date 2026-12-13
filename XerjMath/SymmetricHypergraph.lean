/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Symmetric Hypergraph Theorem

This file formalizes the symmetric hypergraph theorem for finite nonempty `r`-uniform
vertex-transitive hypergraphs `H = (V, E)`:
1. Every vertex has the same degree `d = r * |E| / |V|`.
2. Weak LP duality between fractional transversals and fractional matchings.
3. Strong duality / exact values `τ*(H) = ν*(H) = |V| / r`.
4. Integral bounds: `τ(H) ≥ |V| / r`, `ν(H) ≤ |V| / r`, and `|I| ≤ |V| - |V| / r`
   for any independent set `I`.

## Main definitions

* `SymmetricHypergraph.UniformHypergraph`: finite nonempty `r`-uniform hypergraph (`r ≥ 1`).
* `SymmetricHypergraph.UniformHypergraph.IsVertexTransitive`: vertex-transitivity of `Aut(H)`.
* `SymmetricHypergraph.IsFracTransversal`, `SymmetricHypergraph.IsFracMatching`:
  fractional transversals and fractional matchings.
* `SymmetricHypergraph.fracTransversalNumber`, `SymmetricHypergraph.fracMatchingNumber`:
  `τ*(H)` and `ν*(H)`.

## Main results

* `SymmetricHypergraph.deg_eq_const`: every vertex has the same degree `d` with `|V| * d = r * |E|`.
* `SymmetricHypergraph.frac_weak_duality`: `∑ e ∈ E, m e ≤ ∑ v, t v`.
* `SymmetricHypergraph.fracTransversalNumber_eq`: `τ*(H) = |V| / r`.
* `SymmetricHypergraph.fracMatchingNumber_eq`: `ν*(H) = |V| / r`.
* `SymmetricHypergraph.transversal_card_ge`, `SymmetricHypergraph.matching_card_le`,
  `SymmetricHypergraph.indep_card_le`: integral transversal, matching, and independence bounds.
-/

@[expose] public section

namespace SymmetricHypergraph

noncomputable section

/-- A finite nonempty `r`-uniform hypergraph on vertex type `V` with `r ≥ 1`. -/
structure UniformHypergraph (V : Type*) [Fintype V] [DecidableEq V] where
  edges : Finset (Finset V)
  edges_nonempty : edges.Nonempty
  r : ℕ
  r_pos : 0 < r
  uniform : ∀ e ∈ edges, e.card = r

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex degree in a hypergraph `H`. -/
def deg (H : UniformHypergraph V) (v : V) : ℕ :=
  (H.edges.filter (fun e => v ∈ e)).card

/-- A hypergraph `H` is vertex-transitive if for every `u, v : V`, there is an automorphism
`σ : Equiv.Perm V` preserving `H.edges` with `σ u = v`. -/
def UniformHypergraph.IsVertexTransitive (H : UniformHypergraph V) : Prop :=
  ∀ u v : V, ∃ σ : Equiv.Perm V, (∀ e, e ∈ H.edges ↔ e.map σ.toEmbedding ∈ H.edges) ∧ σ u = v

/-- Double counting of vertex-edge incidences: `∑ v, deg H v = H.r * H.edges.card`. -/
theorem sum_deg_eq (H : UniformHypergraph V) :
    ∑ v : V, deg H v = H.r * H.edges.card := by
  have h1 : ∑ v : V, deg H v = ∑ v : V, ∑ e ∈ H.edges, if v ∈ e then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [deg, Finset.card_eq_sum_ones, Finset.sum_filter]
  have h2 : ∑ e ∈ H.edges, ∑ v : V, (if v ∈ e then (1 : ℕ) else 0) = H.r * H.edges.card := by
    calc ∑ e ∈ H.edges, ∑ v : V, (if v ∈ e then (1 : ℕ) else 0)
        = ∑ e ∈ H.edges, e.card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          simp
      _ = ∑ _e ∈ H.edges, H.r := Finset.sum_congr rfl fun e he => H.uniform e he
      _ = H.r * H.edges.card := by simp [mul_comm]
  rw [h1, Finset.sum_comm]
  exact h2

/-- In a vertex-transitive hypergraph, any two vertices have the same degree. -/
theorem deg_eq_of_isVertexTransitive {H : UniformHypergraph V}
    (hvt : H.IsVertexTransitive) (u v : V) :
    deg H u = deg H v := by
  rcases hvt u v with ⟨σ, hσ_aut, hσ_uv⟩
  simp only [deg]
  refine Finset.card_bij (fun e _ => e.map σ.toEmbedding) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨(hσ_aut e).mp he.1, Finset.mem_map.mpr ⟨u, he.2, hσ_uv⟩⟩
  · intro e₁ _ e₂ _ h
    exact Finset.map_injective σ.toEmbedding h
  · intro e' he'
    simp only [Finset.mem_filter] at he'
    refine ⟨e'.map σ.symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hσ_aut]
        have h_eq : (e'.map σ.symm.toEmbedding).map σ.toEmbedding = e' := by
          ext x
          simp
        rw [h_eq]
        exact he'.1
      · refine Finset.mem_map.mpr ⟨v, he'.2, ?_⟩
        simp [← hσ_uv]
    · ext x
      simp

/-- In a vertex-transitive `r`-uniform hypergraph, `|V| * deg H v = r * |E|` for every `v`,
and `0 < deg H v`. -/
theorem deg_eq_const {H : UniformHypergraph V} (hvt : H.IsVertexTransitive) (v : V) :
    Fintype.card V * deg H v = H.r * H.edges.card ∧ 0 < deg H v := by
  have hsum := sum_deg_eq H
  have hconst : ∑ u : V, deg H u = Fintype.card V * deg H v := by
    calc ∑ u : V, deg H u = ∑ _u : V, deg H v :=
          Finset.sum_congr rfl fun u _ => deg_eq_of_isVertexTransitive hvt u v
      _ = Fintype.card V * deg H v := by simp
  have hmul : Fintype.card V * deg H v = H.r * H.edges.card := by linarith
  have hpos : 0 < deg H v := by
    have hr : 0 < H.r * H.edges.card := Nat.mul_pos H.r_pos H.edges_nonempty.card_pos
    rw [← hmul] at hr
    exact Nat.pos_of_mul_pos_left hr
  exact ⟨hmul, hpos⟩

/-- A fractional transversal of `H`: nonnegative vertex weights summing to `≥ 1` on each edge. -/
def IsFracTransversal (H : UniformHypergraph V) (t : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ t v) ∧ (∀ e ∈ H.edges, 1 ≤ ∑ v ∈ e, t v)

/-- A fractional matching of `H`: nonnegative edge weights summing to `≤ 1` at each vertex. -/
def IsFracMatching (H : UniformHypergraph V) (m : Finset V → ℝ) : Prop :=
  (∀ e : Finset V, 0 ≤ m e) ∧ (∀ v : V, ∑ e ∈ H.edges.filter (fun e => v ∈ e), m e ≤ 1)

/-- **Weak LP duality** for fractional transversals and fractional matchings:
`∑ e ∈ H.edges, m e ≤ ∑ v : V, t v`. -/
theorem frac_weak_duality (H : UniformHypergraph V) {t : V → ℝ} {m : Finset V → ℝ}
    (ht : IsFracTransversal H t) (hm : IsFracMatching H m) :
    ∑ e ∈ H.edges, m e ≤ ∑ v : V, t v := by
  have h1 : ∑ e ∈ H.edges, m e ≤ ∑ e ∈ H.edges, m e * (∑ v ∈ e, t v) := by
    refine Finset.sum_le_sum fun e he => ?_
    calc m e = m e * 1 := (mul_one _).symm
      _ ≤ m e * ∑ v ∈ e, t v := mul_le_mul_of_nonneg_left (ht.2 e he) (hm.1 e)
  have h2 : ∑ e ∈ H.edges, m e * (∑ v ∈ e, t v) =
      ∑ v : V, t v * ∑ e ∈ H.edges.filter (fun e => v ∈ e), m e := by
    simp_rw [Finset.mul_sum]
    have h_rewrite : ∀ e ∈ H.edges,
        ∑ v ∈ e, m e * t v = ∑ v : V, if v ∈ e then t v * m e else 0 := by
      intro e _
      rw [← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun v _ => mul_comm _ _
    rw [Finset.sum_congr rfl h_rewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_filter]
  have h3 : ∑ v : V, t v * ∑ e ∈ H.edges.filter (fun e => v ∈ e), m e ≤ ∑ v : V, t v := by
    refine Finset.sum_le_sum fun v _ => ?_
    calc t v * ∑ e ∈ H.edges.filter (fun e => v ∈ e), m e ≤ t v * 1 :=
          mul_le_mul_of_nonneg_left (hm.2 v) (ht.1 v)
      _ = t v := mul_one _
  linarith

/-- The constant fractional transversal `v ↦ 1 / r`. -/
theorem const_isFracTransversal (H : UniformHypergraph V) :
    IsFracTransversal H (fun _ => 1 / (H.r : ℝ)) := by
  refine ⟨fun _ => by positivity, fun e he => ?_⟩
  simp only [Finset.sum_const, H.uniform e he, nsmul_eq_mul]
  have hr : (H.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.r_pos.ne'
  field_simp [hr]
  exact le_rfl

/-- In a vertex-transitive hypergraph of common degree `d`, the constant fractional matching
`e ↦ 1 / d` is valid. -/
theorem const_isFracMatching {H : UniformHypergraph V} (hvt : H.IsVertexTransitive)
    (v₀ : V) :
    IsFracMatching H (fun _ => 1 / (deg H v₀ : ℝ)) := by
  have hd_pos : 0 < deg H v₀ := (deg_eq_const hvt v₀).2
  refine ⟨fun _ => by positivity, fun v => ?_⟩
  have hdv : deg H v = deg H v₀ := deg_eq_of_isVertexTransitive hvt v v₀
  simp only [Finset.sum_const, nsmul_eq_mul]
  change (deg H v : ℝ) * (1 / (deg H v₀ : ℝ)) ≤ 1
  rw [hdv]
  have hd_ne : (deg H v₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  field_simp [hd_ne]
  exact le_rfl

/-- The fractional transversal number `τ*(H)`. -/
def fracTransversalNumber (H : UniformHypergraph V) : ℝ :=
  sInf { w : ℝ | ∃ t : V → ℝ, IsFracTransversal H t ∧ w = ∑ v : V, t v }

/-- The fractional matching number `ν*(H)`. -/
def fracMatchingNumber (H : UniformHypergraph V) : ℝ :=
  sSup { w : ℝ | ∃ m : Finset V → ℝ, IsFracMatching H m ∧ w = ∑ e ∈ H.edges, m e }

/-- **Symmetric hypergraph theorem (fractional transversal number)**:
for a nonempty `r`-uniform vertex-transitive hypergraph `H`, `τ*(H) = |V| / r`. -/
theorem fracTransversalNumber_eq {H : UniformHypergraph V} (hvt : H.IsVertexTransitive)
    [Nonempty V] :
    fracTransversalNumber H = (Fintype.card V : ℝ) / (H.r : ℝ) := by
  let v₀ : V := Classical.arbitrary V
  have hm₀ := const_isFracMatching hvt v₀
  have h_const := deg_eq_const hvt v₀
  have hd_ne : (deg H v₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h_const.2.ne'
  have hr_ne : (H.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.r_pos.ne'
  have hm₀_val : ∑ _e ∈ H.edges, (1 / (deg H v₀ : ℝ)) = (Fintype.card V : ℝ) / (H.r : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hmul : (Fintype.card V : ℝ) * (deg H v₀ : ℝ) = (H.r : ℝ) * (H.edges.card : ℝ) := by
      exact_mod_cast h_const.1
    field_simp [hd_ne, hr_ne]
    linarith
  have ht₀ := const_isFracTransversal H
  have ht₀_val : ∑ _v : V, (1 / (H.r : ℝ)) = (Fintype.card V : ℝ) / (H.r : ℝ) := by
    simp [div_eq_mul_inv]
  refine le_antisymm ?_ ?_
  · refine csInf_le ?_ ⟨_, ht₀, ht₀_val.symm⟩
    refine ⟨(Fintype.card V : ℝ) / (H.r : ℝ), ?_⟩
    rintro w ⟨t, ht, rfl⟩
    rw [← hm₀_val]
    exact frac_weak_duality H ht hm₀
  · refine le_csInf ⟨_, _, ht₀, ht₀_val.symm⟩ ?_
    rintro w ⟨t, ht, rfl⟩
    rw [← hm₀_val]
    exact frac_weak_duality H ht hm₀

/-- **Symmetric hypergraph theorem (fractional matching number)**:
for a nonempty `r`-uniform vertex-transitive hypergraph `H`, `ν*(H) = |V| / r`. -/
theorem fracMatchingNumber_eq {H : UniformHypergraph V} (hvt : H.IsVertexTransitive)
    [Nonempty V] :
    fracMatchingNumber H = (Fintype.card V : ℝ) / (H.r : ℝ) := by
  let v₀ : V := Classical.arbitrary V
  have hm₀ := const_isFracMatching hvt v₀
  have h_const := deg_eq_const hvt v₀
  have hd_ne : (deg H v₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h_const.2.ne'
  have hr_ne : (H.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.r_pos.ne'
  have hm₀_val : ∑ _e ∈ H.edges, (1 / (deg H v₀ : ℝ)) = (Fintype.card V : ℝ) / (H.r : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hmul : (Fintype.card V : ℝ) * (deg H v₀ : ℝ) = (H.r : ℝ) * (H.edges.card : ℝ) := by
      exact_mod_cast h_const.1
    field_simp [hd_ne, hr_ne]
    linarith
  have ht₀ := const_isFracTransversal H
  have ht₀_val : ∑ _v : V, (1 / (H.r : ℝ)) = (Fintype.card V : ℝ) / (H.r : ℝ) := by
    simp [div_eq_mul_inv]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, _, hm₀, hm₀_val.symm⟩ ?_
    rintro w ⟨m, hm, rfl⟩
    rw [← ht₀_val]
    exact frac_weak_duality H ht₀ hm
  · refine le_csSup ?_ ⟨_, hm₀, hm₀_val.symm⟩
    refine ⟨(Fintype.card V : ℝ) / (H.r : ℝ), ?_⟩
    rintro w ⟨m, hm, rfl⟩
    rw [← ht₀_val]
    exact frac_weak_duality H ht₀ hm

/-- Every transversal (vertex cover) `T` of a vertex-transitive `r`-uniform hypergraph
satisfies `|T| ≥ |V| / r`. -/
theorem transversal_card_ge {H : UniformHypergraph V} (hvt : H.IsVertexTransitive)
    [Nonempty V] {T : Finset V} (hT : ∀ e ∈ H.edges, (e ∩ T).Nonempty) :
    (Fintype.card V : ℝ) / (H.r : ℝ) ≤ (T.card : ℝ) := by
  let t : V → ℝ := fun v => if v ∈ T then 1 else 0
  have ht : IsFracTransversal H t := by
    refine ⟨fun v => by dsimp [t]; split_ifs <;> norm_num, fun e he => ?_⟩
    simp only [t, Finset.sum_boole, Finset.filter_mem_eq_inter]
    have hne : 1 ≤ (e ∩ T).card := (hT e he).card_pos
    exact_mod_cast hne
  have ht_val : ∑ v : V, t v = (T.card : ℝ) := by
    simp [t]
  let v₀ : V := Classical.arbitrary V
  have hm₀ := const_isFracMatching hvt v₀
  have h_const := deg_eq_const hvt v₀
  have hd_ne : (deg H v₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h_const.2.ne'
  have hr_ne : (H.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.r_pos.ne'
  have hm₀_val : ∑ _e ∈ H.edges, (1 / (deg H v₀ : ℝ)) = (Fintype.card V : ℝ) / (H.r : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hmul : (Fintype.card V : ℝ) * (deg H v₀ : ℝ) = (H.r : ℝ) * (H.edges.card : ℝ) := by
      exact_mod_cast h_const.1
    field_simp [hd_ne, hr_ne]
    linarith
  rw [← hm₀_val, ← ht_val]
  exact frac_weak_duality H ht hm₀

/-- Every matching `M ⊆ H.edges` (pairwise disjoint edges) of a `r`-uniform hypergraph
satisfies `|M| ≤ |V| / r`. -/
theorem matching_card_le (H : UniformHypergraph V) {M : Finset (Finset V)}
    (hME : M ⊆ H.edges) (hM : (M : Set (Finset V)).PairwiseDisjoint id) :
    (M.card : ℝ) ≤ (Fintype.card V : ℝ) / (H.r : ℝ) := by
  let m : Finset V → ℝ := fun e => if e ∈ M then 1 else 0
  have hm : IsFracMatching H m := by
    refine ⟨fun e => by dsimp [m]; split_ifs <;> norm_num, fun v => ?_⟩
    simp only [m, Finset.sum_ite_mem]
    have hcard : ((H.edges.filter fun e => v ∈ e) ∩ M).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
      simp only [Finset.mem_inter, Finset.mem_filter] at he₁ he₂
      by_contra hne
      have hdisj := hM he₁.2 he₂.2 hne
      exact Finset.disjoint_left.mp hdisj he₁.1.2 he₂.1.2
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  have hm_val : ∑ e ∈ H.edges, m e = (M.card : ℝ) := by
    simp only [m, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hME]
  have ht₀ := const_isFracTransversal H
  have ht₀_val : ∑ _v : V, (1 / (H.r : ℝ)) = (Fintype.card V : ℝ) / (H.r : ℝ) := by
    simp [div_eq_mul_inv]
  rw [← hm_val, ← ht₀_val]
  exact frac_weak_duality H ht₀ hm

/-- Every independent set `I : Finset V` (containing no edge of `H`) in a vertex-transitive
`r`-uniform hypergraph satisfies `|I| ≤ |V| - |V| / r`. -/
theorem indep_card_le {H : UniformHypergraph V} (hvt : H.IsVertexTransitive)
    [Nonempty V] {I : Finset V} (hI : ∀ e ∈ H.edges, ¬ e ⊆ I) :
    (I.card : ℝ) ≤ (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (H.r : ℝ) := by
  let T := Finset.univ \ I
  have hT : ∀ e ∈ H.edges, (e ∩ T).Nonempty := by
    intro e he
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    apply hI e he
    intro v hv
    by_contra hvI
    have hvT : v ∈ e ∩ T := Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩⟩
    rw [h_empty] at hvT
    exact Finset.notMem_empty v hvT
  have h_ge := transversal_card_ge hvt hT
  have hT_card : (T.card : ℝ) = (Fintype.card V : ℝ) - (I.card : ℝ) := by
    have hs : T.card + I.card = Fintype.card V := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
      simpa [T, Finset.card_univ] using this
    have : (T.card : ℝ) + (I.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hs
    linarith
  linarith

end

end SymmetricHypergraph
