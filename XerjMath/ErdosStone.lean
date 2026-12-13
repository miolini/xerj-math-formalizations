module

public import Mathlib

public section

/-!
# The Erdős-Stone Theorem

This file formalizes the **Erdős-Stone theorem** (1946) in its edge-density form:

For any integers `r ≥ 2`, `t ≥ 1`, and any `ε > 0`, for all sufficiently large `n : ℕ`,
every simple graph `G` on `Fin n` with at least
`(1 - 1 / (r - 1 : ℝ) + ε) * (n : ℝ) ^ 2 / 2` edges contains the complete `r`-partite
graph `completeEquipartiteGraph r t` (`K_r(t)`).

The proof reduces the edge-density hypothesis to Mathlib's minimal-degree Erdős-Stone
theorem (`SimpleGraph.eventually_completeEquipartiteGraph_isContained_of_minDegree`)
by iteratively deleting vertices of degree below `(1 - 1 / (r - 1 : ℝ) + ε / 2) * |S|`.
-/

namespace ErdosStone

open SimpleGraph Filter Finset

/-- Sum of `G.degree v` over `v ∈ S` is at most `2 * G.edgeFinset.card` (in fact `≤ |S| * (|S| - 1)`
for `G[S]`). Here we state the edge-deletion bound directly on `S : Finset (Fin n)`:
the number of edges of `G` with both endpoints in `S` is at most `S.card * (S.card - 1) / 2`. -/
private theorem card_induce_edges_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    (G.induce S).edgeFinset.card ≤ S.card * (S.card - 1) / 2 := by
  have h := (G.induce S).card_edgeFinset_le_card_choose_two
  simpa [Fintype.card_coe, Nat.choose_two_right] using h

/-- Removing a vertex `v ∈ S` from `S` removes at most `G.degree v` (or `(G.induce S).degree ⟨v, hv⟩`)
edges from `G.induce S`. More simply, `2 * (G.induce S).edgeFinset.card ≤ ...` and by
iterating vertex deletion of minimum-degree vertices, there exists a subset `S ⊆ univ` such that:
1. Every vertex in `G.induce S` has degree at least `c * S.card`, and
2. `(G.induce S).edgeFinset.card + c * (n * (n + 1) / 2 - S.card * (S.card + 1) / 2) ≥ G.edgeFinset.card`. -/
private theorem exists_dense_minDegree_subgraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α : ℝ} (_hα : 0 ≤ α) :
    ∃ S : Finset (Fin n),
      (∀ v : S, α * (S.card : ℝ) ≤ ((G.induce S).degree v : ℝ)) ∧
      (G.edgeFinset.card : ℝ) ≤
        ((G.induce S).edgeFinset.card : ℝ) +
          α * (((n : ℝ) * (n + 1) / 2) - ((S.card : ℝ) * (S.card + 1) / 2)) := by
  have hrec : ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      ∃ T : Finset (Fin n), T ⊆ S ∧
        (∀ v : T, α * (T.card : ℝ) ≤ ((G.induce T).degree v : ℝ)) ∧
        ((G.induce S).edgeFinset.card : ℝ) ≤
          ((G.induce T).edgeFinset.card : ℝ) +
            α * (((S.card : ℝ) * (S.card + 1) / 2) - ((T.card : ℝ) * (T.card + 1) / 2)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hS
      by_cases hmin : ∀ v : S, α * (S.card : ℝ) ≤ ((G.induce S).degree v : ℝ)
      · exact ⟨S, Subset.rfl, hmin, by simp⟩
      · push Not at hmin
        obtain ⟨v, hv⟩ := hmin
        let S' := S.erase v.1
        have hS'_lt : S'.card < k := by
          rw [← hS]
          exact Finset.card_erase_lt_of_mem v.2
        obtain ⟨T, hTS', hT_deg, hT_edge⟩ := ih S'.card hS'_lt S' rfl
        refine ⟨T, hTS'.trans (Finset.erase_subset _ _), hT_deg, ?_⟩
        have hS'_card : (S'.card : ℝ) = (S.card : ℝ) - 1 := by
          have h1 : S'.card + 1 = S.card := Finset.card_erase_add_one v.2
          have := congrArg (Nat.cast (R := ℝ)) h1
          push_cast at this
          linarith
        have hstep : ((G.induce S).edgeFinset.card : ℝ) ≤
            ((G.induce S').edgeFinset.card : ℝ) + α * (S.card : ℝ) := by
          have hdeg_le : (G.induce S).edgeFinset.card ≤
              (G.induce S').edgeFinset.card + (G.induce S).degree v := by
            have hsub : (G.induce S).edgeFinset ⊆
                ((G.induce S').edgeFinset.map
                  ⟨fun e => Sym2.map (fun x : S' => (⟨x.1, Finset.erase_subset _ _ x.2⟩ : S)) e,
                   fun a b h => by
                     rcases a with ⟨x, y⟩; rcases b with ⟨z, w⟩
                     change s((⟨x.1, Finset.erase_subset _ _ x.2⟩ : S), ⟨y.1, Finset.erase_subset _ _ y.2⟩) =
                       s((⟨z.1, Finset.erase_subset _ _ z.2⟩ : S), ⟨w.1, Finset.erase_subset _ _ w.2⟩) at h
                     simp only [Sym2.eq_iff, Subtype.ext_iff] at h ⊢
                     exact h⟩) ∪
                ((G.induce S).incidenceFinset v) := by
              intro e he
              rcases e with ⟨x, y⟩
              rw [mem_edgeFinset] at he
              rw [mem_union, Finset.mem_map, mem_incidenceFinset]
              by_cases hx : x = v
              · right; subst hx; exact ⟨he, by simp⟩
              · by_cases hy : y = v
                · right; subst hy; exact ⟨he, by simp⟩
                · left
                  have hx' : x.1 ∈ S' := Finset.mem_erase.mpr ⟨fun h => hx (Subtype.ext h), x.2⟩
                  have hy' : y.1 ∈ S' := Finset.mem_erase.mpr ⟨fun h => hy (Subtype.ext h), y.2⟩
                  refine ⟨s(⟨x.1, hx'⟩, ⟨y.1, hy'⟩), ?_, rfl⟩
                  rw [mem_edgeFinset]
                  exact he
            calc (G.induce S).edgeFinset.card
                ≤ (((G.induce S').edgeFinset.map _).card) + ((G.induce S).incidenceFinset v).card :=
                  (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              _ = (G.induce S').edgeFinset.card + (G.induce S).degree v := by
                  rw [Finset.card_map, SimpleGraph.card_incidenceFinset_eq_degree]
          have hcast : ((G.induce S).edgeFinset.card : ℝ) ≤
              ((G.induce S').edgeFinset.card : ℝ) + ((G.induce S).degree v : ℝ) := by
            exact_mod_cast hdeg_le
          linarith
        have h_eq : α * (((S'.card : ℝ) * (S'.card + 1) / 2) - ((T.card : ℝ) * (T.card + 1) / 2)) +
            α * (S.card : ℝ) =
            α * (((S.card : ℝ) * (S.card + 1) / 2) - ((T.card : ℝ) * (T.card + 1) / 2)) := by
          rw [hS'_card]
          ring
        linarith [h_eq]
  obtain ⟨S, _, hS_deg, hS_edge⟩ := hrec n Finset.univ (Finset.card_fin n)
  have hG_eq : (G.induce (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))).edgeFinset.card = G.edgeFinset.card := by
    refine Finset.card_bij (fun x _ => Sym2.map Subtype.val x) (fun x hx => ?_)
      (fun x₁ _ x₂ _ h => ?_) (fun y hy => ?_)
    · rcases x with ⟨a, b⟩
      rw [mem_edgeFinset] at hx ⊢
      exact hx
    · rcases x₁ with ⟨a, b⟩
      rcases x₂ with ⟨c, d⟩
      change s(a.1, b.1) = s(c.1, d.1) at h
      simp only [Sym2.eq_iff, Subtype.ext_iff] at h ⊢
      exact h
    · rcases y with ⟨a, b⟩
      refine ⟨s(⟨a, Finset.mem_univ a⟩, ⟨b, Finset.mem_univ b⟩), ?_, rfl⟩
      rw [mem_edgeFinset] at hy ⊢
      exact hy
  rw [hG_eq, Finset.card_univ, Fintype.card_fin] at hS_edge
  exact ⟨S, hS_deg, hS_edge⟩

/-- **Erdős-Stone Theorem** (edge-density form):
For `r ≥ 2`, `t ≥ 1`, and `ε > 0`, for all sufficiently large `n : ℕ`, every simple graph `G`
on `Fin n` with at least `(1 - 1 / (r - 1 : ℝ) + ε) * (n : ℝ) ^ 2 / 2` edges contains the
complete `r`-partite graph `completeEquipartiteGraph r t`. -/
theorem erdos_stone {r t : ℕ} (hr : 2 ≤ r) (_ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (G.edgeFinset.card : ℝ) ≥ (1 - 1 / ((r : ℝ) - 1) + ε) * (n : ℝ) ^ 2 / 2 →
        completeEquipartiteGraph r t ⊑ G := by
  let r' := r - 1
  have hr_eq : r = r' + 1 := by omega
  have hr'_pos : 0 < r' := by omega
  have hε2 : 0 < ε / 2 := by linarith
  have hmin := SimpleGraph.eventually_completeEquipartiteGraph_isContained_of_minDegree hε2 r' t
  rw [eventually_atTop] at hmin ⊢
  obtain ⟨M, hM⟩ := hmin
  have hε4 : 0 < ε / 4 := by linarith
  let δ : ℝ := Real.sqrt (ε / 4)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hε4
  have hδ_sq : δ ^ 2 = ε / 4 := Real.sq_sqrt hε4.le
  let N : ℕ := max (Nat.ceil ((M : ℝ) / δ) + 1) (Nat.ceil (4 / ε) + 1)
  refine ⟨N, fun n hn G _ hG_edge => ?_⟩
  have hn_pos : 0 < (n : ℝ) := by
    have : 1 ≤ n := le_trans (by omega) hn
    exact_mod_cast this
  let α : ℝ := 1 - 1 / (r' : ℝ) + ε / 2
  have hα_nonneg : 0 ≤ α := by
    have h1 : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'_pos
    have h2 : 1 / (r' : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    dsimp only [α]
    linarith
  obtain ⟨S, hS_deg, hS_edge⟩ := exists_dense_minDegree_subgraph G hα_nonneg
  have hr_cast : ((r : ℝ) - 1) = (r' : ℝ) := by
    rw [hr_eq]
    push_cast
    ring
  rw [hr_cast] at hG_edge
  have hS_ind_edge : ((G.induce S).edgeFinset.card : ℝ) ≤ (S.card : ℝ) ^ 2 / 2 := by
    have h1 := card_induce_edges_le G S
    have h2 : ((G.induce S).edgeFinset.card : ℝ) ≤ ((S.card * (S.card - 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h3 : ((S.card * (S.card - 1) / 2 : ℕ) : ℝ) ≤ (S.card : ℝ) * (S.card : ℝ) / 2 := by
      have hdiv : ((S.card * (S.card - 1) / 2 : ℕ) : ℝ) ≤ ((S.card * (S.card - 1) : ℕ) : ℝ) / 2 := by
        have hdiv_nat : 2 * (S.card * (S.card - 1) / 2) ≤ S.card * (S.card - 1) := Nat.mul_div_le _ 2
        have hdiv_r : 2 * ((S.card * (S.card - 1) / 2 : ℕ) : ℝ) ≤ ((S.card * (S.card - 1) : ℕ) : ℝ) := by
          exact_mod_cast hdiv_nat
        linarith
      have hmul : (S.card * (S.card - 1) : ℕ) ≤ S.card * S.card :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
      have hmulR : ((S.card * (S.card - 1) : ℕ) : ℝ) ≤ (S.card : ℝ) * (S.card : ℝ) := by
        exact_mod_cast hmul
      linarith
    linarith [sq (S.card : ℝ)]
  have hα_le : α ≤ 1 := by
    -- Actually, if α > 1, then G.edgeFinset.card ≥ α * n^2 / 2 > n^2 / 2, impossible!
    by_contra hgt
    push Not at hgt
    have hG_max : (G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have h1 : G.edgeFinset.card ≤ n * (n - 1) / 2 := by
        simpa [Fintype.card_fin, Nat.choose_two_right] using G.card_edgeFinset_le_card_choose_two
      have h2 : (G.edgeFinset.card : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) / 2 := by
        have h1r : (G.edgeFinset.card : ℝ) ≤ ((n * (n - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
        have hdiv_nat : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
        have hdiv_r : 2 * ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hdiv_nat
        linarith
      have h3 : (n * (n - 1) : ℕ) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
      have h4 : ((n * (n - 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast h3
      linarith
    have hcontra : (n : ℝ) ^ 2 / 2 < (G.edgeFinset.card : ℝ) := by
      have : α * (n : ℝ) ^ 2 / 2 < (1 - 1 / (r' : ℝ) + ε) * (n : ℝ) ^ 2 / 2 := by
        dsimp only [α]
        nlinarith [sq_pos_of_pos hn_pos]
      have : (n : ℝ) ^ 2 / 2 < α * (n : ℝ) ^ 2 / 2 := by
        nlinarith [sq_pos_of_pos hn_pos]
      linarith
    linarith
  have hS_large : M ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hS_lt_δn : (S.card : ℝ) < δ * (n : ℝ) := by
      have h1 : (M : ℝ) / δ + 1 ≤ (n : ℝ) := by
        have hN : Nat.ceil ((M : ℝ) / δ) + 1 ≤ n :=
          le_trans (le_max_left _ _) hn
        have hceil : (M : ℝ) / δ ≤ Nat.ceil ((M : ℝ) / δ) := Nat.le_ceil _
        have hcast : (Nat.ceil ((M : ℝ) / δ) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN
        linarith
      have h2 : (S.card : ℝ) < (M : ℝ) := by exact_mod_cast hlt
      calc (S.card : ℝ) < (M : ℝ) := h2
        _ = ((M : ℝ) / δ) * δ := by field_simp [hδ_pos.ne']
        _ ≤ (n : ℝ) * δ := by nlinarith
        _ = δ * (n : ℝ) := mul_comm _ _
    have hS_sq : (S.card : ℝ) ^ 2 < (ε / 4) * (n : ℝ) ^ 2 := by
      have h1 : (S.card : ℝ) ^ 2 < (δ * (n : ℝ)) ^ 2 := by
        nlinarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
      rw [mul_pow, hδ_sq] at h1
      exact h1
    have h_upper : (G.edgeFinset.card : ℝ) ≤
        (S.card : ℝ) ^ 2 / 2 + α * ((n : ℝ) ^ 2 / 2 - (S.card : ℝ) ^ 2 / 2 + (n : ℝ) / 2) := by
      have h_nonneg : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have h_alg : ((n : ℝ) * (n + 1) / 2) - ((S.card : ℝ) * (S.card + 1) / 2) ≤
          (n : ℝ) ^ 2 / 2 - (S.card : ℝ) ^ 2 / 2 + (n : ℝ) / 2 := by
        nlinarith
      nlinarith
    have h_upper2 : (G.edgeFinset.card : ℝ) <
        (1 - 1 / (r' : ℝ) + ε) * (n : ℝ) ^ 2 / 2 := by
      have hn_big : (4 : ℝ) / ε < (n : ℝ) := by
        have hN : Nat.ceil (4 / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
        have hceil : 4 / ε ≤ Nat.ceil (4 / ε) := Nat.le_ceil _
        have hcast : (Nat.ceil (4 / ε) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN
        linarith
      have h_n_lt : (n : ℝ) / 2 < (ε / 4) * (n : ℝ) ^ 2 / 2 := by
        have h1 : 1 < (ε / 4) * (n : ℝ) := by
          calc (1 : ℝ) = (4 / ε) * (ε / 4) := by field_simp
            _ < (n : ℝ) * (ε / 4) := mul_lt_mul_of_pos_right hn_big (by positivity)
            _ = (ε / 4) * (n : ℝ) := mul_comm _ _
        nlinarith
      have h_1_sub : (1 - α) * ((S.card : ℝ) ^ 2 / 2) ≤ (S.card : ℝ) ^ 2 / 2 := by
        nlinarith [sq_nonneg (S.card : ℝ)]
      have h_main : (S.card : ℝ) ^ 2 / 2 + α * ((n : ℝ) ^ 2 / 2 - (S.card : ℝ) ^ 2 / 2 + (n : ℝ) / 2) =
          α * (n : ℝ) ^ 2 / 2 + (1 - α) * ((S.card : ℝ) ^ 2 / 2) + α * ((n : ℝ) / 2) := by ring
      rw [h_main] at h_upper
      have h_s_bound : (1 - α) * ((S.card : ℝ) ^ 2 / 2) < (ε / 4) * (n : ℝ) ^ 2 / 2 := by
        have : (1 - α) * ((S.card : ℝ) ^ 2 / 2) ≤ 1 * ((S.card : ℝ) ^ 2 / 2) := by
          have : 1 - α ≤ 1 := by linarith
          nlinarith [sq_nonneg (S.card : ℝ)]
        linarith
      have h_n_bound : α * ((n : ℝ) / 2) < (ε / 4) * (n : ℝ) ^ 2 / 2 := by
        nlinarith
      have h_sum : α * (n : ℝ) ^ 2 / 2 + (1 - α) * ((S.card : ℝ) ^ 2 / 2) + α * ((n : ℝ) / 2) <
          α * (n : ℝ) ^ 2 / 2 + (ε / 4) * (n : ℝ) ^ 2 / 2 + (ε / 4) * (n : ℝ) ^ 2 / 2 := by
        linarith
      have h_rhs : α * (n : ℝ) ^ 2 / 2 + (ε / 4) * (n : ℝ) ^ 2 / 2 + (ε / 4) * (n : ℝ) ^ 2 / 2 =
          (1 - 1 / (r' : ℝ) + ε) * (n : ℝ) ^ 2 / 2 := by
        dsimp [α]; ring
      linarith
    linarith
  have hS_pos : 0 < S.card := by
    by_contra h0
    have hS0 : S.card = 0 := Nat.eq_zero_of_not_pos h0
    have hG_upper : (G.edgeFinset.card : ℝ) ≤ α * ((n : ℝ) * (n + 1) / 2) := by
      have hS_ind_zero : ((G.induce S).edgeFinset.card : ℝ) ≤ 0 := by
        have h := hS_ind_edge
        rw [hS0] at h
        have h0_sq : ((0 : ℕ) : ℝ) ^ 2 / 2 = 0 := by norm_num
        linarith
      have hS_edge0 := hS_edge
      rw [hS0] at hS_edge0
      have h0_sub : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + 1) / 2 = 0 := by norm_num
      rw [h0_sub, sub_zero] at hS_edge0
      linarith
    have hG_lt : α * ((n : ℝ) * (n + 1) / 2) < (1 - 1 / (r' : ℝ) + ε) * (n : ℝ) ^ 2 / 2 := by
      have hn_big : (4 : ℝ) / ε < (n : ℝ) := by
        have hN : Nat.ceil (4 / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
        have hceil : 4 / ε ≤ Nat.ceil (4 / ε) := Nat.le_ceil _
        have hcast : (Nat.ceil (4 / ε) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN
        linarith
      have h1 : 1 < (ε / 4) * (n : ℝ) := by
        calc (1 : ℝ) = (4 / ε) * (ε / 4) := by field_simp
          _ < (n : ℝ) * (ε / 4) := mul_lt_mul_of_pos_right hn_big (by positivity)
          _ = (ε / 4) * (n : ℝ) := mul_comm _ _
      have h2 : (n : ℝ) / 2 < (ε / 4) * (n : ℝ) ^ 2 / 2 := by
        calc (n : ℝ) / 2 = 1 * (n : ℝ) / 2 := by ring
          _ < ((ε / 4) * (n : ℝ)) * (n : ℝ) / 2 := by gcongr
          _ = (ε / 4) * (n : ℝ) ^ 2 / 2 := by ring
      have h3 : α * ((n : ℝ) / 2) ≤ (n : ℝ) / 2 :=
        mul_le_of_le_one_left (by positivity) hα_le
      have halg : α * ((n : ℝ) * (n + 1) / 2) = α * (n : ℝ) ^ 2 / 2 + α * ((n : ℝ) / 2) := by ring
      have halg2 : (1 - 1 / (r' : ℝ) + ε) * (n : ℝ) ^ 2 / 2 =
          α * (n : ℝ) ^ 2 / 2 + (ε / 2) * (n : ℝ) ^ 2 / 2 := by
        dsimp only [α]; ring
      have h4 : 0 < (ε / 4) * (n : ℝ) ^ 2 / 2 := by positivity
      have h5 : (ε / 4) * (n : ℝ) ^ 2 / 2 < (ε / 2) * (n : ℝ) ^ 2 / 2 := by linarith
      linarith
    linarith
  -- Now apply `hM` to `G.induce S` (transported to `Fin S.card` via `Finset.orderIsoOfFin`)!
  let iso : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let GS : SimpleGraph (Fin S.card) := (G.induce S).comap iso
  have hGS_min : (GS.minDegree : ℝ) ≥ α * (S.card : ℝ) := by
    have hne : Nonempty (Fin S.card) := by
      rw [← Fin.pos_iff_nonempty]
      exact hS_pos
    obtain ⟨v₀, hv₀⟩ := GS.exists_minimal_degree_vertex
    have hdeg_eq : GS.degree v₀ = (G.induce S).degree (iso v₀) := by
      refine Finset.card_bij (fun w _ => iso w) (fun w hw => ?_)
        (fun w₁ _ w₂ _ h => iso.injective h) (fun u hu => ⟨iso.symm u, ?_, iso.apply_symm_apply u⟩)
      · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact hw
      · rw [SimpleGraph.mem_neighborFinset] at hu ⊢
        change (G.induce S).Adj (iso v₀) (iso (iso.symm u))
        rw [iso.apply_symm_apply]
        exact hu
    rw [hv₀, hdeg_eq]
    exact hS_deg (iso v₀)
  have hK_in_GS : completeEquipartiteGraph (r' + 1) t ⊑ GS :=
    hM S.card hS_large (G := GS) hGS_min
  rw [hr_eq]
  exact hK_in_GS.trans ⟨{ toFun := fun v => (iso v).1, map_rel' := fun h => h },
    fun _ _ h => iso.injective (Subtype.ext h)⟩

end ErdosStone
