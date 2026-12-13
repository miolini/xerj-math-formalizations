module

public import Mathlib

/-!
# The Hammersley-Clifford Theorem

This file formalizes the **Hammersley-Clifford theorem** for strictly positive probability
distributions / functions `P : (V → S) → ℝ` on a finite simple graph `G : SimpleGraph V`.

- `HammersleyClifford.IsLocalMarkov G P`: For every vertex `v`, the ratio
  `P x / P (Function.update x v 0)` depends only on `x v` and `{x u | G.Adj u v}`.
- `HammersleyClifford.IsCliqueGibbs G P`: `log (P x) = ∑ C, ψ C x` for clique potentials
  `ψ C` depending only on coordinates in `C` and vanishing unless `G.IsClique (C : Set V)`.
- `HammersleyClifford.hammersley_clifford`: `IsLocalMarkov G P ↔ IsCliqueGibbs G P`.
-/

@[expose] public section

namespace HammersleyClifford

/-- Restriction of a configuration `x : V → S` to a subset `B : Finset V`, setting
coordinates outside `B` to the reference state `0 : S`. -/
def restrict {V S : Type*} [DecidableEq V] [Zero S] (B : Finset V) (x : V → S) : V → S :=
  fun v => if v ∈ B then x v else 0

/-- The **local Markov property** for a function `P : (V → S) → ℝ` with respect to a graph
`G : SimpleGraph V`: for every `v : V`, `P x / P (Function.update x v 0)` depends only on
`x v` and the neighbors `{x u | G.Adj u v}`. -/
def IsLocalMarkov {V S : Type*} [DecidableEq V] [Zero S] (G : SimpleGraph V)
    (P : (V → S) → ℝ) : Prop :=
  ∀ (v : V) (x y : V → S), x v = y v → (∀ u, G.Adj u v → x u = y u) →
    P x / P (Function.update x v 0) = P y / P (Function.update y v 0)

/-- **Clique-Gibbs factorization** of `P : (V → S) → ℝ` with respect to `G : SimpleGraph V`:
there exist potentials `ψ : Finset V → (V → S) → ℝ` such that each `ψ C` depends only on
coordinates in `C`, vanishes whenever `C` is not a clique of `G`, and satisfies
`Real.log (P x) = ∑ C, ψ C x` for all `x`. -/
def IsCliqueGibbs {V S : Type*} [Fintype V] (G : SimpleGraph V) (P : (V → S) → ℝ) : Prop :=
  ∃ ψ : Finset V → (V → S) → ℝ,
    (∀ C x y, (∀ v ∈ C, x v = y v) → ψ C x = ψ C y) ∧
    (∀ C : Finset V, ¬ G.IsClique (C : Set V) → ∀ x, ψ C x = 0) ∧
    (∀ x, Real.log (P x) = ∑ C : Finset V, ψ C x)

private lemma sum_powerset_neg_one {V : Type*} [DecidableEq V] (D : Finset V) :
    ∑ E ∈ D.powerset, (-1 : ℝ) ^ E.card = if D = ∅ then 1 else 0 := by
  by_cases hD : D = ∅
  · subst hD; simp
  · obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hD
    have h_split : D.powerset =
        (D.erase v).powerset ∪ ((D.erase v).powerset.image (insert v)) := by
      ext E
      simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hE
        by_cases hvE : v ∈ E
        · right
          refine ⟨E.erase v, ?_, Finset.insert_erase hvE⟩
          exact Finset.erase_subset_erase v hE
        · left
          exact Finset.subset_erase.mpr ⟨hE, hvE⟩
      · rintro (hE | ⟨E', hE', rfl⟩)
        · exact hE.trans (Finset.erase_subset v D)
        · exact Finset.insert_subset_iff.mpr ⟨hv, hE'.trans (Finset.erase_subset v D)⟩
    have h_disj : Disjoint (D.erase v).powerset ((D.erase v).powerset.image (insert v)) := by
      rw [Finset.disjoint_left]
      intro E hE1 hE2
      simp only [Finset.mem_powerset, Finset.mem_image] at hE1 hE2
      obtain ⟨E', _, rfl⟩ := hE2
      exact (Finset.mem_erase.mp (hE1 (Finset.mem_insert_self v E'))).1 rfl
    have h_inj : ∀ E₁ ∈ (D.erase v).powerset, ∀ E₂ ∈ (D.erase v).powerset,
        insert v E₁ = insert v E₂ → E₁ = E₂ := by
      intro E₁ hE1 E₂ hE2 heq
      have hv1 : v ∉ E₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hE1 h)).1 rfl
      have hv2 : v ∉ E₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hE2 h)).1 rfl
      have := congr_arg (fun s : Finset V => s.erase v) heq
      simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
    rw [h_split, Finset.sum_union h_disj, Finset.sum_image h_inj]
    have h_neg : ∑ E ∈ (D.erase v).powerset, (-1 : ℝ) ^ (insert v E).card =
        - ∑ E ∈ (D.erase v).powerset, (-1 : ℝ) ^ E.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun E hE => ?_
      have hvE : v ∉ E := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hE h)).1 rfl
      rw [Finset.card_insert_of_notMem hvE, pow_succ]
      ring
    simp [h_neg, hD]

private lemma mobius_inversion_finset {V : Type*} [Fintype V] [DecidableEq V]
    (f : Finset V → ℝ) :
    ∑ A : Finset V, ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card - B.card) * f B = f Finset.univ := by
  have h_swap : (∑ A : Finset V, ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card - B.card) * f B) =
      ∑ A : Finset V, ∑ B : Finset V,
        if B ⊆ A then (-1 : ℝ) ^ (A.card - B.card) * f B else 0 := by
    refine Finset.sum_congr rfl fun A _ => ?_
    have h_pow : A.powerset = Finset.univ.filter (fun B : Finset V => B ⊆ A) := by
      ext; simp
    rw [h_pow, Finset.sum_filter]
  rw [h_swap, Finset.sum_comm]
  have h_inner : ∀ B : Finset V,
      (∑ A : Finset V, if B ⊆ A then (-1 : ℝ) ^ (A.card - B.card) * f B else 0) =
        if B = Finset.univ then f Finset.univ else 0 := by
    intro B
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have h_bij : ∑ A ∈ Finset.univ.filter (fun A : Finset V => B ⊆ A),
        (-1 : ℝ) ^ (A.card - B.card) =
        ∑ E ∈ (Finset.univ \ B).powerset, (-1 : ℝ) ^ E.card := by
      refine Finset.sum_bij (fun A _ => A \ B) ?_ ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        simp [Finset.mem_powerset]
      · intro A₁ hA1 A₂ hA2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA1 hA2
        have h1 := Finset.sdiff_union_of_subset hA1
        have h2 := Finset.sdiff_union_of_subset hA2
        rw [← h1, ← h2, heq]
      · intro E hE
        simp only [Finset.mem_powerset, Finset.subset_sdiff] at hE
        refine ⟨E ∪ B, by simp, ?_⟩
        exact Finset.union_sdiff_cancel_right hE.2
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA]
    rw [h_bij, sum_powerset_neg_one]
    by_cases hB : B = Finset.univ
    · subst hB; simp
    · have hne : Finset.univ \ B ≠ ∅ := by
        intro h_empty
        rw [Finset.sdiff_eq_empty_iff_subset] at h_empty
        exact hB (Finset.eq_univ_iff_forall.mpr fun v => h_empty (Finset.mem_univ v))
      simp [hne, hB]
  simp_rw [h_inner]
  simp

private lemma restrict_update_eq {V S : Type*} [DecidableEq V] [Zero S]
    (B : Finset V) (u : V) (x : V → S) :
    Function.update (restrict (insert u B) x) u 0 = restrict (B.erase u) x := by
  ext w
  by_cases hwu : w = u
  · subst hwu; simp [restrict]
  · simp [restrict, hwu]

/-- **Hammersley-Clifford theorem**: For a finite simple graph `G` and a strictly positive
function `P : (V → S) → ℝ`, `P` satisfies the local Markov property if and only if `P` admits
a clique-Gibbs factorization. -/
theorem hammersley_clifford {V S : Type*} [Fintype V] [DecidableEq V] [Zero S]
    (G : SimpleGraph V) (P : (V → S) → ℝ) (hP : ∀ x, 0 < P x) :
    IsLocalMarkov G P ↔ IsCliqueGibbs G P := by
  constructor
  · intro h_markov
    let ψ : Finset V → (V → S) → ℝ := fun A x =>
      ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card - B.card) * Real.log (P (restrict B x))
    refine ⟨ψ, ?_, ?_, ?_⟩
    · intro C x y hxy
      refine Finset.sum_congr rfl fun B hB => ?_
      have h_res : restrict B x = restrict B y := by
        ext v
        by_cases hv : v ∈ B
        · simp [restrict, hv, hxy v (Finset.mem_powerset.mp hB hv)]
        · simp [restrict, hv]
      rw [h_res]
    · intro A hA x
      simp only [SimpleGraph.isClique_iff, Set.Pairwise] at hA
      push Not at hA
      obtain ⟨u, huA, v, hvA, huv, h_not_adj⟩ := hA
      let A' : Finset V := (A.erase u).erase v
      have huA' : u ∉ A' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hvA' : v ∉ A' := fun h => (Finset.mem_erase.mp h).1 rfl
      have h_pow_split : A.powerset =
          A'.powerset ∪ A'.powerset.image (insert u) ∪
            (A'.powerset.image (insert v) ∪ A'.powerset.image (fun B => insert u (insert v B))) := by
        ext B
        simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hB
          by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
          · right; right
            refine ⟨(B.erase u).erase v, ?_, ?_⟩
            · exact Finset.erase_subset_erase v (Finset.erase_subset_erase u hB)
            · rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨huv.symm, hvB⟩),
                Finset.insert_erase huB]
          · left; right
            refine ⟨B.erase u, ?_, Finset.insert_erase huB⟩
            exact Finset.subset_erase.mpr ⟨Finset.erase_subset_erase u hB, fun h => hvB (Finset.mem_of_mem_erase h)⟩
          · right; left
            refine ⟨B.erase v, ?_, Finset.insert_erase hvB⟩
            exact Finset.erase_subset_erase v (Finset.subset_erase.mpr ⟨hB, huB⟩)
          · left; left
            exact Finset.subset_erase.mpr ⟨Finset.subset_erase.mpr ⟨hB, huB⟩, hvB⟩
        · rintro ((hB | ⟨B', hB', rfl⟩) | (⟨B', hB', rfl⟩ | ⟨B', hB', rfl⟩))
          · exact hB.trans ((Finset.erase_subset v _).trans (Finset.erase_subset u A))
          · exact Finset.insert_subset_iff.mpr ⟨huA, hB'.trans ((Finset.erase_subset v _).trans (Finset.erase_subset u A))⟩
          · exact Finset.insert_subset_iff.mpr ⟨hvA, hB'.trans ((Finset.erase_subset v _).trans (Finset.erase_subset u A))⟩
          · exact Finset.insert_subset_iff.mpr ⟨huA, Finset.insert_subset_iff.mpr
              ⟨hvA, hB'.trans ((Finset.erase_subset v _).trans (Finset.erase_subset u A))⟩⟩
      let f : Finset V → ℝ := fun B => (-1 : ℝ) ^ (A.card - B.card) * Real.log (P (restrict B x))
      have h_disj1 : Disjoint (A'.powerset) (A'.powerset.image (insert u)) := by
        rw [Finset.disjoint_left]
        intro B h1 h2
        simp only [Finset.mem_powerset, Finset.mem_image] at h1 h2
        obtain ⟨B', _, rfl⟩ := h2
        exact huA' (h1 (Finset.mem_insert_self u B'))
      have h_disj2 : Disjoint (A'.powerset.image (insert v))
          (A'.powerset.image (fun B => insert u (insert v B))) := by
        rw [Finset.disjoint_left]
        intro B h1 h2
        simp only [Finset.mem_powerset, Finset.mem_image] at h1 h2
        obtain ⟨B₁, hB1, rfl⟩ := h1
        obtain ⟨B₂, _, heq⟩ := h2
        have hu_in : u ∈ insert v B₁ := heq ▸ Finset.mem_insert_self u _
        rcases Finset.mem_insert.mp hu_in with rfl | huB1
        · exact huv rfl
        · exact huA' (hB1 huB1)
      have h_disj12 : Disjoint (A'.powerset ∪ A'.powerset.image (insert u))
          (A'.powerset.image (insert v) ∪ A'.powerset.image (fun B => insert u (insert v B))) := by
        rw [Finset.disjoint_left]
        intro B h1 h2
        simp only [Finset.mem_union, Finset.mem_powerset, Finset.mem_image] at h1 h2
        have hv_in : v ∈ B := by
          rcases h2 with ⟨B', _, rfl⟩ | ⟨B', _, rfl⟩
          · exact Finset.mem_insert_self v B'
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self v B')
        rcases h1 with hB | ⟨B', hB', rfl⟩
        · exact hvA' (hB hv_in)
        · rcases Finset.mem_insert.mp hv_in with rfl | hvB'
          · exact huv rfl
          · exact hvA' (hB' hvB')
      dsimp only [ψ]
      change ∑ B ∈ A.powerset, f B = 0
      rw [h_pow_split, Finset.sum_union h_disj12, Finset.sum_union h_disj1, Finset.sum_union h_disj2]
      have h_img_u : ∑ B ∈ A'.powerset.image (insert u), f B =
          ∑ B ∈ A'.powerset, f (insert u B) := by
        refine Finset.sum_image fun B₁ h1 B₂ h2 heq => ?_
        have hu1 : u ∉ B₁ := fun h => huA' (Finset.mem_powerset.mp h1 h)
        have hu2 : u ∉ B₂ := fun h => huA' (Finset.mem_powerset.mp h2 h)
        have := congr_arg (fun s : Finset V => s.erase u) heq
        simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using this
      have h_img_v : ∑ B ∈ A'.powerset.image (insert v), f B =
          ∑ B ∈ A'.powerset, f (insert v B) := by
        refine Finset.sum_image fun B₁ h1 B₂ h2 heq => ?_
        have hv1 : v ∉ B₁ := fun h => hvA' (Finset.mem_powerset.mp h1 h)
        have hv2 : v ∉ B₂ := fun h => hvA' (Finset.mem_powerset.mp h2 h)
        have := congr_arg (fun s : Finset V => s.erase v) heq
        simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
      have h_img_uv : ∑ B ∈ A'.powerset.image (fun B => insert u (insert v B)), f B =
          ∑ B ∈ A'.powerset, f (insert u (insert v B)) := by
        refine Finset.sum_image fun B₁ h1 B₂ h2 heq => ?_
        have hu1 : u ∉ B₁ := fun h => huA' (Finset.mem_powerset.mp h1 h)
        have hu2 : u ∉ B₂ := fun h => huA' (Finset.mem_powerset.mp h2 h)
        have hv1 : v ∉ B₁ := fun h => hvA' (Finset.mem_powerset.mp h1 h)
        have hv2 : v ∉ B₂ := fun h => hvA' (Finset.mem_powerset.mp h2 h)
        have h_er := congr_arg (fun s : Finset V => (s.erase u).erase v) heq
        have h_ne1 : u ∉ insert v B₁ := fun h => by
          rcases Finset.mem_insert.mp h with rfl | h
          · exact huv rfl
          · exact hu1 h
        have h_ne2 : u ∉ insert v B₂ := fun h => by
          rcases Finset.mem_insert.mp h with rfl | h
          · exact huv rfl
          · exact hu2 h
        simpa [Finset.erase_insert h_ne1, Finset.erase_insert h_ne2,
          Finset.erase_insert hv1, Finset.erase_insert hv2] using h_er
      rw [h_img_u, h_img_v, h_img_uv, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun B hB => ?_
      have hB_sub : B ⊆ A' := Finset.mem_powerset.mp hB
      have huB : u ∉ B := fun h => huA' (hB_sub h)
      have hvB : v ∉ B := fun h => hvA' (hB_sub h)
      have h_sub_A : insert u (insert v B) ⊆ A :=
        Finset.insert_subset_iff.mpr ⟨huA, Finset.insert_subset_iff.mpr
          ⟨hvA, hB_sub.trans ((Finset.erase_subset v _).trans (Finset.erase_subset u A))⟩⟩
      have h_card_le : B.card + 2 ≤ A.card := by
        have h_c := Finset.card_le_card h_sub_A
        have hu_nv : u ∉ insert v B := fun h => by
          rcases Finset.mem_insert.mp h with rfl | h
          · exact huv rfl
          · exact huB h
        rw [Finset.card_insert_of_notMem hu_nv, Finset.card_insert_of_notMem hvB] at h_c
        exact h_c
      have h_card_u : A.card - (insert u B).card = A.card - (B.card + 2) + 1 := by
        rw [Finset.card_insert_of_notMem huB]
        omega
      have h_card_v : A.card - (insert v B).card = A.card - (B.card + 2) + 1 := by
        rw [Finset.card_insert_of_notMem hvB]
        omega
      have h_card_uv : A.card - (insert u (insert v B)).card = A.card - (B.card + 2) := by
        have hu_nv : u ∉ insert v B := fun h => by
          rcases Finset.mem_insert.mp h with rfl | h
          · exact huv rfl
          · exact huB h
        rw [Finset.card_insert_of_notMem hu_nv, Finset.card_insert_of_notMem hvB]
      have h_card_B : A.card - B.card = A.card - (B.card + 2) + 2 := by omega
      have h_markov_uv := h_markov u (restrict (insert u (insert v B)) x)
        (restrict (insert u B) x) (by simp [restrict]) (fun w hw => by
          have hwv : w ≠ v := fun h => h_not_adj (h ▸ hw).symm
          by_cases hwu : w = u
          · subst hwu; simp [restrict]
          · simp [restrict, hwu, hwv])
      have hu_nv : u ∉ insert v B := fun h => by
        rcases Finset.mem_insert.mp h with rfl | h
        · exact huv rfl
        · exact huB h
      have h_upd1 : Function.update (restrict (insert u (insert v B)) x) u 0 =
          restrict (insert v B) x := by
        rw [restrict_update_eq, Finset.erase_eq_of_notMem hu_nv]
      have h_upd2 : Function.update (restrict (insert u B) x) u 0 = restrict B x := by
        rw [restrict_update_eq, Finset.erase_eq_of_notMem huB]
      rw [h_upd1, h_upd2] at h_markov_uv
      have h_log_eq : Real.log (P (restrict (insert u (insert v B)) x)) -
          Real.log (P (restrict (insert v B) x)) =
          Real.log (P (restrict (insert u B) x)) - Real.log (P (restrict B x)) := by
        rw [← Real.log_div (hP _).ne' (hP _).ne', ← Real.log_div (hP _).ne' (hP _).ne',
          h_markov_uv]
      simp only [f, h_card_B, h_card_u, h_card_v, h_card_uv, pow_add, pow_one, pow_two]
      linear_combination ((-1 : ℝ) ^ (A.card - (B.card + 2))) * h_log_eq
    · intro x
      have h_res : restrict Finset.univ x = x := by
        ext v; simp [restrict]
      dsimp only [ψ]
      rw [mobius_inversion_finset (fun B => Real.log (P (restrict B x))), h_res]
  · rintro ⟨ψ, hψ_dep, hψ_clique, h_log⟩ v x y hxy_v hxy_adj
    have h_log_diff : Real.log (P x / P (Function.update x v 0)) =
        Real.log (P y / P (Function.update y v 0)) := by
      rw [Real.log_div (hP x).ne' (hP _).ne', Real.log_div (hP y).ne' (hP _).ne',
        h_log x, h_log (Function.update x v 0), h_log y, h_log (Function.update y v 0),
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun C _ => ?_
      by_cases hvC : v ∈ C
      · by_cases hC : G.IsClique (C : Set V)
        · have h_agree1 : ∀ w ∈ C, x w = y w := fun w hw => by
            by_cases hwv : w = v
            · subst hwv; exact hxy_v
            · exact hxy_adj w (hC hw hvC hwv)
          have h_agree2 : ∀ w ∈ C, Function.update x v 0 w = Function.update y v 0 w :=
            fun w hw => by
              by_cases hwv : w = v
              · subst hwv; simp
              · simp [Function.update_of_ne hwv, h_agree1 w hw]
          rw [hψ_dep C x y h_agree1, hψ_dep C _ _ h_agree2]
        · rw [hψ_clique C hC x, hψ_clique C hC _, hψ_clique C hC y, hψ_clique C hC _]
      · have hx_eq : ∀ w ∈ C, x w = Function.update x v 0 w := fun w hw => by
          have hwv : w ≠ v := fun h => hvC (h ▸ hw)
          simp [Function.update_of_ne hwv]
        have hy_eq : ∀ w ∈ C, y w = Function.update y v 0 w := fun w hw => by
          have hwv : w ≠ v := fun h => hvC (h ▸ hw)
          simp [Function.update_of_ne hwv]
        rw [hψ_dep C x _ hx_eq, hψ_dep C y _ hy_eq, sub_self, sub_self]
    exact Real.log_injOn_pos (div_pos (hP x) (hP _)) (div_pos (hP y) (hP _)) h_log_diff

/-- Product-of-potentials form of the **Hammersley-Clifford theorem**: if `P : (V → S) → ℝ`
is strictly positive and locally Markov with respect to `G`, then `P x = ∏ C, Real.exp (ψ C x)`
for clique potentials `ψ`. -/
theorem hammersley_clifford_prod {V S : Type*} [Fintype V] [DecidableEq V] [Zero S]
    (G : SimpleGraph V) (P : (V → S) → ℝ) (hP : ∀ x, 0 < P x)
    (h_markov : IsLocalMarkov G P) :
    ∃ ψ : Finset V → (V → S) → ℝ,
      (∀ C x y, (∀ v ∈ C, x v = y v) → ψ C x = ψ C y) ∧
      (∀ C : Finset V, ¬ G.IsClique (C : Set V) → ∀ x, ψ C x = 0) ∧
      (∀ x, P x = ∏ C : Finset V, Real.exp (ψ C x)) := by
  obtain ⟨ψ, h1, h2, h3⟩ := (hammersley_clifford G P hP).mp h_markov
  refine ⟨ψ, h1, h2, fun x => ?_⟩
  rw [← Real.exp_log (hP x), h3 x, Real.exp_sum]

end HammersleyClifford
