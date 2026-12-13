/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz

/-!
# Kővári-Sós-Turán Theorem

This file formalizes the Kővári-Sós-Turán theorem (Zarankiewicz bound, Q8066611)
for finite simple graphs free of `K_{s, t}`.

## Main Results

* `KovariSosTuran.sum_degree_choose_le`: double-counting bound
  `∑ v, (G.degree v).choose s ≤ (t - 1) * (Fintype.card V).choose s` for any
  `K_{s, t}`-free graph `G` on `V` (`1 ≤ s`, `1 ≤ t`).
* `KovariSosTuran.kovari_sos_turan`:
  `(2 * G.edgeFinset.card : ℝ) ≤ (t - 1 : ℝ) ^ (1 / (s : ℝ)) * n ^ (2 - 1 / (s : ℝ)) + (s - 1 : ℝ) * n`.
* `KovariSosTuran.kovari_sos_turan_half`:
  `(G.edgeFinset.card : ℝ) ≤ (1 / 2 : ℝ) * (t - 1 : ℝ) ^ (1 / (s : ℝ)) * n ^ (2 - 1 / (s : ℝ)) + (1 / 2 : ℝ) * (s - 1 : ℝ) * n`.
* `KovariSosTuran.kovari_sos_turan_c4_free`: `C_4`-free (`s = t = 2`) corollary
  `(G.edgeFinset.card : ℝ) ≤ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) + (1 / 2 : ℝ) * n`.
-/

public section

namespace KovariSosTuran

open Finset SimpleGraph

section Helpers

private lemma commonNeighbors_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : ℕ} (hFree : (completeBipartiteGraph (Fin s) (Fin t)).Free G)
    (S : Finset V) (hS : S.card = s) :
    (Finset.univ.filter (fun v : V => S ⊆ G.neighborFinset v)).card < t := by
  by_contra hge
  rw [not_lt] at hge
  let C : Finset V := Finset.univ.filter (fun v : V => S ⊆ G.neighborFinset v)
  obtain ⟨T, hTC, hT⟩ := Finset.exists_subset_card_eq hge
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    have hvC := Finset.mem_filter.mp (hTC hvT)
    have hAdj := (G.mem_neighborFinset v _).mp (hvC.2 hvS)
    exact G.loopless.irrefl v hAdj
  let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  let eT : Fin t ≃ T := (Fintype.equivFinOfCardEq (by simpa using hT)).symm
  let f : Fin s ⊕ Fin t ↪ V :=
    { toFun := Sum.elim (fun i => (eS i).1) (fun j => (eT j).1)
      inj' := by
        rintro (i₁ | j₁) (i₂ | j₂) h
        · simp only [Sum.elim_inl] at h
          exact congrArg Sum.inl (eS.injective (Subtype.ext h))
        · simp only [Sum.elim_inl, Sum.elim_inr] at h
          exfalso
          exact Finset.disjoint_left.mp hdisj (eS i₁).2 (h ▸ (eT j₂).2)
        · simp only [Sum.elim_inr, Sum.elim_inl] at h
          exfalso
          exact Finset.disjoint_left.mp hdisj (h ▸ (eS i₂).2) (eT j₁).2
        · simp only [Sum.elim_inr] at h
          exact congrArg Sum.inr (eT.injective (Subtype.ext h)) }
  have hcopy : (completeBipartiteGraph (Fin s) (Fin t)) ≤ G.comap f := by
    rintro (i₁ | j₁) (i₂ | j₂) hadj
    · simp [completeBipartiteGraph] at hadj
    · simp only [comap_adj, f]
      have hC : (eT j₂).1 ∈ C := hTC (eT j₂).2
      exact ((G.mem_neighborFinset _ _).mp ((Finset.mem_filter.mp hC).2 (eS i₁).2)).symm
    · simp only [comap_adj, f]
      have hC : (eT j₁).1 ∈ C := hTC (eT j₁).2
      exact (G.mem_neighborFinset _ _).mp ((Finset.mem_filter.mp hC).2 (eS i₂).2)
    · simp [completeBipartiteGraph] at hadj
  exact hFree ⟨⟨f, @hcopy⟩, f.injective⟩

private lemma max_sub_pow_le_factorial_mul_choose (d s : ℕ) (hs : 1 ≤ s) :
    (max ((d : ℝ) - (s - 1 : ℝ)) 0) ^ s ≤ (s.factorial : ℝ) * (d.choose s : ℝ) := by
  by_cases hds : d < s
  · have hle : (d : ℝ) - (s - 1 : ℝ) ≤ 0 := by
      have : (d : ℝ) ≤ (s : ℝ) - 1 := by
        have h1 : d ≤ s - 1 := Nat.le_pred_of_lt hds
        have h2 : (d : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
        rwa [Nat.cast_sub hs, Nat.cast_one] at h2
      linarith
    rw [max_eq_right hle, zero_pow (by omega)]
    rw [Nat.choose_eq_zero_of_lt hds, Nat.cast_zero, mul_zero]
  · rw [not_lt] at hds
    have hnonneg : 0 ≤ (d : ℝ) - (s - 1 : ℝ) := by
      have : (s : ℝ) - 1 ≤ (d : ℝ) := by
        have : ((s - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
        rwa [Nat.cast_sub hs, Nat.cast_one] at this
      linarith
    rw [max_eq_left hnonneg]
    have hdesc : (s.factorial : ℝ) * (d.choose s : ℝ) =
        ∏ i ∈ Finset.range s, ((d : ℝ) - (i : ℝ)) := by
      have hnat : s.factorial * d.choose s = d.descFactorial s :=
        (Nat.descFactorial_eq_factorial_mul_choose d s).symm
      have hcast : ((s.factorial * d.choose s : ℕ) : ℝ) = (d.descFactorial s : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul] at hcast
      rw [hcast]
      have hdesc_cast : ∀ k ≤ d, (d.descFactorial k : ℝ) =
          ∏ i ∈ Finset.range k, ((d : ℝ) - (i : ℝ)) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul,
            ih (Nat.le_of_succ_le hk), mul_comm, Nat.cast_sub (by omega)]
      exact hdesc_cast s hds
    rw [hdesc]
    have hprod_le : ∀ k ≤ s,
        ((d : ℝ) - (s - 1 : ℝ)) ^ k ≤ ∏ i ∈ Finset.range k, ((d : ℝ) - (i : ℝ)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Finset.prod_range_succ]
        refine mul_le_mul (ih (Nat.le_of_succ_le hk)) ?_ hnonneg
          (le_trans (pow_nonneg hnonneg k) (ih (Nat.le_of_succ_le hk)))
        have hk_le : (k : ℝ) ≤ (s : ℝ) - 1 := by
          have : (k : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          rwa [Nat.cast_sub hs, Nat.cast_one] at this
        linarith
    exact hdesc ▸ hprod_le s le_rfl

end Helpers

/-- Double-counting bound for `K_{s, t}`-free graphs:
`∑ v, (G.degree v).choose s ≤ (t - 1) * (Fintype.card V).choose s`. -/
public theorem sum_degree_choose_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : ℕ} (ht : 1 ≤ t) (hFree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    ∑ v : V, (G.degree v).choose s ≤ (t - 1) * (Fintype.card V).choose s := by
  have hleft : ∑ v : V, (G.degree v).choose s =
      ∑ v : V, (Finset.powersetCard s (G.neighborFinset v)).card := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_powersetCard, G.card_neighborFinset_eq_degree]
  have hswap : (∑ v : V, (Finset.powersetCard s (G.neighborFinset v)).card) =
      ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset V),
        (Finset.univ.filter (fun v : V => S ⊆ G.neighborFinset v)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext S; simp [Finset.mem_powersetCard, and_comm]) fun _ _ => rfl
  rw [hleft, hswap]
  calc ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset V),
        (Finset.univ.filter (fun v : V => S ⊆ G.neighborFinset v)).card
      ≤ ∑ _S ∈ Finset.powersetCard s (Finset.univ : Finset V), (t - 1) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hS_card : S.card = s := (Finset.mem_powersetCard.mp hS).2
        have hlt := commonNeighbors_card_lt G hFree S hS_card
        omega
    _ = (t - 1) * (Fintype.card V).choose s := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **Kővári-Sós-Turán Theorem** (Q8066611): for a finite simple graph `G` on `n` vertices
containing no copy of `K_{s, t}` (`1 ≤ s`, `1 ≤ t`),
`(2 * G.edgeFinset.card : ℝ) ≤ (t - 1 : ℝ) ^ (1 / (s : ℝ)) * n ^ (2 - 1 / (s : ℝ)) + (s - 1 : ℝ) * n`. -/
public theorem kovari_sos_turan {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hFree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    (2 * G.edgeFinset.card : ℝ) ≤
      (t - 1 : ℝ) ^ (1 / (s : ℝ)) * (Fintype.card V : ℝ) ^ (2 - 1 / (s : ℝ)) +
        (s - 1 : ℝ) * (Fintype.card V : ℝ) := by
  by_cases hn : Fintype.card V = 0
  · have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    have hE : G.edgeFinset = ∅ := by
      ext e
      refine Sym2.ind (fun u _ => hV.elim u) e
    simp only [hE, Finset.card_empty, Nat.cast_zero, mul_zero, hn]
    have ht1 : (0 : ℝ) ≤ (t - 1 : ℝ) := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    positivity
  · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    let y : V → ℝ := fun v => max ((G.degree v : ℝ) - (s - 1 : ℝ)) 0
    have hy_nonneg : ∀ v, 0 ≤ y v := fun v => le_max_right _ _
    have hy_pow_sum : (∑ v : V, y v) ^ s ≤
        (Fintype.card V : ℝ) ^ (s - 1) * ∑ v : V, y v ^ s := by
      have hj := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset V))
        (f := y) (fun v _ => hy_nonneg v) (s - 1)
      rw [Finset.card_univ, Nat.sub_add_cancel hs] at hj
      rw [div_le_iff₀ (by positivity)] at hj
      linarith [hj]
    have hsum_y_pow : ∑ v : V, y v ^ s ≤
        (s.factorial : ℝ) * ((t - 1 : ℝ) * ((Fintype.card V).choose s : ℝ)) := by
      calc ∑ v : V, y v ^ s
          ≤ ∑ v : V, (s.factorial : ℝ) * ((G.degree v).choose s : ℝ) :=
            Finset.sum_le_sum fun v _ => max_sub_pow_le_factorial_mul_choose (G.degree v) s hs
        _ = (s.factorial : ℝ) * ∑ v : V, ((G.degree v).choose s : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (s.factorial : ℝ) * ((t - 1 : ℝ) * ((Fintype.card V).choose s : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hdc := sum_degree_choose_le G ht hFree
            have hdc_r : ((∑ v : V, (G.degree v).choose s : ℕ) : ℝ) ≤
                ((t - 1) * (Fintype.card V).choose s : ℕ) := by exact_mod_cast hdc
            push_cast [Nat.cast_sub ht] at hdc_r
            exact hdc_r
    have hchoose_le : (s.factorial : ℝ) * ((Fintype.card V).choose s : ℝ) ≤
        (Fintype.card V : ℝ) ^ s := by
      have h1 : s.factorial * (Fintype.card V).choose s = (Fintype.card V).descFactorial s :=
        (Nat.descFactorial_eq_factorial_mul_choose (Fintype.card V) s).symm
      have h2 : (Fintype.card V).descFactorial s ≤ (Fintype.card V) ^ s :=
        Nat.descFactorial_le_pow (Fintype.card V) s
      exact_mod_cast h1 ▸ h2
    have hpow_bound : (∑ v : V, y v) ^ s ≤
        (t - 1 : ℝ) * (Fintype.card V : ℝ) ^ (2 * s - 1) := by
      calc (∑ v : V, y v) ^ s
          ≤ (Fintype.card V : ℝ) ^ (s - 1) *
              ((s.factorial : ℝ) * ((t - 1 : ℝ) * ((Fintype.card V).choose s : ℝ))) :=
            le_trans hy_pow_sum (mul_le_mul_of_nonneg_left hsum_y_pow (by positivity))
        _ = (Fintype.card V : ℝ) ^ (s - 1) * (t - 1 : ℝ) *
              ((s.factorial : ℝ) * ((Fintype.card V).choose s : ℝ)) := by ring
        _ ≤ (Fintype.card V : ℝ) ^ (s - 1) * (t - 1 : ℝ) * (Fintype.card V : ℝ) ^ s := by
            refine mul_le_mul_of_nonneg_left hchoose_le ?_
            have ht1 : (0 : ℝ) ≤ (t - 1 : ℝ) := by
              have : (1 : ℝ) ≤ t := by exact_mod_cast ht
              linarith
            positivity
        _ = (t - 1 : ℝ) * ((Fintype.card V : ℝ) ^ (s - 1) * (Fintype.card V : ℝ) ^ s) := by ring
        _ = (t - 1 : ℝ) * (Fintype.card V : ℝ) ^ (2 * s - 1) := by
            rw [← pow_add, show s - 1 + s = 2 * s - 1 by omega]
    have hsum_y_nonneg : 0 ≤ ∑ v : V, y v := Finset.sum_nonneg fun v _ => hy_nonneg v
    have ht1_nonneg : (0 : ℝ) ≤ (t - 1 : ℝ) := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    have hrpow : (∑ v : V, y v) ≤
        (t - 1 : ℝ) ^ (1 / (s : ℝ)) * (Fintype.card V : ℝ) ^ (2 - 1 / (s : ℝ)) := by
      have h1 : ((∑ v : V, y v) ^ s) ^ (1 / (s : ℝ)) ≤
          ((t - 1 : ℝ) * (Fintype.card V : ℝ) ^ (2 * s - 1)) ^ (1 / (s : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpow_bound (by positivity)
      have hlhs : ((∑ v : V, y v) ^ s) ^ (1 / (s : ℝ)) = ∑ v : V, y v := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_y_nonneg,
          mul_one_div_cancel (ne_of_gt hs_pos), Real.rpow_one]
      have hrhs : ((t - 1 : ℝ) * (Fintype.card V : ℝ) ^ (2 * s - 1)) ^ (1 / (s : ℝ)) =
          (t - 1 : ℝ) ^ (1 / (s : ℝ)) * (Fintype.card V : ℝ) ^ (2 - 1 / (s : ℝ)) := by
        rw [Real.mul_rpow ht1_nonneg (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (le_of_lt hn_pos)]
        congr 2
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * s), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp [ne_of_gt hs_pos]
      rwa [hlhs, hrhs] at h1
    have hdeg_sum : (2 * G.edgeFinset.card : ℝ) - (s - 1 : ℝ) * (Fintype.card V : ℝ) ≤
        ∑ v : V, y v := by
      have hsum_deg : (∑ v : V, (G.degree v : ℝ)) = (2 * G.edgeFinset.card : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      calc (2 * G.edgeFinset.card : ℝ) - (s - 1 : ℝ) * (Fintype.card V : ℝ)
          = ∑ v : V, ((G.degree v : ℝ) - (s - 1 : ℝ)) := by
            rw [Finset.sum_sub_distrib, hsum_deg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
        _ ≤ ∑ v : V, y v := Finset.sum_le_sum fun v _ => le_max_left _ _
    linarith

/-- Half-form of the **Kővári-Sós-Turán Theorem** (Q8066611):
`(G.edgeFinset.card : ℝ) ≤ (1 / 2 : ℝ) * (t - 1 : ℝ) ^ (1 / (s : ℝ)) * n ^ (2 - 1 / (s : ℝ)) + (1 / 2 : ℝ) * (s - 1 : ℝ) * n`. -/
public theorem kovari_sos_turan_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hFree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    (G.edgeFinset.card : ℝ) ≤
      (1 / 2 : ℝ) * (t - 1 : ℝ) ^ (1 / (s : ℝ)) * (Fintype.card V : ℝ) ^ (2 - 1 / (s : ℝ)) +
        (1 / 2 : ℝ) * (s - 1 : ℝ) * (Fintype.card V : ℝ) := by
  have h := kovari_sos_turan G hs ht hFree
  linarith

/-- `C_4`-free (`s = t = 2`) corollary of the **Kővári-Sós-Turán Theorem** (Q8066611):
`(G.edgeFinset.card : ℝ) ≤ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) + (1 / 2 : ℝ) * n`. -/
public theorem kovari_sos_turan_c4_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hFree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G) :
    (G.edgeFinset.card : ℝ) ≤
      (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) +
        (1 / 2 : ℝ) * (Fintype.card V : ℝ) := by
  have h := kovari_sos_turan_half G (by norm_num) (by norm_num) hFree
  norm_num at h
  exact h

end KovariSosTuran
