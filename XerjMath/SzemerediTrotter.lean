module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sym
public import Mathlib.Tactic

/-!
# Szemeredi-Trotter Theorem (via Crossing Number Inequality)

Formalizes Székely's 1997 proof of the Szemerédi-Trotter point-line incidence bound:
1. `crossing_number_ineq`: for any finite simple graph `G` with a set of crossings `C`
   (pairs of vertex-disjoint edges) whose induced subgraphs satisfy Euler's planar bound
   `e(S) ≤ 3 |S| + cr(S)`, if `4 v ≤ e`, then `e^3 / (64 v^2) ≤ cr`.
2. `szemeredi_trotter_from_crossing`: deduces `I ≤ 4 (n m)^(2/3) + 4 n + m` from the
   crossing number inequality.
3. Concrete straight-line incidence graph `incidenceGraph` for finite point/line sets in `ℝ × ℝ`,
   proving `e ≥ I - m` and `cr ≤ m (m - 1) / 2`, and the `szemeredi_trotter` theorem.
-/

public section

namespace SzemerediTrotter

open Finset

/-- Binomial expectation identity for an indicator of a `k`-element subset `T ⊆ univ`:
`∑ S : Finset V, (if T ⊆ S then p^|S| (1-p)^{|V|-|S|} else 0) = p^|T|`. -/
private lemma sum_prob_subset {V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset V) (p : ℝ) :
    (∑ S : Finset V, if T ⊆ S then p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) else 0) =
      p ^ T.card := by
  let U : Finset V := Finset.univ \ T
  have hdisj : Disjoint T U := disjoint_sdiff_self_right
  have hunion : T ∪ U = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ T)
  have hcard_U : U.card = Fintype.card V - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hbij : (∑ S : Finset V,
      if T ⊆ S then p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) else 0) =
      ∑ A ∈ U.powerset, p ^ (T.card + A.card) * (1 - p) ^ (U.card - A.card) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun S hS => S \ T) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_univ x, hx.2⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter] at hS₁ hS₂
      have h1 : T ∪ (S₁ \ T) = S₁ := Finset.union_sdiff_of_subset hS₁.2
      have h2 : T ∪ (S₂ \ T) = S₂ := Finset.union_sdiff_of_subset hS₂.2
      rw [← h1, ← h2, heq]
    · intro A hA
      rw [Finset.mem_powerset] at hA
      refine ⟨T ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
      have hdisjA : Disjoint T A := Finset.disjoint_of_subset_right hA hdisj
      exact Finset.union_sdiff_cancel_left hdisjA
    · intro S hS
      rw [Finset.mem_filter] at hS
      have hsub : T ⊆ S := hS.2
      have hcardS : S.card = T.card + (S \ T).card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hsub]
      have hcard_rem : Fintype.card V - S.card = U.card - (S \ T).card := by
        rw [hcardS, hcard_U]
        omega
      rw [hcard_rem, hcardS]
  rw [hbij]
  have hfactor : ∀ A ∈ U.powerset,
      p ^ (T.card + A.card) * (1 - p) ^ (U.card - A.card) =
      p ^ T.card * (p ^ A.card * (1 - p) ^ (U.card - A.card)) := by
    intro A _
    rw [pow_add]
    ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  have hbinom : (∑ A ∈ U.powerset, p ^ A.card * (1 - p) ^ (U.card - A.card)) = 1 := by
    have hpow := add_pow p (1 - p) U.card
    simp only [add_sub_cancel, one_pow] at hpow
    have hgrp : ∑ m ∈ Finset.range (U.card + 1),
        p ^ m * (1 - p) ^ (U.card - m) * (U.card.choose m : ℝ) =
        ∑ A ∈ U.powerset, p ^ A.card * (1 - p) ^ (U.card - A.card) := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun A hA =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hA))))]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_le : m ≤ U.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hconst : ∑ A ∈ U.powerset.filter (fun A => A.card = m),
          p ^ A.card * (1 - p) ^ (U.card - A.card) =
          ∑ _A ∈ U.powerset.filter (fun A => A.card = m),
          p ^ m * (1 - p) ^ (U.card - m) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [(Finset.mem_filter.mp hA).2]
      rw [hconst, Finset.sum_const, Finset.powersetCard_eq_filter.symm, Finset.card_powersetCard,
        nsmul_eq_mul, mul_comm]
    rw [← hgrp, ← hpow]
  rw [hbinom, mul_one]

/-- **Crossing Number Inequality** (Ajtai-Chvátal-Newborn-Szemerédi / Leighton):
For a finite simple graph `G` with `v` vertices, `e ≥ 4 v` edges, and a set `C` of unordered
pairs of vertex-disjoint edges (crossings) such that every induced subgraph `S` obeys Euler's
planar bound `e(S) ≤ 3 |S| + cr(S)`, we have `C.card ≥ e^3 / (64 v^2)`. -/
public theorem crossing_number_ineq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 (Sym2 V)))
    (_hC_mem : ∀ c ∈ C, ∀ e ∈ c, e ∈ G.edgeFinset)
    (hC_disj : ∀ c ∈ C, ∀ e₁ e₂, c = s(e₁, e₂) →
      ∃ u₁ v₁ u₂ v₂ : V, e₁ = s(u₁, v₁) ∧ e₂ = s(u₂, v₂) ∧
        ({u₁, v₁, u₂, v₂} : Finset V).card = 4)
    (heuler : ∀ S : Finset V,
      ((G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card : ℝ) ≤
        3 * S.card + (C.filter (fun c => ∀ e ∈ c, ∀ u ∈ e, u ∈ S)).card)
    (hne : 0 < Fintype.card V)
    (h4v : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    (G.edgeFinset.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) ≤ C.card := by
  let v : ℕ := Fintype.card V
  let e : ℕ := G.edgeFinset.card
  let cr : ℕ := C.card
  have he_pos : (0 : ℝ) < e := by
    have : 0 < e := lt_of_lt_of_le (by positivity) h4v
    exact Nat.cast_pos.mpr this
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hne
  let p : ℝ := 4 * (v : ℝ) / e
  have hp_pos : 0 < p := by positivity
  have hp_le : p ≤ 1 := by
    rw [div_le_one he_pos]
    exact_mod_cast h4v
  let w : Finset V → ℝ := fun S => p ^ S.card * (1 - p) ^ (v - S.card)
  have hw_nonneg : ∀ S, 0 ≤ w S := fun S => by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp_le
    exact mul_nonneg (pow_nonneg (le_of_lt hp_pos) _) (pow_nonneg h1p _)
  have h_exp_sum : 0 ≤ ∑ S : Finset V, w S *
      ((C.filter (fun c => ∀ e ∈ c, ∀ u ∈ e, u ∈ S)).card -
       (G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card + 3 * (S.card : ℝ)) := by
    refine Finset.sum_nonneg fun S _ => mul_nonneg (hw_nonneg S) ?_
    linarith [heuler S]
  have hEV : (∑ S : Finset V, w S * (S.card : ℝ)) = p * v := by
    have h1 : ∀ S : Finset V, w S * (S.card : ℝ) =
        ∑ x ∈ Finset.univ, if ({x} : Finset V) ⊆ S then w S else 0 := by
      intro S
      simp only [Finset.singleton_subset_iff, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ x : V, (∑ S : Finset V, if ({x} : Finset V) ⊆ S then w S else 0) = p := by
      intro x
      have hsub := sum_prob_subset ({x} : Finset V) p
      simp only [Finset.card_singleton, pow_one] at hsub
      exact hsub
    rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hEE : (∑ S : Finset V, w S *
      ((G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card : ℝ)) = p ^ 2 * e := by
    have h1 : ∀ S : Finset V, w S *
        ((G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card : ℝ) =
        ∑ ed ∈ G.edgeFinset, if (∀ u ∈ ed, u ∈ S) then w S else 0 := by
      intro S
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ed _ => ?_
      split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ ed ∈ G.edgeFinset,
        (∑ S : Finset V, if (∀ u ∈ ed, u ∈ S) then w S else 0) = p ^ 2 := by
      intro ed hed
      rw [SimpleGraph.mem_edgeFinset] at hed
      induction ed using Sym2.ind with
      | _ x y =>
        have hne_xy : x ≠ y := G.ne_of_adj hed
        have hsub : ∀ S : Finset V, (∀ u ∈ s(x, y), u ∈ S) ↔ ({x, y} : Finset V) ⊆ S := by
          intro S
          simp [Finset.insert_subset_iff]
        simp_rw [hsub]
        have hcard2 : ({x, y} : Finset V).card = 2 :=
          Finset.card_pair hne_xy
        rw [← hcard2]
        exact sum_prob_subset {x, y} p
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm (e : ℝ) (p ^ 2)]
  have hEC : (∑ S : Finset V, w S *
      ((C.filter (fun c => ∀ e ∈ c, ∀ u ∈ e, u ∈ S)).card : ℝ)) = p ^ 4 * cr := by
    have h1 : ∀ S : Finset V, w S *
        ((C.filter (fun c => ∀ e ∈ c, ∀ u ∈ e, u ∈ S)).card : ℝ) =
        ∑ c ∈ C, if (∀ e ∈ c, ∀ u ∈ e, u ∈ S) then w S else 0 := by
      intro S
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ c ∈ C, (∑ S : Finset V, if (∀ e ∈ c, ∀ u ∈ e, u ∈ S) then w S else 0) = p ^ 4 := by
      intro c hc
      induction c using Sym2.ind with
      | _ e₁ e₂ =>
        obtain ⟨u₁, v₁, u₂, v₂, rfl, rfl, hcard4⟩ := hC_disj s(e₁, e₂) hc e₁ e₂ rfl
        have hsub : ∀ S : Finset V,
            (∀ e ∈ s(s(u₁, v₁), s(u₂, v₂)), ∀ u ∈ e, u ∈ S) ↔
              ({u₁, v₁, u₂, v₂} : Finset V) ⊆ S := by
          intro S
          simp [Finset.insert_subset_iff]
          tauto
        simp_rw [hsub]
        rw [← hcard4]
        exact sum_prob_subset {u₁, v₁, u₂, v₂} p
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm (cr : ℝ) (p ^ 4)]
  have hsplit : ∑ S : Finset V, w S *
      ((C.filter (fun c => ∀ e ∈ c, ∀ u ∈ e, u ∈ S)).card -
       (G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card + 3 * (S.card : ℝ)) =
      (∑ S : Finset V, w S * ((C.filter (fun c => ∀ e ∈ c, ∀ u ∈ e, u ∈ S)).card : ℝ)) -
      (∑ S : Finset V, w S * ((G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card : ℝ)) +
      3 * (∑ S : Finset V, w S * (S.card : ℝ)) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hsplit, hEC, hEE, hEV] at h_exp_sum
  have hp4_pos : 0 < p ^ 4 := pow_pos hp_pos 4
  have hineq : p ^ 2 * e - 3 * (p * v) ≤ p ^ 4 * cr := by linarith
  have hlhs : p ^ 2 * e - 3 * (p * v) = 4 * (v : ℝ) ^ 2 / e := by
    dsimp only [p]
    field_simp
    ring
  rw [hlhs] at hineq
  have hp4_eq : p ^ 4 = 256 * (v : ℝ) ^ 4 / (e : ℝ) ^ 4 := by
    dsimp only [p]
    ring
  rw [hp4_eq] at hineq
  have hcr_ge : (e : ℝ) ^ 3 / (64 * (v : ℝ) ^ 2) ≤ cr := by
    have hmul : 4 * (v : ℝ) ^ 2 / e ≤ 256 * (v : ℝ) ^ 4 / (e : ℝ) ^ 4 * cr := hineq
    rw [div_le_iff₀ (by positivity)]
    have h1 : 4 * (v : ℝ) ^ 2 / e * (e : ℝ) ^ 4 ≤
        256 * (v : ℝ) ^ 4 / (e : ℝ) ^ 4 * cr * (e : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right hmul (by positivity)
    field_simp at h1
    nlinarith
  exact hcr_ge

/-- Abstract **Szemerédi-Trotter bound** deduced from the crossing number inequality. -/
public lemma szemeredi_trotter_from_crossing (n m I e cr : ℕ)
    (he : I ≤ e + m) (hcr : (cr : ℝ) ≤ (m : ℝ) ^ 2 / 2)
    (hcni : 4 * n ≤ e → (e : ℝ) ^ 3 / (64 * (n : ℝ) ^ 2) ≤ cr)
    (hn0 : n = 0 → I = 0) :
    (I : ℝ) ≤ 4 * ((n : ℝ) * m) ^ ((2 : ℝ) / 3) + 4 * n + m := by
  by_cases hn : n = 0
  · rw [hn0 hn]; simp; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  by_cases h4n : e < 4 * n
  · have he_lt : (e : ℝ) ≤ 4 * n := by exact_mod_cast le_of_lt h4n
    have hI_le : (I : ℝ) ≤ e + m := by exact_mod_cast he
    have hpow : 0 ≤ 4 * ((n : ℝ) * m) ^ ((2 : ℝ) / 3) := by positivity
    linarith
  push Not at h4n
  have h1 : (e : ℝ) ^ 3 / (64 * (n : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 / 2 := le_trans (hcni h4n) hcr
  have h2 : (e : ℝ) ^ 3 ≤ 32 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h1
    linarith
  have h3 : (e : ℝ) ^ 3 ≤ (4 * ((n : ℝ) * m) ^ ((2 : ℝ) / 3)) ^ 3 := by
    have hpow3 : (4 * ((n : ℝ) * m) ^ ((2 : ℝ) / 3)) ^ 3 = 64 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) * m) ^ ((2 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by positivity)]
      norm_num
      ring
    rw [hpow3]
    have hnn : 0 ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ 2 := by positivity
    linarith
  have he_le : (e : ℝ) ≤ 4 * ((n : ℝ) * m) ^ ((2 : ℝ) / 3) := by
    by_contra hgt
    push Not at hgt
    have hpow_lt : (4 * ((n : ℝ) * m) ^ ((2 : ℝ) / 3)) ^ 3 < (e : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    linarith
  have hI_le : (I : ℝ) ≤ e + m := by exact_mod_cast he
  linarith

/-- A line in `ℝ²` represented by a base point and a nonzero direction vector. -/
public structure Line2D where
  /-- Base point on the line. -/
  base : ℝ × ℝ
  /-- Nonzero direction vector. -/
  dir : ℝ × ℝ
  dir_ne : dir ≠ 0

/-- Point-on-line incidence predicate: `p` lies on `ℓ` iff `p = ℓ.base + t • ℓ.dir` for some `t : ℝ`. -/
public def Line2D.Mem (p : ℝ × ℝ) (ℓ : Line2D) : Prop :=
  ∃ t : ℝ, p.1 = ℓ.base.1 + t * ℓ.dir.1 ∧ p.2 = ℓ.base.2 + t * ℓ.dir.2

/-- Two distinct points determine at most one line (as sets of points). -/
private lemma line2D_eq_of_two_mem {p q : ℝ × ℝ} (hpq : p ≠ q) {ℓ₁ ℓ₂ : Line2D}
    (hp1 : ℓ₁.Mem p) (hq1 : ℓ₁.Mem q) (hp2 : ℓ₂.Mem p) (hq2 : ℓ₂.Mem q) :
    ∀ r : ℝ × ℝ, ℓ₁.Mem r ↔ ℓ₂.Mem r := by
  obtain ⟨tp1, hpx1, hpy1⟩ := hp1
  obtain ⟨tq1, hqx1, hqy1⟩ := hq1
  obtain ⟨tp2, hpx2, hpy2⟩ := hp2
  obtain ⟨tq2, hqx2, hqy2⟩ := hq2
  have ht1 : tp1 ≠ tq1 := by
    intro h
    apply hpq
    ext <;> simp [hpx1, hpy1, hqx1, hqy1, h]
  have ht2 : tp2 ≠ tq2 := by
    intro h
    apply hpq
    ext <;> simp [hpx2, hpy2, hqx2, hqy2, h]
  have hdx : (tq1 - tp1) * ℓ₁.dir.1 = (tq2 - tp2) * ℓ₂.dir.1 := by linarith
  have hdy : (tq1 - tp1) * ℓ₁.dir.2 = (tq2 - tp2) * ℓ₂.dir.2 := by linarith
  have hne1 : tq1 - tp1 ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hne2 : tq2 - tp2 ≠ 0 := sub_ne_zero.mpr ht2.symm
  intro r
  constructor
  · rintro ⟨tr, hrx, hry⟩
    refine ⟨tp2 + (tr - tp1) * (tq2 - tp2) / (tq1 - tp1), ?_, ?_⟩
    · have h1 : ℓ₁.dir.1 = ((tq2 - tp2) / (tq1 - tp1)) * ℓ₂.dir.1 := by
        field_simp; linarith
      calc r.1 = p.1 + (tr - tp1) * ℓ₁.dir.1 := by linarith
        _ = ℓ₂.base.1 + tp2 * ℓ₂.dir.1 + (tr - tp1) * (((tq2 - tp2) / (tq1 - tp1)) * ℓ₂.dir.1) := by
            rw [hpx2, h1]
        _ = ℓ₂.base.1 + (tp2 + (tr - tp1) * (tq2 - tp2) / (tq1 - tp1)) * ℓ₂.dir.1 := by ring
    · have h2 : ℓ₁.dir.2 = ((tq2 - tp2) / (tq1 - tp1)) * ℓ₂.dir.2 := by
        field_simp; linarith
      calc r.2 = p.2 + (tr - tp1) * ℓ₁.dir.2 := by linarith
        _ = ℓ₂.base.2 + tp2 * ℓ₂.dir.2 + (tr - tp1) * (((tq2 - tp2) / (tq1 - tp1)) * ℓ₂.dir.2) := by
            rw [hpy2, h2]
        _ = ℓ₂.base.2 + (tp2 + (tr - tp1) * (tq2 - tp2) / (tq1 - tp1)) * ℓ₂.dir.2 := by ring
  · rintro ⟨tr, hrx, hry⟩
    refine ⟨tp1 + (tr - tp2) * (tq1 - tp1) / (tq2 - tp2), ?_, ?_⟩
    · have h1 : ℓ₂.dir.1 = ((tq1 - tp1) / (tq2 - tp2)) * ℓ₁.dir.1 := by
        field_simp; linarith
      calc r.1 = p.1 + (tr - tp2) * ℓ₂.dir.1 := by linarith
        _ = ℓ₁.base.1 + tp1 * ℓ₁.dir.1 + (tr - tp2) * (((tq1 - tp1) / (tq2 - tp2)) * ℓ₁.dir.1) := by
            rw [hpx1, h1]
        _ = ℓ₁.base.1 + (tp1 + (tr - tp2) * (tq1 - tp1) / (tq2 - tp2)) * ℓ₁.dir.1 := by ring
    · have h2 : ℓ₂.dir.2 = ((tq1 - tp1) / (tq2 - tp2)) * ℓ₁.dir.2 := by
        field_simp; linarith
      calc r.2 = p.2 + (tr - tp2) * ℓ₂.dir.2 := by linarith
        _ = ℓ₁.base.2 + tp1 * ℓ₁.dir.2 + (tr - tp2) * (((tq1 - tp1) / (tq2 - tp2)) * ℓ₁.dir.2) := by
            rw [hpy1, h2]
        _ = ℓ₁.base.2 + (tp1 + (tr - tp2) * (tq1 - tp1) / (tq2 - tp2)) * ℓ₁.dir.2 := by ring

/-- Parameter of `p` along `ℓ` (exact when `ℓ.Mem p`). -/
private noncomputable def Line2D.param (ℓ : Line2D) (p : ℝ × ℝ) : ℝ :=
  ((p.1 - ℓ.base.1) * ℓ.dir.1 + (p.2 - ℓ.base.2) * ℓ.dir.2) / (ℓ.dir.1 ^ 2 + ℓ.dir.2 ^ 2)

private lemma line2D_dir_sq_pos (ℓ : Line2D) : 0 < ℓ.dir.1 ^ 2 + ℓ.dir.2 ^ 2 := by
  by_contra h
  push Not at h
  have h1 : ℓ.dir.1 ^ 2 ≤ 0 := by linarith [sq_nonneg ℓ.dir.2]
  have h2 : ℓ.dir.2 ^ 2 ≤ 0 := by linarith [sq_nonneg ℓ.dir.1]
  have hd1 : ℓ.dir.1 = 0 := sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
  have hd2 : ℓ.dir.2 = 0 := sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
  exact ℓ.dir_ne (Prod.ext hd1 hd2)

private lemma line2D_mem_param {ℓ : Line2D} {p : ℝ × ℝ} (hp : ℓ.Mem p) :
    p.1 = ℓ.base.1 + ℓ.param p * ℓ.dir.1 ∧ p.2 = ℓ.base.2 + ℓ.param p * ℓ.dir.2 := by
  obtain ⟨t, hx, hy⟩ := hp
  have hpos : ℓ.dir.1 ^ 2 + ℓ.dir.2 ^ 2 ≠ 0 := ne_of_gt (line2D_dir_sq_pos ℓ)
  have hpar : ℓ.param p = t := by
    dsimp only [Line2D.param]
    rw [hx, hy]
    field_simp
    ring
  rw [hpar]
  exact ⟨hx, hy⟩

private lemma line2D_param_inj {ℓ : Line2D} {p q : ℝ × ℝ} (hp : ℓ.Mem p) (hq : ℓ.Mem q)
    (heq : ℓ.param p = ℓ.param q) : p = q := by
  obtain ⟨px, py⟩ := line2D_mem_param hp
  obtain ⟨qx, qy⟩ := line2D_mem_param hq
  ext
  · rw [px, qx, heq]
  · rw [py, qy, heq]

/-- Two points `p, q` are consecutive on `(P, ℓ)` if both lie on `ℓ`, `p ≠ q`, and no point
of `P` on `ℓ` has parameter strictly between `ℓ.param p` and `ℓ.param q`. -/
private def ConsecutiveOn (P : Finset (ℝ × ℝ)) (ℓ : Line2D) (p q : ℝ × ℝ) : Prop :=
  ℓ.Mem p ∧ ℓ.Mem q ∧ p ≠ q ∧
    ∀ r ∈ P, ℓ.Mem r → ¬ (min (ℓ.param p) (ℓ.param q) < ℓ.param r ∧
      ℓ.param r < max (ℓ.param p) (ℓ.param q))

/-- Straight-line incidence graph on `P` with respect to `L`: two points in `P` are adjacent iff
they are consecutive along some line `ℓ ∈ L`. -/
public noncomputable def incidenceGraph (P : Finset (ℝ × ℝ)) (L : Finset Line2D) :
    SimpleGraph P where
  Adj u v := ∃ ℓ ∈ L, ConsecutiveOn P ℓ u.1 v.1
  symm := ⟨by
    rintro u v ⟨ℓ, hℓ, hp, hq, hne, hcon⟩
    exact ⟨ℓ, hℓ, hq, hp, hne.symm, fun r hr hrm => by
      simpa only [min_comm, max_comm] using hcon r hr hrm⟩⟩
  loopless := ⟨by
    rintro u ⟨ℓ, _, _, _, hne, _⟩
    exact hne rfl⟩

/-- Total number of point-line incidences `|{ (p, ℓ) ∈ P × L : p ∈ ℓ }|`. -/
public noncomputable def incidences (P : Finset (ℝ × ℝ)) (L : Finset Line2D) : ℕ := by
  classical
  exact ((P ×ˢ L).filter (fun pl => pl.2.Mem pl.1)).card

/-- `x` lies on the open line segment between `p` and `q`. -/
private def OpenSegMem (p q x : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x.1 = p.1 + t * (q.1 - p.1) ∧ x.2 = p.2 + t * (q.2 - p.2)

/-- Two unordered pairs of vertices cross if they are four distinct vertices whose open segments
intersect at a point in `ℝ²`. -/
private def SegCross {P : Finset (ℝ × ℝ)} (e₁ e₂ : Sym2 P) : Prop :=
  ∃ u₁ v₁ u₂ v₂ : P, e₁ = s(u₁, v₁) ∧ e₂ = s(u₂, v₂) ∧
    ({u₁, v₁, u₂, v₂} : Finset P).card = 4 ∧
    ∃ x : ℝ × ℝ, OpenSegMem u₁.1 v₁.1 x ∧ OpenSegMem u₂.1 v₂.1 x

/-- Set of straight-line crossings of `incidenceGraph P L`: unordered pairs of vertex-disjoint
edges whose open segments intersect. -/
public noncomputable def crossings (P : Finset (ℝ × ℝ)) (L : Finset Line2D) :
    Finset (Sym2 (Sym2 P)) := by
  classical
  letI : DecidableRel (incidenceGraph P L).Adj := Classical.decRel _
  let G := incidenceGraph P L
  exact ((G.edgeFinset ×ˢ G.edgeFinset).filter (fun p => SegCross p.1 p.2)).image
    (fun p => s(p.1, p.2))

private lemma openSegMem_on_line {ℓ : Line2D} {p q x : ℝ × ℝ} (hp : ℓ.Mem p) (hq : ℓ.Mem q)
    (hpq : p ≠ q) (hx : OpenSegMem p q x) :
    ℓ.Mem x ∧ min (ℓ.param p) (ℓ.param q) < ℓ.param x ∧
      ℓ.param x < max (ℓ.param p) (ℓ.param q) := by
  obtain ⟨t, ht0, ht1, hxx, hxy⟩ := hx
  obtain ⟨px, py⟩ := line2D_mem_param hp
  obtain ⟨qx, qy⟩ := line2D_mem_param hq
  have hxmem : ℓ.Mem x := by
    refine ⟨ℓ.param p + t * (ℓ.param q - ℓ.param p), ?_, ?_⟩
    · rw [hxx, px, qx]; ring
    · rw [hxy, py, qy]; ring
  have hxpar : ℓ.param x = ℓ.param p + t * (ℓ.param q - ℓ.param p) := by
    have hdir := line2D_dir_sq_pos ℓ
    dsimp only [Line2D.param]
    rw [hxx, hxy, px, py, qx, qy]
    have hnz : ℓ.dir.1 ^ 2 + ℓ.dir.2 ^ 2 ≠ 0 := ne_of_gt hdir
    field_simp
    ring
  have hne_par : ℓ.param p ≠ ℓ.param q := fun h => hpq (line2D_param_inj hp hq h)
  refine ⟨hxmem, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne_par with h | h
    · rw [min_eq_left (le_of_lt h), hxpar]; nlinarith
    · rw [min_eq_right (le_of_lt h), hxpar]; nlinarith
  · rcases lt_or_gt_of_ne hne_par with h | h
    · rw [max_eq_right (le_of_lt h), hxpar]; nlinarith
    · rw [max_eq_left (le_of_lt h), hxpar]; nlinarith

section
open Classical

/-- Incidence count is bounded by `|E(G)| + |L|` when lines in `L` are pairwise distinct
as point sets. -/
private lemma incidences_le_edges_add_lines (P : Finset (ℝ × ℝ)) (L : Finset Line2D)
    (hL : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → ∃ p : ℝ × ℝ, ¬ (ℓ₁.Mem p ↔ ℓ₂.Mem p)) :
    incidences P L ≤ (incidenceGraph P L).edgeFinset.card + L.card := by
  classical
  let G := incidenceGraph P L
  let P_line (ℓ : Line2D) : Finset (ℝ × ℝ) := P.filter (fun p => ℓ.Mem p)
  have hinc_eq : incidences P L = ∑ ℓ ∈ L, (P_line ℓ).card := by
    dsimp only [incidences, P_line]
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.card_filter]
  have hex_edges : ∀ ℓ ∈ L, ∃ E_ℓ : Finset (Sym2 P),
      E_ℓ.card = (P_line ℓ).card - 1 ∧
      E_ℓ ⊆ G.edgeFinset ∧
      ∀ e ∈ E_ℓ, ∃ u v : P, e = s(u, v) ∧ ℓ.Mem u.1 ∧ ℓ.Mem v.1 := by
    intro ℓ hℓ
    by_cases hne : (P_line ℓ).card ≤ 1
    · refine ⟨∅, by simp; omega, Finset.empty_subset _, by simp⟩
    push Not at hne
    let S : Finset ℝ := (P_line ℓ).image ℓ.param
    have hS_card : S.card = (P_line ℓ).card := by
      refine Finset.card_image_of_injOn ?_
      intro p hp q hq heq
      exact line2D_param_inj (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 heq
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℝ := S.max' hS_ne
    have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
    let S' : Finset ℝ := S.erase m
    have hS'_card : S'.card = (P_line ℓ).card - 1 := by
      rw [Finset.card_erase_of_mem hm_mem, hS_card]
    have hsucc : ∀ t ∈ S', ∃ u v : P,
        ℓ.Mem u.1 ∧ ℓ.Mem v.1 ∧ ℓ.param u.1 = t ∧ ℓ.param u.1 < ℓ.param v.1 ∧
        ConsecutiveOn P ℓ u.1 v.1 := by
      intro t ht
      have ht_ne : t ≠ m := (Finset.mem_erase.mp ht).1
      have ht_mem : t ∈ S := (Finset.mem_erase.mp ht).2
      have hT_ne : (S.filter (fun y => t < y)).Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨hm_mem, lt_of_le_of_ne (Finset.le_max' S t ht_mem) ht_ne⟩⟩
      let y : ℝ := (S.filter (fun z => t < z)).min' hT_ne
      have hy_filt : y ∈ S.filter (fun z => t < z) := Finset.min'_mem _ hT_ne
      have hy_mem : y ∈ S := (Finset.mem_filter.mp hy_filt).1
      have hty : t < y := (Finset.mem_filter.mp hy_filt).2
      obtain ⟨p, hp_mem, hpt⟩ := Finset.mem_image.mp ht_mem
      obtain ⟨q, hq_mem, hqy⟩ := Finset.mem_image.mp hy_mem
      have hpP : p ∈ P := (Finset.mem_filter.mp hp_mem).1
      have hpm : ℓ.Mem p := (Finset.mem_filter.mp hp_mem).2
      have hqP : q ∈ P := (Finset.mem_filter.mp hq_mem).1
      have hqm : ℓ.Mem q := (Finset.mem_filter.mp hq_mem).2
      have hpq : p ≠ q := fun h => by rw [h, hqy] at hpt; linarith
      refine ⟨⟨p, hpP⟩, ⟨q, hqP⟩, hpm, hqm, hpt, by rw [hpt, hqy]; exact hty, hpm, hqm, hpq, ?_⟩
      intro r hrP hrm ⟨h1, h2⟩
      rw [hpt, hqy, min_eq_left (le_of_lt hty)] at h1
      rw [hpt, hqy, max_eq_right (le_of_lt hty)] at h2
      have hrS : ℓ.param r ∈ S := Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hrP, hrm⟩, rfl⟩
      have hrT : ℓ.param r ∈ S.filter (fun z => t < z) := Finset.mem_filter.mpr ⟨hrS, h1⟩
      have hle := Finset.min'_le _ _ hrT
      linarith
    choose u_fn v_fn hu_mem hv_mem hu_par huv_lt hcon using hsucc
    let f : ∀ t : ℝ, t ∈ S' → Sym2 P := fun t ht => s(u_fn t ht, v_fn t ht)
    let E_ℓ : Finset (Sym2 P) := S'.attach.image (fun t => f t.1 t.2)
    refine ⟨E_ℓ, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, Finset.card_attach, hS'_card]
      rintro ⟨t₁, ht₁⟩ _ ⟨t₂, ht₂⟩ _ heq
      dsimp only [f] at heq
      have hlt₁ : ℓ.param (u_fn t₁ ht₁).1 < ℓ.param (v_fn t₁ ht₁).1 := huv_lt t₁ ht₁
      have hlt₂ : ℓ.param (u_fn t₂ ht₂).1 < ℓ.param (v_fn t₂ ht₂).1 := huv_lt t₂ ht₂
      have hmin : min (ℓ.param (u_fn t₁ ht₁).1) (ℓ.param (v_fn t₁ ht₁).1) =
          min (ℓ.param (u_fn t₂ ht₂).1) (ℓ.param (v_fn t₂ ht₂).1) := by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, min_comm]
      rw [min_eq_left (le_of_lt hlt₁), min_eq_left (le_of_lt hlt₂), hu_par, hu_par] at hmin
      exact Subtype.ext hmin
    · intro e he
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp he
      rw [SimpleGraph.mem_edgeFinset]
      exact ⟨ℓ, hℓ, hcon t ht⟩
    · intro e he
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨u_fn t ht, v_fn t ht, rfl, hu_mem t ht, hv_mem t ht⟩
  choose E_fn hE_card hE_sub hE_mem using hex_edges
  let E_tot : Line2D → Finset (Sym2 P) := fun ℓ => if h : ℓ ∈ L then E_fn ℓ h else ∅
  have hdisj : (L : Set Line2D).PairwiseDisjoint E_tot := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have h1 : ℓ₁ ∈ L := hℓ₁
    have h2 : ℓ₂ ∈ L := hℓ₂
    simp only [E_tot, h1, h2, ↓reduceDIte] at he₁ he₂
    obtain ⟨u₁, v₁, he_eq, hu₁, hv₁⟩ := hE_mem ℓ₁ hℓ₁ e he₁
    obtain ⟨u₂, v₂, heq, hu₂, hv₂⟩ := hE_mem ℓ₂ hℓ₂ e he₂
    have huv_ne : u₁.1 ≠ v₁.1 := by
      have hed := hE_sub ℓ₁ hℓ₁ he₁
      rw [SimpleGraph.mem_edgeFinset] at hed
      rw [he_eq, SimpleGraph.mem_edgeSet] at hed
      exact fun h => G.ne_of_adj hed (Subtype.ext h)
    have h12 : (ℓ₁.Mem u₁.1 ∧ ℓ₁.Mem v₁.1) ∧ (ℓ₂.Mem u₁.1 ∧ ℓ₂.Mem v₁.1) := by
      have heq' : s(u₁, v₁) = s(u₂, v₂) := he_eq.symm.trans heq
      rcases Sym2.eq_iff.mp heq' with ⟨h1u, h1v⟩ | ⟨h1u, h1v⟩
      · exact ⟨⟨hu₁, hv₁⟩, ⟨h1u ▸ hu₂, h1v ▸ hv₂⟩⟩
      · exact ⟨⟨hu₁, hv₁⟩, ⟨h1u ▸ hv₂, h1v ▸ hu₂⟩⟩
    obtain ⟨p, hp⟩ := hL ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    exact hp (line2D_eq_of_two_mem huv_ne h12.1.1 h12.1.2 h12.2.1 h12.2.2 p)
  have hsum_le : ∑ ℓ ∈ L, (E_tot ℓ).card ≤ G.edgeFinset.card := by
    rw [← Finset.card_biUnion (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne => hdisj hℓ₁ hℓ₂ hne)]
    refine Finset.card_le_card (Finset.biUnion_subset.mpr fun ℓ hℓ => ?_)
    dsimp only [E_tot]; simp only [hℓ, ↓reduceDIte]; exact hE_sub ℓ hℓ
  have hcard_sum : ∑ ℓ ∈ L, (P_line ℓ).card ≤ (∑ ℓ ∈ L, ((P_line ℓ).card - 1)) + L.card := by
    have hle : ∀ ℓ ∈ L, (P_line ℓ).card ≤ ((P_line ℓ).card - 1) + 1 := fun ℓ _ => by omega
    calc ∑ ℓ ∈ L, (P_line ℓ).card
        ≤ ∑ ℓ ∈ L, (((P_line ℓ).card - 1) + 1) := Finset.sum_le_sum hle
      _ = (∑ ℓ ∈ L, ((P_line ℓ).card - 1)) + L.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hE_sum : ∑ ℓ ∈ L, (E_tot ℓ).card = ∑ ℓ ∈ L, ((P_line ℓ).card - 1) := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    dsimp only [E_tot]; simp only [hℓ, ↓reduceDIte]; exact hE_card ℓ hℓ
  rw [hinc_eq]
  change ∑ ℓ ∈ L, (P_line ℓ).card ≤ G.edgeFinset.card + L.card
  omega

/-- Each pair of distinct lines in `L` contributes at most one crossing in `crossings P L`,
so `(crossings P L).card ≤ L.card ^ 2 / 2`. -/
private lemma crossings_card_le (P : Finset (ℝ × ℝ)) (L : Finset Line2D)
    (hL : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → ∃ p : ℝ × ℝ, ¬ (ℓ₁.Mem p ↔ ℓ₂.Mem p)) :
    ((crossings P L).card : ℝ) ≤ (L.card : ℝ) ^ 2 / 2 := by
  classical
  let G := incidenceGraph P L
  have hline_of_edge : ∀ e ∈ G.edgeFinset, ∃ ℓ ∈ L, ∃ u v : P,
      e = s(u, v) ∧ ConsecutiveOn P ℓ u.1 v.1 := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨ℓ, hℓ, hcon⟩ := he
      exact ⟨ℓ, hℓ, u, v, rfl, hcon⟩
  choose ℓ_of hℓ_of hu_of hv_of he_of hcon_of using hline_of_edge
  have hcross_prop : ∀ c ∈ crossings P L, ∃ e₁ ∈ G.edgeFinset, ∃ e₂ ∈ G.edgeFinset,
      c = s(e₁, e₂) ∧ SegCross e₁ e₂ := by
    intro c hc
    dsimp only [crossings] at hc
    obtain ⟨⟨e₁, e₂⟩, hfilt, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_filter, Finset.mem_product] at hfilt
    exact ⟨e₁, hfilt.1.1, e₂, hfilt.1.2, rfl, hfilt.2⟩
  choose e₁_fn he₁_fn e₂_fn he₂_fn hc_eq hseg_fn using hcross_prop
  have hsame_line_disj : ∀ (ℓ : Line2D) (e₁ e₂ : Sym2 P)
      (u₁ v₁ u₂ v₂ : P) (x : ℝ × ℝ),
      e₁ = s(u₁, v₁) → e₂ = s(u₂, v₂) →
      ConsecutiveOn P ℓ u₁.1 v₁.1 → ConsecutiveOn P ℓ u₂.1 v₂.1 →
      OpenSegMem u₁.1 v₁.1 x → OpenSegMem u₂.1 v₂.1 x → e₁ = e₂ := by
    intro ℓ e₁ e₂ u₁ v₁ u₂ v₂ x he₁ he₂ hc₁ hc₂ hx₁ hx₂
    obtain ⟨h1u, h1v, h1ne, h1con⟩ := hc₁
    obtain ⟨h2u, h2v, h2ne, h2con⟩ := hc₂
    obtain ⟨_, hx1_lo, hx1_hi⟩ := openSegMem_on_line h1u h1v h1ne hx₁
    obtain ⟨_, hx2_lo, hx2_hi⟩ := openSegMem_on_line h2u h2v h2ne hx₂
    let a₁ := min (ℓ.param u₁.1) (ℓ.param v₁.1)
    let b₁ := max (ℓ.param u₁.1) (ℓ.param v₁.1)
    let a₂ := min (ℓ.param u₂.1) (ℓ.param v₂.1)
    let b₂ := max (ℓ.param u₂.1) (ℓ.param v₂.1)
    have ha12 : a₁ = a₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : ∃ r ∈ P, ℓ.Mem r ∧ ℓ.param r = a₂ := by
          rcases le_total (ℓ.param u₂.1) (ℓ.param v₂.1) with hle | hle
          · exact ⟨u₂.1, u₂.2, h2u, (min_eq_left hle).symm⟩
          · exact ⟨v₂.1, v₂.2, h2v, (min_eq_right hle).symm⟩
        obtain ⟨r, hrP, hrm, hreq⟩ := this
        exact h1con r hrP hrm ⟨by linarith, by linarith⟩
      · have : ∃ r ∈ P, ℓ.Mem r ∧ ℓ.param r = a₁ := by
          rcases le_total (ℓ.param u₁.1) (ℓ.param v₁.1) with hle | hle
          · exact ⟨u₁.1, u₁.2, h1u, (min_eq_left hle).symm⟩
          · exact ⟨v₁.1, v₁.2, h1v, (min_eq_right hle).symm⟩
        obtain ⟨r, hrP, hrm, hreq⟩ := this
        exact h2con r hrP hrm ⟨by linarith, by linarith⟩
    have hb12 : b₁ = b₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : ∃ r ∈ P, ℓ.Mem r ∧ ℓ.param r = b₁ := by
          rcases le_total (ℓ.param u₁.1) (ℓ.param v₁.1) with hle | hle
          · exact ⟨v₁.1, v₁.2, h1v, (max_eq_right hle).symm⟩
          · exact ⟨u₁.1, u₁.2, h1u, (max_eq_left hle).symm⟩
        obtain ⟨r, hrP, hrm, hreq⟩ := this
        exact h2con r hrP hrm ⟨by linarith, by linarith⟩
      · have : ∃ r ∈ P, ℓ.Mem r ∧ ℓ.param r = b₂ := by
          rcases le_total (ℓ.param u₂.1) (ℓ.param v₂.1) with hle | hle
          · exact ⟨v₂.1, v₂.2, h2v, (max_eq_right hle).symm⟩
          · exact ⟨u₂.1, u₂.2, h2u, (max_eq_left hle).symm⟩
        obtain ⟨r, hrP, hrm, hreq⟩ := this
        exact h1con r hrP hrm ⟨by linarith, by linarith⟩
    have hmem1 : ∀ p ∈ ({u₁, v₁} : Finset P), p = u₂ ∨ p = v₂ := by
      intro p hp
      have hp_mem_ℓ : ℓ.Mem p.1 := by
        rcases Finset.mem_insert.mp hp with hp_eq | hp_eq
        · rw [hp_eq]; exact h1u
        · rw [Finset.mem_singleton] at hp_eq; rw [hp_eq]; exact h1v
      have hp_par : ℓ.param p.1 = a₁ ∨ ℓ.param p.1 = b₁ := by
        rcases Finset.mem_insert.mp hp with hp_eq | hp_eq
        · rw [hp_eq]
          rcases le_total (ℓ.param u₁.1) (ℓ.param v₁.1) with hle | hle
          · left; exact (min_eq_left hle).symm
          · right; exact (max_eq_left hle).symm
        · rw [Finset.mem_singleton] at hp_eq; rw [hp_eq]
          rcases le_total (ℓ.param u₁.1) (ℓ.param v₁.1) with hle | hle
          · right; exact (max_eq_right hle).symm
          · left; exact (min_eq_right hle).symm
      rcases hp_par with hpa | hpb
      · rw [ha12] at hpa
        change ℓ.param p.1 = min (ℓ.param u₂.1) (ℓ.param v₂.1) at hpa
        rcases le_total (ℓ.param u₂.1) (ℓ.param v₂.1) with hle | hle
        · rw [min_eq_left hle] at hpa
          left; exact Subtype.ext (line2D_param_inj hp_mem_ℓ h2u hpa)
        · rw [min_eq_right hle] at hpa
          right; exact Subtype.ext (line2D_param_inj hp_mem_ℓ h2v hpa)
      · rw [hb12] at hpb
        change ℓ.param p.1 = max (ℓ.param u₂.1) (ℓ.param v₂.1) at hpb
        rcases le_total (ℓ.param u₂.1) (ℓ.param v₂.1) with hle | hle
        · rw [max_eq_right hle] at hpb
          right; exact Subtype.ext (line2D_param_inj hp_mem_ℓ h2v hpb)
        · rw [max_eq_left hle] at hpb
          left; exact Subtype.ext (line2D_param_inj hp_mem_ℓ h2u hpb)
    have hu1_in := hmem1 u₁ (Finset.mem_insert_self _ _)
    have hv1_in := hmem1 v₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have huv1 : u₁ ≠ v₁ := fun h => h1ne (congrArg Subtype.val h)
    rw [he₁, he₂, Sym2.eq_iff]
    rcases hu1_in with rfl | rfl <;> rcases hv1_in with h | h
    · exact absurd h.symm huv1
    · left; exact ⟨rfl, h⟩
    · right; exact ⟨rfl, h⟩
    · exact absurd h.symm huv1
  let pairLines : ∀ c ∈ crossings P L, Sym2 Line2D := fun c hc =>
    s(ℓ_of (e₁_fn c hc) (he₁_fn c hc), ℓ_of (e₂_fn c hc) (he₂_fn c hc))
  have hpair_mem : ∀ c hc, pairLines c hc ∈ L.offDiag.image (fun p : Line2D × Line2D => s(p.1, p.2)) := by
    intro c hc
    refine Finset.mem_image.mpr ⟨(ℓ_of _ (he₁_fn c hc), ℓ_of _ (he₂_fn c hc)), ?_, rfl⟩
    rw [Finset.mem_offDiag]
    refine ⟨hℓ_of _ (he₁_fn c hc), hℓ_of _ (he₂_fn c hc), ?_⟩
    intro hℓ_eq
    obtain ⟨u₁, v₁, u₂, v₂, he₁, he₂, hcard4, x, hx₁, hx₂⟩ := hseg_fn c hc
    have hc₁ := hcon_of _ (he₁_fn c hc)
    have hc₂ := hcon_of _ (he₂_fn c hc)
    dsimp only at hℓ_eq
    rw [hℓ_eq] at hc₁
    have hcon₁ : ConsecutiveOn P (ℓ_of (e₂_fn c hc) (he₂_fn c hc)) u₁.1 v₁.1 := by
      have heq'' : s(u₁, v₁) = s(hu_of (e₁_fn c hc) (he₁_fn c hc), hv_of (e₁_fn c hc) (he₁_fn c hc)) :=
        he₁.symm.trans (he_of (e₁_fn c hc) (he₁_fn c hc))
      rw [Sym2.eq_iff] at heq''
      rcases heq'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc₁
      · exact ⟨hc₁.2.1, hc₁.1, hc₁.2.2.1.symm, fun r hr hrm => by
          simpa only [min_comm, max_comm] using hc₁.2.2.2 r hr hrm⟩
    have hcon₂ : ConsecutiveOn P (ℓ_of (e₂_fn c hc) (he₂_fn c hc)) u₂.1 v₂.1 := by
      have heq'' : s(u₂, v₂) = s(hu_of (e₂_fn c hc) (he₂_fn c hc), hv_of (e₂_fn c hc) (he₂_fn c hc)) :=
        he₂.symm.trans (he_of (e₂_fn c hc) (he₂_fn c hc))
      rw [Sym2.eq_iff] at heq''
      rcases heq'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc₂
      · exact ⟨hc₂.2.1, hc₂.1, hc₂.2.2.1.symm, fun r hr hrm => by
          simpa only [min_comm, max_comm] using hc₂.2.2.2 r hr hrm⟩
    have he_eq := hsame_line_disj _ _ _ u₁ v₁ u₂ v₂ x he₁ he₂ hcon₁ hcon₂ hx₁ hx₂
    rw [he₁, he₂, Sym2.eq_iff] at he_eq
    rcases he_eq with ⟨h1u, h1v⟩ | ⟨h1u, h1v⟩
    · rw [h1u, h1v] at hcard4
      have hle : ({u₂, v₂, u₂, v₂} : Finset P).card ≤ 2 := by
        calc ({u₂, v₂, u₂, v₂} : Finset P).card
            = ({u₂, v₂} : Finset P).card := by congr 1; ext x; simp
          _ ≤ 2 := Finset.card_le_two
      omega
    · rw [h1u, h1v] at hcard4
      have hle : ({v₂, u₂, u₂, v₂} : Finset P).card ≤ 2 := by
        calc ({v₂, u₂, u₂, v₂} : Finset P).card
            = ({u₂, v₂} : Finset P).card := by congr 1; ext x; simp
          _ ≤ 2 := Finset.card_le_two
      omega
  have hpair_inj : ∀ c₁ hc₁ c₂ hc₂, pairLines c₁ hc₁ = pairLines c₂ hc₂ → c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨u₁, v₁, u₂, v₂, he₁, he₂, hcard4_1, x₁, hx₁₁, hx₁₂⟩ := hseg_fn c₁ hc₁
    obtain ⟨u₁', v₁', u₂', v₂', he₁', he₂', hcard4_2, x₂, hx₂₁, hx₂₂⟩ := hseg_fn c₂ hc₂
    let ℓ₁ := ℓ_of (e₁_fn c₁ hc₁) (he₁_fn c₁ hc₁)
    let ℓ₂ := ℓ_of (e₂_fn c₁ hc₁) (he₂_fn c₁ hc₁)
    let ℓ₁' := ℓ_of (e₁_fn c₂ hc₂) (he₁_fn c₂ hc₂)
    let ℓ₂' := ℓ_of (e₂_fn c₂ hc₂) (he₂_fn c₂ hc₂)
    have hℓ_ne : ℓ₁ ≠ ℓ₂ := by
      have hm := hpair_mem c₁ hc₁
      obtain ⟨⟨a, b⟩, hab, hab_eq⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_offDiag] at hab
      intro h
      have h' : ℓ_of (e₁_fn c₁ hc₁) (he₁_fn c₁ hc₁) = ℓ_of (e₂_fn c₁ hc₁) (he₂_fn c₁ hc₁) := h
      dsimp only [pairLines] at hab_eq
      rw [h'] at hab_eq
      rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab.2.2 rfl
    have hcon_of_edge : ∀ (e : Sym2 P) (he : e ∈ G.edgeFinset) (u v : P),
        e = s(u, v) → ConsecutiveOn P (ℓ_of e he) u.1 v.1 := by
      intro e he u v heuv
      have heq'' : s(u, v) = s(hu_of e he, hv_of e he) := heuv.symm.trans (he_of e he)
      rw [Sym2.eq_iff] at heq''
      have hc := hcon_of e he
      rcases heq'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc
      · exact ⟨hc.2.1, hc.1, hc.2.2.1.symm, fun r hr hrm => by
          simpa only [min_comm, max_comm] using hc.2.2.2 r hr hrm⟩
    have hc11 := hcon_of_edge _ (he₁_fn c₁ hc₁) u₁ v₁ he₁
    have hc12 := hcon_of_edge _ (he₂_fn c₁ hc₁) u₂ v₂ he₂
    have hc21 := hcon_of_edge _ (he₁_fn c₂ hc₂) u₁' v₁' he₁'
    have hc22 := hcon_of_edge _ (he₂_fn c₂ hc₂) u₂' v₂' he₂'
    have hx₁_mem1 : ℓ₁.Mem x₁ := (openSegMem_on_line hc11.1 hc11.2.1 hc11.2.2.1 hx₁₁).1
    have hx₁_mem2 : ℓ₂.Mem x₁ := (openSegMem_on_line hc12.1 hc12.2.1 hc12.2.2.1 hx₁₂).1
    have hx₂_mem1' : ℓ₁'.Mem x₂ := (openSegMem_on_line hc21.1 hc21.2.1 hc21.2.2.1 hx₂₁).1
    have hx₂_mem2' : ℓ₂'.Mem x₂ := (openSegMem_on_line hc22.1 hc22.2.1 hc22.2.2.1 hx₂₂).1
    have hx₂_mem1 : ℓ₁.Mem x₂ := by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · change ℓ₁ = ℓ₁' at h1; rw [h1]; exact hx₂_mem1'
      · change ℓ₁ = ℓ₂' at h1; rw [h1]; exact hx₂_mem2'
    have hx₂_mem2 : ℓ₂.Mem x₂ := by
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · change ℓ₂ = ℓ₂' at h2; rw [h2]; exact hx₂_mem2'
      · change ℓ₂ = ℓ₁' at h2; rw [h2]; exact hx₂_mem1'
    have hx_eq : x₁ = x₂ := by
      by_contra hne
      obtain ⟨p, hp⟩ := hL ℓ₁ (hℓ_of _ (he₁_fn c₁ hc₁)) ℓ₂ (hℓ_of _ (he₂_fn c₁ hc₁)) hℓ_ne
      exact hp (line2D_eq_of_two_mem hne hx₁_mem1 hx₂_mem1 hx₁_mem2 hx₂_mem2 p)
    subst hx_eq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · change ℓ₁ = ℓ₁' at h1; change ℓ₂ = ℓ₂' at h2
      have hc21' : ConsecutiveOn P ℓ₁ u₁'.1 v₁'.1 := h1 ▸ hc21
      have hc22' : ConsecutiveOn P ℓ₂ u₂'.1 v₂'.1 := h2 ▸ hc22
      have he1_eq := hsame_line_disj ℓ₁ _ _ u₁ v₁ u₁' v₁' x₁ he₁ he₁' hc11 hc21' hx₁₁ hx₂₁
      have he2_eq := hsame_line_disj ℓ₂ _ _ u₂ v₂ u₂' v₂' x₁ he₂ he₂' hc12 hc22' hx₁₂ hx₂₂
      rw [hc_eq c₁ hc₁, hc_eq c₂ hc₂, he1_eq, he2_eq]
    · change ℓ₁ = ℓ₂' at h1; change ℓ₂ = ℓ₁' at h2
      have hc21' : ConsecutiveOn P ℓ₂ u₁'.1 v₁'.1 := h2 ▸ hc21
      have hc22' : ConsecutiveOn P ℓ₁ u₂'.1 v₂'.1 := h1 ▸ hc22
      have he1_eq := hsame_line_disj ℓ₁ _ _ u₁ v₁ u₂' v₂' x₁ he₁ he₂' hc11 hc22' hx₁₁ hx₂₂
      have he2_eq := hsame_line_disj ℓ₂ _ _ u₂ v₂ u₁' v₁' x₁ he₂ he₁' hc12 hc21' hx₁₂ hx₂₁
      rw [hc_eq c₁ hc₁, hc_eq c₂ hc₂, he1_eq, he2_eq, Sym2.eq_swap]
  have hcard_cross : (crossings P L).card ≤
      (L.offDiag.image (fun p : Line2D × Line2D => s(p.1, p.2))).card := by
    rw [← Finset.card_attach (s := crossings P L)]
    refine Finset.card_le_card_of_injOn (fun c => pairLines c.1 c.2)
      (fun c _ => hpair_mem c.1 c.2) (fun c₁ _ c₂ _ heq => Subtype.ext (hpair_inj c₁.1 c₁.2 c₂.1 c₂.2 heq))
  have hcard_img : (L.offDiag.image (fun p : Line2D × Line2D => s(p.1, p.2))).card * 2 ≤
      L.offDiag.card := by
    let img := L.offDiag.image (fun p : Line2D × Line2D => s(p.1, p.2))
    have hfib : L.offDiag.card = ∑ s ∈ img, (L.offDiag.filter (fun p => s(p.1, p.2) = s)).card :=
      Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    have hge2 : ∀ s ∈ img, 2 ≤ (L.offDiag.filter (fun p => s(p.1, p.2) = s)).card := by
      intro s hs
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
      have hab_ne : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
      have hba : (b, a) ∈ L.offDiag := by
        rw [Finset.mem_offDiag] at hab ⊢
        exact ⟨hab.2.1, hab.1, hab.2.2.symm⟩
      have hsub : ({(a, b), (b, a)} : Finset (Line2D × Line2D)) ⊆
          L.offDiag.filter (fun p => s(p.1, p.2) = s(a, b)) := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact Finset.mem_filter.mpr ⟨hab, rfl⟩
        · rw [Finset.mem_singleton] at hp; subst hp
          exact Finset.mem_filter.mpr ⟨hba, Sym2.eq_swap⟩
      have h2 : ({(a, b), (b, a)} : Finset (Line2D × Line2D)).card = 2 :=
        Finset.card_pair (fun h => hab_ne (congrArg Prod.fst h))
      exact le_trans h2.symm.le (Finset.card_le_card hsub)
    calc img.card * 2 = ∑ _s ∈ img, 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ img, (L.offDiag.filter (fun p => s(p.1, p.2) = s)).card := Finset.sum_le_sum hge2
      _ = L.offDiag.card := hfib.symm
  have hoff_le : L.offDiag.card ≤ L.card ^ 2 := by
    rw [Finset.offDiag_card, sq]
    exact Nat.sub_le _ _
  have hnat : (crossings P L).card * 2 ≤ L.card ^ 2 := by
    have h1 : (crossings P L).card * 2 ≤
        (L.offDiag.image (fun p : Line2D × Line2D => s(p.1, p.2))).card * 2 :=
      Nat.mul_le_mul_right 2 hcard_cross
    omega
  have hreal : ((crossings P L).card : ℝ) * 2 ≤ (L.card : ℝ) ^ 2 := by exact_mod_cast hnat
  linarith

/-- **Szemerédi-Trotter theorem**: for any finite set of points `P` and finite set of
distinct lines `L` in `ℝ²`, if the straight-line incidence graph `incidenceGraph P L` and
its crossings `crossings P L` satisfy Euler's planar bound on every induced subgraph `S`,
then `incidences P L ≤ 4 (|P| |L|)^(2/3) + 4 |P| + |L|`. -/
public theorem szemeredi_trotter (P : Finset (ℝ × ℝ)) (L : Finset Line2D)
    (hL : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → ∃ p : ℝ × ℝ, ¬ (ℓ₁.Mem p ↔ ℓ₂.Mem p))
    (heuler : ∀ [DecidableRel (incidenceGraph P L).Adj], ∀ S : Finset P,
      (((incidenceGraph P L).edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card : ℝ) ≤
        3 * S.card + ((crossings P L).filter (fun c => ∀ e ∈ c, ∀ u ∈ e, u ∈ S)).card) :
    (incidences P L : ℝ) ≤ 4 * ((P.card : ℝ) * L.card) ^ ((2 : ℝ) / 3) + 4 * P.card + L.card := by
  classical
  let G := incidenceGraph P L
  let C := crossings P L
  have hI_le : incidences P L ≤ G.edgeFinset.card + L.card :=
    incidences_le_edges_add_lines P L hL
  have hcr_le : (C.card : ℝ) ≤ (L.card : ℝ) ^ 2 / 2 :=
    crossings_card_le P L hL
  have hC_mem : ∀ c ∈ C, ∀ e ∈ c, e ∈ G.edgeFinset := by
    intro c hc e he
    dsimp only [C, crossings] at hc
    obtain ⟨⟨e₁, e₂⟩, hfilt, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_filter, Finset.mem_product] at hfilt
    rcases Sym2.mem_iff.mp he with rfl | rfl
    · exact hfilt.1.1
    · exact hfilt.1.2
  have hC_disj : ∀ c ∈ C, ∀ e₁ e₂, c = s(e₁, e₂) →
      ∃ u₁ v₁ u₂ v₂ : P, e₁ = s(u₁, v₁) ∧ e₂ = s(u₂, v₂) ∧
        ({u₁, v₁, u₂, v₂} : Finset P).card = 4 := by
    intro c hc e₁ e₂ hceq
    dsimp only [C, crossings] at hc
    obtain ⟨⟨a₁, a₂⟩, hfilt, hce⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_filter, Finset.mem_product] at hfilt
    obtain ⟨u₁, v₁, u₂, v₂, ha₁, ha₂, hcard4, _⟩ := hfilt.2
    rw [hceq, Sym2.eq_iff] at hce
    rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨u₁, v₁, u₂, v₂, ha₁, ha₂, hcard4⟩
    · refine ⟨u₂, v₂, u₁, v₁, ha₂, ha₁, ?_⟩
      convert hcard4 using 2
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hcni : 4 * P.card ≤ G.edgeFinset.card →
      (G.edgeFinset.card : ℝ) ^ 3 / (64 * (P.card : ℝ) ^ 2) ≤ C.card := by
    intro h4v
    by_cases hP0 : P.card = 0
    · have hne_e : G.edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e _
        induction e using Sym2.ind with
        | _ u _ =>
          have : 0 < P.card := Finset.card_pos.mpr ⟨u.1, u.2⟩
          omega
      rw [hne_e]; simp
    have hne : 0 < Fintype.card P := by rw [Fintype.card_coe]; omega
    have h4v' : 4 * Fintype.card P ≤ G.edgeFinset.card := by rw [Fintype.card_coe]; exact h4v
    have hres := crossing_number_ineq G C hC_mem hC_disj heuler hne h4v'
    rwa [Fintype.card_coe] at hres
  have hP0 : P.card = 0 → incidences P L = 0 := by
    intro hP
    rw [Finset.card_eq_zero] at hP
    simp [incidences, hP]
  exact szemeredi_trotter_from_crossing P.card L.card (incidences P L) G.edgeFinset.card C.card
    hI_le hcr_le hcni hP0

end

end SzemerediTrotter
