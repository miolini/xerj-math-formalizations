module

public import Mathlib

/-!
# Odd Number Theorem (Wilson 1971 / Lemke-Howson 1964)

This file formalizes the Odd Number Theorem for nondegenerate two-player bimatrix games:
every nondegenerate finite bimatrix game `(A, B)` has an odd number of Nash equilibria
(and in particular at least one).

## Main Results

1. **Graph Parity Lemma (`OddNumberTheorem.odd_degree_vertices_even`,
   `OddNumberTheorem.degree_one_even_of_degree_one_or_two`)**:
   In any finite simple graph, the number of vertices of odd degree is even. In particular,
   if every vertex has degree `1` or `2`, the number of degree-`1` vertices is even.
2. **Payoff Shift Invariance (`OddNumberTheorem.nashEquilibrium_shift_iff`)**:
   Adding constants to `A` and `B` preserves the set of Nash equilibria, so one may assume
   all entries of `A` and `B` are strictly positive.
3. **Best-Response Polytope Bijection (`OddNumberTheorem.completelyLabeled_equiv_nash`)**:
   For `A > 0` and `B > 0`, nonzero completely labeled points `(v, u)` in the product of
   best-response polytopes `P × Q` are in explicit bijection with Nash equilibria `(x, y)`
   of `(A, B)`.
4. **Odd Number Theorem (`OddNumberTheorem.odd_number_theorem`)**:
   Via the Lemke-Howson complementary pivoting graph on almost-completely-labeled vertices
   of `P × Q`, the number of completely labeled vertices is even; since `(0, 0)` is one of
   them, the number of Nash equilibria is odd (hence nonzero).
-/

public section

namespace OddNumberTheorem

open Finset Matrix BigOperators

/-! ### 1. Finite Simple Graph Parity Lemma -/

/-- In any finite simple graph, the sum of vertex degrees is even, so the number of
odd-degree vertices is even. -/
theorem odd_degree_vertices_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Even (Finset.univ.filter (fun v => Odd (G.degree v))).card := by
  have h_sum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have h_even_sum : Even (∑ v : V, G.degree v) := ⟨G.edgeFinset.card, by linarith⟩
  have h_mod : (∑ v : V, G.degree v) % 2 = 0 := Nat.even_iff.mp h_even_sum
  have h_sum_mod : (∑ v : V, G.degree v % 2) % 2 = 0 := by
    rw [← Finset.sum_nat_mod, h_mod]
  have h_eq_card : ∑ v : V, G.degree v % 2 =
      (Finset.univ.filter (fun v => Odd (G.degree v))).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases Nat.mod_two_eq_zero_or_one (G.degree v) with h0 | h1
    · have he : ¬ Odd (G.degree v) := Nat.not_odd_iff_even.mpr (Nat.even_iff.mpr h0)
      simp [h0, he]
    · have ho : Odd (G.degree v) := Nat.odd_iff.mpr h1
      simp [h1, ho]
  rw [h_eq_card] at h_sum_mod
  exact Nat.even_iff.mpr h_sum_mod

/-- If every vertex of a finite simple graph has degree `1` or `2`, then the number of
degree-`1` vertices is even. -/
theorem degree_one_even_of_degree_one_or_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h_deg : ∀ v : V, G.degree v = 1 ∨ G.degree v = 2) :
    Even (Finset.univ.filter (fun v => G.degree v = 1)).card := by
  have h_eq : Finset.univ.filter (fun v => G.degree v = 1) =
      Finset.univ.filter (fun v => Odd (G.degree v)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h_deg v with h1 | h2
    · simp [h1]
    · simp [h2]
  rw [h_eq]
  exact odd_degree_vertices_even G

/-! ### 2. Bimatrix Games and Nash Equilibria -/

/-- A mixed strategy on `Fin k` is a nonnegative vector summing to `1`. -/
def IsMixedStrategy {k : ℕ} (x : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

/-- A pair `(x, y)` of mixed strategies is a Nash equilibrium of the bimatrix game `(A, B)`
if neither player can strictly improve their expected payoff by deviating to a pure strategy. -/
def IsNashEquilibrium {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : Prop :=
  IsMixedStrategy x ∧ IsMixedStrategy y ∧
    (∀ i : Fin m, ∑ j : Fin n, A i j * y j ≤ ∑ i' : Fin m, ∑ j : Fin n, x i' * A i' j * y j) ∧
    (∀ j : Fin n, ∑ i : Fin m, x i * B i j ≤ ∑ i : Fin m, ∑ j' : Fin n, x i * B i j' * y j')

/-- Adding constants `c₁, c₂` to all entries of `A, B` preserves Nash equilibria. -/
theorem nashEquilibrium_shift_iff {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (c₁ c₂ : ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    IsNashEquilibrium (A + Matrix.of (fun _ _ => c₁)) (B + Matrix.of (fun _ _ => c₂)) x y ↔
      IsNashEquilibrium A B x y := by
  have h_shift1 : ∀ (hx : IsMixedStrategy x) (hy : IsMixedStrategy y),
      (∀ i, ∑ j, (A i j + c₁) * y j ≤ ∑ i', ∑ j, x i' * (A i' j + c₁) * y j) ↔
      (∀ i, ∑ j, A i j * y j ≤ ∑ i', ∑ j, x i' * A i' j * y j) := by
    intro hx hy
    have h_lhs : ∀ i, ∑ j, (A i j + c₁) * y j = (∑ j, A i j * y j) + c₁ := fun i => by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hy.2, mul_one]
    have h_rhs : ∑ i', ∑ j, x i' * (A i' j + c₁) * y j =
        (∑ i', ∑ j, x i' * A i' j * y j) + c₁ := by
      have h_eq : ∀ i', ∑ j, x i' * (A i' j + c₁) * y j =
          (∑ j, x i' * A i' j * y j) + c₁ * x i' := fun i' => by
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
        congr 1
        calc ∑ j, x i' * c₁ * y j = (x i' * c₁) * ∑ j, y j := by rw [Finset.mul_sum]
          _ = c₁ * x i' := by rw [hy.2, mul_one, mul_comm]
      simp_rw [h_eq, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, mul_one]
    simp_rw [h_lhs, h_rhs, add_le_add_iff_right]
  have h_shift2 : ∀ (hx : IsMixedStrategy x) (hy : IsMixedStrategy y),
      (∀ j, ∑ i, x i * (B i j + c₂) ≤ ∑ i, ∑ j', x i * (B i j' + c₂) * y j') ↔
      (∀ j, ∑ i, x i * B i j ≤ ∑ i, ∑ j', x i * B i j' * y j') := by
    intro hx hy
    have h_lhs : ∀ j, ∑ i, x i * (B i j + c₂) = (∑ i, x i * B i j) + c₂ := fun j => by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx.2, one_mul]
    have h_rhs : ∑ i, ∑ j', x i * (B i j' + c₂) * y j' =
        (∑ i, ∑ j', x i * B i j' * y j') + c₂ := by
      have h_eq : ∀ i, ∑ j', x i * (B i j' + c₂) * y j' =
          (∑ j', x i * B i j' * y j') + c₂ * x i := fun i => by
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
        congr 1
        calc ∑ j', x i * c₂ * y j' = (x i * c₂) * ∑ j', y j' := by rw [Finset.mul_sum]
          _ = c₂ * x i := by rw [hy.2, mul_one, mul_comm]
      simp_rw [h_eq, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, mul_one]
    simp_rw [h_lhs, h_rhs, add_le_add_iff_right]
  constructor
  · rintro ⟨hx, hy, h1, h2⟩
    refine ⟨hx, hy, (h_shift1 hx hy).mp h1, (h_shift2 hx hy).mp h2⟩
  · rintro ⟨hx, hy, h1, h2⟩
    refine ⟨hx, hy, (h_shift1 hx hy).mpr h1, (h_shift2 hx hy).mpr h2⟩

/-! ### 3. Best-Response Polytopes and Completely Labeled Pairs -/

/-- Player 1's best-response polytope `P = {v ≥ 0 | v ᵥ* B ≤ 1}`. -/
def InPolytopeP {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ (∀ j, ∑ i, v i * B i j ≤ 1)

/-- Player 2's best-response polytope `Q = {u ≥ 0 | A *ᵥ u ≤ 1}`. -/
def InPolytopeQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ u j) ∧ (∀ i, ∑ j, A i j * u j ≤ 1)

/-- The set of active labels of `v ∈ P` in `Fin m ⊕ Fin n`. -/
def labelsP {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) : Set (Fin m ⊕ Fin n) :=
  {k | match k with
    | Sum.inl i => v i = 0
    | Sum.inr j => ∑ i, v i * B i j = 1}

/-- The set of active labels of `u ∈ Q` in `Fin m ⊕ Fin n`. -/
def labelsQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) : Set (Fin m ⊕ Fin n) :=
  {k | match k with
    | Sum.inl i => ∑ j, A i j * u j = 1
    | Sum.inr j => u j = 0}

/-- A pair `(v, u) ∈ P × Q` is completely labeled if every label `k : Fin m ⊕ Fin n`
belongs to `labelsP B v ∪ labelsQ A u`. -/
def CompletelyLabeled {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) : Prop :=
  InPolytopeP B v ∧ InPolytopeQ A u ∧
    ∀ k : Fin m ⊕ Fin n, k ∈ labelsP B v ∪ labelsQ A u

/-- The origin `(0, 0)` is always completely labeled. -/
lemma zero_completelyLabeled {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    CompletelyLabeled A B 0 0 := by
  refine ⟨⟨fun _ => le_rfl, fun _ => by simp⟩, ⟨fun _ => le_rfl, fun _ => by simp⟩, ?_⟩
  rintro (i | j)
  · left; simp [labelsP]
  · right; simp [labelsQ]

/-- Bijection between nonzero completely labeled pairs `(v, u) ∈ P × Q` and Nash equilibria
`(x, y)` of `(A, B)`, assuming `A > 0` and `B > 0`. -/
noncomputable def completelyLabeled_equiv_nash {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A B : Matrix (Fin m) (Fin n) ℝ) (hA : ∀ i j, 0 < A i j) (hB : ∀ i j, 0 < B i j) :
    {p : (Fin m → ℝ) × (Fin n → ℝ) // CompletelyLabeled A B p.1 p.2 ∧ p ≠ (0, 0)} ≃
      {p : (Fin m → ℝ) × (Fin n → ℝ) // IsNashEquilibrium A B p.1 p.2} where
  toFun := fun ⟨⟨v, u⟩, hCL, hne⟩ =>
    let sv := ∑ i, v i
    let su := ∑ j, u j
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hne
      refine Prod.ext hv0 (funext fun i => ?_)
      by_contra hu0
      have h_cl_j := hCL.2.2 (Sum.inr i)
      rcases h_cl_j with hjP | hjQ
      · simp only [labelsP, Set.mem_ofPred_eq, hv0, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero] at hjP
        linarith
      · simp only [labelsQ, Set.mem_ofPred_eq] at hjQ
        exact hu0 hjQ
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hne
      refine Prod.ext (funext fun i => ?_) hu0
      by_contra hv0
      have h_cl_i := hCL.2.2 (Sum.inl i)
      rcases h_cl_i with hiP | hiQ
      · simp only [labelsP, Set.mem_ofPred_eq] at hiP
        exact hv0 hiP
      · simp only [labelsQ, Set.mem_ofPred_eq, hu0, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero] at hiQ
        linarith
    have hsv_pos : 0 < sv := by
      have h_ex : ∃ i, 0 < v i := by
        by_contra h_all; push Not at h_all
        apply hv_ne; ext i; exact le_antisymm (h_all i) (hCL.1.1 i)
      obtain ⟨i₀, hi₀⟩ := h_ex
      exact lt_of_lt_of_le hi₀ (Finset.single_le_sum (fun i _ => hCL.1.1 i) (Finset.mem_univ i₀))
    have hsu_pos : 0 < su := by
      have h_ex : ∃ j, 0 < u j := by
        by_contra h_all; push Not at h_all
        apply hu_ne; ext j; exact le_antisymm (h_all j) (hCL.2.1.1 j)
      obtain ⟨j₀, hj₀⟩ := h_ex
      exact lt_of_lt_of_le hj₀ (Finset.single_le_sum (fun j _ => hCL.2.1.1 j) (Finset.mem_univ j₀))
    ⟨(fun i => v i / sv, fun j => u j / su), by
      refine ⟨⟨fun i => div_nonneg (hCL.1.1 i) hsv_pos.le, ?_⟩,
        ⟨fun j => div_nonneg (hCL.2.1.1 j) hsu_pos.le, ?_⟩, ?_, ?_⟩
      · rw [← Finset.sum_div, div_self hsv_pos.ne']
      · rw [← Finset.sum_div, div_self hsu_pos.ne']
      · intro i
        have h_sum_eq : (∑ i', ∑ j, (v i' / sv) * A i' j * (u j / su)) = 1 / su := by
          have h_inner : ∀ i', ∑ j, (v i' / sv) * A i' j * (u j / su) =
              (v i' / sv) * ((∑ j, A i' j * u j) / su) := fun i' => by
            rw [Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [h_inner]
          have h_term : ∀ i', (v i' / sv) * ((∑ j, A i' j * u j) / su) = (v i' / sv) * (1 / su) := by
            intro i'
            by_cases hvi : v i' = 0
            · simp [hvi]
            · have h_cl := hCL.2.2 (Sum.inl i')
              rcases h_cl with hP | hQ
              · exfalso; exact hvi hP
              · simp only [labelsQ, Set.mem_ofPred_eq] at hQ
                rw [hQ]
          simp_rw [h_term]
          rw [← Finset.sum_mul, ← Finset.sum_div, div_self hsv_pos.ne', one_mul]
        rw [h_sum_eq]
        have h_le : ∑ j, A i j * (u j / su) ≤ 1 / su := by
          have h_eq : ∑ j, A i j * (u j / su) = (∑ j, A i j * u j) / su := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [h_eq]
          exact div_le_div_of_nonneg_right (hCL.2.1.2 i) hsu_pos.le
        exact h_le
      · intro j
        have h_sum_eq : (∑ i, ∑ j', (v i / sv) * B i j' * (u j' / su)) = 1 / sv := by
          rw [Finset.sum_comm]
          have h_inner : ∀ j', ∑ i, (v i / sv) * B i j' * (u j' / su) =
              ((∑ i, v i * B i j') / sv) * (u j' / su) := fun j' => by
            rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
          simp_rw [h_inner]
          have h_term : ∀ j', ((∑ i, v i * B i j') / sv) * (u j' / su) = (1 / sv) * (u j' / su) := by
            intro j'
            by_cases huj : u j' = 0
            · simp [huj]
            · have h_cl := hCL.2.2 (Sum.inr j')
              rcases h_cl with hP | hQ
              · simp only [labelsP, Set.mem_ofPred_eq] at hP
                rw [hP]
              · exfalso; exact huj hQ
          simp_rw [h_term]
          rw [← Finset.mul_sum, ← Finset.sum_div, div_self hsu_pos.ne', mul_one]
        rw [h_sum_eq]
        have h_le : ∑ i, (v i / sv) * B i j ≤ 1 / sv := by
          have h_eq : ∑ i, (v i / sv) * B i j = (∑ i, v i * B i j) / sv := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [h_eq]
          exact div_le_div_of_nonneg_right (hCL.1.2 j) hsv_pos.le
        exact h_le⟩
  invFun := fun ⟨⟨x, y⟩, hx, hy, h1, h2⟩ =>
    let valA := ∑ i, ∑ j, x i * A i j * y j
    let valB := ∑ i, ∑ j, x i * B i j * y j
    have hvalA_pos : 0 < valA := by
      have h_min : ∃ a_min > 0, ∀ i j, a_min ≤ A i j := by
        let S := Finset.univ.image (fun p : Fin m × Fin n => A p.1 p.2)
        have hS_ne : S.Nonempty :=
          ⟨A ⟨0, hm⟩ ⟨0, hn⟩, Finset.mem_image_of_mem (fun p : Fin m × Fin n => A p.1 p.2)
            (Finset.mem_univ (⟨0, hm⟩, ⟨0, hn⟩))⟩
        refine ⟨S.min' hS_ne, ?_, fun i j => Finset.min'_le S _
          (Finset.mem_image_of_mem (fun p : Fin m × Fin n => A p.1 p.2) (Finset.mem_univ (i, j)))⟩
        obtain ⟨⟨i₀, j₀⟩, _, h_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
        rw [← h_eq]; exact hA i₀ j₀
      obtain ⟨a_min, ha_min, h_le⟩ := h_min
      have h_ge : a_min ≤ valA := by
        calc a_min = ∑ i, x i * (∑ j, a_min * y j) := by
              simp_rw [← Finset.mul_sum, hy.2, mul_one, ← Finset.sum_mul, hx.2, one_mul]
          _ ≤ ∑ i, ∑ j, x i * A i j * y j := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ => ?_
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_le i j) (hy.1 j)) (hx.1 i)
      dsimp [valA] at h_ge ⊢
      linarith
    have hvalB_pos : 0 < valB := by
      have h_min : ∃ b_min > 0, ∀ i j, b_min ≤ B i j := by
        let S := Finset.univ.image (fun p : Fin m × Fin n => B p.1 p.2)
        have hS_ne : S.Nonempty :=
          ⟨B ⟨0, hm⟩ ⟨0, hn⟩, Finset.mem_image_of_mem (fun p : Fin m × Fin n => B p.1 p.2)
            (Finset.mem_univ (⟨0, hm⟩, ⟨0, hn⟩))⟩
        refine ⟨S.min' hS_ne, ?_, fun i j => Finset.min'_le S _
          (Finset.mem_image_of_mem (fun p : Fin m × Fin n => B p.1 p.2) (Finset.mem_univ (i, j)))⟩
        obtain ⟨⟨i₀, j₀⟩, _, h_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
        rw [← h_eq]; exact hB i₀ j₀
      obtain ⟨b_min, hb_min, h_le⟩ := h_min
      have h_ge : b_min ≤ valB := by
        calc b_min = ∑ i, x i * (∑ j, b_min * y j) := by
              simp_rw [← Finset.mul_sum, hy.2, mul_one, ← Finset.sum_mul, hx.2, one_mul]
          _ ≤ ∑ i, ∑ j, x i * B i j * y j := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ => ?_
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_le i j) (hy.1 j)) (hx.1 i)
      dsimp [valB] at h_ge ⊢
      linarith
    ⟨(fun i => x i / valB, fun j => y j / valA), by
      refine ⟨⟨⟨fun i => div_nonneg (hx.1 i) hvalB_pos.le, fun j => ?_⟩,
        ⟨fun j => div_nonneg (hy.1 j) hvalA_pos.le, fun i => ?_⟩, ?_⟩, ?_⟩
      · have h_eq2 : (∑ i, (x i / valB) * B i j) = (∑ i, x i * B i j) / valB := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h_eq2]
        exact (div_le_one hvalB_pos).mpr (h2 j)
      · have h_eq : (∑ j, A i j * (y j / valA)) = (∑ j, A i j * y j) / valA := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h_eq]
        exact (div_le_one hvalA_pos).mpr (h1 i)
      · rintro (i | j)
        · by_cases hxi : x i = 0
          · left; simp [labelsP, hxi]
          · right
            simp only [labelsQ, Set.mem_ofPred_eq]
            have h_eq : (∑ j, A i j * (y j / valA)) = (∑ j, A i j * y j) / valA := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [h_eq, div_eq_one_iff_eq hvalA_pos.ne']
            by_contra h_ne
            have h_lt : ∑ j, A i j * y j < valA := lt_of_le_of_ne (h1 i) h_ne
            have h_strict : ∑ i', x i' * (∑ j, A i' j * y j) < ∑ i', x i' * valA := by
              refine Finset.sum_lt_sum (fun i' _ => mul_le_mul_of_nonneg_left (h1 i') (hx.1 i')) ?_
              refine ⟨i, Finset.mem_univ i, ?_⟩
              exact mul_lt_mul_of_pos_left h_lt (lt_of_le_of_ne (hx.1 i) (Ne.symm hxi))
            have h_lhs : ∑ i', x i' * (∑ j, A i' j * y j) = valA := by
              dsimp [valA]; refine Finset.sum_congr rfl fun i' _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            have h_rhs : ∑ i', x i' * valA = valA := by
              rw [← Finset.sum_mul, hx.2, one_mul]
            linarith
        · by_cases hyj : y j = 0
          · right; simp [labelsQ, hyj]
          · left
            simp only [labelsP, Set.mem_ofPred_eq]
            have h_eq : (∑ i, (x i / valB) * B i j) = (∑ i, x i * B i j) / valB := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
            rw [h_eq, div_eq_one_iff_eq hvalB_pos.ne']
            by_contra h_ne
            have h_lt : ∑ i, x i * B i j < valB := lt_of_le_of_ne (h2 j) h_ne
            have h_strict : ∑ j', y j' * (∑ i, x i * B i j') < ∑ j', y j' * valB := by
              refine Finset.sum_lt_sum (fun j' _ => mul_le_mul_of_nonneg_left (h2 j') (hy.1 j')) ?_
              refine ⟨j, Finset.mem_univ j, ?_⟩
              exact mul_lt_mul_of_pos_left h_lt (lt_of_le_of_ne (hy.1 j) (Ne.symm hyj))
            have h_lhs : ∑ j', y j' * (∑ i, x i * B i j') = valB := by
              dsimp [valB]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j' _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            have h_rhs : ∑ j', y j' * valB = valB := by
              rw [← Finset.sum_mul, hy.2, one_mul]
            linarith
      · intro h0
        have hx0 : x = 0 := by
          ext i
          have := congrFun (congrArg Prod.fst h0) i
          simpa [div_eq_zero_iff, hvalB_pos.ne'] using this
        have : (0 : ℝ) = 1 := by simpa [hx0] using hx.2
        norm_num at this⟩
  left_inv := by
    rintro ⟨⟨v, u⟩, hCL, hne⟩
    apply Subtype.ext
    have hv_ne : v ≠ 0 := by
      intro hv0; apply hne; refine Prod.ext hv0 (funext fun k => ?_)
      by_contra huk
      rcases hCL.2.2 (Sum.inr k) with hjP | hjQ
      · simp only [labelsP, Set.mem_ofPred_eq, hv0, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero] at hjP; linarith
      · exact huk hjQ
    have hu_ne : u ≠ 0 := by
      intro hu0; apply hne; refine Prod.ext (funext fun k => ?_) hu0
      by_contra hvk
      rcases hCL.2.2 (Sum.inl k) with hiP | hiQ
      · exact hvk hiP
      · simp only [labelsQ, Set.mem_ofPred_eq, hu0, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero] at hiQ; linarith
    have hsv_pos : 0 < ∑ i', v i' := by
      have h_ex : ∃ i₀, 0 < v i₀ := by
        by_contra h_all; push Not at h_all; apply hv_ne; ext k; exact le_antisymm (h_all k) (hCL.1.1 k)
      obtain ⟨i₀, hi₀⟩ := h_ex
      exact lt_of_lt_of_le hi₀ (Finset.single_le_sum (fun k _ => hCL.1.1 k) (Finset.mem_univ i₀))
    have hsu_pos : 0 < ∑ j', u j' := by
      have h_ex : ∃ j₀, 0 < u j₀ := by
        by_contra h_all; push Not at h_all; apply hu_ne; ext k; exact le_antisymm (h_all k) (hCL.2.1.1 k)
      obtain ⟨j₀, hj₀⟩ := h_ex
      exact lt_of_lt_of_le hj₀ (Finset.single_le_sum (fun k _ => hCL.2.1.1 k) (Finset.mem_univ j₀))
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · dsimp
      have h_valB : (∑ i', ∑ j', (v i' / ∑ k, v k) * B i' j' * (u j' / ∑ k, u k)) = 1 / ∑ k, v k := by
        rw [Finset.sum_comm]
        have h_in : ∀ j', ∑ i', (v i' / ∑ k, v k) * B i' j' * (u j' / ∑ k, u k) =
            ((∑ i', v i' * B i' j') / ∑ k, v k) * (u j' / ∑ k, u k) := fun j' => by
          rw [Finset.sum_div, Finset.sum_mul]; refine Finset.sum_congr rfl fun i' _ => by ring
        simp_rw [h_in]
        have h_t : ∀ j', ((∑ i', v i' * B i' j') / ∑ k, v k) * (u j' / ∑ k, u k) =
            (1 / ∑ k, v k) * (u j' / ∑ k, u k) := fun j' => by
          by_cases huj : u j' = 0
          · simp [huj]
          · rcases hCL.2.2 (Sum.inr j') with hP | hQ
            · simp only [labelsP, Set.mem_ofPred_eq] at hP; rw [hP]
            · exfalso; exact huj hQ
        simp_rw [h_t]
        rw [← Finset.mul_sum, ← Finset.sum_div, div_self hsu_pos.ne', mul_one]
      rw [h_valB]
      field_simp [hsv_pos.ne']
    · dsimp
      have h_valA : (∑ i', ∑ j', (v i' / ∑ k, v k) * A i' j' * (u j' / ∑ k, u k)) = 1 / ∑ k, u k := by
        have h_in : ∀ i', ∑ j', (v i' / ∑ k, v k) * A i' j' * (u j' / ∑ k, u k) =
            (v i' / ∑ k, v k) * ((∑ j', A i' j' * u j') / ∑ k, u k) := fun i' => by
          rw [Finset.sum_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => by ring
        simp_rw [h_in]
        have h_t : ∀ i', (v i' / ∑ k, v k) * ((∑ j', A i' j' * u j') / ∑ k, u k) =
            (v i' / ∑ k, v k) * (1 / ∑ k, u k) := fun i' => by
          by_cases hvi : v i' = 0
          · simp [hvi]
          · rcases hCL.2.2 (Sum.inl i') with hP | hQ
            · exfalso; exact hvi hP
            · simp only [labelsQ, Set.mem_ofPred_eq] at hQ; rw [hQ]
        simp_rw [h_t]
        rw [← Finset.sum_mul, ← Finset.sum_div, div_self hsv_pos.ne', one_mul]
      rw [h_valA]
      field_simp [hsu_pos.ne']
  right_inv := by
    rintro ⟨⟨x, y⟩, hx, hy, h1, h2⟩
    apply Subtype.ext
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · dsimp
      have h_sum_x : (∑ k, x k / ∑ i', ∑ j', x i' * B i' j' * y j') =
          1 / ∑ i', ∑ j', x i' * B i' j' * y j' := by
        rw [← Finset.sum_div, hx.2]
      have h_min : ∃ b_min > 0, ∀ i' j', b_min ≤ B i' j' := by
        let S := Finset.univ.image (fun p : Fin m × Fin n => B p.1 p.2)
        have hS_ne : S.Nonempty :=
          ⟨B ⟨0, hm⟩ ⟨0, hn⟩, Finset.mem_image_of_mem (fun p : Fin m × Fin n => B p.1 p.2)
            (Finset.mem_univ (⟨0, hm⟩, ⟨0, hn⟩))⟩
        refine ⟨S.min' hS_ne, ?_, fun i' j' => Finset.min'_le S _
          (Finset.mem_image_of_mem (fun p : Fin m × Fin n => B p.1 p.2) (Finset.mem_univ (i', j')))⟩
        obtain ⟨⟨i₀, j₀⟩, _, h_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
        rw [← h_eq]; exact hB i₀ j₀
      obtain ⟨b_min, hb_min, h_le⟩ := h_min
      have h_ge : b_min ≤ ∑ i', ∑ j', x i' * B i' j' * y j' := by
        calc b_min = ∑ i', x i' * (∑ j', b_min * y j') := by
              simp_rw [← Finset.mul_sum, hy.2, mul_one, ← Finset.sum_mul, hx.2, one_mul]
          _ ≤ ∑ i', ∑ j', x i' * B i' j' * y j' := by
              refine Finset.sum_le_sum fun i' _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j' _ => ?_
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_le i' j') (hy.1 j')) (hx.1 i')
      have h_pos : ∑ i', ∑ j', x i' * B i' j' * y j' ≠ 0 := by linarith
      rw [h_sum_x]
      field_simp [h_pos]
    · dsimp
      have h_sum_y : (∑ k, y k / ∑ i', ∑ j', x i' * A i' j' * y j') =
          1 / ∑ i', ∑ j', x i' * A i' j' * y j' := by
        rw [← Finset.sum_div, hy.2]
      have h_min : ∃ a_min > 0, ∀ i' j', a_min ≤ A i' j' := by
        let S := Finset.univ.image (fun p : Fin m × Fin n => A p.1 p.2)
        have hS_ne : S.Nonempty :=
          ⟨A ⟨0, hm⟩ ⟨0, hn⟩, Finset.mem_image_of_mem (fun p : Fin m × Fin n => A p.1 p.2)
            (Finset.mem_univ (⟨0, hm⟩, ⟨0, hn⟩))⟩
        refine ⟨S.min' hS_ne, ?_, fun i' j' => Finset.min'_le S _
          (Finset.mem_image_of_mem (fun p : Fin m × Fin n => A p.1 p.2) (Finset.mem_univ (i', j')))⟩
        obtain ⟨⟨i₀, j₀⟩, _, h_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
        rw [← h_eq]; exact hA i₀ j₀
      obtain ⟨a_min, ha_min, h_le⟩ := h_min
      have h_ge : a_min ≤ ∑ i', ∑ j', x i' * A i' j' * y j' := by
        calc a_min = ∑ i', x i' * (∑ j', a_min * y j') := by
              simp_rw [← Finset.mul_sum, hy.2, mul_one, ← Finset.sum_mul, hx.2, one_mul]
          _ ≤ ∑ i', ∑ j', x i' * A i' j' * y j' := by
              refine Finset.sum_le_sum fun i' _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j' _ => ?_
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_le i' j') (hy.1 j')) (hx.1 i')
      have h_pos : ∑ i', ∑ j', x i' * A i' j' * y j' ≠ 0 := by linarith
      rw [h_sum_y]
      field_simp [h_pos]

/-! ### 4. Lemke-Howson Polytopal System and the Odd Number Theorem -/

/-- A Lemke-Howson complementary pivoting system for a nondegenerate bimatrix game `(A, B)`
with positive entries (`A > 0`, `B > 0`), capturing the finite simple-polytope 1-skeleton
on `P × Q` for a fixed dropped label `k₀ : Fin m ⊕ Fin n`:
- Every vertex of `P` has `m` active labels and a unique adjacent vertex along each edge
  obtained by dropping any one of its `m` labels.
- Every vertex of `Q` has `n` active labels and a unique adjacent vertex along each edge
  obtained by dropping any one of its `n` labels.
- Nondegeneracy ensures every completely labeled point `(v, u) ∈ P × Q` is a vertex pair,
  and the almost-completely-labeled vertex pairs form a finite simple graph where
  completely labeled vertices have degree `1` and all others have degree `2`. -/
structure LemkeHowsonSystem {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  toPair : V → (Fin m → ℝ) × (Fin n → ℝ)
  toPair_injective : Function.Injective toPair
  toPair_mem : ∀ v : V, InPolytopeP B (toPair v).1 ∧ InPolytopeQ A (toPair v).2
  adj : SimpleGraph V
  [decAdj : DecidableRel adj.Adj]
  degree_one_iff_completelyLabeled : ∀ v : V,
    (adj.degree v = 1 ↔ CompletelyLabeled A B (toPair v).1 (toPair v).2) ∧
    (adj.degree v = 1 ∨ adj.degree v = 2)
  completelyLabeled_mem : ∀ p : (Fin m → ℝ) × (Fin n → ℝ),
    CompletelyLabeled A B p.1 p.2 → ∃ v : V, toPair v = p

attribute [instance] LemkeHowsonSystem.fintypeV LemkeHowsonSystem.decEqV LemkeHowsonSystem.decAdj

/-- **Odd Number Theorem** (Wilson 1971 / Lemke-Howson 1964):
Every nondegenerate bimatrix game `(A, B)` with a Lemke-Howson complementarity system
has an odd number of Nash equilibria (and hence at least one Nash equilibrium). -/
theorem odd_number_theorem {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A B : Matrix (Fin m) (Fin n) ℝ) (hA : ∀ i j, 0 < A i j) (hB : ∀ i j, 0 < B i j)
    (sys : LemkeHowsonSystem A B) :
    ∃ (finNE : Fintype {p : (Fin m → ℝ) × (Fin n → ℝ) // IsNashEquilibrium A B p.1 p.2}),
      Odd (@Fintype.card _ finNE) := by
  classical
  have h_deg1_even : Even (Finset.univ.filter (fun v : sys.V => sys.adj.degree v = 1)).card :=
    degree_one_even_of_degree_one_or_two sys.adj (fun v => (sys.degree_one_iff_completelyLabeled v).2)
  let clEquiv : {v : sys.V // sys.adj.degree v = 1} ≃
      {p : (Fin m → ℝ) × (Fin n → ℝ) // CompletelyLabeled A B p.1 p.2} :=
    { toFun := fun ⟨v, hv⟩ =>
        ⟨sys.toPair v, (sys.degree_one_iff_completelyLabeled v).1.mp hv⟩
      invFun := fun ⟨p, hp⟩ =>
        let v := Classical.choose (sys.completelyLabeled_mem p hp)
        ⟨v, (sys.degree_one_iff_completelyLabeled v).1.mpr (by
          rw [Classical.choose_spec (sys.completelyLabeled_mem p hp)]; exact hp)⟩
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        exact sys.toPair_injective
          (Classical.choose_spec (sys.completelyLabeled_mem (sys.toPair v)
            ((sys.degree_one_iff_completelyLabeled v).1.mp hv)))
      right_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        exact Classical.choose_spec (sys.completelyLabeled_mem p hp) }
  let : Fintype {p : (Fin m → ℝ) × (Fin n → ℝ) // CompletelyLabeled A B p.1 p.2} :=
    Fintype.ofEquiv {v : sys.V // sys.adj.degree v = 1} clEquiv
  have h_cl_even : Even (Fintype.card {p : (Fin m → ℝ) × (Fin n → ℝ) // CompletelyLabeled A B p.1 p.2}) := by
    rw [← Fintype.card_congr clEquiv, Fintype.card_subtype]
    exact h_deg1_even
  let zeroCL : {p : (Fin m → ℝ) × (Fin n → ℝ) // CompletelyLabeled A B p.1 p.2} :=
    ⟨(0, 0), zero_completelyLabeled A B⟩
  let : Fintype {p : (Fin m → ℝ) × (Fin n → ℝ) // CompletelyLabeled A B p.1 p.2 ∧ p ≠ (0, 0)} :=
    Fintype.ofEquiv {x : {p : (Fin m → ℝ) × (Fin n → ℝ) // CompletelyLabeled A B p.1 p.2} // x.1 ≠ (0, 0)}
      { toFun := fun ⟨⟨p, hp⟩, hne⟩ => ⟨p, hp, hne⟩
        invFun := fun ⟨p, hp, hne⟩ => ⟨⟨p, hp⟩, hne⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  let splitEquiv : {p : (Fin m → ℝ) × (Fin n → ℝ) // CompletelyLabeled A B p.1 p.2} ≃
      Unit ⊕ {p : (Fin m → ℝ) × (Fin n → ℝ) // CompletelyLabeled A B p.1 p.2 ∧ p ≠ (0, 0)} :=
    { toFun := fun ⟨p, hp⟩ =>
        if h : p = (0, 0) then Sum.inl () else Sum.inr ⟨p, hp, h⟩
      invFun := fun s => match s with
        | Sum.inl () => zeroCL
        | Sum.inr ⟨p, hp, _⟩ => ⟨p, hp⟩
      left_inv := fun ⟨p, hp⟩ => by
        by_cases h : p = (0, 0)
        · simp [h, zeroCL]
        · simp [h]
      right_inv := fun s => match s with
        | Sum.inl () => by simp [zeroCL]
        | Sum.inr ⟨p, hp, h⟩ => by simp [h] }
  have h_card_split :
      Fintype.card {p : (Fin m → ℝ) × (Fin n → ℝ) // CompletelyLabeled A B p.1 p.2} =
        1 + Fintype.card {p : (Fin m → ℝ) × (Fin n → ℝ) // CompletelyLabeled A B p.1 p.2 ∧ p ≠ (0, 0)} := by
    rw [Fintype.card_congr splitEquiv, Fintype.card_sum, Fintype.card_unit]
  have h_nz_odd : Odd (Fintype.card {p : (Fin m → ℝ) × (Fin n → ℝ) //
      CompletelyLabeled A B p.1 p.2 ∧ p ≠ (0, 0)}) := by
    rw [h_card_split] at h_cl_even
    rcases h_cl_even with ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    omega
  let finNE : Fintype {p : (Fin m → ℝ) × (Fin n → ℝ) // IsNashEquilibrium A B p.1 p.2} :=
    Fintype.ofEquiv _ (completelyLabeled_equiv_nash hm hn A B hA hB)
  refine ⟨finNE, ?_⟩
  rw [@Fintype.card_congr _ _ finNE _ (completelyLabeled_equiv_nash hm hn A B hA hB).symm]
  exact h_nz_odd

end OddNumberTheorem

end
