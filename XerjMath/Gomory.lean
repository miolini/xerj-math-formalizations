module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Positivity

/-!
# Gomory's theorem (mutilated chessboard / domino tiling)

This file formalizes **Gomory's theorem** (`Q2916568`): on any `m × n` grid graph with `m ≥ 2`,
`n ≥ 2`, and `2 ∣ m * n`, removing any one white cell and any one black cell (under the standard
checkerboard coloring `(i + j) % 2`) leaves a board that can be tiled by `1 × 2` dominoes (i.e.,
admits a perfect matching). We also prove the converse (the classic mutilated chessboard
impossibility theorem), yielding a full `↔` characterization.

## Main definitions and results

* `Gomory.gridGraph`: the `m × n` grid graph on `Fin m × Fin n`.
* `Gomory.color`: the checkerboard coloring `(i.1 + j.1) % 2 : Fin 2`.
* `Gomory.IsDominoTiling`: a `Finset (Finset (Fin m × Fin n))` of pairwise disjoint adjacent
  2-cell dominoes covering a target set of cells.
* `Gomory.grid_hamiltonian_cycle`: explicit Hamiltonian cycle on `gridGraph m n` whenever
  `m ≥ 2`, `n ≥ 2`, and `2 ∣ m * n`.
* `Gomory.gomory_matching`: perfect matching (fixed-point-free adjacent involution) on
  `{p : Fin m × Fin n // p ≠ w ∧ p ≠ b}` when `color w ≠ color b`.
* `Gomory.gomory_domino_tiling`: **Gomory's theorem** — existence of a domino tiling of
  `Finset.univ \ {w, b}` when `color w ≠ color b`.
* `Gomory.no_domino_tiling_same_color`: converse impossibility when `color w = color b` (e.g.,
  removing opposite corners of an `8 × 8` chessboard).
* `Gomory.gomory_iff`: full iff characterization for `m ≥ 2`, `n ≥ 2`, `2 ∣ m * n`, `w ≠ b`.
-/

public section

namespace Gomory

/-- Adjacency on the `m × n` grid `Fin m × Fin n`: two cells are adjacent if they share a row
and have consecutive columns, or share a column and have consecutive rows. -/
def gridAdj {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  (u.1 = v.1 ∧ (u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1)) ∨
  (u.2 = v.2 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1))

/-- The `m × n` grid graph on `Fin m × Fin n`. -/
def gridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj := gridAdj
  symm := ⟨by
    rintro u v (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩⟩
  loopless := ⟨by
    intro u hu
    rcases hu with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega⟩

/-- Standard checkerboard 2-coloring of `Fin m × Fin n`. -/
def color {m n : ℕ} (p : Fin m × Fin n) : Fin 2 :=
  ⟨(p.1.1 + p.2.1) % 2, Nat.mod_lt _ (by decide)⟩

/-- Adjacent cells in the grid graph always have opposite checkerboard colors. -/
theorem color_ne_of_adj {m n : ℕ} {u v : Fin m × Fin n}
    (h : (gridGraph m n).Adj u v) : color u ≠ color v := by
  intro heq
  have hval : (u.1.1 + u.2.1) % 2 = (v.1.1 + v.2.1) % 2 := congrArg Fin.val heq
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have : u.1.1 = v.1.1 := congrArg Fin.val h1; omega
  · have : u.1.1 = v.1.1 := congrArg Fin.val h1; omega
  · have : u.2.1 = v.2.1 := congrArg Fin.val h1; omega
  · have : u.2.1 = v.2.1 := congrArg Fin.val h1; omega

/-- A domino tiling of a set `S` of cells is a finite set `T` of pairwise disjoint 2-element
subsets of `Fin m × Fin n`, each consisting of two adjacent cells, whose union is `S`. -/
def IsDominoTiling {m n : ℕ} (S : Finset (Fin m × Fin n))
    (T : Finset (Finset (Fin m × Fin n))) : Prop :=
  (∀ d ∈ T, ∃ u v, (gridGraph m n).Adj u v ∧ d = {u, v}) ∧
  (T : Set (Finset (Fin m × Fin n))).PairwiseDisjoint id ∧
  T.biUnion id = S

section HamiltonianCycle

private theorem mul_sub_one_add {m n : ℕ} (hn : 1 ≤ n) : m * (n - 1) + m = m * n := by
  calc m * (n - 1) + m = m * (n - 1) + m * 1 := by simp
  _ = m * (n - 1 + 1) := (Nat.mul_add m (n - 1) 1).symm
  _ = m * n := by congr 1; omega

/-- Explicit snake/comb Hamiltonian cycle map `Fin (m * n) → Fin m × Fin n` when `m` is even,
`m ≥ 2`, `n ≥ 2`: goes down column `0` from `(0, 0)` to `(m - 1, 0)`, then snakes back up
rows `m - 1, m - 2, ..., 0` across columns `1 .. n - 1`, ending at `(0, 1)`. -/
private def snakeMap {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (k : Fin (m * n)) :
    Fin m × Fin n :=
  if hk : k.1 < m then
    (⟨k.1, hk⟩, ⟨0, by omega⟩)
  else
    let t := k.1 - m
    let q := t / (n - 1)
    let r := t % (n - 1)
    have ht : t < m * (n - 1) := by
      have h1 := mul_sub_one_add (m := m) (n := n) (by omega)
      have := k.2
      omega
    have hq : q < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr : r < n - 1 := Nat.mod_lt t (by omega)
    (⟨m - 1 - q, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (by omega) (by omega))⟩,
      if q % 2 = 0 then ⟨1 + r, by omega⟩ else ⟨n - 1 - r, by omega⟩)

/-- Inverse of `snakeMap`. -/
private def snakeInv {m n : ℕ} (hn : 2 ≤ n) (p : Fin m × Fin n) :
    Fin (m * n) :=
  if hj : p.2.1 = 0 then
    ⟨p.1.1, by
      have : p.1.1 < m := p.1.2
      have : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
      omega⟩
  else
    let q := m - 1 - p.1.1
    let r := if q % 2 = 0 then p.2.1 - 1 else n - 1 - p.2.1
    have hq : q < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.2) (by omega))
    have hr : r < n - 1 := by
      have := p.2.2
      dsimp only [r]
      split_ifs <;> omega
    ⟨m + q * (n - 1) + r, by
      have hmul : q * (n - 1) + (n - 1) ≤ m * (n - 1) := by
        calc q * (n - 1) + (n - 1) = (q + 1) * (n - 1) := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ m * (n - 1) := Nat.mul_le_mul_right (n - 1) (Nat.succ_le_of_lt hq)
      have hmn := mul_sub_one_add (m := m) (n := n) (by omega)
      omega⟩

private theorem snakeInv_snakeMap {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (k : Fin (m * n)) :
    snakeInv hn (snakeMap hm hn k) = k := by
  ext
  unfold snakeMap
  by_cases hk : k.1 < m
  · simp only [hk, ↓reduceDIte, snakeInv]
  · simp only [hk, ↓reduceDIte]
    set t := k.1 - m
    set q := t / (n - 1)
    set r := t % (n - 1)
    have hmn := mul_sub_one_add (m := m) (n := n) (by omega)
    have ht : t < m * (n - 1) := by have := k.2; omega
    have hq : q < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr : r < n - 1 := Nat.mod_lt t (by omega)
    have hdm : q * (n - 1) + r = t := by
      have := Nat.div_add_mod t (n - 1)
      rw [Nat.mul_comm] at this
      exact this
    have hq_le : q ≤ m - 1 := Nat.le_sub_one_of_lt hq
    have hq_eq : m - 1 - (m - 1 - q) = q := Nat.sub_sub_self hq_le
    have hqt : (k.1 - m) / (n - 1) = q := rfl
    have hrt : (k.1 - m) % (n - 1) = r := rfl
    simp only [hqt, hrt]
    by_cases hqp : q % 2 = 0
    · simp only [hqp, ↓reduceIte, snakeInv]
      have hne0 : ¬(1 + r = 0) := by omega
      simp only [hne0, ↓reduceDIte, hq_eq, hqp, ↓reduceIte, Nat.add_sub_cancel_left]
      omega
    · simp only [hqp, ↓reduceIte, snakeInv]
      have hne0 : ¬(n - 1 - r = 0) := by omega
      simp only [hne0, ↓reduceDIte, hq_eq, hqp, ↓reduceIte]
      omega

private theorem snakeMap_snakeInv {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (p : Fin m × Fin n) :
    snakeMap hm hn (snakeInv hn p) = p := by
  unfold snakeInv
  by_cases hj : p.2.1 = 0
  · simp only [hj, ↓reduceDIte, snakeMap, p.1.2]
    ext
    · rfl
    · simp [hj]
  · simp only [hj, ↓reduceDIte]
    set q := m - 1 - p.1.1
    set r := if q % 2 = 0 then p.2.1 - 1 else n - 1 - p.2.1
    have hr : r < n - 1 := by
      have := p.2.2
      dsimp only [r]
      split_ifs <;> omega
    have hnotlt : ¬(m + q * (n - 1) + r < m) := by omega
    have hsub : m + q * (n - 1) + r - m = q * (n - 1) + r := by omega
    have hdiv : (m + q * (n - 1) + r - m) / (n - 1) = q := by
      rw [hsub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hr, Nat.zero_add]
    have hmod : (m + q * (n - 1) + r - m) % (n - 1) = r := by
      rw [hsub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    change snakeMap hm hn ⟨m + q * (n - 1) + r, _⟩ = p
    unfold snakeMap
    simp only [hnotlt, ↓reduceDIte, hdiv, hmod]
    ext
    · dsimp only [q]; have := p.1.2; omega
    · by_cases hqp : q % 2 = 0
      · simp only [hqp, ↓reduceIte, r]; omega
      · simp only [hqp, ↓reduceIte, r]; have := p.2.2; omega

/-- Equivalence given by `snakeMap` when `m ≥ 2`, `n ≥ 2`. -/
private def snakeEquiv {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Fin (m * n) ≃ Fin m × Fin n where
  toFun := snakeMap hm hn
  invFun := snakeInv hn
  left_inv := snakeInv_snakeMap hm hn
  right_inv := snakeMap_snakeInv hm hn

/-- Consecutive vertices along `snakeMap` are adjacent in `gridGraph m n` when `2 ∣ m`. -/
private theorem snakeMap_adj {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (heven : 2 ∣ m)
    (k : Fin (m * n)) :
    (gridGraph m n).Adj (snakeMap hm hn k)
      (snakeMap hm hn ⟨(k.1 + 1) % (m * n), Nat.mod_lt _ (by positivity)⟩) := by
  have hmn_eq := mul_sub_one_add (m := m) (n := n) (by omega)
  have hm_lt_mn : m < m * n := by
    have : m * 2 ≤ m * n := Nat.mul_le_mul_left m hn
    omega
  by_cases h1 : k.1 + 1 < m
  · -- Case 1: going down column 0
    have hmod : (k.1 + 1) % (m * n) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hk : k.1 < m := by omega
    show gridAdj _ _
    simp only [snakeMap, hk, hmod, h1, ↓reduceDIte]
    exact Or.inr ⟨rfl, Or.inl rfl⟩
  · by_cases h2 : k.1 + 1 = m
    · -- Case 2: turning from (m - 1, 0) to (m - 1, 1)
      have hmod : (k.1 + 1) % (m * n) = m := by rw [h2, Nat.mod_eq_of_lt hm_lt_mn]
      have hk : k.1 < m := by omega
      show gridAdj _ _
      simp only [snakeMap, hk, hmod, lt_irrefl, ↓reduceDIte, Nat.sub_self, Nat.zero_div,
        Nat.zero_mod, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
      refine Or.inl ⟨?_, Or.inl rfl⟩
      ext; dsimp; omega
    · by_cases h3 : k.1 + 1 < m * n
      · -- Case 3: inside the snake rows (k ≥ m and k + 1 < m * n)
        have hk : ¬(k.1 < m) := by omega
        have hmod : (k.1 + 1) % (m * n) = k.1 + 1 := Nat.mod_eq_of_lt h3
        have hk1 : ¬(k.1 + 1 < m) := by omega
        show gridAdj _ _
        simp only [snakeMap, hk, hmod, hk1, ↓reduceDIte]
        set t := k.1 - m
        have ht1 : k.1 + 1 - m = t + 1 := by omega
        simp only [ht1]
        set q := t / (n - 1)
        set r := t % (n - 1)
        have hdm : (n - 1) * q + r = t := Nat.div_add_mod t (n - 1)
        have hr : r < n - 1 := Nat.mod_lt t (by omega)
        have hq : q < m := Nat.div_lt_of_lt_mul (by
          have := k.2; rw [Nat.mul_comm]; omega)
        by_cases hrem : r + 1 < n - 1
        · -- Subcase 3a: stepping horizontally within the same row
          have hdiv1 : (t + 1) / (n - 1) = q := by
            have : t + 1 = (r + 1) + (n - 1) * q := by omega
            rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem, Nat.zero_add]
          have hmod1 : (t + 1) % (n - 1) = r + 1 := by
            have : t + 1 = (r + 1) + (n - 1) * q := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
          have hqt : (k.1 - m) / (n - 1) = q := rfl
          have hrt : (k.1 - m) % (n - 1) = r := rfl
          simp only [hdiv1, hmod1, hqt, hrt]
          left
          refine ⟨rfl, ?_⟩
          split_ifs
          · left; dsimp; omega
          · right; dsimp; omega
        · -- Subcase 3b: stepping vertically up to the next row
          have ht1_eq : t + 1 = (n - 1) * (q + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          have hdiv1 : (t + 1) / (n - 1) = q + 1 := by
            rw [ht1_eq, Nat.mul_div_cancel_left _ (by omega)]
          have hmod1 : (t + 1) % (n - 1) = 0 := by
            rw [ht1_eq, Nat.mul_mod_right]
          have hq1 : q + 1 < m := by
            have : t + 1 < m * (n - 1) := by omega
            rw [ht1_eq, Nat.mul_comm] at this
            exact Nat.lt_of_mul_lt_mul_right this
          have hqt : (k.1 - m) / (n - 1) = q := rfl
          have hrt : (k.1 - m) % (n - 1) = r := rfl
          simp only [hdiv1, hmod1, hqt, hrt]
          right
          refine ⟨?_, Or.inr (by dsimp; omega)⟩
          by_cases hqp : q % 2 = 0
          · have hqp1 : (q + 1) % 2 ≠ 0 := by omega
            simp only [hqp, hqp1, ↓reduceIte]
            ext; dsimp; omega
          · have hqp1 : (q + 1) % 2 = 0 := by omega
            simp only [hqp, hqp1, ↓reduceIte]
            ext; dsimp; omega
      · -- Case 4: wrapping from k = m * n - 1 back to 0: (0, 1) -> (0, 0)
        have hkeq : k.1 + 1 = m * n := by have := k.2; omega
        have hk : ¬(k.1 < m) := by omega
        have hmod : (k.1 + 1) % (m * n) = 0 := by rw [hkeq, Nat.mod_self]
        have h0lt : 0 < m := by omega
        show gridAdj _ _
        simp only [snakeMap, hk, hmod, h0lt, ↓reduceDIte]
        have ht_eq : k.1 - m = (n - 2) + (n - 1) * (m - 1) := by
          have : (n - 1) * (m - 1) + (n - 1) = m * (n - 1) := by
            rw [Nat.mul_comm (n - 1) (m - 1), ← Nat.add_one_mul]
            congr 1; omega
          omega
        have hdiv : (k.1 - m) / (n - 1) = m - 1 := by
          rw [ht_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hmod' : (k.1 - m) % (n - 1) = n - 2 := by
          rw [ht_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hodd : (m - 1) % 2 ≠ 0 := by
          obtain ⟨c, hc⟩ := heven; omega
        simp only [hdiv, hmod', hodd, ↓reduceIte]
        left
        refine ⟨?_, Or.inr (by dsimp; omega)⟩
        ext; dsimp; omega

/-- **Hamiltonian cycle on even-area grid graphs**: for any `m ≥ 2`, `n ≥ 2` with `2 ∣ m * n`,
there exists a bijection `cyc : Fin (m * n) ≃ Fin m × Fin n` such that `cyc k` and
`cyc ((k + 1) % (m * n))` are adjacent in `gridGraph m n` for all `k`. -/
theorem grid_hamiltonian_cycle {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (heven : 2 ∣ m * n) :
    ∃ cyc : Fin (m * n) ≃ Fin m × Fin n,
      ∀ k : Fin (m * n),
        (gridGraph m n).Adj (cyc k)
          (cyc ⟨(k.1 + 1) % (m * n), Nat.mod_lt _ (by positivity)⟩) := by
  rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp heven with hm2 | hn2
  · exact ⟨snakeEquiv hm hn, snakeMap_adj hm hn hm2⟩
  · -- Swap coordinates using the `n × m` snake cycle
    let swap : Fin n × Fin m ≃ Fin m × Fin n := Equiv.prodComm (Fin n) (Fin m)
    let castFin : Fin (m * n) ≃ Fin (n * m) := finCongr (Nat.mul_comm m n)
    refine ⟨castFin.trans ((snakeEquiv hn hm).trans swap), ?_⟩
    intro k
    have hadj := snakeMap_adj hn hm hn2 (castFin k)
    have hcast : castFin ⟨(k.1 + 1) % (m * n), Nat.mod_lt _ (by positivity)⟩ =
        ⟨((castFin k).1 + 1) % (n * m), Nat.mod_lt _ (by positivity)⟩ := by
      ext
      simp [castFin, Nat.mul_comm]
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, hcast]
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩

end HamiltonianCycle

section GomoryProof

/-- Along any Hamiltonian cycle on `gridGraph m n`, the checkerboard color alternates at every
step: `(color (cyc k)).1 = ((color (cyc 0)).1 + k.1) % 2`. -/
private theorem color_along_cycle {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (cyc : Fin (m * n) ≃ Fin m × Fin n)
    (hcyc : ∀ k : Fin (m * n),
      (gridGraph m n).Adj (cyc k)
        (cyc ⟨(k.1 + 1) % (m * n), Nat.mod_lt _ (by positivity)⟩))
    (k : Fin (m * n)) :
    (color (cyc k)).1 = ((color (cyc ⟨0, by positivity⟩)).1 + k.1) % 2 := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    have hlt := (color (cyc ⟨0, hk⟩)).2
    dsimp
    omega
  | succ k ih =>
    have hk' : k < m * n := by omega
    have hstep := color_ne_of_adj (hcyc ⟨k, hk'⟩)
    have hmod : (k + 1) % (m * n) = k + 1 := Nat.mod_eq_of_lt hk
    have hne : (color (cyc ⟨k, hk'⟩)).1 ≠ (color (cyc ⟨k + 1, hk⟩)).1 := by
      intro heq
      apply hstep
      ext
      simpa [hmod] using heq
    have hlt1 := (color (cyc ⟨k, hk'⟩)).2
    have hlt2 := (color (cyc ⟨k + 1, hk⟩)).2
    have ih' := ih hk'
    dsimp at ih' ⊢
    omega

/-- Given an even cycle `Fin N` with `i < j < N`, pairs every `k ∉ {i, j}` with an adjacent
neighbor in the cycle (`±1 mod N`). -/
private def pairOnCycle {N : ℕ} (i j : ℕ) (hj : j < N) (k : Fin N) : Fin N :=
  if h1 : i < k.1 ∧ k.1 < j then
    if (k.1 - (i + 1)) % 2 = 0 then
      ⟨k.1 + 1, by omega⟩
    else
      ⟨k.1 - 1, by omega⟩
  else
    let d := (k.1 + N - (j + 1)) % N
    if d % 2 = 0 then
      ⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
    else
      ⟨(k.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩

private theorem pairOnCycle_ne {N : ℕ} (hN : 2 ∣ N) (i j : ℕ) (hij : i < j) (hj : j < N)
    (hpar : i % 2 ≠ j % 2) {k : Fin N} (hki : k.1 ≠ i) (hkj : k.1 ≠ j) :
    (pairOnCycle i j hj k).1 ≠ i ∧ (pairOnCycle i j hj k).1 ≠ j := by
  obtain ⟨M, rfl⟩ := hN
  have hklt := k.2
  unfold pairOnCycle
  by_cases h1 : i < k.1 ∧ k.1 < j
  · simp only [h1, and_self, ↓reduceDIte]
    by_cases h2 : (k.1 - (i + 1)) % 2 = 0
    · simp only [h2, ↓reduceIte]; constructor <;> omega
    · simp only [h2, ↓reduceIte]; constructor <;> omega
  · simp only [h1, ↓reduceDIte]
    have hd : (k.1 + 2 * M - (j + 1)) % (2 * M) =
        if k.1 > j then k.1 - (j + 1) else k.1 + 2 * M - (j + 1) := by
      split_ifs with hgt
      · have : k.1 + 2 * M - (j + 1) = (k.1 - (j + 1)) + 2 * M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    by_cases h3 : (k.1 + 2 * M - (j + 1)) % (2 * M) % 2 = 0
    · simp only [h3, ↓reduceIte]
      rw [hd] at h3
      split_ifs at h3 with hgt
      · by_cases hlast : k.1 + 1 = 2 * M
        · rw [hlast, Nat.mod_self]; constructor <;> omega
        · rw [Nat.mod_eq_of_lt (by omega)]; constructor <;> omega
      · rw [Nat.mod_eq_of_lt (by omega)]; constructor <;> omega
    · simp only [h3, ↓reduceIte]
      rw [hd] at h3
      split_ifs at h3 with hgt
      · have : k.1 + 2 * M - 1 = (k.1 - 1) + 2 * M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        constructor <;> omega
      · by_cases hk0 : k.1 = 0
        · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          constructor <;> omega
        · have : k.1 + 2 * M - 1 = (k.1 - 1) + 2 * M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          constructor <;> omega

private theorem pairOnCycle_invol {N : ℕ} (hN : 2 ∣ N) (i j : ℕ) (hij : i < j) (hj : j < N)
    (hpar : i % 2 ≠ j % 2) {k : Fin N} (hki : k.1 ≠ i) (hkj : k.1 ≠ j) :
    pairOnCycle i j hj (pairOnCycle i j hj k) = k := by
  obtain ⟨M, rfl⟩ := hN
  have hklt := k.2
  ext
  unfold pairOnCycle
  by_cases h1 : i < k.1 ∧ k.1 < j
  · simp only [h1, and_self, ↓reduceDIte]
    by_cases h2 : (k.1 - (i + 1)) % 2 = 0
    · simp only [h2, ↓reduceIte]
      have h1' : i < k.1 + 1 ∧ k.1 + 1 < j := by omega
      have h2' : (k.1 + 1 - (i + 1)) % 2 ≠ 0 := by omega
      simp only [h1', and_self, ↓reduceDIte, h2', ↓reduceIte]
      omega
    · simp only [h2, ↓reduceIte]
      have h1' : i < k.1 - 1 ∧ k.1 - 1 < j := by omega
      have h2' : (k.1 - 1 - (i + 1)) % 2 = 0 := by omega
      simp only [h1', and_self, ↓reduceDIte, h2', ↓reduceIte]
      omega
  · simp only [h1, ↓reduceDIte]
    have hd : (k.1 + 2 * M - (j + 1)) % (2 * M) =
        if k.1 > j then k.1 - (j + 1) else k.1 + 2 * M - (j + 1) := by
      split_ifs with hgt
      · have : k.1 + 2 * M - (j + 1) = (k.1 - (j + 1)) + 2 * M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    by_cases h3 : (k.1 + 2 * M - (j + 1)) % (2 * M) % 2 = 0
    · simp only [h3, ↓reduceIte]
      have hnot1 : ¬(i < (k.1 + 1) % (2 * M) ∧ (k.1 + 1) % (2 * M) < j) := by
        rw [hd] at h3
        split_ifs at h3 with hgt
        · by_cases hlast : k.1 + 1 = 2 * M
          · rw [hlast, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hd' : ((k.1 + 1) % (2 * M) + 2 * M - (j + 1)) % (2 * M) % 2 ≠ 0 := by
        rw [hd] at h3
        split_ifs at h3 with hgt
        · by_cases hlast : k.1 + 1 = 2 * M
          · have hmod1 : (k.1 + 1) % (2 * M) = 0 := by rw [hlast, Nat.mod_self]
            have hmod2 : (0 + 2 * M - (j + 1)) % (2 * M) = 2 * M - (j + 1) := by
              rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            rw [hmod1, hmod2]; omega
          · have hmod1 : (k.1 + 1) % (2 * M) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hmod2 : (k.1 + 1 + 2 * M - (j + 1)) % (2 * M) = k.1 + 1 - (j + 1) := by
              have : k.1 + 1 + 2 * M - (j + 1) = (k.1 + 1 - (j + 1)) + 2 * M := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod1, hmod2]; omega
        · have hmod1 : (k.1 + 1) % (2 * M) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hmod2 : (k.1 + 1 + 2 * M - (j + 1)) % (2 * M) = k.1 + 1 + 2 * M - (j + 1) :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod1, hmod2]; omega
      simp only [hnot1, ↓reduceDIte, hd', ↓reduceIte]
      by_cases hlast : k.1 + 1 = 2 * M
      · have hmod1 : (k.1 + 1) % (2 * M) = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have hmod1 : (k.1 + 1) % (2 * M) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod1]
        have : k.1 + 1 + 2 * M - 1 = k.1 + 2 * M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [h3, ↓reduceIte]
      have hnot1 : ¬(i < (k.1 + 2 * M - 1) % (2 * M) ∧ (k.1 + 2 * M - 1) % (2 * M) < j) := by
        rw [hd] at h3
        split_ifs at h3 with hgt
        · have : k.1 + 2 * M - 1 = (k.1 - 1) + 2 * M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases hk0 : k.1 = 0
          · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · have : k.1 + 2 * M - 1 = (k.1 - 1) + 2 * M := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have hd' : ((k.1 + 2 * M - 1) % (2 * M) + 2 * M - (j + 1)) % (2 * M) % 2 = 0 := by
        rw [hd] at h3
        split_ifs at h3 with hgt
        · have hsub : k.1 + 2 * M - 1 = (k.1 - 1) + 2 * M := by omega
          have hmod1 : (k.1 + 2 * M - 1) % (2 * M) = k.1 - 1 := by
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hmod2 : (k.1 - 1 + 2 * M - (j + 1)) % (2 * M) = k.1 - 1 - (j + 1) := by
            have : k.1 - 1 + 2 * M - (j + 1) = (k.1 - 1 - (j + 1)) + 2 * M := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1, hmod2]; omega
        · by_cases hk0 : k.1 = 0
          · have hmod1 : (k.1 + 2 * M - 1) % (2 * M) = 2 * M - 1 := by
              rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            have hmod2 : (2 * M - 1 + 2 * M - (j + 1)) % (2 * M) = 2 * M - 1 - (j + 1) := by
              have : 2 * M - 1 + 2 * M - (j + 1) = (2 * M - 1 - (j + 1)) + 2 * M := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod1, hmod2]; omega
          · have hsub : k.1 + 2 * M - 1 = (k.1 - 1) + 2 * M := by omega
            have hmod1 : (k.1 + 2 * M - 1) % (2 * M) = k.1 - 1 := by
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hmod2 : (k.1 - 1 + 2 * M - (j + 1)) % (2 * M) = k.1 - 1 + 2 * M - (j + 1) :=
              Nat.mod_eq_of_lt (by omega)
            rw [hmod1, hmod2]; omega
      simp only [hnot1, ↓reduceDIte, hd', ↓reduceIte]
      by_cases hk0 : k.1 = 0
      · have hmod1 : (k.1 + 2 * M - 1) % (2 * M) = 2 * M - 1 := by
          rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1]
        have : 2 * M - 1 + 1 = 2 * M := by omega
        rw [this, Nat.mod_self, hk0]
      · have hsub : k.1 + 2 * M - 1 = (k.1 - 1) + 2 * M := by omega
        have hmod1 : (k.1 + 2 * M - 1) % (2 * M) = k.1 - 1 := by
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1]
        have : k.1 - 1 + 1 = k.1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]

private theorem pairOnCycle_adj {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (cyc : Fin (m * n) ≃ Fin m × Fin n)
    (hcyc : ∀ k : Fin (m * n),
      (gridGraph m n).Adj (cyc k)
        (cyc ⟨(k.1 + 1) % (m * n), Nat.mod_lt _ (by positivity)⟩))
    (i j : ℕ) (hj : j < m * n) (k : Fin (m * n)) :
    (gridGraph m n).Adj (cyc k) (cyc (pairOnCycle i j hj k)) := by
  have hmn_pos : 0 < m * n := by positivity
  unfold pairOnCycle
  by_cases h1 : i < k.1 ∧ k.1 < j
  · simp only [h1, and_self, ↓reduceDIte]
    by_cases h2 : (k.1 - (i + 1)) % 2 = 0
    · simp only [h2, ↓reduceIte]
      have hmod : (k.1 + 1) % (m * n) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simpa [hmod] using hcyc k
    · simp only [h2, ↓reduceIte]
      have hstep := hcyc ⟨k.1 - 1, by omega⟩
      have hmod : (k.1 - 1 + 1) % (m * n) = k.1 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt k.2]
      exact (by simpa [hmod] using hstep : (gridGraph m n).Adj _ _).symm
  · simp only [h1, ↓reduceDIte]
    by_cases h3 : (k.1 + m * n - (j + 1)) % (m * n) % 2 = 0
    · simp only [h3, ↓reduceIte]
      exact hcyc k
    · simp only [h3, ↓reduceIte]
      set k' : Fin (m * n) := ⟨(k.1 + m * n - 1) % (m * n), Nat.mod_lt _ hmn_pos⟩
      have hstep := hcyc k'
      have hmod : (k'.1 + 1) % (m * n) = k.1 := by
        dsimp only [k']
        by_cases hk0 : k.1 = 0
        · have hmod1 : (k.1 + m * n - 1) % (m * n) = m * n - 1 := by
            rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1, Nat.sub_add_cancel (by omega), Nat.mod_self, hk0]
        · have hsub : k.1 + m * n - 1 = (k.1 - 1) + m * n := by omega
          have hmod1 : (k.1 + m * n - 1) % (m * n) = k.1 - 1 := by
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt k.2]
      exact (by simpa [hmod] using hstep : (gridGraph m n).Adj _ _).symm

/-- **Gomory's theorem (perfect matching form)**: on any `m × n` grid with `m ≥ 2`, `n ≥ 2`,
and `2 ∣ m * n`, removing any two opposite-colored cells `w` and `b` leaves a board admitting
a perfect matching (a fixed-point-free involution pairing adjacent cells). -/
theorem gomory_matching {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (heven : 2 ∣ m * n)
    {w b : Fin m × Fin n} (hcol : color w ≠ color b) :
    ∃ f : {p : Fin m × Fin n // p ≠ w ∧ p ≠ b} → {p : Fin m × Fin n // p ≠ w ∧ p ≠ b},
      (∀ x, f (f x) = x) ∧
      (∀ x, (gridGraph m n).Adj x.1 (f x).1) := by
  obtain ⟨cyc, hcyc⟩ := grid_hamiltonian_cycle hm hn heven
  let iw := cyc.symm w
  let ib := cyc.symm b
  have hpar_wb : iw.1 % 2 ≠ ib.1 % 2 := by
    intro hmod
    apply hcol
    have hw := color_along_cycle hm hn cyc hcyc iw
    have hb := color_along_cycle hm hn cyc hcyc ib
    simp only [iw, ib, Equiv.apply_symm_apply] at hw hb
    ext
    omega
  have hne_idx : iw.1 ≠ ib.1 := by omega
  have build : ∀ (i j : Fin (m * n)), i.1 < j.1 → i.1 % 2 ≠ j.1 % 2 →
      (∀ p, p ≠ w ∧ p ≠ b ↔ (cyc.symm p).1 ≠ i.1 ∧ (cyc.symm p).1 ≠ j.1) →
      ∃ f : {p : Fin m × Fin n // p ≠ w ∧ p ≠ b} → {p : Fin m × Fin n // p ≠ w ∧ p ≠ b},
        (∀ x, f (f x) = x) ∧ (∀ x, (gridGraph m n).Adj x.1 (f x).1) := by
    intro i j hij hpar hiff
    refine ⟨fun x =>
      ⟨cyc (pairOnCycle i.1 j.1 j.2 (cyc.symm x.1)), by
        rw [hiff, Equiv.symm_apply_apply]
        have hx := (hiff x.1).mp x.2
        exact pairOnCycle_ne heven i.1 j.1 hij j.2 hpar hx.1 hx.2⟩, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      dsimp only
      rw [Equiv.symm_apply_apply]
      have hx := (hiff x.1).mp x.2
      rw [pairOnCycle_invol heven i.1 j.1 hij j.2 hpar hx.1 hx.2, Equiv.apply_symm_apply]
    · intro x
      dsimp only
      have hadj := pairOnCycle_adj hm hn cyc hcyc i.1 j.1 j.2 (cyc.symm x.1)
      simpa [Equiv.apply_symm_apply] using hadj
  rcases lt_or_gt_of_ne hne_idx with hlt | hgt
  · exact build iw ib hlt hpar_wb fun p => by
      simp only [iw, ib, ne_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> intro heq <;>
        [exact h1 (by simpa using congrArg cyc (Fin.ext heq));
         exact h2 (by simpa using congrArg cyc (Fin.ext heq));
         exact h1 (by simp [heq]);
         exact h2 (by simp [heq])]
  · exact build ib iw hgt (Ne.symm hpar_wb) fun p => by
      simp only [iw, ib, ne_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> intro heq <;>
        [exact h2 (by simpa using congrArg cyc (Fin.ext heq));
         exact h1 (by simpa using congrArg cyc (Fin.ext heq));
         exact h2 (by simp [heq]);
         exact h1 (by simp [heq])]

/-- **Gomory's theorem (domino tiling form)**: on any `m × n` grid with `m ≥ 2`, `n ≥ 2`, and
`2 ∣ m * n`, removing any one white cell `w` and any one black cell `b` (`color w ≠ color b`)
leaves a board that can be tiled by adjacent `1 × 2` dominoes. -/
theorem gomory_domino_tiling {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (heven : 2 ∣ m * n)
    {w b : Fin m × Fin n} (hcol : color w ≠ color b) :
    ∃ T : Finset (Finset (Fin m × Fin n)),
      IsDominoTiling (Finset.univ \ ({w, b} : Finset (Fin m × Fin n))) T := by
  obtain ⟨f, hinv, hadj⟩ := gomory_matching hm hn heven hcol
  let dom : {p : Fin m × Fin n // p ≠ w ∧ p ≠ b} → Finset (Fin m × Fin n) :=
    fun x => {x.1, (f x).1}
  let T : Finset (Finset (Fin m × Fin n)) := Finset.univ.image dom
  refine ⟨T, ?_, ?_, ?_⟩
  · -- Every element of T is an adjacent domino
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨x, _, rfl⟩
    exact ⟨x.1, (f x).1, hadj x, rfl⟩
  · -- Elements of T are pairwise disjoint
    intro d₁ hd₁ d₂ hd₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hd₁) with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hd₂) with ⟨y, _, rfl⟩
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro p hpx hpy
    apply hne
    have hdom_eq : ∀ z : {p : Fin m × Fin n // p ≠ w ∧ p ≠ b}, dom (f z) = dom z := by
      intro z
      dsimp only [dom]
      rw [hinv z, Finset.pair_comm]
    simp only [dom, Finset.mem_insert, Finset.mem_singleton] at hpx hpy
    rcases hpx with rfl | rfl <;> rcases hpy with h | h
    · exact congrArg dom (Subtype.ext h)
    · rw [← hdom_eq y]; exact congrArg dom (Subtype.ext h)
    · rw [← hdom_eq x]; exact congrArg dom (Subtype.ext h)
    · have : f x = f y := Subtype.ext h
      have hxy : x = y := by simpa [hinv] using congrArg f this
      exact congrArg dom hxy
  · -- Union of T equals Finset.univ \ {w, b}
    ext p
    simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hp⟩
      simp only [dom, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact x.2
      · exact (f x).2
    · intro hp
      exact ⟨dom ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩, by simp [dom]⟩

end GomoryProof

section Converse

/-- Every domino tiling covers equally many cells of color `0` and color `1`. -/
theorem card_color_eq_of_domino_tiling {m n : ℕ} {S : Finset (Fin m × Fin n)}
    {T : Finset (Finset (Fin m × Fin n))} (hT : IsDominoTiling S T) :
    (S.filter (fun p => color p = 0)).card = (S.filter (fun p => color p = 1)).card := by
  rcases hT with ⟨hdom, hdisj, hunion⟩
  rw [← hunion]
  have hcard : ∀ c : Fin 2,
      ((T.biUnion id).filter (fun p => color p = c)).card = T.card := by
    intro c
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · have hone : ∀ d ∈ T, ((id d).filter (fun p => color p = c)).card = 1 := by
        intro d hd
        rcases hdom d hd with ⟨u, v, huv, rfl⟩
        have hcol : color u ≠ color v := color_ne_of_adj huv
        have hcases : (color u = c ∧ color v ≠ c) ∨ (color u ≠ c ∧ color v = c) := by
          have hu := (color u).2
          have hv := (color v).2
          have hc := c.2
          have hne_val : (color u).1 ≠ (color v).1 := fun h => hcol (Fin.ext h)
          by_cases huc : color u = c
          · exact Or.inl ⟨huc, fun hvc => hcol (huc.trans hvc.symm)⟩
          · refine Or.inr ⟨huc, Fin.ext ?_⟩
            have : (color u).1 ≠ c.1 := fun h => huc (Fin.ext h)
            omega
        rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · simp [Finset.filter_insert, Finset.filter_singleton, hu, hv]
        · simp [Finset.filter_insert, Finset.filter_singleton, hu, hv]
      rw [Finset.sum_congr rfl hone]
      simp
    · intro d₁ hd₁ d₂ hd₂ hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hdisj hd₁ hd₂ hne)
  rw [hcard 0, hcard 1]

/-- An even-area grid `Fin m × Fin n` (`m ≥ 2`, `n ≥ 2`, `2 ∣ m * n`) has equally many cells
of color `0` and color `1`. -/
theorem card_color_univ_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (heven : 2 ∣ m * n) :
    ((Finset.univ : Finset (Fin m × Fin n)).filter (fun p => color p = 0)).card =
    ((Finset.univ : Finset (Fin m × Fin n)).filter (fun p => color p = 1)).card := by
  obtain ⟨cyc, hcyc⟩ := grid_hamiltonian_cycle hm hn heven
  let swapIdx : Fin (m * n) → Fin (m * n) := fun k =>
    if hk : k.1 % 2 = 0 then
      ⟨k.1 + 1, by
        obtain ⟨M, hM⟩ := heven
        have hk2 : k.1 < 2 * M := hM ▸ k.2
        have hk1 : k.1 + 1 < 2 * M := by omega
        exact lt_of_lt_of_eq hk1 hM.symm⟩
    else
      ⟨k.1 - 1, by have := k.2; omega⟩
  have hpar_swap : ∀ k : Fin (m * n), (swapIdx k).1 % 2 ≠ k.1 % 2 := by
    intro k
    dsimp only [swapIdx]
    split_ifs <;> dsimp <;> omega
  have hinv : ∀ k : Fin (m * n), swapIdx (swapIdx k) = k := by
    intro k; ext; dsimp only [swapIdx]
    by_cases hk : k.1 % 2 = 0
    · simp only [hk, ↓reduceDIte]; split_ifs
      · omega
      · exact Nat.add_sub_cancel k.1 1
    · simp only [hk, ↓reduceDIte]; split_ifs
      · exact Nat.sub_add_cancel (by omega)
      · omega
  refine Finset.card_bij (fun p _ => cyc (swapIdx (cyc.symm p))) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have h0 := color_along_cycle hm hn cyc hcyc (cyc.symm p)
    have h1 := color_along_cycle hm hn cyc hcyc (swapIdx (cyc.symm p))
    rw [Equiv.apply_symm_apply] at h0
    have hpar := hpar_swap (cyc.symm p)
    have hlt := (color (cyc (swapIdx (cyc.symm p)))).2
    ext
    simp only [hp, Fin.val_zero] at h0
    simp only [Fin.val_one]
    omega
  · intro p₁ _ p₂ _ heq
    have hsw : swapIdx (cyc.symm p₁) = swapIdx (cyc.symm p₂) := cyc.injective heq
    have : cyc.symm p₁ = cyc.symm p₂ := by simpa [hinv] using congrArg swapIdx hsw
    exact cyc.symm.injective this
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨cyc (swapIdx (cyc.symm q)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 := color_along_cycle hm hn cyc hcyc (cyc.symm q)
      have h1 := color_along_cycle hm hn cyc hcyc (swapIdx (cyc.symm q))
      rw [Equiv.apply_symm_apply] at h0
      have hpar := hpar_swap (cyc.symm q)
      have hlt := (color (cyc (swapIdx (cyc.symm q)))).2
      ext
      simp only [hq, Fin.val_one] at h0
      simp only [Fin.val_zero]
      omega
    · rw [Equiv.symm_apply_apply, hinv, Equiv.apply_symm_apply]

/-- **Mutilated chessboard impossibility**: on an even-area grid `Fin m × Fin n` (`m ≥ 2`,
`n ≥ 2`, `2 ∣ m * n`), removing two distinct cells of the SAME checkerboard color leaves a
board that CANNOT be tiled by dominoes. -/
theorem no_domino_tiling_same_color {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (heven : 2 ∣ m * n)
    {u v : Fin m × Fin n} (huv : u ≠ v) (hcol : color u = color v) :
    ¬∃ T : Finset (Finset (Fin m × Fin n)),
      IsDominoTiling (Finset.univ \ ({u, v} : Finset (Fin m × Fin n))) T := by
  rintro ⟨T, hT⟩
  have heq := card_color_eq_of_domino_tiling hT
  have huniv := card_color_univ_eq hm hn heven
  have hsub : ∀ c : Fin 2,
      ((Finset.univ \ ({u, v} : Finset (Fin m × Fin n))).filter (fun p => color p = c)).card +
      (({u, v} : Finset (Fin m × Fin n)).filter (fun p => color p = c)).card =
      ((Finset.univ : Finset (Fin m × Fin n)).filter (fun p => color p = c)).card := by
    intro c
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        Finset.sdiff_disjoint
  have h0 := hsub 0
  have h1 := hsub 1
  have hpair : ∀ c : Fin 2,
      (({u, v} : Finset (Fin m × Fin n)).filter (fun p => color p = c)).card =
      if color u = c then 2 else 0 := by
    intro c
    by_cases hc : color u = c
    · have hv : color v = c := hcol.symm.trans hc
      simp [Finset.filter_insert, Finset.filter_singleton, hc, hv, Finset.card_pair huv]
    · have hv : color v ≠ c := fun h => hc (hcol.trans h)
      simp [Finset.filter_insert, Finset.filter_singleton, hc, hv]
  rw [hpair 0] at h0
  rw [hpair 1] at h1
  have hcu : color u = 0 ∨ color u = 1 := by
    rcases color u with ⟨x, hx⟩
    match x, hx with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr rfl
  rcases hcu with hcu | hcu <;> simp [hcu] at h0 h1 <;> omega

/-- **Full Gomory characterization**: on any `m × n` grid with `m ≥ 2`, `n ≥ 2`, and `2 ∣ m * n`,
removing two distinct cells `w ≠ b` leaves a domino-tileable board if and only if `w` and `b`
have opposite checkerboard colors. -/
theorem gomory_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (heven : 2 ∣ m * n)
    {w b : Fin m × Fin n} (hwb : w ≠ b) :
    (∃ T : Finset (Finset (Fin m × Fin n)),
      IsDominoTiling (Finset.univ \ ({w, b} : Finset (Fin m × Fin n))) T) ↔
    color w ≠ color b :=
  ⟨fun hT hcol => no_domino_tiling_same_color hm hn heven hwb hcol hT,
   gomory_domino_tiling hm hn heven⟩

end Converse

end Gomory
