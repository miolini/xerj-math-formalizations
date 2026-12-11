module

public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Euler's polyhedron theorem

This file formalizes combinatorial maps (rotation systems) on finite dart sets and proves
Euler's polyhedron formula (`Q852973` in the Xerj Math observatory / Mathlib 1000+ list)
together with its classical planar graph corollaries:

* `CombinatorialMap`: a rotation system `(σ, α)` on a finite dart set `D`, where `σ` is the
  vertex permutation, `α` is a fixed-point-free edge involution, and `face = σ * α`.
* `CombinatorialMap.IsPlanar`: inductive characterization of connected planar maps generated
  from the single-edge map by attaching leaves (`addLeaf`), adding chords inside a single face
  (`addChord`), and relabeling darts (`mapEquiv`).
* `CombinatorialMap.euler_formula`: for every planar combinatorial map `M`,
  `(M.numVertices : ℤ) - M.numEdges + M.numFaces = 2`.
* `CombinatorialMap.edge_le_three_mul_vertex_sub_six`: `E ≤ 3 * V - 6` when every face has
  length at least `3`.
* `CombinatorialMap.edge_le_two_mul_vertex_sub_four`: `E ≤ 2 * V - 4` when every face has
  length at least `4` (triangle-free planar maps).
* `CombinatorialMap.exists_vertex_degree_le_five`: every planar map with all face lengths at
  least `3` has a vertex of degree at most `5`.
-/

open Finset Equiv

public section

namespace CombinatorialMap

/-- The equivalence relation of belonging to the same cycle of a permutation `π`. -/
def sameCycleSetoid {D : Type*} (π : Perm D) : Setoid D where
  r := π.SameCycle
  iseqv := ⟨Perm.SameCycle.refl π, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The number of orbits (cycles, including fixed points) of a permutation `π` on a finite type. -/
noncomputable def numOrbits {D : Type*} [Fintype D] (π : Perm D) : ℕ := by
  classical
  exact Fintype.card (Quotient (sameCycleSetoid π))

/-- The size (length) of the orbit of `d` under a permutation `π`. -/
noncomputable def orbitSize {D : Type*} [Fintype D] (π : Perm D) (d : D) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : D => π.SameCycle d x)).card

/-- A combinatorial map (rotation system) on a dart type `D`:
`σ` permutes darts cyclically around each vertex, and `α` is a fixed-point-free involution
pairing the two darts (half-edges) of each edge. -/
structure Map (D : Type*) where
  σ : Perm D
  α : Perm D
  α_involution : α * α = 1
  α_no_fixed : ∀ d : D, α d ≠ d

/-- The face permutation `φ = σ * α` of a combinatorial map. -/
def Map.face {D : Type*} (M : Map D) : Perm D := M.σ * M.α

/-- Number of vertices (orbits of `σ`). -/
noncomputable def Map.numVertices {D : Type*} [Fintype D] (M : Map D) : ℕ := numOrbits M.σ

/-- Number of edges (orbits of `α`). -/
noncomputable def Map.numEdges {D : Type*} [Fintype D] (M : Map D) : ℕ := numOrbits M.α

/-- Number of faces (orbits of `σ * α`). -/
noncomputable def Map.numFaces {D : Type*} [Fintype D] (M : Map D) : ℕ := numOrbits M.face

/-- Relabel the darts of a combinatorial map along a bijection `e : D ≃ D'`. -/
def Map.mapEquiv {D D' : Type*} (M : Map D) (e : D ≃ D') : Map D' where
  σ := e.symm.trans (M.σ.trans e)
  α := e.symm.trans (M.α.trans e)
  α_involution := by
    ext x
    have h := congrArg (fun f : Perm D => f (e.symm x)) M.α_involution
    simpa [Perm.mul_apply] using congrArg e h
  α_no_fixed := fun x hx =>
    M.α_no_fixed (e.symm x) (by simpa using congrArg e.symm hx)

/-- The single-edge planar map `K₂` on 2 darts (`V = 2, E = 1, F = 1`). -/
def Map.singleEdge : Map (Fin 2) where
  σ := 1
  α := Equiv.swap 0 1
  α_involution := by ext x; fin_cases x <;> decide
  α_no_fixed := fun x => by fin_cases x <;> decide

/-- Extend a permutation on `D` to `D ⊕ Fin 2` by fixing the two new darts. -/
def extendPermFix {D : Type*} (π : Perm D) : Perm (D ⊕ Fin 2) :=
  Equiv.sumCongr π (1 : Perm (Fin 2))

/-- Extend an involution `α` on `D` to `D ⊕ Fin 2` by swapping the two new darts. -/
def extendInvolution {D : Type*} (α : Perm D) : Perm (D ⊕ Fin 2) :=
  Equiv.sumCongr α (Equiv.swap 0 1)

/-- Attach a pendant edge (leaf) to the vertex of dart `d₀` in `M`. -/
def Map.addLeaf {D : Type*} [DecidableEq D] (M : Map D) (d₀ : D) : Map (D ⊕ Fin 2) where
  σ := extendPermFix M.σ * Equiv.swap (Sum.inl d₀) (Sum.inr 0)
  α := extendInvolution M.α
  α_involution := by
    ext x
    cases x with
    | inl d =>
      have h := congrArg (fun f : Perm D => f d) M.α_involution
      simpa [extendInvolution, Perm.mul_apply] using h
    | inr i => fin_cases i <;> simp [extendInvolution]
  α_no_fixed := fun x => by
    cases x with
    | inl d => simpa [extendInvolution] using M.α_no_fixed d
    | inr i => fin_cases i <;> simp [extendInvolution]

/-- Add a new edge (chord) joining the vertex of `d₁` to the vertex of `d₂`. -/
def Map.addChord {D : Type*} [DecidableEq D] (M : Map D) (d₁ d₂ : D) : Map (D ⊕ Fin 2) where
  σ := extendPermFix M.σ * Equiv.swap (Sum.inl d₁) (Sum.inr 0) * Equiv.swap (Sum.inl d₂) (Sum.inr 1)
  α := extendInvolution M.α
  α_involution := by
    ext x
    cases x with
    | inl d =>
      have h := congrArg (fun f : Perm D => f d) M.α_involution
      simpa [extendInvolution, Perm.mul_apply] using h
    | inr i => fin_cases i <;> simp [extendInvolution]
  α_no_fixed := fun x => by
    cases x with
    | inl d => simpa [extendInvolution] using M.α_no_fixed d
    | inr i => fin_cases i <;> simp [extendInvolution]

/-- A combinatorial map is **planar** if it can be constructed from the single-edge map by
attaching leaves (`addLeaf`), adding chords between corners of the same face (`addChord`),
and relabeling darts (`mapEquiv`). -/
inductive Map.IsPlanar : ∀ {D : Type} [Fintype D], Map D → Prop
  | singleEdge : Map.IsPlanar Map.singleEdge
  | addLeaf {D : Type} [Fintype D] [DecidableEq D] {M : Map D}
      (h : Map.IsPlanar M) (d₀ : D) : Map.IsPlanar (M.addLeaf d₀)
  | addChord {D : Type} [Fintype D] [DecidableEq D] {M : Map D}
      (h : Map.IsPlanar M) {d₁ d₂ : D}
      (hsame : M.face.SameCycle (M.α d₁) (M.α d₂)) : Map.IsPlanar (M.addChord d₁ d₂)
  | mapEquiv {D D' : Type} [Fintype D] [Fintype D'] {M : Map D}
      (h : Map.IsPlanar M) (e : D ≃ D') : Map.IsPlanar (M.mapEquiv e)

end CombinatorialMap

end

namespace CombinatorialMap

section OrbitAlgebra

private lemma sameCycle_iff_exists_nat {D : Type*} [Fintype D] (π : Perm D) {a b : D} :
    π.SameCycle a b ↔ ∃ n : ℕ, (π ^ n) a = b := by
  constructor
  · rintro ⟨i, hi⟩
    have hord : 0 < orderOf π := orderOf_pos π
    let d : ℤ := (orderOf π : ℤ)
    have hd_pos : 0 < d := Int.natCast_pos.mpr hord
    let r : ℤ := i % d
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg i (ne_of_gt hd_pos)
    refine ⟨r.toNat, ?_⟩
    have hpow_eq : π ^ r.toNat = π ^ i := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hr_nonneg]
      have hdiv : d * (i / d) + r = i := Int.mul_ediv_add_emod i d
      rw [← hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
    rw [hpow_eq]
    exact hi
  · rintro ⟨n, hn⟩
    exact ⟨(n : ℤ), by simpa using hn⟩

private lemma exists_pos_pow_eq_of_sameCycle {D : Type*} [Fintype D] {π : Perm D} {a b : D}
    (h : π.SameCycle a b) : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b := by
  obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat π).mp h
  by_cases hn0 : n = 0
  · subst hn0
    simp only [pow_zero, Perm.coe_one, id_eq] at hn
    subst hn
    have hord : 0 < orderOf π := orderOf_pos π
    refine ⟨orderOf π, hord, ?_⟩
    rw [pow_orderOf_eq_one]
    rfl
  · exact ⟨n, Nat.pos_of_ne_zero hn0, hn⟩

private lemma exists_min_pos_pow_eq {D : Type*} [Fintype D] {π : Perm D} {a b : D}
    (h : π.SameCycle a b) :
    ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b ∧ ∀ j : ℕ, 0 < j → j < k → (π ^ j) a ≠ b := by
  classical
  have hex := exists_pos_pow_eq_of_sameCycle h
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  refine ⟨k, hk.1, hk.2, fun j hj_pos hj_lt hjeq => ?_⟩
  exact Nat.find_min hex hj_lt ⟨hj_pos, hjeq⟩

private lemma pow_ne_of_lt_min {D : Type*} [Fintype D] {π : Perm D} {a b : D}
    {k : ℕ} (hk_eq : (π ^ k) a = b) (hk_min : ∀ j, 0 < j → j < k → (π ^ j) a ≠ b) :
    ∀ j : ℕ, 0 < j → j < k → (π ^ j) a ≠ a ∧ (π ^ j) a ≠ b := by
  intro j hj_pos hj_lt
  refine ⟨?_, hk_min j hj_pos hj_lt⟩
  intro hja
  have hsub : (π ^ (k - j)) a = b := by
    have hmul : (π ^ (k - j)) ((π ^ j) a) = (π ^ k) a := by
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hj_lt)]
    rw [hja, hk_eq] at hmul
    exact hmul
  exact hk_min (k - j) (by omega) (by omega) hsub

/-- Core split lemma: multiplying a permutation `π` by `swap a b` (where `a ≠ b` are in the same
cycle of `π`) splits their cycle into two cycles and increases `numOrbits` by `1`. -/
private lemma not_sameCycle_and_numOrbits_mul_swap_of_sameCycle {D : Type*} [Fintype D]
    [DecidableEq D] (π : Perm D) {a b : D} (hab : a ≠ b) (hsame : π.SameCycle a b) :
    ¬ (π * Equiv.swap a b).SameCycle a b ∧
      numOrbits (π * Equiv.swap a b) = numOrbits π + 1 := by
  classical
  let π' : Perm D := π * Equiv.swap a b
  obtain ⟨k, hk_pos, hk_eq, hk_min⟩ := exists_min_pos_pow_eq hsame
  obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := exists_min_pos_pow_eq hsame.symm
  have hk_ne := pow_ne_of_lt_min hk_eq hk_min
  have hm_ne := pow_ne_of_lt_min hm_eq hm_min
  -- Arc A = {(π^i) a | 1 ≤ i ≤ k} (contains b = (π^k) a)
  -- Arc B = {(π^j) b | 1 ≤ j ≤ m} (contains a = (π^m) b)
  have hπ'_arcA : ∀ i : ℕ, 1 ≤ i → i ≤ k → (π' ^ i) b = (π ^ i) a := by
    intro i hi1 hik
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hi0 : i = 0
      · subst hi0
        simp [π', Perm.mul_apply, Equiv.swap_apply_right]
      · have hprev := ih (by omega) (by omega)
        have hne_a : (π ^ i) a ≠ a := (hk_ne i (by omega) (by omega)).1
        have hne_b : (π ^ i) a ≠ b := (hk_ne i (by omega) (by omega)).2
        rw [pow_succ', Perm.mul_apply, hprev]
        simp [π', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b, pow_succ']
  have hπ'_arcB : ∀ j : ℕ, 1 ≤ j → j ≤ m → (π' ^ j) a = (π ^ j) b := by
    intro j hj1 hjm
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0
        simp [π', Perm.mul_apply, Equiv.swap_apply_left]
      · have hprev := ih (by omega) (by omega)
        have hne_b : (π ^ j) b ≠ b := (hm_ne j (by omega) (by omega)).1
        have hne_a : (π ^ j) b ≠ a := (hm_ne j (by omega) (by omega)).2
        rw [pow_succ', Perm.mul_apply, hprev]
        simp [π', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b, pow_succ']
  -- π'^k b = b and π'^m a = a
  have hπ'_k_b : (π' ^ k) b = b := by rw [hπ'_arcA k hk_pos le_rfl, hk_eq]
  have hπ'_m_a : (π' ^ m) a = a := by rw [hπ'_arcB m hm_pos le_rfl, hm_eq]
  -- Every power of π' applied to a lies in {(π^j) b | 1 ≤ j ≤ m}
  have hπ'_pow_a : ∀ n : ℕ, ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ (π' ^ n) a = (π ^ j) b := by
    intro n
    have hrem : (π' ^ n) a = (π' ^ (n % m)) a := by
      have hdiv := Nat.div_add_mod n m
      have hpow : ∀ q : ℕ, (π' ^ (m * q)) a = a := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hπ'_m_a, ih]
      conv_lhs => rw [← hdiv, add_comm, pow_add, Perm.mul_apply, hpow]
    by_cases h0 : n % m = 0
    · refine ⟨m, hm_pos, le_rfl, ?_⟩
      rw [hrem, h0, pow_zero, Perm.coe_one, id_eq, hm_eq]
    · have hlt : n % m < m := Nat.mod_lt n hm_pos
      refine ⟨n % m, by omega, le_of_lt hlt, ?_⟩
      rw [hrem, hπ'_arcB (n % m) (by omega) (le_of_lt hlt)]
  have hπ'_pow_b : ∀ n : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ (π' ^ n) b = (π ^ i) a := by
    intro n
    have hrem : (π' ^ n) b = (π' ^ (n % k)) b := by
      have hdiv := Nat.div_add_mod n k
      have hpow : ∀ q : ℕ, (π' ^ (k * q)) b = b := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hπ'_k_b, ih]
      conv_lhs => rw [← hdiv, add_comm, pow_add, Perm.mul_apply, hpow]
    by_cases h0 : n % k = 0
    · refine ⟨k, hk_pos, le_rfl, ?_⟩
      rw [hrem, h0, pow_zero, Perm.coe_one, id_eq, hk_eq]
    · have hlt : n % k < k := Nat.mod_lt n hk_pos
      refine ⟨n % k, by omega, le_of_lt hlt, ?_⟩
      rw [hrem, hπ'_arcA (n % k) (by omega) (le_of_lt hlt)]
  -- 1. ¬ π'.SameCycle a b
  have hnot_same : ¬ π'.SameCycle a b := by
    intro h
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat π').mp h
    obtain ⟨j, hj1, hjm, hj_eq⟩ := hπ'_pow_a n
    rw [hn] at hj_eq
    by_cases hjeq : j = m
    · rw [hjeq, hm_eq] at hj_eq
      exact hab hj_eq.symm
    · exact (hm_ne j hj1 (by omega)).1 hj_eq.symm
  refine ⟨hnot_same, ?_⟩
  -- 2. Relate π'-orbits to π-orbits
  -- First: if ¬ π.SameCycle a x, then π'^n x = π^n x for all n
  have houtside : ∀ x : D, ¬ π.SameCycle a x → ∀ n : ℕ, (π' ^ n) x = (π ^ n) x := by
    intro x hx n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      have hne_a : (π ^ n) x ≠ a := fun h => hx ((sameCycle_iff_exists_nat π).mpr ⟨n, h⟩).symm
      have hne_b : (π ^ n) x ≠ b := fun h =>
        hx (hsame.trans ((sameCycle_iff_exists_nat π).mpr ⟨n, h⟩).symm)
      simp [π', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b, pow_succ']
  -- Every x with π.SameCycle a x satisfies π'.SameCycle a x ∨ π'.SameCycle b x
  have hinside : ∀ x : D, π.SameCycle a x → π'.SameCycle a x ∨ π'.SameCycle b x := by
    intro x hx
    obtain ⟨r, hr_pos, hr_eq, _⟩ := exists_min_pos_pow_eq hx
    -- Reduce r modulo k + m
    have hperiod : (π ^ (k + m)) a = a := by
      rw [add_comm, pow_add, Perm.mul_apply, hk_eq, hm_eq]
    have hrem : (π ^ (r % (k + m))) a = x := by
      have hdiv := Nat.div_add_mod r (k + m)
      have hpow : ∀ q : ℕ, (π ^ ((k + m) * q)) a = a := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hperiod, ih]
      rw [← hr_eq]
      conv_rhs => rw [← hdiv, add_comm, pow_add, Perm.mul_apply, hpow]
    set s := r % (k + m)
    have hs_lt : s < k + m := Nat.mod_lt r (by omega)
    by_cases hs0 : s = 0
    · left
      rw [hs0, pow_zero, Perm.coe_one, id_eq] at hrem
      subst hrem
      exact Perm.SameCycle.refl π' a
    · by_cases hsk : s ≤ k
      · right
        rw [sameCycle_iff_exists_nat]
        exact ⟨s, by rw [hπ'_arcA s (by omega) hsk, hrem]⟩
      · left
        rw [sameCycle_iff_exists_nat]
        refine ⟨s - k, ?_⟩
        rw [hπ'_arcB (s - k) (by omega) (by omega), ← hk_eq, ← Perm.mul_apply, ← pow_add,
          Nat.sub_add_cancel (by omega), hrem]
  -- Every π'-sameCycle implies π-sameCycle
  have himp : ∀ x y : D, π'.SameCycle x y → π.SameCycle x y := by
    intro x y hxy
    by_cases hx : π.SameCycle a x
    · rcases hinside x hx with hax | hbx
      · have hay : π'.SameCycle a y := hax.trans hxy
        obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat π').mp hay
        obtain ⟨j, _, _, hj⟩ := hπ'_pow_a n
        rw [hn] at hj
        have hby : π.SameCycle b y := (sameCycle_iff_exists_nat π).mpr ⟨j, hj.symm⟩
        exact hx.symm.trans (hsame.trans hby)
      · have hby : π'.SameCycle b y := hbx.trans hxy
        obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat π').mp hby
        obtain ⟨i, _, _, hi⟩ := hπ'_pow_b n
        rw [hn] at hi
        have hay : π.SameCycle a y := (sameCycle_iff_exists_nat π).mpr ⟨i, hi.symm⟩
        exact hx.symm.trans hay
    · obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat π').mp hxy
      rw [houtside x hx n] at hn
      exact (sameCycle_iff_exists_nat π).mpr ⟨n, hn⟩
  -- Define surjection q : Quotient (sameCycleSetoid π') → Quotient (sameCycleSetoid π)
  let Q' := Quotient (sameCycleSetoid π')
  let Q := Quotient (sameCycleSetoid π)
  let q : Q' → Q := Quotient.lift (Quotient.mk (sameCycleSetoid π)) fun x y hxy =>
    Quotient.sound (himp x y hxy)
  -- Equivalence Q' ≃ Option Q? Even simpler: fiber counting!
  -- Every fiber q⁻¹(y) has card 1 except y = ⟦a⟧ which has card 2 ({⟦a⟧', ⟦b⟧'})
  let qa : Q := Quotient.mk (sameCycleSetoid π) a
  let qa' : Q' := Quotient.mk (sameCycleSetoid π') a
  let qb' : Q' := Quotient.mk (sameCycleSetoid π') b
  have hne_q' : qa' ≠ qb' := fun h => hnot_same (Quotient.exact h)
  have hfib_a : (Finset.univ.filter (fun z : Q' => q z = qa)) = {qa', qb'} := by
    ext z
    induction z using Quotient.ind with | _ x =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, q, qa, qa', qb', Quotient.lift_mk]
    rw [Quotient.eq, Quotient.eq, Quotient.eq]
    change π.SameCycle x a ↔ π'.SameCycle x a ∨ π'.SameCycle x b
    constructor
    · intro h
      rcases hinside x h.symm with h1 | h2
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    · rintro (h1 | h2)
      · exact himp x a h1
      · exact (himp x b h2).trans hsame.symm
  have hfib_ne : ∀ y : Q, y ≠ qa → (Finset.univ.filter (fun z : Q' => q z = y)).card = 1 := by
    intro y hy
    induction y using Quotient.ind with | _ x =>
    have hx_not : ¬ π.SameCycle a x := fun h => hy (Quotient.sound h.symm)
    have hfilt : Finset.univ.filter (fun z : Q' => q z = Quotient.mk (sameCycleSetoid π) x) =
        {Quotient.mk (sameCycleSetoid π') x} := by
      ext z
      induction z using Quotient.ind with | _ w =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, q,
        Quotient.lift_mk]
      rw [Quotient.eq, Quotient.eq]
      change π.SameCycle w x ↔ π'.SameCycle w x
      refine ⟨fun hwx => ?_, fun hwx => himp w x hwx⟩
      have hw_not : ¬ π.SameCycle a w := fun haw => hx_not (haw.trans hwx)
      obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat π).mp hwx
      rw [← houtside w hw_not n] at hn
      exact (sameCycle_iff_exists_nat π').mpr ⟨n, hn⟩
    rw [hfilt, Finset.card_singleton]
  unfold numOrbits
  change Fintype.card Q' = Fintype.card Q + 1
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset Q')) (t := (Finset.univ : Finset Q)) (f := q)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  have hsplit : ∑ y : Q, (Finset.univ.filter (fun z : Q' => q z = y)).card =
      (Finset.univ.filter (fun z : Q' => q z = qa)).card +
        ∑ y ∈ Finset.univ.erase qa, (Finset.univ.filter (fun z : Q' => q z = y)).card :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ qa)).symm
  rw [hsum, hsplit, hfib_a, Finset.card_pair hne_q']
  have hrest : ∑ y ∈ Finset.univ.erase qa, (Finset.univ.filter (fun z : Q' => q z = y)).card =
      (Finset.univ.erase qa).card := by
    rw [Finset.sum_congr rfl fun y hy => hfib_ne y (Finset.mem_erase.mp hy).1]
    simp
  rw [hrest, Finset.card_erase_of_mem (Finset.mem_univ qa), Finset.card_univ]
  have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨qa⟩
  omega

/-- Merging lemma: multiplying `π` by `swap a b` where `a, b` are in different cycles merges
their two cycles into one (`numOrbits (π * swap a b) + 1 = numOrbits π` and
`(π * swap a b).SameCycle a b`). -/
private lemma sameCycle_and_numOrbits_mul_swap_of_not_sameCycle {D : Type*} [Fintype D]
    [DecidableEq D] (π : Perm D) {a b : D} (hnot : ¬ π.SameCycle a b) :
    (π * Equiv.swap a b).SameCycle a b ∧
      numOrbits (π * Equiv.swap a b) + 1 = numOrbits π := by
  have hab : a ≠ b := fun h => hnot (h ▸ Perm.SameCycle.refl π a)
  let π' : Perm D := π * Equiv.swap a b
  -- Show π'.SameCycle b a by walking around the π-cycle of a
  obtain ⟨k, hk_pos, hk_eq, hk_min⟩ := exists_min_pos_pow_eq (Perm.SameCycle.refl π a)
  have hwalk : ∀ i : ℕ, 1 ≤ i → i ≤ k → (π' ^ i) b = (π ^ i) a := by
    intro i hi1 hik
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hi0 : i = 0
      · subst hi0
        simp [π', Perm.mul_apply, Equiv.swap_apply_right]
      · have hprev := ih (by omega) (by omega)
        have hne_a : (π ^ i) a ≠ a := hk_min i (by omega) (by omega)
        have hne_b : (π ^ i) a ≠ b := fun h =>
          hnot ((sameCycle_iff_exists_nat π).mpr ⟨i, h⟩)
        rw [pow_succ', Perm.mul_apply, hprev]
        simp [π', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b, pow_succ']
  have hsame' : π'.SameCycle a b :=
    ((sameCycle_iff_exists_nat π').mpr ⟨k, by rw [hwalk k hk_pos le_rfl, hk_eq]⟩).symm
  have hback := (not_sameCycle_and_numOrbits_mul_swap_of_sameCycle π' hab hsame').2
  have hinv : π' * Equiv.swap a b = π := by
    simp [π', mul_assoc]
  rw [hinv] at hback
  exact ⟨hsame', hback.symm⟩

private lemma numOrbits_conj {D D' : Type*} [Fintype D] [Fintype D']
    (π : Perm D) (e : D ≃ D') :
    numOrbits (e.symm.trans (π.trans e)) = numOrbits π := by
  classical
  let π' : Perm D' := e.symm.trans (π.trans e)
  have hsame : ∀ x y : D, π'.SameCycle (e x) (e y) ↔ π.SameCycle x y := by
    intro x y
    rw [sameCycle_iff_exists_nat, sameCycle_iff_exists_nat]
    have hpow : ∀ n : ℕ, (π' ^ n) (e x) = e ((π ^ n) x) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => simp [pow_succ', Perm.mul_apply, ih, π']
    constructor
    · rintro ⟨n, hn⟩
      rw [hpow n] at hn
      exact ⟨n, e.injective hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [hpow n, hn]⟩
  let f : Quotient (sameCycleSetoid π) ≃ Quotient (sameCycleSetoid π') :=
    { toFun := Quotient.lift (fun x => Quotient.mk (sameCycleSetoid π') (e x)) fun x y h =>
        Quotient.sound ((hsame x y).mpr h)
      invFun := Quotient.lift (fun x' => Quotient.mk (sameCycleSetoid π) (e.symm x')) fun x' y' h => by
        change π'.SameCycle x' y' at h
        exact Quotient.sound ((hsame (e.symm x') (e.symm y')).mp (by simpa using h))
      left_inv := fun q => by
        induction q using Quotient.ind with | _ x => simp
      right_inv := fun q => by
        induction q using Quotient.ind with | _ x' => simp }
  unfold numOrbits
  exact (Fintype.card_congr f).symm

private lemma numOrbits_sumCongr {D₁ D₂ : Type*} [Fintype D₁] [Fintype D₂]
    (π₁ : Perm D₁) (π₂ : Perm D₂) :
    numOrbits (Equiv.sumCongr π₁ π₂) = numOrbits π₁ + numOrbits π₂ := by
  classical
  let π : Perm (D₁ ⊕ D₂) := Equiv.sumCongr π₁ π₂
  have hpow_l : ∀ (n : ℕ) (x : D₁), (π ^ n) (Sum.inl x) = Sum.inl ((π₁ ^ n) x) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ', Perm.mul_apply, ih, π]
  have hpow_r : ∀ (n : ℕ) (y : D₂), (π ^ n) (Sum.inr y) = Sum.inr ((π₂ ^ n) y) := by
    intro n y
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ', Perm.mul_apply, ih, π]
  let f : Quotient (sameCycleSetoid π₁) ⊕ Quotient (sameCycleSetoid π₂) ≃
      Quotient (sameCycleSetoid π) :=
    { toFun := Sum.elim
        (Quotient.lift (fun x => Quotient.mk (sameCycleSetoid π) (Sum.inl x)) fun x y h => by
          apply Quotient.sound
          obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat π₁).mp h
          exact (sameCycle_iff_exists_nat π).mpr ⟨n, by rw [hpow_l, hn]⟩)
        (Quotient.lift (fun x => Quotient.mk (sameCycleSetoid π) (Sum.inr x)) fun x y h => by
          apply Quotient.sound
          obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat π₂).mp h
          exact (sameCycle_iff_exists_nat π).mpr ⟨n, by rw [hpow_r, hn]⟩)
      invFun := Quotient.lift
        (Sum.elim (fun x => Sum.inl (Quotient.mk (sameCycleSetoid π₁) x))
          (fun y => Sum.inr (Quotient.mk (sameCycleSetoid π₂) y))) fun a b h => by
        obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat π).mp h
        cases a with
        | inl x =>
          rw [hpow_l] at hn
          cases b with
          | inl x' =>
            simp only [Sum.elim_inl, Sum.inl.injEq] at hn ⊢
            exact Quotient.sound ((sameCycle_iff_exists_nat π₁).mpr ⟨n, hn⟩)
          | inr y' => exact absurd hn (by simp)
        | inr y =>
          rw [hpow_r] at hn
          cases b with
          | inl x' => exact absurd hn (by simp)
          | inr y' =>
            simp only [Sum.elim_inr, Sum.inr.injEq] at hn ⊢
            exact Quotient.sound ((sameCycle_iff_exists_nat π₂).mpr ⟨n, hn⟩)
      left_inv := fun q => by
        cases q with
        | inl q₁ => induction q₁ using Quotient.ind with | _ x => rfl
        | inr q₂ => induction q₂ using Quotient.ind with | _ y => rfl
      right_inv := fun q => by
        induction q using Quotient.ind with | _ x =>
        cases x <;> rfl }
  unfold numOrbits
  rw [← Fintype.card_sum]
  exact (Fintype.card_congr f).symm

private lemma numOrbits_one_fin2 : numOrbits (1 : Perm (Fin 2)) = 2 := by
  classical
  unfold numOrbits
  have heq : Fintype.card (Quotient (sameCycleSetoid (1 : Perm (Fin 2)))) = Fintype.card (Fin 2) := by
    refine Fintype.card_congr
      { toFun := Quotient.lift id fun a b h => by
          obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat (1 : Perm (Fin 2))).mp h
          simpa using hn
        invFun := Quotient.mk (sameCycleSetoid (1 : Perm (Fin 2)))
        left_inv := fun q => by induction q using Quotient.ind with | _ x => rfl
        right_inv := fun _ => rfl }
  simpa using heq

private lemma numOrbits_swap_fin2 : numOrbits (Equiv.swap (0 : Fin 2) 1) = 1 := by
  classical
  have h := (not_sameCycle_and_numOrbits_mul_swap_of_sameCycle (Equiv.swap (0 : Fin 2) 1)
    (a := (0 : Fin 2)) (b := 1) (by decide)
    (by rw [sameCycle_iff_exists_nat]; exact ⟨1, by decide⟩)).2
  have h1 : Equiv.swap (0 : Fin 2) 1 * Equiv.swap (0 : Fin 2) 1 = 1 := by ext x; fin_cases x <;> decide
  rw [h1, numOrbits_one_fin2] at h
  omega

private lemma swap_mul_involution {D : Type*} [DecidableEq D] (α : Perm D)
    (hα : α * α = 1) (a b : D) :
    Equiv.swap a b * α = α * Equiv.swap (α a) (α b) := by
  ext x
  have hαα : ∀ d, α (α d) = d := fun d => congrArg (fun f : Perm D => f d) hα
  simp only [Perm.mul_apply]
  by_cases h1 : α x = a
  · have hx : x = α a := by rw [← h1, hαα]
    rw [h1, hx, Equiv.swap_apply_left, Equiv.swap_apply_left, hαα]
  · by_cases h2 : α x = b
    · have hx : x = α b := by rw [← h2, hαα]
      rw [h2, hx, Equiv.swap_apply_right, Equiv.swap_apply_right, hαα]
    · have hx1 : x ≠ α a := fun h => h1 (by rw [h, hαα])
      have hx2 : x ≠ α b := fun h => h2 (by rw [h, hαα])
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]

private lemma not_sameCycle_sumCongr_inl_inr {D₁ D₂ : Type*} [Fintype D₁] [Fintype D₂]
    (π₁ : Perm D₁) (π₂ : Perm D₂) (x : D₁) (y : D₂) :
    ¬ Perm.SameCycle (Equiv.sumCongr π₁ π₂) (Sum.inl x) (Sum.inr y) := by
  rw [sameCycle_iff_exists_nat]
  rintro ⟨n, hn⟩
  have hpow : ∀ k : ℕ, ((Equiv.sumCongr π₁ π₂) ^ k) (Sum.inl x) = Sum.inl ((π₁ ^ k) x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ', Perm.mul_apply, ih]
  rw [hpow n] at hn
  exact absurd hn (by simp)

private lemma addLeaf_euler {D : Type*} [Fintype D] [DecidableEq D] (M : Map D) (d₀ : D) :
    ((M.addLeaf d₀).numVertices : ℤ) - (M.addLeaf d₀).numEdges + (M.addLeaf d₀).numFaces =
      (M.numVertices : ℤ) - M.numEdges + M.numFaces := by
  have hV : (M.addLeaf d₀).numVertices = M.numVertices + 1 := by
    unfold Map.numVertices Map.addLeaf extendPermFix
    dsimp only
    have hnot := not_sameCycle_sumCongr_inl_inr M.σ (1 : Perm (Fin 2)) d₀ 0
    have hmerge := (sameCycle_and_numOrbits_mul_swap_of_not_sameCycle
      (Equiv.sumCongr M.σ (1 : Perm (Fin 2))) hnot).2
    rw [numOrbits_sumCongr, numOrbits_one_fin2] at hmerge
    omega
  have hE : (M.addLeaf d₀).numEdges = M.numEdges + 1 := by
    unfold Map.numEdges Map.addLeaf extendInvolution
    rw [numOrbits_sumCongr, numOrbits_swap_fin2]
  have hF : (M.addLeaf d₀).numFaces = M.numFaces := by
    unfold Map.numFaces Map.face Map.addLeaf
    dsimp only
    rw [mul_assoc, swap_mul_involution (extendInvolution M.α) (M.addLeaf d₀).α_involution,
      ← mul_assoc]
    have hbase : extendPermFix M.σ * extendInvolution M.α =
        Equiv.sumCongr M.face (Equiv.swap (0 : Fin 2) 1) := by
      ext x; cases x with
      | inl d => rfl
      | inr i => fin_cases i <;> simp [extendPermFix, extendInvolution]
    have hα1 : extendInvolution M.α (Sum.inl d₀) = Sum.inl (M.α d₀) := rfl
    have hα2 : extendInvolution M.α (Sum.inr 0) = Sum.inr 1 := by simp [extendInvolution]
    rw [hbase, hα1, hα2]
    have hnot := not_sameCycle_sumCongr_inl_inr M.face (Equiv.swap (0 : Fin 2) 1) (M.α d₀) 1
    have hmerge := (sameCycle_and_numOrbits_mul_swap_of_not_sameCycle
      (Equiv.sumCongr M.face (Equiv.swap (0 : Fin 2) 1)) hnot).2
    rw [numOrbits_sumCongr, numOrbits_swap_fin2] at hmerge
    change numOrbits (Equiv.sumCongr M.face (Equiv.swap (0 : Fin 2) 1) *
      Equiv.swap (Sum.inl (M.α d₀)) (Sum.inr 1)) = numOrbits M.face
    omega
  omega

private lemma addChord_euler {D : Type*} [Fintype D] [DecidableEq D] (M : Map D) {d₁ d₂ : D}
    (hsame : M.face.SameCycle (M.α d₁) (M.α d₂)) :
    ((M.addChord d₁ d₂).numVertices : ℤ) - (M.addChord d₁ d₂).numEdges + (M.addChord d₁ d₂).numFaces =
      (M.numVertices : ℤ) - M.numEdges + M.numFaces := by
  have hV : (M.addChord d₁ d₂).numVertices = M.numVertices := by
    unfold Map.numVertices Map.addChord extendPermFix
    let σ₁ : Perm (D ⊕ Fin 2) :=
      Equiv.sumCongr M.σ (1 : Perm (Fin 2)) * Equiv.swap (Sum.inl d₁) (Sum.inr 0)
    have hnot1 := not_sameCycle_sumCongr_inl_inr M.σ (1 : Perm (Fin 2)) d₁ 0
    have hm1 := (sameCycle_and_numOrbits_mul_swap_of_not_sameCycle
      (Equiv.sumCongr M.σ (1 : Perm (Fin 2))) hnot1).2
    rw [numOrbits_sumCongr, numOrbits_one_fin2] at hm1
    -- Sum.inr 1 is still fixed by σ₁, so it cannot be in the same cycle as Sum.inl d₂
    have hfix1 : σ₁ (Sum.inr 1) = Sum.inr 1 := by
      simp [σ₁, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    have hnot2 : ¬ σ₁.SameCycle (Sum.inl d₂) (Sum.inr 1) := by
      rw [sameCycle_iff_exists_nat]
      rintro ⟨n, hn⟩
      have hfix_pow : ∀ k : ℕ, (σ₁ ^ k) (Sum.inr 1) = Sum.inr 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hfix1]
      have hsymm := (sameCycle_iff_exists_nat σ₁).mp ((sameCycle_iff_exists_nat σ₁).mpr ⟨n, hn⟩).symm
      obtain ⟨k, hk⟩ := hsymm
      rw [hfix_pow k] at hk
      exact absurd hk (by simp)
    have hm2 := (sameCycle_and_numOrbits_mul_swap_of_not_sameCycle σ₁ hnot2).2
    have hm1' : numOrbits σ₁ + 1 = numOrbits M.σ + 2 := hm1
    change numOrbits (σ₁ * Equiv.swap (Sum.inl d₂) (Sum.inr 1)) = numOrbits M.σ
    omega
  have hE : (M.addChord d₁ d₂).numEdges = M.numEdges + 1 := by
    unfold Map.numEdges Map.addChord extendInvolution
    rw [numOrbits_sumCongr, numOrbits_swap_fin2]
  have hF : (M.addChord d₁ d₂).numFaces = M.numFaces + 1 := by
    unfold Map.numFaces Map.face Map.addChord
    dsimp only
    have hα_inv := (M.addChord d₁ d₂).α_involution
    rw [mul_assoc, swap_mul_involution (extendInvolution M.α) hα_inv, ← mul_assoc,
      mul_assoc (extendPermFix M.σ), swap_mul_involution (extendInvolution M.α) hα_inv,
      ← mul_assoc]
    have hbase : extendPermFix M.σ * extendInvolution M.α =
        Equiv.sumCongr M.face (Equiv.swap (0 : Fin 2) 1) := by
      ext x; cases x with
      | inl d => rfl
      | inr i => fin_cases i <;> simp [extendPermFix, extendInvolution]
    have hαd₁ : extendInvolution M.α (Sum.inl d₁) = Sum.inl (M.α d₁) := rfl
    have hαd₂ : extendInvolution M.α (Sum.inl d₂) = Sum.inl (M.α d₂) := rfl
    have hα0 : extendInvolution M.α (Sum.inr 0) = Sum.inr 1 := by simp [extendInvolution]
    have hα1 : extendInvolution M.α (Sum.inr 1) = Sum.inr 0 := by simp [extendInvolution]
    rw [hbase, hαd₁, hαd₂, hα0, hα1]
    let φ₀ : Perm (D ⊕ Fin 2) := Equiv.sumCongr M.face (Equiv.swap (0 : Fin 2) 1)
    let φ₁ : Perm (D ⊕ Fin 2) := φ₀ * Equiv.swap (Sum.inl (M.α d₁)) (Sum.inr 1)
    have hnot1 := not_sameCycle_sumCongr_inl_inr M.face (Equiv.swap (0 : Fin 2) 1) (M.α d₁) 1
    have hmerge1 := sameCycle_and_numOrbits_mul_swap_of_not_sameCycle φ₀ hnot1
    have hF1 : numOrbits φ₁ = numOrbits M.face := by
      have hm : numOrbits φ₁ + 1 = numOrbits φ₀ := hmerge1.2
      rw [numOrbits_sumCongr, numOrbits_swap_fin2] at hm
      omega
    -- Show φ₁.SameCycle (Sum.inl (M.α d₂)) (Sum.inr 0)
    -- Both Sum.inl (M.α d₂) and Sum.inr 0 are in the same φ₁-cycle as Sum.inl (M.α d₁)!
    have hsame_01 : φ₁.SameCycle (Sum.inr 0) (Sum.inr 1) := by
      -- φ₁ (Sum.inr 0) = φ₀ (Sum.inr 0) = Sum.inr 1
      rw [sameCycle_iff_exists_nat]
      refine ⟨1, ?_⟩
      simp only [pow_one, φ₁, φ₀, Perm.mul_apply]
      have hne1 : (Sum.inr 0 : D ⊕ Fin 2) ≠ Sum.inl (M.α d₁) := by simp
      have hne2 : (Sum.inr 0 : D ⊕ Fin 2) ≠ Sum.inr 1 := by simp
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      simp
    have hsame_d1_d2 : φ₁.SameCycle (Sum.inl (M.α d₁)) (Sum.inl (M.α d₂)) := by
      -- Walk along M.face from M.α d₁ to M.α d₂ using minimal positive steps
      by_cases heq : M.α d₁ = M.α d₂
      · rw [heq]
      · obtain ⟨k, hk_pos, hk_eq, hk_min⟩ := exists_min_pos_pow_eq hsame
        have hk_ne := pow_ne_of_lt_min hk_eq hk_min
        -- In φ₁: φ₁ (Sum.inr 1) = φ₀ (Sum.inl (M.α d₁)) = Sum.inl (M.face (M.α d₁))
        -- and for 1 ≤ i < k, (M.face ^ i) (M.α d₁) ≠ M.α d₁, so φ₁ acts as M.face!
        have hwalk : ∀ i : ℕ, 1 ≤ i → i ≤ k →
            (φ₁ ^ i) (Sum.inr 1) = Sum.inl ((M.face ^ i) (M.α d₁)) := by
          intro i hi1 hik
          induction i with
          | zero => omega
          | succ i ih =>
            by_cases hi0 : i = 0
            · subst hi0
              simp [φ₁, φ₀, Perm.mul_apply, Equiv.swap_apply_right]
            · have hprev := ih (by omega) (by omega)
              have hne_d1 : (M.face ^ i) (M.α d₁) ≠ M.α d₁ := (hk_ne i (by omega) (by omega)).1
              rw [pow_succ', Perm.mul_apply, hprev]
              have h1 : (Sum.inl ((M.face ^ i) (M.α d₁)) : D ⊕ Fin 2) ≠ Sum.inl (M.α d₁) := by
                simpa using hne_d1
              have h2 : (Sum.inl ((M.face ^ i) (M.α d₁)) : D ⊕ Fin 2) ≠ Sum.inr 1 := by simp
              simp [φ₁, φ₀, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, pow_succ']
        have h1_to_d2 : φ₁.SameCycle (Sum.inr 1) (Sum.inl (M.α d₂)) :=
          (sameCycle_iff_exists_nat φ₁).mpr ⟨k, by rw [hwalk k hk_pos le_rfl, hk_eq]⟩
        exact hmerge1.1.trans h1_to_d2
    have hsame_final : φ₁.SameCycle (Sum.inl (M.α d₂)) (Sum.inr 0) :=
      hsame_d1_d2.symm.trans (hmerge1.1.trans hsame_01.symm)
    have hsplit := (not_sameCycle_and_numOrbits_mul_swap_of_sameCycle φ₁ (by simp) hsame_final).2
    change numOrbits (φ₁ * Equiv.swap (Sum.inl (M.α d₂)) (Sum.inr 0)) = numOrbits M.face + 1
    rw [hsplit, hF1]
  omega

private lemma sum_orbitSize_eq_card {D : Type*} [Fintype D] (π : Perm D)
    [DecidableRel π.SameCycle] [Fintype (Quotient (sameCycleSetoid π))]
    [DecidableEq (Quotient (sameCycleSetoid π))] :
    ∑ q : Quotient (sameCycleSetoid π),
      (Finset.univ.filter (fun x : D => Quotient.mk (sameCycleSetoid π) x = q)).card =
      Fintype.card D := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset D))
    (t := (Finset.univ : Finset (Quotient (sameCycleSetoid π))))
    (f := Quotient.mk (sameCycleSetoid π))
    (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

private lemma fiber_card_eq_orbitSize {D : Type*} [Fintype D] (π : Perm D) (d : D)
    [DecidableEq (Quotient (sameCycleSetoid π))] :
    (Finset.univ.filter (fun x : D =>
      Quotient.mk (sameCycleSetoid π) x = Quotient.mk (sameCycleSetoid π) d)).card =
      orbitSize π d := by
  classical
  unfold orbitSize
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Quotient.eq]
  change π.SameCycle x d ↔ π.SameCycle d x
  exact ⟨fun h => h.symm, fun h => h.symm⟩

end OrbitAlgebra

end CombinatorialMap

public section

namespace CombinatorialMap

/-- **Euler's polyhedron theorem (Euler's formula)**: for every planar combinatorial map `M`,
`(M.numVertices : ℤ) - M.numEdges + M.numFaces = 2`. -/
theorem Map.IsPlanar.euler_formula {D : Type} [Fintype D] {M : Map D} (h : M.IsPlanar) :
    (M.numVertices : ℤ) - M.numEdges + M.numFaces = 2 := by
  induction h with
  | singleEdge =>
    have hV : Map.singleEdge.numVertices = 2 := numOrbits_one_fin2
    have hE : Map.singleEdge.numEdges = 1 := numOrbits_swap_fin2
    have hF : Map.singleEdge.numFaces = 1 := by
      unfold Map.numFaces Map.face Map.singleEdge
      simpa using numOrbits_swap_fin2
    omega
  | addLeaf _ d₀ ih =>
    rw [addLeaf_euler, ih]
  | addChord _ hsame ih =>
    rw [addChord_euler _ hsame, ih]
  | @mapEquiv D₁ D₂ _ _ M' _ e ih =>
    have hV : (M'.mapEquiv e).numVertices = M'.numVertices := numOrbits_conj M'.σ e
    have hE : (M'.mapEquiv e).numEdges = M'.numEdges := numOrbits_conj M'.α e
    have hF : (M'.mapEquiv e).numFaces = M'.numFaces := by
      have hface : (M'.mapEquiv e).face = e.symm.trans (M'.face.trans e) := by
        ext x
        simp [Map.face, Map.mapEquiv, Perm.mul_apply]
      unfold Map.numFaces
      rw [hface]
      exact numOrbits_conj M'.face e
    rw [hV, hE, hF, ih]

/-- Every edge of a combinatorial map consists of exactly two darts: `2 * M.numEdges = |D|`. -/
theorem Map.two_mul_numEdges_eq_card {D : Type*} [Fintype D] (M : Map D) :
    2 * M.numEdges = Fintype.card D := by
  classical
  have hαα : ∀ d : D, M.α (M.α d) = d := fun d => congrArg (fun f : Perm D => f d) M.α_involution
  have horb : ∀ d : D, orbitSize M.α d = 2 := by
    intro d
    unfold orbitSize
    have hfilt : Finset.univ.filter (fun x : D => M.α.SameCycle d x) = {d, M.α d} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [sameCycle_iff_exists_nat]
      have hpow : ∀ n : ℕ, (M.α ^ n) d = if Even n then d else M.α d := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply, ih]
          rcases Nat.even_or_odd n with hev | hodd
          · have hnot : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hev.add_one
            simp [hev, hnot]
          · have hev1 : Even (n + 1) := hodd.add_one
            have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
            simp [hev1, hnot, hαα]
      constructor
      · rintro ⟨n, rfl⟩
        rw [hpow n]
        split_ifs <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, by simp⟩
    rw [hfilt, Finset.card_pair (M.α_no_fixed d).symm]
  have hsum := sum_orbitSize_eq_card M.α
  have hconst : ∀ q : Quotient (sameCycleSetoid M.α),
      (Finset.univ.filter (fun x : D => Quotient.mk (sameCycleSetoid M.α) x = q)).card = 2 := by
    intro q
    induction q using Quotient.ind with | _ d =>
    rw [fiber_card_eq_orbitSize, horb d]
  rw [Finset.sum_congr rfl fun q _ => hconst q, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm] at hsum
  exact hsum

/-- Lower bound on total darts from minimum face length: if every face has length at least `k`,
then `k * M.numFaces ≤ 2 * M.numEdges`. -/
theorem Map.mul_numFaces_le_two_mul_numEdges {D : Type*} [Fintype D] (M : Map D) {k : ℕ}
    (hface : ∀ d : D, k ≤ orbitSize M.face d) :
    k * M.numFaces ≤ 2 * M.numEdges := by
  classical
  rw [M.two_mul_numEdges_eq_card, ← sum_orbitSize_eq_card M.face]
  calc
    k * M.numFaces = ∑ _ : Quotient (sameCycleSetoid M.face), k := by
      unfold Map.numFaces numOrbits
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ q : Quotient (sameCycleSetoid M.face),
          (Finset.univ.filter (fun x : D => Quotient.mk (sameCycleSetoid M.face) x = q)).card := by
      refine Finset.sum_le_sum fun q _ => ?_
      induction q using Quotient.ind with | _ d =>
      rw [fiber_card_eq_orbitSize]
      exact hface d

/-- **Planar graph edge bound**: for any planar combinatorial map with all faces of length at
least `3` (e.g. any simple planar graph on `≥ 3` vertices), `M.numEdges ≤ 3 * M.numVertices - 6`. -/
theorem Map.IsPlanar.edge_le_three_mul_vertex_sub_six {D : Type} [Fintype D] {M : Map D}
    (h : M.IsPlanar) (hface : ∀ d : D, 3 ≤ orbitSize M.face d) :
    M.numEdges + 6 ≤ 3 * M.numVertices := by
  have heuler := h.euler_formula
  have h3F := M.mul_numFaces_le_two_mul_numEdges hface
  omega

/-- **Triangle-free planar graph edge bound**: for any planar combinatorial map with all faces of
length at least `4`, `M.numEdges + 4 ≤ 2 * M.numVertices`. -/
theorem Map.IsPlanar.edge_le_two_mul_vertex_sub_four {D : Type} [Fintype D] {M : Map D}
    (h : M.IsPlanar) (hface : ∀ d : D, 4 ≤ orbitSize M.face d) :
    M.numEdges + 4 ≤ 2 * M.numVertices := by
  have heuler := h.euler_formula
  have h4F := M.mul_numFaces_le_two_mul_numEdges hface
  omega

/-- **Minimum degree ≤ 5 in planar graphs**: every planar combinatorial map with all faces of
length at least `3` has a vertex of degree at most `5`. -/
theorem Map.IsPlanar.exists_vertex_degree_le_five {D : Type} [Fintype D] {M : Map D}
    (h : M.IsPlanar) (hface : ∀ d : D, 3 ≤ orbitSize M.face d) :
    ∃ d : D, orbitSize M.σ d ≤ 5 := by
  classical
  by_contra hall
  push Not at hall
  have h6 : ∀ d : D, 6 ≤ orbitSize M.σ d := fun d => hall d
  have h6V : 6 * M.numVertices ≤ 2 * M.numEdges := by
    rw [M.two_mul_numEdges_eq_card, ← sum_orbitSize_eq_card M.σ]
    calc
      6 * M.numVertices = ∑ _ : Quotient (sameCycleSetoid M.σ), 6 := by
        unfold Map.numVertices numOrbits
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ q : Quotient (sameCycleSetoid M.σ),
            (Finset.univ.filter (fun x : D => Quotient.mk (sameCycleSetoid M.σ) x = q)).card := by
        refine Finset.sum_le_sum fun q _ => ?_
        induction q using Quotient.ind with | _ d =>
        rw [fiber_card_eq_orbitSize]
        exact h6 d
  have hedge := h.edge_le_three_mul_vertex_sub_six hface
  omega

end CombinatorialMap

end
