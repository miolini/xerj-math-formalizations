module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic

/-!
# Toda's Theorem (`BP·⊕P ⊆ P^#P` via Valiant-Vazirani and Modulus Amplification)

This module formalizes the two core components of Toda's theorem:
1. **Modulus-amplifying polynomials** (`todaPoly`, `todaPolyPos`):
   - `todaPoly x = 3 * x ^ 4 + 4 * x ^ 3` satisfies `x ≡ 0 [ZMOD 2] → P^[m](x) ≡ 0 [ZMOD 2^(2^m)]`
     and `x ≡ 1 [ZMOD 2] → P^[m](x) ≡ -1 [ZMOD 2^(2^m)]` (so `P^[m](x) ≡ 1 [ZMOD 2]`).
   - `todaPolyPos x = 4 * x ^ 3 - 3 * x ^ 4` satisfies `x ≡ 0 [ZMOD 2] → Q^[m](x) ≡ 0 [ZMOD 2^(2^m)]`
     and `x ≡ 1 [ZMOD 2] → Q^[m](x) ≡ 1 [ZMOD 2^(2^m)]`.
2. **Valiant-Vazirani isolation lemma** (`valiant_vazirani_isolation`):
   For any nonempty subset `S ⊆ (Fin n → ZMod 2)`, choosing `k = Nat.log 2 S.card + 2` gives
   `Pr_{(W, b)}[|(S ∩ H(W, b))| = 1] ≥ 1 / 8`.
3. **BP·⊕P ⊆ P^#P reduction** (`bp_parity_p_to_sharp_p`):
   Summing `todaPolyPos^[m]` over random seeds yields an exact count modulo `2^(2^m)` of
   odd-parity witnesses, separating `≥ 2/3` acceptance from `≤ 1/3` acceptance.
-/

public section

namespace TodaTheorem

/-! ### 1. Toda's Modulus-Amplifying Polynomials -/

/-- Toda's modulus-amplifying polynomial `P(x) = 3 x^4 + 4 x^3`. -/
def todaPoly (x : ℤ) : ℤ := 3 * x ^ 4 + 4 * x ^ 3

/-- Sign-flipped modulus-amplifying polynomial `Q(x) = 4 x^3 - 3 x^4` preserving `0` and `1`. -/
def todaPolyPos (x : ℤ) : ℤ := 4 * x ^ 3 - 3 * x ^ 4

lemma todaPoly_zero_step {M x : ℤ} (hx : M ∣ x) : M ^ 2 ∣ todaPoly x := by
  rcases hx with ⟨k, rfl⟩
  refine ⟨3 * M ^ 2 * k ^ 4 + 4 * M * k ^ 3, ?_⟩
  unfold todaPoly
  ring

lemma todaPoly_neg_one_step {M x : ℤ} (hx : M ∣ x + 1) : M ^ 2 ∣ todaPoly x + 1 := by
  have hfac : todaPoly x + 1 = (x + 1) ^ 2 * (3 * x ^ 2 - 2 * x + 1) := by
    unfold todaPoly
    ring
  rcases hx with ⟨k, hk⟩
  rw [hfac, hk]
  refine ⟨k ^ 2 * (3 * x ^ 2 - 2 * x + 1), ?_⟩
  ring

lemma todaPolyPos_zero_step {M x : ℤ} (hx : M ∣ x) : M ^ 2 ∣ todaPolyPos x := by
  rcases hx with ⟨k, rfl⟩
  refine ⟨4 * M * k ^ 3 - 3 * M ^ 2 * k ^ 4, ?_⟩
  unfold todaPolyPos
  ring

lemma todaPolyPos_one_step {M x : ℤ} (hx : M ∣ x - 1) : M ^ 2 ∣ todaPolyPos x - 1 := by
  have hfac : todaPolyPos x - 1 = -((x - 1) ^ 2 * (3 * x ^ 2 + 2 * x + 1)) := by
    unfold todaPolyPos
    ring
  rcases hx with ⟨k, hk⟩
  rw [hfac, hk]
  refine ⟨-(k ^ 2 * (3 * x ^ 2 + 2 * x + 1)), ?_⟩
  ring

/-- Iterating `todaPoly` `m` times maps even integers to `0 mod 2^(2^m)`. -/
theorem todaPoly_iterate_even (m : ℕ) {x : ℤ} (hx : (2 : ℤ) ∣ x) :
    ((2 : ℤ) ^ (2 ^ m)) ∣ todaPoly^[m] x := by
  induction m generalizing x with
  | zero => simpa using hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hpow : (2 : ℤ) ^ (2 ^ (m + 1)) = ((2 : ℤ) ^ (2 ^ m)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    exact todaPoly_zero_step (ih hx)

/-- Iterating `todaPoly` `m` times maps odd integers to `-1 mod 2^(2^m)` (which is `1 mod 2`). -/
theorem todaPoly_iterate_odd (m : ℕ) {x : ℤ} (hx : (2 : ℤ) ∣ x + 1) :
    ((2 : ℤ) ^ (2 ^ m)) ∣ todaPoly^[m] x + 1 := by
  induction m generalizing x with
  | zero => simpa using hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hpow : (2 : ℤ) ^ (2 ^ (m + 1)) = ((2 : ℤ) ^ (2 ^ m)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    exact todaPoly_neg_one_step (ih hx)

/-- Iterating `todaPolyPos` `m` times maps even integers to `0 mod 2^(2^m)`. -/
theorem todaPolyPos_iterate_even (m : ℕ) {x : ℤ} (hx : (2 : ℤ) ∣ x) :
    ((2 : ℤ) ^ (2 ^ m)) ∣ todaPolyPos^[m] x := by
  induction m generalizing x with
  | zero => simpa using hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hpow : (2 : ℤ) ^ (2 ^ (m + 1)) = ((2 : ℤ) ^ (2 ^ m)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    exact todaPolyPos_zero_step (ih hx)

/-- Iterating `todaPolyPos` `m` times maps odd integers to `1 mod 2^(2^m)`. -/
theorem todaPolyPos_iterate_odd (m : ℕ) {x : ℤ} (hx : (2 : ℤ) ∣ x - 1) :
    ((2 : ℤ) ^ (2 ^ m)) ∣ todaPolyPos^[m] x - 1 := by
  induction m generalizing x with
  | zero => simpa using hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hpow : (2 : ℤ) ^ (2 ^ (m + 1)) = ((2 : ℤ) ^ (2 ^ m)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    exact todaPolyPos_one_step (ih hx)

/-! ### 2. Valiant-Vazirani Isolation Lemma over `GF(2)^n` -/

/-- Dot product over `GF(2)^n`. -/
def gf2Dot {n : ℕ} (w x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, w i * x i

/-- Affine hyperplane intersection `H(W, b) = {x | ∀ j, W j ⬝ x = b j}` in `GF(2)^n`. -/
def inAffineSubspace {n k : ℕ} (W : Fin k → Fin n → ZMod 2) (b : Fin k → ZMod 2)
    (x : Fin n → ZMod 2) : Prop :=
  ∀ j : Fin k, gf2Dot (W j) x = b j

instance {n k : ℕ} (W : Fin k → Fin n → ZMod 2) (b : Fin k → ZMod 2)
    (x : Fin n → ZMod 2) : Decidable (inAffineSubspace W b x) :=
  inferInstanceAs (Decidable (∀ j : Fin k, gf2Dot (W j) x = b j))

private lemma card_affine_params (n k : ℕ) :
    Fintype.card ((Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2)) = 2 ^ (k * n + k) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Fintype.card_fin]
  ring

private lemma card_inAffineSubspace_single {n k : ℕ} (x : Fin n → ZMod 2) :
    (Finset.univ.filter fun p : (Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2) =>
      inAffineSubspace p.1 p.2 x).card = 2 ^ (k * n) := by
  let e : ((Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2)) ≃
      ((Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2)) :=
    { toFun := fun p => (p.1, fun j => p.2 j - gf2Dot (p.1 j) x)
      invFun := fun p => (p.1, fun j => p.2 j + gf2Dot (p.1 j) x)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  have hcard : (Finset.univ.filter fun p : (Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2) =>
      inAffineSubspace p.1 p.2 x).card =
      (Finset.univ.filter fun p : (Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2) =>
        p.2 = 0).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      ext j
      simp [e, (hp j).symm]
    · intro p₁ _ p₂ _ h
      exact e.injective h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      simp [e, hq]
  rw [hcard]
  have hbij : (Finset.univ.filter fun p : (Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2) =>
      p.2 = 0).card = Fintype.card (Fin k → Fin n → ZMod 2) := by
    refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext h (hp₁.trans hp₂.symm)
    · intro W _
      exact ⟨(W, 0), by simp, rfl⟩
  rw [hbij, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  ring

private lemma card_inAffineSubspace_pair {n k : ℕ} {x y : Fin n → ZMod 2} (hxy : x ≠ y) :
    (Finset.univ.filter fun p : (Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2) =>
      inAffineSubspace p.1 p.2 x ∧ inAffineSubspace p.1 p.2 y).card =
      2 ^ (k * (n - 1)) := by
  have hne : ∃ i₀ : Fin n, x i₀ ≠ y i₀ := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  rcases hne with ⟨i₀, hi₀⟩
  have hdiff_ne : x i₀ - y i₀ = 1 := by
    revert hi₀
    generalize x i₀ = a
    generalize y i₀ = b
    fin_cases a <;> fin_cases b <;> intro h <;> first | exact absurd rfl h | rfl
  have hsplit : ∀ (w : Fin n → ZMod 2) (z : Fin n → ZMod 2),
      gf2Dot w z = w i₀ * z i₀ + ∑ i : {i : Fin n // i ≠ i₀}, w i.1 * z i.1 := by
    intro w z
    unfold gf2Dot
    have h1 : ∑ i : Fin n, w i * z i =
        w i₀ * z i₀ + ∑ i ∈ Finset.univ.erase i₀, w i * z i := by
      rw [← Finset.add_sum_erase Finset.univ (fun i => w i * z i) (Finset.mem_univ i₀)]
    rw [h1, Finset.sum_subtype (Finset.univ.erase i₀) (p := fun i => i ≠ i₀) (fun i => by simp)]
  let e : ((Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2)) ≃
      ((Fin k → {i : Fin n // i ≠ i₀} → ZMod 2) × (Fin k → ZMod 2) × (Fin k → ZMod 2)) :=
    { toFun := fun p =>
        (fun j i => p.1 j i.1,
         fun j => gf2Dot (p.1 j) x - p.2 j,
         fun j => gf2Dot (p.1 j) y - p.2 j)
      invFun := fun q =>
        let W_rest := q.1
        let d₁ := q.2.1
        let d₂ := q.2.2
        let rest_diff : Fin k → ZMod 2 := fun j =>
          ∑ i : {i : Fin n // i ≠ i₀}, W_rest j i * (x i.1 - y i.1)
        let w₀ : Fin k → ZMod 2 := fun j => (d₁ j - d₂ j) - rest_diff j
        let W : Fin k → Fin n → ZMod 2 := fun j i => if h : i = i₀ then w₀ j else W_rest j ⟨i, h⟩
        let b : Fin k → ZMod 2 := fun j => gf2Dot (W j) x - d₁ j
        (W, b)
      left_inv := fun p => by
        rcases p with ⟨W, b⟩
        have hw₀ : ∀ j, ((gf2Dot (W j) x - b j) - (gf2Dot (W j) y - b j)) -
            ∑ i : {i : Fin n // i ≠ i₀}, W j i.1 * (x i.1 - y i.1) = W j i₀ := by
          intro j
          rw [hsplit (W j) x, hsplit (W j) y]
          have hsub : ∑ i : {i : Fin n // i ≠ i₀}, W j i.1 * x i.1 -
              ∑ i : {i : Fin n // i ≠ i₀}, W j i.1 * y i.1 =
              ∑ i : {i : Fin n // i ≠ i₀}, W j i.1 * (x i.1 - y i.1) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          have h1 : W j i₀ * x i₀ - W j i₀ * y i₀ = W j i₀ := by
            calc W j i₀ * x i₀ - W j i₀ * y i₀
                = W j i₀ * (x i₀ - y i₀) := by ring
              _ = W j i₀ := by rw [hdiff_ne, mul_one]
          linear_combination hsub + h1
        have hW : (fun j i => if h : i = i₀ then
            ((gf2Dot (W j) x - b j) - (gf2Dot (W j) y - b j)) -
              ∑ i : {i : Fin n // i ≠ i₀}, W j i.1 * (x i.1 - y i.1)
            else W j i) = W := by
          ext j i
          by_cases hi : i = i₀
          · simp only [hi, ↓reduceDIte]
            exact hw₀ j
          · simp [hi]
        refine Prod.ext hW ?_
        ext j
        dsimp only
        rw [congrFun hW j]
        ring
      right_inv := fun q => by
        rcases q with ⟨W_rest, d₁, d₂⟩
        ext j i
        · simp [i.2]
        · simp only
          ring
        · simp only
          have hW_split : ∀ z, gf2Dot (fun i => if h : i = i₀ then
              (d₁ j - d₂ j) - ∑ i' : {i : Fin n // i ≠ i₀}, W_rest j i' * (x i'.1 - y i'.1)
              else W_rest j ⟨i, h⟩) z =
              ((d₁ j - d₂ j) - ∑ i' : {i : Fin n // i ≠ i₀}, W_rest j i' * (x i'.1 - y i'.1)) * z i₀ +
              ∑ i' : {i : Fin n // i ≠ i₀}, W_rest j i' * z i'.1 := by
            intro z
            rw [hsplit _ z]
            simp only [↓reduceDIte]
            congr 1
            refine Finset.sum_congr rfl fun i' _ => by simp [i'.2]
          rw [hW_split y, hW_split x]
          have hsub : ∑ i' : {i : Fin n // i ≠ i₀}, W_rest j i' * x i'.1 -
              ∑ i' : {i : Fin n // i ≠ i₀}, W_rest j i' * y i'.1 =
              ∑ i' : {i : Fin n // i ≠ i₀}, W_rest j i' * (x i'.1 - y i'.1) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i' _ => by ring
          have hmul : ((d₁ j - d₂ j) - ∑ i' : {i : Fin n // i ≠ i₀}, W_rest j i' * (x i'.1 - y i'.1)) *
              (x i₀ - y i₀) =
              (d₁ j - d₂ j) - ∑ i' : {i : Fin n // i ≠ i₀}, W_rest j i' * (x i'.1 - y i'.1) := by
            rw [hdiff_ne, mul_one]
          linear_combination -hsub - hmul }
  have hcard : (Finset.univ.filter fun p : (Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2) =>
      inAffineSubspace p.1 p.2 x ∧ inAffineSubspace p.1 p.2 y).card =
      (Finset.univ.filter fun q : (Fin k → {i : Fin n // i ≠ i₀} → ZMod 2) × (Fin k → ZMod 2) × (Fin k → ZMod 2) =>
        q.2.1 = 0 ∧ q.2.2 = 0).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      constructor <;> ext j
      · exact sub_eq_zero.mpr (hp.1 j)
      · exact sub_eq_zero.mpr (hp.2 j)
    · intro p₁ _ p₂ _ h
      exact e.injective h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have he1 : (e (e.symm q)).2.1 = 0 := by rw [e.apply_symm_apply]; exact hq.1
      have he2 : (e (e.symm q)).2.2 = 0 := by rw [e.apply_symm_apply]; exact hq.2
      constructor <;> intro j
      · exact sub_eq_zero.mp (congrFun he1 j)
      · exact sub_eq_zero.mp (congrFun he2 j)
  rw [hcard]
  have hbij : (Finset.univ.filter fun q :
      (Fin k → {i : Fin n // i ≠ i₀} → ZMod 2) × (Fin k → ZMod 2) × (Fin k → ZMod 2) =>
      q.2.1 = 0 ∧ q.2.2 = 0).card =
      Fintype.card (Fin k → {i : Fin n // i ≠ i₀} → ZMod 2) := by
    refine Finset.card_bij (fun q _ => q.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
      exact Prod.ext h (Prod.ext (hq₁.1.trans hq₂.1.symm) (hq₁.2.trans hq₂.2.symm))
    · intro W_rest _
      exact ⟨(W_rest, 0, 0), by simp, rfl⟩
  rw [hbij, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hsub_card : Fintype.card {i : Fin n // i ≠ i₀} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {i : Fin n // i = i₀} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨i₀, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
    rw [h1]
  rw [hsub_card, ← pow_mul, mul_comm]

/-- **Valiant-Vazirani Isolation Lemma**: For any nonempty subset `S ⊆ GF(2)^n`, choosing
`k = Nat.log 2 S.card + 2` gives `Pr_{(W, b)}[|S ∩ H(W, b)| = 1] ≥ 1 / 8`. -/
theorem valiant_vazirani_isolation {n : ℕ} (S : Finset (Fin n → ZMod 2)) (hS : S.Nonempty) :
    let k := Nat.log 2 S.card + 2
    ((Finset.univ.filter fun p : (Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2) =>
        (S.filter fun x => inAffineSubspace p.1 p.2 x).card = 1).card : ℝ) /
      (Fintype.card ((Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2)) : ℝ) ≥ 1 / 8 := by
  intro k
  let Ω := (Finset.univ : Finset ((Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2)))
  let A : (Fin n → ZMod 2) → Finset ((Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2)) :=
    fun x => Ω.filter fun p => inAffineSubspace p.1 p.2 x
  let U : (Fin n → ZMod 2) → Finset ((Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2)) :=
    fun x => Ω.filter fun p => (S.filter fun y => inAffineSubspace p.1 p.2 y) = {x}
  have hU_disj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (U x) (U y) := by
    intro x _ y _ hxy
    rw [Finset.disjoint_left]
    intro p hpx hpy
    simp only [U, Finset.mem_filter] at hpx hpy
    have heq : ({x} : Finset _) = {y} := hpx.2.symm.trans hpy.2
    exact hxy (Finset.singleton_injective heq)
  have h_iso_sub : (S.biUnion U) ⊆ Ω.filter fun p =>
      (S.filter fun x => inAffineSubspace p.1 p.2 x).card = 1 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨x, _, hpx⟩
    simp only [U, Finset.mem_filter] at hpx ⊢
    exact ⟨hpx.1, by rw [hpx.2, Finset.card_singleton]⟩
  have h_card_iso : ∑ x ∈ S, (U x).card ≤
      (Ω.filter fun p => (S.filter fun x => inAffineSubspace p.1 p.2 x).card = 1).card := by
    rw [← Finset.card_biUnion (fun x hx y hy hxy => hU_disj x hx y hy hxy)]
    exact Finset.card_le_card h_iso_sub
  have hU_lower : ∀ x ∈ S, (A x).card ≤ (U x).card + ∑ y ∈ S.erase x, (A x ∩ A y).card := by
    intro x hx
    have hsub : A x ⊆ U x ∪ (S.erase x).biUnion (fun y => A x ∩ A y) := by
      intro p hp
      simp only [A, Finset.mem_filter] at hp
      rw [Finset.mem_union]
      by_cases huniq : ∀ y ∈ S, inAffineSubspace p.1 p.2 y → y = x
      · left
        simp only [U, Finset.mem_filter]
        refine ⟨hp.1, ?_⟩
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hyS, hyp⟩
          exact huniq y hyS hyp
        · rintro rfl
          exact ⟨hx, hp.2⟩
      · push Not at huniq
        rcases huniq with ⟨y, hyS, hyp, hyx⟩
        right
        refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, hyS⟩, ?_⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hp.1, hp.2⟩,
          Finset.mem_filter.mpr ⟨hp.1, hyp⟩⟩
    calc (A x).card
        ≤ (U x ∪ (S.erase x).biUnion (fun y => A x ∩ A y)).card := Finset.card_le_card hsub
      _ ≤ (U x).card + ((S.erase x).biUnion (fun y => A x ∩ A y)).card := Finset.card_union_le _ _
      _ ≤ (U x).card + ∑ y ∈ S.erase x, (A x ∩ A y).card := by
          gcongr
          exact Finset.card_biUnion_le
  have hA_card : ∀ x, (A x).card = 2 ^ (k * n) := fun x => card_inAffineSubspace_single x
  have hAA_card : ∀ x y, x ≠ y → (A x ∩ A y).card = 2 ^ (k * (n - 1)) := by
    intro x y hxy
    have heq : A x ∩ A y = Ω.filter fun p => inAffineSubspace p.1 p.2 x ∧ inAffineSubspace p.1 p.2 y := by
      ext p
      simp only [A, Finset.mem_inter, Finset.mem_filter]
      tauto
    rw [heq]
    exact card_inAffineSubspace_pair hxy
  have h_sum_lower : (S.card : ℝ) * 2 ^ (k * n) -
      (S.card : ℝ) * ((S.card : ℝ) - 1) * 2 ^ (k * (n - 1)) ≤
      ∑ x ∈ S, ((U x).card : ℝ) := by
    have h1 : ∀ x ∈ S, (2 ^ (k * n) : ℝ) - ((S.card : ℝ) - 1) * 2 ^ (k * (n - 1)) ≤ ((U x).card : ℝ) := by
      intro x hx
      have hnat := hU_lower x hx
      have hsum_inter : ∑ y ∈ S.erase x, (A x ∩ A y).card = (S.card - 1) * 2 ^ (k * (n - 1)) := by
        have hcongr : ∑ y ∈ S.erase x, (A x ∩ A y).card = ∑ _ ∈ S.erase x, 2 ^ (k * (n - 1)) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          exact hAA_card x y (Finset.ne_of_mem_erase hy).symm
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul]
      rw [hA_card x, hsum_inter] at hnat
      have hreal : ((2 ^ (k * n) : ℕ) : ℝ) ≤ ((U x).card : ℝ) + ((S.card - 1 : ℕ) : ℝ) * ((2 ^ (k * (n - 1)) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hS1 : 1 ≤ S.card := hS.card_pos
      rw [Nat.cast_sub hS1, Nat.cast_one] at hreal
      push_cast at hreal
      linarith
    calc (S.card : ℝ) * 2 ^ (k * n) - (S.card : ℝ) * ((S.card : ℝ) - 1) * 2 ^ (k * (n - 1))
        = ∑ _ ∈ S, ((2 ^ (k * n) : ℝ) - ((S.card : ℝ) - 1) * 2 ^ (k * (n - 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ x ∈ S, ((U x).card : ℝ) := Finset.sum_le_sum h1
  have h_tot : (Fintype.card ((Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2)) : ℝ) =
      (2 : ℝ) ^ (k * n + k) := by
    rw [card_affine_params]
    push_cast
    rfl
  rw [h_tot]
  have hk_bounds : 2 * S.card ≤ 2 ^ k ∧ 2 ^ k ≤ 4 * S.card := by
    have hS_pos : 0 < S.card := hS.card_pos
    have hlog1 : 2 ^ Nat.log 2 S.card ≤ S.card := Nat.pow_log_le_self 2 hS_pos.ne'
    have hlog2 : S.card < 2 ^ (Nat.log 2 S.card + 1) := Nat.lt_pow_succ_log_self (by norm_num) S.card
    have hk_eq : 2 ^ k = 4 * 2 ^ Nat.log 2 S.card := by
      dsimp [k]
      rw [pow_add, mul_comm (2 ^ Nat.log 2 S.card) _]
      norm_num
    constructor <;> omega
  have h_iso_real : (∑ x ∈ S, ((U x).card : ℝ)) ≤
      ((Ω.filter fun p => (S.filter fun x => inAffineSubspace p.1 p.2 x).card = 1).card : ℝ) := by
    exact_mod_cast h_card_iso
  have h_main : (1 / 8 : ℝ) * (2 : ℝ) ^ (k * n + k) ≤
      (S.card : ℝ) * 2 ^ (k * n) - (S.card : ℝ) * ((S.card : ℝ) - 1) * 2 ^ (k * (n - 1)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- `n = 0`: `S.card = 1`
      have hScard : S.card = 1 := by
        have hle : S.card ≤ Fintype.card (Fin 0 → ZMod 2) := Finset.card_le_univ S
        simp at hle
        exact Nat.le_antisymm hle hS.card_pos
      rw [hScard]
      simp only [mul_zero, zero_add, Nat.cast_one, sub_self, mul_zero, one_mul, pow_zero]
      have hk_le : (2 : ℝ) ^ k ≤ 4 := by
        exact_mod_cast (by linarith [hk_bounds.2, hScard] : 2 ^ k ≤ 4)
      linarith
    · -- `n ≥ 1`: `k * n = k * (n - 1) + k`
      have hkn : k * n = k * (n - 1) + k := by
        calc k * n = k * ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn]
          _ = k * (n - 1) + k := by ring
      have hpow_kn : (2 : ℝ) ^ (k * n) = (2 : ℝ) ^ (k * (n - 1)) * (2 : ℝ) ^ k := by
        rw [hkn, pow_add]
      have hpow_tot : (2 : ℝ) ^ (k * n + k) = (2 : ℝ) ^ (k * (n - 1)) * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
        rw [pow_add, hpow_kn]
        ring
      rw [hpow_kn, hpow_tot]
      have hSc_pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
      have hk1 : 2 * (S.card : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hk_bounds.1
      have hk2 : (2 : ℝ) ^ k ≤ 4 * (S.card : ℝ) := by exact_mod_cast hk_bounds.2
      have hquad : (1 / 8 : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) ≤
          (S.card : ℝ) * (2 : ℝ) ^ k - (S.card : ℝ) * ((S.card : ℝ) - 1) := by
        nlinarith
      have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (k * (n - 1)) := by positivity
      calc (1 / 8 : ℝ) * ((2 : ℝ) ^ (k * (n - 1)) * ((2 : ℝ) ^ k * (2 : ℝ) ^ k))
          = (2 : ℝ) ^ (k * (n - 1)) * ((1 / 8 : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) := by ring
        _ ≤ (2 : ℝ) ^ (k * (n - 1)) * ((S.card : ℝ) * (2 : ℝ) ^ k - (S.card : ℝ) * ((S.card : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hquad hpow_pos
        _ = (S.card : ℝ) * ((2 : ℝ) ^ (k * (n - 1)) * (2 : ℝ) ^ k) -
              (S.card : ℝ) * ((S.card : ℝ) - 1) * (2 : ℝ) ^ (k * (n - 1)) := by ring
  have h_pos_tot : (0 : ℝ) < (2 : ℝ) ^ (k * n + k) := by positivity
  rw [ge_iff_le, div_le_div_iff₀ (by norm_num) h_pos_tot]
  linarith [h_main, h_sum_lower, h_iso_real]

/-! ### 3. `BP·⊕P ⊆ P^#P` Reduction -/

/-- **`BP·⊕P ⊆ P^#P` Reduction**: Given a parity-P witness count `c : Fin R → ℤ` (for `R` random
seeds) and `m` chosen so that `R < 2^(2^m)`, the single `#P`-style sum
`S = ∑ r : Fin R, todaPolyPos^[m] (c r)` satisfies
`S % (2^(2^m)) = #{r : Fin R | c r ≡ 1 [ZMOD 2]}`.
In particular, `≥ 2/3` odd-parity acceptance is separated from `≤ 1/3` odd-parity acceptance by
a single modulo-`2^(2^m)` threshold test. -/
theorem bp_parity_p_to_sharp_p {R : ℕ} (c : Fin R → ℤ) (m : ℕ) (hR : (R : ℤ) < 2 ^ (2 ^ m)) :
    let M : ℤ := 2 ^ (2 ^ m)
    let S : ℤ := ∑ r : Fin R, todaPolyPos^[m] (c r)
    let oddCount : ℤ := ((Finset.univ.filter fun r : Fin R => (2 : ℤ) ∣ c r - 1).card : ℤ)
    S % M = oddCount := by
  intro M S oddCount
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  have hdiv : M ∣ S - oddCount := by
    have hodd : oddCount = ∑ r : Fin R, (if (2 : ℤ) ∣ c r - 1 then (1 : ℤ) else 0) := by
      simp only [oddCount, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    rw [show S - oddCount = ∑ r : Fin R, (todaPolyPos^[m] (c r) - if (2 : ℤ) ∣ c r - 1 then 1 else 0) from by
      rw [hodd, Finset.sum_sub_distrib]]
    refine Finset.dvd_sum fun r _ => ?_
    by_cases hr : (2 : ℤ) ∣ c r - 1
    · simp only [hr, ↓reduceIte]
      exact todaPolyPos_iterate_odd m hr
    · simp only [hr, ↓reduceIte, sub_zero]
      have heven : (2 : ℤ) ∣ c r := by
        have hmod : c r % 2 = 0 ∨ c r % 2 = 1 := Int.emod_two_eq_zero_or_one (c r)
        rcases hmod with h0 | h1
        · exact Int.dvd_of_emod_eq_zero h0
        · exfalso
          exact hr (Int.dvd_of_emod_eq_zero (by omega))
      exact todaPolyPos_iterate_even m heven
  rcases hdiv with ⟨q, hq⟩
  have hS_eq : S = oddCount + M * q := by linarith
  have h0 : 0 ≤ oddCount := by
    dsimp [oddCount]
    positivity
  have hlt : oddCount < M := by
    have hle : (Finset.univ.filter fun r : Fin R => (2 : ℤ) ∣ c r - 1).card ≤ R := by
      calc (Finset.univ.filter fun r : Fin R => (2 : ℤ) ∣ c r - 1).card
          ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_filter_le _ _
        _ = R := Finset.card_fin R
    have hle' : oddCount ≤ (R : ℤ) := by
      dsimp [oddCount]
      exact_mod_cast hle
    exact lt_of_le_of_lt hle' hR
  rw [hS_eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 hlt]

end TodaTheorem

end

