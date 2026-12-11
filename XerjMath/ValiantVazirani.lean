module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Valiant–Vazirani Theorem (Isolation Lemma)

This file formalizes the **Valiant–Vazirani isolation theorem** (1986) over `GF(2)^n`:
given any nonempty subset `S ⊆ (Fin n → ZMod 2)` with `2 ^ (k - 2) ≤ S.card ≤ 2 ^ (k - 1)`
(where `2 ≤ k`), a uniformly random affine-linear hash `H : (Fin n → ZMod 2) → (Fin k → ZMod 2)`
isolates a unique element of `S` (`(S.filter fun x => H.eval x = 0).card = 1`) with
probability at least `1 / 8`.

## Main results

- `ValiantVazirani.AffineHash`: affine-linear hash `(A, b)` mapping `x ↦ (i ↦ ∑ j, A i j * x j + b i)`.
- `ValiantVazirani.card_hit`: for any `x`, `#{H | H.eval x = 0} = (2 ^ n) ^ k`.
- `ValiantVazirani.card_collision`: for `x ≠ y`, `#{H | H.eval x = 0 ∧ H.eval y = 0} = (2 ^ (n - 1)) ^ k`.
- `ValiantVazirani.valiant_vazirani_count`: exact natural-number isolation bound
  `8 * #{H | (S.filter fun x => H.eval x = 0).card = 1} ≥ Fintype.card (AffineHash n k)`.
- `ValiantVazirani.valiant_vazirani_prob`: probability version `≥ 1 / 8` over `ℝ`.
- `ValiantVazirani.valiant_vazirani_exists_k`: for ANY nonempty `S ⊆ (Fin n → ZMod 2)`,
  there exists `k` (`2 ≤ k ≤ n + 1`) for which the isolation probability is `≥ 1 / 8`.
-/

public section

namespace ValiantVazirani

/-- An affine-linear hash function `x ↦ A x + b` from `GF(2)^n` to `GF(2)^k`. -/
abbrev AffineHash (n k : ℕ) : Type :=
  (Fin k → Fin n → ZMod 2) × (Fin k → ZMod 2)

/-- Evaluation of an affine-linear hash `(A, b)` at `x : Fin n → ZMod 2`. -/
def evalHash {n k : ℕ} (H : AffineHash n k) (x : Fin n → ZMod 2) : Fin k → ZMod 2 :=
  fun i => (∑ j : Fin n, H.1 i j * x j) + H.2 i

/-- Total number of affine-linear hashes in `AffineHash n k`. -/
lemma card_affineHash (n k : ℕ) :
    Fintype.card (AffineHash n k) = (2 ^ n) ^ k * 2 ^ k := by
  simp [AffineHash, ZMod.card]

/-- For any fixed `x : Fin n → ZMod 2`, the number of hashes `H` with `evalHash H x = 0`
is `(2 ^ n) ^ k`. -/
lemma card_hit (n k : ℕ) (x : Fin n → ZMod 2) :
    (Finset.univ.filter fun H : AffineHash n k => evalHash H x = 0).card = (2 ^ n) ^ k := by
  let S_hit := Finset.univ.filter fun H : AffineHash n k => evalHash H x = 0
  let f : (Fin k → Fin n → ZMod 2) ≃ S_hit :=
    { toFun := fun A =>
        ⟨(A, fun i => -(∑ j : Fin n, A i j * x j)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            ext i
            dsimp [evalHash]
            exact add_neg_cancel _⟩⟩
      invFun := fun H => H.1.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨A, b⟩, h⟩
        have h' : evalHash (A, b) x = 0 := (Finset.mem_filter.mp h).2
        apply Subtype.ext
        ext i
        · rfl
        · have hi := congrFun h' i
          simp only [evalHash, Pi.zero_apply] at hi
          dsimp
          exact (eq_neg_of_add_eq_zero_right hi).symm }
  rw [← Fintype.card_coe]
  change Fintype.card S_hit = (2 ^ n) ^ k
  rw [Fintype.card_congr f.symm]
  simp [ZMod.card]

/-- For `n ≥ 1` and distinct `x ≠ y` in `Fin n → ZMod 2`, the number of hashes `H`
mapping both `x` and `y` to `0` is `(2 ^ (n - 1)) ^ k`. -/
lemma card_collision {n k : ℕ} (_hn : 1 ≤ n) {x y : Fin n → ZMod 2} (hxy : x ≠ y) :
    (Finset.univ.filter fun H : AffineHash n k =>
      evalHash H x = 0 ∧ evalHash H y = 0).card = (2 ^ (n - 1)) ^ k := by
  have hdiff : ∃ j₀ : Fin n, x j₀ - y j₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hxy
    ext j
    exact sub_eq_zero.mp (h j)
  obtain ⟨j₀, hj₀⟩ := hdiff
  have hj₀_one : x j₀ - y j₀ = 1 := by
    have h2 : (x j₀ - y j₀).val < 2 := ZMod.val_lt _
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h0 | h1
    · exfalso; apply hj₀
      rw [← ZMod.natCast_zmod_val (x j₀ - y j₀)]
      have hval0 : (x j₀ - y j₀).val = 0 := by omega
      rw [hval0]; rfl
    · rw [← ZMod.natCast_zmod_val (x j₀ - y j₀), h1]; rfl
  let S_coll := Finset.univ.filter fun H : AffineHash n k =>
    evalHash H x = 0 ∧ evalHash H y = 0
  let f : (Fin k → {j : Fin n // j ≠ j₀} → ZMod 2) ≃ S_coll :=
    { toFun := fun A' =>
        let A : Fin k → Fin n → ZMod 2 := fun i j =>
          if hj : j = j₀ then
            -(∑ j' : {j : Fin n // j ≠ j₀}, A' i j' * (x j'.1 - y j'.1))
          else A' i ⟨j, hj⟩
        ⟨(A, fun i => -(∑ j : Fin n, A i j * x j)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by ext i; dsimp [evalHash]; exact add_neg_cancel _, by
              ext i
              dsimp [evalHash]
              have hsub : (∑ j : Fin n, A i j * y j) + (-(∑ j : Fin n, A i j * x j)) =
                  -(∑ j : Fin n, A i j * (x j - y j)) := by
                calc (∑ j : Fin n, A i j * y j) + (-(∑ j : Fin n, A i j * x j))
                    = -((∑ j : Fin n, A i j * x j) - ∑ j : Fin n, A i j * y j) := by ring
                  _ = -(∑ j : Fin n, (A i j * x j - A i j * y j)) := by
                      simp only [Finset.sum_sub_distrib]
                  _ = -(∑ j : Fin n, A i j * (x j - y j)) := by
                      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
              rw [hsub, neg_eq_zero]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
              have hj₀_val : A i j₀ * (x j₀ - y j₀) =
                  -(∑ j' : {j : Fin n // j ≠ j₀}, A' i j' * (x j'.1 - y j'.1)) := by
                simp [A, hj₀_one]
              have hrest : (∑ j ∈ Finset.univ.erase j₀, A i j * (x j - y j)) =
                  ∑ j' : {j : Fin n // j ≠ j₀}, A' i j' * (x j'.1 - y j'.1) := by
                symm
                refine Finset.sum_bij (fun j' _ => j'.1) ?_ ?_ ?_ ?_
                · intro j' _; exact Finset.mem_erase.mpr ⟨j'.2, Finset.mem_univ _⟩
                · intro a _ b _ hab; exact Subtype.ext hab
                · intro j hj
                  have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
                  exact ⟨⟨j, hne⟩, Finset.mem_univ _, rfl⟩
                · intro j' _
                  simp [A, j'.2]
              rw [hj₀_val, hrest, neg_add_cancel]⟩⟩⟩
      invFun := fun H i j' => H.1.1 i j'.1
      left_inv := fun A' => by
        ext i j'
        simp [j'.2]
      right_inv := by
        rintro ⟨⟨A, b⟩, h⟩
        obtain ⟨hx, hy⟩ := (Finset.mem_filter.mp h).2
        apply Subtype.ext
        have hx' : ∀ i, b i = -(∑ j : Fin n, A i j * x j) := fun i => by
          have hi := congrFun hx i
          simp only [evalHash, Pi.zero_apply] at hi
          exact eq_neg_of_add_eq_zero_right hi
        have hxy' : ∀ i, ∑ j : Fin n, A i j * (x j - y j) = 0 := fun i => by
          have hix := congrFun hx i
          have hiy := congrFun hy i
          simp only [evalHash, Pi.zero_apply] at hix hiy
          have h1 : (∑ j : Fin n, A i j * (x j - y j)) =
              (∑ j : Fin n, A i j * x j + b i) - (∑ j : Fin n, A i j * y j + b i) := by
            calc ∑ j : Fin n, A i j * (x j - y j)
                = ∑ j : Fin n, (A i j * x j - A i j * y j) :=
                  Finset.sum_congr rfl fun j _ => by ring
              _ = (∑ j : Fin n, A i j * x j) - ∑ j : Fin n, A i j * y j :=
                  by simp only [Finset.sum_sub_distrib]
              _ = (∑ j : Fin n, A i j * x j + b i) - (∑ j : Fin n, A i j * y j + b i) := by ring
          rw [h1, hix, hiy, sub_self]
        have hA_eq : (fun i j =>
            if hj : j = j₀ then
              -(∑ j' : {j : Fin n // j ≠ j₀}, A i j'.1 * (x j'.1 - y j'.1))
            else A i j) = A := by
          ext i j
          by_cases hj : j = j₀
          · simp only [hj, ↓reduceDIte]
            have hsum := hxy' i
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at hsum
            have h1 : A i j₀ * (x j₀ - y j₀) = A i j₀ := by rw [hj₀_one, mul_one]
            rw [h1] at hsum
            have hrest : (∑ j' : {j : Fin n // j ≠ j₀}, A i j'.1 * (x j'.1 - y j'.1)) =
                ∑ j ∈ Finset.univ.erase j₀, A i j * (x j - y j) := by
              refine Finset.sum_bij (fun j' _ => j'.1) ?_ ?_ ?_ ?_
              · intro j' _; exact Finset.mem_erase.mpr ⟨j'.2, Finset.mem_univ _⟩
              · intro a _ b _ hab; exact Subtype.ext hab
              · intro j hj
                have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
                exact ⟨⟨j, hne⟩, Finset.mem_univ _, rfl⟩
              · intro j' _; rfl
            rw [hrest]
            exact (eq_neg_of_add_eq_zero_left hsum).symm
          · simp [hj]
        refine Prod.ext hA_eq (funext fun i => ?_)
        dsimp
        have hsum_eq : (∑ j : Fin n, (if j = j₀ then
              -(∑ j' : {j : Fin n // j ≠ j₀}, A i j'.1 * (x j'.1 - y j'.1))
            else A i j) * x j) = ∑ j : Fin n, A i j * x j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj := congrFun (congrFun hA_eq i) j
          simp only [dite_eq_ite] at hj
          rw [hj]
        rw [hsum_eq, (hx' i).symm] }
  rw [← Fintype.card_coe]
  change Fintype.card S_coll = (2 ^ (n - 1)) ^ k
  rw [Fintype.card_congr f.symm]
  have hsub_card : Fintype.card {j : Fin n // j ≠ j₀} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp [hsub_card, ZMod.card]

/-- **Valiant–Vazirani Isolation Theorem (Counting Form)**:
if `S : Finset (Fin n → ZMod 2)` satisfies `2 ^ (k - 2) ≤ S.card ≤ 2 ^ (k - 1)` with `2 ≤ k`,
then at least `1 / 8` of all affine-linear hashes `H : AffineHash n k` isolate a unique
element of `S`:
`8 * #{H | (S.filter fun x => evalHash H x = 0).card = 1} ≥ Fintype.card (AffineHash n k)`. -/
theorem valiant_vazirani_count {n k : ℕ} (hk : 2 ≤ k) (S : Finset (Fin n → ZMod 2))
    (hS_lo : 2 ^ (k - 2) ≤ S.card) (hS_hi : S.card ≤ 2 ^ (k - 1)) :
    Fintype.card (AffineHash n k) ≤
      8 * (Finset.univ.filter fun H : AffineHash n k =>
        (S.filter fun x => evalHash H x = 0).card = 1).card := by
  let E (x : Fin n → ZMod 2) : Finset (AffineHash n k) :=
    Finset.univ.filter fun H => evalHash H x = 0 ∧ ∀ y ∈ S, y ≠ x → evalHash H y ≠ 0
  have hdisj : (S : Set (Fin n → ZMod 2)).PairwiseDisjoint E := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro H hx hy
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact (hx.2 y (by assumption) hxy.symm) hy.1
  have hsub : S.biUnion E ⊆
      Finset.univ.filter fun H : AffineHash n k =>
        (S.filter fun x => evalHash H x = 0).card = 1 := by
    intro H hH
    simp only [Finset.mem_biUnion, E, Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
    obtain ⟨x, hxS, hx0, hxuniq⟩ := hH
    rw [Finset.card_eq_one]
    refine ⟨x, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hyS, hy0⟩
      by_contra hyx
      exact hxuniq y hyS hyx hy0
    · rintro rfl
      exact ⟨hxS, hx0⟩
  have hcard_union : (S.biUnion E).card = ∑ x ∈ S, (E x).card :=
    Finset.card_biUnion hdisj
  have hE_lb : ∀ x ∈ S,
      (2 ^ n) ^ k ≤ 2 * (E x).card := by
    intro x hxS
    by_cases hn : n = 0
    · subst hn
      have huniq : ∀ y ∈ S, y ≠ x → False := fun y _ hyx => hyx (Subsingleton.elim y x)
      have hEx_eq : E x = Finset.univ.filter fun H : AffineHash 0 k => evalHash H x = 0 := by
        ext H
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        intro _ y hyS hyx
        exact False.elim (huniq y hyS hyx)
      rw [hEx_eq, card_hit]
      omega
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      let hit_x := Finset.univ.filter fun H : AffineHash n k => evalHash H x = 0
      let bad_x := (S.erase x).biUnion fun y =>
        Finset.univ.filter fun H : AffineHash n k => evalHash H x = 0 ∧ evalHash H y = 0
      have hhit_sub : hit_x ⊆ E x ∪ bad_x := by
        intro H hH
        simp only [hit_x, Finset.mem_filter, Finset.mem_univ, true_and] at hH
        by_cases hall : ∀ y ∈ S, y ≠ x → evalHash H y ≠ 0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH, hall⟩)
        · push Not at hall
          obtain ⟨y, hyS, hyx, hy0⟩ := hall
          refine Finset.mem_union_right _ ?_
          simp only [bad_x, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨y, ⟨hyx, hyS⟩, hH, hy0⟩
      have hbad_le : bad_x.card ≤ (S.card - 1) * (2 ^ (n - 1)) ^ k := by
        calc bad_x.card
            ≤ ∑ y ∈ S.erase x,
                (Finset.univ.filter fun H : AffineHash n k =>
                  evalHash H x = 0 ∧ evalHash H y = 0).card := Finset.card_biUnion_le
          _ = ∑ _y ∈ S.erase x, (2 ^ (n - 1)) ^ k := by
              refine Finset.sum_congr rfl fun y hy => ?_
              exact card_collision hn1 (Finset.mem_erase.mp hy).1.symm
          _ = (S.erase x).card * (2 ^ (n - 1)) ^ k := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = (S.card - 1) * (2 ^ (n - 1)) ^ k := by
              rw [Finset.card_erase_of_mem hxS]
      have hhit_le : (2 ^ n) ^ k ≤ (E x).card + (S.card - 1) * (2 ^ (n - 1)) ^ k := by
        calc (2 ^ n) ^ k = hit_x.card := (card_hit n k x).symm
          _ ≤ (E x ∪ bad_x).card := Finset.card_le_card hhit_sub
          _ ≤ (E x).card + bad_x.card := Finset.card_union_le _ _
          _ ≤ (E x).card + (S.card - 1) * (2 ^ (n - 1)) ^ k := add_le_add (le_refl _) hbad_le
      have h2_coll : 2 * ((S.card - 1) * (2 ^ (n - 1)) ^ k) ≤ (2 ^ n) ^ k := by
        have hS1 : S.card - 1 ≤ 2 ^ (k - 1) := le_trans (Nat.sub_le _ _) hS_hi
        have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_add, pow_one, mul_comm]
        have hpow_k : 2 ^ k = 2 * 2 ^ (k - 1) := by
          have hk1 : 1 ≤ k := by omega
          conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_add, pow_one, mul_comm]
        calc 2 * ((S.card - 1) * (2 ^ (n - 1)) ^ k)
            ≤ 2 * (2 ^ (k - 1) * (2 ^ (n - 1)) ^ k) := by gcongr
          _ = (2 * 2 ^ (k - 1)) * (2 ^ (n - 1)) ^ k := by ring
          _ = 2 ^ k * (2 ^ (n - 1)) ^ k := by rw [← hpow_k]
          _ = (2 * 2 ^ (n - 1)) ^ k := by rw [mul_pow]
          _ = (2 ^ n) ^ k := by rw [← hpow_n]
      omega
  have hsum_lb : S.card * (2 ^ n) ^ k ≤ 2 * (S.biUnion E).card := by
    rw [hcard_union, Finset.mul_sum]
    calc S.card * (2 ^ n) ^ k = ∑ _x ∈ S, (2 ^ n) ^ k := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ S, 2 * (E x).card := Finset.sum_le_sum fun x hx => hE_lb x hx
  have hpow_k2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
    calc 2 ^ k = 2 ^ ((k - 2) + 2) := by rw [Nat.sub_add_cancel hk]
      _ = 2 ^ (k - 2) * 2 ^ 2 := pow_add _ _ _
      _ = 4 * 2 ^ (k - 2) := by norm_num; exact mul_comm _ _
  calc Fintype.card (AffineHash n k)
      = (2 ^ n) ^ k * 2 ^ k := card_affineHash n k
    _ = 4 * (2 ^ (k - 2) * (2 ^ n) ^ k) := by rw [hpow_k2]; ring
    _ ≤ 4 * (S.card * (2 ^ n) ^ k) := by gcongr
    _ ≤ 4 * (2 * (S.biUnion E).card) := by gcongr
    _ = 8 * (S.biUnion E).card := by ring
    _ ≤ 8 * (Finset.univ.filter fun H : AffineHash n k =>
          (S.filter fun x => evalHash H x = 0).card = 1).card :=
        Nat.mul_le_mul_left 8 (Finset.card_le_card hsub)

/-- **Valiant–Vazirani Isolation Theorem (Probability Form)**:
the fraction of hashes `H : AffineHash n k` isolating a unique element of `S` is at least `1 / 8`. -/
theorem valiant_vazirani_prob {n k : ℕ} (hk : 2 ≤ k) (S : Finset (Fin n → ZMod 2))
    (hS_lo : 2 ^ (k - 2) ≤ S.card) (hS_hi : S.card ≤ 2 ^ (k - 1)) :
    (1 / 8 : ℝ) ≤
      ((Finset.univ.filter fun H : AffineHash n k =>
        (S.filter fun x => evalHash H x = 0).card = 1).card : ℝ) /
        (Fintype.card (AffineHash n k) : ℝ) := by
  have hcnt : (Fintype.card (AffineHash n k) : ℝ) ≤
      8 * ((Finset.univ.filter fun H : AffineHash n k =>
        (S.filter fun x => evalHash H x = 0).card = 1).card : ℝ) := by
    exact_mod_cast valiant_vazirani_count hk S hS_lo hS_hi
  have hpos : (0 : ℝ) < Fintype.card (AffineHash n k) := by
    rw [card_affineHash]
    positivity
  rw [le_div_iff₀ hpos]
  linarith

/-- **Valiant–Vazirani Theorem (Existence of Good Dimension `k`)**:
for ANY nonempty subset `S ⊆ (Fin n → ZMod 2)`, there exists `k` with `2 ≤ k ≤ max (n + 1) 2`
such that a uniformly random affine-linear hash `H : AffineHash n k` isolates a unique
element of `S` with probability at least `1 / 8`. -/
theorem valiant_vazirani_exists_k {n : ℕ} (S : Finset (Fin n → ZMod 2)) (hS : S.Nonempty) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ max (n + 1) 2 ∧
      (1 / 8 : ℝ) ≤
        ((Finset.univ.filter fun H : AffineHash n k =>
          (S.filter fun x => evalHash H x = 0).card = 1).card : ℝ) /
          (Fintype.card (AffineHash n k) : ℝ) := by
  have hS_pos : 1 ≤ S.card := Finset.one_le_card.mpr hS
  have hS_le : S.card ≤ 2 ^ n := by
    calc S.card ≤ Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ S
      _ = 2 ^ n := by simp [ZMod.card]
  set m : ℕ := Nat.log 2 S.card
  have hm_lo : 2 ^ m ≤ S.card := Nat.pow_log_le_self 2 (by omega)
  have hm_hi : S.card < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) S.card
  have hm_le_n : m ≤ n := by
    by_contra hgt
    push Not at hgt
    have : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hgt
    have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
    omega
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨2, le_rfl, le_max_right _ _, ?_⟩
    exact valiant_vazirani_prob le_rfl S (by omega) (le_trans hS_le (by norm_num))
  · by_cases hm_eq : m = n
    · rw [hm_eq] at hm_lo
      refine ⟨n + 1, by omega, le_max_left _ _, ?_⟩
      refine valiant_vazirani_prob (by omega) S ?_ (by simpa using hS_le)
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n 1)) hm_lo
    · refine ⟨m + 2, by omega, le_trans (by omega) (le_max_left _ _), ?_⟩
      exact valiant_vazirani_prob (by omega) S (by simpa using hm_lo) (by simpa using hm_hi.le)

end ValiantVazirani

end