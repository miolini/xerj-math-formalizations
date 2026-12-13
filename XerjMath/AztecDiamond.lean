module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Sym.Sym2

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aztec Diamond Theorem

This file formalizes the **Aztec diamond theorem** (`Q4832965`, Elkies-Kuperberg-Larsen-Propp 1992):
the number of domino tilings of the order-`n` Aztec diamond `AD(n)` is `2 ^ (n * (n + 1) / 2)`.

We define the order-`n` Aztec diamond `AD n` on `ℤ × ℤ` as
`{(x, y) | |2x - 1| + |2y - 1| ≤ 2n}` (having `2n(n + 1)` cells), represent domino tilings as
adjacency-preserving involutions (`AztecDiamond.Tiling n`), and prove the `2^n`-to-`1`
domino-shuffling recurrence `Fintype.card (Tiling (n + 1)) = 2 ^ (n + 1) * Fintype.card (Tiling n)`,
yielding `Fintype.card (Tiling n) = 2 ^ (n * (n + 1) / 2)`.
-/

public section

namespace AztecDiamond

/-- Membership predicate for the order-`n` Aztec diamond `AD(n)` in `ℤ × ℤ`:
`|2x - 1| + |2y - 1| ≤ 2n`. -/
def inAD (n : ℕ) (p : ℤ × ℤ) : Bool :=
  decide ((2 * p.1 - 1).natAbs + (2 * p.2 - 1).natAbs ≤ 2 * n)

/-- The order-`n` Aztec diamond as a `Finset (ℤ × ℤ)`. -/
def AD (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-n : ℤ) n ×ˢ Finset.Icc (-n : ℤ) n).filter (fun p => inAD n p)

lemma mem_AD_iff (n : ℕ) (p : ℤ × ℤ) :
    p ∈ AD n ↔ (2 * p.1 - 1).natAbs + (2 * p.2 - 1).natAbs ≤ 2 * n := by
  simp only [AD, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, inAD, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩ <;> omega

lemma AD_zero : AD 0 = ∅ := by
  ext p
  simp only [mem_AD_iff, Finset.notMem_empty, iff_false]
  omega

/-- Grid adjacency in `ℤ × ℤ`: Manhattan distance `1`. -/
def adj (p q : ℤ × ℤ) : Prop :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1

instance (p q : ℤ × ℤ) : Decidable (adj p q) :=
  inferInstanceAs (Decidable ((p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1))

lemma adj_symm {p q : ℤ × ℤ} (h : adj p q) : adj q p := by
  unfold adj at h ⊢
  omega

/-- A domino tiling of `AD n`, represented as an involution `mate : ℤ × ℤ → ℤ × ℤ`
that pairs adjacent cells inside `AD n` and is the identity outside `AD n`. -/
@[ext]
structure Tiling (n : ℕ) where
  mate : ℤ × ℤ → ℤ × ℤ
  mate_mem : ∀ p ∈ AD n, mate p ∈ AD n
  mate_adj : ∀ p ∈ AD n, adj p (mate p)
  mate_invol : ∀ p ∈ AD n, mate (mate p) = p
  mate_out : ∀ p ∉ AD n, mate p = p

instance (n : ℕ) : Fintype (Tiling n) := by
  let S := {f : AD n → AD n // ∀ p : AD n, adj p.1 (f p).1 ∧ f (f p) = p}
  have e : Tiling n ≃ S :=
    { toFun := fun T => ⟨fun p => ⟨T.mate p.1, T.mate_mem p.1 p.2⟩,
        fun p => ⟨T.mate_adj p.1 p.2, Subtype.ext (T.mate_invol p.1 p.2)⟩⟩
      invFun := fun s =>
        { mate := fun p => if hp : p ∈ AD n then (s.1 ⟨p, hp⟩).1 else p
          mate_mem := fun p hp => by simp [hp]
          mate_adj := fun p hp => by simp [hp, (s.2 ⟨p, hp⟩).1]
          mate_invol := fun p hp => by
            have hmem : (s.1 ⟨p, hp⟩).1 ∈ AD n := (s.1 ⟨p, hp⟩).2
            simp [hp, hmem, congrArg Subtype.val (s.2 ⟨p, hp⟩).2]
          mate_out := fun p hp => by simp [hp] }
      left_inv := fun T => by
        apply Tiling.ext
        funext p
        by_cases hp : p ∈ AD n <;> simp [hp, T.mate_out]
      right_inv := fun s => by
        apply Subtype.ext
        funext ⟨p, hp⟩
        simp [hp] }
  exact Fintype.ofEquiv S e.symm

lemma card_AD_succ (n : ℕ) : (AD (n + 1)).card = (AD n).card + 4 * (n + 1) := by
  have hsub : AD n ⊆ AD (n + 1) := by
    intro p hp
    rw [mem_AD_iff] at hp ⊢
    omega
  rw [← Finset.card_sdiff_add_card_eq_card hsub, add_comm]
  congr 1
  let shell := AD (n + 1) \ AD n
  have hshell : ∀ p, p ∈ shell ↔ (2 * p.1 - 1).natAbs + (2 * p.2 - 1).natAbs = 2 * (n + 1) := by
    intro p
    simp only [shell, Finset.mem_sdiff, mem_AD_iff]
    omega
  -- Map each k : Fin (n + 1) to the 4 quadrants of the shell
  let q0 : Fin (n + 1) → ℤ × ℤ := fun k => (k.1 + 1, (n - k.1 : ℕ) + 1)
  let q1 : Fin (n + 1) → ℤ × ℤ := fun k => (-(k.1 : ℤ), (n - k.1 : ℕ) + 1)
  let q2 : Fin (n + 1) → ℤ × ℤ := fun k => (-(k.1 : ℤ), -(n - k.1 : ℕ))
  let q3 : Fin (n + 1) → ℤ × ℤ := fun k => (k.1 + 1, -(n - k.1 : ℕ))
  let f : Fin 4 × Fin (n + 1) → ℤ × ℤ := fun ⟨i, k⟩ =>
    match i with
    | 0 => q0 k
    | 1 => q1 k
    | 2 => q2 k
    | 3 => q3 k
  have hf_bij : Set.BijOn f (Set.univ : Set (Fin 4 × Fin (n + 1))) (shell : Set (ℤ × ℤ)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i, k⟩ _
      rw [Finset.mem_coe, hshell]
      rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> simp [f, q0, q1, q2, q3] <;> omega
    · rintro ⟨⟨_ | _ | _ | _ | i₁, hi₁⟩, k₁⟩ _ ⟨⟨_ | _ | _ | _ | i₂, hi₂⟩, k₂⟩ _ h <;>
        simp [f, q0, q1, q2, q3] at h <;>
        (try omega)
      · exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · exact Prod.ext rfl (Fin.ext (by dsimp; omega))
    · intro p hp
      rw [Finset.mem_coe, hshell] at hp
      by_cases hx : 1 ≤ p.1 <;> by_cases hy : 1 ≤ p.2
      · refine ⟨(0, ⟨(p.1 - 1).toNat, by omega⟩), Set.mem_univ _, ?_⟩
        simp [f, q0]; ext <;> omega
      · refine ⟨(3, ⟨(p.1 - 1).toNat, by omega⟩), Set.mem_univ _, ?_⟩
        simp [f, q3]; ext <;> omega
      · refine ⟨(1, ⟨(-p.1).toNat, by omega⟩), Set.mem_univ _, ?_⟩
        simp [f, q1]; ext <;> omega
      · refine ⟨(2, ⟨(-p.1).toNat, by omega⟩), Set.mem_univ _, ?_⟩
        simp [f, q2]; ext <;> omega
  have hcard : Fintype.card (Fin 4 × Fin (n + 1)) = Fintype.card shell :=
    Fintype.card_of_bijective (f := fun x : Fin 4 × Fin (n + 1) =>
      (⟨f x, hf_bij.1 (Set.mem_univ x)⟩ : shell))
      ⟨fun a b hab => hf_bij.injOn (Set.mem_univ a) (Set.mem_univ b) (congrArg Subtype.val hab),
       fun ⟨p, hp⟩ => by
         obtain ⟨x, _, hx⟩ := hf_bij.2.2 hp
         exact ⟨x, Subtype.ext hx⟩⟩
  rw [Fintype.card_coe] at hcard
  rw [← hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

lemma card_AD (n : ℕ) : (AD n).card = 2 * n * (n + 1) := by
  induction n with
  | zero => simp [AD_zero]
  | succ n ih =>
    rw [card_AD_succ, ih]
    ring

/-- Double-counting lemma for a relation `R : A → B → Prop` where every `b`-fiber has
`2 ^ m` times the size of every `a`-fiber whenever `R a b` holds. -/
lemma double_count_pow {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] (m : ℕ)
    (hA : ∀ a, ∃ b, R a b) (hB : ∀ b, ∃ a, R a b)
    (hdeg : ∀ a b, R a b →
      (Finset.univ.filter (fun a' => R a' b)).card =
        2 ^ m * (Finset.univ.filter (fun b' => R a b')).card) :
    Fintype.card A = 2 ^ m * Fintype.card B := by
  let degA : A → ℕ := fun a => (Finset.univ.filter (fun b => R a b)).card
  let degB : B → ℕ := fun b => (Finset.univ.filter (fun a => R a b)).card
  have hdegA_pos : ∀ a, 0 < degA a := fun a =>
    Finset.card_pos.mpr (let ⟨b, hb⟩ := hA a; ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)
  have hdegB_pos : ∀ b, 0 < degB b := fun b =>
    Finset.card_pos.mpr (let ⟨a, ha⟩ := hB b; ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)
  have hq : (Fintype.card A : ℚ) = (2 ^ m : ℚ) * (Fintype.card B : ℚ) := by
    calc
      (Fintype.card A : ℚ)
          = ∑ a : A, (1 : ℚ) := by simp
      _ = ∑ a : A, ∑ b ∈ Finset.univ.filter (fun b => R a b), (1 / (degA a : ℚ)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self]
            exact Nat.cast_ne_zero.mpr (hdegA_pos a).ne'
      _ = ∑ a : A, ∑ b : B, if R a b then (1 / (degA a : ℚ)) else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_filter]
      _ = ∑ b : B, ∑ a : A, if R a b then (1 / (degA a : ℚ)) else 0 := Finset.sum_comm
      _ = ∑ b : B, ∑ a ∈ Finset.univ.filter (fun a => R a b), (1 / (degA a : ℚ)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_filter]
      _ = ∑ b : B, ∑ a ∈ Finset.univ.filter (fun a => R a b),
            ((2 ^ m : ℚ) / (degB b : ℚ)) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
            have hR : R a b := (Finset.mem_filter.mp ha).2
            have hd := hdeg a b hR
            have hdq : (degB b : ℚ) = (2 ^ m : ℚ) * (degA a : ℚ) := by exact_mod_cast hd
            have hda : (degA a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hdegA_pos a).ne'
            have hdb : (degB b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hdegB_pos b).ne'
            rw [hdq]
            field_simp
      _ = ∑ b : B, (2 ^ m : ℚ) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc',
              mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hdegB_pos b).ne')]
      _ = (2 ^ m : ℚ) * (Fintype.card B : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  exact_mod_cast hq

/-- The `2 × 2` square with bottom-left corner `(a, b)`. -/
def sq (a b : ℤ) : Finset (ℤ × ℤ) :=
  {(a, b), (a + 1, b), (a, b + 1), (a + 1, b + 1)}

lemma card_sq (a b : ℤ) : (sq a b).card = 4 := by
  simp only [sq]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp

/-- Checkerboard parity at order `m`: `true` iff `x + y + m` is even. -/
def black (m : ℕ) (p : ℤ × ℤ) : Bool :=
  decide ((p.1 + p.2 + m) % 2 = 0)

lemma black_ne_of_adj (m : ℕ) {p q : ℤ × ℤ} (h : adj p q) : black m p ≠ black m q := by
  unfold adj at h
  simp only [black, ne_eq, decide_eq_decide]
  omega

/-- Domino-shuffling slide vector for an adjacent pair `{p, q}` at order `m`. -/
def slide (m : ℕ) (p q : ℤ × ℤ) : ℤ × ℤ :=
  if black m p then (-(q.2 - p.2), -(q.1 - p.1)) else (-(p.2 - q.2), -(p.1 - q.1))

lemma slide_symm (m : ℕ) {p q : ℤ × ℤ} (h : adj p q) : slide m p q = slide m q p := by
  have hne := black_ne_of_adj m h
  unfold slide
  cases hp : black m p <;> cases hq : black m q <;> simp_all

lemma black_add_slide (n : ℕ) {p q : ℤ × ℤ} (h : adj p q) :
    black n (p + slide (n + 1) p q) = black (n + 1) p := by
  unfold adj at h
  rcases (by omega : (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
      (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1)) with
    ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ <;>
  · simp only [black, slide, hq1, hq2]
    split_ifs <;> simp only [Prod.fst_add, Prod.snd_add, decide_eq_decide] <;> push_cast <;> omega

lemma adj_add_slide (m : ℕ) {p q : ℤ × ℤ} (h : adj p q) :
    adj (p + slide m p q) (q + slide m p q) := by
  unfold adj at h ⊢
  simp only [Prod.fst_add, Prod.snd_add]
  omega

lemma slide_back (n : ℕ) {p q : ℤ × ℤ} (h : adj p q) :
    slide n (p + slide (n + 1) p q) (q + slide (n + 1) p q) = slide (n + 1) p q := by
  have hb := black_add_slide n h
  dsimp only [slide] at hb ⊢
  rw [hb]
  simp only [Prod.fst_add, Prod.snd_add]
  split_ifs <;> ext <;> ring

/-- Predicate that a `2 × 2` square `sq a b ⊆ AD m` is tiled by two parallel dominoes in `T`. -/
def isParallelBlock (m : ℕ) (T : Tiling m) (a b : ℤ) : Bool :=
  decide (sq a b ⊆ AD m ∧
    ((T.mate (a, b) = (a + 1, b) ∧ T.mate (a, b + 1) = (a + 1, b + 1)) ∨
     (T.mate (a, b) = (a, b + 1) ∧ T.mate (a + 1, b) = (a + 1, b + 1))))

/-- Bottom-left corners of colliding `2 × 2` blocks in `T : Tiling m` (`a + b + m` odd). -/
def collidingBlocks (m : ℕ) (T : Tiling m) : Finset (ℤ × ℤ) :=
  (AD m).filter (fun p => (p.1 + p.2 + m) % 2 = 1 ∧ isParallelBlock m T p.1 p.2 = true)

/-- Bottom-left corners of hole `2 × 2` blocks in `T : Tiling m` (`a + b + m` even). -/
def holeBlocks (m : ℕ) (T : Tiling m) : Finset (ℤ × ℤ) :=
  (AD m).filter (fun p => (p.1 + p.2 + m) % 2 = 0 ∧ isParallelBlock m T p.1 p.2 = true)

/-- Cells covered by colliding `2 × 2` blocks in `T`. -/
def collidingCells (m : ℕ) (T : Tiling m) : Finset (ℤ × ℤ) :=
  (collidingBlocks m T).biUnion (fun p => sq p.1 p.2)

/-- Cells covered by hole `2 × 2` blocks in `T`. -/
def holeCells (m : ℕ) (T : Tiling m) : Finset (ℤ × ℤ) :=
  (holeBlocks m T).biUnion (fun p => sq p.1 p.2)

/-- Domino-shuffling compatibility relation between `T : Tiling (n + 1)` and `T' : Tiling n`. -/
def ShuffledRel {n : ℕ} (T : Tiling (n + 1)) (T' : Tiling n) : Prop :=
  (∀ p ∈ AD (n + 1) \ collidingCells (n + 1) T,
    let v := slide (n + 1) p (T.mate p)
    p + v ∈ AD n \ holeCells n T' ∧ T'.mate (p + v) = T.mate p + v) ∧
  (∀ p' ∈ AD n \ holeCells n T',
    let v' := slide n p' (T'.mate p')
    p' - v' ∈ AD (n + 1) \ collidingCells (n + 1) T ∧ T.mate (p' - v') = T'.mate p' - v')

instance {n : ℕ} : DecidableRel (@ShuffledRel n) :=
  fun T T' => inferInstanceAs (Decidable
    ((∀ p ∈ AD (n + 1) \ collidingCells (n + 1) T,
      let v := slide (n + 1) p (T.mate p)
      p + v ∈ AD n \ holeCells n T' ∧ T'.mate (p + v) = T.mate p + v) ∧
    (∀ p' ∈ AD n \ holeCells n T',
      let v' := slide n p' (T'.mate p')
      p' - v' ∈ AD (n + 1) \ collidingCells (n + 1) T ∧ T.mate (p' - v') = T'.mate p' - v')))

lemma mem_sq_iff (a b : ℤ) (p : ℤ × ℤ) :
    p ∈ sq a b ↔ (p.1 = a ∨ p.1 = a + 1) ∧ (p.2 = b ∨ p.2 = b + 1) := by
  simp only [sq, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  omega

lemma mate_mem_sq_of_isParallel {m : ℕ} {T : Tiling m} {a b : ℤ}
    (h : isParallelBlock m T a b = true) {p : ℤ × ℤ} (hp : p ∈ sq a b) :
    T.mate p ∈ sq a b := by
  simp only [isParallelBlock, decide_eq_true_eq] at h
  rcases h with ⟨hsub, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
  · have h3 : T.mate (a + 1, b) = (a, b) := by
      rw [← h1]
      exact T.mate_invol (a, b) (hsub (by simp [sq]))
    have h4 : T.mate (a + 1, b + 1) = (a, b + 1) := by
      rw [← h2]
      exact T.mate_invol (a, b + 1) (hsub (by simp [sq]))
    simp only [sq, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl <;> simp [h1, h2, h3, h4]
  · have h3 : T.mate (a, b + 1) = (a, b) := by
      rw [← h1]
      exact T.mate_invol (a, b) (hsub (by simp [sq]))
    have h4 : T.mate (a + 1, b + 1) = (a + 1, b) := by
      rw [← h2]
      exact T.mate_invol (a + 1, b) (hsub (by simp [sq]))
    simp only [sq, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl <;> simp [h1, h2, h3, h4]

private lemma sq_disjoint_of_same_parity {m : ℕ} {T : Tiling m} {a₁ b₁ a₂ b₂ : ℤ}
    (hpar : (a₁ + b₁ + m) % 2 = (a₂ + b₂ + m) % 2)
    (hp₁ : isParallelBlock m T a₁ b₁ = true) (hp₂ : isParallelBlock m T a₂ b₂ = true)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    Disjoint (sq a₁ b₁) (sq a₂ b₂) := by
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  have hc_sub := (isParallelBlock.mp_sub hp₁) hc₁
  have hm₁ := mate_mem_sq_of_isParallel hp₁ hc₁
  have hm₂ := mate_mem_sq_of_isParallel hp₂ hc₂
  have hadj := T.mate_adj c hc_sub
  rw [mem_sq_iff] at hc₁ hc₂ hm₁ hm₂
  unfold adj at hadj
  apply hne
  ext <;> omega
where
  isParallelBlock.mp_sub {m : ℕ} {T : Tiling m} {a b : ℤ}
      (h : isParallelBlock m T a b = true) : sq a b ⊆ AD m := by
    simp only [isParallelBlock, decide_eq_true_eq] at h
    exact h.1

lemma card_collidingCells (m : ℕ) (T : Tiling m) :
    (collidingCells m T).card = 4 * (collidingBlocks m T).card := by
  unfold collidingCells
  rw [Finset.card_biUnion]
  · simp [card_sq, Finset.sum_const, mul_comm]
  · intro p₁ hp₁ p₂ hp₂ hne
    simp only [collidingBlocks, Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    exact sq_disjoint_of_same_parity (hp₁.2.1.trans hp₂.2.1.symm) hp₁.2.2 hp₂.2.2 hne

lemma card_holeCells (m : ℕ) (T : Tiling m) :
    (holeCells m T).card = 4 * (holeBlocks m T).card := by
  unfold holeCells
  rw [Finset.card_biUnion]
  · simp [card_sq, Finset.sum_const, mul_comm]
  · intro p₁ hp₁ p₂ hp₂ hne
    simp only [holeBlocks, Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    exact sq_disjoint_of_same_parity (hp₁.2.1.trans hp₂.2.1.symm) hp₁.2.2 hp₂.2.2 hne

lemma collidingCells_subset (m : ℕ) (T : Tiling m) : collidingCells m T ⊆ AD m := by
  intro c hc
  simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hc
  rcases hc with ⟨⟨a, b⟩, ⟨_, _, hp⟩, hcsq⟩
  simp only [isParallelBlock, decide_eq_true_eq] at hp
  exact hp.1 hcsq

lemma holeCells_subset (m : ℕ) (T : Tiling m) : holeCells m T ⊆ AD m := by
  intro c hc
  simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hc
  rcases hc with ⟨⟨a, b⟩, ⟨_, _, hp⟩, hcsq⟩
  simp only [isParallelBlock, decide_eq_true_eq] at hp
  exact hp.1 hcsq

lemma card_blocks_of_shuffledRel {n : ℕ} {T : Tiling (n + 1)} {T' : Tiling n}
    (hrel : ShuffledRel T T') :
    (collidingBlocks (n + 1) T).card = (holeBlocks n T').card + (n + 1) := by
  let f : ↥(AD (n + 1) \ collidingCells (n + 1) T) → ↥(AD n \ holeCells n T') :=
    fun p => ⟨p.1 + slide (n + 1) p.1 (T.mate p.1), (hrel.1 p.1 p.2).1⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro p₁ p₂ h
      have h1 : p₁.1 + slide (n + 1) p₁.1 (T.mate p₁.1) =
          p₂.1 + slide (n + 1) p₂.1 (T.mate p₂.1) := congrArg Subtype.val h
      have h2 := (hrel.1 p₁.1 p₁.2).2
      have h3 := (hrel.1 p₂.1 p₂.2).2
      have hp₁_mem : p₁.1 ∈ AD (n + 1) := (Finset.mem_sdiff.mp p₁.2).1
      have hp₂_mem : p₂.1 ∈ AD (n + 1) := (Finset.mem_sdiff.mp p₂.2).1
      have hadj₁ : adj p₁.1 (T.mate p₁.1) := T.mate_adj p₁.1 hp₁_mem
      have hadj₂ : adj p₂.1 (T.mate p₂.1) := T.mate_adj p₂.1 hp₂_mem
      have hs₁ := slide_back n hadj₁
      have hs₂ := slide_back n hadj₂
      rw [← h2] at hs₁
      rw [← h3] at hs₂
      have hp1_back : p₁.1 = (f p₁).1 - slide n (f p₁).1 (T'.mate (f p₁).1) := by
        dsimp [f]
        rw [hs₁]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
      have hp2_back : p₂.1 = (f p₂).1 - slide n (f p₂).1 (T'.mate (f p₂).1) := by
        dsimp [f]
        rw [hs₂]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
      exact Subtype.ext (hp1_back.trans (by rw [h]; exact hp2_back.symm))
    · intro p'
      let p := p'.1 - slide n p'.1 (T'.mate p'.1)
      have hp := (hrel.2 p'.1 p'.2).1
      have hmate := (hrel.2 p'.1 p'.2).2
      refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
      have hp'_mem : p'.1 ∈ AD n := (Finset.mem_sdiff.mp p'.2).1
      have hadj' : adj p'.1 (T'.mate p'.1) := T'.mate_adj p'.1 hp'_mem
      -- slide (n + 1) p (T.mate p) = slide n p' (T'.mate p')
      have hs : slide (n + 1) p (T.mate p) = slide n p'.1 (T'.mate p'.1) := by
        rw [hmate]
        have hp_mem : p ∈ AD (n + 1) := (Finset.mem_sdiff.mp hp).1
        have hadj_p : adj p (T'.mate p'.1 - slide n p'.1 (T'.mate p'.1)) := by
          rw [← hmate]
          exact T.mate_adj p hp_mem
        -- Use slide_back on p' -> p? Wait: black (n + 1) p = black n p'!
        have hblack : black (n + 1) p = black n p'.1 := by
          unfold adj at hadj'
          rcases (by omega : (T'.mate p'.1).1 = p'.1.1 + 1 ∧ (T'.mate p'.1).2 = p'.1.2 ∨
              (T'.mate p'.1).1 = p'.1.1 - 1 ∧ (T'.mate p'.1).2 = p'.1.2 ∨
              (T'.mate p'.1).1 = p'.1.1 ∧ (T'.mate p'.1).2 = p'.1.2 + 1 ∨
              (T'.mate p'.1).1 = p'.1.1 ∧ (T'.mate p'.1).2 = p'.1.2 - 1) with
            ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ <;>
          · simp only [p, black, slide, hq1, hq2]
            split_ifs <;> simp only [Prod.fst_sub, Prod.snd_sub, decide_eq_decide] <;>
              push_cast <;> omega
        conv_lhs => unfold slide; rw [hblack]
        conv_rhs => unfold slide
        simp only [p]
        split_ifs <;> ext <;> simp only [slide, Prod.fst_sub, Prod.snd_sub] <;>
          split_ifs <;> ring
      dsimp [f, p]
      rw [hs]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
  have hcard_eq : (AD (n + 1) \ collidingCells (n + 1) T).card = (AD n \ holeCells n T').card := by
    simpa only [Fintype.card_coe] using Fintype.card_of_bijective hf_bij
  rw [Finset.card_sdiff_of_subset (collidingCells_subset (n + 1) T),
      Finset.card_sdiff_of_subset (holeCells_subset n T'),
      card_AD_succ, card_collidingCells, card_holeCells] at hcard_eq
  have h1 : 4 * (collidingBlocks (n + 1) T).card ≤ (AD n).card + 4 * (n + 1) := by
    calc 4 * (collidingBlocks (n + 1) T).card = (collidingCells (n + 1) T).card := (card_collidingCells _ _).symm
      _ ≤ (AD (n + 1)).card := Finset.card_le_card (collidingCells_subset _ _)
      _ = (AD n).card + 4 * (n + 1) := card_AD_succ n
  have h2 : 4 * (holeBlocks n T').card ≤ (AD n).card := by
    calc 4 * (holeBlocks n T').card = (holeCells n T').card := (card_holeCells _ _).symm
      _ ≤ (AD n).card := Finset.card_le_card (holeCells_subset _ _)
  omega

lemma backSlide_mem_AD {n : ℕ} (T' : Tiling n) {p' : ℤ × ℤ} (hp' : p' ∈ AD n) :
    p' - slide n p' (T'.mate p') ∈ AD (n + 1) := by
  have hadj := T'.mate_adj p' hp'
  rw [mem_AD_iff] at hp' ⊢
  unfold adj at hadj
  rcases (by omega : (T'.mate p').1 = p'.1 + 1 ∧ (T'.mate p').2 = p'.2 ∨
      (T'.mate p').1 = p'.1 - 1 ∧ (T'.mate p').2 = p'.2 ∨
      (T'.mate p').1 = p'.1 ∧ (T'.mate p').2 = p'.2 + 1 ∨
      (T'.mate p').1 = p'.1 ∧ (T'.mate p').2 = p'.2 - 1) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · simp only [slide, h1, h2]
    split_ifs <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega

private lemma mem_collidingCells_of_parallel {m : ℕ} (T : Tiling m) {a b : ℤ}
    (hpar : (a + b + m) % 2 = 1) (hsub : sq a b ⊆ AD m)
    (hdom : (T.mate (a, b) = (a + 1, b) ∧ T.mate (a, b + 1) = (a + 1, b + 1)) ∨
            (T.mate (a, b) = (a, b + 1) ∧ T.mate (a + 1, b) = (a + 1, b + 1)))
    {p : ℤ × ℤ} (hp : p ∈ sq a b) :
    p ∈ collidingCells m T := by
  simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter]
  refine ⟨(a, b), ⟨hsub (by simp [sq]), hpar, ?_⟩, hp⟩
  simp [isParallelBlock, hsub, hdom]

private lemma mem_holeCells_of_parallel {m : ℕ} (T : Tiling m) {a b : ℤ}
    (hpar : (a + b + m) % 2 = 0) (hsub : sq a b ⊆ AD m)
    (hdom : (T.mate (a, b) = (a + 1, b) ∧ T.mate (a, b + 1) = (a + 1, b + 1)) ∨
            (T.mate (a, b) = (a, b + 1) ∧ T.mate (a + 1, b) = (a + 1, b + 1)))
    {p : ℤ × ℤ} (hp : p ∈ sq a b) :
    p ∈ holeCells m T := by
  simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter]
  refine ⟨(a, b), ⟨hsub (by simp [sq]), hpar, ?_⟩, hp⟩
  simp [isParallelBlock, hsub, hdom]

lemma slide_mem_AD_top {n : ℕ} (T : Tiling (n + 1)) {p : ℤ × ℤ} (hp : p ∈ AD (n + 1)) :
    p + slide (n + 1) p (T.mate p) ∈ AD (n + 1) := by
  have hadj := T.mate_adj p hp
  have hq := T.mate_mem p hp
  rw [mem_AD_iff] at hp hq ⊢
  unfold adj at hadj
  rcases (by omega : (T.mate p).1 = p.1 + 1 ∧ (T.mate p).2 = p.2 ∨
      (T.mate p).1 = p.1 - 1 ∧ (T.mate p).2 = p.2 ∨
      (T.mate p).1 = p.1 ∧ (T.mate p).2 = p.2 + 1 ∨
      (T.mate p).1 = p.1 ∧ (T.mate p).2 = p.2 - 1) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · simp only [slide, black, h1, h2]
    split_ifs with hpar
    · simp only [decide_eq_true_eq] at hpar
      simp only [Prod.fst_add, Prod.snd_add]
      omega
    · simp only [decide_eq_true_eq] at hpar
      simp only [Prod.fst_add, Prod.snd_add]
      omega

private lemma slide_perp {m : ℕ} {p q : ℤ × ℤ} (h : adj p q) :
    p + slide m p q ≠ q := by
  unfold adj at h
  rcases (by omega : q.1 = p.1 + 1 ∧ q.2 = p.2 ∨ q.1 = p.1 - 1 ∧ q.2 = p.2 ∨
      q.1 = p.1 ∧ q.2 = p.2 + 1 ∨ q.1 = p.1 ∧ q.2 = p.2 - 1) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · cases hb : black m p <;>
    · intro heq
      simp only [slide, hb, ↓reduceIte, Bool.false_eq_true, h1, h2,
        Prod.ext_iff, Prod.fst_add, Prod.snd_add] at heq
      rcases heq with ⟨hx, hy⟩
      omega

private lemma outer_shell_one {n : ℕ} {px py rx ry : ℤ}
    (hpar : (px + py + n) % 2 = 0)
    (hp : (2 * px - 1).natAbs + (2 * py - 1).natAbs ≤ 2 * (n + 1))
    (hq : (2 * (px + 1) - 1).natAbs + (2 * py - 1).natAbs ≤ 2 * (n + 1))
    (hpv : (2 * px - 1).natAbs + (2 * (py + 1) - 1).natAbs ≤ 2 * (n + 1))
    (hnot : 2 * n < (2 * px - 1).natAbs + (2 * (py + 1) - 1).natAbs)
    (hr : (2 * rx - 1).natAbs + (2 * ry - 1).natAbs ≤ 2 * (n + 1))
    (hr_adj : (px - rx).natAbs + (py + 1 - ry).natAbs = 1)
    (hr_ne : ¬(rx = px ∧ ry = py)) :
    rx = px + 1 ∧ ry = py + 1 := by
  have h1 : (2 * px - 1).natAbs + (2 * (py + 1) - 1).natAbs = 2 * n + 2 := by omega
  have hpy : 0 ≤ py := by omega
  have hpx : px ≤ 0 := by omega
  rcases (by omega : rx = px + 1 ∧ ry = py + 1 ∨ rx = px - 1 ∧ ry = py + 1 ∨
      rx = px ∧ ry = py + 2 ∨ rx = px ∧ ry = py) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exfalso; omega
  · exfalso; omega
  · exact absurd ⟨rfl, rfl⟩ hr_ne

private lemma outer_shell_vert {n : ℕ} {px py qx qy rx ry : ℤ}
    (hpar : (qx = px + 1 → (px + py + n) % 2 = 0) ∧ (qx = px - 1 → (px + py + n) % 2 = 1))
    (hp : (2 * px - 1).natAbs + (2 * py - 1).natAbs ≤ 2 * (n + 1))
    (hq : (2 * qx - 1).natAbs + (2 * qy - 1).natAbs ≤ 2 * (n + 1))
    (hpv : (2 * px - 1).natAbs + (2 * (py + 1) - 1).natAbs ≤ 2 * (n + 1))
    (hnot : 2 * n < (2 * px - 1).natAbs + (2 * (py + 1) - 1).natAbs)
    (hr : (2 * rx - 1).natAbs + (2 * ry - 1).natAbs ≤ 2 * (n + 1))
    (hr_adj : (px - rx).natAbs + (py + 1 - ry).natAbs = 1)
    (hr_ne : ¬(rx = px ∧ ry = py))
    (hq_eq : (qx = px + 1 ∨ qx = px - 1) ∧ qy = py) :
    rx = qx ∧ ry = qy + 1 := by
  rcases hq_eq with ⟨hqx | hqx, hqy⟩
  · rw [hqx, hqy] at hq ⊢
    rw [hqx] at hpar
    exact outer_shell_one (hpar.1 rfl) hp hq hpv hnot hr hr_adj hr_ne
  · rw [hqx, hqy] at hq ⊢
    rw [hqx] at hpar
    have hpar' : (1 - px + py + n) % 2 = 0 := by have := hpar.2 rfl; omega
    have h := outer_shell_one (n := n) (px := 1 - px) (py := py) (rx := 1 - rx) (ry := ry)
      hpar' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega

private lemma outer_shell_case {n : ℕ} {px py qx qy rx ry vx vy : ℤ}
    (hpar : (px + py + n + 1) % 2 =
      if (vx = 0 ∧ vy = 1 ∧ qx = px + 1 ∨ vx = 0 ∧ vy = -1 ∧ qx = px - 1 ∨
          vy = 0 ∧ vx = 1 ∧ qy = py + 1 ∨ vy = 0 ∧ vx = -1 ∧ qy = py - 1) then 1 else 0)
    (hp : (2 * px - 1).natAbs + (2 * py - 1).natAbs ≤ 2 * (n + 1))
    (hq : (2 * qx - 1).natAbs + (2 * qy - 1).natAbs ≤ 2 * (n + 1))
    (hpv : (2 * (px + vx) - 1).natAbs + (2 * (py + vy) - 1).natAbs ≤ 2 * (n + 1))
    (hnot : 2 * n < (2 * (px + vx) - 1).natAbs + (2 * (py + vy) - 1).natAbs)
    (hr : (2 * rx - 1).natAbs + (2 * ry - 1).natAbs ≤ 2 * (n + 1))
    (hr_adj : (px + vx - rx).natAbs + (py + vy - ry).natAbs = 1)
    (hr_ne : ¬(rx = px ∧ ry = py))
    (hq_adj : (px - qx).natAbs + (py - qy).natAbs = 1)
    (hperp : (qx - px) * vx + (qy - py) * vy = 0)
    (hv : (vx = 0 ∧ (vy = 1 ∨ vy = -1)) ∨ (vy = 0 ∧ (vx = 1 ∨ vx = -1))) :
    rx = qx + vx ∧ ry = qy + vy := by
  have hflip : ∀ z : ℤ, (2 * (1 - z) - 1).natAbs = (2 * z - 1).natAbs := fun z => by omega
  rcases hv with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · have hq_eq : (qx = px + 1 ∨ qx = px - 1) ∧ qy = py := by
      clear hp hq hpv hnot hr hr_adj hr_ne
      simp only [mul_zero, zero_add, mul_one] at hperp
      omega
    have hpar0 : (qx = px + 1 → (px + py + n) % 2 = 0) ∧
        (qx = px - 1 → (px + py + n) % 2 = 1) := by
      clear hp hq hpv hnot hr hr_adj hr_ne
      constructor <;> intro h1 <;> simp [h1] at hpar <;> omega
    have h := outer_shell_vert hpar0 hp hq (by simpa using hpv) (by simpa using hnot) hr
      (by simpa using hr_adj) hr_ne hq_eq
    omega
  · have hq_eq : (qx = px + 1 ∨ qx = px - 1) ∧ qy = py := by
      clear hp hq hpv hnot hr hr_adj hr_ne hpar
      simp only [mul_zero, zero_add, mul_neg, mul_one, neg_eq_zero] at hperp
      omega
    have hpar0 : (qx = px + 1 → (px + (1 - py) + n) % 2 = 0) ∧
        (qx = px - 1 → (px + (1 - py) + n) % 2 = 1) := by
      clear hp hq hpv hnot hr hr_adj hr_ne
      constructor <;> intro h1 <;> simp [h1] at hpar <;> omega
    clear hpar hperp hq_adj
    have h := outer_shell_vert hpar0 (px := px) (py := 1 - py) (qx := qx) (qy := 1 - qy)
      (rx := rx) (ry := 1 - ry)
      (by rw [hflip]; exact hp) (by rw [hflip]; exact hq)
      (by rw [show (1 - py + 1) = 1 - (py + -1) by ring, hflip]; simpa using hpv)
      (by rw [show (1 - py + 1) = 1 - (py + -1) by ring, hflip]; simpa using hnot)
      (by rw [hflip]; exact hr) (by clear hp hq hpv hnot hr hr_ne; omega)
      (by omega) (by omega)
    omega
  · have hq_eq : (qy = py + 1 ∨ qy = py - 1) ∧ qx = px := by
      clear hp hq hpv hnot hr hr_adj hr_ne hpar
      simp only [mul_one, mul_zero, add_zero] at hperp
      omega
    have hpar0 : (qy = py + 1 → (py + px + n) % 2 = 0) ∧
        (qy = py - 1 → (py + px + n) % 2 = 1) := by
      clear hp hq hpv hnot hr hr_adj hr_ne
      constructor <;> intro h1 <;> simp [h1] at hpar <;> omega
    clear hpar hperp hq_adj
    have h := outer_shell_vert hpar0 (px := py) (py := px) (qx := qy) (qy := qx)
      (rx := ry) (ry := rx)
      (by rw [add_comm]; exact hp) (by rw [add_comm]; exact hq)
      (by rw [add_comm]; simpa using hpv) (by rw [add_comm]; simpa using hnot)
      (by rw [add_comm]; exact hr) (by rw [add_comm]; simpa using hr_adj)
      (by omega) hq_eq
    omega
  · have hq_eq : (qy = py + 1 ∨ qy = py - 1) ∧ qx = px := by
      clear hp hq hpv hnot hr hr_adj hr_ne hpar
      simp only [mul_neg, mul_one, mul_zero, add_zero, neg_eq_zero] at hperp
      omega
    have hpar0 : (qy = py + 1 → (py + (1 - px) + n) % 2 = 0) ∧
        (qy = py - 1 → (py + (1 - px) + n) % 2 = 1) := by
      clear hp hq hpv hnot hr hr_adj hr_ne
      constructor <;> intro h1 <;> simp [h1] at hpar <;> omega
    clear hpar hperp hq_adj
    have h := outer_shell_vert hpar0 (px := py) (py := 1 - px) (qx := qy) (qy := 1 - qx)
      (rx := ry) (ry := 1 - rx)
      (by rw [hflip, add_comm]; exact hp) (by rw [hflip, add_comm]; exact hq)
      (by rw [show (1 - px + 1) = 1 - (px + -1) by ring, hflip, add_comm]; simpa using hpv)
      (by rw [show (1 - px + 1) = 1 - (px + -1) by ring, hflip, add_comm]; simpa using hnot)
      (by rw [hflip, add_comm]; exact hr) (by rw [add_comm]; omega)
      (by omega) (by omega)
    omega

private lemma outer_shell_mate {n : ℕ} (T : Tiling (n + 1)) {p : ℤ × ℤ}
    (hp : p ∈ AD (n + 1)) (hnot : p + slide (n + 1) p (T.mate p) ∉ AD n) :
    T.mate (p + slide (n + 1) p (T.mate p)) = T.mate p + slide (n + 1) p (T.mate p) := by
  have hpv : p + slide (n + 1) p (T.mate p) ∈ AD (n + 1) := slide_mem_AD_top T hp
  have hq_mem := T.mate_mem p hp
  have hr_mem := T.mate_mem (p + slide (n + 1) p (T.mate p)) hpv
  have hr_adj := T.mate_adj (p + slide (n + 1) p (T.mate p)) hpv
  have hadj := T.mate_adj p hp
  have hr_ne : T.mate (p + slide (n + 1) p (T.mate p)) ≠ p := by
    intro heq
    have := congrArg T.mate heq
    rw [T.mate_invol (p + slide (n + 1) p (T.mate p)) hpv] at this
    exact slide_perp hadj this
  rw [mem_AD_iff] at hp hq_mem hpv hr_mem hnot
  unfold adj at hadj hr_adj
  have hnot' : 2 * n < (2 * (p + slide (n + 1) p (T.mate p)).1 - 1).natAbs +
      (2 * (p + slide (n + 1) p (T.mate p)).2 - 1).natAbs := by omega
  have hperp : ((T.mate p).1 - p.1) * (slide (n + 1) p (T.mate p)).1 +
      ((T.mate p).2 - p.2) * (slide (n + 1) p (T.mate p)).2 = 0 := by
    rcases (by omega : (T.mate p).1 = p.1 ∨ (T.mate p).2 = p.2) with h | h <;>
    · unfold slide; cases black (n + 1) p <;> simp [h]
  have hv_unit : ((slide (n + 1) p (T.mate p)).1 = 0 ∧
      ((slide (n + 1) p (T.mate p)).2 = 1 ∨ (slide (n + 1) p (T.mate p)).2 = -1)) ∨
      ((slide (n + 1) p (T.mate p)).2 = 0 ∧
      ((slide (n + 1) p (T.mate p)).1 = 1 ∨ (slide (n + 1) p (T.mate p)).1 = -1)) := by
    unfold slide
    rcases (by omega : (T.mate p).1 = p.1 + 1 ∧ (T.mate p).2 = p.2 ∨
        (T.mate p).1 = p.1 - 1 ∧ (T.mate p).2 = p.2 ∨
        (T.mate p).1 = p.1 ∧ (T.mate p).2 = p.2 + 1 ∨
        (T.mate p).1 = p.1 ∧ (T.mate p).2 = p.2 - 1) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · cases black (n + 1) p <;> simp [h1, h2]
  have hpar : (p.1 + p.2 + ↑n + 1) % 2 =
      if ((slide (n + 1) p (T.mate p)).1 = 0 ∧ (slide (n + 1) p (T.mate p)).2 = 1 ∧
          (T.mate p).1 = p.1 + 1 ∨
          (slide (n + 1) p (T.mate p)).1 = 0 ∧ (slide (n + 1) p (T.mate p)).2 = -1 ∧
          (T.mate p).1 = p.1 - 1 ∨
          (slide (n + 1) p (T.mate p)).2 = 0 ∧ (slide (n + 1) p (T.mate p)).1 = 1 ∧
          (T.mate p).2 = p.2 + 1 ∨
          (slide (n + 1) p (T.mate p)).2 = 0 ∧ (slide (n + 1) p (T.mate p)).1 = -1 ∧
          (T.mate p).2 = p.2 - 1) then 1 else 0 := by
    unfold slide
    rcases (by omega : (T.mate p).1 = p.1 + 1 ∧ (T.mate p).2 = p.2 ∨
        (T.mate p).1 = p.1 - 1 ∧ (T.mate p).2 = p.2 ∨
        (T.mate p).1 = p.1 ∧ (T.mate p).2 = p.2 + 1 ∨
        (T.mate p).1 = p.1 ∧ (T.mate p).2 = p.2 - 1) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · cases hb : black (n + 1) p <;> simp only [black, decide_eq_true_eq, decide_eq_false_iff_not] at hb <;>
        simp [h1, h2] <;> omega
  have hres := outer_shell_case hpar hp hq_mem hpv hnot' hr_mem hr_adj
    (fun ⟨h1, h2⟩ => hr_ne (Prod.ext h1 h2)) hadj hperp hv_unit
  exact Prod.ext hres.1 hres.2

private lemma exists_sq_of_adj_slide {m : ℕ} {p q : ℤ × ℤ} (h : adj p q) :
    ∃ a b : ℤ, (a + b + m) % 2 = 1 ∧ p ∈ sq a b ∧ q ∈ sq a b ∧
      p + slide m p q ∈ sq a b ∧ q + slide m p q ∈ sq a b := by
  unfold adj at h
  rcases (by omega : q.1 = p.1 + 1 ∧ q.2 = p.2 ∨ q.1 = p.1 - 1 ∧ q.2 = p.2 ∨
      q.1 = p.1 ∧ q.2 = p.2 + 1 ∨ q.1 = p.1 ∧ q.2 = p.2 - 1) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · cases hb : black m p
    · have hpar : (p.1 + p.2 + m) % 2 = 1 := by
        simp only [black, decide_eq_false_iff_not] at hb
        omega
      have hv : slide m p q = (-(p.2 - q.2), -(p.1 - q.1)) := by simp [slide, hb]
      rcases (by omega : (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
          (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1)) with
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
      · refine ⟨p.1, p.2, by omega, ?_, ?_, ?_, ?_⟩ <;>
          simp [hv, mem_sq_iff] <;> omega
      · refine ⟨p.1 - 1, p.2 - 1, by omega, ?_, ?_, ?_, ?_⟩ <;>
          simp [hv, mem_sq_iff] <;> omega
      · refine ⟨p.1, p.2, by omega, ?_, ?_, ?_, ?_⟩ <;>
          simp [hv, mem_sq_iff] <;> omega
      · refine ⟨p.1 - 1, p.2 - 1, by omega, ?_, ?_, ?_, ?_⟩ <;>
          simp [hv, mem_sq_iff] <;> omega
    · have hpar : (p.1 + p.2 + m) % 2 = 0 := by
        simp only [black, decide_eq_true_eq] at hb
        exact hb
      have hv : slide m p q = (-(q.2 - p.2), -(q.1 - p.1)) := by simp [slide, hb]
      rcases (by omega : (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
          (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1)) with
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
      · refine ⟨p.1, p.2 - 1, by omega, ?_, ?_, ?_, ?_⟩ <;>
          simp [hv, mem_sq_iff] <;> omega
      · refine ⟨p.1 - 1, p.2, by omega, ?_, ?_, ?_, ?_⟩ <;>
          simp [hv, mem_sq_iff] <;> omega
      · refine ⟨p.1 - 1, p.2, by omega, ?_, ?_, ?_, ?_⟩ <;>
          simp [hv, mem_sq_iff] <;> omega
      · refine ⟨p.1, p.2 - 1, by omega, ?_, ?_, ?_, ?_⟩ <;>
          simp [hv, mem_sq_iff] <;> omega

private lemma mem_colliding_of_four {m : ℕ} (T : Tiling m) {a b : ℤ} {p q r s : ℤ × ℤ}
    (hpar : (a + b + m) % 2 = 1)
    (hp : p ∈ sq a b) (hq : q ∈ sq a b) (hr : r ∈ sq a b) (hs : s ∈ sq a b)
    (hpq : T.mate p = q) (hrs : T.mate r = s)
    (hne : p ≠ r) (hne2 : p ≠ s) (hadj1 : adj p q) (hadj2 : adj r s)
    (hsub : sq a b ⊆ AD m) :
    p ∈ collidingCells m T := by
  refine mem_collidingCells_of_parallel T hpar hsub ?_ hp
  have h1 : p ∈ AD m := hsub hp
  have h2 : r ∈ AD m := hsub hr
  have hqp : T.mate q = p := by rw [← hpq]; exact T.mate_invol p h1
  have hsr : T.mate s = r := by rw [← hrs]; exact T.mate_invol r h2
  have hp_ne_q : p ≠ q := by unfold adj at hadj1; intro heq; rw [heq] at hadj1; omega
  have hr_ne_s : r ≠ s := by unfold adj at hadj2; intro heq; rw [heq] at hadj2; omega
  have hq_ne_r : q ≠ r := fun heq => hne2 (by rw [← hqp, heq, hrs])
  have hq_ne_s : q ≠ s := fun heq => hne (by rw [← hqp, heq, hsr])
  have h_eq : ({p, q, r, s} : Finset (ℤ × ℤ)) = sq a b := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    · rw [card_sq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hp_ne_q, hne, hne2, hq_ne_r, hq_ne_s, hr_ne_s]
  have hab_mem : (a, b) ∈ ({p, q, r, s} : Finset (ℤ × ℤ)) := by
    rw [h_eq, mem_sq_iff]; omega
  have ha1b_mem : (a + 1, b) ∈ ({p, q, r, s} : Finset (ℤ × ℤ)) := by
    rw [h_eq, mem_sq_iff]; omega
  have hab1_mem : (a, b + 1) ∈ ({p, q, r, s} : Finset (ℤ × ℤ)) := by
    rw [h_eq, mem_sq_iff]; omega
  have hmate_mem : ∀ {x : ℤ × ℤ}, x ∈ ({p, q, r, s} : Finset (ℤ × ℤ)) →
      T.mate x ∈ sq a b ∧ adj x (T.mate x) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨by rw [hpq]; exact hq, by rw [hpq]; exact hadj1⟩
    · exact ⟨by rw [hqp]; exact hp, by rw [hqp]; exact adj_symm hadj1⟩
    · exact ⟨by rw [hrs]; exact hs, by rw [hrs]; exact hadj2⟩
    · exact ⟨by rw [hsr]; exact hr, by rw [hsr]; exact adj_symm hadj2⟩
  have hmate_ab : T.mate (a, b) = (a + 1, b) ∨ T.mate (a, b) = (a, b + 1) := by
    obtain ⟨hm_sq, hm_adj⟩ := hmate_mem hab_mem
    rw [mem_sq_iff] at hm_sq
    unfold adj at hm_adj
    rcases (by omega : (T.mate (a, b)).1 = a + 1 ∧ (T.mate (a, b)).2 = b ∨
        (T.mate (a, b)).1 = a ∧ (T.mate (a, b)).2 = b + 1) with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inl (Prod.ext h1' h2')
    · exact Or.inr (Prod.ext h1' h2')
  have hab_sq : (a, b) ∈ sq a b := by rw [mem_sq_iff]; omega
  have ha1b_sq : (a + 1, b) ∈ sq a b := by rw [mem_sq_iff]; omega
  have hab1_sq : (a, b + 1) ∈ sq a b := by rw [mem_sq_iff]; omega
  rcases hmate_ab with h_hor | h_ver
  · left
    refine ⟨h_hor, ?_⟩
    obtain ⟨hm_sq, hm_adj⟩ := hmate_mem hab1_mem
    have hne_ab : T.mate (a, b + 1) ≠ (a, b) := by
      intro heq
      have := congrArg T.mate heq
      rw [T.mate_invol _ (hsub hab1_sq), h_hor] at this
      exact absurd (congrArg Prod.fst this) (by omega)
    have hne_a1b : T.mate (a, b + 1) ≠ (a + 1, b) := by
      intro heq
      have := congrArg T.mate heq
      rw [T.mate_invol _ (hsub hab1_sq), ← h_hor, T.mate_invol _ (hsub hab_sq)] at this
      exact absurd (congrArg Prod.snd this) (by omega)
    rw [mem_sq_iff] at hm_sq
    unfold adj at hm_adj
    simp only [ne_eq, Prod.ext_iff] at hne_ab hne_a1b
    ext <;> omega
  · right
    refine ⟨h_ver, ?_⟩
    obtain ⟨hm_sq, hm_adj⟩ := hmate_mem ha1b_mem
    have hne_ab : T.mate (a + 1, b) ≠ (a, b) := by
      intro heq
      have := congrArg T.mate heq
      rw [T.mate_invol _ (hsub ha1b_sq), h_ver] at this
      exact absurd (congrArg Prod.snd this) (by omega)
    have hne_ab1 : T.mate (a + 1, b) ≠ (a, b + 1) := by
      intro heq
      have := congrArg T.mate heq
      rw [T.mate_invol _ (hsub ha1b_sq), ← h_ver, T.mate_invol _ (hsub hab_sq)] at this
      exact absurd (congrArg Prod.fst this) (by omega)
    rw [mem_sq_iff] at hm_sq
    unfold adj at hm_adj
    simp only [ne_eq, Prod.ext_iff] at hne_ab hne_ab1
    ext <;> omega

lemma slide_mem_AD {n : ℕ} (T : Tiling (n + 1)) {p : ℤ × ℤ}
    (hp : p ∈ AD (n + 1) \ collidingCells (n + 1) T) :
    p + slide (n + 1) p (T.mate p) ∈ AD n := by
  have hp_mem := (Finset.mem_sdiff.mp hp).1
  have hp_not := (Finset.mem_sdiff.mp hp).2
  have hadj := T.mate_adj p hp_mem
  have hq_mem := T.mate_mem p hp_mem
  by_contra hnot
  let v := slide (n + 1) p (T.mate p)
  have hpv_mem : p + v ∈ AD (n + 1) := slide_mem_AD_top T hp_mem
  have hqv_mem : T.mate p + v ∈ AD (n + 1) := by
    have hsymm : v = slide (n + 1) (T.mate p) (T.mate (T.mate p)) := by
      rw [T.mate_invol p hp_mem]
      exact slide_symm (n + 1) hadj
    rw [hsymm]
    exact slide_mem_AD_top T hq_mem
  have hr_eq : T.mate (p + v) = T.mate p + v := outer_shell_mate T hp_mem hnot
  apply hp_not
  obtain ⟨a, b, hpar, hp_sq, hq_sq, hpv_sq, hqv_sq⟩ := exists_sq_of_adj_slide (m := n + 1) hadj
  have hadj2 : adj (p + v) (T.mate p + v) := adj_add_slide (n + 1) hadj
  have hne1 : p ≠ T.mate p := fun heq => by unfold adj at hadj; rw [← heq] at hadj; omega
  have hv_ne0 : v ≠ 0 := by
    intro hv0
    dsimp only [v] at hv0
    unfold slide at hv0
    unfold adj at hadj
    cases hb : black (n + 1) p <;> simp [hb] at hv0 <;> omega
  have hne2 : p ≠ p + v := fun heq => hv_ne0 (by
    have := congrArg (· - p) heq; simpa using this.symm)
  have hne3 : p ≠ T.mate p + v := fun heq =>
    slide_perp (m := n + 1) (adj_symm hadj) (by rw [← slide_symm (n + 1) hadj]; exact heq.symm)
  refine mem_colliding_of_four T hpar hp_sq hq_sq hpv_sq hqv_sq rfl hr_eq hne2 hne3 hadj hadj2 ?_
  have hq_ne_pv : T.mate p ≠ p + v := fun heq => slide_perp hadj heq.symm
  have hq_ne_qv : T.mate p ≠ T.mate p + v := fun heq => hv_ne0 (by
    have := congrArg (· - T.mate p) heq; simpa using this.symm)
  have hpv_ne_qv : p + v ≠ T.mate p + v := fun heq => hne1 (by
    have := congrArg (· - v) heq; simpa using this)
  have hsub4 : ({p, T.mate p, p + v, T.mate p + v} : Finset (ℤ × ℤ)) = sq a b := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    · rw [card_sq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hne1, hne2, hne3, hq_ne_pv, hq_ne_qv, hpv_ne_qv]
  intro z hz
  rw [← hsub4] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> assumption

lemma AD_subset_succ (n : ℕ) : AD n ⊆ AD (n + 1) := by
  intro p hp
  rw [mem_AD_iff] at hp ⊢
  omega

private lemma slide_eq_cases_true {m : ℕ} {p q c : ℤ × ℤ}
    (hadj : adj p q) (hb : black m p = true) (hc : p + slide m p q = c) :
    (p = (c.1, c.2 - 1) ∧ q = (c.1 - 1, c.2 - 1)) ∨
    (p = (c.1, c.2 + 1) ∧ q = (c.1 + 1, c.2 + 1)) ∨
    (p = (c.1 - 1, c.2) ∧ q = (c.1 - 1, c.2 - 1)) ∨
    (p = (c.1 + 1, c.2) ∧ q = (c.1 + 1, c.2 + 1)) := by
  unfold adj at hadj
  have hs : slide m p q = (-(q.2 - p.2), -(q.1 - p.1)) := by simp [slide, hb]
  rw [hs] at hc
  rcases (by omega : q.1 = p.1 + 1 ∧ q.2 = p.2 ∨ q.1 = p.1 - 1 ∧ q.2 = p.2 ∨
      q.1 = p.1 ∧ q.2 = p.2 + 1 ∨ q.1 = p.1 ∧ q.2 = p.2 - 1) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hc ⊢
    omega

private lemma slide_eq_cases_false {m : ℕ} {p q c : ℤ × ℤ}
    (hadj : adj p q) (hb : black m p = false) (hc : p + slide m p q = c) :
    (p = (c.1, c.2 - 1) ∧ q = (c.1 + 1, c.2 - 1)) ∨
    (p = (c.1, c.2 + 1) ∧ q = (c.1 - 1, c.2 + 1)) ∨
    (p = (c.1 - 1, c.2) ∧ q = (c.1 - 1, c.2 + 1)) ∨
    (p = (c.1 + 1, c.2) ∧ q = (c.1 + 1, c.2 - 1)) := by
  unfold adj at hadj
  have hs : slide m p q = (-(p.2 - q.2), -(p.1 - q.1)) := by simp [slide, hb]
  rw [hs] at hc
  rcases (by omega : q.1 = p.1 + 1 ∧ q.2 = p.2 ∨ q.1 = p.1 - 1 ∧ q.2 = p.2 ∨
      q.1 = p.1 ∧ q.2 = p.2 + 1 ∨ q.1 = p.1 ∧ q.2 = p.2 - 1) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hc ⊢
    omega

private lemma slide_injOn_false_aux {n : ℕ} (T : Tiling (n + 1)) {p₁ p₂ c : ℤ × ℤ}
    (hp₁_mem : p₁ ∈ AD (n + 1)) (hp₁_not : p₁ ∉ collidingCells (n + 1) T)
    (hp₂_mem : p₂ ∈ AD (n + 1)) (hp₂_not : p₂ ∉ collidingCells (n + 1) T)
    (hc_mem : c ∈ AD (n + 1)) (hbc' : (c.1 + c.2 + (n + 1)) % 2 = 0)
    (hc1 : (p₁ = (c.1, c.2 - 1) ∧ T.mate p₁ = (c.1 + 1, c.2 - 1)) ∨
           (p₁ = (c.1, c.2 + 1) ∧ T.mate p₁ = (c.1 - 1, c.2 + 1)) ∨
           (p₁ = (c.1 - 1, c.2) ∧ T.mate p₁ = (c.1 - 1, c.2 + 1)) ∨
           (p₁ = (c.1 + 1, c.2) ∧ T.mate p₁ = (c.1 + 1, c.2 - 1)))
    (hc2 : (p₂ = (c.1, c.2 - 1) ∧ T.mate p₂ = (c.1 + 1, c.2 - 1)) ∨
           (p₂ = (c.1, c.2 + 1) ∧ T.mate p₂ = (c.1 - 1, c.2 + 1)) ∨
           (p₂ = (c.1 - 1, c.2) ∧ T.mate p₂ = (c.1 - 1, c.2 + 1)) ∨
           (p₂ = (c.1 + 1, c.2) ∧ T.mate p₂ = (c.1 + 1, c.2 - 1)))
    (hrc : T.mate c = (c.1 + 1, c.2) ∨ T.mate c = (c.1 - 1, c.2) ∨
           T.mate c = (c.1, c.2 + 1) ∨ T.mate c = (c.1, c.2 - 1))
    (hne : p₁ ≠ p₂) (hq_ne : T.mate p₁ ≠ T.mate p₂)
    (hr_ne₁ : T.mate c ≠ p₁) (hr_ne₂ : T.mate c ≠ p₂) : False := by
  have hr_adj : adj c (T.mate c) := T.mate_adj c hc_mem
  have hadj₁ := T.mate_adj p₁ hp₁_mem
  have hadj₂ := T.mate_adj p₂ hp₂_mem
  have hq₁_mem := T.mate_mem p₁ hp₁_mem
  have hq₂_mem := T.mate_mem p₂ hp₂_mem
  have hr_mem := T.mate_mem c hc_mem
  have hcollide : ∀ {p q : ℤ × ℤ} {a b : ℤ},
      p ∈ AD (n + 1) → q ∈ AD (n + 1) → T.mate p = q → adj p q →
      (a + b + (n + 1)) % 2 = 1 →
      p ∈ sq a b → q ∈ sq a b → c ∈ sq a b → T.mate c ∈ sq a b →
      p ≠ c → p ≠ T.mate c → p ∈ collidingCells (n + 1) T := by
    intro p q a b hp' hq' hpq' hadj' hpar hp_sq hq_sq hc_sq hr_sq hne_c hne_r
    refine mem_colliding_of_four T hpar hp_sq hq_sq hc_sq hr_sq hpq' rfl hne_c hne_r hadj' hr_adj ?_
    have hq_ne_c : q ≠ c := fun h => hne_r (by
      have := congrArg T.mate h; rw [← hpq', T.mate_invol p hp'] at this; exact this)
    have hq_ne_r : q ≠ T.mate c := fun h => hne_c (by
      have := congrArg T.mate h; rw [← hpq', T.mate_invol p hp', T.mate_invol c hc_mem] at this; exact this)
    have hc_ne_r : c ≠ T.mate c := fun h => by unfold adj at hr_adj; rw [← h] at hr_adj; omega
    have hp_ne_q : p ≠ q := fun h => by unfold adj at hadj'; rw [← h] at hadj'; omega
    have hsub4 : ({p, q, c, T.mate c} : Finset (ℤ × ℤ)) = sq a b := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · rw [card_sq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp [hp_ne_q, hne_c, hne_r, hq_ne_c, hq_ne_r, hc_ne_r]
    intro z hz; rw [← hsub4] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  rcases hc1 with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ <;>
  rcases hc2 with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ <;>
  (try exact absurd (hp1.trans hp2.symm) hne) <;>
  (try exact absurd (hq1.trans hq2.symm) hq_ne) <;>
  rcases hrc with hr | hr | hr | hr <;>
  (first
  | exact absurd (hr.trans hp1.symm) hr_ne₁
  | exact absurd (hr.trans hp2.symm) hr_ne₂
  | exact hp₁_not (hcollide hp₁_mem hq₁_mem rfl hadj₁ (a := c.1 - 1) (b := c.2) (by omega)
      (by rw [hp1, mem_sq_iff]; omega) (by rw [hq1, mem_sq_iff]; omega)
      (by rw [mem_sq_iff]; omega) (by rw [hr, mem_sq_iff]; omega)
      (by rw [hp1]; intro h; rw [Prod.ext_iff] at h; omega)
      (by rw [hp1, hr]; intro h; rw [Prod.ext_iff] at h; omega))
  | exact hp₁_not (hcollide hp₁_mem hq₁_mem rfl hadj₁ (a := c.1) (b := c.2 - 1) (by omega)
      (by rw [hp1, mem_sq_iff]; omega) (by rw [hq1, mem_sq_iff]; omega)
      (by rw [mem_sq_iff]; omega) (by rw [hr, mem_sq_iff]; omega)
      (by rw [hp1]; intro h; rw [Prod.ext_iff] at h; omega)
      (by rw [hp1, hr]; intro h; rw [Prod.ext_iff] at h; omega))
  | exact hp₂_not (hcollide hp₂_mem hq₂_mem rfl hadj₂ (a := c.1 - 1) (b := c.2) (by omega)
      (by rw [hp2, mem_sq_iff]; omega) (by rw [hq2, mem_sq_iff]; omega)
      (by rw [mem_sq_iff]; omega) (by rw [hr, mem_sq_iff]; omega)
      (by rw [hp2]; intro h; rw [Prod.ext_iff] at h; omega)
      (by rw [hp2, hr]; intro h; rw [Prod.ext_iff] at h; omega))
  | exact hp₂_not (hcollide hp₂_mem hq₂_mem rfl hadj₂ (a := c.1) (b := c.2 - 1) (by omega)
      (by rw [hp2, mem_sq_iff]; omega) (by rw [hq2, mem_sq_iff]; omega)
      (by rw [mem_sq_iff]; omega) (by rw [hr, mem_sq_iff]; omega)
      (by rw [hp2]; intro h; rw [Prod.ext_iff] at h; omega)
      (by rw [hp2, hr]; intro h; rw [Prod.ext_iff] at h; omega)))

private lemma slide_injOn_true_aux {n : ℕ} (T : Tiling (n + 1)) {p₁ p₂ c : ℤ × ℤ}
    (hp₁_mem : p₁ ∈ AD (n + 1)) (hp₁_not : p₁ ∉ collidingCells (n + 1) T)
    (hp₂_mem : p₂ ∈ AD (n + 1)) (hp₂_not : p₂ ∉ collidingCells (n + 1) T)
    (hc_mem : c ∈ AD (n + 1)) (hbc' : (c.1 + c.2 + (n + 1)) % 2 = 1)
    (hc1 : (p₁ = (c.1, c.2 - 1) ∧ T.mate p₁ = (c.1 - 1, c.2 - 1)) ∨
           (p₁ = (c.1, c.2 + 1) ∧ T.mate p₁ = (c.1 + 1, c.2 + 1)) ∨
           (p₁ = (c.1 - 1, c.2) ∧ T.mate p₁ = (c.1 - 1, c.2 - 1)) ∨
           (p₁ = (c.1 + 1, c.2) ∧ T.mate p₁ = (c.1 + 1, c.2 + 1)))
    (hc2 : (p₂ = (c.1, c.2 - 1) ∧ T.mate p₂ = (c.1 - 1, c.2 - 1)) ∨
           (p₂ = (c.1, c.2 + 1) ∧ T.mate p₂ = (c.1 + 1, c.2 + 1)) ∨
           (p₂ = (c.1 - 1, c.2) ∧ T.mate p₂ = (c.1 - 1, c.2 - 1)) ∨
           (p₂ = (c.1 + 1, c.2) ∧ T.mate p₂ = (c.1 + 1, c.2 + 1)))
    (hrc : T.mate c = (c.1 + 1, c.2) ∨ T.mate c = (c.1 - 1, c.2) ∨
           T.mate c = (c.1, c.2 + 1) ∨ T.mate c = (c.1, c.2 - 1))
    (hne : p₁ ≠ p₂) (hq_ne : T.mate p₁ ≠ T.mate p₂)
    (hr_ne₁ : T.mate c ≠ p₁) (hr_ne₂ : T.mate c ≠ p₂) : False := by
  have hr_adj : adj c (T.mate c) := T.mate_adj c hc_mem
  have hadj₁ := T.mate_adj p₁ hp₁_mem
  have hadj₂ := T.mate_adj p₂ hp₂_mem
  have hq₁_mem := T.mate_mem p₁ hp₁_mem
  have hq₂_mem := T.mate_mem p₂ hp₂_mem
  have hr_mem := T.mate_mem c hc_mem
  have hcollide : ∀ {p q : ℤ × ℤ} {a b : ℤ},
      p ∈ AD (n + 1) → q ∈ AD (n + 1) → T.mate p = q → adj p q →
      (a + b + (n + 1)) % 2 = 1 →
      p ∈ sq a b → q ∈ sq a b → c ∈ sq a b → T.mate c ∈ sq a b →
      p ≠ c → p ≠ T.mate c → p ∈ collidingCells (n + 1) T := by
    intro p q a b hp' hq' hpq' hadj' hpar hp_sq hq_sq hc_sq hr_sq hne_c hne_r
    refine mem_colliding_of_four T hpar hp_sq hq_sq hc_sq hr_sq hpq' rfl hne_c hne_r hadj' hr_adj ?_
    have hq_ne_c : q ≠ c := fun h => hne_r (by
      have := congrArg T.mate h; rw [← hpq', T.mate_invol p hp'] at this; exact this)
    have hq_ne_r : q ≠ T.mate c := fun h => hne_c (by
      have := congrArg T.mate h; rw [← hpq', T.mate_invol p hp', T.mate_invol c hc_mem] at this; exact this)
    have hc_ne_r : c ≠ T.mate c := fun h => by unfold adj at hr_adj; rw [← h] at hr_adj; omega
    have hp_ne_q : p ≠ q := fun h => by unfold adj at hadj'; rw [← h] at hadj'; omega
    have hsub4 : ({p, q, c, T.mate c} : Finset (ℤ × ℤ)) = sq a b := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · rw [card_sq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp [hp_ne_q, hne_c, hne_r, hq_ne_c, hq_ne_r, hc_ne_r]
    intro z hz; rw [← hsub4] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  rcases hc1 with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ <;>
  rcases hc2 with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ <;>
  (try exact absurd (hp1.trans hp2.symm) hne) <;>
  (try exact absurd (hq1.trans hq2.symm) hq_ne) <;>
  rcases hrc with hr | hr | hr | hr <;>
  (first
  | exact absurd (hr.trans hp1.symm) hr_ne₁
  | exact absurd (hr.trans hp2.symm) hr_ne₂
  | exact hp₁_not (hcollide hp₁_mem hq₁_mem rfl hadj₁ (a := c.1 - 1) (b := c.2 - 1) (by omega)
      (by rw [hp1, mem_sq_iff]; omega) (by rw [hq1, mem_sq_iff]; omega)
      (by rw [mem_sq_iff]; omega) (by rw [hr, mem_sq_iff]; omega)
      (by rw [hp1]; intro h; rw [Prod.ext_iff] at h; omega)
      (by rw [hp1, hr]; intro h; rw [Prod.ext_iff] at h; omega))
  | exact hp₁_not (hcollide hp₁_mem hq₁_mem rfl hadj₁ (a := c.1) (b := c.2) (by omega)
      (by rw [hp1, mem_sq_iff]; omega) (by rw [hq1, mem_sq_iff]; omega)
      (by rw [mem_sq_iff]; omega) (by rw [hr, mem_sq_iff]; omega)
      (by rw [hp1]; intro h; rw [Prod.ext_iff] at h; omega)
      (by rw [hp1, hr]; intro h; rw [Prod.ext_iff] at h; omega))
  | exact hp₂_not (hcollide hp₂_mem hq₂_mem rfl hadj₂ (a := c.1 - 1) (b := c.2 - 1) (by omega)
      (by rw [hp2, mem_sq_iff]; omega) (by rw [hq2, mem_sq_iff]; omega)
      (by rw [mem_sq_iff]; omega) (by rw [hr, mem_sq_iff]; omega)
      (by rw [hp2]; intro h; rw [Prod.ext_iff] at h; omega)
      (by rw [hp2, hr]; intro h; rw [Prod.ext_iff] at h; omega))
  | exact hp₂_not (hcollide hp₂_mem hq₂_mem rfl hadj₂ (a := c.1) (b := c.2) (by omega)
      (by rw [hp2, mem_sq_iff]; omega) (by rw [hq2, mem_sq_iff]; omega)
      (by rw [mem_sq_iff]; omega) (by rw [hr, mem_sq_iff]; omega)
      (by rw [hp2]; intro h; rw [Prod.ext_iff] at h; omega)
      (by rw [hp2, hr]; intro h; rw [Prod.ext_iff] at h; omega)))

lemma slide_injOn {n : ℕ} (T : Tiling (n + 1)) :
    Set.InjOn (fun p => p + slide (n + 1) p (T.mate p))
      ((AD (n + 1) \ collidingCells (n + 1) T : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  by_contra hne
  rw [Finset.mem_coe] at hp₁ hp₂
  have hp₁_mem : p₁ ∈ AD (n + 1) := (Finset.mem_sdiff.mp hp₁).1
  have hp₁_not : p₁ ∉ collidingCells (n + 1) T := (Finset.mem_sdiff.mp hp₁).2
  have hp₂_mem : p₂ ∈ AD (n + 1) := (Finset.mem_sdiff.mp hp₂).1
  have hp₂_not : p₂ ∉ collidingCells (n + 1) T := (Finset.mem_sdiff.mp hp₂).2
  obtain ⟨c, hc_eq⟩ : ∃ c : ℤ × ℤ, p₁ + slide (n + 1) p₁ (T.mate p₁) = c := ⟨_, rfl⟩
  have hc_n : c ∈ AD n := by rw [← hc_eq]; exact slide_mem_AD T hp₁
  have hc_mem : c ∈ AD (n + 1) := AD_subset_succ n hc_n
  have hr_adj : adj c (T.mate c) := T.mate_adj c hc_mem
  have hadj₁ := T.mate_adj p₁ hp₁_mem
  have hadj₂ := T.mate_adj p₂ hp₂_mem
  have hb₁ : black (n + 1) p₁ = black n c := by rw [← hc_eq]; exact (black_add_slide n hadj₁).symm
  have hb₂ : black (n + 1) p₂ = black n c := by
    dsimp only at heq
    rw [← black_add_slide n hadj₂, ← heq, hc_eq]
  have hq_ne : T.mate p₁ ≠ T.mate p₂ := fun h => hne (by
    rw [← T.mate_invol p₁ hp₁_mem, ← T.mate_invol p₂ hp₂_mem, h])
  have hr_ne₁ : T.mate c ≠ p₁ := fun h => by
    have := congrArg T.mate h
    rw [T.mate_invol c hc_mem] at this
    exact slide_perp hadj₁ (hc_eq.trans this)
  have hr_ne₂ : T.mate c ≠ p₂ := fun h => by
    have := congrArg T.mate h
    rw [T.mate_invol c hc_mem] at this
    exact slide_perp hadj₂ ((heq.symm.trans hc_eq).trans this)
  have hrc : T.mate c = (c.1 + 1, c.2) ∨ T.mate c = (c.1 - 1, c.2) ∨
      T.mate c = (c.1, c.2 + 1) ∨ T.mate c = (c.1, c.2 - 1) := by
    unfold adj at hr_adj
    rcases (by omega : (T.mate c).1 = c.1 + 1 ∧ (T.mate c).2 = c.2 ∨
        (T.mate c).1 = c.1 - 1 ∧ (T.mate c).2 = c.2 ∨
        (T.mate c).1 = c.1 ∧ (T.mate c).2 = c.2 + 1 ∨
        (T.mate c).1 = c.1 ∧ (T.mate c).2 = c.2 - 1) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext h1 h2)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext h1 h2)))
  cases hbc : black n c
  · have hbc' : (c.1 + c.2 + (n + 1)) % 2 = 0 := by
      simp only [black, decide_eq_false_iff_not] at hbc; omega
    exact slide_injOn_false_aux T hp₁_mem hp₁_not hp₂_mem hp₂_not hc_mem hbc'
      (slide_eq_cases_false hadj₁ (hb₁.trans hbc) hc_eq)
      (slide_eq_cases_false hadj₂ (hb₂.trans hbc) (heq.symm.trans hc_eq))
      hrc hne hq_ne hr_ne₁ hr_ne₂
  · have hbc' : (c.1 + c.2 + (n + 1)) % 2 = 1 := by
      simp only [black, decide_eq_true_eq] at hbc; omega
    exact slide_injOn_true_aux T hp₁_mem hp₁_not hp₂_mem hp₂_not hc_mem hbc'
      (slide_eq_cases_true hadj₁ (hb₁.trans hbc) hc_eq)
      (slide_eq_cases_true hadj₂ (hb₂.trans hbc) (heq.symm.trans hc_eq))
      hrc hne hq_ne hr_ne₁ hr_ne₂

private def Tiling.swapXY {m : ℕ} (T : Tiling m) : Tiling m where
  mate p := ((T.mate (p.2, p.1)).2, (T.mate (p.2, p.1)).1)
  mate_mem p hp := by
    have h := T.mate_mem (p.2, p.1) (by rw [mem_AD_iff] at hp ⊢; omega)
    rw [mem_AD_iff] at h ⊢; omega
  mate_invol p hp := by
    have h := T.mate_invol (p.2, p.1) (by rw [mem_AD_iff] at hp ⊢; omega)
    ext <;> simp [Prod.ext_iff] at h ⊢ <;> [exact h.2; exact h.1]
  mate_adj p hp := by
    have h := T.mate_adj (p.2, p.1) (by rw [mem_AD_iff] at hp ⊢; omega)
    unfold adj at h ⊢; omega
  mate_out p hp := by
    have h := T.mate_out (p.2, p.1) (by rw [mem_AD_iff] at hp ⊢; omega)
    ext <;> simp [Prod.ext_iff] at h ⊢ <;> [exact h.2; exact h.1]

private def Tiling.rot180 {m : ℕ} (T : Tiling m) : Tiling m where
  mate p := (1 - (T.mate (1 - p.1, 1 - p.2)).1, 1 - (T.mate (1 - p.1, 1 - p.2)).2)
  mate_mem p hp := by
    have h := T.mate_mem (1 - p.1, 1 - p.2) (by rw [mem_AD_iff] at hp ⊢; omega)
    rw [mem_AD_iff] at h ⊢; omega
  mate_invol p hp := by
    have h := T.mate_invol (1 - p.1, 1 - p.2) (by rw [mem_AD_iff] at hp ⊢; omega)
    have h1 : (1 - (1 - (T.mate (1 - p.1, 1 - p.2)).1), 1 - (1 - (T.mate (1 - p.1, 1 - p.2)).2)) =
        T.mate (1 - p.1, 1 - p.2) := by ext <;> ring
    dsimp only; rw [h1, h]; ext <;> ring
  mate_adj p hp := by
    have h := T.mate_adj (1 - p.1, 1 - p.2) (by rw [mem_AD_iff] at hp ⊢; omega)
    unfold adj at h ⊢; omega
  mate_out p hp := by
    have h := T.mate_out (1 - p.1, 1 - p.2) (by rw [mem_AD_iff] at hp ⊢; omega)
    ext <;> simp only [Prod.ext_iff] at h ⊢ <;> omega

private def Tiling.flipX {m : ℕ} (T : Tiling m) : Tiling m where
  mate p := (1 - (T.mate (1 - p.1, p.2)).1, (T.mate (1 - p.1, p.2)).2)
  mate_mem p hp := by
    have h := T.mate_mem (1 - p.1, p.2) (by rw [mem_AD_iff] at hp ⊢; omega)
    rw [mem_AD_iff] at h ⊢; omega
  mate_invol p hp := by
    have h := T.mate_invol (1 - p.1, p.2) (by rw [mem_AD_iff] at hp ⊢; omega)
    have h1 : (1 - (1 - (T.mate (1 - p.1, p.2)).1), (T.mate (1 - p.1, p.2)).2) =
        T.mate (1 - p.1, p.2) := by ext <;> ring
    dsimp only; rw [h1, h]; ext <;> ring
  mate_adj p hp := by
    have h := T.mate_adj (1 - p.1, p.2) (by rw [mem_AD_iff] at hp ⊢; omega)
    unfold adj at h ⊢; omega
  mate_out p hp := by
    have h := T.mate_out (1 - p.1, p.2) (by rw [mem_AD_iff] at hp ⊢; omega)
    ext <;> simp only [Prod.ext_iff] at h ⊢ <;> omega

private def slideSet {n : ℕ} (T : Tiling (n + 1)) : Finset (ℤ × ℤ) :=
  (AD (n + 1) \ collidingCells (n + 1) T).image (fun p => p + slide (n + 1) p (T.mate p))

private lemma mem_slideSet_iff {n : ℕ} (T : Tiling (n + 1)) (z : ℤ × ℤ) :
    z ∈ slideSet T ↔ ∃ p ∈ AD (n + 1) \ collidingCells (n + 1) T,
      p + slide (n + 1) p (T.mate p) = z := by
  simp [slideSet]

private lemma mem_colliding_of_not_mem_slideSet {n : ℕ} (T : Tiling (n + 1))
    {p z : ℤ × ℤ} (hp : p ∈ AD (n + 1)) (hz : z ∉ slideSet T)
    (hslide : p + slide (n + 1) p (T.mate p) = z) :
    p ∈ collidingCells (n + 1) T := by
  by_contra hnot
  exact hz ((mem_slideSet_iff T z).mpr ⟨p, Finset.mem_sdiff.mpr ⟨hp, hnot⟩, hslide⟩)

private lemma not_mem_colliding_of_mate_east {n : ℕ} (T : Tiling (n + 1))
    {x y : ℤ} (hpar : (x + y + n) % 2 = 0)
    (hmate : T.mate (x, y) = (x + 1, y))
    (hnot_par : isParallelBlock (n + 1) T x y = false) :
    (x, y) ∉ collidingCells (n + 1) T := by
  intro hcol
  simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hcol
  rcases hcol with ⟨⟨a, b⟩, ⟨_, hpar', hparb⟩, hmem⟩
  have hm := mate_mem_sq_of_isParallel hparb hmem
  rw [hmate] at hm
  rw [mem_sq_iff] at hmem hm
  have ha : a = x := by omega
  have hb : b = y := by omega
  rw [ha, hb, hnot_par] at hparb
  exact absurd hparb (by decide)

private lemma sq_subset_AD_of_mem {m : ℕ} {a b : ℤ}
    (h1 : (a, b) ∈ AD m) (h2 : (a + 1, b) ∈ AD m)
    (h3 : (a, b + 1) ∈ AD m) (h4 : (a + 1, b + 1) ∈ AD m) :
    sq a b ⊆ AD m := by
  intro z hz
  rcases z with ⟨zx, zy⟩
  rw [mem_sq_iff] at hz
  dsimp only at hz
  rcases hz with ⟨rfl | rfl, rfl | rfl⟩ <;> assumption

private lemma not_mem_colliding_of_mate {n : ℕ} (T : Tiling (n + 1)) {p q : ℤ × ℤ}
    {a b : ℤ} (hpar : (a + b + (n + 1)) % 2 = 1)
    (hp : p ∈ sq a b) (hq : q ∈ sq a b) (hmate : T.mate p = q)
    (hnot : isParallelBlock (n + 1) T a b = false) :
    p ∉ collidingCells (n + 1) T := by
  intro hcol
  simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hcol
  rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hmem⟩
  have hm := mate_mem_sq_of_isParallel hparb hmem
  have hne : p ≠ q := fun heq => by
    have hp_ad : p ∈ AD (n + 1) := by
      simp only [isParallelBlock, decide_eq_true_eq] at hparb; exact hparb.1 hmem
    have hadj := T.mate_adj p hp_ad
    unfold adj at hadj; rw [hmate, heq] at hadj; omega
  rw [hmate] at hm
  rw [mem_sq_iff] at hp hq hmem hm
  simp only [ne_eq, Prod.ext_iff] at hne
  dsimp only at hpar' hmem hm
  have ha : a' = a := by omega
  have hb : b' = b := by omega
  rw [ha, hb, hnot] at hparb
  exact absurd hparb (by decide)

private lemma not_mem_slideSet_west {n : ℕ} (T : Tiling (n + 1))
    {x y : ℤ} (hc : (x, y) ∈ AD n) (hnot : (x, y) ∉ slideSet T)
    (hpar : (x + y + n) % 2 = 0) (hmate : T.mate (x, y) = (x + 1, y)) :
    (x - 1, y) ∉ slideSet T := by
  intro hS
  obtain ⟨p, hp, hslide⟩ := (mem_slideSet_iff T (x - 1, y)).mp hS
  have hp_mem := (Finset.mem_sdiff.mp hp).1
  have hp_not := (Finset.mem_sdiff.mp hp).2
  have hadj := T.mate_adj p hp_mem
  have hb : black (n + 1) p = false := by
    have := black_add_slide n hadj
    rw [hslide] at this
    rw [← this]
    simp only [black, decide_eq_false_iff_not]
    omega
  have hx1_mem : (x - 1, y) ∈ AD (n + 1) := by rw [mem_AD_iff] at hc ⊢; omega
  have hr_mem := T.mate_mem (x - 1, y) hx1_mem
  have hr_adj := T.mate_adj (x - 1, y) hx1_mem
  have hr_ne1 : T.mate (x - 1, y) ≠ (x, y) := fun heq => by
    have := congrArg T.mate heq
    rw [T.mate_invol _ hx1_mem, hmate] at this
    exact absurd (congrArg Prod.fst this) (by omega)
  rcases slide_eq_cases_false hadj hb hslide with
    ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;> dsimp only at hp hp_mem hp_not hq
  · rw [show x - 1 + 1 = x by ring] at hq
    have hq_mem : (x, y - 1) ∈ AD (n + 1) := by rw [← hq]; exact T.mate_mem _ hp_mem
    have hq_not : (x, y - 1) ∉ collidingCells (n + 1) T := by
      intro hcol; apply hp_not
      simp only [collidingCells, Finset.mem_biUnion] at hcol ⊢
      rcases hcol with ⟨b, hb_mem, hqb⟩
      refine ⟨b, hb_mem, ?_⟩
      have := mate_mem_sq_of_isParallel (Finset.mem_filter.mp hb_mem).2.2 hqb
      rwa [← hq, T.mate_invol _ hp_mem] at this
    have hq_mate : T.mate (x, y - 1) = (x - 1, y - 1) := by
      rw [← hq]; exact T.mate_invol _ hp_mem
    have hq_slide : (x, y - 1) + slide (n + 1) (x, y - 1) (T.mate (x, y - 1)) = (x, y) := by
      have hb' : black (n + 1) (x, y - 1) = true := by simp [black]; omega
      simp [slide, hb', hq_mate]
    exact hnot ((mem_slideSet_iff T (x, y)).mpr ⟨(x, y - 1), Finset.mem_sdiff.mpr ⟨hq_mem, hq_not⟩, hq_slide⟩)
  · rw [show x - 1 - 1 = x - 2 by ring] at hq
    have hq_mem : (x - 2, y + 1) ∈ AD (n + 1) := by rw [← hq]; exact T.mate_mem _ hp_mem
    have hq_mate : T.mate (x - 2, y + 1) = (x - 1, y + 1) := by
      rw [← hq]; exact T.mate_invol _ hp_mem
    have hx2_mem : (x - 2, y) ∈ AD (n + 1) := by
      rw [mem_AD_iff] at hc hq_mem ⊢; omega
    have hr_ne2 : T.mate (x - 1, y) ≠ (x - 1, y + 1) := fun heq => by
      have := congrArg T.mate heq
      rw [T.mate_invol _ hx1_mem, hq] at this
      exact absurd (congrArg Prod.fst this) (by omega)
    have hr_ne3 : T.mate (x - 1, y) ≠ (x - 2, y) := fun heq => by
      apply hp_not
      refine mem_collidingCells_of_parallel T (a := x - 2) (b := y) (by omega) ?_ (Or.inl ?_)
        (by rw [mem_sq_iff]; omega)
      · refine sq_subset_AD_of_mem hx2_mem
          (by rw [show x - 2 + 1 = x - 1 by ring]; exact hx1_mem) hq_mem
          (by rw [show x - 2 + 1 = x - 1 by ring]; exact hp_mem)
      · rw [show x - 2 + 1 = x - 1 by ring]
        exact ⟨by rw [← heq]; exact T.mate_invol _ hx1_mem, hq_mate⟩
    have hr_eq : T.mate (x - 1, y) = (x - 1, y - 1) := by
      unfold adj at hr_adj; simp only [ne_eq, Prod.ext_iff] at hr_ne1 hr_ne2 hr_ne3; ext <;> omega
    have hr_slide : (x - 1, y) + slide (n + 1) (x - 1, y) (T.mate (x - 1, y)) = (x, y) := by
      have hb' : black (n + 1) (x - 1, y) = true := by simp [black]; omega
      simp [slide, hb', hr_eq]
    have hr_col := mem_colliding_of_not_mem_slideSet T hx1_mem hnot hr_slide
    have hnot_par : isParallelBlock (n + 1) T (x - 1) (y - 1) = false := by
      by_contra hpar_true
      simp only [Bool.not_eq_false] at hpar_true
      have hm := mate_mem_sq_of_isParallel hpar_true (p := (x, y)) (by rw [mem_sq_iff]; omega)
      rw [hmate, mem_sq_iff] at hm; omega
    exact not_mem_colliding_of_mate T (p := (x - 1, y)) (q := (x - 1, y - 1))
      (a := x - 1) (b := y - 1) (by omega)
      (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) hr_eq hnot_par hr_col
  · rw [show x - 1 - 1 = x - 2 by ring] at hp_mem hp_not hq
    have hq_mem : (x - 2, y + 1) ∈ AD (n + 1) := by rw [← hq]; exact T.mate_mem _ hp_mem
    have hy1_mem : (x - 1, y + 1) ∈ AD (n + 1) := by
      rw [mem_AD_iff] at hc hq_mem ⊢; omega
    have hr_ne2 : T.mate (x - 1, y) ≠ (x - 2, y) := fun heq => by
      have := congrArg T.mate heq
      rw [T.mate_invol _ hx1_mem, hq] at this
      exact absurd (congrArg Prod.snd this) (by omega)
    have hr_ne3 : T.mate (x - 1, y) ≠ (x - 1, y + 1) := fun heq => by
      apply hp_not
      refine mem_collidingCells_of_parallel T (a := x - 2) (b := y) (by omega) ?_ (Or.inr ?_)
        (by rw [mem_sq_iff]; omega)
      · refine sq_subset_AD_of_mem hp_mem
          (by rw [show x - 2 + 1 = x - 1 by ring]; exact hx1_mem) hq_mem
          (by rw [show x - 2 + 1 = x - 1 by ring]; exact hy1_mem)
      · rw [show x - 2 + 1 = x - 1 by ring]
        exact ⟨hq, heq⟩
    have hr_eq : T.mate (x - 1, y) = (x - 1, y - 1) := by
      unfold adj at hr_adj; simp only [ne_eq, Prod.ext_iff] at hr_ne1 hr_ne2 hr_ne3; ext <;> omega
    have hr_slide : (x - 1, y) + slide (n + 1) (x - 1, y) (T.mate (x - 1, y)) = (x, y) := by
      have hb' : black (n + 1) (x - 1, y) = true := by simp [black]; omega
      simp [slide, hb', hr_eq]
    have hr_col := mem_colliding_of_not_mem_slideSet T hx1_mem hnot hr_slide
    have hnot_par : isParallelBlock (n + 1) T (x - 1) (y - 1) = false := by
      by_contra hpar_true
      simp only [Bool.not_eq_false] at hpar_true
      have hm := mate_mem_sq_of_isParallel hpar_true (p := (x, y)) (by rw [mem_sq_iff]; omega)
      rw [hmate, mem_sq_iff] at hm; omega
    exact not_mem_colliding_of_mate T (p := (x - 1, y)) (q := (x - 1, y - 1))
      (a := x - 1) (b := y - 1) (by omega)
      (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) hr_eq hnot_par hr_col
  · rw [show x - 1 + 1 = x by ring, hmate] at hq
    exact absurd (congrArg Prod.snd hq) (by omega)

private lemma not_mem_slideSet_south {n : ℕ} (T : Tiling (n + 1))
    {x y : ℤ} (hc : (x, y) ∈ AD n) (hnot : (x, y) ∉ slideSet T)
    (hpar : (x + y + n) % 2 = 0) (hmate : T.mate (x, y) = (x + 1, y)) :
    (x, y - 1) ∉ slideSet T := by
  intro hS
  obtain ⟨p, hp, hslide⟩ := (mem_slideSet_iff T (x, y - 1)).mp hS
  have hp_mem := (Finset.mem_sdiff.mp hp).1
  have hp_not := (Finset.mem_sdiff.mp hp).2
  have hadj := T.mate_adj p hp_mem
  have hb : black (n + 1) p = false := by
    have := black_add_slide n hadj
    rw [hslide] at this
    rw [← this]
    simp only [black, decide_eq_false_iff_not]
    omega
  have hy1_mem : (x, y - 1) ∈ AD (n + 1) := by rw [mem_AD_iff] at hc ⊢; omega
  have hr_adj := T.mate_adj (x, y - 1) hy1_mem
  have hr_ne1 : T.mate (x, y - 1) ≠ (x, y) := fun heq => by
    have := congrArg T.mate heq
    rw [T.mate_invol _ hy1_mem, hmate] at this
    exact absurd (congrArg Prod.fst this) (by omega)
  have hnot_par : isParallelBlock (n + 1) T (x - 1) (y - 1) = false := by
    by_contra hpar_true
    simp only [Bool.not_eq_false] at hpar_true
    have hm := mate_mem_sq_of_isParallel hpar_true (p := (x, y)) (by rw [mem_sq_iff]; omega)
    rw [hmate, mem_sq_iff] at hm; omega
  rcases slide_eq_cases_false hadj hb hslide with
    ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;> dsimp only at hp hp_mem hp_not hq
  · rw [show y - 1 - 1 = y - 2 by ring] at hp_mem hp_not hq
    have hq_mem : (x + 1, y - 2) ∈ AD (n + 1) := by rw [← hq]; exact T.mate_mem _ hp_mem
    have hy1x1_mem : (x + 1, y - 1) ∈ AD (n + 1) := by
      rw [mem_AD_iff] at hc hq_mem ⊢; omega
    have hr_ne2 : T.mate (x, y - 1) ≠ (x, y - 2) := fun heq => by
      have := congrArg T.mate heq
      rw [T.mate_invol _ hy1_mem, hq] at this
      exact absurd (congrArg Prod.fst this) (by omega)
    have hr_ne3 : T.mate (x, y - 1) ≠ (x + 1, y - 1) := fun heq => by
      apply hp_not
      refine mem_collidingCells_of_parallel T (a := x) (b := y - 2) (by omega) ?_ (Or.inl ?_)
        (by rw [mem_sq_iff]; omega)
      · refine sq_subset_AD_of_mem hp_mem hq_mem
          (by rw [show y - 2 + 1 = y - 1 by ring]; exact hy1_mem)
          (by rw [show y - 2 + 1 = y - 1 by ring]; exact hy1x1_mem)
      · rw [show y - 2 + 1 = y - 1 by ring]
        exact ⟨hq, heq⟩
    have hr_eq : T.mate (x, y - 1) = (x - 1, y - 1) := by
      unfold adj at hr_adj; simp only [ne_eq, Prod.ext_iff] at hr_ne1 hr_ne2 hr_ne3; ext <;> omega
    have hr_slide : (x, y - 1) + slide (n + 1) (x, y - 1) (T.mate (x, y - 1)) = (x, y) := by
      have hb' : black (n + 1) (x, y - 1) = true := by simp [black]; omega
      simp [slide, hb', hr_eq]
    exact not_mem_colliding_of_mate T (p := (x, y - 1)) (q := (x - 1, y - 1))
      (a := x - 1) (b := y - 1) (by omega)
      (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) hr_eq hnot_par
      (mem_colliding_of_not_mem_slideSet T hy1_mem hnot hr_slide)
  · rw [show y - 1 + 1 = y by ring] at hq
    rw [hmate] at hq; exact absurd (congrArg Prod.fst hq) (by omega)
  · rw [show y - 1 + 1 = y by ring] at hq
    have hq_mem : (x - 1, y) ∈ AD (n + 1) := by rw [← hq]; exact T.mate_mem _ hp_mem
    have hq_not : (x - 1, y) ∉ collidingCells (n + 1) T := by
      intro hcol; apply hp_not
      simp only [collidingCells, Finset.mem_biUnion] at hcol ⊢
      rcases hcol with ⟨b, hb_mem, hqb⟩
      refine ⟨b, hb_mem, ?_⟩
      have := mate_mem_sq_of_isParallel (Finset.mem_filter.mp hb_mem).2.2 hqb
      rwa [← hq, T.mate_invol _ hp_mem] at this
    have hq_mate : T.mate (x - 1, y) = (x - 1, y - 1) := by
      rw [← hq]; exact T.mate_invol _ hp_mem
    have hq_slide : (x - 1, y) + slide (n + 1) (x - 1, y) (T.mate (x - 1, y)) = (x, y) := by
      have hb' : black (n + 1) (x - 1, y) = true := by simp [black]; omega
      simp [slide, hb', hq_mate]
    exact hnot ((mem_slideSet_iff T (x, y)).mpr ⟨(x - 1, y), Finset.mem_sdiff.mpr ⟨hq_mem, hq_not⟩, hq_slide⟩)
  · rw [show y - 1 - 1 = y - 2 by ring] at hq
    have hq_mem : (x + 1, y - 2) ∈ AD (n + 1) := by rw [← hq]; exact T.mate_mem _ hp_mem
    have hq_mate : T.mate (x + 1, y - 2) = (x + 1, y - 1) := by
      rw [← hq]; exact T.mate_invol _ hp_mem
    have hx0y2_mem : (x, y - 2) ∈ AD (n + 1) := by
      rw [mem_AD_iff] at hc hq_mem ⊢; omega
    have hr_ne2 : T.mate (x, y - 1) ≠ (x + 1, y - 1) := fun heq => by
      have := congrArg T.mate heq
      rw [T.mate_invol _ hy1_mem, hq] at this
      exact absurd (congrArg Prod.snd this) (by omega)
    have hr_ne3 : T.mate (x, y - 1) ≠ (x, y - 2) := fun heq => by
      apply hp_not
      refine mem_collidingCells_of_parallel T (a := x) (b := y - 2) (by omega) ?_ (Or.inr ?_)
        (by rw [mem_sq_iff]; omega)
      · refine sq_subset_AD_of_mem hx0y2_mem hq_mem
          (by rw [show y - 2 + 1 = y - 1 by ring]; exact hy1_mem)
          (by rw [show y - 2 + 1 = y - 1 by ring]; exact hp_mem)
      · rw [show y - 2 + 1 = y - 1 by ring]
        exact ⟨by rw [← heq]; exact T.mate_invol _ hy1_mem, hq_mate⟩
    have hr_eq : T.mate (x, y - 1) = (x - 1, y - 1) := by
      unfold adj at hr_adj; simp only [ne_eq, Prod.ext_iff] at hr_ne1 hr_ne2 hr_ne3; ext <;> omega
    have hr_slide : (x, y - 1) + slide (n + 1) (x, y - 1) (T.mate (x, y - 1)) = (x, y) := by
      have hb' : black (n + 1) (x, y - 1) = true := by simp [black]; omega
      simp [slide, hb', hr_eq]
    exact not_mem_colliding_of_mate T (p := (x, y - 1)) (q := (x - 1, y - 1))
      (a := x - 1) (b := y - 1) (by omega)
      (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) hr_eq hnot_par
      (mem_colliding_of_not_mem_slideSet T hy1_mem hnot hr_slide)

private lemma not_mem_slideSet_sw {n : ℕ} (T : Tiling (n + 1))
    {x y : ℤ} (hc : (x, y) ∈ AD n) (hnot : (x, y) ∉ slideSet T)
    (hpar : (x + y + n) % 2 = 0) (hmate : T.mate (x, y) = (x + 1, y)) :
    (x - 1, y - 1) ∉ slideSet T := by
  intro hS
  obtain ⟨p, hp, hslide⟩ := (mem_slideSet_iff T (x - 1, y - 1)).mp hS
  have hp_mem := (Finset.mem_sdiff.mp hp).1
  have hp_not := (Finset.mem_sdiff.mp hp).2
  have hadj := T.mate_adj p hp_mem
  have hb : black (n + 1) p = true := by
    have := black_add_slide n hadj
    rw [hslide] at this
    rw [← this]
    simp only [black, decide_eq_true_eq]
    omega
  have hsw_mem : (x - 1, y - 1) ∈ AD (n + 1) := by rw [mem_AD_iff] at hc ⊢; omega
  have hr_adj := T.mate_adj (x - 1, y - 1) hsw_mem
  have hnot_par : isParallelBlock (n + 1) T (x - 1) (y - 1) = false := by
    by_contra hpar_true
    simp only [Bool.not_eq_false] at hpar_true
    have hm := mate_mem_sq_of_isParallel hpar_true (p := (x, y)) (by rw [mem_sq_iff]; omega)
    rw [hmate, mem_sq_iff] at hm; omega
  have hr_ne_w : T.mate (x - 1, y - 1) ≠ (x - 1, y) := fun heq => by
    have hx1_mem : (x - 1, y) ∈ AD (n + 1) := by rw [mem_AD_iff] at hc ⊢; omega
    have h1 := T.mate_invol (x - 1, y - 1) hsw_mem
    rw [heq] at h1
    have hslide' : (x - 1, y) + slide (n + 1) (x - 1, y) (T.mate (x - 1, y)) = (x, y) := by
      have hb' : black (n + 1) (x - 1, y) = true := by simp [black]; omega
      simp [slide, hb', h1]
    exact not_mem_colliding_of_mate T (p := (x - 1, y)) (q := (x - 1, y - 1))
      (a := x - 1) (b := y - 1) (by omega)
      (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) h1 hnot_par
      (mem_colliding_of_not_mem_slideSet T hx1_mem hnot hslide')
  have hr_ne_s : T.mate (x - 1, y - 1) ≠ (x, y - 1) := fun heq => by
    have hy1_mem : (x, y - 1) ∈ AD (n + 1) := by rw [mem_AD_iff] at hc ⊢; omega
    have h1 := T.mate_invol (x - 1, y - 1) hsw_mem
    rw [heq] at h1
    have hslide' : (x, y - 1) + slide (n + 1) (x, y - 1) (T.mate (x, y - 1)) = (x, y) := by
      have hb' : black (n + 1) (x, y - 1) = true := by simp [black]; omega
      simp [slide, hb', h1]
    exact not_mem_colliding_of_mate T (p := (x, y - 1)) (q := (x - 1, y - 1))
      (a := x - 1) (b := y - 1) (by omega)
      (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) h1 hnot_par
      (mem_colliding_of_not_mem_slideSet T hy1_mem hnot hslide')
  rcases slide_eq_cases_true hadj hb hslide with
    ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;> dsimp only at hp hp_mem hp_not hq
  · have hq_mem : (x - 2, y - 2) ∈ AD (n + 1) := by
      rw [← show x - 1 - 1 = x - 2 by ring, ← show y - 1 - 1 = y - 2 by ring, ← hq]
      exact T.mate_mem _ hp_mem
    have hq_mate : T.mate (x - 2, y - 2) = (x - 1, y - 2) := by
      rw [← show x - 1 - 1 = x - 2 by ring, ← show y - 1 - 1 = y - 2 by ring, ← hq]
      exact T.mate_invol _ hp_mem
    have hx2y1_mem : (x - 2, y - 1) ∈ AD (n + 1) := by
      rw [mem_AD_iff] at hc hq_mem ⊢; omega
    have hr_ne1 : T.mate (x - 1, y - 1) ≠ (x - 1, y - 2) := fun heq => by
      have := congrArg T.mate heq
      rw [T.mate_invol _ hsw_mem, ← show y - 1 - 1 = y - 2 by ring, hq] at this
      exact absurd (congrArg Prod.fst this) (by omega)
    have hr_ne2 : T.mate (x - 1, y - 1) ≠ (x - 2, y - 1) := fun heq => by
      apply hp_not
      refine mem_collidingCells_of_parallel T (a := x - 2) (b := y - 2) (by omega) ?_ (Or.inl ?_)
        (by rw [mem_sq_iff]; omega)
      · refine sq_subset_AD_of_mem hq_mem
          (by rw [show x - 2 + 1 = x - 1 by ring, show y - 2 = y - 1 - 1 by ring]; exact hp_mem)
          (by rw [show y - 2 + 1 = y - 1 by ring]; exact hx2y1_mem)
          (by rw [show x - 2 + 1 = x - 1 by ring, show y - 2 + 1 = y - 1 by ring]; exact hsw_mem)
      · rw [show x - 2 + 1 = x - 1 by ring, show y - 2 + 1 = y - 1 by ring]
        exact ⟨hq_mate, by rw [← heq]; exact T.mate_invol _ hsw_mem⟩
    unfold adj at hr_adj
    simp only [ne_eq, Prod.ext_iff] at hr_ne_w hr_ne_s hr_ne1 hr_ne2
    omega
  · rw [show y - 1 + 1 = y by ring, show x - 1 + 1 = x by ring] at hq
    have hq' := congrArg T.mate hq
    rw [T.mate_invol (x - 1, y) (by rw [← show y - 1 + 1 = y by ring]; exact hp_mem), hmate] at hq'
    exact absurd (congrArg Prod.fst hq') (by omega)
  · have hq_mem : (x - 2, y - 2) ∈ AD (n + 1) := by
      rw [← show x - 1 - 1 = x - 2 by ring, ← show y - 1 - 1 = y - 2 by ring, ← hq]
      exact T.mate_mem _ hp_mem
    have hq_mate : T.mate (x - 2, y - 2) = (x - 2, y - 1) := by
      rw [← show x - 1 - 1 = x - 2 by ring, ← show y - 1 - 1 = y - 2 by ring, ← hq]
      exact T.mate_invol _ hp_mem
    have hx1y2_mem : (x - 1, y - 2) ∈ AD (n + 1) := by
      rw [mem_AD_iff] at hc hq_mem ⊢; omega
    have hr_ne1 : T.mate (x - 1, y - 1) ≠ (x - 2, y - 1) := fun heq => by
      have := congrArg T.mate heq
      rw [T.mate_invol _ hsw_mem, ← show x - 1 - 1 = x - 2 by ring, hq] at this
      exact absurd (congrArg Prod.snd this) (by omega)
    have hr_ne2 : T.mate (x - 1, y - 1) ≠ (x - 1, y - 2) := fun heq => by
      apply hp_not
      rw [show x - 1 - 1 = x - 2 by ring] at hp_mem ⊢
      refine mem_collidingCells_of_parallel T (a := x - 2) (b := y - 2) (by omega) ?_ (Or.inr ?_)
        (by rw [mem_sq_iff]; omega)
      · refine sq_subset_AD_of_mem hq_mem (by rw [show x - 2 + 1 = x - 1 by ring]; exact hx1y2_mem)
          (by rw [show y - 2 + 1 = y - 1 by ring]; exact hp_mem)
          (by rw [show x - 2 + 1 = x - 1 by ring, show y - 2 + 1 = y - 1 by ring]; exact hsw_mem)
      · rw [show x - 2 + 1 = x - 1 by ring, show y - 2 + 1 = y - 1 by ring]
        exact ⟨hq_mate, by rw [← heq]; exact T.mate_invol _ hsw_mem⟩
    unfold adj at hr_adj
    simp only [ne_eq, Prod.ext_iff] at hr_ne_w hr_ne_s hr_ne1 hr_ne2
    omega
  · have hq' := congrArg T.mate hq
    rw [T.mate_invol _ hp_mem, show x - 1 + 1 = x by ring, show y - 1 + 1 = y by ring, hmate] at hq'
    exact absurd (congrArg Prod.fst hq') (by omega)

private lemma exists_hole_sq_true_east {n : ℕ} (T : Tiling (n + 1))
    {x y : ℤ} (hc : (x, y) ∈ AD n) (hnot : (x, y) ∉ slideSet T)
    (hpar : (x + y + n) % 2 = 0) (hmate : T.mate (x, y) = (x + 1, y)) :
    sq (x - 1) (y - 1) ⊆ AD n \ slideSet T := by
  have hsub : sq (x - 1) (y - 1) ⊆ AD n := by
    have hsw : (x - 1, y - 1) ∈ AD n := by
      by_contra hsw_not
      have hc' := hc
      rw [mem_AD_iff] at hc' hsw_not
      dsimp only at hc' hsw_not
      have hnot_par : isParallelBlock (n + 1) T (x - 1) (y - 1) = false := by
        by_contra hpar_true
        simp only [Bool.not_eq_false] at hpar_true
        have hm := mate_mem_sq_of_isParallel hpar_true (p := (x, y)) (by rw [mem_sq_iff]; omega)
        rw [hmate, mem_sq_iff] at hm; omega
      have hcases : (1 ≤ x ∧ y ≤ 0 ∧ (2 * x - 1).natAbs + (2 * y - 1).natAbs = 2 * n) ∨
          (x ≤ 0 ∧ 1 ≤ y ∧ (2 * x - 1).natAbs + (2 * y - 1).natAbs = 2 * n) ∨
          (x ≤ 0 ∧ y ≤ 0 ∧ ((2 * x - 1).natAbs + (2 * y - 1).natAbs = 2 * n ∨
            (2 * x - 1).natAbs + (2 * y - 1).natAbs = 2 * n - 2)) := by omega
      rcases hcases with ⟨hx1, hy0, h2n⟩ | ⟨hx0, hy1, h2n⟩ | ⟨hx0, hy0, h2n | h2n2⟩
      · have hy1_mem : (x, y - 1) ∈ AD (n + 1) := by rw [mem_AD_iff]; omega
        have hr_mem := T.mate_mem (x, y - 1) hy1_mem
        have hr_adj := T.mate_adj (x, y - 1) hy1_mem
        have hr_ne1 : T.mate (x, y - 1) ≠ (x, y) := fun heq => by
          have := congrArg T.mate heq
          rw [T.mate_invol _ hy1_mem, hmate] at this
          exact absurd (congrArg Prod.fst this) (by omega)
        rw [mem_AD_iff] at hr_mem; unfold adj at hr_adj
        have hr_eq : T.mate (x, y - 1) = (x - 1, y - 1) := by
          simp only [ne_eq, Prod.ext_iff] at hr_ne1; ext <;> omega
        have hy1_not : (x, y - 1) ∉ collidingCells (n + 1) T :=
          not_mem_colliding_of_mate T (p := (x, y - 1)) (q := (x - 1, y - 1)) (a := x - 1) (b := y - 1)
            (by omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) hr_eq hnot_par
        have hslide : (x, y - 1) + slide (n + 1) (x, y - 1) (T.mate (x, y - 1)) = (x, y) := by
          have hb'' : black (n + 1) (x, y - 1) = true := by simp [black]; omega
          simp [slide, hb'', hr_eq]
        exact hnot ((mem_slideSet_iff T (x, y)).mpr ⟨(x, y - 1), Finset.mem_sdiff.mpr ⟨hy1_mem, hy1_not⟩, hslide⟩)
      · have hx1_mem : (x - 1, y) ∈ AD (n + 1) := by rw [mem_AD_iff]; omega
        have hr_mem := T.mate_mem (x - 1, y) hx1_mem
        have hr_adj := T.mate_adj (x - 1, y) hx1_mem
        have hr_ne1 : T.mate (x - 1, y) ≠ (x, y) := fun heq => by
          have := congrArg T.mate heq
          rw [T.mate_invol _ hx1_mem, hmate] at this
          exact absurd (congrArg Prod.fst this) (by omega)
        rw [mem_AD_iff] at hr_mem; unfold adj at hr_adj
        have hr_eq : T.mate (x - 1, y) = (x - 1, y - 1) := by
          simp only [ne_eq, Prod.ext_iff] at hr_ne1; ext <;> omega
        have hx1_not : (x - 1, y) ∉ collidingCells (n + 1) T :=
          not_mem_colliding_of_mate T (p := (x - 1, y)) (q := (x - 1, y - 1)) (a := x - 1) (b := y - 1)
            (by omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) hr_eq hnot_par
        have hslide : (x - 1, y) + slide (n + 1) (x - 1, y) (T.mate (x - 1, y)) = (x, y) := by
          have hb'' : black (n + 1) (x - 1, y) = true := by simp [black]; omega
          simp [slide, hb'', hr_eq]
        exact hnot ((mem_slideSet_iff T (x, y)).mpr ⟨(x - 1, y), Finset.mem_sdiff.mpr ⟨hx1_mem, hx1_not⟩, hslide⟩)
      · have hx1_mem : (x - 1, y) ∈ AD (n + 1) := by rw [mem_AD_iff]; omega
        have hr_mem := T.mate_mem (x - 1, y) hx1_mem
        have hr_adj := T.mate_adj (x - 1, y) hx1_mem
        have hr_ne1 : T.mate (x - 1, y) ≠ (x, y) := fun heq => by
          have := congrArg T.mate heq
          rw [T.mate_invol _ hx1_mem, hmate] at this
          exact absurd (congrArg Prod.fst this) (by omega)
        rw [mem_AD_iff] at hr_mem; unfold adj at hr_adj
        have hr_eq : T.mate (x - 1, y) = (x - 1, y + 1) := by
          simp only [ne_eq, Prod.ext_iff] at hr_ne1; ext <;> omega
        have hx1_not : (x - 1, y) ∉ collidingCells (n + 1) T := by
          intro hcol
          simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hcol
          rcases hcol with ⟨⟨a, b⟩, ⟨_, _, hparb⟩, hmem⟩
          have hsub_ab : sq a b ⊆ AD (n + 1) := by
            simp only [isParallelBlock, decide_eq_true_eq] at hparb; exact hparb.1
          have hm := mate_mem_sq_of_isParallel hparb hmem
          rw [hr_eq] at hm
          rw [mem_sq_iff] at hmem hm
          have ha : a = x - 1 ∨ a = x - 2 := by omega
          rcases ha with rfl | rfl
          · have hb : b = y := by omega
            rw [hb] at hparb
            have hxy := mate_mem_sq_of_isParallel hparb (p := (x, y)) (by rw [mem_sq_iff]; omega)
            rw [hmate, mem_sq_iff] at hxy; omega
          · have : (x - 2, y) ∈ AD (n + 1) := hsub_ab (by rw [mem_sq_iff]; omega)
            rw [mem_AD_iff] at this; omega
        have hslide_out := slide_mem_AD T (Finset.mem_sdiff.mpr ⟨hx1_mem, hx1_not⟩)
        have hb' : black (n + 1) (x - 1, y) = true := by simp [black]; omega
        rw [slide, hb', hr_eq] at hslide_out
        rw [mem_AD_iff] at hslide_out; simp only [Prod.fst_add, Prod.snd_add] at hslide_out; omega
      · have hsw_mem : (x - 1, y - 1) ∈ AD (n + 1) := by rw [mem_AD_iff]; omega
        have hr_mem_ad := T.mate_mem (x - 1, y - 1) hsw_mem
        have hr_mem := hr_mem_ad
        have hr_adj := T.mate_adj (x - 1, y - 1) hsw_mem
        rw [mem_AD_iff] at hr_mem; unfold adj at hr_adj
        have h_mate_cases : T.mate (x - 1, y - 1) = (x, y - 1) ∨
            T.mate (x - 1, y - 1) = (x - 1, y) := by
          rcases (by omega : (T.mate (x - 1, y - 1)).1 = x ∧ (T.mate (x - 1, y - 1)).2 = y - 1 ∨
              (T.mate (x - 1, y - 1)).1 = x - 1 ∧ (T.mate (x - 1, y - 1)).2 = y) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Prod.ext h1 h2)
          · exact Or.inr (Prod.ext h1 h2)
        rcases h_mate_cases with hr | hr
        · have hq_mem : (x, y - 1) ∈ AD (n + 1) := by rw [← hr]; exact hr_mem_ad
          have hq_mate : T.mate (x, y - 1) = (x - 1, y - 1) := by rw [← hr]; exact T.mate_invol _ hsw_mem
          have hq_not : (x, y - 1) ∉ collidingCells (n + 1) T :=
            not_mem_colliding_of_mate T (p := (x, y - 1)) (q := (x - 1, y - 1)) (a := x - 1) (b := y - 1)
              (by omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) hq_mate hnot_par
          have hq_slide : (x, y - 1) + slide (n + 1) (x, y - 1) (T.mate (x, y - 1)) = (x, y) := by
            have hb'' : black (n + 1) (x, y - 1) = true := by simp [black]; omega
            simp [slide, hb'', hq_mate]
          exact hnot ((mem_slideSet_iff T (x, y)).mpr ⟨(x, y - 1), Finset.mem_sdiff.mpr ⟨hq_mem, hq_not⟩, hq_slide⟩)
        · have hq_mem : (x - 1, y) ∈ AD (n + 1) := by rw [← hr]; exact hr_mem_ad
          have hq_mate : T.mate (x - 1, y) = (x - 1, y - 1) := by rw [← hr]; exact T.mate_invol _ hsw_mem
          have hq_not : (x - 1, y) ∉ collidingCells (n + 1) T :=
            not_mem_colliding_of_mate T (p := (x - 1, y)) (q := (x - 1, y - 1)) (a := x - 1) (b := y - 1)
              (by omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) hq_mate hnot_par
          have hq_slide : (x - 1, y) + slide (n + 1) (x - 1, y) (T.mate (x - 1, y)) = (x, y) := by
            have hb'' : black (n + 1) (x - 1, y) = true := by simp [black]; omega
            simp [slide, hb'', hq_mate]
          exact hnot ((mem_slideSet_iff T (x, y)).mpr ⟨(x - 1, y), Finset.mem_sdiff.mpr ⟨hq_mem, hq_not⟩, hq_slide⟩)
    have hnot_par : isParallelBlock (n + 1) T (x - 1) (y - 1) = false := by
      by_contra hpar_true
      simp only [Bool.not_eq_false] at hpar_true
      have hm := mate_mem_sq_of_isParallel hpar_true (p := (x, y)) (by rw [mem_sq_iff]; omega)
      rw [hmate, mem_sq_iff] at hm; omega
    have hse : (x, y - 1) ∈ AD n := by
      by_contra hse_not
      have hc' := hc; have hsw' := hsw
      rw [mem_AD_iff] at hc' hsw' hse_not
      dsimp only at hc' hsw' hse_not
      have hy1_mem : (x, y - 1) ∈ AD (n + 1) := by rw [mem_AD_iff]; omega
      have hr_mem := T.mate_mem (x, y - 1) hy1_mem
      have hr_adj := T.mate_adj (x, y - 1) hy1_mem
      have hr_ne1 : T.mate (x, y - 1) ≠ (x, y) := fun heq => by
        have := congrArg T.mate heq
        rw [T.mate_invol _ hy1_mem, hmate] at this
        exact absurd (congrArg Prod.fst this) (by omega)
      rw [mem_AD_iff] at hr_mem; unfold adj at hr_adj
      have hr_eq : T.mate (x, y - 1) = (x - 1, y - 1) := by
        simp only [ne_eq, Prod.ext_iff] at hr_ne1; ext <;> omega
      have hy1_not : (x, y - 1) ∉ collidingCells (n + 1) T :=
        not_mem_colliding_of_mate T (p := (x, y - 1)) (q := (x - 1, y - 1)) (a := x - 1) (b := y - 1)
          (by omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) hr_eq hnot_par
      have hslide : (x, y - 1) + slide (n + 1) (x, y - 1) (T.mate (x, y - 1)) = (x, y) := by
        have hb'' : black (n + 1) (x, y - 1) = true := by simp [black]; omega
        simp [slide, hb'', hr_eq]
      exact hnot ((mem_slideSet_iff T (x, y)).mpr ⟨(x, y - 1), Finset.mem_sdiff.mpr ⟨hy1_mem, hy1_not⟩, hslide⟩)
    have hnw : (x - 1, y) ∈ AD n := by
      by_contra hnw_not
      have hc' := hc; have hsw' := hsw
      rw [mem_AD_iff] at hc' hsw' hnw_not
      dsimp only at hc' hsw' hnw_not
      have hx1_mem : (x - 1, y) ∈ AD (n + 1) := by rw [mem_AD_iff]; omega
      have hr_mem := T.mate_mem (x - 1, y) hx1_mem
      have hr_adj := T.mate_adj (x - 1, y) hx1_mem
      have hr_ne1 : T.mate (x - 1, y) ≠ (x, y) := fun heq => by
        have := congrArg T.mate heq
        rw [T.mate_invol _ hx1_mem, hmate] at this
        exact absurd (congrArg Prod.fst this) (by omega)
      rw [mem_AD_iff] at hr_mem; unfold adj at hr_adj
      have hr_eq : T.mate (x - 1, y) = (x - 1, y - 1) := by
        simp only [ne_eq, Prod.ext_iff] at hr_ne1; ext <;> omega
      have hx1_not : (x - 1, y) ∉ collidingCells (n + 1) T :=
        not_mem_colliding_of_mate T (p := (x - 1, y)) (q := (x - 1, y - 1)) (a := x - 1) (b := y - 1)
          (by omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) hr_eq hnot_par
      have hslide : (x - 1, y) + slide (n + 1) (x - 1, y) (T.mate (x - 1, y)) = (x, y) := by
        have hb'' : black (n + 1) (x - 1, y) = true := by simp [black]; omega
        simp [slide, hb'', hr_eq]
      exact hnot ((mem_slideSet_iff T (x, y)).mpr ⟨(x - 1, y), Finset.mem_sdiff.mpr ⟨hx1_mem, hx1_not⟩, hslide⟩)
    exact sq_subset_AD_of_mem hsw
      (by rw [show x - 1 + 1 = x by ring]; exact hse)
      (by rw [show y - 1 + 1 = y by ring]; exact hnw)
      (by rw [show x - 1 + 1 = x by ring, show y - 1 + 1 = y by ring]; exact hc)
  intro z hz
  refine Finset.mem_sdiff.mpr ⟨hsub hz, ?_⟩
  rcases z with ⟨zx, zy⟩
  rw [mem_sq_iff] at hz
  dsimp only at hz
  rcases hz with ⟨rfl | rfl, rfl | rfl⟩
  · exact not_mem_slideSet_sw T hc hnot hpar hmate
  · rw [show y - 1 + 1 = y by ring]
    exact not_mem_slideSet_west T hc hnot hpar hmate
  · rw [show x - 1 + 1 = x by ring]
    exact not_mem_slideSet_south T hc hnot hpar hmate
  · rw [show x - 1 + 1 = x by ring, show y - 1 + 1 = y by ring]
    exact hnot

private lemma black_swapXY (m : ℕ) (p : ℤ × ℤ) :
    black m (p.2, p.1) = black m p := by
  simp only [black, add_comm p.2 p.1]

private lemma black_rot180 (m : ℕ) (p : ℤ × ℤ) :
    black m (1 - p.1, 1 - p.2) = black m p := by
  simp only [black, decide_eq_decide]; omega

private lemma black_flipX (m : ℕ) (p : ℤ × ℤ) :
    black m (1 - p.1, p.2) = !black m p := by
  simp only [black]
  cases h : decide ((p.1 + p.2 + ↑m) % 2 = 0)
  · simp only [decide_eq_false_iff_not] at h
    simp only [Bool.not_false, decide_eq_true_eq]; omega
  · simp only [decide_eq_true_eq] at h
    simp only [Bool.not_true, decide_eq_false_iff_not]; omega

private lemma slide_swapXY (m : ℕ) (p q : ℤ × ℤ) :
    slide m (p.2, p.1) (q.2, q.1) = ((slide m p q).2, (slide m p q).1) := by
  unfold slide
  rw [black_swapXY]
  cases black m p <;> simp

private lemma slide_rot180 (m : ℕ) (p q : ℤ × ℤ) :
    slide m (1 - p.1, 1 - p.2) (1 - q.1, 1 - q.2) = (-(slide m p q).1, -(slide m p q).2) := by
  unfold slide
  rw [black_rot180]
  cases black m p <;> simp

private lemma slide_flipX (m : ℕ) (p q : ℤ × ℤ) :
    slide m (1 - p.1, p.2) (1 - q.1, q.2) = (-(slide m p q).1, (slide m p q).2) := by
  unfold slide
  rw [black_flipX]
  cases black m p <;> simp

private lemma isParallelBlock_swapXY {m : ℕ} (T : Tiling m) (a b : ℤ) :
    isParallelBlock m T.swapXY a b = isParallelBlock m T b a := by
  rw [Bool.eq_iff_iff]
  simp only [isParallelBlock]
  rw [decide_eq_true_eq, decide_eq_true_eq]
  simp only [Tiling.swapXY]
  constructor
  · rintro ⟨hsub, hpar⟩
    refine ⟨fun ⟨zx, zy⟩ hz => ?_, ?_⟩
    · have h1 := @hsub (zy, zx) (by rw [mem_sq_iff] at hz ⊢; omega)
      rw [mem_AD_iff] at h1 ⊢; omega
    · rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        have h1' := congrArg Prod.swap h1
        have h2' := congrArg Prod.swap h2
        exact ⟨h1', h2'⟩
      · left
        have h1' := congrArg Prod.swap h1
        have h2' := congrArg Prod.swap h2
        exact ⟨h1', h2'⟩
  · rintro ⟨hsub, hpar⟩
    refine ⟨fun ⟨zx, zy⟩ hz => ?_, ?_⟩
    · have h1 := @hsub (zy, zx) (by rw [mem_sq_iff] at hz ⊢; omega)
      rw [mem_AD_iff] at h1 ⊢; omega
    · rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        exact ⟨Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1),
               Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)⟩
      · left
        exact ⟨Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1),
               Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)⟩

private lemma isParallelBlock_rot180 {m : ℕ} (T : Tiling m) (a b : ℤ) :
    isParallelBlock m T.rot180 a b = isParallelBlock m T (-a) (-b) := by
  rw [Bool.eq_iff_iff]
  simp only [isParallelBlock]
  rw [decide_eq_true_eq, decide_eq_true_eq]
  simp only [Tiling.rot180]
  have had_flip : ∀ x y : ℤ, (1 - x, 1 - y) ∈ AD m ↔ (x, y) ∈ AD m := fun x y => by
    rw [mem_AD_iff, mem_AD_iff]; omega
  constructor
  · rintro ⟨hsub, hpar⟩
    refine ⟨fun ⟨zx, zy⟩ hz => ?_, ?_⟩
    · have := @hsub (1 - zx, 1 - zy) (by rw [mem_sq_iff] at hz ⊢; omega)
      rwa [had_flip] at this
    · have hinv : ∀ p : ℤ × ℤ, p ∈ AD m →
          (1 - (T.mate (1 - p.1, 1 - p.2)).1, 1 - (T.mate (1 - p.1, 1 - p.2)).2) =
          (fun q => (1 - q.1, 1 - q.2)) (T.mate (1 - p.1, 1 - p.2)) := fun _ _ => rfl
      rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have h1' : T.mate (1 - a, 1 - b) = (-a, 1 - b) := by
          ext <;> simp only [Prod.ext_iff] at h1 <;> omega
        have h2' : T.mate (1 - a, 1 - (b + 1)) = (-a, 1 - (b + 1)) := by
          ext <;> simp only [Prod.ext_iff] at h2 <;> omega
        have h1'' := congrArg T.mate h1'
        rw [T.mate_invol (1 - a, 1 - b) ((had_flip a b).mpr (hsub (by simp [mem_sq_iff])))] at h1''
        have h2'' := congrArg T.mate h2'
        rw [T.mate_invol (1 - a, 1 - (b + 1)) ((had_flip a (b + 1)).mpr (hsub (by simp [mem_sq_iff])))] at h2''
        refine ⟨?_, ?_⟩
        · convert h2''.symm using 2 <;> ring_nf
        · convert h1''.symm using 2 <;> ring_nf
      · right
        have h1' : T.mate (1 - a, 1 - b) = (1 - a, -b) := by
          ext <;> simp only [Prod.ext_iff] at h1 <;> omega
        have h2' : T.mate (1 - (a + 1), 1 - b) = (1 - (a + 1), -b) := by
          ext <;> simp only [Prod.ext_iff] at h2 <;> omega
        have h1'' := congrArg T.mate h1'
        rw [T.mate_invol (1 - a, 1 - b) ((had_flip a b).mpr (hsub (by simp [mem_sq_iff])))] at h1''
        have h2'' := congrArg T.mate h2'
        rw [T.mate_invol (1 - (a + 1), 1 - b) ((had_flip (a + 1) b).mpr (hsub (by simp [mem_sq_iff])))] at h2''
        refine ⟨?_, ?_⟩
        · convert h2''.symm using 2 <;> ring_nf
        · convert h1''.symm using 2 <;> ring_nf
  · rintro ⟨hsub, hpar⟩
    refine ⟨fun ⟨zx, zy⟩ hz => ?_, ?_⟩
    · have := @hsub (1 - zx, 1 - zy) (by rw [mem_sq_iff] at hz ⊢; omega)
      rwa [had_flip] at this
    · rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have h1' : T.mate (-a, -b) = (-a + 1, -b) := h1
        have h2' : T.mate (-a, -b + 1) = (-a + 1, -b + 1) := h2
        have h1'' := congrArg T.mate h1'
        rw [T.mate_invol _ (hsub (by rw [mem_sq_iff]; omega))] at h1''
        have h2'' := congrArg T.mate h2'
        rw [T.mate_invol _ (hsub (by rw [mem_sq_iff]; omega))] at h2''
        refine ⟨?_, ?_⟩
        · ext <;> simp only [show 1 - a = -a + 1 by ring, show 1 - b = -b + 1 by ring, ← h2''] <;> ring
        · ext <;> simp only [show 1 - a = -a + 1 by ring, show 1 - (b + 1) = -b by ring, ← h1''] <;> ring
      · right
        have h1' : T.mate (-a, -b) = (-a, -b + 1) := h1
        have h2' : T.mate (-a + 1, -b) = (-a + 1, -b + 1) := h2
        have h1'' := congrArg T.mate h1'
        rw [T.mate_invol _ (hsub (by rw [mem_sq_iff]; omega))] at h1''
        have h2'' := congrArg T.mate h2'
        rw [T.mate_invol _ (hsub (by rw [mem_sq_iff]; omega))] at h2''
        refine ⟨?_, ?_⟩
        · ext <;> simp only [show 1 - a = -a + 1 by ring, show 1 - b = -b + 1 by ring, ← h2''] <;> ring
        · ext <;> simp only [show 1 - (a + 1) = -a by ring, show 1 - b = -b + 1 by ring, ← h1''] <;> ring

private lemma isParallelBlock_flipX {m : ℕ} (T : Tiling m) (a b : ℤ) :
    isParallelBlock m T.flipX a b = isParallelBlock m T (-a) b := by
  rw [Bool.eq_iff_iff]
  simp only [isParallelBlock]
  rw [decide_eq_true_eq, decide_eq_true_eq]
  simp only [Tiling.flipX]
  have had_flip : ∀ x y : ℤ, (1 - x, y) ∈ AD m ↔ (x, y) ∈ AD m := fun x y => by
    rw [mem_AD_iff, mem_AD_iff]; omega
  constructor
  · rintro ⟨hsub, hpar⟩
    refine ⟨fun ⟨zx, zy⟩ hz => ?_, ?_⟩
    · have := @hsub (1 - zx, zy) (by rw [mem_sq_iff] at hz ⊢; omega)
      rwa [had_flip] at this
    · rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have h1' : T.mate (1 - a, b) = (-a, b) := by ext <;> simp only [Prod.ext_iff] at h1 <;> omega
        have h2' : T.mate (1 - a, b + 1) = (-a, b + 1) := by ext <;> simp only [Prod.ext_iff] at h2 <;> omega
        have h1'' := congrArg T.mate h1'
        rw [T.mate_invol (1 - a, b) ((had_flip a b).mpr (hsub (by simp [mem_sq_iff])))] at h1''
        have h2'' := congrArg T.mate h2'
        rw [T.mate_invol (1 - a, b + 1) ((had_flip a (b + 1)).mpr (hsub (by simp [mem_sq_iff])))] at h2''
        refine ⟨?_, ?_⟩
        · convert h1''.symm using 2; ring
        · convert h2''.symm using 2; ring
      · right
        have h1' : T.mate (1 - a, b) = (1 - a, b + 1) := by ext <;> simp only [Prod.ext_iff] at h1 <;> omega
        have h2' : T.mate (1 - (a + 1), b) = (1 - (a + 1), b + 1) := by ext <;> simp only [Prod.ext_iff] at h2 <;> omega
        exact ⟨by simp only [show 1 - (a + 1) = -a by ring] at h2'; exact h2',
               by simp only [show 1 - a = -a + 1 by ring] at h1'; exact h1'⟩
  · rintro ⟨hsub, hpar⟩
    refine ⟨fun ⟨zx, zy⟩ hz => ?_, ?_⟩
    · have := @hsub (1 - zx, zy) (by rw [mem_sq_iff] at hz ⊢; omega)
      rwa [had_flip] at this
    · rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have h1'' := congrArg T.mate h1
        rw [T.mate_invol _ (hsub (by rw [mem_sq_iff]; omega))] at h1''
        have h2'' := congrArg T.mate h2
        rw [T.mate_invol _ (hsub (by rw [mem_sq_iff]; omega))] at h2''
        refine ⟨?_, ?_⟩
        · ext
          · simp only [show 1 - a = -a + 1 by ring, ← h1'']; ring
          · simp only [show 1 - a = -a + 1 by ring, ← h1'']
        · ext
          · simp only [show 1 - a = -a + 1 by ring, ← h2'']; ring
          · simp only [show 1 - a = -a + 1 by ring, ← h2'']
      · right
        refine ⟨?_, ?_⟩
        · ext
          · simp only [show 1 - a = -a + 1 by ring, h2]; ring
          · simp only [show 1 - a = -a + 1 by ring, h2]
        · ext
          · simp only [show 1 - (a + 1) = -a by ring, h1]; ring
          · simp only [show 1 - (a + 1) = -a by ring, h1]

private lemma mem_collidingCells_swapXY {m : ℕ} (T : Tiling m) (p : ℤ × ℤ) :
    p ∈ collidingCells m T.swapXY ↔ (p.2, p.1) ∈ collidingCells m T := by
  simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hpar, hparb⟩, hmem⟩⟩
    refine ⟨(b, a), ⟨⟨?_, by omega, ?_⟩, ?_⟩⟩
    · have hparb' : isParallelBlock m T b a = true := by
        rwa [← isParallelBlock_swapXY]
      simp only [isParallelBlock, decide_eq_true_eq] at hparb'
      exact hparb'.1 (by rw [mem_sq_iff]; omega)
    · rwa [← isParallelBlock_swapXY]
    · rw [mem_sq_iff] at hmem ⊢; omega
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hpar, hparb⟩, hmem⟩⟩
    refine ⟨(b, a), ⟨⟨?_, by omega, ?_⟩, ?_⟩⟩
    · have hparb' : isParallelBlock m T.swapXY b a = true := by
        rwa [isParallelBlock_swapXY]
      simp only [isParallelBlock, decide_eq_true_eq] at hparb'
      exact hparb'.1 (by rw [mem_sq_iff]; omega)
    · rwa [isParallelBlock_swapXY]
    · rw [mem_sq_iff] at hmem ⊢; omega

private lemma mem_collidingCells_rot180 {m : ℕ} (T : Tiling m) (p : ℤ × ℤ) :
    p ∈ collidingCells m T.rot180 ↔ (1 - p.1, 1 - p.2) ∈ collidingCells m T := by
  simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hpar, hparb⟩, hmem⟩⟩
    refine ⟨(-a, -b), ⟨⟨?_, by omega, ?_⟩, ?_⟩⟩
    · rw [isParallelBlock_rot180] at hparb
      simp only [isParallelBlock, decide_eq_true_eq] at hparb
      exact hparb.1 (by rw [mem_sq_iff]; omega)
    · rwa [← isParallelBlock_rot180]
    · rw [mem_sq_iff] at hmem ⊢; omega
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hpar, hparb⟩, hmem⟩⟩
    refine ⟨(-a, -b), ⟨⟨?_, by omega, ?_⟩, ?_⟩⟩
    · have hparb' : isParallelBlock m T.rot180 (-a) (-b) = true := by
        rw [isParallelBlock_rot180]; simpa using hparb
      simp only [isParallelBlock, decide_eq_true_eq] at hparb'
      exact hparb'.1 (by rw [mem_sq_iff]; omega)
    · rw [isParallelBlock_rot180]; simpa using hparb
    · rw [mem_sq_iff] at hmem ⊢; omega

private lemma mem_collidingCells_flipX {m : ℕ} (T : Tiling m) (p : ℤ × ℤ) :
    p ∈ collidingCells m T.flipX ↔ (1 - p.1, p.2) ∈ collidingCells m T := by
  simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hpar, hparb⟩, hmem⟩⟩
    refine ⟨(-a, b), ⟨⟨?_, by omega, ?_⟩, ?_⟩⟩
    · rw [isParallelBlock_flipX] at hparb
      simp only [isParallelBlock, decide_eq_true_eq] at hparb
      exact hparb.1 (by rw [mem_sq_iff]; omega)
    · rwa [← isParallelBlock_flipX]
    · rw [mem_sq_iff] at hmem ⊢; omega
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hpar, hparb⟩, hmem⟩⟩
    refine ⟨(-a, b), ⟨⟨?_, by omega, ?_⟩, ?_⟩⟩
    · have hparb' : isParallelBlock m T.flipX (-a) b = true := by
        rw [isParallelBlock_flipX]; simpa using hparb
      simp only [isParallelBlock, decide_eq_true_eq] at hparb'
      exact hparb'.1 (by rw [mem_sq_iff]; omega)
    · rw [isParallelBlock_flipX]; simpa using hparb
    · rw [mem_sq_iff] at hmem ⊢; omega

private lemma mem_slideSet_swapXY {n : ℕ} (T : Tiling (n + 1)) (c : ℤ × ℤ) :
    c ∈ slideSet T.swapXY ↔ (c.2, c.1) ∈ slideSet T := by
  simp only [mem_slideSet_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨px, py⟩, ⟨hp_mem, hp_not⟩, hslide⟩
    refine ⟨(py, px), ⟨by rw [mem_AD_iff] at hp_mem ⊢; omega, ?_⟩, ?_⟩
    · simpa [mem_collidingCells_swapXY] using hp_not
    · simp only [Tiling.swapXY] at hslide
      have hs := slide_swapXY (n + 1) (py, px) (T.mate (py, px))
      dsimp only at hs
      rw [hs] at hslide
      have hx := congrArg Prod.fst hslide
      have hy := congrArg Prod.snd hslide
      simp only [Prod.fst_add, Prod.snd_add] at hx hy
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
  · rintro ⟨⟨px, py⟩, ⟨hp_mem, hp_not⟩, hslide⟩
    refine ⟨(py, px), ⟨by rw [mem_AD_iff] at hp_mem ⊢; omega, ?_⟩, ?_⟩
    · simpa [mem_collidingCells_swapXY] using hp_not
    · simp only [Tiling.swapXY]
      have hs := slide_swapXY (n + 1) (px, py) (T.mate (px, py))
      dsimp only at hs
      rw [hs]
      have hx := congrArg Prod.fst hslide
      have hy := congrArg Prod.snd hslide
      simp only [Prod.fst_add, Prod.snd_add] at hx hy
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

private lemma mem_slideSet_rot180 {n : ℕ} (T : Tiling (n + 1)) (c : ℤ × ℤ) :
    c ∈ slideSet T.rot180 ↔ (1 - c.1, 1 - c.2) ∈ slideSet T := by
  simp only [mem_slideSet_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨px, py⟩, ⟨hp_mem, hp_not⟩, hslide⟩
    refine ⟨(1 - px, 1 - py), ⟨by rw [mem_AD_iff] at hp_mem ⊢; omega, ?_⟩, ?_⟩
    · simpa [mem_collidingCells_rot180] using hp_not
    · simp only [Tiling.rot180] at hslide
      have hs' := slide_rot180 (n + 1) (1 - px, 1 - py) (T.mate (1 - px, 1 - py))
      dsimp only at hs'
      simp only [show 1 - (1 - px) = px by ring, show 1 - (1 - py) = py by ring] at hs'
      rw [hs'] at hslide
      have hx := congrArg Prod.fst hslide
      have hy := congrArg Prod.snd hslide
      simp only [Prod.fst_add, Prod.snd_add] at hx hy
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
  · rintro ⟨⟨px, py⟩, ⟨hp_mem, hp_not⟩, hslide⟩
    refine ⟨(1 - px, 1 - py), ⟨by rw [mem_AD_iff] at hp_mem ⊢; omega, ?_⟩, ?_⟩
    · rw [mem_collidingCells_rot180]; simpa using hp_not
    · simp only [Tiling.rot180, show 1 - (1 - px) = px by ring, show 1 - (1 - py) = py by ring]
      have hs := slide_rot180 (n + 1) (px, py) (T.mate (px, py))
      dsimp only at hs
      rw [hs]
      have hx := congrArg Prod.fst hslide
      have hy := congrArg Prod.snd hslide
      simp only [Prod.fst_add, Prod.snd_add] at hx hy
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

private lemma mem_slideSet_flipX {n : ℕ} (T : Tiling (n + 1)) (c : ℤ × ℤ) :
    c ∈ slideSet T.flipX ↔ (1 - c.1, c.2) ∈ slideSet T := by
  simp only [mem_slideSet_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨px, py⟩, ⟨hp_mem, hp_not⟩, hslide⟩
    refine ⟨(1 - px, py), ⟨by rw [mem_AD_iff] at hp_mem ⊢; omega, ?_⟩, ?_⟩
    · simpa [mem_collidingCells_flipX] using hp_not
    · simp only [Tiling.flipX] at hslide
      have hs' := slide_flipX (n + 1) (1 - px, py) (T.mate (1 - px, py))
      dsimp only at hs'
      simp only [show 1 - (1 - px) = px by ring] at hs'
      rw [hs'] at hslide
      have hx := congrArg Prod.fst hslide
      have hy := congrArg Prod.snd hslide
      simp only [Prod.fst_add, Prod.snd_add] at hx hy
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
  · rintro ⟨⟨px, py⟩, ⟨hp_mem, hp_not⟩, hslide⟩
    refine ⟨(1 - px, py), ⟨by rw [mem_AD_iff] at hp_mem ⊢; omega, ?_⟩, ?_⟩
    · rw [mem_collidingCells_flipX]; simpa using hp_not
    · simp only [Tiling.flipX, show 1 - (1 - px) = px by ring]
      have hs := slide_flipX (n + 1) (px, py) (T.mate (px, py))
      dsimp only at hs
      rw [hs]
      have hx := congrArg Prod.fst hslide
      have hy := congrArg Prod.snd hslide
      simp only [Prod.fst_add, Prod.snd_add] at hx hy
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

private lemma exists_hole_sq_of_true {n : ℕ} (T : Tiling (n + 1))
    {x y : ℤ} (hc : (x, y) ∈ AD n) (hnot : (x, y) ∉ slideSet T)
    (hpar : (x + y + n) % 2 = 0) :
    ∃ a b : ℤ, (a + b + n) % 2 = 0 ∧ (x, y) ∈ sq a b ∧ sq a b ⊆ AD n \ slideSet T := by
  have hc_top : (x, y) ∈ AD (n + 1) := AD_subset_succ n hc
  have hadj := T.mate_adj (x, y) hc_top
  unfold adj at hadj
  rcases (by omega : (T.mate (x, y)).1 = x + 1 ∧ (T.mate (x, y)).2 = y ∨
      (T.mate (x, y)).1 = x - 1 ∧ (T.mate (x, y)).2 = y ∨
      (T.mate (x, y)).1 = x ∧ (T.mate (x, y)).2 = y + 1 ∨
      (T.mate (x, y)).1 = x ∧ (T.mate (x, y)).2 = y - 1) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm : T.mate (x, y) = (x + 1, y) := Prod.ext h1 h2
    exact ⟨x - 1, y - 1, by omega, by rw [mem_sq_iff]; omega,
      exists_hole_sq_true_east T hc hnot hpar hm⟩
  · have hc' : (1 - x, 1 - y) ∈ AD n := by rw [mem_AD_iff] at hc ⊢; omega
    have hnot' : (1 - x, 1 - y) ∉ slideSet T.rot180 := by
      rw [mem_slideSet_rot180]; simpa using hnot
    have hm' : T.rot180.mate (1 - x, 1 - y) = (1 - x + 1, 1 - y) := by
      simp only [Tiling.rot180, show 1 - (1 - x) = x by ring, show 1 - (1 - y) = y by ring]
      ext <;> omega
    have hsub := exists_hole_sq_true_east T.rot180 hc' hnot' (by omega) hm'
    refine ⟨x, y, by omega, by rw [mem_sq_iff]; omega, fun ⟨zx, zy⟩ hz => ?_⟩
    have hz' := @hsub (1 - zx, 1 - zy) (by rw [mem_sq_iff] at hz ⊢; omega)
    rw [Finset.mem_sdiff, mem_slideSet_rot180] at hz'
    simp only [show 1 - (1 - zx) = zx by ring, show 1 - (1 - zy) = zy by ring] at hz'
    exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩

  · have hc' : (y, x) ∈ AD n := by rw [mem_AD_iff] at hc ⊢; omega
    have hnot' : (y, x) ∉ slideSet T.swapXY := by
      rw [mem_slideSet_swapXY]; exact hnot
    have hm' : T.swapXY.mate (y, x) = (y + 1, x) := by
      simp only [Tiling.swapXY]; ext <;> omega
    have hsub := exists_hole_sq_true_east T.swapXY hc' hnot' (by omega) hm'
    refine ⟨x - 1, y - 1, by omega, by rw [mem_sq_iff]; omega, fun ⟨zx, zy⟩ hz => ?_⟩
    have hz' := @hsub (zy, zx) (by rw [mem_sq_iff] at hz ⊢; omega)
    rw [Finset.mem_sdiff, mem_slideSet_swapXY] at hz'
    exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩

  · have hc' : (1 - y, 1 - x) ∈ AD n := by rw [mem_AD_iff] at hc ⊢; omega
    have hnot' : (1 - y, 1 - x) ∉ slideSet T.swapXY.rot180 := by
      rw [mem_slideSet_rot180, mem_slideSet_swapXY]; simpa using hnot
    have hm' : T.swapXY.rot180.mate (1 - y, 1 - x) = (1 - y + 1, 1 - x) := by
      simp only [Tiling.rot180, Tiling.swapXY, show 1 - (1 - y) = y by ring,
        show 1 - (1 - x) = x by ring]
      ext <;> omega
    have hsub := exists_hole_sq_true_east T.swapXY.rot180 hc' hnot' (by omega) hm'
    refine ⟨x, y, by omega, by rw [mem_sq_iff]; omega, fun ⟨zx, zy⟩ hz => ?_⟩
    have hz' := @hsub (1 - zy, 1 - zx) (by rw [mem_sq_iff] at hz ⊢; omega)
    rw [Finset.mem_sdiff, mem_slideSet_rot180, mem_slideSet_swapXY] at hz'
    simp only [show 1 - (1 - zy) = zy by ring, show 1 - (1 - zx) = zx by ring] at hz'
    exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩

private lemma exists_hole_sq_of_not_mem_slideSet {n : ℕ} (T : Tiling (n + 1))
    {c : ℤ × ℤ} (hc : c ∈ AD n \ slideSet T) :
    ∃ a b : ℤ, (a + b + n) % 2 = 0 ∧ c ∈ sq a b ∧ sq a b ⊆ AD n \ slideSet T := by
  have hc_ad := (Finset.mem_sdiff.mp hc).1
  have hc_not := (Finset.mem_sdiff.mp hc).2
  rcases c with ⟨x, y⟩
  by_cases hpar : (x + y + n) % 2 = 0
  · exact exists_hole_sq_of_true T hc_ad hc_not hpar
  · have hc' : (1 - x, y) ∈ AD n := by rw [mem_AD_iff] at hc_ad ⊢; omega
    have hnot' : (1 - x, y) ∉ slideSet T.flipX := by
      rw [mem_slideSet_flipX]; simpa using hc_not
    obtain ⟨a, b, hpar', hmem', hsub'⟩ := exists_hole_sq_of_true T.flipX hc' hnot' (by omega)
    refine ⟨-a, b, by omega, by rw [mem_sq_iff] at hmem' ⊢; omega, fun ⟨zx, zy⟩ hz => ?_⟩
    have hz' := @hsub' (1 - zx, zy) (by rw [mem_sq_iff] at hz ⊢; omega)
    rw [Finset.mem_sdiff, mem_slideSet_flipX] at hz'
    simp only [show 1 - (1 - zx) = zx by ring] at hz'
    exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩

private lemma colliding_disjoint {m : ℕ} (T : Tiling m) {a₁ b₁ a₂ b₂ : ℤ}
    (h1 : isParallelBlock m T a₁ b₁ = true) (h2 : isParallelBlock m T a₂ b₂ = true)
    (hp1 : (a₁ + b₁ + m) % 2 = 1) (hp2 : (a₂ + b₂ + m) % 2 = 1)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) : Disjoint (sq a₁ b₁) (sq a₂ b₂) := by
  rw [Finset.disjoint_left]
  intro p hp1_mem hp2_mem
  have hm1 : T.mate p ∈ sq a₁ b₁ := mate_mem_sq_of_isParallel h1 hp1_mem
  have hm2 : T.mate p ∈ sq a₂ b₂ := mate_mem_sq_of_isParallel h2 hp2_mem
  have hp_ad : p ∈ AD m := by
    simp only [isParallelBlock, decide_eq_true_eq] at h1
    exact h1.1 hp1_mem
  have hadj := T.mate_adj p hp_ad
  rcases p with ⟨px, py⟩
  rcases hq : T.mate (px, py) with ⟨qx, qy⟩
  rw [hq] at hm1 hm2 hadj
  rw [mem_sq_iff] at hp1_mem hp2_mem hm1 hm2
  unfold adj at hadj
  simp only [ne_eq, Prod.ext_iff] at hne
  omega

private lemma hole_sq_inter_colliding_ne {n : ℕ} (T : Tiling (n + 1)) {a b : ℤ}
    (hpar : (a + b + n) % 2 = 0)
    (hsub1 : sq a b ⊆ AD n \ slideSet T)
    (hsub2 : sq (a + 1) (b + 1) ⊆ AD n \ slideSet T) :
    isParallelBlock (n + 1) T a b = true ∨
      isParallelBlock (n + 1) T (a + 1) (b + 1) = true := by
  have hc_mem : (a + 1, b + 1) ∈ AD n \ slideSet T := hsub1 (by simp [mem_sq_iff])
  have hc_ad : (a + 1, b + 1) ∈ AD (n + 1) :=
    AD_subset_succ n (Finset.mem_sdiff.mp hc_mem).1
  have hadj := T.mate_adj (a + 1, b + 1) hc_ad
  unfold adj at hadj
  have hb : black (n + 1) (a + 1, b + 1) = false := by
    simp only [black, decide_eq_false_iff_not]; omega
  rcases (by omega :
      (T.mate (a + 1, b + 1)).1 = a + 2 ∧ (T.mate (a + 1, b + 1)).2 = b + 1 ∨
      (T.mate (a + 1, b + 1)).1 = a ∧ (T.mate (a + 1, b + 1)).2 = b + 1 ∨
      (T.mate (a + 1, b + 1)).1 = a + 1 ∧ (T.mate (a + 1, b + 1)).2 = b + 2 ∨
      (T.mate (a + 1, b + 1)).1 = a + 1 ∧ (T.mate (a + 1, b + 1)).2 = b) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm : T.mate (a + 1, b + 1) = (a + 2, b + 1) := Prod.ext h1 h2
    have hslide : (a + 1, b + 1) + slide (n + 1) (a + 1, b + 1) (T.mate (a + 1, b + 1)) =
        (a + 1, b + 2) := by
      simp [slide, hb, hm]; ring
    have hnot : (a + 1, b + 2) ∉ slideSet T :=
      (Finset.mem_sdiff.mp (hsub2 (by rw [mem_sq_iff]; omega))).2
    have hcol := mem_colliding_of_not_mem_slideSet T hc_ad hnot hslide
    simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hcol
    rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hpb'⟩, hmem'⟩
    have hm_sq := mate_mem_sq_of_isParallel hpb' hmem'
    rw [hm] at hm_sq
    rw [mem_sq_iff] at hmem' hm_sq
    have : a' = a + 1 ∧ b' = b + 1 := by omega
    rw [this.1, this.2] at hpb'
    exact Or.inr hpb'
  · have hm : T.mate (a + 1, b + 1) = (a, b + 1) := Prod.ext h1 h2
    have hslide : (a + 1, b + 1) + slide (n + 1) (a + 1, b + 1) (T.mate (a + 1, b + 1)) =
        (a + 1, b) := by
      simp [slide, hb, hm]
    have hnot : (a + 1, b) ∉ slideSet T :=
      (Finset.mem_sdiff.mp (hsub1 (by rw [mem_sq_iff]; omega))).2
    have hcol := mem_colliding_of_not_mem_slideSet T hc_ad hnot hslide
    simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hcol
    rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hpb'⟩, hmem'⟩
    have hm_sq := mate_mem_sq_of_isParallel hpb' hmem'
    rw [hm] at hm_sq
    rw [mem_sq_iff] at hmem' hm_sq
    have : a' = a ∧ b' = b := by omega
    rw [this.1, this.2] at hpb'
    exact Or.inl hpb'
  · have hm : T.mate (a + 1, b + 1) = (a + 1, b + 2) := Prod.ext h1 h2
    have hslide : (a + 1, b + 1) + slide (n + 1) (a + 1, b + 1) (T.mate (a + 1, b + 1)) =
        (a + 2, b + 1) := by
      simp [slide, hb, hm]; ring
    have hnot : (a + 2, b + 1) ∉ slideSet T :=
      (Finset.mem_sdiff.mp (hsub2 (by rw [mem_sq_iff]; omega))).2
    have hcol := mem_colliding_of_not_mem_slideSet T hc_ad hnot hslide
    simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hcol
    rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hpb'⟩, hmem'⟩
    have hm_sq := mate_mem_sq_of_isParallel hpb' hmem'
    rw [hm] at hm_sq
    rw [mem_sq_iff] at hmem' hm_sq
    have : a' = a + 1 ∧ b' = b + 1 := by omega
    rw [this.1, this.2] at hpb'
    exact Or.inr hpb'
  · have hm : T.mate (a + 1, b + 1) = (a + 1, b) := Prod.ext h1 h2
    have hslide : (a + 1, b + 1) + slide (n + 1) (a + 1, b + 1) (T.mate (a + 1, b + 1)) =
        (a, b + 1) := by
      simp [slide, hb, hm]
    have hnot : (a, b + 1) ∉ slideSet T :=
      (Finset.mem_sdiff.mp (hsub1 (by rw [mem_sq_iff]; omega))).2
    have hcol := mem_colliding_of_not_mem_slideSet T hc_ad hnot hslide
    simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hcol
    rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hpb'⟩, hmem'⟩
    have hm_sq := mate_mem_sq_of_isParallel hpb' hmem'
    rw [hm] at hm_sq
    rw [mem_sq_iff] at hmem' hm_sq
    have : a' = a ∧ b' = b := by omega
    rw [this.1, this.2] at hpb'
    exact Or.inl hpb'

private lemma hole_sq_inter_colliding {n : ℕ} (T : Tiling (n + 1)) {a₁ b₁ a₂ b₂ : ℤ}
    (hp1 : (a₁ + b₁ + n) % 2 = 0) (hp2 : (a₂ + b₂ + n) % 2 = 0)
    (hsub1 : sq a₁ b₁ ⊆ AD n \ slideSet T) (hsub2 : sq a₂ b₂ ⊆ AD n \ slideSet T)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) (hndisj : ¬ Disjoint (sq a₁ b₁) (sq a₂ b₂)) :
    isParallelBlock (n + 1) T a₁ b₁ = true ∨ isParallelBlock (n + 1) T a₂ b₂ = true := by
  rw [Finset.not_disjoint_iff] at hndisj
  rcases hndisj with ⟨⟨cx, cy⟩, h1, h2⟩
  rw [mem_sq_iff] at h1 h2
  simp only [ne_eq, Prod.ext_iff] at hne
  rcases (by omega :
      (a₂ = a₁ + 1 ∧ b₂ = b₁ + 1) ∨ (a₁ = a₂ + 1 ∧ b₁ = b₂ + 1) ∨
      (a₂ = a₁ + 1 ∧ b₂ = b₁ - 1) ∨ (a₁ = a₂ + 1 ∧ b₁ = b₂ - 1)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hole_sq_inter_colliding_ne T hp1 hsub1 hsub2
  · exact (hole_sq_inter_colliding_ne T hp2 hsub2 hsub1).symm
  · have hsub1' : sq (-a₁ - 1) (b₁ - 1) ⊆ AD n \ slideSet T.flipX := by
      intro ⟨zx, zy⟩ hz
      have hz' := @hsub2 (1 - zx, zy) (by rw [mem_sq_iff] at hz ⊢; omega)
      rw [Finset.mem_sdiff] at hz' ⊢
      exact ⟨by rw [mem_AD_iff] at hz' ⊢; omega, by rw [mem_slideSet_flipX]; exact hz'.2⟩
    have hsub2' : sq (-a₁) b₁ ⊆ AD n \ slideSet T.flipX := by
      intro ⟨zx, zy⟩ hz
      have hz' := @hsub1 (1 - zx, zy) (by rw [mem_sq_iff] at hz ⊢; omega)
      rw [Finset.mem_sdiff] at hz' ⊢
      exact ⟨by rw [mem_AD_iff] at hz' ⊢; omega, by rw [mem_slideSet_flipX]; exact hz'.2⟩
    have hres := hole_sq_inter_colliding_ne T.flipX (a := -a₁ - 1) (b := b₁ - 1) (by omega)
      hsub1' (by convert hsub2' using 2 <;> ring)
    rw [isParallelBlock_flipX, isParallelBlock_flipX] at hres
    simp only [show -(-a₁ - 1) = a₁ + 1 by ring, show -(-a₁ - 1 + 1) = a₁ by ring,
      show b₁ - 1 + 1 = b₁ by ring] at hres
    exact hres.symm
  · have hsub1' : sq (-a₂ - 1) (b₂ - 1) ⊆ AD n \ slideSet T.flipX := by
      intro ⟨zx, zy⟩ hz
      have hz' := @hsub1 (1 - zx, zy) (by rw [mem_sq_iff] at hz ⊢; omega)
      rw [Finset.mem_sdiff] at hz' ⊢
      exact ⟨by rw [mem_AD_iff] at hz' ⊢; omega, by rw [mem_slideSet_flipX]; exact hz'.2⟩
    have hsub2' : sq (-a₂) b₂ ⊆ AD n \ slideSet T.flipX := by
      intro ⟨zx, zy⟩ hz
      have hz' := @hsub2 (1 - zx, zy) (by rw [mem_sq_iff] at hz ⊢; omega)
      rw [Finset.mem_sdiff] at hz' ⊢
      exact ⟨by rw [mem_AD_iff] at hz' ⊢; omega, by rw [mem_slideSet_flipX]; exact hz'.2⟩
    have hres := hole_sq_inter_colliding_ne T.flipX (a := -a₂ - 1) (b := b₂ - 1) (by omega)
      hsub1' (by convert hsub2' using 2 <;> ring)
    rw [isParallelBlock_flipX, isParallelBlock_flipX] at hres
    simp only [show -(-a₂ - 1) = a₂ + 1 by ring, show -(-a₂ - 1 + 1) = a₂ by ring,
      show b₂ - 1 + 1 = b₂ by ring] at hres
    exact hres

private lemma colliding_sw_hole_sq {n : ℕ} (T : Tiling (n + 1)) {a b : ℤ}
    (hpar : (a + b + n) % 2 = 0) (hblock : isParallelBlock (n + 1) T a b = true)
    (hc : (a, b) ∈ AD n \ slideSet T) :
    sq (a - 1) (b - 1) ⊆ AD n \ slideSet T := by
  have hc_ad := (Finset.mem_sdiff.mp hc).1
  have hc_not := (Finset.mem_sdiff.mp hc).2
  simp only [isParallelBlock, decide_eq_true_eq] at hblock
  rcases hblock.2 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact exists_hole_sq_true_east T hc_ad hc_not hpar h1
  · have hc' : (b, a) ∈ AD n := by rw [mem_AD_iff] at hc_ad ⊢; omega
    have hnot' : (b, a) ∉ slideSet T.swapXY := by rw [mem_slideSet_swapXY]; exact hc_not
    have hm' : T.swapXY.mate (b, a) = (b + 1, a) := by
      simp only [Tiling.swapXY]; rw [h1]
    have hsub := exists_hole_sq_true_east T.swapXY hc' hnot' (by omega) hm'
    intro ⟨zx, zy⟩ hz
    have hz' := @hsub (zy, zx) (by rw [mem_sq_iff] at hz ⊢; omega)
    rw [Finset.mem_sdiff, mem_slideSet_swapXY] at hz'
    exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩

private lemma colliding_se_hole_sq {n : ℕ} (T : Tiling (n + 1)) {a b : ℤ}
    (hpar : (a + b + n) % 2 = 0) (hblock : isParallelBlock (n + 1) T a b = true)
    (hc : (a + 1, b) ∈ AD n \ slideSet T) :
    sq (a + 1) (b - 1) ⊆ AD n \ slideSet T := by
  have hc_sdiff := Finset.mem_sdiff.mp hc
  have hc' : (-a, b) ∈ AD n \ slideSet T.flipX := by
    refine Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hc_sdiff ⊢; omega, ?_⟩
    rw [mem_slideSet_flipX]
    simpa [show 1 - (-a) = a + 1 by ring] using hc_sdiff.2
  have hblock' : isParallelBlock (n + 1) T.flipX (-a) b = true := by
    rwa [isParallelBlock_flipX, neg_neg]
  have hsub := colliding_sw_hole_sq T.flipX (by omega) hblock' hc'
  intro ⟨zx, zy⟩ hz
  have hz' := @hsub (1 - zx, zy) (by rw [mem_sq_iff] at hz ⊢; omega)
  rw [Finset.mem_sdiff, mem_slideSet_flipX] at hz'
  simp only [show 1 - (1 - zx) = zx by ring] at hz'
  exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩

private lemma colliding_ne_hole_sq {n : ℕ} (T : Tiling (n + 1)) {a b : ℤ}
    (hpar : (a + b + n) % 2 = 0) (hblock : isParallelBlock (n + 1) T a b = true)
    (hc : (a + 1, b + 1) ∈ AD n \ slideSet T) :
    sq (a + 1) (b + 1) ⊆ AD n \ slideSet T := by
  have hc_sdiff := Finset.mem_sdiff.mp hc
  have hc' : (-a, -b) ∈ AD n \ slideSet T.rot180 := by
    refine Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hc_sdiff ⊢; omega, ?_⟩
    rw [mem_slideSet_rot180]
    simpa [show 1 - (-a) = a + 1 by ring, show 1 - (-b) = b + 1 by ring] using hc_sdiff.2
  have hblock' : isParallelBlock (n + 1) T.rot180 (-a) (-b) = true := by
    rwa [isParallelBlock_rot180, neg_neg, neg_neg]
  have hsub := colliding_sw_hole_sq T.rot180 (by omega) hblock' hc'
  intro ⟨zx, zy⟩ hz
  have hz' := @hsub (1 - zx, 1 - zy) (by rw [mem_sq_iff] at hz ⊢; omega)
  rw [Finset.mem_sdiff, mem_slideSet_rot180] at hz'
  simp only [show 1 - (1 - zx) = zx by ring, show 1 - (1 - zy) = zy by ring] at hz'
  exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩

private lemma colliding_nw_hole_sq {n : ℕ} (T : Tiling (n + 1)) {a b : ℤ}
    (hpar : (a + b + n) % 2 = 0) (hblock : isParallelBlock (n + 1) T a b = true)
    (hc : (a, b + 1) ∈ AD n \ slideSet T) :
    sq (a - 1) (b + 1) ⊆ AD n \ slideSet T := by
  have hc_sdiff := Finset.mem_sdiff.mp hc
  have hc' : (b + 1, a) ∈ AD n \ slideSet T.swapXY := by
    refine Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hc_sdiff ⊢; omega, ?_⟩
    rw [mem_slideSet_swapXY]; exact hc_sdiff.2
  have hblock' : isParallelBlock (n + 1) T.swapXY b a = true := by
    rwa [isParallelBlock_swapXY]
  have hsub := colliding_se_hole_sq T.swapXY (by omega) hblock' hc'
  intro ⟨zx, zy⟩ hz
  have hz' := @hsub (zy, zx) (by rw [mem_sq_iff] at hz ⊢; omega)
  rw [Finset.mem_sdiff, mem_slideSet_swapXY] at hz'
  exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩

private lemma exists_hole_partition_aux {n : ℕ} (T : Tiling (n + 1)) :
    ∀ (k : ℕ) (S removed : Finset (ℤ × ℤ)),
      S.card ≤ k →
      S ⊆ AD n \ slideSet T →
      (∀ r ∈ removed, (r.1 + r.2 + n) % 2 = 0 ∧ sq r.1 r.2 ⊆ AD n \ slideSet T ∧
        isParallelBlock (n + 1) T r.1 r.2 = false) →
      (∀ r₁ ∈ removed, ∀ r₂ ∈ removed, r₁ ≠ r₂ → Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2)) →
      Disjoint S (removed.biUnion fun r => sq r.1 r.2) →
      S ∪ (removed.biUnion fun r => sq r.1 r.2) = AD n \ slideSet T →
      (∀ c ∈ S, ∃ a b : ℤ, (a + b + n) % 2 = 0 ∧ c ∈ sq a b ∧ sq a b ⊆ S) →
      ∃ blocks : Finset (ℤ × ℤ),
        (∀ r ∈ blocks, (r.1 + r.2 + n) % 2 = 0 ∧ sq r.1 r.2 ⊆ AD n \ slideSet T) ∧
        (∀ r₁ ∈ blocks, ∀ r₂ ∈ blocks, r₁ ≠ r₂ → Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2)) ∧
        (blocks.biUnion fun r => sq r.1 r.2) = AD n \ slideSet T
  | 0, S, removed, hk, _, hrem, hdisj_rem, _, hunion, _ => by
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      subst hS0
      exact ⟨removed, fun r hr => ⟨(hrem r hr).1, (hrem r hr).2.1⟩, hdisj_rem,
        by simpa using hunion⟩
  | k + 1, S, removed, hk, hS_sub, hrem, hdisj_rem, hdisj_S, hunion, hcov => by
      by_cases hSne : S.Nonempty
      · obtain ⟨x₀, y₀, hxy_mem, hlex⟩ : ∃ x₀ y₀ : ℤ, (x₀, y₀) ∈ S ∧
            ∀ p ∈ S, x₀ ≤ p.1 ∧ (p.1 = x₀ → y₀ ≤ p.2) := by
          let x₀ := (S.image Prod.fst).min' (hSne.image Prod.fst)
          let Sx₀ := S.filter (fun p => p.1 = x₀)
          have hSx₀_ne : Sx₀.Nonempty := by
            obtain ⟨p, hp⟩ := Finset.mem_image.mp
              ((S.image Prod.fst).min'_mem (hSne.image Prod.fst))
            exact ⟨p, Finset.mem_filter.mpr ⟨hp.1, hp.2⟩⟩
          let y₀ := (Sx₀.image Prod.snd).min' (hSx₀_ne.image Prod.snd)
          refine ⟨x₀, y₀, ?_, fun p hp => ?_⟩
          · obtain ⟨⟨px, py⟩, hp_mem, hp_snd⟩ := Finset.mem_image.mp
              ((Sx₀.image Prod.snd).min'_mem (hSx₀_ne.image Prod.snd))
            have hp_filt := Finset.mem_filter.mp hp_mem
            have hx_eq : px = x₀ := hp_filt.2
            have hy_eq : py = y₀ := hp_snd
            subst hx_eq; subst hy_eq
            exact hp_filt.1
          · refine ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp), fun hpx => ?_⟩
            exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨hp, hpx⟩))
        obtain ⟨a₀, b₀, hpar₀, hc₀, hsq₀⟩ := hcov (x₀, y₀) hxy_mem
        have ha₀_eq : a₀ = x₀ := by
          have h1 := (hlex (a₀, b₀) (hsq₀ (by simp [mem_sq_iff]))).1
          rw [mem_sq_iff] at hc₀
          dsimp only at h1 hc₀
          omega
        have hb₀_eq : b₀ = y₀ := by
          have h1 := (hlex (a₀, b₀) (hsq₀ (by simp [mem_sq_iff]))).2 ha₀_eq
          rw [mem_sq_iff] at hc₀
          dsimp only at h1 hc₀
          omega
        rcases ha₀_eq.symm with rfl; rcases hb₀_eq.symm with rfl
        have hsq_sub_H : sq x₀ y₀ ⊆ AD n \ slideSet T := hsq₀.trans hS_sub
        have hnot_col : isParallelBlock (n + 1) T x₀ y₀ = false := by
          by_contra hcol
          rw [Bool.not_eq_false] at hcol
          have hsw_H : sq (x₀ - 1) (y₀ - 1) ⊆ AD n \ slideSet T :=
            colliding_sw_hole_sq T hpar₀ hcol (hS_sub hxy_mem)
          have hsw_not_S : (x₀ - 1, y₀ - 1) ∉ S := fun hm => by
            have := (hlex _ hm).1; dsimp only at this; omega
          have hsw_in_rem : (x₀ - 1, y₀ - 1) ∈ removed.biUnion fun r => sq r.1 r.2 := by
            have hmem := @hsw_H (x₀ - 1, y₀ - 1) (by simp [mem_sq_iff])
            rw [← hunion, Finset.mem_union] at hmem
            exact hmem.resolve_left hsw_not_S
          rw [Finset.mem_biUnion] at hsw_in_rem
          rcases hsw_in_rem with ⟨⟨rx, ry⟩, hr_mem, hsw_sq⟩
          have hr_not_xy : (x₀, y₀) ∉ sq rx ry := fun hm =>
            Finset.disjoint_left.mp hdisj_S hxy_mem
              (Finset.mem_biUnion.mpr ⟨(rx, ry), hr_mem, hm⟩)
          have hr_par := (hrem (rx, ry) hr_mem).1
          rw [mem_sq_iff] at hsw_sq hr_not_xy
          dsimp only at hsw_sq hr_not_xy hr_par
          have hrx : rx = x₀ - 2 := by omega
          have hry : ry = y₀ - 2 := by omega
          subst hrx; subst hry
          have h_inter := hole_sq_inter_colliding T (hrem _ hr_mem).1 (by omega)
            (hrem _ hr_mem).2.1 hsw_H (by simp [Prod.ext_iff])
            (Finset.not_disjoint_iff.mpr ⟨(x₀ - 1, y₀ - 1),
              by rw [mem_sq_iff]; exact hsw_sq, by simp [mem_sq_iff]⟩)
          have hsw_col : isParallelBlock (n + 1) T (x₀ - 1) (y₀ - 1) = true := by
            simpa [(hrem _ hr_mem).2.2] using h_inter
          have hdisj_col := colliding_disjoint T hsw_col hcol (by omega) (by omega)
            (by simp [Prod.ext_iff])
          have hz_mem : (x₀, y₀) ∈ sq (x₀ - 1) (y₀ - 1) := by rw [mem_sq_iff]; omega
          exact Finset.disjoint_left.mp hdisj_col hz_mem (by simp [mem_sq_iff])
        let S' := S \ sq x₀ y₀
        let removed' := insert (x₀, y₀) removed
        have hS'_card : S'.card ≤ k := by
          have hlt : S'.card < S.card := Finset.card_lt_card
            (Finset.sdiff_ssubset hsq₀ ⟨(x₀, y₀), hc₀⟩)
          omega
        have hS'_sub : S' ⊆ AD n \ slideSet T := Finset.sdiff_subset.trans hS_sub
        have hxy_not_rem : (x₀, y₀) ∉ removed := fun hm =>
          Finset.disjoint_left.mp hdisj_S hxy_mem
            (Finset.mem_biUnion.mpr ⟨(x₀, y₀), hm, by simp [mem_sq_iff]⟩)
        have hdisj_xy_rem : ∀ r ∈ removed, Disjoint (sq x₀ y₀) (sq r.1 r.2) := fun r hr =>
          Finset.disjoint_left.mpr fun p hp1 hp2 =>
            Finset.disjoint_left.mp hdisj_S (hsq₀ hp1) (Finset.mem_biUnion.mpr ⟨r, hr, hp2⟩)
        have hrem' : ∀ r ∈ removed', (r.1 + r.2 + n) % 2 = 0 ∧ sq r.1 r.2 ⊆ AD n \ slideSet T ∧
            isParallelBlock (n + 1) T r.1 r.2 = false := by
          intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr
          · exact ⟨hpar₀, hsq_sub_H, hnot_col⟩
          · exact hrem r hr
        have hdisj_rem' : ∀ r₁ ∈ removed', ∀ r₂ ∈ removed', r₁ ≠ r₂ →
            Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2) := by
          intro r₁ hr₁ r₂ hr₂ hne
          rcases Finset.mem_insert.mp hr₁ with rfl | hr₁ <;>
          rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
          · exact absurd rfl hne
          · exact hdisj_xy_rem r₂ hr₂
          · exact (hdisj_xy_rem r₁ hr₁).symm
          · exact hdisj_rem r₁ hr₁ r₂ hr₂ hne
        have hdisj_S' : Disjoint S' (removed'.biUnion fun r => sq r.1 r.2) := by
          rw [Finset.disjoint_left]
          intro p hpS' hpU
          rw [Finset.mem_sdiff] at hpS'
          rw [Finset.mem_biUnion] at hpU
          rcases hpU with ⟨r, hr, hpr⟩
          rcases Finset.mem_insert.mp hr with rfl | hr
          · exact hpS'.2 hpr
          · exact Finset.disjoint_left.mp hdisj_S hpS'.1 (Finset.mem_biUnion.mpr ⟨r, hr, hpr⟩)
        have hunion' : S' ∪ (removed'.biUnion fun r => sq r.1 r.2) = AD n \ slideSet T := by
          ext p
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
            Finset.mem_insert, S', removed']
          constructor
          · rintro (⟨hpS, _⟩ | ⟨r, rfl | hr, hpr⟩)
            · exact Finset.mem_sdiff.mp (hS_sub hpS)
            · exact Finset.mem_sdiff.mp (hsq_sub_H hpr)
            · exact Finset.mem_sdiff.mp ((hrem r hr).2.1 hpr)
          · intro hpH
            rw [← Finset.mem_sdiff, ← hunion, Finset.mem_union, Finset.mem_biUnion] at hpH
            rcases hpH with hpS | ⟨r, hr, hpr⟩
            · by_cases hpsq : p ∈ sq x₀ y₀
              · exact Or.inr ⟨(x₀, y₀), Or.inl rfl, hpsq⟩
              · exact Or.inl ⟨hpS, hpsq⟩
            · exact Or.inr ⟨r, Or.inr hr, hpr⟩
        have hcov' : ∀ c ∈ S', ∃ a b : ℤ, (a + b + n) % 2 = 0 ∧ c ∈ sq a b ∧ sq a b ⊆ S' := by
          intro c hcS'
          have hcS : c ∈ S := (Finset.mem_sdiff.mp hcS').1
          have hc_not_sq : c ∉ sq x₀ y₀ := (Finset.mem_sdiff.mp hcS').2
          obtain ⟨a, b, hpar_ab, hc_ab, hsub_ab⟩ := hcov c hcS
          by_cases hdisj_ab : Disjoint (sq a b) (sq x₀ y₀)
          · exact ⟨a, b, hpar_ab, hc_ab, fun z hz =>
              Finset.mem_sdiff.mpr ⟨hsub_ab hz, Finset.disjoint_left.mp hdisj_ab hz⟩⟩
          · have hne_ab : (a, b) ≠ (x₀, y₀) := fun heq => by
              rw [Prod.ext_iff] at heq; dsimp only at heq
              rw [heq.1, heq.2] at hc_ab
              exact hc_not_sq hc_ab
            have hnd := Finset.not_disjoint_iff.mp hdisj_ab
            rcases hnd with ⟨p, hp1, hp2⟩
            have hlex_ab := hlex (a, b) (hsub_ab (by simp [mem_sq_iff]))
            have hcol_ab : isParallelBlock (n + 1) T a b = true := by
              have h_inter := hole_sq_inter_colliding T hpar₀ hpar_ab hsq_sub_H
                (hsub_ab.trans hS_sub) (fun h => hne_ab h.symm)
                (Finset.not_disjoint_iff.mpr ⟨p, hp2, hp1⟩)
              simpa [hnot_col] using h_inter
            rw [mem_sq_iff] at hp1 hp2
            dsimp only at hlex_ab hp1 hp2
            simp only [ne_eq, Prod.ext_iff] at hne_ab
            rcases (by omega : (a = x₀ + 1 ∧ b = y₀ - 1) ∨ (a = x₀ + 1 ∧ b = y₀ + 1)) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exfalso
              have hc_ab_mem : (x₀ + 1, y₀ - 1) ∈ AD n \ slideSet T :=
                hS_sub (hsub_ab (by simp [mem_sq_iff]))
              have hsq_w0 := colliding_sw_hole_sq T hpar_ab hcol_ab hc_ab_mem
              have hsq_w : sq x₀ (y₀ - 2) ⊆ AD n \ slideSet T := by
                convert hsq_w0 using 2 <;> ring
              have hx_not_S : (x₀, y₀ - 2) ∉ S := fun hm => by
                have := (hlex _ hm).2 rfl; dsimp only at this; omega
              have hx_in_rem : (x₀, y₀ - 2) ∈ removed.biUnion fun r => sq r.1 r.2 := by
                have hmem := @hsq_w (x₀, y₀ - 2) (by simp [mem_sq_iff])
                rw [← hunion, Finset.mem_union] at hmem
                exact hmem.resolve_left hx_not_S
              rw [Finset.mem_biUnion] at hx_in_rem
              rcases hx_in_rem with ⟨⟨rx, ry⟩, hr_mem, hsq_r⟩
              have hr_not_1 : (x₀ + 1, y₀ - 1) ∉ sq rx ry := fun hm =>
                Finset.disjoint_left.mp hdisj_S (hsub_ab (by simp [mem_sq_iff]))
                  (Finset.mem_biUnion.mpr ⟨(rx, ry), hr_mem, hm⟩)
              have hr_par := (hrem (rx, ry) hr_mem).1
              rw [mem_sq_iff] at hsq_r hr_not_1
              dsimp only at hsq_r hr_not_1 hr_par
              have hrx : rx = x₀ - 1 := by omega
              have hry : ry = y₀ - 3 := by omega
              subst hrx; subst hry
              have h_inter2 := hole_sq_inter_colliding T (hrem _ hr_mem).1 (by omega)
                (hrem _ hr_mem).2.1 hsq_w (by simp [Prod.ext_iff])
                (Finset.not_disjoint_iff.mpr ⟨(x₀, y₀ - 2),
                  by rw [mem_sq_iff]; exact hsq_r, by simp [mem_sq_iff]⟩)
              have hcol_w : isParallelBlock (n + 1) T x₀ (y₀ - 2) = true := by
                simpa [(hrem _ hr_mem).2.2] using h_inter2
              have hdisj_col := colliding_disjoint T hcol_w hcol_ab (by omega) (by omega)
                (by simp [Prod.ext_iff])
              have hz_mem : (x₀ + 1, y₀ - 1) ∈ sq x₀ (y₀ - 2) := by rw [mem_sq_iff]; omega
              exact Finset.disjoint_left.mp hdisj_col hz_mem (by simp [mem_sq_iff])
            · have hcover_sq : ∀ a' b' : ℤ, (a' + b' + n) % 2 = 0 →
                  sq a' b' ⊆ AD n \ slideSet T →
                  Disjoint (sq a' b') (sq x₀ y₀) →
                  ¬ Disjoint (sq a' b') (sq (x₀ + 1) (y₀ + 1)) →
                  sq a' b' ⊆ S' := by
                intro a' b' hpar' hsub' hdisj_xy' hnd'
                have hne_c : (a', b') ≠ (x₀ + 1, y₀ + 1) := fun heq => by
                  rw [Prod.ext_iff] at heq; dsimp only at heq
                  have h1 : (x₀ + 1, y₀ + 1) ∈ sq a' b' := by rw [heq.1, heq.2, mem_sq_iff]; omega
                  have h2 : (x₀ + 1, y₀ + 1) ∈ sq x₀ y₀ := by rw [mem_sq_iff]; omega
                  exact Finset.disjoint_left.mp hdisj_xy' h1 h2
                have hnoncol' : isParallelBlock (n + 1) T a' b' = false := by
                  by_contra hcol'
                  rw [Bool.not_eq_false] at hcol'
                  have := colliding_disjoint T hcol' hcol_ab (by omega) (by omega) hne_c
                  exact hnd' this
                intro z hz
                refine Finset.mem_sdiff.mpr ⟨?_, Finset.disjoint_left.mp hdisj_xy' hz⟩
                have hzH := hsub' hz
                rw [← hunion, Finset.mem_union] at hzH
                rcases hzH with hzS | hzrem
                · exact hzS
                · exfalso
                  rw [Finset.mem_biUnion] at hzrem
                  rcases hzrem with ⟨⟨rx, ry⟩, hr_mem, hzr⟩
                  have hne_r : (a', b') ≠ (rx, ry) := fun heq => by
                    rw [Prod.ext_iff] at heq; dsimp only at heq
                    obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp hnd'
                    rw [heq.1, heq.2] at hw1
                    exact Finset.disjoint_left.mp hdisj_S (hsub_ab hw2)
                      (Finset.mem_biUnion.mpr ⟨(rx, ry), hr_mem, hw1⟩)
                  have h_inter := hole_sq_inter_colliding T hpar' (hrem _ hr_mem).1 hsub'
                    (hrem _ hr_mem).2.1 hne_r (Finset.not_disjoint_iff.mpr ⟨z, hz, hzr⟩)
                  rw [hnoncol', (hrem _ hr_mem).2.2] at h_inter
                  simp at h_inter
              rcases c with ⟨cx, cy⟩
              rw [mem_sq_iff] at hc_ab hc_not_sq
              dsimp only at hc_ab hc_not_sq
              rcases (by omega : (cx = x₀ + 2 ∧ cy = y₀ + 1) ∨
                  (cx = x₀ + 1 ∧ cy = y₀ + 2) ∨ (cx = x₀ + 2 ∧ cy = y₀ + 2)) with
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · refine ⟨x₀ + 2, y₀, by omega, by simp [mem_sq_iff],
                  hcover_sq (x₀ + 2) y₀ (by omega) ?_ ?_ ?_⟩
                · have hc1 : (x₀ + 1 + 1, y₀ + 1) ∈ AD n \ slideSet T :=
                    hS_sub (hsub_ab (by rw [mem_sq_iff]; omega))
                  have h0 := colliding_se_hole_sq T hpar_ab hcol_ab hc1
                  convert h0 using 2 <;> ring
                · rw [Finset.disjoint_left]; intro z hz1 hz2; rw [mem_sq_iff] at hz1 hz2; omega
                · exact Finset.not_disjoint_iff.mpr ⟨(x₀ + 2, y₀ + 1), by simp [mem_sq_iff],
                    by rw [mem_sq_iff]; omega⟩
              · refine ⟨x₀, y₀ + 2, by omega, by rw [mem_sq_iff]; omega,
                  hcover_sq x₀ (y₀ + 2) (by omega) ?_ ?_ ?_⟩
                · have hc1 : (x₀ + 1, y₀ + 1 + 1) ∈ AD n \ slideSet T :=
                    hS_sub (hsub_ab (by rw [mem_sq_iff]; omega))
                  have h0 := colliding_nw_hole_sq T hpar_ab hcol_ab hc1
                  convert h0 using 2 <;> ring
                · rw [Finset.disjoint_left]; intro z hz1 hz2; rw [mem_sq_iff] at hz1 hz2; omega
                · exact Finset.not_disjoint_iff.mpr ⟨(x₀ + 1, y₀ + 2), by rw [mem_sq_iff]; omega,
                    by rw [mem_sq_iff]; omega⟩
              · refine ⟨x₀ + 2, y₀ + 2, by omega, by simp [mem_sq_iff],
                  hcover_sq (x₀ + 2) (y₀ + 2) (by omega) ?_ ?_ ?_⟩
                · have hc1 : (x₀ + 1 + 1, y₀ + 1 + 1) ∈ AD n \ slideSet T :=
                    hS_sub (hsub_ab (by rw [mem_sq_iff]; omega))
                  have h0 := colliding_ne_hole_sq T hpar_ab hcol_ab hc1
                  convert h0 using 2 <;> ring
                · rw [Finset.disjoint_left]; intro z hz1 hz2; rw [mem_sq_iff] at hz1 hz2; omega
                · exact Finset.not_disjoint_iff.mpr ⟨(x₀ + 2, y₀ + 2), by simp [mem_sq_iff],
                    by rw [mem_sq_iff]; omega⟩
        exact exists_hole_partition_aux T k S' removed' hS'_card hS'_sub hrem' hdisj_rem'
          hdisj_S' hunion' hcov'
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        exact ⟨removed, fun r hr => ⟨(hrem r hr).1, (hrem r hr).2.1⟩, hdisj_rem,
          by simpa using hunion⟩

private lemma exists_hole_partition {n : ℕ} (T : Tiling (n + 1)) :
    ∃ blocks : Finset (ℤ × ℤ),
      (∀ r ∈ blocks, (r.1 + r.2 + n) % 2 = 0 ∧ sq r.1 r.2 ⊆ AD n \ slideSet T) ∧
      (∀ r₁ ∈ blocks, ∀ r₂ ∈ blocks, r₁ ≠ r₂ → Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2)) ∧
      (blocks.biUnion fun r => sq r.1 r.2) = AD n \ slideSet T := by
  exact exists_hole_partition_aux T (AD n \ slideSet T).card (AD n \ slideSet T) ∅
    le_rfl Finset.Subset.rfl (fun _ h => by simp at h) (fun _ h => by simp at h)
    (by simp) (by simp) (fun c hc => exists_hole_sq_of_not_mem_slideSet T hc)

private noncomputable def shuffledMate {n : ℕ} (T : Tiling (n + 1)) (blocks : Finset (ℤ × ℤ))
    (hblocks_eq : (blocks.biUnion fun r => sq r.1 r.2) = AD n \ slideSet T) :
    ℤ × ℤ → ℤ × ℤ := fun p' =>
  if hp' : p' ∈ slideSet T then
    let p := Classical.choose ((mem_slideSet_iff T p').mp hp')
    T.mate p + slide (n + 1) (T.mate p) p
  else if hp'_hole : p' ∈ AD n \ slideSet T then
    let r := Classical.choose (Finset.mem_biUnion.mp (hblocks_eq.symm ▸ hp'_hole))
    if p'.1 = r.1 then (r.1 + 1, p'.2) else (r.1, p'.2)
  else p'

private lemma exists_shuffled_of_top {n : ℕ} (T : Tiling (n + 1)) :
    ∃ T' : Tiling n, ShuffledRel T T' := by
  classical
  obtain ⟨blocks, hblocks_sub, hblocks_disj, hblocks_eq⟩ := exists_hole_partition T
  let mate' := shuffledMate T blocks hblocks_eq
  have hhole_block : ∀ p' ∈ AD n \ slideSet T, ∃ r ∈ blocks, p' ∈ sq r.1 r.2 := by
    intro p' hp'
    rwa [← hblocks_eq, Finset.mem_biUnion] at hp'
  have hslide_spec : ∀ p ∈ AD (n + 1) \ collidingCells (n + 1) T,
      mate' (p + slide (n + 1) p (T.mate p)) = T.mate p + slide (n + 1) (T.mate p) p := by
    intro p hp
    have hp_mem : p + slide (n + 1) p (T.mate p) ∈ slideSet T :=
      (mem_slideSet_iff T _).mpr ⟨p, hp, rfl⟩
    simp only [mate', shuffledMate, hp_mem, ↓reduceDIte]
    have hch := Classical.choose_spec ((mem_slideSet_iff T (p + slide (n + 1) p (T.mate p))).mp hp_mem)
    have hinj := slide_injOn T hch.1 hp hch.2
    rw [hinj]
  have hhole_spec : ∀ r ∈ blocks, ∀ p' ∈ sq r.1 r.2,
      mate' p' = if p'.1 = r.1 then (r.1 + 1, p'.2) else (r.1, p'.2) := by
    intro r hr p' hp'
    have hp'_H : p' ∈ AD n \ slideSet T := (hblocks_sub r hr).2 hp'
    have hp'_not : p' ∉ slideSet T := (Finset.mem_sdiff.mp hp'_H).2
    simp only [mate', shuffledMate, hp'_not, ↓reduceDIte, hp'_H]
    have hch := Classical.choose_spec (Finset.mem_biUnion.mp (hblocks_eq.symm ▸ hp'_H))
    have hr_eq : Classical.choose (Finset.mem_biUnion.mp (hblocks_eq.symm ▸ hp'_H)) = r := by
      by_contra hne
      exact Finset.disjoint_left.mp (hblocks_disj _ hch.1 r hr hne) hch.2 hp'
    rw [hr_eq]
  have hmate_col : ∀ p ∈ AD (n + 1), T.mate p ∈ collidingCells (n + 1) T →
      p ∈ collidingCells (n + 1) T := by
    intro p hp_ad hq_col
    simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hq_col ⊢
    rcases hq_col with ⟨⟨a, b⟩, ⟨ha, hpar, hpb⟩, hmem⟩
    refine ⟨(a, b), ⟨ha, hpar, hpb⟩, ?_⟩
    rw [← T.mate_invol p hp_ad]
    exact mate_mem_sq_of_isParallel hpb hmem
  have hmate'_mem : ∀ p' ∈ AD n, mate' p' ∈ AD n := by
    intro p' hp'
    by_cases hp'_slide : p' ∈ slideSet T
    · obtain ⟨p, hp, hslide⟩ := (mem_slideSet_iff T p').mp hp'_slide
      have hm_eq : mate' p' = T.mate p + slide (n + 1) (T.mate p) p := by
        rw [← hslide, hslide_spec p hp]
      rw [hm_eq]
      have hp_ad := (Finset.mem_sdiff.mp hp).1
      have hq_not_col : T.mate p ∉ collidingCells (n + 1) T := fun hq_col =>
        (Finset.mem_sdiff.mp hp).2 (hmate_col p hp_ad hq_col)
      have hmem_slide := slide_mem_AD T (Finset.mem_sdiff.mpr ⟨T.mate_mem p hp_ad, hq_not_col⟩)
      rwa [T.mate_invol p hp_ad] at hmem_slide
    · have hp'_H : p' ∈ AD n \ slideSet T := Finset.mem_sdiff.mpr ⟨hp', hp'_slide⟩
      obtain ⟨r, hr, hpr⟩ := hhole_block p' hp'_H
      have hm_eq := hhole_spec r hr p' hpr
      rw [hm_eq]
      refine (Finset.mem_sdiff.mp ((hblocks_sub r hr).2 ?_)).1
      rw [mem_sq_iff] at hpr ⊢
      split_ifs <;> omega
  have hmate'_adj : ∀ p' ∈ AD n, adj p' (mate' p') := by
    intro p' hp'
    by_cases hp'_slide : p' ∈ slideSet T
    · obtain ⟨p, hp, hslide⟩ := (mem_slideSet_iff T p').mp hp'_slide
      have hm_eq : mate' p' = T.mate p + slide (n + 1) (T.mate p) p := by
        rw [← hslide]; exact hslide_spec p hp
      rw [hm_eq, ← hslide]
      have hadj := T.mate_adj p (Finset.mem_sdiff.mp hp).1
      rw [← slide_symm (n + 1) hadj]
      exact @adj_add_slide (n + 1) p (T.mate p) hadj
    · have hp'_H : p' ∈ AD n \ slideSet T := Finset.mem_sdiff.mpr ⟨hp', hp'_slide⟩
      obtain ⟨r, hr, hpr⟩ := hhole_block p' hp'_H
      have hm_eq := hhole_spec r hr p' hpr
      rw [hm_eq]
      rw [mem_sq_iff] at hpr
      unfold adj
      split_ifs <;> omega
  have hmate'_invol : ∀ p' ∈ AD n, mate' (mate' p') = p' := by
    intro p' hp'
    by_cases hp'_slide : p' ∈ slideSet T
    · obtain ⟨p, hp, hslide⟩ := (mem_slideSet_iff T p').mp hp'_slide
      have hp_ad := (Finset.mem_sdiff.mp hp).1
      have hq_not_col : T.mate p ∉ collidingCells (n + 1) T := fun hq_col =>
        (Finset.mem_sdiff.mp hp).2 (hmate_col p hp_ad hq_col)
      have hq : T.mate p ∈ AD (n + 1) \ collidingCells (n + 1) T :=
        Finset.mem_sdiff.mpr ⟨T.mate_mem p hp_ad, hq_not_col⟩
      have hs_q := hslide_spec (T.mate p) hq
      rw [T.mate_invol p hp_ad] at hs_q
      have hm_p : mate' p' = T.mate p + slide (n + 1) (T.mate p) p := by
        rw [← hslide]; exact hslide_spec p hp
      exact (congrArg mate' hm_p).trans (hs_q.trans hslide)
    · have hp'_H : p' ∈ AD n \ slideSet T := Finset.mem_sdiff.mpr ⟨hp', hp'_slide⟩
      obtain ⟨r, hr, hpr⟩ := hhole_block p' hp'_H
      have hm_sq : (if p'.1 = r.1 then (r.1 + 1, p'.2) else (r.1, p'.2)) ∈ sq r.1 r.2 := by
        rw [mem_sq_iff] at hpr ⊢
        split_ifs <;> omega
      rw [hhole_spec r hr p' hpr, hhole_spec r hr _ hm_sq]
      rw [mem_sq_iff] at hpr
      split_ifs with h1 h2 <;> ext <;> dsimp only at * <;> omega
  have hmate'_out : ∀ p' ∉ AD n, mate' p' = p' := by
    intro p' hp'_out
    have hp'_not_slide : p' ∉ slideSet T := fun hs => by
      obtain ⟨p, hp, hslide⟩ := (mem_slideSet_iff T p').mp hs
      rw [← hslide] at hp'_out
      exact hp'_out (slide_mem_AD T hp)
    have hp'_not_H : p' ∉ AD n \ slideSet T := fun hH =>
      hp'_out (Finset.mem_sdiff.mp hH).1
    simp [mate', shuffledMate, hp'_not_slide, hp'_not_H]
  let T' : Tiling n := ⟨mate', hmate'_mem, hmate'_adj, hmate'_invol, hmate'_out⟩
  refine ⟨T', ?_⟩
  · have hnot_hole : ∀ p' ∈ slideSet T, p' ∉ holeCells n T' := by
      intro x hx hxh
      simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hxh
      rcases hxh with ⟨⟨a, b⟩, ⟨⟨ha, hpar_ab, hparb⟩, hmem_ab⟩⟩
      simp only [isParallelBlock, decide_eq_true_eq] at hparb
      by_cases hab_H : sq a b ⊆ AD n \ slideSet T
      · exact (Finset.mem_sdiff.mp (hab_H hmem_ab)).2 hx
      · obtain ⟨y, hy_sq, hy_not_H⟩ := Finset.not_subset.mp hab_H
        have hy_ad : y ∈ AD n := hparb.1 hy_sq
        have hy_slide : y ∈ slideSet T := by
          by_contra hy_ns
          exact hy_not_H (Finset.mem_sdiff.mpr ⟨hy_ad, hy_ns⟩)
        obtain ⟨py, hpy, hpy_slide⟩ := (mem_slideSet_iff T y).mp hy_slide
        have hall_slide : ∀ z ∈ sq a b, z ∈ slideSet T := by
          intro z hz_sq
          by_contra hz_ns
          have hz_H : z ∈ AD n \ slideSet T := Finset.mem_sdiff.mpr ⟨hparb.1 hz_sq, hz_ns⟩
          obtain ⟨r, hr, hzr⟩ := hhole_block z hz_H
          have hmz_sq : mate' z ∈ sq a b := by
            exact mate_mem_sq_of_isParallel (T := T')
              (by simp [isParallelBlock, T', hparb.1, hparb.2]) hz_sq
          have hmz_r : mate' z ∈ sq r.1 r.2 := by
            rw [hhole_spec r hr z hzr, mem_sq_iff]
            rw [mem_sq_iff] at hzr
            split_ifs <;> omega
          have hne_mz : z ≠ mate' z := by
            intro heq
            have h1 : (if z.1 = r.1 then (r.1 + 1, z.2) else (r.1, z.2)) = z := by
              rw [← hhole_spec r hr z hzr]; exact heq.symm
            rw [mem_sq_iff] at hzr
            split_ifs at h1 <;> have := congrArg Prod.fst h1 <;> dsimp only at this <;> omega
          have hr_eq : r = (a, b) := by
            have hr_par := (hblocks_sub r hr).1
            rw [mem_sq_iff] at hz_sq hzr hmz_sq hmz_r
            dsimp only at hr_par hpar_ab hz_sq hzr hmz_sq hmz_r hne_mz
            simp only [ne_eq, Prod.ext_iff] at hne_mz
            ext <;> omega
          rw [hr_eq] at hr
          exact (Finset.mem_sdiff.mp ((hblocks_sub (a, b) hr).2 hy_sq)).2 hy_slide
        have hpre_pair : ∀ z ∈ sq a b,
            z - slide n z (mate' z) ∈ AD (n + 1) \ collidingCells (n + 1) T ∧
            T.mate (z - slide n z (mate' z)) = mate' z - slide n z (mate' z) := by
          intro z hz_sq
          obtain ⟨pz, hpz, hpz_slide⟩ := (mem_slideSet_iff T z).mp (hall_slide z hz_sq)
          have hpz_ad := (Finset.mem_sdiff.mp hpz).1
          have hmz : mate' z = T.mate pz + slide (n + 1) (T.mate pz) pz := by
            rw [← hpz_slide, hslide_spec pz hpz]
          have hsz : slide n z (mate' z) = slide (n + 1) pz (T.mate pz) := by
            rw [hmz, ← hpz_slide, ← slide_symm (n + 1) (T.mate_adj pz hpz_ad),
              slide_back n (T.mate_adj pz hpz_ad)]
          have hsub_z : z - slide n z (mate' z) = pz := by
            rw [hsz, ← hpz_slide]; ext <;> simp
          rw [hsub_z]
          refine ⟨hpz, ?_⟩
          rw [hsz, hmz, slide_symm (n + 1) (T.mate_adj pz hpz_ad)]
          ext <;> simp
        have hba : black n (a, b) = true := by simp [black]; omega
        have hbb : black n (a, b + 1) = false := by
          simp [black, decide_eq_false_iff_not]; omega
        have hba1 : black n (a + 1, b) = false := by
          simp [black, decide_eq_false_iff_not]; omega
        rcases hparb.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hp1 := hpre_pair (a, b) (by simp [mem_sq_iff])
          have hp2 := hpre_pair (a, b + 1) (by rw [mem_sq_iff]; omega)
          have hs1 : slide n (a, b) (mate' (a, b)) = (0, -1) := by
            dsimp only [T'] at h1; rw [h1]; simp [slide, hba]
          have hs2 : slide n (a, b + 1) (mate' (a, b + 1)) = (0, 1) := by
            dsimp only [T'] at h2; rw [h2]; simp [slide, hbb]
          dsimp only [T'] at h1 h2
          rw [hs1, h1] at hp1
          rw [hs2, h2] at hp2
          simp only [show (a, b) - (0, -1) = (a, b + 1) by ext <;> simp,
            show (a + 1, b) - (0, -1) = (a + 1, b + 1) by ext <;> simp,
            show (a, b + 1) - (0, 1) = (a, b) by ext <;> simp,
            show (a + 1, b + 1) - (0, 1) = (a + 1, b) by ext <;> simp] at hp1 hp2
          have hcol_ab : isParallelBlock (n + 1) T a b = true := by
            simp only [isParallelBlock, decide_eq_true_eq]
            exact ⟨fun z hz => AD_subset_succ n (hparb.1 hz), Or.inl ⟨hp2.2, hp1.2⟩⟩
          have hp2_col : (a, b) ∈ collidingCells (n + 1) T :=
            mem_collidingCells_of_parallel T (by omega) (fun z hz => AD_subset_succ n (hparb.1 hz))
              (Or.inl ⟨hp2.2, hp1.2⟩) (by simp [mem_sq_iff])
          exact (Finset.mem_sdiff.mp hp2.1).2 hp2_col
        · have hp1 := hpre_pair (a, b) (by simp [mem_sq_iff])
          have hp2 := hpre_pair (a + 1, b) (by rw [mem_sq_iff]; omega)
          have hs1 : slide n (a, b) (mate' (a, b)) = (-1, 0) := by
            dsimp only [T'] at h1; rw [h1]; simp [slide, hba]
          have hs2 : slide n (a + 1, b) (mate' (a + 1, b)) = (1, 0) := by
            dsimp only [T'] at h2; rw [h2]; simp [slide, hba1]
          dsimp only [T'] at h1 h2
          rw [hs1, h1] at hp1
          rw [hs2, h2] at hp2
          simp only [show (a, b) - (-1, 0) = (a + 1, b) by ext <;> simp,
            show (a, b + 1) - (-1, 0) = (a + 1, b + 1) by ext <;> simp,
            show (a + 1, b) - (1, 0) = (a, b) by ext <;> simp,
            show (a + 1, b + 1) - (1, 0) = (a, b + 1) by ext <;> simp] at hp1 hp2
          have hp2_col : (a, b) ∈ collidingCells (n + 1) T :=
            mem_collidingCells_of_parallel T (by omega) (fun z hz => AD_subset_succ n (hparb.1 hz))
              (Or.inr ⟨hp2.2, hp1.2⟩) (by simp [mem_sq_iff])
          exact (Finset.mem_sdiff.mp hp2.1).2 hp2_col
    refine ⟨?_, ?_⟩
    · intro p hp
      have hp_ad := (Finset.mem_sdiff.mp hp).1
      have hp'_slide : p + slide (n + 1) p (T.mate p) ∈ slideSet T :=
        (mem_slideSet_iff T _).mpr ⟨p, hp, rfl⟩
      refine ⟨Finset.mem_sdiff.mpr ⟨slide_mem_AD T hp, hnot_hole _ hp'_slide⟩, ?_⟩
      dsimp only [T']
      rw [hslide_spec p hp, slide_symm (n + 1) (T.mate_adj p hp_ad)]
    · intro p' hp'
      have hp'_ad := (Finset.mem_sdiff.mp hp').1
      have hp'_nh := (Finset.mem_sdiff.mp hp').2
      have hp'_slide : p' ∈ slideSet T := by
        by_contra hp'_ns
        have hp'_H : p' ∈ AD n \ slideSet T := Finset.mem_sdiff.mpr ⟨hp'_ad, hp'_ns⟩
        obtain ⟨r, hr, hpr⟩ := hhole_block p' hp'_H
        apply hp'_nh
        simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter]
        refine ⟨r, ⟨(Finset.mem_sdiff.mp ((hblocks_sub r hr).2 (by simp [mem_sq_iff]))).1,
          (hblocks_sub r hr).1, ?_⟩, hpr⟩
        simp only [isParallelBlock, decide_eq_true_eq]
        refine ⟨fun z hz => (Finset.mem_sdiff.mp ((hblocks_sub r hr).2 hz)).1, Or.inl ⟨?_, ?_⟩⟩
        · dsimp only [T']; rw [hhole_spec r hr (r.1, r.2) (by simp [mem_sq_iff])]; simp
        · dsimp only [T']; rw [hhole_spec r hr (r.1, r.2 + 1) (by rw [mem_sq_iff]; omega)]; simp
      obtain ⟨p, hp, hslide⟩ := (mem_slideSet_iff T p').mp hp'_slide
      have hp_ad := (Finset.mem_sdiff.mp hp).1
      have hmz : mate' p' = T.mate p + slide (n + 1) (T.mate p) p := by
        rw [← hslide, hslide_spec p hp]
      have hsz : slide n p' (mate' p') = slide (n + 1) p (T.mate p) := by
        rw [hmz, ← hslide, ← slide_symm (n + 1) (T.mate_adj p hp_ad),
          slide_back n (T.mate_adj p hp_ad)]
      dsimp only
      rw [hsz]
      refine ⟨by rw [← hslide]; simpa using hp, ?_⟩
      dsimp only [T']
      rw [hmz, ← hslide, slide_symm (n + 1) (T.mate_adj p hp_ad)]
      ext <;> simp

private lemma black_sub_slide (n : ℕ) {p q : ℤ × ℤ} (h : adj p q) :
    black (n + 1) (p - slide n p q) = black n p := by
  unfold adj at h
  rcases (by omega : (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
      (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1)) with
    ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ <;>
  · simp only [black, slide, hq1, hq2]
    split_ifs <;> simp only [Prod.fst_sub, Prod.snd_sub, decide_eq_decide] <;> push_cast <;> omega

private lemma backSlide_eq_cases_true {n : ℕ} {p q c : ℤ × ℤ}
    (hadj : adj p q) (hb : black n p = true) (hsub : p - slide n p q = c) :
    (p = (c.1, c.2 - 1) ∧ q = (c.1 + 1, c.2 - 1)) ∨
    (p = (c.1, c.2 + 1) ∧ q = (c.1 - 1, c.2 + 1)) ∨
    (p = (c.1 - 1, c.2) ∧ q = (c.1 - 1, c.2 + 1)) ∨
    (p = (c.1 + 1, c.2) ∧ q = (c.1 + 1, c.2 - 1)) := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  rcases c with ⟨cx, cy⟩
  unfold adj at hadj
  dsimp only at hadj ⊢
  rcases (by omega : (qx = px + 1 ∧ qy = py) ∨ (qx = px - 1 ∧ qy = py) ∨
      (qx = px ∧ qy = py + 1) ∨ (qx = px ∧ qy = py - 1)) with
    ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩
  · have h1 : slide n (px, py) (qx, qy) = (0, -1) := by simp [slide, hb, hqx, hqy]
    rw [h1] at hsub
    have hx : px - 0 = cx := congrArg Prod.fst hsub
    have hy : py - (-1) = cy := congrArg Prod.snd hsub
    exact Or.inl ⟨by ext <;> omega, by ext <;> omega⟩
  · have h1 : slide n (px, py) (qx, qy) = (0, 1) := by simp [slide, hb, hqx, hqy]
    rw [h1] at hsub
    have hx : px - 0 = cx := congrArg Prod.fst hsub
    have hy : py - 1 = cy := congrArg Prod.snd hsub
    exact Or.inr (Or.inl ⟨by ext <;> omega, by ext <;> omega⟩)
  · have h1 : slide n (px, py) (qx, qy) = (-1, 0) := by simp [slide, hb, hqx, hqy]
    rw [h1] at hsub
    have hx : px - (-1) = cx := congrArg Prod.fst hsub
    have hy : py - 0 = cy := congrArg Prod.snd hsub
    exact Or.inr (Or.inr (Or.inl ⟨by ext <;> omega, by ext <;> omega⟩))
  · have h1 : slide n (px, py) (qx, qy) = (1, 0) := by simp [slide, hb, hqx, hqy]
    rw [h1] at hsub
    have hx : px - 1 = cx := congrArg Prod.fst hsub
    have hy : py - 0 = cy := congrArg Prod.snd hsub
    exact Or.inr (Or.inr (Or.inr ⟨by ext <;> omega, by ext <;> omega⟩))

private lemma backSlide_eq_cases_false {n : ℕ} {p q c : ℤ × ℤ}
    (hadj : adj p q) (hb : black n p = false) (hsub : p - slide n p q = c) :
    (p = (c.1, c.2 + 1) ∧ q = (c.1 + 1, c.2 + 1)) ∨
    (p = (c.1, c.2 - 1) ∧ q = (c.1 - 1, c.2 - 1)) ∨
    (p = (c.1 + 1, c.2) ∧ q = (c.1 + 1, c.2 + 1)) ∨
    (p = (c.1 - 1, c.2) ∧ q = (c.1 - 1, c.2 - 1)) := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  rcases c with ⟨cx, cy⟩
  unfold adj at hadj
  dsimp only at hadj ⊢
  rcases (by omega : (qx = px + 1 ∧ qy = py) ∨ (qx = px - 1 ∧ qy = py) ∨
      (qx = px ∧ qy = py + 1) ∨ (qx = px ∧ qy = py - 1)) with
    ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩
  · have h1 : slide n (px, py) (qx, qy) = (0, 1) := by simp [slide, hb, hqx, hqy]
    rw [h1] at hsub
    have hx : px - 0 = cx := congrArg Prod.fst hsub
    have hy : py - 1 = cy := congrArg Prod.snd hsub
    exact Or.inl ⟨by ext <;> omega, by ext <;> omega⟩
  · have h1 : slide n (px, py) (qx, qy) = (0, -1) := by simp [slide, hb, hqx, hqy]
    rw [h1] at hsub
    have hx : px - 0 = cx := congrArg Prod.fst hsub
    have hy : py - (-1) = cy := congrArg Prod.snd hsub
    exact Or.inr (Or.inl ⟨by ext <;> omega, by ext <;> omega⟩)
  · have h1 : slide n (px, py) (qx, qy) = (1, 0) := by simp [slide, hb, hqx, hqy]
    rw [h1] at hsub
    have hx : px - 1 = cx := congrArg Prod.fst hsub
    have hy : py - 0 = cy := congrArg Prod.snd hsub
    exact Or.inr (Or.inr (Or.inl ⟨by ext <;> omega, by ext <;> omega⟩))
  · have h1 : slide n (px, py) (qx, qy) = (-1, 0) := by simp [slide, hb, hqx, hqy]
    rw [h1] at hsub
    have hx : px - (-1) = cx := congrArg Prod.fst hsub
    have hy : py - 0 = cy := congrArg Prod.snd hsub
    exact Or.inr (Or.inr (Or.inr ⟨by ext <;> omega, by ext <;> omega⟩))

private lemma backSlide_injOn_true_aux {n : ℕ} (T' : Tiling n) {p₁ p₂ c : ℤ × ℤ}
    (hp₁_mem : p₁ ∈ AD n) (hp₁_not : p₁ ∉ holeCells n T')
    (hp₂_mem : p₂ ∈ AD n) (hp₂_not : p₂ ∉ holeCells n T')
    (hb₁ : black n p₁ = true) (hb₂ : black n p₂ = true)
    (hs₁ : p₁ - slide n p₁ (T'.mate p₁) = c)
    (hs₂ : p₂ - slide n p₂ (T'.mate p₂) = c) : p₁ = p₂ := by
  by_contra hne
  have h1 := backSlide_eq_cases_true (T'.mate_adj p₁ hp₁_mem) hb₁ hs₁
  have h2 := backSlide_eq_cases_true (T'.mate_adj p₂ hp₂_mem) hb₂ hs₂
  have hq₁_mem := T'.mate_mem p₁ hp₁_mem
  have hq₂_mem := T'.mate_mem p₂ hp₂_mem
  have hBC_excl : ∀ (p q : ℤ × ℤ), p ∈ AD n → q ∈ AD n →
      (p = (c.1, c.2 + 1) ∧ T'.mate p = (c.1 - 1, c.2 + 1)) →
      (q = (c.1 - 1, c.2) ∧ T'.mate q = (c.1 - 1, c.2 + 1)) → False := by
    intro p q hp_ad hq_ad ⟨hp, hmp⟩ ⟨hq, hmq⟩
    have h1' := congrArg T'.mate hmp
    have h2' := congrArg T'.mate hmq
    rw [T'.mate_invol _ hp_ad] at h1'
    rw [T'.mate_invol _ hq_ad] at h2'
    have hfst := congrArg Prod.fst (h1'.trans h2'.symm)
    simp only [hp, hq] at hfst
    omega
  have hAD_excl : ∀ (p q : ℤ × ℤ), p ∈ AD n → q ∈ AD n →
      (p = (c.1, c.2 - 1) ∧ T'.mate p = (c.1 + 1, c.2 - 1)) →
      (q = (c.1 + 1, c.2) ∧ T'.mate q = (c.1 + 1, c.2 - 1)) → False := by
    rintro p q hp_ad hq_ad ⟨hp, hmp⟩ ⟨hq, hmq⟩
    have h1' := congrArg T'.mate hmp
    have h2' := congrArg T'.mate hmq
    rw [T'.mate_invol _ hp_ad] at h1'
    rw [T'.mate_invol _ hq_ad] at h2'
    have hfst := congrArg Prod.fst (h1'.trans h2'.symm)
    simp only [hp, hq] at hfst
    omega
  have hc_mem : c ∈ AD n := by
    rcases h1 with ⟨rfl, hq1⟩ | ⟨rfl, hq1⟩ | ⟨rfl, hq1⟩ | ⟨rfl, hq1⟩ <;>
    rcases h2 with ⟨rfl, hq2⟩ | ⟨rfl, hq2⟩ | ⟨rfl, hq2⟩ | ⟨rfl, hq2⟩
    all_goals first
      | exact absurd rfl hne
      | exact absurd (hAD_excl _ _ hp₁_mem hp₂_mem ⟨rfl, hq1⟩ ⟨rfl, hq2⟩) id
      | exact absurd (hAD_excl _ _ hp₂_mem hp₁_mem ⟨rfl, hq2⟩ ⟨rfl, hq1⟩) id
      | exact absurd (hBC_excl _ _ hp₁_mem hp₂_mem ⟨rfl, hq1⟩ ⟨rfl, hq2⟩) id
      | exact absurd (hBC_excl _ _ hp₂_mem hp₁_mem ⟨rfl, hq2⟩ ⟨rfl, hq1⟩) id
      | (rw [hq1] at hq₁_mem; rw [hq2] at hq₂_mem
         rw [mem_AD_iff] at hp₁_mem hp₂_mem hq₁_mem hq₂_mem ⊢
         rcases (by omega : c.1 ≤ -1 ∨ c.1 = 0 ∨ c.1 = 1 ∨ 2 ≤ c.1) with hc1 | hc1 | hc1 | hc1 <;>
         rcases (by omega : c.2 ≤ -1 ∨ c.2 = 0 ∨ c.2 = 1 ∨ 2 ≤ c.2) with hc2 | hc2 | hc2 | hc2 <;>
         omega)
  have hpar_c : (c.1 + c.2 + n) % 2 = 1 := by
    simp only [black, decide_eq_true_eq] at hb₁
    rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> dsimp only at hb₁ <;> omega
  have hcm_mem := T'.mate_mem c hc_mem
  have hcm_adj := T'.mate_adj c hc_mem
  unfold adj at hcm_adj
  have hnot_A : T'.mate c = (c.1 + 1, c.2) ∨ T'.mate c = (c.1, c.2 - 1) →
      ∀ p ∈ AD n, p ∉ holeCells n T' →
      ¬((p = (c.1, c.2 - 1) ∧ T'.mate p = (c.1 + 1, c.2 - 1)) ∨
        (p = (c.1 + 1, c.2) ∧ T'.mate p = (c.1 + 1, c.2 - 1))) := by
    intro hcm p hp_ad hp_not hp_cases
    rcases hcm with hce | hcs
    · rcases hp_cases with ⟨rfl, hmp⟩ | ⟨rfl, hmp⟩
      · have hc1_mem : (c.1 + 1, c.2) ∈ AD n := by rw [← hce]; exact hcm_mem
        have hq_mem : (c.1 + 1, c.2 - 1) ∈ AD n := by rw [← hmp]; exact T'.mate_mem _ hp_ad
        have hsub_sq : sq c.1 (c.2 - 1) ⊆ AD n :=
          sq_subset_AD_of_mem hp_ad hq_mem
            (by rw [show c.2 - 1 + 1 = c.2 by ring]; exact hc_mem)
            (by rw [show c.2 - 1 + 1 = c.2 by ring]; exact hc1_mem)
        have hmem_hole := mem_holeCells_of_parallel T' (a := c.1) (b := c.2 - 1) (by omega)
          hsub_sq (Or.inl ⟨hmp, by rw [show c.2 - 1 + 1 = c.2 by ring]; exact hce⟩)
          (p := (c.1, c.2 - 1)) (by simp [mem_sq_iff])
        exact hp_not hmem_hole
      · have h3 := congrArg T'.mate hce
        rw [T'.mate_invol _ hc_mem, hmp] at h3
        exact absurd (congrArg Prod.snd h3) (by omega)
    · rcases hp_cases with ⟨rfl, hmp⟩ | ⟨rfl, hmp⟩
      · have h3 := congrArg T'.mate hcs
        rw [T'.mate_invol _ hc_mem, hmp] at h3
        exact absurd (congrArg Prod.fst h3) (by omega)
      · have hcs_mem : (c.1, c.2 - 1) ∈ AD n := by rw [← hcs]; exact hcm_mem
        have hq_mem : (c.1 + 1, c.2 - 1) ∈ AD n := by rw [← hmp]; exact T'.mate_mem _ hp_ad
        have hsub_sq : sq c.1 (c.2 - 1) ⊆ AD n :=
          sq_subset_AD_of_mem hcs_mem hq_mem
            (by rw [show c.2 - 1 + 1 = c.2 by ring]; exact hc_mem)
            (by rw [show c.2 - 1 + 1 = c.2 by ring]; exact hp_ad)
        have hcs' : T'.mate (c.1, c.2 - 1) = (c.1, c.2 - 1 + 1) := by
          have h3 := congrArg T'.mate hcs; rw [T'.mate_invol _ hc_mem] at h3
          rw [show c.2 - 1 + 1 = c.2 by ring]; exact h3.symm
        have hmp' : T'.mate (c.1 + 1, c.2 - 1) = (c.1 + 1, c.2 - 1 + 1) := by
          have h3 := congrArg T'.mate hmp; rw [T'.mate_invol _ hp_ad] at h3
          rw [show c.2 - 1 + 1 = c.2 by ring]; exact h3.symm
        have hmem_hole := mem_holeCells_of_parallel T' (a := c.1) (b := c.2 - 1) (by omega)
          hsub_sq (Or.inr ⟨hcs', hmp'⟩)
          (p := (c.1 + 1, c.2)) (by rw [mem_sq_iff]; omega)
        exact hp_not hmem_hole
  have hnot_B : T'.mate c = (c.1 - 1, c.2) ∨ T'.mate c = (c.1, c.2 + 1) →
      ∀ p ∈ AD n, p ∉ holeCells n T' →
      ¬((p = (c.1, c.2 + 1) ∧ T'.mate p = (c.1 - 1, c.2 + 1)) ∨
        (p = (c.1 - 1, c.2) ∧ T'.mate p = (c.1 - 1, c.2 + 1))) := by
    intro hcm p hp_ad hp_not hp_cases
    rcases hcm with hcw | hcn
    · rcases hp_cases with ⟨rfl, hmp⟩ | ⟨rfl, hmp⟩
      · have hcw_mem : (c.1 - 1, c.2) ∈ AD n := by rw [← hcw]; exact hcm_mem
        have hq_mem : (c.1 - 1, c.2 + 1) ∈ AD n := by rw [← hmp]; exact T'.mate_mem _ hp_ad
        have hsub_sq : sq (c.1 - 1) c.2 ⊆ AD n :=
          sq_subset_AD_of_mem hcw_mem (by rw [show c.1 - 1 + 1 = c.1 by ring]; exact hc_mem)
            hq_mem (by rw [show c.1 - 1 + 1 = c.1 by ring]; exact hp_ad)
        have hcw' : T'.mate (c.1 - 1, c.2) = (c.1 - 1 + 1, c.2) := by
          have h3 := congrArg T'.mate hcw; rw [T'.mate_invol _ hc_mem] at h3
          rw [show c.1 - 1 + 1 = c.1 by ring]; exact h3.symm
        have hmp' : T'.mate (c.1 - 1, c.2 + 1) = (c.1 - 1 + 1, c.2 + 1) := by
          have h3 := congrArg T'.mate hmp; rw [T'.mate_invol _ hp_ad] at h3
          rw [show c.1 - 1 + 1 = c.1 by ring]; exact h3.symm
        have hmem_hole := mem_holeCells_of_parallel T' (a := c.1 - 1) (b := c.2) (by omega)
          hsub_sq (Or.inl ⟨hcw', hmp'⟩)
          (p := (c.1, c.2 + 1)) (by rw [mem_sq_iff]; omega)
        exact hp_not hmem_hole
      · have h3 := congrArg T'.mate hcw
        rw [T'.mate_invol _ hc_mem, hmp] at h3
        exact absurd (congrArg Prod.snd h3) (by omega)
    · rcases hp_cases with ⟨rfl, hmp⟩ | ⟨rfl, hmp⟩
      · have h3 := congrArg T'.mate hcn
        rw [T'.mate_invol _ hc_mem, hmp] at h3
        exact absurd (congrArg Prod.fst h3) (by omega)
      · have hcn_mem : (c.1, c.2 + 1) ∈ AD n := by rw [← hcn]; exact hcm_mem
        have hq_mem : (c.1 - 1, c.2 + 1) ∈ AD n := by rw [← hmp]; exact T'.mate_mem _ hp_ad
        have hsub_sq : sq (c.1 - 1) c.2 ⊆ AD n :=
          sq_subset_AD_of_mem hp_ad (by rw [show c.1 - 1 + 1 = c.1 by ring]; exact hc_mem)
            hq_mem (by rw [show c.1 - 1 + 1 = c.1 by ring]; exact hcn_mem)
        have hmem_hole := mem_holeCells_of_parallel T' (a := c.1 - 1) (b := c.2) (by omega)
          hsub_sq (Or.inr ⟨hmp, by rw [show c.1 - 1 + 1 = c.1 by ring]; exact hcn⟩)
          (p := (c.1 - 1, c.2)) (by simp [mem_sq_iff])
        exact hp_not hmem_hole
  rcases (by omega :
      (T'.mate c).1 = c.1 + 1 ∧ (T'.mate c).2 = c.2 ∨
      (T'.mate c).1 = c.1 - 1 ∧ (T'.mate c).2 = c.2 ∨
      (T'.mate c).1 = c.1 ∧ (T'.mate c).2 = c.2 + 1 ∨
      (T'.mate c).1 = c.1 ∧ (T'.mate c).2 = c.2 - 1) with
    ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hce : T'.mate c = (c.1 + 1, c.2) := Prod.ext hx hy
    have hA1 := hnot_A (Or.inl hce) p₁ hp₁_mem hp₁_not
    have hA2 := hnot_A (Or.inl hce) p₂ hp₂_mem hp₂_not
    rcases h1 with h1_case | h1_case | h1_case | h1_case <;>
    rcases h2 with h2_case | h2_case | h2_case | h2_case
    all_goals first
      | exact absurd (Or.inl h1_case) hA1
      | exact absurd (Or.inr h1_case) hA1
      | exact absurd (Or.inl h2_case) hA2
      | exact absurd (Or.inr h2_case) hA2
      | exact hne (h1_case.1.trans h2_case.1.symm)
      | exact hBC_excl p₁ p₂ hp₁_mem hp₂_mem h1_case h2_case
      | exact hBC_excl p₂ p₁ hp₂_mem hp₁_mem h2_case h1_case
  · have hcw : T'.mate c = (c.1 - 1, c.2) := Prod.ext hx hy
    have hB1 := hnot_B (Or.inl hcw) p₁ hp₁_mem hp₁_not
    have hB2 := hnot_B (Or.inl hcw) p₂ hp₂_mem hp₂_not
    rcases h1 with h1_case | h1_case | h1_case | h1_case <;>
    rcases h2 with h2_case | h2_case | h2_case | h2_case
    all_goals first
      | exact absurd (Or.inl h1_case) hB1
      | exact absurd (Or.inr h1_case) hB1
      | exact absurd (Or.inl h2_case) hB2
      | exact absurd (Or.inr h2_case) hB2
      | exact hne (h1_case.1.trans h2_case.1.symm)
      | exact hAD_excl p₁ p₂ hp₁_mem hp₂_mem h1_case h2_case
      | exact hAD_excl p₂ p₁ hp₂_mem hp₁_mem h2_case h1_case
  · have hcn : T'.mate c = (c.1, c.2 + 1) := Prod.ext hx hy
    have hB1 := hnot_B (Or.inr hcn) p₁ hp₁_mem hp₁_not
    have hB2 := hnot_B (Or.inr hcn) p₂ hp₂_mem hp₂_not
    rcases h1 with h1_case | h1_case | h1_case | h1_case <;>
    rcases h2 with h2_case | h2_case | h2_case | h2_case
    all_goals first
      | exact absurd (Or.inl h1_case) hB1
      | exact absurd (Or.inr h1_case) hB1
      | exact absurd (Or.inl h2_case) hB2
      | exact absurd (Or.inr h2_case) hB2
      | exact hne (h1_case.1.trans h2_case.1.symm)
      | exact hAD_excl p₁ p₂ hp₁_mem hp₂_mem h1_case h2_case
      | exact hAD_excl p₂ p₁ hp₂_mem hp₁_mem h2_case h1_case
  · have hcs : T'.mate c = (c.1, c.2 - 1) := Prod.ext hx hy
    have hA1 := hnot_A (Or.inr hcs) p₁ hp₁_mem hp₁_not
    have hA2 := hnot_A (Or.inr hcs) p₂ hp₂_mem hp₂_not
    rcases h1 with h1_case | h1_case | h1_case | h1_case <;>
    rcases h2 with h2_case | h2_case | h2_case | h2_case
    all_goals first
      | exact absurd (Or.inl h1_case) hA1
      | exact absurd (Or.inr h1_case) hA1
      | exact absurd (Or.inl h2_case) hA2
      | exact absurd (Or.inr h2_case) hA2
      | exact hne (h1_case.1.trans h2_case.1.symm)
      | exact hBC_excl p₁ p₂ hp₁_mem hp₂_mem h1_case h2_case
      | exact hBC_excl p₂ p₁ hp₂_mem hp₁_mem h2_case h1_case

private lemma mem_holeCells_flipX {m : ℕ} (T : Tiling m) (p : ℤ × ℤ) :
    p ∈ holeCells m T.flipX ↔ (1 - p.1, p.2) ∈ holeCells m T := by
  simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hpar, hparb⟩, hmem⟩⟩
    refine ⟨(-a, b), ⟨⟨?_, by omega, ?_⟩, ?_⟩⟩
    · rw [isParallelBlock_flipX] at hparb
      simp only [isParallelBlock, decide_eq_true_eq] at hparb
      exact hparb.1 (by rw [mem_sq_iff]; omega)
    · rwa [← isParallelBlock_flipX]
    · rw [mem_sq_iff] at hmem ⊢; omega
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hpar, hparb⟩, hmem⟩⟩
    refine ⟨(-a, b), ⟨⟨?_, by omega, ?_⟩, ?_⟩⟩
    · have hparb' : isParallelBlock m T.flipX (-a) b = true := by
        rw [isParallelBlock_flipX]; simpa using hparb
      simp only [isParallelBlock, decide_eq_true_eq] at hparb'
      exact hparb'.1 (by rw [mem_sq_iff]; omega)
    · rw [isParallelBlock_flipX]; simpa using hparb
    · rw [mem_sq_iff] at hmem ⊢; omega

private lemma backSlide_injOn {n : ℕ} (T' : Tiling n) :
    Set.InjOn (fun p' => p' - slide n p' (T'.mate p'))
      ((AD n \ holeCells n T' : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  rw [Finset.mem_coe, Finset.mem_sdiff] at hp₁ hp₂
  have hb_eq : black n p₁ = black n p₂ := by
    have h1 := black_sub_slide n (T'.mate_adj p₁ hp₁.1)
    have h2 := black_sub_slide n (T'.mate_adj p₂ hp₂.1)
    dsimp only at heq
    rw [heq] at h1
    exact h1.symm.trans h2
  cases hbp : black n p₁
  · have hb₂ : black n p₂ = false := by rw [← hb_eq, hbp]
    have hp₁'_mem : (1 - p₁.1, p₁.2) ∈ AD n := by rw [mem_AD_iff] at hp₁ ⊢; omega
    have hp₂'_mem : (1 - p₂.1, p₂.2) ∈ AD n := by rw [mem_AD_iff] at hp₂ ⊢; omega
    have hp₁'_not : (1 - p₁.1, p₁.2) ∉ holeCells n T'.flipX := by
      rw [mem_holeCells_flipX]; simpa using hp₁.2
    have hp₂'_not : (1 - p₂.1, p₂.2) ∉ holeCells n T'.flipX := by
      rw [mem_holeCells_flipX]; simpa using hp₂.2
    have hb₁' : black n (1 - p₁.1, p₁.2) = true := by
      rw [black_flipX, hbp]; rfl
    have hb₂' : black n (1 - p₂.1, p₂.2) = true := by
      rw [black_flipX, hb₂]; rfl
    have hsub' : (1 - p₁.1, p₁.2) - slide n (1 - p₁.1, p₁.2) (T'.flipX.mate (1 - p₁.1, p₁.2)) =
        (1 - p₂.1, p₂.2) - slide n (1 - p₂.1, p₂.2) (T'.flipX.mate (1 - p₂.1, p₂.2)) := by
      simp only [Tiling.flipX, show 1 - (1 - p₁.1) = p₁.1 by ring,
        show 1 - (1 - p₂.1) = p₂.1 by ring]
      have hs1 := slide_flipX n p₁ (T'.mate p₁)
      have hs2 := slide_flipX n p₂ (T'.mate p₂)
      rw [hs1, hs2]
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      simp only [Prod.fst_sub, Prod.snd_sub] at hx hy
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega
    have hres := backSlide_injOn_true_aux T'.flipX hp₁'_mem hp₁'_not hp₂'_mem hp₂'_not
      hb₁' hb₂' hsub' rfl
    have hx := congrArg Prod.fst hres
    have hy := congrArg Prod.snd hres
    ext <;> dsimp only at hx hy <;> omega
  · have hb₂ : black n p₂ = true := by rw [← hb_eq, hbp]
    exact backSlide_injOn_true_aux T' hp₁.1 hp₁.2 hp₂.1 hp₂.2 hbp hb₂ heq rfl

private def backSlideSet {n : ℕ} (T' : Tiling n) : Finset (ℤ × ℤ) :=
  (AD n \ holeCells n T').image (fun p' => p' - slide n p' (T'.mate p'))

private lemma mem_backSlideSet_iff {n : ℕ} (T' : Tiling n) (c : ℤ × ℤ) :
    c ∈ backSlideSet T' ↔ ∃ p' ∈ AD n \ holeCells n T', p' - slide n p' (T'.mate p') = c := by
  simp [backSlideSet]

private lemma mem_holeCells_swapXY {m : ℕ} (T : Tiling m) (p : ℤ × ℤ) :
    p ∈ holeCells m T.swapXY ↔ (p.2, p.1) ∈ holeCells m T := by
  simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hpar, hparb⟩, hmem⟩⟩
    refine ⟨(b, a), ⟨⟨?_, by omega, ?_⟩, ?_⟩⟩
    · have hparb' : isParallelBlock m T b a = true := by rwa [← isParallelBlock_swapXY]
      simp only [isParallelBlock, decide_eq_true_eq] at hparb'
      exact hparb'.1 (by rw [mem_sq_iff]; omega)
    · rwa [← isParallelBlock_swapXY]
    · rw [mem_sq_iff] at hmem ⊢; omega
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hpar, hparb⟩, hmem⟩⟩
    refine ⟨(b, a), ⟨⟨?_, by omega, ?_⟩, ?_⟩⟩
    · have hparb' : isParallelBlock m T.swapXY b a = true := by rwa [isParallelBlock_swapXY]
      simp only [isParallelBlock, decide_eq_true_eq] at hparb'
      exact hparb'.1 (by rw [mem_sq_iff]; omega)
    · rwa [isParallelBlock_swapXY]
    · rw [mem_sq_iff] at hmem ⊢; omega

private lemma mem_holeCells_rot180 {m : ℕ} (T : Tiling m) (p : ℤ × ℤ) :
    p ∈ holeCells m T.rot180 ↔ (1 - p.1, 1 - p.2) ∈ holeCells m T := by
  simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hpar, hparb⟩, hmem⟩⟩
    refine ⟨(-a, -b), ⟨⟨?_, by omega, ?_⟩, ?_⟩⟩
    · rw [isParallelBlock_rot180] at hparb
      simp only [isParallelBlock, decide_eq_true_eq] at hparb
      exact hparb.1 (by rw [mem_sq_iff]; omega)
    · rwa [← isParallelBlock_rot180]
    · rw [mem_sq_iff] at hmem ⊢; omega
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hpar, hparb⟩, hmem⟩⟩
    refine ⟨(-a, -b), ⟨⟨?_, by omega, ?_⟩, ?_⟩⟩
    · have hparb' : isParallelBlock m T.rot180 (-a) (-b) = true := by
        rw [isParallelBlock_rot180]; simpa using hparb
      simp only [isParallelBlock, decide_eq_true_eq] at hparb'
      exact hparb'.1 (by rw [mem_sq_iff]; omega)
    · rw [isParallelBlock_rot180]; simpa using hparb
    · rw [mem_sq_iff] at hmem ⊢; omega

private lemma mem_backSlideSet_swapXY {n : ℕ} (T' : Tiling n) (c : ℤ × ℤ) :
    c ∈ backSlideSet T'.swapXY ↔ (c.2, c.1) ∈ backSlideSet T' := by
  simp only [mem_backSlideSet_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨px, py⟩, ⟨hp_mem, hp_not⟩, hslide⟩
    refine ⟨(py, px), ⟨by rw [mem_AD_iff] at hp_mem ⊢; omega, ?_⟩, ?_⟩
    · simpa [mem_holeCells_swapXY] using hp_not
    · simp only [Tiling.swapXY] at hslide
      have hs' := slide_swapXY n (py, px) (T'.mate (py, px))
      dsimp only at hs'
      rw [hs'] at hslide
      have hx := congrArg Prod.fst hslide
      have hy := congrArg Prod.snd hslide
      simp only [Prod.fst_sub, Prod.snd_sub] at hx hy
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega
  · rintro ⟨⟨px, py⟩, ⟨hp_mem, hp_not⟩, hslide⟩
    refine ⟨(py, px), ⟨by rw [mem_AD_iff] at hp_mem ⊢; omega, ?_⟩, ?_⟩
    · rw [mem_holeCells_swapXY]; simpa using hp_not
    · simp only [Tiling.swapXY]
      have hs := slide_swapXY n (px, py) (T'.mate (px, py))
      dsimp only at hs
      rw [hs]
      have hx := congrArg Prod.fst hslide
      have hy := congrArg Prod.snd hslide
      simp only [Prod.fst_sub, Prod.snd_sub] at hx hy
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega

private lemma mem_backSlideSet_rot180 {n : ℕ} (T' : Tiling n) (c : ℤ × ℤ) :
    c ∈ backSlideSet T'.rot180 ↔ (1 - c.1, 1 - c.2) ∈ backSlideSet T' := by
  simp only [mem_backSlideSet_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨px, py⟩, ⟨hp_mem, hp_not⟩, hslide⟩
    refine ⟨(1 - px, 1 - py), ⟨by rw [mem_AD_iff] at hp_mem ⊢; omega, ?_⟩, ?_⟩
    · simpa [mem_holeCells_rot180] using hp_not
    · simp only [Tiling.rot180] at hslide
      have hs' := slide_rot180 n (1 - px, 1 - py) (T'.mate (1 - px, 1 - py))
      dsimp only at hs'
      simp only [show 1 - (1 - px) = px by ring, show 1 - (1 - py) = py by ring] at hs'
      rw [hs'] at hslide
      have hx := congrArg Prod.fst hslide
      have hy := congrArg Prod.snd hslide
      simp only [Prod.fst_sub, Prod.snd_sub] at hx hy
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega
  · rintro ⟨⟨px, py⟩, ⟨hp_mem, hp_not⟩, hslide⟩
    refine ⟨(1 - px, 1 - py), ⟨by rw [mem_AD_iff] at hp_mem ⊢; omega, ?_⟩, ?_⟩
    · rw [mem_holeCells_rot180]; simpa using hp_not
    · simp only [Tiling.rot180, show 1 - (1 - px) = px by ring, show 1 - (1 - py) = py by ring]
      have hs := slide_rot180 n (px, py) (T'.mate (px, py))
      dsimp only at hs
      rw [hs]
      have hx := congrArg Prod.fst hslide
      have hy := congrArg Prod.snd hslide
      simp only [Prod.fst_sub, Prod.snd_sub] at hx hy
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega

private lemma mem_backSlideSet_flipX {n : ℕ} (T' : Tiling n) (c : ℤ × ℤ) :
    c ∈ backSlideSet T'.flipX ↔ (1 - c.1, c.2) ∈ backSlideSet T' := by
  simp only [mem_backSlideSet_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨px, py⟩, ⟨hp_mem, hp_not⟩, hslide⟩
    refine ⟨(1 - px, py), ⟨by rw [mem_AD_iff] at hp_mem ⊢; omega, ?_⟩, ?_⟩
    · simpa [mem_holeCells_flipX] using hp_not
    · simp only [Tiling.flipX] at hslide
      have hs' := slide_flipX n (1 - px, py) (T'.mate (1 - px, py))
      dsimp only at hs'
      simp only [show 1 - (1 - px) = px by ring] at hs'
      rw [hs'] at hslide
      have hx := congrArg Prod.fst hslide
      have hy := congrArg Prod.snd hslide
      simp only [Prod.fst_sub, Prod.snd_sub] at hx hy
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega
  · rintro ⟨⟨px, py⟩, ⟨hp_mem, hp_not⟩, hslide⟩
    refine ⟨(1 - px, py), ⟨by rw [mem_AD_iff] at hp_mem ⊢; omega, ?_⟩, ?_⟩
    · rw [mem_holeCells_flipX]; simpa using hp_not
    · simp only [Tiling.flipX, show 1 - (1 - px) = px by ring]
      have hs := slide_flipX n (px, py) (T'.mate (px, py))
      dsimp only at hs
      rw [hs]
      have hx := congrArg Prod.fst hslide
      have hy := congrArg Prod.snd hslide
      simp only [Prod.fst_sub, Prod.snd_sub] at hx hy
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega

private lemma not_mem_holeCells_of_not_sq_AD {n : ℕ} (T' : Tiling n) {p q : ℤ × ℤ} {a b : ℤ}
    (hpar : (a + b + n) % 2 = 0) (hpq : p ≠ q)
    (hp : p ∈ sq a b) (hq : q ∈ sq a b)
    (hnot_ad : ¬ sq a b ⊆ AD n) (hm_p : T'.mate p = q) : p ∉ holeCells n T' := by
  intro hcol
  simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
  rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
  dsimp only at hpar'
  have hq0 := mate_mem_sq_of_isParallel hparb hp0
  rw [hm_p] at hq0
  rw [mem_sq_iff] at hp hq hp0 hq0
  have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2)
  have ha' : a' = a := by omega
  have hb' : b' = b := by omega
  subst ha'; subst hb'
  simp only [isParallelBlock, decide_eq_true_eq] at hparb
  exact hnot_ad hparb.1

set_option maxHeartbeats 400000 in
private lemma exists_colliding_sq_true_east {n : ℕ} (T' : Tiling n)
    {x y : ℤ} (hc : (x, y) ∈ AD n) (hnot : (x, y) ∉ backSlideSet T')
    (hpar : (x + y + n) % 2 = 0) (hmate : T'.mate (x, y) = (x + 1, y)) :
    sq (x - 1) (y - 1) ⊆ AD (n + 1) \ backSlideSet T' := by
  have hq_mem : (x + 1, y) ∈ AD n := by rw [← hmate]; exact T'.mate_mem _ hc
  have hsub_ad : sq (x - 1) (y - 1) ⊆ AD (n + 1) := by
    intro ⟨zx, zy⟩ hz
    rw [mem_sq_iff] at hz
    rw [mem_AD_iff] at hc hq_mem ⊢
    rcases (by omega : x ≤ -1 ∨ x = 0 ∨ x = 1 ∨ 2 ≤ x) with hx | hx | hx | hx <;>
    rcases (by omega : y ≤ -1 ∨ y = 0 ∨ y = 1 ∨ 2 ≤ y) with hy | hy | hy | hy <;>
    omega
  intro ⟨zx, zy⟩ hz
  refine Finset.mem_sdiff.mpr ⟨hsub_ad hz, ?_⟩
  rw [mem_sq_iff] at hz
  rcases (by omega : (zx = x ∧ zy = y) ∨ (zx = x ∧ zy = y - 1) ∨
      (zx = x - 1 ∧ zy = y) ∨ (zx = x - 1 ∧ zy = y - 1)) with
    ⟨hzx, hzy⟩ | ⟨hzx, hzy⟩ | ⟨hzx, hzy⟩ | ⟨hzx, hzy⟩ <;>
  rw [hzx, hzy]
  · exact hnot
  · intro hback
    rw [mem_backSlideSet_iff] at hback
    rcases hback with ⟨p', hp', hslide⟩
    rw [Finset.mem_sdiff] at hp'
    have hb_p' : black n p' = true := by
      have h1 := black_sub_slide n (T'.mate_adj p' hp'.1)
      rw [hslide] at h1
      have h2 : black (n + 1) (x, y - 1) = true := by simp [black]; omega
      rw [← h1, h2]
    rcases backSlide_eq_cases_true (T'.mate_adj p' hp'.1) hb_p' hslide with
      ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
    dsimp only at hp' hq' <;>
    simp only [show y - 1 - 1 = y - 2 by ring, show y - 1 + 1 = y by ring] at hp' hq'
    · have h1_mem : (x, y - 1) ∈ AD n := by
        rw [mem_AD_iff] at hc hp' ⊢; omega
      have h1_adj := T'.mate_adj (x, y - 1) h1_mem
      have h1_mem' := T'.mate_mem (x, y - 1) h1_mem
      unfold adj at h1_adj
      rcases (by omega : (T'.mate (x, y - 1)).1 = x + 1 ∧ (T'.mate (x, y - 1)).2 = y - 1 ∨
          (T'.mate (x, y - 1)).1 = x - 1 ∧ (T'.mate (x, y - 1)).2 = y - 1 ∨
          (T'.mate (x, y - 1)).1 = x ∧ (T'.mate (x, y - 1)).2 = y ∨
          (T'.mate (x, y - 1)).1 = x ∧ (T'.mate (x, y - 1)).2 = y - 2) with
        ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · have h1_eq : T'.mate (x, y - 1) = (x + 1, y - 1) := Prod.ext ha1 ha2
        have hsq : sq x (y - 2) ⊆ AD n := sq_subset_AD_of_mem hp'.1
          (by rw [← hq']; exact T'.mate_mem _ hp'.1)
          (by rw [show y - 2 + 1 = y - 1 by ring]; exact h1_mem)
          (by rw [show y - 2 + 1 = y - 1 by ring]; rw [← h1_eq]; exact h1_mem')
        have hmem_hole := mem_holeCells_of_parallel T' (a := x) (b := y - 2) (by omega)
          hsq (Or.inl ⟨hq', by rw [show y - 2 + 1 = y - 1 by ring]; exact h1_eq⟩)
          (p := (x, y - 2)) (by rw [mem_sq_iff]; omega)
        exact hp'.2 hmem_hole
      · have h1_eq : T'.mate (x, y - 1) = (x - 1, y - 1) := Prod.ext ha1 ha2
        have hnot_hole : (x, y - 1) ∉ holeCells n T' := by
          intro hcol
          simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
          rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
          have hq0 := mate_mem_sq_of_isParallel hparb hp0
          rw [h1_eq] at hq0
          rw [mem_sq_iff] at hp0 hq0
          have ha' : a' = x - 1 := by omega
          have hb' : b' = y - 1 := by omega
          subst ha'; subst hb'
          have hm_xy := mate_mem_sq_of_isParallel hparb (p := (x, y)) (by rw [mem_sq_iff]; omega)
          rw [hmate, mem_sq_iff] at hm_xy; omega
        have hbs : (x, y - 1) - slide n (x, y - 1) (T'.mate (x, y - 1)) = (x, y) := by
          have hb0 : black n (x, y - 1) = false := by simp [black]; omega
          simp [slide, hb0, h1_eq]
        exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
          ⟨(x, y - 1), Finset.mem_sdiff.mpr ⟨h1_mem, hnot_hole⟩, hbs⟩)
      · have := congrArg T'.mate (Prod.ext ha1 ha2 : T'.mate (x, y - 1) = (x, y))
        rw [T'.mate_invol _ h1_mem, hmate] at this
        exact absurd (congrArg Prod.fst this) (by omega)
      · have := congrArg T'.mate (Prod.ext ha1 ha2 : T'.mate (x, y - 1) = (x, y - 2))
        rw [T'.mate_invol _ h1_mem, hq'] at this
        exact absurd (congrArg Prod.fst this) (by omega)
    · have := congrArg Prod.fst (hmate.symm.trans hq')
      dsimp only at this; omega
    · have hm' : T'.mate (x - 1, y) = (x - 1, y - 1) := by
        have h3 := congrArg T'.mate hq'
        rw [T'.mate_invol _ hp'.1] at h3
        exact h3.symm
      have hx1_mem : (x - 1, y) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
      have hnot_hole : (x - 1, y) ∉ holeCells n T' := by
        intro hcol
        simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
        rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
        have hq0 := mate_mem_sq_of_isParallel hparb hp0
        rw [hm'] at hq0
        rw [mem_sq_iff] at hp0 hq0
        have ha' : a' = x - 1 := by omega
        have hb' : b' = y - 1 := by omega
        subst ha'; subst hb'
        have hm_xy := mate_mem_sq_of_isParallel hparb (p := (x, y)) (by rw [mem_sq_iff]; omega)
        rw [hmate, mem_sq_iff] at hm_xy; omega
      have hbs : (x - 1, y) - slide n (x - 1, y) (T'.mate (x - 1, y)) = (x, y) := by
        have hb0 : black n (x - 1, y) = false := by simp [black]; omega
        simp [slide, hb0, hm']
      exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
        ⟨(x - 1, y), Finset.mem_sdiff.mpr ⟨hx1_mem, hnot_hole⟩, hbs⟩)
    · have h1_mem : (x, y - 1) ∈ AD n := by rw [mem_AD_iff] at hc hp' ⊢; omega
      have h1_adj := T'.mate_adj (x, y - 1) h1_mem
      have h1_mem' := T'.mate_mem (x, y - 1) h1_mem
      unfold adj at h1_adj
      rcases (by omega : (T'.mate (x, y - 1)).1 = x + 1 ∧ (T'.mate (x, y - 1)).2 = y - 1 ∨
          (T'.mate (x, y - 1)).1 = x - 1 ∧ (T'.mate (x, y - 1)).2 = y - 1 ∨
          (T'.mate (x, y - 1)).1 = x ∧ (T'.mate (x, y - 1)).2 = y ∨
          (T'.mate (x, y - 1)).1 = x ∧ (T'.mate (x, y - 1)).2 = y - 2) with
        ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · have := congrArg T'.mate (Prod.ext ha1 ha2 : T'.mate (x, y - 1) = (x + 1, y - 1))
        rw [T'.mate_invol _ h1_mem, hq'] at this
        exact absurd (congrArg Prod.snd this) (by omega)
      · have h1_eq : T'.mate (x, y - 1) = (x - 1, y - 1) := Prod.ext ha1 ha2
        have hnot_hole : (x, y - 1) ∉ holeCells n T' := by
          intro hcol
          simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
          rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
          have hq0 := mate_mem_sq_of_isParallel hparb hp0
          rw [h1_eq] at hq0
          rw [mem_sq_iff] at hp0 hq0
          have ha' : a' = x - 1 := by omega
          have hb' : b' = y - 1 := by omega
          subst ha'; subst hb'
          have hm_xy := mate_mem_sq_of_isParallel hparb (p := (x, y)) (by rw [mem_sq_iff]; omega)
          rw [hmate, mem_sq_iff] at hm_xy; omega
        have hbs : (x, y - 1) - slide n (x, y - 1) (T'.mate (x, y - 1)) = (x, y) := by
          have hb0 : black n (x, y - 1) = false := by simp [black]; omega
          simp [slide, hb0, h1_eq]
        exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
          ⟨(x, y - 1), Finset.mem_sdiff.mpr ⟨h1_mem, hnot_hole⟩, hbs⟩)
      · have := congrArg T'.mate (Prod.ext ha1 ha2 : T'.mate (x, y - 1) = (x, y))
        rw [T'.mate_invol _ h1_mem, hmate] at this
        exact absurd (congrArg Prod.fst this) (by omega)
      · have h1_eq : T'.mate (x, y - 1) = (x, y - 2) := Prod.ext ha1 ha2
        have hp'_mem := T'.mate_mem _ hp'.1
        rw [hq'] at hp'_mem
        have hsq : sq x (y - 2) ⊆ AD n := sq_subset_AD_of_mem
          (by rw [← h1_eq]; exact h1_mem') hp'_mem
          (by rw [show y - 2 + 1 = y - 1 by ring]; exact h1_mem)
          (by rw [show y - 2 + 1 = y - 1 by ring]; exact hp'.1)
        have h1_eq' : T'.mate (x, y - 2) = (x, y - 2 + 1) := by
          have h3 := congrArg T'.mate h1_eq
          rw [T'.mate_invol _ h1_mem] at h3
          rw [show y - 2 + 1 = y - 1 by ring]; exact h3.symm
        have hq'' : T'.mate (x + 1, y - 2) = (x + 1, y - 2 + 1) := by
          have h3 := congrArg T'.mate hq'
          rw [T'.mate_invol _ hp'.1] at h3
          rw [show y - 2 + 1 = y - 1 by ring]; exact h3.symm
        have hmem_hole := mem_holeCells_of_parallel T' (a := x) (b := y - 2) (by omega)
          hsq (Or.inr ⟨h1_eq', hq''⟩)
          (p := (x + 1, y - 1)) (by rw [mem_sq_iff]; omega)
        exact hp'.2 hmem_hole
  · intro hback
    rw [mem_backSlideSet_iff] at hback
    rcases hback with ⟨p', hp', hslide⟩
    rw [Finset.mem_sdiff] at hp'
    have hb_p' : black n p' = true := by
      have h1 := black_sub_slide n (T'.mate_adj p' hp'.1)
      rw [hslide] at h1
      have h2 : black (n + 1) (x - 1, y) = true := by simp [black]; omega
      rw [← h1, h2]
    rcases backSlide_eq_cases_true (T'.mate_adj p' hp'.1) hb_p' hslide with
      ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
    dsimp only at hp' hq' <;>
    simp only [show x - 1 - 1 = x - 2 by ring, show x - 1 + 1 = x by ring] at hp' hq'
    · have hm' : T'.mate (x, y - 1) = (x - 1, y - 1) := by
        have h3 := congrArg T'.mate hq'
        rw [T'.mate_invol _ hp'.1] at h3
        exact h3.symm
      have hx1_mem : (x, y - 1) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
      have hnot_hole : (x, y - 1) ∉ holeCells n T' := by
        intro hcol
        simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
        rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
        have hq0 := mate_mem_sq_of_isParallel hparb hp0
        rw [hm'] at hq0
        rw [mem_sq_iff] at hp0 hq0
        have ha' : a' = x - 1 := by omega
        have hb' : b' = y - 1 := by omega
        subst ha'; subst hb'
        have hm_xy := mate_mem_sq_of_isParallel hparb (p := (x, y)) (by rw [mem_sq_iff]; omega)
        rw [hmate, mem_sq_iff] at hm_xy; omega
      have hbs : (x, y - 1) - slide n (x, y - 1) (T'.mate (x, y - 1)) = (x, y) := by
        have hb0 : black n (x, y - 1) = false := by simp [black]; omega
        simp [slide, hb0, hm']
      exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
        ⟨(x, y - 1), Finset.mem_sdiff.mpr ⟨hx1_mem, hnot_hole⟩, hbs⟩)
    · have h1_mem : (x - 1, y) ∈ AD n := by rw [mem_AD_iff] at hc hp' ⊢; omega
      have h1_adj := T'.mate_adj (x - 1, y) h1_mem
      have h1_mem' := T'.mate_mem (x - 1, y) h1_mem
      unfold adj at h1_adj
      rcases (by omega : (T'.mate (x - 1, y)).1 = x ∧ (T'.mate (x - 1, y)).2 = y ∨
          (T'.mate (x - 1, y)).1 = x - 2 ∧ (T'.mate (x - 1, y)).2 = y ∨
          (T'.mate (x - 1, y)).1 = x - 1 ∧ (T'.mate (x - 1, y)).2 = y + 1 ∨
          (T'.mate (x - 1, y)).1 = x - 1 ∧ (T'.mate (x - 1, y)).2 = y - 1) with
        ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · have := congrArg T'.mate (Prod.ext ha1 ha2 : T'.mate (x - 1, y) = (x, y))
        rw [T'.mate_invol _ h1_mem, hmate] at this
        exact absurd (congrArg Prod.fst this) (by omega)
      · have h1_eq : T'.mate (x - 1, y) = (x - 2, y) := Prod.ext ha1 ha2
        have hq'_mem := T'.mate_mem _ hp'.1
        rw [hq'] at hq'_mem
        have hsq : sq (x - 2) y ⊆ AD n := sq_subset_AD_of_mem
          (by rw [h1_eq] at h1_mem'; exact h1_mem')
          (by rw [show x - 2 + 1 = x - 1 by ring]; exact h1_mem)
          hq'_mem
          (by rw [show x - 2 + 1 = x - 1 by ring]; exact hp'.1)
        have h1_eq' : T'.mate (x - 2, y) = (x - 2 + 1, y) := by
          have h3 := congrArg T'.mate h1_eq
          rw [T'.mate_invol _ h1_mem] at h3
          rw [show x - 2 + 1 = x - 1 by ring]; exact h3.symm
        have hq'' : T'.mate (x - 2, y + 1) = (x - 2 + 1, y + 1) := by
          have h3 := congrArg T'.mate hq'
          rw [T'.mate_invol _ hp'.1] at h3
          rw [show x - 2 + 1 = x - 1 by ring]; exact h3.symm
        have hmem_hole := mem_holeCells_of_parallel T' (a := x - 2) (b := y) (by omega)
          hsq (Or.inl ⟨h1_eq', hq''⟩)
          (p := (x - 1, y + 1)) (by rw [mem_sq_iff]; omega)
        exact hp'.2 hmem_hole
      · have := congrArg T'.mate (Prod.ext ha1 ha2 : T'.mate (x - 1, y) = (x - 1, y + 1))
        rw [T'.mate_invol _ h1_mem, hq'] at this
        exact absurd (congrArg Prod.fst this) (by omega)
      · have h1_eq : T'.mate (x - 1, y) = (x - 1, y - 1) := Prod.ext ha1 ha2
        have hnot_hole : (x - 1, y) ∉ holeCells n T' := by
          intro hcol
          simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
          rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
          have hq0 := mate_mem_sq_of_isParallel hparb hp0
          rw [h1_eq] at hq0
          rw [mem_sq_iff] at hp0 hq0
          have ha' : a' = x - 1 := by omega
          have hb' : b' = y - 1 := by omega
          subst ha'; subst hb'
          have hm_xy := mate_mem_sq_of_isParallel hparb (p := (x, y)) (by rw [mem_sq_iff]; omega)
          rw [hmate, mem_sq_iff] at hm_xy; omega
        have hbs : (x - 1, y) - slide n (x - 1, y) (T'.mate (x - 1, y)) = (x, y) := by
          have hb0 : black n (x - 1, y) = false := by simp [black]; omega
          simp [slide, hb0, h1_eq]
        exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
          ⟨(x - 1, y), Finset.mem_sdiff.mpr ⟨h1_mem, hnot_hole⟩, hbs⟩)
    · have h1_mem : (x - 1, y) ∈ AD n := by rw [mem_AD_iff] at hc hp' ⊢; omega
      have h1_adj := T'.mate_adj (x - 1, y) h1_mem
      have h1_mem' := T'.mate_mem (x - 1, y) h1_mem
      unfold adj at h1_adj
      rcases (by omega : (T'.mate (x - 1, y)).1 = x ∧ (T'.mate (x - 1, y)).2 = y ∨
          (T'.mate (x - 1, y)).1 = x - 2 ∧ (T'.mate (x - 1, y)).2 = y ∨
          (T'.mate (x - 1, y)).1 = x - 1 ∧ (T'.mate (x - 1, y)).2 = y + 1 ∨
          (T'.mate (x - 1, y)).1 = x - 1 ∧ (T'.mate (x - 1, y)).2 = y - 1) with
        ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · have := congrArg T'.mate (Prod.ext ha1 ha2 : T'.mate (x - 1, y) = (x, y))
        rw [T'.mate_invol _ h1_mem, hmate] at this
        exact absurd (congrArg Prod.fst this) (by omega)
      · have := congrArg T'.mate (Prod.ext ha1 ha2 : T'.mate (x - 1, y) = (x - 2, y))
        rw [T'.mate_invol _ h1_mem, hq'] at this
        exact absurd (congrArg Prod.snd this) (by omega)
      · have h1_eq : T'.mate (x - 1, y) = (x - 1, y + 1) := Prod.ext ha1 ha2
        have hq'_mem := T'.mate_mem _ hp'.1
        rw [hq'] at hq'_mem
        have hsq : sq (x - 2) y ⊆ AD n := sq_subset_AD_of_mem hp'.1
          (by rw [show x - 2 + 1 = x - 1 by ring]; exact h1_mem)
          hq'_mem
          (by rw [show x - 2 + 1 = x - 1 by ring, ← h1_eq]; exact h1_mem')
        have hmem_hole := mem_holeCells_of_parallel T' (a := x - 2) (b := y) (by omega)
          hsq (Or.inr ⟨hq', by rw [show x - 2 + 1 = x - 1 by ring]; exact h1_eq⟩)
          (p := (x - 2, y)) (by rw [mem_sq_iff]; omega)
        exact hp'.2 hmem_hole
      · have h1_eq : T'.mate (x - 1, y) = (x - 1, y - 1) := Prod.ext ha1 ha2
        have hnot_hole : (x - 1, y) ∉ holeCells n T' := by
          intro hcol
          simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
          rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
          have hq0 := mate_mem_sq_of_isParallel hparb hp0
          rw [h1_eq] at hq0
          rw [mem_sq_iff] at hp0 hq0
          have ha' : a' = x - 1 := by omega
          have hb' : b' = y - 1 := by omega
          subst ha'; subst hb'
          have hm_xy := mate_mem_sq_of_isParallel hparb (p := (x, y)) (by rw [mem_sq_iff]; omega)
          rw [hmate, mem_sq_iff] at hm_xy; omega
        have hbs : (x - 1, y) - slide n (x - 1, y) (T'.mate (x - 1, y)) = (x, y) := by
          have hb0 : black n (x - 1, y) = false := by simp [black]; omega
          simp [slide, hb0, h1_eq]
        exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
          ⟨(x - 1, y), Finset.mem_sdiff.mpr ⟨h1_mem, hnot_hole⟩, hbs⟩)
    · have := hmate.symm.trans hq'
      exact absurd (congrArg Prod.fst this) (by omega)
  · intro hback
    rw [mem_backSlideSet_iff] at hback
    rcases hback with ⟨p', hp', hslide⟩
    rw [Finset.mem_sdiff] at hp'
    have hb_p' : black n p' = false := by
      have h1 := black_sub_slide n (T'.mate_adj p' hp'.1)
      rw [hslide] at h1
      have h2 : black (n + 1) (x - 1, y - 1) = false := by simp [black]; omega
      rw [← h1, h2]
    rcases backSlide_eq_cases_false (T'.mate_adj p' hp'.1) hb_p' hslide with
      ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
    dsimp only at hp' hq' <;>
    simp only [show y - 1 - 1 = y - 2 by ring, show y - 1 + 1 = y by ring,
      show x - 1 - 1 = x - 2 by ring, show x - 1 + 1 = x by ring] at hp' hq'
    · have := congrArg T'.mate hq'
      rw [T'.mate_invol _ hp'.1, hmate] at this
      exact absurd (congrArg Prod.fst this) (by omega)
    · have h1_mem : (x - 1, y - 1) ∈ AD n := by rw [mem_AD_iff] at hc hp' ⊢; omega
      have h1_adj := T'.mate_adj (x - 1, y - 1) h1_mem
      have h1_mem' := T'.mate_mem (x - 1, y - 1) h1_mem
      unfold adj at h1_adj
      rcases (by omega : (T'.mate (x - 1, y - 1)).1 = x ∧ (T'.mate (x - 1, y - 1)).2 = y - 1 ∨
          (T'.mate (x - 1, y - 1)).1 = x - 2 ∧ (T'.mate (x - 1, y - 1)).2 = y - 1 ∨
          (T'.mate (x - 1, y - 1)).1 = x - 1 ∧ (T'.mate (x - 1, y - 1)).2 = y ∨
          (T'.mate (x - 1, y - 1)).1 = x - 1 ∧ (T'.mate (x - 1, y - 1)).2 = y - 2) with
        ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · have h1_eq : T'.mate (x - 1, y - 1) = (x, y - 1) := Prod.ext ha1 ha2
        have hnot_hole : (x, y - 1) ∉ holeCells n T' := by
          intro hcol
          simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
          rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
          have hq0 := mate_mem_sq_of_isParallel hparb hp0
          have h1_eq' : T'.mate (x, y - 1) = (x - 1, y - 1) := by
            have h3 := congrArg T'.mate h1_eq
            rw [T'.mate_invol _ h1_mem] at h3; exact h3.symm
          rw [h1_eq'] at hq0
          rw [mem_sq_iff] at hp0 hq0
          have ha' : a' = x - 1 := by omega
          have hb' : b' = y - 1 := by omega
          subst ha'; subst hb'
          have hm_xy := mate_mem_sq_of_isParallel hparb (p := (x, y)) (by rw [mem_sq_iff]; omega)
          rw [hmate, mem_sq_iff] at hm_xy; omega
        have h1_eq' : T'.mate (x, y - 1) = (x - 1, y - 1) := by
          have h3 := congrArg T'.mate h1_eq
          rw [T'.mate_invol _ h1_mem] at h3; exact h3.symm
        have hbs : (x, y - 1) - slide n (x, y - 1) (T'.mate (x, y - 1)) = (x, y) := by
          have hb0 : black n (x, y - 1) = false := by simp [black]; omega
          simp [slide, hb0, h1_eq']
        exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
          ⟨(x, y - 1), Finset.mem_sdiff.mpr ⟨by rw [← h1_eq]; exact h1_mem', hnot_hole⟩, hbs⟩)
      · have h1_eq : T'.mate (x - 1, y - 1) = (x - 2, y - 1) := Prod.ext ha1 ha2
        have hq'_mem := T'.mate_mem _ hp'.1
        rw [hq'] at hq'_mem
        have hsq : sq (x - 2) (y - 2) ⊆ AD n := sq_subset_AD_of_mem hq'_mem
          (by rw [show x - 2 + 1 = x - 1 by ring]; exact hp'.1)
          (by rw [show y - 2 + 1 = y - 1 by ring, ← h1_eq]; exact h1_mem')
          (by rw [show x - 2 + 1 = x - 1 by ring, show y - 2 + 1 = y - 1 by ring]; exact h1_mem)
        have hq'' : T'.mate (x - 2, y - 2) = (x - 2 + 1, y - 2) := by
          have h3 := congrArg T'.mate hq'
          rw [T'.mate_invol _ hp'.1] at h3
          rw [show x - 2 + 1 = x - 1 by ring]; exact h3.symm
        have h1_eq' : T'.mate (x - 2, y - 2 + 1) = (x - 2 + 1, y - 2 + 1) := by
          have h3 := congrArg T'.mate h1_eq
          rw [T'.mate_invol _ h1_mem] at h3
          rw [show x - 2 + 1 = x - 1 by ring, show y - 2 + 1 = y - 1 by ring]; exact h3.symm
        have hmem_hole := mem_holeCells_of_parallel T' (a := x - 2) (b := y - 2) (by omega)
          hsq (Or.inl ⟨hq'', h1_eq'⟩)
          (p := (x - 1, y - 2)) (by rw [mem_sq_iff]; omega)
        exact hp'.2 hmem_hole
      · have h1_eq : T'.mate (x - 1, y - 1) = (x - 1, y) := Prod.ext ha1 ha2
        have h1_eq' : T'.mate (x - 1, y) = (x - 1, y - 1) := by
          have h3 := congrArg T'.mate h1_eq
          rw [T'.mate_invol _ h1_mem] at h3; exact h3.symm
        have hnot_hole : (x - 1, y) ∉ holeCells n T' := by
          intro hcol
          simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
          rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
          have hq0 := mate_mem_sq_of_isParallel hparb hp0
          rw [h1_eq'] at hq0
          rw [mem_sq_iff] at hp0 hq0
          have ha' : a' = x - 1 := by omega
          have hb' : b' = y - 1 := by omega
          subst ha'; subst hb'
          have hm_xy := mate_mem_sq_of_isParallel hparb (p := (x, y)) (by rw [mem_sq_iff]; omega)
          rw [hmate, mem_sq_iff] at hm_xy; omega
        have hbs : (x - 1, y) - slide n (x - 1, y) (T'.mate (x - 1, y)) = (x, y) := by
          have hb0 : black n (x - 1, y) = false := by simp [black]; omega
          simp [slide, hb0, h1_eq']
        exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
          ⟨(x - 1, y), Finset.mem_sdiff.mpr ⟨by rw [← h1_eq]; exact h1_mem', hnot_hole⟩, hbs⟩)
      · have := congrArg T'.mate (Prod.ext ha1 ha2 : T'.mate (x - 1, y - 1) = (x - 1, y - 2))
        rw [T'.mate_invol _ h1_mem, hq'] at this
        exact absurd (congrArg Prod.fst this) (by omega)
    · have := congrArg T'.mate hq'
      rw [T'.mate_invol _ hp'.1, hmate] at this
      exact absurd (congrArg Prod.fst this) (by omega)
    · have h1_mem : (x - 1, y - 1) ∈ AD n := by rw [mem_AD_iff] at hc hp' ⊢; omega
      have h1_adj := T'.mate_adj (x - 1, y - 1) h1_mem
      have h1_mem' := T'.mate_mem (x - 1, y - 1) h1_mem
      unfold adj at h1_adj
      rcases (by omega : (T'.mate (x - 1, y - 1)).1 = x ∧ (T'.mate (x - 1, y - 1)).2 = y - 1 ∨
          (T'.mate (x - 1, y - 1)).1 = x - 2 ∧ (T'.mate (x - 1, y - 1)).2 = y - 1 ∨
          (T'.mate (x - 1, y - 1)).1 = x - 1 ∧ (T'.mate (x - 1, y - 1)).2 = y ∨
          (T'.mate (x - 1, y - 1)).1 = x - 1 ∧ (T'.mate (x - 1, y - 1)).2 = y - 2) with
        ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · have h1_eq : T'.mate (x - 1, y - 1) = (x, y - 1) := Prod.ext ha1 ha2
        have h1_eq' : T'.mate (x, y - 1) = (x - 1, y - 1) := by
          have h3 := congrArg T'.mate h1_eq
          rw [T'.mate_invol _ h1_mem] at h3; exact h3.symm
        have hnot_hole : (x, y - 1) ∉ holeCells n T' := by
          intro hcol
          simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
          rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
          have hq0 := mate_mem_sq_of_isParallel hparb hp0
          rw [h1_eq'] at hq0
          rw [mem_sq_iff] at hp0 hq0
          have ha' : a' = x - 1 := by omega
          have hb' : b' = y - 1 := by omega
          subst ha'; subst hb'
          have hm_xy := mate_mem_sq_of_isParallel hparb (p := (x, y)) (by rw [mem_sq_iff]; omega)
          rw [hmate, mem_sq_iff] at hm_xy; omega
        have hbs : (x, y - 1) - slide n (x, y - 1) (T'.mate (x, y - 1)) = (x, y) := by
          have hb0 : black n (x, y - 1) = false := by simp [black]; omega
          simp [slide, hb0, h1_eq']
        exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
          ⟨(x, y - 1), Finset.mem_sdiff.mpr ⟨by rw [← h1_eq]; exact h1_mem', hnot_hole⟩, hbs⟩)
      · have := congrArg T'.mate (Prod.ext ha1 ha2 : T'.mate (x - 1, y - 1) = (x - 2, y - 1))
        rw [T'.mate_invol _ h1_mem, hq'] at this
        exact absurd (congrArg Prod.snd this) (by omega)
      · have h1_eq : T'.mate (x - 1, y - 1) = (x - 1, y) := Prod.ext ha1 ha2
        have h1_eq' : T'.mate (x - 1, y) = (x - 1, y - 1) := by
          have h3 := congrArg T'.mate h1_eq
          rw [T'.mate_invol _ h1_mem] at h3; exact h3.symm
        have hnot_hole : (x - 1, y) ∉ holeCells n T' := by
          intro hcol
          simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
          rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
          have hq0 := mate_mem_sq_of_isParallel hparb hp0
          rw [h1_eq'] at hq0
          rw [mem_sq_iff] at hp0 hq0
          have ha' : a' = x - 1 := by omega
          have hb' : b' = y - 1 := by omega
          subst ha'; subst hb'
          have hm_xy := mate_mem_sq_of_isParallel hparb (p := (x, y)) (by rw [mem_sq_iff]; omega)
          rw [hmate, mem_sq_iff] at hm_xy; omega
        have hbs : (x - 1, y) - slide n (x - 1, y) (T'.mate (x - 1, y)) = (x, y) := by
          have hb0 : black n (x - 1, y) = false := by simp [black]; omega
          simp [slide, hb0, h1_eq']
        exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
          ⟨(x - 1, y), Finset.mem_sdiff.mpr ⟨by rw [← h1_eq]; exact h1_mem', hnot_hole⟩, hbs⟩)
      · have h1_eq : T'.mate (x - 1, y - 1) = (x - 1, y - 2) := Prod.ext ha1 ha2
        have hq'_mem := T'.mate_mem _ hp'.1
        rw [hq'] at hq'_mem
        have hsq : sq (x - 2) (y - 2) ⊆ AD n := sq_subset_AD_of_mem hq'_mem
          (by rw [show x - 2 + 1 = x - 1 by ring, ← h1_eq]; exact h1_mem')
          (by rw [show y - 2 + 1 = y - 1 by ring]; exact hp'.1)
          (by rw [show x - 2 + 1 = x - 1 by ring, show y - 2 + 1 = y - 1 by ring]; exact h1_mem)
        have hq'' : T'.mate (x - 2, y - 2) = (x - 2, y - 2 + 1) := by
          have h3 := congrArg T'.mate hq'
          rw [T'.mate_invol _ hp'.1] at h3
          rw [show y - 2 + 1 = y - 1 by ring]; exact h3.symm
        have h1_eq' : T'.mate (x - 2 + 1, y - 2) = (x - 2 + 1, y - 2 + 1) := by
          have h3 := congrArg T'.mate h1_eq
          rw [T'.mate_invol _ h1_mem] at h3
          rw [show x - 2 + 1 = x - 1 by ring, show y - 2 + 1 = y - 1 by ring]; exact h3.symm
        have hmem_hole := mem_holeCells_of_parallel T' (a := x - 2) (b := y - 2) (by omega)
          hsq (Or.inr ⟨hq'', h1_eq'⟩)
          (p := (x - 2, y - 1)) (by rw [mem_sq_iff]; omega)
        exact hp'.2 hmem_hole

private lemma exists_colliding_sq_outer_ne {n : ℕ} (T' : Tiling n)
    {x y : ℤ} (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hsum : x + y = n + 2)
    (hnot : (x, y) ∉ backSlideSet T') :
    sq (x - 1) (y - 1) ⊆ AD (n + 1) \ backSlideSet T' := by
  have hsub_ad : sq (x - 1) (y - 1) ⊆ AD (n + 1) := by
    intro ⟨zx, zy⟩ hz
    rw [mem_sq_iff] at hz
    rw [mem_AD_iff]
    omega
  intro ⟨zx, zy⟩ hz
  refine Finset.mem_sdiff.mpr ⟨hsub_ad hz, ?_⟩
  rw [mem_sq_iff] at hz
  rcases (by omega : (zx = x ∧ zy = y) ∨ (zx = x ∧ zy = y - 1) ∨
      (zx = x - 1 ∧ zy = y) ∨ (zx = x - 1 ∧ zy = y - 1)) with
    ⟨hzx, hzy⟩ | ⟨hzx, hzy⟩ | ⟨hzx, hzy⟩ | ⟨hzx, hzy⟩ <;>
  rw [hzx, hzy]
  · exact hnot
  · intro hback
    rw [mem_backSlideSet_iff] at hback
    rcases hback with ⟨p', hp', hslide⟩
    rw [Finset.mem_sdiff] at hp'
    have hb_p' : black n p' = true := by
      have h1 := black_sub_slide n (T'.mate_adj p' hp'.1)
      rw [hslide] at h1
      have h2 : black (n + 1) (x, y - 1) = true := by simp [black]; omega
      rw [← h1, h2]
    rcases backSlide_eq_cases_true (T'.mate_adj p' hp'.1) hb_p' hslide with
      ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
    dsimp only at hp' hq' <;>
    simp only [show y - 1 - 1 = y - 2 by ring, show y - 1 + 1 = y by ring] at hp' hq'
    · have hp_ad := hp'.1
      have hq_ad : (x + 1, y - 2) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp_ad
      rw [mem_AD_iff] at hp_ad hq_ad
      have hy3 : 3 ≤ y := by omega
      have h1_mem : (x, y - 1) ∈ AD n := by rw [mem_AD_iff]; omega
      have h1_adj := T'.mate_adj (x, y - 1) h1_mem
      have h1_mem' := T'.mate_mem (x, y - 1) h1_mem
      rw [mem_AD_iff] at h1_mem'; unfold adj at h1_adj
      have h1_eq : T'.mate (x, y - 1) = (x - 1, y - 1) := by
        have hne1 : T'.mate (x, y - 1) ≠ (x, y - 2) := fun heq => by
          have := congrArg T'.mate heq
          rw [T'.mate_invol _ h1_mem, hq'] at this
          exact absurd (congrArg Prod.fst this) (by omega)
        simp only [ne_eq, Prod.ext_iff] at hne1
        ext <;> omega
      have hnot_hole : (x, y - 1) ∉ holeCells n T' :=
        not_mem_holeCells_of_not_sq_AD T' (a := x - 1) (b := y - 1) (by omega)
          (by simp [Prod.ext_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          (fun h => by have := h (by rw [mem_sq_iff]; omega : (x, y) ∈ sq (x - 1) (y - 1)); rw [mem_AD_iff] at this; omega) h1_eq
      have hbs : (x, y - 1) - slide n (x, y - 1) (T'.mate (x, y - 1)) = (x, y) := by
        have hb0 : black n (x, y - 1) = false := by simp [black]; omega
        simp [slide, hb0, h1_eq]
      exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
        ⟨(x, y - 1), Finset.mem_sdiff.mpr ⟨h1_mem, hnot_hole⟩, hbs⟩)
    · have hp_ad := hp'.1; rw [mem_AD_iff] at hp_ad; omega
    · have h1_mem : (x - 1, y) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
      have h1_eq : T'.mate (x - 1, y) = (x - 1, y - 1) := by
        have h3 := congrArg T'.mate hq'
        rw [T'.mate_invol _ hp'.1] at h3; exact h3.symm
      have hnot_hole : (x - 1, y) ∉ holeCells n T' :=
        not_mem_holeCells_of_not_sq_AD T' (a := x - 1) (b := y - 1) (by omega)
          (by simp [Prod.ext_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          (fun h => by have := h (by rw [mem_sq_iff]; omega : (x, y) ∈ sq (x - 1) (y - 1)); rw [mem_AD_iff] at this; omega) h1_eq
      have hbs : (x - 1, y) - slide n (x - 1, y) (T'.mate (x - 1, y)) = (x, y) := by
        have hb0 : black n (x - 1, y) = false := by simp [black]; omega
        simp [slide, hb0, h1_eq]
      exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
        ⟨(x - 1, y), Finset.mem_sdiff.mpr ⟨h1_mem, hnot_hole⟩, hbs⟩)
    · have hp_ad := hp'.1; rw [mem_AD_iff] at hp_ad; omega
  · intro hback
    rw [mem_backSlideSet_iff] at hback
    rcases hback with ⟨p', hp', hslide⟩
    rw [Finset.mem_sdiff] at hp'
    have hb_p' : black n p' = true := by
      have h1 := black_sub_slide n (T'.mate_adj p' hp'.1)
      rw [hslide] at h1
      have h2 : black (n + 1) (x - 1, y) = true := by simp [black]; omega
      rw [← h1, h2]
    rcases backSlide_eq_cases_true (T'.mate_adj p' hp'.1) hb_p' hslide with
      ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
    dsimp only at hp' hq' <;>
    simp only [show x - 1 - 1 = x - 2 by ring, show x - 1 + 1 = x by ring] at hp' hq'
    · have h1_mem : (x, y - 1) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
      have h1_eq : T'.mate (x, y - 1) = (x - 1, y - 1) := by
        have h3 := congrArg T'.mate hq'
        rw [T'.mate_invol _ hp'.1] at h3; exact h3.symm
      have hnot_hole : (x, y - 1) ∉ holeCells n T' :=
        not_mem_holeCells_of_not_sq_AD T' (a := x - 1) (b := y - 1) (by omega)
          (by simp [Prod.ext_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          (fun h => by have := h (by rw [mem_sq_iff]; omega : (x, y) ∈ sq (x - 1) (y - 1)); rw [mem_AD_iff] at this; omega) h1_eq
      have hbs : (x, y - 1) - slide n (x, y - 1) (T'.mate (x, y - 1)) = (x, y) := by
        have hb0 : black n (x, y - 1) = false := by simp [black]; omega
        simp [slide, hb0, h1_eq]
      exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
        ⟨(x, y - 1), Finset.mem_sdiff.mpr ⟨h1_mem, hnot_hole⟩, hbs⟩)
    · have hp_ad := hp'.1; rw [mem_AD_iff] at hp_ad; omega
    · have hp_ad := hp'.1
      have hq_ad : (x - 2, y + 1) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp_ad
      rw [mem_AD_iff] at hp_ad hq_ad
      have hx3 : 3 ≤ x := by omega
      have h1_mem : (x - 1, y) ∈ AD n := by rw [mem_AD_iff]; omega
      have h1_adj := T'.mate_adj (x - 1, y) h1_mem
      have h1_mem' := T'.mate_mem (x - 1, y) h1_mem
      rw [mem_AD_iff] at h1_mem'; unfold adj at h1_adj
      have h1_eq : T'.mate (x - 1, y) = (x - 1, y - 1) := by
        have hne1 : T'.mate (x - 1, y) ≠ (x - 2, y) := fun heq => by
          have := congrArg T'.mate heq
          rw [T'.mate_invol _ h1_mem, hq'] at this
          exact absurd (congrArg Prod.snd this) (by omega)
        simp only [ne_eq, Prod.ext_iff] at hne1
        ext <;> omega
      have hnot_hole : (x - 1, y) ∉ holeCells n T' :=
        not_mem_holeCells_of_not_sq_AD T' (a := x - 1) (b := y - 1) (by omega)
          (by simp [Prod.ext_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          (fun h => by have := h (by rw [mem_sq_iff]; omega : (x, y) ∈ sq (x - 1) (y - 1)); rw [mem_AD_iff] at this; omega) h1_eq
      have hbs : (x - 1, y) - slide n (x - 1, y) (T'.mate (x - 1, y)) = (x, y) := by
        have hb0 : black n (x - 1, y) = false := by simp [black]; omega
        simp [slide, hb0, h1_eq]
      exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
        ⟨(x - 1, y), Finset.mem_sdiff.mpr ⟨h1_mem, hnot_hole⟩, hbs⟩)
    · have hp_ad := hp'.1; rw [mem_AD_iff] at hp_ad; omega
  · intro hback
    rw [mem_backSlideSet_iff] at hback
    rcases hback with ⟨p', hp', hslide⟩
    rw [Finset.mem_sdiff] at hp'
    have hb_p' : black n p' = false := by
      have h1 := black_sub_slide n (T'.mate_adj p' hp'.1)
      rw [hslide] at h1
      have h2 : black (n + 1) (x - 1, y - 1) = false := by simp [black]; omega
      rw [← h1, h2]
    rcases backSlide_eq_cases_false (T'.mate_adj p' hp'.1) hb_p' hslide with
      ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
    dsimp only at hp' hq' <;>
    simp only [show y - 1 - 1 = y - 2 by ring, show y - 1 + 1 = y by ring,
      show x - 1 - 1 = x - 2 by ring, show x - 1 + 1 = x by ring] at hp' hq'
    · have hq_ad : (x, y) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
      rw [mem_AD_iff] at hq_ad; omega
    · have hp_ad := hp'.1
      have hq_ad : (x - 2, y - 2) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp_ad
      rw [mem_AD_iff] at hp_ad hq_ad
      have h1_mem : (x - 1, y - 1) ∈ AD n := by
        rw [mem_AD_iff]
        rcases (by omega : x = 1 ∨ 2 ≤ x) with rfl | hx2 <;>
        rcases (by omega : y = 1 ∨ 2 ≤ y) with rfl | hy2 <;> omega
      have h1_adj := T'.mate_adj (x - 1, y - 1) h1_mem
      have h1_mem' := T'.mate_mem (x - 1, y - 1) h1_mem
      unfold adj at h1_adj
      rcases (by omega : (T'.mate (x - 1, y - 1)).1 = x ∧ (T'.mate (x - 1, y - 1)).2 = y - 1 ∨
          (T'.mate (x - 1, y - 1)).1 = x - 2 ∧ (T'.mate (x - 1, y - 1)).2 = y - 1 ∨
          (T'.mate (x - 1, y - 1)).1 = x - 1 ∧ (T'.mate (x - 1, y - 1)).2 = y ∨
          (T'.mate (x - 1, y - 1)).1 = x - 1 ∧ (T'.mate (x - 1, y - 1)).2 = y - 2) with
        ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · have h1_eq : T'.mate (x - 1, y - 1) = (x, y - 1) := Prod.ext ha1 ha2
        have h1_eq' : T'.mate (x, y - 1) = (x - 1, y - 1) := by
          have h3 := congrArg T'.mate h1_eq
          rw [T'.mate_invol _ h1_mem] at h3; exact h3.symm
        have hnot_hole : (x, y - 1) ∉ holeCells n T' :=
          not_mem_holeCells_of_not_sq_AD T' (a := x - 1) (b := y - 1) (by omega)
            (by simp [Prod.ext_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
            (fun h => by have := h (by rw [mem_sq_iff]; omega : (x, y) ∈ sq (x - 1) (y - 1)); rw [mem_AD_iff] at this; omega) h1_eq'
        have hbs : (x, y - 1) - slide n (x, y - 1) (T'.mate (x, y - 1)) = (x, y) := by
          have hb0 : black n (x, y - 1) = false := by simp [black]; omega
          simp [slide, hb0, h1_eq']
        exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
          ⟨(x, y - 1), Finset.mem_sdiff.mpr ⟨by rw [← h1_eq]; exact h1_mem', hnot_hole⟩, hbs⟩)
      · have h1_eq : T'.mate (x - 1, y - 1) = (x - 2, y - 1) := Prod.ext ha1 ha2
        have hsq : sq (x - 2) (y - 2) ⊆ AD n := sq_subset_AD_of_mem
          (by rw [← hq']; exact T'.mate_mem _ hp'.1)
          (by rw [show x - 2 + 1 = x - 1 by ring]; exact hp'.1)
          (by rw [show y - 2 + 1 = y - 1 by ring, ← h1_eq]; exact h1_mem')
          (by rw [show x - 2 + 1 = x - 1 by ring, show y - 2 + 1 = y - 1 by ring]; exact h1_mem)
        have hq'' : T'.mate (x - 2, y - 2) = (x - 2 + 1, y - 2) := by
          have h3 := congrArg T'.mate hq'
          rw [T'.mate_invol _ hp'.1] at h3
          rw [show x - 2 + 1 = x - 1 by ring]; exact h3.symm
        have h1_eq' : T'.mate (x - 2, y - 2 + 1) = (x - 2 + 1, y - 2 + 1) := by
          have h3 := congrArg T'.mate h1_eq
          rw [T'.mate_invol _ h1_mem] at h3
          rw [show x - 2 + 1 = x - 1 by ring, show y - 2 + 1 = y - 1 by ring]; exact h3.symm
        exact hp'.2 (mem_holeCells_of_parallel T' (a := x - 2) (b := y - 2) (by omega)
          hsq (Or.inl ⟨hq'', h1_eq'⟩)
          (p := (x - 1, y - 2)) (by rw [mem_sq_iff]; omega))
      · have h1_eq : T'.mate (x - 1, y - 1) = (x - 1, y) := Prod.ext ha1 ha2
        have h1_eq' : T'.mate (x - 1, y) = (x - 1, y - 1) := by
          have h3 := congrArg T'.mate h1_eq
          rw [T'.mate_invol _ h1_mem] at h3; exact h3.symm
        have hnot_hole : (x - 1, y) ∉ holeCells n T' :=
          not_mem_holeCells_of_not_sq_AD T' (a := x - 1) (b := y - 1) (by omega)
            (by simp [Prod.ext_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
            (fun h => by have := h (by rw [mem_sq_iff]; omega : (x, y) ∈ sq (x - 1) (y - 1)); rw [mem_AD_iff] at this; omega) h1_eq'
        have hbs : (x - 1, y) - slide n (x - 1, y) (T'.mate (x - 1, y)) = (x, y) := by
          have hb0 : black n (x - 1, y) = false := by simp [black]; omega
          simp [slide, hb0, h1_eq']
        exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
          ⟨(x - 1, y), Finset.mem_sdiff.mpr ⟨by rw [← h1_eq]; exact h1_mem', hnot_hole⟩, hbs⟩)
      · have := congrArg T'.mate (Prod.ext ha1 ha2 : T'.mate (x - 1, y - 1) = (x - 1, y - 2))
        rw [T'.mate_invol _ h1_mem, hq'] at this
        exact absurd (congrArg Prod.fst this) (by omega)
    · have hq_ad : (x, y) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
      rw [mem_AD_iff] at hq_ad; omega
    · have hp_ad := hp'.1
      have hq_ad : (x - 2, y - 2) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp_ad
      rw [mem_AD_iff] at hp_ad hq_ad
      have h1_mem : (x - 1, y - 1) ∈ AD n := by
        rw [mem_AD_iff]
        rcases (by omega : x = 1 ∨ 2 ≤ x) with rfl | hx2 <;>
        rcases (by omega : y = 1 ∨ 2 ≤ y) with rfl | hy2 <;> omega
      have h1_adj := T'.mate_adj (x - 1, y - 1) h1_mem
      have h1_mem' := T'.mate_mem (x - 1, y - 1) h1_mem
      unfold adj at h1_adj
      rcases (by omega : (T'.mate (x - 1, y - 1)).1 = x ∧ (T'.mate (x - 1, y - 1)).2 = y - 1 ∨
          (T'.mate (x - 1, y - 1)).1 = x - 2 ∧ (T'.mate (x - 1, y - 1)).2 = y - 1 ∨
          (T'.mate (x - 1, y - 1)).1 = x - 1 ∧ (T'.mate (x - 1, y - 1)).2 = y ∨
          (T'.mate (x - 1, y - 1)).1 = x - 1 ∧ (T'.mate (x - 1, y - 1)).2 = y - 2) with
        ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · have h1_eq : T'.mate (x - 1, y - 1) = (x, y - 1) := Prod.ext ha1 ha2
        have h1_eq' : T'.mate (x, y - 1) = (x - 1, y - 1) := by
          have h3 := congrArg T'.mate h1_eq
          rw [T'.mate_invol _ h1_mem] at h3; exact h3.symm
        have hnot_hole : (x, y - 1) ∉ holeCells n T' :=
          not_mem_holeCells_of_not_sq_AD T' (a := x - 1) (b := y - 1) (by omega)
            (by simp [Prod.ext_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
            (fun h => by have := h (by rw [mem_sq_iff]; omega : (x, y) ∈ sq (x - 1) (y - 1)); rw [mem_AD_iff] at this; omega) h1_eq'
        have hbs : (x, y - 1) - slide n (x, y - 1) (T'.mate (x, y - 1)) = (x, y) := by
          have hb0 : black n (x, y - 1) = false := by simp [black]; omega
          simp [slide, hb0, h1_eq']
        exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
          ⟨(x, y - 1), Finset.mem_sdiff.mpr ⟨by rw [← h1_eq]; exact h1_mem', hnot_hole⟩, hbs⟩)
      · have := congrArg T'.mate (Prod.ext ha1 ha2 : T'.mate (x - 1, y - 1) = (x - 2, y - 1))
        rw [T'.mate_invol _ h1_mem, hq'] at this
        exact absurd (congrArg Prod.snd this) (by omega)
      · have h1_eq : T'.mate (x - 1, y - 1) = (x - 1, y) := Prod.ext ha1 ha2
        have h1_eq' : T'.mate (x - 1, y) = (x - 1, y - 1) := by
          have h3 := congrArg T'.mate h1_eq
          rw [T'.mate_invol _ h1_mem] at h3; exact h3.symm
        have hnot_hole : (x - 1, y) ∉ holeCells n T' :=
          not_mem_holeCells_of_not_sq_AD T' (a := x - 1) (b := y - 1) (by omega)
            (by simp [Prod.ext_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
            (fun h => by have := h (by rw [mem_sq_iff]; omega : (x, y) ∈ sq (x - 1) (y - 1)); rw [mem_AD_iff] at this; omega) h1_eq'
        have hbs : (x - 1, y) - slide n (x - 1, y) (T'.mate (x - 1, y)) = (x, y) := by
          have hb0 : black n (x - 1, y) = false := by simp [black]; omega
          simp [slide, hb0, h1_eq']
        exact hnot ((mem_backSlideSet_iff T' (x, y)).mpr
          ⟨(x - 1, y), Finset.mem_sdiff.mpr ⟨by rw [← h1_eq]; exact h1_mem', hnot_hole⟩, hbs⟩)
      · have h1_eq : T'.mate (x - 1, y - 1) = (x - 1, y - 2) := Prod.ext ha1 ha2
        have hsq : sq (x - 2) (y - 2) ⊆ AD n := sq_subset_AD_of_mem
          (by rw [← hq']; exact T'.mate_mem _ hp'.1)
          (by rw [show x - 2 + 1 = x - 1 by ring, ← h1_eq]; exact h1_mem')
          (by rw [show y - 2 + 1 = y - 1 by ring]; exact hp'.1)
          (by rw [show x - 2 + 1 = x - 1 by ring, show y - 2 + 1 = y - 1 by ring]; exact h1_mem)
        have hq'' : T'.mate (x - 2, y - 2) = (x - 2, y - 2 + 1) := by
          have h3 := congrArg T'.mate hq'
          rw [T'.mate_invol _ hp'.1] at h3
          rw [show y - 2 + 1 = y - 1 by ring]; exact h3.symm
        have h1_eq' : T'.mate (x - 2 + 1, y - 2) = (x - 2 + 1, y - 2 + 1) := by
          have h3 := congrArg T'.mate h1_eq
          rw [T'.mate_invol _ h1_mem] at h3
          rw [show x - 2 + 1 = x - 1 by ring, show y - 2 + 1 = y - 1 by ring]; exact h3.symm
        exact hp'.2 (mem_holeCells_of_parallel T' (a := x - 2) (b := y - 2) (by omega)
          hsq (Or.inr ⟨hq'', h1_eq'⟩)
          (p := (x - 2, y - 1)) (by rw [mem_sq_iff]; omega))

private lemma exists_colliding_sq_of_true {n : ℕ} (T' : Tiling n)
    {x y : ℤ} (hc : (x, y) ∈ AD (n + 1)) (hnot : (x, y) ∉ backSlideSet T')
    (hpar : (x + y + (n + 1)) % 2 = 1) :
    ∃ a b : ℤ, (a + b + (n + 1)) % 2 = 1 ∧ (x, y) ∈ sq a b ∧ sq a b ⊆ AD (n + 1) \ backSlideSet T' := by
  by_cases hc_in : (x, y) ∈ AD n
  · have hadj := T'.mate_adj (x, y) hc_in
    unfold adj at hadj
    rcases (by omega : (T'.mate (x, y)).1 = x + 1 ∧ (T'.mate (x, y)).2 = y ∨
        (T'.mate (x, y)).1 = x - 1 ∧ (T'.mate (x, y)).2 = y ∨
        (T'.mate (x, y)).1 = x ∧ (T'.mate (x, y)).2 = y + 1 ∨
        (T'.mate (x, y)).1 = x ∧ (T'.mate (x, y)).2 = y - 1) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x - 1, y - 1, by omega, by rw [mem_sq_iff]; omega,
        exists_colliding_sq_true_east T' hc_in hnot (by omega) (Prod.ext h1 h2)⟩
    · have hc' : (1 - x, 1 - y) ∈ AD n := by rw [mem_AD_iff] at hc_in ⊢; omega
      have hnot' : (1 - x, 1 - y) ∉ backSlideSet T'.rot180 := by
        rw [mem_backSlideSet_rot180]; simpa using hnot
      have hm' : T'.rot180.mate (1 - x, 1 - y) = (1 - x + 1, 1 - y) := by
        simp only [Tiling.rot180, show 1 - (1 - x) = x by ring, show 1 - (1 - y) = y by ring]
        ext <;> omega
      have hsub := exists_colliding_sq_true_east T'.rot180 hc' hnot' (by omega) hm'
      refine ⟨x, y, by omega, by rw [mem_sq_iff]; omega, fun ⟨zx, zy⟩ hz => ?_⟩
      have hz' := @hsub (1 - zx, 1 - zy) (by rw [mem_sq_iff] at hz ⊢; omega)
      rw [Finset.mem_sdiff, mem_backSlideSet_rot180] at hz'
      simp only [show 1 - (1 - zx) = zx by ring, show 1 - (1 - zy) = zy by ring] at hz'
      exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩
    · have hc' : (y, x) ∈ AD n := by rw [mem_AD_iff] at hc_in ⊢; omega
      have hnot' : (y, x) ∉ backSlideSet T'.swapXY := by
        rw [mem_backSlideSet_swapXY]; exact hnot
      have hm' : T'.swapXY.mate (y, x) = (y + 1, x) := by
        simp only [Tiling.swapXY]; ext <;> omega
      have hsub := exists_colliding_sq_true_east T'.swapXY hc' hnot' (by omega) hm'
      refine ⟨x - 1, y - 1, by omega, by rw [mem_sq_iff]; omega, fun ⟨zx, zy⟩ hz => ?_⟩
      have hz' := @hsub (zy, zx) (by rw [mem_sq_iff] at hz ⊢; omega)
      rw [Finset.mem_sdiff, mem_backSlideSet_swapXY] at hz'
      exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩
    · have hc' : (1 - y, 1 - x) ∈ AD n := by rw [mem_AD_iff] at hc_in ⊢; omega
      have hnot' : (1 - y, 1 - x) ∉ backSlideSet T'.swapXY.rot180 := by
        rw [mem_backSlideSet_rot180, mem_backSlideSet_swapXY]; simpa using hnot
      have hm' : T'.swapXY.rot180.mate (1 - y, 1 - x) = (1 - y + 1, 1 - x) := by
        simp only [Tiling.rot180, Tiling.swapXY, show 1 - (1 - y) = y by ring,
          show 1 - (1 - x) = x by ring]
        ext <;> omega
      have hsub := exists_colliding_sq_true_east T'.swapXY.rot180 hc' hnot' (by omega) hm'
      refine ⟨x, y, by omega, by rw [mem_sq_iff]; omega, fun ⟨zx, zy⟩ hz => ?_⟩
      have hz' := @hsub (1 - zy, 1 - zx) (by rw [mem_sq_iff] at hz ⊢; omega)
      rw [Finset.mem_sdiff, mem_backSlideSet_rot180, mem_backSlideSet_swapXY] at hz'
      simp only [show 1 - (1 - zy) = zy by ring, show 1 - (1 - zx) = zx by ring] at hz'
      exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩
  · rw [mem_AD_iff] at hc hc_in
    rcases (by omega : (1 ≤ x ∧ 1 ≤ y ∧ x + y = n + 2) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ (1 - x) + (1 - y) = n + 2)) with
      ⟨hx1, hy1, hsum⟩ | ⟨hx0, hy0, hsum⟩
    · exact ⟨x - 1, y - 1, by omega, by rw [mem_sq_iff]; omega,
        exists_colliding_sq_outer_ne T' hx1 hy1 hsum hnot⟩
    · have hnot' : (1 - x, 1 - y) ∉ backSlideSet T'.rot180 := by
        rw [mem_backSlideSet_rot180]; simpa using hnot
      have hsub := exists_colliding_sq_outer_ne T'.rot180 (by omega) (by omega) hsum hnot'
      refine ⟨x, y, by omega, by rw [mem_sq_iff]; omega, fun ⟨zx, zy⟩ hz => ?_⟩
      have hz' := @hsub (1 - zx, 1 - zy) (by rw [mem_sq_iff] at hz ⊢; omega)
      rw [Finset.mem_sdiff, mem_backSlideSet_rot180] at hz'
      simp only [show 1 - (1 - zx) = zx by ring, show 1 - (1 - zy) = zy by ring] at hz'
      exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩

private lemma exists_colliding_sq_of_not_mem_backSlideSet {n : ℕ} (T' : Tiling n)
    {c : ℤ × ℤ} (hc : c ∈ AD (n + 1)) (hnot : c ∉ backSlideSet T') :
    ∃ a b : ℤ, (a + b + (n + 1)) % 2 = 1 ∧ c ∈ sq a b ∧ sq a b ⊆ AD (n + 1) \ backSlideSet T' := by
  rcases c with ⟨x, y⟩
  by_cases hpar : (x + y + (n + 1)) % 2 = 1
  · exact exists_colliding_sq_of_true T' hc hnot hpar
  · have hc' : (1 - x, y) ∈ AD (n + 1) := by rw [mem_AD_iff] at hc ⊢; omega
    have hnot' : (1 - x, y) ∉ backSlideSet T'.flipX := by
      rw [mem_backSlideSet_flipX]; simpa using hnot
    obtain ⟨a, b, hpar', hmem, hsub⟩ :=
      exists_colliding_sq_of_true T'.flipX hc' hnot' (by omega)
    refine ⟨-a, b, by omega, ?_, fun ⟨zx, zy⟩ hz => ?_⟩
    · rw [mem_sq_iff] at hmem ⊢; omega
    · have hz' := @hsub (1 - zx, zy) (by rw [mem_sq_iff] at hz ⊢; omega)
      rw [Finset.mem_sdiff, mem_backSlideSet_flipX] at hz'
      simp only [show 1 - (1 - zx) = zx by ring] at hz'
      exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩

private lemma not_mem_holeCells_of_sq_contrad {n : ℕ} (T' : Tiling n) {p q r : ℤ × ℤ} {a b : ℤ}
    (hpar : (a + b + n) % 2 = 0) (hpq : p ≠ q)
    (hm_p : T'.mate p = q) (hm_r : T'.mate r ∉ sq a b)
    (hp : p ∈ sq a b) (hq : q ∈ sq a b) (hr : r ∈ sq a b) : p ∉ holeCells n T' := by
  intro hcol
  simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
  rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
  dsimp only at hpar'
  have hq0 := mate_mem_sq_of_isParallel hparb hp0
  rw [hm_p] at hq0
  rw [mem_sq_iff] at hp hq hp0 hq0
  have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2)
  have ha' : a' = a := by omega
  have hb' : b' = b := by omega
  subst ha'; subst hb'
  exact hm_r (mate_mem_sq_of_isParallel hparb hr)

set_option maxHeartbeats 1200000 in
private lemma colliding_se_impossible {n : ℕ} (T' : Tiling n) {a b : ℤ}
    (hpar : (a + b + (n + 1)) % 2 = 1)
    (h1 : sq a b ⊆ AD (n + 1) \ backSlideSet T')
    (h2 : sq (a + 1) (b - 1) ⊆ AD (n + 1) \ backSlideSet T') :
    (a, b - 1) ∈ AD (n + 1) \ backSlideSet T' := by
  have ha_ad : (a, b) ∈ AD n := by
    by_contra ha_not
    have h_ab := (Finset.mem_sdiff.mp (@h1 (a, b) (by rw [mem_sq_iff]; omega))).1
    have h_a1b := (Finset.mem_sdiff.mp (@h1 (a + 1, b) (by rw [mem_sq_iff]; omega))).1
    have h_a1b1 := (Finset.mem_sdiff.mp (@h2 (a + 1, b - 1) (by rw [mem_sq_iff]; omega))).1
    have h_a2b1 := (Finset.mem_sdiff.mp (@h2 (a + 2, b - 1) (by rw [mem_sq_iff]; omega))).1
    rw [mem_AD_iff] at ha_not h_ab h_a1b h_a1b1 h_a2b1
    have hq3 : a ≤ -1 ∧ b ≤ 0 ∧ (1 - a) + (1 - b) = n + 2 := by omega
    have hm_mem : (a + 1, b) ∈ AD n := by rw [mem_AD_iff]; omega
    have hm_adj := T'.mate_adj (a + 1, b) hm_mem
    have hm_to := T'.mate_mem (a + 1, b) hm_mem
    rw [mem_AD_iff] at hm_to; unfold adj at hm_adj
    rcases (by omega : (T'.mate (a + 1, b)).1 = a + 1 ∧ (T'.mate (a + 1, b)).2 = b + 1 ∨
        (T'.mate (a + 1, b)).1 = a + 2 ∧ (T'.mate (a + 1, b)).2 = b) with
      ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
    · have hm_eq : T'.mate (a + 1, b) = (a + 1, b + 1) := Prod.ext ha1 ha2
      have hnot_hole : (a + 1, b) ∉ holeCells n T' :=
        not_mem_holeCells_of_not_sq_AD T' (a := a) (b := b) (by omega) (by simp [Prod.ext_iff])
          (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          (fun h => by have hm := h (by rw [mem_sq_iff]; dsimp; omega : (a, b) ∈ sq a b); rw [mem_AD_iff] at hm; exact ha_not hm) hm_eq
      have hbs : (a + 1, b) - slide n (a + 1, b) (T'.mate (a + 1, b)) = (a, b) := by
        have hb0 : black n (a + 1, b) = false := by simp [black]; omega
        simp [slide, hb0, hm_eq]
      exact (Finset.mem_sdiff.mp (@h1 (a, b) (by rw [mem_sq_iff]; omega))).2
        ((mem_backSlideSet_iff T' (a, b)).mpr ⟨(a + 1, b), Finset.mem_sdiff.mpr ⟨hm_mem, hnot_hole⟩, hbs⟩)
    · have hm_eq : T'.mate (a + 1, b) = (a + 2, b) := Prod.ext ha1 ha2
      have hnot_hole : (a + 1, b) ∉ holeCells n T' :=
        not_mem_holeCells_of_not_sq_AD T' (a := a + 1) (b := b - 1) (by omega) (by simp [Prod.ext_iff])
          (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          (fun h => by have hm := h (by rw [mem_sq_iff]; dsimp; omega : (a + 1, b - 1) ∈ sq (a + 1) (b - 1)); rw [mem_AD_iff] at hm; omega)
          hm_eq
      have hbs : (a + 1, b) - slide n (a + 1, b) (T'.mate (a + 1, b)) = (a + 1, b - 1) := by
        have hb0 : black n (a + 1, b) = false := by simp [black]; omega
        simp [slide, hb0, hm_eq]
      exact (Finset.mem_sdiff.mp (@h2 (a + 1, b - 1) (by rw [mem_sq_iff]; omega))).2
        ((mem_backSlideSet_iff T' (a + 1, b - 1)).mpr ⟨(a + 1, b), Finset.mem_sdiff.mpr ⟨hm_mem, hnot_hole⟩, hbs⟩)
  have hb_mem : (a, b - 1) ∈ AD (n + 1) := by
    rw [mem_AD_iff] at ha_ad ⊢; omega
  refine Finset.mem_sdiff.mpr ⟨hb_mem, ?_⟩
  intro hback
  rw [mem_backSlideSet_iff] at hback
  rcases hback with ⟨p', hp', hslide⟩
  rw [Finset.mem_sdiff] at hp'
  have hb_p' : black n p' = true := by
    have h0 := black_sub_slide n (T'.mate_adj p' hp'.1)
    rw [hslide] at h0
    have h2' : black (n + 1) (a, b - 1) = true := by simp [black]; omega
    rw [← h0, h2']
  have hab_not : (a, b) ∉ backSlideSet T' := (Finset.mem_sdiff.mp (h1 (by rw [mem_sq_iff]; omega))).2
  have ha1b_not : (a + 1, b) ∉ backSlideSet T' := (Finset.mem_sdiff.mp (h1 (by rw [mem_sq_iff]; omega))).2
  have hab1_not : (a, b + 1) ∉ backSlideSet T' := (Finset.mem_sdiff.mp (h1 (by rw [mem_sq_iff]; omega))).2
  have ha1b1_not : (a + 1, b + 1) ∉ backSlideSet T' := (Finset.mem_sdiff.mp (h1 (by rw [mem_sq_iff]; omega))).2
  have ha1bm1_not : (a + 1, b - 1) ∉ backSlideSet T' := (Finset.mem_sdiff.mp (h2 (by rw [mem_sq_iff]; omega))).2
  have ha2bm1_not : (a + 2, b - 1) ∉ backSlideSet T' := (Finset.mem_sdiff.mp (h2 (by rw [mem_sq_iff]; omega))).2
  have ha2b_not : (a + 2, b) ∉ backSlideSet T' := (Finset.mem_sdiff.mp (h2 (by rw [mem_sq_iff]; omega))).2
  have ha_adj := T'.mate_adj (a, b) ha_ad
  unfold adj at ha_adj
  rcases (by omega : (T'.mate (a, b)).1 = a + 1 ∧ (T'.mate (a, b)).2 = b ∨
      (T'.mate (a, b)).1 = a - 1 ∧ (T'.mate (a, b)).2 = b ∨
      (T'.mate (a, b)).1 = a ∧ (T'.mate (a, b)).2 = b + 1 ∨
      (T'.mate (a, b)).1 = a ∧ (T'.mate (a, b)).2 = b - 1) with
    ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
  · have hm_ab : T'.mate (a, b) = (a + 1, b) := Prod.ext hm1 hm2
    have ha1b_mem : (a + 1, b) ∈ AD n := by rw [← hm_ab]; exact T'.mate_mem _ ha_ad
    have ha1bm1_ad : (a + 1, b - 1) ∈ AD n := by
      have h_a1bm1 := (Finset.mem_sdiff.mp (@h2 (a + 1, b - 1) (by rw [mem_sq_iff]; omega))).1
      rw [mem_AD_iff] at ha_ad ha1b_mem h_a1bm1 ⊢; omega
    have hm_a1bm1_adj := T'.mate_adj (a + 1, b - 1) ha1bm1_ad
    have hm_a1bm1_to := T'.mate_mem (a + 1, b - 1) ha1bm1_ad
    unfold adj at hm_a1bm1_adj
    rcases (by omega : (T'.mate (a + 1, b - 1)).1 = a + 2 ∧ (T'.mate (a + 1, b - 1)).2 = b - 1 ∨
        (T'.mate (a + 1, b - 1)).1 = a ∧ (T'.mate (a + 1, b - 1)).2 = b - 1 ∨
        (T'.mate (a + 1, b - 1)).1 = a + 1 ∧ (T'.mate (a + 1, b - 1)).2 = b ∨
        (T'.mate (a + 1, b - 1)).1 = a + 1 ∧ (T'.mate (a + 1, b - 1)).2 = b - 2) with
      ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · have hm_a1bm1 : T'.mate (a + 1, b - 1) = (a + 2, b - 1) := Prod.ext hb1 hb2
      rcases backSlide_eq_cases_true (T'.mate_adj p' hp'.1) hb_p' hslide with
        ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
      dsimp only at hp' hq' <;>
      simp only [show b - 1 - 1 = b - 2 by ring, show b - 1 + 1 = b by ring] at hp' hq'
      · have hq'_mem : (a + 1, b - 2) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
        have hm_rev : T'.mate (a + 1, b - 2) = (a, b - 2) := by
          have h3 := congrArg T'.mate hq'; rw [T'.mate_invol _ hp'.1] at h3; exact h3.symm
        have hnot_hole : (a + 1, b - 2) ∉ holeCells n T' :=
          not_mem_holeCells_of_sq_contrad T' (a := a) (b := b - 2) (by omega)
            (by simp [Prod.ext_iff]) hm_rev (by rw [hm_a1bm1, mem_sq_iff]; dsimp; omega)
            (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
        have hbs : (a + 1, b - 2) - slide n (a + 1, b - 2) (T'.mate (a + 1, b - 2)) = (a + 1, b - 1) := by
          have hb0 : black n (a + 1, b - 2) = false := by simp [black]; omega
          simp [slide, hb0, hm_rev]; ring
        exact ha1bm1_not ((mem_backSlideSet_iff T' (a + 1, b - 1)).mpr
          ⟨(a + 1, b - 2), Finset.mem_sdiff.mpr ⟨hq'_mem, hnot_hole⟩, hbs⟩)
      · have := congrArg Prod.fst (hm_ab.symm.trans hq'); dsimp only at this; omega
      · have hq'_mem : (a - 1, b) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
        have hm_rev : T'.mate (a - 1, b) = (a - 1, b - 1) := by
          have h3 := congrArg T'.mate hq'; rw [T'.mate_invol _ hp'.1] at h3; exact h3.symm
        have hnot_hole : (a - 1, b) ∉ holeCells n T' :=
          not_mem_holeCells_of_sq_contrad T' (a := a - 1) (b := b - 1) (by omega)
            (by simp [Prod.ext_iff]; omega) hm_rev (by rw [hm_ab, mem_sq_iff]; omega)
            (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
        have hbs : (a - 1, b) - slide n (a - 1, b) (T'.mate (a - 1, b)) = (a, b) := by
          have hb0 : black n (a - 1, b) = false := by simp [black]; omega
          simp [slide, hb0, hm_rev]
        exact hab_not ((mem_backSlideSet_iff T' (a, b)).mpr ⟨(a - 1, b), Finset.mem_sdiff.mpr ⟨hq'_mem, hnot_hole⟩, hbs⟩)
      · have := congrArg Prod.fst (hm_a1bm1.symm.trans hq'); dsimp only at this; omega
    · have hm_a1bm1 : T'.mate (a + 1, b - 1) = (a, b - 1) := Prod.ext hb1 hb2
      rcases backSlide_eq_cases_true (T'.mate_adj p' hp'.1) hb_p' hslide with
        ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
      dsimp only at hp' hq' <;>
      simp only [show b - 1 - 1 = b - 2 by ring, show b - 1 + 1 = b by ring] at hp' hq'
      · have ha1bm1_ad : (a + 1, b - 1) ∈ AD n := by
          have h_a1bm1 := (Finset.mem_sdiff.mp (@h2 (a + 1, b - 1) (by rw [mem_sq_iff]; omega))).1
          have h_a2bm1 := (Finset.mem_sdiff.mp (@h2 (a + 2, b - 1) (by rw [mem_sq_iff]; omega))).1
          rw [mem_AD_iff] at ha_ad h_a1bm1 h_a2bm1 ⊢; omega
        have hq'_mem : (a + 1, b - 2) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
        have hsq : sq a (b - 2) ⊆ AD n := sq_subset_AD_of_mem
          hp'.1 hq'_mem
          (by rw [show b - 2 + 1 = b - 1 by ring, ← hm_a1bm1]; exact T'.mate_mem _ ha1bm1_ad)
          (by rw [show b - 2 + 1 = b - 1 by ring]; exact ha1bm1_ad)
        have hm_a1bm1' : T'.mate (a, b - 2 + 1) = (a + 1, b - 2 + 1) := by
          have h3 := congrArg T'.mate hm_a1bm1; rw [T'.mate_invol _ ha1bm1_ad] at h3
          rw [show b - 2 + 1 = b - 1 by ring]; exact h3.symm
        exact hp'.2 (mem_holeCells_of_parallel T' (a := a) (b := b - 2) (by omega) hsq
          (Or.inl ⟨hq', hm_a1bm1'⟩) (p := (a, b - 2)) (by rw [mem_sq_iff]; omega))
      · have := congrArg Prod.fst (hm_ab.symm.trans hq'); dsimp only at this; omega
      · have hq'_mem : (a - 1, b) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
        have hm_rev : T'.mate (a - 1, b) = (a - 1, b - 1) := by
          have h3 := congrArg T'.mate hq'; rw [T'.mate_invol _ hp'.1] at h3; exact h3.symm
        have hnot_hole : (a - 1, b) ∉ holeCells n T' :=
          not_mem_holeCells_of_sq_contrad T' (a := a - 1) (b := b - 1) (by omega)
            (by simp [Prod.ext_iff]; omega) hm_rev (by rw [hm_ab, mem_sq_iff]; omega)
            (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
        have hbs : (a - 1, b) - slide n (a - 1, b) (T'.mate (a - 1, b)) = (a, b) := by
          have hb0 : black n (a - 1, b) = false := by simp [black]; omega
          simp [slide, hb0, hm_rev]
        exact hab_not ((mem_backSlideSet_iff T' (a, b)).mpr ⟨(a - 1, b), Finset.mem_sdiff.mpr ⟨hq'_mem, hnot_hole⟩, hbs⟩)
      · have := congrArg Prod.fst (hm_a1bm1.symm.trans hq'); dsimp only at this; omega
    · have := congrArg T'.mate (Prod.ext hb1 hb2 : T'.mate (a + 1, b - 1) = (a + 1, b))
      have h3 := congrArg T'.mate hm_ab
      rw [T'.mate_invol _ ha_ad] at h3
      rw [T'.mate_invol _ ha1bm1_ad, ← h3] at this
      exact absurd (congrArg Prod.snd this) (by omega)
    · have hm_a1bm1 : T'.mate (a + 1, b - 1) = (a + 1, b - 2) := Prod.ext hb1 hb2
      have habm1_ad : (a, b - 1) ∈ AD n := by
        have h_to := T'.mate_mem _ ha1bm1_ad
        rw [hm_a1bm1] at h_to
        rw [mem_AD_iff] at ha_ad h_to ⊢; omega
      have habm1_adj := T'.mate_adj (a, b - 1) habm1_ad
      have habm1_to := T'.mate_mem (a, b - 1) habm1_ad
      unfold adj at habm1_adj
      rcases (by omega : (T'.mate (a, b - 1)).1 = a + 1 ∧ (T'.mate (a, b - 1)).2 = b - 1 ∨
          (T'.mate (a, b - 1)).1 = a - 1 ∧ (T'.mate (a, b - 1)).2 = b - 1 ∨
          (T'.mate (a, b - 1)).1 = a ∧ (T'.mate (a, b - 1)).2 = b ∨
          (T'.mate (a, b - 1)).1 = a ∧ (T'.mate (a, b - 1)).2 = b - 2) with
        ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · have := congrArg T'.mate (Prod.ext hc1 hc2 : T'.mate (a, b - 1) = (a + 1, b - 1))
        rw [T'.mate_invol _ habm1_ad, hm_a1bm1] at this
        exact absurd (congrArg Prod.fst this) (by omega)
      · have hm_abm1 : T'.mate (a, b - 1) = (a - 1, b - 1) := Prod.ext hc1 hc2
        have hnot_hole : (a, b - 1) ∉ holeCells n T' :=
          not_mem_holeCells_of_sq_contrad T' (a := a - 1) (b := b - 1) (by omega)
            (by simp [Prod.ext_iff]; omega) hm_abm1 (by rw [hm_ab, mem_sq_iff]; omega)
            (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
        have hbs : (a, b - 1) - slide n (a, b - 1) (T'.mate (a, b - 1)) = (a, b) := by
          have hb0 : black n (a, b - 1) = false := by simp [black]; omega
          simp [slide, hb0, hm_abm1]
        exact hab_not ((mem_backSlideSet_iff T' (a, b)).mpr ⟨(a, b - 1), Finset.mem_sdiff.mpr ⟨habm1_ad, hnot_hole⟩, hbs⟩)
      · have := congrArg T'.mate (Prod.ext hc1 hc2 : T'.mate (a, b - 1) = (a, b))
        rw [T'.mate_invol _ habm1_ad, hm_ab] at this
        exact absurd (congrArg Prod.fst this) (by omega)
      · have hm_abm1 : T'.mate (a, b - 1) = (a, b - 2) := Prod.ext hc1 hc2
        have hsq : sq a (b - 2) ⊆ AD n := sq_subset_AD_of_mem (by rw [hm_abm1] at habm1_to; exact habm1_to)
          (by rw [← hm_a1bm1]; exact T'.mate_mem _ ha1bm1_ad)
          (by rw [show b - 2 + 1 = b - 1 by ring]; exact habm1_ad)
          (by rw [show b - 2 + 1 = b - 1 by ring]; exact ha1bm1_ad)
        have hm1' : T'.mate (a, b - 2) = (a, b - 2 + 1) := by
          have h3 := congrArg T'.mate hm_abm1; rw [T'.mate_invol _ habm1_ad] at h3
          rw [show b - 2 + 1 = b - 1 by ring]; exact h3.symm
        have hm2' : T'.mate (a + 1, b - 2) = (a + 1, b - 2 + 1) := by
          have h3 := congrArg T'.mate hm_a1bm1; rw [T'.mate_invol _ ha1bm1_ad] at h3
          rw [show b - 2 + 1 = b - 1 by ring]; exact h3.symm
        have hhole_a1bm1 : (a + 1, b - 1) ∈ holeCells n T' :=
          mem_holeCells_of_parallel T' (a := a) (b := b - 2) (by omega) hsq (Or.inr ⟨hm1', hm2'⟩)
            (p := (a + 1, b - 1)) (by rw [mem_sq_iff]; omega)
        rcases backSlide_eq_cases_true (T'.mate_adj p' hp'.1) hb_p' hslide with
          ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
        dsimp only at hp' hq' <;>
        simp only [show b - 1 - 1 = b - 2 by ring, show b - 1 + 1 = b by ring] at hp' hq'
        · exact absurd (congrArg Prod.fst (hm1'.symm.trans hq')) (by omega)
        · exact absurd (congrArg Prod.fst (hm_ab.symm.trans hq')) (by omega)
        · have hq'_mem : (a - 1, b) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
          have hm_rev : T'.mate (a - 1, b) = (a - 1, b - 1) := by
            have h3 := congrArg T'.mate hq'; rw [T'.mate_invol _ hp'.1] at h3; exact h3.symm
          have hnot_hole : (a - 1, b) ∉ holeCells n T' :=
            not_mem_holeCells_of_sq_contrad T' (a := a - 1) (b := b - 1) (by omega)
              (by simp [Prod.ext_iff]; omega) hm_rev (by rw [hm_ab, mem_sq_iff]; dsimp; omega)
              (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          have hbs : (a - 1, b) - slide n (a - 1, b) (T'.mate (a - 1, b)) = (a, b) := by
            have hb0 : black n (a - 1, b) = false := by simp [black]; omega
            simp [slide, hb0, hm_rev]
          exact hab_not ((mem_backSlideSet_iff T' (a, b)).mpr ⟨(a - 1, b), Finset.mem_sdiff.mpr ⟨hq'_mem, hnot_hole⟩, hbs⟩)
        · exact hp'.2 hhole_a1bm1
  · have hm_ab : T'.mate (a, b) = (a - 1, b) := Prod.ext hm1 hm2
    have ha1b_mem : (a + 1, b) ∈ AD n := by
      have h_a1b := (Finset.mem_sdiff.mp (@h1 (a + 1, b) (by rw [mem_sq_iff]; omega))).1
      have h_a2bm1 := (Finset.mem_sdiff.mp (@h2 (a + 2, b - 1) (by rw [mem_sq_iff]; omega))).1
      rw [mem_AD_iff] at ha_ad h_a1b h_a2bm1 ⊢; omega
    have hm_a1b_adj := T'.mate_adj (a + 1, b) ha1b_mem
    unfold adj at hm_a1b_adj
    rcases (by omega : (T'.mate (a + 1, b)).1 = a + 2 ∧ (T'.mate (a + 1, b)).2 = b ∨
        (T'.mate (a + 1, b)).1 = a ∧ (T'.mate (a + 1, b)).2 = b ∨
        (T'.mate (a + 1, b)).1 = a + 1 ∧ (T'.mate (a + 1, b)).2 = b + 1 ∨
        (T'.mate (a + 1, b)).1 = a + 1 ∧ (T'.mate (a + 1, b)).2 = b - 1) with
      ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · have hm_a1b : T'.mate (a + 1, b) = (a + 2, b) := Prod.ext hb1 hb2
      by_cases hpar_a1bm1 : isParallelBlock n T' (a + 1) (b - 1) = true
      · have hm_a1bm1 : T'.mate (a + 1, b - 1) = (a + 2, b - 1) := by
          have := mate_mem_sq_of_isParallel hpar_a1bm1 (p := (a + 1, b - 1)) (by rw [mem_sq_iff]; omega)
          simp only [isParallelBlock, decide_eq_true_eq] at hpar_a1bm1
          rcases hpar_a1bm1.2 with ⟨h', _⟩ | ⟨h', _⟩
          · rw [show a + 1 + 1 = a + 2 by ring] at h'; exact h'
          · have h'' := congrArg T'.mate h'
            rw [show b - 1 + 1 = b by ring] at h''
            rw [T'.mate_invol _ (hpar_a1bm1.1 (by rw [mem_sq_iff]; omega)), hm_a1b] at h''
            exact absurd (congrArg Prod.fst h'') (by omega)
        rcases backSlide_eq_cases_true (T'.mate_adj p' hp'.1) hb_p' hslide with
          ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
        dsimp only at hp' hq' <;>
        simp only [show b - 1 - 1 = b - 2 by ring, show b - 1 + 1 = b by ring] at hp' hq'
        · have hq'_mem : (a + 1, b - 2) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
          have hm_rev : T'.mate (a + 1, b - 2) = (a, b - 2) := by
            have h3 := congrArg T'.mate hq'; rw [T'.mate_invol _ hp'.1] at h3; exact h3.symm
          have hnot_hole : (a + 1, b - 2) ∉ holeCells n T' :=
            not_mem_holeCells_of_sq_contrad T' (a := a) (b := b - 2) (by omega)
              (by simp [Prod.ext_iff]) hm_rev (by rw [hm_a1bm1, mem_sq_iff]; omega)
              (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          have hbs : (a + 1, b - 2) - slide n (a + 1, b - 2) (T'.mate (a + 1, b - 2)) = (a + 1, b - 1) := by
            have hb0 : black n (a + 1, b - 2) = false := by simp [black]; omega
            simp [slide, hb0, hm_rev]; ring
          exact ha1bm1_not ((mem_backSlideSet_iff T' (a + 1, b - 1)).mpr
            ⟨(a + 1, b - 2), Finset.mem_sdiff.mpr ⟨hq'_mem, hnot_hole⟩, hbs⟩)
        · have habm1_ad : (a, b - 1) ∈ AD n := by
            have h0_mem : (a + 1, b - 1) ∈ sq (a + 1) (b - 1) := by rw [mem_sq_iff]; omega
            simp only [isParallelBlock, decide_eq_true_eq] at hpar_a1bm1
            have ha1bm1_ad := hpar_a1bm1.1 h0_mem
            rw [mem_AD_iff] at ha_ad ha1bm1_ad ⊢; omega
          have habm1_adj := T'.mate_adj (a, b - 1) habm1_ad
          unfold adj at habm1_adj
          rcases (by omega : (T'.mate (a, b - 1)).1 = a + 1 ∧ (T'.mate (a, b - 1)).2 = b - 1 ∨
              (T'.mate (a, b - 1)).1 = a - 1 ∧ (T'.mate (a, b - 1)).2 = b - 1 ∨
              (T'.mate (a, b - 1)).1 = a ∧ (T'.mate (a, b - 1)).2 = b ∨
              (T'.mate (a, b - 1)).1 = a ∧ (T'.mate (a, b - 1)).2 = b - 2) with
            ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
          · have := congrArg T'.mate (Prod.ext hc1 hc2 : T'.mate (a, b - 1) = (a + 1, b - 1))
            rw [T'.mate_invol _ habm1_ad, hm_a1bm1] at this
            exact absurd (congrArg Prod.fst this) (by omega)
          · have hm_abm1 : T'.mate (a, b - 1) = (a - 1, b - 1) := Prod.ext hc1 hc2
            have hsq : sq (a - 1) (b - 1) ⊆ AD n := sq_subset_AD_of_mem
              (by rw [← hm_abm1]; exact T'.mate_mem _ habm1_ad)
              (by rw [show a - 1 + 1 = a by ring]; exact habm1_ad)
              (by rw [show b - 1 + 1 = b by ring, ← hm_ab]; exact T'.mate_mem _ ha_ad)
              (by rw [show a - 1 + 1 = a by ring, show b - 1 + 1 = b by ring]; exact ha_ad)
            have hm1' : T'.mate (a - 1, b - 1) = (a - 1 + 1, b - 1) := by
              have h3 := congrArg T'.mate hm_abm1; rw [T'.mate_invol _ habm1_ad] at h3
              rw [show a - 1 + 1 = a by ring]; exact h3.symm
            have hm2' : T'.mate (a - 1, b - 1 + 1) = (a - 1 + 1, b - 1 + 1) := by
              have h3 := congrArg T'.mate hm_ab; rw [T'.mate_invol _ ha_ad] at h3
              rw [show a - 1 + 1 = a by ring, show b - 1 + 1 = b by ring]; exact h3.symm
            exact hp'.2 (mem_holeCells_of_parallel T' (a := a - 1) (b := b - 1) (by omega) hsq
              (Or.inl ⟨hm1', hm2'⟩) (p := (a, b)) (by rw [mem_sq_iff]; omega))
          · have := congrArg T'.mate (Prod.ext hc1 hc2 : T'.mate (a, b - 1) = (a, b))
            rw [T'.mate_invol _ habm1_ad, hm_ab] at this
            exact absurd (congrArg Prod.fst this) (by omega)
          · have hm_abm1 : T'.mate (a, b - 1) = (a, b - 2) := Prod.ext hc1 hc2
            have hnot_hole : (a, b - 1) ∉ holeCells n T' :=
              not_mem_holeCells_of_sq_contrad T' (a := a) (b := b - 2) (by omega)
                (by simp [Prod.ext_iff]) hm_abm1 (by rw [hm_a1bm1, mem_sq_iff]; omega)
                (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
            have hbs : (a, b - 1) - slide n (a, b - 1) (T'.mate (a, b - 1)) = (a + 1, b - 1) := by
              have hb0 : black n (a, b - 1) = false := by simp [black]; omega
              simp [slide, hb0, hm_abm1]
            exact ha1bm1_not ((mem_backSlideSet_iff T' (a + 1, b - 1)).mpr
              ⟨(a, b - 1), Finset.mem_sdiff.mpr ⟨habm1_ad, hnot_hole⟩, hbs⟩)
        · have h3 := congrArg T'.mate hm_ab
          rw [T'.mate_invol _ ha_ad, ← hq', T'.mate_invol _ hp'.1] at h3
          exact absurd (congrArg Prod.fst h3) (by omega)
        · exact absurd (congrArg Prod.fst (hm_a1bm1.symm.trans hq')) (by omega)
      · have hnot_hole : (a + 1, b) ∉ holeCells n T' := by
          intro hcol
          simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
          rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
          have hq0 := mate_mem_sq_of_isParallel hparb hp0
          rw [hm_a1b] at hq0; rw [mem_sq_iff] at hp0 hq0
          have ha' : a' = a + 1 := by omega
          have hb' : b' = b - 1 := by omega
          subst ha'; subst hb'
          exact hpar_a1bm1 hparb
        have hbs : (a + 1, b) - slide n (a + 1, b) (T'.mate (a + 1, b)) = (a + 1, b - 1) := by
          have hb0 : black n (a + 1, b) = false := by simp [black]; omega
          simp [slide, hb0, hm_a1b]
        exact ha1bm1_not ((mem_backSlideSet_iff T' (a + 1, b - 1)).mpr
          ⟨(a + 1, b), Finset.mem_sdiff.mpr ⟨ha1b_mem, hnot_hole⟩, hbs⟩)
    · have := congrArg T'.mate (Prod.ext hb1 hb2 : T'.mate (a + 1, b) = (a, b))
      rw [T'.mate_invol _ ha1b_mem, hm_ab] at this
      exact absurd (congrArg Prod.fst this) (by omega)
    · have hm_a1b : T'.mate (a + 1, b) = (a + 1, b + 1) := Prod.ext hb1 hb2
      have hnot_hole : (a + 1, b) ∉ holeCells n T' :=
        not_mem_holeCells_of_sq_contrad T' (a := a) (b := b) (by omega)
          (by simp [Prod.ext_iff]) hm_a1b (by rw [hm_ab, mem_sq_iff]; omega)
            (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
      have hbs : (a + 1, b) - slide n (a + 1, b) (T'.mate (a + 1, b)) = (a, b) := by
        have hb0 : black n (a + 1, b) = false := by simp [black]; omega
        simp [slide, hb0, hm_a1b]
      exact hab_not ((mem_backSlideSet_iff T' (a, b)).mpr
        ⟨(a + 1, b), Finset.mem_sdiff.mpr ⟨ha1b_mem, hnot_hole⟩, hbs⟩)
    · have hm_a1b : T'.mate (a + 1, b) = (a + 1, b - 1) := Prod.ext hb1 hb2
      have ha1bm1_ad : (a + 1, b - 1) ∈ AD n := by rw [← hm_a1b]; exact T'.mate_mem _ ha1b_mem
      by_cases hpar_a1bm1 : isParallelBlock n T' (a + 1) (b - 1) = true
      · have hm_a1bm1_eq : T'.mate (a + 1, b - 1) = (a + 1, b) := by
          simp only [isParallelBlock, decide_eq_true_eq] at hpar_a1bm1
          have h0_mem : (a + 1, b - 1) ∈ sq (a + 1) (b - 1) := by rw [mem_sq_iff]; omega
          rcases hpar_a1bm1.2 with ⟨_, h'⟩ | ⟨h', _⟩
          · have h'' := h'
            rw [show b - 1 + 1 = b by ring, hm_a1b] at h''
            exact absurd (congrArg Prod.fst h'') (by omega)
          · rw [show b - 1 + 1 = b by ring] at h'
            exact h'
        rcases backSlide_eq_cases_true (T'.mate_adj p' hp'.1) hb_p' hslide with
          ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
        dsimp only at hp' hq' <;>
        simp only [show b - 1 - 1 = b - 2 by ring, show b - 1 + 1 = b by ring] at hp' hq'
        · have hq'_mem : (a + 1, b - 2) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
          have hm_rev : T'.mate (a + 1, b - 2) = (a, b - 2) := by
            have h3 := congrArg T'.mate hq'; rw [T'.mate_invol _ hp'.1] at h3; exact h3.symm
          have hnot_hole : (a + 1, b - 2) ∉ holeCells n T' :=
            not_mem_holeCells_of_sq_contrad T' (a := a) (b := b - 2) (by omega)
              (by simp [Prod.ext_iff]) hm_rev (by rw [hm_a1bm1_eq, mem_sq_iff]; omega)
              (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          have hbs : (a + 1, b - 2) - slide n (a + 1, b - 2) (T'.mate (a + 1, b - 2)) = (a + 1, b - 1) := by
            have hb0 : black n (a + 1, b - 2) = false := by simp [black]; omega
            simp [slide, hb0, hm_rev]; ring
          exact ha1bm1_not ((mem_backSlideSet_iff T' (a + 1, b - 1)).mpr
            ⟨(a + 1, b - 2), Finset.mem_sdiff.mpr ⟨hq'_mem, hnot_hole⟩, hbs⟩)
        · have habm1_ad : (a, b - 1) ∈ AD n := by
            have h0_mem : (a + 1, b - 1) ∈ sq (a + 1) (b - 1) := by rw [mem_sq_iff]; omega
            simp only [isParallelBlock, decide_eq_true_eq] at hpar_a1bm1
            have ha1bm1_ad := hpar_a1bm1.1 h0_mem
            rw [mem_AD_iff] at ha_ad ha1bm1_ad ⊢; omega
          have habm1_adj := T'.mate_adj (a, b - 1) habm1_ad
          unfold adj at habm1_adj
          rcases (by omega : (T'.mate (a, b - 1)).1 = a + 1 ∧ (T'.mate (a, b - 1)).2 = b - 1 ∨
              (T'.mate (a, b - 1)).1 = a - 1 ∧ (T'.mate (a, b - 1)).2 = b - 1 ∨
              (T'.mate (a, b - 1)).1 = a ∧ (T'.mate (a, b - 1)).2 = b ∨
              (T'.mate (a, b - 1)).1 = a ∧ (T'.mate (a, b - 1)).2 = b - 2) with
            ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
          · have := congrArg T'.mate (Prod.ext hc1 hc2 : T'.mate (a, b - 1) = (a + 1, b - 1))
            rw [T'.mate_invol _ habm1_ad, hm_a1bm1_eq] at this
            exact absurd (congrArg Prod.snd this) (by omega)
          · have hm_abm1 : T'.mate (a, b - 1) = (a - 1, b - 1) := Prod.ext hc1 hc2
            have hsq : sq (a - 1) (b - 1) ⊆ AD n := sq_subset_AD_of_mem
              (by rw [← hm_abm1]; exact T'.mate_mem _ habm1_ad)
              (by rw [show a - 1 + 1 = a by ring]; exact habm1_ad)
              (by rw [show b - 1 + 1 = b by ring, ← hm_ab]; exact T'.mate_mem _ ha_ad)
              (by rw [show a - 1 + 1 = a by ring, show b - 1 + 1 = b by ring]; exact ha_ad)
            have hm1' : T'.mate (a - 1, b - 1) = (a - 1 + 1, b - 1) := by
              have h3 := congrArg T'.mate hm_abm1; rw [T'.mate_invol _ habm1_ad] at h3
              rw [show a - 1 + 1 = a by ring]; exact h3.symm
            have hm2' : T'.mate (a - 1, b - 1 + 1) = (a - 1 + 1, b - 1 + 1) := by
              have h3 := congrArg T'.mate hm_ab; rw [T'.mate_invol _ ha_ad] at h3
              rw [show a - 1 + 1 = a by ring, show b - 1 + 1 = b by ring]; exact h3.symm
            exact hp'.2 (mem_holeCells_of_parallel T' (a := a - 1) (b := b - 1) (by omega) hsq
              (Or.inl ⟨hm1', hm2'⟩) (p := (a, b)) (by rw [mem_sq_iff]; omega))
          · have := congrArg T'.mate (Prod.ext hc1 hc2 : T'.mate (a, b - 1) = (a, b))
            rw [T'.mate_invol _ habm1_ad, hm_ab] at this
            exact absurd (congrArg Prod.fst this) (by omega)
          · have hm_abm1 : T'.mate (a, b - 1) = (a, b - 2) := Prod.ext hc1 hc2
            have hm_a1bm1' : T'.mate (a + 1, b - 1) = (a + 1, b) := by
              have h3 := congrArg T'.mate hm_a1b; rw [T'.mate_invol _ ha1b_mem] at h3; exact h3.symm
            have hnot_hole : (a, b - 1) ∉ holeCells n T' :=
              not_mem_holeCells_of_sq_contrad T' (a := a) (b := b - 2) (by omega)
                (by simp [Prod.ext_iff]) hm_abm1 (by rw [hm_a1bm1', mem_sq_iff]; omega)
                (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
            have hbs : (a, b - 1) - slide n (a, b - 1) (T'.mate (a, b - 1)) = (a + 1, b - 1) := by
              have hb0 : black n (a, b - 1) = false := by simp [black]; omega
              simp [slide, hb0, hm_abm1]
            exact ha1bm1_not ((mem_backSlideSet_iff T' (a + 1, b - 1)).mpr
              ⟨(a, b - 1), Finset.mem_sdiff.mpr ⟨habm1_ad, hnot_hole⟩, hbs⟩)
        · have h3 := congrArg T'.mate hm_ab
          rw [T'.mate_invol _ ha_ad, ← hq', T'.mate_invol _ hp'.1] at h3
          exact absurd (congrArg Prod.fst h3) (by omega)
        · exact absurd (congrArg Prod.snd (hm_a1bm1_eq.symm.trans hq')) (by omega)
      · have hnot_hole : (a + 1, b) ∉ holeCells n T' := by
          intro hcol
          simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
          rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
          have hq0 := mate_mem_sq_of_isParallel hparb hp0
          rw [hm_a1b] at hq0; rw [mem_sq_iff] at hp0 hq0
          have ha' : a' = a + 1 := by omega
          have hb' : b' = b - 1 := by omega
          subst ha'; subst hb'
          exact hpar_a1bm1 hparb
        have hbs : (a + 1, b) - slide n (a + 1, b) (T'.mate (a + 1, b)) = (a + 2, b) := by
          have hb0 : black n (a + 1, b) = false := by simp [black]; omega
          simp [slide, hb0, hm_a1b]; ring
        exact ha2b_not ((mem_backSlideSet_iff T' (a + 2, b)).mpr
          ⟨(a + 1, b), Finset.mem_sdiff.mpr ⟨ha1b_mem, hnot_hole⟩, hbs⟩)
  · have hm_ab : T'.mate (a, b) = (a, b + 1) := Prod.ext hm1 hm2
    have hab1_mem : (a, b + 1) ∈ AD n := by rw [← hm_ab]; exact T'.mate_mem _ ha_ad
    have ha1b_mem : (a + 1, b) ∈ AD n := by
      have h_a1b := (Finset.mem_sdiff.mp (@h1 (a + 1, b) (by rw [mem_sq_iff]; omega))).1
      have h_a2bm1 := (Finset.mem_sdiff.mp (@h2 (a + 2, b - 1) (by rw [mem_sq_iff]; omega))).1
      rw [mem_AD_iff] at ha_ad h_a1b h_a2bm1 ⊢; omega
    have hm_a1b_adj := T'.mate_adj (a + 1, b) ha1b_mem
    unfold adj at hm_a1b_adj
    rcases (by omega : (T'.mate (a + 1, b)).1 = a + 2 ∧ (T'.mate (a + 1, b)).2 = b ∨
        (T'.mate (a + 1, b)).1 = a ∧ (T'.mate (a + 1, b)).2 = b ∨
        (T'.mate (a + 1, b)).1 = a + 1 ∧ (T'.mate (a + 1, b)).2 = b + 1 ∨
        (T'.mate (a + 1, b)).1 = a + 1 ∧ (T'.mate (a + 1, b)).2 = b - 1) with
      ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · have hm_a1b : T'.mate (a + 1, b) = (a + 2, b) := Prod.ext hb1 hb2
      by_cases hpar_a1bm1 : isParallelBlock n T' (a + 1) (b - 1) = true
      · simp only [isParallelBlock, decide_eq_true_eq] at hpar_a1bm1
        have hm_a1bm1 : T'.mate (a + 1, b - 1) = (a + 2, b - 1) := by
          rcases hpar_a1bm1.2 with ⟨h', _⟩ | ⟨h', _⟩
          · rw [show a + 1 + 1 = a + 2 by ring] at h'; exact h'
          · have h'' := congrArg T'.mate h'
            rw [show b - 1 + 1 = b by ring] at h''
            rw [T'.mate_invol _ (hpar_a1bm1.1 (by rw [mem_sq_iff]; omega)), hm_a1b] at h''
            exact absurd (congrArg Prod.fst h'') (by omega)
        have habm1_ad : (a, b - 1) ∈ AD n := by
          have h0_mem : (a + 1, b - 1) ∈ sq (a + 1) (b - 1) := by rw [mem_sq_iff]; omega
          have h_to := hpar_a1bm1.1 h0_mem
          rw [mem_AD_iff] at ha_ad h_to ⊢; omega
        have habm1_adj := T'.mate_adj (a, b - 1) habm1_ad
        unfold adj at habm1_adj
        rcases (by omega : (T'.mate (a, b - 1)).1 = a + 1 ∧ (T'.mate (a, b - 1)).2 = b - 1 ∨
            (T'.mate (a, b - 1)).1 = a - 1 ∧ (T'.mate (a, b - 1)).2 = b - 1 ∨
            (T'.mate (a, b - 1)).1 = a ∧ (T'.mate (a, b - 1)).2 = b ∨
            (T'.mate (a, b - 1)).1 = a ∧ (T'.mate (a, b - 1)).2 = b - 2) with
          ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
        · have := congrArg T'.mate (Prod.ext hc1 hc2 : T'.mate (a, b - 1) = (a + 1, b - 1))
          rw [T'.mate_invol _ habm1_ad, hm_a1bm1] at this
          exact absurd (congrArg Prod.fst this) (by omega)
        · have hm_abm1 : T'.mate (a, b - 1) = (a - 1, b - 1) := Prod.ext hc1 hc2
          have hnot_hole : (a, b - 1) ∉ holeCells n T' :=
            not_mem_holeCells_of_sq_contrad T' (a := a - 1) (b := b - 1) (by omega)
              (by simp [Prod.ext_iff]; omega) hm_abm1 (by rw [hm_ab, mem_sq_iff]; omega)
            (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          have hbs : (a, b - 1) - slide n (a, b - 1) (T'.mate (a, b - 1)) = (a, b) := by
            have hb0 : black n (a, b - 1) = false := by simp [black]; omega
            simp [slide, hb0, hm_abm1]
          exact hab_not ((mem_backSlideSet_iff T' (a, b)).mpr ⟨(a, b - 1), Finset.mem_sdiff.mpr ⟨habm1_ad, hnot_hole⟩, hbs⟩)
        · have := congrArg T'.mate (Prod.ext hc1 hc2 : T'.mate (a, b - 1) = (a, b))
          rw [T'.mate_invol _ habm1_ad, hm_ab] at this
          exact absurd (congrArg Prod.snd this) (by omega)
        · have hm_abm1 : T'.mate (a, b - 1) = (a, b - 2) := Prod.ext hc1 hc2
          have hnot_hole : (a, b - 1) ∉ holeCells n T' :=
            not_mem_holeCells_of_sq_contrad T' (a := a) (b := b - 2) (by omega)
              (by simp [Prod.ext_iff]) hm_abm1 (by rw [hm_a1bm1, mem_sq_iff]; omega)
                (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          have hbs : (a, b - 1) - slide n (a, b - 1) (T'.mate (a, b - 1)) = (a + 1, b - 1) := by
            have hb0 : black n (a, b - 1) = false := by simp [black]; omega
            simp [slide, hb0, hm_abm1]
          exact ha1bm1_not ((mem_backSlideSet_iff T' (a + 1, b - 1)).mpr ⟨(a, b - 1), Finset.mem_sdiff.mpr ⟨habm1_ad, hnot_hole⟩, hbs⟩)
      · have hnot_hole : (a + 1, b) ∉ holeCells n T' := by
          intro hcol
          simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
          rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
          have hq0 := mate_mem_sq_of_isParallel hparb hp0
          rw [hm_a1b] at hq0; rw [mem_sq_iff] at hp0 hq0
          have ha' : a' = a + 1 := by omega
          have hb' : b' = b - 1 := by omega
          subst ha'; subst hb'; exact hpar_a1bm1 hparb
        have hbs : (a + 1, b) - slide n (a + 1, b) (T'.mate (a + 1, b)) = (a + 1, b - 1) := by
          have hb0 : black n (a + 1, b) = false := by simp [black]; omega
          simp [slide, hb0, hm_a1b]
        exact ha1bm1_not ((mem_backSlideSet_iff T' (a + 1, b - 1)).mpr ⟨(a + 1, b), Finset.mem_sdiff.mpr ⟨ha1b_mem, hnot_hole⟩, hbs⟩)
    · have := congrArg T'.mate (Prod.ext hb1 hb2 : T'.mate (a + 1, b) = (a, b))
      rw [T'.mate_invol _ ha1b_mem, hm_ab] at this
      exact absurd (congrArg Prod.fst this) (by omega)
    · have hm_a1b : T'.mate (a + 1, b) = (a + 1, b + 1) := Prod.ext hb1 hb2
      have ha1bm1_ad : (a + 1, b - 1) ∈ AD n := by
        have h_a1bm1 := (Finset.mem_sdiff.mp (@h2 (a + 1, b - 1) (by rw [mem_sq_iff]; omega))).1
        rw [mem_AD_iff] at ha_ad ha1b_mem h_a1bm1 ⊢; omega
      have hm_a1bm1_adj := T'.mate_adj (a + 1, b - 1) ha1bm1_ad
      unfold adj at hm_a1bm1_adj
      rcases (by omega : (T'.mate (a + 1, b - 1)).1 = a + 2 ∧ (T'.mate (a + 1, b - 1)).2 = b - 1 ∨
          (T'.mate (a + 1, b - 1)).1 = a ∧ (T'.mate (a + 1, b - 1)).2 = b - 1 ∨
          (T'.mate (a + 1, b - 1)).1 = a + 1 ∧ (T'.mate (a + 1, b - 1)).2 = b ∨
          (T'.mate (a + 1, b - 1)).1 = a + 1 ∧ (T'.mate (a + 1, b - 1)).2 = b - 2) with
        ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · have hm_a1bm1 : T'.mate (a + 1, b - 1) = (a + 2, b - 1) := Prod.ext hc1 hc2
        have habm1_ad : (a, b - 1) ∈ AD n := by
          have h_to := T'.mate_mem _ ha1bm1_ad; rw [hm_a1bm1] at h_to
          rw [mem_AD_iff] at ha_ad h_to ⊢; omega
        have habm1_adj := T'.mate_adj (a, b - 1) habm1_ad
        unfold adj at habm1_adj
        rcases (by omega : (T'.mate (a, b - 1)).1 = a + 1 ∧ (T'.mate (a, b - 1)).2 = b - 1 ∨
            (T'.mate (a, b - 1)).1 = a - 1 ∧ (T'.mate (a, b - 1)).2 = b - 1 ∨
            (T'.mate (a, b - 1)).1 = a ∧ (T'.mate (a, b - 1)).2 = b ∨
            (T'.mate (a, b - 1)).1 = a ∧ (T'.mate (a, b - 1)).2 = b - 2) with
          ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
        · have := congrArg T'.mate (Prod.ext hd1 hd2 : T'.mate (a, b - 1) = (a + 1, b - 1))
          rw [T'.mate_invol _ habm1_ad, hm_a1bm1] at this
          exact absurd (congrArg Prod.fst this) (by omega)
        · have hm_abm1 : T'.mate (a, b - 1) = (a - 1, b - 1) := Prod.ext hd1 hd2
          have hnot_hole : (a, b - 1) ∉ holeCells n T' :=
            not_mem_holeCells_of_sq_contrad T' (a := a - 1) (b := b - 1) (by omega)
              (by simp [Prod.ext_iff]; omega) hm_abm1 (by rw [hm_ab, mem_sq_iff]; omega)
            (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          have hbs : (a, b - 1) - slide n (a, b - 1) (T'.mate (a, b - 1)) = (a, b) := by
            have hb0 : black n (a, b - 1) = false := by simp [black]; omega
            simp [slide, hb0, hm_abm1]
          exact hab_not ((mem_backSlideSet_iff T' (a, b)).mpr ⟨(a, b - 1), Finset.mem_sdiff.mpr ⟨habm1_ad, hnot_hole⟩, hbs⟩)
        · have := congrArg T'.mate (Prod.ext hd1 hd2 : T'.mate (a, b - 1) = (a, b))
          rw [T'.mate_invol _ habm1_ad, hm_ab] at this
          exact absurd (congrArg Prod.snd this) (by omega)
        · have hm_abm1 : T'.mate (a, b - 1) = (a, b - 2) := Prod.ext hd1 hd2
          have hnot_hole : (a, b - 1) ∉ holeCells n T' :=
            not_mem_holeCells_of_sq_contrad T' (a := a) (b := b - 2) (by omega)
              (by simp [Prod.ext_iff]) hm_abm1 (by rw [hm_a1bm1, mem_sq_iff]; omega)
                (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          have hbs : (a, b - 1) - slide n (a, b - 1) (T'.mate (a, b - 1)) = (a + 1, b - 1) := by
            have hb0 : black n (a, b - 1) = false := by simp [black]; omega
            simp [slide, hb0, hm_abm1]
          exact ha1bm1_not ((mem_backSlideSet_iff T' (a + 1, b - 1)).mpr ⟨(a, b - 1), Finset.mem_sdiff.mpr ⟨habm1_ad, hnot_hole⟩, hbs⟩)
      · have hm_a1bm1 : T'.mate (a + 1, b - 1) = (a, b - 1) := Prod.ext hc1 hc2
        rcases backSlide_eq_cases_true (T'.mate_adj p' hp'.1) hb_p' hslide with
          ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
        dsimp only at hp' hq' <;>
        simp only [show b - 1 - 1 = b - 2 by ring, show b - 1 + 1 = b by ring] at hp' hq'
        · have hq'_mem : (a + 1, b - 2) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
          have hsq : sq a (b - 2) ⊆ AD n := sq_subset_AD_of_mem
            hp'.1 hq'_mem
            (by rw [show b - 2 + 1 = b - 1 by ring, ← hm_a1bm1]; exact T'.mate_mem _ ha1bm1_ad)
            (by rw [show b - 2 + 1 = b - 1 by ring]; exact ha1bm1_ad)
          have hm_a1bm1' : T'.mate (a, b - 2 + 1) = (a + 1, b - 2 + 1) := by
            have h3 := congrArg T'.mate hm_a1bm1; rw [T'.mate_invol _ ha1bm1_ad] at h3
            rw [show b - 2 + 1 = b - 1 by ring]; exact h3.symm
          exact hp'.2 (mem_holeCells_of_parallel T' (a := a) (b := b - 2) (by omega) hsq
            (Or.inl ⟨hq', hm_a1bm1'⟩) (p := (a, b - 2)) (by rw [mem_sq_iff]; omega))
        · exact absurd (congrArg Prod.snd (hm_ab.symm.trans hq')) (by omega)
        · have hq'_mem : (a - 1, b) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
          have hm_rev : T'.mate (a - 1, b) = (a - 1, b - 1) := by
            have h3 := congrArg T'.mate hq'; rw [T'.mate_invol _ hp'.1] at h3; exact h3.symm
          have hnot_hole : (a - 1, b) ∉ holeCells n T' :=
            not_mem_holeCells_of_sq_contrad T' (a := a - 1) (b := b - 1) (by omega)
              (by simp [Prod.ext_iff]; omega) hm_rev (by rw [hm_ab, mem_sq_iff]; dsimp; omega)
              (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          have hbs : (a - 1, b) - slide n (a - 1, b) (T'.mate (a - 1, b)) = (a, b) := by
            have hb0 : black n (a - 1, b) = false := by simp [black]; omega
            simp [slide, hb0, hm_rev]
          exact hab_not ((mem_backSlideSet_iff T' (a, b)).mpr ⟨(a - 1, b), Finset.mem_sdiff.mpr ⟨hq'_mem, hnot_hole⟩, hbs⟩)
        · exact absurd (congrArg Prod.fst (hm_a1bm1.symm.trans hq')) (by omega)
      · have := congrArg T'.mate (Prod.ext hc1 hc2 : T'.mate (a + 1, b - 1) = (a + 1, b))
        rw [T'.mate_invol _ ha1bm1_ad, hm_a1b] at this
        exact absurd (congrArg Prod.snd this) (by omega)
      · have hm_a1bm1 : T'.mate (a + 1, b - 1) = (a + 1, b - 2) := Prod.ext hc1 hc2
        have habm1_ad : (a, b - 1) ∈ AD n := by
          have h_to := T'.mate_mem _ ha1bm1_ad; rw [hm_a1bm1] at h_to
          rw [mem_AD_iff] at ha_ad h_to ⊢; omega
        have habm1_adj := T'.mate_adj (a, b - 1) habm1_ad
        have habm1_to := T'.mate_mem (a, b - 1) habm1_ad
        unfold adj at habm1_adj
        rcases (by omega : (T'.mate (a, b - 1)).1 = a + 1 ∧ (T'.mate (a, b - 1)).2 = b - 1 ∨
            (T'.mate (a, b - 1)).1 = a - 1 ∧ (T'.mate (a, b - 1)).2 = b - 1 ∨
            (T'.mate (a, b - 1)).1 = a ∧ (T'.mate (a, b - 1)).2 = b ∨
            (T'.mate (a, b - 1)).1 = a ∧ (T'.mate (a, b - 1)).2 = b - 2) with
          ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
        · have := congrArg T'.mate (Prod.ext hd1 hd2 : T'.mate (a, b - 1) = (a + 1, b - 1))
          rw [T'.mate_invol _ habm1_ad, hm_a1bm1] at this
          exact absurd (congrArg Prod.fst this) (by omega)
        · have hm_abm1 : T'.mate (a, b - 1) = (a - 1, b - 1) := Prod.ext hd1 hd2
          have hnot_hole : (a, b - 1) ∉ holeCells n T' :=
            not_mem_holeCells_of_sq_contrad T' (a := a - 1) (b := b - 1) (by omega)
              (by simp [Prod.ext_iff]; omega) hm_abm1 (by rw [hm_ab, mem_sq_iff]; omega)
            (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          have hbs : (a, b - 1) - slide n (a, b - 1) (T'.mate (a, b - 1)) = (a, b) := by
            have hb0 : black n (a, b - 1) = false := by simp [black]; omega
            simp [slide, hb0, hm_abm1]
          exact hab_not ((mem_backSlideSet_iff T' (a, b)).mpr ⟨(a, b - 1), Finset.mem_sdiff.mpr ⟨habm1_ad, hnot_hole⟩, hbs⟩)
        · have := congrArg T'.mate (Prod.ext hd1 hd2 : T'.mate (a, b - 1) = (a, b))
          rw [T'.mate_invol _ habm1_ad, hm_ab] at this
          exact absurd (congrArg Prod.snd this) (by omega)
        · have hm_abm1 : T'.mate (a, b - 1) = (a, b - 2) := Prod.ext hd1 hd2
          have hsq : sq a (b - 2) ⊆ AD n := sq_subset_AD_of_mem
            (by rw [← hm_abm1]; exact habm1_to)
            (by rw [← hm_a1bm1]; exact T'.mate_mem _ ha1bm1_ad)
            (by rw [show b - 2 + 1 = b - 1 by ring]; exact habm1_ad)
            (by rw [show b - 2 + 1 = b - 1 by ring]; exact ha1bm1_ad)
          have hm1' : T'.mate (a, b - 2) = (a, b - 2 + 1) := by
            have h3 := congrArg T'.mate hm_abm1; rw [T'.mate_invol _ habm1_ad] at h3
            rw [show b - 2 + 1 = b - 1 by ring]; exact h3.symm
          have hm2' : T'.mate (a + 1, b - 2) = (a + 1, b - 2 + 1) := by
            have h3 := congrArg T'.mate hm_a1bm1; rw [T'.mate_invol _ ha1bm1_ad] at h3
            rw [show b - 2 + 1 = b - 1 by ring]; exact h3.symm
          have hhole_a1bm1 : (a + 1, b - 1) ∈ holeCells n T' :=
            mem_holeCells_of_parallel T' (a := a) (b := b - 2) (by omega) hsq (Or.inr ⟨hm1', hm2'⟩)
              (p := (a + 1, b - 1)) (by rw [mem_sq_iff]; omega)
          rcases backSlide_eq_cases_true (T'.mate_adj p' hp'.1) hb_p' hslide with
            ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
          dsimp only at hp' hq' <;>
          simp only [show b - 1 - 1 = b - 2 by ring, show b - 1 + 1 = b by ring] at hp' hq'
          · exact absurd (congrArg Prod.fst (hm1'.symm.trans hq')) (by omega)
          · exact absurd (congrArg Prod.snd (hm_ab.symm.trans hq')) (by omega)
          · have hq'_mem : (a - 1, b) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
            have hm_rev : T'.mate (a - 1, b) = (a - 1, b - 1) := by
              have h3 := congrArg T'.mate hq'; rw [T'.mate_invol _ hp'.1] at h3; exact h3.symm
            have hnot_hole : (a - 1, b) ∉ holeCells n T' :=
              not_mem_holeCells_of_sq_contrad T' (a := a - 1) (b := b - 1) (by omega)
                (by simp [Prod.ext_iff]; omega) hm_rev (by rw [hm_ab, mem_sq_iff]; dsimp; omega)
                (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
            have hbs : (a - 1, b) - slide n (a - 1, b) (T'.mate (a - 1, b)) = (a, b) := by
              have hb0 : black n (a - 1, b) = false := by simp [black]; omega
              simp [slide, hb0, hm_rev]
            exact hab_not ((mem_backSlideSet_iff T' (a, b)).mpr ⟨(a - 1, b), Finset.mem_sdiff.mpr ⟨hq'_mem, hnot_hole⟩, hbs⟩)
          · exact hp'.2 hhole_a1bm1
    · have hm_a1b : T'.mate (a + 1, b) = (a + 1, b - 1) := Prod.ext hb1 hb2
      have ha1bm1_ad : (a + 1, b - 1) ∈ AD n := by rw [← hm_a1b]; exact T'.mate_mem _ ha1b_mem
      by_cases hpar_a1bm1 : isParallelBlock n T' (a + 1) (b - 1) = true
      · have habm1_ad : (a, b - 1) ∈ AD n := by rw [mem_AD_iff] at ha_ad ha1bm1_ad ⊢; omega
        have habm1_adj := T'.mate_adj (a, b - 1) habm1_ad
        unfold adj at habm1_adj
        rcases (by omega : (T'.mate (a, b - 1)).1 = a + 1 ∧ (T'.mate (a, b - 1)).2 = b - 1 ∨
            (T'.mate (a, b - 1)).1 = a - 1 ∧ (T'.mate (a, b - 1)).2 = b - 1 ∨
            (T'.mate (a, b - 1)).1 = a ∧ (T'.mate (a, b - 1)).2 = b ∨
            (T'.mate (a, b - 1)).1 = a ∧ (T'.mate (a, b - 1)).2 = b - 2) with
          ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
        · have := congrArg T'.mate (Prod.ext hc1 hc2 : T'.mate (a, b - 1) = (a + 1, b - 1))
          have hm_a1bm1' : T'.mate (a + 1, b - 1) = (a + 1, b) := by
            have h3 := congrArg T'.mate hm_a1b; rw [T'.mate_invol _ ha1b_mem] at h3; exact h3.symm
          rw [T'.mate_invol _ habm1_ad, hm_a1bm1'] at this
          exact absurd (congrArg Prod.snd this) (by omega)
        · have hm_abm1 : T'.mate (a, b - 1) = (a - 1, b - 1) := Prod.ext hc1 hc2
          have hnot_hole : (a, b - 1) ∉ holeCells n T' :=
            not_mem_holeCells_of_sq_contrad T' (a := a - 1) (b := b - 1) (by omega)
              (by simp [Prod.ext_iff]; omega) hm_abm1 (by rw [hm_ab, mem_sq_iff]; omega)
            (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          have hbs : (a, b - 1) - slide n (a, b - 1) (T'.mate (a, b - 1)) = (a, b) := by
            have hb0 : black n (a, b - 1) = false := by simp [black]; omega
            simp [slide, hb0, hm_abm1]
          exact hab_not ((mem_backSlideSet_iff T' (a, b)).mpr ⟨(a, b - 1), Finset.mem_sdiff.mpr ⟨habm1_ad, hnot_hole⟩, hbs⟩)
        · have := congrArg T'.mate (Prod.ext hc1 hc2 : T'.mate (a, b - 1) = (a, b))
          rw [T'.mate_invol _ habm1_ad, hm_ab] at this
          exact absurd (congrArg Prod.snd this) (by omega)
        · have hm_abm1 : T'.mate (a, b - 1) = (a, b - 2) := Prod.ext hc1 hc2
          have hm_a1bm1_eq : T'.mate (a + 1, b - 1) = (a + 1, b) := by
            have h3 := congrArg T'.mate hm_a1b; rw [T'.mate_invol _ ha1b_mem] at h3; exact h3.symm
          have hnot_hole : (a, b - 1) ∉ holeCells n T' :=
            not_mem_holeCells_of_sq_contrad T' (a := a) (b := b - 2) (by omega)
              (by simp [Prod.ext_iff]) hm_abm1 (by rw [hm_a1bm1_eq, mem_sq_iff]; dsimp; omega)
              (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          have hbs : (a, b - 1) - slide n (a, b - 1) (T'.mate (a, b - 1)) = (a + 1, b - 1) := by
            have hb0 : black n (a, b - 1) = false := by simp [black]; omega
            simp [slide, hb0, hm_abm1]
          exact ha1bm1_not ((mem_backSlideSet_iff T' (a + 1, b - 1)).mpr ⟨(a, b - 1), Finset.mem_sdiff.mpr ⟨habm1_ad, hnot_hole⟩, hbs⟩)
      · have hnot_hole : (a + 1, b) ∉ holeCells n T' := by
          intro hcol
          simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
          rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
          have hq0 := mate_mem_sq_of_isParallel hparb hp0
          rw [hm_a1b] at hq0; rw [mem_sq_iff] at hp0 hq0
          have ha' : a' = a + 1 := by omega
          have hb' : b' = b - 1 := by omega
          subst ha'; subst hb'; exact hpar_a1bm1 hparb
        have hbs : (a + 1, b) - slide n (a + 1, b) (T'.mate (a + 1, b)) = (a + 2, b) := by
          have hb0 : black n (a + 1, b) = false := by simp [black]; omega
          simp [slide, hb0, hm_a1b]; ring
        exact ha2b_not ((mem_backSlideSet_iff T' (a + 2, b)).mpr ⟨(a + 1, b), Finset.mem_sdiff.mpr ⟨ha1b_mem, hnot_hole⟩, hbs⟩)
  · have hm_ab : T'.mate (a, b) = (a, b - 1) := Prod.ext hm1 hm2
    have ha1b_mem : (a + 1, b) ∈ AD n := by
      have h_a1b := (Finset.mem_sdiff.mp (@h1 (a + 1, b) (by rw [mem_sq_iff]; omega))).1
      have h_a2bm1 := (Finset.mem_sdiff.mp (@h2 (a + 2, b - 1) (by rw [mem_sq_iff]; omega))).1
      rw [mem_AD_iff] at ha_ad h_a1b h_a2bm1 ⊢; omega
    have hm_a1b_adj := T'.mate_adj (a + 1, b) ha1b_mem
    unfold adj at hm_a1b_adj
    rcases (by omega : (T'.mate (a + 1, b)).1 = a + 2 ∧ (T'.mate (a + 1, b)).2 = b ∨
        (T'.mate (a + 1, b)).1 = a ∧ (T'.mate (a + 1, b)).2 = b ∨
        (T'.mate (a + 1, b)).1 = a + 1 ∧ (T'.mate (a + 1, b)).2 = b + 1 ∨
        (T'.mate (a + 1, b)).1 = a + 1 ∧ (T'.mate (a + 1, b)).2 = b - 1) with
      ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · have hm_a1b : T'.mate (a + 1, b) = (a + 2, b) := Prod.ext hb1 hb2
      by_cases hpar_a1bm1 : isParallelBlock n T' (a + 1) (b - 1) = true
      · simp only [isParallelBlock, decide_eq_true_eq] at hpar_a1bm1
        have hm_a1bm1 : T'.mate (a + 1, b - 1) = (a + 2, b - 1) := by
          rcases hpar_a1bm1.2 with ⟨h', _⟩ | ⟨h', _⟩
          · rw [show a + 1 + 1 = a + 2 by ring] at h'; exact h'
          · have h'' := congrArg T'.mate h'
            rw [show b - 1 + 1 = b by ring] at h''
            rw [T'.mate_invol _ (hpar_a1bm1.1 (by rw [mem_sq_iff]; omega)), hm_a1b] at h''
            exact absurd (congrArg Prod.fst h'') (by omega)
        have hm_rev_ab : T'.mate (a, b - 1) = (a, b) := by
          have h3 := congrArg T'.mate hm_ab; rw [T'.mate_invol _ ha_ad] at h3; exact h3.symm
        rcases backSlide_eq_cases_true (T'.mate_adj p' hp'.1) hb_p' hslide with
          ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
        dsimp only at hp' hq' <;>
        simp only [show b - 1 - 1 = b - 2 by ring, show b - 1 + 1 = b by ring] at hp' hq'
        · have hq'_mem : (a + 1, b - 2) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
          have hm_rev : T'.mate (a + 1, b - 2) = (a, b - 2) := by
            have h3 := congrArg T'.mate hq'; rw [T'.mate_invol _ hp'.1] at h3; exact h3.symm
          have hnot_hole : (a + 1, b - 2) ∉ holeCells n T' :=
            not_mem_holeCells_of_sq_contrad T' (a := a) (b := b - 2) (by omega)
              (by simp [Prod.ext_iff]) hm_rev (by rw [hm_a1bm1, mem_sq_iff]; dsimp; omega)
              (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
          have hbs : (a + 1, b - 2) - slide n (a + 1, b - 2) (T'.mate (a + 1, b - 2)) = (a + 1, b - 1) := by
            have hb0 : black n (a + 1, b - 2) = false := by simp [black]; omega
            simp [slide, hb0, hm_rev]; ring
          exact ha1bm1_not ((mem_backSlideSet_iff T' (a + 1, b - 1)).mpr
            ⟨(a + 1, b - 2), Finset.mem_sdiff.mpr ⟨hq'_mem, hnot_hole⟩, hbs⟩)
        · exact absurd (congrArg Prod.snd (hm_ab.symm.trans hq')) (by omega)
        · have hq'_mem : (a - 1, b) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
          have hsq : sq (a - 1) (b - 1) ⊆ AD n := sq_subset_AD_of_mem
            hp'.1
            (by rw [show a - 1 + 1 = a by ring, ← hm_ab]; exact T'.mate_mem _ ha_ad)
            (by rw [show b - 1 + 1 = b by ring]; exact hq'_mem)
            (by rw [show a - 1 + 1 = a by ring, show b - 1 + 1 = b by ring]; exact ha_ad)
          have hm1' : T'.mate (a - 1, b - 1) = (a - 1, b - 1 + 1) := by
            rw [show b - 1 + 1 = b by ring]; exact hq'
          have hm2' : T'.mate (a - 1 + 1, b - 1) = (a - 1 + 1, b - 1 + 1) := by
            have h3 := congrArg T'.mate hm_ab; rw [T'.mate_invol _ ha_ad] at h3
            rw [show a - 1 + 1 = a by ring, show b - 1 + 1 = b by ring]; exact h3.symm
          exact hp'.2 (mem_holeCells_of_parallel T' (a := a - 1) (b := b - 1) (by omega) hsq
            (Or.inr ⟨hm1', hm2'⟩) (p := (a - 1, b - 1)) (by rw [mem_sq_iff]; omega))
        · exact absurd (congrArg Prod.fst (hm_a1bm1.symm.trans hq')) (by omega)
      · have hnot_hole : (a + 1, b) ∉ holeCells n T' := by
          intro hcol
          simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hcol
          rcases hcol with ⟨⟨a', b'⟩, ⟨_, hpar', hparb⟩, hp0⟩
          have hq0 := mate_mem_sq_of_isParallel hparb hp0
          rw [hm_a1b] at hq0; rw [mem_sq_iff] at hp0 hq0
          have ha' : a' = a + 1 := by omega
          have hb' : b' = b - 1 := by omega
          subst ha'; subst hb'; exact hpar_a1bm1 hparb
        have hbs : (a + 1, b) - slide n (a + 1, b) (T'.mate (a + 1, b)) = (a + 1, b - 1) := by
          have hb0 : black n (a + 1, b) = false := by simp [black]; omega
          simp [slide, hb0, hm_a1b]
        exact ha1bm1_not ((mem_backSlideSet_iff T' (a + 1, b - 1)).mpr ⟨(a + 1, b), Finset.mem_sdiff.mpr ⟨ha1b_mem, hnot_hole⟩, hbs⟩)
    · have := congrArg T'.mate (Prod.ext hb1 hb2 : T'.mate (a + 1, b) = (a, b))
      rw [T'.mate_invol _ ha1b_mem, hm_ab] at this
      exact absurd (congrArg Prod.snd this) (by omega)
    · have hm_a1b : T'.mate (a + 1, b) = (a + 1, b + 1) := Prod.ext hb1 hb2
      have hnot_hole : (a + 1, b) ∉ holeCells n T' :=
        not_mem_holeCells_of_sq_contrad T' (a := a) (b := b) (by omega)
          (by simp [Prod.ext_iff]) hm_a1b (by rw [hm_ab, mem_sq_iff]; omega)
            (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
      have hbs : (a + 1, b) - slide n (a + 1, b) (T'.mate (a + 1, b)) = (a, b) := by
        have hb0 : black n (a + 1, b) = false := by simp [black]; omega
        simp [slide, hb0, hm_a1b]
      exact hab_not ((mem_backSlideSet_iff T' (a, b)).mpr
        ⟨(a + 1, b), Finset.mem_sdiff.mpr ⟨ha1b_mem, hnot_hole⟩, hbs⟩)
    · have hm_a1b : T'.mate (a + 1, b) = (a + 1, b - 1) := Prod.ext hb1 hb2
      have := congrArg T'.mate hm_a1b
      rw [T'.mate_invol _ ha1b_mem] at this
      have ha1bm1_ad : (a + 1, b - 1) ∈ AD n := by rw [← hm_a1b]; exact T'.mate_mem _ ha1b_mem
      rcases backSlide_eq_cases_true (T'.mate_adj p' hp'.1) hb_p' hslide with
        ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ <;>
      dsimp only at hp' hq' <;>
      simp only [show b - 1 - 1 = b - 2 by ring, show b - 1 + 1 = b by ring] at hp' hq'
      · have hq'_mem : (a + 1, b - 2) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
        have hm_rev : T'.mate (a + 1, b - 2) = (a, b - 2) := by
          have h3 := congrArg T'.mate hq'; rw [T'.mate_invol _ hp'.1] at h3; exact h3.symm
        have hnot_hole : (a + 1, b - 2) ∉ holeCells n T' :=
          not_mem_holeCells_of_sq_contrad T' (a := a) (b := b - 2) (by omega)
            (by simp [Prod.ext_iff]) hm_rev (by rw [← this, mem_sq_iff]; omega)
            (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega) (by rw [mem_sq_iff]; omega)
        have hbs : (a + 1, b - 2) - slide n (a + 1, b - 2) (T'.mate (a + 1, b - 2)) = (a + 1, b - 1) := by
          have hb0 : black n (a + 1, b - 2) = false := by simp [black]; omega
          simp [slide, hb0, hm_rev]; ring
        exact ha1bm1_not ((mem_backSlideSet_iff T' (a + 1, b - 1)).mpr
          ⟨(a + 1, b - 2), Finset.mem_sdiff.mpr ⟨hq'_mem, hnot_hole⟩, hbs⟩)
      · exact absurd (congrArg Prod.snd (hm_ab.symm.trans hq')) (by omega)
      · have hq'_mem : (a - 1, b) ∈ AD n := by rw [← hq']; exact T'.mate_mem _ hp'.1
        have hsq : sq (a - 1) (b - 1) ⊆ AD n := sq_subset_AD_of_mem
          hp'.1
          (by rw [show a - 1 + 1 = a by ring, ← hm_ab]; exact T'.mate_mem _ ha_ad)
          (by rw [show b - 1 + 1 = b by ring]; exact hq'_mem)
          (by rw [show a - 1 + 1 = a by ring, show b - 1 + 1 = b by ring]; exact ha_ad)
        have hm1' : T'.mate (a - 1, b - 1) = (a - 1, b - 1 + 1) := by
          rw [show b - 1 + 1 = b by ring]; exact hq'
        have hm2' : T'.mate (a - 1 + 1, b - 1) = (a - 1 + 1, b - 1 + 1) := by
          have h3 := congrArg T'.mate hm_ab; rw [T'.mate_invol _ ha_ad] at h3
          rw [show a - 1 + 1 = a by ring, show b - 1 + 1 = b by ring]; exact h3.symm
        exact hp'.2 (mem_holeCells_of_parallel T' (a := a - 1) (b := b - 1) (by omega) hsq
          (Or.inr ⟨hm1', hm2'⟩) (p := (a - 1, b - 1)) (by rw [mem_sq_iff]; omega))
      · exact absurd (congrArg Prod.snd (this.trans hq')) (by omega)

private lemma slide_sub_back (n : ℕ) {p q : ℤ × ℤ} (h : adj p q) :
    slide (n + 1) (p - slide n p q) (q - slide n p q) = slide n p q := by
  have hb := black_sub_slide n h
  dsimp only [slide] at hb ⊢
  rw [hb]
  simp only [Prod.fst_sub, Prod.snd_sub]
  split_ifs <;> ext <;> ring

private lemma adj_sub_slide (n : ℕ) {p q : ℤ × ℤ} (h : adj p q) :
    adj (p - slide n p q) (q - slide n p q) := by
  unfold adj at h ⊢
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [show p.1 - (slide n p q).1 - (q.1 - (slide n p q).1) = p.1 - q.1 by ring,
    show p.2 - (slide n p q).2 - (q.2 - (slide n p q).2) = p.2 - q.2 by ring]
  exact h

private lemma hole_disjoint {m : ℕ} (T : Tiling m) {a₁ b₁ a₂ b₂ : ℤ}
    (h1 : isParallelBlock m T a₁ b₁ = true) (h2 : isParallelBlock m T a₂ b₂ = true)
    (hp1 : (a₁ + b₁ + m) % 2 = 0) (hp2 : (a₂ + b₂ + m) % 2 = 0)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) : Disjoint (sq a₁ b₁) (sq a₂ b₂) := by
  rw [Finset.disjoint_left]
  intro p hp1_mem hp2_mem
  have hm1 : T.mate p ∈ sq a₁ b₁ := mate_mem_sq_of_isParallel h1 hp1_mem
  have hm2 : T.mate p ∈ sq a₂ b₂ := mate_mem_sq_of_isParallel h2 hp2_mem
  have hp_ad : p ∈ AD m := by
    simp only [isParallelBlock, decide_eq_true_eq] at h1
    exact h1.1 hp1_mem
  have hadj := T.mate_adj p hp_ad
  rcases p with ⟨px, py⟩
  rcases hq : T.mate (px, py) with ⟨qx, qy⟩
  rw [hq] at hm1 hm2 hadj
  rw [mem_sq_iff] at hp1_mem hp2_mem hm1 hm2
  unfold adj at hadj
  simp only [ne_eq, Prod.ext_iff] at hne
  omega

private lemma backSlide_sq_inter_hole {n : ℕ} (T' : Tiling n) {a b : ℤ}
    (hpar : (a + b + (n + 1)) % 2 = 1)
    (hsub1 : sq a b ⊆ AD (n + 1) \ backSlideSet T')
    (hsub2 : sq (a + 1) (b + 1) ⊆ AD (n + 1) \ backSlideSet T') :
    isParallelBlock n T' a b = true ∨ isParallelBlock n T' (a + 1) (b + 1) = true := by
  have hc_mem : (a + 1, b + 1) ∈ AD n := by
    have h0 := (Finset.mem_sdiff.mp (@hsub1 (a, b) (by rw [mem_sq_iff]; omega))).1
    have h2 := (Finset.mem_sdiff.mp (@hsub2 (a + 2, b + 2) (by rw [mem_sq_iff]; omega))).1
    rw [mem_AD_iff] at h0 h2 ⊢; omega
  have hc_adj := T'.mate_adj (a + 1, b + 1) hc_mem
  have hb_c : black n (a + 1, b + 1) = true := by simp [black]; omega
  unfold adj at hc_adj
  rcases (by omega : (T'.mate (a + 1, b + 1)).1 = a + 2 ∧ (T'.mate (a + 1, b + 1)).2 = b + 1 ∨
      (T'.mate (a + 1, b + 1)).1 = a ∧ (T'.mate (a + 1, b + 1)).2 = b + 1 ∨
      (T'.mate (a + 1, b + 1)).1 = a + 1 ∧ (T'.mate (a + 1, b + 1)).2 = b + 2 ∨
      (T'.mate (a + 1, b + 1)).1 = a + 1 ∧ (T'.mate (a + 1, b + 1)).2 = b) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm : T'.mate (a + 1, b + 1) = (a + 2, b + 1) := Prod.ext h1 h2
    have hnot : (a + 1, b + 2) ∉ backSlideSet T' :=
      (Finset.mem_sdiff.mp (@hsub2 (a + 1, b + 2) (by rw [mem_sq_iff]; omega))).2
    have hhole : (a + 1, b + 1) ∈ holeCells n T' := by
      by_contra hnh
      have hbs : (a + 1, b + 1) - slide n (a + 1, b + 1) (T'.mate (a + 1, b + 1)) = (a + 1, b + 2) := by
        simp [slide, hb_c, hm]; ring
      exact hnot ((mem_backSlideSet_iff T' (a + 1, b + 2)).mpr
        ⟨(a + 1, b + 1), Finset.mem_sdiff.mpr ⟨hc_mem, hnh⟩, hbs⟩)
    simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hhole
    rcases hhole with ⟨⟨a', b'⟩, ⟨_, hpar', hpb⟩, hp0⟩
    have hq0 := mate_mem_sq_of_isParallel hpb hp0
    rw [hm] at hq0; rw [mem_sq_iff] at hp0 hq0
    have ha' : a' = a + 1 := by omega
    have hb' : b' = b + 1 := by omega
    subst ha'; subst hb'
    exact Or.inr hpb
  · have hm : T'.mate (a + 1, b + 1) = (a, b + 1) := Prod.ext h1 h2
    have hnot : (a + 1, b) ∉ backSlideSet T' :=
      (Finset.mem_sdiff.mp (@hsub1 (a + 1, b) (by rw [mem_sq_iff]; omega))).2
    have hhole : (a + 1, b + 1) ∈ holeCells n T' := by
      by_contra hnh
      have hbs : (a + 1, b + 1) - slide n (a + 1, b + 1) (T'.mate (a + 1, b + 1)) = (a + 1, b) := by
        simp [slide, hb_c, hm]
      exact hnot ((mem_backSlideSet_iff T' (a + 1, b)).mpr
        ⟨(a + 1, b + 1), Finset.mem_sdiff.mpr ⟨hc_mem, hnh⟩, hbs⟩)
    simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hhole
    rcases hhole with ⟨⟨a', b'⟩, ⟨_, hpar', hpb⟩, hp0⟩
    have hq0 := mate_mem_sq_of_isParallel hpb hp0
    rw [hm] at hq0; rw [mem_sq_iff] at hp0 hq0
    have ha' : a' = a := by omega
    have hb' : b' = b := by omega
    subst ha'; subst hb'
    exact Or.inl hpb
  · have hm : T'.mate (a + 1, b + 1) = (a + 1, b + 2) := Prod.ext h1 h2
    have hnot : (a + 2, b + 1) ∉ backSlideSet T' :=
      (Finset.mem_sdiff.mp (@hsub2 (a + 2, b + 1) (by rw [mem_sq_iff]; omega))).2
    have hhole : (a + 1, b + 1) ∈ holeCells n T' := by
      by_contra hnh
      have hbs : (a + 1, b + 1) - slide n (a + 1, b + 1) (T'.mate (a + 1, b + 1)) = (a + 2, b + 1) := by
        simp [slide, hb_c, hm]; ring
      exact hnot ((mem_backSlideSet_iff T' (a + 2, b + 1)).mpr
        ⟨(a + 1, b + 1), Finset.mem_sdiff.mpr ⟨hc_mem, hnh⟩, hbs⟩)
    simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hhole
    rcases hhole with ⟨⟨a', b'⟩, ⟨_, hpar', hpb⟩, hp0⟩
    have hq0 := mate_mem_sq_of_isParallel hpb hp0
    rw [hm] at hq0; rw [mem_sq_iff] at hp0 hq0
    have ha' : a' = a + 1 := by omega
    have hb' : b' = b + 1 := by omega
    subst ha'; subst hb'
    exact Or.inr hpb
  · have hm : T'.mate (a + 1, b + 1) = (a + 1, b) := Prod.ext h1 h2
    have hnot : (a, b + 1) ∉ backSlideSet T' :=
      (Finset.mem_sdiff.mp (@hsub1 (a, b + 1) (by rw [mem_sq_iff]; omega))).2
    have hhole : (a + 1, b + 1) ∈ holeCells n T' := by
      by_contra hnh
      have hbs : (a + 1, b + 1) - slide n (a + 1, b + 1) (T'.mate (a + 1, b + 1)) = (a, b + 1) := by
        simp [slide, hb_c, hm]
      exact hnot ((mem_backSlideSet_iff T' (a, b + 1)).mpr
        ⟨(a + 1, b + 1), Finset.mem_sdiff.mpr ⟨hc_mem, hnh⟩, hbs⟩)
    simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hhole
    rcases hhole with ⟨⟨a', b'⟩, ⟨_, hpar', hpb⟩, hp0⟩
    have hq0 := mate_mem_sq_of_isParallel hpb hp0
    rw [hm] at hq0; rw [mem_sq_iff] at hp0 hq0
    have ha' : a' = a := by omega
    have hb' : b' = b := by omega
    subst ha'; subst hb'
    exact Or.inl hpb

private lemma colliding_ne_corners {n : ℕ} (T' : Tiling n) {a b : ℤ}
    (hpar : (a + b + (n + 1)) % 2 = 1)
    (h1 : sq a b ⊆ AD (n + 1) \ backSlideSet T')
    (h2 : sq (a + 1) (b + 1) ⊆ AD (n + 1) \ backSlideSet T') :
    (a + 2, b) ∈ AD (n + 1) \ backSlideSet T' ∧ (a, b + 2) ∈ AD (n + 1) \ backSlideSet T' := by
  have hf1 : sq (-a - 1) (b + 1) ⊆ AD (n + 1) \ backSlideSet T'.flipX := by
    intro ⟨zx, zy⟩ hz
    have hmem := @h2 (1 - zx, zy) (by rw [mem_sq_iff] at hz ⊢; omega)
    rw [Finset.mem_sdiff] at hmem
    refine Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hmem ⊢; omega, ?_⟩
    rw [mem_backSlideSet_flipX]; simpa using hmem.2
  have hf2 : sq (-a) b ⊆ AD (n + 1) \ backSlideSet T'.flipX := by
    intro ⟨zx, zy⟩ hz
    have hmem := @h1 (1 - zx, zy) (by rw [mem_sq_iff] at hz ⊢; omega)
    rw [Finset.mem_sdiff] at hmem
    refine Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hmem ⊢; omega, ?_⟩
    rw [mem_backSlideSet_flipX]; simpa using hmem.2
  have hse := colliding_se_impossible T'.flipX (a := -a - 1) (b := b + 1) (by omega) hf1
    (by simpa [show -a - 1 + 1 = -a by ring, show b + 1 - 1 = b by ring] using hf2)
  rw [Finset.mem_sdiff, mem_backSlideSet_flipX] at hse
  have ha2b : (a + 2, b) ∈ AD (n + 1) \ backSlideSet T' := by
    refine Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hse ⊢; omega, ?_⟩
    simpa [show 1 - (-a - 1) = a + 2 by ring, show b + 1 - 1 = b by ring] using hse.2
  have hr1 : sq (-a - 1) (-b - 1) ⊆ AD (n + 1) \ backSlideSet T'.rot180 := by
    intro ⟨zx, zy⟩ hz
    have hmem := @h2 (1 - zx, 1 - zy) (by rw [mem_sq_iff] at hz ⊢; omega)
    rw [Finset.mem_sdiff] at hmem
    refine Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hmem ⊢; omega, ?_⟩
    rw [mem_backSlideSet_rot180]; simpa using hmem.2
  have hr2 : sq (-a) (-b) ⊆ AD (n + 1) \ backSlideSet T'.rot180 := by
    intro ⟨zx, zy⟩ hz
    have hmem := @h1 (1 - zx, 1 - zy) (by rw [mem_sq_iff] at hz ⊢; omega)
    rw [Finset.mem_sdiff] at hmem
    refine Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hmem ⊢; omega, ?_⟩
    rw [mem_backSlideSet_rot180]; simpa using hmem.2
  have hrf1 : sq (a + 1) (-b - 1) ⊆ AD (n + 1) \ backSlideSet T'.rot180.flipX := by
    intro ⟨zx, zy⟩ hz
    have hmem := @hr1 (1 - zx, zy) (by rw [mem_sq_iff] at hz ⊢; omega)
    rw [Finset.mem_sdiff] at hmem
    refine Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hmem ⊢; omega, ?_⟩
    rw [mem_backSlideSet_flipX]; simpa using hmem.2
  have hrf2 : sq a (-b) ⊆ AD (n + 1) \ backSlideSet T'.rot180.flipX := by
    intro ⟨zx, zy⟩ hz
    have hmem := @hr2 (1 - zx, zy) (by rw [mem_sq_iff] at hz ⊢; omega)
    rw [Finset.mem_sdiff] at hmem
    refine Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hmem ⊢; omega, ?_⟩
    rw [mem_backSlideSet_flipX]; simpa using hmem.2
  have hse2 := colliding_se_impossible T'.rot180.flipX (a := a) (b := -b) (by omega) hrf2 hrf1
  rw [Finset.mem_sdiff, mem_backSlideSet_flipX, mem_backSlideSet_rot180] at hse2
  have hab2 : (a, b + 2) ∈ AD (n + 1) \ backSlideSet T' := by
    refine Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hse2 ⊢; omega, ?_⟩
    simpa [show 1 - (1 - a) = a by ring, show 1 - (-b - 1) = b + 2 by ring] using hse2.2
  exact ⟨ha2b, hab2⟩

private lemma colliding_hole_sw_sub {n : ℕ} (T' : Tiling n) {a b : ℤ}
    (hpar : (a + b + (n + 1)) % 2 = 1) (hpb : isParallelBlock n T' a b = true)
    (ha_not : (a, b) ∉ backSlideSet T') :
    sq (a - 1) (b - 1) ⊆ AD (n + 1) \ backSlideSet T' := by
  simp only [isParallelBlock, decide_eq_true_eq] at hpb
  have ha_mem : (a, b) ∈ AD n := hpb.1 (by simp [mem_sq_iff])
  rcases hpb.2 with ⟨hm1, _⟩ | ⟨hm1, _⟩
  · exact exists_colliding_sq_true_east T' ha_mem ha_not (by omega) hm1
  · have hc' : (b, a) ∈ AD n := by rw [mem_AD_iff] at ha_mem ⊢; omega
    have hnot' : (b, a) ∉ backSlideSet T'.swapXY := by rw [mem_backSlideSet_swapXY]; exact ha_not
    have hm' : T'.swapXY.mate (b, a) = (b + 1, a) := by
      simp only [Tiling.swapXY, hm1]
    have hsub := exists_colliding_sq_true_east T'.swapXY hc' hnot' (by omega) hm'
    intro ⟨zx, zy⟩ hz
    have hz' := @hsub (zy, zx) (by rw [mem_sq_iff] at hz ⊢; omega)
    rw [Finset.mem_sdiff, mem_backSlideSet_swapXY] at hz'
    exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩

private lemma exists_colliding_partition_aux {n : ℕ} (T' : Tiling n) :
    ∀ (k : ℕ) (S removed : Finset (ℤ × ℤ)),
      S.card ≤ k →
      S ⊆ AD (n + 1) \ backSlideSet T' →
      (∀ r ∈ removed, (r.1 + r.2 + (n + 1)) % 2 = 1 ∧
        sq r.1 r.2 ⊆ AD (n + 1) \ backSlideSet T' ∧ isParallelBlock n T' r.1 r.2 = false) →
      (∀ r₁ ∈ removed, ∀ r₂ ∈ removed, r₁ ≠ r₂ → Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2)) →
      Disjoint S (removed.biUnion fun r => sq r.1 r.2) →
      S ∪ (removed.biUnion fun r => sq r.1 r.2) = AD (n + 1) \ backSlideSet T' →
      (∀ c ∈ S, ∃ a b : ℤ, (a + b + (n + 1)) % 2 = 1 ∧ c ∈ sq a b ∧ sq a b ⊆ S) →
      (∀ r ∈ removed, ∀ p ∈ S, r.1 ≤ p.1) →
      ∃ blocks : Finset (ℤ × ℤ),
        (∀ r ∈ blocks, (r.1 + r.2 + (n + 1)) % 2 = 1 ∧ sq r.1 r.2 ⊆ AD (n + 1) \ backSlideSet T') ∧
        (∀ r₁ ∈ blocks, ∀ r₂ ∈ blocks, r₁ ≠ r₂ → Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2)) ∧
        (blocks.biUnion fun r => sq r.1 r.2) = AD (n + 1) \ backSlideSet T'
  | 0, S, removed, hk, _, hrem, hdisj_rem, _, hunion, _, _ => by
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      subst hS0
      exact ⟨removed, fun r hr => ⟨(hrem r hr).1, (hrem r hr).2.1⟩, hdisj_rem,
        by simpa using hunion⟩
  | k + 1, S, removed, hk, hS_sub, hrem, hdisj_rem, hdisj_S, hunion, hcov, hord => by
      by_cases hSne : S.Nonempty
      · obtain ⟨x₀, y₀, hxy_mem, hlex⟩ : ∃ x₀ y₀ : ℤ, (x₀, y₀) ∈ S ∧
            ∀ p ∈ S, x₀ ≤ p.1 ∧ (p.1 = x₀ → y₀ ≤ p.2) := by
          let x₀ := (S.image Prod.fst).min' (hSne.image Prod.fst)
          let Sx₀ := S.filter (fun p => p.1 = x₀)
          have hSx₀_ne : Sx₀.Nonempty := by
            obtain ⟨p, hp⟩ := Finset.mem_image.mp ((S.image Prod.fst).min'_mem (hSne.image Prod.fst))
            exact ⟨p, Finset.mem_filter.mpr ⟨hp.1, hp.2⟩⟩
          let y₀ := (Sx₀.image Prod.snd).min' (hSx₀_ne.image Prod.snd)
          refine ⟨x₀, y₀, ?_, fun p hp => ?_⟩
          · obtain ⟨⟨px, py⟩, hp_mem, hp_snd⟩ := Finset.mem_image.mp
              ((Sx₀.image Prod.snd).min'_mem (hSx₀_ne.image Prod.snd))
            have hp_filt := Finset.mem_filter.mp hp_mem
            have hx_eq : px = x₀ := hp_filt.2
            have hy_eq : py = y₀ := hp_snd
            subst hx_eq; subst hy_eq
            exact hp_filt.1
          · refine ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp), fun hpx => ?_⟩
            exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hpx⟩))
        obtain ⟨a₀, b₀, hpar₀, hc₀, hsq₀⟩ := hcov (x₀, y₀) hxy_mem
        have ha₀_eq : a₀ = x₀ := by
          have h1 := (hlex (a₀, b₀) (hsq₀ (by simp [mem_sq_iff]))).1
          rw [mem_sq_iff] at hc₀; dsimp only at h1 hc₀; omega
        have hb₀_eq : b₀ = y₀ := by
          have h1 := (hlex (a₀, b₀) (hsq₀ (by simp [mem_sq_iff]))).2 ha₀_eq
          rw [mem_sq_iff] at hc₀; dsimp only at h1 hc₀; omega
        rcases ha₀_eq.symm with rfl; rcases hb₀_eq.symm with rfl
        have hsq_sub_S0 : sq x₀ y₀ ⊆ AD (n + 1) \ backSlideSet T' := hsq₀.trans hS_sub
        have hnot_hole : isParallelBlock n T' x₀ y₀ = false := by
          by_contra hhole
          rw [Bool.not_eq_false] at hhole
          have hsw_S0 : sq (x₀ - 1) (y₀ - 1) ⊆ AD (n + 1) \ backSlideSet T' :=
            colliding_hole_sw_sub T' hpar₀ hhole (Finset.mem_sdiff.mp (hS_sub hxy_mem)).2
          have hsw_not_S : (x₀ - 1, y₀ - 1) ∉ S := fun hm => by
            have := (hlex _ hm).1; dsimp only at this; omega
          have hsw_in_rem : (x₀ - 1, y₀ - 1) ∈ removed.biUnion fun r => sq r.1 r.2 := by
            have hmem := @hsw_S0 (x₀ - 1, y₀ - 1) (by simp [mem_sq_iff])
            rw [← hunion, Finset.mem_union] at hmem
            exact hmem.resolve_left hsw_not_S
          rw [Finset.mem_biUnion] at hsw_in_rem
          rcases hsw_in_rem with ⟨⟨rx, ry⟩, hr_mem, hsw_sq⟩
          have hr_not_xy : (x₀, y₀) ∉ sq rx ry := fun hm =>
            Finset.disjoint_left.mp hdisj_S hxy_mem (Finset.mem_biUnion.mpr ⟨(rx, ry), hr_mem, hm⟩)
          have hr_par := (hrem (rx, ry) hr_mem).1
          rw [mem_sq_iff] at hsw_sq hr_not_xy; dsimp only at hsw_sq hr_not_xy hr_par
          have hrx : rx = x₀ - 2 := by omega
          have hry : ry = y₀ - 2 := by omega
          subst hrx; subst hry
          have h_inter := backSlide_sq_inter_hole T' (hrem _ hr_mem).1 (hrem _ hr_mem).2.1
            (by simpa [show (x₀ - 2, y₀ - 2).1 + 1 = x₀ - 1 by ring,
              show (x₀ - 2, y₀ - 2).2 + 1 = y₀ - 1 by ring] using hsw_S0)
          have hsw_hole : isParallelBlock n T' (x₀ - 1) (y₀ - 1) = true := by
            rw [show (x₀ - 2) + 1 = x₀ - 1 by ring, show (y₀ - 2) + 1 = y₀ - 1 by ring] at h_inter
            simpa [(hrem _ hr_mem).2.2] using h_inter
          have hdisj_hole := hole_disjoint T' hsw_hole hhole (by omega) (by omega) (by simp [Prod.ext_iff])
          have hz_mem : (x₀, y₀) ∈ sq (x₀ - 1) (y₀ - 1) := by rw [mem_sq_iff]; omega
          exact Finset.disjoint_left.mp hdisj_hole hz_mem (by simp [mem_sq_iff])
        let S' := S \ sq x₀ y₀
        let removed' := insert (x₀, y₀) removed
        have hS'_card : S'.card ≤ k := by
          have hlt : S'.card < S.card := Finset.card_lt_card
            (Finset.sdiff_ssubset hsq₀ ⟨(x₀, y₀), hc₀⟩)
          omega
        have hS'_sub : S' ⊆ AD (n + 1) \ backSlideSet T' := Finset.sdiff_subset.trans hS_sub
        have hxy_not_rem : (x₀, y₀) ∉ removed := fun hm =>
          Finset.disjoint_left.mp hdisj_S hxy_mem (Finset.mem_biUnion.mpr ⟨(x₀, y₀), hm, by simp [mem_sq_iff]⟩)
        have hdisj_xy_rem : ∀ r ∈ removed, Disjoint (sq x₀ y₀) (sq r.1 r.2) := fun r hr =>
          Finset.disjoint_left.mpr fun p hp1 hp2 =>
            Finset.disjoint_left.mp hdisj_S (hsq₀ hp1) (Finset.mem_biUnion.mpr ⟨r, hr, hp2⟩)
        have hrem' : ∀ r ∈ removed', (r.1 + r.2 + (n + 1)) % 2 = 1 ∧
            sq r.1 r.2 ⊆ AD (n + 1) \ backSlideSet T' ∧ isParallelBlock n T' r.1 r.2 = false := by
          intro r hr
          rw [Finset.mem_insert] at hr
          rcases hr with rfl | hr
          · exact ⟨hpar₀, hsq_sub_S0, hnot_hole⟩
          · exact hrem r hr
        have hdisj_rem' : ∀ r₁ ∈ removed', ∀ r₂ ∈ removed', r₁ ≠ r₂ →
            Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2) := by
          intro r₁ hr₁ r₂ hr₂ hne
          rw [Finset.mem_insert] at hr₁ hr₂
          rcases hr₁ with rfl | hr₁ <;> rcases hr₂ with rfl | hr₂
          · exact absurd rfl hne
          · exact hdisj_xy_rem r₂ hr₂
          · exact (hdisj_xy_rem r₁ hr₁).symm
          · exact hdisj_rem r₁ hr₁ r₂ hr₂ hne
        have hdisj_S' : Disjoint S' (removed'.biUnion fun r => sq r.1 r.2) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_sdiff] at hp1
          rw [Finset.mem_biUnion] at hp2
          rcases hp2 with ⟨r, hr, hpr⟩
          rw [Finset.mem_insert] at hr
          rcases hr with rfl | hr
          · exact hp1.2 hpr
          · exact Finset.disjoint_left.mp hdisj_S hp1.1 (Finset.mem_biUnion.mpr ⟨r, hr, hpr⟩)
        have hunion' : S' ∪ (removed'.biUnion fun r => sq r.1 r.2) = AD (n + 1) \ backSlideSet T' := by
          ext p
          simp only [S', removed', Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
            Finset.mem_insert]
          constructor
          · rintro (⟨hpS, _⟩ | ⟨r, rfl | hr, hpr⟩)
            · exact Finset.mem_sdiff.mp (hS_sub hpS)
            · exact Finset.mem_sdiff.mp (hsq_sub_S0 hpr)
            · exact Finset.mem_sdiff.mp ((hrem r hr).2.1 hpr)
          · intro hpH
            by_cases hpxy : p ∈ sq x₀ y₀
            · exact Or.inr ⟨(x₀, y₀), Or.inl rfl, hpxy⟩
            · have hpU : p ∈ S ∪ (removed.biUnion fun r => sq r.1 r.2) := hunion.symm ▸ Finset.mem_sdiff.mpr hpH
              rw [Finset.mem_union, Finset.mem_biUnion] at hpU
              rcases hpU with hpS | ⟨r, hr, hpr⟩
              · exact Or.inl ⟨hpS, hpxy⟩
              · exact Or.inr ⟨r, Or.inr hr, hpr⟩
        have hse_no : ¬ sq (x₀ + 1) (y₀ - 1) ⊆ S := by
          intro hse
          have h_bm1 := colliding_se_impossible T' hpar₀ hsq_sub_S0 (hse.trans hS_sub)
          have h_not_S : (x₀, y₀ - 1) ∉ S := fun hm => by
            have := (hlex _ hm).2 rfl; dsimp only at this; omega
          have h_in_rem : (x₀, y₀ - 1) ∈ removed.biUnion fun r => sq r.1 r.2 := by
            rw [← hunion, Finset.mem_union] at h_bm1
            exact h_bm1.resolve_left h_not_S
          rw [Finset.mem_biUnion] at h_in_rem
          rcases h_in_rem with ⟨⟨rx, ry⟩, hr_mem, h_sq⟩
          have hr_not_xy : (x₀, y₀) ∉ sq rx ry := fun hm =>
            Finset.disjoint_left.mp hdisj_S hxy_mem (Finset.mem_biUnion.mpr ⟨(rx, ry), hr_mem, hm⟩)
          have hr_not_se : (x₀ + 1, y₀ - 1) ∉ sq rx ry := fun hm =>
            Finset.disjoint_left.mp hdisj_S (hse (by simp [mem_sq_iff]))
              (Finset.mem_biUnion.mpr ⟨(rx, ry), hr_mem, hm⟩)
          have hr_par := (hrem (rx, ry) hr_mem).1
          rw [mem_sq_iff] at h_sq hr_not_xy hr_not_se; dsimp only at h_sq hr_not_xy hr_not_se hr_par
          omega
        have hcov' : ∀ c ∈ S', ∃ a b : ℤ, (a + b + (n + 1)) % 2 = 1 ∧ c ∈ sq a b ∧ sq a b ⊆ S' := by
          intro c hc
          rw [Finset.mem_sdiff] at hc
          obtain ⟨a, b, hpar_ab, hc_ab, hsq_ab⟩ := hcov c hc.1
          by_cases hdisj_c : Disjoint (sq a b) (sq x₀ y₀)
          · exact ⟨a, b, hpar_ab, hc_ab, Finset.subset_sdiff.mpr ⟨hsq_ab, hdisj_c⟩⟩
          · rw [Finset.not_disjoint_iff] at hdisj_c
            obtain ⟨w, hw1, hw2⟩ := hdisj_c
            have ha_ge : x₀ ≤ a := (hlex (a, b) (hsq_ab (by simp [mem_sq_iff]))).1
            have hb_ge : a = x₀ → y₀ ≤ b := (hlex (a, b) (hsq_ab (by simp [mem_sq_iff]))).2
            rw [mem_sq_iff] at hw1 hw2
            have hab_ne : (a, b) ≠ (x₀, y₀) := by
              rintro ⟨rfl, rfl⟩; exact hc.2 hc_ab
            have hcase : a = x₀ + 1 ∧ (b = y₀ - 1 ∨ b = y₀ + 1) := by
              simp only [ne_eq, Prod.ext_iff] at hab_ne
              have : a = x₀ → y₀ ≤ b := hb_ge
              omega
            rcases hcase with ⟨rfl, rfl | rfl⟩
            · exact absurd hsq_ab hse_no
            · have h_inter := backSlide_sq_inter_hole T' hpar₀ hsq_sub_S0 (hsq_ab.trans hS_sub)
              have hne_hole : isParallelBlock n T' (x₀ + 1) (y₀ + 1) = true := by
                simpa [hnot_hole] using h_inter
              obtain ⟨ha2b_S0, hab2_S0⟩ := colliding_ne_corners T' hpar₀ hsq_sub_S0 (hsq_ab.trans hS_sub)
              have ha2b_S : (x₀ + 2, y₀) ∈ S := by
                rw [← hunion, Finset.mem_union] at ha2b_S0
                refine ha2b_S0.resolve_right fun hm => ?_
                rw [Finset.mem_biUnion] at hm
                rcases hm with ⟨⟨rx, ry⟩, hr_mem, hr_sq⟩
                have hr_not_1 : (x₀ + 1, y₀) ∉ sq rx ry := fun h =>
                  Finset.disjoint_left.mp hdisj_S (hsq₀ (by rw [mem_sq_iff]; omega))
                    (Finset.mem_biUnion.mpr ⟨(rx, ry), hr_mem, h⟩)
                have hr_not_2 : (x₀ + 2, y₀ + 1) ∉ sq rx ry := fun h =>
                  Finset.disjoint_left.mp hdisj_S (hsq_ab (by rw [mem_sq_iff]; omega))
                    (Finset.mem_biUnion.mpr ⟨(rx, ry), hr_mem, h⟩)
                have hr_par := (hrem (rx, ry) hr_mem).1
                rw [mem_sq_iff] at hr_sq hr_not_1 hr_not_2; dsimp only at hr_sq hr_not_1 hr_not_2 hr_par
                omega
              have hab2_S : (x₀, y₀ + 2) ∈ S := by
                rw [← hunion, Finset.mem_union] at hab2_S0
                refine hab2_S0.resolve_right fun hm => ?_
                rw [Finset.mem_biUnion] at hm
                rcases hm with ⟨⟨rx, ry⟩, hr_mem, hr_sq⟩
                have hr_not_1 : (x₀, y₀ + 1) ∉ sq rx ry := fun h =>
                  Finset.disjoint_left.mp hdisj_S (hsq₀ (by rw [mem_sq_iff]; omega))
                    (Finset.mem_biUnion.mpr ⟨(rx, ry), hr_mem, h⟩)
                have hr_not_2 : (x₀ + 1, y₀ + 2) ∉ sq rx ry := fun h =>
                  Finset.disjoint_left.mp hdisj_S (hsq_ab (by rw [mem_sq_iff]; omega))
                    (Finset.mem_biUnion.mpr ⟨(rx, ry), hr_mem, h⟩)
                have hr_par := (hrem (rx, ry) hr_mem).1
                rw [mem_sq_iff] at hr_sq hr_not_1 hr_not_2; dsimp only at hr_sq hr_not_1 hr_not_2 hr_par
                omega
              have hsq_e : sq (x₀ + 2) y₀ ⊆ S' := by
                obtain ⟨u, v, hpar_uv, hmem_uv, hsub_uv⟩ := hcov (x₀ + 2, y₀) ha2b_S
                rw [mem_sq_iff] at hmem_uv; dsimp only at hmem_uv
                have huv : (u, v) = (x₀ + 2, y₀) ∨ (u, v) = (x₀ + 1, y₀ - 1) := by
                  simp only [Prod.ext_iff]; omega
                rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · refine Finset.subset_sdiff.mpr ⟨hsub_uv, Finset.disjoint_left.mpr fun p hp1 hp2 => ?_⟩
                  rw [mem_sq_iff] at hp1 hp2; omega
                · exact absurd hsub_uv hse_no
              have hsq_n : sq x₀ (y₀ + 2) ⊆ S' := by
                obtain ⟨u, v, hpar_uv, hmem_uv, hsub_uv⟩ := hcov (x₀, y₀ + 2) hab2_S
                have hu_ge : x₀ ≤ u := (hlex (u, v) (hsub_uv (by simp [mem_sq_iff]))).1
                rw [mem_sq_iff] at hmem_uv; dsimp only at hmem_uv hu_ge
                have hu : u = x₀ := by omega
                have hv : v = y₀ + 2 := by omega
                subst hu; subst hv
                refine Finset.subset_sdiff.mpr ⟨hsub_uv, Finset.disjoint_left.mpr fun p hp1 hp2 => ?_⟩
                rw [mem_sq_iff] at hp1 hp2; omega
              have hsq_ne : sq (x₀ + 2) (y₀ + 2) ⊆ S' := by
                simp only [isParallelBlock, decide_eq_true_eq] at hne_hole
                have ha2b2_ad : (x₀ + 2, y₀ + 2) ∈ AD n := hne_hole.1 (by rw [mem_sq_iff]; omega)
                have ha2b2_not : (x₀ + 2, y₀ + 2) ∉ backSlideSet T' :=
                  (Finset.mem_sdiff.mp (hS_sub (hsq_ab (by rw [mem_sq_iff]; omega)))).2
                have hsub_ne_S0 : sq (x₀ + 2) (y₀ + 2) ⊆ AD (n + 1) \ backSlideSet T' := by
                  rcases hne_hole.2 with ⟨_, hm2⟩ | ⟨_, hm2⟩
                  · have hm_rev : T'.mate (x₀ + 2, y₀ + 2) = (x₀ + 1, y₀ + 2) := by
                      have h3 := congrArg T'.mate hm2
                      rw [show x₀ + 1 + 1 = x₀ + 2 by ring, show y₀ + 1 + 1 = y₀ + 2 by ring] at h3
                      rw [T'.mate_invol _ (hne_hole.1 (by rw [mem_sq_iff]; omega))] at h3
                      exact h3.symm
                    have hc' : (1 - (x₀ + 2), 1 - (y₀ + 2)) ∈ AD n := by rw [mem_AD_iff] at ha2b2_ad ⊢; omega
                    have hnot' : (1 - (x₀ + 2), 1 - (y₀ + 2)) ∉ backSlideSet T'.rot180 := by
                      rw [mem_backSlideSet_rot180]; simpa using ha2b2_not
                    have hm' : T'.rot180.mate (1 - (x₀ + 2), 1 - (y₀ + 2)) = (1 - (x₀ + 2) + 1, 1 - (y₀ + 2)) := by
                      simp only [Tiling.rot180, show 1 - (1 - (x₀ + 2)) = x₀ + 2 by ring,
                        show 1 - (1 - (y₀ + 2)) = y₀ + 2 by ring, hm_rev]
                      ext <;> omega
                    have hsub := exists_colliding_sq_true_east T'.rot180 hc' hnot' (by omega) hm'
                    intro ⟨zx, zy⟩ hz
                    have hz' := @hsub (1 - zx, 1 - zy) (by rw [mem_sq_iff] at hz ⊢; omega)
                    rw [Finset.mem_sdiff, mem_backSlideSet_rot180] at hz'
                    simp only [show 1 - (1 - zx) = zx by ring, show 1 - (1 - zy) = zy by ring] at hz'
                    exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩
                  · have hm_rev : T'.mate (x₀ + 2, y₀ + 2) = (x₀ + 2, y₀ + 1) := by
                      have h3 := congrArg T'.mate hm2
                      rw [show x₀ + 1 + 1 = x₀ + 2 by ring, show y₀ + 1 + 1 = y₀ + 2 by ring] at h3
                      rw [T'.mate_invol _ (hne_hole.1 (by rw [mem_sq_iff]; omega))] at h3
                      exact h3.symm
                    have hc' : (1 - (y₀ + 2), 1 - (x₀ + 2)) ∈ AD n := by rw [mem_AD_iff] at ha2b2_ad ⊢; omega
                    have hnot' : (1 - (y₀ + 2), 1 - (x₀ + 2)) ∉ backSlideSet T'.swapXY.rot180 := by
                      rw [mem_backSlideSet_rot180, mem_backSlideSet_swapXY]; simpa using ha2b2_not
                    have hm' : T'.swapXY.rot180.mate (1 - (y₀ + 2), 1 - (x₀ + 2)) =
                        (1 - (y₀ + 2) + 1, 1 - (x₀ + 2)) := by
                      simp only [Tiling.rot180, Tiling.swapXY, show 1 - (1 - (y₀ + 2)) = y₀ + 2 by ring,
                        show 1 - (1 - (x₀ + 2)) = x₀ + 2 by ring, hm_rev]
                      ext <;> omega
                    have hsub := exists_colliding_sq_true_east T'.swapXY.rot180 hc' hnot' (by omega) hm'
                    intro ⟨zx, zy⟩ hz
                    have hz' := @hsub (1 - zy, 1 - zx) (by rw [mem_sq_iff] at hz ⊢; omega)
                    rw [Finset.mem_sdiff, mem_backSlideSet_rot180, mem_backSlideSet_swapXY] at hz'
                    simp only [show 1 - (1 - zy) = zy by ring, show 1 - (1 - zx) = zx by ring] at hz'
                    exact Finset.mem_sdiff.mpr ⟨by rw [mem_AD_iff] at hz' ⊢; omega, hz'.2⟩
                have hsub_ne_S : sq (x₀ + 2) (y₀ + 2) ⊆ S := by
                  intro p hp
                  have hp_S0 := hsub_ne_S0 hp
                  rw [← hunion, Finset.mem_union] at hp_S0
                  refine hp_S0.resolve_right fun hm => ?_
                  rw [Finset.mem_biUnion] at hm
                  rcases hm with ⟨r, hr, hpr⟩
                  have h1 := hord r hr (x₀, y₀) hxy_mem
                  rw [mem_sq_iff] at hpr hp; dsimp only at h1 hpr hp; omega
                refine Finset.subset_sdiff.mpr ⟨hsub_ne_S, Finset.disjoint_left.mpr fun p hp1 hp2 => ?_⟩
                rw [mem_sq_iff] at hp1 hp2; omega
              rw [mem_sq_iff] at hc_ab
              have hc_cases : c = (x₀ + 2, y₀ + 1) ∨ c = (x₀ + 1, y₀ + 2) ∨ c = (x₀ + 2, y₀ + 2) := by
                have := hc.2; rw [mem_sq_iff] at this; simp only [Prod.ext_iff]; omega
              rcases hc_cases with rfl | rfl | rfl
              · exact ⟨x₀ + 2, y₀, by omega, by rw [mem_sq_iff]; omega, hsq_e⟩
              · exact ⟨x₀, y₀ + 2, by omega, by rw [mem_sq_iff]; omega, hsq_n⟩
              · exact ⟨x₀ + 2, y₀ + 2, by omega, by rw [mem_sq_iff]; omega, hsq_ne⟩
        have hord' : ∀ r ∈ removed', ∀ p ∈ S', r.1 ≤ p.1 := by
          intro r hr p hp
          rw [Finset.mem_insert] at hr
          have hpS := (Finset.mem_sdiff.mp hp).1
          rcases hr with rfl | hr
          · exact (hlex p hpS).1
          · exact hord r hr p hpS
        exact exists_colliding_partition_aux T' k S' removed' hS'_card hS'_sub hrem' hdisj_rem'
          hdisj_S' hunion' hcov' hord'
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        exact ⟨removed, fun r hr => ⟨(hrem r hr).1, (hrem r hr).2.1⟩, hdisj_rem,
          by simpa using hunion⟩

private lemma exists_colliding_partition {n : ℕ} (T' : Tiling n) :
    ∃ blocks : Finset (ℤ × ℤ),
      (∀ r ∈ blocks, (r.1 + r.2 + (n + 1)) % 2 = 1 ∧ sq r.1 r.2 ⊆ AD (n + 1) \ backSlideSet T') ∧
      (∀ r₁ ∈ blocks, ∀ r₂ ∈ blocks, r₁ ≠ r₂ → Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2)) ∧
      (blocks.biUnion fun r => sq r.1 r.2) = AD (n + 1) \ backSlideSet T' := by
  exact exists_colliding_partition_aux T' (AD (n + 1) \ backSlideSet T').card
    (AD (n + 1) \ backSlideSet T') ∅ le_rfl Finset.Subset.rfl (fun _ h => by simp at h)
    (fun _ h => by simp at h) (by simp) (by simp)
    (fun c hc => exists_colliding_sq_of_not_mem_backSlideSet T'
      (Finset.mem_sdiff.mp hc).1 (Finset.mem_sdiff.mp hc).2) (fun _ h => by simp at h)

private noncomputable def unshuffledMate {n : ℕ} (T' : Tiling n) (blocks : Finset (ℤ × ℤ))
    (hblocks_eq : (blocks.biUnion fun r => sq r.1 r.2) = AD (n + 1) \ backSlideSet T') :
    ℤ × ℤ → ℤ × ℤ := fun p =>
  if hp : p ∈ backSlideSet T' then
    let p' := Classical.choose ((mem_backSlideSet_iff T' p).mp hp)
    T'.mate p' - slide n (T'.mate p') p'
  else if hp_col : p ∈ AD (n + 1) \ backSlideSet T' then
    let r := Classical.choose (Finset.mem_biUnion.mp (hblocks_eq.symm ▸ hp_col))
    if p.1 = r.1 then (r.1 + 1, p.2) else (r.1, p.2)
  else p

private lemma exists_top_of_shuffled {n : ℕ} (T' : Tiling n) :
    ∃ T : Tiling (n + 1), ShuffledRel T T' := by
  classical
  obtain ⟨blocks, hblocks_sub, hblocks_disj, hblocks_eq⟩ := exists_colliding_partition T'
  let mate := unshuffledMate T' blocks hblocks_eq
  have hcol_block : ∀ p ∈ AD (n + 1) \ backSlideSet T', ∃ r ∈ blocks, p ∈ sq r.1 r.2 := by
    intro p hp
    rwa [← hblocks_eq, Finset.mem_biUnion] at hp
  have hback_spec : ∀ p' ∈ AD n \ holeCells n T',
      mate (p' - slide n p' (T'.mate p')) = T'.mate p' - slide n (T'.mate p') p' := by
    intro p' hp'
    have hp_mem : p' - slide n p' (T'.mate p') ∈ backSlideSet T' :=
      (mem_backSlideSet_iff T' _).mpr ⟨p', hp', rfl⟩
    simp only [mate, unshuffledMate, hp_mem, ↓reduceDIte]
    have hch := Classical.choose_spec ((mem_backSlideSet_iff T' (p' - slide n p' (T'.mate p'))).mp hp_mem)
    have hinj := backSlide_injOn T' hch.1 hp' hch.2
    rw [hinj]
  have hcol_spec : ∀ r ∈ blocks, ∀ p ∈ sq r.1 r.2,
      mate p = if p.1 = r.1 then (r.1 + 1, p.2) else (r.1, p.2) := by
    intro r hr p hp
    have hp_H : p ∈ AD (n + 1) \ backSlideSet T' := (hblocks_sub r hr).2 hp
    have hp_not : p ∉ backSlideSet T' := (Finset.mem_sdiff.mp hp_H).2
    simp only [mate, unshuffledMate, hp_not, ↓reduceDIte, hp_H]
    have hch := Classical.choose_spec (Finset.mem_biUnion.mp (hblocks_eq.symm ▸ hp_H))
    have hr_eq : Classical.choose (Finset.mem_biUnion.mp (hblocks_eq.symm ▸ hp_H)) = r := by
      by_contra hne
      exact Finset.disjoint_left.mp (hblocks_disj _ hch.1 r hr hne) hch.2 hp
    rw [hr_eq]
  have hmate'_hole : ∀ p' ∈ AD n, T'.mate p' ∈ holeCells n T' → p' ∈ holeCells n T' := by
    intro p' hp'_ad hq'_hole
    simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hq'_hole ⊢
    rcases hq'_hole with ⟨⟨a, b⟩, ⟨ha, hpar, hpb⟩, hmem⟩
    refine ⟨(a, b), ⟨ha, hpar, hpb⟩, ?_⟩
    rw [← T'.mate_invol p' hp'_ad]
    exact mate_mem_sq_of_isParallel hpb hmem
  have hmate_mem : ∀ p ∈ AD (n + 1), mate p ∈ AD (n + 1) := by
    intro p hp
    by_cases hp_back : p ∈ backSlideSet T'
    · obtain ⟨p', hp', hslide⟩ := (mem_backSlideSet_iff T' p).mp hp_back
      have hm_eq : mate p = T'.mate p' - slide n (T'.mate p') p' := by
        rw [← hslide, hback_spec p' hp']
      rw [hm_eq]
      have hp'_ad := (Finset.mem_sdiff.mp hp').1
      have hq'_not_hole : T'.mate p' ∉ holeCells n T' := fun hq_hole =>
        (Finset.mem_sdiff.mp hp').2 (hmate'_hole p' hp'_ad hq_hole)
      have hmem_back := backSlide_mem_AD T' (T'.mate_mem p' hp'_ad)
      rwa [T'.mate_invol p' hp'_ad] at hmem_back
    · have hp_H : p ∈ AD (n + 1) \ backSlideSet T' := Finset.mem_sdiff.mpr ⟨hp, hp_back⟩
      obtain ⟨r, hr, hpr⟩ := hcol_block p hp_H
      rw [hcol_spec r hr p hpr]
      refine (Finset.mem_sdiff.mp ((hblocks_sub r hr).2 ?_)).1
      rw [mem_sq_iff] at hpr ⊢
      split_ifs <;> omega
  have hmate_adj : ∀ p ∈ AD (n + 1), adj p (mate p) := by
    intro p hp
    by_cases hp_back : p ∈ backSlideSet T'
    · obtain ⟨p', hp', hslide⟩ := (mem_backSlideSet_iff T' p).mp hp_back
      have hm_eq : mate p = T'.mate p' - slide n (T'.mate p') p' := by
        rw [← hslide]; exact hback_spec p' hp'
      rw [hm_eq, ← hslide]
      have hadj := T'.mate_adj p' (Finset.mem_sdiff.mp hp').1
      rw [← slide_symm n hadj]
      exact adj_sub_slide n hadj
    · have hp_H : p ∈ AD (n + 1) \ backSlideSet T' := Finset.mem_sdiff.mpr ⟨hp, hp_back⟩
      obtain ⟨r, hr, hpr⟩ := hcol_block p hp_H
      rw [hcol_spec r hr p hpr]
      rw [mem_sq_iff] at hpr
      unfold adj
      split_ifs <;> omega
  have hmate_invol : ∀ p ∈ AD (n + 1), mate (mate p) = p := by
    intro p hp
    by_cases hp_back : p ∈ backSlideSet T'
    · obtain ⟨p', hp', hslide⟩ := (mem_backSlideSet_iff T' p).mp hp_back
      have hp'_ad := (Finset.mem_sdiff.mp hp').1
      have hq'_not_hole : T'.mate p' ∉ holeCells n T' := fun hq_hole =>
        (Finset.mem_sdiff.mp hp').2 (hmate'_hole p' hp'_ad hq_hole)
      have hq' : T'.mate p' ∈ AD n \ holeCells n T' :=
        Finset.mem_sdiff.mpr ⟨T'.mate_mem p' hp'_ad, hq'_not_hole⟩
      have hs_q := hback_spec (T'.mate p') hq'
      rw [T'.mate_invol p' hp'_ad] at hs_q
      have hm_p : mate p = T'.mate p' - slide n (T'.mate p') p' := by
        rw [← hslide]; exact hback_spec p' hp'
      exact (congrArg mate hm_p).trans (hs_q.trans hslide)
    · have hp_H : p ∈ AD (n + 1) \ backSlideSet T' := Finset.mem_sdiff.mpr ⟨hp, hp_back⟩
      obtain ⟨r, hr, hpr⟩ := hcol_block p hp_H
      have hm_sq : (if p.1 = r.1 then (r.1 + 1, p.2) else (r.1, p.2)) ∈ sq r.1 r.2 := by
        rw [mem_sq_iff] at hpr ⊢
        split_ifs <;> omega
      rw [hcol_spec r hr p hpr, hcol_spec r hr _ hm_sq]
      rw [mem_sq_iff] at hpr
      split_ifs with h1 h2 <;> ext <;> dsimp only at * <;> omega
  have hmate_out : ∀ p ∉ AD (n + 1), mate p = p := by
    intro p hp_out
    have hp_not_back : p ∉ backSlideSet T' := fun hb => by
      obtain ⟨p', hp', hslide⟩ := (mem_backSlideSet_iff T' p).mp hb
      rw [← hslide] at hp_out
      exact hp_out (backSlide_mem_AD T' (Finset.mem_sdiff.mp hp').1)
    have hp_not_H : p ∉ AD (n + 1) \ backSlideSet T' := fun hH =>
      hp_out (Finset.mem_sdiff.mp hH).1
    simp [mate, unshuffledMate, hp_not_back, hp_not_H]
  let T : Tiling (n + 1) := ⟨mate, hmate_mem, hmate_adj, hmate_invol, hmate_out⟩
  refine ⟨T, ?_⟩
  · have hnot_col : ∀ p ∈ backSlideSet T', p ∉ collidingCells (n + 1) T := by
      intro x hx hxc
      simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hxc
      rcases hxc with ⟨⟨a, b⟩, ⟨⟨ha, hpar_ab, hparb⟩, hmem_ab⟩⟩
      simp only [isParallelBlock, decide_eq_true_eq] at hparb
      by_cases hab_H : sq a b ⊆ AD (n + 1) \ backSlideSet T'
      · exact (Finset.mem_sdiff.mp (hab_H hmem_ab)).2 hx
      · obtain ⟨y, hy_sq, hy_not_H⟩ := Finset.not_subset.mp hab_H
        have hy_ad : y ∈ AD (n + 1) := hparb.1 hy_sq
        have hy_back : y ∈ backSlideSet T' := by
          by_contra hy_nb
          exact hy_not_H (Finset.mem_sdiff.mpr ⟨hy_ad, hy_nb⟩)
        have hall_back : ∀ z ∈ sq a b, z ∈ backSlideSet T' := by
          intro z hz_sq
          by_contra hz_nb
          have hz_H : z ∈ AD (n + 1) \ backSlideSet T' := Finset.mem_sdiff.mpr ⟨hparb.1 hz_sq, hz_nb⟩
          obtain ⟨r, hr, hzr⟩ := hcol_block z hz_H
          have hmz_sq : mate z ∈ sq a b :=
            mate_mem_sq_of_isParallel (T := T) (by simp [isParallelBlock, T, hparb.1, hparb.2]) hz_sq
          have hmz_r : mate z ∈ sq r.1 r.2 := by
            rw [hcol_spec r hr z hzr, mem_sq_iff]
            rw [mem_sq_iff] at hzr
            split_ifs <;> omega
          have hne_mz : z ≠ mate z := by
            intro heq
            have h1 : (if z.1 = r.1 then (r.1 + 1, z.2) else (r.1, z.2)) = z := by
              rw [← hcol_spec r hr z hzr]; exact heq.symm
            rw [mem_sq_iff] at hzr
            split_ifs at h1 <;> have := congrArg Prod.fst h1 <;> dsimp only at this <;> omega
          have hr_eq : r = (a, b) := by
            have hr_par := (hblocks_sub r hr).1
            rw [mem_sq_iff] at hz_sq hzr hmz_sq hmz_r
            dsimp only at hr_par hpar_ab hz_sq hzr hmz_sq hmz_r hne_mz
            simp only [ne_eq, Prod.ext_iff] at hne_mz
            ext <;> omega
          rw [hr_eq] at hr
          exact (Finset.mem_sdiff.mp ((hblocks_sub (a, b) hr).2 hy_sq)).2 hy_back
        have hpre_pair : ∀ z ∈ sq a b,
            z + slide (n + 1) z (mate z) ∈ AD n \ holeCells n T' ∧
            T'.mate (z + slide (n + 1) z (mate z)) = mate z + slide (n + 1) z (mate z) := by
          intro z hz_sq
          obtain ⟨pz', hpz', hpz'_slide⟩ := (mem_backSlideSet_iff T' z).mp (hall_back z hz_sq)
          have hpz'_ad := (Finset.mem_sdiff.mp hpz').1
          have hmz : mate z = T'.mate pz' - slide n (T'.mate pz') pz' := by
            rw [← hpz'_slide, hback_spec pz' hpz']
          have hsz : slide (n + 1) z (mate z) = slide n pz' (T'.mate pz') := by
            rw [hmz, ← hpz'_slide, ← slide_symm n (T'.mate_adj pz' hpz'_ad),
              slide_sub_back n (T'.mate_adj pz' hpz'_ad)]
          have hadd_z : z + slide (n + 1) z (mate z) = pz' := by
            rw [hsz, ← hpz'_slide]; ext <;> simp
          rw [hadd_z]
          refine ⟨hpz', ?_⟩
          rw [hsz, hmz, slide_symm n (T'.mate_adj pz' hpz'_ad)]
          ext <;> simp
        have hba : black (n + 1) (a, b) = false := by
          simp [black, decide_eq_false_iff_not]; omega
        have hbb : black (n + 1) (a, b + 1) = true := by simp [black]; omega
        have hba1 : black (n + 1) (a + 1, b) = true := by simp [black]; omega
        rcases hparb.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hp1 := hpre_pair (a, b) (by simp [mem_sq_iff])
          have hp2 := hpre_pair (a, b + 1) (by rw [mem_sq_iff]; omega)
          have hs1 : slide (n + 1) (a, b) (mate (a, b)) = (0, 1) := by
            dsimp only [T] at h1; rw [h1]; simp [slide, hba]
          have hs2 : slide (n + 1) (a, b + 1) (mate (a, b + 1)) = (0, -1) := by
            dsimp only [T] at h2; rw [h2]; simp [slide, hbb]
          dsimp only [T] at h1 h2
          rw [hs1, h1] at hp1
          rw [hs2, h2] at hp2
          simp only [show (a, b) + (0, 1) = (a, b + 1) by ext <;> simp,
            show (a + 1, b) + (0, 1) = (a + 1, b + 1) by ext <;> simp,
            show (a, b + 1) + (0, -1) = (a, b) by ext <;> simp,
            show (a + 1, b + 1) + (0, -1) = (a + 1, b) by ext <;> simp] at hp1 hp2
          have hsq_n : sq a b ⊆ AD n := by
            intro ⟨zx, zy⟩ hz
            rw [mem_sq_iff] at hz; dsimp only at hz
            rcases (by omega : zx = a ∧ zy = b ∨ zx = a + 1 ∧ zy = b ∨
                zx = a ∧ zy = b + 1 ∨ zx = a + 1 ∧ zy = b + 1) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (Finset.mem_sdiff.mp hp2.1).1
            · rw [← hp2.2]; exact T'.mate_mem _ (Finset.mem_sdiff.mp hp2.1).1
            · exact (Finset.mem_sdiff.mp hp1.1).1
            · rw [← hp1.2]; exact T'.mate_mem _ (Finset.mem_sdiff.mp hp1.1).1
          have hp2_hole : (a, b) ∈ holeCells n T' :=
            mem_holeCells_of_parallel T' (by dsimp only at hpar_ab; omega) hsq_n (Or.inl ⟨hp2.2, hp1.2⟩) (by simp [mem_sq_iff])
          exact (Finset.mem_sdiff.mp hp2.1).2 hp2_hole
        · have hp1 := hpre_pair (a, b) (by simp [mem_sq_iff])
          have hp2 := hpre_pair (a + 1, b) (by rw [mem_sq_iff]; omega)
          have hs1 : slide (n + 1) (a, b) (mate (a, b)) = (1, 0) := by
            dsimp only [T] at h1; rw [h1]; simp [slide, hba]
          have hs2 : slide (n + 1) (a + 1, b) (mate (a + 1, b)) = (-1, 0) := by
            dsimp only [T] at h2; rw [h2]; simp [slide, hba1]
          dsimp only [T] at h1 h2
          rw [hs1, h1] at hp1
          rw [hs2, h2] at hp2
          simp only [show (a, b) + (1, 0) = (a + 1, b) by ext <;> simp,
            show (a, b + 1) + (1, 0) = (a + 1, b + 1) by ext <;> simp,
            show (a + 1, b) + (-1, 0) = (a, b) by ext <;> simp,
            show (a + 1, b + 1) + (-1, 0) = (a, b + 1) by ext <;> simp] at hp1 hp2
          have hsq_n : sq a b ⊆ AD n := by
            intro ⟨zx, zy⟩ hz
            rw [mem_sq_iff] at hz; dsimp only at hz
            rcases (by omega : zx = a ∧ zy = b ∨ zx = a + 1 ∧ zy = b ∨
                zx = a ∧ zy = b + 1 ∨ zx = a + 1 ∧ zy = b + 1) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (Finset.mem_sdiff.mp hp2.1).1
            · exact (Finset.mem_sdiff.mp hp1.1).1
            · rw [← hp2.2]; exact T'.mate_mem _ (Finset.mem_sdiff.mp hp2.1).1
            · rw [← hp1.2]; exact T'.mate_mem _ (Finset.mem_sdiff.mp hp1.1).1
          have hp2_hole : (a, b) ∈ holeCells n T' :=
            mem_holeCells_of_parallel T' (by dsimp only at hpar_ab; omega) hsq_n (Or.inr ⟨hp2.2, hp1.2⟩) (by simp [mem_sq_iff])
          exact (Finset.mem_sdiff.mp hp2.1).2 hp2_hole
    have hcol_iff : ∀ p ∈ AD (n + 1), p ∉ collidingCells (n + 1) T ↔ p ∈ backSlideSet T' := by
      intro p hp_ad
      constructor
      · intro hp_nc
        by_contra hp_nb
        obtain ⟨r, hr, hpr⟩ := hcol_block p (Finset.mem_sdiff.mpr ⟨hp_ad, hp_nb⟩)
        have hpar_r := (hblocks_sub r hr).1
        have hsq_r : sq r.1 r.2 ⊆ AD (n + 1) :=
          fun z hz => (Finset.mem_sdiff.mp ((hblocks_sub r hr).2 hz)).1
        have hpb_r : isParallelBlock (n + 1) T r.1 r.2 = true := by
          simp only [isParallelBlock, decide_eq_true_eq]
          refine ⟨hsq_r, Or.inl ⟨?_, ?_⟩⟩
          · dsimp only [T]; rw [hcol_spec r hr (r.1, r.2) (by simp [mem_sq_iff])]; simp
          · dsimp only [T]; rw [hcol_spec r hr (r.1, r.2 + 1) (by rw [mem_sq_iff]; omega)]; simp
        exact hp_nc (mem_collidingCells_of_parallel T hpar_r hsq_r
          (by simp only [isParallelBlock, decide_eq_true_eq] at hpb_r; exact hpb_r.2) hpr)
      · intro hp_b
        exact hnot_col p hp_b
    constructor
    · intro p hp
      have hp_ad := (Finset.mem_sdiff.mp hp).1
      have hp_b : p ∈ backSlideSet T' := (hcol_iff p hp_ad).mp (Finset.mem_sdiff.mp hp).2
      obtain ⟨p', hp', hslide⟩ := (mem_backSlideSet_iff T' p).mp hp_b
      have hm_eq : T.mate p = T'.mate p' - slide n (T'.mate p') p' := by
        dsimp only [T]; rw [← hslide, hback_spec p' hp']
      have hadj := T'.mate_adj p' (Finset.mem_sdiff.mp hp').1
      have hs : slide (n + 1) p (T.mate p) = slide n p' (T'.mate p') := by
        rw [hm_eq, ← hslide, ← slide_symm n hadj, slide_sub_back n hadj]
      rw [hs]
      have hadd : p + slide n p' (T'.mate p') = p' := by
        rw [← hslide]; ext <;> simp
      dsimp only
      rw [hadd]
      refine ⟨hp', ?_⟩
      rw [hm_eq, slide_symm n hadj]
      ext <;> simp
    · intro p' hp'
      have hp_b : p' - slide n p' (T'.mate p') ∈ backSlideSet T' :=
        (mem_backSlideSet_iff T' _).mpr ⟨p', hp', rfl⟩
      have hp_ad : p' - slide n p' (T'.mate p') ∈ AD (n + 1) :=
        backSlide_mem_AD T' (Finset.mem_sdiff.mp hp').1
      refine ⟨Finset.mem_sdiff.mpr ⟨hp_ad, (hcol_iff _ hp_ad).mpr hp_b⟩, ?_⟩
      dsimp only [T]
      rw [hback_spec p' hp', slide_symm n (T'.mate_adj p' (Finset.mem_sdiff.mp hp').1)]

/-- Uniqueness of a partition of a finite set `S ⊆ ℤ × ℤ` into parity-`par` `2 × 2` squares. -/
private lemma sq_partition_unique {m : ℕ} {par : ℕ} (S : Finset (ℤ × ℤ))
    (B₁ B₂ : Finset (ℤ × ℤ))
    (h1_par : ∀ r ∈ B₁, (r.1 + r.2 + m) % 2 = par)
    (h2_par : ∀ r ∈ B₂, (r.1 + r.2 + m) % 2 = par)
    (h1_disj : ∀ r₁ ∈ B₁, ∀ r₂ ∈ B₁, r₁ ≠ r₂ → Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2))
    (h2_disj : ∀ r₁ ∈ B₂, ∀ r₂ ∈ B₂, r₁ ≠ r₂ → Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2))
    (h1_eq : (B₁.biUnion fun r => sq r.1 r.2) = S)
    (h2_eq : (B₂.biUnion fun r => sq r.1 r.2) = S) :
    B₁ = B₂ := by
  suffices hsub : ∀ (A B : Finset (ℤ × ℤ)),
      (∀ r ∈ A, (r.1 + r.2 + m) % 2 = par) →
      (∀ r ∈ B, (r.1 + r.2 + m) % 2 = par) →
      (∀ r₁ ∈ A, ∀ r₂ ∈ A, r₁ ≠ r₂ → Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2)) →
      (∀ r₁ ∈ B, ∀ r₂ ∈ B, r₁ ≠ r₂ → Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2)) →
      (A.biUnion fun r => sq r.1 r.2) = (B.biUnion fun r => sq r.1 r.2) →
      A ⊆ B by
    exact Finset.Subset.antisymm (hsub B₁ B₂ h1_par h2_par h1_disj h2_disj (h1_eq.trans h2_eq.symm))
      (hsub B₂ B₁ h2_par h1_par h2_disj h1_disj (h2_eq.trans h1_eq.symm))
  intro A B hA_par hB_par hA_disj hB_disj hAB
  by_contra hnot
  obtain ⟨r₀, hr₀A, hr₀B⟩ := Finset.not_subset.mp hnot
  let D := (A \ B) ∪ (B \ A)
  have hD_ne : D.Nonempty := ⟨r₀, Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hr₀A, hr₀B⟩))⟩
  let x₀ := (D.image Prod.fst).min' (hD_ne.image Prod.fst)
  let Dx₀ := D.filter (fun p => p.1 = x₀)
  have hDx₀_ne : Dx₀.Nonempty := by
    obtain ⟨p, hp⟩ := Finset.mem_image.mp ((D.image Prod.fst).min'_mem (hD_ne.image Prod.fst))
    exact ⟨p, Finset.mem_filter.mpr ⟨hp.1, hp.2⟩⟩
  let y₀ := (Dx₀.image Prod.snd).min' (hDx₀_ne.image Prod.snd)
  have hxy_D : (x₀, y₀) ∈ D := by
    obtain ⟨⟨px, py⟩, hp_mem, hp_snd⟩ := Finset.mem_image.mp
      ((Dx₀.image Prod.snd).min'_mem (hDx₀_ne.image Prod.snd))
    have hp_filt := Finset.mem_filter.mp hp_mem
    have hx_eq : px = x₀ := hp_filt.2
    have hy_eq : py = y₀ := hp_snd
    subst hx_eq; subst hy_eq; exact hp_filt.1
  have hlex : ∀ p ∈ D, x₀ ≤ p.1 ∧ (p.1 = x₀ → y₀ ≤ p.2) := fun p hp =>
    ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp), fun hpx =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hpx⟩))⟩
  suffices hsym : ∀ (X Y : Finset (ℤ × ℤ)),
      (∀ r ∈ X, (r.1 + r.2 + m) % 2 = par) →
      (∀ r ∈ Y, (r.1 + r.2 + m) % 2 = par) →
      (∀ r₁ ∈ X, ∀ r₂ ∈ X, r₁ ≠ r₂ → Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2)) →
      (∀ r₁ ∈ Y, ∀ r₂ ∈ Y, r₁ ≠ r₂ → Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2)) →
      (X.biUnion fun r => sq r.1 r.2) = (Y.biUnion fun r => sq r.1 r.2) →
      (∀ p ∈ X \ Y, x₀ ≤ p.1 ∧ (p.1 = x₀ → y₀ ≤ p.2)) →
      (∀ p ∈ Y \ X, x₀ ≤ p.1 ∧ (p.1 = x₀ → y₀ ≤ p.2)) →
      (x₀, y₀) ∈ X → (x₀, y₀) ∉ Y → False by
    rw [Finset.mem_union] at hxy_D
    rcases hxy_D with h1 | h2
    · rw [Finset.mem_sdiff] at h1
      exact hsym A B hA_par hB_par hA_disj hB_disj hAB
        (fun p hp => hlex p (Finset.mem_union.mpr (Or.inl hp)))
        (fun p hp => hlex p (Finset.mem_union.mpr (Or.inr hp))) h1.1 h1.2
    · rw [Finset.mem_sdiff] at h2
      exact hsym B A hB_par hA_par hB_disj hA_disj hAB.symm
        (fun p hp => hlex p (Finset.mem_union.mpr (Or.inr hp)))
        (fun p hp => hlex p (Finset.mem_union.mpr (Or.inl hp))) h2.1 h2.2
  intro X Y hX_par hY_par hX_disj hY_disj hXY hlexX hlexY h_inX h_notY
  have hmem_Y : (x₀, y₀) ∈ Y.biUnion fun r => sq r.1 r.2 := by
    rw [← hXY]
    exact Finset.mem_biUnion.mpr ⟨(x₀, y₀), h_inX, by simp [mem_sq_iff]⟩
  rw [Finset.mem_biUnion] at hmem_Y
  rcases hmem_Y with ⟨⟨rx, ry⟩, hrY, hr_sq⟩
  have hr_ne : (rx, ry) ≠ (x₀, y₀) := fun heq => h_notY (heq ▸ hrY)
  have hr_par := hY_par (rx, ry) hrY
  have hx_par := hX_par (x₀, y₀) h_inX
  rw [mem_sq_iff] at hr_sq; dsimp only at hr_sq hr_par hx_par
  simp only [ne_eq, Prod.ext_iff] at hr_ne
  have hrx_lt : rx = x₀ - 1 ∧ ry = y₀ - 1 := by
    have : ¬ (rx = x₀ ∧ ry = y₀) := fun ⟨h1, h2⟩ => hr_ne ⟨h1, h2⟩
    by_cases hrxX : (rx, ry) ∈ X
    · have hdisj := hX_disj (rx, ry) hrxX (x₀, y₀) h_inX (by simp only [ne_eq, Prod.ext_iff]; exact hr_ne)
      exact False.elim (Finset.disjoint_left.mp hdisj
        (by rw [mem_sq_iff]; dsimp only; exact hr_sq : (x₀, y₀) ∈ sq (rx, ry).1 (rx, ry).2)
        (by simp [mem_sq_iff]))
    · have := hlexY (rx, ry) (Finset.mem_sdiff.mpr ⟨hrY, hrxX⟩)
      dsimp only at this
      omega
  rcases hrx_lt with ⟨rfl, rfl⟩
  have hmem_X : (x₀ - 1, y₀ - 1) ∈ X.biUnion fun r => sq r.1 r.2 := by
    rw [hXY]
    exact Finset.mem_biUnion.mpr ⟨(x₀ - 1, y₀ - 1), hrY, by simp [mem_sq_iff]⟩
  rw [Finset.mem_biUnion] at hmem_X
  rcases hmem_X with ⟨⟨sx, sy⟩, hsX, hs_sq⟩
  have hs_not_xy : (sx, sy) ≠ (x₀, y₀) := by
    rintro ⟨rfl, rfl⟩; rw [mem_sq_iff] at hs_sq; omega
  have hdisj_s := hX_disj (sx, sy) hsX (x₀, y₀) h_inX hs_not_xy
  have h_not_in_sq : (x₀, y₀) ∉ sq sx sy := fun hm =>
    Finset.disjoint_left.mp hdisj_s hm (by simp [mem_sq_iff])
  have hs_par := hX_par (sx, sy) hsX
  rw [mem_sq_iff] at hs_sq h_not_in_sq; dsimp only at hs_sq h_not_in_sq hs_par
  have hs_ne_Y : (sx, sy) ≠ (x₀ - 1, y₀ - 1) := by
    intro heq
    have hsY : (sx, sy) ∈ Y := heq ▸ hrY
    have hs_disj_r := hY_disj (sx, sy) hsY (x₀ - 1, y₀ - 1) hrY
    -- Wait: if (sx, sy) = (x₀ - 1, y₀ - 1), then (x₀ - 1, y₀ - 1) ∈ X, contradicting!
    have : (x₀ - 1, y₀ - 1) ∈ X := heq ▸ hsX
    have hdisj0 := hX_disj (x₀ - 1, y₀ - 1) this (x₀, y₀) h_inX (by simp [Prod.ext_iff])
    exact Finset.disjoint_left.mp hdisj0
      (by rw [mem_sq_iff]; omega : (x₀, y₀) ∈ sq (x₀ - 1) (y₀ - 1)) (by simp [mem_sq_iff])
  have hs_notY : (sx, sy) ∉ Y := fun hsY => by
    have hdisjY := hY_disj (sx, sy) hsY (x₀ - 1, y₀ - 1) hrY hs_ne_Y
    exact Finset.disjoint_left.mp hdisjY
      (by rw [mem_sq_iff]; exact hs_sq : (x₀ - 1, y₀ - 1) ∈ sq sx sy) (by simp [mem_sq_iff])
  have hlex_s := hlexX (sx, sy) (Finset.mem_sdiff.mpr ⟨hsX, hs_notY⟩)
  dsimp only at hlex_s
  omega

private lemma card_fiber_bot {n : ℕ} {T : Tiling (n + 1)} {T' : Tiling n}
    (hrel : ShuffledRel T T') :
    (Finset.univ.filter (fun T'' : Tiling n => ShuffledRel T T'')).card =
      2 ^ (holeBlocks n T').card := by
  classical
  have hsl_eq : AD n \ holeCells n T' = slideSet T := by
    ext p'
    constructor
    · intro hp'
      have h2 := hrel.2 p' hp'
      have hp_col : p' - slide n p' (T'.mate p') ∈ AD (n + 1) \ collidingCells (n + 1) T := h2.1
      have hadj := T'.mate_adj p' (Finset.mem_sdiff.mp hp').1
      have hm_eq := h2.2
      have h_slide : slide (n + 1) (p' - slide n p' (T'.mate p'))
          (T.mate (p' - slide n p' (T'.mate p'))) = slide n p' (T'.mate p') := by
        rw [hm_eq, slide_sub_back n hadj]
      refine (mem_slideSet_iff T p').mpr ⟨p' - slide n p' (T'.mate p'), hp_col, ?_⟩
      rw [h_slide]; ext <;> simp
    · intro hp'
      obtain ⟨p, hp, hslide⟩ := (mem_slideSet_iff T p').mp hp'
      rw [← hslide]
      exact (hrel.1 p hp).1
  have hhole_eq : holeCells n T' = AD n \ slideSet T := by
    rw [← hsl_eq]
    ext p'
    simp only [Finset.mem_sdiff]
    constructor
    · intro h
      have hp_ad : p' ∈ AD n := by
        simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at h
        rcases h with ⟨⟨a, b⟩, ⟨_, _, hpb⟩, hp⟩
        simp only [isParallelBlock, decide_eq_true_eq] at hpb
        exact hpb.1 hp
      exact ⟨hp_ad, fun ⟨_, hn⟩ => hn h⟩
    · rintro ⟨hp_ad, hn⟩
      by_contra hnot
      exact hn ⟨hp_ad, hnot⟩
  have hblocks_disj : ∀ r₁ ∈ holeBlocks n T', ∀ r₂ ∈ holeBlocks n T', r₁ ≠ r₂ →
      Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2) := by
    intro r₁ hr₁ r₂ hr₂ hne
    simp only [holeBlocks, Finset.mem_filter] at hr₁ hr₂
    exact hole_disjoint T' hr₁.2.2 hr₂.2.2 hr₁.2.1 hr₂.2.1 hne
  let mkT : (holeBlocks n T' → Bool) → Tiling n := fun f =>
    let mate' : ℤ × ℤ → ℤ × ℤ := fun p' =>
      if hp' : p' ∈ slideSet T then T'.mate p'
      else if hp'_hole : p' ∈ holeCells n T' then
        let r := Classical.choose (Finset.mem_biUnion.mp hp'_hole)
        let hr_mem := (Classical.choose_spec (Finset.mem_biUnion.mp hp'_hole)).1
        if f ⟨r, hr_mem⟩ then
          if p'.2 = r.2 then (p'.1, r.2 + 1) else (p'.1, r.2)
        else
          if p'.1 = r.1 then (r.1 + 1, p'.2) else (r.1, p'.2)
      else p'
    have hhole_spec : ∀ r (hr : r ∈ holeBlocks n T'), ∀ p' ∈ sq r.1 r.2,
        mate' p' = if f ⟨r, hr⟩ then (if p'.2 = r.2 then (p'.1, r.2 + 1) else (p'.1, r.2))
          else (if p'.1 = r.1 then (r.1 + 1, p'.2) else (r.1, p'.2)) := by
      intro r hr p' hp'
      have hp'_hole : p' ∈ holeCells n T' := Finset.mem_biUnion.mpr ⟨r, hr, hp'⟩
      have hp'_ns : p' ∉ slideSet T := by
        rw [hhole_eq] at hp'_hole; exact (Finset.mem_sdiff.mp hp'_hole).2
      simp only [mate', hp'_ns, ↓reduceDIte, hp'_hole]
      have hch := Classical.choose_spec (Finset.mem_biUnion.mp hp'_hole)
      have hr_eq : Classical.choose (Finset.mem_biUnion.mp hp'_hole) = r := by
        by_contra hne
        exact Finset.disjoint_left.mp (hblocks_disj _ hch.1 r hr hne) hch.2 hp'
      have hsub_eq : (⟨Classical.choose (Finset.mem_biUnion.mp hp'_hole), hch.1⟩ : holeBlocks n T') = ⟨r, hr⟩ :=
        Subtype.ext hr_eq
      rw [hsub_eq, hr_eq]
    have hmem : ∀ p' ∈ AD n, mate' p' ∈ AD n := by
      intro p' hp'
      by_cases hp'_s : p' ∈ slideSet T
      · simp only [mate', hp'_s, ↓reduceDIte]; exact T'.mate_mem p' hp'
      · have hp'_hole : p' ∈ holeCells n T' := by rw [hhole_eq]; exact Finset.mem_sdiff.mpr ⟨hp', hp'_s⟩
        obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp'_hole
        rw [hhole_spec r hr p' hpr]
        have hr_sub : sq r.1 r.2 ⊆ AD n := by
          simp only [holeBlocks, Finset.mem_filter, isParallelBlock, decide_eq_true_eq] at hr
          exact hr.2.2.1
        refine hr_sub ?_
        rw [mem_sq_iff] at hpr ⊢
        cases f ⟨r, hr⟩ <;> simp <;> split_ifs <;> omega
    have hadj : ∀ p' ∈ AD n, adj p' (mate' p') := by
      intro p' hp'
      by_cases hp'_s : p' ∈ slideSet T
      · simp only [mate', hp'_s, ↓reduceDIte]; exact T'.mate_adj p' hp'
      · have hp'_hole : p' ∈ holeCells n T' := by rw [hhole_eq]; exact Finset.mem_sdiff.mpr ⟨hp', hp'_s⟩
        obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp'_hole
        rw [hhole_spec r hr p' hpr]
        rw [mem_sq_iff] at hpr; unfold adj
        cases f ⟨r, hr⟩ <;> simp <;> split_ifs <;> omega
    have hinvol : ∀ p' ∈ AD n, mate' (mate' p') = p' := by
      intro p' hp'
      by_cases hp'_s : p' ∈ slideSet T
      · have hq'_s : T'.mate p' ∈ slideSet T := by
          rw [← hsl_eq] at hp'_s ⊢
          have h1 := (Finset.mem_sdiff.mp hp'_s).1
          have h2 : T'.mate p' ∉ holeCells n T' := by
            intro hq
            simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hq
            rcases hq with ⟨⟨a, b⟩, ⟨ha, hp_ab, hpb⟩, hmem_q⟩
            exact (Finset.mem_sdiff.mp hp'_s).2 (Finset.mem_biUnion.mpr ⟨(a, b),
              Finset.mem_filter.mpr ⟨ha, hp_ab, hpb⟩,
              by rw [← T'.mate_invol p' hp']; exact mate_mem_sq_of_isParallel hpb hmem_q⟩)
          exact Finset.mem_sdiff.mpr ⟨T'.mate_mem p' h1, h2⟩
        simp only [mate', hp'_s, hq'_s, ↓reduceDIte]; exact T'.mate_invol p' hp'
      · have hp'_hole : p' ∈ holeCells n T' := by rw [hhole_eq]; exact Finset.mem_sdiff.mpr ⟨hp', hp'_s⟩
        obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp'_hole
        have hm_sq : mate' p' ∈ sq r.1 r.2 := by
          rw [hhole_spec r hr p' hpr, mem_sq_iff]; rw [mem_sq_iff] at hpr
          cases f ⟨r, hr⟩ <;> simp <;> split_ifs <;> omega
        rw [hhole_spec r hr _ hm_sq, hhole_spec r hr p' hpr]
        rw [mem_sq_iff] at hpr
        cases f ⟨r, hr⟩ <;> simp <;> split_ifs <;> ext <;> dsimp only <;> omega
    have hout : ∀ p' ∉ AD n, mate' p' = p' := by
      intro p' hp'
      have hs : p' ∉ slideSet T := fun h => hp' (by rw [← hsl_eq] at h; exact (Finset.mem_sdiff.mp h).1)
      have hh : p' ∉ holeCells n T' := fun h => hp' (by rw [hhole_eq] at h; exact (Finset.mem_sdiff.mp h).1)
      simp [mate', hs, hh]
    ⟨mate', hmem, hadj, hinvol, hout⟩
  have hmk_rel : ∀ f, ShuffledRel T (mkT f) := by
    intro f
    have hhole_sub : holeCells n T' ⊆ holeCells n (mkT f) := by
      intro p' hp'
      obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp'
      have hr' := hr
      simp only [holeBlocks, Finset.mem_filter, isParallelBlock, decide_eq_true_eq] at hr
      have hsq_sub : sq r.1 r.2 ⊆ AD n := hr.2.2.1
      have hm_eq : ∀ z ∈ sq r.1 r.2, (mkT f).mate z =
          if f ⟨r, hr'⟩ then (if z.2 = r.2 then (z.1, r.2 + 1) else (z.1, r.2))
          else (if z.1 = r.1 then (r.1 + 1, z.2) else (r.1, z.2)) := by
        intro z hz
        have hz_hole : z ∈ holeCells n T' := Finset.mem_biUnion.mpr ⟨r, hr', hz⟩
        have hz_ns : z ∉ slideSet T := by rw [hhole_eq] at hz_hole; exact (Finset.mem_sdiff.mp hz_hole).2
        dsimp only [mkT]
        simp only [hz_ns, ↓reduceDIte, hz_hole]
        have hch := Classical.choose_spec (Finset.mem_biUnion.mp hz_hole)
        have hr_eq : Classical.choose (Finset.mem_biUnion.mp hz_hole) = r := by
          by_contra hne
          exact Finset.disjoint_left.mp (hblocks_disj _ hch.1 r hr' hne) hch.2 hz
        have hsub_eq : (⟨Classical.choose (Finset.mem_biUnion.mp hz_hole), hch.1⟩ : holeBlocks n T') = ⟨r, hr'⟩ :=
          Subtype.ext hr_eq
        rw [hsub_eq, hr_eq]
      have hpar_mk : (mkT f).mate (r.1, r.2) = (r.1 + 1, r.2) ∧ (mkT f).mate (r.1, r.2 + 1) = (r.1 + 1, r.2 + 1) ∨
          (mkT f).mate (r.1, r.2) = (r.1, r.2 + 1) ∧ (mkT f).mate (r.1 + 1, r.2) = (r.1 + 1, r.2 + 1) := by
        cases hfr : f ⟨r, hr'⟩
        · refine Or.inl ⟨?_, ?_⟩
          · rw [hm_eq (r.1, r.2) (by simp [mem_sq_iff]), hfr]; simp
          · rw [hm_eq (r.1, r.2 + 1) (by rw [mem_sq_iff]; omega), hfr]; simp
        · refine Or.inr ⟨?_, ?_⟩
          · rw [hm_eq (r.1, r.2) (by simp [mem_sq_iff]), hfr]; simp
          · rw [hm_eq (r.1 + 1, r.2) (by rw [mem_sq_iff]; omega), hfr]; simp
      exact mem_holeCells_of_parallel (mkT f) hr.2.1 hsq_sub hpar_mk hpr
    have hhole_eq_mk : holeCells n (mkT f) = holeCells n T' := by
      refine Finset.Subset.antisymm ?_ hhole_sub
      intro p' hp'
      by_contra hnp'
      have hp'_ad : p' ∈ AD n := by
        simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hp'
        rcases hp' with ⟨⟨a, b⟩, ⟨_, _, hpb⟩, hp⟩
        simp only [isParallelBlock, decide_eq_true_eq] at hpb
        exact hpb.1 hp
      have hp'_s : p' ∈ slideSet T := by rw [← hsl_eq]; exact Finset.mem_sdiff.mpr ⟨hp'_ad, hnp'⟩
      simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hp'
      rcases hp' with ⟨⟨a, b⟩, ⟨ha, hpar_ab, hpb⟩, hmem_ab⟩
      simp only [isParallelBlock, decide_eq_true_eq] at hpb
      have hall_s : ∀ z ∈ sq a b, z ∈ slideSet T := by
        intro z hz
        by_contra hz_ns
        have hz_hole : z ∈ holeCells n T' := by
          rw [hhole_eq]; exact Finset.mem_sdiff.mpr ⟨hpb.1 hz, hz_ns⟩
        obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz_hole
        have hmz_sq : (mkT f).mate z ∈ sq a b :=
          mate_mem_sq_of_isParallel (by simp [isParallelBlock, hpb.1, hpb.2]) hz
        have hmz_r : (mkT f).mate z ∈ sq r.1 r.2 := by
          dsimp only [mkT]
          simp only [hz_ns, ↓reduceDIte, hz_hole]
          have hch := Classical.choose_spec (Finset.mem_biUnion.mp hz_hole)
          have hr_eq : Classical.choose (Finset.mem_biUnion.mp hz_hole) = r := by
            by_contra hne
            exact Finset.disjoint_left.mp (hblocks_disj _ hch.1 r hr hne) hch.2 hzr
          have hsub_eq : (⟨Classical.choose (Finset.mem_biUnion.mp hz_hole), hch.1⟩ : holeBlocks n T') = ⟨r, hr⟩ :=
            Subtype.ext hr_eq
          rw [hsub_eq, hr_eq, mem_sq_iff]; rw [mem_sq_iff] at hzr
          cases f ⟨r, hr⟩ <;> simp <;> split_ifs <;> omega
        have hne_z : z ≠ (mkT f).mate z := fun heq => by
          have := (mkT f).mate_adj z (hpb.1 hz)
          rw [← heq] at this; simp [adj] at this
        have hr_ab : r = (a, b) := by
          have hr_par := (Finset.mem_filter.mp hr).2.1
          rw [mem_sq_iff] at hz hzr hmz_sq hmz_r
          simp only [ne_eq, Prod.ext_iff] at hne_z
          ext <;> omega
        rw [hr_ab] at hr
        have hp'_hole : p' ∈ holeCells n T' := Finset.mem_biUnion.mpr ⟨(a, b), hr, hmem_ab⟩
        exact hnp' hp'_hole
      have hm_eq_T' : ∀ z ∈ sq a b, (mkT f).mate z = T'.mate z := fun z hz => by
        dsimp only [mkT]; simp [hall_s z hz]
      have hpb_T' : isParallelBlock n T' a b = true := by
        simp only [isParallelBlock, decide_eq_true_eq]
        refine ⟨hpb.1, ?_⟩
        rcases hpb.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by rw [← hm_eq_T' _ (by simp [mem_sq_iff])]; exact h1,
            by rw [← hm_eq_T' _ (by rw [mem_sq_iff]; omega)]; exact h2⟩
        · exact Or.inr ⟨by rw [← hm_eq_T' _ (by simp [mem_sq_iff])]; exact h1,
            by rw [← hm_eq_T' _ (by rw [mem_sq_iff]; omega)]; exact h2⟩
      exact hnp' (mem_holeCells_of_parallel T' hpar_ab hpb.1
        (by simp only [isParallelBlock, decide_eq_true_eq] at hpb_T'; exact hpb_T'.2) hmem_ab)
    constructor
    · intro p hp
      have h1 := hrel.1 p hp
      have hp_s : p + slide (n + 1) p (T.mate p) ∈ slideSet T :=
        (mem_slideSet_iff T _).mpr ⟨p, hp, rfl⟩
      have h_not_hole : p + slide (n + 1) p (T.mate p) ∉ holeCells n (mkT f) := by
        rw [hhole_eq_mk]; exact (Finset.mem_sdiff.mp h1.1).2
      refine ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1.1).1, h_not_hole⟩, ?_⟩
      dsimp only [mkT]; simp [hp_s, h1.2]
    · intro p' hp'
      have hp'_old : p' ∈ AD n \ holeCells n T' := by rwa [← hhole_eq_mk]
      have hp'_s : p' ∈ slideSet T := by rwa [← hsl_eq]
      have h2 := hrel.2 p' hp'_old
      have hm_p' : (mkT f).mate p' = T'.mate p' := by dsimp only [mkT]; simp [hp'_s]
      rw [hm_p']
      exact ⟨h2.1, h2.2⟩
  have hmk_inj : Function.Injective mkT := by
    intro f g hfg
    ext r
    by_contra hne
    have hr := r.2
    have hmem_s : (r.1.1, r.1.2) ∈ holeCells n T' :=
      Finset.mem_biUnion.mpr ⟨r.1, hr, by simp [mem_sq_iff]⟩
    have hns : (r.1.1, r.1.2) ∉ slideSet T := by
      rw [hhole_eq] at hmem_s; exact (Finset.mem_sdiff.mp hmem_s).2
    have hch := Classical.choose_spec (Finset.mem_biUnion.mp hmem_s)
    have hr_eq : Classical.choose (Finset.mem_biUnion.mp hmem_s) = r.1 := by
      by_contra hne_r
      exact Finset.disjoint_left.mp (hblocks_disj _ hch.1 r.1 hr hne_r) hch.2 (by simp [mem_sq_iff])
    have hval : ∀ h : holeBlocks n T' → Bool,
        (mkT h).mate (r.1.1, r.1.2) = if h r then (r.1.1, r.1.2 + 1) else (r.1.1 + 1, r.1.2) := by
      intro h
      dsimp only [mkT]
      simp only [hns, ↓reduceDIte, hmem_s]
      rw [show (⟨Classical.choose (Finset.mem_biUnion.mp hmem_s), hch.1⟩ : holeBlocks n T') = r from
        Subtype.ext hr_eq, hr_eq]
      simp only [↓reduceIte]
    have heq := congrArg (fun X : Tiling n => X.mate (r.1.1, r.1.2)) hfg
    rw [hval f, hval g] at heq
    cases hf : f r <;> cases hg : g r
    · exact hne (hf.trans hg.symm)
    · rw [hf, hg] at heq; simp [Prod.ext_iff] at heq
    · rw [hf, hg] at heq; simp [Prod.ext_iff] at heq
    · exact hne (hf.trans hg.symm)
  have hcard : (Finset.univ.filter (fun T'' : Tiling n => ShuffledRel T T'')).card =
      Fintype.card (holeBlocks n T' → Bool) := by
    rw [← Finset.card_univ (α := holeBlocks n T' → Bool)]
    refine (Finset.card_bij (fun f _ => mkT f)
      (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_rel f⟩)
      (fun f _ g _ hfg => hmk_inj hfg) ?_).symm
    ·   intro T'' hT''
        have hrel'' : ShuffledRel T T'' := (Finset.mem_filter.mp hT'').2
        have hsl_eq'' : AD n \ holeCells n T'' = slideSet T := by
          ext p'
          constructor
          · intro hp'
            have h2 := hrel''.2 p' hp'
            have hadj := T''.mate_adj p' (Finset.mem_sdiff.mp hp').1
            have h_slide : slide (n + 1) (p' - slide n p' (T''.mate p'))
                (T.mate (p' - slide n p' (T''.mate p'))) = slide n p' (T''.mate p') := by
              rw [h2.2, slide_sub_back n hadj]
            refine (mem_slideSet_iff T p').mpr ⟨p' - slide n p' (T''.mate p'), h2.1, ?_⟩
            rw [h_slide]; ext <;> simp
          · intro hp'
            obtain ⟨p, hp, hslide⟩ := (mem_slideSet_iff T p').mp hp'
            rw [← hslide]; exact (hrel''.1 p hp).1
        have hhole_eq'' : holeCells n T'' = holeCells n T' := by
          have h1 : AD n \ holeCells n T'' = AD n \ holeCells n T' := hsl_eq''.trans hsl_eq.symm
          ext p'
          constructor
          · intro hp'
            have hp_ad : p' ∈ AD n := by
              simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hp'
              rcases hp' with ⟨⟨a, b⟩, ⟨_, _, hpb⟩, hp⟩
              simp only [isParallelBlock, decide_eq_true_eq] at hpb; exact hpb.1 hp
            by_contra hnot
            have : p' ∈ AD n \ holeCells n T' := Finset.mem_sdiff.mpr ⟨hp_ad, hnot⟩
            rw [← h1] at this
            exact (Finset.mem_sdiff.mp this).2 hp'
          · intro hp'
            have hp_ad : p' ∈ AD n := by
              simp only [holeCells, Finset.mem_biUnion, holeBlocks, Finset.mem_filter] at hp'
              rcases hp' with ⟨⟨a, b⟩, ⟨_, _, hpb⟩, hp⟩
              simp only [isParallelBlock, decide_eq_true_eq] at hpb; exact hpb.1 hp
            by_contra hnot
            have : p' ∈ AD n \ holeCells n T'' := Finset.mem_sdiff.mpr ⟨hp_ad, hnot⟩
            rw [h1] at this
            exact (Finset.mem_sdiff.mp this).2 hp'
        have hblocks_eq'' : holeBlocks n T'' = holeBlocks n T' := by
          refine sq_partition_unique (m := n) (par := 0) (holeCells n T') (holeBlocks n T'')
            (holeBlocks n T')
            (fun r hr => (Finset.mem_filter.mp hr).2.1)
            (fun r hr => (Finset.mem_filter.mp hr).2.1)
            (fun r₁ hr₁ r₂ hr₂ hne => by
              simp only [holeBlocks, Finset.mem_filter] at hr₁ hr₂
              exact hole_disjoint T'' hr₁.2.2 hr₂.2.2 hr₁.2.1 hr₂.2.1 hne)
            hblocks_disj hhole_eq'' rfl
        let f : holeBlocks n T' → Bool := fun r =>
          decide (T''.mate (r.1.1, r.1.2) = (r.1.1, r.1.2 + 1))
        refine ⟨f, Finset.mem_univ _, ?_⟩
        have hm_eq : (mkT f).mate = T''.mate := funext fun p' => by
          by_cases hp'_ad : p' ∈ AD n
          · by_cases hp'_s : p' ∈ slideSet T
            · have hp'_old : p' ∈ AD n \ holeCells n T' := by rwa [hsl_eq]
              have hp'_new : p' ∈ AD n \ holeCells n T'' := by rwa [hsl_eq'']
              obtain ⟨p, hp, hslide⟩ := (mem_slideSet_iff T p').mp hp'_s
              have h1 := (hrel.1 p hp).2
              have h2 := (hrel''.1 p hp).2
              dsimp only [mkT]
              simp only [hp'_s, ↓reduceDIte]
              rw [← hslide, h1, h2]
            · have hp'_hole : p' ∈ holeCells n T' := by
                rw [hhole_eq]; exact Finset.mem_sdiff.mpr ⟨hp'_ad, hp'_s⟩
              obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp'_hole
              have hr'' : r ∈ holeBlocks n T'' := hblocks_eq'' ▸ hr
              simp only [holeBlocks, Finset.mem_filter, isParallelBlock, decide_eq_true_eq] at hr''
              dsimp only [mkT]
              simp only [hp'_s, ↓reduceDIte, hp'_hole]
              have hch := Classical.choose_spec (Finset.mem_biUnion.mp hp'_hole)
              have hr_eq : Classical.choose (Finset.mem_biUnion.mp hp'_hole) = r := by
                by_contra hne
                exact Finset.disjoint_left.mp (hblocks_disj _ hch.1 r hr hne) hch.2 hpr
              rw [show (⟨Classical.choose (Finset.mem_biUnion.mp hp'_hole), hch.1⟩ :
                  holeBlocks n T') = ⟨r, hr⟩ from Subtype.ext hr_eq, hr_eq]
              rcases hr''.2.2.2 with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
              · have hf_r : f ⟨r, hr⟩ = false := by
                  simp [f, hm1, Prod.ext_iff]
                rw [hf_r]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hm1' : T''.mate (r.1 + 1, r.2) = (r.1, r.2) := by
                  have h := congrArg T''.mate hm1
                  rw [T''.mate_invol _ (hr''.2.2.1 (by simp [mem_sq_iff]))] at h; exact h.symm
                have hm2' : T''.mate (r.1 + 1, r.2 + 1) = (r.1, r.2 + 1) := by
                  have h := congrArg T''.mate hm2
                  rw [T''.mate_invol _ (hr''.2.2.1 (by rw [mem_sq_iff]; omega))] at h; exact h.symm
                rw [mem_sq_iff] at hpr
                rcases (by omega : p'.1 = r.1 ∧ p'.2 = r.2 ∨ p'.1 = r.1 ∧ p'.2 = r.2 + 1 ∨
                    p'.1 = r.1 + 1 ∧ p'.2 = r.2 ∨ p'.1 = r.1 + 1 ∧ p'.2 = r.2 + 1) with
                  ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                · have hp_eq : p' = (p'.1, p'.2) := rfl
                  rw [hp_eq, h1, h2]; simp [hm1, hm2, hm1', hm2']
              · have hf_r : f ⟨r, hr⟩ = true := by
                  simp [f, hm1]
                rw [hf_r]; simp only [↓reduceIte]
                have hm1' : T''.mate (r.1, r.2 + 1) = (r.1, r.2) := by
                  have h := congrArg T''.mate hm1
                  rw [T''.mate_invol _ (hr''.2.2.1 (by simp [mem_sq_iff]))] at h; exact h.symm
                have hm2' : T''.mate (r.1 + 1, r.2 + 1) = (r.1 + 1, r.2) := by
                  have h := congrArg T''.mate hm2
                  rw [T''.mate_invol _ (hr''.2.2.1 (by rw [mem_sq_iff]; omega))] at h; exact h.symm
                rw [mem_sq_iff] at hpr
                rcases (by omega : p'.1 = r.1 ∧ p'.2 = r.2 ∨ p'.1 = r.1 ∧ p'.2 = r.2 + 1 ∨
                    p'.1 = r.1 + 1 ∧ p'.2 = r.2 ∨ p'.1 = r.1 + 1 ∧ p'.2 = r.2 + 1) with
                  ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                · have hp_eq : p' = (p'.1, p'.2) := rfl
                  rw [hp_eq, h1, h2]; simp [hm1, hm2, hm1', hm2']
          · rw [(mkT f).mate_out p' hp'_ad, T''.mate_out p' hp'_ad]
        exact Tiling.ext hm_eq
  rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

private lemma card_fiber_top {n : ℕ} {T : Tiling (n + 1)} {T' : Tiling n}
    (hrel : ShuffledRel T T') :
    (Finset.univ.filter (fun T₁ : Tiling (n + 1) => ShuffledRel T₁ T')).card =
      2 ^ (collidingBlocks (n + 1) T).card := by
  classical
  have hbs_eq : AD (n + 1) \ collidingCells (n + 1) T = backSlideSet T' := by
    ext p
    constructor
    · intro hp
      have h1 := hrel.1 p hp
      have hadj := T.mate_adj p (Finset.mem_sdiff.mp hp).1
      have h_slide : slide n (p + slide (n + 1) p (T.mate p))
          (T'.mate (p + slide (n + 1) p (T.mate p))) = slide (n + 1) p (T.mate p) := by
        rw [h1.2, slide_back n hadj]
      refine (mem_backSlideSet_iff T' p).mpr ⟨p + slide (n + 1) p (T.mate p), h1.1, ?_⟩
      rw [h_slide]; ext <;> simp
    · intro hp
      obtain ⟨p', hp', hslide⟩ := (mem_backSlideSet_iff T' p).mp hp
      rw [← hslide]
      exact (hrel.2 p' hp').1
  have hcol_eq : collidingCells (n + 1) T = AD (n + 1) \ backSlideSet T' := by
    rw [← hbs_eq]
    ext p
    simp only [Finset.mem_sdiff]
    constructor
    · intro h
      have hp_ad : p ∈ AD (n + 1) := by
        simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at h
        rcases h with ⟨⟨a, b⟩, ⟨_, _, hpb⟩, hp⟩
        simp only [isParallelBlock, decide_eq_true_eq] at hpb
        exact hpb.1 hp
      exact ⟨hp_ad, fun ⟨_, hn⟩ => hn h⟩
    · rintro ⟨hp_ad, hn⟩
      by_contra hnot
      exact hn ⟨hp_ad, hnot⟩
  have hblocks_disj : ∀ r₁ ∈ collidingBlocks (n + 1) T, ∀ r₂ ∈ collidingBlocks (n + 1) T,
      r₁ ≠ r₂ → Disjoint (sq r₁.1 r₁.2) (sq r₂.1 r₂.2) := by
    intro r₁ hr₁ r₂ hr₂ hne
    simp only [collidingBlocks, Finset.mem_filter] at hr₁ hr₂
    exact colliding_disjoint T hr₁.2.2 hr₂.2.2 hr₁.2.1 hr₂.2.1 hne
  let mkT : (collidingBlocks (n + 1) T → Bool) → Tiling (n + 1) := fun f =>
    let mate : ℤ × ℤ → ℤ × ℤ := fun p =>
      if hp : p ∈ backSlideSet T' then T.mate p
      else if hp_col : p ∈ collidingCells (n + 1) T then
        let r := Classical.choose (Finset.mem_biUnion.mp hp_col)
        let hr_mem := (Classical.choose_spec (Finset.mem_biUnion.mp hp_col)).1
        if f ⟨r, hr_mem⟩ then
          if p.2 = r.2 then (p.1, r.2 + 1) else (p.1, r.2)
        else
          if p.1 = r.1 then (r.1 + 1, p.2) else (r.1, p.2)
      else p
    have hcol_spec : ∀ r (hr : r ∈ collidingBlocks (n + 1) T), ∀ p ∈ sq r.1 r.2,
        mate p = if f ⟨r, hr⟩ then (if p.2 = r.2 then (p.1, r.2 + 1) else (p.1, r.2))
          else (if p.1 = r.1 then (r.1 + 1, p.2) else (r.1, p.2)) := by
      intro r hr p hp
      have hp_col : p ∈ collidingCells (n + 1) T := Finset.mem_biUnion.mpr ⟨r, hr, hp⟩
      have hp_nb : p ∉ backSlideSet T' := by
        rw [hcol_eq] at hp_col; exact (Finset.mem_sdiff.mp hp_col).2
      simp only [mate, hp_nb, ↓reduceDIte, hp_col]
      have hch := Classical.choose_spec (Finset.mem_biUnion.mp hp_col)
      have hr_eq : Classical.choose (Finset.mem_biUnion.mp hp_col) = r := by
        by_contra hne
        exact Finset.disjoint_left.mp (hblocks_disj _ hch.1 r hr hne) hch.2 hp
      have hsub_eq : (⟨Classical.choose (Finset.mem_biUnion.mp hp_col), hch.1⟩ :
          collidingBlocks (n + 1) T) = ⟨r, hr⟩ := Subtype.ext hr_eq
      rw [hsub_eq, hr_eq]
    have hmem : ∀ p ∈ AD (n + 1), mate p ∈ AD (n + 1) := by
      intro p hp
      by_cases hp_b : p ∈ backSlideSet T'
      · simp only [mate, hp_b, ↓reduceDIte]; exact T.mate_mem p hp
      · have hp_col : p ∈ collidingCells (n + 1) T := by
          rw [hcol_eq]; exact Finset.mem_sdiff.mpr ⟨hp, hp_b⟩
        obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp_col
        rw [hcol_spec r hr p hpr]
        have hr_sub : sq r.1 r.2 ⊆ AD (n + 1) := by
          simp only [collidingBlocks, Finset.mem_filter, isParallelBlock, decide_eq_true_eq] at hr
          exact hr.2.2.1
        refine hr_sub ?_
        rw [mem_sq_iff] at hpr ⊢
        cases f ⟨r, hr⟩ <;> simp <;> split_ifs <;> omega
    have hadj : ∀ p ∈ AD (n + 1), adj p (mate p) := by
      intro p hp
      by_cases hp_b : p ∈ backSlideSet T'
      · simp only [mate, hp_b, ↓reduceDIte]; exact T.mate_adj p hp
      · have hp_col : p ∈ collidingCells (n + 1) T := by
          rw [hcol_eq]; exact Finset.mem_sdiff.mpr ⟨hp, hp_b⟩
        obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp_col
        rw [hcol_spec r hr p hpr]
        rw [mem_sq_iff] at hpr; unfold adj
        cases f ⟨r, hr⟩ <;> simp <;> split_ifs <;> omega
    have hinvol : ∀ p ∈ AD (n + 1), mate (mate p) = p := by
      intro p hp
      by_cases hp_b : p ∈ backSlideSet T'
      · have hq_b : T.mate p ∈ backSlideSet T' := by
          rw [← hbs_eq] at hp_b ⊢
          have h1 := (Finset.mem_sdiff.mp hp_b).1
          have h2 : T.mate p ∉ collidingCells (n + 1) T := by
            intro hq
            simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hq
            rcases hq with ⟨⟨a, b⟩, ⟨ha, hp_ab, hpb⟩, hmem_q⟩
            exact (Finset.mem_sdiff.mp hp_b).2 (Finset.mem_biUnion.mpr ⟨(a, b),
              Finset.mem_filter.mpr ⟨ha, hp_ab, hpb⟩,
              by rw [← T.mate_invol p hp]; exact mate_mem_sq_of_isParallel hpb hmem_q⟩)
          exact Finset.mem_sdiff.mpr ⟨T.mate_mem p h1, h2⟩
        simp only [mate, hp_b, hq_b, ↓reduceDIte]; exact T.mate_invol p hp
      · have hp_col : p ∈ collidingCells (n + 1) T := by
          rw [hcol_eq]; exact Finset.mem_sdiff.mpr ⟨hp, hp_b⟩
        obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp_col
        have hm_sq : mate p ∈ sq r.1 r.2 := by
          rw [hcol_spec r hr p hpr, mem_sq_iff]; rw [mem_sq_iff] at hpr
          cases f ⟨r, hr⟩ <;> simp <;> split_ifs <;> omega
        rw [hcol_spec r hr _ hm_sq, hcol_spec r hr p hpr]
        rw [mem_sq_iff] at hpr
        cases f ⟨r, hr⟩ <;> simp <;> split_ifs <;> ext <;> dsimp only <;> omega
    have hout : ∀ p ∉ AD (n + 1), mate p = p := by
      intro p hp
      have hb : p ∉ backSlideSet T' := fun h => hp (by rw [← hbs_eq] at h; exact (Finset.mem_sdiff.mp h).1)
      have hc : p ∉ collidingCells (n + 1) T := fun h => hp (by rw [hcol_eq] at h; exact (Finset.mem_sdiff.mp h).1)
      simp [mate, hb, hc]
    ⟨mate, hmem, hadj, hinvol, hout⟩
  have hmk_rel : ∀ f, ShuffledRel (mkT f) T' := by
    intro f
    have hcol_sub : collidingCells (n + 1) T ⊆ collidingCells (n + 1) (mkT f) := by
      intro p hp
      obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp
      have hr' := hr
      simp only [collidingBlocks, Finset.mem_filter, isParallelBlock, decide_eq_true_eq] at hr
      have hsq_sub : sq r.1 r.2 ⊆ AD (n + 1) := hr.2.2.1
      have hm_eq : ∀ z ∈ sq r.1 r.2, (mkT f).mate z =
          if f ⟨r, hr'⟩ then (if z.2 = r.2 then (z.1, r.2 + 1) else (z.1, r.2))
          else (if z.1 = r.1 then (r.1 + 1, z.2) else (r.1, z.2)) := by
        intro z hz
        have hz_col : z ∈ collidingCells (n + 1) T := Finset.mem_biUnion.mpr ⟨r, hr', hz⟩
        have hz_nb : z ∉ backSlideSet T' := by rw [hcol_eq] at hz_col; exact (Finset.mem_sdiff.mp hz_col).2
        dsimp only [mkT]
        simp only [hz_nb, ↓reduceDIte, hz_col]
        have hch := Classical.choose_spec (Finset.mem_biUnion.mp hz_col)
        have hr_eq : Classical.choose (Finset.mem_biUnion.mp hz_col) = r := by
          by_contra hne
          exact Finset.disjoint_left.mp (hblocks_disj _ hch.1 r hr' hne) hch.2 hz
        have hsub_eq : (⟨Classical.choose (Finset.mem_biUnion.mp hz_col), hch.1⟩ :
            collidingBlocks (n + 1) T) = ⟨r, hr'⟩ := Subtype.ext hr_eq
        rw [hsub_eq, hr_eq]
      have hpar_mk : (mkT f).mate (r.1, r.2) = (r.1 + 1, r.2) ∧ (mkT f).mate (r.1, r.2 + 1) = (r.1 + 1, r.2 + 1) ∨
          (mkT f).mate (r.1, r.2) = (r.1, r.2 + 1) ∧ (mkT f).mate (r.1 + 1, r.2) = (r.1 + 1, r.2 + 1) := by
        cases hfr : f ⟨r, hr'⟩
        · refine Or.inl ⟨?_, ?_⟩
          · rw [hm_eq (r.1, r.2) (by simp [mem_sq_iff]), hfr]; simp
          · rw [hm_eq (r.1, r.2 + 1) (by rw [mem_sq_iff]; omega), hfr]; simp
        · refine Or.inr ⟨?_, ?_⟩
          · rw [hm_eq (r.1, r.2) (by simp [mem_sq_iff]), hfr]; simp
          · rw [hm_eq (r.1 + 1, r.2) (by rw [mem_sq_iff]; omega), hfr]; simp
      exact mem_collidingCells_of_parallel (mkT f) hr.2.1 hsq_sub hpar_mk hpr
    have hcol_eq_mk : collidingCells (n + 1) (mkT f) = collidingCells (n + 1) T := by
      refine Finset.Subset.antisymm ?_ hcol_sub
      intro p hp
      by_contra hnp
      have hp_ad : p ∈ AD (n + 1) := by
        simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hp
        rcases hp with ⟨⟨a, b⟩, ⟨_, _, hpb⟩, hp⟩
        simp only [isParallelBlock, decide_eq_true_eq] at hpb; exact hpb.1 hp
      have hp_b : p ∈ backSlideSet T' := by rw [← hbs_eq]; exact Finset.mem_sdiff.mpr ⟨hp_ad, hnp⟩
      simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hp
      rcases hp with ⟨⟨a, b⟩, ⟨ha, hpar_ab, hpb⟩, hmem_ab⟩
      simp only [isParallelBlock, decide_eq_true_eq] at hpb
      have hall_b : ∀ z ∈ sq a b, z ∈ backSlideSet T' := by
        intro z hz
        by_contra hz_nb
        have hz_col : z ∈ collidingCells (n + 1) T := by
          rw [hcol_eq]; exact Finset.mem_sdiff.mpr ⟨hpb.1 hz, hz_nb⟩
        obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz_col
        have hmz_sq : (mkT f).mate z ∈ sq a b :=
          mate_mem_sq_of_isParallel (by simp [isParallelBlock, hpb.1, hpb.2]) hz
        have hmz_r : (mkT f).mate z ∈ sq r.1 r.2 := by
          dsimp only [mkT]
          simp only [hz_nb, ↓reduceDIte, hz_col]
          have hch := Classical.choose_spec (Finset.mem_biUnion.mp hz_col)
          have hr_eq : Classical.choose (Finset.mem_biUnion.mp hz_col) = r := by
            by_contra hne
            exact Finset.disjoint_left.mp (hblocks_disj _ hch.1 r hr hne) hch.2 hzr
          have hsub_eq : (⟨Classical.choose (Finset.mem_biUnion.mp hz_col), hch.1⟩ :
              collidingBlocks (n + 1) T) = ⟨r, hr⟩ := Subtype.ext hr_eq
          rw [hsub_eq, hr_eq, mem_sq_iff]; rw [mem_sq_iff] at hzr
          cases f ⟨r, hr⟩ <;> simp <;> split_ifs <;> omega
        have hne_z : z ≠ (mkT f).mate z := fun heq => by
          have := (mkT f).mate_adj z (hpb.1 hz)
          rw [← heq] at this; simp [adj] at this
        have hr_ab : r = (a, b) := by
          have hr_par := (Finset.mem_filter.mp hr).2.1
          rw [mem_sq_iff] at hz hzr hmz_sq hmz_r
          simp only [ne_eq, Prod.ext_iff] at hne_z
          ext <;> omega
        rw [hr_ab] at hr
        exact hnp (Finset.mem_biUnion.mpr ⟨(a, b), hr, hmem_ab⟩)
      have hm_eq_T : ∀ z ∈ sq a b, (mkT f).mate z = T.mate z := fun z hz => by
        dsimp only [mkT]; simp [hall_b z hz]
      have hpb_T : isParallelBlock (n + 1) T a b = true := by
        simp only [isParallelBlock, decide_eq_true_eq]
        refine ⟨hpb.1, ?_⟩
        rcases hpb.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by rw [← hm_eq_T _ (by simp [mem_sq_iff])]; exact h1,
            by rw [← hm_eq_T _ (by rw [mem_sq_iff]; omega)]; exact h2⟩
        · exact Or.inr ⟨by rw [← hm_eq_T _ (by simp [mem_sq_iff])]; exact h1,
            by rw [← hm_eq_T _ (by rw [mem_sq_iff]; omega)]; exact h2⟩
      exact hnp (mem_collidingCells_of_parallel T hpar_ab hpb.1
        (by simp only [isParallelBlock, decide_eq_true_eq] at hpb_T; exact hpb_T.2) hmem_ab)
    constructor
    · intro p hp
      have hp_old : p ∈ AD (n + 1) \ collidingCells (n + 1) T := by rwa [← hcol_eq_mk]
      have hp_b : p ∈ backSlideSet T' := by rwa [← hbs_eq]
      have h1 := hrel.1 p hp_old
      have hm_p : (mkT f).mate p = T.mate p := by dsimp only [mkT]; simp [hp_b]
      rw [hm_p]
      exact ⟨h1.1, h1.2⟩
    · intro p' hp'
      have h2 := hrel.2 p' hp'
      have hp_b : p' - slide n p' (T'.mate p') ∈ backSlideSet T' :=
        (mem_backSlideSet_iff T' _).mpr ⟨p', hp', rfl⟩
      have h_not_col : p' - slide n p' (T'.mate p') ∉ collidingCells (n + 1) (mkT f) := by
        rw [hcol_eq_mk]; exact (Finset.mem_sdiff.mp h2.1).2
      refine ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h2.1).1, h_not_col⟩, ?_⟩
      dsimp only [mkT]; simp [hp_b, h2.2]
  have hmk_inj : Function.Injective mkT := by
    intro f g hfg
    ext r
    by_contra hne
    have hr := r.2
    have hmem_c : (r.1.1, r.1.2) ∈ collidingCells (n + 1) T :=
      Finset.mem_biUnion.mpr ⟨r.1, hr, by simp [mem_sq_iff]⟩
    have hnb : (r.1.1, r.1.2) ∉ backSlideSet T' := by
      rw [hcol_eq] at hmem_c; exact (Finset.mem_sdiff.mp hmem_c).2
    have hch := Classical.choose_spec (Finset.mem_biUnion.mp hmem_c)
    have hr_eq : Classical.choose (Finset.mem_biUnion.mp hmem_c) = r.1 := by
      by_contra hne_r
      exact Finset.disjoint_left.mp (hblocks_disj _ hch.1 r.1 hr hne_r) hch.2 (by simp [mem_sq_iff])
    have hval : ∀ h : collidingBlocks (n + 1) T → Bool,
        (mkT h).mate (r.1.1, r.1.2) = if h r then (r.1.1, r.1.2 + 1) else (r.1.1 + 1, r.1.2) := by
      intro h
      dsimp only [mkT]
      simp only [hnb, ↓reduceDIte, hmem_c]
      rw [show (⟨Classical.choose (Finset.mem_biUnion.mp hmem_c), hch.1⟩ :
          collidingBlocks (n + 1) T) = r from Subtype.ext hr_eq, hr_eq]
      simp only [↓reduceIte]
    have heq := congrArg (fun X : Tiling (n + 1) => X.mate (r.1.1, r.1.2)) hfg
    rw [hval f, hval g] at heq
    cases hf : f r <;> cases hg : g r
    · exact hne (hf.trans hg.symm)
    · rw [hf, hg] at heq; simp [Prod.ext_iff] at heq
    · rw [hf, hg] at heq; simp [Prod.ext_iff] at heq
    · exact hne (hf.trans hg.symm)
  have hcard : (Finset.univ.filter (fun T₁ : Tiling (n + 1) => ShuffledRel T₁ T')).card =
      Fintype.card (collidingBlocks (n + 1) T → Bool) := by
    rw [← Finset.card_univ (α := collidingBlocks (n + 1) T → Bool)]
    refine (Finset.card_bij (fun f _ => mkT f)
      (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_rel f⟩)
      (fun f _ g _ hfg => hmk_inj hfg) ?_).symm
    ·   intro T₁ hT₁
        have hrel₁ : ShuffledRel T₁ T' := (Finset.mem_filter.mp hT₁).2
        have hbs_eq₁ : AD (n + 1) \ collidingCells (n + 1) T₁ = backSlideSet T' := by
          ext p
          constructor
          · intro hp
            have h1 := hrel₁.1 p hp
            have hadj := T₁.mate_adj p (Finset.mem_sdiff.mp hp).1
            have h_slide : slide n (p + slide (n + 1) p (T₁.mate p))
                (T'.mate (p + slide (n + 1) p (T₁.mate p))) = slide (n + 1) p (T₁.mate p) := by
              rw [h1.2, slide_back n hadj]
            refine (mem_backSlideSet_iff T' p).mpr ⟨p + slide (n + 1) p (T₁.mate p), h1.1, ?_⟩
            rw [h_slide]; ext <;> simp
          · intro hp
            obtain ⟨p', hp', hslide⟩ := (mem_backSlideSet_iff T' p).mp hp
            rw [← hslide]; exact (hrel₁.2 p' hp').1
        have hcol_eq₁ : collidingCells (n + 1) T₁ = collidingCells (n + 1) T := by
          have h1 : AD (n + 1) \ collidingCells (n + 1) T₁ = AD (n + 1) \ collidingCells (n + 1) T :=
            hbs_eq₁.trans hbs_eq.symm
          ext p
          constructor
          · intro hp
            have hp_ad : p ∈ AD (n + 1) := by
              simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hp
              rcases hp with ⟨⟨a, b⟩, ⟨_, _, hpb⟩, hp⟩
              simp only [isParallelBlock, decide_eq_true_eq] at hpb; exact hpb.1 hp
            by_contra hnot
            have : p ∈ AD (n + 1) \ collidingCells (n + 1) T := Finset.mem_sdiff.mpr ⟨hp_ad, hnot⟩
            rw [← h1] at this
            exact (Finset.mem_sdiff.mp this).2 hp
          · intro hp
            have hp_ad : p ∈ AD (n + 1) := by
              simp only [collidingCells, Finset.mem_biUnion, collidingBlocks, Finset.mem_filter] at hp
              rcases hp with ⟨⟨a, b⟩, ⟨_, _, hpb⟩, hp⟩
              simp only [isParallelBlock, decide_eq_true_eq] at hpb; exact hpb.1 hp
            by_contra hnot
            have : p ∈ AD (n + 1) \ collidingCells (n + 1) T₁ := Finset.mem_sdiff.mpr ⟨hp_ad, hnot⟩
            rw [h1] at this
            exact (Finset.mem_sdiff.mp this).2 hp
        have hblocks_eq₁ : collidingBlocks (n + 1) T₁ = collidingBlocks (n + 1) T := by
          refine sq_partition_unique (m := n + 1) (par := 1) (collidingCells (n + 1) T)
            (collidingBlocks (n + 1) T₁) (collidingBlocks (n + 1) T)
            (fun r hr => (Finset.mem_filter.mp hr).2.1)
            (fun r hr => (Finset.mem_filter.mp hr).2.1)
            (fun r₁ hr₁ r₂ hr₂ hne => by
              simp only [collidingBlocks, Finset.mem_filter] at hr₁ hr₂
              exact colliding_disjoint T₁ hr₁.2.2 hr₂.2.2 hr₁.2.1 hr₂.2.1 hne)
            hblocks_disj hcol_eq₁ rfl
        let f : collidingBlocks (n + 1) T → Bool := fun r =>
          decide (T₁.mate (r.1.1, r.1.2) = (r.1.1, r.1.2 + 1))
        refine ⟨f, Finset.mem_univ _, ?_⟩
        have hm_eq : (mkT f).mate = T₁.mate := funext fun p => by
          by_cases hp_ad : p ∈ AD (n + 1)
          · by_cases hp_b : p ∈ backSlideSet T'
            · obtain ⟨p', hp', hslide⟩ := (mem_backSlideSet_iff T' p).mp hp_b
              have h1 := (hrel.2 p' hp').2
              have h2 := (hrel₁.2 p' hp').2
              dsimp only [mkT]
              simp only [hp_b, ↓reduceDIte]
              rw [← hslide, h1, h2]
            · have hp_col : p ∈ collidingCells (n + 1) T := by
                rw [hcol_eq]; exact Finset.mem_sdiff.mpr ⟨hp_ad, hp_b⟩
              obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp_col
              have hr₁ : r ∈ collidingBlocks (n + 1) T₁ := hblocks_eq₁ ▸ hr
              simp only [collidingBlocks, Finset.mem_filter, isParallelBlock, decide_eq_true_eq] at hr₁
              dsimp only [mkT]
              simp only [hp_b, ↓reduceDIte, hp_col]
              have hch := Classical.choose_spec (Finset.mem_biUnion.mp hp_col)
              have hr_eq : Classical.choose (Finset.mem_biUnion.mp hp_col) = r := by
                by_contra hne
                exact Finset.disjoint_left.mp (hblocks_disj _ hch.1 r hr hne) hch.2 hpr
              rw [show (⟨Classical.choose (Finset.mem_biUnion.mp hp_col), hch.1⟩ :
                  collidingBlocks (n + 1) T) = ⟨r, hr⟩ from Subtype.ext hr_eq, hr_eq]
              rcases hr₁.2.2.2 with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
              · have hf_r : f ⟨r, hr⟩ = false := by
                  simp [f, hm1, Prod.ext_iff]
                rw [hf_r]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hm1' : T₁.mate (r.1 + 1, r.2) = (r.1, r.2) := by
                  have h := congrArg T₁.mate hm1
                  rw [T₁.mate_invol _ (hr₁.2.2.1 (by simp [mem_sq_iff]))] at h; exact h.symm
                have hm2' : T₁.mate (r.1 + 1, r.2 + 1) = (r.1, r.2 + 1) := by
                  have h := congrArg T₁.mate hm2
                  rw [T₁.mate_invol _ (hr₁.2.2.1 (by rw [mem_sq_iff]; omega))] at h; exact h.symm
                rw [mem_sq_iff] at hpr
                rcases (by omega : p.1 = r.1 ∧ p.2 = r.2 ∨ p.1 = r.1 ∧ p.2 = r.2 + 1 ∨
                    p.1 = r.1 + 1 ∧ p.2 = r.2 ∨ p.1 = r.1 + 1 ∧ p.2 = r.2 + 1) with
                  ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                · have hp_eq : p = (p.1, p.2) := rfl
                  rw [hp_eq, h1, h2]; simp [hm1, hm2, hm1', hm2']
              · have hf_r : f ⟨r, hr⟩ = true := by
                  simp [f, hm1]
                rw [hf_r]; simp only [↓reduceIte]
                have hm1' : T₁.mate (r.1, r.2 + 1) = (r.1, r.2) := by
                  have h := congrArg T₁.mate hm1
                  rw [T₁.mate_invol _ (hr₁.2.2.1 (by simp [mem_sq_iff]))] at h; exact h.symm
                have hm2' : T₁.mate (r.1 + 1, r.2 + 1) = (r.1 + 1, r.2) := by
                  have h := congrArg T₁.mate hm2
                  rw [T₁.mate_invol _ (hr₁.2.2.1 (by rw [mem_sq_iff]; omega))] at h; exact h.symm
                rw [mem_sq_iff] at hpr
                rcases (by omega : p.1 = r.1 ∧ p.2 = r.2 ∨ p.1 = r.1 ∧ p.2 = r.2 + 1 ∨
                    p.1 = r.1 + 1 ∧ p.2 = r.2 ∨ p.1 = r.1 + 1 ∧ p.2 = r.2 + 1) with
                  ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                · have hp_eq : p = (p.1, p.2) := rfl
                  rw [hp_eq, h1, h2]; simp [hm1, hm2, hm1', hm2']
          · rw [(mkT f).mate_out p hp_ad, T₁.mate_out p hp_ad]
        exact Tiling.ext hm_eq
  rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- Domino-shuffling recurrence: `|Tiling (n + 1)| = 2 ^ (n + 1) * |Tiling n|`. -/
theorem card_tiling_succ (n : ℕ) :
    Fintype.card (Tiling (n + 1)) = 2 ^ (n + 1) * Fintype.card (Tiling n) := by
  classical
  refine double_count_pow ShuffledRel (n + 1) exists_shuffled_of_top exists_top_of_shuffled ?_
  intro T T' hrel
  rw [card_fiber_top hrel, card_fiber_bot hrel, card_blocks_of_shuffledRel hrel, pow_add]
  ring

/-- Base case: the order-0 Aztec diamond is empty and has a unique (empty) tiling. -/
theorem card_tiling_zero : Fintype.card (Tiling 0) = 1 := by
  have hAD0 : AD 0 = ∅ := by
    ext ⟨x, y⟩
    simp only [Finset.notMem_empty, iff_false]
    intro h
    rw [mem_AD_iff] at h
    omega
  have hsub : Subsingleton (Tiling 0) := ⟨fun T₁ T₂ => by
    have hm : T₁.mate = T₂.mate := funext fun p => by
      have hp : p ∉ AD 0 := by rw [hAD0]; simp
      rw [T₁.mate_out p hp, T₂.mate_out p hp]
    cases T₁; cases T₂; simp_all⟩
  let T₀ : Tiling 0 := ⟨id, fun p hp => by rw [hAD0] at hp; simp at hp,
    fun p hp => by rw [hAD0] at hp; simp at hp, fun _ _ => rfl, fun _ _ => rfl⟩
  exact Fintype.card_eq_one_iff.mpr ⟨T₀, fun x => @Subsingleton.elim _ hsub x T₀⟩

/-- **Aztec diamond theorem**: the number of domino tilings of the Aztec diamond of order `n`
is `2 ^ (n * (n + 1) / 2)`. -/
theorem aztec_diamond_theorem (n : ℕ) :
    Fintype.card (Tiling n) = 2 ^ (n * (n + 1) / 2) := by
  induction n with
  | zero => simp [card_tiling_zero]
  | succ n ih =>
    rw [card_tiling_succ n, ih, ← pow_add]
    congr 1
    have hdiv1 : 2 ∣ n * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n + 1), by rw [hk]; ring⟩
      · exact ⟨n * (k + 1), by rw [hk]; ring⟩
    have hdiv2 : 2 ∣ (n + 1) * (n + 1 + 1) := by
      rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n + 1 + 1), by rw [hk]; ring⟩
      · exact ⟨(n + 1) * (k + 1), by rw [hk]; ring⟩
    have h1 := Nat.mul_div_cancel' hdiv1
    have h2 := Nat.mul_div_cancel' hdiv2
    have hlin : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    omega

end AztecDiamond
