module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Sipser–Lautemann Theorem (`BPP ⊆ Σ₂^P ∩ Π₂^P`)

This file formalizes the **Sipser–Lautemann theorem** (1983):
any bounded-error probabilistic polynomial-time language `L` lies in `Σ₂^P ∩ Π₂^P`.

## Main results

- `SipserLautemann.large_set_covering`: if `A : Finset (Fin m → ZMod 2)` satisfies
  `2 ^ m * (Aᶜ.card) ^ k < (2 ^ m) ^ k`, then there exist `k` shift vectors
  `s : Fin k → (Fin m → ZMod 2)` whose translates cover the entire space:
  `∀ r, ∃ i, r + s i ∈ A`.
- `SipserLautemann.small_set_noncovering`: if `k * A.card < 2 ^ m`, then no `k` shift
  vectors can cover the entire space: `∀ s : Fin k → (Fin m → ZMod 2), ∃ r, ∀ i, r + s i ∉ A`.
- `SipserLautemann.sipser_lautemann_sigma2`: `Σ₂` characterization
  `L x ↔ ∃ s : Fin k → (Fin m → ZMod 2), ∀ r, ∃ i, M x (r + s i) = true`.
- `SipserLautemann.sipser_lautemann_pi2`: dual `Π₂` characterization
  `L x ↔ ∀ s : Fin k → (Fin m → ZMod 2), ∃ r, ∀ i, M x (r + s i) = true`.
- `SipserLautemann.sipser_lautemann`: combined `BPP ⊆ Σ₂ ∩ Π₂` theorem, including the
  concrete amplified-error version with `k = m + 1` and error bound `err * (2 * (m + 1)) ≤ 2 ^ m`.
-/

public section

namespace SipserLautemann

/-- The cardinality of `Fin m → ZMod 2` is `2 ^ m`. -/
lemma card_vec (m : ℕ) : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
  simp [ZMod.card]

/-- For a fixed `r : Fin m → ZMod 2` and `A : Finset (Fin m → ZMod 2)`, the set of
shift tuples `s : Fin k → (Fin m → ZMod 2)` that fail to cover `r` (i.e. `∀ i, r + s i ∉ A`)
has cardinality `(Aᶜ.card) ^ k`. -/
lemma card_uncovered_shifts {m k : ℕ} (A : Finset (Fin m → ZMod 2)) (r : Fin m → ZMod 2) :
    (Finset.univ.filter fun s : Fin k → (Fin m → ZMod 2) => ∀ i, r + s i ∉ A).card =
      (Aᶜ.card) ^ k := by
  let e : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) := Equiv.addLeft r
  have hbij : (Finset.univ.filter fun s : Fin k → (Fin m → ZMod 2) => ∀ i, r + s i ∉ A) =
      (Fintype.piFinset fun _ : Fin k => Aᶜ.map e.symm.toEmbedding) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_compl]
    constructor
    · intro hs i
      refine ⟨r + s i, hs i, ?_⟩
      simp [e]
    · intro hs i
      obtain ⟨y, hy, hy_eq⟩ := hs i
      have h1 : s i = y - r := by
        rw [← hy_eq]
        simp [e]
        abel
      rw [show r + s i = y by rw [h1]; abel]
      exact hy
  rw [hbij, Fintype.card_piFinset]
  simp [Finset.card_map]

/-- **Sipser–Lautemann Large-Set Covering Lemma**:
if `A ⊆ (Fin m → ZMod 2)` has complement small enough that `2 ^ m * (Aᶜ.card) ^ k < (2 ^ m) ^ k`,
then there exist `k` shifts `s : Fin k → (Fin m → ZMod 2)` covering the entire space:
`∀ r, ∃ i, r + s i ∈ A`. -/
theorem large_set_covering {m k : ℕ} (A : Finset (Fin m → ZMod 2))
    (hcard : 2 ^ m * (Aᶜ.card) ^ k < (2 ^ m) ^ k) :
    ∃ s : Fin k → (Fin m → ZMod 2), ∀ r : Fin m → ZMod 2, ∃ i : Fin k, r + s i ∈ A := by
  let bad : Finset (Fin k → (Fin m → ZMod 2)) :=
    Finset.univ.biUnion fun r => Finset.univ.filter fun s => ∀ i, r + s i ∉ A
  have hbad_lt : bad.card < (Finset.univ : Finset (Fin k → (Fin m → ZMod 2))).card := by
    calc bad.card
        ≤ ∑ r : Fin m → ZMod 2,
            (Finset.univ.filter fun s : Fin k → (Fin m → ZMod 2) => ∀ i, r + s i ∉ A).card :=
          Finset.card_biUnion_le
      _ = ∑ _r : Fin m → ZMod 2, (Aᶜ.card) ^ k := by
          refine Finset.sum_congr rfl fun r _ => card_uncovered_shifts A r
      _ = 2 ^ m * (Aᶜ.card) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, card_vec, smul_eq_mul]
      _ < (2 ^ m) ^ k := hcard
      _ = (Finset.univ : Finset (Fin k → (Fin m → ZMod 2))).card := by
          rw [Finset.card_univ, Fintype.card_fun, card_vec, Fintype.card_fin]
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨s, fun r => ?_⟩
  by_contra hnot
  push Not at hnot
  apply hs
  simp only [bad, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
  exact ⟨r, hnot⟩

/-- **Sipser–Lautemann Small-Set Non-Covering Lemma**:
if `k * A.card < 2 ^ m`, then NO `k` shifts `s : Fin k → (Fin m → ZMod 2)` can cover
the entire space: `∀ s, ∃ r, ∀ i, r + s i ∉ A`. -/
theorem small_set_noncovering {m k : ℕ} (A : Finset (Fin m → ZMod 2))
    (hcard : k * A.card < 2 ^ m) :
    ∀ s : Fin k → (Fin m → ZMod 2), ∃ r : Fin m → ZMod 2, ∀ i : Fin k, r + s i ∉ A := by
  intro s
  let covered : Finset (Fin m → ZMod 2) :=
    Finset.univ.biUnion fun i : Fin k => A.map (Equiv.addRight (-s i)).toEmbedding
  have hcov_lt : covered.card < (Finset.univ : Finset (Fin m → ZMod 2)).card := by
    calc covered.card
        ≤ ∑ i : Fin k, (A.map (Equiv.addRight (-s i)).toEmbedding).card :=
          Finset.card_biUnion_le
      _ = ∑ _i : Fin k, A.card := by
          refine Finset.sum_congr rfl fun i _ => Finset.card_map _
      _ = k * A.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ < 2 ^ m := hcard
      _ = (Finset.univ : Finset (Fin m → ZMod 2)).card := by
          rw [Finset.card_univ, card_vec]
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcov_lt
  refine ⟨r, fun i hmem => hr ?_⟩
  simp only [covered, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
    Equiv.coe_toEmbedding, Equiv.coe_addRight, true_and]
  exact ⟨i, r + s i, hmem, by simp⟩

/-- **Sipser–Lautemann `Σ₂` characterization**:
if a randomized decider `M : X → (Fin m → ZMod 2) → Bool` has acceptance set `A x`
satisfying `2 ^ m * ((A x)ᶜ.card) ^ k < (2 ^ m) ^ k` when `L x` and `k * (A x).card < 2 ^ m`
when `¬ L x`, then `L x ↔ ∃ s : Fin k → (Fin m → ZMod 2), ∀ r, ∃ i, M x (r + s i) = true`. -/
theorem sipser_lautemann_sigma2 {X : Type*} {m k : ℕ} (L : X → Prop)
    (M : X → (Fin m → ZMod 2) → Bool)
    (h_yes : ∀ x, L x →
      2 ^ m * ((Finset.univ.filter fun r => M x r = true)ᶜ.card) ^ k < (2 ^ m) ^ k)
    (h_no : ∀ x, ¬L x →
      k * (Finset.univ.filter fun r => M x r = true).card < 2 ^ m) :
    ∀ x, L x ↔ ∃ s : Fin k → (Fin m → ZMod 2), ∀ r : Fin m → ZMod 2,
      ∃ i : Fin k, M x (r + s i) = true := by
  intro x
  let A := Finset.univ.filter fun r : Fin m → ZMod 2 => M x r = true
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := large_set_covering A (h_yes x hx)
    refine ⟨s, fun r => ?_⟩
    obtain ⟨i, hi⟩ := hs r
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨s, hs⟩
    by_contra hx
    obtain ⟨r, hr⟩ := small_set_noncovering A (h_no x hx) s
    obtain ⟨i, hi⟩ := hs r
    exact hr i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

/-- **Sipser–Lautemann `Π₂` characterization** (dual via complement decider `!M x r`):
`L x ↔ ∀ s : Fin k → (Fin m → ZMod 2), ∃ r, ∀ i, M x (r + s i) = true`. -/
theorem sipser_lautemann_pi2 {X : Type*} {m k : ℕ} (L : X → Prop)
    (M : X → (Fin m → ZMod 2) → Bool)
    (h_yes : ∀ x, L x →
      k * (Finset.univ.filter fun r => M x r = false).card < 2 ^ m)
    (h_no : ∀ x, ¬L x →
      2 ^ m * ((Finset.univ.filter fun r => M x r = false)ᶜ.card) ^ k < (2 ^ m) ^ k) :
    ∀ x, L x ↔ ∀ s : Fin k → (Fin m → ZMod 2), ∃ r : Fin m → ZMod 2,
      ∀ i : Fin k, M x (r + s i) = true := by
  intro x
  have hsig := sipser_lautemann_sigma2 (fun y => ¬L y) (fun y r => !M y r)
    (fun y hy => by
      have heq : (Finset.univ.filter fun r => (!M y r) = true) =
          Finset.univ.filter fun r => M y r = false := by
        ext r; simp
      rw [heq]
      exact h_no y hy)
    (fun y hy => by
      have heq : (Finset.univ.filter fun r => (!M y r) = true) =
          Finset.univ.filter fun r => M y r = false := by
        ext r; simp
      rw [heq]
      exact h_yes y (not_not.mp hy))
    x
  constructor
  · intro hx s
    by_contra hnot
    push Not at hnot
    have hex : ∃ s : Fin k → (Fin m → ZMod 2), ∀ r, ∃ i, (!M x (r + s i)) = true :=
      ⟨s, fun r => by
        obtain ⟨i, hi⟩ := hnot r
        exact ⟨i, by simp [hi]⟩⟩
    exact (hsig.mpr hex) hx
  · intro hall
    by_contra hx
    obtain ⟨s, hs⟩ := hsig.mp hx
    obtain ⟨r, hr⟩ := hall s
    obtain ⟨i, hi⟩ := hs r
    have := hr i
    simp_all

/-- **Sipser–Lautemann Theorem (`BPP ⊆ Σ₂ ∩ Π₂`)** with concrete amplified error bound:
if for every `x`, `M x` errs on at most `e` random strings `r : Fin m → ZMod 2` where
`e * (2 * (m + 1)) ≤ 2 ^ m`, then `L` has both a `Σ₂` characterization and a `Π₂`
characterization with `k = m + 1` quantifiers. -/
theorem sipser_lautemann {X : Type*} (m : ℕ) (L : X → Prop)
    (M : X → (Fin m → ZMod 2) → Bool)
    (h_err_yes : ∀ x, L x → (Finset.univ.filter fun r => M x r = false).card * (2 * (m + 1)) ≤ 2 ^ m)
    (h_err_no : ∀ x, ¬L x → (Finset.univ.filter fun r => M x r = true).card * (2 * (m + 1)) ≤ 2 ^ m) :
    ∀ x,
      (L x ↔ ∃ s : Fin (m + 1) → (Fin m → ZMod 2), ∀ r : Fin m → ZMod 2,
        ∃ i : Fin (m + 1), M x (r + s i) = true) ∧
      (L x ↔ ∀ s : Fin (m + 1) → (Fin m → ZMod 2), ∃ r : Fin m → ZMod 2,
        ∀ i : Fin (m + 1), M x (r + s i) = true) := by
  have h_small : ∀ (x : X) (A : Finset (Fin m → ZMod 2)),
      A.card * (2 * (m + 1)) ≤ 2 ^ m → (m + 1) * A.card < 2 ^ m := by
    intro x A hA
    have hpow_pos : 0 < 2 ^ m := by positivity
    nlinarith
  have h_large : ∀ (x : X) (A : Finset (Fin m → ZMod 2)),
      Aᶜ.card * (2 * (m + 1)) ≤ 2 ^ m → 2 ^ m * (Aᶜ.card) ^ (m + 1) < (2 ^ m) ^ (m + 1) := by
    intro x A hAc
    have h1 : (Aᶜ.card) ^ (m + 1) * (2 * (m + 1)) ^ (m + 1) ≤ (2 ^ m) ^ (m + 1) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hAc (m + 1)
    have h2 : 2 ^ m < (2 * (m + 1)) ^ (m + 1) := by
      calc 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)
        _ ≤ (2 * (m + 1)) ^ (m + 1) :=
          Nat.pow_le_pow_left (by omega) (m + 1)
    have h3 : 2 ^ m * ((Aᶜ.card) ^ (m + 1) * (2 * (m + 1)) ^ (m + 1)) ≤
        2 ^ m * (2 ^ m) ^ (m + 1) := Nat.mul_le_mul_left _ h1
    have h4 : 2 ^ m * (Aᶜ.card) ^ (m + 1) * (2 * (m + 1)) ^ (m + 1) <
        (2 ^ m) ^ (m + 1) * (2 * (m + 1)) ^ (m + 1) := by
      calc 2 ^ m * (Aᶜ.card) ^ (m + 1) * (2 * (m + 1)) ^ (m + 1)
          = 2 ^ m * ((Aᶜ.card) ^ (m + 1) * (2 * (m + 1)) ^ (m + 1)) := by ring
        _ ≤ 2 ^ m * (2 ^ m) ^ (m + 1) := h3
        _ < (2 * (m + 1)) ^ (m + 1) * (2 ^ m) ^ (m + 1) := by
            have hpow_pos : 0 < (2 ^ m) ^ (m + 1) := by positivity
            exact Nat.mul_lt_mul_of_pos_right h2 hpow_pos
        _ = (2 ^ m) ^ (m + 1) * (2 * (m + 1)) ^ (m + 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right h4
  intro x
  refine ⟨?_, ?_⟩
  · refine sipser_lautemann_sigma2 L M ?_ ?_ x
    · intro y hy
      apply h_large y
      have heq : (Finset.univ.filter fun r => M y r = true)ᶜ =
          Finset.univ.filter fun r => M y r = false := by
        ext r; simp
      rw [heq]
      exact h_err_yes y hy
    · intro y hy
      apply h_small y
      exact h_err_no y hy
  · refine sipser_lautemann_pi2 L M ?_ ?_ x
    · intro y hy
      apply h_small y
      exact h_err_yes y hy
    · intro y hy
      apply h_large y
      have heq : (Finset.univ.filter fun r => M y r = false)ᶜ =
          Finset.univ.filter fun r => M y r = true := by
        ext r; simp
      rw [heq]
      exact h_err_no y hy

end SipserLautemann

end