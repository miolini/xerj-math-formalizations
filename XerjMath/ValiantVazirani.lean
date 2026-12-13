module

public import Mathlib

/-!
# The Valiant-Vazirani Theorem

This file formalizes the **Valiant-Vazirani isolation theorem** (1986):
given a nonempty subset `S ⊆ (Fin n → ZMod 2)` and a uniformly random affine hash
`h = (A, b) ∈ Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)`,
1. **Single-point uniformity**: `P(A *ᵥ x + b = 0) = 2⁻ᵐ`.
2. **Pairwise independence**: for `x ≠ y`, `P(A *ᵥ x + b = 0 ∧ A *ᵥ y + b = 0) = 2⁻²ᵐ`.
3. **Second-moment / Bonferroni isolation bound**: if `2^(k - 1) ≤ S.card ≤ 2^k` (`1 ≤ k`)
   and `m = k + 1`, the fraction of hashes isolating a unique witness in `S` is at least `1 / 8`.
4. **Random-`m` corollary**: for any nonempty `S`, choosing `m ∈ Fin (n + 2)` uniformly at random
   and `h ∈ Hash n m` uniformly at random isolates a unique witness with probability at least
   `1 / (8 * (n + 2))`.
-/

@[expose] public section

namespace ValiantVazirani

/-- An affine hash `x ↦ A *ᵥ x + b` from `Fin n → ZMod 2` to `Fin m → ZMod 2`. -/
abbrev Hash (n m : ℕ) : Type :=
  Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)

/-- Evaluation of an affine hash `(A, b)` at `x`. -/
def eval {n m : ℕ} (h : Hash n m) (x : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  h.1.mulVec x + h.2

/-- The finset of hashes in `Hash n m` that isolate a unique element of `S`. -/
noncomputable def isolatingHashes {n m : ℕ} (S : Finset (Fin n → ZMod 2)) :
    Finset (Hash n m) := by
  classical
  exact Finset.univ.filter fun h => (S.filter fun x => eval h x = 0).card = 1

private lemma card_hash (n m : ℕ) :
    Fintype.card (Hash n m) = Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) * 2 ^ m := by
  dsimp only [Hash]
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma card_eval_eq_zero {n m : ℕ} (x : Fin n → ZMod 2) :
    (Finset.univ.filter (fun h : Hash n m => eval h x = 0)).card =
      Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) := by
  classical
  let e : Hash n m ≃ Hash n m :=
    { toFun := fun h => (h.1, eval h x)
      invFun := fun h => (h.1, h.2 - h.1.mulVec x)
      left_inv := fun ⟨A, b⟩ => by
        ext i j
        · rfl
        · simp [eval]
      right_inv := fun ⟨A, b'⟩ => by
        ext i j
        · rfl
        · simp [eval] }
  have h_bij :
      (Finset.univ.filter (fun h : Hash n m => eval h x = 0)).card =
        (Finset.univ.filter (fun h : Hash n m => h.2 = 0)).card := by
    refine Finset.card_bij (fun h _ => e h) ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact hh
    · intro h₁ _ h₂ _ heq
      exact e.injective heq
    · intro h' hh'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh'
      refine ⟨e.symm h', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply h'⟩
      have : eval (e.symm h') x = (e (e.symm h')).2 := rfl
      rw [this, e.apply_symm_apply]
      exact hh'
  rw [h_bij]
  have h_eq :
      Finset.univ.filter (fun h : Hash n m => h.2 = 0) =
        (Finset.univ : Finset (Matrix (Fin m) (Fin n) (ZMod 2))) ×ˢ ({0} : Finset (Fin m → ZMod 2)) := by
    ext ⟨A, b⟩
    simp [eq_comm]
  rw [h_eq, Finset.card_product, Finset.card_singleton, mul_one]
  exact Finset.card_univ

/-- **Single-point uniformity**: for any `x : Fin n → ZMod 2`, the probability that a uniformly
random affine hash `h : Hash n m` satisfies `h.1 *ᵥ x + h.2 = 0` is `2⁻ᵐ`. -/
theorem prob_eval_eq_zero {n m : ℕ} (x : Fin n → ZMod 2) :
    ((Finset.univ.filter (fun h : Hash n m => eval h x = 0)).card : ℚ) /
        Fintype.card (Hash n m) = 1 / (2 : ℚ) ^ m := by
  rw [card_eval_eq_zero, card_hash]
  push_cast
  have h_mat : (Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h_pow : (2 : ℚ) ^ m ≠ 0 := by positivity
  field_simp

private lemma card_eval_pair_eq_zero {n m : ℕ} {x y : Fin n → ZMod 2} (hxy : x ≠ y) :
    (Finset.univ.filter (fun h : Hash n m => eval h x = 0 ∧ eval h y = 0)).card * (2 ^ m) ^ 2 =
      Fintype.card (Hash n m) := by
  classical
  have h_ex : ∃ j₀ : Fin n, x j₀ ≠ y j₀ := by
    by_contra h_all
    push Not at h_all
    exact hxy (funext h_all)
  obtain ⟨j₀, hj₀⟩ := h_ex
  have h_diff_one : y j₀ - x j₀ = 1 := by
    have h_ne : y j₀ - x j₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hj₀)
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01 (y j₀ - x j₀) with h0 | h1
    · exact absurd h0 h_ne
    · exact h1
  let Rest := {A' : Matrix (Fin m) (Fin n) (ZMod 2) // ∀ i : Fin m, A' i j₀ = 0}
  let φ : Hash n m → Rest × (Fin m → ZMod 2) × (Fin m → ZMod 2) := fun ⟨A, b⟩ =>
    (⟨Matrix.of fun i j => if j = j₀ then 0 else A i j, fun i => by simp⟩,
      eval ⟨A, b⟩ x, eval ⟨A, b⟩ y)
  let ψ : Rest × (Fin m → ZMod 2) × (Fin m → ZMod 2) → Hash n m := fun ⟨⟨A', _⟩, u, v⟩ =>
    let col : Fin m → ZMod 2 := fun i => (v i - u i) - ∑ j : Fin n, A' i j * (y j - x j)
    let A : Matrix (Fin m) (Fin n) (ZMod 2) :=
      Matrix.of fun i j => if j = j₀ then col i else A' i j
    (A, u - A.mulVec x)
  let h_equiv : Hash n m ≃ Rest × (Fin m → ZMod 2) × (Fin m → ZMod 2) :=
    { toFun := φ
      invFun := ψ
      left_inv := fun ⟨A, b⟩ => by
        have hA : (ψ (φ ⟨A, b⟩)).1 = A := by
          ext i j
          dsimp only [ψ, φ, Matrix.of_apply]
          by_cases hj : j = j₀
          · simp only [hj, ↓reduceIte]
            have h_sum : ∑ k : Fin n, (if k = j₀ then (0 : ZMod 2) else A i k) * (y k - x k) =
                (∑ k : Fin n, A i k * (y k - x k)) - A i j₀ * (y j₀ - x j₀) := by
              rw [eq_sub_iff_add_eq, ← Finset.add_sum_erase Finset.univ (fun k => A i k * (y k - x k))
                (Finset.mem_univ j₀), add_comm]
              congr 1
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
              simp only [↓reduceIte, zero_mul, zero_add]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
              simp [hne]
            have huv : eval ⟨A, b⟩ y i - eval ⟨A, b⟩ x i = ∑ k : Fin n, A i k * (y k - x k) := by
              simp only [eval, Pi.add_apply, Matrix.mulVec, dotProduct]
              rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
            rw [huv, h_sum, h_diff_one]
            ring
          · simp [hj]
        ext i j
        · exact congrFun (congrArg (fun M => M i) hA) j
        · change (eval ⟨A, b⟩ x - (ψ (φ ⟨A, b⟩)).1.mulVec x) i = b i
          rw [hA]
          simp [eval]
      right_inv := fun ⟨⟨A', hA'⟩, u, v⟩ => by
        dsimp only [φ, ψ]
        ext i j
        · by_cases hj : j = j₀ <;> simp [hj, Matrix.of_apply, hA' i]
        · simp [eval]
        · have h_col : ∀ i,
              ((Matrix.of fun r s =>
                if s = j₀ then (v r - u r) - ∑ t : Fin n, A' r t * (y t - x t)
                else A' r s).mulVec (y - x)) i = v i - u i := by
            intro i
            simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply]
            have h_split :
                ∑ t : Fin n,
                  (if t = j₀ then (v i - u i) - ∑ k : Fin n, A' i k * (y k - x k)
                   else A' i t) * (y t - x t) =
                ((v i - u i) - ∑ k : Fin n, A' i k * (y k - x k)) * (y j₀ - x j₀) +
                  ∑ t ∈ Finset.univ.erase j₀, A' i t * (y t - x t) := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
              congr 1
              · simp
              · refine Finset.sum_congr rfl fun t ht => ?_
                have hne : t ≠ j₀ := (Finset.mem_erase.mp ht).1
                simp [hne]
            rw [h_split, h_diff_one, mul_one]
            have h_sum' : ∑ k : Fin n, A' i k * (y k - x k) =
                ∑ t ∈ Finset.univ.erase j₀, A' i t * (y t - x t) := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hA' i, zero_mul,
                zero_add]
            rw [h_sum']
            ring
          have h_eval_diff :
              eval (ψ (⟨A', hA'⟩, u, v)) y i - eval (ψ (⟨A', hA'⟩, u, v)) x i =
                ((Matrix.of fun r s =>
                  if s = j₀ then (v r - u r) - ∑ t : Fin n, A' r t * (y t - x t)
                  else A' r s).mulVec (y - x)) i := by
            simp only [eval, ψ, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_sub]
            ring
          have h_eval_x : eval (ψ (⟨A', hA'⟩, u, v)) x i = u i := by
            simp [eval, ψ]
          rw [h_col i, h_eval_x] at h_eval_diff
          change eval (ψ (⟨A', hA'⟩, u, v)) y i = v i
          rw [← sub_add_cancel (eval (ψ (⟨A', hA'⟩, u, v)) y i) (u i), h_eval_diff, sub_add_cancel] }
  have h_bij :
      (Finset.univ.filter (fun h : Hash n m => eval h x = 0 ∧ eval h y = 0)).card =
        Fintype.card Rest := by
    refine Finset.card_bij (fun h _ => (h_equiv h).1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro h₁ hh₁ h₂ hh₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
      apply h_equiv.injective
      ext1
      · exact heq
      · ext1
        · simp [h_equiv, φ, hh₁.1, hh₂.1]
        · simp [h_equiv, φ, hh₁.2, hh₂.2]
    · intro A' _
      refine ⟨h_equiv.symm (A', 0, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have h_eq := h_equiv.apply_symm_apply (A', 0, 0)
        have h1 : eval (h_equiv.symm (A', 0, 0)) x = 0 := congrArg (fun z => z.2.1) h_eq
        have h2 : eval (h_equiv.symm (A', 0, 0)) y = 0 := congrArg (fun z => z.2.2) h_eq
        exact ⟨h1, h2⟩
      · exact congrArg Prod.fst (h_equiv.apply_symm_apply (A', 0, 0))
  rw [h_bij, Fintype.card_congr h_equiv, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

/-- **Pairwise independence**: for distinct `x ≠ y` in `Fin n → ZMod 2`, the probability that
a uniformly random affine hash `h : Hash n m` satisfies `h.1 *ᵥ x + h.2 = 0 ∧ h.1 *ᵥ y + h.2 = 0`
is `2⁻²ᵐ`. -/
theorem prob_eval_pair_eq_zero {n m : ℕ} {x y : Fin n → ZMod 2} (hxy : x ≠ y) :
    ((Finset.univ.filter (fun h : Hash n m => eval h x = 0 ∧ eval h y = 0)).card : ℚ) /
        Fintype.card (Hash n m) = 1 / (2 : ℚ) ^ (2 * m) := by
  have h_card := card_eval_pair_eq_zero (m := m) hxy
  have h_eq : ((Finset.univ.filter (fun h : Hash n m => eval h x = 0 ∧ eval h y = 0)).card : ℚ) *
      ((2 : ℚ) ^ m) ^ 2 = Fintype.card (Hash n m) := by
    exact_mod_cast h_card
  have h_hash_ne : (Fintype.card (Hash n m) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h_pow : ((2 : ℚ) ^ m) ^ 2 = (2 : ℚ) ^ (2 * m) := by
    rw [← pow_mul, mul_comm]
  rw [h_pow] at h_eq
  have h_pow_ne : (2 : ℚ) ^ (2 * m) ≠ 0 := by positivity
  rw [div_eq_div_iff h_hash_ne h_pow_ne, one_mul, h_eq]

/-- **Bonferroni / second-moment lower bound** for isolating hashes:
`|(isolatingHashes S)| ≥ ∑_{x ∈ S} |{h | eval h x = 0}| - ∑_{x ≠ y ∈ S} |{h | eval h x = 0 ∧ eval h y = 0}|`. -/
theorem card_isolatingHashes_ge {n m : ℕ} (S : Finset (Fin n → ZMod 2)) :
    ((isolatingHashes (m := m) S).card : ℚ) ≥
      (∑ x ∈ S, ((Finset.univ.filter (fun h : Hash n m => eval h x = 0)).card : ℚ)) -
        ∑ x ∈ S, ∑ y ∈ S.erase x,
          ((Finset.univ.filter (fun h : Hash n m => eval h x = 0 ∧ eval h y = 0)).card : ℚ) := by
  classical
  have h_pointwise : ∀ h : Hash n m,
      (if h ∈ isolatingHashes (m := m) S then (1 : ℚ) else 0) ≥
        ((S.filter fun x => eval h x = 0).card : ℚ) -
          ((S.filter fun x => eval h x = 0).card : ℚ) *
            (((S.filter fun x => eval h x = 0).card : ℚ) - 1) := by
    intro h
    simp only [isolatingHashes, Finset.mem_filter, Finset.mem_univ, true_and]
    set c := (S.filter fun x => eval h x = 0).card
    rcases eq_or_ne c 1 with hc | hc
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      rcases eq_or_ne c 0 with hc0 | hc0
      · simp [hc0]
      · have hc2 : (2 : ℚ) ≤ c := by
          have : 2 ≤ c := by omega
          exact_mod_cast this
        nlinarith
  have h_sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Hash n m))) fun h _ => h_pointwise h
  have h_lhs : (∑ h : Hash n m, if h ∈ isolatingHashes (m := m) S then (1 : ℚ) else 0) =
      ((isolatingHashes (m := m) S).card : ℚ) := by
    rw [← Finset.sum_filter]
    simp
  have h_rhs1 : (∑ h : Hash n m, ((S.filter fun x => eval h x = 0).card : ℚ)) =
      ∑ x ∈ S, ((Finset.univ.filter (fun h : Hash n m => eval h x = 0)).card : ℚ) := by
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  have h_rhs2 :
      (∑ h : Hash n m,
        ((S.filter fun x => eval h x = 0).card : ℚ) *
          (((S.filter fun x => eval h x = 0).card : ℚ) - 1)) =
        ∑ x ∈ S, ∑ y ∈ S.erase x,
          ((Finset.univ.filter (fun h : Hash n m => eval h x = 0 ∧ eval h y = 0)).card : ℚ) := by
    have h_inner : ∀ h : Hash n m,
        ((S.filter fun x => eval h x = 0).card : ℚ) *
          (((S.filter fun x => eval h x = 0).card : ℚ) - 1) =
          ∑ x ∈ S, ∑ y ∈ S.erase x,
            (if eval h x = 0 ∧ eval h y = 0 then (1 : ℚ) else 0) := by
      intro h
      let T := S.filter fun x => eval h x = 0
      have h_mul : (T.card : ℚ) * ((T.card : ℚ) - 1) =
          ∑ x ∈ T, ∑ _y ∈ T.erase x, (1 : ℚ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        have h_card : ∀ x ∈ T, ((T.erase x).card : ℚ) = (T.card : ℚ) - 1 := fun x hx => by
          rw [Finset.card_erase_of_mem hx]
          have h1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨x, hx⟩
          rw [Nat.cast_sub h1, Nat.cast_one]
        rw [Finset.sum_congr rfl h_card, Finset.sum_const, nsmul_eq_mul]
      rw [h_mul]
      have hT_eq : ∑ x ∈ T, ∑ _y ∈ T.erase x, (1 : ℚ) =
          ∑ x ∈ S, if eval h x = 0 then ∑ y ∈ S.erase x, if eval h y = 0 then (1 : ℚ) else 0 else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext y
        simp only [T, Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [hT_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : eval h x = 0
      · simp [hx]
      · simp [hx]
    simp_rw [h_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter]
    simp
  rw [h_lhs] at h_sum
  simp_rw [Finset.sum_sub_distrib, h_rhs1, h_rhs2] at h_sum
  exact h_sum

/-- **Valiant-Vazirani isolation theorem**:
for any nonempty `S : Finset (Fin n → ZMod 2)` with `2^(k - 1) ≤ S.card ≤ 2^k` (`1 ≤ k`),
choosing `m = k + 1` isolates a unique witness in `S` for at least `1 / 8` of all hashes in `Hash n m`. -/
theorem valiant_vazirani_isolation {n k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin n → ZMod 2))
    (h_lb : 2 ^ (k - 1) ≤ S.card) (h_ub : S.card ≤ 2 ^ k) :
    ((isolatingHashes (m := k + 1) S).card : ℚ) / Fintype.card (Hash n (k + 1)) ≥ 1 / 8 := by
  have h_bonf := card_isolatingHashes_ge (m := k + 1) S
  have h_hash_pos : (0 : ℚ) < Fintype.card (Hash n (k + 1)) := by
    exact_mod_cast Fintype.card_pos (α := Hash n (k + 1))
  have h_div : ((isolatingHashes (m := k + 1) S).card : ℚ) / Fintype.card (Hash n (k + 1)) ≥
      (S.card : ℚ) / (2 : ℚ) ^ (k + 1) -
        (S.card : ℚ) * ((S.card : ℚ) - 1) / (2 : ℚ) ^ (2 * (k + 1)) := by
    have h1 : (∑ x ∈ S, ((Finset.univ.filter (fun h : Hash n (k + 1) => eval h x = 0)).card : ℚ)) /
        Fintype.card (Hash n (k + 1)) = (S.card : ℚ) / (2 : ℚ) ^ (k + 1) := by
      rw [Finset.sum_div]
      simp_rw [prob_eval_eq_zero]
      simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have h2 : (∑ x ∈ S, ∑ y ∈ S.erase x,
        ((Finset.univ.filter (fun h : Hash n (k + 1) => eval h x = 0 ∧ eval h y = 0)).card : ℚ)) /
        Fintype.card (Hash n (k + 1)) =
        (S.card : ℚ) * ((S.card : ℚ) - 1) / (2 : ℚ) ^ (2 * (k + 1)) := by
      rw [Finset.sum_div]
      have h_each : ∀ x ∈ S,
          (∑ y ∈ S.erase x,
            ((Finset.univ.filter (fun h : Hash n (k + 1) => eval h x = 0 ∧ eval h y = 0)).card : ℚ)) /
            Fintype.card (Hash n (k + 1)) = ((S.card : ℚ) - 1) / (2 : ℚ) ^ (2 * (k + 1)) := by
        intro x hx
        rw [Finset.sum_div]
        have h_term : ∀ y ∈ S.erase x,
            ((Finset.univ.filter (fun h : Hash n (k + 1) => eval h x = 0 ∧ eval h y = 0)).card : ℚ) /
              Fintype.card (Hash n (k + 1)) = 1 / (2 : ℚ) ^ (2 * (k + 1)) := fun y hy =>
          prob_eval_pair_eq_zero (Finset.mem_erase.mp hy).1.symm
        rw [Finset.sum_congr rfl h_term, Finset.sum_const, nsmul_eq_mul]
        have h1_le : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
        rw [Finset.card_erase_of_mem hx, Nat.cast_sub h1_le, Nat.cast_one]
        ring
      rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [← h1, ← h2, ← sub_div]
    exact div_le_div_of_nonneg_right h_bonf h_hash_pos.le
  have hS_lb : (2 : ℚ) ^ (k - 1) ≤ S.card := by exact_mod_cast h_lb
  have hS_ub : (S.card : ℚ) ≤ (2 : ℚ) ^ k := by exact_mod_cast h_ub
  have h_pow1 : (2 : ℚ) ^ (k + 1) = 4 * (2 : ℚ) ^ (k - 1) := by
    have hk_eq : k + 1 = (k - 1) + 2 := by omega
    rw [hk_eq, pow_add]
    ring
  have h_pow2 : (2 : ℚ) ^ (2 * (k + 1)) = (2 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (k + 1) := by
    rw [← pow_add]
    ring_nf
  have h_factor :
      (S.card : ℚ) / (2 : ℚ) ^ (k + 1) -
        (S.card : ℚ) * ((S.card : ℚ) - 1) / (2 : ℚ) ^ (2 * (k + 1)) =
      ((S.card : ℚ) / (2 : ℚ) ^ (k + 1)) * (1 - ((S.card : ℚ) - 1) / (2 : ℚ) ^ (k + 1)) := by
    rw [h_pow2]
    ring
  have h_first : 1 / 4 ≤ (S.card : ℚ) / (2 : ℚ) ^ (k + 1) := by
    rw [h_pow1, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [show (0 : ℚ) < (2 : ℚ) ^ (k - 1) by positivity]
  have h_second : 1 / 2 ≤ 1 - ((S.card : ℚ) - 1) / (2 : ℚ) ^ (k + 1) := by
    have h_le : ((S.card : ℚ) - 1) / (2 : ℚ) ^ (k + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_succ]
      nlinarith
    linarith
  have h_prod : (1 / 8 : ℚ) ≤
      ((S.card : ℚ) / (2 : ℚ) ^ (k + 1)) * (1 - ((S.card : ℚ) - 1) / (2 : ℚ) ^ (k + 1)) := by
    nlinarith
  linarith [h_div, h_factor, h_prod]

/-- **Valiant-Vazirani random-`m` corollary**:
for any nonempty `S : Finset (Fin n → ZMod 2)`, choosing `m ∈ Fin (n + 2)` uniformly at random
and `h ∈ Hash n m` uniformly at random isolates a unique witness in `S` with probability at least
`1 / (8 * (n + 2))`. -/
theorem valiant_vazirani_random_m {n : ℕ} (S : Finset (Fin n → ZMod 2)) (hS : S.Nonempty) :
    (∑ m : Fin (n + 2),
      ((isolatingHashes (m := m.1) S).card : ℚ) / Fintype.card (Hash n m.1)) /
        ((n : ℚ) + 2) ≥ 1 / (8 * ((n : ℚ) + 2)) := by
  have h_exists : ∃ m : Fin (n + 2),
      ((isolatingHashes (m := m.1) S).card : ℚ) / Fintype.card (Hash n m.1) ≥ 1 / 8 := by
    by_cases h1 : S.card = 1
    · refine ⟨⟨1, by omega⟩, ?_⟩
      obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp h1
      have h_eq : isolatingHashes (m := 1) S =
          Finset.univ.filter (fun h : Hash n 1 => eval h x₀ = 0) := by
        ext h
        simp only [isolatingHashes, Finset.mem_filter, Finset.mem_univ, true_and, hx₀]
        by_cases he : eval h x₀ = 0 <;> simp [he, Finset.filter_singleton]
      rw [h_eq, prob_eval_eq_zero]
      norm_num
    · have h2 : 2 ≤ S.card := by
        have := Finset.card_pos.mpr hS
        omega
      have h_le_pow : S.card ≤ 2 ^ n := by
        calc S.card ≤ Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ S
          _ = 2 ^ n := by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      have hn : 1 ≤ n := by
        by_contra hn0
        have : n = 0 := by omega
        subst this
        simp at h_le_pow
        omega
      let k := Nat.clog 2 S.card
      have hk_pos : 1 ≤ k := Nat.clog_pos (by norm_num) h2
      have hk_ub : k ≤ n := (Nat.clog_le_iff_le_pow (by norm_num)).mpr h_le_pow
      have h_ub : S.card ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) S.card
      have h_lb : 2 ^ (k - 1) ≤ S.card := by
        by_contra h_not
        rw [not_le] at h_not
        have hk_le : k ≤ k - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr h_not.le
        omega
      refine ⟨⟨k + 1, by omega⟩, ?_⟩
      exact valiant_vazirani_isolation hk_pos S h_lb h_ub
  obtain ⟨m₀, hm₀⟩ := h_exists
  have h_sum_ge : (1 / 8 : ℚ) ≤
      ∑ m : Fin (n + 2),
        ((isolatingHashes (m := m.1) S).card : ℚ) / Fintype.card (Hash n m.1) := by
    have h_single : ((isolatingHashes (m := m₀.1) S).card : ℚ) / Fintype.card (Hash n m₀.1) ≤
        ∑ m : Fin (n + 2),
          ((isolatingHashes (m := m.1) S).card : ℚ) / Fintype.card (Hash n m.1) :=
      Finset.single_le_sum
        (f := fun m : Fin (n + 2) =>
          ((isolatingHashes (m := m.1) S).card : ℚ) / Fintype.card (Hash n m.1))
        (fun m _ => by positivity) (Finset.mem_univ m₀)
    exact hm₀.trans h_single
  rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end ValiantVazirani
