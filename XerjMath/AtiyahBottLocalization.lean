module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Atiyah-Bott Fixed-Point / Localization Theorem on `ℙ^n`

We formalize the holomorphic Lefschetz / Atiyah-Bott localization formulas on
projective space `ℙ^n` for a diagonal automorphism `g = diag(λ₀, ..., λₙ)` with
distinct nonzero eigenvalues `λ : Fin (n + 1) → K` over a field `K`:
1. **Additive Atiyah-Bott localization (`atiyah_bott_additive`)**:
   For any polynomial `P : Polynomial K` with `P.natDegree ≤ n`,
   `∑ i, P.eval (λ i) / ∏ j ∈ Finset.univ.erase i, (λ i - λ j) = P.coeff n`.
2. **Vanishing for `-n ≤ k < 0` (`atiyah_bott_vanishing`)**:
   For `k : ℤ` with `-n ≤ k` and `k < 0`,
   `∑ i, (λ i) ^ k / ∏ j ∈ Finset.univ.erase i, (1 - λ j / λ i) = 0`.
3. **Atiyah-Bott holomorphic Lefschetz formula (`atiyah_bott_fixed_point`)**:
   For all `k : ℕ`,
   `∑ i, (λ i) ^ k / ∏ j ∈ Finset.univ.erase i, (1 - λ j / λ i) = ∑ α ∈ symmExponents n k, ∏ j, (λ j) ^ (α j)`,
   matching `Tr(g | H⁰(ℙ^n, 𝒪(k)))`.
-/

@[expose] public section

namespace AtiyahBottLocalization

section Additive

variable {K : Type*} [Field K]

/-- **Additive Atiyah-Bott localization formula**:
For `n + 1` distinct nodes `λ : Fin (n + 1) → K` and any polynomial `P : Polynomial K`
of degree `≤ n`,
`∑ i, P.eval (λ i) / ∏ j ∈ Finset.univ.erase i, (λ i - λ j) = P.coeff n`. -/
theorem atiyah_bott_additive {n : ℕ} (lam : Fin (n + 1) → K) (hlam : Function.Injective lam)
    (P : Polynomial K) (hdeg : P.natDegree ≤ n) :
    (∑ i : Fin (n + 1),
      P.eval (lam i) / ∏ j ∈ Finset.univ.erase i, (lam i - lam j)) = P.coeff n := by
  classical
  let L : Fin (n + 1) → Polynomial K := fun i =>
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (lam j))
  let c : Fin (n + 1) → K := fun i =>
    P.eval (lam i) / ∏ j ∈ Finset.univ.erase i, (lam i - lam j)
  let Q : Polynomial K := ∑ i : Fin (n + 1), Polynomial.C (c i) * L i
  have hL_deg : ∀ i, (L i).natDegree = n := by
    intro i
    have hmonic : (L i).Monic := Polynomial.monic_prod_of_monic _ _ fun j _ =>
      Polynomial.monic_X_sub_C (lam j)
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (lam j))]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hL_lead : ∀ i, (L i).coeff n = 1 := by
    intro i
    have hmonic : (L i).Monic := Polynomial.monic_prod_of_monic _ _ fun j _ =>
      Polynomial.monic_X_sub_C (lam j)
    rw [← hL_deg i]
    exact hmonic.leadingCoeff
  have hQ_deg : Q.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hL_deg i).le
  have hL_eval_self : ∀ i, (L i).eval (lam i) =
      ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
    intro i
    simp [L, Polynomial.eval_prod]
  have hL_eval_ne : ∀ i i', i' ≠ i → (L i).eval (lam i') = 0 := by
    intro i i' hne
    dsimp only [L]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i'⟩) (by simp)
  have hdenom_ne : ∀ i, (∏ j ∈ Finset.univ.erase i, (lam i - lam j)) ≠ 0 := by
    intro i
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hlam h).symm
  have hQ_eval : ∀ i, Q.eval (lam i) = P.eval (lam i) := by
    intro i
    dsimp only [Q]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    rw [Finset.sum_eq_single i]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, hL_eval_self]
      dsimp only [c]
      exact div_mul_cancel₀ _ (hdenom_ne i)
    · intro i' _ hne
      simp [hL_eval_ne i' i hne.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hPQ : P - Q = 0 := by
    by_contra hne
    have hdeg_sub : (P - Q).natDegree ≤ n :=
      (Polynomial.natDegree_sub_le P Q).trans (max_le hdeg hQ_deg)
    have hroots : Finset.image lam Finset.univ ⊆ (P - Q).roots.toFinset := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot, Polynomial.eval_sub, hQ_eval i, sub_self]
    have hcard_le : (Finset.image lam Finset.univ).card ≤ (P - Q).roots.toFinset.card :=
      Finset.card_le_card hroots
    have hcard_range : (Finset.image lam Finset.univ).card = n + 1 := by
      rw [Finset.card_image_of_injective _ hlam, Finset.card_fin]
    have hcard_roots : (P - Q).roots.toFinset.card ≤ (P - Q).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (P - Q))
    omega
  have hP_eq : P = Q := sub_eq_zero.mp hPQ
  conv_rhs => rw [hP_eq]
  dsimp only [Q]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, hL_lead, mul_one]
  rfl

end Additive

section VanishingAndLefschetz

variable {K : Type*} [Field K]

private theorem prod_one_sub_div_eq {n : ℕ} (lam : Fin (n + 1) → K)
    (hlam0 : ∀ i, lam i ≠ 0) (i : Fin (n + 1)) :
    (∏ j ∈ Finset.univ.erase i, (1 - lam j / lam i)) =
      (lam i)⁻¹ ^ n * ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
  have hterm : ∀ j ∈ Finset.univ.erase i, 1 - lam j / lam i = (lam i)⁻¹ * (lam i - lam j) := by
    intro j _
    have hi := hlam0 i
    field_simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

/-- **Atiyah-Bott vanishing for `-n ≤ k < 0`**:
For distinct nonzero eigenvalues `λ : Fin (n + 1) → K` and `-n ≤ k < 0`,
`∑ i, (λ i) ^ k / ∏ j ∈ Finset.univ.erase i, (1 - λ j / λ i) = 0`. -/
theorem atiyah_bott_vanishing {n : ℕ} (lam : Fin (n + 1) → K)
    (hlam : Function.Injective lam) (hlam0 : ∀ i, lam i ≠ 0)
    {k : ℤ} (hk1 : -(n : ℤ) ≤ k) (hk2 : k < 0) :
    (∑ i : Fin (n + 1),
      (lam i) ^ k / ∏ j ∈ Finset.univ.erase i, (1 - lam j / lam i)) = 0 := by
  let m : ℕ := (k + n).toNat
  have hm_lt : m < n := by omega
  have hm_eq : (m : ℤ) = k + n := Int.toNat_of_nonneg (by omega)
  have hterm : ∀ i : Fin (n + 1),
      (lam i) ^ k / ∏ j ∈ Finset.univ.erase i, (1 - lam j / lam i) =
        (Polynomial.X ^ m : Polynomial K).eval (lam i) /
          ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
    intro i
    rw [prod_one_sub_div_eq lam hlam0 i, Polynomial.eval_pow, Polynomial.eval_X]
    have hi := hlam0 i
    have hpow : (lam i) ^ k * (lam i) ^ (n : ℤ) = (lam i) ^ (m : ℤ) := by
      rw [← zpow_add₀ hi, hm_eq]
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hi)) (by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hlam h).symm)) (by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hlam h).symm)]
    have hinv : (lam i)⁻¹ ^ n * (lam i) ^ (n : ℤ) = 1 := by
      rw [zpow_natCast, ← mul_pow, inv_mul_cancel₀ hi, one_pow]
    calc (lam i) ^ k * ∏ j ∈ Finset.univ.erase i, (lam i - lam j)
        = (lam i) ^ k * ((lam i)⁻¹ ^ n * (lam i) ^ (n : ℤ)) *
            ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by rw [hinv, mul_one]
      _ = ((lam i) ^ k * (lam i) ^ (n : ℤ)) *
            ((lam i)⁻¹ ^ n * ∏ j ∈ Finset.univ.erase i, (lam i - lam j)) := by ring
      _ = (lam i) ^ m * ((lam i)⁻¹ ^ n * ∏ j ∈ Finset.univ.erase i, (lam i - lam j)) := by
          rw [hpow, zpow_natCast]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [atiyah_bott_additive lam hlam (Polynomial.X ^ m) (by simp [hm_lt.le])]
  simp [Polynomial.coeff_X_pow, hm_lt.ne']

/-- The finite set of multi-indices `α : Fin (n + 1) → ℕ` of total degree `k`. -/
def symmExponents (n k : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  ((Finset.univ : Finset (Fin (n + 1) → Fin (k + 1))).image (fun f i => (f i : ℕ))).filter
    (fun α => ∑ i : Fin (n + 1), α i = k)

private theorem one_sub_C_mul_X_inv_coeff (a : K) :
    (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun m : ℕ => a ^ m) = 1 := by
  ext m
  cases m with
  | zero => simp
  | succ m =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [sub_eq_zero, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    have hsum : ∑ ij ∈ Finset.antidiagonal (m + 1),
        PowerSeries.coeff ij.1 (PowerSeries.X : PowerSeries K) *
          PowerSeries.coeff ij.2 (PowerSeries.mk fun m : ℕ => a ^ m) = a ^ m := by
      rw [Finset.sum_eq_single (1, m)]
      · simp
      · intro ij hij hne
        rw [Finset.mem_antidiagonal] at hij
        have h1 : ij.1 ≠ 1 := fun h => hne (Prod.ext h (by omega))
        rw [PowerSeries.coeff_X]; simp [h1]
      · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
    rw [hsum, PowerSeries.coeff_mk, pow_succ']

private def symmExponentsOn {n : ℕ} (s : Finset (Fin (n + 1))) (k : ℕ) :
    Finset (Fin (n + 1) → ℕ) :=
  ((Finset.univ : Finset (Fin (n + 1) → Fin (k + 1))).image (fun f i => (f i : ℕ))).filter
    (fun α => (∀ i, i ∉ s → α i = 0) ∧ ∑ i ∈ s, α i = k)

private theorem symmExponentsOn_univ (n k : ℕ) :
    symmExponentsOn (Finset.univ : Finset (Fin (n + 1))) k = symmExponents n k := by
  ext α
  simp [symmExponentsOn, symmExponents]

private theorem coeff_prod_geom {n : ℕ} (lam : Fin (n + 1) → K)
    (s : Finset (Fin (n + 1))) (k : ℕ) :
    PowerSeries.coeff k (∏ j ∈ s, PowerSeries.mk (fun m : ℕ => (lam j) ^ m)) =
      ∑ α ∈ symmExponentsOn s k, ∏ j ∈ s, (lam j) ^ (α j) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    by_cases hk : k = 0
    · subst hk
      have hset : symmExponentsOn (∅ : Finset (Fin (n + 1))) 0 = {0} := by
        ext α
        simp only [symmExponentsOn, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.notMem_empty, not_false_eq_true, Finset.sum_empty, and_true,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, h0⟩; ext i; exact h0 i trivial
        · rintro rfl; exact ⟨⟨fun _ => 0, rfl⟩, fun _ _ => rfl⟩
      simp [hset]
    · have hset : symmExponentsOn (∅ : Finset (Fin (n + 1))) k = ∅ := by
        ext α
        simp only [symmExponentsOn, Finset.mem_filter, Finset.notMem_empty, Finset.sum_empty,
          iff_false, not_and]
        intro _ _
        exact Ne.symm hk
      simp [hk, hset]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun m r => PowerSeries.coeff m (PowerSeries.mk fun t => (lam a) ^ t) *
        PowerSeries.coeff r (∏ j ∈ s, PowerSeries.mk fun t => (lam j) ^ t))]
    simp only [PowerSeries.coeff_mk]
    have hih : ∑ m ∈ Finset.range (k + 1), (lam a) ^ m *
          PowerSeries.coeff (k - m) (∏ j ∈ s, PowerSeries.mk fun t => (lam j) ^ t) =
        ∑ m ∈ Finset.range (k + 1), ∑ α ∈ symmExponentsOn s (k - m),
          (lam a) ^ m * ∏ j ∈ s, (lam j) ^ (α j) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ih (k - m), Finset.mul_sum]
    rw [hih]
    trans ∑ p ∈ (Finset.range (k + 1)).sigma (fun m => symmExponentsOn s (k - m)),
        (lam a) ^ p.1 * ∏ j ∈ s, (lam j) ^ (p.2 j)
    · exact Finset.sum_sigma' (Finset.range (k + 1)) (fun m => symmExponentsOn s (k - m))
        (fun m α => (lam a) ^ m * ∏ j ∈ s, (lam j) ^ (α j))
    refine Finset.sum_bij'
      (fun p _ => Function.update p.2 a p.1)
      (fun β _ => ⟨β a, Function.update β a 0⟩)
      (fun p h => ?_) (fun β h => ?_) (fun p h => ?_) (fun β h => ?_) (fun p h => ?_)
    · rcases p with ⟨m, α⟩
      simp only [Finset.mem_sigma, Finset.mem_range, symmExponentsOn, Finset.mem_filter,
        Finset.mem_image, Finset.mem_univ, true_and] at h ⊢
      rcases h with ⟨hm, ⟨f, hf⟩, hzero, hsum⟩
      refine ⟨⟨fun i => if i = a then ⟨m, hm⟩ else ⟨α i, by
        have hle : α i ≤ k - m := by
          by_cases his : i ∈ s
          · rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) his
          · rw [hzero i his]; exact Nat.zero_le _
        omega⟩, ?_⟩, ?_, ?_⟩
      · ext i; by_cases hi : i = a <;> simp [hi, Function.update]
      · intro i hi
        have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
        have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
        simp [Function.update, hia, hzero i his]
      · rw [Finset.sum_insert has, Function.update_self]
        have hcong : ∑ i ∈ s, Function.update α a m i = ∑ i ∈ s, α i :=
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi has) m α
        rw [hcong, hsum]
        omega
    · simp only [Finset.mem_sigma, Finset.mem_range, symmExponentsOn, Finset.mem_filter,
        Finset.mem_image, Finset.mem_univ, true_and] at h ⊢
      rcases h with ⟨⟨f, hf⟩, hzero, hsum⟩
      have hba_le : β a ≤ k := by
        rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_insert_self a s)
      refine ⟨Nat.lt_succ_of_le hba_le, ⟨fun i => ⟨Function.update β a 0 i, by
        by_cases hi : i = a
        · simp [hi]
        · have hbi_le : β i ≤ k - β a := by
            by_cases his : i ∈ s
            · rw [Finset.sum_insert has] at hsum
              have hle : β i ≤ ∑ j ∈ s, β j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) his
              omega
            · have hi' : i ∉ insert a s := by simp [hi, his]
              rw [hzero i hi']; exact Nat.zero_le _
          simp [Function.update, hi]; omega⟩, by ext i; rfl⟩, ?_, ?_⟩
      · intro i his
        by_cases hi : i = a
        · subst hi; simp
        · have hi' : i ∉ insert a s := by simp [hi, his]
          simp [Function.update, hi, hzero i hi']
      · have hcong : ∑ i ∈ s, Function.update β a 0 i = ∑ i ∈ s, β i :=
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi has) 0 β
        rw [hcong]
        rw [Finset.sum_insert has] at hsum
        omega
    · rcases p with ⟨m, α⟩
      simp only [Finset.mem_sigma, Finset.mem_range, symmExponentsOn, Finset.mem_filter] at h
      refine Sigma.ext (by simp) (heq_of_eq ?_)
      ext i
      by_cases hi : i = a
      · subst hi; simp [(h.2.2.1 i has).symm]
      · simp [Function.update, hi]
    · simp only [symmExponentsOn, Finset.mem_filter] at h
      ext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [Function.update, hi]
    · rcases p with ⟨m, α⟩
      rw [Finset.prod_insert has, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi has)]

/-- **Atiyah-Bott holomorphic Lefschetz fixed-point formula on `ℙ^n`**:
For distinct nonzero eigenvalues `λ : Fin (n + 1) → K` and `k : ℕ`,
`∑ i, (λ i) ^ k / ∏ j ∈ Finset.univ.erase i, (1 - λ j / λ i) = ∑ α ∈ symmExponents n k, ∏ j, (λ j) ^ (α j)`. -/
theorem atiyah_bott_fixed_point {n : ℕ} (lam : Fin (n + 1) → K)
    (hlam : Function.Injective lam) (hlam0 : ∀ i, lam i ≠ 0) (k : ℕ) :
    (∑ i : Fin (n + 1),
      (lam i) ^ k / ∏ j ∈ Finset.univ.erase i, (1 - lam j / lam i)) =
      ∑ α ∈ symmExponents n k, ∏ j : Fin (n + 1), (lam j) ^ (α j) := by
  classical
  let invLam : Fin (n + 1) → K := fun i => (lam i)⁻¹
  have hinv_inj : Function.Injective invLam := fun i j hij => hlam (inv_injective hij)
  let G : Fin (n + 1) → PowerSeries K := fun j => PowerSeries.mk (fun m : ℕ => (lam j) ^ m)
  have hG_inv : ∀ j, (1 - PowerSeries.C (lam j) * PowerSeries.X) * G j = 1 :=
    fun j => one_sub_C_mul_X_inv_coeff (lam j)
  let c : Fin (n + 1) → K := fun i =>
    (1 : K) / ∏ j ∈ Finset.univ.erase i, (1 - lam j / lam i)
  -- Polynomial identity: `∑ i, c_i * ∏_{j ≠ i} (1 - λ_j X) = 1`
  let Q : Polynomial K := ∑ i : Fin (n + 1),
    Polynomial.C (c i) * ∏ j ∈ Finset.univ.erase i, (1 - Polynomial.C (lam j) * Polynomial.X)
  have hQ_deg : Q.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have h1 : ∀ j, (1 - Polynomial.C (lam j) * Polynomial.X).natDegree ≤ 1 := fun j =>
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    exact (Finset.sum_le_sum fun j _ => h1 j).trans
      (by simp [Finset.card_erase_of_mem (Finset.mem_univ i)])
  have hQ_eval : ∀ i : Fin (n + 1), Q.eval (invLam i) = 1 := by
    intro i
    dsimp only [Q]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    rw [Finset.sum_eq_single i]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, invLam]
      have hterm : ∀ j ∈ Finset.univ.erase i, 1 - lam j * (lam i)⁻¹ = 1 - lam j / lam i :=
        fun j _ => by rw [div_eq_mul_inv]
      rw [Finset.prod_congr rfl hterm]
      dsimp only [c]
      have hne : (∏ j ∈ Finset.univ.erase i, (1 - lam j / lam i)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        rw [sub_ne_zero, ne_comm]
        intro h
        rw [div_eq_one_iff_eq (hlam0 i)] at h
        exact (Finset.mem_erase.mp hj).1 (hlam h)
      exact div_mul_cancel₀ 1 hne
    · intro i' _ hne
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, invLam]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩), mul_zero]
      simp [mul_inv_cancel₀ (hlam0 i)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hQ_eq : Q = 1 := by
    by_contra hne
    have hsub_ne : Q - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_sub : (Q - 1).natDegree ≤ n :=
      (Polynomial.natDegree_sub_le Q 1).trans (max_le hQ_deg (by simp))
    have hroots : Finset.image invLam Finset.univ ⊆ (Q - 1).roots.toFinset := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne,
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_one, hQ_eval i, sub_self]
    have hcard_le : (Finset.image invLam Finset.univ).card ≤ (Q - 1).roots.toFinset.card :=
      Finset.card_le_card hroots
    have hcard_range : (Finset.image invLam Finset.univ).card = n + 1 := by
      rw [Finset.card_image_of_injective _ hinv_inj, Finset.card_fin]
    have hcard_roots : (Q - 1).roots.toFinset.card ≤ (Q - 1).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (Q - 1))
    omega
  -- Lift `Q = 1` to `PowerSeries K` and multiply by `∏ j, G j`
  have hPS_poly : (∑ i : Fin (n + 1),
      PowerSeries.C (c i) * ∏ j ∈ Finset.univ.erase i, (1 - PowerSeries.C (lam j) * PowerSeries.X)) = 1 := by
    have hcoe := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K)) hQ_eq
    simpa only [Q, map_sum, map_mul, map_prod, map_sub, map_one,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] using hcoe
  have hPS_eq : (∑ i : Fin (n + 1), PowerSeries.C (c i) * G i) = ∏ j : Fin (n + 1), G j := by
    have hmul := congrArg (· * ∏ j : Fin (n + 1), G j) hPS_poly
    rw [one_mul, Finset.sum_mul] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ G (Finset.mem_univ i)]
    have hprod_cancel : (∏ j ∈ Finset.univ.erase i, (1 - PowerSeries.C (lam j) * PowerSeries.X)) *
        (G i * ∏ j ∈ Finset.univ.erase i, G j) = G i := by
      calc (∏ j ∈ Finset.univ.erase i, (1 - PowerSeries.C (lam j) * PowerSeries.X)) *
            (G i * ∏ j ∈ Finset.univ.erase i, G j)
          = G i * ((∏ j ∈ Finset.univ.erase i, (1 - PowerSeries.C (lam j) * PowerSeries.X)) *
              ∏ j ∈ Finset.univ.erase i, G j) := by ring
        _ = G i * ∏ j ∈ Finset.univ.erase i, ((1 - PowerSeries.C (lam j) * PowerSeries.X) * G j) := by
            rw [← Finset.prod_mul_distrib]
        _ = G i * ∏ j ∈ Finset.univ.erase i, (1 : PowerSeries K) := by
            congr 1; exact Finset.prod_congr rfl fun j _ => hG_inv j
        _ = G i := by simp
    exact hprod_cancel.symm
  -- Compare `coeff k` of both sides of `hPS_eq`
  have hcoeff := congrArg (PowerSeries.coeff k) hPS_eq
  rw [map_sum] at hcoeff
  have hLHS : ∑ i : Fin (n + 1), PowerSeries.coeff k (PowerSeries.C (c i) * G i) =
      ∑ i : Fin (n + 1), (lam i) ^ k / ∏ j ∈ Finset.univ.erase i, (1 - lam j / lam i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_C_mul]
    simp only [G, PowerSeries.coeff_mk, c, one_div]
    rw [div_eq_mul_inv, mul_comm]
  rw [hLHS] at hcoeff
  rw [hcoeff]
  rw [coeff_prod_geom lam Finset.univ k, symmExponentsOn_univ]

end VanishingAndLefschetz

end AtiyahBottLocalization
