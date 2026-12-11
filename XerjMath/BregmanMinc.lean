module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bregman–Minc Inequality

This file proves the Bregman–Minc inequality (`Q25304301` in the Xerj Math observatory /
Mathlib 1000+ list) via Schrijver's 1978 short inductive proof.

For any `n × n` `(0, 1)`-matrix `A : Matrix (Fin n) (Fin n) ℝ` with row sums `r i : ℕ`:
`A.permanent ≤ ∏ i : Fin n, ((r i)! : ℝ) ^ (1 / (r i : ℝ))`.

## Main results

* `Matrix.bregman_minc`: conditional form assuming `∀ i, 0 < r i` where `(r i : ℝ) = ∑ j, A i j`.
* `Matrix.bregman_minc_unconditional`: unconditional form with
  `if r i = 0 then 0 else ((r i)! : ℝ) ^ (1 / (r i : ℝ))`.
* `Matrix.bregman_minc_filter`: form using `r i = (Finset.univ.filter fun j => A i j = 1).card`.
-/

open Finset Matrix
open scoped Nat

namespace BregmanMinc

/-- Log-form of the Bregman–Minc factor: `L m = log (m!) / m`. -/
private noncomputable def L (m : ℕ) : ℝ :=
  Real.log (m.factorial : ℝ) / (m : ℝ)

/-- Elementary entropy-type lower bound: `x * log x ≥ x * log a + (x - a)` for `x ≥ 0, a > 0`. -/
private lemma mul_log_ge_linear {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    x * Real.log a + (x - a) ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp only [zero_mul, zero_sub]
    linarith
  · have hdiv : 0 < a / x := div_pos ha hxpos
    have hlog := Real.log_le_sub_one_of_pos hdiv
    rw [Real.log_div ha.ne' hxpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hxpos.le
    have hcancel : x * (a / x - 1) = a - x := by
      field_simp [hxpos.ne']
    linarith

/-- Sum form of convexity of `x ↦ x * log x` over a nonempty finite set `s`. -/
private lemma sum_mul_log_ge {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hP : 0 < ∑ i ∈ s, f i) :
    (∑ i ∈ s, f i) * Real.log ((∑ i ∈ s, f i) / (s.card : ℝ)) ≤
      ∑ i ∈ s, f i * Real.log (f i) := by
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hP
  have hscard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
  set P : ℝ := ∑ i ∈ s, f i
  have ha : 0 < P / (s.card : ℝ) := div_pos hP hscard
  have hbound : ∑ i ∈ s, (f i * Real.log (P / (s.card : ℝ)) + (f i - P / (s.card : ℝ))) ≤
      ∑ i ∈ s, f i * Real.log (f i) :=
    Finset.sum_le_sum fun i hi => mul_log_ge_linear (hf i hi) ha
  have hlhs :
      ∑ i ∈ s, (f i * Real.log (P / (s.card : ℝ)) + (f i - P / (s.card : ℝ))) =
        P * Real.log (P / (s.card : ℝ)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    have hcancel : (s.card : ℝ) * (P / (s.card : ℝ)) = P := mul_div_cancel₀ P hscard.ne'
    rw [hcancel]
    ring
  linarith

/-- Key algebraic identity for Schrijver's induction:
`(r - 1) * L (r - 1) + (n - r) * L r = n * L r - log r` for `1 ≤ r ≤ n`. -/
private lemma L_identity {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ((r - 1 : ℕ) : ℝ) * L (r - 1) + ((n - r : ℕ) : ℝ) * L r =
      (n : ℝ) * L r - Real.log (r : ℝ) := by
  unfold L
  rcases eq_or_lt_of_le hr1 with rfl | hr2
  · simp
  · have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
      have : 0 < r - 1 := by omega
      positivity
    have hfac : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      simp [Nat.factorial_succ]
    have hfac_pos : (0 : ℝ) < ((r - 1).factorial : ℝ) := by positivity
    have hlog_fac : Real.log (r.factorial : ℝ) = Real.log (r : ℝ) + Real.log ((r - 1).factorial : ℝ) := by
      rw [hfac, Real.log_mul hr_pos.ne' hfac_pos.ne']
    have hcast_nr : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
    rw [hcast_nr, hlog_fac]
    field_simp [hr_pos.ne', hr1_pos.ne']
    ring

/-- Row sum of a `(0, 1)`-matrix equals the number of `1`s in that row. -/
private lemma rowSum_eq_card_filter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (i : Fin n) [DecidablePred (fun j => A i j = 1)] :
    ∑ j : Fin n, A i j = ((Finset.univ.filter fun j => A i j = 1).card : ℝ) := by
  have hterm : ∀ j : Fin n, A i j = if A i j = 1 then (1 : ℝ) else 0 := by
    intro j
    by_cases h : A i j = 1
    · simp only [h, ↓reduceIte]
    · have h0 : A i j = 0 := (h01 i j).resolve_right h
      simp only [h, ↓reduceIte]
      exact h0
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_boole]

/-- For a `(0, 1)`-matrix `A`, `A.permanent` equals the number of permutations `π`
with `∀ i, A i (π i) = 1`. -/
private lemma permanent_eq_card_validPerms {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    [DecidablePred (fun π : Equiv.Perm (Fin n) => ∀ i, A i (π i) = 1)] :
    A.permanent =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ i, A i (π i) = 1).card : ℝ) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      ∏ i : Fin n, Aᵀ (π i) i = if ∀ i, A i (π i) = 1 then (1 : ℝ) else 0 := by
    intro π
    simp only [Matrix.transpose_apply]
    by_cases h : ∀ i, A i (π i) = 1
    · simp [h]
    · simp only [h, ↓reduceIte]
      push Not at h
      obtain ⟨i, hi⟩ := h
      have h0 : A i (π i) = 0 := (h01 i (π i)).resolve_right hi
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  simp_rw [hterm, Finset.sum_boole]

open Classical in
/-- For a `(0, 1)`-matrix `A` and `i, j` with `A i j = 1`, the permanent of the minor
`A.submatrix i.succAbove j.succAbove` equals the number of valid permutations `π` with `π i = j`. -/
private lemma permanent_submatrix_succAbove_eq_card {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (i j : Fin (m + 1)) (hij : A i j = 1) :
    (A.submatrix i.succAbove j.succAbove).permanent =
      (((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) => ∀ k, A k (π k) = 1).filter
        fun π => π i = j).card : ℝ) := by
  classical
  have h01' : ∀ a b : Fin m, (A.submatrix i.succAbove j.succAbove) a b = 0 ∨
      (A.submatrix i.succAbove j.succAbove) a b = 1 :=
    fun a b => h01 (i.succAbove a) (j.succAbove b)
  rw [permanent_eq_card_validPerms _ h01']
  congr 1
  refine Finset.card_bij
    (fun τ _ => (finSuccEquiv' i).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' j).symm))
    ?_ ?_ ?_
  · intro τ hτ
    rw [Finset.mem_filter] at hτ
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, fun k => ?_⟩, by simp⟩
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨a, rfl⟩
    · simpa using hij
    · simpa using hτ.2 a
  · intro τ₁ _ τ₂ _ h
    refine Equiv.ext fun a => ?_
    have ha := congrArg (fun e : Equiv.Perm (Fin (m + 1)) => e (i.succAbove a)) h
    simp only [Equiv.trans_apply, finSuccEquiv'_succAbove, Equiv.optionCongr_apply,
      Option.map_some, finSuccEquiv'_symm_some] at ha
    exact Fin.succAbove_right_injective ha
  · intro π hπ
    rw [Finset.mem_filter, Finset.mem_filter] at hπ
    obtain ⟨⟨_, hπA⟩, hπij⟩ := hπ
    let g : Fin m → Fin m := fun a =>
      have hne : π (i.succAbove a) ≠ j := fun h =>
        Fin.succAbove_ne i a (π.injective (h.trans hπij.symm))
      (Fin.exists_succAbove_eq hne).choose
    have hg_spec : ∀ a : Fin m, j.succAbove (g a) = π (i.succAbove a) := fun a =>
      have hne : π (i.succAbove a) ≠ j := fun h =>
        Fin.succAbove_ne i a (π.injective (h.trans hπij.symm))
      (Fin.exists_succAbove_eq hne).choose_spec
    have hginj : Function.Injective g := fun a b hab => by
      have h1 : π (i.succAbove a) = π (i.succAbove b) := by
        rw [← hg_spec a, ← hg_spec b, hab]
      exact Fin.succAbove_right_injective (π.injective h1)
    let τ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩, ?_⟩
    · simp only [Matrix.submatrix_apply, τ, Equiv.ofBijective_apply, hg_spec]
      exact hπA (i.succAbove a)
    · refine Equiv.ext fun k => ?_
      rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨a, rfl⟩
      · simpa using hπij.symm
      · simp only [Equiv.trans_apply, finSuccEquiv'_succAbove, Equiv.optionCongr_apply,
          Option.map_some, finSuccEquiv'_symm_some, τ, Equiv.ofBijective_apply]
        exact hg_spec a

open Classical in
/-- Core inductive theorem in log form: for any `(0, 1)`-matrix `A` with `A.permanent > 0`,
`Real.log A.permanent ≤ ∑ k, L (r k)`. -/
private lemma log_permanent_le_sum_L :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
      (_h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
      (_hP : 0 < A.permanent),
      Real.log A.permanent ≤
        ∑ k : Fin n, L (Finset.univ.filter fun j => A k j = 1).card := by
  intro n
  induction n with
  | zero =>
    intro A _ _
    simp [Matrix.permanent_isEmpty]
  | succ m ih =>
    classical
    intro A h01 hP
    let S : Finset (Equiv.Perm (Fin (m + 1))) :=
      Finset.univ.filter fun π => ∀ k, A k (π k) = 1
    let R : Fin (m + 1) → Finset (Fin (m + 1)) :=
      fun k => Finset.univ.filter fun j => A k j = 1
    have hP_card : A.permanent = (S.card : ℝ) := permanent_eq_card_validPerms A h01
    have hS_pos : 0 < S.card := by
      have : (0 : ℝ) < (S.card : ℝ) := hP_card ▸ hP
      exact Nat.cast_pos.mp this
    have hR_pos : ∀ k : Fin (m + 1), 1 ≤ (R k).card := by
      intro k
      obtain ⟨π₀, hπ₀⟩ := Finset.card_pos.mp hS_pos
      have hmem : π₀ k ∈ R k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ₀).2 k⟩
      exact Finset.card_pos.mpr ⟨π₀ k, hmem⟩
    have hR_le : ∀ k : Fin (m + 1), (R k).card ≤ m + 1 := fun k => by
      simpa using Finset.card_le_univ (R k)
    -- Step 1: Upper bound for each fixed `π ∈ S` using the inductive hypothesis.
    have hupper_pi : ∀ π ∈ S,
        ∑ i : Fin (m + 1),
          Real.log ((A.submatrix i.succAbove (π i).succAbove).permanent) ≤
        ((m + 1 : ℕ) : ℝ) * (∑ k : Fin (m + 1), L (R k).card) -
          ∑ k : Fin (m + 1), Real.log ((R k).card : ℝ) := by
      intro π hπ
      have hπA : ∀ k, A k (π k) = 1 := (Finset.mem_filter.mp hπ).2
      have hsub_ih : ∀ i : Fin (m + 1),
          Real.log ((A.submatrix i.succAbove (π i).succAbove).permanent) ≤
            ∑ k : Fin m,
              L (Finset.univ.filter fun j : Fin m => A (i.succAbove k) ((π i).succAbove j) = 1).card := by
        intro i
        have h01' : ∀ a b : Fin m, (A.submatrix i.succAbove (π i).succAbove) a b = 0 ∨
            (A.submatrix i.succAbove (π i).succAbove) a b = 1 :=
          fun a b => h01 (i.succAbove a) ((π i).succAbove b)
        have hP' : 0 < (A.submatrix i.succAbove (π i).succAbove).permanent := by
          rw [permanent_submatrix_succAbove_eq_card A h01 i (π i) (hπA i)]
          exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨π, Finset.mem_filter.mpr ⟨hπ, rfl⟩⟩)
        exact ih (A.submatrix i.succAbove (π i).succAbove) h01' hP'
      -- Express each minor's row sum in terms of `(R (i.succAbove k)).card`.
      have hrow_minor : ∀ (i : Fin (m + 1)) (k : Fin m),
          (Finset.univ.filter fun j : Fin m => A (i.succAbove k) ((π i).succAbove j) = 1).card =
            (R (i.succAbove k)).card - if A (i.succAbove k) (π i) = 1 then 1 else 0 := by
        intro i k
        have hbij :
            (Finset.univ.filter fun j : Fin m => A (i.succAbove k) ((π i).succAbove j) = 1).card =
              ((R (i.succAbove k)).erase (π i)).card := by
          refine Finset.card_bij (fun j _ => (π i).succAbove j) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj
            rw [Finset.mem_erase]
            exact ⟨Fin.succAbove_ne (π i) j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩⟩
          · intro a _ b _ h; exact Fin.succAbove_right_injective h
          · intro j hj
            rw [Finset.mem_erase, Finset.mem_filter] at hj
            obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj.1
            exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2.2⟩, rfl⟩
        rw [hbij]
        by_cases hmem : A (i.succAbove k) (π i) = 1
        · have hmemR : π i ∈ R (i.succAbove k) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
          rw [Finset.card_erase_of_mem hmemR]
          simp only [hmem, ↓reduceIte]
        · have hnotR : π i ∉ R (i.succAbove k) := fun h => hmem (Finset.mem_filter.mp h).2
          rw [Finset.erase_eq_of_notMem hnotR]
          simp only [hmem, ↓reduceIte, Nat.sub_zero]
      have hsum1 :
          ∑ i : Fin (m + 1),
            Real.log ((A.submatrix i.succAbove (π i).succAbove).permanent) ≤
          ∑ i : Fin (m + 1), ∑ k ∈ Finset.univ.erase i,
            L ((R k).card - if A k (π i) = 1 then 1 else 0) := by
        refine Finset.sum_le_sum fun i _ => (hsub_ih i).trans_eq ?_
        simp_rw [hrow_minor]
        refine Finset.sum_bij (fun k _ => i.succAbove k) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i k, Finset.mem_univ _⟩
        · intro a _ b _ h; exact Fin.succAbove_right_injective h
        · intro k hk
          obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
          exact ⟨k', Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      -- Swap the double sum over `i` and `k ≠ i`.
      have hswap :
          ∑ i : Fin (m + 1), ∑ k ∈ Finset.univ.erase i,
            L ((R k).card - if A k (π i) = 1 then 1 else 0) =
          ∑ k : Fin (m + 1), ∑ i ∈ Finset.univ.erase k,
            L ((R k).card - if A k (π i) = 1 then 1 else 0) := by
        have hrewrite : ∀ (f : Fin (m + 1) → Fin (m + 1) → ℝ),
            ∑ i : Fin (m + 1), ∑ k ∈ Finset.univ.erase i, f i k =
              ∑ i : Fin (m + 1), ∑ k : Fin (m + 1), if k ≠ i then f i k else 0 := by
          intro f
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext k
          simp [Finset.mem_erase]
        rw [hrewrite, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun i hi => ?_
        · ext i; simp [Finset.mem_erase, ne_comm]
        · rfl
      -- Evaluate the inner sum for each fixed `k`.
      have hinner : ∀ k : Fin (m + 1),
          ∑ i ∈ Finset.univ.erase k, L ((R k).card - if A k (π i) = 1 then 1 else 0) =
            ((m + 1 : ℕ) : ℝ) * L (R k).card - Real.log ((R k).card : ℝ) := by
        intro k
        let s₁ := (Finset.univ.erase k).filter fun i => A k (π i) = 1
        let s₀ := (Finset.univ.erase k).filter fun i => ¬ A k (π i) = 1
        have hsplit :
            ∑ i ∈ Finset.univ.erase k, L ((R k).card - if A k (π i) = 1 then 1 else 0) =
              (∑ i ∈ s₁, L ((R k).card - if A k (π i) = 1 then 1 else 0)) +
              (∑ i ∈ s₀, L ((R k).card - if A k (π i) = 1 then 1 else 0)) :=
          (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase k)
            (fun i => A k (π i) = 1) _).symm
        have hs₁_sum :
            ∑ i ∈ s₁, L ((R k).card - if A k (π i) = 1 then 1 else 0) =
              (s₁.card : ℝ) * L ((R k).card - 1) := by
          calc
            ∑ i ∈ s₁, L ((R k).card - if A k (π i) = 1 then 1 else 0)
              = ∑ _i ∈ s₁, L ((R k).card - 1) :=
                  Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
            _ = (s₁.card : ℝ) * L ((R k).card - 1) := by simp
        have hs₀_sum :
            ∑ i ∈ s₀, L ((R k).card - if A k (π i) = 1 then 1 else 0) =
              (s₀.card : ℝ) * L (R k).card := by
          calc
            ∑ i ∈ s₀, L ((R k).card - if A k (π i) = 1 then 1 else 0)
              = ∑ _i ∈ s₀, L (R k).card :=
                  Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
            _ = (s₀.card : ℝ) * L (R k).card := by simp
        have hs₁_card : s₁.card = (R k).card - 1 := by
          have hmem_pk : π k ∈ R k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπA k⟩
          rw [← Finset.card_erase_of_mem hmem_pk]
          refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter, Finset.mem_erase] at hi
            rw [Finset.mem_erase, Finset.mem_filter]
            exact ⟨fun h => hi.1.1 (π.injective h), Finset.mem_univ _, hi.2⟩
          · intro a _ b _ h; exact π.injective h
          · intro j hj
            rw [Finset.mem_erase, Finset.mem_filter] at hj
            refine ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨fun h => hj.1 (by rw [← h, Equiv.apply_symm_apply]), Finset.mem_univ _⟩,
              by simpa using hj.2.2⟩, Equiv.apply_symm_apply _ _⟩
        have hs₀_card : s₀.card = (m + 1) - (R k).card := by
          have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase k)
            (p := fun i => A k (π i) = 1)
          have herase : (Finset.univ.erase k).card = m := by simp
          have h1 := hR_pos k
          have h2 := hR_le k
          change s₁.card + s₀.card = (Finset.univ.erase k).card at htot
          omega
        rw [hsplit, hs₁_sum, hs₀_sum, hs₁_card, hs₀_card]
        exact L_identity (hR_pos k) (hR_le k)
      calc
        ∑ i : Fin (m + 1), Real.log ((A.submatrix i.succAbove (π i).succAbove).permanent)
          ≤ ∑ i : Fin (m + 1), ∑ k ∈ Finset.univ.erase i,
              L ((R k).card - if A k (π i) = 1 then 1 else 0) := hsum1
        _ = ∑ k : Fin (m + 1), ∑ i ∈ Finset.univ.erase k,
              L ((R k).card - if A k (π i) = 1 then 1 else 0) := hswap
        _ = ∑ k : Fin (m + 1),
              (((m + 1 : ℕ) : ℝ) * L (R k).card - Real.log ((R k).card : ℝ)) :=
              Finset.sum_congr rfl fun k _ => hinner k
        _ = ((m + 1 : ℕ) : ℝ) * (∑ k : Fin (m + 1), L (R k).card) -
              ∑ k : Fin (m + 1), Real.log ((R k).card : ℝ) := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum]
    -- Step 2: Lower bound for each fixed `i` by fibering `S` over `j = π i ∈ R i`.
    have hlower_i : ∀ i : Fin (m + 1),
        (S.card : ℝ) * Real.log ((S.card : ℝ) / ((R i).card : ℝ)) ≤
          ∑ π ∈ S, Real.log ((A.submatrix i.succAbove (π i).succAbove).permanent) := by
      intro i
      let c : Fin (m + 1) → ℝ := fun j => ((S.filter fun π => π i = j).card : ℝ)
      have hc_sum : ∑ j ∈ R i, c j = (S.card : ℝ) := by
        have hnat : ∑ j ∈ R i, (S.filter fun π => π i = j).card = S.card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext π
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · rintro ⟨j, _, hπS, _⟩; exact hπS
            · intro hπS
              exact ⟨π i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπS).2 i⟩,
                hπS, rfl⟩
          · intro j₁ _ j₂ _ hne
            show Disjoint _ _
            rw [Finset.disjoint_left]
            intro π h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        dsimp only [c]
        exact_mod_cast hnat
      have hfiber_sum :
          ∑ π ∈ S, Real.log ((A.submatrix i.succAbove (π i).succAbove).permanent) =
            ∑ j ∈ R i, c j * Real.log (c j) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := R i)
          (g := fun π : Equiv.Perm (Fin (m + 1)) => π i)
          (fun π hπ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2 i⟩)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : A i j = 1 := (Finset.mem_filter.mp hj).2
        have hconst : ∀ π ∈ S.filter (fun π => π i = j),
            Real.log ((A.submatrix i.succAbove (π i).succAbove).permanent) = Real.log (c j) := by
          intro π hπ
          rw [(Finset.mem_filter.mp hπ).2]
          congr 1
          exact permanent_submatrix_succAbove_eq_card A h01 i j hij
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hfiber_sum, ← hc_sum]
      exact sum_mul_log_ge (R i) c (fun j _ => Nat.cast_nonneg _) (hc_sum.symm ▸ (hP_card ▸ hP))
    -- Step 3: Combine upper and lower bounds by summing over `π ∈ S` and `i : Fin (m + 1)`.
    have hdouble_upper :
        ∑ π ∈ S, ∑ i : Fin (m + 1),
          Real.log ((A.submatrix i.succAbove (π i).succAbove).permanent) ≤
        (S.card : ℝ) * (((m + 1 : ℕ) : ℝ) * (∑ k : Fin (m + 1), L (R k).card) -
          ∑ k : Fin (m + 1), Real.log ((R k).card : ℝ)) := by
      calc
        ∑ π ∈ S, ∑ i : Fin (m + 1),
            Real.log ((A.submatrix i.succAbove (π i).succAbove).permanent)
          ≤ ∑ _π ∈ S, (((m + 1 : ℕ) : ℝ) * (∑ k : Fin (m + 1), L (R k).card) -
              ∑ k : Fin (m + 1), Real.log ((R k).card : ℝ)) :=
              Finset.sum_le_sum hupper_pi
        _ = (S.card : ℝ) * (((m + 1 : ℕ) : ℝ) * (∑ k : Fin (m + 1), L (R k).card) -
              ∑ k : Fin (m + 1), Real.log ((R k).card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hdouble_lower :
        (S.card : ℝ) * (((m + 1 : ℕ) : ℝ) * Real.log (S.card : ℝ) -
          ∑ i : Fin (m + 1), Real.log ((R i).card : ℝ)) ≤
        ∑ π ∈ S, ∑ i : Fin (m + 1),
          Real.log ((A.submatrix i.succAbove (π i).succAbove).permanent) := by
      rw [Finset.sum_comm]
      have hsum_low :
          ∑ i : Fin (m + 1), (S.card : ℝ) * Real.log ((S.card : ℝ) / ((R i).card : ℝ)) ≤
            ∑ i : Fin (m + 1), ∑ π ∈ S,
              Real.log ((A.submatrix i.succAbove (π i).succAbove).permanent) :=
        Finset.sum_le_sum fun i _ => hlower_i i
      have hlhs :
          ∑ i : Fin (m + 1), (S.card : ℝ) * Real.log ((S.card : ℝ) / ((R i).card : ℝ)) =
            (S.card : ℝ) * (((m + 1 : ℕ) : ℝ) * Real.log (S.card : ℝ) -
              ∑ i : Fin (m + 1), Real.log ((R i).card : ℝ)) := by
        rw [← Finset.mul_sum]
        congr 1
        have hlog_div : ∀ i : Fin (m + 1),
            Real.log ((S.card : ℝ) / ((R i).card : ℝ)) =
              Real.log (S.card : ℝ) - Real.log ((R i).card : ℝ) := fun i => by
          have h1 : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS_pos).ne'
          have h2 : ((R i).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by have := hR_pos i; omega)).ne'
          exact Real.log_div h1 h2
        simp_rw [hlog_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      linarith
    have hcomb := hdouble_lower.trans hdouble_upper
    have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
    have hcancel := le_of_mul_le_mul_left hcomb hScard_pos
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [hP_card]
    nlinarith

end BregmanMinc

public section

namespace Matrix

/-- **Bregman–Minc inequality** (unconditional form): for any `n × n` `(0, 1)`-matrix `A` with
row sums `r i : ℕ` (`(r i : ℝ) = ∑ j, A i j`),
`A.permanent ≤ ∏ i : Fin n, if r i = 0 then 0 else ((r i)! : ℝ) ^ (1 / (r i : ℝ))`. -/
theorem bregman_minc_unconditional {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (r : Fin n → ℕ) (hr : ∀ i, (r i : ℝ) = ∑ j, A i j) :
    A.permanent ≤
      ∏ i : Fin n, if r i = 0 then (0 : ℝ) else ((r i)! : ℝ) ^ (1 / (r i : ℝ)) := by
  classical
  have hr_eq : ∀ i : Fin n, r i = (Finset.univ.filter fun j => A i j = 1).card := by
    intro i
    have h := hr i
    rw [BregmanMinc.rowSum_eq_card_filter A h01 i] at h
    exact Nat.cast_injective h
  have hP_nonneg : 0 ≤ A.permanent := by
    rw [BregmanMinc.permanent_eq_card_validPerms A h01]
    exact Nat.cast_nonneg _
  rcases hP_nonneg.eq_or_lt with hP0 | hPpos
  · rw [← hP0]
    refine Finset.prod_nonneg fun i _ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  · have hlog := BregmanMinc.log_permanent_le_sum_L n A h01 hPpos
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hPpos, Real.exp_sum] at hexp
    refine hexp.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
    have hr_pos : 0 < r i := by
      rw [hr_eq i]
      rw [BregmanMinc.permanent_eq_card_validPerms A h01] at hPpos
      obtain ⟨π₀, hπ₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hPpos)
      exact Finset.card_pos.mpr ⟨π₀ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ₀).2 i⟩⟩
    simp only [hr_pos.ne', ↓reduceIte]
    rw [← hr_eq i, BregmanMinc.L]
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((r i)! : ℝ))]
    congr 1
    ring

/-- **Bregman–Minc inequality** (standard positive row-sum form): for any `n × n` `(0, 1)`-matrix
`A` with positive row sums `r i : ℕ` (`(r i : ℝ) = ∑ j, A i j`, `0 < r i`),
`A.permanent ≤ ∏ i : Fin n, ((r i)! : ℝ) ^ (1 / (r i : ℝ))`. -/
theorem bregman_minc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (r : Fin n → ℕ) (hr : ∀ i, (r i : ℝ) = ∑ j, A i j)
    (hpos : ∀ i, 0 < r i) :
    A.permanent ≤ ∏ i : Fin n, ((r i)! : ℝ) ^ (1 / (r i : ℝ)) := by
  have h := bregman_minc_unconditional A h01 r hr
  refine h.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
  simp only [(hpos i).ne', ↓reduceIte]

/-- **Bregman–Minc inequality** (`Finset.filter` row-sum form): for any `n × n` `(0, 1)`-matrix
`A`, letting `r i = (Finset.univ.filter fun j => A i j = 1).card`,
`A.permanent ≤ ∏ i : Fin n, if r i = 0 then 0 else ((r i)! : ℝ) ^ (1 / (r i : ℝ))`. -/
theorem bregman_minc_filter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    [∀ i, DecidablePred (fun j => A i j = 1)] :
    A.permanent ≤
      ∏ i : Fin n,
        if (Finset.univ.filter fun j => A i j = 1).card = 0 then (0 : ℝ)
        else (((Finset.univ.filter fun j => A i j = 1).card)! : ℝ) ^
          (1 / ((Finset.univ.filter fun j => A i j = 1).card : ℝ)) :=
  bregman_minc_unconditional A h01 (fun i => (Finset.univ.filter fun j => A i j = 1).card)
    (fun i => (BregmanMinc.rowSum_eq_card_filter A h01 i).symm)

end Matrix

end
