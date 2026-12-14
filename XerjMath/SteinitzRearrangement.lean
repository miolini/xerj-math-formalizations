/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib

@[expose] public section

/-!
# Steinitz's Vector Rearrangement Theorem

This file formalizes Steinitz's theorem in `ℝ^d` (`EuclideanSpace ℝ (Fin d)`):
for any finite family `v : Fin m → EuclideanSpace ℝ (Fin d)` with `‖v i‖ ≤ 1` for all `i`
and `∑ i, v i = 0`, there exists a permutation `σ : Equiv.Perm (Fin m)` such that every
partial sum satisfies `‖∑ i : Fin k, v (σ ⟨i.1, ...⟩)‖ ≤ d`.

The proof follows Grinberg-Sevast'yanov's backwards subset-extraction method:
* `steinitz_reduce_step`: Given `A ⊆ Finset.univ` with `|A| = k > d` and weights `λ` on `A`
  with `0 ≤ λ i ≤ 1`, `∑ i ∈ A, λ i = k - d`, and `∑ i ∈ A, λ i • v i = 0`, we extract
  `j ∈ A` and weights `λ'` on `A \ {j}` with sum `k - 1 - d`, by well-founded induction on
  the number of fractional weights `0 < μ i < 1` and a kernel vector of the linear map
  `μ ↦ (∑ i ∈ F, μ i • v i, ∑ i ∈ F, μ i)`.
* `steinitz_rearrangement`: Backwards induction constructs a nested chain of subsets
  `A_0 ⊂ A_1 ⊂ ... ⊂ A_m` with `‖∑ i ∈ A_k, v i‖ ≤ d` for all `k`, yielding the
  desired permutation `σ`.
-/

namespace SteinitzRearrangement

/-- Given a finite set `A ⊆ Finset.univ` of size `k > d` and weights `w : Fin m → ℝ`
supported on `A` with `0 ≤ w i ≤ 1`, `∑ i ∈ A, w i = k - d`, and `∑ i ∈ A, w i • v i = 0`,
there exists `j ∈ A` and new weights `w'` on `A.erase j` with `0 ≤ w' i ≤ 1`,
`∑ i ∈ A.erase j, w' i = (k - 1 : ℕ) - d`, and `∑ i ∈ A.erase j, w' i • v i = 0`. -/
lemma steinitz_reduce_step {d m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d))
    {A : Finset (Fin m)} (hk : d < A.card)
    {w : Fin m → ℝ} (hw_bounds : ∀ i ∈ A, 0 ≤ w i ∧ w i ≤ 1)
    (hw_sum : ∑ i ∈ A, w i = (A.card : ℝ) - (d : ℝ))
    (hw_vec : ∑ i ∈ A, w i • v i = 0) :
    ∃ j ∈ A, ∃ w' : Fin m → ℝ,
      (∀ i ∈ A.erase j, 0 ≤ w' i ∧ w' i ≤ 1) ∧
      (∑ i ∈ A.erase j, w' i = ((A.erase j).card : ℝ) - (d : ℝ)) ∧
      (∑ i ∈ A.erase j, w' i • v i = 0) := by
  classical
  -- Rescale `w` so the sum becomes `|A| - 1 - d`
  have h_kd_pos : (0 : ℝ) < (A.card : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < (A.card : ℝ) := by exact_mod_cast hk
    linarith
  let c : ℝ := ((A.card : ℝ) - 1 - (d : ℝ)) / ((A.card : ℝ) - (d : ℝ))
  have hc_nonneg : 0 ≤ c := by
    apply div_nonneg _ h_kd_pos.le
    have : (d : ℝ) + 1 ≤ (A.card : ℝ) := by exact_mod_cast hk
    linarith
  have hc_le_one : c ≤ 1 := by
    rw [div_le_one h_kd_pos]
    linarith
  let μ₀ : Fin m → ℝ := fun i => c * w i
  have hμ₀_bounds : ∀ i ∈ A, 0 ≤ μ₀ i ∧ μ₀ i ≤ 1 := fun i hi => by
    have ⟨h0, h1⟩ := hw_bounds i hi
    exact ⟨mul_nonneg hc_nonneg h0, (mul_le_mul_of_nonneg_left h1 hc_nonneg).trans (by simpa using hc_le_one)⟩
  have hμ₀_sum : ∑ i ∈ A, μ₀ i = (A.card : ℝ) - 1 - (d : ℝ) := by
    simp only [μ₀, ← Finset.mul_sum, hw_sum, c]
    exact div_mul_cancel₀ _ h_kd_pos.ne'
  have hμ₀_vec : ∑ i ∈ A, μ₀ i • v i = 0 := by
    simp only [μ₀, mul_smul, ← Finset.smul_sum, hw_vec, smul_zero]
  -- Strong induction on the number of fractional coordinates `0 < μ i < 1`
  let fracSet : (Fin m → ℝ) → Finset (Fin m) := fun μ =>
    A.filter fun i => 0 < μ i ∧ μ i < 1
  have h_reduce_frac : ∀ n : ℕ, ∀ μ : Fin m → ℝ,
      (fracSet μ).card ≤ n →
      (∀ i ∈ A, 0 ≤ μ i ∧ μ i ≤ 1) →
      (∑ i ∈ A, μ i = (A.card : ℝ) - 1 - (d : ℝ)) →
      (∑ i ∈ A, μ i • v i = 0) →
      ∃ μ' : Fin m → ℝ,
        (fracSet μ').card ≤ d + 1 ∧
        (∀ i ∈ A, 0 ≤ μ' i ∧ μ' i ≤ 1) ∧
        (∑ i ∈ A, μ' i = (A.card : ℝ) - 1 - (d : ℝ)) ∧
        (∑ i ∈ A, μ' i • v i = 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro μ h_card hμ_b hμ_s hμ_v
      by_cases h_le : (fracSet μ).card ≤ d + 1
      · exact ⟨μ, h_le, hμ_b, hμ_s, hμ_v⟩
      · push Not at h_le
        let F : Finset (Fin m) := fracSet μ
        have hF_card : d + 1 < F.card := h_le
        let L : (F → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ) :=
          { toFun := fun η => (∑ i : F, η i • v i.1, ∑ i : F, η i)
            map_add' := fun η₁ η₂ => by
              ext <;> simp [Finset.sum_add_distrib, add_smul]
            map_smul' := fun r η => by
              ext <;> simp [Finset.smul_sum, Finset.mul_sum, smul_smul] }
        have h_dim_lt : Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × ℝ) <
            Module.finrank ℝ (F → ℝ) := by
          rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
            Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
          exact hF_card
        have h_ker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
          have h_rn := L.finrank_range_add_finrank_ker
          have h_rg : Module.finrank ℝ (LinearMap.range L) ≤
              Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × ℝ) :=
            Submodule.finrank_le _
          omega
        have h_ker_ne : LinearMap.ker L ≠ ⊥ := by
          intro h_bot
          rw [h_bot, finrank_bot] at h_ker_pos
          omega
        obtain ⟨η₀, hη₀_ker, hη₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_ker_ne
        rw [LinearMap.mem_ker] at hη₀_ker
        dsimp only [L] at hη₀_ker
        have hη₀_vec : ∑ i : F, η₀ i • v i.1 = 0 := congrArg Prod.fst hη₀_ker
        have hη₀_sum : ∑ i : F, η₀ i = 0 := congrArg Prod.snd hη₀_ker
        -- Extend `η₀` to `Fin m → ℝ` by `0` outside `F`
        let η : Fin m → ℝ := fun i => if hi : i ∈ F then η₀ ⟨i, hi⟩ else 0
        have hη_sum : ∑ i ∈ A, η i = 0 := by
          have hFA : F ⊆ A := Finset.filter_subset _ _
          rw [← Finset.sum_subset hFA]
          · rw [← Finset.sum_attach (s := F) (f := η)]
            simpa [η] using hη₀_sum
          · intro i _ hiF
            simp [η, hiF]
        have hη_vec : ∑ i ∈ A, η i • v i = 0 := by
          have hFA : F ⊆ A := Finset.filter_subset _ _
          rw [← Finset.sum_subset hFA]
          · rw [← Finset.sum_attach (s := F) (f := fun i => η i • v i)]
            simpa [η] using hη₀_vec
          · intro i _ hiF
            simp [η, hiF]
        -- Since `η₀ ≠ 0` and `∑ η₀ = 0`, there exists `i ∈ F` with `η i > 0` and `i' ∈ F` with `η i' < 0`
        have h_pos_ne : (F.filter fun i => 0 < η i).Nonempty := by
          by_contra h_empty
          rw [Finset.not_nonempty_iff_eq_empty] at h_empty
          have h_le0 : ∀ i ∈ F, η i ≤ 0 := fun i hi => by
            by_contra hlt
            push Not at hlt
            have : i ∈ F.filter (fun i => 0 < η i) := Finset.mem_filter.mpr ⟨hi, hlt⟩
            rw [h_empty] at this
            exact Finset.notMem_empty i this
          have h_zero : ∀ i ∈ F, η i = 0 := fun i hi => by
            have h_sum_F : ∑ j ∈ F, η j = 0 := by
              rw [← Finset.sum_attach (s := F) (f := η)]
              simpa [η] using hη₀_sum
            by_contra hne
            have hlt : η i < 0 := lt_of_le_of_ne (h_le0 i hi) hne
            have h_sum_lt : ∑ j ∈ F, η j < 0 := by
              rw [← Finset.add_sum_erase F η hi]
              have h_rest : ∑ j ∈ F.erase i, η j ≤ 0 :=
                Finset.sum_nonpos fun j hj => h_le0 j (Finset.mem_of_mem_erase hj)
              linarith
            linarith
          apply hη₀_ne
          ext ⟨i, hi⟩
          simpa [η, hi] using h_zero i hi
        have h_neg_ne : (F.filter fun i => η i < 0).Nonempty := by
          by_contra h_empty
          rw [Finset.not_nonempty_iff_eq_empty] at h_empty
          have h_ge0 : ∀ i ∈ F, 0 ≤ η i := fun i hi => by
            by_contra hlt
            push Not at hlt
            have : i ∈ F.filter (fun i => η i < 0) := Finset.mem_filter.mpr ⟨hi, hlt⟩
            rw [h_empty] at this
            exact Finset.notMem_empty i this
          have h_sum_F : ∑ j ∈ F, η j = 0 := by
            rw [← Finset.sum_attach (s := F) (f := η)]
            simpa [η] using hη₀_sum
          obtain ⟨i, hi⟩ := h_pos_ne
          rw [Finset.mem_filter] at hi
          have h_sum_pos : 0 < ∑ j ∈ F, η j := by
            rw [← Finset.add_sum_erase F η hi.1]
            have h_rest : 0 ≤ ∑ j ∈ F.erase i, η j :=
              Finset.sum_nonneg fun j hj => h_ge0 j (Finset.mem_of_mem_erase hj)
            linarith [hi.2]
          linarith
        let S_pos := F.filter fun i => 0 < η i
        let S_neg := F.filter fun i => η i < 0
        let t₁ : ℝ := S_pos.inf' h_pos_ne (fun i => μ i / η i)
        let t₂ : ℝ := S_neg.inf' h_neg_ne (fun i => (1 - μ i) / (-η i))
        let t : ℝ := min t₁ t₂
        have ht₁_pos : 0 < t₁ := by
          rw [Finset.lt_inf'_iff]
          intro i hi
          rw [Finset.mem_filter] at hi
          have hF_mem := (Finset.mem_filter.mp hi.1).2
          exact div_pos hF_mem.1 hi.2
        have ht₂_pos : 0 < t₂ := by
          rw [Finset.lt_inf'_iff]
          intro i hi
          rw [Finset.mem_filter] at hi
          have hF_mem := (Finset.mem_filter.mp hi.1).2
          exact div_pos (sub_pos.mpr hF_mem.2) (neg_pos.mpr hi.2)
        have ht_pos : 0 < t := lt_min ht₁_pos ht₂_pos
        let μ₁ : Fin m → ℝ := fun i => μ i - t * η i
        have hμ₁_b : ∀ i ∈ A, 0 ≤ μ₁ i ∧ μ₁ i ≤ 1 := by
          intro i hi
          by_cases hiF : i ∈ F
          · have hF_mem := (Finset.mem_filter.mp hiF).2
            rcases lt_trichotomy (η i) 0 with h_neg | h_eq0 | h_pos
            · have hiS : i ∈ S_neg := Finset.mem_filter.mpr ⟨hiF, h_neg⟩
              have ht_le : t ≤ (1 - μ i) / (-η i) :=
                (min_le_right t₁ t₂).trans (Finset.inf'_le _ hiS)
              have h_mul : t * (-η i) ≤ 1 - μ i := (le_div_iff₀ (neg_pos.mpr h_neg)).mp ht_le
              constructor <;> dsimp [μ₁] <;> linarith [hF_mem.1, mul_pos ht_pos (neg_pos.mpr h_neg)]
            · simp [μ₁, h_eq0, hF_mem.1.le, hF_mem.2.le]
            · have hiS : i ∈ S_pos := Finset.mem_filter.mpr ⟨hiF, h_pos⟩
              have ht_le : t ≤ μ i / η i :=
                (min_le_left t₁ t₂).trans (Finset.inf'_le _ hiS)
              have h_mul : t * η i ≤ μ i := (le_div_iff₀ h_pos).mp ht_le
              constructor <;> dsimp [μ₁] <;> linarith [hF_mem.2, mul_pos ht_pos h_pos]
          · have h_eta0 : η i = 0 := by simp [η, hiF]
            simpa [μ₁, h_eta0] using hμ_b i hi
        have hμ₁_s : ∑ i ∈ A, μ₁ i = (A.card : ℝ) - 1 - (d : ℝ) := by
          simp only [μ₁, Finset.sum_sub_distrib, ← Finset.mul_sum, hη_sum, mul_zero, sub_zero,
            hμ_s]
        have hμ₁_v : ∑ i ∈ A, μ₁ i • v i = 0 := by
          simp only [μ₁, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hη_vec,
            smul_zero, sub_zero, hμ_v]
        -- Show at least one element of `F` leaves `F` in `μ₁`
        have h_drop : ∃ i₀ ∈ F, ¬ (0 < μ₁ i₀ ∧ μ₁ i₀ < 1) := by
          rcases le_or_gt t₁ t₂ with h_t12 | h_t21
          · have ht_eq : t = t₁ := min_eq_left h_t12
            obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' h_pos_ne (fun i => μ i / η i)
            rw [Finset.mem_filter] at hi₀
            refine ⟨i₀, hi₀.1, ?_⟩
            have h_zero : μ₁ i₀ = 0 := by
              dsimp [μ₁]
              rw [ht_eq, show t₁ = μ i₀ / η i₀ from hi₀_eq, div_mul_cancel₀ _ hi₀.2.ne']
              ring
            simp [h_zero]
          · have ht_eq : t = t₂ := min_eq_right h_t21.le
            obtain ⟨i₀, hi₀, hi₀_eq⟩ :=
              Finset.exists_mem_eq_inf' h_neg_ne (fun i => (1 - μ i) / (-η i))
            rw [Finset.mem_filter] at hi₀
            refine ⟨i₀, hi₀.1, ?_⟩
            have h_one : μ₁ i₀ = 1 := by
              dsimp [μ₁]
              rw [ht_eq, show t₂ = (1 - μ i₀) / (-η i₀) from hi₀_eq]
              field_simp [hi₀.2.ne]
              ring
            simp [h_one]
        have h_sub_F : fracSet μ₁ ⊂ F := by
          rw [Finset.ssubset_iff_of_subset]
          · obtain ⟨i₀, hi₀F, hi₀_not⟩ := h_drop
            exact ⟨i₀, hi₀F, fun h_mem => hi₀_not (Finset.mem_filter.mp h_mem).2⟩
          · intro i hi
            rw [Finset.mem_filter] at hi
            by_contra hiF
            have h_eta0 : η i = 0 := by simp [η, hiF]
            have h_eq : μ₁ i = μ i := by simp [μ₁, h_eta0]
            rw [h_eq] at hi
            exact hiF (Finset.mem_filter.mpr hi)
        have h_card_lt : (fracSet μ₁).card < (fracSet μ).card := Finset.card_lt_card h_sub_F
        have h_card_le : (fracSet μ₁).card ≤ n - 1 := by omega
        exact ih (n - 1) (by omega) μ₁ h_card_le hμ₁_b hμ₁_s hμ₁_v
  obtain ⟨μ, hμ_frac, hμ_b, hμ_s, hμ_v⟩ :=
    h_reduce_frac (fracSet μ₀).card μ₀ le_rfl hμ₀_bounds hμ₀_sum hμ₀_vec
  -- Prove there exists `j ∈ A` with `μ j = 0` by counting `n₀`, `n₁`, and `|F|`
  have h_exists_zero : ∃ j ∈ A, μ j = 0 := by
    by_contra h_no
    push Not at h_no
    let F := fracSet μ
    let A₁ := A.filter fun i => μ i = 1
    have h_part : A = F ∪ A₁ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, F, fracSet, A₁]
      constructor
      · intro hi
        have ⟨h0, h1⟩ := hμ_b i hi
        have hne0 : μ i ≠ 0 := h_no i hi
        rcases eq_or_lt_of_le h1 with h_eq1 | h_lt1
        · right; exact ⟨hi, h_eq1⟩
        · left; exact ⟨hi, lt_of_le_of_ne h0 hne0.symm, h_lt1⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have h_disj : Disjoint F A₁ := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      linarith [h1.2, h2]
    have h_card_eq : A.card = F.card + A₁.card := by
      rw [h_part, Finset.card_union_of_disjoint h_disj]
    have h_sum_eq : ∑ i ∈ A, μ i = (∑ i ∈ F, μ i) + (A₁.card : ℝ) := by
      rw [h_part, Finset.sum_union h_disj]
      have h_A1 : ∑ i ∈ A₁, μ i = (A₁.card : ℝ) := by
        calc ∑ i ∈ A₁, μ i = ∑ _i ∈ A₁, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = (A₁.card : ℝ) := by simp
      rw [h_A1]
    have h_diff_eq : (F.card : ℝ) - ∑ i ∈ F, μ i = (d : ℝ) + 1 := by
      have h_cast : (A.card : ℝ) = (F.card : ℝ) + (A₁.card : ℝ) := by exact_mod_cast h_card_eq
      linarith [hμ_s, h_sum_eq, h_cast]
    have h_sum_lt : ∑ i ∈ F, (1 - μ i) < (d : ℝ) + 1 := by
      by_cases hF_empty : F = ∅
      · simp only [hF_empty, Finset.sum_empty]
        positivity
      · have hF_ne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp hF_empty
        calc ∑ i ∈ F, (1 - μ i)
            < ∑ _i ∈ F, (1 : ℝ) := by
              refine Finset.sum_lt_sum (fun i hi => by linarith [(Finset.mem_filter.mp hi).2.1]) ?_
              obtain ⟨i₀, hi₀⟩ := hF_ne
              exact ⟨i₀, hi₀, by linarith [(Finset.mem_filter.mp hi₀).2.1]⟩
          _ = (F.card : ℝ) := by simp
          _ ≤ (d : ℝ) + 1 := by exact_mod_cast hμ_frac
    have h_eq2 : ∑ i ∈ F, (1 - μ i) = (F.card : ℝ) - ∑ i ∈ F, μ i := by
      simp [Finset.sum_sub_distrib]
    linarith
  obtain ⟨j, hjA, hj0⟩ := h_exists_zero
  refine ⟨j, hjA, μ, fun i hi => hμ_b i (Finset.mem_of_mem_erase hi), ?_, ?_⟩
  · have h_card_erase : ((A.erase j).card : ℝ) = (A.card : ℝ) - 1 := by
      have h1 : (A.erase j).card + 1 = A.card := Finset.card_erase_add_one hjA
      have h1r : ((A.erase j).card : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast h1
      linarith
    rw [← Finset.add_sum_erase A μ hjA, hj0, zero_add] at hμ_s
    linarith
  · rw [← Finset.add_sum_erase A (fun i => μ i • v i) hjA, hj0, zero_smul, zero_add] at hμ_v
    exact hμ_v

/-- **Steinitz's Vector Rearrangement Theorem**:
for any finite family `v : Fin m → EuclideanSpace ℝ (Fin d)` with `‖v i‖ ≤ 1` for all `i`
and `∑ i, v i = 0`, there exists a permutation `σ : Equiv.Perm (Fin m)` such that every
partial sum satisfies `‖∑ i : Fin k, v (σ ⟨i.1, ...⟩)‖ ≤ d`. -/
theorem steinitz_rearrangement {d m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d))
    (hv_norm : ∀ i : Fin m, ‖v i‖ ≤ 1) (hv_sum : ∑ i : Fin m, v i = 0) :
    ∃ σ : Equiv.Perm (Fin m),
      ∀ (k : ℕ) (hk : k ≤ m),
        ‖∑ i : Fin k, v (σ ⟨i.1, lt_of_lt_of_le i.2 hk⟩)‖ ≤ d := by
  classical
  have h_gen : ∀ (n : ℕ) (A : Finset (Fin m)), A.card = n →
      (d < n → ∃ w : Fin m → ℝ,
        (∀ i ∈ A, 0 ≤ w i ∧ w i ≤ 1) ∧
        (∑ i ∈ A, w i = (n : ℝ) - (d : ℝ)) ∧
        (∑ i ∈ A, w i • v i = 0)) →
      ∃ f : Fin n ≃ A, ∀ (k : ℕ) (hk : k ≤ n),
        ‖∑ i : Fin k, v (f ⟨i.1, lt_of_lt_of_le i.2 hk⟩).1‖ ≤ d := by
    intro n
    induction n with
    | zero =>
      intro A hA _
      have hA_empty : A = ∅ := Finset.card_eq_zero.mp hA
      have : IsEmpty A := ⟨fun x => Finset.notMem_empty x.1 (hA_empty ▸ x.2)⟩
      refine ⟨Equiv.equivOfIsEmpty (Fin 0) A, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simp
    | succ n ih =>
      intro A hA h_hyp
      by_cases hnd : n + 1 ≤ d
      · have h_eq_card : Fintype.card A = n + 1 := by simpa using hA
        let f : Fin (n + 1) ≃ A := (Fintype.equivFinOfCardEq h_eq_card).symm
        refine ⟨f, fun k hk => ?_⟩
        calc ‖∑ i : Fin k, v (f ⟨i.1, lt_of_lt_of_le i.2 hk⟩).1‖
            ≤ ∑ i : Fin k, ‖v (f ⟨i.1, lt_of_lt_of_le i.2 hk⟩).1‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => hv_norm _
          _ = (k : ℝ) := by simp
          _ ≤ (d : ℝ) := by exact_mod_cast hk.trans hnd
      · push Not at hnd
        obtain ⟨w, hw_b, hw_s, hw_v⟩ := h_hyp hnd
        have h_card_gt : d < A.card := by omega
        obtain ⟨j, hjA, w', hw'_b, hw'_s, hw'_v⟩ :=
          steinitz_reduce_step v h_card_gt hw_b (by simpa [hA] using hw_s) hw_v
        have h_erase_card : (A.erase j).card = n := by
          have := Finset.card_erase_add_one hjA
          omega
        obtain ⟨f', hf'⟩ := ih (A.erase j) h_erase_card fun _ =>
          ⟨w', hw'_b, by simpa [h_erase_card] using hw'_s, hw'_v⟩
        -- Extend `f' : Fin n ≃ A.erase j` to `f : Fin (n + 1) ≃ A` putting `j` at `Fin.last n`
        let toA : Fin (n + 1) → A := fun i =>
          if hi : i.1 < n then ⟨(f' ⟨i.1, hi⟩).1, Finset.mem_of_mem_erase (f' ⟨i.1, hi⟩).2⟩
          else ⟨j, hjA⟩
        have h_inj : Function.Injective toA := by
          intro i₁ i₂ h_eq
          by_cases h1 : i₁.1 < n <;> by_cases h2 : i₂.1 < n
          · simp only [toA, h1, h2, ↓reduceDIte, Subtype.mk.injEq] at h_eq
            have h_eq' : f' ⟨i₁.1, h1⟩ = f' ⟨i₂.1, h2⟩ := Subtype.ext h_eq
            have h_fin := f'.injective h_eq'
            exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h_fin)
          · simp only [toA, h1, h2, ↓reduceDIte, Subtype.mk.injEq] at h_eq
            exfalso
            have := (f' ⟨i₁.1, h1⟩).2
            rw [h_eq] at this
            exact Finset.notMem_erase j A this
          · simp only [toA, h1, h2, ↓reduceDIte, Subtype.mk.injEq] at h_eq
            exfalso
            have := (f' ⟨i₂.1, h2⟩).2
            rw [← h_eq] at this
            exact Finset.notMem_erase j A this
          · ext; omega
        have h_card_eq : Fintype.card (Fin (n + 1)) = Fintype.card A := by
          simp [hA]
        let f : Fin (n + 1) ≃ A := Equiv.ofBijective toA
          ((Fintype.bijective_iff_injective_and_card toA).mpr ⟨h_inj, h_card_eq⟩)
        refine ⟨f, fun k hk => ?_⟩
        by_cases hk_lt : k ≤ n
        · have h_sum_eq : ∑ i : Fin k, v (f ⟨i.1, lt_of_lt_of_le i.2 hk⟩).1 =
              ∑ i : Fin k, v (f' ⟨i.1, lt_of_lt_of_le i.2 hk_lt⟩).1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi_lt : i.1 < n := lt_of_lt_of_le i.2 hk_lt
            simp [f, toA, hi_lt]
          rw [h_sum_eq]
          exact hf' k hk_lt
        · have hk_eq : k = n + 1 := by omega
          subst hk_eq
          have h_sum_A : ∑ i : Fin (n + 1), v (f ⟨i.1, i.2⟩).1 = ∑ x ∈ A, v x := by
            rw [← Finset.sum_attach (s := A) (f := v)]
            exact Fintype.sum_equiv f _ (fun x => v x.1) fun i => rfl
          rw [h_sum_A]
          have h_sub_w : ∑ x ∈ A, v x = ∑ x ∈ A, (1 - w x) • v x := by
            simp only [sub_smul, one_smul, Finset.sum_sub_distrib, hw_v, sub_zero]
          rw [h_sub_w]
          calc ‖∑ x ∈ A, (1 - w x) • v x‖
              ≤ ∑ x ∈ A, ‖(1 - w x) • v x‖ := norm_sum_le _ _
            _ = ∑ x ∈ A, (1 - w x) * ‖v x‖ := by
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hw_b x hx).2)]
            _ ≤ ∑ x ∈ A, (1 - w x) * 1 := by
                refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hv_norm x)
                  (sub_nonneg.mpr (hw_b x hx).2)
            _ = ((n + 1 : ℕ) : ℝ) - (((n + 1 : ℕ) : ℝ) - (d : ℝ)) := by
                simp only [mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hA]
                rw [hw_s]
            _ = (d : ℝ) := by ring
  obtain ⟨f, hf⟩ := h_gen m Finset.univ (by simp) fun hd => by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le d) hd
    let c : ℝ := ((m : ℝ) - (d : ℝ)) / (m : ℝ)
    refine ⟨fun _ => c, fun _ _ => ⟨div_nonneg (by
      have : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hd.le
      linarith) hm_pos.le, by
      rw [div_le_one hm_pos]
      linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]⟩, ?_, ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c]
      exact mul_div_cancel₀ _ hm_pos.ne'
    · simp only [← Finset.smul_sum, hv_sum, smul_zero]
  let toUniv : (Finset.univ : Finset (Fin m)) ≃ Fin m :=
    ⟨fun x => x.1, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
  let σ : Equiv.Perm (Fin m) := f.trans toUniv
  refine ⟨σ, fun k hk => ?_⟩
  simpa [σ, toUniv] using hf k hk

end SteinitzRearrangement
