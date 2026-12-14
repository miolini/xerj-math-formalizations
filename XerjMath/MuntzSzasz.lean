/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Muntz-Szasz theorem

We prove:
1. The Cauchy determinant formula for `(a i + b j)⁻¹` and the symmetric Gram-Cauchy determinant.
2. The Gram determinant distance formula `dist(w, span v)^2 = det G(w, v) / det G(v)` in any
   real inner product space.
3. The Cauchy-Gram distance formula in `L²([0, 1])`:
   `infDist (x^m) (span {x^{λ_0}, ..., x^{λ_{n-1}}}) = (1 / √(2m + 1)) * ∏ k, |m - λ k| / (m + λ k + 1)`.
4. The Muntz-Szasz theorem in `L²([0, 1])`: if `λ : ℕ → ℝ` is positive and injective with
   `∑' k, 1 / (λ k + 1) = ∞` (or `¬ Summable (fun k => 1 / (λ k + 1))`), then `span {x^{λ_k}}`
   is dense in `L²([0, 1])`.
-/

@[expose] public section

namespace MuntzSzasz

open Filter Topology MeasureTheory
open scoped Real InnerProductSpace

/-! ### Section 1: Cauchy determinant formula -/

section CauchyDet

private lemma cauchy_det_aux : ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i j, a i + b j ≠ 0) →
    (Matrix.of fun i j : Fin n => (a i + b j)⁻¹).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j - a i) * (b j - b i)) /
        ∏ i : Fin n, ∏ j : Fin n, (a i + b j)
  | 0, a, b, _ => by simp
  | n + 1, a, b, hab => by
    by_cases ha_inj : Function.Injective a
    swap
    · obtain ⟨i, j, hij, h_ne⟩ := Function.not_injective_iff.mp ha_inj
      have h_det : (Matrix.of fun p q : Fin (n + 1) => (a p + b q)⁻¹).det = 0 :=
        Matrix.det_zero_of_row_eq h_ne (funext fun q => by simp [hij])
      rw [h_det]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have h_prod : ∏ p : Fin (n + 1), ∏ q ∈ Finset.Ioi p, (a q - a p) * (b q - b p) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i)
            (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [hij]))
        simp [h_prod]
      · exact absurd rfl h_ne
      · have h_prod : ∏ p : Fin (n + 1), ∏ q ∈ Finset.Ioi p, (a q - a p) * (b q - b p) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j)
            (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) (by simp [hij]))
        simp [h_prod]
    by_cases hb_inj : Function.Injective b
    swap
    · obtain ⟨i, j, hij, h_ne⟩ := Function.not_injective_iff.mp hb_inj
      have h_det : (Matrix.of fun p q : Fin (n + 1) => (a p + b q)⁻¹).det = 0 :=
        Matrix.det_zero_of_column_eq h_ne (fun p => by simp [hij])
      rw [h_det]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have h_prod : ∏ p : Fin (n + 1), ∏ q ∈ Finset.Ioi p, (a q - a p) * (b q - b p) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i)
            (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [hij]))
        simp [h_prod]
      · exact absurd rfl h_ne
      · have h_prod : ∏ p : Fin (n + 1), ∏ q ∈ Finset.Ioi p, (a q - a p) * (b q - b p) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j)
            (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) (by simp [hij]))
        simp [h_prod]
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => (a i + b j)⁻¹
    let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j => if i = 0 then (a 0 + b j)⁻¹ else M i j - M 0 j
    have hM₁_det : M₁.det = M.det := by
      have h_eq : M₁ = Matrix.of (fun i j => M i j + (if i = 0 then 0 else -M 0 j)) := by
        ext i j
        by_cases hi : i = 0 <;> simp [M₁, M, hi, sub_eq_add_neg]
      let f : Fin (n + 1) → Fin (n + 1) → ℝ := fun i => if i = 0 then M 0 else fun j => M i j - M 0 j
      -- Subtract row 0 from rows i ≠ 0 via `Matrix.det_sub_row` or `det_mul` with unit lower triangular matrix!
      let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun i k => if i = k then 1 else if i ≠ 0 ∧ k = 0 then -1 else 0
      have hL_tri : L.IsLowerTriangular := fun i k hik => by
        dsimp only [L]
        have hne : i ≠ k := fun h => by subst h; exact lt_irrefl _ hik
        have hk0 : k ≠ 0 := fun h => by
          subst h
          exact Fin.not_lt_zero i hik
        simp [hne, hk0]
      have hL_det : L.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular L hL_tri]
        simp [L]
      have hLM : L * M = M₁ := by
        ext i j
        rw [Matrix.mul_apply]
        by_cases hi : i = 0
        · subst hi
          rw [Finset.sum_eq_single 0]
          · simp [L, M₁, M]
          · intro k _ hk; simp [L, hk.symm]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · rw [Finset.sum_eq_add 0 i (Ne.symm hi)]
          · simp [L, M₁, M, hi, sub_eq_add_neg, add_comm]
          · intro k _ ⟨hk0, hki⟩
            simp [L, hki.symm, hk0]
          · intro h; exact absurd (Finset.mem_univ 0) h
          · intro h; exact absurd (Finset.mem_univ i) h
      rw [← hLM, Matrix.det_mul, hL_det, one_mul]
    let M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j =>
        if i = 0 then (if j = 0 then (a 0 + b 0)⁻¹ else 0)
        else if j = 0 then (a 0 - a i) / ((a i + b 0) * (a 0 + b 0))
        else (a 0 - a i) * (b 0 - b j) / ((a i + b 0) * (a 0 + b j)) * (a i + b j)⁻¹
    have hM₂_det : M₁.det = M₂.det := by
      let c : Fin (n + 1) → ℝ := fun j => -(a 0 + b 0) / (a 0 + b j)
      let Rmat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun k j => if k = j then 1 else if k = 0 ∧ j ≠ 0 then c j else 0
      have hR_tri : Rmat.IsUpperTriangular := fun k j hkj => by
        dsimp only [Rmat]
        have hne : k ≠ j := hkj.ne'
        have hk0 : k ≠ 0 := fun h => by subst h; exact (Fin.not_lt_zero j) hkj
        simp [hne, hk0]
      have hR_det : Rmat.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular hR_tri]
        simp [Rmat]
      have hMR : M₁ * Rmat = M₂ := by
        ext i j
        rw [Matrix.mul_apply]
        by_cases hj : j = 0
        · subst hj
          rw [Finset.sum_eq_single 0]
          · by_cases hi : i = 0
            · subst hi; simp [M₁, M, Rmat, M₂]
            · simp only [M₁, M, Rmat, M₂, Matrix.of_apply, hi, ↓reduceIte, mul_one]
              have h1 : a i + b 0 ≠ 0 := hab i 0
              have h2 : a 0 + b 0 ≠ 0 := hab 0 0
              field_simp [h1, h2]
              ring
          · intro k _ hk; simp [Rmat, hk]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · rw [Finset.sum_eq_add 0 j (Ne.symm hj)]
          · by_cases hi : i = 0
            · subst hi
              dsimp only [M₁, M, Rmat, M₂, c, Matrix.of_apply]
              simp [hj, Ne.symm hj]
              have h1 : a 0 + b 0 ≠ 0 := hab 0 0
              have h2 : a 0 + b j ≠ 0 := hab 0 j
              field_simp [h1, h2]
              ring
            · dsimp only [M₁, M, Rmat, M₂, c, Matrix.of_apply]
              simp [hi, hj, Ne.symm hj]
              have h1 : a 0 + b 0 ≠ 0 := hab 0 0
              have h2 : a 0 + b j ≠ 0 := hab 0 j
              have h3 : a i + b 0 ≠ 0 := hab i 0
              have h4 : a i + b j ≠ 0 := hab i j
              field_simp [h1, h2, h3, h4]
              ring
          · intro k _ ⟨hk0, hkj⟩
            simp [Rmat, hkj, hk0]
          · intro h; exact absurd (Finset.mem_univ 0) h
          · intro h; exact absurd (Finset.mem_univ j) h
      rw [← hMR, Matrix.det_mul, hR_det, mul_one]
    rw [← hM₁_det, hM₂_det, Matrix.det_succ_row_zero]
    have h_row0 : ∀ j : Fin n, M₂ 0 j.succ = 0 := fun j => by
      simp [M₂, Fin.succ_ne_zero]
    rw [Finset.sum_eq_single 0]
    swap
    · intro j _ hj; simp [M₂, hj]
    swap
    · intro h; exact absurd (Finset.mem_univ 0) h
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    let r_row : Fin n → ℝ := fun i => (a 0 - a i.succ) / (a i.succ + b 0)
    let r_col : Fin n → ℝ := fun j => (b 0 - b j.succ) / (a 0 + b j.succ)
    let M_sub : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (a i.succ + b j.succ)⁻¹
    have h_sub_eq : M₂.submatrix Fin.succ Fin.succ =
        Matrix.diagonal r_row * M_sub * Matrix.diagonal r_col := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
        r_row, r_col, M_sub, M₂]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Fin.succ_ne_zero]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          field_simp [hab i.succ 0, hab 0 j.succ]
        · intro k _ hki; simp [hki.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hM₂00 : M₂ 0 0 = (a 0 + b 0)⁻¹ := by simp [M₂]
    rw [hM₂00, h_sub_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    dsimp only [M_sub]
    have h_ih := cauchy_det_aux n (a ∘ Fin.succ) (b ∘ Fin.succ) (fun i j => hab i.succ j.succ)
    dsimp only [Function.comp_def] at h_ih
    rw [h_ih]
    have h_prod_num : ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (a j - a i) * (b j - b i) =
        (∏ i : Fin n, (a 0 - a i.succ) * (b 0 - b i.succ)) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j.succ - a i.succ) * (b j.succ - b i.succ) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · have h_Ioi : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext j
          simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
            true_and]
          exact ⟨fun hj => ⟨j.pred (Fin.pos_iff_ne_zero.mp hj), Fin.succ_pred _ _⟩,
            fun ⟨k, hk⟩ => hk ▸ Fin.succ_pos k⟩
        rw [h_Ioi, Finset.prod_map]
        simp only [Function.Embedding.coeFn_mk]
        have h_neg : ∀ i : Fin n, (a i.succ - a 0) * (b i.succ - b 0) =
            (a 0 - a i.succ) * (b 0 - b i.succ) := fun i => by ring
        simp_rw [h_neg]
      · refine Finset.prod_congr rfl fun i _ => ?_
        have h_Ioi : Finset.Ioi i.succ = (Finset.Ioi i).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext j
          simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro hj
            have hj0 : j ≠ 0 := (lt_trans (Fin.succ_pos i) hj).ne'
            refine ⟨j.pred hj0, ?_, Fin.succ_pred _ _⟩
            rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
            exact hj
          · rintro ⟨k, hk, rfl⟩
            exact Fin.succ_lt_succ_iff.mpr hk
        rw [h_Ioi, Finset.prod_map]
        rfl
    have h_prod_den : ∏ i : Fin (n + 1), ∏ j : Fin (n + 1), (a i + b j) =
        (a 0 + b 0) * (∏ i : Fin n, (a i.succ + b 0)) * (∏ j : Fin n, (a 0 + b j.succ)) *
          ∏ i : Fin n, ∏ j : Fin n, (a i.succ + b j.succ) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp_rw [Fin.prod_univ_succ, Finset.prod_mul_distrib]
      ring
    rw [h_prod_num, h_prod_den]
    dsimp only [r_row, r_col, Function.comp_def]
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    have h_den_pos1 : ∏ i : Fin n, (a i.succ + b 0) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hab i.succ 0
    have h_den_pos2 : ∏ j : Fin n, (a 0 + b j.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hab 0 j.succ
    have h_den_sub : ∏ i : Fin n, ∏ j : Fin n, (a i.succ + b j.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ =>
        hab i.succ j.succ
    have h00 : a 0 + b 0 ≠ 0 := hab 0 0
    field_simp [h00, h_den_pos1, h_den_pos2, h_den_sub]
    have h_ab : (∏ i : Fin n, (a 0 - a i.succ)) * (∏ j : Fin n, (b 0 - b j.succ)) =
        ∏ i : Fin n, (a 0 - a i.succ) * (b 0 - b i.succ) :=
      (Finset.prod_mul_distrib).symm
    have h_reorder : ((∏ x : Fin n, (a 0 - a x.succ)) *
        ∏ x : Fin n, ∏ x_1 ∈ Finset.Ioi x, (a x_1.succ - a x.succ) * (b x_1.succ - b x.succ)) *
          ∏ x : Fin n, (b 0 - b x.succ) =
        ((∏ x : Fin n, (a 0 - a x.succ)) * ∏ x : Fin n, (b 0 - b x.succ)) *
          ∏ x : Fin n, ∏ x_1 ∈ Finset.Ioi x, (a x_1.succ - a x.succ) * (b x_1.succ - b x.succ) := by
      ring
    rw [h_reorder, h_ab, ← Finset.prod_mul_distrib]

private lemma symm_cauchy_det (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (Matrix.of fun i j : Fin n => (a i + a j)⁻¹).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j - a i) ^ 2) /
        ∏ i : Fin n, ∏ j : Fin n, (a i + a j) := by
  rw [cauchy_det_aux n a a (fun i j => (add_pos (ha i) (ha j)).ne')]
  congr 1
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  ring

end CauchyDet

/-! ### Section 2: Gram determinant distance formula -/

section GramDet

/-- The Gram matrix of a finite family of vectors in a real inner product space. -/
noncomputable def gramMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (v : Fin n → H) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪v i, v j⟫_ℝ

private lemma gram_det_dist_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (v : Fin n → H) (w : H) :
    (gramMatrix (Fin.cons w v)).det =
      (Metric.infDist w (Submodule.span ℝ (Set.range v) : Set H)) ^ 2 * (gramMatrix v).det := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range v)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  let p : S := S.orthogonalProjectionOnto w
  have hp_mem : (p : H) ∈ S := p.2
  have hw_orth : ∀ q ∈ S, ⟪w - p, q⟫_ℝ = 0 := fun q hq => by
    have h_orth := S.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨q, hq⟩ w
    rw [real_inner_comm, inner_sub_right]
    change ⟪q, w⟫_ℝ - ⟪(⟨q, hq⟩ : S), S.orthogonalProjectionOnto w⟫_ℝ = 0
    rw [h_orth, sub_self]
  have h_dist_eq : ‖w - p‖ = Metric.infDist w (S : Set H) := by
    have h_le : Metric.infDist w (S : Set H) ≤ ‖w - p‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hp_mem
    have h_ge : ‖w - p‖ ≤ Metric.infDist w (S : Set H) := by
      refine (Metric.le_infDist ⟨(p : H), hp_mem⟩).mpr fun q hq => ?_
      rw [dist_eq_norm]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have h_eq : w - q = (w - p) + (p - q) := by abel
      rw [h_eq, norm_add_sq_real, hw_orth (p - q) (S.sub_mem hp_mem hq), mul_zero, add_zero]
      linarith [sq_nonneg ‖(p : H) - q‖]
    exact le_antisymm h_ge h_le
  rw [← h_dist_eq]
  have hp_span : (p : H) ∈ Submodule.span ℝ (Set.range v) := hp_mem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hp_span
  obtain ⟨c_supp, hc_eq⟩ := hp_span
  let c : Fin n → ℝ := fun i => c_supp i
  have hp_sum : (p : H) = ∑ i : Fin n, c i • v i := by
    rw [← hc_eq, Finsupp.sum_fintype]
    intro _; simp
  let L_gram : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i k =>
      if i = k then 1
      else if hi : i = 0 then if hk : k = 0 then 0 else -c (k.pred hk)
      else 0
  have hL_tri : L_gram.IsUpperTriangular := fun i k hik => by
    dsimp only [L_gram]
    have hne : i ≠ k := hik.ne'
    have hi0 : i ≠ 0 := fun h => by subst h; exact (Fin.not_lt_zero k) hik
    simp [hne, hi0]
  have hL_det : L_gram.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL_tri]
    simp [L_gram]
  let G_aug := gramMatrix (Fin.cons w v)
  let G_red : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := L_gram * G_aug
  have hG_det : G_aug.det = G_red.det := by
    change G_aug.det = (L_gram * G_aug).det
    rw [Matrix.det_mul, hL_det, one_mul]
  rw [hG_det, Matrix.det_succ_row_zero]
  have h_row0_0 : G_red 0 0 = ‖w - (p : H)‖ ^ 2 := by
    dsimp only [G_red, Matrix.mul_apply, G_aug, gramMatrix, Matrix.of_apply]
    rw [Fin.sum_univ_succ]
    simp only [L_gram, Matrix.of_apply, ↓reduceIte, Fin.cons_zero, one_mul,
      (Fin.succ_ne_zero _).symm, ↓reduceDIte, Fin.succ_ne_zero, Fin.pred_succ, Fin.cons_succ]
    have h_sum_inner : ∑ i : Fin n, (-c i) * ⟪v i, w⟫_ℝ = -⟪(p : H), w⟫_ℝ := by
      rw [hp_sum, sum_inner]
      simp_rw [real_inner_smul_left, neg_mul, Finset.sum_neg_distrib]
    rw [h_sum_inner, ← sub_eq_add_neg, ← inner_sub_left]
    calc ⟪w - (p : H), w⟫_ℝ = ⟪w - (p : H), (w - (p : H)) + (p : H)⟫_ℝ := by abel_nf
      _ = ⟪w - (p : H), w - (p : H)⟫_ℝ + ⟪w - (p : H), (p : H)⟫_ℝ := inner_add_right _ _ _
      _ = ‖w - (p : H)‖ ^ 2 + 0 := by rw [real_inner_self_eq_norm_sq, hw_orth p hp_mem]
      _ = ‖w - (p : H)‖ ^ 2 := add_zero _
  have h_row0_succ : ∀ j : Fin n, G_red 0 j.succ = 0 := fun j => by
    dsimp only [G_red, Matrix.mul_apply, G_aug, gramMatrix, Matrix.of_apply]
    rw [Fin.sum_univ_succ]
    simp only [L_gram, Matrix.of_apply, ↓reduceIte, Fin.cons_zero, one_mul,
      (Fin.succ_ne_zero _).symm, ↓reduceDIte, Fin.succ_ne_zero, Fin.pred_succ, Fin.cons_succ]
    have h_sum_inner : ∑ i : Fin n, (-c i) * ⟪v i, v j⟫_ℝ = -⟪(p : H), v j⟫_ℝ := by
      rw [hp_sum, sum_inner]
      simp_rw [real_inner_smul_left, neg_mul, Finset.sum_neg_distrib]
    rw [h_sum_inner, ← sub_eq_add_neg, ← inner_sub_left]
    exact hw_orth (v j) (Submodule.subset_span ⟨j, rfl⟩)
  rw [Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, h_row0_0]
    congr 2
    ext i j
    dsimp only [Matrix.submatrix_apply, G_red, Matrix.mul_apply, G_aug, gramMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single i.succ]
    · simp [L_gram]
    · intro k _ hki
      simp [L_gram, hki.symm, Fin.succ_ne_zero]
    · intro h; exact absurd (Finset.mem_univ i.succ) h
  · intro j _ hj
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    simp [h_row0_succ k]
  · intro h; exact absurd (Finset.mem_univ 0) h

end GramDet

/-! ### Section 3: Cauchy-Gram distance formula and Muntz-Szasz theorem in `L²([0, 1])` -/

section MuntzSzaszL2

/-- The unit interval `[0, 1]` as a subset of `ℝ`. -/
abbrev I01 : Set ℝ := Set.Icc (0 : ℝ) 1

/-- Lebesgue measure restricted to `[0, 1]`, as a measure on the subtype `I01`. -/
noncomputable def μ01 : Measure I01 := volume.comap Subtype.val

instance : IsFiniteMeasure μ01 := by
  refine ⟨?_⟩
  rw [μ01, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs => measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ, Subtype.coe_image_univ]
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- The continuous function `x ↦ x ^ α` on `[0, 1]` for `α ≥ 0`. -/
noncomputable def powContinuous (α : ℝ) (hα : 0 ≤ α) : C(I01, ℝ) where
  toFun x := x.1 ^ α
  continuous_toFun := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp only [Real.rpow_zero]
      exact continuous_const
    · exact continuous_subtypeVal.rpow_const fun x => Or.inr hα_pos.le

/-- The `L²([0, 1])` element corresponding to `x ↦ x ^ α` for `α ≥ 0`. -/
noncomputable def powLp (α : ℝ) (hα : 0 ≤ α) : Lp ℝ 2 μ01 :=
  ContinuousMap.toLp 2 μ01 ℝ (powContinuous α hα)

private lemma inner_powLp {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ⟪powLp α hα, powLp β hβ⟫_ℝ = (α + β + 1)⁻¹ := by
  dsimp only [powLp]
  rw [ContinuousMap.inner_toLp]
  have h_eq : (fun x : I01 => powContinuous β hβ x * (starRingEnd ℝ) (powContinuous α hα x)) =
      fun x : I01 => x.1 ^ (α + β) := by
    ext x
    dsimp only [powContinuous, ContinuousMap.coe_mk]
    rw [starRingEnd_apply, star_trivial, mul_comm]
    by_cases h0 : α + β = 0
    · have ha0 : α = 0 := by linarith
      have hb0 : β = 0 := by linarith
      simp [ha0, hb0]
    · exact (Real.rpow_add' x.2.1 h0).symm
  rw [h_eq]
  have h_comap : ∫ x : I01, x.1 ^ (α + β) ∂μ01 = ∫ x in I01, x ^ (α + β) ∂volume := by
    rw [← map_comap_subtypeVal measurableSet_Icc (μ := volume)]
    change ∫ x : I01, (fun y : ℝ => y ^ (α + β)) x.1 ∂μ01 =
      ∫ x : ℝ, (fun y : ℝ => y ^ (α + β)) x ∂(μ01.map Subtype.val)
    have h_meas : AEStronglyMeasurable (fun y : ℝ => y ^ (α + β)) (μ01.map Subtype.val) :=
      (measurable_id.pow_const _).aestronglyMeasurable
    rw [← integral_map continuous_subtypeVal.measurable.aemeasurable h_meas]
  rw [h_comap, I01, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [integral_rpow (Or.inl (by linarith))]
  have h_pos : α + β + 1 ≠ 0 := by linarith
  rw [Real.one_rpow, Real.zero_rpow h_pos, sub_zero, one_div]

/-- **Cauchy-Gram distance formula in `L²([0, 1])`**:
for positive distinct exponents `lam : Fin n → ℝ` and `m : ℕ`,
`dist_{L²}(x^m, span {x^{lam_0}, ..., x^{lam_{n-1}}}) = (1 / √(2m + 1)) * ∏ k, |m - lam k| / (m + lam k + 1)`. -/
theorem cauchy_gram_distance {n : ℕ} (lam : Fin n → ℝ) (hlam_pos : ∀ k, 0 < lam k)
    (hlam_inj : Function.Injective lam) (m : ℕ) :
    Metric.infDist (powLp (m : ℝ) (Nat.cast_nonneg m))
        (Submodule.span ℝ (Set.range fun k : Fin n => powLp (lam k) (hlam_pos k).le) :
          Set (Lp ℝ 2 μ01)) =
      (1 / √(2 * (m : ℝ) + 1)) * ∏ k : Fin n, |(m : ℝ) - lam k| / ((m : ℝ) + lam k + 1) := by
  let v : Fin n → Lp ℝ 2 μ01 := fun k => powLp (lam k) (hlam_pos k).le
  let w : Lp ℝ 2 μ01 := powLp (m : ℝ) (Nat.cast_nonneg m)
  let b : Fin n → ℝ := fun k => lam k + 1 / 2
  have hb_pos : ∀ k, 0 < b k := fun k => by dsimp only [b]; linarith [hlam_pos k]
  let b_aug : Fin (n + 1) → ℝ := Fin.cons ((m : ℝ) + 1 / 2) b
  have hb_aug_pos : ∀ i, 0 < b_aug i :=
    Fin.cases (by dsimp only [b_aug]; simp only [Fin.cons_zero]; positivity) hb_pos
  have h_gram_v : gramMatrix v = Matrix.of fun i j : Fin n => (b i + b j)⁻¹ := by
    ext i j
    dsimp only [gramMatrix, Matrix.of_apply, v, b]
    rw [inner_powLp]
    ring_nf
  have h_gram_aug : gramMatrix (Fin.cons w v) =
      Matrix.of fun i j : Fin (n + 1) => (b_aug i + b_aug j)⁻¹ := by
    ext i j
    dsimp only [gramMatrix, Matrix.of_apply]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.cons_zero, w, b_aug]
      rw [inner_powLp]
      ring_nf
    · simp only [Fin.cons_zero, Fin.cons_succ, w, v, b_aug, b]
      rw [inner_powLp]
      ring_nf
    · simp only [Fin.cons_succ, Fin.cons_zero, v, w, b_aug, b]
      rw [inner_powLp]
      ring_nf
    · simp only [Fin.cons_succ, v, b_aug, b]
      rw [inner_powLp]
      ring_nf
  have h_det_v : (gramMatrix v).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam j - lam i) ^ 2) /
        ∏ i : Fin n, ∏ j : Fin n, (lam i + lam j + 1) := by
    rw [h_gram_v, symm_cauchy_det n b hb_pos]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      dsimp only [b]; ring
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      dsimp only [b]; ring
  have h_det_v_pos : 0 < (gramMatrix v).det := by
    rw [h_det_v]
    refine div_pos ?_ ?_
    · refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_Ioi.mp hj).ne'
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hlam_inj.ne hne))
    · refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
      linarith [hlam_pos i, hlam_pos j]
  have h_det_aug : (gramMatrix (Fin.cons w v)).det =
      ((1 / (2 * (m : ℝ) + 1)) * ∏ k : Fin n, ((m : ℝ) - lam k) ^ 2 / ((m : ℝ) + lam k + 1) ^ 2) *
        (gramMatrix v).det := by
    rw [h_gram_aug, symm_cauchy_det (n + 1) b_aug hb_aug_pos]
    have h_num_aug : ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (b_aug j - b_aug i) ^ 2 =
        (∏ k : Fin n, ((m : ℝ) - lam k) ^ 2) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam j - lam i) ^ 2 := by
      rw [Fin.prod_univ_succ]
      congr 1
      · have h_Ioi : Finset.Ioi (0 : Fin (n + 1)) =
            Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext j
          simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
            true_and]
          exact ⟨fun hj => ⟨j.pred (Fin.pos_iff_ne_zero.mp hj), Fin.succ_pred _ _⟩,
            fun ⟨k, hk⟩ => hk ▸ Fin.succ_pos k⟩
        rw [h_Ioi, Finset.prod_map]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [Function.Embedding.coeFn_mk, b_aug, Fin.cons_succ, Fin.cons_zero, b]
        ring
      · refine Finset.prod_congr rfl fun i _ => ?_
        have h_Ioi : Finset.Ioi i.succ = (Finset.Ioi i).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext j
          simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro hj
            have hj0 : j ≠ 0 := (lt_trans (Fin.succ_pos i) hj).ne'
            refine ⟨j.pred hj0, ?_, Fin.succ_pred _ _⟩
            rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
            exact hj
          · rintro ⟨k, hk, rfl⟩
            exact Fin.succ_lt_succ_iff.mpr hk
        rw [h_Ioi, Finset.prod_map]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [Function.Embedding.coeFn_mk, b_aug, Fin.cons_succ, b]
        ring
    have h_den_aug : ∏ i : Fin (n + 1), ∏ j : Fin (n + 1), (b_aug i + b_aug j) =
        (2 * (m : ℝ) + 1) * (∏ k : Fin n, ((m : ℝ) + lam k + 1) ^ 2) *
          ∏ i : Fin n, ∏ j : Fin n, (lam i + lam j + 1) := by
      simp_rw [Fin.prod_univ_succ]
      have h00 : b_aug 0 + b_aug 0 = 2 * (m : ℝ) + 1 := by simp [b_aug]; ring
      have h0k : ∀ k : Fin n, b_aug 0 + b_aug k.succ = (m : ℝ) + lam k + 1 := fun k => by
        simp [b_aug, b]; ring
      have hk0 : ∀ k : Fin n, b_aug k.succ + b_aug 0 = (m : ℝ) + lam k + 1 := fun k => by
        simp [b_aug, b]; ring
      have hkl : ∀ i j : Fin n, b_aug i.succ + b_aug j.succ = lam i + lam j + 1 := fun i j => by
        simp [b_aug, b]; ring
      simp_rw [h00, h0k, hk0, hkl, Finset.prod_mul_distrib]
      have h_sq_prod : (∏ k : Fin n, ((m : ℝ) + lam k + 1)) * (∏ k : Fin n, ((m : ℝ) + lam k + 1)) =
          ∏ k : Fin n, ((m : ℝ) + lam k + 1) ^ 2 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => (sq _).symm
      rw [← h_sq_prod]
      ring
    rw [h_num_aug, h_den_aug, h_det_v]
    simp_rw [Finset.prod_div_distrib]
    have h_m : 2 * (m : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h_mk : ∏ k : Fin n, ((m : ℝ) + lam k + 1) ^ 2 ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ =>
        pow_ne_zero 2 (by linarith [Nat.cast_nonneg (α := ℝ) m, hlam_pos k])
    have h_ll : ∏ i : Fin n, ∏ j : Fin n, (lam i + lam j + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => by
        linarith [hlam_pos i, hlam_pos j]
    field_simp [h_m, h_mk, h_ll]
  have h_sq_eq : (Metric.infDist w (Submodule.span ℝ (Set.range v) : Set (Lp ℝ 2 μ01))) ^ 2 =
      ((1 / √(2 * (m : ℝ) + 1)) * ∏ k : Fin n, |(m : ℝ) - lam k| / ((m : ℝ) + lam k + 1)) ^ 2 := by
    have h_gram := gram_det_dist_sq v w
    rw [h_det_aug] at h_gram
    have h_left : (Metric.infDist w (Submodule.span ℝ (Set.range v) : Set (Lp ℝ 2 μ01))) ^ 2 =
        (1 / (2 * (m : ℝ) + 1)) * ∏ k : Fin n, ((m : ℝ) - lam k) ^ 2 / ((m : ℝ) + lam k + 1) ^ 2 :=
      mul_right_cancel₀ h_det_v_pos.ne' h_gram.symm
    rw [h_left]
    simp only [one_div, mul_pow, inv_pow,
      Real.sq_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m] : (0 : ℝ) ≤ 2 * m + 1)]
    congr 1
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [div_pow, sq_abs]
  have h_rhs_nonneg : 0 ≤ (1 / √(2 * (m : ℝ) + 1)) *
      ∏ k : Fin n, |(m : ℝ) - lam k| / ((m : ℝ) + lam k + 1) :=
    mul_nonneg (by positivity)
      (Finset.prod_nonneg fun k _ => div_nonneg (abs_nonneg _) (by linarith [hlam_pos k]))
  exact le_antisymm (le_of_sq_le_sq h_sq_eq.le h_rhs_nonneg)
    (le_of_sq_le_sq h_sq_eq.symm.le Metric.infDist_nonneg)

private lemma prod_muntz_tendsto_zero (lam : ℕ → ℝ) (hlam_pos : ∀ k, 0 < lam k)
    (h_div : ¬ Summable fun k => 1 / (lam k + 1)) (m : ℕ) :
    Tendsto (fun n => ∏ k : Fin n, |(m : ℝ) - lam k| / ((m : ℝ) + lam k + 1)) atTop (𝓝 0) := by
  by_cases h_hit : ∃ k₀ : ℕ, lam k₀ = m
  · obtain ⟨k₀, hk₀⟩ := h_hit
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop k₀] with n hn
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨k₀, hn⟩ : Fin n)) ?_
    simp [hk₀]
  push Not at h_hit
  let u : ℕ → ℝ := fun k => (2 * min (m : ℝ) (lam k) + 1) / ((m : ℝ) + lam k + 1)
  have hu_pos : ∀ k, 0 < u k := fun k => by
    dsimp only [u]
    have hmin : 0 ≤ min (m : ℝ) (lam k) := le_min (Nat.cast_nonneg m) (hlam_pos k).le
    have hden : 0 < (m : ℝ) + lam k + 1 := by linarith [hlam_pos k]
    positivity
  have hu_le_one : ∀ k, u k ≤ 1 := fun k => by
    dsimp only [u]
    rw [div_le_one (by linarith [hlam_pos k])]
    linarith [min_le_left (m : ℝ) (lam k), min_le_right (m : ℝ) (lam k)]
  have h_factor : ∀ k, |(m : ℝ) - lam k| / ((m : ℝ) + lam k + 1) = 1 - u k := fun k => by
    dsimp only [u]
    have hden : (m : ℝ) + lam k + 1 ≠ 0 := by linarith [hlam_pos k]
    rcases le_total (m : ℝ) (lam k) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
      field_simp [hden]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
      field_simp [hden]
      ring
  have h_not_sum_u : ¬ Summable u := by
    intro hu_sum
    apply h_div
    refine Summable.of_nonneg_of_le (fun k => div_nonneg zero_le_one (by linarith [hlam_pos k]))
      (fun k => ?_) (hu_sum.mul_left ((m : ℝ) + 1))
    have h_den : (m : ℝ) + lam k + 1 ≤ ((m : ℝ) + 1) * (lam k + 1) := by
      have : 0 ≤ (m : ℝ) * lam k := mul_nonneg (Nat.cast_nonneg m) (hlam_pos k).le
      linarith
    have h_num : (1 : ℝ) ≤ 2 * min (m : ℝ) (lam k) + 1 := by
      have : 0 ≤ min (m : ℝ) (lam k) := le_min (Nat.cast_nonneg m) (hlam_pos k).le
      linarith
    have h_den_pos : (0 : ℝ) < (m : ℝ) + lam k + 1 := by linarith [hlam_pos k]
    calc 1 / (lam k + 1)
        ≤ ((m : ℝ) + 1) / ((m : ℝ) + lam k + 1) := by
          rw [div_le_div_iff₀ (by linarith [hlam_pos k]) h_den_pos]
          simpa [one_mul] using h_den
      _ ≤ ((m : ℝ) + 1) * u k := by
          dsimp only [u]
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) h_num)
            h_den_pos.le
  have h_sum_atTop : Tendsto (fun n => ∑ k ∈ Finset.range n, u k) atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => (hu_pos k).le) |>.mp h_not_sum_u
  have h_exp_zero : Tendsto (fun n => Real.exp (-∑ k ∈ Finset.range n, u k)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h_sum_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_exp_zero (fun n => ?_) (fun n => ?_)
  · exact Finset.prod_nonneg fun k _ => div_nonneg (abs_nonneg _) (by linarith [hlam_pos k])
  · have h_ind : ∀ m' : ℕ, ∏ k : Fin m', (1 - u k) ≤ ∏ k : Fin m', Real.exp (-u k) := by
      intro m'
      induction m' with
      | zero => simp
      | succ m' ih =>
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have h_exp : 1 - u (Fin.last m') ≤ Real.exp (-u (Fin.last m')) := by
          linarith [Real.add_one_le_exp (-u (Fin.last m'))]
        exact mul_le_mul ih h_exp (sub_nonneg.mpr (hu_le_one _))
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    calc ∏ k : Fin n, |(m : ℝ) - lam k| / ((m : ℝ) + lam k + 1)
        = ∏ k : Fin n, (1 - u k) := Finset.prod_congr rfl fun k _ => h_factor k
      _ ≤ ∏ k : Fin n, Real.exp (-u k) := h_ind n
      _ = Real.exp (-∑ k : Fin n, u k) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ = Real.exp (-∑ k ∈ Finset.range n, u k) := by
          rw [Fin.sum_univ_eq_sum_range]

/-- **Muntz-Szasz theorem in `L²([0, 1])`**:
for any positive injective sequence of exponents `lam : ℕ → ℝ` such that `∑' k, 1 / (lam k + 1)`
diverges (`¬ Summable fun k => 1 / (lam k + 1)`), the span of `{x ↦ x ^ (lam k) | k : ℕ}`
is dense in `L²([0, 1])`. -/
theorem muntz_szasz (lam : ℕ → ℝ) (hlam_pos : ∀ k, 0 < lam k)
    (hlam_inj : Function.Injective lam)
    (h_div : ¬ Summable fun k => 1 / (lam k + 1)) :
    Dense (Submodule.span ℝ (Set.range fun k : ℕ => powLp (lam k) (hlam_pos k).le) :
      Set (Lp ℝ 2 μ01)) := by
  let V : Submodule ℝ (Lp ℝ 2 μ01) :=
    Submodule.span ℝ (Set.range fun k : ℕ => powLp (lam k) (hlam_pos k).le)
  have h_pow_mem : ∀ m : ℕ, powLp (m : ℝ) (Nat.cast_nonneg m) ∈ V.topologicalClosure := by
    intro m
    change powLp (m : ℝ) (Nat.cast_nonneg m) ∈ closure (V : Set (Lp ℝ 2 μ01))
    rw [Metric.mem_closure_iff_infDist_zero]
    · have h_dist_tend : Tendsto (fun n : ℕ =>
          Metric.infDist (powLp (m : ℝ) (Nat.cast_nonneg m))
            (Submodule.span ℝ (Set.range fun k : Fin n => powLp (lam k) (hlam_pos k).le) :
              Set (Lp ℝ 2 μ01))) atTop (𝓝 0) := by
        have h_eq : (fun n : ℕ => Metric.infDist (powLp (m : ℝ) (Nat.cast_nonneg m))
            (Submodule.span ℝ (Set.range fun k : Fin n => powLp (lam k) (hlam_pos k).le) :
              Set (Lp ℝ 2 μ01))) =
            fun n : ℕ => (1 / √(2 * (m : ℝ) + 1)) *
              ∏ k : Fin n, |(m : ℝ) - lam k| / ((m : ℝ) + lam k + 1) := by
          ext n
          exact cauchy_gram_distance (fun k : Fin n => lam k) (fun k => hlam_pos k)
            (fun i j hij => Fin.ext (hlam_inj hij)) m
        rw [h_eq]
        simpa using tendsto_const_nhds.mul (prod_muntz_tendsto_zero lam hlam_pos h_div m)
      have h_le : ∀ n : ℕ,
          Metric.infDist (powLp (m : ℝ) (Nat.cast_nonneg m)) (V : Set (Lp ℝ 2 μ01)) ≤
            Metric.infDist (powLp (m : ℝ) (Nat.cast_nonneg m))
              (Submodule.span ℝ (Set.range fun k : Fin n => powLp (lam k) (hlam_pos k).le) :
                Set (Lp ℝ 2 μ01)) := fun n => by
        refine Metric.infDist_le_infDist_of_subset ?_ ⟨0, Submodule.zero_mem _⟩
        refine Submodule.span_mono ?_
        rintro _ ⟨k, rfl⟩
        exact ⟨k, rfl⟩
      exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds h_dist_tend h_le)
        Metric.infDist_nonneg
    · exact ⟨0, Submodule.zero_mem _⟩
  have h_cont_mem : ∀ f : C(I01, ℝ), ContinuousMap.toLp 2 μ01 ℝ f ∈ V.topologicalClosure := by
    intro f
    have h_poly : f ∈ (polynomialFunctions I01).topologicalClosure := by
      rw [polynomialFunctions.topologicalClosure I01]
      trivial
    have h_map : ContinuousMap.toLp 2 μ01 ℝ '' (polynomialFunctions I01 : Set C(I01, ℝ)) ⊆
        (V.topologicalClosure : Set (Lp ℝ 2 μ01)) := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨P, _, rfl⟩ := hp
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, map_add]
        exact V.topologicalClosure.add_mem (hp trivial) (hq trivial)
      | monomial m a =>
        have h_eq : ContinuousMap.toLp 2 μ01 ℝ
            (Polynomial.toContinuousMapOnAlgHom I01 (Polynomial.monomial m a)) =
            a • powLp (m : ℝ) (Nat.cast_nonneg m) := by
          dsimp only [powLp]
          rw [← ContinuousLinearMap.map_smul]
          congr 1
          ext x
          simp [powContinuous, smul_eq_mul, Real.rpow_natCast]
        change ContinuousMap.toLp 2 μ01 ℝ
            (Polynomial.toContinuousMapOnAlgHom I01 (Polynomial.monomial m a)) ∈
            (V.topologicalClosure : Set (Lp ℝ 2 μ01))
        rw [h_eq]
        exact V.topologicalClosure.smul_mem a (h_pow_mem m)
    have h_cl : ContinuousMap.toLp 2 μ01 ℝ f ∈
        closure (ContinuousMap.toLp 2 μ01 ℝ '' (polynomialFunctions I01 : Set C(I01, ℝ))) :=
      image_closure_subset_closure_image (ContinuousMap.toLp 2 μ01 ℝ).continuous ⟨f, h_poly, rfl⟩
    exact closure_minimal h_map V.isClosed_topologicalClosure h_cl
  rw [Dense]
  intro x
  have h_dense_lp : DenseRange (ContinuousMap.toLp 2 μ01 ℝ : C(I01, ℝ) →L[ℝ] Lp ℝ 2 μ01) :=
    ContinuousMap.toLp_denseRange (E := ℝ) μ01 ℝ (by norm_num)
  have hx : x ∈ closure (Set.range (ContinuousMap.toLp 2 μ01 ℝ : C(I01, ℝ) → Lp ℝ 2 μ01)) :=
    h_dense_lp.closure_range ▸ Set.mem_univ x
  have h_sub : Set.range (ContinuousMap.toLp 2 μ01 ℝ : C(I01, ℝ) → Lp ℝ 2 μ01) ⊆
      (V.topologicalClosure : Set (Lp ℝ 2 μ01)) := by
    rintro _ ⟨f, rfl⟩
    exact h_cont_mem f
  exact closure_minimal h_sub V.isClosed_topologicalClosure hx

end MuntzSzaszL2

end MuntzSzasz
