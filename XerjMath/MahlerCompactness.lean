/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Mahler's Compactness Theorem

This file formalizes Mahler's compactness theorem: any sequence of full-rank lattices in `ℝ^n`
with uniformly bounded determinant `|(B k).det| ≤ M` and shortest nonzero vector bounded below
by `δ > 0` admits a sequence of unimodular basis changes `U k ∈ GL_n(ℤ)` such that a
subsequence of `(U k) * (B k)` converges in `Matrix (Fin n) (Fin n) ℝ` to an invertible matrix
in `GL_n(ℝ)`.

## Main results
* `MahlerCompactness.mahler_compactness`: Mahler's compactness theorem for sequences in
  `GL (Fin n) ℝ`.
-/

@[expose] public section

open Filter Topology Metric MeasureTheory Module
open scoped Matrix RealInnerProductSpace

namespace MahlerCompactness

section UnimodularExtension

private lemma isUnit_of_natAbs_eq_one {g : ℤ} (h : g.natAbs = 1) : IsUnit g := by
  rcases Int.natAbs_eq g with h1 | h1 <;> rw [h] at h1
  · rw [h1]; exact isUnit_one
  · rw [h1]; exact isUnit_one.neg

private lemma exists_unimodular_first_row :
    ∀ (d : ℕ) (hd : 0 < d) (c : Fin d → ℤ),
      (∀ g : ℤ, (∀ i, g ∣ c i) → IsUnit g) →
      ∃ U : Matrix (Fin d) (Fin d) ℤ, IsUnit U.det ∧ U ⟨0, hd⟩ = c := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d ih =>
    intro hd c hc
    by_cases hd0 : d = 0
    · subst hd0
      have h_unit : IsUnit (c 0) := hc (c 0) fun i => by
        have hi : i = 0 := Fin.eq_zero i
        subst hi; exact dvd_refl _
      refine ⟨Matrix.of (fun _ _ => c 0), ?_, ?_⟩
      · simpa [Matrix.det_unique] using h_unit
      · ext j; have hj : j = 0 := Fin.eq_zero j; subst hj; rfl
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have : NeZero d := ⟨hd0⟩
      let tail : Fin d → ℤ := fun i => c i.succ
      by_cases h_tail : tail = 0
      · have h_unit : IsUnit (c 0) := hc (c 0) fun i => by
          refine Fin.cases (dvd_refl _) (fun j => ?_) i
          have hj : c j.succ = 0 := congr_fun h_tail j
          rw [hj]; exact dvd_zero _
        let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
          Matrix.diagonal (Fin.cons (c 0) (fun _ => (1 : ℤ)))
        refine ⟨U, ?_, ?_⟩
        · simp only [U, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
            Finset.prod_const_one, mul_one]
          exact h_unit
        · ext j
          refine Fin.cases ?_ (fun k => ?_) j
          · simp [U]
          · simp only [U, Matrix.diagonal_apply]
            have hk : (⟨0, hd⟩ : Fin (d + 1)) ≠ k.succ := by
              intro h_eq
              exact Fin.succ_ne_zero k (by simpa using h_eq.symm)
            simp only [hk, ↓reduceIte]
            exact (congr_fun h_tail k).symm
      · let g : ℕ := Finset.univ.gcd (fun i : Fin d => (tail i).natAbs)
        have hg_pos : 0 < g := by
          rw [Nat.pos_iff_ne_zero]
          intro hg0
          apply h_tail
          ext i
          have hdvd : g ∣ (tail i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
          rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
          exact hdvd
        let c'' : Fin d → ℤ := fun i => tail i / (g : ℤ)
        have hc''_mul : ∀ i : Fin d, (g : ℤ) * c'' i = tail i := fun i => by
          have hdvd : (g : ℤ) ∣ tail i := Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
          exact Int.mul_ediv_cancel' hdvd
        have hc''_prim : ∀ k : ℤ, (∀ i, k ∣ c'' i) → IsUnit k := by
          intro k hk
          have hk_nat : k.natAbs * g ∣ g := by
            refine Finset.dvd_gcd fun i _ => ?_
            have h1 : k * (g : ℤ) ∣ tail i := by
              rw [← hc''_mul i, mul_comm (g : ℤ) (c'' i)]
              exact mul_dvd_mul_right (hk i) (g : ℤ)
            have h2 := Int.natAbs_dvd_natAbs.mpr h1
            rwa [Int.natAbs_mul, Int.natAbs_natCast] at h2
          have hk_eq : k.natAbs * g ≤ g := Nat.le_of_dvd hg_pos hk_nat
          have hk_le : k.natAbs ≤ 1 := by nlinarith
          have hk_ne : k.natAbs ≠ 0 := by
            intro hk0
            rw [hk0, zero_mul, zero_dvd_iff] at hk_nat
            omega
          exact isUnit_of_natAbs_eq_one (by omega)
        obtain ⟨U', hU'_det, hU'_row0⟩ := ih hd_pos c'' hc''_prim
        have h_coprime : Nat.gcd (c 0).natAbs g = 1 := by
          let m := Nat.gcd (c 0).natAbs g
          have hm_unit : IsUnit (m : ℤ) := by
            apply hc (m : ℤ)
            intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
            · exact Int.ofNat_dvd_left.mpr
                ( dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd (Finset.mem_univ j)) )
          have hm_abs : ((m : ℤ)).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hm_unit
          simpa using hm_abs
        let x0 : ℤ := Int.gcdA (c 0) (g : ℤ)
        let y0 : ℤ := Int.gcdB (c 0) (g : ℤ)
        have h_bezout : c 0 * x0 + (g : ℤ) * y0 = 1 := by
          have h_gcd : (Int.gcd (c 0) (g : ℤ) : ℤ) = 1 := by
            simpa [Int.gcd] using congrArg (Nat.cast (R := ℤ)) h_coprime
          have h_eq := Int.gcd_eq_gcd_ab (c 0) (g : ℤ)
          rw [h_gcd] at h_eq
          exact h_eq.symm
        let rest : Fin d → (Fin (d + 1) → ℤ) := fun i =>
          if i = 0 then Fin.cons (-y0) (fun j => x0 * U' 0 j)
          else Fin.cons 0 (U' i)
        let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
          Matrix.of (Fin.cons c rest)
        refine ⟨U, ?_, ?_⟩
        · have h_det_eq : U.det = U'.det := by
            rw [Matrix.det_succ_column_zero]
            have h_sum : ∑ i : Fin (d + 1), (-1 : ℤ) ^ (i : ℕ) * U i 0 *
                (U.submatrix i.succAbove Fin.succ).det =
                U 0 0 * (U.submatrix (0 : Fin (d + 1)).succAbove Fin.succ).det -
                U (0 : Fin d).succ 0 *
                  (U.submatrix (0 : Fin d).succ.succAbove Fin.succ).det := by
              rw [Fin.sum_univ_succ]
              have h_tail_sum : ∑ i : Fin d, (-1 : ℤ) ^ ((i.succ : Fin (d + 1)) : ℕ) *
                  U i.succ 0 * (U.submatrix i.succ.succAbove Fin.succ).det =
                  - (U (0 : Fin d).succ 0 *
                    (U.submatrix (0 : Fin d).succ.succAbove Fin.succ).det) := by
                rw [Finset.sum_eq_single (0 : Fin d)]
                · have h_u0 : U (0 : Fin d).succ 0 = -y0 := rfl
                  rw [h_u0]
                  simp only [Fin.val_succ, Fin.val_zero, zero_add, pow_one]
                  ring
                · intro b _ hb0
                  have hb_val : U b.succ 0 = 0 := by
                    simp [U, rest, hb0]
                  rw [hb_val, mul_zero, zero_mul]
                · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
              simp only [Fin.val_zero, pow_zero, one_mul, h_tail_sum]
              ring
            rw [h_sum]
            have h_sub0 : U.submatrix (0 : Fin (d + 1)).succAbove Fin.succ =
                Matrix.of (fun i j => if i = 0 then x0 * U' 0 j else U' i j) := by
              ext i j
              simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.of_apply, U,
                Fin.cons_succ, rest]
              split_ifs <;> simp
            have h_sub1 : U.submatrix (0 : Fin d).succ.succAbove Fin.succ =
                Matrix.of (fun i j => if i = 0 then (g : ℤ) * U' 0 j else U' i j) := by
              ext i j
              by_cases hi : i = 0
              · subst hi
                simp only [Matrix.submatrix_apply, Matrix.of_apply, ↓reduceIte, U]
                have h_sa : (0 : Fin d).succ.succAbove 0 = 0 := by
                  rw [Fin.succAbove_succ_self]; rfl
                rw [h_sa]
                simp only [Fin.cons_zero]
                have h_row0 : U' 0 j = c'' j := congr_fun hU'_row0 j
                rw [h_row0, hc''_mul j]
              · simp only [Matrix.submatrix_apply, Matrix.of_apply, hi, ↓reduceIte, U]
                have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
                have h_sa : (0 : Fin d).succ.succAbove i = i.succ := by
                  rw [Fin.succAbove_of_le_castSucc]
                  exact Nat.succ_le_of_lt hi_pos
                rw [h_sa]
                simp only [Fin.cons_succ, rest, hi, ↓reduceIte]
            have h_det0 : (Matrix.of (fun i j => if i = 0 then x0 * U' 0 j else U' i j)).det =
                x0 * U'.det := by
              have h_eq : Matrix.of (fun i j => if i = 0 then x0 * U' 0 j else U' i j) =
                  Matrix.updateRow U' 0 (x0 • U' 0) := by
                ext i j
                by_cases hi : i = 0
                · subst hi; simp [Matrix.updateRow_self]
                · simp [hi, Matrix.updateRow_ne]
              rw [h_eq, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
            have h_det1 : (Matrix.of (fun i j => if i = 0 then (g : ℤ) * U' 0 j else U' i j)).det =
                (g : ℤ) * U'.det := by
              have h_eq : Matrix.of (fun i j => if i = 0 then (g : ℤ) * U' 0 j else U' i j) =
                  Matrix.updateRow U' 0 ((g : ℤ) • U' 0) := by
                ext i j
                by_cases hi : i = 0
                · subst hi; simp [Matrix.updateRow_self]
                · simp [hi, Matrix.updateRow_ne]
              rw [h_eq, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
            rw [h_sub0, h_det0, h_sub1, h_det1]
            have hU00 : U 0 0 = c 0 := rfl
            have hU10 : U (0 : Fin d).succ 0 = -y0 := by
              simp only [U, Matrix.of_apply, Fin.cons_succ, rest, ↓reduceIte, Fin.cons_zero]
            rw [hU00, hU10]
            calc c 0 * (x0 * U'.det) - (-y0) * ((g : ℤ) * U'.det)
                = (c 0 * x0 + (g : ℤ) * y0) * U'.det := by ring
              _ = 1 * U'.det := by rw [h_bezout]
              _ = U'.det := one_mul _
          rw [h_det_eq]
          exact hU'_det
        · ext j; simp [U]

end UnimodularExtension

section MinkowskiLowerBound

private lemma abs_det_ge_of_shortest_vector {n : ℕ} (hn : 0 < n) (B : GL (Fin n) ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (h_short : ∀ c : Fin n → ℤ, c ≠ 0 →
      δ ≤ ‖(B : Matrix (Fin n) (Fin n) ℝ).vecMul (fun i => (c i : ℝ))‖) :
    δ ^ n ≤ |(B : Matrix (Fin n) (Fin n) ℝ).det| := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : NeZero n := ⟨hn.ne'⟩
  let BM : Matrix (Fin n) (Fin n) ℝ := (B : Matrix (Fin n) (Fin n) ℝ)
  have hB_det : BM.det ≠ 0 := (Matrix.isUnit_det_of_left_inverse B.inv_mul).ne_zero
  have h_det_pos : 0 < |BM.det| := abs_pos.mpr hB_det
  have hb_li : LinearIndependent ℝ (fun i : Fin n => BM i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h_vec : BM.vecMul c = 0 := by
      ext j
      have := congr_fun hc j
      simpa [Matrix.vecMul, dotProduct, mul_comm] using this
    have h_eq : c = 0 := by
      calc c = (BM * ((B⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)).vecMul c := by
            rw [Units.mul_inv]; simp
        _ = (BM.vecMul c) ᵥ* ((B⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
            rw [Matrix.vecMul_vecMul]
        _ = 0 := by rw [h_vec, Matrix.zero_vecMul]
    exact congr_fun h_eq i
  let b : Basis (Fin n) ℝ (Fin n → ℝ) :=
    Basis.mk hb_li (hb_li.span_eq_top_of_card_eq_finrank (by simp)).ge
  have hb_apply : ∀ i, b i = BM i := fun i => Basis.mk_apply hb_li _ i
  let L : Submodule ℤ (Fin n → ℝ) := Submodule.span ℤ (Set.range b)
  have hL_disc : DiscreteTopology L.toAddSubgroup := by
    have : DiscreteTopology L := inferInstance
    exact this
  have hL_count : Countable L.toAddSubgroup := by
    have : Countable L := by
      have h_surj : Function.Surjective (fun c : Fin n → ℤ =>
          (⟨∑ i, (c i) • b i, Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)⟩ : L)) := by
        rintro ⟨x, hx⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hx
        rcases hx with ⟨c, rfl⟩
        exact ⟨c, rfl⟩
      exact h_surj.countable
    exact this
  let r : ℝ := |BM.det| ^ ((1 : ℝ) / n)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos h_det_pos _
  let s : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n => Set.Icc (-r) r)
  have hs_symm : ∀ x ∈ s, -x ∈ s := fun x hx i _ => by
    have hxi := hx i (Set.mem_univ i)
    simp only [Set.mem_Icc] at hxi ⊢
    exact ⟨neg_le_neg hxi.2, neg_le.mp hxi.1⟩
  have hs_conv : Convex ℝ s := convex_pi fun _ _ => convex_Icc (-r) r
  have hs_cpt : IsCompact s := isCompact_univ_pi fun _ => isCompact_Icc
  have hs_vol : volume s = ENNReal.ofReal ((2 * r) ^ n) := by
    rw [volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h_eq : r - (-r) = 2 * r := by ring
    rw [h_eq, ← ENNReal.ofReal_pow (by positivity)]
  have h_fund_vol : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal |BM.det| := by
    rw [ZSpan.volume_fundamentalDomain b]
    have h_mat : Matrix.of b = BM := by
      ext i j
      exact congr_fun (hb_apply i) j
    rw [h_mat]
  have h_vol_ineq : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin n → ℝ) ≤ volume s := by
    rw [h_fund_vol, hs_vol, Module.finrank_fin_fun]
    have h2 : (2 : ENNReal) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [h2, ← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h_rpow : r ^ n = |BM.det| := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_det_pos.le, one_div_mul_cancel hn_ne, Real.rpow_one]
    rw [mul_pow, h_rpow, mul_comm]
  obtain ⟨⟨x, hxL⟩, hx_ne, hx_mem⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      (ZSpan.isAddFundamentalDomain' b volume) hs_symm hs_conv hs_cpt h_vol_ineq
  have hx_mem' : x ∈ s := hx_mem
  have hx_norm : ‖x‖ ≤ r := by
    rw [pi_norm_le_iff_of_nonneg hr_pos.le]
    intro i
    have hxi := hx_mem' i (Set.mem_univ i)
    simp only [Set.mem_Icc, Real.norm_eq_abs] at hxi ⊢
    exact abs_le.mpr hxi
  have hx_span : x ∈ Submodule.span ℤ (Set.range b) := hxL
  rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
  rcases hx_span with ⟨c, rfl⟩
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hx_ne
    apply Subtype.ext
    simp [hc0]
  have h_vec_eq : BM.vecMul (fun i => (c i : ℝ)) = ∑ i : Fin n, (c i) • b i := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hb_apply]
  have h_le_r : δ ≤ r := by
    have h1 := h_short c hc_ne
    rw [h_vec_eq] at h1
    exact h1.trans hx_norm
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc δ ^ n ≤ r ^ n := pow_le_pow_left₀ hδ.le h_le_r n
    _ = |BM.det| := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_det_pos.le, one_div_mul_cancel hn_ne,
          Real.rpow_one]

end MinkowskiLowerBound

section HermiteReduction

private def hermiteConst : ℕ → ℝ
  | 0 => 1
  | d + 1 => (2 : ℝ) ^ d * hermiteConst d

private lemma hermiteConst_pos (d : ℕ) : 0 < hermiteConst d := by
  induction d with
  | zero => norm_num [hermiteConst]
  | succ d ih =>
    unfold hermiteConst
    positivity

private lemma exists_shortest_lattice_vector {d : ℕ} (hd : 0 < d) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (b : Basis (Fin d) ℝ V) :
    ∃ c : Fin d → ℤ, c ≠ 0 ∧ ∀ c' : Fin d → ℤ, c' ≠ 0 →
      ‖∑ i, (c i : ℝ) • b i‖ ≤ ‖∑ i, (c' i : ℝ) • b i‖ := by
  let i0 : Fin d := ⟨0, hd⟩
  let w₀ : V := b i0
  let e : V ≃L[ℝ] (Fin d → ℝ) := b.equivFun.toContinuousLinearEquiv
  let C : ℝ := ‖(e : V →L[ℝ] (Fin d → ℝ))‖
  let N : ℕ := Nat.ceil (C * ‖w₀‖)
  have hN_ge : 1 ≤ N := by
    apply Nat.one_le_ceil_iff.mpr
    have h1 : ‖e w₀‖ ≤ C * ‖w₀‖ := (e : V →L[ℝ] (Fin d → ℝ)).le_opNorm w₀
    have hw0_coord : e w₀ i0 = 1 := by
      simp [e, w₀]
    have h_norm_ge : 1 ≤ ‖e w₀‖ := by
      have h_le := norm_le_pi_norm (e w₀) i0
      rw [hw0_coord, norm_one] at h_le
      exact h_le
    linarith
  let S : Finset (Fin d → ℤ) :=
    (Fintype.piFinset fun _ : Fin d => Finset.Icc (-N : ℤ) N).erase 0
  let c₀ : Fin d → ℤ := fun i => if i = i0 then 1 else 0
  have hc₀_ne : c₀ ≠ 0 := by
    intro h
    have := congr_fun h i0
    simp [c₀] at this
  have hc₀_mem : c₀ ∈ S := by
    rw [Finset.mem_erase]
    refine ⟨hc₀_ne, Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_⟩
    have hN_int : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN_ge
    by_cases hi : i = i0
    · simp only [c₀, hi, ↓reduceIte]
      omega
    · simp only [c₀, hi, ↓reduceIte]
      omega
  obtain ⟨c, hcS, hc_min⟩ :=
    S.exists_min_image (fun c' => ‖∑ i, (c' i : ℝ) • b i‖) ⟨c₀, hc₀_mem⟩
  have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hcS).1
  refine ⟨c, hc_ne, fun c' hc'_ne => ?_⟩
  by_cases hc'_mem : c' ∈ S
  · exact hc_min c' hc'_mem
  · have h_norm_gt : ‖w₀‖ < ‖∑ i, (c' i : ℝ) • b i‖ := by
      by_contra h_le
      push Not at h_le
      apply hc'_mem
      rw [Finset.mem_erase]
      refine ⟨hc'_ne, Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_⟩
      have h_coord : |(c' i : ℝ)| ≤ C * ‖w₀‖ := by
        have h1 : ‖e (∑ j, (c' j : ℝ) • b j)‖ ≤ C * ‖∑ j, (c' j : ℝ) • b j‖ :=
          (e : V →L[ℝ] (Fin d → ℝ)).le_opNorm _
        have h2 : e (∑ j, (c' j : ℝ) • b j) i = (c' i : ℝ) := by
          simp [e, Basis.repr_self, Finsupp.single_apply]
        have h3 : |(c' i : ℝ)| ≤ ‖e (∑ j, (c' j : ℝ) • b j)‖ := by
          rw [← h2, ← Real.norm_eq_abs]
          exact norm_le_pi_norm _ i
        have hC_nn : 0 ≤ C := norm_nonneg _
        calc |(c' i : ℝ)| ≤ ‖e (∑ j, (c' j : ℝ) • b j)‖ := h3
          _ ≤ C * ‖∑ j, (c' j : ℝ) • b j‖ := h1
          _ ≤ C * ‖w₀‖ := mul_le_mul_of_nonneg_left h_le hC_nn
      have h_le_N : |(c' i : ℝ)| ≤ (N : ℝ) := h_coord.trans (Nat.le_ceil _)
      have h_int : |c' i| ≤ (N : ℤ) := by exact_mod_cast h_le_N
      exact abs_le.mp h_int
    have h_c_le_w₀ : ‖∑ i, (c i : ℝ) • b i‖ ≤ ‖w₀‖ := by
      have h1 := hc_min c₀ hc₀_mem
      have h2 : ∑ i, (c₀ i : ℝ) • b i = w₀ := by
        simp [c₀, w₀]
      rwa [h2] at h1
    exact h_c_le_w₀.trans h_norm_gt.le

private lemma shortest_vector_primitive {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (b : Basis (Fin d) ℝ V)
    {c : Fin d → ℤ} (hc_ne : c ≠ 0)
    (hc_min : ∀ c' : Fin d → ℤ, c' ≠ 0 → ‖∑ i, (c i : ℝ) • b i‖ ≤ ‖∑ i, (c' i : ℝ) • b i‖) :
    ∀ g : ℤ, (∀ i, g ∣ c i) → IsUnit g := by
  intro g hg
  choose d' hd' using hg
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hc_ne
    ext i
    rw [hd' i, hg0, zero_mul]
    rfl
  have hd'_ne : d' ≠ 0 := by
    intro hd0
    apply hc_ne
    ext i
    simp [hd' i, congr_fun hd0 i]
  have h_eq : ∑ i, (c i : ℝ) • b i = (g : ℝ) • ∑ i, (d' i : ℝ) • b i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd' i, Int.cast_mul, mul_smul]
  have h_le := hc_min d' hd'_ne
  rw [h_eq, norm_smul, Real.norm_eq_abs] at h_le
  have h_pos : 0 < ‖∑ i, (d' i : ℝ) • b i‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hd'_ne
    ext i
    have := (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun j => (d' j : ℝ)) h0 i
    exact_mod_cast this
  have h_abs_le : |(g : ℝ)| ≤ 1 := by
    nlinarith
  have hg_abs : |g| ≤ 1 := by exact_mod_cast h_abs_le
  rw [abs_le] at hg_abs
  have hg_na : g.natAbs ≤ 1 := by omega
  have hg_na_ne : g.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hg_ne
  exact isUnit_of_natAbs_eq_one (by omega)

private lemma abs_det_orthonormal_eq {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e₁ e₂ : OrthonormalBasis (Fin d) ℝ V) (b : Basis (Fin d) ℝ V) :
    |e₁.toBasis.det b| = |e₂.toBasis.det b| := by
  let Q : Matrix (Fin d) (Fin d) ℝ := e₁.toBasis.toMatrix e₂.toBasis
  have hQ_orth : Qᵀ * Q = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q,
      Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.coe_toBasis]
    have h_inner : ∑ k : Fin d, ⟪e₁ k, e₂ i⟫ * ⟪e₁ k, e₂ j⟫ = ⟪e₂ i, e₂ j⟫ := by
      have := e₁.sum_inner_mul_inner (e₂ i) (e₂ j)
      simpa [real_inner_comm (e₂ i)] using this
    rw [h_inner]
    exact orthonormal_iff_ite.mp e₂.orthonormal i j
  have hQ_det_sq : Q.det ^ 2 = 1 := by
    calc Q.det ^ 2 = Q.det * Q.det := sq _
      _ = Qᵀ.det * Q.det := by rw [Matrix.det_transpose]
      _ = (Qᵀ * Q).det := (Matrix.det_mul _ _).symm
      _ = (1 : Matrix (Fin d) (Fin d) ℝ).det := by rw [hQ_orth]
      _ = 1 := Matrix.det_one
  have hQ_abs : |Q.det| = 1 := by
    have := sq_eq_one_iff.mp hQ_det_sq
    rcases this with h | h <;> simp [h]
  have h_mul : e₁.toBasis.det b = Q.det * e₂.toBasis.det b := by
    rw [← Basis.det_mul_det e₁.toBasis e₂.toBasis b]
    rfl
  rw [h_mul, abs_mul, hQ_abs, one_mul]

private lemma basis_det_int_matrix {d : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (e b b₁ : Basis (Fin d) ℝ V)
    (U : Matrix (Fin d) (Fin d) ℤ) (hU : ∀ i, b₁ i = ∑ j, (U i j : ℝ) • b j) :
    e.det b₁ = (U.det : ℝ) * e.det b := by
  let UR : Matrix (Fin d) (Fin d) ℝ := U.map Int.cast
  have h_eq : e.det b₁ = URᵀ.det * e.det b := by
    rw [← Basis.det_mul_det e b b₁, mul_comm]
    congr 1
    rw [Basis.det_apply]
    congr 1
    ext i j
    simp [Basis.toMatrix_apply, hU j, UR, Finsupp.single_apply]
  rw [h_eq, Matrix.det_transpose]
  congr 1
  exact (Int.cast_det U).symm

private lemma exists_reduced_basis_inner :
    ∀ (d : ℕ) (V : Type _) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d →
      ∀ (b : Basis (Fin d) ℝ V) (e : OrthonormalBasis (Fin d) ℝ V) (δ : ℝ), 0 < δ →
      (∀ c : Fin d → ℤ, c ≠ 0 → δ ≤ ‖∑ i, (c i : ℝ) • b i‖) →
      ∃ U : Matrix (Fin d) (Fin d) ℤ, IsUnit U.det ∧
        ∏ i : Fin d, ‖∑ j, (U i j : ℝ) • b j‖ ≤ hermiteConst d * |e.toBasis.det b| := by
  intro d
  induction d with
  | zero =>
    intro V _ _ _ _ b e δ _ _
    refine ⟨1, by simp, ?_⟩
    simp [hermiteConst]
  | succ d ih =>
    intro V _ _ _ hV_dim b e δ hδ h_short
    obtain ⟨c, hc_ne, hc_min⟩ := exists_shortest_lattice_vector (Nat.succ_pos d) b
    have hc_prim := shortest_vector_primitive b hc_ne hc_min
    obtain ⟨U₀, hU₀_det, hU₀_row0⟩ := exists_unimodular_first_row (d + 1) (Nat.succ_pos d) c hc_prim
    let b₁_fun : Fin (d + 1) → V := fun i => ∑ j, (U₀ i j : ℝ) • b j
    have hb₁_li : LinearIndependent ℝ b₁_fun := by
      let U₀R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := U₀.map Int.cast
      have hU₀R_unit : IsUnit U₀R.det := by
        have h_det_eq : U₀R.det = (U₀.det : ℝ) := (Int.cast_det U₀).symm
        rw [h_det_eq]
        exact hU₀_det.map (Int.castRingHom ℝ)
      let inv_U₀R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := U₀R⁻¹
      rw [Fintype.linearIndependent_iff]
      intro a ha j
      have h_sum : ∑ k : Fin (d + 1), (∑ i : Fin (d + 1), a i * U₀R i k) • b k = 0 := by
        calc ∑ k : Fin (d + 1), (∑ i : Fin (d + 1), a i * U₀R i k) • b k
            = ∑ i : Fin (d + 1), a i • ∑ k : Fin (d + 1), U₀R i k • b k := by
                simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]
                exact Finset.sum_comm
          _ = 0 := ha
      have h_coord : ∀ k, ∑ i, a i * U₀R i k = 0 := fun k =>
        (Fintype.linearIndependent_iff.mp b.linearIndependent) _ h_sum k
      have h_a_vec : U₀R.vecMul a = 0 := by ext k; exact h_coord k
      have h_a0 : a = 0 := by
        calc a = (U₀R * inv_U₀R).vecMul a := by
              dsimp [inv_U₀R]
              rw [Matrix.mul_nonsing_inv U₀R hU₀R_unit, Matrix.vecMul_one]
          _ = (U₀R.vecMul a) ᵥ* inv_U₀R := by rw [Matrix.vecMul_vecMul]
          _ = 0 := by rw [h_a_vec, Matrix.zero_vecMul]
      exact congr_fun h_a0 j
    let b₁ : Basis (Fin (d + 1)) ℝ V :=
      Basis.mk hb₁_li (hb₁_li.span_eq_top_of_card_eq_finrank (by simp [hV_dim])).ge
    have hb₁_apply : ∀ i, b₁ i = b₁_fun i := fun i => Basis.mk_apply hb₁_li _ i
    have h_det_b₁ : |e.toBasis.det b₁| = |e.toBasis.det b| := by
      rw [basis_det_int_matrix e.toBasis b b₁ U₀ hb₁_apply, abs_mul]
      have h_abs1 : |(U₀.det : ℝ)| = 1 := by
        rcases Int.isUnit_iff.mp hU₀_det with h1 | h1 <;> simp [h1]
      rw [h_abs1, one_mul]
    let v₀ : V := b₁ 0
    have hv₀_eq : v₀ = ∑ j, (c j : ℝ) • b j := by
      dsimp [v₀]
      rw [hb₁_apply 0]
      change ∑ j, (U₀ 0 j : ℝ) • b j = ∑ j, (c j : ℝ) • b j
      erw [hU₀_row0]
    have hv₀_ge_δ : δ ≤ ‖v₀‖ := by
      rw [hv₀_eq]
      exact h_short c hc_ne
    have hv₀_pos : 0 < ‖v₀‖ := lt_of_lt_of_le hδ hv₀_ge_δ
    have hv₀_ne : v₀ ≠ 0 := norm_pos_iff.mp hv₀_pos
    let K : Submodule ℝ V := Submodule.span ℝ {v₀}
    have hK_dim : Module.finrank ℝ K = 1 := finrank_span_singleton hv₀_ne
    have hV'_dim : Module.finrank ℝ Kᗮ = d := by
      have h_add := Submodule.finrank_add_finrank_orthogonal K
      omega
    let V' := Kᗮ
    let π : V →L[ℝ] V' := Kᗮ.orthogonalProjectionOnto
    let b_proj : Fin d → V' := fun i => π (b₁ i.succ)
    have hb_proj_li : LinearIndependent ℝ b_proj := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have h_ker : ∑ j : Fin d, a j • b₁ j.succ ∈ LinearMap.ker (π : V →ₗ[ℝ] V') := by
        rw [LinearMap.mem_ker]
        change π (∑ j : Fin d, a j • b₁ j.succ) = 0
        rw [map_sum]
        simp_rw [map_smul]
        exact ha
      have h_mem_K : ∑ j : Fin d, a j • b₁ j.succ ∈ K := by
        have h_ker_eq : LinearMap.ker (Kᗮ.starProjection : V →ₗ[ℝ] V) = K := by
          rw [Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]
        rw [← h_ker_eq, LinearMap.mem_ker]
        have h_pi : (π (∑ j : Fin d, a j • b₁ j.succ) : V) =
            Kᗮ.starProjection (∑ j : Fin d, a j • b₁ j.succ) := rfl
        have h_eq0 : (π (∑ j : Fin d, a j • b₁ j.succ) : V) = 0 := by
          rw [LinearMap.mem_ker] at h_ker
          have h_ker' : π (∑ j : Fin d, a j • b₁ j.succ) = 0 := h_ker
          rw [h_ker']
          rfl
        exact h_pi ▸ h_eq0
      rw [Submodule.mem_span_singleton] at h_mem_K
      rcases h_mem_K with ⟨s, hs⟩
      let a' : Fin (d + 1) → ℝ := Fin.cons (-s) a
      have ha'_sum : ∑ k : Fin (d + 1), a' k • b₁ k = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [a', Fin.cons_zero, Fin.cons_succ, neg_smul]
        rw [← hs]
        abel
      have h_zero := (Fintype.linearIndependent_iff.mp b₁.linearIndependent) a' ha'_sum i.succ
      simpa [a'] using h_zero
    have hb_proj_sp : ⊤ ≤ Submodule.span ℝ (Set.range b_proj) := by
      have h_eq : Submodule.span ℝ (Set.range b_proj) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card hb_proj_li, Fintype.card_fin]
          exact hV'_dim.symm)
      exact h_eq.ge
    let b'_basis : Basis (Fin d) ℝ V' := Basis.mk hb_proj_li hb_proj_sp
    have hb'_apply : ∀ i, b'_basis i = b_proj i := fun i => Basis.mk_apply hb_proj_li _ i
    let e' : OrthonormalBasis (Fin d) ℝ V' := (stdOrthonormalBasis ℝ V').reindex (finCongr hV'_dim)
    let v₀_unit : V := ‖v₀‖⁻¹ • v₀
    have hv₀_unit_norm : ‖v₀_unit‖ = 1 := by
      dsimp [v₀_unit]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le), inv_mul_cancel₀ hv₀_pos.ne']
    let e_ext_fun : Fin (d + 1) → V := Fin.cons v₀_unit (fun i => (e' i : V))
    have he_ext_ortho : Orthonormal ℝ e_ext_fun := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [e_ext_fun, hv₀_unit_norm]
      · simp only [e_ext_fun, Fin.cons_zero, Fin.cons_succ, ne_comm.mpr (Fin.succ_ne_zero _), ↓reduceIte]
        have hv₀K : v₀_unit ∈ K := K.smul_mem _ (Submodule.subset_span (Set.mem_singleton v₀))
        have he'K : ((e' j' : Kᗮ) : V) ∈ Kᗮ := (e' j').2
        exact (Submodule.mem_orthogonal K _).mp he'K v₀_unit hv₀K
      · simp only [e_ext_fun, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
        have hv₀K : v₀_unit ∈ K := K.smul_mem _ (Submodule.subset_span (Set.mem_singleton v₀))
        have he'K : ((e' i' : Kᗮ) : V) ∈ Kᗮ := (e' i').2
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal K _).mp he'K v₀_unit hv₀K
      · simp only [e_ext_fun, Fin.cons_succ, Fin.succ_inj]
        exact orthonormal_iff_ite.mp e'.orthonormal i' j'
    let e_ext : OrthonormalBasis (Fin (d + 1)) ℝ V :=
      OrthonormalBasis.mk he_ext_ortho
        (he_ext_ortho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hV_dim])).ge
    have he_ext_apply : ∀ i, e_ext i = e_ext_fun i := fun i =>
      congrFun (OrthonormalBasis.coe_mk he_ext_ortho _) i
    have h_det_rel : |e.toBasis.det b₁| = ‖v₀‖ * |e'.toBasis.det b'_basis| := by
      rw [abs_det_orthonormal_eq e e_ext b₁]
      have h_det_calc : e_ext.toBasis.det b₁ = ‖v₀‖ * e'.toBasis.det b'_basis := by
        rw [Basis.det_apply, Basis.det_apply]
        let row0 : Fin (d + 1) → ℝ := Fin.cons ‖v₀‖ (fun j : Fin d => ⟪v₀_unit, b₁ j.succ⟫)
        let rows : Fin d → (Fin (d + 1) → ℝ) :=
          fun i => Fin.cons 0 (fun j : Fin d => (e'.toBasis.toMatrix b'_basis) i j)
        have h_mat : e_ext.toBasis.toMatrix b₁ = Matrix.of (Fin.cons row0 rows) := by
          ext i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
              OrthonormalBasis.repr_apply_apply, he_ext_apply, e_ext_fun, Fin.cons_zero,
              Matrix.of_apply, row0, v₀_unit, real_inner_smul_left, real_inner_self_eq_norm_sq,
              v₀]
            rw [sq, ← mul_assoc, inv_mul_cancel₀ hv₀_pos.ne', one_mul]
          · simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
              OrthonormalBasis.repr_apply_apply, he_ext_apply, e_ext_fun, Fin.cons_zero,
              Fin.cons_succ, Matrix.of_apply, row0]
          · simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
              OrthonormalBasis.repr_apply_apply, he_ext_apply, e_ext_fun, Fin.cons_succ,
              Fin.cons_zero, Matrix.of_apply, rows]
            have hv₀K : v₀ ∈ K := Submodule.subset_span (Set.mem_singleton v₀)
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal K _).mp (e' i').2 v₀ hv₀K
          · simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
              OrthonormalBasis.repr_apply_apply, he_ext_apply, e_ext_fun, Fin.cons_succ,
              Matrix.of_apply, rows, hb'_apply, b_proj]
            have h_eq := Kᗮ.starProjection_inner_eq_zero (b₁ j'.succ) (e' i' : V) (e' i').2
            rw [real_inner_comm, inner_sub_right, sub_eq_zero] at h_eq
            exact h_eq
        rw [h_mat, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have h_tail_zero : ∑ i : Fin d, (-1 : ℝ) ^ ((i.succ : Fin (d + 1)) : ℕ) *
            (Matrix.of (Fin.cons row0 rows)) i.succ 0 *
            ((Matrix.of (Fin.cons row0 rows)).submatrix i.succ.succAbove Fin.succ).det = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [rows]
        rw [h_tail_zero, add_zero]
        simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cons_zero, row0]
        congr 1
      rw [h_det_calc, abs_mul, abs_of_nonneg hv₀_pos.le]
    have h_proj_short : ∀ a : Fin d → ℤ, a ≠ 0 →
        (δ / 2) ≤ ‖∑ i, (a i : ℝ) • b'_basis i‖ := by
      intro a ha_ne
      let w' : V' := ∑ i, (a i : ℝ) • b'_basis i
      let w_lift : V := ∑ i, (a i : ℝ) • b₁ i.succ
      have hw_proj : π w_lift = w' := by
        dsimp [w_lift, w']
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hb'_apply]
      let t_raw : ℝ := ⟪w_lift, v₀⟫ / ‖v₀‖ ^ 2
      let m : ℤ := - round t_raw
      let w_tilde : V := w_lift + (m : ℝ) • v₀
      have hw_tilde_mem : ∃ c_tilde : Fin (d + 1) → ℤ, c_tilde ≠ 0 ∧
          w_tilde = ∑ j, (c_tilde j : ℝ) • b j := by
        let a_ext : Fin (d + 1) → ℤ := Fin.cons m a
        have ha_ext_ne : a_ext ≠ 0 := by
          intro h
          apply ha_ne
          ext i
          exact congr_fun h i.succ
        let c_tilde : Fin (d + 1) → ℤ := U₀.vecMul a_ext
        have hc_tilde_ne : c_tilde ≠ 0 := by
          intro h
          apply ha_ext_ne
          have h_inj : ∀ x : Fin (d + 1) → ℤ, U₀.vecMul x = 0 → x = 0 := by
            intro x hx
            let UR : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := U₀.map Int.cast
            have hUR_unit : IsUnit UR.det := by
              have h_det_eq : UR.det = (U₀.det : ℝ) := (Int.cast_det U₀).symm
              rw [h_det_eq]
              exact hU₀_det.map (Int.castRingHom ℝ)
            have hxR : UR.vecMul (fun i => (x i : ℝ)) = 0 := by
              ext j
              have := congr_arg (Int.cast (R := ℝ)) (congr_fun hx j)
              simpa [c_tilde, Matrix.vecMul, dotProduct, UR] using this
            have hx0R : (fun i => (x i : ℝ)) = 0 := by
              calc (fun i => (x i : ℝ)) = (UR * UR⁻¹).vecMul (fun i => (x i : ℝ)) := by
                    rw [Matrix.mul_nonsing_inv UR hUR_unit, Matrix.vecMul_one]
                _ = (UR.vecMul (fun i => (x i : ℝ))) ᵥ* UR⁻¹ := by rw [Matrix.vecMul_vecMul]
                _ = 0 := by rw [hxR, Matrix.zero_vecMul]
            ext i
            exact by simpa using congr_fun hx0R i
          exact h_inj a_ext h
        refine ⟨c_tilde, hc_tilde_ne, ?_⟩
        have h_sum_eq : ∑ j, (c_tilde j : ℝ) • b j = ∑ i, (a_ext i : ℝ) • b₁ i := by
          calc ∑ j, (c_tilde j : ℝ) • b j
              = ∑ j, (∑ i, (a_ext i : ℝ) * (U₀ i j : ℝ)) • b j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  dsimp [c_tilde, Matrix.vecMul, dotProduct]
                  push_cast
                  rfl
            _ = ∑ i, (a_ext i : ℝ) • ∑ j, (U₀ i j : ℝ) • b j := by
                  simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]
                  exact Finset.sum_comm
            _ = ∑ i, (a_ext i : ℝ) • b₁ i := by
                  refine Finset.sum_congr rfl fun i _ => by rw [hb₁_apply]
        rw [h_sum_eq, Fin.sum_univ_succ]
        simp only [a_ext, Fin.cons_zero, Fin.cons_succ]
        rw [add_comm]
      rcases hw_tilde_mem with ⟨c_tilde, hc_tilde_ne, hw_tilde_eq⟩
      have hw_tilde_ge_v0 : ‖v₀‖ ≤ ‖w_tilde‖ := by
        rw [hv₀_eq, hw_tilde_eq]
        exact hc_min c_tilde hc_tilde_ne
      have h_decomp : w_tilde = (w' : V) + ((t_raw + (m : ℝ)) • v₀) := by
        have h_orth_decomp := K.starProjection_add_starProjection_orthogonal w_lift
        have h_proj_K : K.starProjection w_lift = t_raw • v₀ := by
          rw [Submodule.starProjection_singleton]
          dsimp [t_raw]
          rw [real_inner_comm]
        have h_eq1 : w_lift = (w' : V) + t_raw • v₀ := by
          rw [← hw_proj, ← h_proj_K]
          exact (K.starProjection_add_starProjection_orthogonal w_lift).symm.trans (add_comm _ _)
        calc w_tilde = w_lift + (m : ℝ) • v₀ := rfl
          _ = ((w' : V) + t_raw • v₀) + (m : ℝ) • v₀ := by rw [h_eq1]
          _ = (w' : V) + (t_raw + (m : ℝ)) • v₀ := by rw [add_assoc, add_smul]
      have h_orth : ⟪(w' : V), (t_raw + (m : ℝ)) • v₀⟫ = 0 := by
        rw [real_inner_smul_right, real_inner_comm]
        have hv₀K : v₀ ∈ K := Submodule.subset_span (Set.mem_singleton v₀)
        rw [(Submodule.mem_orthogonal K _).mp w'.2 v₀ hv₀K, mul_zero]
      have h_pyth : ‖w_tilde‖ ^ 2 = ‖w'‖ ^ 2 + (t_raw + (m : ℝ)) ^ 2 * ‖v₀‖ ^ 2 := by
        rw [h_decomp]
        simp only [sq]
        rw [norm_add_sq_eq_norm_sq_add_norm_sq_real h_orth, norm_smul, Real.norm_eq_abs,
          mul_mul_mul_comm, ← sq, ← sq, ← sq, sq_abs]
        simp only [← sq]
        rw [show ‖(w' : V)‖ = ‖w'‖ from rfl]
      have h_round : |t_raw + (m : ℝ)| ≤ 1 / 2 := by
        dsimp [m]
        rw [Int.cast_neg, ← sub_eq_add_neg]
        exact abs_sub_round t_raw
      have h_sq_le : (t_raw + (m : ℝ)) ^ 2 ≤ 1 / 4 := by
        have : |t_raw + (m : ℝ)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h_round 2
        rw [sq_abs] at this
        norm_num at this ⊢
        exact this
      have h_v0_sq : ‖v₀‖ ^ 2 ≤ ‖w_tilde‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hw_tilde_ge_v0 2
      have h_w'_sq : (3 / 4 : ℝ) * ‖v₀‖ ^ 2 ≤ ‖w'‖ ^ 2 := by
        nlinarith [sq_nonneg ‖v₀‖]
      have h_w'_ge : (δ / 2) ^ 2 ≤ ‖w'‖ ^ 2 := by
        have h_δ_sq : δ ^ 2 ≤ ‖v₀‖ ^ 2 := pow_le_pow_left₀ hδ.le hv₀_ge_δ 2
        nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) h_w'_ge
    obtain ⟨U', hU'_det, hU'_prod⟩ :=
      ih V' hV'_dim b'_basis e' (δ / 2) (half_pos hδ) h_proj_short
    let w'_vec : Fin d → V' := fun i => ∑ j, (U' i j : ℝ) • b'_basis j
    let w_lift_vec : Fin d → V := fun i => ∑ j, (U' i j : ℝ) • b₁ j.succ
    let m_vec : Fin d → ℤ := fun i => - round (⟪w_lift_vec i, v₀⟫ / ‖v₀‖ ^ 2)
    let U₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
      Matrix.of (Fin.cons (Pi.single 0 (1 : ℤ)) (fun i => Fin.cons (m_vec i) (U' i)))
    have hU₁_det : IsUnit U₁.det := by
      have h_det_eq : U₁.det = U'.det := by
        rw [Matrix.det_succ_row_zero]
        rw [Fin.sum_univ_succ]
        have h_tail : ∑ j : Fin d, (-1 : ℤ) ^ ((j.succ : Fin (d + 1)) : ℕ) *
            U₁ 0 j.succ * (U₁.submatrix Fin.succ j.succ.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [U₁]
        rw [h_tail, add_zero]
        simp only [Fin.val_zero, pow_zero, one_mul, U₁, Matrix.of_apply, Fin.cons_zero,
          Pi.single_eq_same]
        congr 1
      rw [h_det_eq]
      exact hU'_det
    let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := U₁ * U₀
    have hU_det : IsUnit U.det := by
      rw [Matrix.det_mul]
      exact hU₁_det.mul hU₀_det
    refine ⟨U, hU_det, ?_⟩
    have h_b'_eq : ∀ i : Fin (d + 1),
        ∑ j, (U i j : ℝ) • b j = ∑ k, (U₁ i k : ℝ) • b₁ k := by
      intro i
      calc ∑ j, (U i j : ℝ) • b j
          = ∑ j, (∑ k, (U₁ i k : ℝ) * (U₀ k j : ℝ)) • b j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [U, Matrix.mul_apply]
        _ = ∑ k, (U₁ i k : ℝ) • ∑ j, (U₀ k j : ℝ) • b j := by
              simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]
              exact Finset.sum_comm
        _ = ∑ k, (U₁ i k : ℝ) • b₁ k := by
              refine Finset.sum_congr rfl fun k _ => by rw [hb₁_apply]
    have h_row0_norm : ‖∑ j, (U 0 j : ℝ) • b j‖ = ‖v₀‖ := by
      rw [h_b'_eq 0, Fin.sum_univ_succ]
      have h00 : (U₁ 0 0 : ℝ) = 1 := by
        dsimp [U₁]
        rw [Fin.cons_zero, Pi.single_eq_same]
        simp
      have h0s : ∀ k : Fin d, (U₁ 0 k.succ : ℝ) = 0 := fun k => by
        dsimp [U₁]
        rw [Fin.cons_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
        simp
      simp_rw [h0s, zero_smul, Finset.sum_const_zero, add_zero, h00, one_smul]
      rfl
    have h_row_succ_norm : ∀ i : Fin d, ‖∑ j, (U i.succ j : ℝ) • b j‖ ≤ 2 * ‖w'_vec i‖ := by
      intro i
      rw [h_b'_eq i.succ, Fin.sum_univ_succ]
      have h_eq : (U₁ i.succ 0 : ℝ) • b₁ 0 + ∑ k : Fin d, (U₁ i.succ k.succ : ℝ) • b₁ k.succ =
          w_lift_vec i + (m_vec i : ℝ) • v₀ := by
        simp only [U₁, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, w_lift_vec, v₀]
        rw [add_comm]
      rw [h_eq]
      let t_raw : ℝ := ⟪w_lift_vec i, v₀⟫ / ‖v₀‖ ^ 2
      have hw_proj : π (w_lift_vec i) = w'_vec i := by
        dsimp [w_lift_vec, w'_vec]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, hb'_apply]
      have h_decomp : w_lift_vec i + (m_vec i : ℝ) • v₀ =
          (w'_vec i : V) + (t_raw + (m_vec i : ℝ)) • v₀ := by
        have h_orth_decomp :=
          K.starProjection_add_starProjection_orthogonal (w_lift_vec i)
        have h_proj_K : K.starProjection (w_lift_vec i) = t_raw • v₀ := by
          rw [Submodule.starProjection_singleton]
          dsimp [t_raw]
          rw [real_inner_comm]
        have h_eq1 : w_lift_vec i = (w'_vec i : V) + t_raw • v₀ := by
          rw [← hw_proj, ← h_proj_K]
          exact (K.starProjection_add_starProjection_orthogonal (w_lift_vec i)).symm.trans (add_comm _ _)
        rw [h_eq1, add_assoc, add_smul]
      have h_orth : ⟪(w'_vec i : V), (t_raw + (m_vec i : ℝ)) • v₀⟫ = 0 := by
        rw [real_inner_smul_right, real_inner_comm]
        have hv₀K : v₀ ∈ K := Submodule.subset_span (Set.mem_singleton v₀)
        rw [(Submodule.mem_orthogonal K _).mp (w'_vec i).2 v₀ hv₀K, mul_zero]
      have h_pyth : ‖w_lift_vec i + (m_vec i : ℝ) • v₀‖ ^ 2 =
          ‖w'_vec i‖ ^ 2 + (t_raw + (m_vec i : ℝ)) ^ 2 * ‖v₀‖ ^ 2 := by
        rw [h_decomp]
        simp only [sq]
        rw [norm_add_sq_eq_norm_sq_add_norm_sq_real h_orth, norm_smul, Real.norm_eq_abs,
          mul_mul_mul_comm, ← sq, ← sq, ← sq, sq_abs]
        simp only [← sq]
        rw [show ‖(w'_vec i : V)‖ = ‖w'_vec i‖ from rfl]
      have h_round : |t_raw + (m_vec i : ℝ)| ≤ 1 / 2 := by
        dsimp [m_vec, t_raw]
        rw [Int.cast_neg, ← sub_eq_add_neg]
        exact abs_sub_round _
      have h_sq_le : (t_raw + (m_vec i : ℝ)) ^ 2 ≤ 1 / 4 := by
        have : |t_raw + (m_vec i : ℝ)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h_round 2
        rw [sq_abs] at this
        norm_num at this ⊢
        exact this
      have ha_ne : U' i ≠ 0 := by
        intro h0
        have hdet0 : U'.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i (congr_fun h0)
        rw [hdet0] at hU'_det
        exact not_isUnit_zero hU'_det
      have hw'_ge : (3 / 4 : ℝ) * ‖v₀‖ ^ 2 ≤ ‖w'_vec i‖ ^ 2 := by
        have hw_tilde_ge : ‖v₀‖ ≤ ‖w_lift_vec i + (m_vec i : ℝ) • v₀‖ := by
          let a_ext : Fin (d + 1) → ℤ := Fin.cons (m_vec i) (U' i)
          have ha_ext_ne : a_ext ≠ 0 := by
            intro h
            apply ha_ne
            ext j
            exact congr_fun h j.succ
          let c_tilde : Fin (d + 1) → ℤ := U₀.vecMul a_ext
          have hc_tilde_ne : c_tilde ≠ 0 := by
            intro h
            apply ha_ext_ne
            let UR : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := U₀.map Int.cast
            have hUR_unit : IsUnit UR.det := by
              have h_det_eq : UR.det = (U₀.det : ℝ) := (Int.cast_det U₀).symm
              rw [h_det_eq]
              exact hU₀_det.map (Int.castRingHom ℝ)
            have hxR : UR.vecMul (fun k => (a_ext k : ℝ)) = 0 := by
              ext j
              have := congr_arg (Int.cast (R := ℝ)) (congr_fun h j)
              simpa [c_tilde, Matrix.vecMul, dotProduct, UR] using this
            have hx0R : (fun k => (a_ext k : ℝ)) = 0 := by
              calc (fun k => (a_ext k : ℝ)) = (UR * UR⁻¹).vecMul (fun k => (a_ext k : ℝ)) := by
                    rw [Matrix.mul_nonsing_inv UR hUR_unit, Matrix.vecMul_one]
                _ = (UR.vecMul (fun k => (a_ext k : ℝ))) ᵥ* UR⁻¹ := by rw [Matrix.vecMul_vecMul]
                _ = 0 := by rw [hxR, Matrix.zero_vecMul]
            ext k
            exact by simpa using congr_fun hx0R k
          have h_sum_eq : ∑ j, (c_tilde j : ℝ) • b j =
              w_lift_vec i + (m_vec i : ℝ) • v₀ := by
            calc ∑ j, (c_tilde j : ℝ) • b j
                = ∑ j, (∑ k, (a_ext k : ℝ) * (U₀ k j : ℝ)) • b j := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    dsimp [c_tilde, Matrix.vecMul, dotProduct]
                    push_cast
                    rfl
              _ = ∑ k, (a_ext k : ℝ) • ∑ j, (U₀ k j : ℝ) • b j := by
                    simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]
                    exact Finset.sum_comm
              _ = ∑ k, (a_ext k : ℝ) • b₁ k := by
                    refine Finset.sum_congr rfl fun k _ => by rw [hb₁_apply]
              _ = w_lift_vec i + (m_vec i : ℝ) • v₀ := by
                    rw [Fin.sum_univ_succ, add_comm]
                    simp [a_ext, w_lift_vec, v₀, Fin.cons_zero, Fin.cons_succ]
          conv_lhs => rw [hv₀_eq]
          conv_rhs => rw [← h_sum_eq]
          exact hc_min c_tilde hc_tilde_ne
        have h_v0_sq : ‖v₀‖ ^ 2 ≤ ‖w_lift_vec i + (m_vec i : ℝ) • v₀‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hw_tilde_ge 2
        nlinarith [sq_nonneg ‖v₀‖]
      have h_sq_bound : ‖w_lift_vec i + (m_vec i : ℝ) • v₀‖ ^ 2 ≤ (2 * ‖w'_vec i‖) ^ 2 := by
        nlinarith [sq_nonneg ‖v₀‖, sq_nonneg ‖w'_vec i‖]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h_sq_bound
    calc ∏ i : Fin (d + 1), ‖∑ j, (U i j : ℝ) • b j‖
        = ‖∑ j, (U 0 j : ℝ) • b j‖ * ∏ i : Fin d, ‖∑ j, (U i.succ j : ℝ) • b j‖ := by
            rw [Fin.prod_univ_succ]
      _ ≤ ‖v₀‖ * ∏ i : Fin d, (2 * ‖w'_vec i‖) := by
            rw [h_row0_norm]
            gcongr with i
            exact h_row_succ_norm i
      _ = ‖v₀‖ * ((2 : ℝ) ^ d * ∏ i : Fin d, ‖w'_vec i‖) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ‖v₀‖ * ((2 : ℝ) ^ d * (hermiteConst d * |e'.toBasis.det b'_basis|)) := by
            gcongr
      _ = ((2 : ℝ) ^ d * hermiteConst d) * (‖v₀‖ * |e'.toBasis.det b'_basis|) := by ring
      _ = hermiteConst (d + 1) * |e.toBasis.det b| := by
            rw [← h_det_rel, h_det_b₁, hermiteConst]

end HermiteReduction

section MahlerCompactness

/-- **Mahler's Compactness Theorem**:
Every sequence of full-rank lattices in `ℝ^n` (represented by `B : ℕ → GL (Fin n) ℝ`) with
uniformly bounded determinant `|(B k).det| ≤ M` and shortest nonzero vector bounded below by
`δ > 0` admits a sequence of unimodular basis changes `U : ℕ → GL (Fin n) ℤ` and a strictly
increasing subsequence `φ : ℕ → ℕ` such that `(U (φ k)) * (B (φ k))` converges in
`Matrix (Fin n) (Fin n) ℝ` to an invertible matrix `B_lim : GL (Fin n) ℝ`. -/
theorem mahler_compactness (n : ℕ) (M δ : ℝ) (hδ : 0 < δ)
    (B : ℕ → GL (Fin n) ℝ)
    (h_det : ∀ k, |((B k : Matrix (Fin n) (Fin n) ℝ).det)| ≤ M)
    (h_short : ∀ k, ∀ c : Fin n → ℤ, c ≠ 0 →
      δ ≤ ‖(B k : Matrix (Fin n) (Fin n) ℝ).vecMul (fun i => (c i : ℝ))‖) :
    ∃ (U : ℕ → GL (Fin n) ℤ) (B_lim : GL (Fin n) ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun k => ((U (φ k) : Matrix (Fin n) (Fin n) ℤ).map Int.cast) *
        (B (φ k) : Matrix (Fin n) (Fin n) ℝ)) atTop
        (𝓝 (B_lim : Matrix (Fin n) (Fin n) ℝ)) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun _ => 1, 1, id, strictMono_id, ?_⟩
    have h_eq : ∀ k, ((1 : GL (Fin 0) ℤ) : Matrix (Fin 0) (Fin 0) ℤ).map Int.cast *
        (B k : Matrix (Fin 0) (Fin 0) ℝ) =
        ((1 : GL (Fin 0) ℝ) : Matrix (Fin 0) (Fin 0) ℝ) := fun k => by
      ext i; exact Fin.elim0 i
    simp only [h_eq]
    exact tendsto_const_nhds
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let R : ℝ := hermiteConst n * M / δ ^ (n - 1)
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (h_det 0)
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    have := hermiteConst_pos n
    positivity
  have h_reduce : ∀ k : ℕ, ∃ Uk : GL (Fin n) ℤ,
      ∀ i j : Fin n,
        |(((Uk : Matrix (Fin n) (Fin n) ℤ).map (Int.cast (R := ℝ)) *
          (B k : Matrix (Fin n) (Fin n) ℝ)) i j)| ≤ R := by
    intro k
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let BM : Matrix (Fin n) (Fin n) ℝ := (B k : Matrix (Fin n) (Fin n) ℝ)
    let iso := (EuclideanSpace.equiv (Fin n) ℝ).symm
    let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      EuclideanSpace.basisFun (Fin n) ℝ
    have hb_li : LinearIndependent ℝ (fun i : Fin n => iso (BM i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h_vec : BM.vecMul c = 0 := by
        ext j
        have h_eq := congr_arg (EuclideanSpace.equiv (Fin n) ℝ) hc
        have := congr_fun h_eq j
        simpa [Matrix.vecMul, dotProduct, iso] using this
      have h_c0 : c = 0 := by
        have h_mul1 : BM * (((B k)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
          dsimp [BM]
          exact_mod_cast (B k).mul_inv
        calc c = (BM * (((B k)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)).vecMul c := by
              rw [h_mul1, Matrix.vecMul_one]
          _ = (BM.vecMul c) ᵥ* (((B k)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
              rw [Matrix.vecMul_vecMul]
          _ = 0 := by rw [h_vec, Matrix.zero_vecMul]
      exact congr_fun h_c0 i
    let b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      Basis.mk hb_li (hb_li.span_eq_top_of_card_eq_finrank (by simp)).ge
    have hb_apply : ∀ i, b i = iso (BM i) := fun i => Basis.mk_apply hb_li _ i
    have h_short_E : ∀ c : Fin n → ℤ, c ≠ 0 → δ ≤ ‖∑ i, (c i : ℝ) • b i‖ := by
      intro c hc
      have h_inf := h_short k c hc
      have h_eq : (EuclideanSpace.equiv (Fin n) ℝ) (∑ i, (c i : ℝ) • b i) =
          BM.vecMul (fun i => (c i : ℝ)) := by
        ext j
        simp [Matrix.vecMul, dotProduct, hb_apply, iso]
      rw [← h_eq] at h_inf
      have h_pi_le : ‖(EuclideanSpace.equiv (Fin n) ℝ) (∑ i, (c i : ℝ) • b i)‖ ≤
          ‖∑ i, (c i : ℝ) • b i‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro j
        exact PiLp.norm_apply_le (∑ i, (c i : ℝ) • b i) j
      exact h_inf.trans h_pi_le
    obtain ⟨U₀, hU₀_det, hU₀_prod⟩ :=
      exists_reduced_basis_inner n (EuclideanSpace ℝ (Fin n)) (by simp) b e δ hδ h_short_E
    let Uk : GL (Fin n) ℤ :=
      ⟨U₀, U₀⁻¹, Matrix.mul_nonsing_inv U₀ hU₀_det, Matrix.nonsing_inv_mul U₀ hU₀_det⟩
    refine ⟨Uk, fun i j => ?_⟩
    have h_det_b : |e.toBasis.det b| = |BM.det| := by
      rw [Basis.det_apply]
      congr 1
      rw [← Matrix.det_transpose]
      congr 1
      ext r s
      simp [Basis.toMatrix_apply, e, hb_apply, iso]
    have h_prod_le : ∏ r : Fin n, ‖∑ s, (U₀ r s : ℝ) • b s‖ ≤ hermiteConst n * M := by
      refine hU₀_prod.trans ?_
      rw [h_det_b]
      have := hermiteConst_pos n
      exact mul_le_mul_of_nonneg_left (h_det k) this.le
    have h_each_ge : ∀ r : Fin n, δ ≤ ‖∑ s, (U₀ r s : ℝ) • b s‖ := by
      intro r
      have hr_ne : U₀ r ≠ 0 := by
        intro h0
        have := Matrix.det_eq_zero_of_row_eq_zero r (congr_fun h0)
        rw [this] at hU₀_det
        exact not_isUnit_zero hU₀_det
      exact h_short_E (U₀ r) hr_ne
    have h_row_norm : ‖∑ s, (U₀ i s : ℝ) • b s‖ ≤ R := by
      have h_prod_split : ‖∑ s, (U₀ i s : ℝ) • b s‖ *
          ∏ r ∈ Finset.univ.erase i, ‖∑ s, (U₀ r s : ℝ) • b s‖ =
          ∏ r : Fin n, ‖∑ s, (U₀ r s : ℝ) • b s‖ :=
        Finset.mul_prod_erase Finset.univ (fun r => ‖∑ s, (U₀ r s : ℝ) • b s‖) (Finset.mem_univ i)
      have h_other_ge : δ ^ (n - 1) ≤ ∏ r ∈ Finset.univ.erase i, ‖∑ s, (U₀ r s : ℝ) • b s‖ := by
        calc δ ^ (n - 1) = ∏ _r ∈ Finset.univ.erase i, δ := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ r ∈ Finset.univ.erase i, ‖∑ s, (U₀ r s : ℝ) • b s‖ := by
              gcongr with r _
              exact h_each_ge r
      have h_mul_le : ‖∑ s, (U₀ i s : ℝ) • b s‖ * δ ^ (n - 1) ≤ hermiteConst n * M := by
        calc ‖∑ s, (U₀ i s : ℝ) • b s‖ * δ ^ (n - 1)
            ≤ ‖∑ s, (U₀ i s : ℝ) • b s‖ *
                ∏ r ∈ Finset.univ.erase i, ‖∑ s, (U₀ r s : ℝ) • b s‖ :=
              mul_le_mul_of_nonneg_left h_other_ge (norm_nonneg _)
          _ = ∏ r : Fin n, ‖∑ s, (U₀ r s : ℝ) • b s‖ := h_prod_split
          _ ≤ hermiteConst n * M := h_prod_le
      exact (le_div_iff₀ (pow_pos hδ _)).mpr h_mul_le
    have h_entry_eq : (((Uk : Matrix (Fin n) (Fin n) ℤ).map (Int.cast (R := ℝ)) * BM) i j) =
        ((EuclideanSpace.equiv (Fin n) ℝ) (∑ s, (U₀ i s : ℝ) • b s)) j := by
      simp [Uk, Matrix.mul_apply, hb_apply, iso, BM]
    rw [h_entry_eq]
    exact (PiLp.norm_apply_le (∑ s, (U₀ i s : ℝ) • b s) j).trans h_row_norm
  choose U hU_bound using h_reduce
  let B' : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k =>
    ((U k : Matrix (Fin n) (Fin n) ℤ).map Int.cast) * (B k : Matrix (Fin n) (Fin n) ℝ)
  let K : Set (Fin n → Fin n → ℝ) :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (-R) R))
  have hK_comp : IsCompact K :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hB'_mem : ∀ k, (fun i j => B' k i j) ∈ K := fun k i _ j _ =>
    Set.mem_Icc.mpr (abs_le.mp (hU_bound k i j))
  obtain ⟨B_lim_fun, _, φ, hφ_mono, hφ_lim_fun⟩ := hK_comp.tendsto_subseq hB'_mem
  let B_lim_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.of B_lim_fun
  have hφ_lim : Tendsto (fun k => B' (φ k)) atTop (𝓝 B_lim_mat) := hφ_lim_fun
  have h_det_ge : ∀ k, δ ^ n ≤ |(B' k).det| := fun k => by
    have h_eq : |(B' k).det| = |((B k : Matrix (Fin n) (Fin n) ℝ).det)| := by
      dsimp [B']
      rw [Matrix.det_mul, abs_mul]
      have h_det_U : |(((U k : Matrix (Fin n) (Fin n) ℤ).map (Int.cast (R := ℝ))).det)| = 1 := by
        have hu : IsUnit (U k : Matrix (Fin n) (Fin n) ℤ).det :=
          Matrix.isUnit_det_of_left_inverse (U k).inv_mul
        have h_det_eq : ((U k : Matrix (Fin n) (Fin n) ℤ).map (Int.cast (R := ℝ))).det =
            ((U k : Matrix (Fin n) (Fin n) ℤ).det : ℝ) :=
          (Int.cast_det (U k : Matrix (Fin n) (Fin n) ℤ)).symm
        rw [h_det_eq]
        rcases Int.isUnit_iff.mp hu with h1 | h1 <;> rw [h1] <;> simp
      rw [h_det_U, one_mul]
    rw [h_eq]
    exact abs_det_ge_of_shortest_vector hn_pos (B k) hδ (h_short k)
  have h_det_lim_ge : δ ^ n ≤ |B_lim_mat.det| := by
    have h_det_cont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => |A.det|) :=
      continuous_abs.comp (Continuous.matrix_det continuous_id)
    have h_ev : Tendsto (fun k => |(B' (φ k)).det|) atTop (𝓝 |B_lim_mat.det|) :=
      h_det_cont.continuousAt.tendsto.comp hφ_lim
    exact ge_of_tendsto h_ev (Eventually.of_forall fun k => h_det_ge (φ k))
  have h_det_lim_ne : B_lim_mat.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at h_det_lim_ge
    have : 0 < δ ^ n := pow_pos hδ n
    linarith
  let B_lim : GL (Fin n) ℝ :=
    ⟨B_lim_mat, B_lim_mat⁻¹,
      Matrix.mul_nonsing_inv B_lim_mat (isUnit_iff_ne_zero.mpr h_det_lim_ne),
      Matrix.nonsing_inv_mul B_lim_mat (isUnit_iff_ne_zero.mpr h_det_lim_ne)⟩
  exact ⟨U, B_lim, φ, hφ_mono, hφ_lim⟩

end MahlerCompactness

end MahlerCompactness
