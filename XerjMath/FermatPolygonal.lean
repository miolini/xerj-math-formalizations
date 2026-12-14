/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.SumFourSquares

/-!
# Fermat Polygonal Number Theorem (Cauchy's Polygonal Number Theorem)

This file formalizes Fermat's polygonal number theorem (proved by Cauchy in 1813):
for every `s ≥ 3`, every natural number `n` is a sum of at most `s` `s`-gonal numbers
`P(s, k) = k * ((s - 2) * (k - 1) + 2) / 2`.

Main definitions and theorems:

- `polygonal s k`: The `k`-th `s`-gonal number `P(s, k)`.
- `IsSumOfPolygonal s m n`: `n` is a sum of at most `m` `s`-gonal numbers.
- `fermat_polygonal_four`: Lagrange's four-square theorem (`s = 4`).
- `sum_three_squares_mod_eight`: Every `n ≡ 3 (mod 8)` is a sum of three squares, proved via
  Ankeny's lattice construction, Dirichlet's theorem on primes in arithmetic progressions,
  quadratic reciprocity, and Minkowski's convex body theorem.
- `cauchy_lemma`: For odd `a, b` with `b^2 < 4a` and `3a < b^2 + 2b + 4`, there exist
  `k₁, k₂, k₃, k₄ : ℕ` with `k₁ + k₂ + k₃ + k₄ = b` and `k₁^2 + k₂^2 + k₃^2 + k₄^2 = a`.
- `fermat_polygonal_three`: Gauss's Eureka theorem (`s = 3`).
- `fermat_polygonal`: Every `n : ℕ` is a sum of at most `s` `s`-gonal numbers for all `s ≥ 3`.
-/

public section

namespace FermatPolygonal

section PolygonalDefs

/-- The `k`-th `s`-gonal number `P(s, k) = k * ((s - 2) * (k - 1) + 2) / 2`.
For `k = 0`, `P(s, 0) = 0`; for `k = 1`, `P(s, 1) = 1`; for `s = 3`, `P(3, k) = k * (k + 1) / 2`;
for `s = 4`, `P(4, k) = k^2`. -/
def polygonal (s k : ℕ) : ℕ :=
  k * ((s - 2) * (k - 1) + 2) / 2

lemma polygonal_zero (s : ℕ) : polygonal s 0 = 0 := by
  simp [polygonal]

lemma polygonal_one (s : ℕ) : polygonal s 1 = 1 := by
  simp [polygonal]

lemma polygonal_three (k : ℕ) : polygonal 3 k = k * (k + 1) / 2 := by
  cases k with
  | zero => simp [polygonal]
  | succ k => simp [polygonal]

lemma polygonal_four (k : ℕ) : polygonal 4 k = k ^ 2 := by
  cases k with
  | zero => simp [polygonal]
  | succ k =>
    unfold polygonal
    have h : (4 - 2) * (k + 1 - 1) + 2 = 2 * (k + 1) := by omega
    rw [h]
    have h2 : (k + 1) * (2 * (k + 1)) = 2 * (k + 1) ^ 2 := by ring
    rw [h2, Nat.mul_div_right _ (by decide)]

lemma two_mul_polygonal (s k : ℕ) (_hs : 3 ≤ s) :
    2 * polygonal s k = k * ((s - 2) * (k - 1) + 2) := by
  cases k with
  | zero => simp [polygonal]
  | succ k =>
    unfold polygonal
    have heven : 2 ∣ (k + 1) * ((s - 2) * k + 2) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · use (2 * t + 1) * ((s - 2) * t + 1)
        ring
      · use (t + 1) * ((s - 2) * (2 * t + 1) + 2)
        ring
    simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' heven

lemma two_mul_polygonal_int (s k : ℕ) (hs : 3 ≤ s) :
    (2 : ℤ) * polygonal s k = (k : ℤ) * (((s : ℤ) - 2) * k - ((s : ℤ) - 4)) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (two_mul_polygonal s k hs)
  cases k with
  | zero => simp [polygonal]
  | succ k =>
    push_cast [Nat.cast_sub (by omega : 2 ≤ s)] at h ⊢
    linarith

/-- `n` is a sum of at most `m` `s`-gonal numbers. -/
def IsSumOfPolygonal (s m n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ m ∧ (l.map (polygonal s)).sum = n

/-- Lagrange's four-square theorem in polygonal form (`s = 4`). -/
theorem fermat_polygonal_four (n : ℕ) : IsSumOfPolygonal 4 4 n := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  refine ⟨[a, b, c, d], by simp, ?_⟩
  simp [polygonal_four]
  omega

end PolygonalDefs

section ThreeSquaresModEight

open MeasureTheory
open scoped Matrix

/-- Minkowski bound for a `2 × 2` upper-triangular real matrix `R` with `R.det = 1`:
there exists a nonzero `c : Fin 2 → ℤ` such that `‖Rᵀ *ᵥ c‖^2 < 2`. -/
private lemma minkowski_upper_two (R : Matrix (Fin 2) (Fin 2) ℝ) (hdet : R.det = 1) :
    ∃ c : Fin 2 → ℤ, c ≠ 0 ∧ ∑ i : Fin 2, (Rᵀ.mulVec (fun j => (c j : ℝ)) i) ^ 2 < 2 := by
  have hdetT : Rᵀ.det = 1 := by rw [Matrix.det_transpose, hdet]
  have hunitT : IsUnit Rᵀ.det := by rw [hdetT]; exact isUnit_one
  let invR : Invertible Rᵀ :=
    ⟨Rᵀ⁻¹, Matrix.nonsing_inv_mul Rᵀ hunitT, Matrix.mul_nonsing_inv Rᵀ hunitT⟩
  let eL : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := @Matrix.toLinearEquiv' _ _ _ _ _ Rᵀ invR
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := (Pi.basisFun ℝ (Fin 2)).map eL
  have h_fund := ZSpan.isAddFundamentalDomain' b volume
  have h_vol_fund : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.volume_fundamentalDomain b]
    have hmat : Matrix.of (⇑b) = R := by
      ext i j
      simp only [Matrix.of_apply, b, Module.Basis.map_apply, Pi.basisFun_apply]
      change Rᵀ.mulVec (Pi.single i 1) j = R i j
      simp [Matrix.mulVec_single]
    rw [hmat, hdet, abs_one, ENNReal.ofReal_one]
  let s : Set (Fin 2 → ℝ) := { x | ∑ i : Fin 2, x i ^ 2 < 2 }
  have hs_eq : s = (WithLp.toLp 2) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (√2) := by
    ext x
    simp only [s, Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq,
      EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_lt' (by positivity)]
    simp [Fin.sum_univ_two]
  have hs_symm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simpa [s] using hx
  have hs_conv : Convex ℝ s := by
    rw [hs_eq]
    exact (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) (√2)).linear_preimage
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
  have hs_vol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 2 → ℝ) <
      volume s := by
    rw [h_vol_fund, one_mul, Module.finrank_fin_fun, hs_eq]
    rw [(PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    have hγ : Real.Gamma ((2 : ℕ) / 2 + 1 : ℝ) = 1 := by norm_num
    rw [hγ, div_one]
    have hpow1 : √2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have hpow2 : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), hpow1, hpow2,
      ← ENNReal.ofReal_mul (by positivity)]
    have h4 : (2 : ENNReal) ^ 2 = ENNReal.ofReal 4 := by norm_num
    rw [h4]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [Real.pi_gt_three])
  let h_cnt : Countable ↥(Submodule.span ℤ (Set.range ⇑b)).toAddSubgroup := by
    refine (Function.Surjective.countable (f := fun c : Fin 2 → ℤ =>
      (⟨∑ i : Fin 2, (c i : ℤ) • b i,
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
        ↥(Submodule.span ℤ (Set.range ⇑b)).toAddSubgroup)) ?_)
    rintro ⟨v, hv⟩
    change v ∈ Submodule.span ℤ (Set.range ⇑b) at hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  obtain ⟨⟨v, hv_mem⟩, hv_nz, hv_s⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure h_fund hs_symm hs_conv hs_vol
  change v ∈ Submodule.span ℤ (Set.range ⇑b) at hv_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
  rcases hv_mem with ⟨c, rfl⟩
  have hc_nz : c ≠ 0 := by
    intro hc0
    apply hv_nz
    ext i
    simp [hc0]
  refine ⟨c, hc_nz, ?_⟩
  have hsum_eq : (∑ i : Fin 2, (c i : ℤ) • b i) = Rᵀ.mulVec (fun j => (c j : ℝ)) := by
    ext i
    simp [b, eL, Matrix.toLinearEquiv', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [← hsum_eq]
  exact hv_s

/-- Minkowski bound for a `3 × 3` real matrix `R` with `R.det = 1`:
there exists a nonzero `c : Fin 3 → ℤ` such that `‖Rᵀ *ᵥ c‖^2 < 2`. -/
private lemma minkowski_upper_three (R : Matrix (Fin 3) (Fin 3) ℝ) (hdet : R.det = 1) :
    ∃ c : Fin 3 → ℤ, c ≠ 0 ∧ ∑ i : Fin 3, (Rᵀ.mulVec (fun j => (c j : ℝ)) i) ^ 2 < 2 := by
  have hdetT : Rᵀ.det = 1 := by rw [Matrix.det_transpose, hdet]
  have hunitT : IsUnit Rᵀ.det := by rw [hdetT]; exact isUnit_one
  let invR : Invertible Rᵀ :=
    ⟨Rᵀ⁻¹, Matrix.nonsing_inv_mul Rᵀ hunitT, Matrix.mul_nonsing_inv Rᵀ hunitT⟩
  let eL : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := @Matrix.toLinearEquiv' _ _ _ _ _ Rᵀ invR
  let b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := (Pi.basisFun ℝ (Fin 3)).map eL
  have h_fund := ZSpan.isAddFundamentalDomain' b volume
  have h_vol_fund : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.volume_fundamentalDomain b]
    have hmat : Matrix.of (⇑b) = R := by
      ext i j
      simp only [Matrix.of_apply, b, Module.Basis.map_apply, Pi.basisFun_apply]
      change Rᵀ.mulVec (Pi.single i 1) j = R i j
      simp [Matrix.mulVec_single]
    rw [hmat, hdet, abs_one, ENNReal.ofReal_one]
  let s : Set (Fin 3 → ℝ) := { x | ∑ i : Fin 3, x i ^ 2 < 2 }
  have hs_eq : s = (WithLp.toLp 2) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (√2) := by
    ext x
    simp only [s, Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq,
      EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_lt' (by positivity)]
    simp [Fin.sum_univ_three]
  have hs_symm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simpa [s] using hx
  have hs_conv : Convex ℝ s := by
    rw [hs_eq]
    exact (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) (√2)).linear_preimage
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have hs_vol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) <
      volume s := by
    rw [h_vol_fund, one_mul, Module.finrank_fin_fun, hs_eq]
    rw [(PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    have hγ : Real.Gamma ((3 : ℕ) / 2 + 1 : ℝ) = (3 / 4 : ℝ) * √Real.pi := by
      have h1 : ((3 : ℕ) / 2 + 1 : ℝ) = (3 / 2 : ℝ) + 1 := by norm_num
      have h2 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    rw [hγ]
    have hpow1 : √2 ^ 3 = 2 * √2 := by
      rw [pow_succ, Real.sq_sqrt (by positivity), mul_comm]
    have hpow2 : √Real.pi ^ 3 = Real.pi * √Real.pi := by
      rw [pow_succ, Real.sq_sqrt (le_of_lt Real.pi_pos), mul_comm]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), hpow1, hpow2]
    have hdiv : (Real.pi * √Real.pi) / ((3 / 4 : ℝ) * √Real.pi) = 4 * Real.pi / 3 := by
      have hpi_ne : √Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
      field_simp [hpi_ne]
    rw [hdiv, ← ENNReal.ofReal_mul (by positivity)]
    have h_sqrt2 : (7 / 5 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have h_gt : (8 : ℝ) < 2 * √2 * (4 * Real.pi / 3) := by
      have hpi := Real.pi_gt_three
      nlinarith
    have h_pow : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h_pow]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h_gt
  let h_cnt : Countable ↥(Submodule.span ℤ (Set.range ⇑b)).toAddSubgroup := by
    refine (Function.Surjective.countable (f := fun c : Fin 3 → ℤ =>
      (⟨∑ i : Fin 3, (c i : ℤ) • b i,
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
        ↥(Submodule.span ℤ (Set.range ⇑b)).toAddSubgroup)) ?_)
    rintro ⟨v, hv⟩
    change v ∈ Submodule.span ℤ (Set.range ⇑b) at hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  obtain ⟨⟨v, hv_mem⟩, hv_nz, hv_s⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure h_fund hs_symm hs_conv hs_vol
  change v ∈ Submodule.span ℤ (Set.range ⇑b) at hv_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
  rcases hv_mem with ⟨c, rfl⟩
  have hc_nz : c ≠ 0 := by
    intro hc0
    apply hv_nz
    ext i
    simp [hc0]
  refine ⟨c, hc_nz, ?_⟩
  have hsum_eq : (∑ i : Fin 3, (c i : ℤ) • b i) = Rᵀ.mulVec (fun j => (c j : ℝ)) := by
    ext i
    simp [b, eL, Matrix.toLinearEquiv', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [← hsum_eq]
  exact hv_s

/-- Extension of a coprime pair `(w₀, w₁) : ℤ × ℤ` to a `2 × 2` integer matrix of determinant `1`. -/
private lemma exists_mat_two_of_coprime {w₀ w₁ : ℤ} (hcop : Int.gcd w₀ w₁ = 1) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℤ, P.det = 1 ∧ P 0 0 = w₀ ∧ P 1 0 = w₁ := by
  let a₀ := Int.gcdA w₀ w₁
  let a₁ := Int.gcdB w₀ w₁
  have hbez : w₀ * a₀ + w₁ * a₁ = 1 := by
    have h := Int.gcd_eq_gcd_ab w₀ w₁
    rw [hcop] at h
    push_cast at h
    dsimp only [a₀, a₁]
    linarith
  refine ⟨!![w₀, -a₁; w₁, a₀], ?_, rfl, rfl⟩
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- Reduction of a `2 × 2` symmetric positive definite integer matrix of determinant `1`
to the identity matrix. -/
private lemma posDef_two_eq_one (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hsym : A 0 1 = A 1 0) (h00 : 0 < A 0 0) (hdet : A.det = 1) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℤ, Q.det = 1 ∧ Qᵀ * A * Q = 1 := by
  have ha_pos : (0 : ℝ) < (A 0 0 : ℝ) := by exact_mod_cast h00
  let sA : ℝ := √(A 0 0 : ℝ)
  have hsA_pos : 0 < sA := Real.sqrt_pos.mpr ha_pos
  have hsA_ne : sA ≠ 0 := ne_of_gt hsA_pos
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![sA, (A 0 1 : ℝ) / sA; 0, 1 / sA]
  have hR_det : R.det = 1 := by
    simp [R, Matrix.det_fin_two]
    field_simp [hsA_ne]
  have hR_sq : Rᵀ * R = A.map (Int.cast : ℤ → ℝ) := by
    have hdet_r : (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) * (A 1 0 : ℝ) = 1 := by
      have h := congrArg (Int.cast : ℤ → ℝ) hdet
      simpa [Matrix.det_fin_two] using h
    have hsym_r : (A 0 1 : ℝ) = (A 1 0 : ℝ) := by exact_mod_cast hsym
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]
    · rw [← sq, Real.sq_sqrt (le_of_lt ha_pos)]
    · field_simp [hsA_ne]
    · erw [hsym_r]; field_simp [hsA_ne]
    · have hs2 : sA ^ 2 = (A 0 0 : ℝ) := Real.sq_sqrt (le_of_lt ha_pos)
      field_simp [hsA_ne]
      rw [hs2]
      erw [← hsym_r] at hdet_r
      linarith
  obtain ⟨c, hc_nz, hc_lt⟩ := minkowski_upper_two Rᵀ (by rw [Matrix.det_transpose, hR_det])
  simp only [Matrix.transpose_transpose] at hc_lt
  let quad : ℤ := (c 0 * (A 0 0 * c 0 + A 0 1 * c 1) + c 1 * (A 1 0 * c 0 + A 1 1 * c 1))
  have hquad_real : (quad : ℝ) = ∑ i : Fin 2, (R.mulVec (fun j => (c j : ℝ)) i) ^ 2 := by
    have h1 : (quad : ℝ) = (fun j => (c j : ℝ)) ⬝ᵥ (A.map (Int.cast : ℤ → ℝ)).mulVec (fun j => (c j : ℝ)) := by
      simp [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [h1, ← hR_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  have hquad_pos : 0 < quad := by
    have h_pos_r : (0 : ℝ) < ∑ i : Fin 2, (R.mulVec (fun j => (c j : ℝ)) i) ^ 2 := by
      have hne : R.mulVec (fun j => (c j : ℝ)) ≠ 0 := by
        intro h0
        apply hc_nz
        have h0' := congrArg (R⁻¹.mulVec) h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr (by rw [hR_det]; norm_num)),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h0'
        ext i
        exact Int.cast_eq_zero.mp (congrFun h0' i)
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
      have hi₀_sq : 0 < (R.mulVec (fun j => (c j : ℝ)) i₀) ^ 2 := sq_pos_of_ne_zero hi₀
      exact lt_of_lt_of_le hi₀_sq
        (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))
    rw [← hquad_real] at h_pos_r
    exact Int.cast_pos.mp h_pos_r
  have hquad_lt : quad < 2 := by
    rw [← hquad_real] at hc_lt
    exact Int.cast_lt.mp hc_lt
  have hquad_eq : quad = 1 := by omega
  have hcop : Int.gcd (c 0) (c 1) = 1 := by
    by_contra hne
    let g : ℤ := Int.gcd (c 0) (c 1)
    have hdvd0 : g ∣ c 0 := Int.gcd_dvd_left _ _
    have hdvd1 : g ∣ c 1 := Int.gcd_dvd_right _ _
    have hdvd_q : (g ^ 2) ∣ quad := by
      rcases hdvd0 with ⟨q0, hq0⟩
      rcases hdvd1 with ⟨q1, hq1⟩
      refine ⟨q0 * (A 0 0 * q0 + A 0 1 * q1) + q1 * (A 1 0 * q0 + A 1 1 * q1), ?_⟩
      change c 0 * (A 0 0 * c 0 + A 0 1 * c 1) + c 1 * (A 1 0 * c 0 + A 1 1 * c 1) = _
      rw [hq0, hq1]
      ring
    rw [hquad_eq] at hdvd_q
    have h_le : g ^ 2 ≤ 1 := Int.le_of_dvd (by decide) hdvd_q
    have hg_pos : 0 < Int.gcd (c 0) (c 1) := by
      by_contra hg0
      have hg_eq : Int.gcd (c 0) (c 1) = 0 := Nat.eq_zero_of_not_pos hg0
      have h0 := Int.gcd_eq_zero_iff.mp hg_eq
      apply hc_nz
      ext i
      rcases i with ⟨i, hi⟩
      interval_cases i
      · exact h0.1
      · exact h0.2
    have hg_ge : (2 : ℤ) ≤ Int.gcd (c 0) (c 1) := by
      exact_mod_cast Nat.lt_of_le_of_ne hg_pos (Ne.symm hne)
    nlinarith
  obtain ⟨P, hP_det, hP0, hP1⟩ := exists_mat_two_of_coprime hcop
  let A' := Pᵀ * A * P
  have hA'_00 : A' 0 0 = 1 := by
    calc A' 0 0 = P 0 0 * (A 0 0 * P 0 0 + A 0 1 * P 1 0) + P 1 0 * (A 1 0 * P 0 0 + A 1 1 * P 1 0) := by
          simp [A', Matrix.mul_apply, Fin.sum_univ_two]; ring
      _ = quad := by rw [hP0, hP1]
      _ = 1 := hquad_eq
  have hA'_sym : A' 0 1 = A' 1 0 := by
    simp only [A', Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [hsym]; ring
  have hA'_det : A'.det = 1 := by
    simp [A', Matrix.det_mul, Matrix.det_transpose, hP_det, hdet]
  let k := A' 0 1
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![1, -k; 0, 1]
  have hU_det : U.det = 1 := by simp [U, Matrix.det_fin_two]
  refine ⟨P * U, by simp [Matrix.det_mul, hP_det, hU_det], ?_⟩
  have hM_eq : (P * U)ᵀ * A * (P * U) = Uᵀ * A' * U := by
    simp only [A', Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hM_eq]
  have hM_00 : (Uᵀ * A' * U) 0 0 = 1 := by
    simp [U, Matrix.mul_apply, Fin.sum_univ_two, hA'_00]
  have hM_01 : (Uᵀ * A' * U) 0 1 = 0 := by
    simp [U, Matrix.mul_apply, Fin.sum_univ_two, hA'_00, k]
  have hM_10 : (Uᵀ * A' * U) 1 0 = 0 := by
    simp [U, Matrix.mul_apply, Fin.sum_univ_two, hA'_00, hA'_sym, k]
  have hM_det : (Uᵀ * A' * U).det = 1 := by
    simp [Matrix.det_mul, Matrix.det_transpose, hU_det, hA'_det]
  have hM_11 : (Uᵀ * A' * U) 1 1 = 1 := by
    have hd := hM_det
    rw [Matrix.det_fin_two, hM_00, hM_01, hM_10] at hd
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hM_00, hM_01, hM_10, hM_11]

/-- Extension of a coprime triple `(v₀, v₁, v₂) : ℤ × ℤ × ℤ` to a `3 × 3` integer matrix
of determinant `1`. -/
private lemma exists_mat_three_of_coprime {v₀ v₁ v₂ : ℤ}
    (hcop : Int.gcd v₀ (Int.gcd v₁ v₂ : ℕ) = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det = 1 ∧ P 0 0 = v₀ ∧ P 1 0 = v₁ ∧ P 2 0 = v₂ := by
  by_cases hg0 : Int.gcd v₁ v₂ = 0
  · have hg0' := Int.gcd_eq_zero_iff.mp hg0
    have hv1 : v₁ = 0 := hg0'.1
    have hv2 : v₂ = 0 := hg0'.2
    rw [hv1, hv2] at hcop
    simp only [Int.natAbs_zero, Nat.cast_zero, Int.gcd_zero] at hcop
    rcases Int.natAbs_eq_iff.mp hcop with hv0 | hv0
    · refine ⟨!![1, 0, 0; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three], hv0.symm, hv1.symm, hv2.symm⟩
    · refine ⟨!![-1, 0, 0; 0, -1, 0; 0, 0, 1], by simp [Matrix.det_fin_three], hv0.symm, hv1.symm, hv2.symm⟩
  · let g : ℤ := (Int.gcd v₁ v₂ : ℤ)
    let w₁ := v₁ / g
    let w₂ := v₂ / g
    have hw1 : v₁ = g * w₁ := (Int.mul_ediv_cancel' (Int.gcd_dvd_left v₁ v₂)).symm
    have hw2 : v₂ = g * w₂ := (Int.mul_ediv_cancel' (Int.gcd_dvd_right v₁ v₂)).symm
    have hcop_w : Int.gcd w₁ w₂ = 1 := by
      have hg_gcd : Int.gcd (g * w₁) (g * w₂) = Int.natAbs g * Int.gcd w₁ w₂ := Int.gcd_mul_left g w₁ w₂
      rw [← hw1, ← hw2] at hg_gcd
      have h_abs : Int.natAbs g = Int.gcd v₁ v₂ := Int.natAbs_natCast _
      rw [h_abs] at hg_gcd
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hg0) (hg_gcd.symm.trans (mul_one _).symm)
    let a₁ := Int.gcdA w₁ w₂
    let a₂ := Int.gcdB w₁ w₂
    have ha : w₁ * a₁ + w₂ * a₂ = 1 := by
      have h := Int.gcd_eq_gcd_ab w₁ w₂
      rw [hcop_w] at h
      push_cast at h
      dsimp only [a₁, a₂]
      linarith
    let b₀ := Int.gcdA v₀ g
    let b₁ := Int.gcdB v₀ g
    have hb : v₀ * b₀ + g * b₁ = 1 := by
      have h := Int.gcd_eq_gcd_ab v₀ g
      have hcop' : Int.gcd v₀ g = 1 := by simpa [g] using hcop
      rw [hcop'] at h
      push_cast at h
      dsimp only [b₀, b₁]
      linarith
    refine ⟨!![v₀, -b₁, 0; v₁, b₀ * w₁, -a₂; v₂, b₀ * w₂, a₁], ?_, rfl, rfl, rfl⟩
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    trans v₀ * b₀ * (w₁ * a₁ + w₂ * a₂) + b₁ * g * (w₁ * a₁ + w₂ * a₂)
    · rw [hw1, hw2]; ring
    · rw [← add_mul, ha, mul_one, mul_comm b₁ g]; exact hb

/-- Reduction of a `3 × 3` symmetric positive definite integer matrix of determinant `1`
to the identity matrix. -/
private lemma posDef_three_eq_one (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hs01 : A 0 1 = A 1 0) (hs02 : A 0 2 = A 2 0) (hs12 : A 1 2 = A 2 1)
    (h00 : 0 < A 0 0) (hd2 : 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0) (hdet : A.det = 1) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℤ, M.det = 1 ∧ Mᵀ * A * M = 1 := by
  have ha_pos : (0 : ℝ) < (A 0 0 : ℝ) := by exact_mod_cast h00
  have hd2_pos : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) * (A 1 0 : ℝ) := by
    exact_mod_cast hd2
  let r00 : ℝ := √(A 0 0 : ℝ)
  have hr00_pos : 0 < r00 := Real.sqrt_pos.mpr ha_pos
  have hr00_ne : r00 ≠ 0 := ne_of_gt hr00_pos
  have hr00_sq : r00 ^ 2 = (A 0 0 : ℝ) := Real.sq_sqrt (le_of_lt ha_pos)
  let r01 : ℝ := (A 0 1 : ℝ) / r00
  let r02 : ℝ := (A 0 2 : ℝ) / r00
  let r11 : ℝ := √(((A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) ^ 2) / (A 0 0 : ℝ))
  have hd2_sq_pos : 0 < ((A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) ^ 2) / (A 0 0 : ℝ) := by
    have h01 : (A 0 1 : ℝ) = (A 1 0 : ℝ) := by exact_mod_cast hs01
    rw [← h01] at hd2_pos
    rw [sq]
    exact div_pos hd2_pos ha_pos
  have hr11_pos : 0 < r11 := Real.sqrt_pos.mpr hd2_sq_pos
  have hr11_ne : r11 ≠ 0 := ne_of_gt hr11_pos
  have hr11_sq : r11 ^ 2 = ((A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) ^ 2) / (A 0 0 : ℝ) :=
    Real.sq_sqrt (le_of_lt hd2_sq_pos)
  let r12 : ℝ := ((A 1 2 : ℝ) - r01 * r02) / r11
  let r22 : ℝ := 1 / (r00 * r11)
  let R : Matrix (Fin 3) (Fin 3) ℝ := !![r00, r01, r02; 0, r11, r12; 0, 0, r22]
  have hR_det : R.det = 1 := by
    simp [R, Matrix.det_fin_three]
    dsimp only [r22]
    field_simp [hr00_ne, hr11_ne]
  have hR_sq : Rᵀ * R = A.map (Int.cast : ℤ → ℝ) := by
    have h01 : (A 0 1 : ℝ) = (A 1 0 : ℝ) := by exact_mod_cast hs01
    have h02 : (A 0 2 : ℝ) = (A 2 0 : ℝ) := by exact_mod_cast hs02
    have h12 : (A 1 2 : ℝ) = (A 2 1 : ℝ) := by exact_mod_cast hs12
    have hdet_r : (A.map (Int.cast : ℤ → ℝ)).det = 1 := by
      change ((Int.castRingHom ℝ).mapMatrix A).det = 1
      rw [← RingHom.map_det, hdet]
      norm_num
    simp only [Matrix.det_fin_three, Matrix.map_apply] at hdet_r
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [← sq, hr00_sq]
    · dsimp only [r01]; field_simp [hr00_ne]
    · dsimp only [r02]; field_simp [hr00_ne]
    · erw [← h01]; dsimp only [r01]; field_simp [hr00_ne]
    · dsimp only [r01]
      have h1 : (A 0 1 : ℝ) / r00 * ((A 0 1 : ℝ) / r00) + r11 * r11 =
          (A 0 1 : ℝ) ^ 2 / r00 ^ 2 + r11 ^ 2 := by ring
      rw [h1, hr00_sq, hr11_sq]
      field_simp [ne_of_gt ha_pos]
      ring
    · dsimp only [r01, r02, r12]; field_simp [hr00_ne, hr11_ne]; ring
    · erw [← h02]; dsimp only [r02]; field_simp [hr00_ne]
    · erw [← h12]; dsimp only [r01, r02, r12]; field_simp [hr00_ne, hr11_ne]; ring
    · dsimp only [r02, r12, r22, r01]
      have h_all : ((A 0 2 : ℝ) / r00) * ((A 0 2 : ℝ) / r00) +
          (((A 1 2 : ℝ) - (A 0 1 : ℝ) / r00 * ((A 0 2 : ℝ) / r00)) / r11) *
            (((A 1 2 : ℝ) - (A 0 1 : ℝ) / r00 * ((A 0 2 : ℝ) / r00)) / r11) +
          1 / (r00 * r11) * (1 / (r00 * r11)) =
          ((A 0 2 : ℝ) ^ 2 * r11 ^ 2 + ((A 1 2 : ℝ) * r00 ^ 2 - (A 0 1 : ℝ) * (A 0 2 : ℝ)) ^ 2 / r00 ^ 2 + 1) /
            (r00 ^ 2 * r11 ^ 2) := by
        field_simp [hr00_ne, hr11_ne]
      rw [h_all, hr00_sq, hr11_sq]
      have ha_ne : (A 0 0 : ℝ) ≠ 0 := ne_of_gt ha_pos
      have hd_ne : (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) ^ 2 ≠ 0 := by
        rw [← h01] at hd2_pos; rw [sq]; exact ne_of_gt hd2_pos
      field_simp [ha_ne, hd_ne]
      erw [← h01, ← h02, ← h12] at hdet_r
      nlinarith
  obtain ⟨c, hc_nz, hc_lt⟩ := minkowski_upper_three Rᵀ (by rw [Matrix.det_transpose, hR_det])
  simp only [Matrix.transpose_transpose] at hc_lt
  let quad : ℤ := ∑ i : Fin 3, c i * ∑ j : Fin 3, A i j * c j
  have hquad_real : (quad : ℝ) = ∑ i : Fin 3, (R.mulVec (fun j => (c j : ℝ)) i) ^ 2 := by
    have h1 : (quad : ℝ) = (fun j => (c j : ℝ)) ⬝ᵥ (A.map (Int.cast : ℤ → ℝ)).mulVec (fun j => (c j : ℝ)) := by
      simp [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    rw [h1, ← hR_sq]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  have hquad_pos : 0 < quad := by
    have h_pos_r : (0 : ℝ) < ∑ i : Fin 3, (R.mulVec (fun j => (c j : ℝ)) i) ^ 2 := by
      have hne : R.mulVec (fun j => (c j : ℝ)) ≠ 0 := by
        intro h0
        apply hc_nz
        have h0' := congrArg (R⁻¹.mulVec) h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr (by rw [hR_det]; norm_num)),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h0'
        ext i
        exact Int.cast_eq_zero.mp (congrFun h0' i)
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
      have hi₀_sq : 0 < (R.mulVec (fun j => (c j : ℝ)) i₀) ^ 2 := sq_pos_of_ne_zero hi₀
      exact lt_of_lt_of_le hi₀_sq
        (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))
    rw [← hquad_real] at h_pos_r
    exact Int.cast_pos.mp h_pos_r
  have hquad_lt : quad < 2 := by
    rw [← hquad_real] at hc_lt
    exact Int.cast_lt.mp hc_lt
  have hquad_eq : quad = 1 := by omega
  have hcop : Int.gcd (c 0) (Int.gcd (c 1) (c 2) : ℕ) = 1 := by
    by_contra hne
    let g := Int.gcd (c 0) (Int.gcd (c 1) (c 2) : ℕ)
    have hg0 : g ≠ 0 := by
      intro hg
      have h0' := Int.gcd_eq_zero_iff.mp hg
      have h1' := Int.gcd_eq_zero_iff.mp (Int.ofNat_eq_zero.mp (by exact_mod_cast h0'.2))
      apply hc_nz
      ext i; fin_cases i
      · exact h0'.1
      · exact h1'.1
      · exact h1'.2
    have hd0 : (g : ℤ) ∣ c 0 := Int.gcd_dvd_left _ _
    have hd12 : (g : ℤ) ∣ (Int.gcd (c 1) (c 2) : ℤ) := Int.gcd_dvd_right _ _
    have hd1 : (g : ℤ) ∣ c 1 := hd12.trans (Int.gcd_dvd_left _ _)
    have hd2' : (g : ℤ) ∣ c 2 := hd12.trans (Int.gcd_dvd_right _ _)
    have hd_all : ∀ i : Fin 3, (g : ℤ) ∣ c i := by
      intro i; fin_cases i <;> assumption
    have hd_quad : ((g : ℤ) ^ 2) ∣ quad := by
      choose q hq using hd_all
      refine ⟨∑ i : Fin 3, q i * ∑ j : Fin 3, A i j * q j, ?_⟩
      simp only [quad, hq, Fin.sum_univ_three]
      ring
    rw [hquad_eq] at hd_quad
    have h_le : (g : ℤ) ^ 2 ≤ 1 := Int.le_of_dvd (by decide) hd_quad
    have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
    have hg_ge : (2 : ℤ) ≤ g := by exact_mod_cast Nat.lt_of_le_of_ne hg_pos (Ne.symm hne)
    nlinarith
  obtain ⟨P, hP_det, hP0, hP1, hP2⟩ := exists_mat_three_of_coprime hcop
  let A' := Pᵀ * A * P
  have hA'_00 : A' 0 0 = 1 := by
    have h1 : A' 0 0 = ∑ i : Fin 3, P i 0 * ∑ j : Fin 3, A i j * P j 0 := by
      simp [A', Matrix.mul_apply, Fin.sum_univ_three]; ring
    rw [h1]
    have hp_eq : ∀ i : Fin 3, P i 0 = c i := by
      intro i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, hP0, hP1, hP2]
    simp only [hp_eq]
    exact hquad_eq
  have hA'_sym01 : A' 0 1 = A' 1 0 := by
    simp only [A', Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    rw [hs01, hs02, hs12]; ring
  have hA'_sym02 : A' 0 2 = A' 2 0 := by
    simp only [A', Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    rw [hs01, hs02, hs12]; ring
  have hA'_sym12 : A' 1 2 = A' 2 1 := by
    simp only [A', Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    rw [hs01, hs02, hs12]; ring
  have hA'_det : A'.det = 1 := by
    simp [A', Matrix.det_mul, Matrix.det_transpose, hP_det, hdet]
  let U : Matrix (Fin 3) (Fin 3) ℤ := !![1, -A' 0 1, -A' 0 2; 0, 1, 0; 0, 0, 1]
  have hU_det : U.det = 1 := by simp [U, Matrix.det_fin_three]
  let A'' := Uᵀ * A' * U
  have hA''_00 : A'' 0 0 = 1 := by
    simp [A'', U, Matrix.mul_apply, Fin.sum_univ_three, hA'_00]
  have hA''_01 : A'' 0 1 = 0 := by
    simp [A'', U, Matrix.mul_apply, Fin.sum_univ_three, hA'_00]
  have hA''_02 : A'' 0 2 = 0 := by
    simp [A'', U, Matrix.mul_apply, Fin.sum_univ_three, hA'_00]
  have hA''_10 : A'' 1 0 = 0 := by
    simp [A'', U, Matrix.mul_apply, Fin.sum_univ_three, hA'_00, hA'_sym01]
  have hA''_20 : A'' 2 0 = 0 := by
    simp [A'', U, Matrix.mul_apply, Fin.sum_univ_three, hA'_00, hA'_sym02]
  have hA''_sym12 : A'' 1 2 = A'' 2 1 := by
    simp only [A'', U, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    rw [hA'_sym01, hA'_sym02, hA'_sym12]; ring
  have hA''_det : A''.det = 1 := by
    simp [A'', Matrix.det_mul, Matrix.det_transpose, hU_det, hA'_det]
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![A'' 1 1, A'' 1 2; A'' 2 1, A'' 2 2]
  have hB_det : B.det = 1 := by
    have hd := hA''_det
    rw [Matrix.det_fin_three, hA''_00, hA''_01, hA''_02, hA''_10, hA''_20] at hd
    simp only [B, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hB_00 : 0 < B 0 0 := by
    let v1 : Fin 3 → ℝ := (P * U).map (Int.cast : ℤ → ℝ) |>.mulVec (Pi.single 1 1)
    have hv1_nz : v1 ≠ 0 := by
      intro h0
      have hdetPU : ((P * U).map (Int.cast : ℤ → ℝ)).det = 1 := by
        change ((Int.castRingHom ℝ).mapMatrix (P * U)).det = 1
        rw [← RingHom.map_det, Matrix.det_mul, hP_det, hU_det]
        norm_num
      have h0' := congrArg (((P * U).map (Int.cast : ℤ → ℝ))⁻¹.mulVec) h0
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hdetPU]; norm_num)),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h0'
      have h1 := congrFun h0' 1
      simp at h1
    have hRv1_nz : R.mulVec v1 ≠ 0 := by
      intro h0
      apply hv1_nz
      have h0' := congrArg (R⁻¹.mulVec) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr (by rw [hR_det]; norm_num)),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h0'
      exact h0'
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hRv1_nz
    have hpos_r : (0 : ℝ) < ∑ i : Fin 3, (R.mulVec v1 i) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
        (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))
    have h_eq_r : ((A'' 1 1 : ℤ) : ℝ) = ∑ i : Fin 3, (R.mulVec v1 i) ^ 2 := by
      have h1 : ((A'' 1 1 : ℤ) : ℝ) = v1 ⬝ᵥ (A.map (Int.cast : ℤ → ℝ)).mulVec v1 := by
        simp only [A'', A', Matrix.mul_assoc, v1]
        simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        ring
      rw [h1, ← hR_sq]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    rw [← h_eq_r] at hpos_r
    exact Int.cast_pos.mp hpos_r
  obtain ⟨Q, hQ_det, hQ_eq⟩ := posDef_two_eq_one B hA''_sym12 hB_00 hB_det
  let Q₃ : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 0, 0; 0, Q 0 0, Q 0 1; 0, Q 1 0, Q 1 1]
  have hQ3_det : Q₃.det = 1 := by
    have hq := hQ_det
    rw [Matrix.det_fin_two] at hq
    simp [Q₃, Matrix.det_fin_three, hq]
  refine ⟨P * U * Q₃, by simp [Matrix.det_mul, hP_det, hU_det, hQ3_det], ?_⟩
  have h_assoc : (P * U * Q₃)ᵀ * A * (P * U * Q₃) = Q₃ᵀ * A'' * Q₃ := by
    simp only [A'', A', Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h_assoc]
  have h_block : ∀ i j : Fin 2, (Qᵀ * B * Q) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    intro i j; rw [hQ_eq]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Q₃, Matrix.mul_apply, Fin.sum_univ_three, hA''_00, hA''_01, hA''_02]
  · simp [Q₃, Matrix.mul_apply, Fin.sum_univ_three, hA''_01, hA''_02]
  · simp [Q₃, Matrix.mul_apply, Fin.sum_univ_three, hA''_01, hA''_02]
  · simp [Q₃, Matrix.mul_apply, Fin.sum_univ_three, hA''_10, hA''_20]
  · have hb00 := h_block 0 0
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq] at hb00
    simpa [Q₃, Matrix.mul_apply, Fin.sum_univ_three, hA''_01, hA''_02, hA''_10, hA''_20] using hb00
  · have hb01 := h_block 0 1
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at hb01
    simpa [Q₃, Matrix.mul_apply, Fin.sum_univ_three, hA''_01, hA''_02, hA''_10, hA''_20] using hb01
  · simp [Q₃, Matrix.mul_apply, Fin.sum_univ_three, hA''_10, hA''_20]
  · have hb10 := h_block 1 0
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at hb10
    simpa [Q₃, Matrix.mul_apply, Fin.sum_univ_three, hA''_01, hA''_02] using hb10
  · have hb11 := h_block 1 1
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq] at hb11
    simpa [Q₃, Matrix.mul_apply, Fin.sum_univ_three, hA''_01, hA''_02] using hb11

/-- Every natural number `n ≡ 3 (mod 8)` is a sum of three squares. -/
theorem sum_three_squares_mod_eight (n : ℕ) (hn : n % 8 = 3) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  have hn_ge3 : 3 ≤ n := by omega
  let r : ℕ := (n - 1) / 2
  have hr2 : 2 * r + 1 = n := by omega
  have hcop_rn : r.Coprime n := by
    rw [← hr2]
    exact Nat.coprime_of_dvd' fun k _ hk1 hk2 => by
      have hk_dvd : k ∣ 2 * r + 1 - 2 * r := Nat.dvd_sub hk2 (dvd_mul_of_dvd_right hk1 2)
      simpa using hk_dvd
  have hcop_4n : (4 : ℕ).Coprime n := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega)))
  obtain ⟨k₀, hk₀_mod4, hk₀_modn⟩ := Nat.chineseRemainder hcop_4n 1 r
  have hcop_k0 : k₀.Coprime (4 * n) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, hk₀_mod4.gcd_eq]; norm_num
    · rw [Nat.Coprime, hk₀_modn.gcd_eq]; exact hcop_rn
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq n (q := 4 * n) (a := k₀) (by omega) hcop_k0
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_mod4 : p % 4 = 1 := by
    have h1 : p ≡ 1 [MOD 4] := (hp_mod.of_dvd (dvd_mul_right 4 n)).trans hk₀_mod4
    simpa [Nat.ModEq] using h1
  have hp_modn : p ≡ r [MOD n] := (hp_mod.of_dvd (dvd_mul_left n 4)).trans hk₀_modn
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hp_ne2 : p ≠ 2 := by omega
  have hn_dvd : n ∣ 2 * p + 1 := by
    have hmod : 2 * p + 1 ≡ 2 * r + 1 [MOD n] := (hp_modn.mul_left 2).add_right 1
    rw [hr2] at hmod
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod)
  let c : ℕ := (2 * p + 1) / n
  have hc_mul : c * n = 2 * p + 1 := Nat.div_mul_cancel hn_dvd
  have hc_pos : 0 < c := by nlinarith
  have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
  -- Show `-n` is a square modulo `p` via quadratic reciprocity.
  have h_jac_neg1_p : jacobiSym (-1) p = 1 := by
    rw [jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_one_mod_four hp_mod4]
  have h_jac_n_p : jacobiSym n p = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hn_odd hp_mod4]
    have h_mod_p : jacobiSym p n = jacobiSym r n :=
      jacobiSym.mod_left' (by
        have h := hp_modn
        rw [Nat.ModEq] at h
        exact_mod_cast h)
    rw [h_mod_p]
    have h2r : jacobiSym (2 * r : ℤ) n = jacobiSym (-1) n :=
      jacobiSym.mod_left' (by
        have h1 : (2 * r : ℤ) = (-1 : ℤ) + 1 * (n : ℤ) := by omega
        rw [h1, Int.add_mul_emod_self_right])
    rw [jacobiSym.mul_left] at h2r
    have h_neg1_n : jacobiSym (-1) n = -1 := by
      rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_three_mod_four]
      omega
    have h_two_n : jacobiSym 2 n = -1 := by
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_eq_if_mod_eight, hn]
      norm_num
      omega
    rw [h_two_n, h_neg1_n] at h2r
    linarith
  have h_jac_neg_n_p : jacobiSym (-n) p = 1 := by
    have hmul : (-n : ℤ) = -1 * (n : ℤ) := by ring
    rw [hmul, jacobiSym.mul_left, h_jac_neg1_p, h_jac_n_p, mul_one]
  have h_leg_neg_n_p : legendreSym p (-n) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, h_jac_neg_n_p]
  have hn_ne_zero_p : ((-n : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hdvd : p ∣ n := Int.natCast_dvd_natCast.mp (dvd_neg.mp h0)
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le_of_gt hp_gt)
  have h_sq_neg_n : IsSquare ((-n : ℤ) : ZMod p) :=
    (legendreSym.eq_one_iff p hn_ne_zero_p).mp h_leg_neg_n_p
  rcases h_sq_neg_n with ⟨w, hw⟩
  have hn_ne0_zmod : (n : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd (by omega) h0) (not_le_of_gt hp_gt)
  let b_zmod : ZMod p := w * (n : ZMod p)⁻¹
  have hb_zmod : b_zmod ^ 2 * (n : ZMod p) = -1 := by
    dsimp only [b_zmod]
    have hinv : (n : ZMod p)⁻¹ * (n : ZMod p) = 1 := inv_mul_cancel₀ hn_ne0_zmod
    calc (w * (n : ZMod p)⁻¹) ^ 2 * (n : ZMod p)
        = w ^ 2 * (n : ZMod p)⁻¹ * ((n : ZMod p)⁻¹ * (n : ZMod p)) := by ring
      _ = w ^ 2 * (n : ZMod p)⁻¹ := by rw [hinv, mul_one]
      _ = ((-n : ℤ) : ZMod p) * (n : ZMod p)⁻¹ := by rw [sq, ← hw]
      _ = -((n : ZMod p) * (n : ZMod p)⁻¹) := by push_cast; ring
      _ = -1 := by rw [mul_inv_cancel₀ hn_ne0_zmod]
  let b₀ : ℕ := b_zmod.val
  have hb₀_lt : b₀ < p := ZMod.val_lt b_zmod
  let b : ℕ := if b₀ % 2 = 1 then b₀ else p - b₀
  have hb_odd : b % 2 = 1 := by
    dsimp only [b]
    split_ifs with h
    · exact h
    · omega
  have hb_zmod2 : (b : ZMod p) ^ 2 * (n : ZMod p) = -1 := by
    dsimp only [b]
    split_ifs
    · simpa [b₀] using hb_zmod
    · have hcast : ((p - b₀ : ℕ) : ZMod p) = -(b_zmod) := by
        rw [Nat.cast_sub (le_of_lt hb₀_lt), ZMod.natCast_self, zero_sub]
        simp [b₀]
      rw [hcast, neg_sq]
      exact hb_zmod
  have hp_dvd_b : p ∣ b ^ 2 * n + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hb_zmod2]
    ring
  have h2_dvd_b : 2 ∣ b ^ 2 * n + 1 := by
    have h1 : (b ^ 2 * n + 1) % 2 = ((b % 2) ^ 2 * (n % 2) + 1) % 2 := by
      simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    rw [hb_odd, show n % 2 = 1 by omega] at h1
    omega
  have h2p_dvd : 2 * p ∣ b ^ 2 * n + 1 :=
    (Nat.coprime_two_left.mpr hp_odd).mul_dvd_of_dvd_of_dvd h2_dvd_b hp_dvd_b
  let a : ℕ := (b ^ 2 * n + 1) / (2 * p)
  have ha_mul : 2 * p * a = b ^ 2 * n + 1 := Nat.mul_div_cancel' h2p_dvd
  have ha_pos : 0 < a := by nlinarith
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![(a : ℤ), (b : ℤ), 0; (b : ℤ), (c : ℤ), 1; 0, 1, (n : ℤ)]
  have hA_det : A.det = 1 := by
    have ha0 : A 0 0 = (a : ℤ) := rfl
    have h01 : A 0 1 = (b : ℤ) := rfl
    have h02 : A 0 2 = 0 := rfl
    have h10 : A 1 0 = (b : ℤ) := rfl
    have h11 : A 1 1 = (c : ℤ) := rfl
    have h12 : A 1 2 = 1 := rfl
    have h20 : A 2 0 = 0 := rfl
    have h21 : A 2 1 = 1 := rfl
    have h22 : A 2 2 = (n : ℤ) := rfl
    rw [Matrix.det_fin_three, ha0, h01, h02, h10, h11, h12, h20, h21, h22]
    have hc_z : (c : ℤ) * (n : ℤ) = 2 * (p : ℤ) + 1 := by exact_mod_cast hc_mul
    have ha_z : 2 * (p : ℤ) * (a : ℤ) = (b : ℤ) ^ 2 * (n : ℤ) + 1 := by exact_mod_cast ha_mul
    nlinarith
  have hA_00 : 0 < A 0 0 := by
    change 0 < (a : ℤ)
    exact_mod_cast ha_pos
  have hA_d2 : 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    change 0 < (a : ℤ) * (c : ℤ) - (b : ℤ) * (b : ℤ)
    have hc_z : (c : ℤ) * (n : ℤ) = 2 * (p : ℤ) + 1 := by exact_mod_cast hc_mul
    have ha_z : 2 * (p : ℤ) * (a : ℤ) = (b : ℤ) ^ 2 * (n : ℤ) + 1 := by exact_mod_cast ha_mul
    have hmul : (n : ℤ) * ((a : ℤ) * (c : ℤ) - (b : ℤ) * (b : ℤ)) = (a : ℤ) + 1 := by
      nlinarith only [hc_z, ha_z]
    have ha_zpos : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha_pos
    have hn_zpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (by omega : 0 < n)
    nlinarith only [hmul, ha_zpos, hn_zpos]
  obtain ⟨M, hM_det, hM_eq⟩ := posDef_three_eq_one A rfl rfl rfl hA_00 hA_d2 hA_det
  let N := M.adjugate
  have hMN : M * N = 1 := by
    rw [Matrix.mul_adjugate, hM_det, one_smul]
  have hA_N : Nᵀ * N = A := by
    calc Nᵀ * N = Nᵀ * (1 : Matrix (Fin 3) (Fin 3) ℤ) * N := by simp
      _ = Nᵀ * (Mᵀ * A * M) * N := by rw [hM_eq]
      _ = (M * N)ᵀ * A * (M * N) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = A := by rw [hMN]; simp
  have h22 : (n : ℤ) = (N 0 2) ^ 2 + (N 1 2) ^ 2 + (N 2 2) ^ 2 := by
    have h := congrFun (congrFun hA_N 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    have hA22 : A 2 2 = (n : ℤ) := rfl
    rw [hA22] at h
    linarith [sq (N 0 2), sq (N 1 2), sq (N 2 2)]
  refine ⟨(N 0 2).natAbs, (N 1 2).natAbs, (N 2 2).natAbs, ?_⟩
  zify
  rw [sq_abs, sq_abs, sq_abs]
  linarith

end ThreeSquaresModEight

section CauchyLemma

/-- **Cauchy's Lemma**: For odd natural numbers `a, b` satisfying `b^2 < 4a` and
`3a < b^2 + 2b + 4`, there exist `k₁, k₂, k₃, k₄ : ℕ` with `k₁ + k₂ + k₃ + k₄ = b`
and `k₁^2 + k₂^2 + k₃^2 + k₄^2 = a`. -/
theorem cauchy_lemma {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (h1 : b ^ 2 < 4 * a) (h2 : 3 * a < b ^ 2 + 2 * b + 4) :
    ∃ k₁ k₂ k₃ k₄ : ℕ, k₁ + k₂ + k₃ + k₄ = b ∧ k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 + k₄ ^ 2 = a := by
  have hmod8 : (4 * a - b ^ 2) % 8 = 3 := by
    have hb2 : b ^ 2 % 8 = 1 := by
      rcases Nat.odd_iff.mpr hb with ⟨t, rfl⟩
      have h1 : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
      rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · have h2 : (2 * (s + s) + 1) ^ 2 = 8 * (s * (2 * s + 1)) + 1 := by ring
        rw [h2]; omega
      · have h2 : (2 * (2 * s + 1) + 1) ^ 2 = 8 * ((2 * s + 1) * (s + 1)) + 1 := by ring
        rw [h2]; omega
    omega
  obtain ⟨u₁, u₂, u₃, hu⟩ := sum_three_squares_mod_eight (4 * a - b ^ 2) hmod8
  have hu_odd : u₁ % 2 = 1 ∧ u₂ % 2 = 1 ∧ u₃ % 2 = 1 := by
    have hsq_mod4 : ∀ u : ℕ, (u ^ 2) % 4 = if u % 2 = 0 then 0 else 1 := by
      intro u
      rcases Nat.even_or_odd u with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have h2 : (t + t) ^ 2 = 4 * (t * t) := by ring
        rw [h2]; simp; omega
      · have h2 : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
        rw [h2]; simp
    have h4 : (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) % 4 = 3 := by rw [hu]; omega
    have h1' := hsq_mod4 u₁
    have h2' := hsq_mod4 u₂
    have h3' := hsq_mod4 u₃
    rw [Nat.add_mod, Nat.add_mod (u₁ ^ 2) (u₂ ^ 2)] at h4
    split_ifs at h1' h2' h3' <;> omega
  let sgn (u : ℕ) : ℤ := if (u : ℤ) % 4 = (b : ℤ) % 4 then (u : ℤ) else -(u : ℤ)
  have hsgn_mod : ∀ u : ℕ, u % 2 = 1 → sgn u % 4 = (b : ℤ) % 4 := by
    intro u hu
    dsimp only [sgn]
    split_ifs with h
    · exact h
    · omega
  have hsgn_sq : ∀ u : ℕ, (sgn u) ^ 2 = (u : ℤ) ^ 2 := by
    intro u; dsimp only [sgn]; split_ifs <;> ring
  let v₁ := sgn u₁
  let v₂ := sgn u₂
  let v₃ := sgn u₃
  have hv1 : v₁ % 4 = (b : ℤ) % 4 := hsgn_mod u₁ hu_odd.1
  have hv2 : v₂ % 4 = (b : ℤ) % 4 := hsgn_mod u₂ hu_odd.2.1
  have hv3 : v₃ % 4 = (b : ℤ) % 4 := hsgn_mod u₃ hu_odd.2.2
  have hv_sum : v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = 4 * (a : ℤ) - (b : ℤ) ^ 2 := by
    rw [hsgn_sq, hsgn_sq, hsgn_sq]
    have hle : b ^ 2 ≤ 4 * a := le_of_lt h1
    zify [hle] at hu
    exact hu
  -- Bound `|v₁| + |v₂| + |v₃| < b + 4` via Cauchy-Schwarz.
  have hcs : ((u₁ : ℤ) + (u₂ : ℤ) + (u₃ : ℤ)) ^ 2 ≤ 3 * ((u₁ : ℤ) ^ 2 + (u₂ : ℤ) ^ 2 + (u₃ : ℤ) ^ 2) := by
    have hdiff : 3 * ((u₁ : ℤ) ^ 2 + (u₂ : ℤ) ^ 2 + (u₃ : ℤ) ^ 2) - ((u₁ : ℤ) + (u₂ : ℤ) + (u₃ : ℤ)) ^ 2 =
        ((u₁ : ℤ) - u₂) ^ 2 + ((u₂ : ℤ) - u₃) ^ 2 + ((u₃ : ℤ) - u₁) ^ 2 := by ring
    nlinarith [sq_nonneg ((u₁ : ℤ) - u₂), sq_nonneg ((u₂ : ℤ) - u₃), sq_nonneg ((u₃ : ℤ) - u₁)]
  have hlt_sq : ((u₁ : ℤ) + (u₂ : ℤ) + (u₃ : ℤ)) ^ 2 < ((b : ℤ) + 4) ^ 2 := by
    have h2z : 3 * (a : ℤ) < (b : ℤ) ^ 2 + 2 * (b : ℤ) + 4 := by exact_mod_cast h2
    have hle : b ^ 2 ≤ 4 * a := le_of_lt h1
    zify [hle] at hu
    nlinarith
  have hu_bound : (u₁ : ℤ) + (u₂ : ℤ) + (u₃ : ℤ) < (b : ℤ) + 4 := by
    nlinarith
  have hv_abs_bound : |v₁| + |v₂| + |v₃| < (b : ℤ) + 4 := by
    have h1 : |v₁| = (u₁ : ℤ) := by dsimp only [v₁, sgn]; split_ifs <;> simp
    have h2 : |v₂| = (u₂ : ℤ) := by dsimp only [v₂, sgn]; split_ifs <;> simp
    have h3 : |v₃| = (u₃ : ℤ) := by dsimp only [v₃, sgn]; split_ifs <;> simp
    omega
  have h4_1 : (4 : ℤ) ∣ (b : ℤ) + v₁ + v₂ + v₃ := by omega
  have h4_2 : (4 : ℤ) ∣ (b : ℤ) + v₁ - v₂ - v₃ := by omega
  have h4_3 : (4 : ℤ) ∣ (b : ℤ) - v₁ + v₂ - v₃ := by omega
  have h4_4 : (4 : ℤ) ∣ (b : ℤ) - v₁ - v₂ + v₃ := by omega
  have hnonneg_1 : 0 ≤ (b : ℤ) + v₁ + v₂ + v₃ := by
    have := le_abs_self (-v₁); have := le_abs_self (-v₂); have := le_abs_self (-v₃)
    simp only [abs_neg] at *; omega
  have hnonneg_2 : 0 ≤ (b : ℤ) + v₁ - v₂ - v₃ := by
    have := le_abs_self (-v₁); have := le_abs_self v₂; have := le_abs_self v₃
    simp only [abs_neg] at *; omega
  have hnonneg_3 : 0 ≤ (b : ℤ) - v₁ + v₂ - v₃ := by
    have := le_abs_self v₁; have := le_abs_self (-v₂); have := le_abs_self v₃
    simp only [abs_neg] at *; omega
  have hnonneg_4 : 0 ≤ (b : ℤ) - v₁ - v₂ + v₃ := by
    have := le_abs_self v₁; have := le_abs_self v₂; have := le_abs_self (-v₃)
    simp only [abs_neg] at *; omega
  rcases h4_1 with ⟨z₁, hz₁⟩
  rcases h4_2 with ⟨z₂, hz₂⟩
  rcases h4_3 with ⟨z₃, hz₃⟩
  rcases h4_4 with ⟨z₄, hz₄⟩
  refine ⟨z₁.toNat, z₂.toNat, z₃.toNat, z₄.toNat, ?_, ?_⟩
  · zify
    rw [Int.toNat_of_nonneg (by rw [hz₁] at hnonneg_1; omega),
      Int.toNat_of_nonneg (by rw [hz₂] at hnonneg_2; omega),
      Int.toNat_of_nonneg (by rw [hz₃] at hnonneg_3; omega),
      Int.toNat_of_nonneg (by rw [hz₄] at hnonneg_4; omega)]
    omega
  · zify
    rw [Int.toNat_of_nonneg (by rw [hz₁] at hnonneg_1; omega),
      Int.toNat_of_nonneg (by rw [hz₂] at hnonneg_2; omega),
      Int.toNat_of_nonneg (by rw [hz₃] at hnonneg_3; omega),
      Int.toNat_of_nonneg (by rw [hz₄] at hnonneg_4; omega)]
    have h16 : (16 : ℤ) * (z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 + z₄ ^ 2) = 16 * (a : ℤ) := by
      have h_id : (16 : ℤ) * (z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 + z₄ ^ 2) =
          (4 * z₁) ^ 2 + (4 * z₂) ^ 2 + (4 * z₃) ^ 2 + (4 * z₄) ^ 2 := by ring
      rw [h_id, ← hz₁, ← hz₂, ← hz₃, ← hz₄]
      linarith [hv_sum, show ((b : ℤ) + v₁ + v₂ + v₃) ^ 2 + ((b : ℤ) + v₁ - v₂ - v₃) ^ 2 +
        ((b : ℤ) - v₁ + v₂ - v₃) ^ 2 + ((b : ℤ) - v₁ - v₂ + v₃) ^ 2 =
        4 * (b : ℤ) ^ 2 + 4 * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) by ring]
    linarith

end CauchyLemma

section FermatPolygonalTheorem

/-- Gauss's Eureka theorem (`s = 3`): every natural number is a sum of at most `3`
triangular numbers. -/
theorem fermat_polygonal_three (n : ℕ) : IsSumOfPolygonal 3 3 n := by
  obtain ⟨x, y, z, h⟩ := sum_three_squares_mod_eight (8 * n + 3) (by omega)
  have hsq_mod8 : ∀ u : ℕ, (u ^ 2) % 8 = 0 ∨ (u ^ 2) % 8 = 1 ∨ (u ^ 2) % 8 = 4 := by
    intro u
    rw [Nat.pow_mod]
    have := Nat.mod_lt u (by decide : 0 < 8)
    interval_cases u % 8 <;> decide
  have hodd_of_sq : ∀ u : ℕ, (u ^ 2) % 8 = 1 → u % 2 = 1 := by
    intro u hu
    by_contra hev
    have : u % 2 = 0 := by omega
    rcases Nat.even_or_odd u with ⟨t, rfl⟩ | ⟨t, hodd⟩
    · have : ((t + t) ^ 2) % 8 = 0 ∨ ((t + t) ^ 2) % 8 = 4 := by
        rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · left; have h2 : (s + s + (s + s)) ^ 2 = 8 * (2 * s ^ 2) := by ring
          rw [h2]; omega
        · right; have h2 : (2 * s + 1 + (2 * s + 1)) ^ 2 = 8 * (2 * s ^ 2 + 2 * s) + 4 := by ring
          rw [h2]; omega
      omega
    · omega
  have hx_odd : x % 2 = 1 := by
    apply hodd_of_sq
    rcases hsq_mod8 x with hx | hx | hx <;> rcases hsq_mod8 y with hy | hy | hy <;>
      rcases hsq_mod8 z with hz | hz | hz <;> omega
  have hy_odd : y % 2 = 1 := by
    apply hodd_of_sq
    rcases hsq_mod8 x with hx | hx | hx <;> rcases hsq_mod8 y with hy | hy | hy <;>
      rcases hsq_mod8 z with hz | hz | hz <;> omega
  have hz_odd : z % 2 = 1 := by
    apply hodd_of_sq
    rcases hsq_mod8 x with hx | hx | hx <;> rcases hsq_mod8 y with hy | hy | hy <;>
      rcases hsq_mod8 z with hz | hz | hz <;> omega
  refine ⟨[(x - 1) / 2, (y - 1) / 2, (z - 1) / 2], by simp, ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, polygonal_three]
  have hx2 : 2 * ((x - 1) / 2) + 1 = x := by omega
  have hy2 : 2 * ((y - 1) / 2) + 1 = y := by omega
  have hz2 : 2 * ((z - 1) / 2) + 1 = z := by omega
  have h_sum8 : 8 * (polygonal 3 ((x - 1) / 2) + polygonal 3 ((y - 1) / 2) + polygonal 3 ((z - 1) / 2)) + 3 =
      x ^ 2 + y ^ 2 + z ^ 2 := by
    have h1 := two_mul_polygonal 3 ((x - 1) / 2) (by decide)
    have h2 := two_mul_polygonal 3 ((y - 1) / 2) (by decide)
    have h3 := two_mul_polygonal 3 ((z - 1) / 2) (by decide)
    simp only [polygonal_three] at h1 h2 h3
    have h_even_mul : ∀ t : ℕ, 2 ∣ t * (t + 1) := fun t => by
      rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact ⟨u * (u + u + 1), by ring⟩
      · exact ⟨(2 * u + 1) * (u + 1), by ring⟩
    have h1' : 8 * ((x - 1) / 2 * ((x - 1) / 2 + 1) / 2) + 1 = x ^ 2 := by
      have hx_div := Nat.mul_div_cancel' (h_even_mul ((x - 1) / 2))
      have hx_sq : x ^ 2 = 4 * ((x - 1) / 2 * ((x - 1) / 2 + 1)) + 1 := by
        conv_lhs => rw [← hx2]
        ring
      omega
    have h2' : 8 * ((y - 1) / 2 * ((y - 1) / 2 + 1) / 2) + 1 = y ^ 2 := by
      have hy_div := Nat.mul_div_cancel' (h_even_mul ((y - 1) / 2))
      have hy_sq : y ^ 2 = 4 * ((y - 1) / 2 * ((y - 1) / 2 + 1)) + 1 := by
        conv_lhs => rw [← hy2]
        ring
      omega
    have h3' : 8 * ((z - 1) / 2 * ((z - 1) / 2 + 1) / 2) + 1 = z ^ 2 := by
      have hz_div := Nat.mul_div_cancel' (h_even_mul ((z - 1) / 2))
      have hz_sq : z ^ 2 = 4 * ((z - 1) / 2 * ((z - 1) / 2 + 1)) + 1 := by
        conv_lhs => rw [← hz2]
        ring
      omega
    simp only [polygonal_three]
    omega
  simp only [polygonal_three] at h_sum8
  omega

private lemma isSumOfPolygonal_of_cauchy {s n a b r : ℕ} (hs : 5 ≤ s)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (h1 : b ^ 2 < 4 * a) (h2 : 3 * a < b ^ 2 + 2 * b + 4)
    (hr : r ≤ s - 4)
    (heq : (2 : ℤ) * (n - r) = ((s : ℤ) - 2) * a - ((s : ℤ) - 4) * b)
    (_hle : r ≤ n) :
    IsSumOfPolygonal s s n := by
  obtain ⟨k₁, k₂, k₃, k₄, hk_sum, hk_sq⟩ := cauchy_lemma ha hb h1 h2
  refine ⟨[k₁, k₂, k₃, k₄] ++ List.replicate r 1, by simp; omega, ?_⟩
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, List.map_replicate, List.sum_replicate, smul_eq_mul,
    polygonal_one, mul_one]
  have h_p1 := two_mul_polygonal_int s k₁ (by omega)
  have h_p2 := two_mul_polygonal_int s k₂ (by omega)
  have h_p3 := two_mul_polygonal_int s k₃ (by omega)
  have h_p4 := two_mul_polygonal_int s k₄ (by omega)
  zify [_hle] at *
  have h_sum_2 : (2 : ℤ) * (polygonal s k₁ + (polygonal s k₂ + (polygonal s k₃ + polygonal s k₄))) =
      ((s : ℤ) - 2) * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 + k₄ ^ 2) -
        ((s : ℤ) - 4) * (k₁ + k₂ + k₃ + k₄) := by
    linear_combination h_p1 + h_p2 + h_p3 + h_p4
  rw [hk_sq, hk_sum, ← heq] at h_sum_2
  linarith

/-- **Fermat Polygonal Number Theorem (Cauchy's Theorem)**: For every `s ≥ 3` and every
natural number `n`, `n` is a sum of at most `s` `s`-gonal numbers. -/
theorem fermat_polygonal (s n : ℕ) (hs : 3 ≤ s) : IsSumOfPolygonal s s n := by
  rcases eq_or_lt_of_le hs with rfl | hs4
  · exact fermat_polygonal_three n
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs4) with rfl | hs5
  · exact fermat_polygonal_four n
  -- Now `5 ≤ s`; let `m = s - 2 ≥ 3`.
  by_cases hn_le : n ≤ s
  · refine ⟨List.replicate n 1, by simp [hn_le], ?_⟩
    simp [polygonal_one]
  let m : ℕ := s - 2
  have hm3 : 3 ≤ m := by omega
  -- For `s < n`, cover small `n` with `b = 3, 5` and large `n` via the general interval.
  by_cases h_small1 : n ≤ 2 * m + 1
  · refine isSumOfPolygonal_of_cauchy hs5 (a := 5) (b := 3) (r := n - (m + 3))
      (by decide) (by decide) (by decide) (by decide) (by omega) ?_ (by omega)
    zify [show m + 3 ≤ n by omega, show 4 ≤ s by omega]; dsimp only [m]; omega
  by_cases h_small2 : n ≤ 2 * m + 3
  · refine isSumOfPolygonal_of_cauchy hs5 (a := 7) (b := 5) (r := n - (m + 5))
      (by decide) (by decide) (by decide) (by decide) (by omega) ?_ (by omega)
    zify [show m + 5 ≤ n by omega, show 4 ≤ s by omega]; dsimp only [m]; omega
  by_cases h_small2b : n = 2 * m + 4
  · refine ⟨[2, 2], by simp; omega, ?_⟩
    simp [polygonal]; omega
  by_cases h_small3 : n ≤ 3 * m + 3
  · refine isSumOfPolygonal_of_cauchy hs5 (a := 9) (b := 5) (r := n - (2 * m + 5))
      (by decide) (by decide) (by decide) (by decide) (by omega) ?_ (by omega)
    zify [show 2 * m + 5 ≤ n by omega, show 4 ≤ s by omega]; dsimp only [m]; omega
  by_cases h_small3b : n = 3 * m + 4
  · refine ⟨[3, 1], by simp; omega, ?_⟩
    simp [polygonal]; omega
  by_cases h_small4 : n ≤ 4 * m + 3
  · refine isSumOfPolygonal_of_cauchy hs5 (a := 11) (b := 5) (r := n - (3 * m + 5))
      (by decide) (by decide) (by decide) (by decide) (by omega) ?_ (by omega)
    zify [show 3 * m + 5 ≤ n by omega, show 4 ≤ s by omega]; dsimp only [m]; omega
  -- Now `n ≥ 4 * m + 4`.
  let aMin (b : ℕ) : ℕ := (b ^ 2 + 3) / 4
  let low (b : ℕ) : ℕ := (m * aMin b - (m - 2) * b) / 2
  have hlow7 : low 7 ≤ n := by
    have h13 : aMin 7 = 13 := by decide
    dsimp only [low]
    rw [h13]
    omega
  have h_unbdd : ∃ t : ℕ, 3 ≤ t ∧ n < low (2 * t + 1) := by
    refine ⟨n + 3, by omega, ?_⟩
    dsimp only [low, aMin]
    have h_b : 4 * (2 * (n + 3) + 1) ≤ (2 * (n + 3) + 1) ^ 2 + 3 := by nlinarith only
    have h_div : 2 * (n + 3) + 1 ≤ ((2 * (n + 3) + 1) ^ 2 + 3) / 4 := by omega
    have h_m_eq : (m - 2) + 2 = m := by omega
    have h_mul : (m - 2) * (2 * (n + 3) + 1) + 2 * n + 2 ≤ m * (((2 * (n + 3) + 1) ^ 2 + 3) / 4) := by
      nlinarith only [h_div, h_m_eq]
    omega
  let t₁ := Nat.find h_unbdd
  have ht₁_spec := Nat.find_spec h_unbdd
  have ht₁_gt3 : 3 < t₁ := by
    by_contra hle
    have ht₁_eq3 : t₁ = 3 := by omega
    have h_lt : n < low 7 := by
      change n < low (2 * 3 + 1)
      rw [← ht₁_eq3]
      exact ht₁_spec.2
    omega
  let t₀ := t₁ - 1
  have ht₀_ge3 : 3 ≤ t₀ := by omega
  have ht₀_lt : t₀ < t₁ := by omega
  have hlow_le : low (2 * t₀ + 1) ≤ n := by
    by_contra hgt
    push Not at hgt
    exact Nat.find_min h_unbdd ht₀_lt ⟨ht₀_ge3, hgt⟩
  have hlow_gt : n < low (2 * t₀ + 3) := by
    have : 2 * t₀ + 3 = 2 * t₁ + 1 := by omega
    rw [this]
    exact ht₁_spec.2
  let b := 2 * t₀ + 1
  have hb_ge7 : 7 ≤ b := by omega
  have hb_odd : b % 2 = 1 := by omega
  have haMin_odd : ∀ x : ℕ, x % 2 = 1 → ((x ^ 2 + 3) / 4) % 2 = 1 := by
    intro x hx
    rcases Nat.odd_iff.mpr hx with ⟨q, rfl⟩
    have hx2 : (2 * q + 1) ^ 2 + 3 = 4 * (q * (q + 1) + 1) := by ring
    rw [hx2, Nat.mul_div_right _ (by decide)]
    rcases Nat.even_or_odd q with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [show (u + u) * (u + u + 1) + 1 = 2 * (u * (u + u + 1)) + 1 by ring]; omega
    · rw [show (2 * u + 1) * (2 * u + 1 + 1) + 1 = 2 * ((2 * u + 1) * (u + 1)) + 1 by ring]; omega
  have haMin_lt : ∀ x : ℕ, x % 2 = 1 → x ^ 2 < 4 * ((x ^ 2 + 3) / 4) := by
    intro x hx
    rcases Nat.odd_iff.mpr hx with ⟨q, rfl⟩
    have hx2 : (2 * q + 1) ^ 2 + 3 = 4 * (q * (q + 1) + 1) := by ring
    rw [hx2, Nat.mul_div_right _ (by decide)]
    nlinarith only
  have haMin_ge_id : ∀ x : ℕ, x % 2 = 1 → x ≤ (x ^ 2 + 3) / 4 := by
    intro x hx
    rcases Nat.odd_iff.mpr hx with ⟨k, rfl⟩
    have hkk : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
    have : 4 * (2 * k + 1) ≤ (2 * k + 1) ^ 2 + 3 := by
      have h_eq : (2 * k + 1) ^ 2 + 3 = 4 * k ^ 2 + 4 * k + 4 := by ring
      omega
    omega
  have h2_div : ∀ x : ℕ, x % 2 = 1 → 2 ∣ (m * ((x ^ 2 + 3) / 4) - (m - 2) * x) := by
    intro x hx
    have h_a_odd := haMin_odd x hx
    have hle_mul : (m - 2) * x ≤ m * ((x ^ 2 + 3) / 4) := by
      have hx_le := haMin_ge_id x hx
      nlinarith only [hx_le, show m - 2 ≤ m by omega]
    zify [hle_mul, show 2 ≤ m by omega]
    rcases Nat.odd_iff.mpr hx with ⟨q, rfl⟩
    rcases Nat.odd_iff.mpr h_a_odd with ⟨p, hp⟩
    zify at hp
    refine ⟨(m : ℤ) * (p - q) + (2 * q + 1), ?_⟩
    push_cast
    rw [hp]
    ring
  have hlow_b_eq : 2 * low b = m * aMin b - (m - 2) * b :=
    Nat.mul_div_cancel' (h2_div b hb_odd)
  have hlow_b2_eq : 2 * low (b + 2) = m * aMin (b + 2) - (m - 2) * (b + 2) :=
    Nat.mul_div_cancel' (h2_div (b + 2) (by omega))
  let q := (n - low b) / m
  let r := (n - low b) % m
  have hqr : q * m + r = n - low b := Nat.div_add_mod' (n - low b) m
  have hr_lt : r < m := Nat.mod_lt _ (by omega)
  let a := aMin b + 2 * q
  have ha_odd : a % 2 = 1 := by
    have h1 := haMin_odd b hb_odd
    dsimp only [a, aMin]
    omega
  have ha_gt : b ^ 2 < 4 * a := by
    have h1 : b ^ 2 < 4 * aMin b := haMin_lt b hb_odd
    have h2 : 4 * aMin b ≤ 4 * a := by dsimp only [a]; omega
    exact lt_of_lt_of_le h1 h2
  have haMin_b2 : aMin (b + 2) = aMin b + b + 1 := by
    dsimp only [aMin]
    rcases Nat.odd_iff.mpr hb_odd with ⟨u, hu⟩
    rw [hu]
    have h1 : (2 * u + 1) ^ 2 + 3 = 4 * (u * (u + 1) + 1) := by ring
    have h2 : (2 * u + 1 + 2) ^ 2 + 3 = 4 * (u * (u + 1) + 1 + (2 * u + 1) + 1) := by ring
    rw [h1, h2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
  have h1_mul : (m - 2) * b ≤ m * aMin b := by
    have hb_le := haMin_ge_id b hb_odd
    change (m - 2) * b ≤ m * ((b ^ 2 + 3) / 4)
    nlinarith only [hb_le, show m - 2 ≤ m by omega]
  have h2_mul : (m - 2) * (b + 2) ≤ m * aMin (b + 2) := by
    have hb2_le := haMin_ge_id (b + 2) (by omega)
    change (m - 2) * (b + 2) ≤ m * (((b + 2) ^ 2 + 3) / 4)
    nlinarith only [hb2_le, show m - 2 ≤ m by omega]
  have hlow_diff : 2 * (low (b + 2) - low b) = m * (b - 1) + 4 := by
    have hle_low : 2 * low b ≤ 2 * low (b + 2) := by
      zify [h1_mul, h2_mul, show 2 ≤ m by omega] at hlow_b_eq hlow_b2_eq
      have ha_z : (aMin (b + 2) : ℤ) = (aMin b : ℤ) + b + 1 := by exact_mod_cast haMin_b2
      have hm_z : (3 : ℤ) ≤ m := by exact_mod_cast hm3
      have hb_z : (7 : ℤ) ≤ b := by exact_mod_cast hb_ge7
      zify
      nlinarith only [hlow_b_eq, hlow_b2_eq, ha_z, hm_z, hb_z]
    have hle_low' : low b ≤ low (b + 2) := by omega
    zify [hle_low', h1_mul, h2_mul, show 2 ≤ m by omega, show 1 ≤ b by omega] at hlow_b_eq hlow_b2_eq ⊢
    rw [haMin_b2] at hlow_b2_eq
    push_cast at hlow_b2_eq
    linarith
  have hq_le : 2 * q ≤ b - 1 := by
    have h1 : q * m ≤ n - low b := by omega
    have h2 : n - low b < low (b + 2) - low b := by
      have hlt : low b ≤ n := hlow_le
      have hgt : n < low (b + 2) := hlow_gt
      omega
    rcases Nat.odd_iff.mpr hb_odd with ⟨u, hu⟩
    have hb_sub : b - 1 = 2 * u := by omega
    rw [hb_sub] at hlow_diff
    have h3 : 2 * (q * m) < 2 * (u * m + 2) := by linarith
    have h4 : q * m < u * m + 2 := by omega
    have h5 : q ≤ u := by nlinarith only [h4, hm3]
    omega
  have ha_lt : 3 * a < b ^ 2 + 2 * b + 4 := by
    have h_aMin_le : 4 * aMin b = b ^ 2 + 3 := by
      rcases Nat.odd_iff.mpr hb_odd with ⟨u, hu⟩
      rw [hu]
      dsimp only [aMin]
      have h1 : (2 * u + 1) ^ 2 + 3 = 4 * (u * (u + 1) + 1) := by ring
      rw [h1, Nat.mul_div_right _ (by decide)]
    have ha_eq : (a : ℤ) = (aMin b : ℤ) + 2 * (q : ℤ) := rfl
    have h_aMin_z : 4 * (aMin b : ℤ) = (b : ℤ) ^ 2 + 3 := by exact_mod_cast h_aMin_le
    have hq_z : 2 * (q : ℤ) ≤ (b : ℤ) - 1 := by
      zify [show 1 ≤ b by omega] at hq_le
      exact hq_le
    have hb_z : (7 : ℤ) ≤ b := by exact_mod_cast hb_ge7
    zify
    nlinarith only [ha_eq, h_aMin_z, hq_z, hb_z]
  have h_base : (2 : ℤ) * (n - r) = (m : ℤ) * a - ((m : ℤ) - 2) * b := by
    have ha_eq : (a : ℤ) = (aMin b : ℤ) + 2 * (q : ℤ) := rfl
    have hlow_le' : low b ≤ n := hlow_le
    zify [h1_mul, hlow_le', show 2 ≤ m by omega, show r ≤ n by omega] at hlow_b_eq hqr ⊢
    rw [ha_eq]
    linear_combination hlow_b_eq - 2 * hqr
  have hm_z : (m : ℤ) = (s : ℤ) - 2 := by omega
  by_cases hr_le : r ≤ m - 2
  · refine isSumOfPolygonal_of_cauchy hs5 ha_odd hb_odd ha_gt ha_lt (by omega) ?_ (by omega)
    rw [hm_z] at h_base
    linarith
  · have hr_eq : r = m - 1 := by omega
    by_cases h_up : (b + 2) ^ 2 < 4 * (a + 2)
    · refine isSumOfPolygonal_of_cauchy hs5 (a := a + 2) (b := b + 2) (r := m - 3)
        (by omega) (by omega) h_up (by nlinarith only [ha_lt, hb_ge7]) (by omega) ?_ (by omega)
      zify [show m - 3 ≤ n by omega, show 3 ≤ m by omega, show 1 ≤ m by omega] at hr_eq ⊢
      rw [hm_z] at h_base
      linarith
    · by_cases h_down : 3 * a < (b - 2) ^ 2 + 2 * (b - 2) + 4
      · refine isSumOfPolygonal_of_cauchy hs5 (a := a) (b := b - 2) (r := 1)
          ha_odd (by omega) (by zify [show 2 ≤ b by omega]; nlinarith only [show (b : ℤ) ^ 2 < 4 * a by exact_mod_cast ha_gt, show (7 : ℤ) ≤ b by exact_mod_cast hb_ge7]) h_down (by omega) ?_ (by omega)
        zify [show 1 ≤ n by omega, show 2 ≤ b by omega, show 1 ≤ m by omega] at hr_eq ⊢
        rw [hm_z] at h_base
        linarith
      · have h_up' : 4 * (a + 2) ≤ (b + 2) ^ 2 := not_lt.mp h_up
        have h_down' : (b - 2) ^ 2 + 2 * (b - 2) + 4 ≤ 3 * a := not_lt.mp h_down
        have hb_le18 : b ≤ 18 := by
          zify [show 2 ≤ b by omega] at h_up' h_down' hb_ge7
          nlinarith only [h_up', h_down', hb_ge7]
        have hn_eq : n = ((a - b) / 2 + 1) * m + (b - 1) := by
          have hba : b ≤ a := by
            zify
            nlinarith only [show (b : ℤ) ^ 2 < 4 * a by exact_mod_cast ha_gt,
              show (7 : ℤ) ≤ b by exact_mod_cast hb_ge7]
          have h2ab : 2 * ((a - b) / 2) = a - b := by omega
          have h2ab' : (2 : ℤ) * (((a - b) / 2 : ℕ) : ℤ) = (a : ℤ) - b := by
            have h_cast := congrArg (Nat.cast (R := ℤ)) h2ab
            simpa [Nat.cast_sub hba] using h_cast
          have hr_eq' : (r : ℤ) = (m : ℤ) - 1 := by
            zify [show 1 ≤ m by omega] at hr_eq
            exact hr_eq
          have h2n_z : (2 : ℤ) * n = 2 * (((((a - b) / 2 : ℕ) : ℤ) + 1) * m + ((b : ℤ) - 1)) := by
            have h_rhs : (2 : ℤ) * (((((a - b) / 2 : ℕ) : ℤ) + 1) * m + ((b : ℤ) - 1)) =
                ((2 : ℤ) * (((a - b) / 2 : ℕ) : ℤ) + 2) * m + 2 * ((b : ℤ) - 1) := by ring
            rw [h_rhs, h2ab']
            have hr_le_n : (r : ℤ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
            linear_combination h_base + 2 * hr_eq'
          have h2n_nat : 2 * n = 2 * (((a - b) / 2 + 1) * m + (b - 1)) := by
            zify [show 1 ≤ b by omega]
            exact h2n_z
          omega
        clear_value b
        clear_value a
        have hb_cases : b = 7 ∨ b = 9 ∨ b = 11 ∨ b = 13 ∨ b = 15 ∨ b = 17 := by omega
        rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl
        · have ha_cases : a = 13 ∨ a = 15 ∨ a = 17 := by omega
          rcases ha_cases with rfl | rfl | rfl
          · refine ⟨[3, 2, 1], by simp; omega, ?_⟩
            simp [polygonal]; omega
          · refine ⟨[2, 2, 2, 2] ++ List.replicate (m - 2) 1, by simp; omega, ?_⟩
            simp [polygonal]; omega
          · refine ⟨[4, 1, 1], by simp; omega, ?_⟩
            simp [polygonal]; omega
        · have ha_cases : a = 23 ∨ a = 25 ∨ a = 27 := by omega
          rcases ha_cases with rfl | rfl | rfl
          · refine ⟨[4, 2, 2], by simp; omega, ?_⟩
            simp [polygonal]; omega
          · refine ⟨[4, 3, 1], by simp; omega, ?_⟩
            simp [polygonal]; omega
          · refine ⟨[5, 1, 1, 1], by simp; omega, ?_⟩
            simp [polygonal]; omega
        · have ha_cases : a = 35 ∨ a = 37 ∨ a = 39 := by omega
          rcases ha_cases with rfl | rfl | rfl
          · refine ⟨[5, 3, 1, 1], by simp; omega, ?_⟩
            simp [polygonal]; omega
          · refine ⟨[5, 3, 2], by simp; omega, ?_⟩
            simp [polygonal]; omega
          · refine ⟨[6, 1, 1, 1, 1], by simp; omega, ?_⟩
            simp [polygonal]; omega
        · have ha_cases : a = 49 ∨ a = 51 ∨ a = 53 := by omega
          rcases ha_cases with rfl | rfl | rfl
          · refine ⟨[6, 3, 2, 1], by simp; omega, ?_⟩
            simp [polygonal]; omega
          · refine ⟨[5, 5, 1, 1], by simp; omega, ?_⟩
            simp [polygonal]; omega
          · refine ⟨[6, 4, 1, 1], by simp; omega, ?_⟩
            simp [polygonal]; omega
        · have ha_cases : a = 67 ∨ a = 69 := by omega
          rcases ha_cases with rfl | rfl
          · refine ⟨[6, 4, 4], by simp; omega, ?_⟩
            simp [polygonal]; omega
          · refine ⟨[7, 4, 2, 1], by simp; omega, ?_⟩
            simp [polygonal]; omega
        · have ha_eq : a = 87 := by omega
          rw [ha_eq] at hn_eq
          refine ⟨[8, 4, 2, 2], by simp; omega, ?_⟩
          simp [polygonal]; omega

end FermatPolygonalTheorem

end FermatPolygonal
