module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Butterfly theorem

This file proves the **Butterfly theorem** (`Q377047` in the Xerj Math observatory) in the
Euclidean plane (`ℂ` and `EuclideanSpace ℝ (Fin 2)`):

Let `P, Q, A, B, C, D` lie on a circle centered at `O` of radius `R`, let `M = midpoint ℝ P Q`
be the midpoint of chord `PQ`, and suppose chords `AB` and `CD` pass through `M` (with `A, C` not
on line `PQ` and `A ≠ D`). If `X` is the intersection of lines `AD` and `PQ`, and `Y` is the
intersection of lines `BC` and `PQ`, then `M = midpoint ℝ X Y` (and hence `dist M X = dist M Y`).

* `ButterflyTheorem.butterfly_complex`: the Butterfly theorem in `ℂ`.
* `ButterflyTheorem.butterfly_euclidean`: the Butterfly theorem in `EuclideanSpace ℝ (Fin 2)`.
-/

namespace ButterflyTheorem

section Private

private lemma collinear_triple_complex_det {a b c : ℂ}
    (h : Collinear ℝ ({a, b, c} : Set ℂ)) :
    (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re) = 0 := by
  rw [collinear_iff_of_mem (show a ∈ ({a, b, c} : Set ℂ) by simp)] at h
  rcases h with ⟨v, hv⟩
  obtain ⟨r₁, hr₁⟩ := hv b (by simp)
  obtain ⟨r₂, hr₂⟩ := hv c (by simp)
  have hb_re : b.re = r₁ * v.re + a.re := by simpa using congrArg Complex.re hr₁
  have hb_im : b.im = r₁ * v.im + a.im := by simpa using congrArg Complex.im hr₁
  have hc_re : c.re = r₂ * v.re + a.re := by simpa using congrArg Complex.re hr₂
  have hc_im : c.im = r₂ * v.im + a.im := by simpa using congrArg Complex.im hr₂
  rw [hb_re, hb_im, hc_re, hc_im]
  ring

private lemma collinear_complex_map_mul_add {s : Set ℂ} (u c : ℂ)
    (h : Collinear ℝ s) : Collinear ℝ ((fun z => u * z + c) '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp [collinear_empty]
  · rw [collinear_iff_of_mem hp₀] at h
    rcases h with ⟨v, hv⟩
    rw [collinear_iff_of_mem (Set.mem_image_of_mem _ hp₀)]
    refine ⟨u * v, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨r, hr⟩ := hv p hp
    refine ⟨r, ?_⟩
    have hr' : p = (r : ℂ) * v + p₀ := by simpa using hr
    change u * p + c = (r : ℂ) * (u * v) + (u * p₀ + c)
    rw [hr']
    ring

private lemma not_collinear_complex_map_mul_add {s : Set ℂ} {u : ℂ} (hu : u ≠ 0) (c : ℂ)
    (h : ¬ Collinear ℝ s) : ¬ Collinear ℝ ((fun z => u * z + c) '' s) := by
  intro hcol
  apply h
  have hinv := collinear_complex_map_mul_add u⁻¹ (-u⁻¹ * c) hcol
  have himg : (fun z => u⁻¹ * z + -u⁻¹ * c) '' ((fun z => u * z + c) '' s) = s := by
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have heq : u⁻¹ * (u * w + c) + -u⁻¹ * c = w := by
        field_simp [hu]; ring
      rwa [heq]
    · intro hz
      refine ⟨u * z + c, ⟨z, hz, rfl⟩, ?_⟩
      field_simp [hu]; ring
  rwa [himg] at hinv

private lemma butterfly_normalized {O A B C D X Y : ℂ} {p R : ℝ}
    (hp : 0 < p)
    (hP : dist (-(p : ℂ)) O = R) (hQ : dist (p : ℂ) O = R)
    (hA : dist A O = R) (hB : dist B O = R)
    (hC : dist C O = R) (hD : dist D O = R)
    (hAB : A ≠ B) (hCD : C ≠ D) (hAD : A ≠ D)
    (hAy : A.im ≠ 0) (hCy : C.im ≠ 0)
    (hMAB : Collinear ℝ ({A, B, (0 : ℂ)} : Set ℂ))
    (hMCD : Collinear ℝ ({C, D, (0 : ℂ)} : Set ℂ))
    (hXy : X.im = 0) (hYy : Y.im = 0)
    (hXAD : Collinear ℝ ({A, D, X} : Set ℂ))
    (hYBC : Collinear ℝ ({B, C, Y} : Set ℂ)) :
    X + Y = 0 := by
  have hsq : ∀ z : ℂ, dist z O = R → (z.re - O.re) ^ 2 + (z.im - O.im) ^ 2 = R ^ 2 := by
    intro z hz
    have h1 := congrArg (· ^ 2) hz
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply] at h1
    simpa [Complex.sub_re, Complex.sub_im, sq] using h1
  have hPsq := hsq (-(p : ℂ)) hP
  have hQsq := hsq (p : ℂ) hQ
  simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im] at hPsq hQsq
  have hOre : O.re = 0 := by
    have : 4 * p * O.re = 0 := by linear_combination hPsq - hQsq
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  set d : ℝ := O.im
  set c : ℝ := p ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos hp
  have hcircle : ∀ z : ℂ, dist z O = R → z.re ^ 2 + z.im ^ 2 - 2 * d * z.im = c := by
    intro z hz
    have hzsq := hsq z hz
    rw [hOre] at hzsq hQsq
    dsimp [d, c]
    linear_combination hzsq - hQsq
  have hAc := hcircle A hA
  have hBc := hcircle B hB
  have hCc := hcircle C hC
  have hDc := hcircle D hD
  have hdetAB : A.re * B.im - A.im * B.re = 0 := by
    have h := collinear_triple_complex_det hMAB
    simp only [Complex.zero_re, Complex.zero_im] at h
    linear_combination h
  have hdetCD : C.re * D.im - C.im * D.re = 0 := by
    have h := collinear_triple_complex_det hMCD
    simp only [Complex.zero_re, Complex.zero_im] at h
    linear_combination h
  set k₁ : ℝ := A.re / A.im
  set k₂ : ℝ := C.re / C.im
  have hAx : A.re = k₁ * A.im := (div_mul_cancel₀ A.re hAy).symm
  have hBx : B.re = k₁ * B.im := by
    dsimp [k₁]
    field_simp [hAy]
    linarith
  have hCx : C.re = k₂ * C.im := (div_mul_cancel₀ C.re hCy).symm
  have hDx : D.re = k₂ * D.im := by
    dsimp [k₂]
    field_simp [hCy]
    linarith
  have hBy : B.im ≠ 0 := by
    intro h0
    have hBx0 : B.re = 0 := by rw [hBx, h0, mul_zero]
    rw [hBx0, h0] at hBc
    linarith
  have hDy : D.im ≠ 0 := by
    intro h0
    have hDx0 : D.re = 0 := by rw [hDx, h0, mul_zero]
    rw [hDx0, h0] at hDc
    linarith
  have hAy_ne_By : A.im ≠ B.im := by
    intro heq
    apply hAB
    apply Complex.ext
    · rw [hAx, hBx, heq]
    · exact heq
  have hCy_ne_Dy : C.im ≠ D.im := by
    intro heq
    apply hCD
    apply Complex.ext
    · rw [hCx, hDx, heq]
    · exact heq
  have hquadA : (k₁ ^ 2 + 1) * A.im ^ 2 - 2 * d * A.im = c := by
    rw [hAx] at hAc; linear_combination hAc
  have hquadB : (k₁ ^ 2 + 1) * B.im ^ 2 - 2 * d * B.im = c := by
    rw [hBx] at hBc; linear_combination hBc
  have hquadC : (k₂ ^ 2 + 1) * C.im ^ 2 - 2 * d * C.im = c := by
    rw [hCx] at hCc; linear_combination hCc
  have hquadD : (k₂ ^ 2 + 1) * D.im ^ 2 - 2 * d * D.im = c := by
    rw [hDx] at hDc; linear_combination hDc
  have hvieta_sum1 : (k₁ ^ 2 + 1) * (A.im + B.im) = 2 * d := by
    have hdiff : ((k₁ ^ 2 + 1) * (A.im + B.im) - 2 * d) * (A.im - B.im) = 0 := by
      linear_combination hquadA - hquadB
    have h0 := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hAy_ne_By)
    linarith
  have hvieta_prod1 : (k₁ ^ 2 + 1) * (A.im * B.im) = -c := by
    linear_combination A.im * hvieta_sum1 - hquadA
  have hvieta_sum2 : (k₂ ^ 2 + 1) * (C.im + D.im) = 2 * d := by
    have hdiff : ((k₂ ^ 2 + 1) * (C.im + D.im) - 2 * d) * (C.im - D.im) = 0 := by
      linear_combination hquadC - hquadD
    have h0 := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hCy_ne_Dy)
    linarith
  have hvieta_prod2 : (k₂ ^ 2 + 1) * (C.im * D.im) = -c := by
    linear_combination C.im * hvieta_sum2 - hquadC
  have hinv_sum1 : A.im⁻¹ + B.im⁻¹ = -(2 * d) / c := by
    have hk1 : k₁ ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hAy, hBy, ne_of_gt hc_pos]
    have h1 : c * ((k₁ ^ 2 + 1) * (A.im + B.im)) = c * (2 * d) := congrArg (c * ·) hvieta_sum1
    have h2 : (2 * d) * ((k₁ ^ 2 + 1) * (A.im * B.im)) = (2 * d) * (-c) :=
      congrArg ((2 * d) * ·) hvieta_prod1
    have h3 : (k₁ ^ 2 + 1) * ((B.im + A.im) * c + 2 * d * (A.im * B.im)) = 0 := by
      linear_combination h1 + h2
    have h4 := (mul_eq_zero.mp h3).resolve_left hk1
    linarith
  have hinv_sum2 : C.im⁻¹ + D.im⁻¹ = -(2 * d) / c := by
    have hk2 : k₂ ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hCy, hDy, ne_of_gt hc_pos]
    have h1 : c * ((k₂ ^ 2 + 1) * (C.im + D.im)) = c * (2 * d) := congrArg (c * ·) hvieta_sum2
    have h2 : (2 * d) * ((k₂ ^ 2 + 1) * (C.im * D.im)) = (2 * d) * (-c) :=
      congrArg ((2 * d) * ·) hvieta_prod2
    have h3 : (k₂ ^ 2 + 1) * ((D.im + C.im) * c + 2 * d * (C.im * D.im)) = 0 := by
      linear_combination h1 + h2
    have h4 := (mul_eq_zero.mp h3).resolve_left hk2
    linarith
  have hXeq : X.re * (D.im - A.im) = (k₁ - k₂) * (A.im * D.im) := by
    have h := collinear_triple_complex_det hXAD
    rw [hAx, hDx, hXy] at h
    linear_combination -h
  have hYeq : Y.re * (C.im - B.im) = (k₁ - k₂) * (B.im * C.im) := by
    have h := collinear_triple_complex_det hYBC
    rw [hBx, hCx, hYy] at h
    linear_combination -h
  have hXinv : X.re * (A.im⁻¹ - D.im⁻¹) = k₁ - k₂ := by
    field_simp [hAy, hDy]
    linarith
  have hYinv : Y.re * (B.im⁻¹ - C.im⁻¹) = k₁ - k₂ := by
    field_simp [hBy, hCy]
    linarith
  have hneg_diff : B.im⁻¹ - C.im⁻¹ = -(A.im⁻¹ - D.im⁻¹) := by linarith
  have hAy_ne_Dy : A.im ≠ D.im := by
    intro heq
    have hk_eq : k₁ = k₂ := by
      rw [heq, sub_self, mul_zero] at hXeq
      have hprod_ne : D.im * D.im ≠ 0 := mul_ne_zero hDy hDy
      have := (mul_eq_zero.mp hXeq.symm).resolve_right hprod_ne
      linarith
    apply hAD
    apply Complex.ext
    · rw [hAx, hDx, hk_eq, heq]
    · exact heq
  have hdiff_ne : A.im⁻¹ - D.im⁻¹ ≠ 0 := by
    intro h0
    apply hAy_ne_Dy
    have : A.im⁻¹ = D.im⁻¹ := by linarith
    exact inv_inj.mp this
  have hXY_re : X.re + Y.re = 0 := by
    have hmul : (X.re + Y.re) * (A.im⁻¹ - D.im⁻¹) = 0 := by
      rw [hneg_diff] at hYinv
      linear_combination hXinv - hYinv
    exact (mul_eq_zero.mp hmul).resolve_right hdiff_ne
  apply Complex.ext
  · simpa using hXY_re
  · simp [hXy, hYy]

end Private

public section

/-- **Butterfly theorem** (in the complex plane `ℂ`): given points `P, Q, A, B, C, D` on a circle
centered at `O` of radius `R`, with `M = midpoint ℝ P Q` lying on chords `AB` and `CD`
(`A, C` not on line `PQ`, `A ≠ D`), if `X` lies on lines `PQ` and `AD` and `Y` lies on lines
`PQ` and `BC`, then `M = midpoint ℝ X Y` and `dist M X = dist M Y`. -/
theorem butterfly_complex {O P Q A B C D M X Y : ℂ} {R : ℝ}
    (hP : dist P O = R) (hQ : dist Q O = R)
    (hA : dist A O = R) (hB : dist B O = R)
    (hC : dist C O = R) (hD : dist D O = R)
    (hM : M = midpoint ℝ P Q)
    (hPQ : P ≠ Q) (hAB : A ≠ B) (hCD : C ≠ D) (hAD : A ≠ D)
    (hA_not : ¬ Collinear ℝ ({P, Q, A} : Set ℂ))
    (hC_not : ¬ Collinear ℝ ({P, Q, C} : Set ℂ))
    (hMAB : Collinear ℝ ({A, B, M} : Set ℂ))
    (hMCD : Collinear ℝ ({C, D, M} : Set ℂ))
    (hXPQ : Collinear ℝ ({P, Q, X} : Set ℂ))
    (hXAD : Collinear ℝ ({A, D, X} : Set ℂ))
    (hYPQ : Collinear ℝ ({P, Q, Y} : Set ℂ))
    (hYBC : Collinear ℝ ({B, C, Y} : Set ℂ)) :
    M = midpoint ℝ X Y ∧ dist M X = dist M Y := by
  have hQP_ne : Q - P ≠ 0 := sub_ne_zero.mpr hPQ.symm
  have hQP_pos : 0 < ‖Q - P‖ := norm_pos_iff.mpr hQP_ne
  let u : ℂ := starRingEnd ℂ (Q - P) / (‖Q - P‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hQP_pos),
      div_self (ne_of_gt hQP_pos)]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
  let T : ℂ → ℂ := fun z => u * (z - M)
  have hT_form : T = fun z => u * z + -(u * M) := by ext z; dsimp [T]; ring
  have hT_dist : ∀ z w : ℂ, dist (T z) (T w) = dist z w := by
    intro z w
    dsimp [T]
    rw [Complex.dist_eq, Complex.dist_eq,
      show u * (z - M) - u * (w - M) = u * (z - w) by ring, norm_mul, hu_norm, one_mul]
  have hT_inj : Function.Injective T := fun z w h => by
    have : dist z w = 0 := by rw [← hT_dist, h, dist_self]
    exact dist_eq_zero.mp this
  have hT_col : ∀ {a b c : ℂ}, Collinear ℝ ({a, b, c} : Set ℂ) →
      Collinear ℝ ({T a, T b, T c} : Set ℂ) := by
    intro a b c h
    have h1 := collinear_complex_map_mul_add u (-(u * M)) h
    rw [← hT_form] at h1
    simpa [Set.image_insert_eq, Set.image_singleton] using h1
  have hT_ncol : ∀ {a b c : ℂ}, ¬ Collinear ℝ ({a, b, c} : Set ℂ) →
      ¬ Collinear ℝ ({T a, T b, T c} : Set ℂ) := by
    intro a b c h
    have h1 := not_collinear_complex_map_mul_add hu_ne (-(u * M)) h
    rw [← hT_form] at h1
    simpa [Set.image_insert_eq, Set.image_singleton] using h1
  set p : ℝ := ‖Q - P‖ / 2
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hTM : T M = 0 := by dsimp [T]; simp
  have hQM : Q - M = (Q - P) / 2 := by
    rw [hM, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
    push_cast
    ring
  have hPM : P - M = -(Q - P) / 2 := by
    rw [hM, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
    push_cast
    ring
  have huQP : u * (Q - P) = (‖Q - P‖ : ℂ) := by
    dsimp [u]
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hne : (‖Q - P‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hQP_pos
    field_simp [hne]
    push_cast
    ring
  have hTQ : T Q = (p : ℂ) := by
    dsimp [T, p]
    rw [hQM, mul_div_assoc', huQP]
    push_cast
    ring
  have hTP : T P = -(p : ℂ) := by
    dsimp [T, p]
    rw [hPM, show u * (-(Q - P) / 2) = -(u * (Q - P)) / 2 by ring, huQP]
    push_cast
    ring
  have hTAy : (T A).im ≠ 0 := by
    intro h0
    apply hT_ncol hA_not
    rw [hTP, hTQ, collinear_iff_of_mem (show -(p : ℂ) ∈ ({-(p : ℂ), (p : ℂ), T A} : Set ℂ) by simp)]
    refine ⟨1, fun z hz => ?_⟩
    rcases hz with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · refine ⟨2 * p, ?_⟩
      apply Complex.ext <;> simp [two_mul]
    · refine ⟨(T A).re + p, ?_⟩
      apply Complex.ext
      · simp
      · simp [h0]
  have hTCy : (T C).im ≠ 0 := by
    intro h0
    apply hT_ncol hC_not
    rw [hTP, hTQ, collinear_iff_of_mem (show -(p : ℂ) ∈ ({-(p : ℂ), (p : ℂ), T C} : Set ℂ) by simp)]
    refine ⟨1, fun z hz => ?_⟩
    rcases hz with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · refine ⟨2 * p, ?_⟩
      apply Complex.ext <;> simp [two_mul]
    · refine ⟨(T C).re + p, ?_⟩
      apply Complex.ext
      · simp
      · simp [h0]
  have hTXy : (T X).im = 0 := by
    have hdet := collinear_triple_complex_det (hT_col hXPQ)
    rw [hTP, hTQ] at hdet
    simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im] at hdet
    have : 2 * p * (T X).im = 0 := by linear_combination hdet
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have hTYy : (T Y).im = 0 := by
    have hdet := collinear_triple_complex_det (hT_col hYPQ)
    rw [hTP, hTQ] at hdet
    simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im] at hdet
    have : 2 * p * (T Y).im = 0 := by linear_combination hdet
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have hTXY0 : T X + T Y = 0 :=
    butterfly_normalized (O := T O) (R := R) hp_pos
      (by rw [← hTP, hT_dist]; exact hP)
      (by rw [← hTQ, hT_dist]; exact hQ)
      (by rw [hT_dist]; exact hA)
      (by rw [hT_dist]; exact hB)
      (by rw [hT_dist]; exact hC)
      (by rw [hT_dist]; exact hD)
      (fun h => hAB (hT_inj h))
      (fun h => hCD (hT_inj h))
      (fun h => hAD (hT_inj h))
      hTAy hTCy
      (by rw [← hTM]; exact hT_col hMAB)
      (by rw [← hTM]; exact hT_col hMCD)
      hTXy hTYy
      (hT_col hXAD) (hT_col hYBC)
  have hXY_mid : M = midpoint ℝ X Y := by
    dsimp [T] at hTXY0
    have hmul : u * ((X - M) + (Y - M)) = 0 := by linear_combination hTXY0
    have hsum0 : (X - M) + (Y - M) = 0 := (mul_eq_zero.mp hmul).resolve_left hu_ne
    rw [midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
    push_cast
    linear_combination -hsum0 / 2
  refine ⟨hXY_mid, ?_⟩
  rw [hXY_mid, dist_eq_norm, dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
  push_cast
  rw [show (2 : ℂ)⁻¹ * (X + Y) - X = -((2 : ℂ)⁻¹ * (X + Y) - Y) by ring, norm_neg]

/-- **Butterfly theorem** (in `EuclideanSpace ℝ (Fin 2)`): given points `P, Q, A, B, C, D` on a
circle centered at `O` of radius `R`, with `M = midpoint ℝ P Q` lying on chords `AB` and `CD`
(`A, C` not on line `PQ`, `A ≠ D`), if `X` lies on lines `PQ` and `AD` and `Y` lies on lines
`PQ` and `BC`, then `M = midpoint ℝ X Y` and `dist M X = dist M Y`. -/
theorem butterfly_euclidean {O P Q A B C D M X Y : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hP : dist P O = R) (hQ : dist Q O = R)
    (hA : dist A O = R) (hB : dist B O = R)
    (hC : dist C O = R) (hD : dist D O = R)
    (hM : M = midpoint ℝ P Q)
    (hPQ : P ≠ Q) (hAB : A ≠ B) (hCD : C ≠ D) (hAD : A ≠ D)
    (hA_not : ¬ Collinear ℝ ({P, Q, A} : Set (EuclideanSpace ℝ (Fin 2))))
    (hC_not : ¬ Collinear ℝ ({P, Q, C} : Set (EuclideanSpace ℝ (Fin 2))))
    (hMAB : Collinear ℝ ({A, B, M} : Set (EuclideanSpace ℝ (Fin 2))))
    (hMCD : Collinear ℝ ({C, D, M} : Set (EuclideanSpace ℝ (Fin 2))))
    (hXPQ : Collinear ℝ ({P, Q, X} : Set (EuclideanSpace ℝ (Fin 2))))
    (hXAD : Collinear ℝ ({A, D, X} : Set (EuclideanSpace ℝ (Fin 2))))
    (hYPQ : Collinear ℝ ({P, Q, Y} : Set (EuclideanSpace ℝ (Fin 2))))
    (hYBC : Collinear ℝ ({B, C, Y} : Set (EuclideanSpace ℝ (Fin 2)))) :
    M = midpoint ℝ X Y ∧ dist M X = dist M Y := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun z => ⟨z 0, z 1⟩
  have hdist : ∀ z w, dist (φ z) (φ w) = dist z w := by
    intro z w
    have hsq : dist (φ z) (φ w) ^ 2 = dist z w ^ 2 := by
      rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.dist_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
      simp [φ, Real.dist_eq, sq]
    nlinarith [dist_nonneg (x := φ z) (y := φ w), dist_nonneg (x := z) (y := w)]
  have hinj : Function.Injective φ := fun z w h => by
    have : dist z w = 0 := by rw [← hdist, h, dist_self]
    exact dist_eq_zero.mp this
  have hφ_mid : ∀ z w, φ (midpoint ℝ z w) = midpoint ℝ (φ z) (φ w) := by
    intro z w
    apply Complex.ext <;> simp [φ, midpoint_eq_smul_add]
  have hφ_col : ∀ {a b c}, Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      Collinear ℝ ({φ a, φ b, φ c} : Set ℂ) := by
    intro a b c
    rw [collinear_iff_of_mem (show a ∈ ({a, b, c} : Set _) by simp),
      collinear_iff_of_mem (show φ a ∈ ({φ a, φ b, φ c} : Set ℂ) by simp)]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨φ v, fun z hz => ?_⟩
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · obtain ⟨r, hr⟩ := hv b (by simp)
        refine ⟨r, ?_⟩
        apply Complex.ext
        · have := congrFun (congrArg WithLp.ofLp hr) 0; simpa [φ] using this
        · have := congrFun (congrArg WithLp.ofLp hr) 1; simpa [φ] using this
      · obtain ⟨r, hr⟩ := hv c (by simp)
        refine ⟨r, ?_⟩
        apply Complex.ext
        · have := congrFun (congrArg WithLp.ofLp hr) 0; simpa [φ] using this
        · have := congrFun (congrArg WithLp.ofLp hr) 1; simpa [φ] using this
    · rintro ⟨v, hv⟩
      refine ⟨WithLp.toLp 2 ![v.re, v.im], fun z hz => ?_⟩
      rcases hz with hz | hz | hz
      · exact ⟨0, by simp [hz]⟩
      · obtain ⟨r, hr⟩ := hv (φ b) (by simp)
        refine ⟨r, ?_⟩
        rw [hz]
        ext i; fin_cases i
        · have := congrArg Complex.re hr; simpa [φ] using this
        · have := congrArg Complex.im hr; simpa [φ] using this
      · obtain ⟨r, hr⟩ := hv (φ c) (by simp)
        refine ⟨r, ?_⟩
        rw [hz]
        ext i; fin_cases i
        · have := congrArg Complex.re hr; simpa [φ] using this
        · have := congrArg Complex.im hr; simpa [φ] using this
  have hres := butterfly_complex (O := φ O) (R := R)
    (by rw [hdist]; exact hP) (by rw [hdist]; exact hQ)
    (by rw [hdist]; exact hA) (by rw [hdist]; exact hB)
    (by rw [hdist]; exact hC) (by rw [hdist]; exact hD)
    (by rw [hM, hφ_mid])
    (fun h => hPQ (hinj h)) (fun h => hAB (hinj h))
    (fun h => hCD (hinj h)) (fun h => hAD (hinj h))
    (fun h => hA_not (hφ_col.mpr h)) (fun h => hC_not (hφ_col.mpr h))
    (hφ_col.mp hMAB) (hφ_col.mp hMCD)
    (hφ_col.mp hXPQ) (hφ_col.mp hXAD)
    (hφ_col.mp hYPQ) (hφ_col.mp hYBC)
  have hmid : M = midpoint ℝ X Y := hinj (by rw [hφ_mid]; exact hres.1)
  exact ⟨hmid, by rw [← hdist M X, ← hdist M Y]; exact hres.2⟩

end

end ButterflyTheorem
