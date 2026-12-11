module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Napoleon's theorem

This file proves **Napoleon's theorem** (`Q637418` in the Xerj Math observatory) in the Euclidean
plane `ℂ`:

* `Napoleon.side_equilateral_of_sq_sub_add_one`: for any `ζ : ℂ` with `ζ ^ 2 - ζ + 1 = 0`,
  constructing `R = P + ζ * (Q - P)` on a directed segment `PQ` produces an equilateral triangle
  `PQR`.
* `Napoleon.centroids_equilateral_of_sq_sub_add_one`: for any triangle `A, B, C : ℂ` and any
  primitive sixth root of unity `ζ : ℂ` (`ζ ^ 2 - ζ + 1 = 0`), the centroids `G₁, G₂, G₃` of the
  equilateral triangles constructed on `BC`, `CA`, `AB` with rotation factor `ζ` form an
  equilateral triangle whose centroid coincides with `(A + B + C) / 3`.
* `Napoleon.outer_napoleon`: the outer Napoleon theorem (`ζ = exp (-i * π / 3)`).
* `Napoleon.inner_napoleon`: the inner Napoleon theorem (`ζ = exp (i * π / 3)`).
* `Napoleon.area_outer_sub_inner`: the area of the outer Napoleon triangle minus the area of the
  inner Napoleon triangle equals the signed area `((C - A) * starRingEnd ℂ (B - A)).im / 2` of
  triangle `ABC`.
-/

namespace Napoleon

section Private

private lemma norm_eq_one_of_sq_sub_add_one {ζ : ℂ} (hζ : ζ ^ 2 - ζ + 1 = 0) :
    ‖ζ‖ = 1 := by
  have hcube : ζ ^ 3 = -1 := by linear_combination (ζ + 1) * hζ
  have hnorm3 : ‖ζ‖ ^ 3 = 1 := by
    rw [← norm_pow, hcube, norm_neg, norm_one]
  nlinarith [norm_nonneg ζ, sq_nonneg (‖ζ‖ - 1)]

private lemma norm_one_sub_eq_one_of_sq_sub_add_one {ζ : ℂ} (hζ : ζ ^ 2 - ζ + 1 = 0) :
    ‖1 - ζ‖ = 1 := by
  have h1 : 1 - ζ = -(ζ ^ 2) := by linear_combination hζ
  rw [h1, norm_neg, norm_pow, norm_eq_one_of_sq_sub_add_one hζ, one_pow]

private lemma exp_pi_div_three_I :
    Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) =
      (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have hcast : ((Real.pi / 3 : ℝ) : ℂ) = (Real.pi / 3 : ℂ) := by push_cast; rfl
  rw [← hcast, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

private lemma exp_neg_pi_div_three_I :
    Complex.exp (-((Real.pi / 3 : ℂ) * Complex.I)) =
      (1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have hcast : ((-(Real.pi / 3) : ℝ) : ℂ) = -(Real.pi / 3 : ℂ) := by push_cast; rfl
  rw [show -((Real.pi / 3 : ℂ) * Complex.I) = ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I by
    rw [hcast]; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

private lemma exp_pi_div_three_I_sq_sub_add_one :
    Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) ^ 2 -
      Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) + 1 = 0 := by
  rw [exp_pi_div_three_I]
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)
  linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * hsq + (3 / 4 : ℂ) * Complex.I_sq

private lemma exp_neg_pi_div_three_I_sq_sub_add_one :
    Complex.exp (-((Real.pi / 3 : ℂ) * Complex.I)) ^ 2 -
      Complex.exp (-((Real.pi / 3 : ℂ) * Complex.I)) + 1 = 0 := by
  rw [exp_neg_pi_div_three_I]
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)
  linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * hsq + (3 / 4 : ℂ) * Complex.I_sq

end Private

public section

/-- Given two points `P, Q : ℂ` and `ζ : ℂ` with `ζ ^ 2 - ζ + 1 = 0`, the point
`R = P + ζ * (Q - P)` forms an equilateral triangle with `P` and `Q`. -/
theorem side_equilateral_of_sq_sub_add_one {P Q R ζ : ℂ}
    (hζ : ζ ^ 2 - ζ + 1 = 0) (hR : R = P + ζ * (Q - P)) :
    dist P Q = dist Q R ∧ dist Q R = dist R P := by
  have hnormζ : ‖ζ‖ = 1 := norm_eq_one_of_sq_sub_add_one hζ
  have hnorm1ζ : ‖1 - ζ‖ = 1 := norm_one_sub_eq_one_of_sq_sub_add_one hζ
  have hRP : dist R P = dist P Q := by
    rw [dist_eq_norm, dist_eq_norm, hR]
    have h1 : P + ζ * (Q - P) - P = -ζ * (P - Q) := by ring
    rw [h1, norm_mul, norm_neg, hnormζ, one_mul]
  have hQR : dist Q R = dist P Q := by
    rw [dist_eq_norm, dist_eq_norm, hR]
    have h1 : Q - (P + ζ * (Q - P)) = -(1 - ζ) * (P - Q) := by ring
    rw [h1, norm_mul, norm_neg, hnorm1ζ, one_mul]
  exact ⟨hQR.symm, hQR.trans hRP.symm⟩

/-- **Napoleon's theorem** (general primitive 6th root of unity form): given any triangle
`A, B, C : ℂ` and any `ζ : ℂ` satisfying `ζ ^ 2 - ζ + 1 = 0`, if equilateral triangles `BCA'`,
`CAB'`, `ABC'` are constructed on the three sides with rotation factor `ζ`, then their centroids
`G₁, G₂, G₃` form an equilateral triangle whose centroid equals `(A + B + C) / 3`. -/
theorem centroids_equilateral_of_sq_sub_add_one {A B C A' B' C' G₁ G₂ G₃ ζ : ℂ}
    (hζ : ζ ^ 2 - ζ + 1 = 0)
    (hA' : A' = B + ζ * (C - B))
    (hB' : B' = C + ζ * (A - C))
    (hC' : C' = A + ζ * (B - A))
    (hG₁ : G₁ = (B + C + A') / 3)
    (hG₂ : G₂ = (C + A + B') / 3)
    (hG₃ : G₃ = (A + B + C') / 3) :
    (dist G₁ G₂ = dist G₂ G₃ ∧ dist G₂ G₃ = dist G₃ G₁) ∧
      (G₁ + G₂ + G₃) / 3 = (A + B + C) / 3 := by
  have hnormζ : ‖ζ‖ = 1 := norm_eq_one_of_sq_sub_add_one hζ
  have hnorm1ζ : ‖1 - ζ‖ = 1 := norm_one_sub_eq_one_of_sq_sub_add_one hζ
  have h31 : G₃ - G₁ = (1 - ζ) * (G₂ - G₁) := by
    rw [hG₁, hG₂, hG₃, hA', hB', hC']
    linear_combination ((A + B - 2 * C) / 3) * hζ
  have h32 : G₃ - G₂ = -ζ * (G₂ - G₁) := by
    linear_combination h31
  have hd1 : dist G₃ G₁ = dist G₁ G₂ := by
    rw [dist_eq_norm, dist_eq_norm, h31, norm_mul, hnorm1ζ, one_mul, norm_sub_rev]
  have hd2 : dist G₂ G₃ = dist G₁ G₂ := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev G₂ G₃, h32, norm_mul, norm_neg, hnormζ, one_mul,
      norm_sub_rev]
  have hcent : (G₁ + G₂ + G₃) / 3 = (A + B + C) / 3 := by
    rw [hG₁, hG₂, hG₃, hA', hB', hC']
    ring
  exact ⟨⟨hd2.symm, hd2.trans hd1.symm⟩, hcent⟩

/-- **Outer Napoleon's theorem**: given any triangle `A, B, C : ℂ`, if equilateral triangles are
constructed outwardly (rotated by `-π / 3` on each directed side `BC`, `CA`, `AB`), then their
centroids `G₁, G₂, G₃` form an equilateral triangle with the same centroid `(A + B + C) / 3`. -/
theorem outer_napoleon {A B C A' B' C' G₁ G₂ G₃ : ℂ}
    (hA' : A' = B + Complex.exp (-((Real.pi / 3 : ℂ) * Complex.I)) * (C - B))
    (hB' : B' = C + Complex.exp (-((Real.pi / 3 : ℂ) * Complex.I)) * (A - C))
    (hC' : C' = A + Complex.exp (-((Real.pi / 3 : ℂ) * Complex.I)) * (B - A))
    (hG₁ : G₁ = (B + C + A') / 3)
    (hG₂ : G₂ = (C + A + B') / 3)
    (hG₃ : G₃ = (A + B + C') / 3) :
    (dist G₁ G₂ = dist G₂ G₃ ∧ dist G₂ G₃ = dist G₃ G₁) ∧
      (G₁ + G₂ + G₃) / 3 = (A + B + C) / 3 :=
  centroids_equilateral_of_sq_sub_add_one exp_neg_pi_div_three_I_sq_sub_add_one
    hA' hB' hC' hG₁ hG₂ hG₃

/-- **Inner Napoleon's theorem**: given any triangle `A, B, C : ℂ`, if equilateral triangles are
constructed inwardly (rotated by `+π / 3` on each directed side `BC`, `CA`, `AB`), then their
centroids `G₁, G₂, G₃` form an equilateral triangle with the same centroid `(A + B + C) / 3`. -/
theorem inner_napoleon {A B C A' B' C' G₁ G₂ G₃ : ℂ}
    (hA' : A' = B + Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) * (C - B))
    (hB' : B' = C + Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) * (A - C))
    (hC' : C' = A + Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) * (B - A))
    (hG₁ : G₁ = (B + C + A') / 3)
    (hG₂ : G₂ = (C + A + B') / 3)
    (hG₃ : G₃ = (A + B + C') / 3) :
    (dist G₁ G₂ = dist G₂ G₃ ∧ dist G₂ G₃ = dist G₃ G₁) ∧
      (G₁ + G₂ + G₃) / 3 = (A + B + C) / 3 :=
  centroids_equilateral_of_sq_sub_add_one exp_pi_div_three_I_sq_sub_add_one
    hA' hB' hC' hG₁ hG₂ hG₃

/-- **Napoleon's area difference identity**: the area of the outer Napoleon equilateral triangle
minus the area of the inner Napoleon equilateral triangle equals the signed area
`((C - A) * starRingEnd ℂ (B - A)).im / 2` of triangle `ABC`. -/
theorem area_outer_sub_inner {A B C G₁_out G₂_out G₁_in G₂_in : ℂ}
    (hG₁_out : G₁_out = (B + C + (B + Complex.exp (-((Real.pi / 3 : ℂ) * Complex.I)) * (C - B))) / 3)
    (hG₂_out : G₂_out = (C + A + (C + Complex.exp (-((Real.pi / 3 : ℂ) * Complex.I)) * (A - C))) / 3)
    (hG₁_in : G₁_in = (B + C + (B + Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) * (C - B))) / 3)
    (hG₂_in : G₂_in = (C + A + (C + Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) * (A - C))) / 3) :
    (Real.sqrt 3 / 4) * dist G₁_out G₂_out ^ 2 - (Real.sqrt 3 / 4) * dist G₁_in G₂_in ^ 2 =
      ((C - A) * starRingEnd ℂ (B - A)).im / 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  rw [dist_eq_norm, dist_eq_norm, Complex.sq_norm, Complex.sq_norm]
  rw [hG₁_out, hG₂_out, hG₁_in, hG₂_in, exp_neg_pi_div_three_I, exp_pi_div_three_I]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  linear_combination
    (((C.im - A.im) * (B.re - A.re) - (C.re - A.re) * (B.im - A.im)) / 6) * hsq3

end

end Napoleon
