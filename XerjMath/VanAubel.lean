module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Van Aubel's theorem

This file proves **Van Aubel's theorem** (`Q594571` in the Xerj Math observatory) in both `ℂ` and
`EuclideanSpace ℝ (Fin 2)`:

Given any quadrilateral `A, B, C, D` in the Euclidean plane, if squares are constructed outwardly
(or all inwardly) on the four sides `AB`, `BC`, `CD`, `DA` with centers `O₁, O₂, O₃, O₄`, then
the segments `O₁ O₃` and `O₂ O₄` have equal length (`dist O₁ O₃ = dist O₂ O₄`) and are orthogonal
(`inner ℝ (O₃ - O₁) (O₄ - O₂) = 0`).

* `VanAubel.square_on_side_properties`: verifies that erecting `P' = P + s * I * (Q - P)` and
  `Q' = Q + s * I * (Q - P)` (`s = ±1`) on a side `PQ` produces a genuine square (all four sides
  of equal length, right angles at vertices) whose centroid `(P + Q + Q' + P') / 4` equals
  `(P + Q) / 2 + s * I * (Q - P) / 2`.
* `VanAubel.van_aubel_complex_sign`: Van Aubel's theorem in `ℂ` for either orientation `s = ±1`,
  giving `O₄ - O₂ = -(s * I) * (O₃ - O₁)`, `dist O₁ O₃ = dist O₂ O₄`, and
  `inner ℝ (O₃ - O₁) (O₄ - O₂) = 0`.
* `VanAubel.van_aubel_outward` / `VanAubel.van_aubel_inward`: explicit outward (`s = -1`) and
  inward (`s = 1`) specializations.
* `VanAubel.van_aubel_euclidean`: Van Aubel's theorem in `EuclideanSpace ℝ (Fin 2)`.
-/

namespace VanAubel

public section

/-- Erecting `P' = P + s * I * (Q - P)` and `Q' = Q + s * I * (Q - P)` for `s ∈ {1, -1}` on a
directed side `PQ` yields a genuine square: all four edges have length `dist P Q`, adjacent
edges are orthogonal, and its center `(P + Q + Q' + P') / 4` equals
`(P + Q) / 2 + s * I * (Q - P) / 2`. -/
theorem square_on_side_properties {P Q P' Q' s : ℂ} (hs : s = 1 ∨ s = -1)
    (hP' : P' = P + s * Complex.I * (Q - P))
    (hQ' : Q' = Q + s * Complex.I * (Q - P)) :
    dist Q Q' = dist P Q ∧
      dist Q' P' = dist P Q ∧
      dist P' P = dist P Q ∧
      inner ℝ (Q - P) (Q' - Q) = 0 ∧
      (P + Q + Q' + P') / 4 = (P + Q) / 2 + s * Complex.I * (Q - P) / 2 := by
  have hnorm_s : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hnorm_sI : ‖s * Complex.I‖ = 1 := by rw [norm_mul, hnorm_s, Complex.norm_I, mul_one]
  have hQQ' : dist Q Q' = dist P Q := by
    rw [dist_eq_norm, dist_eq_norm, hQ',
      show Q - (Q + s * Complex.I * (Q - P)) = s * Complex.I * (P - Q) by ring,
      norm_mul, hnorm_sI, one_mul]
  have hQ'P' : dist Q' P' = dist P Q := by
    rw [dist_eq_norm, dist_eq_norm, hQ', hP',
      show Q + s * Complex.I * (Q - P) - (P + s * Complex.I * (Q - P)) = -(P - Q) by ring,
      norm_neg]
  have hP'P : dist P' P = dist P Q := by
    rw [dist_eq_norm, dist_eq_norm, hP',
      show P + s * Complex.I * (Q - P) - P = -(s * Complex.I) * (P - Q) by ring,
      norm_mul, norm_neg, hnorm_sI, one_mul]
  have horth : inner ℝ (Q - P) (Q' - Q) = 0 := by
    rw [hQ', show Q + s * Complex.I * (Q - P) - Q = s * Complex.I * (Q - P) by ring,
      Complex.inner]
    rcases hs with rfl | rfl <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  have hcent : (P + Q + Q' + P') / 4 = (P + Q) / 2 + s * Complex.I * (Q - P) / 2 := by
    rw [hP', hQ']; ring
  exact ⟨hQQ', hQ'P', hP'P, horth, hcent⟩

/-- **Van Aubel's theorem** (complex plane, either orientation `s ∈ {1, -1}`): for any quadrilateral
`A, B, C, D : ℂ`, the centers `O₁, O₂, O₃, O₄` of the squares erected on `AB, BC, CD, DA` with
orientation `s` satisfy `O₄ - O₂ = -(s * I) * (O₃ - O₁)`, `dist O₁ O₃ = dist O₂ O₄`, and
`inner ℝ (O₃ - O₁) (O₄ - O₂) = 0`. -/
theorem van_aubel_complex_sign {A B C D O₁ O₂ O₃ O₄ s : ℂ} (hs : s = 1 ∨ s = -1)
    (hO₁ : O₁ = (A + B) / 2 + s * Complex.I * (B - A) / 2)
    (hO₂ : O₂ = (B + C) / 2 + s * Complex.I * (C - B) / 2)
    (hO₃ : O₃ = (C + D) / 2 + s * Complex.I * (D - C) / 2)
    (hO₄ : O₄ = (D + A) / 2 + s * Complex.I * (A - D) / 2) :
    O₄ - O₂ = -(s * Complex.I) * (O₃ - O₁) ∧
      dist O₁ O₃ = dist O₂ O₄ ∧
      inner ℝ (O₃ - O₁) (O₄ - O₂) = 0 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> ring
  have hnorm_s : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hrot : O₄ - O₂ = -(s * Complex.I) * (O₃ - O₁) := by
    rw [hO₁, hO₂, hO₃, hO₄]
    linear_combination
      ((A - B - C + D) / 2) * (Complex.I ^ 2 * hs2 + Complex.I_sq)
  have hdist : dist O₁ O₃ = dist O₂ O₄ := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev O₁ O₃, norm_sub_rev O₂ O₄, hrot,
      norm_mul, norm_neg, norm_mul, hnorm_s, Complex.norm_I, mul_one, one_mul]
  have horth : inner ℝ (O₃ - O₁) (O₄ - O₂) = 0 := by
    rw [hrot, Complex.inner]
    rcases hs with rfl | rfl <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  exact ⟨hrot, hdist, horth⟩

/-- **Van Aubel's theorem** (outward squares on a positively oriented quadrilateral in `ℂ`,
`s = -1`). -/
theorem van_aubel_outward {A B C D O₁ O₂ O₃ O₄ : ℂ}
    (hO₁ : O₁ = (A + B) / 2 - Complex.I * (B - A) / 2)
    (hO₂ : O₂ = (B + C) / 2 - Complex.I * (C - B) / 2)
    (hO₃ : O₃ = (C + D) / 2 - Complex.I * (D - C) / 2)
    (hO₄ : O₄ = (D + A) / 2 - Complex.I * (A - D) / 2) :
    O₄ - O₂ = Complex.I * (O₃ - O₁) ∧
      dist O₁ O₃ = dist O₂ O₄ ∧
      inner ℝ (O₃ - O₁) (O₄ - O₂) = 0 := by
  have h := van_aubel_complex_sign (A := A) (B := B) (C := C) (D := D)
    (O₁ := O₁) (O₂ := O₂) (O₃ := O₃) (O₄ := O₄) (s := -1) (Or.inr rfl)
    (by rw [hO₁]; ring) (by rw [hO₂]; ring) (by rw [hO₃]; ring) (by rw [hO₄]; ring)
  simpa using h

/-- **Van Aubel's theorem** (inward squares on a positively oriented quadrilateral in `ℂ`,
`s = 1`). -/
theorem van_aubel_inward {A B C D O₁ O₂ O₃ O₄ : ℂ}
    (hO₁ : O₁ = (A + B) / 2 + Complex.I * (B - A) / 2)
    (hO₂ : O₂ = (B + C) / 2 + Complex.I * (C - B) / 2)
    (hO₃ : O₃ = (C + D) / 2 + Complex.I * (D - C) / 2)
    (hO₄ : O₄ = (D + A) / 2 + Complex.I * (A - D) / 2) :
    O₄ - O₂ = -Complex.I * (O₃ - O₁) ∧
      dist O₁ O₃ = dist O₂ O₄ ∧
      inner ℝ (O₃ - O₁) (O₄ - O₂) = 0 := by
  have h := van_aubel_complex_sign (A := A) (B := B) (C := C) (D := D)
    (O₁ := O₁) (O₂ := O₂) (O₃ := O₃) (O₄ := O₄) (s := 1) (Or.inl rfl)
    (by rw [hO₁]; ring) (by rw [hO₂]; ring) (by rw [hO₃]; ring) (by rw [hO₄]; ring)
  simpa using h

/-- **Van Aubel's theorem** in `EuclideanSpace ℝ (Fin 2)`: for any quadrilateral `A, B, C, D`
and orientation `s ∈ {1, -1}`, if `O₁, O₂, O₃, O₄` are the centers of the squares erected on
`AB, BC, CD, DA` (using the `90°` rotation `(x, y) ↦ (-y, x)`), then `dist O₁ O₃ = dist O₂ O₄`
and `inner ℝ (O₃ - O₁) (O₄ - O₂) = 0`. -/
theorem van_aubel_euclidean {A B C D O₁ O₂ O₃ O₄ : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hs : s = 1 ∨ s = -1)
    (hO₁ : O₁ = WithLp.toLp 2
      ![(A 0 + B 0) / 2 - s * (B 1 - A 1) / 2, (A 1 + B 1) / 2 + s * (B 0 - A 0) / 2])
    (hO₂ : O₂ = WithLp.toLp 2
      ![(B 0 + C 0) / 2 - s * (C 1 - B 1) / 2, (B 1 + C 1) / 2 + s * (C 0 - B 0) / 2])
    (hO₃ : O₃ = WithLp.toLp 2
      ![(C 0 + D 0) / 2 - s * (D 1 - C 1) / 2, (C 1 + D 1) / 2 + s * (D 0 - C 0) / 2])
    (hO₄ : O₄ = WithLp.toLp 2
      ![(D 0 + A 0) / 2 - s * (A 1 - D 1) / 2, (D 1 + A 1) / 2 + s * (A 0 - D 0) / 2]) :
    dist O₁ O₃ = dist O₂ O₄ ∧ inner ℝ (O₃ - O₁) (O₄ - O₂) = 0 := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun z => ⟨z 0, z 1⟩
  have hdist : ∀ z w, dist (φ z) (φ w) = dist z w := by
    intro z w
    have hsq : dist (φ z) (φ w) ^ 2 = dist z w ^ 2 := by
      rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.dist_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
      simp [φ, Real.dist_eq, sq]
    nlinarith [dist_nonneg (x := φ z) (y := φ w), dist_nonneg (x := z) (y := w)]
  have hinner : ∀ z w, inner ℝ (φ z) (φ w) = inner ℝ z w := by
    intro z w
    rw [Complex.inner, PiLp.inner_apply, Fin.sum_univ_two]
    simp [φ, mul_comm]
  have hφ_sub : ∀ z w, φ (z - w) = φ z - φ w := fun z w => by
    apply Complex.ext <;> simp [φ]
  have hφ_O : ∀ {P Q O : EuclideanSpace ℝ (Fin 2)},
      O = WithLp.toLp 2
        ![(P 0 + Q 0) / 2 - s * (Q 1 - P 1) / 2, (P 1 + Q 1) / 2 + s * (Q 0 - P 0) / 2] →
      φ O = (φ P + φ Q) / 2 + (s : ℂ) * Complex.I * (φ Q - φ P) / 2 := by
    intro P Q O hO
    rw [hO]
    apply Complex.ext
    · simp [φ]; ring
    · simp [φ]
  have hs' : (s : ℂ) = 1 ∨ (s : ℂ) = -1 := by
    rcases hs with rfl | rfl <;> simp
  have h := van_aubel_complex_sign hs' (hφ_O hO₁) (hφ_O hO₂) (hφ_O hO₃) (hφ_O hO₄)
  refine ⟨?_, ?_⟩
  · rw [← hdist O₁ O₃, ← hdist O₂ O₄]
    exact h.2.1
  · rw [← hinner (O₃ - O₁) (O₄ - O₂), hφ_sub, hφ_sub]
    exact h.2.2

end

end VanAubel
