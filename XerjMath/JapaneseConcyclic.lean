module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Basic

import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Japanese theorem for concyclic polygons

This file proves the Japanese theorem for concyclic polygons (`Q1317367` in the Xerj Math
observatory / Mathlib 1000+ list) in the complex plane `ℂ`:

* `JapaneseConcyclic.circlePt`: the point `O + R * exp (I * θ)` on the circle of center `O`
  and radius `R`.
* `JapaneseConcyclic.triangleArea`, `JapaneseConcyclic.semiperimeter`,
  `JapaneseConcyclic.inradius`, `JapaneseConcyclic.signedDist`: geometric invariants of
  triangles and oriented chords in `ℂ`.
* `JapaneseConcyclic.carnot_circle_triangle`: Carnot's signed-distance theorem for a
  counterclockwise triangle inscribed in a circle of center `O` and radius `R`:
  `signedDist O A B + signedDist O B C + signedDist O C A = R + inradius A B C`.
* `JapaneseConcyclic.japanese_cyclic_quad`: the cyclic quadrilateral case (`n = 4`):
  `inradius A B C + inradius A C D = inradius A B D + inradius B C D`.
* `JapaneseConcyclic.IsTriangulation`: combinatorial triangulation of a convex `n`-gon with
  `n - 3` internal diagonals and oriented edge balance.
* `JapaneseConcyclic.japanese_theorem_formula` and `JapaneseConcyclic.japanese_theorem`:
  for any triangulation `T` of a cyclic `n`-gon (`n ≥ 3`), the sum of the inradii of the
  `n - 2` triangles in `T` equals `(∑ i : Fin n, signedDist O (P i) (P (i + 1))) - (n - 2) * R`,
  and is therefore independent of the triangulation `T`.
-/

open Complex Real Finset

namespace JapaneseConcyclic

public section

/-- Point on the circle of center `O : ℂ` and radius `R : ℝ` at angle `θ : ℝ`. -/
noncomputable def circlePt (O : ℂ) (R θ : ℝ) : ℂ :=
  O + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

/-- Area of triangle `A B C` in `ℂ`, given by half the absolute 2D cross product. -/
noncomputable def triangleArea (A B C : ℂ) : ℝ :=
  |((starRingEnd ℂ (B - A)) * (C - A)).im| / 2

/-- Semiperimeter of triangle `A B C` in `ℂ`. -/
noncomputable def semiperimeter (A B C : ℂ) : ℝ :=
  (dist A B + dist B C + dist C A) / 2

/-- Inradius `K / s` of triangle `A B C` in `ℂ`. -/
noncomputable def inradius (A B C : ℂ) : ℝ :=
  triangleArea A B C / semiperimeter A B C

/-- Signed perpendicular distance from `O` to the oriented chord `A → B` in `ℂ`
(positive when `O` lies to the left of `A → B`, negative when to the right). -/
noncomputable def signedDist (O A B : ℂ) : ℝ :=
  ((starRingEnd ℂ (B - A)) * (O - A)).im / dist A B

/-- Oriented edges of a triangle `(i, j, k)` in a polygon with `n` vertices. -/
def triangleEdges {n : ℕ} (t : Fin n × Fin n × Fin n) : Multiset (Fin n × Fin n) :=
  {(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)}

/-- The `n` positively-oriented boundary edges `(i, i + 1)` of an `n`-gon. -/
def boundaryEdges (n : ℕ) [NeZero n] : Multiset (Fin n × Fin n) :=
  Finset.univ.val.map fun i : Fin n => (i, i + 1)

/-- A triangulation of a convex `n`-gon (`n ≥ 3`): a finite set `T` of positively-oriented
triangles `(i, j, k)` (`i < j < k`) together with `n - 3` internal diagonals `D` whose
oppositely-oriented edges cancel, leaving exactly the `n` boundary edges of the `n`-gon. -/
structure IsTriangulation (n : ℕ) [NeZero n]
    (T : Finset (Fin n × Fin n × Fin n)) : Prop where
  ordered : ∀ t ∈ T, t.1 < t.2.1 ∧ t.2.1 < t.2.2
  exists_diagonals : ∃ D : Finset (Fin n × Fin n),
    D.card = n - 3 ∧
    T.val.bind triangleEdges = boundaryEdges n + D.val.bind fun e => {e, (e.2, e.1)}

end

/-! ### Helper lemmas for chords, signed distances, and Carnot's identity -/

private lemma signedDist_swap (O A B : ℂ) : signedDist O B A = -signedDist O A B := by
  unfold signedDist
  rw [dist_comm B A, ← neg_div]
  congr 1
  have h : (starRingEnd ℂ (A - B)) * (O - B) =
      -((starRingEnd ℂ (B - A)) * (O - A)) + (starRingEnd ℂ (B - A)) * (B - A) := by
    simp only [map_sub]
    ring
  rw [h, Complex.add_im, Complex.neg_im]
  have hreal : ((starRingEnd ℂ (B - A)) * (B - A)).im = 0 := by
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  linarith

private lemma exp_sub_norm (α β : ℝ) :
    ‖Complex.exp (Complex.I * (β : ℂ)) - Complex.exp (Complex.I * (α : ℂ))‖ =
      2 * |Real.sin ((β - α) / 2)| := by
  have hsq : ‖Complex.exp (Complex.I * (β : ℂ)) - Complex.exp (Complex.I * (α : ℂ))‖ ^ 2 =
      (2 * |Real.sin ((β - α) / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, mul_comm Complex.I]
    have hcos : Real.cos (β - α) = Real.cos β * Real.cos α + Real.sin β * Real.sin α :=
      Real.cos_sub β α
    have hhalf : Real.cos (β - α) = 1 - 2 * Real.sin ((β - α) / 2) ^ 2 := by
      have := Real.cos_two_mul ((β - α) / 2)
      have hsc := Real.sin_sq_add_cos_sq ((β - α) / 2)
      have h2 : 2 * ((β - α) / 2) = β - α := by ring
      rw [h2] at this
      linarith
    have hscα := Real.sin_sq_add_cos_sq α
    have hscβ := Real.sin_sq_add_cos_sq β
    rw [mul_pow, sq_abs]
    nlinarith
  have h1 : 0 ≤ ‖Complex.exp (Complex.I * (β : ℂ)) - Complex.exp (Complex.I * (α : ℂ))‖ :=
    norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin ((β - α) / 2)| := by positivity
  nlinarith

private lemma dist_circlePt (O : ℂ) {R : ℝ} (hR : 0 < R) {α β : ℝ}
    (h1 : α < β) (h2 : β < α + 2 * Real.pi) :
    dist (circlePt O R α) (circlePt O R β) = 2 * R * Real.sin ((β - α) / 2) := by
  rw [dist_comm, Complex.dist_eq]
  have hsub : circlePt O R β - circlePt O R α =
      (R : ℂ) * (Complex.exp (Complex.I * (β : ℂ)) - Complex.exp (Complex.I * (α : ℂ))) := by
    unfold circlePt; ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, exp_sub_norm]
  have hsin : 0 < Real.sin ((β - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [abs_of_pos hsin]
  ring

private lemma conj_sub_mul_center_im (O : ℂ) (R α β : ℝ) :
    ((starRingEnd ℂ (circlePt O R β - circlePt O R α)) * (O - circlePt O R α)).im =
      R ^ 2 * Real.sin (β - α) := by
  have h1 : circlePt O R β - circlePt O R α =
      (R : ℂ) * (Complex.exp (Complex.I * (β : ℂ)) - Complex.exp (Complex.I * (α : ℂ))) := by
    unfold circlePt; ring
  have h2 : O - circlePt O R α = -((R : ℂ) * Complex.exp (Complex.I * (α : ℂ))) := by
    unfold circlePt; ring
  rw [h1, h2]
  simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
    Complex.neg_im, Complex.neg_re, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_comm Complex.I]
  rw [Real.sin_sub]
  ring

private lemma signedDist_circlePt (O : ℂ) {R : ℝ} (hR : 0 < R) {α β : ℝ}
    (h1 : α < β) (h2 : β < α + 2 * Real.pi) :
    signedDist O (circlePt O R α) (circlePt O R β) = R * Real.cos ((β - α) / 2) := by
  unfold signedDist
  rw [conj_sub_mul_center_im, dist_circlePt O hR h1 h2]
  have hsin : Real.sin ((β - α) / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have h2sin : Real.sin (β - α) = 2 * Real.sin ((β - α) / 2) * Real.cos ((β - α) / 2) := by
    have := Real.sin_two_mul ((β - α) / 2)
    have heq : 2 * ((β - α) / 2) = β - α := by ring
    rwa [heq] at this
  rw [h2sin]
  field_simp

private lemma cross_circlePt_im (O : ℂ) (R α β γ : ℝ) :
    ((starRingEnd ℂ (circlePt O R β - circlePt O R α)) *
      (circlePt O R γ - circlePt O R α)).im =
      R ^ 2 * (Real.sin (β - α) + Real.sin (γ - β) + Real.sin (α - γ)) := by
  have h1 : circlePt O R β - circlePt O R α =
      (R : ℂ) * (Complex.exp (Complex.I * (β : ℂ)) - Complex.exp (Complex.I * (α : ℂ))) := by
    unfold circlePt; ring
  have h2 : circlePt O R γ - circlePt O R α =
      (R : ℂ) * (Complex.exp (Complex.I * (γ : ℂ)) - Complex.exp (Complex.I * (α : ℂ))) := by
    unfold circlePt; ring
  rw [h1, h2]
  simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_comm Complex.I]
  rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
  ring

private lemma sin_double_sum_eq_four_mul {u v w : ℝ} (hsum : u + v + w = Real.pi) :
    Real.sin (2 * u) + Real.sin (2 * v) + Real.sin (2 * w) =
      4 * Real.sin u * Real.sin v * Real.sin w := by
  have hw : w = Real.pi - (u + v) := by linarith
  rw [hw, Real.sin_pi_sub, show 2 * (Real.pi - (u + v)) = 2 * Real.pi - 2 * (u + v) by ring,
    Real.sin_two_pi_sub, Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul,
    Real.sin_add, Real.cos_add]
  have h1 : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
  have h2 : Real.sin v ^ 2 = 1 - Real.cos v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
  set cu := Real.cos u
  set su := Real.sin u
  set cv := Real.cos v
  set sv := Real.sin v
  calc 2 * su * cu + 2 * sv * cv + -(2 * (su * cv + cu * sv) * (cu * cv - su * sv))
      = 2 * su * cu * (1 - cv ^ 2 + sv ^ 2) + 2 * sv * cv * (1 - cu ^ 2 + su ^ 2) := by ring
    _ = 2 * su * cu * (2 * sv ^ 2) + 2 * sv * cv * (2 * su ^ 2) := by rw [h1, h2]; ring
    _ = 4 * su * sv * (su * cv + cu * sv) := by ring

private lemma carnot_trig_identity {u v w : ℝ} (hsum : u + v + w = Real.pi) :
    (Real.cos u + Real.cos v + Real.cos w - 1) * (Real.sin u + Real.sin v + Real.sin w) =
      2 * Real.sin u * Real.sin v * Real.sin w := by
  have hw : w = Real.pi - (u + v) := by linarith
  rw [hw, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add, Real.sin_add]
  have hsu : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
  have hsv : Real.sin v ^ 2 = 1 - Real.cos v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
  set cu := Real.cos u
  set su := Real.sin u
  set cv := Real.cos v
  set sv := Real.sin v
  calc (cu + cv + -(cu * cv - su * sv) - 1) * (su + sv + (su * cv + cu * sv))
      = -(1 - cu) * (1 - cv) * (su * (1 + cv) + sv * (1 + cu)) +
          su ^ 2 * sv * (1 + cv) + su * sv ^ 2 * (1 + cu) := by ring
    _ = -(1 - cu) * (1 - cv) * (su * (1 + cv) + sv * (1 + cu)) +
          (1 - cu ^ 2) * sv * (1 + cv) + su * (1 - cv ^ 2) * (1 + cu) := by rw [hsu, hsv]
    _ = 2 * su * sv * (su * cv + cu * sv) +
          (1 - cu ^ 2 - su ^ 2) * (2 * sv * cv) +
          (1 - cv ^ 2 - sv ^ 2) * (2 * su * cu) := by ring
    _ = 2 * su * sv * (su * cv + cu * sv) := by
          rw [hsu, hsv]; ring

public section

/-- **Carnot's signed-distance theorem** for a counterclockwise triangle inscribed in a circle of
center `O` and radius `R > 0`:
`signedDist O A B + signedDist O B C + signedDist O C A = R + inradius A B C`. -/
theorem carnot_circle_triangle (O : ℂ) {R : ℝ} (hR : 0 < R) {α β γ : ℝ}
    (h1 : α < β) (h2 : β < γ) (h3 : γ < α + 2 * Real.pi) :
    signedDist O (circlePt O R α) (circlePt O R β) +
      signedDist O (circlePt O R β) (circlePt O R γ) +
      signedDist O (circlePt O R γ) (circlePt O R α) =
      R + inradius (circlePt O R α) (circlePt O R β) (circlePt O R γ) := by
  set u := (β - α) / 2
  set v := (γ - β) / 2
  set w := (α + 2 * Real.pi - γ) / 2
  have hu : 0 < u := by simp only [u]; linarith
  have hv : 0 < v := by simp only [v]; linarith
  have hw : 0 < w := by simp only [w]; linarith
  have hsum : u + v + w = Real.pi := by simp only [u, v, w]; ring
  have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have hsv : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv (by linarith)
  have hsw : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw (by linarith)
  have hdAB : dist (circlePt O R α) (circlePt O R β) = 2 * R * Real.sin u :=
    dist_circlePt O hR h1 (by linarith)
  have hdBC : dist (circlePt O R β) (circlePt O R γ) = 2 * R * Real.sin v :=
    dist_circlePt O hR h2 (by linarith)
  have hdCA : dist (circlePt O R γ) (circlePt O R α) = 2 * R * Real.sin w := by
    rw [dist_comm, dist_circlePt O hR (by linarith) h3]
    have harg : (γ - α) / 2 = Real.pi - w := by simp only [w]; ring
    rw [harg, Real.sin_pi_sub]
  have hsAB : signedDist O (circlePt O R α) (circlePt O R β) = R * Real.cos u :=
    signedDist_circlePt O hR h1 (by linarith)
  have hsBC : signedDist O (circlePt O R β) (circlePt O R γ) = R * Real.cos v :=
    signedDist_circlePt O hR h2 (by linarith)
  have hsCA : signedDist O (circlePt O R γ) (circlePt O R α) = R * Real.cos w := by
    rw [signedDist_swap, signedDist_circlePt O hR (by linarith) h3]
    have harg : (γ - α) / 2 = Real.pi - w := by simp only [w]; ring
    rw [harg, Real.cos_pi_sub]
    ring
  have harea : triangleArea (circlePt O R α) (circlePt O R β) (circlePt O R γ) =
      2 * R ^ 2 * Real.sin u * Real.sin v * Real.sin w := by
    unfold triangleArea
    rw [cross_circlePt_im]
    have hba : β - α = 2 * u := by simp only [u]; ring
    have hcb : γ - β = 2 * v := by simp only [v]; ring
    have hac : α - γ = 2 * w - 2 * Real.pi := by simp only [w]; ring
    rw [hba, hcb, hac, Real.sin_sub_two_pi, sin_double_sum_eq_four_mul hsum]
    have hpos : 0 < R ^ 2 * (4 * Real.sin u * Real.sin v * Real.sin w) := by positivity
    rw [abs_of_pos hpos]
    ring
  have hsemi : semiperimeter (circlePt O R α) (circlePt O R β) (circlePt O R γ) =
      R * (Real.sin u + Real.sin v + Real.sin w) := by
    unfold semiperimeter
    rw [hdAB, hdBC, hdCA]
    ring
  rw [hsAB, hsBC, hsCA, inradius, harea, hsemi]
  have hden : R * (Real.sin u + Real.sin v + Real.sin w) ≠ 0 := by positivity
  have htrig := carnot_trig_identity hsum
  field_simp
  nlinarith

/-- **Japanese theorem for cyclic quadrilaterals (`n = 4`)**: for four points `A, B, C, D` in
counterclockwise cyclic order on a circle of center `O` and radius `R > 0`, the sums of the
inradii for the two triangulations are equal:
`inradius A B C + inradius A C D = inradius A B D + inradius B C D`. -/
theorem japanese_cyclic_quad (O : ℂ) {R : ℝ} (hR : 0 < R) {α β γ δ : ℝ}
    (h1 : α < β) (h2 : β < γ) (h3 : γ < δ) (h4 : δ < α + 2 * Real.pi) :
    inradius (circlePt O R α) (circlePt O R β) (circlePt O R γ) +
      inradius (circlePt O R α) (circlePt O R γ) (circlePt O R δ) =
      inradius (circlePt O R α) (circlePt O R β) (circlePt O R δ) +
      inradius (circlePt O R β) (circlePt O R γ) (circlePt O R δ) := by
  have hABC := carnot_circle_triangle O hR h1 h2 (by linarith)
  have hACD := carnot_circle_triangle O hR (by linarith) h3 h4
  have hABD := carnot_circle_triangle O hR h1 (by linarith) h4
  have hBCD := carnot_circle_triangle O hR h2 h3 (by linarith)
  have hAC := signedDist_swap O (circlePt O R α) (circlePt O R γ)
  have hBD := signedDist_swap O (circlePt O R β) (circlePt O R δ)
  linarith

/-- **Japanese theorem for concyclic `n`-gons (explicit formula)**: for any `n ≥ 3` points
`P i = circlePt O R (θ i)` in strictly increasing cyclic angular order on a circle of center `O`
and radius `R > 0`, and any triangulation `T` of the `n`-gon, the sum of the inradii of the
triangles in `T` equals
`(∑ i : Fin n, signedDist O (P i) (P (i + 1))) - ((n : ℝ) - 2) * R`. -/
theorem japanese_theorem_formula (O : ℂ) {R : ℝ} (hR : 0 < R) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {θ : Fin n → ℝ} (hθ_mono : StrictMono θ)
    (hθ_span : ∀ i j : Fin n, θ j < θ i + 2 * Real.pi)
    {T : Finset (Fin n × Fin n × Fin n)} (hT : IsTriangulation n T) :
    ∑ t ∈ T, inradius (circlePt O R (θ t.1)) (circlePt O R (θ t.2.1)) (circlePt O R (θ t.2.2)) =
      (∑ i : Fin n, signedDist O (circlePt O R (θ i)) (circlePt O R (θ (i + 1)))) -
        ((n : ℝ) - 2) * R := by
  obtain ⟨D, hDcard, hEdges⟩ := hT.exists_diagonals
  have hTcard : T.card = n - 2 := by
    have hcard := congr_arg Multiset.card hEdges
    simp only [Multiset.card_bind, Multiset.card_add, boundaryEdges,
      Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hcard
    have h3 : (T.val.map (Multiset.card ∘ triangleEdges)).sum = 3 * T.card := by
      rw [← Finset.sum_eq_multiset_sum]
      have hcard3 : ∀ t ∈ T, (Multiset.card ∘ triangleEdges) t = 3 := fun t _ => by
        simp [triangleEdges]
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul]
      ring
    have h2 : (D.val.map (Multiset.card ∘ fun e : Fin n × Fin n =>
        ({e, (e.2, e.1)} : Multiset (Fin n × Fin n)))).sum = 2 * D.card := by
      rw [← Finset.sum_eq_multiset_sum]
      have hcard2 : ∀ e ∈ D,
          (Multiset.card ∘ fun e : Fin n × Fin n =>
            ({e, (e.2, e.1)} : Multiset (Fin n × Fin n))) e = 2 := fun e _ => by
        simp
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul]
      ring
    rw [h3, h2, hDcard] at hcard
    omega
  let f : Fin n × Fin n → ℝ := fun e => signedDist O (circlePt O R (θ e.1)) (circlePt O R (θ e.2))
  have hsum_edges : (T.val.bind triangleEdges |>.map f).sum =
      ((boundaryEdges n + D.val.bind fun e => {e, (e.2, e.1)}).map f).sum := by
    rw [hEdges]
  have hLHS : (T.val.bind triangleEdges |>.map f).sum =
      ∑ t ∈ T, (f (t.1, t.2.1) + f (t.2.1, t.2.2) + f (t.2.2, t.1)) := by
    rw [Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
    congr 1
    apply Multiset.map_congr rfl
    intro t _
    simp [triangleEdges, add_assoc]
  have hRHS : ((boundaryEdges n + D.val.bind fun e => {e, (e.2, e.1)}).map f).sum =
      ∑ i : Fin n, f (i, i + 1) := by
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_bind, Multiset.sum_bind]
    have hDzero : (D.val.map fun e => (Multiset.map f {e, (e.2, e.1)}).sum).sum = 0 := by
      rw [← Finset.sum_eq_multiset_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hpair : ({e, (e.2, e.1)} : Multiset (Fin n × Fin n)) = e ::ₘ (e.2, e.1) ::ₘ 0 := rfl
      rw [hpair, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
        Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_zero]
      simp only [f]
      rw [signedDist_swap]
      ring
    rw [hDzero, add_zero]
    simp only [boundaryEdges, Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]
  have hCarnot : ∀ t ∈ T,
      f (t.1, t.2.1) + f (t.2.1, t.2.2) + f (t.2.2, t.1) =
        R + inradius (circlePt O R (θ t.1)) (circlePt O R (θ t.2.1))
          (circlePt O R (θ t.2.2)) := fun t ht => by
    obtain ⟨h12, h23⟩ := hT.ordered t ht
    exact carnot_circle_triangle O hR (hθ_mono h12) (hθ_mono h23) (hθ_span t.1 t.2.2)
  have hTsum : ∑ t ∈ T, (f (t.1, t.2.1) + f (t.2.1, t.2.2) + f (t.2.2, t.1)) =
      (T.card : ℝ) * R +
        ∑ t ∈ T, inradius (circlePt O R (θ t.1)) (circlePt O R (θ t.2.1))
          (circlePt O R (θ t.2.2)) := by
    rw [Finset.sum_congr rfl hCarnot, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcast : (T.card : ℝ) = (n : ℝ) - 2 := by
    rw [hTcard, Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num
  rw [hLHS, hRHS, hTsum, hcast] at hsum_edges
  have hsum_edges' : ((n : ℝ) - 2) * R +
      ∑ t ∈ T, inradius (circlePt O R (θ t.1)) (circlePt O R (θ t.2.1))
        (circlePt O R (θ t.2.2)) =
      ∑ i : Fin n, signedDist O (circlePt O R (θ i)) (circlePt O R (θ (i + 1))) := hsum_edges
  linarith

/-- **Japanese theorem for concyclic polygons**: the sum of the inradii of the triangles in any
triangulation of a cyclic `n`-gon (`n ≥ 3`) is independent of the choice of triangulation. -/
theorem japanese_theorem (O : ℂ) {R : ℝ} (hR : 0 < R) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {θ : Fin n → ℝ} (hθ_mono : StrictMono θ)
    (hθ_span : ∀ i j : Fin n, θ j < θ i + 2 * Real.pi)
    {T₁ T₂ : Finset (Fin n × Fin n × Fin n)}
    (hT₁ : IsTriangulation n T₁) (hT₂ : IsTriangulation n T₂) :
    ∑ t ∈ T₁, inradius (circlePt O R (θ t.1)) (circlePt O R (θ t.2.1)) (circlePt O R (θ t.2.2)) =
      ∑ t ∈ T₂, inradius (circlePt O R (θ t.1)) (circlePt O R (θ t.2.1)) (circlePt O R (θ t.2.2)) := by
  rw [japanese_theorem_formula O hR hn hθ_mono hθ_span hT₁,
    japanese_theorem_formula O hR hn hθ_mono hθ_span hT₂]

end

end JapaneseConcyclic
