module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LesterTheorem

open Complex

/-- The primitive cube root of unity `ω = -1/2 + i √3 / 2`. -/
noncomputable def omega : ℂ :=
  ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma omega_sq : omega ^ 2 = -1 - omega := by
  apply Complex.ext <;> simp [omega, sq] <;> ring_nf; norm_num

lemma omega_cube : omega ^ 3 = 1 := by
  calc omega ^ 3 = omega * omega ^ 2 := by ring
    _ = omega * (-1 - omega) := by rw [omega_sq]
    _ = -omega - omega ^ 2 := by ring
    _ = -omega - (-1 - omega) := by rw [omega_sq]
    _ = 1 := by ring

lemma star_omega : star omega = -1 - omega := by
  apply Complex.ext
  · simp [omega]; ring
  · simp [omega]

lemma omega_sub_omega_sq_ne_zero : omega - omega ^ 2 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [omega_sq] at him
  simp only [sub_im, neg_im, one_im, zero_im, Complex.sub_im] at him
  have : Real.sqrt 3 = 0 := by
    dsimp only [omega] at him
    linarith
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Nine-point center `N = (A + B + C - O) / 2` of triangle `A B C` with circumcenter `O`. -/
noncomputable def ninePointCenter (A B C O : ℂ) : ℂ :=
  (A + B + C - O) / 2

/-- The nine-point center `N` is equidistant from the midpoints of the three sides of `A B C`,
at distance `R / 2` when `dist A O = dist B O = dist C O = R`. -/
theorem ninePointCenter_equidistant_midpoints {A B C O : ℂ} {R : ℝ}
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R) :
    dist (ninePointCenter A B C O) ((B + C) / 2) = R / 2 ∧
      dist (ninePointCenter A B C O) ((C + A) / 2) = R / 2 ∧
      dist (ninePointCenter A B C O) ((A + B) / 2) = R / 2 := by
  have h_diff1 : ninePointCenter A B C O - (B + C) / 2 = (A - O) / 2 := by
    dsimp only [ninePointCenter]; ring
  have h_diff2 : ninePointCenter A B C O - (C + A) / 2 = (B - O) / 2 := by
    dsimp only [ninePointCenter]; ring
  have h_diff3 : ninePointCenter A B C O - (A + B) / 2 = (C - O) / 2 := by
    dsimp only [ninePointCenter]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_eq_norm, h_diff1, norm_div, Complex.norm_ofNat, ← dist_eq_norm, hA]
  · rw [dist_eq_norm, h_diff2, norm_div, Complex.norm_ofNat, ← dist_eq_norm, hB]
  · rw [dist_eq_norm, h_diff3, norm_div, Complex.norm_ofNat, ← dist_eq_norm, hC]

/-- Equilateral triangle vertex on side `U V` using `ω`. -/
noncomputable def eqVertex (U V : ℂ) : ℂ :=
  -omega * U - omega ^ 2 * V

/-- Opposite equilateral triangle vertex on side `U V` using `ω^2`. -/
noncomputable def eqVertex' (U V : ℂ) : ℂ :=
  -omega ^ 2 * U - omega * V

/-- First Fermat-Torricelli point `F₁` of triangle `A B C` with circumcenter `O`,
computed in shifted coordinates `a = A - O, b = B - O, c = C - O`. -/
noncomputable def fermatPoint1 (A B C O : ℂ) : ℂ :=
  let a := A - O
  let b := B - O
  let c := C - O
  let num := a ^ 2 * (c - b) + omega ^ 2 * b ^ 2 * (a - c) + omega * c ^ 2 * (b - a)
  let den := (omega - omega ^ 2) * (b * c + omega ^ 2 * c * a + omega * a * b)
  O + num / den

/-- Second Fermat-Torricelli point `F₂` of triangle `A B C` with circumcenter `O`,
computed in shifted coordinates `a = A - O, b = B - O, c = C - O`. -/
noncomputable def fermatPoint2 (A B C O : ℂ) : ℂ :=
  let a := A - O
  let b := B - O
  let c := C - O
  let num := a ^ 2 * (c - b) + omega * b ^ 2 * (a - c) + omega ^ 2 * c ^ 2 * (b - a)
  let den := (omega ^ 2 - omega) * (b * c + omega * c * a + omega ^ 2 * a * b)
  O + num / den

private lemma star_eq_div_of_dist {z : ℂ} {R : ℝ} (hR : 0 < R) (hz : ‖z‖ = R) :
    star z = (R : ℂ) ^ 2 / z := by
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    linarith
  rw [eq_div_iff hz_ne]
  have h_ns : (‖z‖ : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    rw [hz]
  rw [← h_ns, ← Complex.mul_conj' z, Complex.star_def, mul_comm]

private noncomputable def evalOmega (p q : ℂ) : ℂ := p + q * omega

private lemma evalOmega_add (p₁ q₁ p₂ q₂ : ℂ) :
    evalOmega p₁ q₁ + evalOmega p₂ q₂ = evalOmega (p₁ + p₂) (q₁ + q₂) := by
  dsimp only [evalOmega]; ring

private lemma evalOmega_sub (p₁ q₁ p₂ q₂ : ℂ) :
    evalOmega p₁ q₁ - evalOmega p₂ q₂ = evalOmega (p₁ - p₂) (q₁ - q₂) := by
  dsimp only [evalOmega]; ring

private lemma evalOmega_mul (p₁ q₁ p₂ q₂ : ℂ) :
    evalOmega p₁ q₁ * evalOmega p₂ q₂ =
      evalOmega (p₁ * p₂ - q₁ * q₂) (p₁ * q₂ + q₁ * p₂ - q₁ * q₂) := by
  dsimp only [evalOmega]
  calc (p₁ + q₁ * omega) * (p₂ + q₂ * omega)
      = p₁ * p₂ + (p₁ * q₂ + q₁ * p₂) * omega + q₁ * q₂ * omega ^ 2 := by ring
    _ = p₁ * p₂ + (p₁ * q₂ + q₁ * p₂) * omega + q₁ * q₂ * (-1 - omega) := by rw [omega_sq]
    _ = (p₁ * p₂ - q₁ * q₂) + (p₁ * q₂ + q₁ * p₂ - q₁ * q₂) * omega := by ring

private lemma evalOmega_two_mul (p q : ℂ) :
    2 * evalOmega p q = evalOmega (2 * p) (2 * q) := by
  dsimp only [evalOmega]; ring

private lemma star_evalOmega (p q : ℂ) :
    star (evalOmega p q) = evalOmega (star p - star q) (-star q) := by
  dsimp only [evalOmega]
  rw [star_add, star_mul, star_omega]
  ring

private lemma fermat_collinear_poly (a b c : ℂ) :
    (evalOmega (a ^ 2 * (c - b) - b ^ 2 * (a - c)) (c ^ 2 * (b - a) - b ^ 2 * (a - c)) -
      evalOmega a 0 * evalOmega ((b * c - c * a) - 2 * (a * b - c * a))
        (2 * (b * c - c * a) - (a * b - c * a))) *
      evalOmega (a * c - b * c) (a * c - a * b) *
      evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c)) =
      (evalOmega (b * c * (b - c) - a * b * (a - b))
          (c * a * (c - a) - a * b * (a - b)) -
          evalOmega (b * c) 0 * evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c))) *
        evalOmega (c - a) (c - b) *
        evalOmega ((b * c - c * a) - 2 * (a * b - c * a)) (2 * (b * c - c * a) - (a * b - c * a)) := by
  simp only [evalOmega_mul, evalOmega_sub]
  congr 1 <;> ring

private lemma fermatPoint1_collinear_A {A B C O : ℂ} {R : ℝ} (hR : 0 < R)
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R)
    (hden : (B - O) * (C - O) + omega ^ 2 * (C - O) * (A - O) +
      omega * (A - O) * (B - O) ≠ 0) :
    let F₁ := fermatPoint1 A B C O
    let A₁ := eqVertex B C
    (F₁ - A) * star (A₁ - A) = star (F₁ - A) * (A₁ - A) := by
  set a := A - O
  set b := B - O
  set c := C - O
  have ha : ‖a‖ = R := by simpa [a, dist_eq_norm] using hA
  have hb : ‖b‖ = R := by simpa [b, dist_eq_norm] using hB
  have hc : ‖c‖ = R := by simpa [c, dist_eq_norm] using hC
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact hR.ne')
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact hR.ne')
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact hR.ne')
  have h_sa : star a = (R : ℂ) ^ 2 / a := star_eq_div_of_dist hR ha
  have h_sb : star b = (R : ℂ) ^ 2 / b := star_eq_div_of_dist hR hb
  have h_sc : star c = (R : ℂ) ^ 2 / c := star_eq_div_of_dist hR hc
  have h_den1 : (omega - omega ^ 2) * (b * c + omega ^ 2 * c * a + omega * a * b) ≠ 0 :=
    mul_ne_zero omega_sub_omega_sq_ne_zero hden
  have h_A1 : eqVertex B C - A = -(a + omega * b + omega ^ 2 * c) := by
    dsimp only [eqVertex, a, b, c]
    have h_om : (1 : ℂ) + omega + omega ^ 2 = 0 := by rw [omega_sq]; ring
    linear_combination -O * h_om
  have h_den2 : star ((omega - omega ^ 2) * (b * c + omega ^ 2 * c * a + omega * a * b)) ≠ 0 :=
    star_ne_zero.mpr h_den1
  dsimp only [fermatPoint1]
  rw [h_A1]
  have h_F1_sub : O + (a ^ 2 * (c - b) + omega ^ 2 * b ^ 2 * (a - c) + omega * c ^ 2 * (b - a)) /
      ((omega - omega ^ 2) * (b * c + omega ^ 2 * c * a + omega * a * b)) - A =
      ((a ^ 2 * (c - b) + omega ^ 2 * b ^ 2 * (a - c) + omega * c ^ 2 * (b - a)) -
        a * ((omega - omega ^ 2) * (b * c + omega ^ 2 * c * a + omega * a * b))) /
      ((omega - omega ^ 2) * (b * c + omega ^ 2 * c * a + omega * a * b)) := by
    have hOA : O - A = -a := by simp [a]
    rw [add_sub_right_comm, hOA, neg_add_eq_sub, div_sub' h_den1]
    ring
  have h_num_eo : a ^ 2 * (c - b) + omega ^ 2 * b ^ 2 * (a - c) + omega * c ^ 2 * (b - a) =
      evalOmega (a ^ 2 * (c - b) - b ^ 2 * (a - c)) (c ^ 2 * (b - a) - b ^ 2 * (a - c)) := by
    dsimp only [evalOmega]; rw [omega_sq]; ring
  have h_den_eo : (omega - omega ^ 2) * (b * c + omega ^ 2 * c * a + omega * a * b) =
      evalOmega ((b * c - c * a) - 2 * (a * b - c * a))
        (2 * (b * c - c * a) - (a * b - c * a)) := by
    dsimp only [evalOmega]; rw [omega_sq]; ring_nf; rw [omega_sq]; ring
  have h_A1_eo : -(a + omega * b + omega ^ 2 * c) = evalOmega (c - a) (c - b) := by
    dsimp only [evalOmega]; rw [omega_sq]; ring
  have h_snum_eo : star (a ^ 2 * (c - b) + omega ^ 2 * b ^ 2 * (a - c) + omega * c ^ 2 * (b - a)) =
      (R : ℂ) ^ 6 / (a ^ 2 * b ^ 2 * c ^ 2) *
        evalOmega (b * c * (b - c) - a * b * (a - b))
          (c * a * (c - a) - a * b * (a - b)) := by
    rw [h_num_eo, star_evalOmega]
    simp only [Complex.star_def, map_sub, map_mul, map_pow]
    simp only [← Complex.star_def, h_sa, h_sb, h_sc]
    dsimp only [evalOmega]
    field_simp
    ring
  have h_sden_eo : star ((omega - omega ^ 2) * (b * c + omega ^ 2 * c * a + omega * a * b)) =
      (R : ℂ) ^ 4 / (a * b * c) * evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c)) := by
    rw [h_den_eo, star_evalOmega]
    simp only [Complex.star_def, map_sub, map_mul, map_ofNat]
    simp only [← Complex.star_def, h_sa, h_sb, h_sc]
    dsimp only [evalOmega]
    field_simp
    ring
  have h_sA1_eo : star (-(a + omega * b + omega ^ 2 * c)) =
      (R : ℂ) ^ 2 / (a * b * c) * evalOmega (a * c - b * c) (a * c - a * b) := by
    rw [h_A1_eo, star_evalOmega]
    simp only [Complex.star_def, map_sub]
    simp only [← Complex.star_def, h_sa, h_sb, h_sc]
    dsimp only [evalOmega]
    field_simp
    ring
  have h_sa_eo : star a = (R : ℂ) ^ 2 / a := h_sa
  rw [h_F1_sub]
  rw [star_div₀, star_sub _ (a * _), star_mul a]
  rw [h_snum_eo, h_sden_eo, h_sA1_eo, h_sa_eo, h_num_eo, h_den_eo, h_A1_eo]
  have h_a_eo : a = evalOmega a 0 := by dsimp only [evalOmega]; ring
  have h_lhs : (evalOmega (a ^ 2 * (c - b) - b ^ 2 * (a - c)) (c ^ 2 * (b - a) - b ^ 2 * (a - c)) -
      a * evalOmega ((b * c - c * a) - 2 * (a * b - c * a)) (2 * (b * c - c * a) - (a * b - c * a))) *
      evalOmega (a * c - b * c) (a * c - a * b) *
      evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c)) =
      (evalOmega (b * c * (b - c) - a * b * (a - b))
          (c * a * (c - a) - a * b * (a - b)) -
          b * c * evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c))) *
        evalOmega (c - a) (c - b) *
        evalOmega ((b * c - c * a) - 2 * (a * b - c * a)) (2 * (b * c - c * a) - (a * b - c * a)) := by
    have h_p := fermat_collinear_poly a b c
    simpa only [show evalOmega a 0 = a by dsimp only [evalOmega]; ring,
      show evalOmega (b * c) 0 = b * c by dsimp only [evalOmega]; ring] using h_p
  have h_den1' : evalOmega ((b * c - c * a) - 2 * (a * b - c * a))
      (2 * (b * c - c * a) - (a * b - c * a)) ≠ 0 := by
    rw [← h_den_eo]; exact h_den1
  have h_sden1_eo_ne : evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c)) ≠ 0 := by
    intro h0
    have h0' : (R : ℂ) ^ 4 / (a * b * c) *
        evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c)) = 0 := by rw [h0, mul_zero]
    rw [← h_sden_eo] at h0'
    exact h_den2 h0'
  have h_coll_helper : ∀ (n₁ d₁ s₁ n₂ d₂ s₂ : ℂ),
      d₁ ≠ 0 → d₂ ≠ 0 →
      (n₁ - a * d₁) * s₁ * d₂ = (n₂ - b * c * d₂) * s₂ * d₁ →
      ((n₁ - a * d₁) / d₁) * ((R : ℂ) ^ 2 / (a * b * c) * s₁) =
        (((R : ℂ) ^ 6 / (a ^ 2 * b ^ 2 * c ^ 2) * n₂ -
          (R : ℂ) ^ 4 / (a * b * c) * d₂ * ((R : ℂ) ^ 2 / a)) /
          ((R : ℂ) ^ 4 / (a * b * c) * d₂)) * s₂ := by
    intro n₁ d₁ s₁ n₂ d₂ s₂ hd₁ hd₂ hp
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have habc : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha0 hb0) hc0
    have h_d2' : (R : ℂ) ^ 4 / (a * b * c) * d₂ ≠ 0 :=
      mul_ne_zero (div_ne_zero (pow_ne_zero 4 hR0) habc) hd₂
    rw [sub_div _ (_ * ((R : ℂ) ^ 2 / a)), mul_div_cancel_left₀ _ h_d2']
    have h_simp : ((R : ℂ) ^ 6 / (a ^ 2 * b ^ 2 * c ^ 2) * n₂) /
        ((R : ℂ) ^ 4 / (a * b * c) * d₂) - (R : ℂ) ^ 2 / a =
        (R : ℂ) ^ 2 / (a * b * c) * ((n₂ - b * c * d₂) / d₂) := by
      field_simp [hd₂, ha0, hb0, hc0, hR0]
    rw [h_simp]
    field_simp [hd₁, hd₂, habc]
    rw [hp]; ring
  exact h_coll_helper _ _ _ _ _ _ h_den1' h_sden1_eo_ne h_lhs

private lemma lester_poly_identity (a b c : ℂ) :
    evalOmega (b * c * (b - c) - a * b * (a - b))
      (c * a * (c - a) - a * b * (a - b)) *
    (2 * evalOmega (b * c * (b - c) - c * a * (c - a))
        (a * b * (a - b) - c * a * (c - a)) -
      evalOmega (b * c + c * a + a * b) 0 *
        evalOmega ((a - b) - 2 * (c - b)) (2 * (a - b) - (c - b))) *
    (2 * evalOmega (a ^ 2 * (c - b) - b ^ 2 * (a - c)) (c ^ 2 * (b - a) - b ^ 2 * (a - c)) -
      evalOmega (a + b + c) 0 *
        evalOmega ((b * c - c * a) - 2 * (a * b - c * a))
          (2 * (b * c - c * a) - (a * b - c * a))) *
    evalOmega (a ^ 2 * (c - b) - c ^ 2 * (b - a)) (b ^ 2 * (a - c) - c ^ 2 * (b - a)) =
    evalOmega (a ^ 2 * (c - b) - b ^ 2 * (a - c)) (c ^ 2 * (b - a) - b ^ 2 * (a - c)) *
    (2 * evalOmega (a ^ 2 * (c - b) - c ^ 2 * (b - a)) (b ^ 2 * (a - c) - c ^ 2 * (b - a)) -
      evalOmega (a + b + c) 0 *
        evalOmega (-(b * c - a * b) + 2 * (c * a - a * b))
          (-2 * (b * c - a * b) + (c * a - a * b))) *
    (2 * evalOmega (b * c * (b - c) - a * b * (a - b))
        (c * a * (c - a) - a * b * (a - b)) -
      evalOmega (b * c + c * a + a * b) 0 *
        evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c))) *
    evalOmega (b * c * (b - c) - c * a * (c - a))
      (a * b * (a - b) - c * a * (c - a)) := by
  simp only [evalOmega_two_mul, evalOmega_mul, evalOmega_sub]
  congr 1
  · ring
  · ring

/-- **Lester's theorem (cross-ratio form)**: for any triangle `A B C` with circumcenter `O`
at radius `R > 0`, nine-point center `N`, and Fermat-Torricelli points `F₁, F₂`,
whenever `F₁ ≠ N` and `F₂ ≠ O` (and the Fermat denominators are nonzero, e.g. for any
non-equilateral triangle), the complex cross-ratio `(F₁ - O) * (F₂ - N) / ((F₁ - N) * (F₂ - O))`
is real (has imaginary part `0`). -/
theorem lester_cross_ratio_real {A B C O : ℂ} {R : ℝ} (hR : 0 < R)
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R)
    (hden1 : (B - O) * (C - O) + omega ^ 2 * (C - O) * (A - O) +
      omega * (A - O) * (B - O) ≠ 0)
    (hden2 : (B - O) * (C - O) + omega * (C - O) * (A - O) +
      omega ^ 2 * (A - O) * (B - O) ≠ 0)
    (hFN : fermatPoint1 A B C O ≠ ninePointCenter A B C O)
    (hFO : fermatPoint2 A B C O ≠ O) :
    (((fermatPoint1 A B C O - O) * (fermatPoint2 A B C O - ninePointCenter A B C O)) /
      ((fermatPoint1 A B C O - ninePointCenter A B C O) * (fermatPoint2 A B C O - O))).im = 0 := by
  set a := A - O
  set b := B - O
  set c := C - O
  have ha : ‖a‖ = R := by simpa [a, dist_eq_norm] using hA
  have hb : ‖b‖ = R := by simpa [b, dist_eq_norm] using hB
  have hc : ‖c‖ = R := by simpa [c, dist_eq_norm] using hC
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact hR.ne')
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact hR.ne')
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact hR.ne')
  have h_sa : star a = (R : ℂ) ^ 2 / a := star_eq_div_of_dist hR ha
  have h_sb : star b = (R : ℂ) ^ 2 / b := star_eq_div_of_dist hR hb
  have h_sc : star c = (R : ℂ) ^ 2 / c := star_eq_div_of_dist hR hc
  set N := ninePointCenter A B C O
  set F₁ := fermatPoint1 A B C O
  set F₂ := fermatPoint2 A B C O
  set z : ℂ := ((F₁ - O) * (F₂ - N)) / ((F₁ - N) * (F₂ - O))
  suffices h_real : star z = z by
    have h_im := congrArg Complex.im h_real
    rw [Complex.star_def, Complex.conj_im] at h_im
    linarith
  have h_denom_ne : (F₁ - N) * (F₂ - O) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hFN) (sub_ne_zero.mpr hFO)
  have h_D1 : (omega - omega ^ 2) * (b * c + omega ^ 2 * c * a + omega * a * b) ≠ 0 :=
    mul_ne_zero omega_sub_omega_sq_ne_zero hden1
  have h_D2 : (omega ^ 2 - omega) * (b * c + omega * c * a + omega ^ 2 * a * b) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr omega_sub_omega_sq_ne_zero |>.symm |> fun h => by
      intro h0; apply omega_sub_omega_sq_ne_zero; linear_combination -h0) hden2
  have hN_sub : N - O = (a + b + c) / 2 := by
    dsimp only [N, ninePointCenter, a, b, c]
    ring
  have hF1_sub : F₁ - O =
      (a ^ 2 * (c - b) + omega ^ 2 * b ^ 2 * (a - c) + omega * c ^ 2 * (b - a)) /
        ((omega - omega ^ 2) * (b * c + omega ^ 2 * c * a + omega * a * b)) := by
    dsimp only [F₁, fermatPoint1, a, b, c]; ring
  have hF2_sub : F₂ - O =
      (a ^ 2 * (c - b) + omega * b ^ 2 * (a - c) + omega ^ 2 * c ^ 2 * (b - a)) /
        ((omega ^ 2 - omega) * (b * c + omega * c * a + omega ^ 2 * a * b)) := by
    dsimp only [F₂, fermatPoint2, a, b, c]; ring
  have hF1_N : F₁ - N = (F₁ - O) - (N - O) := by ring
  have hF2_N : F₂ - N = (F₂ - O) - (N - O) := by ring
  have hN_eo : a + b + c = evalOmega (a + b + c) 0 := by dsimp only [evalOmega]; ring
  have hN1_eo : a ^ 2 * (c - b) + omega ^ 2 * b ^ 2 * (a - c) + omega * c ^ 2 * (b - a) =
      evalOmega (a ^ 2 * (c - b) - b ^ 2 * (a - c)) (c ^ 2 * (b - a) - b ^ 2 * (a - c)) := by
    dsimp only [evalOmega]; rw [omega_sq]; ring
  have hD1_eo : (omega - omega ^ 2) * (b * c + omega ^ 2 * c * a + omega * a * b) =
      evalOmega ((b * c - c * a) - 2 * (a * b - c * a))
        (2 * (b * c - c * a) - (a * b - c * a)) := by
    dsimp only [evalOmega]; rw [omega_sq]; ring_nf; rw [omega_sq]; ring
  have hN2_eo : a ^ 2 * (c - b) + omega * b ^ 2 * (a - c) + omega ^ 2 * c ^ 2 * (b - a) =
      evalOmega (a ^ 2 * (c - b) - c ^ 2 * (b - a)) (b ^ 2 * (a - c) - c ^ 2 * (b - a)) := by
    dsimp only [evalOmega]; rw [omega_sq]; ring
  have hD2_eo : (omega ^ 2 - omega) * (b * c + omega * c * a + omega ^ 2 * a * b) =
      evalOmega (-(b * c - a * b) + 2 * (c * a - a * b))
        (-2 * (b * c - a * b) + (c * a - a * b)) := by
    dsimp only [evalOmega]; rw [omega_sq]; ring_nf; rw [omega_sq]; ring
  have h_sD1_eq : star ((omega - omega ^ 2) * (b * c + omega ^ 2 * c * a + omega * a * b)) =
      (R : ℂ) ^ 4 / (a * b * c) * evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c)) := by
    rw [hD1_eo, star_evalOmega]
    simp only [Complex.star_def, map_sub, map_mul, map_ofNat]
    simp only [← Complex.star_def, h_sa, h_sb, h_sc]
    dsimp only [evalOmega]
    field_simp; ring
  have h_sD2_eq : star ((omega ^ 2 - omega) * (b * c + omega * c * a + omega ^ 2 * a * b)) =
      (R : ℂ) ^ 4 / (a * b * c) * evalOmega ((a - b) - 2 * (c - b)) (2 * (a - b) - (c - b)) := by
    rw [hD2_eo, star_evalOmega]
    simp only [star_sub, star_add, star_neg, star_mul, star_ofNat, h_sa, h_sb, h_sc]
    dsimp only [evalOmega]
    field_simp; ring
  have h_sF1 : star (F₁ - O) = (R : ℂ) ^ 2 / (a * b * c) *
      (evalOmega (b * c * (b - c) - a * b * (a - b))
        (c * a * (c - a) - a * b * (a - b)) /
      evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c))) := by
    have h_sN1_eq : star (a ^ 2 * (c - b) + omega ^ 2 * b ^ 2 * (a - c) + omega * c ^ 2 * (b - a)) =
        (R : ℂ) ^ 6 / (a ^ 2 * b ^ 2 * c ^ 2) *
          evalOmega (b * c * (b - c) - a * b * (a - b)) (c * a * (c - a) - a * b * (a - b)) := by
      rw [hN1_eo, star_evalOmega]
      simp only [Complex.star_def, map_sub, map_mul, map_pow]
      simp only [← Complex.star_def, h_sa, h_sb, h_sc]
      dsimp only [evalOmega]
      field_simp; ring
    rw [hF1_sub, star_div₀, h_sN1_eq, h_sD1_eq]
    field_simp [ha0, hb0, hc0]
  have h_sF2 : star (F₂ - O) = (R : ℂ) ^ 2 / (a * b * c) *
      (evalOmega (b * c * (b - c) - c * a * (c - a))
        (a * b * (a - b) - c * a * (c - a)) /
      evalOmega ((a - b) - 2 * (c - b)) (2 * (a - b) - (c - b))) := by
    have h_sN2_eq : star (a ^ 2 * (c - b) + omega * b ^ 2 * (a - c) + omega ^ 2 * c ^ 2 * (b - a)) =
        (R : ℂ) ^ 6 / (a ^ 2 * b ^ 2 * c ^ 2) *
          evalOmega (b * c * (b - c) - c * a * (c - a)) (a * b * (a - b) - c * a * (c - a)) := by
      rw [hN2_eo, star_evalOmega]
      simp only [Complex.star_def, map_sub, map_mul, map_pow]
      simp only [← Complex.star_def, h_sa, h_sb, h_sc]
      dsimp only [evalOmega]
      field_simp; ring
    rw [hF2_sub, star_div₀, h_sN2_eq, h_sD2_eq]
    field_simp [ha0, hb0, hc0]
  have h_sN : star (N - O) = (R : ℂ) ^ 2 / (a * b * c) * ((b * c + c * a + a * b) / 2) := by
    rw [hN_sub]
    simp only [Complex.star_def, map_div₀, map_add, map_ofNat]
    simp only [← Complex.star_def, h_sa, h_sb, h_sc]
    field_simp
  have h_lhs_eq : star z =
      (evalOmega (b * c * (b - c) - a * b * (a - b))
          (c * a * (c - a) - a * b * (a - b)) /
        evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c)) *
      (evalOmega (b * c * (b - c) - c * a * (c - a))
          (a * b * (a - b) - c * a * (c - a)) /
        evalOmega ((a - b) - 2 * (c - b)) (2 * (a - b) - (c - b)) -
        (b * c + c * a + a * b) / 2)) /
      ((evalOmega (b * c * (b - c) - a * b * (a - b))
          (c * a * (c - a) - a * b * (a - b)) /
        evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c)) -
        (b * c + c * a + a * b) / 2) *
      (evalOmega (b * c * (b - c) - c * a * (c - a))
          (a * b * (a - b) - c * a * (c - a)) /
        evalOmega ((a - b) - 2 * (c - b)) (2 * (a - b) - (c - b)))) := by
    have hR0 : (R : ℂ) ^ 2 / (a * b * c) ≠ 0 := by
      apply div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hR.ne'))
      exact mul_ne_zero (mul_ne_zero ha0 hb0) hc0
    rw [show z = ((F₁ - O) * ((F₂ - O) - (N - O))) / (((F₁ - O) - (N - O)) * (F₂ - O)) by
      dsimp only [z]; rw [hF1_N, hF2_N]]
    rw [star_div₀, star_mul, star_mul, star_sub (F₁ - O), star_sub (F₂ - O), h_sF1, h_sF2, h_sN]
    field_simp [hR0]
  rw [h_lhs_eq]
  rw [show z = ((F₁ - O) * ((F₂ - O) - (N - O))) / (((F₁ - O) - (N - O)) * (F₂ - O)) by
    dsimp only [z]; rw [hF1_N, hF2_N]]
  rw [hF1_sub, hF2_sub, hN_sub, hN1_eo, hD1_eo, hN2_eo, hD2_eo]
  have h_sD1_ne : evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c)) ≠ 0 := by
    intro h0
    have h_sd : star ((omega - omega ^ 2) * (b * c + omega ^ 2 * c * a + omega * a * b)) = 0 := by
      rw [h_sD1_eq, h0, mul_zero]
    exact h_D1 (star_eq_zero.mp h_sd)
  have h_sD2_ne : evalOmega ((a - b) - 2 * (c - b)) (2 * (a - b) - (c - b)) ≠ 0 := by
    intro h0
    have h_sd : star ((omega ^ 2 - omega) * (b * c + omega * c * a + omega ^ 2 * a * b)) = 0 := by
      rw [h_sD2_eq, h0, mul_zero]
    exact h_D2 (star_eq_zero.mp h_sd)
  have h_D1_ne : evalOmega ((b * c - c * a) - 2 * (a * b - c * a))
      (2 * (b * c - c * a) - (a * b - c * a)) ≠ 0 := by
    rw [← hD1_eo]; exact h_D1
  have h_D2_ne : evalOmega (-(b * c - a * b) + 2 * (c * a - a * b))
      (-2 * (b * c - a * b) + (c * a - a * b)) ≠ 0 := by
    rw [← hD2_eo]; exact h_D2
  have h_sGN_ne :
      (evalOmega (b * c * (b - c) - a * b * (a - b))
          (c * a * (c - a) - a * b * (a - b)) /
        evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c)) -
        (b * c + c * a + a * b) / 2) *
      (evalOmega (b * c * (b - c) - c * a * (c - a))
          (a * b * (a - b) - c * a * (c - a)) /
        evalOmega ((a - b) - 2 * (c - b)) (2 * (a - b) - (c - b))) ≠ 0 := by
    intro h0
    have h_s_denom : star (((F₁ - O) - (N - O)) * (F₂ - O)) = 0 := by
      calc star (((F₁ - O) - (N - O)) * (F₂ - O))
          = ((R : ℂ) ^ 2 / (a * b * c)) ^ 2 *
              ((evalOmega (b * c * (b - c) - a * b * (a - b))
                  (c * a * (c - a) - a * b * (a - b)) /
                evalOmega ((c - a) + 2 * (b - c)) (2 * (c - a) + (b - c)) -
                (b * c + c * a + a * b) / 2) *
              (evalOmega (b * c * (b - c) - c * a * (c - a))
                  (a * b * (a - b) - c * a * (c - a)) /
                evalOmega ((a - b) - 2 * (c - b)) (2 * (a - b) - (c - b)))) := by
              rw [star_mul, star_sub (F₁ - O), h_sF1, h_sF2, h_sN]; ring
        _ = 0 := by rw [h0, mul_zero]
    have h_denom0 : ((F₁ - O) - (N - O)) * (F₂ - O) = 0 := star_eq_zero.mp h_s_denom
    rw [← hF1_N] at h_denom0
    exact h_denom_ne h_denom0
  have h_GN_ne :
      (evalOmega (a ^ 2 * (c - b) - b ^ 2 * (a - c)) (c ^ 2 * (b - a) - b ^ 2 * (a - c)) /
        evalOmega ((b * c - c * a) - 2 * (a * b - c * a))
          (2 * (b * c - c * a) - (a * b - c * a)) - (a + b + c) / 2) *
      (evalOmega (a ^ 2 * (c - b) - c ^ 2 * (b - a)) (b ^ 2 * (a - c) - c ^ 2 * (b - a)) /
        evalOmega (-(b * c - a * b) + 2 * (c * a - a * b))
          (-2 * (b * c - a * b) + (c * a - a * b))) ≠ 0 := by
    rw [← hN1_eo, ← hD1_eo, ← hN2_eo, ← hD2_eo, ← hF1_sub, ← hF2_sub, ← hN_sub, ← hF1_N]
    exact h_denom_ne
  have h_cr_helper : ∀ (n₁ d₁ n₂ d₂ m n₁' d₁' n₂' d₂' m' : ℂ),
      d₁ ≠ 0 → d₂ ≠ 0 → d₁' ≠ 0 → d₂' ≠ 0 →
      (n₁ / d₁ - m / 2) * (n₂ / d₂) ≠ 0 →
      (n₁' / d₁' - m' / 2) * (n₂' / d₂') ≠ 0 →
      (n₁ * (2 * n₂ - m * d₂) * (2 * n₁' - m' * d₁') * n₂' =
        n₁' * (2 * n₂' - m' * d₂') * (2 * n₁ - m * d₁) * n₂) →
      ((n₁ / d₁) * (n₂ / d₂ - m / 2)) / ((n₁ / d₁ - m / 2) * (n₂ / d₂)) =
        ((n₁' / d₁') * (n₂' / d₂' - m' / 2)) / ((n₁' / d₁' - m' / 2) * (n₂' / d₂')) := by
    intro n₁ d₁ n₂ d₂ m n₁' d₁' n₂' d₂' m' hd₁ hd₂ hd₁' hd₂' hden hden' hpoly
    rw [div_eq_div_iff hden hden']
    field_simp
    linear_combination hpoly
  refine h_cr_helper _ _ _ _ _ _ _ _ _ _ h_sD1_ne h_sD2_ne h_D1_ne h_D2_ne h_sGN_ne h_GN_ne ?_
  rw [show (b * c + c * a + a * b : ℂ) = evalOmega (b * c + c * a + a * b) 0 by
      dsimp only [evalOmega]; ring,
    show (a + b + c : ℂ) = evalOmega (a + b + c) 0 by dsimp only [evalOmega]; ring]
  exact lester_poly_identity a b c

private lemma concyclic_of_crossRatio_real_zero {u v s : ℂ}
    (h_noncol : (star u * v).im ≠ 0)
    (hvu : v ≠ u) (hs0 : s ≠ 0)
    (h_cr : ((v * (s - u)) / ((v - u) * s)).im = 0) :
    ∃ K : ℂ, ∃ r : ℝ, 0 < r ∧
      dist (0 : ℂ) K = r ∧ dist u K = r ∧ dist v K = r ∧ dist s K = r := by
  have hvu0 : v - u ≠ 0 := sub_ne_zero.mpr hvu
  have h_delta_ne : star u * v - u * star v ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    have h_conj : star (star u * v) = u * star v := by simp
    rw [← h_conj] at him
    simp only [Complex.star_def, sub_im, Complex.conj_im, Complex.zero_im] at him
    rw [← Complex.star_def] at him
    apply h_noncol
    linarith
  obtain ⟨w, hw⟩ : ∃ w : ℂ,
      w = ((‖u‖ : ℂ) ^ 2 * v - (‖v‖ : ℂ) ^ 2 * u) / (star u * v - u * star v) := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by
    intro h0
    rw [hw, div_eq_zero_iff] at h0
    rcases h0 with h_num | h_den
    · have h_mul : star u * ((‖u‖ : ℂ) ^ 2 * v - (‖v‖ : ℂ) ^ 2 * u) = 0 := by
        rw [h_num, mul_zero]
      have h_u2 : (‖u‖ : ℂ) ^ 2 ≠ 0 := by
        intro hu
        have hu0 : ‖u‖ = 0 := Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp hu)
        rw [norm_eq_zero] at hu0
        apply h_noncol
        simp [hu0]
      have h_uu : star u * u = (‖u‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj']
      have : (‖u‖ : ℂ) ^ 2 * (star u * v - (‖v‖ : ℂ) ^ 2) = 0 := by
        linear_combination h_mul + (‖v‖ : ℂ) ^ 2 * h_uu
      have h_sv : star u * v = (‖v‖ : ℂ) ^ 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h_u2)
      apply h_noncol
      rw [h_sv]
      simp [sq]
    · exact h_delta_ne h_den
  have h_sw : star w = ((‖v‖ : ℂ) ^ 2 * star u - (‖u‖ : ℂ) ^ 2 * star v) /
      (star u * v - u * star v) := by
    rw [hw, star_div₀, star_sub, star_mul, star_mul, star_pow, star_pow,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [← Complex.star_def]
    simp only [star_sub, star_mul, star_star]
    rw [div_eq_div_iff (by intro h; apply h_delta_ne; linear_combination -h) h_delta_ne]
    ring
  refine ⟨w, ‖w‖, norm_pos_iff.mpr hw0, ?_, ?_, ?_, ?_⟩
  · rw [dist_zero_left]
  · have h_eq_u : star u * w + u * star w = (‖u‖ : ℂ) ^ 2 := by
      rw [h_sw, hw]
      field_simp
      ring
    have h_ns : (‖u - w‖ : ℂ) ^ 2 = (‖w‖ : ℂ) ^ 2 := by
      rw [← Complex.mul_conj', ← Complex.mul_conj']
      have hu2 : (‖u‖ : ℂ) ^ 2 = u * star u := by rw [Complex.star_def, Complex.mul_conj']
      simp only [map_sub, ← Complex.star_def]
      rw [mul_sub, sub_mul, sub_mul, ← hu2, ← h_eq_u]; ring
    have h_ns_r : ‖u - w‖ ^ 2 = ‖w‖ ^ 2 := by exact_mod_cast h_ns
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (u - w)), ← Real.sqrt_sq (norm_nonneg w), h_ns_r]
  · have h_eq_v : star v * w + v * star w = (‖v‖ : ℂ) ^ 2 := by
      rw [h_sw, hw]
      have h_d : star u * v - u * star v ≠ 0 := h_delta_ne
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h_d]
      ring
    have h_ns : (‖v - w‖ : ℂ) ^ 2 = (‖w‖ : ℂ) ^ 2 := by
      rw [← Complex.mul_conj', ← Complex.mul_conj']
      have hv2 : (‖v‖ : ℂ) ^ 2 = v * star v := by rw [Complex.star_def, Complex.mul_conj']
      simp only [map_sub, ← Complex.star_def]
      rw [mul_sub, sub_mul, sub_mul, ← hv2, ← h_eq_v]; ring
    have h_ns_r : ‖v - w‖ ^ 2 = ‖w‖ ^ 2 := by exact_mod_cast h_ns
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (v - w)), ← Real.sqrt_sq (norm_nonneg w), h_ns_r]
  · have h_cr_real : star ((v * (s - u)) / ((v - u) * s)) = (v * (s - u)) / ((v - u) * s) := by
      rw [Complex.star_def]
      exact Complex.conj_eq_iff_im.mpr h_cr
    have h_denom_cr : (v - u) * s ≠ 0 := mul_ne_zero hvu0 hs0
    have h_star_denom_cr : star ((v - u) * s) ≠ 0 := star_ne_zero.mpr h_denom_cr
    rw [star_div₀, div_eq_div_iff h_star_denom_cr h_denom_cr] at h_cr_real
    have h_eq_s : star s * w + s * star w = (‖s‖ : ℂ) ^ 2 := by
      rw [h_sw, hw]
      have hu2 : (‖u‖ : ℂ) ^ 2 = u * star u := by rw [Complex.star_def, Complex.mul_conj']
      have hv2 : (‖v‖ : ℂ) ^ 2 = v * star v := by rw [Complex.star_def, Complex.mul_conj']
      have hs2 : (‖s‖ : ℂ) ^ 2 = s * star s := by rw [Complex.star_def, Complex.mul_conj']
      rw [hu2, hv2, hs2]
      field_simp
      simp only [star_mul, star_sub] at h_cr_real
      linear_combination -h_cr_real
    have h_ns : (‖s - w‖ : ℂ) ^ 2 = (‖w‖ : ℂ) ^ 2 := by
      rw [← Complex.mul_conj', ← Complex.mul_conj']
      have hs2 : (‖s‖ : ℂ) ^ 2 = s * star s := by rw [Complex.star_def, Complex.mul_conj']
      simp only [map_sub, ← Complex.star_def]
      rw [mul_sub, sub_mul, sub_mul, ← hs2, ← h_eq_s]; ring
    have h_ns_r : ‖s - w‖ ^ 2 = ‖w‖ ^ 2 := by exact_mod_cast h_ns
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (s - w)), ← Real.sqrt_sq (norm_nonneg w), h_ns_r]

/-- **Concyclicity from real cross-ratio**: if `z₁, z₂, z₃` are non-collinear in `ℂ`, `z₄ ≠ z₁`,
`z₃ ≠ z₂`, and the cross-ratio `(z₃ - z₁) * (z₄ - z₂) / ((z₃ - z₂) * (z₄ - z₁))` is real,
then all four points lie on a common circle `(K, r)`. -/
theorem concyclic_of_crossRatio_real {z₁ z₂ z₃ z₄ : ℂ}
    (h_noncol : (star (z₂ - z₁) * (z₃ - z₁)).im ≠ 0)
    (h32 : z₃ ≠ z₂) (h41 : z₄ ≠ z₁)
    (h_cr : (((z₃ - z₁) * (z₄ - z₂)) / ((z₃ - z₂) * (z₄ - z₁))).im = 0) :
    ∃ K : ℂ, ∃ r : ℝ, 0 < r ∧
      dist z₁ K = r ∧ dist z₂ K = r ∧ dist z₃ K = r ∧ dist z₄ K = r := by
  have hvu : z₃ - z₁ ≠ z₂ - z₁ := fun h => h32 (sub_left_inj.mp h)
  have hs0 : z₄ - z₁ ≠ 0 := sub_ne_zero.mpr h41
  have h_cr' : (((z₃ - z₁) * ((z₄ - z₁) - (z₂ - z₁))) /
      (((z₃ - z₁) - (z₂ - z₁)) * (z₄ - z₁))).im = 0 := by
    simpa [sub_sub_sub_cancel_right] using h_cr
  obtain ⟨w, r, hr, h0, h1, h2, h3⟩ := concyclic_of_crossRatio_real_zero h_noncol hvu hs0 h_cr'
  refine ⟨z₁ + w, r, hr, ?_, ?_, ?_, ?_⟩
  · simpa [dist_eq_norm] using h0
  · simpa [dist_eq_norm, sub_add_eq_sub_sub] using h1
  · simpa [dist_eq_norm, sub_add_eq_sub_sub] using h2
  · simpa [dist_eq_norm, sub_add_eq_sub_sub] using h3

end LesterTheorem
