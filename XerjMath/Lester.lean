/-
Lester's theorem (1996): in any scalene (non-equilateral) triangle `ABC` in the complex plane,
the circumcenter `O`, the nine-point center `N`, and the two Fermat (isogonic) points `F₁, F₂`
lie on a common circle (the Lester circle).
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace Lester

/-- The primitive cube root of unity `ω = -1/2 + (√3 / 2) * i`. -/
noncomputable def omega : ℂ :=
  ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

/-- Three complex numbers `p, q, r` are collinear iff `((r - p) * star (q - p)).im = 0`. -/
def ComplexCollinear (p q r : ℂ) : Prop :=
  ((r - p) * star (q - p)).im = 0

/-- The nine-point center of a triangle `A, B, C` with circumcenter `O`:
`N = (A + B + C - O) / 2` (midpoint of `O` and the orthocenter `H = A + B + C - 2O`). -/
noncomputable def ninePointCenter (O A B C : ℂ) : ℂ :=
  (A + B + C - O) / 2

/-- `F` is a **first Fermat (isogonic) point** of triangle `A B C` if it lies on the three lines
joining `A, B, C` to the vertices `A' = -ω B - ω² C`, `B' = -ω C - ω² A`, `C' = -ω A - ω² B`
of the equilateral triangles erected on the sides. -/
def IsFirstFermatPoint (A B C F : ℂ) : Prop :=
  ComplexCollinear A (-omega * B - omega ^ 2 * C) F ∧
  ComplexCollinear B (-omega * C - omega ^ 2 * A) F ∧
  ComplexCollinear C (-omega * A - omega ^ 2 * B) F

/-- `F` is a **second Fermat (isogonic) point** of triangle `A B C` if it lies on the three lines
joining `A, B, C` to the opposite equilateral triangle vertices
`A'' = -ω² B - ω C`, `B'' = -ω² C - ω A`, `C'' = -ω² A - ω B`. -/
def IsSecondFermatPoint (A B C F : ℂ) : Prop :=
  ComplexCollinear A (-omega ^ 2 * B - omega * C) F ∧
  ComplexCollinear B (-omega ^ 2 * C - omega * A) F ∧
  ComplexCollinear C (-omega ^ 2 * A - omega * B) F

/-- Four points `z₁, z₂, z₃, z₄ : ℂ` are concyclic or collinear iff their cross-ratio is real:
`((z₁ - z₃) * (z₂ - z₄) * star ((z₁ - z₄) * (z₂ - z₃))).im = 0`. -/
def ConcyclicOrCollinear (z₁ z₂ z₃ z₄ : ℂ) : Prop :=
  ((z₁ - z₃) * (z₂ - z₄) * star ((z₁ - z₄) * (z₂ - z₃))).im = 0

end Lester

end

namespace Lester

private lemma omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  apply Complex.ext
  · simp [omega, sq, Complex.mul_re]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [omega, sq, Complex.mul_im]
    ring

private lemma omega_sq : omega ^ 2 = -omega - 1 := by
  linear_combination omega_sq_add_omega_add_one

private lemma omega_cube : omega ^ 3 = 1 := by
  linear_combination (omega - 1) * omega_sq_add_omega_add_one

private lemma star_omega : star omega = omega ^ 2 := by
  apply Complex.ext
  · simp [omega, sq, Complex.mul_re]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [omega, sq, Complex.mul_im]
    ring

private lemma star_omega_sq : star (omega ^ 2) = omega := by
  rw [star_pow, star_omega, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, omega_cube, one_mul,
    pow_one]

private lemma one_sub_omega_ne_zero : (1 : ℂ) - omega ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp [omega] at him

private lemma one_sub_omega_sq_ne_zero : (1 : ℂ) - omega ^ 2 ≠ 0 := by
  intro h
  have := congrArg star h
  simp only [star_sub, star_one, star_omega_sq, star_zero] at this
  exact one_sub_omega_ne_zero this

private lemma im_eq_zero_iff_eq_star (z : ℂ) : z.im = 0 ↔ z = star z := by
  constructor
  · intro h; apply Complex.ext <;> simp [h]
  · intro h; have := congrArg Complex.im h; simp at this; linarith

private lemma star_unit {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  have hmul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  exact eq_inv_of_mul_eq_one_right hmul

private lemma unit_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h; rw [h, norm_zero] at hz; norm_num at hz

/-- Explicit rational formula for the Fermat point of a unit-circle triangle `a, b, c`
with parameter `w` (`w = ω` gives `F₁`, `w = ω²` gives `F₂`). -/
private noncomputable def fermatNum (a b c w : ℂ) : ℂ :=
  w * (a ^ 2 * b + w ^ 2 * b ^ 2 * c + w * c ^ 2 * a) -
    (a * b ^ 2 + w ^ 2 * b * c ^ 2 + w * c * a ^ 2)

private noncomputable def fermatDen (a b c w : ℂ) : ℂ :=
  (1 - w ^ 2) * (b * c + w ^ 2 * c * a + w * a * b)

private noncomputable def fermatUnit (a b c w : ℂ) : ℂ :=
  fermatNum a b c w / fermatDen a b c w

private lemma fermatDen_ne_zero {a b c w : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hw : w ^ 2 + w + 1 = 0) (hw1 : 1 - w ^ 2 ≠ 0) (hw_star : star w = w ^ 2)
    (hne : a + w * b + w ^ 2 * c ≠ 0) :
    fermatDen a b c w ≠ 0 := by
  unfold fermatDen
  refine mul_ne_zero hw1 ?_
  intro h0
  have ha0 := unit_ne_zero ha
  have hb0 := unit_ne_zero hb
  have hc0 := unit_ne_zero hc
  have hstar : star (a + w * b + w ^ 2 * c) = (b * c + w ^ 2 * c * a + w * a * b) / (a * b * c) := by
    have hw2_star : star (w ^ 2) = w := by
      rw [star_pow, hw_star]; linear_combination (w ^ 2 - w) * hw
    simp only [star_add, star_mul', star_unit ha, star_unit hb, star_unit hc, hw_star, hw2_star]
    field_simp [ha0, hb0, hc0]
  rw [h0, zero_div] at hstar
  exact hne (by simpa using congrArg star hstar)

/-- Uniqueness + existence of the Fermat point on the unit circle for parameter `w` (`ω` or `ω²`). -/
private lemma fermatUnit_eq_of_collinear {a b c w F : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hw : w ^ 2 + w + 1 = 0) (hw1 : 1 - w ^ 2 ≠ 0) (hw_star : star w = w ^ 2)
    (hne : a + w * b + w ^ 2 * c ≠ 0)
    (hA : ComplexCollinear a (-w * b - w ^ 2 * c) F)
    (hB : ComplexCollinear b (-w * c - w ^ 2 * a) F) :
    F = fermatUnit a b c w := by
  have ha0 := unit_ne_zero ha
  have hb0 := unit_ne_zero hb
  have hc0 := unit_ne_zero hc
  have hw2_star : star (w ^ 2) = w := by
    rw [star_pow, hw_star]; linear_combination (w ^ 2 - w) * hw
  have hden := fermatDen_ne_zero ha hb hc hw hw1 hw_star hne
  -- Rewrite hA and hB using im = 0 ↔ z = star z
  unfold ComplexCollinear at hA hB
  rw [im_eq_zero_iff_eq_star] at hA hB
  rw [star_mul', star_involutive] at hA hB
  simp only [star_mul', star_sub, star_neg, star_unit ha, star_unit hb, star_unit hc,
    hw_star, hw2_star] at hA hB
  -- Multiply hA and hB by (a * b * c) to clear a⁻¹, b⁻¹, c⁻¹
  have hA' : a * b * c * ((F - a) * (-(w ^ 2 * b⁻¹) - w * c⁻¹ - a⁻¹)) =
      a * b * c * ((star F - a⁻¹) * (-w * b - w ^ 2 * c - a)) := by
    have hA1 : (F - a) * (-(w ^ 2 * b⁻¹) - w * c⁻¹ - a⁻¹) =
        (star F - a⁻¹) * (-w * b - w ^ 2 * c - a) := by
      linear_combination hA
    exact congrArg (a * b * c * ·) hA1
  have hB' : a * b * c * ((F - b) * (-(w ^ 2 * c⁻¹) - w * a⁻¹ - b⁻¹)) =
      a * b * c * ((star F - b⁻¹) * (-w * c - w ^ 2 * a - b)) := by
    have hB1 : (F - b) * (-(w ^ 2 * c⁻¹) - w * a⁻¹ - b⁻¹) =
        (star F - b⁻¹) * (-w * c - w ^ 2 * a - b) := by
      linear_combination hB
    exact congrArg (a * b * c * ·) hB1
  have hA_poly : (F - a) * (-(w ^ 2 * a * c) - w * a * b - b * c) =
      (a * b * c * star F - b * c) * (-w * b - w ^ 2 * c - a) := by
    have hL : a * b * c * ((F - a) * (-(w ^ 2 * b⁻¹) - w * c⁻¹ - a⁻¹)) =
        (F - a) * (-(w ^ 2 * a * c) - w * a * b - b * c) := by
      field_simp [ha0, hb0, hc0]
    have hR : a * b * c * ((star F - a⁻¹) * (-w * b - w ^ 2 * c - a)) =
        (a * b * c * star F - b * c) * (-w * b - w ^ 2 * c - a) := by
      field_simp [ha0, hb0, hc0]
    rw [← hL, ← hR]; exact hA'
  have hB_poly : (F - b) * (-(w ^ 2 * a * b) - w * b * c - a * c) =
      (a * b * c * star F - a * c) * (-w * c - w ^ 2 * a - b) := by
    have hL : a * b * c * ((F - b) * (-(w ^ 2 * c⁻¹) - w * a⁻¹ - b⁻¹)) =
        (F - b) * (-(w ^ 2 * a * b) - w * b * c - a * c) := by
      field_simp [ha0, hb0, hc0]
    have hR : a * b * c * ((star F - b⁻¹) * (-w * c - w ^ 2 * a - b)) =
        (a * b * c * star F - a * c) * (-w * c - w ^ 2 * a - b) := by
      field_simp [ha0, hb0, hc0]
    rw [← hL, ← hR]; exact hB'
  -- Eliminate star F: -hA_poly + w * hB_poly gives F * fermatDen = fermatNum (mod w^2 + w + 1)
  have hF_eq : F * fermatDen a b c w = fermatNum a b c w := by
    have hcomb : -((F - a) * (-(w ^ 2 * a * c) - w * a * b - b * c) -
        (a * b * c * star F - b * c) * (-w * b - w ^ 2 * c - a)) +
        w * ((F - b) * (-(w ^ 2 * a * b) - w * b * c - a * c) -
        (a * b * c * star F - a * c) * (-w * c - w ^ 2 * a - b)) = 0 := by
      rw [hA_poly, hB_poly]; ring
    have hw2 : w ^ 2 = -w - 1 := by linear_combination hw
    have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
    have hw4 : w ^ 4 = w := by linear_combination (w ^ 2 - w) * hw
    have hdiff : F * fermatDen a b c w - fermatNum a b c w =
        -((F - a) * (-(w ^ 2 * a * c) - w * a * b - b * c) -
          (a * b * c * star F - b * c) * (-w * b - w ^ 2 * c - a)) +
        w * ((F - b) * (-(w ^ 2 * a * b) - w * b * c - a * c) -
          (a * b * c * star F - a * c) * (-w * c - w ^ 2 * a - b)) := by
      unfold fermatDen fermatNum
      ring_nf
      simp only [hw4, hw3, hw2]
      ring
    exact sub_eq_zero.mp (hdiff.trans hcomb)
  exact eq_div_of_mul_eq hden hF_eq

/-- **Core algebraic identity of Lester's theorem** on the unit circle:
the cross-ratio of `0`, `(a + b + c)/2`, `F₁`, `F₂` is real! -/
private lemma lester_unit_core {a b c : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hne1 : a + omega * b + omega ^ 2 * c ≠ 0)
    (hne2 : a + omega ^ 2 * b + omega * c ≠ 0) :
    ConcyclicOrCollinear 0 ((a + b + c) / 2)
      (fermatUnit a b c omega) (fermatUnit a b c (omega ^ 2)) := by
  have ha0 := unit_ne_zero ha
  have hb0 := unit_ne_zero hb
  have hc0 := unit_ne_zero hc
  have hω := omega_sq_add_omega_add_one
  have hω2 : (omega ^ 2) ^ 2 + omega ^ 2 + 1 = 0 := by linear_combination (omega ^ 2 - omega + 1) * hω
  have hω2_1 : 1 - (omega ^ 2) ^ 2 ≠ 0 := by
    have : (1 : ℂ) - (omega ^ 2) ^ 2 = 1 - omega := by linear_combination -(omega ^ 2 - omega) * hω
    rw [this]; exact one_sub_omega_ne_zero
  have hst_ω2 : star (omega ^ 2) = (omega ^ 2) ^ 2 := by
    rw [star_omega_sq]; linear_combination -(omega ^ 2 - omega) * hω
  have hd1 : fermatDen a b c omega ≠ 0 :=
    fermatDen_ne_zero ha hb hc hω one_sub_omega_sq_ne_zero star_omega hne1
  have hd2 : fermatDen a b c (omega ^ 2) ≠ 0 :=
    fermatDen_ne_zero ha hb hc hω2 hω2_1 hst_ω2
      (by
        have : (omega ^ 2) ^ 2 = omega := by linear_combination (omega ^ 2 - omega) * hω
        simpa [this] using hne2)
  unfold ConcyclicOrCollinear
  rw [im_eq_zero_iff_eq_star]
  -- Let N₁, D₁ = fermatNum/Den at ω, and N₂, D₂ = fermatNum/Den at ω².
  -- Clear denominators D₁ * D₂ * star D₁ * star D₂ (which is real and nonzero).
  set N₁ := fermatNum a b c omega
  set D₁ := fermatDen a b c omega
  set N₂ := fermatNum a b c (omega ^ 2)
  set D₂ := fermatDen a b c (omega ^ 2)
  -- Express Z = P / (2 * D₁ * D₂ * star (2 * D₁ * D₂))
  let P : ℂ :=
    (-N₁) * ((a + b + c) * D₂ - 2 * N₂) * star ((-N₂) * ((a + b + c) * D₁ - 2 * N₁))
  have hZ : (0 - fermatUnit a b c omega) * ((a + b + c) / 2 - fermatUnit a b c (omega ^ 2)) *
      star ((0 - fermatUnit a b c (omega ^ 2)) * ((a + b + c) / 2 - fermatUnit a b c omega)) =
      P / ((2 * (D₁ * D₂)) * star (2 * (D₁ * D₂))) := by
    dsimp only [P, fermatUnit]
    have h1 : (0 - N₁ / D₁) * ((a + b + c) / 2 - N₂ / D₂) =
        (-N₁) * ((a + b + c) * D₂ - 2 * N₂) / (2 * (D₁ * D₂)) := by
      field_simp [hd1, hd2]; ring
    have h2 : (0 - N₂ / D₂) * ((a + b + c) / 2 - N₁ / D₁) =
        (-N₂) * ((a + b + c) * D₁ - 2 * N₁) / (2 * (D₁ * D₂)) := by
      field_simp [hd1, hd2]; ring
    rw [h1, h2, star_div₀]
    ring
  have hstar_den : star ((2 * (D₁ * D₂)) * star (2 * (D₁ * D₂))) =
      (2 * (D₁ * D₂)) * star (2 * (D₁ * D₂)) := by
    rw [star_mul', star_involutive, mul_comm]
  rw [hZ, star_div₀, hstar_den]
  congr 1
  -- Show P = star P via the remarkable identities M₁ = -(abc)² * star N₂ and M₂ = -(abc)² * star N₁!
  set M₁ := (a + b + c) * D₁ - 2 * N₁
  set M₂ := (a + b + c) * D₂ - 2 * N₂
  have hω3 : omega ^ 3 = 1 := omega_cube
  have hω4 : omega ^ 4 = omega := by linear_combination (omega ^ 2 - omega) * hω
  have hω6 : omega ^ 6 = 1 := by linear_combination (omega ^ 4 - omega ^ 3 + omega - 1) * hω
  have hω8 : omega ^ 8 = -omega - 1 := by
    linear_combination (omega ^ 6 - omega ^ 5 + omega ^ 3 - omega ^ 2 + 1) * hω
  have hN₁_lin : N₁ = (b * c ^ 2 + b ^ 2 * c - a * c ^ 2 - a * b ^ 2) +
      omega * (b * c ^ 2 - a * c ^ 2 - a ^ 2 * c + a ^ 2 * b) := by
    dsimp only [N₁, fermatNum]; ring_nf; simp only [hω3, omega_sq]; ring
  have hN₂_lin : N₂ = (b ^ 2 * c - a * b ^ 2 + a ^ 2 * c - a ^ 2 * b) +
      omega * (a * c ^ 2 + a ^ 2 * c - a ^ 2 * b - b * c ^ 2) := by
    dsimp only [N₂, fermatNum]; ring_nf; simp only [hω6, hω4, omega_sq]; ring
  have hM₁_lin : M₁ = (a * c ^ 2 + a * b ^ 2 - a ^ 2 * c - a ^ 2 * b) +
      omega * (-b * c ^ 2 + b ^ 2 * c + a * b ^ 2 - a ^ 2 * b) := by
    dsimp only [M₁, D₁, N₁, fermatDen, fermatNum]; ring_nf; simp only [hω4, hω3, omega_sq]; ring
  have hM₂_lin : M₂ = (b * c ^ 2 - b ^ 2 * c + a * c ^ 2 - a ^ 2 * c) +
      omega * (b * c ^ 2 - b ^ 2 * c - a * b ^ 2 + a ^ 2 * b) := by
    dsimp only [M₂, D₂, N₂, fermatDen, fermatNum]; ring_nf
    simp only [hω8, hω6, hω4, omega_sq]; ring
  have hstar_lin : ∀ (X Y : ℂ),
      (a * b * c) ^ 2 * star (X + omega * Y) =
        (a * b * c) ^ 2 * star X + (-omega - 1) * ((a * b * c) ^ 2 * star Y) := fun X Y => by
    simp only [star_add, star_mul', star_omega, omega_sq]; ring
  have hst_a2b : (a * b * c) ^ 2 * star (a ^ 2 * b) = b * c ^ 2 := by
    simp only [star_mul', star_pow, star_unit ha, star_unit hb]; field_simp [ha0, hb0, hc0]
  have hst_b2c : (a * b * c) ^ 2 * star (b ^ 2 * c) = c * a ^ 2 := by
    simp only [star_mul', star_pow, star_unit hb, star_unit hc]; field_simp [ha0, hb0, hc0]
  have hst_ac2 : (a * b * c) ^ 2 * star (a * c ^ 2) = a * b ^ 2 := by
    simp only [star_mul', star_pow, star_unit ha, star_unit hc]; field_simp [ha0, hb0, hc0]
  have hst_ab2 : (a * b * c) ^ 2 * star (a * b ^ 2) = c ^ 2 * a := by
    simp only [star_mul', star_pow, star_unit ha, star_unit hb]; field_simp [ha0, hb0, hc0]
  have hst_bc2 : (a * b * c) ^ 2 * star (b * c ^ 2) = a ^ 2 * b := by
    simp only [star_mul', star_pow, star_unit hb, star_unit hc]; field_simp [ha0, hb0, hc0]
  have hst_a2c : (a * b * c) ^ 2 * star (a ^ 2 * c) = b ^ 2 * c := by
    simp only [star_mul', star_pow, star_unit ha, star_unit hc]; field_simp [ha0, hb0, hc0]
  have hM₂_eq : M₂ = -((a * b * c) ^ 2 * star N₁) := by
    rw [hM₂_lin, hN₁_lin, hstar_lin]
    simp only [star_sub, star_add, mul_sub, mul_add, hst_a2b, hst_b2c, hst_ac2, hst_ab2, hst_bc2, hst_a2c]
    ring
  have hM₁_eq : M₁ = -((a * b * c) ^ 2 * star N₂) := by
    rw [hM₁_lin, hN₂_lin, hstar_lin]
    simp only [star_sub, star_add, mul_sub, mul_add,
      hst_a2b, hst_b2c, hst_ac2, hst_ab2, hst_bc2, hst_a2c]
    ring
  have hP_real : P = ((a * b * c) ^ 2 * star ((a * b * c) ^ 2)) * (N₁ * star N₁) * (N₂ * star N₂) := by
    change (-N₁) * M₂ * star ((-N₂) * M₁) = _
    rw [hM₂_eq, hM₁_eq]
    simp only [star_mul', star_neg, star_star]
    ring
  rw [hP_real]
  simp only [star_mul', star_star]
  ring

/-- Affine invariance of `ComplexCollinear`. -/
private lemma complexCollinear_affine {O p q r : ℂ} {R : ℝ} (hR : 0 < R) :
    ComplexCollinear p q r ↔ ComplexCollinear ((p - O) / R) ((q - O) / R) ((r - O) / R) := by
  unfold ComplexCollinear
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  have hmul : ((r - O) / R - (p - O) / R) * star ((q - O) / R - (p - O) / R) =
      (((R : ℝ) ^ 2)⁻¹ : ℝ) * ((r - p) * star (q - p)) := by
    have h1 : (r - O) / (R : ℂ) - (p - O) / (R : ℂ) = (r - p) / (R : ℂ) := by ring
    have h2 : (q - O) / (R : ℂ) - (p - O) / (R : ℂ) = (q - p) / (R : ℂ) := by ring
    rw [h1, h2, star_div₀, Complex.star_def, Complex.conj_ofReal]
    push_cast
    field_simp [hR0]
  have him : ∀ (r : ℝ) (z : ℂ), (↑r * z).im = r * z.im := fun r z => by
    simp [Complex.mul_im]
  rw [hmul, him]
  have hpos : (0 : ℝ) < ((R ^ 2)⁻¹ : ℝ) := inv_pos.mpr (sq_pos_of_pos hR)
  exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.mp h).resolve_left (ne_of_gt hpos)⟩

/-- Affine invariance of `ConcyclicOrCollinear`. -/
private lemma concyclicOrCollinear_affine {O z₁ z₂ z₃ z₄ : ℂ} {R : ℝ} (hR : 0 < R) :
    ConcyclicOrCollinear z₁ z₂ z₃ z₄ ↔
      ConcyclicOrCollinear ((z₁ - O) / R) ((z₂ - O) / R) ((z₃ - O) / R) ((z₄ - O) / R) := by
  unfold ConcyclicOrCollinear
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  have hmul :
      (((z₁ - O) / R - (z₃ - O) / R) * ((z₂ - O) / R - (z₄ - O) / R) *
        star (((z₁ - O) / R - (z₄ - O) / R) * ((z₂ - O) / R - (z₃ - O) / R))) =
      (((R : ℝ) ^ 4)⁻¹ : ℝ) * ((z₁ - z₃) * (z₂ - z₄) * star ((z₁ - z₄) * (z₂ - z₃))) := by
    have h1 : (z₁ - O) / (R : ℂ) - (z₃ - O) / (R : ℂ) = (z₁ - z₃) / (R : ℂ) := by ring
    have h2 : (z₂ - O) / (R : ℂ) - (z₄ - O) / (R : ℂ) = (z₂ - z₄) / (R : ℂ) := by ring
    have h3 : (z₁ - O) / (R : ℂ) - (z₄ - O) / (R : ℂ) = (z₁ - z₄) / (R : ℂ) := by ring
    have h4 : (z₂ - O) / (R : ℂ) - (z₃ - O) / (R : ℂ) = (z₂ - z₃) / (R : ℂ) := by ring
    rw [h1, h2, h3, h4, star_mul', star_div₀, star_div₀, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    push_cast
    field_simp [hR0]
  have him : ∀ (r : ℝ) (z : ℂ), (↑r * z).im = r * z.im := fun r z => by
    simp [Complex.mul_im]
  rw [hmul, him]
  have hpos : (0 : ℝ) < ((R ^ 4)⁻¹ : ℝ) := inv_pos.mpr (pow_pos hR 4)
  exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.mp h).resolve_left (ne_of_gt hpos)⟩

end Lester

public section

namespace Lester

/-- **Lester's theorem (unit circle form)**: for any non-equilateral triangle `a, b, c` on the
unit circle (`‖a‖ = ‖b‖ = ‖c‖ = 1`, `a + ω b + ω² c ≠ 0`, `a + ω² b + ω c ≠ 0`), the
circumcenter `0`, the nine-point center `(a + b + c) / 2`, and the two Fermat points `F₁, F₂`
are concyclic (their complex cross-ratio is real). -/
theorem lester_theorem_unit {a b c F₁ F₂ : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hne1 : a + omega * b + omega ^ 2 * c ≠ 0)
    (hne2 : a + omega ^ 2 * b + omega * c ≠ 0)
    (hF₁ : IsFirstFermatPoint a b c F₁)
    (hF₂ : IsSecondFermatPoint a b c F₂) :
    ConcyclicOrCollinear 0 ((a + b + c) / 2) F₁ F₂ := by
  have hω := omega_sq_add_omega_add_one
  have hω2 : (omega ^ 2) ^ 2 + omega ^ 2 + 1 = 0 := by linear_combination (omega ^ 2 - omega + 1) * hω
  have hω2_1 : 1 - (omega ^ 2) ^ 2 ≠ 0 := by
    have : (1 : ℂ) - (omega ^ 2) ^ 2 = 1 - omega := by linear_combination -(omega ^ 2 - omega) * hω
    rw [this]; exact one_sub_omega_ne_zero
  have hst_ω2 : star (omega ^ 2) = (omega ^ 2) ^ 2 := by
    rw [star_omega_sq]; linear_combination -(omega ^ 2 - omega) * hω
  have hF₁_eq : F₁ = fermatUnit a b c omega :=
    fermatUnit_eq_of_collinear ha hb hc hω one_sub_omega_sq_ne_zero star_omega hne1 hF₁.1 hF₁.2.1
  have hF₂_eq : F₂ = fermatUnit a b c (omega ^ 2) := by
    have hpow : (omega ^ 2) ^ 2 = omega := by linear_combination (omega ^ 2 - omega) * hω
    exact fermatUnit_eq_of_collinear ha hb hc hω2 hω2_1 hst_ω2
      (by simpa [hpow] using hne2)
      (by simpa [hpow] using hF₂.1) (by simpa [hpow] using hF₂.2.1)
  rw [hF₁_eq, hF₂_eq]
  exact lester_unit_core ha hb hc hne1 hne2

/-- **Lester's theorem (1996, general circle form)**: for any non-equilateral triangle `A, B, C`
with circumcenter `O` and circumradius `R > 0`, the circumcenter `O`, the nine-point center
`N = (A + B + C - O) / 2`, and the two Fermat (isogonic) points `F₁, F₂` are concyclic
(their complex cross-ratio is real). -/
theorem lester_theorem {O A B C F₁ F₂ : ℂ} {R : ℝ} (hR : 0 < R)
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R)
    (hne1 : A + omega * B + omega ^ 2 * C ≠ 0)
    (hne2 : A + omega ^ 2 * B + omega * C ≠ 0)
    (hF₁ : IsFirstFermatPoint A B C F₁)
    (hF₂ : IsSecondFermatPoint A B C F₂) :
    ConcyclicOrCollinear O (ninePointCenter O A B C) F₁ F₂ := by
  let a : ℂ := (A - O) / R
  let b : ℂ := (B - O) / R
  let c : ℂ := (C - O) / R
  let f₁ : ℂ := (F₁ - O) / R
  let f₂ : ℂ := (F₂ - O) / R
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  have ha : ‖a‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR),
      ← dist_eq_norm, hA, div_self (ne_of_gt hR)]
  have hb : ‖b‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR),
      ← dist_eq_norm, hB, div_self (ne_of_gt hR)]
  have hc : ‖c‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR),
      ← dist_eq_norm, hC, div_self (ne_of_gt hR)]
  have hω := omega_sq_add_omega_add_one
  have hne1' : a + omega * b + omega ^ 2 * c ≠ 0 := by
    have : a + omega * b + omega ^ 2 * c = (A + omega * B + omega ^ 2 * C) / R := by
      dsimp only [a, b, c]; field_simp [hR0]; linear_combination -O * hω
    rw [this]; exact div_ne_zero hne1 hR0
  have hne2' : a + omega ^ 2 * b + omega * c ≠ 0 := by
    have : a + omega ^ 2 * b + omega * c = (A + omega ^ 2 * B + omega * C) / R := by
      dsimp only [a, b, c]; field_simp [hR0]; linear_combination -O * hω
    rw [this]; exact div_ne_zero hne2 hR0
  have hshift1 : ∀ P Q : ℂ, (-omega * P - omega ^ 2 * Q - O) / (R : ℂ) =
      -omega * ((P - O) / R) - omega ^ 2 * ((Q - O) / R) := fun P Q => by
    field_simp [hR0]; linear_combination -O * hω
  have hshift2 : ∀ P Q : ℂ, (-omega ^ 2 * P - omega * Q - O) / (R : ℂ) =
      -omega ^ 2 * ((P - O) / R) - omega * ((Q - O) / R) := fun P Q => by
    field_simp [hR0]; linear_combination -O * hω
  have hf₁ : IsFirstFermatPoint a b c f₁ := by
    refine ⟨?_, ?_, ?_⟩
    · have := (complexCollinear_affine (O := O) hR).mp hF₁.1
      rwa [hshift1] at this
    · have := (complexCollinear_affine (O := O) hR).mp hF₁.2.1
      rwa [hshift1] at this
    · have := (complexCollinear_affine (O := O) hR).mp hF₁.2.2
      rwa [hshift1] at this
  have hf₂ : IsSecondFermatPoint a b c f₂ := by
    refine ⟨?_, ?_, ?_⟩
    · have := (complexCollinear_affine (O := O) hR).mp hF₂.1
      rwa [hshift2] at this
    · have := (complexCollinear_affine (O := O) hR).mp hF₂.2.1
      rwa [hshift2] at this
    · have := (complexCollinear_affine (O := O) hR).mp hF₂.2.2
      rwa [hshift2] at this
  rw [concyclicOrCollinear_affine (O := O) hR]
  have hO : (O - O) / (R : ℂ) = 0 := by simp
  have hN : (ninePointCenter O A B C - O) / (R : ℂ) = (a + b + c) / 2 := by
    dsimp only [ninePointCenter, a, b, c]
    field_simp [hR0]
    ring
  rw [hO, hN]
  exact lester_theorem_unit ha hb hc hne1' hne2' hf₁ hf₂

/-- **Equidistant circle characterization**: if four points `z₁, z₂, z₃, z₄ : ℂ` satisfy
`ConcyclicOrCollinear z₁ z₂ z₃ z₄` and `z₁, z₂, z₃` are non-collinear, then there exist a center
`C_L : ℂ` and radius `R_L : ℝ` with `dist z₁ C_L = R_L`, `dist z₂ C_L = R_L`, `dist z₃ C_L = R_L`,
and `dist z₄ C_L = R_L`. -/
theorem exists_circle_of_concyclic {z₁ z₂ z₃ z₄ : ℂ}
    (hconc : ConcyclicOrCollinear z₁ z₂ z₃ z₄)
    (hnc : ¬ ComplexCollinear z₁ z₂ z₃) :
    ∃ (C_L : ℂ) (R_L : ℝ),
      dist z₁ C_L = R_L ∧ dist z₂ C_L = R_L ∧ dist z₃ C_L = R_L ∧ dist z₄ C_L = R_L := by
  let u : ℂ := z₂ - z₁
  let v : ℂ := z₃ - z₁
  let w : ℂ := z₄ - z₁
  let d : ℂ := u * star v - star u * v
  have hd_ne : d ≠ 0 := by
    intro h
    apply hnc
    unfold ComplexCollinear
    rw [im_eq_zero_iff_eq_star]
    simp only [star_mul', star_star]
    linear_combination -h
  let c₀ : ℂ := (u * (v * star v) - v * (u * star u)) / d
  let C_L : ℂ := z₁ + c₀
  have hstar_d : star d = -d := by
    dsimp only [d]; simp only [star_sub, star_mul', star_star]; ring
  have hstar_c₀ : star c₀ = -(star u * (v * star v) - star v * (u * star u)) / d := by
    dsimp only [c₀]
    rw [star_div₀, hstar_d]
    simp only [star_sub, star_mul', star_star]
    field_simp [hd_ne]
  -- Helper: dist z C_L = dist z₁ C_L ↔ ‖z - z₁ - c₀‖² = ‖c₀‖²
  have hdist_iff : ∀ z : ℂ, dist z C_L = dist z₁ C_L ↔
      (z - z₁) * star (z - z₁) = (z - z₁) * star c₀ + star (z - z₁) * c₀ := by
    intro z
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have h1 : z - C_L = (z - z₁) - c₀ := by dsimp only [C_L]; ring
    have h2 : z₁ - C_L = -c₀ := by dsimp only [C_L]; ring
    rw [h1, h2, Complex.normSq_neg]
    constructor
    · intro heq
      have hc := congrArg (Complex.ofReal) heq
      rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.star_def] at hc
      rw [star_sub] at hc
      linear_combination hc
    · intro heq
      apply Complex.ofReal_injective
      rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.star_def]
      rw [star_sub]
      linear_combination heq
  refine ⟨C_L, dist z₁ C_L, rfl, ?_, ?_, ?_⟩
  · rw [hdist_iff z₂]
    change u * star u = u * star c₀ + star u * c₀
    rw [hstar_c₀]; dsimp only [c₀]
    field_simp [hd_ne]
    dsimp only [d]; ring
  · rw [hdist_iff z₃]
    change v * star v = v * star c₀ + star v * c₀
    rw [hstar_c₀]; dsimp only [c₀]
    field_simp [hd_ne]
    dsimp only [d]; ring
  · rw [hdist_iff z₄]
    change w * star w = w * star c₀ + star w * c₀
    unfold ConcyclicOrCollinear at hconc
    rw [im_eq_zero_iff_eq_star] at hconc
    have hcr : (-v) * (u - w) * star ((-w) * (u - v)) =
        star ((-v) * (u - w)) * ((-w) * (u - v)) := by
      have h1 : z₁ - z₃ = -v := by dsimp only [v]; ring
      have h2 : z₂ - z₄ = u - w := by dsimp only [u, w]; ring
      have h3 : z₁ - z₄ = -w := by dsimp only [w]; ring
      have h4 : z₂ - z₃ = u - v := by dsimp only [u, v]; ring
      rw [h1, h2, h3, h4] at hconc
      have hmul_st : star ((-v) * (u - w) * star ((-w) * (u - v))) =
          star ((-v) * (u - w)) * ((-w) * (u - v)) := by
        rw [star_mul', star_involutive, mul_comm]
      rw [hmul_st] at hconc
      exact hconc
    simp only [star_mul', star_sub, star_neg] at hcr
    rw [hstar_c₀]; dsimp only [c₀]
    field_simp [hd_ne]
    dsimp only [d]
    linear_combination hcr

end Lester

end
