module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pizza theorem

This file proves the Pizza theorem (`Q1809539` in the Xerj Math observatory / Mathlib 1000+ list)
for a disk of radius `R > 0` cut into `4 * n` (`n ≥ 2`) equal-angle slices through an arbitrary
interior point `P = (a, b)` with `a ^ 2 + b ^ 2 < R ^ 2`:

* `PizzaTheorem.rayLen`: polar chord ray length from `P = (a, b)` at angle `θ` to the boundary
  circle of radius `R`.
* `PizzaTheorem.rayLen_pos` and `PizzaTheorem.rayLen_on_circle`: verification that `rayLen > 0`
  and `(a + r cos θ, b + r sin θ)` lies on the circle of radius `R`.
* `PizzaTheorem.sectorArea`: polar sector area `(1 / 2) * ∫ θ in α..β, (rayLen R a b θ) ^ 2`.
* `PizzaTheorem.four_ray_sq_sum`: the 4-ray squared-length identity
  `r(θ)² + r(θ + π/2)² + r(θ + π)² + r(θ + 3π/2)² = 4 * R²`.
* `PizzaTheorem.two_n_ray_sq_sum`: the general `2 * n`-ray squared-length identity (`n ≥ 2`),
  `∑ k ∈ range (2 * n), r(θ + k * (π / n))² = 2 * n * R²`.
* `PizzaTheorem.pizza_theorem_8`: the classical 8-slice Pizza theorem (even-slice area =
  odd-slice area = `π * R² / 2`).
* `PizzaTheorem.pizza_theorem`: the general `4 * n`-slice Pizza theorem (`n ≥ 2`): for any
  starting angle `θ₀`, both the even-slice area sum and the odd-slice area sum equal `π * R² / 2`.
-/

open Real MeasureTheory intervalIntegral Finset

namespace PizzaTheorem

public section

/-- Polar ray length from an interior point `(a, b)` at angle `θ` to the circle of radius `R`
centered at the origin. -/
noncomputable def rayLen (R a b θ : ℝ) : ℝ :=
  -(a * Real.cos θ + b * Real.sin θ) +
    Real.sqrt (R ^ 2 - (-a * Real.sin θ + b * Real.cos θ) ^ 2)

/-- Area of the polar sector swept from angle `α` to `β` around `(a, b)` inside the disk of
radius `R`. -/
noncomputable def sectorArea (R a b α β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in α..β, rayLen R a b θ ^ 2

end

/-! ### Helper lemmas -/

private lemma rot_sq_sum (a b θ : ℝ) :
    (a * Real.cos θ + b * Real.sin θ) ^ 2 + (-a * Real.sin θ + b * Real.cos θ) ^ 2 =
      a ^ 2 + b ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq θ
  calc (a * Real.cos θ + b * Real.sin θ) ^ 2 + (-a * Real.sin θ + b * Real.cos θ) ^ 2
      = (a ^ 2 + b ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = a ^ 2 + b ^ 2 := by rw [hsc, mul_one]

private lemma radicand_pos {R a b : ℝ} (hP : a ^ 2 + b ^ 2 < R ^ 2) (θ : ℝ) :
    0 < R ^ 2 - (-a * Real.sin θ + b * Real.cos θ) ^ 2 := by
  have hrot := rot_sq_sum a b θ
  nlinarith [sq_nonneg (a * Real.cos θ + b * Real.sin θ)]

private lemma opposite_ray_sq_sum {R a b : ℝ} (hP : a ^ 2 + b ^ 2 < R ^ 2) (θ : ℝ) :
    rayLen R a b θ ^ 2 + rayLen R a b (θ + Real.pi) ^ 2 =
      2 * R ^ 2 + 2 * (a ^ 2 - b ^ 2) * Real.cos (2 * θ) +
        4 * a * b * Real.sin (2 * θ) := by
  have hrad : 0 ≤ R ^ 2 - (-a * Real.sin θ + b * Real.cos θ) ^ 2 :=
    (radicand_pos hP θ).le
  unfold rayLen
  rw [Real.cos_add_pi, Real.sin_add_pi]
  have hsq1 : (-a * -Real.sin θ + b * -Real.cos θ) ^ 2 =
      (-a * Real.sin θ + b * Real.cos θ) ^ 2 := by ring
  rw [hsq1]
  have hsqrt := Real.sq_sqrt hrad
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  rw [hcos2, hsin2]
  set s := Real.sqrt (R ^ 2 - (-a * Real.sin θ + b * Real.cos θ) ^ 2)
  calc (-(a * Real.cos θ + b * Real.sin θ) + s) ^ 2 +
        (-(a * -Real.cos θ + b * -Real.sin θ) + s) ^ 2
      = 2 * (a * Real.cos θ + b * Real.sin θ) ^ 2 + 2 * s ^ 2 := by ring
    _ = 2 * (a * Real.cos θ + b * Real.sin θ) ^ 2 +
        2 * (R ^ 2 - (-a * Real.sin θ + b * Real.cos θ) ^ 2) := by rw [hsqrt]
    _ = 2 * R ^ 2 + 2 * (a ^ 2 - b ^ 2) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
        4 * a * b * (2 * Real.sin θ * Real.cos θ) := by ring

private lemma sum_cos_sin_roots_of_unity {n : ℕ} (hn : 2 ≤ n) (φ : ℝ) :
    (∑ k ∈ Finset.range n, Real.cos (φ + (k : ℝ) * (2 * Real.pi / (n : ℝ)))) = 0 ∧
      (∑ k ∈ Finset.range n, Real.sin (φ + (k : ℝ) * (2 * Real.pi / (n : ℝ)))) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set α : ℝ := 2 * Real.pi / (n : ℝ)
  set ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hζ_ne : ζ ≠ 1 := by
    intro heq
    have hre : ζ.re = (1 : ℂ).re := congr_arg Complex.re heq
    simp only [ζ, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hα_pos : 0 < α := by positivity
    have hα_le : α ≤ Real.pi := by
      simp only [α]
      rw [div_le_iff₀ hn_pos]
      nlinarith [Real.pi_pos]
    have hlt : Real.cos α < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hα_pos.le, hα_le⟩ hα_pos
    rw [Real.cos_zero] at hlt
    linarith
  have hζ_pow : ζ ^ n = 1 := by
    simp only [ζ, ← Complex.exp_natCast_mul]
    have harg : (n : ℂ) * (Complex.I * (α : ℂ)) = (2 * Real.pi : ℂ) * Complex.I := by
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp only [α]
      push_cast
      field_simp
    rw [harg, Complex.exp_two_pi_mul_I]
  have hgeom : ∑ k ∈ Finset.range n, ζ ^ k = 0 := by
    have hmul : (∑ k ∈ Finset.range n, ζ ^ k) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζ_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
  have hsum_c : ∑ k ∈ Finset.range n,
      Complex.exp (Complex.I * ((φ + (k : ℝ) * α : ℝ) : ℂ)) = 0 := by
    have hterm : ∀ k : ℕ, Complex.exp (Complex.I * ((φ + (k : ℝ) * α : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (φ : ℂ)) * ζ ^ k := fun k => by
      simp only [ζ, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum, hgeom, mul_zero]
  constructor
  · have hre := congr_arg Complex.re hsum_c
    simp only [Complex.re_sum, Complex.zero_re, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re] at hre
    exact hre
  · have him := congr_arg Complex.im hsum_c
    simp only [Complex.im_sum, Complex.zero_im, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_im] at him
    exact him

private lemma continuous_rayLen_sq (R a b : ℝ) : Continuous (fun θ => rayLen R a b θ ^ 2) := by
  unfold rayLen
  fun_prop

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      convert IntervalIntegrable.sum s hfs using 1
      ext x; simp
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hsum_int, ih hfs]

public section

/-- The polar chord ray length from an interior point `(a, b)` (`a² + b² < R²`) to the circle of
radius `R` is strictly positive in every direction `θ`. -/
theorem rayLen_pos {R a b : ℝ} (hP : a ^ 2 + b ^ 2 < R ^ 2) (θ : ℝ) :
    0 < rayLen R a b θ := by
  unfold rayLen
  have hrot := rot_sq_sum a b θ
  have hlt : (a * Real.cos θ + b * Real.sin θ) ^ 2 <
      R ^ 2 - (-a * Real.sin θ + b * Real.cos θ) ^ 2 := by linarith
  have hsq : |a * Real.cos θ + b * Real.sin θ| <
      Real.sqrt (R ^ 2 - (-a * Real.sin θ + b * Real.cos θ) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith [le_abs_self (a * Real.cos θ + b * Real.sin θ)]

/-- The endpoint `(a + r cos θ, b + r sin θ)` at distance `r = rayLen R a b θ` lies on the
circle of radius `R` centered at the origin. -/
theorem rayLen_on_circle {R a b : ℝ} (hP : a ^ 2 + b ^ 2 < R ^ 2) (θ : ℝ) :
    (a + rayLen R a b θ * Real.cos θ) ^ 2 + (b + rayLen R a b θ * Real.sin θ) ^ 2 = R ^ 2 := by
  have hrad : 0 ≤ R ^ 2 - (-a * Real.sin θ + b * Real.cos θ) ^ 2 := (radicand_pos hP θ).le
  have hrot := rot_sq_sum a b θ
  have hsc := Real.sin_sq_add_cos_sq θ
  set r := rayLen R a b θ
  set u := a * Real.cos θ + b * Real.sin θ
  set v := -a * Real.sin θ + b * Real.cos θ
  have hru : r + u = Real.sqrt (R ^ 2 - v ^ 2) := by
    simp only [r, rayLen, u, v]; ring
  have hru_sq : (r + u) ^ 2 = R ^ 2 - v ^ 2 := by
    rw [hru, Real.sq_sqrt hrad]
  calc (a + r * Real.cos θ) ^ 2 + (b + r * Real.sin θ) ^ 2
      = (a ^ 2 + b ^ 2) + 2 * r * (a * Real.cos θ + b * Real.sin θ) +
          r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = (u ^ 2 + v ^ 2) + 2 * r * u + r ^ 2 * 1 := by rw [← hrot, hsc]
    _ = (r + u) ^ 2 + v ^ 2 := by ring
    _ = R ^ 2 := by linarith

/-- **4-ray squared-length identity**: for any interior point `(a, b)` of the disk of radius `R`
and any angle `θ`, the sum of squared ray lengths in the four orthogonal directions
`θ, θ + π/2, θ + π, θ + 3π/2` equals `4 * R²`. -/
theorem four_ray_sq_sum {R a b : ℝ} (hP : a ^ 2 + b ^ 2 < R ^ 2) (θ : ℝ) :
    rayLen R a b θ ^ 2 + rayLen R a b (θ + Real.pi / 2) ^ 2 +
      rayLen R a b (θ + Real.pi) ^ 2 + rayLen R a b (θ + 3 * Real.pi / 2) ^ 2 = 4 * R ^ 2 := by
  have h1 := opposite_ray_sq_sum hP θ
  have h2 := opposite_ray_sq_sum hP (θ + Real.pi / 2)
  have h3pi : θ + Real.pi / 2 + Real.pi = θ + 3 * Real.pi / 2 := by ring
  have h2th : 2 * (θ + Real.pi / 2) = 2 * θ + Real.pi := by ring
  rw [h3pi, h2th, Real.cos_add_pi, Real.sin_add_pi] at h2
  linarith

/-- **General `2 * n`-ray squared-length identity (`n ≥ 2`)**: for any interior point `(a, b)` of
the disk of radius `R` and any angle `θ`, the sum of squared ray lengths along `2 * n` equally
spaced directions `θ + k * (π / n)` equals `2 * n * R²`. -/
theorem two_n_ray_sq_sum {R a b : ℝ} (hP : a ^ 2 + b ^ 2 < R ^ 2) {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    ∑ k ∈ Finset.range (2 * n), rayLen R a b (θ + (k : ℝ) * (Real.pi / (n : ℝ))) ^ 2 =
      2 * (n : ℝ) * R ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [show 2 * n = n + n by omega, Finset.sum_range_add, ← Finset.sum_add_distrib]
  have hpair : ∀ k : ℕ,
      rayLen R a b (θ + (k : ℝ) * (Real.pi / (n : ℝ))) ^ 2 +
        rayLen R a b (θ + ((n + k : ℕ) : ℝ) * (Real.pi / (n : ℝ))) ^ 2 =
        2 * R ^ 2 +
          2 * (a ^ 2 - b ^ 2) * Real.cos (2 * θ + (k : ℝ) * (2 * Real.pi / (n : ℝ))) +
          4 * a * b * Real.sin (2 * θ + (k : ℝ) * (2 * Real.pi / (n : ℝ))) := fun k => by
    have hshift : θ + ((n + k : ℕ) : ℝ) * (Real.pi / (n : ℝ)) =
        (θ + (k : ℝ) * (Real.pi / (n : ℝ))) + Real.pi := by
      push_cast
      field_simp
      ring
    have harg : 2 * (θ + (k : ℝ) * (Real.pi / (n : ℝ))) =
        2 * θ + (k : ℝ) * (2 * Real.pi / (n : ℝ)) := by ring
    rw [hshift, opposite_ray_sq_sum hP, harg]
  simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum]
  obtain ⟨hcos, hsin⟩ := sum_cos_sin_roots_of_unity hn (2 * θ)
  rw [hcos, hsin]
  ring

/-- **General `4 * n`-slice Pizza theorem (`n ≥ 2`)**: cutting a disk of radius `R` through any
interior point `(a, b)` (`a² + b² < R²`) into `4 * n` equal-angle slices of angle `π / (2 * n)`
starting from any angle `θ₀`, both the sum of the even-indexed slice areas and the sum of the
odd-indexed slice areas equal half the area of the disk (`π * R² / 2`). -/
theorem pizza_theorem {R a b : ℝ} (hP : a ^ 2 + b ^ 2 < R ^ 2) {n : ℕ} (hn : 2 ≤ n) (θ₀ : ℝ) :
    (∑ k ∈ Finset.range (2 * n),
        sectorArea R a b (θ₀ + (2 * k : ℕ) * (Real.pi / (2 * (n : ℝ))))
          (θ₀ + (2 * k + 1 : ℕ) * (Real.pi / (2 * (n : ℝ))))) = Real.pi * R ^ 2 / 2 ∧
      (∑ k ∈ Finset.range (2 * n),
        sectorArea R a b (θ₀ + (2 * k + 1 : ℕ) * (Real.pi / (2 * (n : ℝ))))
          (θ₀ + (2 * k + 2 : ℕ) * (Real.pi / (2 * (n : ℝ))))) = Real.pi * R ^ 2 / 2 := by
  have heven : ∀ α₀ : ℝ,
      (∑ k ∈ Finset.range (2 * n),
        sectorArea R a b (α₀ + (2 * k : ℕ) * (Real.pi / (2 * (n : ℝ))))
          (α₀ + (2 * k + 1 : ℕ) * (Real.pi / (2 * (n : ℝ))))) = Real.pi * R ^ 2 / 2 := by
    intro α₀
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set δ : ℝ := Real.pi / (2 * (n : ℝ))
    have hshift : ∀ k : ℕ,
        sectorArea R a b (α₀ + (2 * k : ℕ) * δ) (α₀ + (2 * k + 1 : ℕ) * δ) =
          (1 / 2 : ℝ) * ∫ θ in α₀..(α₀ + δ),
            rayLen R a b (θ + (k : ℝ) * (Real.pi / (n : ℝ))) ^ 2 := fun k => by
      unfold sectorArea
      congr 1
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun θ => rayLen R a b θ ^ 2) ((k : ℝ) * (Real.pi / (n : ℝ)))
        (a := α₀) (b := α₀ + δ)
      have ha : α₀ + (k : ℝ) * (Real.pi / (n : ℝ)) = α₀ + (2 * k : ℕ) * δ := by
        simp only [δ]; push_cast; field_simp
      have hb : α₀ + δ + (k : ℝ) * (Real.pi / (n : ℝ)) = α₀ + (2 * k + 1 : ℕ) * δ := by
        simp only [δ]; push_cast; field_simp; ring
      rw [ha, hb] at hcomp
      exact hcomp.symm
    simp_rw [hshift, ← Finset.mul_sum]
    have hint : ∀ k ∈ Finset.range (2 * n),
        IntervalIntegrable (fun θ => rayLen R a b (θ + (k : ℝ) * (Real.pi / (n : ℝ))) ^ 2)
          volume α₀ (α₀ + δ) := fun k _ =>
      ((continuous_rayLen_sq R a b).comp
        (continuous_id.add continuous_const)).intervalIntegrable α₀ (α₀ + δ)
    rw [← intervalIntegral_sum _ _ _ _ hint]
    have hcongr : ∀ θ : ℝ,
        (∑ k ∈ Finset.range (2 * n), rayLen R a b (θ + (k : ℝ) * (Real.pi / (n : ℝ))) ^ 2) =
          2 * (n : ℝ) * R ^ 2 := fun θ => two_n_ray_sq_sum hP hn θ
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    simp only [δ]
    field_simp
    ring
  refine ⟨heven θ₀, ?_⟩
  have hodd := heven (θ₀ + Real.pi / (2 * (n : ℝ)))
  convert hodd using 2 with k
  · congr 1 <;> push_cast <;> ring

/-- **Classical 8-slice Pizza theorem**: for 8 equal-angle (`π / 4`) slices through any interior
point `(a, b)` (`a² + b² < R²`) of a disk of radius `R`, both the even-slice area sum and the
odd-slice area sum equal `π * R² / 2` (and hence are equal to each other). -/
theorem pizza_theorem_8 {R a b : ℝ} (hP : a ^ 2 + b ^ 2 < R ^ 2) (θ₀ : ℝ) :
    (∑ k ∈ Finset.range 4,
        sectorArea R a b (θ₀ + (2 * k : ℕ) * (Real.pi / 4))
          (θ₀ + (2 * k + 1 : ℕ) * (Real.pi / 4))) = Real.pi * R ^ 2 / 2 ∧
      (∑ k ∈ Finset.range 4,
        sectorArea R a b (θ₀ + (2 * k + 1 : ℕ) * (Real.pi / 4))
          (θ₀ + (2 * k + 2 : ℕ) * (Real.pi / 4))) = Real.pi * R ^ 2 / 2 := by
  have h := pizza_theorem hP (n := 2) (by norm_num) θ₀
  have h4 : (2 * ((2 : ℕ) : ℝ)) = 4 := by norm_num
  rw [h4] at h
  exact h

end

end PizzaTheorem
