module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

namespace HolditchTheorem

open Real intervalIntegral

/-- Signed Green's-theorem area enclosed by a `C^1` plane curve `(x, y)` with velocity
`(x', y')` on `[t₀, t₁]`: `Area = (1 / 2) * ∫_{t₀}^{t₁} (x y' - y x') dt`. -/
noncomputable def signedArea (x y x' y' : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in t₀..t₁, (x t * y' t - y t * x' t)

private lemma signedArea_chord_expansion
    {t₀ t₁ r : ℝ}
    {x y x' y' θ θ' : ℝ → ℝ}
    (hθ_deriv : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt θ (θ' t) t)
    (hx_cont : ContinuousOn x (Set.uIcc t₀ t₁))
    (hy_cont : ContinuousOn y (Set.uIcc t₀ t₁))
    (hθ_cont : ContinuousOn θ (Set.uIcc t₀ t₁))
    (hx'_cont : ContinuousOn x' (Set.uIcc t₀ t₁))
    (hy'_cont : ContinuousOn y' (Set.uIcc t₀ t₁))
    (hθ'_cont : ContinuousOn θ' (Set.uIcc t₀ t₁))
    (h_wind : θ t₁ - θ t₀ = 2 * Real.pi) :
    let xr : ℝ → ℝ := fun t => x t + r * Real.cos (θ t)
    let yr : ℝ → ℝ := fun t => y t + r * Real.sin (θ t)
    let xr' : ℝ → ℝ := fun t => x' t - r * Real.sin (θ t) * θ' t
    let yr' : ℝ → ℝ := fun t => y' t + r * Real.cos (θ t) * θ' t
    signedArea xr yr xr' yr' t₀ t₁ =
      signedArea x y x' y' t₀ t₁ +
        (r / 2) * (∫ t in t₀..t₁,
          (x t * (Real.cos (θ t) * θ' t) + Real.cos (θ t) * y' t +
            y t * (Real.sin (θ t) * θ' t) - Real.sin (θ t) * x' t)) +
        r ^ 2 * Real.pi := by
  intro xr yr xr' yr'
  have hcos_cont : ContinuousOn (fun t => Real.cos (θ t)) (Set.uIcc t₀ t₁) :=
    Real.continuous_cos.continuousOn.comp hθ_cont (fun _ _ => Set.mem_univ _)
  have hsin_cont : ContinuousOn (fun t => Real.sin (θ t)) (Set.uIcc t₀ t₁) :=
    Real.continuous_sin.continuousOn.comp hθ_cont (fun _ _ => Set.mem_univ _)
  have h_int_A : IntervalIntegrable (fun t => x t * y' t - y t * x' t)
      MeasureTheory.volume t₀ t₁ :=
    ((hx_cont.mul hy'_cont).sub (hy_cont.mul hx'_cont)).intervalIntegrable
  have h_int_cross : IntervalIntegrable
      (fun t => x t * (Real.cos (θ t) * θ' t) + Real.cos (θ t) * y' t +
        y t * (Real.sin (θ t) * θ' t) - Real.sin (θ t) * x' t)
      MeasureTheory.volume t₀ t₁ :=
    ((((hx_cont.mul (hcos_cont.mul hθ'_cont)).add (hcos_cont.mul hy'_cont)).add
      (hy_cont.mul (hsin_cont.mul hθ'_cont))).sub (hsin_cont.mul hx'_cont)).intervalIntegrable
  have h_int_θ : IntervalIntegrable θ' MeasureTheory.volume t₀ t₁ :=
    hθ'_cont.intervalIntegrable
  have h_pt : ∀ t, xr t * yr' t - yr t * xr' t =
      (x t * y' t - y t * x' t) +
        r * (x t * (Real.cos (θ t) * θ' t) + Real.cos (θ t) * y' t +
          y t * (Real.sin (θ t) * θ' t) - Real.sin (θ t) * x' t) +
        r ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) * θ' t := by
    intro t
    dsimp only [xr, yr, xr', yr']
    ring
  have h_pt' : ∀ t, xr t * yr' t - yr t * xr' t =
      (x t * y' t - y t * x' t) +
        r * (x t * (Real.cos (θ t) * θ' t) + Real.cos (θ t) * y' t +
          y t * (Real.sin (θ t) * θ' t) - Real.sin (θ t) * x' t) +
        r ^ 2 * θ' t := by
    intro t
    rw [h_pt t, Real.cos_sq_add_sin_sq, mul_one]
  have h_eq_int : ∫ t in t₀..t₁, (xr t * yr' t - yr t * xr' t) =
      ∫ t in t₀..t₁, ((x t * y' t - y t * x' t) +
        r * (x t * (Real.cos (θ t) * θ' t) + Real.cos (θ t) * y' t +
          y t * (Real.sin (θ t) * θ' t) - Real.sin (θ t) * x' t) +
        r ^ 2 * θ' t) :=
    intervalIntegral.integral_congr fun t _ => h_pt' t
  have h_ftc : ∫ t in t₀..t₁, θ' t = 2 * Real.pi := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hθ_deriv h_int_θ, h_wind]
  dsimp only [signedArea]
  rw [h_eq_int, intervalIntegral.integral_add (h_int_A.add (h_int_cross.const_mul r))
      (h_int_θ.const_mul (r ^ 2)),
    intervalIntegral.integral_add h_int_A (h_int_cross.const_mul r),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h_ftc]
  ring

/-- **Holditch's theorem**: for a chord `A(t) B(t)` of constant length `a + b` (`a, b > 0`)
and angle `θ(t)` whose endpoints both trace a closed `C^1` curve of equal signed area with
total winding `θ(t₁) - θ(t₀) = 2π`, the dividing point `P(t) = (b/(a+b)) A(t) + (a/(a+b)) B(t)`
encloses signed area `Area(P) = Area(A) - π * a * b`, independent of the shape of the curve. -/
theorem holditch_theorem
    {t₀ t₁ a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x y x' y' θ θ' : ℝ → ℝ}
    (hθ_deriv : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt θ (θ' t) t)
    (hx_cont : ContinuousOn x (Set.uIcc t₀ t₁))
    (hy_cont : ContinuousOn y (Set.uIcc t₀ t₁))
    (hθ_cont : ContinuousOn θ (Set.uIcc t₀ t₁))
    (hx'_cont : ContinuousOn x' (Set.uIcc t₀ t₁))
    (hy'_cont : ContinuousOn y' (Set.uIcc t₀ t₁))
    (hθ'_cont : ContinuousOn θ' (Set.uIcc t₀ t₁))
    (h_wind : θ t₁ - θ t₀ = 2 * Real.pi)
    (h_same_area :
      signedArea (fun t => x t + (a + b) * Real.cos (θ t))
        (fun t => y t + (a + b) * Real.sin (θ t))
        (fun t => x' t - (a + b) * Real.sin (θ t) * θ' t)
        (fun t => y' t + (a + b) * Real.cos (θ t) * θ' t) t₀ t₁ =
      signedArea x y x' y' t₀ t₁) :
    let X : ℝ → ℝ := fun t => x t + (a + b) * Real.cos (θ t)
    let Y : ℝ → ℝ := fun t => y t + (a + b) * Real.sin (θ t)
    let X' : ℝ → ℝ := fun t => x' t - (a + b) * Real.sin (θ t) * θ' t
    let Y' : ℝ → ℝ := fun t => y' t + (a + b) * Real.cos (θ t) * θ' t
    let P₁ : ℝ → ℝ := fun t => (b / (a + b)) * x t + (a / (a + b)) * X t
    let P₂ : ℝ → ℝ := fun t => (b / (a + b)) * y t + (a / (a + b)) * Y t
    let P₁' : ℝ → ℝ := fun t => (b / (a + b)) * x' t + (a / (a + b)) * X' t
    let P₂' : ℝ → ℝ := fun t => (b / (a + b)) * y' t + (a / (a + b)) * Y' t
    signedArea x y x' y' t₀ t₁ - signedArea P₁ P₂ P₁' P₂' t₀ t₁ = Real.pi * a * b := by
  intro X Y X' Y' P₁ P₂ P₁' P₂'
  have hab : a + b ≠ 0 := by linarith
  have hP1 : P₁ = fun t => x t + a * Real.cos (θ t) := by
    ext t; dsimp only [P₁, X]; field_simp; ring
  have hP2 : P₂ = fun t => y t + a * Real.sin (θ t) := by
    ext t; dsimp only [P₂, Y]; field_simp; ring
  have hP1' : P₁' = fun t => x' t - a * Real.sin (θ t) * θ' t := by
    ext t; dsimp only [P₁', X']; field_simp; ring
  have hP2' : P₂' = fun t => y' t + a * Real.cos (θ t) * θ' t := by
    ext t; dsimp only [P₂', Y']; field_simp; ring
  rw [hP1, hP2, hP1', hP2']
  have hB := signedArea_chord_expansion (r := a + b) hθ_deriv hx_cont hy_cont hθ_cont
    hx'_cont hy'_cont hθ'_cont h_wind
  have hP := signedArea_chord_expansion (r := a) hθ_deriv hx_cont hy_cont hθ_cont
    hx'_cont hy'_cont hθ'_cont h_wind
  dsimp only at hB hP
  set I₁ : ℝ := ∫ t in t₀..t₁,
    (x t * (Real.cos (θ t) * θ' t) + Real.cos (θ t) * y' t +
      y t * (Real.sin (θ t) * θ' t) - Real.sin (θ t) * x' t)
  change signedArea X Y X' Y' t₀ t₁ =
    signedArea x y x' y' t₀ t₁ + ((a + b) / 2) * I₁ + (a + b) ^ 2 * Real.pi at hB
  rw [h_same_area] at hB
  have hI₁ : I₁ = -2 * Real.pi * (a + b) := by
    have h0 : ((a + b) / 2) * I₁ + (a + b) ^ 2 * Real.pi = 0 := by linarith
    have h1 : (a + b) * (I₁ / 2 + (a + b) * Real.pi) = 0 := by linarith
    have h2 : I₁ / 2 + (a + b) * Real.pi = 0 := (mul_eq_zero.mp h1).resolve_left hab
    linarith
  change signedArea (fun t => x t + a * Real.cos (θ t))
      (fun t => y t + a * Real.sin (θ t))
      (fun t => x' t - a * Real.sin (θ t) * θ' t)
      (fun t => y' t + a * Real.cos (θ t) * θ' t) t₀ t₁ =
    signedArea x y x' y' t₀ t₁ + (a / 2) * I₁ + a ^ 2 * Real.pi at hP
  rw [hP, hI₁]
  ring

/-- Reparametrizing a `T`-periodic `C^1` closed curve by a time shift `τ` preserves its
signed area over `[0, T]`. -/
theorem signedArea_periodic_shift {T : ℝ} (τ : ℝ)
    {x y x' y' : ℝ → ℝ}
    (hx_per : Function.Periodic x T) (hy_per : Function.Periodic y T)
    (hx'_per : Function.Periodic x' T) (hy'_per : Function.Periodic y' T) :
    signedArea (fun t => x (t + τ)) (fun t => y (t + τ))
        (fun t => x' (t + τ)) (fun t => y' (t + τ)) 0 T =
      signedArea x y x' y' 0 T := by
  dsimp only [signedArea]
  congr 1
  have h_per : Function.Periodic (fun t => x t * y' t - y t * x' t) T := by
    intro t
    simp [hx_per t, hy_per t, hx'_per t, hy'_per t]
  have h_comp := intervalIntegral.integral_comp_add_right
    (fun t => x t * y' t - y t * x' t) τ (a := 0) (b := T)
  rw [h_comp, zero_add, add_comm T τ]
  simpa [zero_add] using (h_per.intervalIntegral_add_eq 0 τ).symm

end HolditchTheorem
