module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Zamolodchikov's 2D c-Theorem

Formalization of Zamolodchikov's c-theorem (1986) for 2D quantum field theories:
Given differentiable stress-tensor two-point functions `F, G, H : ℝ → ℝ` in logarithmic
scale `t = log(r^2)` satisfying the 2D energy-momentum conservation Ward identities and
reflection positivity (`H ≥ 0`), the Zamolodchikov c-function
`C(t) = 2 F(t) - 4 G(t) - 6 H(t)` satisfies:
1. Monotonicity: `C'(t) ≤ 0` everywhere, so `C(t₂) ≤ C(t₁)` for `t₁ ≤ t₂`
   (`C` decreases monotonically along RG flow toward the IR).
2. Stationarity at conformal fixed points: `C'(t) = 0 ↔ H(t) = 0` (vanishing trace
   `Θ = T^μ_μ = 0`).

Both the canonical Zamolodchikov Ward identities (`F' + G' = 3 G`, `G' + H' = G + 2 H`,
giving `C' = -12 H`) and the reversed-scale variant (`F' + G' = -(3 G + H)`,
`G' + H' = -(G - 3 H)`, giving `C' = -20 H`), as well as the radial `r > 0`
formulation `r ↦ C (log (r^2))`, are proved.
-/

@[expose] public section

namespace ZamolodchikovCTheorem

/-- Zamolodchikov's c-function `C(t) = 2 F(t) - 4 G(t) - 6 H(t)`. -/
def cFunc (F G H : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * F t - 4 * G t - 6 * H t

/-- Derivative of `cFunc F G H` given derivatives `F', G', H'`. -/
lemma hasDerivAt_cFunc {F G H F' G' H' : ℝ → ℝ} {t : ℝ}
    (hF : HasDerivAt F (F' t) t) (hG : HasDerivAt G (G' t) t) (hH : HasDerivAt H (H' t) t) :
    HasDerivAt (cFunc F G H) (2 * F' t - 4 * G' t - 6 * H' t) t :=
  ((hF.const_mul 2).sub (hG.const_mul 4)).sub (hH.const_mul 6)

/-- **Zamolodchikov's 2D c-Theorem (Canonical Ward Identities)**:
If `F, G, H : ℝ → ℝ` have derivatives `F', G', H'` satisfying the 2D conservation Ward
identities `F' + G' = 3 G` and `G' + H' = G + 2 H`, and reflection positivity `H ≥ 0`, then:
1. `HasDerivAt (cFunc F G H) (-12 * H t) t` and `-12 * H t ≤ 0` for all `t`.
2. `cFunc F G H` is antitone: `t₁ ≤ t₂ → cFunc F G H t₂ ≤ cFunc F G H t₁`.
3. Stationarity at conformal fixed points: `-12 * H t = 0 ↔ H t = 0`. -/
theorem zamolodchikov_c_theorem
    {F G H F' G' H' : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t)
    (hG : ∀ t, HasDerivAt G (G' t) t)
    (hH : ∀ t, HasDerivAt H (H' t) t)
    (hward1 : ∀ t, F' t + G' t = 3 * G t)
    (hward2 : ∀ t, G' t + H' t = G t + 2 * H t)
    (hpos : ∀ t, 0 ≤ H t) :
    (∀ t, HasDerivAt (cFunc F G H) (-12 * H t) t ∧ -12 * H t ≤ 0) ∧
    (∀ t₁ t₂, t₁ ≤ t₂ → cFunc F G H t₂ ≤ cFunc F G H t₁) ∧
    (∀ t, -12 * H t = 0 ↔ H t = 0) := by
  have hderiv : ∀ t, HasDerivAt (cFunc F G H) (-12 * H t) t := by
    intro t
    have hd := hasDerivAt_cFunc (hF t) (hG t) (hH t)
    have hval : 2 * F' t - 4 * G' t - 6 * H' t = -12 * H t := by
      have hw1 := hward1 t
      have hw2 := hward2 t
      linarith
    rwa [hval] at hd
  refine ⟨fun t => ⟨hderiv t, by linarith [hpos t]⟩, ?_, fun t => by constructor <;> intro h <;> linarith⟩
  intro t₁ t₂ hle
  exact antitone_of_hasDerivAt_nonpos hderiv (fun t => show -12 * H t ≤ 0 by linarith [hpos t]) hle

/-- **Zamolodchikov's 2D c-Theorem (Reversed-Scale Ward Identity Variant)**:
If `F' + G' = -(3 G + H)` and `G' + H' = -(G - 3 H)` with `H ≥ 0`, then `cFunc F G H`
has derivative `-20 * H t ≤ 0`, is antitone (`t₁ ≤ t₂ → C t₂ ≤ C t₁`), and is stationary
precisely when `H t = 0`. -/
theorem zamolodchikov_c_theorem_variant
    {F G H F' G' H' : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t)
    (hG : ∀ t, HasDerivAt G (G' t) t)
    (hH : ∀ t, HasDerivAt H (H' t) t)
    (hward1 : ∀ t, F' t + G' t = -(3 * G t + H t))
    (hward2 : ∀ t, G' t + H' t = -(G t - 3 * H t))
    (hpos : ∀ t, 0 ≤ H t) :
    (∀ t, HasDerivAt (cFunc F G H) (-20 * H t) t ∧ -20 * H t ≤ 0) ∧
    (∀ t₁ t₂, t₁ ≤ t₂ → cFunc F G H t₂ ≤ cFunc F G H t₁) ∧
    (∀ t, -20 * H t = 0 ↔ H t = 0) := by
  have hderiv : ∀ t, HasDerivAt (cFunc F G H) (-20 * H t) t := by
    intro t
    have hd := hasDerivAt_cFunc (hF t) (hG t) (hH t)
    have hval : 2 * F' t - 4 * G' t - 6 * H' t = -20 * H t := by
      have hw1 := hward1 t
      have hw2 := hward2 t
      linarith
    rwa [hval] at hd
  refine ⟨fun t => ⟨hderiv t, by linarith [hpos t]⟩, ?_, fun t => by constructor <;> intro h <;> linarith⟩
  intro t₁ t₂ hle
  exact antitone_of_hasDerivAt_nonpos hderiv (fun t => show -20 * H t ≤ 0 by linarith [hpos t]) hle

/-- **Radial Coordinate Corollary (`t = log(r^2)`)**:
In terms of the Euclidean distance `r > 0`, `r ↦ cFunc F G H (Real.log (r ^ 2))` is
monotonically nonincreasing for `0 < r₁ ≤ r₂`. -/
theorem radial_c_monotone
    {F G H F' G' H' : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t)
    (hG : ∀ t, HasDerivAt G (G' t) t)
    (hH : ∀ t, HasDerivAt H (H' t) t)
    (hward1 : ∀ t, F' t + G' t = 3 * G t)
    (hward2 : ∀ t, G' t + H' t = G t + 2 * H t)
    (hpos : ∀ t, 0 ≤ H t)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    cFunc F G H (Real.log (r₂ ^ 2)) ≤ cFunc F G H (Real.log (r₁ ^ 2)) := by
  have hanti := (zamolodchikov_c_theorem hF hG hH hward1 hward2 hpos).2.1
  apply hanti
  exact Real.log_le_log (sq_pos_of_pos hr₁) (sq_le_sq' (by linarith) hle)

end ZamolodchikovCTheorem

end
