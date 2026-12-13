module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Noether's Theorem

This file formalizes **Noether's theorem** (`Q578555`) for first-order Lagrangians on a real
normed space `E`:

1. **General Noether's theorem (`noether_theorem`)**: For a differentiable Lagrangian
   `L : E × E → ℝ` with partial derivatives `d₁L, d₂L`, an Euler–Lagrange trajectory
   `q : ℝ → E` with velocity `q' : ℝ → E`, and an infinitesimal quasi-symmetry `(X, DX, F)`
   (meaning `d₁L(q, q')(X(q)) + d₂L(q, q')(DX(q)(q')) = DF(q)(q')` along the trajectory,
   which holds whenever a 1-parameter family of transformations `Φ ε` leaves `L` invariant
   up to a total time derivative `d/dt F`), the Noether charge
   `Q(t) = d₂L (q t, q' t) (X (q t)) - F (q t)` is conserved for all `t : ℝ`.
2. **Flow-based Noether's theorem (`noether_theorem_of_flow`)**: Derives the infinitesimal
   symmetry condition from a 1-parameter symmetry `Φ : ℝ → E → E` with `Φ 0 = id` and
   invariance `L (Φ ε x, DΦ ε x v) = L (x, v)`.
3. **Translation symmetry and linear momentum conservation (`momentum_conserved`)**.
4. **Rotation symmetry and angular momentum conservation (`angular_momentum_conserved`,
   `angular_momentum_conserved_2d`)**.
-/

@[expose] public section

namespace NoetherTheorem

open scoped RealInnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial Fréchet differentiability of `L : E × E → ℝ` with partial derivatives
`d₁L, d₂L : E × E → E →L[ℝ] ℝ`. -/
def HasPartialFDeriv (L : E × E → ℝ) (d₁L d₂L : E × E → E →L[ℝ] ℝ) : Prop :=
  ∀ p : E × E, HasFDerivAt L ((d₁L p).coprod (d₂L p)) p

/-- A trajectory `(q, q')` satisfies the **Euler–Lagrange equation** for `(d₁L, d₂L)` if
`q' t` is the derivative of `q` at `t` and `d₁L (q t, q' t)` is the derivative of
`s ↦ d₂L (q s, q' s)` at `t`. -/
def IsEulerLagrange (d₁L d₂L : E × E → E →L[ℝ] ℝ) (q q' : ℝ → E) : Prop :=
  (∀ t : ℝ, HasDerivAt q (q' t) t) ∧
  (∀ t : ℝ, HasDerivAt (fun s => d₂L (q s, q' s)) (d₁L (q t, q' t)) t)

/-- The **Noether charge** associated to generator `X : E → E` and gauge function `F : E → ℝ`:
`Q(t) = d₂L (q t, q' t) (X (q t)) - F (q t)`. -/
def noetherCharge (d₂L : E × E → E →L[ℝ] ℝ) (F : E → ℝ) (X : E → E)
    (q q' : ℝ → E) (t : ℝ) : ℝ :=
  d₂L (q t, q' t) (X (q t)) - F (q t)

/-- **Noether's Theorem** (`Q578555`):
Let `(q, q')` satisfy the Euler–Lagrange equations for `(d₁L, d₂L)`. If `X : E → E` with
Fréchet derivative `DX` and gauge `F : E → ℝ` with Fréchet derivative `DF` satisfy the
infinitesimal quasi-symmetry condition
`d₁L (q t, q' t) (X (q t)) + d₂L (q t, q' t) (DX (q t) (q' t)) = DF (q t) (q' t)`
for all `t : ℝ`, then the Noether charge `noetherCharge d₂L F X q q'` is constant in `t`. -/
theorem noether_theorem (d₁L d₂L : E × E → E →L[ℝ] ℝ) (q q' : ℝ → E)
    (hEL : IsEulerLagrange d₁L d₂L q q')
    (X : E → E) (DX : E → E →L[ℝ] E) (hX : ∀ x : E, HasFDerivAt X (DX x) x)
    (F : E → ℝ) (DF : E → E →L[ℝ] ℝ) (hF : ∀ x : E, HasFDerivAt F (DF x) x)
    (hsym : ∀ t : ℝ,
      d₁L (q t, q' t) (X (q t)) + d₂L (q t, q' t) (DX (q t) (q' t)) = DF (q t) (q' t)) :
    ∀ t₁ t₂ : ℝ, noetherCharge d₂L F X q q' t₁ = noetherCharge d₂L F X q q' t₂ := by
  have hderiv_zero : ∀ t : ℝ, HasDerivAt (noetherCharge d₂L F X q q') 0 t := by
    intro t
    have hq : HasDerivAt q (q' t) t := hEL.1 t
    have hp : HasDerivAt (fun s => d₂L (q s, q' s)) (d₁L (q t, q' t)) t := hEL.2 t
    have hXq : HasDerivAt (fun s => X (q s)) (DX (q t) (q' t)) t :=
      (hX (q t)).comp_hasDerivAt t hq
    have hpair : HasDerivAt (fun s => d₂L (q s, q' s) (X (q s)))
        (d₁L (q t, q' t) (X (q t)) + d₂L (q t, q' t) (DX (q t) (q' t))) t :=
      hp.clm_apply hXq
    have hFq : HasDerivAt (fun s => F (q s)) (DF (q t) (q' t)) t :=
      (hF (q t)).comp_hasDerivAt t hq
    have hsub := hpair.sub hFq
    have h0 : d₁L (q t, q' t) (X (q t)) + d₂L (q t, q' t) (DX (q t) (q' t)) - DF (q t) (q' t) = 0 := by
      linarith [hsym t]
    rw [h0] at hsub
    exact hsub
  exact is_const_of_deriv_eq_zero (fun t => (hderiv_zero t).differentiableAt)
    (fun t => (hderiv_zero t).deriv)

/-- **Flow-based Noether's Theorem**:
Given a 1-parameter family of transformations `Φ : ℝ → E → E` with `Φ 0 x = x`,
spatial derivative `DΦ ε x : E →L[ℝ] E` (so `DΦ 0 x = ContinuousLinearMap.id ℝ E`),
generator `X x = d/dε|_{ε=0} Φ ε x`, and `d/dε|_{ε=0} (DΦ ε x v) = DX x v`, if `L` is
invariant under `Φ` (`∀ ε x v, L (Φ ε x, DΦ ε x v) = L (x, v)`), then the Noether charge
`d₂L (q t, q' t) (X (q t))` is conserved along any Euler–Lagrange trajectory `(q, q')`. -/
theorem noether_theorem_of_flow (L : E × E → ℝ) (d₁L d₂L : E × E → E →L[ℝ] ℝ)
    (hL : HasPartialFDeriv L d₁L d₂L)
    (q q' : ℝ → E) (hEL : IsEulerLagrange d₁L d₂L q q')
    (Φ : ℝ → E → E) (DΦ : ℝ → E → E →L[ℝ] E)
    (hΦ0 : ∀ x, Φ 0 x = x) (hDΦ0 : ∀ x, DΦ 0 x = ContinuousLinearMap.id ℝ E)
    (X : E → E) (DX : E → E →L[ℝ] E)
    (hX : ∀ x, HasFDerivAt X (DX x) x)
    (hdΦ : ∀ x, HasDerivAt (fun ε => Φ ε x) (X x) 0)
    (hdDΦ : ∀ x v, HasDerivAt (fun ε => DΦ ε x v) (DX x v) 0)
    (hinv : ∀ ε x v, L (Φ ε x, DΦ ε x v) = L (x, v)) :
    ∀ t₁ t₂ : ℝ, d₂L (q t₁, q' t₁) (X (q t₁)) = d₂L (q t₂, q' t₂) (X (q t₂)) := by
  have hsym : ∀ t : ℝ,
      d₁L (q t, q' t) (X (q t)) + d₂L (q t, q' t) (DX (q t) (q' t)) = 0 := by
    intro t
    have hcurve : HasDerivAt (fun ε => (Φ ε (q t), DΦ ε (q t) (q' t)))
        (X (q t), DX (q t) (q' t)) 0 :=
      (hdΦ (q t)).prodMk (hdDΦ (q t) (q' t))
    have hL0 := (hL (Φ 0 (q t), DΦ 0 (q t) (q' t))).comp_hasDerivAt 0 hcurve
    rw [hΦ0, hDΦ0, ContinuousLinearMap.id_apply] at hL0
    have hconst : (fun ε => L (Φ ε (q t), DΦ ε (q t) (q' t))) = fun _ => L (q t, q' t) :=
      funext fun ε => hinv ε (q t) (q' t)
    change HasDerivAt (fun ε => L (Φ ε (q t), DΦ ε (q t) (q' t)))
      (((d₁L (q t, q' t)).coprod (d₂L (q t, q' t))) (X (q t), DX (q t) (q' t))) 0 at hL0
    rw [hconst] at hL0
    have hzero : HasDerivAt (fun _ : ℝ => L (q t, q' t)) 0 0 := hasDerivAt_const 0 _
    have heq := hL0.unique hzero
    simpa only [ContinuousLinearMap.coprod_apply] using heq
  have hcons := noether_theorem d₁L d₂L q q' hEL X DX hX (fun _ => 0) (fun _ => 0)
    (fun x => hasFDerivAt_const 0 x) (fun t => by simpa using hsym t)
  simpa only [noetherCharge, sub_zero] using hcons

/-- **Linear momentum conservation** from translation invariance:
If `L (x + ε • u, v) = L (x, v)` for all `ε, x, v` (for a fixed translation direction `u : E`),
then `d₂L (q t, q' t) u` is conserved along any Euler–Lagrange trajectory `(q, q')`. -/
theorem momentum_conserved (L : E × E → ℝ) (d₁L d₂L : E × E → E →L[ℝ] ℝ)
    (hL : HasPartialFDeriv L d₁L d₂L)
    (q q' : ℝ → E) (hEL : IsEulerLagrange d₁L d₂L q q')
    (u : E) (hinv : ∀ ε : ℝ, ∀ x v : E, L (x + ε • u, v) = L (x, v)) :
    ∀ t₁ t₂ : ℝ, d₂L (q t₁, q' t₁) u = d₂L (q t₂, q' t₂) u := by
  refine noether_theorem_of_flow L d₁L d₂L hL q q' hEL
    (fun ε x => x + ε • u) (fun _ _ => ContinuousLinearMap.id ℝ E)
    (fun x => by simp) (fun _ => rfl) (fun _ => u) (fun _ => 0)
    (fun x => hasFDerivAt_const u x)
    (fun x => by
      have h1 : HasDerivAt (fun ε : ℝ => x + ε • u) (0 + (1 : ℝ) • u) 0 :=
        (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
      simpa using h1)
    (fun _ v => by simpa using hasDerivAt_const (0 : ℝ) v)
    (fun ε x v => by simpa using hinv ε x v)

end General

section Rotation2D

/-- Planar rotation by angle `ε` on `ℝ × ℝ`. -/
noncomputable def rot2D (ε : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  { toFun := fun p => (Real.cos ε * p.1 - Real.sin ε * p.2, Real.sin ε * p.1 + Real.cos ε * p.2)
    map_add' := fun p₁ p₂ => by ext <;> simp [add_comm] <;> ring
    map_smul' := fun c p => by ext <;> simp <;> ring
    cont := Continuous.prodMk
      ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd))
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)) }

/-- Infinitesimal generator of planar rotations: `rotGen2D (x, y) = (-y, x)`. -/
def rotGen2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  { toFun := fun p => (-p.2, p.1)
    map_add' := fun p₁ p₂ => by ext <;> simp [add_comm]
    map_smul' := fun c p => by ext <;> simp
    cont := continuous_snd.neg.prodMk continuous_fst }

lemma rot2D_zero (p : ℝ × ℝ) : rot2D 0 p = p := by
  ext <;> simp [rot2D]

lemma rot2D_zero_clm : rot2D 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  ext <;> simp [rot2D]

lemma hasDerivAt_rot2D (p : ℝ × ℝ) : HasDerivAt (fun ε => rot2D ε p) (rotGen2D p) 0 := by
  have h1 : HasDerivAt (fun ε => Real.cos ε * p.1 - Real.sin ε * p.2) (-p.2) 0 := by
    have hc := (Real.hasDerivAt_cos 0).mul_const p.1
    have hs := (Real.hasDerivAt_sin 0).mul_const p.2
    convert hc.sub hs using 1
    simp
  have h2 : HasDerivAt (fun ε => Real.sin ε * p.1 + Real.cos ε * p.2) p.1 0 := by
    have hs := (Real.hasDerivAt_sin 0).mul_const p.1
    have hc := (Real.hasDerivAt_cos 0).mul_const p.2
    convert hs.add hc using 1
    simp
  exact h1.prodMk h2

/-- **2D Angular Momentum Conservation**:
If a Lagrangian `L : (ℝ × ℝ) × (ℝ × ℝ) → ℝ` is rotationally invariant
(`∀ ε x v, L (rot2D ε x, rot2D ε v) = L (x, v)`), then `d₂L (q t, q' t) (- (q t).2, (q t).1)`
is conserved along any Euler–Lagrange trajectory `(q, q')`. -/
theorem angular_momentum_conserved_2d
    (L : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (d₁L d₂L : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ)
    (hL : HasPartialFDeriv L d₁L d₂L)
    (q q' : ℝ → ℝ × ℝ) (hEL : IsEulerLagrange d₁L d₂L q q')
    (hinv : ∀ ε : ℝ, ∀ x v : ℝ × ℝ, L (rot2D ε x, rot2D ε v) = L (x, v)) :
    ∀ t₁ t₂ : ℝ,
      d₂L (q t₁, q' t₁) (rotGen2D (q t₁)) = d₂L (q t₂, q' t₂) (rotGen2D (q t₂)) := by
  refine noether_theorem_of_flow L d₁L d₂L hL q q' hEL
    (fun ε x => rot2D ε x) (fun ε _ => rot2D ε)
    rot2D_zero (fun _ => rot2D_zero_clm)
    rotGen2D (fun _ => rotGen2D)
    (fun x => rotGen2D.hasFDerivAt)
    hasDerivAt_rot2D
    (fun _ v => hasDerivAt_rot2D v)
    hinv

end Rotation2D

end NoetherTheorem

end
