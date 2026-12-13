module

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

/-!
# Clausius Theorem (Thermodynamics)

This file formalizes **Clausius's theorem** (Q2428364):
1. **Discrete Clausius inequality** (`ClausiusTheorem.discrete_clausius_inequality`):
   for any cyclic process exchanging heat `Q i` with reservoirs `T i > 0` (`i : Fin n`),
   coupling each reservoir to an auxiliary reservoir `T₀ > 0` via reversible Carnot engines
   yields `∑ i, Q i / T i ≤ 0` from the Kelvin-Planck Second Law, with equality `= 0`
   for reversible cycles (`ClausiusTheorem.discrete_clausius_reversible`).
2. **Continuous Clausius inequality** (`ClausiusTheorem.continuous_clausius_inequality` and
   `ClausiusTheorem.continuous_clausius_reversible`): `∫ t in a..b, q t / T t ≤ 0`, with
   equality for reversible cycles.
3. **Thermodynamic entropy as a state function** (`ClausiusTheorem.entropy_path_independent`,
   `ClausiusTheorem.clausius_entropy_inequality`): path independence of reversible
   reduced-heat integrals and `∫_{irr} δQ / T ≤ S(B) - S(A)`.
-/

namespace ClausiusTheorem

open MeasureTheory

public section

/-- Kelvin-Planck Second Law for a single auxiliary reservoir at temperature `T₀`:
any cyclic composite device that exchanges net heat only with `T₀` produces nonpositive
total work `W_total ≤ 0`. -/
def KelvinPlanckBound (W_total : ℝ) : Prop :=
  W_total ≤ 0

/-- A thermodynamic path system with concatenation, reversal, and reduced heat `∫ δQ / T`. -/
structure ThermoSystem (State : Type*) where
  Path : State → State → Type*
  IsRev : ∀ {A B : State}, Path A B → Prop
  comp : ∀ {A B C : State}, Path A B → Path B C → Path A C
  rev : ∀ {A B : State}, Path A B → Path B A
  reducedHeat : ∀ {A B : State}, Path A B → ℝ
  comp_isRev : ∀ {A B C : State} {p : Path A B} {q : Path B C},
    IsRev p → IsRev q → IsRev (comp p q)
  rev_isRev : ∀ {A B : State} {p : Path A B}, IsRev p → IsRev (rev p)
  reducedHeat_comp : ∀ {A B C : State} (p : Path A B) (q : Path B C),
    reducedHeat (comp p q) = reducedHeat p + reducedHeat q
  reducedHeat_rev : ∀ {A B : State} (p : Path A B),
    IsRev p → reducedHeat (rev p) = -reducedHeat p
  clausius_cycle : ∀ {A : State} (c : Path A A), reducedHeat c ≤ 0

end

/-- **Composite Carnot coupling identity (discrete)**: coupling a cycle with heats `Q i` at
temperatures `T i > 0` to an auxiliary reservoir `T₀ > 0` via Carnot engines delivering `Q i`
to `T i` and absorbing `(T₀ / T i) * Q i` from `T₀` produces total work
`W + ∑ i, ((T₀ / T i) * Q i - Q i) = T₀ * ∑ i, Q i / T i` when `W = ∑ i, Q i`. -/
public theorem discrete_composite_work_identity {n : ℕ}
    (Q T : Fin n → ℝ) (T₀ : ℝ) (hT : ∀ i, T i ≠ 0) :
    (∑ i : Fin n, Q i) + ∑ i : Fin n, ((T₀ / T i) * Q i - Q i) =
      T₀ * ∑ i : Fin n, Q i / T i := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hTi : T i ≠ 0 := hT i
  field_simp [hTi]
  ring

/-- **Discrete Clausius inequality**: for any cyclic process exchanging heat `Q i` with
reservoirs `T i > 0` (`W = ∑ i, Q i` by the First Law), the Kelvin-Planck Second Law on the
composite cycle with auxiliary reservoir `T₀ > 0` forces `∑ i, Q i / T i ≤ 0`. -/
public theorem discrete_clausius_inequality {n : ℕ}
    (Q T : Fin n → ℝ) (T₀ : ℝ) (hT₀ : 0 < T₀) (hT : ∀ i, 0 < T i)
    (hKP : KelvinPlanckBound ((∑ i : Fin n, Q i) + ∑ i : Fin n, ((T₀ / T i) * Q i - Q i))) :
    ∑ i : Fin n, Q i / T i ≤ 0 := by
  have hid := discrete_composite_work_identity Q T T₀ (fun i => ne_of_gt (hT i))
  unfold KelvinPlanckBound at hKP
  rw [hid] at hKP
  exact nonpos_of_mul_nonpos_right hKP hT₀

/-- **Discrete Clausius equality for reversible cycles**: if both `(Q)` and its reverse `(-Q)`
satisfy the Kelvin-Planck bound with auxiliary reservoir `T₀ > 0`, then `∑ i, Q i / T i = 0`. -/
public theorem discrete_clausius_reversible {n : ℕ}
    (Q T : Fin n → ℝ) (T₀ : ℝ) (hT₀ : 0 < T₀) (hT : ∀ i, 0 < T i)
    (hKP_fwd : KelvinPlanckBound ((∑ i : Fin n, Q i) + ∑ i : Fin n, ((T₀ / T i) * Q i - Q i)))
    (hKP_rev : KelvinPlanckBound
      ((∑ i : Fin n, (-Q i)) + ∑ i : Fin n, ((T₀ / T i) * (-Q i) - (-Q i)))) :
    ∑ i : Fin n, Q i / T i = 0 := by
  have h1 : ∑ i : Fin n, Q i / T i ≤ 0 :=
    discrete_clausius_inequality Q T T₀ hT₀ hT hKP_fwd
  have h2 : ∑ i : Fin n, (-Q i) / T i ≤ 0 :=
    discrete_clausius_inequality (fun i => -Q i) T T₀ hT₀ hT hKP_rev
  have hneg : ∑ i : Fin n, (-Q i) / T i = -∑ i : Fin n, Q i / T i := by
    simp only [neg_div, Finset.sum_neg_distrib]
  linarith

/-- **Continuous composite Carnot coupling identity**:
`(∫ t in a..b, q t) + (∫ t in a..b, ((T₀ / T t) * q t - q t)) = T₀ * ∫ t in a..b, q t / T t`. -/
public theorem continuous_composite_work_identity {a b T₀ : ℝ}
    (q T : ℝ → ℝ)
    (hq : IntervalIntegrable q volume a b)
    (hqT : IntervalIntegrable (fun t => q t / T t) volume a b) :
    (∫ t in a..b, q t) + (∫ t in a..b, ((T₀ / T t) * q t - q t)) =
      T₀ * ∫ t in a..b, q t / T t := by
  have h1 : IntervalIntegrable (fun t => (T₀ / T t) * q t) volume a b := by
    have heq : (fun t => (T₀ / T t) * q t) = fun t => T₀ * (q t / T t) := by
      ext t; ring
    rw [heq]
    exact hqT.const_mul T₀
  have hsub : (∫ t in a..b, ((T₀ / T t) * q t - q t)) =
      (∫ t in a..b, (T₀ / T t) * q t) - (∫ t in a..b, q t) :=
    intervalIntegral.integral_sub h1 hq
  have hmul : (∫ t in a..b, (T₀ / T t) * q t) = T₀ * ∫ t in a..b, q t / T t := by
    have heq : (fun t => (T₀ / T t) * q t) = fun t => T₀ * (q t / T t) := by
      ext t; ring
    rw [heq, intervalIntegral.integral_const_mul]
  rw [hsub, hmul]
  ring

/-- **Continuous Clausius inequality**: for any cyclic process on `[a, b]` with heat flux `q`
and positive reservoir temperature `T`, the Kelvin-Planck Second Law yields
`∫ t in a..b, q t / T t ≤ 0`. -/
public theorem continuous_clausius_inequality {a b T₀ : ℝ} (hT₀ : 0 < T₀)
    (q T : ℝ → ℝ)
    (hq : IntervalIntegrable q volume a b)
    (hqT : IntervalIntegrable (fun t => q t / T t) volume a b)
    (hKP : KelvinPlanckBound ((∫ t in a..b, q t) + (∫ t in a..b, ((T₀ / T t) * q t - q t)))) :
    ∫ t in a..b, q t / T t ≤ 0 := by
  have hid := continuous_composite_work_identity (T₀ := T₀) q T hq hqT
  unfold KelvinPlanckBound at hKP
  rw [hid] at hKP
  exact nonpos_of_mul_nonpos_right hKP hT₀

/-- **Continuous Clausius equality for reversible cycles**: if both `q` and `-q` satisfy
the Kelvin-Planck bound, then `∫ t in a..b, q t / T t = 0`. -/
public theorem continuous_clausius_reversible {a b T₀ : ℝ} (hT₀ : 0 < T₀)
    (q T : ℝ → ℝ)
    (hq : IntervalIntegrable q volume a b)
    (hqT : IntervalIntegrable (fun t => q t / T t) volume a b)
    (hKP_fwd : KelvinPlanckBound ((∫ t in a..b, q t) + (∫ t in a..b, ((T₀ / T t) * q t - q t))))
    (hKP_rev : KelvinPlanckBound
      ((∫ t in a..b, (-q t)) + (∫ t in a..b, ((T₀ / T t) * (-q t) - (-q t))))) :
    ∫ t in a..b, q t / T t = 0 := by
  have h1 : ∫ t in a..b, q t / T t ≤ 0 :=
    continuous_clausius_inequality hT₀ q T hq hqT hKP_fwd
  have hqT_neg : IntervalIntegrable (fun t => (-q t) / T t) volume a b := by
    have heq : (fun t => (-q t) / T t) = fun t => -(q t / T t) := by ext t; ring
    rw [heq]
    exact hqT.neg
  have h2 : ∫ t in a..b, (-q t) / T t ≤ 0 :=
    continuous_clausius_inequality hT₀ (fun t => -q t) T hq.neg hqT_neg hKP_rev
  have hneg : ∫ t in a..b, (-q t) / T t = -∫ t in a..b, q t / T t := by
    simp only [neg_div, intervalIntegral.integral_neg]
  linarith

/-- Every closed reversible cycle in a `ThermoSystem` has zero reduced heat `∫ δQ / T = 0`. -/
public theorem clausius_rev_cycle_eq_zero {State : Type*} (sys : ThermoSystem State)
    {A : State} (c : sys.Path A A) (hc : sys.IsRev c) :
    sys.reducedHeat c = 0 := by
  have h1 : sys.reducedHeat c ≤ 0 := sys.clausius_cycle c
  have h2 : sys.reducedHeat (sys.rev c) ≤ 0 := sys.clausius_cycle (sys.rev c)
  rw [sys.reducedHeat_rev c hc] at h2
  linarith

/-- **Path independence of reversible reduced-heat integrals**: any two reversible paths
between the same endpoints `A` and `B` have identical `reducedHeat`. -/
public theorem entropy_path_independent {State : Type*} (sys : ThermoSystem State)
    {A B : State} (p q : sys.Path A B) (hp : sys.IsRev p) (hq : sys.IsRev q) :
    sys.reducedHeat p = sys.reducedHeat q := by
  have hcyc : sys.reducedHeat (sys.comp p (sys.rev q)) = 0 :=
    clausius_rev_cycle_eq_zero sys (sys.comp p (sys.rev q)) (sys.comp_isRev hp (sys.rev_isRev hq))
  rw [sys.reducedHeat_comp, sys.reducedHeat_rev q hq] at hcyc
  linarith

/-- **Clausius entropy inequality (`ΔS ≥ ∫ δQ / T`)**: if `S(X)` is defined via reversible
paths from a reference state `O`, then for any (possibly irreversible) path `p : Path A B`,
`reducedHeat p ≤ S(B) - S(A)`. -/
public theorem clausius_entropy_inequality {State : Type*} (sys : ThermoSystem State)
    (O A B : State)
    (pOA : sys.Path O A) (_hpOA : sys.IsRev pOA)
    (pOB : sys.Path O B) (hpOB : sys.IsRev pOB)
    (pAB_irr : sys.Path A B) :
    sys.reducedHeat pAB_irr ≤ sys.reducedHeat pOB - sys.reducedHeat pOA := by
  have hcyc : sys.reducedHeat (sys.comp (sys.comp pOA pAB_irr) (sys.rev pOB)) ≤ 0 :=
    sys.clausius_cycle _
  rw [sys.reducedHeat_comp, sys.reducedHeat_comp, sys.reducedHeat_rev pOB hpOB] at hcyc
  linarith

end ClausiusTheorem
