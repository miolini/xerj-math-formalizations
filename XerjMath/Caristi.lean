module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.UniformSpace.CompleteSeparated

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Caristi fixed-point theorem and Ekeland's variational principle

This file proves Caristi's fixed-point theorem (`Q2287393` in the Xerj Math observatory / Mathlib
1000+ list) and Ekeland's variational principle on complete metric spaces:

* `Caristi.ekeland_variational_principle`: given a complete metric space `X`, a lower
  semicontinuous function `φ : X → ℝ` bounded below, and any starting point `x₀ : X`, there exists
  `x* : X` such that `dist x₀ x* ≤ φ x₀ - φ x*` and `∀ y : X, dist x* y ≤ φ x* - φ y → y = x*`
  (equivalently, `∀ y ≠ x*, φ x* - φ y < dist x* y`).
* `Caristi.ekeland_variational_principle_eps`: classical `ε`-`δ` form of Ekeland's variational
  principle with scaling parameter `λ > 0`.
* `Caristi.caristi_fixed_point_from`: given `x₀ : X` and `T : X → X` with
  `∀ x, dist x (T x) ≤ φ x - φ (T x)`, there exists a fixed point `x* : X` of `T` with
  `dist x₀ x* ≤ φ x₀ - φ x*`.
* `Caristi.caristi_fixed_point`: **Caristi's fixed-point theorem** — on a nonempty complete metric
  space `X`, any map `T : X → X` satisfying `∀ x, dist x (T x) ≤ φ x - φ (T x)` for a lower
  semicontinuous function `φ : X → ℝ` bounded below has a fixed point `∃ x : X, T x = x`.
-/

open Filter Topology Metric

public section

namespace Caristi

section CompleteMetric

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- **Ekeland's variational principle (Caristi maximal-element form)**: on a complete metric space
`X`, given a lower semicontinuous function `φ : X → ℝ` bounded below and any starting point
`x₀ : X`, there exists `x* : X` such that `dist x₀ x* ≤ φ x₀ - φ x*` and
`∀ y : X, dist x* y ≤ φ x* - φ y → y = x*`. -/
theorem ekeland_variational_principle {φ : X → ℝ}
    (hφ_lsc : LowerSemicontinuous φ) (hφ_bdd : BddBelow (Set.range φ)) (x₀ : X) :
    ∃ x : X, dist x₀ x ≤ φ x₀ - φ x ∧ ∀ y : X, dist x y ≤ φ x - φ y → y = x := by
  let S : X → Set X := fun x => {y : X | dist x y ≤ φ x - φ y}
  have hS_self : ∀ x : X, x ∈ S x := fun x => by
    show dist x x ≤ φ x - φ x
    simp
  have hS_trans : ∀ {x y z : X}, y ∈ S x → z ∈ S y → z ∈ S x := by
    intro x y z hxy hyz
    show dist x z ≤ φ x - φ z
    have h1 : dist x y ≤ φ x - φ y := hxy
    have h2 : dist y z ≤ φ y - φ z := hyz
    linarith [dist_triangle x y z]
  have hS_closed : ∀ x : X, IsClosed (S x) := fun x => by
    have hfun_lsc : LowerSemicontinuous (fun y : X => φ y + dist x y) :=
      hφ_lsc.add (continuous_const.dist continuous_id).lowerSemicontinuous
    have heq : S x = (fun y : X => φ y + dist x y) ⁻¹' Set.Iic (φ x) := by
      ext y
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    rw [heq]
    exact hfun_lsc.isClosed_preimage (φ x)
  have hbdd_S : ∀ x : X, BddBelow (φ '' S x) := fun x => by
    obtain ⟨M, hM⟩ := hφ_bdd
    exact ⟨M, by rintro _ ⟨y, _, rfl⟩; exact hM ⟨y, rfl⟩⟩
  -- Inductively pick `x (n + 1) ∈ S (x n)` within `1 / (n + 1)` of `sInf (φ '' S (x n))`.
  have hstep : ∀ (n : ℕ) (x : X),
      ∃ y : X, y ∈ S x ∧ φ y ≤ sInf (φ '' S x) + 1 / ((n : ℝ) + 1) := by
    intro n x
    have hne : (φ '' S x).Nonempty := ⟨φ x, x, hS_self x, rfl⟩
    have hlt : sInf (φ '' S x) < sInf (φ '' S x) + 1 / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨y, hyS, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨y, hyS, le_of_lt hy_lt⟩
  let seq : ℕ → X := Nat.rec x₀ fun n xn => Classical.choose (hstep n xn)
  have hseq_mem : ∀ n : ℕ, seq (n + 1) ∈ S (seq n) := fun n =>
    (Classical.choose_spec (hstep n (seq n))).1
  have hseq_inf : ∀ n : ℕ, φ (seq (n + 1)) ≤ sInf (φ '' S (seq n)) + 1 / ((n : ℝ) + 1) := fun n =>
    (Classical.choose_spec (hstep n (seq n))).2
  have hseq_le : ∀ {m n : ℕ}, m ≤ n → seq n ∈ S (seq m) := by
    intro m n hmn
    induction hmn with
    | refl => exact hS_self (seq m)
    | @step k _ ih => exact hS_trans ih (hseq_mem k)
  have hφ_anti : Antitone (fun n => φ (seq n)) := by
    intro m n hmn
    have h1 : dist (seq m) (seq n) ≤ φ (seq m) - φ (seq n) := hseq_le hmn
    linarith [dist_nonneg (x := seq m) (y := seq n)]
  have hφ_bdd_seq : BddBelow (Set.range (fun n => φ (seq n))) := by
    obtain ⟨M, hM⟩ := hφ_bdd
    exact ⟨M, by rintro _ ⟨n, rfl⟩; exact hM ⟨seq n, rfl⟩⟩
  have hφ_tend : Tendsto (fun n => φ (seq n)) atTop (𝓝 (⨅ n, φ (seq n))) :=
    tendsto_atTop_ciInf hφ_anti hφ_bdd_seq
  have hφ_cauchy : CauchySeq (fun n => φ (seq n)) := hφ_tend.cauchySeq
  have hseq_cauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff] at hφ_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hφ_cauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · have h1 : dist (seq m) (seq n) ≤ φ (seq m) - φ (seq n) := hseq_le hmn
      have h2 := hN m hm n hn
      rw [Real.dist_eq] at h2
      linarith [(abs_lt.mp h2).2]
    · have h1 : dist (seq n) (seq m) ≤ φ (seq n) - φ (seq m) := hseq_le hnm
      have h2 := hN n hn m hm
      rw [Real.dist_eq] at h2
      rw [dist_comm]
      linarith [(abs_lt.mp h2).2]
  obtain ⟨x, hx_tend⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
  have hx_mem : ∀ n : ℕ, x ∈ S (seq n) := fun n =>
    (hS_closed (seq n)).mem_of_tendsto hx_tend
      (Filter.eventually_atTop.mpr ⟨n, fun k hk => hseq_le hk⟩)
  refine ⟨x, hx_mem 0, fun y hy => ?_⟩
  have hdist_le : ∀ n : ℕ, dist x y ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have hy_in : y ∈ S (seq n) := hS_trans (hx_mem n) hy
    have hinf_le : sInf (φ '' S (seq n)) ≤ φ y := csInf_le (hbdd_S (seq n)) ⟨y, hy_in, rfl⟩
    have hφx_le : φ x ≤ φ (seq (n + 1)) := by
      have h1 : dist (seq (n + 1)) x ≤ φ (seq (n + 1)) - φ x := hx_mem (n + 1)
      linarith [dist_nonneg (x := seq (n + 1)) (y := x)]
    have hstep_n := hseq_inf n
    have hy_dist : dist x y ≤ φ x - φ y := hy
    linarith
  have hdist_zero : dist x y = 0 := by
    refine le_antisymm ?_ dist_nonneg
    by_contra hpos
    push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    linarith [hdist_le n]
  exact (dist_eq_zero.mp hdist_zero).symm

/-- **Ekeland's variational principle (classical `ε`-`λ` form)**: if `φ : X → ℝ` is lower
semicontinuous and bounded below, `ε > 0`, `λ > 0`, and `φ x₀ ≤ sInf (Set.range φ) + ε`, then
there exists `x* : X` such that:
1. `φ x* ≤ φ x₀`,
2. `dist x₀ x* ≤ lam`, and
3. `∀ y : X, y ≠ x* → φ x* - (ε / lam) * dist x* y < φ y`. -/
theorem ekeland_variational_principle_eps {φ : X → ℝ}
    (hφ_lsc : LowerSemicontinuous φ) (hφ_bdd : BddBelow (Set.range φ))
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) {x₀ : X}
    (hx₀ : φ x₀ ≤ sInf (Set.range φ) + ε) :
    ∃ x : X, φ x ≤ φ x₀ ∧ dist x₀ x ≤ lam ∧
      ∀ y : X, y ≠ x → φ x - (ε / lam) * dist x y < φ y := by
  have hscale_pos : 0 < lam / ε := div_pos hlam hε
  let ψ : X → ℝ := fun z => (lam / ε) * φ z
  have hψ_lsc : LowerSemicontinuous ψ := fun z y hy => by
    have hy' : y / (lam / ε) < φ z := (div_lt_iff₀' hscale_pos).mpr hy
    filter_upwards [hφ_lsc z (y / (lam / ε)) hy'] with w hw
    exact (div_lt_iff₀' hscale_pos).mp hw
  have hψ_bdd : BddBelow (Set.range ψ) := by
    obtain ⟨M, hM⟩ := hφ_bdd
    refine ⟨(lam / ε) * M, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact mul_le_mul_of_nonneg_left (hM ⟨z, rfl⟩) (le_of_lt hscale_pos)
  obtain ⟨x, hx_dist, hx_max⟩ := ekeland_variational_principle hψ_lsc hψ_bdd x₀
  have hφ_le : φ x ≤ φ x₀ := by
    have h1 : 0 ≤ (lam / ε) * (φ x₀ - φ x) := by
      have : dist x₀ x ≤ (lam / ε) * φ x₀ - (lam / ε) * φ x := hx_dist
      linarith [dist_nonneg (x := x₀) (y := x)]
    have h2 : 0 ≤ φ x₀ - φ x := nonneg_of_mul_nonneg_right h1 hscale_pos
    linarith
  have hinf_le : sInf (Set.range φ) ≤ φ x := csInf_le hφ_bdd ⟨x, rfl⟩
  have hdist_le_lam : dist x₀ x ≤ lam := by
    have h1 : φ x₀ - φ x ≤ ε := by linarith
    have h2 : (lam / ε) * (φ x₀ - φ x) ≤ (lam / ε) * ε :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hscale_pos)
    have h3 : (lam / ε) * ε = lam := div_mul_cancel₀ _ (ne_of_gt hε)
    have h4 : dist x₀ x ≤ (lam / ε) * (φ x₀ - φ x) := by
      have : dist x₀ x ≤ (lam / ε) * φ x₀ - (lam / ε) * φ x := hx_dist
      linarith
    linarith
  refine ⟨x, hφ_le, hdist_le_lam, fun y hne => ?_⟩
  by_contra hle
  push Not at hle
  have hψ_le : dist x y ≤ ψ x - ψ y := by
    dsimp only [ψ]
    have h1 : (ε / lam) * dist x y ≤ φ x - φ y := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hscale_pos)
    have h3 : (lam / ε) * ((ε / lam) * dist x y) = dist x y := by
      field_simp [ne_of_gt hε, ne_of_gt hlam]
    linarith
  exact hne (hx_max y hψ_le)

/-- **Caristi's fixed-point theorem (from a given starting point)**: on a complete metric space
`X`, if `φ : X → ℝ` is lower semicontinuous and bounded below, `T : X → X` satisfies
`∀ x, dist x (T x) ≤ φ x - φ (T x)`, and `x₀ : X`, then there exists a fixed point `x*` of `T`
with `dist x₀ x* ≤ φ x₀ - φ x*`. -/
theorem caristi_fixed_point_from {φ : X → ℝ}
    (hφ_lsc : LowerSemicontinuous φ) (hφ_bdd : BddBelow (Set.range φ))
    {T : X → X} (hT : ∀ x : X, dist x (T x) ≤ φ x - φ (T x)) (x₀ : X) :
    ∃ x : X, T x = x ∧ dist x₀ x ≤ φ x₀ - φ x := by
  obtain ⟨x, hx_dist, hx_max⟩ := ekeland_variational_principle hφ_lsc hφ_bdd x₀
  exact ⟨x, hx_max (T x) (hT x), hx_dist⟩

/-- **Caristi's fixed-point theorem**: on a nonempty complete metric space `X`, if `φ : X → ℝ` is
lower semicontinuous and bounded below and `T : X → X` satisfies
`∀ x, dist x (T x) ≤ φ x - φ (T x)`, then `T` has a fixed point `∃ x : X, T x = x`. -/
theorem caristi_fixed_point [Nonempty X] {φ : X → ℝ}
    (hφ_lsc : LowerSemicontinuous φ) (hφ_bdd : BddBelow (Set.range φ))
    {T : X → X} (hT : ∀ x : X, dist x (T x) ≤ φ x - φ (T x)) :
    ∃ x : X, T x = x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, hx, _⟩ := caristi_fixed_point_from hφ_lsc hφ_bdd hT x₀
  exact ⟨x, hx⟩

end CompleteMetric

end Caristi

end
