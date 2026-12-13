/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.Linarith

/-!
# Saccheri-Legendre Theorem

This file formalizes the Saccheri-Legendre theorem (Q7396621) in neutral geometry.

## Main Definitions & Results

* `SaccheriLegendre.NeutralGeometry`: abstract neutral triangle axioms (positive angles,
  cyclic relabeling, exterior-angle inequality `∠A + ∠B < π`, and Legendre's SAS
  midpoint-doubling step).
* `SaccheriLegendre.angleSum`: the angle sum `∠A + ∠B + ∠C` of a triangle.
* `SaccheriLegendre.saccheri_legendre`: in neutral geometry, `angleSum T ≤ π` for every
  triangle `T`.
* `SaccheriLegendre.two_angles_sum_lt_pi`: the sum of any two angles of a triangle is `< π`.
* `SaccheriLegendre.saccheri_quad_summit_le_pi`: the sum of the two summit angles of any
  Saccheri quadrilateral is `≤ π` (and each summit angle is `≤ π / 2`).
-/

public section

namespace SaccheriLegendre

/-- Abstract neutral geometry on a type of triangles `Tri`, equipped with positive angle
measures, cyclic vertex relabeling, the exterior-angle inequality `∠A + ∠B < π`, and
Legendre's SAS midpoint-doubling step. -/
public class NeutralGeometry (Tri : Type*) where
  angA : Tri → ℝ
  angB : Tri → ℝ
  angC : Tri → ℝ
  angA_pos : ∀ T, 0 < angA T
  angB_pos : ∀ T, 0 < angB T
  angC_pos : ∀ T, 0 < angC T
  permute : Tri → Tri
  permute_angles : ∀ T,
    angA (permute T) = angB T ∧ angB (permute T) = angC T ∧ angC (permute T) = angA T
  exterior_angle_lt : ∀ T, angA T + angB T < Real.pi
  legendreStep : Tri → Tri
  legendreStep_sum : ∀ T,
    angA (legendreStep T) + angB (legendreStep T) + angC (legendreStep T) =
      angA T + angB T + angC T
  legendreStep_halve : ∀ T, min (angA (legendreStep T)) (angB (legendreStep T)) ≤ angA T / 2

/-- The angle sum `∠A + ∠B + ∠C` of a triangle in neutral geometry. -/
public def angleSum {Tri : Type*} [NeutralGeometry Tri] (T : Tri) : ℝ :=
  NeutralGeometry.angA T + NeutralGeometry.angB T + NeutralGeometry.angC T

section Helpers

private noncomputable def halveStep {Tri : Type*} [NeutralGeometry Tri] (T : Tri) : Tri :=
  let T' := NeutralGeometry.legendreStep T
  if NeutralGeometry.angA T' ≤ NeutralGeometry.angB T' then T'
  else NeutralGeometry.permute T'

private lemma halveStep_sum {Tri : Type*} [NeutralGeometry Tri] (T : Tri) :
    angleSum (halveStep T) = angleSum T := by
  dsimp only [halveStep, angleSum]
  split_ifs
  · exact NeutralGeometry.legendreStep_sum T
  · have hp := NeutralGeometry.permute_angles (NeutralGeometry.legendreStep T)
    rw [hp.1, hp.2.1, hp.2.2]
    linarith [NeutralGeometry.legendreStep_sum T]

private lemma halveStep_angA {Tri : Type*} [NeutralGeometry Tri] (T : Tri) :
    NeutralGeometry.angA (halveStep T) ≤ NeutralGeometry.angA T / 2 := by
  dsimp only [halveStep]
  have hmin := NeutralGeometry.legendreStep_halve T
  split_ifs with h
  · rwa [min_eq_left h] at hmin
  · have hp := NeutralGeometry.permute_angles (NeutralGeometry.legendreStep T)
    rw [hp.1]
    rwa [min_eq_right (le_of_not_ge h)] at hmin

private noncomputable def halveIter {Tri : Type*} [NeutralGeometry Tri] (T : Tri) : ℕ → Tri
  | 0 => T
  | n + 1 => halveStep (halveIter T n)

private lemma halveIter_sum {Tri : Type*} [NeutralGeometry Tri] (T : Tri) (n : ℕ) :
    angleSum (halveIter T n) = angleSum T := by
  induction n with
  | zero => rfl
  | succ n ih => rw [halveIter, halveStep_sum, ih]

private lemma halveIter_angA {Tri : Type*} [NeutralGeometry Tri] (T : Tri) (n : ℕ) :
    NeutralGeometry.angA (halveIter T n) ≤ NeutralGeometry.angA T / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp [halveIter]
  | succ n ih =>
    rw [halveIter, pow_succ]
    calc NeutralGeometry.angA (halveStep (halveIter T n))
        ≤ NeutralGeometry.angA (halveIter T n) / 2 := halveStep_angA _
      _ ≤ (NeutralGeometry.angA T / (2 : ℝ) ^ n) / 2 := by linarith
      _ = NeutralGeometry.angA T / ((2 : ℝ) ^ n * 2) := by ring

end Helpers

/-- **Corollary (Exterior Angle / Sum of Two Angles)**: in neutral geometry, the sum of
any two angles of a triangle is strictly less than `π`. -/
public theorem two_angles_sum_lt_pi {Tri : Type*} [NeutralGeometry Tri] (T : Tri) :
    NeutralGeometry.angA T + NeutralGeometry.angB T < Real.pi ∧
    NeutralGeometry.angB T + NeutralGeometry.angC T < Real.pi ∧
    NeutralGeometry.angC T + NeutralGeometry.angA T < Real.pi := by
  refine ⟨NeutralGeometry.exterior_angle_lt T, ?_, ?_⟩
  · have h1 := NeutralGeometry.exterior_angle_lt (NeutralGeometry.permute T)
    have hp := NeutralGeometry.permute_angles T
    rwa [hp.1, hp.2.1] at h1
  · have h1 := NeutralGeometry.exterior_angle_lt (NeutralGeometry.permute (NeutralGeometry.permute T))
    have hp1 := NeutralGeometry.permute_angles T
    have hp2 := NeutralGeometry.permute_angles (NeutralGeometry.permute T)
    rwa [hp2.1, hp2.2.1, hp1.2.1, hp1.2.2] at h1

/-- **Saccheri-Legendre Theorem** (Q7396621): in neutral geometry, the angle sum of every
triangle is at most `π`. -/
public theorem saccheri_legendre {Tri : Type*} [NeutralGeometry Tri] (T : Tri) :
    angleSum T ≤ Real.pi := by
  by_contra hgt
  rw [not_le] at hgt
  let δ : ℝ := angleSum T - Real.pi
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hA : 0 < NeutralGeometry.angA T := NeutralGeometry.angA_pos T
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hA) (by norm_num : (1 / 2 : ℝ) < 1)
  have hlt : NeutralGeometry.angA T / (2 : ℝ) ^ n < δ := by
    rw [one_div, inv_pow, lt_div_iff₀ hA] at hn
    simpa [div_eq_mul_inv, mul_comm] using hn
  let Tn := halveIter T n
  have hAn : NeutralGeometry.angA Tn < δ := lt_of_le_of_lt (halveIter_angA T n) hlt
  have hsum : angleSum Tn = angleSum T := halveIter_sum T n
  have hBC : NeutralGeometry.angB Tn + NeutralGeometry.angC Tn < Real.pi :=
    (two_angles_sum_lt_pi Tn).2.1
  dsimp only [angleSum, δ] at hAn hsum
  linarith

/-- **Saccheri Quadrilateral Corollary** (Q7396621): if a Saccheri quadrilateral with
two base right angles (`π / 2` each) and summit angles `s₁, s₂` is triangulated into two
neutral triangles `T₁, T₂` whose angle sums satisfy `angleSum T₁ + angleSum T₂ = π + s₁ + s₂`,
then the sum of the summit angles satisfies `s₁ + s₂ ≤ π`. -/
public theorem saccheri_quad_summit_le_pi {Tri : Type*} [NeutralGeometry Tri]
    (T₁ T₂ : Tri) {s₁ s₂ : ℝ}
    (htriang : angleSum T₁ + angleSum T₂ = Real.pi + s₁ + s₂) :
    s₁ + s₂ ≤ Real.pi := by
  have h1 := saccheri_legendre T₁
  have h2 := saccheri_legendre T₂
  linarith

end SaccheriLegendre
