module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Saccheri–Legendre Theorem

This file formalizes the **Saccheri–Legendre theorem** in neutral (absolute) geometry:
in any plane satisfying the axioms of neutral geometry (without the parallel postulate),
the sum of the interior angles of every triangle is at most `π`.

## Main results

- `SaccheriLegendre.NeutralPlane`: an axiomatic neutral plane structure capturing
  triangle non-collinearity, unoriented interior angles in `(0, π)`, Euclid's exterior
  angle inequality (`∠A + ∠B < π`), and Legendre's median-doubling construction
  (midpoint + reflection + SAS angle congruence + angle addition).
- `SaccheriLegendre.legendre_bisection`: one step of Legendre's construction preserves
  the triangle's angle sum while halving one of the two angles at the bisected vertex.
- `SaccheriLegendre.iterated_bisection`: iterating `n` times produces a triangle with the
  same angle sum and one angle at most `α / 2 ^ n`.
- `SaccheriLegendre.saccheri_legendre_theorem`: **Saccheri–Legendre theorem**:
  for every non-collinear triangle `A B C` in a `NeutralPlane`,
  `angle C A B + angle A B C + angle B C A ≤ Real.pi`.
- `SaccheriLegendre.saccheri_quadrilateral_summit_le_pi`: in a Saccheri quadrilateral
  (two right base angles), the sum of the two summit angles is at most `π`.
- `SaccheriLegendre.euclideanNeutralPlane`: an explicit `NeutralPlane` instance on
  `EuclideanSpace ℝ (Fin 2)` proving consistency/non-vacuity of the axioms.
- `SaccheriLegendre.euclidean_angle_sum_le_pi`: Euclidean special case (`= π`, hence `≤ π`).
-/

public section

namespace SaccheriLegendre

open Real

/-- A neutral (absolute) plane: a geometry satisfying triangle non-collinearity,
unoriented interior angles in `(0, π)`, the exterior angle theorem (`∠A + ∠B < π`),
and Legendre's median-doubling construction (midpoint, reflection, SAS congruence,
and interior angle addition) — without assuming the parallel postulate. -/
class NeutralPlane (P : Type*) where
  /-- Non-collinearity predicate on triples of points (forming a non-degenerate triangle). -/
  NonCollinear : P → P → P → Prop
  /-- `NonCollinear` is invariant under cyclic permutation of vertices. -/
  nonCollinear_rot : ∀ {A B C : P}, NonCollinear A B C → NonCollinear B C A
  /-- `NonCollinear` is invariant under swapping the last two vertices. -/
  nonCollinear_swap : ∀ {A B C : P}, NonCollinear A B C → NonCollinear A C B
  /-- Unoriented interior angle `angle A B C` at vertex `B`. -/
  angle : P → P → P → ℝ
  /-- Angle symmetry: `angle A B C = angle C B A`. -/
  angle_comm : ∀ A B C : P, angle A B C = angle C B A
  /-- Interior angles of a non-collinear triangle are strictly positive. -/
  angle_pos : ∀ {A B C : P}, NonCollinear A B C → 0 < angle A B C
  /-- Exterior angle theorem (Euclid I.16, valid in neutral geometry):
  the sum of any two interior angles of a non-collinear triangle is strictly less than `π`. -/
  exterior_angle_lt_pi : ∀ {A B C : P}, NonCollinear A B C →
    angle C A B + angle A B C < Real.pi
  /-- Midpoint of segment `B C` (or point `M` on `B C` used in Legendre's construction). -/
  midpoint : P → P → P
  /-- Reflection of `A` across `M` (so `M` is the midpoint of `A D`). -/
  reflect : P → P → P
  /-- Legendre's median construction `D = reflect (midpoint B C) A` yields a
  non-collinear triangle `A D C`. -/
  legendre_nonCollinear : ∀ {A B C : P}, NonCollinear A B C →
    NonCollinear A (reflect (midpoint B C) A) C
  /-- Angle addition at `A`: ray `AD` lies in the interior of `∠CAB`. -/
  legendre_angle_add_A : ∀ {A B C : P}, NonCollinear A B C →
    let D := reflect (midpoint B C) A
    angle C A D + angle D A B = angle C A B
  /-- Angle addition at `C`: ray `CB` lies in the interior of `∠ACD`. -/
  legendre_angle_add_C : ∀ {A B C : P}, NonCollinear A B C →
    let D := reflect (midpoint B C) A
    angle A C D = angle A C B + angle B C D
  /-- SAS congruence `△ABM ≅ △DCM` gives `∠ADC = ∠DAB`. -/
  legendre_sas_D : ∀ {A B C : P}, NonCollinear A B C →
    let D := reflect (midpoint B C) A
    angle A D C = angle D A B
  /-- SAS congruence `△ABM ≅ △DCM` gives `∠BCD = ∠ABC`. -/
  legendre_sas_C : ∀ {A B C : P}, NonCollinear A B C →
    let D := reflect (midpoint B C) A
    angle B C D = angle A B C

section NeutralTheorems

variable {P : Type*} [NeutralPlane P]

private lemma nonCollinear_perm132 {A B C : P} (h : NeutralPlane.NonCollinear A B C) :
    NeutralPlane.NonCollinear A C B :=
  NeutralPlane.nonCollinear_swap h

private lemma nonCollinear_perm231 {A B C : P} (h : NeutralPlane.NonCollinear A B C) :
    NeutralPlane.NonCollinear B C A :=
  NeutralPlane.nonCollinear_rot h

private lemma nonCollinear_perm312 {A B C : P} (h : NeutralPlane.NonCollinear A B C) :
    NeutralPlane.NonCollinear C A B :=
  NeutralPlane.nonCollinear_rot (NeutralPlane.nonCollinear_rot h)

/-- **Legendre's bisection lemma**: given any non-collinear triangle `A B C`, there exists
a non-collinear triangle `A' B' C'` with the exact same angle sum and with
`angle C' A' B' ≤ angle C A B / 2`. -/
theorem legendre_bisection {A B C : P} (h : NeutralPlane.NonCollinear A B C) :
    ∃ A' B' C' : P, NeutralPlane.NonCollinear A' B' C' ∧
      NeutralPlane.angle C' A' B' + NeutralPlane.angle A' B' C' + NeutralPlane.angle B' C' A' =
        NeutralPlane.angle C A B + NeutralPlane.angle A B C + NeutralPlane.angle B C A ∧
      NeutralPlane.angle C' A' B' ≤ NeutralPlane.angle C A B / 2 := by
  let D := NeutralPlane.reflect (NeutralPlane.midpoint B C) A
  have hADC : NeutralPlane.NonCollinear A D C := NeutralPlane.legendre_nonCollinear h
  have hA := NeutralPlane.legendre_angle_add_A h
  have hC := NeutralPlane.legendre_angle_add_C h
  have hD := NeutralPlane.legendre_sas_D h
  have hB := NeutralPlane.legendre_sas_C h
  dsimp only at hA hC hD hB
  have hsum : NeutralPlane.angle C A D + NeutralPlane.angle A D C + NeutralPlane.angle D C A =
      NeutralPlane.angle C A B + NeutralPlane.angle A B C + NeutralPlane.angle B C A := by
    rw [NeutralPlane.angle_comm D C A, hC, hD, NeutralPlane.angle_comm A C B, hB]
    linarith [hA]
  by_cases hle : NeutralPlane.angle C A D ≤ NeutralPlane.angle D A B
  · refine ⟨A, D, C, hADC, hsum, by linarith⟩
  · have hlt : NeutralPlane.angle A D C ≤ NeutralPlane.angle C A B / 2 := by
      rw [hD]; linarith
    refine ⟨D, C, A, nonCollinear_perm231 hADC, ?_, hlt⟩
    linarith [hsum]

/-- **Iterated Legendre bisection**: for every `n : ℕ` and non-collinear triangle `A B C`,
there exists a non-collinear triangle `A' B' C'` with the same angle sum and
`angle C' A' B' ≤ angle C A B / 2 ^ n`. -/
theorem iterated_bisection (n : ℕ) {A B C : P} (h : NeutralPlane.NonCollinear A B C) :
    ∃ A' B' C' : P, NeutralPlane.NonCollinear A' B' C' ∧
      NeutralPlane.angle C' A' B' + NeutralPlane.angle A' B' C' + NeutralPlane.angle B' C' A' =
        NeutralPlane.angle C A B + NeutralPlane.angle A B C + NeutralPlane.angle B C A ∧
      NeutralPlane.angle C' A' B' ≤ NeutralPlane.angle C A B / 2 ^ n := by
  induction n generalizing A B C with
  | zero =>
    exact ⟨A, B, C, h, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨A₁, B₁, C₁, h₁, hsum₁, hle₁⟩ := ih h
    obtain ⟨A₂, B₂, C₂, h₂, hsum₂, hle₂⟩ := legendre_bisection h₁
    refine ⟨A₂, B₂, C₂, h₂, hsum₂.trans hsum₁, ?_⟩
    have hpow : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := by ring
    rw [hpow, ← div_div]
    exact hle₂.trans (div_le_div_of_nonneg_right hle₁ (by norm_num))

/-- **Saccheri–Legendre theorem**: in any neutral plane, the sum of the interior angles
of every non-collinear triangle is at most `π`. -/
theorem saccheri_legendre_theorem {A B C : P} (h : NeutralPlane.NonCollinear A B C) :
    NeutralPlane.angle C A B + NeutralPlane.angle A B C + NeutralPlane.angle B C A ≤ Real.pi := by
  by_contra hgt
  push Not at hgt
  set δ := NeutralPlane.angle C A B + NeutralPlane.angle A B C + NeutralPlane.angle B C A - Real.pi
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hm_pos : 0 < max (NeutralPlane.angle C A B) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hm_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  have hα_pos : 0 < NeutralPlane.angle C A B :=
    NeutralPlane.angle_pos (nonCollinear_perm312 h)
  have hsmall : NeutralPlane.angle C A B / 2 ^ n < δ := by
    have h1 : (1 / 2 : ℝ) ^ n * max (NeutralPlane.angle C A B) 1 < δ := by
      have := mul_lt_mul_of_pos_right hn hm_pos
      rwa [div_mul_cancel₀ _ hm_pos.ne'] at this
    have h2 : NeutralPlane.angle C A B / 2 ^ n ≤ (1 / 2 : ℝ) ^ n * max (NeutralPlane.angle C A B) 1 := by
      rw [one_div, inv_pow, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    exact lt_of_le_of_lt h2 h1
  obtain ⟨A', B', C', h', hsum', hle'⟩ := iterated_bisection n h
  have h_ext := NeutralPlane.exterior_angle_lt_pi (nonCollinear_perm231 h')
  linarith

/-- **Saccheri quadrilateral summit-angle bound**: in any neutral plane, if `A B C D` is a
quadrilateral split along diagonal `A C` into non-collinear triangles `A B C` and `A C D`,
with base angles `∠DAB = π / 2` (`∠DAC + ∠CAB = π / 2`) and `∠ABC = π / 2`, then the
summit angles `∠BCD` (`∠BCA + ∠ACD`) and `∠CDA` satisfy `∠BCD + ∠CDA ≤ π`. -/
theorem saccheri_quadrilateral_summit_le_pi {A B C D : P}
    (hABC : NeutralPlane.NonCollinear A B C)
    (hACD : NeutralPlane.NonCollinear A C D)
    (h_right_B : NeutralPlane.angle A B C = Real.pi / 2)
    (h_right_A : NeutralPlane.angle C A B + NeutralPlane.angle D A C = Real.pi / 2) :
    (NeutralPlane.angle B C A + NeutralPlane.angle A C D) + NeutralPlane.angle C D A ≤ Real.pi := by
  have h1 := saccheri_legendre_theorem hABC
  have h2 := saccheri_legendre_theorem hACD
  linarith

end NeutralTheorems

section EuclideanInstance

open EuclideanGeometry
open scoped NNReal

lemma not_collinear_rot {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B C : V} (h : ¬Collinear ℝ ({A, B, C} : Set V)) : ¬Collinear ℝ ({B, C, A} : Set V) := by
  have heq : ({B, C, A} : Set V) = {A, B, C} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rwa [heq]

lemma not_collinear_swap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B C : V} (h : ¬Collinear ℝ ({A, B, C} : Set V)) : ¬Collinear ℝ ({A, C, B} : Set V) := by
  have heq : ({A, C, B} : Set V) = {A, B, C} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rwa [heq]

lemma ne₁₂_of_nc {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B C : V} (h : ¬Collinear ℝ ({A, B, C} : Set V)) : A ≠ B := by
  rintro rfl
  apply h
  have heq : ({A, A, C} : Set V) = {A, C} := by ext x; simp
  rw [heq]
  exact collinear_pair ℝ A C

lemma ne₁₃_of_nc {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B C : V} (h : ¬Collinear ℝ ({A, B, C} : Set V)) : A ≠ C :=
  ne₁₂_of_nc (not_collinear_swap h)

lemma ne₂₃_of_nc {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B C : V} (h : ¬Collinear ℝ ({A, B, C} : Set V)) : B ≠ C :=
  ne₁₂_of_nc (not_collinear_rot h)

lemma euclidean_angle_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B C : V} (h : ¬Collinear ℝ ({A, B, C} : Set V)) : 0 < ∠ A B C := by
  rw [lt_iff_le_and_ne]
  refine ⟨EuclideanGeometry.angle_nonneg _ _ _, fun heq => h ?_⟩
  exact collinear_of_angle_eq_zero heq.symm

lemma mem_span_nnreal_add {V : Type*} [AddCommGroup V] [Module ℝ V] (u v : V) :
    u + v ∈ Submodule.span ℝ≥0 ({u, v} : Set V) := by
  rw [Submodule.mem_span_pair]
  exact ⟨1, 1, by simp⟩

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` is a `NeutralPlane`. -/
noncomputable instance euclideanNeutralPlane : NeutralPlane (EuclideanSpace ℝ (Fin 2)) where
  NonCollinear A B C := ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))
  nonCollinear_rot h := not_collinear_rot h
  nonCollinear_swap h := not_collinear_swap h
  angle := EuclideanGeometry.angle
  angle_comm := EuclideanGeometry.angle_comm
  angle_pos h := euclidean_angle_pos h
  exterior_angle_lt_pi {A B C} h := by
    have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi C (ne₁₂_of_nc h).symm
    have hpos : 0 < ∠ B C A := euclidean_angle_pos (not_collinear_rot h)
    linarith
  midpoint := midpoint ℝ
  reflect M A := (2 : ℝ) • M - A
  legendre_nonCollinear {A B C} h := by
    set D : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • midpoint ℝ B C - A
    have hD : D = B + C - A := by
      simp only [D, midpoint_eq_smul_add, smul_smul]; norm_num
    intro hcol
    apply h
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
    obtain ⟨p₀, v, hv⟩ := hcol
    obtain ⟨rA, hrA⟩ := hv A (by simp)
    obtain ⟨rD, hrD⟩ := hv D (by simp)
    obtain ⟨rC, hrC⟩ := hv C (by simp)
    refine ⟨p₀, v, fun x hx => ?_⟩
    rcases hx with hA | hB' | hC
    · rw [hA]; exact ⟨rA, hrA⟩
    · rw [hB']
      refine ⟨rD + rA - rC, ?_⟩
      have hB : B = D + A - C := by rw [hD]; abel
      rw [hB, hrD, hrA, hrC]
      simp only [vadd_eq_add]
      module
    · rw [hC]; exact ⟨rC, hrC⟩
  legendre_angle_add_A {A B C} h := by
    set D : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • midpoint ℝ B C - A
    have hDA : D - A = (C - A) + (B - A) := by
      simp only [D, midpoint_eq_smul_add, smul_smul]; norm_num; abel
    have hne : D - A ≠ 0 := by
      intro h0
      apply h
      have hCB : C - A = -(B - A) := eq_neg_iff_add_eq_zero.mpr (hDA ▸ h0)
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨A, B - A, fun x hx => ?_⟩
      rcases hx with hA | hB' | hC
      · rw [hA]; exact ⟨0, by simp⟩
      · rw [hB']; exact ⟨1, by simp⟩
      · rw [hC]; exact ⟨-1, by simp only [vadd_eq_add, neg_one_smul, ← hCB]; abel⟩
    dsimp only
    simp only [EuclideanGeometry.angle, vsub_eq_sub]
    symm
    rw [InnerProductGeometry.angle_eq_angle_add_angle_iff hne]
    right
    rw [hDA]
    exact mem_span_nnreal_add (C - A) (B - A)
  legendre_angle_add_C {A B C} h := by
    set D : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • midpoint ℝ B C - A
    have hBC : B - C = (A - C) + (D - C) := by
      simp only [D, midpoint_eq_smul_add, smul_smul]; norm_num; abel
    have hne : B - C ≠ 0 := sub_ne_zero.mpr (ne₂₃_of_nc h)
    dsimp only
    simp only [EuclideanGeometry.angle, vsub_eq_sub]
    rw [InnerProductGeometry.angle_eq_angle_add_angle_iff hne]
    right
    rw [hBC]
    exact mem_span_nnreal_add (A - C) (D - C)
  legendre_sas_D {A B C} _ := by
    set D : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • midpoint ℝ B C - A
    have h1 : A - D = -(D - A) := by abel
    have h2 : C - D = -(B - A) := by
      simp only [D, midpoint_eq_smul_add, smul_smul]; norm_num; abel
    dsimp only
    simp only [EuclideanGeometry.angle, vsub_eq_sub, h1, h2, InnerProductGeometry.angle_neg_neg]
  legendre_sas_C {A B C} _ := by
    set D : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • midpoint ℝ B C - A
    have h1 : B - C = -(C - B) := by abel
    have h2 : D - C = -(A - B) := by
      simp only [D, midpoint_eq_smul_add, smul_smul]; norm_num; abel
    dsimp only
    simp only [EuclideanGeometry.angle, vsub_eq_sub, h1, h2, InnerProductGeometry.angle_neg_neg,
      InnerProductGeometry.angle_comm]

/-- **Euclidean Saccheri–Legendre corollary**: for any non-collinear triangle in `ℝ²`,
the angle sum is at most `π` (and in fact equals `π`). -/
theorem euclidean_angle_sum_le_pi {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∠ C A B + ∠ A B C + ∠ B C A ≤ Real.pi :=
  saccheri_legendre_theorem (P := EuclideanSpace ℝ (Fin 2)) h

end EuclideanInstance

end SaccheriLegendre

end