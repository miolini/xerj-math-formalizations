module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steiner–Lehmus theorem

This file proves the Steiner–Lehmus theorem (`Q1631992` in the Xerj Math observatory / Mathlib
1000+ list) in both algebraic and Euclidean geometric forms:

* `SteinerLehmus.steiner_lehmus_sq_algebraic` and `SteinerLehmus.steiner_lehmus_algebraic`:
  for positive side lengths `a b c : ℝ` (with `a < b + c` and `b < c + a` for the `Real.sqrt`
  form), equal internal angle bisector lengths
  `Real.sqrt (b * c * (1 - (a / (b + c)) ^ 2)) = Real.sqrt (c * a * (1 - (b / (c + a)) ^ 2))`
  imply `a = b`.
* `SteinerLehmus.dist_bisector_sq` and `SteinerLehmus.dist_bisector_eq_sqrt`:
  internal angle bisector length formula
  `dist A D ^ 2 = dist A C * dist A B * (1 - (dist B C / (dist A C + dist A B)) ^ 2)`
  in an arbitrary real Euclidean affine space.
* `SteinerLehmus.steiner_lehmus`: **Steiner–Lehmus theorem** in an arbitrary real Euclidean affine
  space — if a non-degenerate triangle `A B C` has equal internal angle bisectors `dist A D = dist B E`
  (with `Sbtw ℝ B D C`, `Sbtw ℝ C E A`, `∠ B A D = ∠ D A C`, `∠ A B E = ∠ E B C`), then
  `dist A C = dist B C`.
* `SteinerLehmus.steiner_lehmus_openSegment`: version in a real inner product space `V`
  (in particular `EuclideanSpace ℝ (Fin 2)`) using `D ∈ openSegment ℝ B C` and
  `E ∈ openSegment ℝ C A`.
-/

open scoped EuclideanGeometry RealInnerProductSpace

namespace SteinerLehmus

section Helpers

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private lemma lineMap_vsub_eq {A B C : P} {t : ℝ} :
    AffineMap.lineMap B C t -ᵥ A = (1 - t) • (B -ᵥ A) + t • (C -ᵥ A) := by
  rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right C B A,
    smul_sub, sub_smul, one_smul]
  abel

private lemma inner_factorization (u v : V) (t : ℝ) :
    let w : V := (1 - t) • u + t • v
    ⟪u, w⟫ * ‖v‖ - ⟪w, v⟫ * ‖u‖ =
      ((1 - t) * ‖u‖ - t * ‖v‖) * (‖u‖ * ‖v‖ - ⟪u, v⟫) := by
  intro w
  dsimp only [w]
  rw [inner_add_right, inner_smul_right, inner_smul_right,
    inner_add_left, inner_smul_left, inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [RCLike.conj_to_real]
  ring

private lemma not_collinear_ne {A B C : P} (hnc : ¬ Collinear ℝ ({A, B, C} : Set P)) :
    A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    apply hnc
    have hset : ({A, A, C} : Set P) = {A, C} := by ext x; simp
    rw [hset]
    exact collinear_pair ℝ A C
  · rintro rfl
    apply hnc
    have hset : ({A, B, A} : Set P) = {A, B} := by ext x; simp [or_comm]
    rw [hset]
    exact collinear_pair ℝ A B
  · rintro rfl
    apply hnc
    have hset : ({A, B, B} : Set P) = {A, B} := by ext x; simp
    rw [hset]
    exact collinear_pair ℝ A B

private lemma inner_lt_norm_mul_of_not_collinear {A B C : P}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set P)) :
    ⟪B -ᵥ A, C -ᵥ A⟫ < ‖B -ᵥ A‖ * ‖C -ᵥ A‖ := by
  have ⟨hAB, hAC, _⟩ := not_collinear_ne hnc
  have hu_pos : 0 < ‖B -ᵥ A‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hAB.symm)
  have hle : ⟪B -ᵥ A, C -ᵥ A⟫ ≤ ‖B -ᵥ A‖ * ‖C -ᵥ A‖ := real_inner_le_norm _ _
  refine lt_of_le_of_ne hle fun heq => hnc ?_
  set u : V := B -ᵥ A
  set v : V := C -ᵥ A
  have hsq : ‖‖v‖ • u - ‖u‖ • v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _), inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    rw [heq]
    ring
  have hzero : ‖v‖ • u - ‖u‖ • v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hsmul : v = (‖v‖ / ‖u‖) • u := by
    have h1 : ‖u‖ • v = ‖v‖ • u := (sub_eq_zero.mp hzero).symm
    have h2 := congrArg ((‖u‖)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hu_pos), one_smul, smul_smul,
      inv_mul_eq_div] at h2
    exact h2
  refine (collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set P))).mpr ?_
  refine ⟨u, fun x hx => ?_⟩
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [u]⟩
  · exact ⟨‖v‖ / ‖u‖, by rw [← hsmul, vsub_vadd]⟩

private lemma bisector_param_eq {A B C D : P}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set P))
    (hD : Sbtw ℝ B D C) (hangle : ∠ B A D = ∠ D A C) :
    D = AffineMap.lineMap B C (dist A B / (dist A C + dist A B)) := by
  have ⟨hAB, hAC, _⟩ := not_collinear_ne hnc
  obtain ⟨t, _, hDt⟩ := hD.1
  have hAD : D ≠ A := by
    rintro rfl
    apply hnc
    have hD_mem : D ∈ affineSpan ℝ ({B, C} : Set P) := by
      rw [← hDt]
      exact AffineMap.lineMap_mem_affineSpan_pair t B C
    exact (collinear_insert_iff_of_mem_affineSpan hD_mem).mpr (collinear_pair ℝ B C)
  set u : V := B -ᵥ A
  set v : V := C -ᵥ A
  set w : V := D -ᵥ A
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hAB.symm)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hAC.symm)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hAD)
  have hw_eq : w = (1 - t) • u + t • v := by
    dsimp only [u, v, w]
    rw [← hDt]
    exact lineMap_vsub_eq
  have hcos : Real.cos (∠ B A D) = Real.cos (∠ D A C) := congrArg Real.cos hangle
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle,
    InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle] at hcos
  change ⟪u, w⟫ / (‖u‖ * ‖w‖) = ⟪w, v⟫ / (‖w‖ * ‖v‖) at hcos
  have hinner_eq : ⟪u, w⟫ * ‖v‖ = ⟪w, v⟫ * ‖u‖ := by
    have hmul := hcos
    field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos, ne_of_gt hw_pos] at hmul
    linarith
  have hfact := inner_factorization u v t
  dsimp only at hfact
  rw [← hw_eq, hinner_eq, sub_self] at hfact
  have hlt : ⟪u, v⟫ < ‖u‖ * ‖v‖ := inner_lt_norm_mul_of_not_collinear hnc
  have hne : ‖u‖ * ‖v‖ - ⟪u, v⟫ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  have ht_eq0 : (1 - t) * ‖u‖ - t * ‖v‖ = 0 :=
    (mul_eq_zero.mp hfact.symm).resolve_right hne
  have hden_pos : 0 < ‖v‖ + ‖u‖ := add_pos hv_pos hu_pos
  have ht_val : t = ‖u‖ / (‖v‖ + ‖u‖) := by
    field_simp [ne_of_gt hden_pos]
    linarith
  have hu_dist : ‖u‖ = dist A B := by
    dsimp only [u]; rw [← dist_eq_norm_vsub V, dist_comm]
  have hv_dist : ‖v‖ = dist A C := by
    dsimp only [v]; rw [← dist_eq_norm_vsub V, dist_comm]
  rw [← hDt, ht_val, hu_dist, hv_dist]

end Helpers

end SteinerLehmus

public section

namespace SteinerLehmus

/-- **Steiner–Lehmus theorem (algebraic squared form)**: for positive `a b c : ℝ`, if
`b * c * (1 - (a / (b + c)) ^ 2) = c * a * (1 - (b / (c + a)) ^ 2)`, then `a = b`. -/
theorem steiner_lehmus_sq_algebraic {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : b * c * (1 - (a / (b + c)) ^ 2) = c * a * (1 - (b / (c + a)) ^ 2)) :
    a = b := by
  have hbc_pos : 0 < b + c := by positivity
  have hca_pos : 0 < c + a := by positivity
  have hdiff : b * c * (1 - (a / (b + c)) ^ 2) - c * a * (1 - (b / (c + a)) ^ 2) =
      c * (a + b + c) * (b - a) * (c ^ 3 + (a + b) * c ^ 2 + 3 * a * b * c + a * b * (a + b)) /
        ((b + c) ^ 2 * (c + a) ^ 2) := by
    field_simp [ne_of_gt hbc_pos, ne_of_gt hca_pos]
    ring
  rw [heq, sub_self] at hdiff
  have hden_ne : (b + c) ^ 2 * (c + a) ^ 2 ≠ 0 := by positivity
  have hnum_zero : c * (a + b + c) * (b - a) *
      (c ^ 3 + (a + b) * c ^ 2 + 3 * a * b * c + a * b * (a + b)) = 0 :=
    (div_eq_zero_iff.mp hdiff.symm).resolve_right hden_ne
  have hpos1 : 0 < c * (a + b + c) := by positivity
  have hpos2 : 0 < c ^ 3 + (a + b) * c ^ 2 + 3 * a * b * c + a * b * (a + b) := by positivity
  have hba : b - a = 0 := by
    rcases mul_eq_zero.mp hnum_zero with h1 | h2
    · rcases mul_eq_zero.mp h1 with h11 | h12
      · exact absurd h11 (ne_of_gt hpos1)
      · exact h12
    · exact absurd h2 (ne_of_gt hpos2)
  linarith

/-- **Steiner–Lehmus theorem (algebraic square-root form)**: for positive triangle side lengths
`a b c : ℝ` with `a < b + c` and `b < c + a`, if the internal angle bisector lengths
`Real.sqrt (b * c * (1 - (a / (b + c)) ^ 2))` and `Real.sqrt (c * a * (1 - (b / (c + a)) ^ 2))`
are equal, then `a = b`. -/
theorem steiner_lehmus_algebraic {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbc : a < b + c) (hca : b < c + a)
    (heq : Real.sqrt (b * c * (1 - (a / (b + c)) ^ 2)) =
      Real.sqrt (c * a * (1 - (b / (c + a)) ^ 2))) :
    a = b := by
  have h1_nonneg : 0 ≤ b * c * (1 - (a / (b + c)) ^ 2) := by
    have hlt : a / (b + c) < 1 := (div_lt_one (by positivity)).mpr hbc
    have hsq : (a / (b + c)) ^ 2 ≤ 1 := by nlinarith [div_nonneg (le_of_lt ha) (by positivity : 0 ≤ b + c)]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
  have h2_nonneg : 0 ≤ c * a * (1 - (b / (c + a)) ^ 2) := by
    have hlt : b / (c + a) < 1 := (div_lt_one (by positivity)).mpr hca
    have hsq : (b / (c + a)) ^ 2 ≤ 1 := by nlinarith [div_nonneg (le_of_lt hb) (by positivity : 0 ≤ c + a)]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
  have hsq_eq : b * c * (1 - (a / (b + c)) ^ 2) = c * a * (1 - (b / (c + a)) ^ 2) := by
    have h := congrArg (· ^ 2) heq
    rwa [Real.sq_sqrt h1_nonneg, Real.sq_sqrt h2_nonneg] at h
  exact steiner_lehmus_sq_algebraic ha hb hc hsq_eq

section Euclidean

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- **Internal angle bisector length formula (squared)**: in a non-degenerate triangle `A B C`,
if `D` lies strictly between `B` and `C` and `∠ B A D = ∠ D A C`, then
`dist A D ^ 2 = dist A C * dist A B * (1 - (dist B C / (dist A C + dist A B)) ^ 2)`. -/
theorem dist_bisector_sq {A B C D : P}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set P))
    (hD : Sbtw ℝ B D C) (hangle : ∠ B A D = ∠ D A C) :
    dist A D ^ 2 = dist A C * dist A B * (1 - (dist B C / (dist A C + dist A B)) ^ 2) := by
  have ⟨hAB, hAC, _⟩ := not_collinear_ne hnc
  have hD_eq := bisector_param_eq hnc hD hangle
  set a : ℝ := dist B C
  set b : ℝ := dist A C
  set c : ℝ := dist A B
  have hb_pos : 0 < b := dist_pos.mpr hAC
  have hc_pos : 0 < c := dist_pos.mpr hAB
  have hbc_pos : 0 < b + c := add_pos hb_pos hc_pos
  set u : V := B -ᵥ A
  set v : V := C -ᵥ A
  have hu_norm : ‖u‖ = c := by dsimp only [u, c]; rw [← dist_eq_norm_vsub V, dist_comm]
  have hv_norm : ‖v‖ = b := by dsimp only [v, b]; rw [← dist_eq_norm_vsub V, dist_comm]
  have huv_norm : ‖v - u‖ = a := by
    dsimp only [u, v, a]
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V, dist_comm]
  have hinner : 2 * ⟪u, v⟫ = c ^ 2 + b ^ 2 - a ^ 2 := by
    have h := norm_sub_sq_real v u
    rw [huv_norm, hv_norm, hu_norm, real_inner_comm] at h
    linarith
  have hDA : D -ᵥ A = (b / (b + c)) • u + (c / (b + c)) • v := by
    rw [hD_eq, lineMap_vsub_eq]
    have h1 : 1 - c / (b + c) = b / (b + c) := by
      field_simp [ne_of_gt hbc_pos]
      ring
    rw [h1]
  have hdist_sq : dist A D ^ 2 = ‖D -ᵥ A‖ ^ 2 := by
    rw [dist_comm, dist_eq_norm_vsub V]
  rw [hdist_sq, hDA, norm_add_sq_real, norm_smul, norm_smul,
    Real.norm_of_nonneg (div_nonneg (le_of_lt hb_pos) (le_of_lt hbc_pos)),
    Real.norm_of_nonneg (div_nonneg (le_of_lt hc_pos) (le_of_lt hbc_pos)),
    hu_norm, hv_norm, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  have hinner' : ⟪u, v⟫ = (c ^ 2 + b ^ 2 - a ^ 2) / 2 := by linarith
  rw [hinner']
  field_simp [ne_of_gt hbc_pos]
  ring

/-- **Internal angle bisector length formula**: in a non-degenerate triangle `A B C`, if `D` lies
strictly between `B` and `C` and `∠ B A D = ∠ D A C`, then
`dist A D = Real.sqrt (dist A C * dist A B * (1 - (dist B C / (dist A C + dist A B)) ^ 2))`. -/
theorem dist_bisector_eq_sqrt {A B C D : P}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set P))
    (hD : Sbtw ℝ B D C) (hangle : ∠ B A D = ∠ D A C) :
    dist A D = Real.sqrt (dist A C * dist A B * (1 - (dist B C / (dist A C + dist A B)) ^ 2)) := by
  rw [← dist_bisector_sq hnc hD hangle, Real.sqrt_sq dist_nonneg]

/-- **Steiner–Lehmus theorem (Euclidean affine form)**: in a non-degenerate triangle `A B C` in
any real Euclidean affine space, if the internal angle bisectors `A D` (with `Sbtw ℝ B D C` and
`∠ B A D = ∠ D A C`) and `B E` (with `Sbtw ℝ C E A` and `∠ A B E = ∠ E B C`) have equal lengths
`dist A D = dist B E`, then `dist A C = dist B C`. -/
theorem steiner_lehmus {A B C D E : P}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set P))
    (hD : Sbtw ℝ B D C) (hE : Sbtw ℝ C E A)
    (hangleA : ∠ B A D = ∠ D A C)
    (hangleB : ∠ A B E = ∠ E B C)
    (heq : dist A D = dist B E) :
    dist A C = dist B C := by
  have ⟨hAB, hAC, hBC⟩ := not_collinear_ne hnc
  have hncB : ¬ Collinear ℝ ({B, C, A} : Set P) := by
    have hset : ({B, C, A} : Set P) = {A, B, C} := by ext x; simp [or_comm, or_left_comm]
    rw [hset]
    exact hnc
  have hAD_sq := dist_bisector_sq hnc hD hangleA
  have hangleB' : ∠ C B E = ∠ E B A := by
    rw [EuclideanGeometry.angle_comm C B E, EuclideanGeometry.angle_comm E B A]
    exact hangleB.symm
  have hBE_sq := dist_bisector_sq hncB hE hangleB'
  have hsq : dist A D ^ 2 = dist B E ^ 2 := by rw [heq]
  rw [hAD_sq, hBE_sq, dist_comm B A, dist_comm C A] at hsq
  have hsq' : dist A C * dist A B * (1 - (dist B C / (dist A C + dist A B)) ^ 2) =
      dist A B * dist B C * (1 - (dist A C / (dist A B + dist B C)) ^ 2) := by
    simpa [mul_comm, add_comm] using hsq
  have hba := steiner_lehmus_sq_algebraic (dist_pos.mpr hBC) (dist_pos.mpr hAC)
    (dist_pos.mpr hAB) hsq'
  exact hba.symm

/-- **Steiner–Lehmus theorem (inner product space / `openSegment` form)**: in any real inner
product space `V` (in particular `EuclideanSpace ℝ (Fin 2)`), if `A B C` are non-collinear and
`D ∈ openSegment ℝ B C`, `E ∈ openSegment ℝ C A` are internal angle bisectors with
`dist A D = dist B E`, then `dist A C = dist B C`. -/
theorem steiner_lehmus_openSegment {A B C D E : V}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set V))
    (hD : D ∈ openSegment ℝ B C) (hE : E ∈ openSegment ℝ C A)
    (hangleA : ∠ B A D = ∠ D A C)
    (hangleB : ∠ A B E = ∠ E B C)
    (heq : dist A D = dist B E) :
    dist A C = dist B C := by
  have ⟨_, hAC, hBC⟩ := not_collinear_ne hnc
  have hSbtw : ∀ {X Y Z : V}, Y ∈ openSegment ℝ X Z → X ≠ Z → Sbtw ℝ X Y Z := by
    intro X Y Z hY hXZ
    rw [openSegment_eq_image_lineMap] at hY
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hY
    refine ⟨⟨t, ⟨le_of_lt ht0, le_of_lt ht1⟩, rfl⟩, ?_, ?_⟩
    · intro h
      have h1 : t • (Z - X) = 0 := by
        simpa [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub] using sub_eq_zero.mpr h
      rcases smul_eq_zero.mp h1 with ht | hzx
      · linarith
      · exact hXZ (sub_eq_zero.mp hzx).symm
    · intro h
      have h1 : (1 - t) • (X - Z) = 0 := by
        have h2 : AffineMap.lineMap X Z t -ᵥ Z = 0 := sub_eq_zero.mpr h
        rw [AffineMap.lineMap_vsub_right] at h2
        exact h2
      rcases smul_eq_zero.mp h1 with ht | hxz
      · linarith
      · exact hXZ (sub_eq_zero.mp hxz)
  exact steiner_lehmus hnc (hSbtw hD hBC) (hSbtw hE hAC.symm) hangleA hangleB heq

end Euclidean

end SteinerLehmus

end
