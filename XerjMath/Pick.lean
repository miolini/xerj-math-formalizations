module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pick's theorem

This file proves Pick's theorem (`Q646523` in the Xerj Math observatory) for arbitrary
non-degenerate lattice triangles and triangulated lattice polygons in `ℤ × ℤ`.

Main results:

* `Pick.area₂`: twice the Euclidean area of a lattice triangle `A B C : ℤ × ℤ`,
  `((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)).natAbs`.
* `Pick.card_openSegment_lattice`: the number of lattice points on the open segment
  between distinct lattice points `A ≠ B` is `Int.gcd (B.1 - A.1) (B.2 - A.2) - 1`.
* `Pick.card_boundary_triangle`: the number of lattice points on the boundary of a
  non-degenerate lattice triangle `ABC` is
  `Int.gcd (B.1 - A.1) (B.2 - A.2) + Int.gcd (C.1 - B.1) (C.2 - B.2) + Int.gcd (A.1 - C.1) (A.2 - C.2)`.
* `Pick.pick_triangle`: **Pick's theorem for lattice triangles** — for any non-collinear
  `A B C : ℤ × ℤ` (`area₂ A B C ≠ 0`),
  `area₂ A B C = 2 * I + B - 2` (and in `ℝ`, `(area₂ A B C : ℝ) / 2 = I + B / 2 - 1`),
  where `I` is the number of lattice points strictly inside `ABC` and `B` is the number of
  lattice points on the boundary of `ABC`.
* `Pick.pick_gluing`: additivity of Pick's functional `2 * I + B - 2` when gluing two
  lattice regions along a shared boundary arc of `m ≥ 2` lattice points.
* `Pick.pick_polygon_of_triangulation`: **Pick's theorem for triangulated lattice polygons**.
-/

open Set

public section

namespace Pick

/-- Embed a lattice point `P : ℤ × ℤ` into the Euclidean plane `ℝ × ℝ`. -/
def toReal (P : ℤ × ℤ) : ℝ × ℝ := ((P.1 : ℝ), (P.2 : ℝ))

/-- Twice the signed area (2D cross product) of the triangle `A B C : ℤ × ℤ`. -/
def signedArea₂ (A B C : ℤ × ℤ) : ℤ :=
  (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

/-- Twice the unsigned area of the lattice triangle `A B C : ℤ × ℤ`. -/
def area₂ (A B C : ℤ × ℤ) : ℕ :=
  (signedArea₂ A B C).natAbs

/-- The set of lattice points strictly on the open segment between `A` and `B`. -/
def openSegLattice (A B : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {P : ℤ × ℤ | toReal P ∈ openSegment ℝ (toReal A) (toReal B)}

/-- The set of lattice points on the closed boundary of the triangle `A B C`. -/
def boundaryLattice (A B C : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {P : ℤ × ℤ | toReal P ∈ segment ℝ (toReal A) (toReal B) ∪
    segment ℝ (toReal B) (toReal C) ∪ segment ℝ (toReal C) (toReal A)}

/-- The set of lattice points strictly in the interior of the triangle `A B C`. -/
def interiorLattice (A B C : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {P : ℤ × ℤ | toReal P ∈ convexHull ℝ ({toReal A, toReal B, toReal C} : Set (ℝ × ℝ)) ∧
    P ∉ boundaryLattice A B C}

end Pick

end

namespace Pick

/-! ### Barycentric coordinates and characterizations -/

private lemma toReal_injective : Function.Injective toReal := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  simp only [toReal, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

private lemma signedArea₂_sum (A B C P : ℤ × ℤ) :
    signedArea₂ P B C + signedArea₂ A P C + signedArea₂ A B P = signedArea₂ A B C := by
  simp only [signedArea₂]; ring

private lemma signedArea₂_swap₂₃ (A B C : ℤ × ℤ) :
    signedArea₂ A C B = -signedArea₂ A B C := by
  simp only [signedArea₂]; ring

private lemma signedArea₂_cyc (A B C : ℤ × ℤ) :
    signedArea₂ B C A = signedArea₂ A B C := by
  simp only [signedArea₂]; ring

private lemma cramer_identity (A B C P : ℤ × ℤ) :
    (signedArea₂ A B C : ℝ) * (P.1 : ℝ) =
      (signedArea₂ P B C : ℝ) * (A.1 : ℝ) +
      (signedArea₂ A P C : ℝ) * (B.1 : ℝ) +
      (signedArea₂ A B P : ℝ) * (C.1 : ℝ) ∧
    (signedArea₂ A B C : ℝ) * (P.2 : ℝ) =
      (signedArea₂ P B C : ℝ) * (A.2 : ℝ) +
      (signedArea₂ A P C : ℝ) * (B.2 : ℝ) +
      (signedArea₂ A B P : ℝ) * (C.2 : ℝ) := by
  simp only [signedArea₂]; push_cast; constructor <;> ring

private lemma mem_segment_iff_bary {A B P : ℤ × ℤ} :
    toReal P ∈ segment ℝ (toReal A) (toReal B) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        (P.1 : ℝ) = (1 - t) * A.1 + t * B.1 ∧ (P.2 : ℝ) = (1 - t) * A.2 + t * B.2 := by
  simp only [segment_eq_image, Set.mem_image, Set.mem_Icc, toReal, Prod.smul_mk, smul_eq_mul,
    Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, h1, h2⟩
    exact ⟨t, ht0, ht1, h1.symm, h2.symm⟩
  · rintro ⟨t, ht0, ht1, h1, h2⟩
    exact ⟨t, ⟨ht0, ht1⟩, h1.symm, h2.symm⟩

private lemma mem_openSegment_iff_bary {A B P : ℤ × ℤ} :
    toReal P ∈ openSegment ℝ (toReal A) (toReal B) ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        (P.1 : ℝ) = (1 - t) * A.1 + t * B.1 ∧ (P.2 : ℝ) = (1 - t) * A.2 + t * B.2 := by
  simp only [openSegment_eq_image, Set.mem_image, Set.mem_Ioo, toReal, Prod.smul_mk, smul_eq_mul,
    Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, h1, h2⟩
    exact ⟨t, ht0, ht1, h1.symm, h2.symm⟩
  · rintro ⟨t, ht0, ht1, h1, h2⟩
    exact ⟨t, ⟨ht0, ht1⟩, h1.symm, h2.symm⟩

private lemma mem_convexHull_triangle_iff {A B C P : ℤ × ℤ} (hpos : 0 < signedArea₂ A B C) :
    toReal P ∈ convexHull ℝ ({toReal A, toReal B, toReal C} : Set (ℝ × ℝ)) ↔
      0 ≤ signedArea₂ P B C ∧ 0 ≤ signedArea₂ A P C ∧ 0 ≤ signedArea₂ A B P := by
  have hDR : (0 : ℝ) < (signedArea₂ A B C : ℝ) := by exact_mod_cast hpos
  constructor
  · intro hmem
    have hsub : convexHull ℝ ({toReal A, toReal B, toReal C} : Set (ℝ × ℝ)) ⊆
        {x : ℝ × ℝ |
          0 ≤ (B.1 - x.1) * (C.2 - x.2) - (B.2 - x.2) * (C.1 - x.1) ∧
          0 ≤ (x.1 - A.1) * (C.2 - A.2) - (x.2 - A.2) * (C.1 - A.1) ∧
          0 ≤ (B.1 - A.1) * (x.2 - A.2) - (B.2 - A.2) * (x.1 - A.1)} := by
      refine convexHull_min ?_ ?_
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [Set.mem_ofPred_eq, toReal]
        · refine ⟨?_, by ring_nf; linarith, by ring_nf; linarith⟩
          have : ((B.1 : ℝ) - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) =
              signedArea₂ A B C := by simp [signedArea₂]
          linarith
        · refine ⟨by ring_nf; linarith, ?_, by ring_nf; linarith⟩
          have : ((B.1 : ℝ) - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) =
              signedArea₂ A B C := by simp [signedArea₂]
          linarith
        · refine ⟨by ring_nf; linarith, by ring_nf; linarith, ?_⟩
          have : ((B.1 : ℝ) - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) =
              signedArea₂ A B C := by simp [signedArea₂]
          linarith
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at hx hy ⊢
        have hb' : b = 1 - a := by linarith
        refine ⟨?_, ?_, ?_⟩
        · have hlin : ((B.1 : ℝ) - (a * x.1 + b * y.1)) * ((C.2 : ℝ) - (a * x.2 + b * y.2)) -
              ((B.2 : ℝ) - (a * x.2 + b * y.2)) * ((C.1 : ℝ) - (a * x.1 + b * y.1)) =
              a * (((B.1 : ℝ) - x.1) * ((C.2 : ℝ) - x.2) - ((B.2 : ℝ) - x.2) * ((C.1 : ℝ) - x.1)) +
              b * (((B.1 : ℝ) - y.1) * ((C.2 : ℝ) - y.2) - ((B.2 : ℝ) - y.2) * ((C.1 : ℝ) - y.1)) := by
            rw [hb']; ring
          rw [hlin]; nlinarith [hx.1, hy.1]
        · have hlin : ((a * x.1 + b * y.1) - (A.1 : ℝ)) * ((C.2 : ℝ) - (A.2 : ℝ)) -
              ((a * x.2 + b * y.2) - (A.2 : ℝ)) * ((C.1 : ℝ) - (A.1 : ℝ)) =
              a * ((x.1 - (A.1 : ℝ)) * ((C.2 : ℝ) - (A.2 : ℝ)) - (x.2 - (A.2 : ℝ)) * ((C.1 : ℝ) - (A.1 : ℝ))) +
              b * ((y.1 - (A.1 : ℝ)) * ((C.2 : ℝ) - (A.2 : ℝ)) - (y.2 - (A.2 : ℝ)) * ((C.1 : ℝ) - (A.1 : ℝ))) := by
            rw [hb']; ring
          rw [hlin]; nlinarith [hx.2.1, hy.2.1]
        · have hlin : ((B.1 : ℝ) - (A.1 : ℝ)) * ((a * x.2 + b * y.2) - (A.2 : ℝ)) -
              ((B.2 : ℝ) - (A.2 : ℝ)) * ((a * x.1 + b * y.1) - (A.1 : ℝ)) =
              a * (((B.1 : ℝ) - (A.1 : ℝ)) * (x.2 - (A.2 : ℝ)) - ((B.2 : ℝ) - (A.2 : ℝ)) * (x.1 - (A.1 : ℝ))) +
              b * (((B.1 : ℝ) - (A.1 : ℝ)) * (y.2 - (A.2 : ℝ)) - ((B.2 : ℝ) - (A.2 : ℝ)) * (y.1 - (A.1 : ℝ))) := by
            rw [hb']; ring
          rw [hlin]; nlinarith [hx.2.2, hy.2.2]
    have hP := hsub hmem
    simp only [Set.mem_ofPred_eq, toReal] at hP
    exact ⟨by exact_mod_cast hP.1, by exact_mod_cast hP.2.1, by exact_mod_cast hP.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    let D : ℝ := (signedArea₂ A B C : ℝ)
    let wA : ℝ := (signedArea₂ P B C : ℝ) / D
    let wB : ℝ := (signedArea₂ A P C : ℝ) / D
    let wC : ℝ := (signedArea₂ A B P : ℝ) / D
    have hwA : 0 ≤ wA := div_nonneg (by exact_mod_cast h1) hDR.le
    have hwB : 0 ≤ wB := div_nonneg (by exact_mod_cast h2) hDR.le
    have hwC : 0 ≤ wC := div_nonneg (by exact_mod_cast h3) hDR.le
    have hwsum : wA + wB + wC = 1 := by
      dsimp only [wA, wB, wC, D]
      have hsum : (signedArea₂ P B C : ℝ) + signedArea₂ A P C + signedArea₂ A B P =
          signedArea₂ A B C := by exact_mod_cast signedArea₂_sum A B C P
      field_simp [hDR.ne']
      linarith
    have hcomb : toReal P = wA • toReal A + wB • toReal B + wC • toReal C := by
      have ⟨hc1, hc2⟩ := cramer_identity A B C P
      ext
      · simp only [toReal, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, wA, wB, wC, D]
        field_simp [hDR.ne']; linarith
      · simp only [toReal, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, wA, wB, wC, D]
        field_simp [hDR.ne']; linarith
    have hA : toReal A ∈ convexHull ℝ ({toReal A, toReal B, toReal C} : Set (ℝ × ℝ)) :=
      subset_convexHull _ _ (by simp)
    have hB : toReal B ∈ convexHull ℝ ({toReal A, toReal B, toReal C} : Set (ℝ × ℝ)) :=
      subset_convexHull _ _ (by simp)
    have hC : toReal C ∈ convexHull ℝ ({toReal A, toReal B, toReal C} : Set (ℝ × ℝ)) :=
      subset_convexHull _ _ (by simp)
    have hconv := convex_convexHull ℝ ({toReal A, toReal B, toReal C} : Set (ℝ × ℝ))
    rw [hcomb]
    by_cases hwAB : wA + wB = 0
    · have hwA0 : wA = 0 := by linarith
      have hwB0 : wB = 0 := by linarith
      have hwC1 : wC = 1 := by linarith
      simpa [hwA0, hwB0, hwC1] using hC
    · have hwAB_pos : 0 < wA + wB := lt_of_le_of_ne (by linarith) (Ne.symm hwAB)
      have hAB_mem : (wA / (wA + wB)) • toReal A + (wB / (wA + wB)) • toReal B ∈
          convexHull ℝ ({toReal A, toReal B, toReal C} : Set (ℝ × ℝ)) :=
        hconv hA hB (div_nonneg hwA hwAB_pos.le) (div_nonneg hwB hwAB_pos.le)
          (by field_simp [hwAB_pos.ne'])
      have hfin := hconv hAB_mem hC hwAB_pos.le hwC (by linarith)
      have heq : (wA + wB) • ((wA / (wA + wB)) • toReal A + (wB / (wA + wB)) • toReal B) +
          wC • toReal C = wA • toReal A + wB • toReal B + wC • toReal C := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hwAB_pos.ne',
          mul_div_cancel₀ _ hwAB_pos.ne']
      rwa [← heq]

private lemma mem_boundary_iff {A B C P : ℤ × ℤ} (hpos : 0 < signedArea₂ A B C) :
    P ∈ boundaryLattice A B C ↔
      (0 ≤ signedArea₂ P B C ∧ 0 ≤ signedArea₂ A P C ∧ 0 ≤ signedArea₂ A B P) ∧
      (signedArea₂ P B C = 0 ∨ signedArea₂ A P C = 0 ∨ signedArea₂ A B P = 0) := by
  have hseg : ∀ (X Y Z : ℤ × ℤ), 0 < signedArea₂ X Y Z →
      (toReal P ∈ segment ℝ (toReal X) (toReal Y) ↔
        signedArea₂ X Y P = 0 ∧ 0 ≤ signedArea₂ P Y Z ∧ 0 ≤ signedArea₂ X P Z) := by
    intro X Y Z hXYZ
    rw [mem_segment_iff_bary]
    constructor
    · rintro ⟨t, ht0, ht1, h1, h2⟩
      have hDR : (0 : ℝ) < (signedArea₂ X Y Z : ℝ) := by exact_mod_cast hXYZ
      have hXYP : (signedArea₂ X Y P : ℝ) = 0 := by
        simp only [signedArea₂]; push_cast; rw [h1, h2]; ring
      have hPYZ : (signedArea₂ P Y Z : ℝ) = (1 - t) * (signedArea₂ X Y Z : ℝ) := by
        simp only [signedArea₂]; push_cast; rw [h1, h2]; ring
      have hXPZ : (signedArea₂ X P Z : ℝ) = t * (signedArea₂ X Y Z : ℝ) := by
        simp only [signedArea₂]; push_cast; rw [h1, h2]; ring
      exact ⟨by exact_mod_cast hXYP,
        by exact_mod_cast (show (0 : ℝ) ≤ (signedArea₂ P Y Z : ℝ) by rw [hPYZ]; nlinarith),
        by exact_mod_cast (show (0 : ℝ) ≤ (signedArea₂ X P Z : ℝ) by rw [hXPZ]; nlinarith)⟩
    · rintro ⟨h0, h1, h2⟩
      have hDR : (0 : ℝ) < (signedArea₂ X Y Z : ℝ) := by exact_mod_cast hXYZ
      have hsum := signedArea₂_sum X Y Z P
      rw [h0, add_zero] at hsum
      refine ⟨(signedArea₂ X P Z : ℝ) / (signedArea₂ X Y Z : ℝ),
        div_nonneg (by exact_mod_cast h2) hDR.le,
        (div_le_one hDR).mpr (by exact_mod_cast (by omega : signedArea₂ X P Z ≤ signedArea₂ X Y Z)),
        ?_, ?_⟩
      · have ⟨hc1, _⟩ := cramer_identity X Y Z P
        rw [h0, Int.cast_zero, zero_mul, add_zero] at hc1
        have hsumR : (signedArea₂ P Y Z : ℝ) = (signedArea₂ X Y Z : ℝ) - (signedArea₂ X P Z : ℝ) := by
          have : (signedArea₂ P Y Z : ℝ) + signedArea₂ X P Z = signedArea₂ X Y Z := by exact_mod_cast hsum
          linarith
        field_simp [hDR.ne']; rw [hsumR] at hc1; linarith
      · have ⟨_, hc2⟩ := cramer_identity X Y Z P
        rw [h0, Int.cast_zero, zero_mul, add_zero] at hc2
        have hsumR : (signedArea₂ P Y Z : ℝ) = (signedArea₂ X Y Z : ℝ) - (signedArea₂ X P Z : ℝ) := by
          have : (signedArea₂ P Y Z : ℝ) + signedArea₂ X P Z = signedArea₂ X Y Z := by exact_mod_cast hsum
          linarith
        field_simp [hDR.ne']; rw [hsumR] at hc2; linarith
  have h1 := hseg A B C hpos
  have h2 := hseg B C A (by rwa [signedArea₂_cyc])
  have h3 := hseg C A B (by rw [signedArea₂_cyc, signedArea₂_cyc]; exact hpos)
  simp only [boundaryLattice, Set.mem_ofPred_eq, Set.mem_union, h1, h2, h3]
  have hc1 : signedArea₂ B C P = signedArea₂ P B C := by simp [signedArea₂]; ring
  have hc2 : signedArea₂ P C A = signedArea₂ A P C := by simp [signedArea₂]; ring
  have hc3 : signedArea₂ B P A = signedArea₂ A B P := by simp [signedArea₂]; ring
  have hc4 : signedArea₂ C A P = signedArea₂ A P C := by simp [signedArea₂]; ring
  have hc5 : signedArea₂ P A B = signedArea₂ A B P := by simp [signedArea₂]; ring
  have hc6 : signedArea₂ C P B = signedArea₂ P B C := by simp [signedArea₂]; ring
  rw [hc1, hc2, hc3, hc4, hc5, hc6]
  omega

private lemma mem_interior_iff {A B C P : ℤ × ℤ} (hpos : 0 < signedArea₂ A B C) :
    P ∈ interiorLattice A B C ↔
      0 < signedArea₂ P B C ∧ 0 < signedArea₂ A P C ∧ 0 < signedArea₂ A B P := by
  simp only [interiorLattice, Set.mem_ofPred_eq, mem_convexHull_triangle_iff hpos, mem_boundary_iff hpos]
  omega

private lemma mem_openSeg_iff_of_pos {A B C P : ℤ × ℤ} (hpos : 0 < signedArea₂ A B C) :
    P ∈ openSegLattice A B ↔
      signedArea₂ A B P = 0 ∧ 0 < signedArea₂ P B C ∧ 0 < signedArea₂ A P C := by
  rw [openSegLattice, Set.mem_ofPred_eq, mem_openSegment_iff_bary]
  have hDR : (0 : ℝ) < (signedArea₂ A B C : ℝ) := by exact_mod_cast hpos
  constructor
  · rintro ⟨t, ht0, ht1, h1, h2⟩
    have hABP : (signedArea₂ A B P : ℝ) = 0 := by
      simp only [signedArea₂]; push_cast; rw [h1, h2]; ring
    have hPBC : (signedArea₂ P B C : ℝ) = (1 - t) * (signedArea₂ A B C : ℝ) := by
      simp only [signedArea₂]; push_cast; rw [h1, h2]; ring
    have hAPC : (signedArea₂ A P C : ℝ) = t * (signedArea₂ A B C : ℝ) := by
      simp only [signedArea₂]; push_cast; rw [h1, h2]; ring
    exact ⟨by exact_mod_cast hABP,
      by exact_mod_cast (show (0 : ℝ) < (signedArea₂ P B C : ℝ) by rw [hPBC]; nlinarith),
      by exact_mod_cast (show (0 : ℝ) < (signedArea₂ A P C : ℝ) by rw [hAPC]; nlinarith)⟩
  · rintro ⟨h0, h1, h2⟩
    have hsum := signedArea₂_sum A B C P
    rw [h0, add_zero] at hsum
    refine ⟨(signedArea₂ A P C : ℝ) / (signedArea₂ A B C : ℝ),
      div_pos (by exact_mod_cast h2) hDR,
      (div_lt_one hDR).mpr (by exact_mod_cast (by omega : signedArea₂ A P C < signedArea₂ A B C)),
      ?_, ?_⟩
    · have ⟨hc1, _⟩ := cramer_identity A B C P
      rw [h0, Int.cast_zero, zero_mul, add_zero] at hc1
      have hsumR : (signedArea₂ P B C : ℝ) = (signedArea₂ A B C : ℝ) - (signedArea₂ A P C : ℝ) := by
        have : (signedArea₂ P B C : ℝ) + signedArea₂ A P C = signedArea₂ A B C := by exact_mod_cast hsum
        linarith
      field_simp [hDR.ne']; rw [hsumR] at hc1; linarith
    · have ⟨_, hc2⟩ := cramer_identity A B C P
      rw [h0, Int.cast_zero, zero_mul, add_zero] at hc2
      have hsumR : (signedArea₂ P B C : ℝ) = (signedArea₂ A B C : ℝ) - (signedArea₂ A P C : ℝ) := by
        have : (signedArea₂ P B C : ℝ) + signedArea₂ A P C = signedArea₂ A B C := by exact_mod_cast hsum
        linarith
      field_simp [hDR.ne']; rw [hsumR] at hc2; linarith

/-! ### Finiteness of lattice point sets -/

private lemma finite_segment_lattice (A B : ℤ × ℤ) :
    {P : ℤ × ℤ | toReal P ∈ segment ℝ (toReal A) (toReal B)}.Finite := by
  let xMin := min A.1 B.1
  let xMax := max A.1 B.1
  let yMin := min A.2 B.2
  let yMax := max A.2 B.2
  refine Set.Finite.subset ((Finset.Icc xMin xMax ×ˢ Finset.Icc yMin yMax : Finset (ℤ × ℤ)).finite_toSet) ?_
  intro P hP
  rw [Set.mem_ofPred_eq, mem_segment_iff_bary] at hP
  obtain ⟨t, ht0, ht1, h1, h2⟩ := hP
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc, xMin, xMax, yMin, yMax]
  have hx1 : ((min A.1 B.1 : ℤ) : ℝ) ≤ P.1 := by
    have ha : ((min A.1 B.1 : ℤ) : ℝ) ≤ A.1 := by exact_mod_cast min_le_left A.1 B.1
    have hb : ((min A.1 B.1 : ℤ) : ℝ) ≤ B.1 := by exact_mod_cast min_le_right A.1 B.1
    nlinarith
  have hx2 : (P.1 : ℝ) ≤ ((max A.1 B.1 : ℤ) : ℝ) := by
    have ha : (A.1 : ℝ) ≤ ((max A.1 B.1 : ℤ) : ℝ) := by exact_mod_cast le_max_left A.1 B.1
    have hb : (B.1 : ℝ) ≤ ((max A.1 B.1 : ℤ) : ℝ) := by exact_mod_cast le_max_right A.1 B.1
    nlinarith
  have hy1 : ((min A.2 B.2 : ℤ) : ℝ) ≤ P.2 := by
    have ha : ((min A.2 B.2 : ℤ) : ℝ) ≤ A.2 := by exact_mod_cast min_le_left A.2 B.2
    have hb : ((min A.2 B.2 : ℤ) : ℝ) ≤ B.2 := by exact_mod_cast min_le_right A.2 B.2
    nlinarith
  have hy2 : (P.2 : ℝ) ≤ ((max A.2 B.2 : ℤ) : ℝ) := by
    have ha : (A.2 : ℝ) ≤ ((max A.2 B.2 : ℤ) : ℝ) := by exact_mod_cast le_max_left A.2 B.2
    have hb : (B.2 : ℝ) ≤ ((max A.2 B.2 : ℤ) : ℝ) := by exact_mod_cast le_max_right A.2 B.2
    nlinarith
  exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
    ⟨by exact_mod_cast hy1, by exact_mod_cast hy2⟩⟩

private lemma finite_openSegLattice (A B : ℤ × ℤ) : (openSegLattice A B).Finite :=
  (finite_segment_lattice A B).subset fun _ h => openSegment_subset_segment ℝ _ _ h

private lemma finite_boundaryLattice (A B C : ℤ × ℤ) : (boundaryLattice A B C).Finite := by
  have h : boundaryLattice A B C =
      {P | toReal P ∈ segment ℝ (toReal A) (toReal B)} ∪
      {P | toReal P ∈ segment ℝ (toReal B) (toReal C)} ∪
      {P | toReal P ∈ segment ℝ (toReal C) (toReal A)} := by
    ext P; simp [boundaryLattice]
  rw [h]
  exact ((finite_segment_lattice A B).union (finite_segment_lattice B C)).union
    (finite_segment_lattice C A)

private lemma finite_convexHull_triangle (A B C : ℤ × ℤ) :
    {P : ℤ × ℤ | toReal P ∈ convexHull ℝ ({toReal A, toReal B, toReal C} : Set (ℝ × ℝ))}.Finite := by
  let xMin := min A.1 (min B.1 C.1)
  let xMax := max A.1 (max B.1 C.1)
  let yMin := min A.2 (min B.2 C.2)
  let yMax := max A.2 (max B.2 C.2)
  refine Set.Finite.subset ((Finset.Icc xMin xMax ×ˢ Finset.Icc yMin yMax : Finset (ℤ × ℤ)).finite_toSet) ?_
  intro P hP
  have hbox : convexHull ℝ ({toReal A, toReal B, toReal C} : Set (ℝ × ℝ)) ⊆
      Set.Icc (xMin : ℝ) (xMax : ℝ) ×ˢ Set.Icc (yMin : ℝ) (yMax : ℝ) := by
    refine convexHull_min ?_ ((convex_Icc _ _).prod (convex_Icc _ _))
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp only [toReal, Set.mem_prod, Set.mem_Icc, xMin, xMax, yMin, yMax]
    · exact ⟨⟨by exact_mod_cast min_le_left _ _, by exact_mod_cast le_max_left _ _⟩,
        ⟨by exact_mod_cast min_le_left _ _, by exact_mod_cast le_max_left _ _⟩⟩
    · exact ⟨⟨by exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _),
          by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)⟩,
        ⟨by exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _),
          by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)⟩⟩
    · exact ⟨⟨by exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _),
          by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)⟩,
        ⟨by exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _),
          by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)⟩⟩
  have hmem := hbox hP
  simp only [toReal, Set.mem_prod, Set.mem_Icc] at hmem
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
  exact ⟨⟨by exact_mod_cast hmem.1.1, by exact_mod_cast hmem.1.2⟩,
    ⟨by exact_mod_cast hmem.2.1, by exact_mod_cast hmem.2.2⟩⟩

private lemma finite_interiorLattice (A B C : ℤ × ℤ) : (interiorLattice A B C).Finite :=
  (finite_convexHull_triangle A B C).subset fun _ h => h.1

/-! ### Counting lattice points on open segments and triangle boundaries -/

private lemma card_openSegLattice_eq_gcd_sub_one {A B : ℤ × ℤ} (hAB : A ≠ B) :
    (openSegLattice A B).ncard = Int.gcd (B.1 - A.1) (B.2 - A.2) - 1 := by
  set dx : ℤ := B.1 - A.1
  set dy : ℤ := B.2 - A.2
  set g : ℕ := Int.gcd dx dy
  have hg_pos : 0 < g := by
    refine Nat.pos_of_ne_zero fun h0 => hAB ?_
    have h1 := Int.gcd_eq_zero_iff.mp h0
    ext <;> omega
  have hdx : (g : ℤ) ∣ dx := Int.gcd_dvd_left dx dy
  have hdy : (g : ℤ) ∣ dy := Int.gcd_dvd_right dx dy
  obtain ⟨ux, hux⟩ := hdx
  obtain ⟨uy, huy⟩ := hdy
  have hcop : Nat.Coprime ux.natAbs uy.natAbs := by
    have h1 : Int.gcd dx dy = g * Int.gcd ux uy := by
      rw [hux, huy, Int.gcd_mul_left, Int.natAbs_natCast]
    have h2 : Int.gcd ux uy = 1 := by
      have : g * 1 = g * Int.gcd ux uy := by rw [mul_one, ← h1]
      exact (Nat.eq_of_mul_eq_mul_left hg_pos this).symm
    exact h2
  have hbij : openSegLattice A B =
      (fun k : ℕ => (A.1 + (k : ℤ) * ux, A.2 + (k : ℤ) * uy)) '' (Finset.Ioo 0 g : Set ℕ) := by
    ext P
    simp only [openSegLattice, Set.mem_ofPred_eq, mem_openSegment_iff_bary, Set.mem_image,
      Finset.mem_coe, Finset.mem_Ioo]
    constructor
    · rintro ⟨t, ht0, ht1, h1, h2⟩
      have h1' : ((P.1 - A.1 : ℤ) : ℝ) = t * (g : ℝ) * (ux : ℝ) := by
        have : (B.1 : ℝ) - A.1 = (g : ℝ) * (ux : ℝ) := by exact_mod_cast hux
        push_cast; nlinarith
      have h2' : ((P.2 - A.2 : ℤ) : ℝ) = t * (g : ℝ) * (uy : ℝ) := by
        have : (B.2 : ℝ) - A.2 = (g : ℝ) * (uy : ℝ) := by exact_mod_cast huy
        push_cast; nlinarith
      have hcross : (P.1 - A.1) * uy = (P.2 - A.2) * ux := by
        have hR : ((P.1 - A.1 : ℤ) : ℝ) * (uy : ℝ) = ((P.2 - A.2 : ℤ) : ℝ) * (ux : ℝ) := by
          rw [h1', h2']; ring
        exact_mod_cast hR
      have hux_dvd : ux ∣ P.1 - A.1 := by
        have h1 : (ux.natAbs : ℕ) ∣ ((P.1 - A.1) * uy).natAbs := by
          rw [hcross, Int.natAbs_mul]; exact dvd_mul_left _ _
        rw [Int.natAbs_mul] at h1
        have h2 := hcop.dvd_of_dvd_mul_right h1
        exact Int.natAbs_dvd_natAbs.mp h2
      have huy_dvd : uy ∣ P.2 - A.2 := by
        have h1 : (uy.natAbs : ℕ) ∣ ((P.2 - A.2) * ux).natAbs := by
          rw [← hcross, Int.natAbs_mul]; exact dvd_mul_left _ _
        rw [Int.natAbs_mul] at h1
        have h2 := hcop.symm.dvd_of_dvd_mul_right h1
        exact Int.natAbs_dvd_natAbs.mp h2
      have hnotboth : ux ≠ 0 ∨ uy ≠ 0 := by
        by_contra hc; push Not at hc
        have h1 : B.1 - A.1 = 0 := by rw [show B.1 - A.1 = dx from rfl, hux, hc.1, mul_zero]
        have h2 : B.2 - A.2 = 0 := by rw [show B.2 - A.2 = dy from rfl, huy, hc.2, mul_zero]
        apply hAB; ext <;> omega
      have hex_k : ∃ k : ℤ, P.1 - A.1 = k * ux ∧ P.2 - A.2 = k * uy := by
        rcases hnotboth with hux0 | huy0
        · obtain ⟨k, hk⟩ := hux_dvd
          refine ⟨k, by rw [hk, mul_comm], ?_⟩
          have : (P.2 - A.2) * ux = (k * uy) * ux := by rw [← hcross, hk]; ring
          exact mul_right_cancel₀ hux0 this
        · obtain ⟨k, hk⟩ := huy_dvd
          refine ⟨k, ?_, by rw [hk, mul_comm]⟩
          have : (P.1 - A.1) * uy = (k * ux) * uy := by rw [hcross, hk]; ring
          exact mul_right_cancel₀ huy0 this
      obtain ⟨k, hk1, hk2⟩ := hex_k
      have hkR : (k : ℝ) = t * (g : ℝ) := by
        rcases hnotboth with hux0 | huy0
        · have huxR : (ux : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hux0
          have : (k : ℝ) * (ux : ℝ) = (t * (g : ℝ)) * (ux : ℝ) := by
            rw [← h1']; exact_mod_cast hk1.symm
          exact mul_right_cancel₀ huxR this
        · have huyR : (uy : ℝ) ≠ 0 := Int.cast_ne_zero.mpr huy0
          have : (k : ℝ) * (uy : ℝ) = (t * (g : ℝ)) * (uy : ℝ) := by
            rw [← h2']; exact_mod_cast hk2.symm
          exact mul_right_cancel₀ huyR this
      have hk_pos : 0 < k := by
        have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
        have : (0 : ℝ) < (k : ℝ) := by rw [hkR]; positivity
        exact_mod_cast this
      have hk_lt : k < (g : ℤ) := by
        have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
        have : (k : ℝ) < (g : ℝ) := by rw [hkR]; nlinarith
        exact_mod_cast this
      refine ⟨k.toNat, ⟨by omega, by omega⟩, ?_⟩
      have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_pos.le
      rw [hk_eq]
      ext <;> omega
    · rintro ⟨k, ⟨hk0, hkg⟩, rfl⟩
      have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
      refine ⟨(k : ℝ) / (g : ℝ), div_pos (by exact_mod_cast hk0) hgR,
        (div_lt_one hgR).mpr (by exact_mod_cast hkg), ?_, ?_⟩
      · have hdxR : (B.1 : ℝ) - (A.1 : ℝ) = (g : ℝ) * (ux : ℝ) := by exact_mod_cast hux
        push_cast
        have hB : (B.1 : ℝ) = (A.1 : ℝ) + (g : ℝ) * (ux : ℝ) := by linarith
        rw [hB]; field_simp [hgR.ne']; ring
      · have hdyR : (B.2 : ℝ) - (A.2 : ℝ) = (g : ℝ) * (uy : ℝ) := by exact_mod_cast huy
        push_cast
        have hB : (B.2 : ℝ) = (A.2 : ℝ) + (g : ℝ) * (uy : ℝ) := by linarith
        rw [hB]; field_simp [hgR.ne']; ring
  rw [hbij, Set.ncard_image_of_injective]
  · rw [Set.ncard_coe_finset, Nat.card_Ioo]; omega
  · intro k₁ k₂ heq
    have hnotboth : ux ≠ 0 ∨ uy ≠ 0 := by
      by_contra hc; push Not at hc
      have h1 : B.1 - A.1 = 0 := by rw [show B.1 - A.1 = dx from rfl, hux, hc.1, mul_zero]
      have h2 : B.2 - A.2 = 0 := by rw [show B.2 - A.2 = dy from rfl, huy, hc.2, mul_zero]
      apply hAB; ext <;> omega
    simp only [Prod.mk.injEq] at heq
    rcases hnotboth with hux0 | huy0
    · have : (k₁ : ℤ) * ux = (k₂ : ℤ) * ux := by omega
      exact_mod_cast mul_right_cancel₀ hux0 this
    · have : (k₁ : ℤ) * uy = (k₂ : ℤ) * uy := by omega
      exact_mod_cast mul_right_cancel₀ huy0 this

private lemma boundaryLattice_decomp {A B C : ℤ × ℤ} (hpos : 0 < signedArea₂ A B C) :
    (boundaryLattice A B C).ncard =
      (openSegLattice A B).ncard + (openSegLattice B C).ncard + (openSegLattice C A).ncard + 3 := by
  have hAB : A ≠ B := by rintro rfl; simp [signedArea₂] at hpos
  have hBC : B ≠ C := by
    rintro rfl
    have : signedArea₂ A B B = 0 := by simp [signedArea₂]; ring
    omega
  have hCA : C ≠ A := by rintro rfl; simp [signedArea₂] at hpos
  have h1 (P : ℤ × ℤ) := mem_openSeg_iff_of_pos (P := P) hpos
  have h2 (P : ℤ × ℤ) := mem_openSeg_iff_of_pos (A := B) (B := C) (C := A) (P := P) (by rwa [signedArea₂_cyc])
  have h3 (P : ℤ × ℤ) := mem_openSeg_iff_of_pos (A := C) (B := A) (C := B) (P := P)
    (by rw [signedArea₂_cyc, signedArea₂_cyc]; exact hpos)
  have hunion : boundaryLattice A B C =
      openSegLattice A B ∪ openSegLattice B C ∪ openSegLattice C A ∪ ({A, B, C} : Set (ℤ × ℤ)) := by
    ext P
    simp only [mem_boundary_iff hpos, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      h1, h2, h3]
    have hc1 : signedArea₂ B C P = signedArea₂ P B C := by simp [signedArea₂]; ring
    have hc2 : signedArea₂ P C A = signedArea₂ A P C := by simp [signedArea₂]; ring
    have hc3 : signedArea₂ B P A = signedArea₂ A B P := by simp [signedArea₂]; ring
    have hc4 : signedArea₂ C A P = signedArea₂ A P C := by simp [signedArea₂]; ring
    have hc5 : signedArea₂ P A B = signedArea₂ A B P := by simp [signedArea₂]; ring
    have hc6 : signedArea₂ C P B = signedArea₂ P B C := by simp [signedArea₂]; ring
    rw [hc1, hc2, hc3, hc4, hc5, hc6]
    have hsum := signedArea₂_sum A B C P
    have hPA : P = A ↔ signedArea₂ A P C = 0 ∧ signedArea₂ A B P = 0 := by
      constructor
      · rintro rfl; simp [signedArea₂]
      · rintro ⟨h1', h2'⟩
        have hPBC : signedArea₂ P B C = signedArea₂ A B C := by omega
        have ⟨c1, c2⟩ := cramer_identity A B C P
        rw [h1', h2', hPBC] at c1 c2
        simp only [Int.cast_zero, zero_mul, add_zero] at c1 c2
        have hDR : (signedArea₂ A B C : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
        have hx : (P.1 : ℝ) = A.1 := mul_left_cancel₀ hDR (by linarith)
        have hy : (P.2 : ℝ) = A.2 := mul_left_cancel₀ hDR (by linarith)
        exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
    have hPB : P = B ↔ signedArea₂ P B C = 0 ∧ signedArea₂ A B P = 0 := by
      constructor
      · rintro rfl; exact ⟨by simp [signedArea₂], by simp [signedArea₂]; ring⟩
      · rintro ⟨h1', h2'⟩
        have hAPC : signedArea₂ A P C = signedArea₂ A B C := by omega
        have ⟨c1, c2⟩ := cramer_identity A B C P
        rw [h1', h2', hAPC] at c1 c2
        simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at c1 c2
        have hDR : (signedArea₂ A B C : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
        have hx : (P.1 : ℝ) = B.1 := mul_left_cancel₀ hDR (by linarith)
        have hy : (P.2 : ℝ) = B.2 := mul_left_cancel₀ hDR (by linarith)
        exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
    have hPC : P = C ↔ signedArea₂ P B C = 0 ∧ signedArea₂ A P C = 0 := by
      constructor
      · rintro rfl; exact ⟨by simp [signedArea₂], by simp [signedArea₂]; ring⟩
      · rintro ⟨h1', h2'⟩
        have hABP : signedArea₂ A B P = signedArea₂ A B C := by omega
        have ⟨c1, c2⟩ := cramer_identity A B C P
        rw [h1', h2', hABP] at c1 c2
        simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at c1 c2
        have hDR : (signedArea₂ A B C : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
        have hx : (P.1 : ℝ) = C.1 := mul_left_cancel₀ hDR (by linarith)
        have hy : (P.2 : ℝ) = C.2 := mul_left_cancel₀ hDR (by linarith)
        exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
    rw [hPA, hPB, hPC]
    omega
  have hd12 : Disjoint (openSegLattice A B) (openSegLattice B C) := by
    rw [Set.disjoint_left]; intro P hP1 hP2
    rw [h1] at hP1; rw [h2] at hP2
    have : signedArea₂ B C P = signedArea₂ P B C := by simp [signedArea₂]; ring
    omega
  have hd12_3 : Disjoint (openSegLattice A B ∪ openSegLattice B C) (openSegLattice C A) := by
    rw [Set.disjoint_left]; intro P hP1 hP2
    rw [h3] at hP2
    have hc4 : signedArea₂ C A P = signedArea₂ A P C := by simp [signedArea₂]; ring
    have hc2 : signedArea₂ P C A = signedArea₂ A P C := by simp [signedArea₂]; ring
    rcases hP1 with hP1 | hP1
    · rw [h1] at hP1; omega
    · rw [h2] at hP1; omega
  have hd_vert : Disjoint (openSegLattice A B ∪ openSegLattice B C ∪ openSegLattice C A)
      ({A, B, C} : Set (ℤ × ℤ)) := by
    rw [Set.disjoint_left]; intro P hP1 hP2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP2
    rcases hP2 with rfl | rfl | rfl
    · rcases hP1 with (h | h) | h
      · rw [h1] at h; have h0 : signedArea₂ P P C = 0 := by simp [signedArea₂]
        omega
      · rw [h2] at h; have h0 : signedArea₂ B P P = 0 := by simp [signedArea₂]; ring
        omega
      · rw [h3] at h; have h0 : signedArea₂ P P B = 0 := by simp [signedArea₂]
        omega
    · rcases hP1 with (h | h) | h
      · rw [h1] at h; have h0 : signedArea₂ P P C = 0 := by simp [signedArea₂]
        omega
      · rw [h2] at h; have h0 : signedArea₂ P P A = 0 := by simp [signedArea₂]
        omega
      · rw [h3] at h; have h0 : signedArea₂ C P P = 0 := by simp [signedArea₂]; ring
        omega
    · rcases hP1 with (h | h) | h
      · rw [h1] at h; have h0 : signedArea₂ P B P = 0 := by simp [signedArea₂]
        omega
      · rw [h2] at h; have h0 : signedArea₂ P P A = 0 := by simp [signedArea₂]
        omega
      · rw [h3] at h; have h0 : signedArea₂ P P B = 0 := by simp [signedArea₂]
        omega
  have hfin1 := finite_openSegLattice A B
  have hfin2 := finite_openSegLattice B C
  have hfin3 := finite_openSegLattice C A
  have hfinV : ({A, B, C} : Set (ℤ × ℤ)).Finite := Set.toFinite _
  rw [hunion, Set.ncard_union_eq hd_vert ((hfin1.union hfin2).union hfin3) hfinV,
    Set.ncard_union_eq hd12_3 (hfin1.union hfin2) hfin3,
    Set.ncard_union_eq hd12 hfin1 hfin2]
  have hcardV : ({A, B, C} : Set (ℤ × ℤ)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hAB, hCA.symm]),
      Set.ncard_insert_of_notMem (by simp [hBC]), Set.ncard_singleton]
  rw [hcardV]

/-! ### Primitive triangle lemma -/

private lemma area₂_eq_one_of_empty {A B C : ℤ × ℤ} (hpos : 0 < signedArea₂ A B C)
    (hI : interiorLattice A B C = ∅)
    (hAB : openSegLattice A B = ∅)
    (hBC : openSegLattice B C = ∅)
    (hCA : openSegLattice C A = ∅) :
    signedArea₂ A B C = 1 := by
  by_contra hne1
  have hD : 2 ≤ signedArea₂ A B C := by omega
  have hAB_ne : A ≠ B := by rintro rfl; simp [signedArea₂] at hpos
  have hgcd : Int.gcd (B.1 - A.1) (B.2 - A.2) = 1 := by
    have hcard := card_openSegLattice_eq_gcd_sub_one hAB_ne
    rw [hAB, Set.ncard_empty] at hcard
    have hg_pos : 0 < Int.gcd (B.1 - A.1) (B.2 - A.2) := by
      refine Nat.pos_of_ne_zero fun h0 => hAB_ne ?_
      have h1 := Int.gcd_eq_zero_iff.mp h0
      ext <;> omega
    omega
  set u₁ : ℤ := B.1 - A.1
  set u₂ : ℤ := B.2 - A.2
  set v₁ : ℤ := C.1 - A.1
  set v₂ : ℤ := C.2 - A.2
  set D : ℤ := signedArea₂ A B C
  have hbez := Int.gcd_eq_gcd_ab u₁ u₂
  rw [hgcd, Nat.cast_one] at hbez
  -- Set `w = (-gcdB u₁ u₂, gcdA u₁ u₂)` so `u₁ * w₂ - u₂ * w₁ = 1`
  set w₁ : ℤ := -Int.gcdB u₁ u₂
  set w₂ : ℤ := Int.gcdA u₁ u₂
  have huw : u₁ * w₂ - u₂ * w₁ = 1 := by
    have : u₁ * w₂ - u₂ * w₁ = u₁ * Int.gcdA u₁ u₂ + u₂ * Int.gcdB u₁ u₂ := by ring
    linarith
  set a : ℤ := v₁ * w₂ - v₂ * w₁
  have hv_repr : v₁ = a * u₁ + D * w₁ ∧ v₂ = a * u₂ + D * w₂ := by
    have hD_def : D = u₁ * v₂ - u₂ * v₁ := rfl
    constructor
    · linear_combination -v₁ * huw - w₁ * hD_def
    · linear_combination -v₂ * huw - w₂ * hD_def
  set r : ℤ := (-a) % D
  have hr_nn : 0 ≤ r := Int.emod_nonneg (-a) (by omega)
  have hr_lt : r < D := Int.emod_lt_of_pos (-a) (by omega)
  set m : ℤ := (a + r) / D
  have hm_eq : D * m = a + r := by
    have hdiv : (a + r) % D = 0 := by
      have h1 : D * ((-a) / D) + r = -a := Int.mul_ediv_add_emod (-a) D
      have h2 : a + r = D * (-((-a) / D)) := by linarith
      rw [h2]; exact Int.mul_emod_right D _
    have h3 : D * m + (a + r) % D = a + r := Int.mul_ediv_add_emod (a + r) D
    omega
  let P : ℤ × ℤ := (A.1 + m * u₁ + w₁, A.2 + m * u₂ + w₂)
  have hABP : signedArea₂ A B P = 1 := by
    simp only [signedArea₂, P]
    have : (B.1 - A.1) * (A.2 + m * u₂ + w₂ - A.2) - (B.2 - A.2) * (A.1 + m * u₁ + w₁ - A.1) =
        u₁ * w₂ - u₂ * w₁ := by dsimp only [u₁, u₂]; ring
    linarith
  have hAPC : signedArea₂ A P C = r := by
    simp only [signedArea₂, P]
    have h1 : (A.1 + m * u₁ + w₁ - A.1) * (C.2 - A.2) - (A.2 + m * u₂ + w₂ - A.2) * (C.1 - A.1) =
        m * D - a := by dsimp only [u₁, u₂, v₁, v₂, D, a, signedArea₂]; ring
    linarith [h1, hm_eq]
  have hPBC : signedArea₂ P B C = D - 1 - r := by
    have hsum := signedArea₂_sum A B C P
    linarith
  by_cases hr0 : r = 0
  · have hmem : P ∈ openSegLattice C A := by
      rw [mem_openSeg_iff_of_pos (A := C) (B := A) (C := B) (by rw [signedArea₂_cyc, signedArea₂_cyc]; exact hpos)]
      have hc4 : signedArea₂ C A P = signedArea₂ A P C := by simp [signedArea₂]; ring
      have hc5 : signedArea₂ P A B = signedArea₂ A B P := by simp [signedArea₂]; ring
      have hc6 : signedArea₂ C P B = signedArea₂ P B C := by simp [signedArea₂]; ring
      rw [hc4, hc5, hc6]
      omega
    rw [hCA] at hmem; exact hmem
  · by_cases hrd : r = D - 1
    · have hmem : P ∈ openSegLattice B C := by
        rw [mem_openSeg_iff_of_pos (A := B) (B := C) (C := A) (by rwa [signedArea₂_cyc])]
        have hc1 : signedArea₂ B C P = signedArea₂ P B C := by simp [signedArea₂]; ring
        have hc2 : signedArea₂ P C A = signedArea₂ A P C := by simp [signedArea₂]; ring
        have hc3 : signedArea₂ B P A = signedArea₂ A B P := by simp [signedArea₂]; ring
        rw [hc1, hc2, hc3]
        omega
      rw [hBC] at hmem; exact hmem
    · have hmem : P ∈ interiorLattice A B C := by
        rw [mem_interior_iff hpos]
        omega
      rw [hI] at hmem; exact hmem

/-! ### Symmetry and invariance helpers -/

private lemma openSegLattice_symm (A B : ℤ × ℤ) : openSegLattice A B = openSegLattice B A := by
  ext P; simp only [openSegLattice, Set.mem_ofPred_eq, openSegment_symm]

private lemma boundaryLattice_cyc (A B C : ℤ × ℤ) :
    boundaryLattice B C A = boundaryLattice A B C := by
  ext P; simp only [boundaryLattice, Set.mem_ofPred_eq, Set.mem_union]; tauto

private lemma interiorLattice_cyc (A B C : ℤ × ℤ) :
    interiorLattice B C A = interiorLattice A B C := by
  have hset : ({toReal B, toReal C, toReal A} : Set (ℝ × ℝ)) = {toReal A, toReal B, toReal C} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  ext P; simp only [interiorLattice, Set.mem_ofPred_eq, hset, boundaryLattice_cyc]

private lemma boundaryLattice_swap₂₃ (A B C : ℤ × ℤ) :
    boundaryLattice A C B = boundaryLattice A B C := by
  ext P
  simp only [boundaryLattice, Set.mem_ofPred_eq, Set.mem_union]
  rw [segment_symm ℝ (toReal A) (toReal C), segment_symm ℝ (toReal C) (toReal B),
    segment_symm ℝ (toReal B) (toReal A)]
  tauto

private lemma interiorLattice_swap₂₃ (A B C : ℤ × ℤ) :
    interiorLattice A C B = interiorLattice A B C := by
  have hset : ({toReal A, toReal C, toReal B} : Set (ℝ × ℝ)) = {toReal A, toReal B, toReal C} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  ext P; simp only [interiorLattice, Set.mem_ofPred_eq, hset, boundaryLattice_swap₂₃]

private lemma area₂_swap₂₃ (A B C : ℤ × ℤ) : area₂ A C B = area₂ A B C := by
  rw [area₂, area₂, signedArea₂_swap₂₃, Int.natAbs_neg]

/-! ### Subdivision lemmas and strong induction for lattice triangles -/

private lemma openSegLattice_split {A B C P : ℤ × ℤ} (hpos : 0 < signedArea₂ A B C)
    (hP : P ∈ openSegLattice A B) :
    (openSegLattice A B).ncard = (openSegLattice A P).ncard + (openSegLattice P B).ncard + 1 := by
  have hP' := (mem_openSeg_iff_of_pos hpos).mp hP
  have h1 : 0 < signedArea₂ A P C := hP'.2.2
  have h2 : 0 < signedArea₂ P B C := hP'.2.1
  have h0 : signedArea₂ A B P = 0 := hP'.1
  have hsum := signedArea₂_sum A B C P
  have hunion : openSegLattice A B = openSegLattice A P ∪ openSegLattice P B ∪ {P} := by
    ext Q
    simp only [Set.mem_union, Set.mem_singleton_iff,
      mem_openSeg_iff_of_pos hpos, mem_openSeg_iff_of_pos h1, mem_openSeg_iff_of_pos h2]
    have hABQ_sum := signedArea₂_sum A B C Q
    have hAPQ_sum := signedArea₂_sum A P C Q
    have hPBQ_sum := signedArea₂_sum P B C Q
    have hcomb : signedArea₂ A B P * signedArea₂ P Q C +
        signedArea₂ P B C * signedArea₂ A P Q -
        signedArea₂ A P C * signedArea₂ P B Q = 0 := by
      simp only [signedArea₂]; ring
    have hcomb2 : signedArea₂ A B Q * signedArea₂ A P C -
        signedArea₂ A B C * signedArea₂ A P Q =
        signedArea₂ A B P * signedArea₂ A Q C := by
      simp only [signedArea₂]; ring
    have hcomb3 : signedArea₂ A B Q * signedArea₂ P B C -
        signedArea₂ A B C * signedArea₂ P B Q =
        signedArea₂ A B P * signedArea₂ Q B C := by
      simp only [signedArea₂]; ring
    have hQP : Q = P ↔ signedArea₂ A B Q = 0 ∧ signedArea₂ P Q C = 0 := by
      constructor
      · rintro rfl; exact ⟨h0, by simp [signedArea₂]⟩
      · rintro ⟨e1, e2⟩
        have hAPQ0 : signedArea₂ A P Q = 0 := by
          have : signedArea₂ A B C * signedArea₂ A P Q = 0 := by
            rw [h0, e1] at hcomb2; linarith
          exact (mul_eq_zero.mp this).resolve_left hpos.ne'
        have hPBQ0 : signedArea₂ P B Q = 0 := by
          have : signedArea₂ A B C * signedArea₂ P B Q = 0 := by
            rw [h0, e1] at hcomb3; linarith
          exact (mul_eq_zero.mp this).resolve_left hpos.ne'
        have hAQC : signedArea₂ A Q C = signedArea₂ A P C := by
          have : signedArea₂ Q P C = -signedArea₂ P Q C := by simp [signedArea₂]; ring
          linarith [hAPQ_sum, hAPQ0, e2, this]
        have hQBC : signedArea₂ Q B C = signedArea₂ P B C := by
          linarith [hPBQ_sum, hPBQ0, e2]
        have ⟨c1, c2⟩ := cramer_identity A B C Q
        have ⟨d1, d2⟩ := cramer_identity A B C P
        rw [hQBC, hAQC, e1] at c1 c2
        rw [h0] at d1 d2
        have hDR : (signedArea₂ A B C : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
        have hx : (Q.1 : ℝ) = (P.1 : ℝ) := mul_left_cancel₀ hDR (by linarith)
        have hy : (Q.2 : ℝ) = (P.2 : ℝ) := mul_left_cancel₀ hDR (by linarith)
        exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
    have hQPC : signedArea₂ Q P C = -signedArea₂ P Q C := by simp [signedArea₂]; ring
    rw [hQP]
    constructor
    · rintro ⟨e0, hQ1, hQ2⟩
      have hAPQ0 : signedArea₂ A P Q = 0 := by nlinarith
      have hPBQ0 : signedArea₂ P B Q = 0 := by nlinarith
      rcases lt_trichotomy (signedArea₂ P Q C) 0 with hPQC | hPQC | hPQC
      · left; left; exact ⟨hAPQ0, by linarith, hQ2⟩
      · right; exact ⟨e0, hPQC⟩
      · left; right; exact ⟨hPBQ0, hQ1, hPQC⟩
    · rintro ((⟨e1, hQ1, hQ2⟩ | ⟨e1, hQ1, hQ2⟩) | ⟨e1, e2⟩)
      · have e0 : signedArea₂ A B Q = 0 := by nlinarith
        have hPQC : signedArea₂ P Q C < 0 := by linarith
        have hPBQ0 : signedArea₂ P B Q = 0 := by nlinarith
        exact ⟨e0, by linarith, hQ2⟩
      · have e0 : signedArea₂ A B Q = 0 := by nlinarith
        have hAPQ0 : signedArea₂ A P Q = 0 := by nlinarith
        exact ⟨e0, hQ1, by linarith⟩
      · have hAPQ0 : signedArea₂ A P Q = 0 := by nlinarith
        have hPBQ0 : signedArea₂ P B Q = 0 := by nlinarith
        exact ⟨e1, by linarith, by linarith⟩
  have hd1 : Disjoint (openSegLattice A P) (openSegLattice P B) := by
    rw [Set.disjoint_left]; intro Q hQ1 hQ2
    rw [mem_openSeg_iff_of_pos h1] at hQ1
    rw [mem_openSeg_iff_of_pos h2] at hQ2
    have : signedArea₂ Q P C = -signedArea₂ P Q C := by simp [signedArea₂]; ring
    omega
  have hd2 : Disjoint (openSegLattice A P ∪ openSegLattice P B) ({P} : Set (ℤ × ℤ)) := by
    rw [Set.disjoint_left]; intro Q hQ1 hQ2
    rw [Set.mem_singleton_iff] at hQ2; subst hQ2
    rcases hQ1 with hQ1 | hQ1
    · rw [mem_openSeg_iff_of_pos h1] at hQ1; simp [signedArea₂] at hQ1
    · rw [mem_openSeg_iff_of_pos h2] at hQ1; simp [signedArea₂] at hQ1
  rw [hunion, Set.ncard_union_eq hd2 ((finite_openSegLattice A P).union (finite_openSegLattice P B))
      (Set.finite_singleton P),
    Set.ncard_union_eq hd1 (finite_openSegLattice A P) (finite_openSegLattice P B),
    Set.ncard_singleton]

private lemma pick_triangle_of_openSeg_AB {A B C P : ℤ × ℤ} (hpos : 0 < signedArea₂ A B C)
    (hP : P ∈ openSegLattice A B)
    (ih1 : area₂ A P C + 2 = 2 * (interiorLattice A P C).ncard + (boundaryLattice A P C).ncard)
    (ih2 : area₂ P B C + 2 = 2 * (interiorLattice P B C).ncard + (boundaryLattice P B C).ncard) :
    area₂ A B C + 2 = 2 * (interiorLattice A B C).ncard + (boundaryLattice A B C).ncard := by
  have hP' := (mem_openSeg_iff_of_pos hpos).mp hP
  have h0 : signedArea₂ A B P = 0 := hP'.1
  have h2 : 0 < signedArea₂ P B C := hP'.2.1
  have h1 : 0 < signedArea₂ A P C := hP'.2.2
  have hsum := signedArea₂_sum A B C P
  have ha_sum : area₂ A P C + area₂ P B C = area₂ A B C := by
    simp only [area₂]; omega
  -- Interior partition: `I(ABC) = I(APC) ∪ I(PBC) ∪ (P, C)`
  have hPCA_pos : 0 < signedArea₂ P C A := by
    have : signedArea₂ P C A = signedArea₂ A P C := by simp [signedArea₂]; ring
    linarith
  have hI_eq : interiorLattice A B C =
      interiorLattice A P C ∪ interiorLattice P B C ∪ openSegLattice P C := by
    ext Q
    simp only [Set.mem_union,
      mem_interior_iff hpos, mem_interior_iff h1, mem_interior_iff h2,
      mem_openSeg_iff_of_pos hPCA_pos]
    have sA := signedArea₂_sum P B C Q
    have sB := signedArea₂_sum A P C Q
    have hcomb : signedArea₂ A B P * signedArea₂ P Q C +
        signedArea₂ P B C * signedArea₂ A P Q -
        signedArea₂ A P C * signedArea₂ P B Q = 0 := by
      simp only [signedArea₂]; ring
    have hcomb2 : signedArea₂ A B Q * signedArea₂ A P C -
        signedArea₂ A B C * signedArea₂ A P Q =
        signedArea₂ A B P * signedArea₂ A Q C := by
      simp only [signedArea₂]; ring
    have hcomb3 : signedArea₂ A B Q * signedArea₂ P B C -
        signedArea₂ A B C * signedArea₂ P B Q =
        signedArea₂ A B P * signedArea₂ Q B C := by
      simp only [signedArea₂]; ring
    have eQPC : signedArea₂ Q P C = -signedArea₂ P Q C := by simp [signedArea₂]; ring
    have ePCQ : signedArea₂ P C Q = -signedArea₂ P Q C := by simp [signedArea₂]; ring
    have eQCA : signedArea₂ Q C A = signedArea₂ A Q C := by simp [signedArea₂]; ring
    have ePQA : signedArea₂ P Q A = signedArea₂ A P Q := by simp [signedArea₂]; ring
    rw [h0] at hcomb hcomb2 hcomb3
    constructor
    · rintro ⟨hQ1, hQ2, hQ3⟩
      have hAPQ_pos : 0 < signedArea₂ A P Q := by nlinarith only [hpos, h1, hQ3, hcomb2]
      have hPBQ_pos : 0 < signedArea₂ P B Q := by nlinarith only [hpos, h2, hQ3, hcomb3]
      rcases lt_trichotomy (signedArea₂ P Q C) 0 with hPQC | hPQC | hPQC
      · left; left; exact ⟨by linarith [eQPC, hPQC], hQ2, hAPQ_pos⟩
      · right; exact ⟨by linarith [ePCQ, hPQC], by linarith [eQCA, hQ2], by linarith [ePQA, hAPQ_pos]⟩
      · left; right; exact ⟨hQ1, hPQC, hPBQ_pos⟩
    · rintro ((⟨hQ1, hQ2, hQ3⟩ | ⟨hQ1, hQ2, hQ3⟩) | ⟨hQ1, hQ2, hQ3⟩)
      · have hPQC : signedArea₂ P Q C < 0 := by linarith [eQPC, hQ1]
        have hPBQ : 0 < signedArea₂ P B Q := by nlinarith only [h1, h2, hQ3, hcomb]
        have hABQ : 0 < signedArea₂ A B Q := by nlinarith only [hpos, h1, hQ3, hcomb2]
        have hQBC : 0 < signedArea₂ Q B C := by
          nlinarith only [h1, h2, sA, sB, eQPC, hcomb, hQ1, hQ2, hQ3]
        exact ⟨hQBC, hQ2, hABQ⟩
      · have hAPQ : 0 < signedArea₂ A P Q := by nlinarith only [h1, h2, hQ3, hcomb]
        have hABQ : 0 < signedArea₂ A B Q := by nlinarith only [hpos, h2, hQ3, hcomb3]
        have hAQC : 0 < signedArea₂ A Q C := by
          nlinarith only [h1, h2, sA, sB, eQPC, hcomb, hQ1, hQ2, hQ3]
        exact ⟨hQ1, hAQC, hABQ⟩
      · have hPQC : signedArea₂ P Q C = 0 := by linarith [ePCQ, hQ1]
        have hAPQ : 0 < signedArea₂ A P Q := by linarith [ePQA, hQ3]
        have hAQC : 0 < signedArea₂ A Q C := by linarith [eQCA, hQ2]
        have hPBQ : 0 < signedArea₂ P B Q := by nlinarith only [h1, h2, hAPQ, hcomb]
        have hABQ : 0 < signedArea₂ A B Q := by nlinarith only [hpos, h1, hAPQ, hcomb2]
        have hQBC : 0 < signedArea₂ Q B C := by
          nlinarith only [h1, h2, sA, sB, eQPC, hcomb, hPQC, hAQC, hAPQ]
        exact ⟨hQBC, hAQC, hABQ⟩
  have hd1 : Disjoint (interiorLattice A P C) (interiorLattice P B C) := by
    rw [Set.disjoint_left]; intro Q hQ1 hQ2
    rw [mem_interior_iff h1] at hQ1; rw [mem_interior_iff h2] at hQ2
    have : signedArea₂ Q P C = -signedArea₂ P Q C := by simp [signedArea₂]; ring
    omega
  have hd2 : Disjoint (interiorLattice A P C ∪ interiorLattice P B C) (openSegLattice P C) := by
    rw [Set.disjoint_left]; intro Q hQ1 hQ2
    rw [mem_openSeg_iff_of_pos hPCA_pos] at hQ2
    have e1 : signedArea₂ P C Q = -signedArea₂ P Q C := by simp [signedArea₂]; ring
    have e2 : signedArea₂ Q P C = -signedArea₂ P Q C := by simp [signedArea₂]; ring
    rcases hQ1 with hQ1 | hQ1
    · rw [mem_interior_iff h1] at hQ1; omega
    · rw [mem_interior_iff h2] at hQ1; omega
  have hI_card : (interiorLattice A B C).ncard =
      (interiorLattice A P C).ncard + (interiorLattice P B C).ncard + (openSegLattice P C).ncard := by
    rw [hI_eq, Set.ncard_union_eq hd2
        ((finite_interiorLattice A P C).union (finite_interiorLattice P B C))
        (finite_openSegLattice P C),
      Set.ncard_union_eq hd1 (finite_interiorLattice A P C) (finite_interiorLattice P B C)]
  have hB_ABC := boundaryLattice_decomp hpos
  have hB_APC := boundaryLattice_decomp h1
  have hB_PBC := boundaryLattice_decomp h2
  have hsplit := openSegLattice_split hpos hP
  have hsym : (openSegLattice C P).ncard = (openSegLattice P C).ncard := by
    rw [openSegLattice_symm]
  omega

private lemma pick_triangle_of_pos {A B C : ℤ × ℤ} (hpos : 0 < signedArea₂ A B C) :
    area₂ A B C + 2 = 2 * (interiorLattice A B C).ncard + (boundaryLattice A B C).ncard := by
  induction hn : area₂ A B C using Nat.strong_induction_on generalizing A B C with
  | _ n ih =>
    -- Case 1: interior point exists
    by_cases hI : (interiorLattice A B C).Nonempty
    · obtain ⟨P, hP⟩ := hI
      rw [mem_interior_iff hpos] at hP
      have h1 : 0 < signedArea₂ P B C := hP.1
      have h2 : 0 < signedArea₂ A P C := hP.2.1
      have h3 : 0 < signedArea₂ A B P := hP.2.2
      have hsum := signedArea₂_sum A B C P
      have ha1 : area₂ P B C < n := by rw [← hn]; simp only [area₂]; omega
      have ha2 : area₂ A P C < n := by rw [← hn]; simp only [area₂]; omega
      have ha3 : area₂ A B P < n := by rw [← hn]; simp only [area₂]; omega
      have ih1 := ih (area₂ P B C) ha1 h1 rfl
      have ih2 := ih (area₂ A P C) ha2 h2 rfl
      have ih3 := ih (area₂ A B P) ha3 h3 rfl
      have ha_sum : area₂ P B C + area₂ A P C + area₂ A B P = area₂ A B C := by
        simp only [area₂]; omega
      -- Interior partition: `I(ABC) = I(PBC) ⊔ I(APC) ⊔ I(ABP) ⊔ (P,A) ⊔ (P,B) ⊔ (P,C) ⊔ {P}`
      have hPA_pos : 0 < signedArea₂ P A B := by
        have : signedArea₂ P A B = signedArea₂ A B P := by simp [signedArea₂]; ring
        linarith
      have hPC_pos : 0 < signedArea₂ P C A := by
        have : signedArea₂ P C A = signedArea₂ A P C := by simp [signedArea₂]; ring
        linarith
      have hI_eq : interiorLattice A B C =
          interiorLattice P B C ∪ interiorLattice A P C ∪ interiorLattice A B P ∪
          openSegLattice P A ∪ openSegLattice P B ∪ openSegLattice P C ∪ {P} := by
        ext Q
        simp only [Set.mem_union, Set.mem_singleton_iff,
          mem_interior_iff hpos, mem_interior_iff h1, mem_interior_iff h2, mem_interior_iff h3,
          mem_openSeg_iff_of_pos hPA_pos, mem_openSeg_iff_of_pos h1, mem_openSeg_iff_of_pos hPC_pos]
        have sA := signedArea₂_sum P B C Q
        have sB := signedArea₂_sum A P C Q
        have sC := signedArea₂_sum A B P Q
        have hpos_comb : signedArea₂ A B P * signedArea₂ P Q C +
            signedArea₂ P B C * signedArea₂ A P Q -
            signedArea₂ A P C * signedArea₂ P B Q = 0 := by
          simp only [signedArea₂]; ring
        have ePAQ : signedArea₂ P A Q = -signedArea₂ A P Q := by simp [signedArea₂]; ring
        have eQAB : signedArea₂ Q A B = signedArea₂ A B Q := by simp [signedArea₂]; ring
        have ePQB : signedArea₂ P Q B = -signedArea₂ P B Q := by simp [signedArea₂]; ring
        have ePCQ : signedArea₂ P C Q = -signedArea₂ P Q C := by simp [signedArea₂]; ring
        have eQCA : signedArea₂ Q C A = signedArea₂ A Q C := by simp [signedArea₂]; ring
        have ePQA : signedArea₂ P Q A = signedArea₂ A P Q := by simp [signedArea₂]; ring
        have eQPC : signedArea₂ Q P C = -signedArea₂ P Q C := by simp [signedArea₂]; ring
        have eQBP : signedArea₂ Q B P = -signedArea₂ P B Q := by simp [signedArea₂]; ring
        have eAQP : signedArea₂ A Q P = -signedArea₂ A P Q := by simp [signedArea₂]; ring
        have hQP : Q = P ↔ signedArea₂ A P Q = 0 ∧ signedArea₂ P B Q = 0 := by
          constructor
          · rintro rfl; simp [signedArea₂]; ring
          · rintro ⟨e1, e2⟩
            have hqbp : signedArea₂ Q B P = 0 := by linarith
            have haqp : signedArea₂ A Q P = 0 := by linarith
            have habq : signedArea₂ A B Q = signedArea₂ A B P := by linarith
            have ⟨c1, c2⟩ := cramer_identity A B P Q
            rw [hqbp, haqp, habq] at c1 c2
            simp only [Int.cast_zero, zero_mul, zero_add] at c1 c2
            have hDR : (signedArea₂ A B P : ℝ) ≠ 0 := by exact_mod_cast h3.ne'
            have hx : (Q.1 : ℝ) = (P.1 : ℝ) := mul_left_cancel₀ hDR (by linarith)
            have hy : (Q.2 : ℝ) = (P.2 : ℝ) := mul_left_cancel₀ hDR (by linarith)
            exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
        rw [hQP]
        constructor
        · rintro ⟨hQ1, hQ2, hQ3⟩
          rcases lt_trichotomy (signedArea₂ A P Q) 0 with hAPQ | hAPQ | hAPQ
          · rcases lt_trichotomy (signedArea₂ P B Q) 0 with hPBQ | hPBQ | hPBQ
            · left; left; left; left; right
              exact ⟨by linarith, by linarith, hQ3⟩
            · have hPQC_pos : 0 < signedArea₂ P Q C := by nlinarith only [h1, h2, h3, hpos_comb, hAPQ, hPBQ]
              left; left; right
              exact ⟨hPBQ, hQ1, hPQC_pos⟩
            · have hPQC_pos : 0 < signedArea₂ P Q C := by nlinarith only [h1, h2, h3, hpos_comb, hAPQ, hPBQ]
              left; left; left; left; left; left
              exact ⟨hQ1, hPQC_pos, hPBQ⟩
          · rcases lt_trichotomy (signedArea₂ P B Q) 0 with hPBQ | hPBQ | hPBQ
            · left; left; left; right
              exact ⟨by linarith, by linarith, by linarith⟩
            · right; exact ⟨hAPQ, hPBQ⟩
            · have hPQC_pos : 0 < signedArea₂ P Q C := by nlinarith only [h1, h2, h3, hpos_comb, hAPQ, hPBQ]
              left; left; left; left; left; left
              exact ⟨hQ1, hPQC_pos, hPBQ⟩
          · rcases lt_trichotomy (signedArea₂ P Q C) 0 with hPQC | hPQC | hPQC
            · left; left; left; left; left; right
              exact ⟨by linarith, hQ2, hAPQ⟩
            · left; right
              exact ⟨by linarith, by linarith, by linarith⟩
            · have hPBQ_pos : 0 < signedArea₂ P B Q := by nlinarith only [h1, h2, h3, hpos_comb, hAPQ, hPQC]
              left; left; left; left; left; left
              exact ⟨hQ1, hPQC, hPBQ_pos⟩
        · rintro ((((((⟨hQ1, hQ2, hQ3⟩ | ⟨hQ1, hQ2, hQ3⟩) | ⟨hQ1, hQ2, hQ3⟩) | ⟨hQ1, hQ2, hQ3⟩) |
            ⟨hQ1, hQ2, hQ3⟩) | ⟨hQ1, hQ2, hQ3⟩) | ⟨hQ1, hQ2⟩)
          · -- `Q ∈ I(PBC)`
            exact ⟨hQ1,
              by nlinarith only [h1, h2, h3, hpos_comb, sA, sB, eQPC, hQ1, hQ2, hQ3],
              by nlinarith only [h1, h2, h3, hpos_comb, sA, sC, eQBP, eAQP, hQ1, hQ2, hQ3]⟩
          · -- `Q ∈ I(APC)`
            exact ⟨by nlinarith only [h1, h2, h3, hpos_comb, sA, sB, eQPC, hQ1, hQ2, hQ3],
              hQ2,
              by nlinarith only [h1, h2, h3, hpos_comb, sB, sC, eQPC, eQBP, eAQP, hQ1, hQ2, hQ3]⟩
          · -- `Q ∈ I(ABP)`
            exact ⟨by nlinarith only [h1, h2, h3, hpos_comb, sA, sC, eQBP, eAQP, hQ1, hQ2, hQ3],
              by nlinarith only [h1, h2, h3, hpos_comb, sB, sC, eQPC, eQBP, eAQP, hQ1, hQ2, hQ3],
              hQ3⟩
          · -- `Q ∈ (P, A)`
            exact ⟨by nlinarith only [h1, h2, h3, hpos_comb, sA, ePAQ, ePQB, hQ1, hQ3],
              by nlinarith only [h1, h2, h3, hpos_comb, sB, sC, ePAQ, eQAB, ePQB, eQPC, eQBP, eAQP, hQ1, hQ2, hQ3],
              by linarith [eQAB, hQ2]⟩
          · -- `Q ∈ (P, B)`
            exact ⟨hQ2,
              by nlinarith only [h1, h2, h3, hpos_comb, sB, eQPC, hQ1, hQ3],
              by nlinarith only [h1, h2, h3, hpos_comb, sA, sC, eQBP, eAQP, hQ1, hQ2, hQ3]⟩
          · -- `Q ∈ (P, C)`
            exact ⟨by nlinarith only [h1, h2, h3, hpos_comb, sA, sB, ePCQ, eQCA, ePQA, eQPC, hQ1, hQ2, hQ3],
              by linarith [eQCA, hQ2],
              by nlinarith only [h1, h2, h3, hpos_comb, sC, ePCQ, ePQA, eQBP, eAQP, hQ1, hQ3]⟩
          · -- `Q = P`
            have hPQC0 : signedArea₂ P Q C = 0 := by
              rw [hQ1, hQ2, mul_zero, add_zero, mul_zero, sub_zero] at hpos_comb
              exact (mul_eq_zero.mp hpos_comb).resolve_left h3.ne'
            exact ⟨by linarith [sA, h1, hQ2, hPQC0],
              by linarith [sB, eQPC, h2, hQ1, hPQC0],
              by linarith [sC, eQBP, eAQP, h3, hQ1, hQ2]⟩
      -- Pairwise disjointness via sign patterns of `(APQ, PBQ, PQC)`
      have hdisj_12 : Disjoint (interiorLattice P B C) (interiorLattice A P C) := by
        rw [Set.disjoint_left]; intro Q hQ1 hQ2
        rw [mem_interior_iff h1] at hQ1; rw [mem_interior_iff h2] at hQ2
        have : signedArea₂ Q P C = -signedArea₂ P Q C := by simp [signedArea₂]; ring
        omega
      have hdisj_12_3 : Disjoint (interiorLattice P B C ∪ interiorLattice A P C)
          (interiorLattice A B P) := by
        rw [Set.disjoint_left]; intro Q hQ1 hQ2
        rw [mem_interior_iff h3] at hQ2
        have eQBP : signedArea₂ Q B P = -signedArea₂ P B Q := by simp [signedArea₂]; ring
        have eAQP : signedArea₂ A Q P = -signedArea₂ A P Q := by simp [signedArea₂]; ring
        rcases hQ1 with hQ1 | hQ1
        · rw [mem_interior_iff h1] at hQ1; omega
        · rw [mem_interior_iff h2] at hQ1; omega
      have hdisj_123_4 : Disjoint (interiorLattice P B C ∪ interiorLattice A P C ∪ interiorLattice A B P)
          (openSegLattice P A) := by
        rw [Set.disjoint_left]; intro Q hQ1 hQ2
        rw [mem_openSeg_iff_of_pos hPA_pos] at hQ2
        have ePAQ : signedArea₂ P A Q = -signedArea₂ A P Q := by simp [signedArea₂]; ring
        have ePQB : signedArea₂ P Q B = -signedArea₂ P B Q := by simp [signedArea₂]; ring
        have eAQP : signedArea₂ A Q P = -signedArea₂ A P Q := by simp [signedArea₂]; ring
        rcases hQ1 with (hQ1 | hQ1) | hQ1
        · rw [mem_interior_iff h1] at hQ1; omega
        · rw [mem_interior_iff h2] at hQ1; omega
        · rw [mem_interior_iff h3] at hQ1; omega
      have hdisj_1234_5 : Disjoint
          (interiorLattice P B C ∪ interiorLattice A P C ∪ interiorLattice A B P ∪ openSegLattice P A)
          (openSegLattice P B) := by
        rw [Set.disjoint_left]; intro Q hQ1 hQ2
        rw [mem_openSeg_iff_of_pos h1] at hQ2
        have ePQB : signedArea₂ P Q B = -signedArea₂ P B Q := by simp [signedArea₂]; ring
        have eQPC : signedArea₂ Q P C = -signedArea₂ P Q C := by simp [signedArea₂]; ring
        have eQBP : signedArea₂ Q B P = -signedArea₂ P B Q := by simp [signedArea₂]; ring
        rcases hQ1 with ((hQ1 | hQ1) | hQ1) | hQ1
        · rw [mem_interior_iff h1] at hQ1; omega
        · rw [mem_interior_iff h2] at hQ1; omega
        · rw [mem_interior_iff h3] at hQ1; omega
        · rw [mem_openSeg_iff_of_pos hPA_pos] at hQ1; omega
      have hdisj_12345_6 : Disjoint
          (interiorLattice P B C ∪ interiorLattice A P C ∪ interiorLattice A B P ∪
            openSegLattice P A ∪ openSegLattice P B)
          (openSegLattice P C) := by
        rw [Set.disjoint_left]; intro Q hQ1 hQ2
        rw [mem_openSeg_iff_of_pos hPC_pos] at hQ2
        have ePAQ : signedArea₂ P A Q = -signedArea₂ A P Q := by simp [signedArea₂]; ring
        have ePCQ : signedArea₂ P C Q = -signedArea₂ P Q C := by simp [signedArea₂]; ring
        have ePQA : signedArea₂ P Q A = signedArea₂ A P Q := by simp [signedArea₂]; ring
        have eQPC : signedArea₂ Q P C = -signedArea₂ P Q C := by simp [signedArea₂]; ring
        have eAQP : signedArea₂ A Q P = -signedArea₂ A P Q := by simp [signedArea₂]; ring
        rcases hQ1 with (((hQ1 | hQ1) | hQ1) | hQ1) | hQ1
        · rw [mem_interior_iff h1] at hQ1; omega
        · rw [mem_interior_iff h2] at hQ1; omega
        · rw [mem_interior_iff h3] at hQ1; omega
        · rw [mem_openSeg_iff_of_pos hPA_pos] at hQ1; omega
        · rw [mem_openSeg_iff_of_pos h1] at hQ1; omega
      have hdisj_all_P : Disjoint
          (interiorLattice P B C ∪ interiorLattice A P C ∪ interiorLattice A B P ∪
            openSegLattice P A ∪ openSegLattice P B ∪ openSegLattice P C)
          ({P} : Set (ℤ × ℤ)) := by
        rw [Set.disjoint_left]; intro Q hQ1 hQ2
        rw [Set.mem_singleton_iff] at hQ2; subst hQ2
        rcases hQ1 with ((((hQ1 | hQ1) | hQ1) | hQ1) | hQ1) | hQ1
        · rw [mem_interior_iff h1] at hQ1; simp [signedArea₂] at hQ1
        · rw [mem_interior_iff h2] at hQ1; simp [signedArea₂] at hQ1
        · rw [mem_interior_iff h3] at hQ1; simp [signedArea₂] at hQ1
        · rw [mem_openSeg_iff_of_pos hPA_pos] at hQ1; simp [signedArea₂] at hQ1
        · rw [mem_openSeg_iff_of_pos h1] at hQ1; simp [signedArea₂] at hQ1
        · rw [mem_openSeg_iff_of_pos hPC_pos] at hQ1; simp [signedArea₂] at hQ1
      have f1 := finite_interiorLattice P B C
      have f2 := finite_interiorLattice A P C
      have f3 := finite_interiorLattice A B P
      have f4 := finite_openSegLattice P A
      have f5 := finite_openSegLattice P B
      have f6 := finite_openSegLattice P C
      have hI_card : (interiorLattice A B C).ncard =
          (interiorLattice P B C).ncard + (interiorLattice A P C).ncard +
          (interiorLattice A B P).ncard + (openSegLattice P A).ncard +
          (openSegLattice P B).ncard + (openSegLattice P C).ncard + 1 := by
        rw [hI_eq,
          Set.ncard_union_eq hdisj_all_P (((((f1.union f2).union f3).union f4).union f5).union f6)
            (Set.finite_singleton P),
          Set.ncard_union_eq hdisj_12345_6 ((((f1.union f2).union f3).union f4).union f5) f6,
          Set.ncard_union_eq hdisj_1234_5 (((f1.union f2).union f3).union f4) f5,
          Set.ncard_union_eq hdisj_123_4 ((f1.union f2).union f3) f4,
          Set.ncard_union_eq hdisj_12_3 (f1.union f2) f3,
          Set.ncard_union_eq hdisj_12 f1 f2,
          Set.ncard_singleton]
      have hB_ABC := boundaryLattice_decomp hpos
      have hB_PBC := boundaryLattice_decomp h1
      have hB_APC := boundaryLattice_decomp h2
      have hB_ABP := boundaryLattice_decomp h3
      have hsPA : (openSegLattice A P).ncard = (openSegLattice P A).ncard := by rw [openSegLattice_symm]
      have hsPB : (openSegLattice B P).ncard = (openSegLattice P B).ncard := by rw [openSegLattice_symm]
      have hsPC : (openSegLattice C P).ncard = (openSegLattice P C).ncard := by rw [openSegLattice_symm]
      omega
    -- Case 2: boundary point on `(A, B)`, `(B, C)`, or `(C, A)`
    · rw [← hn]
      rw [Set.not_nonempty_iff_eq_empty] at hI
      by_cases hAB : (openSegLattice A B).Nonempty
      · obtain ⟨P, hP⟩ := hAB
        have hP' := (mem_openSeg_iff_of_pos hpos).mp hP
        have hsum := signedArea₂_sum A B C P
        have ha1 : area₂ A P C < n := by rw [← hn]; simp only [area₂]; omega
        have ha2 : area₂ P B C < n := by rw [← hn]; simp only [area₂]; omega
        exact pick_triangle_of_openSeg_AB hpos hP
          (ih (area₂ A P C) ha1 hP'.2.2 rfl)
          (ih (area₂ P B C) ha2 hP'.2.1 rfl)
      · rw [Set.not_nonempty_iff_eq_empty] at hAB
        by_cases hBC : (openSegLattice B C).Nonempty
        · obtain ⟨P, hP⟩ := hBC
          have hcyc : signedArea₂ B C A = signedArea₂ A B C := signedArea₂_cyc A B C
          have hpos' : 0 < signedArea₂ B C A := by omega
          have hP' := (mem_openSeg_iff_of_pos hpos').mp hP
          have hsum := signedArea₂_sum B C A P
          have ha1 : area₂ B P A < n := by rw [← hn]; simp only [area₂]; omega
          have ha2 : area₂ P C A < n := by rw [← hn]; simp only [area₂]; omega
          have hres := pick_triangle_of_openSeg_AB hpos' hP
            (ih (area₂ B P A) ha1 hP'.2.2 rfl)
            (ih (area₂ P C A) ha2 hP'.2.1 rfl)
          have harea : area₂ B C A = area₂ A B C := by simp only [area₂, hcyc]
          rwa [harea, interiorLattice_cyc, boundaryLattice_cyc] at hres
        · rw [Set.not_nonempty_iff_eq_empty] at hBC
          by_cases hCA : (openSegLattice C A).Nonempty
          · obtain ⟨P, hP⟩ := hCA
            have hcyc : signedArea₂ C A B = signedArea₂ A B C := by
              rw [signedArea₂_cyc, signedArea₂_cyc]
            have hpos' : 0 < signedArea₂ C A B := by omega
            have hP' := (mem_openSeg_iff_of_pos hpos').mp hP
            have hsum := signedArea₂_sum C A B P
            have ha1 : area₂ C P B < n := by rw [← hn]; simp only [area₂]; omega
            have ha2 : area₂ P A B < n := by rw [← hn]; simp only [area₂]; omega
            have hres := pick_triangle_of_openSeg_AB hpos' hP
              (ih (area₂ C P B) ha1 hP'.2.2 rfl)
              (ih (area₂ P A B) ha2 hP'.2.1 rfl)
            have harea : area₂ C A B = area₂ A B C := by simp only [area₂, hcyc]
            rw [harea, interiorLattice_cyc, interiorLattice_cyc,
              boundaryLattice_cyc, boundaryLattice_cyc] at hres
            exact hres
          · -- Case 3: primitive (empty) triangle
            rw [Set.not_nonempty_iff_eq_empty] at hCA
            have h1 := area₂_eq_one_of_empty hpos hI hAB hBC hCA
            have hB := boundaryLattice_decomp hpos
            rw [hAB, hBC, hCA, Set.ncard_empty] at hB
            rw [hI, Set.ncard_empty, hB]
            simp only [area₂, h1]
            rfl

/-! ### Public theorems -/

public section

/-- The number of lattice points strictly between two distinct lattice points `A ≠ B` is
`Int.gcd (B.1 - A.1) (B.2 - A.2) - 1`. -/
theorem card_openSegment_lattice {A B : ℤ × ℤ} (hAB : A ≠ B) :
    (openSegLattice A B).ncard = Int.gcd (B.1 - A.1) (B.2 - A.2) - 1 :=
  card_openSegLattice_eq_gcd_sub_one hAB

/-- The number of lattice points on the boundary of a non-degenerate lattice triangle `ABC` is
`Int.gcd (B.1 - A.1) (B.2 - A.2) + Int.gcd (C.1 - B.1) (C.2 - B.2) + Int.gcd (A.1 - C.1) (A.2 - C.2)`. -/
theorem card_boundary_triangle {A B C : ℤ × ℤ} (hne : area₂ A B C ≠ 0) :
    (boundaryLattice A B C).ncard =
      Int.gcd (B.1 - A.1) (B.2 - A.2) +
      Int.gcd (C.1 - B.1) (C.2 - B.2) +
      Int.gcd (A.1 - C.1) (A.2 - C.2) := by
  have hsne : signedArea₂ A B C ≠ 0 := by simpa [area₂] using hne
  have hAB : A ≠ B := by rintro rfl; simp [signedArea₂] at hsne
  have hBC : B ≠ C := by
    rintro rfl
    exact hsne (by simp [signedArea₂]; ring)
  have hCA : C ≠ A := by rintro rfl; simp [signedArea₂] at hsne
  have hgAB : 0 < Int.gcd (B.1 - A.1) (B.2 - A.2) := by
    refine Nat.pos_of_ne_zero fun h0 => hAB ?_
    have := Int.gcd_eq_zero_iff.mp h0; ext <;> omega
  have hgBC : 0 < Int.gcd (C.1 - B.1) (C.2 - B.2) := by
    refine Nat.pos_of_ne_zero fun h0 => hBC ?_
    have := Int.gcd_eq_zero_iff.mp h0; ext <;> omega
  have hgCA : 0 < Int.gcd (A.1 - C.1) (A.2 - C.2) := by
    refine Nat.pos_of_ne_zero fun h0 => hCA ?_
    have := Int.gcd_eq_zero_iff.mp h0; ext <;> omega
  rcases lt_or_gt_of_ne hsne with hneg | hpos
  · have hpos' : 0 < signedArea₂ A C B := by rw [signedArea₂_swap₂₃]; omega
    have hdec := boundaryLattice_decomp hpos'
    rw [boundaryLattice_swap₂₃] at hdec
    rw [hdec, openSegLattice_symm A C, openSegLattice_symm C B, openSegLattice_symm B A,
      card_openSegLattice_eq_gcd_sub_one hCA,
      card_openSegLattice_eq_gcd_sub_one hBC,
      card_openSegLattice_eq_gcd_sub_one hAB]
    omega
  · rw [boundaryLattice_decomp hpos,
      card_openSegLattice_eq_gcd_sub_one hAB,
      card_openSegLattice_eq_gcd_sub_one hBC,
      card_openSegLattice_eq_gcd_sub_one hCA]
    omega

/-- **Pick's theorem for lattice triangles** (integer form): for any non-collinear lattice
triangle `A B C : ℤ × ℤ`, twice the area equals `2 * I + B - 2`, where `I` is the number of
interior lattice points and `B` is the number of boundary lattice points. -/
theorem pick_triangle {A B C : ℤ × ℤ} (hne : area₂ A B C ≠ 0) :
    area₂ A B C = 2 * (interiorLattice A B C).ncard + (boundaryLattice A B C).ncard - 2 := by
  have hsne : signedArea₂ A B C ≠ 0 := by simpa [area₂] using hne
  have hmain : area₂ A B C + 2 =
      2 * (interiorLattice A B C).ncard + (boundaryLattice A B C).ncard := by
    rcases lt_or_gt_of_ne hsne with hneg | hpos
    · have hpos' : 0 < signedArea₂ A C B := by rw [signedArea₂_swap₂₃]; omega
      have h := pick_triangle_of_pos hpos'
      rwa [area₂_swap₂₃, interiorLattice_swap₂₃, boundaryLattice_swap₂₃] at h
    · exact pick_triangle_of_pos hpos
  omega

/-- **Pick's theorem for lattice triangles** (real-valued area form):
`area(ABC) = I + B / 2 - 1`. -/
theorem pick_triangle_real {A B C : ℤ × ℤ} (hne : area₂ A B C ≠ 0) :
    (area₂ A B C : ℝ) / 2 =
      ((interiorLattice A B C).ncard : ℝ) + ((boundaryLattice A B C).ncard : ℝ) / 2 - 1 := by
  have hsne : signedArea₂ A B C ≠ 0 := by simpa [area₂] using hne
  have hmain : area₂ A B C + 2 =
      2 * (interiorLattice A B C).ncard + (boundaryLattice A B C).ncard := by
    rcases lt_or_gt_of_ne hsne with hneg | hpos
    · have hpos' : 0 < signedArea₂ A C B := by rw [signedArea₂_swap₂₃]; omega
      have h := pick_triangle_of_pos hpos'
      rwa [area₂_swap₂₃, interiorLattice_swap₂₃, boundaryLattice_swap₂₃] at h
    · exact pick_triangle_of_pos hpos
  have hR : (area₂ A B C : ℝ) + 2 =
      2 * ((interiorLattice A B C).ncard : ℝ) + ((boundaryLattice A B C).ncard : ℝ) := by
    exact_mod_cast hmain
  linarith

/-- **Additivity of Pick's functional under gluing along a shared boundary arc**:
if two finite lattice regions `(I₁, B₁)` and `(I₂, B₂)` are glued along a shared boundary
arc `E = B₁ ∩ B₂` with two distinct shared endpoints `u ≠ v ∈ E` and shared open arc
`E_int = E \ {u, v}`, forming `I = I₁ ∪ I₂ ∪ E_int` and `B = (B₁ \ E_int) ∪ (B₂ \ E_int)`,
then Pick's functional `2 * I.ncard + B.ncard - 2` is strictly additive. -/
theorem pick_gluing {I₁ B₁ I₂ B₂ E : Set (ℤ × ℤ)} {u v : ℤ × ℤ}
    (hI₁ : I₁.Finite) (hB₁ : B₁.Finite) (hI₂ : I₂.Finite) (hB₂ : B₂.Finite)
    (huv : u ≠ v) (hu : u ∈ E) (hv : v ∈ E)
    (hE : B₁ ∩ B₂ = E)
    (hdI : Disjoint I₁ I₂)
    (hd₁ : Disjoint I₁ B₁) (hd₂ : Disjoint I₂ B₂) :
    let E_int := E \ {u, v}
    let I := I₁ ∪ I₂ ∪ E_int
    let B := (B₁ \ E_int) ∪ (B₂ \ E_int)
    2 * I.ncard + B.ncard - 2 =
      (2 * I₁.ncard + B₁.ncard - 2) + (2 * I₂.ncard + B₂.ncard - 2) := by
  intro E_int I B
  have hE_sub₁ : E ⊆ B₁ := by rw [← hE]; exact Set.inter_subset_left
  have hE_sub₂ : E ⊆ B₂ := by rw [← hE]; exact Set.inter_subset_right
  have hE_fin : E.Finite := hB₁.subset hE_sub₁
  have hEint_sub : E_int ⊆ E := Set.sdiff_subset
  have hEint_fin : E_int.Finite := hE_fin.subset hEint_sub
  have huv_sub : ({u, v} : Set (ℤ × ℤ)) ⊆ E := by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have hE_card : E.ncard = E_int.ncard + 2 := by
    have hdiff := Set.ncard_sdiff_add_ncard_of_subset huv_sub hE_fin
    have h2 : ({u, v} : Set (ℤ × ℤ)).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (by simp [huv]), Set.ncard_singleton]
    dsimp only [E_int]; omega
  -- `I.ncard = I₁.ncard + I₂.ncard + E_int.ncard`
  have hd_IE : Disjoint (I₁ ∪ I₂) E_int := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    rcases hx1 with hx1 | hx1
    · exact Set.disjoint_left.mp hd₁ hx1 (hE_sub₁ (hEint_sub hx2))
    · exact Set.disjoint_left.mp hd₂ hx1 (hE_sub₂ (hEint_sub hx2))
  have hI_card : I.ncard = I₁.ncard + I₂.ncard + E_int.ncard := by
    dsimp only [I]
    rw [Set.ncard_union_eq hd_IE (hI₁.union hI₂) hEint_fin,
      Set.ncard_union_eq hdI hI₁ hI₂]
  -- `B.ncard = B₁.ncard + B₂.ncard - 2 * E_int.ncard - 2`
  have hB₁_diff : (B₁ \ E_int).ncard + E_int.ncard = B₁.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset (hEint_sub.trans hE_sub₁) hB₁
  have hB₂_diff : (B₂ \ E_int).ncard + E_int.ncard = B₂.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset (hEint_sub.trans hE_sub₂) hB₂
  have hB_inter : (B₁ \ E_int) ∩ (B₂ \ E_int) = {u, v} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, E_int]
    constructor
    · rintro ⟨⟨hx1, hnx1⟩, ⟨hx2, _⟩⟩
      have hxE : x ∈ E := by rw [← hE]; exact ⟨hx1, hx2⟩
      by_contra hnot
      exact hnx1 ⟨hxE, hnot⟩
    · rintro (rfl | rfl)
      · exact ⟨⟨hE_sub₁ hu, fun h => h.2 (Or.inl rfl)⟩, ⟨hE_sub₂ hu, fun h => h.2 (Or.inl rfl)⟩⟩
      · exact ⟨⟨hE_sub₁ hv, fun h => h.2 (Or.inr rfl)⟩, ⟨hE_sub₂ hv, fun h => h.2 (Or.inr rfl)⟩⟩
  have hB_union := Set.ncard_union_add_ncard_inter (B₁ \ E_int) (B₂ \ E_int)
    (hB₁.sdiff) (hB₂.sdiff)
  rw [hB_inter] at hB_union
  have h2 : ({u, v} : Set (ℤ × ℤ)).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (by simp [huv]), Set.ncard_singleton]
  have hB₁_ge2 : 2 ≤ B₁.ncard := by
    have := Set.ncard_le_ncard (huv_sub.trans hE_sub₁) hB₁; omega
  have hB₂_ge2 : 2 ≤ B₂.ncard := by
    have := Set.ncard_le_ncard (huv_sub.trans hE_sub₂) hB₂; omega
  dsimp only [B]
  omega

/-- Inductive description of a simple triangulated lattice polygon built by starting from a
non-degenerate lattice triangle and repeatedly gluing another triangulated lattice polygon
along a shared boundary arc with two distinct endpoints. -/
inductive TriangulatedLatticeRegion : ℕ → Set (ℤ × ℤ) → Set (ℤ × ℤ) → Prop
  | triangle (A B C : ℤ × ℤ) (hne : area₂ A B C ≠ 0) :
      TriangulatedLatticeRegion (area₂ A B C) (interiorLattice A B C) (boundaryLattice A B C)
  | glue {a₁ a₂ : ℕ} {I₁ B₁ I₂ B₂ E : Set (ℤ × ℤ)} {u v : ℤ × ℤ}
      (h₁ : TriangulatedLatticeRegion a₁ I₁ B₁)
      (h₂ : TriangulatedLatticeRegion a₂ I₂ B₂)
      (huv : u ≠ v) (hu : u ∈ E) (hv : v ∈ E)
      (hE : B₁ ∩ B₂ = E)
      (hdI : Disjoint I₁ I₂)
      (hdIB₁ : Disjoint I₁ B₂) (hdIB₂ : Disjoint I₂ B₁) :
      TriangulatedLatticeRegion (a₁ + a₂)
        (I₁ ∪ I₂ ∪ (E \ {u, v}))
        ((B₁ \ (E \ {u, v})) ∪ (B₂ \ (E \ {u, v})))

private lemma triangulated_props {a : ℕ} {I B : Set (ℤ × ℤ)}
    (h : TriangulatedLatticeRegion a I B) :
    I.Finite ∧ B.Finite ∧ Disjoint I B := by
  induction h with
  | triangle A B C _ =>
    refine ⟨finite_interiorLattice A B C, finite_boundaryLattice A B C, ?_⟩
    rw [Set.disjoint_left]; intro P hP1 hP2
    exact hP1.2 hP2
  | @glue _ _ _ B₁ _ _ E _ _ h₁ h₂ huv hu hv hE hdI hdIB₁ hdIB₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨fI₁, fB₁, d₁⟩
    rcases ih₂ with ⟨fI₂, fB₂, d₂⟩
    have hE_sub₁ : E ⊆ B₁ := by rw [← hE]; exact Set.inter_subset_left
    have hE_fin := fB₁.subset hE_sub₁
    refine ⟨(fI₁.union fI₂).union (hE_fin.sdiff), (fB₁.sdiff).union (fB₂.sdiff), ?_⟩
    rw [Set.disjoint_left]
    intro x hxI hxB
    rcases hxI with (hx | hx) | hx
    · rcases hxB with ⟨hxB, _⟩ | ⟨hxB, _⟩
      · exact Set.disjoint_left.mp d₁ hx hxB
      · exact Set.disjoint_left.mp hdIB₁ hx hxB
    · rcases hxB with ⟨hxB, _⟩ | ⟨hxB, _⟩
      · exact Set.disjoint_left.mp hdIB₂ hx hxB
      · exact Set.disjoint_left.mp d₂ hx hxB
    · rcases hxB with ⟨_, hnx⟩ | ⟨_, hnx⟩
      · exact hnx hx
      · exact hnx hx

/-- **Pick's theorem for triangulated lattice polygons**: for any lattice region decomposed
into non-degenerate lattice triangles glued along shared boundary arcs, twice its total area
equals `2 * I.ncard + B.ncard - 2`. -/
theorem pick_polygon_of_triangulation {a : ℕ} {I B : Set (ℤ × ℤ)}
    (h : TriangulatedLatticeRegion a I B) :
    a = 2 * I.ncard + B.ncard - 2 := by
  induction h with
  | triangle A B C hne =>
    exact pick_triangle hne
  | glue h₁ h₂ huv hu hv hE hdI hdIB₁ hdIB₂ ih₁ ih₂ =>
    obtain ⟨fI₁, fB₁, d₁⟩ := triangulated_props h₁
    obtain ⟨fI₂, fB₂, d₂⟩ := triangulated_props h₂
    have hglue := pick_gluing fI₁ fB₁ fI₂ fB₂ huv hu hv hE hdI d₁ d₂
    omega

end

end Pick
