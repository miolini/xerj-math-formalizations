module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem of the Gnomon (Euclid's Elements I.43)

This file formalizes the **Theorem of the Gnomon** (Euclid's *Elements*, Book I, Proposition 43,
`Q61163749`) in `EuclideanSpace ℝ (Fin 2)`.

Given a parallelogram `A B C D` with `D = A + (B - A) + (C - A)`, any point
`P = A + s • (B - A) + t • (C - A)` determines two lines through `P` parallel to `AB` and `AC`,
splitting `ABCD` into four sub-parallelograms: two about the diagonal `AD` and two
**complements** `K₁` (spanned by `(1 - s) • (B - A)` and `t • (C - A)` at `E₁ = A + s • (B - A)`)
and `K₂` (spanned by `s • (B - A)` and `(1 - t) • (C - A)` at `F₁ = A + t • (C - A)`).

## Main Results

* `GnomonTheorem.gnomon_signed_area_diff`:
  `signedAreaPara K₁ - signedAreaPara K₂ = (t - s) * det2 (B - A) (C - A)`.
* `GnomonTheorem.gnomon_theorem_area`: when `P` lies on the diagonal `AD` (`s = t`), the two
  complements have equal signed and unsigned area.
* `GnomonTheorem.gnomon_theorem_volume`: the Lebesgue measures (`MeasureTheory.volume`) of the
  two complement parallelogram sets are equal whenever `P` lies on `AD`.
* `GnomonTheorem.gnomon_theorem_converse`: for any non-degenerate parallelogram `A B C D` and
  any point `P` in the plane, if the two complement parallelograms have equal signed area, then
  `P` lies on the diagonal line `affineSpan ℝ {A, A + (B - A) + (C - A)}`.
-/

public section

namespace GnomonTheorem

open scoped Pointwise

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- 2D determinant `u₀ v₁ - u₁ v₀` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def det2 (u v : ℝ²) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Signed area of a parallelogram spanned by vectors `a, b : ℝ²`. -/
noncomputable def signedAreaPara (a b : ℝ²) : ℝ :=
  det2 a b

/-- Unsigned area of a parallelogram spanned by vectors `a, b : ℝ²`. -/
noncomputable def areaPara (a b : ℝ²) : ℝ :=
  |det2 a b|

/-- The closed parallelogram set `{O + α • a + β • b | α ∈ [0, 1], β ∈ [0, 1]}`. -/
def parallelogramSet (O a b : ℝ²) : Set ℝ² :=
  {p | ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ β ∈ Set.Icc (0 : ℝ) 1, p = O + α • a + β • b}

/-- Unit square `[0, 1]^2` in `ℝ²`. -/
def unitSquare : Set ℝ² :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}

/-- First complement parallelogram set at `P = A + t • (B - A) + t • (C - A)`. -/
noncomputable def complement1Set (A B C : ℝ²) (t : ℝ) : Set ℝ² :=
  parallelogramSet (A + t • (B - A)) ((1 - t) • (B - A)) (t • (C - A))

/-- Second complement parallelogram set at `P = A + t • (B - A) + t • (C - A)`. -/
noncomputable def complement2Set (A B C : ℝ²) (t : ℝ) : Set ℝ² :=
  parallelogramSet (A + t • (C - A)) (t • (B - A)) ((1 - t) • (C - A))

/-- **Signed-area difference identity** for the two complement parallelograms determined by
`P = A + s • (B - A) + t • (C - A)`. -/
theorem gnomon_signed_area_diff (A B C : ℝ²) (s t : ℝ) :
    signedAreaPara ((1 - s) • (B - A)) (t • (C - A)) -
      signedAreaPara (s • (B - A)) ((1 - t) • (C - A)) =
    (t - s) * det2 (B - A) (C - A) := by
  simp only [signedAreaPara, det2, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Euclid I.43 (Signed & Unsigned Area)**:
For any point `P = A + t • (B - A) + t • (C - A)` on the diagonal `AD`, the two complement
parallelograms have equal signed area and equal unsigned area. -/
theorem gnomon_theorem_area (A B C : ℝ²) (t : ℝ) :
    signedAreaPara ((1 - t) • (B - A)) (t • (C - A)) =
      signedAreaPara (t • (B - A)) ((1 - t) • (C - A)) ∧
    areaPara ((1 - t) • (B - A)) (t • (C - A)) =
      areaPara (t • (B - A)) ((1 - t) • (C - A)) := by
  have hdiff := gnomon_signed_area_diff A B C t t
  rw [sub_self, zero_mul, sub_eq_zero] at hdiff
  exact ⟨hdiff, by simp only [areaPara, signedAreaPara] at hdiff ⊢; rw [hdiff]⟩

private noncomputable def spanMap (a b : ℝ²) : ℝ² →ₗ[ℝ] ℝ² where
  toFun q := q 0 • a + q 1 • b
  map_add' q₁ q₂ := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' c q := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

private lemma spanMap_apply (a b q : ℝ²) :
    spanMap a b q = q 0 • a + q 1 • b := rfl

private lemma det_spanMap (a b : ℝ²) :
    LinearMap.det (spanMap a b) = det2 a b := by
  let eb : Module.Basis (Fin 2) ℝ ℝ² :=
    (Pi.basisFun ℝ (Fin 2)).map (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  have heb00 : (eb 0) 0 = 1 := by simp [eb]
  have heb01 : (eb 0) 1 = 0 := by simp [eb]
  have heb10 : (eb 1) 0 = 0 := by simp [eb]
  have heb11 : (eb 1) 1 = 1 := by simp [eb]
  have hrep : ∀ v : ℝ², eb.repr v 0 = v 0 ∧ eb.repr v 1 = v 1 := fun _ => ⟨rfl, rfl⟩
  rw [← LinearMap.det_toMatrix eb, Matrix.det_fin_two]
  have hc00 : (LinearMap.toMatrix eb eb (spanMap a b)) 0 0 = a 0 := by
    rw [LinearMap.toMatrix_apply, (hrep _).1, spanMap_apply, heb00, heb01]
    simp
  have hc10 : (LinearMap.toMatrix eb eb (spanMap a b)) 1 0 = a 1 := by
    rw [LinearMap.toMatrix_apply, (hrep _).2, spanMap_apply, heb00, heb01]
    simp
  have hc01 : (LinearMap.toMatrix eb eb (spanMap a b)) 0 1 = b 0 := by
    rw [LinearMap.toMatrix_apply, (hrep _).1, spanMap_apply, heb10, heb11]
    simp
  have hc11 : (LinearMap.toMatrix eb eb (spanMap a b)) 1 1 = b 1 := by
    rw [LinearMap.toMatrix_apply, (hrep _).2, spanMap_apply, heb10, heb11]
    simp
  rw [hc00, hc10, hc01, hc11]
  unfold det2
  ring

private lemma parallelogramSet_eq_image (O a b : ℝ²) :
    parallelogramSet O a b = O +ᵥ (spanMap a b '' unitSquare) := by
  ext p
  simp only [parallelogramSet, unitSquare, Set.mem_ofPred_eq, Set.mem_vadd_set,
    Set.mem_image, vadd_eq_add]
  constructor
  · rintro ⟨α, hα, β, hβ, rfl⟩
    let q : ℝ² := WithLp.toLp 2 ![α, β]
    refine ⟨spanMap a b q, ⟨q, ⟨hα, hβ⟩, rfl⟩, ?_⟩
    rw [spanMap_apply]
    have hq0 : q 0 = α := rfl
    have hq1 : q 1 = β := rfl
    rw [hq0, hq1]
    abel
  · rintro ⟨x, ⟨q, ⟨hq0, hq1⟩, rfl⟩, rfl⟩
    refine ⟨q 0, hq0, q 1, hq1, ?_⟩
    rw [spanMap_apply]
    abel

/-- **Volume of a Parallelogram**:
`MeasureTheory.volume (parallelogramSet O a b) = ENNReal.ofReal |det2 a b| * volume unitSquare`. -/
theorem volume_parallelogramSet (O a b : ℝ²) :
    MeasureTheory.volume (parallelogramSet O a b) =
    ENNReal.ofReal |det2 a b| * MeasureTheory.volume unitSquare := by
  rw [parallelogramSet_eq_image, MeasureTheory.measure_vadd,
    MeasureTheory.Measure.addHaar_image_linearMap, det_spanMap]

/-- **Euclid I.43 (Lebesgue Measure / Volume)**:
For any `A B C : ℝ²` and `t : ℝ`, the two complement parallelogram sets have identical
Lebesgue measure (`MeasureTheory.volume`). -/
theorem gnomon_theorem_volume (A B C : ℝ²) (t : ℝ) :
    MeasureTheory.volume (complement1Set A B C t) =
    MeasureTheory.volume (complement2Set A B C t) := by
  simp only [complement1Set, complement2Set, volume_parallelogramSet]
  have hdet : |det2 ((1 - t) • (B - A)) (t • (C - A))| =
      |det2 (t • (B - A)) ((1 - t) • (C - A))| := by
    have h1 := (gnomon_theorem_area A B C t).2
    simpa only [areaPara] using h1
  rw [hdet]

/-- In `ℝ²`, if `det2 (B - A) (C - A) ≠ 0`, every point `P` has a representation
`P = A + s • (B - A) + t • (C - A)`. -/
lemma exists_coords_of_det2_ne_zero {A B C : ℝ²} (hdet : det2 (B - A) (C - A) ≠ 0)
    (P : ℝ²) : ∃ s t : ℝ, P = A + s • (B - A) + t • (C - A) := by
  let u := B - A
  let v := C - A
  let w := P - A
  let d := det2 u v
  have hd_ne : d ≠ 0 := hdet
  have hd_inv : ∀ x y : ℝ, x / d * (y * d) = x * y := fun x y => by
    rw [← mul_assoc, mul_comm (x / d) y, mul_assoc, div_mul_cancel₀ _ hd_ne, mul_comm]
  refine ⟨(w 0 * v 1 - w 1 * v 0) / d, (u 0 * w 1 - u 1 * w 0) / d, ?_⟩
  ext i
  fin_cases i
  · change P 0 = (A + ((w 0 * v 1 - w 1 * v 0) / d) • u + ((u 0 * w 1 - u 1 * w 0) / d) • v) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    apply mul_right_cancel₀ hd_ne
    rw [add_mul, add_mul, mul_assoc, mul_assoc, hd_inv, hd_inv]
    have hw0 : w 0 = P 0 - A 0 := rfl
    have hw1 : w 1 = P 1 - A 1 := rfl
    have hd : d = u 0 * v 1 - u 1 * v 0 := rfl
    rw [hw0, hw1, hd]
    ring
  · change P 1 = (A + ((w 0 * v 1 - w 1 * v 0) / d) • u + ((u 0 * w 1 - u 1 * w 0) / d) • v) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    apply mul_right_cancel₀ hd_ne
    rw [add_mul, add_mul, mul_assoc, mul_assoc, hd_inv, hd_inv]
    have hw0 : w 0 = P 0 - A 0 := rfl
    have hw1 : w 1 = P 1 - A 1 := rfl
    have hd : d = u 0 * v 1 - u 1 * v 0 := rfl
    rw [hw0, hw1, hd]
    ring

/-- **Converse of the Theorem of the Gnomon**:
If `det2 (B - A) (C - A) ≠ 0` and `P = A + s • (B - A) + t • (C - A)` determines complement
parallelograms of equal signed area, then `s = t` and `P` lies on the diagonal line
`affineSpan ℝ {A, A + (B - A) + (C - A)}`. -/
theorem gnomon_theorem_converse {A B C P : ℝ²} (hdet : det2 (B - A) (C - A) ≠ 0)
    {s t : ℝ} (hP : P = A + s • (B - A) + t • (C - A))
    (heq : signedAreaPara ((1 - s) • (B - A)) (t • (C - A)) =
      signedAreaPara (s • (B - A)) ((1 - t) • (C - A))) :
    s = t ∧ P ∈ affineSpan ℝ ({A, A + (B - A) + (C - A)} : Set ℝ²) := by
  have hdiff := gnomon_signed_area_diff A B C s t
  rw [heq, sub_self] at hdiff
  have hts : t - s = 0 := by
    rcases mul_eq_zero.mp hdiff.symm with h | h
    · exact h
    · exact absurd h hdet
  have hst : s = t := by linarith
  refine ⟨hst, ?_⟩
  rw [hP, hst]
  have hline : A + t • (B - A) + t • (C - A) =
      AffineMap.lineMap A (A + (B - A) + (C - A)) t := by
    simp only [AffineMap.lineMap_apply_module]
    module
  rw [hline]
  exact AffineMap.lineMap_mem_affineSpan_pair t A (A + (B - A) + (C - A))

end GnomonTheorem
