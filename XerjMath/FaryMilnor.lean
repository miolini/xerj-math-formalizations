module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Fary-Milnor Theorem and Fenchel's Theorem via Crofton's Formula

This file formalizes polygonal total curvature in `ℝ³` (`EuclideanSpace ℝ (Fin 3)`):

1. **Polygonal total curvature** (`ClosedPolygon`, `unitTangent`, `turningAngle`,
   `totalCurvature`): for a closed polygon `P : Fin n → ℝ³` (`n ≥ 3`) with nondegenerate edges,
   `totalCurvature P = ∑ i, arccos ⟪T_{i-1}, T_i⟫`.
2. **Crofton's integral formula** (`crofton_formula`): the normalized spherical average
   (`sphericalAvg`) of the number of local maxima `numMaxima P u` of `x ↦ ⟪x, u⟫` equals
   `P.totalCurvature / (2 * π)`.
3. **Fenchel's theorem** (`fenchel_theorem`): for every closed polygon in `ℝ³`,
   `2 * π ≤ P.totalCurvature`.
4. **Fary-Milnor theorem** (`fary_milnor_theorem`): if every generic direction `u` has at
   least `2` local maxima (`2 ≤ P.numMaxima u`), then `4 * π ≤ P.totalCurvature`.
-/

namespace FaryMilnor

open Real MeasureTheory Metric
open scoped RealInnerProductSpace

public section

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-- A closed polygonal curve in `ℝ³` with `n ≥ 3` vertices and nondegenerate edges. -/
structure ClosedPolygon (n : ℕ) [NeZero n] where
  /-- At least 3 vertices. -/
  hn : 3 ≤ n
  /-- Vertex positions. -/
  pos : Fin n → Euc3
  /-- Consecutive vertices are distinct. -/
  edge_ne : ∀ i : Fin n, pos (i + 1) ≠ pos i

variable {n : ℕ} [NeZero n]

/-- The `i`-th edge vector `P_{i+1} - P_i`. -/
noncomputable def ClosedPolygon.edgeVec (P : ClosedPolygon n) (i : Fin n) : Euc3 :=
  P.pos (i + 1) - P.pos i

theorem ClosedPolygon.edgeVec_ne_zero (P : ClosedPolygon n) (i : Fin n) :
    P.edgeVec i ≠ 0 :=
  sub_ne_zero.mpr (P.edge_ne i)

/-- The `i`-th unit tangent vector `T_i`. -/
noncomputable def ClosedPolygon.unitTangent (P : ClosedPolygon n) (i : Fin n) : Euc3 :=
  (‖P.edgeVec i‖)⁻¹ • P.edgeVec i

theorem ClosedPolygon.norm_unitTangent (P : ClosedPolygon n) (i : Fin n) :
    ‖P.unitTangent i‖ = 1 := by
  rw [ClosedPolygon.unitTangent, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (P.edgeVec_ne_zero i))

/-- Turning angle `θ_i = arccos ⟪T_{i-1}, T_i⟫ ∈ [0, π]` at vertex `i`. -/
noncomputable def ClosedPolygon.turningAngle (P : ClosedPolygon n) (i : Fin n) : ℝ :=
  Real.arccos ⟪P.unitTangent (i - 1), P.unitTangent i⟫

/-- Total curvature `∑ i, θ_i` of a closed polygonal curve. -/
noncomputable def ClosedPolygon.totalCurvature (P : ClosedPolygon n) : ℝ :=
  ∑ i : Fin n, P.turningAngle i

/-- Vertex `i` is a strict local maximum of `x ↦ ⟪x, u⟫` if `⟪T_{i-1}, u⟫ > 0` and
`⟪T_i, u⟫ < 0`. -/
def ClosedPolygon.isLocalMax (P : ClosedPolygon n) (u : Euc3) (i : Fin n) : Prop :=
  0 < ⟪P.unitTangent (i - 1), u⟫ ∧ ⟪P.unitTangent i, u⟫ < 0

/-- Number of strict local maxima of `x ↦ ⟪x, u⟫` on `P`. -/
noncomputable def ClosedPolygon.numMaxima (P : ClosedPolygon n) (u : Euc3) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun i : Fin n => P.isLocalMax u i)).card

/-- Normalized spherical average of a homogeneous function `f : ℝ³ → ℝ`, computed via the
unit ball `Metric.ball (0 : Euc3) 1`. -/
noncomputable def sphericalAvg (f : Euc3 → ℝ) : ℝ :=
  (volume (Metric.ball (0 : Euc3) 1)).toReal⁻¹ * ∫ u in Metric.ball (0 : Euc3) 1, f u

private lemma volume_ball_pos : 0 < (volume (Metric.ball (0 : Euc3) 1)).toReal := by
  have h_pos : 0 < volume (Metric.ball (0 : Euc3) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have h_ne_top : volume (Metric.ball (0 : Euc3) 1) ≠ ⊤ :=
    ProperSpace.isCompact_closedBall (0 : Euc3) 1 |>.measure_lt_top.trans_le'
      (measure_mono Metric.ball_subset_closedBall) |>.ne
  exact ENNReal.toReal_pos h_pos.ne' h_ne_top

private lemma sphericalAvg_const_one : sphericalAvg (fun _ => (1 : ℝ)) = 1 := by
  simp only [sphericalAvg, setIntegral_const, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ volume_ball_pos.ne'

private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → Euc3 → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Metric.ball (0 : Euc3) 1)) :
    IntegrableOn (fun u => ∑ i ∈ s, f i u) (Metric.ball (0 : Euc3) 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma sphericalAvg_sum {ι : Type*} (s : Finset ι) (f : ι → Euc3 → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Metric.ball (0 : Euc3) 1)) :
    sphericalAvg (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, sphericalAvg (f i) := by
  classical
  simp only [sphericalAvg]
  have h_int : ∫ u in Metric.ball (0 : Euc3) 1, ∑ i ∈ s, f i u =
      ∑ i ∈ s, ∫ u in Metric.ball (0 : Euc3) 1, f i u := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrableOn_finset_sum' s f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]
  rw [h_int, Finset.mul_sum]

private lemma sphericalAvg_mono_ae {f g : Euc3 → ℝ}
    (hf : IntegrableOn f (Metric.ball (0 : Euc3) 1))
    (hg : IntegrableOn g (Metric.ball (0 : Euc3) 1))
    (h_le : ∀ᵐ u ∂(volume.restrict (Metric.ball (0 : Euc3) 1)), f u ≤ g u) :
    sphericalAvg f ≤ sphericalAvg g := by
  refine mul_le_mul_of_nonneg_left (integral_mono_ae hf hg h_le) (inv_nonneg.mpr volume_ball_pos.le)

/-- Spherical wedge `{u ∈ ℝ³ | 0 < ⟪a, u⟫ ∧ ⟪b, u⟫ < 0}`. -/
def wedgeSet (a b : Euc3) : Set Euc3 :=
  {u | 0 < ⟪a, u⟫ ∧ ⟪b, u⟫ < 0}

private lemma measurableSet_wedgeSet (a b : Euc3) : MeasurableSet (wedgeSet a b) := by
  have h1 : MeasurableSet {u : Euc3 | 0 < ⟪a, u⟫} :=
    measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
  have h2 : MeasurableSet {u : Euc3 | ⟪b, u⟫ < 0} :=
    measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const
  exact h1.inter h2

private lemma integrableOn_indicator_one (s : Set Euc3) (hs : MeasurableSet s) :
    IntegrableOn (s.indicator (fun _ => (1 : ℝ))) (Metric.ball (0 : Euc3) 1) := by
  have h_fin : volume (Metric.ball (0 : Euc3) 1) < ⊤ :=
    (ProperSpace.isCompact_closedBall (0 : Euc3) 1).measure_lt_top.trans_le'
      (measure_mono Metric.ball_subset_closedBall)
  refine Integrable.indicator ?_ hs
  exact integrableOn_const (hs := h_fin.ne)

private lemma hyperplane_measure_zero (v : Euc3) (hv : v ≠ 0) :
    volume {u : Euc3 | ⟪v, u⟫ = 0} = 0 := by
  let L : Euc3 →ₗ[ℝ] ℝ := innerSL ℝ v
  have h_ker : {u : Euc3 | ⟪v, u⟫ = 0} = (L.ker : Set Euc3) := by
    ext u; simp [L]
  have h_ne_top : L.ker ≠ ⊤ := by
    intro h_top
    have hv_mem : v ∈ L.ker := h_top ▸ Submodule.mem_top
    have h0 : ⟪v, v⟫ = 0 := hv_mem
    rw [real_inner_self_eq_norm_sq] at h0
    exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  rw [h_ker]
  exact Measure.addHaar_submodule volume L.ker h_ne_top

private lemma volume_ball_wedge_std (α : ℝ) (hα₀ : 0 < α) (hαπ : α < π) :
    (volume (Metric.ball (0 : Euc3) 1 ∩
      {u : Euc3 | 0 < u 0 ∧ Real.cos α * u 0 + Real.sin α * u 1 < 0})).toReal =
      (α / (2 * π)) * (volume (Metric.ball (0 : Euc3) 1)).toReal := by
  let B := Metric.ball (0 : Euc3) 1
  let W := {u : Euc3 | 0 < u 0 ∧ Real.cos α * u 0 + Real.sin α * u 1 < 0}
  -- Map `Euc3` to `ℝ × (ℝ × ℝ)` via `(z, (x, y))` preserving `volume`.
  let e₁ : (Fin 3 → ℝ) ≃ᵐ Euc3 := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  let e₂ : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let e₃ : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.funUnique (Fin 1) ℝ))
  let e : ℝ × (ℝ × ℝ) ≃ᵐ Euc3 :=
    ((MeasurableEquiv.refl ℝ).prodCongr e₃.symm).trans (e₂.symm.trans e₁)
  have he_mp : MeasurePreserving e volume volume := by
    have mp1 : MeasurePreserving e₁ volume volume := PiLp.volume_preserving_toLp (Fin 3)
    have mp2 : MeasurePreserving e₂ volume volume := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
    have mp3 : MeasurePreserving e₃ volume volume := by
      have m3a := volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
      have m3b := MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))
        (volume_preserving_funUnique (Fin 1) ℝ)
      exact m3b.comp m3a
    exact mp1.comp (mp2.symm.comp (MeasurePreserving.prod (MeasurePreserving.id volume) mp3.symm))
  -- Rewrite both `volume (B ∩ W)` and `volume B` as integrals over `ℝ × (ℝ × ℝ)`.
  have h_e_coord : ∀ (z x y : ℝ),
      (e (z, (x, y)) 0 = x) ∧ (e (z, (x, y)) 1 = y) ∧ (e (z, (x, y)) 2 = z) ∧
      (‖e (z, (x, y))‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) := by
    intro z x y
    have h0 : e (z, (x, y)) 0 = x := by
      change (Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 z
        (Fin.insertNth (α := fun _ : Fin 2 => ℝ) 0 x (fun _ => y))) ((2 : Fin 3).succAbove 0) = x
      rw [Fin.insertNth_apply_succAbove]
      exact Fin.insertNth_apply_same (α := fun _ : Fin 2 => ℝ) 0 x (fun _ => y)
    have h1 : e (z, (x, y)) 1 = y := by
      change (Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 z
        (Fin.insertNth (α := fun _ : Fin 2 => ℝ) 0 x (fun _ => y))) ((2 : Fin 3).succAbove 1) = y
      rw [Fin.insertNth_apply_succAbove]
      exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 2 => ℝ) 0 x (fun _ => y) 0
    have h2 : e (z, (x, y)) 2 = z := rfl
    have h_norm : ‖e (z, (x, y))‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, h0, h1, h2]
    exact ⟨h0, h1, h2, h_norm⟩
  have h_ball_eq : e ⁻¹' B = {p : ℝ × (ℝ × ℝ) | p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 < 1} := by
    ext ⟨z, ⟨x, y⟩⟩
    simp only [Set.mem_preimage, B, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    rw [← sq_lt_one_iff₀ (norm_nonneg _), (h_e_coord z x y).2.2.2]
  have h_wedge_eq : e ⁻¹' (B ∩ W) =
      {p : ℝ × (ℝ × ℝ) | (p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 < 1) ∧
        (0 < p.2.1 ∧ Real.cos α * p.2.1 + Real.sin α * p.2.2 < 0)} := by
    ext ⟨z, ⟨x, y⟩⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, B, W, Metric.mem_ball, dist_zero_right,
      Set.mem_ofPred_eq]
    rw [← sq_lt_one_iff₀ (norm_nonneg _), (h_e_coord z x y).2.2.2,
      (h_e_coord z x y).1, (h_e_coord z x y).2.1]
  have h_vol_B : (volume B).toReal =
      ∫ p : ℝ × (ℝ × ℝ),
        (if p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 < 1 then (1 : ℝ) else 0) := by
    rw [← he_mp.measure_preimage measurableSet_ball.nullMeasurableSet, h_ball_eq, ← Measure.real_def]
    have h_m : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 < 1} :=
      measurableSet_lt (by fun_prop) measurable_const
    rw [← integral_indicator_one h_m]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [Set.indicator]
  have h_vol_BW : (volume (B ∩ W)).toReal =
      ∫ p : ℝ × (ℝ × ℝ),
        (if p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 < 1 ∧
            (0 < p.2.1 ∧ Real.cos α * p.2.1 + Real.sin α * p.2.2 < 0) then (1 : ℝ) else 0) := by
    have h_meas_W : MeasurableSet W := by
      have h0 : Measurable (fun u : Euc3 => u 0) := (PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable
      have h1 : Measurable (fun u : Euc3 => u 1) := (PiLp.continuous_apply 2 (fun _ => ℝ) 1).measurable
      have h_eq : W = {u : Euc3 | 0 < u 0} ∩
          {u : Euc3 | Real.cos α * u 0 + Real.sin α * u 1 < 0} := rfl
      rw [h_eq]
      exact (measurableSet_lt measurable_const h0).inter
        (measurableSet_lt ((measurable_const.mul h0).add (measurable_const.mul h1)) measurable_const)
    have h_meas : MeasurableSet (B ∩ W) := measurableSet_ball.inter h_meas_W
    rw [← he_mp.measure_preimage h_meas.nullMeasurableSet, h_wedge_eq, ← Measure.real_def]
    have h_m : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 < 1 ∧
        (0 < p.2.1 ∧ Real.cos α * p.2.1 + Real.sin α * p.2.2 < 0)} := by
      have h_eq : {p : ℝ × (ℝ × ℝ) | p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 < 1 ∧
          (0 < p.2.1 ∧ Real.cos α * p.2.1 + Real.sin α * p.2.2 < 0)} =
          {p : ℝ × (ℝ × ℝ) | p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 < 1} ∩
            ({p : ℝ × (ℝ × ℝ) | 0 < p.2.1} ∩
              {p : ℝ × (ℝ × ℝ) | Real.cos α * p.2.1 + Real.sin α * p.2.2 < 0}) := rfl
      rw [h_eq]
      refine (measurableSet_lt (by fun_prop) measurable_const).inter ?_
      exact (measurableSet_lt measurable_const (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) measurable_const)
    rw [← integral_indicator_one h_m]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [Set.indicator]
  -- Apply Fubini + polarCoord on `ℝ × ℝ`!
  have h_ball_lt_top : volume (Metric.ball (0 : Euc3) 1) < ⊤ :=
    ((isCompact_closedBall (0 : Euc3) 1).measure_lt_top (μ := volume)).trans_le'
      (measure_mono Metric.ball_subset_closedBall)
  have h_int_B : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      if p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 < 1 then (1 : ℝ) else 0) := by
    have h_meas : MeasurableSet (e ⁻¹' B) := (measurableSet_ball).preimage he_mp.measurable
    have h_vol_fin : volume (e ⁻¹' B) ≠ ⊤ := by
      rw [he_mp.measure_preimage measurableSet_ball.nullMeasurableSet]
      exact h_ball_lt_top.ne
    have h_ic := integrableOn_const (μ := volume) (s := e ⁻¹' B) (C := (1 : ℝ)) (hs := h_vol_fin)
    rw [← integrable_indicator_iff h_meas] at h_ic
    refine h_ic.congr (Filter.Eventually.of_forall fun p => ?_)
    rw [h_ball_eq]; simp [Set.indicator]
  have h_int_BW : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      if p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 < 1 ∧
          (0 < p.2.1 ∧ Real.cos α * p.2.1 + Real.sin α * p.2.2 < 0) then (1 : ℝ) else 0) := by
    have h_m : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 < 1 ∧
        (0 < p.2.1 ∧ Real.cos α * p.2.1 + Real.sin α * p.2.2 < 0)} := by
      have h_eq : {p : ℝ × (ℝ × ℝ) | p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 < 1 ∧
          (0 < p.2.1 ∧ Real.cos α * p.2.1 + Real.sin α * p.2.2 < 0)} =
          {p : ℝ × (ℝ × ℝ) | p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 < 1} ∩
            ({p : ℝ × (ℝ × ℝ) | 0 < p.2.1} ∩
              {p : ℝ × (ℝ × ℝ) | Real.cos α * p.2.1 + Real.sin α * p.2.2 < 0}) := rfl
      rw [h_eq]
      refine (measurableSet_lt (by fun_prop) measurable_const).inter ?_
      exact (measurableSet_lt measurable_const (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) measurable_const)
    refine h_int_B.mono' (Measurable.aestronglyMeasurable
      (Measurable.ite h_m measurable_const measurable_const)) (Filter.Eventually.of_forall fun p => ?_)
    split_ifs <;> simp_all
  rw [h_vol_BW, h_vol_B, Measure.volume_eq_prod,
    integral_prod _ (by simpa [← Measure.volume_eq_prod] using h_int_BW),
    integral_prod _ (by simpa [← Measure.volume_eq_prod] using h_int_B)]
  -- Compute the inner `ℝ × ℝ` integral for each `z` using `integral_comp_polarCoord_symm`!
  have h_inner_eq : ∀ z : ℝ,
      (∫ q : ℝ × ℝ, if q.1 ^ 2 + q.2 ^ 2 + z ^ 2 < 1 ∧
          (0 < q.1 ∧ Real.cos α * q.1 + Real.sin α * q.2 < 0) then (1 : ℝ) else 0) =
      (α / (2 * π)) * ∫ q : ℝ × ℝ, if q.1 ^ 2 + q.2 ^ 2 + z ^ 2 < 1 then (1 : ℝ) else 0 := by
    intro z
    rw [← integral_comp_polarCoord_symm, ← integral_comp_polarCoord_symm]
    have h_simp_num : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
        p.1 • (if (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + z ^ 2 < 1 ∧
            (0 < (polarCoord.symm p).1 ∧
              Real.cos α * (polarCoord.symm p).1 + Real.sin α * (polarCoord.symm p).2 < 0)
          then (1 : ℝ) else 0) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
          (if p.1 ^ 2 + z ^ 2 < 1 then p.1 else 0) *
            (if p.2 ∈ Set.Ioo (-π / 2) (-π / 2 + α) then (1 : ℝ) else 0) := by
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun ⟨r, θ⟩ ⟨hr, hθ⟩ => ?_
      have hr0 : 0 < r := hr
      have h_sq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have h_trig : 0 < r * Real.cos θ ∧ Real.cos α * (r * Real.cos θ) + Real.sin α * (r * Real.sin θ) < 0 ↔
          θ ∈ Set.Ioo (-π / 2) (-π / 2 + α) := by
        have h_cos_pos : 0 < r * Real.cos θ ↔ 0 < Real.cos θ := mul_pos_iff_of_pos_left hr0
        have h_sin_eq : Real.cos α * (r * Real.cos θ) + Real.sin α * (r * Real.sin θ) =
            r * Real.cos (θ - α) := by
          rw [Real.cos_sub]; ring
        have h_cos_neg : r * Real.cos (θ - α) < 0 ↔ Real.cos (θ - α) < 0 :=
          ⟨fun h => neg_of_mul_neg_right h hr0.le, fun h => mul_neg_of_pos_of_neg hr0 h⟩
        rw [h_cos_pos, h_sin_eq, h_cos_neg]
        constructor
        · rintro ⟨hc1, hc2⟩
          have h_pi2 : -(π / 2) < θ ∧ θ < π / 2 := by
            by_contra h_not
            have h_nonpos : Real.cos θ ≤ 0 := by
              rcases le_or_gt θ (-(π / 2)) with h_le | h_gt
              · have h_mem : θ + π ∈ Set.Icc (-(π / 2)) (π / 2) := by
                  have := hθ.1; constructor <;> linarith
                have := Real.cos_nonneg_of_mem_Icc h_mem
                rw [Real.cos_add_pi] at this
                linarith
              · have h_ge : π / 2 ≤ θ := by
                  by_contra h_lt; exact h_not ⟨h_gt, lt_of_not_ge h_lt⟩
                have h_mem : θ - π ∈ Set.Icc (-(π / 2)) (π / 2) := by
                  have := hθ.2; constructor <;> linarith
                have := Real.cos_nonneg_of_mem_Icc h_mem
                rw [Real.cos_sub_pi] at this
                linarith
            linarith
          have h_lt_alpha : θ < -π / 2 + α := by
            by_contra h_ge
            push Not at h_ge
            have h_mem : θ - α ∈ Set.Icc (-(π / 2)) (π / 2) := by
              constructor <;> linarith
            have := Real.cos_nonneg_of_mem_Icc h_mem
            linarith
          exact ⟨by linarith [h_pi2.1], h_lt_alpha⟩
        · rintro ⟨h1, h2⟩
          refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_⟩
          have h_mem : θ - α + π ∈ Set.Ioo (-(π / 2)) (π / 2) := by
            constructor <;> linarith
          have := Real.cos_pos_of_mem_Ioo h_mem
          rw [Real.cos_add_pi] at this
          linarith
      simp only [polarCoord_symm_apply, smul_eq_mul]
      rw [h_sq]
      by_cases h1 : r ^ 2 + z ^ 2 < 1 <;> by_cases h2 : θ ∈ Set.Ioo (-π / 2) (-π / 2 + α)
      · have h2' := h_trig.mpr h2; simp [h1, h2, h2']
      · have h2' : ¬ (0 < r * Real.cos θ ∧ Real.cos α * (r * Real.cos θ) + Real.sin α * (r * Real.sin θ) < 0) :=
          fun h => h2 (h_trig.mp h)
        simp [h1, h2, h2']
      · simp [h1, h2]
      · simp [h1, h2]
    have h_simp_den : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
        p.1 • (if (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + z ^ 2 < 1 then (1 : ℝ) else 0) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
          (if p.1 ^ 2 + z ^ 2 < 1 then p.1 else 0) * (1 : ℝ) := by
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun ⟨r, θ⟩ _ => ?_
      have h_sq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
      rw [h_sq]
      split_ifs <;> ring
    rw [polarCoord_target, h_simp_num, h_simp_den]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [integral_prod_mul (fun r => if r ^ 2 + z ^ 2 < 1 then r else 0)
        (fun θ => if θ ∈ Set.Ioo (-π / 2) (-π / 2 + α) then (1 : ℝ) else 0),
      integral_prod_mul (fun r => if r ^ 2 + z ^ 2 < 1 then r else 0) (fun _ => (1 : ℝ))]
    have h_theta_num : ∫ θ in Set.Ioo (-π) π, (if θ ∈ Set.Ioo (-π / 2) (-π / 2 + α) then (1 : ℝ) else 0) = α := by
      have h_sub : Set.Ioo (-π / 2) (-π / 2 + α) ⊆ Set.Ioo (-π) π := fun θ h =>
        ⟨by linarith [h.1], by linarith [h.2]⟩
      have h_ind : (fun θ : ℝ => if θ ∈ Set.Ioo (-π / 2) (-π / 2 + α) then (1 : ℝ) else 0) =
          (Set.Ioo (-π / 2) (-π / 2 + α)).indicator (fun _ => 1) := by
        ext θ; simp [Set.indicator]
      rw [h_ind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr h_sub,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo]
      simp [max_eq_left hα₀.le]
    have h_theta_den : ∫ _θ in Set.Ioo (-π) π, (1 : ℝ) = 2 * π := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo]
      rw [max_eq_left (by linarith [pi_pos])]
      ring
    rw [h_theta_num, h_theta_den]
    field_simp
  simp_rw [h_inner_eq, integral_const_mul]

private lemma measure_ball_wedge_of_onb (B_onb : OrthonormalBasis (Fin 3) ℝ Euc3)
    (a b : Euc3) (α : ℝ) (hB0 : B_onb 0 = a)
    (h_b_eq : b = Real.cos α • B_onb 0 + Real.sin α • B_onb 1) :
    volume (Metric.ball (0 : Euc3) 1 ∩ wedgeSet a b) =
      volume (Metric.ball (0 : Euc3) 1 ∩
        {u : Euc3 | 0 < u 0 ∧ Real.cos α * u 0 + Real.sin α * u 1 < 0}) := by
  have h_pre_wedge : B_onb.repr ⁻¹' {u : Euc3 | 0 < u 0 ∧ Real.cos α * u 0 + Real.sin α * u 1 < 0} =
      wedgeSet a b := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, wedgeSet]
    have hu0 : B_onb.repr u 0 = ⟪a, u⟫ := by
      rw [← hB0, B_onb.repr_apply_apply, real_inner_comm]
    have hu1 : B_onb.repr u 1 = ⟪B_onb 1, u⟫ := by
      rw [B_onb.repr_apply_apply, real_inner_comm]
    rw [hu0, hu1, h_b_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hB0]
  have h_pre_ball : B_onb.repr ⁻¹' Metric.ball (0 : Euc3) 1 = Metric.ball (0 : Euc3) 1 := by
    simp [LinearIsometryEquiv.preimage_ball]
  have h_mp : MeasurePreserving B_onb.repr volume volume := B_onb.measurePreserving_repr
  conv_lhs => rw [← h_pre_ball, ← h_pre_wedge, ← Set.preimage_inter]
  have h_mW : MeasurableSet {u : Euc3 | 0 < u 0 ∧ Real.cos α * u 0 + Real.sin α * u 1 < 0} := by
    have h0 : Measurable (fun u : Euc3 => u 0) := (PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable
    have h1 : Measurable (fun u : Euc3 => u 1) := (PiLp.continuous_apply 2 (fun _ => ℝ) 1).measurable
    have h_eq : {u : Euc3 | 0 < u 0 ∧ Real.cos α * u 0 + Real.sin α * u 1 < 0} =
        {u : Euc3 | 0 < u 0} ∩ {u : Euc3 | Real.cos α * u 0 + Real.sin α * u 1 < 0} := rfl
    rw [h_eq]
    exact (measurableSet_lt measurable_const h0).inter
      (measurableSet_lt ((measurable_const.mul h0).add (measurable_const.mul h1)) measurable_const)
  exact h_mp.measure_preimage (measurableSet_ball.inter h_mW).nullMeasurableSet

private lemma sphericalAvg_wedge (a b : Euc3) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    sphericalAvg ((wedgeSet a b).indicator (fun _ => (1 : ℝ))) =
      Real.arccos ⟪a, b⟫ / (2 * π) := by
  rw [sphericalAvg, integral_indicator (measurableSet_wedgeSet a b), Measure.restrict_restrict
    (measurableSet_wedgeSet a b), Set.inter_comm]
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  by_cases hab : a = b
  · subst hab
    have h_empty : Metric.ball (0 : Euc3) 1 ∩ wedgeSet a a = ∅ := by
      ext u; simp [wedgeSet]; intro h1 h2; linarith
    have h_inner : ⟪a, a⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, ha, one_pow]
    rw [h_empty, measure_empty, ENNReal.toReal_zero, mul_zero, h_inner, Real.arccos_one,
      zero_div]
  · by_cases hab_neg : a = -b
    · subst hab_neg
      have h_eq_pos : wedgeSet (-b) b = {u : Euc3 | 0 < ⟪-b, u⟫} := by
        ext u
        simp only [wedgeSet, Set.mem_ofPred_eq, inner_neg_left]
        constructor
        · intro h; exact h.1
        · intro h; exact ⟨h, by linarith⟩
      let Spos := {u : Euc3 | 0 < ⟪-b, u⟫}
      let Sneg := {u : Euc3 | ⟪-b, u⟫ < 0}
      have h_neg_mp : MeasurePreserving (fun u : Euc3 => -u) volume volume :=
        Measure.measurePreserving_neg volume
      have h_pre : (fun u : Euc3 => -u) ⁻¹' (Metric.ball (0 : Euc3) 1 ∩ Sneg) =
          Metric.ball (0 : Euc3) 1 ∩ Spos := by
        ext u
        simp [Spos, Sneg, Metric.mem_ball, dist_zero_right, inner_neg_right]
      have h_vol_eq : volume (Metric.ball (0 : Euc3) 1 ∩ Spos) =
          volume (Metric.ball (0 : Euc3) 1 ∩ Sneg) := by
        rw [← h_pre]
        exact h_neg_mp.measure_preimage (measurableSet_ball.inter
          (measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const)).nullMeasurableSet
      have h_null : volume {u : Euc3 | ⟪-b, u⟫ = 0} = 0 :=
        hyperplane_measure_zero (-b) (by rw [← norm_ne_zero_iff, norm_neg, hb]; exact one_ne_zero)
      have h_disj : Disjoint (Metric.ball (0 : Euc3) 1 ∩ Spos) (Metric.ball (0 : Euc3) 1 ∩ Sneg) := by
        rw [Set.disjoint_left]
        intro u hu1 hu2
        have h1 : 0 < ⟪-b, u⟫ := hu1.2
        have h2 : ⟪-b, u⟫ < 0 := hu2.2
        linarith
      have h_union : Metric.ball (0 : Euc3) 1 ⊆
          (Metric.ball (0 : Euc3) 1 ∩ Spos) ∪ (Metric.ball (0 : Euc3) 1 ∩ Sneg) ∪
            {u : Euc3 | ⟪-b, u⟫ = 0} := by
        intro u hu
        rcases lt_trichotomy ⟪-b, u⟫ 0 with h | h | h
        · exact Or.inl (Or.inr ⟨hu, h⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inl ⟨hu, h⟩)
      have h_vol_le : volume (Metric.ball (0 : Euc3) 1) ≤
          volume (Metric.ball (0 : Euc3) 1 ∩ Spos) + volume (Metric.ball (0 : Euc3) 1 ∩ Sneg) := by
        calc volume (Metric.ball (0 : Euc3) 1)
            ≤ volume ((Metric.ball (0 : Euc3) 1 ∩ Spos) ∪ (Metric.ball (0 : Euc3) 1 ∩ Sneg) ∪
                {u : Euc3 | ⟪-b, u⟫ = 0}) := measure_mono h_union
          _ ≤ volume ((Metric.ball (0 : Euc3) 1 ∩ Spos) ∪ (Metric.ball (0 : Euc3) 1 ∩ Sneg)) +
                volume {u : Euc3 | ⟪-b, u⟫ = 0} := measure_union_le _ _
          _ = volume (Metric.ball (0 : Euc3) 1 ∩ Spos) + volume (Metric.ball (0 : Euc3) 1 ∩ Sneg) := by
              rw [h_null, add_zero, measure_union h_disj (measurableSet_ball.inter
                (measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const))]
      have h_vol_ge : volume (Metric.ball (0 : Euc3) 1 ∩ Spos) + volume (Metric.ball (0 : Euc3) 1 ∩ Sneg) ≤
          volume (Metric.ball (0 : Euc3) 1) := by
        rw [← measure_union h_disj (measurableSet_ball.inter
          (measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const))]
        exact measure_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      have h_vol_2 : volume (Metric.ball (0 : Euc3) 1) = 2 * volume (Metric.ball (0 : Euc3) 1 ∩ Spos) := by
        have := le_antisymm h_vol_le h_vol_ge
        rw [← h_vol_eq, ← two_mul] at this
        exact this
      rw [h_eq_pos]
      change (volume (Metric.ball (0 : Euc3) 1)).toReal⁻¹ *
          (volume (Metric.ball (0 : Euc3) 1 ∩ Spos)).toReal =
        Real.arccos ⟪-b, b⟫ / (2 * π)
      have h_toReal : (volume (Metric.ball (0 : Euc3) 1)).toReal =
          2 * (volume (Metric.ball (0 : Euc3) 1 ∩ Spos)).toReal := by
        rw [h_vol_2, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
      rw [h_toReal, mul_inv, mul_assoc, inv_mul_cancel₀ (by
        have := volume_ball_pos; linarith), mul_one]
      have h_inner : ⟪-b, b⟫ = -1 := by
        rw [inner_neg_left, real_inner_self_eq_norm_sq, hb, one_pow]
      rw [h_inner, Real.arccos_neg_one]
      field_simp [pi_ne_zero]
    · -- General case: `a ≠ b` and `a ≠ -b`, so `|⟪a, b⟫| < 1`.
      have h_abs_lt : |⟪a, b⟫| < 1 := by
        have h_le : |⟪a, b⟫| ≤ 1 := by
          simpa [ha, hb] using abs_real_inner_le_norm a b
        refine lt_of_le_of_ne h_le fun h_eq => ?_
        rcases (abs_eq zero_le_one).mp h_eq with h1 | h_neg1
        · apply hab
          have h_sq : ‖a - b‖ ^ 2 = 0 := by
            rw [norm_sub_sq_real, ha, hb, h1]; ring
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h_sq))
        · apply hab_neg
          have h_sq : ‖a + b‖ ^ 2 = 0 := by
            rw [norm_add_sq_real, ha, hb, h_neg1]; ring
          exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp h_sq))
      let c := ⟪a, b⟫
      let α := Real.arccos c
      have hc_lt1 : c < 1 := (abs_lt.mp h_abs_lt).2
      have hc_gt1 : -1 < c := (abs_lt.mp h_abs_lt).1
      have hα_pos : 0 < α := Real.arccos_pos.mpr hc_lt1
      have hα_lt_pi : α < π := Real.arccos_lt_pi.mpr hc_gt1
      have h_cos : Real.cos α = c := Real.cos_arccos hc_gt1.le hc_lt1.le
      have h_sin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
      have h_sin_sq : Real.sin α ^ 2 = 1 - c ^ 2 := by
        rw [← h_cos]; linarith [Real.sin_sq_add_cos_sq α]
      let e₀ : Euc3 := a
      let e₁ : Euc3 := (Real.sin α)⁻¹ • (b - c • a)
      have he₀_norm : ‖e₀‖ = 1 := ha
      have he₀₁ : ⟪e₀, e₁⟫ = 0 := by
        simp [e₀, e₁, real_inner_smul_right, inner_sub_right, ha, c]
      have he₁_norm : ‖e₁‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h_sin_pos.le)]
        have h_sq : ‖b - c • a‖ ^ 2 = Real.sin α ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, hb, ha]
          simp only [one_pow, mul_one, sq_abs]
          have hba : ⟪b, a⟫ = c := real_inner_comm a b
          rw [hba, h_sin_sq]
          ring
        have h_n : ‖b - c • a‖ = Real.sin α := by
          rw [← sq_eq_sq₀ (norm_nonneg _) h_sin_pos.le, h_sq]
        rw [h_n, inv_mul_cancel₀ h_sin_pos.ne']
      let e₂ : Euc3 := WithLp.toLp 2 ![
        e₀ 1 * e₁ 2 - e₀ 2 * e₁ 1,
        e₀ 2 * e₁ 0 - e₀ 0 * e₁ 2,
        e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0]
      have he₀₂ : ⟪e₀, e₂⟫ = 0 := by
        rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, e₂]; ring
      have he₁₂ : ⟪e₁, e₂⟫ = 0 := by
        rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, e₂]; ring
      have he₂_norm : ‖e₂‖ = 1 := by
        have h0 : ‖e₀‖ ^ 2 = 1 := by rw [he₀_norm, one_pow]
        have h1 : ‖e₁‖ ^ 2 = 1 := by rw [he₁_norm, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h0 h1
        simp only [Real.norm_eq_abs, sq_abs] at h0 h1
        have h01 : ⟪e₀, e₁⟫ = 0 := he₀₁
        rw [PiLp.inner_apply, Fin.sum_univ_three] at h01
        simp only [RCLike.inner_apply, conj_trivial, mul_comm] at h01
        have he2_0 : e₂ 0 = e₀ 1 * e₁ 2 - e₀ 2 * e₁ 1 := rfl
        have he2_1 : e₂ 1 = e₀ 2 * e₁ 0 - e₀ 0 * e₁ 2 := rfl
        have he2_2 : e₂ 2 = e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0 := rfl
        have h2_sq : ‖e₂‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, he2_0, he2_1, he2_2]
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1 + e₀ 2 * e₁ 2)]
        exact by nlinarith [norm_nonneg e₂]
      have h_ortho : Orthonormal ℝ ![e₀, e₁, e₂] := by
        rw [orthonormal_iff_ite]
        intro i j
        fin_cases i <;> fin_cases j <;> simp [he₀_norm, he₁_norm, he₂_norm, he₀₁, he₀₂, he₁₂,
          real_inner_comm]
      have h_finrank : Module.finrank ℝ Euc3 = Fintype.card (Fin 3) := by simp
      let B_onb : OrthonormalBasis (Fin 3) ℝ Euc3 :=
        (basisOfOrthonormalOfCardEqFinrank h_ortho h_finrank.symm).toOrthonormalBasis
          (by simpa [basisOfOrthonormalOfCardEqFinrank] using h_ortho)
      have hB0 : B_onb 0 = a := by
        simp [B_onb, e₀, basisOfOrthonormalOfCardEqFinrank]
      have hB1 : B_onb 1 = e₁ := by
        simp [B_onb, e₁, basisOfOrthonormalOfCardEqFinrank]
      have h_b_eq : b = Real.cos α • B_onb 0 + Real.sin α • B_onb 1 := by
        rw [hB0, hB1]
        simp only [e₁, smul_smul, mul_inv_cancel₀ h_sin_pos.ne', one_smul, h_cos]
        abel
      have h_vol_eq : volume (Metric.ball (0 : Euc3) 1 ∩ wedgeSet a b) =
          volume (Metric.ball (0 : Euc3) 1 ∩
            {u : Euc3 | 0 < u 0 ∧ Real.cos α * u 0 + Real.sin α * u 1 < 0}) :=
        measure_ball_wedge_of_onb B_onb a b α hB0 h_b_eq
      rw [h_vol_eq, volume_ball_wedge_std α hα_pos hα_lt_pi]
      rw [mul_comm (α / (2 * π)), ← mul_assoc, inv_mul_cancel₀ volume_ball_pos.ne', one_mul]

/-- **Crofton's integral formula on `S²`**: the normalized spherical average of the number of
local maxima of `x ↦ ⟪x, u⟫` on a closed polygon `P` equals `P.totalCurvature / (2 * π)`. -/
theorem crofton_formula (P : ClosedPolygon n) :
    sphericalAvg (fun u => (P.numMaxima u : ℝ)) = P.totalCurvature / (2 * π) := by
  classical
  have h_eq : (fun u => (P.numMaxima u : ℝ)) =
      fun u => ∑ i : Fin n, (wedgeSet (P.unitTangent (i - 1)) (P.unitTangent i)).indicator
        (fun _ => (1 : ℝ)) u := by
    ext u
    dsimp only [ClosedPolygon.numMaxima]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : P.isLocalMax u i
    · have hi_w : u ∈ wedgeSet (P.unitTangent (i - 1)) (P.unitTangent i) := hi
      simp [hi, hi_w]
    · have hi_w : u ∉ wedgeSet (P.unitTangent (i - 1)) (P.unitTangent i) := hi
      simp [hi, hi_w]
  rw [h_eq, sphericalAvg_sum Finset.univ _ (fun i _ =>
    integrableOn_indicator_one _ (measurableSet_wedgeSet _ _))]
  simp_rw [sphericalAvg_wedge _ _ (P.norm_unitTangent _) (P.norm_unitTangent _)]
  rw [← Finset.sum_div]
  rfl

private lemma numMaxima_ge_one_ae (P : ClosedPolygon n) :
    ∀ᵐ u ∂(volume.restrict (Metric.ball (0 : Euc3) 1)), 1 ≤ P.numMaxima u := by
  classical
  have h_null : volume (⋃ i : Fin n, {u : Euc3 | ⟪P.unitTangent i, u⟫ = 0}) = 0 :=
    measure_iUnion_null fun i =>
      hyperplane_measure_zero (P.unitTangent i) (by
        rw [← norm_ne_zero_iff, P.norm_unitTangent i]; exact one_ne_zero)
  have h_ae : ∀ᵐ u ∂(volume.restrict (Metric.ball (0 : Euc3) 1)),
      u ∉ ⋃ i : Fin n, {u : Euc3 | ⟪P.unitTangent i, u⟫ = 0} := by
    rw [ae_iff]
    simp only [not_not]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans h_null.le) bot_le
  filter_upwards [h_ae] with u hu
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hu
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by have := P.hn; omega)
  obtain ⟨i_max, _, hi_max⟩ := Finset.univ.exists_max_image (fun i : Fin n => ⟪P.pos i, u⟫)
    Finset.univ_nonempty
  have h_prev_lt : 0 < ⟪P.unitTangent (i_max - 1), u⟫ := by
    have h_diff : ⟪P.pos i_max, u⟫ - ⟪P.pos (i_max - 1), u⟫ =
        ‖P.edgeVec (i_max - 1)‖ * ⟪P.unitTangent (i_max - 1), u⟫ := by
      have h_ev : P.edgeVec (i_max - 1) = P.pos i_max - P.pos (i_max - 1) := by
        simp [ClosedPolygon.edgeVec]
      rw [← inner_sub_left, ← h_ev, ClosedPolygon.unitTangent, real_inner_smul_left,
        ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (P.edgeVec_ne_zero _)), one_mul]
    have h_le : 0 ≤ ‖P.edgeVec (i_max - 1)‖ * ⟪P.unitTangent (i_max - 1), u⟫ := by
      linarith [hi_max (i_max - 1) (Finset.mem_univ _)]
    have h_norm_pos : 0 < ‖P.edgeVec (i_max - 1)‖ :=
      norm_pos_iff.mpr (P.edgeVec_ne_zero _)
    have h_nonneg : 0 ≤ ⟪P.unitTangent (i_max - 1), u⟫ :=
      nonneg_of_mul_nonneg_right h_le h_norm_pos
    exact lt_of_le_of_ne h_nonneg (Ne.symm (hu (i_max - 1)))
  have h_next_lt : ⟪P.unitTangent i_max, u⟫ < 0 := by
    have h_diff : ⟪P.pos (i_max + 1), u⟫ - ⟪P.pos i_max, u⟫ =
        ‖P.edgeVec i_max‖ * ⟪P.unitTangent i_max, u⟫ := by
      rw [← inner_sub_left, ← ClosedPolygon.edgeVec, ClosedPolygon.unitTangent,
        real_inner_smul_left, ← mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (P.edgeVec_ne_zero _)), one_mul]
    have h_le : ‖P.edgeVec i_max‖ * ⟪P.unitTangent i_max, u⟫ ≤ 0 := by
      linarith [hi_max (i_max + 1) (Finset.mem_univ _)]
    have h_norm_pos : 0 < ‖P.edgeVec i_max‖ :=
      norm_pos_iff.mpr (P.edgeVec_ne_zero _)
    have h_nonpos : ⟪P.unitTangent i_max, u⟫ ≤ 0 :=
      nonpos_of_mul_nonpos_right h_le h_norm_pos
    exact lt_of_le_of_ne h_nonpos (hu i_max)
  exact Finset.card_pos.mpr ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_prev_lt, h_next_lt⟩⟩

/-- **Fenchel's Theorem**: the total curvature of any closed polygonal curve in `ℝ³` is at
least `2 * π`. -/
theorem fenchel_theorem (P : ClosedPolygon n) : 2 * π ≤ P.totalCurvature := by
  have h_ball_lt_top : volume (Metric.ball (0 : Euc3) 1) < ⊤ :=
    ((isCompact_closedBall (0 : Euc3) 1).measure_lt_top (μ := volume)).trans_le'
      (measure_mono Metric.ball_subset_closedBall)
  have h_one_le : (1 : ℝ) ≤ sphericalAvg (fun u => (P.numMaxima u : ℝ)) := by
    rw [← sphericalAvg_const_one]
    refine sphericalAvg_mono_ae (integrableOn_const (hs := h_ball_lt_top.ne)) ?_ ?_
    · classical
      have h_eq : (fun u => (P.numMaxima u : ℝ)) =
          fun u => ∑ i : Fin n, (wedgeSet (P.unitTangent (i - 1)) (P.unitTangent i)).indicator
            (fun _ => (1 : ℝ)) u := by
        ext u
        dsimp only [ClosedPolygon.numMaxima]
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : P.isLocalMax u i
        · simp [hi, show u ∈ wedgeSet (P.unitTangent (i - 1)) (P.unitTangent i) from hi]
        · simp [hi, show u ∉ wedgeSet (P.unitTangent (i - 1)) (P.unitTangent i) from hi]
      rw [h_eq]
      exact integrableOn_finset_sum' _ _ fun i _ =>
        integrableOn_indicator_one _ (measurableSet_wedgeSet _ _)
    · filter_upwards [numMaxima_ge_one_ae P] with u hu
      exact_mod_cast hu
  rw [crofton_formula] at h_one_le
  simpa using (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp h_one_le

/-- **Fary-Milnor Theorem**: if every generic direction `u` (not orthogonal to any edge of `P`)
has at least `2` strict local maxima on `P`, then the total curvature of `P` is at least `4 * π`. -/
theorem fary_milnor_theorem (P : ClosedPolygon n)
    (h_knotted : ∀ u : Euc3, (∀ i : Fin n, ⟪P.unitTangent i, u⟫ ≠ 0) → 2 ≤ P.numMaxima u) :
    4 * π ≤ P.totalCurvature := by
  have h_ball_lt_top : volume (Metric.ball (0 : Euc3) 1) < ⊤ :=
    ((isCompact_closedBall (0 : Euc3) 1).measure_lt_top (μ := volume)).trans_le'
      (measure_mono Metric.ball_subset_closedBall)
  have h_two_le : (2 : ℝ) ≤ sphericalAvg (fun u => (P.numMaxima u : ℝ)) := by
    have h_const_two : sphericalAvg (fun _ => (2 : ℝ)) = 2 := by
      simp only [sphericalAvg, setIntegral_const, smul_eq_mul]
      rw [Measure.real_def, ← mul_assoc, inv_mul_cancel₀ volume_ball_pos.ne', one_mul]
    rw [← h_const_two]
    refine sphericalAvg_mono_ae (integrableOn_const (hs := h_ball_lt_top.ne)) ?_ ?_
    · classical
      have h_eq : (fun u => (P.numMaxima u : ℝ)) =
          fun u => ∑ i : Fin n, (wedgeSet (P.unitTangent (i - 1)) (P.unitTangent i)).indicator
            (fun _ => (1 : ℝ)) u := by
        ext u
        dsimp only [ClosedPolygon.numMaxima]
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : P.isLocalMax u i
        · simp [hi, show u ∈ wedgeSet (P.unitTangent (i - 1)) (P.unitTangent i) from hi]
        · simp [hi, show u ∉ wedgeSet (P.unitTangent (i - 1)) (P.unitTangent i) from hi]
      rw [h_eq]
      exact integrableOn_finset_sum' _ _ fun i _ =>
        integrableOn_indicator_one _ (measurableSet_wedgeSet _ _)
    · have h_null : volume (⋃ i : Fin n, {u : Euc3 | ⟪P.unitTangent i, u⟫ = 0}) = 0 :=
        measure_iUnion_null fun i =>
          hyperplane_measure_zero (P.unitTangent i) (by
            rw [← norm_ne_zero_iff, P.norm_unitTangent i]; exact one_ne_zero)
      have h_ae : ∀ᵐ u ∂(volume.restrict (Metric.ball (0 : Euc3) 1)),
          u ∉ ⋃ i : Fin n, {u : Euc3 | ⟪P.unitTangent i, u⟫ = 0} := by
        rw [ae_iff]
        simp only [not_not]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans h_null.le) bot_le
      filter_upwards [h_ae] with u hu
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hu
      exact_mod_cast h_knotted u hu
  rw [crofton_formula] at h_two_le
  have h_mul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp h_two_le
  linarith

end

end FaryMilnor
