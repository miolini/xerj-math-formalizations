module

public import Mathlib

/-!
# Busemann's Theorem

For a centrally symmetric compact convex body `K ⊆ ℝ^n` (`n ≥ 2`) containing `0` in its interior,
Busemann's intersection-body theorem states that
`x ↦ ‖x‖ / vol_{n-1}(K ∩ x⊥)` (extended by `0 ↦ 0`) is subadditive and defines a norm on `ℝ^n`.

The proof proceeds by:
1. Expressing `sectionVolume K x` via any orthonormal basis of `x⊥` and showing invariance under
   change of orthonormal basis, scaling, and reflection.
2. Establishing radial integration of `r^{n-1}` over `x⊥` and slicing by `(n-2)`-dimensional
   orthogonal complements `W = (span {x, y})ᗮ`.
3. Proving the Brunn-Minkowski inequality in `ℝ^m` (via Hadwiger-Ohmann for boxes and compact
   approximation) and applying it to the `(n-2)`-dimensional slices `S_i(r) ⊆ W`.
4. Proving Busemann's 1D integral inequality via cumulative volume reparameterization and
   two-term weighted AM-GM, yielding subadditivity on every 2-plane and hence on all of `ℝ^n`.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace Topology Pointwise

public section

namespace BusemannTheorem

/-- A centrally symmetric compact convex body in `ℝ^n` containing `0` in its interior. -/
structure SymmetricConvexBody (n : ℕ) where
  toSet : Set (EuclideanSpace ℝ (Fin n))
  isCompact : IsCompact toSet
  convex : Convex ℝ toSet
  symm : ∀ x ∈ toSet, -x ∈ toSet
  zero_mem_interior : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior toSet

namespace SymmetricConvexBody

variable {n : ℕ} (K : SymmetricConvexBody n)

lemma balanced : Balanced ℝ K.toSet := by
  intro r hr
  rintro _ ⟨x, hx, rfl⟩
  have hr_abs : -1 ≤ r ∧ r ≤ 1 := by simpa using abs_le.mp hr
  rcases le_total 0 r with hr0 | hr0
  · have h1 : (1 - r) • (0 : EuclideanSpace ℝ (Fin n)) + r • x ∈ K.toSet :=
      K.convex (interior_subset K.zero_mem_interior) hx (sub_nonneg.mpr hr_abs.2) hr0 (by ring)
    simpa using h1
  · have hr_neg : 0 ≤ -r := neg_nonneg.mpr hr0
    have hr_le : -r ≤ 1 := by linarith [hr_abs.1]
    have h1 : (1 - (-r)) • (0 : EuclideanSpace ℝ (Fin n)) + (-r) • (-x) ∈ K.toSet :=
      K.convex (interior_subset K.zero_mem_interior) (K.symm x hx) (sub_nonneg.mpr hr_le) hr_neg (by ring)
    simpa [smul_neg, neg_smul] using h1

lemma absorbent : Absorbent ℝ K.toSet :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp K.zero_mem_interior)

lemma bounded : Bornology.IsBounded K.toSet := K.isCompact.isBounded

lemma isClosed : IsClosed K.toSet := K.isCompact.isClosed

lemma mem_nhds_zero : K.toSet ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
  mem_interior_iff_mem_nhds.mp K.zero_mem_interior

lemma gauge_le_one_iff (x : EuclideanSpace ℝ (Fin n)) : gauge K.toSet x ≤ 1 ↔ x ∈ K.toSet := by
  rw [gauge_le_one_iff_mem_closure K.convex K.mem_nhds_zero, K.isClosed.closure_eq]

lemma isVonNBounded : Bornology.IsVonNBounded ℝ K.toSet :=
  NormedSpace.isVonNBounded_of_isBounded ℝ K.bounded

lemma gauge_eq_zero_iff (x : EuclideanSpace ℝ (Fin n)) : gauge K.toSet x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    by_contra hne
    exact ((gauge_pos K.absorbent K.isVonNBounded).mpr hne).ne' hx
  · rintro rfl; exact gauge_zero

lemma gauge_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gauge K.toSet (r • x) = |r| * gauge K.toSet x :=
  _root_.gauge_smul K.balanced r x

lemma gauge_add_le (x y : EuclideanSpace ℝ (Fin n)) :
    gauge K.toSet (x + y) ≤ gauge K.toSet x + gauge K.toSet y :=
  _root_.gauge_add_le K.convex K.absorbent x y

/-- Radial function `ρ_K(u) = (gauge K u)⁻¹` (equal to `sup {r ≥ 0 | r • u ∈ K}` for `u ≠ 0`). -/
noncomputable def radialFn (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (gauge K.toSet u)⁻¹

lemma radialFn_pos {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) : 0 < K.radialFn u :=
  inv_pos.mpr ((gauge_pos K.absorbent K.isVonNBounded).mpr hu)

lemma smul_mem_iff_le_radialFn {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    r • u ∈ K.toSet ↔ r ≤ K.radialFn u := by
  rw [← K.gauge_le_one_iff, K.gauge_smul, abs_of_nonneg hr, radialFn]
  have hg : 0 < gauge K.toSet u := (gauge_pos K.absorbent K.isVonNBounded).mpr hu
  rw [← one_div, le_div_iff₀ hg]

end SymmetricConvexBody

/-! ### Hyperplane section volume -/

private lemma finrank_orthog_span_singleton {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ {x})ᗮ = n - 1 := by
  have h_add := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {x})
  have h_span : Module.finrank ℝ (Submodule.span ℝ {x}) = 1 := finrank_span_singleton hx
  have h_tot : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  omega

/-- Pick a canonical orthonormal basis of `x⊥` of size `n - 1` when `x ≠ 0`. -/
private noncomputable def orthogBasis {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    OrthonormalBasis (Fin (n - 1)) ℝ (Submodule.span ℝ {x})ᗮ :=
  (stdOrthonormalBasis ℝ (Submodule.span ℝ {x})ᗮ).reindex
    (finCongr (finrank_orthog_span_singleton hn hx))

/-- The `(n - 1)`-dimensional volume of `K ∩ x⊥` computed with respect to an orthonormal basis
`b` of `x⊥`. -/
noncomputable def sectionVolumeOfONB {n : ℕ} (K : SymmetricConvexBody n)
    {x : EuclideanSpace ℝ (Fin n)}
    (b : OrthonormalBasis (Fin (n - 1)) ℝ (Submodule.span ℝ {x})ᗮ) : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin (n - 1))))
    {v | (b.repr.symm v : EuclideanSpace ℝ (Fin n)) ∈ K.toSet}).toReal

/-- `sectionVolumeOfONB` is independent of the choice of orthonormal basis of `x⊥`. -/
theorem sectionVolumeOfONB_eq {n : ℕ} (K : SymmetricConvexBody n)
    {x : EuclideanSpace ℝ (Fin n)}
    (b₁ b₂ : OrthonormalBasis (Fin (n - 1)) ℝ (Submodule.span ℝ {x})ᗮ) :
    sectionVolumeOfONB K b₁ = sectionVolumeOfONB K b₂ := by
  unfold sectionVolumeOfONB
  let e : EuclideanSpace ℝ (Fin (n - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    b₁.repr.symm.trans b₂.repr
  have h_pre : e ⁻¹' {v | (b₂.repr.symm v : EuclideanSpace ℝ (Fin n)) ∈ K.toSet} =
      {v | (b₁.repr.symm v : EuclideanSpace ℝ (Fin n)) ∈ K.toSet} := by
    ext v
    simp [e]
  have h_mp : MeasurePreserving e volume volume := e.measurePreserving
  have h_meas : MeasurableSet {v : EuclideanSpace ℝ (Fin (n - 1)) |
      (b₂.repr.symm v : EuclideanSpace ℝ (Fin n)) ∈ K.toSet} := by
    have h_cont : Continuous (fun v : EuclideanSpace ℝ (Fin (n - 1)) =>
        (b₂.repr.symm v : EuclideanSpace ℝ (Fin n))) :=
      continuous_subtypeVal.comp b₂.repr.symm.continuous
    exact K.isClosed.measurableSet.preimage h_cont.measurable
  rw [← h_pre, h_mp.measure_preimage h_meas.nullMeasurableSet]

/-- The `(n - 1)`-dimensional volume of the central hyperplane section `K ∩ x⊥`. -/
noncomputable def sectionVolume {n : ℕ} (K : SymmetricConvexBody n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hx : x = 0 then 0
  else if hn : 1 ≤ n then sectionVolumeOfONB K (orthogBasis hn hx)
  else 0

theorem sectionVolume_eq_of_onb {n : ℕ} (hn : 1 ≤ n) (K : SymmetricConvexBody n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (b : OrthonormalBasis (Fin (n - 1)) ℝ (Submodule.span ℝ {x})ᗮ) :
    sectionVolume K x = sectionVolumeOfONB K b := by
  simp only [sectionVolume, hx, hn, ↓reduceDIte]
  exact sectionVolumeOfONB_eq K _ b

private lemma sectionVolumeOfONB_pos {n : ℕ} (K : SymmetricConvexBody n)
    {x : EuclideanSpace ℝ (Fin n)}
    (b : OrthonormalBasis (Fin (n - 1)) ℝ (Submodule.span ℝ {x})ᗮ) :
    0 < sectionVolumeOfONB K b := by
  unfold sectionVolumeOfONB
  obtain ⟨r, hr0, hr_sub⟩ := Metric.mem_nhds_iff.mp K.mem_nhds_zero
  have h_ball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r ⊆
      {v | (b.repr.symm v : EuclideanSpace ℝ (Fin n)) ∈ K.toSet} := by
    intro v hv
    apply hr_sub
    have hv' : ‖v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have h_norm : ‖(b.repr.symm v : EuclideanSpace ℝ (Fin n))‖ = ‖v‖ := b.repr.symm.norm_map v
    simpa [Metric.mem_ball, dist_zero_right, h_norm] using hv'
  have h_ball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r) :=
    Metric.measure_ball_pos volume 0 hr0
  have h_lt_top : volume {v : EuclideanSpace ℝ (Fin (n - 1)) |
      (b.repr.symm v : EuclideanSpace ℝ (Fin n)) ∈ K.toSet} < ⊤ := by
    obtain ⟨R, hR⟩ := K.bounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have h_sub : {v : EuclideanSpace ℝ (Fin (n - 1)) |
        (b.repr.symm v : EuclideanSpace ℝ (Fin n)) ∈ K.toSet} ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
      intro v hv
      have h1 : ‖(b.repr.symm v : EuclideanSpace ℝ (Fin n))‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hv
      have h_norm : ‖(b.repr.symm v : EuclideanSpace ℝ (Fin n))‖ = ‖v‖ := b.repr.symm.norm_map v
      simpa [Metric.mem_closedBall, dist_zero_right, h_norm] using h1
    exact (measure_mono h_sub).trans_lt (isCompact_closedBall _ _).measure_lt_top
  exact ENNReal.toReal_pos (lt_of_lt_of_le h_ball_pos (measure_mono h_ball_sub)).ne' h_lt_top.ne

theorem sectionVolume_pos {n : ℕ} (hn : 1 ≤ n) (K : SymmetricConvexBody n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < sectionVolume K x := by
  rw [sectionVolume_eq_of_onb hn K hx (orthogBasis hn hx)]
  exact sectionVolumeOfONB_pos K (orthogBasis hn hx)

theorem sectionVolume_smul {n : ℕ} (hn : 1 ≤ n) (K : SymmetricConvexBody n)
    {c : ℝ} (hc : c ≠ 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    sectionVolume K (c • x) = sectionVolume K x := by
  have hcx : c • x ≠ 0 := smul_ne_zero hc hx
  have h_eq_sub : (Submodule.span ℝ {c • x})ᗮ = (Submodule.span ℝ {x})ᗮ := by
    rw [Submodule.span_singleton_smul_eq hc.isUnit]
  let b := (orthogBasis hn hx).map (LinearIsometryEquiv.ofEq _ _ h_eq_sub.symm)
  rw [sectionVolume_eq_of_onb hn K hcx b, sectionVolume_eq_of_onb hn K hx (orthogBasis hn hx)]
  unfold sectionVolumeOfONB
  congr 2

/-- Busemann's intersection-body norm candidate `x ↦ ‖x‖ / vol_{n-1}(K ∩ x⊥)`. -/
noncomputable def busemannNorm {n : ℕ} (K : SymmetricConvexBody n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0 else ‖x‖ / sectionVolume K x

lemma busemannNorm_zero {n : ℕ} (K : SymmetricConvexBody n) : busemannNorm K 0 = 0 := by
  simp [busemannNorm]

lemma busemannNorm_nonneg {n : ℕ} (hn : 1 ≤ n) (K : SymmetricConvexBody n)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ busemannNorm K x := by
  by_cases hx : x = 0
  · subst hx; simp [busemannNorm]
  · simp only [busemannNorm, hx, ↓reduceIte]
    exact div_nonneg (norm_nonneg x) (sectionVolume_pos hn K hx).le

lemma busemannNorm_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (K : SymmetricConvexBody n)
    (x : EuclideanSpace ℝ (Fin n)) : busemannNorm K x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    simp only [busemannNorm, hx, ↓reduceIte] at h
    have h1 : 0 < ‖x‖ / sectionVolume K x :=
      div_pos (norm_pos_iff.mpr hx) (sectionVolume_pos hn K hx)
    linarith
  · rintro rfl; exact busemannNorm_zero K

lemma busemannNorm_smul {n : ℕ} (hn : 1 ≤ n) (K : SymmetricConvexBody n)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    busemannNorm K (c • x) = |c| * busemannNorm K x := by
  by_cases hc : c = 0
  · subst hc; simp [busemannNorm]
  by_cases hx : x = 0
  · subst hx; simp [busemannNorm]
  have hcx : c • x ≠ 0 := smul_ne_zero hc hx
  simp only [busemannNorm, hcx, hx, ↓reduceIte]
  rw [norm_smul, Real.norm_eq_abs, sectionVolume_smul hn K hc hx, mul_div_assoc]

/-! ### Brunn-Minkowski inequality in `ℝ^m` -/

section BrunnMinkowski

/-- Weighted AM-GM corollary for products of sums: `(∏ (u i + v i))^(1/m) ≥ (∏ u i)^(1/m) + (∏ v i)^(1/m)`
for `u, v ≥ 0` on `Fin m` (`m ≥ 1`). -/
private lemma prod_add_rpow_ge {m : ℕ} (hm : 1 ≤ m) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    (∏ i, u i) ^ (1 / (m : ℝ)) + (∏ i, v i) ^ (1 / (m : ℝ)) ≤
      (∏ i, (u i + v i)) ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases h_zero : (∏ i, (u i + v i)) = 0
  · rw [Finset.prod_eq_zero_iff] at h_zero
    obtain ⟨i₀, _, hi₀⟩ := h_zero
    have hu0 : u i₀ = 0 := by linarith [hu i₀, hv i₀]
    have hv0 : v i₀ = 0 := by linarith [hu i₀, hv i₀]
    have hpu : (∏ i, u i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hu0
    have hpv : (∏ i, v i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hv0
    rw [hpu, hpv, Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀]
    simp [Real.zero_rpow (inv_ne_zero hm_pos.ne')]
  have huv_pos : ∀ i, 0 < u i + v i := by
    intro i
    have hne : u i + v i ≠ 0 := fun h => h_zero (Finset.prod_eq_zero (Finset.mem_univ i) h)
    exact lt_of_le_of_ne (add_nonneg (hu i) (hv i)) hne.symm
  let w : Fin m → ℝ := fun _ => 1 / (m : ℝ)
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w i := fun _ _ => by positivity
  have hw_sum : ∑ i : Fin m, w i = 1 := by
    simp [w]
    exact mul_inv_cancel₀ hm_pos.ne'
  have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ w
    (fun i => u i / (u i + v i)) hw_nonneg hw_sum (fun i _ => div_nonneg (hu i) (huv_pos i).le)
  have h2 := Real.geom_mean_le_arith_mean_weighted Finset.univ w
    (fun i => v i / (u i + v i)) hw_nonneg hw_sum (fun i _ => div_nonneg (hv i) (huv_pos i).le)
  have h_sum_rhs : (∑ i : Fin m, w i * (u i / (u i + v i))) +
      (∑ i : Fin m, w i * (v i / (u i + v i))) = 1 := by
    rw [← Finset.sum_add_distrib]
    trans ∑ i : Fin m, w i * 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hne := (huv_pos i).ne'
      field_simp
    · simpa using hw_sum
  have h_prod_nonneg : 0 < ∏ i : Fin m, (u i + v i) := Finset.prod_pos fun i _ => huv_pos i
  have h_denom_pos : 0 < (∏ i : Fin m, (u i + v i)) ^ (1 / (m : ℝ)) :=
    Real.rpow_pos_of_pos h_prod_nonneg _
  have h_prod_rpow : ∀ (f : Fin m → ℝ), (∀ i, 0 ≤ f i) →
      ∏ i : Fin m, f i ^ (1 / (m : ℝ)) = (∏ i : Fin m, f i) ^ (1 / (m : ℝ)) := by
    intro f hf
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
        Real.mul_rpow (hf a) (Finset.prod_nonneg fun i _ => hf i)]
  have h_lhs1 : (∏ i : Fin m, (u i / (u i + v i)) ^ w i) =
      (∏ i, u i) ^ (1 / (m : ℝ)) / (∏ i, (u i + v i)) ^ (1 / (m : ℝ)) := by
    simp_rw [w, Real.div_rpow (hu _) (huv_pos _).le, Finset.prod_div_distrib,
      h_prod_rpow u hu, h_prod_rpow (fun i => u i + v i) (fun i => (huv_pos i).le)]
  have h_lhs2 : (∏ i : Fin m, (v i / (u i + v i)) ^ w i) =
      (∏ i, v i) ^ (1 / (m : ℝ)) / (∏ i, (u i + v i)) ^ (1 / (m : ℝ)) := by
    simp_rw [w, Real.div_rpow (hv _) (huv_pos _).le, Finset.prod_div_distrib,
      h_prod_rpow v hv, h_prod_rpow (fun i => u i + v i) (fun i => (huv_pos i).le)]
  rw [h_lhs1] at h1
  rw [h_lhs2] at h2
  have h12 := add_le_add h1 h2
  rw [h_sum_rhs, ← add_div, div_le_one h_denom_pos] at h12
  exact h12

/-- A closed axis-aligned box in `Fin m → ℝ`. -/
private structure Box (m : ℕ) where
  lo : Fin m → ℝ
  hi : Fin m → ℝ
  le : ∀ i, lo i ≤ hi i

private def Box.toSet {m : ℕ} (B : Box m) : Set (Fin m → ℝ) :=
  Set.Icc B.lo B.hi

private lemma Box.measurableSet {m : ℕ} (B : Box m) : MeasurableSet B.toSet :=
  measurableSet_Icc

private lemma Box.volume_toReal {m : ℕ} (B : Box m) :
    (volume B.toSet).toReal = ∏ i, (B.hi i - B.lo i) :=
  Real.volume_Icc_pi_toReal B.le

private lemma Box.add_toSet {m : ℕ} (A B : Box m) :
    A.toSet + B.toSet = (⟨A.lo + B.lo, A.hi + B.hi, fun i => add_le_add (A.le i) (B.le i)⟩ : Box m).toSet := by
  ext x
  simp only [Set.mem_add, Box.toSet, Set.mem_Icc]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨fun i => add_le_add (ha.1 i) (hb.1 i), fun i => add_le_add (ha.2 i) (hb.2 i)⟩
  · rintro ⟨hlo, hhi⟩
    have hlo' : ∀ i, A.lo i + B.lo i ≤ x i := fun i => hlo i
    have hhi' : ∀ i, x i ≤ A.hi i + B.hi i := fun i => hhi i
    -- Coordinatewise interpolation between `A.lo i + B.lo i` and `A.hi i + B.hi i`.
    let t : Fin m → ℝ := fun i =>
      if A.hi i - A.lo i + (B.hi i - B.lo i) = 0 then 0
      else (x i - A.lo i - B.lo i) / (A.hi i - A.lo i + (B.hi i - B.lo i))
    have ht0 : ∀ i, 0 ≤ t i := fun i => by
      dsimp [t]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (by linarith [hlo' i]) (add_nonneg (sub_nonneg.mpr (A.le i)) (sub_nonneg.mpr (B.le i)))
    have ht1 : ∀ i, t i ≤ 1 := fun i => by
      dsimp [t]; split_ifs with h
      · exact zero_le_one
      · rw [div_le_one (lt_of_le_of_ne (add_nonneg (sub_nonneg.mpr (A.le i)) (sub_nonneg.mpr (B.le i))) (Ne.symm h))]
        linarith [hhi' i]
    refine ⟨fun i => A.lo i + t i * (A.hi i - A.lo i), ⟨fun i => ?_, fun i => ?_⟩,
      fun i => B.lo i + t i * (B.hi i - B.lo i), ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · exact le_add_of_nonneg_right (mul_nonneg (ht0 i) (sub_nonneg.mpr (A.le i)))
    · nlinarith [ht1 i, A.le i]
    · exact le_add_of_nonneg_right (mul_nonneg (ht0 i) (sub_nonneg.mpr (B.le i)))
    · nlinarith [ht1 i, B.le i]
    · ext i
      dsimp [t]
      split_ifs with h
      · have hA : A.hi i = A.lo i := by linarith [A.le i, B.le i]
        have hB : B.hi i = B.lo i := by linarith [A.le i, B.le i]
        linarith [hlo' i, hhi' i]
      · field_simp; ring

/-- Base case of Brunn-Minkowski for two boxes. -/
private lemma brunn_minkowski_box_box {m : ℕ} (hm : 1 ≤ m) (A B : Box m) :
    (volume A.toSet).toReal ^ (1 / (m : ℝ)) + (volume B.toSet).toReal ^ (1 / (m : ℝ)) ≤
      (volume (A.toSet + B.toSet)).toReal ^ (1 / (m : ℝ)) := by
  rw [A.volume_toReal, B.volume_toReal, Box.add_toSet, Box.volume_toReal]
  simpa [Pi.add_apply, add_sub_add_comm] using
    prod_add_rpow_ge hm (fun i => A.hi i - A.lo i) (fun i => B.hi i - B.lo i)
      (fun i => sub_nonneg.mpr (A.le i)) (fun i => sub_nonneg.mpr (B.le i))

private def Box.Disjoint {m : ℕ} (A B : Box m) : Prop :=
  ∃ i : Fin m, A.hi i ≤ B.lo i ∨ B.hi i ≤ A.lo i

private lemma Box.Disjoint.symm {m : ℕ} {A B : Box m} (h : A.Disjoint B) : B.Disjoint A := by
  obtain ⟨i, hi | hi⟩ := h
  · exact ⟨i, Or.inr hi⟩
  · exact ⟨i, Or.inl hi⟩

private lemma measure_coord_eq_zero {m : ℕ} (k : Fin m) (c : ℝ) :
    volume {x : Fin m → ℝ | x k = c} = 0 := by
  rcases m with _ | m'
  · exact Fin.elim0 k
  · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) k
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) k
    have h_pre : e ⁻¹' ({c} ×ˢ Set.univ) = {x : Fin (m' + 1) → ℝ | x k = c} := by
      ext x; simp [e]
    rw [← h_pre, he.measure_preimage ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma Box.Disjoint.measure_inter {m : ℕ} {A B : Box m} (h : A.Disjoint B) :
    volume (A.toSet ∩ B.toSet) = 0 := by
  obtain ⟨i, hi | hi⟩ := h
  · have h_sub : A.toSet ∩ B.toSet ⊆ {x : Fin m → ℝ | x i = A.hi i} := by
      rintro x ⟨hxA, hxB⟩
      have h1 : x i ≤ A.hi i := hxA.2 i
      have h2 : B.lo i ≤ x i := hxB.1 i
      exact le_antisymm h1 (le_trans hi h2)
    exact measure_mono_null h_sub (measure_coord_eq_zero i (A.hi i))
  · have h_sub : A.toSet ∩ B.toSet ⊆ {x : Fin m → ℝ | x i = B.hi i} := by
      rintro x ⟨hxA, hxB⟩
      have h1 : x i ≤ B.hi i := hxB.2 i
      have h2 : A.lo i ≤ x i := hxA.1 i
      exact le_antisymm h1 (le_trans hi h2)
    exact measure_mono_null h_sub (measure_coord_eq_zero i (B.hi i))

private def Box.unionSet {m : ℕ} (L : List (Box m)) : Set (Fin m → ℝ) :=
  ⋃ B ∈ L, B.toSet

private lemma Box.unionSet_measurableSet {m : ℕ} (L : List (Box m)) :
    MeasurableSet (Box.unionSet L) := by
  refine MeasurableSet.biUnion L.finite_toSet.countable fun B _ => B.measurableSet

private lemma Box.unionSet_isCompact {m : ℕ} (L : List (Box m)) :
    IsCompact (Box.unionSet L) := by
  unfold Box.unionSet
  induction L with
  | nil => simp
  | cons B L ih =>
    have h_eq : (⋃ B' ∈ B :: L, B'.toSet) = B.toSet ∪ ⋃ B' ∈ L, B'.toSet := by
      ext x; simp
    rw [h_eq]
    exact isCompact_Icc.union ih

private lemma Box.unionSet_volume_lt_top {m : ℕ} (L : List (Box m)) :
    volume (Box.unionSet L) < ⊤ :=
  (Box.unionSet_isCompact L).measure_lt_top

private lemma Box.unionSet_volume_eq_sum {m : ℕ} (L : List (Box m))
    (hL : L.Pairwise Box.Disjoint) :
    (volume (Box.unionSet L)).toReal = (L.map (fun B => (volume B.toSet).toReal)).sum := by
  induction L with
  | nil => simp [Box.unionSet]
  | cons B L ih =>
    rw [List.pairwise_cons] at hL
    have h_inter : volume (B.toSet ∩ Box.unionSet L) = 0 := by
      rw [Box.unionSet, Set.inter_iUnion₂]
      refine (measure_biUnion_null_iff L.finite_toSet.countable).mpr fun B' hB' => ?_
      exact (hL.1 B' hB').measure_inter
    have h_ae : AEDisjoint volume B.toSet (Box.unionSet L) := h_inter
    have h_eq : Box.unionSet (B :: L) = B.toSet ∪ Box.unionSet L := by
      ext x; simp [Box.unionSet]
    rw [h_eq]
    simp only [← Measure.real_def]
    rw [measureReal_union₀ (Box.unionSet_measurableSet L).nullMeasurableSet h_ae
      isCompact_Icc.measure_lt_top.ne (Box.unionSet_volume_lt_top L).ne]
    simp only [List.map_cons, List.sum_cons, Measure.real_def]
    rw [ih hL.2]

private def Box.clipLo {m : ℕ} (B : Box m) (k : Fin m) (c : ℝ)
    (hc : max (B.lo k) c ≤ B.hi k) : Box m where
  lo := Function.update B.lo k (max (B.lo k) c)
  hi := B.hi
  le i := by
    by_cases hi : i = k
    · subst hi; simp [hc]
    · simp [hi, B.le i]

private def Box.clipHi {m : ℕ} (B : Box m) (k : Fin m) (c : ℝ)
    (hc : B.lo k ≤ min (B.hi k) c) : Box m where
  lo := B.lo
  hi := Function.update B.hi k (min (B.hi k) c)
  le i := by
    by_cases hi : i = k
    · subst hi; simp [hc]
    · simp [hi, B.le i]

private lemma Box.clipHi_toSet {m : ℕ} (B : Box m) (k : Fin m) (c : ℝ)
    (hc : B.lo k ≤ min (B.hi k) c) :
    (B.clipHi k c hc).toSet = B.toSet ∩ {x | x k ≤ c} := by
  ext x
  simp only [Box.toSet, Box.clipHi, Set.mem_Icc, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hk : x k ≤ B.hi k ∧ x k ≤ c := by simpa [Box.clipHi] using h2 k
    refine ⟨⟨h1, fun i => ?_⟩, hk.2⟩
    by_cases hi : i = k
    · subst hi; exact hk.1
    · simpa [Box.clipHi, hi] using h2 i
  · rintro ⟨⟨h1, h2⟩, hxc⟩
    refine ⟨h1, fun i => ?_⟩
    by_cases hi : i = k
    · have h2k := h2 k; subst hi; simp [h2k, hxc]
    · simpa [hi] using h2 i

private lemma Box.clipLo_toSet {m : ℕ} (B : Box m) (k : Fin m) (c : ℝ)
    (hc : max (B.lo k) c ≤ B.hi k) :
    (B.clipLo k c hc).toSet = B.toSet ∩ {x | c ≤ x k} := by
  ext x
  simp only [Box.toSet, Box.clipLo, Set.mem_Icc, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hk : B.lo k ≤ x k ∧ c ≤ x k := by simpa [Box.clipLo] using h1 k
    refine ⟨⟨fun i => ?_, h2⟩, hk.2⟩
    by_cases hi : i = k
    · subst hi; exact hk.1
    · simpa [Box.clipLo, hi] using h1 i
  · rintro ⟨⟨h1, h2⟩, hxc⟩
    refine ⟨fun i => ?_, h2⟩
    by_cases hi : i = k
    · have h1k := h1 k; subst hi; simp [h1k, hxc]
    · simpa [hi] using h1 i

private noncomputable def Box.splitHiList {m : ℕ} (L : List (Box m)) (k : Fin m) (c : ℝ) : List (Box m) :=
  L.filterMap fun B => if h : B.lo k < min (B.hi k) c then some (B.clipHi k c h.le) else none

private noncomputable def Box.splitLoList {m : ℕ} (L : List (Box m)) (k : Fin m) (c : ℝ) : List (Box m) :=
  L.filterMap fun B => if h : max (B.lo k) c < B.hi k then some (B.clipLo k c h.le) else none

private lemma Box.splitHiList_pairwise {m : ℕ} (L : List (Box m)) (k : Fin m) (c : ℝ)
    (hL : L.Pairwise Box.Disjoint) :
    (Box.splitHiList L k c).Pairwise Box.Disjoint := by
  unfold Box.splitHiList
  induction L with
  | nil => simp
  | cons B L ih =>
    rw [List.pairwise_cons] at hL
    rw [List.filterMap_cons]
    split_ifs with h
    · rw [List.pairwise_cons]
      refine ⟨fun B' hB' => ?_, ih hL.2⟩
      rw [List.mem_filterMap] at hB'
      obtain ⟨B₀, hB₀, h_eq⟩ := hB'
      split_ifs at h_eq with h0
      simp only [Option.some.injEq] at h_eq
      subst h_eq
      obtain ⟨i, hi | hi⟩ := hL.1 B₀ hB₀
      · refine ⟨i, Or.inl ?_⟩
        by_cases hik : i = k
        · subst hik; simp only [Box.clipHi, Function.update_self]; exact le_trans (min_le_left _ _) hi
        · simpa [Box.clipHi, hik] using hi
      · refine ⟨i, Or.inr ?_⟩
        by_cases hik : i = k
        · subst hik; simp only [Box.clipHi, Function.update_self]; exact le_trans (min_le_left _ _) hi
        · simpa [Box.clipHi, hik] using hi
    · exact ih hL.2

private lemma Box.splitLoList_pairwise {m : ℕ} (L : List (Box m)) (k : Fin m) (c : ℝ)
    (hL : L.Pairwise Box.Disjoint) :
    (Box.splitLoList L k c).Pairwise Box.Disjoint := by
  unfold Box.splitLoList
  induction L with
  | nil => simp
  | cons B L ih =>
    rw [List.pairwise_cons] at hL
    rw [List.filterMap_cons]
    split_ifs with h
    · rw [List.pairwise_cons]
      refine ⟨fun B' hB' => ?_, ih hL.2⟩
      rw [List.mem_filterMap] at hB'
      obtain ⟨B₀, hB₀, h_eq⟩ := hB'
      split_ifs at h_eq with h0
      simp only [Option.some.injEq] at h_eq
      subst h_eq
      obtain ⟨i, hi | hi⟩ := hL.1 B₀ hB₀
      · refine ⟨i, Or.inl ?_⟩
        by_cases hik : i = k
        · subst hik; simp only [Box.clipLo, Function.update_self]; exact le_trans hi (le_max_left _ _)
        · simpa [Box.clipLo, hik] using hi
      · refine ⟨i, Or.inr ?_⟩
        by_cases hik : i = k
        · subst hik; simp only [Box.clipLo, Function.update_self]; exact le_trans hi (le_max_left _ _)
        · simpa [Box.clipLo, hik] using hi
    · exact ih hL.2

private lemma Box.splitHiList_length_le {m : ℕ} (L : List (Box m)) (k : Fin m) (c : ℝ) :
    (Box.splitHiList L k c).length ≤ L.length := by
  unfold Box.splitHiList
  induction L with
  | nil => simp
  | cons B L ih =>
    rw [List.filterMap_cons]
    split_ifs
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

private lemma Box.splitLoList_length_le {m : ℕ} (L : List (Box m)) (k : Fin m) (c : ℝ) :
    (Box.splitLoList L k c).length ≤ L.length := by
  unfold Box.splitLoList
  induction L with
  | nil => simp
  | cons B L ih =>
    rw [List.filterMap_cons]
    split_ifs
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

private lemma Box.splitHiList_nondeg {m : ℕ} (L : List (Box m)) (k : Fin m) (c : ℝ)
    (hL : ∀ B ∈ L, ∀ i, B.lo i < B.hi i) :
    ∀ B ∈ Box.splitHiList L k c, ∀ i, B.lo i < B.hi i := by
  intro B hB i
  rw [Box.splitHiList, List.mem_filterMap] at hB
  obtain ⟨B₀, hB₀, h_eq⟩ := hB
  split_ifs at h_eq with h0
  simp only [Option.some.injEq] at h_eq
  subst h_eq
  by_cases hik : i = k
  · subst hik; simp [Box.clipHi, h0]
  · simpa [Box.clipHi, hik] using hL B₀ hB₀ i

private lemma Box.splitLoList_nondeg {m : ℕ} (L : List (Box m)) (k : Fin m) (c : ℝ)
    (hL : ∀ B ∈ L, ∀ i, B.lo i < B.hi i) :
    ∀ B ∈ Box.splitLoList L k c, ∀ i, B.lo i < B.hi i := by
  intro B hB i
  rw [Box.splitLoList, List.mem_filterMap] at hB
  obtain ⟨B₀, hB₀, h_eq⟩ := hB
  split_ifs at h_eq with h0
  simp only [Option.some.injEq] at h_eq
  subst h_eq
  by_cases hik : i = k
  · subst hik; simp [Box.clipLo, h0]
  · simpa [Box.clipLo, hik] using hL B₀ hB₀ i

private lemma Box.splitHiList_subset {m : ℕ} (L : List (Box m)) (k : Fin m) (c : ℝ) :
    Box.unionSet (Box.splitHiList L k c) ⊆ Box.unionSet L ∩ {x | x k ≤ c} := by
  intro x hx
  simp only [Box.unionSet, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨B, hB, hxB⟩ := hx
  rw [Box.splitHiList, List.mem_filterMap] at hB
  obtain ⟨B₀, hB₀, h_eq⟩ := hB
  split_ifs at h_eq with h0
  simp only [Option.some.injEq] at h_eq
  subst h_eq
  rw [Box.clipHi_toSet] at hxB
  exact ⟨Set.mem_iUnion₂.mpr ⟨B₀, hB₀, hxB.1⟩, hxB.2⟩

private lemma Box.splitLoList_subset {m : ℕ} (L : List (Box m)) (k : Fin m) (c : ℝ) :
    Box.unionSet (Box.splitLoList L k c) ⊆ Box.unionSet L ∩ {x | c ≤ x k} := by
  intro x hx
  simp only [Box.unionSet, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨B, hB, hxB⟩ := hx
  rw [Box.splitLoList, List.mem_filterMap] at hB
  obtain ⟨B₀, hB₀, h_eq⟩ := hB
  split_ifs at h_eq with h0
  simp only [Option.some.injEq] at h_eq
  subst h_eq
  rw [Box.clipLo_toSet] at hxB
  exact ⟨Set.mem_iUnion₂.mpr ⟨B₀, hB₀, hxB.1⟩, hxB.2⟩

private lemma Box.splitHiList_volume {m : ℕ} (L : List (Box m)) (k : Fin m) (c : ℝ)
    (hL_nd : ∀ B ∈ L, ∀ i, B.lo i < B.hi i) :
    (volume (Box.unionSet (Box.splitHiList L k c))).toReal =
      (volume (Box.unionSet L ∩ {x | x k ≤ c})).toReal := by
  apply le_antisymm
  · exact ENNReal.toReal_mono
      ((Box.unionSet_volume_lt_top L).trans_le' (measure_mono Set.inter_subset_left)).ne
      (measure_mono (Box.splitHiList_subset L k c))
  · have h_sub : Box.unionSet L ∩ {x | x k ≤ c} ⊆
        Box.unionSet (Box.splitHiList L k c) ∪ {x | x k = c} := by
      rintro x ⟨hx, hxc⟩
      by_cases h_eq : x k = c
      · exact Or.inr h_eq
      · left
        have h_lt : x k < c := lt_of_le_of_ne hxc h_eq
        simp only [Box.unionSet, Set.mem_iUnion, exists_prop] at hx
        obtain ⟨B₀, hB₀, hxB₀⟩ := hx
        have h_lo_lt : B₀.lo k < min (B₀.hi k) c :=
          lt_min (hL_nd B₀ hB₀ k) (lt_of_le_of_lt (hxB₀.1 k) h_lt)
        refine Set.mem_iUnion₂.mpr ⟨B₀.clipHi k c h_lo_lt.le, ?_, ?_⟩
        · rw [Box.splitHiList, List.mem_filterMap]
          exact ⟨B₀, hB₀, by simp [h_lo_lt]⟩
        · rw [Box.clipHi_toSet]
          exact ⟨hxB₀, hxc⟩
    have h_le : volume (Box.unionSet L ∩ {x | x k ≤ c}) ≤
        volume (Box.unionSet (Box.splitHiList L k c)) := by
      calc volume (Box.unionSet L ∩ {x | x k ≤ c})
          ≤ volume (Box.unionSet (Box.splitHiList L k c) ∪ {x | x k = c}) := measure_mono h_sub
        _ ≤ volume (Box.unionSet (Box.splitHiList L k c)) + volume {x : Fin m → ℝ | x k = c} :=
          measure_union_le _ _
        _ = volume (Box.unionSet (Box.splitHiList L k c)) := by
          rw [measure_coord_eq_zero k c, add_zero]
    exact ENNReal.toReal_mono (Box.unionSet_volume_lt_top _).ne h_le

private lemma Box.splitLoList_volume {m : ℕ} (L : List (Box m)) (k : Fin m) (c : ℝ)
    (hL_nd : ∀ B ∈ L, ∀ i, B.lo i < B.hi i) :
    (volume (Box.unionSet (Box.splitLoList L k c))).toReal =
      (volume (Box.unionSet L ∩ {x | c ≤ x k})).toReal := by
  apply le_antisymm
  · exact ENNReal.toReal_mono
      ((Box.unionSet_volume_lt_top L).trans_le' (measure_mono Set.inter_subset_left)).ne
      (measure_mono (Box.splitLoList_subset L k c))
  · have h_sub : Box.unionSet L ∩ {x | c ≤ x k} ⊆
        Box.unionSet (Box.splitLoList L k c) ∪ {x | x k = c} := by
      rintro x ⟨hx, hxc⟩
      by_cases h_eq : x k = c
      · exact Or.inr h_eq
      · left
        have h_gt : c < x k := lt_of_le_of_ne hxc (Ne.symm h_eq)
        simp only [Box.unionSet, Set.mem_iUnion, exists_prop] at hx
        obtain ⟨B₀, hB₀, hxB₀⟩ := hx
        have h_lt_hi : max (B₀.lo k) c < B₀.hi k :=
          max_lt (hL_nd B₀ hB₀ k) (lt_of_lt_of_le h_gt (hxB₀.2 k))
        refine Set.mem_iUnion₂.mpr ⟨B₀.clipLo k c h_lt_hi.le, ?_, ?_⟩
        · rw [Box.splitLoList, List.mem_filterMap]
          exact ⟨B₀, hB₀, by simp [h_lt_hi]⟩
        · rw [Box.clipLo_toSet]
          exact ⟨hxB₀, hxc⟩
    have h_le : volume (Box.unionSet L ∩ {x | c ≤ x k}) ≤
        volume (Box.unionSet (Box.splitLoList L k c)) := by
      calc volume (Box.unionSet L ∩ {x | c ≤ x k})
          ≤ volume (Box.unionSet (Box.splitLoList L k c) ∪ {x | x k = c}) := measure_mono h_sub
        _ ≤ volume (Box.unionSet (Box.splitLoList L k c)) + volume {x : Fin m → ℝ | x k = c} :=
          measure_union_le _ _
        _ = volume (Box.unionSet (Box.splitLoList L k c)) := by
          rw [measure_coord_eq_zero k c, add_zero]
    exact ENNReal.toReal_mono (Box.unionSet_volume_lt_top _).ne h_le

private lemma Box.unionSet_volume_pos {m : ℕ} (L : List (Box m))
    (hL_ne : L ≠ []) (hL_pw : L.Pairwise Box.Disjoint)
    (hL_nd : ∀ B ∈ L, ∀ i, B.lo i < B.hi i) :
    0 < (volume (Box.unionSet L)).toReal := by
  rw [Box.unionSet_volume_eq_sum L hL_pw]
  obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil L hL_ne
  refine lt_of_lt_of_le ?_ (List.single_le_sum (fun x hx => by
    rw [List.mem_map] at hx; obtain ⟨B', _, rfl⟩ := hx; exact ENNReal.toReal_nonneg)
    _ (List.mem_map.mpr ⟨B, hB, rfl⟩))
  rw [Box.volume_toReal]
  exact Finset.prod_pos fun i _ => sub_pos.mpr (hL_nd B hB i)

private lemma Box.slice_volume_continuous {m : ℕ} (L : List (Box m)) (k : Fin m)
    (hL_pw : L.Pairwise Box.Disjoint) (hL_nd : ∀ B ∈ L, ∀ i, B.lo i < B.hi i) :
    Continuous (fun c : ℝ => (volume (Box.unionSet L ∩ {x | x k ≤ c})).toReal) := by
  have h_eq : (fun c : ℝ => (volume (Box.unionSet L ∩ {x | x k ≤ c})).toReal) =
      fun c : ℝ => (L.map (fun B => (volume (B.toSet ∩ {x | x k ≤ c})).toReal)).sum := by
    ext c
    rw [← Box.splitHiList_volume L k c hL_nd,
      Box.unionSet_volume_eq_sum _ (Box.splitHiList_pairwise L k c hL_pw)]
    -- Wait: each element of `splitHiList` corresponds to `B ∩ {x k ≤ c}`.
    induction L with
    | nil => simp [Box.splitHiList]
    | cons B L ih =>
      rw [List.pairwise_cons] at hL_pw
      have h_nd_tail : ∀ B' ∈ L, ∀ i, B'.lo i < B'.hi i := fun B' hB' => hL_nd B' (List.mem_cons_of_mem B hB')
      rw [Box.splitHiList, List.filterMap_cons]
      split_ifs with h
      · simp only [List.map_cons, List.sum_cons]
        rw [Box.clipHi_toSet]
        congr 1
        exact ih hL_pw.2 h_nd_tail
      · simp only [List.map_cons, List.sum_cons]
        have h_vol0 : (volume (B.toSet ∩ {x | x k ≤ c})).toReal = 0 := by
          have h_sub : B.toSet ∩ {x | x k ≤ c} ⊆ {x | x k = B.lo k} := by
            rintro x ⟨hxB, hxc⟩
            have h_le : min (B.hi k) c ≤ B.lo k := not_lt.mp h
            have h1 : B.lo k ≤ x k := hxB.1 k
            have h2 : x k ≤ min (B.hi k) c := le_min (hxB.2 k) hxc
            exact le_antisymm (le_trans h2 h_le) h1
          rw [measure_mono_null h_sub (measure_coord_eq_zero k (B.lo k)), ENNReal.toReal_zero]
        rw [h_vol0, zero_add]
        exact ih hL_pw.2 h_nd_tail
  rw [h_eq]
  refine continuous_list_sum _ fun B hB => ?_
  -- Each `c ↦ (volume (B.toSet ∩ {x | x k ≤ c})).toReal` is continuous!
  have hB_eq : (fun c : ℝ => (volume (B.toSet ∩ {x | x k ≤ c})).toReal) =
      fun c : ℝ => if B.lo k ≤ c then
        ∏ i : Fin m, ((if i = k then min (B.hi k) c else B.hi i) - B.lo i) else 0 := by
    ext c
    split_ifs with hc
    · have h_inter : B.toSet ∩ {x | x k ≤ c} =
          (⟨B.lo, Function.update B.hi k (min (B.hi k) c), fun i => by
            by_cases hi : i = k
            · have hBk := B.le k; subst hi; simp [hc, hBk]
            · simp [hi, B.le i]⟩ : Box m).toSet := by
        simpa [Box.clipHi] using (Box.clipHi_toSet B k c (le_min (B.le k) hc)).symm
      rw [h_inter, Box.volume_toReal]
      congr 1; ext i
      by_cases hi : i = k <;> simp [hi]
    · have h_empty : B.toSet ∩ {x | x k ≤ c} = ∅ := by
        ext x; simp only [Box.toSet, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hxc; exact hc (le_trans (hx.1 k) hxc)
      rw [h_empty, measure_empty, ENNReal.toReal_zero]
  rw [hB_eq]
  -- Continuous piecewise at `B.lo k`:
  have h_eq2 : (fun c : ℝ => if B.lo k ≤ c then
      ∏ i : Fin m, ((if i = k then min (B.hi k) c else B.hi i) - B.lo i) else 0) =
      fun c : ℝ => (max 0 (min (B.hi k) c - B.lo k)) *
        ∏ i ∈ Finset.univ.erase k, (B.hi i - B.lo i) := by
    ext c
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (if i = k then min (B.hi k) c else B.hi i) - B.lo i)
      (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have h_prod : ∏ i ∈ Finset.univ.erase k, ((if i = k then min (B.hi k) c else B.hi i) - B.lo i) =
        ∏ i ∈ Finset.univ.erase k, (B.hi i - B.lo i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      rw [ite_eq_right hik]
    rw [h_prod]
    split_ifs with hc
    · rw [max_eq_right (sub_nonneg.mpr (le_min (B.le k) hc))]
    · have h_neg : min (B.hi k) c - B.lo k ≤ 0 := by linarith [min_le_right (B.hi k) c, not_le.mp hc]
      rw [max_eq_left h_neg, zero_mul]
  rw [h_eq2]
  exact ((continuous_const.max ((continuous_const.min continuous_id).sub continuous_const)).mul
    continuous_const)

private lemma brunn_minkowski_split_step {m : ℕ} (hm : 1 ≤ m)
    (L₁ L₂ : List (Box m))
    (h1_len : 2 ≤ L₁.length) (h2_ne : L₂ ≠ [])
    (h1_pw : L₁.Pairwise Box.Disjoint) (h2_pw : L₂.Pairwise Box.Disjoint)
    (h1_nd : ∀ B ∈ L₁, ∀ i, B.lo i < B.hi i) (h2_nd : ∀ B ∈ L₂, ∀ i, B.lo i < B.hi i)
    (ih : ∀ (L₁' L₂' : List (Box m)),
      L₁'.length + L₂'.length < L₁.length + L₂.length →
      L₁' ≠ [] → L₂' ≠ [] →
      L₁'.Pairwise Box.Disjoint → L₂'.Pairwise Box.Disjoint →
      (∀ B ∈ L₁', ∀ i, B.lo i < B.hi i) → (∀ B ∈ L₂', ∀ i, B.lo i < B.hi i) →
      (volume (Box.unionSet L₁')).toReal ^ (1 / (m : ℝ)) +
          (volume (Box.unionSet L₂')).toReal ^ (1 / (m : ℝ)) ≤
        (volume (Box.unionSet L₁' + Box.unionSet L₂')).toReal ^ (1 / (m : ℝ))) :
    (volume (Box.unionSet L₁)).toReal ^ (1 / (m : ℝ)) +
        (volume (Box.unionSet L₂)).toReal ^ (1 / (m : ℝ)) ≤
      (volume (Box.unionSet L₁ + Box.unionSet L₂)).toReal ^ (1 / (m : ℝ)) := by
  rcases L₁ with _ | ⟨B₁, _ | ⟨B₂, L₁_tail⟩⟩
  · simp at h1_len
  · simp at h1_len
  · have h_disj : B₁.Disjoint B₂ := (List.pairwise_cons.mp h1_pw).1 B₂ List.mem_cons_self
    obtain ⟨k, hk⟩ := h_disj
    let c : ℝ := if B₁.hi k ≤ B₂.lo k then B₁.hi k else B₂.hi k
    let L₁' := B₁ :: B₂ :: L₁_tail
    let L₁_lo := Box.splitHiList L₁' k c
    let L₁_hi := Box.splitLoList L₁' k c
    -- Show one of B₁, B₂ is excluded from `L₁_lo` and the other from `L₁_hi`.
    have hc_cases : (B₁.hi k ≤ c ∧ c ≤ B₂.lo k) ∨ (B₂.hi k ≤ c ∧ c ≤ B₁.lo k) := by
      dsimp [c]
      split_ifs with h
      · exact Or.inl ⟨le_rfl, h⟩
      · exact Or.inr ⟨le_rfl, hk.resolve_left h⟩
    have h_not_mem_lo : ∀ B ∈ L₁', c ≤ B.lo k → ¬ (B.lo k < min (B.hi k) c) := by
      intro B _ hc_lo h_lt
      linarith [min_le_right (B.hi k) c]
    have h_not_mem_hi : ∀ B ∈ L₁', B.hi k ≤ c → ¬ (max (B.lo k) c < B.hi k) := by
      intro B _ h_hi_c h_lt
      linarith [le_max_right (B.lo k) c]
    have h_lo_len : L₁_lo.length < L₁'.length := by
      have h_filter_lt : ∀ (L : List (Box m)) (B₀ : Box m), B₀ ∈ L →
          (∀ h : B₀.lo k < min (B₀.hi k) c, False) →
          (Box.splitHiList L k c).length < L.length := by
        intro L B₀ hB₀ h_false
        induction L with
        | nil => simp at hB₀
        | cons A L ihL =>
          dsimp [Box.splitHiList] at *
          rw [List.filterMap_cons]
          rcases List.mem_cons.mp hB₀ with rfl | h_tail
          · rw [dite_eq_right (fun h => h_false h)]
            exact Nat.lt_succ_of_le (Box.splitHiList_length_le L k c)
          · split_ifs
            · exact Nat.succ_lt_succ (ihL h_tail)
            · exact Nat.lt_succ_of_le (Box.splitHiList_length_le L k c)
      rcases hc_cases with ⟨_, h_c_B₂⟩ | ⟨_, h_c_B₁⟩
      · exact h_filter_lt L₁' B₂ (by simp [L₁']) (h_not_mem_lo B₂ (by simp [L₁']) h_c_B₂)
      · exact h_filter_lt L₁' B₁ (by simp [L₁']) (h_not_mem_lo B₁ (by simp [L₁']) h_c_B₁)
    have h_hi_len : L₁_hi.length < L₁'.length := by
      have h_filter_lt : ∀ (L : List (Box m)) (B₀ : Box m), B₀ ∈ L →
          (∀ h : max (B₀.lo k) c < B₀.hi k, False) →
          (Box.splitLoList L k c).length < L.length := by
        intro L B₀ hB₀ h_false
        induction L with
        | nil => simp at hB₀
        | cons A L ihL =>
          dsimp [Box.splitLoList] at *
          rw [List.filterMap_cons]
          rcases List.mem_cons.mp hB₀ with rfl | h_tail
          · rw [dite_eq_right (fun h => h_false h)]
            exact Nat.lt_succ_of_le (Box.splitLoList_length_le L k c)
          · split_ifs
            · exact Nat.succ_lt_succ (ihL h_tail)
            · exact Nat.lt_succ_of_le (Box.splitLoList_length_le L k c)
      rcases hc_cases with ⟨h_B₁_c, _⟩ | ⟨h_B₂_c, _⟩
      · exact h_filter_lt L₁' B₁ (by simp [L₁']) (h_not_mem_hi B₁ (by simp [L₁']) h_B₁_c)
      · exact h_filter_lt L₁' B₂ (by simp [L₁']) (h_not_mem_hi B₂ (by simp [L₁']) h_B₂_c)
    have h_lo_ne : L₁_lo ≠ [] := by
      have h_mem : ∀ B₀ ∈ L₁', B₀.hi k ≤ c → L₁_lo ≠ [] := by
        intro B₀ hB₀ h_hi_c h_nil
        have h_lt : B₀.lo k < min (B₀.hi k) c := lt_min (h1_nd B₀ hB₀ k) (lt_of_lt_of_le (h1_nd B₀ hB₀ k) h_hi_c)
        have : B₀.clipHi k c h_lt.le ∈ L₁_lo := by
          dsimp [L₁_lo, Box.splitHiList]
          rw [List.mem_filterMap]
          exact ⟨B₀, hB₀, by simp [h_lt]⟩
        rw [h_nil] at this; simp at this
      rcases hc_cases with ⟨h_B₁_c, _⟩ | ⟨h_B₂_c, _⟩
      · exact h_mem B₁ (by simp [L₁']) h_B₁_c
      · exact h_mem B₂ (by simp [L₁']) h_B₂_c
    have h_hi_ne : L₁_hi ≠ [] := by
      have h_mem : ∀ B₀ ∈ L₁', c ≤ B₀.lo k → L₁_hi ≠ [] := by
        intro B₀ hB₀ h_c_lo h_nil
        have h_lt : max (B₀.lo k) c < B₀.hi k := max_lt (h1_nd B₀ hB₀ k) (lt_of_le_of_lt h_c_lo (h1_nd B₀ hB₀ k))
        have : B₀.clipLo k c h_lt.le ∈ L₁_hi := by
          dsimp [L₁_hi, Box.splitLoList]
          rw [List.mem_filterMap]
          exact ⟨B₀, hB₀, by simp [h_lt]⟩
        rw [h_nil] at this; simp at this
      rcases hc_cases with ⟨_, h_c_B₂⟩ | ⟨_, h_c_B₁⟩
      · exact h_mem B₂ (by simp [L₁']) h_c_B₂
      · exact h_mem B₁ (by simp [L₁']) h_c_B₁
    have h_lo_pw := Box.splitHiList_pairwise L₁' k c h1_pw
    have h_hi_pw := Box.splitLoList_pairwise L₁' k c h1_pw
    have h_lo_nd := Box.splitHiList_nondeg L₁' k c h1_nd
    have h_hi_nd := Box.splitLoList_nondeg L₁' k c h1_nd
    -- Volumes of `L₁`, `L₁_lo`, `L₁_hi`
    let V₁ := (volume (Box.unionSet L₁')).toReal
    let V₁_lo := (volume (Box.unionSet L₁_lo)).toReal
    let V₁_hi := (volume (Box.unionSet L₁_hi)).toReal
    have hV₁_pos : 0 < V₁ := Box.unionSet_volume_pos L₁' (by simp [L₁']) h1_pw h1_nd
    have hV₁_lo_pos : 0 < V₁_lo := Box.unionSet_volume_pos L₁_lo h_lo_ne h_lo_pw h_lo_nd
    have hV₁_hi_pos : 0 < V₁_hi := Box.unionSet_volume_pos L₁_hi h_hi_ne h_hi_pw h_hi_nd
    have hV₁_sum : V₁_lo + V₁_hi = V₁ := by
      dsimp [V₁_lo, V₁_hi, V₁]
      rw [Box.splitHiList_volume L₁' k c h1_nd, Box.splitLoList_volume L₁' k c h1_nd]
      have h_ae : AEDisjoint volume (Box.unionSet L₁' ∩ {x | x k ≤ c}) (Box.unionSet L₁' ∩ {x | c ≤ x k}) := by
        have h_inter : (Box.unionSet L₁' ∩ {x | x k ≤ c}) ∩ (Box.unionSet L₁' ∩ {x | c ≤ x k}) ⊆ {x | x k = c} := by
          rintro x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact le_antisymm h1 h2
        exact measure_mono_null h_inter (measure_coord_eq_zero k c)
      have h_union : (Box.unionSet L₁' ∩ {x | x k ≤ c}) ∪ (Box.unionSet L₁' ∩ {x | c ≤ x k}) = Box.unionSet L₁' := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx; rcases le_total (x k) c with h | h <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩]
      have h_m1 : MeasurableSet (Box.unionSet L₁' ∩ {x | x k ≤ c}) :=
        (Box.unionSet_measurableSet L₁').inter (measurableSet_le (continuous_apply k).measurable measurable_const)
      have h_m2 : MeasurableSet (Box.unionSet L₁' ∩ {x | c ≤ x k}) :=
        (Box.unionSet_measurableSet L₁').inter (measurableSet_le measurable_const (continuous_apply k).measurable)
      simp only [← Measure.real_def]
      rw [← measureReal_union₀ h_m2.nullMeasurableSet h_ae
        ((Box.unionSet_volume_lt_top L₁').trans_le' (measure_mono Set.inter_subset_left)).ne
        ((Box.unionSet_volume_lt_top L₁').trans_le' (measure_mono Set.inter_subset_left)).ne,
        h_union]
    -- Choose `c'` by IVT so `vol(L₂ ∩ {x k ≤ c'}) = (V₁_lo / V₁) * V₂`
    let V₂ := (volume (Box.unionSet L₂)).toReal
    have hV₂_pos : 0 < V₂ := Box.unionSet_volume_pos L₂ h2_ne h2_pw h2_nd
    let α := V₁_lo / V₁
    have hα_pos : 0 < α := div_pos hV₁_lo_pos hV₁_pos
    have hα_lt : α < 1 := by
      rw [div_lt_one hV₁_pos]; linarith [hV₁_hi_pos, hV₁_sum]
    have h_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ Box.unionSet L₂, -R ≤ x k ∧ x k ≤ R := by
      obtain ⟨R, hR⟩ := (Box.unionSet_isCompact L₂).isBounded.subset_closedBall (0 : Fin m → ℝ)
      refine ⟨max R 0, le_max_right R 0, fun x hx => ?_⟩
      have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      have hxk : |x k| ≤ R := le_trans (norm_le_pi_norm x k) hx_norm
      have := abs_le.mp hxk
      exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
    obtain ⟨R, hR0, hR⟩ := h_bdd
    have h_cont := Box.slice_volume_continuous L₂ k h2_pw h2_nd
    have h_left : (volume (Box.unionSet L₂ ∩ {x | x k ≤ -(R + 1)})).toReal = 0 := by
      have h_empty : Box.unionSet L₂ ∩ {x | x k ≤ -(R + 1)} = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hle; linarith [(hR x hx).1]
      rw [h_empty, measure_empty, ENNReal.toReal_zero]
    have h_right : (volume (Box.unionSet L₂ ∩ {x | x k ≤ R + 1})).toReal = V₂ := by
      have h_eq : Box.unionSet L₂ ∩ {x | x k ≤ R + 1} = Box.unionSet L₂ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro hx; linarith [(hR x hx).2]
      rw [h_eq]
    have h_mem_Icc : α * V₂ ∈ Set.Icc (0 : ℝ) V₂ :=
      ⟨mul_nonneg hα_pos.le hV₂_pos.le, mul_le_of_le_one_left hV₂_pos.le hα_lt.le⟩
    have h_ivt := intermediate_value_Icc (by linarith : -(R + 1) ≤ R + 1)
      h_cont.continuousOn
    rw [h_left, h_right] at h_ivt
    obtain ⟨c', _, hc'⟩ := h_ivt h_mem_Icc
    let L₂_lo := Box.splitHiList L₂ k c'
    let L₂_hi := Box.splitLoList L₂ k c'
    have h2_lo_pw := Box.splitHiList_pairwise L₂ k c' h2_pw
    have h2_hi_pw := Box.splitLoList_pairwise L₂ k c' h2_pw
    have h2_lo_nd := Box.splitHiList_nondeg L₂ k c' h2_nd
    have h2_hi_nd := Box.splitLoList_nondeg L₂ k c' h2_nd
    have hV₂_lo : (volume (Box.unionSet L₂_lo)).toReal = α * V₂ := by
      change (volume (Box.unionSet (Box.splitHiList L₂ k c'))).toReal = α * V₂
      exact (Box.splitHiList_volume L₂ k c' h2_nd).trans hc'
    have hV₂_hi : (volume (Box.unionSet L₂_hi)).toReal = (1 - α) * V₂ := by
      have h_sum2 : (volume (Box.unionSet L₂_lo)).toReal + (volume (Box.unionSet L₂_hi)).toReal = V₂ := by
        dsimp [L₂_lo, L₂_hi]
        rw [Box.splitHiList_volume L₂ k c' h2_nd, Box.splitLoList_volume L₂ k c' h2_nd]
        have h_ae : AEDisjoint volume (Box.unionSet L₂ ∩ {x | x k ≤ c'}) (Box.unionSet L₂ ∩ {x | c' ≤ x k}) := by
          have h_inter : (Box.unionSet L₂ ∩ {x | x k ≤ c'}) ∩ (Box.unionSet L₂ ∩ {x | c' ≤ x k}) ⊆ {x | x k = c'} := by
            rintro x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact le_antisymm h1 h2
          exact measure_mono_null h_inter (measure_coord_eq_zero k c')
        have h_union : (Box.unionSet L₂ ∩ {x | x k ≤ c'}) ∪ (Box.unionSet L₂ ∩ {x | c' ≤ x k}) = Box.unionSet L₂ := by
          ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx; rcases le_total (x k) c' with h | h <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩]
        have h_m2 : MeasurableSet (Box.unionSet L₂ ∩ {x | c' ≤ x k}) :=
          (Box.unionSet_measurableSet L₂).inter (measurableSet_le measurable_const (continuous_apply k).measurable)
        simp only [← Measure.real_def]
        rw [← measureReal_union₀ h_m2.nullMeasurableSet h_ae
          ((Box.unionSet_volume_lt_top L₂).trans_le' (measure_mono Set.inter_subset_left)).ne
          ((Box.unionSet_volume_lt_top L₂).trans_le' (measure_mono Set.inter_subset_left)).ne,
          h_union, Measure.real_def]
      linarith
    have h2_lo_ne : L₂_lo ≠ [] := by
      intro h_nil
      have : (volume (Box.unionSet L₂_lo)).toReal = 0 := by rw [h_nil]; simp [Box.unionSet]
      rw [hV₂_lo] at this
      linarith [mul_pos hα_pos hV₂_pos]
    have h2_hi_ne : L₂_hi ≠ [] := by
      intro h_nil
      have : (volume (Box.unionSet L₂_hi)).toReal = 0 := by rw [h_nil]; simp [Box.unionSet]
      rw [hV₂_hi] at this
      linarith [mul_pos (sub_pos.mpr hα_lt) hV₂_pos]
    have h_len1 : L₁_lo.length < (B₁ :: B₂ :: L₁_tail).length := h_lo_len
    have h_len2 : L₁_hi.length < (B₁ :: B₂ :: L₁_tail).length := h_hi_len
    have h_len2' : L₂_lo.length ≤ L₂.length := Box.splitHiList_length_le L₂ k c'
    have h_len2'' : L₂_hi.length ≤ L₂.length := Box.splitLoList_length_le L₂ k c'
    have h_ih_lo := ih L₁_lo L₂_lo (by omega)
      h_lo_ne h2_lo_ne h_lo_pw h2_lo_pw h_lo_nd h2_lo_nd
    have h_ih_hi := ih L₁_hi L₂_hi (by omega)
      h_hi_ne h2_hi_ne h_hi_pw h2_hi_pw h_hi_nd h2_hi_nd
    -- Combine `L₁_lo + L₂_lo` and `L₁_hi + L₂_hi` inside `L₁' + L₂`!
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h_pow_lo : (V₁_lo ^ (1 / (m : ℝ)) + (α * V₂) ^ (1 / (m : ℝ))) ^ (m : ℝ) ≤
        (volume (Box.unionSet L₁_lo + Box.unionSet L₂_lo)).toReal := by
      rw [← hV₂_lo]
      have h_le := Real.rpow_le_rpow (by positivity) h_ih_lo hm_pos.le
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hm_pos.ne', Real.rpow_one] at h_le
      exact h_le
    have h_pow_hi : (V₁_hi ^ (1 / (m : ℝ)) + ((1 - α) * V₂) ^ (1 / (m : ℝ))) ^ (m : ℝ) ≤
        (volume (Box.unionSet L₁_hi + Box.unionSet L₂_hi)).toReal := by
      rw [← hV₂_hi]
      have h_le := Real.rpow_le_rpow (by positivity) h_ih_hi hm_pos.le
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hm_pos.ne', Real.rpow_one] at h_le
      exact h_le
    have h_sum_lhs : (V₁ ^ (1 / (m : ℝ)) + V₂ ^ (1 / (m : ℝ))) ^ (m : ℝ) =
        (V₁_lo ^ (1 / (m : ℝ)) + (α * V₂) ^ (1 / (m : ℝ))) ^ (m : ℝ) +
        (V₁_hi ^ (1 / (m : ℝ)) + ((1 - α) * V₂) ^ (1 / (m : ℝ))) ^ (m : ℝ) := by
      have h1 : V₁_lo = α * V₁ := by dsimp [α]; field_simp [hV₁_pos.ne']
      have h2 : V₁_hi = (1 - α) * V₁ := by linarith
      rw [h1, h2, Real.mul_rpow hα_pos.le hV₁_pos.le, Real.mul_rpow hα_pos.le hV₂_pos.le,
        Real.mul_rpow (sub_nonneg.mpr hα_lt.le) hV₁_pos.le,
        Real.mul_rpow (sub_nonneg.mpr hα_lt.le) hV₂_pos.le]
      rw [← mul_add, ← mul_add,
        Real.mul_rpow (Real.rpow_nonneg hα_pos.le _) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg (sub_nonneg.mpr hα_lt.le) _) (by positivity),
        ← Real.rpow_mul hα_pos.le, ← Real.rpow_mul (sub_nonneg.mpr hα_lt.le),
        one_div_mul_cancel hm_pos.ne', Real.rpow_one, Real.rpow_one]
      ring
    have h_sub_lo : Box.unionSet L₁_lo + Box.unionSet L₂_lo ⊆
        (Box.unionSet L₁' + Box.unionSet L₂) ∩ {x | x k ≤ c + c'} := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hx' := Box.splitHiList_subset L₁' k c hx
      have hy' := Box.splitHiList_subset L₂ k c' hy
      exact ⟨Set.add_mem_add hx'.1 hy'.1, by simpa using add_le_add hx'.2 hy'.2⟩
    have h_sub_hi : Box.unionSet L₁_hi + Box.unionSet L₂_hi ⊆
        (Box.unionSet L₁' + Box.unionSet L₂) ∩ {x | c + c' ≤ x k} := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hx' := Box.splitLoList_subset L₁' k c hx
      have hy' := Box.splitLoList_subset L₂ k c' hy
      exact ⟨Set.add_mem_add hx'.1 hy'.1, by simpa using add_le_add hx'.2 hy'.2⟩
    have h_add_cpt : IsCompact (Box.unionSet L₁' + Box.unionSet L₂) :=
      (Box.unionSet_isCompact L₁').add (Box.unionSet_isCompact L₂)
    have h_add_lt_top : volume (Box.unionSet L₁' + Box.unionSet L₂) < ⊤ := h_add_cpt.measure_lt_top
    have h_ae_add : AEDisjoint volume
        ((Box.unionSet L₁' + Box.unionSet L₂) ∩ {x | x k ≤ c + c'})
        ((Box.unionSet L₁' + Box.unionSet L₂) ∩ {x | c + c' ≤ x k}) := by
      have h_inter : ((Box.unionSet L₁' + Box.unionSet L₂) ∩ {x | x k ≤ c + c'}) ∩
          ((Box.unionSet L₁' + Box.unionSet L₂) ∩ {x | c + c' ≤ x k}) ⊆ {x | x k = c + c'} := by
        rintro x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact le_antisymm h1 h2
      exact measure_mono_null h_inter (measure_coord_eq_zero k (c + c'))
    have h_m_lo : MeasurableSet ((Box.unionSet L₁' + Box.unionSet L₂) ∩ {x | x k ≤ c + c'}) :=
      h_add_cpt.measurableSet.inter (measurableSet_le (continuous_apply k).measurable measurable_const)
    have h_m_hi : MeasurableSet ((Box.unionSet L₁' + Box.unionSet L₂) ∩ {x | c + c' ≤ x k}) :=
      h_add_cpt.measurableSet.inter (measurableSet_le measurable_const (continuous_apply k).measurable)
    have h_vol_add : (volume (Box.unionSet L₁_lo + Box.unionSet L₂_lo)).toReal +
        (volume (Box.unionSet L₁_hi + Box.unionSet L₂_hi)).toReal ≤
        (volume (Box.unionSet L₁' + Box.unionSet L₂)).toReal := by
      have h1 := ENNReal.toReal_mono (h_add_lt_top.trans_le' (measure_mono Set.inter_subset_left)).ne
        (measure_mono h_sub_lo)
      have h2 := ENNReal.toReal_mono (h_add_lt_top.trans_le' (measure_mono Set.inter_subset_left)).ne
        (measure_mono h_sub_hi)
      have h3 : (volume ((Box.unionSet L₁' + Box.unionSet L₂) ∩ {x | x k ≤ c + c'})).toReal +
          (volume ((Box.unionSet L₁' + Box.unionSet L₂) ∩ {x | c + c' ≤ x k})).toReal ≤
          (volume (Box.unionSet L₁' + Box.unionSet L₂)).toReal := by
        simp only [← Measure.real_def]
        rw [← measureReal_union₀ h_m_hi.nullMeasurableSet h_ae_add
          (h_add_lt_top.trans_le' (measure_mono Set.inter_subset_left)).ne
          (h_add_lt_top.trans_le' (measure_mono Set.inter_subset_left)).ne]
        exact ENNReal.toReal_mono h_add_lt_top.ne (measure_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left))
      linarith
    have h_final_pow : (V₁ ^ (1 / (m : ℝ)) + V₂ ^ (1 / (m : ℝ))) ^ (m : ℝ) ≤
        (volume (Box.unionSet L₁' + Box.unionSet L₂)).toReal := by
      linarith
    have h_final := Real.rpow_le_rpow (by positivity) h_final_pow (inv_nonneg.mpr hm_pos.le)
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hm_pos.ne', Real.rpow_one] at h_final
    simpa [V₁, V₂, L₁', one_div] using h_final

private lemma brunn_minkowski_box_union_aux {m : ℕ} (hm : 1 ≤ m) :
    ∀ N : ℕ, ∀ (L₁ L₂ : List (Box m)),
      L₁.length + L₂.length ≤ N →
      L₁ ≠ [] → L₂ ≠ [] →
      L₁.Pairwise Box.Disjoint → L₂.Pairwise Box.Disjoint →
      (∀ B ∈ L₁, ∀ i, B.lo i < B.hi i) → (∀ B ∈ L₂, ∀ i, B.lo i < B.hi i) →
      (volume (Box.unionSet L₁)).toReal ^ (1 / (m : ℝ)) +
          (volume (Box.unionSet L₂)).toReal ^ (1 / (m : ℝ)) ≤
        (volume (Box.unionSet L₁ + Box.unionSet L₂)).toReal ^ (1 / (m : ℝ)) := by
  intro N
  induction N with
  | zero =>
    intro L₁ L₂ hN h1
    exfalso; cases L₁ <;> simp at h1 hN
  | succ N ih =>
    intro L₁ L₂ hN h1_ne h2_ne h1_pw h2_pw h1_nd h2_nd
    by_cases h1_len : L₁.length ≤ 1
    · by_cases h2_len : L₂.length ≤ 1
      · rcases L₁ with _ | ⟨A, _ | ⟨_, _⟩⟩ <;> simp at h1_ne h1_len
        rcases L₂ with _ | ⟨B, _ | ⟨_, _⟩⟩ <;> simp at h2_ne h2_len
        simpa [Box.unionSet] using brunn_minkowski_box_box hm A B
      · have h2_ge : 2 ≤ L₂.length := not_le.mp h2_len
        have h_swap := brunn_minkowski_split_step hm L₂ L₁ h2_ge h1_ne h2_pw h1_pw h2_nd h1_nd
          (fun L₁' L₂' hlt => ih L₁' L₂' (by omega))
        simpa [add_comm] using h_swap
    · have h1_ge : 2 ≤ L₁.length := not_le.mp h1_len
      exact brunn_minkowski_split_step hm L₁ L₂ h1_ge h2_ne h1_pw h2_pw h1_nd h2_nd
        (fun L₁' L₂' hlt => ih L₁' L₂' (by omega))

/-- Brunn-Minkowski inequality for compact nonempty sets in `Fin m → ℝ`. -/
private lemma brunn_minkowski_compact_pi {m : ℕ} (hm : 1 ≤ m)
    {A B : Set (Fin m → ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) :
    (volume A).toReal ^ (1 / (m : ℝ)) + (volume B).toReal ^ (1 / (m : ℝ)) ≤
      (volume (A + B)).toReal ^ (1 / (m : ℝ)) := by
  classical
  -- Approximate `A` and `B` by finite unions of dyadic cubes of side `δ = 1 / (k + 1)`.
  have h_approx : ∀ (S : Set (Fin m → ℝ)) (hS : IsCompact S) (hS_ne : S.Nonempty) (δ : ℝ),
      0 < δ → ∃ L : List (Box m),
        L ≠ [] ∧ L.Pairwise Box.Disjoint ∧ (∀ Q ∈ L, ∀ i, Q.lo i < Q.hi i) ∧
        S ⊆ Box.unionSet L ∧ Box.unionSet L ⊆ S + Metric.closedBall 0 δ := by
    intro S hS hS_ne δ hδ
    obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : Fin m → ℝ)
    obtain ⟨N, hN⟩ := exists_nat_gt (max R 0 / δ)
    let I : Finset ℤ := Finset.Icc (-(N : ℤ) - 1) (N + 1)
    let allZ : Finset (Fin m → ℤ) := Fintype.piFinset fun _ => I
    let gridBox : (Fin m → ℤ) → Box m := fun z =>
      ⟨fun i => (z i : ℝ) * δ, fun i => ((z i : ℝ) + 1) * δ, fun i => by linarith⟩
    let filtZ := allZ.filter fun z => ((gridBox z).toSet ∩ S).Nonempty
    let L := filtZ.toList.map gridBox
    refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
    · intro h_nil
      obtain ⟨x, hx⟩ := hS_ne
      let z : Fin m → ℤ := fun i => ⌊x i / δ⌋
      have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      have hz_mem : z ∈ allZ := by
        rw [Fintype.mem_piFinset]
        intro i
        have hxi : |x i| ≤ R := le_trans (norm_le_pi_norm x i) hx_norm
        have hxi_div : |x i / δ| < N := by
          rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]
          have h1 : (max R 0 / δ) * δ < (N : ℝ) * δ := mul_lt_mul_of_pos_right hN hδ
          rw [div_mul_cancel₀ _ hδ.ne'] at h1
          linarith [le_max_left R 0]
        have h1 : -(N : ℝ) < x i / δ := by linarith [(abs_lt.mp hxi_div).1]
        have h2 : x i / δ < N := (abs_lt.mp hxi_div).2
        rw [Finset.mem_Icc]
        constructor
        · have : ((-(N : ℤ) - 1 : ℤ) : ℝ) < ⌊x i / δ⌋ := by
            have := Int.lt_floor_add_one (x i / δ)
            push_cast; linarith
          exact_mod_cast this.le
        · have : (⌊x i / δ⌋ : ℝ) ≤ (N + 1 : ℤ) := by
            have := Int.floor_le (x i / δ)
            push_cast; linarith
          exact_mod_cast this
      have hx_in : x ∈ (gridBox z).toSet := by
        refine ⟨fun i => ?_, fun i => ?_⟩
        · dsimp [gridBox, z]; rw [← le_div_iff₀ hδ]; exact Int.floor_le (x i / δ)
        · dsimp [gridBox, z]; rw [← div_le_iff₀ hδ]; exact (Int.lt_floor_add_one (x i / δ)).le
      have hz_filt : z ∈ filtZ := Finset.mem_filter.mpr ⟨hz_mem, ⟨x, hx_in, hx⟩⟩
      have h_mem_L : gridBox z ∈ L := List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz_filt, rfl⟩
      rw [h_nil] at h_mem_L; simp at h_mem_L
    · have h_inj : ∀ z₁ z₂ : Fin m → ℤ, z₁ ≠ z₂ → (gridBox z₁).Disjoint (gridBox z₂) := by
        intro z₁ z₂ hne
        have h_ex : ∃ i, z₁ i ≠ z₂ i := by
          by_contra h_all; push Not at h_all; exact hne (funext h_all)
        obtain ⟨i, hi⟩ := h_ex
        rcases lt_or_gt_of_ne hi with h_lt | h_gt
        · refine ⟨i, Or.inl ?_⟩
          dsimp [gridBox]
          have : ((z₁ i : ℝ) + 1) ≤ (z₂ i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h_lt
          nlinarith
        · refine ⟨i, Or.inr ?_⟩
          dsimp [gridBox]
          have : ((z₂ i : ℝ) + 1) ≤ (z₁ i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h_gt
          nlinarith
      have h_nodup : filtZ.toList.Nodup := Finset.nodup_toList filtZ
      have h_pw_z : filtZ.toList.Pairwise (fun z₁ z₂ => z₁ ≠ z₂) := List.nodup_iff_pairwise_ne.mp h_nodup
      exact List.pairwise_map.mpr (h_pw_z.imp fun h => h_inj _ _ h)
    · intro B hB i
      rw [List.mem_map] at hB
      obtain ⟨z, _, rfl⟩ := hB
      dsimp [gridBox]; linarith
    · intro x hx
      let z : Fin m → ℤ := fun i => ⌊x i / δ⌋
      have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      have hz_mem : z ∈ allZ := by
        rw [Fintype.mem_piFinset]
        intro i
        have hxi : |x i| ≤ R := le_trans (norm_le_pi_norm x i) hx_norm
        have hxi_div : |x i / δ| < N := by
          rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]
          have h1 : (max R 0 / δ) * δ < (N : ℝ) * δ := mul_lt_mul_of_pos_right hN hδ
          rw [div_mul_cancel₀ _ hδ.ne'] at h1
          linarith [le_max_left R 0]
        have h1_lt : -(N : ℝ) < x i / δ := (abs_lt.mp hxi_div).1
        have h2_lt : x i / δ < N := (abs_lt.mp hxi_div).2
        rw [Finset.mem_Icc]
        constructor
        · have : ((-(N : ℤ) - 1 : ℤ) : ℝ) < ⌊x i / δ⌋ := by
            have := Int.lt_floor_add_one (x i / δ); push_cast; linarith
          exact_mod_cast this.le
        · have : (⌊x i / δ⌋ : ℝ) ≤ (N + 1 : ℤ) := by
            have := Int.floor_le (x i / δ); push_cast; linarith
          exact_mod_cast this
      have hx_in : x ∈ (gridBox z).toSet := by
        refine ⟨fun i => ?_, fun i => ?_⟩
        · dsimp [gridBox, z]; rw [← le_div_iff₀ hδ]; exact Int.floor_le (x i / δ)
        · dsimp [gridBox, z]; rw [← div_le_iff₀ hδ]; exact (Int.lt_floor_add_one (x i / δ)).le
      have hz_filt : z ∈ filtZ := Finset.mem_filter.mpr ⟨hz_mem, ⟨x, hx_in, hx⟩⟩
      exact Set.mem_iUnion₂.mpr ⟨gridBox z, List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz_filt, rfl⟩, hx_in⟩
    · intro x hx
      simp only [Box.unionSet, Set.mem_iUnion, exists_prop] at hx
      obtain ⟨B, hB, hxB⟩ := hx
      rw [List.mem_map] at hB
      obtain ⟨z, hz, rfl⟩ := hB
      obtain ⟨y, hyB, hyS⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hz)).2
      refine ⟨y, hyS, x - y, ?_, by simp⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hδ.le]
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      have hx1 : (z i : ℝ) * δ ≤ x i := hxB.1 i
      have hx2 : x i ≤ ((z i : ℝ) + 1) * δ := hxB.2 i
      have hy1 : (z i : ℝ) * δ ≤ y i := hyB.1 i
      have hy2 : y i ≤ ((z i : ℝ) + 1) * δ := hyB.2 i
      constructor <;> linarith
  -- Now pass `k → ∞` with `δ_k = 1 / (k + 1)`.
  have h_le_k : ∀ k : ℕ,
      (volume A).toReal ^ (1 / (m : ℝ)) + (volume B).toReal ^ (1 / (m : ℝ)) ≤
        (volume (A + B + Metric.closedBall 0 (2 / ((k : ℝ) + 1)))).toReal ^ (1 / (m : ℝ)) := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨L₁, h1_ne, h1_pw, h1_nd, h1_sup, h1_sub⟩ := h_approx A hA hA_ne _ hk_pos
    obtain ⟨L₂, h2_ne, h2_pw, h2_nd, h2_sup, h2_sub⟩ := h_approx B hB hB_ne _ hk_pos
    have h_bm := brunn_minkowski_box_union_aux hm (L₁.length + L₂.length) L₁ L₂ le_rfl
      h1_ne h2_ne h1_pw h2_pw h1_nd h2_nd
    have hA_le : (volume A).toReal ^ (1 / (m : ℝ)) ≤ (volume (Box.unionSet L₁)).toReal ^ (1 / (m : ℝ)) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono (Box.unionSet_volume_lt_top L₁).ne (measure_mono h1_sup)) (by positivity)
    have hB_le : (volume B).toReal ^ (1 / (m : ℝ)) ≤ (volume (Box.unionSet L₂)).toReal ^ (1 / (m : ℝ)) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono (Box.unionSet_volume_lt_top L₂).ne (measure_mono h2_sup)) (by positivity)
    have h_add_sub : Box.unionSet L₁ + Box.unionSet L₂ ⊆
        A + B + Metric.closedBall 0 (2 / ((k : ℝ) + 1)) := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨a, ha, u, hu, rfl⟩ := h1_sub hx
      obtain ⟨b, hb, v, hv, rfl⟩ := h2_sub hy
      refine ⟨a + b, Set.add_mem_add ha hb, u + v, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right] at hu hv ⊢
        calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
          _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_le_add hu hv
          _ = 2 / ((k : ℝ) + 1) := by ring
      · ext i; dsimp; ring
    have h_cpt_rhs : IsCompact (A + B + Metric.closedBall 0 (2 / ((k : ℝ) + 1))) :=
      (hA.add hB).add (isCompact_closedBall _ _)
    have h_rhs_le : (volume (Box.unionSet L₁ + Box.unionSet L₂)).toReal ^ (1 / (m : ℝ)) ≤
        (volume (A + B + Metric.closedBall 0 (2 / ((k : ℝ) + 1)))).toReal ^ (1 / (m : ℝ)) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono h_cpt_rhs.measure_lt_top.ne (measure_mono h_add_sub)) (by positivity)
    linarith
  have h_iInter : (⋂ k : ℕ, (A + B + Metric.closedBall 0 (2 / ((k : ℝ) + 1)))) = A + B := by
    apply subset_antisymm
    · intro x hx
      rw [Set.mem_iInter] at hx
      have h_cls : x ∈ closure (A + B) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
        have h_lt : 2 / ((k : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have : 2 < ε * (k : ℝ) := by rw [mul_comm, ← div_lt_iff₀ hε]; exact hk
          nlinarith
        obtain ⟨y, hy, u, hu, hyu⟩ := hx k
        refine ⟨y, hy, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        have h_eq : x - y = u := by rw [← hyu]; exact (add_sub_cancel_left y u)
        rw [dist_eq_norm, h_eq]
        exact lt_of_le_of_lt hu h_lt
      rwa [(hA.add hB).isClosed.closure_eq] at h_cls
    · intro x hx
      rw [Set.mem_iInter]
      intro k
      exact ⟨x, hx, 0, Metric.mem_closedBall_self (by positivity), add_zero x⟩
  have h_anti : Antitone (fun k : ℕ => A + B + Metric.closedBall (0 : Fin m → ℝ) (2 / ((k : ℝ) + 1))) := by
    intro i j hij
    apply Set.add_subset_add_left
    apply Metric.closedBall_subset_closedBall
    gcongr
  have h_meas_k : ∀ k : ℕ, MeasurableSet (A + B + Metric.closedBall (0 : Fin m → ℝ) (2 / ((k : ℝ) + 1))) :=
    fun k => ((hA.add hB).add (isCompact_closedBall _ _)).measurableSet
  have h_fin0 : volume (A + B + Metric.closedBall (0 : Fin m → ℝ) (2 / ((0 : ℕ) + 1))) ≠ ⊤ :=
    ((hA.add hB).add (isCompact_closedBall _ _)).measure_lt_top.ne
  have h_tend := tendsto_measure_iInter_atTop (fun k => (h_meas_k k).nullMeasurableSet) h_anti ⟨0, h_fin0⟩
  rw [h_iInter] at h_tend
  have h_tend_real : Filter.Tendsto (fun k : ℕ =>
      (volume (A + B + Metric.closedBall (0 : Fin m → ℝ) (2 / ((k : ℝ) + 1)))).toReal ^ (1 / (m : ℝ)))
      Filter.atTop (𝓝 ((volume (A + B)).toReal ^ (1 / (m : ℝ)))) := by
    have h_fin_ab : volume (A + B) ≠ ⊤ := (hA.add hB).measure_lt_top.ne
    have h1 := (ENNReal.tendsto_toReal h_fin_ab).comp h_tend
    exact (Continuous.tendsto (continuous_rpow_const (by positivity)) _).comp h1
  exact ge_of_tendsto h_tend_real (Filter.Eventually.of_forall h_le_k)

/-- Brunn-Minkowski inequality for compact nonempty sets in `EuclideanSpace ℝ (Fin m)`. -/
private lemma brunn_minkowski_euclidean {m : ℕ} (hm : 1 ≤ m)
    {A B : Set (EuclideanSpace ℝ (Fin m))} (hA : IsCompact A) (hB : IsCompact B)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) :
    (volume A).toReal ^ (1 / (m : ℝ)) + (volume B).toReal ^ (1 / (m : ℝ)) ≤
      (volume (A + B)).toReal ^ (1 / (m : ℝ)) := by
  let e : (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin m) := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin m)
  have he_cont : Continuous e.symm := (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ))
  have hA' : IsCompact (e.symm '' A) := hA.image he_cont
  have hB' : IsCompact (e.symm '' B) := hB.image he_cont
  have h_bm := brunn_minkowski_compact_pi hm hA' hB' (hA_ne.image _) (hB_ne.image _)
  have h_vol_A : (volume (e.symm '' A)).toReal = (volume A).toReal := by
    have h_pre : e ⁻¹' A = e.symm '' A := by
      ext x
      exact ⟨fun hx => ⟨e x, hx, e.symm_apply_apply x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    rw [← h_pre, he.measure_preimage hA.measurableSet.nullMeasurableSet]
  have h_vol_B : (volume (e.symm '' B)).toReal = (volume B).toReal := by
    have h_pre : e ⁻¹' B = e.symm '' B := by
      ext x
      exact ⟨fun hx => ⟨e x, hx, e.symm_apply_apply x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    rw [← h_pre, he.measure_preimage hB.measurableSet.nullMeasurableSet]
  have h_vol_AB : (volume (e.symm '' A + e.symm '' B)).toReal = (volume (A + B)).toReal := by
    have h_eq : e.symm '' A + e.symm '' B = e ⁻¹' (A + B) := by
      ext x
      simp only [Set.mem_add, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, hab⟩
        refine ⟨e.symm a, ⟨a, ha, rfl⟩, e.symm b, ⟨b, hb, rfl⟩, ?_⟩
        have hab' : e.symm (a + b) = x := by rw [hab, e.symm_apply_apply]
        simpa [e] using hab'
    rw [h_eq, he.measure_preimage (hA.add hB).measurableSet.nullMeasurableSet]
  rwa [h_vol_A, h_vol_B, h_vol_AB] at h_bm

end BrunnMinkowski

/-! ### Two-dimensional case and pointwise Busemann inequality -/

/-- Pointwise AM-GM / Hölder inequality at the heart of Busemann's integral inequality:
for `m ≥ 1`, `0 < t < 1`, `p₁ + p₂ = 1` (`p₁, p₂ ≥ 0`), and `v₁, v₂ > 0`,
`1 ≤ (p₁ v₁^{1/m} + p₂ v₂^{1/m})^m * (p₁^2 / ((1 - t) v₁) + p₂^2 / (t v₂))`. -/
private lemma busemann_pointwise_ineq {m : ℕ} (hm : 1 ≤ m) {t p₁ p₂ v₁ v₂ : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    1 ≤ (p₁ * v₁ ^ (1 / (m : ℝ)) + p₂ * v₂ ^ (1 / (m : ℝ))) ^ m *
      (p₁ ^ 2 / ((1 - t) * v₁) + p₂ ^ 2 / (t * v₂)) := by
  have ht1' : 0 < 1 - t := sub_pos.mpr ht1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hp1_0 : p₁ = 0
  · subst hp1_0
    have hp2_1 : p₂ = 1 := by linarith
    subst hp2_1
    simp only [zero_mul, one_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, one_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv₂.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    rw [one_div, mul_inv, mul_comm t⁻¹, ← mul_assoc, mul_inv_cancel₀ hv₂.ne', one_mul,
      one_le_inv₀ ht0]
    exact ht1.le
  by_cases hp2_0 : p₂ = 0
  · subst hp2_0
    have hp1_1 : p₁ = 1 := by linarith
    subst hp1_1
    simp only [zero_mul, one_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, one_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv₁.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    rw [one_div, mul_inv, mul_comm (1 - t)⁻¹, ← mul_assoc, mul_inv_cancel₀ hv₁.ne', one_mul,
      one_le_inv₀ ht1']
    linarith
  have hp1_pos : 0 < p₁ := lt_of_le_of_ne hp₁ (Ne.symm hp1_0)
  have hp2_pos : 0 < p₂ := lt_of_le_of_ne hp₂ (Ne.symm hp2_0)
  let A := p₁ * v₁ ^ (1 / (m : ℝ)) + p₂ * v₂ ^ (1 / (m : ℝ))
  let B := p₁ ^ 2 / ((1 - t) * v₁) + p₂ ^ 2 / (t * v₂)
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  let S := p₁ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * (1 - t) ^ (-1 / ((m : ℝ) + 1)) +
    p₂ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * t ^ (-1 / ((m : ℝ) + 1))
  have hS_pos : 0 < S := by positivity
  -- Step 1: `S ≤ A ^ (m / (m + 1)) * B ^ (1 / (m + 1))`
  have hw1 : (0 : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1) := by positivity
  have hw2 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hwm : (m : ℝ) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) = 1 := by
    rw [← add_div, div_self (by positivity)]
  have h_amgm1 := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (show 0 ≤ p₁ * v₁ ^ (1 / (m : ℝ)) / A by positivity)
    (show 0 ≤ p₁ ^ 2 / ((1 - t) * v₁) / B by positivity) hwm
  have h_amgm2 := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (show 0 ≤ p₂ * v₂ ^ (1 / (m : ℝ)) / A by positivity)
    (show 0 ≤ p₂ ^ 2 / (t * v₂) / B by positivity) hwm
  have h_lhs1 : (p₁ * v₁ ^ (1 / (m : ℝ)) / A) ^ ((m : ℝ) / ((m : ℝ) + 1)) *
      (p₁ ^ 2 / ((1 - t) * v₁) / B) ^ (1 / ((m : ℝ) + 1)) =
      (p₁ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * (1 - t) ^ (-1 / ((m : ℝ) + 1))) /
        (A ^ ((m : ℝ) / ((m : ℝ) + 1)) * B ^ (1 / ((m : ℝ) + 1))) := by
    rw [Real.div_rpow (by positivity) hA_pos.le, Real.div_rpow (by positivity) hB_pos.le,
      div_mul_div_comm]
    congr 1
    rw [Real.mul_rpow hp1_pos.le (by positivity),
      Real.div_rpow (by positivity) (mul_nonneg ht1'.le hv₁.le),
      ← Real.rpow_mul hv₁.le, ← Real.rpow_natCast p₁ 2, ← Real.rpow_mul hp1_pos.le,
      Real.mul_rpow ht1'.le hv₁.le, div_eq_mul_inv (p₁ ^ _), mul_inv,
      ← Real.rpow_neg ht1'.le, ← Real.rpow_neg hv₁.le]
    have h_v1 : v₁ ^ (1 / (m : ℝ) * ((m : ℝ) / ((m : ℝ) + 1))) * v₁ ^ (-(1 / ((m : ℝ) + 1))) = 1 := by
      rw [← Real.rpow_add hv₁]
      have h_exp : 1 / (m : ℝ) * ((m : ℝ) / ((m : ℝ) + 1)) + -(1 / ((m : ℝ) + 1)) = 0 := by
        field_simp [hm_pos.ne']; ring
      rw [h_exp, Real.rpow_zero]
    have h_p1 : p₁ ^ ((m : ℝ) / ((m : ℝ) + 1)) * p₁ ^ ((2 : ℝ) * (1 / ((m : ℝ) + 1))) =
        p₁ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
      rw [← Real.rpow_add hp1_pos]
      congr 1; field_simp
    calc p₁ ^ ((m : ℝ) / ((m : ℝ) + 1)) * v₁ ^ (1 / (m : ℝ) * ((m : ℝ) / ((m : ℝ) + 1))) *
          (p₁ ^ ((2 : ℝ) * (1 / ((m : ℝ) + 1))) * ((1 - t) ^ (-(1 / ((m : ℝ) + 1))) * v₁ ^ (-(1 / ((m : ℝ) + 1)))))
        = (p₁ ^ ((m : ℝ) / ((m : ℝ) + 1)) * p₁ ^ ((2 : ℝ) * (1 / ((m : ℝ) + 1)))) *
            (v₁ ^ (1 / (m : ℝ) * ((m : ℝ) / ((m : ℝ) + 1))) * v₁ ^ (-(1 / ((m : ℝ) + 1)))) *
            (1 - t) ^ (-(1 / ((m : ℝ) + 1))) := by ring
      _ = p₁ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * (1 - t) ^ (-1 / ((m : ℝ) + 1)) := by
          rw [h_p1, h_v1, mul_one, neg_div]
  have h_lhs2 : (p₂ * v₂ ^ (1 / (m : ℝ)) / A) ^ ((m : ℝ) / ((m : ℝ) + 1)) *
      (p₂ ^ 2 / (t * v₂) / B) ^ (1 / ((m : ℝ) + 1)) =
      (p₂ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * t ^ (-1 / ((m : ℝ) + 1))) /
        (A ^ ((m : ℝ) / ((m : ℝ) + 1)) * B ^ (1 / ((m : ℝ) + 1))) := by
    rw [Real.div_rpow (by positivity) hA_pos.le, Real.div_rpow (by positivity) hB_pos.le,
      div_mul_div_comm]
    congr 1
    rw [Real.mul_rpow hp2_pos.le (by positivity),
      Real.div_rpow (by positivity) (mul_nonneg ht0.le hv₂.le),
      ← Real.rpow_mul hv₂.le, ← Real.rpow_natCast p₂ 2, ← Real.rpow_mul hp2_pos.le,
      Real.mul_rpow ht0.le hv₂.le, div_eq_mul_inv (p₂ ^ _), mul_inv,
      ← Real.rpow_neg ht0.le, ← Real.rpow_neg hv₂.le]
    have h_v2 : v₂ ^ (1 / (m : ℝ) * ((m : ℝ) / ((m : ℝ) + 1))) * v₂ ^ (-(1 / ((m : ℝ) + 1))) = 1 := by
      rw [← Real.rpow_add hv₂]
      have h_exp : 1 / (m : ℝ) * ((m : ℝ) / ((m : ℝ) + 1)) + -(1 / ((m : ℝ) + 1)) = 0 := by
        field_simp [hm_pos.ne']; ring
      rw [h_exp, Real.rpow_zero]
    have h_p2 : p₂ ^ ((m : ℝ) / ((m : ℝ) + 1)) * p₂ ^ ((2 : ℝ) * (1 / ((m : ℝ) + 1))) =
        p₂ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
      rw [← Real.rpow_add hp2_pos]
      congr 1; field_simp
    calc p₂ ^ ((m : ℝ) / ((m : ℝ) + 1)) * v₂ ^ (1 / (m : ℝ) * ((m : ℝ) / ((m : ℝ) + 1))) *
          (p₂ ^ ((2 : ℝ) * (1 / ((m : ℝ) + 1))) * (t ^ (-(1 / ((m : ℝ) + 1))) * v₂ ^ (-(1 / ((m : ℝ) + 1)))))
        = (p₂ ^ ((m : ℝ) / ((m : ℝ) + 1)) * p₂ ^ ((2 : ℝ) * (1 / ((m : ℝ) + 1)))) *
            (v₂ ^ (1 / (m : ℝ) * ((m : ℝ) / ((m : ℝ) + 1))) * v₂ ^ (-(1 / ((m : ℝ) + 1)))) *
            t ^ (-(1 / ((m : ℝ) + 1))) := by ring
      _ = p₂ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * t ^ (-1 / ((m : ℝ) + 1)) := by
          rw [h_p2, h_v2, mul_one, neg_div]
  have h_step1_sum := add_le_add h_amgm1 h_amgm2
  rw [h_lhs1, h_lhs2, ← add_div] at h_step1_sum
  have h_rhs1 : (m : ℝ) / ((m : ℝ) + 1) * (p₁ * v₁ ^ (1 / (m : ℝ)) / A) +
      1 / ((m : ℝ) + 1) * (p₁ ^ 2 / ((1 - t) * v₁) / B) +
      ((m : ℝ) / ((m : ℝ) + 1) * (p₂ * v₂ ^ (1 / (m : ℝ)) / A) +
      1 / ((m : ℝ) + 1) * (p₂ ^ 2 / (t * v₂) / B)) = 1 := by
    have hA1 : p₁ * v₁ ^ (1 / (m : ℝ)) / A + p₂ * v₂ ^ (1 / (m : ℝ)) / A = 1 := by
      rw [← add_div, div_self hA_pos.ne']
    have hB1 : p₁ ^ 2 / ((1 - t) * v₁) / B + p₂ ^ 2 / (t * v₂) / B = 1 := by
      rw [← add_div, div_self hB_pos.ne']
    linear_combination ((m : ℝ) / ((m : ℝ) + 1)) * hA1 + (1 / ((m : ℝ) + 1)) * hB1 + hwm
  rw [h_rhs1, div_le_one (by positivity)] at h_step1_sum
  -- Step 2: `1 ≤ S`
  have hw3 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
  have hw4 : (0 : ℝ) ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := by positivity
  have hwm2 : 1 / ((m : ℝ) + 2) + ((m : ℝ) + 1) / ((m : ℝ) + 2) = 1 := by
    field_simp; ring
  have h_amgm3 := Real.geom_mean_le_arith_mean2_weighted hw3 hw4 ht1'.le
    (show 0 ≤ p₁ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * (1 - t) ^ (-1 / ((m : ℝ) + 1)) / S by positivity) hwm2
  have h_amgm4 := Real.geom_mean_le_arith_mean2_weighted hw3 hw4 ht0.le
    (show 0 ≤ p₂ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * t ^ (-1 / ((m : ℝ) + 1)) / S by positivity) hwm2
  have h_lhs3 : (1 - t) ^ (1 / ((m : ℝ) + 2)) *
      (p₁ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * (1 - t) ^ (-1 / ((m : ℝ) + 1)) / S) ^
        (((m : ℝ) + 1) / ((m : ℝ) + 2)) = p₁ / S ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by
    rw [Real.div_rpow (by positivity) hS_pos.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hp1_pos.le, ← Real.rpow_mul ht1'.le]
    have h_t1 : (1 - t) ^ (1 / ((m : ℝ) + 2)) * (1 - t) ^ (-1 / ((m : ℝ) + 1) * (((m : ℝ) + 1) / ((m : ℝ) + 2))) = 1 := by
      rw [← Real.rpow_add ht1']
      have : 1 / ((m : ℝ) + 2) + -1 / ((m : ℝ) + 1) * (((m : ℝ) + 1) / ((m : ℝ) + 2)) = 0 := by
        field_simp; ring
      rw [this, Real.rpow_zero]
    have h_p1' : ((m : ℝ) + 2) / ((m : ℝ) + 1) * (((m : ℝ) + 1) / ((m : ℝ) + 2)) = 1 := by field_simp
    rw [h_p1', Real.rpow_one]
    calc (1 - t) ^ (1 / ((m : ℝ) + 2)) * (p₁ * (1 - t) ^ (-1 / ((m : ℝ) + 1) * (((m : ℝ) + 1) / ((m : ℝ) + 2))) /
          S ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)))
        = p₁ * ((1 - t) ^ (1 / ((m : ℝ) + 2)) * (1 - t) ^ (-1 / ((m : ℝ) + 1) * (((m : ℝ) + 1) / ((m : ℝ) + 2)))) /
          S ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by ring
      _ = p₁ / S ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by rw [h_t1, mul_one]
  have h_lhs4 : t ^ (1 / ((m : ℝ) + 2)) *
      (p₂ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * t ^ (-1 / ((m : ℝ) + 1)) / S) ^
        (((m : ℝ) + 1) / ((m : ℝ) + 2)) = p₂ / S ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by
    rw [Real.div_rpow (by positivity) hS_pos.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hp2_pos.le, ← Real.rpow_mul ht0.le]
    have h_t2 : t ^ (1 / ((m : ℝ) + 2)) * t ^ (-1 / ((m : ℝ) + 1) * (((m : ℝ) + 1) / ((m : ℝ) + 2))) = 1 := by
      rw [← Real.rpow_add ht0]
      have : 1 / ((m : ℝ) + 2) + -1 / ((m : ℝ) + 1) * (((m : ℝ) + 1) / ((m : ℝ) + 2)) = 0 := by
        field_simp; ring
      rw [this, Real.rpow_zero]
    have h_p2' : ((m : ℝ) + 2) / ((m : ℝ) + 1) * (((m : ℝ) + 1) / ((m : ℝ) + 2)) = 1 := by field_simp
    rw [h_p2', Real.rpow_one]
    calc t ^ (1 / ((m : ℝ) + 2)) * (p₂ * t ^ (-1 / ((m : ℝ) + 1) * (((m : ℝ) + 1) / ((m : ℝ) + 2))) /
          S ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)))
        = p₂ * (t ^ (1 / ((m : ℝ) + 2)) * t ^ (-1 / ((m : ℝ) + 1) * (((m : ℝ) + 1) / ((m : ℝ) + 2)))) /
          S ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by ring
      _ = p₂ / S ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by rw [h_t2, mul_one]
  have h_step2_sum := add_le_add h_amgm3 h_amgm4
  rw [h_lhs3, h_lhs4, ← add_div, hp] at h_step2_sum
  have h_rhs2 : 1 / ((m : ℝ) + 2) * (1 - t) + ((m : ℝ) + 1) / ((m : ℝ) + 2) *
      (p₁ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * (1 - t) ^ (-1 / ((m : ℝ) + 1)) / S) +
      (1 / ((m : ℝ) + 2) * t + ((m : ℝ) + 1) / ((m : ℝ) + 2) *
      (p₂ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * t ^ (-1 / ((m : ℝ) + 1)) / S)) = 1 := by
    have hS1 : p₁ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * (1 - t) ^ (-1 / ((m : ℝ) + 1)) / S +
        p₂ ^ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * t ^ (-1 / ((m : ℝ) + 1)) / S = 1 := by
      rw [← add_div, div_self hS_pos.ne']
    have ht_sum : (1 - t) + t = 1 := by ring
    linear_combination (1 / ((m : ℝ) + 2)) * ht_sum + (((m : ℝ) + 1) / ((m : ℝ) + 2)) * hS1 + hwm2
  rw [h_rhs2, div_le_one (by positivity)] at h_step2_sum
  have h_one_le_S : 1 ≤ S := by
    by_contra h_lt
    push Not at h_lt
    have : S ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)) < 1 :=
      Real.rpow_lt_one hS_pos.le h_lt (by positivity)
    linarith
  have h_pow_m1 : (1 : ℝ) ≤ (A ^ ((m : ℝ) / ((m : ℝ) + 1)) * B ^ (1 / ((m : ℝ) + 1))) ^ ((m : ℝ) + 1) := by
    have h_le : 1 ≤ A ^ ((m : ℝ) / ((m : ℝ) + 1)) * B ^ (1 / ((m : ℝ) + 1)) :=
      le_trans h_one_le_S h_step1_sum
    have := Real.rpow_le_rpow zero_le_one h_le (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
    simpa using this
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hB_pos.le,
    div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity),
    Real.rpow_one, Real.rpow_natCast] at h_pow_m1
  exact h_pow_m1

/-- In `ℝ²`, `busemannNorm K x = (1 / 2) * gauge K (J x)` where `J` is `90°` rotation,
which is immediately subadditive. -/
private lemma busemannNorm_add_le_two (K : SymmetricConvexBody 2)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    busemannNorm K (x + y) ≤ busemannNorm K x + busemannNorm K y := by
  let J : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 ![-v 1, v 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c u => by ext i; fin_cases i <;> simp }
  have hJ_norm : ∀ v, ‖J v‖ = ‖v‖ := by
    intro v
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [J]; ring
  have hJ_orth : ∀ v, ⟪v, J v⟫ = 0 := by
    intro v
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [J]; ring
  have h_formula : ∀ v : EuclideanSpace ℝ (Fin 2),
      busemannNorm K v = (1 / 2) * gauge K.toSet (J v) := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp [busemannNorm, gauge_zero]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let e : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • J v
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), hJ_norm,
          inv_mul_cancel₀ hv_pos.ne']
      have he_mem : e ∈ (Submodule.span ℝ {v})ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        rw [real_inner_smul_left, real_inner_comm, hJ_orth v, mul_zero]
      have h_ortho : Orthonormal ℝ ![ (⟨e, he_mem⟩ : (Submodule.span ℝ {v})ᗮ) ] := by
        rw [orthonormal_iff_ite]
        intro i j; fin_cases i; fin_cases j
        simp [he_norm]
      have h_finrank : Module.finrank ℝ (Submodule.span ℝ {v})ᗮ = Fintype.card (Fin 1) := by
        simpa using finrank_orthog_span_singleton (by omega) hv
      let b : OrthonormalBasis (Fin 1) ℝ (Submodule.span ℝ {v})ᗮ :=
        (basisOfOrthonormalOfCardEqFinrank h_ortho h_finrank.symm).toOrthonormalBasis
          (by simpa [basisOfOrthonormalOfCardEqFinrank] using h_ortho)
      have hb0 : (b 0 : EuclideanSpace ℝ (Fin 2)) = e := by
        simp [b, basisOfOrthonormalOfCardEqFinrank]
      have h_sec : sectionVolume K v = 2 * K.radialFn e := by
        rw [sectionVolume_eq_of_onb (by omega) K hv b]
        unfold sectionVolumeOfONB
        let f : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
          (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
        have hf : MeasurePreserving f volume volume :=
          (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
        have h_pre : f ⁻¹' {w | (b.repr.symm w : EuclideanSpace ℝ (Fin 2)) ∈ K.toSet} =
            Set.Icc (-K.radialFn e) (K.radialFn e) := by
          ext r
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
          have h_repr : (b.repr.symm (f r) : EuclideanSpace ℝ (Fin 2)) = r • e := by
            have hf_eq : b.repr (r • b 0) = f r := by
              ext i; fin_cases i; simp [f, b.repr_self]
            rw [← hf_eq, b.repr.symm_apply_apply, Submodule.coe_smul, hb0]
          rw [h_repr]
          have he_ne : e ≠ 0 := by intro h; rw [h, norm_zero] at he_norm; norm_num at he_norm
          rcases le_total 0 r with hr | hr
          · rw [K.smul_mem_iff_le_radialFn he_ne hr]
            exact ⟨fun h => ⟨by linarith [K.radialFn_pos he_ne], h⟩, fun h => h.2⟩
          · have h_sym : r • e ∈ K.toSet ↔ (-r) • e ∈ K.toSet := by
              constructor
              · intro h; simpa using K.symm _ h
              · intro h; simpa using K.symm _ h
            rw [h_sym, K.smul_mem_iff_le_radialFn he_ne (neg_nonneg.mpr hr)]
            exact ⟨fun h => ⟨by linarith, by linarith [K.radialFn_pos he_ne]⟩, fun h => by linarith⟩
        have h_meas_s : MeasurableSet {w : EuclideanSpace ℝ (Fin 1) |
            (b.repr.symm w : EuclideanSpace ℝ (Fin 2)) ∈ K.toSet} :=
          K.isClosed.measurableSet.preimage (continuous_subtypeVal.comp b.repr.symm.continuous).measurable
        rw [← hf.measure_preimage h_meas_s.nullMeasurableSet, h_pre, Real.volume_Icc]
        have h_rad_pos : 0 < K.radialFn e :=
          K.radialFn_pos (by intro h; rw [h, norm_zero] at he_norm; norm_num at he_norm)
        rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ K.radialFn e - -K.radialFn e)]
        ring
      have he_ne : e ≠ 0 := by intro h; rw [h, norm_zero] at he_norm; norm_num at he_norm
      have hg_pos : 0 < gauge K.toSet e := (gauge_pos K.absorbent K.isVonNBounded).mpr he_ne
      simp only [busemannNorm, hv, ↓reduceIte, h_sec, SymmetricConvexBody.radialFn]
      have h_gauge_e : gauge K.toSet e = ‖v‖⁻¹ * gauge K.toSet (J v) := by
        rw [show e = ‖v‖⁻¹ • J v from rfl, K.gauge_smul, abs_of_nonneg (inv_nonneg.mpr hv_pos.le)]
      rw [h_gauge_e]
      field_simp [hv_pos.ne', hg_pos.ne']
  rw [h_formula (x + y), h_formula x, h_formula y, map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (K.gauge_add_le (J x) (J y)) (by norm_num)

/-! ### Higher-dimensional slicing, radial integration of `r^{n-1}`, and 2-plane reduction -/

section HigherDim

/-- The `(n - 2)`-dimensional slice of `K ∩ x⊥` at height `r` along `e ∈ x⊥ ∩ P`. -/
private def sliceSet {n m : ℕ} (K : SymmetricConvexBody n)
    (e : EuclideanSpace ℝ (Fin n)) {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (wBasis : OrthonormalBasis (Fin m) ℝ W) (r : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {ξ | r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n)) ∈ K.toSet}

private noncomputable def sliceVol {n m : ℕ} (K : SymmetricConvexBody n)
    (e : EuclideanSpace ℝ (Fin n)) {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (wBasis : OrthonormalBasis (Fin m) ℝ W) (r : ℝ) : ℝ :=
  (volume (sliceSet K e wBasis r)).toReal

private lemma sliceSet_isCompact {n m : ℕ} (K : SymmetricConvexBody n)
    (e : EuclideanSpace ℝ (Fin n)) {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (wBasis : OrthonormalBasis (Fin m) ℝ W) (r : ℝ) :
    IsCompact (sliceSet K e wBasis r) := by
  have h_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin m) =>
      r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))) :=
    continuous_const.add (continuous_subtypeVal.comp wBasis.repr.symm.continuous)
  have h_closed : IsClosed (sliceSet K e wBasis r) := K.isClosed.preimage h_cont
  obtain ⟨R, hR⟩ := K.bounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have h_bdd : sliceSet K e wBasis r ⊆ Metric.closedBall 0 (R + |r| * ‖e‖) := by
    intro ξ hξ
    have h1 : ‖r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hξ
    have h2 : ‖(wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ ≤ R + ‖r • e‖ := by
      calc ‖(wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖
          = ‖(r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))) - r • e‖ := by simp
        _ ≤ ‖r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ + ‖r • e‖ := norm_sub_le _ _
        _ ≤ R + ‖r • e‖ := by linarith
    have h3 : ‖(wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ = ‖ξ‖ :=
      wBasis.repr.symm.norm_map ξ
    rw [Metric.mem_closedBall, dist_zero_right, ← h3]
    simpa [norm_smul, Real.norm_eq_abs] using h2
  exact (isCompact_closedBall 0 (R + |r| * ‖e‖)).of_isClosed_subset h_closed h_bdd

private lemma sliceSet_convex {n m : ℕ} (K : SymmetricConvexBody n)
    (e : EuclideanSpace ℝ (Fin n)) {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (wBasis : OrthonormalBasis (Fin m) ℝ W) (r : ℝ) :
    Convex ℝ (sliceSet K e wBasis r) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab
  simp only [sliceSet, Set.mem_ofPred_eq] at hξ₁ hξ₂ ⊢
  have h_eq : r • e + (wBasis.repr.symm (a • ξ₁ + b • ξ₂) : EuclideanSpace ℝ (Fin n)) =
      a • (r • e + (wBasis.repr.symm ξ₁ : EuclideanSpace ℝ (Fin n))) +
      b • (r • e + (wBasis.repr.symm ξ₂ : EuclideanSpace ℝ (Fin n))) := by
    simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
    calc r • e + (a • (wBasis.repr.symm ξ₁ : EuclideanSpace ℝ (Fin n)) +
          b • (wBasis.repr.symm ξ₂ : EuclideanSpace ℝ (Fin n)))
        = (a + b) • (r • e) + (a • (wBasis.repr.symm ξ₁ : EuclideanSpace ℝ (Fin n)) +
          b • (wBasis.repr.symm ξ₂ : EuclideanSpace ℝ (Fin n))) := by rw [hab, one_smul]
      _ = (a • (r • e) + a • (wBasis.repr.symm ξ₁ : EuclideanSpace ℝ (Fin n))) +
          (b • (r • e) + b • (wBasis.repr.symm ξ₂ : EuclideanSpace ℝ (Fin n))) := by
        rw [add_smul]; abel
      _ = _ := by rw [← smul_add, ← smul_add]
  rw [h_eq]
  exact K.convex hξ₁ hξ₂ ha hb hab

private lemma sliceVol_neg {n m : ℕ} (K : SymmetricConvexBody n)
    (e : EuclideanSpace ℝ (Fin n)) {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (wBasis : OrthonormalBasis (Fin m) ℝ W) (r : ℝ) :
    sliceVol K e wBasis (-r) = sliceVol K e wBasis r := by
  unfold sliceVol
  have h_mp : MeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin m) => -ξ) volume volume :=
    Measure.measurePreserving_neg volume
  have h_pre : (fun ξ : EuclideanSpace ℝ (Fin m) => -ξ) ⁻¹' sliceSet K e wBasis r =
      sliceSet K e wBasis (-r) := by
    ext ξ
    simp only [Set.mem_preimage, sliceSet, Set.mem_ofPred_eq, map_neg, Submodule.coe_neg, neg_smul]
    constructor
    · intro h; convert K.symm _ h using 1; abel
    · intro h; convert K.symm _ h using 1; abel
  rw [← h_pre, h_mp.measure_preimage (sliceSet_isCompact K e wBasis r).measurableSet.nullMeasurableSet]

/-- Slicing formula: `sectionVolume K x = 2 * ∫ r in Set.Ioi 0, sliceVol K e wBasis r`. -/
private lemma sectionVolume_eq_slice_integral {n m : ℕ} (hn : 3 ≤ n) (hm : m = n - 2)
    (K : SymmetricConvexBody n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (e : EuclideanSpace ℝ (Fin n)) (he_norm : ‖e‖ = 1) (he_orth : ⟪x, e⟫ = 0)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hW_x : ∀ w ∈ W, ⟪x, w⟫ = 0) (hW_e : ∀ w ∈ W, ⟪e, w⟫ = 0)
    (wBasis : OrthonormalBasis (Fin m) ℝ W) :
    sectionVolume K x = 2 * ∫ r in Set.Ioi (0 : ℝ), sliceVol K e wBasis r := by
  have hm1 : n - 1 = m + 1 := by omega
  have he_mem : e ∈ (Submodule.span ℝ {x})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact he_orth
  have hw_mem : ∀ i : Fin m, (wBasis i : EuclideanSpace ℝ (Fin n)) ∈ (Submodule.span ℝ {x})ᗮ := by
    intro i; rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact hW_x _ (wBasis i).2
  let f : Fin (m + 1) → (Submodule.span ℝ {x})ᗮ :=
    Fin.cases ⟨e, he_mem⟩ (fun i => ⟨wBasis i, hw_mem i⟩)
  have hf_ortho : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [f, he_norm]
      | succ j' => exact hW_e _ (wBasis j').2
    | succ i' =>
      induction j using Fin.cases with
      | zero => simp [f, real_inner_comm, hW_e _ (wBasis i').2]
      | succ j' =>
        have h_in : ⟪(wBasis i' : EuclideanSpace ℝ (Fin n)), (wBasis j' : EuclideanSpace ℝ (Fin n))⟫ =
            if i' = j' then 1 else 0 := by
          simpa using (orthonormal_iff_ite.mp wBasis.orthonormal i' j')
        simpa [f] using h_in
  have h_finrank : Module.finrank ℝ (Submodule.span ℝ {x})ᗮ = Fintype.card (Fin (m + 1)) := by
    rw [Fintype.card_fin, ← hm1]; exact finrank_orthog_span_singleton (by omega) hx
  let b : OrthonormalBasis (Fin (m + 1)) ℝ (Submodule.span ℝ {x})ᗮ :=
    (basisOfOrthonormalOfCardEqFinrank hf_ortho h_finrank.symm).toOrthonormalBasis
      (by simpa [basisOfOrthonormalOfCardEqFinrank] using hf_ortho)
  let b' : OrthonormalBasis (Fin (n - 1)) ℝ (Submodule.span ℝ {x})ᗮ := b.reindex (finCongr hm1.symm)
  rw [sectionVolume_eq_of_onb (by omega) K hx b']
  unfold sectionVolumeOfONB
  let e_fin : (Fin (m + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
  let e_split : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  let e_w : (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin m) := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  -- Wait: use `b` directly via `sectionVolumeOfONB` on `b`? Let's just use `b'` with `finCongr`!
  let Ψ := ((MeasurableEquiv.refl ℝ).prodCongr e_w.symm).trans (e_split.symm.trans e_fin)
  have h_mp_Φ : MeasurePreserving Ψ volume volume := by
    have mp1 : MeasurePreserving e_fin volume volume := PiLp.volume_preserving_toLp (Fin (m + 1))
    have mp2 : MeasurePreserving e_split volume volume := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have mp3 : MeasurePreserving e_w volume volume := PiLp.volume_preserving_toLp (Fin m)
    exact mp1.comp (mp2.symm.comp (MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ)) mp3.symm))
  -- Relate `b'` to `b` via `LinearIsometryEquiv`!
  let ψ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    b.repr.symm.trans (b'.repr)
  have h_mp_ψ : MeasurePreserving ψ volume volume := ψ.measurePreserving
  have h_pre_ψ : ψ ⁻¹' {v | (b'.repr.symm v : EuclideanSpace ℝ (Fin n)) ∈ K.toSet} =
      {v | (b.repr.symm v : EuclideanSpace ℝ (Fin n)) ∈ K.toSet} := by
    ext v; simp [ψ]
  have h_meas_b' : MeasurableSet {v : EuclideanSpace ℝ (Fin (n - 1)) |
      (b'.repr.symm v : EuclideanSpace ℝ (Fin n)) ∈ K.toSet} :=
    K.isClosed.measurableSet.preimage (continuous_subtypeVal.comp b'.repr.symm.continuous).measurable
  rw [← h_mp_ψ.measure_preimage h_meas_b'.nullMeasurableSet, h_pre_ψ]
  have h_meas_b : MeasurableSet {v : EuclideanSpace ℝ (Fin (m + 1)) |
      (b.repr.symm v : EuclideanSpace ℝ (Fin n)) ∈ K.toSet} :=
    K.isClosed.measurableSet.preimage (continuous_subtypeVal.comp b.repr.symm.continuous).measurable
  have h_pre_Ψ : Ψ ⁻¹' {v | (b.repr.symm v : EuclideanSpace ℝ (Fin n)) ∈ K.toSet} =
      {p : ℝ × EuclideanSpace ℝ (Fin m) | p.2 ∈ sliceSet K e wBasis p.1} := by
    ext ⟨r, ξ⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sliceSet]
    have h_eq : (b.repr.symm (Ψ (r, ξ)) : EuclideanSpace ℝ (Fin n)) =
        r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n)) := by
      have h_b0 : (b 0 : EuclideanSpace ℝ (Fin n)) = e := by
        simp [b, f, basisOfOrthonormalOfCardEqFinrank]
      have h_bsucc : ∀ i : Fin m, (b i.succ : EuclideanSpace ℝ (Fin n)) = wBasis i := by
        intro i; simp [b, f, basisOfOrthonormalOfCardEqFinrank]
      have h_coord0 : (Ψ (r, ξ)) 0 = r := rfl
      have h_coord_succ : ∀ i : Fin m, (Ψ (r, ξ)) i.succ = ξ i := by
        intro i
        change (Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) 0 r ξ.ofLp) ((0 : Fin (m + 1)).succAbove i) = ξ i
        rw [Fin.insertNth_apply_succAbove]
      have h_sum : b.repr.symm (Ψ (r, ξ)) = r • b 0 + ∑ i : Fin m, ξ i • b i.succ := by
        rw [b.repr.symm_apply_eq]
        ext j
        induction j using Fin.cases with
        | zero =>
          simp [h_coord0, map_add, map_smul, b.repr_self]
        | succ j' =>
          simp [h_coord_succ, map_add, map_smul, map_sum, b.repr_self, Pi.single_apply]
      rw [h_sum]
      simp only [Submodule.coe_add, Submodule.coe_smul, h_b0]
      congr 1
      have h_wsum : wBasis.repr.symm ξ = ∑ i : Fin m, ξ i • wBasis i := by
        rw [wBasis.repr.symm_apply_eq]
        ext j
        simp [map_sum, map_smul, wBasis.repr_self, Pi.single_apply]
      rw [h_wsum, Submodule.coe_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [h_bsucc i]
    rw [h_eq]
  rw [← h_mp_Φ.measure_preimage h_meas_b.nullMeasurableSet, h_pre_Ψ]
  -- Now compute `(volume {p : ℝ × EuclideanSpace ℝ (Fin m) | p.2 ∈ sliceSet K e wBasis p.1}).toReal` via Fubini!
  let S := {p : ℝ × EuclideanSpace ℝ (Fin m) | p.2 ∈ sliceSet K e wBasis p.1}
  have hS_meas : MeasurableSet S := by
    dsimp [S]; rw [← h_pre_Ψ]; exact h_meas_b.preimage h_mp_Φ.measurable
  have hS_fin : volume S ≠ ⊤ := by
    dsimp [S]
    rw [← h_pre_Ψ, h_mp_Φ.measure_preimage h_meas_b.nullMeasurableSet]
    obtain ⟨R, hR⟩ := K.bounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have h_sub : {v : EuclideanSpace ℝ (Fin (m + 1)) |
        (b.repr.symm v : EuclideanSpace ℝ (Fin n)) ∈ K.toSet} ⊆ Metric.closedBall 0 R := by
      intro v hv
      have h1 : ‖(b.repr.symm v : EuclideanSpace ℝ (Fin n))‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hv
      have h_norm : ‖(b.repr.symm v : EuclideanSpace ℝ (Fin n))‖ = ‖v‖ := b.repr.symm.norm_map v
      simpa [Metric.mem_closedBall, dist_zero_right, h_norm] using h1
    exact ((measure_mono h_sub).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have h_int_S : Integrable (S.indicator (1 : ℝ × EuclideanSpace ℝ (Fin m) → ℝ)) :=
    (integrable_indicator_iff hS_meas).mpr (integrableOn_const (C := (1 : ℝ)) (hs := hS_fin))
  rw [← Measure.real_def, ← integral_indicator_one hS_meas, Measure.volume_eq_prod,
    integral_prod _ (by simpa [← Measure.volume_eq_prod] using h_int_S)]
  have h_inner : ∀ r : ℝ, (∫ ξ : EuclideanSpace ℝ (Fin m),
      S.indicator (1 : ℝ × EuclideanSpace ℝ (Fin m) → ℝ) (r, ξ)) = sliceVol K e wBasis r := by
    intro r
    have h_ind : (fun ξ : EuclideanSpace ℝ (Fin m) =>
        S.indicator (1 : ℝ × EuclideanSpace ℝ (Fin m) → ℝ) (r, ξ)) =
        (sliceSet K e wBasis r).indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) := by
      ext ξ; simp [S, Set.indicator, sliceSet]
    rw [h_ind, integral_indicator_one (sliceSet_isCompact K e wBasis r).measurableSet, Measure.real_def]
    rfl
  simp_rw [h_inner]
  -- Split `∫ r : ℝ, sliceVol K e wBasis r` into `Iic 0` and `Ioi 0`
  have h_int_v : Integrable (sliceVol K e wBasis) := by
    have h1 : Integrable (fun r => ∫ ξ : EuclideanSpace ℝ (Fin m),
        S.indicator (1 : ℝ × EuclideanSpace ℝ (Fin m) → ℝ) (r, ξ)) := by
      have h_int_S' : Integrable (S.indicator (1 : ℝ × EuclideanSpace ℝ (Fin m) → ℝ))
          ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) := by
        simpa [← Measure.volume_eq_prod] using h_int_S
      exact h_int_S'.integral_prod_left
    exact h1.congr (Filter.Eventually.of_forall h_inner)
  rw [← integral_add_compl measurableSet_Ioi h_int_v]
  have h_compl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
  rw [h_compl]
  have h_neg_int : ∫ r in Set.Iic (0 : ℝ), sliceVol K e wBasis r =
      ∫ r in Set.Ioi (0 : ℝ), sliceVol K e wBasis r := by
    have h_lhs : ∫ r in Set.Iic (0 : ℝ), sliceVol K e wBasis r =
        ∫ r in Set.Iic (0 : ℝ), sliceVol K e wBasis (-r) := by
      refine setIntegral_congr_fun measurableSet_Iic fun r _ => (sliceVol_neg K e wBasis r).symm
    rw [h_lhs, integral_comp_neg_Iic 0 (sliceVol K e wBasis), neg_zero]
  rw [h_neg_int, two_mul]

/-- Radial integration formula in terms of `r^{n-1}` over `W = (span {x, y})ᗮ`. -/
private theorem sectionVolume_radial_formula {n m : ℕ} (hn : 3 ≤ n) (hm : m = n - 2)
    (K : SymmetricConvexBody n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (e : EuclideanSpace ℝ (Fin n)) (he_norm : ‖e‖ = 1) (he_orth : ⟪x, e⟫ = 0)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hW_x : ∀ w ∈ W, ⟪x, w⟫ = 0) (hW_e : ∀ w ∈ W, ⟪e, w⟫ = 0)
    (wBasis : OrthonormalBasis (Fin m) ℝ W) :
    sectionVolume K x = (2 / ((n : ℝ) - 1)) *
      ∫ η : EuclideanSpace ℝ (Fin m),
        (K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))) ^ (n - 1) := by
  rw [sectionVolume_eq_slice_integral hn hm K hx e he_norm he_orth hW_x hW_e wBasis]
  have hm_eq : (n : ℝ) - 1 = (m : ℝ) + 1 := by
    have : n = m + 2 := by omega
    rw [this]; push_cast; ring
  have h_pow_eq : n - 1 = m + 1 := by omega
  rw [hm_eq, h_pow_eq]
  -- Express `sliceVol K e wBasis r` for `r > 0` by scaling `ξ = r • η`.
  have h_slice_scale : ∀ r : ℝ, 0 < r →
      sliceVol K e wBasis r = r ^ m *
        ∫ η : EuclideanSpace ℝ (Fin m),
          (if r ≤ K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n))) then (1 : ℝ) else 0) := by
    intro r hr
    unfold sliceVol
    let T_r : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun η => r • η
    have h_pre : T_r ⁻¹' sliceSet K e wBasis r =
        {η : EuclideanSpace ℝ (Fin m) | r ≤ K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))} := by
      ext η
      simp only [Set.mem_preimage, sliceSet, Set.mem_ofPred_eq, T_r, map_smul, Submodule.coe_smul]
      have h_eq : r • e + r • (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)) =
          r • (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n))) := by rw [smul_add]
      rw [h_eq]
      have h_ne : e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
        intro h_zero
        have h_in : ⟪e, e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n))⟫ = 0 := by rw [h_zero, inner_zero_right]
        rw [inner_add_right, real_inner_self_eq_norm_sq, he_norm, one_pow,
          hW_e _ (wBasis.repr.symm η).2, add_zero] at h_in
        norm_num at h_in
      exact K.smul_mem_iff_le_radialFn h_ne hr.le
    have h_smul_vol : volume (T_r ⁻¹' sliceSet K e wBasis r) =
        ENNReal.ofReal (r⁻¹ ^ m) * volume (sliceSet K e wBasis r) := by
      have h_eq_pre : T_r ⁻¹' sliceSet K e wBasis r = r⁻¹ • sliceSet K e wBasis r := by
        ext η
        simp only [Set.mem_preimage, Set.mem_smul_set, T_r]
        constructor
        · intro h; exact ⟨r • η, h, by simp [hr.ne']⟩
        · rintro ⟨ξ, hξ, rfl⟩; simpa [hr.ne'] using hξ
      rw [h_eq_pre, Measure.addHaar_smul volume r⁻¹ (sliceSet K e wBasis r)]
      simp only [finrank_euclideanSpace_fin, inv_pow]
      rw [abs_of_pos (inv_pos.mpr (pow_pos hr m)), ENNReal.ofReal_inv_of_pos (pow_pos hr m)]
    have h_vol_r : (volume (sliceSet K e wBasis r)).toReal =
        r ^ m * (volume (T_r ⁻¹' sliceSet K e wBasis r)).toReal := by
      rw [h_smul_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), inv_pow]
      have hr_pow_ne : r ^ m ≠ 0 := (pow_pos hr m).ne'
      field_simp
    rw [h_vol_r, h_pre]
    congr 1
    have h_meas_eta : MeasurableSet {η : EuclideanSpace ℝ (Fin m) |
        r ≤ K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))} := by
      rw [← h_pre]
      exact (sliceSet_isCompact K e wBasis r).measurableSet.preimage
        (continuous_const_smul r).measurable
    rw [← Measure.real_def, ← integral_indicator_one h_meas_eta]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    simp [Set.indicator]
  -- Use `lintegral` Tonelli to swap `∫⁻ r in Ioi 0` and `∫⁻ η`!
  have h_cont_rad : Continuous (fun η : EuclideanSpace ℝ (Fin m) =>
      K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))) := by
    have h_cont_g : Continuous (fun η : EuclideanSpace ℝ (Fin m) =>
        gauge K.toSet (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))) := by
      have h_lip : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin n), gauge K.toSet u ≤ C * ‖u‖ := by
        obtain ⟨r0, hr0, hr0_sub⟩ := Metric.mem_nhds_iff.mp K.mem_nhds_zero
        refine ⟨2 / r0, fun u => ?_⟩
        by_cases hu : u = 0
        · subst hu; simp [gauge_zero]
        · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
          have h_in : (r0 / (2 * ‖u‖)) • u ∈ K.toSet := by
            apply hr0_sub
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
            calc |r0 / (2 * ‖u‖)| * ‖u‖ = (r0 / (2 * ‖u‖)) * ‖u‖ := by rw [abs_of_pos (by positivity)]
              _ = r0 / 2 := by field_simp
              _ < r0 := by linarith
          have hg := gauge_le_of_mem (s := K.toSet) (by positivity : 0 ≤ (2 * ‖u‖ / r0))
            (by rw [Set.mem_smul_set]; exact ⟨(r0 / (2 * ‖u‖)) • u, h_in, by
              rw [smul_smul, show (2 * ‖u‖ / r0) * (r0 / (2 * ‖u‖)) = 1 by field_simp, one_smul]⟩)
          calc gauge K.toSet u ≤ 2 * ‖u‖ / r0 := hg
            _ = (2 / r0) * ‖u‖ := by ring
      obtain ⟨C, hC⟩ := h_lip
      rw [Metric.continuous_iff]
      intro η ε hε
      refine ⟨ε / (max C 1), by positivity, fun η' hη' => ?_⟩
      let u := e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n))
      let v := e + (wBasis.repr.symm η' : EuclideanSpace ℝ (Fin n))
      have h_diff1 : gauge K.toSet v - gauge K.toSet u ≤ gauge K.toSet (v - u) := by
        have := K.gauge_add_le u (v - u)
        rw [add_sub_cancel] at this; linarith
      have h_diff2 : gauge K.toSet u - gauge K.toSet v ≤ gauge K.toSet (u - v) := by
        have := K.gauge_add_le v (u - v)
        rw [add_sub_cancel] at this; linarith
      have h_sym_uv : gauge K.toSet (u - v) = gauge K.toSet (v - u) := by
        rw [← neg_sub v u, gauge_neg K.symm (v - u)]
      have h_norm_uv : ‖u - v‖ = ‖η - η'‖ := by
        have : u - v = (wBasis.repr.symm (η - η') : EuclideanSpace ℝ (Fin n)) := by
          simp [u, v, map_sub]
        rw [this]; exact wBasis.repr.symm.norm_map _
      have h_le : |gauge K.toSet v - gauge K.toSet u| ≤ C * ‖η' - η‖ := by
        rw [abs_le]
        have hC_uv : gauge K.toSet (v - u) ≤ C * ‖η' - η‖ := by
          calc gauge K.toSet (v - u) ≤ C * ‖v - u‖ := hC (v - u)
            _ = C * ‖u - v‖ := by rw [norm_sub_rev]
            _ = C * ‖η' - η‖ := by rw [h_norm_uv, norm_sub_rev]
        constructor <;> linarith
      have h_lt : C * ‖η' - η‖ < ε := by
        have h1 : ‖η' - η‖ < ε / max C 1 := by simpa [dist_eq_norm] using hη'
        calc C * ‖η' - η‖ ≤ max C 1 * ‖η' - η‖ := mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _)
          _ < max C 1 * (ε / max C 1) := mul_lt_mul_of_pos_left h1 (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
      exact lt_of_le_of_lt h_le h_lt
    refine h_cont_g.inv₀ fun η => ?_
    have h_ne : e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
      intro h_zero
      have h_in : ⟪e, e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n))⟫ = 0 := by rw [h_zero, inner_zero_right]
      rw [inner_add_right, real_inner_self_eq_norm_sq, he_norm, one_pow,
        hW_e _ (wBasis.repr.symm η).2, add_zero] at h_in
      norm_num at h_in
    exact ((gauge_pos K.absorbent K.isVonNBounded).mpr h_ne).ne'
  let F : ℝ × EuclideanSpace ℝ (Fin m) → ENNReal := fun p =>
    if p.1 ≤ K.radialFn (e + (wBasis.repr.symm p.2 : EuclideanSpace ℝ (Fin n))) then
      ENNReal.ofReal (p.1 ^ m) else 0
  have hF_meas : Measurable F := by
    have h_meas_set : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin m) |
        p.1 ≤ K.radialFn (e + (wBasis.repr.symm p.2 : EuclideanSpace ℝ (Fin n)))} :=
      measurableSet_le measurable_fst (h_cont_rad.measurable.comp measurable_snd)
    exact Measurable.ite h_meas_set (ENNReal.continuous_ofReal.measurable.comp (measurable_fst.pow_const m))
      measurable_const
  have h_lin_slice : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (sliceVol K e wBasis r) = ∫⁻ η : EuclideanSpace ℝ (Fin m), F (r, η) := by
    intro r hr
    rw [h_slice_scale r hr]
    have h_int_eta : Integrable (fun η : EuclideanSpace ℝ (Fin m) =>
        if r ≤ K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n))) then (1 : ℝ) else 0) := by
      have h_meas_s : MeasurableSet {η : EuclideanSpace ℝ (Fin m) |
          r ≤ K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))} :=
        measurableSet_le measurable_const h_cont_rad.measurable
      have h_fin_s : volume {η : EuclideanSpace ℝ (Fin m) |
          r ≤ K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))} ≠ ⊤ := by
        obtain ⟨R, hR⟩ := K.bounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
        have h_sub : {η : EuclideanSpace ℝ (Fin m) |
            r ≤ K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))} ⊆
            Metric.closedBall 0 (R / r) := by
          intro η hη
          have h_ne : e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
            intro h_zero
            have h_in : ⟪e, e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n))⟫ = 0 := by rw [h_zero, inner_zero_right]
            rw [inner_add_right, real_inner_self_eq_norm_sq, he_norm, one_pow,
              hW_e _ (wBasis.repr.symm η).2, add_zero] at h_in
            norm_num at h_in
          have h_mem : r • (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n))) ∈ K.toSet :=
            (K.smul_mem_iff_le_radialFn h_ne hr.le).mpr hη
          have h_norm : ‖r • (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hR h_mem
          have h_wnorm : ‖(wBasis.repr.symm η : EuclideanSpace ℝ (Fin n))‖ = ‖η‖ := wBasis.repr.symm.norm_map η
          have h_sq : ‖e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 + ‖η‖ ^ 2 := by
            rw [norm_add_sq_real, he_norm, one_pow, hW_e _ (wBasis.repr.symm η).2, h_wnorm]; ring
          have h_ge_eta : ‖η‖ ≤ ‖e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n))‖ := by
            rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h_sq]; nlinarith
          rw [norm_smul, Real.norm_of_nonneg hr.le] at h_norm
          rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hr, mul_comm]
          exact (mul_le_mul_of_nonneg_left h_ge_eta hr.le).trans h_norm
        exact ((measure_mono h_sub).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
      have h_ic := (integrable_indicator_iff h_meas_s).mpr (integrableOn_const (C := (1 : ℝ)) (hs := h_fin_s))
      refine h_ic.congr (Filter.Eventually.of_forall fun η => ?_)
      simp [Set.indicator]
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      (h_int_eta.const_mul (r ^ m)) (Filter.Eventually.of_forall fun η => by
        dsimp; split_ifs <;> positivity)]
    refine lintegral_congr fun η => ?_
    dsimp [F]
    split_ifs <;> simp [mul_one, mul_zero]
  -- Now relate `2 * ∫ r in Ioi 0, sliceVol` to `lintegral` and swap!
  have h_int_v : IntegrableOn (sliceVol K e wBasis) (Set.Ioi 0) := by
    -- `sliceVol` is supported on `(0, R]` and bounded by `sliceVol 0`? Actually bounded by `volume (closedBall 0 R)`.
    obtain ⟨R, hR⟩ := K.bounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have h_supp : ∀ r : ℝ, 0 < r → R < r → sliceVol K e wBasis r = 0 := by
      intro r hr hrR
      have h_empty : sliceSet K e wBasis r = ∅ := by
        ext ξ
        simp only [sliceSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hξ
        have h_norm : ‖r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hξ
        have h_wnorm : ‖(wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ = ‖ξ‖ := wBasis.repr.symm.norm_map ξ
        have h_sq : ‖r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ ^ 2 = r ^ 2 + ‖ξ‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hr.le, he_norm, mul_one,
            real_inner_smul_left, hW_e _ (wBasis.repr.symm ξ).2, mul_zero, h_wnorm]; ring
        have h_le : r ≤ ‖r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ := by
          rw [← sq_le_sq₀ hr.le (norm_nonneg _), h_sq]; nlinarith [sq_nonneg ‖ξ‖]
        linarith
      simp [sliceVol, h_empty]
    have h_bdd : ∀ r : ℝ, 0 < r → sliceVol K e wBasis r ≤ (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (max R 0))).toReal := by
      intro r _
      unfold sliceVol
      refine ENNReal.toReal_mono (isCompact_closedBall _ _).measure_lt_top.ne (measure_mono fun ξ hξ => ?_)
      have h_norm : ‖r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hξ
      have h_wnorm : ‖(wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ = ‖ξ‖ := wBasis.repr.symm.norm_map ξ
      have h_sq : ‖r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ ^ 2 = r ^ 2 + ‖ξ‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he_norm, mul_one, sq_abs,
          real_inner_smul_left, hW_e _ (wBasis.repr.symm ξ).2, mul_zero, h_wnorm]; ring
      have h_le : ‖ξ‖ ≤ ‖r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h_sq]; nlinarith [sq_nonneg r]
      simpa [Metric.mem_closedBall, dist_zero_right] using h_le.trans (h_norm.trans (le_max_left R 0))
    have h_meas_v : AEStronglyMeasurable (sliceVol K e wBasis) (volume.restrict (Set.Ioi 0)) := by
      -- Since `sliceVol = (∫⁻ η, F (r, η)).toReal` on `Ioi 0`, it is measurable!
      have h_eq_ae : ∀ᵐ r ∂(volume.restrict (Set.Ioi 0)),
          sliceVol K e wBasis r = (∫⁻ η : EuclideanSpace ℝ (Fin m), F (r, η)).toReal := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        rw [← h_lin_slice r hr, ENNReal.toReal_ofReal (by unfold sliceVol; exact ENNReal.toReal_nonneg)]
      refine AEStronglyMeasurable.congr ?_ (Filter.EventuallyEq.symm h_eq_ae)
      exact (ENNReal.measurable_toReal.comp (hF_meas.lintegral_prod_right')).aestronglyMeasurable
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ max R 1), integrableOn_union]
    constructor
    · refine (integrableOn_const (C := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (max R 0))).toReal)
        (hs := Real.volume_Ioc.trans_lt ENNReal.ofReal_lt_top |>.ne)).mono'
        (h_meas_v.mono_set Set.Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (by unfold sliceVol; exact ENNReal.toReal_nonneg)]
      exact h_bdd r hr.1
    · refine (integrableOn_zero.congr_fun (fun r hr => (h_supp r (by
        have h_pos : (0 : ℝ) < max R 1 := by positivity
        exact lt_trans h_pos hr) (by
        have : R ≤ max R 1 := le_max_left R 1
        exact lt_of_le_of_lt this hr)).symm) measurableSet_Ioi)
  have h_eq_lin : ENNReal.ofReal (∫ r in Set.Ioi (0 : ℝ), sliceVol K e wBasis r) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ η : EuclideanSpace ℝ (Fin m), F (r, η) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_int_v
      (Filter.Eventually.of_forall fun r => by unfold sliceVol; exact ENNReal.toReal_nonneg)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    exact h_lin_slice r hr
  have h_swap : (∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ η : EuclideanSpace ℝ (Fin m), F (r, η)) =
      ∫⁻ η : EuclideanSpace ℝ (Fin m), ∫⁻ r in Set.Ioi (0 : ℝ), F (r, η) := by
    exact lintegral_lintegral_swap hF_meas.aemeasurable
  have h_inner_lin : ∀ η : EuclideanSpace ℝ (Fin m),
      (∫⁻ r in Set.Ioi (0 : ℝ), F (r, η)) =
        ENNReal.ofReal ((K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))) ^ (m + 1) /
          ((m : ℝ) + 1)) := by
    intro η
    let T := K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))
    have hT_pos : 0 < T := K.radialFn_pos (by
      intro h_zero
      have h_in : ⟪e, e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n))⟫ = 0 := by rw [h_zero, inner_zero_right]
      rw [inner_add_right, real_inner_self_eq_norm_sq, he_norm, one_pow,
        hW_e _ (wBasis.repr.symm η).2, add_zero] at h_in
      norm_num at h_in)
    have h_eq_set : (∫⁻ r in Set.Ioi (0 : ℝ), F (r, η)) =
        ∫⁻ r in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (r ^ m) := by
      have h_ind1 : (∫⁻ r in Set.Ioi (0 : ℝ), F (r, η)) =
          ∫⁻ r, (Set.Ioc (0 : ℝ) T).indicator (fun r => ENNReal.ofReal (r ^ m)) r := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun r => ?_
        dsimp [F]
        by_cases hr0 : 0 < r <;> by_cases hrT : r ≤ T <;> simp [hr0, hrT, T]
      rw [h_ind1, lintegral_indicator measurableSet_Ioc]
    rw [h_eq_set, ← ofReal_integral_eq_lintegral_ofReal
      ((continuous_pow m).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => pow_nonneg hr.1.le m)]
    congr 1
    rw [← intervalIntegral.integral_of_le hT_pos.le, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
  simp_rw [h_inner_lin] at h_swap
  rw [h_swap] at h_eq_lin
  have h_fin_rad : (∫⁻ η : EuclideanSpace ℝ (Fin m),
      ENNReal.ofReal ((K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))) ^ (m + 1) /
        ((m : ℝ) + 1))) ≠ ⊤ := by
    rw [← h_eq_lin]; exact ENNReal.ofReal_ne_top
  have h_rad_nonneg : ∀ η : EuclideanSpace ℝ (Fin m),
      0 ≤ (K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))) ^ (m + 1) / ((m : ℝ) + 1) :=
    fun η => div_nonneg (pow_nonneg (inv_nonneg.mpr (gauge_nonneg _)) _) (by positivity)
  have h_int_rad : Integrable (fun η : EuclideanSpace ℝ (Fin m) =>
      (K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))) ^ (m + 1) / ((m : ℝ) + 1)) := by
    refine ⟨((h_cont_rad.pow (m + 1)).div_const _).aestronglyMeasurable, ?_⟩
    change ∫⁻ η : EuclideanSpace ℝ (Fin m),
      ‖(K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))) ^ (m + 1) / ((m : ℝ) + 1)‖ₑ < ⊤
    simp_rw [Real.eNorm_of_nonneg (h_rad_nonneg _)]
    exact h_fin_rad.lt_top
  have h_ofReal_rad : ENNReal.ofReal (∫ η : EuclideanSpace ℝ (Fin m),
      (K.radialFn (e + (wBasis.repr.symm η : EuclideanSpace ℝ (Fin n)))) ^ (m + 1) / ((m : ℝ) + 1)) =
      ENNReal.ofReal (∫ r in Set.Ioi (0 : ℝ), sliceVol K e wBasis r) := by
    rw [h_eq_lin, ofReal_integral_eq_lintegral_ofReal h_int_rad
      (Filter.Eventually.of_forall h_rad_nonneg)]
  have h_eq_real := congr_arg ENNReal.toReal h_ofReal_rad
  rw [ENNReal.toReal_ofReal (integral_nonneg h_rad_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun r _ => by
      unfold sliceVol; exact ENNReal.toReal_nonneg)] at h_eq_real
  rw [← h_eq_real, integral_div]
  ring

/-! ### Brunn-Minkowski on slices and the 2-plane Busemann inequality -/

private lemma sliceSet_nonempty_convex_comb {n m : ℕ} (K : SymmetricConvexBody n)
    (e₁ e₂ e₃ : EuclideanSpace ℝ (Fin n))
    {lam₁ lam₂ r₁ r₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (he₃ : e₃ = lam₁ • e₁ + lam₂ • e₂)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (wBasis : OrthonormalBasis (Fin m) ℝ W) :
    let r₃ := (lam₁ / r₁ + lam₂ / r₂)⁻¹
    let θ := (lam₂ * r₁) / (lam₁ * r₂ + lam₂ * r₁)
    (1 - θ) • sliceSet K e₁ wBasis r₁ + θ • sliceSet K e₂ wBasis r₂ ⊆ sliceSet K e₃ wBasis r₃ := by
  intro r₃ θ
  rintro _ ⟨_, ⟨ξ₁, hξ₁, rfl⟩, _, ⟨ξ₂, hξ₂, rfl⟩, rfl⟩
  have hden_pos : 0 < lam₁ * r₂ + lam₂ * r₁ := by positivity
  have h1θ : 1 - θ = (lam₁ * r₂) / (lam₁ * r₂ + lam₂ * r₁) := by
    dsimp [θ]; field_simp; ring
  have hr₃ : r₃ = (r₁ * r₂) / (lam₁ * r₂ + lam₂ * r₁) := by
    dsimp [r₃]; field_simp
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have h1θ0 : 0 ≤ 1 - θ := by rw [h1θ]; positivity
  have h_sum1 : (1 - θ) + θ = 1 := by ring
  simp only [sliceSet, Set.mem_ofPred_eq] at hξ₁ hξ₂ ⊢
  have h_comb : r₃ • e₃ + (wBasis.repr.symm ((1 - θ) • ξ₁ + θ • ξ₂) : EuclideanSpace ℝ (Fin n)) =
      (1 - θ) • (r₁ • e₁ + (wBasis.repr.symm ξ₁ : EuclideanSpace ℝ (Fin n))) +
      θ • (r₂ • e₂ + (wBasis.repr.symm ξ₂ : EuclideanSpace ℝ (Fin n))) := by
    simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, he₃, smul_add, smul_smul]
    have hc1 : r₃ * lam₁ = (1 - θ) * r₁ := by rw [hr₃, h1θ]; ring
    have hc2 : r₃ * lam₂ = θ * r₂ := by rw [hr₃]; dsimp [θ]; ring
    rw [hc1, hc2]
    abel
  rw [h_comb]
  exact K.convex hξ₁ hξ₂ h1θ0 hθ0 h_sum1

private lemma sliceVol_bm_ineq {n m : ℕ} (hm : 1 ≤ m) (K : SymmetricConvexBody n)
    (e₁ e₂ e₃ : EuclideanSpace ℝ (Fin n))
    {lam₁ lam₂ r₁ r₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (he₃ : e₃ = lam₁ • e₁ + lam₂ • e₂)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (wBasis : OrthonormalBasis (Fin m) ℝ W)
    (h1_ne : (sliceSet K e₁ wBasis r₁).Nonempty)
    (h2_ne : (sliceSet K e₂ wBasis r₂).Nonempty) :
    let r₃ := (lam₁ / r₁ + lam₂ / r₂)⁻¹
    let θ := (lam₂ * r₁) / (lam₁ * r₂ + lam₂ * r₁)
    (1 - θ) * (sliceVol K e₁ wBasis r₁) ^ (1 / (m : ℝ)) +
        θ * (sliceVol K e₂ wBasis r₂) ^ (1 / (m : ℝ)) ≤
      (sliceVol K e₃ wBasis r₃) ^ (1 / (m : ℝ)) := by
  intro r₃ θ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden_pos : 0 < lam₁ * r₂ + lam₂ * r₁ := by positivity
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have h1θ_pos : 0 < 1 - θ := by
    have : 1 - θ = (lam₁ * r₂) / (lam₁ * r₂ + lam₂ * r₁) := by dsimp [θ]; field_simp; ring
    rw [this]; positivity
  have h_sub := sliceSet_nonempty_convex_comb K e₁ e₂ e₃ hlam₁ hlam₂ hr₁ hr₂ he₃ wBasis
  have hA_cpt : IsCompact ((1 - θ) • sliceSet K e₁ wBasis r₁) :=
    (sliceSet_isCompact K e₁ wBasis r₁).smul (1 - θ)
  have hB_cpt : IsCompact (θ • sliceSet K e₂ wBasis r₂) :=
    (sliceSet_isCompact K e₂ wBasis r₂).smul θ
  have h_bm := brunn_minkowski_euclidean hm hA_cpt hB_cpt
    (h1_ne.smul_set) (h2_ne.smul_set)
  have h_vol1 : (volume ((1 - θ) • sliceSet K e₁ wBasis r₁)).toReal ^ (1 / (m : ℝ)) =
      (1 - θ) * (sliceVol K e₁ wBasis r₁) ^ (1 / (m : ℝ)) := by
    rw [Measure.addHaar_smul_of_nonneg volume h1θ_pos.le (sliceSet K e₁ wBasis r₁),
      finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast (1 - θ) m, ← Real.rpow_mul h1θ_pos.le,
      mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    rfl
  have h_vol2 : (volume (θ • sliceSet K e₂ wBasis r₂)).toReal ^ (1 / (m : ℝ)) =
      θ * (sliceVol K e₂ wBasis r₂) ^ (1 / (m : ℝ)) := by
    rw [Measure.addHaar_smul_of_nonneg volume hθ_pos.le (sliceSet K e₂ wBasis r₂),
      finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast θ m, ← Real.rpow_mul hθ_pos.le,
      mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    rfl
  have h_vol3 : (volume ((1 - θ) • sliceSet K e₁ wBasis r₁ + θ • sliceSet K e₂ wBasis r₂)).toReal ^ (1 / (m : ℝ)) ≤
      (sliceVol K e₃ wBasis r₃) ^ (1 / (m : ℝ)) := by
    refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by positivity)
    exact ENNReal.toReal_mono (sliceSet_isCompact K e₃ wBasis r₃).measure_lt_top.ne (measure_mono h_sub)
  linarith

private lemma sliceVol_concave_props {n m : ℕ} (hm : 1 ≤ m) (K : SymmetricConvexBody n)
    (e : EuclideanSpace ℝ (Fin n)) (he_norm : ‖e‖ = 1)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hW_e : ∀ w ∈ W, ⟪e, w⟫ = 0)
    (wBasis : OrthonormalBasis (Fin m) ℝ W) :
    let R := sSup {r : ℝ | 0 ≤ r ∧ (sliceSet K e wBasis r).Nonempty}
    0 < R ∧
    (∀ r ∈ Set.Ioo (-R) R, 0 < sliceVol K e wBasis r) ∧
    ContinuousOn (sliceVol K e wBasis) (Set.Ioo (-R) R) ∧
    (∀ r : ℝ, R < |r| → sliceVol K e wBasis r = 0) := by
  intro R
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨r0, hr0, hr0_sub⟩ := Metric.mem_nhds_iff.mp K.mem_nhds_zero
  obtain ⟨Rmax, hRmax⟩ := K.bounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let S_rad := {r : ℝ | 0 ≤ r ∧ (sliceSet K e wBasis r).Nonempty}
  have h_bdd_above : BddAbove S_rad := by
    refine ⟨max Rmax 0, fun r hr => ?_⟩
    obtain ⟨ξ, hξ⟩ := hr.2
    have h_norm : ‖r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ ≤ Rmax := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hRmax hξ
    have h_wnorm : ‖(wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ = ‖ξ‖ := wBasis.repr.symm.norm_map ξ
    have h_sq : ‖r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ ^ 2 = r ^ 2 + ‖ξ‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he_norm, one_pow,
        mul_one, real_inner_smul_left, hW_e _ (wBasis.repr.symm ξ).2, mul_zero, h_wnorm]; ring
    have hr_le : r ≤ ‖r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ := by
      rw [← sq_le_sq₀ hr.1 (norm_nonneg _), h_sq]; nlinarith [sq_nonneg ‖ξ‖]
    exact hr_le.trans (h_norm.trans (le_max_left Rmax 0))
  have h0_mem : (0 : ℝ) ∈ S_rad := by
    refine ⟨le_rfl, 0, ?_⟩
    simp [sliceSet, interior_subset K.zero_mem_interior]
  have hR_pos : 0 < R := by
    have hr0_mem : r0 / 2 ∈ S_rad := by
      refine ⟨by linarith, 0, ?_⟩
      simp only [sliceSet, Set.mem_ofPred_eq, map_zero, Submodule.coe_zero, add_zero]
      apply hr0_sub
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith), he_norm, mul_one]
      linarith
    exact lt_of_lt_of_le (by linarith) (le_csSup h_bdd_above hr0_mem)
  have h_nonempty_Ioo : ∀ r ∈ Set.Ioo (-R) R, (sliceSet K e wBasis r).Nonempty := by
    intro r hr
    have h_pos_ne : ∀ s : ℝ, 0 ≤ s → s < R → (sliceSet K e wBasis s).Nonempty := by
      intro s hs0 hsR
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · exact h0_mem.2
      · obtain ⟨r', hr', hs_lt⟩ := (lt_csSup_iff h_bdd_above ⟨0, h0_mem⟩).mp hsR
        obtain ⟨ξ', hξ'⟩ := hr'.2
        have hr'_pos : 0 < r' := lt_trans hs_pos hs_lt
        let θ := s / r'
        have hθ0 : 0 ≤ θ := div_nonneg hs0 hr'_pos.le
        have hθ1 : θ ≤ 1 := (div_le_one hr'_pos).mpr hs_lt.le
        refine ⟨θ • ξ', ?_⟩
        simp only [sliceSet, Set.mem_ofPred_eq, map_smul, Submodule.coe_smul]
        have h_eq : s • e + θ • (wBasis.repr.symm ξ' : EuclideanSpace ℝ (Fin n)) =
            (1 - θ) • (0 : EuclideanSpace ℝ (Fin n)) +
            θ • (r' • e + (wBasis.repr.symm ξ' : EuclideanSpace ℝ (Fin n))) := by
          simp only [smul_zero, zero_add, smul_add, smul_smul]
          rw [show θ * r' = s by dsimp [θ]; field_simp]
        rw [h_eq]
        exact K.convex (interior_subset K.zero_mem_interior) hξ' (sub_nonneg.mpr hθ1) hθ0 (by ring)
    rcases le_total 0 r with hr0' | hr0'
    · exact h_pos_ne r hr0' hr.2
    · obtain ⟨ξ, hξ⟩ := h_pos_ne (-r) (neg_nonneg.mpr hr0') (by linarith [hr.1])
      refine ⟨-ξ, ?_⟩
      simp only [sliceSet, Set.mem_ofPred_eq, map_neg, Submodule.coe_neg]
      have h_eq : r • e + -(wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n)) =
          -((-r) • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))) := by
        rw [neg_add, neg_smul, neg_neg]
      rw [h_eq]
      exact K.symm _ hξ
  have h_concave : ConcaveOn ℝ (Set.Ioo (-R) R) (fun r => (sliceVol K e wBasis r) ^ (1 / (m : ℝ))) := by
    refine ⟨convex_Ioo (-R) R, fun r₁ hr₁ r₂ hr₂ a b ha hb hab => ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    have h_sub : a • sliceSet K e wBasis r₁ + b • sliceSet K e wBasis r₂ ⊆
        sliceSet K e wBasis (a * r₁ + b * r₂) := by
      rintro _ ⟨_, ⟨ξ₁, hξ₁, rfl⟩, _, ⟨ξ₂, hξ₂, rfl⟩, rfl⟩
      simp only [sliceSet, Set.mem_ofPred_eq, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
      have h_eq : (a * r₁ + b * r₂) • e + (a • (wBasis.repr.symm ξ₁ : EuclideanSpace ℝ (Fin n)) +
          b • (wBasis.repr.symm ξ₂ : EuclideanSpace ℝ (Fin n))) =
          a • (r₁ • e + (wBasis.repr.symm ξ₁ : EuclideanSpace ℝ (Fin n))) +
          b • (r₂ • e + (wBasis.repr.symm ξ₂ : EuclideanSpace ℝ (Fin n))) := by
        rw [add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
      rw [h_eq]
      exact K.convex hξ₁ hξ₂ ha hb hab
    have h_bm := brunn_minkowski_euclidean hm
      ((sliceSet_isCompact K e wBasis r₁).smul a)
      ((sliceSet_isCompact K e wBasis r₂).smul b)
      ((h_nonempty_Ioo r₁ hr₁).smul_set) ((h_nonempty_Ioo r₂ hr₂).smul_set)
    have h_vol1 : (volume (a • sliceSet K e wBasis r₁)).toReal ^ (1 / (m : ℝ)) =
        a * (sliceVol K e wBasis r₁) ^ (1 / (m : ℝ)) := by
      rw [Measure.addHaar_smul_of_nonneg volume ha_pos.le (sliceSet K e wBasis r₁),
        finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
        ← Real.rpow_natCast a m, ← Real.rpow_mul ha_pos.le,
        mul_one_div_cancel hm_pos.ne', Real.rpow_one]
      rfl
    have h_vol2 : (volume (b • sliceSet K e wBasis r₂)).toReal ^ (1 / (m : ℝ)) =
        b * (sliceVol K e wBasis r₂) ^ (1 / (m : ℝ)) := by
      rw [Measure.addHaar_smul_of_nonneg volume hb_pos.le (sliceSet K e wBasis r₂),
        finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
        ← Real.rpow_natCast b m, ← Real.rpow_mul hb_pos.le,
        mul_one_div_cancel hm_pos.ne', Real.rpow_one]
      rfl
    have h_vol3 : (volume (a • sliceSet K e wBasis r₁ + b • sliceSet K e wBasis r₂)).toReal ^ (1 / (m : ℝ)) ≤
        (sliceVol K e wBasis (a * r₁ + b * r₂)) ^ (1 / (m : ℝ)) := by
      refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by positivity)
      exact ENNReal.toReal_mono (sliceSet_isCompact K e wBasis (a * r₁ + b * r₂)).measure_lt_top.ne
        (measure_mono h_sub)
    dsimp [smul_eq_mul]
    linarith
  have h_vol0_pos : 0 < sliceVol K e wBasis 0 := by
    unfold sliceVol
    have h_ball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r0 ⊆ sliceSet K e wBasis 0 := by
      intro ξ hξ
      simp only [sliceSet, Set.mem_ofPred_eq, zero_smul, zero_add]
      apply hr0_sub
      have h_norm : ‖(wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ = ‖ξ‖ := wBasis.repr.symm.norm_map ξ
      simpa [Metric.mem_ball, dist_zero_right, h_norm] using hξ
    exact ENNReal.toReal_pos
      (lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hr0) (measure_mono h_ball_sub)).ne'
      (sliceSet_isCompact K e wBasis 0).measure_lt_top.ne
  have h_pos_Ioo : ∀ r ∈ Set.Ioo (-R) R, 0 < sliceVol K e wBasis r := by
    have h_pos_half : ∀ r : ℝ, 0 ≤ r → r < R → 0 < sliceVol K e wBasis r := by
      intro r hr0_r hrR
      rcases eq_or_lt_of_le hr0_r with rfl | hr_pos
      · exact h_vol0_pos
      · let r' := (r + R) / 2
        have hr'1 : r < r' := by dsimp [r']; linarith
        have hr'2 : r' < R := by dsimp [r']; linarith
        have h_in1 : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR_pos⟩
        have h_in2 : r' ∈ Set.Ioo (-R) R := ⟨by linarith, hr'2⟩
        let θ := r / r'
        have hθ0 : 0 ≤ θ := div_nonneg hr0_r (by linarith)
        have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr hr'1
        have h_comb : (1 - θ) * 0 + θ * r' = r := by
          dsimp [θ, r']; field_simp [show (r + R) / 2 ≠ 0 by linarith [hr_pos, hR_pos]]; ring
        have h_conc := h_concave.2 h_in1 h_in2 (sub_nonneg.mpr hθ1.le) hθ0 (by ring)
        dsimp [smul_eq_mul] at h_conc
        rw [h_comb] at h_conc
        have h_rpow_pos : 0 < (sliceVol K e wBasis r) ^ (1 / (m : ℝ)) := by
          have h1 : 0 < (1 - θ) * (sliceVol K e wBasis 0) ^ (1 / (m : ℝ)) :=
            mul_pos (sub_pos.mpr hθ1) (Real.rpow_pos_of_pos h_vol0_pos _)
          have h2 : 0 ≤ θ * (sliceVol K e wBasis r') ^ (1 / (m : ℝ)) :=
            mul_nonneg hθ0 (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          linarith
        by_contra h_le
        push Not at h_le
        have h_eq0 : sliceVol K e wBasis r = 0 := le_antisymm h_le ENNReal.toReal_nonneg
        rw [h_eq0, Real.zero_rpow (by positivity)] at h_rpow_pos
        exact lt_irrefl 0 h_rpow_pos
    intro r hr
    rcases le_total 0 r with hr0_r | hr0_r
    · exact h_pos_half r hr0_r hr.2
    · rw [← sliceVol_neg K e wBasis r]
      exact h_pos_half (-r) (neg_nonneg.mpr hr0_r) (by linarith [hr.1])
  have h_cont_rpow : ContinuousOn (fun r => (sliceVol K e wBasis r) ^ (1 / (m : ℝ))) (Set.Ioo (-R) R) :=
    h_concave.continuousOn isOpen_Ioo
  have h_cont : ContinuousOn (sliceVol K e wBasis) (Set.Ioo (-R) R) := by
    have h_eq : Set.EqOn (sliceVol K e wBasis)
        (fun r => ((sliceVol K e wBasis r) ^ (1 / (m : ℝ))) ^ m) (Set.Ioo (-R) R) := by
      intro r _
      dsimp
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by unfold sliceVol; exact ENNReal.toReal_nonneg),
        one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    exact (h_cont_rpow.pow m).congr h_eq
  have h_zero_out : ∀ r : ℝ, R < |r| → sliceVol K e wBasis r = 0 := by
    intro r hr
    have h_abs_eq : sliceVol K e wBasis r = sliceVol K e wBasis |r| := by
      rcases le_total 0 r with hr0_r | hr0_r
      · rw [abs_of_nonneg hr0_r]
      · rw [abs_of_nonpos hr0_r, sliceVol_neg]
    rw [h_abs_eq]
    have h_empty : sliceSet K e wBasis |r| = ∅ := by
      by_contra h_ne
      change sliceSet K e wBasis |r| ≠ ∅ at h_ne
      rw [Set.ne_empty_iff_nonempty] at h_ne
      have h_mem : |r| ∈ S_rad := ⟨abs_nonneg r, h_ne⟩
      linarith [le_csSup h_bdd_above h_mem]
    simp [sliceVol, h_empty]
  exact ⟨hR_pos, h_pos_Ioo, h_cont, h_zero_out⟩

/-- Cumulative volume inversion: given `v : ℝ → ℝ` continuous and strictly positive on `Ioo (-R) R`
(`R > 0`), integrable on `Ioc 0 R` with `∫ r in Set.Ioi 0, v r = A / 2` (`A > 0`) and `v = 0` on
`Ioi R`, there exists `rFn : ℝ → ℝ` mapping `Ioo 0 (1/2)` into `Ioo 0 R` such that
`∫ s in 0..rFn u, v s = u * A`, `ContinuousOn rFn (Ioo 0 (1/2))`, and
`HasDerivAt rFn (A / v (rFn u)) u` for all `u ∈ Ioo 0 (1/2)`. -/
private lemma cumulative_inv_deriv {R A : ℝ} (hR : 0 < R) (hA : 0 < A)
    {v : ℝ → ℝ} (hv_pos : ∀ r ∈ Set.Ioo (-R) R, 0 < v r)
    (hv_cont : ContinuousOn v (Set.Ioo (-R) R))
    (hv_nonneg : ∀ r, 0 ≤ v r)
    (hv_int : IntegrableOn v (Set.Ioi 0))
    (hv_zero : ∀ r, R < r → v r = 0)
    (hv_tot : ∫ r in Set.Ioi (0 : ℝ), v r = A / 2) :
    ∃ rFn : ℝ → ℝ,
      (∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), rFn u ∈ Set.Ioo 0 R) ∧
      StrictMonoOn rFn (Set.Ioo (0 : ℝ) (1 / 2)) ∧
      ContinuousOn rFn (Set.Ioo (0 : ℝ) (1 / 2)) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), ∫ s in (0 : ℝ)..rFn u, v s = u * A) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt rFn (A / v (rFn u)) u) := by
  let V : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, v s
  have hv_int_Icc : IntegrableOn v (Set.Icc 0 R) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hv_int.mono_set Set.Ioc_subset_Ioi_self
  have hV_cont : ContinuousOn V (Set.Icc 0 R) := by
    have h_uicc : Set.uIcc (0 : ℝ) R = Set.Icc 0 R := Set.uIcc_of_le hR.le
    rw [← h_uicc]
    exact intervalIntegral.continuousOn_primitive_interval (a := 0) (b := R) (h_uicc.symm ▸ hv_int_Icc)
  have hV_zero : V 0 = 0 := intervalIntegral.integral_same
  have hV_R : V R = A / 2 := by
    have h_eq : ∫ r in Set.Ioi (0 : ℝ), v r = ∫ r in Set.Ioc (0 : ℝ) R, v r := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hR.le, setIntegral_union (Set.Ioc_disjoint_Ioi_same)
        measurableSet_Ioi (hv_int.mono_set Set.Ioc_subset_Ioi_self)
        (hv_int.mono_set (Set.Ioi_subset_Ioi hR.le))]
      have h_z : ∫ r in Set.Ioi R, v r = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => hv_zero r hr
      rw [h_z, add_zero]
    dsimp [V]
    rw [intervalIntegral.integral_of_le hR.le, ← h_eq, hv_tot]
  have hV_strict : StrictMonoOn V (Set.Icc 0 R) := by
    intro a ha b hb hab
    have h_sub : V b - V a = ∫ s in a..b, v s := by
      dsimp [V]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hv_int_Icc.mono_set (by rw [Set.uIcc_of_le ha.1]; exact Set.Icc_subset_Icc_right ha.2) |>.intervalIntegrable)
        (hv_int_Icc.mono_set (by rw [Set.uIcc_of_le hab.le]; exact Set.Icc_subset_Icc ha.1 hb.2) |>.intervalIntegrable)]
      ring
    have h_pos_ab : 0 < ∫ s in a..b, v s := by
      let m_ab := (a + b) / 2
      have hm1 : a < m_ab := by dsimp [m_ab]; linarith
      have hm2 : m_ab < b := by dsimp [m_ab]; linarith
      have h_le : ∫ s in a..m_ab, v s ≤ ∫ s in a..b, v s := by
        have h_int_am : IntervalIntegrable v volume a m_ab :=
          (hv_int_Icc.mono_set (Set.uIcc_subset_Icc ⟨ha.1, hm1.le.trans (hm2.le.trans hb.2)⟩
            ⟨ha.1.trans hm1.le, hm2.le.trans hb.2⟩)).intervalIntegrable
        have h_int_mb : IntervalIntegrable v volume m_ab b :=
          (hv_int_Icc.mono_set (Set.uIcc_subset_Icc ⟨ha.1.trans hm1.le, hm2.le.trans hb.2⟩
            hb)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals h_int_am h_int_mb]
        refine le_add_of_nonneg_right ?_
        exact intervalIntegral.integral_nonneg hm2.le fun s _ => hv_nonneg s
      have h_pos_am : 0 < ∫ s in a..m_ab, v s := by
        have h_cont_am : ContinuousOn v (Set.Icc a m_ab) :=
          hv_cont.mono (fun s hs => ⟨by linarith [ha.1, hs.1], by linarith [hb.2, hm2, hs.2]⟩)
        -- Use `intervalIntegral.integral_pos` on `[a, m_ab]`!
        have h_pos_on : ∀ s ∈ Set.Ioo a m_ab, 0 < v s := fun s hs =>
          hv_pos s ⟨by linarith [ha.1, hs.1], by linarith [hb.2, hm2, hs.2]⟩
        refine intervalIntegral.integral_pos hm1 h_cont_am (fun s hs => hv_nonneg s) ⟨(a + m_ab) / 2,
          ⟨by linarith, by linarith⟩, h_pos_on _ ⟨by linarith, by linarith⟩⟩
      exact lt_of_lt_of_le h_pos_am h_le
    linarith
  have h_ex : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ r ∈ Set.Ioo 0 R, V r = u * A := by
    intro u hu
    have h_ivt := intermediate_value_Icc hR.le hV_cont
    rw [hV_zero, hV_R] at h_ivt
    have huA : u * A ∈ Set.Icc 0 (A / 2) := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    obtain ⟨r, hr_icc, hr_eq⟩ := h_ivt huA
    refine ⟨r, ⟨?_, ?_⟩, hr_eq⟩
    · by_contra h_le
      have hr0 : r = 0 := le_antisymm (not_lt.mp h_le) hr_icc.1
      rw [hr0, hV_zero] at hr_eq
      nlinarith [hu.1]
    · by_contra h_ge
      have hrR : r = R := le_antisymm hr_icc.2 (not_lt.mp h_ge)
      rw [hrR, hV_R] at hr_eq
      nlinarith [hu.2]
  choose rFn hrFn_mem hrFn_eq using fun u (hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2)) => h_ex u hu
  let g : ℝ → ℝ := fun u => if hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2) then rFn u hu else 0
  have hg_mem : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), g u ∈ Set.Ioo 0 R := fun u hu => by
    simp only [g, dite_eq_left hu]; exact hrFn_mem u hu
  have hg_eq : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), V (g u) = u * A := fun u hu => by
    simp only [g, dite_eq_left hu]; exact hrFn_eq u hu
  have hg_strict : StrictMonoOn g (Set.Ioo (0 : ℝ) (1 / 2)) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    by_contra h_ge
    push Not at h_ge
    have h1 := hg_mem u₁ hu₁
    have h2 := hg_mem u₂ hu₂
    rcases eq_or_lt_of_le h_ge with h_eq | h_gt
    · have := congr_arg V h_eq
      rw [hg_eq u₁ hu₁, hg_eq u₂ hu₂] at this
      nlinarith
    · have := hV_strict ⟨h2.1.le, h2.2.le⟩ ⟨h1.1.le, h1.2.le⟩ h_gt
      rw [hg_eq u₁ hu₁, hg_eq u₂ hu₂] at this
      nlinarith
  have hg_cont : ContinuousOn g (Set.Ioo (0 : ℝ) (1 / 2)) := by
    rw [Metric.continuousOn_iff]
    intro u₀ hu₀ ε hε
    let r₀ := g u₀
    have hr₀ : r₀ ∈ Set.Ioo 0 R := hg_mem u₀ hu₀
    let r_lo := max (r₀ - ε / 2) (r₀ / 2)
    let r_hi := min (r₀ + ε / 2) ((r₀ + R) / 2)
    have hr_lo_lt : r_lo < r₀ := max_lt (by linarith) (by linarith [hr₀.1])
    have hr_hi_gt : r₀ < r_hi := lt_min (by linarith) (by linarith [hr₀.2])
    have hr_lo_mem : r_lo ∈ Set.Icc 0 R := ⟨le_max_of_le_right (by linarith [hr₀.1]), hr_lo_lt.le.trans hr₀.2.le⟩
    have hr_hi_mem : r_hi ∈ Set.Icc 0 R := ⟨hr₀.1.le.trans hr_hi_gt.le, min_le_of_right_le (by linarith [hr₀.2])⟩
    have hV_lo : V r_lo < u₀ * A := by
      rw [← hg_eq u₀ hu₀]
      exact hV_strict hr_lo_mem ⟨hr₀.1.le, hr₀.2.le⟩ hr_lo_lt
    have hV_hi : u₀ * A < V r_hi := by
      rw [← hg_eq u₀ hu₀]
      exact hV_strict ⟨hr₀.1.le, hr₀.2.le⟩ hr_hi_mem hr_hi_gt
    let δ := min (min (u₀ - 0) (1 / 2 - u₀)) (min ((u₀ * A - V r_lo) / A) ((V r_hi - u₀ * A) / A))
    have hδ_pos : 0 < δ := by
      refine lt_min (lt_min (sub_pos.mpr hu₀.1) (by linarith [hu₀.2])) (lt_min ?_ ?_) <;> positivity
    refine ⟨δ, hδ_pos, fun u hu hdist => ?_⟩
    have h_u_lo : V r_lo < u * A := by
      have h1 : u₀ - u < (u₀ * A - V r_lo) / A := by
        have := (abs_lt.mp (by simpa [Real.dist_eq] using hdist)).1
        linarith [min_le_right (min (u₀ - 0) (1 / 2 - u₀)) (min ((u₀ * A - V r_lo) / A) ((V r_hi - u₀ * A) / A)),
          min_le_left ((u₀ * A - V r_lo) / A) ((V r_hi - u₀ * A) / A)]
      rw [lt_div_iff₀ hA] at h1
      linarith
    have h_u_hi : u * A < V r_hi := by
      have h1 : u - u₀ < (V r_hi - u₀ * A) / A := by
        have := (abs_lt.mp (by simpa [Real.dist_eq] using hdist)).2
        linarith [min_le_right (min (u₀ - 0) (1 / 2 - u₀)) (min ((u₀ * A - V r_lo) / A) ((V r_hi - u₀ * A) / A)),
          min_le_right ((u₀ * A - V r_lo) / A) ((V r_hi - u₀ * A) / A)]
      rw [lt_div_iff₀ hA] at h1
      linarith
    have h_gu_gt : r_lo < g u := by
      by_contra h_le
      push Not at h_le
      have hgu_mem := hg_mem u hu
      have := hV_strict.monotoneOn ⟨hgu_mem.1.le, hgu_mem.2.le⟩ hr_lo_mem h_le
      rw [hg_eq u hu] at this
      linarith
    have h_gu_lt : g u < r_hi := by
      by_contra h_ge
      push Not at h_ge
      have hgu_mem := hg_mem u hu
      have := hV_strict.monotoneOn hr_hi_mem ⟨hgu_mem.1.le, hgu_mem.2.le⟩ h_ge
      rw [hg_eq u hu] at this
      linarith
    rw [Real.dist_eq, abs_lt]
    have h1 : r₀ - ε / 2 ≤ r_lo := le_max_left _ _
    have h2 : r_hi ≤ r₀ + ε / 2 := min_le_left _ _
    constructor <;> linarith
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt g (A / v (g u)) u := by
    intro u hu
    have hr := hg_mem u hu
    have hV_deriv : HasDerivAt V (v (g u)) (g u) := by
      have h_nhds : Set.Ioo (-R) R ∈ 𝓝 (g u) := isOpen_Ioo.mem_nhds ⟨by linarith [hr.1], hr.2⟩
      have h_int_nhds : IntervalIntegrable v volume 0 (g u) :=
        hv_int_Icc.mono_set (by rw [Set.uIcc_of_le hr.1.le]; exact Set.Icc_subset_Icc_right hr.2.le) |>.intervalIntegrable
      have h_cont_at : ContinuousAt v (g u) := hv_cont.continuousAt h_nhds
      have h_meas : StronglyMeasurableAtFilter v (𝓝 (g u)) volume :=
        hv_cont.stronglyMeasurableAtFilter isOpen_Ioo (g u) ⟨by linarith [hr.1], hr.2⟩
      exact intervalIntegral.integral_hasDerivAt_right h_int_nhds h_meas h_cont_at
    have h_inv_deriv : HasDerivAt (fun y => g (y / A)) (v (g u))⁻¹ (u * A) := by
      have hV_deriv' : HasDerivAt V (v (g u)) ((fun y => g (y / A)) (u * A)) := by
        simpa [mul_div_cancel_right₀ _ hA.ne'] using hV_deriv
      refine HasDerivAt.of_local_left_inverse (g := fun y => g (y / A)) ?_ hV_deriv'
        (hv_pos (g u) ⟨by linarith [hr.1], hr.2⟩).ne' ?_
      · have h_cont_u : ContinuousAt g (u * A / A) := by
          simpa [mul_div_cancel_right₀ _ hA.ne'] using hg_cont.continuousAt (isOpen_Ioo.mem_nhds hu)
        have h_div_u : ContinuousAt (fun y : ℝ => y / A) (u * A) := continuousAt_id.div_const A
        exact ContinuousAt.comp (g := g) (f := fun y : ℝ => y / A) h_cont_u h_div_u
      · have h_nhds_y : Set.Ioo 0 (A / 2) ∈ 𝓝 (u * A) :=
          isOpen_Ioo.mem_nhds ⟨mul_pos hu.1 hA, by nlinarith [hu.2]⟩
        filter_upwards [h_nhds_y] with y hy
        simpa [div_mul_cancel₀ _ hA.ne'] using
          hg_eq (y / A) ⟨div_pos hy.1 hA, by rw [div_lt_iff₀ hA]; linarith [hy.2]⟩
    have h_comp := h_inv_deriv.comp u (hasDerivAt_id u |>.mul_const A)
    simp only [Function.comp_def, id_eq, mul_div_cancel_right₀ _ hA.ne', one_mul] at h_comp
    rwa [mul_comm, ← div_eq_mul_inv] at h_comp
  exact ⟨g, hg_mem, hg_strict, hg_cont, hg_eq, hg_deriv⟩

set_option maxHeartbeats 800000 in
/-- Two-plane Busemann inequality for `n ≥ 3`: if `x, y` are linearly independent with
`sectionVolume K x = ‖x‖` and `sectionVolume K y = ‖y‖`, and `z = (1 - t) • x + t • y`
(`0 < t < 1`), then `‖z‖ ≤ sectionVolume K z`. -/
private lemma busemann_two_plane_ineq {n : ℕ} (hn : 3 ≤ n) (K : SymmetricConvexBody n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
    (h_indep : ¬ ∃ c : ℝ, y = c • x)
    (hAx : sectionVolume K x = ‖x‖) (hAy : sectionVolume K y = ‖y‖)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let z := (1 - t) • x + t • y
    ‖z‖ ≤ sectionVolume K z := by
  intro z
  have hz : z ≠ 0 := by
    intro h0
    apply h_indep
    refine ⟨-(1 - t) / t, ?_⟩
    have ht_ne : t ≠ 0 := ht0.ne'
    have h_eq : t • y = (-(1 - t)) • x := by
      have h_sum0 : (1 - t) • x + t • y = 0 := h0
      rw [eq_neg_of_add_eq_zero_right h_sum0, neg_smul]
    calc y = t⁻¹ • (t • y) := by rw [smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
      _ = t⁻¹ • (-(1 - t)) • x := by rw [h_eq]
      _ = (-(1 - t) / t) • x := by rw [smul_smul]; ring_nf
  let m := n - 2
  have hm : 1 ≤ m := by omega
  have hm_eq : m = n - 2 := rfl
  let P : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {x, y}
  have hP_dim : Module.finrank ℝ P = 2 := by
    have h_lin : LinearIndependent ℝ ![x, y] := by
      rw [linearIndependent_fin2]
      refine ⟨hy, fun c hc => h_indep ⟨c⁻¹, ?_⟩⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hc
      have hc0 : c ≠ 0 := by
        rintro rfl; simp at hc; exact hx hc.symm
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have h_span : Submodule.span ℝ (Set.range ![x, y]) = P := by
      congr 1; ext v; simp [or_comm]
    rw [← h_span, finrank_span_eq_card h_lin, Fintype.card_fin]
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Pᗮ
  have hW_dim : Module.finrank ℝ W = m := by
    have h_add := Submodule.finrank_add_finrank_orthogonal P
    have h_tot : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    change Module.finrank ℝ P + Module.finrank ℝ W = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) at h_add
    omega
  let pBasis : OrthonormalBasis (Fin 2) ℝ P :=
    (stdOrthonormalBasis ℝ P).reindex (finCongr hP_dim)
  let wBasis : OrthonormalBasis (Fin m) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hW_dim)
  -- Define `90°` rotation `J_P` on `P`
  let J_P : P →ₗ[ℝ] P :=
    { toFun := fun v => pBasis.repr.symm (WithLp.toLp 2 ![-(pBasis.repr v) 1, (pBasis.repr v) 0])
      map_add' := fun u v => by
        rw [← map_add]; congr 1; ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c u => by
        rw [← map_smul]; congr 1; ext i; fin_cases i <;> simp }
  have hJP_norm : ∀ v : P, ‖J_P v‖ = ‖v‖ := by
    intro v
    simp only [J_P, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      ← pBasis.repr.norm_map v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp; ring
  have hJP_orth : ∀ v : P, ⟪(v : EuclideanSpace ℝ (Fin n)), (J_P v : EuclideanSpace ℝ (Fin n))⟫ = 0 := by
    intro v
    have h_in : ⟪v, J_P v⟫ = 0 := by
      rw [← pBasis.repr.inner_map_map]
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      dsimp [J_P]
      simp; ring
    exact h_in
  have hxP : x ∈ P := Submodule.subset_span (by simp)
  have hyP : y ∈ P := Submodule.subset_span (by simp)
  have hzP : z ∈ P := P.add_mem (P.smul_mem (1 - t) hxP) (P.smul_mem t hyP)
  let e₁ : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • (J_P ⟨x, hxP⟩ : EuclideanSpace ℝ (Fin n))
  let e₂ : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • (J_P ⟨y, hyP⟩ : EuclideanSpace ℝ (Fin n))
  let e₃ : EuclideanSpace ℝ (Fin n) := ‖z‖⁻¹ • (J_P ⟨z, hzP⟩ : EuclideanSpace ℝ (Fin n))
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      show ‖(J_P ⟨x, hxP⟩ : EuclideanSpace ℝ (Fin n))‖ = ‖J_P ⟨x, hxP⟩‖ from rfl,
      hJP_norm ⟨x, hxP⟩, show ‖(⟨x, hxP⟩ : P)‖ = ‖x‖ from rfl,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      show ‖(J_P ⟨y, hyP⟩ : EuclideanSpace ℝ (Fin n))‖ = ‖J_P ⟨y, hyP⟩‖ from rfl,
      hJP_norm ⟨y, hyP⟩, show ‖(⟨y, hyP⟩ : P)‖ = ‖y‖ from rfl,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have he₃_norm : ‖e₃‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      show ‖(J_P ⟨z, hzP⟩ : EuclideanSpace ℝ (Fin n))‖ = ‖J_P ⟨z, hzP⟩‖ from rfl,
      hJP_norm ⟨z, hzP⟩, show ‖(⟨z, hzP⟩ : P)‖ = ‖z‖ from rfl,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he₁_orth : ⟪x, e₁⟫ = 0 := by
    rw [real_inner_smul_right, hJP_orth ⟨x, hxP⟩, mul_zero]
  have he₂_orth : ⟪y, e₂⟫ = 0 := by
    rw [real_inner_smul_right, hJP_orth ⟨y, hyP⟩, mul_zero]
  have he₃_orth : ⟪z, e₃⟫ = 0 := by
    rw [real_inner_smul_right, hJP_orth ⟨z, hzP⟩, mul_zero]
  have hW_x : ∀ w ∈ W, ⟪x, w⟫ = 0 := fun w hw => Submodule.inner_right_of_mem_orthogonal hxP hw
  have hW_y : ∀ w ∈ W, ⟪y, w⟫ = 0 := fun w hw => Submodule.inner_right_of_mem_orthogonal hyP hw
  have hW_z : ∀ w ∈ W, ⟪z, w⟫ = 0 := fun w hw => Submodule.inner_right_of_mem_orthogonal hzP hw
  have hW_e₁ : ∀ w ∈ W, ⟪e₁, w⟫ = 0 := fun w hw => by
    rw [real_inner_smul_left, Submodule.inner_right_of_mem_orthogonal (J_P ⟨x, hxP⟩).2 hw, mul_zero]
  have hW_e₂ : ∀ w ∈ W, ⟪e₂, w⟫ = 0 := fun w hw => by
    rw [real_inner_smul_left, Submodule.inner_right_of_mem_orthogonal (J_P ⟨y, hyP⟩).2 hw, mul_zero]
  have hW_e₃ : ∀ w ∈ W, ⟪e₃, w⟫ = 0 := fun w hw => by
    rw [real_inner_smul_left, Submodule.inner_right_of_mem_orthogonal (J_P ⟨z, hzP⟩).2 hw, mul_zero]
  let lam₁ := (1 - t) * ‖x‖ / ‖z‖
  let lam₂ := t * ‖y‖ / ‖z‖
  have hlam₁ : 0 < lam₁ := by positivity [norm_pos_iff.mpr hx, norm_pos_iff.mpr hz, sub_pos.mpr ht1]
  have hlam₂ : 0 < lam₂ := by positivity [norm_pos_iff.mpr hy, norm_pos_iff.mpr hz]
  have he₃_eq : e₃ = lam₁ • e₁ + lam₂ • e₂ := by
    have hz_sub : (⟨z, hzP⟩ : P) = (1 - t) • ⟨x, hxP⟩ + t • ⟨y, hyP⟩ := rfl
    have hJP_z : (J_P ⟨z, hzP⟩ : EuclideanSpace ℝ (Fin n)) =
        (1 - t) • (J_P ⟨x, hxP⟩ : EuclideanSpace ℝ (Fin n)) +
        t • (J_P ⟨y, hyP⟩ : EuclideanSpace ℝ (Fin n)) := by
      rw [hz_sub, map_add, map_smul, map_smul]; rfl
    dsimp [e₃, e₁, e₂, lam₁, lam₂]
    rw [hJP_z, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2
    · field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hz]
    · field_simp [norm_ne_zero_iff.mpr hy, norm_ne_zero_iff.mpr hz]
  -- Slice volumes `v₁, v₂, v₃`
  let v₁ := sliceVol K e₁ wBasis
  let v₂ := sliceVol K e₂ wBasis
  let v₃ := sliceVol K e₃ wBasis
  have hp1 := sliceVol_concave_props hm K e₁ he₁_norm hW_e₁ wBasis
  have hp2 := sliceVol_concave_props hm K e₂ he₂_norm hW_e₂ wBasis
  have hp3 := sliceVol_concave_props hm K e₃ he₃_norm hW_e₃ wBasis
  let R₁ := sSup {r : ℝ | 0 ≤ r ∧ (sliceSet K e₁ wBasis r).Nonempty}
  let R₂ := sSup {r : ℝ | 0 ≤ r ∧ (sliceSet K e₂ wBasis r).Nonempty}
  let R₃ := sSup {r : ℝ | 0 ≤ r ∧ (sliceSet K e₃ wBasis r).Nonempty}
  have h_sec1 : ∫ r in Set.Ioi (0 : ℝ), v₁ r = ‖x‖ / 2 := by
    have h := sectionVolume_eq_slice_integral hn hm_eq K hx e₁ he₁_norm he₁_orth hW_x hW_e₁ wBasis
    linarith
  have h_sec2 : ∫ r in Set.Ioi (0 : ℝ), v₂ r = ‖y‖ / 2 := by
    have h := sectionVolume_eq_slice_integral hn hm_eq K hy e₂ he₂_norm he₂_orth hW_y hW_e₂ wBasis
    linarith
  have h_sec3 : sectionVolume K z = 2 * ∫ r in Set.Ioi (0 : ℝ), v₃ r :=
    sectionVolume_eq_slice_integral hn hm_eq K hz e₃ he₃_norm he₃_orth hW_z hW_e₃ wBasis
  have h_int_v : ∀ (e : EuclideanSpace ℝ (Fin n)), ‖e‖ = 1 → (∀ w ∈ W, ⟪e, w⟫ = 0) →
      IntegrableOn (sliceVol K e wBasis) (Set.Ioi 0) := by
    intro e he_n he_W
    obtain ⟨R, hR⟩ := K.bounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have h_props := sliceVol_concave_props hm K e he_n he_W wBasis
    let R_e := sSup {r : ℝ | 0 ≤ r ∧ (sliceSet K e wBasis r).Nonempty}
    rw [← Set.Ioc_union_Ioi_eq_Ioi h_props.1.le, integrableOn_union]
    constructor
    · have h_bdd : ∀ r : ℝ, 0 < r → sliceVol K e wBasis r ≤
          (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (max R 0))).toReal := by
        intro r _
        unfold sliceVol
        refine ENNReal.toReal_mono (isCompact_closedBall _ _).measure_lt_top.ne (measure_mono fun ξ hξ => ?_)
        have h_norm : ‖r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hξ
        have h_wnorm : ‖(wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ = ‖ξ‖ := wBasis.repr.symm.norm_map ξ
        have h_sq : ‖r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ ^ 2 = r ^ 2 + ‖ξ‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he_n, one_pow,
            mul_one, real_inner_smul_left, he_W _ (wBasis.repr.symm ξ).2, mul_zero, h_wnorm]; ring
        have h_le : ‖ξ‖ ≤ ‖r • e + (wBasis.repr.symm ξ : EuclideanSpace ℝ (Fin n))‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h_sq]; nlinarith [sq_nonneg r]
        simpa [Metric.mem_closedBall, dist_zero_right] using h_le.trans (h_norm.trans (le_max_left R 0))
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have h_meas_v : AEStronglyMeasurable (sliceVol K e wBasis) (volume.restrict (Set.Ioo 0 R_e)) := by
        refine (h_props.2.2.1.mono ?_).aestronglyMeasurable measurableSet_Ioo
        intro r hr; exact ⟨by linarith [hr.1, h_props.1], hr.2⟩
      refine (integrableOn_const (C := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (max R 0))).toReal)
        (hs := Real.volume_Ioo.trans_lt ENNReal.ofReal_lt_top |>.ne)).mono' h_meas_v ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_of_nonneg (by unfold sliceVol; exact ENNReal.toReal_nonneg)]
      exact h_bdd r hr.1
    · exact integrableOn_zero.congr_fun (fun r hr => (h_props.2.2.2 r (by
        rw [abs_of_pos (lt_trans h_props.1 hr)]; exact hr)).symm) measurableSet_Ioi
  have h_iv1 := h_int_v e₁ he₁_norm hW_e₁
  have h_iv2 := h_int_v e₂ he₂_norm hW_e₂
  have h_iv3 := h_int_v e₃ he₃_norm hW_e₃
  obtain ⟨r₁, hr₁_mem, hr₁_strict, hr₁_cont, hr₁_eq, hr₁_deriv⟩ :=
    cumulative_inv_deriv hp1.1 (norm_pos_iff.mpr hx) hp1.2.1 hp1.2.2.1
      (fun _ => ENNReal.toReal_nonneg) h_iv1 (fun r hr => hp1.2.2.2 r (by
        rw [abs_of_pos (lt_trans hp1.1 hr)]; exact hr)) h_sec1
  obtain ⟨r₂, hr₂_mem, hr₂_strict, hr₂_cont, hr₂_eq, hr₂_deriv⟩ :=
    cumulative_inv_deriv hp2.1 (norm_pos_iff.mpr hy) hp2.2.1 hp2.2.2.1
      (fun _ => ENNReal.toReal_nonneg) h_iv2 (fun r hr => hp2.2.2.2 r (by
        rw [abs_of_pos (lt_trans hp2.1 hr)]; exact hr)) h_sec2
  let r₃ : ℝ → ℝ := fun u => (lam₁ / r₁ u + lam₂ / r₂ u)⁻¹
  let r₃' : ℝ → ℝ := fun u => (r₃ u) ^ 2 *
    (lam₁ * (‖x‖ / v₁ (r₁ u)) / (r₁ u) ^ 2 + lam₂ * (‖y‖ / v₂ (r₂ u)) / (r₂ u) ^ 2)
  have hr₃_mem : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), r₃ u ∈ Set.Ioo 0 R₃ := by
    intro u hu
    have h1 := hr₁_mem u hu
    have h2 := hr₂_mem u hu
    have hr3_pos : 0 < r₃ u := by dsimp [r₃]; positivity [h1.1, h2.1]
    refine ⟨hr3_pos, ?_⟩
    let u' := (u + 1 / 2) / 2
    have hu' : u' ∈ Set.Ioo (0 : ℝ) (1 / 2) := by dsimp [u']; exact ⟨by linarith [hu.1, hu.2], by linarith [hu.2]⟩
    have hu_lt : u < u' := by dsimp [u']; linarith [hu.2]
    have h1_lt : r₁ u < r₁ u' := hr₁_strict hu hu' hu_lt
    have h2_lt : r₂ u < r₂ u' := hr₂_strict hu hu' hu_lt
    have h1' := hr₁_mem u' hu'
    have h2' := hr₂_mem u' hu'
    have hr3_lt : r₃ u < r₃ u' := by
      dsimp [r₃]
      rw [inv_lt_inv₀ (add_pos (div_pos hlam₁ h1.1) (div_pos hlam₂ h2.1))
        (add_pos (div_pos hlam₁ h1'.1) (div_pos hlam₂ h2'.1))]
      exact add_lt_add (div_lt_div_of_pos_left hlam₁ h1.1 h1_lt) (div_lt_div_of_pos_left hlam₂ h2.1 h2_lt)
    have hr3'_le : r₃ u' ≤ R₃ := by
      have h_ne1 : (sliceSet K e₁ wBasis (r₁ u')).Nonempty := by
        by_contra h_emp
        rw [Set.not_nonempty_iff_eq_empty] at h_emp
        have h0 : v₁ (r₁ u') = 0 := by simp [v₁, sliceVol, h_emp]
        linarith [hp1.2.1 (r₁ u') ⟨by linarith [h1'.1, hp1.1], h1'.2⟩]
      have h_ne2 : (sliceSet K e₂ wBasis (r₂ u')).Nonempty := by
        by_contra h_emp
        rw [Set.not_nonempty_iff_eq_empty] at h_emp
        have h0 : v₂ (r₂ u') = 0 := by simp [v₂, sliceVol, h_emp]
        linarith [hp2.2.1 (r₂ u') ⟨by linarith [h2'.1, hp2.1], h2'.2⟩]
      have h_sub := sliceSet_nonempty_convex_comb K e₁ e₂ e₃ hlam₁ hlam₂ h1'.1 h2'.1 he₃_eq wBasis
      have h_ne3 : (sliceSet K e₃ wBasis (r₃ u')).Nonempty :=
        ((h_ne1.smul_set).add (h_ne2.smul_set)).mono h_sub
      have h_bdd3 : BddAbove {r : ℝ | 0 ≤ r ∧ (sliceSet K e₃ wBasis r).Nonempty} := by
        obtain ⟨Rmax, hRmax⟩ := K.bounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
        refine ⟨max Rmax 0, fun r hr => ?_⟩
        obtain ⟨ξ', hξ'⟩ := hr.2
        have h_norm : ‖r • e₃ + (wBasis.repr.symm ξ' : EuclideanSpace ℝ (Fin n))‖ ≤ Rmax := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hRmax hξ'
        have h_wnorm : ‖(wBasis.repr.symm ξ' : EuclideanSpace ℝ (Fin n))‖ = ‖ξ'‖ := wBasis.repr.symm.norm_map ξ'
        have h_sq : ‖r • e₃ + (wBasis.repr.symm ξ' : EuclideanSpace ℝ (Fin n))‖ ^ 2 = r ^ 2 + ‖ξ'‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₃_norm, one_pow,
            mul_one, real_inner_smul_left, hW_e₃ _ (wBasis.repr.symm ξ').2, mul_zero, h_wnorm]; ring
        have hr_le : r ≤ ‖r • e₃ + (wBasis.repr.symm ξ' : EuclideanSpace ℝ (Fin n))‖ := by
          rw [← sq_le_sq₀ hr.1 (norm_nonneg _), h_sq]; nlinarith [sq_nonneg ‖ξ'‖]
        exact hr_le.trans (h_norm.trans (le_max_left Rmax 0))
      have h_mem3 : r₃ u' ∈ {r : ℝ | 0 ≤ r ∧ (sliceSet K e₃ wBasis r).Nonempty} :=
        ⟨(by dsimp [r₃]; positivity [h1'.1, h2'.1]), h_ne3⟩
      exact le_csSup h_bdd3 h_mem3
    exact lt_of_lt_of_le hr3_lt hr3'_le
  have h_delta_bound : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ‖z‖ * (1 / 2 - 2 * δ) ≤ ∫ r in Set.Ioi (0 : ℝ), v₃ r := by
    intro δ hδ0 hδ1
    let a := δ
    let b := 1 / 2 - δ
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have h_sub_Ioo : Set.uIcc a b ⊆ Set.Ioo (0 : ℝ) (1 / 2) := by
      rw [Set.uIcc_of_le hab]
      intro u hu
      dsimp [a, b] at hu
      exact ⟨by linarith [hu.1, hδ0], by linarith [hu.2, hδ0]⟩
    have hr₃_deriv : ∀ u ∈ Set.uIcc a b, HasDerivAt r₃ (r₃' u) u := by
      intro u hu
      have hu' := h_sub_Ioo hu
      have h1 := hr₁_mem u hu'
      have h2 := hr₂_mem u hu'
      have hd1 := hr₁_deriv u hu'
      have hd2 := hr₂_deriv u hu'
      have hd_inv1 : HasDerivAt (fun s => lam₁ / r₁ s) (-lam₁ * (‖x‖ / v₁ (r₁ u)) / (r₁ u) ^ 2) u := by
        have := (hasDerivAt_const u lam₁).div hd1 h1.1.ne'
        convert this using 1; ring
      have hd_inv2 : HasDerivAt (fun s => lam₂ / r₂ s) (-lam₂ * (‖y‖ / v₂ (r₂ u)) / (r₂ u) ^ 2) u := by
        have := (hasDerivAt_const u lam₂).div hd2 h2.1.ne'
        convert this using 1; ring
      have hd_sum := hd_inv1.add hd_inv2
      have h_ne0 : lam₁ / r₁ u + lam₂ / r₂ u ≠ 0 :=
        (add_pos (div_pos hlam₁ h1.1) (div_pos hlam₂ h2.1)).ne'
      have hd_rec := hd_sum.inv h_ne0
      convert hd_rec using 1
      dsimp [r₃', r₃]
      field_simp [h_ne0]
      ring
    have hr₃'_cont : ContinuousOn r₃' (Set.uIcc a b) := by
      have h1_pos : ∀ u ∈ Set.uIcc a b, r₁ u ≠ 0 := fun u hu => (hr₁_mem u (h_sub_Ioo hu)).1.ne'
      have h2_pos : ∀ u ∈ Set.uIcc a b, r₂ u ≠ 0 := fun u hu => (hr₂_mem u (h_sub_Ioo hu)).1.ne'
      have hv1_ne : ∀ u ∈ Set.uIcc a b, v₁ (r₁ u) ≠ 0 := fun u hu =>
        (hp1.2.1 (r₁ u) ⟨by linarith [(hr₁_mem u (h_sub_Ioo hu)).1, hp1.1], (hr₁_mem u (h_sub_Ioo hu)).2⟩).ne'
      have hv2_ne : ∀ u ∈ Set.uIcc a b, v₂ (r₂ u) ≠ 0 := fun u hu =>
        (hp2.2.1 (r₂ u) ⟨by linarith [(hr₂_mem u (h_sub_Ioo hu)).1, hp2.1], (hr₂_mem u (h_sub_Ioo hu)).2⟩).ne'
      have hc1 : ContinuousOn r₁ (Set.uIcc a b) := hr₁_cont.mono h_sub_Ioo
      have hc2 : ContinuousOn r₂ (Set.uIcc a b) := hr₂_cont.mono h_sub_Ioo
      have hc3 : ContinuousOn r₃ (Set.uIcc a b) :=
        ((continuousOn_const.div hc1 h1_pos).add (continuousOn_const.div hc2 h2_pos)).inv₀
          (fun u hu => (by positivity [(hr₁_mem u (h_sub_Ioo hu)).1, (hr₂_mem u (h_sub_Ioo hu)).1] :
            0 < lam₁ / r₁ u + lam₂ / r₂ u).ne')
      have hcv1 : ContinuousOn (fun u => v₁ (r₁ u)) (Set.uIcc a b) :=
        hp1.2.2.1.comp hc1 (fun u hu => ⟨by linarith [(hr₁_mem u (h_sub_Ioo hu)).1, hp1.1], (hr₁_mem u (h_sub_Ioo hu)).2⟩)
      have hcv2 : ContinuousOn (fun u => v₂ (r₂ u)) (Set.uIcc a b) :=
        hp2.2.2.1.comp hc2 (fun u hu => ⟨by linarith [(hr₂_mem u (h_sub_Ioo hu)).1, hp2.1], (hr₂_mem u (h_sub_Ioo hu)).2⟩)
      refine (hc3.pow 2).mul ?_
      exact ((continuousOn_const.mul (continuousOn_const.div hcv1 hv1_ne)).div (hc1.pow 2)
        (fun u hu => pow_ne_zero 2 (h1_pos u hu))).add
        ((continuousOn_const.mul (continuousOn_const.div hcv2 hv2_ne)).div (hc2.pow 2)
        (fun u hu => pow_ne_zero 2 (h2_pos u hu)))
    have hv3_cont : ContinuousOn v₃ (r₃ '' Set.uIcc a b) := by
      refine hp3.2.2.1.mono ?_
      rintro _ ⟨u, hu, rfl⟩
      have h3 := hr₃_mem u (h_sub_Ioo hu)
      exact ⟨by linarith [h3.1, hp3.1], h3.2⟩
    have h_subst := intervalIntegral.integral_comp_mul_deriv' hr₃_deriv hr₃'_cont hv3_cont
    have h_pointwise : ∀ u ∈ Set.Icc a b, ‖z‖ ≤ (v₃ ∘ r₃) u * r₃' u := by
      intro u hu
      have hu' := h_sub_Ioo (by rwa [Set.uIcc_of_le hab])
      have h1 := hr₁_mem u hu'
      have h2 := hr₂_mem u hu'
      have hv1_pos : 0 < v₁ (r₁ u) := hp1.2.1 (r₁ u) ⟨by linarith [h1.1, hp1.1], h1.2⟩
      have hv2_pos : 0 < v₂ (r₂ u) := hp2.2.1 (r₂ u) ⟨by linarith [h2.1, hp2.1], h2.2⟩
      have h_ne1 : (sliceSet K e₁ wBasis (r₁ u)).Nonempty := by
        by_contra h_emp; rw [Set.not_nonempty_iff_eq_empty] at h_emp
        have : v₁ (r₁ u) = 0 := by simp [v₁, sliceVol, h_emp]
        linarith
      have h_ne2 : (sliceSet K e₂ wBasis (r₂ u)).Nonempty := by
        by_contra h_emp; rw [Set.not_nonempty_iff_eq_empty] at h_emp
        have : v₂ (r₂ u) = 0 := by simp [v₂, sliceVol, h_emp]
        linarith
      have h_bm := sliceVol_bm_ineq hm K e₁ e₂ e₃ hlam₁ hlam₂ h1.1 h2.1 he₃_eq wBasis h_ne1 h_ne2
      let θ := (lam₂ * r₁ u) / (lam₁ * r₂ u + lam₂ * r₁ u)
      let p₁ := 1 - θ
      let p₂ := θ
      have hp1_nonneg : 0 ≤ p₁ := by
        have : p₁ = (lam₁ * r₂ u) / (lam₁ * r₂ u + lam₂ * r₁ u) := by
          dsimp [p₁, θ]; field_simp [(add_pos (mul_pos hlam₁ h2.1) (mul_pos hlam₂ h1.1)).ne']; ring
        rw [this]; positivity [h1.1, h2.1]
      have hp2_nonneg : 0 ≤ p₂ := by dsimp [p₂, θ]; positivity [h1.1, h2.1]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have h_v3_ge : (p₁ * (v₁ (r₁ u)) ^ (1 / (m : ℝ)) + p₂ * (v₂ (r₂ u)) ^ (1 / (m : ℝ))) ^ m ≤
          v₃ (r₃ u) := by
        have h_rpow := Real.rpow_le_rpow (by positivity) h_bm hm_pos.le
        rw [← Real.rpow_mul (by unfold sliceVol; exact ENNReal.toReal_nonneg),
          one_div_mul_cancel hm_pos.ne', Real.rpow_one, Real.rpow_natCast] at h_rpow
        exact h_rpow
      have h_r3'_eq : r₃' u = ‖z‖ * (p₁ ^ 2 / ((1 - t) * v₁ (r₁ u)) + p₂ ^ 2 / (t * v₂ (r₂ u))) := by
        have hden1 : lam₁ * r₂ u + lam₂ * r₁ u ≠ 0 :=
          (add_pos (mul_pos hlam₁ h2.1) (mul_pos hlam₂ h1.1)).ne'
        have hden2 : lam₁ / r₁ u + lam₂ / r₂ u ≠ 0 :=
          (add_pos (div_pos hlam₁ h1.1) (div_pos hlam₂ h2.1)).ne'
        have hp1_eq : p₁ = lam₁ * r₃ u / r₁ u := by
          have : p₁ = (lam₁ * r₂ u) / (lam₁ * r₂ u + lam₂ * r₁ u) := by
            dsimp [p₁, θ]; field_simp [hden1]; ring
          rw [this]; dsimp [r₃]; field_simp [h1.1.ne', h2.1.ne', hden1, hden2]
        have hp2_eq : p₂ = lam₂ * r₃ u / r₂ u := by
          dsimp [p₂, θ, r₃]; field_simp [h1.1.ne', h2.1.ne', hden1, hden2]
        dsimp [r₃']
        rw [hp1_eq, hp2_eq]
        dsimp [lam₁, lam₂]
        field_simp [h1.1.ne', h2.1.ne', (norm_pos_iff.mpr hx).ne', (norm_pos_iff.mpr hy).ne',
          (norm_pos_iff.mpr hz).ne', (sub_pos.mpr ht1).ne', ht0.ne', hv1_pos.ne', hv2_pos.ne']
      have h_pt := busemann_pointwise_ineq hm ht0 ht1 hp1_nonneg hp2_nonneg (by ring) hv1_pos hv2_pos
      have h_r3'_nonneg : 0 ≤ r₃' u := by
        rw [h_r3'_eq]; positivity [norm_nonneg z, sub_pos.mpr ht1]
      calc ‖z‖ = ‖z‖ * 1 := (mul_one _).symm
        _ ≤ ‖z‖ * ((p₁ * (v₁ (r₁ u)) ^ (1 / (m : ℝ)) + p₂ * (v₂ (r₂ u)) ^ (1 / (m : ℝ))) ^ m *
            (p₁ ^ 2 / ((1 - t) * v₁ (r₁ u)) + p₂ ^ 2 / (t * v₂ (r₂ u)))) :=
          mul_le_mul_of_nonneg_left h_pt (norm_nonneg z)
        _ = (p₁ * (v₁ (r₁ u)) ^ (1 / (m : ℝ)) + p₂ * (v₂ (r₂ u)) ^ (1 / (m : ℝ))) ^ m * r₃' u := by
          rw [h_r3'_eq]; ring
        _ ≤ (v₃ ∘ r₃) u * r₃' u := mul_le_mul_of_nonneg_right h_v3_ge h_r3'_nonneg
    have h_int_ge : ‖z‖ * (1 / 2 - 2 * δ) ≤ ∫ u in a..b, (v₃ ∘ r₃) u * r₃' u := by
      have h_const : ∫ _u in a..b, ‖z‖ = ‖z‖ * (1 / 2 - 2 * δ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [a, b]; ring
      rw [← h_const]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const ?_ h_pointwise
      exact (hv3_cont.comp (by
        have h1_pos : ∀ u ∈ Set.uIcc a b, r₁ u ≠ 0 := fun u hu => (hr₁_mem u (h_sub_Ioo hu)).1.ne'
        have h2_pos : ∀ u ∈ Set.uIcc a b, r₂ u ≠ 0 := fun u hu => (hr₂_mem u (h_sub_Ioo hu)).1.ne'
        exact ((continuousOn_const.div (hr₁_cont.mono h_sub_Ioo) h1_pos).add
          (continuousOn_const.div (hr₂_cont.mono h_sub_Ioo) h2_pos)).inv₀
          (fun u hu => (by positivity [(hr₁_mem u (h_sub_Ioo hu)).1, (hr₂_mem u (h_sub_Ioo hu)).1] :
            0 < lam₁ / r₁ u + lam₂ / r₂ u).ne')) (Set.mapsTo_image r₃ _)).mul hr₃'_cont |>.intervalIntegrable
    rw [h_subst] at h_int_ge
    have ha_mem := hr₃_mem a (h_sub_Ioo (Set.left_mem_uIcc))
    have hb_mem := hr₃_mem b (h_sub_Ioo (Set.right_mem_uIcc))
    have hr3_ab : r₃ a ≤ r₃ b := by
      dsimp [r₃]
      rw [inv_le_inv₀
        (add_pos (div_pos hlam₁ (hr₁_mem a (h_sub_Ioo Set.left_mem_uIcc)).1)
          (div_pos hlam₂ (hr₂_mem a (h_sub_Ioo Set.left_mem_uIcc)).1))
        (add_pos (div_pos hlam₁ (hr₁_mem b (h_sub_Ioo Set.right_mem_uIcc)).1)
          (div_pos hlam₂ (hr₂_mem b (h_sub_Ioo Set.right_mem_uIcc)).1))]
      rcases eq_or_lt_of_le hab with h_eq | h_lt
      · rw [h_eq]
      · exact add_le_add
          (div_le_div_of_nonneg_left hlam₁.le (hr₁_mem a (h_sub_Ioo Set.left_mem_uIcc)).1
            (hr₁_strict (h_sub_Ioo Set.left_mem_uIcc) (h_sub_Ioo Set.right_mem_uIcc) h_lt).le)
          (div_le_div_of_nonneg_left hlam₂.le (hr₂_mem a (h_sub_Ioo Set.left_mem_uIcc)).1
            (hr₂_strict (h_sub_Ioo Set.left_mem_uIcc) (h_sub_Ioo Set.right_mem_uIcc) h_lt).le)
    have h_le_Ioi : ∫ r in r₃ a..r₃ b, v₃ r ≤ ∫ r in Set.Ioi (0 : ℝ), v₃ r := by
      rw [intervalIntegral.integral_of_le hr3_ab]
      exact setIntegral_mono_set h_iv3 (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
        (Filter.Eventually.of_forall fun r hr => lt_of_lt_of_le ha_mem.1 hr.1.le)
    exact h_int_ge.trans h_le_Ioi
  have h_half : ‖z‖ / 2 ≤ ∫ r in Set.Ioi (0 : ℝ), v₃ r := by
    have h_tend : Filter.Tendsto (fun k : ℕ => ‖z‖ * (1 / 2 - 2 * (1 / ((k : ℝ) + 5))))
        Filter.atTop (𝓝 (‖z‖ / 2)) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 5)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop 5 (tendsto_natCast_atTop_atTop (R := ℝ)))
      have h1 := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul h0)).const_mul ‖z‖
      simpa [div_eq_mul_inv] using h1
    refine le_of_tendsto' h_tend fun k => ?_
    exact h_delta_bound (1 / ((k : ℝ) + 5)) (by positivity) (by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
  rw [h_sec3]; linarith

end HigherDim

/-- Busemann's theorem: for any centrally symmetric compact convex body `K ⊆ ℝ^n` (`n ≥ 2`)
containing `0` in its interior, `x ↦ ‖x‖ / vol_{n-1}(K ∩ x⊥)` is subadditive. -/
theorem busemannNorm_add_le {n : ℕ} (hn : 2 ≤ n) (K : SymmetricConvexBody n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    busemannNorm K (x + y) ≤ busemannNorm K x + busemannNorm K y := by
  by_cases hn2 : n = 2
  · subst hn2; exact busemannNorm_add_le_two K x y
  · have hn3 : 3 ≤ n := by omega
    by_cases hx : x = 0
    · subst hx; simp [busemannNorm_zero]
    by_cases hy : y = 0
    · subst hy; simp [busemannNorm_zero]
    by_cases h_dep : ∃ c : ℝ, y = c • x
    · obtain ⟨c, rfl⟩ := h_dep
      have h_add : x + c • x = (1 + c) • x := by rw [add_smul, one_smul]
      rw [h_add,
        busemannNorm_smul (by omega) K (1 + c) x,
        busemannNorm_smul (by omega) K c x]
      nlinarith [abs_add_le (1 : ℝ) c, abs_one (α := ℝ), busemannNorm_nonneg (by omega) K x]
    · -- Normalize `x, y` to `x', y'` with `busemannNorm K x' = 1` and `busemannNorm K y' = 1`
      let a := busemannNorm K x
      let b := busemannNorm K y
      have ha_pos : 0 < a := lt_of_le_of_ne (busemannNorm_nonneg (by omega) K x)
        (Ne.symm ((busemannNorm_eq_zero_iff (by omega) K x).not.mpr hx))
      have hb_pos : 0 < b := lt_of_le_of_ne (busemannNorm_nonneg (by omega) K y)
        (Ne.symm ((busemannNorm_eq_zero_iff (by omega) K y).not.mpr hy))
      let x' := a⁻¹ • x
      let y' := b⁻¹ • y
      have hx' : x' ≠ 0 := smul_ne_zero (inv_ne_zero ha_pos.ne') hx
      have hy' : y' ≠ 0 := smul_ne_zero (inv_ne_zero hb_pos.ne') hy
      have h_indep' : ¬ ∃ c : ℝ, y' = c • x' := by
        rintro ⟨c, hc⟩
        apply h_dep
        refine ⟨b * c * a⁻¹, ?_⟩
        calc y = b • y' := by dsimp [y']; rw [smul_smul, mul_inv_cancel₀ hb_pos.ne', one_smul]
          _ = b • (c • (a⁻¹ • x)) := by rw [hc]
          _ = (b * c * a⁻¹) • x := by rw [smul_smul, smul_smul, mul_assoc]
      have hAx' : sectionVolume K x' = ‖x'‖ := by
        have h_norm1 : busemannNorm K x' = 1 := by
          dsimp [x']
          rw [busemannNorm_smul (by omega) K a⁻¹ x, abs_of_pos (inv_pos.mpr ha_pos),
            inv_mul_cancel₀ ha_pos.ne']
        simp only [busemannNorm, hx', ↓reduceIte] at h_norm1
        exact (div_eq_one_iff_eq (sectionVolume_pos (by omega) K hx').ne').mp h_norm1 |>.symm
      have hAy' : sectionVolume K y' = ‖y'‖ := by
        have h_norm1 : busemannNorm K y' = 1 := by
          dsimp [y']
          rw [busemannNorm_smul (by omega) K b⁻¹ y, abs_of_pos (inv_pos.mpr hb_pos),
            inv_mul_cancel₀ hb_pos.ne']
        simp only [busemannNorm, hy', ↓reduceIte] at h_norm1
        exact (div_eq_one_iff_eq (sectionVolume_pos (by omega) K hy').ne').mp h_norm1 |>.symm
      let t := b / (a + b)
      have ht0 : 0 < t := by dsimp [t]; positivity
      have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one (by linarith)]; linarith
      let z' := (1 - t) • x' + t • y'
      have h_two := busemann_two_plane_ineq hn3 K hx' hy' h_indep' hAx' hAy' ht0 ht1
      have h_sum_eq : x + y = (a + b) • z' := by
        dsimp [z', x', y', t]
        rw [smul_add, smul_smul, smul_smul]
        have h1 : (a + b) * (1 - b / (a + b)) * a⁻¹ = 1 := by field_simp; ring
        have h2 : (a + b) * (b / (a + b)) * b⁻¹ = 1 := by field_simp
        rw [smul_smul, h1, one_smul, smul_smul, h2, one_smul]
      rw [h_sum_eq, busemannNorm_smul (by omega) K (a + b) z', abs_of_pos (by linarith)]
      have hz'_le : busemannNorm K z' ≤ 1 := by
        by_cases hz' : z' = 0
        · rw [hz', busemannNorm_zero]; exact zero_le_one
        · simp only [busemannNorm, hz', ↓reduceIte]
          rw [div_le_one (sectionVolume_pos (by omega) K hz')]
          exact h_two
      calc (a + b) * busemannNorm K z' ≤ (a + b) * 1 := mul_le_mul_of_nonneg_left hz'_le (by linarith)
        _ = a + b := mul_one _

/-- Busemann's theorem packaged as a `Seminorm` on `ℝ^n` (together with `busemannNorm_eq_zero_iff`
showing positive definiteness, so `busemannNorm K` is a genuine norm). -/
noncomputable def busemannSeminorm {n : ℕ} (hn : 2 ≤ n) (K : SymmetricConvexBody n) :
    Seminorm ℝ (EuclideanSpace ℝ (Fin n)) where
  toFun := busemannNorm K
  map_zero' := busemannNorm_zero K
  add_le' := busemannNorm_add_le hn K
  neg' x := by simpa using busemannNorm_smul (by omega) K (-1) x
  smul' c x := busemannNorm_smul (by omega) K c x

end BusemannTheorem
