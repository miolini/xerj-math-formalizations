module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace GaussBonnetSphere

open scoped InnerProductSpace RealInnerProductSpace
open MeasureTheory

section SphereArea

abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The solid cone over a subset `A` of the sphere of radius `R` centered at `0`. -/
def sphericalCone (R : ℝ) (A : Set R3) : Set R3 :=
  {y : R3 | 0 < ‖y‖ ∧ ‖y‖ ≤ R ∧ (R / ‖y‖) • y ∈ A}

/-- The spherical surface area of `A ⊆ S²(R)` defined via the `3`-dimensional Lebesgue
volume of its radial cone: `Area(A) = (3 / R) * Vol(Cone_R(A))`. -/
noncomputable def sphereArea (R : ℝ) (A : Set R3) : ℝ :=
  (3 / R) * (volume (sphericalCone R A)).toReal

lemma sphereArea_nonneg (R : ℝ) (hR : 0 < R) (A : Set R3) :
    0 ≤ sphereArea R A := by
  unfold sphereArea
  positivity

private lemma sphericalCone_subset_closedBall (R : ℝ) (A : Set R3) :
    sphericalCone R A ⊆ Metric.closedBall 0 R :=
  fun _ ⟨_, h2, _⟩ => mem_closedBall_zero_iff.mpr h2

private lemma volume_sphericalCone_ne_top (R : ℝ) (A : Set R3) :
    volume (sphericalCone R A) ≠ ⊤ :=
  ne_top_of_le_ne_top measure_closedBall_lt_top.ne
    (measure_mono (sphericalCone_subset_closedBall R A))

lemma sphereArea_mono {R : ℝ} (hR : 0 < R) {A B : Set R3} (hAB : A ⊆ B) :
    sphereArea R A ≤ sphereArea R B := by
  unfold sphereArea
  have hcone : sphericalCone R A ⊆ sphericalCone R B := fun y ⟨h1, h2, h3⟩ => ⟨h1, h2, hAB h3⟩
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (volume_sphericalCone_ne_top R B) (measure_mono hcone)) (by positivity)

private lemma measurableSet_sphericalCone {R : ℝ} {A : Set R3} (hA : MeasurableSet A) :
    MeasurableSet (sphericalCone R A) := by
  have h1 : MeasurableSet {y : R3 | 0 < ‖y‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have h2 : MeasurableSet {y : R3 | ‖y‖ ≤ R} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hmap : Measurable (fun y : R3 => (R / ‖y‖) • y) :=
    (measurable_const.div continuous_norm.measurable).smul measurable_id
  have h3 : MeasurableSet {y : R3 | (R / ‖y‖) • y ∈ A} := hA.preimage hmap
  exact h1.inter (h2.inter h3)

lemma sphereArea_union {R : ℝ} (hR : 0 < R) {A B : Set R3}
    (_hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : sphereArea R (A ∩ B) = 0) :
    sphereArea R (A ∪ B) = sphereArea R A + sphereArea R B := by
  unfold sphereArea at hAB ⊢
  have hvol0 : volume (sphericalCone R (A ∩ B)) = 0 := by
    have h3R : (3 / R) ≠ 0 := (div_pos (by norm_num) hR).ne'
    have htoReal : (volume (sphericalCone R (A ∩ B))).toReal = 0 :=
      (mul_eq_zero.mp hAB).resolve_left h3R
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right
      (volume_sphericalCone_ne_top R (A ∩ B))
  have hcone_union : sphericalCone R (A ∪ B) = sphericalCone R A ∪ sphericalCone R B := by
    ext y; simp [sphericalCone, Set.mem_union, and_or_left]
  have hcone_inter : sphericalCone R (A ∩ B) = sphericalCone R A ∩ sphericalCone R B := by
    ext y; simp [sphericalCone, Set.mem_inter_iff]; tauto
  have hdisj : AEDisjoint volume (sphericalCone R A) (sphericalCone R B) := by
    rw [AEDisjoint, ← hcone_inter, hvol0]
  rw [hcone_union, measure_union₀ (measurableSet_sphericalCone hB).nullMeasurableSet hdisj,
    ENNReal.toReal_add (volume_sphericalCone_ne_top R A) (volume_sphericalCone_ne_top R B),
    mul_add]

lemma sphereArea_univ (R : ℝ) (hR : 0 < R) :
    sphereArea R (Metric.sphere 0 R) = 4 * Real.pi * R ^ 2 := by
  unfold sphereArea
  have hcone : sphericalCone R (Metric.sphere 0 R) = Metric.closedBall 0 R \ {0} := by
    ext y
    simp only [sphericalCone, Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right,
      Set.mem_sdiff, Metric.mem_closedBall, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h2, norm_pos_iff.mp h1⟩
    · rintro ⟨h2, hne⟩
      have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hne
      refine ⟨hpos, h2, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hpos.le),
        div_mul_cancel₀ _ hpos.ne']
  rw [hcone, measure_sdiff (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self hR.le))
    (measurableSet_singleton 0).nullMeasurableSet (by simp), measure_singleton, tsub_zero]
  simp only [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le]
  rw [ENNReal.toReal_ofReal (by positivity)]
  field_simp [hR.ne']

lemma sphereArea_greatCircle_eq_zero (R : ℝ) (hR : 0 < R) (n : R3) (hn : n ≠ 0) :
    sphereArea R {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x n = 0} = 0 := by
  unfold sphereArea
  let K : Submodule ℝ R3 := (Submodule.span ℝ {n})ᗮ
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hn_mem : n ∈ K := htop ▸ Submodule.mem_top
    have h0 : inner ℝ n n = 0 := hn_mem n (Submodule.mem_span_singleton_self n)
    exact hn (inner_self_eq_zero.mp h0)
  have hsub : sphericalCone R {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x n = 0} ⊆ K := by
    rintro y ⟨h1, _, _, hy⟩ z hz
    rw [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨t, rfl⟩
    rw [inner_smul_left]
    have hny : inner ℝ n y = 0 := by
      have h0 : (R / ‖y‖) * inner ℝ y n = 0 := by
        simpa [inner_smul_left] using hy
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h (div_pos hR h1).ne'
      · rw [real_inner_comm] at h; exact h
    rw [hny, mul_zero]
  have hvol0 : volume (sphericalCone R {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x n = 0}) = 0 :=
    measure_mono_null hsub (MeasureTheory.Measure.addHaar_submodule volume K hK_ne_top)
  rw [hvol0]
  simp

lemma sphereArea_map_linearIsometryEquiv (R : ℝ) (T : R3 ≃ₗᵢ[ℝ] R3) (A : Set R3) :
    sphereArea R (T '' A) = sphereArea R A := by
  unfold sphereArea
  have hcone : sphericalCone R (T '' A) = T '' sphericalCone R A := by
    ext y
    simp only [sphericalCone, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨h1, h2, x, hx, hTx⟩
      refine ⟨T.symm y, ⟨?_, ?_, ?_⟩, T.apply_symm_apply y⟩
      · simpa using h1
      · simpa using h2
      · have hnorm : ‖T.symm y‖ = ‖y‖ := T.symm.norm_map y
        rw [hnorm]
        have h3 : (R / ‖y‖) • T.symm y = x := by
          simpa [map_smul] using (congr_arg T.symm hTx).symm
        rw [h3]
        exact hx
    · rintro ⟨z, ⟨h1, h2, hz⟩, rfl⟩
      refine ⟨by simpa using h1, by simpa using h2, (R / ‖z‖) • z, hz, ?_⟩
      simp [map_smul]
  rw [hcone]
  have hvol : volume (T '' sphericalCone R A) = volume (sphericalCone R A) := by
    have him : (T '' sphericalCone R A) = T.symm ⁻¹' sphericalCone R A := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩; simpa using hz
      · intro hy; exact ⟨T.symm y, hy, T.apply_symm_apply y⟩
    rw [him]
    exact T.symm.measurePreserving.measure_preimage_emb T.symm.toHomeomorph.measurableEmbedding _
  rw [hvol]

lemma sphereArea_neg (R : ℝ) (A : Set R3) :
    sphereArea R ((-·) '' A) = sphereArea R A :=
  sphereArea_map_linearIsometryEquiv R (LinearIsometryEquiv.neg ℝ) A

end SphereArea

section LuneAndGirard

/-- A spherical lune on `S²(R)` bounded by two great-circle hemispheres with
inward unit normals `n₁, n₂`. -/
def sphereLune (R : ℝ) (n₁ n₂ : R3) : Set R3 :=
  {x : R3 | x ∈ Metric.sphere 0 R ∧ 0 ≤ inner ℝ x n₁ ∧ 0 ≤ inner ℝ x n₂}

/-- A spherical triangle on `S²(R)` bounded by three great-circle hemispheres with
inward unit normals `n₁, n₂, n₃`. -/
def sphereTriangle (R : ℝ) (n₁ n₂ n₃ : R3) : Set R3 :=
  {x : R3 | x ∈ Metric.sphere 0 R ∧ 0 ≤ inner ℝ x n₁ ∧ 0 ≤ inner ℝ x n₂ ∧ 0 ≤ inner ℝ x n₃}

private lemma measurableSet_halfSphere (R : ℝ) (n : R3) :
    MeasurableSet {x : R3 | x ∈ Metric.sphere 0 R ∧ 0 ≤ inner ℝ x n} := by
  rw [Set.ofPred_and]
  exact (Metric.isClosed_sphere (x := (0 : R3)) (ε := R)).measurableSet.inter
    (measurableSet_le measurable_const ((continuous_id.inner continuous_const).measurable))

private lemma measurableSet_lune (R : ℝ) (n₁ n₂ : R3) :
    MeasurableSet (sphereLune R n₁ n₂) := by
  have heq : sphereLune R n₁ n₂ =
      {x : R3 | x ∈ Metric.sphere 0 R ∧ 0 ≤ inner ℝ x n₁} ∩
      {x : R3 | x ∈ Metric.sphere 0 R ∧ 0 ≤ inner ℝ x n₂} := by
    ext x; simp [sphereLune]; tauto
  rw [heq]
  exact (measurableSet_halfSphere R n₁).inter (measurableSet_halfSphere R n₂)

private lemma measurableSet_triangle (R : ℝ) (n₁ n₂ n₃ : R3) :
    MeasurableSet (sphereTriangle R n₁ n₂ n₃) := by
  have heq : sphereTriangle R n₁ n₂ n₃ =
      sphereLune R n₁ n₂ ∩ {x : R3 | x ∈ Metric.sphere 0 R ∧ 0 ≤ inner ℝ x n₃} := by
    ext x; simp [sphereTriangle, sphereLune]; tauto
  rw [heq]
  exact (measurableSet_lune R n₁ n₂).inter (measurableSet_halfSphere R n₃)

private lemma sphereArea_hemisphere {R : ℝ} (hR : 0 < R) {n : R3} (hn : ‖n‖ = 1) :
    sphereArea R {x : R3 | x ∈ Metric.sphere 0 R ∧ 0 ≤ inner ℝ x n} = 2 * Real.pi * R ^ 2 := by
  let Hpos := {x : R3 | x ∈ Metric.sphere 0 R ∧ 0 ≤ inner ℝ x n}
  let Hneg := {x : R3 | x ∈ Metric.sphere 0 R ∧ 0 ≤ inner ℝ x (-n)}
  have hneg_eq : Hneg = (-·) '' Hpos := by
    ext x
    simp only [Hneg, Hpos, Set.mem_image, Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨hx, hnx⟩
      refine ⟨-x, ⟨by simpa using hx, ?_⟩, neg_neg x⟩
      simpa [inner_neg_left, inner_neg_right] using hnx
    · rintro ⟨y, ⟨hy, hny⟩, rfl⟩
      exact ⟨by simpa using hy, by simpa [inner_neg_left, inner_neg_right] using hny⟩
  have hunion : Hpos ∪ Hneg = Metric.sphere 0 R := by
    ext x
    simp only [Hpos, Hneg, Set.mem_union, Set.mem_ofPred_eq, inner_neg_right]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases le_total 0 (inner ℝ x n) with h | h
      · left; exact ⟨hx, h⟩
      · right; exact ⟨hx, by linarith⟩
  have hinter : Hpos ∩ Hneg = {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x n = 0} := by
    ext x
    simp only [Hpos, Hneg, Set.mem_inter_iff, Set.mem_ofPred_eq, inner_neg_right]
    constructor
    · rintro ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hx, by linarith⟩
    · rintro ⟨hx, h0⟩
      exact ⟨⟨hx, by linarith⟩, ⟨hx, by linarith⟩⟩
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn
  have harea_inter : sphereArea R (Hpos ∩ Hneg) = 0 := by
    rw [hinter]
    exact sphereArea_greatCircle_eq_zero R hR n hn0
  have hsum := sphereArea_union hR (measurableSet_halfSphere R n) (measurableSet_halfSphere R (-n)) harea_inter
  change sphereArea R (Hpos ∪ Hneg) = sphereArea R Hpos + sphereArea R Hneg at hsum
  rw [hunion, sphereArea_univ R hR, hneg_eq, sphereArea_neg] at hsum
  linarith

private noncomputable def rot2D (δ : ℝ) : R3 ≃ₗᵢ[ℝ] R3 where
  toFun x := !₂[Real.cos δ * x 0 - Real.sin δ * x 1,
                Real.sin δ * x 0 + Real.cos δ * x 1,
                x 2]
  invFun x := !₂[Real.cos δ * x 0 + Real.sin δ * x 1,
                 -Real.sin δ * x 0 + Real.cos δ * x 1,
                 x 2]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i; fin_cases i <;> simp
    · linear_combination (x 0) * (Real.cos_sq_add_sin_sq δ)
    · linear_combination (x 1) * (Real.cos_sq_add_sin_sq δ)
  right_inv x := by
    ext i; fin_cases i <;> simp
    · linear_combination (x 0) * (Real.cos_sq_add_sin_sq δ)
    · linear_combination (x 1) * (Real.cos_sq_add_sin_sq δ)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    linear_combination ((x 0) ^ 2 + (x 1) ^ 2) * (Real.cos_sq_add_sin_sq δ)

private def stdWedge (R a b : ℝ) : Set R3 :=
  {x : R3 | x ∈ Metric.sphere 0 R ∧
    0 ≤ Real.cos a * x 1 - Real.sin a * x 0 ∧
    0 ≤ Real.sin b * x 0 - Real.cos b * x 1}

private lemma measurableSet_stdWedge (R a b : ℝ) :
    MeasurableSet (stdWedge R a b) := by
  let n₁ : R3 := !₂[-Real.sin a, Real.cos a, 0]
  let n₂ : R3 := !₂[Real.sin b, -Real.cos b, 0]
  have heq : stdWedge R a b = sphereLune R n₁ n₂ := by
    ext x
    simp [stdWedge, sphereLune, PiLp.inner_apply, Fin.sum_univ_three, n₁, n₂]
  rw [heq]
  exact measurableSet_lune R n₁ n₂

private lemma rot2D_image_stdWedge (R a b δ : ℝ) :
    rot2D δ '' stdWedge R a b = stdWedge R (a + δ) (b + δ) := by
  have hfwd : ∀ (z : R3), rot2D δ z = !₂[Real.cos δ * z 0 - Real.sin δ * z 1,
      Real.sin δ * z 0 + Real.cos δ * z 1, z 2] := fun _ => rfl
  have hsymm : ∀ (z : R3), (rot2D δ).symm z = !₂[Real.cos δ * z 0 + Real.sin δ * z 1,
      -Real.sin δ * z 0 + Real.cos δ * z 1, z 2] := fun _ => rfl
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [Metric.mem_sphere, dist_zero_right] using hx
    · rw [hfwd]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_add, Real.sin_add]
      nlinarith [Real.cos_sq_add_sin_sq δ]
    · rw [hfwd]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_add, Real.sin_add]
      nlinarith [Real.cos_sq_add_sin_sq δ]
  · intro ⟨hy, h1, h2⟩
    refine ⟨(rot2D δ).symm y, ⟨?_, ?_, ?_⟩, (rot2D δ).apply_symm_apply y⟩
    · simpa [Metric.mem_sphere, dist_zero_right] using hy
    · rw [hsymm]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.cos_add, Real.sin_add] at h1
      linarith
    · rw [hsymm]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.cos_add, Real.sin_add] at h2
      linarith

private lemma sphereArea_stdWedge_eq_zero_of_eq {R : ℝ} (hR : 0 < R) (a : ℝ) :
    sphereArea R (stdWedge R a a) = 0 := by
  let n : R3 := !₂[Real.sin a, -Real.cos a, 0]
  have hn : n ≠ 0 := by
    intro h0
    have h1 : Real.sin a = 0 := by simpa [n] using congr_arg (fun v : R3 => v 0) h0
    have h2 : -Real.cos a = 0 := by simpa [n] using congr_arg (fun v : R3 => v 1) h0
    have hsq := Real.cos_sq_add_sin_sq a
    have h2' : Real.cos a = 0 := by linarith
    rw [h1, h2'] at hsq
    norm_num at hsq
  have hsub : stdWedge R a a ⊆ {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x n = 0} := by
    rintro x ⟨hx, h1, h2⟩
    refine ⟨hx, ?_⟩
    simp [PiLp.inner_apply, Fin.sum_univ_three, n]
    linarith
  exact le_antisymm
    ((sphereArea_mono hR hsub).trans (le_of_eq (sphereArea_greatCircle_eq_zero R hR n hn)))
    (sphereArea_nonneg R hR _)

private lemma sphereArea_stdWedge_add {R : ℝ} (hR : 0 < R) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hac : c - a ≤ Real.pi) :
    sphereArea R (stdWedge R a c) = sphereArea R (stdWedge R a b) + sphereArea R (stdWedge R b c) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [sphereArea_stdWedge_eq_zero_of_eq hR a, zero_add]
  rcases eq_or_lt_of_le hbc with rfl | hbc_lt
  · rw [sphereArea_stdWedge_eq_zero_of_eq hR b, add_zero]
  have hsin_ba : 0 < Real.sin (b - a) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_cb : 0 < Real.sin (c - b) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_ca : 0 ≤ Real.sin (c - a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hac
  have hunion : stdWedge R a c = stdWedge R a b ∪ stdWedge R b c := by
    ext x
    simp only [stdWedge, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, ha, hc⟩
      by_cases hb : 0 ≤ Real.sin b * x 0 - Real.cos b * x 1
      · left; exact ⟨hx, ha, hb⟩
      · right; exact ⟨hx, by linarith, hc⟩
    · rintro (⟨hx, ha, hb⟩ | ⟨hx, hb, hc⟩)
      · refine ⟨hx, ha, ?_⟩
        have hid : Real.sin (b - a) * (Real.sin c * x 0 - Real.cos c * x 1) =
            Real.sin (c - a) * (Real.sin b * x 0 - Real.cos b * x 1) +
            Real.sin (c - b) * (Real.cos a * x 1 - Real.sin a * x 0) := by
          simp only [Real.sin_sub]
          ring
        have hrhs : 0 ≤ Real.sin (b - a) * (Real.sin c * x 0 - Real.cos c * x 1) := by
          rw [hid]
          exact add_nonneg (mul_nonneg hsin_ca hb) (mul_nonneg hsin_cb.le ha)
        exact nonneg_of_mul_nonneg_right hrhs hsin_ba
      · refine ⟨hx, ?_, hc⟩
        have hid : Real.sin (c - b) * (Real.cos a * x 1 - Real.sin a * x 0) =
            Real.sin (c - a) * (Real.cos b * x 1 - Real.sin b * x 0) +
            Real.sin (b - a) * (Real.sin c * x 0 - Real.cos c * x 1) := by
          simp only [Real.sin_sub]
          ring
        have hrhs : 0 ≤ Real.sin (c - b) * (Real.cos a * x 1 - Real.sin a * x 0) := by
          rw [hid]
          exact add_nonneg (mul_nonneg hsin_ca hb) (mul_nonneg hsin_ba.le hc)
        exact nonneg_of_mul_nonneg_right hrhs hsin_cb
  have hinter : stdWedge R a b ∩ stdWedge R b c ⊆ stdWedge R b b := by
    rintro x ⟨⟨hx, _, hb1⟩, ⟨_, hb2, _⟩⟩
    exact ⟨hx, hb2, hb1⟩
  have harea_inter : sphereArea R (stdWedge R a b ∩ stdWedge R b c) = 0 :=
    le_antisymm
      ((sphereArea_mono hR hinter).trans (le_of_eq (sphereArea_stdWedge_eq_zero_of_eq hR b)))
      (sphereArea_nonneg R hR _)
  rw [hunion]
  exact sphereArea_union hR (measurableSet_stdWedge R a b) (measurableSet_stdWedge R b c) harea_inter

private lemma sphereArea_stdWedge_nat_div {R : ℝ} (hR : 0 < R) (n : ℕ) (hn : 0 < n) :
    ∀ k : ℕ, k ≤ n →
      sphereArea R (stdWedge R (-Real.pi / 2) (-Real.pi / 2 + k * (Real.pi / n))) =
        k * sphereArea R (stdWedge R (Real.pi / 2 - Real.pi / n) (Real.pi / 2)) := by
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, sphereArea_stdWedge_eq_zero_of_eq hR]
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hadd := sphereArea_stdWedge_add hR (a := -Real.pi / 2)
      (b := -Real.pi / 2 + k * (Real.pi / n))
      (c := -Real.pi / 2 + (k + 1 : ℕ) * (Real.pi / n))
      (le_add_of_nonneg_right (by positivity))
      (by have : (k : ℝ) ≤ (k + 1 : ℕ) := by norm_cast; omega
          nlinarith [div_nonneg Real.pi_nonneg (Nat.cast_nonneg n)])
      (by have hkn : ((k + 1 : ℕ) : ℝ) ≤ n := by norm_cast
          have hn' : (0 : ℝ) < n := by norm_cast
          calc -Real.pi / 2 + (k + 1 : ℕ) * (Real.pi / n) - (-Real.pi / 2)
              = ((k + 1 : ℕ) : ℝ) / n * Real.pi := by ring
            _ ≤ 1 * Real.pi := by gcongr; exact (div_le_one hn').mpr hkn
            _ = Real.pi := one_mul _)
    rw [hadd, ih hk_le]
    have hrot : stdWedge R (-Real.pi / 2 + k * (Real.pi / n))
          (-Real.pi / 2 + (k + 1 : ℕ) * (Real.pi / n)) =
        rot2D (-Real.pi + (k + 1 : ℕ) * (Real.pi / n)) ''
          stdWedge R (Real.pi / 2 - Real.pi / n) (Real.pi / 2) := by
      rw [rot2D_image_stdWedge]
      congr 1 <;> push_cast <;> ring
    rw [hrot, sphereArea_map_linearIsometryEquiv]
    push_cast
    ring

private lemma sphereArea_stdLune_pi {R : ℝ} (hR : 0 < R) :
    sphereArea R (stdWedge R (-Real.pi / 2) (Real.pi / 2)) = 2 * Real.pi * R ^ 2 := by
  let e₀ : R3 := !₂[1, 0, 0]
  have he₀ : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, e₀]
  have heq : stdWedge R (-Real.pi / 2) (Real.pi / 2) =
      {x : R3 | x ∈ Metric.sphere 0 R ∧ 0 ≤ inner ℝ x e₀} := by
    ext x
    simp [stdWedge, PiLp.inner_apply, Fin.sum_univ_three, e₀, neg_div]
  rw [heq]
  exact sphereArea_hemisphere hR he₀

private lemma sphereArea_stdLune {R : ℝ} (hR : 0 < R) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    sphereArea R (stdWedge R (Real.pi / 2 - θ) (Real.pi / 2)) = 2 * θ * R ^ 2 := by
  have hrat : ∀ n : ℕ, 0 < n → ∀ k : ℕ, k ≤ n →
      sphereArea R (stdWedge R (Real.pi / 2 - k * (Real.pi / n)) (Real.pi / 2)) =
        2 * (k * (Real.pi / n)) * R ^ 2 := by
    intro n hn k hk
    have hn_eq := sphereArea_stdWedge_nat_div hR n hn n le_rfl
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hfull : -Real.pi / 2 + (n : ℝ) * (Real.pi / n) = Real.pi / 2 := by
      field_simp [hn_pos]; ring
    rw [hfull, sphereArea_stdLune_pi hR] at hn_eq
    have hunit : sphereArea R (stdWedge R (Real.pi / 2 - Real.pi / n) (Real.pi / 2)) =
        2 * (Real.pi / n) * R ^ 2 := by
      calc sphereArea R (stdWedge R (Real.pi / 2 - Real.pi / n) (Real.pi / 2))
          = ((n : ℝ) * sphereArea R (stdWedge R (Real.pi / 2 - Real.pi / n) (Real.pi / 2))) / n := by
            field_simp [hn_pos]
        _ = (2 * Real.pi * R ^ 2) / n := by rw [hn_eq]
        _ = 2 * (Real.pi / n) * R ^ 2 := by ring
    have hk_eq := sphereArea_stdWedge_nat_div hR n hn k hk
    have hrot : stdWedge R (Real.pi / 2 - k * (Real.pi / n)) (Real.pi / 2) =
        rot2D (Real.pi - k * (Real.pi / n)) ''
          stdWedge R (-Real.pi / 2) (-Real.pi / 2 + k * (Real.pi / n)) := by
      rw [rot2D_image_stdWedge]
      congr 1 <;> ring
    rw [hrot, sphereArea_map_linearIsometryEquiv, hk_eq, hunit]
    ring
  have hmono : ∀ {θ₁ θ₂ : ℝ}, 0 ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ Real.pi →
      sphereArea R (stdWedge R (Real.pi / 2 - θ₁) (Real.pi / 2)) ≤
        sphereArea R (stdWedge R (Real.pi / 2 - θ₂) (Real.pi / 2)) := by
    intro θ₁ θ₂ h1 h12 h2
    have hrot : stdWedge R (Real.pi / 2 - θ₁) (Real.pi / 2) =
        rot2D (θ₂ - θ₁) '' stdWedge R (Real.pi / 2 - θ₂) (Real.pi / 2 - (θ₂ - θ₁)) := by
      rw [rot2D_image_stdWedge]
      congr 1 <;> ring
    have hadd := sphereArea_stdWedge_add hR (a := Real.pi / 2 - θ₂)
      (b := Real.pi / 2 - (θ₂ - θ₁)) (c := Real.pi / 2)
      (by linarith) (by linarith) (by linarith)
    have hrot_area : sphereArea R (stdWedge R (Real.pi / 2 - θ₁) (Real.pi / 2)) =
        sphereArea R (stdWedge R (Real.pi / 2 - θ₂) (Real.pi / 2 - (θ₂ - θ₁))) := by
      rw [hrot, sphereArea_map_linearIsometryEquiv]
    have hnn := sphereArea_nonneg R hR (stdWedge R (Real.pi / 2 - (θ₂ - θ₁)) (Real.pi / 2))
    linarith
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [Real.dist_eq]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi * R ^ 2 / ε)
  have hn_pos : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    subst h0'
    have hle : (0 : ℝ) < 2 * Real.pi * R ^ 2 / ε := by positivity
    linarith
  have hnR : (0 : ℝ) < n := by norm_cast
  let k := Nat.floor (θ * n / Real.pi)
  have hk_le_real : (k : ℝ) ≤ θ * n / Real.pi := Nat.floor_le (by positivity)
  have hk_lt_real : θ * n / Real.pi < (k + 1 : ℕ) := Nat.lt_succ_floor _
  have hk_le_n : k ≤ n := by
    rw [← Nat.cast_le (α := ℝ)]
    calc (k : ℝ) ≤ θ * n / Real.pi := hk_le_real
      _ ≤ Real.pi * n / Real.pi := by gcongr
      _ = n := by field_simp [Real.pi_ne_zero]
  have hθ_lo : (k : ℝ) * (Real.pi / n) ≤ θ := by
    rw [← le_div_iff₀ (div_pos Real.pi_pos hnR)]
    calc (k : ℝ) ≤ θ * n / Real.pi := hk_le_real
      _ = θ / (Real.pi / n) := by field_simp [Real.pi_ne_zero, hnR.ne']
  have hθ_hi : θ ≤ ((min (k + 1) n : ℕ) : ℝ) * (Real.pi / n) := by
    rcases le_total (k + 1) n with hkn | hnk
    · rw [Nat.cast_min, min_eq_left (by exact_mod_cast hkn)]
      rw [← div_le_iff₀ (div_pos Real.pi_pos hnR)]
      calc θ / (Real.pi / n) = θ * n / Real.pi := by field_simp [Real.pi_ne_zero, hnR.ne']
        _ ≤ (k + 1 : ℕ) := hk_lt_real.le
    · rw [Nat.cast_min, min_eq_right (by exact_mod_cast hnk)]
      calc θ ≤ Real.pi := hθpi
        _ = (n : ℝ) * (Real.pi / n) := by field_simp [hnR.ne']
  have hlo := hmono (by positivity) hθ_lo hθpi
  have hhi := hmono hθ0 hθ_hi (by
    calc ((min (k + 1) n : ℕ) : ℝ) * (Real.pi / n)
        ≤ (n : ℝ) * (Real.pi / n) := by
          gcongr
          exact_mod_cast Nat.min_le_right _ _
      _ = Real.pi := by field_simp [hnR.ne'])
  rw [hrat n hn_pos k hk_le_n] at hlo
  rw [hrat n hn_pos (min (k + 1) n) (Nat.min_le_right _ _)] at hhi
  have hgap : ((min (k + 1) n : ℕ) : ℝ) * (Real.pi / n) - k * (Real.pi / n) ≤ Real.pi / n := by
    have h1 : ((min (k + 1) n : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (Nat.min_le_left (k + 1) n)
    nlinarith [div_pos Real.pi_pos hnR]
  have heps : 2 * (Real.pi / n) * R ^ 2 < ε := by
    have h1 : 2 * Real.pi * R ^ 2 / ε < n := hn
    rw [div_lt_iff₀ hε] at h1
    calc 2 * (Real.pi / n) * R ^ 2 = (2 * Real.pi * R ^ 2) / n := by ring
      _ < ε := (div_lt_iff₀ hnR).mpr (by linarith)
  rw [abs_le]
  constructor <;> nlinarith

/-- **Lune area theorem**: On `S²(R)`, a spherical lune of dihedral angle `θ ∈ [0, π]`
between two hemispheres with inward unit normals `n₁, n₂` (`⟪n₁, n₂⟫ = -cos θ`) has
area `2 * θ * R²`. -/
theorem sphereArea_lune {R : ℝ} (hR : 0 < R) {n₁ n₂ : R3}
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) (hdot : inner ℝ n₁ n₂ = -Real.cos θ) :
    sphereArea R (sphereLune R n₁ n₂) = 2 * θ * R ^ 2 := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · have hdot' : inner ℝ n₁ n₂ = -1 := by simpa using hdot
    have hnorm : ‖n₁ + n₂‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hn₁, hn₂, hdot']
      ring
    have hn2_eq : n₂ = -n₁ := by
      have h0 : n₁ + n₂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
      exact eq_neg_of_add_eq_zero_right h0
    have heq : sphereLune R n₁ n₂ = {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x n₁ = 0} := by
      ext x
      simp only [sphereLune, hn2_eq, inner_neg_right, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx, h1, h2⟩; exact ⟨hx, by linarith⟩
      · rintro ⟨hx, h0⟩; exact ⟨hx, by linarith, by linarith⟩
    rw [heq, sphereArea_greatCircle_eq_zero R hR n₁ (fun h => by simp [h] at hn₁)]
    ring
  rcases eq_or_lt_of_le hθpi with rfl | hθ_lt
  · have hdot' : inner ℝ n₁ n₂ = 1 := by simpa using hdot
    have hnorm : ‖n₁ - n₂‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hn₁, hn₂, hdot']
      ring
    have hn2_eq : n₂ = n₁ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)) |>.symm
    have heq : sphereLune R n₁ n₂ = {x : R3 | x ∈ Metric.sphere 0 R ∧ 0 ≤ inner ℝ x n₁} := by
      ext x; simp [sphereLune, hn2_eq]
    rw [heq, sphereArea_hemisphere hR hn₁]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  let u₁ : R3 := n₁
  let u₂ : R3 := (Real.sin θ)⁻¹ • (n₂ + Real.cos θ • n₁)
  have hu₁ : ‖u₁‖ = 1 := hn₁
  have hu₁₂ : inner ℝ u₁ u₂ = 0 := by
    dsimp only [u₁, u₂]
    rw [inner_smul_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn₁, hdot]
    ring
  have hu₂ : ‖u₂‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le),
      mul_pow, norm_add_sq_real, hn₂, norm_smul, Real.norm_eq_abs, hn₁, mul_one, sq_abs]
    have hcomm : inner ℝ n₂ (Real.cos θ • n₁) = Real.cos θ * (-Real.cos θ) := by
      rw [inner_smul_right, real_inner_comm, hdot]
    rw [hcomm]
    have hsq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
    field_simp [hsin_pos.ne']
    linarith
  let S : Submodule ℝ R3 := Submodule.span ℝ {u₁} ⊔ Submodule.span ℝ {u₂}
  have hfin1 : Module.finrank ℝ (Submodule.span ℝ {u₁}) = 1 :=
    finrank_span_singleton (fun h => by simp [h] at hu₁)
  have hfin2 : Module.finrank ℝ (Submodule.span ℝ {u₂}) = 1 :=
    finrank_span_singleton (fun h => by simp [h] at hu₂)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {u₁}) (Submodule.span ℝ {u₂})
  have hfin : Module.finrank ℝ S ≤ 2 := by
    change Module.finrank ℝ ↥(Submodule.span ℝ {u₁} ⊔ Submodule.span ℝ {u₂}) ≤ 2
    linarith
  have horth_sum := S.finrank_add_finrank_orthogonal
  have hfinR3 : Module.finrank ℝ R3 = 3 := by simp
  rw [hfinR3] at horth_sum
  have horth_pos : 0 < Module.finrank ℝ Sᗮ := by omega
  have horth_ne : Sᗮ ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at horth_pos; omega
  rw [Submodule.ne_bot_iff] at horth_ne
  rcases horth_ne with ⟨z0, hz0_mem, hz0_ne⟩
  let u₃ : R3 := ‖z0‖⁻¹ • z0
  have hu₃_mem : u₃ ∈ Sᗮ := Sᗮ.smul_mem ‖z0‖⁻¹ hz0_mem
  have hu₃ : ‖u₃‖ = 1 := norm_smul_inv_norm hz0_ne
  have hu₁₃ : inner ℝ u₁ u₃ = 0 :=
    (Submodule.mem_orthogonal S u₃).mp hu₃_mem u₁
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self u₁))
  have hu₂₃ : inner ℝ u₂ u₃ = 0 :=
    (Submodule.mem_orthogonal S u₃).mp hu₃_mem u₂
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u₂))
  let v : Fin 3 → R3 := ![u₁, u₂, u₃]
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    · simp [hu₁]
    · simp [hu₁₂]
    · simp [hu₁₃]
    · simp [real_inner_comm, hu₁₂]
    · simp [hu₂]
    · simp [hu₂₃]
    · simp [real_inner_comm, hu₁₃]
    · simp [real_inner_comm, hu₂₃]
    · simp [hu₃]
  let b : OrthonormalBasis (Fin 3) ℝ R3 :=
    OrthonormalBasis.mk hon (by
      have hcard : Fintype.card (Fin 3) = Module.finrank ℝ R3 := by simp
      exact (hon.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge)
  let T : R3 ≃ₗᵢ[ℝ] R3 := (EuclideanSpace.basisFun (Fin 3) ℝ).equiv b (Equiv.refl (Fin 3))
  have hTe0 : T !₂[1, 0, 0] = u₁ := by
    have h1 : (!₂[1, 0, 0] : R3) = EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
    rw [h1, OrthonormalBasis.equiv_apply_basis]
    simp [b, v]
  have hTe1 : T !₂[0, 1, 0] = u₂ := by
    have h1 : (!₂[0, 1, 0] : R3) = EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
    rw [h1, OrthonormalBasis.equiv_apply_basis]
    simp [b, v]
  have hT_std : T '' stdWedge R (Real.pi / 2 - θ) (Real.pi / 2) = sphereLune R n₁ n₂ := by
    have hstd_eq : stdWedge R (Real.pi / 2 - θ) (Real.pi / 2) =
        sphereLune R !₂[1, 0, 0] !₂[-Real.cos θ, Real.sin θ, 0] := by
      ext x
      simp [stdWedge, sphereLune, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
        PiLp.inner_apply, Fin.sum_univ_three]
      intro _; exact and_comm
    rw [hstd_eq]
    have hTn1 : T !₂[1, 0, 0] = n₁ := hTe0
    have hTn2 : T !₂[-Real.cos θ, Real.sin θ, 0] = n₂ := by
      have hlin : (!₂[-Real.cos θ, Real.sin θ, 0] : R3) =
          (-Real.cos θ) • (!₂[1, 0, 0] : R3) + Real.sin θ • (!₂[0, 1, 0] : R3) := by
        ext i; fin_cases i <;> simp
      rw [hlin, map_add, map_smul, map_smul, hTe0, hTe1]
      simp only [u₁, u₂, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]
      module
    ext y
    simp only [Set.mem_image, sphereLune, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩
      refine ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hx, ?_, ?_⟩
      · rw [← hTn1, T.inner_map_map]; exact h1
      · rw [← hTn2, T.inner_map_map]; exact h2
    · rintro ⟨hy, h1, h2⟩
      refine ⟨T.symm y, ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hy, ?_, ?_⟩,
        T.apply_symm_apply y⟩
      · rw [← T.inner_map_map, T.apply_symm_apply, hTn1]; exact h1
      · rw [← T.inner_map_map, T.apply_symm_apply, hTn2]; exact h2
  rw [← hT_std, sphereArea_map_linearIsometryEquiv, sphereArea_stdLune hR hθ0 hθpi]

/-- **Girard's spherical excess theorem**: For a spherical triangle `Δ = sphereTriangle R n₁ n₂ n₃`
on `S²(R)` (`R > 0`) with interior angles `α, β, γ ∈ [0, π]` (where `⟪n₂, n₃⟫ = -cos α`,
`⟪n₃, n₁⟫ = -cos β`, `⟪n₁, n₂⟫ = -cos γ`), the Gaussian curvature `K = 1/R²` times the area
equals the spherical excess `α + β + γ - π`:
`(1 / R²) * Area(Δ) = α + β + γ - π`. -/
theorem girard_theorem {R : ℝ} (hR : 0 < R) {n₁ n₂ n₃ : R3}
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (hn₃ : ‖n₃‖ = 1)
    {α β γ : ℝ} (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi)
    (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (hγ0 : 0 ≤ γ) (hγpi : γ ≤ Real.pi)
    (hdotα : inner ℝ n₂ n₃ = -Real.cos α)
    (hdotβ : inner ℝ n₃ n₁ = -Real.cos β)
    (hdotγ : inner ℝ n₁ n₂ = -Real.cos γ) :
    (1 / R ^ 2) * sphereArea R (sphereTriangle R n₁ n₂ n₃) = α + β + γ - Real.pi := by
  let Δ := sphereTriangle R n₁ n₂ n₃
  let Δ' := (-·) '' Δ
  let L₁ := sphereLune R n₂ n₃
  let L₂ := sphereLune R n₃ n₁
  let L₃ := sphereLune R n₁ n₂
  let L₁' := (-·) '' L₁
  let L₂' := (-·) '' L₂
  let L₃' := (-·) '' L₃
  have hneg_tri : Δ' = {x : R3 | x ∈ Metric.sphere 0 R ∧
      inner ℝ x n₁ ≤ 0 ∧ inner ℝ x n₂ ≤ 0 ∧ inner ℝ x n₃ ≤ 0} := by
    ext x
    simp only [Δ', Δ, sphereTriangle, Set.mem_image, Set.mem_ofPred_eq,
      Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨y, ⟨hy, h1, h2, h3⟩, rfl⟩
      refine ⟨by simpa using hy, ?_, ?_, ?_⟩ <;>
        simpa [inner_neg_left] using (by linarith : -inner ℝ y _ ≤ 0)
    · rintro ⟨hx, h1, h2, h3⟩
      refine ⟨-x, ⟨by simpa using hx, ?_, ?_, ?_⟩, neg_neg x⟩ <;>
        simpa [inner_neg_left] using (by linarith : 0 ≤ -inner ℝ x _)
  have hneg_lune : ∀ a b : R3, (-·) '' sphereLune R a b =
      {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x a ≤ 0 ∧ inner ℝ x b ≤ 0} := by
    intro a b
    ext x
    simp only [sphereLune, Set.mem_image, Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨y, ⟨hy, h1, h2⟩, rfl⟩
      refine ⟨by simpa using hy, ?_, ?_⟩ <;>
        simpa [inner_neg_left] using (by linarith : -inner ℝ y _ ≤ 0)
    · rintro ⟨hx, h1, h2⟩
      refine ⟨-x, ⟨by simpa using hx, ?_, ?_⟩, neg_neg x⟩ <;>
        simpa [inner_neg_left] using (by linarith : 0 ≤ -inner ℝ x _)
  have hgc : ∀ n : R3, ‖n‖ = 1 →
      sphereArea R {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x n = 0} = 0 :=
    fun n hn => sphereArea_greatCircle_eq_zero R hR n (fun h => by simp [h] at hn)
  have h_sub_gc : ∀ {A : Set R3} {n : R3}, ‖n‖ = 1 →
      A ⊆ {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x n = 0} →
      sphereArea R A = 0 := fun hn hsub =>
    le_antisymm ((sphereArea_mono hR hsub).trans (le_of_eq (hgc _ hn))) (sphereArea_nonneg R hR _)
  have him_neg : ∀ s : Set R3, (fun x : R3 => -x) '' s = Neg.neg ⁻¹' s := fun s => by
    ext x; simp only [Set.mem_image, Set.mem_preimage]; constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨-x, hx, neg_neg x⟩
  have hL1_neg : MeasurableSet L₁' := by
    dsimp only [L₁']; rw [him_neg]; exact (measurableSet_lune R n₂ n₃).preimage measurable_neg
  have hL2_neg : MeasurableSet L₂' := by
    dsimp only [L₂']; rw [him_neg]; exact (measurableSet_lune R n₃ n₁).preimage measurable_neg
  have hL3_neg : MeasurableSet L₃' := by
    dsimp only [L₃']; rw [him_neg]; exact (measurableSet_lune R n₁ n₂).preimage measurable_neg
  have hΔ_meas : MeasurableSet Δ := measurableSet_triangle R n₁ n₂ n₃
  have hΔ'_meas : MeasurableSet Δ' := by
    dsimp only [Δ']; rw [him_neg]; exact hΔ_meas.preimage measurable_neg
  -- Partition `S²(R)` as `(L₁ ∪ L₁') ∪ (L₂ ∪ L₂') ∪ (L₃ ∪ L₃')`
  -- Wait: let's express `S²(R) = (Δ ∪ Δ') ∪ W₁ ∪ W₂ ∪ W₃` where:
  -- `L₁ ∪ L₁' = (Δ ∪ Δ') ∪ W₁`, etc., with `W₁, W₂, W₃` pairwise disjoint up to great circles!
  let W₁ := {x : R3 | x ∈ Metric.sphere 0 R ∧
      ((inner ℝ x n₁ ≤ 0 ∧ 0 ≤ inner ℝ x n₂ ∧ 0 ≤ inner ℝ x n₃) ∨
       (0 ≤ inner ℝ x n₁ ∧ inner ℝ x n₂ ≤ 0 ∧ inner ℝ x n₃ ≤ 0))}
  let W₂ := {x : R3 | x ∈ Metric.sphere 0 R ∧
      ((inner ℝ x n₂ ≤ 0 ∧ 0 ≤ inner ℝ x n₃ ∧ 0 ≤ inner ℝ x n₁) ∨
       (0 ≤ inner ℝ x n₂ ∧ inner ℝ x n₃ ≤ 0 ∧ inner ℝ x n₁ ≤ 0))}
  let W₃ := {x : R3 | x ∈ Metric.sphere 0 R ∧
      ((inner ℝ x n₃ ≤ 0 ∧ 0 ≤ inner ℝ x n₁ ∧ 0 ≤ inner ℝ x n₂) ∨
       (0 ≤ inner ℝ x n₃ ∧ inner ℝ x n₁ ≤ 0 ∧ inner ℝ x n₂ ≤ 0))}
  have hW_meas : ∀ a b c : R3, MeasurableSet {x : R3 | x ∈ Metric.sphere 0 R ∧
      ((inner ℝ x a ≤ 0 ∧ 0 ≤ inner ℝ x b ∧ 0 ≤ inner ℝ x c) ∨
       (0 ≤ inner ℝ x a ∧ inner ℝ x b ≤ 0 ∧ inner ℝ x c ≤ 0))} := by
    intro a b c
    simp only [Set.ofPred_and, Set.ofPred_or]
    refine (Metric.isClosed_sphere (x := (0 : R3)) (ε := R)).measurableSet.inter (MeasurableSet.union ?_ ?_)
    · exact (measurableSet_le ((continuous_id.inner continuous_const).measurable) measurable_const).inter
        ((measurableSet_le measurable_const ((continuous_id.inner continuous_const).measurable)).inter
         (measurableSet_le measurable_const ((continuous_id.inner continuous_const).measurable)))
    · exact (measurableSet_le measurable_const ((continuous_id.inner continuous_const).measurable)).inter
        ((measurableSet_le ((continuous_id.inner continuous_const).measurable) measurable_const).inter
         (measurableSet_le ((continuous_id.inner continuous_const).measurable) measurable_const))
  have hW1_meas : MeasurableSet W₁ := hW_meas n₁ n₂ n₃
  have hW2_meas : MeasurableSet W₂ := hW_meas n₂ n₃ n₁
  have hW3_meas : MeasurableSet W₃ := hW_meas n₃ n₁ n₂
  have hL1_eq : L₁ ∪ L₁' = (Δ ∪ Δ') ∪ W₁ := by
    ext x
    dsimp only [L₁', L₁]
    rw [Set.mem_union, Set.mem_union, Set.mem_union, hneg_lune, hneg_tri]
    simp only [Δ, W₁, sphereLune, sphereTriangle, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hx, h2, h3⟩ | ⟨hx, h2, h3⟩)
      · rcases le_total 0 (inner ℝ x n₁) with h1 | h1
        · left; left; exact ⟨hx, h1, h2, h3⟩
        · right; exact ⟨hx, Or.inl ⟨h1, h2, h3⟩⟩
      · rcases le_total 0 (inner ℝ x n₁) with h1 | h1
        · right; exact ⟨hx, Or.inr ⟨h1, h2, h3⟩⟩
        · left; right; exact ⟨hx, h1, h2, h3⟩
    · rintro ((⟨hx, _, h2, h3⟩ | ⟨hx, _, h2, h3⟩) | ⟨hx, (⟨_, h2, h3⟩ | ⟨_, h2, h3⟩)⟩)
      · left; exact ⟨hx, h2, h3⟩
      · right; exact ⟨hx, h2, h3⟩
      · left; exact ⟨hx, h2, h3⟩
      · right; exact ⟨hx, h2, h3⟩
  have hL2_eq : L₂ ∪ L₂' = (Δ ∪ Δ') ∪ W₂ := by
    ext x
    dsimp only [L₂', L₂]
    rw [Set.mem_union, Set.mem_union, Set.mem_union, hneg_lune, hneg_tri]
    simp only [Δ, W₂, sphereLune, sphereTriangle, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hx, h3, h1⟩ | ⟨hx, h3, h1⟩)
      · rcases le_total 0 (inner ℝ x n₂) with h2 | h2
        · left; left; exact ⟨hx, h1, h2, h3⟩
        · right; exact ⟨hx, Or.inl ⟨h2, h3, h1⟩⟩
      · rcases le_total 0 (inner ℝ x n₂) with h2 | h2
        · right; exact ⟨hx, Or.inr ⟨h2, h3, h1⟩⟩
        · left; right; exact ⟨hx, h1, h2, h3⟩
    · rintro ((⟨hx, h1, _, h3⟩ | ⟨hx, h1, _, h3⟩) | ⟨hx, (⟨_, h3, h1⟩ | ⟨_, h3, h1⟩)⟩)
      · left; exact ⟨hx, h3, h1⟩
      · right; exact ⟨hx, h3, h1⟩
      · left; exact ⟨hx, h3, h1⟩
      · right; exact ⟨hx, h3, h1⟩
  have hL3_eq : L₃ ∪ L₃' = (Δ ∪ Δ') ∪ W₃ := by
    ext x
    dsimp only [L₃', L₃]
    rw [Set.mem_union, Set.mem_union, Set.mem_union, hneg_lune, hneg_tri]
    simp only [Δ, W₃, sphereLune, sphereTriangle, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
      · rcases le_total 0 (inner ℝ x n₃) with h3 | h3
        · left; left; exact ⟨hx, h1, h2, h3⟩
        · right; exact ⟨hx, Or.inl ⟨h3, h1, h2⟩⟩
      · rcases le_total 0 (inner ℝ x n₃) with h3 | h3
        · right; exact ⟨hx, Or.inr ⟨h3, h1, h2⟩⟩
        · left; right; exact ⟨hx, h1, h2, h3⟩
    · rintro ((⟨hx, h1, h2, _⟩ | ⟨hx, h1, h2, _⟩) | ⟨hx, (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩)⟩)
      · left; exact ⟨hx, h1, h2⟩
      · right; exact ⟨hx, h1, h2⟩
      · left; exact ⟨hx, h1, h2⟩
      · right; exact ⟨hx, h1, h2⟩
  have hS2 : Metric.sphere 0 R = ((Δ ∪ Δ') ∪ W₁) ∪ (W₂ ∪ W₃) := by
    ext x
    rw [Set.mem_union, Set.mem_union, Set.mem_union, hneg_tri]
    simp only [Δ, W₁, W₂, W₃, sphereTriangle, Set.mem_ofPred_eq]
    constructor
    · intro hx
      rcases le_total 0 (inner ℝ x n₁) with h1 | h1 <;>
      rcases le_total 0 (inner ℝ x n₂) with h2 | h2 <;>
      rcases le_total 0 (inner ℝ x n₃) with h3 | h3
      · left; left; left; exact ⟨hx, h1, h2, h3⟩
      · right; right; exact ⟨hx, Or.inl ⟨h3, h1, h2⟩⟩
      · right; left; exact ⟨hx, Or.inl ⟨h2, h3, h1⟩⟩
      · left; right; exact ⟨hx, Or.inr ⟨h1, h2, h3⟩⟩
      · left; right; exact ⟨hx, Or.inl ⟨h1, h2, h3⟩⟩
      · right; left; exact ⟨hx, Or.inr ⟨h2, h3, h1⟩⟩
      · right; right; exact ⟨hx, Or.inr ⟨h3, h1, h2⟩⟩
      · left; left; right; exact ⟨hx, h1, h2, h3⟩
    · rintro (((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | (⟨hx, _⟩ | ⟨hx, _⟩)) <;> exact hx
  have h_area_Δ_Δ' : sphereArea R (Δ ∪ Δ') = 2 * sphereArea R Δ := by
    have hinter : Δ ∩ Δ' ⊆ {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x n₁ = 0} := by
      rw [hneg_tri]
      rintro x ⟨⟨hx, h1, _⟩, ⟨_, h1', _⟩⟩
      exact ⟨hx, by linarith⟩
    rw [sphereArea_union hR hΔ_meas hΔ'_meas (h_sub_gc hn₁ hinter), sphereArea_neg]
    ring
  have h_area_L1 : sphereArea R (L₁ ∪ L₁') = 2 * sphereArea R L₁ := by
    have hinter : L₁ ∩ L₁' ⊆ {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x n₂ = 0} := by
      dsimp only [L₁', L₁]
      rw [hneg_lune]
      rintro x ⟨⟨hx, h2, _⟩, ⟨_, h2', _⟩⟩
      exact ⟨hx, by linarith⟩
    rw [sphereArea_union hR (measurableSet_lune R n₂ n₃) hL1_neg (h_sub_gc hn₂ hinter),
      sphereArea_neg]
    ring
  have h_area_L2 : sphereArea R (L₂ ∪ L₂') = 2 * sphereArea R L₂ := by
    have hinter : L₂ ∩ L₂' ⊆ {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x n₃ = 0} := by
      dsimp only [L₂', L₂]
      rw [hneg_lune]
      rintro x ⟨⟨hx, h3, _⟩, ⟨_, h3', _⟩⟩
      exact ⟨hx, by linarith⟩
    rw [sphereArea_union hR (measurableSet_lune R n₃ n₁) hL2_neg (h_sub_gc hn₃ hinter),
      sphereArea_neg]
    ring
  have h_area_L3 : sphereArea R (L₃ ∪ L₃') = 2 * sphereArea R L₃ := by
    have hinter : L₃ ∩ L₃' ⊆ {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x n₁ = 0} := by
      dsimp only [L₃', L₃]
      rw [hneg_lune]
      rintro x ⟨⟨hx, h1, _⟩, ⟨_, h1', _⟩⟩
      exact ⟨hx, by linarith⟩
    rw [sphereArea_union hR (measurableSet_lune R n₁ n₂) hL3_neg (h_sub_gc hn₁ hinter),
      sphereArea_neg]
    ring
  have h_two_gc : ∀ {A : Set R3} {a b : R3}, ‖a‖ = 1 → ‖b‖ = 1 →
      A ⊆ {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x a = 0} ∪
          {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x b = 0} →
      sphereArea R A = 0 := by
    intro A a b ha hb hsub
    let G₁ := {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x a = 0}
    let G₂ := {x : R3 | x ∈ Metric.sphere 0 R ∧ inner ℝ x b = 0}
    have hG₁ : MeasurableSet G₁ := Metric.isClosed_sphere.measurableSet.inter
      ((isClosed_singleton.preimage (continuous_id.inner continuous_const)).measurableSet)
    have hG₂ : MeasurableSet G₂ := Metric.isClosed_sphere.measurableSet.inter
      ((isClosed_singleton.preimage (continuous_id.inner continuous_const)).measurableSet)
    have hG12 : sphereArea R (G₁ ∩ G₂) = 0 := h_sub_gc ha (fun _ hx => hx.1)
    have hG_union : sphereArea R (G₁ ∪ G₂) = 0 := by
      rw [sphereArea_union hR hG₁ hG₂ hG12, hgc a ha, hgc b hb, zero_add]
    exact le_antisymm ((sphereArea_mono hR hsub).trans (le_of_eq hG_union)) (sphereArea_nonneg R hR _)
  have h_Δ_W1 : sphereArea R ((Δ ∪ Δ') ∩ W₁) = 0 := by
    apply h_two_gc hn₁ hn₂
    rw [hneg_tri]
    rintro x ⟨⟨hx, h1, h2, _⟩ | ⟨hx, h1, h2, _⟩, ⟨_, ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩⟩⟩
    · left; exact ⟨hx, by linarith⟩
    · right; exact ⟨hx, by linarith⟩
    · right; exact ⟨hx, by linarith⟩
    · left; exact ⟨hx, by linarith⟩
  have h_Δ_W2 : sphereArea R ((Δ ∪ Δ') ∩ W₂) = 0 := by
    apply h_two_gc hn₂ hn₃
    rw [hneg_tri]
    rintro x ⟨⟨hx, _, h2, h3⟩ | ⟨hx, _, h2, h3⟩, ⟨_, ⟨h2', h3', _⟩ | ⟨h2', h3', _⟩⟩⟩
    · left; exact ⟨hx, by linarith⟩
    · right; exact ⟨hx, by linarith⟩
    · right; exact ⟨hx, by linarith⟩
    · left; exact ⟨hx, by linarith⟩
  have h_Δ_W3 : sphereArea R ((Δ ∪ Δ') ∩ W₃) = 0 := by
    apply h_two_gc hn₃ hn₁
    rw [hneg_tri]
    rintro x ⟨⟨hx, h1, _, h3⟩ | ⟨hx, h1, _, h3⟩, ⟨_, ⟨h3', h1', _⟩ | ⟨h3', h1', _⟩⟩⟩
    · left; exact ⟨hx, by linarith⟩
    · right; exact ⟨hx, by linarith⟩
    · right; exact ⟨hx, by linarith⟩
    · left; exact ⟨hx, by linarith⟩
  have h_W1_W2 : sphereArea R (W₁ ∩ W₂) = 0 := by
    apply h_two_gc hn₁ hn₃
    rintro x ⟨⟨hx, ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩⟩, ⟨_, ⟨_, h3', h1'⟩ | ⟨_, h3', h1'⟩⟩⟩
    · left; exact ⟨hx, by linarith⟩
    · right; exact ⟨hx, by linarith⟩
    · right; exact ⟨hx, by linarith⟩
    · left; exact ⟨hx, by linarith⟩
  have h_W1_W3 : sphereArea R (W₁ ∩ W₃) = 0 := by
    apply h_two_gc hn₁ hn₂
    rintro x ⟨⟨hx, ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩⟩, ⟨_, ⟨_, h1', h2'⟩ | ⟨_, h1', h2'⟩⟩⟩
    · left; exact ⟨hx, by linarith⟩
    · right; exact ⟨hx, by linarith⟩
    · right; exact ⟨hx, by linarith⟩
    · left; exact ⟨hx, by linarith⟩
  have h_W2_W3 : sphereArea R (W₂ ∩ W₃) = 0 := by
    apply h_two_gc hn₁ hn₂
    rintro x ⟨⟨hx, ⟨h2, _, h1⟩ | ⟨h2, _, h1⟩⟩, ⟨_, ⟨_, h1', h2'⟩ | ⟨_, h1', h2'⟩⟩⟩
    · right; exact ⟨hx, by linarith⟩
    · left; exact ⟨hx, by linarith⟩
    · left; exact ⟨hx, by linarith⟩
    · right; exact ⟨hx, by linarith⟩
  have h_ΔW1_W2W3 : sphereArea R (((Δ ∪ Δ') ∪ W₁) ∩ (W₂ ∪ W₃)) = 0 := by
    have hsub : (((Δ ∪ Δ') ∪ W₁) ∩ (W₂ ∪ W₃)) =
        (((Δ ∪ Δ') ∩ W₂) ∪ ((Δ ∪ Δ') ∩ W₃)) ∪ ((W₁ ∩ W₂) ∪ (W₁ ∩ W₃)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
    rw [hsub]
    have h1 := sphereArea_union hR ((hΔ_meas.union hΔ'_meas).inter hW2_meas)
      ((hΔ_meas.union hΔ'_meas).inter hW3_meas) (by
        have hsub' : ((Δ ∪ Δ') ∩ W₂) ∩ ((Δ ∪ Δ') ∩ W₃) ⊆ W₂ ∩ W₃ := fun x hx => ⟨hx.1.2, hx.2.2⟩
        exact le_antisymm ((sphereArea_mono hR hsub').trans (le_of_eq h_W2_W3)) (sphereArea_nonneg R hR _))
    have h2 := sphereArea_union hR (hW1_meas.inter hW2_meas) (hW1_meas.inter hW3_meas) (by
        have hsub' : (W₁ ∩ W₂) ∩ (W₁ ∩ W₃) ⊆ W₂ ∩ W₃ := fun x hx => ⟨hx.1.2, hx.2.2⟩
        exact le_antisymm ((sphereArea_mono hR hsub').trans (le_of_eq h_W2_W3)) (sphereArea_nonneg R hR _))
    have h3 := sphereArea_union hR
      (((hΔ_meas.union hΔ'_meas).inter hW2_meas).union ((hΔ_meas.union hΔ'_meas).inter hW3_meas))
      ((hW1_meas.inter hW2_meas).union (hW1_meas.inter hW3_meas)) (by
        have hsub' : (((Δ ∪ Δ') ∩ W₂) ∪ ((Δ ∪ Δ') ∩ W₃)) ∩ ((W₁ ∩ W₂) ∪ (W₁ ∩ W₃)) ⊆
            ((Δ ∪ Δ') ∩ W₂) ∪ ((Δ ∪ Δ') ∩ W₃) := fun x hx => hx.1
        have h0 : sphereArea R (((Δ ∪ Δ') ∩ W₂) ∪ ((Δ ∪ Δ') ∩ W₃)) = 0 := by
          rw [h1, h_Δ_W2, h_Δ_W3, zero_add]
        exact le_antisymm ((sphereArea_mono hR hsub').trans (le_of_eq h0)) (sphereArea_nonneg R hR _))
    rw [h3, h1, h2, h_Δ_W2, h_Δ_W3, h_W1_W2, h_W1_W3]
    norm_num
  have hsum_L1 := sphereArea_union hR (hΔ_meas.union hΔ'_meas) hW1_meas h_Δ_W1
  have hsum_L2 := sphereArea_union hR (hΔ_meas.union hΔ'_meas) hW2_meas h_Δ_W2
  have hsum_L3 := sphereArea_union hR (hΔ_meas.union hΔ'_meas) hW3_meas h_Δ_W3
  have hsum_W23 := sphereArea_union hR hW2_meas hW3_meas h_W2_W3
  have hsum_S2 := sphereArea_union hR ((hΔ_meas.union hΔ'_meas).union hW1_meas)
    (hW2_meas.union hW3_meas) h_ΔW1_W2W3
  rw [← hS2, sphereArea_univ R hR, hsum_W23, ← hL1_eq, h_area_L1] at hsum_S2
  rw [← hL1_eq, h_area_L1, h_area_Δ_Δ'] at hsum_L1
  rw [← hL2_eq, h_area_L2, h_area_Δ_Δ'] at hsum_L2
  rw [← hL3_eq, h_area_L3, h_area_Δ_Δ'] at hsum_L3
  have hAL1 : sphereArea R L₁ = 2 * α * R ^ 2 := sphereArea_lune hR hn₂ hn₃ hα0 hαpi hdotα
  have hAL2 : sphereArea R L₂ = 2 * β * R ^ 2 := sphereArea_lune hR hn₃ hn₁ hβ0 hβpi hdotβ
  have hAL3 : sphereArea R L₃ = 2 * γ * R ^ 2 := sphereArea_lune hR hn₁ hn₂ hγ0 hγpi hdotγ
  have htot : 4 * Real.pi * R ^ 2 =
      2 * sphereArea R L₁ + 2 * sphereArea R L₂ + 2 * sphereArea R L₃ - 4 * sphereArea R Δ := by
    linarith
  rw [hAL1, hAL2, hAL3] at htot
  have hR2 : R ^ 2 ≠ 0 := (sq_pos_of_pos hR).ne'
  field_simp [hR2]
  linarith

end LuneAndGirard

section PolygonalAndGlobal

/-- **Polygonal Gauss-Bonnet theorem on `S²(R)`**: If a geodesic `n`-gon (`n ≥ 3`) with
interior angles `θ : Fin n → ℝ` is partitioned into `n - 2` spherical triangles whose
areas sum to `areaP` and whose angles sum to `∑ i, θ i`, then
`(1 / R²) * areaP + ∑ i, (π - θ i) = 2 * π`. -/
theorem polygonal_gauss_bonnet {R : ℝ} (_hR : 0 < R) {n : ℕ} (hn : 3 ≤ n)
    (θ : Fin n → ℝ) (areaP : ℝ)
    (α β γ : Fin (n - 2) → ℝ) (areaT : Fin (n - 2) → ℝ)
    (hgirard : ∀ k : Fin (n - 2), (1 / R ^ 2) * areaT k = α k + β k + γ k - Real.pi)
    (harea : areaP = ∑ k : Fin (n - 2), areaT k)
    (hangles : ∑ k : Fin (n - 2), (α k + β k + γ k) = ∑ i : Fin n, θ i) :
    (1 / R ^ 2) * areaP + ∑ i : Fin n, (Real.pi - θ i) = 2 * Real.pi := by
  have hsumT : (1 / R ^ 2) * areaP = ∑ k : Fin (n - 2), (α k + β k + γ k - Real.pi) := by
    rw [harea, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hgirard k
  rw [hsumT, Finset.sum_sub_distrib, hangles, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hn_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [hn_cast]
  ring

/-- **Global Gauss-Bonnet theorem for triangulated closed surfaces**: For a closed
triangulated surface with `V` vertices, `E` edges, and `F` spherical-triangle faces
on `S²(R)` (`3 * F = 2 * E`), if the angles around each vertex sum to `2 * π`, then
`∑ f, (1 / R²) * area(T_f) = 2 * π * (V - E + F)`. -/
theorem global_gauss_bonnet {R : ℝ} (_hR : 0 < R)
    {V E F : ℕ} (hVE : 3 * F = 2 * E)
    (α β γ : Fin F → ℝ) (areaT : Fin F → ℝ)
    (hgirard : ∀ f : Fin F, (1 / R ^ 2) * areaT f = α f + β f + γ f - Real.pi)
    (hangles : ∑ f : Fin F, (α f + β f + γ f) = 2 * Real.pi * (V : ℝ)) :
    ∑ f : Fin F, (1 / R ^ 2) * areaT f = 2 * Real.pi * ((V : ℝ) - E + F) := by
  have hsum : ∑ f : Fin F, (1 / R ^ 2) * areaT f =
      ∑ f : Fin F, (α f + β f + γ f - Real.pi) :=
    Finset.sum_congr rfl fun f _ => hgirard f
  rw [hsum, Finset.sum_sub_distrib, hangles, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hVE' : (3 : ℝ) * F = 2 * E := by exact_mod_cast hVE
  linear_combination -Real.pi * hVE'

end PolygonalAndGlobal

end GaussBonnetSphere

