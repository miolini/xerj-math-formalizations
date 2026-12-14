/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Addition Theorem for Spherical Harmonics

This file formalizes the addition theorem for spherical harmonics on `S^{d-1} ⊂ ℝ^d`:
1. Given any `O(d)`-invariant finite-dimensional subspace `H` of continuous functions on
   `S^{d-1}` (such as the space of degree-`l` spherical harmonics) and any `L²(S^{d-1}, σ)`-
   orthonormal basis `{Y₁, …, Y_N}` of `H`, the reproducing kernel
   `K(x, y) = ∑ j, Y j x * Y j y` is `O(d)`-invariant: `K (T x) (T y) = K x y` for all
   `T ∈ O(d)`.
2. Because `O(d)` acts transitively on pairs `(x, y) ∈ S^{d-1} × S^{d-1}` with a given inner
   product `⟪x, y⟫`, `K(x, y)` depends only on `⟪x, y⟫`.
3. Integrating the diagonal `K(x, x)` over `S^{d-1}` yields `K(x, x) = N / |S^{d-1}|`, so
   there exists a normalized zonal function `P : ℝ → ℝ` (for degree-`l` spherical harmonics, the
   normalized Legendre / Gegenbauer polynomial `P_l`) with `P 1 = 1` and `|P t| ≤ 1` for
   `t ∈ [-1, 1]` such that
   `K(x, y) = (N / |S^{d-1}|) * P ⟪x, y⟫`.
4. Specializing to `d = 3` (where `|S²| = 4π` and `N = 2l + 1`), we obtain
   `K_l(x, y) = ((2l + 1) / (4π)) * P_l ⟪x, y⟫`.
-/

public section

namespace SphericalHarmonicsAddition

open scoped RealInnerProductSpace Pointwise
open MeasureTheory MeasureTheory.Measure Metric

section SphereMeasure

/-- The unit sphere `S^{d-1}` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable abbrev UnitSphere (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- The standard surface measure `σ` on `S^{d-1}` induced from Lebesgue volume on `ℝ^d`. -/
noncomputable def sphereMeasure (d : ℕ) : Measure (UnitSphere d) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

/-- The total surface area `|S^{d-1}| = σ(S^{d-1})`. -/
noncomputable def sphereArea (d : ℕ) : ℝ :=
  (sphereMeasure d Set.univ).toReal

instance (d : ℕ) : IsFiniteMeasure (sphereMeasure d) := by
  rw [sphereMeasure]
  infer_instance

lemma sphereArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < sphereArea d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [sphereArea, sphereMeasure, Measure.toSphere_apply_univ, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, finrank_euclideanSpace_fin]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hball_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
    rw [EuclideanSpace.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal]
    · exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
        (Real.Gamma_pos_of_pos (by positivity))
    · exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
        (Real.Gamma_pos_of_pos (by positivity)).le
  exact mul_pos hd_pos hball_pos

/-- Surface area of `S²` in `ℝ³` is `4π`. -/
theorem sphereArea_three : sphereArea 3 = 4 * Real.pi := by
  rw [sphereArea, sphereMeasure, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
  have hgam : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * √Real.pi := by
    rw [Real.Gamma_add_one (by norm_num)]
    have h12 : (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h12, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hval : √Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) = (4 / 3 : ℝ) * Real.pi := by
    rw [hgam]
    have hsq : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    calc
      √Real.pi ^ 3 / ((3 / 4 : ℝ) * √Real.pi)
          = (√Real.pi ^ 2 * √Real.pi) / ((3 / 4 : ℝ) * √Real.pi) := by ring
      _ = (Real.pi * √Real.pi) / ((3 / 4 : ℝ) * √Real.pi) := by rw [hsq]
      _ = (4 / 3 : ℝ) * Real.pi := by field_simp [hsqrt_ne]
  rw [hval, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity)]
  ring

end SphereMeasure

section OrthogonalAction

variable {d : ℕ}

/-- Action of an orthogonal transformation `T ∈ O(d)` on the unit sphere `S^{d-1}`. -/
@[expose] noncomputable def sphereMap
    (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    UnitSphere d → UnitSphere d :=
  fun x => ⟨T (x : EuclideanSpace ℝ (Fin d)), by
    simp⟩

lemma sphereMap_coe (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : UnitSphere d) :
    ((sphereMap T x : UnitSphere d) : EuclideanSpace ℝ (Fin d)) = T (x : EuclideanSpace ℝ (Fin d)) :=
  rfl

lemma sphereMap_continuous (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Continuous (sphereMap T) :=
  (T.continuous.comp continuous_subtypeVal).subtype_mk _

lemma sphereMap_comp_symm (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : UnitSphere d) :
    sphereMap T (sphereMap T.symm x) = x := by
  ext1; simp [sphereMap]

lemma sphereMap_symm_comp (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : UnitSphere d) :
    sphereMap T.symm (sphereMap T x) = x := by
  ext1; simp [sphereMap]

/-- `O(d)` preserves the surface measure `σ` on `S^{d-1}`. -/
lemma sphereMap_measurePreserving
    (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (sphereMap T) (sphereMeasure d) (sphereMeasure d) := by
  refine ⟨(sphereMap_continuous T).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereMap_continuous T).measurable hs, sphereMeasure,
    Measure.toSphere_apply' _ (hs.preimage (sphereMap_continuous T).measurable),
    Measure.toSphere_apply' _ hs]
  congr 1
  have h_set : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereMap T ⁻¹' s)) =
      T ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext v
    simp only [Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, x, ⟨y, hy_s, rfl⟩, rfl⟩
      refine ⟨r, hr, (T (y : EuclideanSpace ℝ (Fin d))), ⟨sphereMap T y, hy_s, rfl⟩, (map_smul T r _).symm⟩
    · rintro ⟨r, hr, z, ⟨w, hw_s, rfl⟩, hTv⟩
      refine ⟨r, hr, T.symm (w : EuclideanSpace ℝ (Fin d)), ⟨sphereMap T.symm w, ?_, rfl⟩, ?_⟩
      · simpa [sphereMap_comp_symm] using hw_s
      · dsimp only
        change r • (w : EuclideanSpace ℝ (Fin d)) = T v at hTv
        rw [← map_smul, hTv, LinearIsometryEquiv.symm_apply_apply]
  rw [h_set]
  exact T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding _

/-- Transitivity of `O(d)` on pairs of unit vectors with the same inner product. -/
lemma exists_isometry_map_pair (x₁ y₁ x₂ y₂ : UnitSphere d)
    (h_inner : ⟪(x₁ : EuclideanSpace ℝ (Fin d)), (y₁ : EuclideanSpace ℝ (Fin d))⟫ =
      ⟪(x₂ : EuclideanSpace ℝ (Fin d)), (y₂ : EuclideanSpace ℝ (Fin d))⟫) :
    ∃ T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      sphereMap T x₁ = x₂ ∧ sphereMap T y₁ = y₂ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hx₁ : ‖(x₁ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x₁.2
  have hy₁ : ‖(y₁ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp y₁.2
  have hx₂ : ‖(x₂ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x₂.2
  have hy₂ : ‖(y₂ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp y₂.2
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have : (x₁ : E) = 0 := Subsingleton.elim _ _
    rw [this, norm_zero] at hx₁
    norm_num at hx₁
  let t : ℝ := ⟪(x₁ : E), (y₁ : E)⟫
  have ht_eq : ⟪(x₂ : E), (y₂ : E)⟫ = t := h_inner.symm
  have h_ext_one : ∀ (u₁ u₂ : UnitSphere d),
      ∃ T : E ≃ₗᵢ[ℝ] E, sphereMap T u₁ = u₂ := by
    intro u₁ u₂
    let i0 : Fin d := ⟨0, hd_pos⟩
    have hv₁ : Orthonormal ℝ (({i0} : Set (Fin d)).domRestrict fun _ => (u₁ : E)) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      rw [Set.mem_singleton_iff] at hi hj
      subst hi hj
      simp [mem_sphere_zero_iff_norm.mp u₁.2]
    have hv₂ : Orthonormal ℝ (({i0} : Set (Fin d)).domRestrict fun _ => (u₂ : E)) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      rw [Set.mem_singleton_iff] at hi hj
      subst hi hj
      simp [mem_sphere_zero_iff_norm.mp u₂.2]
    obtain ⟨b₁, hb₁⟩ := hv₁.exists_orthonormalBasis_extension_of_card_eq (by simp)
    obtain ⟨b₂, hb₂⟩ := hv₂.exists_orthonormalBasis_extension_of_card_eq (by simp)
    refine ⟨b₁.repr.trans b₂.repr.symm, ?_⟩
    ext1
    have h1 := hb₁ i0 (Set.mem_singleton i0)
    have h2 := hb₂ i0 (Set.mem_singleton i0)
    simp only [sphereMap, LinearIsometryEquiv.trans_apply, ← h1, ← h2]
    simp [OrthonormalBasis.repr_self, OrthonormalBasis.repr_symm_single]
  by_cases ht1 : 1 - t ^ 2 ≤ 0
  · have ht_le : |t| ≤ 1 := by
      have hcs := abs_real_inner_le_norm (x₁ : E) (y₁ : E)
      rwa [hx₁, hy₁, mul_one] at hcs
    have ht_sq : t ^ 2 = 1 := by
      have h_sq_le : t ^ 2 ≤ 1 := by
        rw [← sq_abs t]
        nlinarith [abs_nonneg t, ht_le]
      linarith
    have hy₁_eq : (y₁ : E) = t • (x₁ : E) := by
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx₁, hy₁]
      have h_yx : ⟪(y₁ : E), (x₁ : E)⟫ = t := by rw [real_inner_comm]
      have h_xy : ⟪(x₁ : E), (y₁ : E)⟫ = t := rfl
      rw [h_yx, h_xy]
      nlinarith
    have h_yx₂ : ⟪(y₂ : E), (x₂ : E)⟫ = t := by rw [real_inner_comm, ht_eq]
    have hy₂_eq : (y₂ : E) = t • (x₂ : E) := by
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx₂, hy₂]
      rw [h_yx₂, ht_eq]
      nlinarith
    obtain ⟨T, hTx⟩ := h_ext_one x₁ x₂
    have hTx' : T (x₁ : E) = (x₂ : E) := congrArg Subtype.val hTx
    refine ⟨T, hTx, ?_⟩
    ext1
    simp only [sphereMap_coe]
    rw [hy₁_eq, map_smul, hTx', hy₂_eq]
  · push Not at ht1
    have hd2 : 2 ≤ d := by
      by_contra hd1
      have hd_eq : d = 1 := by omega
      subst hd_eq
      let e0 : E := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
      have hx_eq : (x₁ : E) = ((x₁ : E) 0) • e0 := by
        ext i; fin_cases i; change (x₁ : E) 0 = (((x₁ : E) 0) • e0).ofLp 0; rw [WithLp.ofLp_smul]; simp [e0]
      have hy_eq : (y₁ : E) = ((y₁ : E) 0) • e0 := by
        ext i; fin_cases i; change (y₁ : E) 0 = (((y₁ : E) 0) • e0).ofLp 0; rw [WithLp.ofLp_smul]; simp [e0]
      have he0 : ‖e0‖ = 1 := by
        have hsq : ‖e0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [e0]
        nlinarith [norm_nonneg e0]
      have ha : ((x₁ : E) 0) ^ 2 = 1 := by
        have h := congrArg (fun v => ‖v‖ ^ 2) hx_eq
        rw [hx₁, norm_smul, he0, mul_one, Real.norm_eq_abs, sq_abs] at h
        nlinarith [h]
      have hb : ((y₁ : E) 0) ^ 2 = 1 := by
        have h := congrArg (fun v => ‖v‖ ^ 2) hy_eq
        rw [hy₁, norm_smul, he0, mul_one, Real.norm_eq_abs, sq_abs] at h
        nlinarith [h]
      have ht_val : t = ((x₁ : E) 0) * ((y₁ : E) 0) := by
        change ⟪(x₁ : E), (y₁ : E)⟫ = _
        conv_lhs => rw [hx_eq, hy_eq]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he0]
        ring
      have : t ^ 2 = 1 := by rw [ht_val]; nlinarith
      linarith
    let r := Real.sqrt (1 - t ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr ht1
    have hr_sq : r ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht1.le
    let u₁ : E := (1 / r) • ((y₁ : E) - t • (x₁ : E))
    let u₂ : E := (1 / r) • ((y₂ : E) - t • (x₂ : E))
    have hu₁_norm : ‖u₁‖ = 1 := by
      have hu1_sq : ‖u₁‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [u₁]
        rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, hx₁, hy₁, show ⟪(x₁ : E), (y₁ : E)⟫ = t from rfl,
          show ⟪(y₁ : E), (x₁ : E)⟫ = t from by rw [real_inner_comm]]
        have h_alg : 1 / r * (1 / r * (1 ^ 2 - t * t - (t * t - t * (t * 1 ^ 2)))) =
            (1 - t ^ 2) / r ^ 2 := by ring
        rw [h_alg, hr_sq, div_self ht1.ne']
      nlinarith [norm_nonneg u₁]
    have hu₂_norm : ‖u₂‖ = 1 := by
      have hu2_sq : ‖u₂‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [u₂]
        rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, hx₂, hy₂, ht_eq,
          show ⟪(y₂ : E), (x₂ : E)⟫ = t from by rw [real_inner_comm, ht_eq]]
        have h_alg : 1 / r * (1 / r * (1 ^ 2 - t * t - (t * t - t * (t * 1 ^ 2)))) =
            (1 - t ^ 2) / r ^ 2 := by ring
        rw [h_alg, hr_sq, div_self ht1.ne']
      nlinarith [norm_nonneg u₂]
    have hxu₁ : ⟪(x₁ : E), u₁⟫ = 0 := by
      simp only [u₁, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hx₁,
        show ⟪(x₁ : E), (y₁ : E)⟫ = t from rfl]
      ring
    have hxu₂ : ⟪(x₂ : E), u₂⟫ = 0 := by
      simp only [u₂, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hx₂,
        ht_eq]
      ring
    let j0 : Fin d := ⟨0, lt_of_lt_of_le (by norm_num) hd2⟩
    let j1 : Fin d := ⟨1, lt_of_lt_of_le (by norm_num) hd2⟩
    have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
    let s : Set (Fin d) := {j0, j1}
    let v₁ : Fin d → E := fun i => if i = j0 then (x₁ : E) else u₁
    let v₂ : Fin d → E := fun i => if i = j0 then (x₂ : E) else u₂
    have hv₁ : Orthonormal ℝ (s.domRestrict v₁) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.domRestrict_apply, Subtype.mk.injEq]
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · simp [v₁, hx₁]
      · simp [v₁, hj01.symm, hj01, hxu₁]
      · simp [v₁, hj01.symm, real_inner_comm, hxu₁]
      · simp [v₁, hj01.symm, hu₁_norm]
    have hv₂ : Orthonormal ℝ (s.domRestrict v₂) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.domRestrict_apply, Subtype.mk.injEq]
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · simp [v₂, hx₂]
      · simp [v₂, hj01.symm, hj01, hxu₂]
      · simp [v₂, hj01.symm, real_inner_comm, hxu₂]
      · simp [v₂, hj01.symm, hu₂_norm]
    obtain ⟨b₁, hb₁⟩ := hv₁.exists_orthonormalBasis_extension_of_card_eq
      (by simp [E])
    obtain ⟨b₂, hb₂⟩ := hv₂.exists_orthonormalBasis_extension_of_card_eq
      (by simp [E])
    let T : E ≃ₗᵢ[ℝ] E := b₁.repr.trans b₂.repr.symm
    have hT_x : T (x₁ : E) = (x₂ : E) := by
      have h1 : b₁ j0 = (x₁ : E) := by simpa [v₁] using hb₁ j0 (by simp [s])
      have h2 : b₂ j0 = (x₂ : E) := by simpa [v₂] using hb₂ j0 (by simp [s])
      rw [← h1, ← h2]
      simp [T, OrthonormalBasis.repr_self, OrthonormalBasis.repr_symm_single]
    have hT_u : T u₁ = u₂ := by
      have h1 : b₁ j1 = u₁ := by simpa [v₁, hj01.symm] using hb₁ j1 (by simp [s])
      have h2 : b₂ j1 = u₂ := by simpa [v₂, hj01.symm] using hb₂ j1 (by simp [s])
      rw [← h1, ← h2]
      simp [T, OrthonormalBasis.repr_self, OrthonormalBasis.repr_symm_single]
    have hy₁_dec : (y₁ : E) = t • (x₁ : E) + r • u₁ := by
      dsimp only [u₁]
      rw [smul_smul, mul_one_div_cancel hr_pos.ne', one_smul]
      abel
    have hy₂_dec : (y₂ : E) = t • (x₂ : E) + r • u₂ := by
      dsimp only [u₂]
      rw [smul_smul, mul_one_div_cancel hr_pos.ne', one_smul]
      abel
    refine ⟨T, ?_, ?_⟩
    · ext1; exact hT_x
    · ext1
      simp only [sphereMap_coe]
      rw [hy₁_dec, map_add, map_smul, map_smul, hT_x, hT_u, hy₂_dec]

end OrthogonalAction

section AdditionTheorem

variable {d N : ℕ}

/-- A subspace `H` of `C(UnitSphere d, ℝ)` is `O(d)`-invariant if precomposition with any
`T ∈ O(d)` maps `H` into `H`. -/
def IsOrthogonalInvariant (H : Submodule ℝ C(UnitSphere d, ℝ)) : Prop :=
  ∀ (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (f : C(UnitSphere d, ℝ)), f ∈ H →
      f.comp ⟨sphereMap T, sphereMap_continuous T⟩ ∈ H

/-- A family `Y : Fin N → C(UnitSphere d, ℝ)` is `L²(S^{d-1}, σ)`-orthonormal if
`∫ x, Y i x * Y j x ∂σ = δ_{ij}`. -/
def IsL2Orthonormal (d : ℕ) {N : ℕ} (Y : Fin N → C(UnitSphere d, ℝ)) : Prop :=
  ∀ i j : Fin N, ∫ x : UnitSphere d, Y i x * Y j x ∂(sphereMeasure d) = if i = j then 1 else 0

/-- The reproducing kernel `K(x, y) = ∑ j, Y j x * Y j y` associated to an orthonormal basis
`{Y₁, …, Y_N}`. -/
def reproducingKernel (Y : Fin N → C(UnitSphere d, ℝ)) (x y : UnitSphere d) : ℝ :=
  ∑ j : Fin N, Y j x * Y j y

/-- Reproducing property: for any `f` in the span of an `L²`-orthonormal family `Y`,
`∫ y, K(x, y) f(y) ∂σ = f(x)`. -/
theorem reproducingKernel_reproducing {H : Submodule ℝ C(UnitSphere d, ℝ)}
    {Y : Fin N → C(UnitSphere d, ℝ)} (hY_span : Submodule.span ℝ (Set.range Y) = H)
    (hY_orth : IsL2Orthonormal d Y) {f : C(UnitSphere d, ℝ)} (hf : f ∈ H)
    (x : UnitSphere d) :
    ∫ y : UnitSphere d, reproducingKernel Y x y * f y ∂(sphereMeasure d) = f x := by
  rw [← hY_span] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl⟩
    have h_int : ∀ j : Fin N, Integrable (fun y => (Y j x * Y j y) * Y i y) (sphereMeasure d) :=
      fun j =>
        (((continuous_const.mul (Y j).continuous).mul (Y i).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have h_sum : (fun y => reproducingKernel Y x y * Y i y) =
        fun y => ∑ j : Fin N, (Y j x * Y j y) * Y i y := by
      ext y; simp [reproducingKernel, Finset.sum_mul]
    rw [h_sum, integral_finsetSum _ fun j _ => h_int j]
    have h_term : ∀ j : Fin N,
        ∫ y : UnitSphere d, (Y j x * Y j y) * Y i y ∂(sphereMeasure d) =
          if j = i then Y i x else 0 := by
      intro j
      simp_rw [mul_assoc, integral_const_mul, hY_orth j i]
      split_ifs with h
      · subst h; simp
      · simp
    simp_rw [h_term, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | zero => simp
  | add f g _ _ ihf ihg =>
    have hK_cont : Continuous (fun y => reproducingKernel Y x y) := by
      dsimp only [reproducingKernel]
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul (Y a).continuous).add ih
    have hf_int : Integrable (fun y => reproducingKernel Y x y * f y) (sphereMeasure d) :=
      (hK_cont.mul f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hg_int : Integrable (fun y => reproducingKernel Y x y * g y) (sphereMeasure d) :=
      (hK_cont.mul g.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [FunLike.coe_add, Pi.add_apply, mul_add]
    rw [integral_add hf_int hg_int, ihf, ihg]
  | smul a f _ ihf =>
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h_eq : (fun y => reproducingKernel Y x y * (a * f y)) =
        fun y => a * (reproducingKernel Y x y * f y) := by
      ext y; ring
    rw [h_eq, integral_const_mul, ihf]

/-- `O(d)`-invariance of the reproducing kernel: `K (T x) (T y) = K x y`. -/
theorem reproducingKernel_orthogonal_invariant {H : Submodule ℝ C(UnitSphere d, ℝ)}
    (hH : IsOrthogonalInvariant H) {Y : Fin N → C(UnitSphere d, ℝ)}
    (hY_mem : ∀ j : Fin N, Y j ∈ H) (hY_span : Submodule.span ℝ (Set.range Y) = H)
    (hY_orth : IsL2Orthonormal d Y)
    (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x y : UnitSphere d) :
    reproducingKernel Y (sphereMap T x) (sphereMap T y) = reproducingKernel Y x y := by
  let φ : C(UnitSphere d, UnitSphere d) := ⟨sphereMap T, sphereMap_continuous T⟩
  let φ_inv : C(UnitSphere d, UnitSphere d) := ⟨sphereMap T.symm, sphereMap_continuous T.symm⟩
  let k_x : C(UnitSphere d, ℝ) :=
    ∑ j : Fin N, Y j x • Y j
  let g_x : C(UnitSphere d, ℝ) :=
    ∑ j : Fin N, Y j (sphereMap T x) • (Y j).comp φ
  have hk_mem : k_x ∈ H := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hY_mem j)
  have hg_mem : g_x ∈ H :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hH T (Y j) (hY_mem j))
  have hdiff_mem : g_x - k_x ∈ H := Submodule.sub_mem _ hg_mem hk_mem
  have hdiff_span : g_x - k_x ∈ Submodule.span ℝ (Set.range Y) := by rwa [hY_span]
  have h_coeff_zero : ∀ i : Fin N,
      ∫ z : UnitSphere d, (g_x z - k_x z) * Y i z ∂(sphereMeasure d) = 0 := by
    intro i
    have hg_int : Integrable (fun z => g_x z * Y i z) (sphereMeasure d) :=
      (g_x.continuous.mul (Y i).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hk_int : Integrable (fun z => k_x z * Y i z) (sphereMeasure d) :=
      (k_x.continuous.mul (Y i).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [sub_mul]
    rw [integral_sub hg_int hk_int]
    have hk_val : ∫ z : UnitSphere d, k_x z * Y i z ∂(sphereMeasure d) = Y i x := by
      have hk_eq : (fun z => k_x z * Y i z) = fun z => reproducingKernel Y x z * Y i z := by
        ext z; simp [k_x, reproducingKernel, mul_comm]
      rw [hk_eq]
      exact reproducingKernel_reproducing hY_span hY_orth (hY_mem i) x
    have hg_val : ∫ z : UnitSphere d, g_x z * Y i z ∂(sphereMeasure d) = Y i x := by
      let f : C(UnitSphere d, ℝ) := (Y i).comp φ_inv
      have hf_mem : f ∈ H := hH T.symm (Y i) (hY_mem i)
      let e : UnitSphere d ≃ᵐ UnitSphere d :=
        Homeomorph.toMeasurableEquiv
          { toEquiv := ⟨sphereMap T, sphereMap T.symm, sphereMap_symm_comp T, sphereMap_comp_symm T⟩
            continuous_toFun := sphereMap_continuous T
            continuous_invFun := sphereMap_continuous T.symm }
      have he_mp : MeasurePreserving e (sphereMeasure d) (sphereMeasure d) :=
        sphereMap_measurePreserving T
      have h_eq : (fun z => g_x z * Y i z) =
          fun z => reproducingKernel Y (sphereMap T x) (e z) * f (e z) := by
        ext z
        simp only [g_x, f, e, Homeomorph.toMeasurableEquiv_coe,
          FunLike.coe_sum, FunLike.coe_smul, ContinuousMap.comp_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, reproducingKernel, φ, φ_inv,
          ContinuousMap.coe_mk]
        change (∑ j, Y j (sphereMap T x) * Y j (sphereMap T z)) * Y i z =
          (∑ j, Y j (sphereMap T x) * Y j (sphereMap T z)) * Y i (sphereMap T.symm (sphereMap T z))
        rw [sphereMap_symm_comp]
      rw [h_eq]
      have hmp := he_mp.integral_comp'
        (g := fun w => reproducingKernel Y (sphereMap T x) w * f w)
      rw [hmp, reproducingKernel_reproducing hY_span hY_orth hf_mem (sphereMap T x)]
      simp [f, φ_inv, sphereMap_symm_comp]
    rw [hg_val, hk_val, sub_self]
  have h_zero : g_x - k_x = 0 := by
    have h_expand_span : ∀ (u : C(UnitSphere d, ℝ)), u ∈ Submodule.span ℝ (Set.range Y) →
        ∃ c : Fin N → ℝ, u = ∑ j : Fin N, c j • Y j := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem g hg =>
        rcases hg with ⟨j, rfl⟩
        refine ⟨fun k => if k = j then 1 else 0, ?_⟩
        simp
      | zero => exact ⟨fun _ => 0, by simp⟩
      | add a b _ _ iha ihb =>
        rcases iha with ⟨ca, rfl⟩
        rcases ihb with ⟨cb, rfl⟩
        refine ⟨fun j => ca j + cb j, ?_⟩
        simp [add_smul, Finset.sum_add_distrib]
      | smul r a _ iha =>
        rcases iha with ⟨ca, rfl⟩
        refine ⟨fun j => r * ca j, ?_⟩
        simp [Finset.smul_sum, smul_smul]
    have h_decomp : ∀ (u : C(UnitSphere d, ℝ)), u ∈ Submodule.span ℝ (Set.range Y) →
        (∀ i : Fin N, ∫ z : UnitSphere d, u z * Y i z ∂(sphereMeasure d) = 0) → u = 0 := by
      intro u hu hu_orth
      rcases h_expand_span u hu with ⟨c, rfl⟩
      have hc : ∀ i : Fin N, c i = 0 := by
        intro i
        have hi := hu_orth i
        have h_sum : ∫ z : UnitSphere d, (∑ j : Fin N, c j • Y j) z * Y i z ∂(sphereMeasure d) =
            ∑ j : Fin N, ∫ z : UnitSphere d, c j * (Y j z * Y i z) ∂(sphereMeasure d) := by
          have h_pt : (fun z => (∑ j : Fin N, c j • Y j) z * Y i z) =
              fun z => ∑ j : Fin N, c j * (Y j z * Y i z) := by
            ext z
            simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
          rw [h_pt]
          exact integral_finsetSum Finset.univ fun j _ =>
            (continuous_const.mul ((Y j).continuous.mul (Y i).continuous)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        rw [h_sum] at hi
        have h_eval : ∀ j : Fin N,
            ∫ z : UnitSphere d, c j * (Y j z * Y i z) ∂(sphereMeasure d) =
              c j * (if j = i then 1 else 0) := fun j => by
          rw [integral_const_mul, hY_orth j i]
        simp_rw [h_eval] at hi
        simpa using hi
      simp_rw [hc, zero_smul, Finset.sum_const_zero]
    exact h_decomp (g_x - k_x) hdiff_span h_coeff_zero
  have h_pt := congrArg (fun (f : C(UnitSphere d, ℝ)) => f y) (sub_eq_zero.mp h_zero)
  simpa [g_x, k_x, reproducingKernel, φ, mul_comm] using h_pt

/-- The reproducing kernel `K(x, y)` depends only on the inner product `⟪x, y⟫`. -/
theorem reproducingKernel_depends_only_on_inner {H : Submodule ℝ C(UnitSphere d, ℝ)}
    (hH : IsOrthogonalInvariant H) {Y : Fin N → C(UnitSphere d, ℝ)}
    (hY_mem : ∀ j : Fin N, Y j ∈ H) (hY_span : Submodule.span ℝ (Set.range Y) = H)
    (hY_orth : IsL2Orthonormal d Y)
    {x₁ y₁ x₂ y₂ : UnitSphere d}
    (h_inner : ⟪(x₁ : EuclideanSpace ℝ (Fin d)), (y₁ : EuclideanSpace ℝ (Fin d))⟫ =
      ⟪(x₂ : EuclideanSpace ℝ (Fin d)), (y₂ : EuclideanSpace ℝ (Fin d))⟫) :
    reproducingKernel Y x₁ y₁ = reproducingKernel Y x₂ y₂ := by
  obtain ⟨T, hTx, hTy⟩ := exists_isometry_map_pair x₁ y₁ x₂ y₂ h_inner
  rw [← hTx, ← hTy]
  exact (reproducingKernel_orthogonal_invariant hH hY_mem hY_span hY_orth T x₁ y₁).symm

/-- On the diagonal `y = x`, `K(x, x) = N / |S^{d-1}|`. -/
theorem reproducingKernel_diagonal (hd : 1 ≤ d) {H : Submodule ℝ C(UnitSphere d, ℝ)}
    (hH : IsOrthogonalInvariant H) {Y : Fin N → C(UnitSphere d, ℝ)}
    (hY_mem : ∀ j : Fin N, Y j ∈ H) (hY_span : Submodule.span ℝ (Set.range Y) = H)
    (hY_orth : IsL2Orthonormal d Y) (x : UnitSphere d) :
    reproducingKernel Y x x = (N : ℝ) / sphereArea d := by
  have h_const : ∀ y : UnitSphere d, reproducingKernel Y y y = reproducingKernel Y x x := by
    intro y
    apply reproducingKernel_depends_only_on_inner hH hY_mem hY_span hY_orth
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp y.2, mem_sphere_zero_iff_norm.mp x.2]
  have h_int_const : ∫ y : UnitSphere d, reproducingKernel Y y y ∂(sphereMeasure d) =
      reproducingKernel Y x x * sphereArea d := by
    simp_rw [h_const]
    rw [integral_const, smul_eq_mul, Measure.real, sphereArea, mul_comm]
  have h_int_sum : ∫ y : UnitSphere d, reproducingKernel Y y y ∂(sphereMeasure d) = (N : ℝ) := by
    simp only [reproducingKernel]
    have h_split : ∫ y : UnitSphere d, (∑ j : Fin N, Y j y * Y j y) ∂(sphereMeasure d) =
        ∑ j : Fin N, ∫ y : UnitSphere d, Y j y * Y j y ∂(sphereMeasure d) :=
      integral_finsetSum Finset.univ fun j _ =>
        ((Y j).continuous.mul (Y j).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [h_split]
    have h_one : ∀ j : Fin N, ∫ y : UnitSphere d, Y j y * Y j y ∂(sphereMeasure d) = 1 :=
      fun j => by simpa using hY_orth j j
    simp [h_one]
  have h_area_ne : sphereArea d ≠ 0 := (sphereArea_pos hd).ne'
  rw [h_int_const] at h_int_sum
  exact eq_div_of_mul_eq h_area_ne h_int_sum

/-- **Addition Theorem for Spherical Harmonics**: For any `O(d)`-invariant subspace `H` of
continuous functions on `S^{d-1}` with `L²(S^{d-1}, σ)`-orthonormal basis `{Y₁, …, Y_N}` (`N ≥ 1`),
there exists a normalized zonal function `P : ℝ → ℝ` with `P 1 = 1` and `|P t| ≤ 1` for
`t ∈ [-1, 1]` such that for all `x, y ∈ S^{d-1}`,
`∑ j, Y j x * Y j y = (N / |S^{d-1}|) * P ⟪x, y⟫`. -/
theorem addition_theorem (hd : 1 ≤ d) (hN : 1 ≤ N) {H : Submodule ℝ C(UnitSphere d, ℝ)}
    (hH : IsOrthogonalInvariant H) {Y : Fin N → C(UnitSphere d, ℝ)}
    (hY_mem : ∀ j : Fin N, Y j ∈ H) (hY_span : Submodule.span ℝ (Set.range Y) = H)
    (hY_orth : IsL2Orthonormal d Y) :
    ∃ P : ℝ → ℝ, P 1 = 1 ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 1, |P t| ≤ 1) ∧
      ∀ x y : UnitSphere d,
        reproducingKernel Y x y = ((N : ℝ) / sphereArea d) * P ⟪(x : EuclideanSpace ℝ (Fin d)),
          (y : EuclideanSpace ℝ (Fin d))⟫ := by
  classical
  let P : ℝ → ℝ := fun t =>
    if h : ∃ x y : UnitSphere d,
        ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ = t then
      (sphereArea d / (N : ℝ)) * reproducingKernel Y h.choose h.choose_spec.choose
    else 0
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have h_area_pos : 0 < sphereArea d := sphereArea_pos hd
  have h_const_ne : (N : ℝ) / sphereArea d ≠ 0 := (div_pos hN_pos h_area_pos).ne'
  have hP_eval : ∀ x y : UnitSphere d,
      P ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ =
        (sphereArea d / (N : ℝ)) * reproducingKernel Y x y := by
    intro x y
    have hex : ∃ x' y' : UnitSphere d,
        ⟪(x' : EuclideanSpace ℝ (Fin d)), (y' : EuclideanSpace ℝ (Fin d))⟫ =
          ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ := ⟨x, y, rfl⟩
    simp only [P]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    congr 1
    exact reproducingKernel_depends_only_on_inner hH hY_mem hY_span hY_orth hex.choose_spec.choose_spec
  refine ⟨P, ?_, ?_, ?_⟩
  · let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he0 : e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [e0]
    let x0 : UnitSphere d := ⟨e0, he0⟩
    have h_one : ⟪(x0 : EuclideanSpace ℝ (Fin d)), (x0 : EuclideanSpace ℝ (Fin d))⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x0.2, one_pow]
    conv_lhs => rw [← h_one]
    rw [hP_eval x0 x0, reproducingKernel_diagonal hd hH hY_mem hY_span hY_orth x0]
    field_simp [h_area_pos.ne', hN_pos.ne']
  · intro t ht
    by_cases hex : ∃ x y : UnitSphere d,
        ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ = t
    · obtain ⟨x, y, rfl⟩ := hex
      rw [hP_eval x y, abs_mul, abs_of_pos (div_pos h_area_pos hN_pos)]
      have hcs : |reproducingKernel Y x y| ≤
          Real.sqrt (reproducingKernel Y x x) * Real.sqrt (reproducingKernel Y y y) := by
        have h_sq : (∑ j : Fin N, Y j x * Y j y) ^ 2 ≤
            (∑ j : Fin N, Y j x ^ 2) * (∑ j : Fin N, Y j y ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Y j x) (fun j => Y j y)
        have h_sqrt := Real.sqrt_le_sqrt h_sq
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _)] at h_sqrt
        simpa [reproducingKernel, sq] using h_sqrt
      rw [reproducingKernel_diagonal hd hH hY_mem hY_span hY_orth x,
        reproducingKernel_diagonal hd hH hY_mem hY_span hY_orth y, Real.mul_self_sqrt
        (div_pos hN_pos h_area_pos).le] at hcs
      calc
        sphereArea d / (N : ℝ) * |reproducingKernel Y x y|
            ≤ sphereArea d / (N : ℝ) * ((N : ℝ) / sphereArea d) :=
          mul_le_mul_of_nonneg_left hcs (div_pos h_area_pos hN_pos).le
        _ = 1 := by field_simp [h_area_pos.ne', hN_pos.ne']
    · have hPt : P t = 0 := by
        simp only [P]
        exact dite_eq_right_of_eq_false (eq_false hex)
      simp [hPt]
  · intro x y
    rw [hP_eval x y]
    field_simp [h_area_pos.ne', hN_pos.ne']

/-- **Addition Theorem in `ℝ³` (`d = 3`)**: For an orthonormal basis `{Y₁, …, Y_{2l+1}}` of
degree-`l` spherical harmonics on `S²`,
`∑ j, Y j x * Y j y = ((2l + 1) / (4π)) * P_l ⟪x, y⟫`. -/
theorem addition_theorem_three (l : ℕ) {H : Submodule ℝ C(UnitSphere 3, ℝ)}
    (hH : IsOrthogonalInvariant H) {Y : Fin (2 * l + 1) → C(UnitSphere 3, ℝ)}
    (hY_mem : ∀ j : Fin (2 * l + 1), Y j ∈ H) (hY_span : Submodule.span ℝ (Set.range Y) = H)
    (hY_orth : IsL2Orthonormal 3 Y) :
    ∃ P : ℝ → ℝ, P 1 = 1 ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 1, |P t| ≤ 1) ∧
      ∀ x y : UnitSphere 3,
        reproducingKernel Y x y = (((2 * l + 1 : ℕ) : ℝ) / (4 * Real.pi)) *
          P ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ := by
  obtain ⟨P, hP1, hPbdd, hPeq⟩ :=
    addition_theorem (d := 3) (N := 2 * l + 1) (by norm_num) (by omega) hH hY_mem hY_span hY_orth
  refine ⟨P, hP1, hPbdd, fun x y => ?_⟩
  rw [hPeq x y, sphereArea_three]

end AdditionTheorem

end SphericalHarmonicsAddition
