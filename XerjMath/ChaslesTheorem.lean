module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace ChaslesTheorem

open scoped InnerProductSpace Matrix

section Helpers

private lemma affineIsometryEquiv_apply_eq_linear_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E ≃ᵃⁱ[ℝ] E) (x : E) :
    f x = f.linearIsometryEquiv x + f 0 := by
  have h := f.map_vadd 0 x
  simp only [vadd_eq_add, add_zero] at h
  rw [h, add_comm]

private lemma linearIsometryEquiv_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (R : E ≃ₗᵢ[ℝ] E) :
    R.toLinearMap.adjoint = R.symm.toLinearMap := by
  ext x
  refine ext_inner_left ℝ fun y => ?_
  rw [LinearMap.adjoint_inner_right]
  change inner ℝ (R y) x = inner ℝ y (R.symm x)
  conv_lhs => rw [← R.apply_symm_apply x]
  exact R.inner_map_map y (R.symm x)

private lemma toRealAffineIsometryEquiv_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E ≃ᵢ E) :
    f.toRealAffineIsometryEquiv.linearIsometryEquiv = f.toRealLinearIsometryEquiv := by
  ext x
  have h := f.toRealAffineIsometryEquiv.map_vadd 0 x
  simp only [IsometryEquiv.coeFn_toRealAffineIsometryEquiv, vadd_eq_add, add_zero] at h
  have h1 : f.toRealAffineIsometryEquiv.linearIsometryEquiv x = f x - f 0 :=
    eq_sub_of_add_eq h.symm
  rw [h1, IsometryEquiv.toRealLinearIsometryEquiv_apply]

end Helpers

section TwoD

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma det_sub_id_twoD (R : R2 ≃ₗᵢ[ℝ] R2)
    (hdet : LinearMap.det R.toLinearMap = 1) :
    R = LinearIsometryEquiv.refl ℝ R2 ∨
      LinearMap.det (LinearMap.id - R.toLinearMap) ≠ 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let M : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix b b R.toLinearMap
  have hMdet : M.det = 1 := by
    rwa [LinearMap.det_toMatrix b]
  have hMortho : Mᵀ * M = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hinner : inner ℝ (R (b i)) (R (b j)) = inner ℝ (b i) (b j) :=
      R.inner_map_map _ _
    have h1 : inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 := by
      simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, eq_comm]
    have h2 : inner ℝ (R (b i)) (R (b j)) = ∑ k : Fin 2, M k i * M k j := by
      have hcoe : ∀ x : R2, (R.toLinearMap : R2 → R2) x = R x := fun _ => rfl
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, M, LinearMap.toMatrix_apply,
        b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, hcoe]
      ring
    rw [h2, h1] at hinner
    simpa [Fin.sum_univ_two] using hinner
  set a := M 0 0
  set b0 := M 1 0
  set c := M 0 1
  set d := M 1 1
  have h00 : a * a + b0 * b0 = 1 := by
    have := congr_fun (congr_fun hMortho 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : a * c + b0 * d = 0 := by
    have := congr_fun (congr_fun hMortho 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hdet2 : a * d - c * b0 = 1 := by
    simpa [Matrix.det_fin_two] using hMdet
  have hd_eq : d = a := by
    linear_combination -d * h00 + a * hdet2 + b0 * h01
  have hc_eq : c = -b0 := by
    rw [eq_neg_iff_add_eq_zero]
    linear_combination -c * h00 - b0 * hdet2 + a * h01
  have hdet_sub : LinearMap.det (LinearMap.id - R.toLinearMap) = 2 * (1 - a) := by
    rw [← LinearMap.det_toMatrix b (LinearMap.id - R.toLinearMap), map_sub,
      LinearMap.toMatrix_id, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    change (1 - a) * (1 - d) - (0 - c) * (0 - b0) = 2 * (1 - a)
    rw [hd_eq, hc_eq]
    nlinarith
  by_cases ha : a = 1
  · left
    have hb0 : b0 = 0 := by nlinarith
    have hMat : M = 1 := by
      ext p q
      fin_cases p <;> fin_cases q <;> simp [a, b0, c, d, hd_eq, hc_eq, ha, hb0]
    have hR : R.toLinearMap = LinearMap.id := by
      apply (LinearMap.toMatrix b b).injective
      rw [LinearMap.toMatrix_id]
      exact hMat
    exact LinearIsometryEquiv.ext fun x => congr_fun (congr_arg DFunLike.coe hR) x
  · right
    rw [hdet_sub]
    intro hzero
    apply ha
    linarith

/-- **Chasles's theorem (2D)**: Every orientation-preserving affine isometry of `ℝ²`
is either a pure translation or a rotation about a unique fixed point. -/
theorem chasles_2d (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hdet : LinearMap.det f.linearIsometryEquiv.toLinearMap = 1) :
    (∃ v : EuclideanSpace ℝ (Fin 2), ∀ x, f x = x + v) ∨
      (∃! c : EuclideanSpace ℝ (Fin 2),
        f c = c ∧ ∀ x, f x = c + f.linearIsometryEquiv (x - c)) := by
  rcases det_sub_id_twoD f.linearIsometryEquiv hdet with hR | hdet_ne
  · left
    refine ⟨f 0, fun x => ?_⟩
    rw [affineIsometryEquiv_apply_eq_linear_add, hR]
    rfl
  · right
    have hunit : IsUnit (LinearMap.id - f.linearIsometryEquiv.toLinearMap) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
    let u := hunit.unit
    let invT : R2 →ₗ[ℝ] R2 := (u⁻¹ : Units (Module.End ℝ R2)).val
    have hright : (LinearMap.id - f.linearIsometryEquiv.toLinearMap) ∘ₗ invT = LinearMap.id :=
      Units.mul_inv u
    have hleft : invT ∘ₗ (LinearMap.id - f.linearIsometryEquiv.toLinearMap) = LinearMap.id :=
      Units.inv_mul u
    let c := invT (f 0)
    have hc_eq : c - f.linearIsometryEquiv c = f 0 := by
      have h := congr_fun (congr_arg DFunLike.coe hright) (f 0)
      simpa [LinearMap.comp_apply, c] using h
    have hfix : f c = c := by
      rw [affineIsometryEquiv_apply_eq_linear_add, ← hc_eq]
      abel
    refine ⟨c, ⟨hfix, fun x => ?_⟩, fun c' ⟨hc', _⟩ => ?_⟩
    · rw [affineIsometryEquiv_apply_eq_linear_add, ← hc_eq, map_sub]
      abel
    · have hc'_eq : ((LinearMap.id - f.linearIsometryEquiv.toLinearMap : R2 →ₗ[ℝ] R2)) c' = f 0 := by
        have h := affineIsometryEquiv_apply_eq_linear_add f c'
        rw [hc'] at h
        change c' - f.linearIsometryEquiv c' = f 0
        exact (eq_sub_of_add_eq' h.symm).symm
      have h := congr_arg invT hc'_eq
      have h2 := congr_fun (congr_arg DFunLike.coe hleft) c'
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
      rw [h2] at h
      exact h

/-- **Chasles's theorem (2D, isometry form)**: Every orientation-preserving isometric
bijection of `ℝ²` is either a pure translation or a rotation about a unique fixed point. -/
theorem chasles_2d_isometry (f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (hdet : LinearMap.det f.toRealLinearIsometryEquiv.toLinearMap = 1) :
    (∃ v : EuclideanSpace ℝ (Fin 2), ∀ x, f x = x + v) ∨
      (∃! c : EuclideanSpace ℝ (Fin 2),
        f c = c ∧ ∀ x, f x = c + f.toRealLinearIsometryEquiv (x - c)) := by
  have h := chasles_2d f.toRealAffineIsometryEquiv
  rw [toRealAffineIsometryEquiv_linearIsometryEquiv] at h
  exact h hdet

end TwoD

section ThreeD

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private lemma det_adjoint_R3 (T : R3 →ₗ[ℝ] R3) :
    LinearMap.det T.adjoint = LinearMap.det T := by
  let b := stdOrthonormalBasis ℝ R3
  rw [← LinearMap.det_toMatrix b.toBasis T.adjoint,
    ← LinearMap.det_toMatrix b.toBasis T,
    LinearMap.toMatrix_adjoint b b,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.det_transpose]

private lemma exists_unit_fixed_threeD (R : R3 ≃ₗᵢ[ℝ] R3)
    (hdet : LinearMap.det R.toLinearMap = 1) :
    ∃ u : R3, ‖u‖ = 1 ∧ R u = u := by
  have hadj : (LinearMap.id - R.toLinearMap).adjoint = LinearMap.id - R.symm.toLinearMap := by
    rw [map_sub, LinearMap.adjoint_id, linearIsometryEquiv_adjoint]
  have hcomp : R.symm.toLinearMap ∘ₗ (R.toLinearMap - LinearMap.id) =
      LinearMap.id - R.symm.toLinearMap := by
    ext x
    simp
  have hdet_symm : LinearMap.det R.symm.toLinearMap = 1 := by
    have hmul : LinearMap.det (R.symm.toLinearMap ∘ₗ R.toLinearMap) = 1 := by
      have h1 : R.symm.toLinearMap ∘ₗ R.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [h1, LinearMap.det_id]
    rw [LinearMap.det_comp, hdet, mul_one] at hmul
    exact hmul
  have hdet_sub : LinearMap.det (LinearMap.id - R.toLinearMap) = 0 := by
    have h1 : LinearMap.det (LinearMap.id - R.toLinearMap) =
        LinearMap.det (LinearMap.id - R.symm.toLinearMap) := by
      rw [← hadj, det_adjoint_R3]
    have h2 : LinearMap.det (LinearMap.id - R.symm.toLinearMap) =
        -LinearMap.det (LinearMap.id - R.toLinearMap) := by
      rw [← hcomp, LinearMap.det_comp, hdet_symm, one_mul]
      have hneg : R.toLinearMap - LinearMap.id = (-1 : ℝ) • (LinearMap.id - R.toLinearMap) := by
        ext x; simp
      rw [hneg, LinearMap.det_smul]
      have hfin : Module.finrank ℝ R3 = 3 := by simp
      rw [hfin]
      norm_num
    linarith
  let T : R3 →ₗ[ℝ] R3 := LinearMap.id - R.toLinearMap
  have hnot_inj : ¬ Function.Injective T := by
    intro hinj
    have hbij : Function.Bijective T :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective T hbij
    have hmul : LinearMap.det e.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hid : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [hid, LinearMap.det_id]
    have he : e.toLinearMap = T := rfl
    rw [he] at hmul
    change LinearMap.det (LinearMap.id - R.toLinearMap) * LinearMap.det e.symm.toLinearMap = 1 at hmul
    rw [hdet_sub, zero_mul] at hmul
    norm_num at hmul
  rw [Function.Injective, not_forall] at hnot_inj
  rcases hnot_inj with ⟨x, hnot⟩
  push Not at hnot
  rcases hnot with ⟨y, hTxy, hxy⟩
  let v : R3 := x - y
  have hvne : v ≠ 0 := sub_ne_zero.mpr hxy
  have hRv : R v = v := by
    have hTv : T v = 0 := by
      simp only [v, map_sub, hTxy, sub_self]
    have hTv' : v - R v = 0 := hTv
    exact (sub_eq_zero.mp hTv').symm
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hvne, ?_⟩
  rw [map_smul, hRv]

private lemma fixed_ortho_implies_id (R : R3 ≃ₗᵢ[ℝ] R3)
    (hdet : LinearMap.det R.toLinearMap = 1)
    {u w : R3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : inner ℝ u w = 0)
    (hRu : R u = u) (hRw : R w = w) :
    R = LinearIsometryEquiv.refl ℝ R3 := by
  let S : Submodule ℝ R3 := Submodule.span ℝ {u} ⊔ Submodule.span ℝ {w}
  have hfin1 : Module.finrank ℝ (Submodule.span ℝ {u}) = 1 :=
    finrank_span_singleton (by intro h0; simp [h0] at hu)
  have hfin2 : Module.finrank ℝ (Submodule.span ℝ {w}) = 1 :=
    finrank_span_singleton (by intro h0; simp [h0] at hw)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {u}) (Submodule.span ℝ {w})
  have hfin : Module.finrank ℝ S ≤ 2 := by
    change Module.finrank ℝ ↥(Submodule.span ℝ {u} ⊔ Submodule.span ℝ {w}) ≤ 2
    linarith
  have horth_sum := S.finrank_add_finrank_orthogonal
  have hfinR3 : Module.finrank ℝ R3 = 3 := by simp
  rw [hfinR3] at horth_sum
  have horth_pos : 0 < Module.finrank ℝ Sᗮ := by omega
  have horth_ne : Sᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at horth_pos
    omega
  rw [Submodule.ne_bot_iff] at horth_ne
  rcases horth_ne with ⟨z0, hz0_mem, hz0_ne⟩
  let z : R3 := ‖z0‖⁻¹ • z0
  have hz_mem : z ∈ Sᗮ := Sᗮ.smul_mem ‖z0‖⁻¹ hz0_mem
  have hz : ‖z‖ = 1 := norm_smul_inv_norm hz0_ne
  have huz : inner ℝ u z = 0 := by
    have huS : u ∈ S := Submodule.mem_sup_left (Submodule.mem_span_singleton_self u)
    exact (Submodule.mem_orthogonal S z).mp hz_mem u huS
  have hwz : inner ℝ w z = 0 := by
    have hwS : w ∈ S := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    exact (Submodule.mem_orthogonal S z).mp hz_mem w hwS
  let v : Fin 3 → R3 := ![u, w, z]
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, hu, hw, hz, huw, huz, hwz, real_inner_comm]
  let b : Module.Basis (Fin 3) ℝ R3 :=
    basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent (by simp)
  have hb0 : b 0 = u := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank, v]
  have hb1 : b 1 = w := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank, v]
  have hb2 : b 2 = z := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank, v]
  let M := LinearMap.toMatrix b b R.toLinearMap
  have hRz_exp : R z = M 0 2 • u + M 1 2 • w + M 2 2 • z := by
    have h := (b.sum_equivFun (R z)).symm
    simp only [Fin.sum_univ_three, hb0, hb1, hb2] at h
    have hc : ∀ i : Fin 3, b.equivFun (R z) i = M i 2 := by
      intro i
      simp [M, LinearMap.toMatrix_apply, hb2]
    rw [hc 0, hc 1, hc 2] at h
    simpa [add_assoc] using h
  have hM02 : M 0 2 = 0 := by
    have h1 : inner ℝ u (R z) = 0 := by
      rw [← hRu, R.inner_map_map, huz]
    rw [hRz_exp, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, hu, huw, huz] at h1
    linarith
  have hM12 : M 1 2 = 0 := by
    have h1 : inner ℝ w (R z) = 0 := by
      rw [← hRw, R.inner_map_map, hwz]
    rw [hRz_exp, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, hw, hM02, zero_mul, zero_add,
      hwz, mul_zero, add_zero, one_pow, mul_one] at h1
    exact h1
  have hM00 : M 0 0 = 1 := by
    simp only [M, LinearMap.toMatrix_apply]
    change (b.repr (R (b 0))) 0 = 1; rw [hb0, hRu, ← hb0, b.repr_self]; simp
  have hM10 : M 1 0 = 0 := by
    simp only [M, LinearMap.toMatrix_apply]
    change (b.repr (R (b 0))) 1 = 0; rw [hb0, hRu, ← hb0, b.repr_self]; simp
  have hM20 : M 2 0 = 0 := by
    simp only [M, LinearMap.toMatrix_apply]
    change (b.repr (R (b 0))) 2 = 0; rw [hb0, hRu, ← hb0, b.repr_self]; simp
  have hM01 : M 0 1 = 0 := by
    simp only [M, LinearMap.toMatrix_apply]
    change (b.repr (R (b 1))) 0 = 0; rw [hb1, hRw, ← hb1, b.repr_self]; simp
  have hM11 : M 1 1 = 1 := by
    simp only [M, LinearMap.toMatrix_apply]
    change (b.repr (R (b 1))) 1 = 1; rw [hb1, hRw, ← hb1, b.repr_self]; simp
  have hM21 : M 2 1 = 0 := by
    simp only [M, LinearMap.toMatrix_apply]
    change (b.repr (R (b 1))) 2 = 0; rw [hb1, hRw, ← hb1, b.repr_self]; simp
  have hMdet : M.det = 1 := by
    rwa [LinearMap.det_toMatrix b]
  have hM22 : M 2 2 = 1 := by
    rw [Matrix.det_fin_three] at hMdet
    rw [hM00, hM10, hM20, hM01, hM11, hM21, hM02, hM12] at hMdet
    linarith
  have hRz : R z = z := by
    rw [hRz_exp, hM02, hM12, hM22, zero_smul, zero_smul, one_smul, zero_add, zero_add]
  have hR_id : R.toLinearMap = LinearMap.id := by
    apply b.ext
    intro j
    fin_cases j <;> simp [hb0, hb1, hb2, hRu, hRw, hRz]
  exact LinearIsometryEquiv.ext fun x => congr_fun (congr_arg DFunLike.coe hR_id) x

/-- **Chasles's theorem (3D, screw displacement theorem)**: Every orientation-preserving
affine isometry of `ℝ³` is a screw displacement, i.e., a rotation around an axis
with unit direction `u` passing through a point `p` (which may be chosen orthogonal to `u`),
composed with a translation `d • u` along the axis. -/
theorem chasles_3d (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hdet : LinearMap.det f.linearIsometryEquiv.toLinearMap = 1) :
    ∃ (u : EuclideanSpace ℝ (Fin 3)) (d : ℝ) (p : EuclideanSpace ℝ (Fin 3)),
      ‖u‖ = 1 ∧ f.linearIsometryEquiv u = u ∧ inner ℝ p u = 0 ∧
        ∀ x, f x = p + f.linearIsometryEquiv (x - p) + d • u := by
  by_cases hR : f.linearIsometryEquiv = LinearIsometryEquiv.refl ℝ R3
  · by_cases hv : f 0 = 0
    · refine ⟨EuclideanSpace.single 0 1, 0, 0, ?_, ?_, ?_, fun x => ?_⟩
      · simp
      · simp [hR]
      · simp
      · rw [affineIsometryEquiv_apply_eq_linear_add, hR, hv]
        simp
    · refine ⟨‖f 0‖⁻¹ • f 0, ‖f 0‖, 0, norm_smul_inv_norm hv, ?_, ?_, fun x => ?_⟩
      · simp [hR]
      · simp
      · rw [affineIsometryEquiv_apply_eq_linear_add, hR]
        simp only [LinearIsometryEquiv.coe_refl, id_eq, sub_zero, zero_add, smul_smul]
        rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  · rcases exists_unit_fixed_threeD f.linearIsometryEquiv hdet with ⟨u, hu, hRu⟩
    let U : Submodule ℝ R3 := Submodule.span ℝ {u}
    let W := Uᗮ
    have hW_mem : ∀ w ∈ W, f.linearIsometryEquiv w ∈ W := by
      intro w hw y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨t, rfl⟩
      rw [← hRu, ← map_smul, f.linearIsometryEquiv.inner_map_map]
      exact hw (t • u) (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self u))
    let T_W : W →ₗ[ℝ] W :=
      { toFun := fun w => ⟨w.1 - f.linearIsometryEquiv w.1, W.sub_mem w.2 (hW_mem w.1 w.2)⟩
        map_add' := fun x y => by
          ext; simp [sub_add_sub_comm]
        map_smul' := fun c x => by
          ext; simp [smul_sub] }
    have hTW_inj : Function.Injective T_W := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      by_contra hw_ne
      have hw1_ne : (w : R3) ≠ 0 := fun h => hw_ne (Subtype.ext h)
      have hRw : f.linearIsometryEquiv w.1 = w.1 := by
        have := congr_arg Subtype.val hw
        simp only [T_W, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero, sub_eq_zero] at this
        exact this.symm
      let w1 : R3 := ‖(w : R3)‖⁻¹ • (w : R3)
      have hw1_norm : ‖w1‖ = 1 := norm_smul_inv_norm hw1_ne
      have hRw1 : f.linearIsometryEquiv w1 = w1 := by simp [w1, hRw]
      have huw1 : inner ℝ u w1 = 0 := by
        have hw1_mem : w1 ∈ W := W.smul_mem _ w.2
        exact hw1_mem u (Submodule.mem_span_singleton_self u)
      exact hR (fixed_ortho_implies_id f.linearIsometryEquiv hdet hu hw1_norm huw1 hRu hRw1)
    have hTW_surj : Function.Surjective T_W :=
      LinearMap.injective_iff_surjective.mp hTW_inj
    let d : ℝ := inner ℝ (f 0) u
    let v_perp : R3 := f 0 - d • u
    have hv_perp : v_perp ∈ W := by
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨t, rfl⟩
      rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
      have hcomm : inner ℝ u (f 0) = d := (real_inner_comm u (f 0)).symm
      rw [hcomm]
      ring
    rcases hTW_surj ⟨v_perp, hv_perp⟩ with ⟨p, hp⟩
    have hp_eq : p.1 - f.linearIsometryEquiv p.1 = v_perp := congr_arg Subtype.val hp
    have hpu : inner ℝ p.1 u = 0 := by
      rw [real_inner_comm]
      exact p.2 u (Submodule.mem_span_singleton_self u)
    refine ⟨u, d, p.1, hu, hRu, hpu, fun x => ?_⟩
    rw [affineIsometryEquiv_apply_eq_linear_add, map_sub]
    have hf0 : f 0 = p.1 - f.linearIsometryEquiv p.1 + d • u := by
      rw [hp_eq]
      simp [v_perp]
    rw [hf0]
    abel

/-- **Chasles's theorem (3D, isometry form)**: Every orientation-preserving isometric
bijection of `ℝ³` is a screw displacement. -/
theorem chasles_3d_isometry (f : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))
    (hdet : LinearMap.det f.toRealLinearIsometryEquiv.toLinearMap = 1) :
    ∃ (u : EuclideanSpace ℝ (Fin 3)) (d : ℝ) (p : EuclideanSpace ℝ (Fin 3)),
      ‖u‖ = 1 ∧ f.toRealLinearIsometryEquiv u = u ∧ inner ℝ p u = 0 ∧
        ∀ x, f x = p + f.toRealLinearIsometryEquiv (x - p) + d • u := by
  have h := chasles_3d f.toRealAffineIsometryEquiv
  rw [toRealAffineIsometryEquiv_linearIsometryEquiv] at h
  exact h hdet

end ThreeD

end ChaslesTheorem
