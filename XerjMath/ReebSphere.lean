module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Topology.Compactness.Compact

/-!
# Reeb Sphere Theorem and Two-Hemisphere Gluing

This file formalizes:
1. **Radial Alexander trick** (`radialHomeomorph`): any homeomorphism of `S^{n-1}` extends
   radially to a homeomorphism of the closed `n`-ball `D^n`.
2. **Two-hemisphere gluing theorem** (`homeomorph_sphere_of_two_balls`): any compact Hausdorff
   space covered by two closed `n`-balls glued along their boundary `S^{n-1}` is homeomorphic
   to `S^n`.
3. **Critical points on compact manifolds** (`exists_min_max_critical_of_compact`): any
   differentiable real-valued function on a nonempty compact manifold attains its global minimum
   and maximum at critical points.
4. **Reeb sphere theorem** (`reeb_sphere_of_level_balls`): if a continuous function on a compact
   Hausdorff space has sublevel and superlevel sets at a regular value `c` homeomorphic to `D^n`
   with boundary `{x | f x = c}` mapping to `S^{n-1}`, then the space is homeomorphic to `S^n`.
-/

public section

namespace ReebSphere

open Metric Set Filter Topology

section RadialExtension

private noncomputable def radialUnit {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

private noncomputable def radialMap {n : ℕ}
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  if hx : (x : EuclideanSpace ℝ (Fin n)) = 0 then ⟨0, mem_closedBall_self zero_le_one⟩
  else
    ⟨‖(x : EuclideanSpace ℝ (Fin n))‖ • (ψ (radialUnit (x : EuclideanSpace ℝ (Fin n)) hx) :
        EuclideanSpace ℝ (Fin n)), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_norm,
        mem_sphere_zero_iff_norm.mp (ψ (radialUnit (x : EuclideanSpace ℝ (Fin n)) hx)).2, mul_one]
      exact mem_closedBall_zero_iff.mp x.2⟩

private lemma norm_radialMap {n : ℕ}
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖(radialMap ψ x : EuclideanSpace ℝ (Fin n))‖ = ‖(x : EuclideanSpace ℝ (Fin n))‖ := by
  dsimp only [radialMap]
  split_ifs with hx
  · simp [hx]
  · rw [norm_smul, norm_norm,
      mem_sphere_zero_iff_norm.mp (ψ (radialUnit (x : EuclideanSpace ℝ (Fin n)) hx)).2, mul_one]

private lemma radialMap_of_ne_zero {n : ℕ}
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx : (x : EuclideanSpace ℝ (Fin n)) ≠ 0) :
    (radialMap ψ x : EuclideanSpace ℝ (Fin n)) =
      ‖(x : EuclideanSpace ℝ (Fin n))‖ • (ψ (radialUnit (x : EuclideanSpace ℝ (Fin n)) hx) :
        EuclideanSpace ℝ (Fin n)) := by
  dsimp only [radialMap]
  split_ifs with h0
  · exact absurd h0 hx
  rfl

private lemma radialMap_comp {n : ℕ}
    {ψ₁ ψ₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h_inv : Function.LeftInverse ψ₁ ψ₂)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    radialMap ψ₁ (radialMap ψ₂ x) = x := by
  let E := EuclideanSpace ℝ (Fin n)
  apply Subtype.ext
  by_cases hx : (x : E) = 0
  · simp [radialMap, hx]
  · have hx_pos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr hx
    have hfx : (radialMap ψ₂ x : E) ≠ 0 := by
      rw [← norm_pos_iff, norm_radialMap]
      exact hx_pos
    have h_eq : ‖(radialMap ψ₂ x : E)‖⁻¹ • (radialMap ψ₂ x : E) =
        (ψ₂ (radialUnit (x : E) hx) : E) := by
      rw [norm_radialMap, radialMap_of_ne_zero ψ₂ hx, smul_smul, inv_mul_cancel₀ hx_pos.ne',
        one_smul]
    have h_sub : radialUnit (radialMap ψ₂ x : E) hfx = ψ₂ (radialUnit (x : E) hx) :=
      Subtype.ext h_eq
    rw [radialMap_of_ne_zero ψ₁ hfx, norm_radialMap, h_sub, h_inv]
    dsimp only [radialUnit]
    rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]

private lemma continuous_radialMap {n : ℕ}
    {ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hψ : Continuous ψ) : Continuous (radialMap ψ) := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : (x₀ : E) = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {x} hx => ?_⟩
    have hx_norm : ‖(x : E)‖ < ε := by
      simpa [Subtype.dist_eq, hx₀, dist_zero_right] using hx
    rw [Subtype.dist_eq, show (radialMap ψ x₀ : E) = 0 by simp [radialMap, hx₀],
      dist_zero_right, norm_radialMap]
    exact hx_norm
  · have h_open : IsOpen {x : closedBall (0 : E) 1 | (x : E) ≠ 0} :=
      isOpen_ne.preimage continuous_subtypeVal
    have h_mem : {x : closedBall (0 : E) 1 | (x : E) ≠ 0} ∈ 𝓝 x₀ := h_open.mem_nhds hx₀
    let g : {x : closedBall (0 : E) 1 // (x : E) ≠ 0} → closedBall (0 : E) 1 := fun x =>
      ⟨‖(x.1 : E)‖ • (ψ (radialUnit (x.1 : E) x.2) : E), by
        rw [mem_closedBall_zero_iff, norm_smul, norm_norm,
          mem_sphere_zero_iff_norm.mp (ψ (radialUnit (x.1 : E) x.2)).2, mul_one]
        exact mem_closedBall_zero_iff.mp x.1.2⟩
    have hg_cont : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      refine (continuous_norm.comp (continuous_subtypeVal.comp continuous_subtypeVal)).smul ?_
      refine continuous_subtypeVal.comp (hψ.comp ?_)
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_norm.comp (continuous_subtypeVal.comp continuous_subtypeVal)).inv₀
        (fun x => norm_ne_zero_iff.mpr x.2)).smul
        (continuous_subtypeVal.comp continuous_subtypeVal)
    have h_sub_cont : Continuous ({x : closedBall (0 : E) 1 | (x : E) ≠ 0}.domRestrict (radialMap ψ)) := by
      refine hg_cont.congr fun x => ?_
      dsimp only [Set.domRestrict, radialMap, g]
      split_ifs with h0
      · exact absurd h0 x.2
      rfl
    exact (continuousOn_iff_continuous_domRestrict.mpr h_sub_cont).continuousAt h_mem

/-- Radial extension of a homeomorphism `φ : sphere 0 1 ≃ₜ sphere 0 1` on `S^{n-1}` to a
homeomorphism of the closed ball `closedBall 0 1` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def radialHomeomorph (n : ℕ)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun := radialMap φ
  invFun := radialMap φ.symm
  left_inv := radialMap_comp φ.left_inv
  right_inv := radialMap_comp φ.right_inv
  continuous_toFun := continuous_radialMap φ.continuous
  continuous_invFun := continuous_radialMap φ.symm.continuous

@[simp]
lemma radialHomeomorph_apply_mem_sphere {n : ℕ}
    (φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (radialHomeomorph n φ ⟨u.1, sphere_subset_closedBall u.2⟩ : EuclideanSpace ℝ (Fin n)) =
      (φ u : EuclideanSpace ℝ (Fin n)) := by
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hu_ne : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    rw [← norm_ne_zero_iff, hu_norm]
    exact one_ne_zero
  change (radialMap φ ⟨u.1, sphere_subset_closedBall u.2⟩ : EuclideanSpace ℝ (Fin n)) =
    (φ u : EuclideanSpace ℝ (Fin n))
  rw [radialMap_of_ne_zero (⇑φ) hu_ne]
  change ‖(u : EuclideanSpace ℝ (Fin n))‖ • (φ (radialUnit (u : EuclideanSpace ℝ (Fin n)) hu_ne) :
    EuclideanSpace ℝ (Fin n)) = (φ u : EuclideanSpace ℝ (Fin n))
  rw [hu_norm, one_smul]
  congr 2
  apply Subtype.ext
  simp [radialUnit, hu_norm]

end RadialExtension

section TwoHemisphereGluing

private noncomputable def northHemisphere (n : ℕ)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (x : EuclideanSpace ℝ (Fin n)).ofLp
      (Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2))), by
    rw [mem_sphere_zero_iff_norm]
    have h_sq : ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (x : EuclideanSpace ℝ (Fin n)).ofLp
        (Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hx_le : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      have h_nonneg : 0 ≤ 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n))]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h_nonneg]
      have h_eq : ∑ i : Fin n, (x : EuclideanSpace ℝ (Fin n)).ofLp i ^ 2 =
          ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      rw [h_eq]
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
      (x : EuclideanSpace ℝ (Fin n)).ofLp
      (Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2))))]⟩

private noncomputable def southHemisphere (n : ℕ)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (x : EuclideanSpace ℝ (Fin n)).ofLp
      (-Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2))), by
    rw [mem_sphere_zero_iff_norm]
    have h_sq : ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (x : EuclideanSpace ℝ (Fin n)).ofLp
        (-Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hx_le : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      have h_nonneg : 0 ≤ 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n))]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs, neg_sq,
        Real.sq_sqrt h_nonneg]
      have h_eq : ∑ i : Fin n, (x : EuclideanSpace ℝ (Fin n)).ofLp i ^ 2 =
          ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      rw [h_eq]
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
      (x : EuclideanSpace ℝ (Fin n)).ofLp
      (-Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2))))]⟩

private lemma continuous_northHemisphere (n : ℕ) : Continuous (northHemisphere n) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_norm.comp continuous_subtypeVal).pow 2))
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp continuous_subtypeVal

private lemma continuous_southHemisphere (n : ℕ) : Continuous (southHemisphere n) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact (Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_norm.comp continuous_subtypeVal).pow 2))).neg
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp continuous_subtypeVal

/-- **Two-hemisphere gluing / Alexander-trick theorem**: if a compact Hausdorff space `X` is
covered by two continuous injective images of the closed `n`-ball `D^n` whose intersection
coincides with the images of their boundaries `S^{n-1}`, then `X` is homeomorphic to `S^n`. -/
theorem homeomorph_sphere_of_two_balls {n : ℕ} {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X]
    (e₁ e₂ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → X)
    (he₁_cont : Continuous e₁) (he₁_inj : Function.Injective e₁)
    (he₂_cont : Continuous e₂) (he₂_inj : Function.Injective e₂)
    (h_cover : range e₁ ∪ range e₂ = univ)
    (h_bd_eq : e₁ '' {x | (x : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1} =
      e₂ '' {x | (x : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1})
    (h_inter : range e₁ ∩ range e₂ ⊆
      e₁ '' {x | (x : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1}) :
    Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  let D := closedBall (0 : E) 1
  let S := sphere (0 : E) 1
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let j : S → D := fun u => ⟨u.1, sphere_subset_closedBall u.2⟩
  have hj_inj : Function.Injective j := fun u v h => Subtype.ext (congr_arg (Subtype.val : D → E) h)
  -- Homeomorphisms from `S` onto the common boundary `B := e₁ '' {x | x.1 ∈ S}` in `X`.
  let B : Set X := e₁ '' {x : D | (x : E) ∈ S}
  let e₁S_eq : S ≃ B := Equiv.ofBijective (fun u : S => (⟨e₁ (j u), ⟨j u, u.2, rfl⟩⟩ : B))
    ⟨fun u v h => hj_inj (he₁_inj (Subtype.ext_iff.mp h)),
     fun ⟨_, x, hx, hz⟩ => ⟨⟨x.1, hx⟩, Subtype.ext hz⟩⟩
  let h₁S : S ≃ₜ B := Continuous.homeoOfEquivCompactToT2 (f := e₁S_eq)
    ((he₁_cont.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _)
  let e₂S_eq : S ≃ B := Equiv.ofBijective
    (fun u : S => (⟨e₂ (j u), by dsimp only [B]; rw [h_bd_eq]; exact ⟨j u, u.2, rfl⟩⟩ : B))
    ⟨fun u v h => hj_inj (he₂_inj (Subtype.ext_iff.mp h)),
     fun ⟨_, hz⟩ => by
       have hz' := hz
       dsimp only [B] at hz'
       rw [h_bd_eq] at hz'
       rcases hz' with ⟨x, hx, rfl⟩
       exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩⟩
  let h₂S : S ≃ₜ B := Continuous.homeoOfEquivCompactToT2 (f := e₂S_eq)
    ((he₂_cont.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _)
  let φ : S ≃ₜ S := h₁S.trans h₂S.symm
  have hφ_eq : ∀ u : S, e₂ (j (φ u)) = e₁ (j u) := by
    intro u
    exact congr_arg (Subtype.val : B → X) (h₂S.apply_symm_apply (h₁S u))
  let Φ : D ≃ₜ D := radialHomeomorph n φ
  -- Replace `e₂` by `e₂' := e₂ ∘ Φ`, which agrees with `e₁` on `S`!
  let e₂' : D → X := e₂ ∘ Φ
  have he₂'_cont : Continuous e₂' := he₂_cont.comp Φ.continuous
  have he₂'_inj : Function.Injective e₂' := he₂_inj.comp Φ.injective
  have h_range_e₂' : range e₂' = range e₂ := by
    ext z
    simp only [e₂', mem_range, Function.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨Φ x, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨Φ.symm y, by simp⟩
  have h_agree_S : ∀ u : S, e₂' (j u) = e₁ (j u) := by
    intro u
    have h_phi : Φ (j u) = j (φ u) := by
      apply Subtype.ext
      exact radialHomeomorph_apply_mem_sphere φ u
    change e₂ (Φ (j u)) = e₁ (j u)
    rw [h_phi, hφ_eq u]
  -- Homeomorphisms from `D` onto `range e₁` and `range e₂'`.
  let f₁_eq : D ≃ range e₁ := Equiv.ofBijective
    (fun x : D => (⟨e₁ x, mem_range_self x⟩ : range e₁))
    ⟨fun x y h => he₁_inj (Subtype.ext_iff.mp h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
  let f₁ : D ≃ₜ range e₁ := Continuous.homeoOfEquivCompactToT2 (f := f₁_eq)
    (he₁_cont.subtype_mk mem_range_self)
  let f₂_eq : D ≃ range e₂' := Equiv.ofBijective
    (fun x : D => (⟨e₂' x, mem_range_self x⟩ : range e₂'))
    ⟨fun x y h => he₂'_inj (Subtype.ext_iff.mp h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
  let f₂ : D ≃ₜ range e₂' := Continuous.homeoOfEquivCompactToT2 (f := f₂_eq)
    (he₂'_cont.subtype_mk mem_range_self)
  -- Glue `northHemisphere n ∘ f₁.symm` and `southHemisphere n ∘ f₂.symm`.
  classical
  let F : X → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun z =>
    if hz : z ∈ range e₁ then northHemisphere n (f₁.symm ⟨z, hz⟩)
    else southHemisphere n (f₂.symm ⟨z, by
      have h_univ : z ∈ range e₁ ∪ range e₂' := by
        rw [h_range_e₂', h_cover]; exact mem_univ z
      exact h_univ.resolve_left hz⟩)
  have hF_e₁ : ∀ x : D, F (e₁ x) = northHemisphere n x := by
    intro x
    have hx : e₁ x ∈ range e₁ := mem_range_self x
    dsimp only [F]
    split_ifs
    congr 1
    exact f₁.symm_apply_apply x
  have hF_e₂' : ∀ y : D, F (e₂' y) = southHemisphere n y := by
    intro y
    by_cases hy : e₂' y ∈ range e₁
    · have hy_inter : e₂' y ∈ range e₁ ∩ range e₂ := ⟨hy, h_range_e₂' ▸ mem_range_self y⟩
      rcases h_inter hy_inter with ⟨x, hxS, hx_eq⟩
      have h_eq : e₂' y = e₂' (j ⟨x.1, hxS⟩) := by
        rw [h_agree_S ⟨x.1, hxS⟩]
        exact hx_eq.symm
      have hy_eq : y = j ⟨x.1, hxS⟩ := he₂'_inj h_eq
      rw [h_eq, h_agree_S ⟨x.1, hxS⟩, hF_e₁]
      apply Subtype.ext
      ext i
      rw [hy_eq]
      refine Fin.lastCases ?_ ?_ i
      · have hx_norm : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp hxS
        simp [northHemisphere, southHemisphere, j, hx_norm]
      · intro k
        simp [northHemisphere, southHemisphere, j]
    · dsimp only [F]
      split_ifs
      congr 1
      exact f₂.symm_apply_apply y
  have hF_cont : Continuous F := by
    have h_c1 : IsClosed (range e₁) := (isCompact_range he₁_cont).isClosed
    have h_c2 : IsClosed (range e₂') := (isCompact_range he₂'_cont).isClosed
    have h_on1 : ContinuousOn F (range e₁) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h_eq : (range e₁).domRestrict F = northHemisphere n ∘ f₁.symm := by
        funext ⟨z, hz⟩
        rcases hz with ⟨x, rfl⟩
        change F (e₁ x) = northHemisphere n (f₁.symm ⟨e₁ x, mem_range_self x⟩)
        rw [hF_e₁ x]
        congr 1
        exact (f₁.symm_apply_apply x).symm
      rw [h_eq]
      exact (continuous_northHemisphere n).comp f₁.symm.continuous
    have h_on2 : ContinuousOn F (range e₂') := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h_eq : (range e₂').domRestrict F = southHemisphere n ∘ f₂.symm := by
        funext ⟨z, hz⟩
        rcases hz with ⟨y, rfl⟩
        change F (e₂' y) = southHemisphere n (f₂.symm ⟨e₂' y, mem_range_self y⟩)
        rw [hF_e₂' y]
        congr 1
        exact (f₂.symm_apply_apply y).symm
      rw [h_eq]
      exact (continuous_southHemisphere n).comp f₂.symm.continuous
    have h_union := h_on1.union_of_isClosed h_on2 h_c1 h_c2
    rw [h_range_e₂', h_cover, continuousOn_univ] at h_union
    exact h_union
  have hF_bij : Function.Bijective F := by
    constructor
    · intro z₁ z₂ h_eq
      have hz₁ : z₁ ∈ range e₁ ∪ range e₂' := by rw [h_range_e₂', h_cover]; exact mem_univ z₁
      have hz₂ : z₂ ∈ range e₁ ∪ range e₂' := by rw [h_range_e₂', h_cover]; exact mem_univ z₂
      rcases hz₁ with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩ <;> rcases hz₂ with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
      · rw [hF_e₁, hF_e₁] at h_eq
        have hx_eq : x₁ = x₂ := by
          apply Subtype.ext
          ext i
          have := congr_arg (fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i)) h_eq
          simpa [northHemisphere] using this
        rw [hx_eq]
      · rw [hF_e₁, hF_e₂'] at h_eq
        have h_last := congr_arg (fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) h_eq
        simp only [northHemisphere, southHemisphere, WithLp.ofLp_toLp, Fin.snoc_last] at h_last
        have h_sqrt0 : Real.sqrt (1 - ‖(x₁ : E)‖ ^ 2) = 0 := by
          have := Real.sqrt_nonneg (1 - ‖(x₁ : E)‖ ^ 2)
          have := Real.sqrt_nonneg (1 - ‖(y₂ : E)‖ ^ 2)
          linarith
        have hx₁_nonneg : 0 ≤ 1 - ‖(x₁ : E)‖ ^ 2 := by
          have := mem_closedBall_zero_iff.mp x₁.2
          nlinarith [norm_nonneg (x₁ : E)]
        have hx₁_norm : ‖(x₁ : E)‖ = 1 := by
          have h_sq := (Real.sqrt_eq_zero hx₁_nonneg).mp h_sqrt0
          nlinarith [norm_nonneg (x₁ : E)]
        have h_xy : x₁ = y₂ := by
          apply Subtype.ext
          ext i
          have := congr_arg (fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i)) h_eq
          simpa [northHemisphere, southHemisphere] using this
        rw [← h_xy]
        have hx₁_S : (x₁ : E) ∈ S := mem_sphere_zero_iff_norm.mpr hx₁_norm
        exact (h_agree_S ⟨x₁.1, hx₁_S⟩).symm
      · rw [hF_e₂', hF_e₁] at h_eq
        have h_last := congr_arg (fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) h_eq
        simp only [northHemisphere, southHemisphere, WithLp.ofLp_toLp, Fin.snoc_last] at h_last
        have h_sqrt0 : Real.sqrt (1 - ‖(x₂ : E)‖ ^ 2) = 0 := by
          have := Real.sqrt_nonneg (1 - ‖(y₁ : E)‖ ^ 2)
          have := Real.sqrt_nonneg (1 - ‖(x₂ : E)‖ ^ 2)
          linarith
        have hx₂_nonneg : 0 ≤ 1 - ‖(x₂ : E)‖ ^ 2 := by
          have := mem_closedBall_zero_iff.mp x₂.2
          nlinarith [norm_nonneg (x₂ : E)]
        have hx₂_norm : ‖(x₂ : E)‖ = 1 := by
          have h_sq := (Real.sqrt_eq_zero hx₂_nonneg).mp h_sqrt0
          nlinarith [norm_nonneg (x₂ : E)]
        have h_xy : y₁ = x₂ := by
          apply Subtype.ext
          ext i
          have := congr_arg (fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i)) h_eq
          simpa [northHemisphere, southHemisphere] using this
        rw [h_xy]
        have hx₂_S : (x₂ : E) ∈ S := mem_sphere_zero_iff_norm.mpr hx₂_norm
        exact h_agree_S ⟨x₂.1, hx₂_S⟩
      · rw [hF_e₂', hF_e₂'] at h_eq
        have hy_eq : y₁ = y₂ := by
          apply Subtype.ext
          ext i
          have := congr_arg (fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i)) h_eq
          simpa [southHemisphere] using this
        rw [hy_eq]
    · intro p
      let y : E := WithLp.toLp 2 (fun i : Fin n => (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i))
      let t : ℝ := (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)
      have hp_sq : ‖y‖ ^ 2 + t ^ 2 = 1 := by
        have h1 : ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 := by
          rw [mem_sphere_zero_iff_norm.mp p.2, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at h1
        rw [EuclideanSpace.norm_sq_eq]
        simpa [y, t, Real.norm_eq_abs, sq_abs] using h1
      have hy_mem : y ∈ D := by
        rw [mem_closedBall_zero_iff]
        nlinarith [sq_nonneg t, norm_nonneg y]
      have ht_sq : t ^ 2 = 1 - ‖y‖ ^ 2 := by linarith
      rcases le_total 0 t with ht0 | ht0
      · refine ⟨e₁ ⟨y, hy_mem⟩, ?_⟩
        rw [hF_e₁]
        apply Subtype.ext
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [northHemisphere, WithLp.ofLp_toLp, Fin.snoc_last]
          rw [← ht_sq, Real.sqrt_sq ht0]
        · intro j
          simp [northHemisphere, y]
      · refine ⟨e₂' ⟨y, hy_mem⟩, ?_⟩
        rw [hF_e₂']
        apply Subtype.ext
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [southHemisphere, WithLp.ofLp_toLp, Fin.snoc_last]
          rw [← ht_sq, Real.sqrt_sq_eq_abs, abs_of_nonpos ht0, neg_neg]
        · intro j
          simp [southHemisphere, y]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF_bij) hF_cont⟩

end TwoHemisphereGluing

section ReebSphereTheorem

open scoped Manifold

/-- On a nonempty compact manifold `M`, any differentiable real-valued function `f : M → ℝ`
attains its global minimum and global maximum at critical points where `mfderiv` vanishes. -/
theorem exists_min_max_critical_of_compact {n : ℕ} {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {f : M → ℝ}
    (hf : MDifferentiable (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) f) :
    ∃ p_min p_max : M,
      (∀ x : M, f p_min ≤ f x) ∧
      (∀ x : M, f x ≤ f p_max) ∧
      mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) f p_min = 0 ∧
      mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) f p_max = 0 := by
  obtain ⟨p_min, _, hp_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuous.continuousOn
  obtain ⟨p_max, _, hp_max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.continuousOn
  have h_min_all : ∀ x : M, f p_min ≤ f x := fun x => hp_min (mem_univ x)
  have h_max_all : ∀ x : M, f x ≤ f p_max := fun x => hp_max (mem_univ x)
  have h_crit_min : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) f p_min = 0 := by
    have h_loc : IsLocalMin
        (writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) p_min f)
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_min p_min) := by
      refine Filter.Eventually.of_forall fun y => ?_
      change f ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_min).symm
          (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_min p_min)) ≤
        f ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_min).symm y)
      rw [extChartAt_to_inv]
      exact h_min_all _
    have h_fd : HasFDerivAt
        (writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) p_min f)
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ) (f p_min)).toContinuousLinearMap ∘SL
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) f p_min ∘SL
            (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_min).symm.toContinuousLinearMap)
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_min p_min) :=
      (hf p_min).hasMFDerivAt.2.hasFDerivAt (by simp [modelWithCornersSelf_coe])
    have h_zero : (tangentSpaceCastModel 𝓘(ℝ, ℝ) (f p_min)).toContinuousLinearMap ∘SL
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) f p_min ∘SL
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_min).symm.toContinuousLinearMap = 0 :=
      h_fd.fderiv.symm.trans (IsLocalMin.fderiv_eq_zero h_loc)
    ext v
    have hv := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) (f p_min)).symm
        (L (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_min v))) h_zero
    simpa using hv
  have h_crit_max : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) f p_max = 0 := by
    have h_loc : IsLocalMax
        (writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) p_max f)
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_max p_max) := by
      refine Filter.Eventually.of_forall fun y => ?_
      change f ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_max).symm y) ≤
        f ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_max).symm
          (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_max p_max))
      rw [extChartAt_to_inv]
      exact h_max_all _
    have h_fd : HasFDerivAt
        (writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) p_max f)
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ) (f p_max)).toContinuousLinearMap ∘SL
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) f p_max ∘SL
            (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_max).symm.toContinuousLinearMap)
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_max p_max) :=
      (hf p_max).hasMFDerivAt.2.hasFDerivAt (by simp [modelWithCornersSelf_coe])
    have h_zero : (tangentSpaceCastModel 𝓘(ℝ, ℝ) (f p_max)).toContinuousLinearMap ∘SL
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) f p_max ∘SL
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_max).symm.toContinuousLinearMap = 0 :=
      h_fd.fderiv.symm.trans (IsLocalMax.fderiv_eq_zero h_loc)
    ext v
    have hv := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) (f p_max)).symm
        (L (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p_max v))) h_zero
    simpa using hv
  exact ⟨p_min, p_max, h_min_all, h_max_all, h_crit_min, h_crit_max⟩

/-- **Reeb sphere theorem (Morse level-ball form)**: if `M` is a compact Hausdorff space,
`f : M → ℝ` is a continuous function, and at a level `c : ℝ` the sublevel set `{x | f x ≤ c}`
and superlevel set `{x | c ≤ f x}` are homeomorphic to the closed `n`-ball `D^n` via maps
sending the level set `{x | f x = c}` onto the boundary `S^{n-1}`, then `M` is homeomorphic
to `S^n`. -/
theorem reeb_sphere_of_level_balls {n : ℕ} {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M]
    (f : M → ℝ) (c : ℝ)
    (e₁ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ {x : M | f x ≤ c})
    (e₂ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ {x : M | c ≤ f x})
    (he₁_bd : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      f (e₁ x : M) = c ↔ (x : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1)
    (he₂_bd : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      f (e₂ x : M) = c ↔ (x : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  let D := closedBall (0 : E) 1
  let S := sphere (0 : E) 1
  let ι₁ : D → M := fun x => (e₁ x : M)
  let ι₂ : D → M := fun x => (e₂ x : M)
  have hι₁_cont : Continuous ι₁ := continuous_subtypeVal.comp e₁.continuous
  have hι₂_cont : Continuous ι₂ := continuous_subtypeVal.comp e₂.continuous
  have hι₁_inj : Function.Injective ι₁ := fun x y h => e₁.injective (Subtype.ext h)
  have hι₂_inj : Function.Injective ι₂ := fun x y h => e₂.injective (Subtype.ext h)
  have h_cover : range ι₁ ∪ range ι₂ = univ := by
    ext z
    simp only [mem_union, mem_range, mem_univ, iff_true]
    rcases le_total (f z) c with hzc | hcz
    · left
      exact ⟨e₁.symm ⟨z, hzc⟩, congr_arg Subtype.val (e₁.apply_symm_apply ⟨z, hzc⟩)⟩
    · right
      exact ⟨e₂.symm ⟨z, hcz⟩, congr_arg Subtype.val (e₂.apply_symm_apply ⟨z, hcz⟩)⟩
  have h_bd_eq : ι₁ '' {x : D | (x : E) ∈ S} = ι₂ '' {x : D | (x : E) ∈ S} := by
    ext z
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hfz : f (ι₁ x) = c := (he₁_bd x).mpr hx
      refine ⟨e₂.symm ⟨ι₁ x, hfz.ge⟩, ?_, congr_arg Subtype.val (e₂.apply_symm_apply ⟨ι₁ x, hfz.ge⟩)⟩
      rw [← he₂_bd]
      simpa [congr_arg Subtype.val (e₂.apply_symm_apply ⟨ι₁ x, hfz.ge⟩)] using hfz
    · rintro ⟨y, hy, rfl⟩
      have hfz : f (ι₂ y) = c := (he₂_bd y).mpr hy
      refine ⟨e₁.symm ⟨ι₂ y, hfz.le⟩, ?_, congr_arg Subtype.val (e₁.apply_symm_apply ⟨ι₂ y, hfz.le⟩)⟩
      rw [← he₁_bd]
      simpa [congr_arg Subtype.val (e₁.apply_symm_apply ⟨ι₂ y, hfz.le⟩)] using hfz
  have h_inter : range ι₁ ∩ range ι₂ ⊆ ι₁ '' {x : D | (x : E) ∈ S} := by
    rintro z ⟨⟨x, rfl⟩, ⟨y, hy_eq⟩⟩
    have h1 : f (ι₁ x) ≤ c := (e₁ x).2
    have h2 : c ≤ f (ι₁ x) := by rw [← hy_eq]; exact (e₂ y).2
    have hfz : f (ι₁ x) = c := le_antisymm h1 h2
    exact ⟨x, (he₁_bd x).mp hfz, rfl⟩
  exact homeomorph_sphere_of_two_balls ι₁ ι₂ hι₁_cont hι₁_inj hι₂_cont hι₂_inj
    h_cover h_bd_eq h_inter

end ReebSphereTheorem

end ReebSphere
