/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Frobenius Theorem (Differential Topology)

This file formalizes the differential-topological Frobenius theorem on a Banach space `E`:
1. **Integrability implies involutivity** (`lieBracket_comp_of_related`, `involutive_of_integrable`):
   if two `C¹` vector fields `X, Y` are tangent to a `C²` submanifold `ι : F → E` (i.e., `ι`-related
   to vector fields `X̄, Ȳ` on `F`), then `[X, Y](ι u) = Dι(u)([X̄, Ȳ](u))` lies in the tangent
   space `range (Dι(u))`.
2. **Variational differentiability of local ODE flows** (`localFlow_hasFDerivAt`):
   for a `C²` vector field `X`, its local flow `Φ_X^s(x)` is spatially Fréchet differentiable
   and its derivative `D(Φ_X^s)(x)` solves the variational ODE `d/ds A(s) = DX(Φ_X^s(x)) ∘ A(s)`.
3. **Commutativity of local flows** (`commute_flows_of_lieBracket_eq_zero`):
   if `[X, Y] = 0` near `x₀`, then `(Φ_X^s)_* Y = Y` and `Φ_X^s ∘ Φ_Y^t = Φ_Y^t ∘ Φ_X^s`.
4. **Existence of integral submanifolds & straightening chart** (`frobenius_integral_surface`,
   `frobenius_straightening_chart`):
   `[X, Y] = 0` yields a `C¹` integral surface `ι(s, t) = Φ_X^s(Φ_Y^t(x₀))` with
   `∂_s ι = X ∘ ι` and `∂_t ι = Y ∘ ι`, and when `X x₀, Y x₀` are linearly independent in a
   finite-dimensional space, a local straightening diffeomorphism.
-/

public section

namespace FrobeniusDiffTop

open Filter Topology Set Metric

section Converse

/-- If `X, Y : E → E` are `ι`-related to `X̄, Ȳ : F → F` along a `C²` map `ι : F → E` near `u₀`,
then the Lie bracket `[X, Y](ι u₀)` equals `Dι(u₀)([X̄, Ȳ](u₀))`. -/
theorem lieBracket_comp_of_related
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : F → E} {U V : F → F} {X Y : E → E} {u₀ : F}
    (hι : ContDiffAt ℝ 2 ι u₀)
    (hU : DifferentiableAt ℝ U u₀) (hV : DifferentiableAt ℝ V u₀)
    (hX : DifferentiableAt ℝ X (ι u₀)) (hY : DifferentiableAt ℝ Y (ι u₀))
    (h_rel_X : ∀ᶠ u in 𝓝 u₀, X (ι u) = fderiv ℝ ι u (U u))
    (h_rel_Y : ∀ᶠ u in 𝓝 u₀, Y (ι u) = fderiv ℝ ι u (V u)) :
    VectorField.lieBracket ℝ X Y (ι u₀) =
      fderiv ℝ ι u₀ (VectorField.lieBracket ℝ U V u₀) := by
  have hι_diff : DifferentiableAt ℝ ι u₀ := hι.differentiableAt (by norm_num)
  have hι_fderiv : DifferentiableAt ℝ (fderiv ℝ ι) u₀ :=
    (hι.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- Differentiate `u ↦ X (ι u) = fderiv ℝ ι u (U u)` at `u₀` in direction `V u₀`.
  have h_dX_lhs : HasFDerivAt (fun u => X (ι u))
      ((fderiv ℝ X (ι u₀)).comp (fderiv ℝ ι u₀)) u₀ :=
    hX.hasFDerivAt.comp u₀ hι_diff.hasFDerivAt
  have h_dX_rhs : HasFDerivAt (fun u => fderiv ℝ ι u (U u))
      ((fderiv ℝ (fderiv ℝ ι) u₀).flip (U u₀) +
        (fderiv ℝ ι u₀).comp (fderiv ℝ U u₀)) u₀ :=
    (hι_fderiv.hasFDerivAt.clm_apply hU.hasFDerivAt).congr_fderiv (by
      ext v; simp [add_comm])
  have h_dX_eq : (fderiv ℝ X (ι u₀)).comp (fderiv ℝ ι u₀) =
      (fderiv ℝ (fderiv ℝ ι) u₀).flip (U u₀) +
        (fderiv ℝ ι u₀).comp (fderiv ℝ U u₀) :=
    (h_dX_lhs.congr_of_eventuallyEq (EventuallyEq.symm h_rel_X)).unique h_dX_rhs
  -- Differentiate `u ↦ Y (ι u) = fderiv ℝ ι u (V u)` at `u₀` in direction `U u₀`.
  have h_dY_lhs : HasFDerivAt (fun u => Y (ι u))
      ((fderiv ℝ Y (ι u₀)).comp (fderiv ℝ ι u₀)) u₀ :=
    hY.hasFDerivAt.comp u₀ hι_diff.hasFDerivAt
  have h_dY_rhs : HasFDerivAt (fun u => fderiv ℝ ι u (V u))
      ((fderiv ℝ (fderiv ℝ ι) u₀).flip (V u₀) +
        (fderiv ℝ ι u₀).comp (fderiv ℝ V u₀)) u₀ :=
    (hι_fderiv.hasFDerivAt.clm_apply hV.hasFDerivAt).congr_fderiv (by
      ext v; simp [add_comm])
  have h_dY_eq : (fderiv ℝ Y (ι u₀)).comp (fderiv ℝ ι u₀) =
      (fderiv ℝ (fderiv ℝ ι) u₀).flip (V u₀) +
        (fderiv ℝ ι u₀).comp (fderiv ℝ V u₀) :=
    (h_dY_lhs.congr_of_eventuallyEq (EventuallyEq.symm h_rel_Y)).unique h_dY_rhs
  -- Evaluate at `U u₀` and `V u₀` respectively and use symmetry of second derivative.
  have h_symm : fderiv ℝ (fderiv ℝ ι) u₀ (U u₀) (V u₀) =
      fderiv ℝ (fderiv ℝ ι) u₀ (V u₀) (U u₀) :=
    (hι.isSymmSndFDerivAt (by norm_num)).eq (U u₀) (V u₀)
  have hX₀ : X (ι u₀) = fderiv ℝ ι u₀ (U u₀) := h_rel_X.self_of_nhds
  have hY₀ : Y (ι u₀) = fderiv ℝ ι u₀ (V u₀) := h_rel_Y.self_of_nhds
  have h1 := ContinuousLinearMap.ext_iff.mp h_dY_eq (U u₀)
  have h2 := ContinuousLinearMap.ext_iff.mp h_dX_eq (V u₀)
  simp at h1 h2
  simp only [VectorField.lieBracket, hX₀, hY₀, h1, h2, map_sub, h_symm]
  abel

/-- **Integrability implies involutivity**: if `X, Y` are tangent to a `C²` integral submanifold
`ι : F → E` near `u₀`, then `[X, Y](ι u₀)` lies in the tangent space `range (fderiv ℝ ι u₀)`. -/
theorem involutive_of_integrable
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : F → E} {U V : F → F} {X Y : E → E} {u₀ : F}
    (hι : ContDiffAt ℝ 2 ι u₀)
    (hU : DifferentiableAt ℝ U u₀) (hV : DifferentiableAt ℝ V u₀)
    (hX : DifferentiableAt ℝ X (ι u₀)) (hY : DifferentiableAt ℝ Y (ι u₀))
    (h_rel_X : ∀ᶠ u in 𝓝 u₀, X (ι u) = fderiv ℝ ι u (U u))
    (h_rel_Y : ∀ᶠ u in 𝓝 u₀, Y (ι u) = fderiv ℝ ι u (V u)) :
    VectorField.lieBracket ℝ X Y (ι u₀) ∈ LinearMap.range (fderiv ℝ ι u₀ : F →ₗ[ℝ] E) :=
  ⟨VectorField.lieBracket ℝ U V u₀, (lieBracket_comp_of_related hι hU hV hX hY h_rel_X h_rel_Y).symm⟩

end Converse

section LocalFlow

open scoped NNReal

/-- Auxiliary lemma: if `fderiv ℝ X` is `L₂`-Lipschitz on a convex set `s`, then the first-order
Taylor remainder of `X` on `s` is bounded by `L₂ * ‖z₁ - z₂‖ ^ 2`. -/
private lemma norm_sub_fderiv_le_of_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : E → E} {s : Set E} {L₂ : ℝ≥0}
    (hs : Convex ℝ s)
    (hX : ∀ z ∈ s, HasFDerivAt X (fderiv ℝ X z) z)
    (hlip : LipschitzOnWith L₂ (fderiv ℝ X) s)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ s) (hz₂ : z₂ ∈ s) :
    ‖X z₁ - X z₂ - fderiv ℝ X z₂ (z₁ - z₂)‖ ≤ (L₂ : ℝ) * ‖z₁ - z₂‖ ^ 2 := by
  let g : E → E := fun z => X z - fderiv ℝ X z₂ z
  have hg : ∀ z ∈ segment ℝ z₂ z₁, HasFDerivWithinAt g (fderiv ℝ X z - fderiv ℝ X z₂)
      (segment ℝ z₂ z₁) z := fun z hz =>
    ((hX z (hs.segment_subset hz₂ hz₁ hz)).sub
      (fderiv ℝ X z₂).hasFDerivAt).hasFDerivWithinAt
  have h_bound : ∀ z ∈ segment ℝ z₂ z₁, ‖fderiv ℝ X z - fderiv ℝ X z₂‖ ≤ (L₂ : ℝ) * ‖z₁ - z₂‖ := by
    intro z hz
    have hz_s : z ∈ s := hs.segment_subset hz₂ hz₁ hz
    have h_dist : ‖fderiv ℝ X z - fderiv ℝ X z₂‖ ≤ (L₂ : ℝ) * ‖z - z₂‖ :=
      hlip.norm_sub_le hz_s hz₂
    have h_seg : ‖z - z₂‖ ≤ ‖z₁ - z₂‖ := by
      rcases (segment_eq_image ℝ z₂ z₁ ▸ hz) with ⟨t, ht, rfl⟩
      have h_eq : (1 - t) • z₂ + t • z₁ - z₂ = t • (z₁ - z₂) := by module
      rw [h_eq, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact le_trans h_dist (mul_le_mul_of_nonneg_left h_seg L₂.2)
  have h_mvt := (convex_segment z₂ z₁).norm_image_sub_le_of_norm_hasFDerivWithin_le hg h_bound
    (left_mem_segment ℝ z₂ z₁) (right_mem_segment ℝ z₂ z₁)
  have h_eq : g z₁ - g z₂ = X z₁ - X z₂ - fderiv ℝ X z₂ (z₁ - z₂) := by
    dsimp only [g]
    rw [map_sub]
    abel
  rw [← h_eq]
  calc
    ‖g z₁ - g z₂‖ ≤ ((L₂ : ℝ) * ‖z₁ - z₂‖) * ‖z₁ - z₂‖ := h_mvt
    _ = (L₂ : ℝ) * ‖z₁ - z₂‖ ^ 2 := by ring

/-- Existence and spatial `C¹` differentiability of the local ODE flow of a `C²` vector field
`X : E → E` on a Banach space `E` around `x₀`. -/
private lemma exists_localFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : E → E} {x₀ : E} (hX : ContDiffAt ℝ 2 X x₀) :
    ∃ (ε r a : ℝ) (K : ℝ≥0) (Φ : ℝ → E → E) (A : ℝ → E → (E →L[ℝ] E)),
      0 < ε ∧ 0 < r ∧ r < a ∧
      (∀ x ∈ closedBall x₀ r, Φ 0 x = x) ∧
      (∀ x ∈ closedBall x₀ r, ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) ∧
      (∀ x ∈ closedBall x₀ r, ContinuousOn (fun t => Φ t x) (Icc (-ε) ε)) ∧
      (∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc (-ε) ε, Φ t x ∈ closedBall x₀ a) ∧
      (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (-ε) ε, HasFDerivAt (Φ t) (A t x) x) ∧
      (∀ x ∈ closedBall x₀ r, A 0 x = ContinuousLinearMap.id ℝ E) ∧
      (∀ x ∈ closedBall x₀ r, ContinuousOn (fun t => A t x) (Icc (-ε) ε)) ∧
      (∀ x ∈ closedBall x₀ r, ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun s => A s x) ((fderiv ℝ X (Φ t x)).comp (A t x)) t) ∧
      (∀ z ∈ closedBall x₀ a, ‖fderiv ℝ X z‖ ≤ (K : ℝ)) ∧
      (∀ t ∈ Icc (-ε) ε, ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
        dist (Φ t x) (Φ t y) ≤ dist x y * Real.exp (K * |t|)) := by
  have hX1 : ContDiffAt ℝ 1 X x₀ := hX.of_le (by norm_num)
  have hDX1 : ContDiffAt ℝ 1 (fderiv ℝ X) x₀ := hX.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K₁, s₁, hs₁, hlip₁⟩ := hX1.exists_lipschitzOnWith
  obtain ⟨L₂, s₂, hs₂, hlip₂⟩ := hDX1.exists_lipschitzOnWith
  have h_diff_nhds : ∀ᶠ z in 𝓝 x₀, DifferentiableAt ℝ X z :=
    (hX1.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
  obtain ⟨a, ha_pos, ha_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hs₁ (Filter.inter_mem hs₂ h_diff_nhds))
  let a' : ℝ≥0 := ⟨a / 2, (half_pos ha_pos).le⟩
  have ha'_pos : 0 < (a' : ℝ) := half_pos ha_pos
  have ha'_sub : closedBall x₀ a' ⊆ ball x₀ a :=
    closedBall_subset_ball (half_lt_self ha_pos)
  -- Bound `‖fderiv ℝ X z‖` and `‖X z‖` on `closedBall x₀ a'`.
  let K_M : ℝ≥0 := L₂ * a' + ⟨‖fderiv ℝ X x₀‖, norm_nonneg _⟩ + 1
  have hKM_pos : 0 < (K_M : ℝ) := by dsimp only [K_M]; positivity
  have hKM_bound : ∀ z ∈ closedBall x₀ a', ‖fderiv ℝ X z‖ ≤ (K_M : ℝ) := by
    intro z hz
    have h_diff : ‖fderiv ℝ X z - fderiv ℝ X x₀‖ ≤ (L₂ : ℝ) * (a' : ℝ) := by
      have h1 : ‖fderiv ℝ X z - fderiv ℝ X x₀‖ ≤ (L₂ : ℝ) * ‖z - x₀‖ :=
        hlip₂.norm_sub_le (ha_sub (ha'_sub hz)).2.1 (mem_of_mem_nhds hs₂)
      have h2 : ‖z - x₀‖ ≤ (a' : ℝ) := mem_closedBall_iff_norm.mp hz
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 L₂.2)
    calc
      ‖fderiv ℝ X z‖ ≤ ‖fderiv ℝ X z - fderiv ℝ X x₀‖ + ‖fderiv ℝ X x₀‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ (L₂ : ℝ) * (a' : ℝ) + ‖fderiv ℝ X x₀‖ + 1 := by linarith
      _ = (K_M : ℝ) := rfl
  let L₁ : ℝ≥0 := K₁ * a' + ⟨‖X x₀‖, norm_nonneg _⟩ + 1
  have hL₁_pos : 0 < (L₁ : ℝ) := by dsimp only [L₁]; positivity
  have hL₁_bound : ∀ z ∈ closedBall x₀ a', ‖X z‖ ≤ (L₁ : ℝ) := by
    intro z hz
    have h_diff : ‖X z - X x₀‖ ≤ (K₁ : ℝ) * (a' : ℝ) := by
      have h1 : ‖X z - X x₀‖ ≤ (K₁ : ℝ) * ‖z - x₀‖ :=
        hlip₁.norm_sub_le (ha_sub (ha'_sub hz)).1 (mem_of_mem_nhds hs₁)
      have h2 : ‖z - x₀‖ ≤ (a' : ℝ) := mem_closedBall_iff_norm.mp hz
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 K₁.2)
    calc
      ‖X z‖ ≤ ‖X z - X x₀‖ + ‖X x₀‖ := norm_le_norm_sub_add _ _
      _ ≤ (K₁ : ℝ) * (a' : ℝ) + ‖X x₀‖ + 1 := by linarith
      _ = (L₁ : ℝ) := rfl
  let K : ℝ≥0 := max K₁ K_M
  have hK_lip : LipschitzOnWith K X (closedBall x₀ a') :=
    (hlip₁.mono (ha'_sub.trans fun z hz => (ha_sub hz).1)).weaken (le_max_left _ _)
  have hK_deriv : ∀ z ∈ closedBall x₀ a', ‖fderiv ℝ X z‖ ≤ (K : ℝ) := fun z hz =>
    le_trans (hKM_bound z hz) (by exact_mod_cast le_max_right K₁ K_M)
  let r : ℝ≥0 := ⟨(a' : ℝ) / 2, (half_pos ha'_pos).le⟩
  have hr_pos : 0 < (r : ℝ) := half_pos ha'_pos
  let ε : ℝ := min ((a' : ℝ) / (2 * (L₁ : ℝ))) (1 / (3 * ((K : ℝ) + 1)))
  have hε_pos : 0 < ε := lt_min (div_pos ha'_pos (mul_pos two_pos hL₁_pos))
    (one_div_pos.mpr (mul_pos (by norm_num) (by positivity)))
  have h_pl_X : IsPicardLindelof (fun _ => X) (tmin := -ε) (tmax := ε)
      ⟨0, ⟨by linarith, by linarith⟩⟩ x₀ a' r L₁ K := by
    refine IsPicardLindelof.of_time_independent hL₁_bound hK_lip ?_
    have h_max : max (ε - 0) (0 - (-ε)) = ε := by simp
    rw [h_max]
    have h1 : (L₁ : ℝ) * ε ≤ (a' : ℝ) / 2 := by
      calc
        (L₁ : ℝ) * ε ≤ (L₁ : ℝ) * ((a' : ℝ) / (2 * (L₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hL₁_pos.le
        _ = (a' : ℝ) / 2 := by field_simp [hL₁_pos.ne']
    have h2 : (a' : ℝ) - (r : ℝ) = (a' : ℝ) / 2 := by
      change (a' : ℝ) - (a' : ℝ) / 2 = (a' : ℝ) / 2; ring
    linarith [h1, h2]
  -- Construct `Φ` via `FunSpace.exists_isFixedPt_next`.
  have h_sol_X : ∀ x ∈ closedBall x₀ r, ∃ α : ℝ → E,
      α 0 = x ∧ ContinuousOn α (Icc (-ε) ε) ∧
      (∀ t ∈ Icc (-ε) ε, α t ∈ closedBall x₀ a') ∧
      (∀ t ∈ Icc (-ε) ε, HasDerivWithinAt α (X (α t)) (Icc (-ε) ε) t) := by
    intro x hx
    obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next h_pl_X hx
    let α' : ℝ → E := α.compProj
    have hα'_mem : ∀ t ∈ Icc (-ε) ε, α' t ∈ closedBall x₀ a' := by
      intro t ht
      dsimp only [α', ODE.FunSpace.compProj]
      rw [projIcc_of_mem _ ht]
      exact α.mem_closedBall h_pl_X.mul_max_le
    have hα'_cont : ContinuousOn α' (Icc (-ε) ε) :=
      (α.continuous.comp continuous_projIcc).continuousOn
    have hα'_eq : ∀ t ∈ Icc (-ε) ε, α' t = ODE.picard (fun _ => X) 0 x α' t := by
      intro t ht
      have h_next := congr_arg (fun β : ODE.FunSpace _ _ _ _ => β.compProj t) hα
      simpa [α', ODE.FunSpace.next_apply, projIcc_of_mem _ ht] using h_next.symm
    have hα'_deriv : ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt α' (X (α' t)) (Icc (-ε) ε) t := by
      intro t ht
      have h_pic := ODE.hasDerivWithinAt_picard_Icc
        (f := fun _ => X) (t₀ := (0 : ℝ)) (tmin := -ε) (tmax := ε)
        ⟨by linarith, by linarith⟩
        h_pl_X.continuousOn_uncurry
        hα'_cont hα'_mem x ht
      exact h_pic.congr (fun s hs => hα'_eq s hs) (hα'_eq t ht)
    refine ⟨α', ?_, hα'_cont, hα'_mem, hα'_deriv⟩
    have := hα'_eq 0 ⟨by linarith, by linarith⟩
    simpa using this
  -- Wait: let's define `Φ t x` using `Classical.choose` on `h_sol_X`!
  classical
  let Φ : ℝ → E → E := fun t x =>
    if hx : x ∈ closedBall x₀ r then (h_sol_X x hx).choose t else x
  have hΦ0 : ∀ x ∈ closedBall x₀ r, Φ 0 x = x := fun x hx => by
    dsimp only [Φ]; split_ifs
    exact (h_sol_X x hx).choose_spec.1
  have hΦ_cont : ∀ x ∈ closedBall x₀ r, ContinuousOn (fun t => Φ t x) (Icc (-ε) ε) :=
    fun x hx => by
      dsimp only [Φ]; split_ifs
      exact (h_sol_X x hx).choose_spec.2.1
  have hΦ_mem : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc (-ε) ε, Φ t x ∈ closedBall x₀ a' :=
    fun x hx t ht => by
      dsimp only [Φ]; split_ifs
      exact (h_sol_X x hx).choose_spec.2.2.1 t ht
  have hΦ_deriv : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Ioo (-ε) ε,
      HasDerivAt (fun s => Φ s x) (X (Φ t x)) t := by
    intro x hx t ht
    have h_w : HasDerivWithinAt (fun s => Φ s x) (X (Φ t x)) (Icc (-ε) ε) t := by
      dsimp only [Φ]; split_ifs
      exact (h_sol_X x hx).choose_spec.2.2.2 t (Ioo_subset_Icc_self ht)
    exact h_w.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  -- Construct the variational derivative `A t x : E →L[ℝ] E` via `IsPicardLindelof` on `E →L[ℝ] E`.
  let v_A : E → ℝ → (E →L[ℝ] E) → (E →L[ℝ] E) := fun x s B =>
    (fderiv ℝ X (Φ s x)).comp B
  have h_sol_A : ∀ x ∈ closedBall x₀ r, ∃ α : ℝ → (E →L[ℝ] E),
      α 0 = ContinuousLinearMap.id ℝ E ∧ ContinuousOn α (Icc (-ε) ε) ∧
      (∀ t ∈ Icc (-ε) ε, HasDerivWithinAt α ((fderiv ℝ X (Φ t x)).comp (α t)) (Icc (-ε) ε) t) := by
    intro x hx
    let a_A : ℝ≥0 := 2
    let L_A : ℝ≥0 := 3 * K
    let id_L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    have h_pl_A : IsPicardLindelof (v_A x) (tmin := -ε) (tmax := ε)
        ⟨0, ⟨by linarith, by linarith⟩⟩ id_L a_A 0 L_A K := {
      lipschitzOnWith := fun s hs => by
        refine LipschitzOnWith.of_dist_le_mul fun B₁ _ B₂ _ => ?_
        rw [dist_eq_norm, dist_eq_norm]
        dsimp only [v_A]
        rw [← ContinuousLinearMap.comp_sub]
        calc
          ‖(fderiv ℝ X (Φ s x)).comp (B₁ - B₂)‖ ≤ ‖fderiv ℝ X (Φ s x)‖ * ‖B₁ - B₂‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (K : ℝ) * ‖B₁ - B₂‖ :=
            mul_le_mul_of_nonneg_right (hK_deriv (Φ s x) (hΦ_mem x hx s hs)) (norm_nonneg _)
      continuousOn := fun B _ => by
        have h_DX_cont : ContinuousOn (fderiv ℝ X) (closedBall x₀ a') :=
          (hlip₂.continuousOn).mono (ha'_sub.trans fun z hz => (ha_sub hz).2.1)
        have h_comp_cont : ContinuousOn (fun s => fderiv ℝ X (Φ s x)) (Icc (-ε) ε) :=
          h_DX_cont.comp (hΦ_cont x hx) (fun s hs => hΦ_mem x hx s hs)
        exact h_comp_cont.clm_comp continuousOn_const
      norm_le := fun s hs B hB => by
        dsimp only [v_A]
        have hB_norm : ‖B‖ ≤ 3 := by
          have h1 : ‖B - id_L‖ ≤ 2 := mem_closedBall_iff_norm.mp hB
          have h2 : ‖id_L‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          linarith [norm_le_norm_sub_add B id_L]
        calc
          ‖(fderiv ℝ X (Φ s x)).comp B‖ ≤ ‖fderiv ℝ X (Φ s x)‖ * ‖B‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (K : ℝ) * 3 := mul_le_mul (hK_deriv (Φ s x) (hΦ_mem x hx s hs)) hB_norm
            (norm_nonneg _) K.2
          _ = (L_A : ℝ) := by simp [L_A]; ring
      mul_max_le := by
        have h_max : max (ε - 0) (0 - (-ε)) = ε := by simp
        rw [h_max]
        have h_le : (L_A : ℝ) * ε ≤ 1 := by
          have h1 : ε ≤ 1 / (3 * ((K : ℝ) + 1)) := min_le_right _ _
          calc
            (L_A : ℝ) * ε = 3 * (K : ℝ) * ε := by simp [L_A]
            _ ≤ 3 * (K : ℝ) * (1 / (3 * ((K : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ 1 := by
              rw [mul_one_div, div_le_one (by positivity)]
              linarith [K.2]
        exact_mod_cast h_le.trans (by norm_num [a_A])
    }
    obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next h_pl_A
      (mem_closedBall_self le_rfl)
    let α' : ℝ → (E →L[ℝ] E) := α.compProj
    have hα'_cont : ContinuousOn α' (Icc (-ε) ε) :=
      (α.continuous.comp continuous_projIcc).continuousOn
    have hα'_mem : ∀ t ∈ Icc (-ε) ε, α' t ∈ closedBall id_L a_A := by
      intro t ht
      dsimp only [α', ODE.FunSpace.compProj]
      rw [projIcc_of_mem _ ht]
      exact α.mem_closedBall h_pl_A.mul_max_le
    have hα'_eq : ∀ t ∈ Icc (-ε) ε, α' t = ODE.picard (v_A x) 0 id_L α' t := by
      intro t ht
      have h_next := congr_arg (fun β : ODE.FunSpace _ _ _ _ => β.compProj t) hα
      simpa [α', ODE.FunSpace.next_apply, projIcc_of_mem _ ht] using h_next.symm
    have hα'_deriv : ∀ t ∈ Icc (-ε) ε,
        HasDerivWithinAt α' ((fderiv ℝ X (Φ t x)).comp (α' t)) (Icc (-ε) ε) t := by
      intro t ht
      have h_pic := ODE.hasDerivWithinAt_picard_Icc
        (f := v_A x) (t₀ := (0 : ℝ)) (tmin := -ε) (tmax := ε)
        ⟨by linarith, by linarith⟩
        h_pl_A.continuousOn_uncurry hα'_cont hα'_mem id_L ht
      exact h_pic.congr (fun s hs => hα'_eq s hs) (hα'_eq t ht)
    refine ⟨α', ?_, hα'_cont, hα'_deriv⟩
    have := hα'_eq 0 ⟨by linarith, by linarith⟩
    simpa using this
  let A : ℝ → E → (E →L[ℝ] E) := fun t x =>
    if hx : x ∈ closedBall x₀ r then (h_sol_A x hx).choose t else ContinuousLinearMap.id ℝ E
  have hA0 : ∀ x ∈ closedBall x₀ r, A 0 x = ContinuousLinearMap.id ℝ E := fun x hx => by
    dsimp only [A]; split_ifs
    exact (h_sol_A x hx).choose_spec.1
  have hA_cont : ∀ x ∈ closedBall x₀ r, ContinuousOn (fun t => A t x) (Icc (-ε) ε) :=
    fun x hx => by
      dsimp only [A]; split_ifs
      exact (h_sol_A x hx).choose_spec.2.1
  have hA_deriv : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Ioo (-ε) ε,
      HasDerivAt (fun s => A s x) ((fderiv ℝ X (Φ t x)).comp (A t x)) t := by
    intro x hx t ht
    have h_w : HasDerivWithinAt (fun s => A s x) ((fderiv ℝ X (Φ t x)).comp (A t x))
        (Icc (-ε) ε) t := by
      dsimp only [A]; split_ifs
      exact (h_sol_A x hx).choose_spec.2.2 t (Ioo_subset_Icc_self ht)
    exact h_w.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  -- Lipschitz bound on `Φ` in `x` via `dist_le_of_trajectories_ODE_of_mem`.
  have hΦ_lip : ∀ t ∈ Icc (-ε) ε, ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
      dist (Φ t x) (Φ t y) ≤ dist x y * Real.exp (K * |t|) := by
    intro t ht x hx y hy
    rcases le_total 0 t with ht0 | ht0
    · have h_gron := dist_le_of_trajectories_ODE_of_mem
        (v := fun _ => X) (s := fun _ => closedBall x₀ a') (K := K)
        (a := 0) (b := t)
        (fun _ _ => hK_lip)
        ((hΦ_cont x hx).mono (Icc_subset_Icc (by linarith [ht.1]) ht.2))
        (fun s hs => by
          have hs_ioo : s ∈ Ioo (-ε) ε := ⟨by linarith [hε_pos, hs.1], lt_of_lt_of_le hs.2 ht.2⟩
          exact (hΦ_deriv x hx s hs_ioo).hasDerivWithinAt)
        (fun s hs => hΦ_mem x hx s ⟨by linarith [hε_pos, hs.1], le_trans hs.2.le ht.2⟩)
        ((hΦ_cont y hy).mono (Icc_subset_Icc (by linarith [ht.1]) ht.2))
        (fun s hs => by
          have hs_ioo : s ∈ Ioo (-ε) ε := ⟨by linarith [hε_pos, hs.1], lt_of_lt_of_le hs.2 ht.2⟩
          exact (hΦ_deriv y hy s hs_ioo).hasDerivWithinAt)
        (fun s hs => hΦ_mem y hy s ⟨by linarith [hε_pos, hs.1], le_trans hs.2.le ht.2⟩)
        (by rw [hΦ0 x hx, hΦ0 y hy]) t ⟨ht0, le_rfl⟩
      simpa [abs_of_nonneg ht0] using h_gron
    · -- Time-reversed Gronwall on `[0, -t]`
      have h_gron := dist_le_of_trajectories_ODE_of_mem
        (v := fun _ z => -X z) (s := fun _ => closedBall x₀ a') (K := K)
        (a := 0) (b := -t)
        (fun _ _ => hK_lip.neg)
        ((hΦ_cont x hx).comp (continuous_neg.continuousOn) (fun s hs =>
          ⟨by linarith [ht.1, hs.2], by linarith [hε_pos, hs.1]⟩))
        (fun s hs => by
          have hs_ioo : -s ∈ Ioo (-ε) ε := ⟨by linarith [ht.1, hs.2], by linarith [hε_pos, hs.1]⟩
          exact (((hΦ_deriv x hx (-s) hs_ioo).scomp s (hasDerivAt_neg s)).congr_deriv
            (by simp)).hasDerivWithinAt)
        (fun s hs => hΦ_mem x hx (-s) ⟨by linarith [ht.1, hs.2.le], by linarith [hε_pos, hs.1]⟩)
        ((hΦ_cont y hy).comp (continuous_neg.continuousOn) (fun s hs =>
          ⟨by linarith [ht.1, hs.2], by linarith [hε_pos, hs.1]⟩))
        (fun s hs => by
          have hs_ioo : -s ∈ Ioo (-ε) ε := ⟨by linarith [ht.1, hs.2], by linarith [hε_pos, hs.1]⟩
          exact (((hΦ_deriv y hy (-s) hs_ioo).scomp s (hasDerivAt_neg s)).congr_deriv
            (by simp)).hasDerivWithinAt)
        (fun s hs => hΦ_mem y hy (-s) ⟨by linarith [ht.1, hs.2.le], by linarith [hε_pos, hs.1]⟩)
        (by simp [hΦ0 x hx, hΦ0 y hy]; exact le_rfl) (-t) ⟨by linarith, le_rfl⟩
      simpa [abs_of_nonpos ht0] using h_gron
  -- Spatial Fréchet differentiability `HasFDerivAt (Φ t) (A t x) x` via Gronwall on `Δ`.
  have hΦ_fderiv : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (-ε) ε, HasFDerivAt (Φ t) (A t x) x := by
    intro x hx_ball t ht
    have hx : x ∈ closedBall x₀ r := ball_subset_closedBall hx_ball
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro η hη
    let C₀ : ℝ := Real.exp (K * ε)
    let C₁ : ℝ := Real.exp (K * ε)
    let C_err : ℝ := (L₂ : ℝ) * C₀ ^ 2 * ε * C₁ + 1
    have hC_err_pos : 0 < C_err := by positivity
    let δ : ℝ := min (r - dist x x₀) (η / C_err)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr (mem_ball.mp hx_ball)) (div_pos hη hC_err_pos)
    filter_upwards [Metric.ball_mem_nhds (0 : E) hδ_pos] with v hv
    have hv_norm : ‖v‖ < δ := by simpa [dist_zero_right] using hv
    have hxv_mem : x + v ∈ closedBall x₀ r := by
      rw [mem_closedBall, dist_eq_norm]
      calc
        ‖(x + v) - x₀‖ = ‖(x - x₀) + v‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖v‖ := norm_add_le _ _
        _ ≤ dist x x₀ + (r - dist x x₀) := add_le_add (le_of_eq (dist_eq_norm x x₀).symm)
          (le_trans hv_norm.le (min_le_left _ _))
        _ = r := by ring
    have h_taylor : ∀ z₁ ∈ closedBall x₀ a', ∀ z₂ ∈ closedBall x₀ a',
        ‖X z₁ - X z₂ - fderiv ℝ X z₂ (z₁ - z₂)‖ ≤ (L₂ : ℝ) * ‖z₁ - z₂‖ ^ 2 :=
      fun z₁ hz₁ z₂ hz₂ => norm_sub_fderiv_le_of_lipschitzOn (convex_closedBall x₀ a')
        (fun z hz => (ha_sub (ha'_sub hz)).2.2.hasFDerivAt)
        (hlip₂.mono (ha'_sub.trans fun z hz => (ha_sub hz).2.1)) hz₁ hz₂
    -- Bound `‖Φ t (x + v) - Φ t x - A t x v‖` uniformly by `C_err * ‖v‖ ^ 2`.
    let Δ : ℝ → E := fun s => Φ s (x + v) - Φ s x - A s x v
    have hΔ0 : Δ 0 = 0 := by simp [Δ, hΦ0 _ hxv_mem, hΦ0 _ hx, hA0 _ hx]
    have h_lip_v : ∀ s ∈ Icc (-ε) ε, ‖Φ s (x + v) - Φ s x‖ ≤ C₀ * ‖v‖ := by
      intro s hs
      have h1 := hΦ_lip s hs (x + v) hxv_mem x hx
      simp only [dist_eq_norm, add_sub_cancel_left] at h1
      have h_exp : Real.exp ((K : ℝ) * |s|) ≤ C₀ := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) K.2
      calc
        ‖Φ s (x + v) - Φ s x‖ ≤ ‖v‖ * Real.exp ((K : ℝ) * |s|) := h1
        _ ≤ ‖v‖ * C₀ := mul_le_mul_of_nonneg_left h_exp (norm_nonneg _)
        _ = C₀ * ‖v‖ := mul_comm _ _
    have hΔ_bound : ‖Δ t‖ ≤ ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * ε * C₁ := by
      rcases le_total 0 t with ht0 | ht0
      · have h_gron := norm_le_gronwallBound_of_norm_deriv_right_le
          (f := Δ) (f' := fun s => X (Φ s (x + v)) - X (Φ s x) - (fderiv ℝ X (Φ s x)) (A s x v))
          (δ := 0) (K := K) (ε := (L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) (a := 0) (b := t)
          (((hΦ_cont _ hxv_mem).sub (hΦ_cont _ hx)).sub
            ((ContinuousLinearMap.apply ℝ E v).continuous.comp_continuousOn (hA_cont _ hx)) |>.mono
              (Icc_subset_Icc (by linarith [ht.1]) ht.2.le))
          (fun s hs => by
            have hs_ioo : s ∈ Ioo (-ε) ε := ⟨by linarith [hε_pos, hs.1], lt_of_lt_of_le hs.2 ht.2.le⟩
            have h1 := (hΦ_deriv _ hxv_mem s hs_ioo).sub (hΦ_deriv _ hx s hs_ioo)
            have h2 := (hA_deriv _ hx s hs_ioo).clm_apply (hasDerivAt_const s v)
            exact ((h1.sub h2).congr_deriv (by simp)).hasDerivWithinAt)
          (by simp [hΔ0])
          (fun s hs => by
            have hs_icc : s ∈ Icc (-ε) ε := ⟨by linarith [hε_pos, hs.1], le_trans hs.2.le ht.2.le⟩
            have h_split : X (Φ s (x + v)) - X (Φ s x) - fderiv ℝ X (Φ s x) (A s x v) =
                fderiv ℝ X (Φ s x) (Δ s) +
                  (X (Φ s (x + v)) - X (Φ s x) - fderiv ℝ X (Φ s x) (Φ s (x + v) - Φ s x)) := by
              dsimp only [Δ]
              rw [map_sub, map_sub]
              abel
            rw [h_split]
            have h_lin_bd : ‖fderiv ℝ X (Φ s x) (Δ s)‖ ≤ (K : ℝ) * ‖Δ s‖ :=
              (fderiv ℝ X (Φ s x)).le_of_opNorm_le (hK_deriv _ (hΦ_mem _ hx s hs_icc)) (Δ s)
            have h_rem_bd : ‖X (Φ s (x + v)) - X (Φ s x) -
                  fderiv ℝ X (Φ s x) (Φ s (x + v) - Φ s x)‖ ≤ (L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2 := by
              have h_t := h_taylor _ (hΦ_mem _ hxv_mem s hs_icc) _ (hΦ_mem _ hx s hs_icc)
              have h_sq : ‖Φ s (x + v) - Φ s x‖ ^ 2 ≤ (C₀ * ‖v‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (h_lip_v s hs_icc) 2
              calc
                ‖X (Φ s (x + v)) - X (Φ s x) - fderiv ℝ X (Φ s x) (Φ s (x + v) - Φ s x)‖
                    ≤ (L₂ : ℝ) * ‖Φ s (x + v) - Φ s x‖ ^ 2 := h_t
                _ ≤ (L₂ : ℝ) * (C₀ * ‖v‖) ^ 2 := mul_le_mul_of_nonneg_left h_sq L₂.2
                _ = (L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2 := by ring
            exact le_trans (norm_add_le _ _) (add_le_add h_lin_bd h_rem_bd))
          t ⟨ht0, le_rfl⟩
        have h_gb : gronwallBound 0 K ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) (t - 0) ≤
            ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * ε * C₁ := by
          rw [sub_zero]
          by_cases hK0 : (K : ℝ) = 0
          · rw [hK0, gronwallBound_K0]
            dsimp only
            rw [zero_add]
            have hC1 : 1 ≤ C₁ := Real.one_le_exp (by positivity)
            calc
              ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * t
                  ≤ ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * ε :=
                mul_le_mul_of_nonneg_left ht.2.le (by positivity)
              _ ≤ ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * (ε * C₁) :=
                mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hε_pos.le hC1) (by positivity)
              _ = ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * ε * C₁ := by ring
          · rw [gronwallBound_of_K_ne_0 hK0]
            dsimp only
            simp only [zero_mul, zero_add]
            have h_exp_le : Real.exp ((K : ℝ) * t) - 1 ≤ (K : ℝ) * t * Real.exp ((K : ℝ) * t) := by
              have h1 := Real.add_one_le_exp (-((K : ℝ) * t))
              rw [add_comm] at h1
              have h2 : (1 - (K : ℝ) * t) * Real.exp ((K : ℝ) * t) ≤ 1 := by
                have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((K : ℝ) * t)).le
                rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
              linarith
            have hK_pos : 0 < (K : ℝ) := lt_of_le_of_ne K.2 (Ne.symm hK0)
            have h_div_le : (Real.exp ((K : ℝ) * t) - 1) / (K : ℝ) ≤ t * C₁ := by
              rw [div_le_iff₀ hK_pos]
              calc
                Real.exp ((K : ℝ) * t) - 1 ≤ (K : ℝ) * t * Real.exp ((K : ℝ) * t) := h_exp_le
                _ ≤ (K : ℝ) * t * C₁ := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le K.2)
                _ = t * C₁ * (K : ℝ) := by ring
            calc
              ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) / (K : ℝ) * (Real.exp ((K : ℝ) * t) - 1)
                  = ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * ((Real.exp ((K : ℝ) * t) - 1) / (K : ℝ)) := by
                    ring
              _ ≤ ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * (t * C₁) :=
                mul_le_mul_of_nonneg_left h_div_le (by positivity)
              _ ≤ ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * (ε * C₁) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact mul_le_mul_of_nonneg_right ht.2.le (Real.exp_pos _).le
              _ = ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * ε * C₁ := by ring
        exact le_trans h_gron h_gb
      · -- Time-reversed Gronwall on `[0, -t]`
        have h_gron := norm_le_gronwallBound_of_norm_deriv_right_le
          (f := fun s => Δ (-s))
          (f' := fun s => -(X (Φ (-s) (x + v)) - X (Φ (-s) x) -
            (fderiv ℝ X (Φ (-s) x)) (A (-s) x v)))
          (δ := 0) (K := K) (ε := (L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) (a := 0) (b := -t)
          ((((hΦ_cont _ hxv_mem).sub (hΦ_cont _ hx)).sub
            ((ContinuousLinearMap.apply ℝ E v).continuous.comp_continuousOn (hA_cont _ hx))).comp
              continuous_neg.continuousOn
              (fun s hs => ⟨by linarith [ht.1, hs.2], by linarith [hε_pos, hs.1]⟩))
          (fun s hs => by
            have hs_ioo : -s ∈ Ioo (-ε) ε := ⟨by linarith [ht.1, hs.2], by linarith [hε_pos, hs.1]⟩
            have h1 := (hΦ_deriv _ hxv_mem (-s) hs_ioo).sub (hΦ_deriv _ hx (-s) hs_ioo)
            have h2 := (hA_deriv _ hx (-s) hs_ioo).clm_apply (hasDerivAt_const (-s) v)
            have h_neg := (h1.sub h2).scomp s (hasDerivAt_neg s)
            exact (h_neg.congr_deriv (by simp)).hasDerivWithinAt)
          (by simp [hΔ0])
          (fun s hs => by
            have hs_icc : -s ∈ Icc (-ε) ε := ⟨by linarith [ht.1, hs.2], by linarith [hε_pos, hs.1]⟩
            rw [norm_neg]
            have h_split : X (Φ (-s) (x + v)) - X (Φ (-s) x) - fderiv ℝ X (Φ (-s) x) (A (-s) x v) =
                fderiv ℝ X (Φ (-s) x) (Δ (-s)) +
                  (X (Φ (-s) (x + v)) - X (Φ (-s) x) -
                    fderiv ℝ X (Φ (-s) x) (Φ (-s) (x + v) - Φ (-s) x)) := by
              dsimp only [Δ]; rw [map_sub, map_sub]; abel
            rw [h_split]
            have h_lin_bd : ‖fderiv ℝ X (Φ (-s) x) (Δ (-s))‖ ≤ (K : ℝ) * ‖Δ (-s)‖ :=
              (fderiv ℝ X (Φ (-s) x)).le_of_opNorm_le (hK_deriv _ (hΦ_mem _ hx (-s) hs_icc)) _
            have h_rem_bd : ‖X (Φ (-s) (x + v)) - X (Φ (-s) x) -
                  fderiv ℝ X (Φ (-s) x) (Φ (-s) (x + v) - Φ (-s) x)‖ ≤
                (L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2 := by
              have h_t := h_taylor _ (hΦ_mem _ hxv_mem (-s) hs_icc) _ (hΦ_mem _ hx (-s) hs_icc)
              have h_sq : ‖Φ (-s) (x + v) - Φ (-s) x‖ ^ 2 ≤ (C₀ * ‖v‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (h_lip_v (-s) hs_icc) 2
              calc
                ‖X (Φ (-s) (x + v)) - X (Φ (-s) x) -
                      fderiv ℝ X (Φ (-s) x) (Φ (-s) (x + v) - Φ (-s) x)‖
                    ≤ (L₂ : ℝ) * ‖Φ (-s) (x + v) - Φ (-s) x‖ ^ 2 := h_t
                _ ≤ (L₂ : ℝ) * (C₀ * ‖v‖) ^ 2 := mul_le_mul_of_nonneg_left h_sq L₂.2
                _ = (L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2 := by ring
            exact le_trans (norm_add_le _ _) (add_le_add h_lin_bd h_rem_bd))
          (-t) ⟨by linarith, le_rfl⟩
        simp only [neg_neg, sub_zero] at h_gron
        have h_gb : gronwallBound 0 K ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) (-t) ≤
            ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * ε * C₁ := by
          by_cases hK0 : (K : ℝ) = 0
          · rw [hK0, gronwallBound_K0]
            dsimp only
            rw [zero_add]
            have hC1 : 1 ≤ C₁ := Real.one_le_exp (by positivity)
            calc
              ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * (-t)
                  ≤ ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * ε :=
                mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity)
              _ ≤ ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * (ε * C₁) :=
                mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hε_pos.le hC1) (by positivity)
              _ = ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * ε * C₁ := by ring
          · rw [gronwallBound_of_K_ne_0 hK0]
            dsimp only
            simp only [zero_mul, zero_add]
            have h_exp_le : Real.exp ((K : ℝ) * (-t)) - 1 ≤
                (K : ℝ) * (-t) * Real.exp ((K : ℝ) * (-t)) := by
              have h1 := Real.add_one_le_exp (-((K : ℝ) * (-t)))
              rw [add_comm] at h1
              have h2 : (1 - (K : ℝ) * (-t)) * Real.exp ((K : ℝ) * (-t)) ≤ 1 := by
                have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((K : ℝ) * (-t))).le
                rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
              linarith
            have hK_pos : 0 < (K : ℝ) := lt_of_le_of_ne K.2 (Ne.symm hK0)
            have h_div_le : (Real.exp ((K : ℝ) * (-t)) - 1) / (K : ℝ) ≤ (-t) * C₁ := by
              rw [div_le_iff₀ hK_pos]
              calc
                Real.exp ((K : ℝ) * (-t)) - 1 ≤ (K : ℝ) * (-t) * Real.exp ((K : ℝ) * (-t)) :=
                  h_exp_le
                _ ≤ (K : ℝ) * (-t) * C₁ := by
                  apply mul_le_mul_of_nonneg_left _ (mul_nonneg K.2 (neg_nonneg.mpr ht0))
                  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) K.2)
                _ = (-t) * C₁ * (K : ℝ) := by ring
            calc
              ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) / (K : ℝ) * (Real.exp ((K : ℝ) * (-t)) - 1)
                  = ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * ((Real.exp ((K : ℝ) * (-t)) - 1) / (K : ℝ)) := by
                    ring
              _ ≤ ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * ((-t) * C₁) :=
                mul_le_mul_of_nonneg_left h_div_le (by positivity)
              _ ≤ ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * (ε * C₁) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact mul_le_mul_of_nonneg_right (by linarith [ht.1]) (Real.exp_pos _).le
              _ = ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * ε * C₁ := by ring
        exact le_trans h_gron h_gb
    calc
      ‖Φ t (x + v) - Φ t x - A t x v‖ = ‖Δ t‖ := rfl
      _ ≤ ((L₂ : ℝ) * C₀ ^ 2 * ‖v‖ ^ 2) * ε * C₁ := hΔ_bound
      _ = ((L₂ : ℝ) * C₀ ^ 2 * ε * C₁) * ‖v‖ * ‖v‖ := by ring
      _ ≤ C_err * (η / C_err) * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul (by linarith) (le_trans hv_norm.le (min_le_right _ _))
          (norm_nonneg _) hC_err_pos.le
      _ = η * ‖v‖ := by field_simp [hC_err_pos.ne']
  exact ⟨ε, r, a', K, Φ, A, hε_pos, hr_pos, half_lt_self ha'_pos,
    hΦ0, hΦ_deriv, hΦ_cont, hΦ_mem, hΦ_fderiv, hA0, hA_cont, hA_deriv, hK_deriv, hΦ_lip⟩

end LocalFlow

section FlowCommutativity

open Metric Set Filter
open scoped NNReal

/-- If `[X, Y] = 0` on a ball containing the trajectory `Φ s y` for `s ∈ Icc (-δ) δ`, then
the variational derivative `A s y` pushes `Y y` forward to `Y (Φ s y)`. -/
theorem flow_pushforward_eq_of_lieBracket_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {X Y : E → E} {x₀ y : E} {δ a₀ K : ℝ} {Φ : ℝ → E → E} {A : ℝ → E → (E →L[ℝ] E)}
    (hδ : 0 < δ)
    (hΦ0 : Φ 0 y = y)
    (hΦ_cont : ContinuousOn (fun s => Φ s y) (Icc (-δ) δ))
    (hΦ_mem : ∀ s ∈ Icc (-δ) δ, Φ s y ∈ closedBall x₀ a₀)
    (hΦ_deriv : ∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun u => Φ u y) (X (Φ s y)) s)
    (hA0 : A 0 y = ContinuousLinearMap.id ℝ E)
    (hA_cont : ContinuousOn (fun s => A s y) (Icc (-δ) δ))
    (hA_deriv : ∀ s ∈ Ioo (-δ) δ,
      HasDerivAt (fun u => A u y) ((fderiv ℝ X (Φ s y)).comp (A s y)) s)
    (hK_bound : ∀ z ∈ closedBall x₀ a₀, ‖fderiv ℝ X z‖ ≤ K)
    (hY_diff : ∀ z ∈ closedBall x₀ a₀, DifferentiableAt ℝ Y z)
    (h_bracket : ∀ z ∈ closedBall x₀ a₀, VectorField.lieBracket ℝ X Y z = 0) :
    ∀ s ∈ Icc (-δ) δ, A s y (Y y) = Y (Φ s y) := by
  let W : ℝ → E := fun s => A s y (Y y) - Y (Φ s y)
  have hW0 : W 0 = 0 := by simp [W, hA0, hΦ0]
  have hW_cont : ContinuousOn W (Icc (-δ) δ) := by
    refine ((ContinuousLinearMap.apply ℝ E (Y y)).continuous.comp_continuousOn hA_cont).sub ?_
    exact fun s hs =>
      ContinuousAt.comp_continuousWithinAt (f := fun u => Φ u y) (g := Y)
        (hY_diff (Φ s y) (hΦ_mem s hs)).continuousAt (hΦ_cont s hs)
  have hW_deriv : ∀ s ∈ Ioo (-δ) δ,
      HasDerivAt W (fderiv ℝ X (Φ s y) (W s)) s := by
    intro s hs
    have hs_icc : s ∈ Icc (-δ) δ := Ioo_subset_Icc_self hs
    have h1 : HasDerivAt (fun u => A u y (Y y)) ((fderiv ℝ X (Φ s y)) (A s y (Y y))) s :=
      ((hA_deriv s hs).clm_apply (hasDerivAt_const s (Y y))).congr_deriv (by simp)
    have h2 : HasDerivAt (fun u => Y (Φ u y)) (fderiv ℝ Y (Φ s y) (X (Φ s y))) s :=
      (hY_diff (Φ s y) (hΦ_mem s hs_icc)).hasFDerivAt.comp_hasDerivAt s (hΦ_deriv s hs)
    have h_lie : fderiv ℝ Y (Φ s y) (X (Φ s y)) = fderiv ℝ X (Φ s y) (Y (Φ s y)) := by
      have h0 := h_bracket (Φ s y) (hΦ_mem s hs_icc)
      dsimp only [VectorField.lieBracket] at h0
      exact sub_eq_zero.mp h0
    refine (h1.sub h2).congr_deriv ?_
    rw [h_lie, ← map_sub]
  intro s hs
  suffices h_zero : ‖W s‖ ≤ 0 by
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h_zero)
  rcases le_total 0 s with hs0 | hs0
  · have h_gron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := W) (f' := fun u => fderiv ℝ X (Φ u y) (W u))
      (δ := 0) (K := K) (ε := 0) (a := 0) (b := s)
      (hW_cont.mono (Icc_subset_Icc (by linarith [hs.1]) hs.2))
      (fun u hu => (hW_deriv u ⟨by linarith [hδ, hu.1], lt_of_lt_of_le hu.2 hs.2⟩).hasDerivWithinAt)
      (by simp [hW0])
      (fun u hu => by
        have hu_icc : u ∈ Icc (-δ) δ := ⟨by linarith [hδ, hu.1], le_trans hu.2.le hs.2⟩
        simpa using (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hK_bound _ (hΦ_mem u hu_icc)) (norm_nonneg _)))
      s ⟨hs0, le_rfl⟩
    simpa [gronwallBound] using h_gron
  · have h_gron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun u => W (-u)) (f' := fun u => -(fderiv ℝ X (Φ (-u) y) (W (-u))))
      (δ := 0) (K := K) (ε := 0) (a := 0) (b := -s)
      (hW_cont.comp continuous_neg.continuousOn
        (fun u hu => ⟨by linarith [hs.1, hu.2], by linarith [hδ, hu.1]⟩))
      (fun u hu => by
        have hu_ioo : -u ∈ Ioo (-δ) δ := ⟨by linarith [hs.1, hu.2], by linarith [hδ, hu.1]⟩
        exact (((hW_deriv (-u) hu_ioo).scomp u (hasDerivAt_neg u)).congr_deriv
          (by simp)).hasDerivWithinAt)
      (by simp [hW0])
      (fun u hu => by
        have hu_icc : -u ∈ Icc (-δ) δ := ⟨by linarith [hs.1, hu.2.le], by linarith [hδ, hu.1]⟩
        rw [norm_neg]
        simpa using (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hK_bound _ (hΦ_mem (-u) hu_icc)) (norm_nonneg _)))
      (-s) ⟨by linarith, le_rfl⟩
    simpa [gronwallBound] using h_gron

/-- **Commutativity of local flows**: if `X, Y : E → E` are `C²` vector fields near `x₀` whose
Lie bracket vanishes on a neighborhood of `x₀`, then there exist `δ > 0`, `ρ > 0`, and local
flows `Φ_X, Φ_Y : ℝ → E → E` (with variational derivatives `A_X, A_Y`) such that
`Φ_X s (Φ_Y t x) = Φ_Y t (Φ_X s x)` for all `x ∈ ball x₀ ρ` and `s, t ∈ Ioo (-δ) δ`. -/
theorem commute_flows_of_lieBracket_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {X Y : E → E} {x₀ : E}
    (hX : ContDiffAt ℝ 2 X x₀) (hY : ContDiffAt ℝ 2 Y x₀)
    (h_bracket : ∀ᶠ z in 𝓝 x₀, VectorField.lieBracket ℝ X Y z = 0) :
    ∃ (δ ρ a₀ : ℝ) (K_X K_Y : ℝ≥0) (Φ_X Φ_Y : ℝ → E → E) (A_X A_Y : ℝ → E → (E →L[ℝ] E)),
      0 < δ ∧ 0 < ρ ∧ ρ < a₀ ∧
      (∀ x ∈ closedBall x₀ ρ, Φ_X 0 x = x ∧ Φ_Y 0 x = x) ∧
      (∀ x ∈ closedBall x₀ ρ, ∀ s ∈ Ioo (-δ) δ,
        HasDerivAt (fun u => Φ_X u x) (X (Φ_X s x)) s ∧
        HasDerivAt (fun u => Φ_Y u x) (Y (Φ_Y s x)) s) ∧
      (∀ x ∈ ball x₀ ρ, ∀ s ∈ Ioo (-δ) δ,
        HasFDerivAt (Φ_X s) (A_X s x) x ∧ HasFDerivAt (Φ_Y s) (A_Y s x) x) ∧
      (∀ x ∈ closedBall x₀ ρ, ∀ s ∈ Icc (-δ) δ,
        Φ_X s x ∈ closedBall x₀ a₀ ∧ Φ_Y s x ∈ closedBall x₀ a₀) ∧
      LipschitzOnWith K_X X (closedBall x₀ a₀) ∧
      LipschitzOnWith K_Y Y (closedBall x₀ a₀) ∧
      (∀ s ∈ Icc (-δ) δ, ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
        dist (Φ_X s x) (Φ_X s y) ≤ dist x y * Real.exp (K_X * |s|) ∧
        dist (Φ_Y s x) (Φ_Y s y) ≤ dist x y * Real.exp (K_Y * |s|)) ∧
      (∀ x ∈ closedBall x₀ ρ, ∀ s ∈ Icc (-δ) δ,
        A_X s x (Y x) = Y (Φ_X s x)) ∧
      (∀ x ∈ ball x₀ ρ, ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-δ) δ,
        Φ_X s (Φ_Y t x) = Φ_Y t (Φ_X s x)) := by
  obtain ⟨ε_X, r_X, a_X, K_X, Φ_X, A_X, hεX_pos, hrX_pos, hra_X,
    hΦX0, hΦX_deriv, hΦX_cont, hΦX_mem, hΦX_fderiv, hAX0, hAX_cont, hAX_deriv,
    hKX_deriv, hΦX_lip⟩ := exists_localFlow hX
  obtain ⟨ε_Y, r_Y, a_Y, K_Y, Φ_Y, A_Y, hεY_pos, hrY_pos, hra_Y,
    hΦY0, hΦY_deriv, hΦY_cont, hΦY_mem, hΦY_fderiv, hAY0, hAY_cont, hAY_deriv,
    _, hΦY_lip⟩ := exists_localFlow hY
  have hX1 : ContDiffAt ℝ 1 X x₀ := hX.of_le (by norm_num)
  have hX_lip_a : ∃ (L_X : ℝ≥0) (s_X : Set E), s_X ∈ 𝓝 x₀ ∧ LipschitzOnWith L_X X s_X :=
    hX1.exists_lipschitzOnWith
  obtain ⟨L_X, s_X, hsX, hlipX⟩ := hX_lip_a
  have hY1 : ContDiffAt ℝ 1 Y x₀ := hY.of_le (by norm_num)
  have hY_lip_a : ∃ (L_Y : ℝ≥0) (s_Y : Set E), s_Y ∈ 𝓝 x₀ ∧ LipschitzOnWith L_Y Y s_Y :=
    hY1.exists_lipschitzOnWith
  obtain ⟨L_Y, s_Y, hsY, hlipY⟩ := hY_lip_a
  have hX_diff : ∀ᶠ z in 𝓝 x₀, DifferentiableAt ℝ X z :=
    (ContDiffAt.eventually hX (by simp)).mono fun z hz => ContDiffAt.differentiableAt hz (by norm_num)
  have hY_diff : ∀ᶠ z in 𝓝 x₀, DifferentiableAt ℝ Y z :=
    (ContDiffAt.eventually hY1 (by simp)).mono fun z hz => ContDiffAt.differentiableAt hz (by norm_num)
  obtain ⟨a₁, ha₁_pos, ha₁_sub⟩ := Metric.mem_nhds_iff.mp
    (h_bracket.and (hX_diff.and (hY_diff.and (Filter.inter_mem hsX hsY))))
  let a₀ : ℝ := min (min (a₁ / 2) a_X) a_Y
  have ha₀_pos : 0 < a₀ :=
    lt_min (lt_min (half_pos ha₁_pos) (lt_trans hrX_pos hra_X)) (lt_trans hrY_pos hra_Y)
  have ha₀_sub : closedBall x₀ a₀ ⊆ ball x₀ a₁ := by
    intro z hz
    rw [mem_ball]
    exact lt_of_le_of_lt (mem_closedBall.mp hz)
      (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self ha₁_pos))
  have ha₀_aX : a₀ ≤ a_X := (min_le_left _ _).trans (min_le_right _ _)
  have ha₀_aY : a₀ ≤ a_Y := min_le_right _ _
  let E_X : ℝ := Real.exp (K_X * ε_X)
  let E_Y : ℝ := Real.exp (K_Y * ε_Y)
  have hEX_ge : 1 ≤ E_X := Real.one_le_exp (mul_nonneg K_X.2 hεX_pos.le)
  have hEY_ge : 1 ≤ E_Y := Real.one_le_exp (mul_nonneg K_Y.2 hεY_pos.le)
  let ρ' : ℝ := min (min (r_X / 2) (r_Y / 2)) (min (a₀ / (2 * E_X)) (a₀ / (2 * E_Y)))
  have hρ'_pos : 0 < ρ' := lt_min (lt_min (half_pos hrX_pos) (half_pos hrY_pos))
    (lt_min (div_pos ha₀_pos (by positivity)) (div_pos ha₀_pos (by positivity)))
  have hρ'_rX : ρ' < r_X :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hrX_pos)
  have hρ'_rY : ρ' < r_Y :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hrY_pos)
  let ρ : ℝ := min (ρ' / (4 * E_X)) (ρ' / (4 * E_Y))
  have hρ_pos : 0 < ρ :=
    lt_min (div_pos hρ'_pos (by positivity)) (div_pos hρ'_pos (by positivity))
  have hρ_ρ' : ρ < ρ' := by
    calc
      ρ ≤ ρ' / (4 * E_X) := min_le_left _ _
      _ ≤ ρ' / 4 := div_le_div_of_nonneg_left hρ'_pos.le (by norm_num) (by linarith)
      _ < ρ' := by linarith
  have hρ_a₀ : ρ < a₀ := by
    calc
      ρ < ρ' := hρ_ρ'
      _ ≤ a₀ / (2 * E_X) := (min_le_right _ _).trans (min_le_left _ _)
      _ ≤ a₀ / 2 := div_le_div_of_nonneg_left ha₀_pos.le (by norm_num) (by linarith)
      _ < a₀ := half_lt_self ha₀_pos
  have hρ_rX : ρ < r_X := lt_trans hρ_ρ' hρ'_rX
  have hρ_rY : ρ < r_Y := lt_trans hρ_ρ' hρ'_rY
  have hx₀_rX : x₀ ∈ closedBall x₀ r_X := mem_closedBall_self hrX_pos.le
  have hx₀_rY : x₀ ∈ closedBall x₀ r_Y := mem_closedBall_self hrY_pos.le
  have hΦX_contAt : ContinuousAt (fun s => Φ_X s x₀) 0 :=
    (hΦX_cont x₀ hx₀_rX).continuousAt (Icc_mem_nhds (by linarith) hεX_pos)
  have hΦY_contAt : ContinuousAt (fun s => Φ_Y s x₀) 0 :=
    (hΦY_cont x₀ hx₀_rY).continuousAt (Icc_mem_nhds (by linarith) hεY_pos)
  let m : ℝ := min (ρ' / 2) (a₀ / 2)
  have hm_pos : 0 < m := lt_min (half_pos hρ'_pos) (half_pos ha₀_pos)
  have h_ev_X : ∀ᶠ s in 𝓝 (0 : ℝ), Φ_X s x₀ ∈ ball x₀ m := by
    refine hΦX_contAt.eventually ?_
    change ball x₀ m ∈ 𝓝 (Φ_X 0 x₀)
    rw [hΦX0 x₀ hx₀_rX]
    exact Metric.ball_mem_nhds x₀ hm_pos
  have h_ev_Y : ∀ᶠ s in 𝓝 (0 : ℝ), Φ_Y s x₀ ∈ ball x₀ m := by
    refine hΦY_contAt.eventually ?_
    change ball x₀ m ∈ 𝓝 (Φ_Y 0 x₀)
    rw [hΦY0 x₀ hx₀_rY]
    exact Metric.ball_mem_nhds x₀ hm_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp (h_ev_X.and h_ev_Y)
  let δ : ℝ := min (min ε_X ε_Y) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min hεX_pos hεY_pos) (half_pos hδ₁_pos)
  have hδ_εX : δ ≤ ε_X := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_εY : δ ≤ ε_Y := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_δ₁ : ∀ s ∈ Icc (-δ) δ, s ∈ ball (0 : ℝ) δ₁ := fun s hs => by
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_le.mpr hs)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos))
  -- Clean helper for `dist (Φ_X s y) x₀` and `dist (Φ_Y s y) x₀`.
  have h_ball_X : ∀ y ∈ closedBall x₀ ρ', ∀ s ∈ Icc (-δ) δ, Φ_X s y ∈ closedBall x₀ a₀ := by
    intro y hy s hs
    have hy_rX : y ∈ closedBall x₀ r_X :=
      closedBall_subset_closedBall hρ'_rX.le hy
    have hs_εX : s ∈ Icc (-ε_X) ε_X := ⟨by linarith [hs.1, hδ_εX], le_trans hs.2 hδ_εX⟩
    have h_lip := hΦX_lip s hs_εX y hy_rX x₀ hx₀_rX
    have h_exp : Real.exp ((K_X : ℝ) * |s|) ≤ E_X :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs_εX) K_X.2)
    have h_dist_y : dist (Φ_X s y) (Φ_X s x₀) ≤ a₀ / 2 := by
      calc
        dist (Φ_X s y) (Φ_X s x₀) ≤ dist y x₀ * Real.exp ((K_X : ℝ) * |s|) := h_lip
        _ ≤ ρ' * E_X := mul_le_mul (mem_closedBall.mp hy) h_exp (Real.exp_pos _).le hρ'_pos.le
        _ ≤ (a₀ / (2 * E_X)) * E_X := mul_le_mul_of_nonneg_right
          ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
        _ = a₀ / 2 := by field_simp [(by positivity : E_X ≠ 0)]
    have h_dist_x₀ : dist (Φ_X s x₀) x₀ < a₀ / 2 :=
      lt_of_lt_of_le (mem_ball.mp (hδ₁_sub (hδ_δ₁ s hs)).1) (min_le_right _ _)
    rw [mem_closedBall]
    exact (dist_triangle _ _ _).trans (by linarith)
  have h_ball_Y : ∀ y ∈ closedBall x₀ ρ', ∀ s ∈ Icc (-δ) δ, Φ_Y s y ∈ closedBall x₀ a₀ := by
    intro y hy s hs
    have hy_rY : y ∈ closedBall x₀ r_Y :=
      closedBall_subset_closedBall hρ'_rY.le hy
    have hs_εY : s ∈ Icc (-ε_Y) ε_Y := ⟨by linarith [hs.1, hδ_εY], le_trans hs.2 hδ_εY⟩
    have h_lip := hΦY_lip s hs_εY y hy_rY x₀ hx₀_rY
    have h_exp : Real.exp ((K_Y : ℝ) * |s|) ≤ E_Y :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs_εY) K_Y.2)
    have h_dist_y : dist (Φ_Y s y) (Φ_Y s x₀) ≤ a₀ / 2 := by
      calc
        dist (Φ_Y s y) (Φ_Y s x₀) ≤ dist y x₀ * Real.exp ((K_Y : ℝ) * |s|) := h_lip
        _ ≤ ρ' * E_Y := mul_le_mul (mem_closedBall.mp hy) h_exp (Real.exp_pos _).le hρ'_pos.le
        _ ≤ (a₀ / (2 * E_Y)) * E_Y := mul_le_mul_of_nonneg_right
          ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
        _ = a₀ / 2 := by field_simp [(by positivity : E_Y ≠ 0)]
    have h_dist_x₀ : dist (Φ_Y s x₀) x₀ < a₀ / 2 :=
      lt_of_lt_of_le (mem_ball.mp (hδ₁_sub (hδ_δ₁ s hs)).2) (min_le_right _ _)
    rw [mem_closedBall]
    exact (dist_triangle _ _ _).trans (by linarith)
  have h_ρ_to_ρ'_X : ∀ x ∈ closedBall x₀ ρ, ∀ s ∈ Icc (-δ) δ, Φ_X s x ∈ ball x₀ ρ' := by
    intro x hx s hs
    have hx_rX : x ∈ closedBall x₀ r_X := closedBall_subset_closedBall hρ_rX.le hx
    have hs_εX : s ∈ Icc (-ε_X) ε_X := ⟨by linarith [hs.1, hδ_εX], le_trans hs.2 hδ_εX⟩
    have h_lip := hΦX_lip s hs_εX x hx_rX x₀ hx₀_rX
    have h_exp : Real.exp ((K_X : ℝ) * |s|) ≤ E_X :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs_εX) K_X.2)
    have h_dist_x : dist (Φ_X s x) (Φ_X s x₀) ≤ ρ' / 4 := by
      calc
        dist (Φ_X s x) (Φ_X s x₀) ≤ dist x x₀ * Real.exp ((K_X : ℝ) * |s|) := h_lip
        _ ≤ ρ * E_X := mul_le_mul (mem_closedBall.mp hx) h_exp (Real.exp_pos _).le hρ_pos.le
        _ ≤ (ρ' / (4 * E_X)) * E_X := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = ρ' / 4 := by field_simp [(by positivity : E_X ≠ 0)]
    have h_dist_x₀ : dist (Φ_X s x₀) x₀ < ρ' / 2 :=
      lt_of_lt_of_le (mem_ball.mp (hδ₁_sub (hδ_δ₁ s hs)).1) (min_le_left _ _)
    rw [mem_ball]
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  have h_ρ_to_ρ'_Y : ∀ x ∈ closedBall x₀ ρ, ∀ s ∈ Icc (-δ) δ, Φ_Y s x ∈ ball x₀ ρ' := by
    intro x hx s hs
    have hx_rY : x ∈ closedBall x₀ r_Y := closedBall_subset_closedBall hρ_rY.le hx
    have hs_εY : s ∈ Icc (-ε_Y) ε_Y := ⟨by linarith [hs.1, hδ_εY], le_trans hs.2 hδ_εY⟩
    have h_lip := hΦY_lip s hs_εY x hx_rY x₀ hx₀_rY
    have h_exp : Real.exp ((K_Y : ℝ) * |s|) ≤ E_Y :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs_εY) K_Y.2)
    have h_dist_x : dist (Φ_Y s x) (Φ_Y s x₀) ≤ ρ' / 4 := by
      calc
        dist (Φ_Y s x) (Φ_Y s x₀) ≤ dist x x₀ * Real.exp ((K_Y : ℝ) * |s|) := h_lip
        _ ≤ ρ * E_Y := mul_le_mul (mem_closedBall.mp hx) h_exp (Real.exp_pos _).le hρ_pos.le
        _ ≤ (ρ' / (4 * E_Y)) * E_Y := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ρ' / 4 := by field_simp [(by positivity : E_Y ≠ 0)]
    have h_dist_x₀ : dist (Φ_Y s x₀) x₀ < ρ' / 2 :=
      lt_of_lt_of_le (mem_ball.mp (hδ₁_sub (hδ_δ₁ s hs)).2) (min_le_left _ _)
    rw [mem_ball]
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  have h_push_ρ' : ∀ y ∈ closedBall x₀ ρ', ∀ s ∈ Icc (-δ) δ,
      A_X s y (Y y) = Y (Φ_X s y) := by
    intro y hy s hs
    have hy_rX : y ∈ closedBall x₀ r_X := closedBall_subset_closedBall hρ'_rX.le hy
    have hIcc : Icc (-δ) δ ⊆ Icc (-ε_X) ε_X := Icc_subset_Icc (by linarith [hδ_εX]) hδ_εX
    have hIoo : Ioo (-δ) δ ⊆ Ioo (-ε_X) ε_X := Ioo_subset_Ioo (by linarith [hδ_εX]) hδ_εX
    exact flow_pushforward_eq_of_lieBracket_eq_zero hδ_pos (hΦX0 y hy_rX)
      ((hΦX_cont y hy_rX).mono hIcc) (h_ball_X y hy)
      (fun u hu => hΦX_deriv y hy_rX u (hIoo hu))
      (hAX0 y hy_rX) ((hAX_cont y hy_rX).mono hIcc)
      (fun u hu => hAX_deriv y hy_rX u (hIoo hu))
      (fun z hz => hKX_deriv z (closedBall_subset_closedBall ha₀_aX hz))
      (fun z hz => (ha₁_sub (ha₀_sub hz)).2.2.1)
      (fun z hz => (ha₁_sub (ha₀_sub hz)).1) s hs
  refine ⟨δ, ρ, a₀, max K_X L_X, max K_Y L_Y, Φ_X, Φ_Y, A_X, A_Y, hδ_pos, hρ_pos, hρ_a₀,
    fun x hx => ⟨hΦX0 x (closedBall_subset_closedBall hρ_rX.le hx),
      hΦY0 x (closedBall_subset_closedBall hρ_rY.le hx)⟩,
    fun x hx s hs => ⟨hΦX_deriv x (closedBall_subset_closedBall hρ_rX.le hx) s
      ⟨by linarith [hs.1, hδ_εX], lt_of_lt_of_le hs.2 hδ_εX⟩,
      hΦY_deriv x (closedBall_subset_closedBall hρ_rY.le hx) s
      ⟨by linarith [hs.1, hδ_εY], lt_of_lt_of_le hs.2 hδ_εY⟩⟩,
    fun x hx s hs => ⟨hΦX_fderiv x (ball_subset_ball hρ_rX.le hx) s
      ⟨by linarith [hs.1, hδ_εX], lt_of_lt_of_le hs.2 hδ_εX⟩,
      hΦY_fderiv x (ball_subset_ball hρ_rY.le hx) s
      ⟨by linarith [hs.1, hδ_εY], lt_of_lt_of_le hs.2 hδ_εY⟩⟩,
    fun x hx s hs => ⟨h_ball_X x (closedBall_subset_closedBall hρ_ρ'.le hx) s hs,
      h_ball_Y x (closedBall_subset_closedBall hρ_ρ'.le hx) s hs⟩,
    (hlipX.mono (ha₀_sub.trans fun z hz => (ha₁_sub hz).2.2.2.1)).weaken (le_max_right _ _),
    (hlipY.mono (ha₀_sub.trans fun z hz => (ha₁_sub hz).2.2.2.2)).weaken (le_max_right _ _),
    fun s hs x hx y hy => by
      have hx_rX : x ∈ closedBall x₀ r_X := closedBall_subset_closedBall hρ_rX.le hx
      have hy_rX : y ∈ closedBall x₀ r_X := closedBall_subset_closedBall hρ_rX.le hy
      have hx_rY : x ∈ closedBall x₀ r_Y := closedBall_subset_closedBall hρ_rY.le hx
      have hy_rY : y ∈ closedBall x₀ r_Y := closedBall_subset_closedBall hρ_rY.le hy
      have hs_εX : s ∈ Icc (-ε_X) ε_X := ⟨by linarith [hs.1, hδ_εX], le_trans hs.2 hδ_εX⟩
      have hs_εY : s ∈ Icc (-ε_Y) ε_Y := ⟨by linarith [hs.1, hδ_εY], le_trans hs.2 hδ_εY⟩
      constructor
      · exact (hΦX_lip s hs_εX x hx_rX y hy_rX).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (by exact_mod_cast le_max_left K_X L_X) (abs_nonneg s))) dist_nonneg)
      · exact (hΦY_lip s hs_εY x hx_rY y hy_rY).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (by exact_mod_cast le_max_left K_Y L_Y) (abs_nonneg s))) dist_nonneg),
    fun x hx s hs => h_push_ρ' x (closedBall_subset_closedBall hρ_ρ'.le hx) s hs,
    ?_⟩
  -- Finally, `Φ_X s (Φ_Y t x) = Φ_Y t (Φ_X s x)`.
  intro x hx s hs t ht
  have hx_cb : x ∈ closedBall x₀ ρ := ball_subset_closedBall hx
  have hs_icc : s ∈ Icc (-δ) δ := Ioo_subset_Icc_self hs
  have ht_icc : t ∈ Icc (-δ) δ := Ioo_subset_Icc_self ht
  have hs_εX : s ∈ Ioo (-ε_X) ε_X := ⟨by linarith [hs.1, hδ_εX], lt_of_lt_of_le hs.2 hδ_εX⟩
  let α : ℝ → E := fun u => Φ_X s (Φ_Y u x)
  let β : ℝ → E := fun u => Φ_Y u (Φ_X s x)
  have hα0 : α 0 = Φ_X s x := by
    simp [α, hΦY0 x (closedBall_subset_closedBall hρ_rY.le hx_cb)]
  have hβ0 : β 0 = Φ_X s x := by
    have hXs_rY : Φ_X s x ∈ closedBall x₀ r_Y :=
      closedBall_subset_closedBall hρ'_rY.le (ball_subset_closedBall (h_ρ_to_ρ'_X x hx_cb s hs_icc))
    exact hΦY0 (Φ_X s x) hXs_rY
  have hα_cont : ContinuousOn α (Icc (-δ) δ) := by
    intro u hu
    have hu_rX : Φ_Y u x ∈ ball x₀ r_X :=
      ball_subset_ball hρ'_rX.le (h_ρ_to_ρ'_Y x hx_cb u hu)
    have h_fderiv := hΦX_fderiv (Φ_Y u x) hu_rX s hs_εX
    have h_Y_cont : ContinuousWithinAt (fun v => Φ_Y v x) (Icc (-δ) δ) u :=
      (hΦY_cont x (closedBall_subset_closedBall hρ_rY.le hx_cb)).mono
        (Icc_subset_Icc (by linarith [hδ_εY]) hδ_εY) u hu
    exact ContinuousAt.comp_continuousWithinAt (f := fun v => Φ_Y v x) (g := Φ_X s)
      h_fderiv.continuousAt h_Y_cont
  have hβ_cont : ContinuousOn β (Icc (-δ) δ) := by
    have hXs_rY : Φ_X s x ∈ closedBall x₀ r_Y :=
      closedBall_subset_closedBall hρ'_rY.le (ball_subset_closedBall (h_ρ_to_ρ'_X x hx_cb s hs_icc))
    exact (hΦY_cont (Φ_X s x) hXs_rY).mono (Icc_subset_Icc (by linarith [hδ_εY]) hδ_εY)
  have hα_mem : ∀ u ∈ Icc (-δ) δ, α u ∈ closedBall x₀ a₀ := fun u hu =>
    h_ball_X (Φ_Y u x) (ball_subset_closedBall (h_ρ_to_ρ'_Y x hx_cb u hu)) s hs_icc
  have hβ_mem : ∀ u ∈ Icc (-δ) δ, β u ∈ closedBall x₀ a₀ := fun u hu =>
    h_ball_Y (Φ_X s x) (ball_subset_closedBall (h_ρ_to_ρ'_X x hx_cb s hs_icc)) u hu
  have hα_deriv : ∀ u ∈ Ioo (-δ) δ, HasDerivAt α (Y (α u)) u := by
    intro u hu
    have hu_icc : u ∈ Icc (-δ) δ := Ioo_subset_Icc_self hu
    have hu_ρ' : Φ_Y u x ∈ ball x₀ ρ' := h_ρ_to_ρ'_Y x hx_cb u hu_icc
    have hu_rX : Φ_Y u x ∈ ball x₀ r_X := ball_subset_ball hρ'_rX.le hu_ρ'
    have h1 := hΦX_fderiv (Φ_Y u x) hu_rX s hs_εX
    have h2 := hΦY_deriv x (closedBall_subset_closedBall hρ_rY.le hx_cb) u
      ⟨by linarith [hu.1, hδ_εY], lt_of_lt_of_le hu.2 hδ_εY⟩
    have h3 := h1.comp_hasDerivAt u h2
    rwa [h_push_ρ' (Φ_Y u x) (ball_subset_closedBall hu_ρ') s hs_icc] at h3
  have hβ_deriv : ∀ u ∈ Ioo (-δ) δ, HasDerivAt β (Y (β u)) u := by
    intro u hu
    have hXs_rY : Φ_X s x ∈ closedBall x₀ r_Y :=
      closedBall_subset_closedBall hρ'_rY.le (ball_subset_closedBall (h_ρ_to_ρ'_X x hx_cb s hs_icc))
    exact hΦY_deriv (Φ_X s x) hXs_rY u
      ⟨by linarith [hu.1, hδ_εY], lt_of_lt_of_le hu.2 hδ_εY⟩
  have hY_lip_a₀ : LipschitzOnWith L_Y Y (closedBall x₀ a₀) :=
    hlipY.mono (ha₀_sub.trans fun z hz => (ha₁_sub hz).2.2.2.2)
  have h_dist_zero : dist (α t) (β t) ≤ 0 := by
    rcases le_total 0 t with ht0 | ht0
    · have h_gron := dist_le_of_trajectories_ODE_of_mem
        (v := fun _ => Y) (s := fun _ => closedBall x₀ a₀) (K := L_Y)
        (a := 0) (b := t)
        (fun _ _ => hY_lip_a₀)
        (hα_cont.mono (Icc_subset_Icc (by linarith [ht.1]) ht.2.le))
        (fun u hu => (hα_deriv u ⟨by linarith [hδ_pos, hu.1], lt_of_lt_of_le hu.2 ht.2.le⟩).hasDerivWithinAt)
        (fun u hu => hα_mem u ⟨by linarith [hδ_pos, hu.1], le_trans hu.2.le ht.2.le⟩)
        (hβ_cont.mono (Icc_subset_Icc (by linarith [ht.1]) ht.2.le))
        (fun u hu => (hβ_deriv u ⟨by linarith [hδ_pos, hu.1], lt_of_lt_of_le hu.2 ht.2.le⟩).hasDerivWithinAt)
        (fun u hu => hβ_mem u ⟨by linarith [hδ_pos, hu.1], le_trans hu.2.le ht.2.le⟩)
        (by rw [hα0, hβ0, dist_self]) t ⟨ht0, le_rfl⟩
      simpa using h_gron
    · have h_gron := dist_le_of_trajectories_ODE_of_mem
        (v := fun _ z => -Y z) (s := fun _ => closedBall x₀ a₀) (K := L_Y)
        (a := 0) (b := -t)
        (fun _ _ => hY_lip_a₀.neg)
        (hα_cont.comp continuous_neg.continuousOn
          (fun u hu => ⟨by linarith [ht.1, hu.2], by linarith [hδ_pos, hu.1]⟩))
        (fun u hu => by
          have hu_ioo : -u ∈ Ioo (-δ) δ := ⟨by linarith [ht.1, hu.2], by linarith [hδ_pos, hu.1]⟩
          exact (((hα_deriv (-u) hu_ioo).scomp u (hasDerivAt_neg u)).congr_deriv
            (by simp)).hasDerivWithinAt)
        (fun u hu => hα_mem (-u) ⟨by linarith [ht.1, hu.2.le], by linarith [hδ_pos, hu.1]⟩)
        (hβ_cont.comp continuous_neg.continuousOn
          (fun u hu => ⟨by linarith [ht.1, hu.2], by linarith [hδ_pos, hu.1]⟩))
        (fun u hu => by
          have hu_ioo : -u ∈ Ioo (-δ) δ := ⟨by linarith [ht.1, hu.2], by linarith [hδ_pos, hu.1]⟩
          exact (((hβ_deriv (-u) hu_ioo).scomp u (hasDerivAt_neg u)).congr_deriv
            (by simp)).hasDerivWithinAt)
        (fun u hu => hβ_mem (-u) ⟨by linarith [ht.1, hu.2.le], by linarith [hδ_pos, hu.1]⟩)
        (by simp [hα0, hβ0]; exact le_rfl) (-t) ⟨by linarith, le_rfl⟩
      simpa using h_gron
  exact dist_le_zero.mp h_dist_zero

end FlowCommutativity

section FrobeniusTheorem

open Metric Set Filter

/-- **Frobenius theorem (integral surface)**: if `X, Y : E → E` are `C²` vector fields near
`x₀` whose Lie bracket `[X, Y]` vanishes on a neighborhood of `x₀`, then there exist `δ > 0`
and a map `ι : ℝ × ℝ → E` with `ι (0, 0) = x₀` such that for all `s, t ∈ Ioo (-δ) δ`,
`∂_s ι (s, t) = X (ι (s, t))` and `∂_t ι (s, t) = Y (ι (s, t))`. -/
theorem frobenius_integral_surface {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {X Y : E → E} {x₀ : E}
    (hX : ContDiffAt ℝ 2 X x₀) (hY : ContDiffAt ℝ 2 Y x₀)
    (h_bracket : ∀ᶠ z in 𝓝 x₀, VectorField.lieBracket ℝ X Y z = 0) :
    ∃ (δ : ℝ) (ι : ℝ × ℝ → E), 0 < δ ∧ ι (0, 0) = x₀ ∧
      ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-δ) δ,
        HasDerivAt (fun u => ι (u, t)) (X (ι (s, t))) s ∧
        HasDerivAt (fun v => ι (s, v)) (Y (ι (s, t))) t := by
  obtain ⟨δ₀, ρ, _, _, _, Φ_X, Φ_Y, _, _, hδ₀_pos, hρ_pos, _,
    hΦ0, hΦ_deriv, _, _, _, _, _, _, h_comm⟩ :=
    commute_flows_of_lieBracket_eq_zero hX hY h_bracket
  have hx₀_cb : x₀ ∈ closedBall x₀ ρ := mem_closedBall_self hρ_pos.le
  have hx₀_ball : x₀ ∈ ball x₀ ρ := mem_ball_self hρ_pos
  have hΦX_contAt : ContinuousAt (fun s => Φ_X s x₀) 0 :=
    (hΦ_deriv x₀ hx₀_cb 0 ⟨by linarith, hδ₀_pos⟩).1.continuousAt
  have hΦY_contAt : ContinuousAt (fun t => Φ_Y t x₀) 0 :=
    (hΦ_deriv x₀ hx₀_cb 0 ⟨by linarith, hδ₀_pos⟩).2.continuousAt
  have h_ev_X : ∀ᶠ s in 𝓝 (0 : ℝ), Φ_X s x₀ ∈ ball x₀ ρ := by
    refine hΦX_contAt.eventually ?_
    change ball x₀ ρ ∈ 𝓝 (Φ_X 0 x₀)
    rw [(hΦ0 x₀ hx₀_cb).1]
    exact Metric.ball_mem_nhds x₀ hρ_pos
  have h_ev_Y : ∀ᶠ t in 𝓝 (0 : ℝ), Φ_Y t x₀ ∈ ball x₀ ρ := by
    refine hΦY_contAt.eventually ?_
    change ball x₀ ρ ∈ 𝓝 (Φ_Y 0 x₀)
    rw [(hΦ0 x₀ hx₀_cb).2]
    exact Metric.ball_mem_nhds x₀ hρ_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp (h_ev_X.and h_ev_Y)
  let δ : ℝ := min δ₀ δ₁
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
  let ι : ℝ × ℝ → E := fun p => Φ_X p.1 (Φ_Y p.2 x₀)
  refine ⟨δ, ι, hδ_pos, ?_, ?_⟩
  · simp [ι, (hΦ0 x₀ hx₀_cb).1, (hΦ0 x₀ hx₀_cb).2]
  · intro s hs t ht
    have hs₀ : s ∈ Ioo (-δ₀) δ₀ :=
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have ht₀ : t ∈ Ioo (-δ₀) δ₀ :=
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have hs_δ₁ : s ∈ ball (0 : ℝ) δ₁ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1,
        lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
    have ht_δ₁ : t ∈ ball (0 : ℝ) δ₁ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
        lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
    have hXs_ρ : Φ_X s x₀ ∈ closedBall x₀ ρ := ball_subset_closedBall (hδ₁_sub hs_δ₁).1
    have hYt_ρ : Φ_Y t x₀ ∈ closedBall x₀ ρ := ball_subset_closedBall (hδ₁_sub ht_δ₁).2
    constructor
    · exact (hΦ_deriv (Φ_Y t x₀) hYt_ρ s hs₀).1
    · have h_deriv_Y : HasDerivAt (fun v => Φ_Y v (Φ_X s x₀)) (Y (Φ_Y t (Φ_X s x₀))) t :=
        (hΦ_deriv (Φ_X s x₀) hXs_ρ t ht₀).2
      rw [← h_comm x₀ hx₀_ball s hs₀ t ht₀] at h_deriv_Y
      refine h_deriv_Y.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with v hv
      exact h_comm x₀ hx₀_ball s hs₀ v hv

/-- Helper: a local flow `(s, y) ↦ Φ s y` has strict Fréchet derivative
`(ds, dy) ↦ ds • X x₀ + dy` at `(0, x₀)`. -/
lemma flow_hasStrictFDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → E} {x₀ : E} {ε r a : ℝ} {K : NNReal} {Φ : ℝ → E → E}
    (hε : 0 < ε) (hr : 0 < r) (hra : r < a)
    (hΦ0 : ∀ x ∈ closedBall x₀ r, Φ 0 x = x)
    (hΦ_deriv : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (hΦ_mem : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc (-ε) ε, Φ t x ∈ closedBall x₀ a)
    (hX_lip : LipschitzOnWith K X (closedBall x₀ a))
    (hΦ_lip : ∀ t ∈ Icc (-ε) ε, ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
      dist (Φ t x) (Φ t y) ≤ dist x y * Real.exp (K * |t|)) :
    HasStrictFDerivAt (fun p : ℝ × E => Φ p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (X x₀) + ContinuousLinearMap.snd ℝ ℝ E)
      (0, x₀) := by
  let L : ℝ × E →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ ℝ E).smulRight (X x₀) + ContinuousLinearMap.snd ℝ ℝ E
  rw [hasStrictFDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro η hη
  let M : ℝ := ‖X x₀‖ + (K : ℝ) * a
  have hM_nonneg : 0 ≤ M := add_nonneg (norm_nonneg _) (mul_nonneg K.2 (lt_trans hr hra).le)
  have hX_bd : ∀ z ∈ closedBall x₀ a, ‖X z‖ ≤ M := fun z hz => by
    have h1 : ‖X z - X x₀‖ ≤ (K : ℝ) * ‖z - x₀‖ :=
      hX_lip.norm_sub_le hz (mem_closedBall_self (lt_trans hr hra).le)
    have h2 : ‖z - x₀‖ ≤ a := mem_closedBall_iff_norm.mp hz
    have h3 : ‖X z - X x₀‖ ≤ (K : ℝ) * a := h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
    calc
      ‖X z‖ ≤ ‖X z - X x₀‖ + ‖X x₀‖ := norm_le_norm_sub_add _ _
      _ ≤ (K : ℝ) * a + ‖X x₀‖ := by linarith
      _ = M := by ring
  let C_est : ℝ := (K : ℝ) * M + (K : ℝ) * (Real.exp ((K : ℝ) * ε) + 1) + (K : ℝ) + (K : ℝ) + 1
  have hC_est_pos : 0 < C_est := by positivity
  let δ : ℝ := min (min (ε / 2) r) (η / C_est)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hε) hr) (div_pos hη hC_est_pos)
  have hδ_ε : δ < ε := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hε)
  have hδ_r : δ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_η : δ ≤ η / C_est := min_le_right _ _
  have h_nhds : ball (((0 : ℝ), x₀), ((0 : ℝ), x₀)) δ ∈ 𝓝 (((0 : ℝ), x₀), ((0 : ℝ), x₀)) :=
    Metric.ball_mem_nhds (((0 : ℝ), x₀), ((0 : ℝ), x₀)) hδ_pos
  filter_upwards [h_nhds] with ⟨⟨s₁, y₁⟩, ⟨s₂, y₂⟩⟩ hp
  have hp1 : dist (s₁, y₁) (0, x₀) < δ :=
    lt_of_le_of_lt (le_max_left _ _) (mem_ball.mp hp)
  have hp2 : dist (s₂, y₂) (0, x₀) < δ :=
    lt_of_le_of_lt (le_max_right _ _) (mem_ball.mp hp)
  have hs₁ : |s₁| < δ := by
    simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hp1
  have hs₂ : |s₂| < δ := by
    simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hp2
  have hy₁_ball : y₁ ∈ ball x₀ δ :=
    lt_of_le_of_lt (le_max_right _ _) hp1
  have hy₂_ball : y₂ ∈ ball x₀ δ :=
    lt_of_le_of_lt (le_max_right _ _) hp2
  have hy₁_r : y₁ ∈ closedBall x₀ r := ball_subset_closedBall (ball_subset_ball hδ_r hy₁_ball)
  have hy₂_r : y₂ ∈ closedBall x₀ r := ball_subset_closedBall (ball_subset_ball hδ_r hy₂_ball)
  have hy₂_dist : ‖y₂ - x₀‖ < δ := by simpa [dist_eq_norm] using hy₂_ball
  have hs₁_ioo : s₁ ∈ Ioo (-ε) ε := abs_lt.mp (lt_trans hs₁ hδ_ε)
  have hs₂_ioo : s₂ ∈ Ioo (-ε) ε := abs_lt.mp (lt_trans hs₂ hδ_ε)
  -- Term 1: `‖(Φ s₁ y₁ - y₁ - s₁ • X y₁) - (Φ s₂ y₁ - y₁ - s₂ • X y₁)‖ ≤ K * M * δ * |s₁ - s₂|`.
  have h_R1 : ‖(Φ s₁ y₁ - y₁ - s₁ • X y₁) - (Φ s₂ y₁ - y₁ - s₂ • X y₁)‖ ≤
      (K : ℝ) * M * δ * |s₁ - s₂| := by
    let f₁ : ℝ → E := fun u => Φ u y₁ - y₁ - u • X y₁
    have hf₁_deriv : ∀ u ∈ uIcc s₂ s₁, HasDerivAt f₁ (X (Φ u y₁) - X y₁) u := by
      intro u hu
      have hu_lt : |u| < δ := by
        rcases le_total s₂ s₁ with h12 | h12
        · rw [uIcc_of_le h12] at hu
          exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hs₂).1 hu.1,
            lt_of_le_of_lt hu.2 (abs_lt.mp hs₁).2⟩
        · rw [uIcc_of_ge h12] at hu
          exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hs₁).1 hu.1,
            lt_of_le_of_lt hu.2 (abs_lt.mp hs₂).2⟩
      have hu_ioo : u ∈ Ioo (-ε) ε := abs_lt.mp (lt_trans hu_lt hδ_ε)
      have h_d := ((hΦ_deriv y₁ hy₁_r u hu_ioo).sub (hasDerivAt_const u y₁)).sub
        ((hasDerivAt_id u).smul_const (X y₁))
      exact h_d.congr_deriv (by simp)
    have hf₁_bd : ∀ u ∈ uIcc s₂ s₁, ‖X (Φ u y₁) - X y₁‖ ≤ (K : ℝ) * M * δ := by
      intro u hu
      have hu_lt : |u| < δ := by
        rcases le_total s₂ s₁ with h12 | h12
        · rw [uIcc_of_le h12] at hu
          exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hs₂).1 hu.1,
            lt_of_le_of_lt hu.2 (abs_lt.mp hs₁).2⟩
        · rw [uIcc_of_ge h12] at hu
          exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hs₁).1 hu.1,
            lt_of_le_of_lt hu.2 (abs_lt.mp hs₂).2⟩
      have hu_icc : u ∈ Icc (-ε) ε := abs_le.mp (lt_trans hu_lt hδ_ε).le
      have h_phi_diff : ‖Φ u y₁ - y₁‖ ≤ M * δ := by
        have h_mvt := (convex_uIcc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun v hv => by
            have hv_lt : |v| < δ := by
              rcases le_total 0 u with hu0 | hu0
              · rw [uIcc_of_le hu0] at hv
                exact abs_lt.mpr ⟨by linarith [hδ_pos, hv.1], lt_of_le_of_lt hv.2 (abs_lt.mp hu_lt).2⟩
              · rw [uIcc_of_ge hu0] at hv
                exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hu_lt).1 hv.1, by linarith [hδ_pos, hv.2]⟩
            exact (hΦ_deriv y₁ hy₁_r v (abs_lt.mp (lt_trans hv_lt hδ_ε))).hasDerivWithinAt)
          (fun v hv => by
            have hv_lt : |v| < δ := by
              rcases le_total 0 u with hu0 | hu0
              · rw [uIcc_of_le hu0] at hv
                exact abs_lt.mpr ⟨by linarith [hδ_pos, hv.1], lt_of_le_of_lt hv.2 (abs_lt.mp hu_lt).2⟩
              · rw [uIcc_of_ge hu0] at hv
                exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hu_lt).1 hv.1, by linarith [hδ_pos, hv.2]⟩
            exact hX_bd _ (hΦ_mem y₁ hy₁_r v (abs_le.mp (lt_trans hv_lt hδ_ε).le)))
          (left_mem_uIcc) (right_mem_uIcc)
        rw [hΦ0 y₁ hy₁_r, sub_zero, Real.norm_eq_abs] at h_mvt
        exact h_mvt.trans (mul_le_mul_of_nonneg_left hu_lt.le (by positivity))
      have h_lip := hX_lip.norm_sub_le (hΦ_mem y₁ hy₁_r u hu_icc)
        (closedBall_subset_closedBall hra.le hy₁_r)
      exact h_lip.trans (by
        calc
          (K : ℝ) * ‖Φ u y₁ - y₁‖ ≤ (K : ℝ) * (M * δ) := mul_le_mul_of_nonneg_left h_phi_diff K.2
          _ = (K : ℝ) * M * δ := by ring)
    have h_mvt := (convex_uIcc s₂ s₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hf₁_deriv u hu).hasDerivWithinAt) hf₁_bd left_mem_uIcc right_mem_uIcc
    simpa [f₁, Real.norm_eq_abs, mul_comm] using h_mvt
  -- Term 2: `‖(Φ s₂ y₁ - y₁ - s₂ • X y₁) - (Φ s₂ y₂ - y₂ - s₂ • X y₂)‖ ≤ δ * K * (exp (K * ε) + 1) * ‖y₁ - y₂‖`.
  have h_R2 : ‖(Φ s₂ y₁ - y₁ - s₂ • X y₁) - (Φ s₂ y₂ - y₂ - s₂ • X y₂)‖ ≤
      δ * (K : ℝ) * (Real.exp ((K : ℝ) * ε) + 1) * ‖y₁ - y₂‖ := by
    let g : ℝ → E := fun u => (Φ u y₁ - Φ u y₂) - (y₁ - y₂) - u • (X y₁ - X y₂)
    have hg0 : g 0 = 0 := by simp [g, hΦ0 y₁ hy₁_r, hΦ0 y₂ hy₂_r]
    have hg_deriv : ∀ u ∈ uIcc 0 s₂,
        HasDerivAt g ((X (Φ u y₁) - X (Φ u y₂)) - (X y₁ - X y₂)) u := by
      intro u hu
      have hu_lt : |u| < δ := by
        rcases le_total 0 s₂ with h02 | h02
        · rw [uIcc_of_le h02] at hu
          exact abs_lt.mpr ⟨by linarith [hδ_pos, hu.1], lt_of_le_of_lt hu.2 (abs_lt.mp hs₂).2⟩
        · rw [uIcc_of_ge h02] at hu
          exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hs₂).1 hu.1, by linarith [hδ_pos, hu.2]⟩
      have hu_ioo : u ∈ Ioo (-ε) ε := abs_lt.mp (lt_trans hu_lt hδ_ε)
      have h1 := (hΦ_deriv y₁ hy₁_r u hu_ioo).sub (hΦ_deriv y₂ hy₂_r u hu_ioo)
      have h2 := (h1.sub (hasDerivAt_const u (y₁ - y₂))).sub ((hasDerivAt_id u).smul_const (X y₁ - X y₂))
      exact h2.congr_deriv (by simp)
    have hg_bd : ∀ u ∈ uIcc 0 s₂,
        ‖(X (Φ u y₁) - X (Φ u y₂)) - (X y₁ - X y₂)‖ ≤
          (K : ℝ) * (Real.exp ((K : ℝ) * ε) + 1) * ‖y₁ - y₂‖ := by
      intro u hu
      have hu_lt : |u| < δ := by
        rcases le_total 0 s₂ with h02 | h02
        · rw [uIcc_of_le h02] at hu
          exact abs_lt.mpr ⟨by linarith [hδ_pos, hu.1], lt_of_le_of_lt hu.2 (abs_lt.mp hs₂).2⟩
        · rw [uIcc_of_ge h02] at hu
          exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hs₂).1 hu.1, by linarith [hδ_pos, hu.2]⟩
      have hu_icc : u ∈ Icc (-ε) ε := abs_le.mp (lt_trans hu_lt hδ_ε).le
      have h_phi_lip := hΦ_lip u hu_icc y₁ hy₁_r y₂ hy₂_r
      rw [dist_eq_norm, dist_eq_norm] at h_phi_lip
      have h_exp : Real.exp ((K : ℝ) * |u|) ≤ Real.exp ((K : ℝ) * ε) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hu_icc) K.2)
      have h1 : ‖X (Φ u y₁) - X (Φ u y₂)‖ ≤ (K : ℝ) * (‖y₁ - y₂‖ * Real.exp ((K : ℝ) * ε)) :=
        (hX_lip.norm_sub_le (hΦ_mem y₁ hy₁_r u hu_icc) (hΦ_mem y₂ hy₂_r u hu_icc)).trans
          (mul_le_mul_of_nonneg_left (h_phi_lip.trans (mul_le_mul_of_nonneg_left h_exp (norm_nonneg _))) K.2)
      have h2 : ‖X y₁ - X y₂‖ ≤ (K : ℝ) * ‖y₁ - y₂‖ :=
        hX_lip.norm_sub_le (closedBall_subset_closedBall hra.le hy₁_r)
          (closedBall_subset_closedBall hra.le hy₂_r)
      calc
        ‖(X (Φ u y₁) - X (Φ u y₂)) - (X y₁ - X y₂)‖
            ≤ ‖X (Φ u y₁) - X (Φ u y₂)‖ + ‖X y₁ - X y₂‖ := norm_sub_le _ _
        _ ≤ (K : ℝ) * (‖y₁ - y₂‖ * Real.exp ((K : ℝ) * ε)) + (K : ℝ) * ‖y₁ - y₂‖ :=
          add_le_add h1 h2
        _ = (K : ℝ) * (Real.exp ((K : ℝ) * ε) + 1) * ‖y₁ - y₂‖ := by ring
    have h_mvt := (convex_uIcc 0 s₂).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hg_deriv u hu).hasDerivWithinAt) hg_bd left_mem_uIcc right_mem_uIcc
    rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero] at h_mvt
    have h_eq : (Φ s₂ y₁ - y₁ - s₂ • X y₁) - (Φ s₂ y₂ - y₂ - s₂ • X y₂) = g s₂ := by
      dsimp only [g]
      rw [smul_sub]
      abel
    rw [h_eq]
    refine h_mvt.trans ?_
    calc
      (K : ℝ) * (Real.exp ((K : ℝ) * ε) + 1) * ‖y₁ - y₂‖ * |s₂|
          ≤ (K : ℝ) * (Real.exp ((K : ℝ) * ε) + 1) * ‖y₁ - y₂‖ * δ :=
        mul_le_mul_of_nonneg_left hs₂.le (by positivity)
      _ = δ * (K : ℝ) * (Real.exp ((K : ℝ) * ε) + 1) * ‖y₁ - y₂‖ := by ring
  -- Term 3 & Term 4.
  have h_T3 : ‖s₁ • (X y₁ - X y₂)‖ ≤ δ * (K : ℝ) * ‖y₁ - y₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have h_lip := hX_lip.norm_sub_le (closedBall_subset_closedBall hra.le hy₁_r)
      (closedBall_subset_closedBall hra.le hy₂_r)
    calc
      |s₁| * ‖X y₁ - X y₂‖ ≤ δ * ((K : ℝ) * ‖y₁ - y₂‖) :=
        mul_le_mul hs₁.le h_lip (norm_nonneg _) hδ_pos.le
      _ = δ * (K : ℝ) * ‖y₁ - y₂‖ := by ring
  have h_T4 : ‖(s₁ - s₂) • (X y₂ - X x₀)‖ ≤ δ * (K : ℝ) * |s₁ - s₂| := by
    rw [norm_smul, Real.norm_eq_abs]
    have h_lip := hX_lip.norm_sub_le (closedBall_subset_closedBall hra.le hy₂_r)
      (mem_closedBall_self (lt_trans hr hra).le)
    calc
      |s₁ - s₂| * ‖X y₂ - X x₀‖ ≤ |s₁ - s₂| * ((K : ℝ) * δ) :=
        mul_le_mul_of_nonneg_left (h_lip.trans (mul_le_mul_of_nonneg_left hy₂_dist.le K.2))
          (abs_nonneg _)
      _ = δ * (K : ℝ) * |s₁ - s₂| := by ring
  have h_split : Φ s₁ y₁ - Φ s₂ y₂ - L ((s₁, y₁) - (s₂, y₂)) =
      ((Φ s₁ y₁ - y₁ - s₁ • X y₁) - (Φ s₂ y₁ - y₁ - s₂ • X y₁)) +
      ((Φ s₂ y₁ - y₁ - s₂ • X y₁) - (Φ s₂ y₂ - y₂ - s₂ • X y₂)) +
      s₁ • (X y₁ - X y₂) + (s₁ - s₂) • (X y₂ - X x₀) := by
    have hL : L ((s₁, y₁) - (s₂, y₂)) = (s₁ - s₂) • X x₀ + (y₁ - y₂) := by
      simp [L]
    rw [hL]
    simp only [smul_sub, sub_smul]
    abel
  rw [h_split]
  have hs_norm : |s₁ - s₂| ≤ ‖(s₁, y₁) - (s₂, y₂)‖ := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  have hy_norm : ‖y₁ - y₂‖ ≤ ‖(s₁, y₁) - (s₂, y₂)‖ := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  have h_all : ‖((Φ s₁ y₁ - y₁ - s₁ • X y₁) - (Φ s₂ y₁ - y₁ - s₂ • X y₁)) +
      ((Φ s₂ y₁ - y₁ - s₂ • X y₁) - (Φ s₂ y₂ - y₂ - s₂ • X y₂)) +
      s₁ • (X y₁ - X y₂) + (s₁ - s₂) • (X y₂ - X x₀)‖ ≤
      ((K : ℝ) * M * δ + δ * (K : ℝ) * (Real.exp ((K : ℝ) * ε) + 1) + δ * (K : ℝ) + δ * (K : ℝ)) *
        ‖(s₁, y₁) - (s₂, y₂)‖ := by
    calc
      ‖((Φ s₁ y₁ - y₁ - s₁ • X y₁) - (Φ s₂ y₁ - y₁ - s₂ • X y₁)) +
          ((Φ s₂ y₁ - y₁ - s₂ • X y₁) - (Φ s₂ y₂ - y₂ - s₂ • X y₂)) +
          s₁ • (X y₁ - X y₂) + (s₁ - s₂) • (X y₂ - X x₀)‖
          ≤ ‖(Φ s₁ y₁ - y₁ - s₁ • X y₁) - (Φ s₂ y₁ - y₁ - s₂ • X y₁)‖ +
              ‖(Φ s₂ y₁ - y₁ - s₂ • X y₁) - (Φ s₂ y₂ - y₂ - s₂ • X y₂)‖ +
              ‖s₁ • (X y₁ - X y₂)‖ + ‖(s₁ - s₂) • (X y₂ - X x₀)‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ (K : ℝ) * M * δ * |s₁ - s₂| +
            δ * (K : ℝ) * (Real.exp ((K : ℝ) * ε) + 1) * ‖y₁ - y₂‖ +
            δ * (K : ℝ) * ‖y₁ - y₂‖ + δ * (K : ℝ) * |s₁ - s₂| :=
        add_le_add (add_le_add (add_le_add h_R1 h_R2) h_T3) h_T4
      _ ≤ (K : ℝ) * M * δ * ‖(s₁, y₁) - (s₂, y₂)‖ +
            δ * (K : ℝ) * (Real.exp ((K : ℝ) * ε) + 1) * ‖(s₁, y₁) - (s₂, y₂)‖ +
            δ * (K : ℝ) * ‖(s₁, y₁) - (s₂, y₂)‖ + δ * (K : ℝ) * ‖(s₁, y₁) - (s₂, y₂)‖ :=
        add_le_add
          (add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hs_norm (by positivity))
              (mul_le_mul_of_nonneg_left hy_norm (by positivity)))
            (mul_le_mul_of_nonneg_left hy_norm (by positivity)))
          (mul_le_mul_of_nonneg_left hs_norm (by positivity))
      _ = ((K : ℝ) * M * δ + δ * (K : ℝ) * (Real.exp ((K : ℝ) * ε) + 1) + δ * (K : ℝ) + δ * (K : ℝ)) *
            ‖(s₁, y₁) - (s₂, y₂)‖ := by ring
  refine h_all.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    (K : ℝ) * M * δ + δ * (K : ℝ) * (Real.exp ((K : ℝ) * ε) + 1) + δ * (K : ℝ) + δ * (K : ℝ)
        ≤ δ * C_est := by
      dsimp only [C_est]
      nlinarith [K.2, hM_nonneg, (by positivity : 0 ≤ Real.exp ((K : ℝ) * ε)), hδ_pos.le]
    _ ≤ (η / C_est) * C_est := mul_le_mul_of_nonneg_right hδ_η hC_est_pos.le
    _ = η := div_mul_cancel₀ η hC_est_pos.ne'

/-- **Frobenius theorem (straightening chart)**: in a finite-dimensional normed space `E`,
if `X, Y : E → E` are `C²` vector fields near `x₀` whose Lie bracket `[X, Y]` vanishes on a
neighborhood of `x₀` and `X x₀, Y x₀` are linearly independent, then there exist a complementary
subspace `W : Submodule ℝ E`, a continuous linear equivalence `L : (ℝ × ℝ × W) ≃L[ℝ] E`,
and a local diffeomorphism `ψ : ℝ × ℝ × W → E` (with local inverse `ψ_inv : E → ℝ × ℝ × W`)
sending `(0, 0, 0)` to `x₀` and straightening `X` and `Y` to the first two coordinate
directions near `(0, 0, 0)`. -/
theorem frobenius_straightening_chart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X Y : E → E} {x₀ : E}
    (hX : ContDiffAt ℝ 2 X x₀) (hY : ContDiffAt ℝ 2 Y x₀)
    (h_bracket : ∀ᶠ z in 𝓝 x₀, VectorField.lieBracket ℝ X Y z = 0)
    (h_indep : LinearIndependent ℝ ![X x₀, Y x₀]) :
    ∃ (W : Submodule ℝ E) (L : (ℝ × ℝ × W) ≃L[ℝ] E)
      (ψ : ℝ × ℝ × W → E) (ψ_inv : E → ℝ × ℝ × W),
      ψ (0, 0, 0) = x₀ ∧ ψ_inv x₀ = (0, 0, 0) ∧
      HasStrictFDerivAt ψ (L : (ℝ × ℝ × W) →L[ℝ] E) (0, 0, 0) ∧
      HasStrictFDerivAt ψ_inv (L.symm : E →L[ℝ] (ℝ × ℝ × W)) x₀ ∧
      (∀ᶠ z in 𝓝 x₀, ψ (ψ_inv z) = z) ∧
      (∀ᶠ p in 𝓝 (0, 0, 0), ψ_inv (ψ p) = p) ∧
      (∀ᶠ p : ℝ × ℝ × W in 𝓝 (0, 0, 0),
        HasDerivAt (fun u => ψ (u, p.2.1, p.2.2)) (X (ψ p)) p.1 ∧
        HasDerivAt (fun v => ψ (p.1, v, p.2.2)) (Y (ψ p)) p.2.1) := by
  let S : Submodule ℝ E := Submodule.span ℝ {X x₀, Y x₀}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  let L_lin : (ℝ × ℝ × W) →ₗ[ℝ] E :=
    { toFun := fun p => p.1 • X x₀ + p.2.1 • Y x₀ + (p.2.2 : E)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
        abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, smul_eq_mul,
          smul_add, mul_smul, RingHom.id_apply] }
  have hL_inj : Function.Injective L_lin := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h_eq : p.1 • X x₀ + p.2.1 • Y x₀ = -((p.2.2 : E)) := eq_neg_of_add_eq_zero_left hp
    have h_in_S : p.1 • X x₀ + p.2.1 • Y x₀ ∈ S :=
      S.add_mem (S.smul_mem p.1 (Submodule.subset_span (by simp)))
        (S.smul_mem p.2.1 (Submodule.subset_span (by simp)))
    have h_in_W : p.1 • X x₀ + p.2.1 • Y x₀ ∈ W := by
      rw [h_eq]; exact W.neg_mem p.2.2.2
    have h_zero : p.1 • X x₀ + p.2.1 • Y x₀ = 0 :=
      (Submodule.mem_bot ℝ).mp (hW.disjoint.le_bot ⟨h_in_S, h_in_W⟩)
    have hw0 : p.2.2 = 0 := by
      apply Subtype.ext
      have : -((p.2.2 : E)) = 0 := h_eq.symm.trans h_zero
      simpa using neg_eq_zero.mp this
    have h_sum : ∑ i : Fin 2, ![p.1, p.2.1] i • ![X x₀, Y x₀] i = 0 := by
      simpa [Fin.sum_univ_two] using h_zero
    have h_st := Fintype.linearIndependent_iff.mp h_indep ![p.1, p.2.1] h_sum
    have hs0 : p.1 = 0 := h_st 0
    have ht0 : p.2.1 = 0 := h_st 1
    ext <;> simp [hs0, ht0, hw0]
  have hL_surj : Function.Surjective L_lin := by
    intro z
    have hz : z ∈ S ⊔ W := by rw [hW.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.mp hu
    refine ⟨(s, t, ⟨w, hw⟩), ?_⟩
    dsimp only [L_lin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hst]
  let L : (ℝ × ℝ × W) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective L_lin ⟨hL_inj, hL_surj⟩).toContinuousLinearEquiv
  -- Obtain commuting local flows and strict Fréchet derivatives at `(0, x₀)`.
  obtain ⟨δ, ρ, a₀, K_X, K_Y, Φ_X, Φ_Y, _, _, hδ_pos, hρ_pos, hra₀,
    hΦ0, hΦ_deriv, _, hΦ_mem, hX_lip, hY_lip, hΦ_lip, _, h_comm⟩ :=
    commute_flows_of_lieBracket_eq_zero hX hY h_bracket
  have hΦX_strict : HasStrictFDerivAt (fun p : ℝ × E => Φ_X p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (X x₀) + ContinuousLinearMap.snd ℝ ℝ E)
      (0, x₀) :=
    flow_hasStrictFDerivAt_zero hδ_pos hρ_pos hra₀ (fun x hx => (hΦ0 x hx).1)
      (fun x hx t ht => (hΦ_deriv x hx t ht).1) (fun x hx t ht => (hΦ_mem x hx t ht).1)
      hX_lip (fun t ht x hx y hy => (hΦ_lip t ht x hx y hy).1)
  have hΦY_strict : HasStrictFDerivAt (fun p : ℝ × E => Φ_Y p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (Y x₀) + ContinuousLinearMap.snd ℝ ℝ E)
      (0, x₀) :=
    flow_hasStrictFDerivAt_zero hδ_pos hρ_pos hra₀ (fun x hx => (hΦ0 x hx).2)
      (fun x hx t ht => (hΦ_deriv x hx t ht).2) (fun x hx t ht => (hΦ_mem x hx t ht).2)
      hY_lip (fun t ht x hx y hy => (hΦ_lip t ht x hx y hy).2)
  let ψ : ℝ × ℝ × W → E := fun p => Φ_X p.1 (Φ_Y p.2.1 (x₀ + (p.2.2 : E)))
  have hψ0 : ψ (0, 0, 0) = x₀ := by
    have hx₀_cb : x₀ ∈ closedBall x₀ ρ := mem_closedBall_self hρ_pos.le
    simp [ψ, (hΦ0 x₀ hx₀_cb).1, (hΦ0 x₀ hx₀_cb).2]
  have hψ_strict : HasStrictFDerivAt ψ (L : (ℝ × ℝ × W) →L[ℝ] E) (0, 0, 0) := by
    let p_fst : (ℝ × ℝ × W) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × W)
    let p_snd_fst : (ℝ × ℝ × W) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ W).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × W))
    let p_w : (ℝ × ℝ × W) →L[ℝ] E :=
      W.subtypeL.comp ((ContinuousLinearMap.snd ℝ ℝ W).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × W)))
    have hg1 : HasStrictFDerivAt (fun p : ℝ × ℝ × W => (p.2.1, x₀ + (p.2.2 : E)))
        (p_snd_fst.prod p_w) ((0 : ℝ), (0 : ℝ), (0 : W)) := by
      convert p_snd_fst.hasStrictFDerivAt.prodMk
        ((hasStrictFDerivAt_const x₀ ((0 : ℝ), (0 : ℝ), (0 : W))).add p_w.hasStrictFDerivAt)
        using 1
      · ext p <;> simp [p_snd_fst, p_w]
      · rw [zero_add]
    have hg2 : HasStrictFDerivAt (fun p : ℝ × ℝ × W => Φ_Y p.2.1 (x₀ + (p.2.2 : E)))
        (p_snd_fst.smulRight (Y x₀) + p_w) ((0 : ℝ), (0 : ℝ), (0 : W)) := by
      have hΦY_0 : HasStrictFDerivAt (fun p : ℝ × E => Φ_Y p.1 p.2)
          ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (Y x₀) + ContinuousLinearMap.snd ℝ ℝ E)
          ((0 : ℝ), x₀ + ((0 : W) : E)) := by simpa using hΦY_strict
      have h_comp := hΦY_0.comp ((0 : ℝ), (0 : ℝ), (0 : W)) hg1
      refine h_comp.congr_fderiv ?_
      ext p <;> simp [p_snd_fst, p_w]
    have hg3 : HasStrictFDerivAt (fun p : ℝ × ℝ × W => (p.1, Φ_Y p.2.1 (x₀ + (p.2.2 : E))))
        (p_fst.prod (p_snd_fst.smulRight (Y x₀) + p_w)) ((0 : ℝ), (0 : ℝ), (0 : W)) :=
      p_fst.hasStrictFDerivAt.prodMk hg2
    have hΦX_0 : HasStrictFDerivAt (fun p : ℝ × E => Φ_X p.1 p.2)
        ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (X x₀) + ContinuousLinearMap.snd ℝ ℝ E)
        ((0 : ℝ), Φ_Y 0 (x₀ + ((0 : W) : E))) := by
      simpa [hΦ0 x₀ (mem_closedBall_self hρ_pos.le)] using hΦX_strict
    have h_comp := hΦX_0.comp ((0 : ℝ), (0 : ℝ), (0 : W)) hg3
    refine h_comp.congr_fderiv ?_
    ext p <;> simp [L, L_lin, p_fst, p_snd_fst, p_w, add_assoc]
  let ψ_inv : E → ℝ × ℝ × W := hψ_strict.localInverse ψ L (0, 0, 0)
  have hψ_inv_strict : HasStrictFDerivAt ψ_inv (L.symm : E →L[ℝ] (ℝ × ℝ × W)) x₀ := by
    simpa [ψ_inv, hψ0] using hψ_strict.to_localInverse
  have hψ_inv0 : ψ_inv x₀ = (0, 0, 0) := by
    simpa [ψ_inv, hψ0] using hψ_strict.localInverse_apply_image
  have h_right_inv : ∀ᶠ z in 𝓝 x₀, ψ (ψ_inv z) = z := by
    simpa [ψ_inv, hψ0] using hψ_strict.eventually_right_inverse
  have h_left_inv : ∀ᶠ p in 𝓝 (0, 0, 0), ψ_inv (ψ p) = p := by
    simpa [ψ_inv, hψ0] using hψ_strict.eventually_left_inverse
  -- On a neighborhood of `(0, 0, 0)`, `ψ` straightens `X` and `Y`.
  have h_straight : ∀ᶠ p : ℝ × ℝ × W in 𝓝 (0, 0, 0),
      HasDerivAt (fun u => ψ (u, p.2.1, p.2.2)) (X (ψ p)) p.1 ∧
      HasDerivAt (fun v => ψ (p.1, v, p.2.2)) (Y (ψ p)) p.2.1 := by
    have hw_ev : ∀ᶠ p : ℝ × ℝ × W in 𝓝 (0, 0, 0), x₀ + (p.2.2 : E) ∈ ball x₀ ρ := by
      have h_cont : Continuous (fun p : ℝ × ℝ × W => x₀ + (p.2.2 : E)) :=
        continuous_const.add (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
      refine h_cont.continuousAt.eventually ?_
      change ball x₀ ρ ∈ 𝓝 (x₀ + ((0 : W) : E))
      rw [Submodule.coe_zero, add_zero]
      exact Metric.ball_mem_nhds x₀ hρ_pos
    have hs_ev : ∀ᶠ p : ℝ × ℝ × W in 𝓝 (0, 0, 0), p.1 ∈ Ioo (-δ) δ :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by simp [hδ_pos]) (by simp [hδ_pos]))
    have ht_ev : ∀ᶠ p : ℝ × ℝ × W in 𝓝 (0, 0, 0), p.2.1 ∈ Ioo (-δ) δ :=
      (continuous_fst.comp continuous_snd).continuousAt.eventually
        (Ioo_mem_nhds (by simp [hδ_pos]) (by simp [hδ_pos]))
    have hΦX_ev : ∀ᶠ p : ℝ × ℝ × W in 𝓝 (0, 0, 0),
        Φ_X p.1 (x₀ + (p.2.2 : E)) ∈ ball x₀ ρ := by
      have h_cont : ContinuousAt (fun p : ℝ × ℝ × W => Φ_X p.1 (x₀ + (p.2.2 : E))) (0, 0, 0) := by
        have h_c1 : ContinuousAt (fun q : ℝ × E => Φ_X q.1 q.2) (0, x₀) :=
          hΦX_strict.continuousAt
        have h_c2 : ContinuousAt (fun p : ℝ × ℝ × W => (p.1, x₀ + (p.2.2 : E))) (0, 0, 0) :=
          (continuous_fst.prodMk (continuous_const.add
            (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))).continuousAt
        exact ContinuousAt.comp (f := fun p : ℝ × ℝ × W => (p.1, x₀ + (p.2.2 : E)))
          (g := fun q : ℝ × E => Φ_X q.1 q.2) (by simpa using h_c1) h_c2
      refine h_cont.eventually ?_
      change ball x₀ ρ ∈ 𝓝 (Φ_X 0 (x₀ + ((0 : W) : E)))
      rw [Submodule.coe_zero, add_zero, (hΦ0 x₀ (mem_closedBall_self hρ_pos.le)).1]
      exact Metric.ball_mem_nhds x₀ hρ_pos
    have hΦY_ev : ∀ᶠ p : ℝ × ℝ × W in 𝓝 (0, 0, 0),
        Φ_Y p.2.1 (x₀ + (p.2.2 : E)) ∈ ball x₀ ρ := by
      have h_cont : ContinuousAt (fun p : ℝ × ℝ × W => Φ_Y p.2.1 (x₀ + (p.2.2 : E))) (0, 0, 0) := by
        have h_c1 : ContinuousAt (fun q : ℝ × E => Φ_Y q.1 q.2) (0, x₀) :=
          hΦY_strict.continuousAt
        have h_c2 : ContinuousAt (fun p : ℝ × ℝ × W => (p.2.1, x₀ + (p.2.2 : E))) (0, 0, 0) :=
          ((continuous_fst.comp continuous_snd).prodMk (continuous_const.add
            (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))).continuousAt
        exact ContinuousAt.comp (f := fun p : ℝ × ℝ × W => (p.2.1, x₀ + (p.2.2 : E)))
          (g := fun q : ℝ × E => Φ_Y q.1 q.2) (by simpa using h_c1) h_c2
      refine h_cont.eventually ?_
      change ball x₀ ρ ∈ 𝓝 (Φ_Y 0 (x₀ + ((0 : W) : E)))
      rw [Submodule.coe_zero, add_zero, (hΦ0 x₀ (mem_closedBall_self hρ_pos.le)).2]
      exact Metric.ball_mem_nhds x₀ hρ_pos
    filter_upwards [hw_ev, hs_ev, ht_ev, hΦX_ev, hΦY_ev] with p hw hs ht hXs hYt
    constructor
    · exact (hΦ_deriv (Φ_Y p.2.1 (x₀ + (p.2.2 : E))) (ball_subset_closedBall hYt) p.1 hs).1
    · have h_dY : HasDerivAt (fun v => Φ_Y v (Φ_X p.1 (x₀ + (p.2.2 : E))))
          (Y (Φ_Y p.2.1 (Φ_X p.1 (x₀ + (p.2.2 : E))))) p.2.1 :=
        (hΦ_deriv (Φ_X p.1 (x₀ + (p.2.2 : E))) (ball_subset_closedBall hXs) p.2.1 ht).2
      rw [← h_comm (x₀ + (p.2.2 : E)) hw p.1 hs p.2.1 ht] at h_dY
      refine h_dY.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with v hv
      exact h_comm (x₀ + (p.2.2 : E)) hw p.1 hs v hv
  exact ⟨W, L, ψ, ψ_inv, hψ0, hψ_inv0, hψ_strict, hψ_inv_strict, h_right_inv, h_left_inv, h_straight⟩

end FrobeniusTheorem

end FrobeniusDiffTop
