/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Meusnier's Theorem

This file formalizes Meusnier's theorem in differential geometry of surfaces in `ℝ³`:

1. `normalCurvature_secondFundamentalForm`: for a `C²` surface patch `X : ℝ × ℝ → ℝ³`
   with `C¹` unit normal field `N : ℝ × ℝ → ℝ³` and any `C²` curve `γ(s) = X(u(s), v(s))`
   on the surface, the normal curvature `⟪γ''(s), N(u(s), v(s))⟫` equals
   `L (u')² + 2 M u' v' + N₂ (v')²`, depending only on the tangent vector `(u', v')`.
2. `meusnier_theorem`: for a unit-speed curve `γ` (`‖γ'(s)‖ = 1`) with curvature `κ = ‖γ''(s)‖`,
   principal normal `n_p = κ⁻¹ • γ''(s)` (when `κ ≠ 0`), and normal curvature
   `κ_n = ⟪γ''(s), N⟫`, we have `κ * ⟪n_p, N⟫ = κ_n` (`κ cos θ = κ_n`).
3. `meusnier_radius_of_curvature`: `κ⁻¹ = |κ_n|⁻¹ * |⟪n_p, N⟫|` (`R = R_n |cos θ|`).
4. `meusnier_osculating_sphere`: the center of curvature `p + κ⁻¹ • n_p` lies on the sphere
   of diameter `|κ_n|⁻¹` tangent to the surface at `p`, i.e.,
   `dist (p + κ⁻¹ • n_p) (p + (2 * κ_n)⁻¹ • N) = |2 * κ_n|⁻¹`.
-/

public section

namespace MeusnierTheorem

open Real

/-- Euclidean 3-space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

private lemma hasDerivAt_inner_real {f g : ℝ → Vec3} {f' g' : Vec3} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t => inner ℝ (f t) (g t)) (inner ℝ f' (g s) + inner ℝ (f s) g') s := by
  simpa [add_comm] using hf.inner ℝ hg

/-- **Normal curvature via the second fundamental form**:
for a `C²` surface patch `X : ℝ × ℝ → Vec3` on an open set `U ⊆ ℝ × ℝ` with a `C¹` unit normal
field `N : ℝ × ℝ → Vec3` (`⟪X_u, N⟫ = 0`, `⟪X_v, N⟫ = 0`), and any curve `(u, v) : ℝ → ℝ × ℝ`
passing through `(u₀, v₀) ∈ U` with `C²` regularity at `s₀`, the normal curvature
`⟪γ''(s₀), N(u₀, v₀)⟫` of `γ(s) = X(u(s), v(s))` equals
`L * (u')² + 2 * M * u' * v' + N₂ * (v')²`, where `L = ⟪X_uu, N⟫`, `M = ⟪X_uv, N⟫`,
`N₂ = ⟪X_vv, N⟫`. In particular, it depends only on `(u'(s₀), v'(s₀))` and not on `u'', v''`. -/
theorem normalCurvature_secondFundamentalForm
    {X N : ℝ × ℝ → Vec3} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hX : ContDiffOn ℝ 2 X U) (hN : ContDiffOn ℝ 1 N U)
    (h_orth_u : ∀ p ∈ U, inner ℝ (fderiv ℝ X p (1, 0)) (N p) = 0)
    (h_orth_v : ∀ p ∈ U, inner ℝ (fderiv ℝ X p (0, 1)) (N p) = 0)
    {u v : ℝ → ℝ} {s₀ : ℝ} {u' v' : ℝ}
    (h_mem : (u s₀, v s₀) ∈ U)
    (hu1 : HasDerivAt u u' s₀) (hv1 : HasDerivAt v v' s₀)
    (h_uv_diff : ∀ᶠ s in nhds s₀, DifferentiableAt ℝ u s ∧ DifferentiableAt ℝ v s)
    {γ'' : Vec3}
    (hγ'' : HasDerivAt (fun s => deriv (fun t => X (u t, v t)) s) γ'' s₀) :
    inner ℝ γ'' (N (u s₀, v s₀)) =
      inner ℝ (fderiv ℝ (fun p => fderiv ℝ X p (1, 0)) (u s₀, v s₀) (1, 0)) (N (u s₀, v s₀)) * u' ^ 2 +
      2 * inner ℝ (fderiv ℝ (fun p => fderiv ℝ X p (1, 0)) (u s₀, v s₀) (0, 1)) (N (u s₀, v s₀)) * (u' * v') +
      inner ℝ (fderiv ℝ (fun p => fderiv ℝ X p (0, 1)) (u s₀, v s₀) (0, 1)) (N (u s₀, v s₀)) * v' ^ 2 := by
  let p₀ : ℝ × ℝ := (u s₀, v s₀)
  let c : ℝ → ℝ × ℝ := fun s => (u s, v s)
  have hc_deriv : HasDerivAt c (u', v') s₀ := hu1.prodMk hv1
  have hX_c2 : ContDiffAt ℝ 2 X p₀ := hX.contDiffAt (hU.mem_nhds h_mem)
  have hN_c1 : ContDiffAt ℝ 1 N p₀ := hN.contDiffAt (hU.mem_nhds h_mem)
  have hX_diff : DifferentiableAt ℝ X p₀ := hX_c2.differentiableAt (by norm_num)
  have hN_diff : DifferentiableAt ℝ N p₀ := hN_c1.differentiableAt (by norm_num)
  -- Derivative of N ∘ c at s₀
  have hNc_deriv : HasDerivAt (fun s => N (c s)) (fderiv ℝ N p₀ (u', v')) s₀ := by
    have := hN_diff.hasFDerivAt.comp_hasDerivAt s₀ hc_deriv
    exact this
  -- Derivative of γ at s₀
  have hγ_deriv : HasDerivAt (fun s => X (c s)) (fderiv ℝ X p₀ (u', v')) s₀ :=
    hX_diff.hasFDerivAt.comp_hasDerivAt s₀ hc_deriv
  -- Near s₀, c s ∈ U and deriv (X ∘ c) s = fderiv X (c s) (deriv u s, deriv v s)
  have hc_cont : ContinuousAt c s₀ := hc_deriv.continuousAt
  have hc_mem_ev : ∀ᶠ s in nhds s₀, c s ∈ U := hc_cont.preimage_mem_nhds (hU.mem_nhds h_mem)
  have h_orth_ev : ∀ᶠ s in nhds s₀, inner ℝ (deriv (fun t => X (c t)) s) (N (c s)) = 0 := by
    filter_upwards [hc_mem_ev, h_uv_diff] with s hs_mem ⟨hus, hvs⟩
    have hXs : DifferentiableAt ℝ X (c s) :=
      (hX.contDiffAt (hU.mem_nhds hs_mem)).differentiableAt (by norm_num)
    have hcs : HasDerivAt c (deriv u s, deriv v s) s :=
      hus.hasDerivAt.prodMk hvs.hasDerivAt
    have h_deriv_s : deriv (fun t => X (c t)) s = fderiv ℝ X (c s) (deriv u s, deriv v s) :=
      (hXs.hasFDerivAt.comp_hasDerivAt s hcs).deriv
    rw [h_deriv_s]
    have h_lin : (deriv u s, deriv v s) = deriv u s • (1, 0) + deriv v s • (0, 1) := by
      ext <;> simp
    rw [h_lin, map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
      h_orth_u (c s) hs_mem, h_orth_v (c s) hs_mem]
    simp
  -- Differentiate ⟪γ'(s), N(c(s))⟫ = 0 at s₀
  have h_prod_deriv : HasDerivAt (fun s => inner ℝ (deriv (fun t => X (c t)) s) (N (c s)))
      (inner ℝ γ'' (N p₀) + inner ℝ (deriv (fun t => X (c t)) s₀) (fderiv ℝ N p₀ (u', v'))) s₀ :=
    hasDerivAt_inner_real hγ'' hNc_deriv
  have h_zero_deriv : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s₀ := hasDerivAt_const s₀ 0
  have h_eq_zero : inner ℝ γ'' (N p₀) +
      inner ℝ (deriv (fun t => X (c t)) s₀) (fderiv ℝ N p₀ (u', v')) = 0 := by
    have h_ev' : (fun s => inner ℝ (deriv (fun t => X (c t)) s) (N (c s))) =ᶠ[nhds s₀]
        (fun _ => (0 : ℝ)) := h_orth_ev
    exact (h_prod_deriv.congr_of_eventuallyEq h_ev'.symm).unique h_zero_deriv
  have hγ'_eq : deriv (fun t => X (c t)) s₀ = fderiv ℝ X p₀ (u', v') := hγ_deriv.deriv
  rw [hγ'_eq] at h_eq_zero
  -- Now differentiate ⟪fderiv X p (1, 0), N p⟫ = 0 and ⟪fderiv X p (0, 1), N p⟫ = 0 in p at p₀
  have h_Xu_diff : DifferentiableAt ℝ (fun p => fderiv ℝ X p (1, 0)) p₀ := by
    have h1 : ContDiffAt ℝ 1 (fun p => fderiv ℝ X p) p₀ := hX_c2.fderiv_right (m := 1) (by norm_num)
    exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (1, 0))
  have h_Xv_diff : DifferentiableAt ℝ (fun p => fderiv ℝ X p (0, 1)) p₀ := by
    have h1 : ContDiffAt ℝ 1 (fun p => fderiv ℝ X p) p₀ := hX_c2.fderiv_right (m := 1) (by norm_num)
    exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (0, 1))
  have h_orth_u_ev : (fun p => inner ℝ (fderiv ℝ X p (1, 0)) (N p)) =ᶠ[nhds p₀] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds h_mem] with p hp
    exact h_orth_u p hp
  have h_orth_v_ev : (fun p => inner ℝ (fderiv ℝ X p (0, 1)) (N p)) =ᶠ[nhds p₀] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds h_mem] with p hp
    exact h_orth_v p hp
  have h_du : ∀ w : ℝ × ℝ,
      inner ℝ (fderiv ℝ (fun p => fderiv ℝ X p (1, 0)) p₀ w) (N p₀) +
        inner ℝ (fderiv ℝ X p₀ (1, 0)) (fderiv ℝ N p₀ w) = 0 := by
    intro w
    have h_fderiv := (h_Xu_diff.hasFDerivAt.inner ℝ hN_diff.hasFDerivAt).congr_of_eventuallyEq h_orth_u_ev.symm
    have h_zero := (hasFDerivAt_const (0 : ℝ) p₀).unique h_fderiv
    have h_app := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L w) h_zero
    simpa [add_comm] using h_app.symm
  have h_dv : ∀ w : ℝ × ℝ,
      inner ℝ (fderiv ℝ (fun p => fderiv ℝ X p (0, 1)) p₀ w) (N p₀) +
        inner ℝ (fderiv ℝ X p₀ (0, 1)) (fderiv ℝ N p₀ w) = 0 := by
    intro w
    have h_fderiv := (h_Xv_diff.hasFDerivAt.inner ℝ hN_diff.hasFDerivAt).congr_of_eventuallyEq h_orth_v_ev.symm
    have h_zero := (hasFDerivAt_const (0 : ℝ) p₀).unique h_fderiv
    have h_app := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L w) h_zero
    simpa [add_comm] using h_app.symm
  -- Symmetry of mixed partials: X_vu = X_uv
  have h_symm : fderiv ℝ (fun p => fderiv ℝ X p (0, 1)) p₀ (1, 0) =
      fderiv ℝ (fun p => fderiv ℝ X p (1, 0)) p₀ (0, 1) := by
    have h_sym := hX_c2.isSymmSndFDerivAt (by norm_num)
    have h1 : fderiv ℝ (fun p => fderiv ℝ X p (0, 1)) p₀ (1, 0) =
        fderiv ℝ (fderiv ℝ X) p₀ (1, 0) (0, 1) := by
      have h_fd : DifferentiableAt ℝ (fderiv ℝ X) p₀ :=
        (hX_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have h_app : fderiv ℝ (fun p => fderiv ℝ X p (0, 1)) p₀ =
          (ContinuousLinearMap.apply ℝ Vec3 (0, 1)).comp (fderiv ℝ (fderiv ℝ X) p₀) :=
        ((ContinuousLinearMap.apply ℝ Vec3 (0, 1)).hasFDerivAt.comp p₀ h_fd.hasFDerivAt).fderiv
      rw [h_app]
      rfl
    have h2 : fderiv ℝ (fun p => fderiv ℝ X p (1, 0)) p₀ (0, 1) =
        fderiv ℝ (fderiv ℝ X) p₀ (0, 1) (1, 0) := by
      have h_fd : DifferentiableAt ℝ (fderiv ℝ X) p₀ :=
        (hX_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have h_app : fderiv ℝ (fun p => fderiv ℝ X p (1, 0)) p₀ =
          (ContinuousLinearMap.apply ℝ Vec3 (1, 0)).comp (fderiv ℝ (fderiv ℝ X) p₀) :=
        ((ContinuousLinearMap.apply ℝ Vec3 (1, 0)).hasFDerivAt.comp p₀ h_fd.hasFDerivAt).fderiv
      rw [h_app]
      rfl
    rw [h1, h2]
    exact h_sym.eq (1, 0) (0, 1)
  have h_lin_uv : (u', v') = u' • (1, 0) + v' • (0, 1) := by ext <;> simp
  have h_expand : inner ℝ (fderiv ℝ X p₀ (u', v')) (fderiv ℝ N p₀ (u', v')) =
      u' ^ 2 * inner ℝ (fderiv ℝ X p₀ (1, 0)) (fderiv ℝ N p₀ (1, 0)) +
      (u' * v') * inner ℝ (fderiv ℝ X p₀ (1, 0)) (fderiv ℝ N p₀ (0, 1)) +
      (u' * v') * inner ℝ (fderiv ℝ X p₀ (0, 1)) (fderiv ℝ N p₀ (1, 0)) +
      v' ^ 2 * inner ℝ (fderiv ℝ X p₀ (0, 1)) (fderiv ℝ N p₀ (0, 1)) := by
    conv_lhs => rw [h_lin_uv]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    ring
  have hL : -inner ℝ (fderiv ℝ X p₀ (1, 0)) (fderiv ℝ N p₀ (1, 0)) =
      inner ℝ (fderiv ℝ (fun p => fderiv ℝ X p (1, 0)) p₀ (1, 0)) (N p₀) := by
    linarith [h_du (1, 0)]
  have hM1 : -inner ℝ (fderiv ℝ X p₀ (1, 0)) (fderiv ℝ N p₀ (0, 1)) =
      inner ℝ (fderiv ℝ (fun p => fderiv ℝ X p (1, 0)) p₀ (0, 1)) (N p₀) := by
    linarith [h_du (0, 1)]
  have hM2 : -inner ℝ (fderiv ℝ X p₀ (0, 1)) (fderiv ℝ N p₀ (1, 0)) =
      inner ℝ (fderiv ℝ (fun p => fderiv ℝ X p (1, 0)) p₀ (0, 1)) (N p₀) := by
    rw [← h_symm]
    linarith [h_dv (1, 0)]
  have hN2 : -inner ℝ (fderiv ℝ X p₀ (0, 1)) (fderiv ℝ N p₀ (0, 1)) =
      inner ℝ (fderiv ℝ (fun p => fderiv ℝ X p (0, 1)) p₀ (0, 1)) (N p₀) := by
    linarith [h_dv (0, 1)]
  have h_neg : inner ℝ γ'' (N p₀) = -inner ℝ (fderiv ℝ X p₀ (u', v')) (fderiv ℝ N p₀ (u', v')) := by
    linarith
  rw [h_neg, h_expand]
  linear_combination u' ^ 2 * hL + (u' * v') * hM1 + (u' * v') * hM2 + v' ^ 2 * hN2

/-- **Meusnier's theorem**: for any unit-speed curve `γ` (`κ = ‖γ''‖`) with principal normal
`n_p = κ⁻¹ • γ''` (when `κ ≠ 0`) and any unit normal vector `N`, the normal curvature
`κ_n = ⟪γ'', N⟫` satisfies `κ * ⟪n_p, N⟫ = κ_n` (`κ cos θ = κ_n`). -/
theorem meusnier_theorem {γ'' N : Vec3} (hκ : ‖γ''‖ ≠ 0) :
    ‖γ''‖ * inner ℝ ((‖γ''‖)⁻¹ • γ'') N = inner ℝ γ'' N := by
  rw [inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  rw [← mul_assoc, mul_inv_cancel₀ hκ, one_mul]

/-- **Meusnier's theorem (radius of curvature form)**:
`R = R_n * |cos θ|`, i.e., `‖γ''‖⁻¹ = |⟪γ'', N⟫|⁻¹ * |⟪‖γ''‖⁻¹ • γ'', N⟫|`. -/
theorem meusnier_radius_of_curvature {γ'' N : Vec3} (hκ : ‖γ''‖ ≠ 0)
    (hκn : inner ℝ γ'' N ≠ 0) :
    ‖γ''‖⁻¹ = |inner ℝ γ'' N|⁻¹ * |inner ℝ ((‖γ''‖)⁻¹ • γ'') N| := by
  have h_meus : ‖γ''‖ * inner ℝ ((‖γ''‖)⁻¹ • γ'') N = inner ℝ γ'' N :=
    meusnier_theorem hκ
  have hκ_pos : 0 < ‖γ''‖ := lt_of_le_of_ne (norm_nonneg _) hκ.symm
  have h_abs : ‖γ''‖ * |inner ℝ ((‖γ''‖)⁻¹ • γ'') N| = |inner ℝ γ'' N| := by
    rw [← h_meus, abs_mul, abs_of_pos hκ_pos]
  have h_abs_pos : 0 < |inner ℝ γ'' N| := abs_pos.mpr hκn
  have hb : |inner ℝ ((‖γ''‖)⁻¹ • γ'') N| ≠ 0 := by
    intro h
    rw [h, mul_zero] at h_abs
    exact h_abs_pos.ne' h_abs.symm
  rw [← h_abs, mul_inv]
  field_simp [hκ, hb]

/-- **Meusnier's osculating sphere theorem**:
for any point `p : Vec3`, unit normal `N` (`‖N‖ = 1`), and curve acceleration `γ'' ≠ 0` with
normal curvature `κ_n = ⟪γ'', N⟫ ≠ 0`, the center of curvature `C = p + ‖γ''‖⁻¹ • (‖γ''‖⁻¹ • γ'')`
lies on the sphere of diameter `R_n = |κ_n|⁻¹` tangent to the surface at `p`, i.e.,
the sphere centered at `p + (2 * κ_n)⁻¹ • N` of radius `|2 * κ_n|⁻¹`. -/
theorem meusnier_osculating_sphere (p : Vec3) {γ'' N : Vec3}
    (hN : ‖N‖ = 1) (hκ : ‖γ''‖ ≠ 0) (hκn : inner ℝ γ'' N ≠ 0) :
    dist (p + ‖γ''‖⁻¹ • ((‖γ''‖)⁻¹ • γ'')) (p + (2 * inner ℝ γ'' N)⁻¹ • N) =
      |2 * inner ℝ γ'' N|⁻¹ := by
  let κ : ℝ := ‖γ''‖
  let n_p : Vec3 := κ⁻¹ • γ''
  let κn : ℝ := inner ℝ γ'' N
  have hκ_pos : 0 < κ := lt_of_le_of_ne (norm_nonneg _) hκ.symm
  have hn_norm : ‖n_p‖ = 1 := by
    simp only [n_p, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hκ_pos]
    exact inv_mul_cancel₀ hκ
  have h_cos : inner ℝ n_p N = κn / κ := by
    have h := meusnier_theorem (N := N) hκ
    rw [eq_div_iff hκ]
    linarith
  have h_diff : (p + κ⁻¹ • n_p) - (p + (2 * κn)⁻¹ • N) = κ⁻¹ • n_p - (2 * κn)⁻¹ • N := by
    abel
  rw [dist_eq_norm, h_diff]
  have h_norm1 : ‖κ⁻¹ • n_p‖ = κ⁻¹ := by
    rw [norm_smul, hn_norm, mul_one, Real.norm_eq_abs, abs_inv, abs_of_pos hκ_pos]
  have h_norm2 : ‖(2 * κn)⁻¹ • N‖ = |2 * κn|⁻¹ := by
    rw [norm_smul, hN, mul_one, Real.norm_eq_abs, abs_inv]
  have h_sq : ‖κ⁻¹ • n_p - (2 * κn)⁻¹ • N‖ ^ 2 = (|2 * κn|⁻¹) ^ 2 := by
    rw [norm_sub_sq_real, h_norm1, h_norm2, real_inner_smul_left, real_inner_smul_right, h_cos]
    field_simp [hκ, hκn]
    rw [div_self hκn, sub_self, zero_add]
  have h_rhs_nonneg : 0 ≤ |2 * κn|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  nlinarith [norm_nonneg (κ⁻¹ • n_p - (2 * κn)⁻¹ • N)]

end MeusnierTheorem
