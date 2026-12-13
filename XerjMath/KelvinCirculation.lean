module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace KelvinCirculation

open scoped Interval

/-- 3D Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Circulation `Γ(t) = ∫ s in 0..1, ⟪u(t, γ(t, s)), ∂_s γ(t, s)⟫` of a velocity field `u`
around a loop `γ(t, ·)`. -/
noncomputable def circulation (u : ℝ → E3 → E3) (γ : ℝ → ℝ → E3) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, @inner ℝ E3 _ (u t (γ t s)) (deriv (fun σ => γ t σ) s)

/-- Gradient of a scalar potential `Φ : E3 → ℝ` at `x`, characterized by
`⟪grad Φ x, h⟫ = fderiv ℝ Φ x h`. -/
noncomputable def grad (Φ : E3 → ℝ) (x : E3) : E3 :=
  (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ Φ x)

private lemma inner_grad (Φ : E3 → ℝ) (x h : E3) :
    @inner ℝ E3 _ (grad Φ x) h = fderiv ℝ Φ x h := by
  simp [grad, InnerProductSpace.toDual_symm_apply]

/-- Material derivative chain rule along an advected trajectory `∂_t γ(t, s) = u(t, γ(t, s))`:
`d/dt u(t, γ(t, s)) = ∂_t u(t, γ(t, s)) + (fderiv ℝ (u t) (γ t s)) (u t (γ t s))`. -/
theorem material_deriv_eq {u : ℝ → E3 → E3} {γ : ℝ → ℝ → E3}
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hγ : ∀ t s, DifferentiableAt ℝ (fun τ => γ τ s) t)
    (hadv : ∀ t s, deriv (fun τ => γ τ s) t = u t (γ t s))
    (t s : ℝ) :
    deriv (fun τ => u τ (γ τ s)) t =
      deriv (fun τ => u τ (γ t s)) t + fderiv ℝ (u t) (γ t s) (u t (γ t s)) := by
  have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (t, γ t s) :=
    (hu.differentiable (by norm_num)).differentiableAt
  have hpair : HasDerivAt (fun τ => (τ, γ τ s)) (1, u t (γ t s)) t := by
    refine HasDerivAt.prodMk (hasDerivAt_id t) ?_
    rw [← hadv t s]
    exact (hγ t s).hasDerivAt
  have hcomp : HasDerivAt (fun τ => u τ (γ τ s))
      (fderiv ℝ (Function.uncurry u) (t, γ t s) (1, u t (γ t s))) t := by
    simpa [Function.comp_def] using hu_diff.hasFDerivAt.comp_hasDerivAt t hpair
  have h1 : HasDerivAt (fun τ => u τ (γ t s))
      (fderiv ℝ (Function.uncurry u) (t, γ t s) (1, 0)) t := by
    simpa [Function.comp_def] using hu_diff.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t (γ t s)))
  have h2 : HasFDerivAt (fun x => u t x)
      ((fderiv ℝ (Function.uncurry u) (t, γ t s)).comp
        (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ E3)))
      (γ t s) := by
    simpa [Function.comp_def] using hu_diff.hasFDerivAt.comp (γ t s)
      ((hasFDerivAt_const t (γ t s)).prodMk (hasFDerivAt_id (γ t s)))
  rw [hcomp.deriv, h1.deriv, h2.fderiv]
  simp
  rw [← map_add]
  congr 1
  ext <;> simp

private lemma deriv_gamma_s_contDiff {γ : ℝ → ℝ → E3} (hγ : ContDiff ℝ 2 (Function.uncurry γ)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => deriv (fun σ => γ p.1 σ) p.2) := by
  have hderiv : (fun p : ℝ × ℝ => deriv (fun σ => γ p.1 σ) p.2) =
      fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry γ) p (0, 1) := by
    funext p
    have hdiff : DifferentiableAt ℝ (Function.uncurry γ) p :=
      (hγ.differentiable (by norm_num)).differentiableAt
    have h : HasDerivAt (fun σ => γ p.1 σ) (fderiv ℝ (Function.uncurry γ) p (0, 1)) p.2 := by
      simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt p.2
        (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
    exact h.deriv
  rw [hderiv]
  exact (hγ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma mixed_partial_gamma {γ : ℝ → ℝ → E3} (hγ : ContDiff ℝ 2 (Function.uncurry γ))
    (t s : ℝ) :
    deriv (fun τ => deriv (fun σ => γ τ σ) s) t =
      deriv (fun σ => deriv (fun τ => γ τ σ) t) s := by
  have hsymm : fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry γ) p (0, 1)) (t, s) (1, 0) =
      fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry γ) p (1, 0)) (t, s) (0, 1) := by
    have hs := hγ.contDiffAt.isSymmSndFDerivAt (x := (t, s)) (by norm_num)
    have h1 := hs.eq (1, 0) (0, 1)
    have hf : ∀ v : ℝ × ℝ,
        fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry γ) p v) (t, s) =
          (fderiv ℝ (fderiv ℝ (Function.uncurry γ)) (t, s)).flip v := by
      intro v
      have hd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry γ)) (t, s) :=
        ((hγ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
      refine ContinuousLinearMap.ext fun w => ?_
      have hfl := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v (t, s))).fderiv
      simp only [ContinuousLinearMap.comp_zero, zero_add] at hfl
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] E3 => L w) hfl
    rw [hf (0, 1), hf (1, 0)]
    simpa [ContinuousLinearMap.flip_apply] using h1
  have hL : deriv (fun τ => deriv (fun σ => γ τ σ) s) t =
      fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry γ) p (0, 1)) (t, s) (1, 0) := by
    have heq : (fun τ => deriv (fun σ => γ τ σ) s) =
        fun τ => fderiv ℝ (Function.uncurry γ) (τ, s) (0, 1) := by
      funext τ
      have hd : DifferentiableAt ℝ (Function.uncurry γ) (τ, s) :=
        (hγ.differentiable (by norm_num)).differentiableAt
      have h : HasDerivAt (fun σ => γ τ σ) (fderiv ℝ (Function.uncurry γ) (τ, s) (0, 1)) s := by
        simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt s
          (HasDerivAt.prodMk (hasDerivAt_const s τ) (hasDerivAt_id s))
      exact h.deriv
    rw [heq]
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry γ) p (0, 1)) (t, s) :=
      (((hγ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        (by norm_num)).differentiableAt
    have h : HasDerivAt (fun τ => fderiv ℝ (Function.uncurry γ) (τ, s) (0, 1))
        (fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry γ) p (0, 1)) (t, s) (1, 0)) t := by
      simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t s))
    exact h.deriv
  have hR : deriv (fun σ => deriv (fun τ => γ τ σ) t) s =
      fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry γ) p (1, 0)) (t, s) (0, 1) := by
    have heq : (fun σ => deriv (fun τ => γ τ σ) t) =
        fun σ => fderiv ℝ (Function.uncurry γ) (t, σ) (1, 0) := by
      funext σ
      have hd : DifferentiableAt ℝ (Function.uncurry γ) (t, σ) :=
        (hγ.differentiable (by norm_num)).differentiableAt
      have h : HasDerivAt (fun τ => γ τ σ) (fderiv ℝ (Function.uncurry γ) (t, σ) (1, 0)) t := by
        simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt t
          (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t σ))
      exact h.deriv
    rw [heq]
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry γ) p (1, 0)) (t, s) :=
      (((hγ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        (by norm_num)).differentiableAt
    have h : HasDerivAt (fun σ => fderiv ℝ (Function.uncurry γ) (t, σ) (1, 0))
        (fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry γ) p (1, 0)) (t, s) (0, 1)) s := by
      simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt s
        (HasDerivAt.prodMk (hasDerivAt_const s t) (hasDerivAt_id s))
    exact h.deriv
  rw [hL, hR, hsymm]

/-- **Kelvin's circulation theorem**:
For a `C²` 1-parameter family of closed material loops `γ` advected by a `C¹` velocity field `u`
obeying the barotropic Euler equation `∂_t u + (u · ∇) u = -∇Φ`, the circulation `Γ(t)`
has zero time derivative (`HasDerivAt (circulation u γ) 0 t`) and is conserved (`Γ(t) = Γ(0)`). -/
theorem kelvin_circulation {u : ℝ → E3 → E3} {γ : ℝ → ℝ → E3} {Φ : ℝ → E3 → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hγ : ContDiff ℝ 2 (Function.uncurry γ))
    (hΦ : ∀ t, Differentiable ℝ (Φ t))
    (hclosed : ∀ t, γ t 0 = γ t 1)
    (hadv : ∀ t s, deriv (fun τ => γ τ s) t = u t (γ t s))
    (hEuler : ∀ t s,
      deriv (fun τ => u τ (γ t s)) t + fderiv ℝ (u t) (γ t s) (u t (γ t s)) =
        -grad (Φ t) (γ t s)) :
    (∀ t, HasDerivAt (circulation u γ) 0 t) ∧
      (∀ t, circulation u γ t = circulation u γ 0) := by
  have hγ1 : ContDiff ℝ 1 (Function.uncurry γ) := hγ.of_le (by norm_num)
  have hv_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 (γ p.1 p.2)) :=
    hu.comp (contDiff_fst.prodMk hγ1)
  have hw_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ => deriv (fun σ => γ p.1 σ) p.2) :=
    deriv_gamma_s_contDiff hγ
  have hF_cd : ContDiff ℝ 1
      (fun p : ℝ × ℝ => @inner ℝ E3 _ (u p.1 (γ p.1 p.2)) (deriv (fun σ => γ p.1 σ) p.2)) :=
    ContDiff.inner ℝ hv_cd hw_cd
  have hderiv : ∀ t, HasDerivAt (circulation u γ) 0 t := by
    intro t
    have hF_on : ContDiffOn ℝ 1
        (Function.uncurry fun τ s =>
          @inner ℝ E3 _ (u τ (γ τ s)) (deriv (fun σ => γ τ σ) s))
        (Set.univ ×ˢ [[(0 : ℝ), 1]]) :=
      hF_cd.contDiffOn
    have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 1) (x₀ := t) Filter.univ_mem hF_on
    have hderiv_int : HasDerivAt (circulation u γ)
        (∫ s in (0 : ℝ)..1,
          deriv (fun τ => @inner ℝ E3 _ (u τ (γ τ s)) (deriv (fun σ => γ τ σ) s)) t) t := by
      have h := hfderiv.hasDerivAt
      have heq_fderiv : (fun s => fderiv ℝ (fun x => @inner ℝ E3 _ (u x (γ x s))
          (deriv (fun σ => γ x σ) s)) t) =
          fun s => (fderiv ℝ (fun p' : ℝ × ℝ => @inner ℝ E3 _ (u p'.1 (γ p'.1 p'.2))
            (deriv (fun σ' => γ p'.1 σ') p'.2)) (t, s)).comp
            (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ ℝ) 0) := by
        funext s
        have hd : DifferentiableAt ℝ (fun p' : ℝ × ℝ =>
            @inner ℝ E3 _ (u p'.1 (γ p'.1 p'.2)) (deriv (fun σ' => γ p'.1 σ') p'.2)) (t, s) :=
          (hF_cd.differentiable (by norm_num)).differentiableAt
        have hcomp : HasFDerivAt (fun x => @inner ℝ E3 _ (u x (γ x s))
            (deriv (fun σ => γ x σ) s))
            ((fderiv ℝ (fun p' : ℝ × ℝ => @inner ℝ E3 _ (u p'.1 (γ p'.1 p'.2))
              (deriv (fun σ' => γ p'.1 σ') p'.2)) (t, s)).comp
              (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ ℝ) 0)) t := by
          simpa [Function.comp_def] using hd.hasFDerivAt.comp t
            ((hasFDerivAt_id t).prodMk (hasFDerivAt_const s t))
        exact hcomp.fderiv
      have hcont_fderiv : Continuous (fun s =>
          fderiv ℝ (fun x => @inner ℝ E3 _ (u x (γ x s)) (deriv (fun σ => γ x σ) s)) t) := by
        rw [heq_fderiv]
        have hcd0 : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun p' : ℝ × ℝ =>
            @inner ℝ E3 _ (u p'.1 (γ p'.1 p'.2)) (deriv (fun σ' => γ p'.1 σ') p'.2)) p) :=
          (hF_cd.fderiv_right (m := 0) le_rfl).continuous
        exact (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
          (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ ℝ) 0)
          |>.continuous.comp (hcd0.comp (continuous_const.prodMk continuous_id))
      have happly := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
        (hcont_fderiv.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      have hval : (fun s => (fderiv ℝ (fun x => @inner ℝ E3 _ (u x (γ x s))
          (deriv (fun σ => γ x σ) s)) t) 1) =
          fun s => deriv (fun τ => @inner ℝ E3 _ (u τ (γ τ s))
            (deriv (fun σ => γ τ σ) s)) t := by
        funext s
        have hd : DifferentiableAt ℝ (fun x => @inner ℝ E3 _ (u x (γ x s))
            (deriv (fun σ => γ x σ) s)) t := by
          have hd0 : DifferentiableAt ℝ (fun p' : ℝ × ℝ =>
              @inner ℝ E3 _ (u p'.1 (γ p'.1 p'.2)) (deriv (fun σ' => γ p'.1 σ') p'.2)) (t, s) :=
            (hF_cd.differentiable (by norm_num)).differentiableAt
          exact (hd0.comp t ((differentiableAt_id).prodMk (differentiableAt_const s)))
        exact hd.hasFDerivAt.hasDerivAt.deriv.symm
      change HasDerivAt (circulation u γ)
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
          (∫ s in (0 : ℝ)..1, fderiv ℝ (fun x => @inner ℝ E3 _ (u x (γ x s))
            (deriv (fun σ => γ x σ) s)) t)) t at h
      rw [← happly] at h
      simpa [ContinuousLinearMap.apply_apply, hval] using h
    have hint_zero :
        (∫ s in (0 : ℝ)..1,
          deriv (fun τ => @inner ℝ E3 _ (u τ (γ τ s)) (deriv (fun σ => γ τ σ) s)) t) = 0 := by
      have hintegrand : ∀ s,
          deriv (fun τ => @inner ℝ E3 _ (u τ (γ τ s)) (deriv (fun σ => γ τ σ) s)) t =
            deriv (fun σ => (1 / 2 : ℝ) * ‖u t (γ t σ)‖ ^ 2 - Φ t (γ t σ)) s := by
        intro s
        have hv_t : DifferentiableAt ℝ (fun τ => u τ (γ τ s)) t :=
          ((hv_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)).differentiableAt
        have hw_t : DifferentiableAt ℝ (fun τ => deriv (fun σ => γ τ σ) s) t :=
          ((hw_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)).differentiableAt
        have hv_s : DifferentiableAt ℝ (fun σ => u t (γ t σ)) s :=
          ((hv_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)).differentiableAt
        have hγ_s : DifferentiableAt ℝ (fun σ => γ t σ) s :=
          ((hγ1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)).differentiableAt
        have hLHS :
            deriv (fun τ => @inner ℝ E3 _ (u τ (γ τ s)) (deriv (fun σ => γ τ σ) s)) t =
              @inner ℝ E3 _ (deriv (fun τ => u τ (γ τ s)) t) (deriv (fun σ => γ t σ) s) +
                @inner ℝ E3 _ (u t (γ t s)) (deriv (fun τ => deriv (fun σ => γ τ σ) s) t) := by
          rw [(hv_t.hasDerivAt.inner ℝ hw_t.hasDerivAt).deriv, add_comm]
        have hmat : deriv (fun τ => u τ (γ τ s)) t = -grad (Φ t) (γ t s) := by
          have hγ_t : ∀ τ σ, DifferentiableAt ℝ (fun τ' => γ τ' σ) τ := fun τ σ =>
            ((hγ1.differentiable (by norm_num)).differentiableAt.comp τ
              (differentiableAt_id.prodMk (differentiableAt_const σ)))
          rw [material_deriv_eq hu hγ_t hadv t s, hEuler t s]
        have hmix : deriv (fun τ => deriv (fun σ => γ τ σ) s) t =
            deriv (fun σ => u t (γ t σ)) s := by
          rw [mixed_partial_gamma hγ t s]
          congr 1
          funext σ
          exact hadv t σ
        have hnorm_s : HasDerivAt (fun σ => (1 / 2 : ℝ) * ‖u t (γ t σ)‖ ^ 2)
            (@inner ℝ E3 _ (u t (γ t s)) (deriv (fun σ => u t (γ t σ)) s)) s := by
          have hsq : HasDerivAt (fun σ => ‖u t (γ t σ)‖ ^ 2)
              (@inner ℝ E3 _ (u t (γ t s)) (deriv (fun σ => u t (γ t σ)) s) +
                @inner ℝ E3 _ (deriv (fun σ => u t (γ t σ)) s) (u t (γ t s))) s := by
            simpa [real_inner_self_eq_norm_sq] using
              (hv_s.hasDerivAt.inner ℝ hv_s.hasDerivAt)
          convert hsq.const_mul (1 / 2 : ℝ) using 1
          rw [real_inner_comm]
          ring
        have hPhi_s : HasDerivAt (fun σ => Φ t (γ t σ))
            (fderiv ℝ (Φ t) (γ t s) (deriv (fun σ => γ t σ) s)) s :=
          (hΦ t (γ t s)).hasFDerivAt.comp_hasDerivAt s hγ_s.hasDerivAt
        have hRHS :
            deriv (fun σ => (1 / 2 : ℝ) * ‖u t (γ t σ)‖ ^ 2 - Φ t (γ t σ)) s =
              @inner ℝ E3 _ (u t (γ t s)) (deriv (fun σ => u t (γ t σ)) s) -
                fderiv ℝ (Φ t) (γ t s) (deriv (fun σ => γ t σ) s) :=
          (hnorm_s.sub hPhi_s).deriv
        rw [hLHS, hmat, hmix, hRHS, inner_neg_left, inner_grad]
        ring
      simp_rw [hintegrand]
      have hftc :
          ∫ s in (0 : ℝ)..1,
            deriv (fun σ => (1 / 2 : ℝ) * ‖u t (γ t σ)‖ ^ 2 - Φ t (γ t σ)) s =
          ((1 / 2 : ℝ) * ‖u t (γ t 1)‖ ^ 2 - Φ t (γ t 1)) -
            ((1 / 2 : ℝ) * ‖u t (γ t 0)‖ ^ 2 - Φ t (γ t 0)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun σ => (1 / 2 : ℝ) * ‖u t (γ t σ)‖ ^ 2 - Φ t (γ t σ))
          (f' := fun σ => deriv (fun σ' => (1 / 2 : ℝ) * ‖u t (γ t σ')‖ ^ 2 - Φ t (γ t σ')) σ)
          ?_ ?_
        · intro s _
          have hv_s : DifferentiableAt ℝ (fun σ => u t (γ t σ)) s :=
            ((hv_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)).differentiableAt
          have hγ_s : DifferentiableAt ℝ (fun σ => γ t σ) s :=
            ((hγ1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)).differentiableAt
          have hnorm_s : HasDerivAt (fun σ => (1 / 2 : ℝ) * ‖u t (γ t σ)‖ ^ 2)
              (@inner ℝ E3 _ (u t (γ t s)) (deriv (fun σ => u t (γ t σ)) s)) s := by
            have hsq := hv_s.hasDerivAt.inner ℝ hv_s.hasDerivAt
            have hsq' : HasDerivAt (fun σ => ‖u t (γ t σ)‖ ^ 2)
                (@inner ℝ E3 _ (u t (γ t s)) (deriv (fun σ => u t (γ t σ)) s) +
                  @inner ℝ E3 _ (deriv (fun σ => u t (γ t σ)) s) (u t (γ t s))) s := by
              simpa [real_inner_self_eq_norm_sq] using hsq
            convert hsq'.const_mul (1 / 2 : ℝ) using 1
            rw [real_inner_comm]
            ring
          have hPhi_s : HasDerivAt (fun σ => Φ t (γ t σ))
              (fderiv ℝ (Φ t) (γ t s) (deriv (fun σ => γ t σ) s)) s :=
            (hΦ t (γ t s)).hasFDerivAt.comp_hasDerivAt s hγ_s.hasDerivAt
          have hd := hnorm_s.sub hPhi_s
          exact hd.differentiableAt.hasDerivAt
        · have hcont : Continuous
              (fun σ => deriv (fun τ => @inner ℝ E3 _ (u τ (γ τ σ)) (deriv (fun σ' => γ τ σ') σ)) t) := by
            have hF1 : ContDiff ℝ 0 (fun p : ℝ × ℝ =>
                fderiv ℝ (fun p' : ℝ × ℝ => @inner ℝ E3 _ (u p'.1 (γ p'.1 p'.2))
                  (deriv (fun σ' => γ p'.1 σ') p'.2)) p (1, 0)) :=
              (hF_cd.fderiv_right (m := 0) le_rfl).clm_apply contDiff_const
            have heq : (fun σ => deriv (fun τ => @inner ℝ E3 _ (u τ (γ τ σ))
                (deriv (fun σ' => γ τ σ') σ)) t) =
                fun σ => fderiv ℝ (fun p' : ℝ × ℝ => @inner ℝ E3 _ (u p'.1 (γ p'.1 p'.2))
                  (deriv (fun σ' => γ p'.1 σ') p'.2)) (t, σ) (1, 0) := by
              funext σ
              have hd : DifferentiableAt ℝ (fun p' : ℝ × ℝ =>
                  @inner ℝ E3 _ (u p'.1 (γ p'.1 p'.2)) (deriv (fun σ' => γ p'.1 σ') p'.2)) (t, σ) :=
                (hF_cd.differentiable (by norm_num)).differentiableAt
              have h := hd.hasFDerivAt.comp_hasDerivAt t
                (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t σ))
              exact h.deriv
            rw [heq]
            exact hF1.continuous.comp (continuous_const.prodMk continuous_id)
          have hint_eq : (fun σ => deriv (fun σ' => (1 / 2 : ℝ) * ‖u t (γ t σ')‖ ^ 2 - Φ t (γ t σ')) σ) =
              (fun σ => deriv (fun τ => @inner ℝ E3 _ (u τ (γ τ σ)) (deriv (fun σ' => γ τ σ') σ)) t) := by
            ext σ
            exact (hintegrand σ).symm
          rw [hint_eq]
          exact hcont.intervalIntegrable 0 1
      rw [hftc, hclosed t, sub_self]
    rwa [hint_zero] at hderiv_int
  exact ⟨hderiv, fun t => is_const_of_deriv_eq_zero (fun τ => (hderiv τ).differentiableAt)
    (fun τ => (hderiv τ).deriv) t 0⟩

end KelvinCirculation
