module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Saint-Venant's compatibility theorem

This file formalizes Saint-Venant's compatibility theorem (`Q3699212` in the Xerj Math
observatory) on `Fin n → ℝ`:

1. **Necessity**: if `u : (Fin n → ℝ) → Fin n → ℝ` is `C^3`, then its linearized strain tensor
   `E_{ij} = (1/2)(∂_i u_j + ∂_j u_i)` is symmetric and satisfies the Saint-Venant compatibility
   equations:
   `∂_k ∂_l E_{ij} + ∂_i ∂_j E_{kl} = ∂_k ∂_j E_{il} + ∂_i ∂_l E_{kj}`.
2. **Sufficiency**: if `E : (Fin n → ℝ) → Fin n → Fin n → ℝ` is `C^2` and satisfies the
   Saint-Venant compatibility equations, then via the Cesaro line-integral / Poincaré lemma
   construction of the rotation tensor `ω_{ij}` and displacement field `u_i`, there exists a
   `C^2` displacement field `u` such that `strainTensor u = E`.
3. **Full equivalence (`saint_venant`)**: for a `C^3` symmetric matrix field `E`, `IsCompatible E`
   if and only if `E = strainTensor u` for some `C^3` displacement field `u`.

## Main definitions and results

* `SaintVenant.partialDeriv`: `fderiv ℝ f x (Pi.single i 1)`.
* `SaintVenant.strainTensor`: `(1/2) * (∂_i u_j + ∂_j u_i)`.
* `SaintVenant.IsCompatible`: symmetry and the Saint-Venant compatibility PDE.
* `SaintVenant.isCompatible_strainTensor`: necessity.
* `SaintVenant.exists_displacement_of_isCompatible`: sufficiency for `C^2` fields.
* `SaintVenant.saint_venant`: full `iff` for `C^3` fields.
-/

public section

open MeasureTheory Set Filter

namespace SaintVenant

/-- The `i`-th partial derivative of `f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- The linearized strain tensor `E_{ij} = (1/2) * (∂_i u_j + ∂_j u_i)` of a displacement
field `u : (Fin n → ℝ) → Fin n → ℝ`. -/
noncomputable def strainTensor {n : ℕ} (u : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * (partialDeriv i (fun y => u y j) x + partialDeriv j (fun y => u y i) x)

/-- The Saint-Venant compatibility conditions for a matrix field `E`: symmetry `E_{ij} = E_{ji}`
and the compatibility PDE `∂_k ∂_l E_{ij} + ∂_i ∂_j E_{kl} = ∂_k ∂_j E_{il} + ∂_i ∂_l E_{kj}`. -/
def IsCompatible {n : ℕ} (E : (Fin n → ℝ) → Fin n → Fin n → ℝ) : Prop :=
  (∀ x i j, E x i j = E x j i) ∧
    (∀ x i j k l,
      partialDeriv k (partialDeriv l (fun y => E y i j)) x +
        partialDeriv i (partialDeriv j (fun y => E y k l)) x =
      partialDeriv k (partialDeriv j (fun y => E y i l)) x +
        partialDeriv i (partialDeriv l (fun y => E y k j)) x)

private lemma partialDeriv_add {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  unfold partialDeriv
  have h : fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  rw [h, add_apply]

private lemma partialDeriv_sub {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  unfold partialDeriv
  have h : fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [h, sub_apply]

private lemma partialDeriv_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
  unfold partialDeriv
  have h : fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x :=
    (hf.hasFDerivAt.const_mul c).fderiv
  rw [h, smul_apply, smul_eq_mul]

private lemma partialDeriv_contDiff {n : ℕ} (i : Fin n) {m k} (hmk : m + 1 ≤ k)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ k f) : ContDiff ℝ m (partialDeriv i f) := by
  unfold partialDeriv
  have h1 : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right hmk
  exact h1.clm_apply contDiff_const

private lemma partialDeriv_comm {n : ℕ} (i j : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hsymm := hf.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)
  have h_eq : ∀ a b : Fin n,
      partialDeriv a (partialDeriv b f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    unfold partialDeriv
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [fderiv_clm_apply hdiff (differentiableAt_const _), fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  rw [h_eq i j, h_eq j i, hsymm]

private lemma partialDeriv_three_swap_13 {n : ℕ} (k l i : Fin n) {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : ContDiff ℝ 3 f) :
    partialDeriv k (partialDeriv l (partialDeriv i f)) x =
      partialDeriv i (partialDeriv l (partialDeriv k f)) x := by
  have h_congr : ∀ a b c : Fin n,
      partialDeriv a (partialDeriv b (partialDeriv c f)) x =
        partialDeriv a (partialDeriv c (partialDeriv b f)) x := by
    intro a b c
    have h_eq : partialDeriv b (partialDeriv c f) = partialDeriv c (partialDeriv b f) :=
      funext fun y => partialDeriv_comm b c (hf.contDiffAt.of_le (by norm_num))
    rw [show partialDeriv a (partialDeriv b (partialDeriv c f)) x =
      partialDeriv a (partialDeriv c (partialDeriv b f)) x by rw [h_eq]]
  calc partialDeriv k (partialDeriv l (partialDeriv i f)) x
      = partialDeriv k (partialDeriv i (partialDeriv l f)) x := h_congr k l i
    _ = partialDeriv i (partialDeriv k (partialDeriv l f)) x :=
        partialDeriv_comm k i ((partialDeriv_contDiff l (m := 2) (by norm_num) hf).contDiffAt)
    _ = partialDeriv i (partialDeriv l (partialDeriv k f)) x := h_congr i k l

/-- **Necessity**: the linearized strain tensor of any `C^3` displacement field satisfies the
Saint-Venant compatibility equations. -/
theorem isCompatible_strainTensor {n : ℕ} {u : (Fin n → ℝ) → Fin n → ℝ}
    (hu : ∀ i, ContDiff ℝ 3 (fun y => u y i)) :
    IsCompatible (strainTensor u) := by
  refine ⟨fun x i j => by simp [strainTensor, add_comm], fun x i j k l => ?_⟩
  have h_expand : ∀ a b c d : Fin n,
      partialDeriv a (partialDeriv b (fun y => strainTensor u y c d)) x =
        (1 / 2 : ℝ) * (partialDeriv a (partialDeriv b (partialDeriv c (fun y => u y d))) x +
          partialDeriv a (partialDeriv b (partialDeriv d (fun y => u y c))) x) := by
    intro a b c d
    have h_sum_eq : partialDeriv b (fun y => strainTensor u y c d) =
        fun y => (1 / 2 : ℝ) * (partialDeriv b (partialDeriv c (fun z => u z d)) y +
          partialDeriv b (partialDeriv d (fun z => u z c)) y) := by
      ext y
      have hdiff_c : DifferentiableAt ℝ (partialDeriv c (fun z => u z d)) y :=
        (partialDeriv_contDiff c (m := 2) (by norm_num) (hu d)).differentiable (by norm_num) y
      have hdiff_d : DifferentiableAt ℝ (partialDeriv d (fun z => u z c)) y :=
        (partialDeriv_contDiff d (m := 2) (by norm_num) (hu c)).differentiable (by norm_num) y
      have hdiff_sum : DifferentiableAt ℝ
          (fun y => partialDeriv c (fun z => u z d) y + partialDeriv d (fun z => u z c) y) y :=
        hdiff_c.add hdiff_d
      dsimp only [strainTensor]
      rw [partialDeriv_const_mul b (1 / 2) hdiff_sum, partialDeriv_add b hdiff_c hdiff_d]
    have hdiff_bc := (partialDeriv_contDiff b (m := 1) (by norm_num)
      (partialDeriv_contDiff c (m := 2) (by norm_num) (hu d))).differentiable (by norm_num) x
    have hdiff_bd := (partialDeriv_contDiff b (m := 1) (by norm_num)
      (partialDeriv_contDiff d (m := 2) (by norm_num) (hu c))).differentiable (by norm_num) x
    have hdiff_sum2 : DifferentiableAt ℝ
        (fun y => partialDeriv b (partialDeriv c (fun z => u z d)) y +
          partialDeriv b (partialDeriv d (fun z => u z c)) y) x := hdiff_bc.add hdiff_bd
    rw [h_sum_eq, partialDeriv_const_mul a (1 / 2) hdiff_sum2, partialDeriv_add a hdiff_bc hdiff_bd]
  rw [h_expand k l i j, h_expand i j k l, h_expand k j i l, h_expand i l k j]
  have h1 : partialDeriv k (partialDeriv l (partialDeriv i (fun y => u y j))) x =
      partialDeriv i (partialDeriv l (partialDeriv k (fun y => u y j))) x :=
    partialDeriv_three_swap_13 k l i (hu j)
  have h2 : partialDeriv k (partialDeriv l (partialDeriv j (fun y => u y i))) x =
      partialDeriv k (partialDeriv j (partialDeriv l (fun y => u y i))) x := by
    have h_eq : partialDeriv l (partialDeriv j (fun y => u y i)) =
        partialDeriv j (partialDeriv l (fun y => u y i)) :=
      funext fun y => partialDeriv_comm l j ((hu i).contDiffAt.of_le (by norm_num))
    rw [h_eq]
  have h3 : partialDeriv i (partialDeriv j (partialDeriv k (fun y => u y l))) x =
      partialDeriv k (partialDeriv j (partialDeriv i (fun y => u y l))) x :=
    partialDeriv_three_swap_13 i j k (hu l)
  have h4 : partialDeriv i (partialDeriv j (partialDeriv l (fun y => u y k))) x =
      partialDeriv i (partialDeriv l (partialDeriv j (fun y => u y k))) x := by
    have h_eq : partialDeriv j (partialDeriv l (fun y => u y k)) =
        partialDeriv l (partialDeriv j (fun y => u y k)) :=
      funext fun y => partialDeriv_comm j l ((hu k).contDiffAt.of_le (by norm_num))
    rw [h_eq]
  linarith

section PoincareLemma

/-- **1D Poincaré lemma on `Fin n → ℝ`**:
If `C : (Fin n → ℝ) → Fin n → ℝ` is `C^m` (`m ≥ 1`) and closed (`∂_l C_k = ∂_k C_l`),
then `φ(x) = ∫ t in 0..1, ∑ k, C (t • x) k * x k` is `C^m` and satisfies `∂_l φ x = C x l`. -/
private lemma poincare_closed_one_form {n : ℕ} {m : ℕ∞} (hm : 1 ≤ m)
    {C : (Fin n → ℝ) → Fin n → ℝ}
    (hC_cont : ∀ k, ContDiff ℝ m (fun x => C x k))
    (hC_closed : ∀ x k l, partialDeriv l (fun y => C y k) x = partialDeriv k (fun y => C y l) x) :
    let φ : (Fin n → ℝ) → ℝ := fun x => ∫ t in (0 : ℝ)..1, ∑ k, C (t • x) k * x k
    (ContDiff ℝ (m + 1 : ℕ∞) φ) ∧ (∀ x l, partialDeriv l φ x = C x l) := by
  intro φ
  let F : (Fin n → ℝ) → ℝ → ℝ := fun x t => ∑ k, C (t • x) k * x k
  have hm' : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hm
  have hF_contDiff : ContDiff ℝ m F.uncurry := by
    change ContDiff ℝ m (fun p : (Fin n → ℝ) × ℝ => ∑ k, C (p.2 • p.1) k * p.1 k)
    refine ContDiff.sum fun k _ => ?_
    refine ((hC_cont k).comp (contDiff_snd.smul contDiff_fst)).mul ?_
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).contDiff.comp contDiff_fst
  have h_diff1 : ContDiff ℝ 1 φ := by
    have h_on : ContDiffOn ℝ 1 (fun x => ∫ t in (0 : ℝ)..1, F x t) univ :=
      ContDiffOn.parametric_intervalIntegral isOpen_univ ((hF_contDiff.of_le hm').contDiffOn)
    simpa [φ, F] using contDiffOn_univ.1 h_on
  have h_partial_eq : ∀ x l, partialDeriv l φ x = C x l := by
    intro x l
    have h_fderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := F) (x₀ := x) Filter.univ_mem (a := (0 : ℝ)) (b := 1)
      ((hF_contDiff.of_le hm').contDiffOn)
    have h_partial : partialDeriv l φ x =
        ∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => F y t) x (Pi.single l 1) := by
      unfold partialDeriv
      rw [h_fderiv.fderiv, ContinuousLinearMap.intervalIntegral_apply]
      have h_cont : ContinuousOn (fun t => fderiv ℝ (fun y => F y t) x) (uIcc 0 1) := by
        have hF1 : ContDiff ℝ 1 F.uncurry := hF_contDiff.of_le hm'
        have h_deriv_cont : Continuous (fun p : (Fin n → ℝ) × ℝ =>
            fderiv ℝ (fun y => F y p.2) p.1) := by
          -- fderiv wrt first variable of C^1 uncurried map is continuous
          have h_fderiv_uncurry : Continuous (fderiv ℝ F.uncurry) :=
            (hF1.continuous_fderiv (by norm_num))
          have h_eq : (fun p : (Fin n → ℝ) × ℝ => fderiv ℝ (fun y => F y p.2) p.1) =
              fun p => (fderiv ℝ F.uncurry p).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) := by
            funext p
            have hd := (hF1.differentiable (by norm_num) p).hasFDerivAt
            have hinl : HasFDerivAt (fun y : Fin n → ℝ => (y, p.2))
                (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) p.1 :=
              (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
            exact (hd.comp p.1 hinl).fderiv
          rw [h_eq]
          exact ((ContinuousLinearMap.compL ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ) ℝ).flip
            (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)).continuous.comp h_fderiv_uncurry
        exact (h_deriv_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      exact h_cont.intervalIntegrable
    rw [h_partial]
    -- Compute fderiv ℝ (fun y => F y t) x (Pi.single l 1) = ∑ k, t * ∂_l C_k(tx) * x k + C_l(tx)
    have h_integrand : (fun t : ℝ => fderiv ℝ (fun y => F y t) x (Pi.single l 1)) =
        fun t => t * (∑ k, partialDeriv l (fun z => C z k) (t • x) * x k) + C (t • x) l := by
      ext t
      have hF_diff : ∀ k, DifferentiableAt ℝ (fun y => C (t • y) k * y k) x := fun k =>
        (((hC_cont k).of_le hm' : ContDiff ℝ 1 _).differentiable (by norm_num) (t • x) |>.comp x
          (differentiableAt_id.const_smul t)).mul
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).differentiableAt)
      have h_sum_fderiv : fderiv ℝ (fun y => F y t) x (Pi.single l 1) =
          ∑ k, fderiv ℝ (fun y => C (t • y) k * y k) x (Pi.single l 1) := by
        have h_sum_hd : HasFDerivAt (fun y => F y t)
            (∑ k, fderiv ℝ (fun y => C (t • y) k * y k) x) x :=
          HasFDerivAt.fun_sum fun k _ => (hF_diff k).hasFDerivAt
        rw [h_sum_hd.fderiv, sum_apply]
      rw [h_sum_fderiv]
      have h_term : ∀ k : Fin n,
          fderiv ℝ (fun y => C (t • y) k * y k) x (Pi.single l 1) =
            t * (partialDeriv l (fun z => C z k) (t • x) * x k) +
              (if k = l then C (t • x) l else 0) := by
        intro k
        have hd1 : HasFDerivAt (fun y => C (t • y) k)
            ((fderiv ℝ (fun z => C z k) (t • x)).comp (t • ContinuousLinearMap.id ℝ (Fin n → ℝ))) x :=
          (((hC_cont k).of_le hm' : ContDiff ℝ 1 _).differentiable (by norm_num) (t • x)).hasFDerivAt.comp x
            ((hasFDerivAt_id x).const_smul t)
        have hd2 : HasFDerivAt (fun y : Fin n → ℝ => y k)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt
        have h_mul := (hd1.fun_mul hd2).fderiv
        rw [h_mul, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
          smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul,
          ContinuousLinearMap.proj_apply, map_smul, smul_eq_mul]
        by_cases hkl : k = l
        · subst hkl
          simp [partialDeriv, Pi.single_eq_same]; ring
        · simp [partialDeriv, hkl]; ring
      simp_rw [h_term, Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
      simp [Finset.mem_univ]
    rw [h_integrand]
    -- Use closedness: ∂_l C_k (t • x) = ∂_k C_l (t • x), which equals d/dt (t * C_l (t • x))!
    have h_ftc : ∀ t : ℝ,
        HasDerivAt (fun s => s * C (s • x) l)
          (t * (∑ k, partialDeriv l (fun z => C z k) (t • x) * x k) + C (t • x) l) t := by
      intro t
      have h_comp : HasDerivAt (fun s : ℝ => C (s • x) l)
          (fderiv ℝ (fun z => C z l) (t • x) x) t := by
        have hd_C := (((hC_cont l).of_le hm' : ContDiff ℝ 1 _).differentiable (by norm_num) (t • x)).hasFDerivAt
        have hd_smul : HasDerivAt (fun s : ℝ => s • x) x t := by
          simpa using (hasDerivAt_id t).smul_const x
        exact hd_C.comp_hasDerivAt t hd_smul
      have h_prod := (hasDerivAt_id t).fun_mul h_comp
      convert h_prod using 1
      · rfl
      · have h_fderiv_expand : fderiv ℝ (fun z => C z l) (t • x) x =
            ∑ k, partialDeriv k (fun z => C z l) (t • x) * x k := by
          have hx_sum : x = ∑ k, x k • Pi.single k (1 : ℝ) := by
            ext i; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => arg 2; rw [hx_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
          rfl
        rw [h_fderiv_expand]
        have h_closed_sum : (∑ k, partialDeriv l (fun z => C z k) (t • x) * x k) =
            ∑ k, partialDeriv k (fun z => C z l) (t • x) * x k :=
          Finset.sum_congr rfl fun k _ => by rw [hC_closed (t • x) k l]
        rw [h_closed_sum]
        simp [mul_comm]
        ring
    have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ => h_ftc t) ?_
    · simpa using h_int
    · refine Continuous.intervalIntegrable ?_ 0 1
      refine Continuous.add (continuous_id.mul ?_) ?_
      · have h_term : ∀ k : Fin n,
            Continuous (fun t : ℝ => partialDeriv l (fun y => C y k) (t • x) * x k) := fun k =>
          (((partialDeriv_contDiff l (m := 0) (by norm_num)
            ((hC_cont k).of_le hm' : ContDiff ℝ 1 _)).continuous.comp
            (continuous_id.smul continuous_const)).mul continuous_const)
        clear h_ftc
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (h_term a).add ih
      · exact ((hC_cont l).of_le hm').continuous.comp (continuous_id.smul continuous_const)
  refine ⟨?_, h_partial_eq⟩
  have h_succ : ContDiff ℝ ((m : WithTop ℕ∞) + 1) φ := by
    rw [contDiff_succ_iff_fderiv]
    refine ⟨h_diff1.differentiable (by norm_num), ?_⟩
    have h_fderiv_eq : fderiv ℝ φ = fun x =>
        ∑ k : Fin n, C x k • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) := by
      ext x v
      have hv_sum : v = ∑ k : Fin n, v k • Pi.single k (1 : ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv_sum]
      rw [map_sum, sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
        ContinuousLinearMap.proj_apply, mul_comm (v k)]
      congr 1
      exact h_partial_eq x k
    rw [h_fderiv_eq]
    refine ⟨fun h => absurd h WithTop.coe_ne_top, ContDiff.sum fun k _ => ?_⟩
    exact (hC_cont k).smul contDiff_const
  exact h_succ

end PoincareLemma

/-- **Sufficiency**: if `E : (Fin n → ℝ) → Fin n → Fin n → ℝ` is `C^2` and satisfies the
Saint-Venant compatibility equations, then there exists a `C^2` (hence `C^1`) displacement
field `u` with `strainTensor u = E`. -/
theorem exists_displacement_of_isCompatible {n : ℕ}
    {E : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    (hE_cont : ∀ i j, ContDiff ℝ 2 (fun x => E x i j))
    (hE_comp : IsCompatible E) :
    ∃ u : (Fin n → ℝ) → Fin n → ℝ,
      (∀ i, ContDiff ℝ 2 (fun x => u x i)) ∧ strainTensor u = E := by
  let A : Fin n → Fin n → (Fin n → ℝ) → Fin n → ℝ := fun i j y k =>
    partialDeriv i (fun z => E z j k) y - partialDeriv j (fun z => E z i k) y
  have hA_cont : ∀ i j k, ContDiff ℝ 1 (fun y => A i j y k) := fun i j k =>
    (partialDeriv_contDiff i (by norm_num) (hE_cont j k)).sub
      (partialDeriv_contDiff j (by norm_num) (hE_cont i k))
  have hA_closed : ∀ i j x k l,
      partialDeriv l (fun y => A i j y k) x = partialDeriv k (fun y => A i j y l) x := by
    intro i j x k l
    have hi_diff : ∀ m, DifferentiableAt ℝ (partialDeriv i (fun z => E z j m)) x := fun m =>
      (partialDeriv_contDiff i (m := 1) (by norm_num) (hE_cont j m)).differentiable (by norm_num) x
    have hj_diff : ∀ m, DifferentiableAt ℝ (partialDeriv j (fun z => E z i m)) x := fun m =>
      (partialDeriv_contDiff j (m := 1) (by norm_num) (hE_cont i m)).differentiable (by norm_num) x
    change partialDeriv l (fun y => partialDeriv i (fun z => E z j k) y -
        partialDeriv j (fun z => E z i k) y) x =
      partialDeriv k (fun y => partialDeriv i (fun z => E z j l) y -
        partialDeriv j (fun z => E z i l) y) x
    rw [partialDeriv_sub l (hi_diff k) (hj_diff k), partialDeriv_sub k (hi_diff l) (hj_diff l)]
    have h_sv := hE_comp.2 x j k i l
    rw [partialDeriv_comm l i ((hE_cont j k).contDiffAt),
      partialDeriv_comm l j ((hE_cont i k).contDiffAt),
      partialDeriv_comm k i ((hE_cont j l).contDiffAt),
      partialDeriv_comm k j ((hE_cont i l).contDiffAt)]
    linarith
  have hω_ex : ∀ i j, ∃ ω_ij : (Fin n → ℝ) → ℝ,
      ContDiff ℝ 1 ω_ij ∧ (∀ x l, partialDeriv l ω_ij x = A i j x l) ∧
      (∀ x, ω_ij x = ∫ t in (0 : ℝ)..1, ∑ k, A i j (t • x) k * x k) := by
    intro i j
    have hp := poincare_closed_one_form (m := 1) le_rfl (hA_cont i j) (hA_closed i j)
    exact ⟨_, hp.1.of_le (by norm_num), hp.2, fun _ => rfl⟩
  let ω : (Fin n → ℝ) → Fin n → Fin n → ℝ := fun x i j =>
    ∫ t in (0 : ℝ)..1, ∑ k, A i j (t • x) k * x k
  have hω_cont : ∀ i j, ContDiff ℝ 2 (fun x => ω x i j) := fun i j =>
    (poincare_closed_one_form (m := 1) le_rfl (hA_cont i j) (hA_closed i j)).1
  have hω_deriv : ∀ x i j l, partialDeriv l (fun y => ω y i j) x = A i j x l := fun x i j l =>
    (poincare_closed_one_form (m := 1) le_rfl (hA_cont i j) (hA_closed i j)).2 x l
  have hω_skew : ∀ x i j, ω x i j = -ω x j i := by
    intro x i j
    dsimp only [ω]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [A]; ring
  let B : Fin n → (Fin n → ℝ) → Fin n → ℝ := fun i y k => E y i k - ω y i k
  have hB_cont : ∀ i k, ContDiff ℝ 1 (fun y => B i y k) := fun i k =>
    ((hE_cont i k).of_le (by norm_num)).sub ((hω_cont i k).of_le (by norm_num))
  have hB_closed : ∀ i x k l,
      partialDeriv l (fun y => B i y k) x = partialDeriv k (fun y => B i y l) x := by
    intro i x k l
    have hE_diff : ∀ m, DifferentiableAt ℝ (fun y => E y i m) x := fun m =>
      (hE_cont i m).differentiable (by norm_num) x
    have hω_diff : ∀ m, DifferentiableAt ℝ (fun y => ω y i m) x := fun m =>
      (hω_cont i m).differentiable (by norm_num) x
    change partialDeriv l (fun y => E y i k - ω y i k) x =
      partialDeriv k (fun y => E y i l - ω y i l) x
    rw [partialDeriv_sub l (hE_diff k) (hω_diff k), partialDeriv_sub k (hE_diff l) (hω_diff l),
      hω_deriv x i k l, hω_deriv x i l k]
    dsimp only [A]
    have h_symm : (fun z => E z k l) = (fun z => E z l k) := funext fun z => hE_comp.1 z k l
    rw [h_symm]
    ring
  let u : (Fin n → ℝ) → Fin n → ℝ := fun x i =>
    ∫ t in (0 : ℝ)..1, ∑ k, B i (t • x) k * x k
  have hu_deriv : ∀ i x k, partialDeriv k (fun y => u y i) x = B i x k := fun i x k =>
    (poincare_closed_one_form (m := 1) le_rfl (hB_cont i) (hB_closed i)).2 x k
  have hu_cont2 : ∀ i, ContDiff ℝ 2 (fun y => u y i) := fun i =>
    (poincare_closed_one_form (m := 1) le_rfl (hB_cont i) (hB_closed i)).1
  refine ⟨u, hu_cont2, ?_⟩
  ext x i j
  simp only [strainTensor, hu_deriv]
  dsimp only [B]
  rw [hω_skew x j i, hE_comp.1 x j i]
  ring

/-- **Saint-Venant's compatibility theorem**:
A `C^3` matrix field `E : (Fin n → ℝ) → Fin n → Fin n → ℝ` satisfies the Saint-Venant
compatibility equations (`IsCompatible E`) if and only if `E = strainTensor u` for some
`C^3` displacement field `u : (Fin n → ℝ) → Fin n → ℝ`. -/
theorem saint_venant {n : ℕ} {E : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    (hE_cont : ∀ i j, ContDiff ℝ 3 (fun x => E x i j)) :
    IsCompatible E ↔
      ∃ u : (Fin n → ℝ) → Fin n → ℝ,
        (∀ i, ContDiff ℝ 3 (fun x => u x i)) ∧ strainTensor u = E := by
  refine ⟨fun hE_comp => ?_, ?_⟩
  · let A : Fin n → Fin n → (Fin n → ℝ) → Fin n → ℝ := fun i j y k =>
      partialDeriv i (fun z => E z j k) y - partialDeriv j (fun z => E z i k) y
    have hA_cont : ∀ i j k, ContDiff ℝ 2 (fun y => A i j y k) := fun i j k =>
      (partialDeriv_contDiff i (by norm_num) (hE_cont j k)).sub
        (partialDeriv_contDiff j (by norm_num) (hE_cont i k))
    have hA_closed : ∀ i j x k l,
        partialDeriv l (fun y => A i j y k) x = partialDeriv k (fun y => A i j y l) x := by
      intro i j x k l
      have hi_diff : ∀ m, DifferentiableAt ℝ (partialDeriv i (fun z => E z j m)) x := fun m =>
        (partialDeriv_contDiff i (m := 2) (by norm_num) (hE_cont j m)).differentiable (by norm_num) x
      have hj_diff : ∀ m, DifferentiableAt ℝ (partialDeriv j (fun z => E z i m)) x := fun m =>
        (partialDeriv_contDiff j (m := 2) (by norm_num) (hE_cont i m)).differentiable (by norm_num) x
      change partialDeriv l (fun y => partialDeriv i (fun z => E z j k) y -
          partialDeriv j (fun z => E z i k) y) x =
        partialDeriv k (fun y => partialDeriv i (fun z => E z j l) y -
          partialDeriv j (fun z => E z i l) y) x
      rw [partialDeriv_sub l (hi_diff k) (hj_diff k), partialDeriv_sub k (hi_diff l) (hj_diff l)]
      have h_sv := hE_comp.2 x j k i l
      rw [partialDeriv_comm l i ((hE_cont j k).contDiffAt.of_le (by norm_num)),
        partialDeriv_comm l j ((hE_cont i k).contDiffAt.of_le (by norm_num)),
        partialDeriv_comm k i ((hE_cont j l).contDiffAt.of_le (by norm_num)),
        partialDeriv_comm k j ((hE_cont i l).contDiffAt.of_le (by norm_num))]
      linarith
    let ω : (Fin n → ℝ) → Fin n → Fin n → ℝ := fun x i j =>
      ∫ t in (0 : ℝ)..1, ∑ k, A i j (t • x) k * x k
    have hω_cont : ∀ i j, ContDiff ℝ 3 (fun x => ω x i j) := fun i j =>
      (poincare_closed_one_form (m := 2) (by norm_num) (hA_cont i j) (hA_closed i j)).1
    have hω_deriv : ∀ x i j l, partialDeriv l (fun y => ω y i j) x = A i j x l := fun x i j l =>
      (poincare_closed_one_form (m := 2) (by norm_num) (hA_cont i j) (hA_closed i j)).2 x l
    have hω_skew : ∀ x i j, ω x i j = -ω x j i := by
      intro x i j
      dsimp only [ω]
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [A]; ring
    let B : Fin n → (Fin n → ℝ) → Fin n → ℝ := fun i y k => E y i k - ω y i k
    have hB_cont : ∀ i k, ContDiff ℝ 2 (fun y => B i y k) := fun i k =>
      ((hE_cont i k).of_le (by norm_num)).sub ((hω_cont i k).of_le (by norm_num))
    have hB_closed : ∀ i x k l,
        partialDeriv l (fun y => B i y k) x = partialDeriv k (fun y => B i y l) x := by
      intro i x k l
      have hE_diff : ∀ m, DifferentiableAt ℝ (fun y => E y i m) x := fun m =>
        (hE_cont i m).differentiable (by norm_num) x
      have hω_diff : ∀ m, DifferentiableAt ℝ (fun y => ω y i m) x := fun m =>
        (hω_cont i m).differentiable (by norm_num) x
      change partialDeriv l (fun y => E y i k - ω y i k) x =
        partialDeriv k (fun y => E y i l - ω y i l) x
      rw [partialDeriv_sub l (hE_diff k) (hω_diff k), partialDeriv_sub k (hE_diff l) (hω_diff l),
        hω_deriv x i k l, hω_deriv x i l k]
      dsimp only [A]
      have h_symm : (fun z => E z k l) = (fun z => E z l k) := funext fun z => hE_comp.1 z k l
      rw [h_symm]
      ring
    let u : (Fin n → ℝ) → Fin n → ℝ := fun x i =>
      ∫ t in (0 : ℝ)..1, ∑ k, B i (t • x) k * x k
    have hu_deriv : ∀ i x k, partialDeriv k (fun y => u y i) x = B i x k := fun i x k =>
      (poincare_closed_one_form (m := 2) (by norm_num) (hB_cont i) (hB_closed i)).2 x k
    have hu_cont3 : ∀ i, ContDiff ℝ 3 (fun y => u y i) := fun i =>
      (poincare_closed_one_form (m := 2) (by norm_num) (hB_cont i) (hB_closed i)).1
    refine ⟨u, hu_cont3, ?_⟩
    ext x i j
    simp only [strainTensor, hu_deriv]
    dsimp only [B]
    rw [hω_skew x j i, hE_comp.1 x j i]
    ring
  · rintro ⟨u, hu, rfl⟩
    exact isCompatible_strainTensor hu

end SaintVenant
