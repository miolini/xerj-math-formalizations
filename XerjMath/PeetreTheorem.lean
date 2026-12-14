module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Peetre's Theorem

We formalize Peetre's theorem for linear local (support-non-increasing) operators on
smooth functions `C^∞(E, ℝ)`:

1. `peetre_bounded_order`: On any compact set `K ⊆ E`, a linear operator
   `L : SmoothFun E →ₗ[ℝ] SmoothFun E` satisfying `tsupport (L f) ⊆ tsupport f` has
   uniformly bounded derivative order `k` on `K`: if `iteratedFDeriv ℝ j f x₀ = 0` for
   all `j ≤ k` at some `x₀ ∈ K`, then `(L f) x₀ = 0`.
2. `peetre_theorem`: For `E = EuclideanSpace ℝ (Fin n)` and any compact `K ⊆ E`, there
   exist `k : ℕ` and smooth coefficient functions `a j ι : SmoothFun E` such that on `K`,
   `L` agrees with the finite-order linear partial differential operator
   `∑ j : Fin (k + 1), ∑ ι : Fin j → Fin n, a j ι x * iteratedFDeriv ℝ j f x (fun t => single (ι t) 1)`.
-/

public section

namespace PeetreTheorem

open Metric Set Filter Topology

/-- The space `C^∞(E, ℝ)` of smooth real-valued functions on a normed space `E`. -/
structure SmoothFun (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : E → ℝ
  contDiff_toFun : ContDiff ℝ (⊤ : ℕ∞) toFun

section SmoothFunAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : CoeFun (SmoothFun E) (fun _ => E → ℝ) :=
  ⟨SmoothFun.toFun⟩

@[ext]
lemma SmoothFun.ext {f g : SmoothFun E} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; exact funext h

instance : Zero (SmoothFun E) where
  zero := ⟨0, contDiff_const⟩

instance : Add (SmoothFun E) where
  add f g := ⟨fun x => f x + g x, f.contDiff_toFun.add g.contDiff_toFun⟩

instance : Neg (SmoothFun E) where
  neg f := ⟨fun x => -f x, f.contDiff_toFun.neg⟩

instance : Sub (SmoothFun E) where
  sub f g := ⟨fun x => f x - g x, f.contDiff_toFun.sub g.contDiff_toFun⟩

instance : SMul ℝ (SmoothFun E) where
  smul c f := ⟨fun x => c * f x, contDiff_const.mul f.contDiff_toFun⟩

instance : AddCommGroup (SmoothFun E) where
  add_assoc a b c := by ext x; exact add_assoc (a x) (b x) (c x)
  zero_add a := by ext x; exact zero_add (a x)
  add_zero a := by ext x; exact add_zero (a x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel (a x)
  add_comm a b := by ext x; exact add_comm (a x) (b x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a x) (b x)

instance : Module ℝ (SmoothFun E) where
  one_smul a := by ext x; exact one_smul ℝ (a x)
  mul_smul c d a := by ext x; exact mul_smul c d (a x)
  smul_zero c := by ext x; exact mul_zero c
  smul_add c a b := by ext x; exact mul_add c (a x) (b x)
  add_smul c d a := by ext x; exact add_mul c d (a x)
  zero_smul a := by ext x; exact zero_mul (a x)

@[simp] lemma SmoothFun.coe_zero : ((0 : SmoothFun E) : E → ℝ) = 0 := rfl
@[simp] lemma SmoothFun.coe_add (f g : SmoothFun E) : ((f + g : SmoothFun E) : E → ℝ) = f + g := rfl
@[simp] lemma SmoothFun.coe_neg (f : SmoothFun E) : ((-f : SmoothFun E) : E → ℝ) = -f := rfl
@[simp] lemma SmoothFun.coe_sub (f g : SmoothFun E) : ((f - g : SmoothFun E) : E → ℝ) = f - g := rfl
@[simp] lemma SmoothFun.coe_smul (c : ℝ) (f : SmoothFun E) :
    ((c • f : SmoothFun E) : E → ℝ) = fun x => c * f x := rfl
@[simp] lemma SmoothFun.coe_sum {ι : Type*} (s : Finset ι) (f : ι → SmoothFun E) :
    ((∑ i ∈ s, f i : SmoothFun E) : E → ℝ) = ∑ i ∈ s, (f i : E → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Pointwise multiplication of smooth functions. -/
def SmoothFun.mul (f g : SmoothFun E) : SmoothFun E :=
  ⟨fun x => f x * g x, f.contDiff_toFun.mul g.contDiff_toFun⟩

/-- Iterated derivative of an affine-scaled function `z ↦ b (r • z + y)`. -/
lemma iteratedFDeriv_affine_smul {b : E → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (r : ℝ) (y : E) (i : ℕ) (x : E) (v : Fin i → E) :
    iteratedFDeriv ℝ i (fun z => b (r • z + y)) x v =
      r ^ i * iteratedFDeriv ℝ i b (r • x + y) v := by
  induction i generalizing x with
  | zero =>
    simp [iteratedFDeriv_zero_apply]
  | succ i ih =>
    have hb_aff : ContDiff ℝ (⊤ : ℕ∞) (fun z => b (r • z + y)) :=
      hb.comp ((contDiff_const.smul contDiff_id).add contDiff_const)
    have hdiff_aff : DifferentiableAt ℝ (iteratedFDeriv ℝ i (fun z => b (r • z + y))) x :=
      (hb_aff.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top _))
    have hdiff_b : DifferentiableAt ℝ (iteratedFDeriv ℝ i b) (r • x + y) :=
      (hb.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top _))
    rw [hdiff_aff.iteratedFDeriv_succ_apply_left']
    have hfun : (fun z => iteratedFDeriv ℝ i (fun w => b (r • w + y)) z (Fin.tail v)) =
        fun z => r ^ i * iteratedFDeriv ℝ i b (r • z + y) (Fin.tail v) := by
      ext z; exact ih z (Fin.tail v)
    rw [hfun]
    have hdiff_tail : DifferentiableAt ℝ (fun w => iteratedFDeriv ℝ i b w (Fin.tail v))
        (r • x + y) := by
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E) ℝ (Fin.tail v)).differentiableAt.comp
        _ hdiff_b
    have hlin : HasFDerivAt (fun z : E => r • z + y) (r • ContinuousLinearMap.id ℝ E) x := by
      have h1 : HasFDerivAt (fun z : E => r • z) (r • ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).const_smul r
      simpa using h1.add_const y
    have hcomp : HasFDerivAt
        (fun z => r ^ i * iteratedFDeriv ℝ i b (r • z + y) (Fin.tail v))
        (r ^ i • ((fderiv ℝ (fun w => iteratedFDeriv ℝ i b w (Fin.tail v)) (r • x + y)).comp
          (r • ContinuousLinearMap.id ℝ E))) x :=
      (hdiff_tail.hasFDerivAt.comp x hlin).const_smul (r ^ i)
    rw [hcomp.fderiv]
    change r ^ i * (fderiv ℝ (fun w => iteratedFDeriv ℝ i b w (Fin.tail v)) (r • x + y)) (r • v 0) =
      r ^ (i + 1) * iteratedFDeriv ℝ (i + 1) b (r • x + y) v
    rw [map_smul, smul_eq_mul, ← hdiff_b.iteratedFDeriv_succ_apply_left']
    ring

end SmoothFunAlgebra

section LocalityAndGlidingHump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A local (support-non-increasing) linear operator vanishes at `x₀` whenever `f` vanishes on
a neighborhood of `x₀`. -/
lemma local_vanish_of_ev_zero
    (L : SmoothFun E →ₗ[ℝ] SmoothFun E)
    (hloc : ∀ f : SmoothFun E, tsupport (L f : E → ℝ) ⊆ tsupport (f : E → ℝ))
    {f : SmoothFun E} {x₀ : E} (hf : ∀ᶠ x in nhds x₀, f x = 0) :
    (L f) x₀ = 0 := by
  have hx₀ : x₀ ∉ tsupport (f : E → ℝ) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    exact hf
  have hx₀L : x₀ ∉ tsupport (L f : E → ℝ) := fun h => hx₀ (hloc f h)
  rw [notMem_tsupport_iff_eventuallyEq] at hx₀L
  exact hx₀L.eq_of_nhds

/-- If `f : E → ℝ` is smooth and all its derivatives up to order `k` vanish at `x₀`,
then on `closedBall x₀ R` (`0 ≤ R ≤ 1`), `‖iteratedFDeriv ℝ (k + 1 - d) f x‖ ≤ C * R ^ d`. -/
lemma taylor_vanish_norm_le {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {x₀ : E} {k : ℕ} (hvan : ∀ j ≤ k, iteratedFDeriv ℝ j f x₀ = 0) :
    ∃ C ≥ 0, ∀ d ≤ k + 1, ∀ (R : ℝ), 0 ≤ R → R ≤ 1 → ∀ x ∈ closedBall x₀ R,
      ‖iteratedFDeriv ℝ (k + 1 - d) f x‖ ≤ C * R ^ d := by
  have hcont : Continuous (fun z => ‖iteratedFDeriv ℝ (k + 1) f z‖) :=
    (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).norm
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall x₀ 1).exists_isMaxOn
    (nonempty_closedBall.2 (by norm_num)) hcont.continuousOn
  refine ⟨max ‖iteratedFDeriv ℝ (k + 1) f z₀‖ 0, le_max_right _ _, ?_⟩
  intro d hd R hR0 hR1 x hx
  induction d generalizing x with
  | zero =>
    simp only [Nat.sub_zero, pow_zero, mul_one]
    have hx1 : x ∈ closedBall x₀ 1 := closedBall_subset_closedBall hR1 hx
    exact (hz₀ hx1).trans (le_max_left _ _)
  | succ d ih =>
    have hd_le : d ≤ k + 1 := Nat.le_of_succ_le hd
    have hj_le : k + 1 - (d + 1) ≤ k := by omega
    have hsucc : k + 1 - d = (k + 1 - (d + 1)) + 1 := by omega
    have hmvt : ‖iteratedFDeriv ℝ (k + 1 - (d + 1)) f x -
        iteratedFDeriv ℝ (k + 1 - (d + 1)) f x₀‖ ≤
        (max ‖iteratedFDeriv ℝ (k + 1) f z₀‖ 0 * R ^ d) * ‖x - x₀‖ := by
      refine (convex_closedBall x₀ R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_
        (mem_closedBall_self hR0) hx
      · intro z _
        exact (hf.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)).differentiableAt_iteratedFDeriv
          (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top _))
      · intro z hz
        have h_norm : ‖fderiv ℝ (iteratedFDeriv ℝ (k + 1 - (d + 1)) f) z‖ =
            ‖iteratedFDeriv ℝ (k + 1 - d) f z‖ := by
          rw [hsucc, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
            LinearIsometryEquiv.norm_map]
        rw [h_norm]
        exact ih hd_le z hz
    rw [hvan _ hj_le, sub_zero] at hmvt
    have hdist : ‖x - x₀‖ ≤ R := mem_closedBall_iff_norm.1 hx
    calc ‖iteratedFDeriv ℝ (k + 1 - (d + 1)) f x‖
        ≤ (max ‖iteratedFDeriv ℝ (k + 1) f z₀‖ 0 * R ^ d) * ‖x - x₀‖ := hmvt
      _ ≤ (max ‖iteratedFDeriv ℝ (k + 1) f z₀‖ 0 * R ^ d) * R := by
          gcongr
      _ = max ‖iteratedFDeriv ℝ (k + 1) f z₀‖ 0 * R ^ (d + 1) := by ring

/-- Uniform derivative bound on translated and rescaled bump functions `x ↦ b₀ (r⁻¹ • (x - y))`. -/
lemma bump_family_exists :
    ∃ (b₀ : ContDiffBump (0 : E)),
      (b₀.rIn = 1 / 2 ∧ b₀.rOut = 1) ∧
      ∀ i : ℕ, ∃ M ≥ 0, ∀ (y : E) (r : ℝ), 0 < r → ∀ x : E,
        ‖iteratedFDeriv ℝ i (fun z => b₀ (r⁻¹ • (z - y))) x‖ ≤ M * r⁻¹ ^ i := by
  let b₀ : ContDiffBump (0 : E) :=
    { rIn := 1 / 2
      rOut := 1
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  refine ⟨b₀, ⟨rfl, rfl⟩, fun i => ?_⟩
  have hcont : Continuous (fun z => ‖iteratedFDeriv ℝ i b₀ z‖) :=
    (b₀.contDiff.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).norm
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    (nonempty_closedBall.2 (by norm_num)) hcont.continuousOn
  refine ⟨max ‖iteratedFDeriv ℝ i b₀ z₀‖ 0, le_max_right _ _, fun y r hr x => ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (le_max_right _ _) (by positivity)) fun v => ?_
  have heq : (fun z => b₀ (r⁻¹ • (z - y))) = fun z => b₀ (r⁻¹ • z + (-(r⁻¹ • y))) := by
    ext z; simp [sub_eq_add_neg]
  rw [heq, iteratedFDeriv_affine_smul b₀.contDiff r⁻¹ (-(r⁻¹ • y)) i x v, Real.norm_eq_abs,
    abs_mul, abs_pow, abs_of_pos (inv_pos.2 hr)]
  have hle_b : ‖iteratedFDeriv ℝ i b₀ (r⁻¹ • x + -(r⁻¹ • y)) v‖ ≤
      max ‖iteratedFDeriv ℝ i b₀ z₀‖ 0 * ∏ t : Fin i, ‖v t‖ := by
    refine le_trans (ContinuousMultilinearMap.le_opNorm _ v) ?_
    gcongr
    by_cases hz : r⁻¹ • x + -(r⁻¹ • y) ∈ closedBall (0 : E) 1
    · exact (hz₀ hz).trans (le_max_left _ _)
    · have h_ev : (b₀ : E → ℝ) =ᶠ[nhds (r⁻¹ • x + -(r⁻¹ • y))] 0 := by
        have hopen : IsOpen (closedBall (0 : E) 1)ᶜ := isClosed_closedBall.isOpen_compl
        filter_upwards [hopen.mem_nhds hz] with w hw
        have hw_gt : 1 < ‖w‖ := by rw [mem_compl_iff, mem_closedBall_iff_norm, sub_zero, not_le] at hw; exact hw
        exact b₀.zero_of_le_dist (by simpa [dist_zero_right] using hw_gt.le)
      have h0 : iteratedFDeriv ℝ i b₀ (r⁻¹ • x + -(r⁻¹ • y)) = 0 := by
        rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h_ev i).eq_of_nhds]
        simp
      rw [h0, norm_zero]
      exact le_max_right _ _
  calc r⁻¹ ^ i * ‖iteratedFDeriv ℝ i b₀ (r⁻¹ • x + -(r⁻¹ • y)) v‖
      ≤ r⁻¹ ^ i * (max ‖iteratedFDeriv ℝ i b₀ z₀‖ 0 * ∏ t : Fin i, ‖v t‖) := by gcongr
    _ = max ‖iteratedFDeriv ℝ i b₀ z₀‖ 0 * r⁻¹ ^ i * ∏ t : Fin i, ‖v t‖ := by ring

/-- **Peetre's theorem (bounded derivative order on compact sets)**:
If `L : SmoothFun E →ₗ[ℝ] SmoothFun E` is support-non-increasing (`tsupport (L f) ⊆ tsupport f`),
then for every compact set `K ⊆ E`, there exists `k : ℕ` such that for all `x₀ ∈ K` and
`f : SmoothFun E`, if `iteratedFDeriv ℝ j f x₀ = 0` for all `j ≤ k`, then `(L f) x₀ = 0`. -/
theorem peetre_bounded_order
    (L : SmoothFun E →ₗ[ℝ] SmoothFun E)
    (hloc : ∀ f : SmoothFun E, tsupport (L f : E → ℝ) ⊆ tsupport (f : E → ℝ))
    {K : Set E} (hK : IsCompact K) :
    ∃ k : ℕ, ∀ x₀ ∈ K, ∀ f : SmoothFun E,
      (∀ j ≤ k, iteratedFDeriv ℝ j f x₀ = 0) → (L f) x₀ = 0 := by
  by_cases hsub : Subsingleton E
  · refine ⟨0, fun x₀ _ f hf0 => ?_⟩
    have hf0_val : f x₀ = 0 := by
      have h0 := hf0 0 le_rfl
      simpa [iteratedFDeriv_zero_eq_comp] using congrFun (congrArg DFunLike.coe h0) (fun _ => 0)
    have h_ev : ∀ᶠ x in nhds x₀, f x = 0 := by
      filter_upwards with x
      rw [Subsingleton.elim x x₀, hf0_val]
    exact local_vanish_of_ev_zero L hloc h_ev
  classical
  have : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
  obtain ⟨e_ne, he_ne⟩ := exists_ne (0 : E)
  let e₀ : E := ‖e_ne‖⁻¹ • e_ne
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 he_ne)]
  by_contra h_neg
  push Not at h_neg
  choose x_raw hx_raw_K f_raw hf_raw_van hf_raw_ne using h_neg
  let f_seq : ℕ → SmoothFun E := fun k => ((L (f_raw k)) (x_raw k))⁻¹ • f_raw k
  have hf_seq_van : ∀ k, ∀ j ≤ k, iteratedFDeriv ℝ j (f_seq k) (x_raw k) = 0 := by
    intro k j hj
    have h_smul : (f_seq k : E → ℝ) = ((L (f_raw k)) (x_raw k))⁻¹ • (f_raw k : E → ℝ) := rfl
    rw [h_smul, iteratedFDeriv_const_smul_apply
      ((f_raw k).contDiff_toFun.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
      hf_raw_van k j hj, smul_zero]
  have hf_seq_one : ∀ k, (L (f_seq k)) (x_raw k) = 1 := by
    intro k
    rw [map_smul, SmoothFun.coe_smul]
    dsimp only
    rw [inv_mul_cancel₀ (hf_raw_ne k)]
  obtain ⟨x_star, hx_star_K, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hx_raw_K
  obtain ⟨b₀, ⟨hb₀_in, hb₀_out⟩, hb₀_bound⟩ := bump_family_exists (E := E)
  have h_δ : ∀ k : ℕ, ∃ δ > 0, ∀ y ∈ ball (x_raw k) δ, (1 / 2 : ℝ) < (L (f_seq k)) y := by
    intro k
    have hmem : { y : E | (1 / 2 : ℝ) < (L (f_seq k)) y } ∈ nhds (x_raw k) := by
      have h_open : IsOpen { y : E | (1 / 2 : ℝ) < (L (f_seq k)) y } :=
        isOpen_lt continuous_const (L (f_seq k)).contDiff_toFun.continuous
      exact h_open.mem_nhds (by change (1 / 2 : ℝ) < (L (f_seq k)) (x_raw k); rw [hf_seq_one k]; norm_num)
    exact Metric.mem_nhds_iff.1 hmem
  have h_step : ∀ (m : ℕ) (k_prev : ℕ) (D_prev : Set E),
      IsClosed D_prev → x_star ∉ D_prev →
      ∃ (k_m : ℕ) (y_m : E) (ε_m : ℝ),
        k_prev < k_m ∧ m ≤ φ k_m ∧ 0 < ε_m ∧ 3 * ε_m ≤ 1 ∧
        ε_m ≤ (1 / 2 : ℝ) ^ m ∧
        closedBall y_m ε_m ∩ D_prev = ∅ ∧
        x_star ∉ closedBall y_m ε_m ∧
        y_m ∈ ball (x_raw (φ k_m)) ((h_δ (φ k_m)).choose) ∧
        ‖y_m - x_raw (φ k_m)‖ ≤ 2 * ε_m ∧
        ‖y_m - x_star‖ ≤ ‖x_raw (φ k_m) - x_star‖ + 2 * ε_m ∧
        ∀ j ≤ m, ∀ z : E,
          ‖iteratedFDeriv ℝ j (fun w => (m : ℝ) * (b₀ (ε_m⁻¹ • (w - y_m)) * f_seq (φ k_m) w)) z‖ ≤
            (1 / 2 : ℝ) ^ m := by
    intro m k_prev D_prev hD_closed hx_not
    have hD_compl : D_prevᶜ ∈ nhds x_star := hD_closed.isOpen_compl.mem_nhds hx_not
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.1 hD_compl
    have h_ev_ball : ∀ᶠ n in atTop, x_raw (φ n) ∈ ball x_star (ρ / 4) :=
      hφ_tend (Metric.ball_mem_nhds x_star (by linarith))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h_ev_ball
    let k_m := max (max (k_prev + 1) m) N₀
    have hk_prev : k_prev < k_m := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hm_le : m ≤ φ k_m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hφ_mono.id_le k_m)
    have hx_ball : x_raw (φ k_m) ∈ ball x_star (ρ / 4) := hN₀ k_m (le_max_right _ _)
    let δ := (h_δ (φ k_m)).choose
    have hδ_pos : 0 < δ := (h_δ (φ k_m)).choose_spec.1
    obtain ⟨C, hC0, hC_bound⟩ := taylor_vanish_norm_le (f_seq (φ k_m)).contDiff_toFun
      (fun j hj => hf_seq_van (φ k_m) j (hj.trans hm_le))
    let K_j : ℕ → ℝ := fun j =>
      (m : ℝ) * ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (hb₀_bound i).choose * (C * (3 : ℝ) ^ (m + 1 - (j - i)))
    let K_m : ℝ := (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ m)⟩ K_j
    have hK_m0 : 0 ≤ K_m := by
      refine le_trans ?_ (Finset.le_sup' K_j (Finset.mem_range.2 (Nat.zero_lt_succ m)))
      dsimp [K_j]
      refine mul_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg fun i _ => ?_)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb₀_bound i).choose_spec.1)
        (mul_nonneg hC0 (by positivity))
    let r_gap : ℝ := if x_raw (φ k_m) = x_star then 1 else ‖x_raw (φ k_m) - x_star‖ / 2
    have hr_gap_pos : 0 < r_gap := by
      by_cases h : x_raw (φ k_m) = x_star
      · simp only [r_gap, h, ↓reduceIte]; norm_num
      · simp only [r_gap, h, ↓reduceIte]
        exact div_pos (norm_pos_iff.2 (sub_ne_zero.2 h)) (by norm_num)
    let ε_m := min (min (ρ / 4) (δ / 3)) (min (min (1 / 3 : ℝ) ((1 / 2 : ℝ) ^ m))
      (min (r_gap / 2) ((1 / 2 : ℝ) ^ m / (K_m + 1))))
    have hε_pos : 0 < ε_m := by
      dsimp [ε_m]
      positivity
    have hε_ρ : ε_m ≤ ρ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hε_δ : ε_m ≤ δ / 3 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hε_third : ε_m ≤ 1 / 3 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hε_half : ε_m ≤ (1 / 2 : ℝ) ^ m := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hε_gap : ε_m ≤ r_gap / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε_K : ε_m ≤ (1 / 2 : ℝ) ^ m / (K_m + 1) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    let y_m : E := if x_raw (φ k_m) = x_star then x_star + (2 * ε_m) • e₀ else x_raw (φ k_m)
    have hy_dist_raw : ‖y_m - x_raw (φ k_m)‖ ≤ 2 * ε_m := by
      by_cases h : x_raw (φ k_m) = x_star
      · simp only [y_m, h, ↓reduceIte, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < 2 * ε_m), he₀, mul_one, le_rfl]
      · simp only [y_m, h, ↓reduceIte, sub_self, norm_zero]
        linarith
    have hy_dist_star : ‖y_m - x_star‖ ≤ ‖x_raw (φ k_m) - x_star‖ + 2 * ε_m := by
      calc ‖y_m - x_star‖ = ‖(y_m - x_raw (φ k_m)) + (x_raw (φ k_m) - x_star)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖y_m - x_raw (φ k_m)‖ + ‖x_raw (φ k_m) - x_star‖ := norm_add_le _ _
        _ ≤ 2 * ε_m + ‖x_raw (φ k_m) - x_star‖ := by linarith
        _ = ‖x_raw (φ k_m) - x_star‖ + 2 * ε_m := by ring
    have hy_disj : closedBall y_m ε_m ∩ D_prev = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hz_ball, hz_D⟩
      have hz_star : z ∈ ball x_star ρ := by
        rw [mem_ball_iff_norm]
        have hx_norm : ‖x_raw (φ k_m) - x_star‖ < ρ / 4 := mem_ball_iff_norm.1 hx_ball
        have hz_norm : ‖z - y_m‖ ≤ ε_m := mem_closedBall_iff_norm.1 hz_ball
        calc ‖z - x_star‖ = ‖(z - y_m) + (y_m - x_star)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖z - y_m‖ + ‖y_m - x_star‖ := norm_add_le _ _
          _ ≤ ε_m + (‖x_raw (φ k_m) - x_star‖ + 2 * ε_m) := by linarith
          _ < ρ / 4 + (ρ / 4 + 2 * (ρ / 4)) := by linarith
          _ = ρ := by ring
      exact hρ_sub hz_star hz_D
    have hx_not_ball : x_star ∉ closedBall y_m ε_m := by
      rw [mem_closedBall_iff_norm, not_le]
      by_cases h : x_raw (φ k_m) = x_star
      · simp only [y_m, h, ↓reduceIte, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < 2 * ε_m), he₀, mul_one]
        linarith
      · simp only [y_m, h, ↓reduceIte, r_gap] at hε_gap ⊢
        rw [norm_sub_rev]
        linarith
    have hy_δ : y_m ∈ ball (x_raw (φ k_m)) δ := by
      rw [mem_ball_iff_norm]
      linarith
    refine ⟨k_m, y_m, ε_m, hk_prev, hm_le, hε_pos, by linarith, hε_half, hy_disj, hx_not_ball,
      hy_δ, hy_dist_raw, hy_dist_star, fun j hj z => ?_⟩
    by_cases hz_ball : z ∈ closedBall y_m ε_m
    · have hz_raw : z ∈ closedBall (x_raw (φ k_m)) (3 * ε_m) := by
        rw [mem_closedBall_iff_norm] at hz_ball ⊢
        calc ‖z - x_raw (φ k_m)‖ = ‖(z - y_m) + (y_m - x_raw (φ k_m))‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖z - y_m‖ + ‖y_m - x_raw (φ k_m)‖ := norm_add_le _ _
          _ ≤ ε_m + 2 * ε_m := by linarith
          _ = 3 * ε_m := by ring
      let χ : E → ℝ := fun w => b₀ (ε_m⁻¹ • (w - y_m))
      have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ :=
        b₀.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ε_m⁻¹)
      have h_mul_eq : (fun w => (m : ℝ) * (χ w * f_seq (φ k_m) w)) =
          (m : ℝ) • (fun w => χ w * f_seq (φ k_m) w) := rfl
      rw [h_mul_eq, iteratedFDeriv_const_smul_apply
        ((hχ_cd.mul (f_seq (φ k_m)).contDiff_toFun).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m)]
      have h_leib : ‖iteratedFDeriv ℝ j (fun w => χ w * f_seq (φ k_m) w) z‖ ≤
          ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ z‖ * ‖iteratedFDeriv ℝ (j - i) (f_seq (φ k_m)) z‖ :=
        norm_iteratedFDeriv_mul_le hχ_cd (f_seq (φ k_m)).contDiff_toFun z (WithTop.coe_le_coe.2 le_top)
      have h_sum_le : ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ z‖ * ‖iteratedFDeriv ℝ (j - i) (f_seq (φ k_m)) z‖ ≤
          ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * (hb₀_bound i).choose * (C * (3 : ℝ) ^ (m + 1 - (j - i))) * ε_m := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h1 : ‖iteratedFDeriv ℝ i χ z‖ ≤ (hb₀_bound i).choose * ε_m⁻¹ ^ i :=
          (hb₀_bound i).choose_spec.2 y_m ε_m hε_pos z
        have hd_le : m + 1 - (j - i) ≤ m + 1 := by omega
        have h2 : ‖iteratedFDeriv ℝ (j - i) (f_seq (φ k_m)) z‖ ≤
            C * (3 * ε_m) ^ (m + 1 - (j - i)) := by
          have h_sub_eq : m + 1 - (m + 1 - (j - i)) = j - i := by omega
          have h2_raw := hC_bound (m + 1 - (j - i)) hd_le (3 * ε_m) (by linarith) (by linarith) z hz_raw
          rwa [h_sub_eq] at h2_raw
        have h_pow_split : ε_m⁻¹ ^ i * (3 * ε_m) ^ (m + 1 - (j - i)) =
            (3 : ℝ) ^ (m + 1 - (j - i)) * ε_m ^ (m + 1 - j) := by
          have h_exp : m + 1 - (j - i) = (m + 1 - j) + i := by omega
          rw [h_exp]
          have hε_ne : ε_m ≠ 0 := ne_of_gt hε_pos
          calc ε_m⁻¹ ^ i * (3 * ε_m) ^ (m + 1 - j + i)
              = (3 : ℝ) ^ (m + 1 - j + i) * ε_m ^ (m + 1 - j) * (ε_m⁻¹ ^ i * ε_m ^ i) := by
                rw [mul_pow, pow_add ε_m]; ring
            _ = (3 : ℝ) ^ (m + 1 - j + i) * ε_m ^ (m + 1 - j) * 1 := by
                rw [inv_eq_one_div, div_pow, one_pow, div_mul_cancel₀ _ (pow_ne_zero i hε_ne)]
            _ = (3 : ℝ) ^ (m + 1 - j + i) * ε_m ^ (m + 1 - j) := mul_one _
        have h_exp_ge : 1 ≤ m + 1 - j := by omega
        have h_pow_le : ε_m ^ (m + 1 - j) ≤ ε_m := by
          have h3ε : ε_m ≤ 1 := by linarith
          calc ε_m ^ (m + 1 - j) ≤ ε_m ^ 1 := pow_le_pow_of_le_one hε_pos.le h3ε h_exp_ge
            _ = ε_m := pow_one ε_m
        have hMi0 : 0 ≤ (hb₀_bound i).choose := (hb₀_bound i).choose_spec.1
        calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ z‖ * ‖iteratedFDeriv ℝ (j - i) (f_seq (φ k_m)) z‖
            ≤ (j.choose i : ℝ) * ((hb₀_bound i).choose * ε_m⁻¹ ^ i) *
                (C * (3 * ε_m) ^ (m + 1 - (j - i))) := by gcongr
          _ = (j.choose i : ℝ) * (hb₀_bound i).choose * C *
                (ε_m⁻¹ ^ i * (3 * ε_m) ^ (m + 1 - (j - i))) := by ring
          _ = (j.choose i : ℝ) * (hb₀_bound i).choose * C *
                ((3 : ℝ) ^ (m + 1 - (j - i)) * ε_m ^ (m + 1 - j)) := by rw [h_pow_split]
          _ ≤ (j.choose i : ℝ) * (hb₀_bound i).choose * C *
                ((3 : ℝ) ^ (m + 1 - (j - i)) * ε_m) := by gcongr
          _ = (j.choose i : ℝ) * (hb₀_bound i).choose * (C * (3 : ℝ) ^ (m + 1 - (j - i))) * ε_m := by ring
      have h_mul_le : (m : ℝ) * ‖iteratedFDeriv ℝ j (fun w => χ w * f_seq (φ k_m) w) z‖ ≤ K_j j * ε_m := by
        calc (m : ℝ) * ‖iteratedFDeriv ℝ j (fun w => χ w * f_seq (φ k_m) w) z‖
            ≤ (m : ℝ) * ∑ i ∈ Finset.range (j + 1),
                (j.choose i : ℝ) * (hb₀_bound i).choose * (C * (3 : ℝ) ^ (m + 1 - (j - i))) * ε_m :=
              mul_le_mul_of_nonneg_left (le_trans h_leib h_sum_le) (Nat.cast_nonneg m)
          _ = K_j j * ε_m := by
              dsimp [K_j]
              rw [← Finset.sum_mul]
              ring
      have hKj_le : K_j j ≤ K_m :=
        Finset.le_sup' K_j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      calc (m : ℝ) * ‖iteratedFDeriv ℝ j (fun w => χ w * f_seq (φ k_m) w) z‖
          ≤ K_j j * ε_m := h_mul_le
        _ ≤ K_m * ε_m := by gcongr
        _ ≤ (K_m + 1) * ε_m := by linarith
        _ ≤ (K_m + 1) * ((1 / 2 : ℝ) ^ m / (K_m + 1)) := by gcongr
        _ = (1 / 2 : ℝ) ^ m := by
            have hKpos : K_m + 1 ≠ 0 := by linarith
            field_simp
    · have h_ev : (fun w => (m : ℝ) * (b₀ (ε_m⁻¹ • (w - y_m)) * f_seq (φ k_m) w)) =ᶠ[nhds z] 0 := by
        have hopen : IsOpen (closedBall y_m ε_m)ᶜ := isClosed_closedBall.isOpen_compl
        filter_upwards [hopen.mem_nhds hz_ball] with w hw
        have hw_gt : ε_m < ‖w - y_m‖ := by
          rw [mem_compl_iff, mem_closedBall_iff_norm, not_le] at hw
          exact hw
        have hw_dist : 1 ≤ dist (ε_m⁻¹ • (w - y_m)) 0 := by
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε_pos)]
          rw [← div_eq_inv_mul]
          exact (one_le_div hε_pos).2 hw_gt.le
        simp [b₀.zero_of_le_dist (by simpa [hb₀_out] using hw_dist)]
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h_ev j).eq_of_nhds]
      simp
  -- Build the sequence using `Nat.rec` on prefixes `Fin m → ℕ × E × ℝ`
  let StepProp : ℕ → ℕ × E × ℝ → Prop := fun j t =>
    0 < t.2.2 ∧ t.2.2 ≤ (1 / 2 : ℝ) ^ j ∧ x_star ∉ closedBall t.2.1 t.2.2 ∧
    t.2.1 ∈ ball (x_raw (φ t.1)) ((h_δ (φ t.1)).choose) ∧
    ‖t.2.1 - x_star‖ ≤ ‖x_raw (φ t.1) - x_star‖ + 2 * t.2.2 ∧
    ∀ l ≤ j, ∀ z : E,
      ‖iteratedFDeriv ℝ l (fun w => (j : ℝ) * (b₀ (t.2.2⁻¹ • (w - t.2.1)) * f_seq (φ t.1) w)) z‖ ≤
        (1 / 2 : ℝ) ^ j
  let Prefix (m : ℕ) : Type _ :=
    { s : Fin m → ℕ × E × ℝ //
      (∀ i : Fin m, StepProp i.1 (s i)) ∧
      (∀ i j : Fin m, i < j → (s i).1 < (s j).1 ∧
        closedBall (s i).2.1 (s i).2.2 ∩ closedBall (s j).2.1 (s j).2.2 = ∅) }
  let stepFn : (m : ℕ) → Prefix m → Prefix (m + 1) := fun m ih =>
    let D_prev : Set E := ⋃ i : Fin m, closedBall (ih.1 i).2.1 (ih.1 i).2.2
    have hD_closed : IsClosed D_prev := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
    have hx_not : x_star ∉ D_prev := by
      simp only [D_prev, mem_iUnion, not_exists]
      intro i
      exact (ih.2.1 i).2.2.1
    let k_prev : ℕ := if hm : 0 < m then (ih.1 ⟨m - 1, Nat.sub_lt hm one_pos⟩).1 else 0
    let hex := h_step m k_prev D_prev hD_closed hx_not
    let k_m := hex.choose
    let y_m := hex.choose_spec.choose
    let ε_m := hex.choose_spec.choose_spec.choose
    have hspec := hex.choose_spec.choose_spec.choose_spec
    ⟨Fin.snoc ih.1 (k_m, y_m, ε_m), fun i => by
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact ⟨hspec.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1,
          hspec.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2⟩
      | cast i' =>
        rw [Fin.snoc_castSucc]
        exact ih.2.1 i',
    fun i j hij => by
      cases j using Fin.lastCases with
      | last =>
        have hi_lt : i.1 < m := hij
        let i' : Fin m := ⟨i.1, hi_lt⟩
        have hi_eq : i = i'.castSucc := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc, Fin.snoc_last]
        have h_klt : (ih.1 i').1 < k_m := by
          by_cases hm : 0 < m
          · have hk_le : (ih.1 i').1 ≤ k_prev := by
              by_cases h_eq : i'.1 = m - 1
              · have : i' = ⟨m - 1, Nat.sub_lt hm one_pos⟩ := Fin.ext h_eq
                simp [k_prev, hm, this]
              · have h_lt : i' < ⟨m - 1, Nat.sub_lt hm one_pos⟩ := by
                  rw [Fin.lt_def]; simp; omega
                have h_le : (ih.1 i').1 < (ih.1 ⟨m - 1, Nat.sub_lt hm one_pos⟩).1 :=
                  (ih.2.2 i' ⟨m - 1, Nat.sub_lt hm one_pos⟩ h_lt).1
                dsimp only [k_prev]
                simp only [hm, ↓reduceDIte]
                exact le_of_lt h_le
            exact lt_of_le_of_lt hk_le hspec.1
          · omega
        have h_disj : closedBall (ih.1 i').2.1 (ih.1 i').2.2 ∩ closedBall y_m ε_m = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro z ⟨hz1, hz2⟩
          have hzD : z ∈ D_prev := mem_iUnion.2 ⟨i', hz1⟩
          have : z ∈ closedBall y_m ε_m ∩ D_prev := ⟨hz2, hzD⟩
          rw [hspec.2.2.2.2.2.1] at this
          exact this
        exact ⟨h_klt, h_disj⟩
      | cast j' =>
        have hi_lt : i.1 < j'.1 := Fin.lt_def.1 hij
        let i' : Fin m := ⟨i.1, lt_trans hi_lt j'.2⟩
        have hi_eq : i = i'.castSucc := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ih.2.2 i' j' hi_lt⟩
  let seqPrefix : (m : ℕ) → Prefix m :=
    Nat.rec ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ stepFn
  have hseq_at : ∀ m N (hm : m < N),
      (seqPrefix (m + 1)).1 ⟨m, Nat.lt_succ_self m⟩ = (seqPrefix N).1 ⟨m, hm⟩ := by
    intro m N hm
    induction N, hm using Nat.le_induction with
    | base => rfl
    | succ N hN ih =>
      rw [ih]
      have h_eq : (seqPrefix (N + 1)).1 ⟨m, Nat.lt_succ_of_lt hN⟩ = (seqPrefix N).1 ⟨m, hN⟩ := by
        dsimp only [seqPrefix, stepFn]
        exact Fin.snoc_castSucc _ _ ⟨m, hN⟩
      exact h_eq.symm
  let seq : ℕ → ℕ × E × ℝ := fun m => (seqPrefix (m + 1)).1 ⟨m, Nat.lt_succ_self m⟩
  have hseq_prop : ∀ m, StepProp m (seq m) := fun m => (seqPrefix (m + 1)).2.1 ⟨m, Nat.lt_succ_self m⟩
  have hseq_k_mono : StrictMono (fun m => (seq m).1) := by
    intro m n hmn
    dsimp only
    rw [show seq m = (seqPrefix (n + 1)).1 ⟨m, by omega⟩ from hseq_at m (n + 1) (by omega)]
    exact ((seqPrefix (n + 1)).2.2 ⟨m, by omega⟩ ⟨n, Nat.lt_succ_self n⟩ hmn).1
  have hseq_disj : ∀ m n, m ≠ n →
      closedBall (seq m).2.1 (seq m).2.2 ∩ closedBall (seq n).2.1 (seq n).2.2 = ∅ := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [show seq m = (seqPrefix (n + 1)).1 ⟨m, by omega⟩ from hseq_at m (n + 1) (by omega)]
      exact ((seqPrefix (n + 1)).2.2 ⟨m, by omega⟩ ⟨n, Nat.lt_succ_self n⟩ hlt).2
    · exact absurd rfl hmn
    · rw [inter_comm, show seq n = (seqPrefix (m + 1)).1 ⟨n, by omega⟩ from hseq_at n (m + 1) (by omega)]
      exact ((seqPrefix (m + 1)).2.2 ⟨n, by omega⟩ ⟨m, Nat.lt_succ_self m⟩ hgt).2
  -- Define the gliding-hump series `g = ∑' m, g_m m`
  let g_m : ℕ → SmoothFun E := fun m =>
    ⟨fun w => (m : ℝ) * (b₀ ((seq m).2.2⁻¹ • (w - (seq m).2.1)) * f_seq (φ (seq m).1) w),
      contDiff_const.mul ((b₀.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul (seq m).2.2⁻¹)).mul
        (f_seq (φ (seq m).1)).contDiff_toFun)⟩
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w => ∑' m : ℕ, g_m m w) := by
    refine contDiff_tsum_of_eventually (fun m => (g_m m).contDiff_toFun)
      (fun _ _ => summable_geometric_two) fun l _ => ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_lt_nat l).subset fun m hm => ?_
    by_contra h_ge
    rw [Set.mem_ofPred_eq, not_lt] at h_ge
    exact hm (fun w => (hseq_prop m).2.2.2.2.2 l h_ge w)
  let g : SmoothFun E := ⟨fun w => ∑' m : ℕ, g_m m w, hg_cd⟩
  -- On `ball (seq m).2.1 ((seq m).2.2 / 2)`, `g` agrees with `(m : ℝ) • f_seq (φ (seq m).1)`
  have hg_loc : ∀ m : ℕ, ∀ᶠ w in nhds (seq m).2.1,
      (g - (m : ℝ) • f_seq (φ (seq m).1)) w = 0 := by
    intro m
    have hεm : 0 < (seq m).2.2 := (hseq_prop m).1
    filter_upwards [Metric.ball_mem_nhds (seq m).2.1 (half_pos hεm)] with w hw
    have hw_in : w ∈ closedBall (seq m).2.1 (seq m).2.2 :=
      ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hw)
    have h_sum_single : (∑' n : ℕ, g_m n w) = g_m m w := by
      refine tsum_eq_single m fun n hnm => ?_
      have hw_not : w ∉ closedBall (seq n).2.1 (seq n).2.2 := by
        intro hw_n
        have h_inter : w ∈ closedBall (seq n).2.1 (seq n).2.2 ∩ closedBall (seq m).2.1 (seq m).2.2 :=
          ⟨hw_n, hw_in⟩
        rw [hseq_disj n m hnm] at h_inter
        exact h_inter
      have hεn : 0 < (seq n).2.2 := (hseq_prop n).1
      have hw_gt : (seq n).2.2 < ‖w - (seq n).2.1‖ := by
        rw [mem_closedBall_iff_norm, not_le] at hw_not
        exact hw_not
      have hw_dist : 1 ≤ dist ((seq n).2.2⁻¹ • (w - (seq n).2.1)) 0 := by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hεn), ← div_eq_inv_mul]
        exact (one_le_div hεn).2 hw_gt.le
      simp [g_m, b₀.zero_of_le_dist (by simpa [hb₀_out] using hw_dist)]
    have hb_one : b₀ ((seq m).2.2⁻¹ • (w - (seq m).2.1)) = 1 := by
      refine b₀.one_of_mem_closedBall ?_
      rw [mem_closedBall_iff_norm, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hεm), ← div_eq_inv_mul, hb₀_in]
      rw [div_le_div_iff₀ hεm (by norm_num)]
      have hw_lt : ‖w - (seq m).2.1‖ < (seq m).2.2 / 2 := mem_ball_iff_norm.1 hw
      linarith
    simp [g, SmoothFun.coe_sub, SmoothFun.coe_smul, h_sum_single, g_m, hb_one]
  have hLg_lower : ∀ m : ℕ, 1 ≤ m → (m : ℝ) / 2 < (L g) (seq m).2.1 := by
    intro m hm1
    have hvan := local_vanish_of_ev_zero L hloc (hg_loc m)
    rw [map_sub, map_smul, SmoothFun.coe_sub, SmoothFun.coe_smul, Pi.sub_apply, sub_eq_zero] at hvan
    rw [hvan]
    have h_half : (1 / 2 : ℝ) < (L (f_seq (φ (seq m).1))) (seq m).2.1 :=
      (h_δ (φ (seq m).1)).choose_spec.2 _ (hseq_prop m).2.2.2.1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
    calc (m : ℝ) / 2 = (m : ℝ) * (1 / 2 : ℝ) := by ring
      _ < (m : ℝ) * (L (f_seq (φ (seq m).1))) (seq m).2.1 := mul_lt_mul_of_pos_left h_half hm_pos
  have hy_tend : Tendsto (fun m => (seq m).2.1) atTop (nhds x_star) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := Metric.tendsto_atTop.1 (hφ_tend.comp hseq_k_mono.tendsto_atTop) (ε / 2) (half_pos hε)
    have h2 : ∃ N₂ : ℕ, ∀ m ≥ N₂, 2 * (1 / 2 : ℝ) ^ m < ε / 2 := by
      have ht : Tendsto (fun m : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ m) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 2
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 ht (ε / 2) (half_pos hε)
      refine ⟨N₂, fun m hm => ?_⟩
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ m)] using hN₂ m hm
    obtain ⟨N₁, hN₁⟩ := h1
    obtain ⟨N₂, hN₂⟩ := h2
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    have hdist1 : ‖x_raw (φ (seq m).1) - x_star‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN₁ m (le_trans (le_max_left _ _) hm)
    have hdist2 : 2 * (seq m).2.2 < ε / 2 := by
      have h_le : (seq m).2.2 ≤ (1 / 2 : ℝ) ^ m := (hseq_prop m).2.1
      linarith [hN₂ m (le_trans (le_max_right _ _) hm)]
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hseq_prop m).2.2.2.2.1 (by linarith)
  have hLg_tend : Tendsto (fun m => (L g) (seq m).2.1) atTop (nhds ((L g) x_star)) :=
    (L g).contDiff_toFun.continuous.continuousAt.tendsto.comp hy_tend
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hLg_tend 1 one_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (|(L g) x_star| + 1))
  let m := max (max N₃ M) 1
  have hm_N₃ : N₃ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm_M : M ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm_1 : 1 ≤ m := le_max_right _ _
  have h_upper : (L g) (seq m).2.1 < |(L g) x_star| + 1 := by
    have h_abs : |(L g) (seq m).2.1 - (L g) x_star| < 1 := by
      simpa [Real.dist_eq] using hN₃ m hm_N₃
    linarith [abs_lt.1 h_abs, le_abs_self ((L g) x_star)]
  have h_lower : (m : ℝ) / 2 < (L g) (seq m).2.1 := hLg_lower m hm_1
  have h_M_le : (M : ℝ) ≤ m := Nat.cast_le.2 hm_M
  linarith

end LocalityAndGlidingHump

section DifferentialOperator

/-- Full symmetry of `iteratedFDeriv` for smooth functions `E → ℝ`. -/
lemma iteratedFDeriv_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ) (x : E) (v : Fin m → E)
    (σ : Equiv.Perm (Fin m)) :
    iteratedFDeriv ℝ m f x (v ∘ σ) = iteratedFDeriv ℝ m f x v := by
  induction m generalizing f x with
  | zero =>
    congr 1; funext i; exact Fin.elim0 i
  | succ m ih =>
    cases m with
    | zero =>
      have h1 : v ∘ σ = v := by
        funext i
        exact congrArg v (Fin.ext (by omega))
      rw [h1]
    | succ m =>
      have h_swap01 : ∀ (w : Fin (m + 2) → E),
          iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (m + 2) f x w := by
        intro w
        let g : E → ℝ := fun z => iteratedFDeriv ℝ m f z (Fin.tail (Fin.tail w))
        have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
          have h_it : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ m f) :=
            hf.iteratedFDeriv_right (WithTop.coe_le_coe.2 le_top)
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) ℝ
            (Fin.tail (Fin.tail w))).contDiff.comp h_it
        have h_eval : ∀ (u : Fin (m + 2) → E), Fin.tail (Fin.tail (u ∘ Equiv.swap 0 1)) = Fin.tail (Fin.tail u) := by
          intro u; funext i
          simp only [Fin.tail, Function.comp_apply]
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])]
        have h_eq : ∀ (u : Fin (m + 2) → E),
            iteratedFDeriv ℝ (m + 2) f x u =
              fderiv ℝ (fun z => fderiv ℝ (fun y => iteratedFDeriv ℝ m f y (Fin.tail (Fin.tail u))) z (u 1)) x (u 0) := by
          intro u
          have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
            (hf.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)).differentiableAt_iteratedFDeriv
              (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top _))
          rw [hdiff1.iteratedFDeriv_succ_apply_left']
          have hfun : (fun z => iteratedFDeriv ℝ (m + 1) f z (Fin.tail u)) =
              fun z => fderiv ℝ (fun y => iteratedFDeriv ℝ m f y (Fin.tail (Fin.tail u))) z (u 1) := by
            ext z
            have hdiff0 : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) z :=
              (hf.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)).differentiableAt_iteratedFDeriv
                (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top _))
            rw [hdiff0.iteratedFDeriv_succ_apply_left']
            rfl
          rw [hfun]
        rw [h_eq (w ∘ Equiv.swap 0 1), h_eq w, h_eval w]
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        have hg_has1 : ∀ y : E, HasFDerivAt g (fderiv ℝ g y) y :=
          fun y => (hg_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
        have hg_has2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
          ((hg_cd.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).differentiable
            (by simp)).differentiableAt.hasFDerivAt
        have hg_symm := second_derivative_symmetric hg_has1 hg_has2 (w 1) (w 0)
        have hfderiv_eq : ∀ v₁ v₂ : E,
            fderiv ℝ (fun z => fderiv ℝ g z v₁) x v₂ = fderiv ℝ (fderiv ℝ g) x v₂ v₁ := by
          intro v₁ v₂
          rw [(hg_has2.clm_apply (hasFDerivAt_const v₁ x)).fderiv]
          simp
        rw [hfderiv_eq (w 0) (w 1), hfderiv_eq (w 1) (w 0), hg_symm]
      have h_tail : ∀ (w : Fin (m + 2) → E) (τ : Equiv.Perm (Fin (m + 1))),
          iteratedFDeriv ℝ (m + 2) f x (Fin.cons (w 0) (Fin.tail w ∘ τ)) =
            iteratedFDeriv ℝ (m + 2) f x w := by
        intro w τ
        have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
          (hf.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)).differentiableAt_iteratedFDeriv
            (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top _))
        rw [hdiff1.iteratedFDeriv_succ_apply_left', hdiff1.iteratedFDeriv_succ_apply_left']
        simp only [Fin.cons_zero, Fin.tail_cons]
        have hfun : (fun z => iteratedFDeriv ℝ (m + 1) f z (Fin.tail w ∘ τ)) =
            fun z => iteratedFDeriv ℝ (m + 1) f z (Fin.tail w) := by
          ext z; exact ih hf z (Fin.tail w) τ
        rw [hfun]
      have h_fix0 : ∀ (w : Fin (m + 2) → E) (ρ : Equiv.Perm (Fin (m + 2))), ρ 0 = 0 →
          iteratedFDeriv ℝ (m + 2) f x (w ∘ ρ) = iteratedFDeriv ℝ (m + 2) f x w := by
        intro w ρ hρ0
        let τ_fun : Fin (m + 1) → Fin (m + 1) := fun i =>
          Fin.pred (ρ i.succ) (fun h => by
            have := ρ.injective (h.trans hρ0.symm)
            exact Fin.succ_ne_zero i this)
        let τ_inv : Fin (m + 1) → Fin (m + 1) := fun i =>
          Fin.pred (ρ.symm i.succ) (fun h => by
            have h0 : ρ 0 = i.succ := by rw [← h]; exact ρ.apply_symm_apply i.succ
            rw [hρ0] at h0
            exact Fin.succ_ne_zero i h0.symm)
        let τ : Equiv.Perm (Fin (m + 1)) :=
          { toFun := τ_fun
            invFun := τ_inv
            left_inv := fun i => by
              ext; simp [τ_fun, τ_inv, Fin.succ_pred]
            right_inv := fun i => by
              ext; simp [τ_fun, τ_inv, Fin.succ_pred] }
        have h_eq_cons : w ∘ ρ = Fin.cons (w 0) (Fin.tail w ∘ τ) := by
          funext i
          cases i using Fin.cases with
          | zero => simp [hρ0]
          | succ j =>
            simp only [Function.comp_apply, Fin.cons_succ, Fin.tail]
            have hne : ρ j.succ ≠ 0 := fun h => Fin.succ_ne_zero j (ρ.injective (h.trans hρ0.symm))
            change w (ρ j.succ) = w ((ρ j.succ).pred hne).succ
            rw [Fin.succ_pred]
        rw [h_eq_cons]
        exact h_tail w τ
      by_cases hσ0 : σ 0 = 0
      · exact h_fix0 v σ hσ0
      · obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hσ0
        let σ' : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 (σ 0) * σ
        have hσ'0 : σ' 0 = 0 := by simp [σ']
        have h_decomp : σ = Equiv.swap 0 (σ 0) * σ' := by
          simp [σ', ← mul_assoc]
        rw [h_decomp]
        change iteratedFDeriv ℝ (m + 2) f x ((v ∘ Equiv.swap 0 (σ 0)) ∘ σ') = iteratedFDeriv ℝ (m + 2) f x v
        rw [h_fix0 (v ∘ Equiv.swap 0 (σ 0)) σ' hσ'0]
        by_cases hk0 : k = 0
        · have hσ0_1 : σ 0 = 1 := by rw [hk, hk0]; rfl
          rw [hσ0_1]
          exact h_swap01 v
        · have hσ0_1 : σ 0 ≠ 1 := fun h => hk0 (Fin.ext (by
            rw [hk, Fin.ext_iff] at h
            exact Nat.succ_inj.1 h))
          have h_conj : Equiv.swap 0 (σ 0) = Equiv.swap 1 (σ 0) * Equiv.swap 0 1 * Equiv.swap 1 (σ 0) := by
            ext i
            rcases eq_or_ne i 0 with rfl | hi0
            · rw [Equiv.swap_apply_left, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one (Ne.symm hσ0), Equiv.swap_apply_left,
                Equiv.swap_apply_left]
            · rcases eq_or_ne i 1 with rfl | hi1
              · rw [Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one.symm hσ0_1.symm, Equiv.Perm.mul_apply,
                  Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne hσ0 hσ0_1, Equiv.swap_apply_right]
              · rcases eq_or_ne i (σ 0) with rfl | hiσ
                · rw [Equiv.swap_apply_right, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                    Equiv.swap_apply_right, Equiv.swap_apply_right,
                    Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one (Ne.symm hσ0)]
                · simp [Equiv.swap_apply_of_ne_of_ne, hi0, hi1, hiσ]
          rw [h_conj]
          have h1 : Equiv.swap 1 (σ 0) (0 : Fin (m + 2)) = 0 := by
            rw [Equiv.swap_apply_of_ne_of_ne (Fin.zero_ne_one) (Ne.symm hσ0)]
          change iteratedFDeriv ℝ (m + 2) f x
            (((v ∘ Equiv.swap 1 (σ 0)) ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 (σ 0)) =
              iteratedFDeriv ℝ (m + 2) f x v
          rw [h_fix0 _ (Equiv.swap 1 (σ 0)) h1, h_swap01, h_fix0 v (Equiv.swap 1 (σ 0)) h1]

lemma continuousMultilinearMap_contDiff_diag_same.{u} {E : Type u} {F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ) (A : E [×m]→L[ℝ] F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : E => A (fun _ => z)) := by
  induction m generalizing F with
  | zero =>
    have hconst : (fun z : E => A (fun _ => z)) = fun _ => A 0 := by
      ext z; congr 1; funext i; exact Fin.elim0 i
    rw [hconst]; exact contDiff_const
  | succ m ih =>
    rw [contDiff_infty_iff_fderiv]
    refine ⟨fun z => ((A.hasFDerivAt (fun _ => z)).comp z
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E).hasFDerivAt).differentiableAt, ?_⟩
    let mk_w : Fin (m + 1) → (Fin m → E) → (E →L[ℝ] F) := fun i w =>
      LinearMap.mkContinuous
        { toFun := fun v => A ((Fin.cons v w) ∘ Equiv.swap 0 i)
          map_add' := fun v₁ v₂ => by
            have h_eq : (Fin.cons (v₁ + v₂) w) ∘ Equiv.swap 0 i =
                Function.update ((Fin.cons v₁ w) ∘ Equiv.swap 0 i) i (v₁ + v₂) := by
              funext t
              rcases eq_or_ne t i with rfl | hti
              · simp
              · rw [Function.update_of_ne hti]
                simp only [Function.comp_apply]
                cases h : Equiv.swap 0 i t using Fin.cases with
                | zero =>
                  exfalso; apply hti
                  exact (Equiv.swap 0 i).injective (by simpa using h)
                | succ j => simp
            have h_eq1 : Function.update ((Fin.cons v₁ w) ∘ Equiv.swap 0 i) i v₁ =
                (Fin.cons v₁ w) ∘ Equiv.swap 0 i := by
              funext t
              rcases eq_or_ne t i with rfl | hti <;> simp [Function.update_of_ne, *]
            have h_eq2 : (Fin.cons v₂ w) ∘ Equiv.swap 0 i =
                Function.update ((Fin.cons v₁ w) ∘ Equiv.swap 0 i) i v₂ := by
              funext t
              rcases eq_or_ne t i with rfl | hti
              · simp
              · rw [Function.update_of_ne hti]
                simp only [Function.comp_apply]
                cases h : Equiv.swap 0 i t using Fin.cases with
                | zero =>
                  exfalso; apply hti
                  exact (Equiv.swap 0 i).injective (by simpa using h)
                | succ j => simp
            rw [h_eq, h_eq2, A.map_update_add, h_eq1]
          map_smul' := fun c v => by
            have h_eq : (Fin.cons (c • v) w) ∘ Equiv.swap 0 i =
                Function.update ((Fin.cons v w) ∘ Equiv.swap 0 i) i (c • v) := by
              funext t
              rcases eq_or_ne t i with rfl | hti
              · simp
              · rw [Function.update_of_ne hti]
                simp only [Function.comp_apply]
                cases h : Equiv.swap 0 i t using Fin.cases with
                | zero =>
                  exfalso; apply hti
                  exact (Equiv.swap 0 i).injective (by simpa using h)
                | succ j => simp
            have h_eq1 : Function.update ((Fin.cons v w) ∘ Equiv.swap 0 i) i v =
                (Fin.cons v w) ∘ Equiv.swap 0 i := by
              funext t
              rcases eq_or_ne t i with rfl | hti <;> simp [Function.update_of_ne, *]
            rw [h_eq, A.map_update_smul, h_eq1]; rfl }
        (‖A‖ * ∏ t : Fin m, ‖w t‖)
        (fun v => by
          refine le_trans (A.le_opNorm _) ?_
          have hprod : (∏ t : Fin (m + 1), ‖((Fin.cons v w) ∘ Equiv.swap 0 i) t‖) =
              (∏ t : Fin m, ‖w t‖) * ‖v‖ := by
            let fw : Fin (m + 1) → E := Fin.cons v w
            change (∏ t : Fin (m + 1), ‖fw (Equiv.swap 0 i t)‖) = (∏ t : Fin m, ‖w t‖) * ‖v‖
            rw [Fintype.prod_equiv (Equiv.swap 0 i) (fun t => ‖fw (Equiv.swap 0 i t)‖)
              (fun s => ‖fw s‖) (fun _ => rfl)]
            rw [Fin.prod_univ_succ]
            simp [fw, mul_comm]
          rw [hprod]; ring_nf; exact le_rfl)
    let A_i : Fin (m + 1) → (E [×m]→L[ℝ] (E →L[ℝ] F)) := fun i =>
      MultilinearMap.mkContinuous
        { toFun := mk_w i
          map_update_add' := fun w t x y => by
            ext v
            change A ((Fin.cons v (Function.update w t (x + y))) ∘ Equiv.swap 0 i) =
              A ((Fin.cons v (Function.update w t x)) ∘ Equiv.swap 0 i) +
                A ((Fin.cons v (Function.update w t y)) ∘ Equiv.swap 0 i)
            have hupd : ∀ u : E, (Fin.cons v (Function.update w t u)) ∘ Equiv.swap 0 i =
                Function.update ((Fin.cons v w) ∘ Equiv.swap 0 i) (Equiv.swap 0 i t.succ) u := by
              intro u; funext s
              rcases eq_or_ne s (Equiv.swap 0 i t.succ) with rfl | hs
              · simp
              · rw [Function.update_of_ne hs]
                simp only [Function.comp_apply]
                cases h : Equiv.swap 0 i s using Fin.cases with
                | zero => simp
                | succ j =>
                  have hj : j ≠ t := by
                    intro hjt; subst hjt; apply hs
                    exact (Equiv.swap 0 i).injective (by simpa using h)
                  simp [Function.update_of_ne hj]
            rw [hupd, hupd, hupd, A.map_update_add]
          map_update_smul' := fun w t c x => by
            ext v
            change A ((Fin.cons v (Function.update w t (c • x))) ∘ Equiv.swap 0 i) =
              c • A ((Fin.cons v (Function.update w t x)) ∘ Equiv.swap 0 i)
            have hupd : ∀ u : E, (Fin.cons v (Function.update w t u)) ∘ Equiv.swap 0 i =
                Function.update ((Fin.cons v w) ∘ Equiv.swap 0 i) (Equiv.swap 0 i t.succ) u := by
              intro u; funext s
              rcases eq_or_ne s (Equiv.swap 0 i t.succ) with rfl | hs
              · simp
              · rw [Function.update_of_ne hs]
                simp only [Function.comp_apply]
                cases h : Equiv.swap 0 i s using Fin.cases with
                | zero => simp
                | succ j =>
                  have hj : j ≠ t := by
                    intro hjt; subst hjt; apply hs
                    exact (Equiv.swap 0 i).injective (by simpa using h)
                  simp [Function.update_of_ne hj]
            rw [hupd, hupd, A.map_update_smul] }
        ‖A‖
        (fun w => by
          change ‖mk_w i w‖ ≤ ‖A‖ * ∏ t : Fin m, ‖w t‖
          dsimp only [mk_w]
          exact LinearMap.mkContinuous_norm_le _
            (mul_nonneg (norm_nonneg A) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) _)
    have h_fderiv : (fun z : E => fderiv ℝ (fun w : E => A (fun _ => w)) z) =
        fun z : E => ∑ i : Fin (m + 1), A_i i (fun _ => z) := by
      ext z v
      let diag : E →L[ℝ] (Fin (m + 1) → E) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E
      have hhas : HasFDerivAt (fun w : E => A (fun _ => w))
          ((A.linearDeriv (fun _ => z)).comp diag) z :=
        (A.hasFDerivAt (fun _ => z)).comp z diag.hasFDerivAt
      have h_sum_app : ∀ (S : Finset (Fin (m + 1))) (g : Fin (m + 1) → E →L[ℝ] F),
          (∑ i ∈ S, g i) v = ∑ i ∈ S, g i v := fun S g => by
        classical
        induction S using Finset.induction_on with
        | empty => rfl
        | insert a S ha ihS => simp [Finset.sum_insert ha, ihS]
      rw [hhas.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply,
        h_sum_app]
      simp only [diag, ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change A (Function.update (fun _ => z) i v) = A ((Fin.cons v (fun _ => z)) ∘ Equiv.swap 0 i)
      congr 1; funext t
      rcases eq_or_ne t i with rfl | hti
      · simp
      · rw [Function.update_of_ne hti]
        have hne0 : Equiv.swap 0 i t ≠ 0 := by
          intro h; apply hti; exact (Equiv.swap 0 i).injective (by simpa using h)
        obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hne0
        simp [hj]
    change ContDiff ℝ (⊤ : ℕ∞) (fun z : E => fderiv ℝ (fun w : E => A (fun _ => w)) z)
    rw [h_fderiv]
    exact ContDiff.sum fun i _ => ih (F := E →L[ℝ] F) (A_i i)

lemma continuousMultilinearMap_contDiff_diag.{u} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (A : E [×m]→L[ℝ] ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : E => A (fun _ => z)) := by
  let upL : ℝ →L[ℝ] ULift.{u} ℝ :=
    { toFun := ULift.up
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_uliftUp }
  let downL : ULift.{u} ℝ →L[ℝ] ℝ :=
    { toFun := ULift.down
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_uliftDown }
  exact downL.contDiff.comp (continuousMultilinearMap_contDiff_diag_same m (upL.compContinuousMultilinearMap A))

lemma iteratedFDeriv_symm_pow_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (A : E [×m]→L[ℝ] ℝ)
    (hA : ∀ u (σ : Equiv.Perm (Fin m)), A (u ∘ σ) = A u)
    (j : ℕ) (hj : j ≠ m) :
    iteratedFDeriv ℝ j (fun z : E => A (fun _ => z)) 0 = 0 := by
  induction m generalizing j with
  | zero =>
    have hj_pos : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hj
    have hconst : (fun z : E => A (fun _ => z)) = fun _ => A 0 := by
      ext z; congr 1; funext i; exact Fin.elim0 i
    rw [hconst, iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (F := ℝ) hj (A 0)]
    rfl
  | succ m ih =>
    cases j with
    | zero =>
      ext u
      simp only [iteratedFDeriv_zero_apply, zero_apply]
      exact A.map_coord_zero 0 rfl
    | succ j =>
      have hj' : j ≠ m := fun h => hj (congrArg Nat.succ h)
      ext u
      rw [iteratedFDeriv_succ_apply_right, zero_apply]
      let v := u (Fin.last j)
      have hfderiv : ∀ z : E,
          fderiv ℝ (fun w : E => A (fun _ => w)) z v = (m + 1 : ℝ) * (A.curryLeft v) (fun _ => z) := by
        intro z
        let diag : E →L[ℝ] (Fin (m + 1) → E) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E
        have hhas : HasFDerivAt (fun w : E => A (fun _ => w))
            ((A.linearDeriv (fun _ => z)).comp diag) z :=
          (A.hasFDerivAt (fun _ => z)).comp z diag.hasFDerivAt
        rw [hhas.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
        simp only [diag, ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply]
        have hterm : ∀ i : Fin (m + 1),
            A (Function.update (fun _ => z) i v) = (A.curryLeft v) (fun _ => z) := by
          intro i
          rw [ContinuousMultilinearMap.curryLeft_apply]
          have heq : Function.update (fun _ : Fin (m + 1) => z) i v =
              (Fin.cons v (fun _ : Fin m => z)) ∘ Equiv.swap 0 i := by
            funext t
            rcases eq_or_ne t i with rfl | hti
            · simp [Equiv.swap_apply_right]
            · rw [Function.update_of_ne hti]
              have hne0 : Equiv.swap 0 i t ≠ 0 := by
                intro h; apply hti; exact (Equiv.swap 0 i).injective (by simpa using h)
              obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hne0
              simp [hj]
          rw [heq, hA]
        simp [hterm, Finset.sum_const, nsmul_eq_mul]
      have h_eval : iteratedFDeriv ℝ j (fun z => fderiv ℝ (fun w => A (fun _ => w)) z) 0 (Fin.init u) v =
          iteratedFDeriv ℝ j (fun z => fderiv ℝ (fun w => A (fun _ => w)) z v) 0 (Fin.init u) := by
        let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
        have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun z : E => fderiv ℝ (fun w => A (fun _ => w)) z) := by
          have hA_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : E => A (fun _ => w)) :=
            continuousMultilinearMap_contDiff_diag (m + 1) A
          exact hA_cd.fderiv_right (WithTop.coe_le_coe.2 le_top)
        have hcomp := ev.iteratedFDeriv_comp_left hcd.contDiffAt (i := j) (WithTop.coe_le_coe.2 le_top) (x := (0 : E))
        exact (congrArg (fun M => M (Fin.init u)) hcomp).symm
      rw [h_eval]
      have hfun : (fun z => fderiv ℝ (fun w => A (fun _ => w)) z v) =
          (m + 1 : ℝ) • (fun z => (A.curryLeft v) (fun _ => z)) := by
        ext z; exact hfderiv z
      rw [hfun, iteratedFDeriv_const_smul_apply]
      · have h_curry_symm : ∀ w (σ : Equiv.Perm (Fin m)), (A.curryLeft v) (w ∘ σ) = (A.curryLeft v) w := by
          intro w σ
          simp only [ContinuousMultilinearMap.curryLeft_apply]
          let σ' : Equiv.Perm (Fin (m + 1)) :=
            { toFun := Fin.cases 0 (fun i => (σ i).succ)
              invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
              left_inv := fun i => by cases i using Fin.cases <;> simp
              right_inv := fun i => by cases i using Fin.cases <;> simp }
          have h_eq : Fin.cons v (w ∘ σ) = (Fin.cons v w) ∘ σ' := by
            funext i; cases i using Fin.cases <;> simp [σ']
          rw [h_eq, hA]
        rw [ih (A.curryLeft v) h_curry_symm j hj']
        simp
      · exact (continuousMultilinearMap_contDiff_diag m (A.curryLeft v)).contDiffAt.of_le
          (WithTop.coe_le_coe.2 le_top)

lemma iteratedFDeriv_symm_pow_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (A : E [×m]→L[ℝ] ℝ)
    (hA : ∀ u (σ : Equiv.Perm (Fin m)), A (u ∘ σ) = A u) :
    iteratedFDeriv ℝ m (fun z : E => A (fun _ => z)) 0 = (Nat.factorial m : ℝ) • A := by
  induction m with
  | zero =>
    ext u
    simp only [Nat.factorial_zero, Nat.cast_one, one_smul, iteratedFDeriv_zero_apply]
    congr 1; funext i; exact Fin.elim0 i
  | succ m ih =>
    ext u
    rw [iteratedFDeriv_succ_apply_right, smul_apply, smul_eq_mul]
    let v := u (Fin.last m)
    have hfderiv : ∀ z : E,
        fderiv ℝ (fun w : E => A (fun _ => w)) z v = (m + 1 : ℝ) * (A.curryLeft v) (fun _ => z) := by
      intro z
      let diag : E →L[ℝ] (Fin (m + 1) → E) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E
      have hhas : HasFDerivAt (fun w : E => A (fun _ => w))
          ((A.linearDeriv (fun _ => z)).comp diag) z :=
        (A.hasFDerivAt (fun _ => z)).comp z diag.hasFDerivAt
      rw [hhas.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
      simp only [diag, ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply]
      have hterm : ∀ i : Fin (m + 1),
          A (Function.update (fun _ => z) i v) = (A.curryLeft v) (fun _ => z) := by
        intro i
        rw [ContinuousMultilinearMap.curryLeft_apply]
        have heq : Function.update (fun _ : Fin (m + 1) => z) i v =
            (Fin.cons v (fun _ : Fin m => z)) ∘ Equiv.swap 0 i := by
          funext t
          rcases eq_or_ne t i with rfl | hti
          · simp [Equiv.swap_apply_right]
          · rw [Function.update_of_ne hti]
            have hne0 : Equiv.swap 0 i t ≠ 0 := by
              intro h; apply hti; exact (Equiv.swap 0 i).injective (by simpa using h)
            obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hne0
            simp [hj]
        rw [heq, hA]
      simp [hterm, Finset.sum_const, nsmul_eq_mul]
    have h_eval : iteratedFDeriv ℝ m (fun z => fderiv ℝ (fun w => A (fun _ => w)) z) 0 (Fin.init u) v =
        iteratedFDeriv ℝ m (fun z => fderiv ℝ (fun w => A (fun _ => w)) z v) 0 (Fin.init u) := by
      let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun z : E => fderiv ℝ (fun w => A (fun _ => w)) z) := by
        have hA_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : E => A (fun _ => w)) :=
          continuousMultilinearMap_contDiff_diag (m + 1) A
        exact hA_cd.fderiv_right (WithTop.coe_le_coe.2 le_top)
      have hcomp := ev.iteratedFDeriv_comp_left hcd.contDiffAt (i := m) (WithTop.coe_le_coe.2 le_top) (x := (0 : E))
      exact (congrArg (fun M => M (Fin.init u)) hcomp).symm
    rw [h_eval]
    have hfun : (fun z => fderiv ℝ (fun w => A (fun _ => w)) z v) =
        (m + 1 : ℝ) • (fun z => (A.curryLeft v) (fun _ => z)) := by
      ext z; exact hfderiv z
    rw [hfun, iteratedFDeriv_const_smul_apply]
    · have h_curry_symm : ∀ w (σ : Equiv.Perm (Fin m)), (A.curryLeft v) (w ∘ σ) = (A.curryLeft v) w := by
        intro w σ
        simp only [ContinuousMultilinearMap.curryLeft_apply]
        let σ' : Equiv.Perm (Fin (m + 1)) :=
          { toFun := Fin.cases 0 (fun i => (σ i).succ)
            invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
            left_inv := fun i => by cases i using Fin.cases <;> simp
            right_inv := fun i => by cases i using Fin.cases <;> simp }
        have h_eq : Fin.cons v (w ∘ σ) = (Fin.cons v w) ∘ σ' := by
          funext i; cases i using Fin.cases <;> simp [σ']
        rw [h_eq, hA]
      rw [ih (A.curryLeft v) h_curry_symm]
      simp only [smul_apply, ContinuousMultilinearMap.curryLeft_apply, smul_eq_mul]
      have h_cons : A (Fin.cons v (Fin.init u)) = A u := by
        let σ_rot : Equiv.Perm (Fin (m + 1)) :=
          { toFun := Fin.cases (Fin.last m) Fin.castSucc
            invFun := fun i => if h : i = Fin.last m then 0 else
              Fin.succ ⟨i.1, Nat.lt_of_le_of_ne (Fin.is_le i) (by intro h'; exact h (Fin.ext h'))⟩
            left_inv := fun i => by
              cases i using Fin.cases with
              | zero => simp
              | succ j => simp [Fin.ne_of_lt (Fin.castSucc_lt_last j)]
            right_inv := fun i => by
              by_cases h : i = Fin.last m
              · simp [h]
              · simp [h] }
        have h_eq : Fin.cons v (Fin.init u) = u ∘ σ_rot := by
          funext i
          cases i using Fin.cases with
          | zero => simp [σ_rot, v]
          | succ j => simp [σ_rot, Fin.init]
        rw [h_eq, hA]
      rw [h_cons, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      ring
    · exact (continuousMultilinearMap_contDiff_diag m (A.curryLeft v)).contDiffAt.of_le
        (WithTop.coe_le_coe.2 le_top)

/-- The degree-`k` Taylor polynomial of `f : SmoothFun E` at `x₀`. -/
noncomputable def taylorPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SmoothFun E) (x₀ : E) (k : ℕ) : SmoothFun E where
  toFun y := ∑ j ∈ Finset.range (k + 1),
    (1 / (Nat.factorial j : ℝ)) * iteratedFDeriv ℝ j f x₀ (fun _ => y - x₀)
  contDiff_toFun := by
    refine ContDiff.sum fun j _ => ?_
    refine contDiff_const.mul ?_
    exact (continuousMultilinearMap_contDiff_diag j (iteratedFDeriv ℝ j f x₀)).comp
      (contDiff_id.sub contDiff_const)

lemma iteratedFDeriv_taylorPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SmoothFun E) (x₀ : E) (k j : ℕ) (hj : j ≤ k) :
    iteratedFDeriv ℝ j (taylorPoly f x₀ k) x₀ = iteratedFDeriv ℝ j f x₀ := by
  have hsum : (taylorPoly f x₀ k : E → ℝ) =
      fun y => ∑ m ∈ Finset.range (k + 1),
        (1 / (Nat.factorial m : ℝ)) * iteratedFDeriv ℝ m f x₀ (fun _ => y - x₀) := rfl
  rw [hsum, iteratedFDeriv_sum]
  · have h_term : ∀ m ∈ Finset.range (k + 1),
        iteratedFDeriv ℝ j (fun y => (1 / (Nat.factorial m : ℝ)) * iteratedFDeriv ℝ m f x₀ (fun _ => y - x₀)) x₀ =
          if m = j then iteratedFDeriv ℝ j f x₀ else 0 := by
      intro m _
      have hcd_m : ContDiff ℝ (⊤ : ℕ∞) (fun y => iteratedFDeriv ℝ m f x₀ (fun _ => y - x₀)) :=
        (continuousMultilinearMap_contDiff_diag m (iteratedFDeriv ℝ m f x₀)).comp
          (contDiff_id.sub contDiff_const)
      change iteratedFDeriv ℝ j ((1 / (Nat.factorial m : ℝ)) • fun y => iteratedFDeriv ℝ m f x₀ (fun _ => y - x₀)) x₀ = _
      rw [iteratedFDeriv_const_smul_apply (hcd_m.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
      have h_shift : iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ m f x₀ (fun _ => y - x₀)) x₀ =
          iteratedFDeriv ℝ j (fun z => iteratedFDeriv ℝ m f x₀ (fun _ => z)) 0 := by
        ext u
        have h_aff := iteratedFDeriv_affine_smul
          (continuousMultilinearMap_contDiff_diag m (iteratedFDeriv ℝ m f x₀))
          (1 : ℝ) (-x₀) j x₀ u
        simpa [sub_eq_add_neg] using h_aff
      rw [h_shift]
      by_cases hmj : m = j
      · subst hmj
        simp only [↓reduceIte]
        rw [iteratedFDeriv_symm_pow_eq m _ (iteratedFDeriv_perm f.contDiff_toFun m x₀),
          smul_smul, one_div_mul_cancel (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)), one_smul]
      · simp only [hmj, ↓reduceIte]
        rw [iteratedFDeriv_symm_pow_ne m _ (iteratedFDeriv_perm f.contDiff_toFun m x₀) j (Ne.symm hmj),
          smul_zero]
    rw [Finset.sum_apply, Finset.sum_congr rfl h_term, Finset.sum_ite_eq']
    simp [Nat.lt_succ_of_le hj]
  · intro m _
    exact (contDiff_const.mul ((continuousMultilinearMap_contDiff_diag m (iteratedFDeriv ℝ m f x₀)).comp
      (contDiff_id.sub contDiff_const))).of_le (WithTop.coe_le_coe.2 le_top)

/-- **Peetre's theorem (local differential operator representation)**:
On `E = EuclideanSpace ℝ (Fin n)`, if `L : SmoothFun E →ₗ[ℝ] SmoothFun E` is support-non-increasing
(`tsupport (L f) ⊆ tsupport f`), then for every compact set `K ⊆ E`, there exist a finite order
`k : ℕ` and smooth coefficient functions `a : (j : Fin (k + 1)) → (Fin j → Fin n) → SmoothFun E`
such that for all `x ∈ K` and `f : SmoothFun E`,
`(L f) x = ∑ j : Fin (k + 1), ∑ ι : Fin j → Fin n, a j ι x * iteratedFDeriv ℝ j f x (fun t => single (ι t) 1)`. -/
theorem peetre_theorem {n : ℕ}
    (L : SmoothFun (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] SmoothFun (EuclideanSpace ℝ (Fin n)))
    (hloc : ∀ f, tsupport (L f : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ tsupport (f : EuclideanSpace ℝ (Fin n) → ℝ))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    ∃ (k : ℕ) (a : (j : Fin (k + 1)) → (Fin j.1 → Fin n) → SmoothFun (EuclideanSpace ℝ (Fin n))),
      ∀ x ∈ K, ∀ f : SmoothFun (EuclideanSpace ℝ (Fin n)),
        (L f) x = ∑ j : Fin (k + 1), ∑ ι : Fin j.1 → Fin n,
          a j ι x * iteratedFDeriv ℝ j.1 f x (fun t => EuclideanSpace.single (ι t) (1 : ℝ)) := by
  obtain ⟨k, hk⟩ := peetre_bounded_order L hloc hK
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i (1 : ℝ)
  let monom : ∀ (j : ℕ) (ι : Fin j → Fin n) (S : Finset (Fin j)),
      SmoothFun (EuclideanSpace ℝ (Fin n)) := fun j ι S =>
    ⟨fun y => ∏ t ∈ S, y (ι t),
      contDiff_prod fun t _ => (EuclideanSpace.proj (ι t)).contDiff (𝕜 := ℝ) (n := (⊤ : ℕ∞))⟩
  let a : (j : Fin (k + 1)) → (Fin j.1 → Fin n) → SmoothFun (EuclideanSpace ℝ (Fin n)) :=
    fun j ι =>
      ⟨fun x => (1 / (Nat.factorial j.1 : ℝ)) * ∑ S : Finset (Fin j.1),
          ((-1 : ℝ) ^ (j.1 - S.card) * ∏ t ∈ Sᶜ, x (ι t)) * (L (monom j.1 ι S)) x,
        contDiff_const.mul (ContDiff.sum fun S _ =>
          ((contDiff_const.mul (contDiff_prod fun t _ => (EuclideanSpace.proj (ι t)).contDiff (𝕜 := ℝ) (n := (⊤ : ℕ∞)))).mul
            (L (monom j.1 ι S)).contDiff_toFun))⟩
  refine ⟨k, a, fun x hxK f => ?_⟩
  have hvan : (L (f - taylorPoly f x k)) x = 0 := by
    refine hk x hxK (f - taylorPoly f x k) fun j hj => ?_
    have hsub : ((f - taylorPoly f x k : SmoothFun _) : EuclideanSpace ℝ (Fin n) → ℝ) =
        (f : _ → ℝ) - (taylorPoly f x k : _ → ℝ) := rfl
    rw [hsub, iteratedFDeriv_sub
      (f.contDiff_toFun.of_le (WithTop.coe_le_coe.2 le_top))
      ((taylorPoly f x k).contDiff_toFun.of_le (WithTop.coe_le_coe.2 le_top)),
      Pi.sub_apply, iteratedFDeriv_taylorPoly f x k j hj, sub_self]
  rw [map_sub, SmoothFun.coe_sub, Pi.sub_apply, sub_eq_zero] at hvan
  rw [hvan]
  have h_taylor_expand : taylorPoly f x k =
      ∑ j : Fin (k + 1), ∑ ι : Fin j.1 → Fin n,
        ((1 / (Nat.factorial j.1 : ℝ)) * iteratedFDeriv ℝ j.1 f x (fun t => e (ι t))) •
          ∑ S : Finset (Fin j.1),
            ((-1 : ℝ) ^ (j.1 - S.card) * ∏ t ∈ Sᶜ, x (ι t)) • monom j.1 ι S := by
    ext y
    change (∑ j ∈ Finset.range (k + 1),
      (1 / (Nat.factorial j : ℝ)) * iteratedFDeriv ℝ j f x (fun _ => y - x)) = _
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [SmoothFun.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_basis : y - x = ∑ i : Fin n, (y i - x i) • e i := by
      ext i
      simp [e, Pi.single_apply]
    have h_multilin : iteratedFDeriv ℝ j.1 f x (fun _ => y - x) =
        ∑ ι : Fin j.1 → Fin n,
          iteratedFDeriv ℝ j.1 f x (fun t => e (ι t)) * ∏ t : Fin j.1, (y (ι t) - x (ι t)) := by
      conv_lhs => rw [h_basis]
      rw [ContinuousMultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
    have h_prod_expand : ∀ ι : Fin j.1 → Fin n,
        (∏ t : Fin j.1, (y (ι t) - x (ι t))) =
          ∑ S : Finset (Fin j.1),
            ((-1 : ℝ) ^ (j.1 - S.card) * ∏ t ∈ Sᶜ, x (ι t)) * ∏ t ∈ S, y (ι t) := by
      intro ι
      have h_sub : (fun t : Fin j.1 => y (ι t) - x (ι t)) = fun t => y (ι t) + (-x (ι t)) := by
        ext t; exact sub_eq_add_neg _ _
      rw [h_sub, Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      have h_sdiff : Finset.univ \ S = Sᶜ := rfl
      rw [h_sdiff, Finset.prod_neg]
      simp [Finset.card_compl, Fintype.card_fin]
      ring
    simp only [h_multilin, h_prod_expand, SmoothFun.coe_sum, Finset.sum_apply, SmoothFun.coe_smul, monom]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  rw [h_taylor_expand]
  simp only [map_sum, map_smul, SmoothFun.coe_sum, Finset.sum_apply, SmoothFun.coe_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ι _ => ?_
  dsimp only [a, e]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

end DifferentialOperator

end PeetreTheorem
