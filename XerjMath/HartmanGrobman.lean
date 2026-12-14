module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Hartman-Grobman Theorem (Discrete Hyperbolic Conjugacy)

This file formalizes the discrete Hartman-Grobman theorem in `XerjMath/HartmanGrobman.lean`:
- `HartmanGrobman.perturbedHomeomorph`: for a hyperbolic linear isomorphism
  `A = A_s × A_u` on `E_s × E_u` and a Lipschitz perturbation `g` with `L * ‖A⁻¹‖ < 1`,
  `A + g` is a homeomorphism `(E_s × E_u) ≃ₜ (E_s × E_u)`.
- `HartmanGrobman.hartman_grobman`: when `g` is bounded and `L` is sufficiently small
  (`L * max 1 ‖A_u⁻¹‖ < 1 - max ‖A_s‖ ‖A_u⁻¹‖` and `L * ‖A⁻¹‖ < 1`), there exists a
  homeomorphism `h : (E_s × E_u) ≃ₜ (E_s × E_u)` with `h - id` bounded such that
  `∀ x, h (A x + g x) = A (h x)`.
-/

public section

namespace HartmanGrobman

open BoundedContinuousFunction

private theorem norm_prod_le {E_s E_u : Type*} [NormedAddCommGroup E_s] [NormedAddCommGroup E_u]
    {a : E_s} {b : E_u} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) :
    ‖(a, b)‖ ≤ c := by
  rw [Prod.norm_def]
  exact max_le ha hb

/-- Product of two continuous linear equivalences on `E_s × E_u`. -/
@[expose] def prodCLE {E_s E_u : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s]
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
    (A_s : E_s ≃L[ℝ] E_s) (A_u : E_u ≃L[ℝ] E_u) :
    (E_s × E_u) ≃L[ℝ] (E_s × E_u) where
  toFun x := (A_s x.1, A_u x.2)
  invFun x := (A_s.symm x.1, A_u.symm x.2)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  continuous_toFun := (A_s.continuous.comp continuous_fst).prodMk (A_u.continuous.comp continuous_snd)
  continuous_invFun := (A_s.symm.continuous.comp continuous_fst).prodMk (A_u.symm.continuous.comp continuous_snd)

@[simp] theorem prodCLE_apply {E_s E_u : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s]
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
    (A_s : E_s ≃L[ℝ] E_s) (A_u : E_u ≃L[ℝ] E_u) (x : E_s × E_u) :
    prodCLE A_s A_u x = (A_s x.1, A_u x.2) := rfl

@[simp] theorem prodCLE_symm_apply {E_s E_u : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s]
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
    (A_s : E_s ≃L[ℝ] E_s) (A_u : E_u ≃L[ℝ] E_u) (x : E_s × E_u) :
    (prodCLE A_s A_u).symm x = (A_s.symm x.1, A_u.symm x.2) := rfl

variable {E_s E_u : Type*}
  [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [CompleteSpace E_s]
  [NormedAddCommGroup E_u] [NormedSpace ℝ E_u] [CompleteSpace E_u]

/-- For a continuous linear equivalence `A : E ≃L[ℝ] E` and a Lipschitz perturbation `g : E → E`
with `L * ‖(A.symm : E →L[ℝ] E)‖ < 1`, the map `x ↦ A x + g x` is a homeomorphism `E ≃ₜ E`
with Lipschitz inverse. -/
@[expose] noncomputable def perturbedHomeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E ≃L[ℝ] E) (g : E → E) (L : ℝ) (hL0 : 0 ≤ L)
    (hg_lip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hL_small : L * ‖(A.symm : E →L[ℝ] E)‖ < 1) :
    E ≃ₜ E :=
  let K_real : ℝ := L * ‖(A.symm : E →L[ℝ] E)‖
  let hK0 : 0 ≤ K_real := mul_nonneg hL0 (norm_nonneg _)
  let K : NNReal := ⟨K_real, hK0⟩
  let step : E → E → E := fun y x => A.symm (y - g x)
  let h_contr : ∀ y : E, ContractingWith K (step y) := fun y => by
    refine ⟨hL_small, LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_⟩
    simp only [dist_eq_norm, step]
    rw [← map_sub]
    have h_sub : (y - g x₁) - (y - g x₂) = -(g x₁ - g x₂) := by abel
    rw [h_sub, map_neg, norm_neg]
    calc ‖A.symm (g x₁ - g x₂)‖
        ≤ ‖(A.symm : E →L[ℝ] E)‖ * ‖g x₁ - g x₂‖ := (A.symm : E →L[ℝ] E).le_opNorm _
      _ ≤ ‖(A.symm : E →L[ℝ] E)‖ * (L * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (hg_lip x₁ x₂) (norm_nonneg _)
      _ = (K : ℝ) * ‖x₁ - x₂‖ := by rw [← mul_assoc, mul_comm ‖(A.symm : E →L[ℝ] E)‖ L]; rfl
  let invFun : E → E := fun y => (h_contr y).fixedPoint (step y)
  let h_left : Function.LeftInverse invFun (fun x => A x + g x) := fun x => by
    have hx_fix : step (A x + g x) x = x := by
      simp only [step]
      have : A x + g x - g x = A x := add_sub_cancel_right _ _
      rw [this, A.symm_apply_apply]
    exact ((h_contr (A x + g x)).fixedPoint_unique hx_fix).symm
  let h_right : Function.RightInverse invFun (fun x => A x + g x) := fun y => by
    have h_fix : step y (invFun y) = invFun y := (h_contr y).fixedPoint_isFixedPt
    have h_app : A (step y (invFun y)) = A (invFun y) := congrArg A h_fix
    simp only [step, A.apply_symm_apply] at h_app
    exact (eq_add_of_sub_eq h_app).symm
  let hg_cont : Continuous g :=
    (LipschitzWith.of_dist_le_mul (K := (⟨L, hL0⟩ : NNReal)) fun a b => by
      simp only [dist_eq_norm]; exact hg_lip a b).continuous
  let hf_cont : Continuous (fun x => A x + g x) := A.continuous.add hg_cont
  let hinv_cont : Continuous invFun := by
    have h_lip : ∀ y₁ y₂ : E, (1 - K_real) * ‖invFun y₁ - invFun y₂‖ ≤
        ‖(A.symm : E →L[ℝ] E)‖ * ‖y₁ - y₂‖ := by
      intro y₁ y₂
      have h1 : step y₁ (invFun y₁) = invFun y₁ := (h_contr y₁).fixedPoint_isFixedPt
      have h2 : step y₂ (invFun y₂) = invFun y₂ := (h_contr y₂).fixedPoint_isFixedPt
      have h_ineq : ‖invFun y₁ - invFun y₂‖ ≤
          ‖(A.symm : E →L[ℝ] E)‖ * ‖y₁ - y₂‖ + K_real * ‖invFun y₁ - invFun y₂‖ := by
        conv_lhs => rw [← h1, ← h2]
        simp only [step, ← map_sub]
        have h_split : (y₁ - g (invFun y₁)) - (y₂ - g (invFun y₂)) =
            (y₁ - y₂) - (g (invFun y₁) - g (invFun y₂)) := by abel
        rw [h_split, map_sub]
        calc ‖A.symm (y₁ - y₂) - A.symm (g (invFun y₁) - g (invFun y₂))‖
            ≤ ‖A.symm (y₁ - y₂)‖ + ‖A.symm (g (invFun y₁) - g (invFun y₂))‖ := norm_sub_le _ _
          _ ≤ ‖(A.symm : E →L[ℝ] E)‖ * ‖y₁ - y₂‖ +
              ‖(A.symm : E →L[ℝ] E)‖ * ‖g (invFun y₁) - g (invFun y₂)‖ :=
              add_le_add ((A.symm : E →L[ℝ] E).le_opNorm _) ((A.symm : E →L[ℝ] E).le_opNorm _)
          _ ≤ ‖(A.symm : E →L[ℝ] E)‖ * ‖y₁ - y₂‖ +
              ‖(A.symm : E →L[ℝ] E)‖ * (L * ‖invFun y₁ - invFun y₂‖) :=
              add_le_add_right (mul_le_mul_of_nonneg_left (hg_lip _ _) (norm_nonneg _)) _
          _ = ‖(A.symm : E →L[ℝ] E)‖ * ‖y₁ - y₂‖ + K_real * ‖invFun y₁ - invFun y₂‖ := by
              dsimp [K_real]; ring
      linarith
    have h_pos : 0 < 1 - K_real := sub_pos.mpr hL_small
    refine (LipschitzWith.of_dist_le_mul (K := (⟨‖(A.symm : E →L[ℝ] E)‖ / (1 - K_real),
      div_nonneg (norm_nonneg _) h_pos.le⟩ : NNReal)) fun y₁ y₂ => ?_).continuous
    simp only [dist_eq_norm]
    change ‖invFun y₁ - invFun y₂‖ ≤ (‖(A.symm : E →L[ℝ] E)‖ / (1 - K_real)) * ‖y₁ - y₂‖
    rw [div_mul_eq_mul_div, le_div_iff₀ h_pos]
    linarith [h_lip y₁ y₂]
  ⟨⟨fun x => A x + g x, invFun, h_left, h_right⟩, hf_cont, hinv_cont⟩

@[simp]
theorem perturbedHomeomorph_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E ≃L[ℝ] E) (g : E → E) (L : ℝ) (hL0 : 0 ≤ L)
    (hg_lip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hL_small : L * ‖(A.symm : E →L[ℝ] E)‖ < 1) (x : E) :
    perturbedHomeomorph A g L hL0 hg_lip hL_small x = A x + g x := rfl

/-- **Hartman-Grobman theorem (discrete hyperbolic conjugacy)**:
For a hyperbolic linear isomorphism `A = A_s × A_u` on `E_s × E_u` with
`‖A_s‖ < 1` and `‖A_u⁻¹‖ < 1`, and a bounded Lipschitz perturbation `g : E_s × E_u → E_s × E_u`
with sufficiently small Lipschitz constant `L`, there exists a homeomorphism
`h : (E_s × E_u) ≃ₜ (E_s × E_u)` with `h - id` bounded such that
`∀ x, h (A x + g x) = A (h x)`. -/
theorem hartman_grobman
    (A_s : E_s ≃L[ℝ] E_s) (A_u : E_u ≃L[ℝ] E_u)
    (hAs : ‖(A_s : E_s →L[ℝ] E_s)‖ < 1)
    (hAu : ‖(A_u.symm : E_u →L[ℝ] E_u)‖ < 1)
    (g : (E_s × E_u) → (E_s × E_u))
    (M : ℝ) (hM0 : 0 ≤ M) (hg_bdd : ∀ x, ‖g x‖ ≤ M)
    (L : ℝ) (hL0 : 0 ≤ L) (hg_lip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hL_inv : L * ‖((prodCLE A_s A_u).symm : (E_s × E_u) →L[ℝ] (E_s × E_u))‖ < 1)
    (hL_s : ‖(A_s : E_s →L[ℝ] E_s)‖ + L < 1)
    (hL_u : ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * (1 + L) < 1) :
    ∃ h : (E_s × E_u) ≃ₜ (E_s × E_u),
      (∃ C : ℝ, ∀ x, ‖h x - x‖ ≤ C) ∧
      (∀ x, h (prodCLE A_s A_u x + g x) = prodCLE A_s A_u (h x)) := by
  let E := E_s × E_u
  let A : E ≃L[ℝ] E := prodCLE A_s A_u
  have hA_fst : ∀ p : E, (A p).1 = A_s p.1 := fun _ => rfl
  have hA_snd : ∀ p : E, (A p).2 = A_u p.2 := fun _ => rfl
  let f : E ≃ₜ E := perturbedHomeomorph A g L hL0 hg_lip hL_inv
  have hg_cont : Continuous g :=
    (LipschitzWith.of_dist_le_mul (K := (⟨L, hL0⟩ : NNReal)) fun a b => by
      simp only [dist_eq_norm]; exact hg_lip a b).continuous
  -- Step 1: Solve `h (f x) = A (h x)` via contraction `T` on `E →ᵇ E`
  let lam : ℝ := max ‖(A_s : E_s →L[ℝ] E_s)‖ ‖(A_u.symm : E_u →L[ℝ] E_u)‖
  have hlam0 : 0 ≤ lam := le_max_of_le_left (norm_nonneg _)
  have hlam_lt : lam < 1 := max_lt hAs hAu
  let K_lam : NNReal := ⟨lam, hlam0⟩
  let T_fun (u : E →ᵇ E) : E → E := fun x =>
    (A_s (u (f.symm x)).1 - (g (f.symm x)).1, A_u.symm ((u (f x)).2 + (g x).2))
  have T_cont : ∀ u : E →ᵇ E, Continuous (T_fun u) := fun u => by
    refine Continuous.prodMk ?_ ?_
    · exact (A_s.continuous.comp (continuous_fst.comp (u.continuous.comp f.symm.continuous))).sub
        (continuous_fst.comp (hg_cont.comp f.symm.continuous))
    · exact A_u.symm.continuous.comp
        ((continuous_snd.comp (u.continuous.comp f.continuous)).add (continuous_snd.comp hg_cont))
  have T_bdd : ∀ u : E →ᵇ E, ∃ C, ∀ x, ‖T_fun u x‖ ≤ C := fun u => by
    let C := ‖(A_s : E_s →L[ℝ] E_s)‖ * ‖u‖ + M + ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * (‖u‖ + M)
    refine ⟨C, fun z => ?_⟩
    apply norm_prod_le
    · have h_u : ‖(u (f.symm z)).1‖ ≤ ‖u‖ :=
        le_trans (norm_fst_le _) (BoundedContinuousFunction.norm_coe_le_norm u _)
      have h_g : ‖(g (f.symm z)).1‖ ≤ M := le_trans (norm_fst_le _) (hg_bdd _)
      have h_nonneg : 0 ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * (‖u‖ + M) :=
        mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) hM0)
      calc ‖A_s (u (f.symm z)).1 - (g (f.symm z)).1‖
          ≤ ‖A_s (u (f.symm z)).1‖ + ‖(g (f.symm z)).1‖ := norm_sub_le _ _
        _ ≤ ‖(A_s : E_s →L[ℝ] E_s)‖ * ‖(u (f.symm z)).1‖ + M :=
            add_le_add ((A_s : E_s →L[ℝ] E_s).le_opNorm _) h_g
        _ ≤ ‖(A_s : E_s →L[ℝ] E_s)‖ * ‖u‖ + M :=
            add_le_add_left (mul_le_mul_of_nonneg_left h_u (norm_nonneg _)) M
        _ ≤ C := le_add_of_nonneg_right h_nonneg
    · have h_u : ‖(u (f z)).2‖ ≤ ‖u‖ :=
        le_trans (norm_snd_le _) (BoundedContinuousFunction.norm_coe_le_norm u _)
      have h_g : ‖(g z).2‖ ≤ M := le_trans (norm_snd_le _) (hg_bdd _)
      have h_nonneg : 0 ≤ ‖(A_s : E_s →L[ℝ] E_s)‖ * ‖u‖ + M :=
        add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM0
      calc ‖A_u.symm ((u (f z)).2 + (g z).2)‖
          ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * ‖(u (f z)).2 + (g z).2‖ :=
            (A_u.symm : E_u →L[ℝ] E_u).le_opNorm _
        _ ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * (‖(u (f z)).2‖ + ‖(g z).2‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * (‖u‖ + M) :=
            mul_le_mul_of_nonneg_left (add_le_add h_u h_g) (norm_nonneg _)
        _ ≤ C := le_add_of_nonneg_left h_nonneg
  let T : (E →ᵇ E) → (E →ᵇ E) := fun u =>
    BoundedContinuousFunction.ofNormedAddCommGroup (T_fun u) (T_cont u)
      (T_bdd u).choose (T_bdd u).choose_spec
  have hT_contr : ContractingWith K_lam T := by
    refine ⟨hlam_lt, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖T u - T v‖ ≤ lam * ‖u - v‖
    rw [BoundedContinuousFunction.norm_le (mul_nonneg hlam0 (norm_nonneg _))]
    intro x
    simp only [FunLike.coe_sub, Pi.sub_apply, T,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    apply norm_prod_le
    · have h_sub : (T_fun u x).1 - (T_fun v x).1 = A_s ((u (f.symm x)).1 - (v (f.symm x)).1) := by
        simp only [T_fun, map_sub]; abel
      rw [h_sub]
      calc ‖A_s ((u (f.symm x)).1 - (v (f.symm x)).1)‖
          ≤ ‖(A_s : E_s →L[ℝ] E_s)‖ * ‖(u (f.symm x)).1 - (v (f.symm x)).1‖ :=
            (A_s : E_s →L[ℝ] E_s).le_opNorm _
        _ ≤ ‖(A_s : E_s →L[ℝ] E_s)‖ * ‖u - v‖ :=
            mul_le_mul_of_nonneg_left
              (le_trans (norm_fst_le (u (f.symm x) - v (f.symm x)))
                (BoundedContinuousFunction.norm_coe_le_norm (u - v) (f.symm x)))
              (norm_nonneg _)
        _ ≤ (K_lam : ℝ) * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · have h_sub : (T_fun u x).2 - (T_fun v x).2 = A_u.symm ((u (f x)).2 - (v (f x)).2) := by
        simp only [T_fun, ← map_sub]; abel_nf
      rw [h_sub]
      calc ‖A_u.symm ((u (f x)).2 - (v (f x)).2)‖
          ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * ‖(u (f x)).2 - (v (f x)).2‖ :=
            (A_u.symm : E_u →L[ℝ] E_u).le_opNorm _
        _ ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * ‖u - v‖ :=
            mul_le_mul_of_nonneg_left
              (le_trans (norm_snd_le (u (f x) - v (f x)))
                (BoundedContinuousFunction.norm_coe_le_norm (u - v) (f x)))
              (norm_nonneg _)
        _ ≤ (K_lam : ℝ) * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  let u : E →ᵇ E := hT_contr.fixedPoint T
  have hu_fix : T u = u := hT_contr.fixedPoint_isFixedPt
  let h_fun : E → E := fun x => x + u x
  have hh_conj : ∀ x : E, h_fun (f x) = A (h_fun x) := by
    intro x
    have hu_s : (u (f x)).1 = A_s (u x).1 - (g x).1 := by
      have h1 := congrArg (fun φ : E →ᵇ E => (φ (f x)).1) hu_fix.symm
      simpa [T, T_fun, f.symm_apply_apply] using h1
    have hu_u : (u x).2 = A_u.symm ((u (f x)).2 + (g x).2) := by
      have h2 := congrArg (fun φ : E →ᵇ E => (φ x).2) hu_fix.symm
      simpa [T, T_fun] using h2
    have hu_u' : A_u (u x).2 = (u (f x)).2 + (g x).2 := by
      have := congrArg A_u hu_u
      simpa [A_u.apply_symm_apply] using this
    ext
    · dsimp only [h_fun]
      rw [Prod.fst_add, hu_s]
      change (A x).1 + (g x).1 + (A_s (u x).1 - (g x).1) = (A (x + u x)).1
      rw [hA_fst, hA_fst, Prod.fst_add, map_add]
      abel
    · dsimp only [h_fun]
      rw [Prod.snd_add]
      change (A x).2 + (g x).2 + (u (f x)).2 = (A (x + u x)).2
      rw [hA_snd, hA_snd, Prod.snd_add, map_add, hu_u']
      abel
  -- Step 2: Solve `f (k y) = k (A y)` via contraction `S` on `E →ᵇ E`
  let mu : ℝ := max (‖(A_s : E_s →L[ℝ] E_s)‖ + L) (‖(A_u.symm : E_u →L[ℝ] E_u)‖ * (1 + L))
  have hmu0 : 0 ≤ mu := le_max_of_le_left (add_nonneg (norm_nonneg _) hL0)
  have hmu_lt : mu < 1 := max_lt hL_s hL_u
  let K_mu : NNReal := ⟨mu, hmu0⟩
  let S_fun (w : E →ᵇ E) : E → E := fun y =>
    (A_s (w (A.symm y)).1 + (g (A.symm y + w (A.symm y))).1,
     A_u.symm ((w (A y)).2 - (g (y + w y)).2))
  have S_cont : ∀ w : E →ᵇ E, Continuous (S_fun w) := fun w => by
    refine Continuous.prodMk ?_ ?_
    · exact (A_s.continuous.comp (continuous_fst.comp (w.continuous.comp A.symm.continuous))).add
        (continuous_fst.comp (hg_cont.comp (A.symm.continuous.add (w.continuous.comp A.symm.continuous))))
    · exact A_u.symm.continuous.comp
        ((continuous_snd.comp (w.continuous.comp A.continuous)).sub
          (continuous_snd.comp (hg_cont.comp (continuous_id.add w.continuous))))
  have S_bdd : ∀ w : E →ᵇ E, ∃ C, ∀ y, ‖S_fun w y‖ ≤ C := fun w => by
    let C := ‖(A_s : E_s →L[ℝ] E_s)‖ * ‖w‖ + M + ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * (‖w‖ + M)
    refine ⟨C, fun z => ?_⟩
    apply norm_prod_le
    · have h_w : ‖(w (A.symm z)).1‖ ≤ ‖w‖ :=
        le_trans (norm_fst_le _) (BoundedContinuousFunction.norm_coe_le_norm w _)
      have h_g : ‖(g (A.symm z + w (A.symm z))).1‖ ≤ M := le_trans (norm_fst_le _) (hg_bdd _)
      have h_nonneg : 0 ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * (‖w‖ + M) :=
        mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) hM0)
      calc ‖A_s (w (A.symm z)).1 + (g (A.symm z + w (A.symm z))).1‖
          ≤ ‖A_s (w (A.symm z)).1‖ + ‖(g (A.symm z + w (A.symm z))).1‖ := norm_add_le _ _
        _ ≤ ‖(A_s : E_s →L[ℝ] E_s)‖ * ‖(w (A.symm z)).1‖ + M :=
            add_le_add ((A_s : E_s →L[ℝ] E_s).le_opNorm _) h_g
        _ ≤ ‖(A_s : E_s →L[ℝ] E_s)‖ * ‖w‖ + M :=
            add_le_add_left (mul_le_mul_of_nonneg_left h_w (norm_nonneg _)) M
        _ ≤ C := le_add_of_nonneg_right h_nonneg
    · have h_w : ‖(w (A z)).2‖ ≤ ‖w‖ :=
        le_trans (norm_snd_le _) (BoundedContinuousFunction.norm_coe_le_norm w _)
      have h_g : ‖(g (z + w z)).2‖ ≤ M := le_trans (norm_snd_le _) (hg_bdd _)
      have h_nonneg : 0 ≤ ‖(A_s : E_s →L[ℝ] E_s)‖ * ‖w‖ + M :=
        add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM0
      calc ‖A_u.symm ((w (A z)).2 - (g (z + w z)).2)‖
          ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * ‖(w (A z)).2 - (g (z + w z)).2‖ :=
            (A_u.symm : E_u →L[ℝ] E_u).le_opNorm _
        _ ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * (‖(w (A z)).2‖ + ‖(g (z + w z)).2‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * (‖w‖ + M) :=
            mul_le_mul_of_nonneg_left (add_le_add h_w h_g) (norm_nonneg _)
        _ ≤ C := le_add_of_nonneg_left h_nonneg
  let S : (E →ᵇ E) → (E →ᵇ E) := fun w =>
    BoundedContinuousFunction.ofNormedAddCommGroup (S_fun w) (S_cont w)
      (S_bdd w).choose (S_bdd w).choose_spec
  have hS_contr : ContractingWith K_mu S := by
    refine ⟨hmu_lt, LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖S w₁ - S w₂‖ ≤ mu * ‖w₁ - w₂‖
    rw [BoundedContinuousFunction.norm_le (mul_nonneg hmu0 (norm_nonneg _))]
    intro y
    simp only [FunLike.coe_sub, Pi.sub_apply, S,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    apply norm_prod_le
    · have h_sub : (S_fun w₁ y).1 - (S_fun w₂ y).1 =
          A_s ((w₁ (A.symm y)).1 - (w₂ (A.symm y)).1) +
            ((g (A.symm y + w₁ (A.symm y))).1 - (g (A.symm y + w₂ (A.symm y))).1) := by
        simp only [S_fun, map_sub]; abel
      rw [h_sub]
      have h1 : ‖A_s ((w₁ (A.symm y)).1 - (w₂ (A.symm y)).1)‖ ≤
          ‖(A_s : E_s →L[ℝ] E_s)‖ * ‖w₁ - w₂‖ :=
        le_trans ((A_s : E_s →L[ℝ] E_s).le_opNorm _)
          (mul_le_mul_of_nonneg_left
            (le_trans (norm_fst_le (w₁ (A.symm y) - w₂ (A.symm y)))
              (BoundedContinuousFunction.norm_coe_le_norm (w₁ - w₂) (A.symm y)))
            (norm_nonneg _))
      have h2 : ‖(g (A.symm y + w₁ (A.symm y))).1 - (g (A.symm y + w₂ (A.symm y))).1‖ ≤
          L * ‖w₁ - w₂‖ := by
        have h_diff : (A.symm y + w₁ (A.symm y)) - (A.symm y + w₂ (A.symm y)) =
            w₁ (A.symm y) - w₂ (A.symm y) := by abel
        calc ‖(g (A.symm y + w₁ (A.symm y))).1 - (g (A.symm y + w₂ (A.symm y))).1‖
            ≤ ‖g (A.symm y + w₁ (A.symm y)) - g (A.symm y + w₂ (A.symm y))‖ :=
              norm_fst_le (g _ - g _)
          _ ≤ L * ‖(A.symm y + w₁ (A.symm y)) - (A.symm y + w₂ (A.symm y))‖ := hg_lip _ _
          _ = L * ‖w₁ (A.symm y) - w₂ (A.symm y)‖ := by rw [h_diff]
          _ ≤ L * ‖w₁ - w₂‖ :=
              mul_le_mul_of_nonneg_left
                (BoundedContinuousFunction.norm_coe_le_norm (w₁ - w₂) (A.symm y)) hL0
      calc ‖A_s ((w₁ (A.symm y)).1 - (w₂ (A.symm y)).1) +
              ((g (A.symm y + w₁ (A.symm y))).1 - (g (A.symm y + w₂ (A.symm y))).1)‖
          ≤ ‖A_s ((w₁ (A.symm y)).1 - (w₂ (A.symm y)).1)‖ +
              ‖(g (A.symm y + w₁ (A.symm y))).1 - (g (A.symm y + w₂ (A.symm y))).1‖ :=
            norm_add_le _ _
        _ ≤ (‖(A_s : E_s →L[ℝ] E_s)‖ + L) * ‖w₁ - w₂‖ := by
            linarith
        _ ≤ (K_mu : ℝ) * ‖w₁ - w₂‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · have h_sub : (S_fun w₁ y).2 - (S_fun w₂ y).2 =
          A_u.symm (((w₁ (A y)).2 - (w₂ (A y)).2) -
            ((g (y + w₁ y)).2 - (g (y + w₂ y)).2)) := by
        simp only [S_fun, ← map_sub]; congr 1; abel
      rw [h_sub]
      have h1 : ‖(w₁ (A y)).2 - (w₂ (A y)).2‖ ≤ ‖w₁ - w₂‖ :=
        le_trans (norm_snd_le (w₁ (A y) - w₂ (A y)))
          (BoundedContinuousFunction.norm_coe_le_norm (w₁ - w₂) (A y))
      have h2 : ‖(g (y + w₁ y)).2 - (g (y + w₂ y)).2‖ ≤ L * ‖w₁ - w₂‖ := by
        have h_diff : (y + w₁ y) - (y + w₂ y) = w₁ y - w₂ y := by abel
        calc ‖(g (y + w₁ y)).2 - (g (y + w₂ y)).2‖
            ≤ ‖g (y + w₁ y) - g (y + w₂ y)‖ := norm_snd_le (g _ - g _)
          _ ≤ L * ‖(y + w₁ y) - (y + w₂ y)‖ := hg_lip _ _
          _ = L * ‖w₁ y - w₂ y‖ := by rw [h_diff]
          _ ≤ L * ‖w₁ - w₂‖ :=
              mul_le_mul_of_nonneg_left
                (BoundedContinuousFunction.norm_coe_le_norm (w₁ - w₂) y) hL0
      calc ‖A_u.symm (((w₁ (A y)).2 - (w₂ (A y)).2) - ((g (y + w₁ y)).2 - (g (y + w₂ y)).2))‖
          ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ *
              ‖((w₁ (A y)).2 - (w₂ (A y)).2) - ((g (y + w₁ y)).2 - (g (y + w₂ y)).2)‖ :=
            (A_u.symm : E_u →L[ℝ] E_u).le_opNorm _
        _ ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * ((1 + L) * ‖w₁ - w₂‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ‖((w₁ (A y)).2 - (w₂ (A y)).2) - ((g (y + w₁ y)).2 - (g (y + w₂ y)).2)‖
                ≤ ‖(w₁ (A y)).2 - (w₂ (A y)).2‖ + ‖(g (y + w₁ y)).2 - (g (y + w₂ y)).2‖ :=
                  norm_sub_le _ _
              _ ≤ (1 + L) * ‖w₁ - w₂‖ := by linarith
        _ ≤ (K_mu : ℝ) * ‖w₁ - w₂‖ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  let w : E →ᵇ E := hS_contr.fixedPoint S
  have hw_fix : S w = w := hS_contr.fixedPoint_isFixedPt
  let k_fun : E → E := fun y => y + w y
  have hk_conj : ∀ y : E, f (k_fun y) = k_fun (A y) := by
    intro y
    have hw_s : (w (A y)).1 = A_s (w y).1 + (g (y + w y)).1 := by
      have h1 := congrArg (fun φ : E →ᵇ E => (φ (A y)).1) hw_fix.symm
      simpa [S, S_fun, A.symm_apply_apply] using h1
    have hw_u : (w y).2 = A_u.symm ((w (A y)).2 - (g (y + w y)).2) := by
      have h2 := congrArg (fun φ : E →ᵇ E => (φ y).2) hw_fix.symm
      simpa [S, S_fun] using h2
    have hw_u' : A_u (w y).2 = (w (A y)).2 - (g (y + w y)).2 := by
      have := congrArg A_u hw_u
      simpa [A_u.apply_symm_apply] using this
    ext
    · change (A (k_fun y)).1 + (g (k_fun y)).1 = (k_fun (A y)).1
      dsimp only [k_fun]
      rw [Prod.fst_add, hA_fst, hA_fst, Prod.fst_add, map_add, hw_s]
      abel
    · change (A (k_fun y)).2 + (g (k_fun y)).2 = (k_fun (A y)).2
      dsimp only [k_fun]
      rw [Prod.snd_add, hA_snd, hA_snd, Prod.snd_add, map_add, hw_u']
      abel
  -- Step 3: Show `h_fun ∘ k_fun = id` and `k_fun ∘ h_fun = id` by uniqueness of bounded deviations
  have hh_cont : Continuous h_fun := continuous_id.add u.continuous
  have hk_cont : Continuous k_fun := continuous_id.add w.continuous
  have hk_right : Function.RightInverse k_fun h_fun := by
    intro y
    let phi_fun : E → E := fun z => h_fun (k_fun z) - z
    have hphi_eq : ∀ z, phi_fun z = w z + u (k_fun z) := fun z => by
      simp only [phi_fun, h_fun, k_fun]; abel
    have hphi_cont : Continuous phi_fun := (hh_cont.comp hk_cont).sub continuous_id
    have hphi_bdd : ∃ C, ∀ z, ‖phi_fun z‖ ≤ C := ⟨‖w‖ + ‖u‖, fun z => by
      rw [hphi_eq]
      exact le_trans (norm_add_le _ _)
        (add_le_add (BoundedContinuousFunction.norm_coe_le_norm w z)
          (BoundedContinuousFunction.norm_coe_le_norm u (k_fun z)))⟩
    let phi : E →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup phi_fun hphi_cont
      hphi_bdd.choose hphi_bdd.choose_spec
    have hphi_conj : ∀ z, A (phi z) = phi (A z) := fun z => by
      have h1 : h_fun (k_fun (A z)) = A (h_fun (k_fun z)) := by
        rw [← hk_conj z, hh_conj (k_fun z)]
      simp only [phi, BoundedContinuousFunction.coe_ofNormedAddCommGroup, phi_fun, map_sub, h1]
    have hphi_le : ‖phi‖ ≤ lam * ‖phi‖ := by
      rw [BoundedContinuousFunction.norm_le (mul_nonneg hlam0 (norm_nonneg _))]
      intro z
      apply norm_prod_le
      · have hs : (phi z).1 = A_s (phi (A.symm z)).1 := by
          have h1 := congrArg Prod.fst (hphi_conj (A.symm z))
          rw [hA_fst, A.apply_symm_apply] at h1
          exact h1.symm
        change ‖(phi z).1‖ ≤ lam * ‖phi‖
        rw [hs]
        calc ‖A_s (phi (A.symm z)).1‖
            ≤ ‖(A_s : E_s →L[ℝ] E_s)‖ * ‖(phi (A.symm z)).1‖ :=
              (A_s : E_s →L[ℝ] E_s).le_opNorm _
          _ ≤ ‖(A_s : E_s →L[ℝ] E_s)‖ * ‖phi‖ :=
              mul_le_mul_of_nonneg_left
                (le_trans (norm_fst_le _) (BoundedContinuousFunction.norm_coe_le_norm phi _))
                (norm_nonneg _)
          _ ≤ lam * ‖phi‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · have hu : (phi z).2 = A_u.symm (phi (A z)).2 := by
          have h1 := congrArg (fun p : E => A_u.symm p.2) (hphi_conj z)
          rw [hA_snd, A_u.symm_apply_apply] at h1
          exact h1
        change ‖(phi z).2‖ ≤ lam * ‖phi‖
        rw [hu]
        calc ‖A_u.symm (phi (A z)).2‖
            ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * ‖(phi (A z)).2‖ :=
              (A_u.symm : E_u →L[ℝ] E_u).le_opNorm _
          _ ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * ‖phi‖ :=
              mul_le_mul_of_nonneg_left
                (le_trans (norm_snd_le _) (BoundedContinuousFunction.norm_coe_le_norm phi _))
                (norm_nonneg _)
          _ ≤ lam * ‖phi‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    have hphi_zero : ‖phi‖ = 0 := by nlinarith [norm_nonneg phi]
    have h_pt : phi y = 0 := by
      have := BoundedContinuousFunction.norm_coe_le_norm phi y
      rw [hphi_zero] at this
      exact norm_le_zero_iff.mp this
    have h_sub0 : h_fun (k_fun y) - y = 0 := h_pt
    exact sub_eq_zero.mp h_sub0
  have hk_left : Function.LeftInverse k_fun h_fun := by
    intro x
    let psi_fun : E → E := fun z => k_fun (h_fun z) - z
    have hpsi_eq : ∀ z, psi_fun z = u z + w (h_fun z) := fun z => by
      simp only [psi_fun, k_fun, h_fun]; abel
    have hpsi_cont : Continuous psi_fun := (hk_cont.comp hh_cont).sub continuous_id
    have hpsi_bdd : ∃ C, ∀ z, ‖psi_fun z‖ ≤ C := ⟨‖u‖ + ‖w‖, fun z => by
      rw [hpsi_eq]
      exact le_trans (norm_add_le _ _)
        (add_le_add (BoundedContinuousFunction.norm_coe_le_norm u z)
          (BoundedContinuousFunction.norm_coe_le_norm w (h_fun z)))⟩
    let psi : E →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup psi_fun hpsi_cont
      hpsi_bdd.choose hpsi_bdd.choose_spec
    have hpsi_conj : ∀ z, A (psi z) + (g (z + psi z) - g z) = psi (f z) := fun z => by
      have h1 : k_fun (h_fun (f z)) = f (k_fun (h_fun z)) := by
        rw [hh_conj z, ← hk_conj (h_fun z)]
      have h2 : z + psi z = k_fun (h_fun z) := by simp only [psi,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup, psi_fun]; abel
      simp only [psi, BoundedContinuousFunction.coe_ofNormedAddCommGroup, psi_fun, h1]
      simp only [f, perturbedHomeomorph_apply, map_sub, add_sub_cancel]
      rw [sub_add_sub_comm]
    have hpsi_le : ‖psi‖ ≤ mu * ‖psi‖ := by
      rw [BoundedContinuousFunction.norm_le (mul_nonneg hmu0 (norm_nonneg _))]
      intro z
      apply norm_prod_le
      · have hs : (psi z).1 = A_s (psi (f.symm z)).1 +
            ((g (f.symm z + psi (f.symm z))).1 - (g (f.symm z)).1) := by
          have h1 := congrArg Prod.fst (hpsi_conj (f.symm z))
          rw [Prod.fst_add, hA_fst, f.apply_symm_apply] at h1
          rw [← h1, Prod.fst_sub]
        change ‖(psi z).1‖ ≤ mu * ‖psi‖
        rw [hs]
        have h1 : ‖A_s (psi (f.symm z)).1‖ ≤ ‖(A_s : E_s →L[ℝ] E_s)‖ * ‖psi‖ :=
          le_trans ((A_s : E_s →L[ℝ] E_s).le_opNorm _)
            (mul_le_mul_of_nonneg_left
              (le_trans (norm_fst_le _) (BoundedContinuousFunction.norm_coe_le_norm psi _))
              (norm_nonneg _))
        have h2 : ‖(g (f.symm z + psi (f.symm z))).1 - (g (f.symm z)).1‖ ≤ L * ‖psi‖ := by
          have h_diff : (f.symm z + psi (f.symm z)) - f.symm z = psi (f.symm z) := by abel
          calc ‖(g (f.symm z + psi (f.symm z))).1 - (g (f.symm z)).1‖
              ≤ ‖g (f.symm z + psi (f.symm z)) - g (f.symm z)‖ := norm_fst_le (g _ - g _)
            _ ≤ L * ‖(f.symm z + psi (f.symm z)) - f.symm z‖ := hg_lip _ _
            _ = L * ‖psi (f.symm z)‖ := by rw [h_diff]
            _ ≤ L * ‖psi‖ :=
                mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm psi _) hL0
        calc ‖A_s (psi (f.symm z)).1 +
                ((g (f.symm z + psi (f.symm z))).1 - (g (f.symm z)).1)‖
            ≤ ‖A_s (psi (f.symm z)).1‖ +
                ‖(g (f.symm z + psi (f.symm z))).1 - (g (f.symm z)).1‖ := norm_add_le _ _
          _ ≤ (‖(A_s : E_s →L[ℝ] E_s)‖ + L) * ‖psi‖ := by linarith
          _ ≤ mu * ‖psi‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · have hu : (psi z).2 = A_u.symm ((psi (f z)).2 - ((g (z + psi z)).2 - (g z).2)) := by
          have h1 := congrArg (fun p : E => A_u.symm p.2) (hpsi_conj z)
          rw [Prod.snd_add, hA_snd, map_add, A_u.symm_apply_apply] at h1
          rw [eq_sub_iff_add_eq.mpr h1, ← map_sub, Prod.snd_sub]
        change ‖(psi z).2‖ ≤ mu * ‖psi‖
        rw [hu]
        have h1 : ‖(psi (f z)).2‖ ≤ ‖psi‖ :=
          le_trans (norm_snd_le _) (BoundedContinuousFunction.norm_coe_le_norm psi _)
        have h2 : ‖(g (z + psi z)).2 - (g z).2‖ ≤ L * ‖psi‖ := by
          have h_diff : (z + psi z) - z = psi z := by abel
          calc ‖(g (z + psi z)).2 - (g z).2‖
              ≤ ‖g (z + psi z) - g z‖ := norm_snd_le (g _ - g _)
            _ ≤ L * ‖(z + psi z) - z‖ := hg_lip _ _
            _ = L * ‖psi z‖ := by rw [h_diff]
            _ ≤ L * ‖psi‖ :=
                mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm psi _) hL0
        calc ‖A_u.symm ((psi (f z)).2 - ((g (z + psi z)).2 - (g z).2))‖
            ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * ‖(psi (f z)).2 - ((g (z + psi z)).2 - (g z).2)‖ :=
              (A_u.symm : E_u →L[ℝ] E_u).le_opNorm _
          _ ≤ ‖(A_u.symm : E_u →L[ℝ] E_u)‖ * ((1 + L) * ‖psi‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              calc ‖(psi (f z)).2 - ((g (z + psi z)).2 - (g z).2)‖
                  ≤ ‖(psi (f z)).2‖ + ‖(g (z + psi z)).2 - (g z).2‖ := norm_sub_le _ _
                _ ≤ (1 + L) * ‖psi‖ := by linarith
          _ ≤ mu * ‖psi‖ := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    have hpsi_zero : ‖psi‖ = 0 := by nlinarith [norm_nonneg psi]
    have h_pt : psi x = 0 := by
      have := BoundedContinuousFunction.norm_coe_le_norm psi x
      rw [hpsi_zero] at this
      exact norm_le_zero_iff.mp this
    have h_sub0 : k_fun (h_fun x) - x = 0 := h_pt
    exact sub_eq_zero.mp h_sub0
  refine ⟨⟨⟨h_fun, k_fun, hk_left, hk_right⟩, hh_cont, hk_cont⟩,
    ⟨‖u‖, fun x => ?_⟩, fun x => hh_conj x⟩
  have h_eq : (⟨⟨h_fun, k_fun, hk_left, hk_right⟩, hh_cont, hk_cont⟩ : E ≃ₜ E) x - x = u x := by
    simp [h_fun]
  rw [h_eq]
  exact BoundedContinuousFunction.norm_coe_le_norm u x

end HartmanGrobman
