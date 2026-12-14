module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Data.Fin.VecNotation

/-!
# Stokes's Theorem (Green's Theorem and Classical Kelvin-Stokes Theorem)

This file formalizes **Green's theorem** on a rectangle and **Kelvin-Stokes theorem** for `C²`
parametrized surfaces `Φ : ℝ × ℝ → ℝ³` (`Fin 3 → ℝ`):

1. **Green's theorem on a rectangle** (`greens_theorem_rect`, `greens_theorem_rect_contDiff`):
   for `C¹` functions `P, Q : ℝ × ℝ → ℝ` on `[a, b] × [c, d]` (`a ≤ b`, `c ≤ d`),
   `∫ x in a..b, ∫ y in c..d, (∂_x Q (x, y) - ∂_y P (x, y)) = (∫ x in a..b, P (x, c)) + (∫ y in c..d, Q (b, y)) - (∫ x in a..b, P (x, d)) - (∫ y in c..d, Q (a, y))`.
2. **Kelvin-Stokes theorem for parametrized surfaces** (`kelvin_stokes_theorem`):
   for a `C¹` vector field `F : (Fin 3 → ℝ) → (Fin 3 → ℝ)` and a `C²` surface
   `Φ : ℝ × ℝ → (Fin 3 → ℝ)`, pulling back the 1-form `⟨F, dΦ⟩` to `ℝ × ℝ` and using
   symmetry of mixed partial derivatives `∂_u ∂_v Φ = ∂_v ∂_u Φ` (`ContDiff.isSymmSndFDerivAt`)
   gives
   `∫ u in a..b, ∫ v in c..d, dot3 (curl3 F (Φ (u, v))) (cross3 (∂_u Φ (u, v)) (∂_v Φ (u, v))) = (∫ u in a..b, dot3 (F (Φ (u, c))) (∂_u Φ (u, c))) + (∫ v in c..d, dot3 (F (Φ (b, v))) (∂_v Φ (b, v))) - (∫ u in a..b, dot3 (F (Φ (u, d))) (∂_u Φ (u, d))) - (∫ v in c..d, dot3 (F (Φ (a, v))) (∂_v Φ (a, v)))`.
-/

public section

namespace StokesTheorem

open MeasureTheory Set

section GreensTheorem

/-- **Green's Theorem on a rectangle** `[a, b] × [c, d]` (for continuous partial derivatives):
`∫ x in a..b, ∫ y in c..d, (Q_x (x, y) - P_y (x, y)) = ∮_{∂([a,b]×[c,d])} (P dx + Q dy)`. -/
theorem greens_theorem_rect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {P Q P_y Q_x : ℝ × ℝ → ℝ}
    (hP_y : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun t => P (x, t)) (P_y (x, y)) y)
    (hQ_x : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun s => Q (s, y)) (Q_x (x, y)) x)
    (hP_cont : ContinuousOn P (Set.Icc a b ×ˢ Set.Icc c d))
    (hQ_cont : ContinuousOn Q (Set.Icc a b ×ˢ Set.Icc c d))
    (hPy_cont : ContinuousOn P_y (Set.Icc a b ×ˢ Set.Icc c d))
    (hQx_cont : ContinuousOn Q_x (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, (Q_x (x, y) - P_y (x, y))) =
      (∫ x in a..b, P (x, c)) + (∫ y in c..d, Q (b, y)) -
        (∫ x in a..b, P (x, d)) - (∫ y in c..d, Q (a, y)) := by
  have hPy_int_y : ∀ x ∈ Set.Icc a b, IntervalIntegrable (fun y => P_y (x, y)) volume c d := by
    intro x hx
    have h_cont : ContinuousOn (fun y => P_y (x, y)) (Set.uIcc c d) := by
      rw [Set.uIcc_of_le hcd]
      exact hPy_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨hx, hy⟩
    exact h_cont.intervalIntegrable
  have hQx_int_x : ∀ y ∈ Set.Icc c d, IntervalIntegrable (fun x => Q_x (x, y)) volume a b := by
    intro y hy
    have h_cont : ContinuousOn (fun x => Q_x (x, y)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact hQx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx => ⟨hx, hy⟩
    exact h_cont.intervalIntegrable
  have h_ftc_P : ∀ x ∈ Set.Icc a b, ∫ y in c..d, P_y (x, y) = P (x, d) - P (x, c) := by
    intro x hx
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => P (x, t)) ?_
      (hPy_int_y x hx)
    intro y hy
    rw [Set.uIcc_of_le hcd] at hy
    exact hP_y x hx y hy
  have h_ftc_Q : ∀ y ∈ Set.Icc c d, ∫ x in a..b, Q_x (x, y) = Q (b, y) - Q (a, y) := by
    intro y hy
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Q (s, y)) ?_
      (hQx_int_x y hy)
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hQ_x x hx y hy
  have h_int_Pc : IntervalIntegrable (fun x => P (x, c)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact hP_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, Set.left_mem_Icc.mpr hcd⟩
  have h_int_Pd : IntervalIntegrable (fun x => P (x, d)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact hP_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, Set.right_mem_Icc.mpr hcd⟩
  have h_int_Qa : IntervalIntegrable (fun y => Q (a, y)) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hcd]
    exact hQ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => ⟨Set.left_mem_Icc.mpr hab, hy⟩
  have h_int_Qb : IntervalIntegrable (fun y => Q (b, y)) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hcd]
    exact hQ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => ⟨Set.right_mem_Icc.mpr hab, hy⟩
  have h_Py_double :
      (∫ x in a..b, ∫ y in c..d, P_y (x, y)) =
        (∫ x in a..b, P (x, d)) - (∫ x in a..b, P (x, c)) := by
    have h_congr : (∫ x in a..b, ∫ y in c..d, P_y (x, y)) =
        ∫ x in a..b, (P (x, d) - P (x, c)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hab] at hx
      exact h_ftc_P x hx
    rw [h_congr, intervalIntegral.integral_sub h_int_Pd h_int_Pc]
  have h_Qx_double_swap :
      (∫ y in c..d, ∫ x in a..b, Q_x (x, y)) =
        (∫ y in c..d, Q (b, y)) - (∫ y in c..d, Q (a, y)) := by
    have h_congr : (∫ y in c..d, ∫ x in a..b, Q_x (x, y)) =
        ∫ y in c..d, (Q (b, y) - Q (a, y)) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hcd] at hy
      exact h_ftc_Q y hy
    rw [h_congr, intervalIntegral.integral_sub h_int_Qb h_int_Qa]
  have h_fubini :
      (∫ x in a..b, ∫ y in c..d, Q_x (x, y)) =
        ∫ y in c..d, ∫ x in a..b, Q_x (x, y) := by
    refine intervalIntegral_intervalIntegral_swap ?_
    have h_int_prod : IntegrableOn Q_x (Set.Icc a b ×ˢ Set.Icc c d) :=
      hQx_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine h_int_prod.mono_set ?_
    rw [Set.uIoc_of_le hab, Set.uIoc_of_le hcd]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have h_split :
      (∫ x in a..b, ∫ y in c..d, (Q_x (x, y) - P_y (x, y))) =
        (∫ x in a..b, ∫ y in c..d, Q_x (x, y)) - (∫ x in a..b, ∫ y in c..d, P_y (x, y)) := by
    have h_sub_inner : ∀ x ∈ Set.uIcc a b,
        (∫ y in c..d, (Q_x (x, y) - P_y (x, y))) =
          (∫ y in c..d, Q_x (x, y)) - (∫ y in c..d, P_y (x, y)) := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hQx_y : IntervalIntegrable (fun y => Q_x (x, y)) volume c d := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hcd]
        exact hQx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y hy => ⟨hx, hy⟩
      exact intervalIntegral.integral_sub hQx_y (hPy_int_y x hx)
    rw [intervalIntegral.integral_congr h_sub_inner]
    have h_outer_Q : IntervalIntegrable (fun x => ∫ y in c..d, Q_x (x, y)) volume a b := by
      -- Continuity of `x ↦ ∫ y in c..d, Q_x (x, y)` or simply via `Integrable` from Fubini
      have h_int_prod : IntegrableOn Q_x (Set.Ioc a b ×ˢ Set.Ioc c d) :=
        (hQx_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      have h_int_prod' : Integrable Q_x
          ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
        rw [Measure.prod_restrict]
        exact h_int_prod
      have h_int_x : IntegrableOn (fun x => ∫ y in Set.Ioc c d, Q_x (x, y)) (Set.Ioc a b) :=
        h_int_prod'.integral_prod_left
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      simpa only [intervalIntegral.integral_of_le hcd] using h_int_x
    have h_outer_P : IntervalIntegrable (fun x => ∫ y in c..d, P_y (x, y)) volume a b := by
      have h_congr : ∀ x ∈ Set.uIcc a b,
          (∫ y in c..d, P_y (x, y)) = P (x, d) - P (x, c) := by
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        exact h_ftc_P x hx
      exact (h_int_Pd.sub h_int_Pc).congr (fun x hx => (h_congr x (by
        rw [Set.uIcc_of_le hab]
        rw [Set.uIoc_of_le hab] at hx
        exact Set.Ioc_subset_Icc_self hx)).symm)
    exact intervalIntegral.integral_sub h_outer_Q h_outer_P
  rw [h_split, h_fubini, h_Qx_double_swap, h_Py_double]
  ring

/-- **Green's Theorem on a rectangle** for `C¹` functions `P, Q : ℝ × ℝ → ℝ` (`ContDiff ℝ 1`). -/
theorem greens_theorem_rect_contDiff {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {P Q : ℝ × ℝ → ℝ} (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) :
    (∫ x in a..b, ∫ y in c..d,
        (fderiv ℝ Q (x, y) (1, 0) - fderiv ℝ P (x, y) (0, 1))) =
      (∫ x in a..b, P (x, c)) + (∫ y in c..d, Q (b, y)) -
        (∫ x in a..b, P (x, d)) - (∫ y in c..d, Q (a, y)) := by
  refine greens_theorem_rect hab hcd
    (P_y := fun p => fderiv ℝ P p (0, 1)) (Q_x := fun p => fderiv ℝ Q p (1, 0))
    ?_ ?_ hP.continuous.continuousOn hQ.continuous.continuousOn ?_ ?_
  · intro x _ y _
    have h_lin : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact (hP.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y h_lin
  · intro x _ y _
    have h_lin : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact (hQ.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x h_lin
  · exact ((hP.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  · exact ((hQ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn

end GreensTheorem

section KelvinStokes

/-- Standard Euclidean dot product on `ℝ³` (`Fin 3 → ℝ`). -/
@[expose]
def dot3 (v w : Fin 3 → ℝ) : ℝ :=
  v 0 * w 0 + v 1 * w 1 + v 2 * w 2

/-- Standard cross product on `ℝ³` (`Fin 3 → ℝ`). -/
@[expose]
def cross3 (v w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

/-- Classical curl of a differentiable vector field `F : (Fin 3 → ℝ) → (Fin 3 → ℝ)` using
directional derivatives along the standard basis vectors `Pi.single j 1`. -/
@[expose]
noncomputable def curl3 (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![fderiv ℝ F x (Pi.single 1 1) 2 - fderiv ℝ F x (Pi.single 2 1) 1,
    fderiv ℝ F x (Pi.single 2 1) 0 - fderiv ℝ F x (Pi.single 0 1) 2,
    fderiv ℝ F x (Pi.single 0 1) 1 - fderiv ℝ F x (Pi.single 1 1) 0]

private lemma clm_fin3_expand (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
    L v = v 0 • L (Pi.single 0 1) + v 1 • L (Pi.single 1 1) + v 2 • L (Pi.single 2 1) := by
  have hv : v = v 0 • Pi.single 0 (1 : ℝ) + v 1 • Pi.single 1 (1 : ℝ) + v 2 • Pi.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul]

private lemma curl3_dot_cross3_identity (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (u v : Fin 3 → ℝ) :
    dot3 (L u) v - dot3 (L v) u =
      dot3 ![L (Pi.single 1 1) 2 - L (Pi.single 2 1) 1,
             L (Pi.single 2 1) 0 - L (Pi.single 0 1) 2,
             L (Pi.single 0 1) 1 - L (Pi.single 1 1) 0]
           (cross3 u v) := by
  have hu := clm_fin3_expand L u
  have hv := clm_fin3_expand L v
  dsimp only [dot3, cross3]
  rw [hu, hv]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- **Classical Kelvin-Stokes Theorem** for a `C¹` vector field `F : (Fin 3 → ℝ) → (Fin 3 → ℝ)`
and a `C²` parametrized surface `Φ : ℝ × ℝ → (Fin 3 → ℝ)` on a parameter rectangle `[a, b] × [c, d]`:
`∫ u in a..b, ∫ v in c..d, ⟨curl F(Φ(u, v)), ∂_u Φ(u, v) × ∂_v Φ(u, v)⟩ = ∮_{∂([a,b]×[c,d])} ⟨F ∘ Φ, dΦ⟩`. -/
theorem kelvin_stokes_theorem {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hF : ContDiff ℝ 1 F)
    {Φ : ℝ × ℝ → (Fin 3 → ℝ)} (hΦ : ContDiff ℝ 2 Φ) :
    let Φu : ℝ × ℝ → (Fin 3 → ℝ) := fun p => fderiv ℝ Φ p (1, 0)
    let Φv : ℝ × ℝ → (Fin 3 → ℝ) := fun p => fderiv ℝ Φ p (0, 1)
    (∫ u in a..b, ∫ v in c..d,
        dot3 (curl3 F (Φ (u, v))) (cross3 (Φu (u, v)) (Φv (u, v)))) =
      (∫ u in a..b, dot3 (F (Φ (u, c))) (Φu (u, c))) +
        (∫ v in c..d, dot3 (F (Φ (b, v))) (Φv (b, v))) -
        (∫ u in a..b, dot3 (F (Φ (u, d))) (Φu (u, d))) -
        (∫ v in c..d, dot3 (F (Φ (a, v))) (Φv (a, v))) := by
  intro Φu Φv
  let P : ℝ × ℝ → ℝ := fun p => dot3 (F (Φ p)) (Φu p)
  let Q : ℝ × ℝ → ℝ := fun p => dot3 (F (Φ p)) (Φv p)
  let P_y : ℝ × ℝ → ℝ := fun p =>
    dot3 (fderiv ℝ F (Φ p) (Φv p)) (Φu p) + dot3 (F (Φ p)) (fderiv ℝ Φu p (0, 1))
  let Q_x : ℝ × ℝ → ℝ := fun p =>
    dot3 (fderiv ℝ F (Φ p) (Φu p)) (Φv p) + dot3 (F (Φ p)) (fderiv ℝ Φv p (1, 0))
  have hΦ_diff1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hΦu_cont : Continuous Φu :=
    (hΦ_diff1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hΦv_cont : Continuous Φv :=
    (hΦ_diff1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hΦ_fderiv_diff : Differentiable ℝ (fderiv ℝ Φ) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hΦu_diff : Differentiable ℝ Φu :=
    ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (1, 0)).differentiable).comp hΦ_fderiv_diff
  have hΦv_diff : Differentiable ℝ Φv :=
    ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (0, 1)).differentiable).comp hΦ_fderiv_diff
  have h_mixed_eq : ∀ p : ℝ × ℝ, fderiv ℝ Φv p (1, 0) = fderiv ℝ Φu p (0, 1) := by
    intro p
    have h_symm := ((hΦ.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
    have hv_eq : fderiv ℝ Φv p =
        (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (0, 1)).comp (fderiv ℝ (fderiv ℝ Φ) p) :=
      ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (0, 1)).hasFDerivAt.comp p
        (hΦ_fderiv_diff p).hasFDerivAt).fderiv
    have hu_eq : fderiv ℝ Φu p =
        (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (1, 0)).comp (fderiv ℝ (fderiv ℝ Φ) p) :=
      ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (1, 0)).hasFDerivAt.comp p
        (hΦ_fderiv_diff p).hasFDerivAt).fderiv
    rw [hv_eq, hu_eq]
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using h_symm
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hΦ_diff : Differentiable ℝ Φ := hΦ_diff1.differentiable one_ne_zero
  have h_dot3_deriv : ∀ (g h : ℝ → (Fin 3 → ℝ)) (g' h' : Fin 3 → ℝ) (t : ℝ),
      HasDerivAt g g' t → HasDerivAt h h' t →
      HasDerivAt (fun s => dot3 (g s) (h s)) (dot3 g' (h t) + dot3 (g t) h') t := by
    intro g h g' h' t hg hh
    have hg_i : ∀ i : Fin 3, HasDerivAt (fun s => g s i) (g' i) t := fun i => by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t hg
    have hh_i : ∀ i : Fin 3, HasDerivAt (fun s => h s i) (h' i) t := fun i => by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t hh
    have h0 := (hg_i 0).mul (hh_i 0)
    have h1 := (hg_i 1).mul (hh_i 1)
    have h2 := (hg_i 2).mul (hh_i 2)
    have h_sum := (h0.add h1).add h2
    have h_fn : (fun s => dot3 (g s) (h s)) =
        fun s => g s 0 * h s 0 + g s 1 * h s 1 + g s 2 * h s 2 := rfl
    rw [h_fn]
    convert h_sum using 1
    dsimp only [dot3]
    ring
  have hP_y_deriv : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d,
      HasDerivAt (fun t => P (u, t)) (P_y (u, v)) v := by
    intro u _ v _
    have h_line : HasDerivAt (fun t : ℝ => (u, t)) (0, 1) v :=
      (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
    have h_FΦ : HasDerivAt (fun t : ℝ => F (Φ (u, t)))
        (fderiv ℝ F (Φ (u, v)) (Φv (u, v))) v := by
      have hΦ_t : HasDerivAt (fun t : ℝ => Φ (u, t)) (Φv (u, v)) v :=
        (hΦ_diff (u, v)).hasFDerivAt.comp_hasDerivAt v h_line
      exact (hF_diff (Φ (u, v))).hasFDerivAt.comp_hasDerivAt v hΦ_t
    have h_Φu : HasDerivAt (fun t : ℝ => Φu (u, t)) (fderiv ℝ Φu (u, v) (0, 1)) v :=
      (hΦu_diff (u, v)).hasFDerivAt.comp_hasDerivAt v h_line
    simpa [P, P_y] using h_dot3_deriv _ _ _ _ v h_FΦ h_Φu
  have hQ_x_deriv : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d,
      HasDerivAt (fun s => Q (s, v)) (Q_x (u, v)) u := by
    intro u _ v _
    have h_line : HasDerivAt (fun s : ℝ => (s, v)) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
    have h_FΦ : HasDerivAt (fun s : ℝ => F (Φ (s, v)))
        (fderiv ℝ F (Φ (u, v)) (Φu (u, v))) u := by
      have hΦ_s : HasDerivAt (fun s : ℝ => Φ (s, v)) (Φu (u, v)) u :=
        (hΦ_diff (u, v)).hasFDerivAt.comp_hasDerivAt u h_line
      exact (hF_diff (Φ (u, v))).hasFDerivAt.comp_hasDerivAt u hΦ_s
    have h_Φv : HasDerivAt (fun s : ℝ => Φv (s, v)) (fderiv ℝ Φv (u, v) (1, 0)) u :=
      by simpa [Function.comp_def] using (hΦv_diff (u, v)).hasFDerivAt.comp_hasDerivAt u h_line
    simpa [Q, Q_x] using h_dot3_deriv _ _ _ _ u h_FΦ h_Φv
  have hP_cont : Continuous P := by
    dsimp only [P, dot3]
    have hFΦ : Continuous (fun p => F (Φ p)) := hF.continuous.comp hΦ_diff1.continuous
    have h_comp : ∀ i : Fin 3, Continuous (fun p => F (Φ p) i * Φu p i) := fun i =>
      ((continuous_apply i).comp hFΦ).mul ((continuous_apply i).comp hΦu_cont)
    exact ((h_comp 0).add (h_comp 1)).add (h_comp 2)
  have hQ_cont : Continuous Q := by
    dsimp only [Q, dot3]
    have hFΦ : Continuous (fun p => F (Φ p)) := hF.continuous.comp hΦ_diff1.continuous
    have h_comp : ∀ i : Fin 3, Continuous (fun p => F (Φ p) i * Φv p i) := fun i =>
      ((continuous_apply i).comp hFΦ).mul ((continuous_apply i).comp hΦv_cont)
    exact ((h_comp 0).add (h_comp 1)).add (h_comp 2)
  have hΦu_c1 : ContDiff ℝ 1 Φu := by
    simpa [Function.comp_def, Φu] using
      ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (1, 0)).contDiff).comp
        (hΦ.fderiv_right (m := 1) (by norm_num))
  have hΦv_c1 : ContDiff ℝ 1 Φv := by
    simpa [Function.comp_def, Φv] using
      ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (0, 1)).contDiff).comp
        (hΦ.fderiv_right (m := 1) (by norm_num))
  have h_dΦu_cont : Continuous (fun p => fderiv ℝ Φu p (0, 1)) :=
    (hΦu_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h_dΦv_cont : Continuous (fun p => fderiv ℝ Φv p (1, 0)) :=
    (hΦv_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h_dF_cont : Continuous (fun p => fderiv ℝ F (Φ p)) :=
    (hF.continuous_fderiv one_ne_zero).comp hΦ_diff1.continuous
  have hPy_cont : Continuous P_y := by
    dsimp only [P_y, dot3]
    have h1 : Continuous (fun p => fderiv ℝ F (Φ p) (Φv p)) := h_dF_cont.clm_apply hΦv_cont
    have h2 : Continuous (fun p => F (Φ p)) := hF.continuous.comp hΦ_diff1.continuous
    have ha : ∀ i : Fin 3, Continuous (fun p => fderiv ℝ F (Φ p) (Φv p) i * Φu p i) := fun i =>
      ((continuous_apply i).comp h1).mul ((continuous_apply i).comp hΦu_cont)
    have hb : ∀ i : Fin 3, Continuous (fun p => F (Φ p) i * fderiv ℝ Φu p (0, 1) i) := fun i =>
      ((continuous_apply i).comp h2).mul ((continuous_apply i).comp h_dΦu_cont)
    exact (((ha 0).add (ha 1)).add (ha 2)).add (((hb 0).add (hb 1)).add (hb 2))
  have hQx_cont : Continuous Q_x := by
    dsimp only [Q_x, dot3]
    have h1 : Continuous (fun p => fderiv ℝ F (Φ p) (Φu p)) := h_dF_cont.clm_apply hΦu_cont
    have h2 : Continuous (fun p => F (Φ p)) := hF.continuous.comp hΦ_diff1.continuous
    have ha : ∀ i : Fin 3, Continuous (fun p => fderiv ℝ F (Φ p) (Φu p) i * Φv p i) := fun i =>
      ((continuous_apply i).comp h1).mul ((continuous_apply i).comp hΦv_cont)
    have hb : ∀ i : Fin 3, Continuous (fun p => F (Φ p) i * fderiv ℝ Φv p (1, 0) i) := fun i =>
      ((continuous_apply i).comp h2).mul ((continuous_apply i).comp h_dΦv_cont)
    exact (((ha 0).add (ha 1)).add (ha 2)).add (((hb 0).add (hb 1)).add (hb 2))
  have h_green := greens_theorem_rect hab hcd hP_y_deriv hQ_x_deriv
    hP_cont.continuousOn hQ_cont.continuousOn hPy_cont.continuousOn hQx_cont.continuousOn
  have h_integrand_eq : ∀ u v : ℝ,
      Q_x (u, v) - P_y (u, v) =
        dot3 (curl3 F (Φ (u, v))) (cross3 (Φu (u, v)) (Φv (u, v))) := by
    intro u v
    dsimp only [Q_x, P_y]
    rw [h_mixed_eq (u, v)]
    have h_sub :
        (dot3 (fderiv ℝ F (Φ (u, v)) (Φu (u, v))) (Φv (u, v)) +
          dot3 (F (Φ (u, v))) (fderiv ℝ Φu (u, v) (0, 1))) -
        (dot3 (fderiv ℝ F (Φ (u, v)) (Φv (u, v))) (Φu (u, v)) +
          dot3 (F (Φ (u, v))) (fderiv ℝ Φu (u, v) (0, 1))) =
        dot3 (fderiv ℝ F (Φ (u, v)) (Φu (u, v))) (Φv (u, v)) -
          dot3 (fderiv ℝ F (Φ (u, v)) (Φv (u, v))) (Φu (u, v)) := by ring
    rw [h_sub]
    exact curl3_dot_cross3_identity (fderiv ℝ F (Φ (u, v))) (Φu (u, v)) (Φv (u, v))
  simpa only [h_integrand_eq] using h_green

end KelvinStokes

end StokesTheorem
