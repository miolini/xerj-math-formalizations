module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

namespace FisherSeparation

open Filter

/-- Net Present Value of investment `I` at `t = 0` yielding `f I` at `t = 1` under
capital market interest rate `r`: `NPV(I) = -I + f(I) / (1 + r)`. -/
noncomputable def npv (f : ℝ → ℝ) (r I : ℝ) : ℝ :=
  -I + f I / (1 + r)

/-- Explicit two-period feasibility with borrowing/lending `B` at interest rate `r`:
consumption at `t = 0` is at most `w₀ - I + B` and at `t = 1` is at most `w₁ + f(I) - (1 + r) B`. -/
def FeasibleWithBorrowing (f : ℝ → ℝ) (w₀ w₁ r : ℝ) (I c₀ c₁ B : ℝ) : Prop :=
  c₀ ≤ w₀ - I + B ∧ c₁ ≤ w₁ + f I - (1 + r) * B

/-- A plan `(I, c₀, c₁)` is feasible if there exists a borrowing/lending amount `B`
satisfying the two-period resource constraints. -/
def FeasiblePlan (f : ℝ → ℝ) (w₀ w₁ r : ℝ) (I c₀ c₁ : ℝ) : Prop :=
  ∃ B : ℝ, FeasibleWithBorrowing f w₀ w₁ r I c₀ c₁ B

/-- Strict monotonicity of two-period utility `U(c₀, c₁)`. -/
def StrictlyIncreasing₂ (U : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃c₀ c₀' c₁ c₁' : ℝ⦄, c₀ ≤ c₀' → c₁ ≤ c₁' → (c₀ < c₀' ∨ c₁ < c₁') → U c₀ c₁ < U c₀' c₁'

/-- Equivalence between explicit borrowing/lending feasibility and the intertemporal
present-value budget constraint `c₀ + c₁ / (1 + r) ≤ w₀ + w₁ / (1 + r) + NPV(I)`. -/
theorem feasiblePlan_iff_budget (f : ℝ → ℝ) (w₀ w₁ r : ℝ) (hr : -1 < r) (I c₀ c₁ : ℝ) :
    FeasiblePlan f w₀ w₁ r I c₀ c₁ ↔
      c₀ + c₁ / (1 + r) ≤ w₀ + w₁ / (1 + r) + npv f r I := by
  have hr_pos : 0 < 1 + r := by linarith
  have hr_ne : 1 + r ≠ 0 := hr_pos.ne'
  constructor
  · rintro ⟨B, h0, h1⟩
    have h1' : c₁ / (1 + r) ≤ (w₁ + f I - (1 + r) * B) / (1 + r) :=
      div_le_div_of_nonneg_right h1 hr_pos.le
    have h_eq : w₀ - I + B + (w₁ + f I - (1 + r) * B) / (1 + r) =
        w₀ + w₁ / (1 + r) + npv f r I := by
      simp only [npv]
      field_simp
      ring
    linarith
  · intro h_bud
    refine ⟨c₀ - (w₀ - I), ?_, ?_⟩
    · linarith
    · have h1' : c₁ / (1 + r) ≤ (w₁ + f I - (1 + r) * (c₀ - (w₀ - I))) / (1 + r) := by
        have h_eq : (w₁ + f I - (1 + r) * (c₀ - (w₀ - I))) / (1 + r) =
            w₀ + w₁ / (1 + r) + npv f r I - c₀ := by
          simp only [npv]
          field_simp
          ring
        linarith
      exact (div_le_div_iff_of_pos_right hr_pos).mp h1'

/-- **Fisher separation theorem**:
Under a perfect capital market with interest rate `r > -1` and strictly increasing utility `U`,
a plan `(I*, c₀*, c₁*)` maximizes `U` over all feasible plans if and only if:
1. `I*` maximizes Net Present Value `NPV(I) = -I + f(I)/(1 + r)` (independently of `U`), and
2. `(c₀*, c₁*)` maximizes `U` on the resulting budget line
   `c₀ + c₁ / (1 + r) ≤ w₀ + w₁ / (1 + r) + NPV(I*)`. -/
theorem fisher_separation (f : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (w₀ w₁ r : ℝ) (hr : -1 < r)
    (hU : StrictlyIncreasing₂ U) (I_star c₀_star c₁_star : ℝ) :
    (FeasiblePlan f w₀ w₁ r I_star c₀_star c₁_star ∧
        ∀ I c₀ c₁, FeasiblePlan f w₀ w₁ r I c₀ c₁ → U c₀ c₁ ≤ U c₀_star c₁_star) ↔
      (∀ I : ℝ, npv f r I ≤ npv f r I_star) ∧
        (c₀_star + c₁_star / (1 + r) ≤ w₀ + w₁ / (1 + r) + npv f r I_star ∧
          ∀ c₀ c₁, c₀ + c₁ / (1 + r) ≤ w₀ + w₁ / (1 + r) + npv f r I_star →
            U c₀ c₁ ≤ U c₀_star c₁_star) := by
  rw [feasiblePlan_iff_budget f w₀ w₁ r hr]
  simp_rw [feasiblePlan_iff_budget f w₀ w₁ r hr]
  constructor
  · rintro ⟨h_feas, h_max⟩
    have h_npv : ∀ I : ℝ, npv f r I ≤ npv f r I_star := by
      intro I
      by_contra h_lt
      push Not at h_lt
      let δ : ℝ := npv f r I - npv f r I_star
      have hδ : 0 < δ := sub_pos.mpr h_lt
      have h_new_feas : (c₀_star + δ) + c₁_star / (1 + r) ≤
          w₀ + w₁ / (1 + r) + npv f r I := by
        dsimp [δ]
        linarith
      have h_le := h_max I (c₀_star + δ) c₁_star h_new_feas
      have h_strict := hU (show c₀_star ≤ c₀_star + δ by linarith) (le_refl c₁_star)
        (Or.inl (by linarith))
      linarith
    refine ⟨h_npv, h_feas, ?_⟩
    intro c₀ c₁ hc
    exact h_max I_star c₀ c₁ hc
  · rintro ⟨h_npv, h_bud, h_umax⟩
    refine ⟨h_bud, ?_⟩
    intro I c₀ c₁ hc
    have hc' : c₀ + c₁ / (1 + r) ≤ w₀ + w₁ / (1 + r) + npv f r I_star :=
      le_trans hc (by linarith [h_npv I])
    exact h_umax c₀ c₁ hc'

/-- For a concave production function `f` differentiable at `I*` and interest rate `r > -1`,
`I*` globally maximizes `NPV(I) = -I + f(I)/(1 + r)` if and only if the first-order condition
`f'(I*) = 1 + r` holds. -/
theorem npv_max_iff_foc_of_concave (f : ℝ → ℝ) (r I_star : ℝ) (hr : -1 < r)
    (hf_conc : ConcaveOn ℝ Set.univ f) (hf_diff : DifferentiableAt ℝ f I_star) :
    (∀ I : ℝ, npv f r I ≤ npv f r I_star) ↔ deriv f I_star = 1 + r := by
  have hr_pos : 0 < 1 + r := by linarith
  have hr_ne : 1 + r ≠ 0 := hr_pos.ne'
  constructor
  · intro h_max
    have h_lmax : IsLocalMax (npv f r) I_star := Eventually.of_forall h_max
    have h_id : HasDerivAt (fun I : ℝ => -I) (-1) I_star := (hasDerivAt_id' I_star).neg
    have h_div : HasDerivAt (fun I : ℝ => f I / (1 + r)) (deriv f I_star / (1 + r)) I_star :=
      hf_diff.hasDerivAt.div_const (1 + r)
    have h_npv_deriv : HasDerivAt (npv f r) (-1 + deriv f I_star / (1 + r)) I_star :=
      h_id.add h_div
    have h_zero := h_lmax.hasDerivAt_eq_zero h_npv_deriv
    have h_eq : deriv f I_star / (1 + r) = 1 := by linarith
    exact (by simpa using (div_eq_iff hr_ne).mp h_eq)
  · intro h_foc I
    let g : ℝ → ℝ := fun t => f (I_star + t * (I - I_star)) - f I_star - t * (f I - f I_star)
    have hg0 : g 0 = 0 := by simp [g]
    have h_aff : HasDerivAt (fun t : ℝ => I_star + t * (I - I_star)) (I - I_star) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t * (I - I_star)) (1 * (I - I_star)) 0 :=
        (hasDerivAt_id' (0 : ℝ)).mul_const (I - I_star)
      simpa using h1.const_add I_star
    have hf_comp : HasDerivAt (fun t : ℝ => f (I_star + t * (I - I_star)))
        (deriv f I_star * (I - I_star)) 0 := by
      have hfd : HasDerivAt f (deriv f I_star) (I_star + 0 * (I - I_star)) := by
        simpa using hf_diff.hasDerivAt
      exact hfd.comp 0 h_aff
    have hg_deriv : HasDerivAt g (deriv f I_star * (I - I_star) - (f I - f I_star)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => t * (f I - f I_star)) (f I - f I_star) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (f I - f I_star)
      exact (hf_comp.sub_const (f I_star)).sub hlin
    have hg_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g t := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
      have hsum : (1 - t) + t = 1 := by ring
      have h_conc := hf_conc.2 (Set.mem_univ I_star) (Set.mem_univ I) ht1 ht0 hsum
      have h_pt : (1 - t) • I_star + t • I = I_star + t * (I - I_star) := by
        simp only [smul_eq_mul]
        ring
      rw [h_pt] at h_conc
      simp only [smul_eq_mul] at h_conc
      dsimp [g]
      linarith
    have h_tend : Tendsto (fun t : ℝ => (g t - g 0) / (t - 0)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (deriv f I_star * (I - I_star) - (f I - f I_star))) := by
      have h_slope := hg_deriv.tendsto_slope_zero_right
      simpa [slope_def_field, hg0, div_eq_inv_mul] using h_slope
    have h_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ (g t - g 0) / (t - 0) := by
      have h_mem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
      filter_upwards [h_mem] with t ht
      rw [hg0, sub_zero, sub_zero]
      exact div_nonneg (hg_nonneg t ht) ht.1.le
    have h_lim_nonneg : 0 ≤ deriv f I_star * (I - I_star) - (f I - f I_star) :=
      ge_of_tendsto h_tend h_ev
    rw [h_foc] at h_lim_nonneg
    have h_div_le : (f I - f I_star) / (1 + r) ≤ I - I_star := by
      exact (div_le_iff₀ hr_pos).mpr (by linarith)
    simp only [npv]
    have h_sub_div : (f I - f I_star) / (1 + r) = f I / (1 + r) - f I_star / (1 + r) := by
      ring
    linarith

/-- **Fisher separation theorem with first-order condition**:
When the production technology `f` is concave on `ℝ` and differentiable at `I*`,
`(I*, c₀*, c₁*)` maximizes `U` over all feasible plans if and only if `f'(I*) = 1 + r`
and `(c₀*, c₁*)` maximizes `U` on the resulting budget line. -/
theorem fisher_separation_foc (f : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (w₀ w₁ r : ℝ) (hr : -1 < r)
    (hU : StrictlyIncreasing₂ U) (hf_conc : ConcaveOn ℝ Set.univ f)
    (I_star c₀_star c₁_star : ℝ) (hf_diff : DifferentiableAt ℝ f I_star) :
    (FeasiblePlan f w₀ w₁ r I_star c₀_star c₁_star ∧
        ∀ I c₀ c₁, FeasiblePlan f w₀ w₁ r I c₀ c₁ → U c₀ c₁ ≤ U c₀_star c₁_star) ↔
      deriv f I_star = 1 + r ∧
        (c₀_star + c₁_star / (1 + r) ≤ w₀ + w₁ / (1 + r) + npv f r I_star ∧
          ∀ c₀ c₁, c₀ + c₁ / (1 + r) ≤ w₀ + w₁ / (1 + r) + npv f r I_star →
            U c₀ c₁ ≤ U c₀_star c₁_star) := by
  rw [fisher_separation f U w₀ w₁ r hr hU I_star c₀_star c₁_star,
    npv_max_iff_foc_of_concave f r I_star hr hf_conc hf_diff]

end FisherSeparation
