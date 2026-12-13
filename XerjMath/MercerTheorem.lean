module

public import Mathlib

/-!
# Mercer's Theorem

This file formalizes Mercer's theorem (`Q1716166`) for a continuous symmetric positive
semi-definite kernel `K : C(X × X, ℝ)` on a compact metric space `X` equipped with a finite
strictly positive Borel measure `μ`:
1. **Dini's theorem** (`dini_theorem`): a monotone decreasing sequence of continuous functions on
   a compact space converging pointwise to `0` converges uniformly to `0`.
2. **Kernel and integral operator properties**: `K(x, x) ≥ 0` (`kernel_diag_nonneg`), continuity
   of `T_K f(x) = ∫ y, K(x, y) * f y ∂μ` (`integralOp`), symmetry (`integralOp_symm`),
   positivity (`integralOp_nonneg`), nonnegativity of eigenvalues (`eigenvalue_nonneg`), and
   orthogonality of eigenfunctions for distinct eigenvalues (`eigenfunctions_orthogonal`).
3. **Mercer's theorem** (`mercer_theorem`): for an orthonormal eigensystem `(lam, e)` of `T_K`,
   the spectral series `∑' n, lam n * e n x * e n y` converges absolutely and uniformly to `K (x, y)`
   on `X × X`, and satisfies the trace identity `∑' n, lam n = ∫ x, K (x, x) ∂μ`.
-/

public section

set_option linter.unusedSectionVars false

namespace MercerTheorem

open MeasureTheory Filter BigOperators Topology

lemma integrable_of_continuous {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

lemma integrable_range_sum {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : ℕ → X → ℝ} (N : ℕ) (hf : ∀ n < N, Integrable (f n) μ) :
    Integrable (fun x => ∑ n ∈ Finset.range N, f n x) μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun n hn => hf n (Nat.lt_succ_of_lt hn)).add (hf N (Nat.lt_succ_self N))

lemma integral_range_sum {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : ℕ → X → ℝ} (N : ℕ) (hf : ∀ n < N, Integrable (f n) μ) :
    ∫ x, ∑ n ∈ Finset.range N, f n x ∂μ = ∑ n ∈ Finset.range N, ∫ x, f n x ∂μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_range_sum μ N fun n hn => hf n (Nat.lt_succ_of_lt hn))
      (hf N (Nat.lt_succ_self N)), ih fun n hn => hf n (Nat.lt_succ_of_lt hn)]

lemma tendsto_integral_of_unif {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : ℕ → X → ℝ} {g : X → ℝ}
    (hunif : TendstoUniformly f g atTop)
    (hf_int : ∀ N, Integrable (f N) μ) (hg_int : Integrable g μ) :
    Tendsto (fun N => ∫ x, f N x ∂μ) atTop (nhds (∫ x, g x ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendstoUniformly_iff] at hunif
  have hμ_pos : 0 < (μ Set.univ).toReal + 1 := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif (ε / ((μ Set.univ).toReal + 1))
    (div_pos hε hμ_pos))
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, ← integral_sub (hf_int N) hg_int]
  have hpt : ∀ x, ‖f N x - g x‖ ≤ ε / ((μ Set.univ).toReal + 1) := by
    intro x
    have h := hN₀ N hN x
    rw [dist_comm, Real.dist_eq] at h
    exact h.le
  calc
    |∫ x, f N x - g x ∂μ| ≤ ∫ x, ‖f N x - g x‖ ∂μ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f N x - g x)
    _ ≤ ∫ _, ε / ((μ Set.univ).toReal + 1) ∂μ :=
      integral_mono ((hf_int N).sub hg_int).norm (integrable_const _) hpt
    _ = (ε / ((μ Set.univ).toReal + 1)) * (μ Set.univ).toReal := by
      simp [Measure.real, mul_comm]
    _ < (ε / ((μ Set.univ).toReal + 1)) * ((μ Set.univ).toReal + 1) := by
      gcongr
      linarith
    _ = ε := div_mul_cancel₀ ε hμ_pos.ne'

section Dini

/-- **Dini's Theorem**: If `g : ℕ → C(X, ℝ)` is antitone (`g (n + 1) x ≤ g n x`) on a compact
space `X` and `g n x → 0` pointwise, then `g n → 0` uniformly on `X`. -/
theorem dini_theorem {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (g : ℕ → C(X, ℝ)) (hnonneg : ∀ n x, 0 ≤ g n x)
    (hantitone : ∀ n x, g (n + 1) x ≤ g n x)
    (htend : ∀ x, Tendsto (fun n => g n x) atTop (nhds 0)) :
    TendstoUniformly (fun n x => g n x) (fun _ => 0) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let U : ℕ → Set X := fun n => {x : X | g n x < ε}
  have hU_open : ∀ n, IsOpen (U n) := fun n =>
    isOpen_lt (g n).continuous continuous_const
  have hU_cov : Set.univ ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨n, hn⟩ := ((htend x).eventually (gt_mem_nhds hε)).exists
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  let N := t.sup id
  refine eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
  have hx : x ∈ ⋃ i ∈ t, U i := ht (Set.mem_univ x)
  obtain ⟨k, hk_mem, hk_lt⟩ := Set.mem_iUnion₂.mp hx
  have hk_le : k ≤ n := (Finset.le_sup (f := id) hk_mem).trans hn
  have hmono : ∀ m₁ m₂, m₁ ≤ m₂ → g m₂ x ≤ g m₁ x := by
    intro m₁ m₂ hm
    induction hm with
    | refl => exact le_rfl
    | step _ ih => exact (hantitone _ x).trans ih
  have hgn_lt : g n x < ε := (hmono k n hk_le).trans_lt hk_lt
  rw [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n x)]
  exact hgn_lt

end Dini

section KernelProperties

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

/-- A continuous symmetric kernel `K : C(X × X, ℝ)` is positive semi-definite if
`∫ x, ∫ y, K (x, y) * f x * f y ∂μ ∂μ ≥ 0` for all `f : C(X, ℝ)`. -/
def IsPSD (K : C(X × X, ℝ)) : Prop :=
  ∀ f : C(X, ℝ), 0 ≤ ∫ x, ∫ y, K (x, y) * f x * f y ∂μ ∂μ

/-- If `K : C(X × X, ℝ)` is positive semi-definite and `μ` is strictly positive on nonempty
open sets, then `0 ≤ K (x, x)` for all `x : X`. -/
theorem kernel_diag_nonneg [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hPSD : IsPSD μ K) (x₀ : X) : 0 ≤ K (x₀, x₀) := by
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousAt K (x₀, x₀) := K.continuous.continuousAt
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont (|K (x₀, x₀)| / 2)
    (div_pos (abs_pos.mpr hlt.ne) two_pos)
  let δ := r / 2
  have hδ_pos : 0 < δ := by positivity
  let f : C(X, ℝ) :=
    { toFun := fun x => max 0 (δ - dist x x₀)
      continuous_toFun := by fun_prop }
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => le_max_left _ _
  have hf_supp : ∀ x, f x ≠ 0 → dist x x₀ < δ := by
    intro x hx
    by_contra hge
    push Not at hge
    have : f x = 0 := max_eq_left (by linarith)
    exact hx this
  have hK_neg : ∀ x y, dist x x₀ < δ → dist y x₀ < δ → K (x, y) ≤ K (x₀, x₀) / 2 := by
    intro x y hx hy
    have hdist : dist (x, y) (x₀, x₀) < r := by
      rw [Prod.dist_eq, max_lt_iff]
      dsimp only [δ] at hx hy
      exact ⟨by linarith, by linarith⟩
    have hK_diff := hr hdist
    rw [Real.dist_eq, abs_lt] at hK_diff
    have habs : |K (x₀, x₀)| = -K (x₀, x₀) := abs_of_neg hlt
    linarith [hK_diff.2]
  have hint_f_pos : 0 < ∫ x, f x ∂μ := by
    have hball : Metric.ball x₀ (δ / 2) ⊆ {x | δ / 2 ≤ f x} := by
      intro x hx
      rw [Metric.mem_ball] at hx
      change δ / 2 ≤ max 0 (δ - dist x x₀)
      exact le_trans (by linarith) (le_max_right 0 (δ - dist x x₀))
    have hmeas_pos : 0 < μ (Metric.ball x₀ (δ / 2)) :=
      Metric.isOpen_ball.measure_pos μ ⟨x₀, Metric.mem_ball_self (by positivity)⟩
    have hle : (δ / 2) * (μ (Metric.ball x₀ (δ / 2))).toReal ≤ ∫ x, f x ∂μ := by
      calc
        (δ / 2) * (μ (Metric.ball x₀ (δ / 2))).toReal
            = ∫ _ in Metric.ball x₀ (δ / 2), (δ / 2) ∂μ := by
              simp [Measure.real, mul_comm]
        _ ≤ ∫ x in Metric.ball x₀ (δ / 2), f x ∂μ := by
          refine setIntegral_mono_on integrableOn_const
            (integrable_of_continuous μ f.continuous).integrableOn
            measurableSet_ball fun _ hx => hball hx
        _ ≤ ∫ x, f x ∂μ :=
          setIntegral_le_integral (integrable_of_continuous μ f.continuous)
            (Eventually.of_forall hf_nonneg)
    have htoReal_pos : 0 < (μ (Metric.ball x₀ (δ / 2))).toReal :=
      ENNReal.toReal_pos hmeas_pos.ne' (measure_ne_top μ _)
    nlinarith
  have hpt_le : ∀ x y, K (x, y) * f x * f y ≤ (K (x₀, x₀) / 2) * f x * f y := by
    intro x y
    by_cases hfx : f x = 0
    · simp [hfx]
    by_cases hfy : f y = 0
    · simp [hfy]
    have hKxy := hK_neg x y (hf_supp x hfx) (hf_supp y hfy)
    have hprod_nonneg : 0 ≤ f x * f y := mul_nonneg (hf_nonneg x) (hf_nonneg y)
    calc
      K (x, y) * f x * f y = K (x, y) * (f x * f y) := by ring
      _ ≤ (K (x₀, x₀) / 2) * (f x * f y) := mul_le_mul_of_nonneg_right hKxy hprod_nonneg
      _ = (K (x₀, x₀) / 2) * f x * f y := by ring
  have hint_prod_neg : ∫ x, ∫ y, K (x, y) * f x * f y ∂μ ∂μ < 0 := by
    have hcont_xy : Continuous (fun p : X × X => K p * f p.1 * f p.2) := by fun_prop
    have hint_outer : ∫ x, ∫ y, K (x, y) * f x * f y ∂μ ∂μ ≤
        (K (x₀, x₀) / 2) * (∫ x, f x ∂μ) ^ 2 := by
      have hinner : ∀ x, ∫ y, K (x, y) * f x * f y ∂μ ≤ (K (x₀, x₀) / 2) * f x * ∫ y, f y ∂μ := by
        intro x
        calc
          ∫ y, K (x, y) * f x * f y ∂μ ≤ ∫ y, ((K (x₀, x₀) / 2) * f x) * f y ∂μ := by
            refine integral_mono ?_ ?_ (fun y => hpt_le x y)
            · exact integrable_of_continuous μ (by fun_prop)
            · exact integrable_of_continuous μ (f.continuous.const_mul _)
          _ = (K (x₀, x₀) / 2) * f x * ∫ y, f y ∂μ := integral_const_mul _ _
      calc
        ∫ x, ∫ y, K (x, y) * f x * f y ∂μ ∂μ
            ≤ ∫ x, (K (x₀, x₀) / 2) * f x * ∫ y, f y ∂μ ∂μ := by
          refine integral_mono ?_ ?_ hinner
          · have hprod_int : Integrable (fun p : X × X => K p * f p.1 * f p.2) (μ.prod μ) :=
              integrable_of_continuous (μ.prod μ) hcont_xy
            exact hprod_int.integral_prod_left
          · exact integrable_of_continuous μ ((f.continuous.const_mul _).mul_const _)
        _ = (K (x₀, x₀) / 2) * (∫ x, f x ∂μ) ^ 2 := by
          simp_rw [integral_mul_const, integral_const_mul]
          ring
    have hsq_pos : 0 < (∫ x, f x ∂μ) ^ 2 := sq_pos_of_pos hint_f_pos
    nlinarith
  linarith [hPSD f]

/-- The Hilbert-Schmidt integral operator `T_K f(x) = ∫ y, K (x, y) * f y ∂μ` acting on `C(X, ℝ)`. -/
noncomputable def integralOp (K : C(X × X, ℝ)) (f : C(X, ℝ)) : C(X, ℝ) where
  toFun x := ∫ y, K (x, y) * f y ∂μ
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hM : ∃ M : ℝ, 0 < M ∧ ∀ y, |f y| ≤ M := by
      obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ x⟩
        f.continuous.abs.continuousOn
      exact ⟨|f y₀| + 1, by positivity, fun y => le_trans (hy₀ (Set.mem_univ y)) (by linarith)⟩
    obtain ⟨M, hM_pos, hM_bound⟩ := hM
    have hμ_pos : 0 < (μ Set.univ).toReal + 1 := by positivity
    let η := ε / (M * ((μ Set.univ).toReal + 1))
    have hη_pos : 0 < η := div_pos hε (mul_pos hM_pos hμ_pos)
    have huc : UniformContinuous K := CompactSpace.uniformContinuous_of_continuous K.continuous
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc η hη_pos
    refine ⟨δ, hδ_pos, fun x' hx' => ?_⟩
    have hint1 : Integrable (fun y => K (x', y) * f y) μ :=
      integrable_of_continuous μ (Continuous.mul (K.continuous.comp (continuous_const.prodMk continuous_id))
        f.continuous)
    have hint2 : Integrable (fun y => K (x, y) * f y) μ :=
      integrable_of_continuous μ (Continuous.mul (K.continuous.comp (continuous_const.prodMk continuous_id))
        f.continuous)
    rw [Real.dist_eq, ← integral_sub hint1 hint2]
    have hpt : ∀ y, ‖K (x', y) * f y - K (x, y) * f y‖ ≤ η * M := by
      intro y
      have hdist_prod : dist (x', y) (x, y) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hx', by simpa using hδ_pos⟩
      have hK_diff := hδ hdist_prod
      rw [Real.dist_eq] at hK_diff
      calc
        ‖K (x', y) * f y - K (x, y) * f y‖ = |K (x', y) - K (x, y)| * |f y| := by
          rw [← sub_mul, Real.norm_eq_abs, abs_mul]
        _ ≤ η * M := mul_le_mul hK_diff.le (hM_bound y) (abs_nonneg _) hη_pos.le
    calc
      |∫ y, K (x', y) * f y - K (x, y) * f y ∂μ|
          ≤ ∫ y, ‖K (x', y) * f y - K (x, y) * f y‖ ∂μ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y => K (x', y) * f y - K (x, y) * f y)
      _ ≤ ∫ _, η * M ∂μ :=
        integral_mono (hint1.sub hint2).norm
          (integrable_const (η * M) : Integrable (fun _ : X => η * M) μ) hpt
      _ = η * M * (μ Set.univ).toReal := by simp [Measure.real, mul_comm]
      _ < η * M * ((μ Set.univ).toReal + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (mul_pos hη_pos hM_pos)
      _ = ε := by dsimp only [η]; field_simp [hM_pos.ne', hμ_pos.ne']

/-- Symmetry of the integral operator `T_K` when `K` is symmetric. -/
theorem integralOp_symm {K : C(X × X, ℝ)} (hKsym : ∀ x y, K (x, y) = K (y, x))
    (f g : C(X, ℝ)) :
    ∫ x, integralOp μ K f x * g x ∂μ = ∫ x, f x * integralOp μ K g x ∂μ := by
  let F : X → X → ℝ := fun x y => K (x, y) * f y * g x
  have hprod : Integrable (Function.uncurry F) (μ.prod μ) :=
    integrable_of_continuous (μ.prod μ) (by fun_prop)
  have h1 : ∫ x, integralOp μ K f x * g x ∂μ = ∫ x, ∫ y, F x y ∂μ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (∫ y, K (x, y) * f y ∂μ) * g x = ∫ y, K (x, y) * f y * g x ∂μ
    exact (integral_mul_const _ _).symm
  have h2 : ∫ x, f x * integralOp μ K g x ∂μ = ∫ y, ∫ x, F x y ∂μ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hfy : f y * integralOp μ K g y = ∫ x, f y * (K (y, x) * g x) ∂μ := by
      change f y * ∫ x, K (y, x) * g x ∂μ = _
      exact (integral_const_mul _ _).symm
    change f y * integralOp μ K g y = ∫ x, F x y ∂μ
    rw [hfy]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [F]
    rw [hKsym y x]
    ring
  rw [h1, h2, integral_integral_swap hprod]

theorem integralOp_nonneg {K : C(X × X, ℝ)} (hPSD : IsPSD μ K) (f : C(X, ℝ)) :
    0 ≤ ∫ x, integralOp μ K f x * f x ∂μ := by
  have h := hPSD f
  refine le_trans h (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hpt : ∀ y, K (x, y) * f x * f y = (K (x, y) * f y) * f x := fun y => by ring
  simp_rw [hpt]
  change ∫ y, K (x, y) * f y * f x ∂μ = (∫ y, K (x, y) * f y ∂μ) * f x
  exact integral_mul_const _ _

/-- Every eigenvalue of `T_K` corresponding to a normalized continuous eigenfunction is
nonnegative. -/
theorem eigenvalue_nonneg {K : C(X × X, ℝ)} (hPSD : IsPSD μ K)
    {lam : ℝ} {e : C(X, ℝ)} (he_norm : ∫ x, e x ^ 2 ∂μ = 1)
    (heig : ∀ x, integralOp μ K e x = lam * e x) : 0 ≤ lam := by
  have h0 := integralOp_nonneg μ hPSD e
  have h1 : ∫ x, integralOp μ K e x * e x ∂μ = lam := by
    calc
      ∫ x, integralOp μ K e x * e x ∂μ = ∫ x, lam * e x ^ 2 ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [heig x, mul_assoc, ← sq]
      _ = lam * ∫ x, e x ^ 2 ∂μ := integral_const_mul _ _
      _ = lam := by rw [he_norm, mul_one]
  linarith

/-- Eigenfunctions of `T_K` with distinct eigenvalues are `L²(μ)`-orthogonal. -/
theorem eigenfunctions_orthogonal {K : C(X × X, ℝ)} (hKsym : ∀ x y, K (x, y) = K (y, x))
    {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂) {e₁ e₂ : C(X, ℝ)}
    (he₁ : ∀ x, integralOp μ K e₁ x = lam₁ * e₁ x)
    (he₂ : ∀ x, integralOp μ K e₂ x = lam₂ * e₂ x) :
    ∫ x, e₁ x * e₂ x ∂μ = 0 := by
  have hsym := integralOp_symm μ hKsym e₁ e₂
  have h1 : ∫ x, integralOp μ K e₁ x * e₂ x ∂μ = lam₁ * ∫ x, e₁ x * e₂ x ∂μ := by
    calc
      ∫ x, integralOp μ K e₁ x * e₂ x ∂μ = ∫ x, lam₁ * (e₁ x * e₂ x) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [he₁ x, mul_assoc]
      _ = lam₁ * ∫ x, e₁ x * e₂ x ∂μ := integral_const_mul _ _
  have h2 : ∫ x, e₁ x * integralOp μ K e₂ x ∂μ = lam₂ * ∫ x, e₁ x * e₂ x ∂μ := by
    calc
      ∫ x, e₁ x * integralOp μ K e₂ x ∂μ = ∫ x, lam₂ * (e₁ x * e₂ x) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [he₂ x]; ring
      _ = lam₂ * ∫ x, e₁ x * e₂ x ∂μ := integral_const_mul _ _
  rw [h1, h2] at hsym
  have hdiff : (lam₁ - lam₂) * ∫ x, e₁ x * e₂ x ∂μ = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

end KernelProperties

section MercerHelpers

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

lemma l2_cs_const (u : C(X, ℝ)) :
    (∫ y, |u y| ∂μ) ^ 2 ≤ (μ Set.univ).toReal * ∫ y, u y ^ 2 ∂μ := by
  have hu_int : Integrable (fun y => u y ^ 2) μ :=
    integrable_of_continuous μ (u.continuous.pow 2)
  have hquad : ∀ t : ℝ, 0 ≤ ∫ y, (t + |u y|) ^ 2 ∂μ := fun t =>
    integral_nonneg fun y => sq_nonneg _
  have hexp : ∀ t : ℝ, ∫ y, (t + |u y|) ^ 2 ∂μ =
      (μ Set.univ).toReal * t ^ 2 + 2 * (∫ y, |u y| ∂μ) * t + ∫ y, u y ^ 2 ∂μ := by
    intro t
    have hpt : ∀ y, (t + |u y|) ^ 2 = t ^ 2 + (2 * t) * |u y| + u y ^ 2 := by
      intro y
      calc
        (t + |u y|) ^ 2 = t ^ 2 + (2 * t) * |u y| + |u y| ^ 2 := by ring
        _ = t ^ 2 + (2 * t) * |u y| + u y ^ 2 := by rw [sq_abs]
    simp_rw [hpt]
    rw [integral_add, integral_add]
    · rw [integral_const, integral_const_mul]
      simp [Measure.real]; ring
    · exact integrable_const _
    · exact integrable_of_continuous μ (u.continuous.abs.const_mul _)
    · exact (integrable_const _).add (integrable_of_continuous μ (u.continuous.abs.const_mul _))
    · exact hu_int
  by_cases hμ0 : (μ Set.univ).toReal = 0
  · by_cases hiu : ∫ y, |u y| ∂μ = 0
    · simp [hiu]; positivity
    · have h := hquad (-((∫ y, u y ^ 2 ∂μ + 1) / (2 * ∫ y, |u y| ∂μ)))
      rw [hexp, hμ0] at h
      have hcalc : 0 * (-((∫ y, u y ^ 2 ∂μ + 1) / (2 * ∫ y, |u y| ∂μ))) ^ 2 +
          2 * (∫ y, |u y| ∂μ) * (-((∫ y, u y ^ 2 ∂μ + 1) / (2 * ∫ y, |u y| ∂μ))) +
          ∫ y, u y ^ 2 ∂μ = -1 := by
        field_simp [hiu]; ring
      linarith
  · have hμ_pos : 0 < (μ Set.univ).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
    have h := hquad (-(∫ y, |u y| ∂μ) / (μ Set.univ).toReal)
    rw [hexp] at h
    have hcalc : (μ Set.univ).toReal * (-(∫ y, |u y| ∂μ) / (μ Set.univ).toReal) ^ 2 +
        2 * (∫ y, |u y| ∂μ) * (-(∫ y, |u y| ∂μ) / (μ Set.univ).toReal) +
        ∫ y, u y ^ 2 ∂μ =
        ∫ y, u y ^ 2 ∂μ - (∫ y, |u y| ∂μ) ^ 2 / (μ Set.univ).toReal := by
      field_simp [hμ_pos.ne']; ring
    rw [hcalc] at h
    have hle : (∫ y, |u y| ∂μ) ^ 2 / (μ Set.univ).toReal ≤ ∫ y, u y ^ 2 ∂μ := by linarith
    calc
      (∫ y, |u y| ∂μ) ^ 2 = (μ Set.univ).toReal * ((∫ y, |u y| ∂μ) ^ 2 / (μ Set.univ).toReal) := by
        field_simp [hμ_pos.ne']
      _ ≤ (μ Set.univ).toReal * ∫ y, u y ^ 2 ∂μ := mul_le_mul_of_nonneg_left hle hμ_pos.le

lemma l2_cs (u v : C(X, ℝ)) :
    (∫ z, u z * v z ∂μ) ^ 2 ≤ (∫ z, u z ^ 2 ∂μ) * (∫ z, v z ^ 2 ∂μ) := by
  have hquad : ∀ t : ℝ, 0 ≤ ∫ z, (t * u z + v z) ^ 2 ∂μ := fun t =>
    integral_nonneg fun z => sq_nonneg _
  have hexp : ∀ t : ℝ, ∫ z, (t * u z + v z) ^ 2 ∂μ =
      (∫ z, u z ^ 2 ∂μ) * t ^ 2 + 2 * (∫ z, u z * v z ∂μ) * t + ∫ z, v z ^ 2 ∂μ := by
    intro t
    have hpt : ∀ z, (t * u z + v z) ^ 2 = t ^ 2 * u z ^ 2 + (2 * t) * (u z * v z) + v z ^ 2 :=
      fun z => by ring
    simp_rw [hpt]
    rw [integral_add, integral_add]
    · simp_rw [integral_const_mul]; ring
    · exact integrable_of_continuous μ ((u.continuous.pow 2).const_mul _)
    · exact integrable_of_continuous μ ((u.continuous.mul v.continuous).const_mul _)
    · exact integrable_of_continuous μ (((u.continuous.pow 2).const_mul _).add
        ((u.continuous.mul v.continuous).const_mul _))
    · exact integrable_of_continuous μ (v.continuous.pow 2)
  by_cases hu0 : ∫ z, u z ^ 2 ∂μ = 0
  · by_cases huv : ∫ z, u z * v z ∂μ = 0
    · simp [huv]; exact mul_nonneg (integral_nonneg fun z => sq_nonneg _) (integral_nonneg fun z => sq_nonneg _)
    · have h := hquad (-((∫ z, v z ^ 2 ∂μ + 1) / (2 * ∫ z, u z * v z ∂μ)))
      rw [hexp, hu0] at h
      have hcalc : 0 * (-((∫ z, v z ^ 2 ∂μ + 1) / (2 * ∫ z, u z * v z ∂μ))) ^ 2 +
          2 * (∫ z, u z * v z ∂μ) * (-((∫ z, v z ^ 2 ∂μ + 1) / (2 * ∫ z, u z * v z ∂μ))) +
          ∫ z, v z ^ 2 ∂μ = -1 := by
        field_simp [huv]; ring
      linarith
  · have hu_pos : 0 < ∫ z, u z ^ 2 ∂μ :=
      lt_of_le_of_ne (integral_nonneg fun z => sq_nonneg _) (Ne.symm hu0)
    have h := hquad (-(∫ z, u z * v z ∂μ) / ∫ z, u z ^ 2 ∂μ)
    rw [hexp] at h
    have hcalc : (∫ z, u z ^ 2 ∂μ) * (-(∫ z, u z * v z ∂μ) / ∫ z, u z ^ 2 ∂μ) ^ 2 +
        2 * (∫ z, u z * v z ∂μ) * (-(∫ z, u z * v z ∂μ) / ∫ z, u z ^ 2 ∂μ) +
        ∫ z, v z ^ 2 ∂μ =
        ∫ z, v z ^ 2 ∂μ - (∫ z, u z * v z ∂μ) ^ 2 / ∫ z, u z ^ 2 ∂μ := by
      field_simp [hu_pos.ne']; ring
    rw [hcalc] at h
    have hle : (∫ z, u z * v z ∂μ) ^ 2 / ∫ z, u z ^ 2 ∂μ ≤ ∫ z, v z ^ 2 ∂μ := by linarith
    calc
      (∫ z, u z * v z ∂μ) ^ 2
          = (∫ z, u z ^ 2 ∂μ) * ((∫ z, u z * v z ∂μ) ^ 2 / ∫ z, u z ^ 2 ∂μ) := by
            field_simp [hu_pos.ne']
      _ ≤ (∫ z, u z ^ 2 ∂μ) * ∫ z, v z ^ 2 ∂μ := mul_le_mul_of_nonneg_left hle hu_pos.le

lemma integralOp_L2_bound [Nonempty X] {K : C(X × X, ℝ)} (hPSD : IsPSD μ K) :
    ∃ CK : ℝ, 0 < CK ∧ ∀ u : C(X, ℝ),
      ∫ z, integralOp μ K u z * u z ∂μ ≤ CK * ∫ z, u z ^ 2 ∂μ := by
  obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty K.continuous.abs.continuousOn
  let MK := |K p₀| + 1
  have hMK_pos : 0 < MK := by positivity
  have hMK_bound : ∀ p : X × X, |K p| ≤ MK := fun p => le_trans (hp₀ (Set.mem_univ p)) (by linarith)
  let CK := MK * (μ Set.univ).toReal + 1
  refine ⟨CK, by positivity, fun u => ?_⟩
  have hTu_sq : ∀ z, integralOp μ K u z ^ 2 ≤ MK ^ 2 * (μ Set.univ).toReal * ∫ y, u y ^ 2 ∂μ := by
    intro z
    have h1 : |integralOp μ K u z| ≤ MK * ∫ y, |u y| ∂μ := by
      calc
        |∫ y, K (z, y) * u y ∂μ| ≤ ∫ y, |K (z, y) * u y| ∂μ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => K (z, y) * u y)
        _ ≤ ∫ y, MK * |u y| ∂μ := by
          refine integral_mono (integrable_of_continuous μ (by fun_prop))
            (integrable_of_continuous μ (u.continuous.abs.const_mul MK)) fun y => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hMK_bound (z, y)) (abs_nonneg _)
        _ = MK * ∫ y, |u y| ∂μ := integral_const_mul _ _
    calc
      integralOp μ K u z ^ 2 = |integralOp μ K u z| ^ 2 := (sq_abs _).symm
      _ ≤ (MK * ∫ y, |u y| ∂μ) ^ 2 := by gcongr
      _ = MK ^ 2 * (∫ y, |u y| ∂μ) ^ 2 := by ring
      _ ≤ MK ^ 2 * ((μ Set.univ).toReal * ∫ y, u y ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left (l2_cs_const μ u) (sq_nonneg _)
      _ = MK ^ 2 * (μ Set.univ).toReal * ∫ y, u y ^ 2 ∂μ := by ring
  have hTu_L2 : ∫ z, integralOp μ K u z ^ 2 ∂μ ≤
      MK ^ 2 * (μ Set.univ).toReal ^ 2 * ∫ y, u y ^ 2 ∂μ := by
    calc
      ∫ z, integralOp μ K u z ^ 2 ∂μ
          ≤ ∫ _, (MK ^ 2 * (μ Set.univ).toReal * ∫ y, u y ^ 2 ∂μ) ∂μ :=
            integral_mono (integrable_of_continuous μ ((integralOp μ K u).continuous.pow 2))
              (integrable_const _) hTu_sq
      _ = MK ^ 2 * (μ Set.univ).toReal ^ 2 * ∫ y, u y ^ 2 ∂μ := by
        simp [Measure.real]; ring
  have hsq_bound : (∫ z, integralOp μ K u z * u z ∂μ) ^ 2 ≤ (CK * ∫ z, u z ^ 2 ∂μ) ^ 2 := by
    calc
      (∫ z, integralOp μ K u z * u z ∂μ) ^ 2
          ≤ (∫ z, integralOp μ K u z ^ 2 ∂μ) * (∫ z, u z ^ 2 ∂μ) := l2_cs μ (integralOp μ K u) u
      _ ≤ (MK ^ 2 * (μ Set.univ).toReal ^ 2 * ∫ y, u y ^ 2 ∂μ) * (∫ z, u z ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_right hTu_L2 (integral_nonneg fun z => sq_nonneg _)
      _ = (MK * (μ Set.univ).toReal * ∫ z, u z ^ 2 ∂μ) ^ 2 := by ring
      _ ≤ (CK * ∫ z, u z ^ 2 ∂μ) ^ 2 := by
        gcongr
        dsimp only [CK]
        linarith
  have hnonneg_L : 0 ≤ ∫ z, integralOp μ K u z * u z ∂μ := integralOp_nonneg μ hPSD u
  have hnonneg_R : 0 ≤ CK * ∫ z, u z ^ 2 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun z => sq_nonneg _)
  rw [← Real.sqrt_sq hnonneg_L, ← Real.sqrt_sq hnonneg_R]
  exact Real.sqrt_le_sqrt hsq_bound

lemma mercer_rem_PSD {K : C(X × X, ℝ)}
    (lam : ℕ → ℝ) (e : ℕ → C(X, ℝ))
    (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (hparseval : ∀ f : C(X, ℝ),
      HasSum (fun n => lam n * (∫ x, f x * e n x ∂μ) ^ 2) (∫ x, integralOp μ K f x * f x ∂μ))
    (N : ℕ) :
    IsPSD μ
      { toFun := fun p => K p - ∑ n ∈ Finset.range N, lam n * e n p.1 * e n p.2
        continuous_toFun := by fun_prop } := by
  intro f
  have h1 : ∀ x, ∫ y, (K (x, y) - ∑ n ∈ Finset.range N, lam n * e n x * e n y) * f x * f y ∂μ =
      integralOp μ K f x * f x -
        ∑ n ∈ Finset.range N, (lam n * e n x * f x) * ∫ y, e n y * f y ∂μ := by
    intro x
    have hsub_eq : ∀ y, (K (x, y) - ∑ n ∈ Finset.range N, lam n * e n x * e n y) * f x * f y =
        (K (x, y) * f y) * f x -
          ∑ n ∈ Finset.range N, (lam n * e n x * f x) * (e n y * f y) := by
      intro y
      rw [sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun n _ => ?_
        ring
    simp_rw [hsub_eq]
    have hint_left : Integrable (fun y => K (x, y) * f y * f x) μ :=
      integrable_of_continuous μ (by fun_prop)
    have hint_right : ∀ n < N, Integrable (fun y => (lam n * e n x * f x) * (e n y * f y)) μ :=
      fun n _ => integrable_of_continuous μ (by fun_prop)
    rw [integral_sub hint_left (integrable_range_sum μ N hint_right),
      integral_mul_const, integral_range_sum μ N hint_right]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    exact integral_const_mul _ _
  have hsplit : ∫ x, ∫ y, (K (x, y) - ∑ n ∈ Finset.range N, lam n * e n x * e n y) * f x * f y ∂μ ∂μ =
      (∫ x, integralOp μ K f x * f x ∂μ) -
        ∑ n ∈ Finset.range N, lam n * (∫ x, f x * e n x ∂μ) ^ 2 := by
    simp_rw [h1]
    have hint_L : Integrable (fun x => integralOp μ K f x * f x) μ :=
      integrable_of_continuous μ ((integralOp μ K f).continuous.mul f.continuous)
    have hint_R : ∀ n < N,
        Integrable (fun x => (lam n * e n x * f x) * ∫ y, e n y * f y ∂μ) μ := fun n _ =>
      integrable_of_continuous μ (by fun_prop)
    rw [integral_sub hint_L (integrable_range_sum μ N hint_R), integral_range_sum μ N hint_R]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hcomm : ∫ x, (lam n * e n x * f x) * ∫ y, e n y * f y ∂μ ∂μ =
        (lam n * ∫ y, e n y * f y ∂μ) * ∫ x, e n x * f x ∂μ := by
      calc
        ∫ x, (lam n * e n x * f x) * ∫ y, e n y * f y ∂μ ∂μ
            = ∫ x, (lam n * ∫ y, e n y * f y ∂μ) * (e n x * f x) ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              ring
        _ = (lam n * ∫ y, e n y * f y ∂μ) * ∫ x, e n x * f x ∂μ := integral_const_mul _ _
    rw [hcomm]
    have he_comm : ∫ x, f x * e n x ∂μ = ∫ x, e n x * f x ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [he_comm, sq]
    ring
  change 0 ≤ ∫ x, ∫ y, (K (x, y) - ∑ n ∈ Finset.range N, lam n * e n x * e n y) * f x * f y ∂μ ∂μ
  rw [hsplit, sub_nonneg]
  exact sum_le_hasSum (Finset.range N) (fun n _ => mul_nonneg (hlam_nonneg n) (sq_nonneg _))
    (hparseval f)

lemma unif_series_bound {a b : ℕ → C(X, ℝ)} {lam : ℕ → ℝ} (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (x : X) (M : ℝ) (hM_pos : 0 < M)
    (ha_sum : Summable (fun n => lam n * a n x ^ 2))
    (hb_bound : ∀ N y, ∑ n ∈ Finset.range N, lam n * b n y ^ 2 ≤ M) :
    TendstoUniformly (fun N y => ∑ n ∈ Finset.range N, lam n * a n x * b n y)
      (fun y => ∑' n, lam n * a n x * b n y) atTop := by
  have hab_abs : ∀ y, Summable (fun n => |lam n * a n x * b n y|) := by
    intro y
    have hb_sum : Summable (fun n => lam n * b n y ^ 2) :=
      summable_of_sum_range_le (fun n => mul_nonneg (hlam_nonneg n) (sq_nonneg _))
        (fun N => hb_bound N y)
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
      ((ha_sum.add hb_sum).div_const 2)
    have hnn := hlam_nonneg n
    rw [abs_mul, abs_mul, abs_of_nonneg hnn]
    have hsq : 0 ≤ (|a n x| - |b n y|) ^ 2 := sq_nonneg _
    have h2 : 2 * (|a n x| * |b n y|) ≤ a n x ^ 2 + b n y ^ 2 := by
      nlinarith [hsq, sq_abs (a n x), sq_abs (b n y)]
    nlinarith
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim_sub : Tendsto (fun N => (∑' n, lam n * a n x ^ 2) -
      ∑ n ∈ Finset.range N, lam n * a n x ^ 2) atTop (nhds 0) := by
    have h1 := ha_sum.hasSum.tendsto_sum_nat.const_sub (∑' n, lam n * a n x ^ 2)
    simpa [sub_self] using h1
  have hδ_pos : 0 < ε ^ 2 / M := div_pos (sq_pos_of_pos hε) hM_pos
  obtain ⟨N₀, hN₀⟩ := (hlim_sub.eventually (gt_mem_nhds hδ_pos)).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨N₀, fun N hN y => ?_⟩
  rw [dist_comm, Real.dist_eq, abs_sub_comm]
  have hsum_y : Summable (fun n => lam n * a n x * b n y) :=
    (by simpa [Real.norm_eq_abs] using hab_abs y : Summable (fun n => ‖lam n * a n x * b n y‖)).of_norm
  have hdiff_tsum : (∑' n, lam n * a n x * b n y) - ∑ n ∈ Finset.range N, lam n * a n x * b n y =
      ∑' n, lam (n + N) * a (n + N) x * b (n + N) y := by
    have := hsum_y.sum_add_tsum_nat_add N
    linarith
  rw [hdiff_tsum]
  have htail_bound : |∑' n, lam (n + N) * a (n + N) x * b (n + N) y| ≤
      Real.sqrt ((∑' n, lam n * a n x ^ 2) - ∑ n ∈ Finset.range N, lam n * a n x ^ 2) *
        Real.sqrt M := by
    have htsum_abs : |∑' n, lam (n + N) * a (n + N) x * b (n + N) y| ≤
        ∑' n, |lam (n + N) * a (n + N) x * b (n + N) y| := by
      have hs : Summable (fun n => |lam (n + N) * a (n + N) x * b (n + N) y|) :=
        (hab_abs y).comp_injective (add_left_injective N)
      have hs' : Summable (fun n => ‖lam (n + N) * a (n + N) x * b (n + N) y‖) := by
        simpa only [Real.norm_eq_abs] using hs
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs'
    refine htsum_abs.trans ?_
    have hlim_abs : Tendsto (fun k => ∑ n ∈ Finset.range k, |lam (n + N) * a (n + N) x * b (n + N) y|)
        atTop (nhds (∑' n, |lam (n + N) * a (n + N) x * b (n + N) y|)) :=
      ((hab_abs y).comp_injective (add_left_injective N)).hasSum.tendsto_sum_nat
    refine le_of_tendsto hlim_abs (Eventually.of_forall fun k => ?_)
    have hcs_k : (∑ n ∈ Finset.range k, |lam (n + N) * a (n + N) x * b (n + N) y|) ^ 2 ≤
        (∑ n ∈ Finset.range k, lam (n + N) * a (n + N) x ^ 2) *
          (∑ n ∈ Finset.range k, lam (n + N) * b (n + N) y ^ 2) := by
      have h1 : ∑ n ∈ Finset.range k, |lam (n + N) * a (n + N) x * b (n + N) y| =
          ∑ n ∈ Finset.range k,
            (Real.sqrt (lam (n + N)) * |a (n + N) x|) *
            (Real.sqrt (lam (n + N)) * |b (n + N) y|) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hlam_nonneg _)]
        calc
          lam (n + N) * |a (n + N) x| * |b (n + N) y|
              = (Real.sqrt (lam (n + N)) * Real.sqrt (lam (n + N))) *
                  |a (n + N) x| * |b (n + N) y| := by rw [Real.mul_self_sqrt (hlam_nonneg _)]
          _ = (Real.sqrt (lam (n + N)) * |a (n + N) x|) *
                (Real.sqrt (lam (n + N)) * |b (n + N) y|) := by ring
      rw [h1]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
        (fun n => Real.sqrt (lam (n + N)) * |a (n + N) x|)
        (fun n => Real.sqrt (lam (n + N)) * |b (n + N) y|)
      refine hcs.trans_eq ?_
      congr 1 <;> refine Finset.sum_congr rfl fun n _ => ?_
      · rw [mul_pow, Real.sq_sqrt (hlam_nonneg _), sq_abs]
      · rw [mul_pow, Real.sq_sqrt (hlam_nonneg _), sq_abs]
    have h1_le : ∑ n ∈ Finset.range k, lam (n + N) * a (n + N) x ^ 2 ≤
        (∑' n, lam n * a n x ^ 2) - ∑ n ∈ Finset.range N, lam n * a n x ^ 2 := by
      have := ha_sum.sum_add_tsum_nat_add N
      have h2 := (ha_sum.comp_injective (add_left_injective N)).sum_le_tsum
        (Finset.range k) fun n _ => mul_nonneg (hlam_nonneg _) (sq_nonneg _)
      linarith
    have h2_le : ∑ n ∈ Finset.range k, lam (n + N) * b (n + N) y ^ 2 ≤ M := by
      have hsub : ∑ n ∈ Finset.range k, lam (n + N) * b (n + N) y ^ 2 ≤
          ∑ n ∈ Finset.range (N + k), lam n * b n y ^ 2 := by
        have hsplit := Finset.sum_range_add (fun n => lam n * b n y ^ 2) N k
        have hsplit' : ∑ n ∈ Finset.range (N + k), lam n * b n y ^ 2 =
            ∑ n ∈ Finset.range N, lam n * b n y ^ 2 +
              ∑ n ∈ Finset.range k, lam (n + N) * b (n + N) y ^ 2 := by
          simpa [add_comm] using hsplit
        have h0 : 0 ≤ ∑ n ∈ Finset.range N, lam n * b n y ^ 2 :=
          Finset.sum_nonneg fun n _ => mul_nonneg (hlam_nonneg n) (sq_nonneg _)
        linarith
      exact hsub.trans (hb_bound (N + k) y)
    have hsq_le : (∑ n ∈ Finset.range k, |lam (n + N) * a (n + N) x * b (n + N) y|) ^ 2 ≤
        ((∑' n, lam n * a n x ^ 2) - ∑ n ∈ Finset.range N, lam n * a n x ^ 2) * M :=
      hcs_k.trans (mul_le_mul h1_le h2_le
        (Finset.sum_nonneg fun n _ => mul_nonneg (hlam_nonneg _) (sq_nonneg _))
        (sub_nonneg.mpr (ha_sum.sum_le_tsum (Finset.range N)
          fun n _ => mul_nonneg (hlam_nonneg n) (sq_nonneg _))))
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun n _ => abs_nonneg _)]
    calc
      Real.sqrt ((∑ n ∈ Finset.range k, |lam (n + N) * a (n + N) x * b (n + N) y|) ^ 2)
          ≤ Real.sqrt (((∑' n, lam n * a n x ^ 2) - ∑ n ∈ Finset.range N, lam n * a n x ^ 2) * M) :=
        Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt ((∑' n, lam n * a n x ^ 2) - ∑ n ∈ Finset.range N, lam n * a n x ^ 2) *
            Real.sqrt M := Real.sqrt_mul
        (sub_nonneg.mpr (ha_sum.sum_le_tsum (Finset.range N)
          fun n _ => mul_nonneg (hlam_nonneg n) (sq_nonneg _))) M
  have hrem_lt : (∑' n, lam n * a n x ^ 2) - ∑ n ∈ Finset.range N, lam n * a n x ^ 2 < ε ^ 2 / M := by
    have hle_tail : (∑' n, lam n * a n x ^ 2) - ∑ n ∈ Finset.range N, lam n * a n x ^ 2 ≤
        (∑' n, lam n * a n x ^ 2) - ∑ n ∈ Finset.range N₀, lam n * a n x ^ 2 :=
      sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hN)
        fun n _ _ => mul_nonneg (hlam_nonneg n) (sq_nonneg _)) _
    exact hle_tail.trans_lt (hN₀ N₀ le_rfl)
  calc
    |∑' n, lam (n + N) * a (n + N) x * b (n + N) y|
        ≤ Real.sqrt ((∑' n, lam n * a n x ^ 2) - ∑ n ∈ Finset.range N, lam n * a n x ^ 2) *
            Real.sqrt M := htail_bound
    _ < Real.sqrt (ε ^ 2 / M) * Real.sqrt M :=
      mul_lt_mul_of_pos_right
        (Real.sqrt_lt_sqrt (sub_nonneg.mpr (ha_sum.sum_le_tsum (Finset.range N)
          fun n _ => mul_nonneg (hlam_nonneg n) (sq_nonneg _))) hrem_lt)
        (Real.sqrt_pos.mpr hM_pos)
    _ = ε := by
      rw [Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε.le,
        div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hM_pos)]

lemma mercer_k_series [μ.IsOpenPosMeasure] [Nonempty X] {K : C(X × X, ℝ)}
    (hKsym : ∀ x y, K (x, y) = K (y, x)) (hPSD : IsPSD μ K)
    (lam : ℕ → ℝ) (e : ℕ → C(X, ℝ))
    (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (hparseval : ∀ f : C(X, ℝ),
      HasSum (fun n => lam n * (∫ x, f x * e n x ∂μ) ^ 2) (∫ x, integralOp μ K f x * f x ∂μ))
    (hdiag_le : ∀ N y, ∑ n ∈ Finset.range N, lam n * e n y ^ 2 ≤ K (y, y))
    (M : ℝ) (hM_pos : 0 < M) (hM_bound : ∀ y, K (y, y) ≤ M)
    (g : C(X, ℝ)) (x : X) :
    integralOp μ K g x = ∑' n, lam n * e n x * ∫ z, g z * e n z ∂μ := by
  let K_rem : ℕ → C(X × X, ℝ) := fun N =>
    { toFun := fun p => K p - ∑ n ∈ Finset.range N, lam n * e n p.1 * e n p.2
      continuous_toFun := by fun_prop }
  have hK_rem_PSD : ∀ N, IsPSD μ (K_rem N) := fun N =>
    mercer_rem_PSD μ lam e hlam_nonneg hparseval N
  obtain ⟨CK, hCK_pos, hTK_bound⟩ := integralOp_L2_bound μ hPSD
  let c : ℕ → ℝ := fun n => ∫ z, g z * e n z ∂μ
  let T_N : ℕ → C(X, ℝ) := fun N => integralOp μ (K_rem N) g
  have hT_N_eq : ∀ N z, T_N N z =
      integralOp μ K g z - ∑ n ∈ Finset.range N, lam n * c n * e n z := by
    intro N z
    change ∫ y, (K (z, y) - ∑ n ∈ Finset.range N, lam n * e n z * e n y) * g y ∂μ = _
    have hsub : ∀ y, (K (z, y) - ∑ n ∈ Finset.range N, lam n * e n z * e n y) * g y =
        K (z, y) * g y - ∑ n ∈ Finset.range N, (lam n * e n z) * (g y * e n y) := by
      intro y
      rw [sub_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [hsub]
    have hintL : Integrable (fun y => K (z, y) * g y) μ :=
      integrable_of_continuous μ (by fun_prop)
    have hintR : ∀ n < N, Integrable (fun y => (lam n * e n z) * (g y * e n y)) μ :=
      fun n _ => integrable_of_continuous μ (by fun_prop)
    rw [integral_sub hintL (integrable_range_sum μ N hintR), integral_range_sum μ N hintR]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul]
    dsimp only [c]; ring
  have hTN_L2 : ∀ N, ∫ z, T_N N z ^ 2 ∂μ ≤
      CK * ((∫ z, integralOp μ K g z * g z ∂μ) - ∑ n ∈ Finset.range N, lam n * c n ^ 2) := by
    intro N
    let B : C(X, ℝ) → C(X, ℝ) → ℝ := fun u v => ∫ z, integralOp μ (K_rem N) u z * v z ∂μ
    have hB_nonneg : ∀ u, 0 ≤ B u u := fun u => integralOp_nonneg μ (hK_rem_PSD N) u
    have hB_sym : ∀ u v, B u v = B v u := by
      intro u v
      dsimp only [B]
      rw [integralOp_symm μ (fun a b => ?_) u v]
      · simp_rw [mul_comm]
      · change K (a, b) - ∑ n ∈ Finset.range N, lam n * e n a * e n b =
          K (b, a) - ∑ n ∈ Finset.range N, lam n * e n b * e n a
        rw [hKsym a b]
        congr 1; refine Finset.sum_congr rfl fun n _ => by ring
    have hB_add : ∀ u v w, B (u + v) w = B u w + B v w := by
      intro u v w
      have hpt : ∀ z, integralOp μ (K_rem N) (u + v) z * w z =
          integralOp μ (K_rem N) u z * w z + integralOp μ (K_rem N) v z * w z := by
        intro z
        have hint1 : Integrable (fun y => K_rem N (z, y) * u y) μ :=
          integrable_of_continuous μ (by fun_prop)
        have hint2 : Integrable (fun y => K_rem N (z, y) * v y) μ :=
          integrable_of_continuous μ (by fun_prop)
        have hsum_y : integralOp μ (K_rem N) (u + v) z =
            integralOp μ (K_rem N) u z + integralOp μ (K_rem N) v z := by
          change ∫ y, K_rem N (z, y) * (u y + v y) ∂μ = _
          simp_rw [mul_add]
          exact integral_add hint1 hint2
        rw [hsum_y, add_mul]
      change ∫ z, integralOp μ (K_rem N) (u + v) z * w z ∂μ =
        (∫ z, integralOp μ (K_rem N) u z * w z ∂μ) + ∫ z, integralOp μ (K_rem N) v z * w z ∂μ
      simp_rw [hpt]
      exact integral_add
        (integrable_of_continuous μ ((integralOp μ (K_rem N) u).continuous.mul w.continuous))
        (integrable_of_continuous μ ((integralOp μ (K_rem N) v).continuous.mul w.continuous))
    have hB_smul : ∀ (t : ℝ) u v, B (t • u) v = t * B u v := by
      intro t u v
      have hpt : ∀ z, integralOp μ (K_rem N) (t • u) z * v z =
          t * (integralOp μ (K_rem N) u z * v z) := by
        intro z
        have hsmul_y : integralOp μ (K_rem N) (t • u) z = t * integralOp μ (K_rem N) u z := by
          change ∫ y, K_rem N (z, y) * (t * u y) ∂μ = _
          have hpt2 : ∀ y, K_rem N (z, y) * (t * u y) = t * (K_rem N (z, y) * u y) := fun y => by ring
          simp_rw [hpt2]
          exact integral_const_mul _ _
        rw [hsmul_y, mul_assoc]
      change ∫ z, integralOp μ (K_rem N) (t • u) z * v z ∂μ =
        t * ∫ z, integralOp μ (K_rem N) u z * v z ∂μ
      simp_rw [hpt]
      exact integral_const_mul _ _
    have hB_cs : ∀ u v, (B u v) ^ 2 ≤ B u u * B v v := by
      intro u v
      have hquad : ∀ t : ℝ, 0 ≤ B (t • u + v) (t • u + v) := fun t => hB_nonneg _
      have hexp : ∀ t : ℝ, B (t • u + v) (t • u + v) =
          B u u * t ^ 2 + 2 * B u v * t + B v v := by
        intro t
        have h1 : B (t • u + v) (t • u + v) =
            B (t • u) (t • u + v) + B v (t • u + v) := hB_add (t • u) v (t • u + v)
        have h2 : B (t • u) (t • u + v) = B (t • u) (t • u) + B (t • u) v := by
          rw [hB_sym (t • u) (t • u + v), hB_add, hB_sym (t • u) (t • u), hB_sym v (t • u)]
        have h3 : B v (t • u + v) = B v (t • u) + B v v := by
          rw [hB_sym v (t • u + v), hB_add, hB_sym (t • u) v]
        rw [h1, h2, h3, hB_smul, hB_sym u (t • u), hB_smul, hB_smul, hB_sym v (t • u), hB_smul]
        ring
      by_cases hBu : B u u = 0
      · by_cases hBuv : B u v = 0
        · simp [hBuv]; exact mul_nonneg (hB_nonneg u) (hB_nonneg v)
        · have h := hquad (-((B v v + 1) / (2 * B u v)))
          rw [hexp, hBu] at h
          have hcalc : 0 * (-((B v v + 1) / (2 * B u v))) ^ 2 +
              2 * B u v * (-((B v v + 1) / (2 * B u v))) + B v v = -1 := by
            field_simp [hBuv]; ring
          linarith
      · have hBu_pos : 0 < B u u := lt_of_le_of_ne (hB_nonneg u) (Ne.symm hBu)
        have h := hquad (-(B u v) / B u u)
        rw [hexp] at h
        have hcalc : B u u * (-(B u v) / B u u) ^ 2 + 2 * B u v * (-(B u v) / B u u) + B v v =
            B v v - (B u v) ^ 2 / B u u := by
          field_simp [hBu_pos.ne']; ring
        rw [hcalc] at h
        have hle : (B u v) ^ 2 / B u u ≤ B v v := by linarith
        calc
          (B u v) ^ 2 = B u u * ((B u v) ^ 2 / B u u) := by field_simp [hBu_pos.ne']
          _ ≤ B u u * B v v := mul_le_mul_of_nonneg_left hle hBu_pos.le
    have hB_uu : ∀ u, B u u ≤ CK * ∫ z, u z ^ 2 ∂μ := by
      intro u
      have hle : B u u ≤ ∫ z, integralOp μ K u z * u z ∂μ := by
        have hsplit_u : B u u = (∫ z, integralOp μ K u z * u z ∂μ) -
            ∑ n ∈ Finset.range N, lam n * (∫ z, u z * e n z ∂μ) ^ 2 := by
          have h1 : ∀ z, integralOp μ (K_rem N) u z * u z =
              integralOp μ K u z * u z -
                ∑ n ∈ Finset.range N, (lam n * e n z * u z) * ∫ y, u y * e n y ∂μ := by
            intro z
            have hsub : ∀ y, K_rem N (z, y) * u y =
                K (z, y) * u y - ∑ n ∈ Finset.range N, (lam n * e n z) * (u y * e n y) := by
              intro y
              simp only [K_rem, ContinuousMap.coe_mk]
              rw [sub_mul, Finset.sum_mul]
              congr 1; refine Finset.sum_congr rfl fun n _ => by ring
            change (∫ y, K_rem N (z, y) * u y ∂μ) * u z = _
            simp_rw [hsub]
            have hintL : Integrable (fun y => K (z, y) * u y) μ :=
              integrable_of_continuous μ (by fun_prop)
            have hintR : ∀ n < N, Integrable (fun y => (lam n * e n z) * (u y * e n y)) μ :=
              fun n _ => integrable_of_continuous μ (by fun_prop)
            rw [integral_sub hintL (integrable_range_sum μ N hintR),
              integral_range_sum μ N hintR, sub_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [integral_const_mul]; ring
          change ∫ z, integralOp μ (K_rem N) u z * u z ∂μ = _
          simp_rw [h1]
          have hintL : Integrable (fun z => integralOp μ K u z * u z) μ :=
            integrable_of_continuous μ ((integralOp μ K u).continuous.mul u.continuous)
          have hintR : ∀ n < N,
              Integrable (fun z => (lam n * e n z * u z) * ∫ y, u y * e n y ∂μ) μ := fun n _ =>
            integrable_of_continuous μ (by fun_prop)
          rw [integral_sub hintL (integrable_range_sum μ N hintR), integral_range_sum μ N hintR]
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          have hpt : ∀ z, (lam n * e n z * u z) * ∫ y, u y * e n y ∂μ =
              (lam n * ∫ y, u y * e n y ∂μ) * (u z * e n z) := fun z => by ring
          simp_rw [hpt, integral_const_mul, sq]; ring
        rw [hsplit_u]
        linarith [Finset.sum_nonneg (s := Finset.range N) fun n _ =>
          mul_nonneg (hlam_nonneg n) (sq_nonneg (∫ z, u z * e n z ∂μ))]
      exact hle.trans (hTK_bound u)
    have hB_g_eq : B g g = (∫ z, integralOp μ K g z * g z ∂μ) -
        ∑ n ∈ Finset.range N, lam n * c n ^ 2 := by
      have hpt : ∀ z, integralOp μ (K_rem N) g z * g z =
          (integralOp μ K g z - ∑ n ∈ Finset.range N, lam n * c n * e n z) * g z :=
        fun z => by rw [← hT_N_eq N z]
      change ∫ z, integralOp μ (K_rem N) g z * g z ∂μ = _
      simp_rw [hpt, sub_mul, Finset.sum_mul]
      have hintL : Integrable (fun z => integralOp μ K g z * g z) μ :=
        integrable_of_continuous μ ((integralOp μ K g).continuous.mul g.continuous)
      have hintR : ∀ n < N, Integrable (fun z => lam n * c n * e n z * g z) μ := fun n _ =>
        integrable_of_continuous μ (by fun_prop)
      rw [integral_sub hintL (integrable_range_sum μ N hintR), integral_range_sum μ N hintR]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      have hpt2 : ∀ z, lam n * c n * e n z * g z = (lam n * c n) * (g z * e n z) :=
        fun z => by ring
      simp_rw [hpt2, integral_const_mul]
      dsimp only [c]; ring
    have hcs_g := hB_cs g (T_N N)
    have hB_g_TN : B g (T_N N) = ∫ z, T_N N z ^ 2 ∂μ := by
      change ∫ z, T_N N z * T_N N z ∂μ = _
      simp_rw [sq]
    rw [hB_g_TN, hB_g_eq] at hcs_g
    have hB_TN_TN := hB_uu (T_N N)
    have hsq : (∫ z, T_N N z ^ 2 ∂μ) ^ 2 ≤
        (CK * ((∫ z, integralOp μ K g z * g z ∂μ) - ∑ n ∈ Finset.range N, lam n * c n ^ 2)) *
          (∫ z, T_N N z ^ 2 ∂μ) := by
      calc
        (∫ z, T_N N z ^ 2 ∂μ) ^ 2
            ≤ ((∫ z, integralOp μ K g z * g z ∂μ) - ∑ n ∈ Finset.range N, lam n * c n ^ 2) *
                B (T_N N) (T_N N) := hcs_g
        _ ≤ ((∫ z, integralOp μ K g z * g z ∂μ) - ∑ n ∈ Finset.range N, lam n * c n ^ 2) *
                (CK * ∫ z, T_N N z ^ 2 ∂μ) := by
          gcongr
          exact sub_nonneg.mpr (sum_le_hasSum (Finset.range N)
            (fun n _ => mul_nonneg (hlam_nonneg n) (sq_nonneg _)) (hparseval g))
        _ = (CK * ((∫ z, integralOp μ K g z * g z ∂μ) -
              ∑ n ∈ Finset.range N, lam n * c n ^ 2)) * (∫ z, T_N N z ^ 2 ∂μ) := by ring
    by_cases h0 : ∫ z, T_N N z ^ 2 ∂μ = 0
    · rw [h0]
      exact mul_nonneg hCK_pos.le (sub_nonneg.mpr (sum_le_hasSum (Finset.range N)
        (fun n _ => mul_nonneg (hlam_nonneg n) (sq_nonneg _)) (hparseval g)))
    · have hpos : 0 < ∫ z, T_N N z ^ 2 ∂μ :=
        lt_of_le_of_ne (integral_nonneg fun z => sq_nonneg _) (Ne.symm h0)
      rw [sq] at hsq
      exact le_of_mul_le_mul_right hsq hpos
  let Tg_series : X → ℝ := fun z => ∑' n, lam n * c n * e n z
  have hTg_unif : TendstoUniformly
      (fun N z => ∑ n ∈ Finset.range N, lam n * c n * e n z) Tg_series atTop := by
    let c_const : ℕ → C(X, ℝ) := fun n => ContinuousMap.const X (c n)
    have hc_sum : Summable (fun n => lam n * c_const n x ^ 2) := (hparseval g).summable
    exact unif_series_bound hlam_nonneg x M hM_pos hc_sum fun N y =>
      (hdiag_le N y).trans (hM_bound y)
  have hTg_cont : Continuous Tg_series :=
    hTg_unif.continuous (Eventually.of_forall fun N => by
      induction N with
      | zero => simpa using continuous_const
      | succ N ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (by fun_prop)).frequently
  have hL2_zero : ∫ z, (integralOp μ K g z - Tg_series z) ^ 2 ∂μ = 0 := by
    have hlim1 : Tendsto (fun N => ∫ z, T_N N z ^ 2 ∂μ) atTop (nhds 0) := by
      have hlim_rhs : Tendsto (fun N => CK * ((∫ z, integralOp μ K g z * g z ∂μ) -
          ∑ n ∈ Finset.range N, lam n * c n ^ 2)) atTop (nhds 0) := by
        have h1 := (hparseval g).tendsto_sum_nat.const_sub (∫ z, integralOp μ K g z * g z ∂μ)
        simp only [sub_self] at h1
        simpa using h1.const_mul CK
      exact squeeze_zero (fun N => integral_nonneg fun z => sq_nonneg _) hTN_L2 hlim_rhs
    have hlim2 : Tendsto (fun N => ∫ z, T_N N z ^ 2 ∂μ) atTop
        (nhds (∫ z, (integralOp μ K g z - Tg_series z) ^ 2 ∂μ)) := by
      have hunif_sq : TendstoUniformly (fun N z => T_N N z ^ 2)
          (fun z => (integralOp μ K g z - Tg_series z) ^ 2) atTop := by
        obtain ⟨M1, hM1_pos, hM1⟩ : ∃ M1 : ℝ, 0 < M1 ∧
            ∀ z, |integralOp μ K g z - Tg_series z| ≤ M1 := by
          obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
            ((integralOp μ K g).continuous.sub hTg_cont).abs.continuousOn
          refine ⟨|integralOp μ K g z₀ - Tg_series z₀| + 1, by positivity, fun z => ?_⟩
          have hz := hz₀ (Set.mem_univ z)
          dsimp only [Function.comp_def, FunLike.coe_sub, Pi.sub_apply] at hz
          exact le_trans hz (by linarith)
        rw [Metric.tendstoUniformly_iff] at hTg_unif ⊢
        intro ε hε
        let δ := min 1 (ε / (2 * M1 + 1))
        have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hTg_unif δ hδ_pos)
        refine eventually_atTop.mpr ⟨N₀, fun N hN z => ?_⟩
        have hdiff_z : |T_N N z - (integralOp μ K g z - Tg_series z)| < δ := by
          have h1 := hN₀ N hN z
          rw [Real.dist_eq] at h1
          simpa [hT_N_eq N z, abs_sub_comm, sub_sub_cancel_left] using h1
        have hsum_z : |T_N N z + (integralOp μ K g z - Tg_series z)| ≤ 2 * M1 + 1 := by
          have hle1 : |T_N N z - (integralOp μ K g z - Tg_series z)| ≤ 1 :=
            hdiff_z.le.trans (min_le_left _ _)
          have hle_abs := abs_sub_abs_le_abs_sub (T_N N z) (integralOp μ K g z - Tg_series z)
          have hle2 : |T_N N z| ≤ M1 + 1 := by linarith [hM1 z, hle1, hle_abs]
          calc
            |T_N N z + (integralOp μ K g z - Tg_series z)|
                ≤ |T_N N z| + |integralOp μ K g z - Tg_series z| := abs_add_le _ _
            _ ≤ (M1 + 1) + M1 := add_le_add hle2 (hM1 z)
            _ = 2 * M1 + 1 := by ring
        rw [Real.dist_eq, abs_sub_comm]
        calc
          |T_N N z ^ 2 - (integralOp μ K g z - Tg_series z) ^ 2|
              = |T_N N z - (integralOp μ K g z - Tg_series z)| *
                  |T_N N z + (integralOp μ K g z - Tg_series z)| := by
                rw [← abs_mul]; congr 1; ring
          _ ≤ |T_N N z - (integralOp μ K g z - Tg_series z)| * (2 * M1 + 1) :=
            mul_le_mul_of_nonneg_left hsum_z (abs_nonneg _)
          _ < δ * (2 * M1 + 1) := mul_lt_mul_of_pos_right hdiff_z (by positivity)
          _ ≤ (ε / (2 * M1 + 1)) * (2 * M1 + 1) := by
            gcongr; exact min_le_right _ _
          _ = ε := div_mul_cancel₀ ε (by positivity)
      exact tendsto_integral_of_unif μ hunif_sq
        (fun N => integrable_of_continuous μ ((T_N N).continuous.pow 2))
        (integrable_of_continuous μ (((integralOp μ K g).continuous.sub hTg_cont).pow 2))
    exact tendsto_nhds_unique hlim2 hlim1
  rw [integral_eq_zero_iff_of_nonneg (f := fun z => (integralOp μ K g z - Tg_series z) ^ 2)
    (fun z => sq_nonneg _)
    (integrable_of_continuous μ (((integralOp μ K g).continuous.sub hTg_cont).pow 2))] at hL2_zero
  have hpt_eq : integralOp μ K g x - Tg_series x = 0 := by
    by_contra hne
    have hpos : 0 < (integralOp μ K g x - Tg_series x) ^ 2 := sq_pos_of_ne_zero hne
    have hopen : IsOpen {w : X | 0 < (integralOp μ K g w - Tg_series w) ^ 2} :=
      isOpen_lt continuous_const (((integralOp μ K g).continuous.sub hTg_cont).pow 2)
    have hmeas_pos : 0 < μ {w : X | 0 < (integralOp μ K g w - Tg_series w) ^ 2} :=
      hopen.measure_pos μ ⟨x, hpos⟩
    have hnull : μ {w : X | (integralOp μ K g w - Tg_series w) ^ 2 ≠ 0} = 0 :=
      ae_iff.mp hL2_zero
    have hsub : {w : X | 0 < (integralOp μ K g w - Tg_series w) ^ 2} ⊆
        {w : X | (integralOp μ K g w - Tg_series w) ^ 2 ≠ 0} := fun w hw => ne_of_gt hw
    exact hmeas_pos.ne' (measure_mono_null hsub hnull)
  calc
    integralOp μ K g x = Tg_series x := sub_eq_zero.mp hpt_eq
    _ = ∑' n, lam n * e n x * ∫ z, g z * e n z ∂μ := by
      refine tsum_congr fun n => ?_
      dsimp only [c]; ring

lemma mercer_unif {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {K : C(X × X, ℝ)} (lam : ℕ → ℝ) (e : ℕ → C(X, ℝ))
    (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (hdiag_le : ∀ N x, ∑ n ∈ Finset.range N, lam n * e n x ^ 2 ≤ K (x, x))
    (hsum_abs : ∀ x y, Summable (fun n => |lam n * e n x * e n y|))
    (hS_eq_K : ∀ x y, HasSum (fun n => lam n * e n x * e n y) (K (x, y))) :
    TendstoUniformly
      (fun N (p : X × X) => ∑ n ∈ Finset.range N, lam n * e n p.1 * e n p.2) K atTop ∧
    TendstoUniformly
      (fun N x => ∑ n ∈ Finset.range N, lam n * e n x ^ 2) (fun x => K (x, x)) atTop := by
  let g_diag : ℕ → C(X, ℝ) := fun N =>
    { toFun := fun x => K (x, x) - ∑ n ∈ Finset.range N, lam n * e n x ^ 2
      continuous_toFun := by fun_prop }
  have hg_nonneg : ∀ N x, 0 ≤ g_diag N x := fun N x => sub_nonneg.mpr (hdiag_le N x)
  have hg_anti : ∀ N x, g_diag (N + 1) x ≤ g_diag N x := by
    intro N x
    simp only [g_diag, ContinuousMap.coe_mk, Finset.sum_range_succ]
    linarith [mul_nonneg (hlam_nonneg N) (sq_nonneg (e N x))]
  have hg_tend : ∀ x, Tendsto (fun N => g_diag N x) atTop (nhds 0) := by
    intro x
    have h1 := (hS_eq_K x x).tendsto_sum_nat
    have h2 : ∀ N, ∑ n ∈ Finset.range N, lam n * e n x ^ 2 =
        ∑ n ∈ Finset.range N, lam n * e n x * e n x := fun N =>
      Finset.sum_congr rfl fun n _ => by rw [sq]; ring
    change Tendsto (fun N => K (x, x) - ∑ n ∈ Finset.range N, lam n * e n x ^ 2) atTop (nhds 0)
    simp_rw [h2]
    have h3 := h1.const_sub (K (x, x))
    simpa [sub_self] using h3
  have hg_unif : TendstoUniformly (fun N x => g_diag N x) (fun _ => 0) atTop :=
    dini_theorem g_diag hg_nonneg hg_anti hg_tend
  constructor
  · rw [Metric.tendstoUniformly_iff] at hg_unif ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hg_unif ε hε)
    refine eventually_atTop.mpr ⟨N₀, fun N hN p => ?_⟩
    have hdiff_tsum : K p - ∑ n ∈ Finset.range N, lam n * e n p.1 * e n p.2 =
        ∑' n, lam (n + N) * e (n + N) p.1 * e (n + N) p.2 := by
      have hsum_p : Summable (fun n => lam n * e n p.1 * e n p.2) :=
        (by simpa [Real.norm_eq_abs] using hsum_abs p.1 p.2 :
          Summable (fun n => ‖lam n * e n p.1 * e n p.2‖)).of_norm
      have hsplit := hsum_p.sum_add_tsum_nat_add N
      rw [(hS_eq_K p.1 p.2).tsum_eq] at hsplit
      linarith
    rw [Real.dist_eq, hdiff_tsum]
    have htail_bound : |∑' n, lam (n + N) * e (n + N) p.1 * e (n + N) p.2| ≤
        Real.sqrt (g_diag N p.1) * Real.sqrt (g_diag N p.2) := by
      have htsum_abs : |∑' n, lam (n + N) * e (n + N) p.1 * e (n + N) p.2| ≤
          ∑' n, |lam (n + N) * e (n + N) p.1 * e (n + N) p.2| := by
        have hs : Summable (fun n => |lam (n + N) * e (n + N) p.1 * e (n + N) p.2|) :=
          (hsum_abs p.1 p.2).comp_injective (add_left_injective N)
        have hs' : Summable (fun n => ‖lam (n + N) * e (n + N) p.1 * e (n + N) p.2‖) := by
          simpa only [Real.norm_eq_abs] using hs
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs'
      refine htsum_abs.trans ?_
      have hlim_abs : Tendsto
          (fun k => ∑ n ∈ Finset.range k, |lam (n + N) * e (n + N) p.1 * e (n + N) p.2|)
          atTop (nhds (∑' n, |lam (n + N) * e (n + N) p.1 * e (n + N) p.2|)) :=
        ((hsum_abs p.1 p.2).comp_injective (add_left_injective N)).hasSum.tendsto_sum_nat
      refine le_of_tendsto hlim_abs (Eventually.of_forall fun k => ?_)
      have hcs_k : (∑ n ∈ Finset.range k, |lam (n + N) * e (n + N) p.1 * e (n + N) p.2|) ^ 2 ≤
          (∑ n ∈ Finset.range k, lam (n + N) * e (n + N) p.1 ^ 2) *
            (∑ n ∈ Finset.range k, lam (n + N) * e (n + N) p.2 ^ 2) := by
        have h1 : ∑ n ∈ Finset.range k, |lam (n + N) * e (n + N) p.1 * e (n + N) p.2| =
            ∑ n ∈ Finset.range k,
              (Real.sqrt (lam (n + N)) * |e (n + N) p.1|) *
              (Real.sqrt (lam (n + N)) * |e (n + N) p.2|) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hlam_nonneg _)]
          calc
            lam (n + N) * |e (n + N) p.1| * |e (n + N) p.2|
                = (Real.sqrt (lam (n + N)) * Real.sqrt (lam (n + N))) *
                    |e (n + N) p.1| * |e (n + N) p.2| := by rw [Real.mul_self_sqrt (hlam_nonneg _)]
            _ = (Real.sqrt (lam (n + N)) * |e (n + N) p.1|) *
                  (Real.sqrt (lam (n + N)) * |e (n + N) p.2|) := by ring
        rw [h1]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
          (fun n => Real.sqrt (lam (n + N)) * |e (n + N) p.1|)
          (fun n => Real.sqrt (lam (n + N)) * |e (n + N) p.2|)
        refine hcs.trans_eq ?_
        congr 1 <;> refine Finset.sum_congr rfl fun n _ => ?_
        · rw [mul_pow, Real.sq_sqrt (hlam_nonneg _), sq_abs]
        · rw [mul_pow, Real.sq_sqrt (hlam_nonneg _), sq_abs]
      have h1_le : ∑ n ∈ Finset.range k, lam (n + N) * e (n + N) p.1 ^ 2 ≤ g_diag N p.1 := by
        have hsub : ∑ n ∈ Finset.range (N + k), lam n * e n p.1 ^ 2 ≤ K (p.1, p.1) :=
          hdiag_le (N + k) p.1
        have hsplit := Finset.sum_range_add (fun n => lam n * e n p.1 ^ 2) N k
        have hsplit' : ∑ n ∈ Finset.range (N + k), lam n * e n p.1 ^ 2 =
            ∑ n ∈ Finset.range N, lam n * e n p.1 ^ 2 +
              ∑ n ∈ Finset.range k, lam (n + N) * e (n + N) p.1 ^ 2 := by
          simpa [add_comm] using hsplit
        simp only [g_diag, ContinuousMap.coe_mk]
        linarith
      have h2_le : ∑ n ∈ Finset.range k, lam (n + N) * e (n + N) p.2 ^ 2 ≤ g_diag N p.2 := by
        have hsub : ∑ n ∈ Finset.range (N + k), lam n * e n p.2 ^ 2 ≤ K (p.2, p.2) :=
          hdiag_le (N + k) p.2
        have hsplit := Finset.sum_range_add (fun n => lam n * e n p.2 ^ 2) N k
        have hsplit' : ∑ n ∈ Finset.range (N + k), lam n * e n p.2 ^ 2 =
            ∑ n ∈ Finset.range N, lam n * e n p.2 ^ 2 +
              ∑ n ∈ Finset.range k, lam (n + N) * e (n + N) p.2 ^ 2 := by
          simpa [add_comm] using hsplit
        simp only [g_diag, ContinuousMap.coe_mk]
        linarith
      have hsq_le : (∑ n ∈ Finset.range k, |lam (n + N) * e (n + N) p.1 * e (n + N) p.2|) ^ 2 ≤
          g_diag N p.1 * g_diag N p.2 :=
        hcs_k.trans (mul_le_mul h1_le h2_le
          (Finset.sum_nonneg fun n _ => mul_nonneg (hlam_nonneg _) (sq_nonneg _))
          (hg_nonneg N p.1))
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun n _ => abs_nonneg _)]
      calc
        Real.sqrt ((∑ n ∈ Finset.range k, |lam (n + N) * e (n + N) p.1 * e (n + N) p.2|) ^ 2)
            ≤ Real.sqrt (g_diag N p.1 * g_diag N p.2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (g_diag N p.1) * Real.sqrt (g_diag N p.2) := Real.sqrt_mul (hg_nonneg N p.1) _
    have hp1 : g_diag N p.1 < ε := by
      have := hN₀ N hN p.1
      rwa [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg N p.1)] at this
    have hp2 : g_diag N p.2 < ε := by
      have := hN₀ N hN p.2
      rwa [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg N p.2)] at this
    calc
      |∑' n, lam (n + N) * e (n + N) p.1 * e (n + N) p.2|
          ≤ Real.sqrt (g_diag N p.1) * Real.sqrt (g_diag N p.2) := htail_bound
      _ < Real.sqrt ε * Real.sqrt ε :=
        mul_lt_mul' (Real.sqrt_lt_sqrt (hg_nonneg N p.1) hp1).le
          (Real.sqrt_lt_sqrt (hg_nonneg N p.2) hp2) (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hε)
      _ = ε := Real.mul_self_sqrt hε.le
  · rw [Metric.tendstoUniformly_iff] at hg_unif ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hg_unif ε hε)
    refine eventually_atTop.mpr ⟨N₀, fun N hN x => ?_⟩
    simpa [g_diag, Real.dist_eq, abs_sub_comm] using hN₀ N hN x

end MercerHelpers

section MercerTheorem

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- **Mercer's Theorem**: Let `K : C(X × X, ℝ)` be a continuous symmetric positive semi-definite
kernel on a compact metric space `X` with finite strictly positive Borel measure `μ`.
Given an orthonormal eigensystem `(lam, e)` of `T_K` (`lam n ≥ 0`, `∫ e n * e m ∂μ = δ_{nm}`,
and Parseval spectral identity `∫ (T_K f) f ∂μ = ∑' n, lam n * (∫ f * e n ∂μ)^2`):
1. **Diagonal bound**: `∀ N x, ∑ n ∈ Finset.range N, lam n * e n x ^ 2 ≤ K (x, x)`.
2. **Absolute pointwise convergence**: `∀ x y, Summable (fun n => |lam n * e n x * e n y|)` and
   `HasSum (fun n => lam n * e n x * e n y) (K (x, y))`.
3. **Uniform convergence on `X × X`**:
   `TendstoUniformly (fun N (p : X × X) => ∑ n ∈ Finset.range N, lam n * e n p.1 * e n p.2) K atTop`.
4. **Trace formula**: `HasSum lam (∫ x, K (x, x) ∂μ)`. -/
theorem mercer_theorem {K : C(X × X, ℝ)}
    (hKsym : ∀ x y, K (x, y) = K (y, x)) (hPSD : IsPSD μ K)
    (lam : ℕ → ℝ) (e : ℕ → C(X, ℝ))
    (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (he_orthonorm : ∀ n m, ∫ x, e n x * e m x ∂μ = if n = m then 1 else 0)
    (hparseval : ∀ f : C(X, ℝ),
      HasSum (fun n => lam n * (∫ x, f x * e n x ∂μ) ^ 2) (∫ x, integralOp μ K f x * f x ∂μ)) :
    (∀ N x, ∑ n ∈ Finset.range N, lam n * e n x ^ 2 ≤ K (x, x)) ∧
    (∀ x y, Summable (fun n => |lam n * e n x * e n y|) ∧
      HasSum (fun n => lam n * e n x * e n y) (K (x, y))) ∧
    TendstoUniformly
      (fun N (p : X × X) => ∑ n ∈ Finset.range N, lam n * e n p.1 * e n p.2) K atTop ∧
    HasSum lam (∫ x, K (x, x) ∂μ) := by
  have hX_ne : Nonempty X := by
    by_contra h_empty
    have : IsEmpty X := not_nonempty_iff.mp h_empty
    have h0 := he_orthonorm 0 0
    rw [integral_of_isEmpty] at h0
    simp at h0
  let K_rem : ℕ → C(X × X, ℝ) := fun N =>
    { toFun := fun p => K p - ∑ n ∈ Finset.range N, lam n * e n p.1 * e n p.2
      continuous_toFun := by fun_prop }
  have hK_rem_PSD : ∀ N, IsPSD μ (K_rem N) := fun N =>
    mercer_rem_PSD μ lam e hlam_nonneg hparseval N
  have hdiag_le : ∀ N x, ∑ n ∈ Finset.range N, lam n * e n x ^ 2 ≤ K (x, x) := by
    intro N x
    have hnn := kernel_diag_nonneg μ (hK_rem_PSD N) x
    change 0 ≤ K (x, x) - ∑ n ∈ Finset.range N, lam n * e n x * e n x at hnn
    have hsq : ∑ n ∈ Finset.range N, lam n * e n x ^ 2 =
        ∑ n ∈ Finset.range N, lam n * e n x * e n x := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [sq]; ring
    linarith
  have hdiag_summable : ∀ x, Summable (fun n => lam n * e n x ^ 2) := fun x =>
    summable_of_sum_range_le (fun n => mul_nonneg (hlam_nonneg n) (sq_nonneg _))
      (fun N => hdiag_le N x)
  have hsum_abs : ∀ x y, Summable (fun n => |lam n * e n x * e n y|) := by
    intro x y
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
      (((hdiag_summable x).add (hdiag_summable y)).div_const 2)
    have hnn := hlam_nonneg n
    rw [abs_mul, abs_mul, abs_of_nonneg hnn]
    have hsq : 0 ≤ (|e n x| - |e n y|) ^ 2 := sq_nonneg _
    have h2 : 2 * (|e n x| * |e n y|) ≤ e n x ^ 2 + e n y ^ 2 := by
      nlinarith [hsq, sq_abs (e n x), sq_abs (e n y)]
    nlinarith
  obtain ⟨M, hM_pos, hM_bound⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x, K (x, x) ≤ M := by
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (K.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn
    refine ⟨max (K (x₀, x₀)) 0 + 1, by positivity, fun x => ?_⟩
    have hx := hx₀ (Set.mem_univ x)
    dsimp only [Function.comp_def, id_eq] at hx
    exact le_trans hx (le_trans (le_max_left _ _) (by linarith))
  let S : X → X → ℝ := fun x y => ∑' n, lam n * e n x * e n y
  have hS_unif_y : ∀ x, TendstoUniformly
      (fun N y => ∑ n ∈ Finset.range N, lam n * e n x * e n y) (S x) atTop := fun x =>
    unif_series_bound hlam_nonneg x M hM_pos (hdiag_summable x) fun N y =>
      (hdiag_le N y).trans (hM_bound y)
  have hS_cont : ∀ x, Continuous (S x) := fun x =>
    (hS_unif_y x).continuous (Eventually.of_forall fun N => by
      induction N with
      | zero => simpa using continuous_const
      | succ N ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (by fun_prop)).frequently
  have hS_eq_K : ∀ x y, HasSum (fun n => lam n * e n x * e n y) (K (x, y)) := by
    intro x y
    have hsum_S : HasSum (fun n => lam n * e n x * e n y) (S x y) :=
      ((hsum_abs x y).of_norm).hasSum
    suffices h : S x y = K (x, y) by rwa [← h]
    have hdiff_zero : ∀ g : C(X, ℝ), ∫ z, (K (x, z) - S x z) * g z ∂μ = 0 := by
      intro g
      have hT_K : ∫ z, K (x, z) * g z ∂μ = integralOp μ K g x := rfl
      have hS_int : ∫ z, S x z * g z ∂μ = ∑' n, lam n * e n x * ∫ z, g z * e n z ∂μ := by
        have hunif_g : TendstoUniformly
            (fun N z => (∑ n ∈ Finset.range N, lam n * e n x * e n z) * g z)
            (fun z => S x z * g z) atTop := by
          obtain ⟨Mg, hMg_pos, hMg⟩ : ∃ Mg : ℝ, 0 < Mg ∧ ∀ z, |g z| ≤ Mg := by
            obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
              g.continuous.abs.continuousOn
            exact ⟨|g z₀| + 1, by positivity, fun z => le_trans (hz₀ (Set.mem_univ z)) (by linarith)⟩
          have hS_unif_y_x := Metric.tendstoUniformly_iff.mp (hS_unif_y x)
          rw [Metric.tendstoUniformly_iff]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hS_unif_y_x (ε / Mg) (div_pos hε hMg_pos))
          refine eventually_atTop.mpr ⟨N₀, fun N hN z => ?_⟩
          rw [Real.dist_eq, ← sub_mul, abs_mul]
          have hnz := hN₀ N hN z
          rw [Real.dist_eq] at hnz
          calc
            |S x z - ∑ n ∈ Finset.range N, lam n * e n x * e n z| * |g z|
                ≤ |S x z - ∑ n ∈ Finset.range N, lam n * e n x * e n z| * Mg :=
                  mul_le_mul_of_nonneg_left (hMg z) (abs_nonneg _)
            _ < (ε / Mg) * Mg := mul_lt_mul_of_pos_right hnz hMg_pos
            _ = ε := div_mul_cancel₀ ε hMg_pos.ne'
        have hlim_int : Tendsto (fun N => ∫ z, (∑ n ∈ Finset.range N, lam n * e n x * e n z) * g z ∂μ)
            atTop (nhds (∫ z, S x z * g z ∂μ)) :=
          tendsto_integral_of_unif μ hunif_g
            (fun N => integrable_of_continuous μ (by fun_prop))
            (integrable_of_continuous μ ((hS_cont x).mul g.continuous))
        have hsum_eq : ∀ N, ∫ z, (∑ n ∈ Finset.range N, lam n * e n x * e n z) * g z ∂μ =
            ∑ n ∈ Finset.range N, lam n * e n x * ∫ z, g z * e n z ∂μ := by
          intro N
          simp_rw [Finset.sum_mul]
          rw [integral_range_sum μ N fun n _ => integrable_of_continuous μ (by fun_prop)]
          refine Finset.sum_congr rfl fun n _ => ?_
          calc
            ∫ z, lam n * e n x * e n z * g z ∂μ
                = ∫ z, (lam n * e n x) * (g z * e n z) ∂μ := by
                  refine integral_congr_ae (Eventually.of_forall fun z => by ring)
            _ = lam n * e n x * ∫ z, g z * e n z ∂μ := integral_const_mul _ _
        simp_rw [hsum_eq] at hlim_int
        have hsumb : Summable (fun n => lam n * e n x * ∫ z, g z * e n z ∂μ) := by
          have h1 : ∀ n, |lam n * e n x * ∫ z, g z * e n z ∂μ| ≤
              (lam n * e n x ^ 2 + lam n * (∫ z, g z * e n z ∂μ) ^ 2) / 2 := by
            intro n
            have hnn := hlam_nonneg n
            rw [abs_mul, abs_mul, abs_of_nonneg hnn]
            have hsq : 0 ≤ (|e n x| - |∫ z, g z * e n z ∂μ|) ^ 2 := sq_nonneg _
            have h2 : 2 * (|e n x| * |∫ z, g z * e n z ∂μ|) ≤
                e n x ^ 2 + (∫ z, g z * e n z ∂μ) ^ 2 := by
              nlinarith [hsq, sq_abs (e n x), sq_abs (∫ z, g z * e n z ∂μ)]
            nlinarith
          exact (Summable.of_nonneg_of_le (fun n => abs_nonneg _) h1
            (((hdiag_summable x).add (hparseval g).summable).div_const 2)).of_norm
        exact tendsto_nhds_unique hlim_int hsumb.hasSum.tendsto_sum_nat
      have hK_series : integralOp μ K g x = ∑' n, lam n * e n x * ∫ z, g z * e n z ∂μ :=
        mercer_k_series μ hKsym hPSD lam e hlam_nonneg hparseval hdiag_le M hM_pos hM_bound g x
      have hint_sub : ∫ z, (K (x, z) - S x z) * g z ∂μ =
          (∫ z, K (x, z) * g z ∂μ) - ∫ z, S x z * g z ∂μ := by
        simp_rw [sub_mul]
        exact integral_sub
          (integrable_of_continuous μ ((K.continuous.comp (continuous_const.prodMk continuous_id)).mul g.continuous))
          (integrable_of_continuous μ ((hS_cont x).mul g.continuous))
      rw [hint_sub, hT_K, hK_series, hS_int, sub_self]
    let d : C(X, ℝ) :=
      { toFun := fun z => K (x, z) - S x z
        continuous_toFun := (K.continuous.comp (continuous_const.prodMk continuous_id)).sub (hS_cont x) }
    have hd_int : ∫ z, d z ^ 2 ∂μ = 0 := by
      simpa [d, sq] using hdiff_zero d
    have hd_zero : ∀ z, d z = 0 := by
      rw [integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _)
        (integrable_of_continuous μ (d.continuous.pow 2))] at hd_int
      intro z
      by_contra hne
      have hpos : 0 < d z ^ 2 := sq_pos_of_ne_zero hne
      have hopen : IsOpen {w : X | 0 < d w ^ 2} := isOpen_lt continuous_const (d.continuous.pow 2)
      have hmeas_pos : 0 < μ {w : X | 0 < d w ^ 2} := hopen.measure_pos μ ⟨z, hpos⟩
      have hae : ∀ᵐ w ∂μ, d w ^ 2 = 0 := hd_int
      have hnull : μ {w : X | d w ^ 2 ≠ 0} = 0 := ae_iff.mp hae
      have hsub : {w : X | 0 < d w ^ 2} ⊆ {w : X | d w ^ 2 ≠ 0} := fun w hw => ne_of_gt hw
      exact hmeas_pos.ne' (measure_mono_null hsub hnull)
    exact (sub_eq_zero.mp (hd_zero y)).symm
  -- Step B: Uniform convergence on `X × X` via Dini's theorem
  obtain ⟨hK_unif, hunif_diag⟩ := mercer_unif lam e hlam_nonneg hdiag_le hsum_abs hS_eq_K
  -- Step C: Trace formula
  have htrace : HasSum lam (∫ x, K (x, x) ∂μ) := by
    have hlim_int : Tendsto (fun N => ∫ x, ∑ n ∈ Finset.range N, lam n * e n x ^ 2 ∂μ)
        atTop (nhds (∫ x, K (x, x) ∂μ)) :=
      tendsto_integral_of_unif μ hunif_diag
        (fun N => integrable_of_continuous μ (by fun_prop))
        (integrable_of_continuous μ (K.continuous.comp (continuous_id.prodMk continuous_id)))
    have hsum_int : ∀ N, ∫ x, ∑ n ∈ Finset.range N, lam n * e n x ^ 2 ∂μ =
        ∑ n ∈ Finset.range N, lam n := by
      intro N
      rw [integral_range_sum μ N fun n _ => integrable_of_continuous μ (by fun_prop)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul]
      have h1 : ∫ x, e n x ^ 2 ∂μ = 1 := by
        simpa [sq] using he_orthonorm n n
      rw [h1, mul_one]
    simp_rw [hsum_int] at hlim_int
    exact hasSum_iff_tendsto_nat_of_nonneg hlam_nonneg _ |>.mpr hlim_int
  exact ⟨hdiag_le, fun x y => ⟨hsum_abs x y, hS_eq_K x y⟩, hK_unif, htrace⟩

end MercerTheorem

end MercerTheorem
