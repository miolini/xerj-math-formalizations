module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

/-!
# Lax-Wendroff Theorem

We formalize the Lax-Wendroff theorem (1960) for 1D scalar conservation laws
`u_t + f(u)_x = 0` with continuous flux `f : ℝ → ℝ`.

Given a consistent conservative numerical scheme
`U_j^{n+1} = U_j^n - (Δt / Δx) * (F(U_j^n, U_{j+1}^n) - F(U_{j-1}^n, U_j^n))`
with continuous numerical flux `F : ℝ × ℝ → ℝ` satisfying `F(u, u) = f(u)`,
if the piecewise-constant grid approximations `u_k` are uniformly bounded and
converge a.e. on `ℝ × (0, ∞)` to `u` (and initial data `u₀_k → u₀` a.e. on `ℝ`)
as `Δx_k, Δt_k → 0`, then `u` is a weak solution of `u_t + f(u)_x = 0`.

Main declarations:
- `TestFunction`: compactly supported `C¹` test functions on `ℝ × [0, ∞)`.
- `IsWeakSolution`: weak solution of `u_t + f(u)_x = 0` with initial data `u₀`.
- `uApprox`, `u0Approx`: piecewise-constant grid approximations.
- `ConservativeScheme`: consistent conservative numerical scheme structure.
- `lax_wendroff_theorem`: convergence of a uniformly bounded consistent conservative
  scheme implies the limit is a weak solution.
-/

open MeasureTheory Filter Topology

public section

namespace LaxWendroff

section Definitions

/-- A compactly supported `C¹` test function on `ℝ × [0, ∞)`. -/
structure TestFunction where
  val : ℝ × ℝ → ℝ
  dx : ℝ × ℝ → ℝ
  dt : ℝ × ℝ → ℝ
  hasDeriv_x : ∀ x t, HasDerivAt (fun y => val (y, t)) (dx (x, t)) x
  hasDeriv_t : ∀ x t, HasDerivAt (fun s => val (x, s)) (dt (x, t)) t
  continuous_val : Continuous val
  continuous_dx : Continuous dx
  continuous_dt : Continuous dt
  R_bound : ℝ
  T_bound : ℝ
  hR : 0 < R_bound
  hT : 0 < T_bound
  support_subset : ∀ x t, (R_bound ≤ |x| ∨ T_bound ≤ t) →
    val (x, t) = 0 ∧ dx (x, t) = 0 ∧ dt (x, t) = 0

/-- A function `u : ℝ × ℝ → ℝ` is a weak solution of `u_t + f(u)_x = 0` with
initial data `u₀ : ℝ → ℝ` if for every `φ : TestFunction`,
`∫ t in Set.Ioi 0, ∫ x, (u (x, t) * φ.dt (x, t) + f (u (x, t)) * φ.dx (x, t)) + ∫ x, u₀ x * φ.val (x, 0) = 0`. -/
def IsWeakSolution (f : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ φ : TestFunction,
    (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (u (x, t) * φ.dt (x, t) + f (u (x, t)) * φ.dx (x, t))) +
      (∫ x : ℝ, u₀ x * φ.val (x, 0)) = 0

/-- Piecewise-constant grid approximation `u_k(x, t) = U(⌊x/Δx⌋, ⌊t/Δt⌋.toNat)` for `t ≥ 0`. -/
noncomputable def uApprox (dx dt : ℝ) (V : ℤ → ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  V ⌊p.1 / dx⌋ ⌊max p.2 0 / dt⌋.toNat

/-- Piecewise-constant initial data approximation `u₀_k(x) = U(⌊x/Δx⌋, 0)`. -/
noncomputable def u0Approx (dx : ℝ) (V : ℤ → ℕ → ℝ) (x : ℝ) : ℝ :=
  V ⌊x / dx⌋ 0

/-- A consistent conservative 3-point numerical scheme for `u_t + f(u)_x = 0`. -/
structure ConservativeScheme (f : ℝ → ℝ) where
  F : ℝ × ℝ → ℝ
  continuous_F : Continuous F
  consistent : ∀ u : ℝ, F (u, u) = f u
  Δx : ℕ → ℝ
  Δt : ℕ → ℝ
  hΔx_pos : ∀ k, 0 < Δx k
  hΔt_pos : ∀ k, 0 < Δt k
  tendsto_Δx : Tendsto Δx atTop (nhds 0)
  tendsto_Δt : Tendsto Δt atTop (nhds 0)
  U : ℕ → ℤ → ℕ → ℝ
  conservative_update : ∀ k (j : ℤ) (n : ℕ),
    U k j (n + 1) = U k j n - (Δt k / Δx k) * (F (U k j n, U k (j + 1) n) - F (U k (j - 1) n, U k j n))

end Definitions

section DiscreteSummationByParts

/-- Discrete summation by parts in time over `n ∈ Finset.range (N + 1)` when `φ (N) = 0`. -/
private lemma sum_by_parts_time (u : ℕ → ℝ) (φ : ℕ → ℝ) (N : ℕ) (hφN : φ N = 0) :
    (∑ n ∈ Finset.range (N + 1), (u (n + 1) - u n) * φ n) =
      - (u 0 * φ 0) - ∑ n ∈ Finset.Ico 1 (N + 1), u n * (φ n - φ (n - 1)) := by
  cases N with
  | zero =>
    simp [hφN]
  | succ N =>
    have hsplit1 : (∑ n ∈ Finset.range (N + 2), u (n + 1) * φ n) =
        ∑ n ∈ Finset.Ico 1 (N + 3), u n * φ (n - 1) := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_range] at hn; simp only [Finset.mem_Ico]; omega
      · intro n₁ _ n₂ _ h; omega
      · intro n hn; simp only [Finset.mem_Ico] at hn
        exact ⟨n - 1, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro n _; simp
    have hsplit2 : (∑ n ∈ Finset.range (N + 2), u n * φ n) =
        u 0 * φ 0 + ∑ n ∈ Finset.Ico 1 (N + 2), u n * φ n := by
      rw [Finset.range_eq_Ico]
      exact Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (N + 1)) (fun n => u n * φ n)
    have hsplit1' : (∑ n ∈ Finset.Ico 1 (N + 3), u n * φ (n - 1)) =
        (∑ n ∈ Finset.Ico 1 (N + 2), u n * φ (n - 1)) + u (N + 2) * φ (N + 1) := by
      rw [Finset.sum_Ico_succ_top (by omega)]
      simp
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hsplit1, hsplit1', hsplit2, hφN, mul_zero, add_zero, sub_add_eq_sub_sub_swap,
      ← Finset.sum_sub_distrib]
    have h_eq : (∑ n ∈ Finset.Ico 1 (N + 2), (u n * φ (n - 1) - u n * φ n)) =
        - ∑ n ∈ Finset.Ico 1 (N + 2), u n * (φ n - φ (n - 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [h_eq]
    ring

/-- Discrete summation by parts in space over `j ∈ Finset.Icc (-J : ℤ) (J : ℤ)` when
`φ (-J) = 0` and `φ J = 0`. -/
private lemma sum_by_parts_space (g : ℤ → ℝ) (φ : ℤ → ℝ) (J : ℕ)
    (hφ_neg : φ (-J : ℤ) = 0) (hφ_pos : φ (J : ℤ) = 0) :
    (∑ j ∈ Finset.Icc (-J : ℤ) (J : ℤ), (g j - g (j - 1)) * φ j) =
      - ∑ j ∈ Finset.Icc (-J : ℤ) ((J : ℤ) - 1), g j * (φ (j + 1) - φ j) := by
  have h1 : (∑ j ∈ Finset.Icc (-J : ℤ) (J : ℤ), g j * φ j) =
      (∑ j ∈ Finset.Icc (-J : ℤ) ((J : ℤ) - 1), g j * φ j) + g (J : ℤ) * φ (J : ℤ) := by
    rw [show (Finset.Icc (-J : ℤ) (J : ℤ)) = insert (J : ℤ) (Finset.Icc (-J : ℤ) ((J : ℤ) - 1))
      by ext x; simp; omega, Finset.sum_insert (by simp)]
    ring
  have h2 : (∑ j ∈ Finset.Icc (-J : ℤ) (J : ℤ), g (j - 1) * φ j) =
      g (-J - 1) * φ (-J) + ∑ j ∈ Finset.Icc (-J + 1 : ℤ) (J : ℤ), g (j - 1) * φ j := by
    rw [show (Finset.Icc (-J : ℤ) (J : ℤ)) = insert (-J : ℤ) (Finset.Icc (-J + 1 : ℤ) (J : ℤ))
      by ext x; simp; omega, Finset.sum_insert (by simp)]
  have h3 : (∑ j ∈ Finset.Icc (-J + 1 : ℤ) (J : ℤ), g (j - 1) * φ j) =
      ∑ j ∈ Finset.Icc (-J : ℤ) ((J : ℤ) - 1), g j * φ (j + 1) := by
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ _ j₂ _ h
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨j + 1, by simp only [Finset.mem_Icc]; omega, by ring⟩
    · intro j _
      simp
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [h1, h2, h3, hφ_neg, hφ_pos]
  simp [Finset.sum_sub_distrib, mul_sub]

end DiscreteSummationByParts

section MeasureAndConsistency

/-- For a bounded measurable function on `ℝ × ℝ`, translation in `x` is continuous in `L¹` on
any compact box `[-R, R] × [0, T]`. -/
private lemma tendsto_l1_translate (u : ℝ × ℝ → ℝ) (M R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
    (hu_meas : AEStronglyMeasurable u volume)
    (hu_bd : ∀ᵐ p : ℝ × ℝ ∂volume, |u p| ≤ M)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k => ∫ p in (Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) T),
      |u (p.1 + δ k, p.2) - u p|) atTop (nhds 0) := by
  let K : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) T
  let K' : Set (ℝ × ℝ) := Set.Icc (-(R + 1)) (R + 1) ×ˢ Set.Icc (0 : ℝ) T
  have hK'_compact : IsCompact K' := isCompact_Icc.prod isCompact_Icc
  have hK'_meas : MeasurableSet K' := measurableSet_Icc.prod measurableSet_Icc
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hM_nonneg : 0 ≤ M := by
    by_contra hneg
    have h_empty : (volume : Measure (ℝ × ℝ)) Set.univ = 0 := by
      refine measure_mono_null (fun p _ => ?_) (ae_iff.mp hu_bd)
      simp only [Set.mem_ofPred_eq, not_le]
      linarith [abs_nonneg (u p)]
    have hpos : (0 : ENNReal) < (volume : Measure (ℝ × ℝ)) Set.univ := by
      simp [Measure.measure_univ_pos.mpr (NeZero.ne volume)]
    rw [h_empty] at hpos
    exact lt_irrefl _ hpos
  have : IsFiniteMeasure (volume.restrict K') := ⟨by simpa using hK'_compact.measure_lt_top⟩
  have hu_int_K' : IntegrableOn u K' volume :=
    ⟨hu_meas.restrict, HasFiniteIntegral.of_bounded (by
      filter_upwards [ae_restrict_of_ae hu_bd] with p hp
      simpa [Real.norm_eq_abs] using hp)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε6 : 0 < ε / 6 := by linarith
  -- Use density of bounded continuous functions in `L¹(volume.restrict K')`
  obtain ⟨g, hg_eLp, _⟩ := (memLp_one_iff_integrable.mpr hu_int_K').exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num : (1 : ENNReal) ≠ ⊤) (ENNReal.ofReal_pos.mpr hε6).ne'
  have hg_int : ∫ p in K', |u p - g p| ≤ ε / 6 := by
    have h_meas_ug : AEStronglyMeasurable (u - (g : ℝ × ℝ → ℝ)) (volume.restrict K') :=
      (hu_meas.restrict).sub (g.continuous.aestronglyMeasurable.restrict)
    have h_eq : ∫ p in K', |u p - g p| = (eLpNorm (u - (g : ℝ × ℝ → ℝ)) 1 (volume.restrict K')).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm, ← integral_norm_eq_lintegral_eNorm]
      all_goals try exact h_meas_ug
      refine setIntegral_congr_fun hK'_meas fun p _ => ?_
      simp [Real.norm_eq_abs]
    rw [h_eq]
    calc (eLpNorm (u - (g : ℝ × ℝ → ℝ)) 1 (volume.restrict K')).toReal
        ≤ (ENNReal.ofReal (ε / 6)).toReal := ENNReal.toReal_mono (by simp) hg_eLp
      _ = ε / 6 := ENNReal.toReal_ofReal hε6.le
  -- Continuity of translation for `g` on `K` via DCT
  have hg_trans : Tendsto (fun h : ℝ => ∫ p in K, |g (p.1 + h, p.2) - g p|) (nhds 0) (nhds 0) := by
    have h_ev : Tendsto (fun h : ℝ => ∫ p in K, |g (p.1 + h, p.2) - g p|) (nhds 0)
        (nhds (∫ p in K, |(g (p.1 + 0, p.2) - g p)|)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * ‖g‖) ?_ ?_ ?_ ?_
      · filter_upwards with h
        exact ((g.continuous.comp (by continuity : Continuous fun p : ℝ × ℝ => (p.1 + h, p.2))).sub
          g.continuous).abs.aestronglyMeasurable
      · filter_upwards with h
        filter_upwards with p
        have h1 : |g (p.1 + h, p.2)| ≤ ‖g‖ := g.norm_coe_le_norm (p.1 + h, p.2)
        have h2 : |g p| ≤ ‖g‖ := g.norm_coe_le_norm p
        calc ‖|g (p.1 + h, p.2) - g p|‖ = |g (p.1 + h, p.2) - g p| := by simp [Real.norm_eq_abs]
          _ ≤ |g (p.1 + h, p.2)| + |g p| := abs_sub _ _
          _ ≤ ‖g‖ + ‖g‖ := add_le_add h1 h2
          _ = 2 * ‖g‖ := by ring
      · exact integrableOn_const (by exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
      · filter_upwards with p
        have hcont : Continuous (fun h : ℝ => |g (p.1 + h, p.2) - g p|) :=
          ((g.continuous.comp (by continuity : Continuous fun h : ℝ => (p.1 + h, p.2))).sub
            continuous_const).abs
        exact hcont.continuousAt
    simpa using h_ev
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.tendsto_nhds_nhds.mp hg_trans (ε / 3) (by linarith)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hδ (min η₁ 1) (lt_min hη₁_pos one_pos)
  refine ⟨N₁, fun k hk => ?_⟩
  have hδk_lt := hN₁ k hk
  rw [Real.dist_eq, sub_zero] at hδk_lt
  have hδk_1 : |δ k| < 1 := lt_of_lt_of_le hδk_lt (min_le_right _ _)
  have hδk_η : |δ k| < η₁ := lt_of_lt_of_le hδk_lt (min_le_left _ _)
  have hg_k : ∫ p in K, |g (p.1 + δ k, p.2) - g p| < ε / 3 := by
    have h_dist := hη₁ (by simpa [Real.dist_eq, sub_zero] using hδk_η)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg hK_meas fun _ _ => abs_nonneg _)] at h_dist
  -- Bound `∫_K |u (p.1 + δ k, p.2) - g (p.1 + δ k, p.2)|` by `∫_{K'} |u - g|`
  have h_shift_sub : (fun p : ℝ × ℝ => (p.1 + δ k, p.2)) '' K ⊆ K' := by
    rintro q ⟨p, hp, rfl⟩
    simp only [K, K', Set.mem_prod, Set.mem_Icc] at hp ⊢
    exact ⟨⟨by linarith [abs_le.mp hδk_1.le], by linarith [abs_le.mp hδk_1.le]⟩, hp.2⟩
  have h_pres_shift : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + δ k, p.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_right (volume : Measure ℝ) (δ k)).prod (MeasurePreserving.id volume)
  let e_shift : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.addRight (δ k)).prodCongr (MeasurableEquiv.refl ℝ)
  have he_shift_apply : ∀ p : ℝ × ℝ, e_shift p = (p.1 + δ k, p.2) := fun _ => rfl
  have h_ug_int : IntegrableOn (fun p => |u p - g p|) K' volume := by
    have h_norm : IntegrableOn (fun p => ‖(u - (g : ℝ × ℝ → ℝ)) p‖) K' volume :=
      (hu_int_K'.sub (g.continuous.continuousOn.integrableOn_compact hK'_compact)).norm
    simpa [Real.norm_eq_abs] using h_norm
  have h_shift_int : ∫ p in K, |u (p.1 + δ k, p.2) - g (p.1 + δ k, p.2)| ≤ ∫ p in K', |u p - g p| := by
    have h_pres_e : MeasurePreserving e_shift volume volume := h_pres_shift
    have h_eq : ∫ p in K, |u (p.1 + δ k, p.2) - g (p.1 + δ k, p.2)| =
        ∫ q in (e_shift '' K), |u q - g q| := by
      have h_im : (fun p : ℝ × ℝ => (p.1 + δ k, p.2)) '' K = e_shift '' K := rfl
      change ∫ p in K, |u (e_shift p) - g (e_shift p)| = ∫ q in (e_shift '' K), |u q - g q|
      rw [← h_pres_e.setIntegral_image_emb e_shift.measurableEmbedding (fun q => |u q - g q|) K]
    rw [h_eq]
    exact setIntegral_mono_set h_ug_int (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall h_shift_sub)
  have h_K_sub_K' : K ⊆ K' := by
    intro p hp
    simp only [K, K', Set.mem_prod, Set.mem_Icc] at hp ⊢
    exact ⟨⟨by linarith, by linarith⟩, hp.2⟩
  have h_ug_K : ∫ p in K, |g p - u p| ≤ ∫ p in K', |u p - g p| := by
    have h_eq : ∫ p in K, |g p - u p| = ∫ p in K, |u p - g p| := by
      refine setIntegral_congr_fun hK_meas fun p _ => abs_sub_comm _ _
    rw [h_eq]
    exact setIntegral_mono_set h_ug_int (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall h_K_sub_K')
  have h_tri : ∫ p in K, |u (p.1 + δ k, p.2) - u p| ≤
      (∫ p in K, |u (p.1 + δ k, p.2) - g (p.1 + δ k, p.2)|) +
      (∫ p in K, |g (p.1 + δ k, p.2) - g p|) +
      (∫ p in K, |g p - u p|) := by
    have h_le : ∀ p : ℝ × ℝ, |u (p.1 + δ k, p.2) - u p| ≤
        |u (p.1 + δ k, p.2) - g (p.1 + δ k, p.2)| + |g (p.1 + δ k, p.2) - g p| + |g p - u p| := by
      intro p
      calc |u (p.1 + δ k, p.2) - u p|
          = |(u (p.1 + δ k, p.2) - g (p.1 + δ k, p.2)) + ((g (p.1 + δ k, p.2) - g p) + (g p - u p))| := by
            ring_nf
        _ ≤ |u (p.1 + δ k, p.2) - g (p.1 + δ k, p.2)| + |(g (p.1 + δ k, p.2) - g p) + (g p - u p)| :=
            abs_add_le _ _
        _ ≤ |u (p.1 + δ k, p.2) - g (p.1 + δ k, p.2)| + (|g (p.1 + δ k, p.2) - g p| + |g p - u p|) := by
            linarith [abs_add_le (g (p.1 + δ k, p.2) - g p) (g p - u p)]
        _ = _ := by ring
    have hi1 : IntegrableOn (fun p => |u (p.1 + δ k, p.2) - g (p.1 + δ k, p.2)|) K volume := by
      have h_pres_e : MeasurePreserving e_shift volume volume := h_pres_shift
      have h_int_K : IntegrableOn (fun q => |u q - g q|) (e_shift '' K) volume :=
        h_ug_int.mono_set h_shift_sub
      have h_comp := (h_pres_e.integrableOn_comp_preimage e_shift.measurableEmbedding).mpr h_int_K
      rwa [Set.preimage_image_eq _ e_shift.injective] at h_comp
    have hi2 : IntegrableOn (fun p => |g (p.1 + δ k, p.2) - g p|) K volume :=
      (((g.continuous.comp (by continuity : Continuous fun p : ℝ × ℝ => (p.1 + δ k, p.2))).sub g.continuous).abs).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hi3 : IntegrableOn (fun p => |g p - u p|) K volume := by
      have h_eq : (fun p : ℝ × ℝ => |g p - u p|) = fun p => |u p - g p| := funext fun p => abs_sub_comm _ _
      rw [h_eq]
      exact h_ug_int.mono_set h_K_sub_K'
    have hi0 : IntegrableOn (fun p => |u (p.1 + δ k, p.2) - u p|) K volume := by
      have hu_shift_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => u (p.1 + δ k, p.2)) volume :=
        hu_meas.comp_quasiMeasurePreserving h_pres_shift.quasiMeasurePreserving
      refine IntegrableOn.of_bound (isCompact_Icc.prod isCompact_Icc).measure_lt_top
        ((continuous_abs.comp_aestronglyMeasurable (hu_shift_meas.sub hu_meas)).restrict) (2 * M) ?_
      have hu_shift_bd : ∀ᵐ p : ℝ × ℝ ∂volume, |u (p.1 + δ k, p.2)| ≤ M :=
        h_pres_shift.quasiMeasurePreserving.ae hu_bd
      filter_upwards [ae_restrict_of_ae hu_bd, ae_restrict_of_ae hu_shift_bd] with p hp1 hp2
      simp only [Real.norm_eq_abs, abs_abs]
      calc |u (p.1 + δ k, p.2) - u p| ≤ |u (p.1 + δ k, p.2)| + |u p| := abs_sub _ _
        _ ≤ M + M := add_le_add hp2 hp1
        _ = 2 * M := by ring
    have hi12 : IntegrableOn (fun p => |u (p.1 + δ k, p.2) - g (p.1 + δ k, p.2)| + |g (p.1 + δ k, p.2) - g p|) K volume :=
      hi1.add hi2
    calc ∫ p in K, |u (p.1 + δ k, p.2) - u p|
        ≤ ∫ p in K, (|u (p.1 + δ k, p.2) - g (p.1 + δ k, p.2)| + |g (p.1 + δ k, p.2) - g p| + |g p - u p|) :=
          setIntegral_mono_on hi0 (hi12.add hi3) hK_meas fun p _ => h_le p
      _ = (∫ p in K, |u (p.1 + δ k, p.2) - g (p.1 + δ k, p.2)|) +
          (∫ p in K, |g (p.1 + δ k, p.2) - g p|) +
          (∫ p in K, |g p - u p|) := by
          rw [integral_add hi12 hi3, integral_add hi1 hi2]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith

/-- If `a_k → u` and `b_k → u` in `L¹(K)` and all `a_k, b_k, u` are bounded by `M` on `K`,
and `F` is continuous with `F(u, u) = f(u)`, then `F(a_k, b_k) → f(u)` in `L¹(K)`. -/
private lemma tendsto_l1_flux_comp (F : ℝ × ℝ → ℝ) (f : ℝ → ℝ)
    (hF_cont : Continuous F) (hF_cons : ∀ u, F (u, u) = f u)
    (K : Set (ℝ × ℝ)) (hK_compact : IsCompact K) (hK_meas : MeasurableSet K)
    (M : ℝ) (hM : 0 ≤ M)
    (a b : ℕ → ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (ha_meas : ∀ k, AEStronglyMeasurable (a k) (volume.restrict K))
    (hb_meas : ∀ k, AEStronglyMeasurable (b k) (volume.restrict K))
    (hu_meas : AEStronglyMeasurable u (volume.restrict K))
    (ha_bd : ∀ k, ∀ p ∈ K, |a k p| ≤ M)
    (hb_bd : ∀ k, ∀ p ∈ K, |b k p| ≤ M)
    (hu_bd : ∀ᵐ p ∂(volume.restrict K), |u p| ≤ M)
    (ha_l1 : Tendsto (fun k => ∫ p in K, |a k p - u p|) atTop (nhds 0))
    (hb_l1 : Tendsto (fun k => ∫ p in K, |b k p - u p|) atTop (nhds 0)) :
    Tendsto (fun k => ∫ p in K, |F (a k p, b k p) - f (u p)|) atTop (nhds 0) := by
  let S : Set (ℝ × ℝ) := Set.Icc (-M) M ×ˢ Set.Icc (-M) M
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hF_uc : UniformContinuousOn F S := hS_compact.uniformContinuousOn_of_continuous hF_cont.continuousOn
  -- Bound `|F|` on `S`
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ S, |F q| ≤ C := by
    have hne : S.Nonempty := ⟨(0, 0), by simp [S, hM]⟩
    obtain ⟨q₀, _, hq₀⟩ := hS_compact.exists_isMaxOn hne (hF_cont.abs.continuousOn)
    refine ⟨max (|F q₀|) 0, le_max_right _ _, fun q hq => le_trans (hq₀ hq) (le_max_left _ _)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / (2 * ((volume K).toReal + 1)) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hF_uc (ε / (2 * ((volume K).toReal + 1))) hε2
  -- Choose `N` so that `∫_K |a_k - u|` and `∫_K |b_k - u|` are small
  let η := δ * ε / (8 * (2 * C + 1))
  have hC0 : 0 ≤ C := hC.1
  have hη_pos : 0 < η := by positivity
  obtain ⟨Na, hNa⟩ := Metric.tendsto_atTop.mp ha_l1 η hη_pos
  obtain ⟨Nb, hNb⟩ := Metric.tendsto_atTop.mp hb_l1 η hη_pos
  refine ⟨max Na Nb, fun k hk => ?_⟩
  have hka := hNa k (le_trans (le_max_left _ _) hk)
  have hkb := hNb k (le_trans (le_max_right _ _) hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hka hkb
  -- Split `K` into `G_k = {p ∈ K | |a_k p - u p| < δ / 2 ∧ |b_k p - u p| < δ / 2 ∧ |u p| ≤ M}` and its complement
  let good : Set (ℝ × ℝ) := {p | |a k p - u p| < δ / 2 ∧ |b k p - u p| < δ / 2 ∧ |u p| ≤ M}
  have h_ae_good : ∀ᵐ p ∂(volume.restrict K),
      |F (a k p, b k p) - f (u p)| ≤
        (ε / (2 * ((volume K).toReal + 1))) +
        (2 * C / (δ / 2)) * (|a k p - u p| + |b k p - u p|) := by
    have h_in_K : ∀ᵐ p ∂(volume.restrict K), p ∈ K := ae_restrict_mem hK_meas
    filter_upwards [hu_bd, h_in_K] with p hup hpK
    have hap : (a k p, b k p) ∈ S := ⟨abs_le.mp (ha_bd k p hpK), abs_le.mp (hb_bd k p hpK)⟩
    have hupS : (u p, u p) ∈ S := ⟨abs_le.mp hup, abs_le.mp hup⟩
    have h_bd_F : |F (a k p, b k p) - f (u p)| ≤ 2 * C := by
      rw [← hF_cons (u p)]
      calc |F (a k p, b k p) - F (u p, u p)| ≤ |F (a k p, b k p)| + |F (u p, u p)| := abs_sub _ _
        _ ≤ C + C := add_le_add (hC.2 _ hap) (hC.2 _ hupS)
        _ = 2 * C := by ring
    by_cases h_close : |a k p - u p| < δ / 2 ∧ |b k p - u p| < δ / 2
    · have hdist : dist (a k p, b k p) (u p, u p) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (by simpa [Real.dist_eq] using h_close.1) (by linarith),
               lt_of_lt_of_le (by simpa [Real.dist_eq] using h_close.2) (by linarith)⟩
      have hF_close := hδ (a k p, b k p) hap (u p, u p) hupS hdist
      rw [Real.dist_eq, hF_cons (u p)] at hF_close
      have h_nonneg : 0 ≤ (2 * C / (δ / 2)) * (|a k p - u p| + |b k p - u p|) := by
        have hC0 : 0 ≤ C := hC.1
        positivity
      linarith
    · have h_far : δ / 2 ≤ |a k p - u p| + |b k p - u p| := by
        by_contra hlt
        push Not at hlt
        exact h_close ⟨by linarith [abs_nonneg (b k p - u p)], by linarith [abs_nonneg (a k p - u p)]⟩
      have h1 : 1 ≤ (|a k p - u p| + |b k p - u p|) / (δ / 2) := (one_le_div (by linarith)).mpr h_far
      have hC0 : 0 ≤ C := hC.1
      have h_nonneg : 0 ≤ ε / (2 * ((volume K).toReal + 1)) := by positivity
      calc |F (a k p, b k p) - f (u p)| ≤ 2 * C := h_bd_F
        _ ≤ (2 * C) * ((|a k p - u p| + |b k p - u p|) / (δ / 2)) :=
            le_mul_of_one_le_right (by linarith) h1
        _ = (2 * C / (δ / 2)) * (|a k p - u p| + |b k p - u p|) := by ring
        _ ≤ _ := le_add_of_nonneg_left h_nonneg
  have hint_lhs : IntegrableOn (fun p => |F (a k p, b k p) - f (u p)|) K volume := by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_compact.measure_lt_top⟩
    have h_meas : AEStronglyMeasurable (fun p => |F (a k p, b k p) - f (u p)|) (volume.restrict K) := by
      have hF_ab : AEStronglyMeasurable (fun p => F (a k p, b k p)) (volume.restrict K) :=
        hF_cont.comp_aestronglyMeasurable ((ha_meas k).prodMk (hb_meas k))
      have hf_cont : Continuous f := by
        have : f = fun u => F (u, u) := funext fun u => (hF_cons u).symm
        rw [this]
        exact hF_cont.comp (continuous_id.prodMk continuous_id)
      exact continuous_abs.comp_aestronglyMeasurable (hF_ab.sub (hf_cont.comp_aestronglyMeasurable hu_meas))
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_compact.measure_lt_top⟩
    refine ⟨h_meas, HasFiniteIntegral.of_bounded (by
      filter_upwards [hu_bd, ae_restrict_mem hK_meas] with p hup hpK
      have hap : (a k p, b k p) ∈ S := ⟨abs_le.mp (ha_bd k p hpK), abs_le.mp (hb_bd k p hpK)⟩
      have hupS : (u p, u p) ∈ S := ⟨abs_le.mp hup, abs_le.mp hup⟩
      rw [Real.norm_eq_abs, abs_abs, ← hF_cons (u p)]
      calc |F (a k p, b k p) - F (u p, u p)| ≤ |F (a k p, b k p)| + |F (u p, u p)| := abs_sub _ _
        _ ≤ C + C := add_le_add (hC.2 _ hap) (hC.2 _ hupS)
        _ = 2 * C := by ring)⟩
  have hint_a : IntegrableOn (fun p => |a k p - u p|) K volume := by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_compact.measure_lt_top⟩
    refine ⟨continuous_abs.comp_aestronglyMeasurable ((ha_meas k).sub hu_meas),
      HasFiniteIntegral.of_bounded (by
        filter_upwards [hu_bd, ae_restrict_mem hK_meas] with p hup hpK
        simp only [Real.norm_eq_abs, abs_abs]
        calc |a k p - u p| ≤ |a k p| + |u p| := abs_sub _ _
          _ ≤ M + M := add_le_add (ha_bd k p hpK) hup
          _ = 2 * M := by ring)⟩
  have hint_b : IntegrableOn (fun p => |b k p - u p|) K volume := by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_compact.measure_lt_top⟩
    refine ⟨continuous_abs.comp_aestronglyMeasurable ((hb_meas k).sub hu_meas),
      HasFiniteIntegral.of_bounded (by
        filter_upwards [hu_bd, ae_restrict_mem hK_meas] with p hup hpK
        simp only [Real.norm_eq_abs, abs_abs]
        calc |b k p - u p| ≤ |b k p| + |u p| := abs_sub _ _
          _ ≤ M + M := add_le_add (hb_bd k p hpK) hup
          _ = 2 * M := by ring)⟩
  have hint_rhs : IntegrableOn (fun p => (ε / (2 * ((volume K).toReal + 1))) +
      (2 * C / (δ / 2)) * (|a k p - u p| + |b k p - u p|)) K volume :=
    (integrableOn_const hK_compact.measure_lt_top.ne).add ((hint_a.add hint_b).const_mul _)
  have h_mono := integral_mono_ae hint_lhs hint_rhs h_ae_good
  have h_rhs_val : ∫ p in K, ((ε / (2 * ((volume K).toReal + 1))) +
      (2 * C / (δ / 2)) * (|a k p - u p| + |b k p - u p|)) =
      (ε / (2 * ((volume K).toReal + 1))) * (volume K).toReal +
      (2 * C / (δ / 2)) * ((∫ p in K, |a k p - u p|) + (∫ p in K, |b k p - u p|)) := by
    have hint_ab : IntegrableOn (fun p => (2 * C / (δ / 2)) * (|a k p - u p| + |b k p - u p|)) K volume :=
      (hint_a.add hint_b).const_mul _
    rw [integral_add (integrableOn_const hK_compact.measure_lt_top.ne) hint_ab]
    simp only [setIntegral_const, smul_eq_mul, integral_const_mul, integral_add hint_a hint_b,
      Measure.real_def]
    ring
  have h_term1 : (ε / (2 * ((volume K).toReal + 1))) * (volume K).toReal ≤ ε / 2 := by
    have h0 : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
    have h1 : (volume K).toReal / ((volume K).toReal + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc (ε / (2 * ((volume K).toReal + 1))) * (volume K).toReal
        = (ε / 2) * ((volume K).toReal / ((volume K).toReal + 1)) := by field_simp
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ε / 2 := mul_one _
  have h_term2 : (2 * C / (δ / 2)) * ((∫ p in K, |a k p - u p|) + (∫ p in K, |b k p - u p|)) < ε / 2 := by
    have h_sum : (∫ p in K, |a k p - u p|) + (∫ p in K, |b k p - u p|) < 2 * η := by
      linarith [hka, hkb]
    have h_nonneg : 0 ≤ 2 * C / (δ / 2) := by positivity
    calc (2 * C / (δ / 2)) * ((∫ p in K, |a k p - u p|) + (∫ p in K, |b k p - u p|))
        ≤ (2 * C / (δ / 2)) * (2 * η) := mul_le_mul_of_nonneg_left h_sum.le h_nonneg
      _ = (8 * C / δ) * (δ * ε / (8 * (2 * C + 1))) := by
          dsimp only [η]; ring
      _ = (2 * C / (2 * C + 1)) * (ε / 2) := by
          field_simp [hδ_pos.ne']
      _ < 1 * (ε / 2) := by
          refine mul_lt_mul_of_pos_right ?_ (by linarith)
          rw [div_lt_one (by linarith)]
          linarith
      _ = ε / 2 := one_mul _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith

end MeasureAndConsistency

section CellIntegrals

/-- On a 1D interval `[a, b)`, `∫ x in Set.Ico a b, c * g x` is close to `c * g(a) * (b - a)`
when `|g(x) - g(a)| ≤ ε` on `[a, b)`. -/
private lemma integral_Ico_const_mul_diff {a b c ε : ℝ} (hab : a ≤ b) (_hε : 0 ≤ ε)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_diff : ∀ x ∈ Set.Ico a b, |g x - g a| ≤ ε) :
    |(∫ x in Set.Ico a b, c * g x) - c * g a * (b - a)| ≤ |c| * ε * (b - a) := by
  have hg_int : IntegrableOn (fun x => c * g x) (Set.Ico a b) volume :=
    (continuous_const.mul hg_cont).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hc_int : IntegrableOn (fun _ => c * g a) (Set.Ico a b) volume :=
    integrableOn_const (by simp)
  have h_const : ∫ _ in Set.Ico a b, c * g a = c * g a * (b - a) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hab, mul_comm]
  rw [← h_const, ← integral_sub hg_int hc_int, ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  have h_mono : ∫ x in Set.Ico a b, ‖c * g x - c * g a‖ ≤ ∫ _ in Set.Ico a b, |c| * ε := by
    refine setIntegral_mono_on (hg_int.sub hc_int).norm (integrableOn_const (by simp))
      measurableSet_Ico fun x hx => ?_
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg_diff x hx) (abs_nonneg c)
  refine le_trans h_mono ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hab, mul_comm]

/-- Sum of `∫ x in Set.Ico (j * dx) ((j + 1) * dx), g x` over `j ∈ Finset.Icc (-J : ℤ) (J : ℤ)`
equals `∫ x in Set.Ico ((-J : ℤ) * dx) (((J : ℤ) + 1) * dx), g x`. -/
private lemma sum_Ico_grid_1d {dx : ℝ} (hdx : 0 < dx) (J : ℕ) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Ico ((-J : ℤ) * dx) (((J : ℤ) + 1) * dx)) volume) :
    (∑ j ∈ Finset.Icc (-J : ℤ) (J : ℤ), ∫ x in Set.Ico ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx), g x) =
      ∫ x in Set.Ico ((-J : ℤ) * dx) (((J : ℤ) + 1) * dx), g x := by
  have h_disj : Set.PairwiseDisjoint (↑(Finset.Icc (-J : ℤ) (J : ℤ)) : Set ℤ)
      (fun j => Set.Ico ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx)) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    simp only [Set.mem_Ico] at hx1 hx2
    rcases lt_or_gt_of_ne hne with h | h
    · have hj : (j₁ + 1 : ℤ) ≤ j₂ := by omega
      have h1 : ((j₁ + 1 : ℤ) : ℝ) * dx ≤ (j₂ : ℝ) * dx :=
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj) hdx.le
      linarith
    · have hj : (j₂ + 1 : ℤ) ≤ j₁ := by omega
      have h1 : ((j₂ + 1 : ℤ) : ℝ) * dx ≤ (j₁ : ℝ) * dx :=
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj) hdx.le
      linarith
  have h_union : (⋃ j ∈ Finset.Icc (-J : ℤ) (J : ℤ), Set.Ico ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx)) =
      Set.Ico ((-J : ℤ) * dx) (((J : ℤ) + 1) * dx) := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_Ico, exists_prop]
    constructor
    · rintro ⟨j, hj, hx1, hx2⟩
      have h1 : (-J : ℤ) ≤ j := hj.1
      have h2 : (j + 1 : ℤ) ≤ (J : ℤ) + 1 := by omega
      have h1' : ((-J : ℤ) : ℝ) * dx ≤ (j : ℝ) * dx :=
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr h1) hdx.le
      have h2' : ((j + 1 : ℤ) : ℝ) * dx ≤ (((J : ℤ) + 1 : ℤ) : ℝ) * dx :=
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr h2) hdx.le
      exact ⟨le_trans h1' hx1, lt_of_lt_of_le hx2 (by simpa using h2')⟩
    · rintro ⟨hx1, hx2⟩
      refine ⟨⌊x / dx⌋, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [Int.le_floor]
        exact (le_div_iff₀ hdx).mpr (by simpa using hx1)
      · have hlt : x / dx < ((J : ℤ) + 1 : ℤ) := by
          push_cast; exact (div_lt_iff₀ hdx).mpr (by simpa using hx2)
        have hfl : ⌊x / dx⌋ < (J : ℤ) + 1 := Int.floor_lt.mpr hlt
        omega
      · exact (le_div_iff₀ hdx).mp (Int.floor_le _)
      · have := Int.lt_floor_add_one (x / dx)
        push_cast
        exact (div_lt_iff₀ hdx).mp this
  rw [← integral_biUnion_finset (Finset.Icc (-J : ℤ) (J : ℤ))
    (fun _ _ => measurableSet_Ico) h_disj, h_union]
  intro j hj
  refine hg_int.mono_set ?_
  intro x hx
  simp only [Finset.mem_Icc] at hj
  simp only [Set.mem_Ico] at hx ⊢
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj.1) hdx.le) hx.1,
         lt_of_lt_of_le hx.2 (by
           have h := mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by omega : (j + 1 : ℤ) ≤ (J : ℤ) + 1)) hdx.le
           simpa using h)⟩

/-- Sum of `∫ t in Set.Ico (n * dt) ((n + 1) * dt), g t` over `n ∈ Finset.range (N + 1)`
equals `∫ t in Set.Ico 0 (((N + 1 : ℕ) : ℝ) * dt), g t`. -/
private lemma sum_Ico_grid_time {dt : ℝ} (hdt : 0 < dt) (N : ℕ) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Ico 0 (((N + 1 : ℕ) : ℝ) * dt)) volume) :
    (∑ n ∈ Finset.range (N + 1), ∫ t in Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt), g t) =
      ∫ t in Set.Ico 0 (((N + 1 : ℕ) : ℝ) * dt), g t := by
  have h_disj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ)
      (fun n => Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)) := by
    intro n₁ _ n₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro t ⟨ht1, ht2⟩
    simp only [Set.mem_Ico] at ht1 ht2
    rcases lt_or_gt_of_ne hne with h | h
    · have hn : (n₁ + 1 : ℕ) ≤ n₂ := h
      have h1 : ((n₁ + 1 : ℕ) : ℝ) * dt ≤ (n₂ : ℝ) * dt :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le
      linarith
    · have hn : (n₂ + 1 : ℕ) ≤ n₁ := h
      have h1 : ((n₂ + 1 : ℕ) : ℝ) * dt ≤ (n₁ : ℝ) * dt :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le
      linarith
  have h_union : (⋃ n ∈ Finset.range (N + 1), Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)) =
      Set.Ico 0 (((N + 1 : ℕ) : ℝ) * dt) := by
    ext t
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Ico, exists_prop]
    constructor
    · rintro ⟨n, hn, ht1, ht2⟩
      exact ⟨le_trans (mul_nonneg (Nat.cast_nonneg n) hdt.le) ht1,
             lt_of_lt_of_le ht2 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le)⟩
    · rintro ⟨ht1, ht2⟩
      have hnn : 0 ≤ ⌊t / dt⌋ := Int.floor_nonneg.mpr (div_nonneg ht1 hdt.le)
      refine ⟨⌊t / dt⌋.toNat, ?_, ?_, ?_⟩
      · have h1 : (⌊t / dt⌋.toNat : ℤ) = ⌊t / dt⌋ := Int.toNat_of_nonneg hnn
        have hlt : t / dt < ((N + 1 : ℕ) : ℤ) := by
          push_cast at ht2 ⊢; exact (div_lt_iff₀ hdt).mpr ht2
        have hfl : ⌊t / dt⌋ < ((N + 1 : ℕ) : ℤ) := Int.floor_lt.mpr hlt
        omega
      · have h1 : (⌊t / dt⌋.toNat : ℝ) = (⌊t / dt⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnn
        rw [h1]
        exact (le_div_iff₀ hdt).mp (Int.floor_le _)
      · have h1 : ((⌊t / dt⌋.toNat + 1 : ℕ) : ℝ) = (⌊t / dt⌋ + 1 : ℝ) := by
          have : (⌊t / dt⌋.toNat : ℤ) = ⌊t / dt⌋ := Int.toNat_of_nonneg hnn
          push_cast [Nat.cast_add, Nat.cast_one]
          exact_mod_cast congrArg (fun z : ℤ => z + 1) this
        rw [h1]
        exact (div_lt_iff₀ hdt).mp (Int.lt_floor_add_one _)
  rw [← integral_biUnion_finset (Finset.range (N + 1))
    (fun _ _ => measurableSet_Ico) h_disj, h_union]
  intro n hn
  refine hg_int.mono_set ?_
  intro t ht
  simp only [Finset.mem_range] at hn
  simp only [Set.mem_Ico] at ht ⊢
  exact ⟨le_trans (mul_nonneg (Nat.cast_nonneg n) hdt.le) ht.1,
         lt_of_lt_of_le ht.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le)⟩

/-- On a 2D cell `[j * dx, (j + 1) * dx) × [n * dt, (n + 1) * dt)`, `⌊x / dx⌋ = j` and
`⌊max t 0 / dt⌋.toNat = n`. -/
private lemma cell_indices_eq {dx dt x t : ℝ} (hdx : 0 < dx) (hdt : 0 < dt) {j : ℤ} {n : ℕ}
    (hx : x ∈ Set.Ico ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx))
    (ht : t ∈ Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)) :
    ⌊x / dx⌋ = j ∧ ⌊max t 0 / dt⌋.toNat = n := by
  simp only [Set.mem_Ico] at hx ht
  have hx_div1 : (j : ℝ) ≤ x / dx := (le_div_iff₀ hdx).mpr hx.1
  have hx_div2 : x / dx < (j : ℝ) + 1 := (div_lt_iff₀ hdx).mpr (by push_cast at hx; exact hx.2)
  have ht0 : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg n) hdt.le) ht.1
  have ht_div1 : (n : ℝ) ≤ t / dt := (le_div_iff₀ hdt).mpr ht.1
  have ht_div2 : t / dt < (n : ℝ) + 1 := (div_lt_iff₀ hdt).mpr (by push_cast at ht; exact ht.2)
  refine ⟨Int.floor_eq_iff.mpr ⟨hx_div1, hx_div2⟩, ?_⟩
  rw [max_eq_left ht0]
  have hfl : ⌊t / dt⌋ = (n : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast ht_div1, by exact_mod_cast ht_div2⟩
  rw [hfl]
  exact Int.toNat_natCast n

end CellIntegrals

section MainTheorem

private lemma ae_snd_ne_zero : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ 0 := by
  rw [ae_iff]
  have h_eq : {p : ℝ × ℝ | ¬p.2 ≠ 0} = (Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by
    ext p
    simp
  rw [h_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) := by
  refine measurable_to_countable' fun n => ?_
  have h_eq : (Int.floor : ℝ → ℤ) ⁻¹' {n} = Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    ext x
    simp
  rw [h_eq]
  exact measurableSet_Ico

private lemma uApprox_measurable (dx dt : ℝ) (V : ℤ → ℕ → ℝ) :
    Measurable (uApprox dx dt V) := by
  have hV : Measurable (fun q : ℤ × ℕ => V q.1 q.2) := measurable_of_countable _
  have h1 : Measurable (fun p : ℝ × ℝ => ⌊p.1 / dx⌋) :=
    measurable_int_floor.comp (measurable_fst.div_const dx)
  have h2 : Measurable (fun p : ℝ × ℝ => ⌊max p.2 0 / dt⌋.toNat) :=
    (measurable_of_countable Int.toNat).comp
      (measurable_int_floor.comp ((measurable_snd.max measurable_const).div_const dt))
  exact hV.comp (h1.prodMk h2)

private lemma u0Approx_measurable (dx : ℝ) (V : ℤ → ℕ → ℝ) :
    Measurable (u0Approx dx V) := by
  have hV : Measurable (fun j : ℤ => V j 0) := measurable_of_countable _
  exact hV.comp (measurable_int_floor.comp (measurable_id.div_const dx))

private lemma tendsto_l1_uApprox
    (f : ℝ → ℝ) (S : ConservativeScheme f) (uPos : ℝ × ℝ → ℝ)
    (huPos_meas : AEStronglyMeasurable uPos volume)
    (M : ℝ) (hM_bound : ∀ k j n, |S.U k j n| ≤ M)
    (huPos_bd : ∀ᵐ p : ℝ × ℝ ∂volume, |uPos p| ≤ M)
    (huPos_ae : ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.2 →
      Tendsto (fun k => uApprox (S.Δx k) (S.Δt k) (S.U k) p) atTop (nhds (uPos p)))
    (a b : ℝ) (_hab : a ≤ b) (T : ℝ) (_hT : 0 ≤ T) :
    Tendsto (fun k => ∫ p in (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T),
      |uApprox (S.Δx k) (S.Δt k) (S.U k) p - uPos p|) atTop (nhds 0) := by
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_compact.measure_lt_top⟩
  have h_ae : ∀ᵐ p ∂(volume.restrict K),
      Tendsto (fun k => |uApprox (S.Δx k) (S.Δt k) (S.U k) p - uPos p|) atTop (nhds 0) := by
    have h_ae_pos : ∀ᵐ p ∂(volume.restrict K), 0 < p.2 := by
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc),
        ae_restrict_of_ae ae_snd_ne_zero] with p hp hne
      exact lt_of_le_of_ne hp.2.1 hne.symm
    filter_upwards [ae_restrict_of_ae huPos_ae, h_ae_pos] with p hp hpos
    simpa [abs_sub_comm] using (hp hpos).sub_const (uPos p) |>.abs
  have h_int : Tendsto (fun k => ∫ p in K, |uApprox (S.Δx k) (S.Δt k) (S.U k) p - uPos p|)
      atTop (nhds (∫ _ in K, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * M) ?_ (integrable_const _) ?_ h_ae
    · intro k
      exact (continuous_abs.comp_aestronglyMeasurable
        ((uApprox_measurable (S.Δx k) (S.Δt k) (S.U k)).aestronglyMeasurable.sub huPos_meas)).restrict
    · intro k
      filter_upwards [ae_restrict_of_ae huPos_bd] with p hp
      simp only [Real.norm_eq_abs, abs_abs]
      calc |uApprox (S.Δx k) (S.Δt k) (S.U k) p - uPos p|
          ≤ |uApprox (S.Δx k) (S.Δt k) (S.U k) p| + |uPos p| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM_bound k _ _) hp
        _ = 2 * M := by ring
  rw [integral_zero] at h_int
  exact h_int

private lemma tendsto_I0
    (f : ℝ → ℝ) (S : ConservativeScheme f) (φ : TestFunction)
    (u₀ : ℝ → ℝ) (_hu₀_meas : AEStronglyMeasurable u₀ volume)
    (M : ℝ) (hM_bound : ∀ k j n, |S.U k j n| ≤ M)
    (hu₀_ae : ∀ᵐ x : ℝ ∂volume, Tendsto (fun k => u0Approx (S.Δx k) (S.U k) x) atTop (nhds (u₀ x)))
    (J : ℕ → ℕ)
    (hJ_lo : ∀ k, (-(J k : ℤ) : ℝ) * S.Δx k ≤ -φ.R_bound)
    (hJ_hi : ∀ k, φ.R_bound < ((J k : ℤ) + 1 : ℝ) * S.Δx k)
    (hJ_len : ∃ B : ℝ, ∀ k, (2 * (J k : ℝ) + 1) * S.Δx k ≤ B) :
    Tendsto (fun k => ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
      S.U k j 0 * φ.val ((j : ℝ) * S.Δx k, 0) * S.Δx k)
      atTop (nhds (∫ x : ℝ, u₀ x * φ.val (x, 0))) := by
  let R := φ.R_bound
  have hR : 0 < R := φ.hR
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM_bound 0 0 0)
  let g : ℝ → ℝ := fun x => φ.val (x, 0)
  have hg_cont : Continuous g := φ.continuous_val.comp (continuous_id.prodMk continuous_const)
  have hg_supp : ∀ x, R ≤ |x| → g x = 0 := fun x hx => (φ.support_subset x 0 (Or.inl hx)).1
  have h_eq_Icc : (∫ x : ℝ, u₀ x * g x) = ∫ x in Set.Icc (-R) R, u₀ x * g x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have hRx : R ≤ |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · exact le_trans (by linarith) (neg_le_abs x)
      · exact le_trans (by linarith) (le_abs_self x)
    simp only [hg_supp x hRx, mul_zero]
  -- L¹ convergence of `u0Approx` to `u₀` on `[-R, R]`
  have h_l1_0 : Tendsto (fun k => ∫ x in Set.Icc (-R) R, u0Approx (S.Δx k) (S.U k) x * g x)
      atTop (nhds (∫ x in Set.Icc (-R) R, u₀ x * g x)) := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-R) R)) :=
      ⟨by simp⟩
    obtain ⟨C, hC_nonneg, hC_bd⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (-R) R, |g x| ≤ C := by
      obtain ⟨x₀, _, hx₀⟩ := (isCompact_Icc : IsCompact (Set.Icc (-R) R)).exists_isMaxOn
        ⟨0, ⟨by linarith, hR.le⟩⟩ hg_cont.abs.continuousOn
      exact ⟨max |g x₀| 0, le_max_right _ _, fun x hx => le_trans (hx₀ hx) (le_max_left _ _)⟩
    refine tendsto_integral_of_dominated_convergence (fun _ => M * C) ?_ (integrable_const _) ?_ ?_
    · intro k
      exact ((u0Approx_measurable (S.Δx k) (S.U k)).aestronglyMeasurable.mul
        hg_cont.aestronglyMeasurable).restrict
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM_bound k _ 0) (hC_bd x hx) (abs_nonneg _) hM_nonneg
    · filter_upwards [ae_restrict_of_ae hu₀_ae] with x hx
      exact hx.mul_const (g x)
  rw [h_eq_Icc]
  -- Show difference between discrete sum and `∫ x in Set.Icc (-R) R, u0Approx * g` goes to 0
  obtain ⟨B, hB⟩ := hJ_len
  have h_diff_zero : Tendsto (fun k =>
      (∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ), S.U k j 0 * g ((j : ℝ) * S.Δx k) * S.Δx k) -
        ∫ x in Set.Icc (-R) R, u0Approx (S.Δx k) (S.U k) x * g x) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hB_pos : 0 < B + 1 := by
      have h0 : 0 ≤ (2 * (J 0 : ℝ) + 1) * S.Δx 0 := mul_nonneg (by positivity) (S.hΔx_pos 0).le
      linarith [hB 0]
    have h_uc : UniformContinuousOn g (Set.Icc (-(R + 1)) (R + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
    let ε' := ε / (2 * (M + 1) * (B + 1))
    have hε' : 0 < ε' := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp h_uc ε' hε'
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp S.tendsto_Δx (min δ 1) (lt_min hδ_pos one_pos)
    refine ⟨K₀, fun k hk => ?_⟩
    have hdx_lt : S.Δx k < min δ 1 := by simpa [Real.dist_eq, abs_of_pos (S.hΔx_pos k)] using hK₀ k hk
    have hdx_δ : S.Δx k < δ := lt_of_lt_of_le hdx_lt (min_le_left _ _)
    have hdx_1 : S.Δx k < 1 := lt_of_lt_of_le hdx_lt (min_le_right _ _)
    have hdx_pos : 0 < S.Δx k := S.hΔx_pos k
    have h_int_eq : (∫ x in Set.Icc (-R) R, u0Approx (S.Δx k) (S.U k) x * g x) =
        ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
          ∫ x in Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k),
            S.U k j 0 * g x := by
      have h_sub : Set.Icc (-R) R ⊆ Set.Ico ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k) := by
        intro x hx
        have h_hi : R < (((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k := by
          simpa [Int.cast_add, Int.cast_one] using hJ_hi k
        exact ⟨le_trans (hJ_lo k) hx.1, lt_of_le_of_lt hx.2 h_hi⟩
      have h_int_big : IntegrableOn (fun x => u0Approx (S.Δx k) (S.U k) x * g x)
          (Set.Ico ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k)) volume := by
        refine ⟨((u0Approx_measurable (S.Δx k) (S.U k)).aestronglyMeasurable.mul
          hg_cont.aestronglyMeasurable).restrict, ?_⟩
        have : IsFiniteMeasure (volume.restrict (Set.Ico ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k))) :=
          ⟨by simp⟩
        obtain ⟨C, _, hC_bd⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k), |g x| ≤ C := by
          by_cases hne : (Set.Icc ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k)).Nonempty
          · obtain ⟨x₀, _, hx₀⟩ := (isCompact_Icc : IsCompact (Set.Icc ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k))).exists_isMaxOn
              hne hg_cont.abs.continuousOn
            exact ⟨max |g x₀| 0, le_max_right _ _, fun x hx => le_trans (hx₀ hx) (le_max_left _ _)⟩
          · exact ⟨0, le_rfl, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
        refine HasFiniteIntegral.of_bounded (by
          filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hM_bound k _ 0) (hC_bd x (Set.Ico_subset_Icc_self hx)) (abs_nonneg _) hM_nonneg)
      have h_eq1 : (∫ x in Set.Icc (-R) R, u0Approx (S.Δx k) (S.U k) x * g x) =
          ∫ x in Set.Ico ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k),
            u0Approx (S.Δx k) (S.U k) x * g x := by
        rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ico]
        congr 1
        ext x
        by_cases hx : x ∈ Set.Icc (-R) R
        · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (h_sub hx)]
        · have hRx : R ≤ |x| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
            rcases hx with hx | hx
            · exact le_trans (by linarith) (neg_le_abs x)
            · exact le_trans (by linarith) (le_abs_self x)
          simp only [Set.indicator_of_notMem hx]
          by_cases hx2 : x ∈ Set.Ico ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k)
          · simp only [Set.indicator_of_mem hx2, hg_supp x hRx, mul_zero]
          · simp only [Set.indicator_of_notMem hx2]
      rw [h_eq1]
      have h_int_big' : IntegrableOn (fun x => u0Approx (S.Δx k) (S.U k) x * g x)
          (Set.Ico ((-J k : ℤ) * S.Δx k) (((J k : ℤ) + 1) * S.Δx k)) volume := by
        convert h_int_big using 2 <;> (push_cast; ring)
      have h_sum_1d := sum_Ico_grid_1d hdx_pos (J k) h_int_big'
      have h_eq2 : (∫ x in Set.Ico ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k),
            u0Approx (S.Δx k) (S.U k) x * g x) =
          ∫ x in Set.Ico ((-J k : ℤ) * S.Δx k) (((J k : ℤ) + 1) * S.Δx k),
            u0Approx (S.Δx k) (S.U k) x * g x := by
        congr 2; push_cast; simp
      rw [h_eq2, ← h_sum_1d]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
      have hx_fl := (cell_indices_eq hdx_pos (S.hΔt_pos k) (t := 0) (n := 0) hx
        ⟨by simp, by simpa using S.hΔt_pos k⟩).1
      simp [u0Approx, hx_fl]
    rw [Real.dist_eq, sub_zero, h_int_eq, ← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
    have h_term : ∀ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
        |S.U k j 0 * g ((j : ℝ) * S.Δx k) * S.Δx k -
          ∫ x in Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k), S.U k j 0 * g x| ≤
          M * ε' * S.Δx k := by
      intro j _
      rw [abs_sub_comm]
      have hab : (j : ℝ) * S.Δx k ≤ ((j + 1 : ℤ) : ℝ) * S.Δx k := by
        push_cast; nlinarith
      have h_sub_eq : (((j + 1 : ℤ) : ℝ) * S.Δx k - (j : ℝ) * S.Δx k) = S.Δx k := by
        push_cast; ring
      by_cases hj_out : R ≤ (j : ℝ) * S.Δx k ∨ ((j + 1 : ℤ) : ℝ) * S.Δx k ≤ -R
      · have hg_j0 : g ((j : ℝ) * S.Δx k) = 0 := by
          apply hg_supp
          rcases hj_out with h1 | h2
          · exact le_trans h1 (le_abs_self _)
          · have : (j : ℝ) * S.Δx k ≤ -R := by push_cast at h2; linarith
            exact le_trans (by linarith) (neg_le_abs _)
        have hg_x0 : ∀ x ∈ Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k), g x = 0 := by
          intro x hx
          apply hg_supp
          rcases hj_out with h1 | h2
          · exact le_trans (le_trans h1 hx.1) (le_abs_self _)
          · have : x < -R := lt_of_lt_of_le hx.2 h2
            exact le_trans (by linarith) (neg_le_abs _)
        have h_int0 : (∫ x in Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k), S.U k j 0 * g x) = 0 := by
          have h_fn : ∀ x ∈ Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k), S.U k j 0 * g x = 0 :=
            fun x hx => by simp [hg_x0 x hx]
          rw [setIntegral_congr_fun measurableSet_Ico h_fn, integral_zero]
        rw [hg_j0, h_int0]
        simp only [mul_zero, zero_mul, sub_self, abs_zero]
        positivity
      · push Not at hj_out
        have hj_in : (j : ℝ) * S.Δx k ∈ Set.Icc (-(R + 1)) (R + 1) := by
          have h1 : (j : ℝ) * S.Δx k + S.Δx k > -R := by push_cast at hj_out; linarith [hj_out.2]
          exact ⟨by linarith, by linarith [hj_out.1]⟩
        have h_diff : ∀ x ∈ Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k),
            |g x - g ((j : ℝ) * S.Δx k)| ≤ ε' := by
          intro x hx
          have hx_in : x ∈ Set.Icc (-(R + 1)) (R + 1) := by
            have hx2 : x < (j : ℝ) * S.Δx k + S.Δx k := by
              have := hx.2; push_cast at this; linarith
            exact ⟨by linarith [hj_in.1, hx.1], by linarith [hj_out.1]⟩
          have h_dist : dist x ((j : ℝ) * S.Δx k) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
            have := hx.2; push_cast at this; linarith
          exact (hδ x hx_in ((j : ℝ) * S.Δx k) hj_in h_dist).le
        have h_bd := integral_Ico_const_mul_diff (c := S.U k j 0) hab hε'.le hg_cont h_diff
        rw [h_sub_eq] at h_bd
        refine le_trans h_bd ?_
        gcongr
        exact hM_bound k j 0
    refine lt_of_le_of_lt (Finset.sum_le_sum h_term) ?_
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have h_card : ((((J k : ℤ) + 1 - -(J k : ℤ)).toNat : ℝ)) = 2 * (J k : ℝ) + 1 := by
      have hnn : (0 : ℤ) ≤ (J k : ℤ) + 1 - -(J k : ℤ) := by omega
      have h1 : (((J k : ℤ) + 1 - -(J k : ℤ)).toNat : ℤ) = 2 * (J k : ℤ) + 1 := by
        rw [Int.toNat_of_nonneg hnn]; omega
      exact_mod_cast h1
    rw [h_card]
    calc (2 * (J k : ℝ) + 1) * (M * ε' * S.Δx k)
        = (M * ε') * ((2 * (J k : ℝ) + 1) * S.Δx k) := by ring
      _ ≤ (M * ε') * B := mul_le_mul_of_nonneg_left (hB k) (by positivity)
      _ = ε * (M / (2 * (M + 1))) * (B / (B + 1)) := by
          dsimp [ε']; field_simp
      _ < ε * 1 * 1 := by
          have hM_lt : M / (2 * (M + 1)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have hB_lt : B / (B + 1) < 1 := (div_lt_one hB_pos).mpr (by linarith)
          have h1 : 0 ≤ M / (2 * (M + 1)) := by positivity
          have h2 : ε * (M / (2 * (M + 1))) < ε * 1 := mul_lt_mul_of_pos_left hM_lt hε
          have h3 : ε * (M / (2 * (M + 1))) * (B / (B + 1)) ≤ ε * (M / (2 * (M + 1))) * 1 :=
            mul_le_mul_of_nonneg_left hB_lt.le (by positivity)
          linarith
      _ = ε := by ring
  simpa using h_diff_zero.add h_l1_0

private lemma integral_cell_const_mul_diff {x₀ x₁ t₀ t₁ c ε : ℝ}
    (hx : x₀ ≤ x₁) (ht : t₀ ≤ t₁) (_hε : 0 ≤ ε)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) {p₀ : ℝ × ℝ}
    (hg_diff : ∀ p ∈ Set.Ico x₀ x₁ ×ˢ Set.Ico t₀ t₁, |g p - g p₀| ≤ ε) :
    |(∫ p in (Set.Ico x₀ x₁ ×ˢ Set.Ico t₀ t₁), c * g p) - c * g p₀ * ((x₁ - x₀) * (t₁ - t₀))| ≤
      |c| * ε * ((x₁ - x₀) * (t₁ - t₀)) := by
  let C := Set.Ico x₀ x₁ ×ˢ Set.Ico t₀ t₁
  have hC_meas : MeasurableSet C := measurableSet_Ico.prod measurableSet_Ico
  have hC_sub : C ⊆ Set.Icc x₀ x₁ ×ˢ Set.Icc t₀ t₁ :=
    Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self
  have hC_cp : IsCompact (Set.Icc x₀ x₁ ×ˢ Set.Icc t₀ t₁) := isCompact_Icc.prod isCompact_Icc
  have hC_fin : volume C ≠ ⊤ := (lt_of_le_of_lt (measure_mono hC_sub) hC_cp.measure_lt_top).ne
  have : IsFiniteMeasure (volume.restrict C) :=
    ⟨by simpa using lt_of_le_of_lt (measure_mono hC_sub) hC_cp.measure_lt_top⟩
  have hg_int : IntegrableOn (fun p => c * g p) C volume :=
    ((continuous_const.mul hg_cont).continuousOn.integrableOn_compact hC_cp).mono_set hC_sub
  have hc_int : IntegrableOn (fun _ => c * g p₀) C volume := integrableOn_const hC_fin
  have h_vol : volume.real C = (x₁ - x₀) * (t₁ - t₀) := by
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def, Real.volume_real_Ico_of_le hx, Real.volume_real_Ico_of_le ht]
  have h_const : ∫ _ in C, c * g p₀ = c * g p₀ * ((x₁ - x₀) * (t₁ - t₀)) := by
    rw [setIntegral_const, smul_eq_mul, h_vol, mul_comm]
  rw [← h_const, ← integral_sub hg_int hc_int, ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  have h_mono : ∫ p in C, ‖c * g p - c * g p₀‖ ≤ ∫ _ in C, |c| * ε := by
    refine setIntegral_mono_on (hg_int.sub hc_int).norm (integrableOn_const hC_fin)
      hC_meas fun p hp => ?_
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg_diff p hp) (abs_nonneg c)
  refine le_trans h_mono ?_
  rw [setIntegral_const, smul_eq_mul, h_vol, mul_comm]

private lemma sum_Ico_grid_2d {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt) (J N : ℕ)
    {g : ℝ × ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Ico (-(J : ℤ) * dx) ((((J : ℤ) + 1 : ℤ) : ℝ) * dx) ×ˢ
      Set.Ico (0 : ℝ) (((N + 1 : ℕ) : ℝ) * dt)) volume) :
    (∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), ∑ n ∈ Finset.range (N + 1),
      ∫ p in (Set.Ico ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx) ×ˢ
        Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)), g p) =
      ∫ p in (Set.Ico (-(J : ℤ) * dx) ((((J : ℤ) + 1 : ℤ) : ℝ) * dx) ×ˢ
        Set.Ico (0 : ℝ) (((N + 1 : ℕ) : ℝ) * dt)), g p := by
  let S := Finset.Icc (-(J : ℤ)) (J : ℤ) ×ˢ Finset.range (N + 1)
  have h_sum_eq : (∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), ∑ n ∈ Finset.range (N + 1),
      ∫ p in (Set.Ico ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx) ×ˢ
        Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)), g p) =
      ∑ q ∈ S, ∫ p in (Set.Ico ((q.1 : ℝ) * dx) (((q.1 + 1 : ℤ) : ℝ) * dx) ×ˢ
        Set.Ico ((q.2 : ℝ) * dt) (((q.2 + 1 : ℕ) : ℝ) * dt)), g p :=
    (Finset.sum_product' _ _ _).symm
  rw [h_sum_eq]
  have h_disj : Set.PairwiseDisjoint (↑S : Set (ℤ × ℕ))
      (fun q => Set.Ico ((q.1 : ℝ) * dx) (((q.1 + 1 : ℤ) : ℝ) * dx) ×ˢ
        Set.Ico ((q.2 : ℝ) * dt) (((q.2 + 1 : ℕ) : ℝ) * dt)) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro p ⟨hp1, hp2⟩
    by_cases h1 : q₁.1 = q₂.1
    · have h2 : q₁.2 ≠ q₂.2 := fun h => hne (Prod.ext h1 h)
      rcases lt_or_gt_of_ne h2 with hlt | hlt
      · have hn : q₁.2 + 1 ≤ q₂.2 := hlt
        have : ((q₁.2 + 1 : ℕ) : ℝ) * dt ≤ (q₂.2 : ℝ) * dt :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le
        linarith [hp1.2.2, hp2.2.1]
      · have hn : q₂.2 + 1 ≤ q₁.2 := hlt
        have : ((q₂.2 + 1 : ℕ) : ℝ) * dt ≤ (q₁.2 : ℝ) * dt :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le
        linarith [hp1.2.1, hp2.2.2]
    · rcases lt_or_gt_of_ne h1 with hlt | hlt
      · have hj : (q₁.1 + 1 : ℤ) ≤ q₂.1 := by omega
        have : ((q₁.1 + 1 : ℤ) : ℝ) * dx ≤ (q₂.1 : ℝ) * dx :=
          mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj) hdx.le
        linarith [hp1.1.2, hp2.1.1]
      · have hj : (q₂.1 + 1 : ℤ) ≤ q₁.1 := by omega
        have : ((q₂.1 + 1 : ℤ) : ℝ) * dx ≤ (q₁.1 : ℝ) * dx :=
          mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj) hdx.le
        linarith [hp1.1.1, hp2.1.2]
  have h_union : (⋃ q ∈ S, Set.Ico ((q.1 : ℝ) * dx) (((q.1 + 1 : ℤ) : ℝ) * dx) ×ˢ
        Set.Ico ((q.2 : ℝ) * dt) (((q.2 + 1 : ℕ) : ℝ) * dt)) =
      Set.Ico (-(J : ℤ) * dx) ((((J : ℤ) + 1 : ℤ) : ℝ) * dx) ×ˢ
        Set.Ico (0 : ℝ) (((N + 1 : ℕ) : ℝ) * dt) := by
    ext ⟨x, t⟩
    simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
      Set.mem_prod, Set.mem_Ico, exists_prop, S]
    constructor
    · rintro ⟨⟨j, n⟩, ⟨⟨hj1, hj2⟩, hn⟩, ⟨hx1, hx2⟩, ⟨ht1, ht2⟩⟩
      refine ⟨⟨le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj1) hdx.le) hx1,
        lt_of_lt_of_le hx2 (by
          have h := mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by omega : (j + 1 : ℤ) ≤ (J : ℤ) + 1)) hdx.le
          simpa using h)⟩,
        ⟨le_trans (mul_nonneg (Nat.cast_nonneg n) hdt.le) ht1,
         lt_of_lt_of_le ht2 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le)⟩⟩
    · rintro ⟨⟨hx1, hx2⟩, ⟨ht1, ht2⟩⟩
      have hnn : 0 ≤ ⌊t / dt⌋ := Int.floor_nonneg.mpr (div_nonneg ht1 hdt.le)
      refine ⟨⟨⌊x / dx⌋, ⌊t / dt⌋.toNat⟩, ⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [Int.le_floor]; exact (le_div_iff₀ hdx).mpr (by simpa using hx1)
      · have hlt : x / dx < ((J : ℤ) + 1 : ℤ) := by
          push_cast; exact (div_lt_iff₀ hdx).mpr (by simpa using hx2)
        have hfl : ⌊x / dx⌋ < (J : ℤ) + 1 := Int.floor_lt.mpr hlt
        omega
      · have h1 : (⌊t / dt⌋.toNat : ℤ) = ⌊t / dt⌋ := Int.toNat_of_nonneg hnn
        have hlt : t / dt < ((N + 1 : ℕ) : ℤ) := by
          push_cast at ht2 ⊢; exact (div_lt_iff₀ hdt).mpr ht2
        have hfl : ⌊t / dt⌋ < ((N + 1 : ℕ) : ℤ) := Int.floor_lt.mpr hlt
        omega
      · exact (le_div_iff₀ hdx).mp (Int.floor_le _)
      · have := Int.lt_floor_add_one (x / dx); push_cast; exact (div_lt_iff₀ hdx).mp this
      · have h1 : (⌊t / dt⌋.toNat : ℝ) = (⌊t / dt⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
        rw [h1]; exact (le_div_iff₀ hdt).mp (Int.floor_le _)
      · have h1 : ((⌊t / dt⌋.toNat + 1 : ℕ) : ℝ) = (⌊t / dt⌋ + 1 : ℝ) := by
          have : (⌊t / dt⌋.toNat : ℤ) = ⌊t / dt⌋ := Int.toNat_of_nonneg hnn
          push_cast [Nat.cast_add, Nat.cast_one]
          exact_mod_cast congrArg (fun z : ℤ => z + 1) this
        rw [h1]; exact (div_lt_iff₀ hdt).mp (Int.lt_floor_add_one _)
  rw [← integral_biUnion_finset S (fun _ _ => measurableSet_Ico.prod measurableSet_Ico) h_disj,
    h_union]
  intro ⟨j, n⟩ hjn
  simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range, S] at hjn
  refine hg_int.mono_set ?_
  intro ⟨x, t⟩ ⟨hx, ht⟩
  simp only [Set.mem_prod, Set.mem_Ico] at hx ht ⊢
  refine ⟨⟨le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn.1.1) hdx.le) hx.1,
    lt_of_lt_of_le hx.2 (by
      have h := mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by omega : (j + 1 : ℤ) ≤ (J : ℤ) + 1)) hdx.le
      simpa using h)⟩,
    ⟨le_trans (mul_nonneg (Nat.cast_nonneg n) hdt.le) ht.1,
     lt_of_lt_of_le ht.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjn.2) hdt.le)⟩⟩

private lemma tendsto_It
    (f : ℝ → ℝ) (S : ConservativeScheme f) (φ : TestFunction)
    (uPos : ℝ × ℝ → ℝ) (huPos_meas : AEStronglyMeasurable uPos volume)
    (M : ℝ) (hM_bound : ∀ k j n, |S.U k j n| ≤ M)
    (huPos_bd : ∀ᵐ p : ℝ × ℝ ∂volume, |uPos p| ≤ M)
    (huPos_ae : ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.2 →
      Tendsto (fun k => uApprox (S.Δx k) (S.Δt k) (S.U k) p) atTop (nhds (uPos p)))
    (J N : ℕ → ℕ)
    (hJ_lo : ∀ k, (-(J k : ℤ) : ℝ) * S.Δx k ≤ -φ.R_bound)
    (hJ_hi : ∀ k, φ.R_bound < ((J k : ℤ) + 1 : ℝ) * S.Δx k)
    (hN_hi : ∀ k, φ.T_bound ≤ ((N k : ℕ) : ℝ) * S.Δt k)
    (hJ_len : ∃ Bx : ℝ, ∀ k, (2 * (J k : ℝ) + 1) * S.Δx k ≤ Bx)
    (hN_len : ∃ Bt : ℝ, ∀ k, ((N k : ℕ) : ℝ) * S.Δt k ≤ Bt) :
    Tendsto (fun k => ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
      ∑ n ∈ Finset.Ico 1 (N k + 1),
        S.U k j n * (φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
          φ.val ((j : ℝ) * S.Δx k, ((n - 1 : ℕ) : ℝ) * S.Δt k)) * S.Δx k)
      atTop (nhds (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, uPos (x, t) * φ.dt (x, t))) := by
  let R := φ.R_bound
  let T := φ.T_bound
  have hR : 0 < R := φ.hR
  have hT : 0 < T := φ.hT
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM_bound 0 0 0)
  let K : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) T
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨Cdt, hCdt_nonneg, hCdt_bd⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, |φ.dt p| ≤ C := by
    obtain ⟨p₀, _, hp₀⟩ := hK_compact.exists_isMaxOn ⟨(0, 0), ⟨by linarith, hR.le⟩, ⟨le_rfl, hT.le⟩⟩
      φ.continuous_dt.abs.continuousOn
    exact ⟨max |φ.dt p₀| 0, le_max_right _ _, fun p hp => le_trans (hp₀ hp) (le_max_left _ _)⟩
  have h_target_eq : (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, uPos (x, t) * φ.dt (x, t)) =
      ∫ p in K, uPos p * φ.dt p := by
    have h_inner : ∀ t : ℝ, (∫ x : ℝ, uPos (x, t) * φ.dt (x, t)) =
        ∫ x in Set.Icc (-R) R, uPos (x, t) * φ.dt (x, t) := by
      intro t
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      have hRx : R ≤ |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · exact le_trans (by linarith) (neg_le_abs x)
        · exact le_trans (by linarith) (le_abs_self x)
      simp [(φ.support_subset x t (Or.inl hRx)).2.2]
    have h_outer : (∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Icc (-R) R, uPos (x, t) * φ.dt (x, t)) =
        ∫ t in Set.Ioc (0 : ℝ) T, ∫ x in Set.Icc (-R) R, uPos (x, t) * φ.dt (x, t) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1
      ext t
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) T
      · simp [ht, Set.Ioc_subset_Ioi_self ht]
      · by_cases ht0 : 0 < t
        · have hTt : T ≤ t := by
            simp only [Set.mem_Ioc, not_and, not_le] at ht
            exact (ht ht0).le
          have h0 : (fun x => uPos (x, t) * φ.dt (x, t)) = 0 := funext fun x => by
            simp [(φ.support_subset x t (Or.inr hTt)).2.2]
          simp [ht, h0]
        · have h_not_oi : t ∉ Set.Ioi (0 : ℝ) := ht0
          simp [ht, h_not_oi]
    have h_int_K : IntegrableOn (fun p => uPos p * φ.dt p) K volume := by
      have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_compact.measure_lt_top⟩
      refine ⟨(huPos_meas.mul φ.continuous_dt.aestronglyMeasurable).restrict,
        HasFiniteIntegral.of_bounded (by
          filter_upwards [ae_restrict_of_ae huPos_bd, ae_restrict_mem hK_meas] with p hup hpK
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul hup (hCdt_bd p hpK) (abs_nonneg _) hM_nonneg)⟩
    have h_int_K' : Integrable (fun p => uPos p * φ.dt p)
        ((volume.restrict (Set.Icc (-R) R)).prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [show (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, uPos (x, t) * φ.dt (x, t)) =
        ∫ t in Set.Ioc (0 : ℝ) T, ∫ x in Set.Icc (-R) R, uPos (x, t) * φ.dt (x, t) by
      rw [← h_outer]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ => h_inner t]
    rw [integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integral_prod_symm _ h_int_K').symm
  rw [h_target_eq]
  have h_l1 : Tendsto (fun k => ∫ p in K, uApprox (S.Δx k) (S.Δt k) (S.U k) p * φ.dt p)
      atTop (nhds (∫ p in K, uPos p * φ.dt p)) := by
    have h_l1_u := tendsto_l1_uApprox f S uPos huPos_meas M hM_bound huPos_bd huPos_ae (-R) R (by linarith) T hT.le
    rw [Metric.tendsto_atTop] at h_l1_u ⊢
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := h_l1_u (ε / (Cdt + 1)) (by positivity)
    refine ⟨K₀, fun k hk => ?_⟩
    have hk_u := hK₀ k hk
    rw [Real.dist_eq, sub_zero] at hk_u
    have h_int_uk : IntegrableOn (fun p => uApprox (S.Δx k) (S.Δt k) (S.U k) p * φ.dt p) K volume := by
      have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_compact.measure_lt_top⟩
      refine ⟨((uApprox_measurable (S.Δx k) (S.Δt k) (S.U k)).aestronglyMeasurable.mul
        φ.continuous_dt.aestronglyMeasurable).restrict, HasFiniteIntegral.of_bounded (by
        filter_upwards [ae_restrict_mem hK_meas] with p hpK
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM_bound k _ _) (hCdt_bd p hpK) (abs_nonneg _) hM_nonneg)⟩
    have h_int_u : IntegrableOn (fun p => uPos p * φ.dt p) K volume := by
      have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_compact.measure_lt_top⟩
      refine ⟨(huPos_meas.mul φ.continuous_dt.aestronglyMeasurable).restrict, HasFiniteIntegral.of_bounded (by
        filter_upwards [ae_restrict_of_ae huPos_bd, ae_restrict_mem hK_meas] with p hup hpK
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hup (hCdt_bd p hpK) (abs_nonneg _) hM_nonneg)⟩
    have h_int_abs : IntegrableOn (fun p => Cdt * |uApprox (S.Δx k) (S.Δt k) (S.U k) p - uPos p|) K volume := by
      have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_compact.measure_lt_top⟩
      have h_sub_m : AEStronglyMeasurable (fun p => uApprox (S.Δx k) (S.Δt k) (S.U k) p - uPos p) volume :=
        (uApprox_measurable (S.Δx k) (S.Δt k) (S.U k)).aestronglyMeasurable.sub huPos_meas
      refine ⟨(aestronglyMeasurable_const.mul (continuous_abs.comp_aestronglyMeasurable h_sub_m)).restrict,
        HasFiniteIntegral.of_bounded (by
          filter_upwards [ae_restrict_of_ae huPos_bd] with p hup
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hCdt_nonneg, abs_abs]
          calc Cdt * |uApprox (S.Δx k) (S.Δt k) (S.U k) p - uPos p|
              ≤ Cdt * (M + M) := mul_le_mul_of_nonneg_left
                (le_trans (abs_sub _ _) (add_le_add (hM_bound k _ _) hup)) hCdt_nonneg)⟩
    rw [Real.dist_eq, ← integral_sub h_int_uk h_int_u, ← Real.norm_eq_abs]
    refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
    have h_mono : ∫ p in K, ‖uApprox (S.Δx k) (S.Δt k) (S.U k) p * φ.dt p - uPos p * φ.dt p‖ ≤
        ∫ p in K, Cdt * |uApprox (S.Δx k) (S.Δt k) (S.U k) p - uPos p| := by
      refine setIntegral_mono_on (h_int_uk.sub h_int_u).norm h_int_abs hK_meas fun p hpK => ?_
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hCdt_bd p hpK) (abs_nonneg _)
    refine lt_of_le_of_lt h_mono ?_
    rw [integral_const_mul]
    have h_nonneg : 0 ≤ ∫ p in K, |uApprox (S.Δx k) (S.Δt k) (S.U k) p - uPos p| :=
      setIntegral_nonneg hK_meas fun _ _ => abs_nonneg _
    have h_lt : ∫ p in K, |uApprox (S.Δx k) (S.Δt k) (S.U k) p - uPos p| < ε / (Cdt + 1) := by
      rwa [abs_of_nonneg h_nonneg] at hk_u
    calc Cdt * ∫ p in K, |uApprox (S.Δx k) (S.Δt k) (S.U k) p - uPos p|
        ≤ Cdt * (ε / (Cdt + 1)) := mul_le_mul_of_nonneg_left h_lt.le hCdt_nonneg
      _ < (Cdt + 1) * (ε / (Cdt + 1)) := by
          have : 0 < ε / (Cdt + 1) := by positivity
          nlinarith
      _ = ε := by field_simp
  obtain ⟨Bx, hBx⟩ := hJ_len
  obtain ⟨Bt, hBt⟩ := hN_len
  have h_diff_zero : Tendsto (fun k =>
      (∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
        ∑ n ∈ Finset.Ico 1 (N k + 1),
          S.U k j n * (φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
            φ.val ((j : ℝ) * S.Δx k, ((n - 1 : ℕ) : ℝ) * S.Δt k)) * S.Δx k) -
        ∫ p in K, uApprox (S.Δx k) (S.Δt k) (S.U k) p * φ.dt p) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hBx_pos : 0 < Bx + 1 := by
      have h0 : 0 ≤ (2 * (J 0 : ℝ) + 1) * S.Δx 0 := mul_nonneg (by positivity) (S.hΔx_pos 0).le
      linarith [hBx 0]
    have hBt_pos : 0 < Bt + 1 := by
      have h0 : 0 ≤ ((N 0 : ℕ) : ℝ) * S.Δt 0 := mul_nonneg (Nat.cast_nonneg _) (S.hΔt_pos 0).le
      linarith [hBt 0]
    let K_big : Set (ℝ × ℝ) := Set.Icc (-(R + 1)) (R + 1) ×ˢ Set.Icc (0 : ℝ) (T + 2)
    have h_uc : UniformContinuousOn φ.dt K_big :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous φ.continuous_dt.continuousOn
    let ε' := ε / (4 * (M + 1) * (Bx + 1) * (Bt + 1))
    have hε' : 0 < ε' := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp h_uc ε' hε'
    have h_small_t : 0 < ε / (4 * (M + 1) * (Cdt + 1) * (Bx + 1)) := by positivity
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp S.tendsto_Δx (min (δ / 4) 1) (lt_min (by linarith) one_pos)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp S.tendsto_Δt
      (min (min (δ / 4) (1 / 2)) (ε / (4 * (M + 1) * (Cdt + 1) * (Bx + 1))))
      (lt_min (lt_min (by linarith) (by norm_num)) h_small_t)
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have hdx_lt := hK₁ k (le_of_max_le_left hk)
    have hdt_lt := hK₂ k (le_of_max_le_right hk)
    rw [Real.dist_eq, sub_zero, abs_of_pos (S.hΔx_pos k)] at hdx_lt
    rw [Real.dist_eq, sub_zero, abs_of_pos (S.hΔt_pos k)] at hdt_lt
    have hdx_pos : 0 < S.Δx k := S.hΔx_pos k
    have hdt_pos : 0 < S.Δt k := S.hΔt_pos k
    have hdx_δ : S.Δx k < δ / 4 := lt_of_lt_of_le hdx_lt (min_le_left _ _)
    have hdx_1 : S.Δx k < 1 := lt_of_lt_of_le hdx_lt (min_le_right _ _)
    have hdt_δ : S.Δt k < δ / 4 := lt_of_lt_of_le hdt_lt (le_trans (min_le_left _ _) (min_le_left _ _))
    have hdt_half : S.Δt k < 1 / 2 := lt_of_lt_of_le hdt_lt (le_trans (min_le_left _ _) (min_le_right _ _))
    have hdt_eps : S.Δt k < ε / (4 * (M + 1) * (Cdt + 1) * (Bx + 1)) := lt_of_lt_of_le hdt_lt (min_le_right _ _)
    let X_big : Set ℝ := Set.Ico ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k)
    let T_big : Set ℝ := Set.Ico 0 (((N k + 1 : ℕ) : ℝ) * S.Δt k)
    have hK_sub : K ⊆ X_big ×ˢ T_big := by
      intro p hp
      have h_hi : R < (((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k := by
        simpa [Int.cast_add, Int.cast_one] using hJ_hi k
      refine ⟨⟨le_trans (hJ_lo k) hp.1.1, lt_of_le_of_lt hp.1.2 h_hi⟩,
        ⟨hp.2.1, lt_of_le_of_lt hp.2.2 ?_⟩⟩
      have h1 : ((N k : ℕ) : ℝ) * S.Δt k < ((N k + 1 : ℕ) : ℝ) * S.Δt k := by
        push_cast; nlinarith
      linarith [hN_hi k]
    have h_int_big : IntegrableOn (fun p => uApprox (S.Δx k) (S.Δt k) (S.U k) p * φ.dt p) (X_big ×ˢ T_big) volume := by
      have h_sub_cp : X_big ×ˢ T_big ⊆ Set.Icc ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
          Set.Icc (0 : ℝ) (((N k + 1 : ℕ) : ℝ) * S.Δt k) :=
        Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self
      have h_cp : IsCompact (Set.Icc ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
          Set.Icc (0 : ℝ) (((N k + 1 : ℕ) : ℝ) * S.Δt k)) := isCompact_Icc.prod isCompact_Icc
      have : IsFiniteMeasure (volume.restrict (X_big ×ˢ T_big)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono h_sub_cp) h_cp.measure_lt_top⟩
      obtain ⟨C, _, hC_bd⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Set.Icc ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
          Set.Icc (0 : ℝ) (((N k + 1 : ℕ) : ℝ) * S.Δt k), |φ.dt p| ≤ C := by
        by_cases hne : (Set.Icc ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
            Set.Icc (0 : ℝ) (((N k + 1 : ℕ) : ℝ) * S.Δt k)).Nonempty
        · obtain ⟨p₀, _, hp₀⟩ := h_cp.exists_isMaxOn hne φ.continuous_dt.abs.continuousOn
          exact ⟨max |φ.dt p₀| 0, le_max_right _ _, fun p hp => le_trans (hp₀ hp) (le_max_left _ _)⟩
        · exact ⟨0, le_rfl, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
      refine ⟨((uApprox_measurable (S.Δx k) (S.Δt k) (S.U k)).aestronglyMeasurable.mul
        φ.continuous_dt.aestronglyMeasurable).restrict, HasFiniteIntegral.of_bounded (by
        filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with p hp
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM_bound k _ _) (hC_bd p ⟨Set.Ico_subset_Icc_self hp.1, Set.Ico_subset_Icc_self hp.2⟩)
          (abs_nonneg _) hM_nonneg)⟩
    have h_eq_big : (∫ p in K, uApprox (S.Δx k) (S.Δt k) (S.U k) p * φ.dt p) =
        ∫ p in (X_big ×ˢ T_big), uApprox (S.Δx k) (S.Δt k) (S.U k) p * φ.dt p := by
      rw [← integral_indicator hK_meas, ← integral_indicator (measurableSet_Ico.prod measurableSet_Ico)]
      congr 1
      ext p
      dsimp only [X_big, T_big] at hK_sub
      by_cases hpK : p ∈ K
      · simp only [Set.indicator_of_mem hpK, Set.indicator_of_mem (hK_sub hpK)]
      · by_cases hp_big : p ∈ Set.Ico ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
            Set.Ico 0 (((N k + 1 : ℕ) : ℝ) * S.Δt k)
        · have h_supp : R ≤ |p.1| ∨ T ≤ p.2 := by
            by_contra h_neg
            push Not at h_neg
            exact hpK ⟨⟨by linarith [neg_le_abs p.1], by linarith [le_abs_self p.1]⟩,
              ⟨hp_big.2.1, h_neg.2.le⟩⟩
          simp only [Set.indicator_of_notMem hpK, Set.indicator_of_mem hp_big,
            (φ.support_subset p.1 p.2 h_supp).2.2, mul_zero]
        · simp only [Set.indicator_of_notMem hpK, Set.indicator_of_notMem hp_big]
    have h_sum_2d : (∫ p in K, uApprox (S.Δx k) (S.Δt k) (S.U k) p * φ.dt p) =
        ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ), ∑ n ∈ Finset.range (N k + 1),
          ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
            Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k)),
            S.U k j n * φ.dt p := by
      rw [h_eq_big, ← sum_Ico_grid_2d hdx_pos hdt_pos (J k) (N k) h_int_big]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => ?_
      refine setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun p hp => ?_
      have h_idx := cell_indices_eq hdx_pos hdt_pos hp.1 hp.2
      simp [uApprox, h_idx.1, h_idx.2]
    rw [Real.dist_eq, sub_zero, h_sum_2d]
    -- Split off `n = 0` from `Finset.range (N k + 1)`
    have h_split_n0 : ∀ j : ℤ,
        (∑ n ∈ Finset.range (N k + 1),
          ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
            Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k)),
            S.U k j n * φ.dt p) =
        (∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
            Set.Ico (0 : ℝ) (S.Δt k)), S.U k j 0 * φ.dt p) +
        ∑ n ∈ Finset.Ico 1 (N k + 1),
          ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
            Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k)),
            S.U k j n * φ.dt p := by
      intro j
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
      simp
    simp_rw [h_split_n0, Finset.sum_add_distrib]
    have h_n0_bd : |∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
        ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
          Set.Ico (0 : ℝ) (S.Δt k)), S.U k j 0 * φ.dt p| < ε / 2 := by
      have h_term0 : ∀ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
          |∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
            Set.Ico (0 : ℝ) (S.Δt k)), S.U k j 0 * φ.dt p| ≤ M * Cdt * (S.Δx k * S.Δt k) := by
        intro j _
        let C₀ := Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ Set.Ico (0 : ℝ) (S.Δt k)
        by_cases hj_out : R ≤ (j : ℝ) * S.Δx k ∨ ((j + 1 : ℤ) : ℝ) * S.Δx k ≤ -R
        · have h_zero : (∫ p in C₀, S.U k j 0 * φ.dt p) = 0 := by
            have h_fn : ∀ p ∈ C₀, S.U k j 0 * φ.dt p = 0 := fun p hp => by
              have hRx : R ≤ |p.1| := by
                rcases hj_out with h1 | h2
                · exact le_trans (le_trans h1 hp.1.1) (le_abs_self _)
                · exact le_trans (by linarith [hp.1.2]) (neg_le_abs _)
              simp [(φ.support_subset p.1 p.2 (Or.inl hRx)).2.2]
            rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) h_fn]
            simp
          rw [h_zero, abs_zero]
          positivity
        · push Not at hj_out
          have hC₀_sub : C₀ ⊆ Set.Icc ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ Set.Icc (0 : ℝ) (S.Δt k) :=
            Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self
          have hC₀_cp : IsCompact (Set.Icc ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ Set.Icc (0 : ℝ) (S.Δt k)) :=
            isCompact_Icc.prod isCompact_Icc
          have hC₀_fin : volume C₀ ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono hC₀_sub) hC₀_cp.measure_lt_top).ne
          have : IsFiniteMeasure (volume.restrict C₀) :=
            ⟨by simpa using lt_of_le_of_lt (measure_mono hC₀_sub) hC₀_cp.measure_lt_top⟩
          have h_int : IntegrableOn (fun p => S.U k j 0 * φ.dt p) C₀ volume :=
            ((continuous_const.mul φ.continuous_dt).continuousOn.integrableOn_compact hC₀_cp).mono_set hC₀_sub
          rw [← Real.norm_eq_abs]
          refine le_trans (norm_integral_le_integral_norm _) ?_
          have h_mono : ∫ p in C₀, ‖S.U k j 0 * φ.dt p‖ ≤ ∫ _ in C₀, M * Cdt := by
            refine setIntegral_mono_on h_int.norm (integrableOn_const hC₀_fin)
              (measurableSet_Ico.prod measurableSet_Ico) fun p hp => ?_
            rw [Real.norm_eq_abs, abs_mul]
            by_cases hpK : p ∈ K
            · exact mul_le_mul (hM_bound k j 0) (hCdt_bd p hpK) (abs_nonneg _) hM_nonneg
            · have h_supp : R ≤ |p.1| ∨ T ≤ p.2 := by
                by_contra h_neg; push Not at h_neg
                exact hpK ⟨⟨by linarith [neg_le_abs p.1], by linarith [le_abs_self p.1]⟩,
                  ⟨hp.2.1, h_neg.2.le⟩⟩
              rw [(φ.support_subset p.1 p.2 h_supp).2.2, abs_zero, mul_zero]
              positivity
          refine le_trans h_mono ?_
          have h_vol : volume.real C₀ = S.Δx k * S.Δt k := by
            have hx : (j : ℝ) * S.Δx k ≤ ((j + 1 : ℤ) : ℝ) * S.Δx k := by push_cast; nlinarith
            have h_sub : ((j + 1 : ℤ) : ℝ) * S.Δx k - (j : ℝ) * S.Δx k = S.Δx k := by push_cast; ring
            rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
              ← Measure.real_def, ← Measure.real_def, Real.volume_real_Ico_of_le hx,
              Real.volume_real_Ico_of_le hdt_pos.le, h_sub, sub_zero]
          rw [setIntegral_const, smul_eq_mul, h_vol, mul_comm]
      refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
      refine lt_of_le_of_lt (Finset.sum_le_sum h_term0) ?_
      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
      have h_card : ((((J k : ℤ) + 1 - -(J k : ℤ)).toNat : ℝ)) = 2 * (J k : ℝ) + 1 := by
        have hnn : (0 : ℤ) ≤ (J k : ℤ) + 1 - -(J k : ℤ) := by omega
        have h1 : (((J k : ℤ) + 1 - -(J k : ℤ)).toNat : ℤ) = 2 * (J k : ℤ) + 1 := by
          rw [Int.toNat_of_nonneg hnn]; omega
        exact_mod_cast h1
      rw [h_card]
      calc (2 * (J k : ℝ) + 1) * (M * Cdt * (S.Δx k * S.Δt k))
          = (M * Cdt) * ((2 * (J k : ℝ) + 1) * S.Δx k) * S.Δt k := by ring
        _ ≤ (M * Cdt) * Bx * S.Δt k := by
            gcongr; exact hBx k
        _ ≤ (M * Cdt) * Bx * (ε / (4 * (M + 1) * (Cdt + 1) * (Bx + 1))) := by
            exact mul_le_mul_of_nonneg_left hdt_eps.le (mul_nonneg (mul_nonneg hM_nonneg hCdt_nonneg)
              (le_trans (mul_nonneg (by positivity) (S.hΔx_pos 0).le) (hBx 0)))
        _ ≤ ε / 4 := by
            have hBx0 : 0 ≤ Bx := le_trans (mul_nonneg (by positivity) (S.hΔx_pos 0).le) (hBx 0)
            have h1 : (M * Cdt) * Bx / ((M + 1) * (Cdt + 1) * (Bx + 1)) ≤ 1 := by
              rw [div_le_one (by positivity)]
              nlinarith [mul_nonneg hM_nonneg hCdt_nonneg, mul_nonneg hM_nonneg hBx0,
                mul_nonneg hCdt_nonneg hBx0]
            calc (M * Cdt) * Bx * (ε / (4 * (M + 1) * (Cdt + 1) * (Bx + 1)))
                = (ε / 4) * ((M * Cdt) * Bx / ((M + 1) * (Cdt + 1) * (Bx + 1))) := by field_simp
              _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
              _ = ε / 4 := mul_one _
        _ < ε / 2 := by linarith
    have h_diff_bd : |∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
        (∑ n ∈ Finset.Ico 1 (N k + 1),
          S.U k j n * (φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
            φ.val ((j : ℝ) * S.Δx k, ((n - 1 : ℕ) : ℝ) * S.Δt k)) * S.Δx k) -
        ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
          ∑ n ∈ Finset.Ico 1 (N k + 1),
            ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
              Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k)),
              S.U k j n * φ.dt p| < ε / 2 := by
      rw [← Finset.sum_sub_distrib]
      refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
      have h_outer : ∀ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
          |(∑ n ∈ Finset.Ico 1 (N k + 1),
            S.U k j n * (φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
              φ.val ((j : ℝ) * S.Δx k, ((n - 1 : ℕ) : ℝ) * S.Δt k)) * S.Δx k) -
          ∑ n ∈ Finset.Ico 1 (N k + 1),
            ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
              Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k)),
              S.U k j n * φ.dt p| ≤ (N k : ℝ) * (M * ε' * (S.Δx k * S.Δt k)) := by
        intro j _
        rw [← Finset.sum_sub_distrib]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have h_inner : ∀ n ∈ Finset.Ico 1 (N k + 1),
            |S.U k j n * (φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
              φ.val ((j : ℝ) * S.Δx k, ((n - 1 : ℕ) : ℝ) * S.Δt k)) * S.Δx k -
            ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
              Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k)),
              S.U k j n * φ.dt p| ≤ M * ε' * (S.Δx k * S.Δt k) := by
          intro n hn
          simp only [Finset.mem_Ico] at hn
          have hn1 : 1 ≤ n := hn.1
          have ht_lt : ((n - 1 : ℕ) : ℝ) * S.Δt k < (n : ℝ) * S.Δt k := by
            have : (n - 1 : ℕ) < n := Nat.sub_lt hn1 one_pos
            exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr this) hdt_pos
          have h_mvt : ∃ τ ∈ Set.Ioo (((n - 1 : ℕ) : ℝ) * S.Δt k) ((n : ℝ) * S.Δt k),
              φ.dt ((j : ℝ) * S.Δx k, τ) =
                (φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
                  φ.val ((j : ℝ) * S.Δx k, ((n - 1 : ℕ) : ℝ) * S.Δt k)) /
                ((n : ℝ) * S.Δt k - ((n - 1 : ℕ) : ℝ) * S.Δt k) :=
            exists_hasDerivAt_eq_slope (fun s => φ.val ((j : ℝ) * S.Δx k, s))
              (fun s => φ.dt ((j : ℝ) * S.Δx k, s)) ht_lt
              (φ.continuous_val.comp (continuous_const.prodMk continuous_id)).continuousOn
              (fun s _ => φ.hasDeriv_t ((j : ℝ) * S.Δx k) s)
          obtain ⟨τ, hτ, hτ_eq⟩ := h_mvt
          have h_dt_eq : (n : ℝ) * S.Δt k - ((n - 1 : ℕ) : ℝ) * S.Δt k = S.Δt k := by
            have h_sub1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel hn1
            calc (n : ℝ) * S.Δt k - ((n - 1 : ℕ) : ℝ) * S.Δt k
                = ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) * S.Δt k := by ring
              _ = 1 * S.Δt k := by rw [← h_sub1]; ring
              _ = S.Δt k := one_mul _
          have h_val_eq : φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
              φ.val ((j : ℝ) * S.Δx k, ((n - 1 : ℕ) : ℝ) * S.Δt k) =
              φ.dt ((j : ℝ) * S.Δx k, τ) * S.Δt k := by
            rw [hτ_eq, h_dt_eq, div_mul_cancel₀ _ hdt_pos.ne']
          rw [h_val_eq, abs_sub_comm]
          have h_mul_assoc : S.U k j n * (φ.dt ((j : ℝ) * S.Δx k, τ) * S.Δt k) * S.Δx k =
              S.U k j n * φ.dt ((j : ℝ) * S.Δx k, τ) * (S.Δx k * S.Δt k) := by ring
          rw [h_mul_assoc]
          by_cases h_out : R ≤ (j : ℝ) * S.Δx k ∨ ((j + 1 : ℤ) : ℝ) * S.Δx k ≤ -R ∨
              T ≤ ((n - 1 : ℕ) : ℝ) * S.Δt k
          · have h_dt0 : φ.dt ((j : ℝ) * S.Δx k, τ) = 0 := by
              rcases h_out with h1 | h2 | h3
              · exact (φ.support_subset _ τ (Or.inl (le_trans h1 (le_abs_self _)))).2.2
              · have : (j : ℝ) * S.Δx k ≤ -R := by push_cast at h2; linarith
                exact (φ.support_subset _ τ (Or.inl (le_trans (by linarith) (neg_le_abs _)))).2.2
              · exact (φ.support_subset _ τ (Or.inr (le_trans h3 hτ.1.le))).2.2
            have h_int0 : (∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
                Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k)), S.U k j n * φ.dt p) = 0 := by
              have h_fn : ∀ p ∈ Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
                  Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k), S.U k j n * φ.dt p = 0 := by
                intro p hp
                rcases h_out with h1 | h2 | h3
                · simp [(φ.support_subset p.1 p.2 (Or.inl (le_trans (le_trans h1 hp.1.1) (le_abs_self _)))).2.2]
                · have : p.1 < -R := lt_of_lt_of_le hp.1.2 h2
                  simp [(φ.support_subset p.1 p.2 (Or.inl (le_trans (by linarith) (neg_le_abs _)))).2.2]
                · have : T ≤ p.2 := le_trans h3 (le_trans ht_lt.le hp.2.1)
                  simp [(φ.support_subset p.1 p.2 (Or.inr this)).2.2]
              rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) h_fn, integral_zero]
            rw [h_dt0, h_int0]
            simp only [mul_zero, zero_mul, sub_self, abs_zero]
            positivity
          · push Not at h_out
            have hp₀_in : ((j : ℝ) * S.Δx k, τ) ∈ K_big := by
              have h1 : -R - S.Δx k < (j : ℝ) * S.Δx k := by push_cast at h_out; linarith [h_out.2.1]
              have hτ0 : 0 ≤ τ := le_trans (mul_nonneg (Nat.cast_nonneg _) hdt_pos.le) hτ.1.le
              have hτT : τ < T + 2 := by
                have h_n1 : (n : ℝ) * S.Δt k = ((n - 1 : ℕ) : ℝ) * S.Δt k + S.Δt k := by
                  have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn1
                  linarith
                linarith [h_out.2.2, hτ.2, hdt_half]
              exact ⟨⟨by linarith, by linarith [h_out.1]⟩, ⟨hτ0, hτT.le⟩⟩
            have h_diff : ∀ p ∈ Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
                Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k),
                |φ.dt p - φ.dt ((j : ℝ) * S.Δx k, τ)| ≤ ε' := by
              intro p hp
              have hp_in : p ∈ K_big := by
                have hx2 : p.1 < (j : ℝ) * S.Δx k + S.Δx k := by
                  have := hp.1.2; push_cast at this; linarith
                have ht1 : 0 ≤ p.2 := le_trans (mul_nonneg (Nat.cast_nonneg _) hdt_pos.le) hp.2.1
                have ht2 : p.2 < T + 2 := by
                  have h_n1 : ((n + 1 : ℕ) : ℝ) * S.Δt k = ((n - 1 : ℕ) : ℝ) * S.Δt k + 2 * S.Δt k := by
                    have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn1
                    push_cast; linarith
                  have := hp.2.2
                  linarith [h_out.2.2, hdt_half]
                exact ⟨⟨by linarith [hp₀_in.1.1, hp.1.1], by linarith [h_out.1]⟩, ⟨ht1, ht2.le⟩⟩
              have h_dist : dist p ((j : ℝ) * S.Δx k, τ) < δ := by
                rw [Prod.dist_eq, max_lt_iff]
                constructor
                · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp.1.1)]
                  have := hp.1.2; push_cast at this; linarith
                · rw [Real.dist_eq]
                  have h_lo : 0 ≤ p.2 - τ := by linarith [hτ.2, hp.2.1]
                  have h_hi : p.2 - τ < 2 * S.Δt k := by
                    have h_n1 : ((n + 1 : ℕ) : ℝ) * S.Δt k = ((n - 1 : ℕ) : ℝ) * S.Δt k + 2 * S.Δt k := by
                      have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn1
                      push_cast; linarith
                    linarith [hp.2.2, hτ.1]
                  rw [abs_of_nonneg h_lo]
                  linarith
              exact (hδ p hp_in ((j : ℝ) * S.Δx k, τ) hp₀_in h_dist).le
            have hx_le : (j : ℝ) * S.Δx k ≤ ((j + 1 : ℤ) : ℝ) * S.Δx k := by push_cast; nlinarith
            have ht_le : (n : ℝ) * S.Δt k ≤ ((n + 1 : ℕ) : ℝ) * S.Δt k := by push_cast; nlinarith
            have h_sub_x : ((j + 1 : ℤ) : ℝ) * S.Δx k - (j : ℝ) * S.Δx k = S.Δx k := by push_cast; ring
            have h_sub_t : ((n + 1 : ℕ) : ℝ) * S.Δt k - (n : ℝ) * S.Δt k = S.Δt k := by push_cast; ring
            have h_bd := integral_cell_const_mul_diff (c := S.U k j n) hx_le ht_le hε'.le φ.continuous_dt h_diff
            rw [h_sub_x, h_sub_t] at h_bd
            refine le_trans h_bd ?_
            gcongr
            exact hM_bound k j n
        refine le_trans (Finset.sum_le_sum h_inner) ?_
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel]
      refine lt_of_le_of_lt (Finset.sum_le_sum h_outer) ?_
      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
      have h_card : ((((J k : ℤ) + 1 - -(J k : ℤ)).toNat : ℝ)) = 2 * (J k : ℝ) + 1 := by
        have hnn : (0 : ℤ) ≤ (J k : ℤ) + 1 - -(J k : ℤ) := by omega
        have h1 : (((J k : ℤ) + 1 - -(J k : ℤ)).toNat : ℤ) = 2 * (J k : ℤ) + 1 := by
          rw [Int.toNat_of_nonneg hnn]; omega
        exact_mod_cast h1
      rw [h_card]
      calc (2 * (J k : ℝ) + 1) * ((N k : ℝ) * (M * ε' * (S.Δx k * S.Δt k)))
          = (M * ε') * ((2 * (J k : ℝ) + 1) * S.Δx k) * ((N k : ℝ) * S.Δt k) := by ring
        _ ≤ (M * ε') * Bx * Bt := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hBx k) (by positivity)) (hBt k)
              (mul_nonneg (Nat.cast_nonneg _) (S.hΔt_pos k).le) (mul_nonneg (by positivity) (le_trans (mul_nonneg (by positivity) (S.hΔx_pos 0).le) (hBx 0)))
        _ = (ε / 4) * (M / (M + 1)) * (Bx / (Bx + 1)) * (Bt / (Bt + 1)) := by
            dsimp [ε']; field_simp
        _ ≤ (ε / 4) * 1 * 1 * 1 := by
            have hBx0 : 0 ≤ Bx := le_trans (mul_nonneg (by positivity) (S.hΔx_pos 0).le) (hBx 0)
            have hBt0 : 0 ≤ Bt := le_trans (mul_nonneg (Nat.cast_nonneg _) (S.hΔt_pos 0).le) (hBt 0)
            have hM_lt : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            have hBx_lt : Bx / (Bx + 1) ≤ 1 := (div_le_one hBx_pos).mpr (by linarith)
            have hBt_lt : Bt / (Bt + 1) ≤ 1 := (div_le_one hBt_pos).mpr (by linarith)
            have h0M : 0 ≤ M / (M + 1) := by positivity
            have h0Bx : 0 ≤ Bx / (Bx + 1) := by positivity
            have h0Bt : 0 ≤ Bt / (Bt + 1) := by positivity
            gcongr
        _ = ε / 4 := by ring
        _ < ε / 2 := by linarith
    have h_tri : |(∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
          ∑ n ∈ Finset.Ico 1 (N k + 1),
            S.U k j n * (φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
              φ.val ((j : ℝ) * S.Δx k, ((n - 1 : ℕ) : ℝ) * S.Δt k)) * S.Δx k) -
        ((∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
          ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
            Set.Ico (0 : ℝ) (S.Δt k)), S.U k j 0 * φ.dt p) +
        ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
          ∑ n ∈ Finset.Ico 1 (N k + 1),
            ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
              Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k)),
              S.U k j n * φ.dt p)| < ε := by
      have h_eq : ∀ a b c : ℝ, a - (b + c) = (a - c) - b := fun a b c => by ring
      rw [h_eq]
      calc |(∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
              ∑ n ∈ Finset.Ico 1 (N k + 1),
                S.U k j n * (φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
                  φ.val ((j : ℝ) * S.Δx k, ((n - 1 : ℕ) : ℝ) * S.Δt k)) * S.Δx k -
            ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
              ∑ n ∈ Finset.Ico 1 (N k + 1),
                ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
                  Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k)),
                  S.U k j n * φ.dt p) -
            ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
              ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
                Set.Ico (0 : ℝ) (S.Δt k)), S.U k j 0 * φ.dt p|
          ≤ |∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
              ∑ n ∈ Finset.Ico 1 (N k + 1),
                S.U k j n * (φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
                  φ.val ((j : ℝ) * S.Δx k, ((n - 1 : ℕ) : ℝ) * S.Δt k)) * S.Δx k -
            ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
              ∑ n ∈ Finset.Ico 1 (N k + 1),
                ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
                  Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k)),
                  S.U k j n * φ.dt p| +
            |∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
              ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
                Set.Ico (0 : ℝ) (S.Δt k)), S.U k j 0 * φ.dt p| := abs_sub _ _
        _ < ε / 2 + ε / 2 := add_lt_add h_diff_bd h_n0_bd
        _ = ε := add_halves ε
    exact h_tri
  simpa using h_diff_zero.add h_l1

set_option maxHeartbeats 400000 in
private lemma tendsto_Ix
    (f : ℝ → ℝ) (S : ConservativeScheme f) (φ : TestFunction)
    (uPos : ℝ × ℝ → ℝ) (huPos_meas : AEStronglyMeasurable uPos volume)
    (M : ℝ) (hM_bound : ∀ k j n, |S.U k j n| ≤ M)
    (huPos_bd : ∀ᵐ p : ℝ × ℝ ∂volume, |uPos p| ≤ M)
    (huPos_ae : ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.2 →
      Tendsto (fun k => uApprox (S.Δx k) (S.Δt k) (S.U k) p) atTop (nhds (uPos p)))
    (J N : ℕ → ℕ)
    (hJ_lo : ∀ k, (-(J k : ℤ) : ℝ) * S.Δx k ≤ -φ.R_bound)
    (hJ_hi : ∀ k, φ.R_bound < ((J k : ℤ) + 1 : ℝ) * S.Δx k)
    (hN_hi : ∀ k, φ.T_bound ≤ ((N k : ℕ) : ℝ) * S.Δt k)
    (hJ_len : ∃ Bx : ℝ, ∀ k, (2 * (J k : ℝ) + 1) * S.Δx k ≤ Bx)
    (hN_len : ∃ Bt : ℝ, ∀ k, ((N k + 1 : ℕ) : ℝ) * S.Δt k ≤ Bt) :
    Tendsto (fun k => ∑ n ∈ Finset.range (N k + 1),
      ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
        S.F (S.U k j n, S.U k (j + 1) n) *
          (φ.val (((j + 1 : ℤ) : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
            φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k)) * S.Δt k)
      atTop (nhds (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, f (uPos (x, t)) * φ.dx (x, t))) := by
  let R := φ.R_bound
  let T := φ.T_bound
  have hR : 0 < R := φ.hR
  have hT : 0 < T := φ.hT
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM_bound 0 0 0)
  let K : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) T
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨Cdx, hCdx_nonneg, hCdx_bd⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, |φ.dx p| ≤ C := by
    obtain ⟨p₀, _, hp₀⟩ := hK_compact.exists_isMaxOn ⟨(0, 0), ⟨by linarith, hR.le⟩, ⟨le_rfl, hT.le⟩⟩
      φ.continuous_dx.abs.continuousOn
    exact ⟨max |φ.dx p₀| 0, le_max_right _ _, fun p hp => le_trans (hp₀ hp) (le_max_left _ _)⟩
  let Q : Set (ℝ × ℝ) := Set.Icc (-M) M ×ˢ Set.Icc (-M) M
  obtain ⟨CF, hCF_nonneg, hCF_bd⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Q, |S.F q| ≤ C := by
    have hne : Q.Nonempty := ⟨(0, 0), ⟨⟨by linarith, hM_nonneg⟩, ⟨by linarith, hM_nonneg⟩⟩⟩
    obtain ⟨q₀, _, hq₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne S.continuous_F.abs.continuousOn
    exact ⟨max |S.F q₀| 0, le_max_right _ _, fun q hq => le_trans (hq₀ hq) (le_max_left _ _)⟩
  have h_f_cont : Continuous f := by
    have : f = fun y => S.F (y, y) := funext fun y => (S.consistent y).symm
    rw [this]
    exact S.continuous_F.comp (continuous_id.prodMk continuous_id)
  -- Rewrite target as `∫ p in K, f (uPos p) * φ.dx p`
  have h_target_eq : (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, f (uPos (x, t)) * φ.dx (x, t)) =
      ∫ p in K, f (uPos p) * φ.dx p := by
    have h_inner : ∀ t : ℝ, (∫ x : ℝ, f (uPos (x, t)) * φ.dx (x, t)) =
        ∫ x in Set.Icc (-R) R, f (uPos (x, t)) * φ.dx (x, t) := by
      intro t
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      have hRx : R ≤ |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · exact le_trans (by linarith) (neg_le_abs x)
        · exact le_trans (by linarith) (le_abs_self x)
      simp [(φ.support_subset x t (Or.inl hRx)).2.1]
    have h_outer : (∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Icc (-R) R, f (uPos (x, t)) * φ.dx (x, t)) =
        ∫ t in Set.Ioc (0 : ℝ) T, ∫ x in Set.Icc (-R) R, f (uPos (x, t)) * φ.dx (x, t) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1
      ext t
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) T
      · simp [ht, Set.Ioc_subset_Ioi_self ht]
      · by_cases ht0 : 0 < t
        · have hTt : T ≤ t := by
            simp only [Set.mem_Ioc, not_and, not_le] at ht
            exact (ht ht0).le
          have h0 : (fun x => f (uPos (x, t)) * φ.dx (x, t)) = 0 := funext fun x => by
            simp [(φ.support_subset x t (Or.inr hTt)).2.1]
          simp [ht, h0]
        · have h_not_oi : t ∉ Set.Ioi (0 : ℝ) := ht0
          simp [ht, h_not_oi]
    have h_int_K : IntegrableOn (fun p => f (uPos p) * φ.dx p) K volume := by
      have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_compact.measure_lt_top⟩
      refine ⟨((h_f_cont.comp_aestronglyMeasurable huPos_meas).mul φ.continuous_dx.aestronglyMeasurable).restrict,
        HasFiniteIntegral.of_bounded (by
          filter_upwards [ae_restrict_of_ae huPos_bd, ae_restrict_mem hK_meas] with p hup hpK
          rw [Real.norm_eq_abs, abs_mul, ← S.consistent (uPos p)]
          exact mul_le_mul (hCF_bd _ ⟨abs_le.mp hup, abs_le.mp hup⟩) (hCdx_bd p hpK)
            (abs_nonneg _) hCF_nonneg)⟩
    have h_int_K' : Integrable (fun p => f (uPos p) * φ.dx p)
        ((volume.restrict (Set.Icc (-R) R)).prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [show (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, f (uPos (x, t)) * φ.dx (x, t)) =
        ∫ t in Set.Ioc (0 : ℝ) T, ∫ x in Set.Icc (-R) R, f (uPos (x, t)) * φ.dx (x, t) by
      rw [← h_outer]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ => h_inner t]
    rw [integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integral_prod_symm _ h_int_K').symm
  rw [h_target_eq]
  -- Define `a k p = u_k p` and `b k p = u_k (p.1 + Δx_k, p.2)`
  let a : ℕ → ℝ × ℝ → ℝ := fun k p => uApprox (S.Δx k) (S.Δt k) (S.U k) p
  let b : ℕ → ℝ × ℝ → ℝ := fun k p => uApprox (S.Δx k) (S.Δt k) (S.U k) (p.1 + S.Δx k, p.2)
  have ha_l1 : Tendsto (fun k => ∫ p in K, |a k p - uPos p|) atTop (nhds 0) :=
    tendsto_l1_uApprox f S uPos huPos_meas M hM_bound huPos_bd huPos_ae (-R) R (by linarith) T hT.le
  have hb_l1 : Tendsto (fun k => ∫ p in K, |b k p - uPos p|) atTop (nhds 0) := by
    let K' : Set (ℝ × ℝ) := Set.Icc (-(R + 1)) (R + 1) ×ˢ Set.Icc (0 : ℝ) T
    have h_a_K' : Tendsto (fun k => ∫ p in K', |a k p - uPos p|) atTop (nhds 0) :=
      tendsto_l1_uApprox f S uPos huPos_meas M hM_bound huPos_bd huPos_ae (-(R + 1)) (R + 1) (by linarith) T hT.le
    have h_u_trans := tendsto_l1_translate uPos M R T hR hT huPos_meas huPos_bd S.tendsto_Δx
    have h_sum_zero : Tendsto (fun k => (∫ p in K', |a k p - uPos p|) +
        (∫ p in K, |uPos (p.1 + S.Δx k, p.2) - uPos p|)) atTop (nhds 0) :=
      add_zero (0 : ℝ) ▸ h_a_K'.add h_u_trans
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sum_zero
      (Eventually.of_forall fun k => setIntegral_nonneg hK_meas fun _ _ => abs_nonneg _) ?_
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp S.tendsto_Δx 1 one_pos
    filter_upwards [Filter.eventually_ge_atTop K₀] with k hk
    have hdx_1 : S.Δx k < 1 := by
      simpa [Real.dist_eq, sub_zero, abs_of_pos (S.hΔx_pos k)] using hK₀ k hk
    have h_pres : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + S.Δx k, p.2)) volume volume := by
      rw [Measure.volume_eq_prod]
      exact (measurePreserving_add_right (volume : Measure ℝ) (S.Δx k)).prod (MeasurePreserving.id volume)
    let e_shift : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
      (MeasurableEquiv.addRight (S.Δx k)).prodCongr (MeasurableEquiv.refl ℝ)
    have h_shift_sub : e_shift '' K ⊆ K' := by
      rintro q ⟨p, hp, rfl⟩
      simp only [K, K', Set.mem_prod, Set.mem_Icc] at hp ⊢
      have h1 : (e_shift p).1 = p.1 + S.Δx k := rfl
      have h2 : (e_shift p).2 = p.2 := rfl
      rw [h1, h2]
      exact ⟨⟨by linarith [S.hΔx_pos k], by linarith⟩, hp.2⟩
    have h_ug_int : IntegrableOn (fun p => |a k p - uPos p|) K' volume := by
      have hK'_cp : IsCompact K' := isCompact_Icc.prod isCompact_Icc
      have : IsFiniteMeasure (volume.restrict K') := ⟨by simpa using hK'_cp.measure_lt_top⟩
      have h_sub_m : AEStronglyMeasurable (fun p => a k p - uPos p) volume :=
        (uApprox_measurable (S.Δx k) (S.Δt k) (S.U k)).aestronglyMeasurable.sub huPos_meas
      exact ⟨(continuous_abs.comp_aestronglyMeasurable h_sub_m).restrict,
        HasFiniteIntegral.of_bounded (C := 2 * M) (by
          filter_upwards [ae_restrict_of_ae huPos_bd] with p hup
          rw [Real.norm_eq_abs, abs_abs]
          have h_ak : |a k p| ≤ M := hM_bound k _ _
          exact le_trans (abs_sub _ _) (by linarith))⟩
    have h_shift_int : ∫ p in K, |a k (p.1 + S.Δx k, p.2) - uPos (p.1 + S.Δx k, p.2)| ≤
        ∫ p in K', |a k p - uPos p| := by
      have h_pres_e : MeasurePreserving e_shift volume volume := h_pres
      have h_eq : ∫ p in K, |a k (p.1 + S.Δx k, p.2) - uPos (p.1 + S.Δx k, p.2)| =
          ∫ q in (e_shift '' K), |a k q - uPos q| := by
        change ∫ p in K, |a k (e_shift p) - uPos (e_shift p)| = ∫ q in (e_shift '' K), |a k q - uPos q|
        rw [← h_pres_e.setIntegral_image_emb e_shift.measurableEmbedding (fun q => |a k q - uPos q|) K]
      rw [h_eq]
      exact setIntegral_mono_set h_ug_int (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall h_shift_sub)
    have ha_shift_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => a k (p.1 + S.Δx k, p.2)) volume := by
      have h_cont_shift : Continuous (fun p : ℝ × ℝ => (p.1 + S.Δx k, p.2)) := by continuity
      exact (uApprox_measurable (S.Δx k) (S.Δt k) (S.U k)).comp h_cont_shift.measurable |>.aestronglyMeasurable
    have hu_shift_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => uPos (p.1 + S.Δx k, p.2)) volume :=
      huPos_meas.comp_quasiMeasurePreserving h_pres.quasiMeasurePreserving
    have hu_shift_bd : ∀ᵐ p : ℝ × ℝ ∂volume, |uPos (p.1 + S.Δx k, p.2)| ≤ M :=
      h_pres.quasiMeasurePreserving.ae huPos_bd
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_compact.measure_lt_top⟩
    have hi1 : IntegrableOn (fun p => |a k (p.1 + S.Δx k, p.2) - uPos (p.1 + S.Δx k, p.2)|) K volume :=
      ⟨(continuous_abs.comp_aestronglyMeasurable (ha_shift_meas.sub hu_shift_meas)).restrict,
        HasFiniteIntegral.of_bounded (C := 2 * M) (by
          filter_upwards [ae_restrict_of_ae hu_shift_bd] with p hp
          rw [Real.norm_eq_abs, abs_abs]
          have h_ak : |a k (p.1 + S.Δx k, p.2)| ≤ M := hM_bound k _ _
          exact le_trans (abs_sub _ _) (by linarith))⟩
    have hi2 : IntegrableOn (fun p => |uPos (p.1 + S.Δx k, p.2) - uPos p|) K volume :=
      ⟨(continuous_abs.comp_aestronglyMeasurable (hu_shift_meas.sub huPos_meas)).restrict,
        HasFiniteIntegral.of_bounded (C := 2 * M) (by
          filter_upwards [ae_restrict_of_ae hu_shift_bd, ae_restrict_of_ae huPos_bd] with p hp1 hp2
          rw [Real.norm_eq_abs, abs_abs]
          exact le_trans (abs_sub _ _) ((two_mul M).symm ▸ add_le_add hp1 hp2))⟩
    have hi0 : IntegrableOn (fun p => |b k p - uPos p|) K volume :=
      ⟨(continuous_abs.comp_aestronglyMeasurable (ha_shift_meas.sub huPos_meas)).restrict,
        HasFiniteIntegral.of_bounded (C := 2 * M) (by
          filter_upwards [ae_restrict_of_ae huPos_bd] with p hp
          rw [Real.norm_eq_abs, abs_abs]
          have h_bk : |b k p| ≤ M := hM_bound k _ _
          exact le_trans (abs_sub _ _) (by linarith))⟩
    have h_tri : ∫ p in K, |b k p - uPos p| ≤
        (∫ p in K, |a k (p.1 + S.Δx k, p.2) - uPos (p.1 + S.Δx k, p.2)|) +
        (∫ p in K, |uPos (p.1 + S.Δx k, p.2) - uPos p|) := by
      have h_le : ∀ p : ℝ × ℝ, |b k p - uPos p| ≤
          |a k (p.1 + S.Δx k, p.2) - uPos (p.1 + S.Δx k, p.2)| + |uPos (p.1 + S.Δx k, p.2) - uPos p| := by
        intro p
        calc |b k p - uPos p|
            = |(a k (p.1 + S.Δx k, p.2) - uPos (p.1 + S.Δx k, p.2)) + (uPos (p.1 + S.Δx k, p.2) - uPos p)| := by
              have h_ab : a k (p.1 + S.Δx k, p.2) = b k p := rfl
              rw [h_ab]; ring_nf
          _ ≤ _ := abs_add_le _ _
      have hi12 : IntegrableOn (fun p => |a k (p.1 + S.Δx k, p.2) - uPos (p.1 + S.Δx k, p.2)| + |uPos (p.1 + S.Δx k, p.2) - uPos p|) K volume :=
        hi1.add hi2
      calc ∫ p in K, |b k p - uPos p|
          ≤ ∫ p in K, (|a k (p.1 + S.Δx k, p.2) - uPos (p.1 + S.Δx k, p.2)| + |uPos (p.1 + S.Δx k, p.2) - uPos p|) :=
            setIntegral_mono_on hi0 hi12 hK_meas fun p _ => h_le p
        _ = _ := integral_add hi1 hi2
    linarith
  have h_F_l1 : Tendsto (fun k => ∫ p in K, |S.F (a k p, b k p) - f (uPos p)|) atTop (nhds 0) := by
    refine tendsto_l1_flux_comp S.F f S.continuous_F S.consistent K hK_compact hK_meas M hM_nonneg a b uPos
      (fun k => (uApprox_measurable (S.Δx k) (S.Δt k) (S.U k)).aestronglyMeasurable.restrict)
      (fun k => ((uApprox_measurable (S.Δx k) (S.Δt k) (S.U k)).comp
        (by continuity : Continuous fun p : ℝ × ℝ => (p.1 + S.Δx k, p.2)).measurable).aestronglyMeasurable.restrict)
      huPos_meas.restrict
      (fun k p _ => hM_bound k _ _)
      (fun k p _ => hM_bound k _ _)
      (ae_restrict_of_ae huPos_bd) ha_l1 hb_l1
  have h_l1 : Tendsto (fun k => ∫ p in K, S.F (a k p, b k p) * φ.dx p)
      atTop (nhds (∫ p in K, f (uPos p) * φ.dx p)) := by
    rw [Metric.tendsto_atTop] at h_F_l1 ⊢
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := h_F_l1 (ε / (Cdx + 1)) (by positivity)
    refine ⟨K₀, fun k hk => ?_⟩
    have hk_F := hK₀ k hk
    rw [Real.dist_eq, sub_zero] at hk_F
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_compact.measure_lt_top⟩
    have ha_m : AEStronglyMeasurable (a k) (volume.restrict K) :=
      (uApprox_measurable (S.Δx k) (S.Δt k) (S.U k)).aestronglyMeasurable.restrict
    have hb_m : AEStronglyMeasurable (b k) (volume.restrict K) :=
      ((uApprox_measurable (S.Δx k) (S.Δt k) (S.U k)).comp
        (by continuity : Continuous fun p : ℝ × ℝ => (p.1 + S.Δx k, p.2)).measurable).aestronglyMeasurable.restrict
    have h_int_uk : IntegrableOn (fun p => S.F (a k p, b k p) * φ.dx p) K volume :=
      ⟨((S.continuous_F.comp_aestronglyMeasurable (ha_m.prodMk hb_m)).mul
        φ.continuous_dx.aestronglyMeasurable.restrict), HasFiniteIntegral.of_bounded (by
        filter_upwards [ae_restrict_mem hK_meas] with p hpK
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCF_bd _ ⟨abs_le.mp (hM_bound k _ _), abs_le.mp (hM_bound k _ _)⟩)
          (hCdx_bd p hpK) (abs_nonneg _) hCF_nonneg)⟩
    have h_int_u : IntegrableOn (fun p => f (uPos p) * φ.dx p) K volume :=
      ⟨((h_f_cont.comp_aestronglyMeasurable huPos_meas).mul φ.continuous_dx.aestronglyMeasurable).restrict,
        HasFiniteIntegral.of_bounded (by
          filter_upwards [ae_restrict_of_ae huPos_bd, ae_restrict_mem hK_meas] with p hup hpK
          rw [Real.norm_eq_abs, abs_mul, ← S.consistent (uPos p)]
          exact mul_le_mul (hCF_bd _ ⟨abs_le.mp hup, abs_le.mp hup⟩) (hCdx_bd p hpK)
            (abs_nonneg _) hCF_nonneg)⟩
    have h_int_abs : IntegrableOn (fun p => Cdx * |S.F (a k p, b k p) - f (uPos p)|) K volume :=
      ⟨(continuous_const.aestronglyMeasurable.mul
        (continuous_abs.comp_aestronglyMeasurable
          ((S.continuous_F.comp_aestronglyMeasurable (ha_m.prodMk hb_m)).sub
            (h_f_cont.comp_aestronglyMeasurable huPos_meas.restrict)))),
        HasFiniteIntegral.of_bounded (by
          filter_upwards [ae_restrict_of_ae huPos_bd] with p hup
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hCdx_nonneg, abs_abs, ← S.consistent (uPos p)]
          calc Cdx * |S.F (a k p, b k p) - S.F (uPos p, uPos p)|
              ≤ Cdx * (CF + CF) := mul_le_mul_of_nonneg_left
                (le_trans (abs_sub _ _) (add_le_add
                  (hCF_bd _ ⟨abs_le.mp (hM_bound k _ _), abs_le.mp (hM_bound k _ _)⟩)
                  (hCF_bd _ ⟨abs_le.mp hup, abs_le.mp hup⟩))) hCdx_nonneg)⟩
    rw [Real.dist_eq, ← integral_sub h_int_uk h_int_u, ← Real.norm_eq_abs]
    refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
    have h_mono : ∫ p in K, ‖S.F (a k p, b k p) * φ.dx p - f (uPos p) * φ.dx p‖ ≤
        ∫ p in K, Cdx * |S.F (a k p, b k p) - f (uPos p)| := by
      refine setIntegral_mono_on (h_int_uk.sub h_int_u).norm h_int_abs hK_meas fun p hpK => ?_
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hCdx_bd p hpK) (abs_nonneg _)
    refine lt_of_le_of_lt h_mono ?_
    rw [integral_const_mul]
    have h_nonneg : 0 ≤ ∫ p in K, |S.F (a k p, b k p) - f (uPos p)| :=
      setIntegral_nonneg hK_meas fun _ _ => abs_nonneg _
    have h_lt : ∫ p in K, |S.F (a k p, b k p) - f (uPos p)| < ε / (Cdx + 1) := by
      rwa [abs_of_nonneg h_nonneg] at hk_F
    calc Cdx * ∫ p in K, |S.F (a k p, b k p) - f (uPos p)|
        ≤ Cdx * (ε / (Cdx + 1)) := mul_le_mul_of_nonneg_left h_lt.le hCdx_nonneg
      _ < (Cdx + 1) * (ε / (Cdx + 1)) := by
          have : 0 < ε / (Cdx + 1) := by positivity
          nlinarith
      _ = ε := by field_simp
  -- Compare discrete sum `I_x k` with `∫ p in K, S.F (a k p, b k p) * φ.dx p`
  obtain ⟨Bx, hBx⟩ := hJ_len
  obtain ⟨Bt, hBt⟩ := hN_len
  have h_diff_zero : Tendsto (fun k =>
      (∑ n ∈ Finset.range (N k + 1),
        ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
          S.F (S.U k j n, S.U k (j + 1) n) *
            (φ.val (((j + 1 : ℤ) : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
              φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k)) * S.Δt k) -
        ∫ p in K, S.F (a k p, b k p) * φ.dx p) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hBx_pos : 0 < Bx + 1 := by
      have h0 : 0 ≤ (2 * (J 0 : ℝ) + 1) * S.Δx 0 := mul_nonneg (by positivity) (S.hΔx_pos 0).le
      linarith [hBx 0]
    have hBt_pos : 0 < Bt + 1 := by
      have h0 : 0 ≤ ((N 0 + 1 : ℕ) : ℝ) * S.Δt 0 := mul_nonneg (Nat.cast_nonneg _) (S.hΔt_pos 0).le
      linarith [hBt 0]
    let K_big : Set (ℝ × ℝ) := Set.Icc (-(R + 1)) (R + 1) ×ˢ Set.Icc (0 : ℝ) (T + 1)
    have h_uc : UniformContinuousOn φ.dx K_big :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous φ.continuous_dx.continuousOn
    let ε' := ε / (2 * (CF + 1) * (Bx + 1) * (Bt + 1))
    have hε' : 0 < ε' := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp h_uc ε' hε'
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp S.tendsto_Δx (min (δ / 2) 1) (lt_min (by linarith) one_pos)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp S.tendsto_Δt (min (δ / 2) 1) (lt_min (by linarith) one_pos)
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have hdx_lt := hK₁ k (le_of_max_le_left hk)
    have hdt_lt := hK₂ k (le_of_max_le_right hk)
    rw [Real.dist_eq, sub_zero, abs_of_pos (S.hΔx_pos k)] at hdx_lt
    rw [Real.dist_eq, sub_zero, abs_of_pos (S.hΔt_pos k)] at hdt_lt
    have hdx_pos : 0 < S.Δx k := S.hΔx_pos k
    have hdt_pos : 0 < S.Δt k := S.hΔt_pos k
    have hdx_δ : S.Δx k < δ / 2 := lt_of_lt_of_le hdx_lt (min_le_left _ _)
    have hdx_1 : S.Δx k < 1 := lt_of_lt_of_le hdx_lt (min_le_right _ _)
    have hdt_δ : S.Δt k < δ / 2 := lt_of_lt_of_le hdt_lt (min_le_left _ _)
    have hdt_1 : S.Δt k < 1 := lt_of_lt_of_le hdt_lt (min_le_right _ _)
    let X_big : Set ℝ := Set.Ico ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k)
    let T_big : Set ℝ := Set.Ico 0 (((N k + 1 : ℕ) : ℝ) * S.Δt k)
    have hK_sub : K ⊆ X_big ×ˢ T_big := by
      intro p hp
      have h_hi : R < (((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k := by
        simpa [Int.cast_add, Int.cast_one] using hJ_hi k
      refine ⟨⟨le_trans (hJ_lo k) hp.1.1, lt_of_le_of_lt hp.1.2 h_hi⟩,
        ⟨hp.2.1, lt_of_le_of_lt hp.2.2 ?_⟩⟩
      have h1 : ((N k : ℕ) : ℝ) * S.Δt k < ((N k + 1 : ℕ) : ℝ) * S.Δt k := by
        push_cast; nlinarith
      linarith [hN_hi k]
    have h_int_big : IntegrableOn (fun p => S.F (a k p, b k p) * φ.dx p) (X_big ×ˢ T_big) volume := by
      have h_sub_cp : X_big ×ˢ T_big ⊆ Set.Icc ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
          Set.Icc (0 : ℝ) (((N k + 1 : ℕ) : ℝ) * S.Δt k) :=
        Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self
      have h_cp : IsCompact (Set.Icc ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
          Set.Icc (0 : ℝ) (((N k + 1 : ℕ) : ℝ) * S.Δt k)) := isCompact_Icc.prod isCompact_Icc
      have : IsFiniteMeasure (volume.restrict (X_big ×ˢ T_big)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono h_sub_cp) h_cp.measure_lt_top⟩
      obtain ⟨C, _, hC_bd⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Set.Icc ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
          Set.Icc (0 : ℝ) (((N k + 1 : ℕ) : ℝ) * S.Δt k), |φ.dx p| ≤ C := by
        by_cases hne : (Set.Icc ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
            Set.Icc (0 : ℝ) (((N k + 1 : ℕ) : ℝ) * S.Δt k)).Nonempty
        · obtain ⟨p₀, _, hp₀⟩ := h_cp.exists_isMaxOn hne φ.continuous_dx.abs.continuousOn
          exact ⟨max |φ.dx p₀| 0, le_max_right _ _, fun p hp => le_trans (hp₀ hp) (le_max_left _ _)⟩
        · exact ⟨0, le_rfl, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
      have ha_m : AEStronglyMeasurable (a k) (volume.restrict (X_big ×ˢ T_big)) :=
        (uApprox_measurable (S.Δx k) (S.Δt k) (S.U k)).aestronglyMeasurable.restrict
      have hb_m : AEStronglyMeasurable (b k) (volume.restrict (X_big ×ˢ T_big)) :=
        ((uApprox_measurable (S.Δx k) (S.Δt k) (S.U k)).comp
          (((continuous_fst.add continuous_const).prodMk continuous_snd).measurable)).aestronglyMeasurable.restrict
      refine ⟨((S.continuous_F.comp_aestronglyMeasurable (ha_m.prodMk hb_m)).mul
        φ.continuous_dx.aestronglyMeasurable.restrict), HasFiniteIntegral.of_bounded (C := CF * C) (by
        filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with p hp
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCF_bd _ ⟨abs_le.mp (hM_bound k _ _), abs_le.mp (hM_bound k _ _)⟩)
          (hC_bd p ⟨Set.Ico_subset_Icc_self hp.1, Set.Ico_subset_Icc_self hp.2⟩) (abs_nonneg _) hCF_nonneg)⟩
    have h_eq_big : (∫ p in K, S.F (a k p, b k p) * φ.dx p) =
        ∫ p in (X_big ×ˢ T_big), S.F (a k p, b k p) * φ.dx p := by
      rw [← integral_indicator hK_meas, ← integral_indicator (measurableSet_Ico.prod measurableSet_Ico)]
      congr 1
      ext p
      dsimp only [X_big, T_big] at hK_sub
      by_cases hpK : p ∈ K
      · simp only [Set.indicator_of_mem hpK, Set.indicator_of_mem (hK_sub hpK)]
      · by_cases hp_big : p ∈ Set.Ico ((-(J k : ℤ) : ℝ) * S.Δx k) ((((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
            Set.Ico 0 (((N k + 1 : ℕ) : ℝ) * S.Δt k)
        · have h_supp : R ≤ |p.1| ∨ T ≤ p.2 := by
            by_contra h_neg
            push Not at h_neg
            exact hpK ⟨⟨by linarith [neg_le_abs p.1], by linarith [le_abs_self p.1]⟩,
              ⟨hp_big.2.1, h_neg.2.le⟩⟩
          simp only [Set.indicator_of_notMem hpK, Set.indicator_of_mem hp_big,
            (φ.support_subset p.1 p.2 h_supp).2.1, mul_zero]
        · simp only [Set.indicator_of_notMem hpK, Set.indicator_of_notMem hp_big]
    have h_sum_2d : (∫ p in K, S.F (a k p, b k p) * φ.dx p) =
        ∑ n ∈ Finset.range (N k + 1), ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
          ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
            Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k)),
            S.F (S.U k j n, S.U k (j + 1) n) * φ.dx p := by
      rw [h_eq_big, ← sum_Ico_grid_2d hdx_pos hdt_pos (J k) (N k) h_int_big, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => ?_
      refine setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun p hp => ?_
      have h_idx := cell_indices_eq hdx_pos hdt_pos hp.1 hp.2
      have hp_shift : p.1 + S.Δx k ∈ Set.Ico (((j + 1 : ℤ) : ℝ) * S.Δx k) ((((j + 1 : ℤ) + 1 : ℤ) : ℝ) * S.Δx k) := by
        simp only [Set.mem_Ico] at hp ⊢
        push_cast at hp ⊢
        exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have h_idx_shift := cell_indices_eq hdx_pos hdt_pos hp_shift hp.2
      dsimp only [a, b, uApprox]
      rw [h_idx.1, h_idx.2, h_idx_shift.1]
    rw [Real.dist_eq, sub_zero, h_sum_2d, ← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
    have h_outer : ∀ n ∈ Finset.range (N k + 1),
        |(∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
          S.F (S.U k j n, S.U k (j + 1) n) *
            (φ.val (((j + 1 : ℤ) : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
              φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k)) * S.Δt k) -
        ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
          ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
            Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k)),
            S.F (S.U k j n, S.U k (j + 1) n) * φ.dx p| ≤
          (2 * (J k : ℝ) + 1) * (CF * ε' * (S.Δx k * S.Δt k)) := by
      intro n _
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h_inner : ∀ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
          |S.F (S.U k j n, S.U k (j + 1) n) *
            (φ.val (((j + 1 : ℤ) : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
              φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k)) * S.Δt k -
          ∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
            Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k)),
            S.F (S.U k j n, S.U k (j + 1) n) * φ.dx p| ≤
          CF * ε' * (S.Δx k * S.Δt k) := by
        intro j _
        have hx_lt : (j : ℝ) * S.Δx k < ((j + 1 : ℤ) : ℝ) * S.Δx k := by
          push_cast; nlinarith
        have h_mvt : ∃ ξ ∈ Set.Ioo ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k),
            φ.dx (ξ, (n : ℝ) * S.Δt k) =
              (φ.val (((j + 1 : ℤ) : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
                φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k)) /
              (((j + 1 : ℤ) : ℝ) * S.Δx k - (j : ℝ) * S.Δx k) :=
          exists_hasDerivAt_eq_slope (fun y => φ.val (y, (n : ℝ) * S.Δt k))
            (fun y => φ.dx (y, (n : ℝ) * S.Δt k)) hx_lt
            (φ.continuous_val.comp (continuous_id.prodMk continuous_const)).continuousOn
            (fun y _ => φ.hasDeriv_x y ((n : ℝ) * S.Δt k))
        obtain ⟨ξ, hξ, hξ_eq⟩ := h_mvt
        have h_dx_eq : ((j + 1 : ℤ) : ℝ) * S.Δx k - (j : ℝ) * S.Δx k = S.Δx k := by
          push_cast; ring
        have h_val_eq : φ.val (((j + 1 : ℤ) : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
            φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) =
            φ.dx (ξ, (n : ℝ) * S.Δt k) * S.Δx k := by
          rw [hξ_eq, h_dx_eq, div_mul_cancel₀ _ hdx_pos.ne']
        rw [h_val_eq, abs_sub_comm]
        have h_mul_assoc : S.F (S.U k j n, S.U k (j + 1) n) *
            (φ.dx (ξ, (n : ℝ) * S.Δt k) * S.Δx k) * S.Δt k =
            S.F (S.U k j n, S.U k (j + 1) n) * φ.dx (ξ, (n : ℝ) * S.Δt k) * (S.Δx k * S.Δt k) := by ring
        rw [h_mul_assoc]
        by_cases h_out : R ≤ (j : ℝ) * S.Δx k ∨ ((j + 1 : ℤ) : ℝ) * S.Δx k ≤ -R ∨
            T ≤ (n : ℝ) * S.Δt k
        · have h_dx0 : φ.dx (ξ, (n : ℝ) * S.Δt k) = 0 := by
            rcases h_out with h1 | h2 | h3
            · exact (φ.support_subset ξ _ (Or.inl (le_trans (le_trans h1 hξ.1.le) (le_abs_self _)))).2.1
            · have : ξ < -R := lt_of_lt_of_le hξ.2 h2
              exact (φ.support_subset ξ _ (Or.inl (le_trans (by linarith) (neg_le_abs _)))).2.1
            · exact (φ.support_subset ξ _ (Or.inr h3)).2.1
          have h_int0 : (∫ p in (Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
              Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k)),
              S.F (S.U k j n, S.U k (j + 1) n) * φ.dx p) = 0 := by
            have h_fn : ∀ p ∈ Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
                Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k),
                S.F (S.U k j n, S.U k (j + 1) n) * φ.dx p = 0 := fun p hp => by
              rcases h_out with h1 | h2 | h3
              · simp [(φ.support_subset p.1 p.2 (Or.inl (le_trans (le_trans h1 hp.1.1) (le_abs_self _)))).2.1]
              · have : p.1 < -R := lt_of_lt_of_le hp.1.2 h2
                simp [(φ.support_subset p.1 p.2 (Or.inl (le_trans (by linarith) (neg_le_abs _)))).2.1]
              · simp [(φ.support_subset p.1 p.2 (Or.inr (le_trans h3 hp.2.1))).2.1]
            rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) h_fn]
            simp
          rw [h_dx0, h_int0]
          simp only [mul_zero, zero_mul, sub_self, abs_zero]
          positivity
        · push Not at h_out
          have hp₀_in : (ξ, (n : ℝ) * S.Δt k) ∈ K_big := by
            have h1 : (j : ℝ) * S.Δx k + S.Δx k > -R := by push_cast at h_out; linarith [h_out.2.1]
            have hξ_lo : -(R + 1) ≤ ξ := by linarith [hξ.1]
            have hξ_hi : ξ ≤ R + 1 := by
              have : ((j + 1 : ℤ) : ℝ) * S.Δx k = (j : ℝ) * S.Δx k + S.Δx k := by push_cast; ring
              linarith [hξ.2, h_out.1]
            exact ⟨⟨hξ_lo, hξ_hi⟩, ⟨mul_nonneg (Nat.cast_nonneg _) hdt_pos.le, by linarith [h_out.2.2]⟩⟩
          have h_diff : ∀ p ∈ Set.Ico ((j : ℝ) * S.Δx k) (((j + 1 : ℤ) : ℝ) * S.Δx k) ×ˢ
              Set.Ico ((n : ℝ) * S.Δt k) (((n + 1 : ℕ) : ℝ) * S.Δt k),
              |φ.dx p - φ.dx (ξ, (n : ℝ) * S.Δt k)| ≤ ε' := by
            intro p hp
            have hp_in : p ∈ K_big := by
              have h1 : (j : ℝ) * S.Δx k + S.Δx k > -R := by push_cast at h_out; linarith [h_out.2.1]
              have hx2 : p.1 < (j : ℝ) * S.Δx k + S.Δx k := by
                have := hp.1.2; push_cast at this; linarith
              have ht2 : p.2 < (n : ℝ) * S.Δt k + S.Δt k := by
                have := hp.2.2; push_cast at this; linarith
              exact ⟨⟨by linarith [hp.1.1], by linarith [h_out.1]⟩,
                ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hdt_pos.le) hp.2.1, by linarith [h_out.2.2]⟩⟩
            have h_dist : dist p (ξ, (n : ℝ) * S.Δt k) < δ := by
              rw [Prod.dist_eq, max_lt_iff]
              constructor
              · rw [Real.dist_eq, abs_lt]
                have h_upp : ((j + 1 : ℤ) : ℝ) * S.Δx k = (j : ℝ) * S.Δx k + S.Δx k := by push_cast; ring
                constructor
                · linarith [hp.1.1, hξ.2, h_upp]
                · linarith [hp.1.2, hξ.1, h_upp]
              · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp.2.1)]
                have := hp.2.2; push_cast at this; linarith
            exact (hδ p hp_in (ξ, (n : ℝ) * S.Δt k) hp₀_in h_dist).le
          have h_bd := integral_cell_const_mul_diff (c := S.F (S.U k j n, S.U k (j + 1) n))
            hx_lt.le (by push_cast; nlinarith) hε'.le φ.continuous_dx h_diff
          have h_sub_t : ((n + 1 : ℕ) : ℝ) * S.Δt k - (n : ℝ) * S.Δt k = S.Δt k := by push_cast; ring
          rw [h_dx_eq, h_sub_t] at h_bd
          refine le_trans h_bd ?_
          gcongr
          exact hCF_bd _ ⟨abs_le.mp (hM_bound k j n), abs_le.mp (hM_bound k (j + 1) n)⟩
      refine le_trans (Finset.sum_le_sum h_inner) ?_
      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
      have h_card : ((((J k : ℤ) + 1 - -(J k : ℤ)).toNat : ℝ)) = 2 * (J k : ℝ) + 1 := by
        have hnn : (0 : ℤ) ≤ (J k : ℤ) + 1 - -(J k : ℤ) := by omega
        have h1 : (((J k : ℤ) + 1 - -(J k : ℤ)).toNat : ℤ) = 2 * (J k : ℤ) + 1 := by
          rw [Int.toNat_of_nonneg hnn]; omega
        exact_mod_cast h1
      rw [h_card]
    refine lt_of_le_of_lt (Finset.sum_le_sum h_outer) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ((N k + 1 : ℕ) : ℝ) * ((2 * (J k : ℝ) + 1) * (CF * ε' * (S.Δx k * S.Δt k)))
        = (CF * ε') * ((2 * (J k : ℝ) + 1) * S.Δx k) * (((N k + 1 : ℕ) : ℝ) * S.Δt k) := by ring
      _ ≤ (CF * ε') * Bx * Bt := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hBx k) (by positivity)) (hBt k)
            (mul_nonneg (Nat.cast_nonneg _) (S.hΔt_pos k).le)
            (mul_nonneg (by positivity) (le_trans (mul_nonneg (by positivity) (S.hΔx_pos 0).le) (hBx 0)))
      _ = (ε / 2) * (CF / (CF + 1)) * (Bx / (Bx + 1)) * (Bt / (Bt + 1)) := by
          dsimp [ε']; field_simp
      _ ≤ (ε / 2) * 1 * 1 * 1 := by
          have hBx0 : 0 ≤ Bx := le_trans (mul_nonneg (by positivity) (S.hΔx_pos 0).le) (hBx 0)
          have hBt0 : 0 ≤ Bt := le_trans (mul_nonneg (Nat.cast_nonneg _) (S.hΔt_pos 0).le) (hBt 0)
          have hCF_lt : CF / (CF + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hBx_lt : Bx / (Bx + 1) ≤ 1 := (div_le_one hBx_pos).mpr (by linarith)
          have hBt_lt : Bt / (Bt + 1) ≤ 1 := (div_le_one hBt_pos).mpr (by linarith)
          have h0CF : 0 ≤ CF / (CF + 1) := by positivity
          have h0Bx : 0 ≤ Bx / (Bx + 1) := div_nonneg hBx0 hBx_pos.le
          have h0Bt : 0 ≤ Bt / (Bt + 1) := div_nonneg hBt0 hBt_pos.le
          gcongr
      _ = ε / 2 := by ring
      _ < ε := by linarith
  simpa using h_diff_zero.add h_l1

/-- **Lax-Wendroff Theorem**:
For a 1D scalar conservation law `u_t + f(u)_x = 0` with continuous flux `f : ℝ → ℝ` and
a consistent conservative 3-point scheme `S : ConservativeScheme f`, suppose the discrete
values `S.U k j n` are uniformly bounded (`|S.U k j n| ≤ M`) and the piecewise-constant
approximations `u_k` converge a.e. on `ℝ × (0, ∞)` to `u : ℝ × ℝ → ℝ` (with initial data
`u₀_k → u₀` a.e. on `ℝ`). Then `u` is a weak solution of `u_t + f(u)_x = 0`. -/
theorem lax_wendroff_theorem
    (f : ℝ → ℝ) (_hf_cont : Continuous f) (S : ConservativeScheme f)
    (u₀ : ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu_meas : AEStronglyMeasurable u volume)
    (M : ℝ) (hM_bound : ∀ k j n, |S.U k j n| ≤ M)
    (hu₀_ae : ∀ᵐ x : ℝ ∂volume, Tendsto (fun k => u0Approx (S.Δx k) (S.U k) x) atTop (nhds (u₀ x)))
    (hu_ae : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 > 0 →
      Tendsto (fun k => uApprox (S.Δx k) (S.Δt k) (S.U k) p) atTop (nhds (u p))) :
    IsWeakSolution f u₀ u := by
  intro φ
  let R := φ.R_bound
  let T := φ.T_bound
  have hR : 0 < R := φ.hR
  have hT : 0 < T := φ.hT
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM_bound 0 0 0)
  let uPos : ℝ × ℝ → ℝ := Set.indicator {p : ℝ × ℝ | 0 < p.2} u
  have huPos_meas : AEStronglyMeasurable uPos volume :=
    hu_meas.indicator (measurableSet_lt measurable_const measurable_snd)
  have huPos_bd : ∀ᵐ p : ℝ × ℝ ∂volume, |uPos p| ≤ M := by
    filter_upwards [hu_ae] with p hp
    by_cases hpt : 0 < p.2
    · simp only [uPos, Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | 0 < p.2} from hpt)]
      exact le_of_tendsto (hp hpt).abs (Eventually.of_forall fun k => hM_bound k _ _)
    · simp only [uPos, Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | 0 < p.2} from hpt)]
      rw [abs_zero]
      exact hM_nonneg
  have huPos_ae : ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.2 →
      Tendsto (fun k => uApprox (S.Δx k) (S.Δt k) (S.U k) p) atTop (nhds (uPos p)) := by
    filter_upwards [hu_ae] with p hp hpt
    simpa [uPos, Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | 0 < p.2} from hpt)] using hp hpt
  let J : ℕ → ℕ := fun k => Nat.ceil ((R + 1) / S.Δx k) + 1
  let N : ℕ → ℕ := fun k => Nat.ceil ((T + 1) / S.Δt k) + 1
  have hJ_lo : ∀ k, (-(J k : ℤ) : ℝ) * S.Δx k ≤ -R := by
    intro k
    have h1 : (R + 1) / S.Δx k ≤ (J k : ℝ) := by
      have := Nat.le_ceil ((R + 1) / S.Δx k)
      dsimp [J]; push_cast; linarith
    have h2 : R + 1 ≤ (J k : ℝ) * S.Δx k := (div_le_iff₀ (S.hΔx_pos k)).mp h1
    push_cast; linarith
  have hJ_hi : ∀ k, R < ((J k : ℤ) + 1 : ℝ) * S.Δx k := by
    intro k
    have h1 : (R + 1) / S.Δx k ≤ (J k : ℝ) := by
      have := Nat.le_ceil ((R + 1) / S.Δx k)
      dsimp [J]; push_cast; linarith
    have h2 : R + 1 ≤ (J k : ℝ) * S.Δx k := (div_le_iff₀ (S.hΔx_pos k)).mp h1
    push_cast; nlinarith [S.hΔx_pos k]
  have hN_hi : ∀ k, T ≤ ((N k : ℕ) : ℝ) * S.Δt k := by
    intro k
    have h1 : (T + 1) / S.Δt k ≤ (N k : ℝ) := by
      have := Nat.le_ceil ((T + 1) / S.Δt k)
      dsimp [N]; push_cast; linarith
    have h2 : T + 1 ≤ (N k : ℝ) * S.Δt k := (div_le_iff₀ (S.hΔt_pos k)).mp h1
    linarith
  have hJ_len : ∃ Bx : ℝ, ∀ k, (2 * (J k : ℝ) + 1) * S.Δx k ≤ Bx := by
    obtain ⟨Bx_step, hBx_step⟩ := S.tendsto_Δx.isBoundedUnder_le
    -- Actually `S.Δx k` is bounded above because `Tendsto S.Δx atTop (nhds 0)`
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp S.tendsto_Δx 1 one_pos
    let M_dx : ℝ := Finset.sup' (Finset.range (K₀ + 1)) (by simp) S.Δx ⊔ 1
    have hM_dx : ∀ k, S.Δx k ≤ M_dx := by
      intro k
      by_cases hk : k ≤ K₀
      · exact le_trans (Finset.le_sup' S.Δx (Finset.mem_range.mpr (by omega))) (le_max_left _ _)
      · have h1 : S.Δx k < 1 := by
          simpa [Real.dist_eq, sub_zero, abs_of_pos (S.hΔx_pos k)] using hK₀ k (by omega)
        exact le_trans h1.le (le_max_right _ _)
    refine ⟨2 * (R + 1) + 5 * M_dx, fun k => ?_⟩
    have h_ceil : (Nat.ceil ((R + 1) / S.Δx k) : ℝ) < (R + 1) / S.Δx k + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) (S.hΔx_pos k).le)
    have hJk : (J k : ℝ) ≤ (R + 1) / S.Δx k + 2 := by
      dsimp [J]; push_cast; linarith
    calc (2 * (J k : ℝ) + 1) * S.Δx k
        ≤ (2 * ((R + 1) / S.Δx k + 2) + 1) * S.Δx k := by
          gcongr; exact (S.hΔx_pos k).le
      _ = 2 * (R + 1) + 5 * S.Δx k := by field_simp [(S.hΔx_pos k).ne']; ring
      _ ≤ 2 * (R + 1) + 5 * M_dx := by gcongr; exact hM_dx k
  have hN_len : ∃ Bt : ℝ, ∀ k, ((N k : ℕ) : ℝ) * S.Δt k ≤ Bt := by
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp S.tendsto_Δt 1 one_pos
    let M_dt : ℝ := Finset.sup' (Finset.range (K₀ + 1)) (by simp) S.Δt ⊔ 1
    have hM_dt : ∀ k, S.Δt k ≤ M_dt := by
      intro k
      by_cases hk : k ≤ K₀
      · exact le_trans (Finset.le_sup' S.Δt (Finset.mem_range.mpr (by omega))) (le_max_left _ _)
      · have h1 : S.Δt k < 1 := by
          simpa [Real.dist_eq, sub_zero, abs_of_pos (S.hΔt_pos k)] using hK₀ k (by omega)
        exact le_trans h1.le (le_max_right _ _)
    refine ⟨(T + 1) + 2 * M_dt, fun k => ?_⟩
    have h_ceil : (Nat.ceil ((T + 1) / S.Δt k) : ℝ) < (T + 1) / S.Δt k + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) (S.hΔt_pos k).le)
    have hNk : (N k : ℝ) ≤ (T + 1) / S.Δt k + 2 := by
      dsimp [N]; push_cast; linarith
    calc (N k : ℝ) * S.Δt k
        ≤ ((T + 1) / S.Δt k + 2) * S.Δt k := by gcongr; exact (S.hΔt_pos k).le
      _ = (T + 1) + 2 * S.Δt k := by field_simp [(S.hΔt_pos k).ne']
      _ ≤ (T + 1) + 2 * M_dt := by gcongr; exact hM_dt k
  have hN1_len : ∃ Bt : ℝ, ∀ k, ((N k + 1 : ℕ) : ℝ) * S.Δt k ≤ Bt := by
    obtain ⟨Bt, hBt⟩ := hN_len
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp S.tendsto_Δt 1 one_pos
    let M_dt : ℝ := Finset.sup' (Finset.range (K₀ + 1)) (by simp) S.Δt ⊔ 1
    have hM_dt : ∀ k, S.Δt k ≤ M_dt := by
      intro k
      by_cases hk : k ≤ K₀
      · exact le_trans (Finset.le_sup' S.Δt (Finset.mem_range.mpr (by omega))) (le_max_left _ _)
      · have h1 : S.Δt k < 1 := by
          simpa [Real.dist_eq, sub_zero, abs_of_pos (S.hΔt_pos k)] using hK₀ k (by omega)
        exact le_trans h1.le (le_max_right _ _)
    refine ⟨Bt + M_dt, fun k => ?_⟩
    push_cast
    calc ((N k : ℝ) + 1) * S.Δt k = (N k : ℝ) * S.Δt k + S.Δt k := by ring
      _ ≤ Bt + M_dt := add_le_add (hBt k) (hM_dt k)
  -- Discrete identity `I₀ k + I_t k + I_x k = 0`
  let I₀ : ℕ → ℝ := fun k => ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
    S.U k j 0 * φ.val ((j : ℝ) * S.Δx k, 0) * S.Δx k
  let I_t : ℕ → ℝ := fun k => ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
    ∑ n ∈ Finset.Ico 1 (N k + 1),
      S.U k j n * (φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
        φ.val ((j : ℝ) * S.Δx k, ((n - 1 : ℕ) : ℝ) * S.Δt k)) * S.Δx k
  let I_x : ℕ → ℝ := fun k => ∑ n ∈ Finset.range (N k + 1),
    ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
      S.F (S.U k j n, S.U k (j + 1) n) *
        (φ.val (((j + 1 : ℤ) : ℝ) * S.Δx k, (n : ℝ) * S.Δt k) -
          φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k)) * S.Δt k
  have h_disc : ∀ k, I₀ k + I_t k + I_x k = 0 := by
    intro k
    let ψ : ℤ → ℕ → ℝ := fun j n => φ.val ((j : ℝ) * S.Δx k, (n : ℝ) * S.Δt k)
    have hψ_N : ∀ j : ℤ, ψ j (N k) = 0 := fun j =>
      (φ.support_subset _ _ (Or.inr (hN_hi k))).1
    have hψ_neg : ∀ n : ℕ, ψ (-(J k : ℤ)) n = 0 := fun n => by
      have h1 : ((-(J k : ℤ) : ℤ) : ℝ) * S.Δx k ≤ -R := by simpa using hJ_lo k
      exact (φ.support_subset _ _ (Or.inl (le_trans (by linarith) (neg_le_abs _)))).1
    have hψ_pos : ∀ n : ℕ, ψ (J k : ℤ) n = 0 := fun n => by
      have h1 : R ≤ ((J k : ℤ) : ℝ) * S.Δx k := by
        have h_ceil : (R + 1) / S.Δx k ≤ (J k : ℝ) := by
          have := Nat.le_ceil ((R + 1) / S.Δx k)
          dsimp [J]; push_cast; linarith
        have h2 : R + 1 ≤ (J k : ℝ) * S.Δx k := (div_le_iff₀ (S.hΔx_pos k)).mp h_ceil
        have h2' : R + 1 ≤ ((J k : ℤ) : ℝ) * S.Δx k := by exact_mod_cast h2
        linarith
      exact (φ.support_subset _ _ (Or.inl (le_trans h1 (le_abs_self _)))).1
    have hψ_pos1 : ∀ n : ℕ, ψ ((J k : ℤ) + 1) n = 0 := fun n => by
      have h1 : R ≤ (((J k : ℤ) + 1 : ℤ) : ℝ) * S.Δx k := by
        simpa [Int.cast_add, Int.cast_one] using (hJ_hi k).le
      exact (φ.support_subset _ _ (Or.inl (le_trans h1 (le_abs_self _)))).1
    have h_time : (∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
        ∑ n ∈ Finset.range (N k + 1), (S.U k j (n + 1) - S.U k j n) * ψ j n * S.Δx k) =
        -(I₀ k + I_t k) := by
      have h_each : ∀ j : ℤ,
          (∑ n ∈ Finset.range (N k + 1), (S.U k j (n + 1) - S.U k j n) * ψ j n * S.Δx k) =
          -(S.U k j 0 * ψ j 0 * S.Δx k) -
          ∑ n ∈ Finset.Ico 1 (N k + 1), S.U k j n * (ψ j n - ψ j (n - 1)) * S.Δx k := by
        intro j
        have h1 : (∑ n ∈ Finset.range (N k + 1), (S.U k j (n + 1) - S.U k j n) * ψ j n * S.Δx k) =
            (∑ n ∈ Finset.range (N k + 1), (S.U k j (n + 1) - S.U k j n) * ψ j n) * S.Δx k := by
          rw [Finset.sum_mul]
        rw [h1, sum_by_parts_time (S.U k j) (ψ j) (N k) (hψ_N j)]
        rw [sub_mul, neg_mul, Finset.sum_mul]
      simp_rw [h_each, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      dsimp [I₀, I_t, ψ]
      rw [neg_add]
      refine congr_arg₂ (· - ·) ?_ ?_
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Nat.cast_zero, zero_mul, mul_comm]
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => ?_
        simp only [mul_comm]
    have h_space : (∑ n ∈ Finset.range (N k + 1),
        ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
          (S.F (S.U k j n, S.U k (j + 1) n) - S.F (S.U k (j - 1) n, S.U k j n)) * ψ j n * S.Δt k) =
        -I_x k := by
      have h_each : ∀ n : ℕ,
          (∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
            (S.F (S.U k j n, S.U k (j + 1) n) - S.F (S.U k (j - 1) n, S.U k j n)) * ψ j n * S.Δt k) =
          - ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
              S.F (S.U k j n, S.U k (j + 1) n) * (ψ (j + 1) n - ψ j n) * S.Δt k := by
        intro n
        have h1 : (∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
            (S.F (S.U k j n, S.U k (j + 1) n) - S.F (S.U k (j - 1) n, S.U k j n)) * ψ j n * S.Δt k) =
            (∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
              (S.F (S.U k j n, S.U k (j + 1) n) - S.F (S.U k (j - 1) n, S.U k j n)) * ψ j n) * S.Δt k := by
          rw [Finset.sum_mul]
        have h_shift_j : (∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
              (S.F (S.U k j n, S.U k (j + 1) n) - S.F (S.U k (j - 1) n, S.U k j n)) * ψ j n) =
            ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
              (S.F (S.U k j n, S.U k (j + 1) n) - S.F (S.U k (j - 1) n, S.U k ((j - 1) + 1) n)) * ψ j n := by
          refine Finset.sum_congr rfl fun j _ => ?_
          ring_nf
        rw [h1, h_shift_j, sum_by_parts_space (fun j => S.F (S.U k j n, S.U k (j + 1) n))
          (fun j => ψ j n) (J k) (hψ_neg n) (hψ_pos n)]
        have h_top : (∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
            S.F (S.U k j n, S.U k (j + 1) n) * (ψ (j + 1) n - ψ j n)) =
            ∑ j ∈ Finset.Icc (-(J k : ℤ)) ((J k : ℤ) - 1),
              S.F (S.U k j n, S.U k (j + 1) n) * (ψ (j + 1) n - ψ j n) := by
          have h_ins : Finset.Icc (-(J k : ℤ)) (J k : ℤ) =
              insert (J k : ℤ) (Finset.Icc (-(J k : ℤ)) ((J k : ℤ) - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h_ins, Finset.sum_insert (by simp), hψ_pos1 n, hψ_pos n, sub_self, mul_zero, zero_add]
        rw [← h_top, neg_mul, Finset.sum_mul]
      simp_rw [h_each, Finset.sum_neg_distrib]
      rfl
    have h_sum_zero : (∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
        ∑ n ∈ Finset.range (N k + 1), (S.U k j (n + 1) - S.U k j n) * ψ j n * S.Δx k) +
      (∑ n ∈ Finset.range (N k + 1),
        ∑ j ∈ Finset.Icc (-(J k : ℤ)) (J k : ℤ),
          (S.F (S.U k j n, S.U k (j + 1) n) - S.F (S.U k (j - 1) n, S.U k j n)) * ψ j n * S.Δt k) = 0 := by
      rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h_upd := S.conservative_update k j n
      have hdx_ne : S.Δx k ≠ 0 := (S.hΔx_pos k).ne'
      calc (S.U k j (n + 1) - S.U k j n) * ψ j n * S.Δx k +
            (S.F (S.U k j n, S.U k (j + 1) n) - S.F (S.U k (j - 1) n, S.U k j n)) * ψ j n * S.Δt k
          = (- (S.Δt k / S.Δx k) * (S.F (S.U k j n, S.U k (j + 1) n) - S.F (S.U k (j - 1) n, S.U k j n))) *
              ψ j n * S.Δx k +
            (S.F (S.U k j n, S.U k (j + 1) n) - S.F (S.U k (j - 1) n, S.U k j n)) * ψ j n * S.Δt k := by
            rw [h_upd]; ring
        _ = 0 := by field_simp; ring
    rw [h_time, h_space] at h_sum_zero
    linarith
  have h0_lim := tendsto_I0 f S φ u₀ hu₀_meas M hM_bound hu₀_ae J hJ_lo hJ_hi hJ_len
  have ht_lim := tendsto_It f S φ uPos huPos_meas M hM_bound huPos_bd huPos_ae J N hJ_lo hJ_hi hN_hi hJ_len hN_len
  have hx_lim := tendsto_Ix f S φ uPos huPos_meas M hM_bound huPos_bd huPos_ae J N hJ_lo hJ_hi hN_hi hJ_len hN1_len
  have h_sum_lim : Tendsto (fun k => I₀ k + I_t k + I_x k) atTop
      (nhds ((∫ x : ℝ, u₀ x * φ.val (x, 0)) +
        (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, uPos (x, t) * φ.dt (x, t)) +
        (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, f (uPos (x, t)) * φ.dx (x, t)))) :=
    (h0_lim.add ht_lim).add hx_lim
  have h_zero_lim : (∫ x : ℝ, u₀ x * φ.val (x, 0)) +
      (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, uPos (x, t) * φ.dt (x, t)) +
      (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, f (uPos (x, t)) * φ.dx (x, t)) = 0 :=
    tendsto_nhds_unique h_sum_lim (by simp [h_disc])
  -- Combine `∫ uPos * φ.dt` and `∫ f (uPos) * φ.dx` into `∫ (u * φ.dt + f (u) * φ.dx)`
  have h_weak_eq : (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (u (x, t) * φ.dt (x, t) + f (u (x, t)) * φ.dx (x, t))) =
      (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, uPos (x, t) * φ.dt (x, t)) +
      (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, f (uPos (x, t)) * φ.dx (x, t)) := by
    let K : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) T
    have hK_cp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_m : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_cp.measure_lt_top⟩
    have h_f_cont : Continuous f := by
      have : f = fun y => S.F (y, y) := funext fun y => (S.consistent y).symm
      rw [this]
      exact S.continuous_F.comp (continuous_id.prodMk continuous_id)
    let Q : Set (ℝ × ℝ) := Set.Icc (-M) M ×ˢ Set.Icc (-M) M
    have hneQ : Q.Nonempty := ⟨(0, 0), ⟨⟨by linarith, hM_nonneg⟩, ⟨by linarith, hM_nonneg⟩⟩⟩
    obtain ⟨CF, hCF_nonneg, hCF_bd⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Q, |S.F q| ≤ C := by
      obtain ⟨q₀, _, hq₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hneQ S.continuous_F.abs.continuousOn
      exact ⟨max |S.F q₀| 0, le_max_right _ _, fun q hq => le_trans (hq₀ hq) (le_max_left _ _)⟩
    have h0K : ((0 : ℝ), (0 : ℝ)) ∈ K := ⟨⟨by linarith, hR.le⟩, ⟨le_rfl, hT.le⟩⟩
    obtain ⟨Cdt, hCdt_nonneg, hCdt_bd⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, |φ.dt p| ≤ C := by
      obtain ⟨p₀, _, hp₀⟩ := hK_cp.exists_isMaxOn ⟨(0, 0), h0K⟩ φ.continuous_dt.abs.continuousOn
      exact ⟨max |φ.dt p₀| 0, le_max_right _ _, fun p hp => le_trans (hp₀ hp) (le_max_left _ _)⟩
    obtain ⟨Cdx, hCdx_nonneg, hCdx_bd⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, |φ.dx p| ≤ C := by
      obtain ⟨p₀, _, hp₀⟩ := hK_cp.exists_isMaxOn ⟨(0, 0), h0K⟩ φ.continuous_dx.abs.continuousOn
      exact ⟨max |φ.dx p₀| 0, le_max_right _ _, fun p hp => le_trans (hp₀ hp) (le_max_left _ _)⟩
    have hint1 : IntegrableOn (fun p => uPos p * φ.dt p) K volume :=
      ⟨(huPos_meas.mul φ.continuous_dt.aestronglyMeasurable).restrict,
        HasFiniteIntegral.of_bounded (by
          filter_upwards [ae_restrict_of_ae huPos_bd, ae_restrict_mem hK_m] with p hup hpK
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul hup (hCdt_bd p hpK) (abs_nonneg _) hM_nonneg)⟩
    have hint2 : IntegrableOn (fun p => f (uPos p) * φ.dx p) K volume :=
      ⟨((h_f_cont.comp_aestronglyMeasurable huPos_meas).mul φ.continuous_dx.aestronglyMeasurable).restrict,
        HasFiniteIntegral.of_bounded (by
          filter_upwards [ae_restrict_of_ae huPos_bd, ae_restrict_mem hK_m] with p hup hpK
          rw [Real.norm_eq_abs, abs_mul, ← S.consistent (uPos p)]
          exact mul_le_mul (hCF_bd _ ⟨abs_le.mp hup, abs_le.mp hup⟩) (hCdx_bd p hpK)
            (abs_nonneg _) hCF_nonneg)⟩
    have h_split_prod : ∀ g : ℝ × ℝ → ℝ, (∀ x t, (R ≤ |x| ∨ T ≤ t) → g (x, t) = 0) →
        IntegrableOn g K volume →
        (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, g (x, t)) = ∫ p in K, g p := by
      intro g hg_supp hg_int
      have h_in : ∀ t : ℝ, (∫ x : ℝ, g (x, t)) = ∫ x in Set.Icc (-R) R, g (x, t) := by
        intro t
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
        have hRx : R ≤ |x| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with hx | hx
          · exact le_trans (by linarith) (neg_le_abs x)
          · exact le_trans (by linarith) (le_abs_self x)
        exact hg_supp x t (Or.inl hRx)
      have h_out : (∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Icc (-R) R, g (x, t)) =
          ∫ t in Set.Ioc (0 : ℝ) T, ∫ x in Set.Icc (-R) R, g (x, t) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
        congr 1; ext t
        by_cases ht : t ∈ Set.Ioc (0 : ℝ) T
        · simp [ht, Set.Ioc_subset_Ioi_self ht]
        · by_cases ht0 : 0 < t
          · have hTt : T ≤ t := by simp only [Set.mem_Ioc, not_and, not_le] at ht; exact (ht ht0).le
            have h0 : (fun x => g (x, t)) = 0 := funext fun x => hg_supp x t (Or.inr hTt)
            simp [ht, h0]
          · have h_not_oi : t ∉ Set.Ioi (0 : ℝ) := ht0
            simp [ht, h_not_oi]
      have hg_int' : Integrable g
          ((volume.restrict (Set.Icc (-R) R)).prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [show (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, g (x, t)) =
          ∫ t in Set.Ioc (0 : ℝ) T, ∫ x in Set.Icc (-R) R, g (x, t) by
        rw [← h_out]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ => h_in t]
      rw [integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (integral_prod_symm _ hg_int').symm
    have h_lhs_pos : (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (u (x, t) * φ.dt (x, t) + f (u (x, t)) * φ.dx (x, t))) =
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (uPos (x, t) * φ.dt (x, t) + f (uPos (x, t)) * φ.dx (x, t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [Set.mem_Ioi] at ht
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [uPos, Set.indicator_of_mem (show ((x, t) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 0 < p.2} from ht)]
    rw [h_lhs_pos]
    rw [h_split_prod (fun p => uPos p * φ.dt p + f (uPos p) * φ.dx p)
      (fun x t h => by simp [(φ.support_subset x t h).2.1, (φ.support_subset x t h).2.2])
      (hint1.add hint2)]
    rw [h_split_prod (fun p => uPos p * φ.dt p)
      (fun x t h => by simp [(φ.support_subset x t h).2.2]) hint1]
    rw [h_split_prod (fun p => f (uPos p) * φ.dx p)
      (fun x t h => by simp [(φ.support_subset x t h).2.1]) hint2]
    exact integral_add hint1 hint2
  linarith

end MainTheorem

end LaxWendroff
