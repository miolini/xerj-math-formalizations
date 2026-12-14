module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Liénard's Theorem

We formalize the energy-dissipation framework and qualitative phase-plane theorems
for the **Liénard equation**
`x''(t) + f(x(t)) * x'(t) + g(x(t)) = 0`
and its equivalent first-order **Liénard system**
`x'(t) = y(t) - F(x(t))`, `y'(t) = -g(x(t))`,
where `F(x) = ∫ s in 0..x, f s` and `G(x) = ∫ s in 0..x, g s`.

Main results:
1. `lienard_ode_iff_system`: Equivalence between the second-order Liénard ODE and the
   first-order Liénard system.
2. `lienard_energy_hasDerivAt`: Exact derivative of the Liénard energy
   `E(x, y) = (1/2) * y^2 + G(x)` along trajectories: `E'(t) = -g(x(t)) * F(x(t))`.
3. `lienard_energy_antitone_on`: Monotonicity of `E` on intervals where `g(x(t)) * F(x(t)) ≥ 0`.
4. `lienard_bounded_of_dissipative`: Global forward boundedness when `g * F ≥ 0` everywhere
   and `G(x) → +∞` as `|x| → ∞`.
5. `lienard_no_spiral_to_zero`: Repelling inner neighborhood around `(0, 0)` when
   `g(x) * F(x) ≤ 0` on `(-a, a)`: no nontrivial trajectory converges to `(0, 0)`.
6. `lienard_strip_exit_and_energy_gain`: Quantitative transit-time and energy-gain bound
   across the strip `|x| ≤ a` when `|y|` is large.
-/

public section

namespace LienardTheorem

open MeasureTheory intervalIntegral Filter Topology

/-- Antiderivative `F(x) = ∫ s in (0 : ℝ)..x, f s`. -/
noncomputable def antideriv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, f s

lemma hasDerivAt_antideriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (antideriv f) (f x) x :=
  integral_hasDerivAt_right (hf.intervalIntegrable 0 x) (hf.stronglyMeasurableAtFilter _ _)
    hf.continuousAt

/-- Liénard energy `E(x, y) = (1/2) * y^2 + ∫ s in 0..x, g s`. -/
noncomputable def lienardEnergy (g : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * y ^ 2 + antideriv g x

/-- First-order Liénard system on `ℝ`:
`x'(t) = y(t) - F(x(t))` and `y'(t) = -g(x(t))` where `F = antideriv f`. -/
def IsLienardSystem (f g x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (y t - antideriv f (x t)) t ∧ HasDerivAt y (-g (x t)) t

/-- Second-order Liénard ODE on `ℝ`:
`x''(t) + f(x(t)) * x'(t) + g(x(t)) = 0`. -/
def IsLienardODE (f g x : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, ∀ t : ℝ,
    HasDerivAt x (v t) t ∧ HasDerivAt v (-f (x t) * v t - g (x t)) t

/-- Equivalence between the second-order Liénard ODE `x'' + f(x) x' + g(x) = 0`
and the first-order Liénard system `x' = y - F(x), y' = -g(x)`. -/
theorem lienard_ode_iff_system {f g x : ℝ → ℝ} (hf : Continuous f) :
    IsLienardODE f g x ↔ ∃ y : ℝ → ℝ, IsLienardSystem f g x y := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun t => v t + antideriv f (x t), fun t => ?_⟩
    obtain ⟨hxt, hvt⟩ := hv t
    have hFt : HasDerivAt (fun s => antideriv f (x s)) (f (x t) * v t) t :=
      (hasDerivAt_antideriv hf (x t)).comp t hxt
    refine ⟨?_, ?_⟩
    · simpa [add_sub_cancel_right] using hxt
    · convert hvt.add hFt using 1
      ring
  · rintro ⟨y, hy⟩
    refine ⟨fun t => y t - antideriv f (x t), fun t => ?_⟩
    obtain ⟨hxt, hyt⟩ := hy t
    have hFt : HasDerivAt (fun s => antideriv f (x s)) (f (x t) * (y t - antideriv f (x t))) t :=
      (hasDerivAt_antideriv hf (x t)).comp t hxt
    refine ⟨hxt, ?_⟩
    convert hyt.sub hFt using 1
    ring

/-- **Energy dissipation identity**: along any solution `(x, y)` of the Liénard system,
`d/dt E(x(t), y(t)) = -g(x(t)) * F(x(t))`. -/
theorem lienard_energy_hasDerivAt {f g x y : ℝ → ℝ} (hg : Continuous g)
    (hsys : IsLienardSystem f g x y) (t : ℝ) :
    HasDerivAt (fun s => lienardEnergy g (x s) (y s)) (-g (x t) * antideriv f (x t)) t := by
  obtain ⟨hxt, hyt⟩ := hsys t
  have hy2 : HasDerivAt (fun s => (1 / 2 : ℝ) * (y s) ^ 2) (y t * (-g (x t))) t := by
    have hp := hyt.pow 2
    have hsm := hp.const_mul (1 / 2 : ℝ)
    exact hsm.congr_deriv (by ring)
  have hG : HasDerivAt (fun s => antideriv g (x s)) (g (x t) * (y t - antideriv f (x t))) t :=
    (hasDerivAt_antideriv hg (x t)).comp t hxt
  exact (hy2.add hG).congr_deriv (by ring)

/-- If `g(x(t)) * F(x(t)) ≥ 0` on `[t₁, t₂]`, then `E(x(t₂), y(t₂)) ≤ E(x(t₁), y(t₁))`. -/
theorem lienard_energy_antitone_on {f g x y : ℝ → ℝ} (hg : Continuous g)
    (hsys : IsLienardSystem f g x y) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hnonneg : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ g (x t) * antideriv f (x t)) :
    lienardEnergy g (x t₂) (y t₂) ≤ lienardEnergy g (x t₁) (y t₁) := by
  have hant : AntitoneOn (fun t => lienardEnergy g (x t) (y t)) (Set.Icc t₁ t₂) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂)
    · exact fun t _ => (lienard_energy_hasDerivAt hg hsys t).continuousAt.continuousWithinAt
    · intro t ht_int
      have ht_cc : t ∈ Set.Icc t₁ t₂ := interior_subset ht_int
      exact (lienard_energy_hasDerivAt hg hsys t).hasDerivWithinAt
    · intro t ht_int
      have ht_cc : t ∈ Set.Icc t₁ t₂ := interior_subset ht_int
      have h0 := hnonneg t ht_cc
      linarith
  exact hant (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht

/-- **Global boundedness of dissipative Liénard trajectories**:
if `g(x) * F(x) ≥ 0` for all `x`, `G(x) ≥ 0` for all `x`, and `G(x) → +∞` as `|x| → ∞`,
then every solution `(x, y)` is bounded on `[0, ∞)`. -/
theorem lienard_bounded_of_dissipative {f g x y : ℝ → ℝ} (hg : Continuous g)
    (hsys : IsLienardSystem f g x y)
    (hdiss : ∀ u : ℝ, 0 ≤ g u * antideriv f u)
    (hG_nonneg : ∀ u : ℝ, 0 ≤ antideriv g u)
    (hG_coercive : Tendsto (fun u => antideriv g u) (cocompact ℝ) atTop) :
    ∃ R : ℝ, ∀ t : ℝ, 0 ≤ t → |x t| ≤ R ∧ |y t| ≤ R := by
  let E₀ := lienardEnergy g (x 0) (y 0)
  have hE_le : ∀ t ≥ 0, lienardEnergy g (x t) (y t) ≤ E₀ := fun t ht =>
    lienard_energy_antitone_on hg hsys ht (fun s _ => hdiss (x s))
  -- From `hG_coercive`, there is `Rx ≥ 0` such that `|u| > Rx → antideriv g u > E₀`
  have hcoerc_ev : ∀ᶠ u in cocompact ℝ, E₀ < antideriv g u :=
    hG_coercive.eventually_gt_atTop E₀
  rw [Filter.eventually_iff, Filter.mem_cocompact] at hcoerc_ev
  obtain ⟨K, hK_cpt, hK_sub⟩ := hcoerc_ev
  obtain ⟨Rx, hRx⟩ := hK_cpt.bddAbove
  obtain ⟨Lx, hLx⟩ := hK_cpt.bddBelow
  let Mx := max Rx (-Lx)
  let My := Real.sqrt (2 * max E₀ 0)
  refine ⟨max Mx My, fun t ht => ?_⟩
  have hEt := hE_le t ht
  have hG_le : antideriv g (x t) ≤ E₀ := by
    have hy2 : 0 ≤ (1 / 2 : ℝ) * (y t) ^ 2 := by positivity
    dsimp only [lienardEnergy] at hEt
    linarith
  have hx_mem_K : x t ∈ K := by
    by_contra hnot
    exact absurd (hK_sub hnot) (not_lt.mpr hG_le)
  have hx_le : |x t| ≤ Mx := by
    rw [abs_le]
    constructor
    · exact le_trans (neg_le.mpr (le_max_right Rx (-Lx))) (hLx hx_mem_K)
    · exact (hRx hx_mem_K).trans (le_max_left Rx (-Lx))
  have hy_le : |y t| ≤ My := by
    have hy2 : (y t) ^ 2 ≤ 2 * max E₀ 0 := by
      have hGt := hG_nonneg (x t)
      dsimp only [lienardEnergy] at hEt
      have : (1 / 2 : ℝ) * (y t) ^ 2 ≤ E₀ := by linarith
      have : (y t) ^ 2 ≤ 2 * E₀ := by linarith
      linarith [le_max_left E₀ 0]
    have hsq : |y t| ^ 2 ≤ My ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by positivity)]
      exact hy2
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  exact ⟨hx_le.trans (le_max_left _ _), hy_le.trans (le_max_right _ _)⟩

/-- **Liénard inner repelling region (no spiral to `(0, 0)`)**:
if `g(u) * F(u) ≤ 0` for `|u| < a` (`a > 0`), `G(u) > 0` for `u ≠ 0`,
`G(u) ≥ E_a > 0` for `|u| ≥ a`, and `(x(0), y(0)) ≠ (0, 0)`, then
`E(x(t), y(t)) ≥ min (E(x(0), y(0))) E_a > 0` for all `t ≥ 0`, so `(x(t), y(t))`
cannot converge to `(0, 0)` as `t → ∞`. -/
theorem lienard_no_spiral_to_zero {f g x y : ℝ → ℝ} (hg : Continuous g)
    (hsys : IsLienardSystem f g x y)
    {a E_a : ℝ} (_ha : 0 < a) (hEa : 0 < E_a)
    (h_inner : ∀ u : ℝ, |u| < a → g u * antideriv f u ≤ 0)
    (hG_pos : ∀ u : ℝ, u ≠ 0 → 0 < antideriv g u)
    (hG_outer : ∀ u : ℝ, a ≤ |u| → E_a ≤ antideriv g u)
    (hne0 : x 0 ≠ 0 ∨ y 0 ≠ 0) :
    (∀ t : ℝ, 0 ≤ t → min (lienardEnergy g (x 0) (y 0)) E_a ≤ lienardEnergy g (x t) (y t)) ∧
      ¬ Tendsto (fun t => (x t, y t)) atTop (nhds (0, 0)) := by
  let E : ℝ → ℝ := fun t => lienardEnergy g (x t) (y t)
  have hE_cont : Continuous E :=
    continuous_iff_continuousAt.mpr fun t => (lienard_energy_hasDerivAt hg hsys t).continuousAt
  have hE0_pos : 0 < E 0 := by
    dsimp only [E, lienardEnergy]
    rcases hne0 with hx0 | hy0
    · have := hG_pos (x 0) hx0
      have hy2 : 0 ≤ (1 / 2 : ℝ) * (y 0) ^ 2 := by positivity
      linarith
    · have hy2 : 0 < (1 / 2 : ℝ) * (y 0) ^ 2 := by positivity
      have hG0 : 0 ≤ antideriv g (x 0) := by
        by_cases hx0 : x 0 = 0
        · rw [hx0]; simp [antideriv]
        · exact (hG_pos (x 0) hx0).le
      linarith
  let c : ℝ := min (E 0) E_a
  have hc_pos : 0 < c := lt_min hE0_pos hEa
  have hc_le : ∀ t ≥ 0, c ≤ E t := by
    intro t₁ ht₁
    by_contra hlt
    push Not at hlt
    let S : Set ℝ := {s ∈ Set.Icc 0 t₁ | c ≤ E s}
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht₁⟩, min_le_left _ _⟩
    have hS_bdd : BddAbove S := ⟨t₁, fun s hs => hs.1.2⟩
    let t₀ := sSup S
    have ht₀_mem : t₀ ∈ Set.Icc 0 t₁ := by
      refine ⟨le_csSup hS_bdd ⟨⟨le_rfl, ht₁⟩, min_le_left _ _⟩, csSup_le hS_ne (fun s hs => hs.1.2)⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const hE_cont)
    have ht₀_S : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₀_lt : t₀ < t₁ := by
      rcases eq_or_lt_of_le ht₀_mem.2 with heq | hlt'
      · exfalso
        have : c ≤ E t₁ := heq ▸ ht₀_S.2
        linarith
      · exact hlt'
    have hE_inc : E t₀ ≤ E t₁ := by
      have hmon : MonotoneOn E (Set.Icc t₀ t₁) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁)
        · exact fun s _ => (lienard_energy_hasDerivAt hg hsys s).continuousAt.continuousWithinAt
        · intro s _
          exact (lienard_energy_hasDerivAt hg hsys s).hasDerivWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hs_gt : t₀ < s := hs.1
          have hs_le : s ≤ t₁ := hs.2.le
          have hEs_lt : E s < c := by
            by_contra hge
            have hs_S : s ∈ S := ⟨⟨ht₀_mem.1.trans hs_gt.le, hs_le⟩, not_lt.mp hge⟩
            exact absurd (le_csSup hS_bdd hs_S) (not_le.mpr hs_gt)
          have hEs_Ea : E s < E_a := hEs_lt.trans_le (min_le_right _ _)
          have hxs : |x s| < a := by
            by_contra hge
            have hGs : E_a ≤ antideriv g (x s) := hG_outer (x s) (not_lt.mp hge)
            have hy2 : 0 ≤ (1 / 2 : ℝ) * (y s) ^ 2 := by positivity
            dsimp only [E, lienardEnergy] at hEs_Ea
            linarith
          have := h_inner (x s) hxs
          linarith
      exact hmon (Set.left_mem_Icc.mpr ht₀_lt.le) (Set.right_mem_Icc.mpr ht₀_lt.le) ht₀_lt.le
    linarith [ht₀_S.2]
  refine ⟨hc_le, ?_⟩
  intro htend
  have hE_tend : Tendsto E atTop (nhds 0) := by
    have hG0 : antideriv g 0 = 0 := by simp [antideriv]
    have hG_cont : Continuous (antideriv g) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_antideriv hg u).continuousAt
    have hcont : Continuous (fun p : ℝ × ℝ => (1 / 2 : ℝ) * p.2 ^ 2 + antideriv g p.1) :=
      (continuous_const.mul (continuous_snd.pow 2)).add (hG_cont.comp continuous_fst)
    simpa [E, lienardEnergy, hG0, Function.comp_def] using (hcont.tendsto (0, 0)).comp htend
  have hlim_ge : c ≤ 0 := ge_of_tendsto hE_tend (eventually_atTop.mpr ⟨(0 : ℝ), hc_le⟩)
  linarith

/-- **Quantitative strip transit and energy-gain bound**:
on any time interval `[t₁, t₂]` during which `|x(t)| ≤ a` and `y(t) ≥ Y₀ > M_F`
(where `M_F = sup_{|u| ≤ a} |F(u)|` and `M_gF = sup_{|u| ≤ a} |g(u) * F(u)|`),
the transit time satisfies `t₂ - t₁ ≤ 2 * a / (Y₀ - M_F)` and the energy gain satisfies
`|E(t₂) - E(t₁)| ≤ 2 * a * M_gF / (Y₀ - M_F)`. -/
theorem lienard_strip_transit_and_energy_gain {f g x y : ℝ → ℝ} (hg : Continuous g)
    (hsys : IsLienardSystem f g x y) {a Y₀ M_F M_gF : ℝ} (ha : 0 ≤ a)
    (hMF : ∀ u : ℝ, |u| ≤ a → |antideriv f u| ≤ M_F)
    (hMgF : ∀ u : ℝ, |u| ≤ a → |g u * antideriv f u| ≤ M_gF)
    (hY₀ : M_F < Y₀) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hx_strip : ∀ t ∈ Set.Icc t₁ t₂, |x t| ≤ a)
    (hy_large : ∀ t ∈ Set.Icc t₁ t₂, Y₀ ≤ y t) :
    t₂ - t₁ ≤ 2 * a / (Y₀ - M_F) ∧
      |lienardEnergy g (x t₂) (y t₂) - lienardEnergy g (x t₁) (y t₁)| ≤
        2 * a * M_gF / (Y₀ - M_F) := by
  have hx_deriv_lb : ∀ t ∈ Set.Ico t₁ t₂, Y₀ - M_F ≤ y t - antideriv f (x t) := by
    intro t ht_mem
    have ht_cc : t ∈ Set.Icc t₁ t₂ := ⟨ht_mem.1, ht_mem.2.le⟩
    have h1 := hy_large t ht_cc
    have h2 := (abs_le.mp (hMF (x t) (hx_strip t ht_cc))).2
    linarith
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp only [sub_self, abs_zero]
    have hM_nn : 0 ≤ M_gF := (abs_nonneg _).trans (hMgF (x t₁) (hx_strip t₁ ⟨le_rfl, le_rfl⟩))
    exact ⟨div_nonneg (by linarith) (by linarith), div_nonneg (by positivity) (by linarith)⟩
  · have hpos_den : 0 < Y₀ - M_F := sub_pos.mpr hY₀
    have hx_growth : (Y₀ - M_F) * (t₂ - t₁) ≤ x t₂ - x t₁ := by
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope x (fun t => y t - antideriv f (x t))
          hlt (fun t _ => (hsys t).1.continuousAt.continuousWithinAt)
          (fun t _ => (hsys t).1)
      have hlb := hx_deriv_lb c ⟨hc.1.le, hc.2⟩
      rw [hceq, le_div_iff₀ (sub_pos.mpr hlt)] at hlb
      exact hlb
    have hx_diff_le : x t₂ - x t₁ ≤ 2 * a := by
      have h1 := abs_le.mp (hx_strip t₁ ⟨le_rfl, hlt.le⟩)
      have h2 := abs_le.mp (hx_strip t₂ ⟨hlt.le, le_rfl⟩)
      linarith
    have ht_le : t₂ - t₁ ≤ 2 * a / (Y₀ - M_F) := by
      rw [le_div_iff₀ hpos_den, mul_comm]
      exact hx_growth.trans hx_diff_le
    have hE_gain : |lienardEnergy g (x t₂) (y t₂) - lienardEnergy g (x t₁) (y t₁)| ≤
        2 * a * M_gF / (Y₀ - M_F) := by
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun t => lienardEnergy g (x t) (y t))
          (fun t => -g (x t) * antideriv f (x t)) hlt
          (fun t _ => (lienard_energy_hasDerivAt hg hsys t).continuousAt.continuousWithinAt)
          (fun t _ => lienard_energy_hasDerivAt hg hsys t)
      have hbd : |(-g (x c) * antideriv f (x c))| ≤ M_gF := by
        simpa [neg_mul, abs_neg] using hMgF (x c) (hx_strip c ⟨hc.1.le, hc.2.le⟩)
      have hsub_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
      rw [hceq, abs_div, abs_of_pos hsub_pos, div_le_iff₀ hsub_pos] at hbd
      have hM_nn : 0 ≤ M_gF := (abs_nonneg _).trans (hMgF (x c) (hx_strip c ⟨hc.1.le, hc.2.le⟩))
      calc
        |lienardEnergy g (x t₂) (y t₂) - lienardEnergy g (x t₁) (y t₁)|
          ≤ M_gF * (t₂ - t₁) := hbd
        _ ≤ M_gF * (2 * a / (Y₀ - M_F)) := mul_le_mul_of_nonneg_left ht_le hM_nn
        _ = 2 * a * M_gF / (Y₀ - M_F) := by ring
    exact ⟨ht_le, hE_gain⟩

end LienardTheorem
