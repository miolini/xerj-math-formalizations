module

public import Mathlib

public section

/-!
# Fubini's theorem on differentiation

This file proves **Fubini's theorem on differentiation of series of monotone functions**
(`Q1841237`):

* `FubiniDifferentiation.fubini_differentiation`: for a sequence of functions
  `f : ℕ → ℝ → ℝ` that are monotone non-decreasing on `[a, b]` (`a < b`) with
  pointwise convergent sum `S x = ∑' n, f n x` on `[a, b]`, for Lebesgue-almost
  every `x ∈ [a, b]`, `S` and every `f n` are differentiable at `x`,
  `Summable (fun n => deriv (f n) x)`, and `deriv S x = ∑' n, deriv (f n) x`.
* `FubiniDifferentiation.fubini_differentiation_nonneg`: the variant assuming
  `0 ≤ f n a` and `Summable (fun n => f n b)` instead of pointwise summability on
  all of `[a, b]`.
* `FubiniDifferentiation.fubini_differentiation_monotone`: the variant for globally
  `Monotone` functions `f n : ℝ → ℝ`.
-/

namespace FubiniDifferentiation

open MeasureTheory Filter Topology

private lemma monotoneOn_ae_differentiableAt {a b : ℝ} {g : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Icc a b)) :
    ∀ᵐ x ∂volume.restrict (Set.Icc a b), DifferentiableAt ℝ g x := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hnot_ab : ∀ᵐ x : ℝ, x ∉ ({a, b} : Set ℝ) := by
    rw [ae_iff]
    simp only [not_not]
    exact (Set.toFinite ({a, b} : Set ℝ)).measure_zero volume
  filter_upwards [hg.ae_differentiableWithinAt_of_mem, hnot_ab] with x hx_diff hx_not hx_mem
  have hx_oo : x ∈ Set.Ioo a b := by
    refine ⟨lt_of_le_of_ne hx_mem.1 ?_, lt_of_le_of_ne hx_mem.2 ?_⟩
    · intro h
      exact hx_not (Or.inl h.symm)
    · intro h
      exact hx_not (Or.inr h)
  exact (hx_diff hx_mem).differentiableAt (Icc_mem_nhds hx_oo.1 hx_oo.2)

private lemma deriv_nonneg_of_monotoneOn {a b x : ℝ} (hx : x ∈ Set.Ioo a b) {g : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Icc a b)) (hd : DifferentiableAt ℝ g x) :
    0 ≤ deriv g x := by
  have hslope : Tendsto (slope g x) (𝓝[>] x) (𝓝 (deriv g x)) :=
    hd.hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono x fun _ hy => ne_of_gt (Set.mem_Ioi.mp hy))
  have hev : ∀ᶠ y in 𝓝[>] x, 0 ≤ slope g x y := by
    have hmem : Set.Ioo x b ∈ 𝓝[>] x := Ioo_mem_nhdsGT hx.2
    filter_upwards [hmem] with y hy
    have hgx : g x ≤ g y :=
      hg ⟨hx.1.le, hx.2.le⟩ ⟨(hx.1.trans hy.1).le, hy.2.le⟩ hy.1.le
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr hgx) (sub_pos.mpr hy.1).le
  exact ge_of_tendsto hslope hev

private lemma monotoneOn_tsum {ι : Type*} {a b : ℝ} {g : ι → ℝ → ℝ}
    (hg_mono : ∀ i, MonotoneOn (g i) (Set.Icc a b))
    (hg_sum : ∀ x ∈ Set.Icc a b, Summable (fun i => g i x)) :
    MonotoneOn (fun x => ∑' i, g i x) (Set.Icc a b) := by
  intro x hx y hy hxy
  exact (hg_sum x hx).tsum_le_tsum (fun i => hg_mono i hx hy hxy) (hg_sum y hy)

/-- **Fubini's theorem on differentiation** (`Q1841237`):
If `f : ℕ → ℝ → ℝ` is a sequence of functions monotone non-decreasing on `[a, b]` (`a < b`)
whose series `S x = ∑' n, f n x` converges pointwise on `[a, b]`, then for Lebesgue-almost
every `x ∈ [a, b]`, `S` and every `f n` are differentiable at `x`,
`Summable (fun n => deriv (f n) x)`, and `deriv S x = ∑' n, deriv (f n) x`. -/
theorem fubini_differentiation {a b : ℝ} (hab : a < b) {f : ℕ → ℝ → ℝ}
    (hf_mono : ∀ n, MonotoneOn (f n) (Set.Icc a b))
    (hf_sum : ∀ x ∈ Set.Icc a b, Summable (fun n => f n x)) :
    ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      DifferentiableAt ℝ (fun y => ∑' n, f n y) x ∧
      (∀ n, DifferentiableAt ℝ (f n) x) ∧
      Summable (fun n => deriv (f n) x) ∧
      deriv (fun y => ∑' n, f n y) x = ∑' n, deriv (f n) x := by
  let S : ℝ → ℝ := fun x => ∑' n, f n x
  let R : ℕ → ℝ → ℝ := fun N x => ∑' n, f (n + N) x
  have hS_mono : MonotoneOn S (Set.Icc a b) := monotoneOn_tsum hf_mono hf_sum
  have hR_sum : ∀ N x, x ∈ Set.Icc a b → Summable (fun n => f (n + N) x) :=
    fun N x hx => (summable_nat_add_iff N).mpr (hf_sum x hx)
  have hR_mono : ∀ N, MonotoneOn (R N) (Set.Icc a b) :=
    fun N => monotoneOn_tsum (fun n => hf_mono (n + N)) (fun x hx => hR_sum N x hx)
  have hS_split : ∀ N x, x ∈ Set.Icc a b →
      S x = (∑ n ∈ Finset.range N, f n x) + R N x :=
    fun N x hx => ((hf_sum x hx).sum_add_tsum_nat_add N).symm
  -- Choose an unbounded sequence `N : ℕ → ℕ` with `R (N k) b - R (N k) a ≤ (1 / 2) ^ k`
  have hR_diff_tendsto : Tendsto (fun M => R M b - R M a) atTop (𝓝 0) := by
    have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
    have hb : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
    have hdiff_sum : Summable (fun n => f n b - f n a) :=
      (hf_sum b hb).sub (hf_sum a ha)
    have htail : Tendsto (fun M => ∑' n, (f (n + M) b - f (n + M) a)) atTop (𝓝 0) := by
      have hsum_tend := hdiff_sum.hasSum.tendsto_sum_nat
      have hsub := tendsto_const_nhds (x := ∑' n, (f n b - f n a)) |>.sub hsum_tend
      rw [sub_self] at hsub
      refine hsub.congr fun M => ?_
      have h := hdiff_sum.sum_add_tsum_nat_add M
      linarith
    refine htail.congr fun M => ?_
    exact (hR_sum M b hb).tsum_sub (hR_sum M a ha)
  have hN_ex : ∀ k : ℕ, ∃ M : ℕ, k ≤ M ∧ R M b - R M a ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hev : ∀ᶠ M in atTop, R M b - R M a ≤ (1 / 2 : ℝ) ^ k :=
      hR_diff_tendsto.eventually (Iic_mem_nhds hpos)
    rw [eventually_atTop] at hev
    obtain ⟨M₀, hM₀⟩ := hev
    exact ⟨max k M₀, le_max_left k M₀, hM₀ _ (le_max_right k M₀)⟩
  let N : ℕ → ℕ := fun k => Classical.choose (hN_ex k)
  have hN_ge : ∀ k : ℕ, k ≤ N k := fun k => (Classical.choose_spec (hN_ex k)).1
  have hN_bd : ∀ k : ℕ, R (N k) b - R (N k) a ≤ (1 / 2 : ℝ) ^ k :=
    fun k => (Classical.choose_spec (hN_ex k)).2
  have hN_tendsto : Tendsto N atTop atTop :=
    tendsto_atTop_mono hN_ge tendsto_id
  -- Define `T x = ∑' k, (R (N k) x - R (N k) a)`, which is summable and monotone on `[a, b]`
  have hT_sum : ∀ x ∈ Set.Icc a b, Summable (fun k => R (N k) x - R (N k) a) := by
    intro x hx
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) summable_geometric_two
    · exact sub_nonneg.mpr (hR_mono (N k) ⟨le_rfl, hab.le⟩ hx hx.1)
    · have hle : R (N k) x ≤ R (N k) b := hR_mono (N k) hx ⟨hab.le, le_rfl⟩ hx.2
      exact (sub_le_sub_right hle _).trans (hN_bd k)
  let T : ℝ → ℝ := fun x => ∑' k, (R (N k) x - R (N k) a)
  have hT_mono : MonotoneOn T (Set.Icc a b) :=
    monotoneOn_tsum (fun k x hx y hy hxy => sub_le_sub_right (hR_mono (N k) hx hy hxy) _) hT_sum
  have hT_tail_mono : ∀ K : ℕ,
      MonotoneOn (fun x => T x - ∑ k ∈ Finset.range K, (R (N k) x - R (N k) a)) (Set.Icc a b) := by
    intro K
    have heq : Set.EqOn (fun x => T x - ∑ k ∈ Finset.range K, (R (N k) x - R (N k) a))
        (fun x => ∑' k, (R (N (k + K)) x - R (N (k + K)) a)) (Set.Icc a b) := by
      intro x hx
      have h := (hT_sum x hx).sum_add_tsum_nat_add K
      dsimp only [T]
      linarith
    refine (monotoneOn_tsum
      (fun k x hx y hy hxy => sub_le_sub_right (hR_mono (N (k + K)) hx hy hxy) (R (N (k + K)) a))
      (fun x hx => (summable_nat_add_iff K).mpr (hT_sum x hx))).congr heq.symm
  -- Combine almost-everywhere differentiability on `[a, b]`
  have hae_S : ∀ᵐ x ∂volume.restrict (Set.Icc a b), DifferentiableAt ℝ S x :=
    monotoneOn_ae_differentiableAt hS_mono
  have hae_f : ∀ᵐ x ∂volume.restrict (Set.Icc a b), ∀ n, DifferentiableAt ℝ (f n) x :=
    ae_all_iff.mpr fun n => monotoneOn_ae_differentiableAt (hf_mono n)
  have hae_RN : ∀ᵐ x ∂volume.restrict (Set.Icc a b), ∀ k, DifferentiableAt ℝ (R (N k)) x :=
    ae_all_iff.mpr fun k => monotoneOn_ae_differentiableAt (hR_mono (N k))
  have hae_T : ∀ᵐ x ∂volume.restrict (Set.Icc a b), DifferentiableAt ℝ T x :=
    monotoneOn_ae_differentiableAt hT_mono
  have hae_Ioo : ∀ᵐ x ∂volume.restrict (Set.Icc a b), x ∈ Set.Ioo a b := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hnot_ab : ∀ᵐ x : ℝ, x ∉ ({a, b} : Set ℝ) := by
      rw [ae_iff]
      simp only [not_not]
      exact (Set.toFinite ({a, b} : Set ℝ)).measure_zero volume
    filter_upwards [hnot_ab] with x hx_not hx_mem
    refine ⟨lt_of_le_of_ne hx_mem.1 ?_, lt_of_le_of_ne hx_mem.2 ?_⟩
    · intro h; exact hx_not (Or.inl h.symm)
    · intro h; exact hx_not (Or.inr h)
  filter_upwards [hae_S, hae_f, hae_RN, hae_T, hae_Ioo] with x hSx hfx hRNx hTx hx_oo
  have hf_nonneg : ∀ n, 0 ≤ deriv (f n) x :=
    fun n => deriv_nonneg_of_monotoneOn hx_oo (hf_mono n) (hfx n)
  have hRN_nonneg : ∀ k, 0 ≤ deriv (R (N k)) x :=
    fun k => deriv_nonneg_of_monotoneOn hx_oo (hR_mono (N k)) (hRNx k)
  -- `deriv S x = (∑ n ∈ range (N k), deriv (f n) x) + deriv (R (N k)) x`
  have hS_deriv_eq : ∀ k,
      deriv S x = (∑ n ∈ Finset.range (N k), deriv (f n) x) + deriv (R (N k)) x := by
    intro k
    have hev : S =ᶠ[𝓝 x] fun y => (∑ n ∈ Finset.range (N k), f n y) + R (N k) y := by
      filter_upwards [Icc_mem_nhds hx_oo.1 hx_oo.2] with y hy
      exact hS_split (N k) y hy
    rw [hev.deriv_eq]
    have hsum_diff : DifferentiableAt ℝ (fun y => ∑ n ∈ Finset.range (N k), f n y) x :=
      DifferentiableAt.fun_sum fun n _ => hfx n
    rw [deriv_fun_add hsum_diff (hRNx k), deriv_fun_sum fun n _ => hfx n]
  -- Similarly, for any `M`, `deriv S x = (∑ n ∈ range M, deriv (f n) x) + deriv (R M) x`
  -- Wait: for summability of `deriv (f n) x`, we can bound partial sums at `N k` by `deriv S x`!
  have hf_sum_deriv : Summable (fun n => deriv (f n) x) := by
    refine summable_of_sum_range_le (c := deriv S x) hf_nonneg fun M => ?_
    calc ∑ n ∈ Finset.range M, deriv (f n) x
        ≤ ∑ n ∈ Finset.range (N M), deriv (f n) x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hN_ge M)) fun i _ _ => hf_nonneg i
      _ ≤ deriv S x := by
          linarith [hS_deriv_eq M, hRN_nonneg M]
  -- Bound partial sums of `deriv (R (N k)) x` by `deriv T x`
  have hRN_sum_deriv : Summable (fun k => deriv (R (N k)) x) := by
    refine summable_of_sum_range_le (c := deriv T x) hRN_nonneg fun K => ?_
    let gK : ℝ → ℝ := fun y => T y - ∑ k ∈ Finset.range K, (R (N k) y - R (N k) a)
    have hgK_diff : DifferentiableAt ℝ gK x := by
      refine hTx.sub (DifferentiableAt.fun_sum fun k _ => (hRNx k).sub_const _)
    have hgK_nonneg : 0 ≤ deriv gK x :=
      deriv_nonneg_of_monotoneOn hx_oo (hT_tail_mono K) hgK_diff
    have hgK_deriv : deriv gK x = deriv T x - ∑ k ∈ Finset.range K, deriv (R (N k)) x := by
      dsimp only [gK]
      have hsum_diff : DifferentiableAt ℝ
          (fun y => ∑ k ∈ Finset.range K, (R (N k) y - R (N k) a)) x :=
        DifferentiableAt.fun_sum fun k _ => (hRNx k).sub_const _
      rw [deriv_fun_sub hTx hsum_diff, deriv_fun_sum fun k _ => (hRNx k).sub_const _]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      exact deriv_sub_const _
    linarith
  have hRN_tendsto_zero : Tendsto (fun k => deriv (R (N k)) x) atTop (𝓝 0) :=
    hRN_sum_deriv.tendsto_atTop_zero
  have hf_tendsto : Tendsto (fun k => ∑ n ∈ Finset.range (N k), deriv (f n) x) atTop
      (𝓝 (∑' n, deriv (f n) x)) :=
    hf_sum_deriv.hasSum.tendsto_sum_nat.comp hN_tendsto
  have hS_tendsto : Tendsto (fun k => (∑ n ∈ Finset.range (N k), deriv (f n) x) + deriv (R (N k)) x)
      atTop (𝓝 ((∑' n, deriv (f n) x) + 0)) :=
    hf_tendsto.add hRN_tendsto_zero
  have hS_const : Tendsto (fun _ : ℕ => deriv S x) atTop (𝓝 (deriv S x)) := tendsto_const_nhds
  have hS_const' : Tendsto (fun k => (∑ n ∈ Finset.range (N k), deriv (f n) x) + deriv (R (N k)) x)
      atTop (𝓝 (deriv S x)) :=
    hS_const.congr fun k => hS_deriv_eq k
  rw [add_zero] at hS_tendsto
  exact ⟨hSx, hfx, hf_sum_deriv, tendsto_nhds_unique hS_const' hS_tendsto⟩

/-- Variant of **Fubini's theorem on differentiation** assuming `0 ≤ f n a` and
`Summable (fun n => f n b)` instead of pointwise summability on all of `[a, b]`. -/
theorem fubini_differentiation_nonneg {a b : ℝ} (hab : a < b) {f : ℕ → ℝ → ℝ}
    (hf_mono : ∀ n, MonotoneOn (f n) (Set.Icc a b))
    (hf_nonneg : ∀ n, 0 ≤ f n a)
    (hf_b : Summable (fun n => f n b)) :
    ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      DifferentiableAt ℝ (fun y => ∑' n, f n y) x ∧
      (∀ n, DifferentiableAt ℝ (f n) x) ∧
      Summable (fun n => deriv (f n) x) ∧
      deriv (fun y => ∑' n, f n y) x = ∑' n, deriv (f n) x := by
  refine fubini_differentiation hab hf_mono fun x hx => ?_
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hf_b
  · exact (hf_nonneg n).trans (hf_mono n ⟨le_rfl, hab.le⟩ hx hx.1)
  · exact hf_mono n hx ⟨hab.le, le_rfl⟩ hx.2

/-- Variant of **Fubini's theorem on differentiation** for globally `Monotone` functions. -/
theorem fubini_differentiation_monotone {a b : ℝ} (hab : a < b) {f : ℕ → ℝ → ℝ}
    (hf_mono : ∀ n, Monotone (f n))
    (hf_sum : ∀ x ∈ Set.Icc a b, Summable (fun n => f n x)) :
    ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      DifferentiableAt ℝ (fun y => ∑' n, f n y) x ∧
      (∀ n, DifferentiableAt ℝ (f n) x) ∧
      Summable (fun n => deriv (f n) x) ∧
      deriv (fun y => ∑' n, f n y) x = ∑' n, deriv (f n) x :=
  fubini_differentiation hab (fun n => (hf_mono n).monotoneOn _) hf_sum

end FubiniDifferentiation
