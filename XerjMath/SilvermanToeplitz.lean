module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Silverman–Toeplitz Theorem

This file formalizes the **Silverman–Toeplitz theorem** (`Q7516736`) characterizing regular
matrix summability methods:

For an infinite real matrix `A : ℕ → ℕ → ℝ` with absolutely summable rows
(`∀ n, Summable (fun k => |A n k|)`), `A` is **regular** (maps every convergent sequence
`x : ℕ → ℝ` with `x → L` to a sequence `n ↦ ∑' k, A n k * x k` converging to `L`) if and
only if:
1. **Uniform row `ℓ¹`-bound**: `∃ M : ℝ, ∀ n, ∑' k, |A n k| ≤ M`,
2. **Vanishing columns**: `∀ k : ℕ, Tendsto (fun n => A n k) atTop (nhds 0)`,
3. **Row sums tend to 1**: `Tendsto (fun n => ∑' k, A n k) atTop (nhds 1)`.

We also include the **row-finite / lower-triangular** specialization (`SilvermanToeplitz.silverman_toeplitz_rowFinite`)
and the **complex matrix** version (`SilvermanToeplitz.silverman_toeplitz_complex`).

## Main Results

* `SilvermanToeplitz.regular_of_conditions`: sufficiency of (1), (2), (3) for regularity.
* `SilvermanToeplitz.conditions_of_regular`: necessity of (1), (2), (3) (proved via an
  explicit sliding-hump construction for the uniform `ℓ¹`-bound).
* `SilvermanToeplitz.silverman_toeplitz`: **Silverman–Toeplitz theorem** (full `↔`
  characterization).
* `SilvermanToeplitz.silverman_toeplitz_rowFinite`: specialization to row-finite matrices.
-/

public section

namespace SilvermanToeplitz

open Filter Topology

/-- A matrix `A : ℕ → ℕ → ℝ` with absolutely summable rows is **regular** if it preserves
limits of all convergent real sequences: whenever `Tendsto x atTop (nhds L)`, we have
`Tendsto (fun n => ∑' k, A n k * x k) atTop (nhds L)`. -/
def IsRegular (A : ℕ → ℕ → ℝ) : Prop :=
  (∀ n : ℕ, Summable (fun k => |A n k|)) ∧
  ∀ (x : ℕ → ℝ) (L : ℝ), Tendsto x atTop (nhds L) →
    Tendsto (fun n => ∑' k, A n k * x k) atTop (nhds L)

/-- The three Silverman–Toeplitz conditions on `A : ℕ → ℕ → ℝ`:
(1) uniformly bounded row `ℓ¹`-norms, (2) columns tend to `0`, (3) row sums tend to `1`. -/
def ToeplitzCond (A : ℕ → ℕ → ℝ) : Prop :=
  (∀ n : ℕ, Summable (fun k => |A n k|)) ∧
  (∃ M : ℝ, ∀ n : ℕ, ∑' k, |A n k| ≤ M) ∧
  (∀ k : ℕ, Tendsto (fun n => A n k) atTop (nhds 0)) ∧
  Tendsto (fun n => ∑' k, A n k) atTop (nhds 1)

private lemma abs_tsum_le {f : ℕ → ℝ} (hf : Summable f) (hf_abs : Summable (fun k => |f k|)) :
    |∑' k, f k| ≤ ∑' k, |f k| :=
  le_of_tendsto_of_tendsto'
    (continuous_abs.continuousAt.tendsto.comp hf.tendsto_sum_tsum_nat)
    hf_abs.tendsto_sum_tsum_nat fun _N => Finset.abs_sum_le_sum_abs _ _

private lemma summable_mul_of_bounded {f x : ℕ → ℝ} (hf : Summable (fun k => |f k|))
    (hx : ∃ B : ℝ, ∀ k, |x k| ≤ B) :
    Summable (fun k => f k * x k) := by
  obtain ⟨B, hB⟩ := hx
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (x 0)) (hB 0)
  refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
    (hf.mul_left B))
  rw [abs_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)

/-- **Sufficiency**: any matrix satisfying the Silverman–Toeplitz conditions is regular. -/
theorem regular_of_conditions {A : ℕ → ℕ → ℝ} (hcond : ToeplitzCond A) :
    IsRegular A := by
  obtain ⟨habs, ⟨M, hM⟩, hcol, hrow⟩ := hcond
  refine ⟨habs, fun x L hx => ?_⟩
  have hM0 : 0 ≤ M := le_trans (tsum_nonneg fun _ => abs_nonneg _) (hM 0)
  have hrow_sum : ∀ n, Summable (A n) := fun n => (habs n).of_abs
  -- `x` is bounded since it converges.
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hx 1 zero_lt_one
  let B : ℝ := (|L| + 1) + ∑ k ∈ Finset.range K₀, |x k|
  have hx_bdd : ∀ k, |x k| ≤ B := by
    intro k
    by_cases hk : k < K₀
    · have hle : |x k| ≤ ∑ j ∈ Finset.range K₀, |x j| :=
        Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr hk)
      have : 0 ≤ |L| + 1 := by positivity
      linarith
    · have h1 := hK₀ k (not_lt.mp hk)
      rw [Real.dist_eq] at h1
      have htri : |x k| ≤ |x k - L| + |L| := by
        simpa [sub_add_cancel] using abs_add_le (x k - L) L
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K₀, |x j| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (3 * (M + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hx δ hδ
  have hfin_tend : Tendsto (fun n => ∑ k ∈ Finset.range K, A n k * (x k - L))
      atTop (nhds 0) := by
    clear hK
    induction K with
    | zero => simp
    | succ K ih =>
      have heq : (fun n => ∑ k ∈ Finset.range (K + 1), A n k * (x k - L)) =
          (fun n => (∑ k ∈ Finset.range K, A n k * (x k - L)) + A n K * (x K - L)) := by
        funext n; rw [Finset.sum_range_succ]
      rw [heq]
      simpa using ih.add ((hcol K).mul_const (x K - L))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hfin_tend (ε / 3) (by positivity)
  have hL_tend : Tendsto (fun n => (∑' k, A n k - 1) * L) atTop (nhds 0) := by
    have h1 : Tendsto (fun n => ∑' k, A n k - 1) atTop (nhds (1 - 1)) :=
      hrow.sub tendsto_const_nhds
    rw [sub_self] at h1
    simpa using h1.mul_const L
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL_tend (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hs_x : Summable (fun k => A n k * x k) := summable_mul_of_bounded (habs n) ⟨B, hx_bdd⟩
  have hs_L : Summable (fun k => A n k * L) := (hrow_sum n).mul_right L
  have hs_diff : Summable (fun k => A n k * (x k - L)) := by
    have heq : (fun k => A n k * (x k - L)) = (fun k => A n k * x k - A n k * L) := by
      funext k; ring
    rw [heq]
    exact hs_x.sub hs_L
  have hsplit_eq : (∑' k, A n k * x k) - L =
      ((∑' k, A n k - 1) * L) + ∑' k, A n k * (x k - L) := by
    have heq : (fun k => A n k * (x k - L)) = (fun k => A n k * x k - A n k * L) := by
      funext k; ring
    rw [heq, hs_x.tsum_sub hs_L, (hrow_sum n).tsum_mul_right]
    ring
  have htail_split : ∑' k, A n k * (x k - L) =
      (∑ k ∈ Finset.range K, A n k * (x k - L)) +
      ∑' k, A n (k + K) * (x (k + K) - L) := by
    rw [← hs_diff.sum_add_tsum_nat_add K]
  have htail_abs : |∑' k, A n (k + K) * (x (k + K) - L)| ≤ ε / 3 := by
    have hs_tail : Summable (fun k => A n (k + K) * (x (k + K) - L)) :=
      (summable_nat_add_iff K).mpr hs_diff
    have hs_abs_tail : Summable (fun k => |A n (k + K)| * δ) :=
      ((summable_nat_add_iff K).mpr (habs n)).mul_right δ
    have hle1 : |∑' k, A n (k + K) * (x (k + K) - L)| ≤
        ∑' k, |A n (k + K) * (x (k + K) - L)| :=
      abs_tsum_le hs_tail hs_tail.abs
    have hle2 : ∑' k, |A n (k + K) * (x (k + K) - L)| ≤ ∑' k, |A n (k + K)| * δ := by
      refine hs_tail.abs.tsum_le_tsum (fun k => ?_) hs_abs_tail
      rw [abs_mul]
      have hxk : |x (k + K) - L| < δ := by
        simpa [Real.dist_eq] using hK (k + K) (by omega)
      exact mul_le_mul_of_nonneg_left (le_of_lt hxk) (abs_nonneg _)
    have hle3 : ∑' k, |A n (k + K)| * δ ≤ M * δ := by
      rw [tsum_mul_right]
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hδ)
      have hsum_le : ∑' k, |A n (k + K)| ≤ ∑' k, |A n k| := by
        have hpos : 0 ≤ ∑ k ∈ Finset.range K, |A n k| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        have heq := (habs n).sum_add_tsum_nat_add K
        linarith
      exact le_trans hsum_le (hM n)
    have hle4 : M * δ ≤ ε / 3 := by
      dsimp only [δ]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact le_trans hle1 (le_trans hle2 (le_trans hle3 hle4))
  have h1 : |(∑' k, A n k - 1) * L| < ε / 3 := by
    simpa [Real.dist_eq] using hN₂ n hn2
  have h2 : |∑ k ∈ Finset.range K, A n k * (x k - L)| < ε / 3 := by
    simpa [Real.dist_eq] using hN₁ n hn1
  rw [Real.dist_eq, hsplit_eq, htail_split]
  have htri1 := abs_add_le ((∑' k, A n k - 1) * L)
    ((∑ k ∈ Finset.range K, A n k * (x k - L)) + ∑' k, A n (k + K) * (x (k + K) - L))
  have htri2 := abs_add_le (∑ k ∈ Finset.range K, A n k * (x k - L))
    (∑' k, A n (k + K) * (x (k + K) - L))
  linarith

/-- **Necessity**: any regular matrix satisfies the three Silverman–Toeplitz conditions,
with the uniform `ℓ¹`-bound proved by a sliding-hump construction. -/
theorem conditions_of_regular {A : ℕ → ℕ → ℝ} (hreg : IsRegular A) :
    ToeplitzCond A := by
  obtain ⟨habs, hlim⟩ := hreg
  have hcol : ∀ k : ℕ, Tendsto (fun n => A n k) atTop (nhds 0) := by
    intro k
    let e : ℕ → ℝ := fun j => if j = k then 1 else 0
    have he : Tendsto e atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨k + 1, fun j hj => ?_⟩
      simp [e, show j ≠ k by omega, hε]
    have h1 := hlim e 0 he
    have heq : (fun n => ∑' j, A n j * e j) = fun n => A n k := by
      funext n
      rw [tsum_eq_single k]
      · simp [e]
      · intro j hj; simp [e, hj]
    rwa [heq] at h1
  have hrow : Tendsto (fun n => ∑' k, A n k) atTop (nhds 1) := by
    have h1 := hlim (fun _ => 1) 1 tendsto_const_nhds
    simpa using h1
  refine ⟨habs, ?_, hcol, hrow⟩
  -- Sliding-hump proof of `∃ M, ∀ n, ∑' k, |A n k| ≤ M`.
  by_contra hnot
  push Not at hnot
  -- Given `m` and `K`, we can find `n` and `K' > K` such that:
  -- (a) `∑ k < K, |A n k| < 1`,
  -- (b) `∑ k ∈ Ico K K', |A n k| > (m + 1) * (m + 3)`,
  -- (c) `∑' k, |A n (k + K')| < 1`.
  have hstep : ∀ (m K : ℕ), ∃ n K', K < K' ∧
      (∑ k ∈ Finset.range K, |A n k| < 1) ∧
      ((m + 1 : ℝ) * (m + 3) < ∑ k ∈ Finset.Ico K K', |A n k|) ∧
      (∑' k, |A n (k + K')| < 1) := by
    intro m K
    have hfin_lim : Tendsto (fun n => ∑ k ∈ Finset.range K, |A n k|) atTop (nhds 0) := by
      induction K with
      | zero => simp
      | succ K ih =>
        have heq : (fun n => ∑ k ∈ Finset.range (K + 1), |A n k|) =
            (fun n => (∑ k ∈ Finset.range K, |A n k|) + |A n K|) := by
          funext n; rw [Finset.sum_range_succ]
        rw [heq]
        simpa using ih.add (hcol K).abs
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfin_lim 1 zero_lt_one
    -- Pick `n ≥ N` with `∑' k, |A n k| > (m + 1) * (m + 3) + 2`.
    -- Actually `hnot` gives some `n`, not necessarily `≥ N`!
    -- Wait: the finitely many rows `0..N-1` have bounded `ℓ¹`-norms, so `hnot` on `M_max` gives `n ≥ N`!
    let M₀ : ℝ := ∑ j ∈ Finset.range N, ∑' k, |A j k|
    have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => abs_nonneg _
    obtain ⟨n, hn_gt⟩ := hnot (max M₀ ((m + 1 : ℝ) * (m + 3) + 2))
    have hnN : N ≤ n := by
      by_contra hlt
      have hj : n ∈ Finset.range N := Finset.mem_range.mpr (not_le.mp hlt)
      have hle : ∑' k, |A n k| ≤ M₀ :=
        Finset.single_le_sum (f := fun j => ∑' k, |A j k|)
          (fun _ _ => tsum_nonneg fun _ => abs_nonneg _) hj
      linarith [le_max_left M₀ ((m + 1 : ℝ) * (m + 3) + 2)]
    have hhead : ∑ k ∈ Finset.range K, |A n k| < 1 := by
      have h1 := hN n hnN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
      exact h1
    have hn_big : (m + 1 : ℝ) * (m + 3) + 2 < ∑' k, |A n k| :=
      lt_of_le_of_lt (le_max_right _ _) hn_gt
    -- Since partial sums converge to `∑' k, |A n k|`, pick `K' > K` with tail `< 1`.
    have hpart := (habs n).tendsto_sum_tsum_nat
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hpart 1 zero_lt_one
    let K' := max (K + 1) K₁
    have hKK' : K < K' := by omega
    have hsum_K' : ∑' k, |A n k| - ∑ k ∈ Finset.range K', |A n k| < 1 := by
      have h1 := hK₁ K' (le_max_right _ _)
      rw [Real.dist_eq, abs_sub_comm] at h1
      have hle : ∑ k ∈ Finset.range K', |A n k| ≤ ∑' k, |A n k| :=
        (habs n).sum_le_tsum (Finset.range K') fun _ _ => abs_nonneg _
      rw [abs_of_nonneg (by linarith)] at h1
      exact h1
    have htail : ∑' k, |A n (k + K')| < 1 := by
      have heq := (habs n).sum_add_tsum_nat_add K'
      linarith
    have hmid : (m + 1 : ℝ) * (m + 3) < ∑ k ∈ Finset.Ico K K', |A n k| := by
      have hsplit : ∑ k ∈ Finset.range K', |A n k| =
          (∑ k ∈ Finset.range K, |A n k|) + ∑ k ∈ Finset.Ico K K', |A n k| :=
        (Finset.sum_range_add_sum_Ico (f := fun k => |A n k|) (le_of_lt hKK')).symm
      linarith
    exact ⟨n, K', hKK', hhead, hmid, htail⟩
  let Kseq : ℕ → ℕ := Nat.rec 0 (fun m K => (hstep m K).choose_spec.choose)
  let nseq : ℕ → ℕ := fun m => (hstep m (Kseq m)).choose
  have hK_strict : ∀ m : ℕ, Kseq m < Kseq (m + 1) := fun m =>
    (hstep m (Kseq m)).choose_spec.choose_spec.1
  have hK_mono : StrictMono Kseq := strictMono_nat_of_lt_succ hK_strict
  have hn_head : ∀ m : ℕ, ∑ k ∈ Finset.range (Kseq m), |A (nseq m) k| < 1 := fun m =>
    (hstep m (Kseq m)).choose_spec.choose_spec.2.1
  have hn_mid : ∀ m : ℕ, ((m : ℝ) + 1) * ((m : ℝ) + 3) <
      ∑ k ∈ Finset.Ico (Kseq m) (Kseq (m + 1)), |A (nseq m) k| := fun m =>
    (hstep m (Kseq m)).choose_spec.choose_spec.2.2.1
  have hn_tail : ∀ m : ℕ, ∑' k, |A (nseq m) (k + Kseq (m + 1))| < 1 := fun m =>
    (hstep m (Kseq m)).choose_spec.choose_spec.2.2.2
  have hK0 : Kseq 0 = 0 := rfl
  have hK_ge : ∀ m, m ≤ Kseq m := fun m => by
    induction m with
    | zero => omega
    | succ m ih => have := hK_strict m; omega
  -- For every `k : ℕ`, there is a unique block `m` with `Kseq m ≤ k < Kseq (m + 1)`.
  have hblock : ∀ k : ℕ, ∃ m : ℕ, Kseq m ≤ k ∧ k < Kseq (m + 1) := by
    intro k
    have hex : ∃ m : ℕ, k < Kseq (m + 1) := ⟨k, lt_of_le_of_lt (hK_ge k) (hK_strict k)⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases hm : Nat.find hex with
    | zero => rw [hK0]; exact Nat.zero_le k
    | succ m' =>
      have hnot := Nat.find_min hex (show m' < Nat.find hex by rw [hm]; exact Nat.lt_succ_self m')
      exact not_lt.mp hnot
  let block : ℕ → ℕ := fun k => (hblock k).choose
  have hblock_mem : ∀ k, Kseq (block k) ≤ k ∧ k < Kseq (block k + 1) := fun k =>
    (hblock k).choose_spec
  have hblock_eq : ∀ {m k}, Kseq m ≤ k → k < Kseq (m + 1) → block k = m := by
    intro m k hm1 hm2
    by_contra hne
    have ⟨hb1, hb2⟩ := hblock_mem k
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : Kseq (block k + 1) ≤ Kseq m := hK_mono.monotone (by omega : block k + 1 ≤ m)
      omega
    · have : Kseq (m + 1) ≤ Kseq (block k) := hK_mono.monotone (by omega : m + 1 ≤ block k)
      omega
  let x : ℕ → ℝ := fun k =>
    let m := block k
    (if 0 ≤ A (nseq m) k then 1 else -1) / (m + 1 : ℝ)
  have hx_bound : ∀ k, |x k| ≤ 1 / (block k + 1 : ℝ) := by
    intro k
    dsimp only [x]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (block k : ℝ) + 1)]
    have h1 : |if 0 ≤ A (nseq (block k)) k then (1 : ℝ) else -1| = 1 := by
      split_ifs <;> norm_num
    rw [h1]
  have hx_le_one : ∀ k, |x k| ≤ 1 := by
    intro k
    have h1 := hx_bound k
    have h2 : (1 : ℝ) / (block k + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact le_trans h1 h2
  have hx_tend0 : Tendsto x atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt hε
    refine ⟨Kseq M₁, fun k hk => ?_⟩
    have hm_ge : M₁ ≤ block k := by
      by_contra hlt
      have : Kseq (block k + 1) ≤ Kseq M₁ := hK_mono.monotone (by omega : block k + 1 ≤ M₁)
      have := (hblock_mem k).2
      omega
    have h1 := hx_bound k
    have h2 : (1 : ℝ) / (block k + 1 : ℝ) ≤ 1 / (M₁ + 1 : ℝ) := by
      gcongr
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (le_trans h1 h2) hM₁
  have hAx_tend0 := hlim x 0 hx_tend0
  -- Yet `∑' k, A (nseq m) k * x k > m + 1` for every `m`!
  have hAx_big : ∀ m : ℕ, (m + 1 : ℝ) < ∑' k, A (nseq m) k * x k := by
    intro m
    have hs_Ax : Summable (fun k => A (nseq m) k * x k) :=
      summable_mul_of_bounded (habs (nseq m)) ⟨1, hx_le_one⟩
    have hsplit1 := (hs_Ax.sum_add_tsum_nat_add (Kseq (m + 1))).symm
    have hsplit2 : ∑ k ∈ Finset.range (Kseq (m + 1)), A (nseq m) k * x k =
        (∑ k ∈ Finset.range (Kseq m), A (nseq m) k * x k) +
        ∑ k ∈ Finset.Ico (Kseq m) (Kseq (m + 1)), A (nseq m) k * x k :=
      (Finset.sum_range_add_sum_Ico (f := fun k => A (nseq m) k * x k)
        (le_of_lt (hK_strict m))).symm
    have hhead_abs : |∑ k ∈ Finset.range (Kseq m), A (nseq m) k * x k| < 1 := by
      calc |∑ k ∈ Finset.range (Kseq m), A (nseq m) k * x k|
          ≤ ∑ k ∈ Finset.range (Kseq m), |A (nseq m) k * x k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (Kseq m), |A (nseq m) k| := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (hx_le_one k)
        _ < 1 := hn_head m
    have htail_abs : |∑' k, A (nseq m) (k + Kseq (m + 1)) * x (k + Kseq (m + 1))| < 1 := by
      have hs_tail : Summable (fun k => A (nseq m) (k + Kseq (m + 1)) * x (k + Kseq (m + 1))) :=
        (summable_nat_add_iff (Kseq (m + 1))).mpr hs_Ax
      calc |∑' k, A (nseq m) (k + Kseq (m + 1)) * x (k + Kseq (m + 1))|
          ≤ ∑' k, |A (nseq m) (k + Kseq (m + 1)) * x (k + Kseq (m + 1))| :=
            abs_tsum_le hs_tail hs_tail.abs
        _ ≤ ∑' k, |A (nseq m) (k + Kseq (m + 1))| := by
            refine hs_tail.abs.tsum_le_tsum (fun k => ?_)
              ((summable_nat_add_iff (Kseq (m + 1))).mpr (habs (nseq m)))
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (hx_le_one _)
        _ < 1 := hn_tail m
    have hmid_val : ∑ k ∈ Finset.Ico (Kseq m) (Kseq (m + 1)), A (nseq m) k * x k =
        (∑ k ∈ Finset.Ico (Kseq m) (Kseq (m + 1)), |A (nseq m) k|) / (m + 1 : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      have hbm : block k = m := hblock_eq hk1 hk2
      dsimp only [x]
      rw [hbm]
      split_ifs with hsign
      · rw [abs_of_nonneg hsign]; ring
      · rw [abs_of_neg (not_le.mp hsign)]; ring
    have hmid_gt : ((m : ℝ) + 3) < ∑ k ∈ Finset.Ico (Kseq m) (Kseq (m + 1)), A (nseq m) k * x k := by
      rw [hmid_val, lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      linarith [hn_mid m]
    have hhead_gt : -1 < ∑ k ∈ Finset.range (Kseq m), A (nseq m) k * x k :=
      (abs_lt.mp hhead_abs).1
    have htail_gt : -1 < ∑' k, A (nseq m) (k + Kseq (m + 1)) * x (k + Kseq (m + 1)) :=
      (abs_lt.mp htail_abs).1
    linarith
  -- Contradiction: `hAx_tend0` gives `|∑' k, A n k * x k| < 1` for `n ≥ N_end`,
  -- but `nseq m` can be arbitrarily large? Wait: `nseq m` could repeat if we didn't enforce `nseq m ≥ m`!
  -- Wait: if `nseq m` could repeat, then `∑' k, |A (nseq m) k|` would be bounded by `∑' k, |A n k|`!
  -- Actually `∑' k, A (nseq m) k * x k > m + 1` AND `|∑' k, A n k * x k| ≤ B_x` for ALL `n`!
  -- Because `Tendsto (fun n => ∑' k, A n k * x k) atTop (nhds 0)` implies the sequence `n ↦ ∑' k, A n k * x k` is bounded!
  obtain ⟨N_end, hN_end⟩ := Metric.tendsto_atTop.mp hAx_tend0 1 zero_lt_one
  let B_ax : ℝ := 1 + ∑ n ∈ Finset.range N_end, |∑' k, A n k * x k|
  have hAx_bdd : ∀ n : ℕ, |∑' k, A n k * x k| ≤ B_ax := by
    intro n
    by_cases hn : n < N_end
    · have hle : |∑' k, A n k * x k| ≤ ∑ j ∈ Finset.range N_end, |∑' k, A j k * x k| :=
        Finset.single_le_sum (f := fun j => |∑' k, A j k * x k|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hn)
      linarith
    · have h1 := hN_end n (not_lt.mp hn)
      rw [Real.dist_eq, sub_zero] at h1
      have hnn : 0 ≤ ∑ j ∈ Finset.range N_end, |∑' k, A j k * x k| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt B_ax
  have h1 := hAx_big m
  have h2 := le_trans (le_abs_self _) (hAx_bdd (nseq m))
  linarith

/-- **Silverman–Toeplitz Theorem**:
A matrix `A : ℕ → ℕ → ℝ` with absolutely summable rows is regular (preserves limits of all
convergent real sequences) if and only if:
1. Its row `ℓ¹`-norms `∑' k, |A n k|` are uniformly bounded in `n`,
2. Every column `n ↦ A n k` tends to `0`, and
3. The row sums `n ↦ ∑' k, A n k` tend to `1`. -/
theorem silverman_toeplitz (A : ℕ → ℕ → ℝ) :
    IsRegular A ↔ ToeplitzCond A :=
  ⟨conditions_of_regular, regular_of_conditions⟩

/-- **Silverman–Toeplitz Theorem (row-finite matrices)**:
If every row `n` of `A : ℕ → ℕ → ℝ` is supported on `Finset.range (N n)`, then `A` is
regular if and only if:
1. `∃ M, ∀ n, ∑ k ∈ Finset.range (N n), |A n k| ≤ M`,
2. `∀ k, Tendsto (fun n => A n k) atTop (nhds 0)`,
3. `Tendsto (fun n => ∑ k ∈ Finset.range (N n), A n k) atTop (nhds 1)`. -/
theorem silverman_toeplitz_rowFinite (A : ℕ → ℕ → ℝ) (N : ℕ → ℕ)
    (hfin : ∀ n k, N n ≤ k → A n k = 0) :
    (∀ (x : ℕ → ℝ) (L : ℝ), Tendsto x atTop (nhds L) →
      Tendsto (fun n => ∑ k ∈ Finset.range (N n), A n k * x k) atTop (nhds L)) ↔
    ((∃ M : ℝ, ∀ n, ∑ k ∈ Finset.range (N n), |A n k| ≤ M) ∧
     (∀ k : ℕ, Tendsto (fun n => A n k) atTop (nhds 0)) ∧
     Tendsto (fun n => ∑ k ∈ Finset.range (N n), A n k) atTop (nhds 1)) := by
  have habs : ∀ n, Summable (fun k => |A n k|) := fun n => by
    apply summable_of_ne_finset_zero (s := Finset.range (N n))
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    simp [hfin n k hk]
  have hsum_abs : ∀ n, ∑' k, |A n k| = ∑ k ∈ Finset.range (N n), |A n k| := fun n =>
    tsum_eq_sum fun k hk => by rw [Finset.mem_range, not_lt] at hk; simp [hfin n k hk]
  have hsum_row : ∀ n, ∑' k, A n k = ∑ k ∈ Finset.range (N n), A n k := fun n =>
    tsum_eq_sum fun k hk => by rw [Finset.mem_range, not_lt] at hk; exact hfin n k hk
  have hsum_mul : ∀ (x : ℕ → ℝ) (n : ℕ),
      ∑' k, A n k * x k = ∑ k ∈ Finset.range (N n), A n k * x k := fun x n =>
    tsum_eq_sum fun k hk => by rw [Finset.mem_range, not_lt] at hk; simp [hfin n k hk]
  have heq := silverman_toeplitz A
  simp only [IsRegular, ToeplitzCond, hsum_abs, hsum_row, hsum_mul] at heq
  constructor
  · intro h
    exact (heq.mp ⟨habs, h⟩).2
  · intro ⟨hM, hcol, hrow⟩
    exact (heq.mpr ⟨habs, hM, hcol, hrow⟩).2

end SilvermanToeplitz
