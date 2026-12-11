module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Le Cam's theorem

This file proves Le Cam's theorem (`Q3154003` in the Xerj Math observatory / Mathlib 1000+ list),
bounding the total variation distance between the sum of independent Bernoulli random variables
and the Poisson distribution with the same mean:

* `LeCam.bernPMF`, `LeCam.poisPMF`, `LeCam.conv`, `LeCam.poissonBinomialPMF`: standard discrete
  PMFs on `ℕ` (Bernoulli, Poisson, discrete convolution, and Poisson-binomial).
* `LeCam.l1_bernoulli_poisson_eq` and `LeCam.l1_bernoulli_poisson_le`: exact L¹ distance
  `∑' k, |bernPMF p k - poisPMF p k| = 2 * p * (1 - Real.exp (-p)) ≤ 2 * p ^ 2` for `p ∈ [0, 1]`.
* `LeCam.le_cam_pmf`: **Le Cam's theorem (PMF L¹ form)** —
  `∑' k, |poissonBinomialPMF (List.ofFn p) k - poisPMF (∑ i, p i) k| ≤ 2 * ∑ i, (p i) ^ 2`.
* `LeCam.le_cam_tv`: **Le Cam's theorem (total variation form)** —
  `(1 / 2) * ∑' k, |poissonBinomialPMF (List.ofFn p) k - poisPMF (∑ i, p i) k| ≤ ∑ i, (p i) ^ 2`.
* `LeCam.le_cam_measure` and `LeCam.le_cam_measure_event`: **Le Cam's theorem (probability space
  form)** — for mutually independent Bernoulli random variables `X : Fin n → Ω → ℕ` with success
  probabilities `p : Fin n → ℝ` on a probability space `(Ω, μ)`,
  `∑' k, |(μ {ω | (∑ i, X i ω) = k}).toReal - poisPMF (∑ i, p i) k| ≤ 2 * ∑ i, (p i) ^ 2`
  and for every event `A : Set ℕ`,
  `|(μ {ω | (∑ i, X i ω) ∈ A}).toReal - (ProbabilityTheory.poissonMeasure ⟨∑ i, p i, _⟩ A).toReal| ≤ ∑ i, (p i) ^ 2`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

public section

namespace LeCam

/-- Bernoulli(`p`) probability mass function on `ℕ`. -/
def bernPMF (p : ℝ) : ℕ → ℝ
  | 0 => 1 - p
  | 1 => p
  | _ + 2 => 0

/-- Poisson(`lam`) probability mass function on `ℕ`: `e^{-lam} * lam ^ k / k!`. -/
noncomputable def poisPMF (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

/-- Discrete convolution (Cauchy product) of two sequences `f g : ℕ → ℝ`. -/
def conv (f g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), f i * g (k - i)

/-- Poisson-binomial PMF on `ℕ` for a list of Bernoulli success probabilities `ps : List ℝ`. -/
def poissonBinomialPMF : List ℝ → ℕ → ℝ
  | [] => fun k => if k = 0 then 1 else 0
  | p :: ps => conv (bernPMF p) (poissonBinomialPMF ps)

end LeCam

end

namespace LeCam

private lemma bernPMF_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ bernPMF p k := by
  rcases k with _ | _ | k
  · simp [bernPMF]; linarith
  · simp [bernPMF]; exact hp0
  · simp [bernPMF]

private lemma hasSum_bernPMF (p : ℝ) : HasSum (bernPMF p) 1 := by
  have h : HasSum (bernPMF p) (∑ k ∈ Finset.range 2, bernPMF p k) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    rcases k with _ | _ | k
    · omega
    · omega
    · rfl
  simpa [Finset.sum_range_succ, bernPMF] using h

private lemma poisPMF_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    0 ≤ poisPMF lam k := by
  unfold poisPMF
  positivity

private lemma hasSum_poisPMF {lam : ℝ} (hlam : 0 ≤ lam) : HasSum (poisPMF lam) 1 := by
  convert ProbabilityTheory.hasSum_one_poissonMeasure ⟨lam, hlam⟩ using 1
  ext n; rfl

private lemma conv_nonneg {f g : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) (k : ℕ) :
    0 ≤ conv f g k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (hg (k - i))

private lemma hasSum_conv {f g : ℕ → ℝ} {a b : ℝ}
    (hf_nn : ∀ k, 0 ≤ f k) (hg_nn : ∀ k, 0 ≤ g k)
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (conv f g) (a * b) := by
  have h1 := hasSum_sum_range_mul_of_summable_norm (hf.summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => by rw [Real.norm_of_nonneg (hf_nn k)]))
    (hg.summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => by rw [Real.norm_of_nonneg (hg_nn k)]))
  rw [hf.tsum_eq, hg.tsum_eq] at h1
  exact h1

private lemma conv_comm (f g : ℕ → ℝ) (k : ℕ) : conv f g k = conv g f k := by
  unfold conv
  rw [← Finset.sum_range_reflect (fun i => g i * f (k - i)) (k + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : k + 1 - 1 - i = k - i := by omega
  have hsub2 : k - (k - i) = i := by omega
  rw [hsub, hsub2, mul_comm]

private lemma poissonBinomialPMF_nonneg {ps : List ℝ} (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (k : ℕ) :
    0 ≤ poissonBinomialPMF ps k := by
  induction ps generalizing k with
  | nil =>
    simp only [poissonBinomialPMF]
    split_ifs <;> norm_num
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hps q (by simp [hq])
    exact conv_nonneg (bernPMF_nonneg hp.1 hp.2) (ih hps') k

private lemma hasSum_poissonBinomialPMF {ps : List ℝ} (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    HasSum (poissonBinomialPMF ps) 1 := by
  induction ps with
  | nil =>
    simpa [poissonBinomialPMF] using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hps q (by simp [hq])
    simpa [poissonBinomialPMF] using hasSum_conv (bernPMF_nonneg hp.1 hp.2)
      (poissonBinomialPMF_nonneg hps') (hasSum_bernPMF p) (ih hps')

/-- Convolution of two Poisson PMFs is Poisson with the summed rate. -/
private lemma conv_poisPMF (r₁ r₂ : ℝ) (k : ℕ) :
    conv (poisPMF r₁) (poisPMF r₂) k = poisPMF (r₁ + r₂) k := by
  unfold conv poisPMF
  have hk_fact : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsum : ∑ i ∈ Finset.range (k + 1),
      (Real.exp (-r₁) * r₁ ^ i / (i.factorial : ℝ)) *
        (Real.exp (-r₂) * r₂ ^ (k - i) / ((k - i).factorial : ℝ)) =
      (Real.exp (-(r₁ + r₂)) / (k.factorial : ℝ)) *
        ∑ i ∈ Finset.range (k + 1), r₁ ^ i * r₂ ^ (k - i) * (k.choose i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hchoose : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hki_ne : ((k - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    have hexp : Real.exp (-(r₁ + r₂)) = Real.exp (-r₁) * Real.exp (-r₂) := by
      rw [neg_add, Real.exp_add]
    rw [hexp]
    field_simp [hk_fact, hi_ne, hki_ne]
    rw [← hchoose]
    ring
  rw [hsum, ← add_pow]
  ring

/-- L¹ contraction of convolution by a probability mass function `h`. -/
private lemma l1_conv_le_left {f₁ f₂ h : ℕ → ℝ}
    (hf₁_nn : ∀ k, 0 ≤ f₁ k) (hf₂_nn : ∀ k, 0 ≤ f₂ k) (hh_nn : ∀ k, 0 ≤ h k)
    (hf₁ : HasSum f₁ 1) (hf₂ : HasSum f₂ 1) (hh : HasSum h 1) :
    (∑' k, |conv f₁ h k - conv f₂ h k|) ≤ ∑' k, |f₁ k - f₂ k| := by
  have habs_summ : Summable (fun k => |f₁ k - f₂ k|) :=
    (hf₁.summable.sub hf₂.summable).abs
  have hconv_abs_hasSum : HasSum (conv (fun k => |f₁ k - f₂ k|) h) ((∑' k, |f₁ k - f₂ k|) * 1) :=
    hasSum_conv (fun _ => abs_nonneg _) hh_nn habs_summ.hasSum hh
  have hle_pt : ∀ k, |conv f₁ h k - conv f₂ h k| ≤ conv (fun i => |f₁ i - f₂ i|) h k := fun k => by
    unfold conv
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ i ∈ Finset.range (k + 1), (f₁ i * h (k - i) - f₂ i * h (k - i))|
        ≤ ∑ i ∈ Finset.range (k + 1), |f₁ i * h (k - i) - f₂ i * h (k - i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range (k + 1), |f₁ i - f₂ i| * h (k - i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg (hh_nn (k - i))]
  have hlhs_summ : Summable (fun k => |conv f₁ h k - conv f₂ h k|) :=
    ((hasSum_conv hf₁_nn hh_nn hf₁ hh).summable.sub
      (hasSum_conv hf₂_nn hh_nn hf₂ hh).summable).abs
  have htsum_le := hlhs_summ.tsum_le_tsum hle_pt hconv_abs_hasSum.summable
  rwa [hconv_abs_hasSum.tsum_eq, mul_one] at htsum_le

/-- Subadditivity of L¹ distance under discrete convolution of PMFs. -/
private lemma l1_conv_le_add {f₁ f₂ g₁ g₂ : ℕ → ℝ}
    (hf₁_nn : ∀ k, 0 ≤ f₁ k) (hf₂_nn : ∀ k, 0 ≤ f₂ k)
    (hg₁_nn : ∀ k, 0 ≤ g₁ k) (hg₂_nn : ∀ k, 0 ≤ g₂ k)
    (hf₁ : HasSum f₁ 1) (hf₂ : HasSum f₂ 1)
    (hg₁ : HasSum g₁ 1) (hg₂ : HasSum g₂ 1) :
    (∑' k, |conv f₁ g₁ k - conv f₂ g₂ k|) ≤
      (∑' k, |f₁ k - f₂ k|) + (∑' k, |g₁ k - g₂ k|) := by
  have hs1 : Summable (fun k => |conv f₁ g₁ k - conv f₂ g₁ k|) :=
    ((hasSum_conv hf₁_nn hg₁_nn hf₁ hg₁).summable.sub
      (hasSum_conv hf₂_nn hg₁_nn hf₂ hg₁).summable).abs
  have hs2 : Summable (fun k => |conv f₂ g₁ k - conv f₂ g₂ k|) :=
    ((hasSum_conv hf₂_nn hg₁_nn hf₂ hg₁).summable.sub
      (hasSum_conv hf₂_nn hg₂_nn hf₂ hg₂).summable).abs
  have hslhs : Summable (fun k => |conv f₁ g₁ k - conv f₂ g₂ k|) :=
    ((hasSum_conv hf₁_nn hg₁_nn hf₁ hg₁).summable.sub
      (hasSum_conv hf₂_nn hg₂_nn hf₂ hg₂).summable).abs
  have htri : ∀ k, |conv f₁ g₁ k - conv f₂ g₂ k| ≤
      |conv f₁ g₁ k - conv f₂ g₁ k| + |conv f₂ g₁ k - conv f₂ g₂ k| := fun k => by
    have hsplit : conv f₁ g₁ k - conv f₂ g₂ k =
        (conv f₁ g₁ k - conv f₂ g₁ k) + (conv f₂ g₁ k - conv f₂ g₂ k) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  have h1 := hslhs.tsum_le_tsum htri (hs1.add hs2)
  rw [hs1.tsum_add hs2] at h1
  have hleft := l1_conv_le_left hf₁_nn hf₂_nn hg₁_nn hf₁ hf₂ hg₁
  have hright : (∑' k, |conv f₂ g₁ k - conv f₂ g₂ k|) ≤ ∑' k, |g₁ k - g₂ k| := by
    have hcomm : (fun k => |conv f₂ g₁ k - conv f₂ g₂ k|) =
        fun k => |conv g₁ f₂ k - conv g₂ f₂ k| := by
      ext k; rw [conv_comm f₂ g₁, conv_comm f₂ g₂]
    rw [hcomm]
    exact l1_conv_le_left hg₁_nn hg₂_nn hf₂_nn hg₁ hg₂ hf₂
  linarith

end LeCam

public section

namespace LeCam

/-- Exact L¹ distance between `Bernoulli(p)` and `Poisson(p)` for `p ∈ [0, 1]`:
`∑' k, |bernPMF p k - poisPMF p k| = 2 * p * (1 - Real.exp (-p))`. -/
theorem l1_bernoulli_poisson_eq {p : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    (∑' k, |bernPMF p k - poisPMF p k|) = 2 * p * (1 - Real.exp (-p)) := by
  have hs_bern : Summable (bernPMF p) := (hasSum_bernPMF p).summable
  have hs_pois : Summable (poisPMF p) := (hasSum_poisPMF hp0).summable
  have hs_abs : Summable (fun k => |bernPMF p k - poisPMF p k|) := (hs_bern.sub hs_pois).abs
  rw [← hs_abs.sum_add_tsum_nat_add 2]
  have htail_eq : (∑' k, |bernPMF p (k + 2) - poisPMF p (k + 2)|) = ∑' k, poisPMF p (k + 2) := by
    congr 1; ext k
    simp only [bernPMF, zero_sub, abs_neg, abs_of_nonneg (poisPMF_nonneg hp0 (k + 2))]
  have hpois_split := hs_pois.sum_add_tsum_nat_add 2
  rw [(hasSum_poisPMF hp0).tsum_eq] at hpois_split
  have htail_val : (∑' k, poisPMF p (k + 2)) = 1 - Real.exp (-p) - Real.exp (-p) * p := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      poisPMF, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.factorial_one] at hpois_split
    dsimp only [poisPMF]
    linarith
  rw [htail_eq, htail_val, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [bernPMF, poisPMF, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, Nat.factorial_one]
  have h0_le : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have h1_le : Real.exp (-p) * p ≤ p := by
    have hexp_le : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  rw [abs_of_nonpos (by linarith : (1 - p) - Real.exp (-p) ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ p - Real.exp (-p) * p)]
  ring

/-- Single-variable Le Cam bound: for `p ∈ [0, 1]`,
`∑' k, |bernPMF p k - poisPMF p k| ≤ 2 * p ^ 2`. -/
theorem l1_bernoulli_poisson_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑' k, |bernPMF p k - poisPMF p k|) ≤ 2 * p ^ 2 := by
  rw [l1_bernoulli_poisson_eq hp0 hp1]
  have h1 : 1 - Real.exp (-p) ≤ p := by linarith [Real.add_one_le_exp (-p)]
  nlinarith

/-- **Le Cam's theorem (list PMF L¹ form)**: for any list of Bernoulli parameters `ps` in `[0, 1]`,
`∑' k, |poissonBinomialPMF ps k - poisPMF ps.sum k| ≤ 2 * (ps.map (· ^ 2)).sum`. -/
theorem le_cam_list {ps : List ℝ} (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    (∑' k, |poissonBinomialPMF ps k - poisPMF ps.sum k|) ≤ 2 * (ps.map (· ^ 2)).sum := by
  induction ps with
  | nil =>
    have hzero : (fun k => |poissonBinomialPMF [] k - poisPMF 0 k|) = fun _ => 0 := by
      ext k
      rcases k with _ | k <;> simp [poissonBinomialPMF, poisPMF]
    simp [hzero]
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hps q (by simp [hq])
    have hps_sum_nn : 0 ≤ ps.sum := List.sum_nonneg fun q hq => (hps' q hq).1
    have hpois_conv : poisPMF (p + ps.sum) = conv (poisPMF p) (poisPMF ps.sum) := by
      ext k; exact (conv_poisPMF p ps.sum k).symm
    simp only [List.sum_cons, List.map_cons, poissonBinomialPMF]
    rw [hpois_conv]
    have hsub := l1_conv_le_add
      (bernPMF_nonneg hp.1 hp.2) (poisPMF_nonneg hp.1)
      (poissonBinomialPMF_nonneg hps') (poisPMF_nonneg hps_sum_nn)
      (hasSum_bernPMF p) (hasSum_poisPMF hp.1)
      (hasSum_poissonBinomialPMF hps') (hasSum_poisPMF hps_sum_nn)
    have h1 := l1_bernoulli_poisson_le hp.1 hp.2
    have h2 := ih hps'
    linarith

/-- **Le Cam's theorem (indexed PMF L¹ form)**: for `p : Fin n → ℝ` with `∀ i, 0 ≤ p i ∧ p i ≤ 1`,
`∑' k, |poissonBinomialPMF (List.ofFn p) k - poisPMF (∑ i, p i) k| ≤ 2 * ∑ i, (p i) ^ 2`. -/
theorem le_cam_pmf {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (∑' k, |poissonBinomialPMF (List.ofFn p) k - poisPMF (∑ i, p i) k|) ≤ 2 * ∑ i, (p i) ^ 2 := by
  have hlist := le_cam_list (ps := List.ofFn p) (by
    intro q hq
    rw [List.mem_ofFn] at hq
    obtain ⟨i, rfl⟩ := hq
    exact hp i)
  have hsum1 : (List.ofFn p).sum = ∑ i : Fin n, p i := by
    rw [Fin.sum_ofFn]
  have hsum2 : ((List.ofFn p).map (· ^ 2)).sum = ∑ i : Fin n, (p i) ^ 2 := by
    rw [List.map_ofFn, Fin.sum_ofFn]
    rfl
  rwa [hsum1, hsum2] at hlist

/-- **Le Cam's theorem (total variation distance form)**: for `p : Fin n → ℝ` with
`∀ i, 0 ≤ p i ∧ p i ≤ 1`,
`(1 / 2) * ∑' k, |poissonBinomialPMF (List.ofFn p) k - poisPMF (∑ i, p i) k| ≤ ∑ i, (p i) ^ 2`. -/
theorem le_cam_tv {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (1 / 2 : ℝ) * (∑' k, |poissonBinomialPMF (List.ofFn p) k - poisPMF (∑ i, p i) k|) ≤
      ∑ i, (p i) ^ 2 := by
  linarith [le_cam_pmf hp]

section MeasureSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For mutually independent `{0, 1}`-valued Bernoulli random variables `X : Fin n → Ω → ℕ` with
`P(X i = 1) = p i`, the distribution of `∑ i, X i` equals `poissonBinomialPMF (List.ofFn p)`. -/
private lemma measure_sum_eq_poissonBinomialPMF :
    ∀ {n : ℕ} (X : Fin n → Ω → ℕ) (p : Fin n → ℝ),
      iIndepFun X μ →
      (∀ i, Measurable (X i)) →
      (∀ i ω, X i ω = 0 ∨ X i ω = 1) →
      (∀ i, (μ {ω | X i ω = 1}).toReal = p i) →
      ∀ k : ℕ, (μ {ω | (∑ i, X i ω) = k}).toReal = poissonBinomialPMF (List.ofFn p) k
  | 0, X, p, _, _, _, _, k => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, List.ofFn_zero, poissonBinomialPMF]
    split_ifs with hk
    · subst hk; simp
    · have hne : (0 : ℕ) ≠ k := Ne.symm hk
      simp [hne]
  | n + 1, X, p, hindep, hmeas, h01, hprob, k => by
    let S' : Ω → ℕ := fun ω => ∑ i : Fin n, X i.succ ω
    have hsplit : {ω | (∑ i : Fin (n + 1), X i ω) = k} =
        ⋃ i ∈ Finset.range (k + 1), ({ω | X 0 ω = i} ∩ {ω | S' ω = k - i}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
        Fin.sum_univ_succ, S']
      constructor
      · intro h
        refine ⟨X 0 ω, by omega, rfl, by omega⟩
      · rintro ⟨i, hik, hi, hS'⟩
        omega
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ)
        (fun i => {ω | X 0 ω = i} ∩ {ω | S' ω = k - i}) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨hi, _⟩ ⟨hj, _⟩
      exact hij (hi.symm.trans hj)
    have hmeas_S' : Measurable S' := Finset.measurable_sum _ fun i _ => hmeas i.succ
    have hmeas_set : ∀ i : ℕ, MeasurableSet ({ω | X 0 ω = i} ∩ {ω | S' ω = k - i}) := fun i =>
      (hmeas 0 (measurableSet_singleton i)).inter (hmeas_S' (measurableSet_singleton (k - i)))
    have hindep_0_S' : IndepFun (X 0) S' μ := by
      have hsub : IndepFun (X 0) (∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), X i) μ :=
        (hindep.indepFun_finsetSum_of_notMem hmeas (Finset.notMem_erase 0 Finset.univ)).symm
      have hS'_eq : (∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), X i) = S' := by
        ext ω
        simp only [Finset.sum_apply, S']
        have h1 := Fin.sum_univ_succ (fun i => X i ω)
        have h2 := Finset.add_sum_erase Finset.univ (fun i => X i ω) (Finset.mem_univ (0 : Fin (n + 1)))
        omega
      rwa [hS'_eq] at hsub
    have hμ_sum : μ {ω | (∑ i : Fin (n + 1), X i ω) = k} =
        ∑ i ∈ Finset.range (k + 1), μ {ω | X 0 ω = i} * μ {ω | S' ω = k - i} := by
      rw [hsplit, measure_biUnion_finset hdisj (fun i _ => hmeas_set i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact hindep_0_S'.measure_inter_preimage_eq_mul _ _
        (measurableSet_singleton i) (measurableSet_singleton (k - i))
    have hμ_ne_top : ∀ i ∈ Finset.range (k + 1),
        μ {ω | X 0 ω = i} * μ {ω | S' ω = k - i} ≠ ⊤ := fun i _ =>
      ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)
    rw [hμ_sum, ENNReal.toReal_sum hμ_ne_top]
    simp_rw [ENNReal.toReal_mul]
    have hX0_pmf : ∀ i : ℕ, (μ {ω | X 0 ω = i}).toReal = bernPMF (p 0) i := fun i => by
      rcases i with _ | _ | i
      · have hcompl : {ω | X 0 ω = 0} = {ω | X 0 ω = 1}ᶜ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
          rcases h01 0 ω with h0 | h1
          · simp [h0]
          · simp [h1]
        have hmeas1 : MeasurableSet {ω | X 0 ω = 1} := hmeas 0 (measurableSet_singleton 1)
        rw [hcompl, measure_compl hmeas1 (measure_ne_top μ _),
          measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
          ENNReal.toReal_one, hprob 0, bernPMF]
      · exact hprob 0
      · have hempty : {ω | X 0 ω = i + 2} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rcases h01 0 ω with h0 | h1 <;> omega
        rw [hempty, measure_empty, ENNReal.toReal_zero, bernPMF]
    have hindep_succ : iIndepFun (fun i : Fin n => X i.succ) μ :=
      hindep.precomp (Fin.succ_injective n)
    have hih : ∀ j : ℕ, (μ {ω | S' ω = j}).toReal = poissonBinomialPMF (List.ofFn (fun i : Fin n => p i.succ)) j :=
      measure_sum_eq_poissonBinomialPMF (fun i => X i.succ) (fun i => p i.succ)
        hindep_succ (fun i => hmeas i.succ) (fun i => h01 i.succ) (fun i => hprob i.succ)
    rw [List.ofFn_succ, poissonBinomialPMF, conv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hX0_pmf i, hih (k - i)]

/-- **Le Cam's theorem (probability-space L¹ form)**: for mutually independent `{0, 1}`-valued
Bernoulli random variables `X : Fin n → Ω → ℕ` with success probabilities `p i = P(X i = 1)` on a
probability space `(Ω, μ)`,
`∑' k, |(μ {ω | (∑ i, X i ω) = k}).toReal - poisPMF (∑ i, p i) k| ≤ 2 * ∑ i, (p i) ^ 2`. -/
theorem le_cam_measure {n : ℕ} {X : Fin n → Ω → ℕ} {p : Fin n → ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hprob : ∀ i, (μ {ω | X i ω = 1}).toReal = p i) :
    (∑' k : ℕ, |(μ {ω | (∑ i, X i ω) = k}).toReal - poisPMF (∑ i, p i) k|) ≤
      2 * ∑ i, (p i) ^ 2 := by
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => by
    rw [← hprob i]
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩
  have heq := measure_sum_eq_poissonBinomialPMF X p hindep hmeas h01 hprob
  simp_rw [heq]
  exact le_cam_pmf hp

/-- **Le Cam's theorem (probability-space event / total-variation form)**: for mutually independent
`{0, 1}`-valued Bernoulli random variables `X : Fin n → Ω → ℕ` with `p i = P(X i = 1)`, for every
event `A : Set ℕ`,
`|(μ {ω | (∑ i, X i ω) ∈ A}).toReal - (ProbabilityTheory.poissonMeasure ⟨∑ i, p i, _⟩ A).toReal| ≤ ∑ i, (p i) ^ 2`. -/
theorem le_cam_measure_event {n : ℕ} {X : Fin n → Ω → ℕ} {p : Fin n → ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hprob : ∀ i, (μ {ω | X i ω = 1}).toReal = p i)
    (hlam_nn : 0 ≤ ∑ i, p i) (A : Set ℕ) :
    |(μ {ω | (∑ i, X i ω) ∈ A}).toReal -
      (ProbabilityTheory.poissonMeasure ⟨∑ i, p i, hlam_nn⟩ A).toReal| ≤
      ∑ i, (p i) ^ 2 := by
  classical
  let f : ℕ → ℝ := fun k => (μ {ω | (∑ i, X i ω) = k}).toReal
  let g : ℕ → ℝ := poisPMF (∑ i, p i)
  have hmeas_S : Measurable (fun ω => ∑ i, X i ω) := Finset.measurable_sum _ fun i _ => hmeas i
  have hf_eq := measure_sum_eq_poissonBinomialPMF X p hindep hmeas h01 hprob
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => by
    rw [← hprob i]
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩
  have hf_hasSum : HasSum f 1 := by
    have h1 := hasSum_poissonBinomialPMF (ps := List.ofFn p) (by
      intro q hq; rw [List.mem_ofFn] at hq; obtain ⟨i, rfl⟩ := hq; exact hp i)
    convert h1 using 1
    ext k; exact hf_eq k
  have hg_hasSum : HasSum g 1 := hasSum_poisPMF hlam_nn
  -- Express `P(S ∈ A)` as `∑' k, if k ∈ A then f k else 0`.
  have hμA : (μ {ω | (∑ i, X i ω) ∈ A}).toReal = ∑' k : ℕ, if k ∈ A then f k else 0 := by
    have hUnion : {ω | (∑ i, X i ω) ∈ A} = ⋃ k : ℕ, if k ∈ A then {ω | (∑ i, X i ω) = k} else ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hA
        exact ⟨∑ i, X i ω, by simp [hA]⟩
      · rintro ⟨k, hk⟩
        by_cases h : k ∈ A
        · simp only [h, ↓reduceIte, Set.mem_ofPred_eq] at hk
          rwa [hk]
        · simp [h] at hk
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ =>
        if k ∈ A then {ω | (∑ i, X i ω) = k} else ∅) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro ω hi hj
      by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A
      · simp only [hiA, hjA, ↓reduceIte, Set.mem_ofPred_eq] at hi hj
        exact hij (hi.symm.trans hj)
      · simp [hjA] at hj
      · simp [hiA] at hi
      · simp [hiA] at hi
    have hm : ∀ k : ℕ, MeasurableSet (if k ∈ A then {ω | (∑ i, X i ω) = k} else ∅) := fun k => by
      split_ifs
      · exact hmeas_S (measurableSet_singleton k)
      · exact MeasurableSet.empty
    rw [hUnion, measure_iUnion hdisj hm]
    have hterm_eq : ∀ k : ℕ, (μ (if k ∈ A then {ω | (∑ i, X i ω) = k} else ∅)).toReal =
        if k ∈ A then f k else 0 := fun k => by
      split_ifs <;> simp [f]
    have htsum_ne_top : (∑' k : ℕ, μ (if k ∈ A then {ω | (∑ i, X i ω) = k} else ∅)) ≠ ⊤ := by
      rw [← measure_iUnion hdisj hm]
      exact measure_ne_top μ _
    rw [ENNReal.tsum_toReal_eq (fun k => measure_ne_top μ _)]
    simp_rw [hterm_eq]
  have hpoisA : (ProbabilityTheory.poissonMeasure ⟨∑ i, p i, hlam_nn⟩ A).toReal =
      ∑' k : ℕ, if k ∈ A then g k else 0 := by
    let r : ℝ≥0 := ⟨∑ i, p i, hlam_nn⟩
    let ν := ProbabilityTheory.poissonMeasure r
    have hUnion : A = ⋃ k : ℕ, if k ∈ A then ({k} : Set ℕ) else ∅ := by
      ext k; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ =>
        if k ∈ A then ({k} : Set ℕ) else ∅) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro k hk1 hk2
      by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A
      · simp only [hiA, hjA, ↓reduceIte, Set.mem_singleton_iff] at hk1 hk2
        exact hij (hk1.symm.trans hk2)
      · simp [hjA] at hk2
      · simp [hiA] at hk1
      · simp [hiA] at hk1
    have hm : ∀ k : ℕ, MeasurableSet (if k ∈ A then ({k} : Set ℕ) else ∅) := fun k => by
      split_ifs <;> simp
    have hne_top : ∀ k : ℕ, ν (if k ∈ A then ({k} : Set ℕ) else ∅) ≠ ⊤ := fun k => by
      split_ifs
      · rw [show ν {k} = ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)) from
          ProbabilityTheory.poissonMeasure_singleton r k]
        exact ENNReal.ofReal_ne_top
      · simp
    change (ν A).toReal = _
    conv_lhs => rw [hUnion]
    rw [measure_iUnion hdisj hm, ENNReal.tsum_toReal_eq hne_top]
    congr 1; ext k
    by_cases hk : k ∈ A
    · simp only [hk, ↓reduceIte]
      rw [show ν {k} = ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)) from
        ProbabilityTheory.poissonMeasure_singleton r k, ENNReal.toReal_ofReal (by positivity)]
      rfl
    · simp [hk]
  -- Total variation identity: `|∑_{k ∈ A} (f k - g k)| ≤ (1 / 2) * ∑' k, |f k - g k|`.
  have hfA_summ : Summable (fun k => if k ∈ A then f k else 0) :=
    hf_hasSum.summable.of_nonneg_of_le
      (fun k => by by_cases h : k ∈ A <;> simp [h, f])
      (fun k => by by_cases h : k ∈ A <;> simp [h, f])
  have hgA_summ : Summable (fun k => if k ∈ A then g k else 0) :=
    hg_hasSum.summable.of_nonneg_of_le
      (fun k => by by_cases h : k ∈ A <;> simp [h, g, poisPMF_nonneg hlam_nn])
      (fun k => by by_cases h : k ∈ A <;> simp [h, g, poisPMF_nonneg hlam_nn])
  have hfAc_summ : Summable (fun k => if k ∉ A then f k else 0) :=
    hf_hasSum.summable.of_nonneg_of_le
      (fun k => by by_cases h : k ∈ A <;> simp [h, f])
      (fun k => by by_cases h : k ∈ A <;> simp [h, f])
  have hgAc_summ : Summable (fun k => if k ∉ A then g k else 0) :=
    hg_hasSum.summable.of_nonneg_of_le
      (fun k => by by_cases h : k ∈ A <;> simp [h, g, poisPMF_nonneg hlam_nn])
      (fun k => by by_cases h : k ∈ A <;> simp [h, g, poisPMF_nonneg hlam_nn])
  have hsum_A_Ac : (∑' k, ((if k ∈ A then f k else 0) - (if k ∈ A then g k else 0))) +
      (∑' k, ((if k ∉ A then f k else 0) - (if k ∉ A then g k else 0))) = 0 := by
    rw [← (hfA_summ.sub hgA_summ).tsum_add (hfAc_summ.sub hgAc_summ)]
    have hfun : (fun k => ((if k ∈ A then f k else 0) - (if k ∈ A then g k else 0)) +
        ((if k ∉ A then f k else 0) - (if k ∉ A then g k else 0))) = fun k => f k - g k := by
      ext k; by_cases h : k ∈ A <;> simp [h]
    rw [hfun, hf_hasSum.summable.tsum_sub hg_hasSum.summable, hf_hasSum.tsum_eq, hg_hasSum.tsum_eq, sub_self]
  have habs_A : |∑' k, ((if k ∈ A then f k else 0) - (if k ∈ A then g k else 0))| ≤
      ∑' k, if k ∈ A then |f k - g k| else 0 := by
    have hnorm := norm_tsum_le_tsum_norm (hfA_summ.sub hgA_summ).norm
    rw [Real.norm_eq_abs] at hnorm
    refine le_trans hnorm (le_of_eq ?_)
    congr 1; ext k; by_cases h : k ∈ A <;> simp [h]
  have habs_Ac : |∑' k, ((if k ∉ A then f k else 0) - (if k ∉ A then g k else 0))| ≤
      ∑' k, if k ∉ A then |f k - g k| else 0 := by
    have hnorm := norm_tsum_le_tsum_norm (hfAc_summ.sub hgAc_summ).norm
    rw [Real.norm_eq_abs] at hnorm
    refine le_trans hnorm (le_of_eq ?_)
    congr 1; ext k; by_cases h : k ∈ A <;> simp [h]
  have hsum_abs_split : (∑' k, if k ∈ A then |f k - g k| else 0) +
      (∑' k, if k ∉ A then |f k - g k| else 0) = ∑' k, |f k - g k| := by
    have hsA : Summable (fun k => if k ∈ A then |f k - g k| else 0) :=
      ((hf_hasSum.summable.sub hg_hasSum.summable).abs).of_nonneg_of_le
        (fun k => by by_cases h : k ∈ A <;> simp [h])
        (fun k => by by_cases h : k ∈ A <;> simp [h])
    have hsAc : Summable (fun k => if k ∉ A then |f k - g k| else 0) :=
      ((hf_hasSum.summable.sub hg_hasSum.summable).abs).of_nonneg_of_le
        (fun k => by by_cases h : k ∈ A <;> simp [h])
        (fun k => by by_cases h : k ∈ A <;> simp [h])
    rw [← hsA.tsum_add hsAc]
    congr 1; ext k; by_cases h : k ∈ A <;> simp [h]
  have heq_abs : |∑' k, ((if k ∈ A then f k else 0) - (if k ∈ A then g k else 0))| =
      |∑' k, ((if k ∉ A then f k else 0) - (if k ∉ A then g k else 0))| := by
    have hneg : (∑' k, ((if k ∉ A then f k else 0) - (if k ∉ A then g k else 0))) =
        -(∑' k, ((if k ∈ A then f k else 0) - (if k ∈ A then g k else 0))) := by linarith
    rw [hneg, abs_neg]
  have hle_half : |∑' k, ((if k ∈ A then f k else 0) - (if k ∈ A then g k else 0))| ≤
      (1 / 2 : ℝ) * ∑' k, |f k - g k| := by linarith
  rw [hμA, hpoisA, ← hfA_summ.tsum_sub hgA_summ]
  have hle_cam := le_cam_measure hindep hmeas h01 hprob
  linarith

end MeasureSpace

end LeCam

end
