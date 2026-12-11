module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Price's Theorem (The Price Equation)

This file formalizes **Price's theorem (the Price equation)** (1970) from evolutionary biology and
probability theory, decomposing the mean change in a trait between ancestral and descendant
populations into a **selection** term (covariance between fitness and trait) and a **transmission**
term (fitness-weighted expected change in trait):

$$\bar{w}\,\Delta\bar{z} = \operatorname{Cov}(w, z) + \mathbb{E}[w\,\Delta z].$$

## Main results

### Finite-population form
* `PriceEquation.price_equation_finite`: for any finite population `s : Finset ι` with weights
  `∑ i ∈ s, q i = 1` and nonzero mean fitness `w_bar = ∑ i ∈ s, q i * w i`,
  `w_bar * (z'_bar - z_bar) = Cov(w, z) + E[w * Δz]`.
* `PriceEquation.price_equation_finite_div`: divided form `z'_bar - z_bar = Cov(w, z) / w_bar + E[w * Δz] / w_bar`.
* `PriceEquation.fisher_fundamental_theorem_finite`: **Fisher's fundamental theorem of natural
  selection** specialization (`z = z' = w`), giving `w_bar * (w'_bar - w_bar) = Var(w)` and
  non-negativity of mean fitness change when `0 ≤ q` and `0 < w_bar`.
* `PriceEquation.price_equation_multilevel`: **recursive multi-level Price equation**, decomposing
  `W_bar * (Z'_bar - Z_bar)` into between-group selection covariance, expected within-group
  selection covariance, and expected transmission bias.

### Measure-theoretic / probability-space form
* `PriceEquation.covariance_eq_sub_of_integrable`: `cov[w, z; μ] = E[w * z] - E[w] * E[z]` under
  integrability of `w`, `z`, and `w * z`.
* `PriceEquation.price_equation_prob`: measure-theoretic Price equation on any probability space
  `(Ω, m₀, μ)` using `ProbabilityTheory.covariance`.
* `PriceEquation.price_equation_prob_div`: divided probability-space form.
* `PriceEquation.fisher_fundamental_theorem_prob`: probability-space Fisher specialization using
  `ProbabilityTheory.covariance w w μ`.
-/

public section

namespace PriceEquation

open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

section FinitePopulation

variable {ι γ : Type*}

private lemma sum_cov_eq_sub (s : Finset ι) (q w z : ι → ℝ)
    (hq : ∑ i ∈ s, q i = 1) :
    let w_bar := ∑ i ∈ s, q i * w i
    let z_bar := ∑ i ∈ s, q i * z i
    ∑ i ∈ s, q i * (w i - w_bar) * (z i - z_bar) =
      (∑ i ∈ s, q i * w i * z i) - w_bar * z_bar := by
  intro w_bar z_bar
  have h1 : ∀ i ∈ s, q i * (w i - w_bar) * (z i - z_bar) =
      q i * w i * z i - w_bar * (q i * z i) - z_bar * (q i * w i) + (w_bar * z_bar) * q i := by
    intro i _
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hq]
  change (∑ i ∈ s, q i * w i * z i) - w_bar * z_bar - z_bar * w_bar + w_bar * z_bar * 1 =
    (∑ i ∈ s, q i * w i * z i) - w_bar * z_bar
  ring

/-- **Price's equation (finite population form)**:
for a finite population `s : Finset ι` with frequency weights `q` summing to `1`, fitnesses `w`
with nonzero mean `w_bar`, ancestral trait values `z`, and descendant trait values `z'`,
`w_bar * (z'_bar - z_bar) = Cov(w, z) + E[w * Δz]`. -/
theorem price_equation_finite (s : Finset ι) (q w z z' : ι → ℝ)
    (hq : ∑ i ∈ s, q i = 1) (hw : ∑ i ∈ s, q i * w i ≠ 0) :
    let w_bar := ∑ i ∈ s, q i * w i
    let z_bar := ∑ i ∈ s, q i * z i
    let z'_bar := ∑ i ∈ s, (q i * w i / w_bar) * z' i
    w_bar * (z'_bar - z_bar) =
      (∑ i ∈ s, q i * (w i - w_bar) * (z i - z_bar)) +
        ∑ i ∈ s, q i * w i * (z' i - z i) := by
  intro w_bar z_bar z'_bar
  have hcov := sum_cov_eq_sub s q w z hq
  dsimp only at hcov
  have hmul : w_bar * z'_bar = ∑ i ∈ s, q i * w i * z' i := by
    have hw' : w_bar ≠ 0 := hw
    dsimp only [z'_bar]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hw']
  have htrans : ∑ i ∈ s, q i * w i * (z' i - z i) =
      (∑ i ∈ s, q i * w i * z' i) - ∑ i ∈ s, q i * w i * z i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [mul_sub, hmul, hcov, htrans]
  ring

/-- **Price's equation (finite population, divided form)**:
`z'_bar - z_bar = Cov(w, z) / w_bar + E[w * Δz] / w_bar`. -/
theorem price_equation_finite_div (s : Finset ι) (q w z z' : ι → ℝ)
    (hq : ∑ i ∈ s, q i = 1) (hw : ∑ i ∈ s, q i * w i ≠ 0) :
    let w_bar := ∑ i ∈ s, q i * w i
    let z_bar := ∑ i ∈ s, q i * z i
    let z'_bar := ∑ i ∈ s, (q i * w i / w_bar) * z' i
    z'_bar - z_bar =
      (∑ i ∈ s, q i * (w i - w_bar) * (z i - z_bar)) / w_bar +
        (∑ i ∈ s, q i * w i * (z' i - z i)) / w_bar := by
  intro w_bar z_bar z'_bar
  have h := price_equation_finite s q w z z' hq hw
  dsimp only at h
  rw [← add_div, eq_div_iff hw, mul_comm]
  exact h

/-- **Fisher's fundamental theorem of natural selection (finite-population specialization of
Price's equation)**: when `z = z' = w` (fitness itself is the perfectly heritable trait),
`w_bar * (w'_bar - w_bar) = Var(w)`. -/
theorem fisher_fundamental_theorem_finite (s : Finset ι) (q w : ι → ℝ)
    (hq : ∑ i ∈ s, q i = 1) (hw : ∑ i ∈ s, q i * w i ≠ 0) :
    let w_bar := ∑ i ∈ s, q i * w i
    let w'_bar := ∑ i ∈ s, (q i * w i / w_bar) * w i
    w_bar * (w'_bar - w_bar) = ∑ i ∈ s, q i * (w i - w_bar) ^ 2 := by
  intro w_bar w'_bar
  have h := price_equation_finite s q w w w hq hw
  dsimp only at h
  have htrans : ∑ i ∈ s, q i * w i * (w i - w i) = 0 := by simp
  rw [htrans, add_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Non-negativity of mean fitness change under Fisher's specialization when weights are
nonnegative and mean fitness is positive. -/
theorem fisher_mean_fitness_nondecreasing (s : Finset ι) (q w : ι → ℝ)
    (hq_nonneg : ∀ i ∈ s, 0 ≤ q i) (hq : ∑ i ∈ s, q i = 1)
    (hw_pos : 0 < ∑ i ∈ s, q i * w i) :
    let w_bar := ∑ i ∈ s, q i * w i
    let w'_bar := ∑ i ∈ s, (q i * w i / w_bar) * w i
    w_bar ≤ w'_bar := by
  intro w_bar w'_bar
  have h := fisher_fundamental_theorem_finite s q w hq hw_pos.ne'
  dsimp only at h
  have hvar : 0 ≤ ∑ i ∈ s, q i * (w i - w_bar) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hq_nonneg i hi) (sq_nonneg _)
  nlinarith

/-- **Recursive multi-level Price equation**:
for a population partitioned into groups `g ∈ G` with group frequencies `Q g` (`∑ g ∈ G, Q g = 1`)
and within-group frequencies `q g i` (`∑ i ∈ s g, q g i = 1`), the total selection-plus-transmission
change decomposes into:
1. between-group selection covariance `Cov_G(W, Z)`,
2. expected within-group selection covariance `E_G[Cov_{s g}(w_g, z_g)]`, and
3. expected transmission bias `E_G[E_{s g}[w_g * Δz_g]]`. -/
theorem price_equation_multilevel (G : Finset γ) (s : γ → Finset ι)
    (Q : γ → ℝ) (q w z z' : γ → ι → ℝ)
    (hQ : ∑ g ∈ G, Q g = 1)
    (hq : ∀ g ∈ G, ∑ i ∈ s g, q g i = 1)
    (hW : ∀ g ∈ G, ∑ i ∈ s g, q g i * w g i ≠ 0)
    (hW_bar : ∑ g ∈ G, Q g * (∑ i ∈ s g, q g i * w g i) ≠ 0) :
    let W := fun g => ∑ i ∈ s g, q g i * w g i
    let Z := fun g => ∑ i ∈ s g, q g i * z g i
    let Z' := fun g => ∑ i ∈ s g, (q g i * w g i / W g) * z' g i
    let W_bar := ∑ g ∈ G, Q g * W g
    let Z_bar := ∑ g ∈ G, Q g * Z g
    let Z'_bar := ∑ g ∈ G, (Q g * W g / W_bar) * Z' g
    W_bar * (Z'_bar - Z_bar) =
      (∑ g ∈ G, Q g * (W g - W_bar) * (Z g - Z_bar)) +
      (∑ g ∈ G, Q g * ∑ i ∈ s g, q g i * (w g i - W g) * (z g i - Z g)) +
      (∑ g ∈ G, Q g * ∑ i ∈ s g, q g i * w g i * (z' g i - z g i)) := by
  intro W Z Z' W_bar Z_bar Z'_bar
  have houter := price_equation_finite G Q W Z Z' hQ hW_bar
  dsimp only at houter
  rw [houter, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hinner := price_equation_finite (s g) (q g) (w g) (z g) (z' g) (hq g hg) (hW g hg)
  dsimp only at hinner
  rw [mul_assoc, hinner, mul_add]

end FinitePopulation

section ProbabilitySpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Expansion `cov[w, z; μ] = E[w * z] - E[w] * E[z]` under integrability of `w`, `z`, and `w * z`. -/
theorem covariance_eq_sub_of_integrable [IsProbabilityMeasure μ] {w z : Ω → ℝ}
    (hw : Integrable w μ) (hz : Integrable z μ) (hwz : Integrable (fun ω => w ω * z ω) μ) :
    cov[w, z; μ] = (∫ ω, w ω * z ω ∂μ) - (∫ ω, w ω ∂μ) * (∫ ω, z ω ∂μ) := by
  set w_bar := ∫ ω, w ω ∂μ
  set z_bar := ∫ ω, z ω ∂μ
  have h1 : ∀ ω, (w ω - w_bar) * (z ω - z_bar) =
      w ω * z ω - w_bar * z ω - z_bar * w ω + w_bar * z_bar := fun ω => by ring
  unfold ProbabilityTheory.covariance
  change ∫ ω, (w ω - w_bar) * (z ω - z_bar) ∂μ = _
  simp_rw [h1]
  have hw_bar_z : Integrable (fun ω => w_bar * z ω) μ := hz.const_mul w_bar
  have hz_bar_w : Integrable (fun ω => z_bar * w ω) μ := hw.const_mul z_bar
  have h12 : Integrable (fun ω => w ω * z ω - w_bar * z ω) μ := hwz.sub hw_bar_z
  have h123 : Integrable (fun ω => w ω * z ω - w_bar * z ω - z_bar * w ω) μ := h12.sub hz_bar_w
  have hconst : Integrable (fun _ : Ω => w_bar * z_bar) μ := integrable_const _
  rw [integral_add h123 hconst, integral_sub h12 hz_bar_w, integral_sub hwz hw_bar_z,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  change (∫ ω, w ω * z ω ∂μ) - w_bar * z_bar - z_bar * w_bar + w_bar * z_bar =
    (∫ ω, w ω * z ω ∂μ) - w_bar * z_bar
  ring

/-- **Price's equation (measure-theoretic / probability-space form)**:
on any probability space `(Ω, m₀, μ)` with integrable fitness `w`, ancestral trait `z`,
and integrable products `w * z`, `w * z'`, and nonzero mean fitness `w_bar = ∫ ω, w ω ∂μ`,
`w_bar * (z'_bar - z_bar) = cov[w, z; μ] + ∫ ω, w ω * (z' ω - z ω) ∂μ`. -/
theorem price_equation_prob [IsProbabilityMeasure μ] {w z z' : Ω → ℝ}
    (hw : Integrable w μ) (hz : Integrable z μ)
    (hwz : Integrable (fun ω => w ω * z ω) μ)
    (hwz' : Integrable (fun ω => w ω * z' ω) μ)
    (hw_ne : ∫ ω, w ω ∂μ ≠ 0) :
    let w_bar := ∫ ω, w ω ∂μ
    let z_bar := ∫ ω, z ω ∂μ
    let z'_bar := ∫ ω, (w ω / w_bar) * z' ω ∂μ
    w_bar * (z'_bar - z_bar) =
      cov[w, z; μ] + ∫ ω, w ω * (z' ω - z ω) ∂μ := by
  intro w_bar z_bar z'_bar
  have hcov := covariance_eq_sub_of_integrable hw hz hwz
  have hmul : w_bar * z'_bar = ∫ ω, w ω * z' ω ∂μ := by
    have hw' : w_bar ≠ 0 := hw_ne
    dsimp only [z'_bar]
    rw [← integral_const_mul]
    congr 1
    ext ω
    field_simp [hw']
  have htrans : ∫ ω, w ω * (z' ω - z ω) ∂μ =
      (∫ ω, w ω * z' ω ∂μ) - ∫ ω, w ω * z ω ∂μ := by
    have hsub : (fun ω => w ω * (z' ω - z ω)) = fun ω => w ω * z' ω - w ω * z ω := by
      ext ω; ring
    rw [hsub, integral_sub hwz' hwz]
  rw [mul_sub, hmul, hcov, htrans]
  ring

/-- **Price's equation (probability-space, divided form)**:
`z'_bar - z_bar = cov[w, z; μ] / w_bar + (∫ ω, w ω * (z' ω - z ω) ∂μ) / w_bar`. -/
theorem price_equation_prob_div [IsProbabilityMeasure μ] {w z z' : Ω → ℝ}
    (hw : Integrable w μ) (hz : Integrable z μ)
    (hwz : Integrable (fun ω => w ω * z ω) μ)
    (hwz' : Integrable (fun ω => w ω * z' ω) μ)
    (hw_ne : ∫ ω, w ω ∂μ ≠ 0) :
    let w_bar := ∫ ω, w ω ∂μ
    let z_bar := ∫ ω, z ω ∂μ
    let z'_bar := ∫ ω, (w ω / w_bar) * z' ω ∂μ
    z'_bar - z_bar =
      cov[w, z; μ] / w_bar + (∫ ω, w ω * (z' ω - z ω) ∂μ) / w_bar := by
  intro w_bar z_bar z'_bar
  have h := price_equation_prob hw hz hwz hwz' hw_ne
  dsimp only at h
  rw [← add_div, eq_div_iff hw_ne, mul_comm]
  exact h

/-- **Fisher's fundamental theorem of natural selection (probability-space form)**:
for `z = z' = w` with `w ∈ L²(μ)` and nonzero mean fitness `w_bar`,
`w_bar * (w'_bar - w_bar) = Var[w; μ]`. -/
theorem fisher_fundamental_theorem_prob [IsProbabilityMeasure μ] {w : Ω → ℝ}
    (hw2 : MemLp w 2 μ) (hw_ne : ∫ ω, w ω ∂μ ≠ 0) :
    let w_bar := ∫ ω, w ω ∂μ
    let w'_bar := ∫ ω, (w ω / w_bar) * w ω ∂μ
    w_bar * (w'_bar - w_bar) = Var[w; μ] := by
  intro w_bar w'_bar
  have hw : Integrable w μ := hw2.integrable one_le_two
  have hww : Integrable (fun ω => w ω * w ω) μ := hw2.integrable_mul hw2
  have h := price_equation_prob hw hw hww hww hw_ne
  dsimp only at h
  have htrans : ∫ ω, w ω * (w ω - w ω) ∂μ = 0 := by simp
  rw [htrans, add_zero] at h
  rw [h, ← ProbabilityTheory.covariance_self hw2.aemeasurable]

end ProbabilitySpace

end PriceEquation

end
