module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Boltzmann's H-Theorem

This file formalizes **Boltzmann's H-theorem** (Q899853) in both discrete time and
continuous time on a finite state space `ι`:

- `HTheorem.relEntropy`: Kullback-Leibler / relative entropy `H(p ‖ π) = ∑ i, p i * log (p i / π i)`.
- `HTheorem.shannonEntropy`: Shannon entropy `S(p) = - ∑ i, p i * log (p i)`.
- `HTheorem.discrete_h_theorem`: for any row-stochastic matrix `P` with positive stationary
  distribution `π`, `relEntropy (stepDist p P) π ≤ relEntropy p π`.
- `HTheorem.doubly_stochastic_entropy_nondecreasing`: for any doubly stochastic matrix `P`,
  Shannon entropy is non-decreasing: `shannonEntropy p ≤ shannonEntropy (stepDist p P)`.
- `HTheorem.boltzmannH`: Boltzmann's H-functional `H(t) = ∑ i, p t i * log (p t i)`.
- `HTheorem.continuous_h_theorem_deriv`: for a symmetric nonnegative rate matrix `W` and
  a solution `p` of the master equation `p'_i = ∑ j, W i j * (p_j - p_i)`,
  `HasDerivAt (boltzmannH p) (-1/2 * ∑ i, ∑ j, W i j * (p_i - p_j) * (log p_i - log p_j)) t`.
- `HTheorem.continuous_h_theorem_nonpos` and `HTheorem.continuous_h_theorem_antitone`:
  `dH/dt ≤ 0` and `t₁ ≤ t₂ → boltzmannH p t₂ ≤ boltzmannH p t₁`.
- `HTheorem.continuous_h_theorem_eq_iff`: `dH/dt = 0 ↔ ∀ i j, 0 < W i j → p t i = p t j`.
-/

namespace HTheorem

public section

/-- Relative entropy (Kullback-Leibler divergence) `H(p ‖ π) = ∑ i, p i * log (p i / π i)`. -/
noncomputable def relEntropy {ι : Type*} [Fintype ι] (p π : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * Real.log (p i / π i)

/-- Shannon entropy `S(p) = - ∑ i, p i * log (p i)`. -/
noncomputable def shannonEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  -∑ i : ι, p i * Real.log (p i)

/-- One discrete-time Markov step `q_j = ∑ i, p_i * P_{ij}`. -/
def stepDist {ι : Type*} [Fintype ι] (p : ι → ℝ) (P : ι → ι → ℝ) (j : ι) : ℝ :=
  ∑ i : ι, p i * P i j

/-- Boltzmann's H-functional `H(t) = ∑ i, p t i * log (p t i)`. -/
noncomputable def boltzmannH {ι : Type*} [Fintype ι] (p : ℝ → ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i : ι, p t i * Real.log (p t i)

end

private lemma stepDist_pos {ι : Type*} [Fintype ι] {p π : ι → ℝ} {P : ι → ι → ℝ}
    (hp : ∀ i, 0 < p i) (hπ : ∀ i, 0 < π i) (hP_nonneg : ∀ i j, 0 ≤ P i j)
    (hstat : ∀ j, ∑ i, π i * P i j = π j) (j : ι) :
    0 < stepDist p P j := by
  have hpos_term : ∃ i, 0 < π i * P i j := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ i, π i * P i j ≤ 0 := Finset.sum_nonpos fun i _ => hnone i
    linarith [hstat j, hπ j]
  rcases hpos_term with ⟨i₀, hi₀⟩
  have hP0 : 0 < P i₀ j := by
    by_contra hle
    push Not at hle
    have : π i₀ * P i₀ j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hπ i₀)) hle
    linarith
  have hterm0 : 0 < p i₀ * P i₀ j := mul_pos (hp i₀) hP0
  have hle : p i₀ * P i₀ j ≤ ∑ i, p i * P i j := by
    refine Finset.single_le_sum (fun i _ => mul_nonneg (le_of_lt (hp i)) (hP_nonneg i j))
      (Finset.mem_univ i₀)
  exact lt_of_lt_of_le hterm0 hle

/-- **Discrete-time Boltzmann H-theorem**: for any row-stochastic transition matrix `P` with
positive stationary distribution `π`, relative entropy `H(p ‖ π)` is non-increasing:
`relEntropy (stepDist p P) π ≤ relEntropy p π`. -/
public theorem discrete_h_theorem {ι : Type*} [Fintype ι]
    (p π : ι → ℝ) (P : ι → ι → ℝ)
    (hp : ∀ i, 0 < p i) (hπ : ∀ i, 0 < π i)
    (hP_nonneg : ∀ i j, 0 ≤ P i j) (hP_row : ∀ i, ∑ j, P i j = 1)
    (hstat : ∀ j, ∑ i, π i * P i j = π j) :
    relEntropy (stepDist p P) π ≤ relEntropy p π := by
  let q := stepDist p P
  have hq : ∀ j, 0 < q j := fun j => stepDist_pos hp hπ hP_nonneg hstat j
  have hdiff : relEntropy q π - relEntropy p π =
      ∑ i, ∑ j, p i * P i j * Real.log ((q j / π j) / (p i / π i)) := by
    unfold relEntropy
    have h1 : ∑ j, q j * Real.log (q j / π j) =
        ∑ i, ∑ j, p i * P i j * Real.log (q j / π j) := by
      simp only [q, stepDist, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have h2 : ∑ i, p i * Real.log (p i / π i) =
        ∑ i, ∑ j, p i * P i j * Real.log (p i / π i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]
      have : ∑ j, p i * P i j = p i := by
        rw [← Finset.mul_sum, hP_row i, mul_one]
      rw [this]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_sub, ← Real.log_div (ne_of_gt (div_pos (hq j) (hπ j)))
      (ne_of_gt (div_pos (hp i) (hπ i)))]
  have hbound : ∑ i, ∑ j, p i * P i j * Real.log ((q j / π j) / (p i / π i)) ≤ 0 := by
    have hterm : ∀ i j, p i * P i j * Real.log ((q j / π j) / (p i / π i)) ≤
        (π i * P i j) * (q j / π j) - p i * P i j := by
      intro i j
      have hpos : 0 < (q j / π j) / (p i / π i) :=
        div_pos (div_pos (hq j) (hπ j)) (div_pos (hp i) (hπ i))
      have hlog : Real.log ((q j / π j) / (p i / π i)) ≤ (q j / π j) / (p i / π i) - 1 :=
        Real.log_le_sub_one_of_pos hpos
      have hmul : p i * P i j * Real.log ((q j / π j) / (p i / π i)) ≤
          p i * P i j * ((q j / π j) / (p i / π i) - 1) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg (le_of_lt (hp i)) (hP_nonneg i j))
      have heq : p i * P i j * ((q j / π j) / (p i / π i) - 1) =
          (π i * P i j) * (q j / π j) - p i * P i j := by
        have hp_ne : p i ≠ 0 := ne_of_gt (hp i)
        have hπi_ne : π i ≠ 0 := ne_of_gt (hπ i)
        have hπj_ne : π j ≠ 0 := ne_of_gt (hπ j)
        field_simp [hp_ne, hπi_ne, hπj_ne]
      linarith
    calc ∑ i, ∑ j, p i * P i j * Real.log ((q j / π j) / (p i / π i))
        ≤ ∑ i, ∑ j, ((π i * P i j) * (q j / π j) - p i * P i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (∑ i, ∑ j, (π i * P i j) * (q j / π j)) - (∑ i, ∑ j, p i * P i j) := by
          simp only [Finset.sum_sub_distrib]
      _ = 0 := by
          have hs1 : ∑ i, ∑ j, (π i * P i j) * (q j / π j) = ∑ j, q j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_mul, hstat j]
            have hπj_ne : π j ≠ 0 := ne_of_gt (hπ j)
            field_simp [hπj_ne]
          have hs2 : ∑ i, ∑ j, p i * P i j = ∑ j, q j := by
            rw [Finset.sum_comm]
            rfl
          rw [hs1, hs2, sub_self]
  linarith

/-- **Shannon entropy monotonicity for doubly stochastic matrices**: if `P` is doubly
stochastic, then `shannonEntropy p ≤ shannonEntropy (stepDist p P)`. -/
public theorem doubly_stochastic_entropy_nondecreasing {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (P : ι → ι → ℝ)
    (hp : ∀ i, 0 < p i)
    (hP_nonneg : ∀ i j, 0 ≤ P i j)
    (hP_row : ∀ i, ∑ j, P i j = 1)
    (hP_col : ∀ j, ∑ i, P i j = 1) :
    shannonEntropy p ≤ shannonEntropy (stepDist p P) := by
  have hrel := discrete_h_theorem p (fun _ => 1) P hp (fun _ => one_pos) hP_nonneg hP_row
    (fun j => by simpa using hP_col j)
  simp only [relEntropy, div_one] at hrel
  unfold shannonEntropy
  linarith

/-- **Continuous-time Boltzmann H-theorem (derivative identity)**: for a symmetric nonnegative
rate matrix `W` and a differentiable positive distribution `p : ℝ → ι → ℝ` satisfying the
master equation `dp t i = ∑ j, W i j * (p t j - p t i)`, the derivative of `H(t)` is
`-1/2 * ∑ i, ∑ j, W i j * (p t i - p t j) * (log (p t i) - log (p t j))`. -/
public theorem continuous_h_theorem_deriv {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (hW_symm : ∀ i j, W i j = W j i)
    (p dp : ℝ → ι → ℝ) (t : ℝ)
    (hp_pos : ∀ i, 0 < p t i)
    (hp_deriv : ∀ i, HasDerivAt (fun s => p s i) (dp t i) t)
    (hmaster : ∀ i, dp t i = ∑ j, W i j * (p t j - p t i)) :
    HasDerivAt (boltzmannH p)
      (-(1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (p t i - p t j) *
        (Real.log (p t i) - Real.log (p t j))) t := by
  have hterm : ∀ i : ι, HasDerivAt (fun s => p s i * Real.log (p s i))
      (dp t i * Real.log (p t i) + dp t i) t := by
    intro i
    have hlog : HasDerivAt (fun s => Real.log (p s i)) (dp t i / p t i) t :=
      (hp_deriv i).log (ne_of_gt (hp_pos i))
    have hmul := (hp_deriv i).mul hlog
    have heq : dp t i * Real.log (p t i) + p t i * (dp t i / p t i) =
        dp t i * Real.log (p t i) + dp t i := by
      have hp_ne : p t i ≠ 0 := ne_of_gt (hp_pos i)
      field_simp [hp_ne]
    rwa [heq] at hmul
  have hsum : HasDerivAt (boltzmannH p) (∑ i : ι, (dp t i * Real.log (p t i) + dp t i)) t := by
    unfold boltzmannH
    exact HasDerivAt.fun_sum fun i _ => hterm i
  have hzero_dp : ∑ i : ι, dp t i = 0 := by
    have hs : ∑ i : ι, dp t i = ∑ i : ι, ∑ j : ι, W i j * (p t j - p t i) :=
      Finset.sum_congr rfl fun i _ => hmaster i
    have hswap : ∑ i : ι, ∑ j : ι, W i j * (p t j - p t i) =
        -∑ i : ι, ∑ j : ι, W i j * (p t j - p t i) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hW_symm j i]
      ring
    linarith
  have hsym_log : 2 * (∑ i : ι, dp t i * Real.log (p t i)) =
      -∑ i : ι, ∑ j : ι, W i j * (p t i - p t j) * (Real.log (p t i) - Real.log (p t j)) := by
    have h1 : ∑ i : ι, dp t i * Real.log (p t i) =
        ∑ i : ι, ∑ j : ι, W i j * (p t j - p t i) * Real.log (p t i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmaster i, Finset.sum_mul]
    have h2 : ∑ i : ι, dp t i * Real.log (p t i) =
        -∑ i : ι, ∑ j : ι, W i j * (p t j - p t i) * Real.log (p t j) := by
      rw [h1]
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hW_symm j i]
      ring
    have hadd : 2 * (∑ i : ι, dp t i * Real.log (p t i)) =
        (∑ i : ι, ∑ j : ι, W i j * (p t j - p t i) * Real.log (p t i)) +
        (-∑ i : ι, ∑ j : ι, W i j * (p t j - p t i) * Real.log (p t j)) := by
      linarith
    rw [hadd, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hval : (∑ i : ι, (dp t i * Real.log (p t i) + dp t i)) =
      -(1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (p t i - p t j) *
        (Real.log (p t i) - Real.log (p t j)) := by
    rw [Finset.sum_add_distrib, hzero_dp, add_zero]
    linarith
  rwa [hval] at hsum

/-- The entropy production rate `-1/2 * ∑ i, ∑ j, W i j * (p_i - p_j) * (log p_i - log p_j)`
is nonpositive whenever `W i j ≥ 0` and `p_i > 0`. -/
public theorem continuous_h_theorem_nonpos {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (hW_nonneg : ∀ i j, 0 ≤ W i j)
    (q : ι → ℝ) (hq_pos : ∀ i, 0 < q i) :
    -(1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (q i - q j) * (Real.log (q i) - Real.log (q j)) ≤ 0 := by
  have hsum_nonneg : 0 ≤ ∑ i : ι, ∑ j : ι, W i j * (q i - q j) * (Real.log (q i) - Real.log (q j)) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hprod : 0 ≤ (q i - q j) * (Real.log (q i) - Real.log (q j)) := by
      rcases le_total (q i) (q j) with h | h
      · have hlog : Real.log (q i) ≤ Real.log (q j) := Real.log_le_log (hq_pos i) h
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr hlog)
      · have hlog : Real.log (q j) ≤ Real.log (q i) := Real.log_le_log (hq_pos j) h
        exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hlog)
    rw [mul_assoc]
    exact mul_nonneg (hW_nonneg i j) hprod
  linarith

/-- **Continuous-time Boltzmann H-theorem (monotonicity)**: along any solution of the master
equation with symmetric nonnegative rates `W`, Boltzmann's H-functional is non-increasing:
`t₁ ≤ t₂ → boltzmannH p t₂ ≤ boltzmannH p t₁`. -/
public theorem continuous_h_theorem_antitone {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (hW_nonneg : ∀ i j, 0 ≤ W i j) (hW_symm : ∀ i j, W i j = W j i)
    (p dp : ℝ → ι → ℝ)
    (hp_pos : ∀ t i, 0 < p t i)
    (hp_deriv : ∀ t i, HasDerivAt (fun s => p s i) (dp t i) t)
    (hmaster : ∀ t i, dp t i = ∑ j, W i j * (p t j - p t i)) :
    Antitone (boltzmannH p) := by
  refine antitone_of_hasDerivAt_nonpos
    (f' := fun t => -(1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (p t i - p t j) *
      (Real.log (p t i) - Real.log (p t j)))
    (fun t => continuous_h_theorem_deriv W hW_symm p dp t (hp_pos t) (hp_deriv t) (hmaster t))
    (fun t => continuous_h_theorem_nonpos W hW_nonneg (p t) (hp_pos t))

/-- **Equilibrium characterization**: the entropy production rate is zero if and only if
`p_i = p_j` for all pairs `(i, j)` with `W i j > 0`. -/
public theorem continuous_h_theorem_eq_iff {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (hW_nonneg : ∀ i j, 0 ≤ W i j)
    (q : ι → ℝ) (hq_pos : ∀ i, 0 < q i) :
    (-(1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (q i - q j) * (Real.log (q i) - Real.log (q j)) = 0) ↔
      ∀ i j, 0 < W i j → q i = q j := by
  have hterm_nonneg : ∀ i j : ι,
      0 ≤ W i j * (q i - q j) * (Real.log (q i) - Real.log (q j)) := by
    intro i j
    have hprod : 0 ≤ (q i - q j) * (Real.log (q i) - Real.log (q j)) := by
      rcases le_total (q i) (q j) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (Real.log_le_log (hq_pos i) h))
      · exact mul_nonneg (sub_nonneg.mpr h)
          (sub_nonneg.mpr (Real.log_le_log (hq_pos j) h))
    rw [mul_assoc]
    exact mul_nonneg (hW_nonneg i j) hprod
  constructor
  · intro hzero i j hWij
    have hsum : ∑ i, ∑ j, W i j * (q i - q j) * (Real.log (q i) - Real.log (q j)) = 0 := by
      linarith
    have hi : ∑ j, W i j * (q i - q j) * (Real.log (q i) - Real.log (q j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun l _ =>
        hterm_nonneg k l)).mp hsum i (Finset.mem_univ i)
    have hij : W i j * (q i - q j) * (Real.log (q i) - Real.log (q j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hterm_nonneg i l)).mp hi j
        (Finset.mem_univ j)
    rw [mul_assoc, mul_eq_zero] at hij
    rcases hij with hW0 | hlog0
    · linarith
    · rcases mul_eq_zero.mp hlog0 with hq0 | hlog
      · linarith
      · exact (Real.log_injOn_pos (hq_pos i) (hq_pos j)) (sub_eq_zero.mp hlog)
  · intro heq
    have hzero : ∀ i j : ι, W i j * (q i - q j) * (Real.log (q i) - Real.log (q j)) = 0 := by
      intro i j
      rcases eq_or_lt_of_le (hW_nonneg i j) with hW0 | hWpos
      · rw [← hW0]; simp
      · rw [heq i j hWpos, sub_self, mul_zero, zero_mul]
    simp [hzero]

end HTheorem
