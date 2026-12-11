module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Godunov's Theorem (Order Barrier Theorem)

This file formalizes **Godunov's theorem** (Q17017973) for linear one-step finite-difference
schemes approximating the linear advection equation `u_t + a u_x = 0` with Courant number
`ν = a Δt / Δx`.

## Main results

- `GodunovTheorem.applyScheme`: one step of a linear finite-difference scheme
  `u_j^{n+1} = ∑ k ∈ S, c k * u_{j + k}^n`.
- `GodunovTheorem.monotone_preserving_iff_nonneg`: a linear scheme preserves monotonicity of
  all monotone sequences `u : ℤ → ℝ` if and only if `∀ k ∈ S, 0 ≤ c k`.
- `GodunovTheorem.godunov_order_barrier`: any linear monotonicity-preserving scheme with
  non-integer Courant number `ν` (`∀ k : ℤ, (k : ℝ) ≠ ν`) cannot be second-order accurate.
- `GodunovTheorem.upwind_monotone_and_first_order`: for `0 ≤ ν ≤ 1`, the first-order upwind
  scheme is monotonicity-preserving and first-order accurate.
-/

namespace GodunovTheorem

public section

/-- One step of a linear finite-difference scheme with stencil `S : Finset ℤ` and
coefficients `c : ℤ → ℝ`: `(applyScheme S c u) j = ∑ k ∈ S, c k * u (j + k)`. -/
def applyScheme (S : Finset ℤ) (c : ℤ → ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑ k ∈ S, c k * u (j + k)

/-- A linear scheme `(S, c)` is monotonicity-preserving if it maps every monotone sequence
`u : ℤ → ℝ` to a monotone sequence. -/
def IsMonotonicityPreserving (S : Finset ℤ) (c : ℤ → ℝ) : Prop :=
  ∀ u : ℤ → ℝ, Monotone u → Monotone (applyScheme S c u)

/-- A linear scheme `(S, c)` is at least second-order accurate for Courant number `ν`
when its first three moments match the advection shift `x ↦ x - ν Δx`:
`∑ c_k = 1`, `∑ k * c_k = -ν`, and `∑ k^2 * c_k = ν^2`. -/
def IsOrderAtLeastTwo (S : Finset ℤ) (c : ℤ → ℝ) (ν : ℝ) : Prop :=
  (∑ k ∈ S, c k = 1) ∧
    (∑ k ∈ S, (k : ℝ) * c k = -ν) ∧
    (∑ k ∈ S, (k : ℝ) ^ 2 * c k = ν ^ 2)

end

/-- **Characterization of monotonicity-preserving linear schemes**: `applyScheme S c`
preserves monotonicity if and only if all stencil coefficients on `S` are nonnegative. -/
public theorem monotone_preserving_iff_nonneg (S : Finset ℤ) (c : ℤ → ℝ) :
    IsMonotonicityPreserving S c ↔ ∀ k ∈ S, 0 ≤ c k := by
  constructor
  · intro hmono k₀ hk₀
    let u : ℤ → ℝ := fun m => if k₀ < m then 1 else 0
    have hu : Monotone u := by
      intro m₁ m₂ hm
      dsimp only [u]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le h1 hm) h2
      · norm_num
      · exact le_rfl
    have hstep : applyScheme S c u 0 ≤ applyScheme S c u 1 := hmono u hu (by omega)
    have hdiff : applyScheme S c u 1 - applyScheme S c u 0 = c k₀ := by
      simp only [applyScheme, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [Finset.sum_eq_single k₀]
      · simp [u]
      · intro k _ hk
        dsimp only [u]
        have hlt : k < k₀ ∨ k₀ < k := lt_or_gt_of_ne hk
        rcases hlt with h | h
        · have h1 : ¬ k₀ < 1 + k := by omega
          have h2 : ¬ k₀ < k := by omega
          simp [h1, h2]
        · have h1 : k₀ < 1 + k := by omega
          have h2 : k₀ < k := by omega
          simp [h1, h2]
      · intro hnot
        exact absurd hk₀ hnot
    linarith
  · intro hc u hu i j hij
    refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_left (hu (by omega)) (hc k hk)

/-- A monotonicity-preserving linear scheme also preserves antitone sequences. -/
public theorem antitone_preserving_of_nonneg (S : Finset ℤ) (c : ℤ → ℝ)
    (hc : ∀ k ∈ S, 0 ≤ c k) {u : ℤ → ℝ} (hu : Antitone u) :
    Antitone (applyScheme S c u) := by
  intro i j hij
  refine Finset.sum_le_sum fun k hk => ?_
  exact mul_le_mul_of_nonneg_left (hu (by omega)) (hc k hk)

/-- **Godunov's order barrier theorem**: no monotonicity-preserving linear scheme with
non-integer Courant number `ν` (`∀ k : ℤ, (k : ℝ) ≠ ν`) can be second-order accurate. -/
public theorem godunov_order_barrier (S : Finset ℤ) (c : ℤ → ℝ) (ν : ℝ)
    (hν : ∀ k : ℤ, (k : ℝ) ≠ ν) :
    ¬ (IsMonotonicityPreserving S c ∧ IsOrderAtLeastTwo S c ν) := by
  rintro ⟨hmono, h0, h1, h2⟩
  have hc : ∀ k ∈ S, 0 ≤ c k := (monotone_preserving_iff_nonneg S c).mp hmono
  have hsq_sum : ∑ k ∈ S, c k * ((k : ℝ) + ν) ^ 2 = 0 := by
    have hexp : ∀ k ∈ S, c k * ((k : ℝ) + ν) ^ 2 =
        (k : ℝ) ^ 2 * c k + 2 * ν * ((k : ℝ) * c k) + ν ^ 2 * c k := fun k _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, h2, h1, h0]
    ring
  have hterm_nonneg : ∀ k ∈ S, 0 ≤ c k * ((k : ℝ) + ν) ^ 2 := fun k hk =>
    mul_nonneg (hc k hk) (sq_nonneg _)
  have hterm_zero : ∀ k ∈ S, c k * ((k : ℝ) + ν) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsq_sum
  have hc_zero : ∀ k ∈ S, c k = 0 := by
    intro k hk
    have hk_ne : (k : ℝ) + ν ≠ 0 := by
      intro heq
      apply hν (-k)
      push_cast
      linarith
    have hsq_ne : ((k : ℝ) + ν) ^ 2 ≠ 0 := pow_ne_zero 2 hk_ne
    exact (mul_eq_zero.mp (hterm_zero k hk)).resolve_right hsq_ne
  have hsum_zero : ∑ k ∈ S, c k = 0 := Finset.sum_eq_zero hc_zero
  linarith

/-- For Courant number `0 ≤ ν ≤ 1`, the first-order upwind scheme (`c (-1) = ν`, `c 0 = 1 - ν`)
is monotonicity-preserving and first-order accurate. -/
public theorem upwind_monotone_and_first_order (ν : ℝ) (h0 : 0 ≤ ν) (h1 : ν ≤ 1) :
    let S : Finset ℤ := {-1, 0}
    let c : ℤ → ℝ := fun k => if k = -1 then ν else if k = 0 then 1 - ν else 0
    IsMonotonicityPreserving S c ∧
      (∑ k ∈ S, c k = 1) ∧
      (∑ k ∈ S, (k : ℝ) * c k = -ν) := by
  intro S c
  have hne : (-1 : ℤ) ≠ 0 := by decide
  refine ⟨(monotone_preserving_iff_nonneg S c).mpr ?_, ?_, ?_⟩
  · intro k hk
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp [c]; exact h0
    · simp [c]; linarith
  · simp [S, c, hne]
  · simp [S, c, hne]

end GodunovTheorem
