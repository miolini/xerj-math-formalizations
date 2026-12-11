module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bishop–Cannings Theorem

This file formalizes the **Bishop–Cannings theorem** (1978) from evolutionary game theory for
finite symmetric two-player games.

## Main results

For a finite strategy set `ι` (`[Fintype ι] [DecidableEq ι]`) and payoff matrix
`A : Matrix ι ι ℝ`, with mixed strategies on the probability simplex `IsStrategy p`, expected
payoff `payoff A x y = ∑ i, ∑ j, x i * A i j * y j`, and evolutionarily stable strategies
`IsESS A p`:

* `BishopCannings.isESS_iff_invasion_barrier`: equivalence between the Maynard Smith–Price
  two-condition ESS definition and the uniform invasion-barrier definition.
* `BishopCannings.payoff_pure_eq_of_mem_support`: for any ESS (or symmetric Nash equilibrium) `p`
  and any pure strategy `i ∈ support p`, `payoff A (pureStrategy i) p = payoff A p p`.
* `BishopCannings.bishop_cannings_payoff`: **Bishop–Cannings theorem (Part 1)**: for any ESS `p`
  and any strategy `q` with `support q ⊆ support p`, `payoff A q p = payoff A p p`.
* `BishopCannings.bishop_cannings_not_subset`: **Bishop–Cannings theorem (Part 2)**: if `p` and
  `q` are distinct ESSs, then `¬(support p ⊆ support q)`.
* `BishopCannings.bishop_cannings_unique_of_support_subset`: if `p` and `q` are ESSs with
  `support p ⊆ support q`, then `p = q`.
* `BishopCannings.bishop_cannings_full_support_unique`: an interior (full-support) ESS is the
  unique ESS of the game.
-/

public section

namespace BishopCannings

open Finset

variable {ι : Type*} [Fintype ι]

/-- A mixed strategy on a finite action set `ι` is a probability distribution on `ι`. -/
@[expose] def IsStrategy (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The pure strategy placing probability `1` on action `i`. -/
@[expose] def pureStrategy [DecidableEq ι] (i : ι) : ι → ℝ :=
  fun j => if j = i then 1 else 0

/-- The support of a mixed strategy `p`: the set of pure actions played with nonzero probability. -/
@[expose] noncomputable def support (p : ι → ℝ) : Finset ι :=
  letI := Classical.decPred (fun i => p i ≠ 0)
  Finset.univ.filter fun i => p i ≠ 0

/-- Expected payoff `E(x, y) = ∑ i, ∑ j, x i * A i j * y j` of strategy `x` against `y`. -/
@[expose] def payoff (A : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

/-- A symmetric Nash equilibrium: `p` is a best response to itself. -/
@[expose] def IsNash (A : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  IsStrategy p ∧ ∀ q, IsStrategy q → payoff A q p ≤ payoff A p p

/-- An **Evolutionarily Stable Strategy (ESS)** (Maynard Smith & Price, 1973):
`p` is a mixed strategy such that for every alternative strategy `q ≠ p`, either
`E(q, p) < E(p, p)` (strict best response), or `E(q, p) = E(p, p)` and `E(q, q) < E(p, q)`
(stability against neutral mutants). -/
@[expose] def IsESS (A : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  IsStrategy p ∧ ∀ q, IsStrategy q → q ≠ p →
    payoff A q p < payoff A p p ∨
      (payoff A q p = payoff A p p ∧ payoff A q q < payoff A p q)

lemma isStrategy_pure [DecidableEq ι] (i : ι) : IsStrategy (pureStrategy i) := by
  refine ⟨fun j => ?_, ?_⟩
  · dsimp only [pureStrategy]; split_ifs <;> norm_num
  · simp [pureStrategy]

lemma mem_support_iff {p : ι → ℝ} {i : ι} : i ∈ support p ↔ p i ≠ 0 := by
  classical
  simp [support]

lemma pos_of_mem_support {p : ι → ℝ} (hp : IsStrategy p) {i : ι} (hi : i ∈ support p) :
    0 < p i :=
  lt_of_le_of_ne (hp.1 i) (Ne.symm (mem_support_iff.mp hi))

lemma IsESS.isNash {A : Matrix ι ι ℝ} {p : ι → ℝ} (h : IsESS A p) : IsNash A p := by
  refine ⟨h.1, fun q hq => ?_⟩
  by_cases hqp : q = p
  · rw [hqp]
  · rcases h.2 q hq hqp with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le

lemma payoff_pure_left [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) (y : ι → ℝ) :
    payoff A (pureStrategy i) y = ∑ j, A i j * y j := by
  unfold payoff pureStrategy
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma payoff_eq_sum_pure [DecidableEq ι] (A : Matrix ι ι ℝ) (x y : ι → ℝ) :
    payoff A x y = ∑ i, x i * payoff A (pureStrategy i) y := by
  simp_rw [payoff_pure_left]
  unfold payoff
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma payoff_add_right (A : Matrix ι ι ℝ) (x y z : ι → ℝ) :
    payoff A x (y + z) = payoff A x y + payoff A x z := by
  unfold payoff
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma payoff_smul_right (A : Matrix ι ι ℝ) (x y : ι → ℝ) (c : ℝ) :
    payoff A x (c • y) = c * payoff A x y := by
  unfold payoff
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Equivalence between the Maynard Smith–Price ESS definition and the invasion-barrier
characterization: `p` is an ESS iff for every mutant strategy `q ≠ p`, there exists `ε > 0` such
that `E(q, (1 - t) p + t q) < E(p, (1 - t) p + t q)` for all `t ∈ (0, ε)`. -/
theorem isESS_iff_invasion_barrier (A : Matrix ι ι ℝ) (p : ι → ℝ) :
    IsESS A p ↔ IsStrategy p ∧ ∀ q, IsStrategy q → q ≠ p →
      ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε →
        payoff A q ((1 - t) • p + t • q) < payoff A p ((1 - t) • p + t • q) := by
  have hexpand : ∀ q t : ι → ℝ, ∀ s : ℝ,
      payoff A t ((1 - s) • p + s • q) = (1 - s) * payoff A t p + s * payoff A t q := by
    intro q t s
    rw [payoff_add_right, payoff_smul_right, payoff_smul_right]
  constructor
  · rintro ⟨hp, hESS⟩
    refine ⟨hp, fun q hq hqp => ?_⟩
    rcases hESS q hq hqp with hlt | ⟨heq, hlt2⟩
    · set d₁ := payoff A p p - payoff A q p
      set d₂ := payoff A q q - payoff A p q
      have hd₁ : 0 < d₁ := sub_pos.mpr hlt
      by_cases hd₂ : d₂ ≤ 0
      · refine ⟨1, zero_lt_one, fun t ht0 ht1 => ?_⟩
        rw [hexpand, hexpand]
        nlinarith
      · push Not at hd₂
        refine ⟨d₁ / (d₁ + d₂), div_pos hd₁ (by linarith), fun t ht0 ht1 => ?_⟩
        rw [hexpand, hexpand]
        have hmul : t * (d₁ + d₂) < d₁ := (lt_div_iff₀ (by linarith)).mp ht1
        nlinarith
    · refine ⟨1, zero_lt_one, fun t ht0 _ => ?_⟩
      rw [hexpand, hexpand, heq]
      nlinarith
  · rintro ⟨hp, hbar⟩
    refine ⟨hp, fun q hq hqp => ?_⟩
    obtain ⟨ε, hε, ht⟩ := hbar q hq hqp
    have hle : payoff A q p ≤ payoff A p p := by
      by_contra hgt
      push Not at hgt
      set d₁ := payoff A q p - payoff A p p
      set d₂ := |payoff A p q - payoff A q q| + 1
      have hd₁ : 0 < d₁ := sub_pos.mpr hgt
      have hd₂ : 0 < d₂ := by positivity
      let t := min (ε / 2) (d₁ / (2 * (d₁ + d₂)))
      have ht0 : 0 < t := lt_min (half_pos hε) (div_pos hd₁ (by positivity))
      have htε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      have htd : t ≤ d₁ / (2 * (d₁ + d₂)) := min_le_right _ _
      have hmul : t * (2 * (d₁ + d₂)) ≤ d₁ := (le_div_iff₀ (by positivity)).mp htd
      have hstrict := ht t ht0 htε
      rw [hexpand, hexpand] at hstrict
      have habs : payoff A p q - payoff A q q ≤ d₂ := by
        dsimp only [d₂]; linarith [le_abs_self (payoff A p q - payoff A q q)]
      nlinarith
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      have hhalf := ht (ε / 2) (half_pos hε) (half_lt_self hε)
      rw [hexpand, hexpand, heq] at hhalf
      have hε2 : 0 < ε / 2 := half_pos hε
      nlinarith

/-- **Pure-strategy indifference on the support**: for any symmetric Nash equilibrium `p` and any
pure strategy `i ∈ support p`, `payoff A (pureStrategy i) p = payoff A p p`. -/
theorem payoff_pure_eq_of_mem_support_nash [DecidableEq ι] {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (hp : IsNash A p) {i : ι} (hi : i ∈ support p) :
    payoff A (pureStrategy i) p = payoff A p p := by
  have hle : ∀ j, payoff A (pureStrategy j) p ≤ payoff A p p :=
    fun j => hp.2 (pureStrategy j) (isStrategy_pure j)
  have hsum : ∑ j, p j * (payoff A p p - payoff A (pureStrategy j) p) = 0 := by
    have h1 : ∑ j, p j * (payoff A p p - payoff A (pureStrategy j) p) =
        (∑ j, p j) * payoff A p p - ∑ j, p j * payoff A (pureStrategy j) p := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hp.1.2, one_mul, ← payoff_eq_sum_pure, sub_self]
  have hnonneg : ∀ j ∈ (Finset.univ : Finset ι),
      0 ≤ p j * (payoff A p p - payoff A (pureStrategy j) p) :=
    fun j _ => mul_nonneg (hp.1.1 j) (sub_nonneg.mpr (hle j))
  have hterm : p i * (payoff A p p - payoff A (pureStrategy i) p) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
  have hpi : p i ≠ 0 := mem_support_iff.mp hi
  have hsub : payoff A p p - payoff A (pureStrategy i) p = 0 :=
    (mul_eq_zero.mp hterm).resolve_left hpi
  linarith

/-- **Pure-strategy indifference on the support of an ESS**: for any ESS `p` and `i ∈ support p`,
`payoff A (pureStrategy i) p = payoff A p p`. -/
theorem payoff_pure_eq_of_mem_support [DecidableEq ι] {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (hp : IsESS A p) {i : ι} (hi : i ∈ support p) :
    payoff A (pureStrategy i) p = payoff A p p :=
  payoff_pure_eq_of_mem_support_nash hp.isNash hi

/-- **Bishop–Cannings theorem (Part 1)**: for any symmetric Nash equilibrium `p` (in particular
any ESS) and any strategy `q` whose support is contained in `support p`,
`payoff A q p = payoff A p p`. -/
theorem bishop_cannings_payoff_nash {A : Matrix ι ι ℝ} {p q : ι → ℝ}
    (hp : IsNash A p) (hq : IsStrategy q) (hsupp : support q ⊆ support p) :
    payoff A q p = payoff A p p := by
  classical
  rw [payoff_eq_sum_pure]
  have hterm : ∀ i, q i * payoff A (pureStrategy i) p = q i * payoff A p p := by
    intro i
    by_cases hqi : q i = 0
    · simp [hqi]
    · have hi : i ∈ support p := hsupp (mem_support_iff.mpr hqi)
      rw [payoff_pure_eq_of_mem_support_nash hp hi]
  simp_rw [hterm, ← Finset.sum_mul, hq.2, one_mul]

/-- **Bishop–Cannings theorem (Part 1, ESS form)**: for any ESS `p` and any strategy `q` with
`support q ⊆ support p`, `payoff A q p = payoff A p p`. -/
theorem bishop_cannings_payoff {A : Matrix ι ι ℝ} {p q : ι → ℝ}
    (hp : IsESS A p) (hq : IsStrategy q) (hsupp : support q ⊆ support p) :
    payoff A q p = payoff A p p :=
  bishop_cannings_payoff_nash hp.isNash hq hsupp

/-- **Bishop–Cannings theorem (Part 2 — Support incomparability)**:
if `p` and `q` are distinct evolutionarily stable strategies, then `support p` is NOT a subset
of `support q`. -/
theorem bishop_cannings_not_subset {A : Matrix ι ι ℝ} {p q : ι → ℝ}
    (hp : IsESS A p) (hq : IsESS A q) (hne : p ≠ q) :
    ¬(support p ⊆ support q) := by
  intro hsupp
  have heq : payoff A p q = payoff A q q := bishop_cannings_payoff hq hp.1 hsupp
  have hlt : payoff A p p < payoff A q p := by
    rcases hq.2 p hp.1 hne with hlt1 | ⟨_, hlt2⟩
    · linarith
    · exact hlt2
  have hle : payoff A q p ≤ payoff A p p := hp.isNash.2 q hq.1
  linarith

/-- If `p` and `q` are ESSs with `support p ⊆ support q`, then `p = q`. -/
theorem bishop_cannings_unique_of_support_subset {A : Matrix ι ι ℝ} {p q : ι → ℝ}
    (hp : IsESS A p) (hq : IsESS A q) (hsupp : support p ⊆ support q) :
    p = q := by
  by_contra hne
  exact bishop_cannings_not_subset hp hq hne hsupp

/-- **Uniqueness of an interior (full-support) ESS**: if `p` is an ESS with `∀ i, 0 < p i`,
then `p` is the unique ESS of the game. -/
theorem bishop_cannings_full_support_unique {A : Matrix ι ι ℝ} {p q : ι → ℝ}
    (hp : IsESS A p) (hfull : ∀ i, 0 < p i) (hq : IsESS A q) :
    q = p := by
  refine bishop_cannings_unique_of_support_subset hq hp ?_
  intro i _
  exact mem_support_iff.mpr (hfull i).ne'

end BishopCannings

end
