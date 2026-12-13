module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace RCAT

open scoped BigOperators

/-- An active CTMC agent `P` on state space `S₁` with internal transition rates `intRate`
and active action-`a` transition rates `actRate`. -/
structure ActiveAgent (S₁ : Type*) where
  intRate : S₁ → S₁ → ℝ
  actRate : S₁ → S₁ → ℝ

/-- A passive CTMC agent `Q` on state space `S₂` with internal transition rates `intRate`
and passive action-`a` transition probabilities `pasProb` (summing to `1` from each state). -/
structure PassiveAgent (S₂ : Type*) [Fintype S₂] where
  intRate : S₂ → S₂ → ℝ
  pasProb : S₂ → S₂ → ℝ
  pasProb_sum : ∀ j, ∑ j' : S₂, pasProb j j' = 1

/-- Global balance condition for a transition rate matrix `q : S → S → ℝ`
and distribution `π : S → ℝ`. -/
def IsStationary {S : Type*} [Fintype S] (q : S → S → ℝ) (π : S → ℝ) : Prop :=
  ∀ s : S, ∑ s' : S, π s' * q s' s = π s * ∑ s' : S, q s s'

/-- Total transition rate of the active agent `P`: `qP i i' = intRate i i' + actRate i i'`. -/
def ActiveAgent.totalRate {S₁ : Type*} (P : ActiveAgent S₁) (i i' : S₁) : ℝ :=
  P.intRate i i' + P.actRate i i'

/-- Total transition rate of the passive agent `Q` instantiated with rate `x`:
`qQ x j j' = intRate j j' + x * pasProb j j'`. -/
def PassiveAgent.instRate {S₂ : Type*} [Fintype S₂] (Q : PassiveAgent S₂) (x : ℝ) (j j' : S₂) : ℝ :=
  Q.intRate j j' + x * Q.pasProb j j'

/-- Synchronized product CTMC `P ⋈_a Q` on `S₁ × S₂`:
internal transitions of `P` and `Q` occur independently, while active `a`-transitions
`i → i'` in `P` synchronize with passive `a`-transitions `j → j'` in `Q` at rate
`P.actRate i i' * Q.pasProb j j'`. -/
def syncRate {S₁ S₂ : Type*} [Fintype S₂] [DecidableEq S₁] [DecidableEq S₂]
    (P : ActiveAgent S₁) (Q : PassiveAgent S₂) (p₁ p₂ : S₁ × S₂) : ℝ :=
  (if p₁.2 = p₂.2 then P.intRate p₁.1 p₂.1 else 0) +
    (if p₁.1 = p₂.1 then Q.intRate p₁.2 p₂.2 else 0) +
    P.actRate p₁.1 p₂.1 * Q.pasProb p₁.2 p₂.2

/-- Product-form distribution `(i, j) ↦ πP i * πQ j`. -/
def prodDist {S₁ S₂ : Type*} (πP : S₁ → ℝ) (πQ : S₂ → ℝ) (p : S₁ × S₂) : ℝ :=
  πP p.1 * πQ p.2

/-- If `πP` and `πQ` sum to `1`, then `prodDist πP πQ` sums to `1`. -/
theorem prodDist_sum_eq_one {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    {πP : S₁ → ℝ} {πQ : S₂ → ℝ} (hP : ∑ i, πP i = 1) (hQ : ∑ j, πQ j = 1) :
    ∑ p : S₁ × S₂, prodDist πP πQ p = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [prodDist, ← Finset.mul_sum, hQ, mul_one, hP]

/-- **Harrison's Reversed Compound Agent Theorem (RCAT) balance identity**:
For any distributions `πP`, `πQ` satisfying global balance on `P` and `Q(x)` respectively,
the inflow minus outflow of `prodDist πP πQ` in `P ⋈_a Q` at `(i, j)` factors as
`(∑ i', πP i' * P.actRate i' i - x * πP i) * (∑ j', πQ j' * Q.pasProb j' j - πQ j)`. -/
theorem rcat_balance_identity {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    [DecidableEq S₁] [DecidableEq S₂]
    (P : ActiveAgent S₁) (Q : PassiveAgent S₂) (x : ℝ)
    {πP : S₁ → ℝ} {πQ : S₂ → ℝ}
    (hP_bal : IsStationary P.totalRate πP)
    (hQ_bal : IsStationary (Q.instRate x) πQ) (i : S₁) (j : S₂) :
    (∑ p' : S₁ × S₂, prodDist πP πQ p' * syncRate P Q p' (i, j)) -
        prodDist πP πQ (i, j) * ∑ p' : S₁ × S₂, syncRate P Q (i, j) p' =
      ((∑ i' : S₁, πP i' * P.actRate i' i) - x * πP i) *
        ((∑ j' : S₂, πQ j' * Q.pasProb j' j) - πQ j) := by
  have hP_i := hP_bal i
  have hQ_j := hQ_bal j
  simp only [ActiveAgent.totalRate, PassiveAgent.instRate, mul_add, Finset.sum_add_distrib] at hP_i hQ_j
  have hQ_pas : ∑ j' : S₂, Q.pasProb j j' = 1 := Q.pasProb_sum j
  have hxQ : ∑ j' : S₂, x * Q.pasProb j j' = x := by
    rw [← Finset.mul_sum, hQ_pas, mul_one]
  rw [hxQ] at hQ_j
  have h_inflow :
      ∑ p' : S₁ × S₂, prodDist πP πQ p' * syncRate P Q p' (i, j) =
        πQ j * (∑ i' : S₁, πP i' * P.intRate i' i) +
          πP i * (∑ j' : S₂, πQ j' * Q.intRate j' j) +
          (∑ i' : S₁, πP i' * P.actRate i' i) * (∑ j' : S₂, πQ j' * Q.pasProb j' j) := by
    rw [Fintype.sum_prod_type]
    simp only [prodDist, syncRate, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ i' : S₁, ∑ j' : S₂, πP i' * πQ j' * (if j' = j then P.intRate i' i else 0)) =
        πQ j * ∑ i' : S₁, πP i' * P.intRate i' i := by
      simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      ring
    have h2 : (∑ i' : S₁, ∑ j' : S₂, πP i' * πQ j' * (if i' = i then Q.intRate j' j else 0)) =
        πP i * ∑ j' : S₂, πQ j' * Q.intRate j' j := by
      rw [Finset.sum_comm]
      simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      ring
    have h3 : (∑ i' : S₁, ∑ j' : S₂, πP i' * πQ j' * (P.actRate i' i * Q.pasProb j' j)) =
        (∑ i' : S₁, πP i' * P.actRate i' i) * (∑ j' : S₂, πQ j' * Q.pasProb j' j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => by ring
    rw [h1, h2, h3]
  have h_outflow :
      prodDist πP πQ (i, j) * ∑ p' : S₁ × S₂, syncRate P Q (i, j) p' =
        πQ j * (πP i * ∑ i' : S₁, P.intRate i i') +
          πP i * (πQ j * ∑ j' : S₂, Q.intRate j j') +
          πQ j * (πP i * ∑ i' : S₁, P.actRate i i') := by
    rw [Fintype.sum_prod_type]
    simp only [prodDist, syncRate, Finset.sum_add_distrib]
    have h1 : (∑ i' : S₁, ∑ j' : S₂, if j = j' then P.intRate i i' else 0) =
        ∑ i' : S₁, P.intRate i i' := by
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h2 : (∑ i' : S₁, ∑ j' : S₂, if i = i' then Q.intRate j j' else 0) =
        ∑ j' : S₂, Q.intRate j j' := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h3 : (∑ i' : S₁, ∑ j' : S₂, P.actRate i i' * Q.pasProb j j') =
        ∑ i' : S₁, P.actRate i i' := by
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [← Finset.mul_sum, hQ_pas, mul_one]
    rw [h1, h2, h3]
    ring
  rw [h_inflow, h_outflow]
  have hP_int : ∑ i' : S₁, πP i' * P.intRate i' i =
      πP i * ∑ i' : S₁, P.intRate i i' + πP i * ∑ i' : S₁, P.actRate i i' -
        ∑ i' : S₁, πP i' * P.actRate i' i := by
    linear_combination hP_i
  have hQ_int : ∑ j' : S₂, πQ j' * Q.intRate j' j =
      πQ j * ∑ j' : S₂, Q.intRate j j' + πQ j * x -
        ∑ j' : S₂, πQ j' * (x * Q.pasProb j' j) := by
    linear_combination hQ_j
  have hQx : ∑ j' : S₂, πQ j' * (x * Q.pasProb j' j) =
      x * ∑ j' : S₂, πQ j' * Q.pasProb j' j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => by ring
  rw [hP_int, hQ_int, hQx]
  ring

/-- **Harrison's Reversed Compound Agent Theorem (RCAT)**:
If `πP` is stationary for `P` and every state `i` has total reversed active `a`-rate `x`
(`∑ i', πP i' * P.actRate i' i = x * πP i`), and `πQ` is stationary for `Q` instantiated
with rate `x`, then `prodDist πP πQ` is stationary for the synchronized product CTMC `P ⋈_a Q`. -/
theorem rcat {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂] [DecidableEq S₁] [DecidableEq S₂]
    (P : ActiveAgent S₁) (Q : PassiveAgent S₂) (x : ℝ)
    {πP : S₁ → ℝ} {πQ : S₂ → ℝ}
    (hP_bal : IsStationary P.totalRate πP)
    (hP_rev : ∀ i : S₁, ∑ i' : S₁, πP i' * P.actRate i' i = x * πP i)
    (hQ_bal : IsStationary (Q.instRate x) πQ) :
    IsStationary (syncRate P Q) (prodDist πP πQ) := by
  rintro ⟨i, j⟩
  have hid := rcat_balance_identity P Q x hP_bal hQ_bal i j
  rw [hP_rev i, sub_self, zero_mul] at hid
  exact sub_eq_zero.mp hid

end RCAT
