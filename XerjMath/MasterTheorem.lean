module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Master Theorem (Analysis of Algorithms)

This file proves all three cases of the Master theorem (`Q922367` in the Xerj Math observatory /
Mathlib 1000+ list) for divide-and-conquer recurrences
`T (b ^ (k + 1)) = a * T (b ^ k) + f (b ^ (k + 1))` with `1 ≤ a`, `2 ≤ b`, `0 < T 1`, and
`∀ n, 0 ≤ f n`, where `c_crit = Real.log a / Real.log b`:

## Main results

* `MasterTheorem.unroll_div`: exact unrolling formula
  `T (b ^ k) / a ^ k = T 1 + ∑ j ∈ Finset.range k, f (b ^ (j + 1)) / a ^ (j + 1)`.
* `MasterTheorem.case1`: if `f (b ^ k) = O((b ^ k) ^ (c_crit - ε))` for some `ε > 0`, then
  `T (b ^ k) = Θ((b ^ k) ^ c_crit)`.
* `MasterTheorem.case2`: if `f (b ^ k) = Θ((b ^ k) ^ c_crit * k ^ s)` for some `s ≥ 0`, then
  `T (b ^ k) = Θ((b ^ k) ^ c_crit * k ^ (s + 1))`.
* `MasterTheorem.case3`: if `a * f (b ^ k) ≤ c * f (b ^ (k + 1))` eventually for some `c < 1`
  and `0 < f (b ^ k)` eventually, then `T (b ^ k) = Θ(f (b ^ k))`.
* `MasterTheorem.case1_nat`: extension of Case 1 to all `n : ℕ` when `Monotone T`:
  `T =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ c_crit)`.
-/

open Asymptotics Filter Finset

namespace MasterTheorem

private lemma b_rpow_c_crit {a : ℝ} {b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    (b : ℝ) ^ (Real.log a / Real.log (b : ℝ)) = a := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  rw [Real.rpow_def_of_pos hb_pos, mul_div_cancel₀ _ hlogb_pos.ne', Real.exp_log ha_pos]

private lemma b_pow_rpow_c_crit {a : ℝ} {b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (k : ℕ) :
    ((b ^ k : ℕ) : ℝ) ^ (Real.log a / Real.log (b : ℝ)) = a ^ k := by
  have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := by positivity
  rw [Nat.cast_pow, ← Real.rpow_natCast (b : ℝ) k, ← Real.rpow_mul hb_nonneg, mul_comm,
    Real.rpow_mul hb_nonneg, b_rpow_c_crit ha hb, Real.rpow_natCast]

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := by linarith
  have hsum : (1 - r) * ∑ j ∈ Finset.range n, r ^ j = 1 - r ^ n := by
    have h := geom_sum_mul r n
    linarith
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  have hle : (1 - r) * ∑ j ∈ Finset.range n, r ^ j ≤ 1 := by linarith
  rw [← one_div, le_div_iff₀' h1r]
  exact hle

private lemma isTheta_of_eventually_bounds {f g : ℕ → ℝ} {c₁ : ℝ} (c₂ : ℝ)
    (hc₁ : 0 < c₁)
    (hg : ∀ᶠ k in atTop, 0 ≤ g k)
    (hlow : ∀ᶠ k in atTop, c₁ * g k ≤ f k)
    (hhigh : ∀ᶠ k in atTop, f k ≤ c₂ * g k) :
    f =Θ[atTop] g := by
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c₂, ?_⟩
    filter_upwards [hg, hlow, hhigh] with k hgk hlk hhk
    have hfk : 0 ≤ f k := le_trans (mul_nonneg hc₁.le hgk) hlk
    rw [Real.norm_of_nonneg hfk, Real.norm_of_nonneg hgk]
    exact hhk
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c₁⁻¹, ?_⟩
    filter_upwards [hg, hlow] with k hgk hlk
    have hfk : 0 ≤ f k := le_trans (mul_nonneg hc₁.le hgk) hlk
    rw [Real.norm_of_nonneg hfk, Real.norm_of_nonneg hgk]
    have h1 := mul_le_mul_of_nonneg_left hlk (inv_nonneg.mpr hc₁.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul] at h1

end MasterTheorem

public section

namespace MasterTheorem

/-- Exact unrolling of the divide-and-conquer recurrence `T (b ^ (k + 1)) = a * T (b ^ k) + f (b ^ (k + 1))`:
`T (b ^ k) / a ^ k = T 1 + ∑ j ∈ Finset.range k, f (b ^ (j + 1)) / a ^ (j + 1)`. -/
theorem unroll_div {a : ℝ} {b : ℕ} {T f : ℕ → ℝ} (ha : 0 < a)
    (hrec : ∀ k, T (b ^ (k + 1)) = a * T (b ^ k) + f (b ^ (k + 1))) (k : ℕ) :
    T (b ^ k) / a ^ k = T 1 + ∑ j ∈ Finset.range k, f (b ^ (j + 1)) / a ^ (j + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [hrec m, add_div, pow_succ', mul_div_mul_left _ _ ha.ne', ih, Finset.sum_range_succ,
      add_assoc, ← pow_succ']

/-- **Master theorem — Case 1**: if `f (b ^ k) = O((b ^ k) ^ (c_crit - ε))` for some `ε > 0`,
then `T (b ^ k) = Θ((b ^ k) ^ c_crit)`. -/
theorem case1 {a : ℝ} {b : ℕ} {T f : ℕ → ℝ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hT1 : 0 < T 1) (hf : ∀ n, 0 ≤ f n)
    (hrec : ∀ k, T (b ^ (k + 1)) = a * T (b ^ k) + f (b ^ (k + 1)))
    {ε : ℝ} (hε : 0 < ε)
    (hbigO : (fun k => f (b ^ k)) =O[atTop]
      (fun k => ((b ^ k : ℕ) : ℝ) ^ (Real.log a / Real.log (b : ℝ) - ε))) :
    (fun k => T (b ^ k)) =Θ[atTop]
      (fun k => ((b ^ k : ℕ) : ℝ) ^ (Real.log a / Real.log (b : ℝ))) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  set r : ℝ := (b : ℝ) ^ (-ε)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hb_pos (-ε)
  have hr1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < b)) (by linarith)
  have hrpow_split : ∀ k : ℕ,
      ((b ^ k : ℕ) : ℝ) ^ (Real.log a / Real.log (b : ℝ) - ε) = a ^ k * r ^ k := by
    intro k
    have hpos : (0 : ℝ) < ((b ^ k : ℕ) : ℝ) := by positivity
    rw [sub_eq_add_neg, Real.rpow_add hpos, b_pow_rpow_c_crit ha hb k]
    congr 1
    rw [Nat.cast_pow, ← Real.rpow_natCast (b : ℝ) k, ← Real.rpow_mul hb_pos.le, mul_comm,
      Real.rpow_mul hb_pos.le, Real.rpow_natCast]
  rw [Asymptotics.isBigO_iff] at hbigO
  obtain ⟨C, hC_ev⟩ := hbigO
  rw [Filter.eventually_atTop] at hC_ev
  obtain ⟨K, hK⟩ := hC_ev
  set C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hu_bound : ∀ j : ℕ, K ≤ j + 1 → f (b ^ (j + 1)) / a ^ (j + 1) ≤ C' * r ^ (j + 1) := by
    intro j hj
    have h := hK (j + 1) hj
    rw [hrpow_split (j + 1), Real.norm_of_nonneg (hf _),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg ha_pos.le _) (pow_nonneg hr0.le _))] at h
    have h1 : f (b ^ (j + 1)) ≤ C' * (a ^ (j + 1) * r ^ (j + 1)) :=
      h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
        (mul_nonneg (pow_nonneg ha_pos.le _) (pow_nonneg hr0.le _)))
    rw [div_le_iff₀ (pow_pos ha_pos _)]
    linarith
  set S₀ : ℝ := ∑ j ∈ Finset.range K, f (b ^ (j + 1)) / a ^ (j + 1)
  have hS₀_nn : 0 ≤ S₀ :=
    Finset.sum_nonneg fun j _ => div_nonneg (hf _) (pow_nonneg ha_pos.le _)
  set M : ℝ := T 1 + S₀ + C' * (1 - r)⁻¹
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
    positivity
  refine isTheta_of_eventually_bounds M hT1 ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun k => by
      rw [b_pow_rpow_c_crit ha hb k]; exact pow_nonneg ha_pos.le k
  · exact Filter.Eventually.of_forall fun k => by
      rw [b_pow_rpow_c_crit ha hb k]
      have hunr := unroll_div ha_pos hrec k
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, f (b ^ (j + 1)) / a ^ (j + 1) :=
        Finset.sum_nonneg fun j _ => div_nonneg (hf _) (pow_nonneg ha_pos.le _)
      have hdiv : T 1 ≤ T (b ^ k) / a ^ k := by linarith
      have hmul := mul_le_mul_of_nonneg_right hdiv (pow_nonneg ha_pos.le k)
      rwa [div_mul_cancel₀ _ (pow_ne_zero k ha_pos.ne')] at hmul
  · exact Filter.Eventually.of_forall fun k => by
      rw [b_pow_rpow_c_crit ha hb k]
      have hunr := unroll_div ha_pos hrec k
      have hsum_le : ∑ j ∈ Finset.range k, f (b ^ (j + 1)) / a ^ (j + 1) ≤
          S₀ + C' * (1 - r)⁻¹ := by
        have hsplit : ∑ j ∈ Finset.range k, f (b ^ (j + 1)) / a ^ (j + 1) ≤
            (∑ j ∈ Finset.range K, f (b ^ (j + 1)) / a ^ (j + 1)) +
            ∑ j ∈ Finset.range k, C' * r ^ j := by
          have hsub : Finset.range k ⊆ Finset.range K ∪ (Finset.range k).filter (fun j => K ≤ j) := by
            intro j hj
            rw [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
            by_cases h : j < K
            · exact Or.inl h
            · exact Or.inr ⟨hj, Nat.le_of_not_lt h⟩
          have hdisj : Disjoint (Finset.range K) ((Finset.range k).filter (fun j => K ≤ j)) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            rw [Finset.mem_range] at hj1
            rw [Finset.mem_filter] at hj2
            omega
          calc
            ∑ j ∈ Finset.range k, f (b ^ (j + 1)) / a ^ (j + 1)
              ≤ ∑ j ∈ Finset.range K ∪ (Finset.range k).filter (fun j => K ≤ j),
                  f (b ^ (j + 1)) / a ^ (j + 1) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
                    div_nonneg (hf _) (pow_nonneg ha_pos.le _)
            _ = (∑ j ∈ Finset.range K, f (b ^ (j + 1)) / a ^ (j + 1)) +
                  ∑ j ∈ (Finset.range k).filter (fun j => K ≤ j),
                    f (b ^ (j + 1)) / a ^ (j + 1) :=
                  Finset.sum_union hdisj
            _ ≤ (∑ j ∈ Finset.range K, f (b ^ (j + 1)) / a ^ (j + 1)) +
                  ∑ j ∈ (Finset.range k).filter (fun j => K ≤ j), C' * r ^ j := by
                  gcongr with j hj
                  have hjK : K ≤ j := (Finset.mem_filter.mp hj).2
                  have h1 := hu_bound j (by omega)
                  have h2 : r ^ (j + 1) ≤ r ^ j := by
                    rw [pow_succ]
                    exact mul_le_of_le_one_right (pow_nonneg hr0.le j) hr1.le
                  exact h1.trans (mul_le_mul_of_nonneg_left h2 hC'_nn)
            _ ≤ (∑ j ∈ Finset.range K, f (b ^ (j + 1)) / a ^ (j + 1)) +
                  ∑ j ∈ Finset.range k, C' * r ^ j :=
                  add_le_add le_rfl
                    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      fun j _ _ => mul_nonneg hC'_nn (pow_nonneg hr0.le j))
        have hgeom : ∑ j ∈ Finset.range k, C' * r ^ j ≤ C' * (1 - r)⁻¹ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr0.le hr1 k) hC'_nn
        linarith
      have hdiv : T (b ^ k) / a ^ k ≤ M := by linarith
      have hmul := mul_le_mul_of_nonneg_right hdiv (pow_nonneg ha_pos.le k)
      rwa [div_mul_cancel₀ _ (pow_ne_zero k ha_pos.ne')] at hmul

/-- **Master theorem — Case 2**: if `f (b ^ k) = Θ((b ^ k) ^ c_crit * k ^ s)` for some `s ≥ 0`,
then `T (b ^ k) = Θ((b ^ k) ^ c_crit * k ^ (s + 1))`. -/
theorem case2 {a : ℝ} {b : ℕ} {T f : ℕ → ℝ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hT1 : 0 < T 1) (hf : ∀ n, 0 ≤ f n)
    (hrec : ∀ k, T (b ^ (k + 1)) = a * T (b ^ k) + f (b ^ (k + 1)))
    {s : ℝ} (hs : 0 ≤ s)
    (htheta : (fun k : ℕ => f (b ^ k)) =Θ[atTop]
      (fun k : ℕ => ((b ^ k : ℕ) : ℝ) ^ (Real.log a / Real.log (b : ℝ)) * (k : ℝ) ^ s)) :
    (fun k : ℕ => T (b ^ k)) =Θ[atTop]
      (fun k : ℕ => ((b ^ k : ℕ) : ℝ) ^ (Real.log a / Real.log (b : ℝ)) * (k : ℝ) ^ (s + 1)) := by
  have ha_pos : 0 < a := by linarith
  obtain ⟨hO_up, hO_low⟩ := htheta
  rw [Asymptotics.isBigO_iff] at hO_up hO_low
  obtain ⟨C₂, hC₂_ev⟩ := hO_up
  obtain ⟨C₁', hC₁'_ev⟩ := hO_low
  rw [Filter.eventually_atTop] at hC₂_ev hC₁'_ev
  obtain ⟨K₂, hK₂⟩ := hC₂_ev
  obtain ⟨K₁, hK₁⟩ := hC₁'_ev
  set K : ℕ := max (max K₁ K₂) 1
  set c₂ : ℝ := max C₂ 0
  have hc₂_nn : 0 ≤ c₂ := le_max_right C₂ 0
  have hC₁'_pos : 0 < max C₁' 1 := by positivity
  set c₁ : ℝ := (max C₁' 1)⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr hC₁'_pos
  have hu_up : ∀ j : ℕ, K ≤ j + 1 → f (b ^ (j + 1)) / a ^ (j + 1) ≤ c₂ * ((j + 1 : ℕ) : ℝ) ^ s := by
    intro j hj
    have h := hK₂ (j + 1) (le_trans (le_trans (le_max_right K₁ K₂) (le_max_left _ _)) hj)
    rw [b_pow_rpow_c_crit ha hb (j + 1), Real.norm_of_nonneg (hf _),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg ha_pos.le _) (by positivity))] at h
    have h1 : f (b ^ (j + 1)) ≤ c₂ * (a ^ (j + 1) * ((j + 1 : ℕ) : ℝ) ^ s) :=
      h.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0)
        (mul_nonneg (pow_nonneg ha_pos.le _) (by positivity)))
    rw [div_le_iff₀ (pow_pos ha_pos _)]
    linarith
  have hu_low : ∀ j : ℕ, K ≤ j + 1 → c₁ * ((j + 1 : ℕ) : ℝ) ^ s ≤ f (b ^ (j + 1)) / a ^ (j + 1) := by
    intro j hj
    have h := hK₁ (j + 1) (le_trans (le_trans (le_max_left K₁ K₂) (le_max_left _ _)) hj)
    rw [b_pow_rpow_c_crit ha hb (j + 1), Real.norm_of_nonneg (hf _),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg ha_pos.le _) (by positivity))] at h
    have h1 : a ^ (j + 1) * ((j + 1 : ℕ) : ℝ) ^ s ≤ max C₁' 1 * f (b ^ (j + 1)) :=
      h.trans (mul_le_mul_of_nonneg_right (le_max_left C₁' 1) (hf _))
    rw [le_div_iff₀ (pow_pos ha_pos _)]
    have h2 := mul_le_mul_of_nonneg_left h1 hc₁_pos.le
    have hcancel : c₁ * (max C₁' 1 * f (b ^ (j + 1))) = f (b ^ (j + 1)) := by
      dsimp only [c₁]
      rw [← mul_assoc, inv_mul_cancel₀ hC₁'_pos.ne', one_mul]
    rw [hcancel] at h2
    linarith
  set S₀ : ℝ := ∑ j ∈ Finset.range K, f (b ^ (j + 1)) / a ^ (j + 1)
  have hS₀_nn : 0 ≤ S₀ :=
    Finset.sum_nonneg fun j _ => div_nonneg (hf _) (pow_nonneg ha_pos.le _)
  set M_up : ℝ := T 1 + S₀ + c₂
  set M_low : ℝ := c₁ / (2 : ℝ) ^ (s + 1)
  have hM_low_pos : 0 < M_low := by positivity
  refine isTheta_of_eventually_bounds M_up hM_low_pos ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun k => by
      rw [b_pow_rpow_c_crit ha hb k]
      exact mul_nonneg (pow_nonneg ha_pos.le k) (by positivity)
  · rw [Filter.eventually_atTop]
    refine ⟨2 * K + 2, fun k hk => ?_⟩
    rw [b_pow_rpow_c_crit ha hb k]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hunr := unroll_div ha_pos hrec k
    have hsub : Finset.Ico (k / 2) k ⊆ Finset.range k := fun j hj =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    have hlow_sum : M_low * (k : ℝ) ^ (s + 1) ≤
        ∑ j ∈ Finset.range k, f (b ^ (j + 1)) / a ^ (j + 1) := by
      have hterm : ∀ j ∈ Finset.Ico (k / 2) k,
          c₁ * ((k : ℝ) / 2) ^ s ≤ f (b ^ (j + 1)) / a ^ (j + 1) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hjK : K ≤ j + 1 := by omega
        have hjk : (k : ℝ) / 2 ≤ ((j + 1 : ℕ) : ℝ) := by
          have : k ≤ 2 * (j + 1) := by omega
          have hR : (k : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hpow_le : ((k : ℝ) / 2) ^ s ≤ ((j + 1 : ℕ) : ℝ) ^ s :=
          Real.rpow_le_rpow (by positivity) hjk hs
        exact (mul_le_mul_of_nonneg_left hpow_le hc₁_pos.le).trans (hu_low j hjK)
      calc
        M_low * (k : ℝ) ^ (s + 1)
          = ((k : ℝ) / 2) * (c₁ * ((k : ℝ) / 2) ^ s) := by
              dsimp only [M_low]
              rw [Real.rpow_add hk_pos, Real.rpow_one, Real.div_rpow hk_pos.le (by positivity),
                Real.rpow_add (by positivity : (0 : ℝ) < 2), Real.rpow_one]
              ring
        _ ≤ ((k - k / 2 : ℕ) : ℝ) * (c₁ * ((k : ℝ) / 2) ^ s) := by
              have hcard : (k : ℝ) / 2 ≤ ((k - k / 2 : ℕ) : ℝ) := by
                have : k ≤ 2 * (k - k / 2) := by omega
                have hR : (k : ℝ) ≤ 2 * ((k - k / 2 : ℕ) : ℝ) := by exact_mod_cast this
                linarith
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = ∑ _j ∈ Finset.Ico (k / 2) k, c₁ * ((k : ℝ) / 2) ^ s := by
              simp [Nat.card_Ico]
        _ ≤ ∑ j ∈ Finset.Ico (k / 2) k, f (b ^ (j + 1)) / a ^ (j + 1) :=
              Finset.sum_le_sum hterm
        _ ≤ ∑ j ∈ Finset.range k, f (b ^ (j + 1)) / a ^ (j + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
                div_nonneg (hf _) (pow_nonneg ha_pos.le _)
    have hdiv : M_low * (k : ℝ) ^ (s + 1) ≤ T (b ^ k) / a ^ k := by linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv (pow_nonneg ha_pos.le k)
    rw [div_mul_cancel₀ _ (pow_ne_zero k ha_pos.ne')] at hmul
    linarith
  · rw [Filter.eventually_atTop]
    refine ⟨K, fun k hk => ?_⟩
    rw [b_pow_rpow_c_crit ha hb k]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : 1 ≤ k := le_trans (le_max_right _ _) hk
      exact_mod_cast this
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk_pow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (s + 1) := Real.one_le_rpow hk1 (by linarith)
    have hunr := unroll_div ha_pos hrec k
    have hup_sum : ∑ j ∈ Finset.range k, f (b ^ (j + 1)) / a ^ (j + 1) ≤
        S₀ + c₂ * (k : ℝ) ^ (s + 1) := by
      have hsub : Finset.range k ⊆ Finset.range K ∪ (Finset.range k).filter (fun j => K ≤ j) := by
        intro j hj
        rw [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
        by_cases h : j < K
        · exact Or.inl h
        · exact Or.inr ⟨hj, Nat.le_of_not_lt h⟩
      have hdisj : Disjoint (Finset.range K) ((Finset.range k).filter (fun j => K ≤ j)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_range] at hj1
        rw [Finset.mem_filter] at hj2
        omega
      calc
        ∑ j ∈ Finset.range k, f (b ^ (j + 1)) / a ^ (j + 1)
          ≤ ∑ j ∈ Finset.range K ∪ (Finset.range k).filter (fun j => K ≤ j),
              f (b ^ (j + 1)) / a ^ (j + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
                div_nonneg (hf _) (pow_nonneg ha_pos.le _)
        _ = S₀ + ∑ j ∈ (Finset.range k).filter (fun j => K ≤ j),
              f (b ^ (j + 1)) / a ^ (j + 1) :=
              Finset.sum_union hdisj
        _ ≤ S₀ + ∑ j ∈ (Finset.range k).filter (fun j => K ≤ j), c₂ * (k : ℝ) ^ s := by
              gcongr with j hj
              rw [Finset.mem_filter, Finset.mem_range] at hj
              have h1 := hu_up j (by omega)
              have hle : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj.1
              have h2 : ((j + 1 : ℕ) : ℝ) ^ s ≤ (k : ℝ) ^ s :=
                Real.rpow_le_rpow (by positivity) hle hs
              exact h1.trans (mul_le_mul_of_nonneg_left h2 hc₂_nn)
        _ ≤ S₀ + ∑ _j ∈ Finset.range k, c₂ * (k : ℝ) ^ s :=
              add_le_add le_rfl
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun j _ _ => mul_nonneg hc₂_nn (by positivity))
        _ = S₀ + c₂ * (k : ℝ) ^ (s + 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_add hk_pos,
                Real.rpow_one]
              ring
    have hdiv : T (b ^ k) / a ^ k ≤ M_up * (k : ℝ) ^ (s + 1) := by
      have h1 : T 1 + S₀ ≤ (T 1 + S₀) * (k : ℝ) ^ (s + 1) := by
        nlinarith [hT1, hS₀_nn, hk_pow_ge1]
      dsimp only [M_up]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv (pow_nonneg ha_pos.le k)
    rw [div_mul_cancel₀ _ (pow_ne_zero k ha_pos.ne')] at hmul
    linarith

/-- **Master theorem — Case 3**: if `a * f (b ^ k) ≤ c * f (b ^ (k + 1))` eventually for some
`c < 1` and `0 < f (b ^ k)` eventually, then `T (b ^ k) = Θ(f (b ^ k))`. -/
theorem case3 {a : ℝ} {b : ℕ} {T f : ℕ → ℝ} (ha : 1 ≤ a)
    (hT1 : 0 < T 1) (hf : ∀ n, 0 ≤ f n)
    (hrec : ∀ k, T (b ^ (k + 1)) = a * T (b ^ k) + f (b ^ (k + 1)))
    {c : ℝ} (hc1 : c < 1)
    (hreg : ∀ᶠ k in atTop, a * f (b ^ k) ≤ c * f (b ^ (k + 1)))
    (hf_pos : ∀ᶠ k in atTop, 0 < f (b ^ k)) :
    (fun k => T (b ^ k)) =Θ[atTop] (fun k => f (b ^ k)) := by
  have ha_pos : 0 < a := by linarith
  rw [Filter.eventually_atTop] at hreg hf_pos
  obtain ⟨K₁, hK₁⟩ := hreg
  obtain ⟨K₂, hK₂⟩ := hf_pos
  set K : ℕ := max (max K₁ K₂) 1
  have hregK : ∀ k ≥ K, a * f (b ^ k) ≤ c * f (b ^ (k + 1)) :=
    fun k hk => hK₁ k (le_trans (le_trans (le_max_left K₁ K₂) (le_max_left _ _)) hk)
  have hfK_pos : ∀ k ≥ K, 0 < f (b ^ k) :=
    fun k hk => hK₂ k (le_trans (le_trans (le_max_right K₁ K₂) (le_max_left _ _)) hk)
  have hc0 : 0 < c := by
    have h1 := hregK K le_rfl
    have h2 : 0 < a * f (b ^ K) := mul_pos ha_pos (hfK_pos K le_rfl)
    have h3 : 0 < f (b ^ (K + 1)) := hfK_pos (K + 1) (by omega)
    nlinarith
  -- Iterated regularity: for `K ≤ j ≤ k`, `a ^ (k - j) * f (b ^ j) ≤ c ^ (k - j) * f (b ^ k)`.
  have hiter : ∀ d j : ℕ, K ≤ j → a ^ d * f (b ^ j) ≤ c ^ d * f (b ^ (j + d)) := by
    intro d
    induction d with
    | zero => intro j _; simp
    | succ m ih =>
      intro j hj
      have h1 := ih j hj
      have h2 := hregK (j + m) (by omega)
      calc
        a ^ (m + 1) * f (b ^ j)
          = a * (a ^ m * f (b ^ j)) := by rw [pow_succ']; ring
        _ ≤ a * (c ^ m * f (b ^ (j + m))) := mul_le_mul_of_nonneg_left h1 ha_pos.le
        _ = c ^ m * (a * f (b ^ (j + m))) := by ring
        _ ≤ c ^ m * (c * f (b ^ (j + m + 1))) :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg hc0.le m)
        _ = c ^ (m + 1) * f (b ^ (j + (m + 1))) := by
              rw [Nat.add_assoc, pow_succ c m]; ring
  -- `T (b ^ k) ≥ 0` for all `k`.
  have hT_nn : ∀ k : ℕ, 0 ≤ T (b ^ k) := by
    intro k
    induction k with
    | zero => simpa using hT1.le
    | succ m ih =>
      rw [hrec m]
      exact add_nonneg (mul_nonneg ha_pos.le ih) (hf _)
  -- Bound `a ^ k ≤ (a ^ K / f (b ^ K)) * f (b ^ k)` for `k ≥ K`.
  have ha_le_f : ∀ k ≥ K, a ^ k ≤ (a ^ K / f (b ^ K)) * f (b ^ k) := by
    intro k hk
    have h := hiter (k - K) K le_rfl
    rw [Nat.add_sub_of_le hk] at h
    have hc_le1 : c ^ (k - K) ≤ 1 := pow_le_one₀ hc0.le hc1.le
    have h1 : a ^ (k - K) * f (b ^ K) ≤ f (b ^ k) := by
      have := mul_le_mul_of_nonneg_right hc_le1 (hf (b ^ k))
      linarith
    have hfK := hfK_pos K le_rfl
    have hpow : a ^ k = a ^ K * a ^ (k - K) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hpow, div_mul_eq_mul_div, le_div_iff₀ hfK]
    nlinarith [pow_nonneg ha_pos.le K]
  set S₀ : ℝ := ∑ j ∈ Finset.range K, f (b ^ (j + 1)) / a ^ (j + 1)
  have hS₀_nn : 0 ≤ S₀ :=
    Finset.sum_nonneg fun j _ => div_nonneg (hf _) (pow_nonneg ha_pos.le _)
  set M : ℝ := (T 1 + S₀) * (a ^ K / f (b ^ K)) + (1 - c)⁻¹
  refine isTheta_of_eventually_bounds M zero_lt_one ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun k => hf (b ^ k)
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [one_mul, hrec m]
    linarith [mul_nonneg ha_pos.le (hT_nn m)]
  · rw [Filter.eventually_atTop]
    refine ⟨K, fun k hk => ?_⟩
    have hunr := unroll_div ha_pos hrec k
    have hT_eq : T (b ^ k) =
        a ^ k * (T 1 + ∑ j ∈ Finset.range k, f (b ^ (j + 1)) / a ^ (j + 1)) := by
      rw [← hunr, mul_div_cancel₀ _ (pow_ne_zero k ha_pos.ne')]
    rw [hT_eq]
    have hsplit : ∑ j ∈ Finset.range k, f (b ^ (j + 1)) / a ^ (j + 1) =
        S₀ + ∑ j ∈ Finset.Ico K k, f (b ^ (j + 1)) / a ^ (j + 1) := by
      have h1 := Finset.sum_range_add_sum_Ico (fun j => f (b ^ (j + 1)) / a ^ (j + 1)) hk
      exact h1.symm
    rw [hsplit, ← add_assoc, mul_add]
    have hhead : a ^ k * (T 1 + S₀) ≤ (T 1 + S₀) * (a ^ K / f (b ^ K)) * f (b ^ k) := by
      have := mul_le_mul_of_nonneg_right (ha_le_f k hk) (by linarith [hT1, hS₀_nn] : 0 ≤ T 1 + S₀)
      linarith
    have htail : a ^ k * ∑ j ∈ Finset.Ico K k, f (b ^ (j + 1)) / a ^ (j + 1) ≤
        (1 - c)⁻¹ * f (b ^ k) := by
      rw [Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.Ico K k,
          a ^ k * (f (b ^ (j + 1)) / a ^ (j + 1)) ≤ c ^ (k - 1 - j) * f (b ^ k) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have h1 : a ^ k * (f (b ^ (j + 1)) / a ^ (j + 1)) = a ^ (k - 1 - j) * f (b ^ (j + 1)) := by
          have hk_eq : k = (k - 1 - j) + (j + 1) := by omega
          conv_lhs => rw [hk_eq, pow_add]
          field_simp [pow_ne_zero (j + 1) ha_pos.ne']
        rw [h1]
        have h2 := hiter (k - 1 - j) (j + 1) (by omega)
        have hsum_eq : j + 1 + (k - 1 - j) = k := by omega
        rwa [hsum_eq] at h2
      have hsum_c : ∑ j ∈ Finset.Ico K k, c ^ (k - 1 - j) ≤ (1 - c)⁻¹ := by
        have hbij : ∑ j ∈ Finset.Ico K k, c ^ (k - 1 - j) = ∑ d ∈ Finset.range (k - K), c ^ d := by
          refine Finset.sum_bij (fun j _ => k - 1 - j) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_Ico] at hj
            rw [Finset.mem_range]
            omega
          · intro j₁ hj₁ j₂ hj₂ h
            rw [Finset.mem_Ico] at hj₁ hj₂
            omega
          · intro d hd
            rw [Finset.mem_range] at hd
            refine ⟨k - 1 - d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hbij]
        exact geom_sum_le_inv_one_sub hc0.le hc1 (k - K)
      calc
        ∑ j ∈ Finset.Ico K k, a ^ k * (f (b ^ (j + 1)) / a ^ (j + 1))
          ≤ ∑ j ∈ Finset.Ico K k, c ^ (k - 1 - j) * f (b ^ k) := Finset.sum_le_sum hterm
        _ = (∑ j ∈ Finset.Ico K k, c ^ (k - 1 - j)) * f (b ^ k) := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 - c)⁻¹ * f (b ^ k) := mul_le_mul_of_nonneg_right hsum_c (hf (b ^ k))
    dsimp only [M]
    linarith

/-- **Master theorem — Case 1 on all `n : ℕ`**: if `T` is monotone and satisfies Case 1 along
powers `b ^ k`, then `T =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ c_crit)`. -/
theorem case1_nat {a : ℝ} {b : ℕ} {T f : ℕ → ℝ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hT1 : 0 < T 1) (hT_mono : Monotone T) (hf : ∀ n, 0 ≤ f n)
    (hrec : ∀ k, T (b ^ (k + 1)) = a * T (b ^ k) + f (b ^ (k + 1)))
    {ε : ℝ} (hε : 0 < ε)
    (hbigO : (fun k => f (b ^ k)) =O[atTop]
      (fun k => ((b ^ k : ℕ) : ℝ) ^ (Real.log a / Real.log (b : ℝ) - ε))) :
    T =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ (Real.log a / Real.log (b : ℝ))) := by
  have ha_pos : 0 < a := by linarith
  have hc_nn : 0 ≤ Real.log a / Real.log (b : ℝ) :=
    div_nonneg (Real.log_nonneg ha)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b)))
  obtain ⟨hO_up, hO_low⟩ := case1 ha hb hT1 hf hrec hε hbigO
  rw [Asymptotics.isBigO_iff] at hO_up hO_low
  obtain ⟨C₂, hC₂_ev⟩ := hO_up
  obtain ⟨C₁', hC₁'_ev⟩ := hO_low
  rw [Filter.eventually_atTop] at hC₂_ev hC₁'_ev
  obtain ⟨K₂, hK₂⟩ := hC₂_ev
  obtain ⟨K₁, hK₁⟩ := hC₁'_ev
  set K : ℕ := max K₁ K₂
  set c₂ : ℝ := max C₂ 0
  have hc₂_nn : 0 ≤ c₂ := le_max_right C₂ 0
  have hC₁'_pos : 0 < max C₁' 1 := by positivity
  set c₁ : ℝ := (max C₁' 1)⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr hC₁'_pos
  have hT_nn : ∀ k : ℕ, 0 ≤ T (b ^ k) := fun k => by
    have hunr := unroll_div ha_pos hrec k
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, f (b ^ (j + 1)) / a ^ (j + 1) :=
      Finset.sum_nonneg fun j _ => div_nonneg (hf _) (pow_nonneg ha_pos.le _)
    have h1 : 0 ≤ T (b ^ k) / a ^ k := by linarith
    have h2 := mul_nonneg h1 (pow_nonneg ha_pos.le k)
    rwa [div_mul_cancel₀ _ (pow_ne_zero k ha_pos.ne')] at h2
  refine isTheta_of_eventually_bounds (c₂ * a) (div_pos hc₁_pos ha_pos) ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun n => by positivity
  · rw [Filter.eventually_atTop]
    refine ⟨b ^ K, fun n hn => ?_⟩
    set k := Nat.log b n
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by omega)) hn
    have hkK : K ≤ k := (Nat.le_log_iff_pow_le (by omega) hn_pos.ne').mpr hn
    have hbk_le : b ^ k ≤ n := Nat.pow_log_le_self b hn_pos.ne'
    have hn_lt : n < b ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) n
    have h1 := hK₁ k (le_trans (le_max_left K₁ K₂) hkK)
    rw [b_pow_rpow_c_crit ha hb k, Real.norm_of_nonneg (pow_nonneg ha_pos.le k),
      Real.norm_of_nonneg (hT_nn k)] at h1
    have hT_low : c₁ * a ^ k ≤ T (b ^ k) := by
      have h2 : a ^ k ≤ max C₁' 1 * T (b ^ k) :=
        h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁' 1) (hT_nn k))
      have h3 := mul_le_mul_of_nonneg_left h2 hc₁_pos.le
      rwa [← mul_assoc, inv_mul_cancel₀ hC₁'_pos.ne', one_mul] at h3
    have hn_rpow : (n : ℝ) ^ (Real.log a / Real.log (b : ℝ)) ≤ a * a ^ k := by
      have hle : (n : ℝ) ≤ ((b ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hn_lt.le
      calc
        (n : ℝ) ^ (Real.log a / Real.log (b : ℝ))
          ≤ ((b ^ (k + 1) : ℕ) : ℝ) ^ (Real.log a / Real.log (b : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hle hc_nn
        _ = a ^ (k + 1) := b_pow_rpow_c_crit ha hb (k + 1)
        _ = a * a ^ k := pow_succ' a k
    calc
      c₁ / a * (n : ℝ) ^ (Real.log a / Real.log (b : ℝ))
        ≤ c₁ / a * (a * a ^ k) := mul_le_mul_of_nonneg_left hn_rpow (by positivity)
      _ = c₁ * a ^ k := by field_simp [ha_pos.ne']
      _ ≤ T (b ^ k) := hT_low
      _ ≤ T n := hT_mono hbk_le
  · rw [Filter.eventually_atTop]
    refine ⟨b ^ K, fun n hn => ?_⟩
    set k := Nat.log b n
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by omega)) hn
    have hkK : K ≤ k := (Nat.le_log_iff_pow_le (by omega) hn_pos.ne').mpr hn
    have hbk_le : b ^ k ≤ n := Nat.pow_log_le_self b hn_pos.ne'
    have hn_lt : n < b ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) n
    have h1 := hK₂ (k + 1) (le_trans (le_max_right K₁ K₂) (by omega))
    rw [b_pow_rpow_c_crit ha hb (k + 1), Real.norm_of_nonneg (pow_nonneg ha_pos.le _),
      Real.norm_of_nonneg (hT_nn (k + 1))] at h1
    have hT_up : T (b ^ (k + 1)) ≤ c₂ * a ^ (k + 1) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (pow_nonneg ha_pos.le _))
    have hbk_rpow : a ^ k ≤ (n : ℝ) ^ (Real.log a / Real.log (b : ℝ)) := by
      have hle : ((b ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbk_le
      calc
        a ^ k = ((b ^ k : ℕ) : ℝ) ^ (Real.log a / Real.log (b : ℝ)) :=
            (b_pow_rpow_c_crit ha hb k).symm
        _ ≤ (n : ℝ) ^ (Real.log a / Real.log (b : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hle hc_nn
    calc
      T n ≤ T (b ^ (k + 1)) := hT_mono hn_lt.le
      _ ≤ c₂ * a ^ (k + 1) := hT_up
      _ = c₂ * a * a ^ k := by rw [pow_succ']; ring
      _ ≤ c₂ * a * (n : ℝ) ^ (Real.log a / Real.log (b : ℝ)) :=
          mul_le_mul_of_nonneg_left hbk_rpow (by positivity)

end MasterTheorem

end
