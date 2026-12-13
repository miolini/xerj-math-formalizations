module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Dual

/-!
# Fundamental Theorems of Welfare Economics

This file formalizes the First and Second Fundamental Theorems of Welfare Economics
in a pure-exchange economy over a real normed vector space `E`.

## Main Results

1. `first_welfare_theorem`: Every Walrasian equilibrium `(p, x)` with locally
   non-satiated preferences is Pareto optimal.
2. `second_welfare_theorem`: For any Pareto optimal allocation `x` in an economy
   with locally non-satiated preferences and open convex strict upper contour sets,
   there exists a nonzero price functional `p ≠ 0` supporting `x` as a price
   quasiequilibrium (`∀ i y, pref i y (x i) → p (x i) ≤ p y`), proved via the
   geometric Hahn-Banach separation theorem (`geometric_hahn_banach_point_open`).
3. `second_welfare_theorem_walrasian`: Under the cheaper-point condition
   (`∀ i, ∃ w, p w < p (x i)`), the price quasiequilibrium `(p, x)` is a
   Walrasian equilibrium with transfers (`∀ i y, strictPref i y (x i) → p (x i) < p y`).
-/

public section

namespace WelfareEconomics

/-- Strict preference induced by a weak preference relation `pref`. -/
def StrictPref {E : Type*} (pref : E → E → Prop) (y x : E) : Prop :=
  pref y x ∧ ¬ pref x y

/-- A weak preference relation is locally non-satiated if every bundle has an
arbitrarily close strictly preferred bundle. -/
def IsLocallyNonSatiated {E : Type*} [PseudoMetricSpace E] (pref : E → E → Prop) : Prop :=
  ∀ x : E, ∀ ε > 0, ∃ y : E, dist y x < ε ∧ StrictPref pref y x

/-- A pure-exchange economy with consumers `ι`, commodity space `E`, initial
endowments, and weak preference relations. -/
structure PureExchangeEconomy (ι E : Type*) where
  endowment : ι → E
  pref : ι → E → E → Prop

/-- An allocation `x : ι → E` is feasible if total consumption equals total endowment. -/
def IsFeasible {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (econ : PureExchangeEconomy ι E) (x : ι → E) : Prop :=
  (∑ i, x i) = ∑ i, econ.endowment i

/-- An allocation `x` is Pareto optimal if it is feasible and no feasible allocation
makes every consumer at least as well off and at least one consumer strictly better off. -/
def IsParetoOptimal {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (econ : PureExchangeEconomy ι E) (x : ι → E) : Prop :=
  IsFeasible econ x ∧
    ¬ ∃ y : ι → E, IsFeasible econ y ∧
      (∀ i, econ.pref i (y i) (x i)) ∧
      (∃ i, StrictPref (econ.pref i) (y i) (x i))

/-- `(p, x)` is a Walrasian equilibrium if `x` is feasible, each consumer's bundle
satisfies their budget constraint `p (x i) ≤ p (endowment i)`, and any strictly
preferred bundle costs strictly more than `p (endowment i)`. -/
def IsWalrasianEquilibrium {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (econ : PureExchangeEconomy ι E) (p : StrongDual ℝ E) (x : ι → E) : Prop :=
  IsFeasible econ x ∧
    (∀ i, p (x i) ≤ p (econ.endowment i)) ∧
    (∀ i y, StrictPref (econ.pref i) y (x i) → p (econ.endowment i) < p y)

/-- `(p, x)` is a price quasiequilibrium if `p ≠ 0`, `x` is feasible, and every
weakly preferred bundle costs at least `p (x i)`. -/
def IsPriceQuasiequilibrium {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (econ : PureExchangeEconomy ι E) (p : StrongDual ℝ E) (x : ι → E) : Prop :=
  p ≠ 0 ∧ IsFeasible econ x ∧
    (∀ i y, econ.pref i y (x i) → p (x i) ≤ p y)

/-- `(p, x)` is a Walrasian equilibrium with transfers if `p ≠ 0`, `x` is feasible,
and every strictly preferred bundle costs strictly more than `p (x i)`. -/
def IsWalrasianWithTransfers {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (econ : PureExchangeEconomy ι E) (p : StrongDual ℝ E) (x : ι → E) : Prop :=
  p ≠ 0 ∧ IsFeasible econ x ∧
    (∀ i y, StrictPref (econ.pref i) y (x i) → p (x i) < p y)

private lemma strict_trans_weak {E : Type*} {pref : E → E → Prop}
    (htrans : ∀ a b c, pref a b → pref b c → pref a c)
    {z y x : E} (hzy : StrictPref pref z y) (hyx : pref y x) :
    StrictPref pref z x := by
  refine ⟨htrans z y x hzy.1 hyx, fun hxz => hzy.2 (htrans y x z hyx hxz)⟩

/-- **First Fundamental Theorem of Welfare Economics**: Every Walrasian equilibrium
`(p, x)` in an economy with transitive, locally non-satiated preferences is
Pareto optimal. -/
theorem first_welfare_theorem {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (econ : PureExchangeEconomy ι E)
    (htrans : ∀ i a b c, econ.pref i a b → econ.pref i b c → econ.pref i a c)
    (hlns : ∀ i, IsLocallyNonSatiated (econ.pref i))
    {p : StrongDual ℝ E} {x : ι → E}
    (hwe : IsWalrasianEquilibrium econ p x) :
    IsParetoOptimal econ x := by
  refine ⟨hwe.1, ?_⟩
  rintro ⟨y, hy_feas, hy_weak, i₀, hi₀_strict⟩
  have hlt_i₀ : p (econ.endowment i₀) < p (y i₀) :=
    hwe.2.2 i₀ (y i₀) hi₀_strict
  have hle_all : ∀ i, p (econ.endowment i) ≤ p (y i) := by
    intro i
    by_contra hlt
    push Not at hlt
    let δ := p (econ.endowment i) - p (y i)
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    have hcont : ContinuousAt p (y i) := p.continuous.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨ε, hε_pos, hε⟩ := hcont δ hδ_pos
    obtain ⟨z, hz_dist, hz_strict⟩ := hlns i (y i) ε hε_pos
    have hz_strict_x : StrictPref (econ.pref i) z (x i) :=
      strict_trans_weak (htrans i) hz_strict (hy_weak i)
    have hpz : p (econ.endowment i) < p z := hwe.2.2 i z hz_strict_x
    have hdist_p : dist (p z) (p (y i)) < δ := hε hz_dist
    rw [Real.dist_eq] at hdist_p
    have hle_z : p z - p (y i) < δ := (abs_lt.mp hdist_p).2
    linarith
  have hsum_lt : (∑ i, p (econ.endowment i)) < ∑ i, p (y i) :=
    Finset.sum_lt_sum (fun i _ => hle_all i) ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
  rw [← map_sum, ← map_sum, hy_feas] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- **Second Fundamental Theorem of Welfare Economics**: Let `x` be a Pareto optimal
allocation in an economy with `Nonempty ι`, transitive and locally non-satiated
preferences, and open convex strict upper contour sets `{ z | StrictPref (pref i) z (x i) }`.
Then there exists a nonzero price functional `p ≠ 0` supporting `x` as a price
quasiequilibrium. -/
theorem second_welfare_theorem {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (econ : PureExchangeEconomy ι E)
    (htrans : ∀ i a b c, econ.pref i a b → econ.pref i b c → econ.pref i a c)
    (hlns : ∀ i, IsLocallyNonSatiated (econ.pref i))
    {x : ι → E} (hpo : IsParetoOptimal econ x)
    (hconv : ∀ i, Convex ℝ { z : E | StrictPref (econ.pref i) z (x i) })
    (hopen : ∀ i, IsOpen { z : E | StrictPref (econ.pref i) z (x i) }) :
    ∃ p : StrongDual ℝ E, IsPriceQuasiequilibrium econ p x := by
  classical
  let U : ι → Set E := fun i => { z : E | StrictPref (econ.pref i) z (x i) }
  let G : Set E := { z : E | ∃ y : ι → E, (∀ i, y i ∈ U i) ∧ z = ∑ i, y i }
  have hU_ne : ∀ i, (U i).Nonempty := fun i => by
    obtain ⟨y, _, hy⟩ := hlns i (x i) 1 one_pos
    exact ⟨y, hy⟩
  have hG_conv : Convex ℝ G := by
    rintro z₁ ⟨y₁, hy₁, rfl⟩ z₂ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨fun i => a • y₁ i + b • y₂ i, fun i => hconv i (hy₁ i) (hy₂ i) ha hb hab, ?_⟩
    simp only [Finset.smul_sum, Finset.sum_add_distrib]
  have hG_open : IsOpen G := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨y, hy, rfl⟩
    let i₀ : ι := Classical.arbitrary ι
    let c : E := ∑ i ∈ Finset.univ.erase i₀, y i
    let V : Set E := (fun w => w - c) ⁻¹' (U i₀)
    have hV_open : IsOpen V := (hopen i₀).preimage (continuous_id.sub continuous_const)
    refine ⟨V, ?_, hV_open, ?_⟩
    · intro z' hz'
      refine ⟨Function.update y i₀ (z' - c), fun i => ?_, ?_⟩
      · by_cases hi : i = i₀
        · subst hi
          rw [Function.update_self]
          exact hz'
        · rw [Function.update_of_ne hi]
          exact hy i
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [Function.update_self]
        have hsum_eq : (∑ i ∈ Finset.univ.erase i₀, Function.update y i₀ (z' - c) i) = c := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [Function.update, Finset.ne_of_mem_erase hi]
        rw [hsum_eq, sub_add_cancel]
    · show (∑ i, y i) - c ∈ U i₀
      rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ i₀)]
      simp only [c, add_sub_cancel_right]
      exact hy i₀
  have hx_not_mem : (∑ i, x i) ∉ G := by
    rintro ⟨y, hy, hsum⟩
    apply hpo.2
    refine ⟨y, ?_, fun i => (hy i).1, Classical.arbitrary ι, hy _⟩
    rw [IsFeasible, ← hsum]
    exact hpo.1
  obtain ⟨p, hp⟩ := geometric_hahn_banach_point_open hG_conv hG_open hx_not_mem
  have hp_ne : p ≠ 0 := by
    intro h0
    choose y hy using hU_ne
    have hlt := hp (∑ i, y i) ⟨y, hy, rfl⟩
    simp [h0] at hlt
  have hp_U : ∀ i w, w ∈ U i → p (x i) ≤ p w := by
    intro i₀ w hw
    by_contra hlt
    push Not at hlt
    let δ := p (x i₀) - p w
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    let m : ℕ := Fintype.card ι
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Fintype.card_pos
    have hpick : ∀ i : ι, ∃ y : E, y ∈ U i ∧ p y - p (x i) < δ / m := by
      intro i
      have hcont : ContinuousAt p (x i) := p.continuous.continuousAt
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨ε, hε_pos, hε⟩ := hcont (δ / m) (div_pos hδ_pos hm_pos)
      obtain ⟨y, hy_dist, hy_strict⟩ := hlns i (x i) ε hε_pos
      refine ⟨y, hy_strict, ?_⟩
      have hdist_p : dist (p y) (p (x i)) < δ / m := hε hy_dist
      rw [Real.dist_eq] at hdist_p
      exact (abs_lt.mp hdist_p).2
    choose y hy_mem hy_p using hpick
    let y' := Function.update y i₀ w
    have hy'_mem : ∀ i, y' i ∈ U i := fun i => by
      by_cases hi : i = i₀
      · subst hi; simpa [y'] using hw
      · simp only [y', Function.update_of_ne hi]; exact hy_mem i
    have hlt_G := hp (∑ i, y' i) ⟨y', hy'_mem, rfl⟩
    rw [map_sum, map_sum] at hlt_G
    have hsum_le : (∑ i, p (y' i)) < ∑ i, p (x i) := by
      have hdiff : (∑ i, p (y' i)) - (∑ i, p (x i)) =
          (p w - p (x i₀)) + ∑ i ∈ Finset.univ.erase i₀, (p (y i) - p (x i)) := by
        rw [← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [y', Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [Function.update, Finset.ne_of_mem_erase hi]
      have hsum_other : (∑ i ∈ Finset.univ.erase i₀, (p (y i) - p (x i))) ≤
          ((m - 1 : ℕ) : ℝ) * (δ / m) := by
        have hle_each : ∀ i ∈ Finset.univ.erase i₀, p (y i) - p (x i) ≤ δ / m :=
          fun i _ => (hy_p i).le
        have hcard : (Finset.univ.erase i₀).card = m - 1 := by
          simp [m, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        calc (∑ i ∈ Finset.univ.erase i₀, (p (y i) - p (x i)))
            ≤ ∑ _i ∈ Finset.univ.erase i₀, (δ / m) := Finset.sum_le_sum hle_each
          _ = ((Finset.univ.erase i₀).card : ℝ) * (δ / m) := by simp
          _ = ((m - 1 : ℕ) : ℝ) * (δ / m) := by rw [hcard]
      have hm1 : ((m - 1 : ℕ) : ℝ) < m := by
        have : 1 ≤ m := Fintype.card_pos
        rw [Nat.cast_sub this, Nat.cast_one]
        linarith
      have hbound : ((m - 1 : ℕ) : ℝ) * (δ / m) < m * (δ / m) :=
        mul_lt_mul_of_pos_right hm1 (div_pos hδ_pos hm_pos)
      have hm_cancel : (m : ℝ) * (δ / m) = δ := mul_div_cancel₀ δ hm_pos.ne'
      linarith
    linarith
  refine ⟨p, hp_ne, hpo.1, fun i y hy => ?_⟩
  by_contra hlt
  push Not at hlt
  let δ := p (x i) - p y
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  have hcont : ContinuousAt p y := p.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨ε, hε_pos, hε⟩ := hcont δ hδ_pos
  obtain ⟨z, hz_dist, hz_strict⟩ := hlns i y ε hε_pos
  have hz_U : z ∈ U i := strict_trans_weak (htrans i) hz_strict hy
  have hpz : p (x i) ≤ p z := hp_U i z hz_U
  have hdist_p : dist (p z) (p y) < δ := hε hz_dist
  rw [Real.dist_eq] at hdist_p
  linarith [(abs_lt.mp hdist_p).2]

/-- **Second Welfare Theorem (Cheaper-Point Corollary)**: If `(p, x)` is a price
quasiequilibrium, the strict upper contour sets `{ z | StrictPref (pref i) z (x i) }`
are open, and every consumer has a cheaper bundle `w` with `p w < p (x i)`, then
`(p, x)` is a Walrasian equilibrium with transfers. -/
theorem second_welfare_theorem_walrasian {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (econ : PureExchangeEconomy ι E) {p : StrongDual ℝ E} {x : ι → E}
    (hqe : IsPriceQuasiequilibrium econ p x)
    (hopen : ∀ i, IsOpen { z : E | StrictPref (econ.pref i) z (x i) })
    (hcheap : ∀ i, ∃ w : E, p w < p (x i)) :
    IsWalrasianWithTransfers econ p x := by
  refine ⟨hqe.1, hqe.2.1, fun i y hy => ?_⟩
  have hle : p (x i) ≤ p y := hqe.2.2 i y hy.1
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨w, hw⟩ := hcheap i
    have hcont : Continuous (fun t : ℝ => (1 - t) • y + t • w) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have h0 : (1 - (0 : ℝ)) • y + (0 : ℝ) • w ∈ { z : E | StrictPref (econ.pref i) z (x i) } := by
      simpa using hy
    have hnhds : ∀ᶠ t in nhds (0 : ℝ),
        (1 - t) • y + t • w ∈ { z : E | StrictPref (econ.pref i) z (x i) } :=
      ((hopen i).preimage hcont).mem_nhds h0
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨ε, hε_pos, hε⟩ := hnhds
    let t := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε_pos) (by norm_num)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ht_dist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
    have hz_mem : (1 - t) • y + t • w ∈ { z : E | StrictPref (econ.pref i) z (x i) } := hε ht_dist
    have hpz_ge : p (x i) ≤ p ((1 - t) • y + t • w) := hqe.2.2 i _ hz_mem.1
    rw [map_add, map_smul, map_smul, ← heq, smul_eq_mul, smul_eq_mul] at hpz_ge
    nlinarith

end WelfareEconomics
