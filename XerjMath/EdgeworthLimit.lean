/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib

@[expose] public section

/-!
# Edgeworth's Limit Theorem (Debreu-Scarf Core Convergence Theorem)

This file formalizes Edgeworth's limit theorem (the Debreu-Scarf core convergence theorem) for
replica exchange economies:

* `EdgeworthLimit.ExchangeEconomy`: A finite-type exchange economy with `m` consumer types and `L`
  commodities, continuous, convex, locally non-satiated preferences, and endowments `endow`.
* `EdgeworthLimit.IsWalrasianEq`: A competitive equilibrium `(p, x)` with `p ≠ 0`.
* `EdgeworthLimit.InReplicaCore`: An allocation in the core of the `r`-fold replica economy.
* `EdgeworthLimit.walrasian_in_replica_core`: Every Walrasian equilibrium allocation lies in the
  core of every `r`-fold replica economy (`r ≥ 1`).
* `EdgeworthLimit.edgeworth_limit_theorem`: Conversely, any feasible equal-treatment allocation `x`
  whose `r`-fold replication lies in the core for all `r ≥ 1` is supported by a nonzero price
  vector `p : Fin L → ℝ` as a Walrasian equilibrium, proved via Hahn-Banach separation of the
  convex hull of preferred net trades.
-/

namespace EdgeworthLimit

open Filter
open scoped Topology

/-- A finite-type exchange economy with `m` consumer types and `L` commodities over `ℝ^L`. -/
structure ExchangeEconomy (m L : ℕ) where
  endow : Fin m → (Fin L → ℝ)
  pref : Fin m → (Fin L → ℝ) → (Fin L → ℝ) → Prop
  open_upper : ∀ i x, IsOpen {y | pref i y x}
  convex_upper : ∀ i x, Convex ℝ {y | pref i y x}
  locally_nonsatiated : ∀ i x, ∀ ε > 0, ∃ y, dist y x < ε ∧ pref i y x

/-- Feasibility of a type-level allocation `x : Fin m → (Fin L → ℝ)`. -/
def IsFeasible {m L : ℕ} (E : ExchangeEconomy m L) (x : Fin m → (Fin L → ℝ)) : Prop :=
  ∑ i : Fin m, x i = ∑ i : Fin m, E.endow i

/-- A competitive Walrasian equilibrium `(p, x)` for `E`: `p ≠ 0`, `x` is feasible, each agent
satisfies their budget constraint `p · x_i ≤ p · ω_i`, and every strictly preferred bundle costs
strictly more than `p · ω_i`. -/
def IsWalrasianEq {m L : ℕ} (E : ExchangeEconomy m L) (p : Fin L → ℝ)
    (x : Fin m → (Fin L → ℝ)) : Prop :=
  p ≠ 0 ∧ IsFeasible E x ∧
    (∀ i, ∑ l : Fin L, p l * x i l ≤ ∑ l : Fin L, p l * E.endow i l) ∧
    (∀ i y, E.pref i y (x i) → ∑ l : Fin L, p l * E.endow i l < ∑ l : Fin L, p l * y l)

/-- Feasibility in the `r`-fold replica economy. -/
def ReplicaFeasible {m L : ℕ} (E : ExchangeEconomy m L) (r : ℕ)
    (y : Fin m → Fin r → (Fin L → ℝ)) : Prop :=
  ∑ i : Fin m, ∑ q : Fin r, y i q = ∑ i : Fin m, (r : ℝ) • E.endow i

/-- An allocation `y` is in the core of the `r`-fold replica economy if it is replica-feasible
and no nonempty coalition `S ⊆ Fin m × Fin r` can block it with a coalition-feasible allocation
that makes every member of `S` strictly better off. -/
def InReplicaCore {m L : ℕ} (E : ExchangeEconomy m L) (r : ℕ)
    (y : Fin m → Fin r → (Fin L → ℝ)) : Prop :=
  ReplicaFeasible E r y ∧
    ¬ ∃ (S : Finset (Fin m × Fin r)) (z : Fin m → Fin r → (Fin L → ℝ)),
      S.Nonempty ∧
        (∑ a ∈ S, z a.1 a.2 = ∑ a ∈ S, E.endow a.1) ∧
        (∀ a ∈ S, E.pref a.1 (z a.1 a.2) (y a.1 a.2))

/-- Every Walrasian equilibrium allocation belongs to the core of every `r`-fold replica economy. -/
theorem walrasian_in_replica_core {m L : ℕ} (E : ExchangeEconomy m L) {p : Fin L → ℝ}
    {x : Fin m → (Fin L → ℝ)} (hW : IsWalrasianEq E p x) (r : ℕ) :
    InReplicaCore E r (fun i _ => x i) := by
  refine ⟨?_, ?_⟩
  · simp only [ReplicaFeasible, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have h_feas : ∑ i : Fin m, x i = ∑ i : Fin m, E.endow i := hW.2.1
    calc ∑ i : Fin m, (r : ℝ) • x i
        = (r : ℝ) • ∑ i : Fin m, x i := by rw [← Finset.smul_sum]
      _ = (r : ℝ) • ∑ i : Fin m, E.endow i := by rw [h_feas]
      _ = ∑ i : Fin m, (r : ℝ) • E.endow i := by rw [Finset.smul_sum]
  · rintro ⟨S, z, hS, h_feas, h_pref⟩
    have h_lt : ∀ a ∈ S, ∑ l : Fin L, p l * E.endow a.1 l < ∑ l : Fin L, p l * z a.1 a.2 l :=
      fun a ha => hW.2.2.2 a.1 (z a.1 a.2) (h_pref a ha)
    have h_sum_lt : ∑ a ∈ S, ∑ l : Fin L, p l * E.endow a.1 l <
        ∑ a ∈ S, ∑ l : Fin L, p l * z a.1 a.2 l :=
      Finset.sum_lt_sum (fun a ha => (h_lt a ha).le) ⟨hS.choose, hS.choose_spec, h_lt _ hS.choose_spec⟩
    have h_eq : ∑ a ∈ S, ∑ l : Fin L, p l * z a.1 a.2 l =
        ∑ a ∈ S, ∑ l : Fin L, p l * E.endow a.1 l := by
      calc ∑ a ∈ S, ∑ l : Fin L, p l * z a.1 a.2 l
          = ∑ l : Fin L, p l * ∑ a ∈ S, z a.1 a.2 l := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ l : Fin L, p l * ∑ a ∈ S, E.endow a.1 l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            have hl := congrFun h_feas l
            simp only [Finset.sum_apply] at hl
            rw [hl]
        _ = ∑ a ∈ S, ∑ l : Fin L, p l * E.endow a.1 l := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
    linarith

/-- **Edgeworth's Limit Theorem** (Debreu-Scarf Core Convergence):
Suppose `m ≥ 1` and `x` is a feasible equal-treatment allocation whose `r`-fold replication
belongs to the core of the `r`-fold replica economy for every `r ≥ 1`. Then there exists a nonzero
price vector `p : Fin L → ℝ` such that `(p, x)` is a Walrasian equilibrium. -/
theorem edgeworth_limit_theorem {m L : ℕ} (hm : 0 < m) (E : ExchangeEconomy m L)
    {x : Fin m → (Fin L → ℝ)} (h_feas : IsFeasible E x)
    (h_core : ∀ r : ℕ, 1 ≤ r → InReplicaCore E r (fun i _ => x i)) :
    ∃ p : Fin L → ℝ, IsWalrasianEq E p x := by
  classical
  -- Preferred net trade sets Γ i = {z | E.endow i + z ≻_i x i}
  let Γ : Fin m → Set (Fin L → ℝ) := fun i => {z | E.pref i (E.endow i + z) (x i)}
  have hΓ_open : ∀ i, IsOpen (Γ i) := fun i =>
    (E.open_upper i (x i)).preimage (continuous_const.add continuous_id)
  have hΓ_conv : ∀ i, Convex ℝ (Γ i) := by
    intro i z₁ hz₁ z₂ hz₂ a b ha hb hab
    have h_eq : E.endow i + (a • z₁ + b • z₂) =
        a • (E.endow i + z₁) + b • (E.endow i + z₂) := by
      ext l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc E.endow i l + (a * z₁ l + b * z₂ l)
          = (a + b) * E.endow i l + (a * z₁ l + b * z₂ l) := by rw [hab, one_mul]
        _ = a * (E.endow i l + z₁ l) + b * (E.endow i l + z₂ l) := by ring
    change E.pref i (E.endow i + (a • z₁ + b • z₂)) (x i)
    rw [h_eq]
    exact E.convex_upper i (x i) hz₁ hz₂ ha hb hab
  let Γ_all : Set (Fin L → ℝ) := ⋃ i : Fin m, Γ i
  let K : Set (Fin L → ℝ) := convexHull ℝ Γ_all
  have hK_open : IsOpen K := (isOpen_iUnion hΓ_open).convexHull
  have hK_conv : Convex ℝ K := convex_convexHull ℝ Γ_all
  -- Key claim: 0 ∉ K, proved by rational approximation and blocking in some r-fold replica
  have h0_not_mem : (0 : Fin L → ℝ) ∉ K := by
    intro h0
    rw [mem_convexHull_iff_exists_fintype] at h0
    obtain ⟨ι, _, w, z, hw_nonneg, hw_sum, hz_mem, hz_sum⟩ := h0
    -- Assign each j : ι to a single type φ j : Fin m with z j ∈ Γ (φ j)
    let φ : ι → Fin m := fun j => Classical.choose (Set.mem_iUnion.mp (hz_mem j))
    have hφ : ∀ j, z j ∈ Γ (φ j) := fun j => Classical.choose_spec (Set.mem_iUnion.mp (hz_mem j))
    let β : Fin m → ℝ := fun i => ∑ j : ι with φ j = i, w j
    have hβ_nonneg : ∀ i, 0 ≤ β i := fun i => Finset.sum_nonneg fun j _ => hw_nonneg j
    have hβ_sum : ∑ i : Fin m, β i = 1 := by
      calc ∑ i : Fin m, ∑ j : ι with φ j = i, w j
          = ∑ j : ι, w j := by
            rw [← Finset.sum_fiberwise (Finset.univ : Finset ι) φ w]
        _ = 1 := hw_sum
    let S₀ : Finset (Fin m) := Finset.univ.filter fun i => 0 < β i
    have hS₀_nonempty : S₀.Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      have h_all_zero : ∀ i : Fin m, β i = 0 := fun i => by
        have h_not : i ∉ S₀ := by rw [h_empty]; simp
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h_not
        exact le_antisymm h_not (hβ_nonneg i)
      have : (0 : ℝ) = 1 := by simp [h_all_zero] at hβ_sum
      norm_num at this
    let v : Fin m → (Fin L → ℝ) := fun i =>
      if h : 0 < β i then (β i)⁻¹ • ∑ j : ι with φ j = i, w j • z j else 0
    have hv_mem : ∀ i ∈ S₀, v i ∈ Γ i := by
      intro i hi
      have hβi : 0 < β i := (Finset.mem_filter.mp hi).2
      have hv_eq : v i = ∑ j : ι with φ j = i, (w j / β i) • z j := by
        simp only [v, hβi, ↓reduceDIte, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, div_eq_inv_mul]
      rw [hv_eq]
      refine (hΓ_conv i).sum_mem (fun j _ => div_nonneg (hw_nonneg j) hβi.le) ?_ ?_
      · rw [← Finset.sum_div]
        exact div_self hβi.ne'
      · intro j hj
        have hφj : φ j = i := (Finset.mem_filter.mp hj).2
        rw [← hφj]
        exact hφ j
    have hv_sum : ∑ i ∈ S₀, β i • v i = 0 := by
      have h1 : ∀ i ∈ S₀, β i • v i = ∑ j : ι with φ j = i, w j • z j := by
        intro i hi
        have hβi : 0 < β i := (Finset.mem_filter.mp hi).2
        simp only [v, hβi, ↓reduceDIte, smul_inv_smul₀ hβi.ne']
      have h2 : ∀ i ∉ S₀, ∑ j : ι with φ j = i, w j • z j = 0 := by
        intro i hi
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        have hβi : β i = 0 := le_antisymm hi (hβ_nonneg i)
        have hw_zero : ∀ j, φ j = i → w j = 0 := fun j hj => by
          have h_le : w j ≤ β i := Finset.single_le_sum (fun j' _ => hw_nonneg j')
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
          linarith [hw_nonneg j]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [hw_zero j (Finset.mem_filter.mp hj).2, zero_smul]
      calc ∑ i ∈ S₀, β i • v i
          = ∑ i ∈ S₀, ∑ j : ι with φ j = i, w j • z j := Finset.sum_congr rfl h1
        _ = ∑ i : Fin m, ∑ j : ι with φ j = i, w j • z j := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < β i)
              (fun i => ∑ j : ι with φ j = i, w j • z j)]
            have h_zero : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < β i),
                ∑ j : ι with φ j = i, w j • z j = 0 :=
              Finset.sum_eq_zero fun i hi => h2 i (by simpa [S₀] using hi)
            rw [h_zero, add_zero]
        _ = ∑ j : ι, w j • z j := by
            rw [← Finset.sum_fiberwise (Finset.univ : Finset ι) φ (fun j => w j • z j)]
        _ = 0 := hz_sum
    -- Pick i₀ ∈ S₀ and perturb v i₀ within the open set Γ i₀
    obtain ⟨i₀, hi₀⟩ := hS₀_nonempty
    have hβ_i₀ : 0 < β i₀ := (Finset.mem_filter.mp hi₀).2
    have hΓ_nhds : Γ i₀ ∈ 𝓝 (v i₀) := (hΓ_open i₀).mem_nhds (hv_mem i₀ hi₀)
    rw [Metric.mem_nhds_iff] at hΓ_nhds
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hΓ_nhds
    let B : ℝ := ∑ i ∈ S₀, ‖v i‖
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨r, hr_gt⟩ := exists_nat_gt (max 1 (B / (β i₀ * δ)))
    have hr_pos : 1 ≤ r := by
      have : (1 : ℝ) ≤ max 1 (B / (β i₀ * δ)) := le_max_left _ _
      exact_mod_cast (this.trans_lt hr_gt).le
    have hr_real_pos : (0 : ℝ) < r := by exact_mod_cast Nat.lt_of_lt_of_le zero_lt_one hr_pos
    let k : Fin m → ℕ := fun i => Nat.ceil ((r : ℝ) * β i)
    have hk_ge : ∀ i ∈ S₀, (r : ℝ) * β i ≤ k i ∧ (k i : ℝ) < (r : ℝ) * β i + 1 := by
      intro i _
      exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg hr_real_pos.le (hβ_nonneg i))⟩
    have hk_pos : ∀ i ∈ S₀, 1 ≤ k i := by
      intro i hi
      have hβi : 0 < β i := (Finset.mem_filter.mp hi).2
      exact Nat.ceil_pos.mpr (mul_pos hr_real_pos hβi)
    have hk_le_r : ∀ i ∈ S₀, k i ≤ r := by
      intro i _
      have hβ_le_one : β i ≤ 1 := by
        calc β i ≤ ∑ j : Fin m, β j := Finset.single_le_sum (fun j _ => hβ_nonneg j) (Finset.mem_univ i)
          _ = 1 := hβ_sum
      exact Nat.ceil_le.mpr (by nlinarith)
    let ε_vec : Fin L → ℝ := ∑ i ∈ S₀, ((k i : ℝ) - (r : ℝ) * β i) • v i
    have hε_norm : ‖ε_vec‖ ≤ B := by
      calc ‖∑ i ∈ S₀, ((k i : ℝ) - (r : ℝ) * β i) • v i‖
          ≤ ∑ i ∈ S₀, ‖((k i : ℝ) - (r : ℝ) * β i) • v i‖ := norm_sum_le _ _
        _ = ∑ i ∈ S₀, |((k i : ℝ) - (r : ℝ) * β i)| * ‖v i‖ := by
            refine Finset.sum_congr rfl fun i _ => norm_smul _ _
        _ ≤ ∑ i ∈ S₀, 1 * ‖v i‖ := by
            refine Finset.sum_le_sum fun i hi => ?_
            have ⟨h1, h2⟩ := hk_ge i hi
            have h_abs : |((k i : ℝ) - (r : ℝ) * β i)| ≤ 1 := by
              rw [abs_of_nonneg (by linarith)]
              linarith
            exact mul_le_mul_of_nonneg_right h_abs (norm_nonneg _)
        _ = B := by simp [B]
    have hk₀_pos : (0 : ℝ) < k i₀ := by exact_mod_cast hk_pos i₀ hi₀
    let w' : Fin m → (Fin L → ℝ) := fun i => if i = i₀ then v i₀ - (k i₀ : ℝ)⁻¹ • ε_vec else v i
    have hw'_mem : ∀ i ∈ S₀, w' i ∈ Γ i := by
      intro i hi
      by_cases h_eq : i = i₀
      · rw [h_eq]
        simp only [w', ↓reduceIte]
        refine hδ_ball ?_
        rw [Metric.mem_ball, dist_eq_norm]
        have h_sub : v i₀ - (k i₀ : ℝ)⁻¹ • ε_vec - v i₀ = -((k i₀ : ℝ)⁻¹ • ε_vec) := by abel
        rw [h_sub, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hk₀_pos.le]
        have h_k0_lb : (r : ℝ) * β i₀ ≤ k i₀ := (hk_ge i₀ hi₀).1
        have h_r_bd : B / (β i₀ * δ) < r := (le_max_right _ _).trans_lt hr_gt
        have h_prod_pos : 0 < β i₀ * δ := mul_pos hβ_i₀ hδ_pos
        have h_B_lt : B < (r : ℝ) * β i₀ * δ := by
          have := (div_lt_iff₀ h_prod_pos).mp h_r_bd
          linarith
        calc (k i₀ : ℝ)⁻¹ * ‖ε_vec‖
            ≤ (k i₀ : ℝ)⁻¹ * B := mul_le_mul_of_nonneg_left hε_norm (inv_nonneg.mpr hk₀_pos.le)
          _ ≤ ((r : ℝ) * β i₀)⁻¹ * B := by
              refine mul_le_mul_of_nonneg_right ?_ hB_nonneg
              exact inv_anti₀ (mul_pos hr_real_pos hβ_i₀) h_k0_lb
          _ < ((r : ℝ) * β i₀)⁻¹ * ((r : ℝ) * β i₀ * δ) := by
              refine mul_lt_mul_of_pos_left h_B_lt (inv_pos.mpr (mul_pos hr_real_pos hβ_i₀))
          _ = δ := by
              have h_ne : (r : ℝ) * β i₀ ≠ 0 := (mul_pos hr_real_pos hβ_i₀).ne'
              field_simp [h_ne]
      · simp only [w', h_eq, ↓reduceIte]
        exact hv_mem i hi
    have hw'_sum : ∑ i ∈ S₀, (k i : ℝ) • w' i = 0 := by
      have h_split : ∑ i ∈ S₀, (k i : ℝ) • w' i =
          (∑ i ∈ S₀, (k i : ℝ) • v i) - ε_vec := by
        calc ∑ i ∈ S₀, (k i : ℝ) • w' i
            = ∑ i ∈ S₀, ((k i : ℝ) • v i - (if i = i₀ then ε_vec else 0)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h_eq : i = i₀
              · subst h_eq; simp [w', smul_sub, smul_inv_smul₀ hk₀_pos.ne']
              · simp [w', h_eq]
          _ = (∑ i ∈ S₀, (k i : ℝ) • v i) - ∑ i ∈ S₀, (if i = i₀ then ε_vec else 0) := by
              rw [Finset.sum_sub_distrib]
          _ = (∑ i ∈ S₀, (k i : ℝ) • v i) - ε_vec := by
              simp [Finset.sum_ite_eq', hi₀]
      rw [h_split]
      have h_eq2 : ∑ i ∈ S₀, (k i : ℝ) • v i = ε_vec + ∑ i ∈ S₀, ((r : ℝ) * β i) • v i := by
        calc ∑ i ∈ S₀, (k i : ℝ) • v i
            = ∑ i ∈ S₀, (((k i : ℝ) - (r : ℝ) * β i) • v i + ((r : ℝ) * β i) • v i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← add_smul, sub_add_cancel]
          _ = ε_vec + ∑ i ∈ S₀, ((r : ℝ) * β i) • v i := by rw [Finset.sum_add_distrib]
      have h_r_sum : ∑ i ∈ S₀, ((r : ℝ) * β i) • v i = 0 := by
        calc ∑ i ∈ S₀, ((r : ℝ) * β i) • v i
            = (r : ℝ) • ∑ i ∈ S₀, β i • v i := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_smul]
          _ = 0 := by rw [hv_sum, smul_zero]
      rw [h_eq2, h_r_sum, add_zero, sub_self]
    -- Build the blocking coalition S in the r-fold replica economy
    let S : Finset (Fin m × Fin r) := Finset.univ.filter fun a => a.1 ∈ S₀ ∧ (a.2 : ℕ) < k a.1
    have hS_nonempty : S.Nonempty := by
      have hk0_lt_r : 0 < r := Nat.lt_of_lt_of_le zero_lt_one hr_pos
      refine ⟨(i₀, ⟨0, hk0_lt_r⟩), ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi₀, hk_pos i₀ hi₀⟩
    let z_block : Fin m → Fin r → (Fin L → ℝ) := fun i _ => E.endow i + w' i
    have h_block_feas : ∑ a ∈ S, z_block a.1 a.2 = ∑ a ∈ S, E.endow a.1 := by
      have h_diff : ∑ a ∈ S, z_block a.1 a.2 - ∑ a ∈ S, E.endow a.1 = ∑ a ∈ S, w' a.1 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [z_block]
      have h_sum_w' : ∑ a ∈ S, w' a.1 = ∑ i ∈ S₀, (k i : ℝ) • w' i := by
        have h_fib : ∑ a ∈ S, w' a.1 = ∑ i ∈ S₀, ∑ a ∈ S.filter (fun a => a.1 = i), w' a.1 :=
          (Finset.sum_fiberwise_of_maps_to (fun (a : Fin m × Fin r) ha =>
            (Finset.mem_filter.mp ha).2.1) (fun (a : Fin m × Fin r) => w' a.1)).symm
        rw [h_fib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have h_const : ∑ a ∈ S.filter (fun a => a.1 = i), w' a.1 =
            ∑ _ ∈ S.filter (fun a => a.1 = i), w' i :=
          Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
        rw [h_const, Finset.sum_const]
        have h_card : (S.filter fun a => a.1 = i).card = k i := by
          have h_inj : Function.Injective (fun n : Fin (k i) =>
              ((i, ⟨n.1, n.2.trans_le (hk_le_r i hi)⟩) : Fin m × Fin r)) := by
            intro a b h
            have h2 := (Prod.ext_iff.mp h).2
            exact Fin.ext (Fin.mk.inj h2)
          have h_img : S.filter (fun a => a.1 = i) =
              Finset.univ.image (fun n : Fin (k i) =>
                ((i, ⟨n.1, n.2.trans_le (hk_le_r i hi)⟩) : Fin m × Fin r)) := by
            ext ⟨i', q⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Prod.mk.injEq]
            constructor
            · rintro ⟨⟨_, hq⟩, rfl⟩
              exact ⟨⟨q.1, hq⟩, rfl, Fin.ext rfl⟩
            · rintro ⟨n, rfl, hq⟩
              refine ⟨⟨hi, ?_⟩, rfl⟩
              rw [← hq]
              exact n.2
          rw [h_img, Finset.card_image_of_injective _ h_inj, Finset.card_univ, Fintype.card_fin]
        rw [h_card, Nat.cast_smul_eq_nsmul ℝ]
      rw [sub_eq_zero.mp (h_diff.trans (h_sum_w'.trans hw'_sum))]
    have h_block_pref : ∀ a ∈ S, E.pref a.1 (z_block a.1 a.2) (x a.1) := by
      intro a ha
      have ha_S₀ : a.1 ∈ S₀ := (Finset.mem_filter.mp ha).2.1
      exact hw'_mem a.1 ha_S₀
    exact (h_core r hr_pos).2 ⟨S, z_block, hS_nonempty, h_block_feas, h_block_pref⟩
  -- Apply Hahn-Banach separation to 0 ∉ K
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hK_conv hK_open h0_not_mem
  let p : Fin L → ℝ := fun l => f (Pi.single l 1)
  have hf_eq : ∀ z : Fin L → ℝ, f z = ∑ l : Fin L, p l * z l := by
    intro z
    have hz_eq : z = ∑ l : Fin L, z l • Pi.single l (1 : ℝ) := by
      ext l'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have h_strict : ∀ i y, E.pref i y (x i) →
      ∑ l : Fin L, p l * E.endow i l < ∑ l : Fin L, p l * y l := by
    intro i y hy
    have h_mem : y - E.endow i ∈ K := by
      refine subset_convexHull ℝ Γ_all (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      change E.pref i (E.endow i + (y - E.endow i)) (x i)
      simpa [add_sub_cancel] using hy
    have h_lt := hf (y - E.endow i) h_mem
    rw [map_zero, map_sub, hf_eq y, hf_eq (E.endow i)] at h_lt
    linarith
  -- Deduce budget inequalities p · ω_i ≤ p · x_i by local non-satiation
  have h_le : ∀ i, ∑ l : Fin L, p l * E.endow i l ≤ ∑ l : Fin L, p l * x i l := by
    intro i
    have h_seq : ∀ n : ℕ, ∃ y : Fin L → ℝ, dist y (x i) < 1 / ((n : ℝ) + 1) ∧ E.pref i y (x i) :=
      fun n => E.locally_nonsatiated i (x i) (1 / ((n : ℝ) + 1)) (by positivity)
    choose y hy_dist hy_pref using h_seq
    have h_tend_y : Tendsto y atTop (𝓝 (x i)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hy_dist n).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have h_tend_p : Tendsto (fun n => ∑ l : Fin L, p l * y n l) atTop
        (𝓝 (∑ l : Fin L, p l * x i l)) := by
      have h_cont : Continuous (fun z : Fin L → ℝ => ∑ l : Fin L, p l * z l) := by fun_prop
      exact h_cont.continuousAt.tendsto.comp h_tend_y
    exact ge_of_tendsto h_tend_p (Eventually.of_forall fun n => (h_strict i (y n) (hy_pref n)).le)
  -- Sum over i and use feasibility to get equality p · x_i = p · ω_i for all i
  have h_sum_zero : ∑ i : Fin m, (∑ l : Fin L, p l * x i l - ∑ l : Fin L, p l * E.endow i l) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h_eq : ∑ i : Fin m, ∑ l : Fin L, p l * x i l =
        ∑ i : Fin m, ∑ l : Fin L, p l * E.endow i l := by
      calc ∑ i : Fin m, ∑ l : Fin L, p l * x i l
          = ∑ l : Fin L, p l * ∑ i : Fin m, x i l := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ l : Fin L, p l * ∑ i : Fin m, E.endow i l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            have hl := congrFun h_feas l
            simp only [Finset.sum_apply] at hl
            rw [hl]
        _ = ∑ i : Fin m, ∑ l : Fin L, p l * E.endow i l := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
    rw [h_eq, sub_self]
  have h_budget : ∀ i, ∑ l : Fin L, p l * x i l ≤ ∑ l : Fin L, p l * E.endow i l := by
    have h_eq_each : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ∑ l : Fin L, p l * x i l - ∑ l : Fin L, p l * E.endow i l = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (h_le i)).mp h_sum_zero
    intro i
    linarith [h_eq_each i (Finset.mem_univ i)]
  have hp_ne_zero : p ≠ 0 := by
    intro hp0
    obtain ⟨y, _, hy⟩ := E.locally_nonsatiated ⟨0, hm⟩ (x ⟨0, hm⟩) 1 zero_lt_one
    have h_lt := h_strict ⟨0, hm⟩ y hy
    simp [hp0] at h_lt
  exact ⟨p, hp_ne_zero, h_feas, h_budget, h_strict⟩

end EdgeworthLimit
