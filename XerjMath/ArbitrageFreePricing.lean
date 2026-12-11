module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The Fundamental Theorem of Arbitrage-Free Pricing (First FTAP)

This file formalizes the **First Fundamental Theorem of Asset Pricing (First FTAP)** for a
finite single-period financial market: a market with initial asset prices `S₀ : Fin n → ℝ` and
state-contingent payoff matrix `D : Matrix (Fin m) (Fin n) ℝ` is **arbitrage-free** if and only
if there exists a strictly positive **state-price vector** `ψ : Fin m → ℝ` (`∀ ω, 0 < ψ ω` and
`Dᵀ.mulVec ψ = S₀`). Equivalently, when a risk-free bond with gross return `R > 0` is traded,
the market is arbitrage-free if and only if there exists an **equivalent martingale (risk-neutral)
probability measure** `q : Fin m → ℝ`.

## Main results

* `ArbitrageFreePricing.IsArbitrage` & `ArbitrageFreePricing.IsArbitrageFree`: no-arbitrage
  condition for a finite single-period market `(S₀, D)`.
* `ArbitrageFreePricing.IsStatePrice`: strictly positive state-price vector `ψ` with `Dᵀ *ᵥ ψ = S₀`.
* `ArbitrageFreePricing.IsRiskNeutralMeasure`: strictly positive probability measure `q` pricing
  every asset by discounted expectation `S₀ j = R⁻¹ * ∑ ω, q ω * D ω j`.
* `ArbitrageFreePricing.isArbitrageFree_of_exists_statePrice`: existence of a state-price vector
  implies no arbitrage.
* `ArbitrageFreePricing.exists_statePrice_of_isArbitrageFree`: no arbitrage implies existence of a
  strictly positive state-price vector (proved via Hahn–Banach separation of the compact standard
  simplex from the closed payoff-cost subspace).
* `ArbitrageFreePricing.first_ftap`: **First Fundamental Theorem of Asset Pricing**:
  `IsArbitrageFree S₀ D ↔ ∃ ψ, IsStatePrice S₀ D ψ`.
* `ArbitrageFreePricing.first_ftap_riskNeutral`: **Risk-neutral probability measure (EMM) form**:
  when a risk-free bond of price `1` and gross return `R > 0` exists,
  `IsArbitrageFree S₀ D ↔ ∃ q, IsRiskNeutralMeasure S₀ D R q`.
-/

public section

namespace ArbitrageFreePricing

open Matrix Finset

variable {m n : ℕ}

/-- A portfolio `θ : Fin n → ℝ` is an **arbitrage** if its future payoff `D *ᵥ θ` is nonnegative
in every state, its initial cost `S₀ ⬝ᵥ θ` is nonpositive, and either its initial cost is strictly
negative or its future payoff is strictly positive in at least one state. -/
@[expose] def IsArbitrage (S₀ : Fin n → ℝ) (D : Matrix (Fin m) (Fin n) ℝ) (θ : Fin n → ℝ) : Prop :=
  (∀ ω : Fin m, 0 ≤ (D.mulVec θ) ω) ∧
    (S₀ ⬝ᵥ θ < 0 ∨ (S₀ ⬝ᵥ θ ≤ 0 ∧ ∃ ω : Fin m, 0 < (D.mulVec θ) ω))

/-- A market `(S₀, D)` is **arbitrage-free** if it admits no arbitrage portfolio. -/
@[expose] def IsArbitrageFree (S₀ : Fin n → ℝ) (D : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ θ : Fin n → ℝ, ¬IsArbitrage S₀ D θ

/-- A **state-price vector** (Arrow–Debreu pricing kernel) is a strictly positive vector
`ψ : Fin m → ℝ` satisfying `Dᵀ *ᵥ ψ = S₀`. -/
@[expose] def IsStatePrice (S₀ : Fin n → ℝ) (D : Matrix (Fin m) (Fin n) ℝ) (ψ : Fin m → ℝ) : Prop :=
  (∀ ω : Fin m, 0 < ψ ω) ∧ Dᵀ.mulVec ψ = S₀

/-- An **equivalent martingale (risk-neutral) probability measure** for gross risk-free return `R`:
a strictly positive probability distribution `q : Fin m → ℝ` such that every asset's initial price
equals its discounted expected payoff `S₀ j = R⁻¹ * ∑ ω, q ω * D ω j`. -/
@[expose] def IsRiskNeutralMeasure (S₀ : Fin n → ℝ) (D : Matrix (Fin m) (Fin n) ℝ)
    (R : ℝ) (q : Fin m → ℝ) : Prop :=
  (∀ ω : Fin m, 0 < q ω) ∧ (∑ ω : Fin m, q ω = 1) ∧
    ∀ j : Fin n, S₀ j = R⁻¹ * ∑ ω : Fin m, q ω * D ω j

/-- Easy direction of the First FTAP: if a strictly positive state-price vector exists, then the
market is arbitrage-free. -/
theorem isArbitrageFree_of_exists_statePrice {S₀ : Fin n → ℝ} {D : Matrix (Fin m) (Fin n) ℝ}
    (hψ : ∃ ψ : Fin m → ℝ, IsStatePrice S₀ D ψ) :
    IsArbitrageFree S₀ D := by
  obtain ⟨ψ, hψ_pos, hψ_eq⟩ := hψ
  intro θ ⟨hpay, hcost⟩
  have hdot : S₀ ⬝ᵥ θ = ∑ ω : Fin m, ψ ω * (D.mulVec θ) ω := by
    rw [← hψ_eq]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun j _ => by ring
  have hnonneg : ∀ ω ∈ (Finset.univ : Finset (Fin m)), 0 ≤ ψ ω * (D.mulVec θ) ω :=
    fun ω _ => mul_nonneg (hψ_pos ω).le (hpay ω)
  have hsum_nonneg : 0 ≤ S₀ ⬝ᵥ θ := by
    rw [hdot]
    exact Finset.sum_nonneg hnonneg
  rcases hcost with hlt | ⟨hle, ω₀, hpos⟩
  · linarith
  · have hstrict : 0 < ∑ ω : Fin m, ψ ω * (D.mulVec θ) ω :=
      Finset.sum_pos' hnonneg ⟨ω₀, Finset.mem_univ ω₀, mul_pos (hψ_pos ω₀) hpos⟩
    linarith

/-- Hard direction of the First FTAP: every arbitrage-free finite single-period market admits a
strictly positive state-price vector. -/
theorem exists_statePrice_of_isArbitrageFree {S₀ : Fin n → ℝ} {D : Matrix (Fin m) (Fin n) ℝ}
    (hAF : IsArbitrageFree S₀ D) :
    ∃ ψ : Fin m → ℝ, IsStatePrice S₀ D ψ := by
  -- Subspace `W = { (-S₀ ⬝ᵥ θ, D *ᵥ θ) | θ : Fin n → ℝ }`
  let Φ : (Fin n → ℝ) →ₗ[ℝ] ℝ × (Fin m → ℝ) :=
    { toFun := fun θ => (-(S₀ ⬝ᵥ θ), D.mulVec θ)
      map_add' := fun θ₁ θ₂ => by
        ext
        · simp [dotProduct_add]; ring
        · simp [Matrix.mulVec_add]
      map_smul' := fun c θ => by
        ext
        · simp [dotProduct_smul]
        · simp [Matrix.mulVec_smul] }
  let W : Submodule ℝ (ℝ × (Fin m → ℝ)) := LinearMap.range Φ
  have hW_conv : Convex ℝ (W : Set (ℝ × (Fin m → ℝ))) := W.convex
  have hW_closed : IsClosed (W : Set (ℝ × (Fin m → ℝ))) := W.isClosed_of_finiteDimensional
  -- Compact convex simplex `Δ = { (t, y) | 0 ≤ t, 0 ≤ y, t + ∑ y = 1 }`
  let Δ : Set (ℝ × (Fin m → ℝ)) :=
    { p | 0 ≤ p.1 ∧ (∀ ω : Fin m, 0 ≤ p.2 ω) ∧ p.1 + ∑ ω : Fin m, p.2 ω = 1 }
  have hΔ_conv : Convex ℝ Δ := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    refine ⟨add_nonneg (mul_nonneg ha hp₁.1) (mul_nonneg hb hp₂.1),
      fun ω => add_nonneg (mul_nonneg ha (hp₁.2.1 ω)) (mul_nonneg hb (hp₂.2.1 ω)), ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := hp₁.2.2
    have h2 := hp₂.2.2
    nlinarith
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed { p : ℝ × (Fin m → ℝ) | 0 ≤ p.1 } :=
      isClosed_le continuous_const continuous_fst
    have h2 : IsClosed { p : ℝ × (Fin m → ℝ) | ∀ ω : Fin m, 0 ≤ p.2 ω } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun ω =>
        isClosed_le continuous_const ((continuous_apply ω).comp continuous_snd)
    have hsum_cont : Continuous (fun p : ℝ × (Fin m → ℝ) => p.1 + ∑ ω : Fin m, p.2 ω) := by
      fun_prop
    have h3 : IsClosed { p : ℝ × (Fin m → ℝ) | p.1 + ∑ ω : Fin m, p.2 ω = 1 } :=
      isClosed_eq hsum_cont continuous_const
    exact h1.inter (h2.inter h3)
  have hΔ_bdd : Bornology.IsBounded Δ := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
      have hsum_nonneg : 0 ≤ ∑ ω : Fin m, p.2 ω := Finset.sum_nonneg fun ω _ => hp.2.1 ω
      linarith [hp.2.2]
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hp.2.1 ω)]
      have hle : p.2 ω ≤ ∑ ω' : Fin m, p.2 ω' :=
        Finset.single_le_sum (fun ω' _ => hp.2.1 ω') (Finset.mem_univ ω)
      linarith [hp.1, hp.2.2]
  have hΔ_compact : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_closed hΔ_bdd
  -- Disjointness `Δ ∩ W = ∅` from no-arbitrage
  have hdisj : Disjoint Δ (W : Set (ℝ × (Fin m → ℝ))) := by
    rw [Set.disjoint_left]
    rintro ⟨t, y⟩ hpΔ ⟨θ, hΦθ⟩
    have ht_eq : -(S₀ ⬝ᵥ θ) = t := congrArg Prod.fst hΦθ
    have hy_eq : D.mulVec θ = y := congrArg Prod.snd hΦθ
    apply hAF θ
    refine ⟨fun ω => hy_eq ▸ hpΔ.2.1 ω, ?_⟩
    by_cases ht_pos : 0 < t
    · left; linarith
    · right
      refine ⟨by linarith [hpΔ.1], ?_⟩
      have ht0 : t = 0 := le_antisymm (not_lt.mp ht_pos) hpΔ.1
      have hsum1 : ∑ ω : Fin m, y ω = 1 := by linarith [hpΔ.2.2]
      have hne : ∃ ω : Fin m, 0 < y ω := by
        by_contra hall
        push Not at hall
        have hsum0 : ∑ ω : Fin m, y ω ≤ 0 := Finset.sum_nonpos fun ω _ => hall ω
        linarith
      obtain ⟨ω, hω⟩ := hne
      exact ⟨ω, hy_eq ▸ hω⟩
  -- Apply Hahn–Banach separation of compact convex `Δ` and closed convex `W`
  obtain ⟨L, u, v, hLΔ, huv, hLW⟩ :=
    geometric_hahn_banach_compact_closed hΔ_conv hΔ_compact hW_conv hW_closed hdisj
  -- Since `W` is a linear subspace, `0 ∈ W` gives `v < 0` and `L` vanishes identically on `W`
  have hv_neg : v < 0 := by
    have h0 := hLW 0 W.zero_mem
    rwa [map_zero] at h0
  have hL_neg_on_Δ : ∀ p ∈ Δ, L p < 0 := fun p hp => lt_trans (hLΔ p hp) (lt_trans huv hv_neg)
  have hL_zero_on_W : ∀ b ∈ W, L b = 0 := by
    intro b hb
    by_contra hne
    let c : ℝ := (v - 1) / L b
    have hcb : c • b ∈ W := W.smul_mem c hb
    have hlt := hLW (c • b) hcb
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
    linarith
  -- Extract coordinates `α = L (1, 0) < 0` and `β ω = L (0, Pi.single ω 1) < 0`
  let α : ℝ := L (1, 0)
  let β : Fin m → ℝ := fun ω => L (0, Pi.single ω 1)
  have hα_neg : α < 0 :=
    hL_neg_on_Δ (1, 0) ⟨zero_le_one, fun _ => le_rfl, by simp⟩
  have hβ_neg : ∀ ω : Fin m, β ω < 0 := fun ω =>
    hL_neg_on_Δ (0, Pi.single ω 1) ⟨le_rfl, fun ω' => by
      by_cases h : ω' = ω <;> simp [h], by simp⟩
  have hL_eq : ∀ (t : ℝ) (y : Fin m → ℝ), L (t, y) = α * t + ∑ ω : Fin m, β ω * y ω := by
    intro t y
    have hdecomp : (t, y) = t • ((1 : ℝ), (0 : Fin m → ℝ)) +
        ∑ ω : Fin m, y ω • ((0 : ℝ), Pi.single ω (1 : ℝ)) := by
      ext
      · simp [Prod.fst_sum]
      · rename_i ω
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_add, map_smul, map_sum]
    simp only [map_smul, smul_eq_mul, α, β]
    rw [mul_comm t]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => mul_comm _ _
  -- Define strictly positive state-price vector `ψ ω = β ω / α`
  refine ⟨fun ω => β ω / α, fun ω => div_pos_of_neg_of_neg (hβ_neg ω) hα_neg, ?_⟩
  ext j
  have hmem : Φ (Pi.single j 1) ∈ W := ⟨Pi.single j 1, rfl⟩
  have h0 := hL_zero_on_W _ hmem
  have hΦj : Φ (Pi.single j 1) = (-S₀ j, fun ω => D ω j) := by
    ext
    · simp [Φ, dotProduct, Pi.single_apply]
    · rename_i ω
      simp [Φ, dotProduct, Pi.single_apply]
  rw [hΦj, hL_eq] at h0
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
  have hsum : ∑ ω : Fin m, D ω j * (β ω / α) = (∑ ω : Fin m, β ω * D ω j) / α := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hsum, div_eq_iff hα_neg.ne]
  linarith

/-- **First Fundamental Theorem of Asset Pricing (First FTAP)**:
a finite single-period financial market `(S₀, D)` is arbitrage-free if and only if there exists
a strictly positive state-price vector `ψ` (`∀ ω, 0 < ψ ω` and `Dᵀ *ᵥ ψ = S₀`). -/
theorem first_ftap (S₀ : Fin n → ℝ) (D : Matrix (Fin m) (Fin n) ℝ) :
    IsArbitrageFree S₀ D ↔ ∃ ψ : Fin m → ℝ, IsStatePrice S₀ D ψ :=
  ⟨exists_statePrice_of_isArbitrageFree, isArbitrageFree_of_exists_statePrice⟩

/-- **First FTAP (Equivalent Martingale / Risk-Neutral Probability Measure form)**:
when a risk-free bond `j₀` with initial price `S₀ j₀ = 1` and constant positive payoff
`D ω j₀ = R > 0` is traded, the market is arbitrage-free if and only if there exists a strictly
positive risk-neutral probability measure `q : Fin m → ℝ`. -/
theorem first_ftap_riskNeutral (S₀ : Fin n → ℝ) (D : Matrix (Fin m) (Fin n) ℝ)
    {R : ℝ} (hR : 0 < R) (j₀ : Fin n) (hS₀ : S₀ j₀ = 1) (hD₀ : ∀ ω : Fin m, D ω j₀ = R) :
    IsArbitrageFree S₀ D ↔ ∃ q : Fin m → ℝ, IsRiskNeutralMeasure S₀ D R q := by
  rw [first_ftap]
  constructor
  · rintro ⟨ψ, hψ_pos, hψ_eq⟩
    refine ⟨fun ω => R * ψ ω, fun ω => mul_pos hR (hψ_pos ω), ?_, fun j => ?_⟩
    · have hj₀ := congrFun hψ_eq j₀
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, hD₀, hS₀] at hj₀
      exact hj₀
    · have hj := congrFun hψ_eq j
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct] at hj
      rw [← hj]
      have hfactor : ∑ ω : Fin m, R * ψ ω * D ω j = R * ∑ ω : Fin m, D ω j * ψ ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => by ring
      rw [hfactor, inv_mul_cancel_left₀ hR.ne']
  · rintro ⟨q, hq_pos, _, hq_price⟩
    refine ⟨fun ω => R⁻¹ * q ω, fun ω => mul_pos (inv_pos.mpr hR) (hq_pos ω), ?_⟩
    ext j
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, hq_price j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring

end ArbitrageFreePricing

end
