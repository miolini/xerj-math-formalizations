module

public import Mathlib

/-!
# The Bondareva-Shapley Theorem

This file formalizes the **Bondareva-Shapley theorem** for cooperative transferable-utility
(TU) games `v : Finset N → ℝ` on a finite player set `N`.

- `BondarevaShapley.Core v`: The core of the game `v`, consisting of all efficient
  payoff allocations `x : N → ℝ` (`∑ i, x i = v Finset.univ`) that are coalitionally rational
  (`∀ S : Finset N, v S ≤ ∑ i ∈ S, x i`).
- `BondarevaShapley.IsBalanced v`: Balancedness of `v`, meaning that for every nonnegative
  weight function `lam : Finset N → ℝ` satisfying `∀ i, ∑ S with i ∈ S, lam S = 1`, we have
  `∑ S, lam S * v S ≤ v Finset.univ`.
- `BondarevaShapley.bondareva_shapley`: `(Core v).Nonempty ↔ IsBalanced v`.
-/

@[expose] public section

namespace BondarevaShapley

open Filter Topology

/-- The **core** of a cooperative TU-game `v : Finset N → ℝ`: the set of payoff vectors
`x : N → ℝ` satisfying efficiency (`∑ i, x i = v Finset.univ`) and coalitional rationality
(`∀ S : Finset N, v S ≤ ∑ i ∈ S, x i`). -/
def Core {N : Type*} [Fintype N] (v : Finset N → ℝ) : Set (N → ℝ) :=
  {x | (∑ i, x i = v Finset.univ) ∧ ∀ S : Finset N, v S ≤ ∑ i ∈ S, x i}

/-- **Balancedness** of a cooperative TU-game `v : Finset N → ℝ`: for every balanced collection
of nonnegative weights `lam : Finset N → ℝ` (`∀ i, ∑ S with i ∈ S, lam S = 1`),
`∑ S, lam S * v S ≤ v Finset.univ`. -/
def IsBalanced {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) : Prop :=
  ∀ lam : Finset N → ℝ, (∀ S, 0 ≤ lam S) →
    (∀ i, ∑ S with i ∈ S, lam S = 1) →
    ∑ S, lam S * v S ≤ v Finset.univ

private lemma isBalanced_of_core_nonempty {N : Type*} [Fintype N] [DecidableEq N]
    {v : Finset N → ℝ} (h_core : (Core v).Nonempty) : IsBalanced v := by
  obtain ⟨x, hx_eff, hx_rat⟩ := h_core
  intro lam hlam_nonneg hlam_bal
  calc
    ∑ S : Finset N, lam S * v S
        ≤ ∑ S : Finset N, lam S * ∑ i ∈ S, x i := by
          refine Finset.sum_le_sum fun S _ => ?_
          exact mul_le_mul_of_nonneg_left (hx_rat S) (hlam_nonneg S)
    _ = ∑ S : Finset N, ∑ i ∈ S, lam S * x i := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ i : N, ∑ S with i ∈ S, lam S * x i := by
          have h_swap : (∑ S : Finset N, ∑ i ∈ S, lam S * x i) =
              ∑ S : Finset N, ∑ i : N, if i ∈ S then lam S * x i else 0 := by
            refine Finset.sum_congr rfl fun S _ => ?_
            simp [Finset.sum_ite_mem]
          rw [h_swap, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Finset.sum_filter]
    _ = ∑ i : N, (∑ S with i ∈ S, lam S) * x i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul]
    _ = ∑ i : N, x i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hlam_bal i, one_mul]
    _ = v Finset.univ := hx_eff

private lemma sum_nonempty_subtype {N : Type*} [Fintype N] [DecidableEq N]
    (f : Finset N → ℝ) :
    (∑ S : {S : Finset N // S.Nonempty}, f S.1) =
      ∑ S : Finset N, if S.Nonempty then f S else 0 := by
  rw [← Finset.sum_filter,
    ← Finset.sum_subtype (Finset.univ.filter Finset.Nonempty) (fun _ => by simp) f]

private lemma approx_core_of_isBalanced {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {v : Finset N → ℝ} (hv_bal : IsBalanced v) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : N → ℝ, (∑ i, x i < v Finset.univ + ε) ∧
      ∀ S : Finset N, S.Nonempty → v S - ε < ∑ i ∈ S, x i := by
  let ι := Unit ⊕ {S : Finset N // S.Nonempty} ⊕ Unit
  let a : ι → (Option N → ℝ) := fun k => match k with
    | Sum.inl () => fun o => match o with | none => 1 | some _ => 0
    | Sum.inr (Sum.inl S) => fun o => match o with
        | none => -(v S.1) + ε
        | some i => if i ∈ S.1 then 1 else 0
    | Sum.inr (Sum.inr ()) => fun o => match o with
        | none => v Finset.univ + ε
        | some _ => -1
  let K : Set (Option N → ℝ) := convexHull ℝ (Set.range a)
  have hK_convex : Convex ℝ K := convex_convexHull ℝ _
  have hK_closed : IsClosed K := ((Set.finite_range a).isCompact_convexHull ℝ).isClosed
  have h0_not_mem : (0 : Option N → ℝ) ∉ K := by
    intro h0
    dsimp only [K] at h0
    rw [convexHull_range_eq_exists_affineCombination] at h0
    obtain ⟨s, w, hw_nonneg, hw_sum, hw_comb⟩ := h0
    let w' : ι → ℝ := fun k => if k ∈ s then w k else 0
    have hw'_nonneg : ∀ k, 0 ≤ w' k := fun k => by
      by_cases hk : k ∈ s
      · simp [w', hk, hw_nonneg k hk]
      · simp [w', hk]
    have hw'_sum : ∑ k : ι, w' k = 1 := by
      simp only [w', ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hw_sum
    have hw'_comb : ∑ k : ι, w' k • a k = 0 := by
      have h_eq : ∑ k : ι, w' k • a k = s.affineCombination ℝ a w := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
        simp only [w', ite_smul, zero_smul, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h_eq, hw_comb]
    let t₀ : ℝ := w' (Sum.inl ())
    let μ : Finset N → ℝ := fun S => if hS : S.Nonempty then w' (Sum.inr (Sum.inl ⟨S, hS⟩)) else 0
    let μ_univ : ℝ := w' (Sum.inr (Sum.inr ()))
    have ht₀ : 0 ≤ t₀ := hw'_nonneg _
    have hμ_nonneg : ∀ S, 0 ≤ μ S := fun S => by
      by_cases hS : S.Nonempty
      · simp [μ, hS, hw'_nonneg]
      · simp [μ, hS]
    have hμ_univ_nonneg : 0 ≤ μ_univ := hw'_nonneg _
    have h_coord_some : ∀ i : N, (∑ S with i ∈ S, μ S) = μ_univ := by
      intro i
      have h_eval := congr_fun hw'_comb (some i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h_eval
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h_eval
      simp only [Fintype.sum_unique, a, mul_zero, zero_add, mul_neg, mul_one] at h_eval
      have h_sum_S : ∑ S : {S : Finset N // S.Nonempty},
          w' (Sum.inr (Sum.inl S)) * (if i ∈ S.1 then (1 : ℝ) else 0) =
          ∑ S with i ∈ S, μ S := by
        let g : Finset N → ℝ := fun S => μ S * (if i ∈ S then (1 : ℝ) else 0)
        have h_eq1 : (∑ S : {S : Finset N // S.Nonempty},
            w' (Sum.inr (Sum.inl S)) * (if i ∈ S.1 then (1 : ℝ) else 0)) =
            ∑ S : {S : Finset N // S.Nonempty}, g S.1 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          simp [g, μ, S.2]
        rw [h_eq1, sum_nonempty_subtype g, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S.Nonempty
        · simp [g, hS]
        · have hiS : i ∉ S := fun hi => hS ⟨i, hi⟩
          simp [g, hS, hiS]
      rw [h_sum_S] at h_eval
      linarith
    have hμ_univ_pos : 0 < μ_univ := by
      rcases lt_or_eq_of_le hμ_univ_nonneg with h_pos | h_zero
      · exact h_pos
      · exfalso
        have h_all_zero : ∀ S : Finset N, μ S = 0 := by
          intro S
          by_cases hS : S.Nonempty
          · obtain ⟨i, hi⟩ := hS
            have h_sum_zero := h_coord_some i
            rw [← h_zero] at h_sum_zero
            have h_le : μ S ≤ ∑ T with i ∈ T, μ T :=
              Finset.single_le_sum (fun T _ => hμ_nonneg T) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hi⟩)
            linarith [hμ_nonneg S]
          · simp [μ, hS]
        have h_sum_w' : t₀ + ∑ S : {S : Finset N // S.Nonempty}, w' (Sum.inr (Sum.inl S)) + μ_univ = 1 := by
          rw [← hw'_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp [t₀, μ_univ, add_assoc]
        have h_mid_zero : ∑ S : {S : Finset N // S.Nonempty}, w' (Sum.inr (Sum.inl S)) = 0 := by
          refine Finset.sum_eq_zero fun S _ => ?_
          simpa [μ, S.2] using h_all_zero S.1
        rw [h_mid_zero, ← h_zero, add_zero, add_zero] at h_sum_w'
        have h_none := congr_fun hw'_comb none
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h_none
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h_none
        simp only [Fintype.sum_unique, a, mul_one] at h_none
        have h_mid_none : ∑ S : {S : Finset N // S.Nonempty},
            w' (Sum.inr (Sum.inl S)) * (-(v S.1) + ε) = 0 := by
          refine Finset.sum_eq_zero fun S _ => ?_
          have h0S : w' (Sum.inr (Sum.inl S)) = 0 := by
            simpa [μ, S.2] using h_all_zero S.1
          simp [h0S]
        rw [h_mid_none] at h_none
        have ht₀_zero : t₀ = 0 := by
          have h1 : w' (Sum.inl default) = t₀ := rfl
          have h2 : w' (Sum.inr (Sum.inr default)) = μ_univ := rfl
          rw [h1, h2, ← h_zero] at h_none
          linarith
        linarith
    let lam : Finset N → ℝ := fun S => μ S / μ_univ
    have hlam_nonneg : ∀ S, 0 ≤ lam S := fun S => div_nonneg (hμ_nonneg S) hμ_univ_nonneg
    have hlam_bal : ∀ i, ∑ S with i ∈ S, lam S = 1 := fun i => by
      simp only [lam, ← Finset.sum_div, h_coord_some i, div_self hμ_univ_pos.ne']
    have h_bal := hv_bal lam hlam_nonneg hlam_bal
    have h_none := congr_fun hw'_comb none
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h_none
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h_none
    simp only [Fintype.sum_unique, a, mul_one] at h_none
    have h_sum_S_none : ∑ S : {S : Finset N // S.Nonempty},
        w' (Sum.inr (Sum.inl S)) * (-(v S.1) + ε) =
        ∑ S : Finset N, μ S * (-(v S) + ε) := by
      let g : Finset N → ℝ := fun S => μ S * (-(v S) + ε)
      have h_eq1 : (∑ S : {S : Finset N // S.Nonempty},
          w' (Sum.inr (Sum.inl S)) * (-(v S.1) + ε)) =
          ∑ S : {S : Finset N // S.Nonempty}, g S.1 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        simp [g, μ, S.2]
      rw [h_eq1, sum_nonempty_subtype g]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : S.Nonempty <;> simp [g, μ, hS]
    rw [h_sum_S_none] at h_none
    have h_div := congr_arg (fun z : ℝ => z / μ_univ) h_none
    simp only [zero_div, add_div, Finset.sum_div] at h_div
    have h_eq1 : (∑ S : Finset N, μ S * (-(v S) + ε) / μ_univ) =
        -(∑ S : Finset N, lam S * v S) + ε * ∑ S : Finset N, lam S := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [lam]
      ring
    have h_eq2 : μ_univ * (v Finset.univ + ε) / μ_univ = v Finset.univ + ε := by
      rw [mul_div_cancel_left₀ _ hμ_univ_pos.ne']
    rw [show w' (Sum.inl default) = t₀ from rfl,
      show w' (Sum.inr (Sum.inr default)) = μ_univ from rfl] at h_div
    rw [h_eq1, h_eq2] at h_div
    have h_t0_nonneg : 0 ≤ t₀ / μ_univ := div_nonneg ht₀ hμ_univ_nonneg
    have h_sum_lam_nonneg : 0 ≤ ∑ S : Finset N, lam S :=
      Finset.sum_nonneg fun S _ => hlam_nonneg S
    nlinarith
  obtain ⟨f, u, hf0, hfu⟩ := geometric_hahn_banach_point_closed hK_convex hK_closed h0_not_mem
  rw [map_zero] at hf0
  have hf_pos : ∀ k : ι, 0 < f (a k) := fun k =>
    hf0.trans (hfu (a k) (subset_convexHull ℝ _ (Set.mem_range_self k)))
  let α : ℝ := f (Pi.single none 1)
  let y : N → ℝ := fun i => f (Pi.single (some i) 1)
  have hf_decomp : ∀ v' : Option N → ℝ, f v' = v' none * α + ∑ i : N, v' (some i) * y i := by
    intro v'
    have h_eq : v' = v' none • Pi.single none (1 : ℝ) +
        ∑ i : N, v' (some i) • Pi.single (some i) (1 : ℝ) := by
      ext o
      rcases o with _ | i
      · simp
      · simp [Pi.single_apply, Option.some.injEq, mul_ite, mul_one, mul_zero, Finset.mem_univ]
    conv_lhs => rw [h_eq]
    rw [map_add, map_sum]
    simp [map_smul, α, y, smul_eq_mul]
  have hα_pos : 0 < α := by
    have h1 := hf_pos (Sum.inl ())
    rw [hf_decomp] at h1
    simpa [a] using h1
  let x : N → ℝ := fun i => y i / α
  refine ⟨x, ?_, ?_⟩
  · have h_univ := hf_pos (Sum.inr (Sum.inr ()))
    rw [hf_decomp] at h_univ
    simp only [a, neg_mul, one_mul, Finset.sum_neg_distrib] at h_univ
    have h_div : 0 < (v Finset.univ + ε) - ∑ i : N, y i / α := by
      have : (v Finset.univ + ε) * α - ∑ i : N, y i > 0 := by linarith
      have h_pos_div := div_pos this hα_pos
      rwa [sub_div, mul_div_cancel_right₀ _ hα_pos.ne', Finset.sum_div] at h_pos_div
    dsimp only [x]
    linarith
  · intro S hS
    have hS_pos := hf_pos (Sum.inr (Sum.inl ⟨S, hS⟩))
    rw [hf_decomp] at hS_pos
    simp only [a, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter] at hS_pos
    have h_pos_div := div_pos hS_pos hα_pos
    rw [add_div, mul_div_cancel_right₀ _ hα_pos.ne', Finset.sum_div] at h_pos_div
    dsimp only [x]
    linarith

/-- **Bondareva-Shapley theorem**: For any cooperative TU-game `v : Finset N → ℝ` with
`v ∅ = 0`, the core of `v` is nonempty if and only if `v` is balanced. -/
theorem bondareva_shapley {N : Type*} [Fintype N] [DecidableEq N]
    {v : Finset N → ℝ} (hv₀ : v ∅ = 0) :
    (Core v).Nonempty ↔ IsBalanced v := by
  refine ⟨isBalanced_of_core_nonempty, fun hv_bal => ?_⟩
  by_cases hN : IsEmpty N
  · refine ⟨0, ?_, ?_⟩
    · simp [hv₀]
    · intro S
      simp [Subsingleton.elim S (∅ : Finset N), hv₀]
  have : Nonempty N := not_isEmpty_iff.mp hN
  have h_seq : ∀ n : ℕ, ∃ x : N → ℝ,
      (∑ i, x i < v Finset.univ + 1 / ((n : ℝ) + 1)) ∧
        ∀ S : Finset N, S.Nonempty → v S - 1 / ((n : ℝ) + 1) < ∑ i ∈ S, x i :=
    fun n => approx_core_of_isBalanced hv_bal (by positivity)
  choose x hx_univ hx_S using h_seq
  let L : N → ℝ := fun i => v {i} - 1
  let U : N → ℝ := fun i => (v Finset.univ + 1) - ∑ j ∈ Finset.univ.erase i, (v {j} - 1)
  let box : Set (N → ℝ) := Set.pi Set.univ fun i => Set.Icc (L i) (U i)
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi fun i => isCompact_Icc
  have hx_in_box : ∀ n : ℕ, x n ∈ box := by
    intro n i _
    have h_eps_le : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h_lo : L i ≤ x n i := by
      have h_single := hx_S n {i} (Finset.singleton_nonempty i)
      simp only [Finset.sum_singleton] at h_single
      linarith
    have h_hi : x n i ≤ U i := by
      have h_sum_lt : ∑ j : N, x n j < v Finset.univ + 1 := (hx_univ n).trans_le (by linarith)
      have h_other : ∑ j ∈ Finset.univ.erase i, (v {j} - 1) ≤
          ∑ j ∈ Finset.univ.erase i, x n j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h_single := hx_S n {j} (Finset.singleton_nonempty j)
        simp only [Finset.sum_singleton] at h_single
        linarith
      have h_split := Finset.add_sum_erase Finset.univ (fun j => x n j) (Finset.mem_univ i)
      rw [← h_split] at h_sum_lt
      linarith
    exact ⟨h_lo, h_hi⟩
  obtain ⟨x₀, _, φ, hφ_mono, hx₀_lim⟩ := hbox_compact.tendsto_subseq hx_in_box
  refine ⟨x₀, ?_, ?_⟩
  · have h_sum_lim : Tendsto (fun k => ∑ i : N, x (φ k) i) atTop (𝓝 (∑ i : N, x₀ i)) :=
      ((by fun_prop : Continuous fun v : N → ℝ => ∑ i : N, v i).tendsto x₀).comp hx₀_lim
    have h_rhs_lim : Tendsto (fun k : ℕ => v Finset.univ + 1 / ((φ k : ℝ) + 1)) atTop
        (𝓝 (v Finset.univ)) := by
      have h_inv : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      simpa using tendsto_const_nhds.add h_inv
    have h_le : ∑ i : N, x₀ i ≤ v Finset.univ :=
      le_of_tendsto_of_tendsto h_sum_lim h_rhs_lim (Eventually.of_forall fun k => (hx_univ (φ k)).le)
    have h_ge : v Finset.univ ≤ ∑ i : N, x₀ i := by
      have h_sum_lim' : Tendsto (fun k => ∑ i ∈ (Finset.univ : Finset N), x (φ k) i) atTop
          (𝓝 (∑ i ∈ (Finset.univ : Finset N), x₀ i)) := h_sum_lim
      have h_lhs_lim : Tendsto (fun k : ℕ => v Finset.univ - 1 / ((φ k : ℝ) + 1)) atTop
          (𝓝 (v Finset.univ)) := by
        have h_inv : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.sub h_inv
      exact le_of_tendsto_of_tendsto h_lhs_lim h_sum_lim'
        (Eventually.of_forall fun k => (hx_S (φ k) Finset.univ Finset.univ_nonempty).le)
    exact le_antisymm h_le h_ge
  · intro S
    by_cases hS : S.Nonempty
    · have h_sum_lim : Tendsto (fun k => ∑ i ∈ S, x (φ k) i) atTop (𝓝 (∑ i ∈ S, x₀ i)) :=
        ((by fun_prop : Continuous fun v : N → ℝ => ∑ i ∈ S, v i).tendsto x₀).comp hx₀_lim
      have h_lhs_lim : Tendsto (fun k : ℕ => v S - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (v S)) := by
        have h_inv : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.sub h_inv
      exact le_of_tendsto_of_tendsto h_lhs_lim h_sum_lim
        (Eventually.of_forall fun k => (hx_S (φ k) S hS).le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, hv₀]
      simp

end BondarevaShapley
