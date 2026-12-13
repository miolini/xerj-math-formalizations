module

public import Mathlib

/-!
# The Banach-Stone Theorem

This file formalizes the real **Banach-Stone theorem**: for compact Hausdorff spaces `X` and `Y`,
every surjective linear isometry `T : C(X, ℝ) ≃ₗᵢ[ℝ] C(Y, ℝ)` is a weighted composition operator
`(T f) y = σ y * f (φ y)` for a unique homeomorphism `φ : Y ≃ₜ X` and continuous sign function
`σ : Y → ℝ` with `|σ y| = 1`. In particular, `C(X, ℝ) ≃ₗᵢ[ℝ] C(Y, ℝ)` implies `X ≃ₜ Y`.

## Main results

- `BanachStone.banach_stone`: Representation of any `T : C(X, ℝ) ≃ₗᵢ[ℝ] C(Y, ℝ)` as
  `T f y = σ y * f (φ y)` with `φ : Y ≃ₜ X`, `Continuous σ`, and `∀ y, |σ y| = 1`.
- `BanachStone.banach_stone_unique`: Uniqueness of `φ` and `σ`.
- `BanachStone.banach_stone_homeomorph`: Existence of a homeomorphism `X ≃ₜ Y`.
-/

@[expose] public section

namespace BanachStone

private lemma continuousMap_one_norm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] : ‖(1 : C(X, ℝ))‖ = 1 := by
  have h_le : ‖(1 : C(X, ℝ))‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    simp
  have h_ge : 1 ≤ ‖(1 : C(X, ℝ))‖ := by
    obtain ⟨x⟩ := ‹Nonempty X›
    simp
  exact le_antisymm h_le h_ge

private lemma continuousMap_exists_norm_eq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (f : C(X, ℝ)) : ∃ x : X, ‖f x‖ = ‖f‖ := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    f.continuous.norm.continuousOn
  refine ⟨x, le_antisymm (ContinuousMap.norm_coe_le_norm f x) ?_⟩
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro x'
  exact hx (Set.mem_univ x')

private lemma continuousMap_separates_points {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {x₁ x₂ : X} (h : ∀ f : C(X, ℝ), f x₁ = f x₂) : x₁ = x₂ := by
  by_contra hne
  obtain ⟨f, h1, h2, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton : IsClosed {x₁}) (isClosed_singleton : IsClosed {x₂})
    (Set.disjoint_singleton.mpr hne)
  have hfx := h f
  have hf1 : f x₁ = 0 := h1 (Set.mem_singleton x₁)
  have hf2 : f x₂ = 1 := h2 (Set.mem_singleton x₂)
  linarith

private lemma continuous_of_comp_continuousMap {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace Y] (φ : Y → X)
    (hφ : ∀ f : C(X, ℝ), Continuous (f ∘ φ)) : Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_nhds]
  intro U hU hyU
  obtain ⟨f, hf1, hf2, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton : IsClosed {φ y}) hU.isClosed_compl
    (Set.disjoint_singleton_left.mpr (fun h => h hyU))
  have h_open : IsOpen ((f ∘ φ) ⁻¹' Set.Iio 1) := isOpen_Iio.preimage (hφ f)
  have hy_mem : y ∈ (f ∘ φ) ⁻¹' Set.Iio 1 := by
    simp [hf1 (Set.mem_singleton (φ y))]
  refine Filter.mem_of_superset (h_open.mem_nhds hy_mem) fun y' hy' => ?_
  by_contra hy'U
  have h1 : f (φ y') = 1 := hf2 hy'U
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Iio, h1] at hy'
  exact lt_irrefl (1 : ℝ) hy'

private lemma exists_vanishing_point {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (T : C(X, ℝ) ≃ₗᵢ[ℝ] C(Y, ℝ)) (y : Y) :
    ∃ x : X, ∀ f : C(X, ℝ), f x = 0 → T f y = 0 := by
  let P : Set C(Y, ℝ) := {g | ‖g‖ ≤ 1 ∧ g y = 1}
  let A : P → Set X := fun g => {x : X | |T.symm g.1 x| = 1}
  have hA_nonempty : ∀ g : P, (A g).Nonempty := by
    intro g
    have hg_norm : ‖g.1‖ = 1 := by
      refine le_antisymm g.2.1 ?_
      simpa [g.2.2] using ContinuousMap.norm_coe_le_norm g.1 y
    obtain ⟨x, hx⟩ := continuousMap_exists_norm_eq (T.symm g.1)
    refine ⟨x, ?_⟩
    simpa [A, Real.norm_eq_abs, T.symm.norm_map, hg_norm] using hx
  have hA_closed : ∀ g : P, IsClosed (A g) := fun g =>
    isClosed_singleton.preimage (T.symm g.1).continuous.abs
  have hA_compact : ∀ g : P, IsCompact (A g) := fun g => (hA_closed g).isCompact
  have hA_directed : Directed (· ⊇ ·) A := by
    intro g₁ g₂
    let g₀ : C(Y, ℝ) := ((1 / 2 : ℝ) • g₁.1) + ((1 / 2 : ℝ) • g₂.1)
    have hg₀_mem : g₀ ∈ P := by
      refine ⟨?_, ?_⟩
      · rw [ContinuousMap.norm_le _ zero_le_one]
        intro y'
        have h1 : |g₁.1 y'| ≤ 1 := by
          simpa [Real.norm_eq_abs] using (ContinuousMap.norm_coe_le_norm g₁.1 y').trans g₁.2.1
        have h2 : |g₂.1 y'| ≤ 1 := by
          simpa [Real.norm_eq_abs] using (ContinuousMap.norm_coe_le_norm g₂.1 y').trans g₂.2.1
        simp only [g₀, add_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs]
        calc
          |1 / 2 * g₁.1 y' + 1 / 2 * g₂.1 y'|
              ≤ |1 / 2 * g₁.1 y'| + |1 / 2 * g₂.1 y'| := abs_add_le _ _
          _ = 1 / 2 * |g₁.1 y'| + 1 / 2 * |g₂.1 y'| := by simp [abs_mul]
          _ ≤ 1 / 2 * 1 + 1 / 2 * 1 := by linarith
          _ = 1 := by ring
      · simp [g₀, g₁.2.2, g₂.2.2]; ring
    refine ⟨⟨g₀, hg₀_mem⟩, ?_, ?_⟩
    · intro x hx
      have h_eq : T.symm g₀ x = 1 / 2 * T.symm g₁.1 x + 1 / 2 * T.symm g₂.1 x := by
        simp [g₀, map_add, map_smul]
      have h1 : |T.symm g₁.1 x| ≤ 1 := by
        simpa [Real.norm_eq_abs, T.symm.norm_map] using
          (ContinuousMap.norm_coe_le_norm (T.symm g₁.1) x).trans (by simpa [T.symm.norm_map] using g₁.2.1)
      have h2 : |T.symm g₂.1 x| ≤ 1 := by
        simpa [Real.norm_eq_abs, T.symm.norm_map] using
          (ContinuousMap.norm_coe_le_norm (T.symm g₂.1) x).trans (by simpa [T.symm.norm_map] using g₂.2.1)
      have hx' : |1 / 2 * T.symm g₁.1 x + 1 / 2 * T.symm g₂.1 x| = 1 := by
        simpa [A, h_eq] using hx
      have h_abs1 : |T.symm g₁.1 x| ≥ 1 := by
        rcases abs_cases (1 / 2 * T.symm g₁.1 x + 1 / 2 * T.symm g₂.1 x) with ⟨hpos, _⟩ | ⟨hneg, _⟩
        · have : 1 / 2 * T.symm g₁.1 x + 1 / 2 * T.symm g₂.1 x = 1 := by linarith
          have h_le2 : T.symm g₂.1 x ≤ 1 := (le_abs_self _).trans h2
          have h_ge1 : 1 ≤ T.symm g₁.1 x := by linarith
          exact h_ge1.trans (le_abs_self _)
        · have : 1 / 2 * T.symm g₁.1 x + 1 / 2 * T.symm g₂.1 x = -1 := by linarith
          have h_ge2 : -1 ≤ T.symm g₂.1 x := neg_le_of_abs_le h2
          have h_le1 : T.symm g₁.1 x ≤ -1 := by linarith
          exact (by linarith : 1 ≤ -T.symm g₁.1 x).trans (neg_le_abs _)
      exact le_antisymm h1 h_abs1
    · intro x hx
      have h_eq : T.symm g₀ x = 1 / 2 * T.symm g₁.1 x + 1 / 2 * T.symm g₂.1 x := by
        simp [g₀, map_add, map_smul]
      have h1 : |T.symm g₁.1 x| ≤ 1 := by
        simpa [Real.norm_eq_abs, T.symm.norm_map] using
          (ContinuousMap.norm_coe_le_norm (T.symm g₁.1) x).trans (by simpa [T.symm.norm_map] using g₁.2.1)
      have h2 : |T.symm g₂.1 x| ≤ 1 := by
        simpa [Real.norm_eq_abs, T.symm.norm_map] using
          (ContinuousMap.norm_coe_le_norm (T.symm g₂.1) x).trans (by simpa [T.symm.norm_map] using g₂.2.1)
      have hx' : |1 / 2 * T.symm g₁.1 x + 1 / 2 * T.symm g₂.1 x| = 1 := by
        simpa [A, h_eq] using hx
      have h_abs2 : |T.symm g₂.1 x| ≥ 1 := by
        rcases abs_cases (1 / 2 * T.symm g₁.1 x + 1 / 2 * T.symm g₂.1 x) with ⟨hpos, _⟩ | ⟨hneg, _⟩
        · have : 1 / 2 * T.symm g₁.1 x + 1 / 2 * T.symm g₂.1 x = 1 := by linarith
          have h_le1 : T.symm g₁.1 x ≤ 1 := (le_abs_self _).trans h1
          have h_ge2 : 1 ≤ T.symm g₂.1 x := by linarith
          exact h_ge2.trans (le_abs_self _)
        · have : 1 / 2 * T.symm g₁.1 x + 1 / 2 * T.symm g₂.1 x = -1 := by linarith
          have h_ge1 : -1 ≤ T.symm g₁.1 x := neg_le_of_abs_le h1
          have h_le2 : T.symm g₂.1 x ≤ -1 := by linarith
          exact (by linarith : 1 ≤ -T.symm g₂.1 x).trans (neg_le_abs _)
      exact le_antisymm h2 h_abs2
  have hP_nonempty : Nonempty P := ⟨⟨1, by
    refine ⟨?_, by simp⟩
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro y'
    simp⟩⟩
  obtain ⟨x₀, hx₀⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    A hA_directed hA_nonempty hA_compact hA_closed
  refine ⟨x₀, fun f hfx₀ => ?_⟩
  by_contra h_ne
  wlog h_pos : 0 < T f y generalizing f with H
  · have h_neg : 0 < T (-f) y := by
      simp only [map_neg, neg_apply, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp h_pos) h_ne
    exact H (-f) (by simp [hfx₀]) (by simp [h_ne]) h_neg
  let h : C(Y, ℝ) := T f
  let δ : ℝ := h y
  have hδ : 0 < δ := h_pos
  let V : Set Y := {y' | δ / 2 < h y' ∧ h y' < 2 * δ}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const h.continuous).inter (isOpen_lt h.continuous continuous_const)
  have hyV : y ∈ V := ⟨by linarith, by linarith⟩
  obtain ⟨g, hg2, hg1, hg_range⟩ := exists_continuous_zero_one_of_isClosed
    hV_open.isClosed_compl (isClosed_singleton : IsClosed {y})
    (Set.disjoint_singleton_right.mpr (fun hmem => hmem hyV))
  have hg_mem : g ∈ P := by
    refine ⟨?_, hg1 (Set.mem_singleton y)⟩
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro y'
    have hr := hg_range y'
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hr.1, hr.2]
  have hx₀_g : |T.symm g x₀| = 1 := by
    have := Set.mem_iInter.mp hx₀ ⟨g, hg_mem⟩
    simpa [A] using this
  let c : ℝ := 1 / (4 * δ + 2 * ‖h‖ + 2)
  have hc_pos : 0 < c := by positivity
  have hc_delta : c * (2 * δ) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg h]
  have hc_norm : c * ‖h‖ ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg h, hδ]
  let r : ℝ := max (1 / 2) (1 - c * (δ / 2))
  have hr_lt : r < 1 := by
    rw [max_lt_iff]
    refine ⟨by norm_num, ?_⟩
    have : 0 < c * (δ / 2) := by positivity
    linarith
  have hr_nonneg : 0 ≤ r := le_trans (by norm_num) (le_max_left _ _)
  have h_diff_norm : ‖g - c • h‖ ≤ r := by
    rw [ContinuousMap.norm_le _ hr_nonneg]
    intro y'
    simp only [sub_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs]
    by_cases hy' : y' ∈ V
    · have hg_bd := hg_range y'
      have hh_lo : δ / 2 < h y' := hy'.1
      have hh_hi : h y' < 2 * δ := hy'.2
      have h_lo : -r ≤ g y' - c * h y' := by
        have : c * h y' ≤ c * (2 * δ) := mul_le_mul_of_nonneg_left hh_hi.le hc_pos.le
        linarith [hg_bd.1, le_max_left (1 / 2) (1 - c * (δ / 2))]
      have h_hi : g y' - c * h y' ≤ r := by
        have : c * (δ / 2) ≤ c * h y' := mul_le_mul_of_nonneg_left hh_lo.le hc_pos.le
        linarith [hg_bd.2, le_max_right (1 / 2) (1 - c * (δ / 2))]
      exact abs_le.mpr ⟨h_lo, h_hi⟩
    · have hg0 : g y' = 0 := hg2 hy'
      rw [hg0, zero_sub, abs_neg, abs_mul, abs_of_pos hc_pos]
      have hh_le : |h y'| ≤ ‖h‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h y'
      exact (mul_le_mul_of_nonneg_left hh_le hc_pos.le).trans
        (hc_norm.trans (le_max_left _ _))
  have h_one : (1 : ℝ) ≤ ‖T.symm (g - c • h)‖ := by
    have h_val : T.symm (g - c • h) x₀ = T.symm g x₀ := by
      simp [h, map_sub, map_smul, hfx₀]
    calc
      (1 : ℝ) = |T.symm g x₀| := hx₀_g.symm
      _ = |T.symm (g - c • h) x₀| := by rw [h_val]
      _ ≤ ‖T.symm (g - c • h)‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (T.symm (g - c • h)) x₀
  rw [T.symm.norm_map] at h_one
  linarith

/-- **Banach-Stone theorem**: Every surjective linear isometry `T : C(X, ℝ) ≃ₗᵢ[ℝ] C(Y, ℝ)`
between spaces of continuous real-valued functions on compact Hausdorff spaces `X` and `Y`
is a weighted composition operator `T f y = σ y * f (φ y)` for a homeomorphism `φ : Y ≃ₜ X`
and a continuous function `σ : Y → ℝ` satisfying `|σ y| = 1` for all `y`. -/
theorem banach_stone {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (T : C(X, ℝ) ≃ₗᵢ[ℝ] C(Y, ℝ)) :
    ∃ (φ : Y ≃ₜ X) (σ : Y → ℝ),
      Continuous σ ∧ (∀ y, |σ y| = 1) ∧ ∀ f y, T f y = σ y * f (φ y) := by
  by_cases hX : IsEmpty X
  · have hY : IsEmpty Y := by
      by_contra hYn
      rw [not_isEmpty_iff] at hYn
      have h_one : ‖(1 : C(Y, ℝ))‖ = 1 := continuousMap_one_norm (X := Y)
      have h_zero : T.symm (1 : C(Y, ℝ)) = 0 := by
        ext x
        exact hX.elim x
      have h_norm0 : ‖T.symm (1 : C(Y, ℝ))‖ = 0 := by simp [h_zero]
      rw [T.symm.norm_map, h_one] at h_norm0
      exact one_ne_zero h_norm0
    refine ⟨⟨Equiv.equivOfIsEmpty Y X, continuous_of_discreteTopology,
      continuous_of_discreteTopology⟩, fun _ => 1, continuous_const, fun y => hY.elim y,
      fun _ y => hY.elim y⟩
  have : Nonempty X := not_isEmpty_iff.mp hX
  have : Nonempty Y := by
    by_contra hY
    rw [not_nonempty_iff] at hY
    have h_one : ‖(1 : C(X, ℝ))‖ = 1 := continuousMap_one_norm (X := X)
    have h_zero : T (1 : C(X, ℝ)) = 0 := by
      ext y
      exact hY.elim y
    have h_norm0 : ‖T (1 : C(X, ℝ))‖ = 0 := by simp [h_zero]
    rw [T.norm_map, h_one] at h_norm0
    exact one_ne_zero h_norm0
  choose φ hφ_vanish using fun y : Y => exists_vanishing_point T y
  choose ψ hψ_vanish using fun x : X => exists_vanishing_point T.symm x
  let σ : Y → ℝ := fun y => T 1 y
  let τ : X → ℝ := fun x => T.symm 1 x
  have hT_eq : ∀ f : C(X, ℝ), ∀ y : Y, T f y = σ y * f (φ y) := by
    intro f y
    have h_van : f (φ y) = 0 → T f y = 0 := hφ_vanish y f
    have h_sub : (f - f (φ y) • (1 : C(X, ℝ))) (φ y) = 0 := by simp
    have hT_sub := hφ_vanish y (f - f (φ y) • (1 : C(X, ℝ))) h_sub
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, sub_eq_zero] at hT_sub
    rw [hT_sub, mul_comm]
  have hTinv_eq : ∀ g : C(Y, ℝ), ∀ x : X, T.symm g x = τ x * g (ψ x) := by
    intro g x
    have h_sub : (g - g (ψ x) • (1 : C(Y, ℝ))) (ψ x) = 0 := by simp
    have hT_sub := hψ_vanish x (g - g (ψ x) • (1 : C(Y, ℝ))) h_sub
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, sub_eq_zero] at hT_sub
    rw [hT_sub, mul_comm]
  have hσ_abs : ∀ y, |σ y| = 1 := by
    intro y
    have h1 : σ y * τ (φ y) = 1 := by
      have h_id : T (T.symm 1) y = (1 : C(Y, ℝ)) y := by simp
      rw [hT_eq (T.symm 1) y, hTinv_eq 1 (φ y)] at h_id
      simpa using h_id
    have hσ_le : |σ y| ≤ 1 := by
      simpa [σ, Real.norm_eq_abs, T.norm_map, continuousMap_one_norm] using
        ContinuousMap.norm_coe_le_norm (T 1) y
    have hτ_le : |τ (φ y)| ≤ 1 := by
      simpa [τ, Real.norm_eq_abs, T.symm.norm_map, continuousMap_one_norm] using
        ContinuousMap.norm_coe_le_norm (T.symm 1) (φ y)
    have h_mul_abs : |σ y| * |τ (φ y)| = 1 := by
      rw [← abs_mul, h1, abs_one]
    nlinarith [abs_nonneg (σ y), abs_nonneg (τ (φ y))]
  have hψφ : ∀ y, ψ (φ y) = y := by
    intro y
    apply continuousMap_separates_points
    intro g
    have h_id : T (T.symm g) y = g y := by simp
    rw [hT_eq (T.symm g) y, hTinv_eq g (φ y)] at h_id
    have h1 : σ y * τ (φ y) = 1 := by
      have h_id1 : T (T.symm 1) y = (1 : C(Y, ℝ)) y := by simp
      rw [hT_eq (T.symm 1) y, hTinv_eq 1 (φ y)] at h_id1
      simpa using h_id1
    calc
      g (ψ (φ y)) = (σ y * τ (φ y)) * g (ψ (φ y)) := by rw [h1, one_mul]
      _ = σ y * (τ (φ y) * g (ψ (φ y))) := by ring
      _ = g y := h_id
  have hφψ : ∀ x, φ (ψ x) = x := by
    intro x
    apply continuousMap_separates_points
    intro f
    have h_id : T.symm (T f) x = f x := by simp
    rw [hTinv_eq (T f) x, hT_eq f (ψ x)] at h_id
    have h1 : τ x * σ (ψ x) = 1 := by
      have h_id1 : T.symm (T 1) x = (1 : C(X, ℝ)) x := by simp
      rw [hTinv_eq (T 1) x, hT_eq 1 (ψ x)] at h_id1
      simpa using h_id1
    calc
      f (φ (ψ x)) = (τ x * σ (ψ x)) * f (φ (ψ x)) := by rw [h1, one_mul]
      _ = τ x * (σ (ψ x) * f (φ (ψ x))) := by ring
      _ = f x := h_id
  have hσ_cont : Continuous σ := (T 1).continuous
  have hφ_cont : Continuous φ := by
    refine continuous_of_comp_continuousMap φ fun f => ?_
    have h_eq : f ∘ φ = fun y => σ y * T f y := by
      ext y
      have hsq : σ y * σ y = 1 := by
        simpa [sq] using (sq_abs (σ y)).symm.trans (by rw [hσ_abs y]; norm_num)
      calc
        f (φ y) = (σ y * σ y) * f (φ y) := by rw [hsq, one_mul]
        _ = σ y * (σ y * f (φ y)) := by ring
        _ = σ y * T f y := by rw [hT_eq f y]
    rw [h_eq]
    exact hσ_cont.mul (T f).continuous
  have hψ_cont : Continuous ψ := by
    refine continuous_of_comp_continuousMap ψ fun g => ?_
    have h_eq : g ∘ ψ = fun x => τ x * T.symm g x := by
      ext x
      have hτ_abs : |τ x| = 1 := by
        have h1 : τ x * σ (ψ x) = 1 := by
          have h_id1 : T.symm (T 1) x = (1 : C(X, ℝ)) x := by simp
          rw [hTinv_eq (T 1) x, hT_eq 1 (ψ x)] at h_id1
          simpa using h_id1
        have hτ_le : |τ x| ≤ 1 := by
          simpa [τ, Real.norm_eq_abs, T.symm.norm_map, continuousMap_one_norm] using
            ContinuousMap.norm_coe_le_norm (T.symm 1) x
        have h_mul_abs : |τ x| * |σ (ψ x)| = 1 := by
          rw [← abs_mul, h1, abs_one]
        rw [hσ_abs (ψ x), mul_one] at h_mul_abs
        exact h_mul_abs
      have hsq : τ x * τ x = 1 := by
        simpa [sq] using (sq_abs (τ x)).symm.trans (by rw [hτ_abs]; norm_num)
      calc
        g (ψ x) = (τ x * τ x) * g (ψ x) := by rw [hsq, one_mul]
        _ = τ x * (τ x * g (ψ x)) := by ring
        _ = τ x * T.symm g x := by rw [hTinv_eq g x]
    rw [h_eq]
    exact (T.symm 1).continuous.mul (T.symm g).continuous
  let φ_homeo : Y ≃ₜ X :=
    { toFun := φ
      invFun := ψ
      left_inv := hψφ
      right_inv := hφψ
      continuous_toFun := hφ_cont
      continuous_invFun := hψ_cont }
  exact ⟨φ_homeo, σ, hσ_cont, hσ_abs, hT_eq⟩

/-- Uniqueness of the homeomorphism `φ` and sign function `σ` in the Banach-Stone theorem. -/
theorem banach_stone_unique {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (T : C(X, ℝ) ≃ₗᵢ[ℝ] C(Y, ℝ))
    {φ₁ φ₂ : Y ≃ₜ X} {σ₁ σ₂ : Y → ℝ}
    (hσ₁ : ∀ y, |σ₁ y| = 1)
    (h₁ : ∀ f y, T f y = σ₁ y * f (φ₁ y))
    (h₂ : ∀ f y, T f y = σ₂ y * f (φ₂ y)) :
    φ₁ = φ₂ ∧ σ₁ = σ₂ := by
  have hσ_eq : σ₁ = σ₂ := by
    ext y
    have h1 := h₁ 1 y
    have h2 := h₂ 1 y
    simp only [one_apply, mul_one] at h1 h2
    exact h1.symm.trans h2
  refine ⟨?_, hσ_eq⟩
  ext y
  apply continuousMap_separates_points
  intro f
  have h_eq : σ₁ y * f (φ₁ y) = σ₁ y * f (φ₂ y) := by
    rw [← h₁ f y, h₂ f y, hσ_eq]
  have hσ_ne : σ₁ y ≠ 0 := by
    intro h0
    have := hσ₁ y
    rw [h0, abs_zero] at this
    exact zero_ne_one this
  exact mul_left_cancel₀ hσ_ne h_eq

/-- Topological consequence of the **Banach-Stone theorem**: if `C(X, ℝ)` and `C(Y, ℝ)` are
linearly isometric for compact Hausdorff spaces `X` and `Y`, then `X` and `Y` are homeomorphic. -/
theorem banach_stone_homeomorph {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (T : C(X, ℝ) ≃ₗᵢ[ℝ] C(Y, ℝ)) :
    Nonempty (X ≃ₜ Y) := by
  obtain ⟨φ, _, _, _, _⟩ := banach_stone T
  exact ⟨φ.symm⟩

end BanachStone
