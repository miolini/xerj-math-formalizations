module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Fenchel–Moreau theorem

This file proves the Fenchel–Moreau theorem (`Q5443005` in the Xerj Math observatory / Mathlib
1000+ list) in an arbitrary real normed space `E`:

* `FenchelMoreau.fenchelConjugate`: the Fenchel conjugate
  `f* (y : StrongDual ℝ E) = ⨆ x : E, (y x : EReal) - f x`.
* `FenchelMoreau.fenchelBiconjugate`: the Fenchel biconjugate
  `f** (x : E) = ⨆ y : StrongDual ℝ E, (y x : EReal) - f* y`.
* `FenchelMoreau.fenchelBiconjugate_le`: `f** x ≤ f x` for every `f : E → EReal` and `x : E`.
* `FenchelMoreau.fenchel_moreau`: if `f : E → EReal` is proper (`∃ x, f x ≠ ⊤` and
  `∀ x, f x ≠ ⊥`), convex (its epigraph `{(x, t) : E × ℝ | f x ≤ t}` is `Convex ℝ`), and lower
  semicontinuous (`LowerSemicontinuous f`), then `∀ x : E, f** x = f x`.
-/

open Filter Topology

public section

namespace FenchelMoreau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Fenchel conjugate** (convex conjugate) of `f : E → EReal`, defined on the continuous dual
`StrongDual ℝ E` by `f* y = ⨆ x : E, (y x : EReal) - f x`. -/
noncomputable def fenchelConjugate (f : E → EReal) (y : StrongDual ℝ E) : EReal :=
  ⨆ x : E, (y x : EReal) - f x

/-- The **Fenchel biconjugate** of `f : E → EReal`, defined by
`f** x = ⨆ y : StrongDual ℝ E, (y x : EReal) - f* y`. -/
noncomputable def fenchelBiconjugate (f : E → EReal) (x : E) : EReal :=
  ⨆ y : StrongDual ℝ E, (y x : EReal) - fenchelConjugate f y

/-- The Fenchel biconjugate is always bounded above by `f`: `f** x ≤ f x`. -/
theorem fenchelBiconjugate_le (f : E → EReal) (x : E) :
    fenchelBiconjugate f x ≤ f x := by
  refine iSup_le fun y => ?_
  have hle : (y x : EReal) - f x ≤ fenchelConjugate f y :=
    le_iSup (fun z => (y z : EReal) - f z) x
  induction hfx : f x using EReal.rec with
  | bot =>
    rw [hfx] at hle
    have htop : fenchelConjugate f y = ⊤ := top_unique (by simpa using hle)
    rw [htop]
    simp
  | top => exact le_top
  | coe r =>
    rw [hfx] at hle
    induction hfy : fenchelConjugate f y using EReal.rec with
    | bot =>
      rw [hfy, ← EReal.coe_sub] at hle
      exact (not_le_of_gt (EReal.bot_lt_coe _) hle).elim
    | top => simp
    | coe s =>
      rw [hfy, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

end FenchelMoreau

end

namespace FenchelMoreau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma isClosed_epigraph_of_lowerSemicontinuous {f : E → EReal}
    (hlsc : LowerSemicontinuous f) :
    IsClosed {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  rw [← isOpen_compl_iff]
  rw [Metric.isOpen_iff]
  rintro ⟨x₀, t₀⟩ hp₀
  have hlt : (t₀ : EReal) < f x₀ := lt_of_not_ge hp₀
  have hex_s : ∃ s : ℝ, t₀ < s ∧ (s : EReal) < f x₀ := by
    induction hfx : f x₀ using EReal.rec with
    | bot =>
      rw [hfx] at hlt
      exact (not_lt_of_ge bot_le hlt).elim
    | top => exact ⟨t₀ + 1, lt_add_one t₀, EReal.coe_lt_top _⟩
    | coe r =>
      rw [hfx, EReal.coe_lt_coe_iff] at hlt
      exact ⟨(t₀ + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨s, hts, hs_lt⟩ := hex_s
  have hnhds : ∀ᶠ x in 𝓝 x₀, (s : EReal) < f x := hlsc x₀ (s : EReal) hs_lt
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  let ε := min ε₁ (s - t₀)
  have hε : 0 < ε := lt_min hε₁ (sub_pos.mpr hts)
  refine ⟨ε, hε, fun ⟨x, t⟩ hxt => ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hxt
  have hx : (s : EReal) < f x := hball (lt_of_lt_of_le hxt.1 (min_le_left _ _))
  have ht : t < s := by
    have h1 : |t - t₀| < s - t₀ := by
      simpa [Real.dist_eq] using lt_of_lt_of_le hxt.2 (min_le_right _ _)
    linarith [(abs_lt.mp h1).2]
  show ¬ (f x ≤ (t : EReal))
  exact not_le_of_gt (lt_trans (EReal.coe_lt_coe_iff.mpr ht) hx)

private lemma le_fenchelBiconjugate_of_affine_minorant {f : E → EReal}
    {y : StrongDual ℝ E} {c : ℝ}
    (hmin : ∀ x : E, ((y x - c : ℝ) : EReal) ≤ f x) (x₀ : E) :
    ((y x₀ - c : ℝ) : EReal) ≤ fenchelBiconjugate f x₀ := by
  have hconj : fenchelConjugate f y ≤ (c : EReal) := by
    refine iSup_le fun x => ?_
    have hx := hmin x
    induction hfx : f x using EReal.rec with
    | bot =>
      rw [hfx] at hx
      exact (not_le_of_gt (EReal.bot_lt_coe _) hx).elim
    | top => simp
    | coe r =>
      rw [hfx, EReal.coe_le_coe_iff] at hx
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have hsub : ((y x₀ - c : ℝ) : EReal) ≤ (y x₀ : EReal) - fenchelConjugate f y := by
    induction hfy : fenchelConjugate f y using EReal.rec with
    | bot => simp
    | top =>
      rw [hfy] at hconj
      exact (not_le_of_gt (EReal.coe_lt_top c) hconj).elim
    | coe s =>
      rw [hfy, EReal.coe_le_coe_iff] at hconj
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  exact le_trans hsub (le_iSup (fun z => (z x₀ : EReal) - fenchelConjugate f z) y)

private lemma exists_affine_minorant_of_epi_sep {f : E → EReal}
    (hprop_top : ∃ x, f x ≠ ⊤)
    (hprop_bot : ∀ x, f x ≠ ⊥)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hclosed : IsClosed {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    {x₀ : E} {t₀ : ℝ} (ht₀ : (t₀ : EReal) < f x₀) :
    ∃ (y : StrongDual ℝ E) (c : ℝ),
      (∀ x : E, ((y x - c : ℝ) : EReal) ≤ f x) ∧ t₀ ≤ y x₀ - c := by
  let epi : Set (E × ℝ) := {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}
  obtain ⟨x₁, hx₁_top⟩ := hprop_top
  have hx₁_bot : f x₁ ≠ ⊥ := hprop_bot x₁
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, f x₁ = (r₁ : EReal) := by
    induction h : f x₁ using EReal.rec with
    | bot => exact (hx₁_bot h).elim
    | top => exact (hx₁_top h).elim
    | coe r => exact ⟨r, rfl⟩
  -- Helper: separating a point `(x, t) ∉ epi` produces `(ψ, α, u)` with `α ≤ 0`
  have hsep : ∀ (x : E) (t : ℝ), (t : EReal) < f x →
      ∃ (ψ : StrongDual ℝ E) (α u : ℝ),
        α ≤ 0 ∧ (∀ p ∈ epi, ψ p.1 + α * p.2 < u) ∧ u < ψ x + α * t := by
    intro x t hxt
    have hnotmem : (x, t) ∉ epi := not_le_of_gt hxt
    obtain ⟨φ, u, hφ_epi, hφ_pt⟩ := geometric_hahn_banach_closed_point hconv hclosed hnotmem
    let ψ : StrongDual ℝ E := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
    let α : ℝ := φ (0, 1)
    have hφ_eq : ∀ p : E × ℝ, φ p = ψ p.1 + α * p.2 := by
      rintro ⟨a, b⟩
      have hdecomp : (a, b) = (a, (0 : ℝ)) + b • ((0 : E), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, smul_eq_mul, mul_comm]
      rfl
    have hα_le : α ≤ 0 := by
      by_contra hα_pos
      push Not at hα_pos
      let t_big : ℝ := max r₁ ((u - ψ x₁) / α + 1)
      have hmem : (x₁, t_big) ∈ epi := by
        show f x₁ ≤ (t_big : EReal)
        rw [hr₁, EReal.coe_le_coe_iff]
        exact le_max_left _ _
      have hlt_u : ψ x₁ + α * t_big < u := by
        simpa [hφ_eq] using hφ_epi (x₁, t_big) hmem
      have ht_ge : (u - ψ x₁) / α + 1 ≤ t_big := le_max_right _ _
      have hmul : u - ψ x₁ + α ≤ α * t_big := by
        have h1 := mul_le_mul_of_nonneg_left ht_ge (le_of_lt hα_pos)
        rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hα_pos), mul_one] at h1
        exact h1
      linarith
    refine ⟨ψ, α, u, hα_le, fun p hp => ?_, ?_⟩
    · simpa [hφ_eq] using hφ_epi p hp
    · simpa [hφ_eq] using hφ_pt
  -- Helper: from `α < 0`, divide by `-α` to get a continuous affine minorant
  have hfrom_neg : ∀ (ψ : StrongDual ℝ E) (α u : ℝ), α < 0 →
      (∀ p ∈ epi, ψ p.1 + α * p.2 < u) →
      ∃ (y : StrongDual ℝ E) (c : ℝ),
        (∀ x : E, ((y x - c : ℝ) : EReal) ≤ f x) ∧
        (∀ (x : E) (t : ℝ), u < ψ x + α * t → t ≤ y x - c) := by
    intro ψ α u hα_neg hψ_epi
    have hneg_pos : 0 < -α := neg_pos.mpr hα_neg
    let y : StrongDual ℝ E := (-α)⁻¹ • ψ
    let c : ℝ := (-α)⁻¹ * u
    refine ⟨y, c, fun x => ?_, fun x t hpt => ?_⟩
    · induction hfx : f x using EReal.rec with
      | bot => exact (hprop_bot x hfx).elim
      | top => exact le_top
      | coe r =>
        have hmem : (x, r) ∈ epi := by show f x ≤ (r : EReal); rw [hfx]
        have hlt : ψ x + α * r < u := hψ_epi (x, r) hmem
        rw [EReal.coe_le_coe_iff]
        have h1 : ψ x - u < (-α) * r := by linarith
        have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hneg_pos)
        rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hneg_pos), one_mul] at h2
        change (-α)⁻¹ * ψ x - (-α)⁻¹ * u ≤ r
        linarith
    · have h1 : (-α) * t < ψ x - u := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hneg_pos)
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hneg_pos), one_mul] at h2
      change t ≤ (-α)⁻¹ * ψ x - (-α)⁻¹ * u
      linarith
  obtain ⟨ψ, α, u, hα_le, hψ_epi, hψ_pt⟩ := hsep x₀ t₀ ht₀
  rcases lt_or_eq_of_le hα_le with hα_neg | rfl
  · obtain ⟨y, c, hmin, hpt⟩ := hfrom_neg ψ α u hα_neg hψ_epi
    exact ⟨y, c, hmin, hpt x₀ t₀ hψ_pt⟩
  · -- Vertical hyperplane (`α = 0`): get one affine minorant at `(x₁, r₁ - 1)` and tilt by `k • ψ`
    have hr1_lt : ((r₁ - 1 : ℝ) : EReal) < f x₁ := by
      rw [hr₁, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨ψ₁, α₁, u₁, hα1_le, hψ1_epi, hψ1_pt⟩ := hsep x₁ (r₁ - 1) hr1_lt
    have hα1_neg : α₁ < 0 := by
      refine lt_of_le_of_ne hα1_le fun h0 => ?_
      have hmem : (x₁, r₁) ∈ epi := by show f x₁ ≤ (r₁ : EReal); rw [hr₁]
      have h1 := hψ1_epi (x₁, r₁) hmem
      rw [h0, zero_mul, add_zero] at h1 hψ1_pt
      linarith
    obtain ⟨y₁, c₁, hmin₁, _⟩ := hfrom_neg ψ₁ α₁ u₁ hα1_neg hψ1_epi
    simp only [zero_mul, add_zero] at hψ_epi hψ_pt
    have hδ_pos : 0 < ψ x₀ - u := sub_pos.mpr hψ_pt
    let k : ℝ := max 0 ((t₀ - (y₁ x₀ - c₁)) / (ψ x₀ - u))
    have hk_nonneg : 0 ≤ k := le_max_left _ _
    let y : StrongDual ℝ E := y₁ + k • ψ
    let c : ℝ := c₁ + k * u
    refine ⟨y, c, fun x => ?_, ?_⟩
    · induction hfx : f x using EReal.rec with
      | bot => exact (hprop_bot x hfx).elim
      | top => exact le_top
      | coe r =>
        have hmem : (x, r) ∈ epi := by show f x ≤ (r : EReal); rw [hfx]
        have hψx : ψ x < u := hψ_epi (x, r) hmem
        have hy1x : y₁ x - c₁ ≤ r := by
          have h1 := hmin₁ x
          rwa [hfx, EReal.coe_le_coe_iff] at h1
        rw [EReal.coe_le_coe_iff]
        have hmul : k * (ψ x - u) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hk_nonneg (le_of_lt (sub_neg.mpr hψx))
        change (y₁ x + k * ψ x) - (c₁ + k * u) ≤ r
        linarith
    · have hk_ge : (t₀ - (y₁ x₀ - c₁)) / (ψ x₀ - u) ≤ k := le_max_right _ _
      have hmul : t₀ - (y₁ x₀ - c₁) ≤ k * (ψ x₀ - u) := by
        have h1 := mul_le_mul_of_nonneg_right hk_ge (le_of_lt hδ_pos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hδ_pos)] at h1
      change t₀ ≤ (y₁ x₀ + k * ψ x₀) - (c₁ + k * u)
      linarith

end FenchelMoreau

public section

namespace FenchelMoreau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Fenchel–Moreau theorem**: if `f : E → EReal` is proper (`∃ x, f x ≠ ⊤` and `∀ x, f x ≠ ⊥`),
convex (its epigraph `{(x, t) : E × ℝ | f x ≤ t}` is `Convex ℝ`), and lower semicontinuous
(`LowerSemicontinuous f`), then its Fenchel biconjugate equals `f`: `∀ x : E, f** x = f x`. -/
theorem fenchel_moreau {f : E → EReal}
    (hprop_top : ∃ x, f x ≠ ⊤)
    (hprop_bot : ∀ x, f x ≠ ⊥)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) :
    ∀ x : E, fenchelBiconjugate f x = f x := by
  have hclosed : IsClosed {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    isClosed_epigraph_of_lowerSemicontinuous hlsc
  intro x₀
  refine le_antisymm (fenchelBiconjugate_le f x₀) ?_
  have hbelow : ∀ t₀ : ℝ, (t₀ : EReal) < f x₀ → (t₀ : EReal) ≤ fenchelBiconjugate f x₀ := by
    intro t₀ ht₀
    obtain ⟨y, c, hmin, ht_le⟩ :=
      exists_affine_minorant_of_epi_sep hprop_top hprop_bot hconv hclosed ht₀
    exact le_trans (EReal.coe_le_coe_iff.mpr ht_le)
      (le_fenchelBiconjugate_of_affine_minorant hmin x₀)
  induction hfx : f x₀ using EReal.rec with
  | bot => exact bot_le
  | top =>
    induction hbi : fenchelBiconjugate f x₀ using EReal.rec with
    | bot =>
      have h0 := hbelow 0 (by rw [hfx]; exact EReal.coe_lt_top 0)
      rw [hbi] at h0
      exact (not_le_of_gt (EReal.bot_lt_coe 0) h0).elim
    | top => exact le_rfl
    | coe s =>
      have h1 := hbelow (s + 1) (by rw [hfx]; exact EReal.coe_lt_top _)
      rw [hbi, EReal.coe_le_coe_iff] at h1
      linarith
  | coe r =>
    induction hbi : fenchelBiconjugate f x₀ using EReal.rec with
    | bot =>
      have h0 := hbelow (r - 1) (by rw [hfx, EReal.coe_lt_coe_iff]; linarith)
      rw [hbi] at h0
      exact (not_le_of_gt (EReal.bot_lt_coe _) h0).elim
    | top => exact le_top
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      push Not at hlt
      have hmid := hbelow ((s + r) / 2) (by rw [hfx, EReal.coe_lt_coe_iff]; linarith)
      rw [hbi, EReal.coe_le_coe_iff] at hmid
      linarith

end FenchelMoreau

end
