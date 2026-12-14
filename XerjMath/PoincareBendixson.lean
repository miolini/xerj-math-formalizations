module

public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Poincare-Bendixson Theorem (Omega-Limit Structure & Bendixson-Dulac Criterion)

This file formalizes two core pillars of planar dynamical systems and the Poincare-Bendixson theory:
1. **Topological & Dynamical Structure of Omega-Limit Sets** (`omegaLimit_structure`):
   For a continuous flow `Φ : Flow ℝ X` on a metric space `X`, if the forward orbit `{Φ t x | t ≥ 0}`
   is contained in a compact set `K`, then the omega-limit set `ω⁺ Φ {x}` is:
   - nonempty (`omegaLimit_nonempty`),
   - compact (`omegaLimit_isCompact`),
   - flow-invariant (`omegaLimit_isInvariant`),
   - connected (`omegaLimit_isConnected`).
2. **2D Bendixson-Dulac Criterion** (`bendixson_dulac`):
   Using the 2D divergence `div2D V = ∂V₁/∂x + ∂V₂/∂y` and Green's theorem, no `C¹` periodic
   orbit `γ` of `ẋ = f(x)` can enclose a region `D` of positive finite measure on which
   `div2D (g • f)` has strict constant sign (`> 0` or `< 0`).
   We also instantiate `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable` on
   2D rectangular boxes (`divergence_box_twoD`).
-/

public section

open scoped omegaLimit Topology
open Filter MeasureTheory Set

namespace PoincareBendixson

/-! ## Section 1: Structure of Omega-Limit Sets for Continuous Flows -/

section OmegaLimitStructure

variable {X : Type*} [MetricSpace X] (Φ : Flow ℝ X) (x : X)

/-- Under a precompact forward orbit `∀ t ≥ 0, Φ t x ∈ K`, `ω⁺ Φ {x}` is contained in `K`. -/
lemma omegaLimit_subset_of_forward_orbit {K : Set X} (hK : IsCompact K)
    (h_orb : ∀ t : ℝ, 0 ≤ t → Φ t x ∈ K) :
    ω⁺ Φ {x} ⊆ K := by
  refine (omegaLimit_subset_closure_image2 atTop (Φ.toFun) {x}
    (mem_atTop (0 : ℝ))).trans ?_
  refine closure_minimal ?_ hK.isClosed
  rintro y ⟨t, ht, z, hz, rfl⟩
  rw [mem_singleton_iff.mp hz]
  exact h_orb t ht

/-- Under a precompact forward orbit, `ω⁺ Φ {x}` is nonempty. -/
theorem omegaLimit_nonempty {K : Set X} (hK : IsCompact K)
    (h_orb : ∀ t : ℝ, 0 ≤ t → Φ t x ∈ K) :
    (ω⁺ Φ {x}).Nonempty := by
  refine nonempty_omegaLimit_of_isCompact_absorbing atTop (Φ.toFun) {x} hK ?_ (singleton_nonempty x)
  refine ⟨Ici (0 : ℝ), mem_atTop 0, closure_minimal ?_ hK.isClosed⟩
  rintro y ⟨t, ht, z, hz, rfl⟩
  rw [mem_singleton_iff.mp hz]
  exact h_orb t ht

/-- Under a precompact forward orbit, `ω⁺ Φ {x}` is compact. -/
theorem omegaLimit_isCompact {K : Set X} (hK : IsCompact K)
    (h_orb : ∀ t : ℝ, 0 ≤ t → Φ t x ∈ K) :
    IsCompact (ω⁺ Φ {x}) :=
  hK.of_isClosed_subset (isClosed_omegaLimit atTop (Φ.toFun) {x})
    (omegaLimit_subset_of_forward_orbit Φ x hK h_orb)

/-- `ω⁺ Φ {x}` is invariant under the flow `Φ`. -/
theorem omegaLimit_isInvariant :
    IsInvariant (Φ.toFun) (ω⁺ Φ {x}) :=
  Flow.isInvariant_omegaLimit atTop Φ {x} fun t =>
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b - t, fun a ha => by linarith⟩

/-- Under a precompact forward orbit, `ω⁺ Φ {x}` is connected. -/
theorem omegaLimit_isConnected {K : Set X} (hK : IsCompact K)
    (h_orb : ∀ t : ℝ, 0 ≤ t → Φ t x ∈ K) :
    IsConnected (ω⁺ Φ {x}) := by
  refine ⟨omegaLimit_nonempty Φ x hK h_orb, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro A B hA_cl hB_cl h_cov h_disj
  -- Since `A` and `B` are closed and `A ∩ B ∩ ω⁺ = ∅`, we can separate the compact sets
  -- `K₁ := ω⁺ ∩ A` and `K₂ := ω⁺ ∩ B` by disjoint open neighborhoods `U, V`.
  let K₁ := ω⁺ Φ {x} ∩ A
  let K₂ := ω⁺ Φ {x} ∩ B
  have hK_om : IsCompact (ω⁺ Φ {x}) := omegaLimit_isCompact Φ x hK h_orb
  have hK₁ : IsCompact K₁ := hK_om.inter_right hA_cl
  have hK₂ : IsCompact K₂ := hK_om.inter_right hB_cl
  have hK_disj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext y
    simp only [K₁, K₂, mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hy_om, hyA⟩, ⟨_, hyB⟩⟩
    rw [← Set.mem_empty_iff_false y, ← h_disj]
    exact ⟨hy_om, ⟨hyA, hyB⟩⟩
  obtain ⟨U, V, hU_op, hV_op, hK₁_U, hK₂_V, hUV_disj⟩ :=
    normal_separation hK₁.isClosed hK₂.isClosed hK_disj
  have h_om_UV : ω⁺ Φ {x} ⊆ U ∪ V := by
    intro y hy
    rcases h_cov hy with hyA | hyB
    · exact Or.inl (hK₁_U ⟨hy, hyA⟩)
    · exact Or.inr (hK₂_V ⟨hy, hyB⟩)
  have h_abs : ∀ᶠ t : ℝ in atTop, MapsTo (Φ.toFun t) {x} K := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht z hz
    rw [mem_singleton_iff.mp hz]
    exact h_orb t ht
  have h_ev := eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
    atTop (Φ.toFun) {x} hK h_abs (hU_op.union hV_op) h_om_UV
  obtain ⟨T, hT⟩ := eventually_atTop.mp h_ev
  let γ : ℝ → X := fun t => Φ t x
  have hγ_cont : Continuous γ := continuous_id.flow Φ continuous_const
  have h_conn : IsConnected (γ '' Ici T) := isConnected_Ici.image γ hγ_cont.continuousOn
  have h_img_cov : γ '' Ici T ⊆ U ∪ V := by
    rintro y ⟨t, ht, rfl⟩
    exact hT t ht (mem_singleton x)
  rcases h_conn.isPreconnected.subset_or_subset hU_op hV_op hUV_disj h_img_cov with hU_sub | hV_sub
  · have h_om_clU : ω⁺ Φ {x} ⊆ closure U := by
      refine (omegaLimit_subset_closure_image2 atTop (Φ.toFun) {x} (mem_atTop T)).trans ?_
      refine closure_mono ?_
      rintro y ⟨t, ht, z, hz, rfl⟩
      rw [mem_singleton_iff.mp hz]
      exact hU_sub ⟨t, ht, rfl⟩
    have h_disj_cl : Disjoint (closure U) V := hUV_disj.closure_left hV_op
    have h_om_sub_A : ω⁺ Φ {x} ⊆ A := by
      intro y hy
      rcases h_cov hy with hyA | hyB
      · exact hyA
      · exfalso
        exact Set.disjoint_left.mp h_disj_cl (h_om_clU hy) (hK₂_V ⟨hy, hyB⟩)
    exact Or.inl h_om_sub_A
  · have h_om_clV : ω⁺ Φ {x} ⊆ closure V := by
      refine (omegaLimit_subset_closure_image2 atTop (Φ.toFun) {x} (mem_atTop T)).trans ?_
      refine closure_mono ?_
      rintro y ⟨t, ht, z, hz, rfl⟩
      rw [mem_singleton_iff.mp hz]
      exact hV_sub ⟨t, ht, rfl⟩
    have h_disj_cl : Disjoint U (closure V) := hUV_disj.closure_right hU_op
    have h_om_sub_B : ω⁺ Φ {x} ⊆ B := by
      intro y hy
      rcases h_cov hy with hyA | hyB
      · exfalso
        exact Set.disjoint_left.mp h_disj_cl (hK₁_U ⟨hy, hyA⟩) (h_om_clV hy)
      · exact hyB
    exact Or.inr h_om_sub_B

/-- **Omega-Limit Set Structure Theorem**:
For a continuous flow `Φ` on a metric space `X` and a point `x` with precompact forward orbit
in `K`, `ω⁺ Φ {x}` is nonempty, compact, connected, and `Φ`-invariant. -/
theorem omegaLimit_structure {K : Set X} (hK : IsCompact K)
    (h_orb : ∀ t : ℝ, 0 ≤ t → Φ t x ∈ K) :
    (ω⁺ Φ {x}).Nonempty ∧ IsCompact (ω⁺ Φ {x}) ∧ IsConnected (ω⁺ Φ {x}) ∧
      IsInvariant (Φ.toFun) (ω⁺ Φ {x}) :=
  ⟨omegaLimit_nonempty Φ x hK h_orb,
   omegaLimit_isCompact Φ x hK h_orb,
   omegaLimit_isConnected Φ x hK h_orb,
   omegaLimit_isInvariant Φ x⟩

end OmegaLimitStructure

/-! ## Section 2: 2D Bendixson-Dulac Criterion via Green's Theorem -/

section BendixsonDulac

/-- The 2D divergence `∂V₁/∂x + ∂V₂/∂y` of a vector field `V : ℝ × ℝ → ℝ × ℝ`. -/
noncomputable def div2D (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun q : ℝ × ℝ => (V q).1) p (1, 0) +
    fderiv ℝ (fun q : ℝ × ℝ => (V q).2) p (0, 1)

/-- If a measurable function `φ` has strict constant sign on a measurable set `D` of positive
finite measure and is integrable on `D`, then `∫ p in D, φ p ≠ 0`. -/
lemma bendixson_dulac_integral_obstruction {D : Set (ℝ × ℝ)} (hD_meas : MeasurableSet D)
    (hD_pos : 0 < volume D) (_hD_lt : volume D < ⊤)
    {φ : ℝ × ℝ → ℝ} (hφ_int : IntegrableOn φ D)
    (h_sign : (∀ p ∈ D, 0 < φ p) ∨ (∀ p ∈ D, φ p < 0)) :
    (∫ p in D, φ p) ≠ 0 := by
  rcases h_sign with h_pos | h_neg
  · have h_int_pos : 0 < ∫ p in D, φ p := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have h_sub : D ⊆ Function.support φ ∩ D := fun p hp =>
          ⟨Function.mem_support.mpr (h_pos p hp).ne', hp⟩
        exact lt_of_lt_of_le hD_pos (measure_mono h_sub)
      · exact ae_restrict_of_forall_mem hD_meas fun p hp => (h_pos p hp).le
      · exact hφ_int
    exact h_int_pos.ne'
  · have h_int_neg : 0 < ∫ p in D, (-φ p) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have h_sub : D ⊆ Function.support (fun p => -φ p) ∩ D := fun p hp =>
          ⟨Function.mem_support.mpr (neg_pos.mpr (h_neg p hp)).ne', hp⟩
        exact lt_of_lt_of_le hD_pos (measure_mono h_sub)
      · exact ae_restrict_of_forall_mem hD_meas fun p hp => (neg_pos.mpr (h_neg p hp)).le
      · exact hφ_int.neg
    rw [integral_neg] at h_int_neg
    linarith

/-- Along any differentiable orbit `γ` of `ẋ = f(x)`, the boundary flux of `V = g • f`
vanishes identically at every time `t`: `-(V (γ t)).2 * (γ₁' t) + (V (γ t)).1 * (γ₂' t) = 0`,
and hence the line integral over `[0, T]` is `0`. -/
theorem orbit_flux_eq_zero (f : ℝ × ℝ → ℝ × ℝ) (g : ℝ × ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ) (T : ℝ)
    (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t) :
    (∫ t in (0 : ℝ)..T,
      (-(g (γ t) * (f (γ t)).2) * deriv (fun s => (γ s).1) t +
        (g (γ t) * (f (γ t)).1) * deriv (fun s => (γ s).2) t)) = 0 := by
  have h_zero : ∀ t : ℝ,
      -(g (γ t) * (f (γ t)).2) * deriv (fun s => (γ s).1) t +
        (g (γ t) * (f (γ t)).1) * deriv (fun s => (γ s).2) t = 0 := by
    intro t
    have h1 : HasDerivAt (fun s => (γ s).1) (f (γ t)).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have h2 : HasDerivAt (fun s => (γ s).2) (f (γ t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t)
    rw [h1.deriv, h2.deriv]
    ring
  simp_rw [h_zero]
  simp

/-- **Bendixson-Dulac Criterion (2D)**:
No `C¹` periodic orbit `γ` of `ẋ = f(x)` can enclose a region `D` of positive finite area
satisfying Green's theorem `∫_D div(g · f) = ∮_γ (-g f₂ dx + g f₁ dy)` on which
`div2D (fun p => g p • f p)` has strict constant sign (`> 0` or `< 0`). -/
theorem bendixson_dulac {D : Set (ℝ × ℝ)} (hD_meas : MeasurableSet D)
    (hD_pos : 0 < volume D) (hD_lt : volume D < ⊤)
    (f : ℝ × ℝ → ℝ × ℝ) (g : ℝ × ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ) (T : ℝ) (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t)
    (h_div_int : IntegrableOn (div2D (fun p => g p • f p)) D)
    (h_green : (∫ p in D, div2D (fun p => g p • f p) p) =
      ∫ t in (0 : ℝ)..T,
        (-(g (γ t) * (f (γ t)).2) * deriv (fun s => (γ s).1) t +
          (g (γ t) * (f (γ t)).1) * deriv (fun s => (γ s).2) t))
    (h_sign : (∀ p ∈ D, 0 < div2D (fun p => g p • f p) p) ∨
      (∀ p ∈ D, div2D (fun p => g p • f p) p < 0)) :
    False := by
  have h_ne := bendixson_dulac_integral_obstruction hD_meas hD_pos hD_lt h_div_int h_sign
  rw [h_green, orbit_flux_eq_zero f g γ T hγ] at h_ne
  exact h_ne rfl

/-- Concrete 2D Green/Divergence theorem on a rectangular box `Icc a b` in `ℝ × ℝ`,
instantiating `MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le`. -/
theorem divergence_box_twoD (V : ℝ × ℝ → ℝ × ℝ) (a b : ℝ × ℝ) (hle : a ≤ b)
    (hV_cont : ContinuousOn V (Icc a b))
    (hV_diff : DifferentiableOn ℝ V (Ioo a.1 b.1 ×ˢ Ioo a.2 b.2))
    (h_int : IntegrableOn (div2D V) (Icc a b)) :
    (∫ p in Icc a b, div2D V p) =
      (((∫ x in a.1..b.1, (V (x, b.2)).2) - ∫ x in a.1..b.1, (V (x, a.2)).2) +
          ∫ y in a.2..b.2, (V (b.1, y)).1) - ∫ y in a.2..b.2, (V (a.1, y)).1 := by
  let V₁ : ℝ × ℝ → ℝ := fun p => (V p).1
  let V₂ : ℝ × ℝ → ℝ := fun p => (V p).2
  let V₁' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p => fderiv ℝ V₁ p
  let V₂' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p => fderiv ℝ V₂ p
  have h_div_eq : (fun p => V₁' p (1, 0) + V₂' p (0, 1)) = div2D V := rfl
  rw [← h_div_eq]
  exact integral_divergence_prod_Icc_of_hasFDerivAt_of_le V₁ V₂ V₁' V₂' a b hle
    (continuousOn_fst.comp hV_cont (fun _ _ => mem_univ _))
    (continuousOn_snd.comp hV_cont (fun _ _ => mem_univ _))
    (fun p hp => ((ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp p
      (hV_diff.differentiableAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp))).hasFDerivAt)
    (fun p hp => ((ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp p
      (hV_diff.differentiableAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp))).hasFDerivAt)
    h_int

end BendixsonDulac

end PoincareBendixson
