module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Babuška–Lax–Milgram Theorem (Banach–Nečas–Babuška Theorem)

This file formalizes the **Babuška–Lax–Milgram theorem** (`Q4838119`), also known in its
Banach-space generalization as the **Banach–Nečas–Babuška (BNB) theorem**, together with the
continuous linear equivalence form and the classical Lax–Milgram theorem as a corollary.

## Main Results

* `BabuskaLaxMilgram.babuska_lax_milgram_hilbert`: for any `𝕜` (`ℝ` or `ℂ`), a Banach space `U`,
  a Hilbert space `V`, and a bounded bilinear form `B : U →L[𝕜] StrongDual 𝕜 V` satisfying
  `c * ‖u‖ ≤ ‖B u‖` (`c > 0`) and nondegeneracy `∀ v ≠ 0, ∃ u, B u v ≠ 0`, every
  `f : StrongDual 𝕜 V` admits a unique `u : U` with `∀ v, B u v = f v`, and `‖u‖ ≤ c⁻¹ * ‖f‖`.
* `BabuskaLaxMilgram.babuska_lax_milgram`: sphere inf-sup form on real Banach/Hilbert spaces:
  if `c > 0`, `∀ u, c * ‖u‖ ≤ ⨆ v : {v : V // ‖v‖ = 1}, |B u v|`, and
  `∀ v ≠ 0, ∃ u, B u v ≠ 0`, then for every `f : StrongDual ℝ V` there exists a unique `u : U`
  with `∀ v, B u v = f v` and `‖u‖ ≤ c⁻¹ * ‖f‖`.
* `BabuskaLaxMilgram.babuska_lax_milgram_equiv`: the induced continuous linear equivalence
  `U ≃L[𝕜] StrongDual 𝕜 V` with inverse operator norm `≤ c⁻¹`.
* `BabuskaLaxMilgram.babuska_lax_milgram_reflexive`: the Banach–Nečas–Babuška theorem for a
  Banach space `U` and a reflexive real Banach space `V` (proved via Hahn–Banach separation).
* `BabuskaLaxMilgram.lax_milgram_of_babuska`: classical Lax–Milgram theorem for a coercive
  bounded bilinear form on a real Hilbert space, deduced as a corollary.
-/

public section

namespace BabuskaLaxMilgram

section BoundedBelow

variable {𝕜 : Type*} [RCLike 𝕜]
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
variable [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- A continuous linear map `T : U →L[𝕜] W` bounded below on a complete space `U` has
closed range. -/
private lemma isClosed_range_of_bounded_below {W : Type*}
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace U]
    (T : U →L[𝕜] W) {c : ℝ} (hc : 0 < c) (hlow : ∀ u : U, c * ‖u‖ ≤ ‖T u‖) :
    IsClosed (Set.range T) := by
  rw [← isSeqClosed_iff_isClosed]
  intro y g hy hlim
  choose u hu using hy
  have hCauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hT_cauchy : CauchySeq y := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hT_cauchy
    obtain ⟨N, hN⟩ := hT_cauchy (c * ε) (mul_pos hc hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 : c * ‖u m - u n‖ ≤ ‖T (u m - u n)‖ := hlow (u m - u n)
    have h2 : T (u m - u n) = y m - y n := by rw [map_sub, hu m, hu n]
    have h3 : ‖y m - y n‖ < c * ε := by
      simpa [dist_eq_norm] using hN m hm n hn
    rw [h2] at h1
    have h4 : c * ‖u m - u n‖ < c * ε := lt_of_le_of_lt h1 h3
    exact lt_of_mul_lt_mul_left h4 (le_of_lt hc)
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hTu₀ : Filter.Tendsto (fun n => T (u n)) Filter.atTop (nhds (T u₀)) :=
    (T.continuous.tendsto u₀).comp hu₀
  have hy_eq : (fun n => T (u n)) = y := funext hu
  rw [hy_eq] at hTu₀
  exact ⟨u₀, tendsto_nhds_unique hTu₀ hlim⟩

end BoundedBelow

section SphereNorm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The sphere supremum `⨆ v : {v : V // ‖v‖ = 1}, |f v|` is bounded above by `‖f‖`. -/
private lemma ciSup_sphere_le_norm (f : StrongDual ℝ V) :
    (⨆ v : {v : V // ‖v‖ = 1}, |f v|) ≤ ‖f‖ := by
  by_cases hne : Nonempty {v : V // ‖v‖ = 1}
  · refine ciSup_le fun v => ?_
    calc |f v.1| = ‖f v.1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * ‖v.1‖ := f.le_opNorm v.1
      _ = ‖f‖ := by rw [v.2, mul_one]
  · have : IsEmpty {v : V // ‖v‖ = 1} := not_nonempty_iff.mp hne
    rw [Real.iSup_of_isEmpty]
    exact norm_nonneg f

end SphereNorm

section Hilbert

variable {𝕜 : Type*} [RCLike 𝕜]
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
variable [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

/-- **Babuška–Lax–Milgram Theorem (Hilbert space form over `ℝ` or `ℂ`)**:
Let `U` be a Banach space, `V` a Hilbert space, and `B : U →L[𝕜] StrongDual 𝕜 V` a bounded
bilinear form satisfying the inf-sup lower bound `c * ‖u‖ ≤ ‖B u‖` (`c > 0`) and
nondegeneracy `∀ v ≠ 0, ∃ u, B u v ≠ 0`. Then for every `f : StrongDual 𝕜 V`, there exists
a unique `u : U` such that `∀ v, B u v = f v`, and moreover `‖u‖ ≤ c⁻¹ * ‖f‖`. -/
theorem babuska_lax_milgram_hilbert
    (B : U →L[𝕜] StrongDual 𝕜 V) {c : ℝ} (hc : 0 < c)
    (hinf_sup : ∀ u : U, c * ‖u‖ ≤ ‖B u‖)
    (hnondeg : ∀ v : V, v ≠ 0 → ∃ u : U, B u v ≠ 0)
    (f : StrongDual 𝕜 V) :
    ∃! u : U, (∀ v : V, B u v = f v) ∧ ‖u‖ ≤ c⁻¹ * ‖f‖ := by
  -- Step 1: `range B` is closed in `StrongDual 𝕜 V`.
  have hclosed : IsClosed (Set.range B) := isClosed_range_of_bounded_below B hc hinf_sup
  -- Step 2: Pull back `range B` to `V` via Riesz representation `toDual 𝕜 V`.
  let R : Submodule 𝕜 (StrongDual 𝕜 V) := LinearMap.range B.toLinearMap
  have hR_closed : IsClosed (R : Set (StrongDual 𝕜 V)) := hclosed
  let W : Submodule 𝕜 V :=
    { carrier := (InnerProductSpace.toDual 𝕜 V) ⁻¹' (R : Set (StrongDual 𝕜 V))
      add_mem' := fun ha hb => by
        change InnerProductSpace.toDual 𝕜 V (_ + _) ∈ R
        rw [map_add]; exact R.add_mem ha hb
      zero_mem' := by
        change InnerProductSpace.toDual 𝕜 V 0 ∈ R
        rw [map_zero]; exact R.zero_mem
      smul_mem' := fun a x hx => by
        change InnerProductSpace.toDual 𝕜 V (a • x) ∈ R
        rw [map_smulₛₗ]; exact R.smul_mem _ hx }
  have hW_closed : IsClosed (W : Set V) :=
    hR_closed.preimage (InnerProductSpace.toDual 𝕜 V).continuous
  have : CompleteSpace W := hW_closed.completeSpace_coe
  -- Step 3: Show `Wᗮ = ⊥`, hence `W = ⊤` and `B` is surjective.
  have hW_orth : Wᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    obtain ⟨u, hu⟩ := hnondeg v hv0
    let w : V := (InnerProductSpace.toDual 𝕜 V).symm (B u)
    have hw : w ∈ W := by
      change InnerProductSpace.toDual 𝕜 V w ∈ R
      simp only [w, LinearIsometryEquiv.apply_symm_apply]
      exact ⟨u, rfl⟩
    have hinner : @inner 𝕜 V _ w v = 0 :=
      (Submodule.mem_orthogonal W v).mp hv w hw
    have hBuv : B u v = @inner 𝕜 V _ w v :=
      (InnerProductSpace.toDual_symm_apply (𝕜 := 𝕜) (x := v) (y := B u)).symm
    exact hu (hBuv.trans hinner)
  have hW_top : W = ⊤ := (Submodule.orthogonal_eq_bot_iff).mp hW_orth
  have hf_mem : f ∈ R := by
    have hmem : (InnerProductSpace.toDual 𝕜 V).symm f ∈ W := by
      rw [hW_top]; trivial
    change InnerProductSpace.toDual 𝕜 V ((InnerProductSpace.toDual 𝕜 V).symm f) ∈ R at hmem
    simpa using hmem
  obtain ⟨u, hu⟩ := hf_mem
  have hu_eq : B u = f := hu
  have hbound : ‖u‖ ≤ c⁻¹ * ‖f‖ := by
    have h1 : c * ‖u‖ ≤ ‖f‖ := hu_eq ▸ hinf_sup u
    rw [inv_mul_eq_div, le_div_iff₀' hc]
    exact h1
  refine ⟨u, ⟨fun v => by rw [hu_eq], hbound⟩, ?_⟩
  rintro u' ⟨hu', _⟩
  have hdiff : B (u' - u) = 0 := by
    ext v
    simp [hu' v, hu_eq]
  have hnorm0 : ‖u' - u‖ = 0 := by
    have h1 := hinf_sup (u' - u)
    rw [hdiff, norm_zero] at h1
    have hnn : 0 ≤ ‖u' - u‖ := norm_nonneg _
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Babuška–Lax–Milgram Theorem (continuous linear equivalence form)**:
Under the hypotheses of `babuska_lax_milgram_hilbert`, `B` defines a continuous linear
equivalence `U ≃L[𝕜] StrongDual 𝕜 V` whose inverse has operator norm at most `c⁻¹`. -/
noncomputable def babuska_lax_milgram_equiv
    (B : U →L[𝕜] StrongDual 𝕜 V) {c : ℝ} (hc : 0 < c)
    (hinf_sup : ∀ u : U, c * ‖u‖ ≤ ‖B u‖)
    (hnondeg : ∀ v : V, v ≠ 0 → ∃ u : U, B u v ≠ 0) :
    { e : U ≃L[𝕜] StrongDual 𝕜 V // (∀ u, e u = B u) ∧ ‖(e.symm : StrongDual 𝕜 V →L[𝕜] U)‖ ≤ c⁻¹ } := by
  have hbij : Function.Bijective B := by
    constructor
    · intro u₁ u₂ heq
      have hdiff : B (u₁ - u₂) = 0 := by rw [map_sub, heq, sub_self]
      have h1 := hinf_sup (u₁ - u₂)
      rw [hdiff, norm_zero] at h1
      have hnn : 0 ≤ ‖u₁ - u₂‖ := norm_nonneg _
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
    · intro f
      obtain ⟨u, ⟨hu, _⟩, _⟩ := babuska_lax_milgram_hilbert B hc hinf_sup hnondeg f
      exact ⟨u, ContinuousLinearMap.ext hu⟩
  let e : U ≃L[𝕜] StrongDual 𝕜 V :=
    ContinuousLinearEquiv.ofBijective B
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨e, fun u => rfl, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (le_of_lt hc))
  intro f
  have h1 : c * ‖e.symm f‖ ≤ ‖B (e.symm f)‖ := hinf_sup (e.symm f)
  have h2 : B (e.symm f) = f := e.apply_symm_apply f
  rw [h2] at h1
  rw [inv_mul_eq_div, le_div_iff₀' hc]
  exact h1

end Hilbert

section RealSphereInfSup

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **Babuška–Lax–Milgram Theorem (sphere inf-sup form on real Hilbert spaces)**:
Given a bounded bilinear form `B : U →L[ℝ] V →L[ℝ] ℝ` satisfying the inf-sup condition
`∀ u, c * ‖u‖ ≤ ⨆ v : {v : V // ‖v‖ = 1}, |B u v|` (`c > 0`) and nondegeneracy
`∀ v ≠ 0, ∃ u, B u v ≠ 0`, for every `f : StrongDual ℝ V` there exists a unique `u : U`
such that `∀ v, B u v = f v`, and `‖u‖ ≤ c⁻¹ * ‖f‖`. -/
theorem babuska_lax_milgram
    (B : U →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hinf_sup : ∀ u : U, c * ‖u‖ ≤ ⨆ v : {v : V // ‖v‖ = 1}, |B u v|)
    (hnondeg : ∀ v : V, v ≠ 0 → ∃ u : U, B u v ≠ 0)
    (f : StrongDual ℝ V) :
    ∃! u : U, (∀ v : V, B u v = f v) ∧ ‖u‖ ≤ c⁻¹ * ‖f‖ := by
  have hlow : ∀ u : U, c * ‖u‖ ≤ ‖B u‖ := fun u =>
    le_trans (hinf_sup u) (ciSup_sphere_le_norm (B u))
  exact babuska_lax_milgram_hilbert B hc hlow hnondeg f

end RealSphereInfSup

section ReflexiveBanach

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Banach–Nečas–Babuška Theorem (reflexive real Banach space form)**:
Let `U` be a real Banach space and `V` a reflexive real Banach space (every continuous linear
functional on `StrongDual ℝ V` is evaluation at some `v : V`). Let `B : U →L[ℝ] StrongDual ℝ V`
satisfy `c * ‖u‖ ≤ ‖B u‖` (`c > 0`) and `∀ v ≠ 0, ∃ u, B u v ≠ 0`. Then for every
`f : StrongDual ℝ V`, there exists a unique `u : U` such that `∀ v, B u v = f v`, and
`‖u‖ ≤ c⁻¹ * ‖f‖`. -/
theorem babuska_lax_milgram_reflexive
    (hrefl : ∀ Φ : StrongDual ℝ (StrongDual ℝ V), ∃ v : V, ∀ g : StrongDual ℝ V, Φ g = g v)
    (B : U →L[ℝ] StrongDual ℝ V) {c : ℝ} (hc : 0 < c)
    (hinf_sup : ∀ u : U, c * ‖u‖ ≤ ‖B u‖)
    (hnondeg : ∀ v : V, v ≠ 0 → ∃ u : U, B u v ≠ 0)
    (f : StrongDual ℝ V) :
    ∃! u : U, (∀ v : V, B u v = f v) ∧ ‖u‖ ≤ c⁻¹ * ‖f‖ := by
  have hclosed : IsClosed (Set.range B) := isClosed_range_of_bounded_below B hc hinf_sup
  let R : Submodule ℝ (StrongDual ℝ V) := LinearMap.range B.toLinearMap
  have hmem : f ∈ Set.range B := by
    by_contra hnot
    obtain ⟨Φ, t, hlt, hgt⟩ :=
      geometric_hahn_banach_closed_point R.convex hclosed hnot
    -- Any linear functional bounded above on a subspace vanishes identically on that subspace.
    have hΦ_zero : ∀ g ∈ R, Φ g = 0 := by
      intro g hg
      by_contra hne
      have h1 : ∀ s : ℝ, Φ (s • g) < t := fun s => hlt (s • g) (R.smul_mem s hg)
      have h2 := h1 ((t - 1) / Φ g)
      have h3 := h1 ((t + 1) / Φ g)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h2 h3
      linarith
    obtain ⟨v, hv⟩ := hrefl Φ
    have hv0 : v ≠ 0 := by
      intro h
      have hΦ0 : Φ 0 < t := hlt 0 R.zero_mem
      rw [map_zero] at hΦ0
      have hΦf : Φ f = 0 := by rw [hv f, h, map_zero]
      linarith
    obtain ⟨u, hu⟩ := hnondeg v hv0
    have h0 : Φ (B u) = 0 := hΦ_zero (B u) ⟨u, rfl⟩
    rw [hv (B u)] at h0
    exact hu h0
  obtain ⟨u, hu⟩ := hmem
  have hbound : ‖u‖ ≤ c⁻¹ * ‖f‖ := by
    have h1 : c * ‖u‖ ≤ ‖f‖ := hu ▸ hinf_sup u
    rw [inv_mul_eq_div, le_div_iff₀' hc]
    exact h1
  refine ⟨u, ⟨fun v => by rw [hu], hbound⟩, ?_⟩
  rintro u' ⟨hu', _⟩
  have hdiff : B (u' - u) = 0 := by
    ext v
    simp [hu' v, hu]
  have hnorm0 : ‖u' - u‖ = 0 := by
    have h1 := hinf_sup (u' - u)
    rw [hdiff, norm_zero] at h1
    have hnn : 0 ≤ ‖u' - u‖ := norm_nonneg _
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end ReflexiveBanach

section LaxMilgramCorollary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Classical Lax–Milgram Theorem** (corollary of Babuška–Lax–Milgram):
If `B : H →L[ℝ] H →L[ℝ] ℝ` is coercive (`c * ‖u‖ ^ 2 ≤ B u u` with `c > 0`) on a real Hilbert
space `H`, then for every `f : StrongDual ℝ H` there exists a unique `u : H` with
`∀ v, B u v = f v` and `‖u‖ ≤ c⁻¹ * ‖f‖`. -/
theorem lax_milgram_of_babuska
    (B : H →L[ℝ] StrongDual ℝ H) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ u : H, c * ‖u‖ ^ 2 ≤ B u u)
    (f : StrongDual ℝ H) :
    ∃! u : H, (∀ v : H, B u v = f v) ∧ ‖u‖ ≤ c⁻¹ * ‖f‖ := by
  have hinf_sup : ∀ u : H, c * ‖u‖ ≤ ‖B u‖ := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have h1 : c * ‖u‖ * ‖u‖ ≤ B u u := by
        simpa [sq, mul_assoc] using hcoerc u
      have h2 : B u u ≤ ‖B u u‖ := le_abs_self (B u u)
      have h3 : ‖B u u‖ ≤ ‖B u‖ * ‖u‖ := (B u).le_opNorm u
      exact le_of_mul_le_mul_right (le_trans h1 (le_trans h2 h3)) hpos
  have hnondeg : ∀ v : H, v ≠ 0 → ∃ u : H, B u v ≠ 0 := by
    intro v hv
    refine ⟨v, fun h0 => ?_⟩
    have h1 := hcoerc v
    rw [h0] at h1
    have hpos : 0 < c * ‖v‖ ^ 2 := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv))
    linarith
  exact babuska_lax_milgram_hilbert B hc hinf_sup hnondeg f

end LaxMilgramCorollary

end BabuskaLaxMilgram
