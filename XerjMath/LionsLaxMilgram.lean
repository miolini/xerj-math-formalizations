module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lions–Lax–Milgram theorem

This file proves the Lions–Lax–Milgram theorem (`Q1103054` in the Xerj Math observatory / Mathlib
1000+ list) for a real Hilbert space `H` and an arbitrary real normed space `V`:

* `LionsLaxMilgram.lions_theorem`: Lions's general form — for any linear map
  `B : V →ₗ[ℝ] StrongDual ℝ H` (a bilinear form continuous in the `H`-argument, with no continuity
  or completeness assumption on `V`) satisfying `α * ‖v‖ ≤ ‖B v‖` for some `α > 0`, every
  `f : StrongDual ℝ V` is represented by some `u : H` (`∀ v : V, B v u = f v`) with
  `‖u‖ ≤ α⁻¹ * ‖f‖`.
* `LionsLaxMilgram.lions_lax_milgram`: continuous bilinear form version for
  `B : H →L[ℝ] V →L[ℝ] ℝ` with `∀ v : V, α * ‖v‖ ≤ ‖B.flip v‖`.
* `LionsLaxMilgram.lions_lax_milgram_subspace`: subspace coercivity version for a submodule
  `V : Submodule ℝ H` with `∀ v : V, α * ‖v‖ ^ 2 ≤ B v.1 v`.
* `LionsLaxMilgram.lax_milgram`: classical Lax–Milgram existence, uniqueness, and norm bound
  for coercive `B : H →L[ℝ] H →L[ℝ] ℝ`.
-/

open scoped RealInnerProductSpace

public section

namespace LionsLaxMilgram

/-- **Lions's theorem (general Lions–Lax–Milgram)**: let `H` be a real Hilbert space, `V` an
arbitrary real normed space, and `B : V →ₗ[ℝ] StrongDual ℝ H` a linear map satisfying the
coercivity / inf-sup bound `∀ v : V, α * ‖v‖ ≤ ‖B v‖` for some `α > 0`. Then for every
`f : StrongDual ℝ V`, there exists `u : H` such that `∀ v : V, B v u = f v` and
`‖u‖ ≤ α⁻¹ * ‖f‖`. -/
theorem lions_theorem {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →ₗ[ℝ] StrongDual ℝ H) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : V, α * ‖v‖ ≤ ‖B v‖) (f : StrongDual ℝ V) :
    ∃ u : H, (∀ v : V, B v u = f v) ∧ ‖u‖ ≤ α⁻¹ * ‖f‖ := by
  let R : StrongDual ℝ H ≃ₗᵢ[ℝ] H := (InnerProductSpace.toDual ℝ H).symm
  let T : V →ₗ[ℝ] H := R.toLinearMap.comp B
  have hT_norm : ∀ v : V, α * ‖v‖ ≤ ‖T v‖ := fun v => by
    change α * ‖v‖ ≤ ‖R (B v)‖
    rw [R.norm_map]
    exact hcoerc v
  have hT_inj : Function.Injective T := by
    intro v₁ v₂ hv
    have h0 : T (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    have hle : α * ‖v₁ - v₂‖ ≤ 0 := by
      have := hT_norm (v₁ - v₂)
      rwa [h0, norm_zero] at this
    have hnorm0 : ‖v₁ - v₂‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hα) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  let W : Submodule ℝ H := LinearMap.range T
  let φ₀_lin : W →ₗ[ℝ] ℝ :=
    { toFun := fun w => f (Classical.choose w.2)
      map_add' := fun w₁ w₂ => by
        have h1 : T (Classical.choose w₁.2) = w₁.1 := Classical.choose_spec w₁.2
        have h2 : T (Classical.choose w₂.2) = w₂.1 := Classical.choose_spec w₂.2
        have h12 : T (Classical.choose (w₁ + w₂).2) = w₁.1 + w₂.1 :=
          Classical.choose_spec (w₁ + w₂).2
        have heq : Classical.choose (w₁ + w₂).2 =
            Classical.choose w₁.2 + Classical.choose w₂.2 :=
          hT_inj (by rw [map_add, h1, h2, h12])
        rw [heq, map_add]
      map_smul' := fun c w => by
        have h1 : T (Classical.choose w.2) = w.1 := Classical.choose_spec w.2
        have hc : T (Classical.choose (c • w).2) = c • w.1 := Classical.choose_spec (c • w).2
        have heq : Classical.choose (c • w).2 = c • Classical.choose w.2 :=
          hT_inj (by rw [map_smul, h1, hc])
        rw [heq, map_smul, RingHom.id_apply] }
  let φ₀ : StrongDual ℝ W :=
    φ₀_lin.mkContinuous (α⁻¹ * ‖f‖) fun w => by
      let v := Classical.choose w.2
      have hv : T v = w.1 := Classical.choose_spec w.2
      have hv_norm : ‖v‖ ≤ α⁻¹ * ‖w‖ := by
        have h1 : α * ‖v‖ ≤ ‖w‖ := by
          have := hT_norm v
          rwa [hv] at this
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hα))
        rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hα), one_mul] at h2
      change ‖f v‖ ≤ α⁻¹ * ‖f‖ * ‖w‖
      calc
        ‖f v‖ ≤ ‖f‖ * ‖v‖ := f.le_opNorm v
        _ ≤ ‖f‖ * (α⁻¹ * ‖w‖) := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg f)
        _ = α⁻¹ * ‖f‖ * ‖w‖ := by ring
  have hφ₀_norm : ‖φ₀‖ ≤ α⁻¹ * ‖f‖ :=
    LinearMap.mkContinuous_norm_le _ (mul_nonneg (inv_nonneg.mpr (le_of_lt hα)) (norm_nonneg f)) _
  obtain ⟨φ, hφ_ext, hφ_norm⟩ := exists_extension_norm_eq W φ₀
  let u : H := R φ
  refine ⟨u, fun v => ?_, ?_⟩
  · have hu_inner : ∀ x : H, ⟪u, x⟫ = φ x := fun x => by
      dsimp only [u, R]
      exact InnerProductSpace.toDual_symm_apply
    have hTv_inner : ⟪T v, u⟫ = B v u := by
      dsimp only [T, R]
      exact InnerProductSpace.toDual_symm_apply
    have hmem : T v ∈ W := ⟨v, rfl⟩
    have hchoose : Classical.choose hmem = v := hT_inj (Classical.choose_spec hmem)
    calc
      B v u = ⟪T v, u⟫ := hTv_inner.symm
      _ = ⟪u, T v⟫ := real_inner_comm _ _
      _ = φ (T v) := hu_inner (T v)
      _ = φ₀ ⟨T v, hmem⟩ := hφ_ext ⟨T v, hmem⟩
      _ = f v := by
        change f (Classical.choose hmem) = f v
        rw [hchoose]
  · calc
      ‖u‖ = ‖φ‖ := R.norm_map φ
      _ = ‖φ₀‖ := hφ_norm
      _ ≤ α⁻¹ * ‖f‖ := hφ₀_norm

/-- **Lions–Lax–Milgram theorem (continuous bilinear form version)**: for a continuous bilinear
form `B : H →L[ℝ] V →L[ℝ] ℝ` on a real Hilbert space `H` and real normed space `V` satisfying
`∀ v : V, α * ‖v‖ ≤ ‖B.flip v‖` (`α > 0`), every `f : StrongDual ℝ V` admits `u : H` with
`∀ v : V, B u v = f v` and `‖u‖ ≤ α⁻¹ * ‖f‖`. -/
theorem lions_lax_milgram {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : H →L[ℝ] V →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : V, α * ‖v‖ ≤ ‖B.flip v‖) (f : StrongDual ℝ V) :
    ∃ u : H, (∀ v : V, B u v = f v) ∧ ‖u‖ ≤ α⁻¹ * ‖f‖ :=
  lions_theorem B.flip.toLinearMap hα hcoerc f

/-- **Lions–Lax–Milgram theorem (subspace coercivity version)**: for a subspace `V : Submodule ℝ H`
of a real Hilbert space `H` and a continuous bilinear form `B : H →L[ℝ] V →L[ℝ] ℝ` satisfying
`∀ v : V, α * ‖v‖ ^ 2 ≤ B v.1 v` (`α > 0`), every `f : StrongDual ℝ V` admits `u : H` with
`∀ v : V, B u v = f v` and `‖u‖ ≤ α⁻¹ * ‖f‖`. -/
theorem lions_lax_milgram_subspace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (V : Submodule ℝ H) (B : H →L[ℝ] V →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v.1 v) (f : StrongDual ℝ V) :
    ∃ u : H, (∀ v : V, B u v = f v) ∧ ‖u‖ ≤ α⁻¹ * ‖f‖ := by
  refine lions_lax_milgram B hα (fun v => ?_) f
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h1 : α * ‖v‖ ^ 2 ≤ ‖B.flip v‖ * ‖v‖ := by
      calc
        α * ‖v‖ ^ 2 ≤ B v.1 v := hcoerc v
        _ ≤ ‖(B.flip v) v.1‖ := le_abs_self _
        _ ≤ ‖B.flip v‖ * ‖v.1‖ := (B.flip v).le_opNorm v.1
        _ = ‖B.flip v‖ * ‖v‖ := rfl
    have h2 : (α * ‖v‖) * ‖v‖ ≤ ‖B.flip v‖ * ‖v‖ := by linarith
    exact le_of_mul_le_mul_right h2 hv_pos

/-- **Classical Lax–Milgram theorem**: for a coercive continuous bilinear form
`B : H →L[ℝ] H →L[ℝ] ℝ` on a real Hilbert space `H` (`∀ v : H, α * ‖v‖ ^ 2 ≤ B v v`, `α > 0`)
and any `f : StrongDual ℝ H`, there exists a unique `u : H` such that `∀ v : H, B u v = f v`,
and this unique solution satisfies `‖u‖ ≤ α⁻¹ * ‖f‖`. -/
theorem lax_milgram {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : H →L[ℝ] H →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : H, α * ‖v‖ ^ 2 ≤ B v v) (f : StrongDual ℝ H) :
    ∃! u : H, (∀ v : H, B u v = f v) ∧ ‖u‖ ≤ α⁻¹ * ‖f‖ := by
  have hinf : ∀ v : H, α * ‖v‖ ≤ ‖B.flip v‖ := fun v => by
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 : (α * ‖v‖) * ‖v‖ ≤ ‖B.flip v‖ * ‖v‖ := by
        calc
          (α * ‖v‖) * ‖v‖ = α * ‖v‖ ^ 2 := by ring
          _ ≤ B v v := hcoerc v
          _ ≤ ‖(B.flip v) v‖ := le_abs_self _
          _ ≤ ‖B.flip v‖ * ‖v‖ := (B.flip v).le_opNorm v
      exact le_of_mul_le_mul_right h1 hv_pos
  obtain ⟨u, hu_eq, hu_norm⟩ := lions_lax_milgram B hα hinf f
  refine ⟨u, ⟨hu_eq, hu_norm⟩, fun u' ⟨hu'_eq, _⟩ => ?_⟩
  have hdiff0 : B (u' - u) (u' - u) = 0 := by
    rw [map_sub B]
    change B u' (u' - u) - B u (u' - u) = 0
    rw [hu'_eq, hu_eq, sub_self]
  have hle : α * ‖u' - u‖ ^ 2 ≤ 0 := by
    have := hcoerc (u' - u)
    rwa [hdiff0] at this
  have hsq0 : ‖u' - u‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hα) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

end LionsLaxMilgram

end
