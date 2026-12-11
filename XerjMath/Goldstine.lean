module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Goldstine's Theorem

This file formalizes **Goldstine's theorem** for any normed space `E` over `𝕜` (`ℝ` or `ℂ`,
via `[RCLike 𝕜]`):

* `Goldstine.evalWeakDual`: the canonical evaluation map
  `E →L[𝕜] WeakDual 𝕜 (StrongDual 𝕜 E)`, `x ↦ (f ↦ f x)`.
* `Goldstine.goldstine_subset_closure`: the closed unit ball of the bidual `E**` is contained
  in the weak-* closure of the image of the closed unit ball of `E`:
  `{Φ : WeakDual 𝕜 (StrongDual 𝕜 E) | ‖Φ.toStrongDual‖ ≤ 1} ⊆ closure (evalWeakDual 𝕜 E '' Metric.closedBall 0 1)`.
* `Goldstine.goldstine_closure_eq`: the weak-* closure of the image of the closed unit ball of
  `E` equals the closed unit ball of `E**` (combining Goldstine with Banach–Alaoglu):
  `closure (evalWeakDual 𝕜 E '' Metric.closedBall 0 1) = {Φ : WeakDual 𝕜 (StrongDual 𝕜 E) | ‖Φ.toStrongDual‖ ≤ 1}`.
* `Goldstine.goldstine_dense_ball`: density statement in the subspace topology on the closed
  unit ball of `E**`.
* `Goldstine.goldstine_denseRange`: the canonical image of `E` is weak-* dense in `E**`
  (`DenseRange (evalWeakDual 𝕜 E)`).
* `Goldstine.goldstine_real`: explicit specialization over `ℝ`.
-/

namespace Goldstine

private lemma norm_le_of_re_lt_on_closedBall {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : StrongDual 𝕜 E) {u : ℝ}
    (hf : ∀ x ∈ Metric.closedBall (0 : E) 1, RCLike.re (f x) < u) :
    ‖f‖ ≤ u := by
  have hu : 0 ≤ u := by
    have h0 := hf 0 (Metric.mem_closedBall_self zero_le_one)
    simp only [map_zero] at h0
    exact h0.le
  refine ContinuousLinearMap.opNorm_le_bound f hu fun x => ?_
  by_cases hfx : f x = 0
  · rw [hfx, norm_zero]; positivity
  · have hfn : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
    have hxn : 0 < ‖x‖ := by
      refine lt_of_le_of_ne (norm_nonneg x) fun h => ?_
      have hle := f.le_opNorm x
      rw [← h, mul_zero] at hle
      linarith
    -- Pick unit scalar `c` rotating `f x` to its norm `‖f x‖`
    set c : 𝕜 := (‖f x‖ : 𝕜) / f x
    have hc_norm : ‖c‖ = 1 := by
      simp only [c, norm_div, RCLike.norm_ofReal, abs_of_pos hfn, div_self hfn.ne']
    set y : E := (c * ((‖x‖ : 𝕜)⁻¹)) • x
    have hy_mem : y ∈ Metric.closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_mul, hc_norm, one_mul,
        norm_inv, RCLike.norm_ofReal, abs_of_pos hxn, inv_mul_cancel₀ hxn.ne']
    have hfy : RCLike.re (f y) < u := hf y hy_mem
    have hfy_eq : f y = ((‖f x‖ / ‖x‖ : ℝ) : 𝕜) := by
      simp only [y, c, map_smul, smul_eq_mul]
      have hfx' : f x ≠ 0 := hfx
      push_cast
      field_simp [hfx', hxn.ne']
    rw [hfy_eq, RCLike.ofReal_re] at hfy
    exact (div_le_iff₀ hxn).mp hfy.le

public section

/-- The canonical evaluation map from a normed space `E` into its weak-* bidual
`WeakDual 𝕜 (StrongDual 𝕜 E)`, sending `x` to `f ↦ f x`. -/
noncomputable def evalWeakDual (𝕜 E : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    E →L[𝕜] WeakDual 𝕜 (StrongDual 𝕜 E) :=
  (NormedSpace.Dual.continuousLinearMapToWeakDual (𝕜 := 𝕜) (E := StrongDual 𝕜 E)).comp
    (NormedSpace.inclusionInDoubleDual 𝕜 E)

@[simp]
theorem evalWeakDual_apply {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (x : E) (f : StrongDual 𝕜 E) :
    evalWeakDual 𝕜 E x f = f x := by
  simp [evalWeakDual, NormedSpace.Dual.continuousLinearMapToWeakDual]

private lemma sep_weakBilin {𝕜 E₁ F : Type*} [RCLike 𝕜]
    [AddCommGroup E₁] [Module 𝕜 E₁] [Module ℝ E₁] [IsScalarTower ℝ 𝕜 E₁]
    [AddCommGroup F] [Module 𝕜 F]
    (B : E₁ →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    {S : Set (WeakBilin B)} {Φ : WeakBilin B}
    (hconv : ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : 𝕜) • x + (b : 𝕜) • y ∈ S)
    (hclosed : IsClosed S) (hnot : Φ ∉ S) :
    ∃ (f : F) (u : ℝ), (∀ ψ ∈ S, RCLike.re (B ψ f) < u) ∧ u < RCLike.re (B Φ f) := by
  have : ContinuousSMul ℝ (WeakBilin B) := IsScalarTower.continuousSMul 𝕜
  have hconv' : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    rw [← algebraMap_smul 𝕜 a x, ← algebraMap_smul 𝕜 b y]
    exact hconv x hx y hy a b ha hb hab
  obtain ⟨L, u, hLu, huΦ⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hconv' hclosed hnot
  obtain ⟨f, hf⟩ :=
    LinearMap.IsCompatibleDual.toStrongDual_surjective (WeakBilin.pairing B) L
  have hL : ∀ ψ : WeakBilin B, L ψ = B ψ f := fun ψ => by
    rw [← hf]
    exact LinearMap.IsCompatibleDual.toStrongDual_apply_apply (WeakBilin.pairing B) f ψ
  exact ⟨f, u, fun ψ hψ => by simpa [hL] using hLu ψ hψ, by simpa [hL] using huΦ⟩

private lemma sep_weakDual {𝕜 F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {S : Set (WeakDual 𝕜 F)} {Φ : WeakDual 𝕜 F}
    (hconv : ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : 𝕜) • x + (b : 𝕜) • y ∈ S)
    (hclosed : IsClosed S) (hnot : Φ ∉ S) :
    ∃ (f : F) (u : ℝ), (∀ ψ ∈ S, RCLike.re (ψ f) < u) ∧ u < RCLike.re (Φ f) :=
  sep_weakBilin (topDualPairing 𝕜 F) hconv hclosed hnot

/-- **Goldstine's theorem (weak-* density of the unit ball)**:
For any normed space `E` over `𝕜` (`ℝ` or `ℂ`), every element `Φ` of the closed unit ball of
the bidual `E**` lies in the weak-* closure of the canonical image of the closed unit ball of `E`. -/
theorem goldstine_subset_closure (𝕜 E : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    {Φ : WeakDual 𝕜 (StrongDual 𝕜 E) | ‖Φ.toStrongDual‖ ≤ 1} ⊆
      closure (evalWeakDual 𝕜 E '' Metric.closedBall (0 : E) 1) := by
  intro Φ hΦ
  by_contra hnot
  set A : Set (WeakDual 𝕜 (StrongDual 𝕜 E)) := evalWeakDual 𝕜 E '' Metric.closedBall (0 : E) 1
  have hA_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : 𝕜) • u + (b : 𝕜) • v ∈ A := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨(a : 𝕜) • x + (b : 𝕜) • y, ?_, by rw [map_add, map_smul, map_smul]⟩
    rw [mem_closedBall_zero_iff] at hx hy ⊢
    calc
      ‖(a : 𝕜) • x + (b : 𝕜) • y‖
        ≤ ‖(a : 𝕜) • x‖ + ‖(b : 𝕜) • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  have hS_conv : ∀ u ∈ closure A, ∀ v ∈ closure A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : 𝕜) • u + (b : 𝕜) • v ∈ closure A := by
    intro u hu v hv a b ha hb hab
    have hcont : Continuous (fun p : WeakDual 𝕜 (StrongDual 𝕜 E) × WeakDual 𝕜 (StrongDual 𝕜 E) =>
        (a : 𝕜) • p.1 + (b : 𝕜) • p.2) :=
      (continuous_const_smul (a : 𝕜) |>.comp continuous_fst).add
        (continuous_const_smul (b : 𝕜) |>.comp continuous_snd)
    have hmem : (u, v) ∈ closure (A ×ˢ A) := by
      rw [closure_prod_eq]; exact ⟨hu, hv⟩
    have himg := image_closure_subset_closure_image hcont ⟨(u, v), hmem, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact hA_conv x hx y hy a b ha hb hab
  obtain ⟨f, u, hfu, huΦ⟩ := sep_weakDual hS_conv isClosed_closure hnot
  have hf_lt : ∀ x ∈ Metric.closedBall (0 : E) 1, RCLike.re (f x) < u := fun x hx => by
    simpa [evalWeakDual_apply] using hfu (evalWeakDual 𝕜 E x) (subset_closure ⟨x, hx, rfl⟩)
  have hf_norm : ‖f‖ ≤ u := norm_le_of_re_lt_on_closedBall f hf_lt
  have hΦ_le : RCLike.re (Φ f) ≤ u := by
    calc
      RCLike.re (Φ f) ≤ ‖Φ f‖ := RCLike.re_le_norm (Φ f)
      _ = ‖Φ.toStrongDual f‖ := rfl
      _ ≤ ‖Φ.toStrongDual‖ * ‖f‖ := Φ.toStrongDual.le_opNorm f
      _ ≤ 1 * u := mul_le_mul hΦ hf_norm (norm_nonneg f) zero_le_one
      _ = u := one_mul u
  linarith

/-- **Goldstine's theorem (exact weak-* closure)**:
The weak-* closure of the canonical image of the closed unit ball of `E` is equal to the closed
unit ball of the bidual `E**`. -/
theorem goldstine_closure_eq (𝕜 E : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    closure (evalWeakDual 𝕜 E '' Metric.closedBall (0 : E) 1) =
      {Φ : WeakDual 𝕜 (StrongDual 𝕜 E) | ‖Φ.toStrongDual‖ ≤ 1} := by
  refine Set.Subset.antisymm ?_ (goldstine_subset_closure 𝕜 E)
  have hsub : evalWeakDual 𝕜 E '' Metric.closedBall (0 : E) 1 ⊆
      {Φ : WeakDual 𝕜 (StrongDual 𝕜 E) | ‖Φ.toStrongDual‖ ≤ 1} := by
    rintro _ ⟨x, hx, rfl⟩
    show ‖(evalWeakDual 𝕜 E x).toStrongDual‖ ≤ 1
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    calc
      ‖(evalWeakDual 𝕜 E x).toStrongDual f‖ = ‖f x‖ := by simp
      _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg f)
      _ = 1 * ‖f‖ := by ring
  have hclosed : IsClosed {Φ : WeakDual 𝕜 (StrongDual 𝕜 E) | ‖Φ.toStrongDual‖ ≤ 1} := by
    have heq : {Φ : WeakDual 𝕜 (StrongDual 𝕜 E) | ‖Φ.toStrongDual‖ ≤ 1} =
        ⋂ f : StrongDual 𝕜 E, {Φ : WeakDual 𝕜 (StrongDual 𝕜 E) | ‖Φ f‖ ≤ ‖f‖} := by
      ext Φ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h f
        calc
          ‖Φ f‖ = ‖Φ.toStrongDual f‖ := rfl
          _ ≤ ‖Φ.toStrongDual‖ * ‖f‖ := Φ.toStrongDual.le_opNorm f
          _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h (norm_nonneg f)
          _ = ‖f‖ := one_mul _
      · intro h
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
        simpa [one_mul] using h f
    rw [heq]
    exact isClosed_iInter fun f =>
      isClosed_le (continuous_norm.comp (WeakDual.continuous_eval continuous_id f)) continuous_const
  exact closure_minimal hsub hclosed

/-- **Goldstine's theorem (weak-* density of `E` in `E**`)**:
The canonical image of a normed space `E` in its bidual `E**` is weak-* dense in `E**`. -/
theorem goldstine_denseRange (𝕜 E : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    DenseRange (evalWeakDual 𝕜 E) := by
  rw [DenseRange, dense_iff_closure_eq]
  ext Φ
  simp only [Set.mem_univ, iff_true]
  by_cases hΦ : ‖Φ.toStrongDual‖ = 0
  · have h0 : Φ = 0 := by
      have : Φ.toStrongDual = 0 := by
        ext f
        have hle := Φ.toStrongDual.le_opNorm f
        rw [hΦ, zero_mul] at hle
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      exact WeakDual.toStrongDual.injective (by simpa using this)
    subst h0
    exact subset_closure ⟨0, map_zero _⟩
  · have hpos : 0 < ‖Φ.toStrongDual‖ :=
      lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg _) (Ne.symm hΦ)
    set r : ℝ := ‖Φ.toStrongDual‖
    set Ψ : WeakDual 𝕜 (StrongDual 𝕜 E) := (r⁻¹ : 𝕜) • Φ
    have hΨ : Ψ ∈ {ψ : WeakDual 𝕜 (StrongDual 𝕜 E) | ‖ψ.toStrongDual‖ ≤ 1} := by
      change ‖((r⁻¹ : 𝕜) • Φ).toStrongDual‖ ≤ 1
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
      change ‖((r : 𝕜)⁻¹) * Φ.toStrongDual f‖ ≤ 1 * ‖f‖
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, one_mul]
      calc
        r⁻¹ * ‖Φ.toStrongDual f‖ ≤ r⁻¹ * (r * ‖f‖) :=
          mul_le_mul_of_nonneg_left (Φ.toStrongDual.le_opNorm f) (inv_nonneg.mpr hpos.le)
        _ = ‖f‖ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    have hΨ_cl : Ψ ∈ closure (evalWeakDual 𝕜 E '' Metric.closedBall (0 : E) 1) :=
      goldstine_subset_closure 𝕜 E hΨ
    have hΨ_rng : Ψ ∈ closure (Set.range (evalWeakDual 𝕜 E)) :=
      closure_mono (Set.image_subset_range _ _) hΨ_cl
    have hcont : Continuous (fun ψ : WeakDual 𝕜 (StrongDual 𝕜 E) => (r : 𝕜) • ψ) :=
      continuous_const_smul (r : 𝕜)
    have hmem : (r : 𝕜) • Ψ ∈ closure ((fun ψ => (r : 𝕜) • ψ) '' Set.range (evalWeakDual 𝕜 E)) :=
      image_closure_subset_closure_image hcont ⟨Ψ, hΨ_rng, rfl⟩
    have hsub : (fun ψ => (r : 𝕜) • ψ) '' Set.range (evalWeakDual 𝕜 E) ⊆
        Set.range (evalWeakDual 𝕜 E) := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨(r : 𝕜) • x, map_smul _ _ _⟩
    have hΦ_eq : (r : 𝕜) • Ψ = Φ := by
      have hr0 : (r : 𝕜) ≠ 0 := by exact_mod_cast hpos.ne'
      simp [Ψ, smul_smul, mul_inv_cancel₀ hr0]
    rw [← hΦ_eq]
    exact closure_mono hsub hmem

/-- **Goldstine's theorem over `ℝ`**:
For any real normed space `E`, the weak-* closure of the canonical image of the closed unit ball
of `E` in `WeakDual ℝ (StrongDual ℝ E)` equals the closed unit ball of `E**`. -/
theorem goldstine_real (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    closure (evalWeakDual ℝ E '' Metric.closedBall (0 : E) 1) =
      {Φ : WeakDual ℝ (StrongDual ℝ E) | ‖Φ.toStrongDual‖ ≤ 1} :=
  goldstine_closure_eq ℝ E

end

end Goldstine
