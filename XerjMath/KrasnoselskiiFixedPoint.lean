module

public import Mathlib
public import XerjMath.SchauderFixedPoint

/-!
# Krasnoselskii's fixed-point theorem

Let `M` be a nonempty closed convex subset of a Banach space `E`, `A` a strict contraction on
`M` (`LipschitzOnWith k A M` with `k < 1`), `B` continuous on `M` with relatively compact image,
and `A x + B y ∈ M` for all `x, y ∈ M`. Then `A + B` has a fixed point in `M`.

Proof. For `y ∈ M`, the map `x ↦ A x + B y` is a contraction of the complete set `M`; let `T y`
be its fixed point. Then `‖T y - T y'‖ ≤ (1 - k)⁻¹ ‖B y - B y'‖`, so `T` is continuous on `M`
with totally bounded image. The closed convex hull `K` of `T '' M` is compact, convex, contained
in `M` and mapped into itself by `T`; Schauder's theorem gives a fixed point of `T`, which is a
fixed point of `A + B`.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology NNReal Uniformity

namespace KrasnoselskiiFixedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Krasnoselskii's fixed-point theorem.** -/
theorem krasnoselskii {M : Set E} (hne : M.Nonempty) (hclosed : IsClosed M) (hconv : Convex ℝ M)
    {A B : E → E} {k : ℝ≥0} (hk : k < 1) (hA : LipschitzOnWith k A M)
    (hBcont : ContinuousOn B M) (hBcompact : IsCompact (closure (B '' M)))
    (hmaps : ∀ x ∈ M, ∀ y ∈ M, A x + B y ∈ M) :
    ∃ x ∈ M, A x + B x = x := by
  have hk' : (k : ℝ) < 1 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := k.coe_nonneg
  have h1k : 0 < 1 - (k : ℝ) := by linarith
  -- Step 1: the partial fixed points
  have hex : ∀ y ∈ M, ∃ z, z ∈ M ∧ A z + B y = z := by
    intro y hy
    have hsf : MapsTo (fun x => A x + B y) M M := fun x hx => hmaps x hx y hy
    have hcontr : ContractingWith k (hsf.restrict (fun x => A x + B y) M M) := by
      refine ⟨hk, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      simp only [MapsTo.val_restrict_apply, Subtype.dist_eq, dist_add_right]
      exact hA.dist_le_mul a.1 a.2 b.1 b.2
    obtain ⟨z, hzM, hzfix, -, -⟩ := ContractingWith.exists_fixedPoint' hclosed.isComplete hsf hcontr
      hne.some_mem (edist_ne_top _ _)
    exact ⟨z, hzM, hzfix⟩
  choose! T hT using hex
  have hTM : ∀ y ∈ M, T y ∈ M := fun y hy => (hT y hy).1
  have hTfix : ∀ y ∈ M, A (T y) + B y = T y := fun y hy => (hT y hy).2
  -- Step 2: Lipschitz-type estimate
  have hest : ∀ y ∈ M, ∀ y' ∈ M, (1 - (k : ℝ)) * dist (T y) (T y') ≤ dist (B y) (B y') := by
    intro y hy y' hy'
    have e1 : T y - T y' = (A (T y) - A (T y')) + (B y - B y') := by
      conv_lhs => rw [← hTfix y hy, ← hTfix y' hy']
      abel
    have e2 : dist (T y) (T y') ≤ k * dist (T y) (T y') + dist (B y) (B y') := by
      calc dist (T y) (T y') = ‖(A (T y) - A (T y')) + (B y - B y')‖ := by
            rw [dist_eq_norm, e1]
        _ ≤ ‖A (T y) - A (T y')‖ + ‖B y - B y'‖ := norm_add_le _ _
        _ ≤ k * dist (T y) (T y') + dist (B y) (B y') := by
          rw [← dist_eq_norm, ← dist_eq_norm]
          exact add_le_add (hA.dist_le_mul _ (hTM y hy) _ (hTM y' hy')) le_rfl
    linarith
  -- Step 3: continuity of `T`
  have hTcont : ContinuousOn T M := by
    rw [Metric.continuousOn_iff]
    intro y hy ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousOn_iff.mp hBcont y hy ((1 - k) * ε) (mul_pos h1k hε)
    refine ⟨δ, hδ, fun y' hy' hd => ?_⟩
    have h := hest y' hy' y hy
    have := hδ' y' hy' hd
    nlinarith
  -- Step 4: `T '' M` is totally bounded
  have hBtb : TotallyBounded (B '' M) := hBcompact.totallyBounded.subset subset_closure
  have hTtb : TotallyBounded (T '' M) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    have hd : {p : E × E | dist p.1 p.2 < (1 - k) * ε} ∈ 𝓤 E :=
      Metric.dist_mem_uniformity (mul_pos h1k hε)
    obtain ⟨t, htB, htfin, hcov⟩ := totallyBounded_iff_subset.mp hBtb _ hd
    obtain ⟨u, huM, hufin, hut⟩ := (Set.exists_subset_image_finite_and (f := B) (s := M)
      (p := fun t' => B '' M ⊆ ⋃ y ∈ t', {x | dist x y < (1 - k) * ε})).mp
      ⟨t, htB, htfin, hcov⟩
    refine ⟨T '' u, hufin.image _, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hmem := hut ⟨y, hy, rfl⟩
    simp only [mem_iUnion, mem_image, exists_prop, mem_ofPred_eq] at hmem
    obtain ⟨_, ⟨yi, hyi, rfl⟩, hball⟩ := hmem
    simp only [mem_iUnion, mem_image, exists_prop]
    refine ⟨T yi, ⟨yi, hyi, rfl⟩, ?_⟩
    rw [mem_ball]
    have h := hest y hy yi (huM hyi)
    nlinarith
  -- Step 5: the compact convex set `K`
  set K : Set E := closure (convexHull ℝ (T '' M)) with hK
  have hKc : IsCompact K :=
    hTtb.convexHull.closure.isCompact_of_isClosed isClosed_closure
  have hKconv : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hTsubM : T '' M ⊆ M := by
    rintro _ ⟨y, hy, rfl⟩; exact hTM y hy
  have hKM : K ⊆ M := closure_minimal (convexHull_min hTsubM hconv) hclosed
  have hKne : K.Nonempty :=
    ⟨T hne.some, subset_closure (subset_convexHull ℝ _ ⟨hne.some, hne.some_mem, rfl⟩)⟩
  have hKmaps : ∀ x ∈ K, T x ∈ K := fun x hx =>
    subset_closure (subset_convexHull ℝ _ ⟨x, hKM hx, rfl⟩)
  obtain ⟨x, hxK, hxfix⟩ := SchauderFixedPoint.schauder_fixed_point hKne hKc hKconv
    (hTcont.mono hKM) hKmaps
  refine ⟨x, hKM hxK, ?_⟩
  have := hTfix x (hKM hxK)
  rwa [hxfix] at this

end KrasnoselskiiFixedPoint

end
