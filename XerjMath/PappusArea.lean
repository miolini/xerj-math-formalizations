/-
Pappus's area theorem (c. 340 AD, *Collection*, Book IV, Prop. 1):
Given any triangle `ABC` and arbitrary parallelograms `ABDE` and `ACFG` constructed on sides
`AB` and `AC`, let `H` be the intersection of lines `DE` and `FG`, and construct parallelogram
`BCML` on side `BC` with side vector `A - H` (`HA`). Then:
1. Signed area form: `signedArea (C - B) (A - H) = signedArea (B - A) (E - A) + signedArea (G - A) (C - A)`.
2. Unsigned area form: when `ABDE` and `ACFG` have consistent exterior orientation
   (`0 ≤ signedArea (B - A) (E - A) * signedArea (G - A) (C - A)`),
   `parallelogramArea (C - B) (A - H) = parallelogramArea (B - A) (E - A) + parallelogramArea (C - A) (G - A)`.
3. Existence & uniqueness of the intersection `H` for any non-collinear triangle `ABC`.
4. Specialization recovering the Pythagorean theorem (`dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2`).
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace PappusArea

/-- Signed area (2D determinant) of the parallelogram spanned by two vectors in `ℝ²`. -/
def signedArea (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Unsigned area of the parallelogram spanned by two vectors in `ℝ²`. -/
def parallelogramArea (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |signedArea u v|

private lemma mem_affineSpan_pair_iff {p q x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∃ r : ℝ, AffineMap.lineMap p q r = x := by
  constructor
  · intro hx
    have hsub : affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ≤
        AffineSubspace.mk' p (Submodule.span ℝ {q - p}) := by
      rw [affineSpan_le]
      rintro y (hy | hy)
      · rw [hy]; exact AffineSubspace.self_mem_mk' p _
      · rw [Set.mem_singleton_iff] at hy
        rw [hy, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
        exact Submodule.subset_span (Set.mem_singleton _)
    have hx' := hsub hx
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hx'
    obtain ⟨r, hr⟩ := hx'
    refine ⟨r, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z i) hr
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul] at hi ⊢
    linarith
  · rintro ⟨r, rfl⟩
    exact AffineMap.lineMap_mem r
      (subset_affineSpan ℝ _ (Set.mem_insert p _))
      (subset_affineSpan ℝ _ (Set.mem_insert_of_mem p (Set.mem_singleton q)))

/-- **Pappus's area theorem (signed form, parametric lines)**:
for any triangle `A B C` and parallelograms `ABDE` (with `D = B + u`, `E = A + u`) and
`ACFG` (with `F = C + v`, `G = A + v`), if `H` lies on both line `DE` (`H = E + s • (B - A)`)
and line `FG` (`H = G + t • (C - A)`), then the signed area of the parallelogram on `BC` with
side vector `A - H` equals the sum of the signed areas of `ABDE` and `ACFG`. -/
theorem pappus_area_signed_param {A B C u v H : EuclideanSpace ℝ (Fin 2)} {s t : ℝ}
    (hDE : H = A + u + s • (B - A))
    (hFG : H = A + v + t • (C - A)) :
    signedArea (C - B) (A - H) = signedArea (B - A) u + signedArea v (C - A) := by
  have h1 : signedArea (B - A) (H - A) = signedArea (B - A) u := by
    rw [hDE]
    unfold signedArea
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h2 : signedArea (H - A) (C - A) = signedArea v (C - A) := by
    rw [hFG]
    unfold signedArea
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h3 : signedArea (C - B) (A - H) =
      signedArea (B - A) (H - A) + signedArea (H - A) (C - A) := by
    unfold signedArea
    simp only [PiLp.sub_apply]
    ring
  rw [h3, h1, h2]

/-- **Pappus's area theorem (signed form, affine lines)**:
given triangle `A B C`, parallelograms `ABDE` (`D = B + (E - A)`) and `ACFG`
(`F = C + (G - A)`), and any point `H` lying in `affineSpan ℝ {D, E} ∩ affineSpan ℝ {F, G}`,
`signedArea (C - B) (A - H) = signedArea (B - A) (E - A) + signedArea (G - A) (C - A)`. -/
theorem pappus_area_signed {A B C D E F G H : EuclideanSpace ℝ (Fin 2)}
    (hD : D = B + (E - A)) (hF : F = C + (G - A))
    (hH_DE : H ∈ affineSpan ℝ ({D, E} : Set (EuclideanSpace ℝ (Fin 2))))
    (hH_FG : H ∈ affineSpan ℝ ({F, G} : Set (EuclideanSpace ℝ (Fin 2)))) :
    signedArea (C - B) (A - H) =
      signedArea (B - A) (E - A) + signedArea (G - A) (C - A) := by
  rw [mem_affineSpan_pair_iff] at hH_DE hH_FG
  obtain ⟨r₁, hr₁⟩ := hH_DE
  obtain ⟨r₂, hr₂⟩ := hH_FG
  have hDE : H = A + (E - A) + (1 - r₁) • (B - A) := by
    rw [← hr₁, AffineMap.lineMap_apply_module, hD]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hFG : H = A + (G - A) + (1 - r₂) • (C - A) := by
    rw [← hr₂, AffineMap.lineMap_apply_module, hF]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  exact pappus_area_signed_param hDE hFG

/-- **Pappus's area theorem (unsigned area form)**:
when the parallelograms `ABDE` and `ACFG` are consistently oriented (e.g. both exterior to
triangle `ABC`, so `0 ≤ signedArea (B - A) (E - A) * signedArea (G - A) (C - A)`), the area
of the parallelogram `BCML` on `BC` with side vector `A - H` equals the sum of the areas of
`ABDE` and `ACFG`. -/
theorem pappus_area_unsigned {A B C D E F G H : EuclideanSpace ℝ (Fin 2)}
    (hD : D = B + (E - A)) (hF : F = C + (G - A))
    (hH_DE : H ∈ affineSpan ℝ ({D, E} : Set (EuclideanSpace ℝ (Fin 2))))
    (hH_FG : H ∈ affineSpan ℝ ({F, G} : Set (EuclideanSpace ℝ (Fin 2))))
    (horient : 0 ≤ signedArea (B - A) (E - A) * signedArea (G - A) (C - A)) :
    parallelogramArea (C - B) (A - H) =
      parallelogramArea (B - A) (E - A) + parallelogramArea (C - A) (G - A) := by
  have hs := pappus_area_signed hD hF hH_DE hH_FG
  have hflip : parallelogramArea (C - A) (G - A) = |signedArea (G - A) (C - A)| := by
    unfold parallelogramArea signedArea
    rw [← abs_neg]
    congr 1
    ring
  rw [parallelogramArea, parallelogramArea, hflip, hs]
  set x := signedArea (B - A) (E - A)
  set y := signedArea (G - A) (C - A)
  rcases le_or_gt 0 x with hx | hx
  · rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg (add_nonneg hx hy), abs_of_nonneg hx, abs_of_nonneg hy]
    · have hx0 : x = 0 := by nlinarith
      simp [hx0]
  · rcases le_or_gt 0 y with hy | hy
    · have hy0 : y = 0 := by nlinarith
      simp [hy0]
    · rw [abs_of_neg (add_neg hx hy), abs_of_neg hx, abs_of_neg hy]; ring

/-- **Existence and uniqueness of the intersection `H`** of lines `DE` and `FG` for any
non-collinear triangle `A B C` (`signedArea (B - A) (C - A) ≠ 0`). -/
theorem existsUnique_pappus_intersection {A B C D E F G : EuclideanSpace ℝ (Fin 2)}
    (hD : D = B + (E - A)) (hF : F = C + (G - A))
    (hnc : signedArea (B - A) (C - A) ≠ 0) :
    ∃! H : EuclideanSpace ℝ (Fin 2),
      H ∈ affineSpan ℝ ({D, E} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      H ∈ affineSpan ℝ ({F, G} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let s : ℝ := signedArea (G - E) (C - A) / signedArea (B - A) (C - A)
  let t : ℝ := signedArea (G - E) (B - A) / signedArea (B - A) (C - A)
  let H₀ : EuclideanSpace ℝ (Fin 2) := E + s • (B - A)
  have hH₀_eq : H₀ = G + t • (C - A) := by
    ext i
    dsimp only [H₀, s, t]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      field_simp [hnc]
      unfold signedArea; simp only [PiLp.sub_apply]; ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      field_simp [hnc]
      unfold signedArea; simp only [PiLp.sub_apply]; ring
  have hmem_DE : H₀ ∈ affineSpan ℝ ({D, E} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [mem_affineSpan_pair_iff]
    refine ⟨1 - s, ?_⟩
    rw [AffineMap.lineMap_apply_module, hD]
    ext i
    simp only [H₀, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hmem_FG : H₀ ∈ affineSpan ℝ ({F, G} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [mem_affineSpan_pair_iff]
    refine ⟨1 - t, ?_⟩
    rw [AffineMap.lineMap_apply_module, hF, hH₀_eq]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨H₀, ⟨hmem_DE, hmem_FG⟩, fun H ⟨hDE, hFG⟩ => ?_⟩
  rw [mem_affineSpan_pair_iff] at hDE hFG
  obtain ⟨r₁, hr₁⟩ := hDE
  obtain ⟨r₂, hr₂⟩ := hFG
  have h1 : H = E + (1 - r₁) • (B - A) := by
    rw [← hr₁, AffineMap.lineMap_apply_module, hD]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : H = G + (1 - r₂) • (C - A) := by
    rw [← hr₂, AffineMap.lineMap_apply_module, hF]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have heq : (1 - r₁) • (B - A) - (1 - r₂) • (C - A) = G - E := by
    have hdiff : E + (1 - r₁) • (B - A) = G + (1 - r₂) • (C - A) := h1.symm.trans h2
    ext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x i) hdiff
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hs_eq : 1 - r₁ = s := by
    dsimp only [s]
    apply (eq_div_iff hnc).mpr
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) heq
    have h1' := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) heq
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1'
    unfold signedArea
    simp only [PiLp.sub_apply]
    linear_combination ((C 1 - A 1) * h0 - (C 0 - A 0) * h1')
  rw [h1, hs_eq]

/-- **Pythagorean theorem as a corollary of Pappus's area theorem**:
for any right triangle `A B C` in `ℝ²` with right angle at `A` (`inner ℝ (B - A) (C - A) = 0`),
constructing squares on sides `AB` and `AC` and applying `pappus_area_unsigned` yields
`dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2`. -/
theorem pythagorean_of_pappus_area {A B C : EuclideanSpace ℝ (Fin 2)}
    (hright : inner ℝ (B - A) (C - A) = 0) :
    dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2 := by
  let rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x => WithLp.toLp 2 ![-x 1, x 0]
  have hrot_det : ∀ x : EuclideanSpace ℝ (Fin 2), signedArea x (rot90 x) = ‖x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    unfold signedArea
    simp only [rot90, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change x 0 * x 0 - x 1 * (-x 1) = x 0 ^ 2 + x 1 ^ 2
    ring
  let u : EuclideanSpace ℝ (Fin 2) := -(rot90 (B - A))
  let v : EuclideanSpace ℝ (Fin 2) := rot90 (C - A)
  let D : EuclideanSpace ℝ (Fin 2) := B + u
  let E : EuclideanSpace ℝ (Fin 2) := A + u
  let F : EuclideanSpace ℝ (Fin 2) := C + v
  let G : EuclideanSpace ℝ (Fin 2) := A + v
  let H : EuclideanSpace ℝ (Fin 2) := A + u + v
  -- Notice: inner (B - A) (C - A) = 0 means v is parallel to B - A and u is parallel to C - A!
  by_cases hBA : B = A
  · subst hBA; simp [dist_self]
  · by_cases hCA : C = A
    · subst hCA; simp [dist_self, dist_comm]
    · have hnormB : 0 < ‖B - A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hBA))
      have hnormC : 0 < ‖C - A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hCA))
      have hinner : (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hright
        simp only [Fin.sum_univ_two, PiLp.sub_apply, star_trivial] at hright
        linarith
      -- Express v = s • (B - A) and u = t • (C - A)
      let s : ℝ := -signedArea (B - A) (C - A) / ‖B - A‖ ^ 2
      let t : ℝ := -signedArea (B - A) (C - A) / ‖C - A‖ ^ 2
      have hv_eq : v = s • (B - A) := by
        have hnB : ‖B - A‖ ^ 2 = (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
        ext i
        dsimp only [v, rot90, s]
        fin_cases i
        · change -(C 1 - A 1) = -signedArea (B - A) (C - A) / ‖B - A‖ ^ 2 * (B 0 - A 0)
          rw [hnB]; field_simp [hnB ▸ ne_of_gt hnormB]
          unfold signedArea; simp only [PiLp.sub_apply]
          linear_combination -(B 1 - A 1) * hinner
        · change (C 0 - A 0) = -signedArea (B - A) (C - A) / ‖B - A‖ ^ 2 * (B 1 - A 1)
          rw [hnB]; field_simp [hnB ▸ ne_of_gt hnormB]
          unfold signedArea; simp only [PiLp.sub_apply]
          linear_combination (B 0 - A 0) * hinner
      have hu_eq : u = t • (C - A) := by
        have hnC : ‖C - A‖ ^ 2 = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
        ext i
        dsimp only [u, rot90, t]
        fin_cases i
        · change -(-(B 1 - A 1)) = -signedArea (B - A) (C - A) / ‖C - A‖ ^ 2 * (C 0 - A 0)
          rw [hnC]; field_simp [hnC ▸ ne_of_gt hnormC]
          unfold signedArea; simp only [PiLp.sub_apply]
          linear_combination (C 1 - A 1) * hinner
        · change -(B 0 - A 0) = -signedArea (B - A) (C - A) / ‖C - A‖ ^ 2 * (C 1 - A 1)
          rw [hnC]; field_simp [hnC ▸ ne_of_gt hnormC]
          unfold signedArea; simp only [PiLp.sub_apply]
          linear_combination -(C 0 - A 0) * hinner
      have hH_DE : H ∈ affineSpan ℝ ({D, E} : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [mem_affineSpan_pair_iff]
        refine ⟨1 - s, ?_⟩
        rw [AffineMap.lineMap_apply_module]
        dsimp only [H, D, E]; rw [hv_eq]
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hH_FG : H ∈ affineSpan ℝ ({F, G} : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [mem_affineSpan_pair_iff]
        refine ⟨1 - t, ?_⟩
        rw [AffineMap.lineMap_apply_module]
        dsimp only [H, F, G]; rw [hu_eq]
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hs_u : signedArea (B - A) (E - A) = -(‖B - A‖ ^ 2) := by
        have : E - A = u := by dsimp only [E]; abel
        rw [this]; dsimp only [u]
        have := hrot_det (B - A)
        unfold signedArea at this ⊢
        simp only [PiLp.neg_apply]
        linarith
      have hs_v : signedArea (G - A) (C - A) = -(‖C - A‖ ^ 2) := by
        have : G - A = v := by dsimp only [G]; abel
        rw [this]; dsimp only [v]
        have := hrot_det (C - A)
        unfold signedArea at this ⊢
        linarith
      have horient : 0 ≤ signedArea (B - A) (E - A) * signedArea (G - A) (C - A) := by
        rw [hs_u, hs_v]; nlinarith
      have hpappus := pappus_area_unsigned (A := A) (B := B) (C := C) (D := D) (E := E)
        (F := F) (G := G) (H := H) (by dsimp only [D, E]; abel) (by dsimp only [F, G]; abel)
        hH_DE hH_FG horient
      have hAH : A - H = -(rot90 (C - B)) := by
        ext i
        dsimp only [H, u, v, rot90]
        fin_cases i
        · change A 0 - (A 0 + -(-(B 1 - A 1)) + -(C 1 - A 1)) = -(-(C 1 - B 1)); ring
        · change A 1 - (A 1 + -(B 0 - A 0) + (C 0 - A 0)) = -(C 0 - B 0); ring
      have hLHS : parallelogramArea (C - B) (A - H) = dist B C ^ 2 := by
        rw [hAH, parallelogramArea, dist_comm, dist_eq_norm]
        have := hrot_det (C - B)
        have hneg : signedArea (C - B) (-rot90 (C - B)) = -(‖C - B‖ ^ 2) := by
          unfold signedArea at this ⊢; simp only [PiLp.neg_apply]; linarith
        rw [hneg, abs_neg, abs_of_nonneg (sq_nonneg _)]
      have hRHS1 : parallelogramArea (B - A) (E - A) = dist A B ^ 2 := by
        rw [parallelogramArea, hs_u, abs_neg, abs_of_nonneg (sq_nonneg _), dist_comm, dist_eq_norm]
      have hRHS2 : parallelogramArea (C - A) (G - A) = dist A C ^ 2 := by
        have hflip : signedArea (C - A) (G - A) = ‖C - A‖ ^ 2 := by
          unfold signedArea at hs_v ⊢; linarith
        rw [parallelogramArea, hflip, abs_of_nonneg (sq_nonneg _), dist_comm, dist_eq_norm]
      rw [hLHS, hRHS1, hRHS2] at hpappus
      exact hpappus

end PappusArea

end
