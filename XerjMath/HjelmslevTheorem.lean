module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

namespace HjelmslevTheorem

/-- The affine line `{p₀ + t • v | t ∈ ℝ}` in a real normed space. -/
def line {E : Type*} [AddCommGroup E] [Module ℝ E] (p₀ v : E) : Set E :=
  {p | ∃ t : ℝ, p = p₀ + t • v}

/-- Along any line `p₀ + t • v`, the midpoint map `P ↦ midpoint ℝ P (f P)` for a bijective
isometry `f : E ≃ᵢ E` is affine-linear in `t`:
`midpoint ℝ (p₀ + t • v) (f (p₀ + t • v)) = midpoint ℝ p₀ (f p₀) + t • w`
where `w = (1 / 2 : ℝ) • (v + f.toRealLinearIsometryEquiv v)`. -/
theorem midpoint_along_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E ≃ᵢ E) (p₀ v : E) (t : ℝ) :
    midpoint ℝ (p₀ + t • v) (f (p₀ + t • v)) =
      midpoint ℝ p₀ (f p₀) + t • ((1 / 2 : ℝ) • (v + f.toRealLinearIsometryEquiv v)) := by
  let T := f.toRealLinearIsometryEquiv
  have hf : ∀ x : E, f x = f 0 + T x := fun x => by
    have h := f.toRealLinearIsometryEquiv_apply x
    change T x = f x - f 0 at h
    exact eq_add_of_sub_eq' h.symm
  rw [hf (p₀ + t • v), hf p₀, map_add, map_smul]
  simp only [midpoint_eq_smul_add, invOf_eq_inv, one_div]
  rw [smul_add, smul_add, smul_add, smul_add, smul_smul, smul_smul]
  module

/-- **Hjelmslev's theorem (collinearity)**: for any bijective isometry `f : E ≃ᵢ E` on a real
normed space and any line `L = line p₀ v`, the set of midpoints `{midpoint ℝ P (f P) | P ∈ L}`
is collinear. -/
theorem hjelmslev_collinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E ≃ᵢ E) (p₀ v : E) :
    Collinear ℝ {m : E | ∃ P ∈ line p₀ v, m = midpoint ℝ P (f P)} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨midpoint ℝ p₀ (f p₀), (1 / 2 : ℝ) • (v + f.toRealLinearIsometryEquiv v), ?_⟩
  rintro m ⟨P, ⟨t, rfl⟩, rfl⟩
  refine ⟨t, ?_⟩
  rw [midpoint_along_line, vadd_eq_add, add_comm]

/-- **Hjelmslev's theorem (dichotomy and constant stretch ratio)**: for any bijective isometry
`f : E ≃ᵢ E` and any line `L = line p₀ v` with `v ≠ 0`, the image `{midpoint ℝ P (f P) | P ∈ L}`
is either the singleton `{midpoint ℝ p₀ (f p₀)}` or a full line `line (midpoint ℝ p₀ (f p₀)) w`
with `w ≠ 0`, and in the latter case `P ↦ midpoint ℝ P (f P)` scales distances along `L` by a
constant positive ratio `r = ‖w‖ / ‖v‖`. -/
theorem hjelmslev_dichotomy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E ≃ᵢ E) (p₀ v : E) (hv : v ≠ 0) :
    ({m : E | ∃ P ∈ line p₀ v, m = midpoint ℝ P (f P)} = {midpoint ℝ p₀ (f p₀)}) ∨
      (∃ w : E, w ≠ 0 ∧
        {m : E | ∃ P ∈ line p₀ v, m = midpoint ℝ P (f P)} = line (midpoint ℝ p₀ (f p₀)) w ∧
        ∃ r : ℝ, 0 < r ∧ ∀ P₁ ∈ line p₀ v, ∀ P₂ ∈ line p₀ v,
          dist (midpoint ℝ P₁ (f P₁)) (midpoint ℝ P₂ (f P₂)) = r * dist P₁ P₂) := by
  set w : E := (1 / 2 : ℝ) • (v + f.toRealLinearIsometryEquiv v)
  by_cases hw : w = 0
  · left
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, ⟨t, rfl⟩, rfl⟩
      rw [midpoint_along_line]
      change midpoint ℝ p₀ (f p₀) + t • w = midpoint ℝ p₀ (f p₀)
      rw [hw, smul_zero, add_zero]
    · rintro rfl
      exact ⟨p₀, ⟨0, by simp⟩, rfl⟩
  · right
    refine ⟨w, hw, ?_, ‖w‖ / ‖v‖, div_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hv), ?_⟩
    · ext m
      simp only [Set.mem_ofPred_eq, line]
      constructor
      · rintro ⟨P, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, midpoint_along_line f p₀ v t⟩
      · rintro ⟨t, rfl⟩
        exact ⟨p₀ + t • v, ⟨t, rfl⟩, (midpoint_along_line f p₀ v t).symm⟩
    · rintro P₁ ⟨t₁, rfl⟩ P₂ ⟨t₂, rfl⟩
      rw [midpoint_along_line, midpoint_along_line]
      have h_dist1 :
          dist (midpoint ℝ p₀ (f p₀) + t₁ • w) (midpoint ℝ p₀ (f p₀) + t₂ • w) =
            |t₁ - t₂| * ‖w‖ := by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have h_dist2 : dist (p₀ + t₁ • v) (p₀ + t₂ • v) = |t₁ - t₂| * ‖v‖ := by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
      rw [h_dist1, h_dist2]
      have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      field_simp

/-- **Hjelmslev's theorem in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`)**: specialized form for planar
Euclidean isometries. -/
theorem hjelmslev_euclidean2
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (p₀ v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) :
    Collinear ℝ {m : EuclideanSpace ℝ (Fin 2) |
      ∃ P ∈ line p₀ v, m = midpoint ℝ P (f P)} ∧
    (({m : EuclideanSpace ℝ (Fin 2) |
        ∃ P ∈ line p₀ v, m = midpoint ℝ P (f P)} = {midpoint ℝ p₀ (f p₀)}) ∨
      (∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧
        {m : EuclideanSpace ℝ (Fin 2) |
          ∃ P ∈ line p₀ v, m = midpoint ℝ P (f P)} = line (midpoint ℝ p₀ (f p₀)) w ∧
        ∃ r : ℝ, 0 < r ∧ ∀ P₁ ∈ line p₀ v, ∀ P₂ ∈ line p₀ v,
          dist (midpoint ℝ P₁ (f P₁)) (midpoint ℝ P₂ (f P₂)) = r * dist P₁ P₂)) :=
  ⟨hjelmslev_collinear f p₀ v, hjelmslev_dichotomy f p₀ v hv⟩

end HjelmslevTheorem
