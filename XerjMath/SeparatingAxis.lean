module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Separating Axis Theorem (Xerj Math Q6795830)

This file formalizes the Separating Axis Theorem (SAT) in Euclidean space:

1. **General Separating Axis Theorem (`separating_axis_compact`, `separating_axis_iff_proj_disjoint`,
   `separating_axis_convexHull`)**: Two nonempty compact convex sets (or convex hulls of finite
   point sets) `K, L ⊆ E` in a real Hilbert space are disjoint if and only if there exists a
   unit separating axis `v : E` (`‖v‖ = 1`) such that `∀ x ∈ K, ∀ y ∈ L, ⟪v, x⟫ < ⟪v, y⟫`
   (equivalently, their 1D projections `(inner ℝ v) '' K` and `(inner ℝ v) '' L` are disjoint).
2. **2D Polygon Edge-Normal SAT (`separating_axis_2d_hpolytope`)**: Two disjoint nonempty
   compact H-polytopes `P = {x | ∀ i, ⟪a i, x⟫ ≤ b i}` and `Q = {y | ∀ j, ⟪c j, y⟫ ≤ d j}`
   in `EuclideanSpace ℝ (Fin 2)` are separated by an outer normal `a i` of `P` or `-c j` of `Q`.
3. **3D Polyhedron Face-Normal & Edge-Cross-Product SAT (`separating_axis_3d_hpolytope`)**:
   Two disjoint nonempty compact H-polytopes `P` and `Q` in `EuclideanSpace ℝ (Fin 3)` are
   separated by a face normal `a i` of `P`, an outer normal `-c j` of `Q`, or a cross product
   `(a i₁ ×₃ a i₂) ×₃ (c j₁ ×₃ c j₂)` of an edge direction of `P` and an edge direction of `Q`
   (along with its negation).
-/

open Finset

public section

namespace SeparatingAxis

/-! ### Part 1: General Separating Axis Theorem in Hilbert / Euclidean Space -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **General Separating Axis Theorem (forward direction)**:
If `K, L ⊆ E` are disjoint nonempty compact convex sets in a real Hilbert space, then there
exists a unit vector `v : E` (`‖v‖ = 1`) strictly separating `K` and `L`:
`∀ x ∈ K, ∀ y ∈ L, inner ℝ v x < inner ℝ v y` (in fact, uniformly separated by `‖p - q‖ > 0`). -/
theorem separating_axis_compact {K L : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    (hL_comp : IsCompact L) (hL_conv : Convex ℝ L) (hL_ne : L.Nonempty)
    (hdisj : Disjoint K L) :
    ∃ v : E, ‖v‖ = 1 ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∀ y ∈ L, inner ℝ v x + δ ≤ inner ℝ v y := by
  let D : Set E := {z | ∃ y ∈ L, ∃ x ∈ K, z = y - x}
  have hD_eq : D = {z | ∃ y ∈ L, ∃ x ∈ K, y - x = z} := by
    ext z; simp only [D, Set.mem_ofPred_eq]; constructor <;> rintro ⟨y, hy, x, hx, h⟩ <;> exact ⟨y, hy, x, hx, h.symm⟩
  have hD_comp : IsCompact D := by
    have himg : D = (fun p : E × E => p.1 - p.2) '' (L ×ˢ K) := by
      ext z
      simp only [D, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
      constructor
      · rintro ⟨y, hy, x, hx, rfl⟩; exact ⟨y, x, ⟨hy, hx⟩, rfl⟩
      · rintro ⟨y, x, ⟨hy, hx⟩, rfl⟩; exact ⟨y, hy, x, hx, rfl⟩
    rw [himg]
    exact (hL_comp.prod hK_comp).image (continuous_fst.sub continuous_snd)
  have hD_conv : Convex ℝ D := by
    rintro _ ⟨y₁, hy₁, x₁, hx₁, rfl⟩ _ ⟨y₂, hy₂, x₂, hx₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, hL_conv hy₁ hy₂ ha hb hab, a • x₁ + b • x₂, hK_conv hx₁ hx₂ ha hb hab, ?_⟩
    simp only [smul_sub, add_sub_add_comm]
  have hD_ne : D.Nonempty := by
    obtain ⟨x, hx⟩ := hK_ne
    obtain ⟨y, hy⟩ := hL_ne
    exact ⟨y - x, y, hy, x, hx, rfl⟩
  have h0_not : (0 : E) ∉ D := by
    rintro ⟨y, hy, x, hx, h0⟩
    have heq : x = y := (sub_eq_zero.mp h0.symm).symm
    exact Set.disjoint_left.mp hdisj hx (heq ▸ hy)
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hD_ne hD_comp.isClosed.isComplete hD_conv (0 : E)
  have hz₀_ne : z₀ ≠ 0 := fun h => h0_not (h ▸ hz₀_mem)
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
  have hbdd : BddBelow (Set.range fun w : D => ‖(0 : E) - (w : E)‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have hmin : ∀ z ∈ D, ‖z₀‖ ≤ ‖z‖ := by
    intro z hz
    have := hz₀_min ▸ ciInf_le hbdd ⟨z, hz⟩
    simpa using this
  -- Variational inequality: `∀ z ∈ D, ‖z₀‖ ^ 2 ≤ inner ℝ z₀ z`
  have hvar : ∀ z ∈ D, ‖z₀‖ ^ 2 ≤ inner ℝ z₀ z := by
    intro z hz
    by_contra hlt
    push Not at hlt
    have hdiff_ne : ‖z - z₀‖ ^ 2 ≠ 0 := by
      intro h0
      have : z - z₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      have hz_eq : z = z₀ := sub_eq_zero.mp this
      rw [hz_eq, real_inner_self_eq_norm_sq] at hlt
      exact (lt_irrefl _) hlt
    have hdiff_pos : 0 < ‖z - z₀‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) hdiff_ne.symm
    have hnum_pos : 0 < ‖z₀‖ ^ 2 - inner ℝ z₀ z := by linarith
    set t : ℝ := min 1 ((‖z₀‖ ^ 2 - inner ℝ z₀ z) / ‖z - z₀‖ ^ 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hnum_pos hdiff_pos)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have hmem : (1 - t) • z₀ + t • z ∈ D := hD_conv hz₀_mem hz (by linarith) ht_pos.le (by ring)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hmin _ hmem) 2
    have heq : (1 - t) • z₀ + t • z = z₀ + t • (z - z₀) := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    rw [heq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
      mul_pow, inner_smul_right] at hsq
    have hinner_eq : inner ℝ z₀ (z - z₀) = -(‖z₀‖ ^ 2 - inner ℝ z₀ z) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    rw [hinner_eq] at hsq
    have ht_le_ratio : t ≤ (‖z₀‖ ^ 2 - inner ℝ z₀ z) / ‖z - z₀‖ ^ 2 := min_le_right _ _
    have ht_mul : t * ‖z - z₀‖ ^ 2 ≤ ‖z₀‖ ^ 2 - inner ℝ z₀ z := (le_div_iff₀ hdiff_pos).mp ht_le_ratio
    nlinarith
  refine ⟨‖z₀‖⁻¹ • z₀, ?_, ‖z₀‖, hz₀_pos, fun x hx y hy => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz₀_pos.ne']
  · have h1 := hvar (y - x) ⟨y, hy, x, hx, rfl⟩
    rw [inner_sub_right] at h1
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real]
    have h2 : inner ℝ z₀ x + ‖z₀‖ ^ 2 ≤ inner ℝ z₀ y := by linarith
    have h3 : ‖z₀‖⁻¹ * (inner ℝ z₀ x + ‖z₀‖ ^ 2) ≤ ‖z₀‖⁻¹ * inner ℝ z₀ y :=
      mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hz₀_pos.le)
    have h4 : ‖z₀‖⁻¹ * ‖z₀‖ ^ 2 = ‖z₀‖ := by field_simp [hz₀_pos.ne']
    rw [mul_add, h4] at h3
    exact h3

/-- **Separating Axis Theorem (projection equivalence)**:
Two nonempty compact convex sets `K, L ⊆ E` are disjoint if and only if there exists a unit
axis `v : E` such that the projections `(inner ℝ v) '' K` and `(inner ℝ v) '' L` are disjoint. -/
theorem separating_axis_iff_proj_disjoint {K L : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    (hL_comp : IsCompact L) (hL_conv : Convex ℝ L) (hL_ne : L.Nonempty) :
    Disjoint K L ↔ ∃ v : E, ‖v‖ = 1 ∧ Disjoint ((inner ℝ v) '' K) ((inner ℝ v) '' L) := by
  constructor
  · intro hdisj
    obtain ⟨v, hv, δ, hδ, hsep⟩ :=
      separating_axis_compact hK_comp hK_conv hK_ne hL_comp hL_conv hL_ne hdisj
    refine ⟨v, hv, Set.disjoint_left.mpr fun t ⟨x, hx, htx⟩ ⟨y, hy, hty⟩ => ?_⟩
    have := hsep x hx y hy
    linarith
  · rintro ⟨v, _, hdisj⟩
    refine Set.disjoint_left.mpr fun x hxK hxL => ?_
    exact Set.disjoint_left.mp hdisj ⟨x, hxK, rfl⟩ ⟨x, hxL, rfl⟩

/-- **Separating Axis Theorem for convex hulls of finite point sets (polytopes)**:
For nonempty finite point sets `P, Q : Finset E`, `convexHull ℝ (P : Set E)` and
`convexHull ℝ (Q : Set E)` are disjoint if and only if there exists a unit vector `v : E`
separating all vertices of `P` from all vertices of `Q`. -/
theorem separating_axis_convexHull [FiniteDimensional ℝ E] {P Q : Finset E}
    (hP : P.Nonempty) (hQ : Q.Nonempty) :
    Disjoint (convexHull ℝ (P : Set E)) (convexHull ℝ (Q : Set E)) ↔
      ∃ v : E, ‖v‖ = 1 ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ p ∈ P, ∀ q ∈ Q, inner ℝ v p + δ ≤ inner ℝ v q := by
  constructor
  · intro hdisj
    have hP' : ((P : Set E)).Nonempty := Finset.coe_nonempty.mpr hP
    have hQ' : ((Q : Set E)).Nonempty := Finset.coe_nonempty.mpr hQ
    obtain ⟨v, hv, δ, hδ, hsep⟩ := separating_axis_compact
      (P.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _) hP'.convexHull
      (Q.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _) hQ'.convexHull
      hdisj
    exact ⟨v, hv, δ, hδ, fun p hp q hq =>
      hsep p (subset_convexHull ℝ _ hp) q (subset_convexHull ℝ _ hq)⟩
  · rintro ⟨v, _, δ, hδ, hsep⟩
    let M : ℝ := (P.image (fun p => inner ℝ v p)).max' (Finset.Nonempty.image hP _)
    have hP_le : ∀ p ∈ (P : Set E), inner ℝ v p ≤ M := fun p hp =>
      Finset.le_max' (P.image (fun p => inner ℝ v p)) _ (Finset.mem_image_of_mem _ hp)
    have hQ_ge : ∀ q ∈ (Q : Set E), M + δ ≤ inner ℝ v q := by
      intro q hq
      have hmax_mem : M ∈ P.image (fun p => inner ℝ v p) :=
        Finset.max'_mem (P.image (fun p => inner ℝ v p)) (Finset.Nonempty.image hP _)
      rcases Finset.mem_image.mp hmax_mem with ⟨p, hp, hpeq⟩
      rw [← hpeq]
      exact hsep p hp q hq
    have hK_le : ∀ x ∈ convexHull ℝ (P : Set E), inner ℝ v x ≤ M := by
      have hsub : (P : Set E) ⊆ {x : E | inner ℝ v x ≤ M} := hP_le
      have hconv : Convex ℝ {x : E | inner ℝ v x ≤ M} := by
        intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        simp only [Set.mem_ofPred_eq, inner_add_right, inner_smul_right] at hx₁ hx₂ ⊢
        have h1 : a * inner ℝ v x₁ ≤ a * M := mul_le_mul_of_nonneg_left hx₁ ha
        have h2 : b * inner ℝ v x₂ ≤ b * M := mul_le_mul_of_nonneg_left hx₂ hb
        linarith [show a * M + b * M = M by linear_combination M * hab]
      exact convexHull_min hsub hconv
    have hL_ge : ∀ y ∈ convexHull ℝ (Q : Set E), M + δ ≤ inner ℝ v y := by
      have hsub : (Q : Set E) ⊆ {y : E | M + δ ≤ inner ℝ v y} := hQ_ge
      have hconv : Convex ℝ {y : E | M + δ ≤ inner ℝ v y} := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        simp only [Set.mem_ofPred_eq, inner_add_right, inner_smul_right] at hy₁ hy₂ ⊢
        have h1 : a * (M + δ) ≤ a * inner ℝ v y₁ := mul_le_mul_of_nonneg_left hy₁ ha
        have h2 : b * (M + δ) ≤ b * inner ℝ v y₂ := mul_le_mul_of_nonneg_left hy₂ hb
        linarith [show a * (M + δ) + b * (M + δ) = M + δ by linear_combination (M + δ) * hab]
      exact convexHull_min hsub hconv
    refine Set.disjoint_left.mpr fun z hzK hzL => ?_
    have h1 := hK_le z hzK
    have h2 := hL_ge z hzL
    linarith

end General

/-! ### Part 2: Separating Axis Theorem for H-Polytopes in 2D and 3D -/

/-- A closed half-space intersection (H-polyhedron) `{x | ∀ i, ⟪a i, x⟫ ≤ b i}`. -/
def hPolyhedron {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (a : ι → E) (b : ι → ℝ) : Set E :=
  {x : E | ∀ i : ι, inner ℝ (a i) x ≤ b i}

lemma convex_hPolyhedron {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (a : ι → E) (b : ι → ℝ) : Convex ℝ (hPolyhedron a b) := by
  intro x hx y hy u v hu hv huv i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have h1 : inner ℝ (a i) x ≤ b i := hx i
  have h2 : inner ℝ (a i) y ≤ b i := hy i
  have h1' : u * inner ℝ (a i) x ≤ u * b i := mul_le_mul_of_nonneg_left h1 hu
  have h2' : v * inner ℝ (a i) y ≤ v * b i := mul_le_mul_of_nonneg_left h2 hv
  linarith [show u * b i + v * b i = b i by linear_combination b i * huv]

lemma isClosed_hPolyhedron {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (a : ι → E) (b : ι → ℝ) : IsClosed (hPolyhedron a b) := by
  have heq : hPolyhedron a b = ⋂ i : ι, {x : E | inner ℝ (a i) x ≤ b i} := by
    ext x; simp [hPolyhedron]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Farkas / normal-cone lemma for a compact H-polytope: if `v` achieves its maximum over
`P = hPolyhedron a b` at `p ∈ P`, then `v` is a nonnegative linear combination of the active
outer normals `{a i | inner ℝ (a i) p = b i}`. -/
private lemma mem_cone_active_normals {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → E} {b : ι → ℝ} {p v : E} (hp : p ∈ hPolyhedron a b)
    (hmax : ∀ x ∈ hPolyhedron a b, inner ℝ v x ≤ inner ℝ v p) :
    ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧
      (∀ i, inner ℝ (a i) p < b i → α i = 0) ∧
      v = ∑ i : ι, α i • a i := by
  let I : Finset ι := Finset.univ.filter fun i => inner ℝ (a i) p = b i
  let coneOf : Finset ι → Set E := fun J =>
    {w : E | ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ i ∉ J, α i = 0) ∧ w = ∑ i ∈ J, α i • a i}
  let C : Set E := coneOf I
  have hC_conv : Convex ℝ C := by
    rintro w₁ ⟨α₁, hα₁_nn, hα₁_supp, rfl⟩ w₂ ⟨α₂, hα₂_nn, hα₂_supp, rfl⟩ s t hs ht _
    refine ⟨fun i => s * α₁ i + t * α₂ i, fun i => add_nonneg (mul_nonneg hs (hα₁_nn i)) (mul_nonneg ht (hα₂_nn i)), fun i hi => ?_, ?_⟩
    · simp [hα₁_supp i hi, hα₂_supp i hi]
    · simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, add_smul]
  have hC_closed : IsClosed C := by
    have hcone_closed : ∀ J : Finset ι, LinearIndependent ℝ (fun j : J => a j.1) →
        IsClosed (coneOf J) := by
      intro J hli
      let T : (J → ℝ) →L[ℝ] E :=
        LinearMap.toContinuousLinearMap
          { toFun := fun α => ∑ j : J, α j • a j.1
            map_add' := fun α β => by simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun c α => by simp [Finset.smul_sum, smul_smul] }
      have hT_inj : Function.Injective T := by
        show Function.Injective T.toLinearMap
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro α hα
        have h0 : ∑ j : J, α j • a j.1 = 0 := hα
        ext j
        exact linearIndependent_iff'.mp hli Finset.univ α (by simpa using h0) j (Finset.mem_univ j)
      let e := (LinearEquiv.ofInjective T.toLinearMap hT_inj).toContinuousLinearEquiv.toHomeomorph
      have hclosed_range : IsClosed (Set.range T) := by
        change IsClosed (LinearMap.range T.toLinearMap : Set E)
        exact Submodule.isClosed_of_finiteDimensional _
      have heq_img : coneOf J = (Subtype.val : LinearMap.range T.toLinearMap → E) ''
          (e '' {α : J → ℝ | ∀ j : J, 0 ≤ α j}) := by
        ext w
        simp only [coneOf, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
        constructor
        · rintro ⟨α, hnn, _, rfl⟩
          refine ⟨T (fun j : J => α j.1), ⟨fun j : J => α j.1, rfl⟩,
            ⟨fun j : J => α j.1, fun j => hnn j.1, ?_⟩, ?_⟩
          · ext; rfl
          · exact Finset.sum_coe_sort J (fun i => α i • a i)
        · rintro ⟨_, _, ⟨α, hnn, hα⟩, rfl⟩
          refine ⟨fun i => if hi : i ∈ J then α ⟨i, hi⟩ else 0,
            fun i => by dsimp; split_ifs <;> [exact hnn _; exact le_rfl],
            fun i hi => by dsimp; simp [hi], ?_⟩
          have hval : T α = _ := congr_arg Subtype.val hα
          dsimp only at hval
          have hT_eq : T α = ∑ i ∈ J, (if hi : i ∈ J then α ⟨i, hi⟩ else 0) • a i := by
            show (∑ k : J, α k • a k.1) = _
            rw [← Finset.sum_coe_sort J (fun i => (if hi : i ∈ J then α ⟨i, hi⟩ else 0) • a i)]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [k.2]
          rw [← hval, hT_eq]
      rw [heq_img]
      have hpos_closed : IsClosed {α : J → ℝ | ∀ k : J, 0 ≤ α k} := by
        have : {α : J → ℝ | ∀ k : J, 0 ≤ α k} = ⋂ k : J, {α : J → ℝ | 0 ≤ α k} := by
          ext α; simp
        rw [this]
        exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
      have h1 : IsClosed (e '' {α : J → ℝ | ∀ k : J, 0 ≤ α k}) :=
        e.isClosed_image.mpr hpos_closed
      exact hclosed_range.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp h1
    -- Carathéodory for cones: `C = ⋃ K ∈ I.powerset.filter (LinearIndependent), coneOf K`
    classical
    have hC_eq_union : C = ⋃ K ∈ I.powerset.filter (fun K : Finset ι => LinearIndependent ℝ (fun k : {x : ι // x ∈ K} => a k.1)),
        coneOf K := by
      ext w
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hw
        let P : ℕ → Prop := fun k => ∃ J : Finset ι, J.card = k ∧ J ⊆ I ∧ w ∈ coneOf J
        have hexP : ∃ k, P k := ⟨I.card, I, rfl, Subset.rfl, hw⟩
        obtain ⟨J, hk₀, hJI, β, hβ_nn, hβ_supp, hβ_eq⟩ := Nat.find_spec hexP
        have hβ_pos : ∀ i ∈ J, 0 < β i := by
          intro i hi
          by_contra hle
          have hi0 : β i = 0 := le_antisymm (not_lt.mp hle) (hβ_nn i)
          have hcard_lt : (J.erase i).card < Nat.find hexP := by
            rw [← hk₀]; exact Finset.card_erase_lt_of_mem hi
          have hmem' : w ∈ coneOf (J.erase i) := by
            refine ⟨fun k => if k = i then 0 else β k,
              fun k => by dsimp; split_ifs <;> [exact le_rfl; exact hβ_nn k],
              fun k hk => by dsimp; split_ifs with hki; rfl; exact hβ_supp k (by
                intro hkJ; exact hk (Finset.mem_erase.mpr ⟨hki, hkJ⟩)), ?_⟩
            rw [hβ_eq, ← Finset.add_sum_erase J (fun k => β k • a k) hi, hi0, zero_smul, zero_add]
            refine Finset.sum_congr rfl fun k hk => ?_
            simp [(Finset.mem_erase.mp hk).1]
          exact Nat.find_min hexP hcard_lt ⟨J.erase i, rfl, (Finset.erase_subset _ _).trans hJI, hmem'⟩
        have hli : LinearIndependent ℝ (fun j : J => a j.1) := by
          rw [linearIndependent_iff']
          intro s δ hδ j hsj
          by_contra hj0
          -- Extend `δ` to `ι` supported on `s`
          let d : ι → ℝ := fun i => if hi : i ∈ J then if ⟨i, hi⟩ ∈ s then δ ⟨i, hi⟩ else 0 else 0
          have hd_sum : ∑ i ∈ J, d i • a i = 0 := by
            rw [← Finset.sum_coe_sort J (fun i => d i • a i)]
            have : (∑ j : J, d j.1 • a j.1) = ∑ j ∈ s, δ j • a j.1 := by
              rw [← Finset.sum_subset (Finset.subset_univ s)]
              · refine Finset.sum_congr rfl fun x hx => ?_
                simp [d, x.2, hx]
              · intro x _ hxs
                simp [d, x.2, hxs]
            rw [this]
            exact hδ
          -- Flip sign of `d` if needed so `∃ i ∈ J, 0 < d i`
          have hex_d : ∃ i ∈ J, d i ≠ 0 := ⟨j.1, j.2, by simp [d, j.2, hsj, hj0]⟩
          obtain ⟨i₀, hi₀J, hi₀_ne⟩ := hex_d
          let d' : ι → ℝ := if 0 < d i₀ then d else fun i => -d i
          have hd'_pos : ∃ i ∈ J, 0 < d' i := by
            refine ⟨i₀, hi₀J, ?_⟩
            dsimp [d']
            split_ifs with h
            · exact h
            · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hi₀_ne)
          have hd'_sum : ∑ i ∈ J, d' i • a i = 0 := by
            dsimp [d']
            split_ifs
            · exact hd_sum
            · simp only [neg_smul, Finset.sum_neg_distrib, hd_sum, neg_zero]
          let S_pos : Finset ι := J.filter fun i => 0 < d' i
          have hS_ne : S_pos.Nonempty := by
            obtain ⟨i, hiJ, hdi⟩ := hd'_pos
            exact ⟨i, Finset.mem_filter.mpr ⟨hiJ, hdi⟩⟩
          let ratios : Finset ℝ := S_pos.image fun i => β i / d' i
          set t : ℝ := ratios.min' (hS_ne.image _)
          obtain ⟨i_min, hi_min_mem, ht_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ratios (hS_ne.image _))
          have hi_min_J : i_min ∈ J := (Finset.mem_filter.mp hi_min_mem).1
          have hi_min_d : 0 < d' i_min := (Finset.mem_filter.mp hi_min_mem).2
          have ht_pos : 0 < t := by
            change 0 < ratios.min' (hS_ne.image _)
            rw [← ht_eq]
            exact div_pos (hβ_pos i_min hi_min_J) hi_min_d
          have ht_le : ∀ i ∈ J, 0 < d' i → t ≤ β i / d' i := fun i hiJ hdi =>
            Finset.min'_le ratios _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hiJ, hdi⟩))
          let β' : ι → ℝ := fun i => if i ∈ J then β i - t * d' i else 0
          have hβ'_nn : ∀ i, 0 ≤ β' i := by
            intro i
            dsimp [β']
            split_ifs with hiJ
            · by_cases hdi : 0 < d' i
              · have := (le_div_iff₀ hdi).mp (ht_le i hiJ hdi)
                linarith
              · push Not at hdi
                have : 0 ≤ β i := hβ_nn i
                have : t * d' i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hdi
                linarith
            · exact le_rfl
          have hβ'_min : β' i_min = 0 := by
            change (if i_min ∈ J then β i_min - t * d' i_min else 0) = 0
            simp only [hi_min_J, ↓reduceIte]
            have htd : t * d' i_min = β i_min := by
              rw [show t = β i_min / d' i_min from ht_eq.symm, div_mul_cancel₀ _ hi_min_d.ne']
            linarith
          have hβ'_eq : w = ∑ i ∈ J.erase i_min, β' i • a i := by
            have hsum_eq : ∑ i ∈ J, β' i • a i = w := by
              have h1 : ∀ i ∈ J, β' i • a i = β i • a i - (t * d' i) • a i := fun i hiJ => by
                dsimp [β']; simp [hiJ, sub_smul]
              rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← hβ_eq]
              have h2 : ∑ i ∈ J, (t * d' i) • a i = t • ∑ i ∈ J, d' i • a i := by
                simp_rw [Finset.smul_sum, smul_smul]
              rw [h2, hd'_sum, smul_zero, sub_zero]
            rw [← hsum_eq, ← Finset.add_sum_erase J (fun i => β' i • a i) hi_min_J,
              hβ'_min, zero_smul, zero_add]
          have hcard_lt : (J.erase i_min).card < Nat.find hexP := by
            rw [← hk₀]; exact Finset.card_erase_lt_of_mem hi_min_J
          have hmem' : w ∈ coneOf (J.erase i_min) :=
            ⟨β', hβ'_nn, fun i hi => by
              dsimp [β']
              split_ifs with hiJ
              · have hie : i = i_min := by
                  by_contra hne
                  exact hi (Finset.mem_erase.mpr ⟨hne, hiJ⟩)
                rw [hie]; change β i_min - t * d' i_min = 0
                have htd : t * d' i_min = β i_min := by
                  rw [show t = β i_min / d' i_min from ht_eq.symm, div_mul_cancel₀ _ hi_min_d.ne']
                linarith
              · rfl, hβ'_eq⟩
          exact Nat.find_min hexP hcard_lt ⟨J.erase i_min, rfl, (Finset.erase_subset _ _).trans hJI, hmem'⟩
        exact ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJI, hli⟩, β, hβ_nn, hβ_supp, hβ_eq⟩
      · rintro ⟨J, hJ_mem, α, hα_nn, hα_supp, rfl⟩
        have hJI : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
        refine ⟨α, hα_nn, fun i hi => hα_supp i (fun hiJ => hi (hJI hiJ)), ?_⟩
        exact Finset.sum_subset hJI (fun i _ hiJ => by rw [hα_supp i hiJ, zero_smul])
    rw [hC_eq_union]
    exact isClosed_biUnion_finset fun J hJ => hcone_closed J (Finset.mem_filter.mp hJ).2
  have hv_mem : v ∈ C := by
    by_contra hv_not
    have h0_mem : (0 : E) ∈ C := ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩
    obtain ⟨p_C, hpC_mem, hpC_min⟩ :=
      exists_norm_eq_iInf_of_complete_convex ⟨0, h0_mem⟩ hC_closed.isComplete hC_conv v
    set d : E := v - p_C
    have hd_ne : d ≠ 0 := fun h0 => hv_not (by have : v = p_C := sub_eq_zero.mp h0; rwa [this])
    have hbdd : BddBelow (Set.range fun w : C => ‖v - (w : E)‖) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    have hmin_C : ∀ w ∈ C, ‖v - p_C‖ ≤ ‖v - w‖ := fun w hw => by
      rw [hpC_min]; exact ciInf_le hbdd ⟨w, hw⟩
    have hC_cone : ∀ c : ℝ, 0 ≤ c → ∀ w ∈ C, c • w ∈ C := by
      rintro c hc w ⟨α, hnn, hsupp, rfl⟩
      refine ⟨fun i => c * α i, fun i => mul_nonneg hc (hnn i),
        fun i hi => by simp [hsupp i hi], ?_⟩
      simp only [Finset.smul_sum, smul_smul]
    have hvar_C : ∀ w ∈ C, inner ℝ d (w - p_C) ≤ 0 := by
      intro w hw
      by_contra hgt
      push Not at hgt
      have hne : ‖w - p_C‖ ^ 2 ≠ 0 := by
        intro h0
        have : w - p_C = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
        rw [this, inner_zero_right] at hgt
        linarith
      have hpos : 0 < ‖w - p_C‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) hne.symm
      set t : ℝ := min 1 (inner ℝ d (w - p_C) / ‖w - p_C‖ ^ 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hgt hpos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have hmem : (1 - t) • p_C + t • w ∈ C := hC_conv hpC_mem hw (by linarith) ht_pos.le (by ring)
      have hdiff : v - ((1 - t) • p_C + t • w) = d - t • (w - p_C) := by
        dsimp [d]; simp only [sub_smul, one_smul, smul_sub]; abel
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hmin_C _ hmem) 2
      rw [hdiff] at hsq
      rw [norm_sub_sq_real d (t • (w - p_C)), norm_smul, Real.norm_of_nonneg ht_pos.le,
        mul_pow, inner_smul_right] at hsq
      have ht_mul : t * ‖w - p_C‖ ^ 2 ≤ inner ℝ d (w - p_C) :=
        (le_div_iff₀ hpos).mp (min_le_right _ _)
      nlinarith
    have horth_C : inner ℝ d p_C = 0 := by
      have hle : inner ℝ d p_C ≤ 0 := by
        have := hvar_C ((2 : ℝ) • p_C) (hC_cone 2 (by norm_num) p_C hpC_mem)
        have heq : (2 : ℝ) • p_C - p_C = p_C := by module
        rwa [heq] at this
      have hge : 0 ≤ inner ℝ d p_C := by
        have := hvar_C 0 h0_mem
        simp only [zero_sub, inner_neg_right] at this
        linarith
      exact le_antisymm hle hge
    have hdv_pos : 0 < inner ℝ d v := by
      have h1 : v = p_C + d := by dsimp [d]; abel
      rw [h1, inner_add_right, horth_C, zero_add, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr hd_ne) 2
    have hd_nonpos : ∀ i ∈ I, inner ℝ (a i) d ≤ 0 := by
      intro i hi
      have hi_mem : a i ∈ C := by
        refine ⟨fun k => if k = i then 1 else 0,
          fun k => by dsimp; split_ifs <;> norm_num,
          fun k hk => by dsimp; split_ifs with hki; exact absurd (hki ▸ hi) hk; rfl, ?_⟩
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro hni; exact absurd hi hni
      have h1 := hvar_C (a i) hi_mem
      rw [inner_sub_right, horth_C, sub_zero, real_inner_comm] at h1
      exact h1
    -- Find `t > 0` small enough so `p + t • d ∈ hPolyhedron a b`
    have hslack : ∀ i : ι, inner ℝ (a i) d ≤ 0 ∨ inner ℝ (a i) p < b i := by
      intro i
      by_cases hi : i ∈ I
      · exact Or.inl (hd_nonpos i hi)
      · right
        have hne : inner ℝ (a i) p ≠ b i := by
          intro heq; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        exact lt_of_le_of_ne (hp i) hne
    let bad : Finset ι := Finset.univ.filter fun i => 0 < inner ℝ (a i) d
    have ht_ex : ∃ t : ℝ, 0 < t ∧ ∀ i : ι, inner ℝ (a i) (p + t • d) ≤ b i := by
      by_cases hbad : bad.Nonempty
      · let ratios : Finset ℝ := bad.image fun i => (b i - inner ℝ (a i) p) / inner ℝ (a i) d
        set t : ℝ := ratios.min' (hbad.image _)
        have ht_pos : 0 < t := by
          obtain ⟨i, hi, hteq⟩ := Finset.mem_image.mp (Finset.min'_mem ratios (hbad.image _))
          have hdi : 0 < inner ℝ (a i) d := (Finset.mem_filter.mp hi).2
          have hpi : inner ℝ (a i) p < b i := (hslack i).resolve_left (not_le.mpr hdi)
          have ht_val : t = (b i - inner ℝ (a i) p) / inner ℝ (a i) d := hteq.symm
          rw [ht_val]
          exact div_pos (by linarith) hdi
        refine ⟨t, ht_pos, fun i => ?_⟩
        rw [inner_add_right, inner_smul_right]
        by_cases hi : i ∈ bad
        · have hdi : 0 < inner ℝ (a i) d := (Finset.mem_filter.mp hi).2
          have hle : t ≤ (b i - inner ℝ (a i) p) / inner ℝ (a i) d :=
            Finset.min'_le ratios _ (Finset.mem_image_of_mem _ hi)
          have hmul := (le_div_iff₀ hdi).mp hle
          linarith
        · have hdi : inner ℝ (a i) d ≤ 0 := not_lt.mp (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
          have hpi := hp i
          have : t * inner ℝ (a i) d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hdi
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hbad
        refine ⟨1, zero_lt_one, fun i => ?_⟩
        have hdi : inner ℝ (a i) d ≤ 0 := not_lt.mp fun h => by
          have : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          rw [hbad] at this; exact Finset.notMem_empty i this
        rw [inner_add_right, inner_smul_right, one_mul]
        linarith [hp i]
    obtain ⟨t, ht_pos, hpt⟩ := ht_ex
    have hmax_pt := hmax (p + t • d) hpt
    rw [inner_add_right, inner_smul_right, real_inner_comm d v] at hmax_pt
    nlinarith
  obtain ⟨α, hα_nn, hα_supp, hv_eq⟩ := hv_mem
  refine ⟨α, hα_nn, fun i hlt => hα_supp i (fun hi => by
    have := (Finset.mem_filter.mp hi).2; linarith), ?_⟩
  rw [hv_eq]
  exact Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by simp [hα_supp i hi])

/-- Minimal-support cone-intersection reduction inside a finite-dimensional submodule `S`:
if `v = ∑ i ∈ I₀, α₀ i • a i = ∑ j ∈ J₀, β₀ j • b j` with `α₀ i ≥ 0`, `β₀ j ≥ 0`, `0 < ⟪v, Δ⟫`,
and all generators lie in `S` with `finrank ℝ S ≤ d`, then there exist subsets `I ⊆ I₀`,
`J ⊆ J₀` with `I.card + J.card ≤ d + 1`, `I.Nonempty`, `J.Nonempty`, and
`w = ∑ i ∈ I, α i • a i = ∑ j ∈ J, β j • b j` (`α i > 0, β j > 0`) such that `0 < ⟪w, Δ⟫`. -/
private lemma min_support_cone_inter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] (hS_dim : Module.finrank ℝ S ≤ d)
    {a : ι → E} {b : κ → E}
    {I₀ : Finset ι} {J₀ : Finset κ} {α₀ : ι → ℝ} {β₀ : κ → ℝ} {Δ : E}
    (haS : ∀ i ∈ I₀, a i ∈ S) (hbS : ∀ j ∈ J₀, b j ∈ S)
    (hα₀ : ∀ i ∈ I₀, 0 ≤ α₀ i) (hβ₀ : ∀ j ∈ J₀, 0 ≤ β₀ j)
    (heq₀ : ∑ i ∈ I₀, α₀ i • a i = ∑ j ∈ J₀, β₀ j • b j)
    (hpos₀ : 0 < inner ℝ (∑ i ∈ I₀, α₀ i • a i) Δ) :
    ∃ (I : Finset ι) (J : Finset κ) (α : ι → ℝ) (β : κ → ℝ),
      I ⊆ I₀ ∧ J ⊆ J₀ ∧ I.Nonempty ∧ J.Nonempty ∧
      I.card + J.card ≤ d + 1 ∧
      (∀ i ∈ I, 0 < α i) ∧ (∀ j ∈ J, 0 < β j) ∧
      ∑ i ∈ I, α i • a i = ∑ j ∈ J, β j • b j ∧
      0 < inner ℝ (∑ i ∈ I, α i • a i) Δ := by
  classical
  let P : ℕ → Prop := fun k => ∃ (I : Finset ι) (J : Finset κ) (α : ι → ℝ) (β : κ → ℝ),
    I.card + J.card = k ∧ I ⊆ I₀ ∧ J ⊆ J₀ ∧
    (∀ i ∈ I, 0 ≤ α i) ∧ (∀ j ∈ J, 0 ≤ β j) ∧
    ∑ i ∈ I, α i • a i = ∑ j ∈ J, β j • b j ∧
    0 < inner ℝ (∑ i ∈ I, α i • a i) Δ
  have hexP : ∃ k, P k := ⟨I₀.card + J₀.card, I₀, J₀, α₀, β₀, rfl, Subset.rfl, Subset.rfl,
    hα₀, hβ₀, heq₀, hpos₀⟩
  obtain ⟨I, J, α, β, hcard, hI_sub, hJ_sub, hα_nn, hβ_nn, heq, hpos⟩ := Nat.find_spec hexP
  have hα_pos : ∀ i ∈ I, 0 < α i := by
    intro i hi
    by_contra hle
    have hi0 : α i = 0 := le_antisymm (not_lt.mp hle) (hα_nn i hi)
    have heq' : ∑ x ∈ I.erase i, α x • a x = ∑ j ∈ J, β j • b j := by
      rw [← heq, ← Finset.add_sum_erase I (fun x => α x • a x) hi, hi0, zero_smul, zero_add]
    have hpos' : 0 < inner ℝ (∑ x ∈ I.erase i, α x • a x) Δ := by
      rwa [heq', ← heq]
    have hcard_lt : (I.erase i).card + J.card < Nat.find hexP := by
      rw [← hcard]; have := Finset.card_erase_lt_of_mem hi; omega
    exact Nat.find_min hexP hcard_lt ⟨I.erase i, J, α, β, rfl, (Finset.erase_subset _ _).trans hI_sub,
      hJ_sub, fun x hx => hα_nn x (Finset.mem_of_mem_erase hx), hβ_nn, heq', hpos'⟩
  have hβ_pos : ∀ j ∈ J, 0 < β j := by
    intro j hj
    by_contra hle
    have hj0 : β j = 0 := le_antisymm (not_lt.mp hle) (hβ_nn j hj)
    have heq' : ∑ i ∈ I, α i • a i = ∑ y ∈ J.erase j, β y • b y := by
      rw [heq, ← Finset.add_sum_erase J (fun y => β y • b y) hj, hj0, zero_smul, zero_add]
    have hcard_lt : I.card + (J.erase j).card < Nat.find hexP := by
      rw [← hcard]; have := Finset.card_erase_lt_of_mem hj; omega
    exact Nat.find_min hexP hcard_lt ⟨I, J.erase j, α, β, rfl, hI_sub,
      (Finset.erase_subset _ _).trans hJ_sub, hα_nn,
      fun y hy => hβ_nn y (Finset.mem_of_mem_erase hy), heq', hpos⟩
  have hI_ne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  have hJ_ne : J.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [heq, hemp, Finset.sum_empty, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  have hcard_le : I.card + J.card ≤ d + 1 := by
    by_contra hgt
    push Not at hgt
    let L : ((I → ℝ) × (J → ℝ)) →ₗ[ℝ] (S × ℝ) :=
      { toFun := fun p =>
          (⟨∑ i : I, p.1 i • a i.1 - ∑ j : J, p.2 j • b j.1,
            S.sub_mem (S.sum_mem fun i _ => S.smul_mem _ (haS i.1 (hI_sub i.2)))
              (S.sum_mem fun j _ => S.smul_mem _ (hbS j.1 (hJ_sub j.2)))⟩,
           inner ℝ (∑ i : I, p.1 i • a i.1) Δ)
        map_add' := fun p q => by
          ext
          · simp [add_smul, Finset.sum_add_distrib]; abel
          · simp [add_smul, Finset.sum_add_distrib, inner_add_left]
        map_smul' := fun c p => by
          ext
          · simp [Finset.smul_sum, smul_sub, smul_smul]
          · simp only [sum_inner, inner_smul_left, RCLike.conj_to_real,
              Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
            change ∑ i : I, (c * p.1 i) * inner ℝ (a i.1) Δ = c * ∑ i : I, p.1 i * inner ℝ (a i.1) Δ
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
    have hdim_dom : Module.finrank ℝ ((I → ℝ) × (J → ℝ)) = I.card + J.card := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe]
    have hdim_cod : Module.finrank ℝ (S × ℝ) ≤ d + 1 := by
      rw [Module.finrank_prod, Module.finrank_self]; omega
    have hlt_dim : Module.finrank ℝ (S × ℝ) <
        Module.finrank ℝ ((I → ℝ) × (J → ℝ)) := by omega
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    obtain ⟨⟨δ₀, γ₀⟩, hmem_ker, hne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hL0 := LinearMap.mem_ker.mp hmem_ker
    have hL0_vec : ∑ i : I, δ₀ i • a i.1 = ∑ j : J, γ₀ j • b j.1 :=
      sub_eq_zero.mp (congr_arg Subtype.val (congr_arg Prod.fst hL0))
    have hL0_inn : inner ℝ (∑ i : I, δ₀ i • a i.1) Δ = 0 := congr_arg Prod.snd hL0
    -- Flip sign if needed so `∃ i, 0 < δ i` or `∃ j, 0 < γ j`
    have hex_pos : (∃ i : I, 0 < δ₀ i) ∨ (∃ j : J, 0 < γ₀ j) ∨
        (∃ i : I, 0 < -δ₀ i) ∨ (∃ j : J, 0 < -γ₀ j) := by
      by_contra h
      push Not at h
      apply hne0
      apply Prod.ext
      · ext x; change δ₀ x = 0; exact le_antisymm (h.1 x) (by linarith [h.2.2.1 x])
      · ext x; change γ₀ x = 0; exact le_antisymm (h.2.1 x) (by linarith [h.2.2.2 x])
    let δ : I → ℝ := fun i =>
      if (∃ i : I, 0 < δ₀ i) ∨ (∃ j : J, 0 < γ₀ j) then δ₀ i else -δ₀ i
    let γ : J → ℝ := fun j =>
      if (∃ i : I, 0 < δ₀ i) ∨ (∃ j : J, 0 < γ₀ j) then γ₀ j else -γ₀ j
    have hpos_dg : (∃ i : I, 0 < δ i) ∨ (∃ j : J, 0 < γ j) := by
      dsimp [δ, γ]
      split_ifs with h
      · exact h
      · rcases hex_pos with h1 | h2 | h3 | h4
        · exact absurd (Or.inl h1) h
        · exact absurd (Or.inr h2) h
        · exact Or.inl h3
        · exact Or.inr h4
    have hdg_vec : ∑ i : I, δ i • a i.1 = ∑ j : J, γ j • b j.1 := by
      dsimp [δ, γ]; split_ifs
      · exact hL0_vec
      · have h1 : ∑ i : I, (-δ₀ i) • a i.1 = - ∑ i : I, δ₀ i • a i.1 := by
          simp [neg_smul, Finset.sum_neg_distrib]
        have h2 : ∑ j : J, (-γ₀ j) • b j.1 = - ∑ j : J, γ₀ j • b j.1 := by
          simp [neg_smul, Finset.sum_neg_distrib]
        change ∑ i : I, (-δ₀ i) • a i.1 = ∑ j : J, (-γ₀ j) • b j.1
        rw [h1, h2, hL0_vec]
    have hdg_inn : inner ℝ (∑ i : I, δ i • a i.1) Δ = 0 := by
      dsimp [δ]; split_ifs
      · exact hL0_inn
      · have h1 : ∑ i : I, (-δ₀ i) • a i.1 = - ∑ i : I, δ₀ i • a i.1 := by
          simp [neg_smul, Finset.sum_neg_distrib]
        change inner ℝ (∑ i : I, (-δ₀ i) • a i.1) Δ = 0
        rw [h1, inner_neg_left, hL0_inn, neg_zero]
    -- Compute minimum ratio `t = min` of `α i / δ i` (`δ i > 0`) and `β j / γ j` (`γ j > 0`)
    let S₁ : Finset I := Finset.univ.filter fun i => 0 < δ i
    let S₂ : Finset J := Finset.univ.filter fun j => 0 < γ j
    let R₁ : Finset ℝ := S₁.image fun i => α i.1 / δ i
    let R₂ : Finset ℝ := S₂.image fun j => β j.1 / γ j
    have hR_ne : (R₁ ∪ R₂).Nonempty := by
      rcases hpos_dg with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact ⟨α i.1 / δ i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))⟩
      · exact ⟨β j.1 / γ j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))⟩
    set t : ℝ := (R₁ ∪ R₂).min' hR_ne
    have ht_mem := Finset.min'_mem (R₁ ∪ R₂) hR_ne
    have ht_pos : 0 < t := by
      rcases Finset.mem_union.mp ht_mem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, hi, hteq⟩
        have ht_val : t = α i.1 / δ i := hteq.symm
        rw [ht_val]
        exact div_pos (hα_pos i.1 i.2) (Finset.mem_filter.mp hi).2
      · rcases Finset.mem_image.mp h2 with ⟨j, hj, hteq⟩
        have ht_val : t = β j.1 / γ j := hteq.symm
        rw [ht_val]
        exact div_pos (hβ_pos j.1 j.2) (Finset.mem_filter.mp hj).2
    let α' : ι → ℝ := fun x => if hx : x ∈ I then α x - t * δ ⟨x, hx⟩ else 0
    let β' : κ → ℝ := fun y => if hy : y ∈ J then β y - t * γ ⟨y, hy⟩ else 0
    have hα'_nn : ∀ x ∈ I, 0 ≤ α' x := by
      intro x hx
      dsimp [α']
      simp only [hx, ↓reduceDIte]
      by_cases hdx : 0 < δ ⟨x, hx⟩
      · have hle : t ≤ α x / δ ⟨x, hx⟩ := Finset.min'_le (R₁ ∪ R₂) _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdx⟩)))
        have := (le_div_iff₀ hdx).mp hle
        linarith
      · push Not at hdx
        have : 0 ≤ α x := hα_nn x hx
        have : t * δ ⟨x, hx⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hdx
        linarith
    have hβ'_nn : ∀ y ∈ J, 0 ≤ β' y := by
      intro y hy
      dsimp [β']
      simp only [hy, ↓reduceDIte]
      by_cases hgy : 0 < γ ⟨y, hy⟩
      · have hle : t ≤ β y / γ ⟨y, hy⟩ := Finset.min'_le (R₁ ∪ R₂) _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgy⟩)))
        have := (le_div_iff₀ hgy).mp hle
        linarith
      · push Not at hgy
        have : 0 ≤ β y := hβ_nn y hy
        have : t * γ ⟨y, hy⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hgy
        linarith
    have heq'_I : ∑ x ∈ I, α' x • a x = ∑ x ∈ I, α x • a x - t • ∑ i : I, δ i • a i.1 := by
      have h1 : ∀ x ∈ I, α' x • a x = α x • a x - (if hx : x ∈ I then (t * δ ⟨x, hx⟩) • a x else 0) := by
        intro x hx; simp [α', hx, sub_smul]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_coe_sort I (fun x => (if hx : x ∈ I then (t * δ ⟨x, hx⟩) • a x else 0))]
      simp_rw [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
    have heq'_J : ∑ y ∈ J, β' y • b y = ∑ y ∈ J, β y • b y - t • ∑ j : J, γ j • b j.1 := by
      have h1 : ∀ y ∈ J, β' y • b y = β y • b y - (if hy : y ∈ J then (t * γ ⟨y, hy⟩) • b y else 0) := by
        intro y hy; simp [β', hy, sub_smul]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_coe_sort J (fun y => (if hy : y ∈ J then (t * γ ⟨y, hy⟩) • b y else 0))]
      simp_rw [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
    have heq' : ∑ x ∈ I, α' x • a x = ∑ y ∈ J, β' y • b y := by
      rw [heq'_I, heq'_J, heq, hdg_vec]
    have hpos' : 0 < inner ℝ (∑ x ∈ I, α' x • a x) Δ := by
      rw [heq'_I, inner_sub_left, inner_smul_left, hdg_inn, mul_zero, sub_zero]
      exact hpos
    rcases Finset.mem_union.mp ht_mem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, hi, hteq⟩
      have hdi : 0 < δ i := (Finset.mem_filter.mp hi).2
      have h0 : α' i.1 = 0 := by
        change (if hx : i.1 ∈ I then α i.1 - t * δ ⟨i.1, hx⟩ else 0) = 0
        simp only [i.2, ↓reduceDIte]
        have ht_val : t = α i.1 / δ i := hteq.symm
        rw [ht_val]
        field_simp [hdi.ne']
        ring
      have heq'' : ∑ x ∈ I.erase i.1, α' x • a x = ∑ y ∈ J, β' y • b y := by
        rw [← heq', ← Finset.add_sum_erase I (fun x => α' x • a x) i.2, h0, zero_smul, zero_add]
      have hpos'' : 0 < inner ℝ (∑ x ∈ I.erase i.1, α' x • a x) Δ := by
        rwa [heq'', ← heq']
      have hcard_lt : (I.erase i.1).card + J.card < Nat.find hexP := by
        rw [← hcard]; have := Finset.card_erase_lt_of_mem i.2; omega
      exact Nat.find_min hexP hcard_lt ⟨I.erase i.1, J, α', β', rfl,
        (Finset.erase_subset _ _).trans hI_sub, hJ_sub,
        fun x hx => hα'_nn x (Finset.mem_of_mem_erase hx), hβ'_nn, heq'', hpos''⟩
    · rcases Finset.mem_image.mp h2 with ⟨j, hj, hteq⟩
      have hgj : 0 < γ j := (Finset.mem_filter.mp hj).2
      have h0 : β' j.1 = 0 := by
        change (if hy : j.1 ∈ J then β j.1 - t * γ ⟨j.1, hy⟩ else 0) = 0
        simp only [j.2, ↓reduceDIte]
        have ht_val : t = β j.1 / γ j := hteq.symm
        rw [ht_val]
        field_simp [hgj.ne']
        ring
      have heq'' : ∑ x ∈ I, α' x • a x = ∑ y ∈ J.erase j.1, β' y • b y := by
        rw [heq', ← Finset.add_sum_erase J (fun y => β' y • b y) j.2, h0, zero_smul, zero_add]
      have hcard_lt : I.card + (J.erase j.1).card < Nat.find hexP := by
        rw [← hcard]; have := Finset.card_erase_lt_of_mem j.2; omega
      exact Nat.find_min hexP hcard_lt ⟨I, J.erase j.1, α', β', rfl, hI_sub,
        (Finset.erase_subset _ _).trans hJ_sub, hα'_nn,
        fun y hy => hβ'_nn y (Finset.mem_of_mem_erase hy), heq'', hpos'⟩
  exact ⟨I, J, α, β, hI_sub, hJ_sub, hI_ne, hJ_ne, hcard_le, hα_pos, hβ_pos, heq, hpos⟩

/-- **2D Separating Axis Theorem for Convex Polygons (H-polytopes)**:
If `P = hPolyhedron a b` and `Q = hPolyhedron c d` are disjoint nonempty compact convex
polygons in `EuclideanSpace ℝ (Fin 2)`, then there exists a separating axis `v` that is either
an outer normal `a i` of an edge of `P` or a negated outer normal `-c j` of an edge of `Q`:
`∃ δ > 0, ∀ x ∈ P, ∀ y ∈ Q, inner ℝ v x + δ ≤ inner ℝ v y`. -/
theorem separating_axis_2d_hpolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {a : ι → EuclideanSpace ℝ (Fin 2)} {b : ι → ℝ}
    {c : κ → EuclideanSpace ℝ (Fin 2)} {d : κ → ℝ}
    (hP_comp : IsCompact (hPolyhedron a b)) (hP_ne : (hPolyhedron a b).Nonempty)
    (hQ_comp : IsCompact (hPolyhedron c d)) (hQ_ne : (hPolyhedron c d).Nonempty)
    (hdisj : Disjoint (hPolyhedron a b) (hPolyhedron c d)) :
    (∃ i : ι, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ hPolyhedron a b, ∀ y ∈ hPolyhedron c d, inner ℝ (a i) x + δ ≤ inner ℝ (a i) y) ∨
    (∃ j : κ, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ hPolyhedron a b, ∀ y ∈ hPolyhedron c d, inner ℝ (-c j) x + δ ≤ inner ℝ (-c j) y) := by
  obtain ⟨v₀, _, δ₀, hδ₀, hsep₀⟩ := separating_axis_compact
    hP_comp (convex_hPolyhedron a b) hP_ne hQ_comp (convex_hPolyhedron c d) hQ_ne hdisj
  obtain ⟨p, hpP, hp_max⟩ := hP_comp.exists_isMaxOn hP_ne
    (Continuous.inner (continuous_const (y := v₀)) continuous_id (𝕜 := ℝ)).continuousOn
  obtain ⟨q, hqQ, hq_max⟩ := hQ_comp.exists_isMaxOn hQ_ne
    (Continuous.inner (continuous_const (y := -v₀)) continuous_id (𝕜 := ℝ)).continuousOn
  obtain ⟨α₀, hα₀_nn, hα₀_supp, hv₀_P⟩ := mem_cone_active_normals hpP fun x hx => hp_max hx
  obtain ⟨β₀, hβ₀_nn, hβ₀_supp, hv₀_Q⟩ := mem_cone_active_normals hqQ fun y hy => hq_max hy
  let I₀ : Finset ι := Finset.univ.filter fun i => inner ℝ (a i) p = b i
  let J₀ : Finset κ := Finset.univ.filter fun j => inner ℝ (c j) q = d j
  have hv₀_eq : ∑ i ∈ I₀, α₀ i • a i = ∑ j ∈ J₀, β₀ j • (-c j) := by
    have h1 : ∑ i ∈ I₀, α₀ i • a i = v₀ := by
      rw [hv₀_P]
      exact Finset.sum_subset (Finset.subset_univ I₀) fun i _ hi => by
        have hlt : inner ℝ (a i) p < b i := lt_of_le_of_ne (hpP i) (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
        simp [hα₀_supp i hlt]
    have h2 : ∑ j ∈ J₀, β₀ j • (-c j) = v₀ := by
      have : v₀ = -(-v₀) := (neg_neg v₀).symm
      rw [this, hv₀_Q, ← Finset.sum_neg_distrib]
      rw [← Finset.sum_subset (Finset.subset_univ J₀) fun j _ hj => by
        have hlt : inner ℝ (c j) q < d j := lt_of_le_of_ne (hqQ j) (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
        simp [hβ₀_supp j hlt]]
      refine Finset.sum_congr rfl fun j _ => by simp [smul_neg]
    rw [h1, h2]
  have hpos₀ : 0 < inner ℝ (∑ i ∈ I₀, α₀ i • a i) (q - p) := by
    have h1 : ∑ i ∈ I₀, α₀ i • a i = v₀ := by
      rw [hv₀_P]
      exact Finset.sum_subset (Finset.subset_univ I₀) fun i _ hi => by
        have hlt : inner ℝ (a i) p < b i := lt_of_le_of_ne (hpP i) (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
        simp [hα₀_supp i hlt]
    rw [h1, inner_sub_right]
    linarith [hsep₀ p hpP q hqQ]
  obtain ⟨I, J, α, β, hI_sub, hJ_sub, hI_ne, hJ_ne, hcard_le, hα_pos, hβ_pos, heq, hpos⟩ :=
    min_support_cone_inter (d := 2) (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (by simp [finrank_top]) (fun _ _ => Submodule.mem_top)
      (fun _ _ => Submodule.mem_top) (fun i _ => hα₀_nn i) (fun j _ => hβ₀_nn j) hv₀_eq hpos₀
  set w : EuclideanSpace ℝ (Fin 2) := ∑ i ∈ I, α i • a i
  have hw_P : ∀ x ∈ hPolyhedron a b, inner ℝ w x ≤ inner ℝ w p := by
    intro x hx
    dsimp [w]
    simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_act : inner ℝ (a i) p = b i := (Finset.mem_filter.mp (hI_sub hi)).2
    have hle : inner ℝ (a i) x ≤ inner ℝ (a i) p := hi_act ▸ hx i
    exact mul_le_mul_of_nonneg_left hle (hα_pos i hi).le
  have hw_Q : ∀ y ∈ hPolyhedron c d, inner ℝ w q ≤ inner ℝ w y := by
    intro y hy
    rw [heq]
    simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_act : inner ℝ (c j) q = d j := (Finset.mem_filter.mp (hJ_sub hj)).2
    have hle : inner ℝ (-c j) q ≤ inner ℝ (-c j) y := by
      rw [inner_neg_left, inner_neg_left]
      exact neg_le_neg (hj_act ▸ hy j)
    exact mul_le_mul_of_nonneg_left hle (hβ_pos j hj).le
  have hcardI_pos : 1 ≤ I.card := Finset.card_pos.mpr hI_ne
  have hcardJ_pos : 1 ≤ J.card := Finset.card_pos.mpr hJ_ne
  rcases Nat.lt_or_ge I.card 2 with hI1 | hI2
  · have hI_eq1 : I.card = 1 := by omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hI_eq1
    subst hi
    have hαi : 0 < α i := hα_pos i (Finset.mem_singleton_self i)
    have hw_eq : w = α i • a i := by simp [w]
    have hsep_i : ∀ x ∈ hPolyhedron a b, ∀ y ∈ hPolyhedron c d,
        inner ℝ (a i) x + inner ℝ (a i) (q - p) ≤ inner ℝ (a i) y := by
      intro x hx y hy
      have h1 := hw_P x hx
      have h2 := hw_Q y hy
      rw [hw_eq, inner_smul_left, inner_smul_left, RCLike.conj_to_real] at h1 h2
      have h1' : inner ℝ (a i) x ≤ inner ℝ (a i) p := le_of_mul_le_mul_left h1 hαi
      have h2' : inner ℝ (a i) q ≤ inner ℝ (a i) y := le_of_mul_le_mul_left h2 hαi
      rw [inner_sub_right]
      linarith
    have hpos_i : 0 < inner ℝ (a i) (q - p) := by
      rw [hw_eq, inner_smul_left, RCLike.conj_to_real] at hpos
      exact pos_of_mul_pos_right hpos hαi.le
    exact Or.inl ⟨i, inner ℝ (a i) (q - p), hpos_i, hsep_i⟩
  · have hJ_eq1 : J.card = 1 := by omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hJ_eq1
    subst hj
    have hβj : 0 < β j := hβ_pos j (Finset.mem_singleton_self j)
    have hw_eq : w = β j • (-c j) := by
      rw [heq, Finset.sum_singleton]
    have hsep_j : ∀ x ∈ hPolyhedron a b, ∀ y ∈ hPolyhedron c d,
        inner ℝ (-c j) x + inner ℝ (-c j) (q - p) ≤ inner ℝ (-c j) y := by
      intro x hx y hy
      have h1 := hw_P x hx
      have h2 := hw_Q y hy
      rw [hw_eq, inner_smul_left, inner_smul_left, RCLike.conj_to_real] at h1 h2
      have h1' : inner ℝ (-c j) x ≤ inner ℝ (-c j) p := le_of_mul_le_mul_left h1 hβj
      have h2' : inner ℝ (-c j) q ≤ inner ℝ (-c j) y := le_of_mul_le_mul_left h2 hβj
      rw [inner_sub_right]
      linarith
    have hpos_j : 0 < inner ℝ (-c j) (q - p) := by
      rw [hw_eq, inner_smul_left, RCLike.conj_to_real] at hpos
      exact pos_of_mul_pos_right hpos hβj.le
    exact Or.inr ⟨j, inner ℝ (-c j) (q - p), hpos_j, hsep_j⟩

/-- Cross product in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

private lemma inner_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (cross3 u v) u = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [cross3, dotProduct, Fin.sum_univ_three]
  ring

private lemma inner_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (cross3 u v) v = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [cross3, dotProduct, Fin.sum_univ_three]
  ring

private lemma cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

private lemma cross3_eq_zero_iff_not_linearIndependent (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = 0 ↔ ¬ LinearIndependent ℝ ![u, v] := by
  constructor
  · intro hcr hli
    have h01 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [cross3] using congr_fun (congr_arg WithLp.ofLp hcr) 0
    have h02 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [cross3] using congr_fun (congr_arg WithLp.ofLp hcr) 1
    have h03 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [cross3] using congr_fun (congr_arg WithLp.ofLp hcr) 2
    by_cases hu : u = 0
    · exact hli.ne_zero 0 hu
    · have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
        by_contra h; push Not at h; apply hu; ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
      rcases hne with hu0 | hu1 | hu2
      · have hdep : v.ofLp 0 • u - u.ofLp 0 • v = 0 := by
          ext i; fin_cases i <;> simp <;> linarith
        have h0 := linearIndependent_iff'.mp hli Finset.univ ![v.ofLp 0, -u.ofLp 0] (by
          rw [Fin.sum_univ_two]; simpa [neg_smul, sub_eq_add_neg] using hdep) 1 (Finset.mem_univ 1)
        simp at h0; exact hu0 h0
      · have hdep : v.ofLp 1 • u - u.ofLp 1 • v = 0 := by
          ext i; fin_cases i <;> simp <;> linarith
        have h0 := linearIndependent_iff'.mp hli Finset.univ ![v.ofLp 1, -u.ofLp 1] (by
          rw [Fin.sum_univ_two]; simpa [neg_smul, sub_eq_add_neg] using hdep) 1 (Finset.mem_univ 1)
        simp at h0; exact hu1 h0
      · have hdep : v.ofLp 2 • u - u.ofLp 2 • v = 0 := by
          ext i; fin_cases i <;> simp <;> linarith
        have h0 := linearIndependent_iff'.mp hli Finset.univ ![v.ofLp 2, -u.ofLp 2] (by
          rw [Fin.sum_univ_two]; simpa [neg_smul, sub_eq_add_neg] using hdep) 1 (Finset.mem_univ 1)
        simp at h0; exact hu2 h0
  · intro hnli
    by_contra hcr
    apply hnli
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have h1 : f 0 • u + f 1 • v = 0 := by simpa [Fin.sum_univ_two] using hf
    have hc1 := congr_arg (fun z => cross3 u z) h1
    have hc2 := congr_arg (fun z => cross3 v z) h1
    have hcr_add : ∀ x y z : EuclideanSpace ℝ (Fin 3), cross3 x (y + z) = cross3 x y + cross3 x z := by
      intro x y z; ext i; fin_cases i <;> simp [cross3] <;> ring
    have hcr_smul : ∀ x y : EuclideanSpace ℝ (Fin 3), ∀ c : ℝ, cross3 x (c • y) = c • cross3 x y := by
      intro x y c; ext i; fin_cases i <;> simp [cross3] <;> ring
    have hcr_zero : ∀ x : EuclideanSpace ℝ (Fin 3), cross3 x 0 = 0 := by
      intro x; ext i; fin_cases i <;> simp [cross3]
    have hcr_anti : ∀ x y : EuclideanSpace ℝ (Fin 3), cross3 x y = -cross3 y x := by
      intro x y; ext i; fin_cases i <;> simp [cross3] <;> ring
    rw [hcr_add, hcr_smul, hcr_smul, cross3_self, smul_zero, zero_add, hcr_zero] at hc1
    rw [hcr_add, hcr_smul, hcr_smul, cross3_self, smul_zero, add_zero, hcr_zero, hcr_anti] at hc2
    have hf1 : f 1 = 0 := (smul_eq_zero.mp hc1).resolve_right hcr
    have hf0 : f 0 = 0 := (smul_eq_zero.mp hc2).resolve_right (neg_ne_zero.mpr hcr)
    intro i; fin_cases i <;> simp [hf0, hf1]

/-- **3D Separating Axis Theorem for Convex Polyhedra (H-polytopes)**:
If `P = hPolyhedron a b` and `Q = hPolyhedron c d` are disjoint nonempty compact convex
polyhedra in `EuclideanSpace ℝ (Fin 3)`, then there exists a separating axis `v` that is:
1. a face outer normal `a i` of `P`, or
2. a negated face outer normal `-c j` of `Q`, or
3. a cross product `± cross3 (cross3 (a i₁) (a i₂)) (cross3 (c j₁) (c j₂))` of an edge
   direction of `P` and an edge direction of `Q`! -/
theorem separating_axis_3d_hpolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {a : ι → EuclideanSpace ℝ (Fin 3)} {b : ι → ℝ}
    {c : κ → EuclideanSpace ℝ (Fin 3)} {d : κ → ℝ}
    (hP_comp : IsCompact (hPolyhedron a b)) (hP_ne : (hPolyhedron a b).Nonempty)
    (hQ_comp : IsCompact (hPolyhedron c d)) (hQ_ne : (hPolyhedron c d).Nonempty)
    (hdisj : Disjoint (hPolyhedron a b) (hPolyhedron c d)) :
    (∃ i : ι, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ hPolyhedron a b, ∀ y ∈ hPolyhedron c d, inner ℝ (a i) x + δ ≤ inner ℝ (a i) y) ∨
    (∃ j : κ, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ hPolyhedron a b, ∀ y ∈ hPolyhedron c d, inner ℝ (-c j) x + δ ≤ inner ℝ (-c j) y) ∨
    (∃ i₁ i₂ : ι, ∃ j₁ j₂ : κ, ∃ s : ℝ, s ∈ ({1, -1} : Set ℝ) ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ hPolyhedron a b, ∀ y ∈ hPolyhedron c d,
        inner ℝ (s • cross3 (cross3 (a i₁) (a i₂)) (cross3 (c j₁) (c j₂))) x + δ ≤
          inner ℝ (s • cross3 (cross3 (a i₁) (a i₂)) (cross3 (c j₁) (c j₂))) y) := by
  obtain ⟨v₀, _, δ₀, hδ₀, hsep₀⟩ := separating_axis_compact
    hP_comp (convex_hPolyhedron a b) hP_ne hQ_comp (convex_hPolyhedron c d) hQ_ne hdisj
  obtain ⟨p, hpP, hp_max⟩ := hP_comp.exists_isMaxOn hP_ne
    (Continuous.inner (continuous_const (y := v₀)) continuous_id (𝕜 := ℝ)).continuousOn
  obtain ⟨q, hqQ, hq_max⟩ := hQ_comp.exists_isMaxOn hQ_ne
    (Continuous.inner (continuous_const (y := -v₀)) continuous_id (𝕜 := ℝ)).continuousOn
  obtain ⟨α₀, hα₀_nn, hα₀_supp, hv₀_P⟩ := mem_cone_active_normals hpP fun x hx => hp_max hx
  obtain ⟨β₀, hβ₀_nn, hβ₀_supp, hv₀_Q⟩ := mem_cone_active_normals hqQ fun y hy => hq_max hy
  let I₀ : Finset ι := Finset.univ.filter fun i => inner ℝ (a i) p = b i
  let J₀ : Finset κ := Finset.univ.filter fun j => inner ℝ (c j) q = d j
  have hv₀_eq : ∑ i ∈ I₀, α₀ i • a i = ∑ j ∈ J₀, β₀ j • (-c j) := by
    have h1 : ∑ i ∈ I₀, α₀ i • a i = v₀ := by
      rw [hv₀_P]
      exact Finset.sum_subset (Finset.subset_univ I₀) fun i _ hi => by
        have hlt : inner ℝ (a i) p < b i := lt_of_le_of_ne (hpP i) (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
        simp [hα₀_supp i hlt]
    have h2 : ∑ j ∈ J₀, β₀ j • (-c j) = v₀ := by
      have : v₀ = -(-v₀) := (neg_neg v₀).symm
      rw [this, hv₀_Q, ← Finset.sum_neg_distrib]
      rw [← Finset.sum_subset (Finset.subset_univ J₀) fun j _ hj => by
        have hlt : inner ℝ (c j) q < d j := lt_of_le_of_ne (hqQ j) (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
        simp [hβ₀_supp j hlt]]
      refine Finset.sum_congr rfl fun j _ => by simp [smul_neg]
    rw [h1, h2]
  have hpos₀ : 0 < inner ℝ (∑ i ∈ I₀, α₀ i • a i) (q - p) := by
    have h1 : ∑ i ∈ I₀, α₀ i • a i = v₀ := by
      rw [hv₀_P]
      exact Finset.sum_subset (Finset.subset_univ I₀) fun i _ hi => by
        have hlt : inner ℝ (a i) p < b i := lt_of_le_of_ne (hpP i) (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
        simp [hα₀_supp i hlt]
    rw [h1, inner_sub_right]
    linarith [hsep₀ p hpP q hqQ]
  obtain ⟨I, J, α, β, hI_sub, hJ_sub, hI_ne, hJ_ne, hcard_le, hα_pos, hβ_pos, heq, hpos⟩ :=
    min_support_cone_inter (d := 3) (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (by simp [finrank_top]) (fun _ _ => Submodule.mem_top)
      (fun _ _ => Submodule.mem_top) (fun i _ => hα₀_nn i) (fun j _ => hβ₀_nn j) hv₀_eq hpos₀
  set w : EuclideanSpace ℝ (Fin 3) := ∑ i ∈ I, α i • a i
  have hw_P : ∀ x ∈ hPolyhedron a b, inner ℝ w x ≤ inner ℝ w p := by
    intro x hx
    dsimp [w]
    simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_act : inner ℝ (a i) p = b i := (Finset.mem_filter.mp (hI_sub hi)).2
    have hle : inner ℝ (a i) x ≤ inner ℝ (a i) p := hi_act ▸ hx i
    exact mul_le_mul_of_nonneg_left hle (hα_pos i hi).le
  have hw_Q : ∀ y ∈ hPolyhedron c d, inner ℝ w q ≤ inner ℝ w y := by
    intro y hy
    rw [heq]
    simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_act : inner ℝ (c j) q = d j := (Finset.mem_filter.mp (hJ_sub hj)).2
    have hle : inner ℝ (-c j) q ≤ inner ℝ (-c j) y := by
      rw [inner_neg_left, inner_neg_left]
      exact neg_le_neg (hj_act ▸ hy j)
    exact mul_le_mul_of_nonneg_left hle (hβ_pos j hj).le
  have hcardI_pos : 1 ≤ I.card := Finset.card_pos.mpr hI_ne
  have hcardJ_pos : 1 ≤ J.card := Finset.card_pos.mpr hJ_ne
  rcases Nat.lt_or_ge I.card 2 with hI1 | hI2
  · have hI_eq1 : I.card = 1 := by omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hI_eq1
    subst hi
    have hαi : 0 < α i := hα_pos i (Finset.mem_singleton_self i)
    have hw_eq : w = α i • a i := by simp [w]
    have hsep_i : ∀ x ∈ hPolyhedron a b, ∀ y ∈ hPolyhedron c d,
        inner ℝ (a i) x + inner ℝ (a i) (q - p) ≤ inner ℝ (a i) y := by
      intro x hx y hy
      have h1 := hw_P x hx
      have h2 := hw_Q y hy
      rw [hw_eq, inner_smul_left, inner_smul_left, RCLike.conj_to_real] at h1 h2
      have h1' : inner ℝ (a i) x ≤ inner ℝ (a i) p := le_of_mul_le_mul_left h1 hαi
      have h2' : inner ℝ (a i) q ≤ inner ℝ (a i) y := le_of_mul_le_mul_left h2 hαi
      rw [inner_sub_right]
      linarith
    have hpos_i : 0 < inner ℝ (a i) (q - p) := by
      rw [hw_eq, inner_smul_left, RCLike.conj_to_real] at hpos
      exact pos_of_mul_pos_right hpos hαi.le
    exact Or.inl ⟨i, inner ℝ (a i) (q - p), hpos_i, hsep_i⟩
  · rcases Nat.lt_or_ge J.card 2 with hJ1 | hJ2
    · have hJ_eq1 : J.card = 1 := by omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hJ_eq1
      subst hj
      have hβj : 0 < β j := hβ_pos j (Finset.mem_singleton_self j)
      have hw_eq : w = β j • (-c j) := by
        rw [heq, Finset.sum_singleton]
      have hsep_j : ∀ x ∈ hPolyhedron a b, ∀ y ∈ hPolyhedron c d,
          inner ℝ (-c j) x + inner ℝ (-c j) (q - p) ≤ inner ℝ (-c j) y := by
        intro x hx y hy
        have h1 := hw_P x hx
        have h2 := hw_Q y hy
        rw [hw_eq, inner_smul_left, inner_smul_left, RCLike.conj_to_real] at h1 h2
        have h1' : inner ℝ (-c j) x ≤ inner ℝ (-c j) p := le_of_mul_le_mul_left h1 hβj
        have h2' : inner ℝ (-c j) q ≤ inner ℝ (-c j) y := le_of_mul_le_mul_left h2 hβj
        rw [inner_sub_right]
        linarith
      have hpos_j : 0 < inner ℝ (-c j) (q - p) := by
        rw [hw_eq, inner_smul_left, RCLike.conj_to_real] at hpos
        exact pos_of_mul_pos_right hpos hβj.le
      exact Or.inr (Or.inl ⟨j, inner ℝ (-c j) (q - p), hpos_j, hsep_j⟩)
    · have hI_eq2 : I.card = 2 := by omega
      have hJ_eq2 : J.card = 2 := by omega
      obtain ⟨i₁, i₂, hi₁₂, rfl⟩ := Finset.card_eq_two.mp hI_eq2
      obtain ⟨j₁, j₂, hj₁₂, rfl⟩ := Finset.card_eq_two.mp hJ_eq2
      set eP := cross3 (a i₁) (a i₂)
      set eQ := cross3 (c j₁) (c j₂)
      set u := cross3 eP eQ
      have hw_eP : inner ℝ eP w = 0 := by
        dsimp [w]
        rw [Finset.sum_pair hi₁₂, inner_add_right, inner_smul_right, inner_smul_right,
          inner_cross3_left, inner_cross3_right, mul_zero, mul_zero, add_zero]
      have hw_eQ : inner ℝ eQ w = 0 := by
        rw [heq, Finset.sum_pair hj₁₂, inner_add_right, inner_smul_right, inner_smul_right,
          inner_neg_right, inner_neg_right, inner_cross3_left, inner_cross3_right]
        ring
      by_cases hu0 : u = 0
      · -- Helper: if `w = t • a i` with `t > 0`, `a i` separates `P` and `Q`;
        -- similarly if `w = t • (-c j)` with `t > 0`, `-c j` separates `P` and `Q`.
        have hsep_of_a : ∀ i ∈ ({i₁, i₂} : Finset ι), ∀ t : ℝ, 0 < t → w = t • a i →
            ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ hPolyhedron a b, ∀ y ∈ hPolyhedron c d,
              inner ℝ (a i) x + δ ≤ inner ℝ (a i) y := by
          intro i _ t ht hw_eq
          refine ⟨inner ℝ (a i) (q - p), ?_, fun x hx y hy => ?_⟩
          · rw [hw_eq, inner_smul_left, RCLike.conj_to_real] at hpos
            exact pos_of_mul_pos_right hpos ht.le
          · have h1 := hw_P x hx
            have h2 := hw_Q y hy
            rw [hw_eq, inner_smul_left, inner_smul_left, RCLike.conj_to_real] at h1 h2
            have h1' := le_of_mul_le_mul_left h1 ht
            have h2' := le_of_mul_le_mul_left h2 ht
            rw [inner_sub_right]; linarith
        have hsep_of_c : ∀ j ∈ ({j₁, j₂} : Finset κ), ∀ t : ℝ, 0 < t → w = t • (-c j) →
            ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ hPolyhedron a b, ∀ y ∈ hPolyhedron c d,
              inner ℝ (-c j) x + δ ≤ inner ℝ (-c j) y := by
          intro j _ t ht hw_eq
          refine ⟨inner ℝ (-c j) (q - p), ?_, fun x hx y hy => ?_⟩
          · rw [hw_eq, inner_smul_left, RCLike.conj_to_real] at hpos
            exact pos_of_mul_pos_right hpos ht.le
          · have h1 := hw_P x hx
            have h2 := hw_Q y hy
            rw [hw_eq, inner_smul_left, inner_smul_left, RCLike.conj_to_real] at h1 h2
            have h1' := le_of_mul_le_mul_left h1 ht
            have h2' := le_of_mul_le_mul_left h2 ht
            rw [inner_sub_right]; linarith
        have hpos_pair_reduce : ∀ (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) (s₁ s₂ : ℝ),
            0 < s₁ → 0 < s₂ → cross3 u₁ u₂ = 0 → s₁ • u₁ + s₂ • u₂ ≠ 0 →
            (∃ t : ℝ, 0 < t ∧ s₁ • u₁ + s₂ • u₂ = t • u₁) ∨
            (∃ t : ℝ, 0 < t ∧ s₁ • u₁ + s₂ • u₂ = t • u₂) := by
          intro u₁ u₂ s₁ s₂ hs₁ hs₂ hcr hne
          have hnli : ¬ LinearIndependent ℝ ![u₁, u₂] :=
            (cross3_eq_zero_iff_not_linearIndependent u₁ u₂).mp hcr
          rw [Fintype.linearIndependent_iff] at hnli
          push Not at hnli
          obtain ⟨f, hf_sum, k, hk0⟩ := hnli
          have hf_eq : f 0 • u₁ + f 1 • u₂ = 0 := by simpa [Fin.sum_univ_two] using hf_sum
          by_cases hf1 : f 1 = 0
          · have hf0 : f 0 ≠ 0 := by fin_cases k <;> simp_all
            have hu1_0 : u₁ = 0 := (smul_eq_zero.mp (by simpa [hf1] using hf_eq)).resolve_left hf0
            exact Or.inr ⟨s₂, hs₂, by simp [hu1_0]⟩
          · have h1 : f 1 • u₂ = (-f 0) • u₁ := by
              rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hf_eq
            have hu2 : u₂ = (-f 0 / f 1) • u₁ := by
              calc u₂ = (f 1)⁻¹ • (f 1 • u₂) := by rw [smul_smul, inv_mul_cancel₀ hf1, one_smul]
                _ = (f 1)⁻¹ • ((-f 0) • u₁) := by rw [h1]
                _ = (-f 0 / f 1) • u₁ := by rw [smul_smul, div_eq_mul_inv, mul_comm]
            set r : ℝ := -f 0 / f 1
            have hsum_eq : s₁ • u₁ + s₂ • u₂ = (s₁ + s₂ * r) • u₁ := by
              rw [hu2, smul_smul, add_smul]
            have hcoeff_ne : s₁ + s₂ * r ≠ 0 := by
              intro h0; apply hne; rw [hsum_eq, h0, zero_smul]
            rcases lt_or_gt_of_ne hcoeff_ne with hneg | hpos_c
            · -- `s₁ + s₂ * r < 0` implies `r < 0` and `u₁ = r⁻¹ • u₂` with `(s₂ + s₁ * r⁻¹) > 0`
              have hr_neg : r < 0 := by nlinarith
              have hr_ne : r ≠ 0 := hr_neg.ne
              have hu1 : u₁ = r⁻¹ • u₂ := by
                rw [hu2, smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
              have hsum2 : s₁ • u₁ + s₂ • u₂ = (s₁ * r⁻¹ + s₂) • u₂ := by
                rw [hu1, smul_smul, add_smul]
              have hpos2 : 0 < s₁ * r⁻¹ + s₂ := by
                have h1 : s₁ * r⁻¹ + s₂ = (s₁ + s₂ * r) * r⁻¹ := by field_simp [hr_ne]
                rw [h1]
                exact mul_pos_of_neg_of_neg hneg (inv_lt_zero.mpr hr_neg)
              exact Or.inr ⟨s₁ * r⁻¹ + s₂, hpos2, hsum2⟩
            · exact Or.inl ⟨s₁ + s₂ * r, hpos_c, hsum_eq⟩
        have hw_ne : w ≠ 0 := by
          intro hw0; rw [hw0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
        by_cases heP0 : eP = 0
        · have hw_sum : w = α i₁ • a i₁ + α i₂ • a i₂ := by
            dsimp [w]; exact Finset.sum_pair hi₁₂
          rcases hpos_pair_reduce (a i₁) (a i₂) (α i₁) (α i₂)
              (hα_pos i₁ (Finset.mem_insert_self ..))
              (hα_pos i₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..)))
              heP0 (hw_sum ▸ hw_ne) with ⟨t, ht, hwt⟩ | ⟨t, ht, hwt⟩
          · obtain ⟨δ, hδ, hsep⟩ := hsep_of_a i₁ (Finset.mem_insert_self ..) t ht (hw_sum.trans hwt)
            exact Or.inl ⟨i₁, δ, hδ, hsep⟩
          · obtain ⟨δ, hδ, hsep⟩ := hsep_of_a i₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..)) t ht (hw_sum.trans hwt)
            exact Or.inl ⟨i₂, δ, hδ, hsep⟩
        · by_cases heQ0 : eQ = 0
          · have heQ_neg : cross3 (-c j₁) (-c j₂) = 0 := by
              have : cross3 (-c j₁) (-c j₂) = cross3 (c j₁) (c j₂) := by
                ext k; fin_cases k <;> simp [cross3]
              rw [this]; exact heQ0
            have hw_sum : w = β j₁ • (-c j₁) + β j₂ • (-c j₂) := by
              rw [heq]; exact Finset.sum_pair hj₁₂
            rcases hpos_pair_reduce (-c j₁) (-c j₂) (β j₁) (β j₂)
                (hβ_pos j₁ (Finset.mem_insert_self ..))
                (hβ_pos j₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..)))
                heQ_neg (hw_sum ▸ hw_ne) with ⟨t, ht, hwt⟩ | ⟨t, ht, hwt⟩
            · obtain ⟨δ, hδ, hsep⟩ := hsep_of_c j₁ (Finset.mem_insert_self ..) t ht (hw_sum.trans hwt)
              exact Or.inr (Or.inl ⟨j₁, δ, hδ, hsep⟩)
            · obtain ⟨δ, hδ, hsep⟩ := hsep_of_c j₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..)) t ht (hw_sum.trans hwt)
              exact Or.inr (Or.inl ⟨j₂, δ, hδ, hsep⟩)
          · -- Both `eP ≠ 0` and `eQ ≠ 0`, and `cross3 eP eQ = 0`, so `eQ` is a multiple of `eP`.
            -- Hence all four vectors `a i₁, a i₂, -c j₁, -c j₂` lie in `S := (Submodule.span ℝ {eP})ᗮ`,
            -- which has `finrank ℝ S ≤ 2`!
            have hnli : ¬ LinearIndependent ℝ ![eP, eQ] :=
              (cross3_eq_zero_iff_not_linearIndependent eP eQ).mp hu0
            rw [Fintype.linearIndependent_iff] at hnli
            push Not at hnli
            obtain ⟨f, hf_sum, k, hk0⟩ := hnli
            have hf_eq : f 0 • eP + f 1 • eQ = 0 := by simpa [Fin.sum_univ_two] using hf_sum
            have hf1 : f 1 ≠ 0 := by
              intro h1
              have hf0 : f 0 ≠ 0 := by fin_cases k <;> simp_all
              exact heP0 ((smul_eq_zero.mp (by simpa [h1] using hf_eq)).resolve_left hf0)
            have heQ_eq : eQ = (-f 0 / f 1) • eP := by
              have h1 : f 1 • eQ = (-f 0) • eP := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hf_eq
              calc eQ = (f 1)⁻¹ • (f 1 • eQ) := by rw [smul_smul, inv_mul_cancel₀ hf1, one_smul]
                _ = (-f 0 / f 1) • eP := by rw [h1, smul_smul, div_eq_mul_inv, mul_comm]
            have hr_ne : (-f 0 / f 1) ≠ 0 := by
              intro h0; apply heQ0; rw [heQ_eq, h0, zero_smul]
            let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (Submodule.span ℝ {eP})ᗮ
            have hS_dim : Module.finrank ℝ S ≤ 2 := by
              have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {eP})
              have hspan_pos : Module.finrank ℝ (Submodule.span ℝ {eP}) = 1 :=
                finrank_span_singleton heP0
              rw [finrank_euclideanSpace_fin] at hadd
              change Module.finrank ℝ (Submodule.span ℝ {eP}) + Module.finrank ℝ S = 3 at hadd
              omega
            have haS : ∀ i ∈ ({i₁, i₂} : Finset ι), a i ∈ S := by
              intro i hi
              rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with hi1 | hi2
              · rw [hi1]; exact inner_cross3_left (a i₁) (a i₂)
              · rw [hi2]; exact inner_cross3_right (a i₁) (a i₂)
            have hbS : ∀ j ∈ ({j₁, j₂} : Finset κ), -c j ∈ S := by
              intro j hj
              rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_neg_right]
              have heQj : inner ℝ eQ (c j) = 0 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                rcases hj with hj1 | hj2
                · rw [hj1]; exact inner_cross3_left (c j₁) (c j₂)
                · rw [hj2]; exact inner_cross3_right (c j₁) (c j₂)
              rw [heQ_eq, inner_smul_left, RCLike.conj_to_real] at heQj
              have : inner ℝ eP (c j) = 0 := (mul_eq_zero.mp heQj).resolve_left hr_ne
              rw [this, neg_zero]
            obtain ⟨I', J', α', β', hI'_sub, hJ'_sub, hI'_ne, hJ'_ne, hcard', hα'_pos, hβ'_pos, heq', hpos'⟩ :=
              min_support_cone_inter (d := 2) S hS_dim haS hbS
                (fun i hi => (hα_pos i hi).le) (fun j hj => (hβ_pos j hj).le) heq hpos
            set w' : EuclideanSpace ℝ (Fin 3) := ∑ i ∈ I', α' i • a i
            have hw'_P : ∀ x ∈ hPolyhedron a b, inner ℝ w' x ≤ inner ℝ w' p := by
              intro x hx
              dsimp [w']
              simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_act : inner ℝ (a i) p = b i := (Finset.mem_filter.mp (hI_sub (hI'_sub hi))).2
              exact mul_le_mul_of_nonneg_left (hi_act ▸ hx i) (hα'_pos i hi).le
            have hw'_Q : ∀ y ∈ hPolyhedron c d, inner ℝ w' q ≤ inner ℝ w' y := by
              intro y hy
              rw [heq']
              simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_act : inner ℝ (c j) q = d j := (Finset.mem_filter.mp (hJ_sub (hJ'_sub hj))).2
              have hle : inner ℝ (-c j) q ≤ inner ℝ (-c j) y := by
                rw [inner_neg_left, inner_neg_left]; exact neg_le_neg (hj_act ▸ hy j)
              exact mul_le_mul_of_nonneg_left hle (hβ'_pos j hj).le
            have hI'_pos : 1 ≤ I'.card := Finset.card_pos.mpr hI'_ne
            have hJ'_pos : 1 ≤ J'.card := Finset.card_pos.mpr hJ'_ne
            rcases Nat.lt_or_ge I'.card 2 with hI'1 | hI'2
            · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : I'.card = 1)
              have hαi : 0 < α' i := hα'_pos i (Finset.mem_singleton_self i)
              have hw'_eq : w' = α' i • a i := by simp [w']
              refine Or.inl ⟨i, inner ℝ (a i) (q - p), ?_, fun x hx y hy => ?_⟩
              · rw [hw'_eq, inner_smul_left, RCLike.conj_to_real] at hpos'
                exact pos_of_mul_pos_right hpos' hαi.le
              · have h1 := hw'_P x hx; have h2 := hw'_Q y hy
                rw [hw'_eq, inner_smul_left, inner_smul_left, RCLike.conj_to_real] at h1 h2
                have h1' := le_of_mul_le_mul_left h1 hαi
                have h2' := le_of_mul_le_mul_left h2 hαi
                rw [inner_sub_right]; linarith
            · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by omega : J'.card = 1)
              have hβj : 0 < β' j := hβ'_pos j (Finset.mem_singleton_self j)
              have hw'_eq : w' = β' j • (-c j) := by
                rw [heq', Finset.sum_singleton]
              refine Or.inr (Or.inl ⟨j, inner ℝ (-c j) (q - p), ?_, fun x hx y hy => ?_⟩)
              · rw [hw'_eq, inner_smul_left, RCLike.conj_to_real] at hpos'
                exact pos_of_mul_pos_right hpos' hβj.le
              · have h1 := hw'_P x hx; have h2 := hw'_Q y hy
                rw [hw'_eq, inner_smul_left, inner_smul_left, RCLike.conj_to_real] at h1 h2
                have h1' := le_of_mul_le_mul_left h1 hβj
                have h2' := le_of_mul_le_mul_left h2 hβj
                rw [inner_sub_right]; linarith
      · -- `u ≠ 0`: since `eP` and `eQ` are linearly independent and both orthogonal to `w` and `u`,
        -- `w = t • u` for some `t ≠ 0`!
        have hw_ne : w ≠ 0 := by
          intro hw0; rw [hw0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
        have hli : LinearIndependent ℝ ![eP, eQ] :=
          not_not.mp ((cross3_eq_zero_iff_not_linearIndependent eP eQ).not.mp hu0)
        have hlin_dep : ¬ LinearIndependent ℝ ![eP, eQ, u, w] := by
          intro hli4
          have hle := hli4.fintype_card_le_finrank
          rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
          omega
        -- Actually, `cross3 eP eQ = u` and `inner ℝ eP w = 0`, `inner ℝ eQ w = 0` imply
        -- `w = t • u`! Why? Let `z := ‖u‖^2 • w - inner ℝ u w • u`. Then `z` is orthogonal to
        -- `eP`, `eQ`, AND `u`! Since `eP, eQ, u` are linearly independent in `ℝ^3`, `z = 0`!
        have hu_eP : inner ℝ eP u = 0 := by rw [real_inner_comm]; exact inner_cross3_left eP eQ
        have hu_eQ : inner ℝ eQ u = 0 := by rw [real_inner_comm]; exact inner_cross3_right eP eQ
        set z : EuclideanSpace ℝ (Fin 3) := ‖u‖ ^ 2 • w - inner ℝ u w • u
        have hz_eP : inner ℝ eP z = 0 := by
          dsimp [z]; rw [inner_sub_right, inner_smul_right, inner_smul_right, hw_eP, hu_eP]; ring
        have hz_eQ : inner ℝ eQ z = 0 := by
          dsimp [z]; rw [inner_sub_right, inner_smul_right, inner_smul_right, hw_eQ, hu_eQ]; ring
        have hz_u : inner ℝ u z = 0 := by
          dsimp [z]; rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
        -- `eP, eQ, u` span `ℝ^3` (pairwise orthogonal? No, `u ⊥ eP, u ⊥ eQ` and `eP, eQ` lin indep!)
        have hli3 : LinearIndependent ℝ ![eP, eQ, u] := by
          rw [Fintype.linearIndependent_iff]
          intro f hf
          have h1 : f 0 • eP + f 1 • eQ + f 2 • u = 0 := by simpa [Fin.sum_univ_three] using hf
          have hiu := congr_arg (inner ℝ u) h1
          have hu_eP' : inner ℝ u eP = 0 := by rw [real_inner_comm]; exact hu_eP
          have hu_eQ' : inner ℝ u eQ = 0 := by rw [real_inner_comm]; exact hu_eQ
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
            hu_eP', hu_eQ', real_inner_self_eq_norm_sq, inner_zero_right] at hiu
          have hf2 : f 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination hiu)).resolve_right
              (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0))
          rw [hf2, zero_smul, add_zero] at h1
          have h01 := (Fintype.linearIndependent_iff.mp hli) ![f 0, f 1] (by simpa [Fin.sum_univ_two] using h1)
          intro k; fin_cases k
          · exact h01 0
          · exact h01 1
          · exact hf2
        have hspan3 : Submodule.span ℝ (Set.range ![eP, eQ, u]) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_eq_card hli3, Fintype.card_fin, finrank_euclideanSpace_fin]
        have hz0 : z = 0 := by
          have hz_mem : z ∈ Submodule.span ℝ (Set.range ![eP, eQ, u]) := hspan3 ▸ Submodule.mem_top
          have hz_orth_all : ∀ y ∈ Submodule.span ℝ (Set.range ![eP, eQ, u]), inner ℝ y z = 0 := by
            intro y hy
            induction hy using Submodule.span_induction with
            | mem x hx =>
              rcases hx with ⟨k, rfl⟩
              fin_cases k
              · exact hz_eP
              · exact hz_eQ
              · exact hz_u
            | zero => simp
            | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
            | smul a x _ hx => rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]
          have hz_orth : inner ℝ z z = 0 := hz_orth_all z hz_mem
          rw [real_inner_self_eq_norm_sq] at hz_orth
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz_orth)
        have hw_eq : w = (inner ℝ u w / ‖u‖ ^ 2) • u := by
          have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
          have h1 : ‖u‖ ^ 2 • w = inner ℝ u w • u := sub_eq_zero.mp hz0
          calc w = (‖u‖ ^ 2)⁻¹ • (‖u‖ ^ 2 • w) := by rw [smul_smul, inv_mul_cancel₀ hu2, one_smul]
            _ = (‖u‖ ^ 2)⁻¹ • (inner ℝ u w • u) := by rw [h1]
            _ = (inner ℝ u w / ‖u‖ ^ 2) • u := by rw [smul_smul, div_eq_mul_inv, mul_comm]
        set t : ℝ := inner ℝ u w / ‖u‖ ^ 2
        have ht_ne : t ≠ 0 := by
          intro ht0; apply hw_ne; rw [hw_eq, ht0, zero_smul]
        rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
        · refine Or.inr (Or.inr ⟨i₁, i₂, j₁, j₂, -1, Or.inr rfl, inner ℝ ((-1 : ℝ) • u) (q - p), ?_, ?_⟩)
          · have h1 : w = (-t) • ((-1 : ℝ) • u) := by rw [hw_eq, smul_smul]; ring_nf
            rw [h1, inner_smul_left, RCLike.conj_to_real] at hpos
            exact pos_of_mul_pos_right hpos (by linarith)
          · intro x hx y hy
            have h1 := hw_P x hx
            have h2 := hw_Q y hy
            have hw1 : w = (-t) • ((-1 : ℝ) • u) := by
              rw [hw_eq, smul_smul]; ring_nf
            simp_rw [hw1, inner_smul_left, RCLike.conj_to_real] at h1 h2
            have h1' : -1 * inner ℝ u x ≤ -1 * inner ℝ u p :=
              le_of_mul_le_mul_left h1 (by linarith : 0 < -t)
            have h2' : -1 * inner ℝ u q ≤ -1 * inner ℝ u y :=
              le_of_mul_le_mul_left h2 (by linarith : 0 < -t)
            simp_rw [inner_sub_right, inner_smul_left, RCLike.conj_to_real]
            linarith
        · refine Or.inr (Or.inr ⟨i₁, i₂, j₁, j₂, 1, Or.inl rfl, inner ℝ ((1 : ℝ) • u) (q - p), ?_, ?_⟩)
          · rw [one_smul]
            have hpos' := hpos
            rw [hw_eq, inner_smul_left, RCLike.conj_to_real] at hpos'
            exact pos_of_mul_pos_right hpos' ht_pos.le
          · intro x hx y hy
            have h1 := hw_P x hx
            have h2 := hw_Q y hy
            rw [hw_eq, inner_smul_left, inner_smul_left, RCLike.conj_to_real] at h1 h2
            have h1' := le_of_mul_le_mul_left h1 ht_pos
            have h2' := le_of_mul_le_mul_left h2 ht_pos
            simp only [one_smul, inner_sub_right] at h1' h2' ⊢
            linarith

end SeparatingAxis

end
