module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Homotopy.Basic

import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Simplicial Approximation Theorem

This file formalizes the Simplicial Approximation Theorem for finite geometric simplicial
complexes in Euclidean space `EuclideanSpace ℝ (Fin N)`:

1. **Geometric simplicial complexes** (`GeometricComplex`), their geometric realization
   `carrierSet`, minimal carrier simplices `carrierSimplex`, and open stars `openStar`.
2. **Simplicial maps** (`SimplicialMap`) and their continuous piecewise-linear realizations
   `SimplicialMap.realize` via compact-to-T2 barycentric homeomorphisms and finite closed pasting.
3. **Star condition theorem** (`simplicialMap_of_starCondition`, `homotopic_realize_of_starCondition`):
   any continuous map satisfying the star condition induces a simplicial map whose realization
   is linearly homotopic to the original map.
4. **Iterated barycentric subdivision** (`sd`, `sdIter`): preserves the geometric realization
   (`carrierSet_sd`) and shrinks the mesh diameter by `d / (d + 1)` (`mesh_sd_le`).
5. **Simplicial Approximation Theorem** (`simplicial_approximation`): for any continuous map
   `f : C(K.carrierSet, L.carrierSet)`, there exists `m : ℕ` and a simplicial map
   `g : SimplicialMap (sdIter K m) L` whose realization is homotopic to `f`.
-/

namespace SimplicialApproximation

open Set Metric

public section

/-- Ambient `N`-dimensional Euclidean space. -/
abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- A finite geometric simplicial complex embedded in `Euc N`, with vertex type `V`. -/
structure GeometricComplex (V : Type*) (N : ℕ) [Fintype V] [DecidableEq V] where
  /-- The finite set of simplices (nonempty finite subsets of `V`). -/
  simplices : Finset (Finset V)
  /-- Every simplex is nonempty. -/
  nonempty_of_mem : ∀ {σ}, σ ∈ simplices → σ.Nonempty
  /-- Simplices are closed under taking nonempty faces. -/
  down_closed : ∀ {σ τ}, σ ∈ simplices → τ ⊆ σ → τ.Nonempty → τ ∈ simplices
  /-- Vertex positions in `Euc N`. -/
  pos : V → Euc N
  /-- Vertices of each simplex are affinely independent. -/
  affineIndep : ∀ {σ}, σ ∈ simplices → AffineIndependent ℝ (fun v : σ => pos v.1)
  /-- Geometric realization intersection property: `|σ| ∩ |τ| ⊆ |σ ∩ τ|`. -/
  inter_face : ∀ {σ τ}, σ ∈ simplices → τ ∈ simplices →
    convexHull ℝ (pos '' (σ : Set V)) ∩ convexHull ℝ (pos '' (τ : Set V)) ⊆
      convexHull ℝ (pos '' ((σ ∩ τ : Finset V) : Set V))

variable {V W : Type*} {N M : ℕ}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The geometric simplex `|σ|` spanned by a set of vertices `σ`. -/
def GeometricComplex.simplexHull (K : GeometricComplex V N) (σ : Finset V) : Set (Euc N) :=
  convexHull ℝ (K.pos '' (σ : Set V))

/-- The geometric realization `|K|` of a finite geometric simplicial complex `K`. -/
def GeometricComplex.carrierSet (K : GeometricComplex V N) : Set (Euc N) :=
  ⋃ σ ∈ K.simplices, K.simplexHull σ

theorem GeometricComplex.isCompact_simplexHull (K : GeometricComplex V N) (σ : Finset V) :
    IsCompact (K.simplexHull σ) :=
  (Set.Finite.image K.pos σ.finite_toSet).isCompact_convexHull ℝ

theorem GeometricComplex.isClosed_simplexHull (K : GeometricComplex V N) (σ : Finset V) :
    IsClosed (K.simplexHull σ) :=
  (K.isCompact_simplexHull σ).isClosed

theorem GeometricComplex.isCompact_carrierSet (K : GeometricComplex V N) :
    IsCompact K.carrierSet :=
  K.simplices.finite_toSet.isCompact_biUnion fun σ _ => K.isCompact_simplexHull σ

theorem GeometricComplex.isClosed_carrierSet (K : GeometricComplex V N) :
    IsClosed K.carrierSet :=
  K.isCompact_carrierSet.isClosed

theorem GeometricComplex.simplexHull_mono (K : GeometricComplex V N) {σ τ : Finset V} (h : τ ⊆ σ) :
    K.simplexHull τ ⊆ K.simplexHull σ :=
  convexHull_mono (Set.image_mono (Finset.coe_subset.mpr h))

theorem GeometricComplex.pos_mem_simplexHull (K : GeometricComplex V N) {σ : Finset V} {v : V}
    (hv : v ∈ σ) : K.pos v ∈ K.simplexHull σ :=
  subset_convexHull ℝ _ ⟨v, Finset.mem_coe.mpr hv, rfl⟩

theorem GeometricComplex.pos_mem_carrierSet (K : GeometricComplex V N) {σ : Finset V} {v : V}
    (hσ : σ ∈ K.simplices) (hv : v ∈ σ) : K.pos v ∈ K.carrierSet :=
  Set.mem_biUnion hσ (K.pos_mem_simplexHull hv)

/-- For `x ∈ |K|`, the unique minimal simplex of `K` whose geometric simplex contains `x`. -/
noncomputable def GeometricComplex.carrierSimplex (K : GeometricComplex V N) (x : Euc N) :
    Finset V :=
  open Classical in
  (K.simplices.filter (fun σ => x ∈ K.simplexHull σ)).inf id

private lemma GeometricComplex.carrierSimplex_spec (K : GeometricComplex V N) {x : Euc N}
    (hx : x ∈ K.carrierSet) :
    K.carrierSimplex x ∈ K.simplices ∧ x ∈ K.simplexHull (K.carrierSimplex x) := by
  classical
  obtain ⟨σ₀, hσ₀, hxσ₀⟩ := Set.mem_iUnion₂.mp hx
  let S := K.simplices.filter (fun σ => x ∈ K.simplexHull σ)
  have hS_ne : S.Nonempty := ⟨σ₀, Finset.mem_filter.mpr ⟨hσ₀, hxσ₀⟩⟩
  have h_ind : ∀ (T : Finset (Finset V)), T.Nonempty →
      (∀ τ ∈ T, τ ∈ K.simplices ∧ x ∈ K.simplexHull τ) →
      T.inf id ∈ K.simplices ∧ x ∈ K.simplexHull (T.inf id) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => exact absurd hT Finset.not_nonempty_empty
    | @insert τ T' hτT' ih =>
      intro h_all
      have hτ := h_all τ (Finset.mem_insert_self τ T')
      by_cases hT'_ne : T'.Nonempty
      · have h_rest := ih hT'_ne (fun ρ hρ => h_all ρ (Finset.mem_insert_of_mem hρ))
        have hx_inter : x ∈ K.simplexHull (τ ∩ T'.inf id) :=
          K.inter_face hτ.1 h_rest.1 ⟨hτ.2, h_rest.2⟩
        have h_ne_inter : (τ ∩ T'.inf id).Nonempty := by
          by_contra h_empty
          rw [Finset.not_nonempty_iff_eq_empty] at h_empty
          rw [h_empty, GeometricComplex.simplexHull, Finset.coe_empty, Set.image_empty,
            convexHull_empty] at hx_inter
          exact hx_inter
        have h_mem_inter : τ ∩ T'.inf id ∈ K.simplices :=
          K.down_closed hτ.1 Finset.inter_subset_left h_ne_inter
        simpa [Finset.inf_insert] using And.intro h_mem_inter hx_inter
      · rw [Finset.not_nonempty_iff_eq_empty] at hT'_ne
        subst hT'_ne
        simpa using hτ
  simpa [GeometricComplex.carrierSimplex, S] using
    h_ind S hS_ne (fun τ hτ => Finset.mem_filter.mp hτ)

theorem GeometricComplex.carrierSimplex_mem (K : GeometricComplex V N) {x : Euc N}
    (hx : x ∈ K.carrierSet) : K.carrierSimplex x ∈ K.simplices :=
  (K.carrierSimplex_spec hx).1

theorem GeometricComplex.mem_simplexHull_carrierSimplex (K : GeometricComplex V N) {x : Euc N}
    (hx : x ∈ K.carrierSet) : x ∈ K.simplexHull (K.carrierSimplex x) :=
  (K.carrierSimplex_spec hx).2

theorem GeometricComplex.carrierSimplex_subset (K : GeometricComplex V N) {x : Euc N} {σ : Finset V}
    (hσ : σ ∈ K.simplices) (hx : x ∈ K.simplexHull σ) : K.carrierSimplex x ⊆ σ := by
  classical
  exact Finset.inf_le (Finset.mem_filter.mpr ⟨hσ, hx⟩)

/-- The open star of a vertex `v` in `|K|`, defined as the complement in `|K|` of all
simplices not containing `v`. -/
def GeometricComplex.openStar (K : GeometricComplex V N) (v : V) : Set K.carrierSet :=
  {x | (x : Euc N) ∉ ⋃ σ ∈ K.simplices.filter (fun σ => v ∉ σ), K.simplexHull σ}

theorem GeometricComplex.isOpen_openStar (K : GeometricComplex V N) (v : V) :
    IsOpen (K.openStar v) := by
  have h_closed : IsClosed (⋃ σ ∈ K.simplices.filter (fun σ => v ∉ σ), K.simplexHull σ) :=
    (K.simplices.filter (fun σ => v ∉ σ)).finite_toSet.isClosed_biUnion fun σ _ =>
      K.isClosed_simplexHull σ
  exact h_closed.isOpen_compl.preimage continuous_subtypeVal

theorem GeometricComplex.mem_openStar_iff (K : GeometricComplex V N) (v : V)
    (x : K.carrierSet) : x ∈ K.openStar v ↔ v ∈ K.carrierSimplex x.1 := by
  constructor
  · intro hx
    by_contra hv
    apply hx
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨K.carrierSimplex_mem x.2, hv⟩)
      (K.mem_simplexHull_carrierSimplex x.2)
  · intro hv hx_union
    obtain ⟨σ, hσ_mem, hxσ⟩ := Set.mem_iUnion₂.mp hx_union
    rw [Finset.mem_filter] at hσ_mem
    exact hσ_mem.2 (K.carrierSimplex_subset hσ_mem.1 hxσ hv)

theorem GeometricComplex.openStar_covers (K : GeometricComplex V N) :
    (⋃ v : V, K.openStar v) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨v, hv⟩ := K.nonempty_of_mem (K.carrierSimplex_mem x.2)
  exact ⟨v, (K.mem_openStar_iff v x).mpr hv⟩

/-! ### Barycentric Coordinates on Simplices -/

/-- The standard probability simplex on a finite set `σ`. -/
def stdSimplex (σ : Finset V) : Set (σ → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private lemma continuous_sum_finset {X E ι : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

omit [Fintype V] [DecidableEq V] in
theorem isCompact_stdSimplex (σ : Finset V) : IsCompact (stdSimplex σ) := by
  have h_closed : IsClosed (stdSimplex σ) := by
    have h1 : IsClosed {w : σ → ℝ | ∀ i, 0 ≤ w i} := by
      rw [show {w : σ → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : σ, {w : σ → ℝ | 0 ≤ w i} by ext; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {w : σ → ℝ | ∑ i : σ, w i = 1} :=
      isClosed_eq (continuous_sum_finset Finset.univ _ fun i _ => continuous_apply i)
        continuous_const
    exact h1.inter h2
  have h_sub : stdSimplex σ ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro w ⟨hw0, hw1⟩ i _
    refine ⟨hw0 i, ?_⟩
    have := Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
    linarith
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset h_closed h_sub

private lemma sum_smul_mem_simplexHull (K : GeometricComplex V N) {σ : Finset V}
    {w : σ → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∑ i : σ, w i • K.pos i.1 ∈ K.simplexHull σ := by
  have h_cm : Finset.univ.centerMass w (fun i : σ => K.pos i.1) = ∑ i : σ, w i • K.pos i.1 :=
    Finset.univ.centerMass_eq_of_sum_1 _ hw1
  rw [← h_cm]
  exact Finset.centerMass_mem_convexHull Finset.univ (fun i _ => hw0 i) (by linarith)
    (fun i _ => ⟨i.1, Finset.mem_coe.mpr i.2, rfl⟩)

private lemma exists_stdSimplex_eq_pos {V : Type*} (pos : V → Euc N) {σ : Finset V}
    {x : Euc N} (hx : x ∈ convexHull ℝ (pos '' (σ : Set V))) :
    ∃ w ∈ stdSimplex σ, ∑ i : σ, w i • pos i.1 = x := by
  classical
  have hx' : x ∈ convexHull ℝ ((σ.image pos : Finset (Euc N)) : Set (Euc N)) := by
    simpa [Finset.coe_image] using hx
  rw [Finset.mem_convexHull] at hx'
  obtain ⟨w₀, hw₀_nonneg, hw₀_sum, hw₀_cm⟩ := hx'
  rw [Finset.centerMass_eq_of_sum_1 (σ.image pos) id hw₀_sum] at hw₀_cm
  let cnt (y : Euc N) : ℕ := (σ.filter (fun v => pos v = y)).card
  have h_cnt_pos : ∀ y ∈ σ.image pos, 0 < cnt y := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  let w : σ → ℝ := fun i => w₀ (pos i.1) / (cnt (pos i.1) : ℝ)
  refine ⟨w, ⟨fun i => ?_, ?_⟩, ?_⟩
  · exact div_nonneg (hw₀_nonneg _ (Finset.mem_image_of_mem _ i.2)) (Nat.cast_nonneg _)
  · have h_fib : ∀ y ∈ σ.image pos,
        ∑ i ∈ (Finset.univ : Finset σ).filter (fun i => pos i.1 = y), w i = w₀ y := by
      intro y hy
      have h_card : ((Finset.univ : Finset σ).filter (fun i => pos i.1 = y)).card = cnt y := by
        refine Finset.card_bij (fun i _ => i.1) (fun i hi => by
          rw [Finset.mem_filter] at hi ⊢; exact ⟨i.2, hi.2⟩)
          (fun i₁ _ i₂ _ h => Subtype.ext h)
          (fun v hv => by
            rw [Finset.mem_filter] at hv
            exact ⟨⟨v, hv.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩, rfl⟩)
      have h_const : ∀ i ∈ (Finset.univ : Finset σ).filter (fun i => pos i.1 = y),
          w i = w₀ y / (cnt y : ℝ) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        simp [w, hi.2]
      rw [Finset.sum_congr rfl h_const, Finset.sum_const, h_card, nsmul_eq_mul]
      have hc : (cnt y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (h_cnt_pos y hy).ne'
      exact mul_div_cancel₀ _ hc
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := σ.image pos)
      (g := fun i : σ => pos i.1) (f := w) (fun i _ => Finset.mem_image_of_mem _ i.2)]
    rw [Finset.sum_congr rfl h_fib, hw₀_sum]
  · have h_fib : ∀ y ∈ σ.image pos,
        ∑ i ∈ (Finset.univ : Finset σ).filter (fun i => pos i.1 = y), w i • pos i.1 =
          w₀ y • y := by
      intro y hy
      have h_card : ((Finset.univ : Finset σ).filter (fun i => pos i.1 = y)).card = cnt y := by
        refine Finset.card_bij (fun i _ => i.1) (fun i hi => by
          rw [Finset.mem_filter] at hi ⊢; exact ⟨i.2, hi.2⟩)
          (fun i₁ _ i₂ _ h => Subtype.ext h)
          (fun v hv => by
            rw [Finset.mem_filter] at hv
            exact ⟨⟨v, hv.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩, rfl⟩)
      have h_const : ∀ i ∈ (Finset.univ : Finset σ).filter (fun i => pos i.1 = y),
          w i • pos i.1 = (w₀ y / (cnt y : ℝ)) • y := by
        intro i hi
        rw [Finset.mem_filter] at hi
        simp [w, hi.2]
      rw [Finset.sum_congr rfl h_const, Finset.sum_const, h_card, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul]
      have hc : (cnt y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (h_cnt_pos y hy).ne'
      rw [mul_div_cancel₀ _ hc]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := σ.image pos)
      (g := fun i : σ => pos i.1) (f := fun i => w i • pos i.1)
      (fun i _ => Finset.mem_image_of_mem _ i.2)]
    rw [Finset.sum_congr rfl h_fib]
    simpa [id] using hw₀_cm

private lemma exists_stdSimplex_eq (K : GeometricComplex V N) {σ : Finset V}
    {x : Euc N} (hx : x ∈ K.simplexHull σ) :
    ∃ w ∈ stdSimplex σ, ∑ i : σ, w i • K.pos i.1 = x :=
  exists_stdSimplex_eq_pos K.pos hx

/-- Homeomorphism between the standard simplex `stdSimplex σ` and `K.simplexHull σ`. -/
noncomputable def GeometricComplex.homeoSimplex (K : GeometricComplex V N) {σ : Finset V}
    (hσ : σ ∈ K.simplices) : stdSimplex σ ≃ₜ K.simplexHull σ := by
  haveI : CompactSpace (stdSimplex σ) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex σ)
  let f : stdSimplex σ → K.simplexHull σ :=
    fun w => ⟨∑ i : σ, w.1 i • K.pos i.1, sum_smul_mem_simplexHull K w.2.1 w.2.2⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk
      (continuous_sum_finset Finset.univ _ fun i _ =>
        ((continuous_apply i).comp continuous_subtypeVal).smul continuous_const) _
  have hf_bij : Function.Bijective f := by
    constructor
    · intro w₁ w₂ h_eq
      apply Subtype.ext
      have h_val : ∑ i : σ, w₁.1 i • K.pos i.1 = ∑ i : σ, w₂.1 i • K.pos i.1 :=
        congrArg Subtype.val h_eq
      rw [← Finset.univ.affineCombination_eq_linear_combination _ _ w₁.2.2,
          ← Finset.univ.affineCombination_eq_linear_combination _ _ w₂.2.2] at h_val
      exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
        (fun i : σ => K.pos i.1)).1 (K.affineIndep hσ) w₁.1 w₂.1 w₁.2.2 w₂.2.2 h_val
    · rintro ⟨x, hx⟩
      obtain ⟨w, hw, hwx⟩ := exists_stdSimplex_eq K hx
      exact ⟨⟨w, hw⟩, Subtype.ext hwx⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont

/-- Continuous barycentric coordinates of `x ∈ |σ|` on a simplex `σ ∈ K.simplices`. -/
noncomputable def GeometricComplex.baryCoords (K : GeometricComplex V N) {σ : Finset V}
    (hσ : σ ∈ K.simplices) (x : K.simplexHull σ) : σ → ℝ :=
  ((K.homeoSimplex hσ).symm x).1

theorem GeometricComplex.continuous_baryCoords (K : GeometricComplex V N) {σ : Finset V}
    (hσ : σ ∈ K.simplices) : Continuous (K.baryCoords hσ) :=
  continuous_subtypeVal.comp (K.homeoSimplex hσ).symm.continuous

theorem GeometricComplex.baryCoords_nonneg (K : GeometricComplex V N) {σ : Finset V}
    (hσ : σ ∈ K.simplices) (x : K.simplexHull σ) (i : σ) : 0 ≤ K.baryCoords hσ x i :=
  ((K.homeoSimplex hσ).symm x).2.1 i

theorem GeometricComplex.baryCoords_sum (K : GeometricComplex V N) {σ : Finset V}
    (hσ : σ ∈ K.simplices) (x : K.simplexHull σ) : ∑ i : σ, K.baryCoords hσ x i = 1 :=
  ((K.homeoSimplex hσ).symm x).2.2

theorem GeometricComplex.baryCoords_eq (K : GeometricComplex V N) {σ : Finset V}
    (hσ : σ ∈ K.simplices) (x : K.simplexHull σ) :
    ∑ i : σ, K.baryCoords hσ x i • K.pos i.1 = x.1 :=
  congrArg Subtype.val ((K.homeoSimplex hσ).apply_symm_apply x)

theorem GeometricComplex.baryCoords_unique (K : GeometricComplex V N) {σ : Finset V}
    (hσ : σ ∈ K.simplices) (x : K.simplexHull σ) {w : σ → ℝ}
    (hw1 : ∑ i : σ, w i = 1) (hw_eq : ∑ i : σ, w i • K.pos i.1 = x.1) :
    w = K.baryCoords hσ x := by
  have h1 := K.baryCoords_sum hσ x
  have heq : ∑ i : σ, w i • K.pos i.1 = ∑ i : σ, K.baryCoords hσ x i • K.pos i.1 :=
    hw_eq.trans (K.baryCoords_eq hσ x).symm
  rw [← Finset.univ.affineCombination_eq_linear_combination _ _ hw1,
      ← Finset.univ.affineCombination_eq_linear_combination _ _ h1] at heq
  exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
    (fun i : σ => K.pos i.1)).1 (K.affineIndep hσ) w (K.baryCoords hσ x) hw1 h1 heq

/-! ### Simplicial Maps and Piecewise-Linear Realization -/

/-- A simplicial map from `K` to `L` is a vertex map sending every simplex of `K` to a
simplex of `L`. -/
structure SimplicialMap (K : GeometricComplex V N) (L : GeometricComplex W M) where
  /-- The underlying map on vertices. -/
  toFun : V → W
  /-- Simplices map to simplices. -/
  map_simplex : ∀ {σ}, σ ∈ K.simplices → σ.image toFun ∈ L.simplices

instance (K : GeometricComplex V N) (L : GeometricComplex W M) :
    CoeFun (SimplicialMap K L) (fun _ => V → W) := ⟨SimplicialMap.toFun⟩

private lemma baryCoords_ext_zero (K : GeometricComplex V N) {σ τ : Finset V}
    (hσ : σ ∈ K.simplices) (hτ : τ ∈ K.simplices) (hστ : τ ⊆ σ)
    (x : Euc N) (hxτ : x ∈ K.simplexHull τ) (hxσ : x ∈ K.simplexHull σ) :
    ∀ i : σ, (i.1 ∉ τ → K.baryCoords hσ ⟨x, hxσ⟩ i = 0) ∧
      (∀ hi : i.1 ∈ τ, K.baryCoords hσ ⟨x, hxσ⟩ i = K.baryCoords hτ ⟨x, hxτ⟩ ⟨i.1, hi⟩) := by
  classical
  let w : σ → ℝ := fun i => if hi : i.1 ∈ τ then K.baryCoords hτ ⟨x, hxτ⟩ ⟨i.1, hi⟩ else 0
  have h_sum_real : ∀ (g : V → ℝ),
      ∑ i : σ, (if i.1 ∈ τ then g i.1 else 0) = ∑ j : τ, g j.1 := by
    intro g
    rw [← Finset.sum_filter (p := fun i : σ => i.1 ∈ τ) (f := fun i : σ => g i.1) (s := Finset.univ)]
    refine Finset.sum_nbij (fun i => if hi : i.1 ∈ τ then ⟨i.1, hi⟩ else ⟨_, (K.nonempty_of_mem hτ).choose_spec⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
      simp only [hi₁.2, hi₂.2, ↓reduceDIte] at h
      exact Subtype.ext (congrArg (fun z : τ => z.1) h)
    · intro j _; exact ⟨⟨j.1, hστ j.2⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩),
        Subtype.ext (by dsimp only; split_ifs with h; rfl; exact absurd j.2 h)⟩
    · intro i hi
      rw [Finset.mem_filter] at hi
      split_ifs with h
      · rfl
      · exact absurd hi.2 h
  have h_sum_euc : ∀ (g : V → Euc N),
      ∑ i : σ, (if i.1 ∈ τ then g i.1 else 0) = ∑ j : τ, g j.1 := by
    intro g
    rw [← Finset.sum_filter (p := fun i : σ => i.1 ∈ τ) (f := fun i : σ => g i.1) (s := Finset.univ)]
    refine Finset.sum_nbij (fun i => if hi : i.1 ∈ τ then ⟨i.1, hi⟩ else ⟨_, (K.nonempty_of_mem hτ).choose_spec⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
      simp only [hi₁.2, hi₂.2, ↓reduceDIte] at h
      exact Subtype.ext (congrArg (fun z : τ => z.1) h)
    · intro j _; exact ⟨⟨j.1, hστ j.2⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩),
        Subtype.ext (by dsimp only; split_ifs with h; rfl; exact absurd j.2 h)⟩
    · intro i hi
      rw [Finset.mem_filter] at hi
      split_ifs with h
      · rfl
      · exact absurd hi.2 h
  have hw1 : ∑ i : σ, w i = 1 := by
    have h_eq : ∑ i : σ, w i = ∑ j : τ, K.baryCoords hτ ⟨x, hxτ⟩ j := by
      have : (∑ i : σ, w i) = ∑ i : σ, if i.1 ∈ τ then
          (fun v => if hv : v ∈ τ then K.baryCoords hτ ⟨x, hxτ⟩ ⟨v, hv⟩ else 0) i.1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 ∈ τ <;> simp [w, hi]
      rw [this, h_sum_real (fun v => if hv : v ∈ τ then K.baryCoords hτ ⟨x, hxτ⟩ ⟨v, hv⟩ else 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
    rw [h_eq, K.baryCoords_sum hτ]
  have hw_eq : ∑ i : σ, w i • K.pos i.1 = x := by
    have h_eq : ∑ i : σ, w i • K.pos i.1 =
        ∑ j : τ, K.baryCoords hτ ⟨x, hxτ⟩ j • K.pos j.1 := by
      have : (∑ i : σ, w i • K.pos i.1) = ∑ i : σ, if i.1 ∈ τ then
          (fun v => if hv : v ∈ τ then
            K.baryCoords hτ ⟨x, hxτ⟩ ⟨v, hv⟩ • K.pos v else 0) i.1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 ∈ τ <;> simp [w, hi]
      rw [this, h_sum_euc (fun v => if hv : v ∈ τ then
        K.baryCoords hτ ⟨x, hxτ⟩ ⟨v, hv⟩ • K.pos v else 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
    rw [h_eq, K.baryCoords_eq hτ]
  have hw_unique := (K.baryCoords_unique hσ ⟨x, hxσ⟩ hw1 hw_eq).symm
  intro i
  rw [hw_unique]
  constructor
  · intro hi; simp [w, hi]
  · intro hi; simp [w, hi]

/-- The affine realization of a simplicial map `φ : K → L` on a single simplex `σ ∈ K.simplices`. -/
noncomputable def SimplicialMap.realizeOnSimplex {K : GeometricComplex V N}
    {L : GeometricComplex W M} (φ : SimplicialMap K L) {σ : Finset V}
    (hσ : σ ∈ K.simplices) (x : K.simplexHull σ) : Euc M :=
  ∑ i : σ, K.baryCoords hσ x i • L.pos (φ i.1)

theorem SimplicialMap.realizeOnSimplex_mem {K : GeometricComplex V N}
    {L : GeometricComplex W M} (φ : SimplicialMap K L) {σ : Finset V}
    (hσ : σ ∈ K.simplices) (x : K.simplexHull σ) :
    φ.realizeOnSimplex hσ x ∈ L.simplexHull (σ.image φ) := by
  have h_cm : Finset.univ.centerMass (K.baryCoords hσ x) (fun i : σ => L.pos (φ i.1)) =
      φ.realizeOnSimplex hσ x :=
    Finset.univ.centerMass_eq_of_sum_1 _ (K.baryCoords_sum hσ x)
  rw [← h_cm]
  exact Finset.centerMass_mem_convexHull Finset.univ
    (fun i _ => K.baryCoords_nonneg hσ x i) (by rw [K.baryCoords_sum hσ x]; exact zero_lt_one)
    (fun i _ => ⟨φ i.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ i.2), rfl⟩)

theorem SimplicialMap.continuous_realizeOnSimplex {K : GeometricComplex V N}
    {L : GeometricComplex W M} (φ : SimplicialMap K L) {σ : Finset V}
    (hσ : σ ∈ K.simplices) : Continuous (φ.realizeOnSimplex hσ) :=
  continuous_sum_finset Finset.univ _ fun i _ =>
    ((continuous_apply i).comp (K.continuous_baryCoords hσ)).smul continuous_const

private lemma SimplicialMap.realizeOnSimplex_eq_of_subset {K : GeometricComplex V N}
    {L : GeometricComplex W M} (φ : SimplicialMap K L) {σ τ : Finset V}
    (hσ : σ ∈ K.simplices) (hτ : τ ∈ K.simplices) (hστ : τ ⊆ σ)
    (x : Euc N) (hxτ : x ∈ K.simplexHull τ) (hxσ : x ∈ K.simplexHull σ) :
    φ.realizeOnSimplex hσ ⟨x, hxσ⟩ = φ.realizeOnSimplex hτ ⟨x, hxτ⟩ := by
  classical
  have hb := baryCoords_ext_zero K hσ hτ hστ x hxτ hxσ
  dsimp only [SimplicialMap.realizeOnSimplex]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : σ => i.1 ∈ τ)]
  have h_zero : ∑ i ∈ Finset.univ.filter (fun i : σ => ¬ i.1 ∈ τ),
      K.baryCoords hσ ⟨x, hxσ⟩ i • L.pos (φ i.1) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_filter] at hi
    rw [(hb i).1 hi.2, zero_smul]
  rw [h_zero, add_zero]
  refine Finset.sum_nbij (fun i => if hi : i.1 ∈ τ then ⟨i.1, hi⟩ else ⟨_, (K.nonempty_of_mem hτ).choose_spec⟩) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
    simp only [hi₁.2, hi₂.2, ↓reduceDIte] at h
    exact Subtype.ext (congrArg (fun z : τ => z.1) h)
  · intro j _; exact ⟨⟨j.1, hστ j.2⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩),
      Subtype.ext (by dsimp only; split_ifs with h; rfl; exact absurd j.2 h)⟩
  · intro i hi
    rw [Finset.mem_filter] at hi
    split_ifs with h
    · rw [(hb i).2 h]
    · exact absurd hi.2 h

/-- The piecewise-linear geometric realization `|φ| : |K| → |L|` of a simplicial map `φ`. -/
noncomputable def SimplicialMap.realizeFun {K : GeometricComplex V N}
    {L : GeometricComplex W M} (φ : SimplicialMap K L) (x : Euc N) : Euc M :=
  open Classical in
  if hx : x ∈ K.carrierSet then
    φ.realizeOnSimplex (K.carrierSimplex_mem hx) ⟨x, K.mem_simplexHull_carrierSimplex hx⟩
  else 0

theorem SimplicialMap.realizeFun_eq_on_simplex {K : GeometricComplex V N}
    {L : GeometricComplex W M} (φ : SimplicialMap K L) {σ : Finset V}
    (hσ : σ ∈ K.simplices) {x : Euc N} (hx : x ∈ K.simplexHull σ) :
    φ.realizeFun x = φ.realizeOnSimplex hσ ⟨x, hx⟩ := by
  have hxK : x ∈ K.carrierSet := Set.mem_biUnion hσ hx
  dsimp only [SimplicialMap.realizeFun]
  split_ifs
  exact (φ.realizeOnSimplex_eq_of_subset hσ (K.carrierSimplex_mem hxK)
    (K.carrierSimplex_subset hσ hx) x (K.mem_simplexHull_carrierSimplex hxK) hx).symm

theorem SimplicialMap.realizeFun_mem {K : GeometricComplex V N}
    {L : GeometricComplex W M} (φ : SimplicialMap K L) {x : Euc N}
    (hx : x ∈ K.carrierSet) : φ.realizeFun x ∈ L.carrierSet := by
  dsimp only [SimplicialMap.realizeFun]
  split_ifs
  exact Set.mem_biUnion (φ.map_simplex (K.carrierSimplex_mem hx))
    (φ.realizeOnSimplex_mem (K.carrierSimplex_mem hx) _)

theorem SimplicialMap.continuousOn_realizeFun {K : GeometricComplex V N}
    {L : GeometricComplex W M} (φ : SimplicialMap K L) :
    ContinuousOn φ.realizeFun K.carrierSet := by
  classical
  have h_union : K.carrierSet = ⋃ σ : {σ : Finset V // σ ∈ K.simplices}, K.simplexHull σ.1 := by
    ext x
    simp [GeometricComplex.carrierSet]
  rw [h_union]
  refine (locallyFinite_of_finite _).continuousOn_iUnion (fun σ => K.isClosed_simplexHull σ.1)
    (fun σ => ?_)
  have h_sub : Continuous (fun y : K.simplexHull σ.1 => φ.realizeOnSimplex σ.2 y) :=
    φ.continuous_realizeOnSimplex σ.2
  rw [continuousOn_iff_continuous_domRestrict]
  have h_eq : (K.simplexHull σ.1).domRestrict φ.realizeFun =
      fun y : K.simplexHull σ.1 => φ.realizeOnSimplex σ.2 y := by
    funext y
    exact φ.realizeFun_eq_on_simplex σ.2 y.2
  rw [h_eq]
  exact h_sub

/-- The continuous map `|φ| : C(|K|, |L|)` induced by a simplicial map `φ : K → L`. -/
noncomputable def SimplicialMap.realize {K : GeometricComplex V N}
    {L : GeometricComplex W M} (φ : SimplicialMap K L) : C(K.carrierSet, L.carrierSet) where
  toFun x := ⟨φ.realizeFun x.1, φ.realizeFun_mem x.2⟩
  continuous_toFun :=
    Continuous.subtype_mk (φ.continuousOn_realizeFun.comp_continuous continuous_subtypeVal
      fun x => x.2) _

/-- **Star condition gives a simplicial map**: if `f : |K| → |L|` and `φ : V → W` satisfy
`f '' K.openStar v ⊆ L.openStar (φ v)` for every vertex `v`, then `φ` is a simplicial map. -/
theorem simplicialMap_of_starCondition {K : GeometricComplex V N} {L : GeometricComplex W M}
    (f : C(K.carrierSet, L.carrierSet)) (φ : V → W)
    (h_star : ∀ v : V, f '' K.openStar v ⊆ L.openStar (φ v)) :
    ∀ {σ : Finset V}, σ ∈ K.simplices → σ.image φ ∈ L.simplices := by
  intro σ hσ
  have hσ_ne := K.nonempty_of_mem hσ
  let w₀ : σ → ℝ := fun _ => (1 : ℝ) / (σ.card : ℝ)
  have hw₀_pos : ∀ i : σ, 0 < w₀ i := fun _ =>
    div_pos zero_lt_one (Nat.cast_pos.mpr hσ_ne.card_pos)
  have hw₀_sum : ∑ i : σ, w₀ i = 1 := by
    simp only [w₀, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      one_div]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hσ_ne.card_pos.ne')
  let x₀ : Euc N := ∑ i : σ, w₀ i • K.pos i.1
  have hx₀_hull : x₀ ∈ K.simplexHull σ :=
    sum_smul_mem_simplexHull K (fun i => (hw₀_pos i).le) hw₀_sum
  have hx₀_K : x₀ ∈ K.carrierSet := Set.mem_biUnion hσ hx₀_hull
  have h_car_eq : K.carrierSimplex x₀ = σ := by
    refine Finset.Subset.antisymm (K.carrierSimplex_subset hσ hx₀_hull) fun v hv => ?_
    by_contra hv_not
    have hb := baryCoords_ext_zero K hσ (K.carrierSimplex_mem hx₀_K)
      (K.carrierSimplex_subset hσ hx₀_hull) x₀ (K.mem_simplexHull_carrierSimplex hx₀_K) hx₀_hull
    have h_eq_w₀ := K.baryCoords_unique hσ ⟨x₀, hx₀_hull⟩ hw₀_sum rfl
    have h_zero := (hb ⟨v, hv⟩).1 hv_not
    rw [← h_eq_w₀] at h_zero
    exact (hw₀_pos ⟨v, hv⟩).ne' h_zero
  have h_sub_car : σ.image φ ⊆ L.carrierSimplex (f ⟨x₀, hx₀_K⟩).1 := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have hx₀_star : ⟨x₀, hx₀_K⟩ ∈ K.openStar v := by
      rw [K.mem_openStar_iff, h_car_eq]; exact hv
    have hfx_star : f ⟨x₀, hx₀_K⟩ ∈ L.openStar (φ v) :=
      h_star v ⟨⟨x₀, hx₀_K⟩, hx₀_star, rfl⟩
    exact (L.mem_openStar_iff (φ v) _).mp hfx_star
  have h_im_ne : (σ.image φ).Nonempty := Finset.Nonempty.image hσ_ne φ
  exact L.down_closed (L.carrierSimplex_mem (f ⟨x₀, hx₀_K⟩).2) h_sub_car h_im_ne

/-- **Linear homotopy from star condition**: under the star condition, `f` is homotopic to
the geometric realization `|φ|` via straight-line interpolation inside `|L|`. -/
theorem homotopic_realize_of_starCondition {K : GeometricComplex V N} {L : GeometricComplex W M}
    (f : C(K.carrierSet, L.carrierSet)) (g : SimplicialMap K L)
    (h_star : ∀ v : V, f '' K.openStar v ⊆ L.openStar (g v)) :
    ContinuousMap.Homotopic f g.realize := by
  have h_mem : ∀ p : unitInterval × K.carrierSet,
      (1 - (p.1 : ℝ)) • (f p.2).1 + (p.1 : ℝ) • (g.realize p.2).1 ∈ L.carrierSet := by
    intro p
    let x := p.2
    let σ := K.carrierSimplex x.1
    have hσ : σ ∈ K.simplices := K.carrierSimplex_mem x.2
    have hxσ : x.1 ∈ K.simplexHull σ := K.mem_simplexHull_carrierSimplex x.2
    have h_sub_car : σ.image g ⊆ L.carrierSimplex (f x).1 := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      have hx_star : x ∈ K.openStar v := (K.mem_openStar_iff v x).mpr hv
      have hfx_star : f x ∈ L.openStar (g v) := h_star v ⟨x, hx_star, rfl⟩
      exact (L.mem_openStar_iff (g v) (f x)).mp hfx_star
    have hg_mem_car : (g.realize x).1 ∈ L.simplexHull (L.carrierSimplex (f x).1) := by
      have hg_eq : (g.realize x).1 = g.realizeOnSimplex hσ ⟨x.1, hxσ⟩ :=
        g.realizeFun_eq_on_simplex hσ hxσ
      rw [hg_eq]
      exact L.simplexHull_mono h_sub_car (g.realizeOnSimplex_mem hσ ⟨x.1, hxσ⟩)
    have hf_mem_car : (f x).1 ∈ L.simplexHull (L.carrierSimplex (f x).1) :=
      L.mem_simplexHull_carrierSimplex (f x).2
    have h_conv : Convex ℝ (L.simplexHull (L.carrierSimplex (f x).1)) := convex_convexHull ℝ _
    have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
    have ht1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
    have h_comb := h_conv hf_mem_car hg_mem_car ht1 ht0 (by ring)
    exact Set.mem_biUnion (L.carrierSimplex_mem (f x).2) h_comb
  refine ⟨{
    toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (f p.2).1 + (p.1 : ℝ) • (g.realize p.2).1, h_mem p⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_subtypeVal.comp (f.continuous.comp continuous_snd))).add
        ((continuous_subtypeVal.comp continuous_fst).smul
          (continuous_subtypeVal.comp (g.realize.continuous.comp continuous_snd)))
    map_zero_left := fun x => by ext; simp
    map_one_left := fun x => by ext; simp
  }⟩

/-! ### Mesh Diameter and Barycentric Subdivision -/

/-- The mesh diameter of a finite geometric simplicial complex `K`: the maximum edge length
over all simplices of `K` (and `0` if `K` has no simplices). -/
noncomputable def GeometricComplex.mesh (K : GeometricComplex V N) : ℝ :=
  ((K.simplices.sup (fun σ => σ.sup (fun u => σ.sup (fun v => nnDist (K.pos u) (K.pos v)))) : NNReal) : ℝ)

theorem GeometricComplex.mesh_nonneg (K : GeometricComplex V N) : 0 ≤ K.mesh :=
  NNReal.coe_nonneg _

theorem GeometricComplex.dist_le_mesh (K : GeometricComplex V N) {σ : Finset V}
    (hσ : σ ∈ K.simplices) {u v : V} (hu : u ∈ σ) (hv : v ∈ σ) :
    dist (K.pos u) (K.pos v) ≤ K.mesh := by
  have h1 : nnDist (K.pos u) (K.pos v) ≤ σ.sup (fun v => nnDist (K.pos u) (K.pos v)) :=
    Finset.le_sup (f := fun v => nnDist (K.pos u) (K.pos v)) hv
  have h2 : σ.sup (fun v => nnDist (K.pos u) (K.pos v)) ≤
      σ.sup (fun u => σ.sup (fun v => nnDist (K.pos u) (K.pos v))) :=
    Finset.le_sup (f := fun u => σ.sup (fun v => nnDist (K.pos u) (K.pos v))) hu
  have h3 : σ.sup (fun u => σ.sup (fun v => nnDist (K.pos u) (K.pos v))) ≤
      K.simplices.sup (fun σ => σ.sup (fun u => σ.sup (fun v => nnDist (K.pos u) (K.pos v)))) :=
    Finset.le_sup (f := fun σ => σ.sup (fun u => σ.sup (fun v => nnDist (K.pos u) (K.pos v)))) hσ
  exact_mod_cast le_trans h1 (le_trans h2 h3)

private lemma sum_sub_sum_smul {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (p : ι → E) (w t : ι → ℝ) (hw : ∑ i ∈ s, w i = 1) (ht : ∑ j ∈ s, t j = 1) :
    (∑ i ∈ s, w i • p i) - (∑ j ∈ s, t j • p j) =
      ∑ i ∈ s, ∑ j ∈ s, (w i * t j) • (p i - p j) := by
  have h1 : (∑ i ∈ s, w i • p i) - (∑ j ∈ s, t j • p j) =
      ∑ i ∈ s, w i • (p i - ∑ j ∈ s, t j • p j) := by
    have h_sub : (∑ i ∈ s, w i • (p i - ∑ j ∈ s, t j • p j)) =
        (∑ i ∈ s, w i • p i) - (∑ i ∈ s, w i • ∑ j ∈ s, t j • p j) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [h_sub, ← Finset.sum_smul, hw, one_smul]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : p i - ∑ j ∈ s, t j • p j = ∑ j ∈ s, t j • (p i - p j) := by
    have h_sub : (∑ j ∈ s, t j • (p i - p j)) =
        (∑ j ∈ s, t j • p i) - (∑ j ∈ s, t j • p j) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [h_sub, ← Finset.sum_smul, ht, one_smul]
  rw [h2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]

theorem GeometricComplex.dist_simplexHull_le_mesh (K : GeometricComplex V N) {σ : Finset V}
    (hσ : σ ∈ K.simplices) {x y : Euc N} (hx : x ∈ K.simplexHull σ)
    (hy : y ∈ K.simplexHull σ) : dist x y ≤ K.mesh := by
  obtain ⟨w, hw, rfl⟩ := exists_stdSimplex_eq K hx
  obtain ⟨t, ht, rfl⟩ := exists_stdSimplex_eq K hy
  have h_eq := sum_sub_sum_smul Finset.univ (fun i : σ => K.pos i.1) w t hw.2 ht.2
  rw [dist_eq_norm, h_eq]
  calc ‖∑ i : σ, ∑ j : σ, (w i * t j) • (K.pos i.1 - K.pos j.1)‖
      ≤ ∑ i : σ, ‖∑ j : σ, (w i * t j) • (K.pos i.1 - K.pos j.1)‖ := norm_sum_le _ _
    _ ≤ ∑ i : σ, ∑ j : σ, ‖(w i * t j) • (K.pos i.1 - K.pos j.1)‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ = ∑ i : σ, ∑ j : σ, (w i * t j) * dist (K.pos i.1) (K.pos j.1) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hw.1 i) (ht.1 j)), dist_eq_norm]
    _ ≤ ∑ i : σ, ∑ j : σ, (w i * t j) * K.mesh := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (K.dist_le_mesh hσ i.2 j.2)
          (mul_nonneg (hw.1 i) (ht.1 j))
    _ = K.mesh := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ht.2, mul_one, hw.2, one_mul]

theorem GeometricComplex.dist_le_mesh_of_mem_openStar (K : GeometricComplex V N) {v : V}
    {x : K.carrierSet} (hx : x ∈ K.openStar v) : dist x.1 (K.pos v) ≤ K.mesh :=
  K.dist_simplexHull_le_mesh (K.carrierSimplex_mem x.2) (K.mem_simplexHull_carrierSimplex x.2)
    (K.pos_mem_simplexHull ((K.mem_openStar_iff v x).mp hx))

/-- Vertices of the first barycentric subdivision `sd K` are the simplices of `K`. -/
abbrev SdVertex (K : GeometricComplex V N) := {σ : Finset V // σ ∈ K.simplices}

/-- Barycenter of a simplex `σ` in `K`. -/
noncomputable def sdPos (K : GeometricComplex V N) (σ : SdVertex K) : Euc N :=
  ∑ v ∈ σ.1, ((1 : ℝ) / (σ.1.card : ℝ)) • K.pos v

theorem sdPos_eq_sum (K : GeometricComplex V N) (σ : SdVertex K) :
    sdPos K σ = ∑ v ∈ σ.1, ((1 : ℝ) / (σ.1.card : ℝ)) • K.pos v := by
  rfl

theorem sdPos_mem_simplexHull (K : GeometricComplex V N) (σ : SdVertex K) :
    sdPos K σ ∈ K.simplexHull σ.1 := by
  have h_ne := K.nonempty_of_mem σ.2
  have h_sum : ∑ _v ∈ σ.1, ((1 : ℝ) / (σ.1.card : ℝ)) = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h_ne.card_pos.ne')
  have h_cm : σ.1.centerMass (fun _ => (1 : ℝ) / (σ.1.card : ℝ)) K.pos = sdPos K σ :=
    σ.1.centerMass_eq_of_sum_1 K.pos h_sum
  rw [← h_cm]
  exact Finset.centerMass_mem_convexHull σ.1
    (fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)) (by linarith)
    (fun v hv => ⟨v, Finset.mem_coe.mpr hv, rfl⟩)

/-- A chain of simplices in `K` (totally ordered by inclusion). -/
def IsChain {K : GeometricComplex V N} (C : Finset (SdVertex K)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a.1 ⊆ b.1 ∨ b.1 ⊆ a.1

private lemma isChain_exists_max {K : GeometricComplex V N} (C : Finset (SdVertex K)) (hC : IsChain C)
    (h_ne : C.Nonempty) : ∃ a_max ∈ C, ∀ a ∈ C, a.1 ⊆ a_max.1 := by
  obtain ⟨a_max, ha_max, h_card⟩ := C.exists_max_image (fun a => a.1.card) h_ne
  refine ⟨a_max, ha_max, fun a ha => ?_⟩
  rcases hC a ha a_max ha_max with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (h_card a ha)).symm.subset

private lemma affineIndependent_iff_sum_eq_zero {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] [Nonempty ι] (p : ι → E) :
    AffineIndependent ℝ p ↔
      ∀ (w : ι → ℝ), (∑ i, w i = 0) → (∑ i, w i • p i = 0) → w = 0 := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ p]
  constructor
  · intro h w hw0 hwp
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let w₁ : ι → ℝ := Pi.single i₀ 1
    let w₂ : ι → ℝ := fun i => w₁ i + w i
    have hw₁ : ∑ i, w₁ i = 1 := by simp [w₁]
    have hw₂ : ∑ i, w₂ i = 1 := by simp [w₂, Finset.sum_add_distrib, hw₁, hw0]
    have heq : Finset.univ.affineCombination ℝ p w₁ = Finset.univ.affineCombination ℝ p w₂ := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw₁,
          Finset.univ.affineCombination_eq_linear_combination _ _ hw₂]
      simp only [w₂, add_smul, Finset.sum_add_distrib, hwp, add_zero]
    have h12 := h w₁ w₂ hw₁ hw₂ heq
    ext i
    have hi := congrFun h12 i
    dsimp only [w₂] at hi
    change w i = 0
    linarith
  · intro h w₁ w₂ hw₁ hw₂ heq
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw₁,
        Finset.univ.affineCombination_eq_linear_combination _ _ hw₂] at heq
    have hw0 : ∑ i, (w₁ i - w₂ i) = 0 := by
      simp [Finset.sum_sub_distrib, hw₁, hw₂]
    have hwp : ∑ i, (w₁ i - w₂ i) • p i = 0 := by
      simp [sub_smul, Finset.sum_sub_distrib, heq]
    have h_zero := h (fun i => w₁ i - w₂ i) hw0 hwp
    ext i
    have hi := congrFun h_zero i
    dsimp only [Pi.zero_apply] at hi
    linarith

private lemma sd_affineIndep (K : GeometricComplex V N) (C : Finset (SdVertex K))
    (hC : IsChain C) : AffineIndependent ℝ (fun a : C => sdPos K a.1) := by
  classical
  by_cases hC_empty : C = ∅
  · subst hC_empty
    rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
    intro w₁ w₂ hw₁ _ _; ext a; exact absurd a.2 (Finset.notMem_empty _)
  have hC_ne : C.Nonempty := Finset.ne_empty_iff_nonempty.mp hC_empty
  have : Nonempty C := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
  rw [affineIndependent_iff_sum_eq_zero]
  intro w hw_sum hw_comb
  by_contra hw_ne
  change w ≠ 0 at hw_ne
  rw [Function.ne_iff] at hw_ne
  let S : Finset C := Finset.univ.filter (fun a => w a ≠ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨a, ha⟩ := hw_ne
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  have hS_chain : IsChain (S.image Subtype.val) := by
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    exact hC a.1 a.2 b.1 b.2
  obtain ⟨a_max_val, ha_max_mem, ha_max_le⟩ :=
    isChain_exists_max _ hS_chain (Finset.Nonempty.image hS_ne Subtype.val)
  obtain ⟨a_max, ha_max_S, rfl⟩ := Finset.mem_image.mp ha_max_mem
  have ha_max_w : w a_max ≠ 0 := (Finset.mem_filter.mp ha_max_S).2
  have h_exists_v : ∃ v ∈ a_max.1.1, ∀ a ∈ S, a ≠ a_max → v ∉ a.1.1 := by
    by_cases h_rest : (S.erase a_max).Nonempty
    · obtain ⟨a_prev, ha_prev_mem, ha_prev_card⟩ :=
        (S.erase a_max).exists_max_image (fun a => a.1.1.card) h_rest
      have ha_prev_S : a_prev ∈ S := (Finset.mem_erase.mp ha_prev_mem).2
      have ha_prev_ne : a_prev ≠ a_max := (Finset.mem_erase.mp ha_prev_mem).1
      have h_sub : a_prev.1.1 ⊆ a_max.1.1 :=
        ha_max_le a_prev.1 (Finset.mem_image_of_mem _ ha_prev_S)
      have h_ssub : a_prev.1.1 ⊂ a_max.1.1 := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨h_sub, fun h_eq => ha_prev_ne ?_⟩
        exact Subtype.ext (Subtype.ext h_eq)
      obtain ⟨v, hv_max, hv_not_prev⟩ := Finset.exists_of_ssubset h_ssub
      refine ⟨v, hv_max, fun a ha ha_ne hv_a => ?_⟩
      have ha_erase : a ∈ S.erase a_max := Finset.mem_erase.mpr ⟨ha_ne, ha⟩
      rcases hC a.1 a.2 a_prev.1 a_prev.2 with h1 | h2
      · exact hv_not_prev (h1 hv_a)
      · have h_eq := Finset.eq_of_subset_of_card_le h2 (ha_prev_card a ha_erase)
        rw [← h_eq] at hv_a
        exact hv_not_prev hv_a
    · rw [Finset.not_nonempty_iff_eq_empty] at h_rest
      obtain ⟨v, hv⟩ := K.nonempty_of_mem a_max.1.2
      refine ⟨v, hv, fun a ha ha_ne => ?_⟩
      exfalso
      have : a ∈ S.erase a_max := Finset.mem_erase.mpr ⟨ha_ne, ha⟩
      rw [h_rest] at this
      exact Finset.notMem_empty a this
  obtain ⟨v, hv_max, hv_unique⟩ := h_exists_v
  let c : a_max.1.1 → ℝ := fun u =>
    ∑ a ∈ S, if u.1 ∈ a.1.1 then w a / (a.1.1.card : ℝ) else 0
  have hc_sum : ∑ u : a_max.1.1, c u = 0 := by
    calc ∑ u : a_max.1.1, c u
        = ∑ a ∈ S, ∑ u : a_max.1.1, (if u.1 ∈ a.1.1 then w a / (a.1.1.card : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ a ∈ S, w a := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have h_sub : a.1.1 ⊆ a_max.1.1 := ha_max_le a.1 (Finset.mem_image_of_mem _ ha)
          have h_cnt : (Finset.univ.filter (fun u : a_max.1.1 => u.1 ∈ a.1.1)).card = a.1.1.card := by
            refine Finset.card_bij (fun u _ => u.1) (fun u hu => (Finset.mem_filter.mp hu).2)
              (fun u₁ _ u₂ _ h => Subtype.ext h)
              (fun x hx => ⟨⟨x, h_sub hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
          rw [← Finset.sum_filter, Finset.sum_const, h_cnt, nsmul_eq_mul]
          exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (K.nonempty_of_mem a.1.2).card_pos.ne')
      _ = ∑ a : C, w a := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
          rw [Finset.mem_filter, not_and, not_not] at ha
          exact ha (Finset.mem_univ a)
      _ = 0 := hw_sum
  have hc_comb : ∑ u : a_max.1.1, c u • K.pos u.1 = 0 := by
    have h_swap : ∑ u : a_max.1.1, c u • K.pos u.1 =
        ∑ a ∈ S, w a • sdPos K a.1 := by
      calc ∑ u : a_max.1.1, c u • K.pos u.1
          = ∑ u : a_max.1.1, ∑ a ∈ S,
              (if u.1 ∈ a.1.1 then w a / (a.1.1.card : ℝ) else 0) • K.pos u.1 := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_smul
        _ = ∑ a ∈ S, ∑ u : a_max.1.1,
              (if u.1 ∈ a.1.1 then w a / (a.1.1.card : ℝ) else 0) • K.pos u.1 := Finset.sum_comm
        _ = ∑ a ∈ S, w a • sdPos K a.1 := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have h_sub : a.1.1 ⊆ a_max.1.1 := ha_max_le a.1 (Finset.mem_image_of_mem _ ha)
            rw [sdPos_eq_sum, Finset.smul_sum]
            have h_eq1 : (∑ u : a_max.1.1,
                (if u.1 ∈ a.1.1 then w a / (a.1.1.card : ℝ) else 0) • K.pos u.1) =
                ∑ u ∈ Finset.univ.filter (fun u : a_max.1.1 => u.1 ∈ a.1.1),
                  (w a / (a.1.1.card : ℝ)) • K.pos u.1 := by
              simp_rw [ite_smul, zero_smul]
              rw [← Finset.sum_filter]
            rw [h_eq1]
            refine Finset.sum_nbij (fun u => u.1) (fun u hu => (Finset.mem_filter.mp hu).2)
              (fun u₁ _ u₂ _ h => Subtype.ext h)
              (fun x hx => ⟨⟨x, h_sub hx⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩), rfl⟩)
              (fun u _ => by rw [smul_smul, mul_one_div])
    rw [h_swap]
    have h_full : ∑ a ∈ S, w a • sdPos K a.1 = ∑ a : C, w a • sdPos K a.1 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
      rw [Finset.mem_filter, not_and, not_not] at ha
      rw [ha (Finset.mem_univ a), zero_smul]
    rw [h_full, hw_comb]
  have : Nonempty a_max.1.1 := by
    obtain ⟨v₀, hv₀⟩ := K.nonempty_of_mem a_max.1.2
    exact ⟨⟨v₀, hv₀⟩⟩
  have hc_zero := congrFun ((affineIndependent_iff_sum_eq_zero (fun u : a_max.1.1 => K.pos u.1)).mp
    (K.affineIndep a_max.1.2) c hc_sum hc_comb) ⟨v, hv_max⟩
  dsimp only [Pi.zero_apply] at hc_zero
  have hc_val : c ⟨v, hv_max⟩ = w a_max / (a_max.1.1.card : ℝ) := by
    dsimp only [c]
    rw [Finset.sum_eq_single a_max]
    · simp [hv_max]
    · intro a ha ha_ne
      simp [hv_unique a ha ha_ne]
    · intro h; exact absurd ha_max_S h
  rw [hc_val, div_eq_zero_iff] at hc_zero
  rcases hc_zero with h_w0 | h_card0
  · exact ha_max_w h_w0
  · exact (Nat.cast_ne_zero.mpr (K.nonempty_of_mem a_max.1.2).card_pos.ne') h_card0

private lemma chain_weights_unique (K : GeometricComplex V N) :
    ∀ (n : ℕ) (A₁ A₂ : Finset (SdVertex K)) (α β : SdVertex K → ℝ),
      A₁.card = n → IsChain A₁ → IsChain A₂ →
      (∀ a ∈ A₁, 0 < α a) → (∀ b ∈ A₂, 0 < β b) →
      (∀ v : V, (∑ a ∈ A₁, if v ∈ a.1 then α a / (a.1.card : ℝ) else 0) =
        (∑ b ∈ A₂, if v ∈ b.1 then β b / (b.1.card : ℝ) else 0)) →
      A₁ = A₂ ∧ ∀ a ∈ A₁, α a = β a := by
  intro n
  induction n with
  | zero =>
    intro A₁ A₂ α β h_card _ _ _ hβ h_eq
    rw [Finset.card_eq_zero] at h_card
    subst h_card
    have hA₂ : A₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      obtain ⟨v, hv⟩ := K.nonempty_of_mem b.2
      have h_pos : 0 < β b / (b.1.card : ℝ) :=
        div_pos (hβ b hb) (Nat.cast_pos.mpr (K.nonempty_of_mem b.2).card_pos)
      have h_le : β b / (b.1.card : ℝ) ≤ ∑ b' ∈ A₂, if v ∈ b'.1 then β b' / (b'.1.card : ℝ) else 0 := by
        have h_nonneg : ∀ b' ∈ A₂, 0 ≤ if v ∈ b'.1 then β b' / (b'.1.card : ℝ) else 0 := by
          intro b' hb'
          split_ifs
          · exact (div_pos (hβ b' hb') (Nat.cast_pos.mpr (K.nonempty_of_mem b'.2).card_pos)).le
          · exact le_rfl
        have := Finset.single_le_sum h_nonneg hb
        simpa [hv] using this
      have hv_eq := h_eq v
      simp only [Finset.sum_empty] at hv_eq
      linarith
    subst hA₂
    exact ⟨rfl, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | succ n ih =>
    intro A₁ A₂ α β h_card hC₁ hC₂ hα hβ h_eq
    have hA₁_ne : A₁.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₁, ha₁, ha₁_max⟩ := isChain_exists_max A₁ hC₁ hA₁_ne
    have hA₂_ne : A₂.Nonempty := by
      obtain ⟨v₀, hv₀⟩ := K.nonempty_of_mem a₁.2
      have h_pos : 0 < ∑ a ∈ A₁, if v₀ ∈ a.1 then α a / (a.1.card : ℝ) else 0 := by
        have h_nonneg : ∀ a ∈ A₁, 0 ≤ if v₀ ∈ a.1 then α a / (a.1.card : ℝ) else 0 := by
          intro a ha
          split_ifs
          · exact (div_pos (hα a ha) (Nat.cast_pos.mpr (K.nonempty_of_mem a.2).card_pos)).le
          · exact le_rfl
        have h_single := Finset.single_le_sum h_nonneg ha₁
        simp only [hv₀, ↓reduceIte] at h_single
        have h1 : 0 < α a₁ / (a₁.1.card : ℝ) :=
          div_pos (hα a₁ ha₁) (Nat.cast_pos.mpr (K.nonempty_of_mem a₁.2).card_pos)
        linarith
      rw [h_eq v₀] at h_pos
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      rw [h_empty, Finset.sum_empty] at h_pos
      exact lt_irrefl 0 h_pos
    obtain ⟨b₁, hb₁, hb₁_max⟩ := isChain_exists_max A₂ hC₂ hA₂_ne
    have h_sets_eq : a₁.1 = b₁.1 := by
      ext v
      have h_iff₁ : v ∈ a₁.1 ↔ 0 < ∑ a ∈ A₁, if v ∈ a.1 then α a / (a.1.card : ℝ) else 0 := by
        constructor
        · intro hv
          have h_nonneg : ∀ a ∈ A₁, 0 ≤ if v ∈ a.1 then α a / (a.1.card : ℝ) else 0 := by
            intro a ha
            split_ifs
            · exact (div_pos (hα a ha) (Nat.cast_pos.mpr (K.nonempty_of_mem a.2).card_pos)).le
            · exact le_rfl
          have h_single := Finset.single_le_sum h_nonneg ha₁
          simp only [hv, ↓reduceIte] at h_single
          have h1 : 0 < α a₁ / (a₁.1.card : ℝ) :=
            div_pos (hα a₁ ha₁) (Nat.cast_pos.mpr (K.nonempty_of_mem a₁.2).card_pos)
          linarith
        · intro h_pos
          by_contra hv
          have h_zero : ∑ a ∈ A₁, (if v ∈ a.1 then α a / (a.1.card : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun a ha => ?_
            split_ifs with h
            · exact absurd (ha₁_max a ha h) hv
            · rfl
          linarith
      have h_iff₂ : v ∈ b₁.1 ↔ 0 < ∑ b ∈ A₂, if v ∈ b.1 then β b / (b.1.card : ℝ) else 0 := by
        constructor
        · intro hv
          have h_nonneg : ∀ b ∈ A₂, 0 ≤ if v ∈ b.1 then β b / (b.1.card : ℝ) else 0 := by
            intro b hb
            split_ifs
            · exact (div_pos (hβ b hb) (Nat.cast_pos.mpr (K.nonempty_of_mem b.2).card_pos)).le
            · exact le_rfl
          have h_single := Finset.single_le_sum h_nonneg hb₁
          simp only [hv, ↓reduceIte] at h_single
          have h1 : 0 < β b₁ / (b₁.1.card : ℝ) :=
            div_pos (hβ b₁ hb₁) (Nat.cast_pos.mpr (K.nonempty_of_mem b₁.2).card_pos)
          linarith
        · intro h_pos
          by_contra hv
          have h_zero : ∑ b ∈ A₂, (if v ∈ b.1 then β b / (b.1.card : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun b hb => ?_
            split_ifs with h
            · exact absurd (hb₁_max b hb h) hv
            · rfl
          linarith
      rw [h_iff₁, h_eq v, ← h_iff₂]
    have ha₁b₁ : a₁ = b₁ := Subtype.ext h_sets_eq
    subst ha₁b₁
    have h_val_eq : α a₁ = β a₁ := by
      have h_min₁ : ∃ v ∈ a₁.1, (∑ a ∈ A₁, if v ∈ a.1 then α a / (a.1.card : ℝ) else 0) =
          α a₁ / (a₁.1.card : ℝ) := by
        by_cases h_er : (A₁.erase a₁).Nonempty
        · obtain ⟨a_prev, ha_prev, h_prev_max⟩ :=
            isChain_exists_max (A₁.erase a₁) (fun x hx y hy =>
              hC₁ x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)) h_er
          have h_ssub : a_prev.1 ⊂ a₁.1 :=
            Finset.ssubset_iff_subset_ne.mpr ⟨ha₁_max a_prev (Finset.mem_of_mem_erase ha_prev),
              fun h => (Finset.mem_erase.mp ha_prev).1 (Subtype.ext h)⟩
          obtain ⟨v, hv₁, hv_not⟩ := Finset.exists_of_ssubset h_ssub
          refine ⟨v, hv₁, ?_⟩
          rw [Finset.sum_eq_single a₁]
          · simp only [hv₁, ↓reduceIte]
          · intro a ha ha_ne
            split_ifs with h
            · exact absurd (h_prev_max a (Finset.mem_erase.mpr ⟨ha_ne, ha⟩) h) hv_not
            · rfl
          · intro h; exact absurd ha₁ h
        · rw [Finset.not_nonempty_iff_eq_empty] at h_er
          obtain ⟨v, hv₁⟩ := K.nonempty_of_mem a₁.2
          refine ⟨v, hv₁, ?_⟩
          rw [Finset.sum_eq_single a₁]
          · simp only [hv₁, ↓reduceIte]
          · intro a ha ha_ne
            exfalso
            have := Finset.mem_erase.mpr ⟨ha_ne, ha⟩
            rw [h_er] at this
            exact Finset.notMem_empty a this
          · intro h; exact absurd ha₁ h
      have h_min₂ : ∃ v ∈ a₁.1, (∑ b ∈ A₂, if v ∈ b.1 then β b / (b.1.card : ℝ) else 0) =
          β a₁ / (a₁.1.card : ℝ) := by
        by_cases h_er : (A₂.erase a₁).Nonempty
        · obtain ⟨b_prev, hb_prev, h_prev_max⟩ :=
            isChain_exists_max (A₂.erase a₁) (fun x hx y hy =>
              hC₂ x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)) h_er
          have h_ssub : b_prev.1 ⊂ a₁.1 :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hb₁_max b_prev (Finset.mem_of_mem_erase hb_prev),
              fun h => (Finset.mem_erase.mp hb_prev).1 (Subtype.ext h)⟩
          obtain ⟨v, hv₁, hv_not⟩ := Finset.exists_of_ssubset h_ssub
          refine ⟨v, hv₁, ?_⟩
          rw [Finset.sum_eq_single a₁]
          · simp only [hv₁, ↓reduceIte]
          · intro b hb hb_ne
            split_ifs with h
            · exact absurd (h_prev_max b (Finset.mem_erase.mpr ⟨hb_ne, hb⟩) h) hv_not
            · rfl
          · intro h; exact absurd hb₁ h
        · rw [Finset.not_nonempty_iff_eq_empty] at h_er
          obtain ⟨v, hv₁⟩ := K.nonempty_of_mem a₁.2
          refine ⟨v, hv₁, ?_⟩
          rw [Finset.sum_eq_single a₁]
          · simp only [hv₁, ↓reduceIte]
          · intro b hb hb_ne
            exfalso
            have := Finset.mem_erase.mpr ⟨hb_ne, hb⟩
            rw [h_er] at this
            exact Finset.notMem_empty b this
          · intro h; exact absurd hb₁ h
      obtain ⟨v₁, hv₁, hv₁_eq⟩ := h_min₁
      obtain ⟨v₂, hv₂, hv₂_eq⟩ := h_min₂
      have h_le₁ : β a₁ / (a₁.1.card : ℝ) ≤ α a₁ / (a₁.1.card : ℝ) := by
        have h_nonneg : ∀ b ∈ A₂, 0 ≤ if v₁ ∈ b.1 then β b / (b.1.card : ℝ) else 0 := by
          intro b hb
          split_ifs
          · exact (div_pos (hβ b hb) (Nat.cast_pos.mpr (K.nonempty_of_mem b.2).card_pos)).le
          · exact le_rfl
        have h_s := Finset.single_le_sum h_nonneg hb₁
        simp only [hv₁, ↓reduceIte] at h_s
        rw [← h_eq v₁, hv₁_eq] at h_s
        exact h_s
      have h_le₂ : α a₁ / (a₁.1.card : ℝ) ≤ β a₁ / (a₁.1.card : ℝ) := by
        have h_nonneg : ∀ a ∈ A₁, 0 ≤ if v₂ ∈ a.1 then α a / (a.1.card : ℝ) else 0 := by
          intro a ha
          split_ifs
          · exact (div_pos (hα a ha) (Nat.cast_pos.mpr (K.nonempty_of_mem a.2).card_pos)).le
          · exact le_rfl
        have h_s := Finset.single_le_sum h_nonneg ha₁
        simp only [hv₂, ↓reduceIte] at h_s
        rw [h_eq v₂, hv₂_eq] at h_s
        exact h_s
      have h_div : α a₁ / (a₁.1.card : ℝ) = β a₁ / (a₁.1.card : ℝ) := le_antisymm h_le₂ h_le₁
      have hc_pos : (a₁.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (K.nonempty_of_mem a₁.2).card_pos.ne'
      exact (div_left_inj₀ hc_pos).mp h_div
    have h_ih := ih (A₁.erase a₁) (A₂.erase a₁) α β
      (by rw [Finset.card_erase_of_mem ha₁, h_card, Nat.succ_sub_one])
      (fun x hx y hy => hC₁ x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      (fun x hx y hy => hC₂ x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      (fun a ha => hα a (Finset.mem_of_mem_erase ha))
      (fun b hb => hβ b (Finset.mem_of_mem_erase hb))
      (fun v => by
        have h1 : (∑ a ∈ A₁, if v ∈ a.1 then α a / (a.1.card : ℝ) else 0) =
            (if v ∈ a₁.1 then α a₁ / (a₁.1.card : ℝ) else 0) +
              ∑ a ∈ A₁.erase a₁, if v ∈ a.1 then α a / (a.1.card : ℝ) else 0 :=
          (Finset.add_sum_erase A₁ _ ha₁).symm
        have h2 : (∑ b ∈ A₂, if v ∈ b.1 then β b / (b.1.card : ℝ) else 0) =
            (if v ∈ a₁.1 then β a₁ / (a₁.1.card : ℝ) else 0) +
              ∑ b ∈ A₂.erase a₁, if v ∈ b.1 then β b / (b.1.card : ℝ) else 0 :=
          (Finset.add_sum_erase A₂ _ hb₁).symm
        have hv := h_eq v
        rw [h1, h2, h_val_eq] at hv
        linarith)
    refine ⟨?_, fun a ha => ?_⟩
    · rw [← Finset.insert_erase ha₁, ← Finset.insert_erase hb₁, h_ih.1]
    · by_cases ha_eq : a = a₁
      · subst ha_eq; exact h_val_eq
      · exact h_ih.2 a (Finset.mem_erase.mpr ⟨ha_eq, ha⟩)

private lemma sd_inter_face (K : GeometricComplex V N) {C₁ C₂ : Finset (SdVertex K)}
    (hC₁_ne : C₁.Nonempty) (hC₂_ne : C₂.Nonempty) (hC₁ : IsChain C₁) (hC₂ : IsChain C₂) :
    convexHull ℝ (sdPos K '' (C₁ : Set (SdVertex K))) ∩
        convexHull ℝ (sdPos K '' (C₂ : Set (SdVertex K))) ⊆
      convexHull ℝ (sdPos K '' ((C₁ ∩ C₂ : Finset (SdVertex K)) : Set (SdVertex K))) := by
  classical
  intro x ⟨hx₁, hx₂⟩
  obtain ⟨α₀, hα₀, hα₀_eq⟩ := exists_stdSimplex_eq_pos (sdPos K) hx₁
  obtain ⟨β₀, hβ₀, hβ₀_eq⟩ := exists_stdSimplex_eq_pos (sdPos K) hx₂
  obtain ⟨σ₁, hσ₁_mem, hσ₁_max⟩ := isChain_exists_max C₁ hC₁ hC₁_ne
  obtain ⟨σ₂, hσ₂_mem, hσ₂_max⟩ := isChain_exists_max C₂ hC₂ hC₂_ne
  let α : SdVertex K → ℝ := fun a => if ha : a ∈ C₁ then α₀ ⟨a, ha⟩ else 0
  let β : SdVertex K → ℝ := fun b => if hb : b ∈ C₂ then β₀ ⟨b, hb⟩ else 0
  let t₁ : V → ℝ := fun v => ∑ a ∈ C₁, if v ∈ a.1 then α a / (a.1.card : ℝ) else 0
  let t₂ : V → ℝ := fun v => ∑ b ∈ C₂, if v ∈ b.1 then β b / (b.1.card : ℝ) else 0
  have ht₁_sum : ∑ u : σ₁.1, t₁ u.1 = 1 := by
    calc ∑ u : σ₁.1, t₁ u.1
        = ∑ a ∈ C₁, ∑ u : σ₁.1, (if u.1 ∈ a.1 then α a / (a.1.card : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ a ∈ C₁, α a := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have h_sub : a.1 ⊆ σ₁.1 := hσ₁_max a ha
          have h_cnt : (Finset.univ.filter (fun u : σ₁.1 => u.1 ∈ a.1)).card = a.1.card := by
            refine Finset.card_bij (fun u _ => u.1) (fun u hu => (Finset.mem_filter.mp hu).2)
              (fun u₁ _ u₂ _ h => Subtype.ext h)
              (fun v hv => ⟨⟨v, h_sub hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
          rw [← Finset.sum_filter, Finset.sum_const, h_cnt, nsmul_eq_mul]
          exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (K.nonempty_of_mem a.2).card_pos.ne')
      _ = ∑ a : C₁, α₀ a := by
          refine (Finset.sum_coe_sort C₁ α).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
          dsimp only [α]; split_ifs with h; rfl; exact absurd a.2 h
      _ = 1 := hα₀.2
  have ht₁_eq : ∑ u : σ₁.1, t₁ u.1 • K.pos u.1 = x := by
    rw [← hα₀_eq]
    calc ∑ u : σ₁.1, t₁ u.1 • K.pos u.1
        = ∑ a ∈ C₁, ∑ u : σ₁.1, (if u.1 ∈ a.1 then α a / (a.1.card : ℝ) else 0) • K.pos u.1 := by
          simp_rw [t₁, Finset.sum_smul]
          exact Finset.sum_comm
      _ = ∑ a ∈ C₁, α a • sdPos K a := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have h_sub : a.1 ⊆ σ₁.1 := hσ₁_max a ha
          rw [sdPos_eq_sum, Finset.smul_sum]
          simp_rw [ite_smul, zero_smul, ← Finset.sum_filter]
          refine Finset.sum_nbij (fun u => u.1) (fun u hu => (Finset.mem_filter.mp hu).2)
            (fun u₁ _ u₂ _ h => Subtype.ext h)
            (fun v hv => ⟨⟨v, h_sub hv⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩), rfl⟩)
            (fun u _ => by rw [smul_smul, mul_one_div])
      _ = ∑ a : C₁, α₀ a • sdPos K a.1 := by
          refine (Finset.sum_coe_sort C₁ (fun a => α a • sdPos K a)).symm.trans
            (Finset.sum_congr rfl fun a _ => ?_)
          dsimp only [α]; split_ifs with h; rfl; exact absurd a.2 h
  have ht₂_sum : ∑ u : σ₂.1, t₂ u.1 = 1 := by
    calc ∑ u : σ₂.1, t₂ u.1
        = ∑ b ∈ C₂, ∑ u : σ₂.1, (if u.1 ∈ b.1 then β b / (b.1.card : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ b ∈ C₂, β b := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have h_sub : b.1 ⊆ σ₂.1 := hσ₂_max b hb
          have h_cnt : (Finset.univ.filter (fun u : σ₂.1 => u.1 ∈ b.1)).card = b.1.card := by
            refine Finset.card_bij (fun u _ => u.1) (fun u hu => (Finset.mem_filter.mp hu).2)
              (fun u₁ _ u₂ _ h => Subtype.ext h)
              (fun v hv => ⟨⟨v, h_sub hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
          rw [← Finset.sum_filter, Finset.sum_const, h_cnt, nsmul_eq_mul]
          exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (K.nonempty_of_mem b.2).card_pos.ne')
      _ = ∑ b : C₂, β₀ b := by
          refine (Finset.sum_coe_sort C₂ β).symm.trans (Finset.sum_congr rfl fun b _ => ?_)
          dsimp only [β]; split_ifs with h; rfl; exact absurd b.2 h
      _ = 1 := hβ₀.2
  have ht₂_eq : ∑ u : σ₂.1, t₂ u.1 • K.pos u.1 = x := by
    rw [← hβ₀_eq]
    calc ∑ u : σ₂.1, t₂ u.1 • K.pos u.1
        = ∑ b ∈ C₂, ∑ u : σ₂.1, (if u.1 ∈ b.1 then β b / (b.1.card : ℝ) else 0) • K.pos u.1 := by
          simp_rw [t₂, Finset.sum_smul]
          exact Finset.sum_comm
      _ = ∑ b ∈ C₂, β b • sdPos K b := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have h_sub : b.1 ⊆ σ₂.1 := hσ₂_max b hb
          rw [sdPos_eq_sum, Finset.smul_sum]
          simp_rw [ite_smul, zero_smul, ← Finset.sum_filter]
          refine Finset.sum_nbij (fun u => u.1) (fun u hu => (Finset.mem_filter.mp hu).2)
            (fun u₁ _ u₂ _ h => Subtype.ext h)
            (fun v hv => ⟨⟨v, h_sub hv⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩), rfl⟩)
            (fun u _ => by rw [smul_smul, mul_one_div])
      _ = ∑ b : C₂, β₀ b • sdPos K b.1 := by
          refine (Finset.sum_coe_sort C₂ (fun b => β b • sdPos K b)).symm.trans
            (Finset.sum_congr rfl fun b _ => ?_)
          dsimp only [β]; split_ifs with h; rfl; exact absurd b.2 h
  have hxσ₁ : x ∈ K.simplexHull σ₁.1 := by
    rw [← ht₁_eq]
    exact sum_smul_mem_simplexHull K (fun u => Finset.sum_nonneg fun a ha => by
      split_ifs
      · exact div_nonneg (by dsimp only [α]; split_ifs; exact hα₀.1 ⟨a, ha⟩)
          (Nat.cast_nonneg _)
      · exact le_rfl) ht₁_sum
  have hxσ₂ : x ∈ K.simplexHull σ₂.1 := by
    rw [← ht₂_eq]
    exact sum_smul_mem_simplexHull K (fun u => Finset.sum_nonneg fun b hb => by
      split_ifs
      · exact div_nonneg (by dsimp only [β]; split_ifs; exact hβ₀.1 ⟨b, hb⟩)
          (Nat.cast_nonneg _)
      · exact le_rfl) ht₂_sum
  have hx_inter : x ∈ K.simplexHull (σ₁.1 ∩ σ₂.1) := K.inter_face σ₁.2 σ₂.2 ⟨hxσ₁, hxσ₂⟩
  have h_inter_ne : (σ₁.1 ∩ σ₂.1).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, GeometricComplex.simplexHull, Finset.coe_empty, Set.image_empty,
      convexHull_empty] at hx_inter
    exact hx_inter
  have h_inter_mem : σ₁.1 ∩ σ₂.1 ∈ K.simplices :=
    K.down_closed σ₁.2 Finset.inter_subset_left h_inter_ne
  have hb₁ := baryCoords_ext_zero K σ₁.2 h_inter_mem Finset.inter_subset_left x hx_inter hxσ₁
  have hb₂ := baryCoords_ext_zero K σ₂.2 h_inter_mem Finset.inter_subset_right x hx_inter hxσ₂
  have h_bary₁ := K.baryCoords_unique σ₁.2 ⟨x, hxσ₁⟩ ht₁_sum ht₁_eq
  have h_bary₂ := K.baryCoords_unique σ₂.2 ⟨x, hxσ₂⟩ ht₂_sum ht₂_eq
  have ht_eq : ∀ v : V, t₁ v = t₂ v := by
    intro v
    by_cases hv : v ∈ σ₁.1 ∩ σ₂.1
    · have hv1 : v ∈ σ₁.1 := (Finset.mem_inter.mp hv).1
      have hv2 : v ∈ σ₂.1 := (Finset.mem_inter.mp hv).2
      have e1 := (hb₁ ⟨v, hv1⟩).2 hv
      have e2 := (hb₂ ⟨v, hv2⟩).2 hv
      rw [← congrFun h_bary₁ ⟨v, hv1⟩] at e1
      rw [← congrFun h_bary₂ ⟨v, hv2⟩] at e2
      exact e1.trans e2.symm
    · have h1 : t₁ v = 0 := by
        by_cases hv1 : v ∈ σ₁.1
        · have e1 := (hb₁ ⟨v, hv1⟩).1 hv
          rwa [← congrFun h_bary₁ ⟨v, hv1⟩] at e1
        · refine Finset.sum_eq_zero fun a ha => ?_
          split_ifs with h
          · exact absurd (hσ₁_max a ha h) hv1
          · rfl
      have h2 : t₂ v = 0 := by
        by_cases hv2 : v ∈ σ₂.1
        · have e2 := (hb₂ ⟨v, hv2⟩).1 hv
          rwa [← congrFun h_bary₂ ⟨v, hv2⟩] at e2
        · refine Finset.sum_eq_zero fun b hb => ?_
          split_ifs with h
          · exact absurd (hσ₂_max b hb h) hv2
          · rfl
      exact h1.trans h2.symm
  let A₁ := C₁.filter (fun a => 0 < α a)
  let A₂ := C₂.filter (fun b => 0 < β b)
  have ht_eq_A : ∀ v : V, (∑ a ∈ A₁, if v ∈ a.1 then α a / (a.1.card : ℝ) else 0) =
      (∑ b ∈ A₂, if v ∈ b.1 then β b / (b.1.card : ℝ) else 0) := by
    intro v
    have hA1 : (∑ a ∈ A₁, if v ∈ a.1 then α a / (a.1.card : ℝ) else 0) = t₁ v := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha ha_not => ?_
      rw [Finset.mem_filter, not_and] at ha_not
      have hα_nonneg : 0 ≤ α a := by simp [α, ha]; exact hα₀.1 ⟨a, ha⟩
      have hα0 : α a = 0 := le_antisymm (not_lt.mp (ha_not ha)) hα_nonneg
      simp [hα0]
    have hA2 : (∑ b ∈ A₂, if v ∈ b.1 then β b / (b.1.card : ℝ) else 0) = t₂ v := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hb_not => ?_
      rw [Finset.mem_filter, not_and] at hb_not
      have hβ_nonneg : 0 ≤ β b := by simp [β, hb]; exact hβ₀.1 ⟨b, hb⟩
      have hβ0 : β b = 0 := le_antisymm (not_lt.mp (hb_not hb)) hβ_nonneg
      simp [hβ0]
    rw [hA1, hA2, ht_eq v]
  have h_uniq := (chain_weights_unique K A₁.card A₁ A₂ α β rfl
    (fun x hx y hy => hC₁ x (Finset.mem_of_mem_filter _ hx) y (Finset.mem_of_mem_filter _ hy))
    (fun x hx y hy => hC₂ x (Finset.mem_of_mem_filter _ hx) y (Finset.mem_of_mem_filter _ hy))
    (fun a ha => (Finset.mem_filter.mp ha).2)
    (fun b hb => (Finset.mem_filter.mp hb).2)
    ht_eq_A).1
  have hA₁_sub : A₁ ⊆ C₁ ∩ C₂ := fun a ha =>
    Finset.mem_inter.mpr ⟨Finset.mem_of_mem_filter _ ha,
      by rw [h_uniq] at ha; exact Finset.mem_of_mem_filter _ ha⟩
  have h_sum_A : ∑ a ∈ A₁, α a = 1 := by
    have : ∑ a ∈ A₁, α a = ∑ a ∈ C₁, α a := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha ha_not => ?_
      rw [Finset.mem_filter, not_and] at ha_not
      have hα_nonneg : 0 ≤ α a := by simp [α, ha]; exact hα₀.1 ⟨a, ha⟩
      exact le_antisymm (not_lt.mp (ha_not ha)) hα_nonneg
    rw [this]
    refine (Finset.sum_coe_sort C₁ α).symm.trans ?_
    calc ∑ a : C₁, α a.1 = ∑ a : C₁, α₀ a := Finset.sum_congr rfl fun a _ => by simp [α, a.2]
      _ = 1 := hα₀.2
  have h_eq_A : ∑ a ∈ A₁, α a • sdPos K a = x := by
    have : ∑ a ∈ A₁, α a • sdPos K a = ∑ a ∈ C₁, α a • sdPos K a := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha ha_not => ?_
      rw [Finset.mem_filter, not_and] at ha_not
      have hα_nonneg : 0 ≤ α a := by simp [α, ha]; exact hα₀.1 ⟨a, ha⟩
      rw [le_antisymm (not_lt.mp (ha_not ha)) hα_nonneg, zero_smul]
    rw [this]
    refine (Finset.sum_coe_sort C₁ (fun a => α a • sdPos K a)).symm.trans ?_
    calc ∑ a : C₁, α a.1 • sdPos K a.1
        = ∑ a : C₁, α₀ a • sdPos K a.1 := Finset.sum_congr rfl fun a _ => by simp [α, a.2]
      _ = x := hα₀_eq
  have h_cm : A₁.centerMass α (sdPos K) = x := by
    rw [A₁.centerMass_eq_of_sum_1 (sdPos K) h_sum_A]
    exact h_eq_A
  rw [← h_cm]
  exact Finset.centerMass_mem_convexHull A₁
    (fun a ha => (Finset.mem_filter.mp ha).2.le) (by linarith)
    (fun a ha => ⟨a, Finset.mem_coe.mpr (hA₁_sub ha), rfl⟩)

/-- The first barycentric subdivision `sd K` of a finite geometric simplicial complex `K`. -/
noncomputable def sd (K : GeometricComplex V N) : GeometricComplex (SdVertex K) N where
  simplices := open Classical in Finset.univ.filter (fun C => C.Nonempty ∧ IsChain C)
  nonempty_of_mem := fun hC => by
    classical
    exact (Finset.mem_filter.mp hC).2.1
  down_closed := fun hC hτ hτ_ne => by
    classical
    rw [Finset.mem_filter] at hC ⊢
    exact ⟨Finset.mem_univ _, hτ_ne, fun a ha b hb => hC.2.2 a (hτ ha) b (hτ hb)⟩
  pos := sdPos K
  affineIndep := fun hC => by
    classical
    exact sd_affineIndep K _ (Finset.mem_filter.mp hC).2.2
  inter_face := fun hC₁ hC₂ => by
    classical
    rw [Finset.mem_filter] at hC₁ hC₂
    exact sd_inter_face K hC₁.2.1 hC₂.2.1 hC₁.2.2 hC₂.2.2

theorem carrierSet_sd (K : GeometricComplex V N) : (sd K).carrierSet = K.carrierSet := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hx
    have hC_prop : C.Nonempty ∧ IsChain C := by
      simpa [sd] using hC
    obtain ⟨σ_max, _, hσ_max⟩ := isChain_exists_max C hC_prop.2 hC_prop.1
    have h_sub : (sd K).simplexHull C ⊆ K.simplexHull σ_max.1 := by
      refine convexHull_min (fun y hy => ?_) (convex_convexHull ℝ _)
      obtain ⟨a, ha, rfl⟩ := hy
      exact K.simplexHull_mono (hσ_max a (Finset.mem_coe.mp ha)) (sdPos_mem_simplexHull K a)
    exact Set.mem_biUnion σ_max.2 (h_sub hxC)
  · intro x hx
    obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨w₀, hw₀, hw₀_eq⟩ := exists_stdSimplex_eq K hxσ
    let t : V → ℝ := fun v => if hv : v ∈ σ then w₀ ⟨v, hv⟩ else 0
    have ht_nonneg : ∀ v ∈ σ, 0 ≤ t v := fun v hv => by simp [t, hv, hw₀.1 ⟨v, hv⟩]
    have ht_sum : ∑ v ∈ σ, t v = 1 := by
      calc ∑ v ∈ σ, t v = ∑ v : σ, w₀ v := by
            refine (Finset.sum_coe_sort σ t).symm.trans (Finset.sum_congr rfl fun v _ => ?_)
            simp [t, v.2]
        _ = 1 := hw₀.2
    have ht_eq : ∑ v ∈ σ, t v • K.pos v = x := by
      calc ∑ v ∈ σ, t v • K.pos v = ∑ v : σ, w₀ v • K.pos v.1 := by
            refine (Finset.sum_coe_sort σ (fun v => t v • K.pos v)).symm.trans
              (Finset.sum_congr rfl fun v _ => ?_)
            simp [t, v.2]
        _ = x := hw₀_eq
    have h_ind : ∀ (n : ℕ) (S : Finset V) (hS : S ∈ K.simplices) (f : V → ℝ),
        (∀ v ∈ S, 0 ≤ f v) → (∑ v ∈ S, f v = 1) → (S.filter (fun v => 0 < f v)).card = n →
        ∃ C ∈ (sd K).simplices, (∀ a ∈ C, a.1 ⊆ S) ∧
          (∑ v ∈ S, f v • K.pos v) ∈ (sd K).simplexHull C := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro S hS f hf0 hf1 h_card
        let P := S.filter (fun v => 0 < f v)
        have hP_ne : P.Nonempty := by
          by_contra h_empty
          rw [Finset.not_nonempty_iff_eq_empty] at h_empty
          have hf_zero : ∑ v ∈ S, f v = 0 := Finset.sum_eq_zero fun v hv => by
            have hvP : v ∉ P := by rw [h_empty]; exact Finset.notMem_empty v
            rw [Finset.mem_filter, not_and] at hvP
            exact le_antisymm (not_lt.mp (hvP hv)) (hf0 v hv)
          linarith
        have hP_sub : P ⊆ S := Finset.filter_subset _ _
        have hP_mem : P ∈ K.simplices := K.down_closed hS hP_sub hP_ne
        let c := (P.image f).min' (Finset.Nonempty.image hP_ne f)
        have hc_mem : c ∈ P.image f := Finset.min'_mem _ _
        obtain ⟨v₀, hv₀_P, hv₀_c⟩ := Finset.mem_image.mp hc_mem
        have hc_pos : 0 < c := by rw [← hv₀_c]; exact (Finset.mem_filter.mp hv₀_P).2
        have hc_le : ∀ v ∈ P, c ≤ f v := fun v hv =>
          Finset.min'_le _ _ (Finset.mem_image_of_mem f hv)
        let lam0 : ℝ := c * (P.card : ℝ)
        have hlam0_pos : 0 < lam0 := mul_pos hc_pos (Nat.cast_pos.mpr hP_ne.card_pos)
        have hlam0_le : lam0 ≤ 1 := by
          calc lam0 = ∑ _v ∈ P, c := by simp [lam0, Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ v ∈ P, f v := Finset.sum_le_sum hc_le
            _ ≤ ∑ v ∈ S, f v := Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun v hv _ => hf0 v hv)
            _ = 1 := hf1
        have h_sum_P : ∑ v ∈ S, f v • K.pos v = ∑ v ∈ P, f v • K.pos v := by
          refine (Finset.sum_subset hP_sub fun v hv hvP => ?_).symm
          rw [Finset.mem_filter, not_and] at hvP
          rw [le_antisymm (not_lt.mp (hvP hv)) (hf0 v hv), zero_smul]
        by_cases hlam1 : lam0 = 1
        · refine ⟨{⟨P, hP_mem⟩}, ?_, ?_, ?_⟩
          · simp [sd, IsChain]
          · intro a ha; rw [Finset.mem_singleton] at ha; subst ha; exact hP_sub
          · have h_eq : ∑ v ∈ S, f v • K.pos v = sdPos K ⟨P, hP_mem⟩ := by
              rw [h_sum_P, sdPos_eq_sum]
              have h_all_c : ∀ v ∈ P, f v = c := by
                intro v hv
                by_contra h_ne
                have h_lt : c < f v := lt_of_le_of_ne (hc_le v hv) (Ne.symm h_ne)
                have h_sum_lt : ∑ u ∈ P, c < ∑ u ∈ P, f u :=
                  Finset.sum_lt_sum hc_le ⟨v, hv, h_lt⟩
                have h_sum_c : ∑ u ∈ P, c = 1 := by
                  simpa [lam0, Finset.sum_const, nsmul_eq_mul, mul_comm] using hlam1
                have h_sum_f : ∑ u ∈ P, f u ≤ 1 := by
                  calc ∑ u ∈ P, f u ≤ ∑ u ∈ S, f u :=
                        Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun u hu _ => hf0 u hu)
                    _ = 1 := hf1
                linarith
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [h_all_c v hv]
              have hc_eq : c = 1 / (P.card : ℝ) := by
                have hc_pos_card : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP_ne.card_pos.ne'
                exact (eq_div_iff hc_pos_card).mpr hlam1
              rw [hc_eq]
            rw [h_eq]
            exact subset_convexHull ℝ _ ⟨⟨P, hP_mem⟩, Finset.mem_coe.mpr (Finset.mem_singleton_self _), rfl⟩
        · have h_rem_pos : 0 < 1 - lam0 := sub_pos.mpr (lt_of_le_of_ne hlam0_le hlam1)
          let g : V → ℝ := fun v => (f v - c) / (1 - lam0)
          have hg0 : ∀ v ∈ P, 0 ≤ g v := fun v hv =>
            div_nonneg (sub_nonneg.mpr (hc_le v hv)) h_rem_pos.le
          have hg1 : ∑ v ∈ P, g v = 1 := by
            have h_fp : ∑ v ∈ P, f v = 1 := by
              rw [Finset.sum_subset hP_sub (fun v hv hvP => by
                simp only [P, Finset.mem_filter, not_and] at hvP
                exact le_antisymm (not_lt.mp (hvP hv)) (hf0 v hv)), hf1]
            calc ∑ v ∈ P, (f v - c) / (1 - lam0)
                = (∑ v ∈ P, (f v - c)) / (1 - lam0) := (Finset.sum_div _ _ _).symm
              _ = ((∑ v ∈ P, f v) - ∑ _v ∈ P, c) / (1 - lam0) := by rw [Finset.sum_sub_distrib]
              _ = (1 - lam0) / (1 - lam0) := by
                  simp [h_fp, lam0, Finset.sum_const, nsmul_eq_mul, mul_comm]
              _ = 1 := div_self h_rem_pos.ne'
          have h_card_lt : (P.filter (fun v => 0 < g v)).card < n := by
            rw [← h_card]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
            · intro v hv; exact (Finset.mem_filter.mp hv).1
            · intro h_eq
              have hv₀_in : v₀ ∈ P.filter (fun v => 0 < g v) := by rw [h_eq]; exact hv₀_P
              have hv₀_pos := (Finset.mem_filter.mp hv₀_in).2
              simp [g, hv₀_c] at hv₀_pos
          obtain ⟨C', hC'_mem, hC'_sub, hC'_hull⟩ :=
            ih (P.filter (fun v => 0 < g v)).card h_card_lt P hP_mem g hg0 hg1 rfl
          have hC'_prop : C'.Nonempty ∧ IsChain C' := by simpa [sd] using hC'_mem
          let C := insert (⟨P, hP_mem⟩ : SdVertex K) C'
          refine ⟨C, ?_, ?_, ?_⟩
          · rw [show C ∈ (sd K).simplices ↔ C.Nonempty ∧ IsChain C by simp [sd]]
            refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
            rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact Or.inl Subset.rfl
            · exact Or.inr (hC'_sub b hb')
            · exact Or.inl (hC'_sub a ha')
            · exact hC'_prop.2 a ha' b hb'
          · intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact hP_sub
            · exact (hC'_sub a ha').trans hP_sub
          · have h_comb : ∑ v ∈ S, f v • K.pos v =
                lam0 • sdPos K ⟨P, hP_mem⟩ + (1 - lam0) • ∑ v ∈ P, g v • K.pos v := by
              rw [h_sum_P, sdPos_eq_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [smul_smul, smul_smul, ← add_smul]
              congr 1
              have hc_pos_card : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP_ne.card_pos.ne'
              have h1 : lam0 * (1 / (P.card : ℝ)) = c := by
                dsimp only [lam0]; field_simp [hc_pos_card]
              have h2 : (1 - lam0) * g v = f v - c := by
                dsimp only [g]; exact mul_div_cancel₀ _ h_rem_pos.ne'
              linarith
            rw [h_comb]
            have h_conv : Convex ℝ ((sd K).simplexHull C) := convex_convexHull ℝ _
            have h1 : sdPos K ⟨P, hP_mem⟩ ∈ (sd K).simplexHull C :=
              subset_convexHull ℝ _ ⟨⟨P, hP_mem⟩, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), rfl⟩
            have h2 : (∑ v ∈ P, g v • K.pos v) ∈ (sd K).simplexHull C :=
              (sd K).simplexHull_mono (Finset.subset_insert _ _) hC'_hull
            exact h_conv h1 h2 hlam0_pos.le h_rem_pos.le (by ring)
    obtain ⟨C, hC, _, hxC⟩ := h_ind (σ.filter (fun v => 0 < t v)).card σ hσ t ht_nonneg ht_sum rfl
    rw [ht_eq] at hxC
    exact Set.mem_biUnion hC hxC

theorem mesh_sd_le (K : GeometricComplex V N) {d : ℕ}
    (hd : ∀ σ ∈ K.simplices, σ.card ≤ d + 1) :
    (sd K).mesh ≤ ((d : ℝ) / ((d : ℝ) + 1)) * K.mesh := by
  classical
  dsimp only [GeometricComplex.mesh]
  have h_nonneg : 0 ≤ ((d : ℝ) / ((d : ℝ) + 1)) * K.mesh :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg d) (by positivity)) K.mesh_nonneg
  let B : NNReal := ⟨((d : ℝ) / ((d : ℝ) + 1)) * K.mesh, h_nonneg⟩
  change ((Finset.sup (sd K).simplices _ : NNReal) : ℝ) ≤ (B : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun C hC => Finset.sup_le fun a ha => Finset.sup_le fun b hb => ?_
  have hC_chain : IsChain C := (by simpa [sd] using hC : C.Nonempty ∧ IsChain C).2
  change dist (sdPos K a) (sdPos K b) ≤ ((d : ℝ) / ((d : ℝ) + 1)) * K.mesh
  have h_ordered : ∀ {x y : SdVertex K}, x.1 ⊆ y.1 →
      dist (sdPos K x) (sdPos K y) ≤ ((d : ℝ) / ((d : ℝ) + 1)) * K.mesh := by
    intro x y hxy
    by_cases heq : x.1 = y.1
    · have hxy_eq : x = y := Subtype.ext heq
      rw [hxy_eq, dist_self]
      exact h_nonneg
    · have h_ssub : x.1 ⊂ y.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hxy, heq⟩
      have h_diff_ne : (y.1 \ x.1).Nonempty := Finset.sdiff_nonempty.mpr (fun h => heq (Finset.Subset.antisymm hxy h))
      have h_diff_mem : y.1 \ x.1 ∈ K.simplices :=
        K.down_closed y.2 Finset.sdiff_subset h_diff_ne
      let z : Euc N := sdPos K ⟨y.1 \ x.1, h_diff_mem⟩
      have hx_hull : sdPos K x ∈ K.simplexHull y.1 := K.simplexHull_mono hxy (sdPos_mem_simplexHull K x)
      have hz_hull : z ∈ K.simplexHull y.1 :=
        K.simplexHull_mono Finset.sdiff_subset (sdPos_mem_simplexHull K ⟨y.1 \ x.1, h_diff_mem⟩)
      have h_dist_le : dist z (sdPos K x) ≤ K.mesh := K.dist_simplexHull_le_mesh y.2 hz_hull hx_hull
      have hy_card : (y.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (K.nonempty_of_mem y.2).card_pos.ne'
      have hx_card : (x.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (K.nonempty_of_mem x.2).card_pos.ne'
      have h_diff_card : (y.1 \ x.1).card = y.1.card - x.1.card := Finset.card_sdiff_of_subset hxy
      have h_diff_pos : (y.1.card : ℝ) - (x.1.card : ℝ) = ((y.1 \ x.1).card : ℝ) := by
        rw [h_diff_card, Nat.cast_sub (Finset.card_le_card hxy)]
      have h_vec_eq : sdPos K y - sdPos K x =
          (((y.1.card : ℝ) - (x.1.card : ℝ)) / (y.1.card : ℝ)) • (z - sdPos K x) := by
        have h_sum_split : ∑ v ∈ y.1, K.pos v = (∑ v ∈ x.1, K.pos v) + ∑ v ∈ y.1 \ x.1, K.pos v := by
          rw [← Finset.sum_sdiff hxy, add_comm]
        have h_y : sdPos K y = (1 / (y.1.card : ℝ)) • ∑ v ∈ y.1, K.pos v := by
          rw [sdPos_eq_sum, Finset.smul_sum]
        have h_x : sdPos K x = (1 / (x.1.card : ℝ)) • ∑ v ∈ x.1, K.pos v := by
          rw [sdPos_eq_sum, Finset.smul_sum]
        have h_z : z = (1 / ((y.1 \ x.1).card : ℝ)) • ∑ v ∈ y.1 \ x.1, K.pos v := by
          simp [z, sdPos_eq_sum, Finset.smul_sum]
        have h_diff_ne0 : ((y.1 \ x.1).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr h_diff_ne.card_pos.ne'
        have h_sum_z : ∑ v ∈ y.1 \ x.1, K.pos v = ((y.1 \ x.1).card : ℝ) • z := by
          rw [h_z, smul_smul, mul_one_div, div_self h_diff_ne0, one_smul]
        have h_sum_x : ∑ v ∈ x.1, K.pos v = (x.1.card : ℝ) • sdPos K x := by
          rw [h_x, smul_smul, mul_one_div, div_self hx_card, one_smul]
        rw [h_y, h_sum_split, h_sum_x, h_sum_z, smul_add, smul_smul, smul_smul,
          ← h_diff_pos, smul_sub]
        have c1 : (1 / (y.1.card : ℝ)) * (x.1.card : ℝ) - 1 =
            -(((y.1.card : ℝ) - (x.1.card : ℝ)) / (y.1.card : ℝ)) := by
          field_simp [hy_card]; ring
        have c2 : (1 / (y.1.card : ℝ)) * ((y.1.card : ℝ) - (x.1.card : ℝ)) =
            ((y.1.card : ℝ) - (x.1.card : ℝ)) / (y.1.card : ℝ) := by ring
        rw [add_sub_right_comm,
          show (1 / (y.1.card : ℝ) * (x.1.card : ℝ)) • sdPos K x - sdPos K x =
            (1 / (y.1.card : ℝ) * (x.1.card : ℝ) - 1) • sdPos K x by rw [sub_smul, one_smul],
          c1, c2, neg_smul, add_comm, ← sub_eq_add_neg, ← smul_sub]
      rw [dist_comm, dist_eq_norm, h_vec_eq, norm_smul, Real.norm_of_nonneg (by
        refine div_nonneg ?_ (Nat.cast_nonneg _)
        have := Finset.card_le_card hxy
        exact sub_nonneg.mpr (Nat.cast_le.mpr this))]
      rw [← dist_eq_norm z (sdPos K x)]
      have h_ratio : ((y.1.card : ℝ) - (x.1.card : ℝ)) / (y.1.card : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) := by
        have hy_le : (y.1.card : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hd y.1 y.2
        have hx_ge : (1 : ℝ) ≤ (x.1.card : ℝ) := by
          exact_mod_cast (K.nonempty_of_mem x.2).card_pos
        have hy_pos : (0 : ℝ) < (y.1.card : ℝ) := Nat.cast_pos.mpr (K.nonempty_of_mem y.2).card_pos
        rw [div_le_div_iff₀ hy_pos (by positivity)]
        nlinarith
      exact mul_le_mul h_ratio h_dist_le dist_nonneg (div_nonneg (Nat.cast_nonneg d) (by positivity))
  rcases hC_chain a ha b hb with hab | hba
  · exact h_ordered hab
  · rw [dist_comm]; exact h_ordered hba

/-- Bundled finite geometric simplicial complex in `Euc N` (for iterating `sd`). -/
structure ComplexData (N : ℕ) where
  V : Type*
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  complex : GeometricComplex V N

attribute [instance] ComplexData.fintypeV ComplexData.decEqV

/-- One step of barycentric subdivision on `ComplexData N`. -/
noncomputable def ComplexData.sd (D : ComplexData N) : ComplexData N :=
  ⟨SdVertex D.complex, SimplicialApproximation.sd D.complex⟩

/-- `m`-fold iterated barycentric subdivision of `D`. -/
noncomputable def ComplexData.sdIter (D : ComplexData N) (m : ℕ) : ComplexData N :=
  ComplexData.sd^[m] D

theorem ComplexData.carrierSet_sdIter (D : ComplexData N) (m : ℕ) :
    (D.sdIter m).complex.carrierSet = D.complex.carrierSet := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ComplexData.sdIter, Function.iterate_succ_apply']
    exact (carrierSet_sd (D.sdIter m).complex).trans ih

theorem ComplexData.card_le_sd (D : ComplexData N) {d : ℕ}
    (hd : ∀ σ ∈ D.complex.simplices, σ.card ≤ d + 1) :
    ∀ C ∈ D.sd.complex.simplices, C.card ≤ d + 1 := by
  change ∀ C ∈ (SimplicialApproximation.sd D.complex).simplices, C.card ≤ d + 1
  intro C hC
  have hC_chain : IsChain C := by
    have hC' : C.Nonempty ∧ IsChain C := by simpa [SimplicialApproximation.sd] using hC
    exact hC'.2
  have h_inj : Function.Injective (fun a : C => a.1.1.card) := by
    intro a b hab
    rcases hC_chain a.1 a.2 b.1 b.2 with h | h
    · exact Subtype.ext (Subtype.ext (Finset.eq_of_subset_of_card_le h hab.ge))
    · exact Subtype.ext (Subtype.ext (Finset.eq_of_subset_of_card_le h hab.le).symm)
  have h_sub : Finset.univ.image (fun a : C => a.1.1.card) ⊆ Finset.Icc 1 (d + 1) := by
    intro k hk
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨(D.complex.nonempty_of_mem a.1.2).card_pos, hd a.1.1 a.1.2⟩
  have h_card := Finset.card_le_card h_sub
  rw [Finset.card_image_of_injective _ h_inj, Finset.card_univ, Fintype.card_coe,
    Nat.card_Icc] at h_card
  omega

theorem ComplexData.card_le_sdIter (D : ComplexData N) {d : ℕ}
    (hd : ∀ σ ∈ D.complex.simplices, σ.card ≤ d + 1) (m : ℕ) :
    ∀ σ ∈ (D.sdIter m).complex.simplices, σ.card ≤ d + 1 := by
  induction m with
  | zero => exact hd
  | succ m ih =>
    rw [ComplexData.sdIter, Function.iterate_succ_apply']
    exact ComplexData.card_le_sd (D.sdIter m) ih

theorem ComplexData.mesh_sdIter_le (D : ComplexData N) {d : ℕ}
    (hd : ∀ σ ∈ D.complex.simplices, σ.card ≤ d + 1) (m : ℕ) :
    (D.sdIter m).complex.mesh ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ m * D.complex.mesh := by
  induction m with
  | zero => simp [ComplexData.sdIter]; exact le_rfl
  | succ m ih =>
    rw [ComplexData.sdIter, Function.iterate_succ_apply', pow_succ]
    calc (D.sdIter m).sd.complex.mesh
        ≤ ((d : ℝ) / ((d : ℝ) + 1)) * (D.sdIter m).complex.mesh :=
          mesh_sd_le _ (D.card_le_sdIter hd m)
      _ ≤ ((d : ℝ) / ((d : ℝ) + 1)) * (((d : ℝ) / ((d : ℝ) + 1)) ^ m * D.complex.mesh) :=
          mul_le_mul_of_nonneg_left ih (div_nonneg (Nat.cast_nonneg d) (by positivity))
      _ = ((d : ℝ) / ((d : ℝ) + 1)) ^ m * ((d : ℝ) / ((d : ℝ) + 1)) * D.complex.mesh := by ring

/-- **Simplicial Approximation Theorem**: for any finite geometric simplicial complexes `K, L`
and any continuous map `f : C(|K|, |L|)`, there exists a subdivision level `m : ℕ`, a
simplicial map `g : SimplicialMap (sd^m K) L`, and a homotopy from `f` (transported to
`|sd^m K|`) to `|g|`. -/
theorem simplicial_approximation (K : GeometricComplex V N) (L : GeometricComplex W M)
    (f : C(K.carrierSet, L.carrierSet)) :
    ∃ (m : ℕ) (g : SimplicialMap (ComplexData.sdIter ⟨V, K⟩ m).complex L),
      ContinuousMap.Homotopic
        (f.comp ⟨Homeomorph.setCongr (ComplexData.carrierSet_sdIter ⟨V, K⟩ m),
          (Homeomorph.setCongr (ComplexData.carrierSet_sdIter ⟨V, K⟩ m)).continuous⟩)
        g.realize := by
  classical
  let D : ComplexData N := ⟨V, K⟩
  have h_open_pre : ∀ w : W, IsOpen (f ⁻¹' L.openStar w) :=
    fun w => (L.isOpen_openStar w).preimage f.continuous
  have h_cov_pre : K.carrierSet ⊆ ⋃ w : W, Subtype.val '' (f ⁻¹' L.openStar w) := by
    intro x hx
    have hfx : f ⟨x, hx⟩ ∈ ⋃ w : W, L.openStar w := by rw [L.openStar_covers]; exact Set.mem_univ _
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hfx
    exact Set.mem_iUnion.mpr ⟨w, ⟨⟨x, hx⟩, hw, rfl⟩⟩
  -- Apply Lebesgue number lemma on the compact metric subspace `K.carrierSet`.
  have h_cov_sub : (Set.univ : Set K.carrierSet) ⊆ ⋃ w : W, f ⁻¹' L.openStar w := by
    intro x _
    have hfx : f x ∈ ⋃ w : W, L.openStar w := by rw [L.openStar_covers]; exact Set.mem_univ _
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hfx
    exact Set.mem_iUnion.mpr ⟨w, hw⟩
  have : CompactSpace K.carrierSet := isCompact_iff_compactSpace.mp K.isCompact_carrierSet
  obtain ⟨δ, hδ_pos, h_leb⟩ := lebesgue_number_lemma_of_metric isCompact_univ h_open_pre h_cov_sub
  let d := K.simplices.sup Finset.card
  have hd : ∀ σ ∈ K.simplices, σ.card ≤ d + 1 := fun σ hσ =>
    le_trans (Finset.le_sup hσ) (Nat.le_succ d)
  have h_r_lt : ((d : ℝ) / ((d : ℝ) + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have h_r_nonneg : 0 ≤ ((d : ℝ) / ((d : ℝ) + 1)) :=
    div_nonneg (Nat.cast_nonneg d) (by positivity)
  have h_tendsto : Filter.Tendsto (fun m : ℕ => ((d : ℝ) / ((d : ℝ) + 1)) ^ m * K.mesh)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h_r_nonneg h_r_lt).mul_const K.mesh
  obtain ⟨m₀, hm₀⟩ := (h_tendsto.eventually (gt_mem_nhds hδ_pos)).exists
  let m := m₀ + 1
  have hm : ((d : ℝ) / ((d : ℝ) + 1)) ^ m * K.mesh < δ := by
    have h_le : ((d : ℝ) / ((d : ℝ) + 1)) ^ m * K.mesh ≤
        ((d : ℝ) / ((d : ℝ) + 1)) ^ m₀ * K.mesh := by
      refine mul_le_mul_of_nonneg_right ?_ K.mesh_nonneg
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg h_r_nonneg m₀) h_r_lt.le
    exact lt_of_le_of_lt h_le hm₀
  have h_mesh_lt : (D.sdIter m).complex.mesh < δ :=
    lt_of_le_of_lt (D.mesh_sdIter_le hd m) hm
  let K' := (D.sdIter m).complex
  let h_eq_car : K'.carrierSet = K.carrierSet := D.carrierSet_sdIter m
  let ι : C(K'.carrierSet, K.carrierSet) :=
    ⟨Homeomorph.setCongr h_eq_car, (Homeomorph.setCongr h_eq_car).continuous⟩
  let f' : C(K'.carrierSet, L.carrierSet) := f.comp ι
  have h_choose : ∀ v : (D.sdIter m).V, ∃ w : W, f' '' K'.openStar v ⊆ L.openStar w := by
    intro v
    by_cases hv_ne : (K'.openStar v).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hv_ne
      have hv_car : K'.pos v ∈ K'.carrierSet :=
        K'.pos_mem_carrierSet (K'.carrierSimplex_mem x₀.2) ((K'.mem_openStar_iff v x₀).mp hx₀)
      obtain ⟨w, hw⟩ := h_leb ⟨K'.pos v, h_eq_car ▸ hv_car⟩ (Set.mem_univ _)
      refine ⟨w, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      apply hw
      rw [Metric.mem_ball, Subtype.dist_eq]
      exact lt_of_le_of_lt (K'.dist_le_mesh_of_mem_openStar hx) h_mesh_lt
    · rw [Set.not_nonempty_iff_eq_empty] at hv_ne
      by_cases hW : Nonempty W
      · obtain ⟨w₀⟩ := hW
        refine ⟨w₀, ?_⟩
        rw [hv_ne, Set.image_empty]
        exact Set.empty_subset _
      · exfalso
        -- Since `m = m₀ + 1 ≥ 1`, `v` is a simplex of `(D.sdIter m₀).complex`, which is nonempty!
        have h_ne_car : K.carrierSet.Nonempty := by
          have h_eq_V : (D.sdIter m).V = SdVertex (D.sdIter m₀).complex := by
            simp [D, m, ComplexData.sdIter, Function.iterate_succ_apply', ComplexData.sd]
          let v' : SdVertex (D.sdIter m₀).complex := cast h_eq_V v
          obtain ⟨u, hu⟩ := (D.sdIter m₀).complex.nonempty_of_mem v'.2
          have hu_car : (D.sdIter m₀).complex.pos u ∈ (D.sdIter m₀).complex.carrierSet :=
            (D.sdIter m₀).complex.pos_mem_carrierSet v'.2 hu
          exact ⟨_, D.carrierSet_sdIter m₀ ▸ hu_car⟩
        obtain ⟨x_K, hx_K⟩ := h_ne_car
        have h_fu := (f ⟨x_K, hx_K⟩).2
        obtain ⟨σL, hσL, _⟩ := Set.mem_iUnion₂.mp h_fu
        obtain ⟨wL, _⟩ := L.nonempty_of_mem hσL
        exact hW ⟨wL⟩
  choose φ hφ using h_choose
  let g : SimplicialMap K' L := ⟨φ, simplicialMap_of_starCondition f' φ hφ⟩
  exact ⟨m, g, homotopic_realize_of_starCondition f' g hφ⟩

end

end SimplicialApproximation
