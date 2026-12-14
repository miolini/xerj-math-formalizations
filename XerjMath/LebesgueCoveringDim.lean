/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lebesgue Covering Dimension

We formalize **Lebesgue covering dimension** for topological spaces and prove its fundamental
properties together with the **Lebesgue covering theorem** (`dim([0, 1]^n) = n`):

1. `LebesgueCoveringDim.Refines`, `LebesgueCoveringDim.HasOrderLe`,
   `LebesgueCoveringDim.HasCoveringDimLe`, `LebesgueCoveringDim.coveringDim`:
   Definition of covering dimension via finite open-cover refinements of order at most `n + 1`.
2. Basic properties: monotonicity (`hasCoveringDimLe_mono`), closed subspaces
   (`hasCoveringDimLe_of_isClosed`), homeomorphism invariance (`hasCoveringDimLe_iff_of_homeomorph`,
   `coveringDim_eq_of_homeomorph`), and 0-dimensionality (`hasCoveringDimLe_zero_iff`,
   `hasCoveringDimLe_discrete`, `hasCoveringDimLe_subsingleton`).
3. Upper bound (`hasCoveringDimLe_cube`): `[0, 1]^n` has covering dimension at most `n`, proved via
   the Lebesgue number lemma and the open star cover of the Freudenthal subdivision.
4. Lower bound (`not_hasCoveringDimLe_cube_pred`, `coveringDim_cube`): `[0, 1]^n` has covering
   dimension `n` for all `n : ℕ`.
-/

noncomputable section

namespace LebesgueCoveringDim

open Set Topology Metric Filter

/-! ### Definitions -/

/-- A family of sets `𝒱` refines `𝒰` if every member of `𝒱` is contained in some member of `𝒰`. -/
public def Refines {X : Type*} (𝒱 𝒰 : Finset (Set X)) : Prop :=
  ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U

/-- A finite family `𝒱` has order at most `k` if every point `x : X` belongs to at most `k`
members of `𝒱`. -/
public def HasOrderLe {X : Type*} (𝒱 : Finset (Set X)) (k : ℕ) : Prop :=
  letI := Classical.propDecidable
  ∀ x : X, (𝒱.filter (fun V => x ∈ V)).card ≤ k

/-- A topological space `X` has Lebesgue covering dimension at most `n` (`dim X ≤ n`) if every
finite open cover of `X` admits a finite open refinement of order at most `n + 1`. -/
public def HasCoveringDimLe (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) → (⋃ U ∈ 𝒰, U) = Set.univ →
    ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V) ∧ (⋃ V ∈ 𝒱, V) = Set.univ ∧
      Refines 𝒱 𝒰 ∧ HasOrderLe 𝒱 (n + 1)

/-- The Lebesgue covering dimension of a topological space `X`, taking values in `WithTop ℕ`. -/
public def coveringDim (X : Type*) [TopologicalSpace X] : WithTop ℕ :=
  sInf {d : WithTop ℕ | ∃ n : ℕ, (n : WithTop ℕ) = d ∧ HasCoveringDimLe X n}

/-! ### Basic Properties -/

/-- Monotonicity of `HasCoveringDimLe`: if `dim X ≤ m` and `m ≤ n`, then `dim X ≤ n`. -/
public theorem hasCoveringDimLe_mono {X : Type*} [TopologicalSpace X] {m n : ℕ}
    (hm : HasCoveringDimLe X m) (hmn : m ≤ n) : HasCoveringDimLe X n := by
  intro 𝒰 h𝒰_open h𝒰_cov
  obtain ⟨𝒱, h𝒱_open, h𝒱_cov, h𝒱_ref, h𝒱_ord⟩ := hm 𝒰 h𝒰_open h𝒰_cov
  exact ⟨𝒱, h𝒱_open, h𝒱_cov, h𝒱_ref, fun x => le_trans (h𝒱_ord x) (Nat.add_le_add_right hmn 1)⟩

/-- If `HasCoveringDimLe X n`, then `coveringDim X ≤ n`. -/
public theorem coveringDim_le_of_hasCoveringDimLe {X : Type*} [TopologicalSpace X] {n : ℕ}
    (h : HasCoveringDimLe X n) : coveringDim X ≤ n :=
  sInf_le ⟨n, rfl, h⟩

/-- Closed subspaces inherit covering dimension bounds: if `F : Set X` is closed and `dim X ≤ n`,
then `dim F ≤ n`. -/
public theorem hasCoveringDimLe_of_isClosed {X : Type*} [TopologicalSpace X] {n : ℕ}
    (hX : HasCoveringDimLe X n) {F : Set X} (hF : IsClosed F) :
    HasCoveringDimLe F n := by
  classical
  intro 𝒰 h𝒰_open h𝒰_cov
  have h_open_ex : ∀ U : Set F, IsOpen U → ∃ U' : Set X, IsOpen U' ∧ Subtype.val ⁻¹' U' = U := by
    intro U hU
    rw [isOpen_induced_iff] at hU
    exact hU
  choose ext h_ext_open h_ext_eq using fun U : {U : Set F // U ∈ 𝒰} => h_open_ex U.1 (h𝒰_open U.1 U.2)
  let 𝒰' : Finset (Set X) := insert Fᶜ (𝒰.attach.image ext)
  have h𝒰'_open : ∀ U' ∈ 𝒰', IsOpen U' := by
    intro U' hU'
    rcases Finset.mem_insert.mp hU' with rfl | hU'
    · exact hF.isOpen_compl
    · obtain ⟨⟨U, hU⟩, _, rfl⟩ := Finset.mem_image.mp hU'
      exact h_ext_open ⟨U, hU⟩
  have h𝒰'_cov : (⋃ U' ∈ 𝒰', U') = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ F
    · have hfx : (⟨x, hx⟩ : F) ∈ (⋃ U ∈ 𝒰, U) := by rw [h𝒰_cov]; trivial
      simp only [Set.mem_iUnion] at hfx
      obtain ⟨U, hU, hxU⟩ := hfx
      refine ⟨ext ⟨U, hU⟩, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨U, hU⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
      have : (⟨x, hx⟩ : F) ∈ Subtype.val ⁻¹' ext ⟨U, hU⟩ := by rw [h_ext_eq]; exact hxU
      exact this
    · exact ⟨Fᶜ, Finset.mem_insert_self _ _, hx⟩
  obtain ⟨𝒱', h𝒱'_open, h𝒱'_cov, h𝒱'_ref, h𝒱'_ord⟩ := hX 𝒰' h𝒰'_open h𝒰'_cov
  let 𝒱 : Finset (Set F) := (𝒱'.image (fun V' : Set X => (Subtype.val ⁻¹' V' : Set F))).filter (·.Nonempty)
  refine ⟨𝒱, ?_, ?_, ?_, ?_⟩
  · intro V hV
    rw [Finset.mem_filter, Finset.mem_image] at hV
    obtain ⟨⟨V', hV', rfl⟩, _⟩ := hV
    exact (h𝒱'_open V' hV').preimage continuous_subtypeVal
  · ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx' : x ∈ (⋃ V' ∈ 𝒱', V') := by rw [h𝒱'_cov]; trivial
    simp only [Set.mem_iUnion] at hx'
    obtain ⟨V', hV', hxV'⟩ := hx'
    refine ⟨Subtype.val ⁻¹' V', ?_, hxV'⟩
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨V', hV', rfl⟩, ⟨⟨x, hx⟩, hxV'⟩⟩
  · intro V hV
    rw [Finset.mem_filter, Finset.mem_image] at hV
    obtain ⟨⟨V', hV', rfl⟩, ⟨⟨x, hx⟩, hxV'⟩⟩ := hV
    obtain ⟨U', hU', hV'U'⟩ := h𝒱'_ref V' hV'
    rcases Finset.mem_insert.mp hU' with rfl | hU'
    · exact absurd hx (hV'U' hxV')
    · obtain ⟨⟨U, hU⟩, _, rfl⟩ := Finset.mem_image.mp hU'
      refine ⟨U, hU, fun y hy => ?_⟩
      have hy' : y ∈ Subtype.val ⁻¹' ext ⟨U, hU⟩ := hV'U' hy
      rwa [h_ext_eq ⟨U, hU⟩] at hy'
  · intro ⟨x, hx⟩
    let S' := 𝒱'.filter (fun V' => x ∈ V')
    have h_sub : 𝒱.filter (fun V => (⟨x, hx⟩ : F) ∈ V) ⊆ S'.image (fun V' => Subtype.val ⁻¹' V') := by
      intro V hV
      rw [Finset.mem_filter] at hV
      rw [Finset.mem_filter, Finset.mem_image] at hV
      obtain ⟨⟨⟨V', hV', rfl⟩, _⟩, hxV'⟩ := hV
      exact Finset.mem_image.mpr ⟨V', Finset.mem_filter.mpr ⟨hV', hxV'⟩, rfl⟩
    exact le_trans (Finset.card_le_card h_sub) (le_trans Finset.card_image_le (h𝒱'_ord x))

/-- Homeomorphism invariance of `HasCoveringDimLe`. -/
public theorem hasCoveringDimLe_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {n : ℕ} (hX : HasCoveringDimLe X n) : HasCoveringDimLe Y n := by
  classical
  intro 𝒰 h𝒰_open h𝒰_cov
  let 𝒰' : Finset (Set X) := 𝒰.image (fun U => e ⁻¹' U)
  have h𝒰'_open : ∀ U' ∈ 𝒰', IsOpen U' := by
    intro U' hU'
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hU'
    exact (h𝒰_open U hU).preimage e.continuous
  have h𝒰'_cov : (⋃ U' ∈ 𝒰', U') = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hex : e x ∈ (⋃ U ∈ 𝒰, U) := by rw [h𝒰_cov]; trivial
    simp only [Set.mem_iUnion] at hex
    obtain ⟨U, hU, hxU⟩ := hex
    exact ⟨e ⁻¹' U, Finset.mem_image.mpr ⟨U, hU, rfl⟩, hxU⟩
  obtain ⟨𝒱', h𝒱'_open, h𝒱'_cov, h𝒱'_ref, h𝒱'_ord⟩ := hX 𝒰' h𝒰'_open h𝒰'_cov
  let 𝒱 : Finset (Set Y) := 𝒱'.image (fun V' => e.symm ⁻¹' V')
  refine ⟨𝒱, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨V', hV', rfl⟩ := Finset.mem_image.mp hV
    exact (h𝒱'_open V' hV').preimage e.symm.continuous
  · ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hey : e.symm y ∈ (⋃ V' ∈ 𝒱', V') := by rw [h𝒱'_cov]; trivial
    simp only [Set.mem_iUnion] at hey
    obtain ⟨V', hV', hyV'⟩ := hey
    exact ⟨e.symm ⁻¹' V', Finset.mem_image.mpr ⟨V', hV', rfl⟩, hyV'⟩
  · intro V hV
    obtain ⟨V', hV', rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨U', hU', hV'U'⟩ := h𝒱'_ref V' hV'
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hU'
    refine ⟨U, hU, fun y hy => ?_⟩
    simpa using hV'U' hy
  · intro y
    classical
    have h_sub : 𝒱.filter (fun V => y ∈ V) ⊆
        (𝒱'.filter (fun V' => e.symm y ∈ V')).image (fun V' => e.symm ⁻¹' V') := by
      intro V hV
      rw [Finset.mem_filter, Finset.mem_image] at hV
      obtain ⟨⟨V', hV', rfl⟩, hy⟩ := hV
      exact Finset.mem_image.mpr ⟨V', Finset.mem_filter.mpr ⟨hV', hy⟩, rfl⟩
    exact le_trans (Finset.card_le_card h_sub) (le_trans Finset.card_image_le (h𝒱'_ord (e.symm y)))

/-- Homeomorphism equivalence for `HasCoveringDimLe`. -/
public theorem hasCoveringDimLe_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (n : ℕ) : HasCoveringDimLe X n ↔ HasCoveringDimLe Y n :=
  ⟨hasCoveringDimLe_of_homeomorph e, hasCoveringDimLe_of_homeomorph e.symm⟩

/-- Homeomorphic spaces have the same Lebesgue covering dimension. -/
public theorem coveringDim_eq_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : coveringDim X = coveringDim Y := by
  simp only [coveringDim, hasCoveringDimLe_iff_of_homeomorph e]

/-- A space has covering dimension `0` if and only if every finite open cover admits a pairwise
disjoint finite open (hence clopen) refinement. -/
public theorem hasCoveringDimLe_zero_iff {X : Type*} [TopologicalSpace X] :
    HasCoveringDimLe X 0 ↔
      ∀ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) → (⋃ U ∈ 𝒰, U) = Set.univ →
        ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V ∧ IsClosed V) ∧ (⋃ V ∈ 𝒱, V) = Set.univ ∧
          Refines 𝒱 𝒰 ∧ (∀ V₁ ∈ 𝒱, ∀ V₂ ∈ 𝒱, V₁ ≠ V₂ → Disjoint V₁ V₂) := by
  constructor
  · intro hX 𝒰 h𝒰_open h𝒰_cov
    classical
    obtain ⟨𝒱, h𝒱_open, h𝒱_cov, h𝒱_ref, h𝒱_ord⟩ := hX 𝒰 h𝒰_open h𝒰_cov
    have h_disj : ∀ V₁ ∈ 𝒱, ∀ V₂ ∈ 𝒱, V₁ ≠ V₂ → Disjoint V₁ V₂ := by
      intro V₁ hV₁ V₂ hV₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have h_sub : ({V₁, V₂} : Finset (Set X)) ⊆ 𝒱.filter (fun V => x ∈ V) := by
        intro V hV
        simp only [Finset.mem_insert, Finset.mem_singleton] at hV
        rcases hV with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hV₁, hx₁⟩
        · exact Finset.mem_filter.mpr ⟨hV₂, hx₂⟩
      have h_card := Finset.card_le_card h_sub
      rw [Finset.card_pair hne] at h_card
      exact absurd (le_trans h_card (h𝒱_ord x)) (by omega)
    refine ⟨𝒱, fun V hV => ⟨h𝒱_open V hV, ?_⟩, h𝒱_cov, h𝒱_ref, h_disj⟩
    rw [← isOpen_compl_iff]
    have h_compl : Vᶜ = ⋃ W ∈ 𝒱.erase V, W := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase]
      constructor
      · intro hxV
        have hx : x ∈ ⋃ W ∈ 𝒱, W := by rw [h𝒱_cov]; trivial
        simp only [Set.mem_iUnion] at hx
        obtain ⟨W, hW, hxW⟩ := hx
        exact ⟨W, ⟨fun h => hxV (h ▸ hxW), hW⟩, hxW⟩
      · rintro ⟨W, ⟨hne, hW⟩, hxW⟩ hxV
        exact Set.disjoint_left.mp (h_disj V hV W hW hne.symm) hxV hxW
    rw [h_compl]
    exact isOpen_biUnion fun W hW => h𝒱_open W (Finset.mem_of_mem_erase hW)
  · intro hX 𝒰 h𝒰_open h𝒰_cov
    classical
    obtain ⟨𝒱, h𝒱_clopen, h𝒱_cov, h𝒱_ref, h𝒱_disj⟩ := hX 𝒰 h𝒰_open h𝒰_cov
    refine ⟨𝒱, fun V hV => (h𝒱_clopen V hV).1, h𝒱_cov, h𝒱_ref, fun x => ?_⟩
    by_cases h_ne : (𝒱.filter (fun V => x ∈ V)).Nonempty
    · obtain ⟨V₀, hV₀⟩ := h_ne
      rw [Finset.mem_filter] at hV₀
      have h_eq : 𝒱.filter (fun V => x ∈ V) = {V₀} := by
        ext V
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hV, hxV⟩
          by_contra hne
          exact Set.disjoint_left.mp (h𝒱_disj V hV V₀ hV₀.1 hne) hxV hV₀.2
        · rintro rfl; exact hV₀
      rw [h_eq, Finset.card_singleton]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h_ne, Finset.card_empty]
      exact Nat.zero_le 1

/-- Any discrete topological space has covering dimension `0`. -/
public theorem hasCoveringDimLe_discrete (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    HasCoveringDimLe X 0 := by
  classical
  rw [hasCoveringDimLe_zero_iff]
  intro 𝒰 _ h𝒰_cov
  let L := 𝒰.toList
  let V_of : Fin L.length → Set X := fun k =>
    L[k.1] \ ⋃ j ∈ Finset.univ.filter (fun j : Fin L.length => j < k), L[j.1]
  let 𝒱 : Finset (Set X) := Finset.univ.image V_of
  refine ⟨𝒱, fun V _ => ⟨isOpen_discrete V, isClosed_discrete V⟩, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ U ∈ 𝒰, U := by rw [h𝒰_cov]; trivial
    simp only [Set.mem_iUnion] at hx
    have h_ex : ∃ k : ℕ, ∃ hk : k < L.length, x ∈ L[k] := by
      obtain ⟨U, hU, hxU⟩ := hx
      rw [← Finset.mem_toList, List.mem_iff_getElem] at hU
      obtain ⟨k, hk, rfl⟩ := hU
      exact ⟨k, hk, hxU⟩
    let k₀ := Nat.find h_ex
    have hk₀ := Nat.find_spec h_ex
    obtain ⟨hk₀_lt, hx_k₀⟩ := hk₀
    refine ⟨V_of ⟨k₀, hk₀_lt⟩, Finset.mem_image.mpr ⟨⟨k₀, hk₀_lt⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    simp only [V_of, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists]
    refine ⟨hx_k₀, fun j hj hxj => ?_⟩
    exact Nat.find_min h_ex hj ⟨j.2, hxj⟩
  · intro V hV
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hV
    refine ⟨L[k.1], Finset.mem_toList.mp (List.getElem_mem k.2), ?_⟩
    exact Set.sdiff_subset
  · intro V₁ hV₁ V₂ hV₂ hne
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hV₁
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hV₂
    have hk_ne : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · simp only [V_of, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, not_exists] at hx₂
      exact hx₂.2 k₁ hlt hx₁.1
    · simp only [V_of, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, not_exists] at hx₁
      exact hx₁.2 k₂ hgt hx₂.1

/-- Any subsingleton space has covering dimension `0`. -/
public theorem hasCoveringDimLe_subsingleton (X : Type*) [TopologicalSpace X] [Subsingleton X] :
    HasCoveringDimLe X 0 :=
  hasCoveringDimLe_discrete X

/-! ### The `n`-Cube `[0, 1]^n` and Upper Bound `dim([0, 1]^n) ≤ n` -/

/-- The unit `n`-cube `[0, 1]^n`. -/
public abbrev Cube (n : ℕ) := Fin n → Set.Icc (0 : ℝ) 1

private def starOpenSet (n N : ℕ) (v : Fin n → Fin (N + 1)) : Set (Cube n) :=
  {x : Cube n |
    (∀ i : Fin n, |(N : ℝ) * (x i : ℝ) - (v i : ℝ)| < 1) ∧
    (∀ i j : Fin n, (N : ℝ) * (x j : ℝ) - (v j : ℝ) < (N : ℝ) * (x i : ℝ) - (v i : ℝ) + 1)}

private lemma isOpen_starOpenSet (n N : ℕ) (v : Fin n → Fin (N + 1)) :
    IsOpen (starOpenSet n N v) := by
  have h1 : IsOpen {x : Cube n | ∀ i : Fin n, |(N : ℝ) * (x i : ℝ) - (v i : ℝ)| < 1} := by
    rw [show {x : Cube n | ∀ i : Fin n, |(N : ℝ) * (x i : ℝ) - (v i : ℝ)| < 1} =
        ⋂ i : Fin n, {x : Cube n | |(N : ℝ) * (x i : ℝ) - (v i : ℝ)| < 1} by ext; simp]
    refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
    exact ((continuous_const.mul (continuous_subtypeVal.comp (continuous_apply i))).sub
      continuous_const).abs
  have h2 : IsOpen {x : Cube n | ∀ i j : Fin n,
      (N : ℝ) * (x j : ℝ) - (v j : ℝ) < (N : ℝ) * (x i : ℝ) - (v i : ℝ) + 1} := by
    rw [show {x : Cube n | ∀ i j : Fin n,
          (N : ℝ) * (x j : ℝ) - (v j : ℝ) < (N : ℝ) * (x i : ℝ) - (v i : ℝ) + 1} =
        ⋂ i : Fin n, ⋂ j : Fin n, {x : Cube n |
          (N : ℝ) * (x j : ℝ) - (v j : ℝ) < (N : ℝ) * (x i : ℝ) - (v i : ℝ) + 1} by ext; simp]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_lt ?_ ?_
    · exact (continuous_const.mul (continuous_subtypeVal.comp (continuous_apply j))).sub continuous_const
    · exact ((continuous_const.mul (continuous_subtypeVal.comp (continuous_apply i))).sub
        continuous_const).add continuous_const
  exact h1.inter h2

private lemma chain_card_le_succ {n : ℕ} (C : Finset (Finset (Fin n)))
    (hC : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) : C.card ≤ n + 1 := by
  have h_inj : Set.InjOn Finset.card (C : Set (Finset (Fin n))) := by
    intro A hA B hB hcard
    rcases hC A hA B hB with hAB | hBA
    · exact Finset.eq_of_subset_of_card_le hAB hcard.ge
    · exact (Finset.eq_of_subset_of_card_le hBA hcard.le).symm
  have h_sub : C.image Finset.card ⊆ Finset.range (n + 1) := by
    intro k hk
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simpa using Finset.card_le_univ A
  rw [← Finset.card_image_of_injOn h_inj]
  exact le_trans (Finset.card_le_card h_sub) (by simp)

/-- **Upper bound for `[0, 1]^n`**: the unit `n`-cube has Lebesgue covering dimension at most `n`. -/
public theorem hasCoveringDimLe_cube (n : ℕ) : HasCoveringDimLe (Cube n) n := by
  classical
  intro 𝒰 h𝒰_open h𝒰_cov
  by_cases h𝒰_empty : 𝒰 = ∅
  · subst h𝒰_empty
    exfalso
    have h0 : (fun _ : Fin n => (⟨0, ⟨le_refl 0, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1)) ∈
        (⋃ U ∈ (∅ : Finset (Set (Cube n))), U) := by
      rw [h𝒰_cov]; trivial
    simp at h0
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (c := fun U : 𝒰 => U.1) (fun U => h𝒰_open U.1 U.2) (by
      intro x _
      have hx : x ∈ ⋃ U ∈ 𝒰, U := by rw [h𝒰_cov]; trivial
      simpa using hx)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    have h0 : (0 : ℝ) < N := lt_trans (one_div_pos.mpr hδ_pos) hN_gt
    exact_mod_cast h0
  have hN_inv : (1 : ℝ) / N < δ := (div_lt_comm₀ (by positivity) hδ_pos).mpr hN_gt
  let 𝒱 : Finset (Set (Cube n)) := Finset.univ.image (starOpenSet n N)
  refine ⟨𝒱, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hV
    exact isOpen_starOpenSet n N v
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, 𝒱, Finset.mem_image]
    let v : Fin n → Fin (N + 1) := fun i =>
      ⟨Nat.floor ((N : ℝ) * (x i : ℝ)), by
        rw [Nat.lt_succ_iff]
        have hle : (N : ℝ) * (x i : ℝ) ≤ N := by
          nlinarith [(x i).2.2, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
        exact Nat.floor_le_of_le hle⟩
    refine ⟨starOpenSet n N v, ⟨v, Finset.mem_univ v, rfl⟩, ?_⟩
    have hv_floor : ∀ i : Fin n, (v i : ℝ) ≤ (N : ℝ) * (x i : ℝ) ∧
        (N : ℝ) * (x i : ℝ) < (v i : ℝ) + 1 := by
      intro i
      have hnn : 0 ≤ (N : ℝ) * (x i : ℝ) := mul_nonneg (Nat.cast_nonneg N) (x i).2.1
      exact ⟨Nat.floor_le hnn, Nat.lt_floor_add_one _⟩
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · rw [abs_lt]
      constructor <;> linarith [(hv_floor i).1, (hv_floor i).2]
    · linarith [(hv_floor i).1, (hv_floor j).2]
  · intro V hV
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hV
    let center : Cube n := fun i =>
      ⟨(v i : ℝ) / N, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (by exact_mod_cast (Nat.le_of_lt_succ (v i).2)) (Nat.cast_nonneg _)⟩
    obtain ⟨⟨U, hU⟩, h_ball_sub⟩ := hδ_ball center (Set.mem_univ center)
    refine ⟨U, hU, fun x hx => h_ball_sub ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro i
    have h_abs := hx.1 i
    rw [Subtype.dist_eq, Real.dist_eq, show (x i : ℝ) - (center i : ℝ) =
        ((N : ℝ) * (x i : ℝ) - (v i : ℝ)) / N by
      dsimp only [center]
      field_simp [(Nat.cast_pos.mpr hN_pos).ne']]
    rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hN_pos : (0 : ℝ) < N)]
    calc |(N : ℝ) * (x i : ℝ) - (v i : ℝ)| / N < 1 / N :=
          div_lt_div_of_pos_right h_abs (Nat.cast_pos.mpr hN_pos)
      _ < δ := hN_inv
  · intro x
    let c : Fin n → ℕ := fun i => Nat.floor ((N : ℝ) * (x i : ℝ))
    have hc : ∀ i : Fin n, (c i : ℝ) ≤ (N : ℝ) * (x i : ℝ) ∧
        (N : ℝ) * (x i : ℝ) < (c i : ℝ) + 1 := by
      intro i
      exact ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (x i).2.1), Nat.lt_floor_add_one _⟩
    let S_of : (Fin n → Fin (N + 1)) → Finset (Fin n) := fun v =>
      Finset.univ.filter (fun i => (v i : ℕ) = c i + 1)
    let V_hit := (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun v => x ∈ starOpenSet n N v)
    have hv_dichot : ∀ v ∈ V_hit, ∀ i : Fin n, (v i : ℕ) = c i ∨ (v i : ℕ) = c i + 1 := by
      intro v hv i
      rw [Finset.mem_filter] at hv
      have h_abs := abs_lt.mp (hv.2.1 i)
      have h_lo : (c i : ℝ) - 1 < (v i : ℝ) := by linarith [(hc i).1, h_abs.2]
      have h_hi : (v i : ℝ) < (c i : ℝ) + 2 := by linarith [(hc i).2, h_abs.1]
      have h_lo' : (c i : ℤ) - 1 < (v i : ℤ) := by exact_mod_cast h_lo
      have h_hi' : (v i : ℤ) < (c i : ℤ) + 2 := by exact_mod_cast h_hi
      omega
    have hS_inj : Set.InjOn S_of (V_hit : Set (Fin n → Fin (N + 1))) := by
      intro v hv w hw h_eq
      ext i
      rcases hv_dichot v hv i with hv0 | hv1 <;> rcases hv_dichot w hw i with hw0 | hw1
      · omega
      · have hi : i ∈ S_of w := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hw1⟩
        rw [← h_eq, Finset.mem_filter] at hi
        omega
      · have hi : i ∈ S_of v := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv1⟩
        rw [h_eq, Finset.mem_filter] at hi
        omega
      · omega
    have hS_chain : ∀ A ∈ V_hit.image S_of, ∀ B ∈ V_hit.image S_of, A ⊆ B ∨ B ⊆ A := by
      intro A hA B hB
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hB
      by_contra h_not
      rw [not_or, Finset.not_subset, Finset.not_subset] at h_not
      obtain ⟨⟨i, hi_v, hi_nw⟩, ⟨j, hj_w, hj_nv⟩⟩ := h_not
      rw [Finset.mem_filter] at hi_v hi_nw hj_w hj_nv hv hw
      have h_vi : (v i : ℕ) = c i + 1 := hi_v.2
      have h_vj : (v j : ℕ) = c j := by
        rcases hv_dichot v (Finset.mem_filter.mpr hv) j with h | h
        · exact h
        · exact absurd ⟨Finset.mem_univ j, h⟩ hj_nv
      have h_wj : (w j : ℕ) = c j + 1 := hj_w.2
      have h_wi : (w i : ℕ) = c i := by
        rcases hv_dichot w (Finset.mem_filter.mpr hw) i with h | h
        · exact h
        · exact absurd ⟨Finset.mem_univ i, h⟩ hi_nw
      have h_ineq1 := hv.2.2 i j
      have h_ineq2 := hw.2.2 j i
      rw [show (v i : ℝ) = (c i : ℝ) + 1 by exact_mod_cast h_vi,
          show (v j : ℝ) = (c j : ℝ) by exact_mod_cast h_vj] at h_ineq1
      rw [show (w j : ℝ) = (c j : ℝ) + 1 by exact_mod_cast h_wj,
          show (w i : ℝ) = (c i : ℝ) by exact_mod_cast h_wi] at h_ineq2
      linarith
    have h_card_Vhit : V_hit.card ≤ n + 1 := by
      rw [← Finset.card_image_of_injOn hS_inj]
      exact chain_card_le_succ (V_hit.image S_of) hS_chain
    have h_sub : 𝒱.filter (fun V => x ∈ V) ⊆ V_hit.image (starOpenSet n N) := by
      intro V hV
      rw [Finset.mem_filter, Finset.mem_image] at hV
      obtain ⟨⟨v, _, rfl⟩, hxv⟩ := hV
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hxv⟩, rfl⟩
    exact le_trans (Finset.card_le_card h_sub) (le_trans Finset.card_image_le h_card_Vhit)

/-! ### Sperner's Lemma on the Ordered Grid Simplex -/

private structure GridSimplex (n N : ℕ) where
  v₀ : Fin n → Fin N
  σ : Equiv.Perm (Fin n)
  antitone_step : ∀ k : Fin (n + 1),
    Antitone (fun i : Fin n => (v₀ i : ℕ) + if (σ.symm i : ℕ) < k.1 then 1 else 0)

private def GridSimplex.vertex {n N : ℕ} (s : GridSimplex n N) (k : Fin (n + 1)) : Fin n → ℕ :=
  fun i => (s.v₀ i : ℕ) + if (s.σ.symm i : ℕ) < k.1 then 1 else 0

private lemma GridSimplex.vertex_le {n N : ℕ} (s : GridSimplex n N) (k : Fin (n + 1)) (i : Fin n) :
    s.vertex k i ≤ N := by
  dsimp only [GridSimplex.vertex]
  have hv := (s.v₀ i).2
  split_ifs <;> omega

private lemma GridSimplex.vertex_antitone {n N : ℕ} (s : GridSimplex n N) (k : Fin (n + 1)) :
    Antitone (s.vertex k) :=
  s.antitone_step k

private lemma GridSimplex.vertex_injective {n N : ℕ} (s : GridSimplex n N) :
    Function.Injective s.vertex := by
  intro j k hjk
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · let i : Fin n := s.σ ⟨j.1, lt_of_lt_of_le hlt (Nat.le_of_lt_succ k.2)⟩
    have h_eq := congrFun hjk i
    dsimp only [GridSimplex.vertex] at h_eq
    have hi : (s.σ.symm i : ℕ) = j.1 := by simp [i]
    rw [hi] at h_eq
    have hj2 : j.1 < k.1 := hlt
    simp [hj2] at h_eq
  · rfl
  · let i : Fin n := s.σ ⟨k.1, lt_of_lt_of_le hgt (Nat.le_of_lt_succ j.2)⟩
    have h_eq := congrFun hjk i
    dsimp only [GridSimplex.vertex] at h_eq
    have hi : (s.σ.symm i : ℕ) = k.1 := by simp [i]
    rw [hi] at h_eq
    have hk2 : k.1 < j.1 := hgt
    simp [hk2] at h_eq

private def IsSpernerColoring (n N : ℕ) (c : (Fin n → ℕ) → Fin (n + 1)) : Prop :=
  ∀ v : Fin n → ℕ, Antitone v → (∀ i, v i ≤ N) →
    (∀ h0 : 0 < n, v ⟨0, h0⟩ = N → c v ≠ 0) ∧
    (∀ i : Fin n, ∀ _hi : 0 < i.1, v ⟨i.1 - 1, by omega⟩ = v i → c v ≠ ⟨i.1, by omega⟩) ∧
    (∀ h0 : 0 < n, v ⟨n - 1, Nat.sub_lt h0 one_pos⟩ = 0 → c v ≠ ⟨n, Nat.lt_succ_self n⟩)

private def IsPanchromatic {n N : ℕ} (s : GridSimplex n N) (c : (Fin n → ℕ) → Fin (n + 1)) : Prop :=
  (Finset.univ.image (fun k : Fin (n + 1) => c (s.vertex k))) = Finset.univ

private def IsGoodFacet {n N : ℕ} (c : (Fin n → ℕ) → Fin (n + 1))
    (p : GridSimplex n N × Fin (n + 1)) : Prop :=
  ((Finset.univ.erase p.2).image (fun j => c (p.1.vertex j))) =
    Finset.univ.erase ⟨n, Nat.lt_succ_self n⟩

private lemma gridSimplex_ext {n N : ℕ} {s₁ s₂ : GridSimplex n N}
    (hv : s₁.v₀ = s₂.v₀) (hσ : s₁.σ = s₂.σ) : s₁ = s₂ := by
  cases s₁; cases s₂; simp_all

private instance {n N : ℕ} : DecidableEq (GridSimplex n N) := fun s₁ s₂ =>
  if h : s₁.v₀ = s₂.v₀ ∧ s₁.σ = s₂.σ then
    isTrue (gridSimplex_ext h.1 h.2)
  else
    isFalse (fun h_eq => h (by subst h_eq; exact ⟨rfl, rfl⟩))

private noncomputable instance {n N : ℕ} : Fintype (GridSimplex n N) :=
  Fintype.ofInjective
    (fun s : GridSimplex n N => (s.v₀, s.σ))
    (fun _ _ h => gridSimplex_ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2)

open Classical in
private lemma card_goodFacet_mod_two {n N : ℕ} (c : (Fin n → ℕ) → Fin (n + 1)) :
    ((Finset.univ : Finset (GridSimplex n N × Fin (n + 1))).filter
      (fun p => IsGoodFacet c p)).card % 2 =
    ((Finset.univ : Finset (GridSimplex n N)).filter (fun s => IsPanchromatic s c)).card % 2 := by
  have h_part : ((Finset.univ : Finset (GridSimplex n N × Fin (n + 1))).filter
      (fun p => IsGoodFacet c p)).card =
      ∑ s : GridSimplex n N, ((Finset.univ : Finset (Fin (n + 1))).filter
        (fun k => IsGoodFacet c (s, k))).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [h_part]
  have h_sum_mod : (∑ s : GridSimplex n N, ((Finset.univ : Finset (Fin (n + 1))).filter
      (fun k => IsGoodFacet c (s, k))).card) % 2 =
      (∑ s : GridSimplex n N, if IsPanchromatic s c then 1 else 0) % 2 := by
    rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    let f : Fin (n + 1) → Fin (n + 1) := fun k => c (s.vertex k)
    let target : Finset (Fin (n + 1)) := Finset.univ.erase ⟨n, Nat.lt_succ_self n⟩
    by_cases hp : IsPanchromatic s c
    · simp only [hp, ↓reduceIte]
      have hsurj : Function.Surjective f := by
        intro y
        have hy : y ∈ Finset.univ.image f := by rw [hp]; exact Finset.mem_univ y
        simpa [f] using Finset.mem_image.mp hy
      have hbij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩
      obtain ⟨k₀, hk₀⟩ := hsurj ⟨n, Nat.lt_succ_self n⟩
      have h_eq : (Finset.univ : Finset (Fin (n + 1))).filter (fun k => IsGoodFacet c (s, k)) = {k₀} := by
        apply Finset.ext
        intro k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hne
          have hk₀_mem : k₀ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
          have h_n_mem : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∈ (Finset.univ.erase k).image f :=
            Finset.mem_image.mpr ⟨k₀, hk₀_mem, hk₀⟩
          dsimp only [IsGoodFacet] at hk
          rw [hk] at h_n_mem
          exact Finset.notMem_erase _ _ h_n_mem
        · rintro rfl
          dsimp only [IsGoodFacet]
          apply Finset.ext
          intro y
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨k', hk', rfl⟩
            exact fun h => hk' (hbij.1 (h.trans hk₀.symm))
          · intro hy
            obtain ⟨k', rfl⟩ := hsurj y
            exact ⟨k', fun h => by subst h; exact hy hk₀, rfl⟩
      rw [h_eq, Finset.card_singleton]
    · simp only [hp, ↓reduceIte]
      by_cases h_sub : Finset.univ.image f = target
      · have h_n_not : ∀ k : Fin (n + 1), f k ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro k hk
          have : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∈ Finset.univ.image f :=
            Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
          rw [h_sub] at this
          exact Finset.notMem_erase _ _ this
        have h_card_lt : (Finset.univ.image f).card < (Finset.univ : Finset (Fin (n + 1))).card := by
          rw [h_sub]
          simp [target]
        have h_not_inj : ¬ Function.Injective f := by
          intro hinj
          rw [Finset.card_image_of_injective _ hinj] at h_card_lt
          exact lt_irrefl _ h_card_lt
        rw [Function.Injective] at h_not_inj
        push Not at h_not_inj
        obtain ⟨k₁, k₂, hfk, hk_ne⟩ := h_not_inj
        have h_good_iff : ∀ k : Fin (n + 1), IsGoodFacet c (s, k) ↔ k = k₁ ∨ k = k₂ := by
          intro k
          constructor
          · intro hk
            by_contra h_neither
            push Not at h_neither
            have h_k₁ : k₁ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm h_neither.1, Finset.mem_univ _⟩
            have h_k₂ : k₂ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm h_neither.2, Finset.mem_univ _⟩
            have h_le : ((Finset.univ.erase k).image f).card ≤ ((Finset.univ.erase k).erase k₁).card := by
              rw [show (Finset.univ.erase k).image f = ((Finset.univ.erase k).erase k₁).image f by
                apply Finset.ext
                intro y
                simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
                constructor
                · rintro ⟨j, hj, rfl⟩
                  by_cases hj1 : j = k₁
                  · subst hj1; exact ⟨k₂, ⟨hk_ne.symm, Ne.symm h_neither.2⟩, hfk.symm⟩
                  · exact ⟨j, ⟨hj1, hj⟩, rfl⟩
                · rintro ⟨j, ⟨_, hj⟩, rfl⟩; exact ⟨j, hj, rfl⟩]
              exact Finset.card_image_le
            have h_card1 : ((Finset.univ.erase k).erase k₁).card = n - 1 := by
              rw [Finset.card_erase_of_mem h_k₁, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
              omega
            have h_card2 : ((Finset.univ.erase k).image f).card = n := by
              dsimp only [IsGoodFacet] at hk
              rw [hk]; simp
            omega
          · intro hk
            have h_eq_img : (Finset.univ.erase k).image f = Finset.univ.image f := by
              apply Finset.ext
              intro y
              simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
              constructor
              · rintro ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
              · rintro ⟨j, rfl⟩
                by_cases hj : j = k
                · subst hj
                  rcases hk with rfl | rfl
                  · exact ⟨k₂, hk_ne.symm, hfk.symm⟩
                  · exact ⟨k₁, hk_ne, hfk⟩
                · exact ⟨j, hj, rfl⟩
            rw [IsGoodFacet, h_eq_img, h_sub]
        have h_filt : (Finset.univ : Finset (Fin (n + 1))).filter (fun k => IsGoodFacet c (s, k)) = {k₁, k₂} := by
          apply Finset.ext; intro k; simp [h_good_iff]
        rw [h_filt, Finset.card_pair hk_ne]
      · have h_empty : (Finset.univ : Finset (Fin (n + 1))).filter (fun k => IsGoodFacet c (s, k)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro k _ hk
          have h_sub1 : target ⊆ Finset.univ.image f := by
            dsimp only [target]
            dsimp only [IsGoodFacet] at hk
            rw [← hk]
            exact Finset.image_subset_image (Finset.erase_subset _ _)
          have h_sub2 : Finset.univ.image f ⊆ Finset.univ := Finset.subset_univ _
          have h_eq_or : Finset.univ.image f = target ∨ Finset.univ.image f = Finset.univ := by
            have h_card_ge : n ≤ (Finset.univ.image f).card := by
              have := Finset.card_le_card h_sub1
              simpa [target] using this
            have h_card_le : (Finset.univ.image f).card ≤ n + 1 := by
              simpa using Finset.card_le_card h_sub2
            rcases Nat.eq_or_lt_of_le h_card_le with h_eq | h_lt
            · right; exact Finset.eq_univ_of_card _ (by simpa using h_eq)
            · left; exact (Finset.eq_of_subset_of_card_le h_sub1 (by simp [target]; omega)).symm
          rcases h_eq_or with h | h
          · exact h_sub h
          · exact hp h
        rw [h_empty, Finset.card_empty]
  rw [h_sum_mod]
  congr 1
  simp only [Finset.card_filter]

open Classical in
private lemma card_mod_two_of_partial_involution {α : Type*} [DecidableEq α]
    (opp : α → Option α)
    (h_symm : ∀ a b, opp a = some b → b ≠ a ∧ opp b = some a)
    (S : Finset α) (hS : ∀ a ∈ S, ∀ b, opp a = some b → b ∈ S) :
    S.card % 2 = (S.filter (fun a => opp a = none)).card % 2 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases h_empty : S = ∅
    · rw [← hn]; subst h_empty; simp
    · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp h_empty
      cases h_opp : opp a with
      | none =>
        have hS' : ∀ x ∈ S.erase a, ∀ y, opp x = some y → y ∈ S.erase a := by
          intro x hx y hxy
          rw [Finset.mem_erase] at hx ⊢
          refine ⟨fun hya => ?_, hS x hx.2 y hxy⟩
          rw [hya] at hxy
          have := (h_symm x a hxy).2
          rw [h_opp] at this
          cases this
        have h_card : (S.erase a).card < n := by
          rw [← hn]; exact Finset.card_erase_lt_of_mem ha
        have h_ih := ih (S.erase a).card h_card (S.erase a) hS' rfl
        have h_filt : S.filter (fun x => opp x = none) =
            insert a ((S.erase a).filter (fun x => opp x = none)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hx, hxn⟩
            by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr ⟨⟨hxa, hx⟩, hxn⟩
          · rintro (rfl | ⟨⟨_, hx⟩, hxn⟩)
            · exact ⟨ha, h_opp⟩
            · exact ⟨hx, hxn⟩
        have ha_not : a ∉ (S.erase a).filter (fun x => opp x = none) := by simp
        rw [← hn, h_filt, Finset.card_insert_of_notMem ha_not, Nat.add_mod, ← h_ih, ← Nat.add_mod,
          Finset.card_erase_of_mem ha, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, ha⟩)]
      | some b =>
        obtain ⟨hba, h_opp_b⟩ := h_symm a b h_opp
        have hb : b ∈ S := hS a ha b h_opp
        let S' := (S.erase a).erase b
        have hS' : ∀ x ∈ S', ∀ y, opp x = some y → y ∈ S' := by
          intro x hx y hxy
          rw [Finset.mem_erase, Finset.mem_erase] at hx ⊢
          refine ⟨fun hyb => ?_, fun hya => ?_, hS x hx.2.2 y hxy⟩
          · rw [hyb] at hxy
            have := (h_symm x b hxy).2
            rw [h_opp_b] at this
            have hxa : a = x := Option.some.inj this
            exact hx.2.1 hxa.symm
          · rw [hya] at hxy
            have := (h_symm x a hxy).2
            rw [h_opp] at this
            have hxb : b = x := Option.some.inj this
            exact hx.1 hxb.symm
        have hb_mem : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
        have h_card2 : 2 ≤ S.card := by
          have hsub : ({a, b} : Finset α) ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          simpa [Finset.card_pair hba.symm] using Finset.card_le_card hsub
        have h_card_eq : S.card = S'.card + 2 := by
          dsimp only [S']
          rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha]
          omega
        have h_card : S'.card < n := by omega
        have h_ih := ih S'.card h_card S' hS' rfl
        have h_filt : S.filter (fun x => opp x = none) = S'.filter (fun x => opp x = none) := by
          ext x
          simp only [S', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hx, hxn⟩
            refine ⟨⟨fun hxb => ?_, fun hxa => ?_, hx⟩, hxn⟩
            · subst hxb; rw [h_opp_b] at hxn; cases hxn
            · subst hxa; rw [h_opp] at hxn; cases hxn
          · rintro ⟨⟨_, _, hx⟩, hxn⟩
            exact ⟨hx, hxn⟩
        rw [← hn, h_card_eq, h_filt]
        omega

private lemma antitone_succ_of_shift {m N : ℕ} (s : GridSimplex (m + 1) N)
    (h_lt : (s.v₀ (s.σ 0) : ℕ) + 1 < N) :
    ∀ k : Fin (m + 2),
      Antitone (fun i : Fin (m + 1) =>
        ((if hi : i = s.σ 0 then (⟨(s.v₀ i : ℕ) + 1, by subst hi; exact h_lt⟩ : Fin N) else s.v₀ i : Fin N) : ℕ) +
          if ((s.σ * finRotate (m + 1)).symm i : ℕ) < k.1 then 1 else 0) := by
  intro k
  by_cases hk : k.1 = m + 1
  · have h_eq : (fun i : Fin (m + 1) =>
        ((if hi : i = s.σ 0 then (⟨(s.v₀ i : ℕ) + 1, by subst hi; exact h_lt⟩ : Fin N) else s.v₀ i : Fin N) : ℕ) +
          if ((s.σ * finRotate (m + 1)).symm i : ℕ) < k.1 then 1 else 0) =
        fun i => s.vertex ⟨1, by omega⟩ i + 1 := by
      ext i
      have h1 : ((s.σ * finRotate (m + 1)).symm i : ℕ) < k.1 := by rw [hk]; exact Fin.isLt _
      simp only [h1, ↓reduceIte, GridSimplex.vertex]
      split_ifs with hi h0
      · subst hi; rfl
      · subst hi; simp at h0
      · have h0' : (s.σ.symm i : ℕ) = 0 := by omega
        exact absurd (s.σ.symm_apply_eq.mp (Fin.ext h0')) hi
      · rfl
    rw [h_eq]
    intro i j hij
    exact Nat.add_le_add_right (s.vertex_antitone ⟨1, by omega⟩ hij) 1
  · have hk_lt : k.1 < m + 1 := by omega
    have h_eq : (fun i : Fin (m + 1) =>
        ((if hi : i = s.σ 0 then (⟨(s.v₀ i : ℕ) + 1, by subst hi; exact h_lt⟩ : Fin N) else s.v₀ i : Fin N) : ℕ) +
          if ((s.σ * finRotate (m + 1)).symm i : ℕ) < k.1 then 1 else 0) =
        s.vertex ⟨k.1 + 1, by omega⟩ := by
      ext i
      dsimp only [GridSimplex.vertex]
      have hrot : (s.σ * finRotate (m + 1)).symm i = (finRotate (m + 1)).symm (s.σ.symm i) := rfl
      rw [hrot]
      by_cases hi : i = s.σ 0
      · subst hi
        have hsymm : s.σ.symm (s.σ 0) = 0 := by simp
        rw [hsymm]
        have hrot0 : ((finRotate (m + 1)).symm 0 : ℕ) = m := by
          simp [finRotate_symm_apply]
        rw [hrot0]
        have hnot : ¬ m < k.1 := by omega
        simp [hnot]
      · have hne0 : s.σ.symm i ≠ 0 := fun h => hi (s.σ.symm_apply_eq.mp h)
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := by omega
          apply hne0
          ext; have := (s.σ.symm i).2; omega
        have hpos : 0 < (s.σ.symm i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne0)
        have h1_val : ((1 : Fin (m + 1)) : ℕ) = 1 := (Fin.val_one' (m + 1)).trans (Nat.mod_eq_of_lt (Nat.succ_lt_succ hm_pos))
        have h1_le : (1 : Fin (m + 1)) ≤ s.σ.symm i := by
          change ((1 : Fin (m + 1)) : ℕ) ≤ (s.σ.symm i : ℕ)
          rw [h1_val]
          exact hpos
        have hrot_pos : ((finRotate (m + 1)).symm (s.σ.symm i) : ℕ) = (s.σ.symm i : ℕ) - 1 := by
          rw [finRotate_symm_apply, Fin.sub_val_of_le h1_le, h1_val]
        rw [hrot_pos]
        simp only [hi, ↓reduceDIte]
        have hiff : (s.σ.symm i : ℕ) - 1 < k.1 ↔ (s.σ.symm i : ℕ) < k.1 + 1 := by omega
        simp [hiff]
    rw [h_eq]
    exact s.vertex_antitone ⟨k.1 + 1, by omega⟩

private lemma antitone_pred_of_shift {m N : ℕ} (s : GridSimplex (m + 1) N)
    (h_pos : 0 < (s.v₀ (s.σ ⟨m, Nat.lt_succ_self m⟩) : ℕ)) :
    ∀ k : Fin (m + 2),
      Antitone (fun i : Fin (m + 1) =>
        ((if hi : i = s.σ ⟨m, Nat.lt_succ_self m⟩ then
            (⟨(s.v₀ i : ℕ) - 1, by subst hi; have := (s.v₀ (s.σ ⟨m, Nat.lt_succ_self m⟩)).2; omega⟩ : Fin N)
          else s.v₀ i : Fin N) : ℕ) +
          if ((s.σ * (finRotate (m + 1)).symm).symm i : ℕ) < k.1 then 1 else 0) := by
  intro k
  by_cases hk : k.1 = 0
  · have h_eq : (fun i : Fin (m + 1) =>
        ((if hi : i = s.σ ⟨m, Nat.lt_succ_self m⟩ then
            (⟨(s.v₀ i : ℕ) - 1, by subst hi; have := (s.v₀ (s.σ ⟨m, Nat.lt_succ_self m⟩)).2; omega⟩ : Fin N)
          else s.v₀ i : Fin N) : ℕ) +
          if ((s.σ * (finRotate (m + 1)).symm).symm i : ℕ) < k.1 then 1 else 0) =
        fun i => s.vertex ⟨m, by omega⟩ i - 1 := by
      ext i
      simp only [hk, Nat.not_lt_zero, ↓reduceIte, add_zero, GridSimplex.vertex]
      split_ifs with hi hm
      · subst hi
        have hm' : (s.σ.symm (s.σ ⟨m, Nat.lt_succ_self m⟩) : ℕ) = m := by simp
        omega
      · subst hi; rfl
      · rfl
      · exfalso
        have hne : s.σ.symm i ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => hi (s.σ.symm_apply_eq.mp h)
        have hm_lt := (s.σ.symm i).2
        have hne_val : (s.σ.symm i : ℕ) ≠ m := Fin.val_ne_of_ne hne
        omega
    rw [h_eq]
    intro i j hij
    exact Nat.sub_le_sub_right (s.vertex_antitone ⟨m, by omega⟩ hij) 1
  · have h_eq : (fun i : Fin (m + 1) =>
        ((if hi : i = s.σ ⟨m, Nat.lt_succ_self m⟩ then
            (⟨(s.v₀ i : ℕ) - 1, by subst hi; have := (s.v₀ (s.σ ⟨m, Nat.lt_succ_self m⟩)).2; omega⟩ : Fin N)
          else s.v₀ i : Fin N) : ℕ) +
          if ((s.σ * (finRotate (m + 1)).symm).symm i : ℕ) < k.1 then 1 else 0) =
        s.vertex ⟨k.1 - 1, by omega⟩ := by
      ext i
      dsimp only [GridSimplex.vertex]
      have hrot : (s.σ * (finRotate (m + 1)).symm).symm i = finRotate (m + 1) (s.σ.symm i) := rfl
      rw [hrot]
      by_cases hi : i = s.σ ⟨m, Nat.lt_succ_self m⟩
      · subst hi
        have hsymm : s.σ.symm (s.σ ⟨m, Nat.lt_succ_self m⟩) = ⟨m, Nat.lt_succ_self m⟩ := by simp
        rw [hsymm]
        have hrotm : (finRotate (m + 1) ⟨m, Nat.lt_succ_self m⟩ : ℕ) = 0 := by
          rw [finRotate_apply, Fin.val_add]
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · simp
          · rw [(Fin.val_one' (m + 1)).trans (Nat.mod_eq_of_lt (Nat.succ_lt_succ hm_pos))]
            simp
        rw [hrotm]
        have hk0 : 0 < k.1 := Nat.pos_of_ne_zero hk
        simp only [↓reduceDIte, hk0, ↓reduceIte]
        have hk_le : k.1 ≤ m + 1 := Nat.le_of_lt_succ k.2
        have hnotm : ¬ m < k.1 - 1 := by omega
        simp only [hnotm, ↓reduceIte, add_zero]
        omega
      · have hne : s.σ.symm i ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => hi (s.σ.symm_apply_eq.mp h)
        have h_lt_succ := (s.σ.symm i).2
        have hne_val : (s.σ.symm i : ℕ) ≠ m := Fin.val_ne_of_ne hne
        have hltm : (s.σ.symm i : ℕ) < m := by omega
        have hrot_lt : (finRotate (m + 1) (s.σ.symm i) : ℕ) = (s.σ.symm i : ℕ) + 1 := by
          rw [finRotate_apply, Fin.val_add]
          have hm_pos : 0 < m := by omega
          rw [(Fin.val_one' (m + 1)).trans (Nat.mod_eq_of_lt (Nat.succ_lt_succ hm_pos))]
          exact Nat.mod_eq_of_lt (Nat.succ_lt_succ hltm)
        rw [hrot_lt]
        simp only [hi, ↓reduceDIte]
        have hiff : (s.σ.symm i : ℕ) + 1 < k.1 ↔ (s.σ.symm i : ℕ) < k.1 - 1 := by omega
        simp [hiff]
    rw [h_eq]
    exact s.vertex_antitone ⟨k.1 - 1, by omega⟩

open Classical in
private noncomputable def opp {m N : ℕ} (p : GridSimplex (m + 1) N × Fin (m + 2)) :
    Option (GridSimplex (m + 1) N × Fin (m + 2)) :=
  let s := p.1
  let k := p.2
  if hk0 : k.1 = 0 then
    if h_lt : (s.v₀ (s.σ 0) : ℕ) + 1 < N then
      let v₀' : Fin (m + 1) → Fin N := fun i =>
        if hi : i = s.σ 0 then ⟨(s.v₀ i : ℕ) + 1, by subst hi; exact h_lt⟩ else s.v₀ i
      some (⟨v₀', s.σ * finRotate (m + 1), antitone_succ_of_shift s h_lt⟩, ⟨m + 1, Nat.lt_succ_self _⟩)
    else none
  else if hkn : k.1 = m + 1 then
    let i₀ := s.σ ⟨m, Nat.lt_succ_self m⟩
    if h_pos : 0 < (s.v₀ i₀ : ℕ) then
      let v₀' : Fin (m + 1) → Fin N := fun i =>
        if hi : i = i₀ then ⟨(s.v₀ i : ℕ) - 1, by have := (s.v₀ i).2; omega⟩ else s.v₀ i
      some (⟨v₀', s.σ * (finRotate (m + 1)).symm, antitone_pred_of_shift s h_pos⟩, 0)
    else none
  else
    let k₁ : Fin (m + 1) := ⟨k.1 - 1, by omega⟩
    let k₂ : Fin (m + 1) := ⟨k.1, by omega⟩
    let σ' := s.σ * Equiv.swap k₁ k₂
    if h_anti : ∀ j : Fin (m + 2),
        Antitone (fun i : Fin (m + 1) => (s.v₀ i : ℕ) + if (σ'.symm i : ℕ) < j.1 then 1 else 0) then
      some (⟨s.v₀, σ', h_anti⟩, k)
    else none

private lemma vertex_swap_ne {m N : ℕ} (s : GridSimplex (m + 1) N) (k : Fin (m + 2))
    (hk0 : k.1 ≠ 0) (hkn : k.1 ≠ m + 1)
    (h_anti : ∀ j : Fin (m + 2),
      Antitone (fun i : Fin (m + 1) =>
        (s.v₀ i : ℕ) + if ((s.σ * Equiv.swap (⟨k.1 - 1, by omega⟩ : Fin (m + 1)) ⟨k.1, by omega⟩).symm i : ℕ) < j.1 then 1 else 0))
    {j : Fin (m + 2)} (hj : j ≠ k) :
    (⟨s.v₀, s.σ * Equiv.swap (⟨k.1 - 1, by omega⟩ : Fin (m + 1)) ⟨k.1, by omega⟩, h_anti⟩ : GridSimplex (m + 1) N).vertex j =
      s.vertex j := by
  ext i
  dsimp only [GridSimplex.vertex]
  congr 1
  have hsymm : (s.σ * Equiv.swap (⟨k.1 - 1, by omega⟩ : Fin (m + 1)) ⟨k.1, by omega⟩).symm i =
      Equiv.swap (⟨k.1 - 1, by omega⟩ : Fin (m + 1)) ⟨k.1, by omega⟩ (s.σ.symm i) := rfl
  rw [hsymm]
  have hj_ne : j.1 ≠ k.1 := fun h => hj (Fin.ext h)
  have hk0_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
  by_cases h1 : s.σ.symm i = ⟨k.1 - 1, by omega⟩
  · rw [h1, Equiv.swap_apply_left]
    have hiff : k.1 < j.1 ↔ k.1 - 1 < j.1 := by omega
    simp [hiff]
  · by_cases h2 : s.σ.symm i = ⟨k.1, by omega⟩
    · rw [h2, Equiv.swap_apply_right]
      have hiff : k.1 - 1 < j.1 ↔ k.1 < j.1 := by omega
      simp [hiff]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma opp_symm {m N : ℕ} (p q : GridSimplex (m + 1) N × Fin (m + 2))
    (h : opp p = some q) : q ≠ p ∧ opp q = some p := by
  rcases p with ⟨s, k⟩
  dsimp only [opp] at h
  split_ifs at h with hk0 h_lt hkn h_pos h_anti
  · cases h
    refine ⟨fun heq => by have := congrArg (fun x => x.2.1) heq; simp at this; omega, ?_⟩
    dsimp only [opp]
    have hkn' : ¬ (m + 1 = 0) := by omega
    simp only [hkn', ↓reduceDIte]
    have h_rot_last : (s.σ * finRotate (m + 1)) ⟨m, Nat.lt_succ_self m⟩ = s.σ 0 := by
      change s.σ (finRotate (m + 1) ⟨m, Nat.lt_succ_self m⟩) = s.σ 0
      congr 1
      rw [finRotate_apply]
      ext
      rw [Fin.val_add]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp
      · rw [(Fin.val_one' (m + 1)).trans (Nat.mod_eq_of_lt (Nat.succ_lt_succ hm_pos))]
        simp
    have h_pos_val : 0 < ((if hi : (s.σ * finRotate (m + 1)) ⟨m, Nat.lt_succ_self m⟩ = s.σ 0 then
        (⟨(s.v₀ ((s.σ * finRotate (m + 1)) ⟨m, Nat.lt_succ_self m⟩) : ℕ) + 1, by
          rw [h_rot_last]; exact h_lt⟩ : Fin N)
      else s.v₀ ((s.σ * finRotate (m + 1)) ⟨m, Nat.lt_succ_self m⟩) : Fin N) : ℕ) := by
      simp only [h_rot_last, ↓reduceDIte]
      exact Nat.succ_pos _
    simp only [h_pos_val, ↓reduceDIte]
    congr 1
    apply Prod.ext
    · refine gridSimplex_ext ?_ ?_
      · ext i
        by_cases hi : i = s.σ 0
        · subst hi
          have hi' : (s.σ * finRotate (m + 1)) ⟨m, Nat.lt_succ_self m⟩ = s.σ 0 := h_rot_last
          simp [hi']
        · have hi' : i ≠ (s.σ * finRotate (m + 1)) ⟨m, Nat.lt_succ_self m⟩ := by
            rw [h_rot_last]; exact hi
          simp only [hi, ↓reduceDIte, hi']
      · dsimp only; rw [mul_assoc]; ext x; simp
    · exact Fin.ext (by simp [hk0])
  · cases h
    refine ⟨fun heq => by have := congrArg (fun x => x.2.1) heq; simp at this; omega, ?_⟩
    dsimp only [opp]
    simp only [Fin.val_zero, ↓reduceDIte]
    have h_rot0 : (s.σ * (finRotate (m + 1)).symm) 0 = s.σ ⟨m, Nat.lt_succ_self m⟩ := by
      change s.σ ((finRotate (m + 1)).symm 0) = s.σ ⟨m, Nat.lt_succ_self m⟩
      exact congrArg s.σ (by rw [finRotate_symm_apply]; ext; simp)
    by_cases h_lt' : ((if hi : (s.σ * (finRotate (m + 1)).symm) 0 = s.σ ⟨m, Nat.lt_succ_self m⟩ then
        (⟨(s.v₀ ((s.σ * (finRotate (m + 1)).symm) 0) : ℕ) - 1,
          by have := (s.v₀ ((s.σ * (finRotate (m + 1)).symm) 0)).2; omega⟩ : Fin N)
      else s.v₀ ((s.σ * (finRotate (m + 1)).symm) 0) : Fin N) : ℕ) + 1 < N
    · simp only [h_lt', ↓reduceDIte]
      congr 1
      apply Prod.ext
      · refine gridSimplex_ext ?_ ?_
        · ext i
          by_cases hi : i = s.σ ⟨m, Nat.lt_succ_self m⟩
          · subst hi
            have hi' : (s.σ * (finRotate (m + 1)).symm) 0 = s.σ ⟨m, Nat.lt_succ_self m⟩ := h_rot0
            simp only [hi', ↓reduceDIte]
            have := (s.v₀ (s.σ ⟨m, Nat.lt_succ_self m⟩)).2
            omega
          · have hi' : i ≠ (s.σ * (finRotate (m + 1)).symm) 0 := by rw [h_rot0]; exact hi
            simp only [hi, ↓reduceDIte, hi']
        · dsimp only; rw [mul_assoc]; ext x; simp
      · exact Fin.ext (by simp [hkn])
    · exfalso
      apply h_lt'
      simp only [h_rot0, ↓reduceDIte]
      have := (s.v₀ (s.σ ⟨m, Nat.lt_succ_self m⟩)).2
      omega
  · cases h
    have hk_lt : k.1 < m + 1 := by have := k.2; omega
    have hk0_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
    have hk12 : (⟨k.1 - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨k.1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    have hσ_ne : s.σ * Equiv.swap (⟨k.1 - 1, by omega⟩ : Fin (m + 1)) ⟨k.1, by omega⟩ ≠ s.σ := by
      intro heq
      have h1 : Equiv.swap (⟨k.1 - 1, by omega⟩ : Fin (m + 1)) ⟨k.1, by omega⟩ = 1 :=
        mul_left_cancel (heq.trans (mul_one s.σ).symm)
      have h2 := Equiv.ext_iff.mp h1 ⟨k.1 - 1, by omega⟩
      simp at h2
      exact hk12 (Fin.ext h2.symm)
    refine ⟨fun heq => hσ_ne (congrArg (fun x => x.1.σ) heq), ?_⟩
    dsimp only [opp]
    simp only [hk0, ↓reduceDIte, hkn]
    have h_mul_swap : (s.σ * Equiv.swap (⟨k.1 - 1, by omega⟩ : Fin (m + 1)) ⟨k.1, by omega⟩) *
        Equiv.swap (⟨k.1 - 1, by omega⟩ : Fin (m + 1)) ⟨k.1, by omega⟩ = s.σ := by
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    have h_anti' : ∀ j : Fin (m + 2), Antitone (fun i : Fin (m + 1) =>
        (s.v₀ i : ℕ) + if (((s.σ * Equiv.swap (⟨k.1 - 1, by omega⟩ : Fin (m + 1)) ⟨k.1, by omega⟩) *
          Equiv.swap (⟨k.1 - 1, by omega⟩ : Fin (m + 1)) ⟨k.1, by omega⟩).symm i : ℕ) < j.1 then 1 else 0) := by
      intro j
      rw [h_mul_swap]
      exact s.antitone_step j
    split_ifs with h_anti_1
    · congr 1
      apply Prod.ext
      · refine gridSimplex_ext rfl ?_
        dsimp only
        rw [mul_assoc, Equiv.swap_mul_self, mul_one]
      · rfl
    · exact absurd h_anti' h_anti_1

private lemma opp_preserves_goodFacet {m N : ℕ} (c : (Fin (m + 1) → ℕ) → Fin (m + 2))
    (p q : GridSimplex (m + 1) N × Fin (m + 2)) (h : opp p = some q) :
    IsGoodFacet c q ↔ IsGoodFacet c p := by
  have h_sets : ∀ p q : GridSimplex (m + 1) N × Fin (m + 2), opp p = some q →
      (Finset.univ.erase q.2).image (fun j => q.1.vertex j) ⊆
        (Finset.univ.erase p.2).image (fun j => p.1.vertex j) := by
    intro ⟨s, k⟩ ⟨s', k'⟩ hpq
    dsimp only [opp] at hpq
    split_ifs at hpq with hk0 h_lt hkn h_pos h_anti
    · cases hpq
      intro v hv
      rw [Finset.mem_image] at hv ⊢
      obtain ⟨j, hj, rfl⟩ := hv
      rw [Finset.mem_erase] at hj
      have hj_ne_val : j.1 ≠ m + 1 := fun h => hj.1 (Fin.ext h)
      have hj_lt : j.1 < m + 1 := by have := j.2; omega
      refine ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
        have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, ?_⟩
      ext i
      dsimp only [GridSimplex.vertex]
      have hrot : ((s.σ * finRotate (m + 1)).symm i : ℕ) = ((finRotate (m + 1)).symm (s.σ.symm i) : ℕ) := rfl
      rw [hrot]
      by_cases hi : i = s.σ 0
      · subst hi
        have hsymm : s.σ.symm (s.σ 0) = 0 := by simp
        rw [hsymm]
        have hrot0 : ((finRotate (m + 1)).symm 0 : ℕ) = m := by simp [finRotate_symm_apply]
        rw [hrot0]
        have hnot : ¬ m < j.1 := by omega
        simp [hnot]
      · have hne0 : s.σ.symm i ≠ 0 := fun h => hi (s.σ.symm_apply_eq.mp h)
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := by omega
          apply hne0; ext; have := (s.σ.symm i).2; omega
        have hpos : 0 < (s.σ.symm i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne0)
        have h1_val : ((1 : Fin (m + 1)) : ℕ) = 1 :=
          (Fin.val_one' (m + 1)).trans (Nat.mod_eq_of_lt (Nat.succ_lt_succ hm_pos))
        have h1_le : (1 : Fin (m + 1)) ≤ s.σ.symm i := by
          change ((1 : Fin (m + 1)) : ℕ) ≤ (s.σ.symm i : ℕ); rw [h1_val]; exact hpos
        have hrot_pos : ((finRotate (m + 1)).symm (s.σ.symm i) : ℕ) = (s.σ.symm i : ℕ) - 1 := by
          rw [finRotate_symm_apply, Fin.sub_val_of_le h1_le, h1_val]
        rw [hrot_pos]
        simp only [hi, ↓reduceDIte]
        have hiff : (s.σ.symm i : ℕ) - 1 < j.1 ↔ (s.σ.symm i : ℕ) < j.1 + 1 := by omega
        simp [hiff]
    · cases hpq
      intro v hv
      rw [Finset.mem_image] at hv ⊢
      obtain ⟨j, hj, rfl⟩ := hv
      rw [Finset.mem_erase] at hj
      have hj_ne_val : j.1 ≠ 0 := fun h => hj.1 (Fin.ext h)
      have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj_ne_val
      refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
        have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, ?_⟩
      ext i
      dsimp only [GridSimplex.vertex]
      have hrot : ((s.σ * (finRotate (m + 1)).symm).symm i : ℕ) = (finRotate (m + 1) (s.σ.symm i) : ℕ) := rfl
      rw [hrot]
      by_cases hi : i = s.σ ⟨m, Nat.lt_succ_self m⟩
      · subst hi
        have hsymm : s.σ.symm (s.σ ⟨m, Nat.lt_succ_self m⟩) = ⟨m, Nat.lt_succ_self m⟩ := by simp
        rw [hsymm]
        have hrotm : (finRotate (m + 1) ⟨m, Nat.lt_succ_self m⟩ : ℕ) = 0 := by
          rw [finRotate_apply, Fin.val_add]
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · simp
          · rw [(Fin.val_one' (m + 1)).trans (Nat.mod_eq_of_lt (Nat.succ_lt_succ hm_pos))]
            simp
        rw [hrotm]
        simp only [↓reduceDIte, hj_pos, ↓reduceIte]
        have hj_le : j.1 ≤ m + 1 := Nat.le_of_lt_succ j.2
        have hnotm : ¬ m < j.1 - 1 := by omega
        simp only [hnotm, ↓reduceIte, add_zero]
        omega
      · have hne : s.σ.symm i ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => hi (s.σ.symm_apply_eq.mp h)
        have h_lt_succ := (s.σ.symm i).2
        have hne_val : (s.σ.symm i : ℕ) ≠ m := Fin.val_ne_of_ne hne
        have hltm : (s.σ.symm i : ℕ) < m := by omega
        have hm_pos : 0 < m := by omega
        have hrot_lt : (finRotate (m + 1) (s.σ.symm i) : ℕ) = (s.σ.symm i : ℕ) + 1 := by
          rw [finRotate_apply, Fin.val_add, (Fin.val_one' (m + 1)).trans (Nat.mod_eq_of_lt (Nat.succ_lt_succ hm_pos))]
          exact Nat.mod_eq_of_lt (Nat.succ_lt_succ hltm)
        rw [hrot_lt]
        simp only [hi, ↓reduceDIte]
        have hiff : (s.σ.symm i : ℕ) + 1 < j.1 ↔ (s.σ.symm i : ℕ) < j.1 - 1 := by omega
        simp [hiff]
    · cases hpq
      intro v hv
      rw [Finset.mem_image] at hv ⊢
      obtain ⟨j, hj, rfl⟩ := hv
      rw [Finset.mem_erase] at hj
      exact ⟨j, Finset.mem_erase.mpr hj, (vertex_swap_ne s k hk0 hkn h_anti hj.1).symm⟩
  have h_sub1 := h_sets p q h
  have h_sub2 := h_sets q p (opp_symm p q h).2
  have h_eq : (Finset.univ.erase q.2).image (fun j => q.1.vertex j) =
      (Finset.univ.erase p.2).image (fun j => p.1.vertex j) :=
    le_antisymm h_sub1 h_sub2
  have h_img_eq : (Finset.univ.erase q.2).image (fun j => c (q.1.vertex j)) =
      (Finset.univ.erase p.2).image (fun j => c (p.1.vertex j)) := by
    have h1 : (Finset.univ.erase q.2).image (fun j => c (q.1.vertex j)) =
        ((Finset.univ.erase q.2).image (fun j => q.1.vertex j)).image c := by
      rw [Finset.image_image]; rfl
    have h2 : (Finset.univ.erase p.2).image (fun j => c (p.1.vertex j)) =
        ((Finset.univ.erase p.2).image (fun j => p.1.vertex j)).image c := by
      rw [Finset.image_image]; rfl
    rw [h1, h2, h_eq]
  simp only [IsGoodFacet, h_img_eq]

private lemma opp_none_of_isGoodFacet {m N : ℕ} (_hN : 0 < N)
    (c : (Fin (m + 1) → ℕ) → Fin (m + 2))
    (hc : IsSpernerColoring (m + 1) N c)
    (p : GridSimplex (m + 1) N × Fin (m + 2))
    (hp_good : IsGoodFacet c p) (hp_none : opp p = none) :
    p.2 = ⟨m + 1, Nat.lt_succ_self _⟩ ∧
      (p.1.v₀ (p.1.σ ⟨m, Nat.lt_succ_self m⟩) : ℕ) = 0 := by
  rcases p with ⟨s, k⟩
  dsimp only [opp] at hp_none
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceDIte] at hp_none
    split_ifs at hp_none with h_lt
    have h_eqN : (s.v₀ (s.σ 0) : ℕ) + 1 = N := by
      have := (s.v₀ (s.σ 0)).2; omega
    exfalso
    have h0_mem : (0 : Fin (m + 2)) ∈ Finset.univ.erase ⟨m + 1, Nat.lt_succ_self _⟩ :=
      Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp), Finset.mem_univ _⟩
    dsimp only [IsGoodFacet] at hp_good
    rw [← hp_good, Finset.mem_image] at h0_mem
    obtain ⟨j, hj, hcj⟩ := h0_mem
    rw [Finset.mem_erase] at hj
    have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj.1 (Fin.ext (by omega)))
    have h_vj0 : s.vertex j 0 = N := by
      have h_leN : s.vertex j 0 ≤ N := s.vertex_le j 0
      have h_ge : s.vertex j (s.σ 0) ≤ s.vertex j 0 := s.vertex_antitone j (Fin.zero_le _)
      have h_s0 : s.vertex j (s.σ 0) = N := by
        dsimp only [GridSimplex.vertex]
        have hsymm : (s.σ.symm (s.σ 0) : ℕ) = 0 := by simp
        rw [hsymm]
        simp [hj_pos, h_eqN]
      omega
    exact (hc (s.vertex j) (s.vertex_antitone j) (s.vertex_le j)).1 (Nat.succ_pos m) h_vj0 hcj
  · simp only [hk0, ↓reduceDIte] at hp_none
    by_cases hkn : k.1 = m + 1
    · simp only [hkn, ↓reduceDIte] at hp_none
      split_ifs at hp_none with h_pos
      have h_zero : (s.v₀ (s.σ ⟨m, Nat.lt_succ_self m⟩) : ℕ) = 0 := by omega
      exact ⟨Fin.ext hkn, h_zero⟩
    · simp only [hkn, ↓reduceDIte] at hp_none
      split_ifs at hp_none with h_anti
      exfalso
      have hk_lt : k.1 < m + 1 := by have := k.2; omega
      have hk0_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      let k₁ : Fin (m + 1) := ⟨k.1 - 1, by omega⟩
      let k₂ : Fin (m + 1) := ⟨k.1, hk_lt⟩
      let σ' := s.σ * Equiv.swap k₁ k₂
      have h_not_k : ¬ Antitone (fun i : Fin (m + 1) =>
          (s.v₀ i : ℕ) + if (σ'.symm i : ℕ) < k.1 then 1 else 0) := by
        intro hk_anti
        apply h_anti
        intro j
        by_cases hjk : j = k
        · subst hjk; exact hk_anti
        · have h_eq : (fun i : Fin (m + 1) =>
              (s.v₀ i : ℕ) + if (σ'.symm i : ℕ) < j.1 then 1 else 0) = s.vertex j := by
            ext i
            dsimp only [GridSimplex.vertex]
            congr 1
            have hsymm : σ'.symm i = Equiv.swap k₁ k₂ (s.σ.symm i) := rfl
            rw [hsymm]
            have hj_ne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
            by_cases h1 : s.σ.symm i = k₁
            · rw [h1, Equiv.swap_apply_left]
              have hiff : k₂.1 < j.1 ↔ k₁.1 < j.1 := by dsimp [k₁, k₂]; omega
              simp [hiff]
            · by_cases h2 : s.σ.symm i = k₂
              · rw [h2, Equiv.swap_apply_right]
                have hiff : k₁.1 < j.1 ↔ k₂.1 < j.1 := by dsimp [k₁, k₂]; omega
                simp [hiff]
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          rw [h_eq]
          exact s.vertex_antitone j
      rw [Antitone] at h_not_k
      push Not at h_not_k
      obtain ⟨i₁, i₂, hi_le, hi_lt⟩ := h_not_k
      have hi_lt' : i₁ < i₂ := lt_of_le_of_ne hi_le (fun h => by subst h; exact lt_irrefl _ hi_lt)
      let a := s.σ k₁
      let b := s.σ k₂
      let km : Fin (m + 2) := ⟨k.1 - 1, by omega⟩
      let kp : Fin (m + 2) := ⟨k.1 + 1, by omega⟩
      have h_step_km : ∀ i : Fin (m + 1),
          (s.v₀ i : ℕ) + (if (σ'.symm i : ℕ) < k.1 then 1 else 0) =
            s.vertex km i + (if i = b then 1 else 0) := by
        intro i
        dsimp only [GridSimplex.vertex, km]
        have hsymm : σ'.symm i = Equiv.swap k₁ k₂ (s.σ.symm i) := rfl
        rw [hsymm]
        by_cases h1 : s.σ.symm i = k₁
        · have hib : i ≠ b := fun h => by
            dsimp only [b] at h
            have h_eq' : s.σ k₁ = s.σ k₂ := by rw [← h, ← h1]; simp
            have := congrArg Fin.val (s.σ.injective h_eq')
            dsimp [k₁, k₂] at this; omega
          rw [h1, Equiv.swap_apply_left]
          simp [k₂, k₁, hib]
        · by_cases h2 : s.σ.symm i = k₂
          · have hib : i = b := s.σ.symm_apply_eq.mp h2
            rw [h2, Equiv.swap_apply_right]
            simp [k₁, k₂, hib, hk0_pos]
          · have hib : i ≠ b := fun h => h2 (s.σ.symm_apply_eq.mpr h)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            have hne1 : (s.σ.symm i : ℕ) ≠ k.1 - 1 := fun h => h1 (Fin.ext h)
            have hne2 : (s.σ.symm i : ℕ) ≠ k.1 := fun h => h2 (Fin.ext h)
            have hiff : (s.σ.symm i : ℕ) < k.1 ↔ (s.σ.symm i : ℕ) < k.1 - 1 := by omega
            simp [hib, hiff]
      rw [h_step_km i₁, h_step_km i₂] at hi_lt
      have h_km_anti := s.vertex_antitone km hi_le
      have hi2_b : i₂ = b := by
        by_contra hne
        simp only [hne, ↓reduceIte, add_zero] at hi_lt
        have : s.vertex km i₁ ≤ s.vertex km i₁ + if i₁ = b then 1 else 0 := Nat.le_add_right _ _
        omega
      subst hi2_b
      have hi1_nb : i₁ ≠ b := hi_lt'.ne
      simp only [hi1_nb, ↓reduceIte, add_zero] at hi_lt
      have h_eq_b : s.vertex km i₁ = s.vertex km b := by omega
      have hb_pos : 0 < b.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hi_lt'
      let b_prev : Fin (m + 1) := ⟨b.1 - 1, by omega⟩
      have hb_prev_lt : b_prev < b := by change b.1 - 1 < b.1; omega
      have hi1_le_prev : i₁ ≤ b_prev := by change i₁.1 ≤ b.1 - 1; have : i₁.1 < b.1 := hi_lt'; omega
      have h_prev_eq : s.vertex km b_prev = s.vertex km b := by
        have h1 := s.vertex_antitone km hi1_le_prev
        have h2 := s.vertex_antitone km hb_prev_lt.le
        omega
      have ha_eq_prev : a = b_prev := by
        by_contra ha_ne
        have h_kp_anti := s.vertex_antitone kp hb_prev_lt.le
        have h_kp_b : s.vertex kp b = s.vertex km b + 1 := by
          dsimp only [GridSimplex.vertex, kp, km]
          have hsymm : (s.σ.symm b : ℕ) = k.1 := by simp [b, k₂]
          rw [hsymm]
          have h1 : ¬ k.1 < k.1 - 1 := by omega
          have h2 : k.1 < k.1 + 1 := by omega
          simp [h1, h2]
        have h_kp_prev : s.vertex kp b_prev = s.vertex km b_prev := by
          dsimp only [GridSimplex.vertex, kp, km]
          have hne1 : s.σ.symm b_prev ≠ k₁ := fun h => ha_ne (s.σ.symm_apply_eq.mp h).symm
          have hne2 : s.σ.symm b_prev ≠ k₂ := fun h => hb_prev_lt.ne (s.σ.symm_apply_eq.mp h)
          have hnv1 : (s.σ.symm b_prev : ℕ) ≠ k.1 - 1 := fun h => hne1 (Fin.ext h)
          have hnv2 : (s.σ.symm b_prev : ℕ) ≠ k.1 := fun h => hne2 (Fin.ext h)
          have hiff : (s.σ.symm b_prev : ℕ) < k.1 + 1 ↔ (s.σ.symm b_prev : ℕ) < k.1 - 1 := by omega
          simp [hiff]
        omega
      have h_all_eq : ∀ j : Fin (m + 2), j ≠ k → s.vertex j b_prev = s.vertex j b := by
        intro j hj
        have hj_ne : j.1 ≠ k.1 := fun h => hj (Fin.ext h)
        dsimp only [GridSimplex.vertex]
        have hsymm_a : (s.σ.symm b_prev : ℕ) = k.1 - 1 := by
          rw [← ha_eq_prev]; simp [a, k₁]
        have hsymm_b : (s.σ.symm b : ℕ) = k.1 := by simp [b, k₂]
        have h_km_eq : s.vertex km b_prev = s.vertex km b := h_prev_eq
        dsimp only [GridSimplex.vertex, km] at h_km_eq
        rw [hsymm_a, hsymm_b] at h_km_eq ⊢
        have h_not1 : ¬ k.1 - 1 < k.1 - 1 := lt_irrefl _
        have h_not2 : ¬ k.1 < k.1 - 1 := by omega
        simp only [h_not1, h_not2, ↓reduceIte, add_zero] at h_km_eq
        have hiff : k.1 - 1 < j.1 ↔ k.1 < j.1 := by omega
        simp [hiff, h_km_eq]
      have hb_mem : (⟨b.1, by omega⟩ : Fin (m + 2)) ∈ Finset.univ.erase ⟨m + 1, Nat.lt_succ_self _⟩ :=
        Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by have := b.2; dsimp; omega), Finset.mem_univ _⟩
      dsimp only [IsGoodFacet] at hp_good
      rw [← hp_good, Finset.mem_image] at hb_mem
      obtain ⟨j, hj, hcj⟩ := hb_mem
      rw [Finset.mem_erase] at hj
      exact (hc (s.vertex j) (s.vertex_antitone j) (s.vertex_le j)).2.1 b hb_pos (h_all_eq j hj.1) hcj

private lemma sigma_last_eq_last {m N : ℕ} (s : GridSimplex (m + 1) N)
    (h_zero : (s.v₀ (s.σ ⟨m, Nat.lt_succ_self m⟩) : ℕ) = 0) :
    s.σ ⟨m, Nat.lt_succ_self m⟩ = ⟨m, Nat.lt_succ_self m⟩ := by
  by_contra hne
  have h_ant := s.vertex_antitone ⟨m, by omega⟩
  let i₀ := s.σ ⟨m, Nat.lt_succ_self m⟩
  have hi₀_lt : i₀.1 < m := by
    have h1 : i₀.1 < m + 1 := i₀.2
    have h2 : i₀.1 ≠ m := Fin.val_ne_of_ne hne
    omega
  have h_v_i₀ : s.vertex ⟨m, by omega⟩ i₀ = 0 := by
    dsimp only [GridSimplex.vertex]
    have : (s.σ.symm i₀ : ℕ) = m := by simp [i₀]
    rw [this]; simp [i₀, h_zero]
  have h_v_m : s.vertex ⟨m, by omega⟩ ⟨m, Nat.lt_succ_self m⟩ ≥ 1 := by
    dsimp only [GridSimplex.vertex]
    have hne_symm : (s.σ.symm ⟨m, Nat.lt_succ_self m⟩ : ℕ) ≠ m := by
      intro heq; exact hne (s.σ.symm_apply_eq.mp (Fin.ext heq)).symm
    have hlt : (s.σ.symm ⟨m, Nat.lt_succ_self m⟩ : ℕ) < m := by
      have := (s.σ.symm ⟨m, Nat.lt_succ_self m⟩).2; omega
    simp [hlt]
  have := h_ant (show i₀ ≤ ⟨m, Nat.lt_succ_self m⟩ from by change i₀.1 ≤ m; omega)
  omega

open Classical in
private lemma sperner_parity (n N : ℕ) (hN : 0 < N) :
    ∀ c : (Fin n → ℕ) → Fin (n + 1), IsSpernerColoring n N c →
      ((Finset.univ : Finset (GridSimplex n N)).filter (fun s => IsPanchromatic s c)).card % 2 = 1 := by
  induction n with
  | zero =>
    intro c _
    have h_uniq : (Finset.univ : Finset (GridSimplex 0 N)) =
        {⟨Fin.elim0, 1, fun _ i => i.elim0⟩} := by
      apply Finset.ext; intro s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply gridSimplex_ext <;> ext i <;> exact i.elim0
    have h_pan : IsPanchromatic (⟨Fin.elim0, 1, fun _ i => i.elim0⟩ : GridSimplex 0 N) c := by
      apply Finset.ext; intro y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨0, Fin.ext (by simp [Fin.eq_zero y])⟩
    rw [Finset.filter_eq_self.mpr (fun s _ => by
      have hs : s = ⟨Fin.elim0, 1, fun _ i => i.elim0⟩ := by
        apply gridSimplex_ext <;> ext i <;> exact i.elim0
      rw [hs]; exact h_pan)]
    rw [h_uniq, Finset.card_singleton]
  | succ m ih =>
    intro c hc
    rw [← card_goodFacet_mod_two]
    let S : Finset (GridSimplex (m + 1) N × Fin (m + 2)) :=
      Finset.univ.filter (fun p => IsGoodFacet c p)
    have hS : ∀ p ∈ S, ∀ q, opp p = some q → q ∈ S := by
      intro p hp q hpq
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, (opp_preserves_goodFacet c p q hpq).mpr hp.2⟩
    have h_mod := card_mod_two_of_partial_involution opp opp_symm S hS
    rw [h_mod]
    let c' : (Fin m → ℕ) → Fin (m + 1) := fun v =>
      let val := c (Fin.snoc (α := fun _ => ℕ) v 0)
      if h : val.1 < m + 1 then ⟨val.1, h⟩ else 0
    have hc' : IsSpernerColoring m N c' := by
      intro v hv_anti hv_le
      have hv0_anti : Antitone (Fin.snoc (α := fun _ => ℕ) v 0) := by
        intro i j hij
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · simpa using hv_anti (Fin.castSucc_le_castSucc_iff.mp hij)
        · simp
        · exfalso; have := Fin.le_def.mp hij; simp at this; omega
        · simp
      have hv0_le : ∀ i, Fin.snoc (α := fun _ => ℕ) v 0 i ≤ N := by
        intro i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · simpa using hv_le i'
        · simp
      have hc0 := hc (Fin.snoc (α := fun _ => ℕ) v 0) hv0_anti hv0_le
      have h_ne_last : (c (Fin.snoc (α := fun _ => ℕ) v 0)).1 < m + 1 := by
        have h_ne := hc0.2.2 (Nat.succ_pos m) (by
          change Fin.snoc (α := fun _ => ℕ) v 0 (Fin.last m) = 0
          exact Fin.snoc_last _ _)
        have h_lt := (c (Fin.snoc (α := fun _ => ℕ) v 0)).2
        have : (c (Fin.snoc (α := fun _ => ℕ) v 0)).1 ≠ m + 1 := fun h => h_ne (Fin.ext h)
        omega
      have hc'_eq : (c' v).1 = (c (Fin.snoc (α := fun _ => ℕ) v 0)).1 := by
        dsimp only [c']; split_ifs; rfl
      refine ⟨fun hm0 h0 => ?_, fun i hi heq => ?_, fun hm0 h_last => ?_⟩
      · intro heq0
        apply hc0.1 (Nat.succ_pos m) (by
          change Fin.snoc (α := fun _ => ℕ) v 0 (Fin.castSucc ⟨0, hm0⟩) = N
          rw [Fin.snoc_castSucc]; exact h0)
        ext; rw [← hc'_eq, heq0]; rfl
      · intro heqi
        apply hc0.2.1 ⟨i.1, by omega⟩ hi (by
          change Fin.snoc (α := fun _ => ℕ) v 0 (Fin.castSucc ⟨i.1 - 1, by omega⟩) =
            Fin.snoc (α := fun _ => ℕ) v 0 (Fin.castSucc i)
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact heq)
        ext; rw [← hc'_eq, heqi]
      · intro heqm
        apply hc0.2.1 ⟨m, Nat.lt_succ_self m⟩ hm0 (by
          change Fin.snoc (α := fun _ => ℕ) v 0 (Fin.castSucc ⟨m - 1, Nat.sub_lt hm0 one_pos⟩) =
            Fin.snoc (α := fun _ => ℕ) v 0 (Fin.last m)
          rw [Fin.snoc_castSucc, Fin.snoc_last]; exact h_last)
        ext; rw [← hc'_eq, heqm]
    have h_ih := ih c' hc'
    -- Bijection between {p ∈ S | opp p = none} and {s' : GridSimplex m N | IsPanchromatic s' c'}
    have h_bij : (S.filter (fun p => opp p = none)).card =
        ((Finset.univ : Finset (GridSimplex m N)).filter (fun s' => IsPanchromatic s' c')).card := by
      refine Finset.card_bij
        (fun p hp =>
          let s := p.1
          ⟨fun i => s.v₀ i.castSucc,
           { toFun := fun k => ⟨(s.σ k.castSucc).1, by
               have hk_ne : k.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ :=
                 Fin.ext_iff.not.mpr (by simp; omega)
               have h_none := (Finset.mem_filter.mp hp).2
               have h_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
               have hσm := sigma_last_eq_last s (opp_none_of_isGoodFacet hN c hc p h_good h_none).2
               have h_ne_m := s.σ.injective.ne hk_ne
               rw [hσm] at h_ne_m
               have h1 : (s.σ k.castSucc).1 < m + 1 := (s.σ k.castSucc).2
               have h2 : (s.σ k.castSucc).1 ≠ m := Fin.val_ne_of_ne h_ne_m
               omega⟩,
             invFun := fun i => ⟨(s.σ.symm i.castSucc).1, by
               have hi_ne : i.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ :=
                 Fin.ext_iff.not.mpr (by simp; omega)
               have h_none := (Finset.mem_filter.mp hp).2
               have h_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
               have hσm := sigma_last_eq_last s (opp_none_of_isGoodFacet hN c hc p h_good h_none).2
               have h_symm_m : s.σ.symm ⟨m, Nat.lt_succ_self m⟩ = ⟨m, Nat.lt_succ_self m⟩ :=
                 s.σ.symm_apply_eq.mpr hσm.symm
               have h_ne_m := s.σ.symm.injective.ne hi_ne
               rw [h_symm_m] at h_ne_m
               have h1 : (s.σ.symm i.castSucc).1 < m + 1 := (s.σ.symm i.castSucc).2
               have h2 : (s.σ.symm i.castSucc).1 ≠ m := Fin.val_ne_of_ne h_ne_m
               omega⟩,
             left_inv := fun k => Fin.ext (by simp),
             right_inv := fun i => Fin.ext (by simp) },
           fun k i j hij => by
             simpa [Fin.castSucc_le_castSucc_iff] using
               s.antitone_step ⟨k.1, by omega⟩ (Fin.castSucc_le_castSucc_iff.mpr hij)⟩)
        (fun p hp => by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have h_none := (Finset.mem_filter.mp hp).2
          have h_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hp_spec := opp_none_of_isGoodFacet hN c hc p h_good h_none
          have hσm := sigma_last_eq_last p.1 hp_spec.2
          apply Finset.ext; intro y
          simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          have hy_mem : (⟨y.1, by omega⟩ : Fin (m + 2)) ∈ Finset.univ.erase ⟨m + 1, Nat.lt_succ_self _⟩ :=
            Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp; omega), Finset.mem_univ _⟩
          dsimp only [IsGoodFacet] at h_good
          rw [← h_good, Finset.mem_image] at hy_mem
          obtain ⟨j, hj, hcj⟩ := hy_mem
          rw [Finset.mem_erase] at hj
          have hj_ne_val : j.1 ≠ m + 1 := fun h =>
            hj.1 (Fin.ext (h.trans (congrArg Fin.val hp_spec.1).symm))
          have hj_lt : j.1 < m + 1 := by have := j.2; omega
          refine ⟨⟨j.1, hj_lt⟩, ?_⟩
          have h_c_eq : ∀ (w : Fin m → ℕ),
              (∀ i : Fin m, w i = (p.1.v₀ i.castSucc : ℕ) +
                if ((p.1.σ.symm i.castSucc).1 : ℕ) < j.1 then 1 else 0) →
              c (Fin.snoc (α := fun _ => ℕ) w 0) = ⟨y.1, by omega⟩ := by
            intro w hw
            rw [← hcj]
            congr 1
            ext i
            rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
            · rw [Fin.snoc_castSucc, hw i']; rfl
            · simp only [Fin.snoc_last, GridSimplex.vertex]
              have hv0m : (p.1.v₀ ⟨m, Nat.lt_succ_self m⟩ : ℕ) = 0 := by
                have := hp_spec.2; rwa [hσm] at this
              have hsymm_m : (p.1.σ.symm ⟨m, Nat.lt_succ_self m⟩ : ℕ) = m := by
                have := p.1.σ.symm_apply_eq.mpr hσm.symm; simp [this]
              have hnot : ¬ m < j.1 := by omega
              change 0 = (p.1.v₀ ⟨m, Nat.lt_succ_self m⟩ : ℕ) +
                if (p.1.σ.symm ⟨m, Nat.lt_succ_self m⟩ : ℕ) < j.1 then 1 else 0
              rw [hv0m, hsymm_m]
              simp [hnot]
          dsimp only [c']
          rw [h_c_eq _ (fun i => by simp [GridSimplex.vertex])]
          simp [y.2])
        (fun p₁ hp₁ p₂ hp₂ h_eq => by
          have h_none1 := (Finset.mem_filter.mp hp₁).2
          have h_good1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
          have hp1 := opp_none_of_isGoodFacet hN c hc p₁ h_good1 h_none1
          have h_none2 := (Finset.mem_filter.mp hp₂).2
          have h_good2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
          have hp2 := opp_none_of_isGoodFacet hN c hc p₂ h_good2 h_none2
          have hσm1 := sigma_last_eq_last p₁.1 hp1.2
          have hσm2 := sigma_last_eq_last p₂.1 hp2.2
          apply Prod.ext _ (hp1.1.trans hp2.1.symm)
          apply gridSimplex_ext
          · ext i
            rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
            · exact congrArg Fin.val (congrFun (congrArg GridSimplex.v₀ h_eq) i')
            · have hv1 : (p₁.1.v₀ ⟨m, Nat.lt_succ_self m⟩ : ℕ) = 0 := by have := hp1.2; rwa [hσm1] at this
              have hv2 : (p₂.1.v₀ ⟨m, Nat.lt_succ_self m⟩ : ℕ) = 0 := by have := hp2.2; rwa [hσm2] at this
              change (p₁.1.v₀ ⟨m, Nat.lt_succ_self m⟩ : ℕ) = (p₂.1.v₀ ⟨m, Nat.lt_succ_self m⟩ : ℕ)
              omega
          · ext k
            rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
            · have h_k' := congrArg (fun x => (x.σ k' : ℕ)) h_eq
              exact h_k'
            · change (p₁.1.σ ⟨m, Nat.lt_succ_self m⟩ : ℕ) = (p₂.1.σ ⟨m, Nat.lt_succ_self m⟩ : ℕ)
              rw [hσm1, hσm2])
        (fun s' hs' => by
          rw [Finset.mem_filter] at hs'
          let v₀ : Fin (m + 1) → Fin N := Fin.snoc s'.v₀ ⟨0, hN⟩
          let σ : Equiv.Perm (Fin (m + 1)) :=
            { toFun := Fin.snoc (fun k => (s'.σ k).castSucc) ⟨m, Nat.lt_succ_self m⟩,
              invFun := Fin.snoc (fun i => (s'.σ.symm i).castSucc) ⟨m, Nat.lt_succ_self m⟩,
              left_inv := fun k => by
                rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
                · simp [Fin.snoc_castSucc]
                · change Fin.snoc (α := fun _ => Fin (m + 1)) _ _
                    (Fin.snoc (α := fun _ => Fin (m + 1)) _ _ (Fin.last m)) = Fin.last m
                  rw [Fin.snoc_last]; exact Fin.snoc_last _ _,
              right_inv := fun i => by
                rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
                · simp [Fin.snoc_castSucc]
                · change Fin.snoc (α := fun _ => Fin (m + 1)) _ _
                    (Fin.snoc (α := fun _ => Fin (m + 1)) _ _ (Fin.last m)) = Fin.last m
                  rw [Fin.snoc_last]; exact Fin.snoc_last _ _ }
          let s : GridSimplex (m + 1) N := ⟨v₀, σ, fun k i j hij => by
            rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
            rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
            · by_cases hk : k.1 = m + 1
              · have h_symm_i : (σ.symm i'.castSucc : ℕ) < k.1 := by
                  rw [hk]; exact Fin.isLt _
                have h_symm_j : (σ.symm j'.castSucc : ℕ) < k.1 := by
                  rw [hk]; exact Fin.isLt _
                simp only [v₀, Fin.snoc_castSucc, h_symm_i, h_symm_j, ↓reduceIte]
                have h_v0 : (s'.v₀ j' : ℕ) ≤ (s'.v₀ i' : ℕ) := by
                  have h_ant0 := s'.vertex_antitone 0 (Fin.castSucc_le_castSucc_iff.mp hij)
                  dsimp only [GridSimplex.vertex] at h_ant0
                  simpa using h_ant0
                omega
              · have hk_lt : k.1 < m + 1 := by omega
                have h_le' := s'.vertex_antitone ⟨k.1, hk_lt⟩ (Fin.castSucc_le_castSucc_iff.mp hij)
                dsimp only [GridSimplex.vertex] at h_le'
                have h_symm_eq : ∀ x : Fin m, (σ.symm x.castSucc : ℕ) = (s'.σ.symm x : ℕ) := by
                  intro x; simp [σ, Fin.snoc_castSucc]
                simp only [v₀, Fin.snoc_castSucc, h_symm_eq]
                exact h_le'
            · simp only [v₀, Fin.snoc_castSucc, Fin.snoc_last]
              have h_symm_m : (σ.symm (Fin.last m) : ℕ) = m := by
                change (Fin.snoc (α := fun _ => Fin (m + 1)) (fun i => (s'.σ.symm i).castSucc)
                  (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) (Fin.last m) : ℕ) = m
                rw [Fin.snoc_last]
              rw [h_symm_m]
              by_cases hk : k.1 = m + 1
              · simp only [hk, Nat.lt_succ_self, ↓reduceIte, zero_add]
                have h_symm_i : (σ.symm i'.castSucc : ℕ) < m + 1 := Fin.isLt _
                simp only [h_symm_i, ↓reduceIte]
                omega
              · have hnot : ¬ m < k.1 := by have := k.2; omega
                simp [hnot]
            · exfalso; have := Fin.le_def.mp hij; simp at this; omega
            · simp⟩
          refine ⟨(s, ⟨m + 1, Nat.lt_succ_self _⟩), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
          · apply Finset.ext; intro y
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · rintro ⟨j, hj, rfl⟩
              have hj_ne_val : j.1 ≠ m + 1 := fun h => hj (Fin.ext h)
              have hj_lt : j.1 < m + 1 := by have := j.2; omega
              have h_ne := (hc (s.vertex j) (s.vertex_antitone j) (s.vertex_le j)).2.2 (Nat.succ_pos m) (by
                dsimp only [GridSimplex.vertex, s, v₀, σ]
                change (Fin.snoc (α := fun _ => Fin N) s'.v₀ (⟨0, hN⟩ : Fin N) (Fin.last m) : ℕ) +
                  (if (σ.symm (Fin.last m) : ℕ) < j.1 then 1 else 0) = 0
                have h_symm_m : (σ.symm (Fin.last m) : ℕ) = m := by
                  change (Fin.snoc (α := fun _ => Fin (m + 1)) (fun i => (s'.σ.symm i).castSucc)
                    (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) (Fin.last m) : ℕ) = m
                  rw [Fin.snoc_last]
                rw [h_symm_m, Fin.snoc_last]
                have hnot : ¬ m < j.1 := by omega
                simp [hnot])
              exact h_ne
            · intro hy
              have hy_ne_val : y.1 ≠ m + 1 := fun h => hy (Fin.ext h)
              have hy_lt : y.1 < m + 1 := by have := y.2; omega
              have h_pan := hs'.2
              have hy' : (⟨y.1, hy_lt⟩ : Fin (m + 1)) ∈ Finset.univ.image (fun k => c' (s'.vertex k)) := by
                rw [h_pan]; exact Finset.mem_univ _
              obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp hy'
              refine ⟨k'.castSucc, Fin.ext_iff.not.mpr (by simp; omega), ?_⟩
              have h_vert : s.vertex k'.castSucc = Fin.snoc (s'.vertex k') 0 := by
                ext i
                rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
                · simp [GridSimplex.vertex, s, v₀, σ, Fin.snoc_castSucc]
                · simp only [GridSimplex.vertex, s, v₀, σ, Fin.snoc_last]
                  have h_symm_m : (σ.symm (Fin.last m) : ℕ) = m := by
                    change (Fin.snoc (α := fun _ => Fin (m + 1)) (fun i => (s'.σ.symm i).castSucc)
                      (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) (Fin.last m) : ℕ) = m
                    rw [Fin.snoc_last]
                  rw [h_symm_m]
                  have hnot : ¬ m < k'.1 := by have := k'.2; omega
                  simp [hnot]
              rw [h_vert]
              have h_ne_last : (c (Fin.snoc (α := fun _ => ℕ) (s'.vertex k') 0)).1 < m + 1 := by
                have h_ant0 : Antitone (Fin.snoc (α := fun _ => ℕ) (s'.vertex k') 0) := by
                  intro i j hij
                  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
                  rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
                  · simpa using s'.vertex_antitone k' (Fin.castSucc_le_castSucc_iff.mp hij)
                  · simp
                  · exfalso; have := Fin.le_def.mp hij; simp at this; omega
                  · simp
                have h_le0 : ∀ i, Fin.snoc (α := fun _ => ℕ) (s'.vertex k') 0 i ≤ N := by
                  intro i
                  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
                  · simpa using s'.vertex_le k' i'
                  · simp
                have h_c_ne := (hc _ h_ant0 h_le0).2.2 (Nat.succ_pos m) (by
                  change Fin.snoc (α := fun _ => ℕ) (s'.vertex k') 0 (Fin.last m) = 0
                  exact Fin.snoc_last _ _)
                have h_c_lt := (c (Fin.snoc (α := fun _ => ℕ) (s'.vertex k') 0)).2
                have h_c_ne_val : (c (Fin.snoc (α := fun _ => ℕ) (s'.vertex k') 0)).1 ≠ m + 1 :=
                  fun h => h_c_ne (Fin.ext h)
                omega
              refine Fin.ext ?_
              have h_c'_val : (c' (s'.vertex k')).1 = (c (Fin.snoc (α := fun _ => ℕ) (s'.vertex k') 0)).1 := by
                dsimp only [c']; split_ifs; rfl
              rw [← h_c'_val]
              exact congrArg Fin.val hk'
          · dsimp only [opp]
            have hkn0 : ¬ (m + 1 = 0) := by omega
            simp only [hkn0, ↓reduceDIte]
            split_ifs with h_pos
            · exfalso
              have hσm : s.σ ⟨m, Nat.lt_succ_self m⟩ = Fin.last m := by
                change Fin.snoc (α := fun _ => Fin (m + 1)) (fun k => (s'.σ k).castSucc)
                  (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) (Fin.last m) = Fin.last m
                exact Fin.snoc_last _ _
              have hv0m : (s.v₀ (Fin.last m) : ℕ) = 0 := by
                change (Fin.snoc (α := fun _ => Fin N) s'.v₀ (⟨0, hN⟩ : Fin N) (Fin.last m) : ℕ) = 0
                rw [Fin.snoc_last]
              rw [hσm, hv0m] at h_pos
              exact Nat.lt_irrefl 0 h_pos
            · rfl
          · apply gridSimplex_ext <;> ext i
            · simp [s, v₀, Fin.snoc_castSucc]
            · simp [s, σ, Fin.snoc_castSucc])
    rw [h_bij]
    exact h_ih

open Classical in
private lemma sperner_ord_grid {n N : ℕ} (hN : 0 < N) (c : (Fin n → ℕ) → Fin (n + 1))
    (hc : IsSpernerColoring n N c) :
    ∃ s : GridSimplex n N, IsPanchromatic s c := by
  have h_odd := sperner_parity n N hN c hc
  have h_pos : 0 < ((Finset.univ : Finset (GridSimplex n N)).filter (fun s => IsPanchromatic s c)).card := by
    omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp h_pos
  exact ⟨s, (Finset.mem_filter.mp hs).2⟩

/-! ### Lower Bound `dim([0, 1]^n) ≥ n` and Full Lebesgue Covering Theorem -/

/-- The ordered `n`-simplex `{x ∈ [0, 1]^n | x_0 ≥ x_1 ≥ ... ≥ x_{n-1}}`, a closed subset of
`Cube n`. -/
private abbrev OrdSimplex (n : ℕ) : Set (Cube n) :=
  {x : Cube n | Antitone (fun i : Fin n => (x i : ℝ))}

private lemma isClosed_ordSimplex (n : ℕ) : IsClosed (OrdSimplex n) := by
  have h_eq : OrdSimplex n = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j),
      {x : Cube n | (x j : ℝ) ≤ (x i : ℝ)} := by
    ext x; simp [Antitone]
  rw [h_eq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  exact isClosed_le (continuous_subtypeVal.comp (continuous_apply j))
    (continuous_subtypeVal.comp (continuous_apply i))

/-- **Lower bound for `[0, 1]^n`**: for every `n ≥ 1`, `[0, 1]^n` does not have covering
dimension at most `n - 1`. -/
public theorem not_hasCoveringDimLe_cube_pred {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasCoveringDimLe (Cube n) (n - 1) := by
  classical
  intro h_dim
  have h_ord_dim : HasCoveringDimLe (OrdSimplex n) (n - 1) :=
    hasCoveringDimLe_of_isClosed h_dim (isClosed_ordSimplex n)
  let U_face : Fin (n + 1) → Set (OrdSimplex n) := fun k =>
    if hk0 : k.1 = 0 then {x | (x.1 ⟨0, hn⟩ : ℝ) < 1}
    else if hkn : k.1 = n then {x | 0 < (x.1 ⟨n - 1, Nat.sub_lt hn one_pos⟩ : ℝ)}
    else {x | (x.1 ⟨k.1, by have := k.2; omega⟩ : ℝ) < (x.1 ⟨k.1 - 1, by omega⟩ : ℝ)}
  have hU_open : ∀ k : Fin (n + 1), IsOpen (U_face k) := by
    intro k
    dsimp only [U_face]
    split_ifs
    · exact isOpen_lt (continuous_subtypeVal.comp ((continuous_apply _).comp continuous_subtypeVal)) continuous_const
    · exact isOpen_lt continuous_const (continuous_subtypeVal.comp ((continuous_apply _).comp continuous_subtypeVal))
    · exact isOpen_lt (continuous_subtypeVal.comp ((continuous_apply _).comp continuous_subtypeVal))
        (continuous_subtypeVal.comp ((continuous_apply _).comp continuous_subtypeVal))
  let 𝒰 : Finset (Set (OrdSimplex n)) := Finset.univ.image U_face
  have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := by
    intro U hU; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hU; exact hU_open k
  have h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, 𝒰, Finset.mem_image]
    by_contra h_none
    push Not at h_none
    have h0 : (x.1 ⟨0, hn⟩ : ℝ) = 1 := by
      have h_not0 := h_none (U_face 0) ⟨0, Finset.mem_univ _, rfl⟩
      simp only [U_face, Fin.val_zero, ↓reduceDIte, Set.mem_ofPred_eq, not_lt] at h_not0
      exact le_antisymm (x.1 ⟨0, hn⟩).2.2 h_not0
    have h_step : ∀ k : ℕ, ∀ hk : k < n, (x.1 ⟨k, hk⟩ : ℝ) = 1 := by
      intro k hk
      induction k with
      | zero => exact h0
      | succ k ih =>
        have hk' : k < n := Nat.lt_of_succ_lt hk
        have h_notk := h_none (U_face ⟨k + 1, by omega⟩) ⟨⟨k + 1, by omega⟩, Finset.mem_univ _, rfl⟩
        simp only [U_face, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          show k + 1 ≠ n by omega, Nat.add_sub_cancel, Set.mem_ofPred_eq, not_lt] at h_notk
        have h_anti := x.2 (show (⟨k, hk'⟩ : Fin n) ≤ ⟨k + 1, hk⟩ from by simp [Fin.le_def])
        have h_ih := ih hk'
        linarith
    have h_last := h_step (n - 1) (Nat.sub_lt hn one_pos)
    have h_notn := h_none (U_face ⟨n, Nat.lt_succ_self n⟩) ⟨⟨n, Nat.lt_succ_self n⟩, Finset.mem_univ _, rfl⟩
    simp only [U_face, show n ≠ 0 by omega, ↓reduceDIte, Set.mem_ofPred_eq, not_lt] at h_notn
    linarith
  obtain ⟨𝒱, h𝒱_open, h𝒱_cov, h𝒱_ref, h𝒱_ord⟩ := h_ord_dim 𝒰 h𝒰_open h𝒰_cov
  have h𝒱_ne : 𝒱.Nonempty := by
    let x0 : OrdSimplex n := ⟨fun _ => ⟨0, le_refl 0, zero_le_one⟩, fun _ _ _ => le_refl 0⟩
    have hx0 : x0 ∈ ⋃ V ∈ 𝒱, V := by rw [h𝒱_cov]; trivial
    simp only [Set.mem_iUnion] at hx0
    obtain ⟨V, hV, _⟩ := hx0
    exact ⟨V, hV⟩
  -- Closed shrinking of 𝒱
  let g_shr : Set (OrdSimplex n) → OrdSimplex n → ℝ := fun V x =>
    if V = Set.univ then 1 else min (Metric.infDist x Vᶜ) 1
  have hg_cont : ∀ V : Set (OrdSimplex n), Continuous (g_shr V) := by
    intro V
    dsimp only [g_shr]
    split_ifs
    · exact continuous_const
    · exact (Metric.continuous_infDist_pt Vᶜ).min continuous_const
  have hg_pos_iff : ∀ V ∈ 𝒱, ∀ x : OrdSimplex n, 0 < g_shr V x ↔ x ∈ V := by
    intro V hV x
    dsimp only [g_shr]
    split_ifs with h_univ
    · subst h_univ; simp
    · have hVc_ne : Vᶜ.Nonempty := Set.ne_empty_iff_nonempty.mp fun h_empty =>
        h_univ (Set.compl_empty_iff.mp h_empty)
      have hVc_closed : IsClosed Vᶜ := (h𝒱_open V hV).isClosed_compl
      rw [lt_min_iff, ← Metric.infDist_pos_iff_notMem_closure hVc_ne, hVc_closed.closure_eq]
      simp [zero_lt_one]
  let F_shr : Set (OrdSimplex n) → Set (OrdSimplex n) := fun V =>
    {x | ∀ W ∈ 𝒱, g_shr W x ≤ g_shr V x}
  have hF_closed : ∀ V : Set (OrdSimplex n), IsClosed (F_shr V) := by
    intro V
    have h_eq : F_shr V = ⋂ W ∈ 𝒱, {x | g_shr W x ≤ g_shr V x} := by ext; simp [F_shr]
    rw [h_eq]
    exact isClosed_biInter fun W _ => isClosed_le (hg_cont W) (hg_cont V)
  have hF_sub : ∀ V ∈ 𝒱, F_shr V ⊆ V := by
    intro V hV x hx
    have hx_cov : x ∈ ⋃ W ∈ 𝒱, W := by rw [h𝒱_cov]; trivial
    simp only [Set.mem_iUnion] at hx_cov
    obtain ⟨W, hW, hxW⟩ := hx_cov
    rw [← hg_pos_iff V hV x]
    exact lt_of_lt_of_le ((hg_pos_iff W hW x).mpr hxW) (hx W hW)
  have hF_cov : ∀ x : OrdSimplex n, ∃ V ∈ 𝒱, x ∈ F_shr V := by
    intro x
    obtain ⟨V, hV, hmax⟩ := 𝒱.exists_max_image (fun W => g_shr W x) h𝒱_ne
    exact ⟨V, hV, fun W hW => hmax W hW⟩
  have h_ex_idx : ∀ V : {V : Set (OrdSimplex n) // V ∈ 𝒱}, ∃ k : Fin (n + 1), V.1 ⊆ U_face k := by
    intro V
    obtain ⟨U, hU, hVU⟩ := h𝒱_ref V.1 V.2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨k, hVU⟩
  choose idx_V hidx_sub using h_ex_idx
  have h_sperner_N : ∀ N : ℕ, 0 < N →
      ∃ (V_tup : Fin (n + 1) → {V : Set (OrdSimplex n) // V ∈ 𝒱})
        (x_tup : Fin (n + 1) → OrdSimplex n),
        (∀ k : Fin (n + 1), idx_V (V_tup k) = k ∧ x_tup k ∈ F_shr (V_tup k).1) ∧
        (∀ k : Fin (n + 1), dist (x_tup k).1 (x_tup 0).1 ≤ 1 / (N : ℝ)) := by
    intro N hN
    let pt : (Fin n → ℕ) → OrdSimplex n := fun v =>
      if h : Antitone v ∧ ∀ i, v i ≤ N then
        ⟨fun i => ⟨(v i : ℝ) / N, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          div_le_one_of_le₀ (by exact_mod_cast h.2 i) (Nat.cast_nonneg _)⟩,
         fun i j hij => div_le_div_of_nonneg_right (by exact_mod_cast h.1 hij) (Nat.cast_nonneg _)⟩
      else ⟨fun _ => ⟨0, le_refl 0, zero_le_one⟩, fun _ _ _ => le_refl 0⟩
    choose V_pt hV_pt_mem hV_pt_F using fun v => hF_cov (pt v)
    let c : (Fin n → ℕ) → Fin (n + 1) := fun v => idx_V ⟨V_pt v, hV_pt_mem v⟩
    have hc : IsSpernerColoring n N c := by
      intro v hv_anti hv_le
      have h_pt_eq : pt v = ⟨fun i => ⟨(v i : ℝ) / N, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          div_le_one_of_le₀ (by exact_mod_cast hv_le i) (Nat.cast_nonneg _)⟩,
         fun i j hij => div_le_div_of_nonneg_right (by exact_mod_cast hv_anti hij) (Nat.cast_nonneg _)⟩ := by
        simp [pt, hv_anti, hv_le]
      have h_in_U : pt v ∈ U_face (c v) :=
        hidx_sub ⟨V_pt v, hV_pt_mem v⟩ (hF_sub (V_pt v) (hV_pt_mem v) (hV_pt_F v))
      refine ⟨fun h0 hv0 heq => ?_, fun i hi hvi heq => ?_, fun h0 hvn heq => ?_⟩
      · rw [heq] at h_in_U
        simp only [U_face, Fin.val_zero, ↓reduceDIte, Set.mem_ofPred_eq, h_pt_eq] at h_in_U
        have : ((v ⟨0, h0⟩ : ℝ) / N) = 1 := by
          rw [hv0, div_self (Nat.cast_pos.mpr hN).ne']
        linarith
      · rw [heq] at h_in_U
        simp only [U_face, show i.1 ≠ 0 by omega, ↓reduceDIte,
          show i.1 ≠ n by have := i.2; omega, Set.mem_ofPred_eq, h_pt_eq] at h_in_U
        rw [hvi] at h_in_U
        exact lt_irrefl _ h_in_U
      · rw [heq] at h_in_U
        simp only [U_face, show n ≠ 0 by omega, ↓reduceDIte, Set.mem_ofPred_eq, h_pt_eq] at h_in_U
        rw [hvn] at h_in_U
        simp at h_in_U
    obtain ⟨s, hs⟩ := sperner_ord_grid hN c hc
    have h_ex_k : ∀ k : Fin (n + 1), ∃ j : Fin (n + 1), c (s.vertex j) = k := by
      intro k
      have hk : k ∈ Finset.univ.image (fun j => c (s.vertex j)) := by rw [hs]; exact Finset.mem_univ k
      simpa using Finset.mem_image.mp hk
    choose j_of hj_of using h_ex_k
    refine ⟨fun k => ⟨V_pt (s.vertex (j_of k)), hV_pt_mem (s.vertex (j_of k))⟩,
      fun k => pt (s.vertex (j_of k)), fun k => ⟨hj_of k, hV_pt_F (s.vertex (j_of k))⟩, fun k => ?_⟩
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Subtype.dist_eq, Real.dist_eq]
    have h_pt_eq : ∀ j : Fin (n + 1),
        ((pt (s.vertex j)).1 i : ℝ) = (s.vertex j i : ℝ) / N := by
      intro j
      have h_cond : Antitone (s.vertex j) ∧ ∀ i', s.vertex j i' ≤ N :=
        ⟨s.vertex_antitone j, s.vertex_le j⟩
      dsimp only [pt]
      split_ifs
      rfl
    have h_diff : |((pt (s.vertex (j_of k))).1 i : ℝ) - ((pt (s.vertex (j_of 0))).1 i : ℝ)| =
        |((s.vertex (j_of k) i : ℝ) - (s.vertex (j_of 0) i : ℝ))| / N := by
      rw [h_pt_eq (j_of k), h_pt_eq (j_of 0), ← sub_div, abs_div,
        abs_of_pos (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
    rw [h_diff]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h_v1 := (s.v₀ i : ℕ)
    dsimp only [GridSimplex.vertex]
    split_ifs <;> norm_num
  choose V_seq x_seq h_seq_spec h_seq_dist using fun m : ℕ => h_sperner_N (m + 1) (Nat.succ_pos m)
  obtain ⟨V_tup, hV_inf⟩ := Finite.exists_infinite_fiber V_seq
  have h_ex_sub : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ V_seq m = V_tup := fun k => by
    obtain ⟨m, hm1, hm2⟩ := Set.infinite_iff_exists_gt.mp (Set.infinite_coe_iff.mp hV_inf) k
    exact ⟨m, hm2.le, hm1⟩
  let φ : ℕ → ℕ := Nat.rec (h_ex_sub 0).choose (fun _ prev => (h_ex_sub (prev + 1)).choose)
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    exact (h_ex_sub (φ k + 1)).choose_spec.1
  have hφ_eq : ∀ k : ℕ, V_seq (φ k) = V_tup := by
    intro k
    cases k with
    | zero => exact (h_ex_sub 0).choose_spec.2
    | succ k => exact (h_ex_sub (φ k + 1)).choose_spec.2
  have h_comp : IsCompact (OrdSimplex n) := (isClosed_ordSimplex n).isCompact
  obtain ⟨x_star, hx_star_mem, ψ, hψ_strict, hx_tendsto⟩ :=
    IsCompact.tendsto_subseq h_comp (x := fun k => (x_seq (φ k) 0).1) (fun k => (x_seq (φ k) 0).2)
  let x_lim : OrdSimplex n := ⟨x_star, hx_star_mem⟩
  have h_tendsto_k : ∀ k : Fin (n + 1),
      Tendsto (fun m => x_seq (φ (ψ m)) k) atTop (𝓝 x_lim) := by
    intro k
    rw [tendsto_subtype_rng]
    rw [Metric.tendsto_atTop] at hx_tendsto ⊢
    intro ε hε
    obtain ⟨M₁, hM₁⟩ := hx_tendsto (ε / 2) (half_pos hε)
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max M₁ M₂, fun m hm => ?_⟩
    have h1 : dist (x_seq (φ (ψ m)) 0).1 x_star < ε / 2 := hM₁ m (le_trans (le_max_left _ _) hm)
    have h_m_ge : M₂ ≤ ψ m := le_trans (le_max_right _ _) (le_trans hm (hψ_strict.id_le m))
    have h_phi_ge : M₂ ≤ φ (ψ m) := le_trans h_m_ge (hφ_strict.id_le (ψ m))
    have h2 : dist (x_seq (φ (ψ m)) k).1 (x_seq (φ (ψ m)) 0).1 ≤ 1 / ((φ (ψ m) + 1 : ℕ) : ℝ) :=
      h_seq_dist (φ (ψ m)) k
    have h3 : 1 / ((φ (ψ m) + 1 : ℕ) : ℝ) < ε / 2 := by
      rw [one_div, inv_lt_comm₀ (by positivity) (half_pos hε)]
      calc (ε / 2)⁻¹ = 2 / ε := by ring
        _ < M₂ := hM₂
        _ ≤ ((φ (ψ m) + 1 : ℕ) : ℝ) := by exact_mod_cast le_trans h_phi_ge (Nat.le_succ _)
    exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)
  have hx_in_F : ∀ k : Fin (n + 1), x_lim ∈ F_shr (V_tup k).1 := by
    intro k
    refine (hF_closed (V_tup k).1).mem_of_tendsto (h_tendsto_k k) (Eventually.of_forall fun m => ?_)
    have h_spec := (h_seq_spec (φ (ψ m)) k).2
    rwa [hφ_eq (ψ m)] at h_spec
  have hV_inj : Function.Injective (fun k : Fin (n + 1) => (V_tup k).1) := by
    intro k₁ k₂ heq
    have h1 := (h_seq_spec (φ 0) k₁).1
    have h2 := (h_seq_spec (φ 0) k₂).1
    rw [hφ_eq 0] at h1 h2
    have hV_eq : V_tup k₁ = V_tup k₂ := Subtype.ext heq
    rw [← h1, ← h2, hV_eq]
  have h_sub : Finset.univ.image (fun k : Fin (n + 1) => (V_tup k).1) ⊆
      𝒱.filter (fun V => x_lim ∈ V) := by
    intro V hV
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hV
    exact Finset.mem_filter.mpr ⟨(V_tup k).2, hF_sub (V_tup k).1 (V_tup k).2 (hx_in_F k)⟩
  have h_card := Finset.card_le_card h_sub
  rw [Finset.card_image_of_injective _ hV_inj, Finset.card_univ, Fintype.card_fin] at h_card
  have h_ord := h𝒱_ord x_lim
  omega

/-- **Lebesgue covering theorem**: for every `n : ℕ`, the unit `n`-cube `[0, 1]^n` has
Lebesgue covering dimension `n`. -/
public theorem coveringDim_cube (n : ℕ) : coveringDim (Cube n) = n := by
  refine le_antisymm (coveringDim_le_of_hasCoveringDimLe (hasCoveringDimLe_cube n)) ?_
  refine le_csInf ⟨(n : WithTop ℕ), n, rfl, hasCoveringDimLe_cube n⟩ ?_
  rintro d ⟨m, rfl, hm⟩
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    by_contra hlt
    rw [not_le, Nat.cast_lt] at hlt
    have hm_le : m ≤ n - 1 := by omega
    exact not_hasCoveringDimLe_cube_pred hn1 (hasCoveringDimLe_mono hm hm_le)

end LebesgueCoveringDim
