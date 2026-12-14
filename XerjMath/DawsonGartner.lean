/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Dawson-Gartner Theorem

This file formalizes the Dawson-Gartner theorem on large deviations for projective limits:
if a family of probability measures `(μ_i)` on a projective limit `X = lim ← X_j` of Hausdorff
spaces satisfies the large deviation principle (LDP) at every projection `j` with good rate
function `I_j`, and the rate functions are compatible (`I_i ∘ f_{ij} ≤ I_j`), then `(μ_i)`
satisfies the LDP on `X` with good rate function `I(x) = ⨆ j, I_j(π_j x)`.

## Main definitions and results
- `DawsonGartner.ProjectiveLimit`: the projective limit of a system of spaces `(X_j, f_{ij})`.
- `DawsonGartner.IsGoodRateFunction`: every sublevel set `{x | I x ≤ α}` (`α : ℝ≥0`) is compact.
- `DawsonGartner.ldpLog`: `EReal`-valued logarithm `log p` sending `0` to `⊥`.
- `DawsonGartner.SatisfiesLDP`: the large deviation lower bound on open sets and upper bound on
  closed sets along a filter `l` with scaling `a`.
- `DawsonGartner.isGoodRateFunction_iSup`: `I(x) = ⨆ j, I_j(π_j x)` is a good rate function.
- `DawsonGartner.dawson_gartner`: the Dawson-Gartner theorem.
-/

namespace DawsonGartner

open MeasureTheory Topology Filter
open scoped ENNReal NNReal

/-- The projective limit of a system of spaces `X j` with transition maps `f : i ≤ j → X j → X i`. -/
abbrev ProjectiveLimit {J : Type*} [Preorder J] {X : J → Type*}
    (f : ∀ {i j : J}, i ≤ j → X j → X i) : Type _ :=
  { x : ∀ j, X j // ∀ {i j : J} (h : i ≤ j), f h (x j) = x i }

/-- The canonical projection from the projective limit to `X j`. -/
def proj {J : Type*} [Preorder J] {X : J → Type*}
    {f : ∀ {i j : J}, i ≤ j → X j → X i} (j : J) (x : ProjectiveLimit f) : X j :=
  x.1 j

lemma continuous_proj {J : Type*} [Preorder J] {X : J → Type*} [∀ j, TopologicalSpace (X j)]
    {f : ∀ {i j : J}, i ≤ j → X j → X i} (j : J) :
    Continuous (proj (f := f) j) :=
  (continuous_apply j).comp continuous_subtypeVal

/-- A function `I : Y → ℝ≥0∞` is a good rate function if all its finite sublevel sets
`{y | I y ≤ α}` (`α : ℝ≥0`) are compact. -/
def IsGoodRateFunction {Y : Type*} [TopologicalSpace Y] (I : Y → ℝ≥0∞) : Prop :=
  ∀ α : ℝ≥0, IsCompact { y : Y | I y ≤ (α : ℝ≥0∞) }

/-- `EReal`-valued logarithm on `ℝ≥0∞` mapping `0` to `⊥` (`-∞`). -/
noncomputable def ldpLog (p : ℝ≥0∞) : EReal :=
  if p = 0 then ⊥ else ((Real.log p.toReal : ℝ) : EReal)

lemma ldpLog_mono {p q : ℝ≥0∞} (hpq : p ≤ q) (hq : q ≠ ⊤) : ldpLog p ≤ ldpLog q := by
  by_cases hp : p = 0
  · simp [ldpLog, hp]
  · have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hp) hpq)
    simp only [ldpLog, hp, hq0, ↓reduceIte, EReal.coe_le_coe_iff]
    exact Real.log_le_log (ENNReal.toReal_pos hp (ne_top_of_le_ne_top hq hpq))
      (ENNReal.toReal_mono hq hpq)

lemma ldpLog_nonpos {p : ℝ≥0∞} (hp : p ≤ 1) : ldpLog p ≤ 0 := by
  by_cases hp0 : p = 0
  · simp [ldpLog, hp0]
  · simp only [ldpLog, hp0, ↓reduceIte]
    exact_mod_cast Real.log_nonpos (ENNReal.toReal_nonneg) (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp)

/-- A family of measures `μ : ι → Measure Y` satisfies the Large Deviation Principle (LDP)
along filter `l` with rate `a : ι → ℝ` and rate function `I : Y → ℝ≥0∞`. -/
def SatisfiesLDP {ι Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : ι → Measure Y) (l : Filter ι) (a : ι → ℝ) (I : Y → ℝ≥0∞) : Prop :=
  (∀ U : Set Y, IsOpen U →
    -(⨅ x ∈ U, (I x : EReal)) ≤
      Filter.liminf (fun i => ((a i)⁻¹ : EReal) * ldpLog (μ i U)) l) ∧
  (∀ F : Set Y, IsClosed F →
    Filter.limsup (fun i => ((a i)⁻¹ : EReal) * ldpLog (μ i F)) l ≤
      -(⨅ x ∈ F, (I x : EReal)))

private lemma isClosed_projectiveLimit_range {J : Type*} [Preorder J] {X : J → Type*}
    [∀ j, TopologicalSpace (X j)] [∀ j, T2Space (X j)]
    {f : ∀ {i j : J}, i ≤ j → X j → X i}
    (hf_cont : ∀ {i j : J} (h : i ≤ j), Continuous (f h)) :
    IsClosed { x : ∀ j, X j | ∀ {i j : J} (h : i ≤ j), f h (x j) = x i } := by
  have h_eq : { x : ∀ j, X j | ∀ {i j : J} (h : i ≤ j), f h (x j) = x i } =
      ⋂ (i : J) (j : J) (h : i ≤ j), { x : ∀ j, X j | f h (x j) = x i } := by
    ext x; simp
  rw [h_eq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h => ?_
  exact isClosed_eq ((hf_cont h).comp (continuous_apply j)) (continuous_apply i)

/-- The supremum rate function `I(x) = ⨆ j, I_j(π_j x)` on a projective limit of Hausdorff spaces
is a good rate function whenever each `I_j` is a good rate function. -/
theorem isGoodRateFunction_iSup {J : Type*} [Preorder J] {X : J → Type*}
    [∀ j, TopologicalSpace (X j)] [∀ j, T2Space (X j)]
    {f : ∀ {i j : J}, i ≤ j → X j → X i}
    (hf_cont : ∀ {i j : J} (h : i ≤ j), Continuous (f h))
    (I_proj : ∀ j, X j → ℝ≥0∞) (hI_good : ∀ j, IsGoodRateFunction (I_proj j)) :
    IsGoodRateFunction (fun x : ProjectiveLimit f => ⨆ j, I_proj j (proj j x)) := by
  intro α
  let S : Set (∀ j, X j) := Set.pi Set.univ fun j => { y : X j | I_proj j y ≤ (α : ℝ≥0∞) }
  have hS_compact : IsCompact S := isCompact_univ_pi fun j => hI_good j α
  have hC_closed : IsClosed { x : ∀ j, X j | ∀ {i j : J} (h : i ≤ j), f h (x j) = x i } :=
    isClosed_projectiveLimit_range hf_cont
  have h_img : Subtype.val '' { x : ProjectiveLimit f | (⨆ j, I_proj j (proj j x)) ≤ (α : ℝ≥0∞) } =
      S ∩ { x : ∀ j, X j | ∀ {i j : J} (h : i ≤ j), f h (x j) = x i } := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_inter_iff, S, Set.mem_pi,
      Set.mem_univ, forall_const, proj]
    constructor
    · rintro ⟨x', hx_mem, hx_le, rfl⟩
      exact ⟨fun j => (iSup_le_iff.mp hx_le) j, hx_mem⟩
    · rintro ⟨hx_pi, hx_mem⟩
      exact ⟨x, hx_mem, iSup_le hx_pi, rfl⟩
  have h_ind : Topology.IsInducing (Subtype.val : ProjectiveLimit f → ∀ j, X j) := ⟨rfl⟩
  rw [h_ind.isCompact_iff, h_img]
  exact hS_compact.inter_right hC_closed

/-- Every open neighborhood of `x` in `ProjectiveLimit f` contains a cylinder set `(π k)⁻¹' W`
for some index `k : J` and open set `W ⊆ X k`. -/
private lemma exists_proj_open_subset {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
    {X : J → Type*} [∀ j, TopologicalSpace (X j)]
    {f : ∀ {i j : J}, i ≤ j → X j → X i}
    (hf_cont : ∀ {i j : J} (h : i ≤ j), Continuous (f h))
    {U : Set (ProjectiveLimit f)} (hU : IsOpen U) {x : ProjectiveLimit f} (hx : x ∈ U) :
    ∃ (k : J) (W : Set (X k)), IsOpen W ∧ proj k x ∈ W ∧ proj k ⁻¹' W ⊆ U := by
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hV_open, rfl⟩
  rw [isOpen_pi_iff] at hV_open
  rcases hV_open x.1 hx with ⟨F, t, ht_open, ht_sub⟩
  rcases F.exists_le with ⟨k, hk⟩
  classical
  let W : Set (X k) := ⋂ j ∈ F, if hj : j ∈ F then (f (hk j hj)) ⁻¹' t j else Set.univ
  have hW_open : IsOpen W :=
    isOpen_biInter_finset fun j hj => by
      simpa [hj] using (ht_open j hj).1.preimage (hf_cont (hk j hj))
  refine ⟨k, W, hW_open, ?_, ?_⟩
  · simp only [W, Set.mem_iInter, proj]
    intro j hj
    simp only [hj, ↓reduceDIte, Set.mem_preimage]
    have hx_eq := x.2 (hk j hj)
    dsimp only at hx_eq
    rw [hx_eq]
    exact (ht_open j hj).2
  · intro z hz
    simp only [W, Set.mem_preimage, Set.mem_iInter, proj] at hz
    apply ht_sub
    intro j hj
    have h_eq : z.1 j = f (hk j hj) (z.1 k) := (z.2 (hk j hj)).symm
    rw [h_eq]
    have hzk := hz j hj
    split_ifs at hzk with hj'
    · exact hzk
    · exact absurd hj hj'

private lemma ereal_neg_le {a b : EReal} (h : -b ≤ a) : -a ≤ b := by
  rw [← EReal.neg_le_neg_iff, neg_neg]; exact h

private lemma ereal_le_neg {a b : EReal} (h : b ≤ -a) : a ≤ -b := by
  rw [← EReal.neg_le_neg_iff, neg_neg]; exact h

/-- **Dawson-Gartner Theorem**: If `(μ i)` is a family of probability measures on the projective
limit `ProjectiveLimit f` of Hausdorff spaces whose projections `(μ i).map (proj j)` satisfy the
LDP with good rate functions `I_proj j` that are compatible (`I_proj i (f h y) ≤ I_proj j y`), then
`(μ i)` satisfies the LDP on `ProjectiveLimit f` with good rate function `I(x) = ⨆ j, I_proj j (proj j x)`. -/
theorem dawson_gartner {ι J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
    {X : J → Type*} [∀ j, TopologicalSpace (X j)] [∀ j, T2Space (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    {f : ∀ {i j : J}, i ≤ j → X j → X i}
    (hf_cont : ∀ {i j : J} (h : i ≤ j), Continuous (f h))
    (hf_comp : ∀ {i j k : J} (hij : i ≤ j) (hjk : j ≤ k), f hij ∘ f hjk = f (hij.trans hjk))
    [MeasurableSpace (ProjectiveLimit f)] [BorelSpace (ProjectiveLimit f)]
    (μ : ι → Measure (ProjectiveLimit f)) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter ι) [l.NeBot] (a : ι → ℝ) (ha : ∀ᶠ i in l, 0 < a i)
    (I_proj : ∀ j, X j → ℝ≥0∞)
    (hI_good : ∀ j, IsGoodRateFunction (I_proj j))
    (hI_compat : ∀ {i j : J} (h : i ≤ j) (y : X j), I_proj i (f h y) ≤ I_proj j y)
    (hLDP : ∀ j, SatisfiesLDP (fun i => (μ i).map (proj j)) l a (I_proj j)) :
    IsGoodRateFunction (fun x : ProjectiveLimit f => ⨆ j, I_proj j (proj j x)) ∧
    SatisfiesLDP μ l a (fun x : ProjectiveLimit f => ⨆ j, I_proj j (proj j x)) := by
  let I : ProjectiveLimit f → ℝ≥0∞ := fun x => ⨆ j, I_proj j (proj j x)
  refine ⟨isGoodRateFunction_iSup hf_cont I_proj hI_good, ?_, ?_⟩
  · -- Lower bound for open sets
    intro U hU
    refine ereal_neg_le (le_iInf₂ fun x hx => ?_)
    refine ereal_neg_le ?_
    rcases exists_proj_open_subset hf_cont hU hx with ⟨k, W, hW_open, hxk, hW_sub⟩
    have h_le_I : -(I x : EReal) ≤ -(I_proj k (proj k x) : EReal) := by
      rw [EReal.neg_le_neg_iff]
      exact_mod_cast le_iSup (fun j => I_proj j (proj j x)) k
    have h_inf_le : -(I_proj k (proj k x) : EReal) ≤ -(⨅ y ∈ W, (I_proj k y : EReal)) := by
      rw [EReal.neg_le_neg_iff]
      exact iInf₂_le (proj k x) hxk
    have h_ldp_k := (hLDP k).1 W hW_open
    have h_liminf_mono :
        Filter.liminf (fun i => ((a i)⁻¹ : EReal) * ldpLog (((μ i).map (proj k)) W)) l ≤
          Filter.liminf (fun i => ((a i)⁻¹ : EReal) * ldpLog (μ i U)) l := by
      refine Filter.liminf_le_liminf ?_
      filter_upwards [ha] with i hai
      have h_pos : (0 : EReal) ≤ ((a i)⁻¹ : EReal) :=
        EReal.coe_nonneg.mpr (inv_nonneg.mpr hai.le)
      refine mul_le_mul_of_nonneg_left ?_ h_pos
      refine ldpLog_mono ?_ (measure_ne_top (μ i) U)
      rw [Measure.map_apply (continuous_proj k).measurable hW_open.measurableSet]
      exact measure_mono hW_sub
    exact h_le_I.trans (h_inf_le.trans (h_ldp_k.trans h_liminf_mono))
  · -- Upper bound for closed sets
    intro F hF
    let L : EReal := Filter.limsup (fun i => ((a i)⁻¹ : EReal) * ldpLog (μ i F)) l
    change L ≤ -(⨅ x ∈ F, (I x : EReal))
    have hL_nonpos : L ≤ 0 := by
      calc L ≤ Filter.limsup (fun _ : ι => (0 : EReal)) l := by
            refine Filter.limsup_le_limsup ?_
            filter_upwards [ha] with i hai
            exact mul_nonpos_of_nonneg_of_nonpos
              (EReal.coe_nonneg.mpr (inv_nonneg.mpr hai.le))
              (ldpLog_nonpos (prob_le_one))
        _ = 0 := Filter.limsup_const (0 : EReal)
    have h_alpha : ∀ α : ℝ≥0, (∀ x ∈ F, (α : ℝ≥0∞) < I x) → L ≤ -(α : EReal) := by
      intro α hα
      let K : ∀ j, Set (X j) := fun j => { y : X j | I_proj j y ≤ (α : ℝ≥0∞) }
      let Fj : ∀ j, Set (X j) := fun j => closure (proj j '' F)
      have hK_compact : ∀ j, IsCompact (K j) := fun j => hI_good j α
      have hK_closed : ∀ j, IsClosed (K j) := fun j => (hK_compact j).isClosed
      have hFj_closed : ∀ j, IsClosed (Fj j) := fun j => isClosed_closure
      have h_disj : ∃ k : J, Disjoint (Fj k) (K k) := by
        by_contra h_all
        push Not at h_all
        have h_ne : ∀ k : J, (Fj k ∩ K k).Nonempty := fun k =>
          Set.not_disjoint_iff_nonempty_inter.mp (h_all k)
        have hK_ne : ∀ j : J, (K j).Nonempty := fun j => (h_ne j).mono Set.inter_subset_right
        let S : Set (∀ j, X j) := Set.pi Set.univ K
        have hS_compact : IsCompact S := isCompact_univ_pi hK_compact
        let C : J → Set (∀ j, X j) := fun k =>
          { x : ∀ j, X j | (∀ j, x j ∈ K j) ∧ (∀ j ≤ k, x j ∈ Fj j) ∧
            (∀ {i j : J} (hij : i ≤ j), j ≤ k → f hij (x j) = x i) }
        have hC_closed : ∀ k, IsClosed (C k) := by
          intro k
          have h_eq : C k =
              (⋂ j, { x : ∀ j, X j | x j ∈ K j }) ∩
              (⋂ j, ⋂ (_ : j ≤ k), { x : ∀ j, X j | x j ∈ Fj j }) ∩
              (⋂ i, ⋂ j, ⋂ hij : i ≤ j, ⋂ (_ : j ≤ k),
                { x : ∀ j, X j | f hij (x j) = x i }) := by
            ext x; simp [C, and_assoc]
          rw [h_eq]
          refine ((isClosed_iInter fun j => (hK_closed j).preimage (continuous_apply j)).inter
            (isClosed_iInter fun j => isClosed_iInter fun _ =>
              (hFj_closed j).preimage (continuous_apply j))).inter ?_
          exact isClosed_iInter fun i => isClosed_iInter fun j =>
            isClosed_iInter fun hij => isClosed_iInter fun _ =>
              isClosed_eq ((hf_cont hij).comp (continuous_apply j)) (continuous_apply i)
        have hC_ne : ∀ k, (S ∩ C k).Nonempty := by
          intro k
          rcases h_ne k with ⟨yk, hyk_F, hyk_K⟩
          classical
          let x : ∀ j, X j := fun j => if h : j ≤ k then f h yk else (hK_ne j).choose
          refine ⟨x, ?_, ?_, ?_, ?_⟩
          · intro j _
            dsimp [x]
            split_ifs with h
            · exact (hI_compat h yk).trans hyk_K
            · exact (hK_ne j).choose_spec
          · intro j
            dsimp [x]
            split_ifs with h
            · exact (hI_compat h yk).trans hyk_K
            · exact (hK_ne j).choose_spec
          · intro j hjk
            dsimp [x]
            simp only [hjk, ↓reduceDIte]
            have h_sub : f hjk '' (proj k '' F) ⊆ proj j '' F := by
              rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
              exact ⟨z, hz, (z.2 hjk).symm⟩
            exact (image_closure_subset_closure_image (hf_cont hjk)).trans
              (closure_mono h_sub) (Set.mem_image_of_mem _ hyk_F)
          · intro i j hij hjk
            dsimp [x]
            simp only [hjk, hij.trans hjk, ↓reduceDIte]
            exact congrFun (hf_comp hij hjk) yk
        have h_fip : ∀ s : Finset J, (S ∩ ⋂ k ∈ s, C k).Nonempty := by
          intro s
          rcases s.exists_le with ⟨k₀, hk₀⟩
          rcases hC_ne k₀ with ⟨x, hxS, hxC⟩
          refine ⟨x, hxS, ?_⟩
          simp only [Set.mem_iInter]
          intro k hk
          have hk_le := hk₀ k hk
          exact ⟨hxC.1, fun j hjk => hxC.2.1 j (hjk.trans hk_le),
            fun hij hjk => hxC.2.2 hij (hjk.trans hk_le)⟩
        have h_inter_ne := hS_compact.inter_iInter_nonempty C hC_closed h_fip
        rcases h_inter_ne with ⟨x, _, hx_all⟩
        simp only [Set.mem_iInter] at hx_all
        let x_lim : ProjectiveLimit f :=
          ⟨x, fun {i j} hij => (hx_all j).2.2 hij le_rfl⟩
        have hx_le : I x_lim ≤ (α : ℝ≥0∞) := by
          refine iSup_le fun j => ?_
          exact (hx_all j).1 j
        have hx_not_F : x_lim ∉ F := by
          intro hxF
          exact absurd hx_le (not_le_of_gt (hα x_lim hxF))
        rcases exists_proj_open_subset hf_cont hF.isOpen_compl hx_not_F with
          ⟨k, W, hW_open, hxk_W, hW_sub⟩
        have hxk_cl : proj k x_lim ∈ Fj k := (hx_all k).2.1 k le_rfl
        rcases mem_closure_iff.mp hxk_cl W hW_open hxk_W with ⟨y, hy_W, z, hz_F, rfl⟩
        exact hW_sub hy_W hz_F
      rcases h_disj with ⟨k, hk_disj⟩
      have hk_inf : -(⨅ y ∈ Fj k, (I_proj k y : EReal)) ≤ -(α : EReal) := by
        rw [EReal.neg_le_neg_iff]
        refine le_iInf₂ fun y hy => ?_
        have hy_not_K : y ∉ K k := Set.disjoint_left.mp hk_disj hy
        have hy_gt : (α : ℝ≥0∞) < I_proj k y := lt_of_not_ge (by simpa [K] using hy_not_K)
        exact_mod_cast hy_gt.le
      have hF_sub : F ⊆ proj k ⁻¹' Fj k :=
        fun z hz => subset_closure (Set.mem_image_of_mem (proj k) hz)
      have h_lim_k : L ≤ Filter.limsup (fun i => ((a i)⁻¹ : EReal) * ldpLog (((μ i).map (proj k)) (Fj k))) l := by
        refine Filter.limsup_le_limsup ?_
        filter_upwards [ha] with i hai
        have h_pos : (0 : EReal) ≤ ((a i)⁻¹ : EReal) :=
          EReal.coe_nonneg.mpr (inv_nonneg.mpr hai.le)
        refine mul_le_mul_of_nonneg_left ?_ h_pos
        refine ldpLog_mono ?_ (measure_ne_top _ _)
        rw [Measure.map_apply (continuous_proj k).measurable (hFj_closed k).measurableSet]
        exact measure_mono hF_sub
      exact h_lim_k.trans (((hLDP k).2 (Fj k) (hFj_closed k)).trans hk_inf)
    refine ereal_le_neg ?_
    by_contra h_lt
    rw [not_le] at h_lt
    have h_neg_L_nonneg : (0 : EReal) ≤ -L := ereal_le_neg (by simpa using hL_nonpos)
    rcases exists_between h_lt with ⟨z, hz_gt, hz_lt⟩
    have hz_pos : 0 < z := lt_of_le_of_lt h_neg_L_nonneg hz_gt
    have hz_ne_top : z ≠ ⊤ := ne_top_of_lt hz_lt
    have hz_ne_bot : z ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hz_pos)
    let α : ℝ≥0 := Real.toNNReal z.toReal
    have hα_coe : ((α : ℝ≥0∞) : EReal) = z := by
      rw [show (α : ℝ≥0∞) = ENNReal.ofReal z.toReal from rfl,
        EReal.coe_ennreal_ofReal, max_eq_left (EReal.toReal_nonneg hz_pos.le),
        EReal.coe_toReal hz_ne_top hz_ne_bot]
    have h_lt_all : ∀ x ∈ F, (α : ℝ≥0∞) < I x := by
      intro x hx
      have h1 : ((α : ℝ≥0∞) : EReal) < (I x : EReal) := by
        rw [hα_coe]
        exact lt_of_lt_of_le hz_lt (iInf₂_le x hx)
      exact_mod_cast h1
    have hL_le := h_alpha α h_lt_all
    have hz_le : z ≤ -L := by
      rw [← hα_coe]
      exact ereal_le_neg hL_le
    exact not_le_of_gt hz_gt hz_le

end DawsonGartner
