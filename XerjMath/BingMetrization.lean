module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.UrysohnsLemma

import Mathlib.Data.Nat.Pairing
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith

/-!
# Bing metrization theorem

This file formalizes Bing's metrization theorem (`Q17081508` in the Xerj Math observatory):
a topological space is metrizable if and only if it is regular Hausdorff (`T3Space`) and
admits a `σ`-discrete basis.

## Main definitions and results

* `BingMetrization.IsDiscreteFamily`: a family of subsets `F : Set (Set X)` such that every
  point has a neighborhood intersecting at most one member of `F`.
* `BingMetrization.HasSigmaDiscreteBasis`: existence of a countable sequence `B : ℕ → Set (Set X)`
  of discrete families whose union is a topological basis.
* `BingMetrization.metrizableSpace_hasSigmaDiscreteBasis`: every metrizable space has a
  `σ`-discrete basis (constructed via a well-ordering of `X` and `2⁻ⁿ`-balls).
* `BingMetrization.normalSpace_of_regularSpace_of_hasSigmaDiscreteBasis`: a regular space
  with a `σ`-discrete basis is normal.
* `BingMetrization.metrizableSpace_of_t3_of_hasSigmaDiscreteBasis`: a `T3Space` with a
  `σ`-discrete basis is metrizable (via Urysohn functions on each discrete layer and a
  convergent weighted sum of sup-pseudometrics).
* `BingMetrization.bing_metrization`: `MetrizableSpace X ↔ T3Space X ∧ HasSigmaDiscreteBasis X`.
-/

public section

open Filter Set Topology

namespace BingMetrization

/-- A collection of subsets `F : Set (Set X)` is discrete if every point of `X` has a
neighborhood meeting at most one member of `F`. -/
def IsDiscreteFamily {X : Type*} [TopologicalSpace X] (F : Set (Set X)) : Prop :=
  ∀ x : X, ∃ V ∈ 𝓝 x, Set.Subsingleton { U ∈ F | (V ∩ U).Nonempty }

/-- A topological space has a `σ`-discrete basis if there is a countable sequence of discrete
families whose union is a topological basis for `X`. -/
def HasSigmaDiscreteBasis (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ B : ℕ → Set (Set X),
    (∀ n, IsDiscreteFamily (B n)) ∧ TopologicalSpace.IsTopologicalBasis (⋃ n, B n)

/-- Every discrete family is closure-preserving: the closure of the union of any subfamily
equals the union of the closures. -/
private lemma isDiscreteFamily_closure_biUnion {X : Type*} [TopologicalSpace X]
    {F : Set (Set X)} (hF : IsDiscreteFamily F) {S : Set (Set X)} (hSF : S ⊆ F) :
    closure (⋃ U ∈ S, U) = ⋃ U ∈ S, closure U := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun U hU => closure_mono (subset_biUnion_of_mem (u := id) hU))
  intro x hx
  obtain ⟨V, hV_nhds, hV_sub⟩ := hF x
  have hne : (V ∩ ⋃ U ∈ S, U).Nonempty := mem_closure_iff_nhds.1 hx V hV_nhds
  rcases hne with ⟨y, hyV, hyU⟩
  rw [mem_iUnion₂] at hyU
  rcases hyU with ⟨U₀, hU₀S, hyU₀⟩
  refine mem_iUnion₂.2 ⟨U₀, hU₀S, mem_closure_iff_nhds.2 fun W hW => ?_⟩
  have hVW : V ∩ W ∈ 𝓝 x := inter_mem hV_nhds hW
  rcases mem_closure_iff_nhds.1 hx (V ∩ W) hVW with ⟨z, ⟨hzV, hzW⟩, hzU⟩
  rw [mem_iUnion₂] at hzU
  rcases hzU with ⟨U₁, hU₁S, hzU₁⟩
  have hUeq : U₁ = U₀ :=
    hV_sub ⟨hSF hU₁S, ⟨z, hzV, hzU₁⟩⟩ ⟨hSF hU₀S, ⟨y, hyV, hyU₀⟩⟩
  exact ⟨z, hzW, hUeq ▸ hzU₁⟩

/-- Forward direction of Bing's metrization theorem: every metrizable space has a
`σ`-discrete basis. -/
theorem metrizableSpace_hasSigmaDiscreteBasis {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] : HasSigmaDiscreteBasis X := by
  classical
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let : LinearOrder X := linearOrderOfSTO WellOrderingRel
  have hwf : WellFounded ((· < ·) : X → X → Prop) :=
    (inferInstance : IsWellOrder X WellOrderingRel).wf
  let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  let eps : ℕ → ℕ → ℝ := fun n k => (1 / 2 : ℝ) ^ (n + k + 2)
  have hr_pos : ∀ n, 0 < r n := fun n => by positivity
  have heps_pos : ∀ n k, 0 < eps n k := fun n k => by positivity
  have heps_lt : ∀ n k, 3 * eps n k < r n := by
    intro n k
    simp only [eps, r]
    have hpow : (1 / 2 : ℝ) ^ (n + k + 2) ≤ (1 / 2 : ℝ) ^ (n + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h1 : 3 * (1 / 2 : ℝ) ^ (n + k + 2) ≤ 3 * (1 / 2 : ℝ) ^ (n + 2) := by linarith
    have h2 : 3 * (1 / 2 : ℝ) ^ (n + 2) < (1 / 2 : ℝ) ^ n := by
      have : (1 / 2 : ℝ) ^ (n + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
        rw [pow_add]; ring
      rw [this]
      have := hr_pos n
      linarith
    exact lt_of_le_of_lt h1 h2
  let U : ℕ → ℕ → X → Set X := fun n k x =>
    Metric.ball x (r n - 3 * eps n k) \ closure (⋃ (y : X) (_ : y < x), Metric.ball y (r n - eps n k))
  let B_pair : ℕ × ℕ → Set (Set X) := fun p => Set.range (U p.1 p.2)
  let B : ℕ → Set (Set X) := fun p => B_pair (Nat.unpair p)
  refine ⟨B, ?_, ?_⟩
  · intro p w
    let n := (Nat.unpair p).1
    let k := (Nat.unpair p).2
    refine ⟨Metric.ball w (eps n k), Metric.ball_mem_nhds w (heps_pos n k), ?_⟩
    rintro _ ⟨⟨x, rfl⟩, ⟨z, hzw, hzx⟩⟩ _ ⟨⟨x', rfl⟩, ⟨z', hz'w, hz'x'⟩⟩
    by_cases hxx' : x = x'
    · subst hxx'; rfl
    · exfalso
      have h_contra : ∀ a b : X, a < b → ∀ za ∈ Metric.ball w (eps n k) ∩ U n k a,
          ∀ zb ∈ Metric.ball w (eps n k) ∩ U n k b, False := by
        intro a b hab za ⟨hzaw, hzaU⟩ zb ⟨hzbw, hzbU⟩
        have hda : dist za a < r n - 3 * eps n k := Metric.mem_ball.1 hzaU.1
        have hdb : ¬ dist zb a < r n - eps n k := by
          intro hball
          apply hzbU.2
          refine subset_closure ?_
          exact mem_iUnion₂.2 ⟨a, hab, Metric.mem_ball.2 hball⟩
        have hdist_z : dist zb za < 2 * eps n k := by
          calc dist zb za ≤ dist zb w + dist w za := dist_triangle zb w za
            _ = dist zb w + dist za w := by rw [dist_comm w za]
            _ < eps n k + eps n k := add_lt_add (Metric.mem_ball.1 hzbw) (Metric.mem_ball.1 hzaw)
            _ = 2 * eps n k := by ring
        have htri : r n - eps n k ≤ dist zb a := not_lt.1 hdb
        have htri2 : dist zb a ≤ dist zb za + dist za a := dist_triangle zb za a
        linarith
      rcases lt_trichotomy x x' with hlt | heq | hgt
      · exact h_contra x x' hlt z ⟨hzw, hzx⟩ z' ⟨hz'w, hz'x'⟩
      · exact hxx' heq
      · exact h_contra x' x hgt z' ⟨hz'w, hz'x'⟩ z ⟨hzw, hzx⟩
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro S hS
      rw [mem_iUnion] at hS
      rcases hS with ⟨p, x, rfl⟩
      exact (Metric.isOpen_ball).sdiff isClosed_closure
    · intro w s hw hs
      rcases Metric.isOpen_iff.1 hs w hw with ⟨δ, hδ_pos, hδ_sub⟩
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < δ / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have h2r : 2 * r n < δ := by
        change 2 * (1 / 2 : ℝ) ^ n < δ
        linarith
      let S_w : Set X := { y : X | dist w y < r n }
      have hS_ne : S_w.Nonempty := ⟨w, by simpa [S_w] using hr_pos n⟩
      let x : X := hwf.min S_w hS_ne
      have hx_mem : x ∈ S_w := hwf.min_mem S_w hS_ne
      have hx_min : ∀ y : X, y < x → ¬ dist w y < r n := by
        intro y hyx hy_mem
        exact hwf.not_lt_min S_w hy_mem hyx
      have h_gap : 0 < r n - dist w x := sub_pos.2 hx_mem
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < (r n - dist w x) / 3)
        (by norm_num : (1 / 2 : ℝ) < 1)
      have hk_eps : 3 * eps n k < r n - dist w x := by
        have hpow : (1 / 2 : ℝ) ^ (n + k + 2) ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        change 3 * (1 / 2 : ℝ) ^ (n + k + 2) < r n - dist w x
        linarith
      refine ⟨U n k x, ?_, ?_, ?_⟩
      · rw [mem_iUnion]
        refine ⟨Nat.pair n k, x, ?_⟩
        simp only [Nat.unpair_pair]
      · refine ⟨Metric.mem_ball.2 (by linarith), ?_⟩
        intro hclos
        rcases mem_closure_iff_nhds.1 hclos (Metric.ball w (eps n k))
          (Metric.ball_mem_nhds w (heps_pos n k)) with ⟨z, hzw, hzU⟩
        rw [mem_iUnion₂] at hzU
        rcases hzU with ⟨y, hyx, hzy⟩
        have hwy_ge : r n ≤ dist w y := not_lt.1 (hx_min y hyx)
        have hwy_lt : dist w y < r n := by
          calc dist w y ≤ dist w z + dist z y := dist_triangle w z y
            _ < eps n k + (r n - eps n k) := by
              rw [dist_comm w z]
              exact add_lt_add (Metric.mem_ball.1 hzw) (Metric.mem_ball.1 hzy)
            _ = r n := by ring
        linarith
      · intro y hyU
        apply hδ_sub
        have hyx : dist y x < r n - 3 * eps n k := Metric.mem_ball.1 hyU.1
        have hyw : dist y w < δ := by
          calc dist y w ≤ dist y x + dist x w := dist_triangle y x w
            _ = dist y x + dist w x := by rw [dist_comm x w]
            _ < (r n - 3 * eps n k) + r n := add_lt_add hyx hx_mem
            _ < 2 * r n := by linarith [heps_pos n k]
            _ < δ := h2r
        exact Metric.mem_ball.2 hyw

/-- Every regular topological space with a `σ`-discrete basis is normal. -/
theorem normalSpace_of_regularSpace_of_hasSigmaDiscreteBasis {X : Type*} [TopologicalSpace X]
    [RegularSpace X] (hB : HasSigmaDiscreteBasis X) : NormalSpace X := by
  rcases hB with ⟨B, hB_disc, hB_basis⟩
  refine ⟨fun A Bset hA hB_cl hAB => ?_⟩
  let G₀ : ℕ → Set X := fun n => ⋃ U ∈ { U ∈ B n | Disjoint (closure U) Bset }, U
  let H₀ : ℕ → Set X := fun n => ⋃ V ∈ { V ∈ B n | Disjoint (closure V) A }, V
  have hG₀_open : ∀ n, IsOpen (G₀ n) := fun n =>
    isOpen_biUnion fun U hU => hB_basis.isOpen (mem_iUnion.2 ⟨n, hU.1⟩)
  have hH₀_open : ∀ n, IsOpen (H₀ n) := fun n =>
    isOpen_biUnion fun V hV => hB_basis.isOpen (mem_iUnion.2 ⟨n, hV.1⟩)
  have hG₀_disj : ∀ n, Disjoint (closure (G₀ n)) Bset := by
    intro n
    rw [isDiscreteFamily_closure_biUnion (hB_disc n) (fun _ h => by exact h.1)]
    exact disjoint_iUnion₂_left.2 fun _ hU => hU.2
  have hH₀_disj : ∀ n, Disjoint (closure (H₀ n)) A := by
    intro n
    rw [isDiscreteFamily_closure_biUnion (hB_disc n) (fun _ h => by exact h.1)]
    exact disjoint_iUnion₂_left.2 fun _ hV => hV.2
  have hreg_iff : RegularSpace X ↔ ∀ (x : X) (s : Set X), s ∈ 𝓝 x → ∃ t ∈ 𝓝 x, IsClosed t ∧ t ⊆ s :=
    (regularSpace_tfae X).out 1 4
  have hreg := hreg_iff.1 inferInstance
  have hA_cov : A ⊆ ⋃ n, G₀ n := by
    intro x hxA
    have hBc_nhds : Bsetᶜ ∈ 𝓝 x :=
      hB_cl.isOpen_compl.mem_nhds (fun hxB => hAB.le_bot ⟨hxA, hxB⟩)
    obtain ⟨W, hW_nhds, hW_cl, hW_sub⟩ := hreg x Bsetᶜ hBc_nhds
    obtain ⟨U, hU_mem, hxU, hUW⟩ := hB_basis.mem_nhds_iff.1 hW_nhds
    rw [mem_iUnion] at hU_mem
    rcases hU_mem with ⟨n, hUB⟩
    refine mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨U, ⟨hUB, ?_⟩, hxU⟩⟩
    exact disjoint_compl_left.mono_left ((closure_minimal hUW hW_cl).trans hW_sub)
  have hB_cov : Bset ⊆ ⋃ n, H₀ n := by
    intro x hxB
    have hAc_nhds : Aᶜ ∈ 𝓝 x :=
      hA.isOpen_compl.mem_nhds (fun hxA => hAB.le_bot ⟨hxA, hxB⟩)
    obtain ⟨W, hW_nhds, hW_cl, hW_sub⟩ := hreg x Aᶜ hAc_nhds
    obtain ⟨V, hV_mem, hxV, hVW⟩ := hB_basis.mem_nhds_iff.1 hW_nhds
    rw [mem_iUnion] at hV_mem
    rcases hV_mem with ⟨n, hVB⟩
    refine mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨V, ⟨hVB, ?_⟩, hxV⟩⟩
    exact disjoint_compl_left.mono_left ((closure_minimal hVW hW_cl).trans hW_sub)
  let G : ℕ → Set X := fun n => G₀ n \ ⋃ k ≤ n, closure (H₀ k)
  let H : ℕ → Set X := fun n => H₀ n \ ⋃ k ≤ n, closure (G₀ k)
  refine ⟨⋃ n, G n, ⋃ n, H n, ?_, ?_, ?_, ?_, ?_⟩
  · refine isOpen_iUnion fun n => (hG₀_open n).sdiff ?_
    have hcl : IsClosed (⋃ k ∈ Finset.range (n + 1), closure (H₀ k)) :=
      isClosed_biUnion_finset (fun _ _ => isClosed_closure)
    simpa [Nat.lt_succ_iff] using hcl
  · refine isOpen_iUnion fun n => (hH₀_open n).sdiff ?_
    have hcl : IsClosed (⋃ k ∈ Finset.range (n + 1), closure (G₀ k)) :=
      isClosed_biUnion_finset (fun _ _ => isClosed_closure)
    simpa [Nat.lt_succ_iff] using hcl
  · intro x hxA
    rcases mem_iUnion.1 (hA_cov hxA) with ⟨n, hxn⟩
    refine mem_iUnion.2 ⟨n, hxn, ?_⟩
    rw [mem_iUnion₂]
    rintro ⟨k, _, hxk⟩
    exact (hH₀_disj k).le_bot ⟨hxk, hxA⟩
  · intro x hxB
    rcases mem_iUnion.1 (hB_cov hxB) with ⟨n, hxn⟩
    refine mem_iUnion.2 ⟨n, hxn, ?_⟩
    rw [mem_iUnion₂]
    rintro ⟨k, _, hxk⟩
    exact (hG₀_disj k).le_bot ⟨hxk, hxB⟩
  · rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro x ⟨hxG, hxH⟩
    rw [mem_iUnion] at hxG hxH
    rcases hxG with ⟨n, hxGn⟩
    rcases hxH with ⟨m, hxHm⟩
    rcases le_total n m with hnm | hmn
    · apply hxHm.2
      exact mem_iUnion₂.2 ⟨n, hnm, subset_closure hxGn.1⟩
    · apply hxGn.2
      exact mem_iUnion₂.2 ⟨m, hmn, subset_closure hxHm.1⟩

/-- Backward direction of Bing's metrization theorem: every `T3Space` with a `σ`-discrete
basis is metrizable. -/
theorem metrizableSpace_of_t3_of_hasSigmaDiscreteBasis {X : Type*} [TopologicalSpace X]
    [T3Space X] (hB : HasSigmaDiscreteBasis X) : TopologicalSpace.MetrizableSpace X := by
  have : NormalSpace X := normalSpace_of_regularSpace_of_hasSigmaDiscreteBasis hB
  rcases hB with ⟨B, hB_disc, hB_basis⟩
  let W : ℕ → ℕ → Set X → Set X := fun n m U => ⋃ V ∈ { V ∈ B m | closure V ⊆ U }, V
  have hW_cl : ∀ n m U, closure (W n m U) ⊆ U := by
    intro n m U
    rw [isDiscreteFamily_closure_biUnion (hB_disc m) (fun _ h => by exact h.1)]
    exact iUnion₂_subset fun _ hV => hV.2
  have hU_urysohn : ∀ n m (U : B n), ∃ g : C(X, ℝ),
      EqOn g 0 U.1ᶜ ∧ EqOn g 1 (closure (W n m U.1)) ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := by
    intro n m U
    have hU_open : IsOpen U.1 := hB_basis.isOpen (mem_iUnion.2 ⟨n, U.2⟩)
    have hdisj : Disjoint U.1ᶜ (closure (W n m U.1)) :=
      disjoint_compl_left.mono_right (hW_cl n m U.1)
    exact exists_continuous_zero_one_of_isClosed hU_open.isClosed_compl isClosed_closure hdisj
  choose g hg0 hg1 hg01 using hU_urysohn
  let d_nm : ℕ → ℕ → X → X → ℝ := fun n m x y =>
    sSup (insert (0 : ℝ) (Set.range fun U : B n => |g n m U x - g n m U y|))
  have hd_bdd : ∀ n m x y, BddAbove (insert (0 : ℝ) (Set.range fun U : B n => |g n m U x - g n m U y|)) :=
    fun n m x y => ⟨1, by
      rintro _ (rfl | ⟨U, rfl⟩)
      · norm_num
      · have h1 := hg01 n m U x
        have h2 := hg01 n m U y
        exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩⟩
  have hd_nonneg : ∀ n m x y, 0 ≤ d_nm n m x y := fun n m x y =>
    le_csSup (hd_bdd n m x y) (mem_insert _ _)
  have hd_le_one : ∀ n m x y, d_nm n m x y ≤ 1 := fun n m x y => by
    refine csSup_le (insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨U, rfl⟩)
    · norm_num
    · have h1 := hg01 n m U x
      have h2 := hg01 n m U y
      exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hd_self : ∀ n m x, d_nm n m x x = 0 := fun n m x => by
    refine le_antisymm ?_ (hd_nonneg n m x x)
    refine csSup_le (insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨U, rfl⟩)
    · exact le_rfl
    · simp
  have hd_comm : ∀ n m x y, d_nm n m x y = d_nm n m y x := fun n m x y => by
    simp only [d_nm, abs_sub_comm]
  have hd_tri : ∀ n m x y z, d_nm n m x z ≤ d_nm n m x y + d_nm n m y z := fun n m x y z => by
    refine csSup_le (insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨U, rfl⟩)
    · exact add_nonneg (hd_nonneg n m x y) (hd_nonneg n m y z)
    · calc |g n m U x - g n m U z|
          ≤ |g n m U x - g n m U y| + |g n m U y - g n m U z| := abs_sub_le _ _ _
        _ ≤ d_nm n m x y + d_nm n m y z :=
          add_le_add (le_csSup (hd_bdd n m x y) (mem_insert_of_mem _ ⟨U, rfl⟩))
            (le_csSup (hd_bdd n m y z) (mem_insert_of_mem _ ⟨U, rfl⟩))
  let d : X → X → ℝ := fun x y =>
    ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * d_nm (Nat.unpair k).1 (Nat.unpair k).2 x y
  have hd_summable : ∀ x y, Summable (fun k : ℕ =>
      (1 / 2 : ℝ) ^ (k + 1) * d_nm (Nat.unpair k).1 (Nat.unpair k).2 x y) := by
    intro x y
    have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hd_nonneg _ _ x y))
      (fun k => ?_) hgeom
    calc (1 / 2 : ℝ) ^ (k + 1) * d_nm (Nat.unpair k).1 (Nat.unpair k).2 x y
        ≤ (1 / 2 : ℝ) ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left (hd_le_one _ _ x y) (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + 1) := mul_one _
  have hd_self' : ∀ x, d x x = 0 := fun x => by
    simp [d, hd_self]
  have hd_comm' : ∀ x y, d x y = d y x := fun x y => by
    simp only [d, hd_comm]
  have hd_tri' : ∀ x y z, d x z ≤ d x y + d y z := fun x y z => by
    calc d x z
        ≤ ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1) * d_nm (Nat.unpair k).1 (Nat.unpair k).2 x y +
            (1 / 2 : ℝ) ^ (k + 1) * d_nm (Nat.unpair k).1 (Nat.unpair k).2 y z) := by
          refine Summable.tsum_le_tsum (fun k => ?_) (hd_summable x z)
            ((hd_summable x y).add (hd_summable y z))
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hd_tri _ _ x y z) (by positivity)
      _ = d x y + d y z := (hd_summable x y).tsum_add (hd_summable y z)
  have hd_top : ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s := by
    intro s
    constructor
    · intro hs x hxs
      obtain ⟨U, hU_mem, hxU, hUs⟩ := hB_basis.mem_nhds_iff.1 (hs.mem_nhds hxs)
      rw [mem_iUnion] at hU_mem
      rcases hU_mem with ⟨n, hUB⟩
      have hU_open : IsOpen U := hB_basis.isOpen (mem_iUnion.2 ⟨n, hUB⟩)
      have hreg_iff : RegularSpace X ↔ ∀ (x : X) (s : Set X), s ∈ 𝓝 x → ∃ t ∈ 𝓝 x, IsClosed t ∧ t ⊆ s :=
        (regularSpace_tfae X).out 1 4
      have hreg := hreg_iff.1 inferInstance
      obtain ⟨V₀, hV₀_nhds, hV₀_cl, hV₀_sub⟩ := hreg x U (hU_open.mem_nhds hxU)
      obtain ⟨V, hV_mem, hxV, hVV₀⟩ := hB_basis.mem_nhds_iff.1 hV₀_nhds
      rw [mem_iUnion] at hV_mem
      rcases hV_mem with ⟨m, hVB⟩
      have hV_cl : closure V ⊆ U := (closure_minimal hVV₀ hV₀_cl).trans hV₀_sub
      have hx_clW : x ∈ closure (W n m U) := subset_closure (mem_iUnion₂.2 ⟨V, ⟨hVB, hV_cl⟩, hxV⟩)
      have hg_x : g n m ⟨U, hUB⟩ x = 1 := hg1 n m ⟨U, hUB⟩ hx_clW
      let k := Nat.pair n m
      refine ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity, fun y hy => ?_⟩
      have hk_le : (1 / 2 : ℝ) ^ (k + 1) * d_nm n m x y ≤ d x y := by
        have hterm := (hd_summable x y).le_tsum k (fun j _ =>
          mul_nonneg (by positivity) (hd_nonneg _ _ x y))
        simpa [d, k, Nat.unpair_pair] using hterm
      have hd_lt : d_nm n m x y < 1 := by
        have h1 : (1 / 2 : ℝ) ^ (k + 1) * d_nm n m x y < (1 / 2 : ℝ) ^ (k + 1) * 1 := by
          linarith
        exact lt_of_mul_lt_mul_left h1 (by positivity)
      have hdiff_lt : |g n m ⟨U, hUB⟩ x - g n m ⟨U, hUB⟩ y| < 1 :=
        lt_of_le_of_lt (le_csSup (hd_bdd n m x y) (mem_insert_of_mem _ ⟨⟨U, hUB⟩, rfl⟩)) hd_lt
      have hyU : y ∈ U := by
        by_contra hyU_not
        have hg_y : g n m ⟨U, hUB⟩ y = 0 := hg0 n m ⟨U, hUB⟩ hyU_not
        rw [hg_x, hg_y] at hdiff_lt
        norm_num at hdiff_lt
      exact hUs hyU
    · intro hs
      rw [isOpen_iff_mem_nhds]
      intro x hxs
      obtain ⟨ε, hε_pos, hε_sub⟩ := hs x hxs
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < ε / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have h_nhds_k : ∀ k < N, ∃ O ∈ 𝓝 x, ∀ y ∈ O,
          d_nm (Nat.unpair k).1 (Nat.unpair k).2 x y < ε / 2 := by
        intro k _
        let n := (Nat.unpair k).1
        let m := (Nat.unpair k).2
        obtain ⟨V, hV_nhds, hV_sub⟩ := hB_disc n x
        by_cases hex : ∃ U ∈ B n, (V ∩ U).Nonempty
        · rcases hex with ⟨U₀, hU₀B, hVU₀⟩
          have h_uniq : ∀ U ∈ B n, U ≠ U₀ → Disjoint V U := by
            intro U hUB hne
            rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
            intro hne_inter
            exact hne (hV_sub ⟨hUB, hne_inter⟩ ⟨hU₀B, hVU₀⟩)
          have h_cont : ContinuousAt (g n m ⟨U₀, hU₀B⟩) x := (g n m ⟨U₀, hU₀B⟩).continuous.continuousAt
          have hW_nhds : { y | |g n m ⟨U₀, hU₀B⟩ x - g n m ⟨U₀, hU₀B⟩ y| < ε / 2 } ∈ 𝓝 x := by
            have hball : Metric.ball (g n m ⟨U₀, hU₀B⟩ x) (ε / 2) ∈ 𝓝 (g n m ⟨U₀, hU₀B⟩ x) :=
              Metric.ball_mem_nhds _ (by positivity)
            filter_upwards [h_cont.preimage_mem_nhds hball] with y hy
            simpa [Real.dist_eq, abs_sub_comm] using hy
          refine ⟨V ∩ { y | |g n m ⟨U₀, hU₀B⟩ x - g n m ⟨U₀, hU₀B⟩ y| < ε / 2 },
            inter_mem hV_nhds hW_nhds, fun y ⟨hyV, hyW⟩ => ?_⟩
          refine lt_of_le_of_lt (csSup_le (insert_nonempty _ _) ?_) hyW
          rintro _ (rfl | ⟨⟨U, hUB⟩, rfl⟩)
          · exact abs_nonneg _
          · dsimp only
            by_cases hUU₀ : U = U₀
            · subst hUU₀; exact le_rfl
            · have hdisj := h_uniq U hUB hUU₀
              have hxU : x ∉ U := fun hxU => hdisj.le_bot ⟨mem_of_mem_nhds hV_nhds, hxU⟩
              have hyU : y ∉ U := fun hyU => hdisj.le_bot ⟨hyV, hyU⟩
              rw [hg0 n m ⟨U, hUB⟩ hxU, hg0 n m ⟨U, hUB⟩ hyU]
              simp only [Pi.zero_apply, sub_self, abs_zero, abs_nonneg]
        · push Not at hex
          refine ⟨V, hV_nhds, fun y hyV => ?_⟩
          have hd0 : d_nm n m x y = 0 := by
            refine le_antisymm (csSup_le (insert_nonempty _ _) ?_) (hd_nonneg n m x y)
            rintro _ (rfl | ⟨⟨U, hUB⟩, rfl⟩)
            · exact le_rfl
            · dsimp only
              have hdisj : V ∩ U = ∅ := hex U hUB
              have hxU : x ∉ U := fun hxU => by
                have : x ∈ V ∩ U := ⟨mem_of_mem_nhds hV_nhds, hxU⟩
                rwa [hdisj] at this
              have hyU : y ∉ U := fun hyU => by
                have : y ∈ V ∩ U := ⟨hyV, hyU⟩
                rwa [hdisj] at this
              rw [hg0 n m ⟨U, hUB⟩ hxU, hg0 n m ⟨U, hUB⟩ hyU]
              simp only [Pi.zero_apply, sub_self, abs_zero, le_refl]
          rw [hd0]; positivity
      choose O hO_nhds hO_lt using h_nhds_k
      have h_inter_nhds : (⋂ k : Fin N, O k.1 k.2) ∈ 𝓝 x :=
        Filter.iInter_mem.2 fun k => hO_nhds k.1 k.2
      refine mem_of_superset h_inter_nhds fun y hy => hε_sub y ?_
      have h_split : d x y =
          (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * d_nm (Nat.unpair k).1 (Nat.unpair k).2 x y) +
            ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1) * d_nm (Nat.unpair (k + N)).1 (Nat.unpair (k + N)).2 x y := by
        simpa [d, add_comm, add_left_comm, add_assoc] using
          ((hd_summable x y).sum_add_tsum_nat_add N).symm
      have h_head : (∑ k ∈ Finset.range N,
          (1 / 2 : ℝ) ^ (k + 1) * d_nm (Nat.unpair k).1 (Nat.unpair k).2 x y) ≤ ε / 2 := by
        calc (∑ k ∈ Finset.range N,
              (1 / 2 : ℝ) ^ (k + 1) * d_nm (Nat.unpair k).1 (Nat.unpair k).2 x y)
            ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * (ε / 2) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkN : k < N := Finset.mem_range.1 hk
              have hyk : y ∈ O k hkN := (mem_iInter.1 hy ⟨k, hkN⟩)
              exact mul_le_mul_of_nonneg_left (hO_lt k hkN y hyk).le (by positivity)
          _ = (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1)) * (ε / 2) := by
              rw [← Finset.sum_mul]
          _ ≤ 1 * (ε / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hsum_le : (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1)) ≤
                  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
                (summable_geometric_of_lt_one (by norm_num) (by norm_num) |>.comp_injective
                  Nat.succ_injective).sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
              have htsum_eq : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
                have h := tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
                have hshift : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) =
                    (1 / 2 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
                  simp only [pow_succ', tsum_mul_left]
                rw [hshift, h]
                norm_num
              exact hsum_le.trans_eq htsum_eq
          _ = ε / 2 := one_mul _
      have h_tail : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1) *
          d_nm (Nat.unpair (k + N)).1 (Nat.unpair (k + N)).2 x y) < ε / 2 := by
        have hgeom_shift : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + N + 1)) := by
          have : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + N + 1)) =
              fun k => (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := by
            ext k; rw [← pow_add]; congr 1; omega
          rw [this]
          exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have htsum_shift : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1)) = (1 / 2 : ℝ) ^ N := by
          have : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + N + 1)) =
              fun k => (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := by
            ext k; rw [← pow_add]; congr 1; omega
          rw [this, tsum_mul_left, tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
          rw [pow_succ']
          ring
        have hle : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1) *
            d_nm (Nat.unpair (k + N)).1 (Nat.unpair (k + N)).2 x y) ≤
            ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1) := by
          refine Summable.tsum_le_tsum (fun k => ?_) ?_ hgeom_shift
          · calc (1 / 2 : ℝ) ^ (k + N + 1) * d_nm (Nat.unpair (k + N)).1 (Nat.unpair (k + N)).2 x y
                ≤ (1 / 2 : ℝ) ^ (k + N + 1) * 1 :=
                  mul_le_mul_of_nonneg_left (hd_le_one _ _ x y) (by positivity)
              _ = (1 / 2 : ℝ) ^ (k + N + 1) := mul_one _
          · refine Summable.of_nonneg_of_le
              (fun k => mul_nonneg (by positivity) (hd_nonneg _ _ x y))
              (fun k => ?_) hgeom_shift
            calc (1 / 2 : ℝ) ^ (k + N + 1) * d_nm (Nat.unpair (k + N)).1 (Nat.unpair (k + N)).2 x y
                ≤ (1 / 2 : ℝ) ^ (k + N + 1) * 1 :=
                  mul_le_mul_of_nonneg_left (hd_le_one _ _ x y) (by positivity)
              _ = (1 / 2 : ℝ) ^ (k + N + 1) := mul_one _
        exact hle.trans_lt (htsum_shift ▸ hN)
      linarith
  let : PseudoMetricSpace X := PseudoMetricSpace.ofDistTopology d hd_self' hd_comm' hd_tri' hd_top
  have : TopologicalSpace.PseudoMetrizableSpace X := inferInstance
  exact TopologicalSpace.PseudoMetrizableSpace.toMetrizableSpace

/-- **Bing metrization theorem** (`Q17081508`): a topological space is metrizable if and
only if it is regular Hausdorff (`T3Space`) and has a `σ`-discrete basis. -/
theorem bing_metrization {X : Type*} [TopologicalSpace X] :
    TopologicalSpace.MetrizableSpace X ↔ T3Space X ∧ HasSigmaDiscreteBasis X := by
  constructor
  · intro _
    exact ⟨⟨⟩, metrizableSpace_hasSigmaDiscreteBasis⟩
  · rintro ⟨_, hB⟩
    exact metrizableSpace_of_t3_of_hasSigmaDiscreteBasis hB

end BingMetrization
