module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Hahn-Mazurkiewicz Theorem

This file formalizes both directions of the Hahn-Mazurkiewicz theorem:
1. Every nonempty compact, connected, locally path-connected metrizable space `X`
   is a continuous image of the unit interval `[0, 1]` (`unitInterval`).
2. Conversely, any continuous image of `unitInterval` in a Hausdorff space `X`
   is compact, connected, locally connected, and metrizable.

For the forward direction, we use Mathlib's Hausdorff-Alexandroff theorem
(`exists_nat_bool_continuous_surjective_of_compact`) and `cantorSetHomeomorphNatToBool`
to obtain a continuous surjection `g : cantorSet → X`, and extend `g` across each
complementary open interval of `unitInterval \ cantorSet` using small-diameter paths
supplied by compactness and local path-connectedness.
-/

namespace HahnMazurkiewicz

@[expose] public section

open Topology Filter Set Function

section Forward

/-- On a compact, locally path-connected metric space, for every `ε > 0` there is `δ > 0`
such that any two points within `δ` are joined by a path staying within `ε` of the start. -/
theorem exists_small_path_of_compact {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyPathConnectedSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ → ∃ γ : Path x y, ∀ t : unitInterval, dist (γ t) x < ε := by
  have hcover : ∀ z : X, ∃ U : Set X, ∃ r > 0,
      U ∈ 𝓝 z ∧ IsPathConnected U ∧ U ⊆ Metric.ball z (ε / 2) ∧ Metric.ball z (2 * r) ⊆ U := by
    intro z
    obtain ⟨U, ⟨hUz, hUpc⟩, hUsub⟩ :=
      (LocallyPathConnectedSpace.path_connected_basis z).mem_iff.mp
        (Metric.ball_mem_nhds z (half_pos hε))
    obtain ⟨R, hRpos, hRsub⟩ := Metric.mem_nhds_iff.mp hUz
    refine ⟨U, R / 2, half_pos hRpos, hUz, hUpc, hUsub, ?_⟩
    rw [show 2 * (R / 2) = R by ring]
    exact hRsub
  choose U r hrpos hUnbd hUpc hUball hRball using hcover
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover (fun z => Metric.ball z (r z))
    (fun z _ => Metric.ball_mem_nhds z (hrpos z))
  by_cases hne : s.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := s.exists_min_image r hne
    refine ⟨r z₀, hrpos z₀, fun x y hxy => ?_⟩
    have hx : x ∈ ⋃ z ∈ s, Metric.ball z (r z) := hs.2 (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨z, hzs, hxz⟩ := hx
    have hxz' : x ∈ U z := hRball z (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hxz)
      (by linarith [hrpos z])))
    have hyz : y ∈ Metric.ball z (2 * r z) := by
      rw [Metric.mem_ball]
      have h1 : dist y x < r z₀ := by rw [dist_comm]; exact hxy
      have h2 : dist x z < r z := Metric.mem_ball.mp hxz
      linarith [hmin z hzs, dist_triangle y x z]
    have hyz' : y ∈ U z := hRball z hyz
    obtain ⟨γ, hγ⟩ := (hUpc z).joinedIn x hxz' y hyz'
    refine ⟨γ, fun t => ?_⟩
    have ht1 : dist (γ t) z < ε / 2 := Metric.mem_ball.mp (hUball z (hγ t))
    have ht2 : dist x z < ε / 2 := Metric.mem_ball.mp (hUball z hxz')
    calc dist (γ t) x ≤ dist (γ t) z + dist z x := dist_triangle _ _ _
      _ = dist (γ t) z + dist x z := by rw [dist_comm z x]
      _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
      _ = ε := add_halves ε
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun x => ?_⟩
    have hx : x ∈ ⋃ z ∈ s, Metric.ball z (r z) := hs.2 (Set.mem_univ x)
    simp [hne] at hx

/-- For every pair `(x, y)` in a compact, connected, locally path-connected metric space,
a canonical path `canonicalPath x y` that stays arbitrarily close to `x` when `dist x y`
is sufficiently small. -/
private noncomputable def canonicalPath {X : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] (x y : X) : Path x y :=
  letI : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  by
    classical
    exact if hxy : x = y then hxy ▸ Path.refl x
    else if h : ∃ k : ℕ, ∃ γ : Path x y, ∀ t : unitInterval, dist (γ t) x < 1 / (k + 1 : ℝ) then
      let S : Set ℕ := {k : ℕ | ∃ γ : Path x y, ∀ t : unitInterval, dist (γ t) x < 1 / (k + 1 : ℝ)}
      have hS_ne : S.Nonempty := h
      have hS_bdd : BddAbove S := by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (dist_pos.mpr hxy)
        refine ⟨N, fun k hk => ?_⟩
        obtain ⟨γ, hγ⟩ := hk
        have h1 : dist x y < 1 / (k + 1 : ℝ) := by
          rw [dist_comm]
          simpa using hγ 1
        by_contra hlt
        push Not at hlt
        have h2 : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
          gcongr
        linarith
      let k₀ := sSup S
      have hk₀ : k₀ ∈ S := Nat.sSup_mem hS_ne hS_bdd
      Classical.choose hk₀
    else PathConnectedSpace.somePath x y

private theorem canonicalPath_small {X : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ →
      ∀ t : unitInterval, dist (canonicalPath x y t) x < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨δ, hδpos, hδ⟩ := exists_small_path_of_compact (X := X) (ε := 1 / (k + 1 : ℝ))
    (one_div_pos.mpr (by positivity))
  refine ⟨δ, hδpos, fun x y hxy t => ?_⟩
  by_cases heq : x = y
  · subst heq
    simp only [canonicalPath, ↓reduceDIte, Path.refl_apply, dist_self]
    exact hε
  · have hex : ∃ γ : Path x y, ∀ s : unitInterval, dist (γ s) x < 1 / (k + 1 : ℝ) :=
      hδ x y hxy
    have hmem : k ∈ {m : ℕ | ∃ γ : Path x y, ∀ s : unitInterval, dist (γ s) x < 1 / (m + 1 : ℝ)} :=
      hex
    have hbdd : BddAbove {m : ℕ | ∃ γ : Path x y, ∀ s : unitInterval,
        dist (γ s) x < 1 / (m + 1 : ℝ)} := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (dist_pos.mpr heq)
      refine ⟨N, fun m hm => ?_⟩
      obtain ⟨γ, hγ⟩ := hm
      have h1 : dist x y < 1 / (m + 1 : ℝ) := by rw [dist_comm]; simpa using hγ 1
      by_contra hlt
      push Not at hlt
      have h2 : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by gcongr
      linarith
    have hk_le : k ≤ sSup {m : ℕ | ∃ γ : Path x y, ∀ s : unitInterval,
        dist (γ s) x < 1 / (m + 1 : ℝ)} := le_csSup hbdd hmem
    have hspec := Classical.choose_spec (Nat.sSup_mem ⟨k, hex⟩ hbdd)
    have hlt_k : dist (canonicalPath x y t) x <
        1 / ((sSup {m : ℕ | ∃ γ : Path x y, ∀ s : unitInterval,
          dist (γ s) x < 1 / (m + 1 : ℝ)} : ℕ) + 1 : ℝ) := by
      dsimp only [canonicalPath]
      split_ifs
      · exact hspec t
      · exact absurd (⟨k, hex⟩ : ∃ m : ℕ, ∃ γ : Path x y,
          ∀ s : unitInterval, dist (γ s) x < 1 / (m + 1 : ℝ)) ‹_›
    have hle_inv : 1 / ((sSup {m : ℕ | ∃ γ : Path x y, ∀ s : unitInterval,
        dist (γ s) x < 1 / (m + 1 : ℝ)} : ℕ) + 1 : ℝ) ≤ 1 / (k + 1 : ℝ) := by
      gcongr
    exact lt_of_lt_of_le hlt_k (hle_inv.trans hk.le)

private theorem one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  have h : (1 : ℝ) = Real.ofDigits (fun _ => (2 : Fin 3)) := by
    rw [Real.ofDigits]
    have hsum : (∑' n : ℕ, Real.ofDigitsTerm (fun _ => (2 : Fin 3)) n) =
        (2 / 3 : ℝ) * ∑' n : ℕ, ((1 / 3 : ℝ) ^ n) := by
      rw [← tsum_mul_left]
      congr 1
      ext n
      simp [Real.ofDigitsTerm, pow_succ']
      ring
    rw [hsum, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  rw [h]
  exact ofDigits_bool_to_fin_three_mem_cantorSet (fun _ => true)

private theorem cantorSet_subset_unitInterval : cantorSet ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  have h1 : x = (cantorSetHomeomorphNatToBool.symm (cantorSetHomeomorphNatToBool ⟨x, hx⟩) : ℝ) := by
    simp
  rw [h1]
  have hf := cantorSetHomeomorphNatToBool ⟨x, hx⟩
  change Real.ofDigits _ ∈ Set.Icc (0 : ℝ) 1
  exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

private theorem isClosed_cantorSet : IsClosed cantorSet := by
  have : CompactSpace cantorSet :=
    cantorSetHomeomorphNatToBool.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr this |>.isClosed

private noncomputable def leftEndpoint (t : unitInterval) : ℝ :=
  sSup (cantorSet ∩ Set.Iic (t : ℝ))

private noncomputable def rightEndpoint (t : unitInterval) : ℝ :=
  sInf (cantorSet ∩ Set.Ici (t : ℝ))

private theorem leftEndpoint_nonempty (t : unitInterval) :
    (cantorSet ∩ Set.Iic (t : ℝ)).Nonempty :=
  ⟨0, zero_mem_cantorSet, t.2.1⟩

private theorem rightEndpoint_nonempty (t : unitInterval) :
    (cantorSet ∩ Set.Ici (t : ℝ)).Nonempty :=
  ⟨1, one_mem_cantorSet, t.2.2⟩

private theorem leftEndpoint_bddAbove (t : unitInterval) :
    BddAbove (cantorSet ∩ Set.Iic (t : ℝ)) :=
  ⟨t, fun _ hx => hx.2⟩

private theorem rightEndpoint_bddBelow (t : unitInterval) :
    BddBelow (cantorSet ∩ Set.Ici (t : ℝ)) :=
  ⟨t, fun _ hx => hx.2⟩

private theorem leftEndpoint_mem (t : unitInterval) : leftEndpoint t ∈ cantorSet :=
  isClosed_cantorSet.inter isClosed_Iic |>.csSup_mem (leftEndpoint_nonempty t)
    (leftEndpoint_bddAbove t) |>.1

private theorem rightEndpoint_mem (t : unitInterval) : rightEndpoint t ∈ cantorSet :=
  isClosed_cantorSet.inter isClosed_Ici |>.csInf_mem (rightEndpoint_nonempty t)
    (rightEndpoint_bddBelow t) |>.1

private theorem leftEndpoint_le (t : unitInterval) : leftEndpoint t ≤ (t : ℝ) :=
  csSup_le (leftEndpoint_nonempty t) (fun _ hx => hx.2)

private theorem le_rightEndpoint (t : unitInterval) : (t : ℝ) ≤ rightEndpoint t :=
  le_csInf (rightEndpoint_nonempty t) (fun _ hx => hx.2)

private theorem leftEndpoint_eq_of_mem {t : unitInterval} (ht : (t : ℝ) ∈ cantorSet) :
    leftEndpoint t = t :=
  le_antisymm (leftEndpoint_le t) (le_csSup (leftEndpoint_bddAbove t) ⟨ht, le_rfl⟩)

private theorem rightEndpoint_eq_of_mem {t : unitInterval} (ht : (t : ℝ) ∈ cantorSet) :
    rightEndpoint t = t :=
  le_antisymm (csInf_le (rightEndpoint_bddBelow t) ⟨ht, le_rfl⟩) (le_rightEndpoint t)

private theorem leftEndpoint_lt_of_notMem {t : unitInterval} (ht : (t : ℝ) ∉ cantorSet) :
    leftEndpoint t < (t : ℝ) :=
  lt_of_le_of_ne (leftEndpoint_le t) (fun h => ht (h ▸ leftEndpoint_mem t))

private theorem lt_rightEndpoint_of_notMem {t : unitInterval} (ht : (t : ℝ) ∉ cantorSet) :
    (t : ℝ) < rightEndpoint t :=
  lt_of_le_of_ne (le_rightEndpoint t) (fun h => ht (h ▸ rightEndpoint_mem t))

private theorem Ioo_endpoints_disjoint {t : unitInterval} :
    Disjoint (Set.Ioo (leftEndpoint t) (rightEndpoint t)) cantorSet := by
  rw [Set.disjoint_left]
  intro x ⟨hx1, hx2⟩ hxC
  rcases le_or_gt x (t : ℝ) with hxt | htx
  · exact absurd (le_csSup (leftEndpoint_bddAbove t) ⟨hxC, hxt⟩) (not_le_of_gt hx1)
  · exact absurd (csInf_le (rightEndpoint_bddBelow t) ⟨hxC, htx.le⟩) (not_le_of_gt hx2)

private theorem endpoints_const_on_Ioo {t₀ t : unitInterval}
    (ht : (t : ℝ) ∈ Set.Ioo (leftEndpoint t₀) (rightEndpoint t₀)) :
    leftEndpoint t = leftEndpoint t₀ ∧ rightEndpoint t = rightEndpoint t₀ := by
  have hdisj : Disjoint (Set.Ioo (leftEndpoint t₀) (rightEndpoint t₀)) cantorSet :=
    Ioo_endpoints_disjoint
  constructor
  · apply le_antisymm
    · refine csSup_le (leftEndpoint_nonempty t) fun x ⟨hxC, hxt⟩ => ?_
      by_contra hlt
      push Not at hlt
      exact Set.disjoint_left.mp hdisj ⟨hlt, hxt.trans_lt ht.2⟩ hxC
    · exact le_csSup (leftEndpoint_bddAbove t) ⟨leftEndpoint_mem t₀, ht.1.le⟩
  · apply le_antisymm
    · exact csInf_le (rightEndpoint_bddBelow t) ⟨rightEndpoint_mem t₀, ht.2.le⟩
    · refine le_csInf (rightEndpoint_nonempty t) fun x ⟨hxC, htx⟩ => ?_
      by_contra hlt
      push Not at hlt
      exact Set.disjoint_left.mp hdisj ⟨ht.1.trans_le htx, hlt⟩ hxC

private noncomputable def extendToInterval {X : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] (g : cantorSet → X)
    (t : unitInterval) : X := by
  classical
  exact
    let a := leftEndpoint t
    let b := rightEndpoint t
    if h : (t : ℝ) ∈ cantorSet then g ⟨t, h⟩
    else
      let s : unitInterval := ⟨(t - a) / (b - a), by
        have ha : a < t := leftEndpoint_lt_of_notMem h
        have hb : (t : ℝ) < b := lt_rightEndpoint_of_notMem h
        exact ⟨div_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr (ha.trans hb).le),
          div_le_one_of_le₀ (by linarith) (sub_nonneg.mpr (ha.trans hb).le)⟩⟩
      canonicalPath (g ⟨a, leftEndpoint_mem t⟩) (g ⟨b, rightEndpoint_mem t⟩) s

private theorem extendToInterval_of_mem {X : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] (g : cantorSet → X)
    {t : unitInterval} (ht : (t : ℝ) ∈ cantorSet) :
    extendToInterval g t = g ⟨t, ht⟩ := by
  classical
  simp [extendToInterval, ht]

private theorem extendToInterval_surjective {X : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {g : cantorSet → X}
    (hg : Function.Surjective g) :
    Function.Surjective (extendToInterval g) := by
  intro x
  obtain ⟨⟨c, hc⟩, rfl⟩ := hg x
  have hIcc := cantorSet_subset_unitInterval hc
  refine ⟨⟨c, hIcc⟩, extendToInterval_of_mem g hc⟩

private theorem extendToInterval_continuous {X : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {g : cantorSet → X}
    (hg : Continuous g) :
    Continuous (extendToInterval g) := by
  have h_canon : ∀ {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ∈ cantorSet) (ha₂ : a₂ ∈ cantorSet)
      (hb₁ : b₁ ∈ cantorSet) (hb₂ : b₂ ∈ cantorSet), a₁ = a₂ → b₁ = b₂ →
      ∀ s₁ s₂ : unitInterval, (s₁ : ℝ) = s₂ →
        canonicalPath (g ⟨a₁, ha₁⟩) (g ⟨b₁, hb₁⟩) s₁ =
          canonicalPath (g ⟨a₂, ha₂⟩) (g ⟨b₂, hb₂⟩) s₂ := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ ha hb s₁ s₂ hs
    subst ha hb
    exact congrArg _ (Subtype.ext hs)
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : (t₀ : ℝ) ∈ cantorSet
  · -- Case 1: t₀ ∈ cantorSet
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := canonicalPath_small (X := X) (half_pos hε)
    have hg_cont : ContinuousAt g ⟨t₀, ht₀⟩ := hg.continuousAt
    rw [Metric.continuousAt_iff] at hg_cont
    obtain ⟨η, hηpos, hη⟩ := hg_cont (min (δ₁ / 2) (ε / 2)) (lt_min (half_pos hδ₁pos) (half_pos hε))
    -- Left bound δL
    have hL : ∃ δL > 0, ∀ t : unitInterval, (t : ℝ) ≤ t₀ → (t₀ : ℝ) - t < δL →
        dist (extendToInterval g t) (extendToInterval g t₀) < ε := by
      by_cases h_iso_L : ∃ a₀ ∈ cantorSet, a₀ < (t₀ : ℝ) ∧ Set.Ioo a₀ (t₀ : ℝ) ∩ cantorSet = ∅
      · obtain ⟨a₀, ha₀, ha₀_lt, ha₀_disj⟩ := h_iso_L
        let γ : Path (g ⟨a₀, ha₀⟩) (g ⟨t₀, ht₀⟩) := canonicalPath (g ⟨a₀, ha₀⟩) (g ⟨t₀, ht₀⟩)
        have hγ_end : ContinuousAt (fun t : unitInterval =>
            γ ⟨max 0 (min 1 ((t - a₀) / (t₀ - a₀))),
              ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩) t₀ :=
          γ.continuous.continuousAt.comp <|
            (Continuous.subtype_mk (by fun_prop (disch := exact sub_ne_zero.mpr ha₀_lt.ne')) _).continuousAt
        rw [Metric.continuousAt_iff] at hγ_end
        obtain ⟨δL', hδL'pos, hδL'⟩ := hγ_end ε hε
        refine ⟨min δL' (t₀ - a₀), lt_min hδL'pos (sub_pos.mpr ha₀_lt), fun t ht_le ht_dist => ?_⟩
        by_cases hteq : (t : ℝ) = t₀
        · have : t = t₀ := Subtype.ext hteq; subst this; simp [hε]
        · have ht_lt : (t : ℝ) < t₀ := lt_of_le_of_ne ht_le hteq
          have ha₀_lt_t : a₀ < (t : ℝ) := by
            have := lt_of_lt_of_le ht_dist (min_le_right _ _)
            linarith
          have ht_notMem : (t : ℝ) ∉ cantorSet := fun htC => by
            have : (t : ℝ) ∈ Set.Ioo a₀ t₀ ∩ cantorSet := ⟨⟨ha₀_lt_t, ht_lt⟩, htC⟩
            rw [ha₀_disj] at this
            exact this
          have h_endpts : leftEndpoint t = a₀ ∧ rightEndpoint t = t₀ := by
            constructor
            · apply le_antisymm
              · refine csSup_le (leftEndpoint_nonempty t) fun x ⟨hxC, hxt⟩ => ?_
                by_contra hlt
                push Not at hlt
                have : x ∈ Set.Ioo a₀ t₀ ∩ cantorSet := ⟨⟨hlt, hxt.trans_lt ht_lt⟩, hxC⟩
                rw [ha₀_disj] at this
                exact this
              · exact le_csSup (leftEndpoint_bddAbove t) ⟨ha₀, ha₀_lt_t.le⟩
            · apply le_antisymm
              · exact csInf_le (rightEndpoint_bddBelow t) ⟨ht₀, ht_lt.le⟩
              · refine le_csInf (rightEndpoint_nonempty t) fun x ⟨hxC, htx⟩ => ?_
                by_contra hlt
                push Not at hlt
                have : x ∈ Set.Ioo a₀ t₀ ∩ cantorSet := ⟨⟨ha₀_lt_t.trans_le htx, hlt⟩, hxC⟩
                rw [ha₀_disj] at this
                exact this
          have hF_t : extendToInterval g t =
              γ ⟨max 0 (min 1 ((t - a₀) / (t₀ - a₀))),
                ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ := by
            simp only [extendToInterval, ht_notMem, ↓reduceDIte]
            refine h_canon _ _ _ _ h_endpts.1 h_endpts.2 _ _ ?_
            dsimp
            rw [h_endpts.1, h_endpts.2]
            have h0 : 0 ≤ ((t : ℝ) - a₀) / (t₀ - a₀) :=
              div_nonneg (sub_nonneg.mpr ha₀_lt_t.le) (sub_nonneg.mpr ha₀_lt.le)
            have h1 : ((t : ℝ) - a₀) / (t₀ - a₀) ≤ 1 :=
              div_le_one_of_le₀ (by linarith) (sub_nonneg.mpr ha₀_lt.le)
            rw [min_eq_right h1, max_eq_right h0]
          have hF_t₀ : extendToInterval g t₀ =
              γ ⟨max 0 (min 1 ((t₀ - a₀) / (t₀ - a₀))),
                ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ := by
            rw [extendToInterval_of_mem g ht₀]
            have hdiv : ((t₀ : ℝ) - a₀) / (t₀ - a₀) = 1 := div_self (sub_ne_zero.mpr ha₀_lt.ne')
            have h1 : (⟨max 0 (min 1 ((t₀ - a₀) / (t₀ - a₀))),
                ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : unitInterval) = 1 := by
              ext; simp [hdiv]
            rw [h1, γ.target]
          rw [hF_t, hF_t₀]
          exact hδL' (by
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_le), neg_sub]
            exact lt_of_lt_of_le ht_dist (min_le_left _ _))
      · by_cases ht₀_zero : (t₀ : ℝ) = 0
        · refine ⟨1, one_pos, fun t ht_le _ => ?_⟩
          have : (t : ℝ) = t₀ := le_antisymm ht_le (by linarith [t.2.1])
          have : t = t₀ := Subtype.ext this
          subst this
          simp [hε]
        · have ht₀_pos : 0 < (t₀ : ℝ) := lt_of_le_of_ne t₀.2.1 (Ne.symm ht₀_zero)
          have h_exists_c : ∃ c ∈ cantorSet, (t₀ : ℝ) - η < c ∧ c < t₀ := by
            by_cases hneg : (t₀ : ℝ) - η < 0
            · have hne : (Set.Ioo (0 : ℝ) t₀ ∩ cantorSet).Nonempty := by
                rw [← Set.ne_empty_iff_nonempty]
                intro h
                exact h_iso_L ⟨0, zero_mem_cantorSet, ht₀_pos, h⟩
              obtain ⟨c, ⟨hc1, hc2⟩, hcC⟩ := hne
              exact ⟨c, hcC, hneg.trans hc1, hc2⟩
            · have h0le : 0 ≤ (t₀ : ℝ) - η := not_lt.mp hneg
              let S₀ := cantorSet ∩ Set.Iic ((t₀ : ℝ) - η)
              have hS₀_ne : S₀.Nonempty := ⟨0, zero_mem_cantorSet, h0le⟩
              have hS₀_bdd : BddAbove S₀ := ⟨(t₀ : ℝ) - η, fun _ hx => hx.2⟩
              let a₀ := sSup S₀
              have ha₀_mem : a₀ ∈ cantorSet :=
                (isClosed_cantorSet.inter isClosed_Iic |>.csSup_mem hS₀_ne hS₀_bdd).1
              have ha₀_le : a₀ ≤ (t₀ : ℝ) - η := csSup_le hS₀_ne (fun _ hx => hx.2)
              have ha₀_lt : a₀ < t₀ := ha₀_le.trans_lt (by linarith)
              have hne : (Set.Ioo a₀ t₀ ∩ cantorSet).Nonempty := by
                rw [← Set.ne_empty_iff_nonempty]
                intro h
                exact h_iso_L ⟨a₀, ha₀_mem, ha₀_lt, h⟩
              obtain ⟨c, ⟨hc1, hc2⟩, hcC⟩ := hne
              have hc_gt : (t₀ : ℝ) - η < c := by
                by_contra hle
                exact absurd (le_csSup hS₀_bdd ⟨hcC, not_lt.mp hle⟩) (not_le_of_gt hc1)
              exact ⟨c, hcC, hc_gt, hc2⟩
          obtain ⟨c, hcC, hc_gt, hc_lt⟩ := h_exists_c
          refine ⟨(t₀ : ℝ) - c, sub_pos.mpr hc_lt, fun t ht_le ht_dist => ?_⟩
          have hc_lt_t : c < (t : ℝ) := by linarith
          have ht₀_sub_t : (t₀ : ℝ) - t < η := by linarith
          by_cases htC : (t : ℝ) ∈ cantorSet
          · rw [extendToInterval_of_mem g htC, extendToInterval_of_mem g ht₀]
            have hdist_t : dist (⟨t, htC⟩ : cantorSet) ⟨t₀, ht₀⟩ < η := by
              rw [Subtype.dist_eq, Real.dist_eq]
              dsimp
              rw [abs_of_nonpos (sub_nonpos.mpr ht_le), neg_sub]
              exact ht₀_sub_t
            have := hη hdist_t
            linarith [min_le_right (δ₁ / 2) (ε / 2)]
          · have ha_ge : c ≤ leftEndpoint t := le_csSup (leftEndpoint_bddAbove t) ⟨hcC, hc_lt_t.le⟩
            have hb_le : rightEndpoint t ≤ (t₀ : ℝ) :=
              csInf_le (rightEndpoint_bddBelow t) ⟨ht₀, ht_le⟩
            have hdist_a : dist (⟨leftEndpoint t, leftEndpoint_mem t⟩ : cantorSet) ⟨t₀, ht₀⟩ < η := by
              rw [Subtype.dist_eq, Real.dist_eq]
              dsimp
              rw [abs_of_nonpos (sub_nonpos.mpr ((leftEndpoint_le t).trans ht_le)), neg_sub]
              linarith
            have hdist_b : dist (⟨rightEndpoint t, rightEndpoint_mem t⟩ : cantorSet) ⟨t₀, ht₀⟩ < η := by
              rw [Subtype.dist_eq, Real.dist_eq]
              dsimp
              rw [abs_of_nonpos (sub_nonpos.mpr hb_le), neg_sub]
              have := le_rightEndpoint t
              linarith
            have hda := hη hdist_a
            have hdb := hη hdist_b
            have hdab : dist (g ⟨leftEndpoint t, leftEndpoint_mem t⟩)
                (g ⟨rightEndpoint t, rightEndpoint_mem t⟩) < δ₁ := by
              calc dist (g ⟨leftEndpoint t, leftEndpoint_mem t⟩)
                    (g ⟨rightEndpoint t, rightEndpoint_mem t⟩)
                  ≤ dist (g ⟨leftEndpoint t, leftEndpoint_mem t⟩) (g ⟨t₀, ht₀⟩) +
                      dist (g ⟨t₀, ht₀⟩) (g ⟨rightEndpoint t, rightEndpoint_mem t⟩) :=
                    dist_triangle _ _ _
                _ = dist (g ⟨leftEndpoint t, leftEndpoint_mem t⟩) (g ⟨t₀, ht₀⟩) +
                      dist (g ⟨rightEndpoint t, rightEndpoint_mem t⟩) (g ⟨t₀, ht₀⟩) := by
                    rw [dist_comm (g ⟨t₀, ht₀⟩)]
                _ < δ₁ / 2 + δ₁ / 2 := add_lt_add (hda.trans_le (min_le_left _ _))
                    (hdb.trans_le (min_le_left _ _))
                _ = δ₁ := add_halves δ₁
            rw [extendToInterval_of_mem g ht₀]
            simp only [extendToInterval, htC, ↓reduceDIte]
            calc dist (canonicalPath (g ⟨leftEndpoint t, leftEndpoint_mem t⟩)
                    (g ⟨rightEndpoint t, rightEndpoint_mem t⟩) _) (g ⟨t₀, ht₀⟩)
                ≤ dist (canonicalPath (g ⟨leftEndpoint t, leftEndpoint_mem t⟩)
                    (g ⟨rightEndpoint t, rightEndpoint_mem t⟩) _)
                    (g ⟨leftEndpoint t, leftEndpoint_mem t⟩) +
                  dist (g ⟨leftEndpoint t, leftEndpoint_mem t⟩) (g ⟨t₀, ht₀⟩) :=
                  dist_triangle _ _ _
              _ < ε / 2 + ε / 2 := add_lt_add (hδ₁ _ _ hdab _) (hda.trans_le (min_le_right _ _))
              _ = ε := add_halves ε
    -- Right bound δR
    have hR : ∃ δR > 0, ∀ t : unitInterval, (t₀ : ℝ) ≤ t → (t : ℝ) - t₀ < δR →
        dist (extendToInterval g t) (extendToInterval g t₀) < ε := by
      by_cases h_iso_R : ∃ b₀ ∈ cantorSet, (t₀ : ℝ) < b₀ ∧ Set.Ioo (t₀ : ℝ) b₀ ∩ cantorSet = ∅
      · obtain ⟨b₀, hb₀, hb₀_gt, hb₀_disj⟩ := h_iso_R
        let γ : Path (g ⟨t₀, ht₀⟩) (g ⟨b₀, hb₀⟩) := canonicalPath (g ⟨t₀, ht₀⟩) (g ⟨b₀, hb₀⟩)
        have hγ_start : ContinuousAt (fun t : unitInterval =>
            γ ⟨max 0 (min 1 ((t - t₀) / (b₀ - t₀))),
              ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩) t₀ :=
          γ.continuous.continuousAt.comp <|
            (Continuous.subtype_mk (by fun_prop (disch := exact sub_ne_zero.mpr hb₀_gt.ne')) _).continuousAt
        rw [Metric.continuousAt_iff] at hγ_start
        obtain ⟨δR', hδR'pos, hδR'⟩ := hγ_start ε hε
        refine ⟨min δR' (b₀ - t₀), lt_min hδR'pos (sub_pos.mpr hb₀_gt), fun t ht_ge ht_dist => ?_⟩
        by_cases hteq : (t : ℝ) = t₀
        · have : t = t₀ := Subtype.ext hteq; subst this; simp [hε]
        · have ht_gt : (t₀ : ℝ) < t := lt_of_le_of_ne ht_ge (Ne.symm hteq)
          have ht_lt_b₀ : (t : ℝ) < b₀ := by
            have := lt_of_lt_of_le ht_dist (min_le_right _ _)
            linarith
          have ht_notMem : (t : ℝ) ∉ cantorSet := fun htC => by
            have : (t : ℝ) ∈ Set.Ioo (t₀ : ℝ) b₀ ∩ cantorSet := ⟨⟨ht_gt, ht_lt_b₀⟩, htC⟩
            rw [hb₀_disj] at this
            exact this
          have h_endpts : leftEndpoint t = t₀ ∧ rightEndpoint t = b₀ := by
            constructor
            · apply le_antisymm
              · refine csSup_le (leftEndpoint_nonempty t) fun x ⟨hxC, hxt⟩ => ?_
                by_contra hlt
                push Not at hlt
                have : x ∈ Set.Ioo (t₀ : ℝ) b₀ ∩ cantorSet := ⟨⟨hlt, hxt.trans_lt ht_lt_b₀⟩, hxC⟩
                rw [hb₀_disj] at this
                exact this
              · exact le_csSup (leftEndpoint_bddAbove t) ⟨ht₀, ht_gt.le⟩
            · apply le_antisymm
              · exact csInf_le (rightEndpoint_bddBelow t) ⟨hb₀, ht_lt_b₀.le⟩
              · refine le_csInf (rightEndpoint_nonempty t) fun x ⟨hxC, htx⟩ => ?_
                by_contra hlt
                push Not at hlt
                have : x ∈ Set.Ioo (t₀ : ℝ) b₀ ∩ cantorSet := ⟨⟨ht_gt.trans_le htx, hlt⟩, hxC⟩
                rw [hb₀_disj] at this
                exact this
          have hF_t : extendToInterval g t =
              γ ⟨max 0 (min 1 ((t - t₀) / (b₀ - t₀))),
                ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ := by
            simp only [extendToInterval, ht_notMem, ↓reduceDIte]
            refine h_canon _ _ _ _ h_endpts.1 h_endpts.2 _ _ ?_
            dsimp
            rw [h_endpts.1, h_endpts.2]
            have h0 : 0 ≤ ((t : ℝ) - t₀) / (b₀ - t₀) :=
              div_nonneg (sub_nonneg.mpr ht_gt.le) (sub_nonneg.mpr hb₀_gt.le)
            have h1 : ((t : ℝ) - t₀) / (b₀ - t₀) ≤ 1 :=
              div_le_one_of_le₀ (by linarith) (sub_nonneg.mpr hb₀_gt.le)
            rw [min_eq_right h1, max_eq_right h0]
          have hF_t₀ : extendToInterval g t₀ =
              γ ⟨max 0 (min 1 ((t₀ - t₀) / (b₀ - t₀))),
                ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ := by
            rw [extendToInterval_of_mem g ht₀]
            have h0 : (⟨max 0 (min 1 (((t₀ : ℝ) - t₀) / (b₀ - t₀))),
                ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : unitInterval) = 0 := by
              ext; simp
            rw [h0, γ.source]
          rw [hF_t, hF_t₀]
          exact hδR' (by
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)]
            exact lt_of_lt_of_le ht_dist (min_le_left _ _))
      · by_cases ht₀_one : (t₀ : ℝ) = 1
        · refine ⟨1, one_pos, fun t ht_ge _ => ?_⟩
          have : (t : ℝ) = t₀ := le_antisymm (by linarith [t.2.2]) ht_ge
          have : t = t₀ := Subtype.ext this
          subst this
          simp [hε]
        · have ht₀_lt1 : (t₀ : ℝ) < 1 := lt_of_le_of_ne t₀.2.2 ht₀_one
          have h_exists_c : ∃ c ∈ cantorSet, (t₀ : ℝ) < c ∧ c < t₀ + η := by
            by_cases hgt : 1 < (t₀ : ℝ) + η
            · have hne : (Set.Ioo (t₀ : ℝ) 1 ∩ cantorSet).Nonempty := by
                rw [← Set.ne_empty_iff_nonempty]
                intro h
                exact h_iso_R ⟨1, one_mem_cantorSet, ht₀_lt1, h⟩
              obtain ⟨c, ⟨hc1, hc2⟩, hcC⟩ := hne
              exact ⟨c, hcC, hc1, hc2.trans hgt⟩
            · have hle1 : (t₀ : ℝ) + η ≤ 1 := not_lt.mp hgt
              let S₀ := cantorSet ∩ Set.Ici ((t₀ : ℝ) + η)
              have hS₀_ne : S₀.Nonempty := ⟨1, one_mem_cantorSet, hle1⟩
              have hS₀_bdd : BddBelow S₀ := ⟨(t₀ : ℝ) + η, fun _ hx => hx.2⟩
              let b₀ := sInf S₀
              have hb₀_mem : b₀ ∈ cantorSet :=
                (isClosed_cantorSet.inter isClosed_Ici |>.csInf_mem hS₀_ne hS₀_bdd).1
              have hb₀_ge : (t₀ : ℝ) + η ≤ b₀ := le_csInf hS₀_ne (fun _ hx => hx.2)
              have hb₀_gt : (t₀ : ℝ) < b₀ := by linarith
              have hne : (Set.Ioo (t₀ : ℝ) b₀ ∩ cantorSet).Nonempty := by
                rw [← Set.ne_empty_iff_nonempty]
                intro h
                exact h_iso_R ⟨b₀, hb₀_mem, hb₀_gt, h⟩
              obtain ⟨c, ⟨hc1, hc2⟩, hcC⟩ := hne
              have hc_lt : c < (t₀ : ℝ) + η := by
                by_contra hge
                exact absurd (csInf_le hS₀_bdd ⟨hcC, not_lt.mp hge⟩) (not_le_of_gt hc2)
              exact ⟨c, hcC, hc1, hc_lt⟩
          obtain ⟨c, hcC, hc_gt, hc_lt⟩ := h_exists_c
          refine ⟨c - t₀, sub_pos.mpr hc_gt, fun t ht_ge ht_dist => ?_⟩
          have ht_lt_c : (t : ℝ) < c := by linarith
          have ht_sub_t₀ : (t : ℝ) - t₀ < η := by linarith
          by_cases htC : (t : ℝ) ∈ cantorSet
          · rw [extendToInterval_of_mem g htC, extendToInterval_of_mem g ht₀]
            have hdist_t : dist (⟨t, htC⟩ : cantorSet) ⟨t₀, ht₀⟩ < η := by
              rw [Subtype.dist_eq, Real.dist_eq]
              dsimp
              rw [abs_of_nonneg (sub_nonneg.mpr ht_ge)]
              exact ht_sub_t₀
            have := hη hdist_t
            linarith [min_le_right (δ₁ / 2) (ε / 2)]
          · have ha_ge : (t₀ : ℝ) ≤ leftEndpoint t :=
              le_csSup (leftEndpoint_bddAbove t) ⟨ht₀, ht_ge⟩
            have hb_le : rightEndpoint t ≤ c :=
              csInf_le (rightEndpoint_bddBelow t) ⟨hcC, ht_lt_c.le⟩
            have hdist_a : dist (⟨leftEndpoint t, leftEndpoint_mem t⟩ : cantorSet) ⟨t₀, ht₀⟩ < η := by
              rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha_ge)]
              have := leftEndpoint_le t
              linarith
            have hdist_b : dist (⟨rightEndpoint t, rightEndpoint_mem t⟩ : cantorSet) ⟨t₀, ht₀⟩ < η := by
              rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ht_ge.trans (le_rightEndpoint t)))]
              linarith
            have hda := hη hdist_a
            have hdb := hη hdist_b
            have hdab : dist (g ⟨leftEndpoint t, leftEndpoint_mem t⟩)
                (g ⟨rightEndpoint t, rightEndpoint_mem t⟩) < δ₁ := by
              calc dist (g ⟨leftEndpoint t, leftEndpoint_mem t⟩)
                    (g ⟨rightEndpoint t, rightEndpoint_mem t⟩)
                  ≤ dist (g ⟨leftEndpoint t, leftEndpoint_mem t⟩) (g ⟨t₀, ht₀⟩) +
                      dist (g ⟨t₀, ht₀⟩) (g ⟨rightEndpoint t, rightEndpoint_mem t⟩) :=
                    dist_triangle _ _ _
                _ = dist (g ⟨leftEndpoint t, leftEndpoint_mem t⟩) (g ⟨t₀, ht₀⟩) +
                      dist (g ⟨rightEndpoint t, rightEndpoint_mem t⟩) (g ⟨t₀, ht₀⟩) := by
                    rw [dist_comm (g ⟨t₀, ht₀⟩)]
                _ < δ₁ / 2 + δ₁ / 2 := add_lt_add (hda.trans_le (min_le_left _ _))
                    (hdb.trans_le (min_le_left _ _))
                _ = δ₁ := add_halves δ₁
            rw [extendToInterval_of_mem g ht₀]
            simp only [extendToInterval, htC, ↓reduceDIte]
            calc dist (canonicalPath (g ⟨leftEndpoint t, leftEndpoint_mem t⟩)
                    (g ⟨rightEndpoint t, rightEndpoint_mem t⟩) _) (g ⟨t₀, ht₀⟩)
                ≤ dist (canonicalPath (g ⟨leftEndpoint t, leftEndpoint_mem t⟩)
                    (g ⟨rightEndpoint t, rightEndpoint_mem t⟩) _)
                    (g ⟨leftEndpoint t, leftEndpoint_mem t⟩) +
                  dist (g ⟨leftEndpoint t, leftEndpoint_mem t⟩) (g ⟨t₀, ht₀⟩) :=
                  dist_triangle _ _ _
              _ < ε / 2 + ε / 2 := add_lt_add (hδ₁ _ _ hdab _) (hda.trans_le (min_le_right _ _))
              _ = ε := add_halves ε
    obtain ⟨δL, hδLpos, hL'⟩ := hL
    obtain ⟨δR, hδRpos, hR'⟩ := hR
    refine ⟨min δL δR, lt_min hδLpos hδRpos, fun {t} ht => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at ht
    rcases le_or_gt (t : ℝ) t₀ with hle | hgt
    · refine hL' t hle ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at ht
      exact lt_of_lt_of_le ht (min_le_left _ _)
    · refine hR' t hgt.le ?_
      rw [abs_of_pos (sub_pos.mpr hgt)] at ht
      exact lt_of_lt_of_le ht (min_le_right _ _)
  · -- Case 2: t₀ ∉ cantorSet
    let a := leftEndpoint t₀
    let b := rightEndpoint t₀
    have ha : a < t₀ := leftEndpoint_lt_of_notMem ht₀
    have hb : (t₀ : ℝ) < b := lt_rightEndpoint_of_notMem ht₀
    let γ : Path (g ⟨a, leftEndpoint_mem t₀⟩) (g ⟨b, rightEndpoint_mem t₀⟩) :=
      canonicalPath (g ⟨a, leftEndpoint_mem t₀⟩) (g ⟨b, rightEndpoint_mem t₀⟩)
    have hcont_γ : ContinuousAt (fun t : unitInterval =>
        γ ⟨max 0 (min 1 ((t - a) / (b - a))),
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩) t₀ :=
      γ.continuous.continuousAt.comp <|
        (Continuous.subtype_mk (by fun_prop (disch := exact sub_ne_zero.mpr (ha.trans hb).ne')) _).continuousAt
    refine hcont_γ.congr ?_
    have hIoo_mem : Set.Ioo a b ∈ 𝓝 (t₀ : ℝ) := isOpen_Ioo.mem_nhds ⟨ha, hb⟩
    filter_upwards [continuousAt_subtypeVal.preimage_mem_nhds hIoo_mem] with t ht
    have ht_notMem : (t : ℝ) ∉ cantorSet := fun hC =>
      Set.disjoint_left.mp Ioo_endpoints_disjoint ht hC
    have h_end := endpoints_const_on_Ioo ht
    simp only [extendToInterval, ht_notMem, ↓reduceDIte]
    refine (h_canon _ _ _ _ h_end.1 h_end.2 _ _ ?_).symm
    dsimp
    rw [h_end.1, h_end.2]
    have h0 : 0 ≤ ((t : ℝ) - a) / (b - a) :=
      div_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr (ha.trans hb).le)
    have h1 : ((t : ℝ) - a) / (b - a) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [ht.2]) (sub_nonneg.mpr (ha.trans hb).le)
    rw [min_eq_right h1, max_eq_right h0]

/-- **Hahn-Mazurkiewicz theorem** (metric-space form): every nonempty compact,
connected, locally path-connected metric space is a continuous image of `[0, 1]`. -/
theorem hahn_mazurkiewicz {X : Type*} [Nonempty X] [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] :
    ∃ F : unitInterval → X, Continuous F ∧ Function.Surjective F := by
  obtain ⟨f, hf_cont, hf_surj⟩ := exists_nat_bool_continuous_surjective_of_compact X
  let g : cantorSet → X := f ∘ cantorSetHomeomorphNatToBool
  have hg_cont : Continuous g := hf_cont.comp cantorSetHomeomorphNatToBool.continuous
  have hg_surj : Function.Surjective g := hf_surj.comp cantorSetHomeomorphNatToBool.surjective
  exact ⟨extendToInterval g, extendToInterval_continuous hg_cont,
    extendToInterval_surjective hg_surj⟩

/-- **Hahn-Mazurkiewicz theorem** (topological form): every nonempty compact,
connected, locally path-connected, metrizable space is a continuous image of `[0, 1]`. -/
theorem hahn_mazurkiewicz_metrizable {X : Type*} [Nonempty X] [TopologicalSpace X]
    [CompactSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [TopologicalSpace.MetrizableSpace X] :
    ∃ F : unitInterval → X, Continuous F ∧ Function.Surjective F := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact hahn_mazurkiewicz

end Forward

section Converse

/-- **Converse of the Hahn-Mazurkiewicz theorem**: any continuous image of `[0, 1]`
in a Hausdorff space is compact, connected, locally connected, and metrizable. -/
theorem peano_space_of_continuous_surjective {X : Type*} [TopologicalSpace X] [T2Space X]
    {F : unitInterval → X} (hF_cont : Continuous F) (hF_surj : Function.Surjective F) :
    CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X ∧
      TopologicalSpace.MetrizableSpace X := by
  have : CompactSpace X := by
    rw [← isCompact_univ_iff, ← Set.image_univ_of_surjective hF_surj]
    exact isCompact_univ.image hF_cont
  have : ConnectedSpace X := by
    have hconn : IsConnected (Set.univ : Set X) := by
      rw [← Set.image_univ_of_surjective hF_surj]
      exact isConnected_univ.image F hF_cont.continuousOn
    have : PreconnectedSpace X := ⟨hconn.isPreconnected⟩
    have : Nonempty X := ⟨hconn.nonempty.some⟩
    exact ⟨this⟩
  have hF_closed : IsClosedMap F := hF_cont.isClosedMap
  have hF_quot : Topology.IsQuotientMap F := hF_closed.isQuotientMap hF_cont hF_surj
  have : LocallyConnectedSpace X := by
    have : LocallyConnectedSpace unitInterval := by
      rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
      intro t U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      refine ⟨Metric.ball t ε, hball, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
      refine IsPathConnected.isConnected ⟨t, Metric.mem_ball_self hε, fun y hy => ?_⟩
      refine ⟨⟨⟨fun s => ⟨(1 - s.1) * t.1 + s.1 * y.1, ?_⟩, ?_⟩, ?_, ?_⟩, fun s => ?_⟩
      · exact ⟨by nlinarith [s.2.1, s.2.2, t.2.1, y.2.1],
          by nlinarith [s.2.1, s.2.2, t.2.2, y.2.2]⟩
      · exact Continuous.subtype_mk (by fun_prop) _
      · ext; simp
      · ext; simp
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hy ⊢
        dsimp
        have hdiff : (1 - s.1) * t.1 + s.1 * y.1 - t.1 = s.1 * (y.1 - t.1) := by ring
        rw [hdiff, abs_mul, abs_of_nonneg s.2.1]
        nlinarith [s.2.2, abs_nonneg (y.1 - t.1)]
    rw [locallyConnectedSpace_iff_connectedComponentIn_open]
    intro U hU x _
    rw [← hF_quot.isOpen_preimage, isOpen_iff_mem_nhds]
    intro t ht
    have htU : t ∈ F ⁻¹' U := (connectedComponentIn_subset U x) ht
    have hcomp_open : IsOpen (connectedComponentIn (F ⁻¹' U) t) :=
      (hU.preimage hF_cont).connectedComponentIn
    refine mem_of_superset (hcomp_open.mem_nhds (mem_connectedComponentIn htU)) ?_
    intro s hs
    have him_conn : IsPreconnected (F '' connectedComponentIn (F ⁻¹' U) t) :=
      isPreconnected_connectedComponentIn.image F hF_cont.continuousOn
    have him_sub : F '' connectedComponentIn (F ⁻¹' U) t ⊆ U := by
      rintro y ⟨w, hw, rfl⟩
      exact connectedComponentIn_subset (F ⁻¹' U) t hw
    have hFt_mem : F t ∈ F '' connectedComponentIn (F ⁻¹' U) t :=
      ⟨t, mem_connectedComponentIn htU, rfl⟩
    have hFs_mem : F s ∈ F '' connectedComponentIn (F ⁻¹' U) t := ⟨s, hs, rfl⟩
    exact (connectedComponentIn_eq ht) ▸
      (him_conn.subset_connectedComponentIn hFt_mem him_sub) hFs_mem
  have : SecondCountableTopology X := by
    obtain ⟨ℬ, hℬ_ct, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis unitInterval
    let ℱ : Set (Set unitInterval) := {W | ∃ s : Finset ℬ, W = ⋃ B ∈ s, (B : Set unitInterval)}
    have hℱ_ct : ℱ.Countable := by
      have : Countable ℬ := hℬ_ct.to_subtype
      refine (Set.countable_range (fun s : Finset ℬ => ⋃ B ∈ s, (B : Set unitInterval))).mono ?_
      rintro W ⟨s, rfl⟩
      exact ⟨s, rfl⟩
    let ℬ_X : Set (Set X) := (fun W : Set unitInterval => (F '' Wᶜ)ᶜ) '' ℱ
    have hℬ_X_ct : ℬ_X.Countable := hℱ_ct.image _
    have hℬ_X_basis : TopologicalSpace.IsTopologicalBasis ℬ_X := by
      refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro V ⟨W, ⟨s, rfl⟩, rfl⟩
        have hW_open : IsOpen (⋃ B ∈ s, (B : Set unitInterval)) :=
          isOpen_biUnion fun B _ => hℬ_basis.isOpen B.2
        exact (hF_closed _ hW_open.isClosed_compl).isOpen_compl
      · intro x U hxU hU
        have hfib_compact : IsCompact (F ⁻¹' {x}) :=
          (isClosed_singleton.preimage hF_cont).isCompact
        have hfib_sub : F ⁻¹' {x} ⊆ F ⁻¹' U := fun t ht => by
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at ht
          show F t ∈ U
          rw [ht]
          exact hxU
        have hcov : ∀ t ∈ F ⁻¹' {x}, ∃ B ∈ ℬ, t ∈ B ∧ B ⊆ F ⁻¹' U := fun t ht =>
          hℬ_basis.mem_nhds_iff.mp ((hU.preimage hF_cont).mem_nhds (hfib_sub ht))
        choose B hB_mem htB hB_sub using hcov
        have hopen_cov : F ⁻¹' {x} ⊆ ⋃ t : F ⁻¹' {x}, B t.1 t.2 := fun t ht =>
          Set.mem_iUnion.mpr ⟨⟨t, ht⟩, htB t ht⟩
        obtain ⟨s, hs⟩ := hfib_compact.elim_finite_subcover (fun t : F ⁻¹' {x} => B t.1 t.2)
          (fun t => hℬ_basis.isOpen (hB_mem t.1 t.2)) hopen_cov
        let s' : Finset ℬ := s.image fun t => ⟨B t.1 t.2, hB_mem t.1 t.2⟩
        let W : Set unitInterval := ⋃ B' ∈ s', (B' : Set unitInterval)
        have hW_mem : W ∈ ℱ := ⟨s', rfl⟩
        have hfib_W : F ⁻¹' {x} ⊆ W := fun t ht => by
          obtain ⟨u, hus, htu⟩ := Set.mem_iUnion₂.mp (hs ht)
          exact Set.mem_iUnion₂.mpr ⟨⟨B u.1 u.2, hB_mem u.1 u.2⟩, Finset.mem_image_of_mem _ hus, htu⟩
        have hW_sub : W ⊆ F ⁻¹' U := fun t ht => by
          obtain ⟨B', hB's, htB'⟩ := Set.mem_iUnion₂.mp ht
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hB's
          exact hB_sub u.1 u.2 htB'
        refine ⟨(F '' Wᶜ)ᶜ, ⟨W, hW_mem, rfl⟩, ?_, ?_⟩
        · simp only [Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
          intro t ht_notW hFx
          exact ht_notW (hfib_W hFx)
        · intro y hy
          obtain ⟨t, rfl⟩ := hF_surj y
          have htW : t ∈ W := by
            by_contra ht_notW
            exact hy ⟨t, ht_notW, rfl⟩
          exact hW_sub htW
    exact ⟨⟨ℬ_X, hℬ_X_ct, hℬ_X_basis.eq_generateFrom⟩⟩
  have : TopologicalSpace.MetrizableSpace X := TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end Converse

end

end HahnMazurkiewicz
