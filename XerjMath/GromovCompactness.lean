module

public import Mathlib

/-!
# Gromov's Compactness Theorem (`Q5610188`)

This file formalizes the Gromov-Hausdorff distance `ghDist` between nonempty bounded
pseudometric spaces (via correspondences and distortions) and proves **Gromov's precompactness
theorem**: any sequence of nonempty compact metric spaces `(X_n, d_n)` with uniformly
bounded diameters and uniformly bounded `ε`-covering numbers has a subsequence converging
in Gromov-Hausdorff distance to a nonempty compact metric space `(X, d)`.

## Main Results

1. `GromovCompactness.IsCorrespondence`, `GromovCompactness.ghDist`:
   Correspondences and the Gromov-Hausdorff distance `ghDist X Y = (1/2) * inf {r | ...}`.
2. `GromovCompactness.ghDist_nonneg`, `GromovCompactness.ghDist_symm`,
   `GromovCompactness.ghDist_triangle`:
   Basic pseudometric properties of `ghDist`.
3. `GromovCompactness.gromov_compactness`:
   Gromov's precompactness theorem for uniformly totally bounded sequences of compact
   metric spaces.
-/

public section

namespace GromovCompactness

open Filter Topology

/-! ### 1. Correspondences and Gromov-Hausdorff Distance -/

/-- A relation `R : X → Y → Prop` is a correspondence if it is total on both sides. -/
def IsCorrespondence {X Y : Type*} (R : X → Y → Prop) : Prop :=
  (∀ x : X, ∃ y : Y, R x y) ∧ (∀ y : Y, ∃ x : X, R x y)

/-- The set of upper bounds on the distortion of a correspondence between `X` and `Y`. -/
def ghDistBounds (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∃ R : X → Y → Prop, IsCorrespondence R ∧
    ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y, R x₁ y₁ → R x₂ y₂ → |dist x₁ x₂ - dist y₁ y₂| ≤ r}

/-- The Gromov-Hausdorff distance `d_GH(X, Y)` defined as `(1 / 2)` times the infimum of
distortions over all correspondences `R : X → Y → Prop`. -/
noncomputable def ghDist (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] : ℝ :=
  (1 / 2 : ℝ) * sInf (ghDistBounds X Y)

lemma ghDist_nonneg (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    0 ≤ ghDist X Y := by
  unfold ghDist
  refine mul_nonneg (by positivity) ?_
  exact Real.sInf_nonneg fun r hr => hr.1

lemma ghDist_le_of_correspondence {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {R : X → Y → Prop} (hR : IsCorrespondence R) {ε : ℝ} (hε : 0 ≤ ε)
    (h_dist : ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y, R x₁ y₁ → R x₂ y₂ → |dist x₁ x₂ - dist y₁ y₂| ≤ 2 * ε) :
    ghDist X Y ≤ ε := by
  unfold ghDist
  have h_mem : 2 * ε ∈ ghDistBounds X Y := ⟨by positivity, R, hR, h_dist⟩
  have h_bdd : BddBelow (ghDistBounds X Y) := ⟨0, fun r hr => hr.1⟩
  have h_inf : sInf (ghDistBounds X Y) ≤ 2 * ε := csInf_le h_bdd h_mem
  linarith

lemma ghDist_symm (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ghDist X Y = ghDist Y X := by
  unfold ghDist
  congr 1
  have h_eq : ghDistBounds X Y = ghDistBounds Y X := by
    ext r
    simp only [ghDistBounds, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hr, R, ⟨h1, h2⟩, hdist⟩
      refine ⟨hr, fun y x => R x y, ⟨h2, h1⟩, fun y₁ y₂ x₁ x₂ hy₁ hy₂ => ?_⟩
      rw [abs_sub_comm]
      exact hdist x₁ x₂ y₁ y₂ hy₁ hy₂
    · rintro ⟨hr, R, ⟨h1, h2⟩, hdist⟩
      refine ⟨hr, fun x y => R y x, ⟨h2, h1⟩, fun x₁ x₂ y₁ y₂ hx₁ hx₂ => ?_⟩
      rw [abs_sub_comm]
      exact hdist y₁ y₂ x₁ x₂ hx₁ hx₂
  rw [h_eq]

lemma ghDist_triangle (X Y Z : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] (hXY : (ghDistBounds X Y).Nonempty)
    (hYZ : (ghDistBounds Y Z).Nonempty) :
    ghDist X Z ≤ ghDist X Y + ghDist Y Z := by
  have h_bdd_XY : BddBelow (ghDistBounds X Y) := ⟨0, fun r hr => hr.1⟩
  have h_bdd_YZ : BddBelow (ghDistBounds Y Z) := ⟨0, fun r hr => hr.1⟩
  have h_le : ∀ r₁ ∈ ghDistBounds X Y, ∀ r₂ ∈ ghDistBounds Y Z,
      ghDist X Z ≤ (1 / 2 : ℝ) * (r₁ + r₂) := by
    rintro r₁ ⟨hr₁, R₁, ⟨h1L, h1R⟩, hd₁⟩ r₂ ⟨hr₂, R₂, ⟨h2L, h2R⟩, hd₂⟩
    let R : X → Z → Prop := fun x z => ∃ y : Y, R₁ x y ∧ R₂ y z
    have hR : IsCorrespondence R := by
      refine ⟨fun x => ?_, fun z => ?_⟩
      · obtain ⟨y, hy⟩ := h1L x; obtain ⟨z, hz⟩ := h2L y; exact ⟨z, y, hy, hz⟩
      · obtain ⟨y, hy⟩ := h2R z; obtain ⟨x, hx⟩ := h1R y; exact ⟨x, y, hx, hy⟩
    refine ghDist_le_of_correspondence hR (by positivity) ?_
    intro x₁ x₂ z₁ z₂ ⟨y₁, hx₁, hy₁⟩ ⟨y₂, hx₂, hy₂⟩
    have h1 := hd₁ x₁ x₂ y₁ y₂ hx₁ hx₂
    have h2 := hd₂ y₁ y₂ z₁ z₂ hy₁ hy₂
    have h_tri : |dist x₁ x₂ - dist z₁ z₂| ≤
        |dist x₁ x₂ - dist y₁ y₂| + |dist y₁ y₂ - dist z₁ z₂| := by
      have := abs_add_le (dist x₁ x₂ - dist y₁ y₂) (dist y₁ y₂ - dist z₁ z₂)
      simpa using this
    linarith
  have h1 : ∀ r₁ ∈ ghDistBounds X Y,
      sInf (ghDistBounds X Z) - r₁ ≤ sInf (ghDistBounds Y Z) := by
    intro r₁ hr₁
    refine le_csInf hYZ fun r₂ hr₂ => ?_
    have h_le' := h_le r₁ hr₁ r₂ hr₂
    unfold ghDist at h_le'
    linarith
  have h_inf : sInf (ghDistBounds X Z) ≤ sInf (ghDistBounds X Y) + sInf (ghDistBounds Y Z) := by
    have h2 : sInf (ghDistBounds X Z) - sInf (ghDistBounds Y Z) ≤ sInf (ghDistBounds X Y) := by
      refine le_csInf hXY fun r₁ hr₁ => ?_
      linarith [h1 r₁ hr₁]
    linarith
  unfold ghDist
  linarith

/-! ### 2. Pseudometric Quotient & Completion Helpers -/

/-- A pre-pseudometric structure on a countable index type `A` obtained as a pointwise
limit of distances in compact metric spaces. -/
private structure LimitMetricData (A : Type*) where
  d : A → A → ℝ
  nonneg : ∀ a b, 0 ≤ d a b
  self : ∀ a, d a a = 0
  symm : ∀ a b, d a b = d b a
  tri : ∀ a b c, d a c ≤ d a b + d b c

@[instance_reducible]
private def limitPseudoMetric (A : Type*) (L : LimitMetricData A) : PseudoMetricSpace A where
  dist := L.d
  dist_self := L.self
  dist_comm := L.symm
  dist_triangle := L.tri
  edist_dist a b := by simp [ENNReal.ofReal_eq_coe_nnreal (L.nonneg a b)]

/-! ### 3. Gromov's Precompactness Theorem -/

set_option linter.style.haveILetI false in
/-- **Gromov's compactness theorem**: Any sequence `(X_n)` of nonempty compact metric spaces
with uniformly bounded diameters (`∀ n x y, dist x y ≤ D`) and uniformly bounded
`(1 / (k + 1))`-covering numbers (`∀ k, ∃ M_k > 0, ∀ n, ∃ p : Fin M_k → X_n, ∀ x, ∃ i, dist x (p i) ≤ 1 / (k + 1)`)
admits a strictly increasing subsequence `(sub m)` and a nonempty compact metric space `(X, d)`
such that `ghDist (X (sub m)) X → 0` as `m → ∞`. -/
theorem gromov_compactness
    (X : ℕ → Type*) [∀ n, MetricSpace (X n)]
    (_h_ne : ∀ n, Nonempty (X n))
    (_h_cpt : ∀ n, CompactSpace (X n))
    (D : ℝ) (_hD_nonneg : 0 ≤ D)
    (h_diam : ∀ n (x y : X n), dist x y ≤ D)
    (M : ℕ → ℕ) (hM_pos : ∀ k, 0 < M k)
    (h_cov : ∀ k n, ∃ p : Fin (M k) → X n, ∀ x : X n, ∃ i : Fin (M k), dist x (p i) ≤ 1 / ((k : ℝ) + 1)) :
    ∃ (sub : ℕ → ℕ), StrictMono sub ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y),
        Tendsto (fun m => ghDist (X (sub m)) Y) atTop (𝓝 0) := by
  classical
  -- Choose the `(1 / (k + 1))`-nets `p n k : Fin (M k) → X n` for each `k, n`.
  choose p hp using fun k n => h_cov k n
  let A := Σ k : ℕ, Fin (M k)
  let φ : ∀ n : ℕ, A → X n := fun n ⟨k, i⟩ => p k n i
  -- Package the pairwise distances `n ↦ (a, b) ↦ dist (φ n a) (φ n b)` into `A × A → Set.Icc 0 D`.
  let seq : ℕ → (A × A → Set.Icc (0 : ℝ) D) := fun n ⟨a, b⟩ =>
    ⟨dist (φ n a) (φ n b), ⟨dist_nonneg, h_diam n _ _⟩⟩
  have h_seq_cpt : IsCompact (Set.univ : Set (A × A → Set.Icc (0 : ℝ) D)) := isCompact_univ
  -- `A × A` is countable, so `A × A → Set.Icc 0 D` is first-countable and compact, hence sequentially compact.
  obtain ⟨d_lim, _, sub, h_sub_mono, h_tend⟩ :=
    h_seq_cpt.isSeqCompact (fun n => Set.mem_univ (seq n))
  -- Extract the limit distance function `d_∞ : A → A → ℝ`.
  let d_inf : A → A → ℝ := fun a b => (d_lim (a, b) : ℝ)
  have h_tend_pt : ∀ a b : A,
      Tendsto (fun m => dist (φ (sub m) a) (φ (sub m) b)) atTop (𝓝 (d_inf a b)) := by
    intro a b
    have h_ev := (continuous_apply (a, b)).continuousAt.tendsto.comp h_tend
    exact continuous_subtypeVal.continuousAt.tendsto.comp h_ev
  have hd_nonneg : ∀ a b, 0 ≤ d_inf a b := fun a b => (d_lim (a, b)).2.1
  have hd_self : ∀ a, d_inf a a = 0 := fun a => by
    have h0 : (fun m => dist (φ (sub m) a) (φ (sub m) a)) = fun _ => 0 := by
      ext m; exact dist_self _
    have ht := h_tend_pt a a
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hd_symm : ∀ a b, d_inf a b = d_inf b a := fun a b => by
    have h_eq : (fun m => dist (φ (sub m) a) (φ (sub m) b)) =
        fun m => dist (φ (sub m) b) (φ (sub m) a) := by
      ext m; exact dist_comm _ _
    have ht1 := h_tend_pt a b
    have ht2 := h_tend_pt b a
    rw [h_eq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hd_tri : ∀ a b c, d_inf a c ≤ d_inf a b + d_inf b c := fun a b c => by
    have h_le : ∀ m, dist (φ (sub m) a) (φ (sub m) c) ≤
        dist (φ (sub m) a) (φ (sub m) b) + dist (φ (sub m) b) (φ (sub m) c) :=
      fun m => dist_triangle _ _ _
    exact le_of_tendsto_of_tendsto' (h_tend_pt a c) ((h_tend_pt a b).add (h_tend_pt b c)) h_le
  -- Equip `A` with `PseudoMetricSpace` and take its metric completion `UniformSpace.Completion A`.
  letI : PseudoMetricSpace A := limitPseudoMetric A ⟨d_inf, hd_nonneg, hd_self, hd_symm, hd_tri⟩
  let embed : A → UniformSpace.Completion A := fun a => (a : UniformSpace.Completion A)
  have h_embed_dist : ∀ a b : A, dist (embed a) (embed b) = d_inf a b := fun a b => by
    dsimp [embed]
    rw [UniformSpace.Completion.dist_eq]
    rfl
  -- Show `UniformSpace.Completion A` is totally bounded:
  -- for every `r > 0`, choose `k` with `1 / (k + 1) < r / 2`;
  -- then `{embed ⟨k, i⟩ | i : Fin (M k)}` is an `r`-net!
  have h_net_A : ∀ k : ℕ, ∀ a : A, ∃ i : Fin (M k), d_inf a ⟨k, i⟩ ≤ 1 / ((k : ℝ) + 1) := by
    intro k a
    -- For each `m`, there is `i_m : Fin (M k)` with `dist (φ (sub m) a) (φ (sub m) ⟨k, i_m⟩) ≤ 1/(k+1)`.
    have h_ex_m : ∀ m : ℕ, ∃ i : Fin (M k),
        dist (φ (sub m) a) (φ (sub m) ⟨k, i⟩) ≤ 1 / ((k : ℝ) + 1) :=
      fun m => hp k (sub m) (φ (sub m) a)
    choose idx h_idx using h_ex_m
    -- By pigeonhole on `Fin (M k)`, some `i` occurs infinitely often.
    obtain ⟨i, hi_inf⟩ := Finite.exists_infinite_fiber idx
    have hi_freq : ∃ᶠ m in atTop, idx m = i := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨m, hm_mem, hm_ge⟩ := (Set.infinite_coe_iff.mp hi_inf).exists_gt N
      exact ⟨m, hm_ge.le, hm_mem⟩
    have h_le_freq : ∃ᶠ m in atTop,
        dist (φ (sub m) a) (φ (sub m) ⟨k, i⟩) ≤ 1 / ((k : ℝ) + 1) :=
      hi_freq.mono fun m hm => by rw [← hm]; exact h_idx m
    exact ⟨i, le_of_tendsto_of_frequently (h_tend_pt a ⟨k, i⟩) h_le_freq⟩
  have hY_tot : TotallyBounded (Set.univ : Set (UniformSpace.Completion A)) := by
    rw [Metric.totallyBounded_iff]
    intro r hr
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by linarith : 0 < r / 2)
    let S : Finset (UniformSpace.Completion A) :=
      Finset.univ.image (fun i : Fin (M k) => embed ⟨k, i⟩)
    refine ⟨S, Finset.finite_toSet S, fun y _ => ?_⟩
    have h_dense : DenseRange embed := UniformSpace.Completion.denseRange_coe
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (h_dense.closure_eq ▸ Set.mem_univ y) (r / 2) (by positivity)
    obtain ⟨i, hi⟩ := h_net_A k a
    refine Set.mem_iUnion₂.mpr ⟨embed ⟨k, i⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩
    rw [Metric.mem_ball]
    calc dist y (embed ⟨k, i⟩) ≤ dist y (embed a) + dist (embed a) (embed ⟨k, i⟩) :=
          dist_triangle _ _ _
      _ < r / 2 + 1 / ((k : ℝ) + 1) := by
          rw [h_embed_dist]; exact add_lt_add_of_lt_of_le ha hi
      _ < r / 2 + r / 2 := add_lt_add_right hk (r / 2)
      _ = r := by ring
  have hY_cpt : CompactSpace (UniformSpace.Completion A) :=
    ⟨isCompact_iff_totallyBounded_isComplete.mpr ⟨hY_tot, isComplete_univ⟩⟩
  have hY_ne : Nonempty (UniformSpace.Completion A) :=
    ⟨embed ⟨0, ⟨0, hM_pos 0⟩⟩⟩
  refine ⟨sub, h_sub_mono, UniformSpace.Completion A,
    inferInstance, hY_cpt, hY_ne, ?_⟩
  -- Finally prove `Tendsto (fun m => ghDist (X (sub m)) Y) atTop (𝓝 0)`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 4)
  -- Since `Fin (M k) × Fin (M k)` is finite, `dist (φ (sub m) ⟨k, i⟩) (φ (sub m) ⟨k, j⟩) → d_inf ⟨k, i⟩ ⟨k, j⟩` uniformly.
  have h_unif : ∀ i j : Fin (M k), ∃ N₀ : ℕ, ∀ m ≥ N₀,
      |dist (φ (sub m) ⟨k, i⟩) (φ (sub m) ⟨k, j⟩) - d_inf ⟨k, i⟩ ⟨k, j⟩| < ε / 2 := by
    intro i j
    exact (Metric.tendsto_atTop.mp (h_tend_pt ⟨k, i⟩ ⟨k, j⟩)) (ε / 2) (by positivity)
  choose N_ij hN_ij using h_unif
  let N₀ : ℕ := (Finset.univ : Finset (Fin (M k) × Fin (M k))).sup (fun p => N_ij p.1 p.2)
  refine ⟨N₀, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ghDist_nonneg _ _)]
  -- Define the correspondence `R : X (sub m) → Completion A → Prop` via the net `⟨k, i⟩`.
  let R : X (sub m) → UniformSpace.Completion A → Prop := fun x y =>
    ∃ i : Fin (M k), dist x (φ (sub m) ⟨k, i⟩) ≤ 1 / ((k : ℝ) + 1) ∧
      dist y (embed ⟨k, i⟩) ≤ ε / 4
  have hR : IsCorrespondence R := by
    refine ⟨fun x => ?_, fun y => ?_⟩
    · obtain ⟨i, hi⟩ := hp k (sub m) x
      exact ⟨embed ⟨k, i⟩, i, hi, by rw [dist_self]; positivity⟩
    · have h_dense : DenseRange embed := UniformSpace.Completion.denseRange_coe
      have h_gap : 0 < ε / 4 - 1 / ((k : ℝ) + 1) := sub_pos.mpr hk
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (h_dense.closure_eq ▸ Set.mem_univ y) _ h_gap
      obtain ⟨i, hi⟩ := h_net_A k a
      have hyi : dist y (embed ⟨k, i⟩) ≤ ε / 4 := by
        calc dist y (embed ⟨k, i⟩) ≤ dist y (embed a) + dist (embed a) (embed ⟨k, i⟩) :=
              dist_triangle _ _ _
          _ ≤ (ε / 4 - 1 / ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1) := by
              rw [h_embed_dist]; exact add_le_add ha.le hi
          _ = ε / 4 := by ring
      exact ⟨φ (sub m) ⟨k, i⟩, i, by rw [dist_self]; positivity, hyi⟩
  have h_gh_le : ghDist (X (sub m)) (UniformSpace.Completion A) ≤ 3 * ε / 4 := by
    refine ghDist_le_of_correspondence hR (by positivity) ?_
    rintro x₁ x₂ y₁ y₂ ⟨i₁, hx₁, hy₁⟩ ⟨i₂, hx₂, hy₂⟩
    have hm_ij : N_ij i₁ i₂ ≤ m :=
      le_trans (Finset.le_sup (f := fun p : Fin (M k) × Fin (M k) => N_ij p.1 p.2)
        (Finset.mem_univ (i₁, i₂))) hm
    have h_mid : |dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩) - d_inf ⟨k, i₁⟩ ⟨k, i₂⟩| < ε / 2 := by
      simpa [Real.dist_eq] using hN_ij i₁ i₂ m hm_ij
    have h_x_bnd : |dist x₁ x₂ - dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩)| ≤
        2 * (1 / ((k : ℝ) + 1)) := by
      have h1 : dist x₁ x₂ ≤ dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩) +
          2 * (1 / ((k : ℝ) + 1)) := by
        calc dist x₁ x₂ ≤ dist x₁ (φ (sub m) ⟨k, i₁⟩) + dist (φ (sub m) ⟨k, i₁⟩) x₂ :=
              dist_triangle _ _ _
          _ ≤ dist x₁ (φ (sub m) ⟨k, i₁⟩) +
              (dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩) + dist (φ (sub m) ⟨k, i₂⟩) x₂) :=
              add_le_add le_rfl (dist_triangle _ _ _)
          _ ≤ 1 / ((k : ℝ) + 1) +
              (dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩) + 1 / ((k : ℝ) + 1)) := by
              rw [dist_comm (φ (sub m) ⟨k, i₂⟩) x₂]; linarith
          _ = dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩) + 2 * (1 / ((k : ℝ) + 1)) := by ring
      have h2 : dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩) ≤ dist x₁ x₂ +
          2 * (1 / ((k : ℝ) + 1)) := by
        calc dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩)
            ≤ dist (φ (sub m) ⟨k, i₁⟩) x₁ + dist x₁ (φ (sub m) ⟨k, i₂⟩) := dist_triangle _ _ _
          _ ≤ dist (φ (sub m) ⟨k, i₁⟩) x₁ + (dist x₁ x₂ + dist x₂ (φ (sub m) ⟨k, i₂⟩)) :=
              add_le_add le_rfl (dist_triangle _ _ _)
          _ ≤ 1 / ((k : ℝ) + 1) + (dist x₁ x₂ + 1 / ((k : ℝ) + 1)) := by
              rw [dist_comm (φ (sub m) ⟨k, i₁⟩) x₁]; linarith
          _ = dist x₁ x₂ + 2 * (1 / ((k : ℝ) + 1)) := by ring
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have h_y_bnd : |d_inf ⟨k, i₁⟩ ⟨k, i₂⟩ - dist y₁ y₂| ≤ 2 * (ε / 4) := by
      rw [← h_embed_dist ⟨k, i₁⟩ ⟨k, i₂⟩]
      have h1 : dist (embed ⟨k, i₁⟩) (embed ⟨k, i₂⟩) ≤ dist y₁ y₂ + 2 * (ε / 4) := by
        calc dist (embed ⟨k, i₁⟩) (embed ⟨k, i₂⟩)
            ≤ dist (embed ⟨k, i₁⟩) y₁ + dist y₁ (embed ⟨k, i₂⟩) := dist_triangle _ _ _
          _ ≤ dist (embed ⟨k, i₁⟩) y₁ + (dist y₁ y₂ + dist y₂ (embed ⟨k, i₂⟩)) :=
              add_le_add le_rfl (dist_triangle _ _ _)
          _ ≤ ε / 4 + (dist y₁ y₂ + ε / 4) := by
              rw [dist_comm (embed ⟨k, i₁⟩) y₁]; linarith
          _ = dist y₁ y₂ + 2 * (ε / 4) := by ring
      have h2 : dist y₁ y₂ ≤ dist (embed ⟨k, i₁⟩) (embed ⟨k, i₂⟩) + 2 * (ε / 4) := by
        calc dist y₁ y₂ ≤ dist y₁ (embed ⟨k, i₁⟩) + dist (embed ⟨k, i₁⟩) y₂ := dist_triangle _ _ _
          _ ≤ dist y₁ (embed ⟨k, i₁⟩) +
              (dist (embed ⟨k, i₁⟩) (embed ⟨k, i₂⟩) + dist (embed ⟨k, i₂⟩) y₂) :=
              add_le_add le_rfl (dist_triangle _ _ _)
          _ ≤ ε / 4 + (dist (embed ⟨k, i₁⟩) (embed ⟨k, i₂⟩) + ε / 4) := by
              rw [dist_comm (embed ⟨k, i₂⟩) y₂]; linarith
          _ = dist (embed ⟨k, i₁⟩) (embed ⟨k, i₂⟩) + 2 * (ε / 4) := by ring
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have h_tri : |dist x₁ x₂ - dist y₁ y₂| ≤
        |dist x₁ x₂ - dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩)| +
        |dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩) - d_inf ⟨k, i₁⟩ ⟨k, i₂⟩| +
        |d_inf ⟨k, i₁⟩ ⟨k, i₂⟩ - dist y₁ y₂| := by
      have h1 := abs_add_le (dist x₁ x₂ - dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩))
        (dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩) - dist y₁ y₂)
      have h2 := abs_add_le (dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩) - d_inf ⟨k, i₁⟩ ⟨k, i₂⟩)
        (d_inf ⟨k, i₁⟩ ⟨k, i₂⟩ - dist y₁ y₂)
      have heq1 : (dist x₁ x₂ - dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩)) +
          (dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩) - dist y₁ y₂) = dist x₁ x₂ - dist y₁ y₂ := by
        ring
      have heq2 : (dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩) - d_inf ⟨k, i₁⟩ ⟨k, i₂⟩) +
          (d_inf ⟨k, i₁⟩ ⟨k, i₂⟩ - dist y₁ y₂) =
          dist (φ (sub m) ⟨k, i₁⟩) (φ (sub m) ⟨k, i₂⟩) - dist y₁ y₂ := by ring
      rw [heq1] at h1
      rw [heq2] at h2
      linarith
    linarith
  linarith

end GromovCompactness

end
