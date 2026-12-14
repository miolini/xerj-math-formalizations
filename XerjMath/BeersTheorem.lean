module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Data.List.TFAE

/-!
# Beer's Theorem (Characterization of Atsuji / UC Metric Spaces)

This file formalizes **Beer's theorem**, characterizing Atsuji (UC) metric spaces `(X, d)` via
four equivalent conditions (`beers_theorem_tfae`):
1. Every continuous function `f : X → ℝ` is uniformly continuous.
2. Every two disjoint nonempty closed sets `A, B ⊆ X` are positively separated:
   `0 < sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = dist a b}`.
3. Every pair of sequences `(x_n), (y_n)` in `X` with `x_n ≠ y_n` and `dist (x_n) (y_n) → 0`
   has a convergent subsequence.
4. Every open cover of `X` has a Lebesgue number `δ > 0`.

We also deduce `beers_theorem_indexed_cover` for arbitrary indexed open covers `U : ι → Set X`.
-/

public section

namespace BeersTheorem

open Set Filter Metric

section

variable {X : Type*} [MetricSpace X]

private lemma beers_1_imp_2
    (h1 : ∀ f : X → ℝ, Continuous f → UniformContinuous f) :
    ∀ A B : Set X, IsClosed A → IsClosed B → A.Nonempty → B.Nonempty → Disjoint A B →
      0 < sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = dist a b} := by
  intro A B hA hB hAne hBne hdisj
  let f : X → ℝ := fun x => infDist x A / (infDist x A + infDist x B)
  have hden_pos : ∀ x : X, 0 < infDist x A + infDist x B := by
    intro x
    have hA0 : 0 ≤ infDist x A := infDist_nonneg
    have hB0 : 0 ≤ infDist x B := infDist_nonneg
    by_contra hle
    push Not at hle
    have hsum0 : infDist x A + infDist x B = 0 := le_antisymm hle (add_nonneg hA0 hB0)
    have hAx : infDist x A = 0 := by linarith
    have hBx : infDist x B = 0 := by linarith
    have hxA : x ∈ A := (hA.mem_iff_infDist_zero hAne).mpr hAx
    have hxB : x ∈ B := (hB.mem_iff_infDist_zero hBne).mpr hBx
    exact hdisj.le_bot ⟨hxA, hxB⟩
  have hf_cont : Continuous f := by
    refine continuous_infDist_pt A |>.div ?_ (fun x => (hden_pos x).ne')
    exact (continuous_infDist_pt A).add (continuous_infDist_pt B)
  have hf_uc : UniformContinuous f := h1 f hf_cont
  rw [Metric.uniformContinuous_iff] at hf_uc
  obtain ⟨δ, hδ, hδ_uc⟩ := hf_uc (1 / 2) (by norm_num)
  have h_sep : ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b := by
    intro a ha b hb
    by_contra hlt
    push Not at hlt
    have h_diff := hδ_uc hlt
    have ha_inf : infDist a A = 0 := infDist_zero_of_mem ha
    have hb_inf : infDist b B = 0 := infDist_zero_of_mem hb
    have hfa : f a = 0 := by simp [f, ha_inf]
    have hfb : f b = 1 := by
      dsimp only [f]
      rw [hb_inf, add_zero]
      have hpos : 0 < infDist b A := by simpa [hb_inf] using hden_pos b
      exact div_self hpos.ne'
    rw [hfa, hfb, Real.dist_eq] at h_diff
    norm_num at h_diff
  refine lt_of_lt_of_le hδ (le_csInf ?_ ?_)
  · obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb⟩ := hBne
    exact ⟨dist a b, ⟨a, ha, b, hb, rfl⟩⟩
  · rintro d ⟨a, ha, b, hb, rfl⟩
    exact h_sep a ha b hb

private lemma isClosed_of_ball_inter_finite {A : Set X}
    (hfin : ∀ z : X, ∃ r > 0, (ball z r ∩ A).Finite) : IsClosed A := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  obtain ⟨r, hr, h_inter_fin⟩ := hfin z
  have h_diff_fin : (ball z r ∩ A).Finite := h_inter_fin
  let S : Finset X := h_diff_fin.toFinset
  by_cases hS : S.Nonempty
  · let r' := min r (S.inf' hS (fun a => dist z a))
    have hr' : 0 < r' := by
      refine lt_min hr ?_
      rw [Finset.lt_inf'_iff]
      intro a ha
      have ha_mem : a ∈ ball z r ∩ A := h_diff_fin.mem_toFinset.mp ha
      exact dist_pos.mpr (fun heq => hz (heq ▸ ha_mem.2))
    refine ⟨r', hr', fun w hw => ?_⟩
    intro hwA
    have hw_ball : w ∈ ball z r := by
      rw [mem_ball] at hw ⊢
      exact lt_of_lt_of_le hw (min_le_left _ _)
    have hwS : w ∈ S := h_diff_fin.mem_toFinset.mpr ⟨hw_ball, hwA⟩
    have h_le : S.inf' hS (fun a => dist z a) ≤ dist z w := Finset.inf'_le _ hwS
    have h_lt : dist w z < S.inf' hS (fun a => dist z a) :=
      lt_of_lt_of_le hw (min_le_right _ _)
    rw [dist_comm] at h_lt
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨r, hr, fun w hw hwA => ?_⟩
    have hwS : w ∈ S := h_diff_fin.mem_toFinset.mpr ⟨hw, hwA⟩
    rw [hS] at hwS
    exact Finset.notMem_empty _ hwS

private lemma beers_2_imp_3
    (h2 : ∀ A B : Set X, IsClosed A → IsClosed B → A.Nonempty → B.Nonempty → Disjoint A B →
      0 < sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = dist a b}) :
    ∀ x y : ℕ → X, (∀ n, x n ≠ y n) → Tendsto (fun n => dist (x n) (y n)) atTop (nhds 0) →
      ∃ z : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (nhds z) := by
  intro x y hne hdist0
  by_contra h_noconv
  have h_no_cluster : ∀ z : X, ∃ r > 0, {n : ℕ | dist (x n) z < r}.Finite := by
    intro z
    by_contra h_all_inf
    push Not at h_all_inf
    have h_step : ∀ k : ℕ, ∀ N : ℕ, ∃ n > N, dist (x n) z < 1 / ((k : ℝ) + 1) := by
      intro k N
      have h_inf := h_all_inf (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨n, hn_mem, hn_gt⟩ := h_inf.exists_gt N
      exact ⟨n, hn_gt, hn_mem⟩
    let φ : ℕ → ℕ := Nat.rec
      (Classical.choose (h_step 0 0))
      (fun k prev => Classical.choose (h_step (k + 1) prev))
    have hφ_strict : StrictMono φ := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      exact (Classical.choose_spec (h_step (k + 1) (φ k))).1
    have hφ_dist : ∀ k : ℕ, dist (x (φ k)) z < 1 / ((k : ℝ) + 1) := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (h_step 0 0)).2
      | succ k => exact (Classical.choose_spec (h_step (k + 1) (φ k))).2
    have h_tend : Tendsto (x ∘ φ) atTop (nhds z) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun k hk => ?_⟩
      have h1 : dist (x (φ k)) z < 1 / ((k : ℝ) + 1) := hφ_dist k
      have h2 : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at hN
        have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      exact h1.trans h2
    exact h_noconv ⟨z, φ, hφ_strict, h_tend⟩
  have h_fin_y_ball : ∀ z : X, ∃ r > 0, {n : ℕ | dist (y n) z < r}.Finite := by
    intro z
    obtain ⟨r, hr, hfin⟩ := h_no_cluster z
    rw [Metric.tendsto_atTop] at hdist0
    obtain ⟨N, hN⟩ := hdist0 (r / 2) (half_pos hr)
    refine ⟨r / 2, half_pos hr, ?_⟩
    have hsub : {n : ℕ | dist (y n) z < r / 2} ⊆
        (Set.Iio N) ∪ {n : ℕ | dist (x n) z < r} := by
      intro n hn
      by_cases hnN : n < N
      · exact Or.inl hnN
      · right
        have hxy : dist (x n) (y n) < r / 2 := by
          simpa [Real.dist_eq] using hN n (Nat.le_of_not_lt hnN)
        have hn' : dist (y n) z < r / 2 := hn
        exact lt_of_le_of_lt (dist_triangle (x n) (y n) z) (by linarith)
    exact ((Set.finite_Iio N).union hfin).subset hsub
  have h_fin_eq_x : ∀ z : X, {n : ℕ | x n = z}.Finite := by
    intro z
    obtain ⟨r, hr, hfin⟩ := h_no_cluster z
    exact hfin.subset (fun n hn => by
      change x n = z at hn
      change dist (x n) z < r
      rw [hn, dist_self]
      exact hr)
  have h_fin_eq_y : ∀ z : X, {n : ℕ | y n = z}.Finite := by
    intro z
    obtain ⟨r, hr, hfin⟩ := h_fin_y_ball z
    exact hfin.subset (fun n hn => by
      change y n = z at hn
      change dist (y n) z < r
      rw [hn, dist_self]
      exact hr)
  have h_avoid : ∀ (F : Finset X) (N : ℕ), ∃ n > N, x n ∉ F ∧ y n ∉ F := by
    intro F N
    have h_bad : ({n : ℕ | x n ∈ F} ∪ {n : ℕ | y n ∈ F}).Finite := by
      refine Set.Finite.union ?_ ?_
      · have : {n : ℕ | x n ∈ F} = ⋃ z ∈ F, {n : ℕ | x n = z} := by ext n; simp
        rw [this]
        exact F.finite_toSet.biUnion (fun z _ => h_fin_eq_x z)
      · have : {n : ℕ | y n ∈ F} = ⋃ z ∈ F, {n : ℕ | y n = z} := by ext n; simp
        rw [this]
        exact F.finite_toSet.biUnion (fun z _ => h_fin_eq_y z)
    obtain ⟨n, hn_mem, hn_gt⟩ := Infinite.exists_gt (Set.infinite_univ.sdiff h_bad) N
    rw [Set.mem_sdiff, mem_union, not_or] at hn_mem
    exact ⟨n, hn_gt, hn_mem.2.1, hn_mem.2.2⟩
  -- Build a strictly increasing subsequence `φ` such that `x (φ k)` and `y (φ k)` are
  -- pairwise disjoint.
  let Good (k : ℕ) (p : Fin k → ℕ) : Prop :=
    (∀ i j : Fin k, i < j → p i < p j) ∧ (∀ i j : Fin k, x (p i) ≠ y (p j))
  have h_zero : Good 0 Fin.elim0 := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have h_succ : ∀ k : ℕ, ∀ p : Fin k → ℕ, Good k p →
      ∃ n : ℕ, Good (k + 1) (Fin.snoc p n) := by
    intro k p hp
    classical
    let F : Finset X := Finset.univ.image (fun i => x (p i)) ∪ Finset.univ.image (fun i => y (p i))
    let N : ℕ := Finset.univ.sup p
    obtain ⟨n, hn_gt, hnx, hny⟩ := h_avoid F N
    refine ⟨n, ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_
      · intro j hij
        exact absurd hij (not_lt_of_ge (Fin.le_last j))
      · intro i'
        refine Fin.lastCases ?_ ?_
        · intro _
          simpa [Fin.snoc_castSucc, Fin.snoc_last] using
            lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i')) hn_gt
        · intro j' hij
          simpa [Fin.snoc_castSucc] using hp.1 i' j' (by simpa using hij)
    · refine Fin.lastCases ?_ ?_
      · refine Fin.lastCases ?_ ?_
        · simpa [Fin.snoc_last] using hne n
        · intro j' h
          rw [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact hnx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h.symm⟩))
      · intro i'
        refine Fin.lastCases ?_ ?_
        · intro h
          rw [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact hny (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h⟩))
        · intro j'
          simpa [Fin.snoc_castSucc] using hp.2 i' j'
  let pref : ∀ k : ℕ, {p : Fin k → ℕ // Good k p} := Nat.rec
    ⟨Fin.elim0, h_zero⟩
    (fun k prev =>
      let n := Classical.choose (h_succ k prev.1 prev.2)
      ⟨Fin.snoc prev.1 n, Classical.choose_spec (h_succ k prev.1 prev.2)⟩)
  have h_pref_cast : ∀ k : ℕ, ∀ i : Fin k, (pref (k + 1)).1 i.castSucc = (pref k).1 i := by
    intro k i
    dsimp only [pref]
    simp [Fin.snoc_castSucc]
  have h_pref_mono : ∀ {a b : ℕ} (ha : a ≤ b) (i : Fin a),
      (pref b).1 ⟨i.1, lt_of_lt_of_le i.2 ha⟩ = (pref a).1 i := by
    intro a b ha
    induction ha with
    | refl => intro i; rfl
    | @step m hm ih =>
      intro i
      have h1 : (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_succ_of_le hm)⟩ : Fin (m + 1)) =
          (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin m).castSucc := rfl
      rw [h1, h_pref_cast m]
      exact ih i
  let φ : ℕ → ℕ := fun k => (pref (k + 1)).1 (Fin.last k)
  have hφ_strict : StrictMono φ := by
    intro a b hab
    dsimp only [φ]
    have ha' : (pref (a + 1)).1 (Fin.last a) = (pref (b + 1)).1 ⟨a, by omega⟩ := by
      have := h_pref_mono (by omega : a + 1 ≤ b + 1) (Fin.last a)
      exact this.symm
    rw [ha']
    exact (pref (b + 1)).2.1 ⟨a, by omega⟩ (Fin.last b) (by simpa [Fin.lt_def] using hab)
  have hφ_disj : ∀ a b : ℕ, x (φ a) ≠ y (φ b) := by
    intro a b
    let m := max a b + 1
    have ha : (pref m).1 ⟨a, by omega⟩ = φ a := h_pref_mono (by omega : a + 1 ≤ m) (Fin.last a)
    have hb : (pref m).1 ⟨b, by omega⟩ = φ b := h_pref_mono (by omega : b + 1 ≤ m) (Fin.last b)
    rw [← ha, ← hb]
    exact (pref m).2.2 ⟨a, by omega⟩ ⟨b, by omega⟩
  let A : Set X := range (x ∘ φ)
  let B : Set X := range (y ∘ φ)
  have hA_closed : IsClosed A := by
    refine isClosed_of_ball_inter_finite fun z => ?_
    obtain ⟨r, hr, hfin⟩ := h_no_cluster z
    refine ⟨r, hr, ?_⟩
    have hsub : ball z r ∩ A ⊆ x '' {n : ℕ | dist (x n) z < r} := by
      rintro w ⟨hw_ball, k, rfl⟩
      exact ⟨φ k, hw_ball, rfl⟩
    exact (hfin.image x).subset hsub
  have hB_closed : IsClosed B := by
    refine isClosed_of_ball_inter_finite fun z => ?_
    obtain ⟨r, hr, hfin⟩ := h_fin_y_ball z
    refine ⟨r, hr, ?_⟩
    have hsub : ball z r ∩ B ⊆ y '' {n : ℕ | dist (y n) z < r} := by
      rintro w ⟨hw_ball, k, rfl⟩
      exact ⟨φ k, hw_ball, rfl⟩
    exact (hfin.image y).subset hsub
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_iff]
    rintro w ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    exact hφ_disj a b hb.symm
  have h_pos := h2 A B hA_closed hB_closed (range_nonempty _) (range_nonempty _) hAB_disj
  have h_le_dist : ∀ k : ℕ, sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = dist a b} ≤ dist (x (φ k)) (y (φ k)) := by
    intro k
    refine csInf_le ⟨0, ?_⟩ ⟨x (φ k), ⟨k, rfl⟩, y (φ k), ⟨k, rfl⟩, rfl⟩
    rintro d ⟨a, _, b, _, rfl⟩
    exact dist_nonneg
  have h_tend0 : Tendsto (fun k => dist (x (φ k)) (y (φ k))) atTop (nhds 0) :=
    hdist0.comp hφ_strict.tendsto_atTop
  have h_le0 : sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = dist a b} ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds h_tend0 (Eventually.of_forall h_le_dist)
  linarith

private lemma beers_3_imp_4
    (h3 : ∀ x y : ℕ → X, (∀ n, x n ≠ y n) → Tendsto (fun n => dist (x n) (y n)) atTop (nhds 0) →
      ∃ z : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (nhds z)) :
    ∀ U : Set (Set X), (∀ s ∈ U, IsOpen s) → ⋃₀ U = univ →
      ∃ δ > 0, ∀ x : X, ∃ s ∈ U, ball x δ ⊆ s := by
  intro U hU_open hU_cover
  by_contra h_noleb
  push Not at h_noleb
  have h_bad : ∀ n : ℕ, ∃ x : X, ∀ s ∈ U, ¬ (ball x (1 / ((n : ℝ) + 1)) ⊆ s) :=
    fun n => h_noleb (1 / ((n : ℝ) + 1)) (by positivity)
  choose x hx using h_bad
  have h_y : ∀ n : ℕ, ∃ y : X, x n ≠ y ∧ dist (x n) y < 1 / ((n : ℝ) + 1) := by
    intro n
    have hxn : x n ∈ ⋃₀ U := hU_cover.symm ▸ mem_univ (x n)
    obtain ⟨s, hsU, hxs⟩ := hxn
    have h_notsub := hx n s hsU
    rw [not_subset] at h_notsub
    obtain ⟨y, hy_ball, hy_nots⟩ := h_notsub
    refine ⟨y, fun heq => hy_nots (heq ▸ hxs), ?_⟩
    rw [dist_comm]
    exact hy_ball
  choose y hy_ne hy_dist using h_y
  have h_tend0 : Tendsto (fun n => dist (x n) (y n)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    have h1 : dist (x n) (y n) < 1 / ((n : ℝ) + 1) := hy_dist n
    have h2 : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hN
      have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact h1.trans h2
  obtain ⟨z, φ, hφ_strict, hφ_tend⟩ := h3 x y hy_ne h_tend0
  have hz : z ∈ ⋃₀ U := hU_cover.symm ▸ mem_univ z
  obtain ⟨s, hsU, hzs⟩ := hz
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp (hU_open s hsU) z hzs
  rw [Metric.tendsto_atTop] at hφ_tend
  obtain ⟨K₁, hK₁⟩ := hφ_tend (r / 2) (half_pos hr)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / r)
  let k := max K₁ K₂
  have h_dist_z : dist (x (φ k)) z < r / 2 := hK₁ k (le_max_left _ _)
  have h_rad : 1 / ((φ k : ℝ) + 1) < r / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hr] at hK₂
    have hk1 : (K₂ : ℝ) ≤ k := by exact_mod_cast le_max_right K₁ K₂
    have hk2 : (k : ℝ) ≤ φ k := by exact_mod_cast hφ_strict.id_le k
    nlinarith
  have h_sub : ball (x (φ k)) (1 / ((φ k : ℝ) + 1)) ⊆ s := by
    intro w hw
    apply hrs
    rw [mem_ball] at hw ⊢
    exact lt_of_le_of_lt (dist_triangle w (x (φ k)) z) (by linarith)
  exact hx (φ k) s hsU h_sub

private lemma beers_4_imp_1
    (h4 : ∀ U : Set (Set X), (∀ s ∈ U, IsOpen s) → ⋃₀ U = univ →
      ∃ δ > 0, ∀ x : X, ∃ s ∈ U, ball x δ ⊆ s) :
    ∀ f : X → ℝ, Continuous f → UniformContinuous f := by
  intro f hf
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have h_ball_f : ∀ z : X, ∃ r > 0, ∀ w ∈ ball z r, |f w - f z| < ε / 2 := by
    intro z
    have hcont := Metric.continuousAt_iff.mp (hf.continuousAt (x := z)) (ε / 2) (half_pos hε)
    obtain ⟨r, hr, hr_f⟩ := hcont
    exact ⟨r, hr, fun w hw => by simpa [Real.dist_eq] using hr_f hw⟩
  choose r hr_pos hr_f using h_ball_f
  let U : Set (Set X) := range (fun z : X => ball z (r z))
  have hU_open : ∀ s ∈ U, IsOpen s := by
    rintro s ⟨z, rfl⟩
    exact isOpen_ball
  have hU_cover : ⋃₀ U = univ := by
    ext x
    simp only [mem_sUnion, mem_univ, iff_true]
    exact ⟨ball x (r x), ⟨x, rfl⟩, mem_ball_self (hr_pos x)⟩
  obtain ⟨δ, hδ, hδ_leb⟩ := h4 U hU_open hU_cover
  refine ⟨δ, hδ, fun {x y} hxy => ?_⟩
  obtain ⟨s, ⟨z, rfl⟩, hsub⟩ := hδ_leb x
  have hx_mem : x ∈ ball z (r z) := hsub (mem_ball_self hδ)
  have hy_mem : y ∈ ball z (r z) := hsub (by rw [mem_ball, dist_comm]; exact hxy)
  have hfx := hr_f z x hx_mem
  have hfy := hr_f z y hy_mem
  rw [Real.dist_eq]
  have htri : |f x - f y| ≤ |f x - f z| + |f y - f z| := by
    calc |f x - f y| = |(f x - f z) - (f y - f z)| := by ring_nf
      _ ≤ |f x - f z| + |f y - f z| := abs_sub _ _
  linarith

/-- **Beer's Theorem** (TFAE characterization of Atsuji / UC metric spaces):
For any metric space `X`, the following four conditions are equivalent:
1. Every continuous function `f : X → ℝ` is uniformly continuous.
2. Every two disjoint nonempty closed sets `A, B ⊆ X` are positively separated.
3. Every pair of sequences `(x_n), (y_n)` with `x_n ≠ y_n` and `dist (x_n) (y_n) → 0`
   has a convergent subsequence.
4. Every open cover of `X` has a Lebesgue number `δ > 0`. -/
theorem beers_theorem_tfae (X : Type*) [MetricSpace X] :
    List.TFAE [
      ∀ f : X → ℝ, Continuous f → UniformContinuous f,
      ∀ A B : Set X, IsClosed A → IsClosed B → A.Nonempty → B.Nonempty → Disjoint A B →
        0 < sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = dist a b},
      ∀ x y : ℕ → X, (∀ n, x n ≠ y n) → Tendsto (fun n => dist (x n) (y n)) atTop (nhds 0) →
        ∃ z : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (nhds z),
      ∀ U : Set (Set X), (∀ s ∈ U, IsOpen s) → ⋃₀ U = univ →
        ∃ δ > 0, ∀ x : X, ∃ s ∈ U, ball x δ ⊆ s
    ] := by
  tfae_have 1 → 2 := beers_1_imp_2
  tfae_have 2 → 3 := beers_2_imp_3
  tfae_have 3 → 4 := beers_3_imp_4
  tfae_have 4 → 1 := beers_4_imp_1
  tfae_finish

/-- Corollary for arbitrary indexed open covers `U : ι → Set X`: if `X` is a UC metric space
(every continuous `f : X → ℝ` is uniformly continuous), then every indexed open cover of `X`
has a Lebesgue number `δ > 0`. -/
theorem beers_theorem_indexed_cover {X ι : Type*} [MetricSpace X]
    (huc : ∀ f : X → ℝ, Continuous f → UniformContinuous f)
    (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i)) (hU_cover : (⋃ i, U i) = univ) :
    ∃ δ > 0, ∀ x : X, ∃ i, ball x δ ⊆ U i := by
  have h4 := (beers_theorem_tfae X).out 1 4 |>.mp huc
  obtain ⟨δ, hδ, hleb⟩ := h4 (range U) (by rintro s ⟨i, rfl⟩; exact hU_open i)
    (by rw [sUnion_range]; exact hU_cover)
  refine ⟨δ, hδ, fun x => ?_⟩
  obtain ⟨s, ⟨i, rfl⟩, hsub⟩ := hleb x
  exact ⟨i, hsub⟩

end

end BeersTheorem
