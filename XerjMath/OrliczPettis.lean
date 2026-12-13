module

public import Mathlib

/-!
# The Orlicz-Pettis Theorem

This file formalizes the **Orlicz-Pettis theorem** in a real Banach space `E`:
if a sequence `x : ℕ → E` has the property that every subseries `∑_{n ∈ A} x n` (`A : Set ℕ`)
converges in the weak topology of `E` (`WeakSpace ℝ E`), then `x` is unconditionally
summable (`Summable x`) in the norm topology of `E`.
-/

@[expose] public section

namespace OrliczPettis

open Filter Topology Classical

private lemma exists_block_of_not_summable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x : ℕ → E} (hx : ¬ Summable x) :
    ∃ (δ : ℝ) (t : ℕ → Finset ℕ), 0 < δ ∧
      (∀ k, (t k).Nonempty) ∧
      (∀ k m, k < m → ∀ n₁ ∈ t k, ∀ n₂ ∈ t m, n₁ < n₂) ∧
      (∀ k, δ ≤ ‖∑ n ∈ t k, x n‖) := by
  have h_not_cauchy : ¬ CauchySeq (fun s : Finset ℕ => ∑ n ∈ s, x n) := by
    intro hc
    exact hx (summable_iff_cauchySeq_finset.mpr hc)
  rw [Metric.cauchySeq_iff] at h_not_cauchy
  push Not at h_not_cauchy
  obtain ⟨δ, hδ_pos, hδ⟩ := h_not_cauchy
  have h_step : ∀ N : ℕ, ∃ t : Finset ℕ, t.Nonempty ∧ (∀ n ∈ t, N ≤ n) ∧
      δ / 2 ≤ ‖∑ n ∈ t, x n‖ := by
    intro N
    obtain ⟨s₁, hs1, s₂, hs2, h_dist⟩ := hδ (Finset.range N)
    rw [dist_eq_norm] at h_dist
    have h_tri : δ / 2 ≤ ‖∑ n ∈ s₁, x n - ∑ n ∈ Finset.range N, x n‖ ∨
        δ / 2 ≤ ‖∑ n ∈ s₂, x n - ∑ n ∈ Finset.range N, x n‖ := by
      by_contra h_both
      push Not at h_both
      have h_le : ‖∑ n ∈ s₁, x n - ∑ n ∈ s₂, x n‖ ≤
          ‖∑ n ∈ s₁, x n - ∑ n ∈ Finset.range N, x n‖ +
            ‖∑ n ∈ s₂, x n - ∑ n ∈ Finset.range N, x n‖ := by
        calc
          ‖∑ n ∈ s₁, x n - ∑ n ∈ s₂, x n‖
              = ‖(∑ n ∈ s₁, x n - ∑ n ∈ Finset.range N, x n) -
                  (∑ n ∈ s₂, x n - ∑ n ∈ Finset.range N, x n)‖ := by abel_nf
          _ ≤ ‖∑ n ∈ s₁, x n - ∑ n ∈ Finset.range N, x n‖ +
                ‖∑ n ∈ s₂, x n - ∑ n ∈ Finset.range N, x n‖ := norm_sub_le _ _
      linarith
    rcases h_tri with h1 | h2
    · refine ⟨s₁ \ Finset.range N, ?_, fun n hn => ?_, ?_⟩
      · by_contra h_empty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
        have h_eq : s₁ = Finset.range N := Finset.Subset.antisymm h_empty hs1
        subst h_eq
        simp only [sub_self, norm_zero] at h1
        linarith
      · exact not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hn).2)
      · rwa [← Finset.sum_sdiff hs1, add_sub_cancel_right] at h1
    · refine ⟨s₂ \ Finset.range N, ?_, fun n hn => ?_, ?_⟩
      · by_contra h_empty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
        have h_eq : s₂ = Finset.range N := Finset.Subset.antisymm h_empty hs2
        subst h_eq
        simp only [sub_self, norm_zero] at h2
        linarith
      · exact not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hn).2)
      · rwa [← Finset.sum_sdiff hs2, add_sub_cancel_right] at h2
  choose next_t h_next_ne h_next_ge h_next_norm using h_step
  let build : ℕ → Finset ℕ := Nat.rec (next_t 0) (fun k prev => next_t (prev.sup id + 1))
  have h_ne : ∀ k, (build k).Nonempty := fun k => by
    cases k with
    | zero => exact h_next_ne 0
    | succ k => exact h_next_ne _
  have h_norm : ∀ k, δ / 2 ≤ ‖∑ n ∈ build k, x n‖ := fun k => by
    cases k with
    | zero => exact h_next_norm 0
    | succ k => exact h_next_norm _
  have h_succ_lt : ∀ k, ∀ n₁ ∈ build k, ∀ n₂ ∈ build (k + 1), n₁ < n₂ := by
    intro k n₁ hn1 n₂ hn2
    have h_le1 : n₁ ≤ (build k).sup id := Finset.le_sup (f := id) hn1
    have h_le2 : (build k).sup id + 1 ≤ n₂ := h_next_ge ((build k).sup id + 1) n₂ hn2
    omega
  have h_lt : ∀ k m, k < m → ∀ n₁ ∈ build k, ∀ n₂ ∈ build m, n₁ < n₂ := by
    intro k m hkm
    induction hkm with
    | refl => exact h_succ_lt k
    | @step m' hkm' ih =>
      intro n₁ hn1 n₂ hn2
      obtain ⟨n_mid, hn_mid⟩ := h_ne m'
      exact (ih n₁ hn1 n_mid hn_mid).trans (h_succ_lt m' n_mid hn_mid n₂ hn2)
  exact ⟨δ / 2, build, by positivity, h_ne, h_lt, h_norm⟩

private lemma dense_qspan_of_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℕ → E) :
    let Y := (Submodule.span ℝ (Set.range z)).topologicalClosure
    ∃ d : ℕ → Y, DenseRange d := by
  intro Y
  let f : Finset (ℕ × ℚ) → E := fun s => ∑ p ∈ s, (p.2 : ℝ) • z p.1
  have hf_mem : ∀ s, f s ∈ Y := fun s => by
    apply Submodule.le_topologicalClosure
    refine Submodule.sum_mem _ fun p _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p.1))
  let g : Finset (ℕ × ℚ) → Y := fun s => ⟨f s, hf_mem s⟩
  have h_nonempty : Nonempty (Finset (ℕ × ℚ)) := ⟨∅⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset (ℕ × ℚ))
  refine ⟨g ∘ e, ?_⟩
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  rintro ⟨y, hy⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hy_cl : y ∈ closure (Submodule.span ℝ (Set.range z) : Set E) := hy
  rw [Metric.mem_closure_iff] at hy_cl
  obtain ⟨w, hw_span, hw_dist⟩ := hy_cl (ε / 2) (by positivity)
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hw_span
  obtain ⟨c, rfl⟩ := hw_span
  let s := c.support
  let M : ℝ := (s.card : ℝ) + 1
  have h_q : ∀ i : ℕ, ∃ q : ℚ, |c i - (q : ℝ)| < ε / (2 * M * (‖z i‖ + 1)) := fun i => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c i - ε / (2 * M * (‖z i‖ + 1)) <
      c i + ε / (2 * M * (‖z i‖ + 1)) by
        have : 0 < ε / (2 * M * (‖z i‖ + 1)) := by positivity
        linarith)
    refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using h_q
  let s_q : Finset (ℕ × ℚ) := s.image fun i => (i, q i)
  obtain ⟨k, hk⟩ := he s_q
  refine ⟨g (e k), Set.mem_range_self k, ?_⟩
  rw [hk, Subtype.dist_eq]
  have hf_sq : f s_q = ∑ i ∈ s, (q i : ℝ) • z i := by
    simp only [f, s_q]
    rw [Finset.sum_image]
    intro i _ j _ hij
    exact (Prod.ext_iff.mp hij).1
  have h_diff_norm : ‖c.sum (fun i a => a • z i) - f s_q‖ < ε / 2 := by
    have h_supp : c.sum (fun i a => a • z i) = ∑ i ∈ s, c i • z i := rfl
    rw [h_supp, hf_sq, ← Finset.sum_sub_distrib]
    calc
      ‖∑ i ∈ s, (c i • z i - (q i : ℝ) • z i)‖
          ≤ ∑ i ∈ s, ‖c i • z i - (q i : ℝ) • z i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, |c i - (q i : ℝ)| * ‖z i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i ∈ s, (ε / (2 * M * (‖z i‖ + 1))) * ‖z i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (hq i).le (norm_nonneg _)
      _ ≤ ∑ _i ∈ s, ε / (2 * M) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : ‖z i‖ / (‖z i‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          calc
            ε / (2 * M * (‖z i‖ + 1)) * ‖z i‖
                = (ε / (2 * M)) * (‖z i‖ / (‖z i‖ + 1)) := by
                  have h_ne1 : 2 * M ≠ 0 := by positivity
                  have h_ne2 : ‖z i‖ + 1 ≠ 0 := by positivity
                  field_simp
            _ ≤ (ε / (2 * M)) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ε / (2 * M) := mul_one _
      _ = (s.card : ℝ) * (ε / (2 * M)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < M * (ε / (2 * M)) := by
          have h_pos : 0 < ε / (2 * M) := by positivity
          exact mul_lt_mul_of_pos_right (by simp [M]) h_pos
      _ = ε / 2 := by
          have h_ne : M ≠ 0 := by positivity
          field_simp
  calc
    dist y (f s_q) ≤ dist y (c.sum (fun i a => a • z i)) + dist (c.sum (fun i a => a • z i)) (f s_q) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hw_dist (by simpa [dist_eq_norm] using h_diff_norm)
    _ = ε := add_halves ε

private lemma weak_star_subseq_of_dense {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ → Y} (hd : DenseRange d) (f : ℕ → StrongDual ℝ Y) (hf : ∀ m, ‖f m‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (f₀ : StrongDual ℝ Y), StrictMono φ ∧
      ∀ y : Y, Tendsto (fun m => f (φ m) y) atTop (𝓝 (f₀ y)) := by
  have h_diag : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j : ℕ, ∃ l : ℝ, Tendsto (fun m => f (φ m) (d j)) atTop (𝓝 l) := by
    have h_step : ∀ (j : ℕ) (ψ : ℕ → ℕ),
        ∃ χ : ℕ → ℕ, StrictMono χ ∧
          ∃ l : ℝ, Tendsto (fun m => f (ψ (χ m)) (d j)) atTop (𝓝 l) := by
      intro j ψ
      have h_mem : ∀ m, f (ψ m) (d j) ∈ Set.Icc (-‖d j‖) ‖d j‖ := fun m => by
        have h_le : |f (ψ m) (d j)| ≤ ‖d j‖ := by
          calc
            |f (ψ m) (d j)| ≤ ‖f (ψ m)‖ * ‖d j‖ := (f (ψ m)).le_opNorm (d j)
            _ ≤ 1 * ‖d j‖ := mul_le_mul_of_nonneg_right (hf (ψ m)) (norm_nonneg _)
            _ = ‖d j‖ := one_mul _
        exact abs_le.mp h_le
      obtain ⟨l, _, χ, hχ_mono, hχ_lim⟩ := isCompact_Icc.tendsto_subseq h_mem
      exact ⟨χ, hχ_mono, l, hχ_lim⟩
    let sub : ℕ → (ℕ → ℕ) :=
      Nat.rec (h_step 0 id).choose (fun j prev => prev ∘ (h_step (j + 1) prev).choose)
    have h_mono : ∀ j, StrictMono (sub j) := fun j => by
      induction j with
      | zero => exact (h_step 0 id).choose_spec.1
      | succ j ih => exact ih.comp (h_step (j + 1) (sub j)).choose_spec.1
    have h_lim_j : ∀ j, ∃ l : ℝ, Tendsto (fun m => f (sub j m) (d j)) atTop (𝓝 l) := fun j => by
      cases j with
      | zero => exact (h_step 0 id).choose_spec.2
      | succ j => exact (h_step (j + 1) (sub j)).choose_spec.2
    let φ : ℕ → ℕ := fun m => sub m m
    have hφ_strict : StrictMono φ := by
      refine strictMono_nat_of_lt_succ fun m => ?_
      change sub m m < sub m ((h_step (m + 1) (sub m)).choose (m + 1))
      refine h_mono m ?_
      have h_le : m + 1 ≤ (h_step (m + 1) (sub m)).choose (m + 1) :=
        (h_step (m + 1) (sub m)).choose_spec.1.id_le (m + 1)
      omega
    have h_shift : ∀ j k, ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ n, sub (j + k) n = sub j (g n) := by
      intro j k
      induction k with
      | zero => exact ⟨id, strictMono_id, fun _ => rfl⟩
      | @succ k' ih =>
        obtain ⟨g, hg_mono, hg_eq⟩ := ih
        refine ⟨g ∘ (h_step (j + k' + 1) (sub (j + k'))).choose,
          hg_mono.comp (h_step (j + k' + 1) (sub (j + k'))).choose_spec.1, fun n => ?_⟩
        rw [← Nat.add_assoc]
        change sub (j + k') ((h_step (j + k' + 1) (sub (j + k'))).choose n) = _
        rw [hg_eq]
        rfl
    refine ⟨φ, hφ_strict, fun j => ?_⟩
    obtain ⟨l, hl⟩ := h_lim_j j
    refine ⟨l, ?_⟩
    rw [Metric.tendsto_atTop] at hl ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hl ε hε
    refine ⟨max N j, fun m hm => ?_⟩
    have hjm : j ≤ m := (le_max_right N j).trans hm
    obtain ⟨g, hg_mono, hg_eq⟩ := h_shift j (m - j)
    have hm_eq : j + (m - j) = m := Nat.add_sub_cancel' hjm
    have h_sub_eq : φ m = sub j (g m) := by
      dsimp only [φ]
      rw [← hm_eq, hg_eq]
    rw [h_sub_eq]
    refine hN (g m) ?_
    exact ((le_max_left N j).trans hm).trans (hg_mono.id_le m)
  obtain ⟨φ, hφ_strict, h_conv_d⟩ := h_diag
  have h_cauchy : ∀ y : Y, CauchySeq (fun m => f (φ m) y) := by
    intro y
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hy_cl : y ∈ closure (Set.range d) := hd.closure_range ▸ Set.mem_univ y
    rw [Metric.mem_closure_iff] at hy_cl
    obtain ⟨_, ⟨j, rfl⟩, hj_dist⟩ := hy_cl (ε / 3) (by positivity)
    obtain ⟨l, hl⟩ := h_conv_d j
    have hl_cauchy := hl.cauchySeq
    rw [Metric.cauchySeq_iff] at hl_cauchy
    obtain ⟨N, hN⟩ := hl_cauchy (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 : |f (φ m) y - f (φ m) (d j)| ≤ ‖y - d j‖ := by
      rw [← map_sub]
      calc
        |f (φ m) (y - d j)| ≤ ‖f (φ m)‖ * ‖y - d j‖ := (f (φ m)).le_opNorm _
        _ ≤ 1 * ‖y - d j‖ := mul_le_mul_of_nonneg_right (hf (φ m)) (norm_nonneg _)
        _ = ‖y - d j‖ := one_mul _
    have h2 : |f (φ n) y - f (φ n) (d j)| ≤ ‖y - d j‖ := by
      rw [← map_sub]
      calc
        |f (φ n) (y - d j)| ≤ ‖f (φ n)‖ * ‖y - d j‖ := (f (φ n)).le_opNorm _
        _ ≤ 1 * ‖y - d j‖ := mul_le_mul_of_nonneg_right (hf (φ n)) (norm_nonneg _)
        _ = ‖y - d j‖ := one_mul _
    have h12 : |f (φ m) (d j) - f (φ n) (d j)| < ε / 3 := by
      simpa [Real.dist_eq] using hN m hm n hn
    rw [Real.dist_eq]
    have hy_norm : ‖y - d j‖ < ε / 3 := by simpa [dist_eq_norm] using hj_dist
    calc
      |f (φ m) y - f (φ n) y|
          = |(f (φ m) y - f (φ m) (d j)) + (f (φ m) (d j) - f (φ n) (d j)) -
              (f (φ n) y - f (φ n) (d j))| := by ring_nf
      _ ≤ |f (φ m) y - f (φ m) (d j)| + |f (φ m) (d j) - f (φ n) (d j)| +
            |f (φ n) y - f (φ n) (d j)| := by
          linarith [abs_sub ((f (φ m) y - f (φ m) (d j)) + (f (φ m) (d j) - f (φ n) (d j)))
            (f (φ n) y - f (φ n) (d j)), abs_add_le (f (φ m) y - f (φ m) (d j))
            (f (φ m) (d j) - f (φ n) (d j))]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have h_lim_exists : ∀ y : Y, ∃ l : ℝ, Tendsto (fun m => f (φ m) y) atTop (𝓝 l) :=
    fun y => cauchySeq_tendsto_of_complete (h_cauchy y)
  choose L hL using h_lim_exists
  have hL_add : ∀ y₁ y₂ : Y, L (y₁ + y₂) = L y₁ + L y₂ := fun y₁ y₂ => by
    have h1 := (hL y₁).add (hL y₂)
    have h2 : (fun m => f (φ m) (y₁ + y₂)) = fun m => f (φ m) y₁ + f (φ m) y₂ := by
      ext m; simp [map_add]
    rw [← h2] at h1
    exact tendsto_nhds_unique (hL (y₁ + y₂)) h1
  have hL_smul : ∀ (c : ℝ) (y : Y), L (c • y) = c * L y := fun c y => by
    have h1 := tendsto_const_nhds (x := c) |>.mul (hL y)
    have h2 : (fun m => f (φ m) (c • y)) = fun m => c * f (φ m) y := by
      ext m; simp [map_smul, smul_eq_mul]
    rw [← h2] at h1
    exact tendsto_nhds_unique (hL (c • y)) h1
  have hL_bound : ∀ y : Y, |L y| ≤ 1 * ‖y‖ := fun y => by
    have h_abs : Tendsto (fun m => |f (φ m) y|) atTop (𝓝 |L y|) :=
      (continuous_abs.tendsto _).comp (hL y)
    have h_le : ∀ m, |f (φ m) y| ≤ 1 * ‖y‖ := fun m =>
      (f (φ m)).le_opNorm y |>.trans (mul_le_mul_of_nonneg_right (hf (φ m)) (norm_nonneg _))
    exact le_of_tendsto h_abs (Eventually.of_forall h_le)
  let L_lm : Y →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := hL_add
      map_smul' := fun c y => by simpa using hL_smul c y }
  exact ⟨φ, L_lm.mkContinuous 1 hL_bound, hφ_strict, hL⟩

private lemma extend_strongDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Submodule ℝ E) (h : StrongDual ℝ Y) :
    ∃ g : StrongDual ℝ E, ∀ y : Y, g y.1 = h y := by
  let p : E → ℝ := fun x => ‖h‖ * ‖x‖
  have hp_add : ∀ x₁ x₂ : E, p (x₁ + x₂) ≤ p x₁ + p x₂ := fun x₁ x₂ => by
    simp only [p, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le x₁ x₂) (norm_nonneg h)
  have hp_smul : ∀ (c : ℝ) (x : E), 0 ≤ c → p (c • x) = c * p x := fun c x hc => by
    simp only [p, norm_smul, Real.norm_of_nonneg hc]
    ring
  have h_le : ∀ y : Y, h y ≤ p y.1 := fun y =>
    (le_abs_self (h y)).trans (h.le_opNorm y)
  obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear ⟨Y, h.toLinearMap⟩ p
    (fun c hc x => hp_smul c x hc.le) hp_add h_le
  have hg_bound : ∀ x : E, |g x| ≤ ‖h‖ * ‖x‖ := fun x => by
    rw [abs_le]
    refine ⟨?_, hg_le x⟩
    have h_neg := hg_le (-x)
    simp only [map_neg, p, norm_neg] at h_neg
    linarith
  exact ⟨g.mkContinuous ‖h‖ hg_bound, hg_ext⟩

private lemma contrapositive_orlicz_pettis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℕ → E) {δ : ℝ} (hδ : 0 < δ) (hz_norm : ∀ k, δ ≤ ‖z k‖)
    (hz_weak : ∀ B : Set ℕ, ∃ y : E,
      Tendsto (fun M => toWeakSpace ℝ E (∑ k ∈ Finset.range M, if k ∈ B then z k else 0))
        atTop (𝓝 (toWeakSpace ℝ E y))) :
    False := by
  let Y : Submodule ℝ E := (Submodule.span ℝ (Set.range z)).topologicalClosure
  have hz_mem_Y : ∀ k, (z k) ∈ Y := fun k =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self k))
  let zY : ℕ → Y := fun k => ⟨z k, hz_mem_Y k⟩
  have hzY_weak : ∀ B : Set ℕ, ∃ y : Y,
      ∀ h : StrongDual ℝ Y,
        Tendsto (fun M => ∑ k ∈ Finset.range M, if k ∈ B then h (zY k) else 0)
          atTop (𝓝 (h y)) := by
    intro B
    obtain ⟨y, hy⟩ := hz_weak B
    have hy_mem : y ∈ Y := by
      have h_closed : IsClosed (toWeakSpace ℝ E '' (Y : Set E)) := by
        have hY_cl : IsClosed (Y : Set E) := isClosed_closure
        rw [← hY_cl.closure_eq, (Y.convex).toWeakSpace_closure (𝕜 := ℝ)]
        exact isClosed_closure
      have h_mem_cl : toWeakSpace ℝ E y ∈ closure (toWeakSpace ℝ E '' (Y : Set E)) := by
        refine mem_closure_of_tendsto hy (Eventually.of_forall fun M => ?_)
        refine ⟨∑ k ∈ Finset.range M, if k ∈ B then z k else 0, ?_, rfl⟩
        refine Y.sum_mem fun k _ => ?_
        by_cases hk : k ∈ B
        · simp [hk, hz_mem_Y k]
        · simp [hk]
      rw [h_closed.closure_eq] at h_mem_cl
      obtain ⟨y', hy', h_eq⟩ := h_mem_cl
      have : y' = y := (toWeakSpace ℝ E).injective h_eq
      rwa [← this]
    refine ⟨⟨y, hy_mem⟩, fun h => ?_⟩
    obtain ⟨g, hg⟩ := extend_strongDual Y h
    let g_weak : StrongDual ℝ (WeakSpace ℝ E) :=
      { toLinearMap := (g : E →ₗ[ℝ] ℝ).comp ((toWeakSpace ℝ E).symm : WeakSpace ℝ E →ₗ[ℝ] E)
        cont := LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) _ }
    have h_tend := g_weak.continuous.continuousAt.tendsto.comp hy
    have h_eq_fn : ∀ M,
        g_weak (toWeakSpace ℝ E (∑ k ∈ Finset.range M, if k ∈ B then z k else 0)) =
          ∑ k ∈ Finset.range M, if k ∈ B then h (zY k) else 0 := by
      intro M
      simp only [g_weak, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ B
      · simp only [hk, ↓reduceIte, zY]
        exact hg (zY k)
      · simp [hk]
    have h_lim_eq : g_weak (toWeakSpace ℝ E y) = h ⟨y, hy_mem⟩ := by
      exact hg ⟨y, hy_mem⟩
    simp only [Function.comp_def, h_eq_fn, h_lim_eq] at h_tend
    exact h_tend
  have h_abs_sum : ∀ u : StrongDual ℝ Y, Summable (fun k => |u (zY k)|) := by
    intro u
    let B_pos : Set ℕ := {k | 0 ≤ u (zY k)}
    let B_neg : Set ℕ := {k | u (zY k) < 0}
    have h_sum_pos : Summable (fun k => if k ∈ B_pos then u (zY k) else 0) := by
      obtain ⟨y_pos, hy_pos⟩ := hzY_weak B_pos
      have h_tend := hy_pos u
      have h_nonneg : ∀ k, 0 ≤ (if k ∈ B_pos then u (zY k) else 0) := by
        intro k
        by_cases hk : k ∈ B_pos
        · simp only [hk, ↓reduceIte]; exact hk
        · simp [hk]
      refine summable_of_sum_range_le (c := u y_pos) h_nonneg (fun M => ?_)
      have h_mono : Monotone (fun N => ∑ k ∈ Finset.range N, if k ∈ B_pos then u (zY k) else 0) :=
        monotone_nat_of_le_succ fun N => by
          rw [Finset.sum_range_succ]
          linarith [h_nonneg N]
      exact ge_of_tendsto h_tend ((eventually_ge_atTop M).mono fun N hMN => h_mono hMN)
    have h_sum_neg : Summable (fun k => if k ∈ B_neg then -u (zY k) else 0) := by
      obtain ⟨y_neg, hy_neg⟩ := hzY_weak B_neg
      have h_tend := (hy_neg u).neg
      have h_nonneg : ∀ k, 0 ≤ (if k ∈ B_neg then -u (zY k) else 0) := by
        intro k
        by_cases hk : k ∈ B_neg
        · simp only [hk, ↓reduceIte]
          have : u (zY k) < 0 := hk
          linarith
        · simp [hk]
      refine summable_of_sum_range_le (c := -u y_neg) h_nonneg (fun M => ?_)
      have h_mono : Monotone (fun N => ∑ k ∈ Finset.range N, if k ∈ B_neg then -u (zY k) else 0) :=
        monotone_nat_of_le_succ fun N => by
          rw [Finset.sum_range_succ]
          linarith [h_nonneg N]
      have h_neg_fn : ∀ N,
          (∑ k ∈ Finset.range N, if k ∈ B_neg then -u (zY k) else 0) =
            -(∑ k ∈ Finset.range N, if k ∈ B_neg then u (zY k) else 0) := fun N => by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      have h_tend' : Tendsto (fun N => ∑ k ∈ Finset.range N, if k ∈ B_neg then -u (zY k) else 0)
          atTop (𝓝 (-u y_neg)) := by
        simpa only [h_neg_fn] using h_tend
      exact ge_of_tendsto h_tend' ((eventually_ge_atTop M).mono fun N hMN => h_mono hMN)
    have h_eq : (fun k => |u (zY k)|) =
        (fun k => (if k ∈ B_pos then u (zY k) else 0) + (if k ∈ B_neg then -u (zY k) else 0)) := by
      ext k
      by_cases hk : 0 ≤ u (zY k)
      · have hk1 : k ∈ B_pos := hk
        have hk2 : k ∉ B_neg := not_lt.mpr hk
        simp [hk1, hk2, abs_of_nonneg hk]
      · have hk1 : k ∉ B_pos := hk
        have hk2 : k ∈ B_neg := lt_of_not_ge hk
        simp only [hk1, hk2, ↓reduceIte, zero_add]
        exact abs_of_neg hk2
    rw [h_eq]
    exact h_sum_pos.add h_sum_neg
  have h_tsum_eq : ∀ (B : Set ℕ) (y : Y)
      (hy : ∀ u : StrongDual ℝ Y,
        Tendsto (fun M => ∑ k ∈ Finset.range M, if k ∈ B then u (zY k) else 0) atTop (𝓝 (u y)))
      (u : StrongDual ℝ Y),
      u y = ∑' k, if k ∈ B then u (zY k) else 0 := by
    intro B y hy u
    have h_summable : Summable (fun k => if k ∈ B then u (zY k) else 0) := by
      refine Summable.of_norm_bounded (h_abs_sum u) fun k => ?_
      by_cases hk : k ∈ B <;> simp [hk]
    exact tendsto_nhds_unique (hy u) h_summable.hasSum.tendsto_sum_nat
  obtain ⟨d, hd_dense⟩ := dense_qspan_of_seq z
  have hf_ex : ∀ k : ℕ, ∃ f : StrongDual ℝ Y, ‖f‖ ≤ 1 ∧ f (zY k) = ‖zY k‖ :=
    fun k => exists_dual_vector'' ℝ (zY k)
  choose f hf_norm hf_val using hf_ex
  obtain ⟨φ, g, hφ_mono, hg_tend⟩ :=
    weak_star_subseq_of_dense hd_dense f hf_norm
  have hg_zero : Tendsto (fun m => g (zY (φ m))) atTop (𝓝 0) :=
    ((h_abs_sum g).of_abs.tendsto_atTop_zero).comp hφ_mono.tendsto_atTop
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hg_zero.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < δ / 4)))
  let h : ℕ → StrongDual ℝ Y := fun m => (1 / 2 : ℝ) • (f (φ (m + M₀)) - g)
  let w : ℕ → Y := fun m => zY (φ (m + M₀))
  have hh_tend : ∀ y : Y, Tendsto (fun m => h m y) atTop (𝓝 0) := by
    intro y
    have h1 := ((hg_tend y).comp (tendsto_add_atTop_nat M₀)).sub_const (g y)
    have h2 := h1.const_mul (1 / 2 : ℝ)
    simpa [h, mul_zero] using h2
  have hhw_lb : ∀ m : ℕ, (3 / 8 : ℝ) * δ ≤ h m (w m) := by
    intro m
    have h_norm_m : δ ≤ ‖w m‖ := hz_norm (φ (m + M₀))
    have h_f : f (φ (m + M₀)) (w m) = ‖w m‖ := hf_val (φ (m + M₀))
    have h_g : |g (w m)| < δ / 4 := by
      simpa [Real.dist_eq, w] using hM₀ (m + M₀) (Nat.le_add_left M₀ m)
    have h_g_le : g (w m) ≤ δ / 4 := le_of_lt (lt_of_le_of_lt (le_abs_self _) h_g)
    change (1 / 2 : ℝ) * (f (φ (m + M₀)) (w m) - g (w m)) ≥ (3 / 8 : ℝ) * δ
    linarith
  have hw_abs_sum : ∀ u : StrongDual ℝ Y, Summable (fun m => |u (w m)|) := by
    intro u
    exact (h_abs_sum u).comp_injective (fun a b hab => by
      have := hφ_mono.injective hab
      omega)
  have h_step : ∀ (j : ℕ) (prev : Fin (j + 1) → ℕ),
      ∃ m : ℕ, prev ⟨j, Nat.lt_succ_self j⟩ < m ∧
        (∑ i : Fin (j + 1), |h m (w (prev i))|) < δ / 12 ∧
        (∑' k, |h (prev ⟨j, Nat.lt_succ_self j⟩) (w (k + m))|) < δ / 12 := by
    intro j prev
    have h_sum_tend : Tendsto (fun m => ∑ i : Fin (j + 1), |h m (w (prev i))|) atTop (𝓝 0) := by
      have h_each : ∀ i : Fin (j + 1), Tendsto (fun m => |h m (w (prev i))|) atTop (𝓝 0) := fun i => by
        simpa using (hh_tend (w (prev i))).abs
      have h_gen : ∀ s : Finset (Fin (j + 1)),
          Tendsto (fun m => ∑ i ∈ s, |h m (w (prev i))|) atTop (𝓝 0) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          simp only [Finset.sum_insert ha]
          simpa using (h_each a).add ih
      exact h_gen Finset.univ
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp h_sum_tend (δ / 12) (by linarith)
    have h_tail_sum := hw_abs_sum (h (prev ⟨j, Nat.lt_succ_self j⟩))
    have h_tend_sum := h_tail_sum.hasSum.tendsto_sum_nat
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp h_tend_sum (δ / 12) (by linarith)
    let m := max (prev ⟨j, Nat.lt_succ_self j⟩ + 1) (max M₁ M₂)
    refine ⟨m, by omega, ?_, ?_⟩
    · have hm1 : M₁ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
      have h_ball := hM₁ m hm1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h_ball
      exact h_ball
    · have hm2 : M₂ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
      have h_ball := hM₂ m hm2
      rw [Real.dist_eq] at h_ball
      have h_split := h_tail_sum.sum_add_tsum_nat_add m
      linarith [h_split, abs_sub_lt_iff.mp h_ball]
  let F : (k : ℕ) → (∀ m < k, ℕ) → ℕ := fun k ih => match k with
    | 0 => 0
    | j + 1 => Classical.choose (h_step j (fun i => ih i.1 i.isLt))
  let ψ : ℕ → ℕ := WellFounded.fix Nat.lt_wfRel.wf F
  have hψ_succ_eq : ∀ j, ψ (j + 1) = Classical.choose (h_step j (fun i => ψ i.1)) := fun j => by
    dsimp only [ψ]
    rw [WellFounded.fix_eq]
  have hψ_succ : ∀ j, ψ j < ψ (j + 1) := fun j => by
    rw [hψ_succ_eq j]
    exact (Classical.choose_spec (h_step j (fun i => ψ i.1))).1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ hψ_succ
  have hψ_head : ∀ j, (∑ i ∈ Finset.range j, |h (ψ j) (w (ψ i))|) < δ / 12 := by
    intro j
    cases j with
    | zero => simp; linarith
    | succ j' =>
      rw [hψ_succ_eq j']
      have h_spec := (Classical.choose_spec (h_step j' (fun i => ψ i.1))).2.1
      rwa [Fin.sum_univ_eq_sum_range (fun i => |h (Classical.choose (h_step j' (fun i => ψ i.1))) (w (ψ i))|)] at h_spec
  have hψ_tail : ∀ j, (∑' k, |h (ψ j) (w (k + ψ (j + 1)))|) < δ / 12 := fun j => by
    rw [hψ_succ_eq j]
    exact (Classical.choose_spec (h_step j (fun i => ψ i.1))).2.2
  let B : Set ℕ := Set.range (fun j => φ (ψ j + M₀))
  obtain ⟨y_B, hy_B⟩ := hzY_weak B
  have hy_B_lb : ∀ j : ℕ, (5 / 24 : ℝ) * δ ≤ h (ψ j) y_B := by
    intro j
    have h_tsum_y : h (ψ j) y_B = ∑' k, if k ∈ B then h (ψ j) (zY k) else 0 :=
      h_tsum_eq B y_B hy_B (h (ψ j))
    have h_inj : Function.Injective (fun m => φ (ψ m + M₀)) :=
      fun a b hab => hψ_mono.injective (by have := hφ_mono.injective hab; omega)
    have h_summable_B : Summable (fun k => if k ∈ B then h (ψ j) (zY k) else 0) :=
      Summable.of_norm_bounded (h_abs_sum (h (ψ j))) fun k => by
        by_cases hk : k ∈ B <;> simp [hk]
    have h_comp_sum : Summable (fun m => h (ψ j) (w (ψ m))) := by
      have h1 := h_summable_B.comp_injective h_inj
      rw [Function.comp_def] at h1
      simpa [B, w] using h1
    have h_tsum_B : (∑' k, if k ∈ B then h (ψ j) (zY k) else 0) = ∑' m, h (ψ j) (w (ψ m)) := by
      let e : ℕ ≃ B := Equiv.ofInjective (fun m => φ (ψ m + M₀)) h_inj
      have h1 : (∑' k, if k ∈ B then h (ψ j) (zY k) else 0) =
          ∑' b : B, h (ψ j) (zY b) := by
        simpa [Set.indicator] using (tsum_subtype B (fun k => h (ψ j) (zY k))).symm
      rw [h1, ← e.tsum_eq]
      rfl
    rw [h_tsum_y, h_tsum_B]
    have h_split1 := h_comp_sum.sum_add_tsum_nat_add (j + 1)
    rw [← h_split1, Finset.sum_range_succ]
    have h_diag := hhw_lb (ψ j)
    have h_hd_abs : |∑ i ∈ Finset.range j, h (ψ j) (w (ψ i))| ≤
        ∑ i ∈ Finset.range j, |h (ψ j) (w (ψ i))| := Finset.abs_sum_le_sum_abs _ _
    have h_hd_lt := lt_of_le_of_lt h_hd_abs (hψ_head j)
    have h_tl_summable : Summable (fun m => h (ψ j) (w (ψ (m + (j + 1))))) :=
      (h_comp_sum.comp_injective (fun a b hab => by omega) : _)
    have h_tl_abs_summable : Summable (fun m => |h (ψ j) (w (ψ (m + (j + 1))))|) :=
      (hw_abs_sum (h (ψ j))).comp_injective (fun a b hab => by
        have := hψ_mono.injective hab; omega)
    have h_tl_le : |∑' m, h (ψ j) (w (ψ (m + (j + 1))))| ≤
        ∑' m, |h (ψ j) (w (ψ (m + (j + 1))))| := by
      have h_norm_sum : Summable (fun m => ‖h (ψ j) (w (ψ (m + (j + 1))))‖) := by
        simpa only [Real.norm_eq_abs] using h_tl_abs_summable
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h_norm_sum
    have h_tl_le2 : (∑' m, |h (ψ j) (w (ψ (m + (j + 1))))|) ≤
        ∑' k, |h (ψ j) (w (k + ψ (j + 1)))| := by
      have h_tail_summable : Summable (fun k => |h (ψ j) (w (k + ψ (j + 1)))|) :=
        (hw_abs_sum (h (ψ j))).comp_injective (fun a b hab => by omega)
      let f_inj : ℕ → ℕ := fun m => ψ (m + (j + 1)) - ψ (j + 1)
      have hf_inj : Function.Injective f_inj := by
        intro a b hab
        dsimp only [f_inj] at hab
        have ha : ψ (j + 1) ≤ ψ (a + (j + 1)) := hψ_mono.monotone (Nat.le_add_left _ _)
        have hb : ψ (j + 1) ≤ ψ (b + (j + 1)) := hψ_mono.monotone (Nat.le_add_left _ _)
        have hab' : ψ (a + (j + 1)) = ψ (b + (j + 1)) := by omega
        have := hψ_mono.injective hab'
        omega
      have h_eq_f : ∀ m, |h (ψ j) (w (ψ (m + (j + 1))))| =
          |h (ψ j) (w (f_inj m + ψ (j + 1)))| := by
        intro m
        have hm : ψ (j + 1) ≤ ψ (m + (j + 1)) := hψ_mono.monotone (Nat.le_add_left _ _)
        simp [f_inj, Nat.sub_add_cancel hm]
      simp_rw [h_eq_f]
      exact Summable.tsum_le_tsum_of_inj f_inj hf_inj (fun _ _ => abs_nonneg _)
        (fun _ => le_rfl) (h_tail_summable.comp_injective hf_inj) h_tail_summable
    have h_tl_lt := lt_of_le_of_lt (le_trans h_tl_le h_tl_le2) (hψ_tail j)
    have h_hd_ge : -(δ / 12) ≤ ∑ i ∈ Finset.range j, h (ψ j) (w (ψ i)) := by
      linarith [abs_le.mp (le_of_lt h_hd_lt)]
    have h_tl_ge : -(δ / 12) ≤ ∑' m, h (ψ j) (w (ψ (m + (j + 1)))) := by
      linarith [abs_le.mp (le_of_lt h_tl_lt)]
    linarith
  have hy_B_tend : Tendsto (fun j => h (ψ j) y_B) atTop (𝓝 0) :=
    (hh_tend y_B).comp hψ_mono.tendsto_atTop
  have h_le_zero : (5 / 24 : ℝ) * δ ≤ 0 :=
    ge_of_tendsto hy_B_tend (Eventually.of_forall hy_B_lb)
  linarith

/-- **Orlicz-Pettis theorem**: If a sequence `x : ℕ → E` in a real Banach space `E` has the
property that every subseries `∑_{n ∈ A} x n` (`A : Set ℕ`) converges in the weak topology
of `E`, then `x` is unconditionally summable (`Summable x`) in the norm topology of `E`. -/
theorem orlicz_pettis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : ℕ → E)
    (hx_weak : ∀ A : Set ℕ, ∃ y : E,
      Tendsto (fun N => toWeakSpace ℝ E (∑ n ∈ Finset.range N, if n ∈ A then x n else 0))
        atTop (𝓝 (toWeakSpace ℝ E y))) :
    Summable x := by
  by_contra hx_not
  obtain ⟨δ, t, hδ, ht_ne, ht_lt, ht_norm⟩ := exists_block_of_not_summable hx_not
  let z : ℕ → E := fun k => ∑ n ∈ t k, x n
  have hz_weak : ∀ B : Set ℕ, ∃ y : E,
      Tendsto (fun M => toWeakSpace ℝ E (∑ k ∈ Finset.range M, if k ∈ B then z k else 0))
        atTop (𝓝 (toWeakSpace ℝ E y)) := by
    intro B
    let A : Set ℕ := ⋃ k ∈ B, (t k : Set ℕ)
    obtain ⟨y, hy⟩ := hx_weak A
    refine ⟨y, ?_⟩
    let N : ℕ → ℕ := fun M => match M with
      | 0 => 0
      | M' + 1 => (t M').sup id + 1
    have hN_mono : StrictMono N := by
      refine strictMono_nat_of_lt_succ fun M => ?_
      cases M with
      | zero =>
        obtain ⟨n₀, hn₀⟩ := ht_ne 0
        have := Finset.le_sup (f := id) hn₀
        simp only [N]
        omega
      | succ M' =>
        obtain ⟨n₁, hn1⟩ := ht_ne M'
        obtain ⟨n₂, hn2⟩ := ht_ne (M' + 1)
        have h12 := ht_lt M' (M' + 1) (Nat.lt_succ_self M') n₁ hn1 n₂ hn2
        have h_sup2 : n₂ ≤ (t (M' + 1)).sup id := Finset.le_sup (f := id) hn2
        have h_sup1 : (t M').sup id < n₂ := by
          rw [Finset.sup_lt_iff (by change 0 < n₂; omega)]
          intro n hn
          exact ht_lt M' (M' + 1) (Nat.lt_succ_self M') n hn n₂ hn2
        change n₂ ≤ (t (M' + 1)).sup id at h_sup2
        simp only [N]
        omega
    have h_subseq_eq : ∀ M,
        (∑ n ∈ Finset.range (N M), if n ∈ A then x n else 0) =
          ∑ k ∈ Finset.range M, if k ∈ B then z k else 0 := by
      intro M
      cases M with
      | zero => simp [N]
      | succ M' =>
        have h_disj : ∀ k ∈ Finset.range (M' + 1), ∀ n ∈ t k, n ∈ Finset.range (N (M' + 1)) := by
          intro k hk n hn
          rw [Finset.mem_range] at hk ⊢
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
          · have h_le := Finset.le_sup (f := id) hn
            change n ≤ (t k).sup id at h_le
            simp only [N]
            omega
          · obtain ⟨n₂, hn2⟩ := ht_ne M'
            have h_lt' := ht_lt k M' hlt n hn n₂ hn2
            have h_le := Finset.le_sup (f := id) hn2
            change n₂ ≤ (t M').sup id at h_le
            simp only [N]
            omega
        have h_iff : ∀ n ∈ Finset.range (N (M' + 1)),
            n ∈ A ↔ ∃ k ∈ Finset.range (M' + 1), k ∈ B ∧ n ∈ t k := by
          intro n hn
          simp only [A, Set.mem_iUnion, Finset.mem_coe, exists_prop, Finset.mem_range]
          constructor
          · rintro ⟨k, hkB, hnt⟩
            refine ⟨k, ?_, hkB, hnt⟩
            by_contra hk_ge
            rw [not_lt] at hk_ge
            obtain ⟨n₁, hn1⟩ := ht_ne M'
            have h_sup_lt : (t M').sup id < n := by
              rw [Finset.sup_lt_iff (lt_of_le_of_lt (Nat.zero_le _) (ht_lt M' k (by omega) n₁ hn1 n hnt))]
              intro m hm
              exact ht_lt M' k (by omega) m hm n hnt
            rw [Finset.mem_range] at hn
            simp only [N] at hn
            omega
          · rintro ⟨k, _, hkB, hnt⟩
            exact ⟨k, hkB, hnt⟩
        rw [← Finset.sum_filter]
        have h_filt : (Finset.range (N (M' + 1))).filter (· ∈ A) =
            ((Finset.range (M' + 1)).filter (· ∈ B)).biUnion t := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          constructor
          · rintro ⟨hn, hnA⟩
            obtain ⟨k, hk, hkB, hnt⟩ := (h_iff n hn).mp hnA
            exact ⟨k, ⟨hk, hkB⟩, hnt⟩
          · rintro ⟨k, ⟨hk, hkB⟩, hnt⟩
            exact ⟨h_disj k hk n hnt, (h_iff n (h_disj k hk n hnt)).mpr ⟨k, hk, hkB, hnt⟩⟩
        rw [h_filt, Finset.sum_biUnion]
        · rw [← Finset.sum_filter]
        · intro i _ j _ hij s hsi hsj n hns
          have hni := hsi hns
          have hnj := hsj hns
          rcases lt_or_gt_of_ne hij with hlt | hlt
          · exact absurd (ht_lt i j hlt n hni n hnj) (lt_irrefl n)
          · exact absurd (ht_lt j i hlt n hnj n hni) (lt_irrefl n)
    have h_lim := hy.comp hN_mono.tendsto_atTop
    simp only [Function.comp_def, h_subseq_eq] at h_lim
    exact h_lim
  exact contrapositive_orlicz_pettis z hδ ht_norm hz_weak
