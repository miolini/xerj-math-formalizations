module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Montel's theorem

This file proves Montel's theorem (`Q535366` in the Xerj Math observatory / Mathlib 1000+ list)
for sequences of holomorphic functions on an open set `U ⊆ ℂ`:

* `Montel.montel`: if `U ⊆ ℂ` is open and `f : ℕ → ℂ → ℂ` is a locally uniformly bounded sequence
  of holomorphic functions on `U`, then there exist a strictly increasing subsequence `φ : ℕ → ℕ`
  and a holomorphic function `g : ℂ → ℂ` on `U` such that `f ∘ φ` converges locally uniformly on
  `U` to `g`.
* `Montel.montel_of_uniformly_bounded`: special case when `f` is uniformly bounded on all of `U`.
-/

open Filter Topology Metric Complex

namespace Montel

/-- Uniform Lipschitz bound on `closedBall c r` when `closedBall c (2 * r) ⊆ U` and `‖f n z‖ ≤ M`
on `closedBall c (2 * r)`. -/
private lemma lipschitz_on_closedBall {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (h2r : Metric.closedBall c (2 * r) ⊆ U)
    (hbdd : ∀ z ∈ Metric.closedBall c (2 * r), ‖f z‖ ≤ M) :
    ∀ z₁ ∈ Metric.closedBall c r, ∀ z₂ ∈ Metric.closedBall c r,
      ‖f z₁ - f z₂‖ ≤ (M / r) * ‖z₁ - z₂‖ := by
  have hderiv_le : ∀ w ∈ Metric.closedBall c r, ‖deriv f w‖ ≤ M / r := by
    intro w hw
    have hsub : Metric.closedBall w r ⊆ Metric.closedBall c (2 * r) := by
      intro z hz
      rw [Metric.mem_closedBall] at hw hz ⊢
      calc
        dist z c ≤ dist z w + dist w c := dist_triangle z w c
        _ ≤ r + r := add_le_add hz hw
        _ = 2 * r := by ring
    have hdc : DiffContOnCl ℂ f (Metric.ball w r) :=
      hf.diffContOnCl_ball (hsub.trans h2r)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc
      fun z hz => hbdd z (hsub (Metric.sphere_subset_closedBall hz))
  have hdiff_at : ∀ w ∈ Metric.closedBall c r, DifferentiableAt ℂ f w := by
    intro w hw
    have hw_in : w ∈ U := h2r (Metric.closedBall_subset_closedBall (by linarith) hw)
    exact hf.differentiableAt (hU.mem_nhds hw_in)
  intro z₁ hz₁ z₂ hz₂
  exact (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le hdiff_at hderiv_le hz₂ hz₁

/-- Cantor diagonalization: given a countable family of bounded sequences `x : ℕ → ℕ → ℂ`,
there exists a strictly increasing subsequence `φ : ℕ → ℕ` along which `x k ∘ φ` converges for
every `k : ℕ`. -/
private lemma exists_strictMono_tendsto_all {x : ℕ → ℕ → ℂ}
    (hbdd : ∀ k, ∃ M : ℝ, ∀ n, ‖x k n‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ L : ℂ, Tendsto (fun n => x k (φ n)) atTop (𝓝 L) := by
  have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ L : ℂ, Tendsto (fun n => x k (ψ (σ n))) atTop (𝓝 L) := by
    intro k ψ _
    obtain ⟨M, hM⟩ := hbdd k
    have hmem : ∀ n, x k (ψ n) ∈ Metric.closedBall (0 : ℂ) M := fun n => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hM (ψ n)
    obtain ⟨L, _, σ, hσ_mono, hσ_tend⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq hmem
    exact ⟨σ, hσ_mono, L, hσ_tend⟩
  -- Build a chain of strictly increasing subsequences `ψ k` and transitions `σ k`
  -- with `ψ (k + 1) = ψ k ∘ σ k` and `x k ∘ ψ k` convergent.
  let base : {p : (ℕ → ℕ) // StrictMono p ∧ ∃ L : ℂ, Tendsto (fun n => x 0 (p n)) atTop (𝓝 L)} := by
    have h0 := hstep 0 id strictMono_id
    exact ⟨Classical.choose h0, (Classical.choose_spec h0).1, (Classical.choose_spec h0).2⟩
  let recStep : ∀ (k : ℕ) (p : {p : (ℕ → ℕ) // StrictMono p}),
      {q : {p : (ℕ → ℕ) // StrictMono p} × (ℕ → ℕ) //
        StrictMono q.2 ∧ (∀ n, q.1.1 n = (p.1 (q.2 n))) ∧
        ∃ L : ℂ, Tendsto (fun n => x (k + 1) (q.1.1 n)) atTop (𝓝 L)} := fun k p => by
    have h := hstep (k + 1) p.1 p.2
    let σ := Classical.choose h
    have hσ := Classical.choose_spec h
    exact ⟨(⟨fun n => p.1 (σ n), p.2.comp hσ.1⟩, σ), hσ.1, fun _ => rfl, hσ.2⟩
  let Ψ : ℕ → {p : (ℕ → ℕ) // StrictMono p} :=
    Nat.rec ⟨base.1, base.2.1⟩ (fun k pk => (recStep k pk).1.1)
  let ψ : ℕ → ℕ → ℕ := fun k => (Ψ k).1
  have hψ_mono : ∀ k, StrictMono (ψ k) := fun k => (Ψ k).2
  have hψ_conv : ∀ k, ∃ L : ℂ, Tendsto (fun n => x k (ψ k n)) atTop (𝓝 L) := by
    intro k
    cases k with
    | zero => exact base.2.2
    | succ k => exact (recStep k (Ψ k)).2.2.2
  have hψ_step : ∀ k, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ n, ψ (k + 1) n = ψ k (σ n) := fun k =>
    ⟨(recStep k (Ψ k)).1.2, (recStep k (Ψ k)).2.1, (recStep k (Ψ k)).2.2.1⟩
  have hψ_sub : ∀ k m, ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ n, ψ (k + m) n = ψ k (τ n) := by
    intro k m
    induction m with
    | zero => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | succ m ih =>
      obtain ⟨τ, hτ_mono, hτ_eq⟩ := ih
      obtain ⟨σ, hσ_mono, hσ_eq⟩ := hψ_step (k + m)
      exact ⟨τ ∘ σ, hτ_mono.comp hσ_mono, fun n => by rw [Nat.add_succ, hσ_eq, hτ_eq]; rfl⟩
  let φ : ℕ → ℕ := fun n => ψ n n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    obtain ⟨σ, hσ_mono, hσ_eq⟩ := hψ_step n
    dsimp only [φ]
    rw [hσ_eq (n + 1)]
    exact hψ_mono n (lt_of_lt_of_le (Nat.lt_succ_self n) (hσ_mono.id_le (n + 1)))
  refine ⟨φ, hφ_mono, fun k => ?_⟩
  obtain ⟨L, hL⟩ := hψ_conv k
  refine ⟨L, ?_⟩
  -- For each `n ≥ k`, `φ n = ψ k (ρ n)` with `ρ n ≥ n`.
  have htail : ∀ m, ∃ j, m ≤ j ∧ φ (k + m) = ψ k j := fun m => by
    obtain ⟨τ, hτ_mono, hτ_eq⟩ := hψ_sub k m
    refine ⟨τ (k + m), le_trans (Nat.le_add_left m k) (hτ_mono.id_le (k + m)), ?_⟩
    exact hτ_eq (k + m)
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hL ε hε
  refine ⟨k + N, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right k N) hn)
  obtain ⟨j, hmj, hφ_eq⟩ := htail m
  have hNj : N ≤ j := by omega
  rw [hφ_eq]
  exact hN j hNj

end Montel

public section

namespace Montel

/-- **Montel's theorem**: if `U ⊆ ℂ` is open and `f : ℕ → ℂ → ℂ` is a locally uniformly bounded
sequence of holomorphic functions on `U`, then there exist a strictly increasing subsequence
`φ : ℕ → ℕ` and a holomorphic function `g : ℂ → ℂ` on `U` such that `f ∘ φ` converges locally
uniformly on `U` to `g`. -/
theorem montel {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) U)
    (hbdd : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, ‖f n z‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ),
      StrictMono φ ∧ DifferentiableOn ℂ g U ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U := by
  by_cases hUne : U.Nonempty
  · classical
    -- Pick a countable dense sequence `d : ℕ → ℂ` in `U`.
    have : Nonempty U := hUne.to_subtype
    obtain ⟨D_sub, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense U
    have hD_ne : D_sub.Nonempty := hD_dense.nonempty
    obtain ⟨e, he_surj⟩ := hD_count.exists_eq_range hD_ne
    let d : ℕ → ℂ := fun k => (e k).1
    have hd_mem : ∀ k, d k ∈ U := fun k => (e k).2
    have hd_dense : ∀ z ∈ U, ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, dist (d k) z < δ := by
      intro z hz δ hδ
      have hmem_cl : (⟨z, hz⟩ : U) ∈ closure D_sub := hD_dense ⟨z, hz⟩
      rw [Metric.mem_closure_iff] at hmem_cl
      obtain ⟨y, hyD, hdist⟩ := hmem_cl δ hδ
      rw [he_surj] at hyD
      obtain ⟨k, rfl⟩ := hyD
      exact ⟨k, by rw [dist_comm]; exact hdist⟩
    -- Apply Cantor diagonalization on `{f n (d k)}`.
    have hbdd_d : ∀ k, ∃ M : ℝ, ∀ n, ‖f n (d k)‖ ≤ M := fun k => by
      obtain ⟨M, hM⟩ := hbdd {d k} (Set.singleton_subset_iff.mpr (hd_mem k)) isCompact_singleton
      exact ⟨M, fun n => hM n (d k) rfl⟩
    obtain ⟨φ, hφ_mono, hφ_conv⟩ := exists_strictMono_tendsto_all hbdd_d
    -- On every closed ball `closedBall c r` with `closedBall c (2 * r) ⊆ U`,
    -- `n ↦ f (φ n)` is uniformly Cauchy.
    have hball_cauchy : ∀ c ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall c (2 * r) ⊆ U →
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m, N ≤ m → ∀ n, N ≤ n →
          ∀ z ∈ Metric.closedBall c r, ‖f (φ m) z - f (φ n) z‖ < ε := by
      intro c _ r hr h2r ε hε
      obtain ⟨M, hM⟩ := hbdd (Metric.closedBall c (2 * r)) h2r (isCompact_closedBall c (2 * r))
      let M' : ℝ := max M 0
      have hM' : ∀ n, ∀ z ∈ Metric.closedBall c (2 * r), ‖f n z‖ ≤ M' := fun n z hz =>
        le_trans (hM n z hz) (le_max_left _ _)
      let L : ℝ := M' / r
      have hL_nonneg : 0 ≤ L := div_nonneg (le_max_right _ _) (le_of_lt hr)
      have hLip : ∀ n, ∀ z₁ ∈ Metric.closedBall c r, ∀ z₂ ∈ Metric.closedBall c r,
          ‖f n z₁ - f n z₂‖ ≤ L * ‖z₁ - z₂‖ := fun n =>
        lipschitz_on_closedBall hU (hdiff n) hr h2r (hM' n)
      let δ : ℝ := ε / (3 * (L + 1))
      have hδ_pos : 0 < δ := div_pos hε (by positivity)
      -- Cover `closedBall c r` by open balls `ball (d k) δ` with `d k ∈ closedBall c r`.
      let K_idx : Set ℕ := {k : ℕ | d k ∈ Metric.closedBall c r}
      have hcover : Metric.closedBall c r ⊆ ⋃ k ∈ K_idx, Metric.ball (d k) δ := by
        intro z hz
        -- Move `z` slightly inward to `z' ∈ ball c r` within `δ / 2`, then pick `d k` within `min (δ/2) (r - dist z' c)`.
        let t : ℝ := min (1 / 2 : ℝ) (δ / (4 * r))
        have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
        have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let z' : ℂ := c + ((1 - t : ℝ) : ℂ) * (z - c)
        have hz'_ball : dist z' c < r := by
          rw [dist_eq_norm]
          have hsub : z' - c = ((1 - t : ℝ) : ℂ) * (z - c) := by dsimp only [z']; ring
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          rw [Metric.mem_closedBall, dist_eq_norm] at hz
          nlinarith
        have hz'_dist : dist z' z ≤ δ / 4 := by
          rw [dist_eq_norm]
          have hsub : z' - z = -((t : ℂ) * (z - c)) := by dsimp only [z']; push_cast; ring
          rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]
          rw [Metric.mem_closedBall, dist_eq_norm] at hz
          have ht_le : t ≤ δ / (4 * r) := min_le_right _ _
          have h1 : t * ‖z - c‖ ≤ (δ / (4 * r)) * r :=
            mul_le_mul ht_le hz (norm_nonneg _) (by positivity)
          have h2 : (δ / (4 * r)) * r = δ / 4 := by field_simp
          linarith
        have hz'_U : z' ∈ U := h2r (by
          rw [Metric.mem_closedBall]; linarith)
        let η : ℝ := min (δ / 2) (r - dist z' c)
        have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (sub_pos.mpr hz'_ball)
        obtain ⟨k, hk_dist⟩ := hd_dense z' hz'_U η hη_pos
        have hdk_mem : k ∈ K_idx := by
          show d k ∈ Metric.closedBall c r
          rw [Metric.mem_closedBall]
          have h1 : dist (d k) z' < r - dist z' c := lt_of_lt_of_le hk_dist (min_le_right _ _)
          linarith [dist_triangle (d k) z' c]
        refine Set.mem_iUnion₂.mpr ⟨k, hdk_mem, ?_⟩
        rw [Metric.mem_ball]
        have h1 : dist (d k) z' < δ / 2 := lt_of_lt_of_le hk_dist (min_le_left _ _)
        rw [dist_comm] at h1
        linarith [dist_triangle z z' (d k), dist_comm z' z]
      obtain ⟨S, hS_sub, hS_fin, hS_cover⟩ := (isCompact_closedBall c r).elim_finite_subcover_image
        (fun k _ => Metric.isOpen_ball) hcover
      -- For each `k ∈ S`, `n ↦ f (φ n) (d k)` converges, hence is Cauchy.
      have hS_cauchy : ∀ k ∈ S, ∃ N : ℕ, ∀ m, N ≤ m → ∀ n, N ≤ n →
          ‖f (φ m) (d k) - f (φ n) (d k)‖ < ε / 3 := by
        intro k _
        obtain ⟨Lk, hLk⟩ := hφ_conv k
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hLk (ε / 6) (by positivity)
        refine ⟨N, fun m hm n hn => ?_⟩
        have h1 : ‖f (φ m) (d k) - Lk‖ < ε / 6 := by simpa [dist_eq_norm] using hN m hm
        have h2 : ‖f (φ n) (d k) - Lk‖ < ε / 6 := by simpa [dist_eq_norm] using hN n hn
        have hsplit : f (φ m) (d k) - f (φ n) (d k) =
            (f (φ m) (d k) - Lk) - (f (φ n) (d k) - Lk) := by ring
        rw [hsplit]
        linarith [norm_sub_le (f (φ m) (d k) - Lk) (f (φ n) (d k) - Lk)]
      choose N_fn hN_fn using hS_cauchy
      let N : ℕ := hS_fin.toFinset.sup (fun k => if hk : k ∈ S then N_fn k hk else 0)
      refine ⟨N, fun m hm n hn z hz => ?_⟩
      obtain ⟨k, hkS, hzk⟩ := Set.mem_iUnion₂.mp (hS_cover hz)
      have hdk_cl : d k ∈ Metric.closedBall c r := hS_sub hkS
      have hNk : N_fn k hkS ≤ N := by
        have hle := Finset.le_sup (f := fun k => if hk : k ∈ S then N_fn k hk else 0)
          (hS_fin.mem_toFinset.mpr hkS)
        simpa [hkS] using hle
      have hmid : ‖f (φ m) (d k) - f (φ n) (d k)‖ < ε / 3 :=
        hN_fn k hkS m (le_trans hNk hm) n (le_trans hNk hn)
      have hdist_zk : ‖z - d k‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hzk
      have h1 : ‖f (φ m) z - f (φ m) (d k)‖ ≤ L * ‖z - d k‖ := hLip (φ m) z hz (d k) hdk_cl
      have h2 : ‖f (φ n) (d k) - f (φ n) z‖ ≤ L * ‖d k - z‖ := hLip (φ n) (d k) hdk_cl z hz
      rw [norm_sub_rev (d k) z] at h2
      have hLδ : L * ‖z - d k‖ < ε / 3 := by
        have hle1 : L * ‖z - d k‖ ≤ (L + 1) * ‖z - d k‖ := by nlinarith [norm_nonneg (z - d k)]
        have hlt2 : (L + 1) * ‖z - d k‖ < (L + 1) * δ :=
          mul_lt_mul_of_pos_left hdist_zk (by positivity)
        have heq3 : (L + 1) * δ = ε / 3 := by dsimp only [δ]; field_simp
        linarith
      have hsplit : f (φ m) z - f (φ n) z =
          ((f (φ m) z - f (φ m) (d k)) + (f (φ m) (d k) - f (φ n) (d k))) +
            (f (φ n) (d k) - f (φ n) z) := by ring
      rw [hsplit]
      have htri1 := norm_add_le
        ((f (φ m) z - f (φ m) (d k)) + (f (φ m) (d k) - f (φ n) (d k)))
        (f (φ n) (d k) - f (φ n) z)
      have htri2 := norm_add_le (f (φ m) z - f (φ m) (d k)) (f (φ m) (d k) - f (φ n) (d k))
      linarith
    -- Pointwise convergence on all of `U` by completeness of `ℂ`.
    have hpt_conv : ∀ z ∈ U, ∃ L : ℂ, Tendsto (fun n => f (φ n) z) atTop (𝓝 L) := by
      intro z hz
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU z hz
      have h2r : Metric.closedBall z (2 * (ρ / 3)) ⊆ U := by
        intro w hw
        apply hρ_sub
        rw [Metric.mem_closedBall] at hw
        rw [Metric.mem_ball]
        linarith
      have hcauchy : CauchySeq (fun n => f (φ n) z) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hball_cauchy z hz (ρ / 3) (by positivity) h2r ε hε
        refine ⟨N, fun m hm n hn => ?_⟩
        rw [dist_eq_norm]
        exact hN m hm n hn z (Metric.mem_closedBall_self (by positivity))
      exact cauchySeq_tendsto_of_complete hcauchy
    let g : ℂ → ℂ := fun z => if hz : z ∈ U then Classical.choose (hpt_conv z hz) else 0
    have hg_tend : ∀ z ∈ U, Tendsto (fun n => f (φ n) z) atTop (𝓝 (g z)) := fun z hz => by
      simp only [g, hz, ↓reduceDIte]
      exact Classical.choose_spec (hpt_conv z hz)
    -- Locally uniform convergence on `U`: every `c ∈ U` has a closed ball `closedBall c r ∈ 𝓝[U] c`
    -- on which `f (φ n) → g` uniformly.
    have hloc_unif : TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε c hc
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU c hc
      let r : ℝ := ρ / 3
      have hr_pos : 0 < r := by positivity
      have h2r : Metric.closedBall c (2 * r) ⊆ U := by
        intro w hw
        apply hρ_sub
        rw [Metric.mem_closedBall] at hw
        rw [Metric.mem_ball]
        dsimp only [r] at hw
        linarith
      have hnhds : Metric.closedBall c r ∈ 𝓝[U] c :=
        mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds c hr_pos)
      obtain ⟨N, hN⟩ := hball_cauchy c hc r hr_pos h2r (ε / 2) (half_pos hε)
      refine ⟨Metric.closedBall c r, hnhds, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop N] with m hm z hz
      have hzU : z ∈ U := h2r (Metric.closedBall_subset_closedBall (by linarith) hz)
      have hlim : Tendsto (fun n => ‖f (φ m) z - f (φ n) z‖) atTop (𝓝 ‖f (φ m) z - g z‖) :=
        ((tendsto_const_nhds.sub (hg_tend z hzU)).norm)
      have hle : ‖f (φ m) z - g z‖ ≤ ε / 2 := by
        refine le_of_tendsto hlim ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        exact le_of_lt (hN m hm n hn z hz)
      rw [dist_comm, dist_eq_norm]
      linarith
    have hg_diff : DifferentiableOn ℂ g U :=
      hloc_unif.differentiableOn (Filter.Eventually.of_forall fun n => hdiff (φ n)) hU
    exact ⟨φ, g, hφ_mono, hg_diff, hloc_unif⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hUne
    subst hUne
    refine ⟨id, fun _ => 0, strictMono_id, differentiableOn_empty, ?_⟩
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro _ _ _ hx
    exact hx.elim

/-- **Montel's theorem (uniformly bounded version)**: if `f : ℕ → ℂ → ℂ` is a uniformly bounded
sequence of holomorphic functions on an open set `U ⊆ ℂ`, then it admits a locally uniformly
convergent subsequence on `U` with holomorphic limit. -/
theorem montel_of_uniformly_bounded {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) U) {M : ℝ}
    (hbdd : ∀ n, ∀ z ∈ U, ‖f n z‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ),
      StrictMono φ ∧ DifferentiableOn ℂ g U ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U :=
  montel hU hdiff fun _ hKU _ => ⟨M, fun n z hz => hbdd n z (hKU hz)⟩

end Montel

end
