/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Fraňková-Helly Selection Theorem

This file formalizes the Fraňková-Helly selection theorem in real analysis:
every uniformly bounded, equiregulated sequence of functions `f_n : [a, b] → ℝ` has a
pointwise convergent subsequence whose limit is a regulated function on `[a, b]`.
-/

public section

namespace FrankovaHelly

open Filter Topology

/-- A function `g : ℝ → ℝ` is regulated on `[a, b]` if it has finite left limits on `(a, b]`
and finite right limits on `[a, b)`. -/
structure IsRegulatedOn (g : ℝ → ℝ) (a b : ℝ) : Prop where
  left_lim : ∀ x ∈ Set.Ioc a b, ∃ L : ℝ, Tendsto g (nhdsWithin x (Set.Iio x)) (nhds L)
  right_lim : ∀ x ∈ Set.Ico a b, ∃ R : ℝ, Tendsto g (nhdsWithin x (Set.Ioi x)) (nhds R)

/-- A sequence of functions `f : ℕ → ℝ → ℝ` is equiregulated on `[a, b]` if it satisfies
uniform left and right Cauchy conditions at every point of `(a, b]` and `[a, b)`,
respectively. -/
structure IsEquiregulatedOn (f : ℕ → ℝ → ℝ) (a b : ℝ) : Prop where
  left_equi : ∀ x ∈ Set.Ioc a b, ∀ ε > 0, ∃ δ > 0, ∀ n : ℕ,
    ∀ y ∈ Set.Ioo (x - δ) x ∩ Set.Icc a b, ∀ z ∈ Set.Ioo (x - δ) x ∩ Set.Icc a b,
      |f n y - f n z| < ε
  right_equi : ∀ x ∈ Set.Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ n : ℕ,
    ∀ y ∈ Set.Ioo x (x + δ) ∩ Set.Icc a b, ∀ z ∈ Set.Ioo x (x + δ) ∩ Set.Icc a b,
      |f n y - f n z| < ε

/-- Cantor diagonalization for a uniformly bounded sequence of functions evaluated on a sequence
of points `d : ℕ → ℝ`. -/
lemma countable_diagonal_subseq {f : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {M : ℝ}
    (hbdd : ∀ n k : ℕ, |f n (d k)| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, ∃ L : ℝ,
      Tendsto (fun n => f (φ n) (d k)) atTop (nhds L) := by
  have h_step : ∀ (k : ℕ) (ψ : ℕ → ℕ),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ L : ℝ,
        Tendsto (fun n => f (ψ (σ n)) (d k)) atTop (nhds L) := by
    intro k ψ
    have hs : Bornology.IsBounded (Set.Icc (-M) M) := isCompact_Icc.isBounded
    have hx : ∀ n : ℕ, f (ψ n) (d k) ∈ Set.Icc (-M) M := fun n =>
      abs_le.mp (hbdd (ψ n) k)
    obtain ⟨L, _, σ, hσ, hlim⟩ := tendsto_subseq_of_bounded hs hx
    exact ⟨σ, hσ, L, hlim⟩
  choose σ hσ_mono L hσ_lim using h_step
  let seq : ℕ → ℕ → ℕ := Nat.rec id (fun k prev => prev ∘ σ k prev)
  have hseq_mono : ∀ k : ℕ, StrictMono (seq k) := by
    intro k
    induction k with
    | zero => exact strictMono_id
    | succ k ih => exact ih.comp (hσ_mono k (seq k))
  have hseq_add : ∀ j m n : ℕ, ∃ p : ℕ, seq (j + m) n = seq j p ∧ n ≤ p := by
    intro j m
    induction m with
    | zero => intro n; exact ⟨n, rfl, le_rfl⟩
    | succ m ih =>
      intro n
      have h_next : seq (j + (m + 1)) n = seq (j + m) (σ (j + m) (seq (j + m)) n) := rfl
      rcases ih (σ (j + m) (seq (j + m)) n) with ⟨p, hp_eq, hp_le⟩
      refine ⟨p, h_next.trans hp_eq, le_trans ((hσ_mono (j + m) (seq (j + m))).id_le n) hp_le⟩
  let φ : ℕ → ℕ := fun n => seq n n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have h_step_n : φ (n + 1) = seq n (σ n (seq n) (n + 1)) := rfl
    rw [h_step_n]
    apply hseq_mono n
    exact lt_of_lt_of_le (Nat.lt_succ_self n) ((hσ_mono n (seq n)).id_le (n + 1))
  refine ⟨φ, hφ_mono, fun k => ?_⟩
  have h_tail : ∀ n : ℕ, ∃ p : ℕ, φ (n + (k + 1)) = seq (k + 1) p ∧ n + (k + 1) ≤ p := by
    intro n
    have := hseq_add (k + 1) n (n + (k + 1))
    rwa [add_comm (k + 1) n] at this
  choose p hp_eq hp_le using h_tail
  have hp_tendsto : Tendsto p atTop atTop :=
    tendsto_atTop_mono (fun n => le_trans (Nat.le_add_right n (k + 1)) (hp_le n)) tendsto_id
  refine ⟨L k (seq k), ?_⟩
  rw [← tendsto_add_atTop_iff_nat (k + 1)]
  have h_eq_fn : (fun n => f (φ (n + (k + 1))) (d k)) =
      fun n => f (seq (k + 1) (p n)) (d k) := by
    ext n; rw [hp_eq n]
  rw [h_eq_fn]
  exact (hσ_lim k (seq k)).comp hp_tendsto

/-- **Fraňková-Helly Selection Theorem**: Every uniformly bounded, equiregulated sequence of
functions `f : ℕ → ℝ → ℝ` on `[a, b]` admits a pointwise convergent subsequence whose limit
function `g : ℝ → ℝ` is regulated on `[a, b]`. -/
theorem frankova_helly {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ∀ x ∈ Set.Icc a b, |f n x| ≤ M)
    (hequi : IsEquiregulatedOn f a b) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ IsRegulatedOn g a b ∧
      ∀ x ∈ Set.Icc a b, Tendsto (fun n => f (φ n) x) atTop (nhds (g x)) := by
  classical
  obtain ⟨M, hM⟩ := hbdd
  by_cases hab : b < a
  · refine ⟨id, fun _ => 0, strictMono_id, ?_, fun x hx => ?_⟩
    · refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> exfalso <;> linarith [hx.1, hx.2]
    · exfalso; linarith [hx.1, hx.2]
  push Not at hab
  -- For each `k : ℕ`, cover `[a, b]` by finitely many intervals `(c - δ, c + δ)`
  -- on whose left/right halves `f n` oscillates by less than `1 / (3 * (k + 1))`.
  have h_cover : ∀ k : ℕ, ∃ F : Finset ℝ, (↑F : Set ℝ) ⊆ Set.Icc a b ∧
      ∃ δ : ℝ → ℝ, (∀ c ∈ F, 0 < δ c) ∧
        (Set.Icc a b ⊆ ⋃ c ∈ F, Set.Ioo (c - δ c) (c + δ c)) ∧
        (∀ c ∈ F, c ∈ Set.Ioc a b → ∀ n : ℕ,
          ∀ y ∈ Set.Ioo (c - δ c) c ∩ Set.Icc a b,
          ∀ z ∈ Set.Ioo (c - δ c) c ∩ Set.Icc a b,
            |f n y - f n z| < 1 / (3 * ((k : ℝ) + 1))) ∧
        (∀ c ∈ F, c ∈ Set.Ico a b → ∀ n : ℕ,
          ∀ y ∈ Set.Ioo c (c + δ c) ∩ Set.Icc a b,
          ∀ z ∈ Set.Ioo c (c + δ c) ∩ Set.Icc a b,
            |f n y - f n z| < 1 / (3 * ((k : ℝ) + 1))) := by
    intro k
    let ε : ℝ := 1 / (3 * ((k : ℝ) + 1))
    have hε : 0 < ε := by positivity
    have h_pt : ∀ c : ℝ, ∃ δ > 0,
        (c ∈ Set.Ioc a b → ∀ n : ℕ,
          ∀ y ∈ Set.Ioo (c - δ) c ∩ Set.Icc a b,
          ∀ z ∈ Set.Ioo (c - δ) c ∩ Set.Icc a b, |f n y - f n z| < ε) ∧
        (c ∈ Set.Ico a b → ∀ n : ℕ,
          ∀ y ∈ Set.Ioo c (c + δ) ∩ Set.Icc a b,
          ∀ z ∈ Set.Ioo c (c + δ) ∩ Set.Icc a b, |f n y - f n z| < ε) := by
      intro c
      have hL : ∃ δL > 0, c ∈ Set.Ioc a b → ∀ n : ℕ,
          ∀ y ∈ Set.Ioo (c - δL) c ∩ Set.Icc a b,
          ∀ z ∈ Set.Ioo (c - δL) c ∩ Set.Icc a b, |f n y - f n z| < ε := by
        by_cases hc : c ∈ Set.Ioc a b
        · obtain ⟨δL, hδL, h_osc⟩ := hequi.left_equi c hc ε hε
          exact ⟨δL, hδL, fun _ => h_osc⟩
        · exact ⟨1, one_pos, fun h => absurd h hc⟩
      have hR : ∃ δR > 0, c ∈ Set.Ico a b → ∀ n : ℕ,
          ∀ y ∈ Set.Ioo c (c + δR) ∩ Set.Icc a b,
          ∀ z ∈ Set.Ioo c (c + δR) ∩ Set.Icc a b, |f n y - f n z| < ε := by
        by_cases hc : c ∈ Set.Ico a b
        · obtain ⟨δR, hδR, h_osc⟩ := hequi.right_equi c hc ε hε
          exact ⟨δR, hδR, fun _ => h_osc⟩
        · exact ⟨1, one_pos, fun h => absurd h hc⟩
      obtain ⟨δL, hδL, hL'⟩ := hL
      obtain ⟨δR, hδR, hR'⟩ := hR
      refine ⟨min δL δR, lt_min hδL hδR, ?_, ?_⟩
      · intro hc n y hy z hz
        refine hL' hc n y ⟨⟨by linarith [hy.1.1, min_le_left δL δR], hy.1.2⟩, hy.2⟩
          z ⟨⟨by linarith [hz.1.1, min_le_left δL δR], hz.1.2⟩, hz.2⟩
      · intro hc n y hy z hz
        refine hR' hc n y ⟨⟨hy.1.1, by linarith [hy.1.2, min_le_right δL δR]⟩, hy.2⟩
          z ⟨⟨hz.1.1, by linarith [hz.1.2, min_le_right δL δR]⟩, hz.2⟩
    choose δ hδ_pos hδ_L hδ_R using h_pt
    obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := (isCompact_Icc (a := a) (b := b)).elim_finite_subcover_image
      (fun c _ => isOpen_Ioo (a := c - δ c) (b := c + δ c))
      (fun c hc => Set.mem_iUnion₂.mpr ⟨c, hc, Set.mem_Ioo.mpr
        ⟨by linarith [hδ_pos c], by linarith [hδ_pos c]⟩⟩)
    refine ⟨hF_fin.toFinset, ?_, δ, fun c _ => hδ_pos c, ?_, ?_, ?_⟩
    · intro c hc; exact hF_sub (hF_fin.mem_toFinset.mp hc)
    · intro x hx
      have hx' := hF_cov hx
      simp only [Set.mem_iUnion, exists_prop] at hx' ⊢
      rcases hx' with ⟨c, hc, hxc⟩
      exact ⟨c, hF_fin.mem_toFinset.mpr hc, hxc⟩
    · intro c hc hc_ioc n y hy z hz
      exact hδ_L c hc_ioc n y hy z hz
    · intro c hc hc_ico n y hy z hz
      exact hδ_R c hc_ico n y hy z hz
  choose F hF_sub δ hδ_pos hF_cov hF_L hF_R using h_cover
  -- Collect all centers `⋃ k, F k` together with `ℚ ∩ [a, b]` into a countable set `D`.
  let S : Set ℝ := (⋃ k : ℕ, (F k : Set ℝ)) ∪ (Set.range (fun q : ℚ => (q : ℝ)) ∩ Set.Icc a b)
  have hS_sub : S ⊆ Set.Icc a b := by
    rintro x (hx | hx)
    · simp only [Set.mem_iUnion, Finset.mem_coe] at hx
      rcases hx with ⟨k, hxk⟩
      exact hF_sub k hxk
    · exact hx.2
  have hS_countable : S.Countable := by
    refine Set.Countable.union (Set.countable_iUnion fun k => (F k).countable_toSet) ?_
    exact (Set.countable_range _).mono Set.inter_subset_left
  have hS_nonempty : S.Nonempty := by
    have ha_cov := hF_cov 0 ⟨le_rfl, hab⟩
    simp only [Set.mem_iUnion, exists_prop] at ha_cov
    obtain ⟨c, hc, _⟩ := ha_cov
    exact ⟨c, Or.inl (Set.mem_iUnion.mpr ⟨0, hc⟩)⟩
  obtain ⟨d, hd_range⟩ := hS_countable.exists_eq_range hS_nonempty
  have hd_mem : ∀ k : ℕ, d k ∈ Set.Icc a b := fun k => by
    apply hS_sub
    rw [hd_range]
    exact Set.mem_range_self k
  obtain ⟨φ, hφ_mono, hφ_conv⟩ := countable_diagonal_subseq (fun n k => hM n (d k) (hd_mem k))
  have h_conv_S : ∀ x ∈ S, ∃ L : ℝ, Tendsto (fun n => f (φ n) x) atTop (nhds L) := by
    intro x hx
    rw [hd_range] at hx
    rcases hx with ⟨k, rfl⟩
    exact hφ_conv k
  -- Show `f (φ n) x` is Cauchy (hence convergent) at EVERY `x ∈ [a, b]`.
  have h_conv_all : ∀ x ∈ Set.Icc a b, ∃ L : ℝ, Tendsto (fun n => f (φ n) x) atTop (nhds L) := by
    intro x hx
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 3)
    have hε_k : 1 / ((k : ℝ) + 1) < ε / 3 := by simpa [one_div] using hk
    have hx_cov := hF_cov k hx
    simp only [Set.mem_iUnion, exists_prop] at hx_cov
    rcases hx_cov with ⟨c, hcF, hxc⟩
    rcases lt_trichotomy x c with hlt | rfl | hgt
    · -- `x ∈ (c - δ k c, c) ∩ [a, b]`
      have hc_ioc : c ∈ Set.Ioc a b := ⟨lt_of_le_of_lt hx.1 hlt, (hF_sub k hcF).2⟩
      have h_ne_int : max a (c - δ k c) < c := max_lt hc_ioc.1 (by linarith [hδ_pos k c hcF])
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h_ne_int
      have hq_mem : (q : ℝ) ∈ S := by
        refine Or.inr ⟨Set.mem_range_self q, ⟨le_trans (le_max_left _ _) hq1.le,
          le_trans hq2.le hc_ioc.2⟩⟩
      have hq_left : (q : ℝ) ∈ Set.Ioo (c - δ k c) c ∩ Set.Icc a b :=
        ⟨⟨lt_of_le_of_lt (le_max_right _ _) hq1, hq2⟩,
          ⟨le_trans (le_max_left _ _) hq1.le, le_trans hq2.le hc_ioc.2⟩⟩
      have hx_left : x ∈ Set.Ioo (c - δ k c) c ∩ Set.Icc a b := ⟨⟨hxc.1, hlt⟩, hx⟩
      obtain ⟨Lq, hLq⟩ := h_conv_S (q : ℝ) hq_mem
      have hq_cauchy := hLq.cauchySeq
      rw [Metric.cauchySeq_iff] at hq_cauchy
      obtain ⟨N, hN⟩ := hq_cauchy (ε / 3) (by linarith)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := hF_L k c hcF hc_ioc (φ m) x hx_left (q : ℝ) hq_left
      have h2 := hF_L k c hcF hc_ioc (φ n) x hx_left (q : ℝ) hq_left
      have h3 : dist (f (φ m) (q : ℝ)) (f (φ n) (q : ℝ)) < ε / 3 := hN m hm n hn
      rw [Real.dist_eq] at h3 ⊢
      have h_tri : |f (φ m) x - f (φ n) x| ≤
          |f (φ m) x - f (φ m) (q : ℝ)| + |f (φ m) (q : ℝ) - f (φ n) (q : ℝ)| +
            |f (φ n) (q : ℝ) - f (φ n) x| := by
        have h_eq : f (φ m) x - f (φ n) x =
            (f (φ m) x - f (φ m) (q : ℝ)) + (f (φ m) (q : ℝ) - f (φ n) (q : ℝ)) +
              (f (φ n) (q : ℝ) - f (φ n) x) := by ring
        rw [h_eq]
        have h_a1 := abs_add_le ((f (φ m) x - f (φ m) (q : ℝ)) + (f (φ m) (q : ℝ) - f (φ n) (q : ℝ)))
          (f (φ n) (q : ℝ) - f (φ n) x)
        have h_a2 := abs_add_le (f (φ m) x - f (φ m) (q : ℝ)) (f (φ m) (q : ℝ) - f (φ n) (q : ℝ))
        linarith
      rw [abs_sub_comm (f (φ n) (q : ℝ)) (f (φ n) x)] at h_tri
      have h_osc_bound : 1 / (3 * ((k : ℝ) + 1)) < ε / 3 := by
        have h_div : 1 / (3 * ((k : ℝ) + 1)) = (1 / ((k : ℝ) + 1)) / 3 := by
          have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        linarith
      linarith
    · -- `x = c ∈ F k ⊆ S`
      have hxS : x ∈ S := Or.inl (Set.mem_iUnion.mpr ⟨k, hcF⟩)
      obtain ⟨Lx, hLx⟩ := h_conv_S x hxS
      exact (Metric.cauchySeq_iff.mp hLx.cauchySeq) ε hε
    · -- `x ∈ (c, c + δ k c) ∩ [a, b]`
      have hc_ico : c ∈ Set.Ico a b := ⟨(hF_sub k hcF).1, lt_of_lt_of_le hgt hx.2⟩
      have h_ne_int : c < min b (c + δ k c) := lt_min hc_ico.2 (by linarith [hδ_pos k c hcF])
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h_ne_int
      have hq_mem : (q : ℝ) ∈ S := by
        refine Or.inr ⟨Set.mem_range_self q, ⟨le_trans hc_ico.1 hq1.le,
          le_trans hq2.le (min_le_left _ _)⟩⟩
      have hq_right : (q : ℝ) ∈ Set.Ioo c (c + δ k c) ∩ Set.Icc a b :=
        ⟨⟨hq1, lt_of_lt_of_le hq2 (min_le_right _ _)⟩,
          ⟨le_trans hc_ico.1 hq1.le, le_trans hq2.le (min_le_left _ _)⟩⟩
      have hx_right : x ∈ Set.Ioo c (c + δ k c) ∩ Set.Icc a b := ⟨⟨hgt, hxc.2⟩, hx⟩
      obtain ⟨Lq, hLq⟩ := h_conv_S (q : ℝ) hq_mem
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hLq.cauchySeq) (ε / 3) (by linarith)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := hF_R k c hcF hc_ico (φ m) x hx_right (q : ℝ) hq_right
      have h2 := hF_R k c hcF hc_ico (φ n) x hx_right (q : ℝ) hq_right
      have h3 : dist (f (φ m) (q : ℝ)) (f (φ n) (q : ℝ)) < ε / 3 := hN m hm n hn
      rw [Real.dist_eq] at h3 ⊢
      have h_tri : |f (φ m) x - f (φ n) x| ≤
          |f (φ m) x - f (φ m) (q : ℝ)| + |f (φ m) (q : ℝ) - f (φ n) (q : ℝ)| +
            |f (φ n) (q : ℝ) - f (φ n) x| := by
        have h_eq : f (φ m) x - f (φ n) x =
            (f (φ m) x - f (φ m) (q : ℝ)) + (f (φ m) (q : ℝ) - f (φ n) (q : ℝ)) +
              (f (φ n) (q : ℝ) - f (φ n) x) := by ring
        rw [h_eq]
        have h_a1 := abs_add_le ((f (φ m) x - f (φ m) (q : ℝ)) + (f (φ m) (q : ℝ) - f (φ n) (q : ℝ)))
          (f (φ n) (q : ℝ) - f (φ n) x)
        have h_a2 := abs_add_le (f (φ m) x - f (φ m) (q : ℝ)) (f (φ m) (q : ℝ) - f (φ n) (q : ℝ))
        linarith
      rw [abs_sub_comm (f (φ n) (q : ℝ)) (f (φ n) x)] at h_tri
      have h_osc_bound : 1 / (3 * ((k : ℝ) + 1)) < ε / 3 := by
        have h_div : 1 / (3 * ((k : ℝ) + 1)) = (1 / ((k : ℝ) + 1)) / 3 := by
          have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        linarith
      linarith
  let g : ℝ → ℝ := fun x => if hx : x ∈ Set.Icc a b then (h_conv_all x hx).choose else 0
  have hg_tendsto : ∀ x ∈ Set.Icc a b, Tendsto (fun n => f (φ n) x) atTop (nhds (g x)) := by
    intro x hx
    simp only [g, dite_eq_left_of_eq_true (eq_true hx)]
    exact (h_conv_all x hx).choose_spec
  refine ⟨φ, g, hφ_mono, ?_, hg_tendsto⟩
  -- Prove `g` is regulated on `[a, b]`.
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · -- Left limit at `x ∈ (a, b]`
    have h_cauchy : Cauchy (Filter.map g (nhdsWithin x (Set.Iio x))) := by
      rw [Metric.cauchy_iff]
      refine ⟨?_, fun ε hε => ?_⟩
      · exact Filter.NeBot.map (nhdsWithin_Iio_neBot (le_refl x)) g
      · obtain ⟨δ, hδ, h_osc⟩ := hequi.left_equi x hx (ε / 2) (by linarith)
        let δ' := min δ (x - a)
        have hδ' : 0 < δ' := lt_min hδ (sub_pos.mpr hx.1)
        refine ⟨g '' (Set.Ioo (x - δ') x), ?_, ?_⟩
        · refine Filter.image_mem_map ?_
          rw [mem_nhdsWithin]
          refine ⟨Set.Ioo (x - δ') (x + 1), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
          intro y hy
          exact ⟨hy.1.1, hy.2⟩
        · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
          have hy_mem : y ∈ Set.Ioo (x - δ) x ∩ Set.Icc a b :=
            ⟨⟨by linarith [hy.1, min_le_left δ (x - a)], hy.2⟩,
              ⟨by linarith [hy.1, min_le_right δ (x - a)], le_trans hy.2.le hx.2⟩⟩
          have hz_mem : z ∈ Set.Ioo (x - δ) x ∩ Set.Icc a b :=
            ⟨⟨by linarith [hz.1, min_le_left δ (x - a)], hz.2⟩,
              ⟨by linarith [hz.1, min_le_right δ (x - a)], le_trans hz.2.le hx.2⟩⟩
          have h_diff_le : |g y - g z| ≤ ε / 2 := by
            refine le_of_forall_pos_lt_add fun δ₀ hδ₀ => ?_
            obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hg_tendsto y hy_mem.2)) (δ₀ / 2) (by linarith)
            obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hg_tendsto z hz_mem.2)) (δ₀ / 2) (by linarith)
            let n := max N₁ N₂
            have hy_n := hN₁ n (le_max_left _ _)
            have hz_n := hN₂ n (le_max_right _ _)
            rw [Real.dist_eq] at hy_n hz_n
            have h_osc_n := h_osc (φ n) y hy_mem z hz_mem
            have h1 := abs_add_le (g y - f (φ n) y) (f (φ n) y - f (φ n) z)
            have h2 := abs_add_le ((g y - f (φ n) y) + (f (φ n) y - f (φ n) z)) (f (φ n) z - g z)
            have h_eq : g y - g z = (g y - f (φ n) y) + (f (φ n) y - f (φ n) z) + (f (φ n) z - g z) := by
              ring
            rw [h_eq]
            rw [abs_sub_comm] at hy_n
            linarith
          rw [Real.dist_eq]
          linarith
    exact CompleteSpace.complete h_cauchy
  · -- Right limit at `x ∈ [a, b)`
    have h_cauchy : Cauchy (Filter.map g (nhdsWithin x (Set.Ioi x))) := by
      rw [Metric.cauchy_iff]
      refine ⟨?_, fun ε hε => ?_⟩
      · exact Filter.NeBot.map (nhdsWithin_Ioi_neBot (le_refl x)) g
      · obtain ⟨δ, hδ, h_osc⟩ := hequi.right_equi x hx (ε / 2) (by linarith)
        let δ' := min δ (b - x)
        have hδ' : 0 < δ' := lt_min hδ (sub_pos.mpr hx.2)
        refine ⟨g '' (Set.Ioo x (x + δ')), ?_, ?_⟩
        · refine Filter.image_mem_map ?_
          rw [mem_nhdsWithin]
          refine ⟨Set.Ioo (x - 1) (x + δ'), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
          intro y hy
          exact ⟨hy.2, hy.1.2⟩
        · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
          have hy_mem : y ∈ Set.Ioo x (x + δ) ∩ Set.Icc a b :=
            ⟨⟨hy.1, by linarith [hy.2, min_le_left δ (b - x)]⟩,
              ⟨le_trans hx.1 hy.1.le, by linarith [hy.2, min_le_right δ (b - x)]⟩⟩
          have hz_mem : z ∈ Set.Ioo x (x + δ) ∩ Set.Icc a b :=
            ⟨⟨hz.1, by linarith [hz.2, min_le_left δ (b - x)]⟩,
              ⟨le_trans hx.1 hz.1.le, by linarith [hz.2, min_le_right δ (b - x)]⟩⟩
          have h_diff_le : |g y - g z| ≤ ε / 2 := by
            refine le_of_forall_pos_lt_add fun δ₀ hδ₀ => ?_
            obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hg_tendsto y hy_mem.2)) (δ₀ / 2) (by linarith)
            obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hg_tendsto z hz_mem.2)) (δ₀ / 2) (by linarith)
            let n := max N₁ N₂
            have hy_n := hN₁ n (le_max_left _ _)
            have hz_n := hN₂ n (le_max_right _ _)
            rw [Real.dist_eq] at hy_n hz_n
            have h_osc_n := h_osc (φ n) y hy_mem z hz_mem
            have h1 := abs_add_le (g y - f (φ n) y) (f (φ n) y - f (φ n) z)
            have h2 := abs_add_le ((g y - f (φ n) y) + (f (φ n) y - f (φ n) z)) (f (φ n) z - g z)
            have h_eq : g y - g z = (g y - f (φ n) y) + (f (φ n) y - f (φ n) z) + (f (φ n) z - g z) := by
              ring
            rw [h_eq]
            rw [abs_sub_comm] at hy_n
            linarith
          rw [Real.dist_eq]
          linarith
    exact CompleteSpace.complete h_cauchy

end FrankovaHelly
