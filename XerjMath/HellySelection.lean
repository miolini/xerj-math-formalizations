module

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith

/-!
# Helly's selection theorem

This file proves Helly's selection theorem (`Q3984017` in the Xerj Math observatory / Mathlib 1000+
list) for uniformly bounded sequences of monotone real-valued functions:

* `HellySelection.helly_selection`: every uniformly bounded sequence `f : ℕ → ℝ → ℝ` of monotone
  (nondecreasing) functions on `ℝ` admits a strictly increasing subsequence `φ : ℕ → ℕ` converging
  pointwise everywhere on `ℝ` to a bounded monotone function `g : ℝ → ℝ`.
* `HellySelection.helly_selection_Icc`: restriction to a closed interval `Set.Icc a b` — every
  uniformly bounded sequence of functions monotone on `Set.Icc a b` admits a subsequence converging
  pointwise on `Set.Icc a b` to a monotone function on `Set.Icc a b`.
-/

open Filter Topology

namespace HellySelection

/-- Cantor diagonalization for countable families of bounded real sequences:
given `x : ℕ → ℕ → ℝ` with `∀ k, ∃ M, ∀ n, |x k n| ≤ M`, there exists `φ : ℕ → ℕ` strictly
increasing such that `n ↦ x k (φ n)` converges for every `k : ℕ`. -/
private lemma exists_strictMono_tendsto_all {x : ℕ → ℕ → ℝ}
    (hbdd : ∀ k, ∃ M : ℝ, ∀ n, |x k n| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ L : ℝ, Tendsto (fun n => x k (φ n)) atTop (𝓝 L) := by
  have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ L : ℝ, Tendsto (fun n => x k (ψ (σ n))) atTop (𝓝 L) := by
    intro k ψ _
    obtain ⟨M, hM⟩ := hbdd k
    have hmem : ∀ n, x k (ψ n) ∈ Set.Icc (-M) M := fun n => abs_le.mp (hM (ψ n))
    obtain ⟨L, _, σ, hσ_mono, hσ_tend⟩ := IsCompact.tendsto_subseq (isCompact_Icc (a := -M) (b := M)) hmem
    exact ⟨σ, hσ_mono, L, hσ_tend⟩
  let base : {p : (ℕ → ℕ) // StrictMono p ∧ ∃ L : ℝ, Tendsto (fun n => x 0 (p n)) atTop (𝓝 L)} := by
    have h0 := hstep 0 id strictMono_id
    exact ⟨Classical.choose h0, (Classical.choose_spec h0).1, (Classical.choose_spec h0).2⟩
  let recStep : ∀ (k : ℕ) (p : {p : (ℕ → ℕ) // StrictMono p}),
      {q : {p : (ℕ → ℕ) // StrictMono p} × (ℕ → ℕ) //
        StrictMono q.2 ∧ (∀ n, q.1.1 n = p.1 (q.2 n)) ∧
        ∃ L : ℝ, Tendsto (fun n => x (k + 1) (q.1.1 n)) atTop (𝓝 L)} := fun k p => by
    have h := hstep (k + 1) p.1 p.2
    let σ := Classical.choose h
    have hσ := Classical.choose_spec h
    exact ⟨(⟨fun n => p.1 (σ n), p.2.comp hσ.1⟩, σ), hσ.1, fun _ => rfl, hσ.2⟩
  let Ψ : ℕ → {p : (ℕ → ℕ) // StrictMono p} :=
    Nat.rec ⟨base.1, base.2.1⟩ (fun k pk => (recStep k pk).1.1)
  let ψ : ℕ → ℕ → ℕ := fun k => (Ψ k).1
  have hψ_mono : ∀ k, StrictMono (ψ k) := fun k => (Ψ k).2
  have hψ_conv : ∀ k, ∃ L : ℝ, Tendsto (fun n => x k (ψ k n)) atTop (𝓝 L) := by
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
  have htail : ∀ m, ∃ j, m ≤ j ∧ φ (k + m) = ψ k j := fun m => by
    obtain ⟨τ, hτ_mono, hτ_eq⟩ := hψ_sub k m
    exact ⟨τ (k + m), le_trans (Nat.le_add_left m k) (hτ_mono.id_le (k + m)), hτ_eq (k + m)⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hL ε hε
  refine ⟨k + N, fun n hn => ?_⟩
  have hne : n = k + (n - k) := by omega
  obtain ⟨j, hj_ge, hj_eq⟩ := htail (n - k)
  rw [hne, hj_eq]
  exact hN j (by omega)

end HellySelection

public section

namespace HellySelection

/-- **Helly's selection theorem**: every uniformly bounded sequence `f : ℕ → ℝ → ℝ` of monotone
(nondecreasing) functions on `ℝ` has a strictly increasing subsequence `φ : ℕ → ℕ` converging
pointwise everywhere on `ℝ` to a monotone function `g : ℝ → ℝ` with the same uniform bound. -/
theorem helly_selection {f : ℕ → ℝ → ℝ} {M : ℝ}
    (hmono : ∀ n, Monotone (f n))
    (hbdd : ∀ n x, |f n x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ),
      StrictMono φ ∧ Monotone g ∧ (∀ x, |g x| ≤ M) ∧
      ∀ x : ℝ, Tendsto (fun n => f (φ n) x) atTop (𝓝 (g x)) := by
  -- Step 1: Diagonalize along an enumeration `e : ℕ → ℚ` of the rationals.
  let e : ℕ → ℚ := Encodable.decode₂ ℚ |> fun d n => (d n).getD 0
  have he_surj : Function.Surjective e := fun q => by
    refine ⟨Encodable.encode q, ?_⟩
    simp [e, Encodable.decode₂_encode]
  obtain ⟨φ₁, hφ₁_mono, hφ₁_conv⟩ := exists_strictMono_tendsto_all
    (x := fun k n => f n (e k : ℝ)) (fun k => ⟨M, fun n => hbdd n (e k : ℝ)⟩)
  have hrat_conv : ∀ q : ℚ, ∃ L : ℝ, Tendsto (fun n => f (φ₁ n) (q : ℝ)) atTop (𝓝 L) := fun q => by
    obtain ⟨k, rfl⟩ := he_surj q
    exact hφ₁_conv k
  choose L hL using hrat_conv
  have hL_mono : Monotone L := fun q₁ q₂ hq =>
    le_of_tendsto_of_tendsto (hL q₁) (hL q₂)
      (Filter.Eventually.of_forall fun n => hmono (φ₁ n) (by exact_mod_cast hq))
  have hL_bdd : ∀ q : ℚ, |L q| ≤ M := fun q =>
    le_of_tendsto (hL q).abs (Filter.Eventually.of_forall fun n => hbdd (φ₁ n) (q : ℝ))
  -- Step 2: Define the right-continuous extension `g₀ x = sInf {L q | x < q}` on `ℝ`.
  let g₀ : ℝ → ℝ := fun x => sInf {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ L q = y}
  have hset_ne : ∀ x : ℝ, {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ L q = y}.Nonempty := fun x => by
    obtain ⟨q, hq, _⟩ := exists_rat_btwn (lt_add_one x)
    exact ⟨L q, q, hq, rfl⟩
  have hset_bdd : ∀ x : ℝ, BddBelow {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ L q = y} := fun x =>
    ⟨-M, by rintro _ ⟨q, _, rfl⟩; exact (abs_le.mp (hL_bdd q)).1⟩
  have hg₀_mono : Monotone g₀ := fun x y hxy =>
    csInf_le_csInf (hset_bdd x) (hset_ne y) (by rintro _ ⟨q, hq, rfl⟩; exact ⟨q, lt_of_le_of_lt hxy hq, rfl⟩)
  -- At every continuity point `x` of `g₀`, `f (φ₁ n) x → g₀ x`.
  have hcont_conv : ∀ x : ℝ, ContinuousAt g₀ x → Tendsto (fun n => f (φ₁ n) x) atTop (𝓝 (g₀ x)) := by
    intro x hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hx ε hε
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self x hδ_pos)
    obtain ⟨q₁', hq₁'_lo, hq₁'_hi⟩ := exists_rat_btwn hq₁_hi
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ_pos)
    obtain ⟨q₂', hq₂'_lo, hq₂'_hi⟩ := exists_rat_btwn hq₂_hi
    have hgq₁_gt : g₀ x - ε < g₀ (q₁ : ℝ) := by
      have hdist : dist (q₁ : ℝ) x < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have h1 := hδ hdist
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]
    have hgq₂'_lt : g₀ (q₂' : ℝ) < g₀ x + ε := by
      have hdist : dist (q₂' : ℝ) x < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have h1 := hδ hdist
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    have hLq₁'_ge : g₀ (q₁ : ℝ) ≤ L q₁' :=
      csInf_le (hset_bdd (q₁ : ℝ)) ⟨q₁', hq₁'_lo, rfl⟩
    have hLq₂_le : L q₂ ≤ g₀ (q₂' : ℝ) := by
      refine le_csInf (hset_ne (q₂' : ℝ)) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hL_mono (by exact_mod_cast (lt_trans hq₂'_lo hq : (q₂ : ℝ) < (q : ℝ)).le)
    have hlo_lt : g₀ x - ε < L q₁' := lt_of_lt_of_le hgq₁_gt hLq₁'_ge
    have hhi_lt : L q₂ < g₀ x + ε := lt_of_le_of_lt hLq₂_le hgq₂'_lt
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hL q₁') (L q₁' - (g₀ x - ε)) (sub_pos.mpr hlo_lt)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hL q₂) ((g₀ x + ε) - L q₂) (sub_pos.mpr hhi_lt)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq] at h1 h2 ⊢
    have hle_left : f (φ₁ n) (q₁' : ℝ) ≤ f (φ₁ n) x := hmono (φ₁ n) (le_of_lt hq₁'_hi)
    have hle_right : f (φ₁ n) x ≤ f (φ₁ n) (q₂ : ℝ) := hmono (φ₁ n) (le_of_lt hq₂_lo)
    rw [abs_lt]
    constructor
    · linarith [(abs_lt.mp h1).1]
    · linarith [(abs_lt.mp h2).2]
  -- Step 3: Diagonalize a second time on the countable discontinuity set `D = {x | ¬ ContinuousAt g₀ x}`.
  let D : Set ℝ := {x : ℝ | ¬ ContinuousAt g₀ x}
  have hD_count : D.Countable := hg₀_mono.countable_not_continuousAt
  have hex_sub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x : ℝ, ∃ Lx : ℝ, Tendsto (fun n => f (φ n) x) atTop (𝓝 Lx) := by
    by_cases hDne : D.Nonempty
    · obtain ⟨d, hd_surj⟩ := hD_count.exists_eq_range hDne
      obtain ⟨ψ, hψ_mono, hψ_conv⟩ := exists_strictMono_tendsto_all
        (x := fun k n => f (φ₁ n) (d k)) (fun k => ⟨M, fun n => hbdd (φ₁ n) (d k)⟩)
      refine ⟨φ₁ ∘ ψ, hφ₁_mono.comp hψ_mono, fun x => ?_⟩
      by_cases hxD : x ∈ D
      · rw [hd_surj] at hxD
        obtain ⟨k, rfl⟩ := hxD
        exact hψ_conv k
      · have hx_cont : ContinuousAt g₀ x := by simpa [D] using hxD
        exact ⟨g₀ x, (hcont_conv x hx_cont).comp hψ_mono.tendsto_atTop⟩
    · refine ⟨φ₁, hφ₁_mono, fun x => ?_⟩
      have hx_cont : ContinuousAt g₀ x := by
        by_contra hnot
        exact hDne ⟨x, hnot⟩
      exact ⟨g₀ x, hcont_conv x hx_cont⟩
  obtain ⟨φ, hφ_mono, hφ_conv⟩ := hex_sub
  choose g hg using hφ_conv
  have hg_mono : Monotone g := fun x y hxy =>
    le_of_tendsto_of_tendsto (hg x) (hg y)
      (Filter.Eventually.of_forall fun n => hmono (φ n) hxy)
  have hg_bdd : ∀ x, |g x| ≤ M := fun x =>
    le_of_tendsto (hg x).abs (Filter.Eventually.of_forall fun n => hbdd (φ n) x)
  exact ⟨φ, g, hφ_mono, hg_mono, hg_bdd, hg⟩

/-- **Helly's selection theorem on a closed interval `[a, b]`**: every uniformly bounded sequence
`f : ℕ → ℝ → ℝ` of functions monotone on `Set.Icc a b` has a strictly increasing subsequence
`φ : ℕ → ℕ` converging pointwise on `Set.Icc a b` to a monotone function `g` on `Set.Icc a b`. -/
theorem helly_selection_Icc {a b M : ℝ} {f : ℕ → ℝ → ℝ}
    (hmono : ∀ n, MonotoneOn (f n) (Set.Icc a b))
    (hbdd : ∀ n, ∀ x ∈ Set.Icc a b, |f n x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ),
      StrictMono φ ∧ MonotoneOn g (Set.Icc a b) ∧ (∀ x ∈ Set.Icc a b, |g x| ≤ M) ∧
      ∀ x ∈ Set.Icc a b, Tendsto (fun n => f (φ n) x) atTop (𝓝 (g x)) := by
  by_cases hab : a ≤ b
  · let clamp : ℝ → ℝ := fun x => max a (min x b)
    have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc a b := fun x =>
      ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    have hclamp_mono : Monotone clamp := fun x y hxy =>
      max_le_max_left a (min_le_min_right b hxy)
    have hclamp_id : ∀ x ∈ Set.Icc a b, clamp x = x := fun x hx => by
      dsimp only [clamp]
      rw [min_eq_left hx.2, max_eq_right hx.1]
    let F : ℕ → ℝ → ℝ := fun n x => f n (clamp x)
    have hF_mono : ∀ n, Monotone (F n) := fun n x y hxy =>
      hmono n (hclamp_mem x) (hclamp_mem y) (hclamp_mono hxy)
    have hF_bdd : ∀ n x, |F n x| ≤ M := fun n x => hbdd n (clamp x) (hclamp_mem x)
    obtain ⟨φ, g, hφ_mono, hg_mono, hg_bdd, hg_tend⟩ := helly_selection hF_mono hF_bdd
    refine ⟨φ, g, hφ_mono, hg_mono.monotoneOn _, fun x _ => hg_bdd x, fun x hx => ?_⟩
    simpa [F, hclamp_id x hx] using hg_tend x
  · refine ⟨id, fun _ => 0, strictMono_id, ?_, ?_, ?_⟩
    · intro x hx; exact absurd (le_trans hx.1 hx.2) hab
    · intro x hx; exact absurd (le_trans hx.1 hx.2) hab
    · intro x hx; exact absurd (le_trans hx.1 hx.2) hab

end HellySelection

end
