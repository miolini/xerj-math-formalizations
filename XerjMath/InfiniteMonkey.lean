module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.Basic

/-!
# Infinite monkey theorem

This file proves the infinite monkey theorem (`Q487132` in the Xerj Math observatory / Mathlib
1000+ list) on the i.i.d. product probability space `MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)`
using the second Borel–Cantelli lemma (`ProbabilityTheory.measure_limsup_eq_one`):

* `InfiniteMonkey.ae_infinite_occurrences`: for any probability measure `μ` on a discrete
  measurable space `α` assigning positive probability to every letter of a finite word
  `w : List α`, almost surely `w` occurs infinitely often as a contiguous block in an i.i.d.
  sequence `ω : ℕ → α`.
* `InfiniteMonkey.ae_exists_occurrence`: almost surely `w` occurs at least once.
* `InfiniteMonkey.ae_infinite_occurrences_uniform` and `InfiniteMonkey.ae_exists_occurrence_uniform`:
  corollaries for the uniform distribution `PMF.uniformOfFintype α` on a finite nonempty alphabet.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

public section

namespace InfiniteMonkey

/-- **Infinite monkey theorem (infinitely many occurrences)**: given a probability measure `μ` on a
discrete measurable space `α` and a finite word `w : List α` whose letters all have positive
probability under `μ`, an i.i.d. sequence `ω : ℕ → α` distributed according to
`Measure.infinitePi (fun _ : ℕ => μ)` almost surely contains infinitely many contiguous occurrences
of `w`. -/
theorem ae_infinite_occurrences {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (w : List α)
    (hpos : ∀ a ∈ w, 0 < μ {a}) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => μ)),
      {k : ℕ | ∀ i : Fin w.length, ω (k + i) = w[i]}.Infinite := by
  let P : Measure (ℕ → α) := Measure.infinitePi (fun _ : ℕ => μ)
  by_cases hL : w.length = 0
  · refine Filter.Eventually.of_forall fun ω => ?_
    have huniv : {k : ℕ | ∀ i : Fin w.length, ω (k + i) = w[i]} = Set.univ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro i
      exact (Nat.not_lt_zero i.1 (hL ▸ i.2)).elim
    rw [huniv]
    exact Set.infinite_univ
  · have hL_pos : 0 < w.length := Nat.pos_of_ne_zero hL
    let L : ℕ := w.length
    let I : ℕ → Finset ℕ := fun m => Finset.Ico (m * L) ((m + 1) * L)
    let t : ℕ → Set α := fun j => {w[j % L]'(Nat.mod_lt j hL_pos)}
    let E : ℕ → Set (ℕ → α) := fun m => (I m : Set ℕ).pi t
    have hE_meas : ∀ m, MeasurableSet (E m) := fun m =>
      MeasurableSet.pi (I m).countable_toSet fun _ _ => MeasurableSet.of_discrete
    have hI_disj : Set.PairwiseDisjoint (Set.univ : Set ℕ) I := by
      intro m₁ _ m₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      rw [Finset.mem_Ico] at hj₁ hj₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (m₁ + 1) * L ≤ m₂ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)
        omega
      · have hle : (m₂ + 1) * L ≤ m₁ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hgt)
        omega
    have hE_meas_val : ∀ m, P (E m) = ∏ j ∈ I m, μ (t j) := fun m =>
      Measure.infinitePi_pi (μ := fun _ : ℕ => μ) (fun _ _ => MeasurableSet.of_discrete)
    have hE_const : ∀ m, P (E m) = ∏ i : Fin L, μ {w[i]} := fun m => by
      rw [hE_meas_val m]
      refine Finset.prod_bij (fun j hj =>
        (⟨j - m * L, by
          rw [Finset.mem_Ico] at hj
          have : (m + 1) * L = m * L + L := by ring
          omega⟩ : Fin L)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        rw [Finset.mem_Ico] at ha hb
        have hval := congrArg Fin.val hab
        dsimp only at hval
        omega
      · intro i _
        refine ⟨m * L + i.1, ?_, ?_⟩
        · rw [Finset.mem_Ico]
          have : (m + 1) * L = m * L + L := by ring
          omega
        · ext; dsimp only; omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        dsimp only [t]
        have hmul_eq : (m + 1) * L = m * L + L := by ring
        have hmod : j % L = j - m * L := by
          have hj_eq : j = (j - m * L) + m * L := by omega
          conv_lhs => rw [hj_eq, Nat.add_mul_mod_self_right]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        rfl
    have hE_indep : iIndepSet E P := by
      rw [iIndepSet_iff_meas_biInter hE_meas]
      intro s
      have hinter : (⋂ m ∈ s, E m) = ((s.biUnion I : Finset ℕ) : Set ℕ).pi t := by
        ext ω
        simp only [E, Set.mem_iInter, Set.mem_pi, Finset.mem_coe, Finset.mem_biUnion]
        constructor
        · rintro h j ⟨m, hm, hj⟩
          exact h m hm j hj
        · intro h m hm j hj
          exact h j ⟨m, hm, hj⟩
      rw [hinter, Measure.infinitePi_pi (μ := fun _ : ℕ => μ) (fun _ _ => MeasurableSet.of_discrete),
        Finset.prod_biUnion (fun m₁ _ m₂ _ hne => hI_disj trivial trivial hne)]
      exact Finset.prod_congr rfl fun m _ => (hE_meas_val m).symm
    let p : ℝ≥0∞ := ∏ i : Fin L, μ {w[i]}
    have hp_ne : p ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      exact ne_of_gt (hpos w[i] (List.getElem_mem i.2))
    have htsum : (∑' m : ℕ, P (E m)) = ⊤ := by
      simp_rw [hE_const]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hp_ne
    have hlimsup_one : P (limsup E atTop) = 1 :=
      ProbabilityTheory.measure_limsup_eq_one hE_meas hE_indep htsum
    have hlimsup_meas : MeasurableSet (limsup E atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun _ => hE_meas _
    have hae_limsup : ∀ᵐ ω ∂P, ω ∈ limsup E atTop := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff (μ := P) hlimsup_meas).mpr hlimsup_one
    filter_upwards [hae_limsup] with ω hω
    have hfreq : ∀ N : ℕ, ∃ m, N ≤ m ∧ ω ∈ E m :=
      Filter.frequently_atTop.mp (Filter.mem_limsup_iff_frequently_mem.mp hω)
    have hinf_m : {m : ℕ | ω ∈ E m}.Infinite :=
      Set.infinite_of_forall_exists_gt fun N => by
        obtain ⟨m, hm, hEm⟩ := hfreq (N + 1)
        exact ⟨m, hEm, by omega⟩
    have hsub : (fun m => m * L) '' {m : ℕ | ω ∈ E m} ⊆
        {k : ℕ | ∀ i : Fin w.length, ω (k + i) = w[i]} := by
      rintro _ ⟨m, hm, rfl⟩ i
      have hj_mem : m * L + i.1 ∈ I m := by
        rw [Finset.mem_Ico]
        have : (m + 1) * L = m * L + L := by ring
        omega
      have hval := hm (m * L + i.1) hj_mem
      dsimp only [t] at hval
      rw [Set.mem_singleton_iff] at hval
      have hmod : (m * L + i.1) % L = i.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]
      simpa [hmod] using hval
    have hinj : Function.Injective (fun m : ℕ => m * L) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_right hL_pos h
    exact (hinf_m.image hinj.injOn).mono hsub

/-- **Infinite monkey theorem (existence of an occurrence)**: almost surely, every finite word
`w : List α` whose letters have positive probability appears as a contiguous block in an i.i.d.
sequence `ω : ℕ → α`. -/
theorem ae_exists_occurrence {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (w : List α)
    (hpos : ∀ a ∈ w, 0 < μ {a}) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => μ)),
      ∃ k : ℕ, ∀ i : Fin w.length, ω (k + i) = w[i] := by
  filter_upwards [ae_infinite_occurrences μ w hpos] with ω hinf
  exact hinf.nonempty

/-- **Infinite monkey theorem (uniform distribution on a finite alphabet, infinitely often)**:
for a finite nonempty alphabet `α` with the uniform distribution `Measure.uniformOfFinset Finset.univ`,
every finite word `w : List α` almost surely occurs infinitely often. -/
theorem ae_infinite_occurrences_uniform {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (w : List α) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => Measure.uniformOfFinset (Finset.univ : Finset α))),
      {k : ℕ | ∀ i : Fin w.length, ω (k + i) = w[i]}.Infinite := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
    refine ⟨?_⟩
    simp [Measure.uniformOfFinset, ENNReal.mul_inv_cancel]
  refine ae_infinite_occurrences (Measure.uniformOfFinset (Finset.univ : Finset α)) w fun a _ => ?_
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a)]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- **Infinite monkey theorem (uniform distribution on a finite alphabet, existence)**:
for a finite nonempty alphabet `α` with the uniform distribution `Measure.uniformOfFinset Finset.univ`,
every finite word `w : List α` almost surely occurs as a contiguous block. -/
theorem ae_exists_occurrence_uniform {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (w : List α) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => Measure.uniformOfFinset (Finset.univ : Finset α))),
      ∃ k : ℕ, ∀ i : Fin w.length, ω (k + i) = w[i] := by
  filter_upwards [ae_infinite_occurrences_uniform w] with ω hinf
  exact hinf.nonempty

end InfiniteMonkey

end
