module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone Class Theorem

This file proves both classic forms of the monotone class theorem (`Q242045` in the Xerj Math
observatory / Mathlib 1000+ list):

1. **Halmos's monotone class theorem (for sets)** (`MeasureTheory.monotone_class_sets`):
   If `𝒜 : Set (Set α)` is an algebra of sets and `ℳ : Set (Set α)` is a monotone class
   containing `𝒜`, then `ℳ` contains every set measurable with respect to
   `MeasurableSpace.generateFrom 𝒜`.
2. **Functional monotone class theorem** (`MeasureTheory.monotone_class_functional`):
   If `𝒫 : Set (Set α)` is a π-system and `ℋ : Set (α → ℝ)` is a real vector space of functions
   containing the constant function `1`, closed under bounded monotone increasing pointwise limits
   of nonnegative sequences, and containing `Set.indicator A 1` for every `A ∈ 𝒫`, then `ℋ`
   contains every bounded `MeasurableSpace.generateFrom 𝒫`-measurable function `α → ℝ`.
-/

open Filter Set Topology

namespace MonotoneClass

/-- A collection of sets `ℳ` is a *monotone class* if it is closed under countable monotone
increasing unions and countable monotone decreasing intersections. -/
private structure IsMonotoneClass {α : Type*} (ℳ : Set (Set α)) : Prop where
  iUnion_of_monotone : ∀ s : ℕ → Set α, Monotone s → (∀ n, s n ∈ ℳ) → (⋃ n, s n) ∈ ℳ
  iInter_of_antitone : ∀ s : ℕ → Set α, Antitone s → (∀ n, s n ∈ ℳ) → (⋂ n, s n) ∈ ℳ

/-- Helper: every finite sum of elements in a subspace of `α → ℝ` belongs to the subspace. -/
private lemma finset_sum_mem {α ι : Type*} {ℋ : Set (α → ℝ)}
    (hzero : (0 : α → ℝ) ∈ ℋ)
    (hadd : ∀ f ∈ ℋ, ∀ g ∈ ℋ, f + g ∈ ℋ)
    (s : Finset ι) (F : ι → α → ℝ) (hF : ∀ i ∈ s, F i ∈ ℋ) :
    (∑ i ∈ s, F i) ∈ ℋ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hzero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hadd _ (hF a (Finset.mem_insert_self a t)) _
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

end MonotoneClass

public section

namespace MeasureTheory

/-- **Halmos's monotone class theorem (for sets)**: if `𝒜` is an algebra of sets (`∅ ∈ 𝒜`,
closed under complement and binary union) and `ℳ` is a monotone class (closed under countable
monotone increasing unions and countable monotone decreasing intersections) with `𝒜 ⊆ ℳ`, then
every set measurable with respect to `MeasurableSpace.generateFrom 𝒜` belongs to `ℳ`. -/
theorem monotone_class_sets {α : Type*} {𝒜 ℳ : Set (Set α)}
    (h𝒜_empty : ∅ ∈ 𝒜)
    (h𝒜_compl : ∀ s ∈ 𝒜, sᶜ ∈ 𝒜)
    (h𝒜_union : ∀ s ∈ 𝒜, ∀ t ∈ 𝒜, s ∪ t ∈ 𝒜)
    (hℳ_iUnion : ∀ s : ℕ → Set α, Monotone s → (∀ n, s n ∈ ℳ) → (⋃ n, s n) ∈ ℳ)
    (hℳ_iInter : ∀ s : ℕ → Set α, Antitone s → (∀ n, s n ∈ ℳ) → (⋂ n, s n) ∈ ℳ)
    (hsub : 𝒜 ⊆ ℳ) :
    ∀ s : Set α, MeasurableSet[MeasurableSpace.generateFrom 𝒜] s → s ∈ ℳ := by
  -- Define the smallest monotone class `ℳ₀` containing `𝒜`.
  let ℳ₀ : Set (Set α) :=
    ⋂₀ {C : Set (Set α) | 𝒜 ⊆ C ∧ MonotoneClass.IsMonotoneClass C}
  have h𝒜_sub : 𝒜 ⊆ ℳ₀ := fun A hA C hC => hC.1 hA
  have hℳ₀_sub : ℳ₀ ⊆ ℳ := fun A hA => hA ℳ ⟨hsub, ⟨hℳ_iUnion, hℳ_iInter⟩⟩
  have hℳ₀_mc : MonotoneClass.IsMonotoneClass ℳ₀ :=
    { iUnion_of_monotone := fun s hs hsm C hC =>
        hC.2.iUnion_of_monotone s hs (fun n => hsm n C hC)
      iInter_of_antitone := fun s hs hsm C hC =>
        hC.2.iInter_of_antitone s hs (fun n => hsm n C hC) }
  have hℳ₀_min : ∀ C : Set (Set α), 𝒜 ⊆ C → MonotoneClass.IsMonotoneClass C → ℳ₀ ⊆ C :=
    fun C hAC hC A hA => hA C ⟨hAC, hC⟩
  -- Step 1: `ℳ₀` is closed under complements.
  have hℳ₀_compl : ∀ A ∈ ℳ₀, Aᶜ ∈ ℳ₀ := by
    let 𝒞 : Set (Set α) := {A : Set α | A ∈ ℳ₀ ∧ Aᶜ ∈ ℳ₀}
    have h𝒞_sub : ℳ₀ ⊆ 𝒞 := hℳ₀_min 𝒞
      (fun A hA => ⟨h𝒜_sub hA, h𝒜_sub (h𝒜_compl A hA)⟩)
      { iUnion_of_monotone := fun s hs hsm => by
          refine ⟨hℳ₀_mc.iUnion_of_monotone s hs (fun n => (hsm n).1), ?_⟩
          rw [Set.compl_iUnion]
          exact hℳ₀_mc.iInter_of_antitone (fun n => (s n)ᶜ)
            (fun i j hij => Set.compl_subset_compl.mpr (hs hij)) (fun n => (hsm n).2)
        iInter_of_antitone := fun s hs hsm => by
          refine ⟨hℳ₀_mc.iInter_of_antitone s hs (fun n => (hsm n).1), ?_⟩
          rw [Set.compl_iInter]
          exact hℳ₀_mc.iUnion_of_monotone (fun n => (s n)ᶜ)
            (fun i j hij => Set.compl_subset_compl.mpr (hs hij)) (fun n => (hsm n).2) }
    exact fun A hA => (h𝒞_sub hA).2
  -- Step 2: `A ∪ B ∈ ℳ₀` for all `A ∈ 𝒜` and `B ∈ ℳ₀`.
  have h𝒜_union_ℳ₀ : ∀ A ∈ 𝒜, ∀ B ∈ ℳ₀, A ∪ B ∈ ℳ₀ := by
    intro A hA
    let 𝒰 : Set (Set α) := {B : Set α | A ∪ B ∈ ℳ₀}
    exact hℳ₀_min 𝒰
      (fun B hB => h𝒜_sub (h𝒜_union A hA B hB))
      { iUnion_of_monotone := fun s hs hsm => by
          change A ∪ ⋃ n, s n ∈ ℳ₀
          rw [Set.union_iUnion]
          exact hℳ₀_mc.iUnion_of_monotone (fun n => A ∪ s n)
            (fun i j hij => Set.union_subset_union_right A (hs hij)) hsm
        iInter_of_antitone := fun s hs hsm => by
          change A ∪ ⋂ n, s n ∈ ℳ₀
          rw [Set.union_iInter]
          exact hℳ₀_mc.iInter_of_antitone (fun n => A ∪ s n)
            (fun i j hij => Set.union_subset_union_right A (hs hij)) hsm }
  -- Step 3: `A ∪ B ∈ ℳ₀` for all `A ∈ ℳ₀` and `B ∈ ℳ₀`.
  have hℳ₀_union : ∀ A ∈ ℳ₀, ∀ B ∈ ℳ₀, A ∪ B ∈ ℳ₀ := by
    intro A hA B hB
    let 𝒱 : Set (Set α) := {X : Set α | X ∪ B ∈ ℳ₀}
    exact hℳ₀_min 𝒱
      (fun X hX => h𝒜_union_ℳ₀ X hX B hB)
      { iUnion_of_monotone := fun s hs hsm => by
          change (⋃ n, s n) ∪ B ∈ ℳ₀
          rw [Set.iUnion_union]
          exact hℳ₀_mc.iUnion_of_monotone (fun n => s n ∪ B)
            (fun i j hij => Set.union_subset_union_left B (hs hij)) hsm
        iInter_of_antitone := fun s hs hsm => by
          change (⋂ n, s n) ∪ B ∈ ℳ₀
          rw [Set.iInter_union]
          exact hℳ₀_mc.iInter_of_antitone (fun n => s n ∪ B)
            (fun i j hij => Set.union_subset_union_left B (hs hij)) hsm } hA
  -- Step 4: `ℳ₀` is closed under countable unions, hence forms a σ-algebra containing `𝒜`.
  have hℳ₀_iUnion : ∀ s : ℕ → Set α, (∀ n, s n ∈ ℳ₀) → (⋃ n, s n) ∈ ℳ₀ := by
    intro s hsm
    let t : ℕ → Set α := fun n => ⋃ k ≤ n, s k
    have ht_mem : ∀ n, t n ∈ ℳ₀ := by
      intro n
      induction n with
      | zero =>
        have h0 : t 0 = s 0 := by ext x; simp [t]
        rw [h0]
        exact hsm 0
      | succ k ih =>
        have hk : t (k + 1) = t k ∪ s (k + 1) := by
          ext x
          simp only [t, Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨j, hj, hxj⟩
            rcases Nat.lt_or_eq_of_le hj with hlt | rfl
            · exact Or.inl ⟨j, Nat.lt_succ_iff.mp hlt, hxj⟩
            · exact Or.inr hxj
          · rintro (⟨j, hj, hxj⟩ | hx)
            · exact ⟨j, Nat.le_succ_of_le hj, hxj⟩
            · exact ⟨k + 1, le_rfl, hx⟩
        rw [hk]
        exact hℳ₀_union _ ih _ (hsm (k + 1))
    have ht_mono : Monotone t := fun i j hij x hx => by
      simp only [t, Set.mem_iUnion] at hx ⊢
      obtain ⟨k, hk, hxk⟩ := hx
      exact ⟨k, hk.trans hij, hxk⟩
    have heq : (⋃ n, s n) = ⋃ n, t n := by
      ext x
      simp only [t, Set.mem_iUnion]
      constructor
      · rintro ⟨n, hxn⟩; exact ⟨n, n, le_rfl, hxn⟩
      · rintro ⟨_, k, _, hxk⟩; exact ⟨k, hxk⟩
    rw [heq]
    exact hℳ₀_mc.iUnion_of_monotone t ht_mono ht_mem
  let m₀ : MeasurableSpace α :=
    { MeasurableSet' := fun s => s ∈ ℳ₀
      measurableSet_empty := h𝒜_sub h𝒜_empty
      measurableSet_compl := hℳ₀_compl
      measurableSet_iUnion := hℳ₀_iUnion }
  have hle : MeasurableSpace.generateFrom 𝒜 ≤ m₀ :=
    MeasurableSpace.generateFrom_le (fun A hA => h𝒜_sub hA)
  exact fun s hs => hℳ₀_sub (hle s hs)

/-- **Functional monotone class theorem**: if `𝒫` is a π-system on `α` and `ℋ : Set (α → ℝ)` is a
real vector space of functions containing the constant function `1`, closed under bounded monotone
increasing pointwise limits of nonnegative sequences, and containing `Set.indicator A 1` for every
`A ∈ 𝒫`, then `ℋ` contains every bounded `MeasurableSpace.generateFrom 𝒫`-measurable function
`g : α → ℝ`. -/
theorem monotone_class_functional {α : Type*} {P : Set (Set α)} {ℋ : Set (α → ℝ)}
    (hpi : IsPiSystem P)
    (hadd : ∀ f ∈ ℋ, ∀ g ∈ ℋ, f + g ∈ ℋ)
    (hsmul : ∀ (c : ℝ), ∀ f ∈ ℋ, c • f ∈ ℋ)
    (hone : (fun _ : α => (1 : ℝ)) ∈ ℋ)
    (hlim : ∀ (f : ℕ → α → ℝ) (g : α → ℝ),
      (∀ n, f n ∈ ℋ) →
      (∀ n x, 0 ≤ f n x) →
      (∀ n x, f n x ≤ f (n + 1) x) →
      (∀ x, Tendsto (fun n => f n x) atTop (nhds (g x))) →
      (∃ C : ℝ, ∀ x, g x ≤ C) →
      g ∈ ℋ)
    (hind : ∀ A ∈ P, Set.indicator A (fun _ : α => (1 : ℝ)) ∈ ℋ) :
    ∀ g : α → ℝ,
      @Measurable α ℝ (MeasurableSpace.generateFrom P) _ g →
      (∃ M : ℝ, ∀ x, |g x| ≤ M) →
      g ∈ ℋ := by
  let m : MeasurableSpace α := MeasurableSpace.generateFrom P
  have hzero : (0 : α → ℝ) ∈ ℋ := by
    have := hsmul 0 (fun _ => (1 : ℝ)) hone
    simpa using this
  -- Step 1: `Set.indicator A 1 ∈ ℋ` for every `m`-measurable set `A`, by Dynkin's π-λ theorem.
  have hind_meas : ∀ A : Set α, MeasurableSet[m] A →
      Set.indicator A (fun _ : α => (1 : ℝ)) ∈ ℋ := by
    refine MeasurableSpace.induction_on_inter (m := m) rfl hpi ?_ ?_ ?_ ?_
    · convert hzero using 1
      ext x
      simp
    · exact fun t ht => hind t ht
    · intro t _ ht
      have hcompl : Set.indicator tᶜ (fun _ : α => (1 : ℝ)) =
          (fun _ : α => (1 : ℝ)) + (-1 : ℝ) • Set.indicator t (fun _ : α => (1 : ℝ)) := by
        ext x
        by_cases hx : x ∈ t <;> simp [hx]
      rw [hcompl]
      exact hadd _ hone _ (hsmul (-1) _ ht)
    · intro f hdisj _ hf
      let F : ℕ → α → ℝ := fun n =>
        ∑ k ∈ Finset.range n, Set.indicator (f k) (fun _ : α => (1 : ℝ))
      refine hlim F (Set.indicator (⋃ i, f i) (fun _ : α => (1 : ℝ))) ?_ ?_ ?_ ?_ ⟨1, fun x => ?_⟩
      · intro n
        exact MonotoneClass.finset_sum_mem hzero hadd _ _ (fun k _ => hf k)
      · intro n x
        simp only [F, Finset.sum_apply]
        refine Finset.sum_nonneg fun k _ => ?_
        by_cases hx : x ∈ f k <;> simp [hx]
      · intro n x
        simp only [F, Finset.sum_apply, Finset.sum_range_succ]
        have hnn : 0 ≤ Set.indicator (f n) (fun _ : α => (1 : ℝ)) x := by
          by_cases hx : x ∈ f n <;> simp [hx]
        linarith
      · intro x
        by_cases hx : x ∈ ⋃ i, f i
        · rw [Set.mem_iUnion] at hx
          obtain ⟨k₀, hxk₀⟩ := hx
          have htarget : Set.indicator (⋃ i, f i) (fun _ : α => (1 : ℝ)) x = 1 :=
            Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨k₀, hxk₀⟩) _
          rw [htarget]
          refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun n hn => ?_
          simp only [F, Finset.sum_apply]
          rw [Finset.sum_eq_single k₀]
          · exact Set.indicator_of_mem hxk₀ _
          · intro k _ hk
            have hnot : x ∉ f k := fun hxk =>
              Set.disjoint_left.mp (hdisj hk) hxk hxk₀
            exact Set.indicator_of_notMem hnot _
          · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
        · have htarget : Set.indicator (⋃ i, f i) (fun _ : α => (1 : ℝ)) x = 0 :=
            Set.indicator_of_notMem hx _
          rw [htarget]
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
          simp only [F, Finset.sum_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hnot : x ∉ f k := fun hxk => hx (Set.mem_iUnion.mpr ⟨k, hxk⟩)
          exact Set.indicator_of_notMem hnot _
      · by_cases hx : x ∈ ⋃ i, f i <;> simp [hx]
  -- Step 2: Every nonnegative bounded `m`-measurable function belongs to `ℋ`.
  have hnonneg : ∀ g : α → ℝ, Measurable[m] g →
      (∀ x, 0 ≤ g x) → (∃ M : ℝ, ∀ x, g x ≤ M) → g ∈ ℋ := by
    intro g hg hgnn ⟨M, hgM⟩
    let K : ℕ := Nat.ceil M
    have hgK : ∀ x, g x ≤ (K : ℝ) := fun x => (hgM x).trans (Nat.le_ceil M)
    let f : ℕ → α → ℝ := fun n x => (⌊g x * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n
    refine hlim f g ?_ ?_ ?_ ?_ ⟨M, hgM⟩
    · intro n
      have hdecomp : f n =
          ∑ k ∈ Finset.range ((K + 1) * 2 ^ n),
            ((k : ℝ) / (2 : ℝ) ^ n) •
              Set.indicator {y : α | ⌊g y * (2 : ℝ) ^ n⌋₊ = k} (fun _ : α => (1 : ℝ)) := by
        ext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
        have hlt : ⌊g x * (2 : ℝ) ^ n⌋₊ < (K + 1) * 2 ^ n := by
          rw [Nat.floor_lt (mul_nonneg (hgnn x) (by positivity))]
          push_cast
          have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have h1 : g x < (K : ℝ) + 1 := by linarith [hgK x]
          nlinarith
        rw [Finset.sum_eq_single ⌊g x * (2 : ℝ) ^ n⌋₊]
        · simp
        · intro k _ hkne
          simp [Ne.symm hkne]
        · intro h; exact (h (Finset.mem_range.mpr hlt)).elim
      rw [hdecomp]
      refine MonotoneClass.finset_sum_mem hzero hadd _ _ fun k _ => ?_
      refine hsmul _ _ (hind_meas _ ?_)
      have hset : {y : α | ⌊g y * (2 : ℝ) ^ n⌋₊ = k} =
          g ⁻¹' Set.Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
        ext y
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ico]
        rw [Nat.floor_eq_iff (mul_nonneg (hgnn y) h2pos.le)]
        rw [div_le_iff₀ h2pos, lt_div_iff₀ h2pos]
        push_cast
        rfl
      rw [hset]
      exact hg measurableSet_Ico
    · intro n x
      dsimp only [f]
      positivity
    · intro n x
      dsimp only [f]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2succ : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
      have hle : 2 * ⌊g x * (2 : ℝ) ^ n⌋₊ ≤ ⌊g x * (2 : ℝ) ^ (n + 1)⌋₊ := by
        rw [Nat.le_floor_iff (mul_nonneg (hgnn x) (by positivity))]
        push_cast
        rw [h2succ]
        have hfl : (⌊g x * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ g x * (2 : ℝ) ^ n :=
          Nat.floor_le (mul_nonneg (hgnn x) h2pos.le)
        linarith
      have hleR : (2 : ℝ) * (⌊g x * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ (⌊g x * (2 : ℝ) ^ (n + 1)⌋₊ : ℝ) := by
        exact_mod_cast hle
      rw [div_le_div_iff₀ h2pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1)), h2succ]
      rw [h2succ] at hleR
      nlinarith
    · intro x
      have hlow : ∀ n, g x - (1 / 2 : ℝ) ^ n ≤ f n x := by
        intro n
        dsimp only [f]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hlt : g x * (2 : ℝ) ^ n < (⌊g x * (2 : ℝ) ^ n⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [one_div, inv_pow, sub_le_iff_le_add]
        have hdiv := (div_lt_div_iff_of_pos_right h2pos).mpr hlt
        rw [mul_div_cancel_right₀ _ h2pos.ne', add_div] at hdiv
        linarith [show (1 : ℝ) / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ by rw [one_div]]
      have hhigh : ∀ n, f n x ≤ g x := by
        intro n
        dsimp only [f]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [div_le_iff₀ h2pos]
        exact Nat.floor_le (mul_nonneg (hgnn x) h2pos.le)
      have htend_low : Tendsto (fun n => g x - (1 / 2 : ℝ) ^ n) atTop (nhds (g x)) := by
        have h0 : Tendsto (fun n => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa using tendsto_const_nhds.sub h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le htend_low tendsto_const_nhds hlow hhigh
  -- Step 3: General bounded `m`-measurable function `g`: shift by `+ M`.
  intro g hg ⟨M, hgM⟩
  let g' : α → ℝ := g + M • (fun _ : α => (1 : ℝ))
  have hg'_meas : Measurable[m] g' := hg.add measurable_const
  have hg'_nn : ∀ x, 0 ≤ g' x := fun x => by
    have h := (abs_le.mp (hgM x)).1
    simp only [g', Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    linarith
  have hg'_bd : ∃ C : ℝ, ∀ x, g' x ≤ C := ⟨2 * M, fun x => by
    have h := (abs_le.mp (hgM x)).2
    simp only [g', Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    linarith⟩
  have hg'_mem : g' ∈ ℋ := hnonneg g' hg'_meas hg'_nn hg'_bd
  have hshift : g = g' + (-M) • (fun _ : α => (1 : ℝ)) := by
    ext x
    simp [g']
  rw [hshift]
  exact hadd _ hg'_mem _ (hsmul (-M) _ hone)

end MeasureTheory

end
