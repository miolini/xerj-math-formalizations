module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Data.Fintype.Basic

import Mathlib.Topology.DiscreteQuotient
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curtis–Hedlund–Lyndon Theorem

This file formalizes the **Curtis–Hedlund–Lyndon theorem** (`Q5195996`) in symbolic dynamics:
for a finite discrete alphabet `A` (and any discrete target alphabet `B`), a map
`F : (ℤ → A) → (ℤ → B)` between full shift spaces (equipped with the product topology and
the left shift `σ(x)(n) = x(n + 1)`) is continuous and shift-commuting (`F ∘ σ = σ ∘ F`)
if and only if `F` is a **sliding block code**, i.e., there exists a radius `r : ℕ` and a
local rule `φ : (Fin (2 * r + 1) → A) → B` such that
`F x n = φ (fun i => x (n + i - r))` for all `x : ℤ → A` and `n : ℤ`.

We also prove the **subshift generalization**: the same characterization holds on any closed
shift-invariant subshift `X ⊆ ℤ → A`.

## Main Definitions

* `CurtisHedlundLyndon.shift`: the left shift `σ(x)(n) = x(n + 1)` on `ℤ → A`.
* `CurtisHedlundLyndon.window r x n`: the finite window `Fin (2 * r + 1) → A` around position
  `n` in `x`, given by `i ↦ x (n + i - r)`.
* `CurtisHedlundLyndon.IsSlidingBlockCode F`: `∃ r φ, ∀ x n, F x n = φ (window r x n)`.

## Main Results

* `CurtisHedlundLyndon.curtis_hedlund_lyndon_het`: Curtis–Hedlund–Lyndon theorem for
  `F : (ℤ → A) → (ℤ → B)` with `Fintype A`, `DiscreteTopology A`, `DiscreteTopology B`.
* `CurtisHedlundLyndon.curtis_hedlund_lyndon`: Curtis–Hedlund–Lyndon theorem for
  endomorphisms `F : (ℤ → A) → (ℤ → A)` of the full shift.
* `CurtisHedlundLyndon.curtis_hedlund_lyndon_subshift`: Curtis–Hedlund–Lyndon theorem on
  any closed shift-invariant subshift `X ⊆ ℤ → A`.
-/

public section

namespace CurtisHedlundLyndon

/-- The left shift map `σ(x)(n) = x(n + 1)` on bi-infinite sequences `ℤ → A`. -/
def shift {A : Type*} (x : ℤ → A) : ℤ → A :=
  fun n => x (n + 1)

/-- The `k`-fold shift `σ^k(x)(n) = x(n + k)` on `ℤ → A`. -/
def shiftPow {A : Type*} (k : ℤ) (x : ℤ → A) : ℤ → A :=
  fun n => x (n + k)

/-- The finite window of radius `r` around position `n` in `x : ℤ → A`:
`i ↦ x (n + i - r)` for `i : Fin (2 * r + 1)`. -/
def window {A : Type*} (r : ℕ) (x : ℤ → A) (n : ℤ) : Fin (2 * r + 1) → A :=
  fun i => x (n + (i : ℤ) - (r : ℤ))

/-- A map `F : (ℤ → A) → (ℤ → B)` is a **sliding block code** if there exist a radius `r : ℕ`
and a local rule `φ : (Fin (2 * r + 1) → A) → B` such that `F x n = φ (window r x n)` for
all `x` and `n`. -/
def IsSlidingBlockCode {A B : Type*} (F : (ℤ → A) → (ℤ → B)) : Prop :=
  ∃ (r : ℕ) (φ : (Fin (2 * r + 1) → A) → B), ∀ (x : ℤ → A) (n : ℤ), F x n = φ (window r x n)

private lemma shift_injective {A : Type*} : Function.Injective (shift (A := A)) := by
  intro x y h
  funext n
  have := congr_fun h (n - 1)
  simpa [shift] using this

private lemma shiftPow_comm {A B : Type*} {F : (ℤ → A) → (ℤ → B)}
    (hcomm : ∀ x, F (shift x) = shift (F x)) :
    ∀ (k : ℤ) (x : ℤ → A), F (shiftPow k x) = shiftPow k (F x) := by
  have hneg1 : ∀ x, F (shiftPow (-1) x) = shiftPow (-1) (F x) := by
    intro x
    apply shift_injective
    rw [← hcomm]
    have h1 : shift (shiftPow (-1) x) = x := by funext n; simp [shift, shiftPow]
    have h2 : shift (shiftPow (-1) (F x)) = F x := by funext n; simp [shift, shiftPow]
    rw [h1, h2]
  intro k
  refine Int.induction_on k ?_ ?_ ?_
  · intro x
    have h0A : shiftPow (0 : ℤ) x = x := by funext n; simp [shiftPow]
    have h0B : shiftPow (0 : ℤ) (F x) = F x := by funext n; simp [shiftPow]
    rw [h0A, h0B]
  · intro m ih x
    have h1 : shiftPow ((m : ℤ) + 1) x = shift (shiftPow (m : ℤ) x) := by
      funext n; simp [shift, shiftPow]; ring_nf
    have h2 : shiftPow ((m : ℤ) + 1) (F x) = shift (shiftPow (m : ℤ) (F x)) := by
      funext n; simp [shift, shiftPow]; ring_nf
    rw [h1, hcomm, ih, ← h2]
  · intro m ih x
    have h1 : shiftPow (-(m : ℤ) - 1) x = shiftPow (-1) (shiftPow (-(m : ℤ)) x) := by
      funext n; simp [shiftPow]; ring_nf
    have h2 : shiftPow (-(m : ℤ) - 1) (F x) = shiftPow (-1) (shiftPow (-(m : ℤ)) (F x)) := by
      funext n; simp [shiftPow]; ring_nf
    rw [h1, hneg1, ih, ← h2]

private lemma window_shiftPow {A : Type*} (r : ℕ) (x : ℤ → A) (n : ℤ) :
    window r (shiftPow n x) 0 = window r x n := by
  funext i
  simp only [window, shiftPow]
  congr 1
  ring

/-- Cylinder neighborhood of `x` of radius `r`: sequences agreeing with `x` on `[-r, r]`. -/
private def cyl {A : Type*} (r : ℕ) (x : ℤ → A) : Set (ℤ → A) :=
  {y : ℤ → A | ∀ j : ℤ, -(r : ℤ) ≤ j → j ≤ (r : ℤ) → y j = x j}

private lemma isOpen_cyl {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (r : ℕ) (x : ℤ → A) : IsOpen (cyl r x) := by
  have heq : cyl r x =
      ⋂ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (fun y : ℤ → A => y j) ⁻¹' {x j} := by
    ext y
    simp only [cyl, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h j hj => h j hj.1 hj.2, fun h j h1 h2 => h j ⟨h1, h2⟩⟩
  rw [heq]
  exact isOpen_biInter_finset fun j _ =>
    (isOpen_discrete {x j}).preimage (continuous_apply j)

private lemma mem_cyl_self {A : Type*} (r : ℕ) (x : ℤ → A) : x ∈ cyl r x :=
  fun _ _ _ => rfl

private lemma window_eq_iff_cyl {A : Type*} (r : ℕ) (x y : ℤ → A) :
    window r y 0 = window r x 0 ↔ y ∈ cyl r x := by
  constructor
  · intro h j hj1 hj2
    have hidx : (j + (r : ℤ)).toNat < 2 * r + 1 := by omega
    have hi := congr_fun h ⟨(j + (r : ℤ)).toNat, hidx⟩
    simp only [window, zero_add] at hi
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at hi
    exact hi
  · intro h
    funext i
    simp only [window, zero_add]
    exact h ((i : ℤ) - (r : ℤ)) (by omega) (by omega)

/-- Any continuous map from a compact product space `ℤ → A` (with `A` finite discrete)
to a discrete space `B` depends only on a finite window `[-r, r]`. -/
private lemma continuous_depends_on_window {A B : Type*} [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B]
    {X : Set (ℤ → A)} (hX : IsClosed X)
    {f : (ℤ → A) → B} (hf : ContinuousOn f X) :
    ∃ r : ℕ, ∀ x ∈ X, ∀ y ∈ X, window r y 0 = window r x 0 → f y = f x := by
  -- For each `x ∈ X`, `f ⁻¹' {f x} ∩ X` is open in `X`, so there is a radius `r_x`
  -- such that `cyl r_x x ∩ X ⊆ {y | f y = f x}`.
  have hloc : ∀ x ∈ X, ∃ r : ℕ, ∀ y ∈ X, y ∈ cyl r x → f y = f x := by
    intro x hx
    have hnhds : f ⁻¹' {f x} ∈ nhdsWithin x X := by
      have hcont := hf x hx
      rw [ContinuousWithinAt] at hcont
      exact hcont (isOpen_discrete {f x} |>.mem_nhds rfl)
    rw [mem_nhdsWithin] at hnhds
    obtain ⟨U, hUopen, hxU, hUX⟩ := hnhds
    have hUmem : U ∈ nhds x := hUopen.mem_nhds hxU
    rw [nhds_pi, Filter.mem_pi'] at hUmem
    obtain ⟨I, t, ht, hIt⟩ := hUmem
    let r : ℕ := I.sup (fun j => j.natAbs)
    refine ⟨r, fun y hy hcy => ?_⟩
    have hyU : y ∈ U := by
      apply hIt
      intro j hj
      have hj_le : j.natAbs ≤ r := Finset.le_sup (f := fun j : ℤ => j.natAbs) hj
      have hj1 : -(r : ℤ) ≤ j := by omega
      have hj2 : j ≤ (r : ℤ) := by omega
      have hyx : y j = x j := hcy j hj1 hj2
      rw [hyx]
      exact mem_of_mem_nhds (ht j)
    have hfy : y ∈ f ⁻¹' {f x} := hUX ⟨hyU, hy⟩
    exact hfy
  classical
  let rad : (ℤ → A) → ℕ := fun x => if hx : x ∈ X then (hloc x hx).choose else 0
  have hrad_spec : ∀ x ∈ X, ∀ y ∈ X, y ∈ cyl (rad x) x → f y = f x := by
    intro x hx
    simp only [rad, hx, ↓reduceDIte]
    exact (hloc x hx).choose_spec
  have hcomp : IsCompact X := hX.isCompact
  have hcov' : X ⊆ ⋃ x : X, cyl (rad x.1) x.1 := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_cyl_self (rad x) x⟩
  obtain ⟨T', hT'cov⟩ := hcomp.elim_finite_subcover (fun x : X => cyl (rad x.1) x.1)
    (fun x : X => isOpen_cyl (rad x.1) x.1) hcov'
  let r : ℕ := T'.sup (fun x => rad x.1)
  refine ⟨r, fun x hx y hy hwin => ?_⟩
  have hx_mem : x ∈ ⋃ c ∈ T', cyl (rad c.1) c.1 := hT'cov hx
  simp only [Set.mem_iUnion, exists_prop] at hx_mem
  obtain ⟨c, hcT, hxc⟩ := hx_mem
  have hrc_le : rad c.1 ≤ r := Finset.le_sup (f := fun x : X => rad x.1) hcT
  have hyx : y ∈ cyl r x := (window_eq_iff_cyl r x y).mp hwin
  have hyc : y ∈ cyl (rad c.1) c.1 := by
    intro j hj1 hj2
    have h1 : y j = x j := hyx j (by omega) (by omega)
    have h2 : x j = c.1 j := hxc j hj1 hj2
    exact h1.trans h2
  have hfx : f x = f c.1 := hrad_spec c.1 c.2 x hx hxc
  have hfy : f y = f c.1 := hrad_spec c.1 c.2 y hy hyc
  exact hfy.trans hfx.symm

/-- Every sliding block code is continuous and commutes with the shift. -/
lemma continuous_and_comm_of_isSlidingBlockCode {A B : Type*}
    [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B]
    {F : (ℤ → A) → (ℤ → B)} (hF : IsSlidingBlockCode F) :
    Continuous F ∧ ∀ x, F (shift x) = shift (F x) := by
  obtain ⟨r, φ, hφ⟩ := hF
  constructor
  · rw [continuous_pi_iff]
    intro n
    have heq : (fun x => F x n) = fun x => φ (window r x n) := funext fun x => hφ x n
    rw [heq]
    have hwin_cont : Continuous (fun x : ℤ → A => window r x n) := by
      rw [continuous_pi_iff]
      intro i
      exact continuous_apply (n + (i : ℤ) - (r : ℤ))
    exact continuous_of_discreteTopology.comp hwin_cont
  · intro x
    funext n
    rw [hφ (shift x) n]
    simp only [shift]
    rw [hφ x (n + 1)]
    congr 1
    funext i
    simp only [window, shift]
    congr 1
    ring

/-- **Curtis–Hedlund–Lyndon Theorem (heterogeneous alphabets `A`, `B`)**:
For a finite discrete alphabet `A` and any discrete alphabet `B`, a map
`F : (ℤ → A) → (ℤ → B)` is continuous and shift-commuting if and only if it is a
sliding block code. -/
theorem curtis_hedlund_lyndon_het {A B : Type*} [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B]
    (F : (ℤ → A) → (ℤ → B)) :
    (Continuous F ∧ ∀ x, F (shift x) = shift (F x)) ↔ IsSlidingBlockCode F := by
  constructor
  · rintro ⟨hcont, hcomm⟩
    by_cases hA : Nonempty A
    · obtain ⟨a₀⟩ := hA
      have hf0_cont : Continuous (fun x : ℤ → A => F x 0) :=
        (continuous_apply 0).comp hcont
      obtain ⟨r, hr⟩ := continuous_depends_on_window (X := Set.univ) isClosed_univ
        hf0_cont.continuousOn
      let extBlock : (Fin (2 * r + 1) → A) → (ℤ → A) := fun w j =>
        if h : -(r : ℤ) ≤ j ∧ j ≤ (r : ℤ) then
          w ⟨(j + (r : ℤ)).toNat, by omega⟩
        else a₀
      let φ : (Fin (2 * r + 1) → A) → B := fun w => F (extBlock w) 0
      refine ⟨r, φ, fun x n => ?_⟩
      have hshift : F x n = F (shiftPow n x) 0 := by
        have h := congr_fun (shiftPow_comm hcomm n x) 0
        simpa [shiftPow] using h.symm
      rw [hshift]
      have hwin_eq : window r (extBlock (window r (shiftPow n x) 0)) 0 =
          window r (shiftPow n x) 0 := by
        funext i
        simp only [window, zero_add, extBlock]
        have hcond : -(r : ℤ) ≤ (i : ℤ) - (r : ℤ) ∧ (i : ℤ) - (r : ℤ) ≤ (r : ℤ) := by omega
        simp only [hcond, and_self, ↓reduceDIte]
        congr 1
        omega
      have hFeq : F (shiftPow n x) 0 = F (extBlock (window r (shiftPow n x) 0)) 0 :=
        (hr (shiftPow n x) trivial (extBlock (window r (shiftPow n x) 0)) trivial hwin_eq).symm
      rw [hFeq, window_shiftPow]
    · -- `A` is empty, so `ℤ → A` is empty and the statement is vacuous.
      have hA_empty : IsEmpty A := not_nonempty_iff.mp hA
      refine ⟨0, fun w => False.elim (hA_empty.false (w 0)), fun x => ?_⟩
      exact False.elim (hA_empty.false (x 0))
  · exact continuous_and_comm_of_isSlidingBlockCode

/-- **Curtis–Hedlund–Lyndon Theorem (full shift endomorphisms)**:
For a finite discrete alphabet `A`, a map `F : (ℤ → A) → (ℤ → A)` is continuous and
shift-commuting (`F ∘ σ = σ ∘ F`) if and only if `F` is a sliding block code. -/
theorem curtis_hedlund_lyndon {A : Type*} [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A]
    (F : (ℤ → A) → (ℤ → A)) :
    (Continuous F ∧ ∀ x, F (shift x) = shift (F x)) ↔ IsSlidingBlockCode F :=
  curtis_hedlund_lyndon_het F

/-- **Curtis–Hedlund–Lyndon Theorem on a closed shift-invariant subshift `X ⊆ ℤ → A`**:
If `X` is closed and `σ`-invariant (`∀ x ∈ X, shift x ∈ X ∧ shiftPow (-1) x ∈ X`), and `B`
is nonempty discrete, then `F : (ℤ → A) → (ℤ → B)` is continuous on `X` and shift-commuting
on `X` if and only if `F` agrees on `X` with a sliding block code. -/
theorem curtis_hedlund_lyndon_subshift {A B : Type*} [Fintype A] [Nonempty B]
    [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B]
    {X : Set (ℤ → A)} (hX_closed : IsClosed X)
    (hX_inv : ∀ x ∈ X, shift x ∈ X ∧ shiftPow (-1) x ∈ X)
    (F : (ℤ → A) → (ℤ → B)) :
    (ContinuousOn F X ∧ ∀ x ∈ X, F (shift x) = shift (F x)) ↔
    ∃ (r : ℕ) (φ : (Fin (2 * r + 1) → A) → B),
      ∀ x ∈ X, ∀ n : ℤ, F x n = φ (window r x n) := by
  have hX_pow : ∀ (k : ℤ), ∀ x ∈ X, shiftPow k x ∈ X := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · intro x hx
      have h0 : shiftPow (0 : ℤ) x = x := by funext n; simp [shiftPow]
      rwa [h0]
    · intro m ih x hx
      have h1 : shiftPow ((m : ℤ) + 1) x = shift (shiftPow (m : ℤ) x) := by
        funext n; simp [shift, shiftPow]; ring_nf
      rw [h1]
      exact (hX_inv _ (ih x hx)).1
    · intro m ih x hx
      have h1 : shiftPow (-(m : ℤ) - 1) x = shiftPow (-1) (shiftPow (-(m : ℤ)) x) := by
        funext n; simp [shiftPow]; ring_nf
      rw [h1]
      exact (hX_inv _ (ih x hx)).2
  constructor
  · rintro ⟨hcont, hcomm⟩
    have hpow_comm : ∀ (k : ℤ), ∀ x ∈ X, F (shiftPow k x) = shiftPow k (F x) := by
      have hneg1 : ∀ x ∈ X, F (shiftPow (-1) x) = shiftPow (-1) (F x) := by
        intro x hx
        apply shift_injective
        rw [← hcomm _ (hX_inv x hx).2]
        have h1 : shift (shiftPow (-1) x) = x := by funext n; simp [shift, shiftPow]
        have h2 : shift (shiftPow (-1) (F x)) = F x := by funext n; simp [shift, shiftPow]
        rw [h1, h2]
      intro k
      refine Int.induction_on k ?_ ?_ ?_
      · intro x _
        have h0A : shiftPow (0 : ℤ) x = x := by funext n; simp [shiftPow]
        have h0B : shiftPow (0 : ℤ) (F x) = F x := by funext n; simp [shiftPow]
        rw [h0A, h0B]
      · intro m ih x hx
        have h1 : shiftPow ((m : ℤ) + 1) x = shift (shiftPow (m : ℤ) x) := by
          funext n; simp [shift, shiftPow]; ring_nf
        have h2 : shiftPow ((m : ℤ) + 1) (F x) = shift (shiftPow (m : ℤ) (F x)) := by
          funext n; simp [shift, shiftPow]; ring_nf
        rw [h1, hcomm _ (hX_pow m x hx), ih x hx, ← h2]
      · intro m ih x hx
        have h1 : shiftPow (-(m : ℤ) - 1) x = shiftPow (-1) (shiftPow (-(m : ℤ)) x) := by
          funext n; simp [shiftPow]; ring_nf
        have h2 : shiftPow (-(m : ℤ) - 1) (F x) = shiftPow (-1) (shiftPow (-(m : ℤ)) (F x)) := by
          funext n; simp [shiftPow]; ring_nf
        rw [h1, hneg1 _ (hX_pow (-m) x hx), ih x hx, ← h2]
    have hf0_cont : ContinuousOn (fun x : ℤ → A => F x 0) X :=
      (continuous_apply 0).comp_continuousOn hcont
    obtain ⟨r, hr⟩ := continuous_depends_on_window hX_closed hf0_cont
    classical
    obtain ⟨b₀⟩ := ‹Nonempty B›
    let φ : (Fin (2 * r + 1) → A) → B := fun w =>
      if h : ∃ y ∈ X, window r y 0 = w then F h.choose 0 else b₀
    refine ⟨r, φ, fun x hx n => ?_⟩
    have hshift : F x n = F (shiftPow n x) 0 := by
      have h := congr_fun (hpow_comm n x hx) 0
      simpa [shiftPow] using h.symm
    rw [hshift, ← window_shiftPow r x n]
    have hex : ∃ y ∈ X, window r y 0 = window r (shiftPow n x) 0 :=
      ⟨shiftPow n x, hX_pow n x hx, rfl⟩
    simp only [φ, hex, ↓reduceDIte]
    exact hr hex.choose hex.choose_spec.1 (shiftPow n x) (hX_pow n x hx)
      hex.choose_spec.2.symm
  · rintro ⟨r, φ, hφ⟩
    constructor
    · rw [continuousOn_pi]
      intro n
      have hG_cont : Continuous (fun x : ℤ → A => φ (window r x n)) := by
        have hwin_cont : Continuous (fun x : ℤ → A => window r x n) := by
          rw [continuous_pi_iff]
          intro i
          exact continuous_apply (n + (i : ℤ) - (r : ℤ))
        exact continuous_of_discreteTopology.comp hwin_cont
      exact hG_cont.continuousOn.congr fun x hx => hφ x hx n
    · intro x hx
      funext n
      rw [hφ (shift x) (hX_inv x hx).1 n]
      simp only [shift]
      rw [hφ x hx (n + 1)]
      congr 1
      funext i
      simp only [window, shift]
      congr 1
      ring

end CurtisHedlundLyndon
