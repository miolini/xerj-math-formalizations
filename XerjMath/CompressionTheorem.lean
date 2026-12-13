module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Common

@[expose] public section

namespace CompressionTheorem

/-!
# Blum's Compression Theorem

Formalization of Blum's compression theorem (`Q5157054`) in an abstract
Blum complexity measure `(φ, Φ)`:

- `InClass B f g`: `g` is computable by some program `i` with `Φ_i(x) ≤ f(x)`
  for all sufficiently large `x` (`∀∞ x, Φ_i(x) ≤ f(x)`).
- `IsHonest B f`: `f` is `Φ`-honest (`f = Φ_k` for some total program `k`).
- `compression_theorem`: there exists a computable overhead function `h : ℕ → ℕ → ℕ`
  such that for every `Φ`-honest bound `f`, there exists a total computable `0`-`1`
  function `g` with `g ∈ C(fun x => h x (f x))` and `g ∉ C(f)`.
-/

section Diagonalizer

/-- One step of the priority-free cancellation diagonalizer against all programs `i`
with `Φ_i(x) ≤ f(x)`. Returns `(cancelled_list, output_bit)`. -/
def diagState (Φ_le : ℕ → ℕ → ℕ → Bool) (φ : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :
    ℕ → List ℕ × ℕ
  | 0 =>
    if Φ_le 0 0 (f 0) then
      ([0], if φ 0 0 = 0 then 1 else 0)
    else
      ([], 0)
  | x + 1 =>
    let prev := (diagState Φ_le φ f x).1
    match (List.range (x + 2)).find? (fun i => !(i ∈ prev) && Φ_le i (x + 1) (f (x + 1))) with
    | some i => (i :: prev, if φ i (x + 1) = 0 then 1 else 0)
    | none => (prev, 0)

lemma diagState_bit (Φ_le : ℕ → ℕ → ℕ → Bool) (φ : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (diagState Φ_le φ f x).2 = 0 ∨ (diagState Φ_le φ f x).2 = 1 := by
  cases x with
  | zero =>
    simp only [diagState]
    split_ifs <;> simp
  | succ x =>
    simp only [diagState]
    cases (List.range (x + 2)).find? (fun i =>
        !(i ∈ (diagState Φ_le φ f x).1) && Φ_le i (x + 1) (f (x + 1))) with
    | none => simp
    | some i =>
      dsimp only
      split_ifs <;> simp

lemma diagState_cancelled_mono (Φ_le : ℕ → ℕ → ℕ → Bool) (φ : ℕ → ℕ → ℕ) (f : ℕ → ℕ)
    {x y : ℕ} (hxy : x ≤ y) {i : ℕ} (hi : i ∈ (diagState Φ_le φ f x).1) :
    i ∈ (diagState Φ_le φ f y).1 := by
  induction y with
  | zero =>
    have : x = 0 := by omega
    subst this; exact hi
  | succ y ih =>
    rcases Nat.eq_or_lt_of_le hxy with rfl | hlt
    · exact hi
    · have ih' := ih (Nat.le_of_lt_succ hlt)
      simp only [diagState]
      cases (List.range (y + 2)).find? (fun j =>
          !(j ∈ (diagState Φ_le φ f y).1) && Φ_le j (y + 1) (f (y + 1))) with
      | none => exact ih'
      | some j => exact List.mem_cons_of_mem j ih'

lemma diagState_cancelled_diff (Φ_le : ℕ → ℕ → ℕ → Bool) (φ : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :
    ∀ (x i : ℕ), i ∈ (diagState Φ_le φ f x).1 →
      ∃ y ≤ x, (diagState Φ_le φ f y).2 ≠ φ i y := by
  intro x
  induction x with
  | zero =>
    intro i hi
    simp only [diagState] at hi
    by_cases h0 : Φ_le 0 0 (f 0) = true
    · simp only [h0, ↓reduceIte, List.mem_singleton] at hi
      subst hi
      refine ⟨0, le_rfl, ?_⟩
      simp only [diagState, h0, ↓reduceIte]
      split_ifs <;> omega
    · simp [h0] at hi
  | succ x ih =>
    intro i hi
    simp only [diagState] at hi
    cases hfind : (List.range (x + 2)).find? (fun j =>
        !(j ∈ (diagState Φ_le φ f x).1) && Φ_le j (x + 1) (f (x + 1))) with
    | none =>
      rw [hfind] at hi
      obtain ⟨y, hy, hneq⟩ := ih i hi
      exact ⟨y, Nat.le_succ_of_le hy, hneq⟩
    | some j =>
      rw [hfind] at hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi'
      · refine ⟨x + 1, le_rfl, ?_⟩
        simp only [diagState, hfind]
        split_ifs with hφ <;> omega
      · obtain ⟨y, hy, hneq⟩ := ih i hi'
        exact ⟨y, Nat.le_succ_of_le hy, hneq⟩

private lemma list_range_find?_min (n : ℕ) (p : ℕ → Bool) {j : ℕ}
    (hj : (List.range n).find? p = some j) {m : ℕ} (hm : m < j) : p m = false := by
  rw [List.find?_eq_some_iff_append] at hj
  rcases hj with ⟨_, l₁, l₂, hl, hnone⟩
  have hj_lt : j < n := by
    have : j ∈ l₁ ++ j :: l₂ := by simp
    rw [← hl] at this
    exact List.mem_range.mp this
  have hm_mem : m ∈ l₁ ++ j :: l₂ := by
    rw [← hl]
    exact List.mem_range.mpr (lt_trans hm hj_lt)
  rcases List.mem_append.mp hm_mem with hm1 | hm2
  · simpa using hnone m hm1
  · exfalso
    have hp : (l₁ ++ j :: l₂).Pairwise (· < ·) := hl ▸ List.pairwise_lt_range
    have hp2 : (j :: l₂).Pairwise (· < ·) := (List.pairwise_append.mp hp).2.1
    simp only [List.mem_cons] at hm2
    rcases hm2 with rfl | hm2
    · exact Nat.lt_irrefl _ hm
    · have hlt := (List.pairwise_cons.mp hp2).1 m hm2
      omega

lemma diagState_eventually_cancelled (Φ_le : ℕ → ℕ → ℕ → Bool) (φ : ℕ → ℕ → ℕ) (f : ℕ → ℕ)
    {i N : ℕ} (hbound : ∀ x ≥ N, Φ_le i x (f x) = true) :
    ∃ x : ℕ, i ∈ (diagState Φ_le φ f x).1 := by
  by_contra hnever
  push Not at hnever
  let x₀ := max i N
  let S : ℕ → Finset ℕ := fun x => (diagState Φ_le φ f x).1.toFinset.filter (· < i)
  have hS_card : ∀ x, (S x).card ≤ i := by
    intro x
    have hsub : S x ⊆ Finset.range i := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact hj.2
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hS_grow : ∀ k : ℕ, k ≤ (S (x₀ + k)).card := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hx : x₀ + k + 1 ≥ N := by omega
      have hi_lt : i < x₀ + k + 2 := by omega
      have hi_not : i ∉ (diagState Φ_le φ f (x₀ + k)).1 := hnever (x₀ + k)
      have hpred : (!(i ∈ (diagState Φ_le φ f (x₀ + k)).1) &&
          Φ_le i (x₀ + k + 1) (f (x₀ + k + 1))) = true := by
        simp [hi_not, hbound (x₀ + k + 1) hx]
      have hsome : ∃ j ∈ List.range (x₀ + k + 2),
          (List.range (x₀ + k + 2)).find? (fun m =>
            !(m ∈ (diagState Φ_le φ f (x₀ + k)).1) &&
            Φ_le m (x₀ + k + 1) (f (x₀ + k + 1))) = some j := by
        cases hfind : (List.range (x₀ + k + 2)).find? (fun m =>
            !(m ∈ (diagState Φ_le φ f (x₀ + k)).1) &&
            Φ_le m (x₀ + k + 1) (f (x₀ + k + 1))) with
        | none =>
          have hfalse := List.find?_eq_none.mp hfind i (List.mem_range.mpr hi_lt)
          exact absurd hpred hfalse
        | some j =>
          exact ⟨j, List.mem_of_find?_eq_some hfind, rfl⟩
      rcases hsome with ⟨j, _, hj⟩
      have hj_prop := List.find?_some hj
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hj_prop
      have hj_le : j ≤ i := by
        by_contra hgt
        have hlt_j : i < j := by omega
        have hfalse := list_range_find?_min (x₀ + k + 2) _ hj hlt_j
        rw [hpred] at hfalse
        cases hfalse
      rcases Nat.eq_or_lt_of_le hj_le with rfl | hj_lt
      · exfalso
        apply hnever (x₀ + k + 1)
        simp only [diagState, hj]
        exact List.mem_cons_self
      · have hsub_S : S (x₀ + k) ⊆ S (x₀ + k + 1) := by
          intro m hm
          simp only [S, Finset.mem_filter, List.mem_toFinset] at hm ⊢
          exact ⟨diagState_cancelled_mono Φ_le φ f (Nat.le_succ _) hm.1, hm.2⟩
        have hj_in : j ∈ S (x₀ + k + 1) := by
          simp only [S, Finset.mem_filter, List.mem_toFinset, diagState, hj]
          exact ⟨List.mem_cons_self, hj_lt⟩
        have hj_not_in : j ∉ S (x₀ + k) := by
          simp only [S, Finset.mem_filter, List.mem_toFinset]
          exact fun h => hj_prop.1 h.1
        have hlt_card : (S (x₀ + k)).card < (S (x₀ + k + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub_S, fun heq => hj_not_in (heq ▸ hj_in)⟩)
        have hadd : x₀ + (k + 1) = x₀ + k + 1 := by omega
        rw [hadd]
        omega
  exact absurd (hS_grow (i + 1)) (by have := hS_card (x₀ + (i + 1)); omega)

end Diagonalizer

section BlumComplexity

/-- Abstract Blum complexity measure `(φ, Φ)` with computable overhead closure. -/
structure BlumMeasure where
  Halts : ℕ → ℕ → Prop
  φ : ℕ → ℕ → ℕ
  Φ : ℕ → ℕ → ℕ
  Φ_le : ℕ → ℕ → ℕ → Bool
  Φ_le_spec : ∀ i x y, Φ_le i x y = true ↔ Halts i x ∧ Φ i x ≤ y
  Computable2 : (ℕ → ℕ → ℕ) → Prop
  diag_s_mn : ∃ (s : ℕ → ℕ) (T : ℕ → ℕ → ℕ → ℕ),
    Computable2 (fun x y => (List.range (x + 1)).foldl (fun acc k => max acc (T k x y)) 0) ∧
    ∀ k x, (∀ y, Halts k y) →
      Halts (s k) x ∧ φ (s k) x = (diagState Φ_le φ (Φ k) x).2 ∧ Φ (s k) x ≤ T k x (Φ k x)

/-- Complexity class `C(f)` of total computable functions computed within bound `f` a.e. -/
def InClass (B : BlumMeasure) (f : ℕ → ℕ) (g : ℕ → ℕ) : Prop :=
  ∃ i : ℕ, (∀ x, B.Halts i x ∧ B.φ i x = g x) ∧ ∃ N : ℕ, ∀ x ≥ N, B.Φ i x ≤ f x

/-- A bound `f : ℕ → ℕ` is `Φ`-honest if `f = Φ_k` for some total program `k`. -/
def IsHonest (B : BlumMeasure) (f : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, (∀ x, B.Halts k x) ∧ ∀ x, f x = B.Φ k x

private lemma foldl_max_ge (T : ℕ → ℕ → ℕ → ℕ) (x y : ℕ) :
    ∀ (l : List ℕ) (init : ℕ),
      (∀ k ∈ l, T k x y ≤ l.foldl (fun acc k => max acc (T k x y)) init) ∧
      init ≤ l.foldl (fun acc k => max acc (T k x y)) init := by
  intro l
  induction l with
  | nil =>
    intro init
    simp
  | cons a l ih =>
    intro init
    simp only [List.foldl_cons]
    have ih' := ih (max init (T a x y))
    refine ⟨fun k hk => ?_, le_trans (le_max_left _ _) ih'.2⟩
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact le_trans (le_max_right _ _) ih'.2
    · exact ih'.1 k hk

/-- **Blum's Compression Theorem**: There exists a computable overhead function `h : ℕ → ℕ → ℕ`
such that for every `Φ`-honest bound `f`, there exists a total `0`-`1` function `g` with
`g ∈ C(fun x => h x (f x))` and `g ∉ C(f)`. -/
theorem compression_theorem (B : BlumMeasure) :
    ∃ h : ℕ → ℕ → ℕ, B.Computable2 h ∧
      ∀ f : ℕ → ℕ, IsHonest B f →
        ∃ g : ℕ → ℕ, (∀ x, g x = 0 ∨ g x = 1) ∧
          InClass B (fun x => h x (f x)) g ∧ ¬ InClass B f g := by
  rcases B.diag_s_mn with ⟨s, T, hcomp, hdiag⟩
  let h : ℕ → ℕ → ℕ := fun x y => (List.range (x + 1)).foldl (fun acc k => max acc (T k x y)) 0
  refine ⟨h, hcomp, fun f ⟨k, hktot, hfk⟩ => ?_⟩
  let g : ℕ → ℕ := fun x => (diagState B.Φ_le B.φ (B.Φ k) x).2
  refine ⟨g, fun x => diagState_bit B.Φ_le B.φ (B.Φ k) x, ?_, ?_⟩
  · -- `g ∈ C(fun x => h x (f x))`
    refine ⟨s k, fun x => ⟨(hdiag k x hktot).1, (hdiag k x hktot).2.1⟩, k, fun x hx => ?_⟩
    have hT := (hdiag k x hktot).2.2
    have hmax := (foldl_max_ge T x (B.Φ k x) (List.range (x + 1)) 0).1 k
      (List.mem_range.mpr (by omega))
    dsimp only
    rw [hfk x]
    exact le_trans hT hmax
  · -- `g ∉ C(f)`
    rintro ⟨i, hi_tot, N, hi_bound⟩
    have hle_bool : ∀ x ≥ N, B.Φ_le i x (B.Φ k x) = true := by
      intro x hx
      rw [B.Φ_le_spec]
      exact ⟨(hi_tot x).1, by rw [← hfk x]; exact hi_bound x hx⟩
    obtain ⟨x, hx⟩ := diagState_eventually_cancelled B.Φ_le B.φ (B.Φ k) hle_bool
    obtain ⟨y, _, hy⟩ := diagState_cancelled_diff B.Φ_le B.φ (B.Φ k) x i hx
    exact hy ((hi_tot y).2.symm)

end BlumComplexity

end CompressionTheorem
