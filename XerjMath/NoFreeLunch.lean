module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# No Free Lunch Theorem (Wolpert–Macready)

This file formalizes the **No Free Lunch (NFL) theorem for search and optimization**
(`Q7045226`, Wolpert & Macready 1997): averaged uniformly over all objective functions
`f : X → Y` between finite sets `X` and `Y`, every deterministic non-revisiting `m`-step
black-box search algorithm produces the exact same distribution of observed value traces
`(f(x₁), ..., f(xₘ))`, and hence achieves the exact same average performance under any
performance metric `Φ : (Fin m → Y) → ℝ`.

## Main Definitions

* `NoFreeLunch.SearchAlg X Y m`: a deterministic non-revisiting `m`-step adaptive black-box
  search algorithm querying points of `X` based on prior `(x_i, f(x_i))` observations.
* `NoFreeLunch.runHist`: the `k`-step query-observation history `Fin k → X × Y` of `A` on `f`.
* `NoFreeLunch.querySeq`: the sequence of `m` points queried by `A` on `f`.
* `NoFreeLunch.trace`: the observed value trace `d_m(A, f) : Fin m → Y`.

## Main Results

* `NoFreeLunch.card_trace_eq`: for any algorithm `A` and any trace `y : Fin m → Y`,
  `#{f : X → Y | trace A f = y} = |Y| ^ (|X| - m)`.
* `NoFreeLunch.no_free_lunch_count`: any two algorithms `A₁, A₂` have the exact same number
  of objective functions yielding any given trace `y`.
* `NoFreeLunch.no_free_lunch_sum_formula`:
  `∑ f : X → Y, Φ (trace A f) = |Y| ^ (|X| - m) * ∑ y : Fin m → Y, Φ y`.
* `NoFreeLunch.no_free_lunch_sum`:
  `∑ f : X → Y, Φ (trace A₁ f) = ∑ f : X → Y, Φ (trace A₂ f)` for any `Φ : (Fin m → Y) → ℝ`.
* `NoFreeLunch.no_free_lunch_average`: uniform-average performance is identical for all
  algorithms `A₁, A₂`.
* `NoFreeLunch.no_free_lunch_tradeoff`: if `A₁` strictly outperforms `A₂` on some objective
  function `f₀`, then `A₂` must strictly outperform `A₁` on some other objective function `f₁`.
-/

public section

namespace NoFreeLunch

/-- A deterministic, non-revisiting `m`-step black-box search algorithm on domain `X` and
codomain `Y`: at step `k : Fin m`, given the history `h : Fin k → X × Y` of prior queries
and observed values, `next k h` selects a fresh point in `X` not previously queried. -/
structure SearchAlg (X Y : Type*) (m : ℕ) where
  next : ∀ k : Fin m, (Fin k → X × Y) → X
  non_revisiting : ∀ (k : Fin m) (h : Fin k → X × Y) (i : Fin k), next k h ≠ (h i).1

section Execution

variable {X Y : Type*} {m : ℕ}

/-- The `k`-step execution history `Fin k → X × Y` of algorithm `A` on objective `f`. -/
def runHist (A : SearchAlg X Y m) (f : X → Y) : (k : ℕ) → k ≤ m → (Fin k → X × Y)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
      let prev := runHist A f k (Nat.le_of_succ_le hk)
      let x := A.next ⟨k, hk⟩ prev
      Fin.snoc prev (x, f x)

/-- The sequence of `m` domain points queried by `A` on `f`. -/
def querySeq (A : SearchAlg X Y m) (f : X → Y) : Fin m → X :=
  fun i => (runHist A f m (le_refl m) i).1

/-- The observed value trace `d_m(A, f) : Fin m → Y` of `A` on `f`. -/
def trace (A : SearchAlg X Y m) (f : X → Y) : Fin m → Y :=
  fun i => (runHist A f m (le_refl m) i).2

/-- The deterministic history induced by feeding a fixed trace `y : Fin m → Y` to `A`. -/
private def fixedHist (A : SearchAlg X Y m) (y : Fin m → Y) :
    (k : ℕ) → k ≤ m → (Fin k → X × Y)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
      let prev := fixedHist A y k (Nat.le_of_succ_le hk)
      let x := A.next ⟨k, hk⟩ prev
      Fin.snoc prev (x, y ⟨k, hk⟩)

/-- The deterministic query sequence induced by a fixed trace `y : Fin m → Y`. -/
private def fixedQueries (A : SearchAlg X Y m) (y : Fin m → Y) : Fin m → X :=
  fun i => (fixedHist A y m (le_refl m) i).1

private lemma fixedHist_prefix (A : SearchAlg X Y m) (y : Fin m → Y) :
    ∀ (k : ℕ) (hk : k ≤ m) (j : ℕ) (hj : j ≤ k) (i : Fin j),
      fixedHist A y k hk ⟨i.val, lt_of_lt_of_le i.isLt hj⟩ = fixedHist A y j (le_trans hj hk) i := by
  intro k hk
  induction k with
  | zero =>
    intro j hj i
    have : j = 0 := by omega
    subst this; exact Fin.elim0 i
  | succ k ih =>
    intro j hj i
    by_cases hjk : j ≤ k
    · have hlt : i.val < k := lt_of_lt_of_le i.isLt hjk
      have heq : (⟨i.val, lt_of_lt_of_le i.isLt hj⟩ : Fin (k + 1)) =
          (⟨i.val, hlt⟩ : Fin k).castSucc := by ext; rfl
      rw [heq]
      simp only [fixedHist, Fin.snoc_castSucc]
      exact ih (Nat.le_of_succ_le hk) j hjk i
    · have hjeq : j = k + 1 := by omega
      subst hjeq
      rfl

private lemma runHist_prefix (A : SearchAlg X Y m) (f : X → Y) :
    ∀ (k : ℕ) (hk : k ≤ m) (j : ℕ) (hj : j ≤ k) (i : Fin j),
      runHist A f k hk ⟨i.val, lt_of_lt_of_le i.isLt hj⟩ = runHist A f j (le_trans hj hk) i := by
  intro k hk
  induction k with
  | zero =>
    intro j hj i
    have : j = 0 := by omega
    subst this; exact Fin.elim0 i
  | succ k ih =>
    intro j hj i
    by_cases hjk : j ≤ k
    · have hlt : i.val < k := lt_of_lt_of_le i.isLt hjk
      have heq : (⟨i.val, lt_of_lt_of_le i.isLt hj⟩ : Fin (k + 1)) =
          (⟨i.val, hlt⟩ : Fin k).castSucc := by ext; rfl
      rw [heq]
      simp only [runHist, Fin.snoc_castSucc]
      exact ih (Nat.le_of_succ_le hk) j hjk i
    · have hjeq : j = k + 1 := by omega
      subst hjeq
      rfl

private lemma fixedHist_snd (A : SearchAlg X Y m) (y : Fin m → Y)
    (k : ℕ) (hk : k ≤ m) (i : Fin k) :
    (fixedHist A y k hk i).2 = y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [fixedHist, Fin.snoc_last]
    · simp only [fixedHist, Fin.snoc_castSucc]
      exact ih (Nat.le_of_succ_le hk) j

private lemma runHist_snd (A : SearchAlg X Y m) (f : X → Y)
    (k : ℕ) (hk : k ≤ m) (i : Fin k) :
    (runHist A f k hk i).2 = f (runHist A f k hk i).1 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [runHist, Fin.snoc_last]
    · simp only [runHist, Fin.snoc_castSucc]
      exact ih (Nat.le_of_succ_le hk) j

/-- The deterministic query sequence induced by any trace `y` is injective (no point is
queried twice). -/
private lemma fixedQueries_injective (A : SearchAlg X Y m) (y : Fin m → Y) :
    Function.Injective (fixedQueries A y) := by
  intro i j hij
  by_contra hne
  wlog hlt : i.val < j.val generalizing i j
  · exact this hij.symm (Ne.symm hne) (by omega)
  have hj_eq : fixedQueries A y j =
      A.next j (fixedHist A y j.val (le_of_lt j.isLt)) := by
    unfold fixedQueries
    have h1 := fixedHist_prefix A y m (le_refl m) (j.val + 1) j.isLt (Fin.last j.val)
    have hfin : (⟨(Fin.last j.val).val, lt_of_lt_of_le (Fin.last j.val).isLt j.isLt⟩ : Fin m) = j := by
      ext; simp
    rw [hfin] at h1
    rw [h1]
    simp [fixedHist, Fin.snoc_last]
  have hi_eq : fixedQueries A y i =
      (fixedHist A y j.val (le_of_lt j.isLt) ⟨i.val, hlt⟩).1 := by
    unfold fixedQueries
    have h1 := fixedHist_prefix A y m (le_refl m) j.val (le_of_lt j.isLt) ⟨i.val, hlt⟩
    have hfin : (⟨i.val, lt_of_lt_of_le hlt (le_of_lt j.isLt)⟩ : Fin m) = i := by ext; rfl
    rw [hfin] at h1
    rw [h1]
  have hneq := A.non_revisiting j (fixedHist A y j.val (le_of_lt j.isLt)) ⟨i.val, hlt⟩
  exact hneq (hj_eq.symm.trans (hij.symm.trans hi_eq))

private lemma runHist_eq_fixedHist_of_snd (A : SearchAlg X Y m) (f : X → Y) (y : Fin m → Y)
    (k : ℕ) (hk : k ≤ m)
    (h : ∀ i : Fin k, (runHist A f k hk i).2 = y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) :
    runHist A f k hk = fixedHist A y k hk := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ r ih =>
    have hr : r ≤ m := Nat.le_of_succ_le hk
    have hr_y : ∀ i : Fin r, (runHist A f r hr i).2 = y ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ := fun i => by
      have := h i.castSucc
      simpa [runHist, Fin.snoc_castSucc] using this
    have hr_eq := ih hr hr_y
    have hlast : f (A.next ⟨r, hk⟩ (runHist A f r hr)) = y ⟨r, hk⟩ := by
      have := h (Fin.last r)
      simpa [runHist, Fin.snoc_last] using this
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [runHist, fixedHist, Fin.snoc_last]
      exact Prod.ext (by rw [hr_eq]) hlast
    · simp only [runHist, fixedHist, Fin.snoc_castSucc, hr_eq]

private lemma runHist_eq_fixedHist_of_eval (A : SearchAlg X Y m) (f : X → Y) (y : Fin m → Y)
    (k : ℕ) (hk : k ≤ m)
    (h : ∀ i : Fin k, f (fixedHist A y k hk i).1 = y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) :
    runHist A f k hk = fixedHist A y k hk := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ r ih =>
    have hr : r ≤ m := Nat.le_of_succ_le hk
    have hr_f : ∀ i : Fin r, f (fixedHist A y r hr i).1 = y ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ := fun i => by
      have := h i.castSucc
      simpa [fixedHist, Fin.snoc_castSucc] using this
    have hr_eq := ih hr hr_f
    have hlast : f (A.next ⟨r, hk⟩ (fixedHist A y r hr)) = y ⟨r, hk⟩ := by
      have := h (Fin.last r)
      simpa [fixedHist, Fin.snoc_last] using this
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [runHist, fixedHist, Fin.snoc_last, hr_eq, hlast]
    · simp only [runHist, fixedHist, Fin.snoc_castSucc, hr_eq]

/-- Key characterization: `trace A f = y` if and only if `f` agrees with `y` on the
`y`-determined query sequence `fixedQueries A y`. -/
private lemma trace_eq_iff (A : SearchAlg X Y m) (f : X → Y) (y : Fin m → Y) :
    trace A f = y ↔ ∀ i : Fin m, f (fixedQueries A y i) = y i := by
  constructor
  · intro h i
    have heq := runHist_eq_fixedHist_of_snd A f y m (le_refl m)
      (fun j => by simpa [trace] using congr_fun h j)
    have hsnd := runHist_snd A f m (le_refl m) i
    have htr : (runHist A f m (le_refl m) i).2 = y i := congr_fun h i
    unfold fixedQueries
    rw [← heq, ← hsnd, htr]
  · intro h
    have heq := runHist_eq_fixedHist_of_eval A f y m (le_refl m) h
    funext i
    unfold trace
    rw [heq]
    exact fixedHist_snd A y m (le_refl m) i

end Execution

section NFL

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **Exact Trace Fiber Count**: for any deterministic non-revisiting `m`-step algorithm `A`
and any target trace `y : Fin m → Y`, the number of objective functions `f : X → Y`
producing trace `y` is exactly `|Y| ^ (|X| - m)`. -/
theorem card_trace_eq {m : ℕ} (A : SearchAlg X Y m) (y : Fin m → Y) :
    (Finset.univ.filter (fun f : X → Y => trace A f = y)).card =
    (Fintype.card Y) ^ (Fintype.card X - m) := by
  let q : Fin m → X := fixedQueries A y
  have hq_inj : Function.Injective q := fixedQueries_injective A y
  let Q : Finset X := Finset.univ.image q
  have hQ_card : Q.card = m := by
    rw [Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
  have hQc_card : Qᶜ.card = Fintype.card X - m := by
    rw [Finset.card_compl, hQ_card]
  -- Bijection between `{f : X → Y // trace A f = y}` and `(Qᶜ → Y)`.
  let e : {f : X → Y // trace A f = y} ≃ (↥(Qᶜ : Finset X) → Y) :=
    { toFun := fun f x => f.1 x.1
      invFun := fun g =>
        ⟨fun x =>
          if hx : x ∈ Q then
            y (Finset.mem_image.mp hx).choose
          else
            g ⟨x, Finset.mem_compl.mpr hx⟩,
         by
          rw [trace_eq_iff]
          intro i
          have hmem : q i ∈ Q := Finset.mem_image_of_mem q (Finset.mem_univ i)
          change (if hx : q i ∈ Q then y (Finset.mem_image.mp hx).choose
            else g ⟨q i, Finset.mem_compl.mpr hx⟩) = y i
          simp only [hmem, ↓reduceDIte]
          have hspec := (Finset.mem_image.mp hmem).choose_spec.2
          rw [hq_inj hspec]⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ Q
        · simp only [hx, ↓reduceDIte]
          have hspec : q (Finset.mem_image.mp hx).choose = x :=
            (Finset.mem_image.mp hx).choose_spec.2
          have htr := (trace_eq_iff A f y).mp hf (Finset.mem_image.mp hx).choose
          rw [← htr]
          exact congr_arg f hspec
        · simp only [hx, ↓reduceDIte]
      right_inv := fun g => by
        funext ⟨x, hx⟩
        have hnot : x ∉ Q := Finset.mem_compl.mp hx
        simp only [hnot, ↓reduceDIte] }
  calc (Finset.univ.filter (fun f : X → Y => trace A f = y)).card
      = Fintype.card {f : X → Y // trace A f = y} := (Fintype.card_subtype _).symm
    _ = Fintype.card (↥(Qᶜ : Finset X) → Y) := Fintype.card_congr e
    _ = (Fintype.card Y) ^ (Fintype.card ↥(Qᶜ : Finset X)) := Fintype.card_fun
    _ = (Fintype.card Y) ^ (Fintype.card X - m) := by rw [Fintype.card_coe, hQc_card]

/-- **No Free Lunch Theorem (trace distribution invariance)**:
For any two deterministic non-revisiting `m`-step search algorithms `A₁, A₂` and any trace
`y : Fin m → Y`, the exact same number of objective functions produce trace `y` under `A₁`
and under `A₂`. -/
theorem no_free_lunch_count {m : ℕ} (A₁ A₂ : SearchAlg X Y m) (y : Fin m → Y) :
    (Finset.univ.filter (fun f : X → Y => trace A₁ f = y)).card =
    (Finset.univ.filter (fun f : X → Y => trace A₂ f = y)).card := by
  rw [card_trace_eq A₁ y, card_trace_eq A₂ y]

/-- **Exact Sum Formula**: for any performance metric `Φ : (Fin m → Y) → ℝ`,
`∑ f : X → Y, Φ (trace A f) = |Y| ^ (|X| - m) * ∑ y : Fin m → Y, Φ y`. -/
theorem no_free_lunch_sum_formula {m : ℕ} (A : SearchAlg X Y m) (Φ : (Fin m → Y) → ℝ) :
    ∑ f : X → Y, Φ (trace A f) =
    ((Fintype.card Y) ^ (Fintype.card X - m) : ℝ) * ∑ y : Fin m → Y, Φ y := by
  have hfiber : ∑ f : X → Y, Φ (trace A f) =
      ∑ y : Fin m → Y, ∑ f ∈ Finset.univ.filter (fun f : X → Y => trace A f = y),
        Φ (trace A f) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := trace A)
      (fun _ _ => Finset.mem_univ _)]
  rw [hfiber, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hconst : ∑ f ∈ Finset.univ.filter (fun f : X → Y => trace A f = y), Φ (trace A f) =
      ∑ _f ∈ Finset.univ.filter (fun f : X → Y => trace A f = y), Φ y := by
    apply Finset.sum_congr rfl
    intro f hf
    rw [(Finset.mem_filter.mp hf).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, card_trace_eq A y, Nat.cast_pow]

/-- **No Free Lunch Theorem (Wolpert–Macready, sum form)**:
For any two deterministic non-revisiting `m`-step search algorithms `A₁, A₂` and any
performance metric `Φ : (Fin m → Y) → ℝ`, the sum of performances over all objective
functions `f : X → Y` is identical. -/
theorem no_free_lunch_sum {m : ℕ} (A₁ A₂ : SearchAlg X Y m) (Φ : (Fin m → Y) → ℝ) :
    ∑ f : X → Y, Φ (trace A₁ f) = ∑ f : X → Y, Φ (trace A₂ f) := by
  rw [no_free_lunch_sum_formula A₁ Φ, no_free_lunch_sum_formula A₂ Φ]

/-- **No Free Lunch Theorem (uniform average form)**:
Averaged uniformly over all objective functions `f : X → Y`, any two deterministic
non-revisiting `m`-step search algorithms achieve the exact same expected performance under
any metric `Φ : (Fin m → Y) → ℝ`. -/
theorem no_free_lunch_average {m : ℕ} (A₁ A₂ : SearchAlg X Y m) (Φ : (Fin m → Y) → ℝ) :
    (∑ f : X → Y, Φ (trace A₁ f)) / (Fintype.card (X → Y) : ℝ) =
    (∑ f : X → Y, Φ (trace A₂ f)) / (Fintype.card (X → Y) : ℝ) := by
  rw [no_free_lunch_sum A₁ A₂ Φ]

/-- **No Free Lunch Tradeoff Corollary**:
If algorithm `A₁` strictly outperforms `A₂` on some objective function `f₀`, then there
exists another objective function `f₁` on which `A₂` strictly outperforms `A₁`. -/
theorem no_free_lunch_tradeoff {m : ℕ} (A₁ A₂ : SearchAlg X Y m) (Φ : (Fin m → Y) → ℝ)
    {f₀ : X → Y} (hgt : Φ (trace A₂ f₀) < Φ (trace A₁ f₀)) :
    ∃ f₁ : X → Y, Φ (trace A₁ f₁) < Φ (trace A₂ f₁) := by
  by_contra hle
  push Not at hle
  have hsum_lt : ∑ f : X → Y, Φ (trace A₂ f) < ∑ f : X → Y, Φ (trace A₁ f) :=
    Finset.sum_lt_sum (fun f _ => hle f) ⟨f₀, Finset.mem_univ f₀, hgt⟩
  linarith [no_free_lunch_sum A₁ A₂ Φ]

end NFL

end NoFreeLunch
