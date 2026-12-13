module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Part
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith

/-!
# Blum's Speedup Theorem

This file formalizes **Blum's speedup theorem** (`Q1751105`) in abstract computational
complexity theory.

Given an abstract Blum complexity measure `(eval, step)` on partial functions `ℕ →. ℕ`
satisfying:
1. `dom_eq`: `dom(φ_i) = dom(Φ_i)` for every program `i`,
2. `step_le_decidable`: `Φ_i(x) ≤ y` is decidable,
3. `finite_patch` and `diag_exists`: standard recursion-theoretic closure under finite
   table patching and effective diagonalization (Kleene's recursion theorem + `s-m-n`),

we prove **Blum's speedup theorem** (`BlumSpeedup.blum_speedup`): for every total
computable speedup function `r : ℕ → ℕ`, there exists a total computable `0-1` function
`f : ℕ → ℕ` such that for every program `i` computing `f`, there exists another program `j`
computing `f` with `r (Φ_j x) ≤ Φ_i x` for all sufficiently large `x`.
-/

public section

namespace BlumSpeedup

/-- A cancellation-based diagonalization trace: at each stage `y = X + n`, at most one
index `i` with `k ≤ i ≤ y` is cancelled (the smallest uncancelled `i` satisfying
`cond i y = true`). -/
def cancelTrace (cond : ℕ → ℕ → Bool) (k X : ℕ) (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => S
  | n + 1 =>
    let prev := cancelTrace cond k X S n
    let y := X + n
    let cands := (Finset.Icc k y).filter (fun i => i ∉ prev ∧ cond i y = true)
    if h : cands.Nonempty then insert (cands.min' h) prev else prev

lemma cancelTrace_mono (cond : ℕ → ℕ → Bool) (k X : ℕ) (S : Finset ℕ) :
    ∀ {m n : ℕ}, m ≤ n → cancelTrace cond k X S m ⊆ cancelTrace cond k X S n := by
  intro m n hmn
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    intro z hz
    simp only [cancelTrace]
    split_ifs
    · exact Finset.mem_insert_of_mem (ih hz)
    · exact ih hz

lemma mem_cancelTrace_succ_iff (cond : ℕ → ℕ → Bool) (k X : ℕ) (S : Finset ℕ) (n i : ℕ) :
    i ∈ cancelTrace cond k X S (n + 1) ↔
      i ∈ cancelTrace cond k X S n ∨
        ∃ h : ((Finset.Icc k (X + n)).filter
          (fun j => j ∉ cancelTrace cond k X S n ∧ cond j (X + n) = true)).Nonempty,
          i = ((Finset.Icc k (X + n)).filter
            (fun j => j ∉ cancelTrace cond k X S n ∧ cond j (X + n) = true)).min' h := by
  simp only [cancelTrace]
  split_ifs with h
  · rw [Finset.mem_insert]
    constructor
    · rintro (rfl | hi)
      · exact Or.inr ⟨h, rfl⟩
      · exact Or.inl hi
    · rintro (hi | ⟨_, rfl⟩)
      · exact Or.inr hi
      · exact Or.inl rfl
  · constructor
    · exact Or.inl
    · rintro (hi | ⟨h', _⟩)
      · exact hi
      · exact False.elim (h h')

lemma exists_bound_no_lt_cancel (cond : ℕ → ℕ → Bool) (k : ℕ) :
    ∃ X ≥ k, ∀ n i, i < k →
      i ∈ cancelTrace cond 0 0 Finset.empty (X + n + 1) →
      i ∈ cancelTrace cond 0 0 Finset.empty (X + n) := by
  classical
  let N : ℕ → ℕ := fun i =>
    if h : ∃ n, i ∈ cancelTrace cond 0 0 Finset.empty n then Nat.find h else 0
  let X : ℕ := max k ((Finset.range k).sup N)
  refine ⟨X, le_max_left _ _, fun n i hik hi_succ => ?_⟩
  have hex : ∃ m, i ∈ cancelTrace cond 0 0 Finset.empty m := ⟨X + n + 1, hi_succ⟩
  have hle_N : Nat.find hex ≤ N i := by simp [N, hex]
  have hN_le : N i ≤ X :=
    le_trans (Finset.le_sup (f := N) (Finset.mem_range.mpr hik)) (le_max_right _ _)
  have hle_Xn : Nat.find hex ≤ X + n := le_trans hle_N (by omega)
  exact cancelTrace_mono cond 0 0 Finset.empty hle_Xn (Nat.find_spec hex)

lemma cancelTrace_filter_ge (cond : ℕ → ℕ → Bool) {k X : ℕ}
    (hno : ∀ n i, i < k →
      i ∈ cancelTrace cond 0 0 Finset.empty (X + n + 1) →
      i ∈ cancelTrace cond 0 0 Finset.empty (X + n))
    (n : ℕ) :
    (cancelTrace cond 0 0 Finset.empty (X + n)).filter (fun i => k ≤ i) =
      cancelTrace cond k X ((cancelTrace cond 0 0 Finset.empty X).filter (fun i => k ≤ i)) n := by
  induction n with
  | zero => simp [cancelTrace]
  | succ n ih =>
    let prev0 := cancelTrace cond 0 0 Finset.empty (X + n)
    let prevK := cancelTrace cond k X ((cancelTrace cond 0 0 Finset.empty X).filter (fun i => k ≤ i)) n
    have hprev : prev0.filter (fun i => k ≤ i) = prevK := ih
    let cands0 := (Finset.Icc 0 (X + n)).filter (fun i => i ∉ prev0 ∧ cond i (X + n) = true)
    let candsK := (Finset.Icc k (X + n)).filter (fun i => i ∉ prevK ∧ cond i (X + n) = true)
    have hcands : cands0 = candsK := by
      ext i
      simp only [cands0, candsK, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨_, hiy⟩, hiprev, hcond⟩
        have hki : k ≤ i := by
          by_contra hlt
          have hik : i < k := Nat.lt_of_not_le hlt
          have hne : cands0.Nonempty := ⟨i, by simp [cands0, hiy, hiprev, hcond]⟩
          let m := cands0.min' hne
          have hm_mem : m ∈ cands0 := Finset.min'_mem cands0 hne
          have hm_le : m ≤ i := Finset.min'_le cands0 i (by simp [cands0, hiy, hiprev, hcond])
          have hmk : m < k := lt_of_le_of_lt hm_le hik
          have hm_not : m ∉ prev0 := (Finset.mem_filter.mp hm_mem).2.1
          have hm_in : m ∈ cancelTrace cond 0 0 Finset.empty (X + n + 1) := by
            rw [mem_cancelTrace_succ_iff]
            simpa using Or.inr ⟨hne, rfl⟩
          exact hm_not (hno n m hmk hm_in)
        refine ⟨⟨hki, hiy⟩, ?_, hcond⟩
        rw [← hprev, Finset.mem_filter]
        exact fun h => hiprev h.1
      · rintro ⟨⟨hki, hiy⟩, hiprev, hcond⟩
        refine ⟨⟨Nat.zero_le i, hiy⟩, ?_, hcond⟩
        intro hi0
        apply hiprev
        rw [← hprev, Finset.mem_filter]
        exact ⟨hi0, hki⟩
    have hsucc0 : cancelTrace cond 0 0 Finset.empty (X + (n + 1)) =
        cancelTrace cond 0 0 Finset.empty (X + n + 1) := rfl
    rw [hsucc0]
    simp only [cancelTrace, zero_add]
    change (if h : cands0.Nonempty then insert (cands0.min' h) prev0 else prev0).filter (fun i => k ≤ i) =
      if h : candsK.Nonempty then insert (candsK.min' h) prevK else prevK
    rw [hcands]
    split_ifs with h
    · have hmin_mem := Finset.min'_mem candsK h
      have hmin_ge : k ≤ candsK.min' h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmin_mem).1).1
      rw [Finset.filter_insert]
      simp only [hmin_ge, ↓reduceIte, hprev]
    · exact hprev

/-- An abstract Blum complexity system `(eval, step)` on `ℕ →. ℕ` equipped with standard
recursion-theoretic closure properties (`finite_patch`, `diag_exists`). -/
structure BlumSystem where
  /-- Universal partial computable enumeration `φ_i(x)`. -/
  eval : ℕ → ℕ → Part ℕ
  /-- Blum step-counting measure `Φ_i(x)`. -/
  step : ℕ → ℕ → Part ℕ
  /-- Blum Axiom 1: `dom(φ_i) = dom(Φ_i)`. -/
  dom_eq : ∀ i x, (eval i x).Dom ↔ (step i x).Dom
  /-- Blum Axiom 2: `Φ_i(x) ≤ y` is decidable. -/
  step_le_decidable : ∀ i x y, Decidable (∃ s, s ∈ step i x ∧ s ≤ y)
  /-- Finite table patching: modifying `p` on inputs `< X` yields a program `j` with
  constant additive overhead on `x ≥ X`. -/
  finite_patch : ∀ (p X : ℕ) (table : ℕ → ℕ),
    ∃ j c : ℕ, (∀ x < X, table x ∈ eval j x) ∧
      (∀ x ≥ X, eval j x = eval p x) ∧
      (∀ x ≥ X, ∀ s ∈ step p x, ∃ s' ∈ step j x, s' ≤ s + c)
  /-- Effective diagonalization (Kleene's recursion theorem + `s-m-n`): for any total
  computable bound `R : ℕ → ℕ → ℕ`, there exists a computable family `p k X S` executing
  the Blum cancellation diagonalization with `step (p k X S) x ≤ step (p k k ∅) x + c`
  for `x ≥ X`. -/
  diag_exists : ∀ (R : ℕ → ℕ → ℕ),
    (∃ i_R, ∀ x y, R x y ∈ eval i_R (Nat.pair x y)) →
    ∃ p : ℕ → ℕ → Finset ℕ → ℕ,
      let cond : ℕ → ℕ → Bool := fun i y =>
        @decide (∃ s, s ∈ step (p (i + 1) (i + 1) Finset.empty) y ∧
          ∃ t, t ∈ step i y ∧ t ≤ R y s) (Classical.propDecidable _)
      (∀ k X S x,
        (x < X → 0 ∈ eval (p k X S) x) ∧
        (X ≤ x →
          let prev := cancelTrace cond k X S (x - X)
          let cands := (Finset.Icc k x).filter (fun i => i ∉ prev ∧ cond i x = true)
          (∀ i (hi : i ∈ cands),
            let m := cands.min' ⟨i, hi⟩
            (∃ v, v ∈ eval m x ∧ (if v = 0 then 1 else 0) ∈ eval (p k X S) x)) ∧
          (¬ cands.Nonempty → 0 ∈ eval (p k X S) x))) ∧
      (∀ k X S, ∃ c : ℕ, ∀ x ≥ X, ∀ s ∈ step (p k k Finset.empty) x,
        ∃ s' ∈ step (p k X S) x, s' ≤ s + c)

namespace BlumSystem

/-- A total function `f : ℕ → ℕ` is computable in `B` if some program computes it. -/
def IsComputable (B : BlumSystem) (f : ℕ → ℕ) : Prop :=
  ∃ i, ∀ x, f x ∈ B.eval i x

/-- `f : ℕ → ℕ` is a `0-1` function. -/
def IsZeroOne (f : ℕ → ℕ) : Prop :=
  ∀ x, f x = 0 ∨ f x = 1

/-- **Blum's Speedup Theorem**:
For any total computable speedup function `r : ℕ → ℕ`, there exists a total computable
`0-1` function `f : ℕ → ℕ` such that for every program `i` computing `f`, there exists
another program `j` computing `f` with `r (Φ_j x) ≤ Φ_i x` for all sufficiently large `x`. -/
theorem blum_speedup (B : BlumSystem)
    (r : ℕ → ℕ) (hr : B.IsComputable r)
    (hR_ex : ∀ (r : ℕ → ℕ), B.IsComputable r →
      ∃ R : ℕ → ℕ → ℕ, (∃ i_R, ∀ x y, R x y ∈ B.eval i_R (Nat.pair x y)) ∧
        (∀ x y z, z ≤ y + x → r z ≤ R x y)) :
    ∃ f : ℕ → ℕ, B.IsComputable f ∧ IsZeroOne f ∧
      ∀ i, (∀ x, f x ∈ B.eval i x) →
        ∃ j, (∀ x, f x ∈ B.eval j x) ∧
          ∃ X₀ : ℕ, ∀ x ≥ X₀,
            ∀ s_i ∈ B.step i x, ∀ s_j ∈ B.step j x, r s_j ≤ s_i := by
  obtain ⟨R, hR_comp, hR_bound⟩ := hR_ex r hr
  obtain ⟨p, hp_eval, hp_step⟩ := B.diag_exists R hR_comp
  let cond : ℕ → ℕ → Bool := fun i y =>
    @decide (∃ s, s ∈ B.step (p (i + 1) (i + 1) Finset.empty) y ∧
      ∃ t, t ∈ B.step i y ∧ t ≤ R y s) (Classical.propDecidable _)
  have hp_tot : ∀ k X S x, (B.eval (p k X S) x).Dom := by
    intro k X S x
    have h := hp_eval k X S x
    by_cases hx : x < X
    · exact Part.dom_iff_mem.mpr ⟨0, h.1 hx⟩
    · have hle : X ≤ x := Nat.le_of_not_lt hx
      rcases h.2 hle with ⟨hc1, hc2⟩
      by_cases hne : ((Finset.Icc k x).filter
          (fun i => i ∉ cancelTrace cond k X S (x - X) ∧ cond i x = true)).Nonempty
      · obtain ⟨i, hi⟩ := hne
        obtain ⟨v, _, hv⟩ := hc1 i hi
        exact Part.dom_iff_mem.mpr ⟨if v = 0 then 1 else 0, hv⟩
      · exact Part.dom_iff_mem.mpr ⟨0, hc2 hne⟩
  let f : ℕ → ℕ := fun x => (B.eval (p 0 0 Finset.empty) x).get (hp_tot 0 0 Finset.empty x)
  have hf_comp : B.IsComputable f := ⟨p 0 0 Finset.empty, fun x => Part.get_mem _⟩
  have hf_01 : IsZeroOne f := by
    intro x
    have h := (hp_eval 0 0 Finset.empty x).2 (Nat.zero_le x)
    by_cases hne : ((Finset.Icc 0 x).filter
        (fun i => i ∉ cancelTrace cond 0 0 Finset.empty (x - 0) ∧ cond i x = true)).Nonempty
    · obtain ⟨i, hi⟩ := hne
      obtain ⟨v, _, hv⟩ := h.1 i hi
      have hget : f x = if v = 0 then 1 else 0 := Part.mem_unique (Part.get_mem _) hv
      rw [hget]
      split_ifs <;> simp
    · have hget : f x = 0 := Part.mem_unique (Part.get_mem _) (h.2 hne)
      exact Or.inl hget
  refine ⟨f, hf_comp, hf_01, fun i hi => ?_⟩
  have hi_never : ∀ y, i ∉ cancelTrace cond 0 0 Finset.empty y := by
    intro y hy
    induction y with
    | zero => exact False.elim (Finset.notMem_empty i hy)
    | succ y ih =>
      rw [mem_cancelTrace_succ_iff] at hy
      rcases hy with hy' | ⟨hne, hmin⟩
      · exact ih hy'
      · have hmem := Finset.min'_mem _ hne
        rw [← hmin] at hmem
        have hcond : cond i (0 + y) = true := (Finset.mem_filter.mp hmem).2.2
        have heval := (hp_eval 0 0 Finset.empty y).2 (Nat.zero_le y)
        have hne' : ((Finset.Icc 0 y).filter
            (fun j => j ∉ cancelTrace cond 0 0 Finset.empty (y - 0) ∧ cond j y = true)).Nonempty := by
          simpa using hne
        obtain ⟨i', hi'⟩ := hne'
        have hm_eq : ((Finset.Icc 0 y).filter
            (fun j => j ∉ cancelTrace cond 0 0 Finset.empty (y - 0) ∧ cond j y = true)).min'
            ⟨i', hi'⟩ = i := by
          simpa using hmin.symm
        obtain ⟨v, hv_eval, hv_p⟩ := heval.1 i' hi'
        change v ∈ B.eval (((Finset.Icc 0 y).filter
            (fun j => j ∉ cancelTrace cond 0 0 Finset.empty (y - 0) ∧ cond j y = true)).min'
            ⟨i', hi'⟩) y at hv_eval
        rw [hm_eq] at hv_eval
        have hfi : v = f y := Part.mem_unique hv_eval (hi y)
        have hfp : (if v = 0 then 1 else 0) = f y := Part.mem_unique hv_p (Part.get_mem _)
        rw [hfi] at hfp
        by_cases hf0 : f y = 0 <;> simp [hf0] at hfp
        exact hf0 hfp.symm
  obtain ⟨X, hX_ge, hno⟩ := exists_bound_no_lt_cancel cond (i + 1)
  have hi_cond_false : ∀ x ≥ X, cond i x = false := by
    intro x hx
    by_contra htrue
    have hcond : cond i x = true := Bool.eq_true_of_not_eq_false htrue
    have hix : i ≤ x := le_trans (Nat.le_of_succ_le hX_ge) hx
    have hmem : i ∈ (Finset.Icc 0 x).filter
        (fun j => j ∉ cancelTrace cond 0 0 Finset.empty (x - 0) ∧ cond j x = true) := by
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, hix, true_and, hcond, and_true]
      exact hi_never (x - 0)
    have hne : ((Finset.Icc 0 x).filter
        (fun j => j ∉ cancelTrace cond 0 0 Finset.empty (x - 0) ∧ cond j x = true)).Nonempty :=
      ⟨i, hmem⟩
    let m := ((Finset.Icc 0 x).filter
      (fun j => j ∉ cancelTrace cond 0 0 Finset.empty (x - 0) ∧ cond j x = true)).min' hne
    have hm_mem := Finset.min'_mem _ hne
    have hm_le : m ≤ i := Finset.min'_le _ i hmem
    have hm_lt : m < i + 1 := Nat.lt_succ_of_le hm_le
    have hm_not : m ∉ cancelTrace cond 0 0 Finset.empty (x - 0) :=
      (Finset.mem_filter.mp hm_mem).2.1
    have hm_succ : m ∈ cancelTrace cond 0 0 Finset.empty (X + (x - X) + 1) := by
      rw [show X + (x - X) = x by omega, mem_cancelTrace_succ_iff]
      simpa using Or.inr ⟨hne, rfl⟩
    have hm_in := hno (x - X) m hm_lt hm_succ
    rw [show X + (x - X) = x by omega] at hm_in
    exact hm_not hm_in
  let S := (cancelTrace cond 0 0 Finset.empty X).filter (fun j => i + 1 ≤ j)
  let j₀ := p (i + 1) X S
  have hj₀_eq : ∀ x ≥ X, f x ∈ B.eval j₀ x := by
    intro x hx
    have htrace : (cancelTrace cond 0 0 Finset.empty (X + (x - X))).filter (fun j => i + 1 ≤ j) =
        cancelTrace cond (i + 1) X S (x - X) :=
      cancelTrace_filter_ge cond hno (x - X)
    rw [show X + (x - X) = x by omega] at htrace
    let prev0 := cancelTrace cond 0 0 Finset.empty x
    let prevK := cancelTrace cond (i + 1) X S (x - X)
    let cands0 := (Finset.Icc 0 x).filter (fun j => j ∉ prev0 ∧ cond j x = true)
    let candsK := (Finset.Icc (i + 1) x).filter (fun j => j ∉ prevK ∧ cond j x = true)
    have hcands : cands0 = candsK := by
      ext j
      simp only [cands0, candsK, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨_, hjx⟩, hj0, hcond⟩
        have hjk : i + 1 ≤ j := by
          by_contra hlt
          have hj_lt : j < i + 1 := Nat.lt_of_not_le hlt
          have hne0 : cands0.Nonempty := ⟨j, by simp [cands0, hjx, hj0, hcond]⟩
          let m := cands0.min' hne0
          have hm_mem := Finset.min'_mem cands0 hne0
          have hm_le : m ≤ j := Finset.min'_le cands0 j (by simp [cands0, hjx, hj0, hcond])
          have hm_lt : m < i + 1 := lt_of_le_of_lt hm_le hj_lt
          have hm_not : m ∉ prev0 := (Finset.mem_filter.mp hm_mem).2.1
          have hm_succ : m ∈ cancelTrace cond 0 0 Finset.empty (X + (x - X) + 1) := by
            rw [show X + (x - X) = x by omega, mem_cancelTrace_succ_iff]
            simpa using Or.inr ⟨hne0, rfl⟩
          have hm_in := hno (x - X) m hm_lt hm_succ
          rw [show X + (x - X) = x by omega] at hm_in
          exact hm_not hm_in
        refine ⟨⟨hjk, hjx⟩, ?_, hcond⟩
        dsimp only [prevK]
        rw [← htrace, Finset.mem_filter]
        exact fun h => hj0 h.1
      · rintro ⟨⟨hjk, hjx⟩, hjK, hcond⟩
        refine ⟨⟨Nat.zero_le j, hjx⟩, ?_, hcond⟩
        intro hj0
        apply hjK
        dsimp only [prevK]
        rw [← htrace, Finset.mem_filter]
        exact ⟨hj0, hjk⟩
    have h0 := (hp_eval 0 0 Finset.empty x).2 (Nat.zero_le x)
    have hK := (hp_eval (i + 1) X S x).2 hx
    by_cases hne : candsK.Nonempty
    · obtain ⟨w, hw⟩ := hne
      have hw0 : w ∈ cands0 := hcands ▸ hw
      obtain ⟨v0, hv0_eval, hv0_p⟩ := h0.1 w hw0
      obtain ⟨vK, hvK_eval, hvK_p⟩ := hK.1 w hw
      have hm_eq : cands0.min' ⟨w, hw0⟩ = candsK.min' ⟨w, hw⟩ := by
        congr 1
      have hv_eq : v0 = vK := by
        change v0 ∈ B.eval (cands0.min' ⟨w, hw0⟩) x at hv0_eval
        change vK ∈ B.eval (candsK.min' ⟨w, hw⟩) x at hvK_eval
        rw [hm_eq] at hv0_eval
        exact Part.mem_unique hv0_eval hvK_eval
      have hf_eq : f x = if v0 = 0 then 1 else 0 := Part.mem_unique (Part.get_mem _) hv0_p
      rw [hf_eq, hv_eq]
      exact hvK_p
    · have hne0 : ¬ cands0.Nonempty := hcands ▸ hne
      have hf_eq : f x = 0 := Part.mem_unique (Part.get_mem _) (h0.2 hne0)
      rw [hf_eq]
      exact hK.2 hne
  obtain ⟨j, c₁, hj_lt, hj_ge, hj_step⟩ := B.finite_patch j₀ X f
  obtain ⟨c₂, hp_c₂⟩ := hp_step (i + 1) X S
  refine ⟨j, fun x => ?_, X + c₁ + c₂, fun x hx s_i hs_i s_j hs_j => ?_⟩
  · by_cases hx : x < X
    · exact hj_lt x hx
    · rw [hj_ge x (Nat.le_of_not_lt hx)]
      exact hj₀_eq x (Nat.le_of_not_lt hx)
  · have hxX : X ≤ x := by omega
    have hdom : (B.step (p (i + 1) (i + 1) Finset.empty) x).Dom :=
      (B.dom_eq _ _).mp (hp_tot (i + 1) (i + 1) Finset.empty x)
    obtain ⟨s, hs⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨s₀, hs₀, hs₀_le⟩ := hp_c₂ x hxX s hs
    obtain ⟨s_j', hs_j', hs_j'_le⟩ := hj_step x hxX s₀ hs₀
    have hsj_eq : s_j' = s_j := Part.mem_unique hs_j' hs_j
    rw [hsj_eq] at hs_j'_le
    have hle_sum : s_j ≤ s + x := by omega
    have hr_le : r s_j ≤ R x s := hR_bound x s s_j hle_sum
    have hcond_f := hi_cond_false x hxX
    have hnot_le : ¬ (s_i ≤ R x s) := by
      intro hle
      have hdec : cond i x = true := by
        simp only [cond, decide_eq_true_eq]
        exact ⟨s, hs, s_i, hs_i, hle⟩
      rw [hcond_f] at hdec
      cases hdec
    omega

end BlumSystem

end BlumSpeedup
