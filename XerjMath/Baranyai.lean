module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic

/-!
# Baranyai's Theorem

We formalize Baranyai's theorem (1975) on 1-factorizations of complete uniform hypergraphs:
whenever `1 ≤ r ≤ n` and `r ∣ n`, the complete `r`-uniform hypergraph on `Fin n`
(`Finset.powersetCard r Finset.univ`, of size `Nat.choose n r`) can be partitioned into
`Nat.choose (n - 1) (r - 1)` parallel classes (1-factors), each partitioning `Fin n` into
`n / r` pairwise disjoint `r`-element subsets.

We prove this via Baranyai's inductive network-flow construction:
1. `bipartite_flow_integrality`: any rational flow on a finite bipartite graph with integer
   capacities, supplies, and demands can be rounded to an integer flow (proved by cycle-canceling
   on non-integral edges).
2. `baranyai_induction`: maintaining a decomposition of `Fin k` (`0 ≤ k ≤ n`) into `M`
   parallel classes of `m = n / r` disjoint slots where each `A ⊆ Fin k` appears
   `Nat.choose (n - k) (r - A.card)` times.
3. `baranyai_theorem`: specializing `k = n` yields the exact 1-factorization.
-/

open Finset

public section

namespace Baranyai

section BipartiteFlowIntegrality

private lemma exists_ne_mem_of_sum_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℚ) (hg : ∃ z : ℤ, ∑ i, g i = z) (i₀ : ι)
    (hi₀ : g i₀ ≠ ((g i₀).floor : ℚ)) :
    ∃ i₁ ≠ i₀, g i₁ ≠ ((g i₁).floor : ℚ) := by
  by_contra h
  push Not at h
  obtain ⟨z, hz⟩ := hg
  have hsum : ∑ i, g i = g i₀ + ∑ i ∈ Finset.univ.erase i₀, ((g i).floor : ℚ) := by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    exact h i (Finset.ne_of_mem_erase hi)
  rw [hz] at hsum
  have hint : g i₀ = ((z - ∑ i ∈ Finset.univ.erase i₀, (g i).floor : ℤ) : ℚ) := by
    push_cast
    linarith
  have hfl : (g i₀).floor = z - ∑ i ∈ Finset.univ.erase i₀, (g i).floor := by
    rw [hint, Rat.floor_intCast]
  rw [← hfl] at hint
  exact hi₀ hint

/-- **Bipartite Flow Integrality Theorem**:
if a finite bipartite network with integer capacities `cap`, supplies `sup`, and demands `dem`
admits a rational flow `f`, then it admits an integer flow `g : α → β → ℕ`. -/
theorem bipartite_flow_integrality {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (cap : α → β → ℕ) (sup : α → ℕ) (dem : β → ℕ)
    (f : α → β → ℚ)
    (hf_nonneg : ∀ a b, 0 ≤ f a b)
    (hf_cap : ∀ a b, f a b ≤ (cap a b : ℚ))
    (hf_sup : ∀ a, ∑ b, f a b = (sup a : ℚ))
    (hf_dem : ∀ b, ∑ a, f a b = (dem b : ℚ)) :
    ∃ g : α → β → ℕ,
      (∀ a b, g a b ≤ cap a b) ∧
      (∀ a, ∑ b, g a b = sup a) ∧
      (∀ b, ∑ a, g a b = dem b) := by
  classical
  let nonInt (h : α → β → ℚ) : Finset (α × β) :=
    Finset.univ.filter fun e => h e.1 e.2 ≠ ((h e.1 e.2).floor : ℚ)
  have main : ∀ (k : ℕ) (f : α → β → ℚ),
      (nonInt f).card ≤ k →
      (∀ a b, 0 ≤ f a b) →
      (∀ a b, f a b ≤ (cap a b : ℚ)) →
      (∀ a, ∑ b, f a b = (sup a : ℚ)) →
      (∀ b, ∑ a, f a b = (dem b : ℚ)) →
      ∃ g : α → β → ℕ,
        (∀ a b, g a b ≤ cap a b) ∧
        (∀ a, ∑ b, g a b = sup a) ∧
        (∀ b, ∑ a, g a b = dem b) := by
    intro k
    induction k with
    | zero =>
      intro f hk h0 hcap hsup hdem
      have hzero : nonInt f = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      have hint : ∀ a b, f a b = ((f a b).floor : ℚ) := by
        intro a b
        by_contra hne
        have hmem : (a, b) ∈ nonInt f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hzero] at hmem
        exact Finset.notMem_empty _ hmem
      refine ⟨fun a b => (f a b).floor.toNat, ?_, ?_, ?_⟩
      · intro a b
        have hfl0 : 0 ≤ (f a b).floor := Int.floor_nonneg.mpr (h0 a b)
        have h1 : (((f a b).floor.toNat : ℤ) : ℚ) ≤ (cap a b : ℚ) := by
          rw [Int.toNat_of_nonneg hfl0, ← hint a b]
          exact hcap a b
        exact_mod_cast h1
      · intro a
        have h1 : (∑ b, ((f a b).floor.toNat : ℚ)) = (sup a : ℚ) := by
          rw [← hsup a]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hfl0 : 0 ≤ (f a b).floor := Int.floor_nonneg.mpr (h0 a b)
          have hcast : ((f a b).floor.toNat : ℚ) = ((f a b).floor : ℚ) := by
            exact_mod_cast Int.toNat_of_nonneg hfl0
          rw [hcast, ← hint a b]
        exact_mod_cast h1
      · intro b
        have h1 : (∑ a, ((f a b).floor.toNat : ℚ)) = (dem b : ℚ) := by
          rw [← hdem b]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hfl0 : 0 ≤ (f a b).floor := Int.floor_nonneg.mpr (h0 a b)
          have hcast : ((f a b).floor.toNat : ℚ) = ((f a b).floor : ℚ) := by
            exact_mod_cast Int.toNat_of_nonneg hfl0
          rw [hcast, ← hint a b]
        exact_mod_cast h1
    | succ k ih =>
      intro f hk h0 hcap hsup hdem
      by_cases hcard : (nonInt f).card ≤ k
      · exact ih f hcard h0 hcap hsup hdem
      have hpos : 0 < (nonInt f).card := by omega
      obtain ⟨⟨a₀, b₀⟩, h0_mem⟩ := Finset.card_pos.mp hpos
      have h0_ni : f a₀ b₀ ≠ ((f a₀ b₀).floor : ℚ) := (Finset.mem_filter.mp h0_mem).2
      have hstepA : ∀ a b, f a b ≠ ((f a b).floor : ℚ) →
          ∃ b' ≠ b, f a b' ≠ ((f a b').floor : ℚ) := fun a b hab =>
        exists_ne_mem_of_sum_int (f a) ⟨sup a, hsup a⟩ b hab
      have hstepB : ∀ a b, f a b ≠ ((f a b).floor : ℚ) →
          ∃ a' ≠ a, f a' b ≠ ((f a' b).floor : ℚ) := fun a b hab =>
        exists_ne_mem_of_sum_int (fun x => f x b) ⟨dem b, hdem b⟩ a hab
      -- Build an infinite alternating walk `(wa t, wb t)` of non-integral edges
      let nextStep : (a : α) → (b : β) → f a b ≠ ((f a b).floor : ℚ) →
          { p : α × β // p.1 ≠ a ∧ p.2 ≠ b ∧ f p.1 p.2 ≠ ((f p.1 p.2).floor : ℚ) } :=
        fun a b hab =>
          let hb' := hstepA a b hab
          let b' := Classical.choose hb'
          let hb'_spec := Classical.choose_spec hb'
          let ha' := hstepB a b' hb'_spec.2
          let a' := Classical.choose ha'
          let ha'_spec := Classical.choose_spec ha'
          ⟨(a', b'), ha'_spec.1, hb'_spec.1, ha'_spec.2⟩
      -- Simpler: sequence of pairs `(wa t, wb t)` where `wb t ≠ wb (t-1)`?
      -- Actually, `nextStep` gives `f a b' ≠ floor` AND `f a' b' ≠ floor`!
      -- Let's store `(wa t, wb t)` AND `wa (t+1)` connects to `wb t`!
      let walk : ℕ → { p : α × β // f p.1 p.2 ≠ ((f p.1 p.2).floor : ℚ) } :=
        Nat.rec ⟨(a₀, b₀), h0_ni⟩ fun _ cur =>
          let hb' := hstepA cur.1.1 cur.1.2 cur.2
          let b' := Classical.choose hb'
          let hb'_spec := Classical.choose_spec hb'
          let ha' := hstepB cur.1.1 b' hb'_spec.2
          let a' := Classical.choose ha'
          let ha'_spec := Classical.choose_spec ha'
          ⟨(a', b'), ha'_spec.2⟩
      -- Note: at step t -> t+1, `wb (t+1) ≠ wb t`, `wa (t+1) ≠ wa t`,
      -- `(wa t, wb (t+1))` is non-integral, and `(wa (t+1), wb (t+1))` is non-integral!
      let wa (t : ℕ) : α := (walk t).1.1
      let wb (t : ℕ) : β := (walk t).1.2
      have hwa_ne : ∀ t, wa (t + 1) ≠ wa t := fun t => by
        dsimp [wa, walk]
        let hb'_spec := Classical.choose_spec (hstepA (walk t).1.1 (walk t).1.2 (walk t).2)
        exact (Classical.choose_spec
          (hstepB (walk t).1.1 (Classical.choose (hstepA (walk t).1.1 (walk t).1.2 (walk t).2))
            hb'_spec.2)).1
      have hwb_ne : ∀ t, wb (t + 1) ≠ wb t := fun t => by
        dsimp [wb, walk]
        exact (Classical.choose_spec (hstepA (walk t).1.1 (walk t).1.2 (walk t).2)).1
      have hni_add : ∀ t, f (wa t) (wb (t + 1)) ≠ ((f (wa t) (wb (t + 1))).floor : ℚ) := fun t => by
        dsimp [wa, wb, walk]
        exact (Classical.choose_spec (hstepA (walk t).1.1 (walk t).1.2 (walk t).2)).2
      have hni_diag : ∀ t, f (wa t) (wb t) ≠ ((f (wa t) (wb t)).floor : ℚ) := fun t => (walk t).2
      -- Find minimal-length repeat among `wa` and `wb` in `0..Fintype.card α + 1`
      let N := Fintype.card α + 1
      have hex_rep : ∃ p q : ℕ, p < q ∧ q ≤ N ∧ wa p = wa q := by
        have hnotinj : ¬ Function.Injective (fun i : Fin (N + 1) => wa i.1) := by
          intro hinj
          have hle := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_fin, N] at hle
          omega
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        obtain ⟨i, j, hij, hne⟩ := hnotinj
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨i.1, j.1, h, Nat.le_of_lt_succ j.2, hij⟩
        · exact ⟨j.1, i.1, h, Nat.le_of_lt_succ i.2, hij.symm⟩
      -- Minimize `q - p` over all `p < q ≤ N` with `wa p = wa q ∨ wb p = wb q`
      let pairs := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        fun pq => pq.1 < pq.2 ∧ (wa pq.1 = wa pq.2 ∨ wb pq.1 = wb pq.2)
      have hpairs_ne : pairs.Nonempty := by
        obtain ⟨p, q, hpq, hqN, hwa⟩ := hex_rep
        exact ⟨(p, q), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
           hpq, Or.inl hwa⟩⟩
      obtain ⟨⟨p, q⟩, hpq_mem, hpq_min⟩ :=
        pairs.exists_min_image (fun pq => pq.2 - pq.1) hpairs_ne
      have hpq_spec := Finset.mem_filter.mp hpq_mem
      have hpq : p < q := hpq_spec.2.1
      have hrep : wa p = wa q ∨ wb p = wb q := hpq_spec.2.2
      have hqN : q ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hpq_spec.1).2)
      -- Both `wa` and `wb` are injective on `Ico p q` (actually `wa` on `[p, q)` if `wa p = wa q`,
      -- and `wb` on `[p, q)` ALWAYS, and `wa` on `(p, q]` if `wb p = wb q`)!
      have hwa_inj : Set.InjOn wa (Finset.Ico p q) := by
        intro i hi j hj hij
        have hi' := Finset.mem_coe.mp hi
        have hj' := Finset.mem_coe.mp hj
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hi').2; omega),
               Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hj').2; omega)⟩,
             h, Or.inl hij⟩
          have hle := hpq_min (i, j) hmem
          have := (Finset.mem_Ico.mp hi').1
          have := (Finset.mem_Ico.mp hj').2
          omega
        · have hmem : (j, i) ∈ pairs := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hj').2; omega),
               Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hi').2; omega)⟩,
             h, Or.inl hij.symm⟩
          have hle := hpq_min (j, i) hmem
          have := (Finset.mem_Ico.mp hj').1
          have := (Finset.mem_Ico.mp hi').2
          omega
      have hwb_inj : Set.InjOn wb (Finset.Ico p q) := by
        intro i hi j hj hij
        have hi' := Finset.mem_coe.mp hi
        have hj' := Finset.mem_coe.mp hj
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hi').2; omega),
               Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hj').2; omega)⟩,
             h, Or.inr hij⟩
          have hle := hpq_min (i, j) hmem
          have := (Finset.mem_Ico.mp hi').1
          have := (Finset.mem_Ico.mp hj').2
          omega
        · have hmem : (j, i) ∈ pairs := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hj').2; omega),
               Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hi').2; omega)⟩,
             h, Or.inr hij.symm⟩
          have hle := hpq_min (j, i) hmem
          have := (Finset.mem_Ico.mp hj').1
          have := (Finset.mem_Ico.mp hi').2
          omega
      -- Define forward edges E₊ and backward edges E₋
      let Eplus : Finset (α × β) := (Finset.Ico p q).image fun t => (wa t, wb (t + 1))
      let Eminus : Finset (α × β) := (Finset.Ico p q).image fun t => (wa (t + 1), wb (t + 1))
      --Wait: if `wb p = wb q` vs `wa p = wa q`, let's check both!
      -- If `wa p = wa q`, then `Eplus = {(wa t, wb (t+1)) | t ∈ [p, q)}` and `Eminus = {(wa (t+1), wb (t+1)) | t ∈ [p, q)}`:
      --   for each `a`, `{t ∈ [p, q) | wa t = a}` has size 1 iff `a ∈ wa[p, q)`, and `{t ∈ [p, q) | wa (t+1) = a}` has size 1 iff `a ∈ wa(p, q] = wa[p, q)`!
      --   for each `b`, `{t ∈ [p, q) | wb (t+1) = b}` is the SAME set in both!
      -- If `wb p = wb q`, then `Eplus = {(wa t, wb t) | t ∈ [p, q)}` and `Eminus = {(wa t, wb (t+1)) | t ∈ [p, q)}`!
      --   for each `a`, `{t ∈ [p, q) | wa t = a}` is the SAME set in both!
      --   for each `b`, `{t ∈ [p, q) | wb t = b}` and `{t ∈ [p, q) | wb (t+1) = b}` match!
      -- Let's unify or handle the two cases cleanly via `Eplus` and `Eminus`!
      have hcycle : ∃ (Ep Em : Finset (α × β)),
          Ep.Nonempty ∧ Em.Nonempty ∧ Disjoint Ep Em ∧
          (∀ e ∈ Ep, f e.1 e.2 ≠ ((f e.1 e.2).floor : ℚ)) ∧
          (∀ e ∈ Em, f e.1 e.2 ≠ ((f e.1 e.2).floor : ℚ)) ∧
          (∀ a : α, (Ep.filter fun e => e.1 = a).card = (Em.filter fun e => e.1 = a).card) ∧
          (∀ b : β, (Ep.filter fun e => e.2 = b).card = (Em.filter fun e => e.2 = b).card) := by
        rcases hrep with hwa_eq | hwb_eq
        · refine ⟨Eplus, Eminus, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩)⟩
          · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩)⟩
          · rw [Finset.disjoint_left]
            intro ⟨a, b⟩ h1 h2
            obtain ⟨t₁, ht₁, heq₁⟩ := Finset.mem_image.mp h1
            obtain ⟨t₂, ht₂, heq₂⟩ := Finset.mem_image.mp h2
            have ha : wa t₁ = wa (t₂ + 1) := by
              have h1' := congrArg Prod.fst heq₁
              have h2' := congrArg Prod.fst heq₂
              exact h1'.trans h2'.symm
            have hb : wb (t₁ + 1) = wb (t₂ + 1) := by
              have h1' := congrArg Prod.snd heq₁
              have h2' := congrArg Prod.snd heq₂
              exact h1'.trans h2'.symm
            -- `wb (t₁ + 1) = wb (t₂ + 1)` with `t₁, t₂ ∈ [p, q)`!
            -- Since `wb` is injective on `[p, q)`, if `t₁ + 1 < q` and `t₂ + 1 < q`, `t₁ = t₂`,
            -- contradicting `wa t₁ = wa (t₁ + 1)`!
            -- What if `t₁ + 1 = q` or `t₂ + 1 = q`?
            -- Note `t₁ + 1 ≤ q` and `t₂ + 1 ≤ q`. If `t₁ + 1 = q` and `t₂ + 1 < q`:
            -- then `t₂ + 1 ∈ (p, q)`, and `wb q = wb (t₂ + 1)`, so `(t₂ + 1, q) ∈ pairs` with
            -- `(q - (t₂ + 1)) < q - p` (since `t₂ ≥ p`), contradicting `hpq_min`!
            have ht₁_mem := Finset.mem_Ico.mp ht₁
            have ht₂_mem := Finset.mem_Ico.mp ht₂
            have hwb_inj1 : Set.InjOn (fun t => wb (t + 1)) (Finset.Ico p q) := by
              intro t₁ ht₁ t₂ ht₂ hb
              have ht₁' := Finset.mem_Ico.mp ht₁
              have ht₂' := Finset.mem_Ico.mp ht₂
              by_cases hq1 : t₁ + 1 = q <;> by_cases hq2 : t₂ + 1 = q
              · omega
              · have : (t₂ + 1, q) ∈ pairs := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr
                    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
                   by omega, Or.inr (by rw [← hq1]; exact hb.symm)⟩
                have := hpq_min (t₂ + 1, q) this
                omega
              · have : (t₁ + 1, q) ∈ pairs := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr
                    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
                   by omega, Or.inr (by rw [← hq2]; exact hb)⟩
                have := hpq_min (t₁ + 1, q) this
                omega
              · have := @hwb_inj (t₁ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
                  (t₂ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hb
                omega
            have ht₁₂ := hwb_inj1 ht₁ ht₂ hb
            subst ht₁₂
            exact hwa_ne t₁ ha.symm
          · intro e he
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
            exact hni_add t
          · intro e he
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
            exact hni_diag (t + 1)
          · intro a
            have hinj_p : Set.InjOn (fun t => (wa t, wb (t + 1))) (Finset.Ico p q) := by
              intro t₁ ht₁ t₂ ht₂ heq
              exact hwa_inj ht₁ ht₂ (Prod.ext_iff.mp heq).1
            have hwa_inj1 : Set.InjOn (fun t => wa (t + 1)) (Finset.Ico p q) := by
              intro t₁ ht₁ t₂ ht₂ ha
              dsimp only at ha
              have ht₁' := Finset.mem_Ico.mp ht₁
              have ht₂' := Finset.mem_Ico.mp ht₂
              by_cases hq1 : t₁ + 1 = q <;> by_cases hq2 : t₂ + 1 = q
              · omega
              · rw [hq1, ← hwa_eq] at ha
                have := @hwa_inj p (Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩)
                  (t₂ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) ha
                omega
              · rw [hq2, ← hwa_eq] at ha
                have := @hwa_inj (t₁ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
                  p (Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩) ha
                omega
              · have := @hwa_inj (t₁ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
                  (t₂ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) ha
                omega
            have hinj_m : Set.InjOn (fun t => (wa (t + 1), wb (t + 1))) (Finset.Ico p q) := by
              intro t₁ ht₁ t₂ ht₂ heq
              exact hwa_inj1 ht₁ ht₂ (Prod.ext_iff.mp heq).1
            have hfp : (Eplus.filter fun e => e.1 = a) =
                ((Finset.Ico p q).filter fun t => wa t = a).image (fun t => (wa t, wb (t + 1))) := by
              ext ⟨x, y⟩
              simp only [Eplus, Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨t, ht, hxy⟩, rfl⟩
                exact ⟨t, ⟨ht, (Prod.ext_iff.mp hxy).1⟩, hxy⟩
              · rintro ⟨t, ⟨ht, ha⟩, hxy⟩
                exact ⟨⟨t, ht, hxy⟩, (Prod.ext_iff.mp hxy).1.symm.trans ha⟩
            have hfm : (Eminus.filter fun e => e.1 = a) =
                ((Finset.Ico p q).filter fun t => wa (t + 1) = a).image
                  (fun t => (wa (t + 1), wb (t + 1))) := by
              ext ⟨x, y⟩
              simp only [Eminus, Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨t, ht, hxy⟩, rfl⟩
                exact ⟨t, ⟨ht, (Prod.ext_iff.mp hxy).1⟩, hxy⟩
              · rintro ⟨t, ⟨ht, ha⟩, hxy⟩
                exact ⟨⟨t, ht, hxy⟩, (Prod.ext_iff.mp hxy).1.symm.trans ha⟩
            rw [hfp, hfm, Finset.card_image_of_injOn (hinj_p.mono (Finset.filter_subset _ _)),
              Finset.card_image_of_injOn (hinj_m.mono (Finset.filter_subset _ _))]
            have hiff : (∃ t ∈ Finset.Ico p q, wa t = a) ↔
                (∃ t ∈ Finset.Ico p q, wa (t + 1) = a) := by
              constructor
              · rintro ⟨t, ht, rfl⟩
                have ht' := Finset.mem_Ico.mp ht
                by_cases htp : t = p
                · subst htp
                  exact ⟨q - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
                    rw [Nat.sub_add_cancel (by omega : 1 ≤ q), ← hwa_eq]⟩
                · exact ⟨t - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
                    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]⟩
              · rintro ⟨t, ht, rfl⟩
                have ht' := Finset.mem_Ico.mp ht
                by_cases htq : t + 1 = q
                · exact ⟨p, Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩, by rw [hwa_eq, ← htq]⟩
                · exact ⟨t + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
            by_cases hex : ∃ t ∈ Finset.Ico p q, wa t = a
            · have hex' := hiff.mp hex
              obtain ⟨t₁, ht₁, ha₁⟩ := hex
              obtain ⟨t₂, ht₂, ha₂⟩ := hex'
              have hs1 : (Finset.Ico p q).filter (fun t => wa t = a) = {t₁} := by
                ext t
                simp only [Finset.mem_filter, Finset.mem_singleton]
                exact ⟨fun ⟨ht, ha⟩ => hwa_inj ht ht₁ (ha.trans ha₁.symm),
                  fun h => h ▸ ⟨ht₁, ha₁⟩⟩
              have hs2 : (Finset.Ico p q).filter (fun t => wa (t + 1) = a) = {t₂} := by
                ext t
                simp only [Finset.mem_filter, Finset.mem_singleton]
                exact ⟨fun ⟨ht, ha⟩ => hwa_inj1 ht ht₂ (ha.trans ha₂.symm),
                  fun h => h ▸ ⟨ht₂, ha₂⟩⟩
              rw [hs1, hs2, Finset.card_singleton, Finset.card_singleton]
            · have hex' : ¬ ∃ t ∈ Finset.Ico p q, wa (t + 1) = a := fun h => hex (hiff.mpr h)
              rw [Finset.filter_eq_empty_iff.mpr (fun t ht h => hex ⟨t, ht, h⟩),
                Finset.filter_eq_empty_iff.mpr (fun t ht h => hex' ⟨t, ht, h⟩), Finset.card_empty]
          · intro b
            have hwb_inj1 : Set.InjOn (fun t => wb (t + 1)) (Finset.Ico p q) := by
              intro t₁ ht₁ t₂ ht₂ hb
              have ht₁' := Finset.mem_Ico.mp ht₁
              have ht₂' := Finset.mem_Ico.mp ht₂
              by_cases hq1 : t₁ + 1 = q <;> by_cases hq2 : t₂ + 1 = q
              · omega
              · have : (t₂ + 1, q) ∈ pairs := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr
                    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
                   by omega, Or.inr (by rw [← hq1]; exact hb.symm)⟩
                have := hpq_min (t₂ + 1, q) this
                omega
              · have : (t₁ + 1, q) ∈ pairs := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr
                    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
                   by omega, Or.inr (by rw [← hq2]; exact hb)⟩
                have := hpq_min (t₁ + 1, q) this
                omega
              · have := @hwb_inj (t₁ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
                  (t₂ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hb
                omega
            have hinj_p : Set.InjOn (fun t => (wa t, wb (t + 1))) (Finset.Ico p q) := by
              intro t₁ ht₁ t₂ ht₂ heq
              exact hwb_inj1 ht₁ ht₂ (Prod.ext_iff.mp heq).2
            have hinj_m : Set.InjOn (fun t => (wa (t + 1), wb (t + 1))) (Finset.Ico p q) := by
              intro t₁ ht₁ t₂ ht₂ heq
              exact hwb_inj1 ht₁ ht₂ (Prod.ext_iff.mp heq).2
            have hfp : (Eplus.filter fun e => e.2 = b) =
                ((Finset.Ico p q).filter fun t => wb (t + 1) = b).image (fun t => (wa t, wb (t + 1))) := by
              ext ⟨x, y⟩
              simp only [Eplus, Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨t, ht, hxy⟩, rfl⟩
                exact ⟨t, ⟨ht, (Prod.ext_iff.mp hxy).2⟩, hxy⟩
              · rintro ⟨t, ⟨ht, hb⟩, hxy⟩
                exact ⟨⟨t, ht, hxy⟩, (Prod.ext_iff.mp hxy).2.symm.trans hb⟩
            have hfm : (Eminus.filter fun e => e.2 = b) =
                ((Finset.Ico p q).filter fun t => wb (t + 1) = b).image
                  (fun t => (wa (t + 1), wb (t + 1))) := by
              ext ⟨x, y⟩
              simp only [Eminus, Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨t, ht, hxy⟩, rfl⟩
                exact ⟨t, ⟨ht, (Prod.ext_iff.mp hxy).2⟩, hxy⟩
              · rintro ⟨t, ⟨ht, hb⟩, hxy⟩
                exact ⟨⟨t, ht, hxy⟩, (Prod.ext_iff.mp hxy).2.symm.trans hb⟩
            rw [hfp, hfm, Finset.card_image_of_injOn (hinj_p.mono (Finset.filter_subset _ _)),
              Finset.card_image_of_injOn (hinj_m.mono (Finset.filter_subset _ _))]
        · let Ep' : Finset (α × β) := (Finset.Ico p q).image fun t => (wa t, wb t)
          let Em' : Finset (α × β) := (Finset.Ico p q).image fun t => (wa t, wb (t + 1))
          refine ⟨Ep', Em', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩)⟩
          · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩)⟩
          · rw [Finset.disjoint_left]
            intro ⟨a, b⟩ h1 h2
            obtain ⟨t₁, ht₁, heq₁⟩ := Finset.mem_image.mp h1
            obtain ⟨t₂, ht₂, heq₂⟩ := Finset.mem_image.mp h2
            have ha : wa t₁ = wa t₂ := by
              have h1' := congrArg Prod.fst heq₁
              have h2' := congrArg Prod.fst heq₂
              exact h1'.trans h2'.symm
            have hb : wb t₁ = wb (t₂ + 1) := by
              have h1' := congrArg Prod.snd heq₁
              have h2' := congrArg Prod.snd heq₂
              exact h1'.trans h2'.symm
            have ht₁₂ := hwa_inj ht₁ ht₂ ha
            subst ht₁₂
            exact hwb_ne t₁ hb.symm
          · intro e he
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
            exact hni_diag t
          · intro e he
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
            exact hni_add t
          · intro a
            have hinj_p : Set.InjOn (fun t => (wa t, wb t)) (Finset.Ico p q) := by
              intro t₁ ht₁ t₂ ht₂ heq
              exact hwa_inj ht₁ ht₂ (Prod.ext_iff.mp heq).1
            have hinj_m : Set.InjOn (fun t => (wa t, wb (t + 1))) (Finset.Ico p q) := by
              intro t₁ ht₁ t₂ ht₂ heq
              exact hwa_inj ht₁ ht₂ (Prod.ext_iff.mp heq).1
            have hfp : (Ep'.filter fun e => e.1 = a) =
                ((Finset.Ico p q).filter fun t => wa t = a).image (fun t => (wa t, wb t)) := by
              ext ⟨x, y⟩
              simp only [Ep', Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨t, ht, hxy⟩, rfl⟩
                exact ⟨t, ⟨ht, (Prod.ext_iff.mp hxy).1⟩, hxy⟩
              · rintro ⟨t, ⟨ht, ha⟩, hxy⟩
                exact ⟨⟨t, ht, hxy⟩, (Prod.ext_iff.mp hxy).1.symm.trans ha⟩
            have hfm : (Em'.filter fun e => e.1 = a) =
                ((Finset.Ico p q).filter fun t => wa t = a).image (fun t => (wa t, wb (t + 1))) := by
              ext ⟨x, y⟩
              simp only [Em', Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨t, ht, hxy⟩, rfl⟩
                exact ⟨t, ⟨ht, (Prod.ext_iff.mp hxy).1⟩, hxy⟩
              · rintro ⟨t, ⟨ht, ha⟩, hxy⟩
                exact ⟨⟨t, ht, hxy⟩, (Prod.ext_iff.mp hxy).1.symm.trans ha⟩
            rw [hfp, hfm, Finset.card_image_of_injOn (hinj_p.mono (Finset.filter_subset _ _)),
              Finset.card_image_of_injOn (hinj_m.mono (Finset.filter_subset _ _))]
          · intro b
            have hinj_p : Set.InjOn (fun t => (wa t, wb t)) (Finset.Ico p q) := by
              intro t₁ ht₁ t₂ ht₂ heq
              exact hwb_inj ht₁ ht₂ (Prod.ext_iff.mp heq).2
            have hwb_inj1 : Set.InjOn (fun t => wb (t + 1)) (Finset.Ico p q) := by
              intro t₁ ht₁ t₂ ht₂ hb
              dsimp only at hb
              have ht₁' := Finset.mem_Ico.mp ht₁
              have ht₂' := Finset.mem_Ico.mp ht₂
              by_cases hq1 : t₁ + 1 = q <;> by_cases hq2 : t₂ + 1 = q
              · omega
              · rw [hq1, ← hwb_eq] at hb
                have := @hwb_inj p (Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩)
                  (t₂ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hb
                omega
              · rw [hq2, ← hwb_eq] at hb
                have := @hwb_inj (t₁ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
                  p (Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩) hb
                omega
              · have := @hwb_inj (t₁ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
                  (t₂ + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hb
                omega
            have hinj_m : Set.InjOn (fun t => (wa t, wb (t + 1))) (Finset.Ico p q) := by
              intro t₁ ht₁ t₂ ht₂ heq
              exact hwb_inj1 ht₁ ht₂ (Prod.ext_iff.mp heq).2
            have hfp : (Ep'.filter fun e => e.2 = b) =
                ((Finset.Ico p q).filter fun t => wb t = b).image (fun t => (wa t, wb t)) := by
              ext ⟨x, y⟩
              simp only [Ep', Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨t, ht, hxy⟩, rfl⟩
                exact ⟨t, ⟨ht, (Prod.ext_iff.mp hxy).2⟩, hxy⟩
              · rintro ⟨t, ⟨ht, hb⟩, hxy⟩
                exact ⟨⟨t, ht, hxy⟩, (Prod.ext_iff.mp hxy).2.symm.trans hb⟩
            have hfm : (Em'.filter fun e => e.2 = b) =
                ((Finset.Ico p q).filter fun t => wb (t + 1) = b).image (fun t => (wa t, wb (t + 1))) := by
              ext ⟨x, y⟩
              simp only [Em', Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨t, ht, hxy⟩, rfl⟩
                exact ⟨t, ⟨ht, (Prod.ext_iff.mp hxy).2⟩, hxy⟩
              · rintro ⟨t, ⟨ht, hb⟩, hxy⟩
                exact ⟨⟨t, ht, hxy⟩, (Prod.ext_iff.mp hxy).2.symm.trans hb⟩
            rw [hfp, hfm, Finset.card_image_of_injOn (hinj_p.mono (Finset.filter_subset _ _)),
              Finset.card_image_of_injOn (hinj_m.mono (Finset.filter_subset _ _))]
            have hiff : (∃ t ∈ Finset.Ico p q, wb t = b) ↔
                (∃ t ∈ Finset.Ico p q, wb (t + 1) = b) := by
              constructor
              · rintro ⟨t, ht, rfl⟩
                have ht' := Finset.mem_Ico.mp ht
                by_cases htp : t = p
                · subst htp
                  exact ⟨q - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
                    rw [Nat.sub_add_cancel (by omega : 1 ≤ q), ← hwb_eq]⟩
                · exact ⟨t - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
                    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]⟩
              · rintro ⟨t, ht, rfl⟩
                have ht' := Finset.mem_Ico.mp ht
                by_cases htq : t + 1 = q
                · exact ⟨p, Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩, by rw [hwb_eq, ← htq]⟩
                · exact ⟨t + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
            by_cases hex : ∃ t ∈ Finset.Ico p q, wb t = b
            · have hex' := hiff.mp hex
              obtain ⟨t₁, ht₁, hb₁⟩ := hex
              obtain ⟨t₂, ht₂, hb₂⟩ := hex'
              have hs1 : (Finset.Ico p q).filter (fun t => wb t = b) = {t₁} := by
                ext t
                simp only [Finset.mem_filter, Finset.mem_singleton]
                exact ⟨fun ⟨ht, hb⟩ => hwb_inj ht ht₁ (hb.trans hb₁.symm),
                  fun h => h ▸ ⟨ht₁, hb₁⟩⟩
              have hs2 : (Finset.Ico p q).filter (fun t => wb (t + 1) = b) = {t₂} := by
                ext t
                simp only [Finset.mem_filter, Finset.mem_singleton]
                exact ⟨fun ⟨ht, hb⟩ => hwb_inj1 ht ht₂ (hb.trans hb₂.symm),
                  fun h => h ▸ ⟨ht₂, hb₂⟩⟩
              rw [hs1, hs2, Finset.card_singleton, Finset.card_singleton]
            · have hex' : ¬ ∃ t ∈ Finset.Ico p q, wb (t + 1) = b := fun h => hex (hiff.mpr h)
              rw [Finset.filter_eq_empty_iff.mpr (fun t ht h => hex ⟨t, ht, h⟩),
                Finset.filter_eq_empty_iff.mpr (fun t ht h => hex' ⟨t, ht, h⟩), Finset.card_empty]
      obtain ⟨Ep, Em, hEp_ne, hEm_ne, hdisj, hEp_ni, hEm_ni, hdegA, hdegB⟩ := hcycle
      let S1 := Ep.image fun e => ((f e.1 e.2).floor : ℚ) + 1 - f e.1 e.2
      let S2 := Em.image fun e => f e.1 e.2 - ((f e.1 e.2).floor : ℚ)
      let ε₁ := S1.min' (hEp_ne.image _)
      let ε₂ := S2.min' (hEm_ne.image _)
      let ε := min ε₁ ε₂
      have hε₁_mem : ε₁ ∈ S1 := Finset.min'_mem S1 (hEp_ne.image _)
      have hε₂_mem : ε₂ ∈ S2 := Finset.min'_mem S2 (hEm_ne.image _)
      have hε_pos : 0 < ε := by
        obtain ⟨e₁, he₁, he₁_eq⟩ := Finset.mem_image.mp hε₁_mem
        obtain ⟨e₂, he₂, he₂_eq⟩ := Finset.mem_image.mp hε₂_mem
        have h1 : 0 < ((f e₁.1 e₁.2).floor : ℚ) + 1 - f e₁.1 e₁.2 :=
          sub_pos.mpr (Int.lt_floor_add_one _)
        have h2 : 0 < f e₂.1 e₂.2 - ((f e₂.1 e₂.2).floor : ℚ) := by
          have hle : ((f e₂.1 e₂.2).floor : ℚ) ≤ f e₂.1 e₂.2 := Int.floor_le _
          have hne := hEm_ni e₂ he₂
          exact sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hne))
        exact lt_min (he₁_eq ▸ h1) (he₂_eq ▸ h2)
      have hε_le1 : ∀ e ∈ Ep, ε ≤ ((f e.1 e.2).floor : ℚ) + 1 - f e.1 e.2 := fun e he =>
        (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ he))
      have hε_le2 : ∀ e ∈ Em, ε ≤ f e.1 e.2 - ((f e.1 e.2).floor : ℚ) := fun e he =>
        (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ he))
      let f' : α → β → ℚ := fun a b =>
        if (a, b) ∈ Ep then f a b + ε else if (a, b) ∈ Em then f a b - ε else f a b
      have hf'_nonneg : ∀ a b, 0 ≤ f' a b := by
        intro a b
        dsimp only [f']
        split_ifs with h1 h2
        · linarith [h0 a b, hε_pos]
        · have hfl0 : (0 : ℚ) ≤ ((f a b).floor : ℚ) := by
            exact_mod_cast Int.floor_nonneg.mpr (h0 a b)
          linarith [hε_le2 (a, b) h2]
        · exact h0 a b
      have hf'_cap : ∀ a b, f' a b ≤ (cap a b : ℚ) := by
        intro a b
        dsimp only [f']
        split_ifs with h1 h2
        · have hfl_lt : (f a b).floor < (cap a b : ℤ) := by
            by_contra hge
            push Not at hge
            have h1' : (cap a b : ℚ) ≤ ((f a b).floor : ℚ) := by exact_mod_cast hge
            have h2' : ((f a b).floor : ℚ) ≤ f a b := Int.floor_le _
            have h3' : f a b ≤ (cap a b : ℚ) := hcap a b
            exact hEp_ni (a, b) h1 (by linarith)
          have hfl1 : ((f a b).floor : ℚ) + 1 ≤ (cap a b : ℚ) := by
            exact_mod_cast (by omega : (f a b).floor + 1 ≤ (cap a b : ℤ))
          linarith [hε_le1 (a, b) h1]
        · linarith [hcap a b, hε_pos]
        · exact hcap a b
      have hf'_sup : ∀ a, ∑ b, f' a b = (sup a : ℚ) := by
        intro a
        have hsum_eq : ∑ b, f' a b =
            ∑ b, (f a b + (if (a, b) ∈ Ep then ε else 0) - (if (a, b) ∈ Em then ε else 0)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp only [f']
          by_cases h1 : (a, b) ∈ Ep <;> by_cases h2 : (a, b) ∈ Em
          · exfalso; exact Finset.disjoint_left.mp hdisj h1 h2
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsup a]
        have hp_sum : ∑ b : β, (if (a, b) ∈ Ep then ε else 0) =
            ((Ep.filter fun e => e.1 = a).card : ℚ) * ε := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul]
          congr 1
          congr 1
          refine Finset.card_bij (fun b _ => (a, b)) ?_ ?_ ?_
          · intro b hb; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, rfl⟩
          · intro b₁ _ b₂ _ h; exact (Prod.ext_iff.mp h).2
          · intro ⟨x, y⟩ hxy
            have hxy' := Finset.mem_filter.mp hxy
            rcases hxy'.2 with rfl
            exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy'.1⟩, rfl⟩
        have hm_sum : ∑ b : β, (if (a, b) ∈ Em then ε else 0) =
            ((Em.filter fun e => e.1 = a).card : ℚ) * ε := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul]
          congr 1
          congr 1
          refine Finset.card_bij (fun b _ => (a, b)) ?_ ?_ ?_
          · intro b hb; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, rfl⟩
          · intro b₁ _ b₂ _ h; exact (Prod.ext_iff.mp h).2
          · intro ⟨x, y⟩ hxy
            have hxy' := Finset.mem_filter.mp hxy
            rcases hxy'.2 with rfl
            exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy'.1⟩, rfl⟩
        rw [hp_sum, hm_sum, hdegA a]
        ring
      have hf'_dem : ∀ b, ∑ a, f' a b = (dem b : ℚ) := by
        intro b
        have hsum_eq : ∑ a, f' a b =
            ∑ a, (f a b + (if (a, b) ∈ Ep then ε else 0) - (if (a, b) ∈ Em then ε else 0)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp only [f']
          by_cases h1 : (a, b) ∈ Ep <;> by_cases h2 : (a, b) ∈ Em
          · exfalso; exact Finset.disjoint_left.mp hdisj h1 h2
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, hdem b]
        have hp_sum : ∑ a : α, (if (a, b) ∈ Ep then ε else 0) =
            ((Ep.filter fun e => e.2 = b).card : ℚ) * ε := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul]
          congr 1
          congr 1
          refine Finset.card_bij (fun a _ => (a, b)) ?_ ?_ ?_
          · intro a ha; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl⟩
          · intro a₁ _ a₂ _ h; exact (Prod.ext_iff.mp h).1
          · intro ⟨x, y⟩ hxy
            have hxy' := Finset.mem_filter.mp hxy
            rcases hxy'.2 with rfl
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy'.1⟩, rfl⟩
        have hm_sum : ∑ a : α, (if (a, b) ∈ Em then ε else 0) =
            ((Em.filter fun e => e.2 = b).card : ℚ) * ε := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul]
          congr 1
          congr 1
          refine Finset.card_bij (fun a _ => (a, b)) ?_ ?_ ?_
          · intro a ha; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl⟩
          · intro a₁ _ a₂ _ h; exact (Prod.ext_iff.mp h).1
          · intro ⟨x, y⟩ hxy
            have hxy' := Finset.mem_filter.mp hxy
            rcases hxy'.2 with rfl
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy'.1⟩, rfl⟩
        rw [hp_sum, hm_sum, hdegB b]
        ring
      have hssub : nonInt f' ⊂ nonInt f := by
        rw [Finset.ssubset_iff_of_subset]
        · rcases le_total ε₁ ε₂ with hle | hle
          · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hε₁_mem
            refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEp_ni e he⟩, ?_⟩
            intro hmem
            have hni := (Finset.mem_filter.mp hmem).2
            have hval : f' e.1 e.2 = (((f e.1 e.2).floor + 1 : ℤ) : ℚ) := by
              dsimp only [f']
              simp only [he, ↓reduceIte]
              have hε_eq : ε = ε₁ := min_eq_left hle
              rw [hε_eq, ← heq]
              push_cast
              ring
            apply hni
            rw [hval, Rat.floor_intCast]
          · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hε₂_mem
            refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEm_ni e he⟩, ?_⟩
            intro hmem
            have hni := (Finset.mem_filter.mp hmem).2
            have hval : f' e.1 e.2 = ((f e.1 e.2).floor : ℚ) := by
              dsimp only [f']
              have hnot : e ∉ Ep := fun h => Finset.disjoint_left.mp hdisj h he
              simp only [hnot, he, ↓reduceIte]
              have hε_eq : ε = ε₂ := min_eq_right hle
              rw [hε_eq, ← heq]
              ring
            apply hni
            rw [hval, Rat.floor_intCast]
        · intro e he
          have he' := (Finset.mem_filter.mp he).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro hint
          apply he'
          have h1 : e ∉ Ep := fun h => hEp_ni e h hint
          have h2 : e ∉ Em := fun h => hEm_ni e h hint
          dsimp only [f']
          simp only [h1, h2, ↓reduceIte]
          exact hint
      have hcard' : (nonInt f').card ≤ k := by
        have hlt : (nonInt f').card < (nonInt f).card := Finset.card_lt_card hssub
        omega
      exact ih f' hcard' hf'_nonneg hf'_cap hf'_sup hf'_dem
  exact main (nonInt f).card f le_rfl hf_nonneg hf_cap hf_sup hf_dem

end BipartiteFlowIntegrality

section BaranyaiTheorem

private lemma choose_mul_div_eq {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (hdvd : r ∣ n) :
    Nat.choose (n - 1) (r - 1) * (n / r) = Nat.choose n r := by
  have hn1 : 1 ≤ n := hr1.trans hrn
  have h1 : n * Nat.choose (n - 1) (r - 1) = r * Nat.choose n r := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
    rw [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hr1] at h
    rw [h, mul_comm]
  have h2 : (n / r) * r = n := Nat.div_mul_cancel hdvd
  have h3 : r * (Nat.choose (n - 1) (r - 1) * (n / r)) = r * Nat.choose n r := by
    calc r * (Nat.choose (n - 1) (r - 1) * (n / r))
        = ((n / r) * r) * Nat.choose (n - 1) (r - 1) := by ring
      _ = n * Nat.choose (n - 1) (r - 1) := by rw [h2]
      _ = r * Nat.choose n r := h1
  exact Nat.eq_of_mul_eq_mul_left hr1 h3

private lemma choose_sub_mul_eq {a b : ℕ} (hb : b ≤ a) (hpos : 0 < b) :
    b * Nat.choose a b = a * Nat.choose (a - 1) (b - 1) := by
  have ha : 1 ≤ a := hpos.trans_le hb
  have h := Nat.add_one_mul_choose_eq (a - 1) (b - 1)
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hpos] at h
  rw [h]
  ring

/-- Inductive invariant for Baranyai's theorem at stage `k ≤ n`:
there exists a family `S : Fin M → Fin m → Finset (Fin n)` of `M = C(n-1, r-1)` parallel classes
with `m = n / r` slots each, partitioning `{x : Fin n | x.1 < k}` in each class, such that every
`A ⊆ {x | x.1 < k}` appears `C(n - k, r - |A|)` times (when `|A| ≤ r`, else `0`). -/
theorem baranyai_induction {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (hdvd : r ∣ n) :
    ∀ k : ℕ, k ≤ n →
      ∃ S : Fin (Nat.choose (n - 1) (r - 1)) → Fin (n / r) → Finset (Fin n),
        (∀ j i, S j i ⊆ Finset.univ.filter (fun x : Fin n => x.1 < k)) ∧
        (∀ j, ((Finset.univ : Finset (Fin (n / r))) : Set (Fin (n / r))).PairwiseDisjoint (S j)) ∧
        (∀ j, (Finset.univ : Finset (Fin (n / r))).biUnion (S j) =
          Finset.univ.filter (fun x : Fin n => x.1 < k)) ∧
        (∀ A : Finset (Fin n), A ⊆ Finset.univ.filter (fun x : Fin n => x.1 < k) →
          ((Finset.univ : Finset (Fin (Nat.choose (n - 1) (r - 1)) × Fin (n / r))).filter
            fun ji => S ji.1 ji.2 = A).card =
              if A.card ≤ r then Nat.choose (n - k) (r - A.card) else 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ _ => ∅, ?_, ?_, ?_, ?_⟩
    · intro j i; exact Finset.empty_subset _
    · intro j i₁ _ i₂ _ _; exact Finset.disjoint_empty_left _
    · intro j
      ext x
      simp
    · intro A hA
      have hA_empty : A = ∅ := by
        exact Finset.eq_empty_of_forall_notMem fun x hx => by
          have := (Finset.mem_filter.mp (hA hx)).2
          omega
      subst hA_empty
      simp only [Finset.card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      simp only [Finset.filter_true, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
      exact choose_mul_div_eq hr1 hrn hdvd
  | succ k ih =>
    intro hk_le
    obtain ⟨S, hS_sub, hS_disj, hS_union, hS_cnt⟩ := ih (Nat.le_of_succ_le hk_le)
    let M := Nat.choose (n - 1) (r - 1)
    let m := n / r
    let Vk : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.1 < k)
    let Rset := Vk.powerset
    let cap : Fin M → Rset → ℕ := fun j A =>
      (Finset.univ.filter fun i : Fin m => S j i = A.1).card
    let sup : Fin M → ℕ := fun _ => 1
    let dem : Rset → ℕ := fun A =>
      if A.1.card < r then Nat.choose (n - k - 1) (r - A.1.card - 1) else 0
    have hnk_pos : 0 < n - k := by omega
    let f : Fin M → Rset → ℚ := fun j A =>
      (cap j A : ℚ) * ((r : ℚ) - (A.1.card : ℚ)) / ((n - k : ℕ) : ℚ)
    have hf_nonneg : ∀ j A, 0 ≤ f j A := by
      intro j A
      dsimp only [f]
      by_cases hcap0 : cap j A = 0
      · simp [hcap0]
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcap0)
        have hi_eq : S j i = A.1 := (Finset.mem_filter.mp hi).2
        have hcnt := hS_cnt A.1 (Finset.mem_powerset.mp A.2)
        have hcnt_pos : 0 < (if A.1.card ≤ r then Nat.choose (n - k) (r - A.1.card) else 0) := by
          rw [← hcnt]
          exact Finset.card_pos.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq⟩⟩
        have hle : A.1.card ≤ r := by
          by_contra hgt
          simp only [hgt, ↓reduceIte] at hcnt_pos
          omega
        have h1 : (0 : ℚ) ≤ (r : ℚ) - (A.1.card : ℚ) := by
          have : (A.1.card : ℚ) ≤ (r : ℚ) := by exact_mod_cast hle
          linarith
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) (Nat.cast_nonneg _)
    have hf_cap : ∀ j A, f j A ≤ (cap j A : ℚ) := by
      intro j A
      dsimp only [f]
      by_cases hcap0 : cap j A = 0
      · simp [hcap0]
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcap0)
        have hi_eq : S j i = A.1 := (Finset.mem_filter.mp hi).2
        have hcnt := hS_cnt A.1 (Finset.mem_powerset.mp A.2)
        have hcnt_pos : 0 < (if A.1.card ≤ r then Nat.choose (n - k) (r - A.1.card) else 0) := by
          rw [← hcnt]
          exact Finset.card_pos.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq⟩⟩
        have hle_r : A.1.card ≤ r := by
          by_contra hgt
          simp only [hgt, ↓reduceIte] at hcnt_pos
          omega
        simp only [hle_r, ↓reduceIte] at hcnt_pos
        have hle_nk : r - A.1.card ≤ n - k := by
          by_contra hgt
          rw [Nat.choose_eq_zero_of_lt (by omega)] at hcnt_pos
          omega
        have hnum_le : (r : ℚ) - (A.1.card : ℚ) ≤ ((n - k : ℕ) : ℚ) := by
          have : (r : ℕ) - A.1.card ≤ n - k := hle_nk
          have h1 : ((r - A.1.card : ℕ) : ℚ) ≤ ((n - k : ℕ) : ℚ) := by exact_mod_cast this
          rw [Nat.cast_sub hle_r] at h1
          exact h1
        have hden_pos : (0 : ℚ) < ((n - k : ℕ) : ℚ) := by exact_mod_cast hnk_pos
        rw [div_le_iff₀ hden_pos]
        exact mul_le_mul_of_nonneg_left hnum_le (Nat.cast_nonneg _)
    have hf_sup : ∀ j, ∑ A : Rset, f j A = (sup j : ℚ) := by
      intro j
      dsimp only [f, sup]
      rw [← Finset.sum_div]
      have hnum : ∑ A : Rset, (cap j A : ℚ) * ((r : ℚ) - (A.1.card : ℚ)) = ((n - k : ℕ) : ℚ) := by
        have hpart : ∀ A : Rset, (cap j A : ℚ) * ((r : ℚ) - (A.1.card : ℚ)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
              (⟨S j i, Finset.mem_powerset.mpr (hS_sub j i)⟩ : Rset) = A),
              ((r : ℚ) - ((S j i).card : ℚ)) := by
          intro A
          have hfilt : (Finset.univ.filter fun i : Fin m =>
              (⟨S j i, Finset.mem_powerset.mpr (hS_sub j i)⟩ : Rset) = A) =
              Finset.univ.filter (fun i : Fin m => S j i = A.1) := by
            ext i; simp [Subtype.ext_iff]
          rw [hfilt]
          have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin m => S j i = A.1),
              ((r : ℚ) - ((S j i).card : ℚ)) =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin m => S j i = A.1), ((r : ℚ) - (A.1.card : ℚ)) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [(Finset.mem_filter.mp hi).2]
          rw [hsum, Finset.sum_const, nsmul_eq_mul]
        simp_rw [hpart]
        rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun i : Fin m => (⟨S j i, Finset.mem_powerset.mpr (hS_sub j i)⟩ : Rset))
          (fun _ _ => Finset.mem_univ _)]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hsum_card : ∑ i : Fin m, ((S j i).card : ℚ) = (k : ℚ) := by
          have hnat : ∑ i : Fin m, (S j i).card = k := by
            rw [← Finset.card_biUnion (hS_disj j)]
            rw [hS_union j]
            have hVk_card : Vk.card = k := by
              have hbij : Vk.card = (Finset.range k).card := by
                refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
                · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
                · intro x₁ _ x₂ _ h; exact Fin.ext h
                · intro y hy
                  have hy' := Finset.mem_range.mp hy
                  exact ⟨⟨y, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩, rfl⟩
              rw [hbij, Finset.card_range]
            exact hVk_card
          exact_mod_cast hnat
        rw [hsum_card]
        have hmr : (m : ℚ) * (r : ℚ) = (n : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        rw [hmr, Nat.cast_sub (Nat.le_of_succ_le hk_le)]
      rw [hnum, div_self (by exact_mod_cast hnk_pos.ne')]
      simp
    have hf_dem : ∀ A : Rset, ∑ j : Fin M, f j A = (dem A : ℚ) := by
      intro A
      dsimp only [f, dem]
      rw [← Finset.sum_div, ← Finset.sum_mul]
      have hsum_cap : (∑ j : Fin M, (cap j A : ℚ)) =
          ((if A.1.card ≤ r then Nat.choose (n - k) (r - A.1.card) else 0 : ℕ) : ℚ) := by
        rw [← hS_cnt A.1 (Finset.mem_powerset.mp A.2)]
        have hnat : ∑ j : Fin M, cap j A =
            ((Finset.univ : Finset (Fin M × Fin m)).filter fun ji => S ji.1 ji.2 = A.1).card := by
          have h1 : (Finset.univ : Finset (Fin M × Fin m)).filter (fun ji => S ji.1 ji.2 = A.1) =
              Finset.univ.biUnion fun j : Fin M =>
                (Finset.univ.filter fun i : Fin m => S j i = A.1).map
                  ⟨fun i => (j, i), fun i₁ i₂ h => (Prod.ext_iff.mp h).2⟩ := by
            ext ⟨j, i⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_map]
            constructor
            · intro h; exact ⟨j, i, h, rfl⟩
            · rintro ⟨a, a₁, h, heq⟩
              have := Prod.ext_iff.mp heq
              rcases this.1 with rfl
              rcases this.2 with rfl
              exact h
          have hdisj_map : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint
              (fun j => (Finset.univ.filter fun i : Fin m => S j i = A.1).map
                ⟨fun i => (j, i), fun i₁ i₂ h => (Prod.ext_iff.mp h).2⟩) := by
            intro j₁ _ j₂ _ hj
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro ⟨a, b⟩ h1 h2
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            obtain ⟨i₁, _, heq₁⟩ := h1
            obtain ⟨i₂, _, heq₂⟩ := h2
            exact hj ((Prod.ext_iff.mp (heq₁.trans heq₂.symm)).1)
          rw [h1, Finset.card_biUnion hdisj_map]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.card_map]
        exact_mod_cast hnat
      rw [hsum_cap]
      by_cases hlt : A.1.card < r
      · have hle : A.1.card ≤ r := hlt.le
        simp only [hle, hlt, ↓reduceIte]
        have hpos_sub : 0 < r - A.1.card := by omega
        by_cases hle_nk : r - A.1.card ≤ n - k
        · have h1 := choose_sub_mul_eq hle_nk hpos_sub
          have h1' : ((r - A.1.card : ℕ) : ℚ) * (Nat.choose (n - k) (r - A.1.card) : ℚ) =
              ((n - k : ℕ) : ℚ) * (Nat.choose (n - k - 1) (r - A.1.card - 1) : ℚ) := by
            exact_mod_cast h1
          rw [Nat.cast_sub hle] at h1'
          rw [mul_comm, h1']
          have hden_ne : ((n - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hnk_pos.ne'
          field_simp [hden_ne]
        · have hlt_nk : n - k < r - A.1.card := by omega
          have hlt_nk1 : n - k - 1 < r - A.1.card - 1 := by omega
          rw [Nat.choose_eq_zero_of_lt hlt_nk, Nat.choose_eq_zero_of_lt hlt_nk1]
          simp
      · simp only [hlt, ↓reduceIte]
        by_cases heq : A.1.card = r
        · rw [heq]; simp
        · have hgt : ¬ A.1.card ≤ r := by omega
          simp only [hgt, ↓reduceIte]; simp
    obtain ⟨g, hg_cap, hg_sup, hg_dem⟩ :=
      bipartite_flow_integrality cap sup dem f hf_nonneg hf_cap hf_sup hf_dem
    have hex_slot : ∀ j : Fin M, ∃ i : Fin m,
        g j ⟨S j i, Finset.mem_powerset.mpr (hS_sub j i)⟩ = 1 := by
      intro j
      have hsum1 := hg_sup j
      dsimp only [sup] at hsum1
      have hexA : ∃ A : Rset, g j A = 1 := by
        by_contra hnone
        push Not at hnone
        have h0 : ∀ A : Rset, g j A = 0 ∨ 2 ≤ g j A := fun A => by
          have := hnone A; omega
        by_cases hex2 : ∃ A : Rset, 2 ≤ g j A
        · obtain ⟨A₀, hA₀⟩ := hex2
          have hge2 : 2 ≤ ∑ A : Rset, g j A :=
            hA₀.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ A₀))
          omega
        · push Not at hex2
          have hzero : ∀ A : Rset, g j A = 0 := fun A => by
            rcases h0 A with h | h
            · exact h
            · exfalso; exact (hex2 A).not_ge h
          simp [hzero] at hsum1
      obtain ⟨A, hA⟩ := hexA
      have hcap_pos : 0 < cap j A := by
        have := hg_cap j A; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hcap_pos
      have hi_eq : S j i = A.1 := (Finset.mem_filter.mp hi).2
      refine ⟨i, ?_⟩
      have hsub_eq : (⟨S j i, Finset.mem_powerset.mpr (hS_sub j i)⟩ : Rset) = A :=
        Subtype.ext hi_eq
      rwa [hsub_eq]
    let slot : Fin M → Fin m := fun j => Classical.choose (hex_slot j)
    have hslot_spec : ∀ j : Fin M,
        g j ⟨S j (slot j), Finset.mem_powerset.mpr (hS_sub j (slot j))⟩ = 1 :=
      fun j => Classical.choose_spec (hex_slot j)
    have hg_eq_ite : ∀ j : Fin M, ∀ A : Rset,
        g j A = if A = ⟨S j (slot j), Finset.mem_powerset.mpr (hS_sub j (slot j))⟩ then 1 else 0 := by
      intro j A
      let A₀ : Rset := ⟨S j (slot j), Finset.mem_powerset.mpr (hS_sub j (slot j))⟩
      by_cases hA : A = A₀
      · subst hA; dsimp only [A₀]; simp only [ite_true]; exact hslot_spec j
      · dsimp only [A₀] at hA; rw [ite_eq_right_iff.mpr (fun h => absurd h hA)]
        have hsum1 := hg_sup j
        dsimp only [sup] at hsum1
        have hle : g j A₀ + g j A ≤ ∑ X : Rset, g j X := by
          have h1 : g j A₀ + g j A = ∑ X ∈ ({A₀, A} : Finset Rset), g j X := by
            rw [Finset.sum_pair (Ne.symm hA)]
          rw [h1]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [hslot_spec j, hsum1] at hle
        omega
    let xk : Fin n := ⟨k, hk_le⟩
    have hxk_val : xk.1 = k := rfl
    let S' : Fin M → Fin m → Finset (Fin n) := fun j i =>
      if i = slot j then insert xk (S j i) else S j i
    refine ⟨S', ?_, ?_, ?_, ?_⟩
    · intro j i x hx
      dsimp only [S'] at hx
      split_ifs at hx with hi
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩
        · have hx'' := (Finset.mem_filter.mp (hS_sub j i hx')).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt hx''⟩
      · have hx'' := (Finset.mem_filter.mp (hS_sub j i hx)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt hx''⟩
    · intro j i₁ _ i₂ _ hij
      dsimp only [Function.onFun, S']
      have hdisj := hS_disj j (Finset.mem_coe.mpr (Finset.mem_univ i₁))
        (Finset.mem_coe.mpr (Finset.mem_univ i₂)) hij
      have hxk1 : xk ∉ S j i₁ := fun h => by
        have := (Finset.mem_filter.mp (hS_sub j i₁ h)).2
        omega
      have hxk2 : xk ∉ S j i₂ := fun h => by
        have := (Finset.mem_filter.mp (hS_sub j i₂ h)).2
        omega
      split_ifs with h1 h2
      · exfalso; exact hij (h1.trans h2.symm)
      · exact Finset.disjoint_insert_left.mpr ⟨hxk2, hdisj⟩
      · exact Finset.disjoint_insert_right.mpr ⟨hxk1, hdisj⟩
      · exact hdisj
    · intro j
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, hx⟩
        dsimp only [S'] at hx
        split_ifs at hx with hi
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (Finset.mem_filter.mp (hS_sub j i hx')).2
        · exact Nat.lt_succ_of_lt (Finset.mem_filter.mp (hS_sub j i hx)).2
      · intro hx_lt
        by_cases hxk : x = xk
        · subst hxk
          refine ⟨slot j, ?_⟩
          dsimp only [S']
          simp only [↓reduceIte]
          exact Finset.mem_insert_self _ _
        · have hx_lt' : x.1 < k := by
            have : x.1 ≠ k := fun h => hxk (Fin.ext h)
            omega
          have hx_mem : x ∈ (Finset.univ.filter fun y : Fin n => y.1 < k) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lt'⟩
          rw [← hS_union j] at hx_mem
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx_mem
          refine ⟨i, ?_⟩
          dsimp only [S']
          split_ifs
          · exact Finset.mem_insert_of_mem hi
          · exact hi
    · intro B hB
      by_cases hxk : xk ∈ B
      · let A := B.erase xk
        have hA_sub : A ⊆ Vk := by
          intro y hy
          have hy' := Finset.mem_erase.mp hy
          have hyB := (Finset.mem_filter.mp (hB hy'.2)).2
          have hy_ne : y.1 ≠ k := fun h => hy'.1 (Fin.ext h)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        let A' : Rset := ⟨A, Finset.mem_powerset.mpr hA_sub⟩
        have hcard_B : B.card = A.card + 1 := (Finset.card_erase_add_one hxk).symm
        have hbij : ((Finset.univ : Finset (Fin M × Fin m)).filter fun ji => S' ji.1 ji.2 = B).card =
            (Finset.univ.filter fun j : Fin M => S j (slot j) = A).card := by
          refine Finset.card_bij (fun ji _ => ji.1) ?_ ?_ ?_
          · intro ⟨j, i⟩ hji
            have hji' := (Finset.mem_filter.mp hji).2
            dsimp only [S'] at hji'
            split_ifs at hji' with hi
            · subst hi
              have hxk_not : xk ∉ S j (slot j) := fun h => by
                have := (Finset.mem_filter.mp (hS_sub j (slot j) h)).2
                omega
              have hS_eq : S j (slot j) = A := by
                dsimp only [A]
                rw [← hji', Finset.erase_insert hxk_not]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_eq⟩
            · exfalso
              have := (Finset.mem_filter.mp (hS_sub j i (hji' ▸ hxk))).2
              omega
          · intro ⟨j₁, i₁⟩ h1 ⟨j₂, i₂⟩ h2 hj
            dsimp at hj
            subst hj
            have h1' := (Finset.mem_filter.mp h1).2
            have h2' := (Finset.mem_filter.mp h2).2
            dsimp only [S'] at h1' h2'
            have hi1 : i₁ = slot j₁ := by
              by_contra hne
              simp only [hne, ↓reduceIte] at h1'
              have := (Finset.mem_filter.mp (hS_sub j₁ i₁ (h1' ▸ hxk))).2
              omega
            have hi2 : i₂ = slot j₁ := by
              by_contra hne
              simp only [hne, ↓reduceIte] at h2'
              have := (Finset.mem_filter.mp (hS_sub j₁ i₂ (h2' ▸ hxk))).2
              omega
            exact Prod.ext rfl (hi1.trans hi2.symm)
          · intro j hj
            have hj' := (Finset.mem_filter.mp hj).2
            refine ⟨(j, slot j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            dsimp only [S']
            simp only [↓reduceIte, hj']
            exact Finset.insert_erase hxk
        rw [hbij]
        have hdemA := hg_dem A'
        have hsum_eq : ∑ j : Fin M, g j A' =
            (Finset.univ.filter fun j : Fin M => S j (slot j) = A).card := by
          have h1 : ∀ j : Fin M, g j A' = if S j (slot j) = A then 1 else 0 := by
            intro j
            rw [hg_eq_ite j A']
            by_cases hA_eq : S j (slot j) = A
            · simp [hA_eq, A']
            · simp [hA_eq, A', Subtype.ext_iff]
              intro h; exact hA_eq h.symm
          simp_rw [h1]
          simp only [Finset.sum_boole, Nat.cast_id]
        rw [← hsum_eq, hdemA]
        dsimp only [dem, A']
        rw [hcard_B]
        have hnk_sub : n - (k + 1) = n - k - 1 := by omega
        by_cases hBr : A.card + 1 ≤ r
        · have hBr' : A.card < r := by omega
          simp only [hBr, hBr', ↓reduceIte]
          rw [hnk_sub, show r - A.card - 1 = r - (A.card + 1) by omega]
        · have hBr' : ¬ A.card < r := by omega
          simp only [hBr, hBr', ↓reduceIte]
      · have hB_sub : B ⊆ Vk := by
          intro y hy
          have hyB := (Finset.mem_filter.mp (hB hy)).2
          have hy_ne : y.1 ≠ k := fun h => hxk (Fin.ext (h.trans hxk_val.symm) ▸ hy)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        let B' : Rset := ⟨B, Finset.mem_powerset.mpr hB_sub⟩
        have hS'_eq : ∀ j i, S' j i = B ↔ S j i = B ∧ i ≠ slot j := by
          intro j i
          dsimp only [S']
          split_ifs with hi
          · constructor
            · intro h; exfalso; exact hxk (h ▸ Finset.mem_insert_self _ _)
            · rintro ⟨_, hne⟩; exfalso; exact hne hi
          · exact ⟨fun h => ⟨h, hi⟩, fun ⟨h, _⟩ => h⟩
        have hsplit : ((Finset.univ : Finset (Fin M × Fin m)).filter fun ji => S ji.1 ji.2 = B).card =
            ((Finset.univ : Finset (Fin M × Fin m)).filter fun ji => S' ji.1 ji.2 = B).card +
              (Finset.univ.filter fun j : Fin M => S j (slot j) = B).card := by
          have hpart : (Finset.univ : Finset (Fin M × Fin m)).filter (fun ji => S ji.1 ji.2 = B) =
              ((Finset.univ : Finset (Fin M × Fin m)).filter fun ji => S' ji.1 ji.2 = B) ∪
                (Finset.univ.filter fun j : Fin M => S j (slot j) = B).map
                  ⟨fun j => (j, slot j), fun j₁ j₂ h => (Prod.ext_iff.mp h).1⟩ := by
            ext ⟨j, i⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map, hS'_eq]
            constructor
            · intro h
              by_cases hi : i = slot j
              · right; exact ⟨j, hi ▸ h, Prod.ext rfl hi.symm⟩
              · left; exact ⟨h, hi⟩
            · rintro (⟨h, _⟩ | ⟨j', hj', heq⟩)
              · exact h
              · have := Prod.ext_iff.mp heq
                rcases this.1 with rfl
                rcases this.2 with rfl
                exact hj'
          rw [hpart, Finset.card_union_of_disjoint, Finset.card_map]
          rw [Finset.disjoint_left]
          intro ⟨j, i⟩ h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS'_eq, Finset.mem_map] at h1 h2
          obtain ⟨j', _, heq⟩ := h2
          have h_eq : (j', slot j') = (j, i) := heq
          rcases Prod.ext_iff.mp h_eq with ⟨rfl, rfl⟩
          exact h1.2 rfl
        have hdemB := hg_dem B'
        have hsum_eq : ∑ j : Fin M, g j B' =
            (Finset.univ.filter fun j : Fin M => S j (slot j) = B).card := by
          have h1 : ∀ j : Fin M, g j B' = if S j (slot j) = B then 1 else 0 := by
            intro j
            rw [hg_eq_ite j B']
            by_cases hB_eq : S j (slot j) = B
            · simp [hB_eq, B']
            · simp [hB_eq, B', Subtype.ext_iff]
              intro h; exact hB_eq h.symm
          simp_rw [h1]
          simp only [Finset.sum_boole, Nat.cast_id]
        rw [← hsum_eq, hdemB] at hsplit
        have hcntB := hS_cnt B hB_sub
        dsimp only [dem, B'] at hsplit
        have hnk_sub : n - (k + 1) = n - k - 1 := by omega
        dsimp only [M, m] at hsplit
        by_cases hlt : B.card < r
        · simp only [hlt, ↓reduceIte] at hsplit
          simp only [hlt.le, ↓reduceIte] at hcntB ⊢
          have hpas := Nat.choose_succ_succ (n - k - 1) (r - B.card - 1)
          simp only [Nat.succ_eq_add_one] at hpas
          have hnk1 : n - k - 1 + 1 = n - k := by omega
          have hrb1 : r - B.card - 1 + 1 = r - B.card := by omega
          rw [hnk1, hrb1] at hpas
          rw [hnk_sub]
          omega
        · simp only [hlt, ↓reduceIte] at hsplit
          by_cases heq : B.card = r
          · simp only [heq.le, ↓reduceIte] at hcntB ⊢
            rw [heq, Nat.sub_self, Nat.choose_zero_right] at hcntB ⊢
            omega
          · have hgt : ¬ B.card ≤ r := by omega
            simp only [hgt, ↓reduceIte] at hcntB ⊢
            omega

/-- **Baranyai's Theorem** (`Q790236`):
whenever `1 ≤ r ≤ n` and `r ∣ n`, the complete `r`-uniform hypergraph on `Fin n` can be
partitioned into `Nat.choose (n - 1) (r - 1)` parallel classes (1-factors), each partitioning
`Fin n` into `n / r` pairwise disjoint `r`-element subsets. -/
theorem baranyai_theorem {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (hdvd : r ∣ n) :
    ∃ P : Fin (Nat.choose (n - 1) (r - 1)) → Finset (Finset (Fin n)),
      (∀ c, ∀ e ∈ P c, e.card = r) ∧
      (∀ c, (P c : Set (Finset (Fin n))).PairwiseDisjoint id) ∧
      (∀ c, (P c).biUnion id = Finset.univ) ∧
      (∀ c, (P c).card = n / r) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (P c₁) (P c₂)) ∧
      (Finset.univ : Finset (Fin (Nat.choose (n - 1) (r - 1)))).biUnion P =
        Finset.powersetCard r Finset.univ := by
  obtain ⟨S, _, hS_disj, hS_union, hS_cnt⟩ := baranyai_induction hr1 hrn hdvd n le_rfl
  let P : Fin (Nat.choose (n - 1) (r - 1)) → Finset (Finset (Fin n)) :=
    fun c => Finset.univ.image (S c)
  have hS_card : ∀ c i, (S c i).card = r := by
    intro c i
    have hcnt := hS_cnt (S c i) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    have hpos : 0 < (if (S c i).card ≤ r then Nat.choose (n - n) (r - (S c i).card) else 0) := by
      rw [← hcnt]
      exact Finset.card_pos.mpr ⟨(c, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    split_ifs at hpos with hle
    · rw [Nat.sub_self] at hpos
      by_contra hne
      have h0 : 0 < r - (S c i).card := by omega
      rw [show r - (S c i).card = (r - (S c i).card - 1) + 1 by omega,
        Nat.choose_zero_succ] at hpos
      omega
    · omega
  have hS_inj : ∀ c, Function.Injective (S c) := by
    intro c i₁ i₂ heq
    by_contra hne
    have hdisj := hS_disj c (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne
    dsimp only [Function.onFun] at hdisj
    rw [heq, Finset.disjoint_self_iff_empty] at hdisj
    have hcard := hS_card c i₂
    rw [hdisj, Finset.card_empty] at hcard
    omega
  have hS_pair_inj : ∀ c₁ i₁ c₂ i₂, S c₁ i₁ = S c₂ i₂ → c₁ = c₂ ∧ i₁ = i₂ := by
    intro c₁ i₁ c₂ i₂ heq
    have hcnt := hS_cnt (S c₁ i₁) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    simp only [hS_card c₁ i₁, Nat.sub_self, Nat.choose_zero_right, le_rfl, ↓reduceIte] at hcnt
    have hmem1 : (c₁, i₁) ∈ (Finset.univ : Finset _).filter (fun ji => S ji.1 ji.2 = S c₁ i₁) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hmem2 : (c₂, i₂) ∈ (Finset.univ : Finset _).filter (fun ji => S ji.1 ji.2 = S c₁ i₁) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
    have heq_pair := Finset.card_le_one.mp hcnt.le _ hmem1 _ hmem2
    exact Prod.ext_iff.mp heq_pair
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact hS_card c i
  · intro c e₁ he₁ e₂ he₂ hne
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp he₂
    have hi : i₁ ≠ i₂ := fun h => hne (congrArg (S c) h)
    exact hS_disj c (Finset.mem_univ i₁) (Finset.mem_univ i₂) hi
  · intro c
    ext x
    simp only [P, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
    constructor
    · rintro ⟨e, ⟨i, rfl⟩, hx⟩; trivial
    · intro _
      have hx' : x ∈ Finset.univ.filter (fun y : Fin n => y.1 < n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      rw [← hS_union c] at hx'
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx'
      exact ⟨S c i, ⟨i, rfl⟩, hi⟩
  · intro c
    dsimp only [P]
    rw [Finset.card_image_of_injective _ (hS_inj c), Finset.card_univ, Fintype.card_fin]
  · intro c₁ c₂ hc
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp he₂
    exact hc (hS_pair_inj c₁ i₁ c₂ i₂ heq.symm).1
  · ext e
    simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨c, i, rfl⟩
      exact ⟨Finset.subset_univ _, hS_card c i⟩
    · rintro ⟨_, hcard⟩
      have hcnt := hS_cnt e (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      simp only [hcard, Nat.sub_self, Nat.choose_zero_right, le_rfl, ↓reduceIte] at hcnt
      obtain ⟨⟨c, i⟩, hci⟩ := Finset.card_pos.mp (hcnt ▸ Nat.one_pos)
      exact ⟨c, i, (Finset.mem_filter.mp hci).2⟩

end BaranyaiTheorem

end Baranyai
