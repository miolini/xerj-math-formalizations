module

public import Mathlib

/-!
# Kuhn's Theorem

This file formalizes Kuhn's theorem (1953) for finite extensive-form games with
information sets and perfect recall:

1. `behavioral_to_mixed`: Every behavioral strategy of a player with perfect recall
   is realization-equivalent to a mixed strategy (inducing identical outcome
   probabilities against every opponent strategy profile).
2. `mixed_to_behavioral`: Every mixed strategy of a player with perfect recall
   is realization-equivalent to a behavioral strategy.
3. `kuhns_theorem` and `kuhns_theorem_against_mixed`: Combined equivalence statements
   for arbitrary opponent behavioral and mixed strategy profiles.
-/

@[expose] public section

namespace KuhnsTheorem

open scoped BigOperators

/-- A finite extensive-form game tree with chance nodes (`Fin (k + 1)`),
decision nodes indexed by information sets `i : I` with action type `Act i`,
and terminal outcomes `O`. -/
inductive GameTree (I : Type*) (Act : I → Type*) (O : Type*) : Type _
  | leaf (outcome : O) : GameTree I Act O
  | decision (i : I) (next : Act i → GameTree I Act O) : GameTree I Act O
  | chance (k : ℕ) (prob : Fin (k + 1) → ℝ) (next : Fin (k + 1) → GameTree I Act O) :
      GameTree I Act O

section Strategies

variable {P I : Type*} (playerOf : I → P) (Act : I → Type*)
  [Fintype I] [DecidableEq I] [DecidableEq P] [∀ i, Fintype (Act i)]

/-- A pure strategy for player `p` assigns an action `Act i.1` to every
information set `i` owned by `p`. -/
abbrev PureStrategy (p : P) := ∀ i : {i : I // playerOf i = p}, Act i.1

/-- A mixed strategy for player `p` is a probability distribution over pure strategies. -/
structure MixedStrategy (p : P) where
  prob : PureStrategy playerOf Act p → ℝ
  nonneg : ∀ s, 0 ≤ prob s
  sum_one : ∑ s, prob s = 1

/-- A behavioral strategy for player `p` assigns a probability distribution over
`Act i.1` independently at each information set `i` owned by `p`. -/
structure BehavioralStrategy (p : P) where
  prob : ∀ i : {i : I // playerOf i = p}, Act i.1 → ℝ
  nonneg : ∀ i a, 0 ≤ prob i a
  sum_one : ∀ i, ∑ a, prob i a = 1

end Strategies

section OutcomeProbabilities

variable {P I : Type*} {playerOf : I → P} {Act : I → Type*} {O : Type*}
  [DecidableEq I] [DecidableEq P] [DecidableEq O] [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)]

/-- Probability of reaching outcome `o` from `tree` under a local action-weight
assignment `π : ∀ i : I, Act i → ℝ`. -/
def outcomeProb (π : ∀ i : I, Act i → ℝ) : GameTree I Act O → O → ℝ
  | .leaf o', o => if o' = o then 1 else 0
  | .decision i next, o => ∑ a : Act i, π i a * outcomeProb π (next a) o
  | .chance _ prob next, o => ∑ c, prob c * outcomeProb π (next c) o

/-- Combine a behavioral choice `πp` for player `p` with an assignment `πopp`
for all information sets not owned by `p`. -/
def combineDist (p : P) (πp : ∀ i : {i : I // playerOf i = p}, Act i.1 → ℝ)
    (πopp : ∀ i : I, playerOf i ≠ p → Act i → ℝ) (i : I) (a : Act i) : ℝ :=
  if h : playerOf i = p then πp ⟨i, h⟩ a else πopp i h a

/-- Local action-weight assignment induced by a pure strategy `s` of player `p`. -/
def pureDist (p : P) (s : PureStrategy playerOf Act p)
    (i : {i : I // playerOf i = p}) (a : Act i.1) : ℝ :=
  if s i = a then 1 else 0

/-- Outcome probability induced by a behavioral strategy `b` of player `p` against `πopp`. -/
def behavioralOutcomeProb (p : P) (b : BehavioralStrategy playerOf Act p)
    (πopp : ∀ i : I, playerOf i ≠ p → Act i → ℝ) (tree : GameTree I Act O) (o : O) : ℝ :=
  outcomeProb (combineDist p b.prob πopp) tree o

/-- Outcome probability induced by a mixed strategy `μ` of player `p` against `πopp`. -/
def mixedOutcomeProb [Fintype I] (p : P) (μ : MixedStrategy playerOf Act p)
    (πopp : ∀ i : I, playerOf i ≠ p → Act i → ℝ) (tree : GameTree I Act O) (o : O) : ℝ :=
  ∑ s : PureStrategy playerOf Act p,
    μ.prob s * outcomeProb (combineDist p (pureDist p s) πopp) tree o

/-- Two strategies for player `p` are realization-equivalent on `tree` if they induce
the same outcome probabilities against every opponent action-weight assignment `πopp`. -/
def RealizationEquivalent [Fintype I] (p : P) (μ : MixedStrategy playerOf Act p)
    (b : BehavioralStrategy playerOf Act p) (tree : GameTree I Act O) : Prop :=
  ∀ (πopp : ∀ i : I, playerOf i ≠ p → Act i → ℝ) (o : O),
    mixedOutcomeProb p μ πopp tree o = behavioralOutcomeProb p b πopp tree o

omit [DecidableEq I] in
lemma outcomeProb_pure_decision {p : P} (s : PureStrategy playerOf Act p)
    (πopp : ∀ i : I, playerOf i ≠ p → Act i → ℝ)
    {i : I} (h : playerOf i = p) (next : Act i → GameTree I Act O) (o : O) :
    outcomeProb (combineDist p (pureDist p s) πopp) (.decision i next) o =
      outcomeProb (combineDist p (pureDist p s) πopp) (next (s ⟨i, h⟩)) o := by
  simp only [outcomeProb, combineDist, h, ↓reduceDIte, pureDist]
  rw [Finset.sum_eq_single (s ⟨i, h⟩)]
  · simp
  · intro a _ ha
    simp [ha.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

end OutcomeProbabilities

section PerfectRecall

variable {P I : Type*} (p : P) (playerOf : I → P) (Act : I → Type*) {O : Type*}
  [DecidableEq P]

/-- A `p`-record is the chronological sequence of `(infoSet, action)` pairs
encountered by player `p` along a path from the root. -/
abbrev PlayerRecord := List (Σ i : {i : I // playerOf i = p}, Act i.1)

/-- `OccursWithRecord p playerOf Act r t j r'` holds when, starting from subtree `t`
with accumulated `p`-record `r`, there is a decision node in `t` at information set `j`
(owned by `p`) whose `p`-record is `r'`. -/
def OccursWithRecord (r : PlayerRecord p playerOf Act) :
    GameTree I Act O → {i : I // playerOf i = p} → PlayerRecord p playerOf Act → Prop
  | .leaf _, _, _ => False
  | .chance _ _ next, j, r' => ∃ c, OccursWithRecord r (next c) j r'
  | .decision i next, j, r' =>
      if h : playerOf i = p then
        (⟨i, h⟩ = j ∧ r' = r) ∨
          ∃ a : Act i, OccursWithRecord (r ++ [⟨⟨i, h⟩, a⟩]) (next a) j r'
      else
        ∃ a : Act i, OccursWithRecord r (next a) j r'

/-- Player `p` has **perfect recall** in `tree` if every occurrence of an information
set `j` owned by `p` has the same `p`-record along the path from the root. -/
def PerfectRecall (tree : GameTree I Act O) : Prop :=
  ∀ (j : {i : I // playerOf i = p}) (r₁ r₂ : PlayerRecord p playerOf Act),
    OccursWithRecord p playerOf Act [] tree j r₁ →
    OccursWithRecord p playerOf Act [] tree j r₂ →
    r₁ = r₂

lemma occursWithRecord_length_le :
    ∀ (t : GameTree I Act O) (r : PlayerRecord p playerOf Act)
      (j : {i : I // playerOf i = p}) (r' : PlayerRecord p playerOf Act),
      OccursWithRecord p playerOf Act r t j r' → r.length ≤ r'.length
  | .leaf _, _, _, _, h => False.elim h
  | .chance _ _ next, r, j, r', ⟨c, hc⟩ =>
      occursWithRecord_length_le (next c) r j r' hc
  | .decision i next, r, j, r', h => by
      dsimp only [OccursWithRecord] at h
      split_ifs at h with hip
      · rcases h with ⟨_, rfl⟩ | ⟨a, ha⟩
        · exact le_rfl
        · have hle := occursWithRecord_length_le (next a) (r ++ [⟨⟨i, hip⟩, a⟩]) j r' ha
          simp only [List.length_append, List.length_singleton] at hle
          omega
      · rcases h with ⟨a, ha⟩
        exact occursWithRecord_length_le (next a) r j r' ha

lemma occursWithRecord_prefix_eq :
    ∀ (t : GameTree I Act O) (r₁ r₂ : PlayerRecord p playerOf Act)
      (j : {i : I // playerOf i = p}) (r' : PlayerRecord p playerOf Act),
      OccursWithRecord p playerOf Act r₁ t j r' →
      ∃ suffix : PlayerRecord p playerOf Act,
        r' = r₁ ++ suffix ∧ OccursWithRecord p playerOf Act r₂ t j (r₂ ++ suffix)
  | .leaf _, _, _, _, _, h => False.elim h
  | .chance _ _ next, r₁, r₂, j, r', ⟨c, hc⟩ => by
      obtain ⟨suf, hsuf, hc2⟩ := occursWithRecord_prefix_eq (next c) r₁ r₂ j r' hc
      exact ⟨suf, hsuf, c, hc2⟩
  | .decision i next, r₁, r₂, j, r', h => by
      dsimp only [OccursWithRecord] at h ⊢
      split_ifs at h ⊢ with hip
      · rcases h with ⟨rfl, rfl⟩ | ⟨a, ha⟩
        · exact ⟨[], by simp, Or.inl ⟨rfl, by simp⟩⟩
        · obtain ⟨suf, hsuf, ha2⟩ :=
            occursWithRecord_prefix_eq (next a) (r₁ ++ [⟨⟨i, hip⟩, a⟩])
              (r₂ ++ [⟨⟨i, hip⟩, a⟩]) j r' ha
          refine ⟨⟨⟨i, hip⟩, a⟩ :: suf, ?_, Or.inr ⟨a, ?_⟩⟩
          · rw [hsuf, List.append_assoc]; rfl
          · simpa [List.append_assoc] using ha2
      · rcases h with ⟨a, ha⟩
        obtain ⟨suf, hsuf, ha2⟩ := occursWithRecord_prefix_eq (next a) r₁ r₂ j r' ha
        exact ⟨suf, hsuf, a, ha2⟩

/-- A `p`-record `r` is locally compatible with `t` under global perfect recall if
every occurrence of `j` in `t` (starting from `r`) matches the unique record of `j`. -/
def SubtreeRecall (root t : GameTree I Act O) (r : PlayerRecord p playerOf Act) : Prop :=
  ∀ (j : {i : I // playerOf i = p}) (r' : PlayerRecord p playerOf Act),
    OccursWithRecord p playerOf Act r t j r' →
    OccursWithRecord p playerOf Act [] root j r'

lemma subtreeRecall_chance {root : GameTree I Act O} {k : ℕ}
    {prob : Fin (k + 1) → ℝ} {next : Fin (k + 1) → GameTree I Act O}
    {r : PlayerRecord p playerOf Act}
    (hsub : SubtreeRecall p playerOf Act root (.chance k prob next) r) (c : Fin (k + 1)) :
    SubtreeRecall p playerOf Act root (next c) r :=
  fun j r' hj => hsub j r' ⟨c, hj⟩

lemma subtreeRecall_decision_opp {root : GameTree I Act O} {i : I}
    {next : Act i → GameTree I Act O} {r : PlayerRecord p playerOf Act}
    (hip : playerOf i ≠ p)
    (hsub : SubtreeRecall p playerOf Act root (.decision i next) r) (a : Act i) :
    SubtreeRecall p playerOf Act root (next a) r := by
  intro j r' hj
  apply hsub j r'
  simp only [OccursWithRecord, hip, ↓reduceDIte]
  exact ⟨a, hj⟩

lemma subtreeRecall_decision_self {root : GameTree I Act O} {i : I}
    {next : Act i → GameTree I Act O} {r : PlayerRecord p playerOf Act}
    (hip : playerOf i = p)
    (hsub : SubtreeRecall p playerOf Act root (.decision i next) r) (a : Act i) :
    SubtreeRecall p playerOf Act root (next a) (r ++ [⟨⟨i, hip⟩, a⟩]) := by
  intro j r' hj
  apply hsub j r'
  simp only [OccursWithRecord, hip, ↓reduceDIte]
  exact Or.inr ⟨a, hj⟩

/-- Under perfect recall, if a decision node `i` owned by `p` is reached at record `r`,
then `i` cannot appear again in any proper subtree `next a` (no absentmindedness). -/
lemma not_occurs_in_child_of_perfectRecall {root : GameTree I Act O} {i : I}
    {next : Act i → GameTree I Act O} {r : PlayerRecord p playerOf Act}
    (hPR : PerfectRecall p playerOf Act root) (hip : playerOf i = p)
    (hsub : SubtreeRecall p playerOf Act root (.decision i next) r)
    (a : Act i) (r' : PlayerRecord p playerOf Act) :
    ¬ OccursWithRecord p playerOf Act (r ++ [⟨⟨i, hip⟩, a⟩]) (next a) ⟨i, hip⟩ r' := by
  intro hocc
  have h1 : OccursWithRecord p playerOf Act [] root ⟨i, hip⟩ r := by
    apply hsub ⟨i, hip⟩ r
    simp only [OccursWithRecord, hip, ↓reduceDIte]
    exact Or.inl (by simp)
  have h2 : OccursWithRecord p playerOf Act [] root ⟨i, hip⟩ r' :=
    subtreeRecall_decision_self p playerOf Act hip hsub a ⟨i, hip⟩ r' hocc
  have heq : r = r' := hPR ⟨i, hip⟩ r r' h1 h2
  have hlen := occursWithRecord_length_le p playerOf Act (next a)
    (r ++ [⟨⟨i, hip⟩, a⟩]) ⟨i, hip⟩ r' hocc
  simp only [List.length_append, List.length_singleton] at hlen
  rw [← heq] at hlen
  omega

/-- A `p`-record `r` is consistent with pure strategy `s` if `s` selects every action in `r`. -/
def Consistent (s : PureStrategy playerOf Act p) (r : PlayerRecord p playerOf Act) : Prop :=
  ∀ x ∈ r, s x.1 = x.2

omit [DecidableEq P] in
lemma consistent_nil (s : PureStrategy playerOf Act p) :
    Consistent p playerOf Act s [] := by
  intro _ hx
  simp at hx

omit [DecidableEq P] in
lemma consistent_append_singleton (s : PureStrategy playerOf Act p)
    (r : PlayerRecord p playerOf Act) (j : {i : I // playerOf i = p}) (a : Act j.1) :
    Consistent p playerOf Act s (r ++ [⟨j, a⟩]) ↔
      Consistent p playerOf Act s r ∧ s j = a := by
  simp only [Consistent, List.mem_append, List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), h ⟨j, a⟩ (Or.inr rfl)⟩
  · rintro ⟨hr, hja⟩ x (hx | rfl)
    · exact hr x hx
    · exact hja

end PerfectRecall

section BehavioralToMixed

variable {P I : Type*} [DecidableEq P] [Fintype I] [DecidableEq I]
  {playerOf : I → P} {Act : I → Type*} [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)]
  {O : Type*} [DecidableEq O]

/-- The product mixed strategy induced by a behavioral strategy `b`. -/
noncomputable def productMixed (p : P) (b : BehavioralStrategy playerOf Act p) :
    MixedStrategy playerOf Act p where
  prob s := ∏ i : {i : I // playerOf i = p}, b.prob i (s i)
  nonneg s := Finset.prod_nonneg fun i _ => b.nonneg i (s i)
  sum_one := by
    classical
    rw [← Fintype.prod_sum (fun i a => b.prob i a)]
    simp [b.sum_one]

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (Act i)] in
/-- If `i₀` does not occur anywhere in subtree `t`, then `outcomeProb` on `t` is
invariant under changing `π i₀`. -/
lemma outcomeProb_eq_of_not_occurs {p : P}
    (π₁ π₂ : ∀ i : I, Act i → ℝ)
    (t : GameTree I Act O) (r : PlayerRecord p playerOf Act)
    (hagree : ∀ i : I, ∀ (h : playerOf i = p),
      (∃ r', OccursWithRecord p playerOf Act r t ⟨i, h⟩ r') → π₁ i = π₂ i)
    (hagree_opp : ∀ i : I, playerOf i ≠ p → π₁ i = π₂ i)
    (o : O) :
    outcomeProb π₁ t o = outcomeProb π₂ t o := by
  induction t generalizing r with
  | leaf o' => rfl
  | chance k prob next ih =>
      simp only [outcomeProb]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ih c r (fun i hi ⟨r', hr'⟩ => hagree i hi ⟨r', c, hr'⟩)]
  | decision i next ih =>
      simp only [outcomeProb]
      by_cases hip : playerOf i = p
      · have hpi : π₁ i = π₂ i := by
          apply hagree i hip ⟨r, ?_⟩
          simp only [OccursWithRecord, hip, ↓reduceDIte]
          exact Or.inl (by simp)
        rw [hpi]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        refine ih a (r ++ [⟨⟨i, hip⟩, a⟩]) (fun j hj ⟨r', hr'⟩ => ?_)
        apply hagree j hj ⟨r', ?_⟩
        simp only [OccursWithRecord, hip, ↓reduceDIte]
        exact Or.inr ⟨a, hr'⟩
      · rw [hagree_opp i hip]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        refine ih a r (fun j hj ⟨r', hr'⟩ => ?_)
        apply hagree j hj ⟨r', ?_⟩
        simp only [OccursWithRecord, hip, ↓reduceDIte]
        exact ⟨a, hr'⟩

private lemma behavioral_to_mixed_aux (p : P) (root : GameTree I Act O)
    (hPR : PerfectRecall p playerOf Act root)
    (b : BehavioralStrategy playerOf Act p)
    (πopp : ∀ i : I, playerOf i ≠ p → Act i → ℝ) (o : O) :
    ∀ (t : GameTree I Act O) (r : PlayerRecord p playerOf Act),
      SubtreeRecall p playerOf Act root t r →
      ∑ s : PureStrategy playerOf Act p,
        (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
          outcomeProb (combineDist p (pureDist p s) πopp) t o =
      outcomeProb (combineDist p b.prob πopp) t o := by
  intro t
  induction t with
  | leaf o' =>
      intro r _
      simp only [outcomeProb]
      rw [← Finset.sum_mul, show (∑ s : PureStrategy playerOf Act p,
          ∏ j : {j : I // playerOf j = p}, b.prob j (s j)) = 1 from (productMixed p b).sum_one,
        one_mul]
  | chance k prob next ih =>
      intro r hsub
      simp only [outcomeProb]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcomm :
          (∑ s : PureStrategy playerOf Act p,
            (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
              (prob c * outcomeProb (combineDist p (pureDist p s) πopp) (next c) o)) =
          prob c * ∑ s : PureStrategy playerOf Act p,
            (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
              outcomeProb (combineDist p (pureDist p s) πopp) (next c) o := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hcomm, ih c r (subtreeRecall_chance p playerOf Act hsub c)]
  | decision i next ih =>
      intro r hsub
      by_cases hip : playerOf i = p
      · set i₀ : {j : I // playerOf j = p} := ⟨i, hip⟩
        have hstep :
            (∑ s : PureStrategy playerOf Act p,
              (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
                outcomeProb (combineDist p (pureDist p s) πopp) (.decision i next) o) =
            ∑ a : Act i, b.prob i₀ a *
              (∑ s : PureStrategy playerOf Act p,
                (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
                  outcomeProb (combineDist p (pureDist p s) πopp) (next a) o) := by
          -- Replace the inner outcomeProb using `outcomeProb_pure_decision`
          have h1 :
              (∑ s : PureStrategy playerOf Act p,
                (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
                  outcomeProb (combineDist p (pureDist p s) πopp) (.decision i next) o) =
              ∑ s : PureStrategy playerOf Act p,
                (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
                  outcomeProb (combineDist p (pureDist p s) πopp) (next (s i₀)) o := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [outcomeProb_pure_decision s πopp hip next o]
          rw [h1]
          -- Group the sum over `s` by `a = s i₀`
          have hgroup :
              (∑ s : PureStrategy playerOf Act p,
                (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
                  outcomeProb (combineDist p (pureDist p s) πopp) (next (s i₀)) o) =
              ∑ a : Act i, ∑ s : PureStrategy playerOf Act p with s i₀ = a,
                (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
                  outcomeProb (combineDist p (pureDist p s) πopp) (next a) o := by
            rw [← Finset.sum_fiberwise Finset.univ (fun s : PureStrategy playerOf Act p => s i₀)]
            refine Finset.sum_congr rfl fun a _ => ?_
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [(Finset.mem_filter.mp hs).2]
          rw [hgroup]
          refine Finset.sum_congr rfl fun a _ => ?_
          -- For fixed `a`, `next a` does not depend on `s i₀` by no-absentmindedness
          have hnot : ∀ r', ¬ OccursWithRecord p playerOf Act (r ++ [⟨i₀, a⟩]) (next a) i₀ r' :=
            fun r' => not_occurs_in_child_of_perfectRecall p playerOf Act hPR hip hsub a r'
          have hindep : ∀ s : PureStrategy playerOf Act p,
              outcomeProb (combineDist p (pureDist p s) πopp) (next a) o =
              outcomeProb (combineDist p (pureDist p (Function.update s i₀ a)) πopp) (next a) o := by
            intro s
            refine outcomeProb_eq_of_not_occurs _ _ (next a) (r ++ [⟨i₀, a⟩]) ?_ ?_ o
            · intro k hk ⟨r', hr'⟩
              have hne : (⟨k, hk⟩ : {j : I // playerOf j = p}) ≠ i₀ := by
                intro heq
                rw [heq] at hr'
                exact hnot r' hr'
              ext x
              simp only [combineDist, hk, ↓reduceDIte, pureDist, Function.update_of_ne hne]
            · intro k hkp
              ext x
              simp only [combineDist, hkp, ↓reduceDIte]
          -- Sum over `s` with `s i₀ = a` vs sum over all `s`
          have hfiber :
              (∑ s : PureStrategy playerOf Act p with s i₀ = a,
                (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
                  outcomeProb (combineDist p (pureDist p s) πopp) (next a) o) =
              b.prob i₀ a * ∑ s : PureStrategy playerOf Act p,
                (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
                  outcomeProb (combineDist p (pureDist p s) πopp) (next a) o := by
            -- Expand the RHS using `∑ s = ∑ a', ∑ s with s i₀ = a'` and map `s ↦ update s i₀ a`
            have hsum_all :
                (∑ s : PureStrategy playerOf Act p,
                  (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
                    outcomeProb (combineDist p (pureDist p s) πopp) (next a) o) =
                ∑ a' : Act i, ∑ s : PureStrategy playerOf Act p with s i₀ = a',
                  (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
                    outcomeProb (combineDist p (pureDist p s) πopp) (next a) o := by
              rw [← Finset.sum_fiberwise Finset.univ (fun s : PureStrategy playerOf Act p => s i₀)]
            -- Bijection between `{s | s i₀ = a'}` and `{s | s i₀ = a}` via `Function.update s i₀ a`
            have hbiject : ∀ a' : Act i,
                (∑ s : PureStrategy playerOf Act p with s i₀ = a',
                  (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
                    outcomeProb (combineDist p (pureDist p s) πopp) (next a) o) *
                  b.prob i₀ a =
                (∑ s : PureStrategy playerOf Act p with s i₀ = a,
                  (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
                    outcomeProb (combineDist p (pureDist p s) πopp) (next a) o) *
                  b.prob i₀ a' := by
              intro a'
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_bij (fun s _ => Function.update s i₀ a) ?_ ?_ ?_ ?_
              · intro s _
                simp
              · intro s₁ hs₁ s₂ hs₂ heq
                have hs1' : s₁ i₀ = a' := (Finset.mem_filter.mp hs₁).2
                have hs2' : s₂ i₀ = a' := (Finset.mem_filter.mp hs₂).2
                ext j
                by_cases hj : j = i₀
                · subst hj; rw [hs1', hs2']
                · have := congrFun heq j
                  simpa [Function.update_apply, hj] using this
              · intro s hs
                refine ⟨Function.update s i₀ a', by simp, ?_⟩
                ext j
                by_cases hj : j = i₀
                · subst hj; simp [(Finset.mem_filter.mp hs).2]
                · simp [hj]
              · intro s hs
                have hs' : s i₀ = a' := (Finset.mem_filter.mp hs).2
                rw [hindep s]
                have hprod_eq :
                    (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) * b.prob i₀ a =
                    (∏ j : {j : I // playerOf j = p},
                      b.prob j (Function.update s i₀ a j)) * b.prob i₀ a' := by
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
                      ← Finset.mul_prod_erase Finset.univ (fun j => b.prob j (Function.update s i₀ a j))
                        (Finset.mem_univ i₀)]
                  have hrest :
                      ∏ j ∈ Finset.univ.erase i₀, b.prob j (s j) =
                      ∏ j ∈ Finset.univ.erase i₀, b.prob j (Function.update s i₀ a j) := by
                    refine Finset.prod_congr rfl fun j hj => ?_
                    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                  rw [hrest, hs', Function.update_self]
                  ring
                calc (∏ j, b.prob j (s j)) *
                        outcomeProb (combineDist p (pureDist p (Function.update s i₀ a)) πopp)
                          (next a) o * b.prob i₀ a
                    = ((∏ j, b.prob j (s j)) * b.prob i₀ a) *
                        outcomeProb (combineDist p (pureDist p (Function.update s i₀ a)) πopp)
                          (next a) o := by ring
                  _ = ((∏ j, b.prob j (Function.update s i₀ a j)) * b.prob i₀ a') *
                        outcomeProb (combineDist p (pureDist p (Function.update s i₀ a)) πopp)
                          (next a) o := by rw [hprod_eq]
                  _ = (∏ j, b.prob j (Function.update s i₀ a j)) *
                        outcomeProb (combineDist p (pureDist p (Function.update s i₀ a)) πopp)
                          (next a) o * b.prob i₀ a' := by ring
            have hsum_biject := Finset.sum_congr (rfl : (Finset.univ : Finset (Act i)) = Finset.univ)
              fun a' _ => hbiject a'
            rw [← Finset.sum_mul, ← hsum_all, ← Finset.mul_sum, b.sum_one i₀, mul_one] at hsum_biject
            linarith
          exact hfiber
        rw [hstep]
        simp only [outcomeProb, combineDist, hip, ↓reduceDIte]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ih a (r ++ [⟨i₀, a⟩]) (subtreeRecall_decision_self p playerOf Act hip hsub a)]
      · simp only [outcomeProb, combineDist, hip, ↓reduceDIte]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hcomm :
            (∑ s : PureStrategy playerOf Act p,
              (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
                (πopp i hip a * outcomeProb (combineDist p (pureDist p s) πopp) (next a) o)) =
            πopp i hip a * ∑ s : PureStrategy playerOf Act p,
              (∏ j : {j : I // playerOf j = p}, b.prob j (s j)) *
                outcomeProb (combineDist p (pureDist p s) πopp) (next a) o := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hcomm, ih a r (subtreeRecall_decision_opp p playerOf Act hip hsub a)]

/-- **Kuhn's theorem (behavioral to mixed)**: Every behavioral strategy of a player
with perfect recall is realization-equivalent to the product mixed strategy. -/
theorem behavioral_to_mixed (p : P) (tree : GameTree I Act O)
    (hPR : PerfectRecall p playerOf Act tree)
    (b : BehavioralStrategy playerOf Act p) :
    ∃ μ : MixedStrategy playerOf Act p, RealizationEquivalent p μ b tree := by
  refine ⟨productMixed p b, fun πopp o => ?_⟩
  exact behavioral_to_mixed_aux p tree hPR b πopp o tree [] (fun _ _ h => h)

end BehavioralToMixed

section MixedToBehavioral

open Classical in
section

variable {P I : Type*} [DecidableEq P] [Fintype I] [DecidableEq I]
  {playerOf : I → P} {Act : I → Type*} [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)]
  [∀ i, Nonempty (Act i)] {O : Type*} [DecidableEq O]

/-- The unique `p`-record of an information set `j` in `tree` (or `[]` if `j` does
not occur in `tree`). Under perfect recall, this equals the actual `p`-record at
every occurrence of `j`. -/
noncomputable def infoRecord (p : P) (tree : GameTree I Act O)
    (j : {i : I // playerOf i = p}) : PlayerRecord p playerOf Act :=
  if h : ∃ r, OccursWithRecord p playerOf Act [] tree j r then
    Classical.choose h
  else
    []

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Act i)]
  [∀ i, DecidableEq (Act i)] [∀ i, Nonempty (Act i)] [DecidableEq O] in
lemma infoRecord_eq_of_occurs {p : P} {tree : GameTree I Act O}
    (hPR : PerfectRecall p playerOf Act tree)
    {j : {i : I // playerOf i = p}} {r : PlayerRecord p playerOf Act}
    (hocc : OccursWithRecord p playerOf Act [] tree j r) :
    infoRecord p tree j = r := by
  have hex : ∃ r', OccursWithRecord p playerOf Act [] tree j r' := ⟨r, hocc⟩
  simp only [infoRecord, hex, ↓reduceDIte]
  exact hPR j _ r (Classical.choose_spec hex) hocc

/-- Total mixed-strategy weight on pure strategies consistent with a `p`-record `r`. -/
noncomputable def recordWeight (p : P) (μ : MixedStrategy playerOf Act p)
    (r : PlayerRecord p playerOf Act) : ℝ :=
  ∑ s : PureStrategy playerOf Act p with Consistent p playerOf Act s r, μ.prob s

omit [∀ i, DecidableEq (Act i)] [∀ i, Nonempty (Act i)] in
lemma recordWeight_nonneg (p : P) (μ : MixedStrategy playerOf Act p)
    (r : PlayerRecord p playerOf Act) :
    0 ≤ recordWeight p μ r := by
  classical
  exact Finset.sum_nonneg fun s _ => μ.nonneg s

omit [∀ i, DecidableEq (Act i)] [∀ i, Nonempty (Act i)] in
lemma recordWeight_nil (p : P) (μ : MixedStrategy playerOf Act p) :
    recordWeight p μ [] = 1 := by
  classical
  simp only [recordWeight]
  have huniv : (Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
      Consistent p playerOf Act s [])) = Finset.univ := by
    ext s
    simp [consistent_nil]
  rw [huniv, μ.sum_one]

omit [∀ i, Nonempty (Act i)] in
lemma recordWeight_append_sum (p : P) (μ : MixedStrategy playerOf Act p)
    (r : PlayerRecord p playerOf Act) (j : {i : I // playerOf i = p}) :
    ∑ a : Act j.1, recordWeight p μ (r ++ [⟨j, a⟩]) = recordWeight p μ r := by
  classical
  simp only [recordWeight]
  have hsplit : ∀ a : Act j.1,
      (Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
        Consistent p playerOf Act s (r ++ [⟨j, a⟩]))) =
      (Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
        Consistent p playerOf Act s r)).filter (fun s => s j = a) := by
    intro a
    ext s
    simp [consistent_append_singleton]
  simp_rw [hsplit]
  exact Finset.sum_fiberwise _ (fun s => s j) μ.prob

/-- The behavioral strategy induced by a mixed strategy `μ` via conditional
probabilities `recordWeight(rec(i) ++ [(i, a)]) / recordWeight(rec(i))`. -/
noncomputable def inducedBehavioral (p : P) (tree : GameTree I Act O)
    (μ : MixedStrategy playerOf Act p) : BehavioralStrategy playerOf Act p where
  prob i a :=
    let w := recordWeight p μ (infoRecord p tree i)
    if w = 0 then
      if a = Classical.arbitrary (Act i.1) then 1 else 0
    else
      recordWeight p μ (infoRecord p tree i ++ [⟨i, a⟩]) / w
  nonneg i a := by
    dsimp only
    split_ifs with hw ha
    · norm_num
    · norm_num
    · exact div_nonneg (recordWeight_nonneg p μ _) (recordWeight_nonneg p μ _)
  sum_one i := by
    dsimp only
    split_ifs with hw
    · simp [Finset.sum_ite_eq']
    · rw [← Finset.sum_div, recordWeight_append_sum, div_self hw]

private lemma mixed_to_behavioral_aux (p : P) (root : GameTree I Act O)
    (hPR : PerfectRecall p playerOf Act root)
    (μ : MixedStrategy playerOf Act p)
    (πopp : ∀ i : I, playerOf i ≠ p → Act i → ℝ) (o : O) :
    ∀ (t : GameTree I Act O) (r : PlayerRecord p playerOf Act),
      SubtreeRecall p playerOf Act root t r →
      (∑ s : PureStrategy playerOf Act p with Consistent p playerOf Act s r,
        μ.prob s * outcomeProb (combineDist p (pureDist p s) πopp) t o) =
      recordWeight p μ r *
        outcomeProb (combineDist p (inducedBehavioral p root μ).prob πopp) t o := by
  classical
  intro t
  induction t with
  | leaf o' =>
      intro r _
      simp only [outcomeProb, recordWeight]
      rw [← Finset.sum_mul]
  | chance k prob next ih =>
      intro r hsub
      simp only [outcomeProb]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcomm :
          (∑ s ∈ Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
              Consistent p playerOf Act s r),
            μ.prob s * (prob c * outcomeProb (combineDist p (pureDist p s) πopp) (next c) o)) =
          prob c * ∑ s ∈ Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
              Consistent p playerOf Act s r),
            μ.prob s * outcomeProb (combineDist p (pureDist p s) πopp) (next c) o := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hcomm, ih c r (subtreeRecall_chance p playerOf Act hsub c)]
      ring
  | decision i next ih =>
      intro r hsub
      by_cases hip : playerOf i = p
      · set i₀ : {j : I // playerOf j = p} := ⟨i, hip⟩
        have hocc_r : OccursWithRecord p playerOf Act [] root i₀ r := by
          apply hsub i₀ r
          simp only [OccursWithRecord, hip, ↓reduceDIte]
          exact Or.inl (by simp [i₀])
        have hrec : infoRecord p root i₀ = r := infoRecord_eq_of_occurs hPR hocc_r
        by_cases hw : recordWeight p μ r = 0
        · have hzero : ∀ s ∈ Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
              Consistent p playerOf Act s r), μ.prob s = 0 := by
            have hsum0 : ∑ s ∈ Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
                Consistent p playerOf Act s r), μ.prob s = 0 := by
              simpa [recordWeight] using hw
            exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => μ.nonneg s).mp hsum0
          have hLHS :
              (∑ s ∈ Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
                  Consistent p playerOf Act s r),
                μ.prob s * outcomeProb (combineDist p (pureDist p s) πopp) (.decision i next) o) = 0 :=
            Finset.sum_eq_zero fun s hs => by rw [hzero s hs, zero_mul]
          rw [hLHS, hw, zero_mul]
        · have hsplit :
              (∑ s ∈ Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
                  Consistent p playerOf Act s r),
                μ.prob s * outcomeProb (combineDist p (pureDist p s) πopp) (.decision i next) o) =
              ∑ a : Act i,
                ∑ s ∈ Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
                    Consistent p playerOf Act s (r ++ [⟨i₀, a⟩])),
                  μ.prob s * outcomeProb (combineDist p (pureDist p s) πopp) (next a) o := by
            have h1 :
                (∑ s ∈ Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
                    Consistent p playerOf Act s r),
                  μ.prob s * outcomeProb (combineDist p (pureDist p s) πopp) (.decision i next) o) =
                ∑ s ∈ Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
                    Consistent p playerOf Act s r),
                  μ.prob s * outcomeProb (combineDist p (pureDist p s) πopp) (next (s i₀)) o := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [outcomeProb_pure_decision s πopp hip next o]
            rw [h1, ← Finset.sum_fiberwise _ (fun s : PureStrategy playerOf Act p => s i₀)]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hfilt :
                (Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
                    Consistent p playerOf Act s r)).filter (fun s => s i₀ = a) =
                Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
                    Consistent p playerOf Act s (r ++ [⟨i₀, a⟩])) := by
              ext s
              simp [consistent_append_singleton]
            rw [hfilt]
            refine Finset.sum_congr rfl fun s hs => ?_
            have hsa : s i₀ = a := by
              have := (Finset.mem_filter.mp hs).2
              exact (consistent_append_singleton p playerOf Act s r i₀ a).mp this |>.2
            rw [hsa]
          rw [hsplit]
          simp only [outcomeProb, combineDist, hip, ↓reduceDIte]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hih := ih a (r ++ [⟨i₀, a⟩]) (subtreeRecall_decision_self p playerOf Act hip hsub a)
          have hih' :
              (∑ s ∈ Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
                  Consistent p playerOf Act s (r ++ [⟨i₀, a⟩])),
                μ.prob s * outcomeProb (combineDist p (pureDist p s) πopp) (next a) o) =
              recordWeight p μ (r ++ [⟨i₀, a⟩]) *
                outcomeProb (combineDist p (inducedBehavioral p root μ).prob πopp) (next a) o := by
            convert hih
          rw [hih']
          have hind : (inducedBehavioral p root μ).prob i₀ a =
              recordWeight p μ (r ++ [⟨i₀, a⟩]) / recordWeight p μ r := by
            simp only [inducedBehavioral, hrec, hw, ↓reduceIte]
          change _ = recordWeight p μ r * ((inducedBehavioral p root μ).prob i₀ a * _)
          rw [hind, ← mul_assoc, mul_div_cancel₀ _ hw]
      · simp only [outcomeProb, combineDist, hip, ↓reduceDIte]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hcomm :
            (∑ s ∈ Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
                Consistent p playerOf Act s r),
              μ.prob s * (πopp i hip a * outcomeProb (combineDist p (pureDist p s) πopp) (next a) o)) =
            πopp i hip a * ∑ s ∈ Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
                Consistent p playerOf Act s r),
              μ.prob s * outcomeProb (combineDist p (pureDist p s) πopp) (next a) o := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hcomm, ih a r (subtreeRecall_decision_opp p playerOf Act hip hsub a)]
        ring

/-- **Kuhn's theorem (mixed to behavioral)**: Every mixed strategy of a player
with perfect recall is realization-equivalent to a behavioral strategy. -/
theorem mixed_to_behavioral (p : P) (tree : GameTree I Act O)
    (hPR : PerfectRecall p playerOf Act tree)
    (μ : MixedStrategy playerOf Act p) :
    ∃ b : BehavioralStrategy playerOf Act p, RealizationEquivalent p μ b tree := by
  classical
  refine ⟨inducedBehavioral p tree μ, fun πopp o => ?_⟩
  have hmain := mixed_to_behavioral_aux p tree hPR μ πopp o tree [] (fun _ _ h => h)
  have hfilt : (Finset.univ.filter (fun s : PureStrategy playerOf Act p =>
      Consistent p playerOf Act s [])) = Finset.univ := by
    ext s
    simp [consistent_nil]
  simpa [mixedOutcomeProb, behavioralOutcomeProb, hfilt, recordWeight_nil] using hmain

/-- **Kuhn's theorem**: In any finite extensive-form game with perfect recall for
player `p`, mixed strategies and behavioral strategies are realization-equivalent. -/
theorem kuhns_theorem (p : P) (tree : GameTree I Act O)
    (hPR : PerfectRecall p playerOf Act tree) :
    (∀ μ : MixedStrategy playerOf Act p,
      ∃ b : BehavioralStrategy playerOf Act p, RealizationEquivalent p μ b tree) ∧
    (∀ b : BehavioralStrategy playerOf Act p,
      ∃ μ : MixedStrategy playerOf Act p, RealizationEquivalent p μ b tree) :=
  ⟨mixed_to_behavioral p tree hPR, behavioral_to_mixed p tree hPR⟩

end

/-- **Corollary (mixed opponent profiles)**: Realization-equivalence on `tree` implies
identical outcome probabilities against any mixed strategy profile of the other players
(or any joint distribution over opponent pure strategy profiles). -/
theorem realizationEquivalent_against_mixed
    {P I : Type*} [DecidableEq P] [Fintype I] [DecidableEq I]
    {playerOf : I → P} {Act : I → Type*} [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)]
    {O : Type*} [DecidableEq O]
    {p : P} {μ : MixedStrategy playerOf Act p}
    {b : BehavioralStrategy playerOf Act p} {tree : GameTree I Act O}
    (heq : RealizationEquivalent p μ b tree)
    {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (πopp : Ω → ∀ i : I, playerOf i ≠ p → Act i → ℝ) (o : O) :
    (∑ ω : Ω, w ω * mixedOutcomeProb p μ (πopp ω) tree o) =
      ∑ ω : Ω, w ω * behavioralOutcomeProb p b (πopp ω) tree o := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [heq (πopp ω) o]

end MixedToBehavioral

end KuhnsTheorem
