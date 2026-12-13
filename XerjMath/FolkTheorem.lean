module

public import Mathlib

/-!
# Folk Theorem (Repeated Games)

This file formalizes the Nash Folk Theorem (Friedman, 1971) for finitely-many-player
infinitely repeated games with discounting:

1. `StageGame`, `Profile`, `OppProfile`, `minimax`, `IsFeasible`, and
   `IsStrictlyIndividuallyRational` for finite `P`-player normal-form stage games.
2. `RepeatedStrategy`, `discountedPayoff`, `IsNashEquilibrium`, and `grimTrigger`
   for infinitely repeated games with discount factor `δ ∈ (0, 1)` (both pure
   action paths and public-randomization correlated paths).
3. `folk_theorem_pure`: Every pure action profile `a*` with `minimax G p < G.u p a*`
   for all `p` is supported as the exact discounted average payoff of a grim-trigger
   Nash equilibrium for all `δ ∈ (δ₀, 1)`.
4. `folk_theorem`: Every feasible strictly individually rational payoff vector `v`
   (i.e. `v ∈ convexHull ℝ (Set.range fun a p => G.u p a)` with `minimax G p < v p`
   for all `p`) is the exact discounted average payoff of a Nash equilibrium of the
   repeated game for all `δ ∈ (δ₀, 1)`.
-/

@[expose] public section

namespace FolkTheorem

open scoped BigOperators

section StageGame

variable (P : Type*) (A : P → Type*)

/-- A pure action profile in a normal-form stage game. -/
abbrev Profile := ∀ p : P, A p

/-- An opponent action profile against player `p`. -/
abbrev OppProfile (p : P) := ∀ q : {q : P // q ≠ p}, A q.1

/-- A finite normal-form stage game with player set `P`, action sets `A p`,
and real-valued utility functions `u p`. -/
structure StageGame where
  u : P → Profile P A → ℝ

variable {P A}

/-- Combine a single action `a_p` for player `p` with an opponent profile `a_opp`. -/
def combineProfile [DecidableEq P] (p : P) (a_p : A p) (a_opp : OppProfile P A p) :
    Profile P A :=
  fun q => if h : q = p then h ▸ a_p else a_opp ⟨q, h⟩

@[simp]
lemma combineProfile_self [DecidableEq P] (p : P) (a_p : A p) (a_opp : OppProfile P A p) :
    combineProfile p a_p a_opp p = a_p := by
  simp [combineProfile]

@[simp]
lemma combineProfile_ne [DecidableEq P] {p q : P} (hq : q ≠ p)
    (a_p : A p) (a_opp : OppProfile P A p) :
    combineProfile p a_p a_opp q = a_opp ⟨q, hq⟩ := by
  simp [combineProfile, hq]

variable [Fintype P] [DecidableEq P] [∀ p, Fintype (A p)] [∀ p, Nonempty (A p)]

/-- Player `p`'s pure-action **minimax payoff** in `G`:
`min_{a_{-p}} max_{a_p} u_p(a_p, a_{-p})`. -/
noncomputable def minimax (G : StageGame P A) (p : P) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun a_opp : OppProfile P A p =>
    Finset.univ.sup' Finset.univ_nonempty fun a_p : A p =>
      G.u p (combineProfile p a_p a_opp)

/-- Existence of a minimax punishment profile `punishOpp G p` against player `p`
holding `p`'s stage payoff at or below `minimax G p` for every `a_p`. -/
lemma exists_punishOpp (G : StageGame P A) (p : P) :
    ∃ a_opp : OppProfile P A p, ∀ a_p : A p,
      G.u p (combineProfile p a_p a_opp) ≤ minimax G p := by
  have hmem := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a_opp : OppProfile P A p =>
      Finset.univ.sup' Finset.univ_nonempty fun a_p : A p =>
        G.u p (combineProfile p a_p a_opp))
  obtain ⟨a_opp, _, ha_opp⟩ := hmem
  refine ⟨a_opp, fun a_p => ?_⟩
  have hle : G.u p (combineProfile p a_p a_opp) ≤
      Finset.univ.sup' Finset.univ_nonempty fun a_p' : A p =>
        G.u p (combineProfile p a_p' a_opp) :=
    Finset.le_sup' (fun a_p' : A p => G.u p (combineProfile p a_p' a_opp)) (Finset.mem_univ a_p)
  rw [minimax, ha_opp]
  exact hle

/-- Canonical minimax punishment profile against player `p`. -/
noncomputable def punishOpp (G : StageGame P A) (p : P) : OppProfile P A p :=
  Classical.choose (exists_punishOpp G p)

lemma u_le_minimax_punishOpp (G : StageGame P A) (p : P) (a_p : A p) :
    G.u p (combineProfile p a_p (punishOpp G p)) ≤ minimax G p :=
  Classical.choose_spec (exists_punishOpp G p) a_p

/-- Maximum possible stage payoff for player `p` in `G`. -/
def maxPayoff (G : StageGame P A) (p : P) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a : Profile P A => G.u p a

/-- Minimum possible stage payoff for player `p` in `G`. -/
def minPayoff (G : StageGame P A) (p : P) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun a : Profile P A => G.u p a

lemma le_maxPayoff (G : StageGame P A) (p : P) (a : Profile P A) :
    G.u p a ≤ maxPayoff G p :=
  Finset.le_sup' (fun a' : Profile P A => G.u p a') (Finset.mem_univ a)

lemma minPayoff_le (G : StageGame P A) (p : P) (a : Profile P A) :
    minPayoff G p ≤ G.u p a :=
  Finset.inf'_le (fun a' : Profile P A => G.u p a') (Finset.mem_univ a)

lemma minPayoff_le_maxPayoff (G : StageGame P A) (p : P) :
    minPayoff G p ≤ maxPayoff G p := by
  let a : Profile P A := fun p => Classical.arbitrary (A p)
  exact le_trans (minPayoff_le G p a) (le_maxPayoff G p a)

/-- A payoff vector `v : P → ℝ` is **feasible** if it lies in the convex hull of
the stage-game pure-action payoff vectors. -/
def IsFeasible (G : StageGame P A) (v : P → ℝ) : Prop :=
  v ∈ convexHull ℝ (Set.range fun a : Profile P A => fun p => G.u p a)

/-- A payoff vector `v : P → ℝ` is **strictly individually rational** if every player
receives strictly more than their minimax payoff. -/
def IsStrictlyIndividuallyRational (G : StageGame P A) (v : P → ℝ) : Prop :=
  ∀ p : P, minimax G p < v p

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (A p)] [∀ p, Nonempty (A p)] in
lemma isFeasible_pure (G : StageGame P A) (a : Profile P A) :
    IsFeasible G (fun p => G.u p a) :=
  subset_convexHull ℝ _ ⟨a, rfl⟩

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (A p)] [∀ p, Nonempty (A p)] in
lemma isFeasible_iff_exists_lottery (G : StageGame P A) (v : P → ℝ) :
    IsFeasible G v ↔ ∃ (m : ℕ) (w : Fin (m + 1) → ℝ) (seq : Fin (m + 1) → Profile P A),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∀ p, ∑ k, w k * G.u p (seq k) = v p) := by
  constructor
  · intro hv
    rw [IsFeasible, convexHull_eq] at hv
    rcases hv with ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩
    have htn : t.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hw1
    let e := t.equivFin
    set m := t.card - 1
    have hcard : t.card = m + 1 := (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr htn)).symm
    let e' : t ≃ Fin (m + 1) := e.trans (finCongr hcard)
    have hseq : ∀ k : Fin (m + 1), ∃ a : Profile P A, (fun p => G.u p a) = z (e'.symm k).1 := by
      intro k
      exact hz (e'.symm k).1 (e'.symm k).2
    choose seq hseq using hseq
    refine ⟨m, fun k => w (e'.symm k).1, seq, ?_, ?_, ?_⟩
    · intro k
      exact hw0 _ (e'.symm k).2
    · rw [← hw1]
      refine Finset.sum_bij (fun k _ => (e'.symm k).1) ?_ ?_ ?_ ?_
      · intro k _; exact (e'.symm k).2
      · intro k₁ _ k₂ _ heq
        exact e'.symm.injective (Subtype.ext heq)
      · intro x hx
        exact ⟨e' ⟨x, hx⟩, Finset.mem_univ _, by simp⟩
      · intro k _; rfl
    · intro p
      simp only [Finset.centerMass, hw1, inv_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        one_mul]
      calc ∑ k : Fin (m + 1), w (e'.symm k).1 * G.u p (seq k)
          = ∑ k : Fin (m + 1), w (e'.symm k).1 * z (e'.symm k).1 p := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk : G.u p (seq k) = z (e'.symm k).1 p := congrFun (hseq k) p
            rw [hk]
        _ = ∑ x ∈ t, w x * z x p := by
            refine Finset.sum_bij (fun k _ => (e'.symm k).1) ?_ ?_ ?_ ?_
            · intro k _; exact (e'.symm k).2
            · intro k₁ _ k₂ _ heq
              exact e'.symm.injective (Subtype.ext heq)
            · intro x hx
              exact ⟨e' ⟨x, hx⟩, Finset.mem_univ _, by simp⟩
            · intro k _; rfl
  · rintro ⟨m, w, seq, hw0, hw1, hsum⟩
    rw [IsFeasible, convexHull_eq]
    refine ⟨Fin (m + 1), Finset.univ, w, fun k p => G.u p (seq k), fun k _ => hw0 k, hw1,
      fun k _ => ⟨seq k, rfl⟩, ?_⟩
    ext p
    simp only [Finset.centerMass, hw1, inv_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      one_mul]
    exact hsum p

end StageGame

section RepeatedGame

variable {P : Type*} {A : P → Type*} [Fintype P] [DecidableEq P]
  [∀ p, Fintype (A p)] [∀ p, DecidableEq (A p)] [∀ p, Nonempty (A p)]

/-- A period-`t` history in a repeated game with public randomizing signal `Fin (m + 1)`
records the realized `(signal, profile)` pairs for periods `0, ..., t - 1`. -/
abbrev History (P : Type*) (A : P → Type*) (m : ℕ) (t : ℕ) :=
  Fin t → Fin (m + 1) × Profile P A

/-- A repeated-game strategy for player `p` maps any history of length `t` and current
public signal `k : Fin (m + 1)` to an action in `A p`. -/
abbrev RepeatedStrategy (P : Type*) (A : P → Type*) (m : ℕ) (p : P) :=
  ∀ {t : ℕ}, History P A m t → Fin (m + 1) → A p

/-- A repeated-game strategy profile assigns a `RepeatedStrategy` to every player. -/
abbrev StrategyProfile (P : Type*) (A : P → Type*) (m : ℕ) :=
  ∀ p : P, RepeatedStrategy P A m p

/-- Update a strategy profile by replacing player `p`'s strategy with `σ_p`. -/
def updateStrategy {m : ℕ} (σ : StrategyProfile P A m) (p : P)
    (σ_p : RepeatedStrategy P A m p) : StrategyProfile P A m :=
  fun q => if h : q = p then h ▸ σ_p else σ q

/-- Extend a length-`t` history `h` by one step `(k, a)`. -/
def snocHistory {m t : ℕ} (h : History P A m t) (step : Fin (m + 1) × Profile P A) :
    History P A m (t + 1) :=
  Fin.snoc h step

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (A p)] [∀ p, DecidableEq (A p)]
  [∀ p, Nonempty (A p)] in
lemma snocHistory_injective {m t : ℕ} :
    Function.Injective (fun p : History P A m t × (Fin (m + 1) × Profile P A) =>
      snocHistory p.1 p.2) := by
  intro ⟨h₁, s₁⟩ ⟨h₂, s₂⟩ heq
  have hcast : h₁ = h₂ := by
    funext i
    have h1 := congrFun heq i.castSucc
    simp only [snocHistory, Fin.snoc_castSucc] at h1
    exact h1
  have hs : s₁ = s₂ := by
    have h2 := congrFun heq (Fin.last t)
    simp only [snocHistory, Fin.snoc_last] at h2
    exact h2
  simp [hcast, hs]

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (A p)] [∀ p, DecidableEq (A p)]
  [∀ p, Nonempty (A p)] in
lemma snocHistory_surjective {m t : ℕ} (h' : History P A m (t + 1)) :
    ∃ (h : History P A m t) (step : Fin (m + 1) × Profile P A), snocHistory h step = h' := by
  refine ⟨Fin.init h', h' (Fin.last t), ?_⟩
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [snocHistory]
  · intro j
    simp [snocHistory, Fin.init]

/-- Probability of history `h : History P A m t` under strategy profile `σ` and
public signal distribution `w : Fin (m + 1) → ℝ`. -/
noncomputable def histProb {m : ℕ} (w : Fin (m + 1) → ℝ) (σ : StrategyProfile P A m) :
    ∀ {t : ℕ}, History P A m t → ℝ
  | 0, _ => 1
  | _ + 1, h' =>
      let h := Fin.init h'
      let step := h' (Fin.last _)
      histProb w σ h * w step.1 *
        if step.2 = fun q => σ q h step.1 then 1 else 0

omit [DecidableEq P] [∀ p, Fintype (A p)] [∀ p, Nonempty (A p)] in
lemma histProb_nonneg {m : ℕ} {w : Fin (m + 1) → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (σ : StrategyProfile P A m) :
    ∀ {t : ℕ} (h : History P A m t), 0 ≤ histProb w σ h
  | 0, _ => zero_le_one
  | t + 1, h' => by
      dsimp only [histProb]
      refine mul_nonneg (mul_nonneg (histProb_nonneg hw0 σ (Fin.init h')) (hw0 _)) ?_
      split_ifs <;> norm_num

omit [∀ p, Nonempty (A p)] in
lemma histProb_sum_one {m : ℕ} {w : Fin (m + 1) → ℝ} (hw1 : ∑ k, w k = 1)
    (σ : StrategyProfile P A m) :
    ∀ (t : ℕ), ∑ h : History P A m t, histProb w σ h = 1
  | 0 => by
      have : Fintype.card (History P A m 0) = 1 := by
        simp [History]
      rw [Finset.sum_eq_single (fun i => Fin.elim0 i)]
      · rfl
      · intro h _ hne
        exact False.elim (hne (funext fun i => Fin.elim0 i))
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
  | t + 1 => by
      have hbij :
          ∑ h' : History P A m (t + 1), histProb w σ h' =
          ∑ p : History P A m t × (Fin (m + 1) × Profile P A),
            histProb w σ (snocHistory p.1 p.2) := by
        refine (Finset.sum_bij (fun p _ => snocHistory p.1 p.2) ?_ ?_ ?_ ?_).symm
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ _ p₂ _ heq; exact snocHistory_injective heq
        · intro h' _
          obtain ⟨h, step, rfl⟩ := snocHistory_surjective h'
          exact ⟨⟨h, step⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hbij]
      have hsimp : ∀ (h : History P A m t) (k : Fin (m + 1)) (a : Profile P A),
          histProb w σ (snocHistory h (k, a)) =
            histProb w σ h * w k * if a = fun q => σ q h k then 1 else 0 := by
        intro h k a
        dsimp only [histProb]
        have hinit : Fin.init (snocHistory h (k, a)) = h := by
          funext i; simp [snocHistory, Fin.init]
        have hlast : snocHistory h (k, a) (Fin.last t) = (k, a) := by simp [snocHistory]
        rw [hinit, hlast]
      simp_rw [Fintype.sum_prod_type, hsimp]
      have hinner : ∀ (h : History P A m t) (k : Fin (m + 1)),
          (∑ a : Profile P A, histProb w σ h * w k * if a = fun q => σ q h k then 1 else 0) =
            histProb w σ h * w k := by
        intro h k
        rw [Finset.sum_eq_single (fun q => σ q h k)]
        · simp
        · intro a _ ha; simp [ha]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      simp_rw [hinner, ← Finset.mul_sum, hw1, mul_one, histProb_sum_one hw1 σ t]

/-- Expected stage payoff of player `p` in period `t` under `σ` and signal distribution `w`. -/
noncomputable def stageExpectedPayoff (G : StageGame P A) {m : ℕ} (w : Fin (m + 1) → ℝ)
    (σ : StrategyProfile P A m) (t : ℕ) (p : P) : ℝ :=
  ∑ h : History P A m t, ∑ k : Fin (m + 1),
    histProb w σ h * w k * G.u p (fun q => σ q h k)

lemma stageExpectedPayoff_le_maxPayoff (G : StageGame P A) {m : ℕ} {w : Fin (m + 1) → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (σ : StrategyProfile P A m) (t : ℕ) (p : P) :
    stageExpectedPayoff G w σ t p ≤ maxPayoff G p := by
  calc stageExpectedPayoff G w σ t p
      ≤ ∑ h : History P A m t, ∑ k : Fin (m + 1),
          histProb w σ h * w k * maxPayoff G p := by
        refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (le_maxPayoff G p _)
          (mul_nonneg (histProb_nonneg hw0 σ h) (hw0 k))
    _ = maxPayoff G p := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hw1, mul_one, histProb_sum_one hw1 σ t,
          one_mul]

lemma minPayoff_le_stageExpectedPayoff (G : StageGame P A) {m : ℕ} {w : Fin (m + 1) → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (σ : StrategyProfile P A m) (t : ℕ) (p : P) :
    minPayoff G p ≤ stageExpectedPayoff G w σ t p := by
  calc minPayoff G p
      = ∑ h : History P A m t, ∑ k : Fin (m + 1),
          histProb w σ h * w k * minPayoff G p := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hw1, mul_one, histProb_sum_one hw1 σ t,
          one_mul]
    _ ≤ stageExpectedPayoff G w σ t p := by
        refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (minPayoff_le G p _)
          (mul_nonneg (histProb_nonneg hw0 σ h) (hw0 k))

lemma summable_geom_stageExpectedPayoff (G : StageGame P A) {m : ℕ} {w : Fin (m + 1) → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (σ : StrategyProfile P A m)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (p : P) :
    Summable fun t : ℕ => δ ^ t * stageExpectedPayoff G w σ t p := by
  let B := max (|maxPayoff G p|) (|minPayoff G p|)
  refine Summable.of_norm_bounded (g := fun t : ℕ => δ ^ t * B)
    ((summable_geometric_of_lt_one hδ0 hδ1).mul_right B) fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ0 t)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hδ0 t)
  rw [abs_le]
  constructor
  · have h1 := minPayoff_le_stageExpectedPayoff G hw0 hw1 σ t p
    have h2 : -B ≤ minPayoff G p := by
      have : |minPayoff G p| ≤ B := le_max_right _ _
      linarith [neg_abs_le (minPayoff G p)]
    linarith
  · have h1 := stageExpectedPayoff_le_maxPayoff G hw0 hw1 σ t p
    have h2 : maxPayoff G p ≤ B := le_trans (le_abs_self _) (le_max_left _ _)
    linarith

/-- Normalized discounted average payoff `(1 - δ) * ∑' t, δ^t * stageExpectedPayoff G w σ t p`. -/
noncomputable def discountedPayoff (G : StageGame P A) {m : ℕ} (w : Fin (m + 1) → ℝ)
    (δ : ℝ) (σ : StrategyProfile P A m) (p : P) : ℝ :=
  (1 - δ) * ∑' t : ℕ, δ ^ t * stageExpectedPayoff G w σ t p

/-- A strategy profile `σ` is a **Nash equilibrium** of the `δ`-discounted repeated game
if no player `p` can strictly improve their discounted average payoff by unilaterally
switching to another repeated-game strategy `σ_p'`. -/
def IsNashEquilibrium (G : StageGame P A) {m : ℕ} (w : Fin (m + 1) → ℝ)
    (δ : ℝ) (σ : StrategyProfile P A m) : Prop :=
  ∀ (p : P) (σ_p' : RepeatedStrategy P A m p),
    discountedPayoff G w δ (updateStrategy σ p σ_p') p ≤ discountedPayoff G w δ σ p

end RepeatedGame

section GrimTrigger

open Classical in
section

variable {P : Type*} {A : P → Type*} [Fintype P] [DecidableEq P]
  [∀ p, Fintype (A p)] [∀ p, DecidableEq (A p)] [∀ p, Nonempty (A p)]

/-- Predicate stating that in history `h`, every period `s < t` followed the target
`seq (h s).1`. -/
def NoDeviation {m t : ℕ} (seq : Fin (m + 1) → Profile P A) (h : History P A m t) : Prop :=
  ∀ s : Fin t, (h s).2 = seq (h s).1

/-- Unique first deviator in history `h`, if any period deviated from `seq`. -/
noncomputable def firstDeviator {m : ℕ} (seq : Fin (m + 1) → Profile P A) :
    ∀ {t : ℕ}, History P A m t → Option P
  | 0, _ => none
  | t + 1, h' =>
      match firstDeviator seq (Fin.init h') with
      | some p => some p
      | none =>
          let step := h' (Fin.last t)
          if step.2 = seq step.1 then none
          else
            let devs := Finset.univ.filter fun q : P => step.2 q ≠ seq step.1 q
            if hne : devs.Nonempty then some (Classical.choose hne)
            else none

/-- **Grim-trigger strategy profile** for stage game `G` and target sequence `seq`:
every player plays `seq k q` as long as no deviation has occurred, and if player `p`
is the first to deviate, all other players `q ≠ p` switch permanently to `punishOpp G p`. -/
noncomputable def grimTrigger (G : StageGame P A) {m : ℕ}
    (seq : Fin (m + 1) → Profile P A) : StrategyProfile P A m :=
  fun q {_t} h k =>
    match firstDeviator seq h with
    | none => seq k q
    | some p =>
        if hne : q = p then seq k q
        else punishOpp G p ⟨q, hne⟩

omit [DecidableEq P] [∀ p, Fintype (A p)] [∀ p, Nonempty (A p)] in
lemma firstDeviator_eq_none_of_noDeviation {m : ℕ} (seq : Fin (m + 1) → Profile P A) :
    ∀ {t : ℕ} {h : History P A m t}, NoDeviation seq h → firstDeviator seq h = none
  | 0, _, _ => rfl
  | t + 1, h', hno => by
      have hinit : NoDeviation seq (Fin.init h') := fun s => hno s.castSucc
      have hlast : (h' (Fin.last t)).2 = seq (h' (Fin.last t)).1 := hno (Fin.last t)
      dsimp only [firstDeviator]
      rw [firstDeviator_eq_none_of_noDeviation seq hinit]
      simp [hlast]

lemma grimTrigger_on_noDeviation (G : StageGame P A) {m : ℕ}
    (seq : Fin (m + 1) → Profile P A) {t : ℕ} {h : History P A m t}
    (hno : NoDeviation seq h) (k : Fin (m + 1)) (q : P) :
    grimTrigger G seq q h k = seq k q := by
  simp [grimTrigger, firstDeviator_eq_none_of_noDeviation seq hno]

lemma histProb_grimTrigger_noDeviation (G : StageGame P A) {m : ℕ}
    {w : Fin (m + 1) → ℝ} (seq : Fin (m + 1) → Profile P A) :
    ∀ {t : ℕ} {h : History P A m t},
      histProb w (grimTrigger G seq) h ≠ 0 → NoDeviation seq h
  | 0, _, _ => fun s => Fin.elim0 s
  | t + 1, h', hprob => by
      dsimp only [histProb] at hprob
      have hinit_prob : histProb w (grimTrigger G seq) (Fin.init h') ≠ 0 := by
        intro h0
        apply hprob
        simp [h0]
      have hinit_no : NoDeviation seq (Fin.init h') :=
        histProb_grimTrigger_noDeviation G seq hinit_prob
      have hstep_eq : (h' (Fin.last t)).2 =
          fun q => grimTrigger G seq q (Fin.init h') (h' (Fin.last t)).1 := by
        by_contra hne
        apply hprob
        simp [hne]
      have hlast_eq : (h' (Fin.last t)).2 = seq (h' (Fin.last t)).1 := by
        rw [hstep_eq]
        ext q
        exact grimTrigger_on_noDeviation G seq hinit_no _ q
      intro s
      refine Fin.lastCases hlast_eq (fun j => hinit_no j) s

lemma stageExpectedPayoff_grimTrigger (G : StageGame P A) {m : ℕ}
    {w : Fin (m + 1) → ℝ} (hw1 : ∑ k, w k = 1)
    (seq : Fin (m + 1) → Profile P A) (t : ℕ) (p : P) :
    stageExpectedPayoff G w (grimTrigger G seq) t p = ∑ k, w k * G.u p (seq k) := by
  have hsum :
      stageExpectedPayoff G w (grimTrigger G seq) t p =
      ∑ h : History P A m t, histProb w (grimTrigger G seq) h *
        (∑ k : Fin (m + 1), w k * G.u p (seq k)) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hprob : histProb w (grimTrigger G seq) h = 0
    · simp [hprob]
    · have hno := histProb_grimTrigger_noDeviation G seq hprob
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hprof : (fun q => grimTrigger G seq q h k) = seq k :=
        funext fun q => grimTrigger_on_noDeviation G seq hno k q
      rw [hprof, mul_assoc]
  rw [hsum, ← Finset.sum_mul, histProb_sum_one hw1 (grimTrigger G seq) t, one_mul]

lemma discountedPayoff_grimTrigger (G : StageGame P A) {m : ℕ}
    {w : Fin (m + 1) → ℝ} (hw1 : ∑ k, w k = 1)
    (seq : Fin (m + 1) → Profile P A) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (p : P) :
    discountedPayoff G w δ (grimTrigger G seq) p = ∑ k, w k * G.u p (seq k) := by
  simp only [discountedPayoff, stageExpectedPayoff_grimTrigger G hw1 seq]
  have htsum : (∑' t : ℕ, δ ^ t * ∑ k, w k * G.u p (seq k)) =
      (∑' t : ℕ, δ ^ t) * ∑ k, w k * G.u p (seq k) := tsum_mul_right
  rw [htsum, tsum_geometric_of_lt_one hδ0 hδ1]
  have h1δ : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ1.ne'
  field_simp

lemma firstDeviator_update_eq_some (G : StageGame P A) {m : ℕ}
    {w : Fin (m + 1) → ℝ} (seq : Fin (m + 1) → Profile P A)
    (p : P) (σ_p' : RepeatedStrategy P A m p) :
    ∀ {t : ℕ} {h : History P A m t},
      histProb w (updateStrategy (grimTrigger G seq) p σ_p') h ≠ 0 →
      ¬ NoDeviation seq h →
      firstDeviator seq h = some p
  | 0, h, _, hnot => False.elim (hnot fun s => Fin.elim0 s)
  | t + 1, h', hprob, hnot => by
      dsimp only [histProb] at hprob
      have hinit_prob : histProb w (updateStrategy (grimTrigger G seq) p σ_p') (Fin.init h') ≠ 0 := by
        intro h0
        apply hprob
        simp [h0]
      by_cases hinit_no : NoDeviation seq (Fin.init h')
      · have hlast_ne : (h' (Fin.last t)).2 ≠ seq (h' (Fin.last t)).1 := by
          intro hlast
          apply hnot
          exact Fin.lastCases hlast fun j => hinit_no j
        have hstep_eq : (h' (Fin.last t)).2 =
            fun q => updateStrategy (grimTrigger G seq) p σ_p' q (Fin.init h')
              (h' (Fin.last t)).1 := by
          by_contra hne
          apply hprob
          simp [hne]
        have hother : ∀ q ≠ p, (h' (Fin.last t)).2 q = seq (h' (Fin.last t)).1 q := by
          intro q hqp
          rw [hstep_eq]
          simp [updateStrategy, hqp, grimTrigger_on_noDeviation G seq hinit_no]
        have hp_ne : (h' (Fin.last t)).2 p ≠ seq (h' (Fin.last t)).1 p := by
          intro hp_eq
          apply hlast_ne
          ext q
          by_cases hqp : q = p
          · subst hqp; exact hp_eq
          · exact hother q hqp
        dsimp only [firstDeviator]
        rw [firstDeviator_eq_none_of_noDeviation seq hinit_no]
        simp only [hlast_ne, ↓reduceIte]
        have hdevs : (Finset.univ.filter fun q : P =>
            (h' (Fin.last t)).2 q ≠ seq (h' (Fin.last t)).1 q) = {p} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hq
            by_contra hqp
            exact hq (hother q hqp)
          · intro hqp
            subst hqp
            exact hp_ne
        have hne : (Finset.univ.filter fun q : P =>
            (h' (Fin.last t)).2 q ≠ seq (h' (Fin.last t)).1 q).Nonempty := by
          rw [hdevs]; exact ⟨p, Finset.mem_singleton_self p⟩
        simp only [hne, ↓reduceDIte]
        congr 1
        have hmem : Classical.choose hne ∈ ({p} : Finset P) := hdevs ▸ Classical.choose_spec hne
        simpa using hmem
      · have hih := firstDeviator_update_eq_some G seq p σ_p' hinit_prob hinit_no
        dsimp only [firstDeviator]
        rw [hih]

/-- Probability of no deviation having occurred before period `t` under `updateStrategy (grimTrigger G seq) p σ_p'`. -/
noncomputable def noDevProb (G : StageGame P A) {m : ℕ} (w : Fin (m + 1) → ℝ)
    (seq : Fin (m + 1) → Profile P A) (p : P) (σ_p' : RepeatedStrategy P A m p) (t : ℕ) : ℝ :=
  ∑ h : History P A m t with NoDeviation seq h,
    histProb w (updateStrategy (grimTrigger G seq) p σ_p') h

/-- Probability of player `p` deviating for the first time in period `t`. -/
noncomputable def firstDevProb (G : StageGame P A) {m : ℕ} (w : Fin (m + 1) → ℝ)
    (seq : Fin (m + 1) → Profile P A) (p : P) (σ_p' : RepeatedStrategy P A m p) (t : ℕ) : ℝ :=
  ∑ h : History P A m t with NoDeviation seq h,
    ∑ k : Fin (m + 1) with σ_p' h k ≠ seq k p,
      histProb w (updateStrategy (grimTrigger G seq) p σ_p') h * w k

lemma noDevProb_nonneg (G : StageGame P A) {m : ℕ} {w : Fin (m + 1) → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (seq : Fin (m + 1) → Profile P A) (p : P) (σ_p' : RepeatedStrategy P A m p) (t : ℕ) :
    0 ≤ noDevProb G w seq p σ_p' t := by
  exact Finset.sum_nonneg fun h _ => histProb_nonneg hw0 (updateStrategy (grimTrigger G seq) p σ_p') h

lemma firstDevProb_nonneg (G : StageGame P A) {m : ℕ} {w : Fin (m + 1) → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (seq : Fin (m + 1) → Profile P A) (p : P) (σ_p' : RepeatedStrategy P A m p) (t : ℕ) :
    0 ≤ firstDevProb G w seq p σ_p' t := by
  exact Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (histProb_nonneg hw0 (updateStrategy (grimTrigger G seq) p σ_p') h) (hw0 k)

lemma noDevProb_zero (G : StageGame P A) {m : ℕ} {w : Fin (m + 1) → ℝ}
    (seq : Fin (m + 1) → Profile P A) (p : P) (σ_p' : RepeatedStrategy P A m p) :
    noDevProb G w seq p σ_p' 0 = 1 := by
  classical
  simp only [noDevProb]
  have huniv : (Finset.univ.filter fun h : History P A m 0 => NoDeviation seq h) = Finset.univ := by
    ext h; simp [NoDeviation]
  rw [huniv]
  rw [Finset.sum_eq_single (fun i => Fin.elim0 i)]
  · rfl
  · intro h _ hne; exact False.elim (hne (funext fun i => Fin.elim0 i))
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

lemma noDevProb_le_one (G : StageGame P A) {m : ℕ} {w : Fin (m + 1) → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (seq : Fin (m + 1) → Profile P A) (p : P) (σ_p' : RepeatedStrategy P A m p) (t : ℕ) :
    noDevProb G w seq p σ_p' t ≤ 1 := by
  classical
  calc noDevProb G w seq p σ_p' t
      ≤ ∑ h : History P A m t, histProb w (updateStrategy (grimTrigger G seq) p σ_p') h :=
        Finset.sum_le_univ_sum_of_nonneg fun h => histProb_nonneg hw0 _ h
    _ = 1 := histProb_sum_one hw1 _ t

lemma noDevProb_succ (G : StageGame P A) {m : ℕ} {w : Fin (m + 1) → ℝ} (hw1 : ∑ k, w k = 1)
    (seq : Fin (m + 1) → Profile P A) (p : P) (σ_p' : RepeatedStrategy P A m p) (t : ℕ) :
    noDevProb G w seq p σ_p' (t + 1) =
      noDevProb G w seq p σ_p' t - firstDevProb G w seq p σ_p' t := by
  classical
  let σ' := updateStrategy (grimTrigger G seq) p σ_p'
  have hbij :
      noDevProb G w seq p σ_p' (t + 1) =
      ∑ x : History P A m t × (Fin (m + 1) × Profile P A),
        if NoDeviation seq (snocHistory x.1 x.2) then histProb w σ' (snocHistory x.1 x.2) else 0 := by
    simp only [noDevProb, Finset.sum_filter]
    refine (Finset.sum_bij (fun x _ => snocHistory x.1 x.2) ?_ ?_ ?_ ?_).symm
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ heq; exact snocHistory_injective heq
    · intro h' _
      obtain ⟨h, step, rfl⟩ := snocHistory_surjective h'
      exact ⟨⟨h, step⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hstep : ∀ (h : History P A m t) (k : Fin (m + 1)) (a : Profile P A),
      (if NoDeviation seq (snocHistory h (k, a)) then histProb w σ' (snocHistory h (k, a)) else 0) =
      if NoDeviation seq h ∧ a = seq k then
        histProb w σ' h * w k * (if a = fun q => σ' q h k then 1 else 0)
      else 0 := by
    intro h k a
    have hno_iff : NoDeviation seq (snocHistory h (k, a)) ↔ NoDeviation seq h ∧ a = seq k := by
      constructor
      · intro hno
        refine ⟨fun j => ?_, ?_⟩
        · have := hno j.castSucc
          simpa [snocHistory, Fin.snoc_castSucc] using this
        · have := hno (Fin.last t)
          simpa [snocHistory, Fin.snoc_last] using this
      · rintro ⟨hno, rfl⟩ s
        refine Fin.lastCases ?_ (fun j => ?_) s
        · simp [snocHistory]
        · simpa [snocHistory] using hno j
    have hprob_eq : histProb w σ' (snocHistory h (k, a)) =
        histProb w σ' h * w k * (if a = fun q => σ' q h k then 1 else 0) := by
      dsimp only [histProb]
      have hinit : Fin.init (snocHistory h (k, a)) = h := by
        funext i; simp [snocHistory, Fin.init]
      have hlast : snocHistory h (k, a) (Fin.last t) = (k, a) := by simp [snocHistory]
      rw [hinit, hlast]
    simp only [hno_iff, hprob_eq]
  simp_rw [hstep]
  have hsum_h : ∀ h : History P A m t,
      (∑ k : Fin (m + 1), ∑ a : Profile P A,
        if NoDeviation seq h ∧ a = seq k then
          histProb w σ' h * w k * (if a = fun q => σ' q h k then 1 else 0)
        else 0) =
      if NoDeviation seq h then
        histProb w σ' h - ∑ k : Fin (m + 1) with σ_p' h k ≠ seq k p, histProb w σ' h * w k
      else 0 := by
    intro h
    by_cases hno : NoDeviation seq h
    · simp only [hno, true_and, ↓reduceIte]
      have hinner : ∀ k : Fin (m + 1),
          (∑ a : Profile P A,
            if a = seq k then histProb w σ' h * w k * (if a = fun q => σ' q h k then 1 else 0)
            else 0) =
          if σ_p' h k = seq k p then histProb w σ' h * w k else 0 := by
        intro k
        rw [Finset.sum_eq_single (seq k)]
        · simp only [↓reduceIte]
          have hprof_eq : (seq k = fun q => σ' q h k) ↔ σ_p' h k = seq k p := by
            constructor
            · intro heq
              have := congrFun heq p
              simpa [σ', updateStrategy] using this.symm
            · intro heq
              ext q
              by_cases hqp : q = p
              · subst hqp; simp [σ', updateStrategy, heq]
              · simp [σ', updateStrategy, hqp, grimTrigger_on_noDeviation G seq hno]
          by_cases hdev : σ_p' h k = seq k p
          · have hprof := hprof_eq.mpr hdev
            simp [hdev, ← hprof]
          · have hprof : seq k ≠ fun q => σ' q h k := fun h => hdev (hprof_eq.mp h)
            simp [hdev, hprof]
        · intro a _ ha; simp [ha]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      simp_rw [hinner]
      have hsplit : (∑ k : Fin (m + 1), if σ_p' h k = seq k p then histProb w σ' h * w k else 0) +
          (∑ k : Fin (m + 1) with σ_p' h k ≠ seq k p, histProb w σ' h * w k) =
          ∑ k : Fin (m + 1), histProb w σ' h * w k := by
        rw [← Finset.sum_filter (p := fun k => σ_p' h k = seq k p)]
        have := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (m + 1))))
          (p := fun k => σ_p' h k = seq k p) (f := fun k => histProb w σ' h * w k)
        simpa using this
      have htot : ∑ k : Fin (m + 1), histProb w σ' h * w k = histProb w σ' h := by
        rw [← Finset.mul_sum, hw1, mul_one]
      linarith
    · simp [hno]
  simp_rw [hsum_h, ← Finset.sum_filter]
  rw [Finset.sum_sub_distrib]
  simp only [noDevProb, firstDevProb]
  rfl

lemma one_sub_noDevProb (G : StageGame P A) {m : ℕ} {w : Fin (m + 1) → ℝ} (hw1 : ∑ k, w k = 1)
    (seq : Fin (m + 1) → Profile P A) (p : P) (σ_p' : RepeatedStrategy P A m p) :
    ∀ t : ℕ, 1 - noDevProb G w seq p σ_p' t =
      ∑ s ∈ Finset.range t, firstDevProb G w seq p σ_p' s
  | 0 => by simp [noDevProb_zero]
  | t + 1 => by
      rw [noDevProb_succ G hw1, Finset.sum_range_succ, ← one_sub_noDevProb G hw1 seq p σ_p' t]
      ring

lemma stageExpectedPayoff_update_le (G : StageGame P A) {m : ℕ} {w : Fin (m + 1) → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (seq : Fin (m + 1) → Profile P A) (p : P) (σ_p' : RepeatedStrategy P A m p) (t : ℕ) :
    stageExpectedPayoff G w (updateStrategy (grimTrigger G seq) p σ_p') t p ≤
      (∑ k, w k * G.u p (seq k)) -
        ((∑ k, w k * G.u p (seq k)) - minimax G p) *
          (∑ s ∈ Finset.range t, firstDevProb G w seq p σ_p' s) +
        firstDevProb G w seq p σ_p' t * (maxPayoff G p - minPayoff G p) := by
  classical
  let σ' := updateStrategy (grimTrigger G seq) p σ_p'
  let v_p := ∑ k, w k * G.u p (seq k)
  let Δ := maxPayoff G p - minPayoff G p
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (minPayoff_le_maxPayoff G p)
  have hterm : ∀ h : History P A m t,
      (∑ k : Fin (m + 1), histProb w σ' h * w k * G.u p (fun q => σ' q h k)) ≤
      if NoDeviation seq h then
        histProb w σ' h * v_p +
          (∑ k : Fin (m + 1) with σ_p' h k ≠ seq k p, histProb w σ' h * w k) * Δ
      else
        histProb w σ' h * minimax G p := by
    intro h
    by_cases hno : NoDeviation seq h
    · simp only [hno, ↓reduceIte]
      have hk_le : ∀ k : Fin (m + 1),
          histProb w σ' h * w k * G.u p (fun q => σ' q h k) ≤
          histProb w σ' h * w k * G.u p (seq k) +
            (if σ_p' h k ≠ seq k p then histProb w σ' h * w k * Δ else 0) := by
        intro k
        by_cases hdev : σ_p' h k = seq k p
        · have hprof : (fun q => σ' q h k) = seq k := by
            ext q
            by_cases hqp : q = p
            · subst hqp; simp [σ', updateStrategy, hdev]
            · simp [σ', updateStrategy, hqp, grimTrigger_on_noDeviation G seq hno]
          simp [hdev, hprof]
        · simp only [ne_eq, hdev, not_false_eq_true, ↓reduceIte]
          have h1 : G.u p (fun q => σ' q h k) ≤ maxPayoff G p := le_maxPayoff G p _
          have h2 : minPayoff G p ≤ G.u p (seq k) := minPayoff_le G p _
          have hhw : 0 ≤ histProb w σ' h * w k := mul_nonneg (histProb_nonneg hw0 σ' h) (hw0 k)
          have h3 : G.u p (fun q => σ' q h k) ≤ G.u p (seq k) + Δ := by
            dsimp only [Δ]; linarith
          calc histProb w σ' h * w k * G.u p (fun q => σ' q h k)
              ≤ histProb w σ' h * w k * (G.u p (seq k) + Δ) :=
                mul_le_mul_of_nonneg_left h3 hhw
            _ = histProb w σ' h * w k * G.u p (seq k) + histProb w σ' h * w k * Δ := by ring
      calc ∑ k : Fin (m + 1), histProb w σ' h * w k * G.u p (fun q => σ' q h k)
          ≤ ∑ k : Fin (m + 1), (histProb w σ' h * w k * G.u p (seq k) +
              (if σ_p' h k ≠ seq k p then histProb w σ' h * w k * Δ else 0)) :=
            Finset.sum_le_sum fun k _ => hk_le k
        _ = (∑ k, histProb w σ' h * w k * G.u p (seq k)) +
              (∑ k, if σ_p' h k ≠ seq k p then histProb w σ' h * w k * Δ else 0) :=
            Finset.sum_add_distrib
        _ = histProb w σ' h * v_p +
              (∑ k : Fin (m + 1) with σ_p' h k ≠ seq k p, histProb w σ' h * w k) * Δ := by
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
            · rw [← Finset.sum_filter (p := fun k => σ_p' h k ≠ seq k p), Finset.sum_mul]
    · simp only [hno, ↓reduceIte]
      by_cases hprob : histProb w σ' h = 0
      · simp [hprob]
      · have hfd : firstDeviator seq h = some p := firstDeviator_update_eq_some G seq p σ_p' hprob hno
        have hk_le : ∀ k : Fin (m + 1),
            histProb w σ' h * w k * G.u p (fun q => σ' q h k) ≤
            histProb w σ' h * w k * minimax G p := by
          intro k
          have hprof : (fun q => σ' q h k) = combineProfile p (σ_p' h k) (punishOpp G p) := by
            ext q
            by_cases hqp : q = p
            · subst hqp; simp [σ', updateStrategy]
            · simp [σ', updateStrategy, hqp, grimTrigger, hfd]
          rw [hprof]
          exact mul_le_mul_of_nonneg_left (u_le_minimax_punishOpp G p _)
            (mul_nonneg (histProb_nonneg hw0 σ' h) (hw0 k))
        calc ∑ k : Fin (m + 1), histProb w σ' h * w k * G.u p (fun q => σ' q h k)
            ≤ ∑ k : Fin (m + 1), histProb w σ' h * w k * minimax G p :=
              Finset.sum_le_sum fun k _ => hk_le k
          _ = histProb w σ' h * minimax G p := by
              rw [← Finset.sum_mul, ← Finset.mul_sum, hw1, mul_one]
  calc stageExpectedPayoff G w σ' t p
      ≤ ∑ h : History P A m t,
          if NoDeviation seq h then
            histProb w σ' h * v_p +
              (∑ k : Fin (m + 1) with σ_p' h k ≠ seq k p, histProb w σ' h * w k) * Δ
          else
            histProb w σ' h * minimax G p :=
        Finset.sum_le_sum fun h _ => hterm h
    _ = (∑ h : History P A m t with NoDeviation seq h, histProb w σ' h * v_p) +
          (∑ h : History P A m t with NoDeviation seq h,
            (∑ k : Fin (m + 1) with σ_p' h k ≠ seq k p, histProb w σ' h * w k) * Δ) +
          (∑ h : History P A m t with ¬ NoDeviation seq h, histProb w σ' h * minimax G p) := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun h => NoDeviation seq h)]
        have hpos_sum :
            (∑ x : History P A m t with NoDeviation seq x,
              if NoDeviation seq x then histProb w σ' x * v_p +
                (∑ k : Fin (m + 1) with σ_p' x k ≠ seq k p, histProb w σ' x * w k) * Δ
              else histProb w σ' x * minimax G p) =
            (∑ h : History P A m t with NoDeviation seq h, histProb w σ' h * v_p) +
              (∑ h : History P A m t with NoDeviation seq h,
                (∑ k : Fin (m + 1) with σ_p' h k ≠ seq k p, histProb w σ' h * w k) * Δ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun h hh => ?_
          simp [(Finset.mem_filter.mp hh).2]
        have hneg_sum :
            (∑ x : History P A m t with ¬ NoDeviation seq x,
              if NoDeviation seq x then histProb w σ' x * v_p +
                (∑ k : Fin (m + 1) with σ_p' x k ≠ seq k p, histProb w σ' x * w k) * Δ
              else histProb w σ' x * minimax G p) =
            ∑ h : History P A m t with ¬ NoDeviation seq h, histProb w σ' h * minimax G p := by
          refine Finset.sum_congr rfl fun h hh => ?_
          simp [(Finset.mem_filter.mp hh).2]
        rw [hpos_sum, hneg_sum]
    _ = noDevProb G w seq p σ_p' t * v_p + firstDevProb G w seq p σ_p' t * Δ +
          (1 - noDevProb G w seq p σ_p' t) * minimax G p := by
        have hnot : (∑ h : History P A m t with ¬ NoDeviation seq h, histProb w σ' h) =
            1 - noDevProb G w seq p σ_p' t := by
          have htot := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (History P A m t)))
            (p := fun h => NoDeviation seq h) (f := fun h => histProb w σ' h)
          rw [histProb_sum_one hw1 σ' t] at htot
          have hnd : (∑ h : History P A m t with NoDeviation seq h, histProb w σ' h) =
              noDevProb G w seq p σ_p' t := rfl
          linarith
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hnot]
        rfl
    _ = v_p - (v_p - minimax G p) * (∑ s ∈ Finset.range t, firstDevProb G w seq p σ_p' s) +
          firstDevProb G w seq p σ_p' t * Δ := by
        rw [← one_sub_noDevProb G hw1 seq p σ_p' t]
        ring

lemma folk_theorem_threshold_bound (G : StageGame P A) {m : ℕ} {w : Fin (m + 1) → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (seq : Fin (m + 1) → Profile P A)
    (hIR : ∀ p, minimax G p < ∑ k, w k * G.u p (seq k)) :
    ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧ δ₀ < 1 ∧ ∀ δ ∈ Set.Ioo δ₀ 1,
      IsNashEquilibrium G w δ (grimTrigger G seq) := by
  by_cases hP : Nonempty P
  · have hPne : (Finset.univ : Finset P).Nonempty := Finset.univ_nonempty
    let Δ : P → ℝ := fun p => maxPayoff G p - minPayoff G p
    let v : P → ℝ := fun p => ∑ k, w k * G.u p (seq k)
    let δp : P → ℝ := fun p => Δ p / (Δ p + (v p - minimax G p))
    have hδp_lt : ∀ p, δp p < 1 := by
      intro p
      have hΔ : 0 ≤ Δ p := sub_nonneg.mpr (minPayoff_le_maxPayoff G p)
      have hgap : 0 < v p - minimax G p := sub_pos.mpr (hIR p)
      rw [div_lt_one (by linarith)]
      linarith
    let δ₀ := max 0 (Finset.univ.sup' hPne δp)
    have hδ₀_lt : δ₀ < 1 := by
      rw [max_lt_iff]
      refine ⟨zero_lt_one, ?_⟩
      rw [Finset.sup'_lt_iff]
      intro p _
      exact hδp_lt p
    refine ⟨δ₀, le_max_left _ _, hδ₀_lt, fun δ ⟨hδ_gt, hδ1⟩ p σ_p' => ?_⟩
    have hδ0 : 0 ≤ δ := le_trans (le_max_left _ _) hδ_gt.le
    have hδ_gt_p : δp p < δ := by
      have h1 : δp p ≤ Finset.univ.sup' hPne δp := Finset.le_sup' δp (Finset.mem_univ p)
      have h2 : Finset.univ.sup' hPne δp ≤ δ₀ := le_max_right _ _
      linarith
    have hΔ : 0 ≤ Δ p := sub_nonneg.mpr (minPayoff_le_maxPayoff G p)
    have hgap : 0 < v p - minimax G p := sub_pos.mpr (hIR p)
    have hineq_p : (1 - δ) * Δ p - δ * (v p - minimax G p) ≤ 0 := by
      have hdenom : 0 < Δ p + (v p - minimax G p) := by linarith
      have hmul : Δ p < δ * (Δ p + (v p - minimax G p)) := (div_lt_iff₀ hdenom).mp hδ_gt_p
      linarith
    let σ' := updateStrategy (grimTrigger G seq) p σ_p'
    let d := firstDevProb G w seq p σ_p'
    have hpartial : ∀ N : ℕ,
        (1 - δ) * ∑ t ∈ Finset.range N, δ ^ t * stageExpectedPayoff G w σ' t p ≤
          (1 - δ ^ N) * v p + δ ^ N * (v p - minimax G p) := by
      intro N
      have hterm_le :
          ∑ t ∈ Finset.range N, δ ^ t * stageExpectedPayoff G w σ' t p ≤
          ∑ t ∈ Finset.range N, δ ^ t *
            (v p - (v p - minimax G p) * (∑ s ∈ Finset.range t, d s) + d t * Δ p) := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact mul_le_mul_of_nonneg_left (stageExpectedPayoff_update_le G hw0 hw1 seq p σ_p' t)
          (pow_nonneg hδ0 t)
      have hmul_le :
          (1 - δ) * ∑ t ∈ Finset.range N, δ ^ t * stageExpectedPayoff G w σ' t p ≤
          (1 - δ) * ∑ t ∈ Finset.range N, δ ^ t *
            (v p - (v p - minimax G p) * (∑ s ∈ Finset.range t, d s) + d t * Δ p) :=
        mul_le_mul_of_nonneg_left hterm_le (sub_nonneg.mpr hδ1.le)
      have h1 : (1 - δ) * ∑ t ∈ Finset.range N, δ ^ t * v p = (1 - δ ^ N) * v p := by
        rw [← Finset.sum_mul]
        have hgeom : (∑ t ∈ Finset.range N, δ ^ t) * (1 - δ) = 1 - δ ^ N := by
          linarith [geom_sum_mul δ N]
        rw [← hgeom]
        ring
      have h2_comm :
          ∑ t ∈ Finset.range N, δ ^ t * (∑ s ∈ Finset.range t, d s) =
          ∑ s ∈ Finset.range N, d s * ∑ t ∈ Finset.Ico (s + 1) N, δ ^ t := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨t, s⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
          exact ⟨lt_trans hx.2 hx.1, Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt hx.2, hx.1⟩⟩
        · rintro ⟨t₁, s₁⟩ _ ⟨t₂, s₂⟩ _ heq
          cases heq; rfl
        · rintro ⟨s, t⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx
          exact ⟨⟨t, s⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hx.2.2,
            Finset.mem_range.mpr hx.2.1⟩, rfl⟩
        · rintro ⟨t, s⟩ _; ring
      have h2_ico : ∀ s ∈ Finset.range N,
          (1 - δ) * ∑ t ∈ Finset.Ico (s + 1) N, δ ^ t = δ ^ (s + 1) - δ ^ N := by
        intro s hs
        have hsN : s + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hs)
        have hsplit : ∑ t ∈ Finset.range N, δ ^ t =
            (∑ t ∈ Finset.range (s + 1), δ ^ t) + ∑ t ∈ Finset.Ico (s + 1) N, δ ^ t := by
          rw [← Finset.sum_range_add_sum_Ico _ hsN]
        have hsum_ico : ∑ t ∈ Finset.Ico (s + 1) N, δ ^ t =
            (∑ t ∈ Finset.range N, δ ^ t) - ∑ t ∈ Finset.range (s + 1), δ ^ t := by linarith
        rw [hsum_ico, mul_sub]
        have hg1 : (1 - δ) * ∑ t ∈ Finset.range N, δ ^ t = 1 - δ ^ N := by
          have := geom_sum_mul δ N; linarith
        have hg2 : (1 - δ) * ∑ t ∈ Finset.range (s + 1), δ ^ t = 1 - δ ^ (s + 1) := by
          have := geom_sum_mul δ (s + 1); linarith
        rw [hg1, hg2]; ring
      have hdecomp :
          (1 - δ) * ∑ t ∈ Finset.range N, δ ^ t *
            (v p - (v p - minimax G p) * (∑ s ∈ Finset.range t, d s) + d t * Δ p) =
          (1 - δ ^ N) * v p + δ ^ N * (v p - minimax G p) * (∑ s ∈ Finset.range N, d s) +
            ∑ s ∈ Finset.range N, d s * δ ^ s * ((1 - δ) * Δ p - δ * (v p - minimax G p)) := by
        have hsplit :
            ∑ t ∈ Finset.range N, δ ^ t *
              (v p - (v p - minimax G p) * (∑ s ∈ Finset.range t, d s) + d t * Δ p) =
            (∑ t ∈ Finset.range N, δ ^ t * v p) -
              (v p - minimax G p) * ∑ t ∈ Finset.range N, δ ^ t * (∑ s ∈ Finset.range t, d s) +
              ∑ t ∈ Finset.range N, δ ^ t * (d t * Δ p) := by
          have hterm_eq : ∀ t : ℕ,
              δ ^ t * (v p - (v p - minimax G p) * (∑ s ∈ Finset.range t, d s) + d t * Δ p) =
              δ ^ t * v p - (v p - minimax G p) * (δ ^ t * (∑ s ∈ Finset.range t, d s)) +
                δ ^ t * (d t * Δ p) := fun t => by ring
          simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsplit, mul_add, mul_sub, h1]
        have h2' : (1 - δ) * ((v p - minimax G p) *
              ∑ t ∈ Finset.range N, δ ^ t * (∑ s ∈ Finset.range t, d s)) =
            (v p - minimax G p) * ∑ s ∈ Finset.range N, d s * (δ ^ (s + 1) - δ ^ N) := by
          rw [h2_comm, mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [mul_left_comm, h2_ico s hs]
        rw [h2']
        have h2'' : (v p - minimax G p) * ∑ s ∈ Finset.range N, d s * (δ ^ (s + 1) - δ ^ N) =
            (∑ s ∈ Finset.range N, d s * δ ^ s * (δ * (v p - minimax G p))) -
              δ ^ N * (v p - minimax G p) * (∑ s ∈ Finset.range N, d s) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          have hsub : ∑ s ∈ Finset.range N, (v p - minimax G p) * (d s * (δ ^ (s + 1) - δ ^ N)) =
              ∑ s ∈ Finset.range N, (d s * δ ^ s * (δ * (v p - minimax G p)) -
                δ ^ N * (v p - minimax G p) * d s) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [pow_succ]; ring
          rw [hsub, Finset.sum_sub_distrib]
        rw [h2'']
        have h3 : (1 - δ) * ∑ t ∈ Finset.range N, δ ^ t * (d t * Δ p) =
            ∑ s ∈ Finset.range N, d s * δ ^ s * ((1 - δ) * Δ p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [h3]
        have h4 : ∑ s ∈ Finset.range N, d s * δ ^ s * ((1 - δ) * Δ p - δ * (v p - minimax G p)) =
            (∑ s ∈ Finset.range N, d s * δ ^ s * ((1 - δ) * Δ p)) -
              ∑ s ∈ Finset.range N, d s * δ ^ s * (δ * (v p - minimax G p)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [h4]
        ring
      have hlast_nonpos :
          ∑ s ∈ Finset.range N, d s * δ ^ s * ((1 - δ) * Δ p - δ * (v p - minimax G p)) ≤ 0 := by
        refine Finset.sum_nonpos fun s _ => ?_
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (firstDevProb_nonneg G hw0 seq p σ_p' s) (pow_nonneg hδ0 s)) hineq_p
      have hsum_d_le : ∑ s ∈ Finset.range N, d s ≤ 1 := by
        rw [← one_sub_noDevProb G hw1 seq p σ_p' N]
        linarith [noDevProb_nonneg G hw0 seq p σ_p' N]
      have hmid_le : δ ^ N * (v p - minimax G p) * (∑ s ∈ Finset.range N, d s) ≤
          δ ^ N * (v p - minimax G p) :=
        mul_le_of_le_one_right (mul_nonneg (pow_nonneg hδ0 N) hgap.le) hsum_d_le
      linarith
    have htend_lhs : Filter.Tendsto
        (fun N : ℕ => (1 - δ) * ∑ t ∈ Finset.range N, δ ^ t * stageExpectedPayoff G w σ' t p)
        Filter.atTop (nhds (discountedPayoff G w δ σ' p)) := by
      have hs := (summable_geom_stageExpectedPayoff G hw0 hw1 σ' hδ0 hδ1 p).hasSum.tendsto_sum_nat
      exact hs.const_mul (1 - δ)
    have htend_rhs : Filter.Tendsto
        (fun N : ℕ => (1 - δ ^ N) * v p + δ ^ N * (v p - minimax G p))
        Filter.atTop (nhds (v p)) := by
      have hpow : Filter.Tendsto (fun N : ℕ => δ ^ N) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1
      have hlim : nhds (v p) = nhds ((1 - (0 : ℝ)) * v p + 0 * (v p - minimax G p)) := by ring_nf
      rw [hlim]
      exact ((tendsto_const_nhds.sub hpow).mul_const (v p)).add (hpow.mul_const _)
    have hle : discountedPayoff G w δ σ' p ≤ v p :=
      le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hpartial)
    rw [discountedPayoff_grimTrigger G hw1 seq hδ0 hδ1 p]
    exact hle
  · rw [not_nonempty_iff] at hP
    exact ⟨0, le_rfl, zero_lt_one, fun δ _ p => False.elim (hP.false p)⟩

end

end GrimTrigger

section FolkTheorems

variable {P : Type*} {A : P → Type*} [Fintype P] [DecidableEq P]
  [∀ p, Fintype (A p)] [∀ p, DecidableEq (A p)] [∀ p, Nonempty (A p)]

/-- **Nash Folk Theorem (pure action target)**: For any pure stage-game action profile
`a*` giving every player strictly more than their minimax payoff, there exists a
discount threshold `δ₀ < 1` such that for all `δ ∈ (δ₀, 1)`, the grim-trigger
strategy targeting `a*` is a Nash equilibrium with discounted average payoff `G.u · a*`. -/
theorem folk_theorem_pure (G : StageGame P A) (a_star : Profile P A)
    (hIR : IsStrictlyIndividuallyRational G (fun p => G.u p a_star)) :
    ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧ δ₀ < 1 ∧ ∀ δ ∈ Set.Ioo δ₀ 1,
      IsNashEquilibrium G (fun _ : Fin 1 => (1 : ℝ)) δ (grimTrigger G (fun _ => a_star)) ∧
      ∀ p, discountedPayoff G (fun _ : Fin 1 => (1 : ℝ)) δ
        (grimTrigger G (fun _ => a_star)) p = G.u p a_star := by
  have hw0 : ∀ k : Fin 1, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hw1 : ∑ _k : Fin 1, (1 : ℝ) = 1 := by simp
  have hIR' : ∀ p, minimax G p < ∑ _k : Fin 1, (1 : ℝ) * G.u p a_star := by
    intro p; simpa using hIR p
  obtain ⟨δ₀, hδ₀_nn, hδ₀_lt, hne⟩ :=
    folk_theorem_threshold_bound G hw0 hw1 (fun _ => a_star) hIR'
  refine ⟨δ₀, hδ₀_nn, hδ₀_lt, fun δ hδ => ⟨hne δ hδ, fun p => ?_⟩⟩
  have hδ0 : 0 ≤ δ := le_trans hδ₀_nn hδ.1.le
  rw [discountedPayoff_grimTrigger G hw1 (fun _ => a_star) hδ0 hδ.2 p]
  simp

/-- **Nash Folk Theorem (general feasible payoff)**: For every feasible strictly
individually rational payoff vector `v : P → ℝ`, there exist a public-randomization
signal space `Fin (m + 1)` with distribution `w`, a grim-trigger strategy profile `σ`,
and a discount threshold `δ₀ < 1` such that for all `δ ∈ (δ₀, 1)`, `σ` is a Nash
equilibrium of the `δ`-discounted repeated game with exact discounted average payoff `v`. -/
theorem folk_theorem (G : StageGame P A) (v : P → ℝ)
    (hfeas : IsFeasible G v) (hIR : IsStrictlyIndividuallyRational G v) :
    ∃ (m : ℕ) (w : Fin (m + 1) → ℝ) (σ : StrategyProfile P A m) (δ₀ : ℝ),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧ 0 ≤ δ₀ ∧ δ₀ < 1 ∧
      ∀ δ ∈ Set.Ioo δ₀ 1,
        IsNashEquilibrium G w δ σ ∧
        ∀ p, discountedPayoff G w δ σ p = v p := by
  obtain ⟨m, w, seq, hw0, hw1, hsum⟩ := (isFeasible_iff_exists_lottery G v).mp hfeas
  have hIR' : ∀ p, minimax G p < ∑ k, w k * G.u p (seq k) := by
    intro p; rw [hsum p]; exact hIR p
  obtain ⟨δ₀, hδ₀_nn, hδ₀_lt, hne⟩ :=
    folk_theorem_threshold_bound G hw0 hw1 seq hIR'
  refine ⟨m, w, grimTrigger G seq, δ₀, hw0, hw1, hδ₀_nn, hδ₀_lt, fun δ hδ => ⟨hne δ hδ, fun p => ?_⟩⟩
  have hδ0 : 0 ≤ δ := le_trans hδ₀_nn hδ.1.le
  rw [discountedPayoff_grimTrigger G hw1 seq hδ0 hδ.2 p, hsum p]

end FolkTheorems

end FolkTheorem

