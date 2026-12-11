module

public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic

/-!
# Gibbard–Satterthwaite theorem

This file proves the Gibbard–Satterthwaite theorem (`Q612021` in the Xerj Math observatory /
Mathlib 1000+ list) using Benoît's / Sen's induction on the number of voters:

* `GibbardSatterthwaite.Ballot`: a strict total preference ranking on a finite set of
  alternatives `A`, represented as a bijection `A ≃ Fin (Fintype.card A)` (rank `0` is top).
* `GibbardSatterthwaite.prefers`: `prefers b x y ↔ b x < b y`.
* `GibbardSatterthwaite.StrategyProof`: no voter can strictly improve their outcome by
  misreporting their ballot.
* `GibbardSatterthwaite.Dictatorial`: there exists a voter whose top-ranked alternative is
  always chosen.
* `GibbardSatterthwaite.gibbard_satterthwaite`: every surjective, strategy-proof social choice
  function on at least 3 alternatives is dictatorial.
-/

open Finset

public section

namespace GibbardSatterthwaite

/-- A strict total preference ranking (ballot) on a finite set of alternatives `A`, represented
as a ranking bijection `A ≃ Fin (Fintype.card A)` where rank `0` is the most preferred alternative. -/
abbrev Ballot (A : Type*) [Fintype A] := A ≃ Fin (Fintype.card A)

/-- Under ballot `b`, alternative `x` is strictly preferred to `y` if `x` has a smaller rank. -/
def prefers {A : Type*} [Fintype A] (b : Ballot A) (x y : A) : Prop :=
  b x < b y

/-- A social choice function `f : (V → Ballot A) → A` is **strategy-proof** if no voter `i` can
strictly improve their outcome (according to their true ballot `P i`) by misreporting `b'`. -/
def StrategyProof {V A : Type*} [DecidableEq V] [Fintype A]
    (f : (V → Ballot A) → A) : Prop :=
  ∀ (P : V → Ballot A) (i : V) (b' : Ballot A),
    ¬ prefers (P i) (f (Function.update P i b')) (f P)

/-- A social choice function `f : (V → Ballot A) → A` is **dictatorial** if there exists a voter
`d : V` whose top-ranked alternative is always selected. -/
def Dictatorial {V A : Type*} [Fintype A] (f : (V → Ballot A) → A) : Prop :=
  ∃ d : V, ∀ (P : V → Ballot A) (a : A), a ≠ f P → prefers (P d) (f P) a

end GibbardSatterthwaite

end

namespace GibbardSatterthwaite

section BallotHelpers

variable {A : Type*} [Fintype A]

private lemma prefers_irrefl (b : Ballot A) (x : A) : ¬ prefers b x x :=
  lt_irrefl _

private lemma prefers_asymm (b : Ballot A) {x y : A} (h : prefers b x y) : ¬ prefers b y x :=
  lt_asymm h

private lemma prefers_trans (b : Ballot A) {x y z : A}
    (h1 : prefers b x y) (h2 : prefers b y z) : prefers b x z :=
  lt_trans h1 h2

private lemma prefers_or_of_ne (b : Ballot A) {x y : A} (h : x ≠ y) :
    prefers b x y ∨ prefers b y x :=
  lt_or_gt_of_ne fun heq => h (b.injective heq)

private def topOf (hA : 0 < Fintype.card A) (b : Ballot A) : A :=
  b.symm ⟨0, hA⟩

private lemma topOf_eq_iff (hA : 0 < Fintype.card A) (b : Ballot A) (x : A) :
    topOf hA b = x ↔ ∀ a : A, a ≠ x → prefers b x a := by
  constructor
  · rintro rfl a ha
    have h0 : (b (topOf hA b)).val = 0 := by simp [topOf]
    have ha_ne : b a ≠ b (topOf hA b) := fun h => ha (b.injective h)
    have ha_pos : 0 < (b a).val := by
      by_contra hle
      apply ha_ne
      exact Fin.ext (by omega)
    exact Fin.lt_def.mpr (by omega)
  · intro hall
    by_contra hne
    have h1 := Fin.lt_def.mp (hall (topOf hA b) hne)
    have h0 : (b (topOf hA b)).val = 0 := by simp [topOf]
    omega

private lemma prefers_topOf (hA : 0 < Fintype.card A) (b : Ballot A) {a : A}
    (ha : a ≠ topOf hA b) : prefers b (topOf hA b) a :=
  (topOf_eq_iff hA b (topOf hA b)).mp rfl a ha

private lemma not_prefers_topOf (hA : 0 < Fintype.card A) (b : Ballot A) (a : A) :
    ¬ prefers b a (topOf hA b) := by
  intro h
  by_cases ha : a = topOf hA b
  · subst ha; exact prefers_irrefl b _ h
  · exact prefers_asymm b (prefers_topOf hA b ha) h

/-- Construct a ballot whose top-ranked alternative is `x`. -/
private noncomputable def ballotWithTop (hA : 0 < Fintype.card A) (x : A) : Ballot A :=
  let e : Ballot A := Fintype.equivFin A
  e.trans (Equiv.swap (e x) ⟨0, hA⟩)

private lemma topOf_ballotWithTop (hA : 0 < Fintype.card A) (x : A) :
    topOf hA (ballotWithTop hA x) = x := by
  unfold topOf ballotWithTop
  simp

/-- Construct a ballot whose rank-0 alternative is `x` and rank-1 alternative is `y`. -/
private noncomputable def ballotWithTopTwo (hA : 2 ≤ Fintype.card A) {x y : A} (_hxy : x ≠ y) :
    Ballot A :=
  let b₁ : Ballot A := ballotWithTop (by omega) x
  b₁.trans (Equiv.swap (b₁ y) ⟨1, by omega⟩)

private lemma ballotWithTopTwo_rank_zero (hA : 2 ≤ Fintype.card A) {x y : A} (hxy : x ≠ y) :
    ballotWithTopTwo hA hxy x = ⟨0, by omega⟩ := by
  unfold ballotWithTopTwo
  have hx0 : ballotWithTop (by omega) x x = ⟨0, by omega⟩ := by
    have := topOf_ballotWithTop (by omega : 0 < Fintype.card A) x
    unfold topOf at this
    exact ((ballotWithTop (by omega) x).symm_apply_eq.mp this).symm
  have hy0 : ballotWithTop (by omega) x y ≠ ⟨0, by omega⟩ := by
    intro h
    exact hxy ((ballotWithTop (by omega) x).injective (hx0.trans h.symm))
  have h01 : (⟨0, by omega⟩ : Fin (Fintype.card A)) ≠ ⟨1, by omega⟩ := by
    intro h; simp [Fin.ext_iff] at h
  simp only [Equiv.trans_apply, hx0, Equiv.swap_apply_of_ne_of_ne hy0.symm h01]

private lemma ballotWithTopTwo_rank_one (hA : 2 ≤ Fintype.card A) {x y : A} (hxy : x ≠ y) :
    ballotWithTopTwo hA hxy y = ⟨1, by omega⟩ := by
  unfold ballotWithTopTwo
  simp

private lemma topOf_ballotWithTopTwo (hA : 2 ≤ Fintype.card A) {x y : A} (hxy : x ≠ y) :
    topOf (by omega) (ballotWithTopTwo hA hxy) = x := by
  unfold topOf
  exact (ballotWithTopTwo hA hxy).symm_apply_eq.mpr (ballotWithTopTwo_rank_zero hA hxy).symm

private lemma ballotWithTopTwo_prefers_second (hA : 2 ≤ Fintype.card A) {x y z : A}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    prefers (ballotWithTopTwo hA hxy) y z := by
  have h0 := ballotWithTopTwo_rank_zero hA hxy
  have h1 := ballotWithTopTwo_rank_one hA hxy
  have hzne0 : ballotWithTopTwo hA hxy z ≠ ⟨0, by omega⟩ := fun h =>
    hzx ((ballotWithTopTwo hA hxy).injective (h.trans h0.symm))
  have hzne1 : ballotWithTopTwo hA hxy z ≠ ⟨1, by omega⟩ := fun h =>
    hzy ((ballotWithTopTwo hA hxy).injective (h.trans h1.symm))
  have hz_ge2 : 2 ≤ (ballotWithTopTwo hA hxy z).val := by
    by_contra hlt
    have hv := (ballotWithTopTwo hA hxy z).val
    have : (ballotWithTopTwo hA hxy z).val = 0 ∨ (ballotWithTopTwo hA hxy z).val = 1 := by omega
    rcases this with h | h
    · exact hzne0 (Fin.ext h)
    · exact hzne1 (Fin.ext h)
  unfold prefers
  rw [h1]
  exact Fin.lt_def.mpr (by simp; omega)

/-- Construct a ballot with `x` at rank 0, `y` at rank 1, `z` at rank 2 (for `3 ≤ |A|`). -/
private noncomputable def ballotWithTopThree (hA : 3 ≤ Fintype.card A) {x y z : A}
    (hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z) : Ballot A :=
  let b₂ : Ballot A := ballotWithTopTwo (by omega) hxy
  b₂.trans (Equiv.swap (b₂ z) ⟨2, by omega⟩)

private lemma topOf_ballotWithTopThree (hA : 3 ≤ Fintype.card A) {x y z : A}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    topOf (by omega) (ballotWithTopThree hA hxy hxz hyz) = x := by
  unfold topOf ballotWithTopThree
  have hx0 := ballotWithTopTwo_rank_zero (by omega : 2 ≤ Fintype.card A) hxy
  have hz0 : ballotWithTopTwo (by omega) hxy z ≠ ⟨0, by omega⟩ := fun h =>
    hxz.symm ((ballotWithTopTwo (by omega) hxy).injective (h.trans hx0.symm))
  have h02 : (⟨0, by omega⟩ : Fin (Fintype.card A)) ≠ ⟨2, by omega⟩ := by
    intro h; simp [Fin.ext_iff] at h
  apply (Equiv.symm_apply_eq _).mpr
  symm
  simp [Equiv.trans_apply, hx0, Equiv.swap_apply_of_ne_of_ne hz0.symm h02]

private lemma ballotWithTopThree_prefers_second_third (hA : 3 ≤ Fintype.card A) {x y z : A}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    prefers (ballotWithTopThree hA hxy hxz hyz) y z := by
  unfold prefers ballotWithTopThree
  have hy1 := ballotWithTopTwo_rank_one (by omega : 2 ≤ Fintype.card A) hxy
  have hz1 : ballotWithTopTwo (by omega) hxy z ≠ ⟨1, by omega⟩ := fun h =>
    hyz.symm ((ballotWithTopTwo (by omega) hxy).injective (h.trans hy1.symm))
  have h12 : (⟨1, by omega⟩ : Fin (Fintype.card A)) ≠ ⟨2, by omega⟩ := by
    intro h; simp [Fin.ext_iff] at h
  simp only [Equiv.trans_apply, hy1, Equiv.swap_apply_of_ne_of_ne hz1.symm h12,
    Equiv.swap_apply_left]
  exact Fin.mk_lt_mk.mpr (by omega)

end BallotHelpers

section CoreLemmas

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

omit [Fintype V] in
/-- **Single-voter Maskin monotonicity**: if `f` is strategy-proof, `f P = x`, and voter `i`
changes to a ballot `b'` in which `x` does not drop below any alternative, then the outcome
remains `x`. -/
private lemma monotonicity_single {f : (V → Ballot A) → A} (hf : StrategyProof f)
    {P : V → Ballot A} {i : V} {b' : Ballot A}
    (hmono : ∀ y : A, prefers b' y (f P) → prefers (P i) y (f P)) :
    f (Function.update P i b') = f P := by
  by_contra hne
  have h1 : ¬ prefers (P i) (f (Function.update P i b')) (f P) := hf P i b'
  have h2 : ¬ prefers b' (f P) (f (Function.update P i b')) := by
    have := hf (Function.update P i b') i (P i)
    simpa [Function.update_idem, Function.update_eq_self] using this
  have h3 : prefers b' (f (Function.update P i b')) (f P) :=
    (prefers_or_of_ne b' hne).resolve_right h2
  exact h1 (hmono _ h3)

/-- **Multi-voter Maskin monotonicity**: if `f` is strategy-proof and `x = f P` does not drop
below any alternative in any voter's ballot from `P` to `P'`, then `f P' = f P`. -/
private lemma monotonicity {f : (V → Ballot A) → A} (hf : StrategyProof f)
    {P P' : V → Ballot A}
    (hmono : ∀ (i : V) (y : A), prefers (P' i) y (f P) → prefers (P i) y (f P)) :
    f P' = f P := by
  suffices ∀ (S : Finset V) (Q : V → Ballot A),
      (∀ i ∉ S, Q i = P i) →
      (∀ i ∈ S, Q i = P' i) →
      f Q = f P by
    exact this Finset.univ P' (fun i hi => absurd (Finset.mem_univ i) hi) (fun _ _ => rfl)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro Q hQ _
    have : Q = P := funext fun i => hQ i (Finset.notMem_empty i)
    rw [this]
  | @insert v S hv ih =>
    intro Q hQ_out hQ_in
    let Q₀ : V → Ballot A := Function.update Q v (P v)
    have hQ₀ : f Q₀ = f P := ih Q₀
      (fun i hi => by
        by_cases hiv : i = v
        · subst hiv; simp [Q₀]
        · simp [Q₀, Function.update_of_ne hiv, hQ_out i (by simp [hi, hiv])])
      (fun i hi => by
        have hiv : i ≠ v := fun h => hv (h ▸ hi)
        simp [Q₀, Function.update_of_ne hiv, hQ_in i (Finset.mem_insert_of_mem hi)])
    have hQ_eq : Q = Function.update Q₀ v (P' v) := by
      ext i
      by_cases hiv : i = v
      · subst hiv; simp [Q₀, hQ_in i (Finset.mem_insert_self i S)]
      · simp [Q₀, Function.update_of_ne hiv]
    rw [hQ_eq, ← hQ₀]
    refine monotonicity_single hf fun y hy => ?_
    rw [hQ₀] at hy ⊢
    simpa [Q₀] using hmono v y hy

/-- **Unanimity**: if `f` is surjective and strategy-proof, and every voter ranks `x` first,
then `f P = x`. -/
private lemma unanimity (hA : 0 < Fintype.card A) {f : (V → Ballot A) → A}
    (hsurj : Function.Surjective f) (hf : StrategyProof f)
    {P : V → Ballot A} {x : A} (htop : ∀ i : V, topOf hA (P i) = x) :
    f P = x := by
  obtain ⟨P₀, hP₀⟩ := hsurj x
  rw [← hP₀]
  refine monotonicity hf fun i y hy => ?_
  rw [hP₀, ← htop i] at hy
  exact absurd hy (not_prefers_topOf hA (P i) y)

end CoreLemmas

section TwoVoters

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **2-voter top-two Pareto property**: for a surjective, strategy-proof 2-voter rule, the
chosen alternative is always the top choice of one of the two voters. -/
private lemma two_voter_mem_top (hA : 3 ≤ Fintype.card A) {f : (Bool → Ballot A) → A}
    (hsurj : Function.Surjective f) (hf : StrategyProof f) (P : Bool → Ballot A) :
    f P = topOf (by omega) (P true) ∨ f P = topOf (by omega) (P false) := by
  have hApos : 0 < Fintype.card A := by omega
  have hA2 : 2 ≤ Fintype.card A := by omega
  set x := topOf hApos (P true)
  set y := topOf hApos (P false)
  by_cases hxy : x = y
  · left
    exact unanimity hApos hsurj hf fun b => by cases b <;> simp [x, y, hxy]
  · by_contra hnot
    push Not at hnot
    obtain ⟨hwx, hwy⟩ := hnot
    set w := f P
    -- Push w right below x in P true and right below y in P false; by monotonicity outcome stays w
    let bT : Ballot A := ballotWithTopTwo hA2 hwx.symm
    let bF : Ballot A := ballotWithTopTwo hA2 hwy.symm
    let Q : Bool → Ballot A := fun b => if b then bT else bF
    have hQ : f Q = w := by
      refine monotonicity hf fun i z hz => ?_
      cases i
      · -- false: only y is above w in bF, and y = topOf (P false) is above w in P false
        change prefers bF z w at hz
        have hzy : z = y := by
          by_contra hne
          have hzw : z ≠ w := fun h => prefers_irrefl bF w (h ▸ hz)
          exact prefers_asymm bF (ballotWithTopTwo_prefers_second hA2 hwy.symm hne hzw) hz
        subst hzy
        exact prefers_topOf hApos (P false) hwy
      · -- true: only x is above w in bT
        change prefers bT z w at hz
        have hzx : z = x := by
          by_contra hne
          have hzw : z ≠ w := fun h => prefers_irrefl bT w (h ▸ hz)
          exact prefers_asymm bT (ballotWithTopTwo_prefers_second hA2 hwx.symm hne hzw) hz
        subst hzx
        exact prefers_topOf hApos (P true) hwx
    -- Now consider bT' = (x, y, ...) and bF' = (y, x, ...)
    let bT' : Ballot A := ballotWithTopTwo hA2 hxy
    let bF' : Ballot A := ballotWithTopTwo hA2 (Ne.symm hxy)
    let Q_TF' : Bool → Ballot A := fun b => if b then bT' else bF
    let Q_FT' : Bool → Ballot A := fun b => if b then bT else bF'
    let Q' : Bool → Ballot A := fun b => if b then bT' else bF'
    -- Show f Q_TF' = y
    have hQ_TF' : f Q_TF' = y := by
      set u := f Q_TF'
      have hux : u ≠ x := by
        intro hux
        have hdev := hf Q true bT'
        have hupd : Function.update Q true bT' = Q_TF' := by
          ext b; cases b <;> rfl
        rw [hupd, hQ] at hdev
        have : prefers bT x w := by
          rw [← topOf_ballotWithTopTwo hA2 hwx.symm]
          exact prefers_topOf hApos bT (by rw [topOf_ballotWithTopTwo]; exact hwx)
        exact hdev (by simpa [Q, u, hux] using this)
      by_contra huy
      -- At Q_TF', voter true deviates to ballotWithTop y, getting y by unanimity
      let by_top : Ballot A := ballotWithTop hApos y
      have hunan : f (Function.update Q_TF' true by_top) = y := by
        refine unanimity hApos hsurj hf fun b => ?_
        cases b
        · simp [Q_TF', bF, topOf_ballotWithTopTwo]
        · simp [by_top, topOf_ballotWithTop]
      have hdev := hf Q_TF' true by_top
      rw [hunan] at hdev
      exact hdev (ballotWithTopTwo_prefers_second hA2 hxy hux huy)
    -- By monotonicity (y is top of bF'), f Q' = y
    have hQ'_y : f Q' = y := by
      have hupd : Q' = Function.update Q_TF' false bF' := by ext b; cases b <;> rfl
      rw [hupd, ← hQ_TF']
      refine monotonicity_single hf fun z hz => ?_
      rw [hQ_TF', ← topOf_ballotWithTopTwo hA2 (Ne.symm hxy)] at hz
      exact absurd hz (not_prefers_topOf hApos bF' z)
    -- Symmetrically, show f Q_FT' = x
    have hQ_FT' : f Q_FT' = x := by
      set u := f Q_FT'
      have huy : u ≠ y := by
        intro huy
        have hdev := hf Q false bF'
        have hupd : Function.update Q false bF' = Q_FT' := by
          ext b; cases b <;> rfl
        rw [hupd, hQ] at hdev
        have : prefers bF y w := by
          rw [← topOf_ballotWithTopTwo hA2 hwy.symm]
          exact prefers_topOf hApos bF (by rw [topOf_ballotWithTopTwo]; exact hwy)
        exact hdev (by simpa [Q, u, huy] using this)
      by_contra hux
      let bx_top : Ballot A := ballotWithTop hApos x
      have hunan : f (Function.update Q_FT' false bx_top) = x := by
        refine unanimity hApos hsurj hf fun b => ?_
        cases b
        · simp [bx_top, topOf_ballotWithTop]
        · simp [Q_FT', bT, topOf_ballotWithTopTwo]
      have hdev := hf Q_FT' false bx_top
      rw [hunan] at hdev
      exact hdev (ballotWithTopTwo_prefers_second hA2 (Ne.symm hxy) huy hux)
    -- By monotonicity (x is top of bT'), f Q' = x
    have hQ'_x : f Q' = x := by
      have hupd : Q' = Function.update Q_FT' true bT' := by ext b; cases b <;> rfl
      rw [hupd, ← hQ_FT']
      refine monotonicity_single hf fun z hz => ?_
      rw [hQ_FT', ← topOf_ballotWithTopTwo hA2 hxy] at hz
      exact absurd hz (not_prefers_topOf hApos bT' z)
    exact hxy (hQ'_x.symm.trans hQ'_y)

/-- **2-voter Gibbard–Satterthwaite theorem**: any surjective, strategy-proof social choice
function for 2 voters on at least 3 alternatives is dictatorial. -/
private lemma gibbard_satterthwaite_two (hA : 3 ≤ Fintype.card A) {f : (Bool → Ballot A) → A}
    (hsurj : Function.Surjective f) (hf : StrategyProof f) :
    Dictatorial f := by
  have hApos : 0 < Fintype.card A := by omega
  -- First: f P depends only on (topOf (P true), topOf (P false))
  have htop_only : ∀ P Q : Bool → Ballot A,
      topOf hApos (P true) = topOf hApos (Q true) →
      topOf hApos (P false) = topOf hApos (Q false) →
      f P = f Q := by
    intro P Q hT hF
    rcases two_voter_mem_top hA hsurj hf P with hPT | hPF
    · -- f P = topOf (P true) = topOf (Q true)
      let M : Bool → Ballot A := Function.update P true (Q true)
      have hM : f M = topOf hApos (Q true) := by
        have h1 : f M = f P := by
          refine monotonicity_single hf fun z hz => ?_
          rw [hPT, hT] at hz
          exact absurd hz (not_prefers_topOf hApos (Q true) z)
        rw [h1, hPT, hT]
      have hQ_eq : Q = Function.update M false (Q false) := by
        ext b; cases b <;> simp [M]
      rcases two_voter_mem_top hA hsurj hf Q with hQT | hQF
      · rw [hPT, hT, hQT]
      · by_cases heq : topOf hApos (Q true) = topOf hApos (Q false)
        · rw [hPT, hT, heq, hQF]
        · exfalso
          have hdev := hf M false (Q false)
          rw [← hQ_eq, hM, hQF] at hdev
          have hM_false : topOf hApos (M false) = topOf hApos (Q false) := by simp [M, hF]
          rw [← hM_false] at hdev
          exact hdev (prefers_topOf hApos (M false) (by rw [hM_false]; exact heq))
    · -- Symmetric: f P = topOf (P false) = topOf (Q false)
      let M : Bool → Ballot A := Function.update P false (Q false)
      have hM : f M = topOf hApos (Q false) := by
        have h1 : f M = f P := by
          refine monotonicity_single hf fun z hz => ?_
          rw [hPF, hF] at hz
          exact absurd hz (not_prefers_topOf hApos (Q false) z)
        rw [h1, hPF, hF]
      have hQ_eq : Q = Function.update M true (Q true) := by
        ext b; cases b <;> simp [M]
      rcases two_voter_mem_top hA hsurj hf Q with hQT | hQF
      · by_cases heq : topOf hApos (Q true) = topOf hApos (Q false)
        · rw [hPF, hF, ← heq, hQT]
        · exfalso
          have hdev := hf M true (Q true)
          rw [← hQ_eq, hM, hQT] at hdev
          have hM_true : topOf hApos (M true) = topOf hApos (Q true) := by simp [M, hT]
          rw [← hM_true] at hdev
          exact hdev (prefers_topOf hApos (M true) (by rw [hM_true]; exact Ne.symm heq))
      · rw [hPF, hF, hQF]
  -- Define g x y = f (ballotWithTop x, ballotWithTop y)
  let g : A → A → A := fun x y => f (fun b => if b then ballotWithTop hApos x else ballotWithTop hApos y)
  have hf_eq_g : ∀ P : Bool → Ballot A, f P = g (topOf hApos (P true)) (topOf hApos (P false)) := by
    intro P
    refine htop_only P _ ?_ ?_ <;> simp [topOf_ballotWithTop]
  have hg_mem : ∀ x y : A, g x y = x ∨ g x y = y := by
    intro x y
    have h := two_voter_mem_top hA hsurj hf (fun b => if b then ballotWithTop hApos x else ballotWithTop hApos y)
    simpa [g, topOf_ballotWithTop] using h
  -- Key step 1: if g x y = x and x ≠ y, then g x z = x for all z
  have hg_right : ∀ {x y : A}, x ≠ y → g x y = x → ∀ z : A, g x z = x := by
    intro x y hxy hgx z
    by_cases hzx : z = x
    · subst hzx; rcases hg_mem z z with h | h <;> exact h
    · by_cases hzy : z = y
      · subst hzy; exact hgx
      · rcases hg_mem x z with h | hgz
        · exact h
        · exfalso
          -- Consider Q with Q true = (x, ...), Q false = (y, z, x, ...)
          let bF : Ballot A := ballotWithTopThree hA (Ne.symm hzy) (Ne.symm hxy) hzx
          let Q : Bool → Ballot A := fun b => if b then ballotWithTop hApos x else bF
          have hQ : f Q = x := by
            rw [hf_eq_g Q]
            simpa [Q, bF, topOf_ballotWithTop, topOf_ballotWithTopThree] using hgx
          have hdev := hf Q false (ballotWithTop hApos z)
          have hupd : f (Function.update Q false (ballotWithTop hApos z)) = z := by
            rw [hf_eq_g]
            simpa [Q, topOf_ballotWithTop] using hgz
          rw [hQ, hupd] at hdev
          exact hdev (ballotWithTopThree_prefers_second_third hA (Ne.symm hzy) (Ne.symm hxy) hzx)
  -- Key step 2: if g x y = x and x ≠ y, then g z y = z for all z
  have hg_left : ∀ {x y : A}, x ≠ y → g x y = x → ∀ z : A, g z y = z := by
    intro x y hxy hgx z
    by_cases hzy : z = y
    · subst hzy; rcases hg_mem z z with h | h <;> exact h
    · by_cases hzx : z = x
      · subst hzx; exact hgx
      · rcases hg_mem z y with h | hgy
        · exact h
        · exfalso
          -- Consider Q with Q true = (z, x, y, ...), Q false = (y, ...)
          let bT : Ballot A := ballotWithTopThree hA hzx hzy hxy
          let Q : Bool → Ballot A := fun b => if b then bT else ballotWithTop hApos y
          have hQ : f Q = y := by
            rw [hf_eq_g Q]
            simpa [Q, bT, topOf_ballotWithTop, topOf_ballotWithTopThree] using hgy
          have hdev := hf Q true (ballotWithTop hApos x)
          have hupd : f (Function.update Q true (ballotWithTop hApos x)) = x := by
            rw [hf_eq_g]
            simpa [Q, topOf_ballotWithTop] using hgx
          rw [hQ, hupd] at hdev
          exact hdev (ballotWithTopThree_prefers_second_third hA hzx hzy hxy)
  by_cases hex : ∃ x y : A, x ≠ y ∧ g x y = x
  · obtain ⟨x, y, hxy, hgx⟩ := hex
    refine ⟨true, fun P a ha => ?_⟩
    have hg_all : ∀ u v : A, g u v = u := by
      intro u v
      by_cases huv : u = v
      · subst huv; rcases hg_mem u u with h | h <;> exact h
      · by_cases hux : u = x
        · subst hux; exact hg_right hxy hgx v
        · by_cases hvx : v = x
          · subst hvx
            -- Pick a third element w ∉ {v, u}
            have h3 : 2 < (Finset.univ : Finset A).card := by
              rw [Finset.card_univ]; omega
            have hne_pair : (Finset.univ \ ({v, u} : Finset A)).Nonempty := by
              rw [← Finset.ne_empty_iff_nonempty]
              intro hemp
              have hcard := Finset.card_sdiff_of_subset (Finset.subset_univ ({v, u} : Finset A))
              rw [hemp, Finset.card_empty, Finset.card_pair (Ne.symm hux)] at hcard
              omega
            obtain ⟨w, hw⟩ := hne_pair
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or] at hw
            have hgw : g v w = v := hg_right hxy hgx w
            have hguw : g u w = u := hg_left (Ne.symm hw.1) hgw u
            exact hg_right (Ne.symm hw.2) hguw v
          · exact hg_left (Ne.symm hvx) (hg_right hxy hgx v) u
    have hfP : f P = topOf hApos (P true) := by rw [hf_eq_g, hg_all]
    rw [hfP] at ha ⊢
    exact prefers_topOf hApos (P true) ha
  · push Not at hex
    refine ⟨false, fun P a ha => ?_⟩
    have hg_all : ∀ u v : A, g u v = v := by
      intro u v
      by_cases huv : u = v
      · subst huv; rcases hg_mem u u with h | h <;> exact h
      · exact (hg_mem u v).resolve_left (hex u v huv)
    have hfP : f P = topOf hApos (P false) := by rw [hf_eq_g, hg_all]
    rw [hfP] at ha ⊢
    exact prefers_topOf hApos (P false) ha

end TwoVoters

section InductionOnVoters

private lemma gibbard_satterthwaite_aux {A : Type*} [Fintype A] [DecidableEq A]
    (hA : 3 ≤ Fintype.card A) :
    ∀ n : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ f : (V → Ballot A) → A, Function.Surjective f → StrategyProof f → Dictatorial f
  | 0, V, _, _, hV, f, hsurj, _ => by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    -- Any two profiles V → Ballot A are equal, contradicting surjectivity onto ≥ 3 alternatives
    have h1 : 1 < Fintype.card A := by omega
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card h1
    obtain ⟨Pa, hPa⟩ := hsurj a
    obtain ⟨Pb, hPb⟩ := hsurj b
    have : Pa = Pb := funext fun v => IsEmpty.elim' inferInstance v
    exact absurd (hPa.symm.trans (by rw [this, hPb])) hab
  | 1, V, _, _, hV, f, hsurj, hf => by
    obtain ⟨d, hd⟩ := Fintype.card_eq_one_iff.mp hV
    refine ⟨d, fun P a ha => ?_⟩
    have hApos : 0 < Fintype.card A := by omega
    have hfP : f P = topOf hApos (P d) := unanimity hApos hsurj hf fun i => by rw [hd i]
    rw [hfP] at ha ⊢
    exact prefers_topOf hApos (P d) ha
  | n + 2, V, _, _, hV, f, hsurj, hf => by
    have hApos : 0 < Fintype.card A := by omega
    by_cases hn0 : n = 0
    · -- Exactly 2 voters: transport to Bool and apply gibbard_satterthwaite_two
      subst hn0
      let e : Bool ≃ V := (Fintype.equivOfCardEq (by simp [hV]))
      let g : (Bool → Ballot A) → A := fun P => f (P ∘ e.symm)
      have hg_surj : Function.Surjective g := by
        intro a
        obtain ⟨P, hP⟩ := hsurj a
        refine ⟨P ∘ e, ?_⟩
        simpa [g, Function.comp_def] using hP
      have hg_sp : StrategyProof g := by
        intro P b b'
        have hupd : (Function.update P b b') ∘ e.symm = Function.update (P ∘ e.symm) (e b) b' := by
          ext v
          by_cases hv : v = e b
          · subst hv; simp
          · have hne : e.symm v ≠ b := fun h => hv (by rw [← h, e.apply_symm_apply])
            simp [Function.update_of_ne hv, Function.update_of_ne hne]
        have hdev := hf (P ∘ e.symm) (e b) b'
        simpa [g, hupd] using hdev
      obtain ⟨b, hb⟩ := gibbard_satterthwaite_two hA hg_surj hg_sp
      refine ⟨e b, fun P a ha => ?_⟩
      have := hb (P ∘ e) a (by simpa [g, Function.comp_def] using ha)
      simpa [g, Function.comp_def] using this
    · -- At least 3 voters: pick two distinct voters v₁ ≠ v₂ and merge them
      have hV2 : 1 < Fintype.card V := by omega
      obtain ⟨v₁, v₂, hne12⟩ := Fintype.exists_pair_of_one_lt_card hV2
      let V' := {v : V // v ≠ v₂}
      have hcardV' : Fintype.card V' = n + 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hV]
        omega
      let lift : (V' → Ballot A) → (V → Ballot A) := fun P' v =>
        if hv : v = v₂ then P' ⟨v₁, hne12⟩ else P' ⟨v, hv⟩
      let f' : (V' → Ballot A) → A := fun P' => f (lift P')
      have hf'_surj : Function.Surjective f' := by
        intro a
        refine ⟨fun _ => ballotWithTop hApos a, ?_⟩
        refine unanimity hApos hsurj hf fun v => ?_
        dsimp [lift]
        split_ifs <;> exact topOf_ballotWithTop hApos a
      have hf'_sp : StrategyProof f' := by
        intro P' w b'
        by_cases hw : w = ⟨v₁, hne12⟩
        · subst hw
          -- Changing v₁ in P' changes both v₁ and v₂ in lift P' from b := P' ⟨v₁, hne12⟩ to b'
          let P := lift P'
          let b := P' ⟨v₁, hne12⟩
          let P₁ := Function.update P v₁ b'
          let P₂ := Function.update P₁ v₂ b'
          have hP₂ : P₂ = lift (Function.update P' ⟨v₁, hne12⟩ b') := by
            ext v
            by_cases hv2 : v = v₂
            · subst hv2; simp [P₂, lift]
            · by_cases hv1 : v = v₁
              · subst hv1; simp [P₂, P₁, lift, hne12]
              · have hw_ne : (⟨v, hv2⟩ : V') ≠ ⟨v₁, hne12⟩ := fun h =>
                  hv1 (congrArg Subtype.val h)
                simp [P₂, P₁, P, lift, hv2, hv1, Function.update_of_ne hw_ne]
          have hstep1 : ¬ prefers b (f P₁) (f P) := by
            have := hf P v₁ b'
            simpa [P, b, lift, hne12] using this
          have hstep2 : ¬ prefers b (f P₂) (f P₁) := by
            have := hf P₁ v₂ b'
            simpa [P₁, P, b, lift, Function.update_of_ne (Ne.symm hne12)] using this
          intro hpref
          change prefers b (f (lift (Function.update P' ⟨v₁, hne12⟩ b'))) (f P) at hpref
          rw [← hP₂] at hpref
          by_cases h1 : f P₁ = f P
          · exact hstep2 (h1 ▸ hpref)
          · have hlt : prefers b (f P) (f P₁) := (prefers_or_of_ne b h1).resolve_left hstep1
            exact hstep2 (prefers_trans b hpref hlt)
        · have hw1 : w.1 ≠ v₁ := fun h => hw (Subtype.ext h)
          have hupd : lift (Function.update P' w b') = Function.update (lift P') w.1 b' := by
            ext v
            by_cases hv2 : v = v₂
            · subst hv2
              have hne_wv2 : v ≠ w.1 := w.2.symm
              simp [lift, Function.update_of_ne hne_wv2, Function.update_of_ne (Ne.symm hw)]
            · by_cases hvw : v = w.1
              · subst hvw; simp [lift, hv2]
              · have hne' : (⟨v, hv2⟩ : V') ≠ w := fun h => hvw (congrArg Subtype.val h)
                simp [lift, hv2, Function.update_of_ne hvw, Function.update_of_ne hne']
          have hdev := hf (lift P') w.1 b'
          simpa [f', hupd, lift, w.2] using hdev
      -- Apply IH to f' on V' (n + 1 voters)
      obtain ⟨d', hd'⟩ := gibbard_satterthwaite_aux hA (n + 1) V' hcardV' f' hf'_surj hf'_sp
      have hd'_top : ∀ P' : V' → Ballot A, f' P' = topOf hApos (P' d') := fun P' =>
        ((topOf_eq_iff hApos (P' d') (f' P')).mpr (hd' P')).symm
      by_cases hd1 : d' = ⟨v₁, hne12⟩
      · -- Case B: merged voter {v₁, v₂} is dictator for f'
        subst hd1
        -- For every profile P, fix voters outside {v₁, v₂} to P, getting a 2-voter rule g_P
        let mkProf (P : V → Ballot A) (q : Bool → Ballot A) : V → Ballot A := fun v =>
          if v = v₁ then q true else if v = v₂ then q false else P v
        have hg_dict : ∀ P : V → Ballot A,
            ∃ s : Bool, ∀ q : Bool → Ballot A, f (mkProf P q) = topOf hApos (q s) := by
          intro P
          let g : (Bool → Ballot A) → A := fun q => f (mkProf P q)
          have hg_surj : Function.Surjective g := by
            intro a
            refine ⟨fun _ => ballotWithTop hApos a, ?_⟩
            let P' : V' → Ballot A := fun w =>
              if w.1 = v₁ then ballotWithTop hApos a else P w.1
            have heq : mkProf P (fun _ => ballotWithTop hApos a) = lift P' := by
              ext v
              by_cases hv1 : v = v₁
              · subst hv1; simp [mkProf, lift, P', hne12]
              · by_cases hv2 : v = v₂
                · subst hv2; simp [mkProf, lift, P', Ne.symm hne12]
                · simp [mkProf, lift, P', hv1, hv2]
            change f (mkProf P (fun _ => ballotWithTop hApos a)) = a
            rw [heq]
            have h := hd'_top P'
            simpa [f', P', topOf_ballotWithTop] using h
          have hg_sp : StrategyProof g := by
            intro q b b'
            cases b
            · have hupd : mkProf P (Function.update q false b') =
                  Function.update (mkProf P q) v₂ b' := by
                ext v
                by_cases hv1 : v = v₁
                · subst hv1; simp [mkProf, hne12]
                · by_cases hv2 : v = v₂
                  · subst hv2; simp [mkProf, hv1]
                  · simp [mkProf, hv1, hv2]
              have hdev := hf (mkProf P q) v₂ b'
              rw [← hupd] at hdev
              simpa [g, mkProf, Ne.symm hne12] using hdev
            · have hupd : mkProf P (Function.update q true b') =
                  Function.update (mkProf P q) v₁ b' := by
                ext v
                by_cases hv1 : v = v₁
                · subst hv1; simp [mkProf]
                · by_cases hv2 : v = v₂
                  · subst hv2; simp [mkProf, hv1]
                  · simp [mkProf, hv1, hv2]
              have hdev := hf (mkProf P q) v₁ b'
              rw [← hupd] at hdev
              simpa [g, mkProf] using hdev
          obtain ⟨s, hs⟩ := gibbard_satterthwaite_two hA hg_surj hg_sp
          exact ⟨s, fun q => ((topOf_eq_iff hApos (q s) (g q)).mpr (hs q)).symm⟩
        -- Choose dictator s(P) ∈ Bool for each P; show s(P) is independent of P!
        let sOf (P : V → Ballot A) : Bool := (hg_dict P).choose
        have hsOf : ∀ P q, f (mkProf P q) = topOf hApos (q (sOf P)) :=
          fun P => (hg_dict P).choose_spec
        -- Changing one voter w ∉ {v₁, v₂} cannot change sOf P
        have hsOf_step : ∀ (P : V → Ballot A) (w : V) (b' : Ballot A),
            sOf (Function.update P w b') = sOf P := by
          intro P w b'
          by_cases hw1 : w = v₁
          · have hsame : ∀ q, mkProf (Function.update P w b') q = mkProf P q := fun q => by
              ext v; by_cases h1 : v = v₁ <;> by_cases h2 : v = v₂ <;>
                simp [mkProf, hw1, h1, h2]
            by_contra hne
            have h1 : 1 < Fintype.card A := by omega
            obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card h1
            let q : Bool → Ballot A := fun b => if b then ballotWithTop hApos x else ballotWithTop hApos y
            have heq := congrArg f (hsame q)
            rw [hsOf, hsOf] at heq
            cases hs1 : sOf (Function.update P w b') <;> cases hs2 : sOf P
            · exact hne (hs1.trans hs2.symm)
            · simp [hs1, hs2, q, topOf_ballotWithTop] at heq; exact hxy heq.symm
            · simp [hs1, hs2, q, topOf_ballotWithTop] at heq; exact hxy heq
            · exact hne (hs1.trans hs2.symm)
          · by_cases hw2 : w = v₂
            · have hsame : ∀ q, mkProf (Function.update P w b') q = mkProf P q := fun q => by
                ext v; by_cases h1 : v = v₁ <;> by_cases h2 : v = v₂ <;>
                  simp [mkProf, hw2, h1, h2]
              by_contra hne
              have h1 : 1 < Fintype.card A := by omega
              obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card h1
              let q : Bool → Ballot A := fun b => if b then ballotWithTop hApos x else ballotWithTop hApos y
              have heq := congrArg f (hsame q)
              rw [hsOf, hsOf] at heq
              cases hs1 : sOf (Function.update P w b') <;> cases hs2 : sOf P
              · exact hne (hs1.trans hs2.symm)
              · simp [hs1, hs2, q, topOf_ballotWithTop] at heq; exact hxy heq.symm
              · simp [hs1, hs2, q, topOf_ballotWithTop] at heq; exact hxy heq
              · exact hne (hs1.trans hs2.symm)
            · -- w ∉ {v₁, v₂}: if sOf flips, voter w can manipulate!
              by_contra hne
              let x := topOf hApos (P w)
              have h1 : 1 < Fintype.card A := by omega
              obtain ⟨y, hyx⟩ : ∃ y : A, y ≠ x := by
                obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card h1
                by_cases hax : a = x
                · exact ⟨b, hax ▸ hab.symm⟩
                · exact ⟨a, hax⟩
              -- Set q so sOf P gets y and sOf (update P w b') gets x
              let q : Bool → Ballot A := fun b =>
                if b = sOf P then ballotWithTop hApos y else ballotWithTop hApos x
              have hP_val : f (mkProf P q) = y := by
                rw [hsOf]; simp [q, topOf_ballotWithTop]
              have hP'_val : f (mkProf (Function.update P w b') q) = x := by
                rw [hsOf]; simp [q, hne, topOf_ballotWithTop]
              have hupd : mkProf (Function.update P w b') q = Function.update (mkProf P q) w b' := by
                ext v
                by_cases hv1 : v = v₁
                · subst hv1; simp [mkProf, Ne.symm hw1]
                · by_cases hv2 : v = v₂
                  · subst hv2; simp [mkProf, hv1, Ne.symm hw2]
                  · by_cases hvw : v = w
                    · subst hvw; simp [mkProf, hv1, hv2]
                    · simp [mkProf, hv1, hv2, Function.update_of_ne hvw]
              have hdev := hf (mkProf P q) w b'
              rw [← hupd, hP_val, hP'_val] at hdev
              have hw_eq : mkProf P q w = P w := by simp [mkProf, hw1, hw2]
              rw [hw_eq] at hdev
              exact hdev (prefers_topOf hApos (P w) hyx)
        -- By induction on Finset V, sOf P is constant across all P!
        have hsOf_const : ∀ P Q : V → Ballot A, sOf P = sOf Q := by
          intro P Q
          suffices ∀ (S : Finset V) (R : V → Ballot A),
              (∀ v ∉ S, R v = P v) → (∀ v ∈ S, R v = Q v) → sOf R = sOf P by
            exact (this Finset.univ Q (fun v hv => absurd (Finset.mem_univ v) hv)
              (fun _ _ => rfl)).symm
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro R hR _
            have : R = P := funext fun v => hR v (Finset.notMem_empty v)
            rw [this]
          | @insert w S hw ih =>
            intro R hR_out hR_in
            let R₀ := Function.update R w (P w)
            have hR₀ : sOf R₀ = sOf P := ih R₀
              (fun v hv => by
                by_cases hvw : v = w
                · subst hvw; simp [R₀]
                · simp [R₀, Function.update_of_ne hvw, hR_out v (by simp [hv, hvw])])
              (fun v hv => by
                have hvw : v ≠ w := fun h => hw (h ▸ hv)
                simp [R₀, Function.update_of_ne hvw, hR_in v (Finset.mem_insert_of_mem hv)])
            have hR_eq : R = Function.update R₀ w (Q w) := by
              ext v
              by_cases hvw : v = w
              · subst hvw; simp [R₀, hR_in v (Finset.mem_insert_self v S)]
              · simp [R₀, Function.update_of_ne hvw]
            rw [hR_eq, hsOf_step, hR₀]
        -- Pick any default profile P₀; the global dictator is v₁ if sOf P₀ = true else v₂
        let P₀ : V → Ballot A := fun _ => Fintype.equivFin A
        refine ⟨if sOf P₀ then v₁ else v₂, fun P a ha => ?_⟩
        have hmk : P = mkProf P (fun b => if b then P v₁ else P v₂) := by
          ext v
          by_cases h1 : v = v₁
          · subst h1; simp [mkProf]
          · by_cases h2 : v = v₂
            · subst h2; simp [mkProf, h1]
            · simp [mkProf, h1, h2]
        have hfP : f P = topOf hApos (P (if sOf P₀ then v₁ else v₂)) := by
          conv_lhs => rw [hmk]
          rw [hsOf P (fun b => if b then P v₁ else P v₂), hsOf_const P P₀]
          cases sOf P₀ <;> rfl
        rw [hfP] at ha ⊢
        exact prefers_topOf hApos _ ha
      · -- Case A: d' ≠ ⟨v₁, hne12⟩, so d := d'.1 ∉ {v₁, v₂} is a dictator for f!
        have hd1' : d'.1 ≠ v₁ := fun h => hd1 (Subtype.ext h)
        have hd2' : d'.1 ≠ v₂ := d'.2
        refine ⟨d'.1, fun P a ha => ?_⟩
        have hfP : f P = topOf hApos (P d'.1) := by
          by_contra hne
          set b := f P
          let bTop : Ballot A := ballotWithTop hApos b
          let Q₁ := Function.update P v₁ bTop
          let Q₂ := Function.update Q₁ v₂ bTop
          have hQ₁ : f Q₁ = b := by
            refine monotonicity_single hf fun z hz => ?_
            change prefers bTop z b at hz
            rw [← topOf_ballotWithTop hApos b] at hz
            exact absurd hz (not_prefers_topOf hApos bTop z)
          have hQ₂ : f Q₂ = b := by
            rw [← hQ₁]
            refine monotonicity_single hf fun z hz => ?_
            rw [hQ₁, ← topOf_ballotWithTop hApos b] at hz
            exact absurd hz (not_prefers_topOf hApos bTop z)
          -- Q₂ has Q₂ v₁ = bTop = Q₂ v₂, so Q₂ = lift Q' for Q' w = Q₂ w.1
          let Q' : V' → Ballot A := fun w => Q₂ w.1
          have hQ₂_eq : Q₂ = lift Q' := by
            ext v
            by_cases hv2 : v = v₂
            · subst hv2; simp [Q₂, Q₁, Q', lift, hne12]
            · simp [Q', lift, hv2]
          have hdict : f Q₂ = topOf hApos (P d'.1) := by
            rw [hQ₂_eq]
            have h := hd'_top Q'
            have hQd : Q' d' = P d'.1 := by
              simp [Q', Q₂, Q₁, Function.update_of_ne hd2', Function.update_of_ne hd1']
            simpa [f', hQd] using h
          exact hne (hQ₂.symm.trans hdict)
        rw [hfP] at ha ⊢
        exact prefers_topOf hApos (P d'.1) ha

end InductionOnVoters

end GibbardSatterthwaite

public section

namespace GibbardSatterthwaite

/-- **The Gibbard–Satterthwaite theorem**: for any finite set of voters `V` and any finite set
of at least `3` alternatives `A`, every surjective and strategy-proof social choice function
`f : (V → Ballot A) → A` is dictatorial. -/
theorem gibbard_satterthwaite {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (hA : 3 ≤ Fintype.card A) {f : (V → Ballot A) → A}
    (hsurj : Function.Surjective f) (hf : StrategyProof f) :
    Dictatorial f :=
  gibbard_satterthwaite_aux hA (Fintype.card V) V rfl f hsurj hf

end GibbardSatterthwaite

end
