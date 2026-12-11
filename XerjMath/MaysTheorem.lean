/-
May's theorem (1952): a social decision function on two alternatives (with abstention/ties)
is anonymous, neutral, and positively responsive if and only if it is simple majority rule.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card

public section

namespace MaysTheorem

/-- A ballot in a two-alternative election: vote against (`neg`, `-1`), abstain/tie (`zero`, `0`),
or vote in favor (`pos`, `+1`). -/
inductive Vote : Type
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

/-- Integer value of a vote in `{-1, 0, 1}`. -/
def Vote.toInt : Vote → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

/-- Negation (swapping the two alternatives) on `Vote`. -/
instance : Neg Vote where
  neg
    | .neg => .pos
    | .zero => .zero
    | .pos => .neg

/-- Linear order on `Vote`: `neg < zero < pos`, matching `Vote.toInt`. -/
instance : LinearOrder Vote where
  le a b := a.toInt ≤ b.toInt
  lt a b := a.toInt < b.toInt
  le_refl a := le_refl a.toInt
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  le_antisymm a b h1 h2 := by
    cases a <;> cases b <;> simp [Vote.toInt] at h1 h2 ⊢
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_total a b := le_total a.toInt b.toInt
  toDecidableLE a b := inferInstanceAs (Decidable (a.toInt ≤ b.toInt))

/-- **Anonymity**: permuting the voters does not change the social outcome. -/
def Anonymous {V : Type*} (f : (V → Vote) → Vote) : Prop :=
  ∀ (σ : Equiv.Perm V) (p : V → Vote), f (p ∘ σ) = f p

/-- **Neutrality**: reversing every voter's preference reverses the social outcome. -/
def Neutral {V : Type*} (f : (V → Vote) → Vote) : Prop :=
  ∀ p : V → Vote, f (fun i => -(p i)) = -(f p)

/-- **Positive responsiveness**: if `p ≤ q` pointwise with `p ≠ q`, and `f p` is `zero` or `pos`,
then `f q = pos`. -/
def PositivelyResponsive {V : Type*} (f : (V → Vote) → Vote) : Prop :=
  ∀ p q : V → Vote, p ≤ q → p ≠ q → (f p = .zero ∨ f p = .pos) → f q = .pos

/-- **Simple majority rule**: returns `pos` if `∑ i, (p i).toInt > 0`, `neg` if `< 0`,
and `zero` if `= 0`. -/
def majorityRule {V : Type*} [Fintype V] (p : V → Vote) : Vote :=
  let s : ℤ := ∑ i : V, (p i).toInt
  if 0 < s then .pos else if s < 0 then .neg else .zero

end MaysTheorem

end

namespace MaysTheorem

private lemma Vote.toInt_neg (v : Vote) : (-v).toInt = -v.toInt := by
  cases v <;> rfl

private lemma Vote.neg_eq_self_iff (v : Vote) : -v = v ↔ v = .zero := by
  cases v <;> simp [Neg.neg]

private lemma Vote.neg_eq_pos_iff (v : Vote) : -v = .pos ↔ v = .neg := by
  cases v <;> simp [Neg.neg]

private lemma Vote.toInt_le_toInt_iff {a b : Vote} : a.toInt ≤ b.toInt ↔ a ≤ b :=
  Iff.rfl

private lemma Vote.toInt_lt_toInt_iff {a b : Vote} : a.toInt < b.toInt ↔ a < b :=
  Iff.rfl

private lemma Vote.toInt_injective : Function.Injective Vote.toInt := by
  intro a b h
  cases a <;> cases b <;> simp [Vote.toInt] at h ⊢

section MajorityProperties

variable {V : Type*} [Fintype V]

private lemma majorityRule_anonymous : Anonymous (majorityRule (V := V)) := by
  intro σ p
  unfold majorityRule
  have hsum : (∑ i : V, (p (σ i)).toInt) = ∑ i : V, (p i).toInt :=
    Equiv.sum_comp σ (fun i => (p i).toInt)
  simp [hsum]

private lemma majorityRule_neutral : Neutral (majorityRule (V := V)) := by
  intro p
  unfold majorityRule
  have hsum : (∑ i : V, (-p i).toInt) = -(∑ i : V, (p i).toInt) := by
    simp_rw [Vote.toInt_neg, Finset.sum_neg_distrib]
  rw [hsum]
  set s : ℤ := ∑ i : V, (p i).toInt
  by_cases hpos : 0 < s
  · have h1 : ¬ 0 < -s := by omega
    have h2 : -s < 0 := by omega
    simp only [hpos, h1, h2, ↓reduceIte]; rfl
  · by_cases hneg : s < 0
    · have h1 : 0 < -s := by omega
      simp only [hpos, hneg, h1, ↓reduceIte]; rfl
    · have h0 : s = 0 := by omega
      simp only [h0, neg_zero, lt_irrefl, ↓reduceIte]; rfl

private lemma majorityRule_positivelyResponsive :
    PositivelyResponsive (majorityRule (V := V)) := by
  intro p q hle hne hfp
  unfold majorityRule at hfp ⊢
  have hsum_nonneg : 0 ≤ ∑ i : V, (p i).toInt := by
    by_contra hlt
    push Not at hlt
    have hnotpos : ¬ 0 < ∑ i : V, (p i).toInt := by omega
    simp [hnotpos, hlt] at hfp
  have hex : ∃ i ∈ (Finset.univ : Finset V), (p i).toInt < (q i).toInt := by
    by_contra hall
    push Not at hall
    apply hne
    funext i
    have h1 : (p i).toInt ≤ (q i).toInt := hle i
    have h2 : (q i).toInt ≤ (p i).toInt := hall i (Finset.mem_univ i)
    exact Vote.toInt_injective (le_antisymm h1 h2)
  have hsum_lt : (∑ i : V, (p i).toInt) < ∑ i : V, (q i).toInt :=
    Finset.sum_lt_sum (fun i _ => hle i) hex
  have hq_pos : 0 < ∑ i : V, (q i).toInt := by omega
  simp [hq_pos]

end MajorityProperties

section Converse

variable {V : Type*} [Fintype V] [DecidableEq V]

private def posSet (p : V → Vote) : Finset V :=
  Finset.univ.filter (fun i => p i = .pos)

private def negSet (p : V → Vote) : Finset V :=
  Finset.univ.filter (fun i => p i = .neg)

private def zeroSet (p : V → Vote) : Finset V :=
  Finset.univ.filter (fun i => p i = .zero)

private lemma card_partition (p : V → Vote) :
    (posSet p).card + (negSet p).card + (zeroSet p).card = Fintype.card V := by
  have hdisj1 : Disjoint (posSet p) (negSet p) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [posSet, negSet, Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact Vote.noConfusion h2.2
  have hdisj2 : Disjoint (posSet p ∪ negSet p) (zeroSet p) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_union, posSet, negSet, zeroSet, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1
    · rw [h1.2] at h2; exact Vote.noConfusion h2.2
    · rw [h1.2] at h2; exact Vote.noConfusion h2.2
  have hunion : posSet p ∪ negSet p ∪ zeroSet p = Finset.univ := by
    ext i
    simp only [Finset.mem_union, posSet, negSet, zeroSet, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    cases p i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion,
    Finset.card_univ]

omit [DecidableEq V] in
private lemma sum_toInt_eq_sub (p : V → Vote) :
    (∑ i : V, (p i).toInt) = ((posSet p).card : ℤ) - ((negSet p).card : ℤ) := by
  have h1 : ∀ i : V, (p i).toInt =
      (if p i = .pos then (1 : ℤ) else 0) - (if p i = .neg then (1 : ℤ) else 0) := by
    intro i
    cases p i <;> rfl
  calc
    (∑ i : V, (p i).toInt)
      = ∑ i : V, ((if p i = .pos then (1 : ℤ) else 0) - (if p i = .neg then (1 : ℤ) else 0)) := by
        simp_rw [h1]
    _ = (∑ i : V, if p i = .pos then (1 : ℤ) else 0) -
        (∑ i : V, if p i = .neg then (1 : ℤ) else 0) := Finset.sum_sub_distrib _ _
    _ = ((posSet p).card : ℤ) - ((negSet p).card : ℤ) := by
        simp [posSet, negSet, ← Finset.sum_filter]

/-- Anonymity implies `f p` depends only on the counts of `pos` and `neg` votes. -/
private lemma eq_of_same_counts {f : (V → Vote) → Vote} (hanon : Anonymous f)
    {p q : V → Vote}
    (hpos : (posSet p).card = (posSet q).card)
    (hneg : (negSet p).card = (negSet q).card) :
    f p = f q := by
  have hzero : (zeroSet p).card = (zeroSet q).card := by
    have hp := card_partition p
    have hq := card_partition q
    omega
  have hcPos : Fintype.card {i : V // q i = .pos} = Fintype.card {i : V // p i = .pos} := by
    simpa [posSet, Fintype.card_subtype] using hpos.symm
  have hcNeg : Fintype.card {i : V // q i = .neg} = Fintype.card {i : V // p i = .neg} := by
    simpa [negSet, Fintype.card_subtype] using hneg.symm
  have hcZero : Fintype.card {i : V // q i = .zero} = Fintype.card {i : V // p i = .zero} := by
    simpa [zeroSet, Fintype.card_subtype] using hzero.symm
  let ePos : {i : V // q i = .pos} ≃ {i : V // p i = .pos} := Fintype.equivOfCardEq hcPos
  let eNeg : {i : V // q i = .neg} ≃ {i : V // p i = .neg} := Fintype.equivOfCardEq hcNeg
  let eZero : {i : V // q i = .zero} ≃ {i : V // p i = .zero} := Fintype.equivOfCardEq hcZero
  let toFun (i : V) : V :=
    if h1 : q i = .pos then (ePos ⟨i, h1⟩).1
    else if h2 : q i = .neg then (eNeg ⟨i, h2⟩).1
    else (eZero ⟨i, by cases hq : q i <;> simp_all⟩).1
  let invFun (j : V) : V :=
    if h1 : p j = .pos then (ePos.symm ⟨j, h1⟩).1
    else if h2 : p j = .neg then (eNeg.symm ⟨j, h2⟩).1
    else (eZero.symm ⟨j, by cases hp : p j <;> simp_all⟩).1
  have hto_spec : ∀ i : V, p (toFun i) = q i := by
    intro i
    dsimp only [toFun]
    split_ifs with h1 h2
    · exact (ePos ⟨i, h1⟩).2.trans h1.symm
    · exact (eNeg ⟨i, h2⟩).2.trans h2.symm
    · have h3 : q i = .zero := by cases hq : q i <;> simp_all
      exact (eZero ⟨i, h3⟩).2.trans h3.symm
  have hleft : Function.LeftInverse invFun toFun := by
    intro i
    by_cases h1 : q i = .pos
    · have hto : toFun i = (ePos ⟨i, h1⟩).1 := by simp [toFun, h1]
      have hp : p (ePos ⟨i, h1⟩).1 = .pos := (ePos ⟨i, h1⟩).2
      rw [hto]; simp only [invFun, hp, ↓reduceDIte]
      exact congrArg Subtype.val (ePos.symm_apply_apply ⟨i, h1⟩)
    · by_cases h2 : q i = .neg
      · have hto : toFun i = (eNeg ⟨i, h2⟩).1 := by simp [toFun, h2]
        have hp : p (eNeg ⟨i, h2⟩).1 = .neg := (eNeg ⟨i, h2⟩).2
        rw [hto]; simp only [invFun, hp, ↓reduceDIte]
        exact congrArg Subtype.val (eNeg.symm_apply_apply ⟨i, h2⟩)
      · have h3 : q i = .zero := by cases hq : q i <;> simp_all
        have hto : toFun i = (eZero ⟨i, h3⟩).1 := by simp [toFun, h1, h2]
        have hp : p (eZero ⟨i, h3⟩).1 = .zero := (eZero ⟨i, h3⟩).2
        have hp1 : p (eZero ⟨i, h3⟩).1 ≠ .pos := by rw [hp]; decide
        have hp2 : p (eZero ⟨i, h3⟩).1 ≠ .neg := by rw [hp]; decide
        rw [hto]; simp only [invFun, hp1, hp2, ↓reduceDIte]
        exact congrArg Subtype.val (eZero.symm_apply_apply ⟨i, h3⟩)
  have hright : Function.RightInverse invFun toFun := by
    intro j
    by_cases h1 : p j = .pos
    · have hinv : invFun j = (ePos.symm ⟨j, h1⟩).1 := by simp [invFun, h1]
      have hq : q (ePos.symm ⟨j, h1⟩).1 = .pos := (ePos.symm ⟨j, h1⟩).2
      rw [hinv]; simp only [toFun, hq, ↓reduceDIte]
      exact congrArg Subtype.val (ePos.apply_symm_apply ⟨j, h1⟩)
    · by_cases h2 : p j = .neg
      · have hinv : invFun j = (eNeg.symm ⟨j, h2⟩).1 := by simp [invFun, h2]
        have hq : q (eNeg.symm ⟨j, h2⟩).1 = .neg := (eNeg.symm ⟨j, h2⟩).2
        rw [hinv]; simp only [toFun, hq, ↓reduceDIte]
        exact congrArg Subtype.val (eNeg.apply_symm_apply ⟨j, h2⟩)
      · have h3 : p j = .zero := by cases hp : p j <;> simp_all
        have hinv : invFun j = (eZero.symm ⟨j, h3⟩).1 := by simp [invFun, h1, h2]
        have hq : q (eZero.symm ⟨j, h3⟩).1 = .zero := (eZero.symm ⟨j, h3⟩).2
        have hq1 : q (eZero.symm ⟨j, h3⟩).1 ≠ .pos := by rw [hq]; decide
        have hq2 : q (eZero.symm ⟨j, h3⟩).1 ≠ .neg := by rw [hq]; decide
        rw [hinv]; simp only [toFun, hq1, hq2, ↓reduceDIte]
        exact congrArg Subtype.val (eZero.apply_symm_apply ⟨j, h3⟩)
  let σ : Equiv.Perm V := ⟨toFun, invFun, hleft, hright⟩
  have hcomp : p ∘ σ = q := funext hto_spec
  rw [← hcomp, hanon σ p]

omit [DecidableEq V] in
private lemma posSet_neg (p : V → Vote) : posSet (fun i => -(p i)) = negSet p := by
  ext i
  simp [posSet, negSet, Vote.neg_eq_pos_iff]

omit [DecidableEq V] in
private lemma negSet_neg (p : V → Vote) : negSet (fun i => -(p i)) = posSet p := by
  ext i
  simp only [negSet, posSet, Finset.mem_filter, Finset.mem_univ, true_and]
  cases p i <;> simp [Neg.neg]

private lemma eq_zero_of_tie {f : (V → Vote) → Vote}
    (hanon : Anonymous f) (hneut : Neutral f)
    {p : V → Vote} (htie : (posSet p).card = (negSet p).card) :
    f p = .zero := by
  have heq : f (fun i => -(p i)) = f p := by
    apply eq_of_same_counts hanon
    · rw [posSet_neg]; exact htie.symm
    · rw [negSet_neg]; exact htie
  rw [hneut p] at heq
  exact (Vote.neg_eq_self_iff (f p)).mp heq

private lemma eq_pos_of_pos_gt_neg {f : (V → Vote) → Vote}
    (hanon : Anonymous f) (hneut : Neutral f) (hpr : PositivelyResponsive f)
    {p : V → Vote} (hlt : (negSet p).card < (posSet p).card) :
    f p = .pos := by
  have hd_le : (posSet p).card - (negSet p).card ≤ (posSet p).card := Nat.sub_le _ _
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hd_le
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let q : V → Vote := fun i => if i ∈ S then .zero else p i
  have hq_pos : posSet q = posSet p \ S := by
    ext i
    simp only [posSet, q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi]
  have hq_neg : negSet q = negSet p := by
    ext i
    simp only [negSet, q, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S
    · have hp : p i = .pos := (Finset.mem_filter.mp (hS_sub hi)).2
      simp [hi, hp]
    · simp [hi]
  have hq_tie : (posSet q).card = (negSet q).card := by
    rw [hq_pos, hq_neg, Finset.card_sdiff_of_subset hS_sub, hS_card]
    omega
  have hfq : f q = .zero := eq_zero_of_tie hanon hneut hq_tie
  have hle : q ≤ p := by
    intro i
    dsimp only [q]
    by_cases hi : i ∈ S
    · have hp : p i = .pos := (Finset.mem_filter.mp (hS_sub hi)).2
      simp only [hi, ↓reduceIte, hp]
      exact show (0 : ℤ) ≤ 1 by omega
    · simp [hi]
  have hne : q ≠ p := by
    obtain ⟨i, hi⟩ := hS_ne
    intro heq
    have hqi := congrFun heq i
    have hp : p i = .pos := (Finset.mem_filter.mp (hS_sub hi)).2
    simp [q, hi, hp] at hqi
  exact hpr q p hle hne (Or.inl hfq)

private lemma eq_majorityRule {f : (V → Vote) → Vote}
    (hanon : Anonymous f) (hneut : Neutral f) (hpr : PositivelyResponsive f) :
    f = majorityRule := by
  funext p
  unfold majorityRule
  rw [sum_toInt_eq_sub]
  by_cases hpos : 0 < ((posSet p).card : ℤ) - ((negSet p).card : ℤ)
  · simp only [hpos, ↓reduceIte]
    exact eq_pos_of_pos_gt_neg hanon hneut hpr (by omega)
  · by_cases hneg : ((posSet p).card : ℤ) - ((negSet p).card : ℤ) < 0
    · simp only [hpos, hneg, ↓reduceIte]
      have hneg_lt : (negSet (fun i => -(p i))).card < (posSet (fun i => -(p i))).card := by
        rw [posSet_neg, negSet_neg]; omega
      have hfneg : f (fun i => -(p i)) = .pos := eq_pos_of_pos_gt_neg hanon hneut hpr hneg_lt
      rw [hneut p] at hfneg
      exact (Vote.neg_eq_pos_iff (f p)).mp hfneg
    · simp only [hpos, hneg, ↓reduceIte]
      exact eq_zero_of_tie hanon hneut (by omega)

end Converse

end MaysTheorem

public section

namespace MaysTheorem

/-- **May's theorem** (1952): for a finite set of voters `V`, a social decision function
`f : (V → Vote) → Vote` is anonymous, neutral, and positively responsive if and only if
it is simple majority rule. -/
theorem mays_theorem {V : Type*} [Fintype V] [DecidableEq V] (f : (V → Vote) → Vote) :
    (Anonymous f ∧ Neutral f ∧ PositivelyResponsive f) ↔ f = majorityRule := by
  constructor
  · rintro ⟨hanon, hneut, hpr⟩
    exact eq_majorityRule hanon hneut hpr
  · rintro rfl
    exact ⟨majorityRule_anonymous, majorityRule_neutral, majorityRule_positivelyResponsive⟩

end MaysTheorem

end
