module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.SetLike.Basic
import Mathlib.Tactic

public section

namespace GoldieTheorem

/-- A right ideal of a ring `R`. -/
structure RightIdeal (R : Type*) [Ring R] where
  /-- Underlying set of the right ideal. -/
  carrier : Set R
  zero_mem' : (0 : R) ∈ carrier
  add_mem' : ∀ {a b : R}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  neg_mem' : ∀ {a : R}, a ∈ carrier → -a ∈ carrier
  mul_mem_right' : ∀ {a : R} (r : R), a ∈ carrier → a * r ∈ carrier

namespace RightIdeal

instance {R : Type*} [Ring R] : SetLike (RightIdeal R) R where
  coe I := I.carrier
  coe_injective p q h := by cases p; cases q; congr

@[ext]
lemma ext {R : Type*} [Ring R] {I J : RightIdeal R} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

lemma zero_mem {R : Type*} [Ring R] (I : RightIdeal R) : (0 : R) ∈ I := I.zero_mem'
lemma add_mem {R : Type*} [Ring R] {I : RightIdeal R} {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) : a + b ∈ I := I.add_mem' ha hb
lemma neg_mem {R : Type*} [Ring R] {I : RightIdeal R} {a : R}
    (ha : a ∈ I) : -a ∈ I := I.neg_mem' ha
lemma sub_mem {R : Type*} [Ring R] {I : RightIdeal R} {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) : a - b ∈ I := by
  rw [sub_eq_add_neg]; exact I.add_mem ha (I.neg_mem hb)
lemma mul_mem_right {R : Type*} [Ring R] {I : RightIdeal R} {a : R}
    (ha : a ∈ I) (r : R) : a * r ∈ I := I.mul_mem_right' r ha

instance {R : Type*} [Ring R] : Bot (RightIdeal R) where
  bot :=
    { carrier := {0}
      zero_mem' := rfl
      add_mem' := fun ha hb => by simp_all
      neg_mem' := fun ha => by simp_all
      mul_mem_right' := fun r ha => by simp_all }

lemma mem_bot {R : Type*} [Ring R] {x : R} : x ∈ (⊥ : RightIdeal R) ↔ x = 0 := Iff.rfl

instance {R : Type*} [Ring R] : PartialOrder (RightIdeal R) :=
  PartialOrder.lift (fun I : RightIdeal R => I.carrier) (fun p q h => by
    cases p; cases q; congr)

lemma le_def {R : Type*} [Ring R] {I J : RightIdeal R} : I ≤ J ↔ ∀ x ∈ I, x ∈ J := Iff.rfl

instance {R : Type*} [Ring R] : Min (RightIdeal R) where
  min I J :=
    { carrier := I.carrier ∩ J.carrier
      zero_mem' := ⟨I.zero_mem, J.zero_mem⟩
      add_mem' := fun ha hb => ⟨I.add_mem ha.1 hb.1, J.add_mem ha.2 hb.2⟩
      neg_mem' := fun ha => ⟨I.neg_mem ha.1, J.neg_mem ha.2⟩
      mul_mem_right' := fun r ha => ⟨I.mul_mem_right ha.1 r, J.mul_mem_right ha.2 r⟩ }

lemma mem_inf {R : Type*} [Ring R] {I J : RightIdeal R} {x : R} :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

/-- Principal right ideal `a * R`. -/
def principal {R : Type*} [Ring R] (a : R) : RightIdeal R where
  carrier := { x | ∃ r : R, x = a * r }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩; exact ⟨r + s, by rw [mul_add]⟩
  neg_mem' := by rintro _ ⟨r, rfl⟩; exact ⟨-r, by rw [mul_neg]⟩
  mul_mem_right' := by rintro _ s ⟨r, rfl⟩; exact ⟨r * s, by rw [mul_assoc]⟩

lemma mem_principal_self {R : Type*} [Ring R] (a : R) : a ∈ principal a :=
  ⟨1, by simp⟩

lemma eq_bot_iff {R : Type*} [Ring R] (I : RightIdeal R) : I = ⊥ ↔ ∀ x ∈ I, x = 0 := by
  constructor
  · rintro rfl x hx
    exact hx
  · intro h
    ext x
    constructor
    · exact h x
    · intro hx
      rw [mem_bot] at hx
      subst hx
      exact I.zero_mem

lemma ne_bot_iff {R : Type*} [Ring R] (I : RightIdeal R) : I ≠ ⊥ ↔ ∃ x ∈ I, x ≠ 0 := by
  rw [← not_iff_not, not_ne_iff, eq_bot_iff]
  push Not
  rfl

end RightIdeal

/-- Right annihilator of a subset `S ⊆ R`. -/
def rightAnnSet {R : Type*} [Ring R] (S : Set R) : RightIdeal R where
  carrier := { r : R | ∀ s ∈ S, s * r = 0 }
  zero_mem' := fun _ _ => mul_zero _
  add_mem' := fun ha hb s hs => by rw [mul_add, ha s hs, hb s hs, add_zero]
  neg_mem' := fun ha s hs => by rw [mul_neg, ha s hs, neg_zero]
  mul_mem_right' := fun x ha s hs => by rw [← mul_assoc, ha s hs, zero_mul]

/-- Right annihilator of a single element `a : R`. -/
def rightAnn {R : Type*} [Ring R] (a : R) : RightIdeal R :=
  rightAnnSet {a}

lemma mem_rightAnn {R : Type*} [Ring R] {a x : R} : x ∈ rightAnn a ↔ a * x = 0 := by
  change (∀ s ∈ ({a} : Set R), s * x = 0) ↔ a * x = 0
  simp

/-- A ring `R` is semiprime if `a * R * a = 0 → a = 0` for all `a : R`. -/
def IsSemiprime (R : Type*) [Ring R] : Prop :=
  ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0

/-- Ascending chain condition on right annihilators. -/
def AccRightAnn (R : Type*) [Ring R] : Prop :=
  ∀ (S : ℕ → Set R), (∀ n, rightAnnSet (S n) ≤ rightAnnSet (S (n + 1))) →
    ∃ N, ∀ n ≥ N, rightAnnSet (S n) = rightAnnSet (S N)

/-- Finite right uniform dimension (no infinite direct sums of nonzero right ideals). -/
def FiniteRightUniformDim (R : Type*) [Ring R] : Prop :=
  ∀ (I : ℕ → RightIdeal R),
    (∀ (n : ℕ) (f : Fin (n + 1) → R),
      (∀ i, f i ∈ I i.1) → (∑ i : Fin (n + 1), f i = 0) → ∀ i, f i = 0) →
    ∃ N, ∀ n ≥ N, I n = ⊥

/-- A ring `R` is right Goldie if it satisfies ACC on right annihilators and has finite
right uniform dimension. -/
def IsRightGoldie (R : Type*) [Ring R] : Prop :=
  AccRightAnn R ∧ FiniteRightUniformDim R

/-- A right ideal `E` is essential if it intersects every nonzero right ideal nontrivially. -/
def IsEssentialRightIdeal {R : Type*} [Ring R] (E : RightIdeal R) : Prop :=
  ∀ I : RightIdeal R, I ≠ ⊥ → E ⊓ I ≠ ⊥

/-- An element `c : R` is regular if it is neither a left nor a right zero-divisor. -/
def IsRegular {R : Type*} [Ring R] (c : R) : Prop :=
  (∀ x : R, c * x = 0 → x = 0) ∧ (∀ x : R, x * c = 0 → x = 0)

private lemma accRightAnn_max {R : Type*} [Ring R] (hacc : AccRightAnn R)
    (P : R → Prop) (hP : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → rightAnn x ≤ rightAnn y → rightAnn y = rightAnn x := by
  by_contra! hno
  have hstep : ∀ x : R, P x → ∃ y : R, P y ∧ rightAnn x < rightAnn y := by
    intro x hx
    obtain ⟨y, hy, hle, hne⟩ := hno x hx
    exact ⟨y, hy, lt_of_le_of_ne hle (Ne.symm hne)⟩
  choose next hnextP hnextLt using hstep
  obtain ⟨x₀, hx₀⟩ := hP
  let seq : ℕ → { x : R // P x } :=
    Nat.rec ⟨x₀, hx₀⟩ (fun _ prev => ⟨next prev.1 prev.2, hnextP prev.1 prev.2⟩)
  have hmono : ∀ n, rightAnnSet {(seq n).1} ≤ rightAnnSet {(seq (n + 1)).1} :=
    fun n => (hnextLt (seq n).1 (seq n).2).le
  obtain ⟨N, hN⟩ := hacc (fun n => {(seq n).1}) hmono
  have heq := hN (N + 1) (Nat.le_succ N)
  have hlt : rightAnn (seq N).1 < rightAnn (seq (N + 1)).1 := hnextLt (seq N).1 (seq N).2
  exact hlt.ne' heq

private lemma exists_pow_ne_zero_mul_zero {R : Type*} [Ring R] (x b : R) (m : ℕ)
    (h1 : x * b ≠ 0) (hm0 : x * b ^ m = 0) :
    ∃ j : ℕ, 1 ≤ j ∧ x * b ^ j ≠ 0 ∧ x * b ^ (j + 1) = 0 := by
  induction m with
  | zero =>
    simp only [pow_zero, mul_one] at hm0
    exfalso
    exact h1 (by rw [hm0, zero_mul])
  | succ m ih =>
    by_cases hbm : x * b ^ m = 0
    · exact ih hbm
    · have hm_pos : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hmne
        · rw [pow_zero, mul_one] at hbm
          rw [pow_one] at hm0
          exact absurd hm0 h1
        · omega
      exact ⟨m, hm_pos, hbm, hm0⟩

/-- In a semiprime ring with ACC on right annihilators, every nil right ideal is `⊥`. -/
theorem nil_rightIdeal_eq_bot {R : Type*} [Ring R]
    (hsp : IsSemiprime R) (hacc : AccRightAnn R)
    (I : RightIdeal R) (hnil : ∀ x ∈ I, ∃ k : ℕ, 1 ≤ k ∧ x ^ k = 0) :
    I = ⊥ := by
  rw [RightIdeal.eq_bot_iff]
  by_contra! hne
  obtain ⟨x₀, hx₀I, hx₀0⟩ := hne
  obtain ⟨x, ⟨hxI, hx0⟩, hmax⟩ := accRightAnn_max hacc (fun y => y ∈ I ∧ y ≠ 0) ⟨x₀, hx₀I, hx₀0⟩
  have hquad : ∀ r : R, x * r * x = 0 := by
    intro r
    by_contra hxr
    have hxr_mem : x * r ∈ I := I.mul_mem_right hxI r
    obtain ⟨m, _hm1, hxm⟩ := hnil (x * r) hxr_mem
    let b : R := r * x
    have hxb : x * b ≠ 0 := by simpa [b, mul_assoc] using hxr
    have hbm : b ^ (m + 1) = 0 := by
      have hshift : ∀ k : ℕ, (r * x) ^ (k + 1) = r * (x * r) ^ k * x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          calc (r * x) ^ (k + 2)
              = (r * x) ^ (k + 1) * (r * x) := pow_succ _ _
            _ = (r * (x * r) ^ k * x) * (r * x) := by rw [ih]
            _ = r * ((x * r) ^ k * (x * r)) * x := by simp only [mul_assoc]
            _ = r * (x * r) ^ (k + 1) * x := by rw [← pow_succ]
      rw [show b ^ (m + 1) = (r * x) ^ (m + 1) from rfl, hshift m, hxm, mul_zero, zero_mul]
    obtain ⟨j, hj1, hxj, hxj1⟩ :=
      exists_pow_ne_zero_mul_zero x b (m + 1) hxb (by rw [hbm, mul_zero])
    have hmem_xbj : x * b ^ j ∈ I := by
      have h1 : ∀ t : ℕ, x * (r * x) ^ t ∈ I := by
        intro t
        induction t with
        | zero => simpa using hxI
        | succ t ih =>
          rw [pow_succ, ← mul_assoc, ← mul_assoc]
          exact I.mul_mem_right (I.mul_mem_right ih r) x
      exact h1 j
    have hle_xbj : rightAnn x ≤ rightAnn (x * b ^ j) := by
      have hshift_x : ∀ t : ℕ, x * (r * x) ^ t = (x * r) ^ t * x := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ, ← mul_assoc, ih, pow_succ]
          simp only [mul_assoc]
      intro z hz
      change z ∈ rightAnn x at hz
      change z ∈ rightAnn (x * b ^ j)
      have hz' : x * z = 0 := (mem_rightAnn).mp hz
      refine (mem_rightAnn).mpr ?_
      have heq : x * b ^ j * z = (x * r) ^ j * (x * z) := by
        rw [show b = r * x from rfl, hshift_x j, mul_assoc]
      rw [heq, hz', mul_zero]
    have heq_xbj : rightAnn (x * b ^ j) = rightAnn x :=
      hmax _ ⟨hmem_xbj, hxj⟩ hle_xbj
    have hb_ann : b ∈ rightAnn (x * b ^ j) := by
      rw [mem_rightAnn, mul_assoc, ← pow_succ]
      exact hxj1
    rw [heq_xbj, mem_rightAnn] at hb_ann
    exact hxb hb_ann
  exact hx0 (hsp x hquad)

/-- In a semiprime ring with ACC on right annihilators, every nonzero right ideal contains
a nonzero element `a` with `a * R ⊓ rightAnn a = ⊥`. -/
theorem exists_sq_disjoint_of_ne_bot {R : Type*} [Ring R]
    (hsp : IsSemiprime R) (hacc : AccRightAnn R) {I : RightIdeal R} (hI : I ≠ ⊥) :
    ∃ a ∈ I, a ≠ 0 ∧ RightIdeal.principal a ⊓ rightAnn a = ⊥ := by
  have hnotnil : ¬ (∀ x ∈ I, ∃ k : ℕ, 1 ≤ k ∧ x ^ k = 0) := by
    intro hnil
    exact hI (nil_rightIdeal_eq_bot hsp hacc I hnil)
  push Not at hnotnil
  obtain ⟨y, hyI, hy_pow⟩ := hnotnil
  have hmono : ∀ n, rightAnnSet {y ^ (n + 1)} ≤ rightAnnSet {y ^ (n + 2)} := by
    intro n z hz
    simp only [rightAnnSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq] at hz ⊢
    rw [pow_succ', mul_assoc, hz, mul_zero]
  obtain ⟨N, hN⟩ := hacc (fun n => {y ^ (n + 1)}) hmono
  let k := N + 1
  have hyk_mem : y ^ k ∈ I := by
    have hy_pow_mem : ∀ t : ℕ, y ^ (t + 1) ∈ I := by
      intro t
      induction t with
      | zero => simpa using hyI
      | succ t ih =>
        rw [pow_succ]
        exact I.mul_mem_right ih y
    exact hy_pow_mem N
  have hyk_ne : y ^ k ≠ 0 := hy_pow k (by omega)
  refine ⟨y ^ k, hyk_mem, hyk_ne, ?_⟩
  rw [RightIdeal.eq_bot_iff]
  intro z hz
  rw [RightIdeal.mem_inf, mem_rightAnn] at hz
  rcases hz.1 with ⟨r, rfl⟩
  have hr_ann : r ∈ rightAnnSet {y ^ (2 * k)} := fun _ hs => by
    rw [Set.mem_singleton_iff.mp hs, show 2 * k = k + k by omega, pow_add, mul_assoc]
    exact hz.2
  have heq : rightAnnSet {y ^ (2 * k)} = rightAnnSet {y ^ k} := by
    have := hN (2 * k - 1) (by omega)
    simpa only [k, show 2 * (N + 1) - 1 + 1 = 2 * (N + 1) by omega] using this
  rw [heq] at hr_ann
  exact hr_ann (y ^ k) rfl

/-- In a semiprime ring with ACC on right annihilators, the right singular ideal is `⊥`:
if `rightAnn x` is essential, then `x = 0`. -/
theorem singular_eq_zero {R : Type*} [Ring R]
    (hsp : IsSemiprime R) (hacc : AccRightAnn R) (x : R)
    (hess : IsEssentialRightIdeal (rightAnn x)) : x = 0 := by
  let Z : RightIdeal R :=
    { carrier := { z | IsEssentialRightIdeal (rightAnn z) }
      zero_mem' := fun I hI => by
        rw [RightIdeal.ne_bot_iff] at hI ⊢
        obtain ⟨y, hyI, hy0⟩ := hI
        exact ⟨y, ⟨(mem_rightAnn).mpr (zero_mul y), hyI⟩, hy0⟩
      add_mem' := fun {a b} ha hb I hI => by
        have h1 : rightAnn a ⊓ I ≠ ⊥ := ha I hI
        have h2 : rightAnn b ⊓ (rightAnn a ⊓ I) ≠ ⊥ := hb (rightAnn a ⊓ I) h1
        rw [RightIdeal.ne_bot_iff] at h2 ⊢
        obtain ⟨y, hy_inf, hy0⟩ := h2
        rw [RightIdeal.mem_inf, RightIdeal.mem_inf] at hy_inf
        refine ⟨y, ⟨(mem_rightAnn).mpr ?_, hy_inf.2.2⟩, hy0⟩
        rw [add_mul, (mem_rightAnn).mp hy_inf.2.1, (mem_rightAnn).mp hy_inf.1, add_zero]
      neg_mem' := fun {a} ha I hI => by
        obtain ⟨y, hy_inf, hy0⟩ := (RightIdeal.ne_bot_iff _).mp (ha I hI)
        rw [RightIdeal.mem_inf] at hy_inf
        refine (RightIdeal.ne_bot_iff _).mpr ⟨y, ⟨(mem_rightAnn).mpr ?_, hy_inf.2⟩, hy0⟩
        rw [mem_rightAnn] at hy_inf
        rw [neg_mul, hy_inf.1, neg_zero]
      mul_mem_right' := fun {a} r ha I hI => by
        by_cases hrI : ∀ y ∈ I, r * y = 0
        · obtain ⟨y, hyI, hy0⟩ := (RightIdeal.ne_bot_iff _).mp hI
          refine (RightIdeal.ne_bot_iff _).mpr ⟨y, ⟨(mem_rightAnn).mpr ?_, hyI⟩, hy0⟩
          rw [mul_assoc, hrI y hyI, mul_zero]
        · push Not at hrI
          let J : RightIdeal R :=
            { carrier := { y | ∃ z ∈ I, y = r * z }
              zero_mem' := ⟨0, I.zero_mem, by simp⟩
              add_mem' := by
                rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
                exact ⟨z₁ + z₂, I.add_mem hz₁ hz₂, by rw [mul_add]⟩
              neg_mem' := by
                rintro _ ⟨z, hz, rfl⟩
                exact ⟨-z, I.neg_mem hz, by rw [mul_neg]⟩
              mul_mem_right' := by
                rintro _ s ⟨z, hz, rfl⟩
                exact ⟨z * s, I.mul_mem_right hz s, by rw [mul_assoc]⟩ }
          have hJ : J ≠ ⊥ := by
            rw [RightIdeal.ne_bot_iff]
            obtain ⟨y, hyI, hry⟩ := hrI
            exact ⟨r * y, ⟨y, hyI, rfl⟩, hry⟩
          obtain ⟨w, hw_inf, hry0⟩ := (RightIdeal.ne_bot_iff _).mp (ha J hJ)
          rw [RightIdeal.mem_inf] at hw_inf
          rcases hw_inf with ⟨hwa, ⟨y, hyI, rfl⟩⟩
          refine (RightIdeal.ne_bot_iff _).mpr
            ⟨y, ⟨(mem_rightAnn).mpr ?_, hyI⟩, fun hy0 => by simp_all⟩
          rw [mem_rightAnn] at hwa
          rw [mul_assoc, hwa] }
  have hZ_nil : ∀ z ∈ Z, ∃ k : ℕ, 1 ≤ k ∧ z ^ k = 0 := by
    intro z hz
    have hmono : ∀ n, rightAnnSet {z ^ (n + 1)} ≤ rightAnnSet {z ^ (n + 2)} := by
      intro n w hw
      simp only [rightAnnSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq] at hw ⊢
      rw [pow_succ', mul_assoc, hw, mul_zero]
    obtain ⟨N, hN⟩ := hacc (fun n => {z ^ (n + 1)}) hmono
    refine ⟨N + 1, by omega, ?_⟩
    by_contra hzN
    have hprin : RightIdeal.principal (z ^ (N + 1)) ≠ ⊥ := by
      rw [RightIdeal.ne_bot_iff]
      exact ⟨z ^ (N + 1), RightIdeal.mem_principal_self _, hzN⟩
    have hle_ann : rightAnn z ≤ rightAnn (z ^ (N + 1)) := by
      intro w hw
      have hw' : z * w = 0 := (mem_rightAnn).mp hw
      refine (mem_rightAnn).mpr ?_
      rw [pow_succ, mul_assoc, hw', mul_zero]
    have hess_N : IsEssentialRightIdeal (rightAnn (z ^ (N + 1))) := by
      intro I hI
      obtain ⟨w, hw_inf, hw0⟩ := (RightIdeal.ne_bot_iff _).mp (hz I hI)
      rw [RightIdeal.mem_inf] at hw_inf
      exact (RightIdeal.ne_bot_iff _).mpr ⟨w, ⟨hle_ann hw_inf.1, hw_inf.2⟩, hw0⟩
    obtain ⟨w, hw_inf, hzr0⟩ := (RightIdeal.ne_bot_iff _).mp (hess_N _ hprin)
    rw [RightIdeal.mem_inf, mem_rightAnn] at hw_inf
    rcases hw_inf with ⟨hw_ann, ⟨r, rfl⟩⟩
    have hr_ann : r ∈ rightAnnSet {z ^ (2 * (N + 1))} := fun _ hs => by
      rw [Set.mem_singleton_iff.mp hs, show 2 * (N + 1) = (N + 1) + (N + 1) by omega,
        pow_add, mul_assoc]
      exact hw_ann
    have heq := hN (2 * N + 1) (by omega)
    rw [show 2 * N + 1 + 1 = 2 * (N + 1) by omega] at heq
    rw [heq] at hr_ann
    exact hzr0 (hr_ann (z ^ (N + 1)) rfl)
  have hZ_bot := nil_rightIdeal_eq_bot hsp hacc Z hZ_nil
  rw [RightIdeal.eq_bot_iff] at hZ_bot
  exact hZ_bot x hess

/-- If `c : R` has `rightAnn c = ⊥` in a ring with finite right uniform dimension,
then `c * R` is an essential right ideal. -/
theorem left_regular_implies_essential {R : Type*} [Ring R]
    (hdim : FiniteRightUniformDim R) (c : R) (hc : ∀ x : R, c * x = 0 → x = 0) :
    IsEssentialRightIdeal (RightIdeal.principal c) := by
  by_contra hnot
  simp only [IsEssentialRightIdeal, not_forall] at hnot
  obtain ⟨I, hI_ne, hdisj⟩ := hnot
  rw [not_not] at hdisj
  let J : ℕ → RightIdeal R := fun n =>
    { carrier := { x | ∃ y ∈ I, x = c ^ n * y }
      zero_mem' := ⟨0, I.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, I.add_mem hy₁ hy₂, by rw [mul_add]⟩
      neg_mem' := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨-y, I.neg_mem hy, by rw [mul_neg]⟩
      mul_mem_right' := by
        rintro _ r ⟨y, hy, rfl⟩
        exact ⟨y * r, I.mul_mem_right hy r, by rw [mul_assoc]⟩ }
  have hpow_inj : ∀ (k : ℕ) (x : R), c ^ k * x = 0 → x = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      rw [pow_succ', mul_assoc] at hx
      exact ih x (hc _ hx)
  have hindep : ∀ (n : ℕ) (f : Fin (n + 1) → R),
      (∀ i, f i ∈ J i.1) → (∑ i : Fin (n + 1), f i = 0) → ∀ i, f i = 0 := by
    intro n
    induction n with
    | zero =>
      intro f _ hsum i
      fin_cases i
      simpa using hsum
    | succ n ih =>
      intro f hf hsum i
      have hdecomp : ∀ j : Fin (n + 2), ∃ y ∈ I, f j = c ^ j.1 * y := fun j => hf j
      choose y hyI hyf using hdecomp
      have h0 : f 0 = - ∑ j : Fin (n + 1), f j.succ := by
        rw [Fin.sum_univ_succ] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
      have h0_mem_cR : f 0 ∈ RightIdeal.principal c := by
        rw [h0]
        have hneg_sum : - ∑ j : Fin (n + 1), f j.succ =
            c * (- ∑ j : Fin (n + 1), c ^ j.1 * y j.succ) := by
          rw [mul_neg, Finset.mul_sum, neg_inj]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hyf j.succ, Fin.val_succ, pow_succ', mul_assoc]
        exact ⟨- ∑ j : Fin (n + 1), c ^ j.1 * y j.succ, hneg_sum⟩
      have h0_mem_I : f 0 ∈ I := by
        simpa [hyf 0] using hyI 0
      have hf0 : f 0 = 0 := by
        have hmem : f 0 ∈ RightIdeal.principal c ⊓ I := ⟨h0_mem_cR, h0_mem_I⟩
        rw [hdisj, RightIdeal.mem_bot] at hmem
        exact hmem
      have hsum_succ : ∑ j : Fin (n + 1), c ^ j.1 * y j.succ = 0 := by
        apply hpow_inj 1
        rw [pow_one, Finset.mul_sum]
        have h1 : ∑ j : Fin (n + 1), c * (c ^ j.1 * y j.succ) =
            ∑ j : Fin (n + 1), f j.succ := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hyf j.succ, Fin.val_succ, pow_succ', mul_assoc]
        rw [h1]
        rw [Fin.sum_univ_succ, hf0, zero_add] at hsum
        exact hsum
      have hsucc_zero : ∀ j : Fin (n + 1), c ^ j.1 * y j.succ = 0 :=
        ih (fun j => c ^ j.1 * y j.succ) (fun j => ⟨y j.succ, hyI j.succ, rfl⟩) hsum_succ
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact hf0
      · rw [hyf j.succ, Fin.val_succ, pow_succ', mul_assoc, hsucc_zero j, mul_zero]
  obtain ⟨N, hN⟩ := hdim J hindep
  have hJN := hN N (le_refl N)
  obtain ⟨y, hyI, hy0⟩ := (RightIdeal.ne_bot_iff _).mp hI_ne
  have hy_mem : c ^ N * y ∈ J N := ⟨y, hyI, rfl⟩
  rw [hJN, RightIdeal.mem_bot] at hy_mem
  exact hy0 (hpow_inj N y hy_mem)

/-- In a semiprime right Goldie ring, left-regularity implies regularity. -/
theorem left_regular_iff_regular {R : Type*} [Ring R]
    (hsp : IsSemiprime R) (hgoldie : IsRightGoldie R) (c : R) :
    (∀ x : R, c * x = 0 → x = 0) ↔ IsRegular c := by
  refine ⟨fun hc => ⟨hc, fun x hx => ?_⟩, fun h => h.1⟩
  have hess : IsEssentialRightIdeal (RightIdeal.principal c) :=
    left_regular_implies_essential hgoldie.2 c hc
  have hess_ann : IsEssentialRightIdeal (rightAnn x) := by
    intro I hI
    obtain ⟨w, hw_inf, hw0⟩ := (RightIdeal.ne_bot_iff _).mp (hess I hI)
    rw [RightIdeal.mem_inf] at hw_inf
    rcases hw_inf with ⟨⟨r, rfl⟩, hwI⟩
    refine (RightIdeal.ne_bot_iff _).mpr ⟨c * r, (RightIdeal.mem_inf).mpr ⟨?_, hwI⟩, hw0⟩
    rw [mem_rightAnn, ← mul_assoc, hx, zero_mul]
  exact singular_eq_zero hsp hgoldie.1 x hess_ann

/-- **Goldie's theorem (regular elements in essential right ideals)**: in a semiprime
right Goldie ring, every essential right ideal contains a regular element. -/
theorem essential_contains_regular {R : Type*} [Ring R]
    (hsp : IsSemiprime R) (hgoldie : IsRightGoldie R)
    (E : RightIdeal R) (hE : IsEssentialRightIdeal E) :
    ∃ c ∈ E, IsRegular c := by
  have hstep : ∀ (J : RightIdeal R), J ≠ ⊥ →
      ∃ a ∈ E ⊓ J, a ≠ 0 ∧ RightIdeal.principal a ⊓ rightAnn a = ⊥ := by
    intro J hJ
    exact exists_sq_disjoint_of_ne_bot hsp hgoldie.1 (hE J hJ)
  by_contra hno_reg
  have hnot_left_reg : ∀ c ∈ E, ¬ (∀ x : R, c * x = 0 → x = 0) := by
    intro c hc hleft
    exact hno_reg ⟨c, hc, (left_regular_iff_regular hsp hgoldie c).mp hleft⟩
  let State := Σ (n : ℕ), { a : ℕ → R //
    (∀ i < n, a i ∈ E) ∧
    (∀ i < n, a i ≠ 0) ∧
    (∀ i < n, RightIdeal.principal (a i) ⊓ rightAnn (a i) = ⊥) ∧
    (∀ i j, i < j → j < n → a j ∈ rightAnn (a i)) }
  have hnext_ex : ∀ s : State, ∃ anew : R,
      anew ∈ E ∧ anew ≠ 0 ∧ RightIdeal.principal anew ⊓ rightAnn anew = ⊥ ∧
        ∀ i < s.1, anew ∈ rightAnn (s.2.1 i) := by
    intro ⟨n, ⟨a, haE, ha0, hadisj, haann⟩⟩
    let c : R := ∑ i ∈ Finset.range n, a i
    have hcE : c ∈ E := by
      have hsum_mem : ∀ (t : Finset ℕ), (∀ i ∈ t, a i ∈ E) → (∑ i ∈ t, a i) ∈ E := by
        intro t ht
        induction t using Finset.cons_induction with
        | empty => simpa using E.zero_mem
        | cons i s hi ih =>
          rw [Finset.sum_cons]
          exact E.add_mem (ht i (Finset.mem_cons_self i s))
            (ih (fun j hj => ht j (Finset.mem_cons_of_mem hj)))
      exact hsum_mem (Finset.range n) (fun i hi => haE i (Finset.mem_range.mp hi))
    have hc_not_reg := hnot_left_reg c hcE
    push Not at hc_not_reg
    obtain ⟨x, hcx, hx0⟩ := hc_not_reg
    have hx_all : ∀ i < n, a i * x = 0 := by
      intro i hi
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        have hzero : a i * (∑ j ∈ Finset.range n, a j * x) = 0 := by
          have hc_sum : ∑ j ∈ Finset.range n, a j * x = 0 := by
            simpa [c, Finset.sum_mul] using hcx
          rw [hc_sum, mul_zero]
        have hsplit : ∑ j ∈ Finset.range n, a i * (a j * x) = a i * (a i * x) := by
          rw [Finset.sum_eq_single i]
          · intro j hj hji
            rw [Finset.mem_range] at hj
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · rw [ih j hlt (by omega), mul_zero]
            · have hj_ann : a j ∈ rightAnn (a i) := haann i j hgt hj
              rw [mem_rightAnn] at hj_ann
              rw [← mul_assoc, hj_ann, zero_mul]
          · intro hmem; exact absurd (Finset.mem_range.mpr hi) hmem
        rw [Finset.mul_sum, hsplit] at hzero
        have hmem_inf : a i * x ∈ RightIdeal.principal (a i) ⊓ rightAnn (a i) :=
          ⟨⟨x, rfl⟩, (mem_rightAnn).mpr hzero⟩
        rw [hadisj i hi, RightIdeal.mem_bot] at hmem_inf
        exact hmem_inf
    let J : RightIdeal R :=
      { carrier := { z | ∀ i < n, a i * z = 0 }
        zero_mem' := fun _ _ => mul_zero _
        add_mem' := fun hz₁ hz₂ i hi => by rw [mul_add, hz₁ i hi, hz₂ i hi, add_zero]
        neg_mem' := fun hz i hi => by rw [mul_neg, hz i hi, neg_zero]
        mul_mem_right' := fun r hz i hi => by rw [← mul_assoc, hz i hi, zero_mul] }
    have hJ : J ≠ ⊥ := by
      rw [RightIdeal.ne_bot_iff]
      exact ⟨x, hx_all, hx0⟩
    obtain ⟨anew, hanew_inf, hanew0, hanew_disj⟩ := hstep J hJ
    rw [RightIdeal.mem_inf] at hanew_inf
    exact ⟨anew, hanew_inf.1, hanew0, hanew_disj,
      fun i hi => (mem_rightAnn).mpr (hanew_inf.2 i hi)⟩
  let hnext : ∀ s : State, { anew : R //
      anew ∈ E ∧ anew ≠ 0 ∧ RightIdeal.principal anew ⊓ rightAnn anew = ⊥ ∧
        ∀ i < s.1, anew ∈ rightAnn (s.2.1 i) } :=
    fun s => ⟨Classical.choose (hnext_ex s), Classical.choose_spec (hnext_ex s)⟩
  let tower : ℕ → State :=
    Nat.rec ⟨0, ⟨fun _ => 0, fun _ h => by omega, fun _ h => by omega,
      fun _ h => by omega, fun _ _ _ h => by omega⟩⟩ (fun _ prev =>
      let nxt := hnext prev
      ⟨prev.1 + 1, ⟨fun k => if k = prev.1 then nxt.1 else prev.2.1 k,
        fun i hi => by
          dsimp only
          split_ifs with hieq
          · exact nxt.2.1
          · exact prev.2.2.1 i (by omega),
        fun i hi => by
          dsimp only
          split_ifs with hieq
          · exact nxt.2.2.1
          · exact prev.2.2.2.1 i (by omega),
        fun i hi => by
          dsimp only
          split_ifs with hieq
          · exact nxt.2.2.2.1
          · exact prev.2.2.2.2.1 i (by omega),
        fun i j hij hj => by
          dsimp only
          by_cases hjeq : j = prev.1 <;> by_cases hieq : i = prev.1
          · omega
          · simp only [hjeq, hieq, ↓reduceIte]
            exact nxt.2.2.2.2 i (by omega)
          · omega
          · simp only [hjeq, hieq, ↓reduceIte]
            exact prev.2.2.2.2.2 i j hij (by omega)⟩⟩)
  have hlen : ∀ n, (tower n).1 = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact congr_arg Nat.succ ih
  let a : ℕ → R := fun n => (tower (n + 1)).2.1 n
  have ha_stable : ∀ m n, n < m → (tower m).2.1 n = a n := by
    intro m n hnm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hnm) with rfl | hlt
      · rfl
      · change (if n = (tower m).1 then _ else (tower m).2.1 n) = a n
        have hne_m : n ≠ (tower m).1 := by rw [hlen m]; omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne_m)]
        exact ih hlt
  have ha_ne : ∀ n, a n ≠ 0 := fun n =>
    (tower (n + 1)).2.2.2.1 n (by rw [hlen (n + 1)]; omega)
  have ha_disj : ∀ n, RightIdeal.principal (a n) ⊓ rightAnn (a n) = ⊥ := fun n =>
    (tower (n + 1)).2.2.2.2.1 n (by rw [hlen (n + 1)]; omega)
  have ha_ann : ∀ i j, i < j → a j ∈ rightAnn (a i) := by
    intro i j hij
    have h1 := (tower (j + 1)).2.2.2.2.2 i j hij (by rw [hlen (j + 1)]; omega)
    rwa [ha_stable (j + 1) i (by omega)] at h1
  let J : ℕ → RightIdeal R := fun n => RightIdeal.principal (a n)
  have hindep : ∀ (n : ℕ) (f : Fin (n + 1) → R),
      (∀ i, f i ∈ J i.1) → (∑ i : Fin (n + 1), f i = 0) → ∀ i, f i = 0 := by
    intro n f hf hsum i
    have hind : ∀ (m : ℕ), m ≤ n + 1 → ∀ (i : Fin (n + 1)), i.1 < m → f i = 0 := by
      intro m
      induction m with
      | zero => intro _ i hi; omega
      | succ m ih =>
        intro hmn i hi
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · exact ih (by omega) i hlt
        · have hzero : a i.1 * (∑ j : Fin (n + 1), f j) = 0 := by rw [hsum, mul_zero]
          have hsplit : ∑ j : Fin (n + 1), a i.1 * f j = a i.1 * f i := by
            rw [Finset.sum_eq_single i]
            · intro j _ hji
              rcases lt_or_gt_of_ne hji with hlt' | hgt'
              · rw [ih (by omega) j (by omega), mul_zero]
              · obtain ⟨r, hr⟩ := hf j
                have hj_ann : a j.1 ∈ rightAnn (a i.1) := ha_ann i.1 j.1 hgt'
                rw [mem_rightAnn] at hj_ann
                rw [hr, ← mul_assoc, hj_ann, zero_mul]
            · intro hmem; exact absurd (Finset.mem_univ i) hmem
          rw [Finset.mul_sum, hsplit] at hzero
          have hmem_inf : f i ∈ RightIdeal.principal (a i.1) ⊓ rightAnn (a i.1) :=
            ⟨hf i, (mem_rightAnn).mpr hzero⟩
          rw [ha_disj i.1, RightIdeal.mem_bot] at hmem_inf
          exact hmem_inf
    exact hind (n + 1) (le_refl _) i i.2
  obtain ⟨N, hN⟩ := hgoldie.2 J hindep
  have hJN := hN N (le_refl N)
  have haN : a N ∈ J N := RightIdeal.mem_principal_self (a N)
  rw [hJN, RightIdeal.mem_bot] at haN
  exact ha_ne N haN

/-- **Goldie's theorem (right Ore condition)**: every semiprime right Goldie ring
satisfies the right Ore condition: for any `a : R` and regular `c : R`, there exist
`b : R` and regular `d : R` with `a * d = c * b`. -/
theorem right_ore_condition {R : Type*} [Ring R]
    (hsp : IsSemiprime R) (hgoldie : IsRightGoldie R)
    (a c : R) (hc : IsRegular c) :
    ∃ (b d : R), IsRegular d ∧ a * d = c * b := by
  let E : RightIdeal R :=
    { carrier := { r : R | ∃ b : R, a * r = c * b }
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
        exact ⟨b₁ + b₂, by rw [mul_add, mul_add, hb₁, hb₂]⟩
      neg_mem' := by
        rintro _ ⟨b, hb⟩
        exact ⟨-b, by rw [mul_neg, mul_neg, hb]⟩
      mul_mem_right' := by
        rintro _ s ⟨b, hb⟩
        exact ⟨b * s, by rw [← mul_assoc, hb, mul_assoc]⟩ }
  have hE : IsEssentialRightIdeal E := by
    intro I hI
    by_cases haI : ∀ r ∈ I, a * r = 0
    · obtain ⟨r, hrI, hr0⟩ := (RightIdeal.ne_bot_iff _).mp hI
      exact (RightIdeal.ne_bot_iff _).mpr ⟨r, ⟨⟨0, by simp [haI r hrI]⟩, hrI⟩, hr0⟩
    · push Not at haI
      let aI : RightIdeal R :=
        { carrier := { z | ∃ r ∈ I, z = a * r }
          zero_mem' := ⟨0, I.zero_mem, by simp⟩
          add_mem' := by
            rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
            exact ⟨r₁ + r₂, I.add_mem hr₁ hr₂, by rw [mul_add]⟩
          neg_mem' := by
            rintro _ ⟨r, hr, rfl⟩
            exact ⟨-r, I.neg_mem hr, by rw [mul_neg]⟩
          mul_mem_right' := by
            rintro _ s ⟨r, hr, rfl⟩
            exact ⟨r * s, I.mul_mem_right hr s, by rw [mul_assoc]⟩ }
      have haI_ne : aI ≠ ⊥ := by
        rw [RightIdeal.ne_bot_iff]
        obtain ⟨r, hrI, har⟩ := haI
        exact ⟨a * r, ⟨r, hrI, rfl⟩, har⟩
      have hc_ess := left_regular_implies_essential hgoldie.2 c hc.1
      obtain ⟨w, hw_inf, hcb0⟩ := (RightIdeal.ne_bot_iff _).mp (hc_ess aI haI_ne)
      rw [RightIdeal.mem_inf] at hw_inf
      rcases hw_inf with ⟨⟨b, rfl⟩, ⟨r, hrI, har⟩⟩
      refine (RightIdeal.ne_bot_iff _).mpr ⟨r, ⟨⟨b, har.symm⟩, hrI⟩, fun hr0 => ?_⟩
      rw [hr0, mul_zero] at har
      exact hcb0 har
  obtain ⟨d, ⟨b, hdb⟩, hd_reg⟩ := essential_contains_regular hsp hgoldie E hE
  exact ⟨b, d, hd_reg, hdb⟩

end GoldieTheorem

end
