module

public import Mathlib

/-!
# Theorem of the Cube (Algebraic Form)

This file formalizes the algebraic Theorem of the Cube for functions `f : A → M` between
additive commutative groups (Wikidata `Q7782346`):
- `secondDiff f x y = f (x + y) - f x - f y + f 0`
- `thirdDiff f x y z = f (x + y + z) - f (x + y) - f (x + z) - f (y + z) + f x + f y + f z - f 0`
- `thirdDiff_eq_zero_iff_biadditive`: `Δ₃ f = 0` everywhere iff `secondDiff f` is biadditive.
- `parallelogram_law`: `f (x + y) + f (x - y) = 2 • f x + f y + f (-y) - 2 • f 0`.
- `nsmul_formula` and `zsmul_formula`: the `[n]^*` formula
  `f (n • x) = (n * (n + 1) / 2) • f x + (n * (n - 1) / 2) • f (-x) - (n ^ 2 - 1) • f 0`.
- `quadratic_linear_decomposition`: decomposition of `2 • f` into a quadratic part satisfying
  the parallelogram law and an additive homomorphism `A →+ M`.
-/

public section

namespace TheoremOfTheCube

variable {A M : Type*} [AddCommGroup A] [AddCommGroup M]

/-- The second difference of `f : A → M`. -/
def secondDiff (f : A → M) (x y : A) : M :=
  f (x + y) - f x - f y + f 0

/-- The third difference of `f : A → M`. -/
def thirdDiff (f : A → M) (x y z : A) : M :=
  f (x + y + z) - f (x + y) - f (x + z) - f (y + z) + f x + f y + f z - f 0

lemma secondDiff_symm (f : A → M) (x y : A) : secondDiff f x y = secondDiff f y x := by
  simp only [secondDiff, add_comm x y]
  abel

lemma secondDiff_zero_left (f : A → M) (y : A) : secondDiff f 0 y = 0 := by
  simp only [secondDiff, zero_add]
  abel

lemma secondDiff_zero_right (f : A → M) (x : A) : secondDiff f x 0 = 0 := by
  simp only [secondDiff, add_zero]
  abel

lemma thirdDiff_eq_secondDiff_sub (f : A → M) (x y z : A) :
    thirdDiff f x y z = secondDiff f (x + y) z - secondDiff f x z - secondDiff f y z := by
  simp only [thirdDiff, secondDiff]
  abel

/-- **Theorem of the Cube (biadditivity equivalence)**: `thirdDiff f = 0` everywhere if and only
if `secondDiff f` is biadditive. -/
theorem thirdDiff_eq_zero_iff_biadditive (f : A → M) :
    (∀ x y z : A, thirdDiff f x y z = 0) ↔
      (∀ x y z : A, secondDiff f (x + y) z = secondDiff f x z + secondDiff f y z) ∧
      (∀ x y z : A, secondDiff f x (y + z) = secondDiff f x y + secondDiff f x z) := by
  constructor
  · intro h
    have hleft : ∀ x y z : A, secondDiff f (x + y) z = secondDiff f x z + secondDiff f y z := by
      intro x y z
      have h0 := h x y z
      rw [thirdDiff_eq_secondDiff_sub] at h0
      exact sub_eq_zero.mp (by rw [← h0]; abel)
    refine ⟨hleft, fun x y z => ?_⟩
    rw [secondDiff_symm f x (y + z), hleft y z x, secondDiff_symm f y x, secondDiff_symm f z x]
  · rintro ⟨hleft, _⟩ x y z
    rw [thirdDiff_eq_secondDiff_sub, hleft x y z]
    abel

section Consequences

variable {f : A → M} (hf : ∀ x y z : A, thirdDiff f x y z = 0)
include hf

lemma secondDiff_add_left (x y z : A) :
    secondDiff f (x + y) z = secondDiff f x z + secondDiff f y z :=
  ((thirdDiff_eq_zero_iff_biadditive f).mp hf).1 x y z

lemma secondDiff_add_right (x y z : A) :
    secondDiff f x (y + z) = secondDiff f x y + secondDiff f x z :=
  ((thirdDiff_eq_zero_iff_biadditive f).mp hf).2 x y z

lemma secondDiff_neg_left (x y : A) : secondDiff f (-x) y = -secondDiff f x y := by
  have h := secondDiff_add_left hf (-x) x y
  rw [neg_add_cancel, secondDiff_zero_left] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma secondDiff_neg_right (x y : A) : secondDiff f x (-y) = -secondDiff f x y := by
  rw [secondDiff_symm, secondDiff_neg_left hf, secondDiff_symm]

lemma secondDiff_nsmul_left (n : ℕ) (x y : A) :
    secondDiff f (n • x) y = n • secondDiff f x y := by
  induction n with
  | zero => simp [secondDiff_zero_left]
  | succ n ih =>
    rw [add_nsmul, one_nsmul, secondDiff_add_left hf, ih, add_nsmul, one_nsmul]

lemma secondDiff_self (x : A) : secondDiff f x x = f x + f (-x) - 2 • f 0 := by
  have h := secondDiff_neg_right hf x x
  simp only [secondDiff, add_neg_cancel] at h
  have h2 := congrArg Neg.neg h
  rw [neg_neg] at h2
  dsimp only [secondDiff]
  rw [← h2, two_nsmul]
  abel

/-- **Parallelogram law** for functions with vanishing third difference. -/
theorem parallelogram_law (x y : A) :
    f (x + y) + f (x - y) = 2 • f x + f y + f (-y) - 2 • f 0 := by
  have h := secondDiff_add_right hf x y (-y)
  rw [add_neg_cancel, secondDiff_zero_right] at h
  have hsub : f (x + y) + f (x - y) - (2 • f x + f y + f (-y) - 2 • f 0) =
      secondDiff f x y + secondDiff f x (-y) := by
    simp only [secondDiff, sub_eq_add_neg, two_nsmul]
    abel
  rw [← h, sub_eq_zero] at hsub
  exact hsub

/-- **`[n]^*` formula** for `n : ℕ` (valid in any `AddCommGroup`, without 2-divisibility). -/
theorem nsmul_formula (n : ℕ) (x : A) :
    f (n • x) = (n * (n + 1) / 2) • f x + (n * (n - 1) / 2) • f (-x) -
      ((n : ℤ) ^ 2 - 1) • f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : f ((n + 1) • x) = f (n • x) + f x - f 0 + n • secondDiff f x x := by
      rw [add_nsmul, one_nsmul, ← secondDiff_nsmul_left hf n x x]
      simp only [secondDiff]
      abel
    rw [hstep, ih, secondDiff_self hf x]
    have h1 : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + 1 + n := by
      have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by norm_num)]
      omega
    have h2 : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
      cases n with
      | zero => simp
      | succ m =>
        have hmul : (m + 1 + 1) * (m + 1 + 1 - 1) = (m + 1) * m + 2 * (m + 1) := by
          have : m + 1 + 1 - 1 = m + 1 := by omega
          rw [this]; ring
        rw [hmul, Nat.add_mul_div_left _ _ (by norm_num), Nat.add_sub_cancel]
    have h3 : ((n + 1 : ℕ) : ℤ) ^ 2 - 1 = ((n : ℤ) ^ 2 - 1) + 1 + 2 * (n : ℤ) := by
      push_cast; ring
    rw [h1, h2, h3]
    simp only [← Nat.cast_smul_eq_nsmul ℤ]
    push_cast
    simp only [add_zsmul, one_zsmul, mul_zsmul, zsmul_add, zsmul_sub, two_zsmul]
    abel

/-- **`[n]^*` formula** for `n : ℤ`. -/
theorem zsmul_formula (n : ℤ) (x : A) :
    f (n • x) = (n * (n + 1) / 2) • f x + (n * (n - 1) / 2) • f (-x) -
      (n ^ 2 - 1) • f 0 := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    have h := nsmul_formula hf n x
    have h1 : ((n : ℤ) * ((n : ℤ) + 1) / 2) = ↑(n * (n + 1) / 2) := by
      norm_cast
    have h2 : ((n : ℤ) * ((n : ℤ) - 1) / 2) = ↑(n * (n - 1) / 2) := by
      cases n with
      | zero => simp
      | succ m =>
        have : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        rw [this]
        norm_cast
    rw [natCast_zsmul, h, h1, h2, natCast_zsmul, natCast_zsmul]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    subst hm
    have h := nsmul_formula hf m (-x)
    rw [neg_zsmul, natCast_zsmul, ← smul_neg, h, neg_neg]
    have h1 : (-(m : ℤ) * (-(m : ℤ) + 1) / 2) = ↑(m * (m - 1) / 2) := by
      cases m with
      | zero => simp
      | succ k =>
        have : (-((k + 1 : ℕ) : ℤ)) * (-((k + 1 : ℕ) : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
          push_cast; ring
        rw [this]
        have hk1 : k + 1 - 1 = k := by omega
        rw [hk1]
        norm_cast
    have h2 : (-(m : ℤ) * (-(m : ℤ) - 1) / 2) = ↑(m * (m + 1) / 2) := by
      have : (-(m : ℤ)) * (-(m : ℤ) - 1) = (m : ℤ) * ((m : ℤ) + 1) := by ring
      rw [this]
      norm_cast
    have h3 : (-(m : ℤ)) ^ 2 - 1 = (m : ℤ) ^ 2 - 1 := by ring
    rw [h1, h2, h3, natCast_zsmul, natCast_zsmul]
    abel

/-- Quadratic part `q(x) = f(x) + f(-x) - 2 • f(0)` and linear part `l(x) = f(x) - f(-x)`
of a function satisfying the Theorem of the Cube. -/
def quadPart (f : A → M) (x : A) : M :=
  f x + f (-x) - 2 • f 0

/-- The linear (odd) part of `f`: `l(x) = f(x) - f(-x)`. -/
def linearPart (f : A → M) (x : A) : M :=
  f x - f (-x)

theorem quadPart_parallelogram (x y : A) :
    quadPart f (x + y) + quadPart f (x - y) = 2 • quadPart f x + 2 • quadPart f y := by
  have h1 := parallelogram_law hf x y
  have h2 := parallelogram_law hf (-x) (-y)
  simp only [quadPart]
  have hneg : -x + -y = -(x + y) := by abel
  have hneg2 : -x - -y = -(x - y) := by abel
  rw [hneg, hneg2] at h2
  simp only [two_nsmul] at h1 h2 ⊢
  calc (f (x + y) + f (-(x + y)) - (f 0 + f 0)) + (f (x - y) + f (-(x - y)) - (f 0 + f 0))
      = (f (x + y) + f (x - y)) + (f (-(x + y)) + f (-(x - y))) - (f 0 + f 0 + f 0 + f 0) := by abel
    _ = (f x + f x + f y + f (-y) - (f 0 + f 0)) +
        (f (-x) + f (-x) + f (-y) + f (- -y) - (f 0 + f 0)) - (f 0 + f 0 + f 0 + f 0) := by
          rw [h1, h2]
    _ = ((f x + f (-x) - (f 0 + f 0)) + (f x + f (-x) - (f 0 + f 0))) +
        ((f y + f (-y) - (f 0 + f 0)) + (f y + f (-y) - (f 0 + f 0))) := by
          rw [neg_neg]; abel

theorem linearPart_add (x y : A) :
    linearPart f (x + y) = linearPart f x + linearPart f y := by
  have h1 := secondDiff_add_left hf x y (-x - y)
  have h2 := parallelogram_law hf x y
  have h3 := parallelogram_law hf (-x) (-y)
  -- Easier: use `secondDiff f x y - secondDiff f (-x) (-y)`!
  have hsym := secondDiff_neg_left hf x (-y)
  have hneg : secondDiff f (-x) (-y) = secondDiff f x y := by
    rw [secondDiff_neg_left hf, secondDiff_neg_right hf, neg_neg]
  simp only [secondDiff, linearPart] at hneg ⊢
  have hneg_xy : -x + -y = -(x + y) := by abel
  rw [hneg_xy] at hneg
  calc f (x + y) - f (-(x + y))
      = (f (x + y) - f x - f y + f 0) - (f (-(x + y)) - f (-x) - f (-y) + f 0) +
          ((f x - f (-x)) + (f y - f (-y))) := by abel
    _ = (f x - f (-x)) + (f y - f (-y)) := by rw [← hneg, sub_self, zero_add]

end Consequences

/-- Canonical decomposition of `2 • f` into its quadratic part, additive linear part,
and constant term. -/
theorem quadratic_linear_decomposition (f : A → M) (x : A) :
    2 • f x = quadPart f x + linearPart f x + 2 • f 0 := by
  simp only [quadPart, linearPart, two_nsmul]
  abel

end TheoremOfTheCube

end
