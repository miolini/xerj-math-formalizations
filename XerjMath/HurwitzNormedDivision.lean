module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Hurwitz's Theorem (Normed Division Algebras)

This file formalizes **Hurwitz's theorem** on finite-dimensional real unital composition
(normed division) algebras:

* `HurwitzNormedDivision.conj`: conjugation `x ↦ 2 ⟪x, 1⟫ • 1 - x` on a real unital
  composition algebra.
* `HurwitzNormedDivision.IsSubalgebra`: subalgebra predicate (containing `1` and closed under
  multiplication).
* `HurwitzNormedDivision.doubling_isSubalgebra`: Cayley-Dickson orthogonal doubling of a proper
  subalgebra `B` by a unit vector `u ∈ Bᗮ` produces a subalgebra `B ⊔ B * u` of dimension
  `2 * Module.finrank ℝ B`.
* `HurwitzNormedDivision.proper_subalgebra_assoc`: any proper subalgebra `B ≠ ⊤` must be
  associative.
* `HurwitzNormedDivision.hurwitz_theorem`: for any finite-dimensional real unital non-associative
  algebra `A` with an inner product satisfying `‖x * y‖ = ‖x‖ * ‖y‖`,
  `Module.finrank ℝ A ∈ ({1, 2, 4, 8} : Set ℕ)`.
-/

noncomputable section

namespace HurwitzNormedDivision

public section

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [MulOneClass A] [LeftDistribClass A] [RightDistribClass A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]

omit [InnerProductSpace ℝ A] [LeftDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma zero_mul' (x : A) : (0 : A) * x = 0 := by
  have h : (0 : A) * x + (0 : A) * x = (0 : A) * x + 0 := by rw [← add_mul, add_zero, add_zero]
  exact add_left_cancel h

omit [InnerProductSpace ℝ A] [RightDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma mul_zero' (x : A) : x * (0 : A) = 0 := by
  have h : x * (0 : A) + x * (0 : A) = x * (0 : A) + 0 := by rw [← mul_add, add_zero, add_zero]
  exact add_left_cancel h

omit [InnerProductSpace ℝ A] [LeftDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma neg_mul' (x y : A) : (-x) * y = -(x * y) := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← add_mul, neg_add_cancel, zero_mul']

omit [InnerProductSpace ℝ A] [RightDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma mul_neg' (x y : A) : x * (-y) = -(x * y) := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← mul_add, neg_add_cancel, mul_zero']

omit [InnerProductSpace ℝ A] [LeftDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma sub_mul' (x y z : A) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, add_mul, neg_mul', ← sub_eq_add_neg]

omit [InnerProductSpace ℝ A] [RightDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma mul_sub' (x y z : A) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, mul_add, mul_neg', ← sub_eq_add_neg]

omit [InnerProductSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma neg_mul_neg' (x y : A) : (-x) * (-y) = x * y := by
  rw [neg_mul', mul_neg', neg_neg]

/-- Conjugation on a real unital composition algebra: `conj x = 2 * ⟪x, 1⟫ • 1 - x`. -/
def conj (x : A) : A :=
  (2 * inner ℝ x (1 : A)) • (1 : A) - x

/-- A subalgebra of a non-associative unital real algebra `A` (as an `ℝ`-submodule containing `1`
and closed under multiplication). -/
def IsSubalgebra (B : Submodule ℝ A) : Prop :=
  (1 : A) ∈ B ∧ ∀ x ∈ B, ∀ y ∈ B, x * y ∈ B

private lemma one_ne_zero' {A : Type*} [NormedAddCommGroup A] [MulOneClass A]
    [RightDistribClass A] [Nontrivial A] : (1 : A) ≠ 0 := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  apply hxy
  have hz : ∀ z : A, (0 : A) * z = 0 := fun z =>
    add_left_cancel (by rw [← add_mul, add_zero, add_zero] : (0 : A) * z + (0 : A) * z = (0 : A) * z + 0)
  rw [← one_mul x, ← one_mul y, h, hz, hz]

omit [InnerProductSpace ℝ A] [LeftDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma norm_one_eq_one [Nontrivial A] (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖) :
    ‖(1 : A)‖ = 1 := by
  have h1 : ‖(1 : A)‖ = ‖(1 : A)‖ * ‖(1 : A)‖ := by
    simpa only [mul_one] using h_norm 1 1
  have hne : ‖(1 : A)‖ ≠ 0 := norm_ne_zero_iff.mpr one_ne_zero'
  exact mul_left_cancel₀ hne (show ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ * 1 by rw [mul_one, ← h1])

omit [LeftDistribClass A] [RightDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma inner_mul_self_eq (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖) (x y : A) :
    inner ℝ (x * y) (x * y) = inner ℝ x x * inner ℝ y y := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    h_norm, mul_pow]

omit [LeftDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma inner_mul_left_eq (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖) (x z y : A) :
    inner ℝ (x * y) (z * y) = inner ℝ x z * ‖y‖ ^ 2 := by
  have h1 := inner_mul_self_eq h_norm (x + z) y
  have h2 := inner_mul_self_eq h_norm x y
  have h3 := inner_mul_self_eq h_norm z y
  rw [add_mul, inner_add_left, inner_add_right, inner_add_right, inner_add_left,
    inner_add_right, inner_add_right] at h1
  rw [real_inner_comm (z * y) (x * y), real_inner_comm z x] at h1
  rw [← real_inner_self_eq_norm_sq, real_inner_comm (z * y) (x * y), real_inner_comm z x]
  linarith

omit [RightDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma inner_mul_right_eq (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖) (x y w : A) :
    inner ℝ (x * y) (x * w) = ‖x‖ ^ 2 * inner ℝ y w := by
  have h1 := inner_mul_self_eq h_norm x (y + w)
  have h2 := inner_mul_self_eq h_norm x y
  have h3 := inner_mul_self_eq h_norm x w
  rw [mul_add, inner_add_left, inner_add_right, inner_add_right, inner_add_left,
    inner_add_right, inner_add_right] at h1
  rw [real_inner_comm (x * w) (x * y), real_inner_comm w y] at h1
  rw [← real_inner_self_eq_norm_sq, real_inner_comm (x * w) (x * y), real_inner_comm w y]
  linarith

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma inner_mul_polar (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖) (x z y w : A) :
    inner ℝ (x * y) (z * w) + inner ℝ (x * w) (z * y) =
      2 * inner ℝ x z * inner ℝ y w := by
  have h1 := inner_mul_left_eq h_norm x z (y + w)
  have h2 := inner_mul_left_eq h_norm x z y
  have h3 := inner_mul_left_eq h_norm x z w
  rw [mul_add, mul_add, inner_add_left, inner_add_right, inner_add_right] at h1
  rw [← real_inner_self_eq_norm_sq] at h1 h2 h3
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm y w] at h1
  linarith

omit [LeftDistribClass A] [RightDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma conj_smul (r : ℝ) (x : A) : conj (r • x) = r • conj x := by
  unfold conj
  rw [inner_smul_left, starRingEnd_apply, star_trivial, smul_sub, smul_smul, mul_left_comm 2 r]

omit [LeftDistribClass A] [RightDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma conj_add (x y : A) : conj (x + y) = conj x + conj y := by
  unfold conj
  rw [inner_add_left, mul_add, add_smul]
  abel

omit [LeftDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma conj_one [Nontrivial A] (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖) :
    conj (1 : A) = 1 := by
  unfold conj
  rw [real_inner_self_eq_norm_sq, norm_one_eq_one h_norm]
  simp [two_smul]

omit [LeftDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma conj_conj [Nontrivial A] (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖) (x : A) :
    conj (conj x) = x := by
  unfold conj
  rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_one_eq_one h_norm,
    starRingEnd_apply, star_trivial]
  simp only [one_pow, mul_one]
  module

omit [SMulCommClass ℝ A A] in
private lemma inner_mul_eq_inner_conj_mul (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖)
    (x y z : A) : inner ℝ (x * y) z = inner ℝ y (conj x * z) := by
  have h := inner_mul_polar h_norm x 1 y z
  simp only [one_mul] at h
  unfold conj
  rw [sub_mul', smul_mul_assoc, one_mul, inner_sub_right, inner_smul_right,
    real_inner_comm (x * z) y]
  linarith

omit [IsScalarTower ℝ A A] in
private lemma inner_mul_eq_inner_mul_conj (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖)
    (x y z : A) : inner ℝ (x * y) z = inner ℝ x (z * conj y) := by
  have h := inner_mul_polar h_norm x z y 1
  simp only [mul_one] at h
  unfold conj
  rw [mul_sub', mul_smul_comm, mul_one, inner_sub_right, inner_smul_right]
  linarith

omit [LeftDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma norm_conj [Nontrivial A] (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖) (x : A) :
    ‖conj x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  unfold conj
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_one_eq_one h_norm,
    real_inner_comm 1 x, starRingEnd_apply, star_trivial]
  ring

omit [SMulCommClass ℝ A A] in
private lemma mul_conj_self [Nontrivial A] (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖) (x : A) :
    x * conj x = (‖x‖ ^ 2) • (1 : A) := by
  refine ext_inner_right ℝ fun z => ?_
  rw [inner_mul_eq_inner_conj_mul h_norm]
  conv_lhs => arg 2; rw [← mul_one (conj x)]
  rw [inner_mul_right_eq h_norm, norm_conj h_norm x, inner_smul_left,
    starRingEnd_apply, star_trivial]

omit [SMulCommClass ℝ A A] in
private lemma mul_conj_mul [Nontrivial A] (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖) (x y : A) :
    x * (conj x * y) = (‖x‖ ^ 2) • y := by
  refine ext_inner_right ℝ fun z => ?_
  rw [inner_mul_eq_inner_conj_mul h_norm, inner_mul_right_eq h_norm,
    norm_conj h_norm x, inner_smul_left, starRingEnd_apply, star_trivial]

omit [IsScalarTower ℝ A A] in
private lemma mul_conj_mul_right [Nontrivial A] (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖)
    (x y : A) : (y * conj x) * x = (‖x‖ ^ 2) • y := by
  refine ext_inner_right ℝ fun z => ?_
  rw [inner_mul_eq_inner_mul_conj h_norm, inner_mul_left_eq h_norm,
    norm_conj h_norm x, inner_smul_left, starRingEnd_apply, star_trivial, mul_comm]

omit [SMulCommClass ℝ A A] in
private lemma conj_mul_pure [Nontrivial A] (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖)
    {u v : A} (hu : inner ℝ u 1 = 0) (hv : inner ℝ v 1 = 0) :
    conj (u * v) = conj v * conj u := by
  have hcu : conj u = -u := by unfold conj; rw [hu]; simp
  have hcv : conj v = -v := by unfold conj; rw [hv]; simp
  have hu2 : u * u = -((‖u‖ ^ 2) • (1 : A)) := by
    have := mul_conj_self h_norm u
    rw [hcu, mul_neg'] at this
    exact neg_eq_iff_eq_neg.mp this
  have hv2 : v * v = -((‖v‖ ^ 2) • (1 : A)) := by
    have := mul_conj_self h_norm v
    rw [hcv, mul_neg'] at this
    exact neg_eq_iff_eq_neg.mp this
  have huv_conj : conj (u + v) = -(u + v) := by
    rw [conj_add, hcu, hcv]; abel
  have huv2 : (u + v) * (u + v) = -((‖u + v‖ ^ 2) • (1 : A)) := by
    have := mul_conj_self h_norm (u + v)
    rw [huv_conj, mul_neg'] at this
    exact neg_eq_iff_eq_neg.mp this
  have h_anti : u * v + v * u = -((2 * inner ℝ u v) • (1 : A)) := by
    have h_exp : (u + v) * (u + v) = u * u + (u * v + v * u) + v * v := by
      rw [add_mul, mul_add, mul_add]; abel
    have h_norm2 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
      ring
    calc
      u * v + v * u = (u + v) * (u + v) - (u * u + v * v) := by rw [h_exp]; abel
      _ = -((‖u + v‖ ^ 2) • (1 : A)) - (-((‖u‖ ^ 2) • (1 : A)) + -((‖v‖ ^ 2) • (1 : A))) := by
          rw [huv2, hu2, hv2]
      _ = -((2 * inner ℝ u v) • (1 : A)) := by rw [h_norm2]; module
  have h_inn : inner ℝ (u * v) 1 = -inner ℝ u v := by
    rw [inner_mul_eq_inner_conj_mul h_norm, mul_one, hcu, inner_neg_right, real_inner_comm]
  rw [hcu, hcv, neg_mul_neg']
  unfold conj
  rw [h_inn]
  have h_eq : (2 * -inner ℝ u v) • (1 : A) = -((2 * inner ℝ u v) • (1 : A)) := by
    rw [mul_neg, neg_smul]
  rw [h_eq, ← h_anti]
  abel

private lemma conj_mul [Nontrivial A] (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖) (x y : A) :
    conj (x * y) = conj y * conj x := by
  let r := inner ℝ x 1
  let s := inner ℝ y 1
  let u := x - r • (1 : A)
  let v := y - s • (1 : A)
  have hu : inner ℝ u 1 = 0 := by
    dsimp [u, r]
    rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, norm_one_eq_one h_norm]
    ring
  have hv : inner ℝ v 1 = 0 := by
    dsimp [v, s]
    rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, norm_one_eq_one h_norm]
    ring
  have hx : x = r • (1 : A) + u := by simp [u]
  have hy : y = s • (1 : A) + v := by simp [v]
  have hcu : conj u = -u := by unfold conj; rw [hu]; simp
  have hcv : conj v = -v := by unfold conj; rw [hv]; simp
  have h_conj_x : conj x = r • (1 : A) - u := by
    rw [hx, conj_add, conj_smul, conj_one h_norm, hcu]; abel
  have h_conj_y : conj y = s • (1 : A) - v := by
    rw [hy, conj_add, conj_smul, conj_one h_norm, hcv]; abel
  have h_xy : x * y = (r * s) • (1 : A) + r • v + s • u + u * v := by
    rw [hx, hy, add_mul, mul_add, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
      smul_mul_assoc, one_mul, smul_smul]
    abel
  have h_lhs : conj (x * y) = (r * s) • (1 : A) - r • v - s • u + v * u := by
    rw [h_xy, conj_add, conj_add, conj_add, conj_smul, conj_smul, conj_smul,
      conj_one h_norm, hcv, hcu, conj_mul_pure h_norm hu hv, hcv, hcu, neg_mul_neg']
    simp only [smul_neg]
    abel
  have h_rhs : conj y * conj x = (r * s) • (1 : A) - r • v - s • u + v * u := by
    rw [h_conj_y, h_conj_x]
    simp only [sub_mul', mul_sub', smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [h_lhs, h_rhs]

omit [LeftDistribClass A] [RightDistribClass A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private lemma conj_mem_of_isSubalgebra {B : Submodule ℝ A} (hB : IsSubalgebra B)
    {x : A} (hx : x ∈ B) : conj x ∈ B := by
  unfold conj
  exact B.sub_mem (B.smul_mem _ hB.1) hx

omit [LeftDistribClass A] [RightDistribClass A] [SMulCommClass ℝ A A] in
/-- Right multiplication by `u` as an `ℝ`-linear map. -/
def mulRightMap (u : A) : A →ₗ[ℝ] A where
  toFun x := x * u
  map_add' x y := add_mul x y u
  map_smul' r x := smul_mul_assoc r x u

private lemma doubling_rules [Nontrivial A] (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖)
    {B : Submodule ℝ A} (hB : IsSubalgebra B) {u : A} (hu_orth : u ∈ Bᗮ) (hu_norm : ‖u‖ = 1) :
    (∀ a ∈ B, u * a = conj a * u) ∧
    (∀ a ∈ B, a * u = u * conj a) ∧
    (∀ a ∈ B, ∀ b ∈ B, (b * u) * a = (b * conj a) * u) ∧
    (∀ a ∈ B, ∀ b ∈ B, a * (b * u) = (b * a) * u) ∧
    (∀ a ∈ B, ∀ b ∈ B, (a * u) * (b * u) = -(conj b * a)) := by
  have hu1 : inner ℝ u 1 = 0 := by
    rw [real_inner_comm]
    exact hu_orth (1 : A) hB.1
  have hcu : conj u = -u := by unfold conj; rw [hu1]; simp
  have h_polar_left : ∀ a ∈ B, ∀ y : A, a * (u * y) = u * (conj a * y) := by
    intro a ha y
    have h1 := mul_conj_mul h_norm (u + a) y
    have h2 := mul_conj_mul h_norm u y
    have h3 := mul_conj_mul h_norm a y
    have hua : inner ℝ a u = 0 := hu_orth a ha
    have hau : inner ℝ u a = 0 := by rw [real_inner_comm]; exact hua
    have h_norm2 : ‖u + a‖ ^ 2 = ‖u‖ ^ 2 + ‖a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hua, hau]
      ring
    rw [conj_add, add_mul, add_mul, mul_add, mul_add, h2, h3, h_norm2, add_smul, hcu] at h1
    rw [← h2, ← h3, hcu] at h1
    have h_zero : u * (conj a * y) + a * ((-u) * y) = 0 := by
      calc
        u * (conj a * y) + a * ((-u) * y)
            = (u * ((-u) * y) + u * (conj a * y) + (a * ((-u) * y) + a * (conj a * y))) -
                (u * ((-u) * y) + a * (conj a * y)) := by abel
        _ = 0 := by rw [h1, sub_self]
    rw [neg_mul', mul_neg'] at h_zero
    exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h_zero)).symm
  have h_polar_right : ∀ a ∈ B, ∀ y : A, (y * u) * a = (y * conj a) * u := by
    intro a ha y
    have h1 := mul_conj_mul_right h_norm (u + a) y
    have h2 := mul_conj_mul_right h_norm u y
    have h3 := mul_conj_mul_right h_norm a y
    have hua : inner ℝ a u = 0 := hu_orth a ha
    have hau : inner ℝ u a = 0 := by rw [real_inner_comm]; exact hua
    have h_norm2 : ‖u + a‖ ^ 2 = ‖u‖ ^ 2 + ‖a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hua, hau]
      ring
    rw [conj_add, mul_add, mul_add, add_mul, add_mul, h2, h3, h_norm2, add_smul, hcu] at h1
    rw [← h2, ← h3, hcu] at h1
    have h_zero : (y * (-u)) * a + (y * conj a) * u = 0 := by
      calc
        (y * (-u)) * a + (y * conj a) * u
            = (y * (-u) * u + y * conj a * u + (y * (-u) * a + y * conj a * a)) -
                (y * (-u) * u + y * conj a * a) := by abel
        _ = 0 := by rw [h1, sub_self]
    rw [mul_neg', neg_mul'] at h_zero
    exact neg_add_eq_zero.mp h_zero
  have h1 : ∀ a ∈ B, u * a = conj a * u := by
    intro a ha
    have := h_polar_right a ha 1
    simpa [one_mul] using this
  have h2 : ∀ a ∈ B, a * u = u * conj a := by
    intro a ha
    have := h_polar_left a ha 1
    simpa [mul_one] using this
  have h4 : ∀ a ∈ B, ∀ b ∈ B, a * (b * u) = (b * a) * u := by
    intro a ha b hb
    rw [h2 b hb, h_polar_left a ha (conj b), ← conj_mul h_norm b a,
      ← h2 (b * a) (hB.2 b hb a ha)]
  have h5 : ∀ a ∈ B, ∀ b ∈ B, (a * u) * (b * u) = -(conj b * a) := by
    intro a ha b hb
    have h_orth_au : ∀ x ∈ B, inner ℝ (a * u) x = 0 := by
      intro x hx
      rw [inner_mul_eq_inner_conj_mul h_norm]
      have hx' : conj a * x ∈ B := hB.2 (conj a) (conj_mem_of_isSubalgebra hB ha) x hx
      rw [real_inner_comm]
      exact hu_orth _ hx'
    have h_orth_bu : ∀ x ∈ B, inner ℝ (b * u) x = 0 := by
      intro x hx
      rw [inner_mul_eq_inner_conj_mul h_norm]
      have hx' : conj b * x ∈ B := hB.2 (conj b) (conj_mem_of_isSubalgebra hB hb) x hx
      rw [real_inner_comm]
      exact hu_orth _ hx'
    have h_pol := inner_mul_polar h_norm (a * u) (conj b) (b * u) a
    rw [h_orth_au (conj b) (conj_mem_of_isSubalgebra hB hb),
      h_orth_bu a ha, mul_zero] at h_pol
    have h_au_a : (a * u) * a = (‖a‖ ^ 2) • u := by
      rw [h_polar_right a ha a, mul_conj_self h_norm a, smul_mul_assoc, one_mul]
    have h_cb_bu : conj b * (b * u) = (‖b‖ ^ 2) • u := by
      rw [h4 (conj b) (conj_mem_of_isSubalgebra hB hb) b hb,
        mul_conj_self h_norm b]
      have : b * conj b = (‖b‖ ^ 2) • (1 : A) := mul_conj_self h_norm b
      -- Wait: h4 gives conj b * (b * u) = (b * conj b) * u!
      rw [smul_mul_assoc, one_mul]
    rw [h_au_a, h_cb_bu, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one,
      starRingEnd_apply, star_trivial] at h_pol
    have h_inn : inner ℝ ((a * u) * (b * u)) (conj b * a) = -(‖a‖ ^ 2 * ‖b‖ ^ 2) := by
      linarith
    have h_sq_zero : ‖(a * u) * (b * u) + conj b * a‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      rw [real_inner_comm ((a * u) * (b * u)) (conj b * a), h_inn,
        h_norm, h_norm, h_norm, hu_norm, mul_one, mul_one, h_norm, norm_conj h_norm b]
      ring
    have h_norm_zero : ‖(a * u) * (b * u) + conj b * a‖ = 0 := by
      nlinarith [norm_nonneg ((a * u) * (b * u) + conj b * a)]
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h_norm_zero)
  exact ⟨h1, h2, fun a ha b _ => h_polar_right a ha b, h4, h5⟩

/-- **Cayley-Dickson Doubling Lemma**:
If `B` is a subalgebra of `A` and `u ∈ Bᗮ` is a unit vector, then `B ⊔ B.map (mulRightMap u)`
is a subalgebra of `A` of dimension `2 * Module.finrank ℝ B`. -/
theorem doubling_isSubalgebra [Nontrivial A] [FiniteDimensional ℝ A]
    (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖)
    {B : Submodule ℝ A} (hB : IsSubalgebra B) {u : A} (hu_orth : u ∈ Bᗮ) (hu_norm : ‖u‖ = 1) :
    IsSubalgebra (B ⊔ B.map (mulRightMap u)) ∧
      Module.finrank ℝ ↥(B ⊔ B.map (mulRightMap u)) = 2 * Module.finrank ℝ B := by
  obtain ⟨_, _, hr3, hr4, hr5⟩ := doubling_rules h_norm hB hu_orth hu_norm
  have h_sub : IsSubalgebra (B ⊔ B.map (mulRightMap u)) := by
    refine ⟨Submodule.mem_sup_left hB.1, fun x hx y hy => ?_⟩
    rw [Submodule.mem_sup] at hx hy
    rcases hx with ⟨a, ha, x', hx', rfl⟩
    rcases hy with ⟨c, hc, y', hy', rfl⟩
    rw [Submodule.mem_map] at hx' hy'
    rcases hx' with ⟨b, hb, rfl⟩
    rcases hy' with ⟨d, hd, rfl⟩
    simp only [mulRightMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [add_mul, mul_add, mul_add, hr4 a ha d hd, hr3 c hc b hb, hr5 b hb d hd]
    have h_left : a * c + -(conj d * b) ∈ B :=
      B.add_mem (hB.2 a ha c hc) (B.neg_mem (hB.2 (conj d) (conj_mem_of_isSubalgebra hB hd) b hb))
    have h_right : (d * a) * u + (b * conj c) * u ∈ B.map (mulRightMap u) := by
      rw [← add_mul]
      exact Submodule.mem_map_of_mem (B.add_mem (hB.2 d hd a ha)
        (hB.2 b hb (conj c) (conj_mem_of_isSubalgebra hB hc)))
    have h_eq : a * c + (d * a) * u + ((b * conj c) * u + -(conj d * b)) =
        (a * c + -(conj d * b)) + ((d * a) * u + (b * conj c) * u) := by abel
    rw [h_eq]
    exact Submodule.add_mem_sup h_left h_right
  have h_disj : B ⊓ B.map (mulRightMap u) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    rcases hz with ⟨hzB, hzBu⟩
    simp only [SetLike.mem_coe, Submodule.mem_map] at hzBu
    rcases hzBu with ⟨b, hb, rfl⟩
    simp only [mulRightMap, LinearMap.coe_mk, AddHom.coe_mk] at hzB ⊢
    have h_inn : inner ℝ (b * u) (b * u) = 0 := by
      rw [inner_mul_eq_inner_conj_mul h_norm]
      have := hu_orth (conj b * (b * u)) (hB.2 (conj b) (conj_mem_of_isSubalgebra hB hb) (b * u) hzB)
      rw [real_inner_comm] at this
      exact this
    rw [real_inner_self_eq_norm_sq] at h_inn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_inn)
  have h_inj : Function.Injective (mulRightMap u) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hnx : ‖x * u‖ = 0 := by simpa [mulRightMap] using congrArg norm hx
    rw [h_norm, hu_norm, mul_one, norm_eq_zero] at hnx
    exact hnx
  have h_fin_Bu : Module.finrank ℝ (B.map (mulRightMap u)) = Module.finrank ℝ B :=
    (Submodule.equivMapOfInjective (mulRightMap u) h_inj B).finrank_eq.symm
  have h_fin_sup := Submodule.finrank_sup_add_finrank_inf_eq B (B.map (mulRightMap u))
  rw [h_disj, finrank_bot, add_zero, h_fin_Bu, ← two_mul] at h_fin_sup
  exact ⟨h_sub, h_fin_sup⟩

/-- **Associativity of proper subalgebras**:
if `B` is a proper subalgebra of a finite-dimensional real unital composition algebra `A`,
then `B` is associative. -/
theorem proper_subalgebra_assoc [Nontrivial A] [FiniteDimensional ℝ A]
    (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖)
    {B : Submodule ℝ A} (hB : IsSubalgebra B) (hB_ne : B ≠ ⊤) :
    ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, (x * y) * z = x * (y * z) := by
  have h_orth_ne : Bᗮ ≠ ⊥ := fun h =>
    hB_ne (by rw [← B.orthogonal_orthogonal, h, Submodule.bot_orthogonal_eq_top])
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_orth_ne
  let u := (‖v‖⁻¹) • v
  have hu_orth : u ∈ Bᗮ := Bᗮ.smul_mem _ hv_mem
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv_ne
  obtain ⟨_, _, hr3, hr4, hr5⟩ := doubling_rules h_norm hB hu_orth hu_norm
  intro x hx y hy z hz
  let a := conj x
  let b := y
  let c := conj z
  have ha : a ∈ B := conj_mem_of_isSubalgebra hB hx
  have hc : c ∈ B := conj_mem_of_isSubalgebra hB hz
  have h_orth_pair : ∀ p ∈ B, ∀ q ∈ B, inner ℝ p (q * u) = 0 := by
    intro p hp q hq
    rw [real_inner_comm, inner_mul_eq_inner_conj_mul h_norm]
    have hp' : conj q * p ∈ B := hB.2 (conj q) (conj_mem_of_isSubalgebra hB hq) p hp
    rw [real_inner_comm]
    exact hu_orth _ hp'
  -- Compute ‖(w + b * u) * (c + a * u)‖² = ‖w + b * u‖² * ‖c + a * u‖² for any w ∈ B:
  have h_inn_eq : ∀ w ∈ B,
      inner ℝ (w * c) (conj a * b) = inner ℝ (a * w) (b * conj c) := by
    intro w hw
    have h_lhs_norm : ‖(w + b * u) * (c + a * u)‖ ^ 2 =
        ‖w * c - conj a * b‖ ^ 2 + ‖(a * w + b * conj c) * u‖ ^ 2 := by
      have h_mul : (w + b * u) * (c + a * u) =
          (w * c - conj a * b) + (a * w + b * conj c) * u := by
        rw [add_mul, mul_add, mul_add, hr4 w hw a ha, hr3 c hc b hy, hr5 b hy a ha, add_mul]
        abel
      have h_m1 : w * c - conj a * b ∈ B :=
        B.sub_mem (hB.2 w hw c hc) (hB.2 (conj a) (conj_mem_of_isSubalgebra hB ha) b hy)
      have h_m2 : a * w + b * conj c ∈ B :=
        B.add_mem (hB.2 a ha w hw) (hB.2 b hy (conj c) (conj_mem_of_isSubalgebra hB hc))
      have h_orth1 : inner ℝ (w * c - conj a * b) ((a * w + b * conj c) * u) = 0 :=
        h_orth_pair _ h_m1 _ h_m2
      have h_orth2 : inner ℝ ((a * w + b * conj c) * u) (w * c - conj a * b) = 0 := by
        rw [real_inner_comm]; exact h_orth1
      rw [h_mul, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        h_orth1, h_orth2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    have h_rhs_norm : ‖w + b * u‖ ^ 2 * ‖c + a * u‖ ^ 2 =
        (‖w‖ ^ 2 + ‖b‖ ^ 2) * (‖c‖ ^ 2 + ‖a‖ ^ 2) := by
      have hwbu : ‖w + b * u‖ ^ 2 = ‖w‖ ^ 2 + ‖b‖ ^ 2 := by
        have ho1 : inner ℝ w (b * u) = 0 := h_orth_pair w hw b hy
        have ho2 : inner ℝ (b * u) w = 0 := by rw [real_inner_comm]; exact ho1
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          ho1, ho2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h_norm, hu_norm, mul_one]
        ring
      have hcau : ‖c + a * u‖ ^ 2 = ‖c‖ ^ 2 + ‖a‖ ^ 2 := by
        have ho1 : inner ℝ c (a * u) = 0 := h_orth_pair c hc a ha
        have ho2 : inner ℝ (a * u) c = 0 := by rw [real_inner_comm]; exact ho1
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          ho1, ho2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h_norm, hu_norm, mul_one]
        ring
      rw [hwbu, hcau]
    have h_eq : ‖(w + b * u) * (c + a * u)‖ ^ 2 = ‖w + b * u‖ ^ 2 * ‖c + a * u‖ ^ 2 := by
      rw [h_norm, mul_pow]
    rw [h_lhs_norm, h_rhs_norm] at h_eq
    have h_sub : ‖w * c - conj a * b‖ ^ 2 =
        ‖w‖ ^ 2 * ‖c‖ ^ 2 + ‖a‖ ^ 2 * ‖b‖ ^ 2 - 2 * inner ℝ (w * c) (conj a * b) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (conj a * b) (w * c), h_norm, h_norm, norm_conj h_norm a]
      ring
    have h_add : ‖(a * w + b * conj c) * u‖ ^ 2 =
        ‖a‖ ^ 2 * ‖w‖ ^ 2 + ‖b‖ ^ 2 * ‖c‖ ^ 2 + 2 * inner ℝ (a * w) (b * conj c) := by
      have h_u : ‖(a * w + b * conj c) * u‖ ^ 2 = ‖a * w + b * conj c‖ ^ 2 := by
        rw [h_norm, hu_norm, mul_one]
      rw [h_u, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (b * conj c) (a * w), h_norm, h_norm, norm_conj h_norm c]
      ring
    linarith
  have h_diff_orth : ∀ w ∈ B, inner ℝ w ((conj a * b) * conj c - conj a * (b * conj c)) = 0 := by
    intro w hw
    rw [inner_sub_right, ← inner_mul_eq_inner_mul_conj h_norm w c (conj a * b),
      h_inn_eq w hw, inner_mul_eq_inner_conj_mul h_norm a w (b * conj c), sub_self]
  have h_mem : (conj a * b) * conj c - conj a * (b * conj c) ∈ B :=
    B.sub_mem (hB.2 _ (hB.2 (conj a) (conj_mem_of_isSubalgebra hB ha) b hy) _ (conj_mem_of_isSubalgebra hB hc))
      (hB.2 (conj a) (conj_mem_of_isSubalgebra hB ha) _ (hB.2 b hy (conj c) (conj_mem_of_isSubalgebra hB hc)))
  have h_zero := h_diff_orth _ h_mem
  rw [real_inner_self_eq_norm_sq] at h_zero
  have h_eq := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h_zero))
  simpa [a, b, c, conj_conj h_norm] using h_eq

/-- **Hurwitz's theorem on normed division algebras**:
for any finite-dimensional real unital non-associative algebra `A` equipped with an inner product
satisfying `‖x * y‖ = ‖x‖ * ‖y‖`, the dimension `Module.finrank ℝ A` belongs to `{1, 2, 4, 8}`. -/
theorem hurwitz_theorem [Nontrivial A] [FiniteDimensional ℝ A]
    (h_norm : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖) :
    Module.finrank ℝ A ∈ ({1, 2, 4, 8} : Set ℕ) := by
  have exists_unit_orth : ∀ {B : Submodule ℝ A}, B ≠ ⊤ → ∃ u ∈ Bᗮ, ‖u‖ = 1 := by
    intro B hB
    have h_ne : Bᗮ ≠ ⊥ := fun h =>
      hB (by rw [← B.orthogonal_orthogonal, h, Submodule.bot_orthogonal_eq_top])
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_ne
    exact ⟨(‖v‖⁻¹) • v, Bᗮ.smul_mem _ hv_mem, norm_smul_inv_norm hv_ne⟩
  have h10 : (1 : A) ≠ 0 := one_ne_zero'
  let B₀ : Submodule ℝ A := Submodule.span ℝ {(1 : A)}
  have hB₀ : IsSubalgebra B₀ := by
    refine ⟨Submodule.subset_span (Set.mem_singleton _), fun x hx y hy => ?_⟩
    rw [Submodule.mem_span_singleton] at hx hy
    rcases hx with ⟨r, rfl⟩
    rcases hy with ⟨s, rfl⟩
    rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hdim₀ : Module.finrank ℝ B₀ = 1 := finrank_span_singleton h10
  by_cases h0 : B₀ = ⊤
  · left; rw [← hdim₀, h0, finrank_top]
  obtain ⟨u₁, hu₁_orth, hu₁_norm⟩ := exists_unit_orth h0
  obtain ⟨hB₁, hdim₁⟩ := doubling_isSubalgebra h_norm hB₀ hu₁_orth hu₁_norm
  rw [hdim₀, mul_one] at hdim₁
  let B₁ := B₀ ⊔ B₀.map (mulRightMap u₁)
  by_cases h1 : B₁ = ⊤
  · right; left; dsimp only [B₁] at h1; rw [← hdim₁, h1, finrank_top]
  obtain ⟨u₂, hu₂_orth, hu₂_norm⟩ := exists_unit_orth h1
  obtain ⟨hB₂, hdim₂⟩ := doubling_isSubalgebra h_norm hB₁ hu₂_orth hu₂_norm
  rw [hdim₁] at hdim₂
  norm_num at hdim₂
  let B₂ := B₁ ⊔ B₁.map (mulRightMap u₂)
  have hu₁_mem_B₁ : u₁ ∈ B₁ := by
    refine Submodule.mem_sup_right ?_
    rw [Submodule.mem_map]
    exact ⟨1, hB₀.1, by simp [mulRightMap]⟩
  have hu₁_noncomm : u₁ * u₂ ≠ u₂ * u₁ := by
    have hu₁_pure : inner ℝ u₁ 1 = 0 := by
      rw [real_inner_comm]; exact hu₁_orth 1 hB₀.1
    have hcu₁ : conj u₁ = -u₁ := by unfold conj; rw [hu₁_pure]; simp
    obtain ⟨_, hr2, _, _, _⟩ := doubling_rules h_norm hB₁ hu₂_orth hu₂_norm
    have h_eq : u₁ * u₂ = -(u₂ * u₁) := by
      rw [hr2 u₁ hu₁_mem_B₁, hcu₁, mul_neg']
    intro h_comm
    have h_zero : (2 : ℝ) • (u₂ * u₁) = 0 := by
      have : u₂ * u₁ + u₂ * u₁ = 0 := by
        calc u₂ * u₁ + u₂ * u₁ = u₁ * u₂ + u₂ * u₁ := by rw [h_comm]
        _ = -(u₂ * u₁) + u₂ * u₁ := by rw [h_eq]
        _ = 0 := neg_add_cancel _
      simpa [two_smul] using this
    have h_prod_zero : u₂ * u₁ = 0 := by
      have := smul_eq_zero.mp h_zero
      rcases this with h2 | h0
      · norm_num at h2
      · exact h0
    have h_norm_prod : ‖u₂ * u₁‖ = 1 := by rw [h_norm, hu₂_norm, hu₁_norm, mul_one]
    rw [h_prod_zero, norm_zero] at h_norm_prod
    norm_num at h_norm_prod
  by_cases h2 : B₂ = ⊤
  · right; right; left; dsimp only [B₂] at h2; rw [← hdim₂, h2, finrank_top]
  obtain ⟨u₃, hu₃_orth, hu₃_norm⟩ := exists_unit_orth h2
  obtain ⟨hB₃, hdim₃⟩ := doubling_isSubalgebra h_norm hB₂ hu₃_orth hu₃_norm
  rw [hdim₂] at hdim₃
  norm_num at hdim₃
  let B₃ := B₂ ⊔ B₂.map (mulRightMap u₃)
  have hu₁_mem_B₂ : u₁ ∈ B₂ := Submodule.mem_sup_left hu₁_mem_B₁
  have hu₂_mem_B₂ : u₂ ∈ B₂ := by
    refine Submodule.mem_sup_right ?_
    rw [Submodule.mem_map]
    exact ⟨1, hB₁.1, by simp [mulRightMap]⟩
  have hu₁_mem_B₃ : u₁ ∈ B₃ := Submodule.mem_sup_left hu₁_mem_B₂
  have hu₂_mem_B₃ : u₂ ∈ B₃ := Submodule.mem_sup_left hu₂_mem_B₂
  have hu₃_mem_B₃ : u₃ ∈ B₃ := by
    refine Submodule.mem_sup_right ?_
    rw [Submodule.mem_map]
    exact ⟨1, hB₂.1, by simp [mulRightMap]⟩
  have h_nonassoc : (u₁ * u₂) * u₃ ≠ u₁ * (u₂ * u₃) := by
    obtain ⟨_, _, _, hr4, _⟩ := doubling_rules h_norm hB₂ hu₃_orth hu₃_norm
    rw [hr4 u₁ hu₁_mem_B₂ u₂ hu₂_mem_B₂]
    intro h_eq
    have h_diff : (u₁ * u₂ - u₂ * u₁) * u₃ = 0 := by
      rw [sub_mul', h_eq, sub_self]
    have h_norm_diff : ‖u₁ * u₂ - u₂ * u₁‖ * ‖u₃‖ = 0 := by
      rw [← h_norm, h_diff, norm_zero]
    rw [hu₃_norm, mul_one, norm_eq_zero, sub_eq_zero] at h_norm_diff
    exact hu₁_noncomm h_norm_diff
  by_cases h3 : B₃ = ⊤
  · right; right; right; dsimp only [B₃] at h3; rw [← hdim₃, h3, finrank_top]; rfl
  exfalso
  exact h_nonassoc (proper_subalgebra_assoc h_norm hB₃ h3 u₁ hu₁_mem_B₃ u₂ hu₂_mem_B₃ u₃ hu₃_mem_B₃)

end

end HurwitzNormedDivision

end
