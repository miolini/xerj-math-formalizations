module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Impossibility of Angle Trisection

This file proves the impossibility of trisecting the `60°` (`π / 3`) angle with straightedge and
compass (`Q733081` in the Xerj Math observatory / Mathlib 1000+ list):

1. The cubic polynomial `8 * X ^ 3 - 6 * X - 1 : Polynomial ℚ` is irreducible over `ℚ` and has
   `Real.cos (Real.pi / 9)` as a root, so
   `Module.finrank ℚ (IntermediateField.adjoin ℚ {Real.cos (Real.pi / 9)}) = 3` and
   `(minpoly ℚ (Real.cos (Real.pi / 9))).natDegree = 3`.
2. **Wantzel's theorem**: every real number `α` lying in a finite tower of quadratic extensions of
   `ℚ` inside `ℝ` (`AngleTrisection.IsConstructible α`) is algebraic over `ℚ` and satisfies
   `∃ m : ℕ, Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) = 2 ^ m`.
3. **Impossibility of angle trisection**: `¬ AngleTrisection.IsConstructible (Real.cos (Real.pi / 9))`.
-/

open Polynomial

namespace AngleTrisection

/-- The cubic `8 * X ^ 3 - 6 * X - 1 : Polynomial ℚ` has no rational roots. -/
private lemma no_rat_root_trisection_poly (q : ℚ) : 8 * q ^ 3 - 6 * q - 1 ≠ 0 := by
  intro hq
  set a : ℤ := q.num
  set b : ℕ := q.den
  have hb_pos : 0 < b := q.den_pos
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hcop : Nat.Coprime a.natAbs b := q.reduced
  have hq_eq : q = (a : ℚ) / (b : ℚ) := (Rat.num_div_den q).symm
  rw [hq_eq] at hq
  have hclear : (8 * (a : ℚ) ^ 3 - 6 * (a : ℚ) * (b : ℚ) ^ 2 - (b : ℚ) ^ 3) = 0 := by
    have hmul := congrArg (· * (b : ℚ) ^ 3) hq
    simp only [zero_mul] at hmul
    have h1 : (8 * ((a : ℚ) / (b : ℚ)) ^ 3 - 6 * ((a : ℚ) / (b : ℚ)) - 1) * (b : ℚ) ^ 3 =
        8 * (a : ℚ) ^ 3 - 6 * (a : ℚ) * (b : ℚ) ^ 2 - (b : ℚ) ^ 3 := by
      field_simp [hb_ne]
    rwa [h1] at hmul
  have hint : 8 * a ^ 3 - 6 * a * (b : ℤ) ^ 2 - (b : ℤ) ^ 3 = 0 := by
    exact_mod_cast hclear
  -- `a ∣ b ^ 3`, so `a.natAbs = 1`.
  have ha_dvd_b3 : a.natAbs ∣ b ^ 3 := by
    have h1 : a ∣ (b : ℤ) ^ 3 := ⟨8 * a ^ 2 - 6 * (b : ℤ) ^ 2, by linarith⟩
    exact Int.natAbs_dvd_natAbs.mpr h1
  have ha_cop_b3 : Nat.Coprime a.natAbs (b ^ 3) := hcop.pow_right 3
  have ha_abs : a.natAbs = 1 := Nat.eq_one_of_dvd_coprimes ha_cop_b3 dvd_rfl ha_dvd_b3
  -- `b ∣ 8 * a ^ 3`, so `b ∣ 8`.
  have hb_dvd_8a3 : b ∣ 8 * a.natAbs ^ 3 := by
    have h1 : (b : ℤ) ∣ 8 * a ^ 3 := ⟨6 * a * (b : ℤ) + (b : ℤ) ^ 2, by linarith⟩
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
  rw [ha_abs, one_pow, mul_one] at hb_dvd_8a3
  have ha_cases : a = 1 ∨ a = -1 := Int.natAbs_eq_iff.mp ha_abs
  have hb_le : b ≤ 8 := Nat.le_of_dvd (by decide) hb_dvd_8a3
  rcases ha_cases with ha1 | ha1 <;> rw [ha1] at hint <;> interval_cases b <;> norm_num at hint

/-- Helper: a subfield of `ℝ` containing `K` and `r` (with `r ^ 2 ∈ K`) is spanned by `{1, r}`
over `K`. -/
private lemma mem_adjoin_eq_add_mul {K : IntermediateField ℚ ℝ} {r : ℝ} (hr : r ^ 2 ∈ K)
    {x : ℝ} (hx : x ∈ IntermediateField.adjoin ℚ (insert r (K : Set ℝ))) :
    ∃ a b : K, x = (a : ℝ) + (b : ℝ) * r := by
  let S : Set ℝ := {y : ℝ | ∃ a b : K, y = (a : ℝ) + (b : ℝ) * r}
  have hS_sub : IntermediateField.adjoin ℚ (insert r (K : Set ℝ)) ≤
      ({ carrier := S
         add_mem' := by
           rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
           exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
         zero_mem' := ⟨0, 0, by simp⟩
         mul_mem' := by
           rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
           exact ⟨a₁ * a₂ + b₁ * b₂ * ⟨r ^ 2, hr⟩, a₁ * b₂ + b₁ * a₂, by push_cast; ring⟩
         one_mem' := ⟨1, 0, by simp⟩
         inv_mem' := by
           rintro y ⟨a, b, rfl⟩
           by_cases hy : (a : ℝ) + (b : ℝ) * r = 0
           · rw [hy, inv_zero]; exact ⟨0, 0, by simp⟩
           · by_cases hconj : (a : ℝ) - (b : ℝ) * r = 0
             · -- Then `a = b * r`, so `a + b * r = 2 * a ≠ 0` and `(a + b * r)⁻¹ ∈ K`.
               have h2a : (a : ℝ) + (b : ℝ) * r = 2 * (a : ℝ) := by linarith
               rw [h2a]
               refine ⟨(2 * a)⁻¹, 0, ?_⟩
               simp only [ZeroMemClass.coe_zero, zero_mul, add_zero]
               push_cast
               rfl
             · -- Rationalize the denominator `d = a^2 - b^2 * r^2 ∈ K`, `d ≠ 0`.
               let d : K := a ^ 2 - b ^ 2 * ⟨r ^ 2, hr⟩
               have hd : (d : ℝ) ≠ 0 := by
                 have hprod : (d : ℝ) = ((a : ℝ) + (b : ℝ) * r) * ((a : ℝ) - (b : ℝ) * r) := by
                   simp only [d]; push_cast; ring
                 rw [hprod]
                 exact mul_ne_zero hy hconj
               refine ⟨a * d⁻¹, -(b * d⁻¹), ?_⟩
               have hprod : (d : ℝ) = ((a : ℝ) + (b : ℝ) * r) * ((a : ℝ) - (b : ℝ) * r) := by
                 simp only [d]; push_cast; ring
               push_cast
               field_simp [hy, hd]
               linarith
         algebraMap_mem' := fun q => ⟨algebraMap ℚ K q, 0, by simp⟩ } : IntermediateField ℚ ℝ) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (rfl | hy)
    · exact ⟨0, 1, by simp⟩
    · exact ⟨⟨y, hy⟩, 0, by simp⟩
  exact hS_sub hx

end AngleTrisection

public section

namespace AngleTrisection

/-- The cubic polynomial `8 * X ^ 3 - 6 * X - 1` over `ℚ` governing the trisection of `π / 3`. -/
noncomputable def trisectionPoly : Polynomial ℚ :=
  C 8 * X ^ 3 - C 6 * X - C 1

/-- `trisectionPoly` has degree `3`. -/
theorem natDegree_trisectionPoly : trisectionPoly.natDegree = 3 := by
  unfold trisectionPoly
  compute_degree!

/-- `trisectionPoly` is irreducible over `ℚ`. -/
theorem irreducible_trisectionPoly : Irreducible trisectionPoly := by
  have hdeg : trisectionPoly.natDegree = 3 := natDegree_trisectionPoly
  have hne : trisectionPoly ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := fun h => hne (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hne (by rw [hab, h, mul_zero])
    have hdeg_sum : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (Polynomial.degree_eq_natDegree ha0 |>.trans (by simp [ha])))
    · by_cases hb : b.natDegree = 0
      · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (Polynomial.degree_eq_natDegree hb0 |>.trans (by simp [hb])))
      · -- One of `a, b` has degree 1, hence a root `q : ℚ`, contradicting `no_rat_root_trisection_poly`.
        exfalso
        have hlin : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        obtain ⟨q, hq⟩ : ∃ q : ℚ, trisectionPoly.eval q = 0 := by
          rcases hlin with ha1 | hb1
          · obtain ⟨q, hq⟩ := Polynomial.exists_root_of_degree_eq_one
              ((Polynomial.degree_eq_natDegree ha0).trans (by simp [ha1]))
            exact ⟨q, by rw [hab, eval_mul, Polynomial.IsRoot.def.mp hq, zero_mul]⟩
          · obtain ⟨q, hq⟩ := Polynomial.exists_root_of_degree_eq_one
              ((Polynomial.degree_eq_natDegree hb0).trans (by simp [hb1]))
            exact ⟨q, by rw [hab, eval_mul, Polynomial.IsRoot.def.mp hq, mul_zero]⟩
        have hval : trisectionPoly.eval q = 8 * q ^ 3 - 6 * q - 1 := by
          simp [trisectionPoly]
        rw [hval] at hq
        exact no_rat_root_trisection_poly q hq

/-- `Real.cos (Real.pi / 9)` is a root of `trisectionPoly` (via `cos (3 * θ) = 4 cos³ θ - 3 cos θ`). -/
theorem aeval_cos_pi_div_nine :
    Polynomial.aeval (Real.cos (Real.pi / 9)) trisectionPoly = 0 := by
  have h3 := Real.cos_three_mul (Real.pi / 9)
  have harg : 3 * (Real.pi / 9) = Real.pi / 3 := by ring
  rw [harg, Real.cos_pi_div_three] at h3
  simp only [trisectionPoly, map_sub, map_mul, map_pow, aeval_C, aeval_X, eq_ratCast]
  norm_num
  linarith

/-- The minimal polynomial of `Real.cos (Real.pi / 9)` over `ℚ` has degree `3`. -/
theorem natDegree_minpoly_cos_pi_div_nine :
    (minpoly ℚ (Real.cos (Real.pi / 9))).natDegree = 3 := by
  let p : Polynomial ℚ := C (8⁻¹ : ℚ) * trisectionPoly
  have hp_monic : p.Monic := by
    have hlead : trisectionPoly.leadingCoeff = 8 := by
      rw [Polynomial.leadingCoeff, natDegree_trisectionPoly]
      simp [trisectionPoly, coeff_X_pow, Polynomial.coeff_one]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlead]
    norm_num
  have hp_irred : Irreducible p := by
    have hu : IsUnit (C (8⁻¹ : ℚ) : Polynomial ℚ) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
    exact (Associated.irreducible_iff ⟨hu.unit, by simp [p, mul_comm]⟩).mp
      irreducible_trisectionPoly
  have hp_root : Polynomial.aeval (Real.cos (Real.pi / 9)) p = 0 := by
    simp [p, aeval_cos_pi_div_nine]
  have hmin : minpoly ℚ (Real.cos (Real.pi / 9)) = p :=
    (minpoly.eq_of_irreducible_of_monic hp_irred hp_root hp_monic).symm
  rw [hmin]
  have hne : (C (8⁻¹ : ℚ) : Polynomial ℚ) ≠ 0 := by simp
  have htne : trisectionPoly ≠ 0 := irreducible_trisectionPoly.ne_zero
  rw [Polynomial.natDegree_mul hne htne, Polynomial.natDegree_C, zero_add, natDegree_trisectionPoly]

/-- `Real.cos (Real.pi / 9)` is integral over `ℚ`. -/
theorem isIntegral_cos_pi_div_nine : IsIntegral ℚ (Real.cos (Real.pi / 9)) := by
  refine ⟨C (8⁻¹ : ℚ) * trisectionPoly, ?_, ?_⟩
  · have hlead : trisectionPoly.leadingCoeff = 8 := by
      rw [Polynomial.leadingCoeff, natDegree_trisectionPoly]
      simp [trisectionPoly, coeff_X_pow, Polynomial.coeff_one]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlead]
    norm_num
  · rw [Polynomial.eval₂_mul]
    have h0 : Polynomial.eval₂ (algebraMap ℚ ℝ) (Real.cos (Real.pi / 9)) trisectionPoly = 0 :=
      aeval_cos_pi_div_nine
    rw [h0, mul_zero]

/-- `[ℚ(cos(π / 9)) : ℚ] = 3`. -/
theorem finrank_adjoin_cos_pi_div_nine :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({Real.cos (Real.pi / 9)} : Set ℝ)) = 3 := by
  rw [IntermediateField.adjoin.finrank isIntegral_cos_pi_div_nine, natDegree_minpoly_cos_pi_div_nine]

/-- An intermediate field `K` of `ℝ / ℚ` is a *quadratic tower* if it is obtained from `ℚ` by
finitely many adjunctions of square roots (`r ^ 2 ∈ K`). -/
inductive IsQuadraticTower : IntermediateField ℚ ℝ → Prop
  | bot : IsQuadraticTower ⊥
  | adjoin_sqrt {K : IntermediateField ℚ ℝ} (hK : IsQuadraticTower K) {r : ℝ} (hr : r ^ 2 ∈ K) :
      IsQuadraticTower (IntermediateField.adjoin ℚ (insert r (K : Set ℝ)))

/-- A real number `α : ℝ` is *constructible* (by straightedge and compass) if it lies in some
finite tower of quadratic extensions of `ℚ` inside `ℝ`. -/
def IsConstructible (α : ℝ) : Prop :=
  ∃ K : IntermediateField ℚ ℝ, IsQuadraticTower K ∧ α ∈ K

/-- Every quadratic tower `K` over `ℚ` is finite-dimensional of degree `2 ^ k` for some `k : ℕ`. -/
theorem IsQuadraticTower.finiteDimensional_and_finrank_eq_two_pow
    {K : IntermediateField ℚ ℝ} (hK : IsQuadraticTower K) :
    FiniteDimensional ℚ K ∧ ∃ k : ℕ, Module.finrank ℚ K = 2 ^ k := by
  induction hK with
  | bot =>
    refine ⟨inferInstance, 0, ?_⟩
    rw [pow_zero]
    exact IntermediateField.finrank_bot
  | @adjoin_sqrt K hK r hr ih =>
    obtain ⟨hfdK, k, hdegK⟩ := ih
    let L : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (insert r (K : Set ℝ))
    have hKL : K ≤ L := fun x hx =>
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem r hx)
    by_cases hrK : r ∈ K
    · have hLK : L = K := by
        apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]
          rintro y (rfl | hy)
          · exact hrK
          · exact hy
        · exact hKL
      change FiniteDimensional ℚ L ∧ ∃ k : ℕ, Module.finrank ℚ L = 2 ^ k
      rw [hLK]
      exact ⟨hfdK, k, hdegK⟩
    · -- `r ∉ K`, so `{1, r}` is a `K`-basis of `L` and `[L : ℚ] = 2 ^ (k + 1)`.
      let _ : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' rfl
      have hrL : r ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert r _)
      let b : Fin 2 → L := ![1, ⟨r, hrL⟩]
      have hb_indep : LinearIndependent K b := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hval : (g 0 : ℝ) + (g 1 : ℝ) * r = 0 := by
          have h := congrArg Subtype.val hg
          simp only [Fin.sum_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one,
            Algebra.smul_def] at h
          change (g 0 : ℝ) * 1 + (g 1 : ℝ) * r = 0 at h
          linarith
        have hg1 : g 1 = 0 := by
          by_contra h1
          have h1R : (g 1 : ℝ) ≠ 0 := fun h => h1 (Subtype.ext h)
          have hr_eq : r = -((g 0 : ℝ) / (g 1 : ℝ)) := by
            field_simp [h1R]
            linarith
          have hr_in : r ∈ K := by
            rw [hr_eq]
            exact K.neg_mem (K.div_mem (g 0).2 (g 1).2)
          exact hrK hr_in
        have hg0 : g 0 = 0 := by
          rw [hg1] at hval
          simp only [ZeroMemClass.coe_zero, zero_mul, add_zero] at hval
          exact Subtype.ext hval
        intro i
        fin_cases i
        · exact hg0
        · exact hg1
      have hb_span : Submodule.span K (Set.range b) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨a₀, a₁, hx⟩ := AngleTrisection.mem_adjoin_eq_add_mul hr x.2
        have hxL : x = a₀ • b 0 + a₁ • b 1 := by
          apply Subtype.ext
          simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def]
          change (x : ℝ) = (a₀ : ℝ) * 1 + (a₁ : ℝ) * r
          linarith
        rw [hxL]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      let basisKL : Module.Basis (Fin 2) K L := Module.Basis.mk hb_indep (le_of_eq hb_span.symm)
      have hfdKL : FiniteDimensional K L := Module.Finite.of_basis basisKL
      have hdegKL : Module.finrank K L = 2 := by
        rw [Module.finrank_eq_card_basis basisKL, Fintype.card_fin]
      have hfdL : FiniteDimensional ℚ L := Module.Finite.trans K L
      refine ⟨hfdL, k + 1, ?_⟩
      rw [← Module.finrank_mul_finrank ℚ K L, hdegK, hdegKL, pow_succ]

/-- **Wantzel's theorem**: every constructible real number `α` has degree a power of `2` over `ℚ`. -/
theorem wantzel_finrank_eq_two_pow {α : ℝ} (hα : IsConstructible α) :
    ∃ m : ℕ, Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℝ)) = 2 ^ m := by
  obtain ⟨K, hK, hαK⟩ := hα
  obtain ⟨hfdK, k, hdegK⟩ := hK.finiteDimensional_and_finrank_eq_two_pow
  let L : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {α}
  have hLK : L ≤ K := by
    rw [IntermediateField.adjoin_le_iff]
    simpa using hαK
  let _ : Algebra L K := (IntermediateField.inclusion hLK).toAlgebra
  have _ : IsScalarTower ℚ L K := IsScalarTower.of_algebraMap_eq' rfl
  have hdvd : Module.finrank ℚ L ∣ 2 ^ k := by
    rw [← hdegK, ← Module.finrank_mul_finrank ℚ L K]
    exact dvd_mul_right _ _
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨m, hm⟩

/-- **Impossibility of angle trisection**: `Real.cos (Real.pi / 9)` is not constructible with
straightedge and compass (so a `60°` angle cannot be trisected). -/
theorem not_isConstructible_cos_pi_div_nine :
    ¬ IsConstructible (Real.cos (Real.pi / 9)) := by
  intro h
  obtain ⟨m, hm⟩ := wantzel_finrank_eq_two_pow h
  rw [finrank_adjoin_cos_pi_div_nine] at hm
  cases m with
  | zero => norm_num at hm
  | succ k =>
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
    rw [← hm] at h2
    norm_num at h2

end AngleTrisection

end
