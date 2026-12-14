/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Bézout's Theorem (Upper Bound via Sylvester Resultant)

Over an infinite field `K`, any two coprime (`IsRelPrime`) bivariate polynomials
`F, G : MvPolynomial (Fin 2) K` have at most `F.totalDegree * G.totalDegree` common zeros in `K²`.

## Main results

* `BezoutTheorem.toPolyY`: `K`-algebra equivalence `MvPolynomial (Fin 2) K ≃ₐ[K] (K[X])[Y]`.
* `BezoutTheorem.sylvesterResultant`: the Sylvester resultant of `F` and `G` viewed in `(K[X])[Y]`.
* `BezoutTheorem.sylvesterResultant_ne_zero`: `sylvesterResultant F G ≠ 0` when `IsRelPrime F G`.
* `BezoutTheorem.natDegree_sylvesterResultant_le`:
  `(sylvesterResultant F G).natDegree ≤ F.totalDegree * G.totalDegree`.
* `BezoutTheorem.eval_sylvesterResultant_eq_zero`: every common zero `(x, y)` of `F` and `G`
  satisfies `Polynomial.eval x (sylvesterResultant F G) = 0` (when `Y`-degrees are not both zero).
* `BezoutTheorem.bezout_finset_card_le` and `BezoutTheorem.bezout_upper_bound`:
  for any infinite field `K` and `IsRelPrime F G`, the set of common zeros of `F` and `G`
  in `K × K` is finite of cardinality at most `F.totalDegree * G.totalDegree`.
-/

@[expose] public section

namespace BezoutTheorem

open MvPolynomial Polynomial

section PolyEquiv

variable {K : Type*} [Field K]

/-- View a bivariate polynomial `F : MvPolynomial (Fin 2) K` as a univariate polynomial in `Y`
over `K[X]`, mapping `X 0 ↦ C X` and `X 1 ↦ X`. -/
noncomputable def toPolyYHom (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

/-- Inverse `K`-algebra ring homomorphism from `(K[X])[Y]` back to `MvPolynomial (Fin 2) K`. -/
noncomputable def fromPolyYRingHom (K : Type*) [CommRing K] :
    Polynomial (Polynomial K) →+* MvPolynomial (Fin 2) K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

lemma fromPolyYRingHom_toPolyYHom (K : Type*) [CommRing K] (F : MvPolynomial (Fin 2) K) :
    fromPolyYRingHom K (toPolyYHom K F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [fromPolyYRingHom, toPolyYHom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · rw [map_mul, map_mul, hp]
      simp [fromPolyYRingHom, toPolyYHom]
    · rw [map_mul, map_mul, hp]
      simp [fromPolyYRingHom, toPolyYHom]

lemma toPolyYHom_fromPolyYRingHom (K : Type*) [CommRing K] (f : Polynomial (Polynomial K)) :
    toPolyYHom K (fromPolyYRingHom K f) = f := by
  have h : (toPolyYHom K).toRingHom.comp (fromPolyYRingHom K) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro p
      have hp : ((toPolyYHom K).toRingHom.comp (fromPolyYRingHom K)).comp Polynomial.C =
          Polynomial.C := by
        apply Polynomial.ringHom_ext
        · intro a; simp [fromPolyYRingHom, toPolyYHom]
        · simp [fromPolyYRingHom, toPolyYHom]
      exact RingHom.congr_fun hp p
    · simp [fromPolyYRingHom, toPolyYHom]
  exact RingHom.congr_fun h f

/-- `K`-algebra equivalence `MvPolynomial (Fin 2) K ≃ₐ[K] (K[X])[Y]`. -/
noncomputable def toPolyY (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) where
  toFun := toPolyYHom K
  invFun := fromPolyYRingHom K
  left_inv := fromPolyYRingHom_toPolyYHom K
  right_inv := toPolyYHom_fromPolyYRingHom K
  map_mul' := map_mul (toPolyYHom K)
  map_add' := map_add (toPolyYHom K)
  map_smul' r F := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, (toPolyYHom K).commutes]

@[simp] lemma toPolyY_X0 (K : Type*) [CommRing K] :
    toPolyY K (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [toPolyY, toPolyYHom]

@[simp] lemma toPolyY_X1 (K : Type*) [CommRing K] :
    toPolyY K (MvPolynomial.X 1) = Polynomial.X := by
  simp [toPolyY, toPolyYHom]

@[simp] lemma toPolyY_C (K : Type*) [CommRing K] (a : K) :
    toPolyY K (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
  simp [toPolyY, toPolyYHom, Polynomial.C_eq_algebraMap]

lemma eval_eval_toPolyY (K : Type*) [CommRing K] (F : MvPolynomial (Fin 2) K) (x y : K) :
    ((toPolyY K F).map (Polynomial.evalRingHom x)).eval y = MvPolynomial.eval ![x, y] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [hp]

lemma monomial_fin2 {K : Type*} [CommRing K] (d : Fin 2 →₀ ℕ) (a : K) :
    MvPolynomial.monomial d a =
      MvPolynomial.C a * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
  rw [MvPolynomial.monomial_eq,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_two, mul_assoc]

lemma finsupp_deg_fin2 (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  change d.sum (fun _ e => e) = d 0 + d 1
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl),
    Fin.sum_univ_two]

lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha]

lemma coeff_toPolyY_natDegree_add_le (K : Type*) [CommRing K] (F : MvPolynomial (Fin 2) K) (i : ℕ)
    (hzero : (toPolyY K F).coeff i ≠ 0) :
    ((toPolyY K F).coeff i).natDegree + i ≤ F.totalDegree := by
  have hF : F = ∑ d ∈ F.support, MvPolynomial.monomial d (F.coeff d) := F.as_sum
  have hcoeff_eq : (toPolyY K F).coeff i =
      ∑ d ∈ F.support, if d 1 = i then Polynomial.C (F.coeff d) * Polynomial.X ^ d 0 else 0 := by
    conv_lhs => rw [hF, map_sum, coeff_finset_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [monomial_fin2, map_mul, map_mul, map_pow, map_pow, toPolyY_C, toPolyY_X0, toPolyY_X1,
      ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases h1 : d 1 = i
    · simp [h1]
    · simp [h1, Ne.symm h1]
  have hi_le : i ≤ F.totalDegree := by
    by_contra! hlt
    apply hzero
    rw [hcoeff_eq]
    refine Finset.sum_eq_zero fun d hd => ?_
    have h1 : d.degree ≤ F.totalDegree := MvPolynomial.le_totalDegree hd
    rw [finsupp_deg_fin2] at h1
    rw [ite_eq_right (fun h => by omega)]
  rw [hcoeff_eq]
  refine le_trans (Nat.add_le_add_right
    (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := F.totalDegree - i) fun d hd => ?_) i) ?_
  · split_ifs with hi
    · refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      have h1 : d.degree ≤ F.totalDegree := MvPolynomial.le_totalDegree hd
      rw [finsupp_deg_fin2] at h1
      omega
    · simp
  · omega

lemma toPolyY_natDegree_le (K : Type*) [CommRing K] (F : MvPolynomial (Fin 2) K) :
    (toPolyY K F).natDegree ≤ F.totalDegree := by
  by_cases hf : toPolyY K F = 0
  · simp [hf]
  · have h := coeff_toPolyY_natDegree_add_le K F (toPolyY K F).natDegree
      (Polynomial.leadingCoeff_ne_zero.2 hf)
    omega

end PolyEquiv

section ResultantBounds

/-- The Sylvester resultant of `F, G : MvPolynomial (Fin 2) K`, viewed as univariate
polynomials in `Y` over `K[X]`. -/
noncomputable def sylvesterResultant {K : Type*} [CommRing K]
    (F G : MvPolynomial (Fin 2) K) : Polynomial K :=
  Polynomial.resultant (toPolyY K F) (toPolyY K G)
    (toPolyY K F).natDegree (toPolyY K G).natDegree

/-- If `F` and `G` are relatively prime in `MvPolynomial (Fin 2) K`, then their
Sylvester resultant in `K[X]` is nonzero. -/
theorem sylvesterResultant_ne_zero {K : Type*} [Field K] {F G : MvPolynomial (Fin 2) K}
    (hrel : IsRelPrime F G) : sylvesterResultant F G ≠ 0 := by
  let f := toPolyY K F
  let g := toPolyY K G
  have hrel_fg : IsRelPrime f g := by
    intro d hdf hdg
    have hdF : (toPolyY K).symm d ∣ F := by
      rw [← (toPolyY K).symm_apply_apply F]
      exact map_dvd (toPolyY K).symm.toRingHom hdf
    have hdG : (toPolyY K).symm d ∣ G := by
      rw [← (toPolyY K).symm_apply_apply G]
      exact map_dvd (toPolyY K).symm.toRingHom hdg
    have hu := hrel hdF hdG
    simpa using hu.map (toPolyY K).toRingHom
  let ι := algebraMap (Polynomial K) (FractionRing (Polynomial K))
  have hinj : Function.Injective ι := IsFractionRing.injective (Polynomial K) _
  have hcop : IsCoprime (f.map ι) (g.map ι) := by
    rw [← isRelPrime_iff_isCoprime]
    intro d hdf hdg
    by_cases hd0 : d = 0
    · subst hd0
      rw [zero_dvd_iff, Polynomial.map_eq_zero_iff hinj] at hdf hdg
      have hu : IsUnit (0 : Polynomial (Polynomial K)) := hrel_fg (by rw [hdf]) (by rw [hdg])
      simp at hu
    let _ : NormalizedGCDMonoid (Polynomial K) := Nonempty.some inferInstance
    let d₀ := (IsLocalization.integerNormalization (nonZeroDivisors (Polynomial K)) d).primPart
    have hd₀_prim : d₀.IsPrimitive := Polynomial.isPrimitive_primPart _
    obtain ⟨c, hc0, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial K)) d
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hc
    have hd₀_assoc : d₀.map ι ∣ d := by
      have hc_eq : Polynomial.C (ι c) * d =
          Polynomial.C (ι (IsLocalization.integerNormalization (nonZeroDivisors (Polynomial K)) d).content) * d₀.map ι := by
        conv_lhs => rw [← hc]
        conv_lhs => rw [(IsLocalization.integerNormalization (nonZeroDivisors (Polynomial K)) d).eq_C_content_mul_primPart]
        rw [Polynomial.map_mul, Polynomial.map_C]
      have hιc_ne : ι c ≠ 0 :=
        fun h => nonZeroDivisors.ne_zero hc0 ((injective_iff_map_eq_zero ι).1 hinj c h)
      have hιc : Polynomial.C (ι c) ≠ 0 := by
        simpa [Polynomial.C_eq_zero] using hιc_ne
      refine ⟨Polynomial.C (ι c)⁻¹ *
        Polynomial.C (ι (IsLocalization.integerNormalization (nonZeroDivisors (Polynomial K)) d).content), ?_⟩
      apply mul_left_cancel₀ hιc
      calc Polynomial.C (ι c) * d
          = Polynomial.C (ι (IsLocalization.integerNormalization (nonZeroDivisors (Polynomial K)) d).content) *
              d₀.map ι := hc_eq
        _ = Polynomial.C (ι c) * (d₀.map ι * (Polynomial.C (ι c)⁻¹ *
              Polynomial.C (ι (IsLocalization.integerNormalization (nonZeroDivisors (Polynomial K)) d).content))) := by
            rw [← mul_assoc]
            rw [mul_comm (Polynomial.C (ι c)), mul_assoc _ (Polynomial.C (ι c)),
              ← Polynomial.C_mul, ← Polynomial.C_mul, mul_inv_cancel_left₀ hιc_ne, mul_comm]
    have hd₀_f : d₀ ∣ f := hd₀_prim.dvd_of_fraction_map_dvd_fraction_map (hd₀_assoc.trans hdf)
    have hd₀_g : d₀ ∣ g := hd₀_prim.dvd_of_fraction_map_dvd_fraction_map (hd₀_assoc.trans hdg)
    exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hd0 (hrel_fg hd₀_f hd₀_g)
  have hres_ne : Polynomial.resultant (f.map ι) (g.map ι) f.natDegree g.natDegree ≠ 0 := by
    simpa [Polynomial.natDegree_map_eq_of_injective hinj] using
      Polynomial.resultant_ne_zero (f.map ι) (g.map ι) hcop
  rw [Polynomial.resultant_map_map] at hres_ne
  intro h0
  apply hres_ne
  change ι (sylvesterResultant F G) = 0
  rw [h0, map_zero]

/-- Weighted degree bound on the Sylvester resultant:
`(sylvesterResultant F G).natDegree ≤ F.totalDegree * G.totalDegree`. -/
theorem natDegree_sylvesterResultant_le {K : Type*} [CommRing K]
    (F G : MvPolynomial (Fin 2) K) :
    (sylvesterResultant F G).natDegree ≤ F.totalDegree * G.totalDegree := by
  let f := toPolyY K F
  let g := toPolyY K G
  let d_f := f.natDegree
  let d_g := g.natDegree
  let m := F.totalDegree
  let n := G.totalDegree
  have hdf_m : d_f ≤ m := toPolyY_natDegree_le K F
  have hdg_n : d_g ≤ n := toPolyY_natDegree_le K G
  change (Matrix.det (Polynomial.sylvester f g d_f d_g)).natDegree ≤ m * n
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  by_cases hprod0 : (∏ i : Fin (d_f + d_g), Polynomial.sylvester f g d_f d_g (σ i) i) = 0
  · simp [hprod0]
  have hterm_nz : ∀ i : Fin (d_f + d_g), Polynomial.sylvester f g d_f d_g (σ i) i ≠ 0 :=
    fun i hi => hprod0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hdeg_le : (∏ i : Fin (d_f + d_g), Polynomial.sylvester f g d_f d_g (σ i) i).natDegree ≤
      ∑ i : Fin (d_f + d_g), (Polynomial.sylvester f g d_f d_g (σ i) i).natDegree :=
    Polynomial.natDegree_prod_le _ _
  -- Bound each entry's natDegree using `coeff_toPolyY_natDegree_add_le`
  have hentry : ∀ i : Fin (d_f + d_g),
      ((Polynomial.sylvester f g d_f d_g (σ i) i).natDegree : ℤ) ≤
        i.addCases (fun j₁ => (n : ℤ) + (j₁ : ℤ) - (σ i : ℤ))
          (fun j₁ => (m : ℤ) + (j₁ : ℤ) - (σ i : ℤ)) := by
    intro i
    induction i using Fin.addCases with
    | left j₁ =>
      have hnz := hterm_nz (Fin.castAdd d_g j₁)
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at hnz ⊢
      have hmem : (σ (Fin.castAdd d_g j₁) : ℕ) ∈ Set.Icc (j₁ : ℕ) (j₁ + d_g) := by
        by_contra hnot
        simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hnz
      simp only [hmem, ↓reduceIte] at hnz ⊢
      have hle := coeff_toPolyY_natDegree_add_le K G ((σ (Fin.castAdd d_g j₁) : ℕ) - j₁) hnz
      dsimp only [g]
      have hge : (j₁ : ℕ) ≤ (σ (Fin.castAdd d_g j₁) : ℕ) := hmem.1
      omega
    | right j₁ =>
      have hnz := hterm_nz (Fin.natAdd d_f j₁)
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at hnz ⊢
      have hmem : (σ (Fin.natAdd d_f j₁) : ℕ) ∈ Set.Icc (j₁ : ℕ) (j₁ + d_f) := by
        by_contra hnot
        simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hnz
      simp only [hmem, ↓reduceIte] at hnz ⊢
      have hle := coeff_toPolyY_natDegree_add_le K F ((σ (Fin.natAdd d_f j₁) : ℕ) - j₁) hnz
      dsimp only [f]
      have hge : (j₁ : ℕ) ≤ (σ (Fin.natAdd d_f j₁) : ℕ) := hmem.1
      omega
  have hsum_int : ((∏ i : Fin (d_f + d_g), Polynomial.sylvester f g d_f d_g (σ i) i).natDegree : ℤ) ≤
      (m * n : ℤ) := by
    calc ((∏ i : Fin (d_f + d_g), Polynomial.sylvester f g d_f d_g (σ i) i).natDegree : ℤ)
        ≤ ∑ i : Fin (d_f + d_g), ((Polynomial.sylvester f g d_f d_g (σ i) i).natDegree : ℤ) := by
          exact_mod_cast hdeg_le
      _ ≤ ∑ i : Fin (d_f + d_g), i.addCases (fun j₁ => (n : ℤ) + (j₁ : ℤ) - (σ i : ℤ))
            (fun j₁ => (m : ℤ) + (j₁ : ℤ) - (σ i : ℤ)) := Finset.sum_le_sum fun i _ => hentry i
      _ = (∑ j₁ : Fin d_f, ((n : ℤ) + (j₁ : ℤ))) + (∑ j₁ : Fin d_g, ((m : ℤ) + (j₁ : ℤ))) -
            ∑ i : Fin (d_f + d_g), (σ i : ℤ) := by
          simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
          ring
      _ = (d_f : ℤ) * n + (d_g : ℤ) * m - (d_f : ℤ) * d_g := by
          have hperm : ∑ i : Fin (d_f + d_g), (σ i : ℤ) = ∑ i : Fin (d_f + d_g), (i : ℤ) :=
            Equiv.sum_comp σ (fun i : Fin (d_f + d_g) => (i : ℤ))
          rw [hperm, Fin.sum_univ_add]
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Fin.val_castAdd, Fin.val_natAdd, Nat.cast_add]
          ring
      _ = (m : ℤ) * n - ((m : ℤ) - d_f) * ((n : ℤ) - d_g) := by ring
      _ ≤ (m * n : ℤ) := by
          have h1 : (0 : ℤ) ≤ (m : ℤ) - d_f := by omega
          have h2 : (0 : ℤ) ≤ (n : ℤ) - d_g := by omega
          nlinarith
  exact_mod_cast hsum_int

/-- If `p, q : K[Y]` have `p.natDegree ≤ m`, `q.natDegree ≤ n`, `0 < m + n`, and share a root `y`,
then `Polynomial.resultant p q m n = 0`. -/
lemma sum_sylvester_col_eq_eval {K : Type*} [CommRing K]
    (q : Polynomial K) {N n : ℕ} (hq : q.natDegree ≤ n) (j₁ : ℕ) (hj₁ : j₁ + n < N) (y : K) :
    (∑ i : Fin N,
      (if (i : ℕ) ∈ Set.Icc j₁ (j₁ + n) then q.coeff (i - j₁) else 0) * y ^ (i : ℕ)) =
      y ^ j₁ * q.eval y := by
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    (if i ∈ Set.Icc j₁ (j₁ + n) then q.coeff (i - j₁) else 0) * y ^ i)]
  have hsub : Finset.Icc j₁ (j₁ + n) ⊆ Finset.range N := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  swap
  · intro i _ hi
    simp only [Finset.mem_Icc, not_and, not_le] at hi
    have hnot : ¬ i ∈ Set.Icc j₁ (j₁ + n) := fun h => by
      rcases h with ⟨h1, h2⟩
      exact (hi h1).not_ge h2
    simp [hnot]
  have hcongr : ∑ i ∈ Finset.Icc j₁ (j₁ + n),
      (if i ∈ Set.Icc j₁ (j₁ + n) then q.coeff (i - j₁) else 0) * y ^ i =
      ∑ k ∈ Finset.range (n + 1), q.coeff k * y ^ (j₁ + k) := by
    refine Finset.sum_bij (fun i _ => i - j₁) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨j₁ + k, Finset.mem_Icc.2 ⟨Nat.le_add_right _ _, by omega⟩, by omega⟩
    · intro i hi
      have hi' : i ∈ Set.Icc j₁ (j₁ + n) := Finset.mem_Icc.1 hi
      simp only [hi', ↓reduceIte, Nat.add_sub_of_le hi'.1]
  rw [hcongr]
  have heval : q.eval y = ∑ k ∈ Finset.range (n + 1), q.coeff k * y ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  rw [heval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_add]
  ring

/-- If `p, q : K[Y]` have `p.natDegree ≤ m`, `q.natDegree ≤ n`, `0 < m + n`, and share a root `y`,
then `Polynomial.resultant p q m n = 0`. -/
lemma resultant_eq_zero_of_common_root {K : Type*} [Field K]
    {p q : Polynomial K} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (hmn : 0 < m + n) {y : K} (hpy : p.eval y = 0) (hqy : q.eval y = 0) :
    Polynomial.resultant p q m n = 0 := by
  let S := Polynomial.sylvester p q m n
  let v : Fin (m + n) → K := fun i => y ^ (i : ℕ)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h := congrFun h0 ⟨0, hmn⟩
    simp [v] at h
  have hmul : S.transpose.mulVec v = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    induction j using Fin.addCases with
    | left j₁ =>
      have h_eq : (∑ i : Fin (m + n), S i (Fin.castAdd n j₁) * v i) = y ^ (j₁ : ℕ) * q.eval y := by
        simpa [S, Polynomial.sylvester, v] using
          sum_sylvester_col_eq_eval q hq (j₁ : ℕ) (Nat.add_lt_add_right j₁.isLt n) y
      rw [h_eq, hqy, mul_zero]
    | right j₁ =>
      have h_eq : (∑ i : Fin (m + n), S i (Fin.natAdd m j₁) * v i) = y ^ (j₁ : ℕ) * p.eval y := by
        simpa [S, Polynomial.sylvester, v] using
          sum_sylvester_col_eq_eval p hp (j₁ : ℕ)
            ((Nat.add_lt_add_right j₁.isLt m).trans_eq (add_comm n m)) y
      rw [h_eq, hpy, mul_zero]
  have hdetT : S.transpose.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv_ne, hmul⟩
  change S.det = 0
  rwa [← Matrix.det_transpose]

/-- For every common zero `(x, y)` of `F` and `G`, if the `Y`-degrees of `F` and `G` are not both
zero, then `x` is a root of `sylvesterResultant F G`. -/
theorem eval_sylvesterResultant_eq_zero {K : Type*} [Field K]
    {F G : MvPolynomial (Fin 2) K}
    (hdeg : 0 < (toPolyY K F).natDegree + (toPolyY K G).natDegree)
    {x y : K} (hFx : MvPolynomial.eval ![x, y] F = 0) (hGx : MvPolynomial.eval ![x, y] G = 0) :
    Polynomial.eval x (sylvesterResultant F G) = 0 := by
  let f := toPolyY K F
  let g := toPolyY K G
  let ev : Polynomial K →+* K := Polynomial.evalRingHom x
  change ev (Polynomial.resultant f g f.natDegree g.natDegree) = 0
  rw [← Polynomial.resultant_map_map]
  refine resultant_eq_zero_of_common_root (Polynomial.natDegree_map_le) (Polynomial.natDegree_map_le)
    hdeg (y := y) ?_ ?_
  · dsimp only [f]; rw [eval_eval_toPolyY]; exact hFx
  · dsimp only [g]; rw [eval_eval_toPolyY]; exact hGx

end ResultantBounds

section ShearAndBezout

/-- Linear shear `K`-algebra equivalence `(X 0, X 1) ↦ (X 0 + c * X 1, X 1)`. -/
noncomputable def shearAlgEquiv {K : Type*} [CommRing K] (c : K) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1, MvPolynomial.X 1])
    (MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1, MvPolynomial.X 1])
    (by
      ext i
      fin_cases i <;> simp)
    (by
      ext i
      fin_cases i <;> simp)

lemma eval_shearAlgEquiv {K : Type*} [CommRing K] (c : K) (F : MvPolynomial (Fin 2) K) (x y : K) :
    MvPolynomial.eval ![x - c * y, y] (shearAlgEquiv c F) = MvPolynomial.eval ![x, y] F := by
  have h : (MvPolynomial.eval ![x - c * y, y]).comp (shearAlgEquiv c).toRingHom =
      MvPolynomial.eval ![x, y] := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [shearAlgEquiv]
    · intro i
      fin_cases i
      · simp [shearAlgEquiv]
      · simp [shearAlgEquiv]
  exact RingHom.congr_fun h F

lemma totalDegree_finset_sum_le {σ R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))

lemma totalDegree_X_le_one {σ R : Type*} [CommRing R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim (MvPolynomial.X i : MvPolynomial σ R) 0]
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun d hd => ?_
    rw [MvPolynomial.support_X] at hd
    have h := Finset.mem_singleton.1 hd
    subst h
    simp

lemma totalDegree_shearAlgEquiv_le {K : Type*} [CommRing K] (c : K) (F : MvPolynomial (Fin 2) K) :
    (shearAlgEquiv c F).totalDegree ≤ F.totalDegree := by
  have hF : F = ∑ d ∈ F.support, MvPolynomial.monomial d (F.coeff d) := F.as_sum
  conv_lhs => rw [hF, map_sum]
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [monomial_fin2, map_mul, map_mul, map_pow, map_pow]
  have hC_eq : shearAlgEquiv c (MvPolynomial.C (F.coeff d)) = MvPolynomial.C (F.coeff d) := by
    simp [shearAlgEquiv]
  have hC : (shearAlgEquiv c (MvPolynomial.C (F.coeff d))).totalDegree ≤ 0 := by
    rw [hC_eq]; simp
  have hX0_eq : shearAlgEquiv c (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 := by
    simp [shearAlgEquiv]
  have hX1_eq : shearAlgEquiv c (MvPolynomial.X 1) = MvPolynomial.X 1 := by
    simp [shearAlgEquiv]
  have hX0 : (shearAlgEquiv c (MvPolynomial.X 0)).totalDegree ≤ 1 := by
    rw [hX0_eq]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le_one 0) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simpa [MvPolynomial.totalDegree_C] using totalDegree_X_le_one (R := K) 1
  have hX1 : (shearAlgEquiv c (MvPolynomial.X 1)).totalDegree ≤ 1 := by
    rw [hX1_eq]
    exact totalDegree_X_le_one 1
  have h1 : (shearAlgEquiv c (MvPolynomial.C (F.coeff d)) *
      shearAlgEquiv c (MvPolynomial.X 0) ^ d 0 *
      shearAlgEquiv c (MvPolynomial.X 1) ^ d 1).totalDegree ≤
      0 + d 0 * 1 + d 1 * 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add hC ?_)) ?_
    · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hX0)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hX1)
  have hd_le : d 0 + d 1 ≤ F.totalDegree := by
    rw [← finsupp_deg_fin2 d]
    exact MvPolynomial.le_totalDegree hd
  omega

/-- **Bézout's theorem (finite set upper bound)**: over an infinite field `K`, any finite set `S`
of common zeros of two relatively prime polynomials `F, G : MvPolynomial (Fin 2) K` has
cardinality at most `F.totalDegree * G.totalDegree`. -/
theorem bezout_finset_card_le {K : Type*} [Field K] [Infinite K]
    {F G : MvPolynomial (Fin 2) K} (hrel : IsRelPrime F G)
    (S : Finset (K × K))
    (hS : ∀ p ∈ S, MvPolynomial.eval ![p.1, p.2] F = 0 ∧ MvPolynomial.eval ![p.1, p.2] G = 0) :
    S.card ≤ F.totalDegree * G.totalDegree := by
  classical
  let bad : Finset K := (S ×ˢ S).image fun pq => (pq.1.1 - pq.2.1) / (pq.1.2 - pq.2.2)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
  let F' := shearAlgEquiv c F
  let G' := shearAlgEquiv c G
  have hrel' : IsRelPrime F' G' := by
    intro d hdF hdG
    have hdF0 : (shearAlgEquiv c).symm d ∣ F := by
      rw [← (shearAlgEquiv c).symm_apply_apply F]
      exact map_dvd (shearAlgEquiv c).symm.toRingHom hdF
    have hdG0 : (shearAlgEquiv c).symm d ∣ G := by
      rw [← (shearAlgEquiv c).symm_apply_apply G]
      exact map_dvd (shearAlgEquiv c).symm.toRingHom hdG
    simpa using (hrel hdF0 hdG0).map (shearAlgEquiv c).toRingHom
  by_cases hdeg : 0 < (toPolyY K F').natDegree + (toPolyY K G').natDegree
  · let R := sylvesterResultant F' G'
    have hR_ne : R ≠ 0 := sylvesterResultant_ne_zero hrel'
    have hR_deg : R.natDegree ≤ F.totalDegree * G.totalDegree :=
      (natDegree_sylvesterResultant_le F' G').trans
        (Nat.mul_le_mul (totalDegree_shearAlgEquiv_le c F) (totalDegree_shearAlgEquiv_le c G))
    let proj : K × K → K := fun p => p.1 - c * p.2
    have hinj : Set.InjOn proj (S : Set (K × K)) := by
      intro p hp q hq hpq
      by_contra hne
      have hne_y : p.2 ≠ q.2 := by
        intro hy
        have hx : p.1 = q.1 := by
          have : p.1 - c * p.2 = q.1 - c * q.2 := hpq
          rw [hy] at this
          exact (sub_left_inj (a := c * q.2)).1 this
        exact hne (Prod.ext hx hy)
      have hc_eq : c = (p.1 - q.1) / (p.2 - q.2) := by
        rw [eq_div_iff (sub_ne_zero.2 hne_y)]
        have : p.1 - c * p.2 = q.1 - c * q.2 := hpq
        linear_combination -this
      apply hc
      rw [hc_eq]
      exact Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, rfl⟩
    have hsub : S.image proj ⊆ R.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨p, hpS, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne]
      exact eval_sylvesterResultant_eq_zero hdeg
        (by rw [eval_shearAlgEquiv]; exact (hS p hpS).1)
        (by rw [eval_shearAlgEquiv]; exact (hS p hpS).2)
    calc S.card = (S.image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' R
      _ ≤ F.totalDegree * G.totalDegree := hR_deg
  · -- Both `toPolyY K F'` and `toPolyY K G'` have `natDegree = 0`, so `F', G'` depend only on `X`
    -- and are coprime in `K[X]`, hence have no common zeros (`S = ∅`).
    have hdf0 : (toPolyY K F').natDegree = 0 := by omega
    have hdg0 : (toPolyY K G').natDegree = 0 := by omega
    let p₀ : Polynomial K := (toPolyY K F').coeff 0
    let q₀ : Polynomial K := (toPolyY K G').coeff 0
    have hf'_eq : toPolyY K F' = Polynomial.C p₀ := Polynomial.eq_C_of_natDegree_eq_zero hdf0
    have hg'_eq : toPolyY K G' = Polynomial.C q₀ := Polynomial.eq_C_of_natDegree_eq_zero hdg0
    have hrel_pq : IsRelPrime p₀ q₀ := by
      intro d hd1 hd2
      have hCd1 : Polynomial.C d ∣ toPolyY K F' := by rw [hf'_eq]; exact map_dvd Polynomial.C hd1
      have hCd2 : Polynomial.C d ∣ toPolyY K G' := by rw [hg'_eq]; exact map_dvd Polynomial.C hd2
      have hdF : (toPolyY K).symm (Polynomial.C d) ∣ F' := by
        rw [← (toPolyY K).symm_apply_apply F']
        exact map_dvd (toPolyY K).symm.toRingHom hCd1
      have hdG : (toPolyY K).symm (Polynomial.C d) ∣ G' := by
        rw [← (toPolyY K).symm_apply_apply G']
        exact map_dvd (toPolyY K).symm.toRingHom hCd2
      have hu : IsUnit (Polynomial.C d) := by
        simpa using (hrel' hdF hdG).map (toPolyY K).toRingHom
      exact Polynomial.isUnit_C.1 hu
    have hcop_pq : IsCoprime p₀ q₀ := isRelPrime_iff_isCoprime.1 hrel_pq
    obtain ⟨a, b, hab⟩ := hcop_pq
    have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ⟨x, y⟩ hpS
      have h1 : p₀.eval (x - c * y) = 0 := by
        have hFx := (hS (x, y) hpS).1
        rw [← eval_shearAlgEquiv c F x y, ← eval_eval_toPolyY] at hFx
        rwa [hf'_eq, Polynomial.map_C, Polynomial.eval_C] at hFx
      have h2 : q₀.eval (x - c * y) = 0 := by
        have hGx := (hS (x, y) hpS).2
        rw [← eval_shearAlgEquiv c G x y, ← eval_eval_toPolyY] at hGx
        rwa [hg'_eq, Polynomial.map_C, Polynomial.eval_C] at hGx
      have h10 : (1 : K) = 0 := by
        calc (1 : K) = Polynomial.eval (x - c * y) (a * p₀ + b * q₀) := by rw [hab, Polynomial.eval_one]
          _ = _ := by simp [h1, h2]
      exact one_ne_zero h10
    simp [hS_empty]

/-- **Bézout's theorem (upper bound)**: over an infinite field `K`, two relatively prime
bivariate polynomials `F, G : MvPolynomial (Fin 2) K` have finitely many common zeros in `K²`,
and at most `F.totalDegree * G.totalDegree` of them. -/
theorem bezout_upper_bound {K : Type*} [Field K] [Infinite K]
    {F G : MvPolynomial (Fin 2) K} (hrel : IsRelPrime F G) :
    let Z : Set (K × K) := {p | MvPolynomial.eval ![p.1, p.2] F = 0 ∧ MvPolynomial.eval ![p.1, p.2] G = 0}
    Z.Finite ∧ Z.ncard ≤ F.totalDegree * G.totalDegree := by
  intro Z
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (F.totalDegree * G.totalDegree + 1)
    have hle := bezout_finset_card_le hrel S (fun p hp => hSsub hp)
    omega
  refine ⟨hfin, ?_⟩
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact bezout_finset_card_le hrel hfin.toFinset fun p hp => (hfin.mem_toFinset.1 hp)

end ShearAndBezout

end BezoutTheorem

