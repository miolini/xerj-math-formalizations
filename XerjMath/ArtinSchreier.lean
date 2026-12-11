module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Artin–Schreier theorem

This file proves the **Artin–Schreier theorem** (`Q2068227` in the Xerj Math observatory) for
fields of prime characteristic `p`:

Main results:

* `ArtinSchreier.poly`: the Artin–Schreier polynomial `X ^ p - X - C a : Polynomial K`.
* `ArtinSchreier.separable_poly`: `X ^ p - X - C a` is always separable in characteristic `p`.
* `ArtinSchreier.irreducible_iff`: **Irreducibility dichotomy** —
  `Irreducible (X ^ p - X - C a) ↔ ∀ x : K, x ^ p - x ≠ a`.
* `ArtinSchreier.splits_of_exists_root`: if `x ^ p - x = a` has a solution in `K`, then
  `X ^ p - X - C a` splits into `p` distinct linear factors `∏ k : Fin p, (X - C (x + k))`.
* `ArtinSchreier.splittingField_isGalois`, `ArtinSchreier.splittingField_finrank`,
  `ArtinSchreier.splittingField_isCyclic`: when `∀ x : K, x ^ p - x ≠ a`, the splitting field
  `L` of `X ^ p - X - C a` over `K` is a cyclic Galois extension of degree `p`.
* `ArtinSchreier.exists_artinSchreier_generator`: **Converse (Artin–Schreier characterization)** —
  every Galois extension `L / K` of prime degree `p` in characteristic `p` is generated over `K`
  by a root `α : L` of an irreducible Artin–Schreier polynomial `X ^ p - X - C a` (`a : K`),
  with a generator `σ : L ≃ₐ[K] L` satisfying `σ α = α + 1`.
-/

open Polynomial

namespace ArtinSchreier

section Basic

variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

public section

/-- The Artin–Schreier polynomial `X ^ p - X - C a : Polynomial K`. -/
noncomputable def poly (p : ℕ) (a : K) : Polynomial K :=
  X ^ p - X - C a

end

omit [CharP K p] in
private lemma natDegree_poly (hp : p.Prime) (a : K) : (poly p a).natDegree = p := by
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : (X ^ p - X : Polynomial K).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow p
    · rw [natDegree_X, natDegree_X_pow]; omega
  unfold poly
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · exact h1
  · rw [h1, natDegree_C]; omega

omit [CharP K p] in
private lemma monic_poly (hp : p.Prime) (a : K) : (poly p a).Monic := by
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : (X ^ p - X : Polynomial K).Monic := by
    refine (monic_X_pow p).sub_of_left ?_
    rw [degree_X, degree_X_pow]
    exact_mod_cast hp.one_lt
  unfold poly
  refine h1.sub_of_left ?_
  rw [degree_eq_natDegree h1.ne_zero, natDegree_sub_eq_left_of_natDegree_lt
    (by rw [natDegree_X, natDegree_X_pow]; omega), natDegree_X_pow]
  exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hp.pos)

private lemma derivative_poly (a : K) : derivative (poly p a) = -1 := by
  unfold poly
  rw [derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
    CharP.cast_eq_zero K p]
  simp

private lemma natCast_pow_char {L : Type*} [CommRing L] {p : ℕ} [CharP L p] (hp : p.Prime)
    (n : ℕ) : (n : L) ^ p = (n : L) := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => simp [zero_pow hp.ne_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_pow_char, one_pow, ih]

private lemma fin_cast_injective {L : Type*} [Ring L] {p : ℕ} [CharP L p] :
    Function.Injective (fun k : Fin p => ((k : ℕ) : L)) := by
  intro k₁ k₂ h
  dsimp only at h
  rcases lt_trichotomy (k₁ : ℕ) (k₂ : ℕ) with hlt | heq | hlt
  · exfalso
    have hsub : ((k₂ - k₁ : ℕ) : L) = 0 := by
      rw [Nat.cast_sub hlt.le, h, sub_self]
    have hdvd : p ∣ (k₂ : ℕ) - (k₁ : ℕ) := (CharP.cast_eq_zero_iff L p _).mp hsub
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  · exact Fin.ext heq
  · exfalso
    have hsub : ((k₁ - k₂ : ℕ) : L) = 0 := by
      rw [Nat.cast_sub hlt.le, h, sub_self]
    have hdvd : p ∣ (k₁ : ℕ) - (k₂ : ℕ) := (CharP.cast_eq_zero_iff L p _).mp hsub
    have := Nat.le_of_dvd (by omega) hdvd
    omega

public section

/-- Every Artin–Schreier polynomial `X ^ p - X - C a` in characteristic `p` is separable. -/
theorem separable_poly (a : K) : (poly p a).Separable := by
  rw [Polynomial.Separable]
  refine ⟨0, -1, ?_⟩
  rw [derivative_poly, zero_mul, zero_add]
  ring

/-- In any field extension `L / K` of characteristic `p`, if `α : L` is a root of
`X ^ p - X - C a`, then `X ^ p - X - C a` factors over `L` as `∏ k : Fin p, (X - C (α + k))`. -/
theorem map_poly_eq_prod {L : Type*} [Field L] [Algebra K L] (hp : p.Prime) (a : K)
    {α : L} (hα : α ^ p - α = algebraMap K L a) :
    (poly p a).map (algebraMap K L) = ∏ k : Fin p, (X - C (α + (k : L))) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : Fact p.Prime := ⟨hp⟩
  have hmonL : ((poly p a).map (algebraMap K L)).Monic := (monic_poly hp a).map _
  have hmonR : (∏ k : Fin p, (X - C (α + (k : L)))).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hdegL : ((poly p a).map (algebraMap K L)).natDegree = p := by
    rw [(monic_poly hp a).natDegree_map, natDegree_poly hp a]
  have hdegR : (∏ k : Fin p, (X - C (α + (k : L)))).natDegree = p := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hroot : ∀ k : Fin p, ((poly p a).map (algebraMap K L)).IsRoot (α + (k : L)) := by
    intro k
    rw [IsRoot, eval_map, ← aeval_def]
    simp only [poly, map_sub, map_pow, aeval_X, aeval_C]
    rw [add_pow_char, natCast_pow_char hp (k : ℕ)]
    have : α ^ p + (k : L) - (α + (k : L)) = α ^ p - α := by ring
    rw [this, hα, sub_self]
  have hinj : Function.Injective (fun k : Fin p => α + (k : L)) :=
    fun _ _ heq => fin_cast_injective (add_left_cancel heq)
  have hdvd : (∏ k : Fin p, (X - C (α + (k : L)))) ∣ (poly p a).map (algebraMap K L) := by
    refine Finset.prod_dvd_of_coprime ?_ (fun k _ => dvd_iff_isRoot.mpr (hroot k))
    intro k₁ _ k₂ _ hne
    exact pairwise_coprime_X_sub_C hinj hne
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hmonL.ne_zero hq
  have hq_deg : q.natDegree = 0 := by
    have := congrArg natDegree hq
    rw [hdegL, natDegree_mul hmonR.ne_zero hq_ne, hdegR] at this
    omega
  have hq_mon : q.Monic := by
    have := hmonL
    rw [hq, Monic, leadingCoeff_mul, hmonR.leadingCoeff, one_mul] at this
    exact this
  rw [hq, eq_one_of_monic_natDegree_zero hq_mon hq_deg, mul_one]

/-- If `x ^ p - x = a` has a solution in `K`, then `X ^ p - X - C a` factors completely over `K`
into `p` distinct linear factors. -/
theorem splits_of_exists_root (hp : p.Prime) (a : K) {x : K} (hx : x ^ p - x = a) :
    poly p a = ∏ k : Fin p, (X - C (x + (k : K))) := by
  have h := map_poly_eq_prod (K := K) (L := K) hp a (by simpa using hx)
  simpa using h

end

private lemma coeff_prod_X_sub_C {L : Type*} [CommRing L] [Nontrivial L] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → L) :
    (∏ i ∈ s, (X - C (f i))).coeff (s.card - 1) = -∑ i ∈ s, f i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp [coeff_X, coeff_C]
  | cons a s ha hs ih =>
    rw [Finset.prod_cons, Finset.card_cons, Finset.sum_cons, Nat.add_sub_cancel]
    set P : Polynomial L := ∏ i ∈ s, (X - C (f i))
    have hmon : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have hdeg : P.natDegree = s.card := by
      rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    have htop : P.coeff s.card = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
    have hsub : ((X - C (f a)) * P).coeff s.card = P.coeff (s.card - 1) - f a * P.coeff s.card := by
      rw [sub_mul, coeff_sub, coeff_C_mul]
      have hsc : ∃ m, s.card = m + 1 := Nat.exists_eq_succ_of_ne_zero hs.card_ne_zero
      obtain ⟨m, hm⟩ := hsc
      rw [hm, mul_comm X P, coeff_mul_X, Nat.add_sub_cancel]
    rw [hsub, ih, htop, mul_one]
    ring

public section

/-- **Artin–Schreier irreducibility dichotomy**: in a field `K` of prime characteristic `p`,
the polynomial `X ^ p - X - C a` is irreducible over `K` if and only if `x ^ p - x = a` has
no solution `x ∈ K`. -/
theorem irreducible_iff (hp : p.Prime) (a : K) :
    Irreducible (poly p a) ↔ ∀ x : K, x ^ p - x ≠ a := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hirr x hx
    have hfac := splits_of_exists_root hp a hx
    have hdvd : X - C x ∣ poly p a := by
      rw [hfac]
      have h0 : X - C (x + ((0 : Fin p) : K)) ∣ ∏ k : Fin p, (X - C (x + (k : K))) :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ (0 : Fin p))
      simpa using h0
    obtain ⟨q, hq⟩ := hdvd
    rcases hirr.isUnit_or_isUnit hq with hu | hu
    · have := natDegree_eq_zero_of_isUnit hu
      simp at this
    · have hq0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      have hdeg := congrArg natDegree hq
      rw [natDegree_poly hp a, natDegree_mul (X_sub_C_ne_zero x) hu.ne_zero,
        natDegree_X_sub_C, hq0] at hdeg
      have := hp.two_le
      omega
  · intro hno
    have hmon := monic_poly hp a
    have hdeg := natDegree_poly hp a
    have hp2 : 2 ≤ p := hp.two_le
    refine ⟨?_, ?_⟩
    · intro hu
      have := natDegree_eq_zero_of_isUnit hu
      omega
    · intro g h hgh
      by_contra hnot
      push Not at hnot
      obtain ⟨hg_nu, hh_nu⟩ := hnot
      have hg_ne : g ≠ 0 := by intro h0; rw [h0, zero_mul] at hgh; exact hmon.ne_zero hgh
      have hh_ne : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hgh; exact hmon.ne_zero hgh
      have hg_pos : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 =>
        hg_nu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hg_ne, h0]; rfl))
      have hh_pos : 0 < h.natDegree := Nat.pos_of_ne_zero fun h0 =>
        hh_nu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hh_ne, h0]; rfl))
      have hdeg_sum : g.natDegree + h.natDegree = p := by
        rw [← natDegree_mul hg_ne hh_ne, ← hgh, hdeg]
      have hg_lt : g.natDegree < p := by omega
      -- Normalize `g` to be monic
      let g' : Polynomial K := C g.leadingCoeff⁻¹ * g
      have hg'_mon : g'.Monic := by
        rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg_ne)]
      have hg'_deg : g'.natDegree = g.natDegree := by
        rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hg_ne))]
      have hg'_dvd : g' ∣ poly p a := by
        refine ⟨C g.leadingCoeff * h, ?_⟩
        dsimp only [g']
        rw [mul_assoc, ← mul_assoc g, mul_comm g (C g.leadingCoeff), mul_assoc, ← mul_assoc,
          ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg_ne), C_1, one_mul, hgh]
      -- Pass to the splitting field `L` of `poly p a`
      let L := (poly p a).SplittingField
      have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
      have hsplits : Splits ((poly p a).map (algebraMap K L)) :=
        SplittingField.splits (poly p a)
      have hdeg_map : ((poly p a).map (algebraMap K L)).natDegree = p := by
        rw [hmon.natDegree_map, hdeg]
      have hroots_pos : 0 < ((poly p a).map (algebraMap K L)).roots.card := by
        rw [hsplits.natDegree_eq_card_roots.symm, hdeg_map]; omega
      obtain ⟨α, hα_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hroots_pos
      have hα_root : eval α ((poly p a).map (algebraMap K L)) = 0 :=
        (mem_roots (hmon.map (algebraMap K L)).ne_zero).mp hα_mem
      have hα : α ^ p - α = algebraMap K L a := by
        rw [eval_map, ← aeval_def] at hα_root
        simp only [poly, map_sub, map_pow, aeval_X, aeval_C] at hα_root
        exact sub_eq_zero.mp hα_root
      have hprod := map_poly_eq_prod (L := L) hp a hα
      have hg'_map_dvd : g'.map (algebraMap K L) ∣ ∏ k : Fin p, (X - C (α + (k : L))) := by
        rw [← hprod]
        exact Polynomial.map_dvd (algebraMap K L) hg'_dvd
      classical
      let S : Finset (Fin p) := Finset.univ.filter fun k => (g'.map (algebraMap K L)).IsRoot (α + (k : L))
      have hinj : Function.Injective (fun k : Fin p => α + (k : L)) :=
        fun _ _ heq => fin_cast_injective (add_left_cancel heq)
      have hS_dvd : (∏ k ∈ S, (X - C (α + (k : L)))) ∣ g'.map (algebraMap K L) := by
        refine Finset.prod_dvd_of_coprime ?_ fun k hk =>
          dvd_iff_isRoot.mpr (Finset.mem_filter.mp hk).2
        intro k₁ _ k₂ _ hne
        exact pairwise_coprime_X_sub_C hinj hne
      have hg'_eq : g'.map (algebraMap K L) = ∏ k ∈ S, (X - C (α + (k : L))) := by
        obtain ⟨q, hq⟩ := hS_dvd
        have hq_dvd : q ∣ ∏ k ∈ Finset.univ \ S, (X - C (α + (k : L))) := by
          have hsplit_prod : (∏ k : Fin p, (X - C (α + (k : L)))) =
              (∏ k ∈ S, (X - C (α + (k : L)))) * ∏ k ∈ Finset.univ \ S, (X - C (α + (k : L))) := by
            rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
          rw [hsplit_prod, hq] at hg'_map_dvd
          exact (mul_dvd_mul_iff_left (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero).mp hg'_map_dvd
        have hq_deg0 : q.natDegree = 0 := by
          by_contra hq0
          have hprod_splits : Splits (∏ k ∈ Finset.univ \ S, (X - C (α + (k : L)))) :=
            Finset.prod_induction _ (fun P : Polynomial L => P.Splits) (fun _ _ h1 h2 => h1.mul h2)
              Splits.one (fun _ _ => Splits.X_sub_C _)
          have hq_splits : Splits q :=
            Splits.of_dvd hprod_splits
              (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero hq_dvd
          have hq_roots_pos : 0 < q.roots.card := by
            rw [← hq_splits.natDegree_eq_card_roots]; omega
          obtain ⟨r, hr_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hq_roots_pos
          have hr : eval r q = 0 := (mem_roots (by intro h0; rw [h0, natDegree_zero] at hq0; exact hq0 rfl)).mp hr_mem
          have hr_prod : eval r (∏ k ∈ Finset.univ \ S, (X - C (α + (k : L)))) = 0 := by
            obtain ⟨u, hu⟩ := hq_dvd
            rw [hu, eval_mul, hr, zero_mul]
          rw [eval_prod, Finset.prod_eq_zero_iff] at hr_prod
          obtain ⟨k, hk_mem, hk_eval⟩ := hr_prod
          simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hk_eval
          have hk_root : (g'.map (algebraMap K L)).IsRoot (α + (k : L)) := by
            rw [IsRoot, hq, eval_mul, ← hk_eval, hr, mul_zero]
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_root⟩
          exact (Finset.mem_sdiff.mp hk_mem).2 hkS
        have hq_mon : q.Monic := by
          have h1 := hg'_mon.map (algebraMap K L)
          have h2 : (∏ k ∈ S, (X - C (α + (k : L)))).Monic :=
            monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
          rw [hq, Monic, leadingCoeff_mul, h2.leadingCoeff, one_mul] at h1
          exact h1
        have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hq_mon hq_deg0
        rw [hq, hq1, mul_one]
      have hScard : S.card = g.natDegree := by
        have h1 : (g'.map (algebraMap K L)).natDegree = g.natDegree := by
          rw [hg'_mon.natDegree_map, hg'_deg]
        rw [hg'_eq, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _] at h1
        simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at h1
        exact h1
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hcoeff := coeff_prod_X_sub_C S hS_ne (fun k => α + (k : L))
      rw [← hg'_eq, hScard, coeff_map] at hcoeff
      have hsum_simp : ∑ k ∈ S, (α + ((k : ℕ) : L)) =
          (g.natDegree : L) * α + algebraMap K L (∑ k ∈ S, ((k : ℕ) : K)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hScard, map_sum]
        simp
      rw [hsum_simp] at hcoeff
      have hd_ne : (g.natDegree : K) ≠ 0 := by
        intro h0
        have hdvd_p : p ∣ g.natDegree := (CharP.cast_eq_zero_iff K p g.natDegree).mp h0
        have := Nat.le_of_dvd hg_pos hdvd_p
        omega
      let x : K := -((g.natDegree : K)⁻¹ * (g'.coeff (g.natDegree - 1) + ∑ k ∈ S, ((k : ℕ) : K)))
      have hx_eq : algebraMap K L x = α := by
        have hdL : (g.natDegree : L) ≠ 0 := by
          rw [show (g.natDegree : L) = algebraMap K L (g.natDegree : K) by simp]
          exact (map_ne_zero (algebraMap K L)).mpr hd_ne
        apply mul_left_cancel₀ hdL
        have h1 : (g.natDegree : L) * α =
            -(algebraMap K L (g'.coeff (g.natDegree - 1)) +
              algebraMap K L (∑ k ∈ S, ((k : ℕ) : K))) := by
          rw [hcoeff]; ring
        rw [h1]
        dsimp only [x]
        rw [map_neg, map_mul, map_inv₀, map_add,
          show (g.natDegree : L) = algebraMap K L (g.natDegree : K) by simp,
          mul_neg, ← mul_assoc, mul_inv_cancel₀ ((map_ne_zero (algebraMap K L)).mpr hd_ne), one_mul]
      have hx_root : x ^ p - x = a := by
        apply RingHom.injective (algebraMap K L)
        rw [map_sub, map_pow, hx_eq, hα]
      exact hno x hx_root

/-- The splitting field of `X ^ p - X - C a` is a Galois extension of `K`. -/
theorem splittingField_isGalois (a : K) :
    IsGalois K (poly p a).SplittingField :=
  IsGalois.of_separable_splitting_field (separable_poly a)

/-- When `∀ x : K, x ^ p - x ≠ a`, the splitting field of `X ^ p - X - C a` has degree `p`
over `K`. -/
theorem splittingField_finrank (hp : p.Prime) (a : K) (hno : ∀ x : K, x ^ p - x ≠ a) :
    Module.finrank K (poly p a).SplittingField = p := by
  let L := (poly p a).SplittingField
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hmon := monic_poly hp a
  have hdeg := natDegree_poly hp a
  have hirr : Irreducible (poly p a) := (irreducible_iff hp a).mpr hno
  have hsplits : Splits ((poly p a).map (algebraMap K L)) := SplittingField.splits (poly p a)
  have hdeg_map : ((poly p a).map (algebraMap K L)).natDegree = p := by
    rw [hmon.natDegree_map, hdeg]
  have hp2 : 2 ≤ p := hp.two_le
  have hroots_pos : 0 < ((poly p a).map (algebraMap K L)).roots.card := by
    rw [← hsplits.natDegree_eq_card_roots, hdeg_map]; omega
  obtain ⟨α, hα_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hroots_pos
  have hα_root : eval α ((poly p a).map (algebraMap K L)) = 0 :=
    (mem_roots (hmon.map (algebraMap K L)).ne_zero).mp hα_mem
  have hα : α ^ p - α = algebraMap K L a := by
    rw [eval_map, ← aeval_def] at hα_root
    simp only [poly, map_sub, map_pow, aeval_X, aeval_C] at hα_root
    exact sub_eq_zero.mp hα_root
  have haeval : aeval α (poly p a) = 0 := by
    simp only [poly, map_sub, map_pow, aeval_X, aeval_C, hα, sub_self]
  have hmin : minpoly K α = poly p a := (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm
  have htop : IntermediateField.adjoin K ({α} : Set L) = ⊤ := by
    rw [eq_top_iff]
    have hgen := SplittingField.adjoin_rootSet (poly p a)
    have hsub : (poly p a).rootSet L ⊆ (IntermediateField.adjoin K ({α} : Set L) : Set L) := by
      intro r hr
      rw [mem_rootSet_of_ne hmon.ne_zero] at hr
      have hr' : eval r ((poly p a).map (algebraMap K L)) = 0 := by rwa [eval_map, ← aeval_def]
      rw [map_poly_eq_prod hp a hα, eval_prod, Finset.prod_eq_zero_iff] at hr'
      obtain ⟨k, _, hk⟩ := hr'
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hk
      rw [hk]
      exact add_mem (IntermediateField.subset_adjoin K {α} (Set.mem_singleton α))
        (natCast_mem _ (k : ℕ))
    have hadj : Algebra.adjoin K ((poly p a).rootSet L) ≤
        (IntermediateField.adjoin K ({α} : Set L)).toSubalgebra :=
      Algebra.adjoin_le hsub
    intro x _
    have hx : x ∈ Algebra.adjoin K ((poly p a).rootSet L) := by rw [hgen]; trivial
    exact hadj hx
  have hfin : Module.finrank K (IntermediateField.adjoin K ({α} : Set L)) = p := by
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite K α), hmin, hdeg]
  have heq : Module.finrank K (IntermediateField.adjoin K ({α} : Set L)) = Module.finrank K L := by
    rw [htop]
    exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
  rw [← heq, hfin]

/-- When `∀ x : K, x ^ p - x ≠ a`, the Galois group of the splitting field of `X ^ p - X - C a`
over `K` is cyclic of order `p`. -/
theorem splittingField_isCyclic (hp : p.Prime) (a : K) (hno : ∀ x : K, x ^ p - x ≠ a) :
    IsCyclic ((poly p a).SplittingField ≃ₐ[K] (poly p a).SplittingField) ∧
      Nat.card ((poly p a).SplittingField ≃ₐ[K] (poly p a).SplittingField) = p := by
  have : IsGalois K (poly p a).SplittingField := splittingField_isGalois a
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card ((poly p a).SplittingField ≃ₐ[K] (poly p a).SplittingField) = p := by
    rw [IsGalois.card_aut_eq_finrank, splittingField_finrank hp a hno]
  exact ⟨isCyclic_of_prime_card hcard, hcard⟩

/-- **Converse of the Artin–Schreier theorem**: every Galois extension `L / K` of prime degree
`p` in characteristic `p` is generated over `K` by a root `α : L` of an irreducible
Artin–Schreier polynomial `X ^ p - X - C a` (`a : K`), and has a Galois group generator
`σ : L ≃ₐ[K] L` satisfying `σ α = α + 1`. -/
theorem exists_artinSchreier_generator {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (hp : p.Prime) (hdeg : Module.finrank K L = p) :
    ∃ (a : K) (α : L) (σ : L ≃ₐ[K] L),
      (∀ x : K, x ^ p - x ≠ a) ∧
      α ^ p - α = algebraMap K L a ∧
      IntermediateField.adjoin K ({α} : Set L) = ⊤ ∧
      σ α = α + 1 ∧
      ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (L ≃ₐ[K] L) = p := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  have : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card hcard
  obtain ⟨σ, hσ_gen⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
  have hord : orderOf σ = p := by
    rw [← hcard, orderOf_eq_card_of_forall_mem_zpowers hσ_gen]
  have hσp : σ ^ p = 1 := by rw [← hord, pow_orderOf_eq_one]
  let powEquiv : Fin p ≃ (L ≃ₐ[K] L) :=
    Equiv.ofBijective (fun k : Fin p => σ ^ (k : ℕ))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun k₁ k₂ heq => by
          have h1 : (k₁ : ℕ) % orderOf σ = (k₂ : ℕ) % orderOf σ :=
            pow_eq_pow_iff_modEq.mp heq
          rw [hord, Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at h1
          exact Fin.ext h1,
         by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩)
  have htrace_ne : ∃ c : L, Algebra.trace K L c ≠ 0 := by
    by_contra h0
    push Not at h0
    have hsum0 : ∑ τ : L ≃ₐ[K] L, (τ : L →ₗ[K] L) = 0 := by
      ext c
      simp only [LinearMap.sum_apply, AlgEquiv.toLinearMap_apply, LinearMap.zero_apply]
      have htr := trace_eq_sum_automorphisms (K := K) (L := L) c
      rw [h0 c, map_zero] at htr
      exact htr.symm
    have hind : LinearIndependent L (fun τ : L ≃ₐ[K] L => (τ : L →ₐ[K] L).toLinearMap) := by
      have h := linearIndependent_algHom_toLinearMap K L L
      exact h.comp (fun τ : L ≃ₐ[K] L => (τ : L →ₐ[K] L)) (fun τ₁ τ₂ heq => by
        ext x; exact AlgHom.congr_fun heq x)
    have hcoef := Fintype.linearIndependent_iff.mp hind (fun _ => (1 : L)) (by
      ext x
      simp only [LinearMap.sum_apply, one_smul, AlgHom.toLinearMap_apply, LinearMap.zero_apply]
      have := LinearMap.congr_fun hsum0 x
      simpa using this)
    exact one_ne_zero (hcoef 1)
  obtain ⟨c, hc_ne⟩ := htrace_ne
  let b : L := (Algebra.trace K L c)⁻¹ • c
  have hb_trace : Algebra.trace K L b = 1 := by
    dsimp only [b]
    rw [LinearMap.map_smul, smul_eq_mul, inv_mul_cancel₀ hc_ne]
  have hb_sum : ∑ k : Fin p, (σ ^ (k : ℕ)) b = 1 := by
    have htr := trace_eq_sum_automorphisms (K := K) (L := L) b
    rw [hb_trace, map_one] at htr
    rw [htr]
    exact Fintype.sum_equiv powEquiv _ _ fun k => rfl
  let α : L := -∑ k : Fin p, ((k : ℕ) : L) * (σ ^ (k : ℕ)) b
  have hσα : σ α = α + 1 := by
    have h1 : σ α = -∑ k : Fin p, ((k : ℕ) : L) * (σ ^ ((k : ℕ) + 1)) b := by
      dsimp only [α]
      rw [map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_natCast, ← AlgEquiv.mul_apply, ← pow_succ']
    have h2 : ∑ k : Fin p, ((k : ℕ) : L) * (σ ^ ((k : ℕ) + 1)) b =
        (∑ j : Fin p, ((j : ℕ) : L) * (σ ^ (j : ℕ)) b) - ∑ j : Fin p, (σ ^ (j : ℕ)) b := by
      rw [← Finset.sum_sub_distrib]
      have hp_pos : 0 < p := hp.pos
      let shift : Fin p ≃ Fin p :=
        { toFun := fun k => ⟨((k : ℕ) + 1) % p, Nat.mod_lt _ hp_pos⟩
          invFun := fun j => ⟨((j : ℕ) + (p - 1)) % p, Nat.mod_lt _ hp_pos⟩
          left_inv := fun k => by
            ext
            have := k.isLt
            dsimp only
            rw [Nat.mod_add_mod, show (k : ℕ) + 1 + (p - 1) = (k : ℕ) + p by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt this]
          right_inv := fun j => by
            ext
            have := j.isLt
            dsimp only
            rw [Nat.mod_add_mod, show (j : ℕ) + (p - 1) + 1 = (j : ℕ) + p by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt this] }
      refine Fintype.sum_equiv shift _ _ fun k => ?_
      by_cases hk : (k : ℕ) + 1 < p
      · have hval : (shift k : ℕ) = (k : ℕ) + 1 := Nat.mod_eq_of_lt hk
        rw [hval, Nat.cast_add, Nat.cast_one]
        ring
      · have hk_eq : (k : ℕ) + 1 = p := by have := k.isLt; omega
        have hval : (shift k : ℕ) = 0 := by
          change ((k : ℕ) + 1) % p = 0; rw [hk_eq, Nat.mod_self]
        rw [hval, hk_eq, hσp, pow_zero, AlgEquiv.one_apply, Nat.cast_zero, zero_mul, zero_sub]
        have hkL : ((k : ℕ) : L) = -1 := by
          have : ((k : ℕ) : L) + 1 = 0 := by
            rw [← Nat.cast_one, ← Nat.cast_add, hk_eq, CharP.cast_eq_zero L p]
          exact eq_neg_of_add_eq_zero_left this
        rw [hkL, neg_one_mul]
    rw [h1, h2, hb_sum]
    dsimp only [α]
    ring
  have hfix_σ : σ (α ^ p - α) = α ^ p - α := by
    rw [map_sub, map_pow, hσα, add_pow_char, one_pow]
    ring
  have hfix_all : ∀ τ : L ≃ₐ[K] L, τ (α ^ p - α) = α ^ p - α := by
    intro τ
    obtain ⟨m, rfl⟩ := hσ_gen τ
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      dsimp only at ih ⊢
      rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hfix_σ, ih]
    | pred n ih =>
      dsimp only at ih ⊢
      rw [zpow_sub, zpow_one, AlgEquiv.mul_apply]
      have hinv : σ⁻¹ (α ^ p - α) = α ^ p - α := by
        apply σ.injective
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hfix_σ]
      rw [hinv, ih]
  have hmem_bot : α ^ p - α ∈ (⊥ : IntermediateField K L) := by
    rw [← IsGalois.fixedField_top (F := K) (E := L)]
    intro ⟨τ, _⟩
    exact hfix_all τ
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hmem_bot
  have hα_not_K : ∀ x : K, algebraMap K L x ≠ α := by
    intro x hx
    have hfix : σ α = α := by rw [← hx, AlgEquiv.commutes]
    rw [hσα] at hfix
    have : (1 : L) = 0 := add_left_cancel (hfix.trans (add_zero α).symm)
    exact one_ne_zero this
  have hno : ∀ x : K, x ^ p - x ≠ a := by
    intro x hx
    have hfac := splits_of_exists_root hp a hx
    have hroot : eval α ((poly p a).map (algebraMap K L)) = 0 := by
      rw [eval_map, ← aeval_def]
      simp only [poly, map_sub, map_pow, aeval_X, aeval_C, ← ha, sub_self]
    rw [hfac, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at hroot
    obtain ⟨k, _, hk⟩ := hroot
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
      sub_eq_zero] at hk
    exact hα_not_K (x + (k : K)) hk.symm
  have hadj_top : IntermediateField.adjoin K ({α} : Set L) = ⊤ := by
    have hmin : minpoly K α = poly p a :=
      (minpoly.eq_of_irreducible_of_monic ((irreducible_iff hp a).mpr hno)
        (by simp only [poly, map_sub, map_pow, aeval_X, aeval_C, ← ha, sub_self])
        (monic_poly hp a)).symm
    have hfin : Module.finrank K (IntermediateField.adjoin K ({α} : Set L)).toSubmodule = p := by
      change Module.finrank K (IntermediateField.adjoin K ({α} : Set L)) = p
      rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite K α), hmin, natDegree_poly hp a]
    have htop_sub : (IntermediateField.adjoin K ({α} : Set L)).toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfin, hdeg])
    exact SetLike.ext fun x => ⟨fun _ => trivial, fun _ => by
      change x ∈ (IntermediateField.adjoin K ({α} : Set L)).toSubmodule
      rw [htop_sub]; trivial⟩
  exact ⟨a, α, σ, hno, ha.symm, hadj_top, hσα, hσ_gen⟩

end

end Basic

end ArtinSchreier
