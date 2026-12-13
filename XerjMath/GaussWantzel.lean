module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Gauss-Wantzel Theorem

This file formalizes the Gauss-Wantzel theorem on constructible regular `n`-gons.

## Main Definitions & Results

1. `IsFermatPrime p`: `p` is prime and of the form `2 ^ (2 ^ m) + 1`.
2. `HasQuadraticTower K L`: there exists a finite tower of intermediate fields
   `⊥ = F 0 ≤ F 1 ≤ ... ≤ F k = ⊤` such that each step `F i ≤ F (i + 1)` has degree `2`.
3. `totient_eq_pow_two_iff`: for `n ≥ 1`, `n.totient` is a power of `2` if and only if
   `n = 2 ^ a * ∏ p ∈ S, p` for some `a : ℕ` and some finite set `S` of Fermat primes.
4. `cyclotomic_tower_iff_totient_pow_two`: for `n ≥ 1`,
   `HasQuadraticTower ℚ (CyclotomicField n ℚ) ↔ ∃ k : ℕ, n.totient = 2 ^ k`.
5. `gauss_wantzel`: for `n ≥ 1`, `CyclotomicField n ℚ` admits a quadratic tower over `ℚ`
   if and only if `n = 2 ^ a * ∏ p ∈ S, p` for a finite set `S` of Fermat primes.
-/

public section

namespace GaussWantzel

open Polynomial

/-- A prime `p` is a Fermat prime if `p = 2 ^ (2 ^ m) + 1` for some `m : ℕ`. -/
def IsFermatPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ m : ℕ, p = 2 ^ (2 ^ m) + 1

lemma isFermatPrime_ne_two {p : ℕ} (hp : IsFermatPrime p) : p ≠ 2 := by
  rcases hp with ⟨_, m, rfl⟩
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have h2 : 2 ≤ 2 ^ (2 ^ m) := Nat.le_self_pow (by omega) 2
  omega

lemma isFermatPrime_odd {p : ℕ} (hp : IsFermatPrime p) : Odd p :=
  hp.1.odd_of_ne_two (isFermatPrime_ne_two hp)

/-- If `x ≥ 1` and `q` is odd, then `x + 1` divides `x ^ q + 1`. -/
private lemma add_one_dvd_pow_add_one_of_odd {x q : ℕ} (hq : Odd q) :
    x + 1 ∣ x ^ q + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hx : ((x : ZMod (x + 1))) = -1 := by
    have h0 : ((x + 1 : ℕ) : ZMod (x + 1)) = 0 := ZMod.natCast_self (x + 1)
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  rw [hx, hq.neg_one_pow, neg_add_cancel]

/-- An odd prime `p` such that `p - 1` is a power of `2` is a Fermat prime. -/
theorem isFermatPrime_of_prime_totient {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : p - 1 = 2 ^ k) : IsFermatPrime p := by
  refine ⟨hp, ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero] at hk
    have : p = 2 := by omega
    exact absurd this hp2
  · let m := k.factorization 2
    let q := k / 2 ^ m
    have hkq : 2 ^ m * q = k := Nat.ordProj_mul_ordCompl_eq_self k 2
    have hq_not_dvd : ¬ 2 ∣ q := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
    have hq1 : q = 1 := by
      by_contra hq_ne
      have hq_gt1 : 1 < q := by
        have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h => by
          rw [h, mul_zero] at hkq; exact hk0 hkq.symm
        omega
      let d := 2 ^ (2 ^ m) + 1
      have hd_dvd : d ∣ p := by
        have hp_eq : p = (2 ^ (2 ^ m)) ^ q + 1 := by
          have : 1 ≤ p := hp.one_lt.le
          rw [← pow_mul, hkq, ← hk]
          omega
        rw [hp_eq]
        exact add_one_dvd_pow_add_one_of_odd hq_odd
      have hd_gt1 : 1 < d := by
        have : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_pow _ 2 (by decide)
        omega
      have hd_lt : d < p := by
        have hp_eq : p = 2 ^ (2 ^ m * q) + 1 := by
          have : 1 ≤ p := hp.one_lt.le
          rw [hkq, ← hk]
          omega
        have hlt_exp : 2 ^ m < 2 ^ m * q := lt_mul_of_one_lt_right (by positivity) hq_gt1
        have hlt_pow : 2 ^ (2 ^ m) < 2 ^ (2 ^ m * q) :=
          Nat.pow_lt_pow_right (by decide) hlt_exp
        omega
      rcases hp.eq_one_or_self_of_dvd d hd_dvd with h1 | hp_eq
      · omega
      · omega
    rw [hq1, mul_one] at hkq
    rw [← hkq] at hk
    refine ⟨m, ?_⟩
    have : 1 ≤ p := hp.one_lt.le
    omega

/-- **Number-theoretic characterization of Gauss-Wantzel**: For `n ≥ 1`, `n.totient` is a
power of `2` if and only if `n` is a product of a power of `2` and distinct Fermat primes. -/
theorem totient_eq_pow_two_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ k : ℕ, n.totient = 2 ^ k) ↔
      ∃ (a : ℕ) (S : Finset ℕ), (∀ p ∈ S, IsFermatPrime p) ∧ n = 2 ^ a * ∏ p ∈ S, p := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨n.factorization 2, n.primeFactors.erase 2, ?_, ?_⟩
    · intro p hp
      have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
      have hp_ne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have ha_pos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime (by omega)
        (Nat.dvd_of_mem_primeFactors hp_mem)
      let a := n.factorization p
      let r := n / p ^ a
      have hn_eq : p ^ a * r = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hcop : Nat.Coprime (p ^ a) r := (Nat.coprime_ordCompl hp_prime (by omega)).pow_left a
      have htot_eq : n.totient = p ^ (a - 1) * (p - 1) * r.totient := by
        rw [← hn_eq, Nat.totient_mul hcop, Nat.totient_prime_pow hp_prime ha_pos]
      rw [htot_eq] at hk
      have hp_a_dvd : p ^ (a - 1) ∣ 2 ^ k := ⟨(p - 1) * r.totient, by rw [← hk]; ring⟩
      have ha1 : a = 1 := by
        by_contra hne
        have h1 : 1 ≤ a - 1 := by omega
        have hp_dvd_pow : p ∣ 2 ^ k := dvd_trans (dvd_pow_self p (by omega)) hp_a_dvd
        have hp_dvd2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow hp_dvd_pow
        exact hp_ne2 ((Nat.prime_two.eq_one_or_self_of_dvd p hp_dvd2).resolve_left hp_prime.ne_one)
      have hp_sub_dvd : p - 1 ∣ 2 ^ k := ⟨p ^ (a - 1) * r.totient, by rw [← hk]; ring⟩
      obtain ⟨r₀, -, hr₀⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp_sub_dvd
      exact isFermatPrime_of_prime_totient hp_prime hp_ne2 hr₀
    · have hfact : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
        rw [← Nat.support_factorization n]
        exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)
      have h_other : ∀ q ∈ n.primeFactors.erase 2, q ^ n.factorization q = q := by
        intro q hq
        have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
        have hq_ne2 : q ≠ 2 := Finset.ne_of_mem_erase hq
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have ha_pos : 0 < n.factorization q := Nat.Prime.factorization_pos_of_dvd hq_prime (by omega)
          (Nat.dvd_of_mem_primeFactors hq_mem)
        have hcop : Nat.Coprime (q ^ n.factorization q) (n / q ^ n.factorization q) :=
          (Nat.coprime_ordCompl hq_prime (by omega)).pow_left _
        have htot_eq : n.totient = q ^ (n.factorization q - 1) * (q - 1) *
            (n / q ^ n.factorization q).totient := by
          conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n q]
          rw [Nat.totient_mul hcop, Nat.totient_prime_pow hq_prime ha_pos]
        rw [htot_eq] at hk
        have hq_dvd : q ^ (n.factorization q - 1) ∣ 2 ^ k :=
          ⟨(q - 1) * (n / q ^ n.factorization q).totient, by rw [← hk]; ring⟩
        have hq1 : n.factorization q = 1 := by
          by_contra hne
          have h1 : 1 ≤ n.factorization q - 1 := by omega
          have hq_dvd2 : q ∣ 2 := hq_prime.dvd_of_dvd_pow (dvd_trans (dvd_pow_self q (by omega)) hq_dvd)
          exact hq_ne2 ((Nat.prime_two.eq_one_or_self_of_dvd q hq_dvd2).resolve_left hq_prime.ne_one)
        rw [hq1, pow_one]
      conv_lhs => rw [← hfact]
      by_cases h2 : 2 ∈ n.primeFactors
      · rw [← Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) h2]
        congr 1
        exact Finset.prod_congr rfl fun q hq => h_other q hq
      · have hfac2 : n.factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun hdvd => h2 (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_two, hdvd, by omega⟩))
        rw [hfac2, pow_zero, one_mul, Finset.erase_eq_of_notMem h2]
        exact Finset.prod_congr rfl fun q hq =>
          h_other q (Finset.mem_erase.mpr ⟨fun h => h2 (h ▸ hq), hq⟩)
  · rintro ⟨a, S, hS, rfl⟩
    have hcop_all : ∀ p ∈ S, Nat.Coprime (2 ^ a) p := by
      intro p hp
      exact ((Nat.Prime.coprime_iff_not_dvd (hS p hp).1).mpr fun hdvd =>
        (isFermatPrime_ne_two (hS p hp))
          ((Nat.prime_two.eq_one_or_self_of_dvd p (Nat.Prime.dvd_of_dvd_pow (hS p hp).1 hdvd)).resolve_left
            (hS p hp).1.ne_one)).symm
    have hcop_prod : Nat.Coprime (2 ^ a) (∏ p ∈ S, p) :=
      Nat.Coprime.prod_right fun p hp => hcop_all p hp
    rw [Nat.totient_mul hcop_prod]
    have h2 : ∃ k₂ : ℕ, (2 ^ a).totient = 2 ^ k₂ := by
      rcases a with _ | a
      · exact ⟨0, by simp⟩
      · exact ⟨a, by rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos a)]; simp⟩
    have hS_pow : ∀ (T : Finset ℕ), (∀ p ∈ T, IsFermatPrime p) →
        ∃ kT : ℕ, (∏ p ∈ T, p).totient = 2 ^ kT := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert p T' hp_not ih =>
        have hT' : ∀ q ∈ T', IsFermatPrime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
        have hp_ferm := hT p (Finset.mem_insert_self p T')
        have hcop_pT : Nat.Coprime p (∏ q ∈ T', q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp_ferm.1 (hT' q hq).1).mpr fun h => hp_not (h ▸ hq)
        rw [Finset.prod_insert hp_not, Nat.totient_mul hcop_pT]
        rcases hp_ferm with ⟨hp_prime, m, rfl⟩
        rcases ih hT' with ⟨kT', hkT'⟩
        refine ⟨2 ^ m + kT', ?_⟩
        rw [Nat.totient_prime hp_prime, Nat.add_sub_cancel, hkT', pow_add]
    rcases h2 with ⟨k₂, hk₂⟩
    rcases hS_pow S hS with ⟨kS, hkS⟩
    exact ⟨k₂ + kS, by rw [hk₂, hkS, pow_add]⟩

/-- A field extension `L / K` admits a quadratic tower if there is a finite chain of
intermediate fields `⊥ = F 0 ≤ F 1 ≤ ... ≤ F k = ⊤` with `[F (i + 1) : F i] = 2` for each `i`. -/
def HasQuadraticTower (K L : Type*) [Field K] [Field L] [Algebra K L] : Prop :=
  ∃ (k : ℕ) (F : Fin (k + 1) → IntermediateField K L),
    F 0 = ⊥ ∧
    F ⟨k, Nat.lt_succ_self k⟩ = ⊤ ∧
    ∃ (hmono : ∀ i : Fin k, F i.castSucc ≤ F i.succ),
      ∀ i : Fin k,
        letI : Algebra (F i.castSucc) (F i.succ) :=
          RingHom.toAlgebra (IntermediateField.inclusion (hmono i))
        Module.finrank (F i.castSucc) (F i.succ) = 2

private lemma exists_subgroup_tower_pow_two :
    ∀ (k : ℕ) (G : Type*) [Group G] [Finite G],
      Nat.card G = 2 ^ k →
      ∃ H : Fin (k + 1) → Subgroup G,
        H 0 = ⊤ ∧
        H ⟨k, Nat.lt_succ_self k⟩ = ⊥ ∧
        (∀ i : Fin k, H i.succ ≤ H i.castSucc) ∧
        (∀ i : Fin (k + 1), Nat.card (H i) = 2 ^ (k - i.1)) := by
  intro k
  induction k with
  | zero =>
    intro G _ _ hcard
    rw [pow_zero] at hcard
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard).1
    refine ⟨fun _ => ⊥, Subsingleton.elim ⊥ ⊤, rfl, fun i => Fin.elim0 i, fun i => by simp⟩
  | succ k ih =>
    intro G _ _ hcard
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdvd : 2 ^ k ∣ Nat.card G := by rw [hcard, pow_succ']; exact dvd_mul_left _ _
    obtain ⟨K, hKcard⟩ := Sylow.exists_subgroup_card_pow_prime 2 hdvd
    obtain ⟨HK, hHK0, hHKbot, hHKmono, hHKcard⟩ := ih K hKcard
    let H : Fin (k + 1 + 1) → Subgroup G := fun i =>
      if hi : i.1 = 0 then ⊤ else (HK ⟨i.1 - 1, by omega⟩).map K.subtype
    refine ⟨H, by simp [H], ?_, ?_, ?_⟩
    · simp only [H, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      have heq : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext (by change k + 1 - 1 = k; omega)
      rw [heq, hHKbot, Subgroup.map_bot]
    · intro ⟨i, hi⟩
      by_cases hi0 : i = 0
      · subst hi0
        simp [H]
      · simp only [H, Fin.val_castSucc, Fin.val_succ, hi0, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceDIte]
        have hle_HK := hHKmono ⟨i - 1, by omega⟩
        have heq1 : (⟨i + 1 - 1, by omega⟩ : Fin (k + 1)) = (⟨i - 1, by omega⟩ : Fin k).succ :=
          Fin.ext (by change i + 1 - 1 = i - 1 + 1; omega)
        have heq0 : (⟨i - 1, by omega⟩ : Fin (k + 1)) = (⟨i - 1, by omega⟩ : Fin k).castSucc := rfl
        rw [heq1, heq0]
        exact Subgroup.map_mono hle_HK
    · intro ⟨i, hi⟩
      by_cases hi0 : i = 0
      · subst hi0
        simpa [H] using hcard
      · simp only [H, hi0, ↓reduceDIte]
        have heq_card : Nat.card ((HK ⟨i - 1, by omega⟩).map K.subtype) =
            Nat.card (HK ⟨i - 1, by omega⟩) :=
          Nat.card_congr (Subgroup.equivMapOfInjective _ K.subtype K.subtype_injective).symm.toEquiv
        rw [heq_card, hHKcard ⟨i - 1, by omega⟩]
        congr 1
        change k - (i - 1) = k + 1 - i
        omega

/-- **Field-tower characterization**: For `n ≥ 1`, `CyclotomicField n ℚ` admits a
quadratic tower over `ℚ` if and only if `n.totient` is a power of `2`. -/
theorem cyclotomic_tower_iff_totient_pow_two {n : ℕ} (hn : 1 ≤ n) :
    HasQuadraticTower ℚ (CyclotomicField n ℚ) ↔ ∃ k : ℕ, n.totient = 2 ^ k := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero ((n : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  let L := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ L := CyclotomicField.isCyclotomicExtension n ℚ
  have hfin_L : Module.finrank ℚ L = n.totient :=
    IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat (by omega))
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  have : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (by rw [hfin_L]; exact Nat.totient_pos.mpr (by omega))
  constructor
  · rintro ⟨k, F, hF0, hFk, hmono, hFdeg⟩
    have hdeg : ∀ i : Fin (k + 1), Module.finrank ℚ (F i) = 2 ^ i.1 := by
      intro ⟨i, hi⟩
      induction i with
      | zero =>
        change Module.finrank ℚ (F 0) = 1
        rw [hF0, IntermediateField.finrank_bot]
      | succ i ih =>
        have hle := hmono ⟨i, by omega⟩
        let : Algebra (F ⟨i, by omega⟩) (F ⟨i + 1, hi⟩) :=
          RingHom.toAlgebra (IntermediateField.inclusion hle).toRingHom
        have : IsScalarTower ℚ (F ⟨i, by omega⟩) (F ⟨i + 1, hi⟩) :=
          IsScalarTower.of_algebraMap_eq' rfl
        have hmul := Module.finrank_mul_finrank ℚ (F ⟨i, _⟩) (F ⟨i + 1, hi⟩)
        have hstep : Module.finrank (F ⟨i, by omega⟩) (F ⟨i + 1, hi⟩) = 2 := hFdeg ⟨i, by omega⟩
        rw [ih (by omega), hstep] at hmul
        rw [← hmul, pow_succ]
    refine ⟨k, ?_⟩
    have hk := hdeg ⟨k, Nat.lt_succ_self k⟩
    rw [hFk] at hk
    have htop : Module.finrank ℚ (⊤ : IntermediateField ℚ L) = Module.finrank ℚ L :=
      LinearEquiv.finrank_eq (IntermediateField.topEquiv (F := ℚ) (E := L)).toLinearEquiv
    rw [htop, hfin_L] at hk
    exact hk
  · rintro ⟨k, hk⟩
    have hcard_G : Nat.card (L ≃ₐ[ℚ] L) = 2 ^ k :=
      (IsGalois.card_aut_eq_finrank ℚ L).trans (hfin_L.trans hk)
    have : Finite (L ≃ₐ[ℚ] L) := Nat.finite_of_card_ne_zero (by rw [hcard_G]; positivity)
    obtain ⟨H, hH0, hHk, hHmono, hHcard⟩ :=
      exists_subgroup_tower_pow_two k (L ≃ₐ[ℚ] L) hcard_G
    let e := (IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := L)).symm
    let F : Fin (k + 1) → IntermediateField ℚ L := fun i => e (OrderDual.toDual (H i))
    refine ⟨k, F, ?_, ?_, ?_, ?_⟩
    · simp only [F, hH0]
      exact e.map_bot
    · simp only [F, hHk]
      exact e.map_top
    · intro i
      exact e.monotone (OrderDual.toDual_le_toDual.mpr (hHmono i))
    · intro i
      have hcard_fix : ∀ j : Fin (k + 1), Module.finrank (F j) L = Nat.card (H j) := fun j => by
        change Module.finrank (IntermediateField.fixedField (H j)) L = Nat.card (H j)
        exact IntermediateField.finrank_fixedField_eq_card (H j)
      have h1 : Module.finrank (F i.castSucc) L = 2 ^ (k - i.1) := by
        rw [hcard_fix i.castSucc, hHcard i.castSucc]; rfl
      have h2 : Module.finrank (F i.succ) L = 2 ^ (k - (i.1 + 1)) := by
        rw [hcard_fix i.succ, hHcard i.succ]; rfl
      have hle := e.monotone (OrderDual.toDual_le_toDual.mpr (hHmono i))
      let : Algebra (F i.castSucc) (F i.succ) :=
        RingHom.toAlgebra (IntermediateField.inclusion hle).toRingHom
      have : IsScalarTower (F i.castSucc) (F i.succ) L :=
        IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
      have hmul := Module.finrank_mul_finrank (F i.castSucc) (F i.succ) L
      rw [h1, h2] at hmul
      have hpow : 2 ^ (k - i.1) = 2 * 2 ^ (k - (i.1 + 1)) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hpow] at hmul
      have hpos : 0 < 2 ^ (k - (i.1 + 1)) := by positivity
      exact Nat.mul_right_cancel hpos hmul

/-- **Gauss-Wantzel Theorem**: For `n ≥ 1`, the cyclotomic field `CyclotomicField n ℚ`
admits a tower of quadratic extensions over `ℚ` if and only if `n = 2 ^ a * ∏ p ∈ S, p`
for some `a : ℕ` and some finite set `S` of distinct Fermat primes. -/
theorem gauss_wantzel {n : ℕ} (hn : 1 ≤ n) :
    HasQuadraticTower ℚ (CyclotomicField n ℚ) ↔
      ∃ (a : ℕ) (S : Finset ℕ), (∀ p ∈ S, IsFermatPrime p) ∧ n = 2 ^ a * ∏ p ∈ S, p :=
  (cyclotomic_tower_iff_totient_pow_two hn).trans (totient_eq_pow_two_iff hn)

end GaussWantzel
