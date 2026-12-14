/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Puiseux's Theorem (Q401319)

Over an algebraically closed field `K` of characteristic `0`, the field of formal Puiseux series
`K⟪t⟫ = ⋃_{m ≥ 1} K((t^{1/m}))` is algebraically closed (`IsAlgClosed (PuiseuxSeries K)`).

We represent `PuiseuxSeries K` as the subfield of `HahnSeries ℚ K` consisting of series whose
support is contained in `(1 / m) • ℤ` for some positive integer `m : ℕ`. The proof proceeds by:
1. Strong induction on the degree `d` of a monic polynomial `P`, after a Tschirnhaus shift
   `X ↦ X - a_{d-1} / d` eliminating the `X^{d-1}` term (using `CharZero K`).
2. Ramification into `LaurentSeries K = HahnSeries ℤ K` and Newton polygon slope extraction
   `μ = min_{i < d, P_i ≠ 0} ord(P_i) / (d - i) = p / q`.
3. Ramification `t = u^q` and rescaling `X = u^p * Z` to obtain a monic polynomial
   `R ∈ (PowerSeries K)[Z]` whose constant term `R_0 ∈ K[Z]` has at least two distinct roots.
4. Hensel lifting of a coprime factorization `R_0 = A_0 * B_0` in `K[Z]` to `R = A * B` in
   `(PowerSeries K)[Z]`, reducing the degree below `d`.
-/

@[expose] public section

namespace PuiseuxTheorem

open HahnSeries Polynomial

/-! ## The field of Puiseux series -/

section PuiseuxField

variable {K : Type*} [Field K]

/-- A Hahn series `f : HahnSeries ℚ K` is a Puiseux series if its support is contained in
`{ (z : ℚ) / m | z : ℤ }` for some positive integer `m`. -/
def IsPuiseuxSeries (f : HahnSeries ℚ K) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ q ∈ f.support, ∃ z : ℤ, q = (z : ℚ) / (m : ℚ)

noncomputable def divRatHom (m : ℕ) : ℤ →+ ℚ where
  toFun z := (z : ℚ) / (m : ℚ)
  map_zero' := by simp
  map_add' a b := by simp [Int.cast_add, add_div]

lemma divRatHom_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (divRatHom m) := by
  intro a b h
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [divRatHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  exact Int.cast_injective ((div_left_inj₀ hm0).mp h)

/-- Embedding `LaurentSeries K = HahnSeries ℤ K` into `HahnSeries ℚ K` via `z ↦ z / m`. -/
noncomputable def ramifyToHahn (m : ℕ) (hm : 0 < m) :
    HahnSeries ℤ K →+* HahnSeries ℚ K :=
  HahnSeries.embDomainRingHom (divRatHom m) (divRatHom_injective hm) (fun a b => by
    have hm0 : (0 : ℚ) < m := Nat.cast_pos.mpr hm
    simp [divRatHom, div_le_div_iff_of_pos_right hm0])

lemma isPuiseuxSeries_ramifyToHahn {m : ℕ} (hm : 0 < m) (g : HahnSeries ℤ K) :
    IsPuiseuxSeries (ramifyToHahn (K := K) m hm g) := by
  refine ⟨m, hm, fun q hq => ?_⟩
  rw [HahnSeries.mem_support] at hq
  by_contra hnone
  apply hq
  have hnot : q ∉ Set.range (divRatHom m) := by
    rintro ⟨z, hz⟩
    exact hnone ⟨z, hz.symm⟩
  exact HahnSeries.embDomain_of_notMem_range hnot

private lemma exists_laurent_of_isPuiseuxSeries {f : HahnSeries ℚ K} {m : ℕ} (hm : 0 < m)
    (hf : ∀ q ∈ f.support, ∃ z : ℤ, q = (z : ℚ) / (m : ℚ)) :
    ∃ g : HahnSeries ℤ K, ramifyToHahn m hm g = f := by
  classical
  let g : HahnSeries ℤ K := {
    coeff := fun z => f.coeff ((z : ℚ) / (m : ℚ))
    isPWO_support' := by
      have hinj := divRatHom_injective hm
      have hsub : {z : ℤ | f.coeff ((z : ℚ) / (m : ℚ)) ≠ 0} ⊆
          (divRatHom m) ⁻¹' f.support := by
        intro z hz
        simpa [HahnSeries.mem_support, divRatHom] using hz
      refine Set.IsWF.isPWO ?_
      have hwf : WellFounded (fun a b : {z : ℤ | f.coeff ((z : ℚ) / (m : ℚ)) ≠ 0} => a.1 < b.1) :=
        Subrelation.wf (fun h => by
          have hm0 : (0 : ℚ) < m := Nat.cast_pos.mpr hm
          exact div_lt_div_of_pos_right (Int.cast_lt.mpr h) hm0)
          (InvImage.wf (fun z => (⟨divRatHom m z.1, hsub z.2⟩ : f.support)) f.isWF_support)
      exact hwf }
  refine ⟨g, ?_⟩
  ext q
  simp only [ramifyToHahn, HahnSeries.embDomainRingHom_apply]
  by_cases h : ∃ z : ℤ, (divRatHom m) z = q
  · obtain ⟨z, hz⟩ := h
    rw [← hz]
    exact HahnSeries.embDomain_mk_coeff (divRatHom_injective hm) _
  · rw [HahnSeries.embDomain_of_notMem_range h]
    by_contra hne
    have hmem : q ∈ f.support := (HahnSeries.mem_support f q).mpr (Ne.symm hne)
    obtain ⟨z, hz⟩ := hf q hmem
    exact h ⟨z, hz.symm⟩

lemma isPuiseuxSeries_zero : IsPuiseuxSeries (0 : HahnSeries ℚ K) :=
  ⟨1, Nat.one_pos, fun _ h => by simp at h⟩

lemma isPuiseuxSeries_one : IsPuiseuxSeries (1 : HahnSeries ℚ K) :=
  ⟨1, Nat.one_pos, fun q hq => by
    rw [HahnSeries.mem_support, HahnSeries.coeff_one] at hq
    split_ifs at hq with h
    · exact ⟨0, by simp [h]⟩
    · exact absurd rfl hq⟩

lemma isPuiseuxSeries_neg {f : HahnSeries ℚ K} (hf : IsPuiseuxSeries f) :
    IsPuiseuxSeries (-f) := by
  obtain ⟨m, hm, h⟩ := hf
  exact ⟨m, hm, fun q hq => h q (by simpa using hq)⟩

lemma isPuiseuxSeries_add {f g : HahnSeries ℚ K}
    (hf : IsPuiseuxSeries f) (hg : IsPuiseuxSeries g) :
    IsPuiseuxSeries (f + g) := by
  obtain ⟨m₁, hm₁, h₁⟩ := hf
  obtain ⟨m₂, hm₂, h₂⟩ := hg
  refine ⟨m₁ * m₂, mul_pos hm₁ hm₂, fun q hq => ?_⟩
  have hmem : q ∈ f.support ∨ q ∈ g.support := by
    rw [HahnSeries.mem_support, HahnSeries.coeff_add] at hq
    by_contra hneither
    push Not at hneither
    simp only [HahnSeries.mem_support, not_not] at hneither
    exact hq (by simp [hneither.1, hneither.2])
  rcases hmem with hf' | hg'
  · obtain ⟨z, hz⟩ := h₁ q hf'
    refine ⟨z * (m₂ : ℤ), ?_⟩
    rw [hz]
    have hm₂0 : (m₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm₂.ne'
    push_cast
    field_simp [hm₂0]
  · obtain ⟨z, hz⟩ := h₂ q hg'
    refine ⟨z * (m₁ : ℤ), ?_⟩
    rw [hz]
    have hm₁0 : (m₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁.ne'
    push_cast
    field_simp [hm₁0]

lemma isPuiseuxSeries_mul {f g : HahnSeries ℚ K}
    (hf : IsPuiseuxSeries f) (hg : IsPuiseuxSeries g) :
    IsPuiseuxSeries (f * g) := by
  obtain ⟨m₁, hm₁, h₁⟩ := hf
  obtain ⟨m₂, hm₂, h₂⟩ := hg
  have h₁' : ∀ q ∈ f.support, ∃ z : ℤ, q = (z : ℚ) / ((m₁ * m₂ : ℕ) : ℚ) := fun q hq => by
    obtain ⟨z, hz⟩ := h₁ q hq
    refine ⟨z * (m₂ : ℤ), ?_⟩
    rw [hz]
    have hm₂0 : (m₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm₂.ne'
    push_cast
    field_simp [hm₂0]
  have h₂' : ∀ q ∈ g.support, ∃ z : ℤ, q = (z : ℚ) / ((m₁ * m₂ : ℕ) : ℚ) := fun q hq => by
    obtain ⟨z, hz⟩ := h₂ q hq
    refine ⟨z * (m₁ : ℤ), ?_⟩
    rw [hz]
    have hm₁0 : (m₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁.ne'
    push_cast
    field_simp [hm₁0]
  obtain ⟨f', rfl⟩ := exists_laurent_of_isPuiseuxSeries (mul_pos hm₁ hm₂) h₁'
  obtain ⟨g', rfl⟩ := exists_laurent_of_isPuiseuxSeries (mul_pos hm₁ hm₂) h₂'
  rw [← map_mul]
  exact isPuiseuxSeries_ramifyToHahn (mul_pos hm₁ hm₂) (f' * g')

lemma isPuiseuxSeries_inv {f : HahnSeries ℚ K} (hf : IsPuiseuxSeries f) :
    IsPuiseuxSeries f⁻¹ := by
  by_cases hf0 : f = 0
  · subst hf0; simp [isPuiseuxSeries_zero]
  · obtain ⟨m, hm, h⟩ := hf
    obtain ⟨g, rfl⟩ := exists_laurent_of_isPuiseuxSeries hm h
    rw [← map_inv₀]
    exact isPuiseuxSeries_ramifyToHahn hm g⁻¹

/-- The subfield of formal Puiseux series over `K` inside `HahnSeries ℚ K`. -/
def puiseuxSubfield (K : Type*) [Field K] : Subfield (HahnSeries ℚ K) where
  carrier := {f | IsPuiseuxSeries f}
  zero_mem' := isPuiseuxSeries_zero
  one_mem' := isPuiseuxSeries_one
  add_mem' := isPuiseuxSeries_add
  neg_mem' := isPuiseuxSeries_neg
  mul_mem' := isPuiseuxSeries_mul
  inv_mem' := fun {_} hf => isPuiseuxSeries_inv hf

/-- The field of formal Puiseux series `K⟪t⟫ = ⋃_{m ≥ 1} K((t^{1/m}))`. -/
abbrev PuiseuxSeries (K : Type*) [Field K] := puiseuxSubfield K

/-- Embedding of `LaurentSeries K` into `PuiseuxSeries K` (at ramification index `m = 1`). -/
noncomputable def laurentToPuiseux (K : Type*) [Field K] :
    LaurentSeries K →+* PuiseuxSeries K where
  toFun g := ⟨ramifyToHahn 1 Nat.one_pos g, isPuiseuxSeries_ramifyToHahn Nat.one_pos g⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

/-- Ramified embedding of `LaurentSeries K` into `PuiseuxSeries K` sending `t ↦ t^{1/m}`. -/
noncomputable def ramifyToPuiseux (m : ℕ) (hm : 0 < m) :
    LaurentSeries K →+* PuiseuxSeries K where
  toFun g := ⟨ramifyToHahn m hm g, isPuiseuxSeries_ramifyToHahn hm g⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

/-- Ramification endomorphism on `LaurentSeries K` sending `t ↦ t^q`. -/
noncomputable def laurentRamify (q : ℕ) (hq : 0 < q) :
    LaurentSeries K →+* LaurentSeries K :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (q : ℤ))
    (fun _ _ hab => mul_left_cancel₀ (Int.natCast_ne_zero.mpr hq.ne') hab)
    (fun a b => by
      have hq0 : (0 : ℤ) < q := Int.natCast_pos.mpr hq
      simp [AddMonoidHom.coe_mulLeft, mul_le_mul_iff_right₀ hq0])

private lemma laurentRamify_coeff (q : ℕ) (hq : 0 < q) (g : LaurentSeries K) (z : ℤ) :
    (laurentRamify (K := K) q hq g).coeff ((q : ℤ) * z) = g.coeff z :=
  HahnSeries.embDomain_mk_coeff
    (fun _ _ hab => mul_left_cancel₀ (Int.natCast_ne_zero.mpr hq.ne') hab) _

private lemma laurentRamify_of_notMem (q : ℕ) (hq : 0 < q) (g : LaurentSeries K) {z : ℤ}
    (hz : ¬ ∃ z' : ℤ, (q : ℤ) * z' = z) :
    (laurentRamify (K := K) q hq g).coeff z = 0 :=
  HahnSeries.embDomain_of_notMem_range hz

end PuiseuxField

/-! ## Hensel's lemma for coprime polynomial factorization over `PowerSeries K` -/

section Hensel

variable {K : Type*} [Field K]

private lemma coeff_constantCoeff_eq {R : Polynomial (PowerSeries K)} :
    (R.map PowerSeries.constantCoeff).coeff = fun i => PowerSeries.constantCoeff (R.coeff i) := by
  ext i; simp

private lemma natDegree_le_of_mul_monic {A C : Polynomial K} (hA : A.Monic) {n : ℕ}
    (hAC : (A * C).natDegree < A.natDegree + n) (hn : 0 < n) :
    C.natDegree < n := by
  by_cases hC0 : C = 0
  · subst hC0; simpa using hn
  · have hdeg : (A * C).natDegree = A.natDegree + C.natDegree :=
      hA.natDegree_mul' hC0
    omega

/-- Hensel's lemma for `PowerSeries K`: a coprime factorization `R ≡ A₀ * B₀ (mod t)` of a monic
polynomial `R : Polynomial (PowerSeries K)` lifts to an exact factorization `R = A * B` with `A, B`
monic of the same degrees as `A₀, B₀`. -/
private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simp [← Polynomial.lcoeff_apply]

theorem hensel_powerSeries (R : Polynomial (PowerSeries K)) (hR : R.Monic)
    (A₀ B₀ : Polynomial K) (hA₀ : A₀.Monic) (hB₀ : B₀.Monic)
    (hA₀pos : 0 < A₀.natDegree) (hB₀pos : 0 < B₀.natDegree)
    (hcop : IsCoprime A₀ B₀)
    (hmod : R.map PowerSeries.constantCoeff = A₀ * B₀) :
    ∃ A B : Polynomial (PowerSeries K),
      A.Monic ∧ B.Monic ∧
      A.natDegree = A₀.natDegree ∧ B.natDegree = B₀.natDegree ∧
      R = A * B := by
  classical
  let d₁ := A₀.natDegree
  let d₂ := B₀.natDegree
  let d := R.natDegree
  have hd : d = d₁ + d₂ := by
    dsimp only [d, d₁, d₂]
    rw [← hR.natDegree_map PowerSeries.constantCoeff, hmod, hA₀.natDegree_mul hB₀]
  obtain ⟨U, V, hUV⟩ := hcop
  let Rseq : ℕ → Polynomial K := fun n =>
    ∑ i ∈ Finset.range (d + 1), Polynomial.C ((R.coeff i).coeff n) * Polynomial.X ^ i
  have hRseq_deg : ∀ n, (Rseq n).natDegree ≤ d := fun n => by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun i hi => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hRseq_lt : ∀ n ≥ 1, (Rseq n).natDegree < d := fun n hn => by
    refine lt_of_le_of_ne (hRseq_deg n) ?_
    intro heq
    have hcoeff : (Rseq n).coeff d = (R.coeff d).coeff n := by
      simp only [Rseq, coeff_finset_sum, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single d (fun i _ hi => ite_eq_right hi.symm)
        (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h)]
      simp
    have h1 : (R.coeff d).coeff n = 0 := by
      rw [hR.coeff_natDegree, PowerSeries.coeff_one, ite_eq_right (by omega)]
    have hne : (Rseq n).coeff d ≠ 0 := by
      rw [← heq]
      exact Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0; rw [h0, Polynomial.natDegree_zero] at heq; omega)
    exact hne (hcoeff.trans h1)
  have hRseq0 : Rseq 0 = A₀ * B₀ := by
    rw [← hmod]
    ext i
    simp only [Rseq, coeff_finset_sum, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]
    by_cases hi : i < d + 1
    · simp [hi]
    · simp [hi]
      have hgt : d < i := by omega
      have h0 : R.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      rw [h0, map_zero]
  let step' : ∀ (n : ℕ), (∀ k < n, Polynomial K × Polynomial K) → Polynomial K × Polynomial K :=
    fun n prev =>
      if hn : n = 0 then (A₀, B₀)
      else
        let C_n := Rseq n - ∑ k ∈ (Finset.Ioo 0 n).attach,
          (prev k.1 (Finset.mem_Ioo.mp k.2).2).1 *
            (prev (n - k.1) (by have := Finset.mem_Ioo.mp k.2; omega)).2
        ((V * C_n) %ₘ A₀, U * C_n + ((V * C_n) /ₘ A₀) * B₀)
  let seq : ℕ → Polynomial K × Polynomial K := WellFounded.fix Nat.lt_wfRel.wf step'
  have hseq0 : seq 0 = (A₀, B₀) := by
    dsimp only [seq]
    rw [WellFounded.fix_eq]
    simp [step']
  have hseq_prop : ∀ n : ℕ,
      (1 ≤ n → (seq n).1.natDegree < d₁ ∧ (seq n).2.natDegree < d₂) ∧
      (∑ k ∈ Finset.range (n + 1), (seq k).1 * (seq (n - k)).2 = Rseq n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n = 0
      · subst hn
        refine ⟨fun h1 => absurd h1 (by omega), ?_⟩
        simp [hseq0, hRseq0]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hfix : seq n =
            let C_n := Rseq n - ∑ k ∈ (Finset.Ioo 0 n).attach,
              (seq k.1).1 * (seq (n - k.1)).2
            ((V * C_n) %ₘ A₀, U * C_n + ((V * C_n) /ₘ A₀) * B₀) := by
          conv_lhs => dsimp only [seq]; rw [WellFounded.fix_eq]
          simp [step', hn, seq]
        set C_n := Rseq n - ∑ k ∈ (Finset.Ioo 0 n).attach, (seq k.1).1 * (seq (n - k.1)).2
        have hC_deg : C_n.natDegree < d := by
          refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (hRseq_lt n hn1) ?_)
          refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_).trans_lt
            (Nat.sub_lt (by dsimp only [d]; omega) Nat.one_pos)
          have hk1 : 1 ≤ k.1 := (Finset.mem_Ioo.mp k.2).1
          have hk2 : k.1 < n := (Finset.mem_Ioo.mp k.2).2
          have hnk1 : 1 ≤ n - k.1 := by omega
          have hnk2 : n - k.1 < n := by omega
          have h1 := (ih k.1 hk2).1 hk1
          have h2 := (ih (n - k.1) hnk2).1 hnk1
          exact le_trans Polynomial.natDegree_mul_le (by omega)
        have hA_deg : (seq n).1.natDegree < d₁ := by
          rw [hfix]
          have hA₀_ne1 : A₀ ≠ 1 := fun h => by rw [h, Polynomial.natDegree_one] at hA₀pos; omega
          exact Polynomial.natDegree_modByMonic_lt _ hA₀ hA₀_ne1
        have hdiv : (V * C_n) %ₘ A₀ + A₀ * ((V * C_n) /ₘ A₀) = V * C_n :=
          Polynomial.modByMonic_add_div (V * C_n) A₀
        have heq_Cn : A₀ * (seq n).2 + (seq n).1 * B₀ = C_n := by
          rw [hfix]
          dsimp only
          calc A₀ * (U * C_n + ((V * C_n) /ₘ A₀) * B₀) + ((V * C_n) %ₘ A₀) * B₀
              = (U * A₀) * C_n + ((V * C_n) %ₘ A₀ + A₀ * ((V * C_n) /ₘ A₀)) * B₀ := by ring
            _ = (U * A₀ + V * B₀) * C_n := by rw [hdiv]; ring
            _ = C_n := by rw [hUV, one_mul]
        have hB_deg : (seq n).2.natDegree < d₂ := by
          apply natDegree_le_of_mul_monic hA₀ _ hB₀pos
          rw [show A₀ * (seq n).2 = C_n - (seq n).1 * B₀ from eq_sub_of_add_eq heq_Cn]
          refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (hd ▸ hC_deg) ?_)
          exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
        refine ⟨fun _ => ⟨hA_deg, hB_deg⟩, ?_⟩
        have hsum : ∑ k ∈ Finset.range (n + 1), (seq k).1 * (seq (n - k)).2 =
            (seq 0).1 * (seq n).2 + (seq n).1 * (seq 0).2 +
              ∑ k ∈ (Finset.Ioo 0 n).attach, (seq k.1).1 * (seq (n - k.1)).2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos n))]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hn, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩)]
          simp only [Nat.sub_zero, Nat.sub_self]
          have herase : ((Finset.range (n + 1)).erase 0).erase n = Finset.Ioo 0 n := by
            ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]; omega
          rw [herase, Finset.sum_attach (Finset.Ioo 0 n) (fun k => (seq k).1 * (seq (n - k)).2)]
          ring
        rw [hsum, hseq0]
        dsimp only
        rw [heq_Cn]
        exact sub_add_cancel (Rseq n) _
  let A : Polynomial (PowerSeries K) :=
    ∑ i ∈ Finset.range (d₁ + 1),
      Polynomial.C (PowerSeries.mk fun n => (seq n).1.coeff i) * Polynomial.X ^ i
  let B : Polynomial (PowerSeries K) :=
    ∑ i ∈ Finset.range (d₂ + 1),
      Polynomial.C (PowerSeries.mk fun n => (seq n).2.coeff i) * Polynomial.X ^ i
  have hA_coeff : ∀ i n, (A.coeff i).coeff n = (seq n).1.coeff i := fun i n => by
    simp only [A, coeff_finset_sum, Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i < d₁ + 1
    · simp [hi]
    · simp [hi]
      by_cases hn : n = 0
      · subst hn; rw [hseq0]; exact (Polynomial.coeff_eq_zero_of_natDegree_lt (p := A₀) (by dsimp only [d₁] at hi; omega)).symm
      · have hdeg := ((hseq_prop n).1 (Nat.one_le_iff_ne_zero.mpr hn)).1
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp only [d₁] at hi; omega)).symm
  have hB_coeff : ∀ i n, (B.coeff i).coeff n = (seq n).2.coeff i := fun i n => by
    simp only [B, coeff_finset_sum, Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i < d₂ + 1
    · simp [hi]
    · simp [hi]
      by_cases hn : n = 0
      · subst hn; rw [hseq0]; exact (Polynomial.coeff_eq_zero_of_natDegree_lt (p := B₀) (by dsimp only [d₂] at hi; omega)).symm
      · have hdeg := ((hseq_prop n).1 (Nat.one_le_iff_ne_zero.mpr hn)).2
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp only [d₂] at hi; omega)).symm
  have hA_deg : A.natDegree = d₁ := by
    apply le_antisymm
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun i hi => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · apply Polynomial.le_natDegree_of_ne_zero
      intro h0
      have h1 : (A.coeff d₁).coeff 0 = 0 := by simp [h0]
      rw [hA_coeff d₁ 0, hseq0] at h1
      exact one_ne_zero (hA₀.coeff_natDegree.symm.trans h1)
  have hB_deg : B.natDegree = d₂ := by
    apply le_antisymm
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun i hi => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · apply Polynomial.le_natDegree_of_ne_zero
      intro h0
      have h1 : (B.coeff d₂).coeff 0 = 0 := by simp [h0]
      rw [hB_coeff d₂ 0, hseq0] at h1
      exact one_ne_zero (hB₀.coeff_natDegree.symm.trans h1)
  have hA_monic : A.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hA_deg]
    ext n
    rw [hA_coeff d₁ n]
    by_cases hn : n = 0
    · subst hn; rw [hseq0, hA₀.coeff_natDegree]; simp [PowerSeries.coeff_one]
    · have hdeg := ((hseq_prop n).1 (Nat.one_le_iff_ne_zero.mpr hn)).1
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, PowerSeries.coeff_one, ite_eq_right hn]
  have hB_monic : B.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hB_deg]
    ext n
    rw [hB_coeff d₂ n]
    by_cases hn : n = 0
    · subst hn; rw [hseq0, hB₀.coeff_natDegree]; simp [PowerSeries.coeff_one]
    · have hdeg := ((hseq_prop n).1 (Nat.one_le_iff_ne_zero.mpr hn)).2
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, PowerSeries.coeff_one, ite_eq_right hn]
  refine ⟨A, B, hA_monic, hB_monic, hA_deg, hB_deg, ?_⟩
  ext i n
  rw [Polynomial.coeff_mul, map_sum]
  simp only [PowerSeries.coeff_mul]
  rw [Finset.sum_comm]
  simp_rw [hA_coeff, hB_coeff, ← Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => ((seq k).1 * (seq l).2).coeff i) n,
    ← coeff_finset_sum, (hseq_prop n).2]
  simp only [Rseq, coeff_finset_sum, Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i < d + 1
  · simp [hi]
  · simp [hi]
    have hgt : d < i := by omega
    have h0 : R.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
    rw [h0, map_zero]

end Hensel

/-! ## Puiseux's Theorem -/

section MainTheorem

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

private lemma splits_factor_of_not_pow_X {R₀ : Polynomial K} (hR₀ : R₀.Monic)
    (hd : 2 ≤ R₀.natDegree) (hcoeff : R₀.coeff (R₀.natDegree - 1) = 0)
    (hne_pow : R₀ ≠ Polynomial.X ^ R₀.natDegree) :
    ∃ A₀ B₀ : Polynomial K,
      A₀.Monic ∧ B₀.Monic ∧
      0 < A₀.natDegree ∧ 0 < B₀.natDegree ∧
      IsCoprime A₀ B₀ ∧ R₀ = A₀ * B₀ := by
  have hnot_deg0 : R₀.natDegree ≠ 0 := by omega
  have hdeg0 : R₀.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hR₀.ne_zero]
    exact Nat.cast_ne_zero.mpr hnot_deg0
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root R₀ hdeg0
  let m := R₀.rootMultiplicity α
  have hm_pos : 0 < m :=
    (Polynomial.rootMultiplicity_pos (hR₀.ne_zero)).mpr hα
  let A₀ := (Polynomial.X - Polynomial.C α) ^ m
  have hA₀ : A₀.Monic := (Polynomial.monic_X_sub_C α).pow m
  have hA₀_deg : A₀.natDegree = m := by simp [A₀]
  have hdvd : A₀ ∣ R₀ := Polynomial.pow_rootMultiplicity_dvd R₀ α
  obtain ⟨B₀, hB₀_eq⟩ := hdvd
  have hB₀ : B₀.Monic := by
    have := hR₀
    rw [hB₀_eq] at this
    exact hA₀.of_mul_monic_left this
  have hm_lt : m < R₀.natDegree := by
    by_contra hge
    have hm_le : m ≤ R₀.natDegree := by
      have := Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd R₀ α) hR₀.ne_zero
      simpa using this
    have hm_eq : m = R₀.natDegree := by omega
    have hB₀_deg : B₀.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hB₀_eq
      rw [hA₀.natDegree_mul hB₀, hA₀_deg, hm_eq] at this
      omega
    have hB₀_one : B₀ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hB₀ hB₀_deg
    have hR₀_pow : R₀ = (Polynomial.X - Polynomial.C α) ^ R₀.natDegree := by
      conv_lhs =>
        rw [hB₀_eq, hB₀_one, mul_one]
        dsimp only [A₀]
        rw [hm_eq]
    have hα0 : α = 0 := by
      have hc : R₀.coeff (R₀.natDegree - 1) = -((R₀.natDegree : K) * α) := by
        have hsub : ((Polynomial.X - Polynomial.C α) ^ R₀.natDegree).coeff (R₀.natDegree - 1) =
            -((R₀.natDegree : K) * α) := by
          rw [sub_eq_add_neg, add_pow, coeff_finset_sum]
          have hchoose : ∀ k ∈ Finset.range (R₀.natDegree + 1),
              (Polynomial.X ^ k * (-Polynomial.C α) ^ (R₀.natDegree - k) *
                  (R₀.natDegree.choose k : Polynomial K)).coeff
                (R₀.natDegree - 1) =
                if k = R₀.natDegree - 1 then -((R₀.natDegree : K) * α) else 0 := by
            intro k _
            have hC : (↑(R₀.natDegree.choose k) : Polynomial K) = Polynomial.C (R₀.natDegree.choose k : K) := by
              simp
            rw [mul_assoc, ← map_neg, ← Polynomial.C_pow, hC,
              ← map_mul, mul_comm (Polynomial.X ^ k), Polynomial.coeff_C_mul_X_pow]
            by_cases hk : k = R₀.natDegree - 1
            · subst hk
              have hsub : R₀.natDegree - (R₀.natDegree - 1) = 1 := by omega
              rw [ite_eq_left rfl, ite_eq_left rfl, hsub, pow_one,
                ← Nat.choose_symm (by omega : R₀.natDegree - 1 ≤ R₀.natDegree),
                show R₀.natDegree - (R₀.natDegree - 1) = 1 by omega, Nat.choose_one_right]
              ring
            · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk]
          rw [Finset.sum_congr rfl hchoose]
          simp
        rw [← hR₀_pow] at hsub
        exact hsub
      rw [hcoeff] at hc
      have hd0 : (R₀.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hnot_deg0
      have := neg_eq_zero.mp hc.symm
      exact (mul_eq_zero.mp this).resolve_left hd0
    apply hne_pow
    conv_lhs => rw [hR₀_pow, hα0, map_zero, sub_zero]
  have hB₀_pos : 0 < B₀.natDegree := by
    have := congrArg Polynomial.natDegree hB₀_eq
    rw [hA₀.natDegree_mul hB₀, hA₀_deg] at this
    omega
  have hcop : IsCoprime A₀ B₀ := by
    apply IsCoprime.pow_left
    have hnot_root : B₀.eval α ≠ 0 := by
      intro hev
      have hdvdB : Polynomial.X - Polynomial.C α ∣ B₀ := Polynomial.dvd_iff_isRoot.mpr hev
      have hdvd_succ : (Polynomial.X - Polynomial.C α) ^ (m + 1) ∣ R₀ := by
        rw [hB₀_eq, pow_succ]
        exact mul_dvd_mul_left _ hdvdB
      exact absurd (Polynomial.le_rootMultiplicity_iff hR₀.ne_zero |>.mpr hdvd_succ) (by omega)
    exact (Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr
      (mt Polynomial.dvd_iff_isRoot.mp hnot_root)
  exact ⟨A₀, B₀, hA₀, hB₀, hA₀_deg ▸ hm_pos, hB₀_pos, hcop, hB₀_eq⟩

/-- **Puiseux's Theorem**: Over an algebraically closed field `K` of characteristic `0`,
every nonconstant polynomial over `PuiseuxSeries K` has a root in `PuiseuxSeries K`. -/
theorem puiseux_exists_root (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (P : Polynomial (PuiseuxSeries K)) (hP : 0 < P.natDegree) :
    ∃ y : PuiseuxSeries K, P.eval y = 0 := by
  classical
  have hstrong : ∀ d : ℕ, 0 < d →
      ∀ P : Polynomial (PuiseuxSeries K), P.natDegree = d →
      ∃ y : PuiseuxSeries K, P.eval y = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd P hPdeg
      by_cases hd1 : d = 1
      · subst hd1
        have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hPdeg; omega)
        refine ⟨-P.coeff 0 / P.leadingCoeff, ?_⟩
        have hle1 : P.natDegree ≤ 1 := by omega
        have hP_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hle1
        have hlc_eq : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hPdeg]
        rw [hlc_eq] at hlc ⊢
        set a := P.coeff 1
        set b := P.coeff 0
        rw [hP_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hlc]
        ring
      · have hd2 : 2 ≤ d := by omega
        -- Normalize P to be monic
        let P₁ := P * Polynomial.C P.leadingCoeff⁻¹
        have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hPdeg; omega)
        have hP₁_monic : P₁.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            mul_inv_cancel₀ hlc]
        have hP₁_deg : P₁.natDegree = d := by
          rw [← hPdeg]; exact Polynomial.natDegree_mul_C (inv_ne_zero hlc)
        -- Tschirnhaus shift to kill the X^(d-1) term
        let shift : PuiseuxSeries K := P₁.coeff (d - 1) / (d : PuiseuxSeries K)
        let P₂ := P₁.comp (Polynomial.X - Polynomial.C shift)
        have hP₂_monic : P₂.Monic := hP₁_monic.comp (Polynomial.monic_X_sub_C shift) (by simp)
        have hP₂_deg : P₂.natDegree = d := by
          rw [Polynomial.natDegree_comp, hP₁_deg, Polynomial.natDegree_X_sub_C, mul_one]
        have hP₂_coeff : P₂.coeff (d - 1) = 0 := by
          -- Compute coeff (d - 1) of P₁.comp (X - C shift)
          dsimp only [P₂]
          rw [Polynomial.comp_eq_sum_left, Polynomial.coeff_sum, Polynomial.sum_def]
          simp only [Polynomial.coeff_C_mul]
          rw [Finset.sum_subset (s₂ := Finset.range (d + 1)) (fun i hi => by
            rw [Finset.mem_range, Nat.lt_succ_iff, ← hP₁_deg]
            exact Polynomial.le_natDegree_of_mem_supp i hi)
            (fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi, zero_mul])]
          have hterm : ∀ i ∈ Finset.range (d + 1),
              P₁.coeff i * ((Polynomial.X - Polynomial.C shift) ^ i).coeff (d - 1) =
                if i = d - 1 then P₁.coeff (d - 1)
                else if i = d then -(d : PuiseuxSeries K) * shift
                else 0 := by
            intro i hi
            have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            by_cases hid : i = d
            · have hdeg_p : ((Polynomial.X - Polynomial.C shift) ^ d).coeff (d - 1) =
                  -(d : PuiseuxSeries K) * shift := by
                rw [sub_eq_add_neg, add_pow, coeff_finset_sum]
                have hchoose : ∀ k ∈ Finset.range (d + 1),
                    (Polynomial.X ^ k * (-Polynomial.C shift) ^ (d - k) *
                        (d.choose k : Polynomial (PuiseuxSeries K))).coeff (d - 1) =
                      if k = d - 1 then -(d : PuiseuxSeries K) * shift else 0 := by
                  intro k _
                  have hC : (↑(d.choose k) : Polynomial (PuiseuxSeries K)) = Polynomial.C (d.choose k : PuiseuxSeries K) := by
                    simp
                  rw [mul_assoc, ← map_neg, ← Polynomial.C_pow, hC,
                    ← map_mul, mul_comm (Polynomial.X ^ k), Polynomial.coeff_C_mul_X_pow]
                  by_cases hk : k = d - 1
                  · subst hk
                    rw [ite_eq_left rfl, ite_eq_left rfl, show d - (d - 1) = 1 by omega, pow_one,
                      ← Nat.choose_symm (by omega : d - 1 ≤ d), show d - (d - 1) = 1 by omega,
                      Nat.choose_one_right]
                    ring
                  · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk]
                rw [Finset.sum_congr rfl hchoose]
                simp
              rw [hid, ite_eq_right (by omega), ite_eq_left rfl, ← hP₁_deg,
                hP₁_monic.coeff_natDegree, one_mul, hP₁_deg, hdeg_p]
            · by_cases hid1 : i = d - 1
              · subst hid1
                rw [ite_eq_left rfl]
                have hmon : ((Polynomial.X - Polynomial.C shift) ^ (d - 1)).Monic :=
                  (Polynomial.monic_X_sub_C shift).pow (d - 1)
                have hdeg' : ((Polynomial.X - Polynomial.C shift) ^ (d - 1)).natDegree = d - 1 := by
                  simp
                have hmon1 : ((Polynomial.X - Polynomial.C shift) ^ (d - 1)).coeff (d - 1) = 1 := by
                  have hc := hmon.coeff_natDegree
                  rw [hdeg'] at hc
                  exact hc
                rw [hmon1, mul_one]
              · rw [ite_eq_right hid1, ite_eq_right hid]
                have hdeg_lt : ((Polynomial.X - Polynomial.C shift) ^ i).natDegree < d - 1 := by
                  simp; omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
          rw [Finset.sum_congr rfl hterm]
          have hd_ne : d ≠ d - 1 := by omega
          have hsum1 := Finset.add_sum_erase (Finset.range (d + 1))
            (fun i => if i = d - 1 then P₁.coeff (d - 1)
              else if i = d then -(d : PuiseuxSeries K) * shift else 0)
            (Finset.mem_range.mpr (Nat.lt_succ_self d))
          have hsum2 := Finset.add_sum_erase ((Finset.range (d + 1)).erase d)
            (fun i => if i = d - 1 then P₁.coeff (d - 1)
              else if i = d then -(d : PuiseuxSeries K) * shift else 0)
            (Finset.mem_erase.mpr ⟨hd_ne.symm, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.sub_lt hd Nat.one_pos))⟩)
          rw [← hsum1, ← hsum2]
          have hd0 : (d : PuiseuxSeries K) ≠ 0 := by
            intro h
            have h1 : (d : HahnSeries ℚ K) = 0 := by
              simpa using congrArg Subtype.val h
            have h2 : ((d : HahnSeries ℚ K)).coeff 0 = (d : K) := by
              have hc : (d : HahnSeries ℚ K) = HahnSeries.C (d : K) :=
                (map_natCast (HahnSeries.C : K →+* HahnSeries ℚ K) d).symm
              rw [hc, HahnSeries.C_apply, HahnSeries.coeff_single_same]
            have h3 : (d : K) = 0 := h2.symm.trans (congrArg (fun f : HahnSeries ℚ K => f.coeff 0) h1)
            exact Nat.cast_ne_zero.mpr (by omega) h3
          simp only [shift]
          field_simp [hd0]
          rw [Finset.sum_eq_zero (fun k hk => by
            simp only [Finset.mem_erase] at hk
            rw [ite_eq_right hk.1, ite_eq_right hk.2.1])]
          simp [hd_ne]
        -- If P₂.coeff 0 = 0, then 0 is a root of P₂
        by_cases hc0 : P₂.coeff 0 = 0
        · refine ⟨-shift, ?_⟩
          have hP₂0 : P₂.eval 0 = 0 := by
            rw [← Polynomial.coeff_zero_eq_eval_zero, hc0]
          have hP₁0 : P₁.eval (-shift) = 0 := by
            simpa [P₂, Polynomial.eval_comp] using hP₂0
          simpa [P₁, Polynomial.eval_mul, hlc] using hP₁0
        · -- Express all coefficients of P₂ in LaurentSeries K via a common ramification index M
          have hM_exists : ∃ M : ℕ, ∃ (hM : 0 < M), ∀ i ∈ Finset.range (d + 1),
              ∃ g : LaurentSeries K, ramifyToPuiseux M hM g = P₂.coeff i := by
            have hcoeff_puis : ∀ i ∈ Finset.range (d + 1), ∃ m : ℕ, 0 < m ∧
                ∀ q ∈ (P₂.coeff i).1.support, ∃ z : ℤ, q = (z : ℚ) / (m : ℚ) :=
              fun i _ => (P₂.coeff i).2
            choose m hm_pos hm_supp using fun i : Fin (d + 1) =>
              hcoeff_puis i.1 (Finset.mem_range.mpr i.2)
            let M : ℕ := ∏ i : Fin (d + 1), m i
            have hM_pos : 0 < M := Finset.prod_pos fun i _ => hm_pos i
            refine ⟨M, hM_pos, fun i hi => ?_⟩
            let i' : Fin (d + 1) := ⟨i, Finset.mem_range.mp hi⟩
            have hi_supp : ∀ q ∈ (P₂.coeff i).1.support, ∃ z : ℤ, q = (z : ℚ) / (M : ℚ) := by
              intro q hq
              obtain ⟨z, hz⟩ := hm_supp i' q hq
              have hdvd : m i' ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ i')
              obtain ⟨k, hk⟩ := hdvd
              refine ⟨z * (k : ℤ), ?_⟩
              rw [hz, hk]
              have hm0 : (m i' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos i').ne'
              have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
                intro hk0; rw [hk0, mul_zero] at hk; omega)
              push_cast
              field_simp [hm0, hk0]
            obtain ⟨g, hg⟩ := exists_laurent_of_isPuiseuxSeries hM_pos hi_supp
            exact ⟨g, Subtype.ext hg⟩
          obtain ⟨M, hM_pos, hM_coeff⟩ := hM_exists
          choose g_coeff hg_coeff using fun i : Fin (d + 1) =>
            hM_coeff i.1 (Finset.mem_range.mpr i.2)
          let Q : Polynomial (LaurentSeries K) :=
            ∑ i ∈ Finset.range (d + 1),
              Polynomial.C (if hi : i < d + 1 then g_coeff ⟨i, hi⟩ else 0) * Polynomial.X ^ i
          have hQ_map : Q.map (ramifyToPuiseux M hM_pos) = P₂ := by
            ext1
            ext1 i
            simp only [Q, Polynomial.coeff_map, coeff_finset_sum, Polynomial.coeff_C_mul_X_pow]
            by_cases hi : i < d + 1
            · simp [hi]
              rw [dite_eq_left (Nat.lt_succ_iff.mp hi), hg_coeff ⟨i, hi⟩]
            · simp [hi]
              exact (Polynomial.coeff_eq_zero_of_natDegree_lt (p := P₂) (by rw [hP₂_deg]; omega)).symm
          have hQ_inj : Function.Injective (ramifyToPuiseux (K := K) M hM_pos) :=
            (ramifyToPuiseux (K := K) M hM_pos).injective
          have hQ_deg : Q.natDegree = d := by
            rw [← hP₂_deg, ← hQ_map]
            exact (Polynomial.natDegree_map_eq_of_injective hQ_inj Q).symm
          have hQ_monic : Q.Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg]
            apply hQ_inj
            rw [map_one]
            have := hP₂_monic.leadingCoeff
            rw [Polynomial.leadingCoeff, hP₂_deg, ← hQ_map, Polynomial.coeff_map] at this
            exact this
          have hQ_coeff : Q.coeff (d - 1) = 0 := by
            apply hQ_inj
            rw [map_zero, ← Polynomial.coeff_map, hQ_map, hP₂_coeff]
          have hQ_c0 : Q.coeff 0 ≠ 0 := by
            intro h0
            apply hc0
            rw [← hQ_map, Polynomial.coeff_map, h0, map_zero]
          -- Newton polygon slope extraction on Q
          let S := (Finset.range d).filter (fun i => Q.coeff i ≠ 0)
          have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hQ_c0⟩⟩
          let slope : ℕ → ℚ := fun i => ((Q.coeff i).order : ℚ) / ((d - i : ℕ) : ℚ)
          obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image S slope hS_ne
          have hi₀_lt : i₀ < d := Finset.mem_range.mp (Finset.mem_filter.mp hi₀_mem).1
          have hi₀_ne : Q.coeff i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
          let q : ℕ := d - i₀
          have hq_pos : 0 < q := by omega
          let p : ℤ := (Q.coeff i₀).order
          have hslope_le : ∀ i ∈ S, (d - i : ℤ) * p ≤ (q : ℤ) * (Q.coeff i).order := by
            intro i hi
            have hi_lt : i < d := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            have h1 : slope i₀ ≤ slope i := hi₀_min i hi
            simp only [slope] at h1
            have hq0 : (0 : ℚ) < q := Nat.cast_pos.mpr hq_pos
            have hdi0 : (0 : ℚ) < (d - i : ℕ) := Nat.cast_pos.mpr (by omega)
            rw [div_le_div_iff₀ hq0 hdi0, Nat.cast_sub hi_lt.le] at h1
            have h2 : ((d : ℤ) - (i : ℤ)) * p ≤ (q : ℤ) * (Q.coeff i).order := by
              rw [← Int.cast_le (R := ℚ)]
              dsimp only [p]
              push_cast
              linarith
            exact h2
          -- Construct rescaled polynomial R : Polynomial (PowerSeries K)
          let R : Polynomial (PowerSeries K) :=
            ∑ i ∈ Finset.range (d + 1),
              Polynomial.C (PowerSeries.mk fun n : ℕ =>
                (laurentRamify q hq_pos (Q.coeff i)).coeff ((n : ℤ) + (d : ℤ) * p - (i : ℤ) * p)) *
              Polynomial.X ^ i
          have hR_coeff : ∀ i n, (R.coeff i).coeff n =
              if i < d + 1 then
                (laurentRamify q hq_pos (Q.coeff i)).coeff ((n : ℤ) + (d : ℤ) * p - (i : ℤ) * p)
              else 0 := fun i n => by
            simp only [R, coeff_finset_sum, Polynomial.coeff_C_mul_X_pow]
            split_ifs with hi
            · simp [hi]
            · simp [hi]
          have hR_deg : R.natDegree = d := by
            apply le_antisymm
            · refine (Polynomial.natDegree_sum_le _ _).trans ?_
              refine Finset.sup_le fun i hi => ?_
              exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
            · apply Polynomial.le_natDegree_of_ne_zero
              intro h0
              have h1 : (R.coeff d).coeff 0 = 0 := by simp [h0]
              rw [hR_coeff d 0, ite_eq_left (Nat.lt_succ_self d)] at h1
              have hd1 : Q.coeff d = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
              rw [hd1, map_one] at h1
              simp at h1
          have hR_monic : R.Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff, hR_deg]
            ext n
            rw [hR_coeff d n, ite_eq_left (Nat.lt_succ_self d)]
            have hd1 : Q.coeff d = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
            rw [hd1, map_one, PowerSeries.coeff_one]
            simp [HahnSeries.coeff_one]
          let R₀ := R.map PowerSeries.constantCoeff
          have hR₀_monic : R₀.Monic := hR_monic.map PowerSeries.constantCoeff
          have hR₀_deg : R₀.natDegree = d := by
            rw [← hR_deg]; exact hR_monic.natDegree_map PowerSeries.constantCoeff
          have hR₀_coeff : R₀.coeff (d - 1) = 0 := by
            simp only [R₀, Polynomial.coeff_map, ← PowerSeries.coeff_zero_eq_constantCoeff]
            rw [hR_coeff (d - 1) 0, ite_eq_left (by omega), hQ_coeff, map_zero, HahnSeries.coeff_zero]
          have hR₀_ne_pow : R₀ ≠ Polynomial.X ^ R₀.natDegree := by
            intro heq
            have hci₀ : R₀.coeff i₀ = 0 := by
              rw [heq, hR₀_deg, Polynomial.coeff_X_pow, ite_eq_right hi₀_lt.ne]
            simp only [R₀, Polynomial.coeff_map, ← PowerSeries.coeff_zero_eq_constantCoeff,
              hR_coeff i₀ 0, Nat.cast_zero] at hci₀
            rw [ite_eq_left (by omega)] at hci₀
            have hidx : (0 : ℤ) + (d : ℤ) * p - (i₀ : ℤ) * p = (q : ℤ) * (Q.coeff i₀).order := by
              dsimp only [q, p]
              rw [Nat.cast_sub hi₀_lt.le]
              ring
            rw [hidx, laurentRamify_coeff, HahnSeries.coeff_order_eq_zero] at hci₀
            exact hi₀_ne hci₀
          obtain ⟨A₀, B₀, hA₀, hB₀, hA₀_pos, hB₀_pos, hcop, hR₀_fac⟩ :=
            splits_factor_of_not_pow_X hR₀_monic (hR₀_deg ▸ hd2) (hR₀_deg ▸ hR₀_coeff) hR₀_ne_pow
          obtain ⟨A, B, hA_monic, hB_monic, hA_deg, hB_deg, hR_fac⟩ :=
            hensel_powerSeries R hR_monic A₀ B₀ hA₀ hB₀ hA₀_pos hB₀_pos hcop hR₀_fac
          have hA_deg_lt : A.natDegree < d := by
            have := congrArg Polynomial.natDegree hR₀_fac
            rw [hR₀_deg, hA₀.natDegree_mul hB₀] at this
            omega
          -- Map A to PuiseuxSeries K via (ramifyToPuiseux (M * q) _).comp HahnSeries.ofPowerSeries
          let Mq := M * q
          have hMq_pos : 0 < Mq := mul_pos hM_pos hq_pos
          let toPuis : PowerSeries K →+* PuiseuxSeries K :=
            (ramifyToPuiseux Mq hMq_pos).comp (HahnSeries.ofPowerSeries ℤ K)
          let A' := A.map toPuis
          have hA'_deg : A'.natDegree = A.natDegree := by
            apply Polynomial.natDegree_map_eq_of_injective
            exact (ramifyToPuiseux (K := K) Mq hMq_pos).injective.comp (HahnSeries.ofPowerSeries_injective)
          have hA'_pos : 0 < A'.natDegree := by
            rw [hA'_deg, hA_deg]; exact hA₀_pos
          obtain ⟨z₀, hz₀⟩ := ih A'.natDegree (by rw [hA'_deg]; exact hA_deg_lt) hA'_pos A' rfl
          -- Let u = t^{1 / Mq} in PuiseuxSeries K
          let u : PuiseuxSeries K := ramifyToPuiseux Mq hMq_pos (HahnSeries.single 1 1)
          have hu_ne : u ≠ 0 := by
            intro h0
            have h1 := congrArg (fun f : PuiseuxSeries K => f.1.coeff (divRatHom Mq 1)) h0
            simp only [u, ramifyToPuiseux, ZeroMemClass.coe_zero, HahnSeries.coeff_zero] at h1
            change (ramifyToHahn Mq hMq_pos (HahnSeries.single 1 1)).coeff (divRatHom Mq 1) = 0 at h1
            rw [ramifyToHahn, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_mk_coeff,
              HahnSeries.coeff_single_same] at h1
            exact one_ne_zero h1
          -- Show (Q.map (ramifyToPuiseux M hM_pos)).eval (u ^ p * z₀) = 0
          have hR_eval : (R.map toPuis).eval z₀ = 0 := by
            have hev := congrArg (fun F => (F.map toPuis).eval z₀) hR_fac
            rw [Polynomial.map_mul, Polynomial.eval_mul, hz₀, zero_mul] at hev
            exact hev
          have hQR_eval : (Q.map (ramifyToPuiseux M hM_pos)).eval (u ^ p * z₀) =
              u ^ ((d : ℤ) * p) * (R.map toPuis).eval z₀ := by
            -- Compare term by term!
            have hQmap_deg : (Q.map (ramifyToPuiseux M hM_pos)).natDegree = d := by
              rw [Polynomial.natDegree_map_eq_of_injective hQ_inj Q, hQ_deg]
            have htoPuis_inj : Function.Injective toPuis :=
              (ramifyToPuiseux (K := K) Mq hMq_pos).injective.comp
                (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K))
            have hRmap_deg : (R.map toPuis).natDegree = d := by
              rw [Polynomial.natDegree_map_eq_of_injective htoPuis_inj R, hR_deg]
            rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, hQmap_deg, hRmap_deg,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [Polynomial.coeff_map, toPuis, RingHom.comp_apply]
            have hpow : (u ^ p * z₀) ^ i = u ^ ((i : ℤ) * p) * z₀ ^ i := by
              rw [mul_pow, ← zpow_natCast (u ^ p) i, ← zpow_mul, mul_comm p (i : ℤ)]
            rw [hpow]
            -- Need: ramifyToPuiseux M hM_pos (Q.coeff i) * u ^ ((i : ℤ) * p) =
            --       u ^ ((d : ℤ) * p) * ramifyToPuiseux Mq hMq_pos (HahnSeries.ofPowerSeries ℤ K (R.coeff i))
            by_cases hQi : Q.coeff i = 0
            · have hRi0 : R.coeff i = 0 := by
                ext n; rw [hR_coeff i n, ite_eq_left (Finset.mem_range.mp hi), hQi, map_zero,
                  HahnSeries.coeff_zero, map_zero]
              simp [hQi, hRi0]
            · have hram_eq : ramifyToPuiseux M hM_pos (Q.coeff i) =
                  ramifyToPuiseux Mq hMq_pos (laurentRamify q hq_pos (Q.coeff i)) := by
                ext r
                change (ramifyToHahn M hM_pos (Q.coeff i)).coeff r =
                  (ramifyToHahn Mq hMq_pos (laurentRamify q hq_pos (Q.coeff i))).coeff r
                by_cases h1 : ∃ z₁ : ℤ, (divRatHom M) z₁ = r
                · obtain ⟨z₁, hz₁⟩ := h1
                  have hz₂ : (divRatHom M) z₁ = (divRatHom Mq) ((q : ℤ) * z₁) := by
                    simp only [divRatHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Mq]
                    push_cast
                    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
                    field_simp [hq0]
                  rw [← hz₁, ramifyToHahn, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_mk_coeff]
                  conv_rhs =>
                    rw [hz₂, ramifyToHahn, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_mk_coeff]
                  exact (laurentRamify_coeff q hq_pos (Q.coeff i) z₁).symm
                · rw [ramifyToHahn, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_of_notMem_range h1]
                  by_cases h2 : ∃ z₂ : ℤ, (divRatHom Mq) z₂ = r
                  · obtain ⟨z₂, hz₂⟩ := h2
                    rw [← hz₂, ramifyToHahn, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_mk_coeff]
                    symm
                    apply laurentRamify_of_notMem q hq_pos (Q.coeff i)
                    rintro ⟨z₁, hz₁⟩
                    apply h1
                    refine ⟨z₁, ?_⟩
                    rw [← hz₂, ← hz₁]
                    simp only [divRatHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Mq]
                    push_cast
                    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
                    field_simp [hq0]
                  · rw [ramifyToHahn, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_of_notMem_range h2]
              have hlaur_eq : laurentRamify q hq_pos (Q.coeff i) =
                  HahnSeries.single ((d : ℤ) * p - (i : ℤ) * p) 1 *
                    HahnSeries.ofPowerSeries ℤ K (R.coeff i) := by
                ext z
                rw [HahnSeries.coeff_single_mul]
                rcases lt_or_ge z ((d : ℤ) * p - (i : ℤ) * p) with hlt | hge
                · have hneg : (HahnSeries.ofPowerSeries ℤ K (R.coeff i)).coeff
                      (z - ((d : ℤ) * p - (i : ℤ) * p)) = 0 := by
                    rw [HahnSeries.ofPowerSeries_apply]
                    exact HahnSeries.embDomain_of_notMem_range (by
                      rintro ⟨n, hn⟩
                      change (n : ℤ) = _ at hn
                      omega)
                  rw [hneg, mul_zero]
                  by_cases hid : i = d
                  · have hd1 : Q.coeff i = 1 := by rw [hid, ← hQ_deg]; exact hQ_monic.leadingCoeff
                    rw [hid, sub_self] at hlt
                    rw [hd1, map_one, HahnSeries.coeff_one, ite_eq_right (by omega)]
                  · have hiS : i ∈ S :=
                      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hQi⟩
                    have hsl := hslope_le i hiS
                    have hbound : (d - i : ℤ) * p = (d : ℤ) * p - (i : ℤ) * p := by ring
                    have hid_le : i ≤ d := by omega
                    have hlt' : z < (q : ℤ) * (Q.coeff i).order := by
                      dsimp only [p] at *
                      nlinarith
                    by_cases h : ∃ z' : ℤ, (q : ℤ) * z' = z
                    · obtain ⟨z', hz'⟩ := h
                      rw [← hz', laurentRamify_coeff]
                      have hz'_lt : z' < (Q.coeff i).order := by
                        have hq0 : (0 : ℤ) < q := Int.natCast_pos.mpr hq_pos
                        nlinarith
                      exact HahnSeries.coeff_eq_zero_of_lt_order hz'_lt
                    · exact laurentRamify_of_notMem q hq_pos (Q.coeff i) h
                · have hge0 : 0 ≤ z - ((d : ℤ) * p - (i : ℤ) * p) := by omega
                  let n := (z - ((d : ℤ) * p - (i : ℤ) * p)).toNat
                  have hn : (n : ℤ) = z - ((d : ℤ) * p - (i : ℤ) * p) := Int.toNat_of_nonneg hge0
                  have hps : (HahnSeries.ofPowerSeries ℤ K (R.coeff i)).coeff
                      (z - ((d : ℤ) * p - (i : ℤ) * p)) = (R.coeff i).coeff n := by
                    rw [← hn]
                    exact ofPowerSeries_apply_coeff _ _
                  rw [hps, one_mul, hR_coeff i n, ite_eq_left (Finset.mem_range.mp hi), hn]
                  congr 1; ring
              have hu_pow : ∀ k : ℤ,
                  ramifyToPuiseux Mq hMq_pos (HahnSeries.single k 1) = u ^ k := by
                have hinv : HahnSeries.single (1 : ℤ) (1 : K) * HahnSeries.single (-1 : ℤ) (1 : K) = 1 := by
                  simp [HahnSeries.single_mul_single]
                have hpow_nat : ∀ n : ℕ, HahnSeries.single (n : ℤ) (1 : K) =
                    (HahnSeries.single (1 : ℤ) (1 : K)) ^ n := fun n => by
                  rw [HahnSeries.single_pow]; simp
                have hpow_neg : ∀ n : ℕ, HahnSeries.single (-(n : ℤ)) (1 : K) =
                    (HahnSeries.single (1 : ℤ) (1 : K)) ^ (-(n : ℤ)) := fun n => by
                  rw [zpow_neg, zpow_natCast, ← hpow_nat n]
                  apply eq_inv_of_mul_eq_one_left
                  simp [HahnSeries.single_mul_single]
                intro k
                cases k with
                | ofNat n =>
                  change ramifyToPuiseux Mq hMq_pos (HahnSeries.single (n : ℤ) 1) = u ^ (n : ℤ)
                  rw [hpow_nat n, map_pow, zpow_natCast]
                | negSucc n =>
                  have hk : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
                  rw [hk, hpow_neg (n + 1), map_zpow₀]
              rw [hram_eq, hlaur_eq, map_mul, hu_pow, mul_assoc]
              have hu_eq : u ^ ((d : ℤ) * p - (i : ℤ) * p) *
                  (ramifyToPuiseux Mq hMq_pos (HahnSeries.ofPowerSeries ℤ K (R.coeff i)) *
                    u ^ ((i : ℤ) * p)) =
                  u ^ ((d : ℤ) * p) *
                    ramifyToPuiseux Mq hMq_pos (HahnSeries.ofPowerSeries ℤ K (R.coeff i)) := by
                rw [mul_left_comm, ← zpow_add₀ hu_ne, sub_add_cancel, mul_comm]
              calc u ^ ((d : ℤ) * p - (i : ℤ) * p) *
                    (ramifyToPuiseux Mq hMq_pos (HahnSeries.ofPowerSeries ℤ K (R.coeff i)) *
                      (u ^ ((i : ℤ) * p) * z₀ ^ i))
                  = (u ^ ((d : ℤ) * p - (i : ℤ) * p) *
                      (ramifyToPuiseux Mq hMq_pos (HahnSeries.ofPowerSeries ℤ K (R.coeff i)) *
                        u ^ ((i : ℤ) * p))) * z₀ ^ i := by ring
                _ = u ^ ((d : ℤ) * p) *
                      (ramifyToPuiseux Mq hMq_pos (HahnSeries.ofPowerSeries ℤ K (R.coeff i)) *
                        z₀ ^ i) := by rw [hu_eq, mul_assoc]
          rw [hR_eval, mul_zero] at hQR_eval
          refine ⟨u ^ p * z₀ - shift, ?_⟩
          have hP₂_ev : P₂.eval (u ^ p * z₀) = 0 := by
            rwa [← hQ_map]
          have hP₁_ev : P₁.eval (u ^ p * z₀ - shift) = 0 := by
            simpa [P₂, Polynomial.eval_comp] using hP₂_ev
          simpa [P₁, Polynomial.eval_mul, hlc] using hP₁_ev
  exact hstrong P.natDegree hP P rfl

/-- `PuiseuxSeries K` is algebraically closed when `K` is algebraically closed of
characteristic `0`. -/
theorem puiseux_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    IsAlgClosed (PuiseuxSeries K) :=
  IsAlgClosed.of_exists_root _ fun P _ hirr =>
    puiseux_exists_root K P (Nat.pos_of_ne_zero fun h0 =>
      hirr.not_isUnit (Polynomial.isUnit_iff.mpr ⟨P.coeff 0,
        isUnit_iff_ne_zero.mpr (fun hc0 => by
          apply hirr.ne_zero
          have hP0 := Polynomial.eq_C_of_natDegree_eq_zero h0
          rw [hP0, hc0, map_zero]),
        (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩))

/-- Every nonconstant polynomial over `LaurentSeries K = K((t))` has a root in `PuiseuxSeries K`. -/
theorem puiseux_exists_root_over_laurent (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (P : Polynomial (LaurentSeries K)) (hP : 0 < P.natDegree) :
    ∃ y : PuiseuxSeries K, (P.map (laurentToPuiseux K)).eval y = 0 := by
  apply puiseux_exists_root K (P.map (laurentToPuiseux K))
  rwa [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (laurentToPuiseux K))]

end MainTheorem

end PuiseuxTheorem
