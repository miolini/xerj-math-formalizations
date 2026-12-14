/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The Hilbert-Speiser Theorem

This file formalizes the Hilbert-Speiser theorem for cyclotomic extensions `ℚ(ζ_m)/ℚ` of
squarefree conductor `m ≥ 1`:

* `HilbertSpeiser.conjSpan_eq_adjoin`: for any squarefree `m ≥ 1` and primitive `m`-th root of
  unity `ζ` in a `ℚ`-algebra `L`, the `ℤ`-span of the Galois conjugates `{ζ^u | u ∈ (ℤ/mℤ)ˣ}`
  equals `ℤ[ζ]`.
* `HilbertSpeiser.normalBasis`: for a squarefree conductor `m ≥ 1`, the Galois conjugates
  `{σ_u(ζ_m) | u ∈ (ℤ/mℤ)ˣ}` form a normal `ℤ`-basis of `ℤ[ζ_m]`.
* `HilbertSpeiser.hilbert_speiser`: for any subgroup `H ≤ (ℤ/mℤ)ˣ`, the trace element
  `θ = ∑_{h ∈ H} σ_h(ζ_m)` generates a normal `ℤ`-basis `{σ_c(θ) | c ∈ (ℤ/mℤ)ˣ / H}` of the
  fixed subring `ℤ[ζ_m]^H` over `ℤ`.
-/

@[expose] public section

namespace HilbertSpeiser

section SpanSection

variable {L : Type*} [Field L] [CharZero L]

omit [CharZero L] in
private lemma pow_eq_pow_of_modEq {m : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ m)
    {a b : ℕ} (h : a ≡ b [MOD m]) : ζ ^ a = ζ ^ b := by
  have hdiv : ∀ x y : ℕ, x ≤ y → x ≡ y [MOD m] → ζ ^ x = ζ ^ y := by
    intro x y hxy hmod
    have hdvd : m ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp hmod
    rcases hdvd with ⟨k, hk⟩
    have hy : y = x + m * k := by omega
    rw [hy, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  rcases le_total a b with hab | hba
  · exact hdiv a b hab h
  · exact (hdiv b a hba h.symm).symm

omit [CharZero L] in
/-- For a prime `p` and a primitive `p`-th root of unity `ζ : L`, every power `ζ^k` lies in the
`ℤ`-span of `{ζ ^ u.val | u : (ZMod p)ˣ}`. -/
lemma pow_mem_conjSpan_of_prime {p : ℕ} (hp : Nat.Prime p) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (k : ℕ) :
    ζ ^ k ∈ Submodule.span ℤ (Set.range fun u : (ZMod p)ˣ => ζ ^ (u : ZMod p).val) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsum : ∑ i ∈ Finset.range p, ζ ^ i = 0 := hζ.geom_sum_eq_zero hp.one_lt
  have hone : (1 : L) ∈ Submodule.span ℤ (Set.range fun u : (ZMod p)ˣ => ζ ^ (u : ZMod p).val) := by
    have hsplit : (1 : L) + ∑ i ∈ Finset.Ico 1 p, ζ ^ i = 0 := by
      have hico := Finset.sum_eq_sum_Ico_succ_bot hp.pos (fun i => ζ ^ i)
      rw [pow_zero, Nat.Ico_zero_eq_range] at hico
      rw [← hico]
      exact hsum
    have h1 : (1 : L) = -∑ i ∈ Finset.Ico 1 p, ζ ^ i := eq_neg_of_add_eq_zero_left hsplit
    rw [h1]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hi_cop : Nat.Coprime i p :=
      (hp.coprime_iff_not_dvd.mpr fun hdvd => absurd (Nat.le_of_dvd hi.1 hdvd) (by omega)).symm
    let u : (ZMod p)ˣ := ZMod.unitOfCoprime i hi_cop
    apply Submodule.subset_span
    refine ⟨u, ?_⟩
    have hu : (u : ZMod p).val = i := by
      simp [u, ZMod.val_natCast, Nat.mod_eq_of_lt hi.2]
    dsimp only
    rw [hu]
  have hrem : k % p < p := Nat.mod_lt k hp.pos
  have hpow : ζ ^ k = ζ ^ (k % p) := by
    conv_lhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [hpow]
  rcases Nat.eq_zero_or_pos (k % p) with h0 | hpos
  · rw [h0, pow_zero]
    exact hone
  · have hk_cop : Nat.Coprime (k % p) p :=
      (hp.coprime_iff_not_dvd.mpr fun hdvd => absurd (Nat.le_of_dvd hpos hdvd) (by omega)).symm
    let u : (ZMod p)ˣ := ZMod.unitOfCoprime (k % p) hk_cop
    apply Submodule.subset_span
    refine ⟨u, ?_⟩
    have hu : (u : ZMod p).val = k % p := by
      simp [u, ZMod.val_natCast]
    dsimp only
    rw [hu]

omit [CharZero L] in
/-- For a squarefree `m ≥ 1` and a primitive `m`-th root of unity `ζ : L`, every power `ζ^k` lies
in the `ℤ`-span of `{ζ ^ u.val | u : (ZMod m)ˣ}`. -/
lemma pow_mem_conjSpan_of_squarefree :
    ∀ (m : ℕ), Squarefree m → ∀ {ζ : L}, IsPrimitiveRoot ζ m → ∀ k : ℕ,
      ζ ^ k ∈ Submodule.span ℤ (Set.range fun u : (ZMod m)ˣ => ζ ^ (u : ZMod m).val) := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ζ hζ k
    by_cases hm1 : m = 1
    · subst hm1
      have h1 : ζ = 1 := by simpa using hζ.pow_eq_one
      rw [h1]
      simp only [one_pow]
      apply Submodule.subset_span
      exact ⟨1, by simp⟩
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      obtain ⟨n, rfl⟩ := hpm
      have hcop : Nat.Coprime p n := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hdp : Nat.gcd p n ∣ p := Nat.gcd_dvd_left p n
        have hdn : Nat.gcd p n ∣ n := Nat.gcd_dvd_right p n
        have hd2 : Nat.gcd p n * Nat.gcd p n ∣ p * n := mul_dvd_mul hdp hdn
        exact Nat.isUnit_iff.mp (hm (Nat.gcd p n) hd2)
      have hn_sq : Squarefree n := hm.of_mul_right
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_sq.ne_zero
      have hmn_lt : n < p * n := lt_mul_of_one_lt_left hn_pos hp.one_lt
      have : NeZero n := ⟨hn_pos.ne'⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      let pn_inv_n : (ZMod n)ˣ := (ZMod.unitOfCoprime p hcop)⁻¹
      let np_inv_p : (ZMod p)ˣ := (ZMod.unitOfCoprime n hcop.symm)⁻¹
      let a : ℕ := (pn_inv_n : ZMod n).val
      let b : ℕ := (np_inv_p : ZMod p).val
      have ha_cop : Nat.Coprime a n := by
        have hunit : IsUnit (a : ZMod n) := by
          dsimp [a]
          rw [ZMod.natCast_zmod_val]
          exact pn_inv_n.isUnit
        exact (ZMod.isUnit_iff_coprime a n).mp hunit
      have hb_cop : Nat.Coprime b p := by
        have hunit : IsUnit (b : ZMod p) := by
          dsimp [b]
          rw [ZMod.natCast_zmod_val]
          exact np_inv_p.isUnit
        exact (ZMod.isUnit_iff_coprime b p).mp hunit
      let ζp : L := ζ ^ (b * n)
      let ζn : L := ζ ^ (a * p)
      have hζp : IsPrimitiveRoot ζp p := by
        have h0 : IsPrimitiveRoot (ζ ^ n) p := by
          have := hζ.pow (mul_pos hp.pos hn_pos) (mul_comm p n)
          simpa [mul_comm p n] using this
        have h1 := h0.pow_of_coprime b hb_cop
        rwa [← pow_mul, mul_comm n b] at h1
      have hζn : IsPrimitiveRoot ζn n := by
        have h0 : IsPrimitiveRoot (ζ ^ p) n := hζ.pow (mul_pos hp.pos hn_pos) rfl
        have h1 := h0.pow_of_coprime a ha_cop
        rwa [← pow_mul, mul_comm p a] at h1
      have hprod : ζp * ζn = ζ := by
        have hmodp : b * n ≡ 1 [MOD p] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          push_cast [b]
          rw [ZMod.natCast_zmod_val]
          change (np_inv_p : ZMod p) * (ZMod.unitOfCoprime n hcop.symm : ZMod p) = 1
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have hmodn : a * p ≡ 1 [MOD n] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          push_cast [a]
          rw [ZMod.natCast_zmod_val]
          change (pn_inv_n : ZMod n) * (ZMod.unitOfCoprime p hcop : ZMod n) = 1
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have hmod_bn_n : b * n ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr ⟨b, by ring⟩
        have hmod_ap_p : a * p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr ⟨a, by ring⟩
        have hmod_sum_p : b * n + a * p ≡ 1 [MOD p] := by
          simpa using hmodp.add hmod_ap_p
        have hmod_sum_n : b * n + a * p ≡ 1 [MOD n] := by
          simpa using hmod_bn_n.add hmodn
        have hmod_sum : b * n + a * p ≡ 1 [MOD p * n] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_sum_p, hmod_sum_n⟩
        rw [← pow_add]
        have hpow_eq := pow_eq_pow_of_modEq hζ hmod_sum
        simpa using hpow_eq
      let crt : (ZMod (p * n))ˣ ≃* (ZMod p)ˣ × (ZMod n)ˣ :=
        (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
      have hterm : ∀ (u : (ZMod p)ˣ) (v : (ZMod n)ˣ),
          ζp ^ (u : ZMod p).val * ζn ^ (v : ZMod n).val =
            ζ ^ ((crt.symm (u, v) : ZMod (p * n)).val) := by
        intro u v
        let w := crt.symm (u, v)
        have hwp : ((w : ZMod (p * n)).val : ZMod p) = (u : ZMod p) := by
          have hw : ((crt w).1 : ZMod p) = (u : ZMod p) :=
            congrArg (fun x : (ZMod p)ˣ × (ZMod n)ˣ => (x.1 : ZMod p))
              (crt.apply_symm_apply (u, v))
          rw [← ZMod.cast_natCast (dvd_mul_right p n), ZMod.natCast_zmod_val]
          simpa [crt, MulEquiv.prodUnits, ZMod.chineseRemainder, ZMod.castHom_apply] using hw
        have hwn : ((w : ZMod (p * n)).val : ZMod n) = (v : ZMod n) := by
          have hw : ((crt w).2 : ZMod n) = (v : ZMod n) :=
            congrArg (fun x : (ZMod p)ˣ × (ZMod n)ˣ => (x.2 : ZMod n))
              (crt.apply_symm_apply (u, v))
          rw [← ZMod.cast_natCast (dvd_mul_left n p), ZMod.natCast_zmod_val]
          simpa [crt, MulEquiv.prodUnits, ZMod.chineseRemainder, ZMod.castHom_apply] using hw
        have hmp : (w : ZMod (p * n)).val ≡ (u : ZMod p).val [MOD p] := by
          rw [← ZMod.natCast_eq_natCast_iff, hwp, ZMod.natCast_zmod_val]
        have hmn : (w : ZMod (p * n)).val ≡ (v : ZMod n).val [MOD n] := by
          rw [← ZMod.natCast_eq_natCast_iff, hwn, ZMod.natCast_zmod_val]
        have hp_eq : ζp ^ (u : ZMod p).val = ζp ^ (w : ZMod (p * n)).val :=
          (pow_eq_pow_of_modEq hζp hmp).symm
        have hn_eq : ζn ^ (v : ZMod n).val = ζn ^ (w : ZMod (p * n)).val :=
          (pow_eq_pow_of_modEq hζn hmn).symm
        rw [hp_eq, hn_eq, ← mul_pow, hprod]
      have hpk : ζp ^ k ∈ Submodule.span ℤ (Set.range fun u : (ZMod p)ˣ => ζp ^ (u : ZMod p).val) :=
        pow_mem_conjSpan_of_prime hp hζp k
      have hnk : ζn ^ k ∈ Submodule.span ℤ (Set.range fun v : (ZMod n)ˣ => ζn ^ (v : ZMod n).val) :=
        ih n hmn_lt hn_sq hζn k
      rw [← hprod, mul_pow]
      have hmul_span : ∀ x ∈ Submodule.span ℤ (Set.range fun u : (ZMod p)ˣ => ζp ^ (u : ZMod p).val),
          ∀ y ∈ Submodule.span ℤ (Set.range fun v : (ZMod n)ˣ => ζn ^ (v : ZMod n).val),
          x * y ∈ Submodule.span ℤ (Set.range fun w : (ZMod (p * n))ˣ => ζ ^ (w : ZMod (p * n)).val) := by
        intro x hx y hy
        induction hx using Submodule.span_induction with
        | mem _ hu =>
          rcases hu with ⟨u, rfl⟩
          induction hy using Submodule.span_induction with
          | mem _ hv =>
            rcases hv with ⟨v, rfl⟩
            rw [hterm u v]
            exact Submodule.subset_span ⟨crt.symm (u, v), rfl⟩
          | zero => simp
          | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
          | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
        | zero => simp
        | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
        | smul c _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
      simpa [hprod] using hmul_span (ζp ^ k) hpk (ζn ^ k) hnk

omit [CharZero L] in
/-- For a squarefree `m ≥ 1` and primitive `m`-th root of unity `ζ : L`, the `ℤ`-span of the
Galois conjugates `{ζ ^ u.val | u : (ZMod m)ˣ}` equals `ℤ[ζ]` (as `ℤ`-submodules of `L`). -/
theorem conjSpan_eq_adjoin {m : ℕ} (hm : Squarefree m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    Submodule.span ℤ (Set.range fun u : (ZMod m)ˣ => ζ ^ (u : ZMod m).val) =
      (Algebra.adjoin ℤ ({ζ} : Set L)).toSubmodule := by
  have : NeZero m := ⟨hm.ne_zero⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _
  · intro x hx
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    rcases hx with ⟨f, rfl⟩
    change Polynomial.aeval ζ f ∈ _
    rw [Polynomial.aeval_eq_sum_range]
    apply Submodule.sum_mem
    intro k _
    rw [zsmul_eq_mul]
    have hpow := pow_mem_conjSpan_of_squarefree m hm hζ k
    simpa [Algebra.smul_def] using Submodule.smul_mem _ (f.coeff k) hpow

end SpanSection

section NormalBasisSection

open Classical

variable (L : Type*) [Field L] [CharZero L] {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ L]
  (hm : Squarefree m)

/-- The Galois action of `(ZMod m)ˣ` on `L` via `IsCyclotomicExtension.autEquivPow`. -/
noncomputable def galoisAut (u : (ZMod m)ˣ) : L ≃ₐ[ℚ] L :=
  (IsCyclotomicExtension.autEquivPow L
    (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hm.ne_zero))).symm u

lemma galoisAut_zeta (u : (ZMod m)ˣ) :
    galoisAut L hm u (IsCyclotomicExtension.zeta m ℚ L) =
      IsCyclotomicExtension.zeta m ℚ L ^ (u : ZMod m).val :=
  IsCyclotomicExtension.autEquivPow_symm_apply_zeta L
    (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hm.ne_zero)) u

lemma galoisAut_mem_adjoin (u : (ZMod m)ˣ) {x : L}
    (hx : x ∈ Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L)) :
    galoisAut L hm u x ∈ Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  rcases hx with ⟨f, rfl⟩
  change (galoisAut L hm u) (Polynomial.aeval (IsCyclotomicExtension.zeta m ℚ L) f) ∈ _
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  apply Subalgebra.sum_mem
  intro k _
  rw [map_zsmul, map_pow, galoisAut_zeta]
  exact Subalgebra.zsmul_mem (Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L))
    (Subalgebra.pow_mem (Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L))
      (Subalgebra.pow_mem (Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L))
        (Algebra.subset_adjoin (Set.mem_singleton _)) _) _) _

/-- Restriction of `galoisAut L hm u` to the cyclotomic ring of integers `ℤ[ζ_m]`. -/
noncomputable def galoisAutAdjoin (u : (ZMod m)ˣ) :
    Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L) ≃ₐ[ℤ]
      Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L) where
  toFun x := ⟨galoisAut L hm u x.1, galoisAut_mem_adjoin L hm u x.2⟩
  invFun x := ⟨galoisAut L hm u⁻¹ x.1, galoisAut_mem_adjoin L hm u⁻¹ x.2⟩
  left_inv x := by
    ext
    change (galoisAut L hm u⁻¹) ((galoisAut L hm u) x.1) = x.1
    change (galoisAut L hm u⁻¹ * galoisAut L hm u) x.1 = x.1
    rw [galoisAut, galoisAut, ← map_mul, inv_mul_cancel, map_one]; rfl
  right_inv x := by
    ext
    change (galoisAut L hm u) ((galoisAut L hm u⁻¹) x.1) = x.1
    change (galoisAut L hm u * galoisAut L hm u⁻¹) x.1 = x.1
    rw [galoisAut, galoisAut, ← map_mul, mul_inv_cancel, map_one]; rfl
  map_mul' _ _ := by ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The `ℚ`-linear independence of the Galois conjugates `{σ_u(ζ_m) | u : (ZMod m)ˣ}` in `L`. -/
theorem linearIndependent_galoisConj_rat :
    LinearIndependent ℚ (fun u : (ZMod m)ˣ => galoisAut L hm u (IsCyclotomicExtension.zeta m ℚ L)) := by
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta m ℚ L) m :=
    IsCyclotomicExtension.zeta_spec m ℚ L
  have hspan_z : Submodule.span ℤ
      (Set.range fun u : (ZMod m)ˣ => galoisAut L hm u (IsCyclotomicExtension.zeta m ℚ L)) =
      (Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L)).toSubmodule := by
    simpa only [galoisAut_zeta] using conjSpan_eq_adjoin hm hζ
  have hspan_q : ⊤ ≤ Submodule.span ℚ
      (Set.range fun u : (ZMod m)ˣ => galoisAut L hm u (IsCyclotomicExtension.zeta m ℚ L)) := by
    have hadj : Algebra.adjoin ℚ ({IsCyclotomicExtension.zeta m ℚ L} : Set L) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
    intro x _
    have hx : x ∈ (Algebra.adjoin ℚ ({IsCyclotomicExtension.zeta m ℚ L} : Set L)).toSubmodule := by
      rw [hadj]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    rcases hx with ⟨f, rfl⟩
    change Polynomial.aeval (IsCyclotomicExtension.zeta m ℚ L) f ∈ _
    rw [Polynomial.aeval_eq_sum_range]
    apply Submodule.sum_mem
    intro k _
    rw [Algebra.smul_def]
    have hmem_z : IsCyclotomicExtension.zeta m ℚ L ^ k ∈
        (Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L)).toSubmodule :=
      Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _
    rw [← hspan_z] at hmem_z
    have hmem_span_q : ∀ y ∈ Submodule.span ℤ
        (Set.range fun u : (ZMod m)ˣ => galoisAut L hm u (IsCyclotomicExtension.zeta m ℚ L)),
        y ∈ Submodule.span ℚ
        (Set.range fun u : (ZMod m)ˣ => galoisAut L hm u (IsCyclotomicExtension.zeta m ℚ L)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ h => exact Submodule.subset_span h
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul c _ _ ha =>
        rw [← Int.cast_smul_eq_zsmul ℚ]
        exact Submodule.smul_mem _ (c : ℚ) ha
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ (f.coeff k) (hmem_span_q _ hmem_z)
  have hfin : Module.finrank ℚ L = Nat.totient m :=
    IsCyclotomicExtension.finrank L
      (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hm.ne_zero))
  have hcard : Fintype.card (ZMod m)ˣ = Module.finrank ℚ L := by
    rw [hfin, ZMod.card_units_eq_totient]
  exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan_q hcard

/-- **Normal `ℤ`-basis of `ℤ[ζ_m]`** (first part of the Hilbert-Speiser theorem):
for squarefree `m ≥ 1`, the Galois conjugates `{σ_u(ζ_m) | u : (ZMod m)ˣ}` form a `ℤ`-basis of
`ℤ[ζ_m]`. -/
noncomputable def normalBasis :
    Module.Basis (ZMod m)ˣ ℤ (Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L)) := by
  let ζ := IsCyclotomicExtension.zeta m ℚ L
  have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ L
  let R := Algebra.adjoin ℤ ({ζ} : Set L)
  let b : (ZMod m)ˣ → R := fun u =>
    ⟨galoisAut L hm u ζ, galoisAut_mem_adjoin L hm u (Algebra.subset_adjoin rfl)⟩
  have hli : LinearIndependent ℤ b := by
    have hq := (linearIndependent_galoisConj_rat L hm).restrict_scalars (R := ℤ)
      (fun a b (h : a • (1 : ℚ) = b • 1) => by simpa using h)
    refine LinearIndependent.of_comp R.val.toLinearMap ?_
    convert hq
    rfl
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range b) := by
    have hspan_all : ∀ y ∈ Submodule.span ℤ (Set.range fun u : (ZMod m)ˣ => ζ ^ (u : ZMod m).val),
        ∀ hy : y ∈ R, (⟨y, hy⟩ : R) ∈ Submodule.span ℤ (Set.range b) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ h =>
        intro hyR
        rcases h with ⟨u, rfl⟩
        apply Submodule.subset_span
        refine ⟨u, ?_⟩
        ext
        dsimp [b, ζ]
        rw [galoisAut_zeta]
      | zero => intro hyR; exact Submodule.zero_mem _
      | add y₁ y₂ hy₁ hy₂ ha hb =>
        intro hyR
        have h1 : y₁ ∈ R := by
          change y₁ ∈ (Algebra.adjoin ℤ ({ζ} : Set L)).toSubmodule
          rw [← conjSpan_eq_adjoin hm hζ]
          exact hy₁
        have h2 : y₂ ∈ R := by
          change y₂ ∈ (Algebra.adjoin ℤ ({ζ} : Set L)).toSubmodule
          rw [← conjSpan_eq_adjoin hm hζ]
          exact hy₂
        change (⟨y₁, h1⟩ : R) + ⟨y₂, h2⟩ ∈ Submodule.span ℤ (Set.range b)
        exact Submodule.add_mem _ (ha h1) (hb h2)
      | smul c y₁ hy₁ ha =>
        intro hyR
        have h1 : y₁ ∈ R := by
          change y₁ ∈ (Algebra.adjoin ℤ ({ζ} : Set L)).toSubmodule
          rw [← conjSpan_eq_adjoin hm hζ]
          exact hy₁
        change c • (⟨y₁, h1⟩ : R) ∈ Submodule.span ℤ (Set.range b)
        exact Submodule.smul_mem _ c (ha h1)
    intro ⟨x, hx⟩ _
    have hmem : x ∈ Submodule.span ℤ (Set.range fun u : (ZMod m)ˣ => ζ ^ (u : ZMod m).val) := by
      rw [conjSpan_eq_adjoin hm hζ]
      exact hx
    exact hspan_all x hmem hx
  exact Module.Basis.mk hli hspan

/-- The fixed subring `ℤ[ζ_m]^H` under a subgroup `H ≤ (ZMod m)ˣ`. -/
def fixedSubring (H : Subgroup (ZMod m)ˣ) :
    Subalgebra ℤ (Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L)) where
  carrier := {x | ∀ h ∈ H, galoisAutAdjoin L hm h x = x}
  mul_mem' hx hy h hh := by simp [hx h hh, hy h hh]
  one_mem' _ _ := by simp
  add_mem' hx hy h hh := by simp [hx h hh, hy h hh]
  zero_mem' _ _ := by simp
  algebraMap_mem' c h _ := by simp

/-- The trace element `θ_H = ∑_{h ∈ H} σ_h(ζ_m)` in `ℤ[ζ_m]^H`. -/
noncomputable def traceGen (H : Subgroup (ZMod m)ˣ) : fixedSubring L hm H :=
  ⟨∑ h : H, ⟨galoisAut L hm h.1 (IsCyclotomicExtension.zeta m ℚ L),
      galoisAut_mem_adjoin L hm h.1 (Algebra.subset_adjoin rfl)⟩, by
    intro h₀ hh₀
    ext
    simp only [galoisAutAdjoin, AlgEquiv.coe_mk, Equiv.coe_fn_mk, map_sum]
    push_cast
    have hbij : Function.Bijective (fun h : H => (⟨h₀ * h.1, H.mul_mem hh₀ h.2⟩ : H)) := by
      refine ⟨fun a b hab => Subtype.ext (mul_left_cancel (congrArg Subtype.val hab)), ?_⟩
      intro b
      refine ⟨⟨h₀⁻¹ * b.1, H.mul_mem (H.inv_mem hh₀) b.2⟩, ?_⟩
      ext; simp
    rw [← Fintype.sum_bijective _ hbij _ (fun h => galoisAut L hm h.1 (IsCyclotomicExtension.zeta m ℚ L))]
    intro h
    simp [galoisAut, ← AlgEquiv.mul_apply, ← map_mul]⟩

/-- The conjugate of `traceGen L hm H` by a coset `c : (ZMod m)ˣ ⧸ H`, well-defined since
`(ZMod m)ˣ` is abelian. -/
noncomputable def traceConj (H : Subgroup (ZMod m)ˣ) (c : (ZMod m)ˣ ⧸ H) :
    fixedSubring L hm H :=
  Quotient.liftOn c
    (fun g => ⟨galoisAutAdjoin L hm g (traceGen L hm H).1, by
      intro h hh
      ext
      have hcomm : h * g = g * h := mul_comm h g
      change (galoisAut L hm h) ((galoisAut L hm g) (traceGen L hm H).1.1) =
        (galoisAut L hm g) (traceGen L hm H).1.1
      have h1 : (galoisAut L hm h) ((galoisAut L hm g) (traceGen L hm H).1.1) =
          (galoisAut L hm g) ((galoisAut L hm h) (traceGen L hm H).1.1) := by
        simp [galoisAut, ← AlgEquiv.mul_apply, ← map_mul, hcomm]
      rw [h1]
      have h2 := congrArg (fun z : Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L) => z.1)
        ((traceGen L hm H).2 h hh)
      change (galoisAut L hm h) (traceGen L hm H).1.1 = (traceGen L hm H).1.1 at h2
      rw [h2]⟩)
    (fun g₁ g₂ hrel => by
      apply Subtype.ext
      apply Subtype.ext
      change QuotientGroup.leftRel H g₁ g₂ at hrel
      rw [QuotientGroup.leftRel_apply] at hrel
      have h_eq : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      have hfix := congrArg (fun z : Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L) => z.1)
        ((traceGen L hm H).2 (g₁⁻¹ * g₂) hrel)
      change (galoisAut L hm (g₁⁻¹ * g₂)) (traceGen L hm H).1.1 = (traceGen L hm H).1.1 at hfix
      change (galoisAut L hm g₁) (traceGen L hm H).1.1 = (galoisAut L hm g₂) (traceGen L hm H).1.1
      have hgal : galoisAut L hm g₂ = galoisAut L hm g₁ * galoisAut L hm (g₁⁻¹ * g₂) := by
        rw [galoisAut, galoisAut, galoisAut, ← map_mul]
        conv_lhs => rw [h_eq]
      rw [hgal, AlgEquiv.mul_apply, hfix])

/-- **Hilbert-Speiser Theorem**:
for any squarefree conductor `m ≥ 1` and any subgroup `H ≤ (ZMod m)ˣ`, the Galois conjugates
`{σ_c(θ_H) | c ∈ (ZMod m)ˣ / H}` of the trace element `θ_H = ∑_{h ∈ H} σ_h(ζ_m)` form a normal
`ℤ`-basis of the fixed subring `ℤ[ζ_m]^H`. -/
noncomputable def hilbert_speiser (H : Subgroup (ZMod m)ˣ) :
    Module.Basis ((ZMod m)ˣ ⧸ H) ℤ (fixedSubring L hm H) := by
  let b := normalBasis L hm
  have hb_apply : ∀ u : (ZMod m)ˣ, (b u).1 = galoisAut L hm u (IsCyclotomicExtension.zeta m ℚ L) :=
    fun u => by simp [b, normalBasis, Module.Basis.coe_mk]
  have hconj_eq : ∀ g : (ZMod m)ˣ,
      ((traceConj L hm H (QuotientGroup.mk g)).1 :
        Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L)) =
      ∑ h : H, b (g * h.1) := by
    intro g
    ext
    simp only [traceConj, Quotient.liftOn_mk, galoisAutAdjoin, AlgEquiv.coe_mk,
      Equiv.coe_fn_mk, traceGen, map_sum]
    push_cast
    simp only [hb_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp [galoisAut, ← AlgEquiv.mul_apply, map_mul]
  have hli : LinearIndependent ℤ (traceConj L hm H) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hf' : (∑ c : (ZMod m)ˣ ⧸ H, f c • (traceConj L hm H c).1 :
        Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L)) = 0 := by
      have := congrArg (fun x : fixedSubring L hm H => (x.1 :
        Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta m ℚ L} : Set L))) hf
      simpa using this
    have hsum : ∑ u : (ZMod m)ˣ, f (QuotientGroup.mk u) • b u = 0 := by
      have hpart : ∑ c : (ZMod m)ˣ ⧸ H, ∑ h : H, f c • b (Quotient.out c * h.1) = 0 := by
        rw [← hf']
        refine Finset.sum_congr rfl fun c _ => ?_
        have hc : QuotientGroup.mk (Quotient.out c) = c := Quotient.out_eq c
        conv_rhs => rw [← hc, hconj_eq (Quotient.out c), Finset.smul_sum]
        rw [hc]
      have hbij : Function.Bijective (fun p : ((ZMod m)ˣ ⧸ H) × H => Quotient.out p.1 * p.2.1) := by
        refine ⟨fun p₁ p₂ hp => ?_, fun u => ?_⟩
        · have hc : QuotientGroup.mk (Quotient.out p₁.1 * p₁.2.1) =
              QuotientGroup.mk (Quotient.out p₂.1 * p₂.2.1) :=
            congrArg (QuotientGroup.mk : (ZMod m)ˣ → (ZMod m)ˣ ⧸ H) hp
          have h1 : (QuotientGroup.mk (Quotient.out p₁.1 * p₁.2.1) : (ZMod m)ˣ ⧸ H) = p₁.1 := by
            simp [Quotient.out_eq]
          have h2 : (QuotientGroup.mk (Quotient.out p₂.1 * p₂.2.1) : (ZMod m)ˣ ⧸ H) = p₂.1 := by
            simp [Quotient.out_eq]
          have hp1 : p₁.1 = p₂.1 := h1.symm.trans (hc.trans h2)
          rcases p₁ with ⟨c₁, h₁⟩; rcases p₂ with ⟨c₂, h₂⟩
          dsimp at hp1; subst hp1
          congr 1
          exact Subtype.ext (mul_left_cancel hp)
        · refine ⟨(QuotientGroup.mk u, ⟨(Quotient.out (QuotientGroup.mk u : (ZMod m)ˣ ⧸ H))⁻¹ * u, ?_⟩), ?_⟩
          · rw [← QuotientGroup.leftRel_apply]
            exact Quotient.exact (Quotient.out_eq (QuotientGroup.mk u : (ZMod m)ˣ ⧸ H))
          · simp
      rw [← hpart]
      rw [← Fintype.sum_prod_type (fun p : ((ZMod m)ˣ ⧸ H) × H =>
        f p.1 • b (Quotient.out p.1 * p.2.1))]
      exact (Fintype.sum_bijective _ hbij _ (fun u => f (QuotientGroup.mk u) • b u) (fun p => by
        have hmk : (QuotientGroup.mk (Quotient.out p.1 * p.2.1) : (ZMod m)ˣ ⧸ H) = p.1 := by
          simp [Quotient.out_eq]
        rw [hmk])).symm
    have hcoeff := Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun u => f (QuotientGroup.mk u)) hsum
    intro c
    have hc : QuotientGroup.mk (Quotient.out c) = c := Quotient.out_eq c
    rw [← hc]
    exact hcoeff (Quotient.out c)
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range (traceConj L hm H)) := by
    intro x _
    have hx_exp : x.1 = ∑ u : (ZMod m)ˣ, b.repr x.1 u • b u := (b.sum_repr x.1).symm
    have hconst : ∀ g h : (ZMod m)ˣ, h ∈ H → b.repr x.1 (g * h) = b.repr x.1 g := by
      intro g h hh
      have hfix : galoisAutAdjoin L hm h x.1 = x.1 := x.2 h hh
      have h1 : galoisAutAdjoin L hm h x.1 = ∑ u : (ZMod m)ˣ, b.repr x.1 u • b (h * u) := by
        conv_lhs => rw [hx_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [map_zsmul]
        congr 1
        ext
        simp only [galoisAutAdjoin, AlgEquiv.coe_mk, Equiv.coe_fn_mk, hb_apply]
        have hgal : galoisAut L hm h * galoisAut L hm u = galoisAut L hm (h * u) := by
          rw [galoisAut, galoisAut, galoisAut, ← map_mul]
        rw [← hgal, AlgEquiv.mul_apply]
      have hbij : Function.Bijective (fun u : (ZMod m)ˣ => h * u) :=
        ⟨fun a b hab => mul_left_cancel hab, fun v => ⟨h⁻¹ * v, by simp⟩⟩
      have h2 : ∑ u : (ZMod m)ˣ, b.repr x.1 u • b (h * u) =
          ∑ v : (ZMod m)ˣ, b.repr x.1 (h⁻¹ * v) • b v := by
        rw [← Fintype.sum_bijective _ hbij _ (fun v => b.repr x.1 (h⁻¹ * v) • b v)]
        intro u; simp
      rw [h1, h2] at hfix
      have hdiff : ∑ v : (ZMod m)ˣ, (b.repr x.1 (h⁻¹ * v) - b.repr x.1 v) • b v = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
        exact hfix.trans hx_exp
      have hcoeff := Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun v => b.repr x.1 (h⁻¹ * v) - b.repr x.1 v) hdiff (h * g)
      rw [sub_eq_zero, mul_comm h g] at hcoeff
      simpa [mul_assoc] using hcoeff.symm
    let f : ((ZMod m)ˣ ⧸ H) → ℤ := fun c =>
      Quotient.liftOn c (fun g => b.repr x.1 g) (fun g₁ g₂ hrel => by
        change QuotientGroup.leftRel H g₁ g₂ at hrel
        rw [QuotientGroup.leftRel_apply] at hrel
        have hg : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
        conv_rhs => rw [hg]
        exact (hconst g₁ (g₁⁻¹ * g₂) hrel).symm)
    have hsum_eq : ∑ c : (ZMod m)ˣ ⧸ H, f c • traceConj L hm H c = x := by
      apply Subtype.ext
      push_cast
      rw [hx_exp]
      have hpart : ∑ c : (ZMod m)ˣ ⧸ H, f c • (traceConj L hm H c).1 =
          ∑ c : (ZMod m)ˣ ⧸ H, ∑ h : H, b.repr x.1 (Quotient.out c * h.1) •
            b (Quotient.out c * h.1) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hc : QuotientGroup.mk (Quotient.out c) = c := Quotient.out_eq c
        conv_lhs => rw [← hc, hconj_eq (Quotient.out c), Finset.smul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        have hf_eq : f (QuotientGroup.mk (Quotient.out c)) = b.repr x.1 (Quotient.out c) := rfl
        rw [hf_eq, hconst (Quotient.out c) h.1 h.2]
      rw [hpart]
      have hbij : Function.Bijective (fun p : ((ZMod m)ˣ ⧸ H) × H => Quotient.out p.1 * p.2.1) := by
        refine ⟨fun p₁ p₂ hp => ?_, fun u => ?_⟩
        · have hc : QuotientGroup.mk (Quotient.out p₁.1 * p₁.2.1) =
              QuotientGroup.mk (Quotient.out p₂.1 * p₂.2.1) :=
            congrArg (QuotientGroup.mk : (ZMod m)ˣ → (ZMod m)ˣ ⧸ H) hp
          have h1 : (QuotientGroup.mk (Quotient.out p₁.1 * p₁.2.1) : (ZMod m)ˣ ⧸ H) = p₁.1 := by
            simp [Quotient.out_eq]
          have h2 : (QuotientGroup.mk (Quotient.out p₂.1 * p₂.2.1) : (ZMod m)ˣ ⧸ H) = p₂.1 := by
            simp [Quotient.out_eq]
          have hp1 : p₁.1 = p₂.1 := h1.symm.trans (hc.trans h2)
          rcases p₁ with ⟨c₁, h₁⟩; rcases p₂ with ⟨c₂, h₂⟩
          dsimp at hp1; subst hp1
          congr 1
          exact Subtype.ext (mul_left_cancel hp)
        · refine ⟨(QuotientGroup.mk u, ⟨(Quotient.out (QuotientGroup.mk u : (ZMod m)ˣ ⧸ H))⁻¹ * u, ?_⟩), ?_⟩
          · rw [← QuotientGroup.leftRel_apply]
            exact Quotient.exact (Quotient.out_eq (QuotientGroup.mk u : (ZMod m)ˣ ⧸ H))
          · simp
      rw [← Fintype.sum_prod_type (fun p : ((ZMod m)ˣ ⧸ H) × H =>
        b.repr x.1 (Quotient.out p.1 * p.2.1) • b (Quotient.out p.1 * p.2.1))]
      exact Fintype.sum_bijective _ hbij _ (fun u => b.repr x.1 u • b u) (fun _ => rfl)
    rw [← hsum_eq]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ (f c) (Submodule.subset_span ⟨c, rfl⟩)
  exact Module.Basis.mk hli hspan

end NormalBasisSection

end HilbertSpeiser
