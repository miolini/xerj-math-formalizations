module

public import Mathlib

/-!
# Chowla-Mordell Theorem

For an odd prime `p` and a nontrivial multiplicative character `χ : MulChar (ZMod p) ℂ`
with a primitive additive character `ψ : AddChar (ZMod p) ℂ`, the normalized Gauss sum
`gaussSum χ ψ / √p` is a root of unity if and only if `χ` is quadratic (`χ.IsQuadratic`).

We prove both directions:
1. If `χ` is quadratic, `gaussSum χ ψ ^ 2 = χ (-1) * p` (`gaussSum_sq`), so
   `(gaussSum χ ψ / √p) ^ 4 = 1`.
2. Conversely, if `(gaussSum χ ψ / √p) ^ m = 1` (or `gaussSum χ ψ ^ (2 * m) = p ^ m`)
   for some `m > 0`, we lift `gaussSum χ ψ` to the ring of integers `𝓞 K` of
   `K = CyclotomicField (p * (p - 1)) ℚ`, take a prime ideal `P` above `π = ζ_p - 1`,
   show `p` is unramified in `ℚ(ζ_{p-1})` via `ramificationIdx_eq_of_not_dvd`, compute
   the `P`-adic valuation of `gaussSum χ ψ` from the binomial expansion of `(1 + π)^x`,
   and conclude `2 * k = p - 1`, hence `χ ^ 2 = 1`.
-/

@[expose] public section

namespace ChowlaMordell

open AddChar MulChar NumberField Polynomial

section Helpers

private lemma prod_one_sub_primitiveRoot_of_pos {R : Type*} [CommRing R] [IsDomain R]
    {q : ℕ} (hq : 0 < q) {ζ : R} (hζ : IsPrimitiveRoot ζ q) :
    ∏ j ∈ Finset.Ico 1 q, (1 - ζ ^ j) = (q : R) := by
  have hsplit : Polynomial.X ^ q - 1 =
      ∏ j ∈ Finset.range q, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
    let F := FractionRing R
    have hmap_inj : Function.Injective (Polynomial.mapRingHom (algebraMap R F)) :=
      Polynomial.map_injective _ (IsFractionRing.injective R F)
    apply hmap_inj
    have hroots : ∀ j ∈ Finset.range q, (algebraMap R F (ζ ^ j)) ^ q = 1 := fun j _ => by
      rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
    have hinj : Set.InjOn (fun j : ℕ => algebraMap R F (ζ ^ j)) (Finset.range q) := by
      intro i hi j hj hij
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      exact hζ.pow_inj hi hj (IsFractionRing.injective R F hij)
    have hdivF : (∏ j ∈ Finset.range q, (Polynomial.X - Polynomial.C (algebraMap R F (ζ ^ j)))) ∣
        (Polynomial.X ^ q - 1 : F[X]) := by
      refine Finset.prod_dvd_of_coprime ?_ fun j hj => ?_
      · intro i hi j hj hij
        apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        apply isUnit_iff_ne_zero.mpr
        rw [sub_ne_zero]
        exact fun heq => hij (hinj hi hj heq)
      · rw [Polynomial.dvd_iff_isRoot]
        simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, hroots j hj, sub_self]
    have hdeg : (∏ j ∈ Finset.range q, (Polynomial.X - Polynomial.C (algebraMap R F (ζ ^ j)))).natDegree = q := by
      rw [Polynomial.natDegree_prod _ _ (fun j _ => Polynomial.X_sub_C_ne_zero _)]
      have hdeg_term : ∀ j, (Polynomial.X - Polynomial.C (algebraMap R F (ζ ^ j))).natDegree = 1 :=
        fun j => Polynomial.natDegree_X_sub_C _
      simp_rw [hdeg_term]
      simp
    have hmonic : (∏ j ∈ Finset.range q, (Polynomial.X - Polynomial.C (algebraMap R F (ζ ^ j)))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hmonic2 : (Polynomial.X ^ q - 1 : F[X]).Monic :=
      Polynomial.monic_X_pow_sub_C (1 : F) hq.ne'
    have hEq := (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic hmonic2 hdivF
      (by rw [hdeg, ← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C])).symm
    simpa [Polynomial.coe_mapRingHom, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.C_pow] using hEq.symm
  have hprod_split : Polynomial.X ^ q - 1 =
      (Polynomial.X - 1) * ∏ j ∈ Finset.Ico 1 q, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
    rw [hsplit]
    have h0 : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [h0, Finset.prod_insert (by simp), pow_zero, map_one]
  have hgeom : (Polynomial.X ^ q - 1 : R[X]) =
      (Polynomial.X - 1) * ∑ j ∈ Finset.range q, Polynomial.X ^ j := by
    rw [mul_comm, geom_sum_mul]
  have hpoly : ∑ j ∈ Finset.range q, Polynomial.X ^ j =
      ∏ j ∈ Finset.Ico 1 q, (Polynomial.X - Polynomial.C (ζ ^ j)) :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : R)) (hgeom.symm.trans hprod_split)
  have hev := congrArg (Polynomial.eval (1 : R)) hpoly
  simpa [Polynomial.eval_geom_sum, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] using hev.symm

private lemma span_one_sub_pow_eq {R : Type*} [CommRing R]
    {p : ℕ} (hp : p.Prime) {ζ : R} (hζ : ζ ^ p = 1) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j < p) :
    Ideal.span {1 - ζ ^ j} = Ideal.span {ζ - 1} := by
  have hdvd1 : (ζ - 1) ∣ (1 - ζ ^ j) := by
    have h := geom_sum_mul ζ j
    refine ⟨-(∑ i ∈ Finset.range j, ζ ^ i), ?_⟩
    linear_combination h
  have hcop : Nat.Coprime j p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj1 hjp)).symm
  let j' := Nat.gcdA j p
  have hbez : (j : ℤ) * j' + (p : ℤ) * Nat.gcdB j p = 1 := by
    simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab j p).symm
  let k : ℕ := (j' % p).toNat
  have hk_mod : (j * k : ℕ) ≡ 1 [MOD p] := by
    have h1 : ((j * k : ℕ) : ℤ) ≡ 1 [ZMOD p] := by
      change ((j : ℤ) * (k : ℤ)) ≡ 1 [ZMOD p]
      have hk_int : (k : ℤ) ≡ j' [ZMOD p] := by
        dsimp [k]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := hp.pos; omega))]
        exact Int.mod_modEq j' p
      calc (j : ℤ) * (k : ℤ)
          ≡ (j : ℤ) * j' [ZMOD p] := Int.ModEq.mul_left _ hk_int
        _ ≡ 1 [ZMOD p] := by
          rw [Int.ModEq]
          have : (j : ℤ) * j' = 1 - (p : ℤ) * Nat.gcdB j p := by omega
          rw [this]
          simp
    exact Int.natCast_modEq_iff.mp h1
  have hpos : 0 < j * k := by
    by_contra h0
    have h0' : j * k = 0 := by omega
    rw [h0'] at hk_mod
    have hdvd : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hk_mod.dvd)
    exact hp.not_dvd_one hdvd
  have hpow_eq : (ζ ^ j) ^ k = ζ := by
    rw [← pow_mul]
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hpos).mp hk_mod.symm
    have hjk : j * k = 1 + p * m := by omega
    rw [hjk, pow_add, pow_one, pow_mul, hζ, one_pow, mul_one]
  have hdvd2 : (1 - ζ ^ j) ∣ (ζ - 1) := by
    have h := geom_sum_mul (ζ ^ j) k
    rw [hpow_eq] at h
    refine ⟨-(∑ i ∈ Finset.range k, (ζ ^ j) ^ i), ?_⟩
    linear_combination -h
  exact le_antisymm
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr hdvd1)))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr hdvd2)))

private lemma span_p_eq_span_pi_pow {R : Type*} [CommRing R] [IsDomain R]
    {p : ℕ} [hp : Fact p.Prime] {ζ : R} (hζ : IsPrimitiveRoot ζ p) :
    Ideal.span {(p : R)} = (Ideal.span {ζ - 1}) ^ (p - 1) := by
  rw [← prod_one_sub_primitiveRoot_of_pos hp.out.pos hζ]
  have hprod : ∀ (s : Finset ℕ) (f : ℕ → R),
      Ideal.span {∏ j ∈ s, f j} = ∏ j ∈ s, Ideal.span {f j} := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has,
        ← Ideal.span_singleton_mul_span_singleton, ih]
  rw [hprod]
  have heq : ∀ j ∈ Finset.Ico 1 p, Ideal.span {1 - ζ ^ j} = Ideal.span {ζ - 1} := fun j hj => by
    rw [Finset.mem_Ico] at hj
    exact span_one_sub_pow_eq hp.out hζ.pow_eq_one hj.1 hj.2
  rw [Finset.prod_congr rfl heq, Finset.prod_const, Nat.card_Ico]

private lemma sum_zmod_units_pow_eq_zero {p : ℕ} [hp : Fact p.Prime]
    {d : ℕ} (hd1 : 0 < d) (hd2 : d < p - 1) :
    ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ d) = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hgd : (g : ZMod p) ^ d ≠ 1 := by
    intro h1
    have hgu : g ^ d = 1 := Units.ext (by simpa using h1)
    have hord : orderOf g ∣ d := orderOf_dvd_of_pow_eq_one hgu
    have hcard : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    rw [hcard] at hord
    exact Nat.not_dvd_of_pos_of_lt hd1 hd2 hord
  have hsum : (g : ZMod p) ^ d * ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ d) =
      ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ d) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => ?_
    simp [Equiv.coe_mulLeft, mul_pow]
  have hdiff : ((g : ZMod p) ^ d - 1) * ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ d) = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hgd)

private lemma sum_zmod_units_pow_pred_eq {p : ℕ} [hp : Fact p.Prime] :
    ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ (p - 1)) = -1 := by
  have hterm : ∀ x : (ZMod p)ˣ, (x : ZMod p) ^ (p - 1) = 1 := fun x => by
    have h := ZMod.units_pow_card_sub_one_eq_one p x
    simpa [ZMod.card] using Units.ext_iff.mp h
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card_units, nsmul_eq_mul, mul_one]
  have hp_cast : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  have hp_pos : 0 < p := hp.out.pos
  have h1 : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = ((p : ℕ) : ZMod p) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hp_pos]
  rw [hp_cast, Nat.cast_one] at h1
  exact eq_neg_of_add_eq_zero_left h1

end Helpers

section Main

/-- **Chowla-Mordell theorem (power form)**:
For an odd prime `p`, a nontrivial multiplicative character `χ : MulChar (ZMod p) ℂ`,
and a primitive additive character `ψ : AddChar (ZMod p) ℂ`, there exists `m > 0`
such that `gaussSum χ ψ ^ (2 * m) = p ^ m` if and only if `χ` is quadratic. -/
theorem chowla_mordell_pow {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) :
    (∃ m : ℕ, 0 < m ∧ (gaussSum χ ψ) ^ (2 * m) = (p : ℂ) ^ m) ↔ χ.IsQuadratic := by
  constructor
  · rintro ⟨m, hm_pos, hm_eq⟩
    let q : ℕ := p - 1
    have hq_pos : 0 < q := Nat.sub_pos_of_lt hp.out.one_lt
    have hq_ge2 : 2 ≤ q := by omega
    have hp_not_dvd_q : ¬ p ∣ q := Nat.not_dvd_of_pos_of_lt hq_pos (Nat.sub_lt hp.out.pos one_pos)
    have hN_ne : p * q ≠ 0 := mul_ne_zero hp.out.ne_zero hq_pos.ne'
    have hN : NeZero (p * q) := ⟨hN_ne⟩
    have hq_nz : NeZero q := ⟨hq_pos.ne'⟩
    let K := CyclotomicField (p * q) ℚ
    have : IsCyclotomicExtension {p * q} ℚ K := CyclotomicField.isCyclotomicExtension (p * q) ℚ
    let ζ : K := IsCyclotomicExtension.zeta (p * q) ℚ K
    have hζ : IsPrimitiveRoot ζ (p * q) := IsCyclotomicExtension.zeta_spec (p * q) ℚ K
    let ζ_int : 𝓞 K := hζ.toInteger
    have hζ_int : IsPrimitiveRoot ζ_int (p * q) := hζ.toInteger_isPrimitiveRoot
    let ζ_p : 𝓞 K := ζ_int ^ q
    have hζ_p : IsPrimitiveRoot ζ_p p := hζ_int.pow (mul_pos hp.out.pos hq_pos) (mul_comm p q)
    let ζ_q : 𝓞 K := ζ_int ^ p
    have hζ_q : IsPrimitiveRoot ζ_q q := hζ_int.pow (mul_pos hp.out.pos hq_pos) rfl
    let F_q := IntermediateField.adjoin ℚ {(ζ_q : K)}
    have hζ_q_K : IsPrimitiveRoot (ζ_q : K) q := hζ.pow (mul_pos hp.out.pos hq_pos) rfl
    have : IsCyclotomicExtension {q} ℚ F_q :=
      (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
        q ℚ K F_q hζ_q_K).mpr rfl
    let ζ_q_Fq_K : F_q := ⟨(ζ_q : K), IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
    have hζ_q_Fq_K : IsPrimitiveRoot ζ_q_Fq_K q :=
      { pow_eq_one := by ext; exact hζ_q_K.pow_eq_one
        dvd_of_pow_eq_one := fun l hl => hζ_q_K.2 l (by simpa [Subtype.ext_iff] using hl) }
    let ζ_q_Fq : 𝓞 F_q := hζ_q_Fq_K.toInteger
    have hζ_q_Fq : IsPrimitiveRoot ζ_q_Fq q := hζ_q_Fq_K.toInteger_isPrimitiveRoot
    have hζ_q_map : algebraMap (𝓞 F_q) (𝓞 K) ζ_q_Fq = ζ_q := by
      apply Subtype.ext
      rfl
    -- Embed `K` into `ℂ`
    let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
    have hι_inj : Function.Injective ι := ι.toRingHom.injective
    have hι_ζ_p : IsPrimitiveRoot (ι (ζ_p : K)) p := by
      have h1 : IsPrimitiveRoot (ζ_p : K) p := hζ.pow (mul_pos hp.out.pos hq_pos) (mul_comm p q)
      exact h1.map_of_injective hι_inj
    have hι_ζ_q : IsPrimitiveRoot (ι (ζ_q : K)) q := hζ_q_K.map_of_injective hι_inj
    -- Express `ψ 1` as a power of `ι ζ_p`
    have hψ1_pow : (ψ 1) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    have hψ1_ne : ψ 1 ≠ 1 := by
      intro h1
      have hψ_triv : ψ = 1 := by
        ext x
        have hx : x = x.val • (1 : ZMod p) := by simp
        rw [hx, AddChar.map_nsmul_eq_pow, h1, one_pow]
        rfl
      have hψ_ne : ψ ≠ 1 := by simpa using hψ one_ne_zero
      exact hψ_ne hψ_triv
    have hψ1_prim : IsPrimitiveRoot (ψ 1) p :=
      { pow_eq_one := hψ1_pow
        dvd_of_pow_eq_one := fun l hl => by
          rw [← orderOf_eq_prime hψ1_pow hψ1_ne]
          exact orderOf_dvd_of_pow_eq_one hl }
    obtain ⟨a, ha_lt, ha_eq⟩ := hι_ζ_p.eq_pow_of_pow_eq_one hψ1_pow
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at ha_eq
      exact hψ1_ne ha_eq.symm
    -- Express `χ` via a generator of `(ZMod p)ˣ` and a power of `ζ_q_Fq`
    obtain ⟨g_gen, hg_gen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hg_gen_pow : g_gen ^ q = 1 := by
      have := ZMod.units_pow_card_sub_one_eq_one p g_gen
      simpa [ZMod.card] using this
    have hχg_pow : (χ g_gen) ^ q = 1 := by
      have h1 : (χ (g_gen : ZMod p)) ^ q = χ ((g_gen : ZMod p) ^ q) :=
        (map_pow χ (g_gen : ZMod p) q).symm
      rw [h1]
      have h2 : (g_gen : ZMod p) ^ q = 1 := by
        rw [← Units.val_pow_eq_pow_val, hg_gen_pow, Units.val_one]
      rw [h2, map_one]
    obtain ⟨b, hb_lt, hb_eq⟩ := hι_ζ_q.eq_pow_of_pow_eq_one hχg_pow
    have hb_ne : b ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hb_eq
      have hχ1 : χ = 1 := by
        apply DFunLike.ext
        intro x
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have hu : IsUnit x := isUnit_iff_ne_zero.mpr hx0
          obtain ⟨u, hu_eq⟩ := hu
          obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hg_gen u)
          have h1 : χ ((g_gen ^ r : (ZMod p)ˣ) : ZMod p) = 1 := by
            have hχg : χ (g_gen : ZMod p) = 1 := hb_eq.symm
            have hq_z : (g_gen : (ZMod p)ˣ) ^ (q : ℤ) = 1 := by exact_mod_cast hg_gen_pow
            have hm : g_gen ^ r = g_gen ^ (r % q).toNat := by
              rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := hq_pos; omega))]
              conv_lhs => rw [← Int.mul_ediv_add_emod r q, zpow_add, zpow_mul, hq_z, one_zpow, one_mul]
            rw [hm, Units.val_pow_eq_pow_val, map_pow, hχg, one_pow]
          have hunit_gr : IsUnit ((g_gen ^ r : (ZMod p)ˣ) : ZMod p) := Units.isUnit _
          rw [← hu_eq, ← hr, h1]
          exact (MulChar.one_apply hunit_gr).symm
      exact hχ hχ1
    -- Define `χ₀ : (ZMod p)ˣ → 𝓞 F_q` lifting `χ`
    have hex_nat : ∀ x : (ZMod p)ˣ, ∃ n : ℕ, g_gen ^ n = x := fun x => by
      obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hg_gen x)
      refine ⟨(r % q).toNat, ?_⟩
      have hq_z : (g_gen : (ZMod p)ˣ) ^ (q : ℤ) = 1 := by exact_mod_cast hg_gen_pow
      rw [← hr, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := hq_pos; omega))]
      conv_rhs => rw [← Int.mul_ediv_add_emod r q, zpow_add, zpow_mul, hq_z, one_zpow, one_mul]
    let exp_of : (ZMod p)ˣ → ℕ := fun x => Classical.choose (hex_nat x)
    have hexp_of : ∀ x : (ZMod p)ˣ, g_gen ^ (exp_of x) = x := fun x =>
      Classical.choose_spec (hex_nat x)
    let χ₀ : (ZMod p)ˣ → 𝓞 F_q := fun x => ζ_q_Fq ^ (b * exp_of x)
    have hχ₀_map : ∀ x : (ZMod p)ˣ, ι (algebraMap (𝓞 F_q) (𝓞 K) (χ₀ x) : K) = χ x := fun x => by
      dsimp [χ₀]
      rw [map_pow, hζ_q_map]
      change ι ((ζ_q : K) ^ (b * exp_of x)) = χ x
      rw [map_pow, pow_mul, hb_eq]
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hexp_of x]
    -- Lift `gaussSum χ ψ` to `G₀ : 𝓞 K`
    let G₀ : 𝓞 K := ∑ x : (ZMod p)ˣ,
      algebraMap (𝓞 F_q) (𝓞 K) (χ₀ x) * ζ_p ^ (a * (x : ZMod p).val)
    have hG₀_map : ι (G₀ : K) = gaussSum χ ψ := by
      have hG₀_coe : (G₀ : K) =
          ∑ x : (ZMod p)ˣ, (algebraMap (𝓞 F_q) (𝓞 K) (χ₀ x) * ζ_p ^ (a * (x : ZMod p).val) : K) := by
        simp [G₀]
      dsimp [gaussSum]
      rw [hG₀_coe, map_sum]
      have hzero : (χ 0) * ψ 0 = 0 := by simp
      conv_rhs => rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod p)) (fun x : ZMod p => x ≠ 0)]
      have hnot : ∑ x ∈ Finset.univ.filter (fun x : ZMod p => ¬ x ≠ 0), χ x * ψ x = 0 := by
        have : Finset.univ.filter (fun x : ZMod p => ¬ x ≠ 0) = {0} := by
          ext x; simp
        rw [this, Finset.sum_singleton, hzero]
      conv_rhs => rw [hnot, add_zero]
      refine Finset.sum_bij (s := (Finset.univ : Finset (ZMod p)ˣ))
        (t := Finset.univ.filter (fun x : ZMod p => x ≠ 0))
        (fun u _ => (u : ZMod p))
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero⟩)
        (fun _ _ _ _ h => Units.ext h)
        (fun x hx => by
          rw [Finset.mem_filter] at hx
          have hu : IsUnit x := isUnit_iff_ne_zero.mpr hx.2
          exact ⟨hu.unit, Finset.mem_univ _, rfl⟩)
        (fun u _ => by
          have hχu : ι ((algebraMap (𝓞 F_q) (𝓞 K) ζ_q_Fq ^ (b * exp_of u) : 𝓞 K) : K) =
              χ (u : ZMod p) := by
            rw [← map_pow]
            exact hχ₀_map u
          rw [map_mul, map_pow, hχu]
          have hx_val : ψ (u : ZMod p) = (ψ 1) ^ (u : ZMod p).val := by
            have h1 : (u : ZMod p) = (u : ZMod p).val • (1 : ZMod p) := by simp
            conv_lhs => rw [h1, AddChar.map_nsmul_eq_pow]
          rw [hx_val, ← ha_eq, ← pow_mul, map_pow])
    have hG₀_eq : G₀ ^ (2 * m) = (p : 𝓞 K) ^ m := by
      apply Subtype.ext
      apply hι_inj
      change ι ((algebraMap (𝓞 K) K) (G₀ ^ (2 * m))) = ι ((algebraMap (𝓞 K) K) ((p : 𝓞 K) ^ m))
      rw [map_pow, map_pow, map_pow, map_pow, hG₀_map, map_natCast, map_natCast, hm_eq]
    -- Ideal of `p` in `𝓞 K`
    let π : 𝓞 K := ζ_p - 1
    have hspan_p : Ideal.span {(p : 𝓞 K)} = (Ideal.span {π}) ^ q :=
      span_p_eq_span_pi_pow hζ_p
    have hπ_not_unit : ¬ IsUnit π := by
      intro hunit
      have htop : Ideal.span {π} = ⊤ := Ideal.span_singleton_eq_top.mpr hunit
      rw [htop, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top] at hspan_p
      have hp_unit : IsUnit (p : 𝓞 K) := Ideal.span_singleton_eq_top.mp hspan_p
      have hp_int_unit : IsUnit (p : ℤ) := by
        have h_norm := IsUnit.map (Algebra.norm ℤ : 𝓞 K →* ℤ) hp_unit
        change IsUnit (Algebra.norm ℤ (algebraMap ℤ (𝓞 K) (p : ℤ))) at h_norm
        rw [Algebra.norm_algebraMap] at h_norm
        exact (isUnit_pow_iff (Module.finrank_pos (R := ℤ) (M := 𝓞 K)).ne').mp h_norm
      exact hp.out.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp hp_int_unit)
    have hπ_ne : π ≠ 0 := by
      intro h0
      have h1 : ζ_p = 1 := sub_eq_zero.mp h0
      have hp1 : p ∣ 1 := hζ_p.dvd_of_pow_eq_one 1 (by simp [h1])
      exact hp.out.not_dvd_one hp1
    obtain ⟨P, hP_max, hπ_le_P⟩ := Ideal.exists_le_maximal (Ideal.span {π})
      (Ideal.span_singleton_ne_top hπ_not_unit)
    have hP_prime : P.IsPrime := hP_max.isPrime
    have hP_ne_bot : P ≠ ⊥ := by
      intro hbot
      have hmem : π ∈ P := hπ_le_P (Ideal.subset_span (Set.mem_singleton π))
      rw [hbot] at hmem
      exact hπ_ne hmem
    have hp_mem_P : (p : 𝓞 K) ∈ P := by
      have h1 : (p : 𝓞 K) ∈ Ideal.span {(p : 𝓞 K)} := Ideal.subset_span (Set.mem_singleton _)
      rw [hspan_p] at h1
      have hpow_le : ∀ n : ℕ, (Ideal.span {π}) ^ n ≤ P ^ n := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, pow_succ]
          exact Ideal.mul_mono ih hπ_le_P
      exact Ideal.pow_le_self hq_pos.ne' (hpow_le q h1)
    let P_q : Ideal (𝓞 F_q) := P.comap (algebraMap (𝓞 F_q) (𝓞 K))
    have hP_q_prime : P_q.IsPrime := Ideal.IsPrime.comap _
    have hP_q_ne_bot : P_q ≠ ⊥ := by
      intro hbot
      have hp_mem_Pq : (p : 𝓞 F_q) ∈ P_q := by
        change algebraMap (𝓞 F_q) (𝓞 K) (p : 𝓞 F_q) ∈ P
        simpa using hp_mem_P
      rw [hbot] at hp_mem_Pq
      have hp0 : (p : 𝓞 F_q) = 0 := hp_mem_Pq
      have hp0' : (p : ℚ) = 0 := by
        have := congrArg (algebraMap (𝓞 F_q) F_q) hp0
        simpa using congrArg Subtype.val this
      exact hp.out.ne_zero (by exact_mod_cast hp0')
    let pIdeal : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hpIdeal_prime : pIdeal.IsPrime := Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero) |>.mpr
      (Nat.prime_iff_prime_int.mp hp.out)
    have hPq_liesOver : P_q.LiesOver pIdeal := by
      refine ⟨?_⟩
      have hmax_p : pIdeal.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
        (Nat.prime_iff_prime_int.mp hp.out).irreducible
      have hle : pIdeal ≤ P_q.comap (Int.castRingHom (𝓞 F_q)) := by
        intro n hn
        rw [Ideal.mem_span_singleton] at hn
        obtain ⟨t, rfl⟩ := hn
        change ((p * t : ℤ) : 𝓞 F_q) ∈ P_q
        rw [Int.cast_mul]
        refine P_q.mul_mem_right _ ?_
        change algebraMap (𝓞 F_q) (𝓞 K) (p : 𝓞 F_q) ∈ P
        simpa using hp_mem_P
      have hne_top : P_q.comap (Int.castRingHom (𝓞 F_q)) ≠ ⊤ := by
        intro htop
        have h1 : (1 : ℤ) ∈ P_q.comap (Int.castRingHom (𝓞 F_q)) := htop ▸ Submodule.mem_top
        exact hP_q_prime.ne_top ((Ideal.eq_top_iff_one P_q).mpr (by simpa using h1))
      exact hmax_p.eq_of_le hne_top hle
    -- `p` is unramified in `𝓞 F_q`, so `ramificationIdx P_q ℤ = 1`
    have hram_Pq : Ideal.ramificationIdx P_q ℤ = 1 :=
      IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p F_q P_q hp_not_dvd_q
    let vP := fun (I : Ideal (𝓞 K)) => multiplicity P I
    let vPq := fun (I : Ideal (𝓞 F_q)) => multiplicity P_q I
    have hP_fm : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → FiniteMultiplicity P I := fun _ hI =>
      Ideal.finiteMultiplicity hP_prime.ne_top hI
    have hPq_fm : ∀ I : Ideal (𝓞 F_q), I ≠ ⊥ → FiniteMultiplicity P_q I := fun _ hI =>
      Ideal.finiteMultiplicity hP_q_prime.ne_top hI
    have hP_prime' : Prime P := Ideal.prime_of_isPrime hP_ne_bot hP_prime
    have hπ_span_ne : Ideal.span {π} ≠ ⊥ := by
      simp only [ne_eq, Ideal.span_singleton_eq_bot, hπ_ne, not_false_eq_true]
    have hp_span_ne : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
      simp only [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero, hp.out.ne_zero,
        not_false_eq_true]
    have hvP_π_pos : 0 < vP (Ideal.span {π}) := by
      have hdvd : P ^ 1 ∣ Ideal.span {π} := by
        rw [pow_one]
        exact Ideal.dvd_iff_le.mpr hπ_le_P
      exact Nat.pos_of_ne_zero (Nat.ne_zero_of_lt
        ((hP_fm _ hπ_span_ne).pow_dvd_iff_le_multiplicity.mp hdvd))
    have hvP_p : vP (Ideal.span {(p : 𝓞 K)}) = q * vP (Ideal.span {π}) := by
      rw [hspan_p]
      change multiplicity P (Ideal.span {π} ^ q) = q * multiplicity P (Ideal.span {π})
      rw [multiplicity_pow hP_prime']
    have hvPq_p : vPq (Ideal.span {(p : 𝓞 F_q)}) = 1 := by
      have h1 : Ideal.span {(p : 𝓞 F_q)} = Ideal.map (algebraMap ℤ (𝓞 F_q)) pIdeal := by
        simp [pIdeal, Ideal.map_span]
      rw [h1]
      have hp_map_ne : Ideal.map (algebraMap ℤ (𝓞 F_q)) pIdeal ≠ ⊥ := by
        intro h0
        have hmem : (p : 𝓞 F_q) ∈ Ideal.map (algebraMap ℤ (𝓞 F_q)) pIdeal :=
          Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton (p : ℤ)))
        rw [h0] at hmem
        have h2 : (p : ℚ) = 0 := by
          have := congrArg (algebraMap (𝓞 F_q) F_q) hmem
          simpa using congrArg Subtype.val this
        exact hp.out.ne_zero (by exact_mod_cast h2)
      change multiplicity P_q (Ideal.map (algebraMap ℤ (𝓞 F_q)) pIdeal) = 1
      rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity pIdeal P_q hp_map_ne]
      exact hram_Pq
    have hP_liesOver : P.LiesOver P_q := ⟨rfl⟩
    have hvP_of_mem_Pq : ∀ c ∈ P_q, c ≠ 0 →
        vP (Ideal.span {(p : 𝓞 K)}) ≤ vP (Ideal.span {algebraMap (𝓞 F_q) (𝓞 K) c}) := by
      intro c hc hc0
      have hmap_p : Ideal.span {(p : 𝓞 K)} =
          Ideal.map (algebraMap (𝓞 F_q) (𝓞 K)) (Ideal.span {(p : 𝓞 F_q)}) := by
        simp [Ideal.map_span]
      have hmap_c : Ideal.span {algebraMap (𝓞 F_q) (𝓞 K) c} =
          Ideal.map (algebraMap (𝓞 F_q) (𝓞 K)) (Ideal.span {c}) := by
        simp [Ideal.map_span]
      have hc_span_ne : (Ideal.span {c} : Ideal (𝓞 F_q)) ≠ ⊥ := by
        simp [hc0]
      have hdvd_c : P_q ^ 1 ∣ Ideal.span {c} := by
        rw [pow_one]
        exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hc))
      have h1_le : 1 ≤ vPq (Ideal.span {c}) :=
        (hPq_fm _ hc_span_ne).pow_dvd_iff_le_multiplicity.mp hdvd_c
      rw [hmap_p, hmap_c]
      change multiplicity P (Ideal.map (algebraMap (𝓞 F_q) (𝓞 K)) (Ideal.span {(p : 𝓞 F_q)})) ≤
        multiplicity P (Ideal.map (algebraMap (𝓞 F_q) (𝓞 K)) (Ideal.span {c}))
      rw [Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul P_q P hP_ne_bot _,
        Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul P_q P hP_ne_bot _]
      change P.ramificationIdx (𝓞 F_q) * vPq (Ideal.span {(p : 𝓞 F_q)}) ≤
        P.ramificationIdx (𝓞 F_q) * vPq (Ideal.span {c})
      rw [hvPq_p, mul_one]
      exact Nat.le_mul_of_pos_right _ h1_le
    -- Residue field `L = 𝓞 F_q ⧸ P_q` has characteristic `p`
    have : P_q.IsMaximal := hP_q_prime.isMaximal hP_q_ne_bot
    let L := 𝓞 F_q ⧸ P_q
    let mkL : 𝓞 F_q →+* L := Ideal.Quotient.mk P_q
    have hL_char : CharP L p := by
      refine ⟨fun n => ?_⟩
      change mkL (n : 𝓞 F_q) = 0 ↔ p ∣ n
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have h1 : ((n : ℤ) : 𝓞 F_q) ∈ P_q ↔ (p : ℤ) ∣ (n : ℤ) := by
        have hmem_comap : (n : ℤ) ∈ P_q.comap (algebraMap ℤ (𝓞 F_q)) ↔
            algebraMap ℤ (𝓞 F_q) (n : ℤ) ∈ P_q := Ideal.mem_comap
        have hmem_pIdeal : (n : ℤ) ∈ P_q.comap (algebraMap ℤ (𝓞 F_q)) ↔ (p : ℤ) ∣ (n : ℤ) := by
          change (n : ℤ) ∈ Ideal.under ℤ P_q ↔ _
          rw [← hPq_liesOver.over]
          dsimp [pIdeal]
          rw [Ideal.mem_span_singleton]
        simpa using hmem_comap.symm.trans hmem_pIdeal
      simpa [Int.natCast_dvd_natCast] using h1
    -- `ζ_q_Fq` maps into the prime subfield `ZMod p ⊆ L`, so `mkL (χ₀ x) = cL (x : ZMod p) ^ k`
    let cL : ZMod p →+* L := ZMod.castHom (dvd_refl p) L
    have hz_q_in_zmod : ∃ g₀ : (ZMod p)ˣ, cL (g₀ : ZMod p) = mkL ζ_q_Fq := by
      classical
      have hroots : ∀ z : (ZMod p)ˣ, (cL (z : ZMod p)) ^ q = 1 := fun z => by
        rw [← map_pow]
        have hz_pow : (z : ZMod p) ^ q = 1 := by
          rw [← Units.val_pow_eq_pow_val]
          have : z ^ q = 1 := ZMod.units_pow_card_sub_one_eq_one p z
          rw [this, Units.val_one]
        rw [hz_pow, map_one]
      let S : Finset L := Finset.univ.image (fun z : (ZMod p)ˣ => cL (z : ZMod p))
      have hS_sub : ∀ w ∈ S, w ∈ (Polynomial.X ^ q - Polynomial.C (1 : L)).roots := by
        intro w hw
        dsimp [S] at hw
        rw [Finset.mem_image] at hw
        obtain ⟨z, _, rfl⟩ := hw
        rw [Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hq_pos (1 : L))]
        simp [hroots z]
      have hS_card : S.card = q := by
        rw [Finset.card_image_of_injective _ (fun u v huv => Units.ext
          ((RingHom.injective cL) huv)),
          Finset.card_univ, ZMod.card_units]
      have hroots_card : (Polynomial.X ^ q - Polynomial.C (1 : L)).roots.card ≤ q := by
        calc (Polynomial.X ^ q - Polynomial.C (1 : L)).roots.card
            ≤ (Polynomial.X ^ q - Polynomial.C (1 : L)).natDegree := Polynomial.card_roots' _
          _ = q := Polynomial.natDegree_X_pow_sub_C _
      have hS_eq : S.val = (Polynomial.X ^ q - Polynomial.C (1 : L)).roots := by
        refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_subset S.nodup |>.mpr ?_) ?_
        · intro w hw
          exact hS_sub w (Finset.mem_def.mpr hw)
        · rw [Finset.card_def] at hS_card
          omega
      have hz_root : mkL ζ_q_Fq ∈ (Polynomial.X ^ q - Polynomial.C (1 : L)).roots := by
        rw [Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hq_pos (1 : L)),
          Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, ← map_pow, hζ_q_Fq.pow_eq_one, map_one, sub_self]
      rw [← hS_eq, ← Finset.mem_def] at hz_root
      dsimp [S] at hz_root
      rw [Finset.mem_image] at hz_root
      obtain ⟨g₀, _, hg₀⟩ := hz_root
      exact ⟨g₀, hg₀⟩
    obtain ⟨g₀, hg₀⟩ := hz_q_in_zmod
    -- Since `g_gen` generates `(ZMod p)ˣ`, `g₀ ^ b = g_gen ^ k` for some `k < q`
    obtain ⟨k, hk_eq⟩ := hex_nat (g₀ ^ b)
    have hχ₀_mod : ∀ x : (ZMod p)ˣ, mkL (χ₀ x) = (cL (x : ZMod p)) ^ k := fun x => by
      dsimp [χ₀]
      rw [map_pow, ← hg₀, ← map_pow, pow_mul]
      have h1 : (g₀ ^ b) ^ (exp_of x) = (g_gen ^ (exp_of x)) ^ k := by
        rw [← hk_eq, ← pow_mul, mul_comm k, pow_mul]
      rw [hexp_of x] at h1
      have h1' : ((g₀ : ZMod p) ^ b) ^ (exp_of x) = (x : ZMod p) ^ k := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
      rw [← map_pow, h1']
    -- Show `1 ≤ k % q` (so replacing `k` by `k % q`, `1 ≤ k < q`)
    let k₀ := k % q
    have hk₀_lt : k₀ < q := Nat.mod_lt k hq_pos
    have hχ₀_mod' : ∀ x : (ZMod p)ˣ, mkL (χ₀ x) = (cL (x : ZMod p)) ^ k₀ := fun x => by
      rw [hχ₀_mod x, ← Nat.div_add_mod k q, pow_add, pow_mul]
      have hxq : (x : ZMod p) ^ q = 1 := by
        rw [← Units.val_pow_eq_pow_val]
        have : x ^ q = 1 := ZMod.units_pow_card_sub_one_eq_one p x
        rw [this, Units.val_one]
      rw [← map_pow, hxq, map_one, one_pow, one_mul]
    have hk₀_ne : k₀ ≠ 0 := by
      intro h0
      have h1 : mkL (ζ_q_Fq ^ b) = 1 := by
        have h2 : mkL (ζ_q_Fq ^ b) = (cL (g_gen : ZMod p)) ^ k₀ := by
          rw [map_pow, ← hg₀, ← map_pow, ← Units.val_pow_eq_pow_val, ← hk_eq,
            Units.val_pow_eq_pow_val, map_pow]
          have h3 : (g_gen : ZMod p) ^ k = (g_gen : ZMod p) ^ k₀ := by
            rw [← Nat.div_add_mod k q, pow_add, pow_mul]
            have hgq : (g_gen : ZMod p) ^ q = 1 := by
              rw [← Units.val_pow_eq_pow_val, hg_gen_pow, Units.val_one]
            rw [hgq, one_pow, one_mul]
          rw [← map_pow, h3, map_pow]
        rw [h2, h0, pow_zero]
      -- But `ζ_q_Fq ^ b ≠ 1` (since `0 < b < q`) and `q = ∏_{j=1}^{q-1} (1 - ζ_q_Fq ^ j) ∉ P_q`!
      have hq_prod : (q : 𝓞 F_q) = ∏ j ∈ Finset.Ico 1 q, (1 - ζ_q_Fq ^ j) :=
        (prod_one_sub_primitiveRoot_of_pos hq_pos hζ_q_Fq).symm
      have hq_mem : (q : 𝓞 F_q) ∈ P_q := by
        rw [hq_prod, ← Finset.mul_prod_erase (Finset.Ico 1 q) (fun j => 1 - ζ_q_Fq ^ j)
          (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hb_ne, hb_lt⟩)]
        refine P_q.mul_mem_right _ ?_
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
      have hq_zero_L : (q : L) = 0 := by
        rw [← map_natCast mkL, Ideal.Quotient.eq_zero_iff_mem]
        exact hq_mem
      have hp_dvd_q : p ∣ q := (CharP.cast_eq_zero_iff L p q).mp hq_zero_L
      exact hp_not_dvd_q hp_dvd_q
    have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero hk₀_ne
    -- Now let `k' = q - k₀`, so `1 ≤ k' < q` and `k₀ + k' = q = p - 1`
    let k' := q - k₀
    have hk'_pos : 0 < k' := Nat.sub_pos_of_lt hk₀_lt
    have hk'_lt : k' < q := Nat.sub_lt hq_pos hk₀_pos
    -- Expand `G₀` in powers of `π = ζ_p - 1`
    let C : ℕ → 𝓞 F_q := fun j =>
      ∑ x : (ZMod p)ˣ, χ₀ x * (Nat.choose (a * (x : ZMod p).val) j : 𝓞 F_q)
    have hC_mod : ∀ j : ℕ, j < p →
        (Nat.factorial j : L) * mkL (C j) =
          ∑ x : (ZMod p)ˣ, (cL (x : ZMod p)) ^ k₀ *
            ∏ i ∈ Finset.range j, cL ((a : ZMod p) * (x : ZMod p) - (i : ZMod p)) := by
      intro j _
      dsimp [C]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, hχ₀_mod' x, mul_left_comm]
      congr 1
      rw [← map_natCast mkL j.factorial, ← map_mul mkL, ← Nat.cast_mul,
        ← Nat.descFactorial_eq_factorial_mul_choose, map_natCast]
      -- `descFactorial (a * x.val) j` in `ZMod p` equals `∏ i ∈ range j, (a * x - i)`!
      have hdesc : ((Nat.descFactorial (a * (x : ZMod p).val) j : ℕ) : ZMod p) =
          ∏ i ∈ Finset.range j, ((a : ZMod p) * (x : ZMod p) - (i : ZMod p)) := by
        clear * -
        induction j with
        | zero => simp
        | succ j ih =>
          by_cases hle : j ≤ a * (x : ZMod p).val
          · rw [Nat.descFactorial_succ, Nat.cast_mul, Finset.prod_range_succ, ← ih, mul_comm]
            congr 1
            rw [Nat.cast_sub hle, Nat.cast_mul, ZMod.natCast_zmod_val]
          · have hlt : a * (x : ZMod p).val < j := lt_of_not_ge hle
            rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt hlt), Nat.cast_zero]
            refine (Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt)) ?_).symm
            rw [sub_eq_zero, Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [← map_natCast cL, hdesc]
      simp only [map_prod, map_sub, map_mul, map_natCast]
    -- Show `C j ∈ P_q` for `j < k'`, and `C k' ∉ P_q`!
    have hC_mem : ∀ j < k', C j ∈ P_q := by
      intro j hj
      have hj_lt_p : j < p := lt_trans (lt_trans hj hk'_lt) (Nat.sub_lt hp.out.pos one_pos)
      have hfac_ne : (Nat.factorial j : L) ≠ 0 := by
        intro h0
        have hdvd : p ∣ Nat.factorial j := (CharP.cast_eq_zero_iff L p _).mp h0
        have hle : p ≤ j := hp.out.dvd_factorial.mp hdvd
        omega
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply mul_left_cancel₀ hfac_ne
      rw [mul_zero, hC_mod j hj_lt_p]
      -- Each term `∏ i ∈ range j, (a * x - i)` is a polynomial in `x` of degree `≤ j`
      -- Multiply by `x ^ k₀`: every monomial has degree `k₀ + r` with `1 ≤ k₀ + r < p - 1`!
      have hpoly_sum : ∀ (s : Finset ℕ) (d : ℕ), 0 < d → d + s.card < q →
          ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ d * ∏ i ∈ s, ((a : ZMod p) * (x : ZMod p) - (i : ZMod p))) = 0 := by
        intro s d hd hds
        induction s using Finset.induction_on generalizing d with
        | empty =>
          simp only [Finset.prod_empty, mul_one]
          exact sum_zmod_units_pow_eq_zero hd (by simpa using hds)
        | @insert i s his ih =>
          simp_rw [Finset.prod_insert his]
          rw [Finset.card_insert_of_notMem his] at hds
          have hsplit : ∀ x : (ZMod p)ˣ,
              (x : ZMod p) ^ d * (((a : ZMod p) * (x : ZMod p) - (i : ZMod p)) *
                ∏ m ∈ s, ((a : ZMod p) * (x : ZMod p) - (m : ZMod p))) =
              (a : ZMod p) * ((x : ZMod p) ^ (d + 1) * ∏ m ∈ s, ((a : ZMod p) * (x : ZMod p) - (m : ZMod p))) -
              (i : ZMod p) * ((x : ZMod p) ^ d * ∏ m ∈ s, ((a : ZMod p) * (x : ZMod p) - (m : ZMod p))) := by
            intro x; ring
          simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h1 := ih d hd (by omega)
          have h2 := ih (d + 1) (Nat.succ_pos d) (by omega)
          rw [h1, h2, mul_zero, mul_zero, sub_zero]
      have hsum0 := hpoly_sum (Finset.range j) k₀ hk₀_pos (by simpa using show k₀ + j < q by omega)
      have := congrArg cL hsum0
      simpa only [map_sum, map_mul, map_pow, map_prod, map_zero] using this
    have hCk'_not_mem : C k' ∉ P_q := by
      have hk'_lt_p : k' < p := lt_trans hk'_lt (Nat.sub_lt hp.out.pos one_pos)
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      intro h0
      have h1 := hC_mod k' hk'_lt_p
      rw [h0, mul_zero] at h1
      -- Compute the sum for `j = k'`: the leading term is `a^k' * ∑ x, x^(k₀ + k') = - a^k'`,
      -- and all lower terms sum to `0`!
      have hlead : ∀ (s : Finset ℕ), s.card ≤ k' →
          ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ (q - s.card) * ∏ i ∈ s, ((a : ZMod p) * (x : ZMod p) - (i : ZMod p))) =
            -(a : ZMod p) ^ s.card := by
        intro s hs
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.card_empty, Nat.sub_zero, Finset.prod_empty, mul_one, pow_zero]
          exact sum_zmod_units_pow_pred_eq
        | @insert i s his ih =>
          rw [Finset.card_insert_of_notMem his]
          simp_rw [Finset.prod_insert his]
          have hs_le : s.card ≤ k' := by
            rw [Finset.card_insert_of_notMem his] at hs; omega
          have hk_sub : q - (s.card + 1) + 1 = q - s.card := by
            have := hk'_lt
            omega
          have hsplit : ∀ x : (ZMod p)ˣ,
              (x : ZMod p) ^ (q - (s.card + 1)) * (((a : ZMod p) * (x : ZMod p) - (i : ZMod p)) *
                ∏ m ∈ s, ((a : ZMod p) * (x : ZMod p) - (m : ZMod p))) =
              (a : ZMod p) * ((x : ZMod p) ^ (q - s.card) * ∏ m ∈ s, ((a : ZMod p) * (x : ZMod p) - (m : ZMod p))) -
              (i : ZMod p) * ((x : ZMod p) ^ (q - (s.card + 1)) * ∏ m ∈ s, ((a : ZMod p) * (x : ZMod p) - (m : ZMod p))) := by
            intro x
            rw [← hk_sub, pow_succ]
            ring
          simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [ih hs_le]
          -- And the second sum has degree `q - (s.card + 1) + r` with `1 ≤ ... < q`!
          have hlow : ∀ (t : Finset ℕ) (d : ℕ), 0 < d → d + t.card < q →
              ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ d * ∏ m ∈ t, ((a : ZMod p) * (x : ZMod p) - (m : ZMod p))) = 0 := by
            intro t d hd hdt
            induction t using Finset.induction_on generalizing d with
            | empty =>
              simp only [Finset.prod_empty, mul_one]
              exact sum_zmod_units_pow_eq_zero hd hdt
            | @insert m t hmt iht =>
              simp_rw [Finset.prod_insert hmt]
              rw [Finset.card_insert_of_notMem hmt] at hdt
              have hsp : ∀ x : (ZMod p)ˣ,
                  (x : ZMod p) ^ d * (((a : ZMod p) * (x : ZMod p) - (m : ZMod p)) *
                    ∏ r ∈ t, ((a : ZMod p) * (x : ZMod p) - (r : ZMod p))) =
                  (a : ZMod p) * ((x : ZMod p) ^ (d + 1) * ∏ r ∈ t, ((a : ZMod p) * (x : ZMod p) - (r : ZMod p))) -
                  (m : ZMod p) * ((x : ZMod p) ^ d * ∏ r ∈ t, ((a : ZMod p) * (x : ZMod p) - (r : ZMod p))) := by
                intro x; ring
              simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum]
              rw [iht (d + 1) (Nat.succ_pos d) (by omega), iht d hd (by omega),
                mul_zero, mul_zero, sub_zero]
          have h2 : ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ (q - (s.card + 1)) *
              ∏ m ∈ s, ((a : ZMod p) * (x : ZMod p) - (m : ZMod p))) = 0 :=
            hlow s (q - (s.card + 1)) (by
              rw [Finset.card_insert_of_notMem his] at hs
              have : s.card + 1 ≤ k' := hs
              omega) (by
              rw [Finset.card_insert_of_notMem his] at hs
              omega)
          rw [h2, mul_zero, sub_zero, pow_succ']
          ring
      have hlead_k' := hlead (Finset.range k') (by simp)
      simp only [Finset.card_range, show q - k' = k₀ from by omega] at hlead_k'
      have hlead_L := congrArg cL hlead_k'
      simp only [map_sum, map_mul, map_pow, map_prod, map_neg] at hlead_L
      rw [hlead_L] at h1
      have ha_zmod : (a : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha_ne) ha_lt
      have ha_L : cL (a : ZMod p) ≠ 0 := by
        intro ha0
        exact ha_zmod (cL.injective (by simpa using ha0))
      exact pow_ne_zero k' ha_L (neg_eq_zero.mp h1.symm)
    -- Now compute `vP (Ideal.span {G₀}) = k' * vP (Ideal.span {π})`
    have hG₀_expand : ∃ R₀ : 𝓞 K,
        G₀ = (∑ j ∈ Finset.range p, algebraMap (𝓞 F_q) (𝓞 K) (C j) * π ^ j) + π ^ p * R₀ := by
      have hterm : ∀ x : (ZMod p)ˣ, ∃ r_x : 𝓞 K,
          ζ_p ^ (a * (x : ZMod p).val) =
            (∑ j ∈ Finset.range p, (Nat.choose (a * (x : ZMod p).val) j : 𝓞 K) * π ^ j) +
              π ^ p * r_x := by
        intro x
        have h1 : ζ_p = π + 1 := by dsimp [π]; ring
        rw [h1, add_pow]
        let N_x := a * (x : ZMod p).val
        have hsplit : Finset.range (N_x + 1) =
            (Finset.range (N_x + 1) ∩ Finset.range p) ∪ (Finset.range (N_x + 1) \ Finset.range p) := by
          ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_range]; omega
        rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 =>
          (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2)]
        have h_head : ∑ j ∈ Finset.range (N_x + 1) ∩ Finset.range p,
              π ^ j * 1 ^ (N_x - j) * (N_x.choose j : 𝓞 K) =
            ∑ j ∈ Finset.range p, (N_x.choose j : 𝓞 K) * π ^ j := by
          trans ∑ j ∈ Finset.range p, π ^ j * 1 ^ (N_x - j) * (N_x.choose j : 𝓞 K)
          · refine Finset.sum_subset Finset.inter_subset_right ?_
            intro j hj hnot
            simp only [Finset.mem_inter, Finset.mem_range] at hj hnot
            have hlt : N_x < j := by omega
            simp [Nat.choose_eq_zero_of_lt hlt]
          · refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
        have h_tail : ∃ r_x : 𝓞 K,
            ∑ j ∈ Finset.range (N_x + 1) \ Finset.range p,
              π ^ j * 1 ^ (N_x - j) * (N_x.choose j : 𝓞 K) = π ^ p * r_x := by
          refine ⟨∑ j ∈ Finset.range (N_x + 1) \ Finset.range p,
            π ^ (j - p) * (N_x.choose j : 𝓞 K), ?_⟩
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
          have hpj : p ≤ j := by omega
          rw [one_pow, mul_one, ← mul_assoc (π ^ p), ← pow_add, Nat.add_sub_of_le hpj]
        obtain ⟨r_x, hr_x⟩ := h_tail
        exact ⟨r_x, by rw [h_head, hr_x]⟩
      choose r_x hr_x using hterm
      refine ⟨∑ x : (ZMod p)ˣ, algebraMap (𝓞 F_q) (𝓞 K) (χ₀ x) * r_x x, ?_⟩
      dsimp [G₀, C]
      simp_rw [hr_x, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [map_sum, map_mul, map_natCast, Finset.sum_mul, mul_assoc]
      · refine Finset.sum_congr rfl fun x _ => by ring
    obtain ⟨R₀, hR₀⟩ := hG₀_expand
    -- Express `vP` in terms of ideal powers `P ^ n`
    let e := vP (Ideal.span {π})
    have he_pos : 0 < e := hvP_π_pos
    have hmem_pow_iff : ∀ (z : 𝓞 K) (n : ℕ), z ≠ 0 →
        (z ∈ P ^ n ↔ n ≤ vP (Ideal.span {z})) := by
      intro z n hz0
      have hz_span_ne : Ideal.span {z} ≠ ⊥ := by
        simp [hz0]
      have h1 : (z ∈ P ^ n) ↔ (P ^ n ∣ Ideal.span {z}) := by
        simp only [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]; rfl
      rw [h1]
      exact (hP_fm _ hz_span_ne).pow_dvd_iff_le_multiplicity
    have hπ_mem_Pe : π ∈ P ^ e := (hmem_pow_iff π e hπ_ne).mpr le_rfl
    have hE_mem : G₀ - algebraMap (𝓞 F_q) (𝓞 K) (C k') * π ^ k' ∈ P ^ (k' * e + 1) := by
      have hk'_lt_p : k' < p := lt_trans hk'_lt (Nat.sub_lt hp.out.pos one_pos)
      rw [hR₀, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk'_lt_p)]
      have hsub : algebraMap (𝓞 F_q) (𝓞 K) (C k') * π ^ k' +
            ∑ j ∈ (Finset.range p).erase k', algebraMap (𝓞 F_q) (𝓞 K) (C j) * π ^ j + π ^ p * R₀ -
            algebraMap (𝓞 F_q) (𝓞 K) (C k') * π ^ k' =
          (∑ j ∈ (Finset.range p).erase k', algebraMap (𝓞 F_q) (𝓞 K) (C j) * π ^ j) + π ^ p * R₀ := by
        ring
      rw [hsub]
      refine Ideal.add_mem _ (Ideal.sum_mem _ fun j hj => ?_) ?_
      · rw [Finset.mem_erase, Finset.mem_range] at hj
        rcases lt_trichotomy j k' with hlt | rfl | hgt
        · have hCj := hC_mem j hlt
          by_cases hCj0 : C j = 0
          · simp [hCj0]
          · have hCj_ne0 : algebraMap (𝓞 F_q) (𝓞 K) (C j) ≠ 0 := fun h0 =>
              hCj0 (FaithfulSMul.algebraMap_injective (𝓞 F_q) (𝓞 K) (by simpa using h0))
            have hv_le : k' * e + 1 ≤ vP (Ideal.span {algebraMap (𝓞 F_q) (𝓞 K) (C j)}) := by
              have h1 := hvP_of_mem_Pq (C j) hCj hCj0
              rw [hvP_p] at h1
              have h2 : k' * e + 1 ≤ q * e := by nlinarith [hk'_lt, he_pos]
              exact le_trans h2 h1
            exact Ideal.mul_mem_right _ _ ((hmem_pow_iff _ _ hCj_ne0).mpr hv_le)
        · exact absurd rfl hj.1
        · have hπj : π ^ j ∈ P ^ (j * e) := by
            rw [mul_comm j e, pow_mul]
            exact Ideal.pow_mem_pow hπ_mem_Pe j
          have hle : P ^ (j * e) ≤ P ^ (k' * e + 1) :=
            Ideal.pow_le_pow_right (by nlinarith [hgt, he_pos])
          exact Ideal.mul_mem_left _ _ (hle hπj)
      · have hπp : π ^ p ∈ P ^ (p * e) := by
          rw [mul_comm p e, pow_mul]
          exact Ideal.pow_mem_pow hπ_mem_Pe p
        have hle : P ^ (p * e) ≤ P ^ (k' * e + 1) :=
          Ideal.pow_le_pow_right (by nlinarith [hk'_lt_p, he_pos])
        exact Ideal.mul_mem_right _ _ (hle hπp)
    have hCk'_not_P : algebraMap (𝓞 F_q) (𝓞 K) (C k') ∉ P := by
      intro hmem
      exact hCk'_not_mem hmem
    have hCk'_vP : vP (Ideal.span {algebraMap (𝓞 F_q) (𝓞 K) (C k')}) = 0 := by
      by_contra hpos
      have hC_span_ne : Ideal.span {algebraMap (𝓞 F_q) (𝓞 K) (C k')} ≠ ⊥ := by
        simp only [ne_eq, Ideal.span_singleton_eq_bot]
        intro h0
        have hmem : algebraMap (𝓞 F_q) (𝓞 K) (C k') ∈ P := h0 ▸ P.zero_mem
        exact hCk'_not_mem hmem
      have hdvd : P ^ 1 ∣ Ideal.span {algebraMap (𝓞 F_q) (𝓞 K) (C k')} :=
        (hP_fm _ hC_span_ne).pow_dvd_iff_le_multiplicity.mpr (Nat.pos_of_ne_zero hpos)
      rw [pow_one, Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff] at hdvd
      exact hCk'_not_P hdvd
    have hCk'_ne0 : algebraMap (𝓞 F_q) (𝓞 K) (C k') ≠ 0 := fun h0 =>
      hCk'_not_P (h0 ▸ P.zero_mem)
    have hterm_ne0 : algebraMap (𝓞 F_q) (𝓞 K) (C k') * π ^ k' ≠ 0 :=
      mul_ne_zero hCk'_ne0 (pow_ne_zero k' hπ_ne)
    have hterm_vP : vP (Ideal.span {algebraMap (𝓞 F_q) (𝓞 K) (C k') * π ^ k'}) = k' * e := by
      rw [← Ideal.span_singleton_mul_span_singleton]
      change multiplicity P (Ideal.span {algebraMap (𝓞 F_q) (𝓞 K) (C k')} * Ideal.span {π ^ k'}) = k' * e
      rw [multiplicity_mul hP_prime'
          (hP_fm _ (by
            have h1 : Ideal.span {algebraMap (𝓞 F_q) (𝓞 K) (C k')} * Ideal.span {π ^ k'} =
                Ideal.span {algebraMap (𝓞 F_q) (𝓞 K) (C k') * π ^ k'} :=
              Ideal.span_singleton_mul_span_singleton _ _
            rw [h1]
            simp [hterm_ne0])),
        ← Ideal.span_singleton_pow, multiplicity_pow hP_prime']
      change vP (Ideal.span {algebraMap (𝓞 F_q) (𝓞 K) (C k')}) + k' * vP (Ideal.span {π}) = k' * e
      rw [hCk'_vP, zero_add]
    have hG₀_ne0 : G₀ ≠ 0 := by
      intro h0
      have h1 : (p : 𝓞 K) ^ m = 0 := by rw [← hG₀_eq, h0, zero_pow (by omega)]
      have h2 : (p : 𝓞 K) = 0 := eq_zero_of_pow_eq_zero h1
      have h3 : (p : K) = 0 := congrArg Subtype.val h2
      exact hp.out.ne_zero (Nat.cast_eq_zero.mp h3)
    have hG₀_vP : vP (Ideal.span {G₀}) = k' * e := by
      have hmem1 : G₀ ∈ P ^ (k' * e) := by
        have ht : algebraMap (𝓞 F_q) (𝓞 K) (C k') * π ^ k' ∈ P ^ (k' * e) :=
          (hmem_pow_iff _ _ hterm_ne0).mpr (by rw [hterm_vP])
        have hE1 : G₀ - algebraMap (𝓞 F_q) (𝓞 K) (C k') * π ^ k' ∈ P ^ (k' * e) :=
          Ideal.pow_le_pow_right (Nat.le_succ _) hE_mem
        simpa using Ideal.add_mem _ hE1 ht
      have hnot2 : G₀ ∉ P ^ (k' * e + 1) := by
        intro hmem2
        have ht : algebraMap (𝓞 F_q) (𝓞 K) (C k') * π ^ k' ∈ P ^ (k' * e + 1) := by
          have := Ideal.sub_mem _ hmem2 hE_mem
          simpa using this
        have hle := (hmem_pow_iff _ _ hterm_ne0).mp ht
        rw [hterm_vP] at hle
        omega
      have hle1 : k' * e ≤ vP (Ideal.span {G₀}) := (hmem_pow_iff _ _ hG₀_ne0).mp hmem1
      have hlt2 : vP (Ideal.span {G₀}) < k' * e + 1 := by
        by_contra hge
        exact hnot2 ((hmem_pow_iff _ _ hG₀_ne0).mpr (by omega))
      omega
    have hval_eq : 2 * m * (k' * e) = m * (q * e) := by
      have hlhs : vP (Ideal.span {G₀ ^ (2 * m)}) = 2 * m * (k' * e) := by
        dsimp [vP]
        rw [← Ideal.span_singleton_pow, multiplicity_pow hP_prime']
        change 2 * m * vP (Ideal.span {G₀}) = 2 * m * (k' * e)
        rw [hG₀_vP]
      have hrhs : vP (Ideal.span {(p : 𝓞 K) ^ m}) = m * (q * e) := by
        dsimp [vP]
        rw [← Ideal.span_singleton_pow, multiplicity_pow hP_prime']
        change m * vP (Ideal.span {(p : 𝓞 K)}) = m * (q * e)
        rw [hvP_p]
      rw [← hlhs, hG₀_eq, hrhs]
    have h2k' : 2 * k' = q := by
      have h1 : m * (2 * k' * e) = m * (q * e) := by linarith
      have h2 : 2 * k' * e = q * e := mul_left_cancel₀ hm_pos.ne' h1
      exact mul_right_cancel₀ he_pos.ne' h2
    have h2k₀ : 2 * k₀ = q := by omega
    -- Deduce `χ.IsQuadratic`
    intro x
    by_cases hx0 : x = 0
    · left; simp [hx0]
    right
    have hu : IsUnit x := isUnit_iff_ne_zero.mpr hx0
    obtain ⟨u, rfl⟩ := hu
    have h_mod : mkL ((χ₀ u) ^ 2) = 1 := by
      rw [map_pow, hχ₀_mod' u, ← pow_mul, mul_comm k₀ 2, h2k₀]
      have huq : (u : ZMod p) ^ q = 1 := by
        rw [← Units.val_pow_eq_pow_val]
        have : u ^ q = 1 := ZMod.units_pow_card_sub_one_eq_one p u
        rw [this, Units.val_one]
      rw [← map_pow, huq, map_one]
    have hpow_q : (χ₀ u) ^ 2 = ζ_q_Fq ^ ((2 * b * exp_of u) % q) := by
      dsimp [χ₀]
      conv_lhs =>
        rw [← pow_mul, mul_comm (b * exp_of u) 2, ← mul_assoc,
          ← Nat.div_add_mod (2 * b * exp_of u) q, pow_add, pow_mul,
          hζ_q_Fq.pow_eq_one, one_pow, one_mul]
    set d := (2 * b * exp_of u) % q
    have hd_lt : d < q := Nat.mod_lt _ hq_pos
    have hd0 : d = 0 := by
      by_contra hd_ne
      have hq_prod : (q : 𝓞 F_q) = ∏ j ∈ Finset.Ico 1 q, (1 - ζ_q_Fq ^ j) :=
        (prod_one_sub_primitiveRoot_of_pos hq_pos hζ_q_Fq).symm
      have hq_mem : (q : 𝓞 F_q) ∈ P_q := by
        rw [hq_prod, ← Finset.mul_prod_erase (Finset.Ico 1 q) (fun j => 1 - ζ_q_Fq ^ j)
          (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hd_ne, hd_lt⟩)]
        refine P_q.mul_mem_right _ ?_
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, ← hpow_q, h_mod, sub_self]
      have hq_zero_L : (q : L) = 0 := by
        rw [← map_natCast mkL, Ideal.Quotient.eq_zero_iff_mem]
        exact hq_mem
      exact hp_not_dvd_q ((CharP.cast_eq_zero_iff L p q).mp hq_zero_L)
    have hχ₀_sq : (χ₀ u) ^ 2 = 1 := by rw [hpow_q, hd0, pow_zero]
    have hχ_sq : (χ (u : ZMod p)) ^ 2 = 1 := by
      have h1 : (χ (u : ZMod p)) ^ 2 = ι (algebraMap (𝓞 F_q) (𝓞 K) ((χ₀ u) ^ 2) : K) := by
        rw [← hχ₀_map u, ← map_pow]
        congr 1
      rw [h1, hχ₀_sq]
      simp
    exact sq_eq_one_iff.mp hχ_sq
  · intro hχ_quad
    refine ⟨2, by omega, ?_⟩
    rw [show 2 * 2 = 2 * 2 from rfl, pow_mul, gaussSum_sq hχ hχ_quad hψ, mul_pow,
      ← MulChar.pow_apply' _ two_ne_zero, hχ_quad.sq_eq_one, MulChar.one_apply isUnit_neg_one,
      one_mul, ZMod.card]

/-- **Chowla-Mordell theorem (normalized Gauss sum form)**:
For an odd prime `p`, a nontrivial multiplicative character `χ : MulChar (ZMod p) ℂ`,
and a primitive additive character `ψ : AddChar (ZMod p) ℂ`, `gaussSum χ ψ / Real.sqrt p`
is a root of unity if and only if `χ` is quadratic. -/
theorem chowla_mordell {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) :
    (∃ m : ℕ, 0 < m ∧ (gaussSum χ ψ / (Real.sqrt p : ℂ)) ^ m = 1) ↔ χ.IsQuadratic := by
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp.out.pos))
  have hsqrt_sq : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p)
  rw [← chowla_mordell_pow hp2 hχ hψ]
  constructor
  · rintro ⟨m, hm_pos, hm_eq⟩
    refine ⟨m, hm_pos, ?_⟩
    have h1 : (gaussSum χ ψ / (Real.sqrt p : ℂ)) ^ (2 * m) = 1 := by
      rw [mul_comm, pow_mul, hm_eq, one_pow]
    simp_rw [div_pow, pow_mul, hsqrt_sq] at h1
    rw [div_eq_one_iff_eq (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero))] at h1
    rw [← pow_mul] at h1
    exact h1
  · rintro ⟨m, hm_pos, hm_eq⟩
    refine ⟨2 * m, by omega, ?_⟩
    simp_rw [div_pow, pow_mul, hsqrt_sq]
    rw [← pow_mul, hm_eq, div_self (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero))]

end Main

end ChowlaMordell
