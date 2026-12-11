module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Sophie Germain's Theorem (Xerj Math Q3527162)

This file formalizes Sophie Germain's theorem (1823) on Case I of Fermat's Last Theorem:

1. **Auxiliary-prime Sophie Germain theorem (`sophie_germain_auxiliary`)**: Let `p` and `q`
   be primes with `Odd p` such that:
   - there are no `a, b, c : ZMod q` with `a ≠ 0`, `b ≠ 0`, `c ≠ 0`, and `a ^ p + b ^ p + c ^ p = 0`,
   - `(p : ZMod q)` is not a `p`-th power in `ZMod q`.
   Then for all `x, y, z : ℤ`, `x ^ p + y ^ p + z ^ p = 0 → (p : ℤ) ∣ x * y * z`.

2. **Classical Sophie Germain theorem (`sophie_germain`)**: If `p` is an odd prime and
   `2 * p + 1` is prime (a Sophie Germain prime), then for all `x, y, z : ℤ`,
   `x ^ p + y ^ p + z ^ p = 0 → (p : ℤ) ∣ x * y * z`.
-/

public section

namespace SophieGermain

/-- The cyclotomic quotient `Q_p(x, y) = ∑_{i=0}^{p-1} x^i (-y)^{p-1-i}`. -/
def quotientSum (p : ℕ) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range p, x ^ i * (-y) ^ (p - 1 - i)

private lemma mul_quotientSum {p : ℕ} (hp : Odd p) (x y : ℤ) :
    (x + y) * quotientSum p x y = x ^ p + y ^ p := by
  unfold quotientSum
  have hgeom := geom_sum₂_mul x (-y) p
  have h1 : (x - (-y)) * (∑ i ∈ Finset.range p, x ^ i * (-y) ^ (p - 1 - i)) =
      x ^ p - (-y) ^ p := by
    rw [mul_comm]; exact hgeom
  rw [sub_neg_eq_add, hp.neg_pow, sub_neg_eq_add] at h1
  exact h1

private lemma quotientSum_cast_of_eq {R : Type*} [CommRing R] {p : ℕ} (x y : R)
    (h : x = -y) :
    ∑ i ∈ Finset.range p, x ^ i * (-y) ^ (p - 1 - i) = (p : R) * x ^ (p - 1) := by
  rw [← h]
  have hterm : ∀ i ∈ Finset.range p, x ^ i * x ^ (p - 1 - i) = x ^ (p - 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← pow_add]
    congr 1
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma isCoprime_add_quotientSum {p : ℕ} (hp_prime : Nat.Prime p) (hp_odd : Odd p)
    {x y z : ℤ} (hxy : IsCoprime x y) (hflt : x ^ p + y ^ p + z ^ p = 0)
    (hpz : ¬ (p : ℤ) ∣ z) :
    IsCoprime (x + y) (quotientSum p x y) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hr_xy : (r : ℤ) ∣ x + y :=
    Int.natCast_dvd.mpr (dvd_trans hr_dvd (Nat.gcd_dvd_left _ _))
  have hr_Q : (r : ℤ) ∣ quotientSum p x y :=
    Int.natCast_dvd.mpr (dvd_trans hr_dvd (Nat.gcd_dvd_right _ _))
  have : Fact (Nat.Prime r) := ⟨hr_prime⟩
  have hxy_mod : (x : ZMod r) = -(y : ZMod r) := by
    have h0 : ((x + y : ℤ) : ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr_xy
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hQ_mod : ((quotientSum p x y : ℤ) : ZMod r) = (p : ZMod r) * (x : ZMod r) ^ (p - 1) := by
    unfold quotientSum
    push_cast
    exact quotientSum_cast_of_eq (x : ZMod r) (y : ZMod r) hxy_mod
  have hQ0 : ((quotientSum p x y : ℤ) : ZMod r) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr_Q
  rw [hQ0] at hQ_mod
  have hmul : (p : ZMod r) = 0 ∨ (x : ZMod r) = 0 := by
    rcases mul_eq_zero.mp hQ_mod.symm with h1 | h2
    · exact Or.inl h1
    · right; by_contra hx0; exact pow_ne_zero _ hx0 h2
  rcases hmul with hr_p | hr_x
  · have hrp_dvd : r ∣ p := (ZMod.natCast_eq_zero_iff p r).mp hr_p
    have hrp_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime hp_prime).mp hrp_dvd
    rw [hrp_eq] at hr_xy
    have hp_sum : (p : ℤ) ∣ x ^ p + y ^ p := by
      rw [← mul_quotientSum hp_odd]
      exact dvd_mul_of_dvd_left hr_xy _
    have hp_zpow : (p : ℤ) ∣ z ^ p := by
      have : z ^ p = -(x ^ p + y ^ p) := by linarith
      rw [this]
      exact dvd_neg.mpr hp_sum
    have hp_z : (p : ℤ) ∣ z := (Nat.prime_iff_prime_int.mp hp_prime).dvd_of_dvd_pow hp_zpow
    exact hpz hp_z
  · have hrx_dvd : (r : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x r).mp hr_x
    have hry_dvd : (r : ℤ) ∣ y := by
      have : y = (x + y) - x := by ring
      rw [this]
      exact dvd_sub hr_xy hrx_dvd
    have hr_one : (r : ℤ) ∣ 1 := by
      obtain ⟨u, v, huv⟩ := hxy
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hrx_dvd u) (dvd_mul_of_dvd_right hry_dvd v)
    have : r ∣ 1 := Int.natCast_dvd_natCast.mp hr_one
    exact hr_prime.not_dvd_one this

/-- If `IsCoprime u v` and `u * v = w ^ p` in `ℤ` with `Odd p`, then both `u` and `v` are
`p`-th powers in `ℤ`. -/
private lemma exists_pow_of_mul_eq_pow {p : ℕ} (hp_odd : Odd p) {u v w : ℤ}
    (hcop : IsCoprime u v) (hmul : u * v = w ^ p) :
    (∃ a : ℤ, a ^ p = u) ∧ (∃ b : ℤ, b ^ p = v) := by
  have helper : ∀ {u v w : ℤ}, IsCoprime u v → u * v = w ^ p → ∃ a : ℤ, a ^ p = u := by
    intro u v w hcop hmul
    obtain ⟨a, ha⟩ := exists_associated_pow_of_mul_eq_pow
      (isUnit_of_dvd_one (by
        obtain ⟨r, s, hrs⟩ := hcop
        rw [← hrs]
        exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left u v) r)
          (dvd_mul_of_dvd_right (gcd_dvd_right u v) s))) hmul
    obtain ⟨ε, hε⟩ := ha
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨a, by simpa using hε⟩
    · refine ⟨-a, ?_⟩
      rw [hp_odd.neg_pow]
      simpa using hε
  exact ⟨helper hcop hmul, helper hcop.symm (by rw [mul_comm]; exact hmul)⟩

/-- Core Barlow–Germain contradiction for pairwise coprime solutions not divisible by `p`. -/
private lemma sophie_germain_coprime {p q : ℕ} (hp_prime : Nat.Prime p) (hp_odd : Odd p)
    (hq_prime : Nat.Prime q)
    (hno_sum : ∀ a b c : ZMod q, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ p + b ^ p + c ^ p ≠ 0)
    (hno_pow : ∀ u : ZMod q, u ^ p ≠ (p : ZMod q))
    {x y z : ℤ} (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hflt : x ^ p + y ^ p + z ^ p = 0)
    (hpx : ¬ (p : ℤ) ∣ x) (hpy : ¬ (p : ℤ) ∣ y) (hpz : ¬ (p : ℤ) ∣ z) : False := by
  have : Fact (Nat.Prime q) := ⟨hq_prime⟩
  have hcore : ∀ {x y z : ℤ}, IsCoprime x y → IsCoprime y z → IsCoprime z x →
      x ^ p + y ^ p + z ^ p = 0 →
      ¬ (p : ℤ) ∣ x → ¬ (p : ℤ) ∣ y → ¬ (p : ℤ) ∣ z →
      (x : ZMod q) = 0 → False := by
    intro x y z hxy hyz hzx hflt hpx hpy hpz hxq
    have hflt_yz : y ^ p + z ^ p + x ^ p = 0 := by linarith
    have hflt_zx : z ^ p + x ^ p + y ^ p = 0 := by linarith
    have hcop_yz := isCoprime_add_quotientSum hp_prime hp_odd hyz hflt_yz hpx
    have hcop_zx := isCoprime_add_quotientSum hp_prime hp_odd hzx hflt_zx hpy
    have hcop_xy := isCoprime_add_quotientSum hp_prime hp_odd hxy hflt hpz
    have hmul_yz : (y + z) * quotientSum p y z = (-x) ^ p := by
      rw [mul_quotientSum hp_odd, hp_odd.neg_pow]; linarith
    have hmul_zx : (z + x) * quotientSum p z x = (-y) ^ p := by
      rw [mul_quotientSum hp_odd, hp_odd.neg_pow]; linarith
    have hmul_xy : (x + y) * quotientSum p x y = (-z) ^ p := by
      rw [mul_quotientSum hp_odd, hp_odd.neg_pow]; linarith
    obtain ⟨⟨a, ha⟩, ⟨α, hα⟩⟩ := exists_pow_of_mul_eq_pow hp_odd hcop_yz hmul_yz
    obtain ⟨⟨b, hb⟩, _⟩ := exists_pow_of_mul_eq_pow hp_odd hcop_zx hmul_zx
    obtain ⟨⟨c, hc⟩, _⟩ := exists_pow_of_mul_eq_pow hp_odd hcop_xy hmul_xy
    have hyq : (y : ZMod q) ≠ 0 := by
      intro hy0
      have hqx : (q : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp hxq
      have hqy : (q : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp hy0
      obtain ⟨u, v, huv⟩ := hxy
      have hq1 : (q : ℤ) ∣ 1 := by
        rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hqx u) (dvd_mul_of_dvd_right hqy v)
      exact hq_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hq1)
    have hzq : (z : ZMod q) ≠ 0 := by
      intro hz0
      have hqx : (q : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp hxq
      have hqz : (q : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp hz0
      obtain ⟨u, v, huv⟩ := hzx
      have hq1 : (q : ℤ) ∣ 1 := by
        rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hqz u) (dvd_mul_of_dvd_right hqx v)
      exact hq_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hq1)
    have ha_mod : (a : ZMod q) ^ p = (y : ZMod q) + (z : ZMod q) := by
      have := congr_arg (Int.cast (R := ZMod q)) ha
      simpa using this
    have hb_mod : (b : ZMod q) ^ p = (z : ZMod q) := by
      have := congr_arg (Int.cast (R := ZMod q)) hb
      simpa [hxq] using this
    have hc_mod : (c : ZMod q) ^ p = (y : ZMod q) := by
      have := congr_arg (Int.cast (R := ZMod q)) hc
      simpa [hxq] using this
    have hbq : (b : ZMod q) ≠ 0 := by
      intro h; rw [h, zero_pow hp_prime.ne_zero] at hb_mod; exact hzq hb_mod.symm
    have hcq : (c : ZMod q) ≠ 0 := by
      intro h; rw [h, zero_pow hp_prime.ne_zero] at hc_mod; exact hyq hc_mod.symm
    have haq : (a : ZMod q) = 0 := by
      by_contra ha0
      have hsum0 : (b : ZMod q) ^ p + (c : ZMod q) ^ p + (-(a : ZMod q)) ^ p = 0 := by
        rw [hp_odd.neg_pow, hb_mod, hc_mod, ha_mod]
        ring
      exact hno_sum (b : ZMod q) (c : ZMod q) (-(a : ZMod q)) hbq hcq (neg_ne_zero.mpr ha0) hsum0
    have hyz_eq : (y : ZMod q) = -(z : ZMod q) := by
      rw [haq, zero_pow hp_prime.ne_zero] at ha_mod
      exact eq_neg_of_add_eq_zero_left ha_mod.symm
    have hα_mod : (α : ZMod q) ^ p = (p : ZMod q) * (y : ZMod q) ^ (p - 1) := by
      have h1 := congr_arg (Int.cast (R := ZMod q)) hα
      unfold quotientSum at h1
      push_cast at h1
      rw [quotientSum_cast_of_eq (y : ZMod q) (z : ZMod q) hyz_eq] at h1
      exact h1
    rw [← hc_mod] at hα_mod
    have hc_pow_ne : ((c : ZMod q) ^ (p - 1)) ≠ 0 := pow_ne_zero _ hcq
    refine hno_pow ((α : ZMod q) * ((c : ZMod q) ^ (p - 1))⁻¹) ?_
    rw [mul_pow, inv_pow, hα_mod, ← pow_mul, mul_comm p (p - 1), pow_mul]
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc_pow_ne), mul_one]
  have hflt_q : (x : ZMod q) ^ p + (y : ZMod q) ^ p + (z : ZMod q) ^ p = 0 := by
    have := congr_arg (Int.cast (R := ZMod q)) hflt
    simpa using this
  by_cases hxq : (x : ZMod q) = 0
  · exact hcore hxy hyz hzx hflt hpx hpy hpz hxq
  · by_cases hyq : (y : ZMod q) = 0
    · exact hcore hyz hzx hxy (by linarith) hpy hpz hpx hyq
    · by_cases hzq : (z : ZMod q) = 0
      · exact hcore hzx hxy hyz (by linarith) hpz hpx hpy hzq
      · exact hno_sum (x : ZMod q) (y : ZMod q) (z : ZMod q) hxq hyq hzq hflt_q

/-- **Sophie Germain's theorem (auxiliary-prime form)**:
Let `p` and `q` be primes with `Odd p` such that no three nonzero `p`-th powers mod `q`
sum to `0` and `(p : ZMod q)` is not a `p`-th power mod `q`. Then for all `x, y, z : ℤ`,
`x ^ p + y ^ p + z ^ p = 0 → (p : ℤ) ∣ x * y * z`. -/
theorem sophie_germain_auxiliary {p q : ℕ} (hp_prime : Nat.Prime p) (hp_odd : Odd p)
    (hq_prime : Nat.Prime q)
    (hno_sum : ∀ a b c : ZMod q, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ p + b ^ p + c ^ p ≠ 0)
    (hno_pow : ∀ u : ZMod q, u ^ p ≠ (p : ZMod q))
    {x y z : ℤ} (hflt : x ^ p + y ^ p + z ^ p = 0) :
    (p : ℤ) ∣ x * y * z := by
  by_contra hp_ndvd
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp_prime
  have hpx : ¬ (p : ℤ) ∣ x := fun h => hp_ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h y) z)
  have hpy : ¬ (p : ℤ) ∣ y := fun h => hp_ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x) z)
  have hpz : ¬ (p : ℤ) ∣ z := fun h => hp_ndvd (dvd_mul_of_dvd_right h (x * y))
  have hx0 : x ≠ 0 := fun h => hpx (h ▸ dvd_zero _)
  set g : ℕ := Nat.gcd (Int.gcd x y) z.natAbs
  have hg_pos : 0 < g := by
    have hxy_pos : 0 < Int.gcd x y := Nat.pos_of_ne_zero (by
      intro h; exact hx0 (Int.gcd_eq_zero_iff.mp h).1)
    exact Nat.gcd_pos_of_pos_left _ hxy_pos
  have hg_x : (g : ℤ) ∣ x := Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hg_y : (g : ℤ) ∣ y := Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hg_z : (g : ℤ) ∣ z := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  obtain ⟨x', hx'⟩ := hg_x
  obtain ⟨y', hy'⟩ := hg_y
  obtain ⟨z', hz'⟩ := hg_z
  have hflt' : x' ^ p + y' ^ p + z' ^ p = 0 := by
    have hmul : (g : ℤ) ^ p * (x' ^ p + y' ^ p + z' ^ p) = 0 := by
      have : (g : ℤ) ^ p * (x' ^ p + y' ^ p + z' ^ p) =
          ((g : ℤ) * x') ^ p + ((g : ℤ) * y') ^ p + ((g : ℤ) * z') ^ p := by ring
      rw [this, ← hx', ← hy', ← hz', hflt]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero p (Nat.cast_ne_zero.mpr hg_pos.ne'))
  have hpx' : ¬ (p : ℤ) ∣ x' := fun h => hpx (hx' ▸ dvd_mul_of_dvd_right h _)
  have hpy' : ¬ (p : ℤ) ∣ y' := fun h => hpy (hy' ▸ dvd_mul_of_dvd_right h _)
  have hpz' : ¬ (p : ℤ) ∣ z' := fun h => hpz (hz' ▸ dvd_mul_of_dvd_right h _)
  have hgcd_one : ∀ r : ℕ, Nat.Prime r → ¬ ((r : ℤ) ∣ x' ∧ (r : ℤ) ∣ y' ∧ (r : ℤ) ∣ z') := by
    intro r hr ⟨hrx, hry, hrz⟩
    have hrg_x : r * g ∣ x.natAbs := by
      rw [hx', Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
      exact mul_dvd_mul_left g (Int.natCast_dvd.mp hrx)
    have hrg_y : r * g ∣ y.natAbs := by
      rw [hy', Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
      exact mul_dvd_mul_left g (Int.natCast_dvd.mp hry)
    have hrg_z : r * g ∣ z.natAbs := by
      rw [hz', Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
      exact mul_dvd_mul_left g (Int.natCast_dvd.mp hrz)
    have hrg_g : r * g ∣ g :=
      Nat.dvd_gcd (Nat.dvd_gcd hrg_x hrg_y) hrg_z
    have hr1 : r ∣ 1 := by
      obtain ⟨k, hk⟩ := hrg_g
      refine ⟨k, ?_⟩
      have : g * 1 = g * (r * k) := by linarith
      exact mul_left_cancel₀ hg_pos.ne' this
    exact hr.not_dvd_one hr1
  have hcop_pair : ∀ {u v w : ℤ}, u ^ p + v ^ p + w ^ p = 0 →
      (∀ r : ℕ, Nat.Prime r → ¬ ((r : ℤ) ∣ u ∧ (r : ℤ) ∣ v ∧ (r : ℤ) ∣ w)) →
      IsCoprime u v := by
    intro u v w hsum hno
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hne
    have hru : (r : ℤ) ∣ u := Int.natCast_dvd.mpr (dvd_trans hrdvd (Nat.gcd_dvd_left _ _))
    have hrv : (r : ℤ) ∣ v := Int.natCast_dvd.mpr (dvd_trans hrdvd (Nat.gcd_dvd_right _ _))
    have hrw_pow : (r : ℤ) ∣ w ^ p := by
      have : w ^ p = -(u ^ p + v ^ p) := by linarith
      rw [this]
      exact dvd_neg.mpr (dvd_add (dvd_pow hru hp_prime.ne_zero) (dvd_pow hrv hp_prime.ne_zero))
    have hrw : (r : ℤ) ∣ w := (Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow hrw_pow
    exact hno r hr ⟨hru, hrv, hrw⟩
  have hxy' : IsCoprime x' y' := hcop_pair hflt' hgcd_one
  have hyz' : IsCoprime y' z' :=
    hcop_pair (by linarith) (fun r hr ⟨h1, h2, h3⟩ => hgcd_one r hr ⟨h3, h1, h2⟩)
  have hzx' : IsCoprime z' x' :=
    hcop_pair (by linarith) (fun r hr ⟨h1, h2, h3⟩ => hgcd_one r hr ⟨h2, h3, h1⟩)
  exact sophie_germain_coprime hp_prime hp_odd hq_prime hno_sum hno_pow
    hxy' hyz' hzx' hflt' hpx' hpy' hpz'

/-- **Sophie Germain's theorem (1823)**: If `p` is an odd prime such that `2 * p + 1` is also
prime (a Sophie Germain prime), then Case I of Fermat's Last Theorem holds for `p`:
for all `x, y, z : ℤ`, `x ^ p + y ^ p + z ^ p = 0 → (p : ℤ) ∣ x * y * z`. -/
theorem sophie_germain {p : ℕ} (hp_prime : Nat.Prime p) (hp_odd : Odd p)
    (hq_prime : Nat.Prime (2 * p + 1)) {x y z : ℤ} (hflt : x ^ p + y ^ p + z ^ p = 0) :
    (p : ℤ) ∣ x * y * z := by
  set q := 2 * p + 1
  have : Fact (Nat.Prime q) := ⟨hq_prime⟩
  have hp3 : 3 ≤ p := by
    have h2 := hp_prime.two_le
    obtain ⟨k, hk⟩ := hp_odd
    omega
  have hq7 : 7 ≤ q := by omega
  have hpow_pm : ∀ u : ZMod q, u ≠ 0 → u ^ p = 1 ∨ u ^ p = -1 := by
    intro u hu
    have hflt_q : u ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu
    have hq1 : q - 1 = p * 2 := by omega
    rw [hq1, pow_mul] at hflt_q
    exact sq_eq_one_iff.mp hflt_q
  have hno_sum : ∀ a b c : ZMod q, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ p + b ^ p + c ^ p ≠ 0 := by
    intro a b c ha hb hc hsum
    have h1 : (1 : ZMod q) ≠ 0 := one_ne_zero
    have h3 : (3 : ZMod q) ≠ 0 := by
      intro h
      have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)
      have hle := Nat.le_of_dvd (by norm_num) hd
      omega
    rcases hpow_pm a ha with ha1 | ha1 <;>
    rcases hpow_pm b hb with hb1 | hb1 <;>
    rcases hpow_pm c hc with hc1 | hc1 <;>
    rw [ha1, hb1, hc1] at hsum
    · exact h3 (by linear_combination hsum)
    · exact h1 (by linear_combination hsum)
    · exact h1 (by linear_combination hsum)
    · exact h1 (by linear_combination -hsum)
    · exact h1 (by linear_combination hsum)
    · exact h1 (by linear_combination -hsum)
    · exact h1 (by linear_combination -hsum)
    · exact h3 (by linear_combination -hsum)
  have hno_pow : ∀ u : ZMod q, u ^ p ≠ (p : ZMod q) := by
    intro u hu
    have hpq_ne : (p : ZMod q) ≠ 0 := by
      intro h0
      have hd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
      have hle := Nat.le_of_dvd hp_prime.pos hd
      omega
    have hu0 : u ≠ 0 := by
      intro h; rw [h, zero_pow hp_prime.ne_zero] at hu; exact hpq_ne hu.symm
    rcases hpow_pm u hu0 with h1 | h1
    · rw [h1] at hu
      have h0 : ((p - 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one, ← hu, sub_self]
      have hd : q ∣ p - 1 := (ZMod.natCast_eq_zero_iff (p - 1) q).mp h0
      have hle := Nat.le_of_dvd (by omega) hd
      omega
    · rw [h1] at hu
      have h0 : ((p + 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_add, Nat.cast_one, ← hu]; ring
      have hd : q ∣ p + 1 := (ZMod.natCast_eq_zero_iff (p + 1) q).mp h0
      have hle := Nat.le_of_dvd (by omega) hd
      omega
  exact sophie_germain_auxiliary hp_prime hp_odd hq_prime hno_sum hno_pow hflt

end SophieGermain

end
