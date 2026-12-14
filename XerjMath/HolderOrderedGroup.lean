module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Hölder's Theorem for Archimedean Linearly Ordered Groups (Q1995468)

This file proves Hölder's theorem for (not necessarily commutative) Archimedean linearly
ordered groups `G` (`[Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]`):
1. `mul_comm_of_archimedean`: every Archimedean linearly ordered group is abelian.
2. `holder_theorem_add`: there exists an injective order-preserving map `φ : G → ℝ`
   satisfying `φ (x * y) = φ x + φ y` and `x ≤ y ↔ φ x ≤ φ y`.
3. `holder_theorem`: there exists an injective order-preserving group homomorphism
   `φ : G →* Multiplicative ℝ` (`x ≤ y ↔ φ x ≤ φ y`).
-/

public section

namespace HolderOrderedGroup

/-- A linearly ordered group `G` is Archimedean if for every `a > 1` and `b : G`,
there exists `n : ℕ` with `b < a ^ n`. -/
def IsArchimedean (G : Type*) [Group G] [LinearOrder G] : Prop :=
  ∀ a b : G, 1 < a → ∃ n : ℕ, b < a ^ n

section Helpers

private lemma pow_lt_pow_pos {G : Type*} [Monoid G] [Preorder G] [MulLeftStrictMono G]
    [MulRightStrictMono G] {u v : G} (huv : u < v) {n : ℕ} (hn : 0 < n) : u ^ n < v ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simpa using huv
  | succ k _ ih => rw [pow_succ, pow_succ]; exact mul_lt_mul_of_lt_of_lt ih huv

private lemma inv_le_inv_noncomm {G : Type*} [Group G] [LE G] [MulLeftMono G] [MulRightMono G]
    {a b : G} (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have h1 := mul_le_mul_right h a⁻¹
  rw [inv_mul_cancel] at h1
  have h2 := mul_le_mul_left h1 b⁻¹
  simpa [mul_assoc] using h2

private lemma pow_zpow_lt_pow {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    {a : G} (ha : 1 < a) {m n : ℤ} (hmn : m < n) : a ^ m < a ^ n := by
  have hk : 0 < n - m := sub_pos.mpr hmn
  lift (n - m) to ℕ using hk.le with k hk_eq
  have hk_pos : 0 < k := by omega
  have h1 : 1 < a ^ k := one_lt_pow ha (Nat.ne_of_gt hk_pos)
  have hmul : a ^ m * 1 < a ^ m * a ^ k := mul_lt_mul_right h1 (a ^ m)
  rw [mul_one, ← zpow_natCast, ← zpow_add, hk_eq, add_sub_cancel] at hmul
  exact hmul

private lemma zpow_le_zpow_iff {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    {a : G} (ha : 1 < a) {m n : ℤ} : a ^ m ≤ a ^ n ↔ m ≤ n := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact absurd h (not_le_of_gt (pow_zpow_lt_pow ha hlt))
  · intro h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (pow_zpow_lt_pow ha hlt)

private lemma zpow_lt_zpow_iff {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    {a : G} (ha : 1 < a) {m n : ℤ} : a ^ m < a ^ n ↔ m < n :=
  ⟨fun h => by
    by_contra hle
    push Not at hle
    exact absurd h (not_lt_of_ge ((zpow_le_zpow_iff ha).mpr hle)),
   pow_zpow_lt_pow ha⟩

private lemma exists_zpow_interval {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    (hArch : IsArchimedean G) {d : G} (hd : 1 < d) (x : G) :
    ∃ m : ℤ, d ^ m ≤ x ∧ x < d ^ (m + 1) := by
  obtain ⟨n₁, hn₁⟩ := hArch d x hd
  obtain ⟨n₂, hn₂⟩ := hArch d x⁻¹ hd
  have hlow : d ^ (-(n₂ : ℤ)) < x := by
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_of_inv_lt hn₂
  have hex : ∃ k : ℕ, (n₁ : ℤ) - k < (n₁ : ℤ) + 1 ∧ d ^ ((n₁ : ℤ) - k) ≤ x := by
    refine ⟨n₁ + n₂, by omega, ?_⟩
    have : (n₁ : ℤ) - ↑(n₁ + n₂) = -(n₂ : ℤ) := by omega
    rw [this]
    exact le_of_lt hlow
  set k := Nat.find hex
  have hk := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have h0' : k = 0 := Nat.eq_zero_of_le_zero (by omega)
    have hk' : d ^ ((n₁ : ℤ) - k) ≤ x := hk.2
    rw [h0', Nat.cast_zero, sub_zero] at hk'
    have : x < d ^ (n₁ : ℤ) := by simpa [zpow_natCast] using hn₁
    exact absurd hk' (not_le_of_gt this)
  refine ⟨(n₁ : ℤ) - k, hk.2, ?_⟩
  by_contra hle
  push Not at hle
  have hprev := Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos)
  apply hprev
  refine ⟨by omega, ?_⟩
  have heq : (n₁ : ℤ) - ↑(k - 1) = (n₁ : ℤ) - k + 1 := by omega
  rw [heq]
  exact hle

private lemma exists_half_pos {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    (hNoLeast : ∀ e : G, 1 < e → ∃ b : G, 1 < b ∧ b < e) {c : G} (hc : 1 < c) :
    ∃ d : G, 1 < d ∧ d * d ≤ c := by
  obtain ⟨b, hb1, hbc⟩ := hNoLeast c hc
  let d := min b (b⁻¹ * c)
  have h1 : 1 < b⁻¹ * c := by
    have := mul_lt_mul_right hbc b⁻¹
    simpa using this
  refine ⟨d, lt_min hb1 h1, ?_⟩
  have hd1 : d ≤ b := min_le_left b (b⁻¹ * c)
  have hd2 : d ≤ b⁻¹ * c := min_le_right b (b⁻¹ * c)
  calc d * d ≤ b * d := mul_le_mul_left hd1 d
  _ ≤ b * (b⁻¹ * c) := mul_le_mul_right hd2 b
  _ = c := by simp

end Helpers

/-- **Commutativity of Archimedean Linearly Ordered Groups** (Hölder's Theorem, Part 1, Q1995468):
every Archimedean linearly ordered group is abelian. -/
theorem mul_comm_of_archimedean {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    (hArch : IsArchimedean G) (x y : G) : x * y = y * x := by
  by_cases hLeast : ∃ e : G, 1 < e ∧ ∀ z : G, 1 < z → e ≤ z
  · obtain ⟨e, he1, he_min⟩ := hLeast
    have hpow : ∀ z : G, ∃ k : ℤ, z = e ^ k := by
      intro z
      obtain ⟨k, hk1, hk2⟩ := exists_zpow_interval hArch he1 z
      refine ⟨k, ?_⟩
      have h1 : 1 ≤ e ^ (-k) * z := by
        have := mul_le_mul_right hk1 (e ^ (-k))
        simpa [← zpow_add] using this
      have hk2' : z < e ^ k * e := by simpa [zpow_add] using hk2
      have h2 : e ^ (-k) * z < e := by
        have := mul_lt_mul_right hk2' (e ^ (-k))
        simpa [← mul_assoc, ← zpow_add] using this
      have heq1 : e ^ (-k) * z = 1 := by
        by_contra hne
        have hgt : 1 < e ^ (-k) * z := lt_of_le_of_ne h1 (Ne.symm hne)
        exact absurd (he_min _ hgt) (not_le_of_gt h2)
      calc z = e ^ k * (e ^ (-k) * z) := by simp [← mul_assoc]
      _ = e ^ k * 1 := by rw [heq1]
      _ = e ^ k := mul_one _
    obtain ⟨m, rfl⟩ := hpow x
    obtain ⟨n, rfl⟩ := hpow y
    rw [← zpow_add, ← zpow_add, add_comm]
  · push Not at hLeast
    have hNoLeast : ∀ e : G, 1 < e → ∃ b : G, 1 < b ∧ b < e := by
      intro e he
      obtain ⟨b, hb1, hbe⟩ := hLeast e he
      exact ⟨b, hb1, hbe⟩
    have hle_comm : ∀ u v : G, v * u ≤ u * v := by
      intro u v
      by_contra hlt
      push Not at hlt
      let c := (u * v)⁻¹ * (v * u)
      have hc : 1 < c := by
        have := mul_lt_mul_right hlt (u * v)⁻¹
        simpa [c] using this
      obtain ⟨d, hd1, hd2⟩ := exists_half_pos hNoLeast hc
      obtain ⟨m, hm1, hm2⟩ := exists_zpow_interval hArch hd1 u
      obtain ⟨n, hn1, hn2⟩ := exists_zpow_interval hArch hd1 v
      have h_upper : v * u < d ^ (m + n + 2) := by
        calc v * u < d ^ (n + 1) * u := mul_lt_mul_left hn2 u
        _ < d ^ (n + 1) * d ^ (m + 1) := mul_lt_mul_right hm2 (d ^ (n + 1))
        _ = d ^ (m + n + 2) := by rw [← zpow_add]; ring_nf
      have h_lower : d ^ (m + n) ≤ u * v := by
        calc d ^ (m + n) = d ^ m * d ^ n := zpow_add d m n
        _ ≤ u * d ^ n := mul_le_mul_left hm1 (d ^ n)
        _ ≤ u * v := mul_le_mul_right hn1 u
      have hc_lt : c < d * d := by
        calc c = (u * v)⁻¹ * (v * u) := rfl
        _ < (u * v)⁻¹ * d ^ (m + n + 2) := mul_lt_mul_right h_upper (u * v)⁻¹
        _ ≤ (d ^ (m + n))⁻¹ * d ^ (m + n + 2) :=
            mul_le_mul_left (inv_le_inv_noncomm h_lower) (d ^ (m + n + 2))
        _ = d * d := by
            rw [← zpow_neg, ← zpow_add]
            have : -(m + n) + (m + n + 2) = (2 : ℤ) := by ring
            rw [this, zpow_two]
      exact absurd (lt_of_lt_of_le hc_lt hd2) (lt_irrefl c)
    exact le_antisymm (hle_comm y x) (hle_comm x y)

section DedekindCut

private def holderSet {G : Type*} [Group G] [LinearOrder G] (a x : G) : Set ℝ :=
  { r : ℝ | ∃ (m : ℤ) (n : ℕ), 0 < n ∧ r = (m : ℝ) / (n : ℝ) ∧ a ^ m ≤ x ^ n }

private noncomputable def holderMap {G : Type*} [Group G] [LinearOrder G] (a x : G) : ℝ :=
  sSup (holderSet a x)

private lemma holderSet_nonempty {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    (hArch : IsArchimedean G) {a : G} (ha : 1 < a) (x : G) : (holderSet a x).Nonempty := by
  obtain ⟨m, hm, _⟩ := exists_zpow_interval hArch ha x
  exact ⟨(m : ℝ) / (1 : ℕ), m, 1, Nat.one_pos, rfl, by simpa using hm⟩

private lemma holderSet_bddAbove {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    (hArch : IsArchimedean G) {a : G} (ha : 1 < a) (x : G) : BddAbove (holderSet a x) := by
  obtain ⟨K, hK⟩ := hArch a x ha
  refine ⟨(K : ℝ), ?_⟩
  rintro r ⟨m, n, hn, rfl, hle⟩
  have hx_le : x ≤ a ^ (K : ℤ) := by simpa [zpow_natCast] using le_of_lt hK
  have hpow : x ^ n ≤ a ^ ((K : ℤ) * n) := by
    calc x ^ n ≤ (a ^ (K : ℤ)) ^ n := pow_le_pow_left hx_le n
    _ = a ^ ((K : ℤ) * n) := by rw [← zpow_natCast, ← zpow_mul]
  have hm_le : m ≤ (K : ℤ) * n := (zpow_le_zpow_iff ha).mp (hle.trans hpow)
  have hm_le_R : (m : ℝ) ≤ (K : ℝ) * (n : ℝ) := by exact_mod_cast hm_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact (div_le_iff₀ hn_pos).mpr hm_le_R

private lemma holderMap_add {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    (hArch : IsArchimedean G) {a : G} (ha : 1 < a) (x y : G) :
    holderMap a (x * y) = holderMap a x + holderMap a y := by
  have hcomm : ∀ u v : G, u * v = v * u := mul_comm_of_archimedean hArch
  have hle1 : holderMap a x + holderMap a y ≤ holderMap a (x * y) := by
    have hstep : ∀ r₁ ∈ holderSet a x, r₁ + holderMap a y ≤ holderMap a (x * y) := by
      rintro r₁ ⟨m₁, n₁, hn₁, rfl, h1⟩
      have : holderMap a y ≤ holderMap a (x * y) - (m₁ : ℝ) / (n₁ : ℝ) := by
        refine csSup_le (holderSet_nonempty hArch ha y) ?_
        rintro r₂ ⟨m₂, n₂, hn₂, rfl, h2⟩
        rw [le_sub_iff_add_le']
        refine le_csSup (holderSet_bddAbove hArch ha (x * y)) ?_
        refine ⟨m₁ * n₂ + m₂ * n₁, n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_, ?_⟩
        · have hn₁' : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn₁)
          have hn₂' : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn₂)
          push_cast
          field_simp [hn₁', hn₂']
        · calc a ^ (m₁ * (n₂ : ℤ) + m₂ * (n₁ : ℤ))
              = (a ^ m₁) ^ n₂ * (a ^ m₂) ^ n₁ := by
                  rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
          _ ≤ (x ^ n₁) ^ n₂ * (y ^ n₂) ^ n₁ :=
              mul_le_mul' (pow_le_pow_left h1 n₂) (pow_le_pow_left h2 n₁)
          _ = x ^ (n₁ * n₂) * y ^ (n₁ * n₂) := by
              rw [← pow_mul, ← pow_mul, mul_comm n₂ n₁]
          _ = (x * y) ^ (n₁ * n₂) := (Commute.mul_pow (hcomm x y) (n₁ * n₂)).symm
      linarith
    have : holderMap a x ≤ holderMap a (x * y) - holderMap a y := by
      refine csSup_le (holderSet_nonempty hArch ha x) ?_
      intro r₁ hr₁
      linarith [hstep r₁ hr₁]
    linarith
  have hle2 : holderMap a (x * y) ≤ holderMap a x + holderMap a y := by
    refine csSup_le (holderSet_nonempty hArch ha (x * y)) ?_
    rintro r ⟨m, n, hn, rfl, hxy⟩
    by_contra hlt
    push Not at hlt
    let δ : ℝ := (m : ℝ) / (n : ℝ) - (holderMap a x + holderMap a y)
    have hδ : 0 < δ := sub_pos.mpr hlt
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 / δ)
    have hN_pos : 0 < N := by
      have : (0 : ℝ) < 2 / δ := div_pos two_pos hδ
      exact Nat.cast_pos.mp (this.trans hN_gt)
    have hN_R : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have h2N : 2 / (N : ℝ) < δ := (div_lt_iff₀ hN_R).mpr (by
      have := (div_lt_iff₀ hδ).mp hN_gt
      linarith)
    obtain ⟨m₁, hm₁_le, hm₁_lt⟩ := exists_zpow_interval hArch ha (x ^ N)
    obtain ⟨m₂, hm₂_le, hm₂_lt⟩ := exists_zpow_interval hArch ha (y ^ N)
    have hfx : (m₁ : ℝ) / (N : ℝ) ≤ holderMap a x :=
      le_csSup (holderSet_bddAbove hArch ha x) ⟨m₁, N, hN_pos, rfl, hm₁_le⟩
    have hfy : (m₂ : ℝ) / (N : ℝ) ≤ holderMap a y :=
      le_csSup (holderSet_bddAbove hArch ha y) ⟨m₂, N, hN_pos, rfl, hm₂_le⟩
    have hpow_lt : a ^ (m * (N : ℤ)) < a ^ ((m₁ + m₂ + 2) * (n : ℤ)) := by
      calc a ^ (m * (N : ℤ)) = (a ^ m) ^ N := by rw [zpow_mul, zpow_natCast]
      _ ≤ ((x * y) ^ n) ^ N := pow_le_pow_left hxy N
      _ = x ^ (N * n) * y ^ (N * n) := by
          rw [← pow_mul, mul_comm n N, Commute.mul_pow (hcomm x y) (N * n)]
      _ = (x ^ N) ^ n * (y ^ N) ^ n := by rw [pow_mul, pow_mul]
      _ < (a ^ (m₁ + 1)) ^ n * (a ^ (m₂ + 1)) ^ n :=
          mul_lt_mul_of_lt_of_lt (pow_lt_pow_pos hm₁_lt hn) (pow_lt_pow_pos hm₂_lt hn)
      _ = a ^ ((m₁ + m₂ + 2) * (n : ℤ)) := by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
          congr 1
          ring
    have hm_lt : m * (N : ℤ) < (m₁ + m₂ + 2) * (n : ℤ) := (zpow_lt_zpow_iff ha).mp hpow_lt
    have hm_lt_R : (m : ℝ) * (N : ℝ) < ((m₁ : ℝ) + (m₂ : ℝ) + 2) * (n : ℝ) := by
      exact_mod_cast hm_lt
    have hn_R : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiv_lt : (m : ℝ) / (n : ℝ) < (m₁ : ℝ) / (N : ℝ) + (m₂ : ℝ) / (N : ℝ) + 2 / (N : ℝ) := by
      have h1 : (m : ℝ) / (n : ℝ) < ((m₁ : ℝ) + (m₂ : ℝ) + 2) / (N : ℝ) := by
        rw [div_lt_div_iff₀ hn_R hN_R]
        exact hm_lt_R
      linarith [add_div ((m₁ : ℝ) + (m₂ : ℝ)) 2 (N : ℝ), add_div (m₁ : ℝ) (m₂ : ℝ) (N : ℝ)]
    linarith
  exact le_antisymm hle2 hle1

private lemma holderMap_lt_of_lt {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    (hArch : IsArchimedean G) {a : G} (ha : 1 < a) {x y : G} (hxy : x < y) :
    holderMap a x < holderMap a y := by
  have hz : 1 < x⁻¹ * y := by
    have := mul_lt_mul_right hxy x⁻¹
    simpa using this
  obtain ⟨k, hk⟩ := hArch (x⁻¹ * y) a hz
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (by omega)
    rw [hk0, pow_zero] at hk
    exact absurd (ha.trans hk) (lt_irrefl 1)
  have hmem : (1 : ℝ) / (k : ℝ) ∈ holderSet a (x⁻¹ * y) :=
    ⟨1, k, hk_pos, by simp, by simpa using le_of_lt hk⟩
  have hpos : 0 < holderMap a (x⁻¹ * y) :=
    lt_of_lt_of_le (div_pos one_pos (Nat.cast_pos.mpr hk_pos))
      (le_csSup (holderSet_bddAbove hArch ha (x⁻¹ * y)) hmem)
  have heq : y = x * (x⁻¹ * y) := by simp
  rw [heq, holderMap_add hArch ha]
  linarith

end DedekindCut

/-- **Hölder's Theorem (Additive Real Embedding)** (Q1995468):
every Archimedean linearly ordered group `G` admits an injective order-preserving
homomorphism `φ : G → ℝ` (`φ (x * y) = φ x + φ y` and `x ≤ y ↔ φ x ≤ φ y`). -/
theorem holder_theorem_add {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    (hArch : IsArchimedean G) :
    ∃ φ : G → ℝ, (∀ x y : G, φ (x * y) = φ x + φ y) ∧ (∀ x y : G, x ≤ y ↔ φ x ≤ φ y) ∧
      Function.Injective φ := by
  by_cases hex : ∃ a : G, 1 < a
  · obtain ⟨a, ha⟩ := hex
    refine ⟨holderMap a, holderMap_add hArch ha, ?_, ?_⟩
    · intro x y
      constructor
      · intro hxy
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (holderMap_lt_of_lt hArch ha hlt)
      · intro hφ
        by_contra hgt
        push Not at hgt
        exact absurd (holderMap_lt_of_lt hArch ha hgt) (not_lt_of_ge hφ)
    · intro x y hxy
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact absurd hxy (ne_of_lt (holderMap_lt_of_lt hArch ha hlt))
      · rfl
      · exact absurd hxy (ne_of_gt (holderMap_lt_of_lt hArch ha hgt))
  · push Not at hex
    have htriv : ∀ x : G, x = 1 := by
      intro x
      have h1 : x ≤ 1 := hex x
      have h2 : x⁻¹ ≤ 1 := hex x⁻¹
      have h3 : 1 ≤ x := by simpa using inv_le_inv_noncomm h2
      exact le_antisymm h1 h3
    refine ⟨fun _ => 0, fun _ _ => by simp, ?_, ?_⟩
    · intro x y
      simp [htriv x, htriv y]
    · intro x y _
      rw [htriv x, htriv y]

/-- **Hölder's Theorem** (Q1995468):
every Archimedean linearly ordered group `G` embeds as an ordered group into
`Multiplicative ℝ` (`φ : G →* Multiplicative ℝ` injective with `x ≤ y ↔ φ x ≤ φ y`). -/
theorem holder_theorem {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    (hArch : IsArchimedean G) :
    ∃ φ : G →* Multiplicative ℝ, Function.Injective φ ∧ (∀ x y : G, x ≤ y ↔ φ x ≤ φ y) := by
  obtain ⟨φ, hadd, hord, hinj⟩ := holder_theorem_add hArch
  refine ⟨{ toFun := fun x => Multiplicative.ofAdd (φ x), map_one' := ?_, map_mul' := ?_ }, ?_, ?_⟩
  · have h1 : φ 1 = 0 := by
      have := hadd 1 1
      rw [mul_one] at this
      linarith
    simp [h1]
  · intro x y
    simp [hadd x y]
  · intro x y hxy
    exact hinj (Multiplicative.ofAdd.injective hxy)
  · intro x y
    exact hord x y

end HolderOrderedGroup
