module

public import Mathlib

@[expose] public section

/-!
# Poincaré-Hopf theorem

This file formalizes three complementary facets of the Poincaré-Hopf theorem (`Q1305766`):

1. **Forman's discrete Poincaré-Hopf theorem**: For any finite graded cell complex `α` with
   dimension function `dim : α → ℕ` and any discrete vector field `V` (partial matching raising
   dimension by `1`), the Euler characteristic `χ(α) = ∑ x, (-1) ^ dim x` equals the alternating
   sum of critical cells `∑ x ∈ V.criticalCells, (-1) ^ dim x`.
2. **Strong and weak Morse inequalities**: For any finite-dimensional chain complex `(C_p, d_p)`
   over a field `k`, letting `c_p = dim C_p`, `β_p = dim H_p`, and `b_p = dim im(d_{p+1})`,
   we prove the exact telescoping identity `∑_{p ≤ n} (-1)^p (c_p - β_p) = (-1)^n b_n`, the
   strong Morse inequalities `∑_{p ≤ n} (-1)^{n-p} β_p ≤ ∑_{p ≤ n} (-1)^{n-p} c_p`, the weak
   Morse inequalities `β_p ≤ c_p`, and the Euler-Poincaré formula.
3. **1D Poincaré-Hopf theorem on `S¹`**: For any continuous `L`-periodic vector field `v : ℝ → ℝ`
   (`L > 0`) with finitely many isolated zeros `0 < t₀ < ... < t_{n-1} < L`, `v` has constant
   sign on each complementary open arc, and the sum of the local topological indices around `S¹`
   equals `0 = χ(S¹)`.
-/

namespace PoincareHopf

/-! ## Part 1: Forman's discrete Poincaré-Hopf theorem -/

section DiscretePoincareHopf

/-- The Euler characteristic of a finite graded cell complex `(α, dim)`. -/
def eulerChar {α : Type*} [Fintype α] (dim : α → ℕ) : ℤ :=
  ∑ x : α, (-1 : ℤ) ^ dim x

/-- A Forman discrete vector field on a finite graded cell complex `(α, dim)`:
a partial matching `pair : α → Option α` where each arrow `x ↦ y` raises dimension by `1`,
is injective on its domain, and no cell is both a source and a target. -/
structure DiscreteVectorField {α : Type*} (dim : α → ℕ) where
  /-- Partial matching sending a tail cell `x` to `some y` (its head), or `none`. -/
  pair : α → Option α
  /-- Every arrow raises cell dimension by `1`. -/
  dim_succ : ∀ x y, pair x = some y → dim y = dim x + 1
  /-- Two distinct tail cells cannot share the same head cell. -/
  pair_inj : ∀ x₁ x₂ y, pair x₁ = some y → pair x₂ = some y → x₁ = x₂
  /-- No cell is both a tail and a head. -/
  disjoint_head_tail : ∀ x y, pair x = some y → pair y = none

namespace DiscreteVectorField

variable {α : Type*} [Fintype α] [DecidableEq α] {dim : α → ℕ}
  (V : DiscreteVectorField dim)

/-- A cell `x` is critical for `V` if it is neither a tail (`V.pair x = none`) nor a head
(`∀ y, V.pair y ≠ some x`). -/
def IsCritical (x : α) : Prop :=
  V.pair x = none ∧ ∀ y, V.pair y ≠ some x

instance : DecidablePred V.IsCritical := fun x =>
  inferInstanceAs (Decidable (V.pair x = none ∧ ∀ y, V.pair y ≠ some x))

/-- The finset of critical cells of a discrete vector field `V`. -/
def criticalCells : Finset α :=
  Finset.univ.filter V.IsCritical

/-- **Forman's discrete Poincaré-Hopf theorem**:
the Euler characteristic `∑ x, (-1) ^ dim x` equals the alternating sum over critical cells
`∑ x ∈ V.criticalCells, (-1) ^ dim x`. -/
theorem forman_poincare_hopf :
    eulerChar dim = ∑ x ∈ V.criticalCells, (-1 : ℤ) ^ dim x := by
  classical
  let tails : Finset α := Finset.univ.filter (fun x => (V.pair x).isSome)
  let heads : Finset α := Finset.univ.filter (fun y => ∃ x, V.pair x = some y)
  have h_disj_th : Disjoint tails heads := by
    rw [Finset.disjoint_left]
    intro z hz_t hz_h
    simp only [tails, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hz_t
    simp only [heads, Finset.mem_filter, Finset.mem_univ, true_and] at hz_h
    rcases hz_t with ⟨w, hw⟩
    rcases hz_h with ⟨u, hu⟩
    have hnone := V.disjoint_head_tail u z hu
    rw [hnone] at hw
    cases hw
  have h_disj_tc : Disjoint tails V.criticalCells := by
    rw [Finset.disjoint_left]
    intro z hz_t hz_c
    simp only [tails, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hz_t
    simp only [criticalCells, IsCritical, Finset.mem_filter, Finset.mem_univ, true_and] at hz_c
    rcases hz_t with ⟨w, hw⟩
    rw [hz_c.1] at hw
    cases hw
  have h_disj_hc : Disjoint heads V.criticalCells := by
    rw [Finset.disjoint_left]
    intro z hz_h hz_c
    simp only [heads, Finset.mem_filter, Finset.mem_univ, true_and] at hz_h
    simp only [criticalCells, IsCritical, Finset.mem_filter, Finset.mem_univ, true_and] at hz_c
    rcases hz_h with ⟨u, hu⟩
    exact hz_c.2 u hu
  have h_part : (Finset.univ : Finset α) = tails ∪ heads ∪ V.criticalCells := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_union, tails, heads, criticalCells, IsCritical,
      Finset.mem_filter, true_and, Option.isSome_iff_exists, true_iff]
    by_cases h1 : ∃ w, V.pair z = some w
    · left; left; exact h1
    · by_cases h2 : ∃ u, V.pair u = some z
      · left; right; exact h2
      · right
        refine ⟨?_, ?_⟩
        · cases h : V.pair z with
          | none => rfl
          | some w => exact absurd ⟨w, h⟩ h1
        · intro u hu; exact h2 ⟨u, hu⟩
  have h_pair_sum : ∑ x ∈ tails, (-1 : ℤ) ^ dim x + ∑ y ∈ heads, (-1 : ℤ) ^ dim y = 0 := by
    have h_heads_bij : ∑ y ∈ heads, (-1 : ℤ) ^ dim y =
        ∑ x ∈ tails, (-1 : ℤ) ^ (dim x + 1) := by
      refine Finset.sum_nbij' (fun y => if h : ∃ x, V.pair x = some y then Classical.choose h else y)
        (fun x => (V.pair x).getD x) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        simp only [heads, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [tails, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]
        split_ifs
        exact ⟨y, Classical.choose_spec hy⟩
      · intro x hx
        simp only [tails, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hx
        simp only [heads, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with ⟨y, hy⟩
        rw [hy]
        exact ⟨x, hy⟩
      · intro y hy
        simp only [heads, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [hy, ↓reduceDIte, Classical.choose_spec hy, Option.getD_some]
      · intro x hx
        simp only [tails, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hx
        rcases hx with ⟨y, hy⟩
        simp only [hy, Option.getD_some]
        have hy' : ∃ u, V.pair u = some y := ⟨x, hy⟩
        simp only [hy', ↓reduceDIte]
        exact V.pair_inj _ _ y (Classical.choose_spec hy') hy
      · intro y hy
        simp only [heads, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [hy, ↓reduceDIte, V.dim_succ _ y (Classical.choose_spec hy)]
    rw [h_heads_bij, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [pow_succ, mul_neg_one, add_neg_cancel]
  rw [eulerChar, h_part, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h_disj_tc, h_disj_hc⟩),
    Finset.sum_union h_disj_th, h_pair_sum, zero_add]

/-- Dimension-by-dimension form of Forman's discrete Poincaré-Hopf theorem:
for any upper bound `N` on cell dimensions,
`∑ p ∈ Finset.range (N + 1), (-1)^p * c_p = ∑ p ∈ Finset.range (N + 1), (-1)^p * m_p`,
where `c_p` is the number of `p`-cells and `m_p` is the number of critical `p`-cells. -/
theorem forman_poincare_hopf_by_dim (N : ℕ) (hN : ∀ x : α, dim x ≤ N) :
    ∑ p ∈ Finset.range (N + 1), (-1 : ℤ) ^ p *
        ((Finset.univ.filter (fun x : α => dim x = p)).card : ℤ) =
      ∑ p ∈ Finset.range (N + 1), (-1 : ℤ) ^ p *
        ((V.criticalCells.filter (fun x : α => dim x = p)).card : ℤ) := by
  have h1 : ∀ S : Finset α,
      ∑ p ∈ Finset.range (N + 1), (-1 : ℤ) ^ p * ((S.filter (fun x => dim x = p)).card : ℤ) =
      ∑ x ∈ S, (-1 : ℤ) ^ dim x := by
    intro S
    have h_fib : ∑ x ∈ S, (-1 : ℤ) ^ dim x =
        ∑ p ∈ Finset.range (N + 1), ∑ x ∈ S.filter (fun x => dim x = p), (-1 : ℤ) ^ dim x := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hN x))) _
    rw [h_fib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h_const : ∑ x ∈ S.filter (fun x => dim x = p), (-1 : ℤ) ^ dim x =
        ∑ _x ∈ S.filter (fun x => dim x = p), (-1 : ℤ) ^ p :=
      Finset.sum_congr rfl fun x hx => by
        rw [(Finset.mem_filter.mp hx).2]
    rw [h_const, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1 Finset.univ, h1 V.criticalCells]
  exact V.forman_poincare_hopf

end DiscreteVectorField

end DiscretePoincareHopf

/-! ## Part 2: Strong and weak Morse inequalities -/

section MorseInequalities

variable (k : Type*) [Field k]
  (C : ℕ → Type*) [∀ p, AddCommGroup (C p)] [∀ p, Module k (C p)] [∀ p, FiniteDimensional k (C p)]
  (d : ∀ p, C (p + 1) →ₗ[k] C p)

/-- The `p`-th Betti number `β_p = dim ker(d_p) - dim im(d_{p+1})` of a chain complex `(C, d)`,
with `ker(d_0) = C_0`. -/
noncomputable def bettiNumber (p : ℕ) : ℕ :=
  match p with
  | 0 => Module.finrank k (C 0) - Module.finrank k (LinearMap.range (d 0))
  | p + 1 => Module.finrank k (LinearMap.ker (d p)) - Module.finrank k (LinearMap.range (d (p + 1)))

private lemma range_le_ker_finrank (hd : ∀ p, (d p).comp (d (p + 1)) = 0) (p : ℕ) :
    Module.finrank k (LinearMap.range (d (p + 1))) ≤ Module.finrank k (LinearMap.ker (d p)) := by
  refine Submodule.finrank_mono ?_
  rintro y ⟨x, rfl⟩
  simp only [LinearMap.mem_ker]
  have h := LinearMap.congr_fun (hd p) x
  simpa using h

private lemma range_d0_le_finrank :
    Module.finrank k (LinearMap.range (d 0)) ≤ Module.finrank k (C 0) :=
  Submodule.finrank_le _

/-- Exact telescoping identity for finite-dimensional chain complexes:
`∑_{p ≤ n} (-1)^p (c_p - β_p) = (-1)^n b_n`, where `c_p = dim C_p`, `β_p = dim H_p`,
and `b_n = dim im(d_{n+1})`. -/
theorem morse_alternating_sum_eq (hd : ∀ p, (d p).comp (d (p + 1)) = 0) (n : ℕ) :
    ∑ p ∈ Finset.range (n + 1), (-1 : ℤ) ^ p *
        ((Module.finrank k (C p) : ℤ) - (bettiNumber k C d p : ℤ)) =
      (-1 : ℤ) ^ n * (Module.finrank k (LinearMap.range (d n)) : ℤ) := by
  induction n with
  | zero =>
    have h0 := range_d0_le_finrank k C d
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, bettiNumber]
    omega
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hrk := LinearMap.finrank_range_add_finrank_ker (d n)
    have hle := range_le_ker_finrank k C d hd n
    have hstep : (Module.finrank k (C (n + 1)) : ℤ) -
        (bettiNumber k C d (n + 1) : ℤ) =
        (Module.finrank k (LinearMap.range (d n)) : ℤ) +
          (Module.finrank k (LinearMap.range (d (n + 1))) : ℤ) := by
      simp only [bettiNumber]
      rw [Nat.cast_sub hle]
      omega
    rw [hstep, pow_succ]
    ring

/-- **Strong Morse inequalities**: for every `n : ℕ`,
`∑_{p ≤ n} (-1)^{n-p} β_p ≤ ∑_{p ≤ n} (-1)^{n-p} c_p`. -/
theorem strong_morse_inequality (hd : ∀ p, (d p).comp (d (p + 1)) = 0) (n : ℕ) :
    ∑ p ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - p) * (bettiNumber k C d p : ℤ) ≤
      ∑ p ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - p) * (Module.finrank k (C p) : ℤ) := by
  have h_eq := morse_alternating_sum_eq k C d hd n
  have h_mul : (-1 : ℤ) ^ n *
      ∑ p ∈ Finset.range (n + 1), (-1 : ℤ) ^ p *
        ((Module.finrank k (C p) : ℤ) - (bettiNumber k C d p : ℤ)) =
      (Module.finrank k (LinearMap.range (d n)) : ℤ) := by
    rw [h_eq, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  have h_sign : ∀ p ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ n * (-1 : ℤ) ^ p = (-1 : ℤ) ^ (n - p) := by
    intro p hp
    have hp_le : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have h_parity : n + p = (n - p) + 2 * p := by omega
    rw [← pow_add, h_parity, pow_add, pow_mul]
    simp
  have h_nonneg : 0 ≤ ∑ p ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - p) * ((Module.finrank k (C p) : ℤ) - (bettiNumber k C d p : ℤ)) := by
    have h_lhs : ∑ p ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - p) * ((Module.finrank k (C p) : ℤ) - (bettiNumber k C d p : ℤ)) =
        (-1 : ℤ) ^ n *
          ∑ p ∈ Finset.range (n + 1), (-1 : ℤ) ^ p *
            ((Module.finrank k (C p) : ℤ) - (bettiNumber k C d p : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← mul_assoc, h_sign p hp]
    rw [h_lhs, h_mul]
    exact Int.natCast_nonneg _
  simp only [mul_sub, Finset.sum_sub_distrib, sub_nonneg] at h_nonneg
  exact h_nonneg

/-- **Weak Morse inequalities**: `β_p ≤ dim C_p` for every `p : ℕ`. -/
theorem weak_morse_inequality (_hd : ∀ p, (d p).comp (d (p + 1)) = 0) (p : ℕ) :
    bettiNumber k C d p ≤ Module.finrank k (C p) := by
  cases p with
  | zero =>
    simp only [bettiNumber]
    exact Nat.sub_le _ _
  | succ p =>
    have hrk := LinearMap.finrank_range_add_finrank_ker (d p)
    simp only [bettiNumber]
    omega

/-- **Euler-Poincaré formula**: if `C (N + 1)` is trivial (or `im(d_{N+1}) = 0`), then
`∑_{p ≤ N} (-1)^p dim C_p = ∑_{p ≤ N} (-1)^p β_p`. -/
theorem euler_poincare_formula (hd : ∀ p, (d p).comp (d (p + 1)) = 0) (N : ℕ)
    (h_top : Module.finrank k (C (N + 1)) = 0) :
    ∑ p ∈ Finset.range (N + 1), (-1 : ℤ) ^ p * (Module.finrank k (C p) : ℤ) =
      ∑ p ∈ Finset.range (N + 1), (-1 : ℤ) ^ p * (bettiNumber k C d p : ℤ) := by
  have h_eq := morse_alternating_sum_eq k C d hd N
  have hrk := LinearMap.finrank_range_add_finrank_ker (d N)
  have h_bN : Module.finrank k (LinearMap.range (d N)) = 0 := by omega
  rw [h_bN] at h_eq
  simp only [mul_sub, Finset.sum_sub_distrib, Nat.cast_zero, mul_zero, sub_eq_zero] at h_eq
  exact h_eq

end MorseInequalities

/-! ## Part 3: 1D Poincaré-Hopf theorem on `S¹` -/

section CirclePoincareHopf

/-- Local topological index at a zero between `s_before ∈ {-1, 1}` and `s_after ∈ {-1, 1}`:
`+1` for `- → +`, `-1` for `+ → -`, `0` if the sign does not change. -/
def signIndex (s_before s_after : ℤ) : ℤ :=
  (s_after - s_before) / 2

/-- Combinatorial Poincaré-Hopf theorem on `S¹`: for any `n ≥ 1` arcs around `S¹` with signs
`s : Fin n → ℤ`, the sum of local indices `∑ i, (s i - s (i - 1)) / 2` vanishes, provided
adjacent signs differ by an even integer (e.g. `s i ∈ {-1, 1}`). -/
theorem circle_index_sum_eq_zero (n : ℕ) (hn : 0 < n) (s : Fin n → ℤ)
    (hs : ∀ i : Fin n, s i = 1 ∨ s i = -1) :
    ∑ i : Fin n, signIndex (s ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩) (s i) = 0 := by
  have h_even : ∀ i : Fin n,
      2 * signIndex (s ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩) (s i) =
        s i - s ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩ := by
    intro i
    simp only [signIndex]
    rcases hs i with hi | hi <;>
      rcases hs ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩ with hp | hp <;>
      simp [hi, hp]
  have h_sum2 : ∑ i : Fin n,
      2 * signIndex (s ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩) (s i) = 0 := by
    simp only [h_even, Finset.sum_sub_distrib]
    have h_shift : ∑ i : Fin n, s ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩ = ∑ i : Fin n, s i := by
      refine Finset.sum_nbij'
        (fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩)
        (fun j => ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro i _
        ext
        simp only
        have hi : i.val < n := i.isLt
        rcases Nat.eq_zero_or_pos i.val with h0 | hpos
        · simp only [h0, zero_add]
          rw [Nat.mod_eq_of_lt (by omega : n - 1 < n), Nat.sub_add_cancel hn, Nat.mod_self]
        · have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
          have h2 : i.val - 1 + 1 = i.val := by omega
          rw [h2, Nat.mod_eq_of_lt hi]
      · intro j _
        ext
        simp only
        have hj : j.val < n := j.isLt
        by_cases hlast : j.val + 1 = n
        · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          omega
        · have hlt : j.val + 1 < n := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have h1 : j.val + 1 + n - 1 = j.val + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rw [h_shift, sub_self]
  rw [← Finset.mul_sum] at h_sum2
  omega

/-- A continuous function `v : ℝ → ℝ` that is nonvanishing on an open interval `(a, b)` has
constant sign on `(a, b)`. -/
theorem continuous_interval_const_sign {v : ℝ → ℝ} {a b : ℝ}
    (hv : Continuous v) (hne : ∀ t ∈ Set.Ioo a b, v t ≠ 0) :
    (∀ t ∈ Set.Ioo a b, 0 < v t) ∨ (∀ t ∈ Set.Ioo a b, v t < 0) := by
  by_contra h_not
  push Not at h_not
  rcases h_not with ⟨⟨t₁, ht₁, hle1⟩, ⟨t₂, ht₂, hge2⟩⟩
  have h1 : v t₁ < 0 := lt_of_le_of_ne hle1 (hne t₁ ht₁)
  have h2 : 0 < v t₂ := lt_of_le_of_ne hge2 (hne t₂ ht₂).symm
  rcases le_total t₁ t₂ with ht | ht
  · have h_ivt := intermediate_value_Icc ht hv.continuousOn
    have h0 : (0 : ℝ) ∈ Set.Icc (v t₁) (v t₂) := ⟨le_of_lt h1, le_of_lt h2⟩
    rcases h_ivt h0 with ⟨c, hc, hvc⟩
    have hc_oo : c ∈ Set.Ioo a b := ⟨lt_of_lt_of_le ht₁.1 hc.1, lt_of_le_of_lt hc.2 ht₂.2⟩
    exact hne c hc_oo hvc
  · have h_ivt := intermediate_value_Icc' ht hv.continuousOn
    have h0 : (0 : ℝ) ∈ Set.Icc (v t₁) (v t₂) := ⟨le_of_lt h1, le_of_lt h2⟩
    rcases h_ivt h0 with ⟨c, hc, hvc⟩
    have hc_oo : c ∈ Set.Ioo a b := ⟨lt_of_lt_of_le ht₂.1 hc.1, lt_of_le_of_lt hc.2 ht₁.2⟩
    exact hne c hc_oo hvc

/-- **1D Poincaré-Hopf theorem on `S¹`**:
For any continuous `L`-periodic vector field `v : ℝ → ℝ` (`L > 0`) with `n ≥ 1` isolated zeros
`0 < t₀ < t₁ < ... < t_{n-1} < L` (and no other zeros in `[0, L]`), `v` has constant sign
`s i ∈ {-1, 1}` on each arc `(t_i, t_{i+1})` (with `(t_{n-1}, t₀ + L)` wrapping around),
and the sum of the local topological indices around `S¹` is `0 = χ(S¹)`. -/
theorem circle_poincare_hopf {v : ℝ → ℝ} {L : ℝ}
    (hv : Continuous v) (hper : ∀ t, v (t + L) = v t)
    (n : ℕ) (hn : 0 < n) (t : Fin n → ℝ)
    (ht_pos : ∀ i, 0 < t i) (ht_lt : ∀ i, t i < L)
    (ht_mono : StrictMono t)
    (hz_only : ∀ u ∈ Set.Icc 0 L, v u = 0 → ∃ i, t i = u) :
    ∃ s : Fin n → ℤ,
      (∀ i, s i = 1 ∨ s i = -1) ∧
      (∀ i : Fin n,
        let a := t i
        let b := if h : i.val + 1 < n then t ⟨i.val + 1, h⟩ else t ⟨0, hn⟩ + L
        (s i = 1 → ∀ u ∈ Set.Ioo a b, 0 < v u) ∧
        (s i = -1 → ∀ u ∈ Set.Ioo a b, v u < 0)) ∧
      ∑ i : Fin n, signIndex (s ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩) (s i) = 0 := by
  classical
  have h_arc_ne : ∀ i : Fin n,
      let a := t i
      let b := if h : i.val + 1 < n then t ⟨i.val + 1, h⟩ else t ⟨0, hn⟩ + L
      ∀ u ∈ Set.Ioo a b, v u ≠ 0 := by
    intro i a b u hu hvu
    by_cases hi : i.val + 1 < n
    · have hb : b = t ⟨i.val + 1, hi⟩ := by simp [b, hi]
      rw [hb] at hu
      have hu_Icc : u ∈ Set.Icc 0 L := ⟨le_of_lt (lt_trans (ht_pos i) hu.1),
        le_of_lt (lt_trans hu.2 (ht_lt ⟨i.val + 1, hi⟩))⟩
      rcases hz_only u hu_Icc hvu with ⟨j, rfl⟩
      have h1 : i < j := ht_mono.lt_iff_lt.mp hu.1
      have h2 : j < ⟨i.val + 1, hi⟩ := ht_mono.lt_iff_lt.mp hu.2
      exact absurd (Nat.le_of_lt_succ h2) (not_le_of_gt h1)
    · have hb : b = t ⟨0, hn⟩ + L := by simp [b, hi]
      rw [hb] at hu
      by_cases huL : u ≤ L
      · have hu_Icc : u ∈ Set.Icc 0 L := ⟨le_of_lt (lt_trans (ht_pos i) hu.1), huL⟩
        rcases hz_only u hu_Icc hvu with ⟨j, rfl⟩
        have h1 : i < j := ht_mono.lt_iff_lt.mp hu.1
        have h_last : i.val + 1 = n := by omega
        omega
      · push Not at huL
        have hu'_Icc : u - L ∈ Set.Icc 0 L := ⟨by linarith, by linarith [ht_lt ⟨0, hn⟩, hu.2]⟩
        have hvu' : v (u - L) = 0 := by
          have h := hper (u - L)
          rw [sub_add_cancel] at h
          exact h ▸ hvu
        rcases hz_only (u - L) hu'_Icc hvu' with ⟨j, hj⟩
        have hj_lt : t j < t ⟨0, hn⟩ := by linarith [hu.2]
        have hj0 : j < ⟨0, hn⟩ := ht_mono.lt_iff_lt.mp hj_lt
        exact Nat.not_lt_zero j.val hj0
  have h_arc_sign : ∀ i : Fin n,
      let a := t i
      let b := if h : i.val + 1 < n then t ⟨i.val + 1, h⟩ else t ⟨0, hn⟩ + L
      (∀ u ∈ Set.Ioo a b, 0 < v u) ∨ (∀ u ∈ Set.Ioo a b, v u < 0) :=
    fun i => continuous_interval_const_sign hv (h_arc_ne i)
  let s : Fin n → ℤ := fun i =>
    if ∀ u ∈ Set.Ioo (t i) (if h : i.val + 1 < n then t ⟨i.val + 1, h⟩ else t ⟨0, hn⟩ + L), 0 < v u
    then 1 else -1
  refine ⟨s, ?_, ?_, circle_index_sum_eq_zero n hn s ?_⟩
  · intro i; dsimp [s]; split_ifs <;> simp
  · intro i a b
    have hs_def : s i = if ∀ u ∈ Set.Ioo a b, 0 < v u then 1 else -1 := rfl
    refine ⟨?_, ?_⟩
    · intro hs1 u hu
      by_cases hpos : ∀ u ∈ Set.Ioo a b, 0 < v u
      · exact hpos u hu
      · rw [hs_def] at hs1
        split_ifs at hs1
    · intro hsm1 u hu
      by_cases hpos : ∀ u ∈ Set.Ioo a b, 0 < v u
      · rw [hs_def] at hsm1
        split_ifs at hsm1
      · rcases h_arc_sign i with h1 | h2
        · exact absurd h1 hpos
        · exact h2 u hu
  · intro i; dsimp [s]; split_ifs <;> simp

end CirclePoincareHopf

end PoincareHopf
